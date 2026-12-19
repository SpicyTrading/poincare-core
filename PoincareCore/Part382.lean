/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Connected.Clopen
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import PoincareCore.Part377
import PoincareCore.Part378
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsCompact
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => IsManifold
local notation:max "Qg" => ContDiff
local notation:max "Qh" => TangentSpace
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => ContDiffOn
local notation:max "Qk" => Continuous
local notation:max "Ql" => MeasurableSpace
local notation:max "Qm" => ConnectedSpace
local notation:max "Qn" => TendstoUniformlyOn
local notation:max "Qo" => ContMDiffOn
local notation:max "Qp" => NormedSpace
local notation:max "Qq" => MDifferentiableAt
local notation:max "Qr" => AddCircle
local notation:max "Qs" => ContMDiffAt
local notation:max "Qt" => DifferentiableAt
local notation:max "Qu" => ContinuousAt
local notation:max "Qv" => LinearIndependent
local notation:max "Qw" => ContDiffAt
local notation:max "Qx" => BorelSpace
local notation:max "Qy" => ContMDiff
local notation:max "Qz" => AbsolutelyContinuousOnInterval
local notation:max "Ja" => InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff
namespace PoincareMT
def csH (r : ℝ) (hr : r ≠ 0) : aW ≃L[ℝ] aW where
  toFun p := g8 (r * p 0) (p 1)
  invFun p := g8 (r⁻¹ * p 0) (p 1)
  map_add' p q := by
    ext i
    fin_cases i <;> simp [g8, mul_add]
  map_smul' c p := by
    ext i
    fin_cases i <;> simp [g8, mul_left_comm]
  left_inv p := by
    ext i
    fin_cases i <;> simp [g8, hr]
  right_inv p := by
    ext i
    fin_cases i <;> simp [g8, hr]
  continuous_toFun := by unfold g8; fun_prop
  continuous_invFun := by unfold g8; fun_prop
theorem uei (r : ℝ) (hr : r ≠ 0)
    (f : aW → ℝ) (p v w : aW) :
    fderiv ℝ (fderiv ℝ (f ∘ csH r hr)) p v w =
      fderiv ℝ (fderiv ℝ f) (csH r hr p)
        (csH r hr v) (csH r hr w) := by
  let L := csH r hr
  have hi := L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (show L p ∈ (univ : Set aW) from mem_univ _) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hi
  have hv := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => aW) ℝ =>
    T ![v, w]) hi
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ContinuousLinearEquiv.coe_coe] using hv
theorem uej (r : ℝ) (hr : r ≠ 0)
    (f : aW → ℝ) (p : aW) :
    Laplacian.laplacian (f ∘ csH r hr) p =
      r * (r * fderiv ℝ (fderiv ℝ f) (csH r hr p)
        (EuclideanSpace.single (0 : Fin 2) 1) (EuclideanSpace.single (0 : Fin 2) 1) +
      r⁻¹ * fderiv ℝ (fderiv ℝ f) (csH r hr p)
        (EuclideanSpace.single (1 : Fin 2) 1) (EuclideanSpace.single (1 : Fin 2) 1)) := by
  let e0 : aW := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : aW := EuclideanSpace.single (1 : Fin 2) 1
  have hL0 : csH r hr e0 = r • e0 := by
    ext i
    fin_cases i <;> simp [e0, csH, g8]
  have hL1 : csH r hr e1 = e1 := by
    ext i
    fin_cases i <;> simp [e1, csH, g8]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis
    (f ∘ csH r hr) (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, EuclideanSpace.basisFun_apply,
    uei]
  change fderiv ℝ (fderiv ℝ f) (csH r hr p)
      (csH r hr e0) (csH r hr e0) +
    fderiv ℝ (fderiv ℝ f) (csH r hr p)
      (csH r hr e1) (csH r hr e1) = _
  rw [hL0, hL1]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp
  ring
theorem uek
    {r : ℝ} (hr : 0 < r) {f : aW → ℝ} {p : aW}
    (hf : Qw ℝ 2 f p)
    (heq : ∀ᶠ q in 𝓝 p,
      r * fderiv ℝ (fderiv ℝ f) q (EuclideanSpace.single (0 : Fin 2) 1)
        (EuclideanSpace.single (0 : Fin 2) 1) +
      r⁻¹ * fderiv ℝ (fderiv ℝ f) q (EuclideanSpace.single (1 : Fin 2) 1)
        (EuclideanSpace.single (1 : Fin 2) 1) = 0)
    (hmin : IsLocalMin f p) : f =ᶠ[𝓝 p] fun _ => f p := by
  let L := csH r hr.ne'
  let q := L.symm p
  have hLp : L q = p := L.apply_symm_apply p
  have hh : HarmonicAt (f ∘ L) q := by
    refine ⟨(hLp.symm ▸ hf).comp q L.contDiff.contDiffAt, ?_⟩
    have wL := L.continuous.continuousAt.tendsto.eventually (hLp.symm ▸ heq)
    filter_upwards [wL] with y hy
    change Laplacian.laplacian (f ∘ L) y = 0
    rw [uej, hy, mul_zero]
  have hm : IsLocalMin (f ∘ L) q := by
    have hm' := L.continuous.continuousAt.tendsto.eventually (hLp.symm ▸ hmin)
    exact hm'
  have hlocal := uel hh hm
  have wL := L.symm.continuous.continuousAt.tendsto.eventually hlocal
  change ∀ᶠ x in 𝓝 p, f x = f p
  simpa only [Function.comp_apply, hLp, L.apply_symm_apply] using wL
theorem udR
    {r : ℝ} (hr : 0 < r) {f : aW → ℝ} {U : Set aW}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hf : Qj ℝ 2 f U)
    (heq : ∀ q ∈ U,
      r * fderiv ℝ (fderiv ℝ f) q (EuclideanSpace.single (0 : Fin 2) 1)
        (EuclideanSpace.single (0 : Fin 2) 1) +
      r⁻¹ * fderiv ℝ (fderiv ℝ f) q (EuclideanSpace.single (1 : Fin 2) 1)
        (EuclideanSpace.single (1 : Fin 2) 1) = 0)
    {p : aW} (hp : p ∈ U) (hmin : ∀ q ∈ U, f p ≤ f q) :
    EqOn f (fun _ => f p) U := by
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hconn
  have hc : Qk (fun q : U => f q) :=
    continuousOn_iff_continuous_domRestrict.mp hf.continuousOn
  have hclosed : IsClosed {q : U | f q = f p} := isClosed_eq hc continuous_const
  have hopen : IsOpen {q : U | f q = f p} := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    have hm : IsLocalMin f q := by
      filter_upwards [hU.mem_nhds q.property] with y hy
      exact hq.symm ▸ hmin y hy
    have he : ∀ᶠ y in 𝓝 (q : aW),
        r * fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single (0 : Fin 2) 1)
          (EuclideanSpace.single (0 : Fin 2) 1) +
        r⁻¹ * fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single (1 : Fin 2) 1)
          (EuclideanSpace.single (1 : Fin 2) 1) = 0 := by
      filter_upwards [hU.mem_nhds q.property] with y hy
      exact heq y hy
    have hconst := uek hr
      (hf.contDiffAt (hU.mem_nhds q.property)) he hm
    have wL := continuous_subtype_val.continuousAt.tendsto.eventually hconst
    filter_upwards [wL] with y hy
    exact hy.trans hq
  have hall := (show IsClopen {q : U | f q = f p} from ⟨hclosed, hopen⟩).eq_univ
    (show ({q : U | f q = f p} : Set U).Nonempty from ⟨⟨p, hp⟩, rfl⟩)
  intro q hq
  exact (Set.eq_univ_iff_forall.mp hall) ⟨q, hq⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter InnerProductSpace
open scoped Topology
namespace PoincareMT
def aHP : Set aW := {p | 0 < p 1 ∧ p 1 < 1}
theorem bWt : IsOpen aHP :=
  isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous
theorem udT : IsPreconnected aHP :=
  ((convex_Ioo (0 : ℝ) 1).linear_preimage
    (EuclideanSpace.projₗ (1 : Fin 2))).isPreconnected
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set
open scoped ContDiff
namespace PoincareMT
theorem k8Z (x : ℝ) (s : ℝ) (hs : s ≠ 0) (p : aW) :
    aOu (g8 x 0) s hs p 0 = x + s * p 0 ∧
      aOu (g8 x 0) s hs p 1 = s⁻¹ * p 1 := by
  change (g8 x 0 + aIg s hs p) 0 = _ ∧
    (g8 x 0 + aIg s hs p) 1 = _
  simp [PiLp.add_apply, g8, jvu, aWo]
theorem oyy (x : ℝ) (s : ℝ) (hs : s ≠ 0)
    {p : aW} (hp : p 1 = 0) :
    aOu (g8 x 0) s hs p = g8 (x + s * p 0) 0 := by
  obtain ⟨h0, h1⟩ := k8Z x s hs p
  ext i
  fin_cases i
  · exact h0
  · simpa [hp, g8] using h1
theorem uoF (x : ℝ) {s : ℝ} (hs : 0 < s)
    {p : aW}
    (hp : aOu (g8 x 0) s hs.ne' p ∈ bWu)
    (mo : 0 < p 1) :
    aOu (g8 x 0) s hs.ne' p ∈ interior pJ := by
  apply (aZJ _).mpr
  refine ⟨hp.1, hp.2.1, ?_, hp.2.2.2⟩
  rw [(k8Z x s hs.ne' p).2]
  exact mul_pos (inv_pos.mpr hs) mo
theorem uoG (a : aW) (s : ℝ) (hs : s ≠ 0) {k : ℕ∞ω} :
    Qg ℝ k (aOu a s hs) :=
  contDiff_const.add (aIg s hs).contDiff
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT
theorem ueL {n m : ℕ} {M : Type*}
    [Qb M] [Qc (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    (e : M → Qa ℝ (Fin m)) (he : Qy (𝓡 n) (𝓡 m) 1 e)
    (A : Qa ℝ (Fin n) → M)
    (B : M → Qa ℝ (Fin m) →L[ℝ] Qa ℝ (Fin m) →L[ℝ] ℝ)
    (hsymm : ∀ q v w, B q v w = B q w v)
    (hdiag : ∀ (q : M) (v : Qh (𝓡 n) q),
      B q (mfderiv (𝓡 n) (𝓡 m) e q v) (mfderiv (𝓡 n) (𝓡 m) e q v) = g.inner q v v)
    {f : aW → M} {u : aW → Qa ℝ (Fin n)} {p : aW}
    (hu : Qt ℝ u p) (hA : Qq (𝓡 n) (𝓡 n) A (u p))
    (heq : f =ᶠ[𝓝 p] A ∘ u) (i j : Fin 2) :
    fei (e ∘ A) (B ∘ A) (u p)
      (fderiv ℝ u p (EuclideanSpace.single i 1))
      (fderiv ℝ u p (EuclideanSpace.single j 1)) = xZ g f p i j := by
  have hf : Qq (𝓡 2) (𝓡 n) f p :=
    (hA.comp p hu.mdifferentiableAt).congr_of_eventuallyEq heq
  have hJ : Qt ℝ (e ∘ A) (u p) :=
    mdifferentiableAt_iff_differentiableAt.mp ((he.mdifferentiable (by simp) _).comp (u p) hA)
  have auN : (e ∘ f) =ᶠ[𝓝 p] (e ∘ A) ∘ u :=
    heq.mono fun z hz => congrArg e hz
  have hder : fderiv ℝ (e ∘ f) p = (fderiv ℝ (e ∘ A) (u p)).comp (fderiv ℝ u p) :=
    auN.fderiv_eq.trans (fderiv_comp p hJ hu)
  have hcol (k : Fin 2) : fderiv ℝ (e ∘ f) p (EuclideanSpace.single k 1) =
      fderiv ℝ (e ∘ A) (u p) (fderiv ℝ u p (EuclideanSpace.single k 1)) :=
    congrArg (fun D => D (EuclideanSpace.single k 1)) hder
  have hvalue : f p = A (u p) := heq.self_of_nhds
  change B (A (u p))
    (fderiv ℝ (e ∘ A) (u p) (fderiv ℝ u p (EuclideanSpace.single i 1)))
    (fderiv ℝ (e ∘ A) (u p) (fderiv ℝ u p (EuclideanSpace.single j 1))) = _
  rw [← hvalue, ← hcol i, ← hcol j]
  have h := k8N g e he B hdiag hf i j
  rw [hsymm (f p) (fderiv ℝ (e ∘ f) p (EuclideanSpace.single j 1))] at h
  linarith only [h]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem uuJ
    {I : Type*} (u : I → aW → ℝ) (V : I → Fin 2 → aW → ℝ)
    (b : I → ℝ → ℝ) (D : I → ℝ)
    (hV : ∀ j i, MemLp (V j i) 2 mu) (hb : ∀ j, Monotone (b j))
    (dj3 : ∀ j x, b j (x + c9) = b j x + D j)
    (ajN : ∀ j, ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * V j 0 p) + (∫ p in S, fderiv ℝ phi p e0 * u j p) =
        D j * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s))
    (csY : ∀ j, ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 1) = 0) →
      (∫ p in S, phi p * V j 1 p) + (∫ p in S, fderiv ℝ phi p e1 * u j p) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * b j x))
    {E : ℝ} (hE : ∀ j, (∫ p in S, (V j 0 p) ^ 2) + ∫ p in S, (V j 1 p) ^ 2 ≤ E) :
    EquicontinuousAt b 0 := by
  have hP : 0 < c9 := by unfold c9; positivity
  let R : ℝ := min (c9 / 4) (1 / 2)
  have hR : 0 < R := lt_min (by positivity) (by norm_num)
  have hRP : 2 * R < c9 := by
    have hh : R ≤ c9 / 4 := min_le_left _ _
    linarith
  have hR1 : R < 1 := (min_le_right _ _).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  let C : ℝ := 8 * ((∫ p, (fderiv ℝ (bg6 0 1) p e0) ^ 2) +
    ∫ p, (fderiv ℝ (bg6 0 1) p e1) ^ 2)
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (by norm_num) (add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
      (integral_nonneg (fun _ => sq_nonneg _)))
  apply Metric.equicontinuousAt_iff.mpr
  intro eps oQ
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (C * E / eps ^ 2))
  have aF8 : 0 < N := by
    have hh : (0 : ℝ) < N := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hN)
    exact_mod_cast hh
  have d6D : C * E / N < eps ^ 2 := by
    apply (div_lt_iff₀ (by exact_mod_cast aF8 : (0 : ℝ) < N)).mpr
    have hh := (div_lt_iff₀ (sq_pos_of_pos oQ)).mp ((le_max_right _ _).trans_lt hN)
    nlinarith
  let d := bAg R N / 2
  have hd : 0 < d := half_pos (dmF hR N)
  refine ⟨d, hd, ?_⟩
  intro y hy j
  have o8 := usN (u j) (V j) (b j) (D j)
    (hV j) (hb j) (dj3 j) (ajN j) (csY j) hR hRP hR1 aF8
  have dMB : (b j d - b j (-d)) ^ 2 < eps ^ 2 := by
    have hbound := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hE j) hC) (Nat.cast_nonneg N)
    exact (o8.trans hbound).trans_lt d6D
  have hspan : b j d - b j (-d) < eps := by nlinarith
  have hy' := abs_lt.mp (show |y| < d by simpa only [Real.dist_eq, sub_zero] using hy)
  have hlx := hb j (show -d ≤ 0 by linarith)
  have hxu := hb j (show 0 ≤ d by linarith)
  have hly := hb j (show -d ≤ y by linarith)
  have hyu := hb j (show y ≤ d by linarith)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
theorem uuK
    (b : ℝ → ℝ) {T D : ℝ} (hT : 0 < T)
    (hp : ∀ x, b (x + T) = b x + D)
    (h0 : Qu b 0) (hI : Qi b (Ioo (0 : ℝ) T)) : Qk b := by
  let f : ℝ → ℝ := fun x => b x - D / T * x
  have hf : Function.Periodic f T := by
    intro x
    dsimp only [f]
    rw [hp]
    field_simp
    ring
  have hf0 : Qu f 0 := h0.sub (continuousAt_const.mul continuousAt_id)
  have hfI : Qi f (Ioo (0 : ℝ) T) :=
    hI.sub (continuous_const.mul continuous_id).continuousOn
  have hfc : Qk f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let k : ℤ := ⌊x / T⌋
    let y := x - (k : ℝ) * T
    have hy0 : 0 ≤ y := by
      have hh := (le_div_iff₀ hT).mp (Int.floor_le (x / T))
      dsimp only [y, k]
      linarith
    have hyT : y < T := by
      have hh := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x / T))
      dsimp only [y, k]
      linarith
    have hfy : Qu f y := by
      rcases eq_or_lt_of_le hy0 with heq | hpos
      · simpa only [← heq] using hf0
      · exact (hfI y ⟨hpos, hyT⟩).continuousAt (Ioo_mem_nhds hpos hyT)
    have hshift : Qu (fun z : ℝ => f (z - (k : ℝ) * T)) x :=
      hfy.comp_of_eq (show ContinuousAt (fun z : ℝ => z - (k : ℝ) * T) x from
        continuousAt_id.sub continuousAt_const) rfl
    have heq : (fun z : ℝ => f (z - (k : ℝ) * T)) = f :=
      funext (hf.int_mul k).sub_eq
    rwa [heq] at hshift
  have heq : b = fun x => f x + D / T * x := by ext x; dsimp only [f]; ring
  rw [heq]
  exact hfc.add (continuous_const.mul continuous_id)
theorem k9A
    (u : aW → ℝ) (V : Fin 2 → aW → ℝ) (b : ℝ → ℝ) (D : ℝ)
    (hV : ∀ i, MemLp (V i) 2 mu) (hb : Monotone b)
    (dj3 : ∀ x, b (x + c9) = b x + D)
    (ajN : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * V 0 p) + (∫ p in S, fderiv ℝ phi p e0 * u p) =
        D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s))
    (csY : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 1) = 0) →
      (∫ p in S, phi p * V 1 p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * b x)) :
    Qk b := by
  have heq := uuJ
    (I := Unit) (fun _ => u) (fun _ => V) (fun _ => b) (fun _ => D)
    (fun _ => hV) (fun _ => hb) (fun _ => dj3)
    (fun _ => ajN) (fun _ => csY) (fun _ => le_rfl)
  apply uuK b
    (by unfold c9; positivity) dj3 (heq.continuousAt ())
  apply utg u V b hV hb _ csY
  intro phi jw hleft hright
  have h := ajN phi jw (fun s _ => by rw [hright, hleft])
  simpa only [hright, integral_zero, mul_zero] using h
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
variable {E : Type*} [Qe E] [Ja ℝ E] [CompleteSpace E]
local notation "circleMu" => volume.restrict (Icc (0 : ℝ) c9)
theorem umW
    (w : ℕ → ℝ → E) (hw : ∀ j, Qg ℝ 1 (w j))
    (hwp : ∀ j, Function.Periodic (w j) c9)
    (U v : ℝ → E) (hUp : Function.Periodic U c9)
    (hvp : Function.Periodic v c9) (hv : MemLp v 2 circleMu)
    (huni : Qn w U atTop (Icc (0 : ℝ) c9))
    (hder : Tendsto (fun j => ∫ x in Icc (0 : ℝ) c9,
      ‖deriv (w j) x - v x‖ ^ 2) atTop (𝓝 0)) (a : ℝ) :
    MemLp (fun x => v (x + a)) 2 circleMu ∧
      Qn (fun j x => w j (x + a)) (fun x => U (x + a))
        atTop (Icc (0 : ℝ) c9) ∧
      Tendsto (fun j => ∫ x in Icc (0 : ℝ) c9,
        ‖deriv (fun t => w j (t + a)) x - v (x + a)‖ ^ 2) atTop (𝓝 0) ∧
      (∀ x ∈ Icc (0 : ℝ) c9,
        U (x + a) - U a = ∫ t in (0 : ℝ)..x, v (t + a)) ∧
      (∫ x in Icc (0 : ℝ) c9, ‖v (x + a)‖ ^ 2) =
        ∫ x in Icc (0 : ℝ) c9, ‖v x‖ ^ 2 := by
  have hT : 0 < c9 := by unfold c9; positivity
  have hva := umX hT hvp hv a
  have ahv := ovX hwp hUp huni
  have jvj : Qn (fun j x => w j (x + a)) (fun x => U (x + a))
      atTop (Icc (0 : ℝ) c9) :=
    (ahv.comp (fun x => x + a)).tendstoUniformlyOn
  have p8 (j : ℕ) : Function.Periodic (fun x => ‖deriv (w j) x - v x‖ ^ 2)
      c9 := by
    intro x
    dsimp only
    rw [oxQ (hwp j) x, hvp x]
  have yJ (j : ℕ) : (∫ x in Icc (0 : ℝ) c9,
      ‖deriv (fun t => w j (t + a)) x - v (x + a)‖ ^ 2) =
        ∫ x in Icc (0 : ℝ) c9, ‖deriv (w j) x - v x‖ ^ 2 := by
    simp_rw [deriv_comp_add_const]
    exact oxR hT (p8 j) a
  have jvk : Tendsto (fun j => ∫ x in Icc (0 : ℝ) c9,
      ‖deriv (fun t => w j (t + a)) x - v (x + a)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [yJ] using hder
  have hwa (j : ℕ) : Qg ℝ 1 (fun t => w j (t + a)) :=
    (hw j).comp (contDiff_id.add contDiff_const)
  refine ⟨hva, jvj, jvk, ?_, ?_⟩
  · have hh := ouC
      (fun j t => w j (t + a)) (fun j => deriv (fun t => w j (t + a)))
      (fun j => (hwa j).continuous_deriv (by simp))
      (fun j t => ((hwa j).differentiable (by simp) t).hasDerivAt) hT
      (fun t => v (t + a)) (fun t => U (t + a)) hva jvk jvj
    simpa only [zero_add] using hh
  · exact oxR (f := fun x => ‖v x‖ ^ 2) hT
      (fun x => congrArg (fun z : E => ‖z‖ ^ 2) (hvp x)) a
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT
open Proofs.lT Poincare.Analysis.Sobolev.Weak
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {gamma : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => ball (0 : aW) 1
namespace cfO
def affineMap (A : cfO (n := n) e gamma) (a : aW) (r : ℝ) :
    aW → M := A.map ∘ czV a r
def dmv (A : cfO (n := n) e gamma) (a : aW) (r : ℝ)
    (i : Fin 2) (p : aW) : E := r⁻¹ • A.column i (czV a r p)
theorem ovT (A : cfO (n := n) e gamma)
    (a : aW) {r : ℝ} (hr : 0 < r) :
    MemLp (e ∘ A.affineMap a r) 2 (volume.restrict (ball a r)) :=
  juQ A.a5r a hr
theorem ovU (A : cfO (n := n) e gamma)
    (a : aW) {r : ℝ} (hr : 0 < r) (i : Fin 2) :
    MemLp (A.dmv a r i) 2 (volume.restrict (ball a r)) :=
  (juQ (Lp.memLp (A.column i)) a hr).const_smul r⁻¹
theorem uh5 (A : cfO (n := n) e gamma)
    (a : aW) {r : ℝ} (hr : 0 < r) (i : Fin 2) :
    ∀ᵐ p ∂volume.restrict (ball a r),
      A.dmv a r i p ∈ range (mfderiv (𝓡 n) (𝓡 m) e (A.affineMap a r p)) := by
  have ht := (uhT a hr).ae (A.tangent i)
  filter_upwards [ht] with p hp
  obtain ⟨v, hv⟩ := hp
  refine ⟨r⁻¹ • v, ?_⟩
  change mfderiv (𝓡 n) (𝓡 m) e (A.map (czV a r p)) (r⁻¹ • v) = _
  rw [map_smul, hv]
  rfl
theorem uh6 (A : cfO (n := n) e gamma)
    (a : aW) {r : ℝ} (hr : 0 < r)
    (phi : aW → ℝ) (jw : Qg ℝ 1 phi) (i : Fin 2) :
    (∫ p in ball a r, phi p • A.dmv a r i p) +
      (∫ p in ball a r, fderiv ℝ phi p (EuclideanSpace.single i 1) •
        e (A.affineMap a r p)) =
      r • ∫ t in Icc (-Real.pi) Real.pi,
        lO t i • (phi (a + r • lO t) • e (gamma t)) := by
  let psi := fun z : aW => phi (a + r • z)
  have aad : Qg ℝ 1 psi :=
    jw.comp (contDiff_const.add (contDiff_id.const_smul r))
  have hd (z : aW) : fderiv ℝ psi z (EuclideanSpace.single i 1) =
      r * fderiv ℝ phi (a + r • z) (EuclideanSpace.single i 1) := by
    rw [show psi = (fun z : aW => phi (a + r • z)) from rfl, q6.dxz]
    rfl
  have hleft : (∫ p in ball a r, phi p • A.dmv a r i p) =
      r • ∫ z in S, psi z • A.column i z := by
    rw [h7d _ a hr, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [dmv, h7c a hr, smul_smul, psi]
    congr 1
    field_simp [hr.ne']
  have hright : (∫ p in ball a r, fderiv ℝ phi p (EuclideanSpace.single i 1) •
        e (A.affineMap a r p)) =
      r • ∫ z in S, fderiv ℝ psi z (EuclideanSpace.single i 1) • e (A.map z) := by
    rw [h7d _ a hr, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [affineMap, Function.comp_apply, h7c a hr, hd, smul_smul]
    congr 1
    ring
  rw [hleft, hright, ← smul_add, A.green psi aad i]
theorem uh7 (A : cfO (n := n) e gamma)
    (a : aW) {r : ℝ} (hr : 0 < r)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) :
    (∫ p in ball a r,
      (B (A.affineMap a r p) (A.dmv a r 0 p) (A.dmv a r 0 p) +
        B (A.affineMap a r p) (A.dmv a r 1 p) (A.dmv a r 1 p)) / 2) =
      A.energy B := by
  rw [h7d _ a hr]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [affineMap, dmv, Function.comp_apply, h7c a hr,
    map_smul, smul_apply, smul_eq_mul]
  field_simp [hr.ne']
end cfO
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory Metric Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [CompactSpace M] [T2Space M]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "circleMu" => volume.restrict (Icc (0 : ℝ) c9)
theorem uh8
    (g : RiemannianMetric n M) (e : M → E) (he : Qy (𝓡 n) (𝓡 m) 1 e)
    (hei : IsEmbedding e) (yA : q6.aKE (n := n) e) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gamma : ℝ → M), Qk gamma → Function.Periodic gamma c9 →
        (∀ x ∈ Icc (0 : ℝ) c9, dist (e (gamma x)) (e (gamma 0)) < delta) →
        ∀ (w : ℕ → ℝ → E),
          (∀ j, Qg ℝ 1 (w j)) → (∀ j, Function.Periodic (w j) c9) →
          Qn w (e ∘ gamma) atTop (Icc (0 : ℝ) c9) →
          ∀ v : ℝ → E, MemLp v 2 circleMu →
            Tendsto (fun j => ∫ x in Icc (0 : ℝ) c9,
              ‖deriv (w j) x - v x‖ ^ 2) atTop (𝓝 0) →
            ∃ A : cfO (n := n) e gamma,
              ∀ i, ‖A.column i‖ ^ 2 ≤ C * ∫ x in Icc (0 : ℝ) c9, ‖v x‖ ^ 2 := by
  classical
  choose U C hU hp hC aAc using uh9 g e he yA
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun q _ => mem_iUnion.mpr ⟨q, hp q⟩)
  choose V hV hpre using fun p => hei.isInducing.isOpen_iff.mp (hU p)
  have hcover : range e ⊆ ⋃ p : (↑T : Set M), V p.1 := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨p, hpT, hq⟩ := mem_iUnion₂.mp (hT (mem_univ q))
    refine mem_iUnion.mpr ⟨⟨p, hpT⟩, ?_⟩
    change q ∈ e ⁻¹' V p
    rw [hpre p]
    exact hq
  obtain ⟨delta, hdelta, hball⟩ := lebesgue_number_lemma_of_metric
    (isCompact_range he.continuous) (fun p : (↑T : Set M) => hV p.1) hcover
  refine ⟨delta, hdelta, ∑ p ∈ T, C p, Finset.sum_nonneg (fun p _ => hC p), ?_⟩
  intro gamma kN cQu cQ w hw hwP hlim v hv hder
  obtain ⟨p, a5s⟩ := hball (e (gamma 0)) (mem_range_self _)
  have hP : 0 < c9 := by unfold c9; positivity
  have ckl (x : ℝ) : gamma x ∈ U p.1 := by
    let y := toIcoMod hP 0 x
    have hy : y ∈ Icc (0 : ℝ) c9 :=
      Ico_subset_Icc_self (toIcoMod_mem_Ico' hP x)
    have hxy : gamma y = gamma x := by
      simpa only [y, toIcoMod, neg_smul, sub_eq_add_neg] using
        (cQu.zsmul (-toIcoDiv hP 0 x)) x
    rw [← hxy, ← hpre p.1]
    exact a5s (cQ y hy)
  obtain ⟨A, hA⟩ := aAc p.1 gamma kN cQu ckl w hw hwP hlim v hv hder
  refine ⟨A, fun i => (hA i).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun q _ => hC q) p.2)
    (integral_nonneg fun x => sq_nonneg ‖v x‖)
theorem uia
    (g : RiemannianMetric n M) (e : M → E) (he : Qy (𝓡 n) (𝓡 m) 1 e)
    (hei : IsEmbedding e) (yA : q6.aKE (n := n) e) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gamma : ℝ → M), Qk gamma → Function.Periodic gamma c9 →
        ∀ (w : ℕ → ℝ → E),
          (∀ j, Qg ℝ 1 (w j)) → (∀ j, Function.Periodic (w j) c9) →
          Qn w (e ∘ gamma) atTop (Icc (0 : ℝ) c9) →
          ∀ v : ℝ → E, MemLp v 2 circleMu →
            (∀ x ∈ Icc (0 : ℝ) c9,
              e (gamma x) - e (gamma 0) = ∫ t in (0 : ℝ)..x, v t) →
            Tendsto (fun j => ∫ x in Icc (0 : ℝ) c9,
              ‖deriv (w j) x - v x‖ ^ 2) atTop (𝓝 0) →
            (∫ x in Icc (0 : ℝ) c9, ‖v x‖ ^ 2) < epsilon →
            ∃ A : cfO (n := n) e gamma,
              ∀ i, ‖A.column i‖ ^ 2 ≤ C * ∫ x in Icc (0 : ℝ) c9, ‖v x‖ ^ 2 := by
  obtain ⟨delta, hdelta, C, hC, aAc⟩ :=
    uh8 g e he hei yA
  have hP : 0 < c9 := by unfold c9; positivity
  refine ⟨delta ^ 2 / c9, by positivity, C, hC, ?_⟩
  intro gamma hc p8 w hw hwP hlim v hv avp hder cQ
  apply aAc gamma hc p8 ?_ w hw hwP hlim v hv hder
  intro x hx
  have aao := juR (e ∘ gamma) v hv avp hx
  have hE := (lt_div_iff₀ hP).mp cQ
  rw [dist_eq_norm]
  change ‖e (gamma x) - e (gamma 0)‖ ^ 2 ≤
    c9 * ∫ t in Icc (0 : ℝ) c9, ‖v t‖ ^ 2 at aao
  nlinarith [norm_nonneg (e (gamma x) - e (gamma 0))]
theorem uib
    (g : RiemannianMetric n M) (e : M → E) (he : Qy (𝓡 n) (𝓡 m) 1 e)
    (hei : IsEmbedding e) (yA : q6.aKE (n := n) e)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qk B) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gamma : ℝ → M), Qk gamma → Function.Periodic gamma c9 →
        ∀ (w : ℕ → ℝ → E),
          (∀ j, Qg ℝ 1 (w j)) → (∀ j, Function.Periodic (w j) c9) →
          Qn w (e ∘ gamma) atTop (Icc (0 : ℝ) c9) →
          ∀ v : ℝ → E, MemLp v 2 circleMu →
            (∀ x ∈ Icc (0 : ℝ) c9,
              e (gamma x) - e (gamma 0) = ∫ t in (0 : ℝ)..x, v t) →
            Tendsto (fun j => ∫ x in Icc (0 : ℝ) c9,
              ‖deriv (w j) x - v x‖ ^ 2) atTop (𝓝 0) →
            (∫ x in Icc (0 : ℝ) c9, ‖v x‖ ^ 2) < epsilon →
            ∃ A : cfO (n := n) e gamma,
              A.energy B ≤ C * ∫ x in Icc (0 : ℝ) c9, ‖v x‖ ^ 2 := by
  obtain ⟨epsilon, hepsilon, C, hC, aAc⟩ :=
    uia g e he hei yA
  have hbounded : Bornology.IsBounded (range B) := (isCompact_range hB).isBounded
  obtain ⟨K, hK⟩ := hbounded.exists_norm_le
  refine ⟨epsilon, hepsilon, max K 0 * C, mul_nonneg (le_max_right _ _) hC, ?_⟩
  intro gamma hc p8 w hw hwP hlim v hv avp hder cQ
  obtain ⟨A, hA⟩ := aAc gamma hc p8 w hw hwP hlim v hv avp hder cQ
  refine ⟨A, ?_⟩
  exact (A.uic B hB (le_max_right K 0)
    (fun q => (hK _ (mem_range_self q)).trans (le_max_left _ _)) hA).trans_eq (by ring)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT
theorem unI {E : Type*} (f : aW → E)
    (a : aW) (s : ℝ) (hs : s ≠ 0) :
    f ∘ aOu a s hs = fun z =>
      (f ∘ aIg s hs) ((aIg s hs).symm a + z) := by
  funext z
  simp only [Function.comp_apply, map_add, ContinuousLinearEquiv.apply_symm_apply]
  rfl
theorem oya {E : Type*} [Qe E] [Qp ℝ E]
    (f : aW → E) (a : aW) (s : ℝ) (hs : s ≠ 0) (p : aW) :
    fderiv ℝ (f ∘ aOu a s hs) p =
      fderiv ℝ (f ∘ aIg s hs) ((aIg s hs).symm a + p) := by
  rw [unI, fderiv_comp_add_left]
theorem unJ {E : Type*}
    [Qe E] [Qp ℝ E]
    (f : aW → E) (a : aW) (s : ℝ) (hs : s ≠ 0) (p : aW) :
    fderiv ℝ (fderiv ℝ (f ∘ aOu a s hs)) p =
      fderiv ℝ (fderiv ℝ (f ∘ aIg s hs))
        ((aIg s hs).symm a + p) := by
  have fO : fderiv ℝ (f ∘ aOu a s hs) = fun z =>
      fderiv ℝ (f ∘ aIg s hs) ((aIg s hs).symm a + z) :=
    funext (oya f a s hs)
  rw [fO, fderiv_comp_add_left]
theorem unK {E : Type*}
    [Qe E] [Qp ℝ E]
    (f : aW → E) (a : aW) (s : ℝ) (hs : s ≠ 0)
    {O : Set aW} {C : ℝ}
    (hgrowth : ∀ p ∈ aIg s hs ⁻¹' O,
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ (f ∘ aIg s hs)) p
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ ≤
        C * ∑ i : Fin 2, ‖fderiv ℝ (f ∘ aIg s hs) p
          (EuclideanSpace.single i 1)‖ ^ 2) :
    ∀ p ∈ aOu a s hs ⁻¹' O,
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ (f ∘ aOu a s hs)) p
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ ≤
        C * ∑ i : Fin 2, ‖fderiv ℝ (f ∘ aOu a s hs) p
          (EuclideanSpace.single i 1)‖ ^ 2 := by
  intro p hp
  simp only [unJ, oya]
  apply hgrowth
  change aIg s hs ((aIg s hs).symm a + p) ∈ O
  change a + aIg s hs p ∈ O at hp
  simpa only [map_add, ContinuousLinearEquiv.apply_symm_apply] using hp
theorem unL {n : ℕ} {M : Type*}
    [Qb M] [Qc (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (a : aW) (s : ℝ) (hs : s ≠ 0)
    {f : aW → M} {p : aW}
    (hf : Qq (𝓡 2) (𝓡 n) f (aOu a s hs p)) (i j : Fin 2) :
    xZ g (f ∘ aOu a s hs) p i j =
      aWo s i * aWo s j *
        xZ g f (aOu a s hs p) i j := by
  let dQ := aOu a s hs
  let D := aIg s hs
  have aaV : HasFDerivAt dQ D.toContinuousLinearMap p := D.hasFDerivAt.const_add a
  have hd := mfderiv_comp p hf
    (mdifferentiableAt_iff_differentiableAt.mpr aaV.differentiableAt)
  rw [mfderiv_eq_fderiv, aaV.fderiv] at hd
  have hv (i : Fin 2) : mfderiv (𝓡 2) (𝓡 n) (f ∘ dQ) p
      (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      aWo s i • mfderiv (𝓡 2) (𝓡 n) f (dQ p)
        (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    rw [hd]
    change mfderiv (𝓡 2) (𝓡 n) f (dQ p)
      (D (EuclideanSpace.basisFun (Fin 2) ℝ i)) = _
    rw [EuclideanSpace.basisFun_apply, h7I, map_smul]
  change g.inner (f (dQ p))
    (mfderiv (𝓡 2) (𝓡 n) (f ∘ dQ) p (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (mfderiv (𝓡 2) (𝓡 n) (f ∘ dQ) p (EuclideanSpace.basisFun (Fin 2) ℝ j)) = _
  rw [hv i, hv j]
  simp only [map_smul, smul_apply, smul_eq_mul]
  change _ = _ * _ * g.inner (f (dQ p)) _ _
  ring
theorem unM {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (a : aW) {r : ℝ} (hr : 0 < r)
    {f : aW → M} {p : aW}
    (hf : MDifferentiableAt (𝓡 2) (𝓡 n) f
      (aOu a (Real.sqrt r) (Real.sqrt_pos.mpr hr).ne' p))
    (abP : let q := aOu a (Real.sqrt r) (Real.sqrt_pos.mpr hr).ne' p
      r * xZ g f q 0 0 = r⁻¹ * xZ g f q 1 1 ∧
        xZ g f q 0 1 = 0) :
    let F := f ∘ aOu a (Real.sqrt r) (Real.sqrt_pos.mpr hr).ne'
    xZ g F p 0 0 = xZ g F p 1 1 ∧ xZ g F p 0 1 = 0 := by
  have hss : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  have his : (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ = r⁻¹ := by
    rw [← mul_inv_rev, hss]
  have hpair := unL g a (Real.sqrt r) (Real.sqrt_pos.mpr hr).ne' hf
  constructor
  · rw [hpair 0 0, hpair 1 1]
    simpa only [aWo, if_pos rfl, show (1 : Fin 2) ≠ 0 from by decide,
      if_true, if_false, hss, his] using abP.1
  · rw [hpair 0 1, abP.2, mul_zero]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory
open scoped Topology ContDiff
open Poincare.Analysis.Sobolev.Weak
namespace PoincareMT
theorem unP {m n : ℕ}
    {u : aW → EuclideanSpace ℝ (Fin m)}
    {V : Fin 2 → aW → EuclideanSpace ℝ (Fin m)}
    (a : aW) (s : ℝ) (hs : s ≠ 0) {rho R kappa : ℝ}
    (hR : 0 < R) (hk : 0 ≤ kappa)
    (hD : ‖(aIg s hs).toContinuousLinearMap‖ ≤ kappa)
    (cQ : kappa * (2 * R) < rho)
    (hu : ContinuousOn u (closedBall a rho))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict (ball a rho)))
    (aaj : ∀ i j, aaK i (fun p => V i p j) (fun p => u p j) (ball a rho))
    {H : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hH : ContDiff ℝ 1 H) {K : ℝ} (hK : 0 < K) (hDH : ∀ y, ‖fderiv ℝ H y‖ ≤ K) :
    let dQ := aOu a s hs
    let v := H ∘ (u ∘ dQ)
    let W := fun i p => fderiv ℝ H (u (dQ p)) (aWo s i • V i (dQ p))
    MemLp v 2 (volume.restrict (ball (0 : aW) (2 * R))) ∧
      (∀ i, MemLp (W i) 2 (volume.restrict (ball (0 : aW) (2 * R)))) ∧
      (∀ i j, aaK i (fun p => W i p j) (fun p => v p j)
        (ball (0 : aW) R)) ∧
      ContinuousOn v (closedBall (0 : aW) (2 * R)) := by
  let dQ := aOu a s hs
  let U := u ∘ dQ
  let V' := fun i p => aWo s i • V i (dQ p)
  have hmaps : MapsTo dQ (closedBall (0 : aW) (2 * R)) (ball a rho) :=
    oyb a s hs hk hD cQ
  have hsub : ball (0 : aW) (2 * R) ⊆ dQ ⁻¹' ball a rho :=
    fun p hp => hmaps (ball_subset_closedBall hp)
  have hU : ContinuousOn U (closedBall (0 : aW) (2 * R)) :=
    hu.comp dQ.continuous.continuousOn (fun p hp => ball_subset_closedBall (hmaps hp))
  have hcols (i : Fin 2) : MemLp (V' i) 2 (volume.restrict (ball (0 : aW) (2 * R))) := by
    have h := (unQ (hV i) a s hs).mono_measure
      (Measure.restrict_mono_set volume hsub)
    simpa +instances only [V', Pi.smul_apply, Function.comp_apply] using!
      h.const_smul (aWo s i)
  have hw (i : Fin 2) (j : Fin m) :
      aaK i (fun p => V' i p j) (fun p => U p j)
        (ball (0 : aW) (2 * R)) := by
    have h := (unR (aaj i j) a s hs).restrict isOpen_ball hsub
    simpa only [U, V', dQ, Function.comp_def, PiLp.smul_apply, smul_eq_mul] using h
  obtain ⟨hv, hW, hchain⟩ := ouK hR
    (by linarith : R < 2 * R) hU hcols hw hH hK hDH
  exact ⟨hv, hW, hchain, hH.continuous.comp_continuousOn hU⟩
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem ulZ {H : Plane → ℝ}
    (hHc : Qk H)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1) :
    ¬ ∃ c : ℝ, EqOn H (fun _ => c) aaP := by
  rintro ⟨c, hc⟩
  have hsurj := ulv hHc hinner o9
  obtain ⟨x, hx, hxval⟩ := hsurj (by norm_num : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1)
  obtain ⟨y, hy, bx2⟩ := hsurj (by norm_num : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1)
  have ul0 := hc hx
  have ul1 := hc hy
  dsimp only at ul0 ul1
  linarith
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem owb {H : Plane → ℝ} (hHc : Qk H)
    (hHs : Qo (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    {p : Plane} (hp : p ∈ aaP) :
    ∀ᶠ y in 𝓝[≠] p, fderiv ℝ H y ≠ 0 := by
  let C : Set aaP := {x | ∀ᶠ y in 𝓝 (x : Plane), fderiv ℝ H y = 0}
  let : PreconnectedSpace aaP :=
    Subtype.preconnectedSpace h7j.isPreconnected
  have hCopen : IsOpen C := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hx' : ∀ᶠ y in 𝓝 (x : Plane), fderiv ℝ H y = 0 := hx
    exact continuousAt_subtype_val.eventually hx'.eventually_nhds
  have bSD : IsClosed C := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hnot : ¬ ∀ᶠ y in 𝓝 (x : Plane), fderiv ℝ H y = 0 := hx
    have csR := owS D hHs ab7 x.property
    have hlocal := csR.resolve_left hnot
    rw [eventually_nhdsWithin_iff] at hlocal
    filter_upwards [continuousAt_subtype_val.eventually hlocal] with y hy
    intro hyC
    have hyzero : ∀ᶠ z in 𝓝 (y : Plane), fderiv ℝ H z = 0 := hyC
    by_cases heq : y = x
    · exact hx (heq ▸ hyC)
    · have hne : (y : Plane) ≠ (x : Plane) := fun h => heq (Subtype.ext h)
      exact hy hne hyzero.self_of_nhds
  have h7x : C = ∅ := by
    apply (isClopen_iff.mp ⟨bSD, hCopen⟩).resolve_right
    intro kL
    have hzero : EqOn (fderiv ℝ H) 0 aaP := by
      intro x hx
      have hc : (⟨x, hx⟩ : aaP) ∈ C := by rw [kL]; exact mem_univ _
      have hc' : ∀ᶠ y in 𝓝 x, fderiv ℝ H y = 0 := hc
      exact hc'.self_of_nhds
    have hdiff := (contMDiffOn_iff_contDiffOn.mp hHs).differentiableOn (by simp)
    exact ulZ hHc hinner o9
      (a5t.exists_is_const_of_fderiv_eq_zero
        h7j.isPreconnected hdiff hzero)
  apply (owS D hHs ab7 hp).resolve_left
  intro hlocal
  have hc : (⟨p, hp⟩ : aaP) ∈ C := hlocal
  rw [h7x] at hc
  exact hc
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff NNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {n : ℕ} {M : Type*} [MetricSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem uji
    (g : RiemannianMetric n M) (f : Plane → M) {O W K S : Set Plane}
    (hO : IsOpen O) (hW : IsOpen W) (hWO : W ⊆ O) (hWS : W ⊆ S)
    (hK : Qd K) (hKW : K ⊆ W) (hS : MeasurableSet S)
    (hf : Qi f O) (hlocal : dAs (n := n) f O)
    (aeW : IntegrableOn (abV g f) S) {eps : ℝ} (oQ : 0 < eps) :
    ∃ F : Plane → M,
      Qi F O ∧ dAs (n := n) F O ∧
      (∀ x, x ∉ W → F =ᶠ[𝓝 x] f) ∧
      (∀ x, Qs (𝓡 2) (𝓡 n) 1 f x → Qs (𝓡 2) (𝓡 n) 1 F x) ∧
      (∀ x ∈ K, Qs (𝓡 2) (𝓡 n) 1 F x) ∧
      (∀ x, dist (F x) (f x) < eps) ∧
      IntegrableOn (abV g F) S ∧
      (∫ x in S, abV g F x) < (∫ x in S, abV g f x) + eps := by
  classical
  obtain ⟨d, c, rho, margin, aby, jD, hrange, hcompact, hsupp, hcover, hvalid⟩ :=
    ujj (F := E) f hK hW hKW (hf.mono hWO)
  have hfinite : ∀ A : Finset (Fin d), ∀ delta : ℝ, 0 < delta → delta ≤ margin →
      ∃ F : Plane → M,
        Qi F O ∧ dAs (n := n) F O ∧
        (∀ i ∈ A, ∀ x, rho i =ᶠ[𝓝 x] 1 → Qs (𝓡 2) (𝓡 n) 1 F x) ∧
        (∀ x, Qs (𝓡 2) (𝓡 n) 1 f x → Qs (𝓡 2) (𝓡 n) 1 F x) ∧
        (∀ x, x ∉ W → F =ᶠ[𝓝 x] f) ∧
        (∀ x, dist (F x) (f x) < delta) ∧
        IntegrableOn (abV g F) S ∧
        (∫ x in S, abV g F x) <
          (∫ x in S, abV g f x) + delta := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro delta hdelta _
      exact ⟨f, hf, hlocal, by simp, fun _ hx => hx, fun _ _ => EventuallyEq.rfl,
        fun _ => by simpa using hdelta, aeW, by linarith⟩
    | @insert i A _ ih =>
      intro delta hdelta ae0Y
      obtain ⟨F, hFc, b0K, hFs, hFp, hFa, guj, hFI, hFA⟩ :=
        ih (delta / 2) (half_pos hdelta) (by linarith)
      obtain ⟨G, hGc, clx, hGa, hGp, hGs, fD7, hGI, hGA⟩ :=
        ujk g (chartAt E (c i))
          contMDiffOn_chart contMDiffOn_chart_symm F hO hFc b0K
          (jD i) (hcompact i) (hrange i) ((hsupp i).trans hWO)
          (hvalid F (fun x => (guj x).trans_le (by linarith)) i)
          hS ((hsupp i).trans hWS) hFI (half_pos hdelta)
      refine ⟨G, hGc, clx, ?_, (fun x hx => hGp x (hFp x hx)), ?_, ?_, hGI, ?_⟩
      · intro j hj x hx
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hGs x hx
        · exact hGp x (hFs j hj x hx)
      · intro x hx
        exact (hGa x (fun hxs => hx (hsupp i hxs))).trans (hFa x hx)
      · intro x
        exact (dist_triangle (G x) (F x) (f x)).trans_lt
          ((add_lt_add (fD7 x) (guj x)).trans_eq (add_halves delta))
      · linarith
  obtain ⟨F, hFc, b0K, hFs, hFp, hFa, guj, hFI, hFA⟩ :=
    hfinite Finset.univ (min margin eps) (lt_min aby oQ) (min_le_left _ _)
  refine ⟨F, hFc, b0K, hFa, hFp, ?_,
    (fun x => (guj x).trans_le (min_le_right _ _)), hFI,
    hFA.trans_le (add_le_add le_rfl (min_le_right _ _))⟩
  intro x hx
  obtain ⟨i, hi⟩ := hcover x hx
  exact hFs i (Finset.mem_univ i) x hi
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.Triangles
namespace PoincareMT
private theorem uIm {u w : d6}
    (hind : Qv ℝ (![u, w] : Fin 2 → d6)) :
    inner ℝ (ajJ u) w ≠ 0 := by
  let B := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
  have horth : inner ℝ (ajJ u) u = 0 := by
    rw [real_inner_comm]
    exact cZ9 _
  intro hw
  have hzero : (innerSL ℝ (ajJ u)).toLinearMap = 0 := by
    apply B.ext
    intro i
    fin_cases i <;>
      simp [B, coe_basisOfLinearIndependentOfCardEqFinrank, horth, hw]
  have hself : inner ℝ (ajJ u) (ajJ u) = 0 :=
    congrArg (fun f : d6 →ₗ[ℝ] ℝ => f (ajJ u)) hzero
  have hu : u = 0 := ajJ.injective (by simpa only [map_zero] using
    (inner_self_eq_zero.mp              hself))
  exact (hind.ne_zero (0 : Fin 2)) (by simpa using hu)
theorem oFH
    {gamma : ℝ → d6} (hg : Qg ℝ ∞ gamma) {T r : ℝ}
    (hinj : InjOn gamma (Icc 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {K U V : Set d6} (hK : Qd K)
    (kO : ∀ t ∈ Ioo (0 : ℝ) T, gamma t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = gamma '' Icc 0 T ∪ K) (hfV : frontier V = frontier U)
    (acX : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma t + z • ajJ (deriv gamma t) ∈ U)
    (hr : 0 < r) (hrT : r < T)
    (F : OpenPartialHomeomorph (ℝ × ℝ) d6)
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ F.source)
    (hF : Qj ℝ ∞ F F.source) (hFi : Qj ℝ ∞ F.symm F.target)
    (ahd : ∀ t : ℝ, F ((1 - t) * r, t * r) =
      (1 - t) • F (r, 0) + t • F (0, r))
    (hsub : F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ closure U)
    (terminal vertical : Bool)
    (mJ : ∀ s ∈ Icc (0 : ℝ) r,
      F (if vertical then (0, s) else (s, 0)) = gamma (if terminal then T - s else s)) :
    0 < inner ℝ (ajJ (deriv gamma (if terminal then T - r else r)))
      (if vertical then F (r, 0) - F (0, r) else F (0, r) - F (r, 0)) := by
  let b : ℝ → d6 := fun s => F (if vertical then (0, s) else (s, 0))
  let beta : ℝ → d6 := fun s => gamma (if terminal then T - s else s)
  let p := if terminal then T - r else r
  let d := if vertical then F (r, 0) - F (0, r) else F (0, r) - F (r, 0)
  have hp : p ∈ Ioo (0 : ℝ) T := by
    cases terminal
    · exact ⟨hr, hrT⟩
    · exact ⟨sub_pos.mpr hrT, sub_lt_self T hr⟩
  have hrI : r ∈ Icc (0 : ℝ) r := ⟨hr.le, le_rfl⟩
  have hbs : (if vertical then ((0 : ℝ), r) else (r, 0)) ∈ F.source := by
    apply hsource
    cases vertical <;> simp [hr.le]
  have hb : Qt ℝ b r := by
    have hdF := (hF.contDiffAt (F.open_source.mem_nhds hbs)).differentiableAt (by simp)
    cases vertical
    · exact hdF.comp r (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ)))
    · exact hdF.comp r ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)
  have aam : Qg ℝ ∞ beta := by
    cases terminal
    · exact hg
    · exact hg.comp (contDiff_const.sub contDiff_id)
  have hderiv : deriv b r = deriv beta r := by
    rw [← hb.derivWithin (uniqueDiffOn_Icc hr r hrI),
      ← ((aam.differentiable (by simp)) r).derivWithin (uniqueDiffOn_Icc hr r hrI)]
    exact derivWithin_congr mJ (mJ r hrI)
  have hind : Qv ℝ (![deriv b r, d] : Fin 2 → d6) := by
    obtain ⟨hl, hr', _⟩ := jxv F hF hFi hr hsource (fun t _ => ahd t)
    cases vertical
    · exact hl
    · exact hr'
  have hnonzero : inner ℝ (ajJ (deriv gamma p)) d ≠ 0 := by
    have h := uIm hind
    rw [hderiv] at h
    cases terminal
    · exact h
    · simpa only [beta, p, Bool.true_eq, ite_true, deriv_comp_const_sub,
        map_neg, inner_neg_left, neg_ne_zero] using h
  have hbase : (if vertical then F (0, r) else F (r, 0)) = gamma p := by
    cases vertical <;> exact mJ r hrI
  have erK : ∀ᶠ t in 𝓝[>] (0 : ℝ), gamma p + t • d ∈ closure U := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    cases vertical
    · apply hsub
      refine ⟨((1 - t) * r, t * r),
        ⟨mul_nonneg (sub_nonneg.mpr ht.2.le) hr.le,
          mul_nonneg ht.1.le hr.le, by dsimp; nlinarith⟩, ?_⟩
      rw [ahd, ← hbase]
      dsimp [d]
      module
    · apply hsub
      refine ⟨((1 - (1 - t)) * r, (1 - t) * r),
        ⟨by nlinarith [mul_nonneg ht.1.le hr.le],
          mul_nonneg (sub_nonneg.mpr ht.2.le) hr.le, by dsimp; nlinarith⟩, ?_⟩
      rw [ahd, ← hbase]
      dsimp [d]
      module
  exact leK hg hinj hp l7 hK (kO p hp)
    hU hV hdisj hfU hfV (acX p hp) hnonzero erK
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem uHv
    {gamma : ℝ → d6} (hg : Qg ℝ ∞ gamma) {A B p sigma : ℝ}
    (hinj : InjOn gamma (Icc A B)) (hp : p ∈ Ioo A B)
    (l7 : ∀ t ∈ Ioo A B, deriv gamma t ≠ 0)
    {K U V : Set d6} (hK : Qd K) (hpK : gamma p ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = gamma '' Icc A B ∪ K) (hfV : frontier V = frontier U)
    (oO : sigma = 1 ∨ sigma = -1)
    (acX : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      gamma p + r • (sigma • ajJ (deriv gamma p)) ∈ U)
    {w : d6} (hw : inner ℝ (sigma • ajJ (deriv gamma p)) w ≠ 0)
    (erK : ∀ᶠ r in 𝓝[>] (0 : ℝ), gamma p + r • w ∈ closure U) :
    0 < inner ℝ (sigma • ajJ (deriv gamma p)) w := by
  rcases oO with rfl | rfl
  · simp only [one_smul] at acX hw ⊢
    exact leK hg hinj hp l7 hK hpK
      hU hV hdisj hfU hfV acX hw erK
  · let eta : ℝ → d6 := fun t => gamma (A + B - t)
    have jh : Qg ℝ ∞ eta := hg.comp (contDiff_const.sub contDiff_id)
    have hinj' : InjOn eta (Icc A B) := by
      intro s hs t ht heq
      have he := hinj ⟨by linarith [hs.2], by linarith [hs.1]⟩
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ heq
      linarith
    have hpoint : eta (A + B - p) = gamma p := by simp [eta]
    have hderiv : deriv eta (A + B - p) = -deriv gamma p := by
      simp only [eta, deriv_comp_const_sub, sub_sub_cancel]
    have himage : eta '' Icc A B = gamma '' Icc A B := by
      change (gamma ∘ fun t => A + B - t) '' Icc A B = _
      rw [image_comp, image_const_sub_Icc]
      congr 2 <;> ring
    have h91 (t : ℝ) (ht : t ∈ Ioo A B) : deriv eta t ≠ 0 := by
      simp only [eta, deriv_comp_const_sub]
      exact neg_ne_zero.mpr (l7 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have cW : frontier U = eta '' Icc A B ∪ K := by rw [himage]; exact hfU
    have h92 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        eta (A + B - p) + r • ajJ (deriv eta (A + B - p)) ∈ U := by
      simpa only [hpoint, hderiv, map_neg, neg_one_smul] using acX
    have hw' : inner ℝ (ajJ (deriv eta (A + B - p))) w ≠ 0 := by
      simpa only [hderiv, map_neg, neg_one_smul] using hw
    have h := leK jh hinj'
      (show A + B - p ∈ Ioo A B from ⟨by linarith [hp.2], by linarith [hp.1]⟩)
      h91 hK (by simpa only [hpoint] using hpK) hU hV hdisj cW hfV h92 hw'
      (by simpa only [hpoint] using erK)
    simpa only [hderiv, map_neg, neg_one_smul] using h
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
theorem uPa
    (L : (ℝ × ℝ) ≃L[ℝ] d6)
    {f : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ} (hab : a < b)
    (B : ajc
      (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
      f a b ua wa ub wb ra rb)
    (right : Bool) {v d : d6}
    (hdir : (if right then L (ub, wb) else L (ua, wa)) = d)
    (azZ : ∃ speed : ℝ, 0 < speed ∧
      v = speed • L (1, deriv f (if right then b else a)))
    (adx : 0 < inner ℝ (ajJ v) d) :
    let p := L (if right then b else a, f (if right then b else a))
    ∃ (ell : d6 →L[ℝ] ℝ) (W : Set d6),
      IsOpen W ∧ p ∈ W ∧ ell d = 0 ∧
      (if right then 0 < ell v else ell v < 0) ∧
      ∀ z ∈ B.carrier ∩ W, ell (z - p) ≤ 0 := by
  intro p
  let N := innerSL ℝ (-ajJ d)
  have hker : N d = 0 := by
    change inner ℝ (-ajJ d) d = 0
    rw [inner_neg_left, real_inner_comm, cZ9, neg_zero]
  have alH : inner ℝ (-ajJ d) v = inner ℝ (ajJ v) d := by
    have h := cZ9 (v + d)
    simp only [map_add, inner_add_left, inner_add_right, cZ9] at h
    rw [inner_neg_left, real_inner_comm]
    have hc := real_inner_comm d (ajJ v)
    linarith
  have hNv : 0 < N v := by simpa only [N, innerSL_apply_apply, alH] using adx
  obtain ⟨speed, oM, hv⟩ := azZ
  have hpos : 0 < N (L (1, deriv f (if right then b else a))) := by
    rw [hv, map_smul, smul_eq_mul] at hNv
    exact (mul_pos_iff_of_pos_left oM).mp hNv
  obtain ⟨W, hW, hpW, hsep⟩ := uPy L hab B right N
    (hdir ▸ hker) hpos
  refine ⟨if right then N else -N, W, hW, hpW, ?_, ?_, hsep⟩
  · cases right <;> simp [hker]
  · cases right <;> simpa using hNv
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Triangles
namespace PoincareMT
theorem oG9
    {gamma : ℝ → d6} (hg : Qg ℝ ∞ gamma) {T r : ℝ} (hr : 0 < r)
    (F : OpenPartialHomeomorph (ℝ × ℝ) d6)
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ F.source)
    (hF : Qj ℝ ∞ F F.source) (hFi : Qj ℝ ∞ F.symm F.target)
    (ahd : ∀ t : ℝ, F ((1 - t) * r, t * r) =
      (1 - t) • F (r, 0) + t • F (0, r))
    (terminal vertical : Bool)
    (mJ : ∀ s ∈ Icc (0 : ℝ) r,
      F (if vertical then (0, s) else (s, 0)) = gamma (if terminal then T - s else s)) :
    ∃ (ell : d6 →L[ℝ] ℝ) (W : Set d6),
      IsOpen W ∧ gamma (if terminal then T - r else r) ∈ W ∧
      ell (deriv gamma (if terminal then T - r else r)) = (if terminal then -1 else 1) ∧
      ell (if vertical then F (r, 0) - F (0, r) else F (0, r) - F (r, 0)) = 0 ∧
      ∀ z ∈ W ∩ F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r},
        ell (z - gamma (if terminal then T - r else r)) ≤ 0 := by
  let b : ℝ → d6 := fun s => F (if vertical then (0, s) else (s, 0))
  let beta : ℝ → d6 := fun s => gamma (if terminal then T - s else s)
  have hrI : r ∈ Icc (0 : ℝ) r := ⟨hr.le, le_rfl⟩
  have hbs : (if vertical then ((0 : ℝ), r) else (r, 0)) ∈ F.source := by
    apply hsource
    cases vertical <;> simp [hr.le]
  have hb : Qt ℝ b r := by
    have hdF := (hF.contDiffAt (F.open_source.mem_nhds hbs)).differentiableAt (by simp)
    cases vertical
    · exact hdF.comp r (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ)))
    · exact hdF.comp r ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)
  have aam : Qg ℝ ∞ beta := by
    cases terminal
    · exact hg
    · exact hg.comp (contDiff_const.sub contDiff_id)
  have hderiv : deriv b r = deriv beta r := by
    rw [← hb.derivWithin (uniqueDiffOn_Icc hr r hrI),
      ← ((aam.differentiable (by simp)) r).derivWithin (uniqueDiffOn_Icc hr r hrI)]
    exact derivWithin_congr mJ (mJ r hrI)
  obtain ⟨ell, W, hnorm, hker, hW, hpW, _, hbound⟩ :=
    oIu F hF hFi hr hsource ahd vertical
  have hbase : (if vertical then F (0, r) else F (r, 0)) =
      gamma (if terminal then T - r else r) := by
    cases vertical <;> exact mJ r hrI
  have a3U : ell (deriv b r) = 1 := by cases vertical <;> exact hnorm
  rw [hderiv] at a3U
  refine ⟨ell, W, hW, hbase ▸ hpW, ?_, hker, ?_⟩
  · cases terminal
    · exact a3U
    · simp only [beta, ite_true, deriv_comp_const_sub, map_neg] at a3U
      dsimp
      linarith
  · intro z hz
    simpa only [hbase] using hbound z hz
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
theorem leS
    (G : RiemannianMetric 2 d6) (p : d6) :
    G.c7 (extChartAt (𝓡 2) p).symm = G.jd := by
  ext x v w
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
  change G.inner x (mfderiv (𝓡 2) (𝓡 2) id x v) (mfderiv (𝓡 2) (𝓡 2) id x w) =
    G.inner x v w
  rw [mfderiv_id]
  rfl
theorem leT
    (G H : RiemannianMetric 2 d6)
    {q : ℝ → d6} {S : Set ℝ}
    (ow : G.og q S)
    (d7 : ∀ t ∈ S, G.jd =ᶠ[𝓝 (q t)] H.jd) :
    H.og q S := by
  intro t ht
  obtain ⟨p, Q, W, hlocal⟩ := ow t ht
  have hQt : Q t = q t := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq] using hlocal.self_of_nhds.1.symm
  have dOW : Qu Q t := hlocal.self_of_nhds.2.2.1.continuousAt
  have hm : G.jd =ᶠ[𝓝 (Q t)] H.jd := by
    rw [hQt]
    exact d7 t ht
  have iJ : ∀ᶠ r in 𝓝 t,
      G.jd =ᶠ[𝓝 (Q r)] H.jd :=
    dOW.tendsto.eventually hm.eventually_nhds
  refine ⟨p, Q, W, ?_⟩
  filter_upwards [hlocal, iJ] with r hr hmr
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_⟩
  have ahj : ajp G.jd (Q r) (W r) (W r) =
      ajp H.jd (Q r) (W r) (W r) := by
    simp only [ajp, hmr.self_of_nhds, hmr.fderiv_eq]
  simpa only [leS, ahj] using hr.2.2.2
theorem oFL
    (G H : RiemannianMetric 2 d6) :
    IsOpen {p | G.jd =ᶠ[𝓝 p] H.jd} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  exact hp.eventually_nhds
theorem uIu
    (N : ajz) (G : RiemannianMetric 2 d6)
    (hG : ∀ p ∈ ap4,
      G.jd =ᶠ[𝓝 p] N.metric.jd)
    {u : ℝ × ℝ → d6} (hu : Qk u) {a b : ℝ}
    {J : Set ℝ} (hJ : IsOpen J) (hJsub : Icc (0 : ℝ) b ⊆ J)
    (himage : ∀ t ∈ Icc (0 : ℝ) b, u (a, t) ∈ ap4) :
    ∃ S I : Set ℝ, IsOpen S ∧ IsOpen I ∧ a ∈ S ∧ Icc (0 : ℝ) b ⊆ I ∧
      I ⊆ J ∧ ∀ s ∈ S, ∀ t ∈ I,
        G.jd =ᶠ[𝓝 (u (s, t))] N.metric.jd := by
  let Omega := {z : ℝ × ℝ |
    G.jd =ᶠ[𝓝 (u z)] N.metric.jd} ∩ (univ ×ˢ J)
  have aoV : IsOpen Omega :=
    ((oFL G N.metric).preimage hu).inter
      (isOpen_univ.prod hJ)
  have hsub : ({a} : Set ℝ) ×ˢ Icc (0 : ℝ) b ⊆ Omega := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hsa : s = a := mem_singleton_iff.mp hs
    subst s
    exact ⟨hG _ (himage t ht), mem_univ a, hJsub ht⟩
  obtain ⟨S, I, hS, hI, haS, hIcc, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc aoV hsub
  have ha : a ∈ S := haS (mem_singleton a)
  exact ⟨S, I, hS, hI, ha, hIcc,
    fun t ht => (hprod (show (a, t) ∈ S ×ˢ I from ⟨ha, ht⟩)).2.2,
    fun s hs t ht => (hprod (show (s, t) ∈ S ×ˢ I from ⟨hs, ht⟩)).1⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology Matrix
namespace PoincareMT
theorem uP6
    {a b : ℝ} (hinj : InjOn (r9 1) (Icc a b))
    {C U V : Set d6} (hC : Qd C)
    (kO : ∀ p ∈ Ioo a b, r9 1 p ∉ C)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = r9 1 '' Icc a b ∪ C)
    (hfV : frontier V = frontier U) (hsub : closure U ⊆ ap4)
    (e : d6 → d6) (he : Qk e)
    (normal : ℝ → d6)
    (hbase : ∀ p ∈ Ioo a b, e !₂[p, 0] = r9 1 p)
    (hderiv : ∀ p ∈ Ioo a b, HasDerivAt (fun t => e !₂[p, t]) (normal p) 0)
    (as2 : ∀ p ∈ Ioo a b, 0 < inner ℝ (r9 1 p) (normal p))
    {R : ℝ} (hR : 0 < R) (bhd : ℝ → ℝ)
    (aq5 : ∀ p ∈ Ioo a b, 0 < bhd p ∧
      (bhd p = R ∨ ‖e !₂[p, bhd p]‖ = 1 ∨
        ‖e !₂[p, bhd p]‖ = 2)) :
    ∃ height : ℝ → ℝ, Measurable height ∧
      (∀ p ∉ Ioo a b, height p = 0) ∧
      ∀ p ∈ Ioo a b, 0 < height p ∧ height p ≤ R ∧ height p ≤ bhd p ∧
        (∀ t ∈ Ioo (0 : ℝ) (height p), e !₂[p, t] ∈ U) ∧
        e !₂[p, height p] ∈ closure U ∧
        (height p = R ∨ e !₂[p, height p] ∈ frontier U) := by
  classical
  let P := Ioo a b
  let u : P × ℝ → d6 := fun z => e !₂[z.1.val, z.2]
  have hu : Continuous u := he.comp (by fun_prop)
  have c99 (p : P) : ∃ eta : ℝ, 0 < eta ∧
      ∀ t ∈ Ioo (0 : ℝ) eta, u (p, t) ∈ U := by
    exact uC7 hinj p.property hC
      (kO p p.property) hU hV hdisj hfU hfV hsub
      (hbase p p.property) (hderiv p p.property) (as2 p p.property)
  obtain ⟨h, hh, kS⟩ :=
    uAC hu hU hR c99
  let height : ℝ → ℝ := fun p => if hp : p ∈ Ioo a b then h ⟨p, hp⟩ else 0
  have uP7 : Measurable height :=
    hh.dite (g := fun _ => (0 : ℝ)) measurable_const measurableSet_Ioo
  have heq (p : ℝ) (hp : p ∈ Ioo a b) : height p = h ⟨p, hp⟩ := dif_pos hp
  refine ⟨height, uP7, ?_, ?_⟩
  · intro p hp
    exact dif_neg hp
  · intro p hp
    rw [heq p hp]
    have hs := kS ⟨p, hp⟩
    have hle := uPY hU hsub hs.2.1
      (aq5 p hp).1 hs.2.2.1 (aq5 p hp).2
    exact ⟨hs.1, hs.2.1, hle, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
open RiemannianMetric
theorem uFb (N : ajz) :
    ∃ (G : RiemannianMetric 2 d6)
      (normal : ℝ → d6) (u : ℝ × ℝ → d6),
      (∀ p ∈ ap4,
        G.jd =ᶠ[𝓝 p] N.metric.jd) ∧
      Qg ℝ ∞ normal ∧ Qg ℝ ∞ u ∧
      (∀ a, N.metric.inner (r9 1 a) (normal a) (normal a) = 1 ∧
        N.metric.inner (r9 1 a) (normal a)
          (jV (n := 2) (r9 1) a) = 0 ∧
        0 < inner ℝ (r9 1 a) (normal a)) ∧
      ∀ z : ℝ × ℝ, ∃ epsilon : ℝ, 0 < epsilon ∧ ∃ gamma : ℝ → d6,
        G.og gamma (Ioo (-epsilon) (1 + epsilon)) ∧
        gamma 0 = r9 1 z.1 ∧
        HasDerivAt gamma (z.2 • normal z.1) 0 ∧ gamma 1 = u z := by
  classical
  obtain ⟨G, hG, hex⟩ := uEC N
  obtain ⟨normal, hnormal, hn⟩ :=
    uFc N (by norm_num : (1 : ℝ) ≠ 0)
  choose epsilon hepsilon Gamma ahj using fun z : ℝ × ℝ =>
    hex (r9 1 z.1) (z.2 • normal z.1)
  let u : ℝ × ℝ → d6 := fun z => Gamma z 1
  have hu : Qg ℝ ∞ u := by
    apply contMDiff_iff_contDiff.mp
    intro z
    have ow : ∀ᶠ w in 𝓝 z, G.og (Gamma w) (Icc (0 : ℝ) 1) := by
      apply Eventually.of_forall
      intro w t ht
      exact (ahj w).1 t ⟨by linarith [hepsilon w, ht.1],
        by linarith [hepsilon w, ht.2]⟩
    apply gnS ow (convex_Icc (0 : ℝ) 1)
      (a := 0) (b := 1) (by norm_num) (by norm_num)
    · have heq : (fun w => Gamma w 0) = fun w => r9 1 w.1 :=
        funext (fun w => (ahj w).2.1)
      rw [heq]
      exact contMDiffAt_iff_contDiffAt.mpr
        ((bqB 1).contDiffAt.comp z contDiffAt_fst)
    · have heq : (fun w => deriv (fun t => extChartAt (𝓡 2) (Gamma z 0) (Gamma w t)) 0) =
          fun w => w.2 • normal w.1 := by
        funext w
        simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using
          (ahj w).2.2.deriv
      rw [heq]
      exact contDiffAt_snd.smul (hnormal.contDiffAt.comp z contDiffAt_fst)
  refine ⟨G, normal, u, hG, hnormal, hu, hn, ?_⟩
  intro z
  exact ⟨epsilon z, hepsilon z, Gamma z, (ahj z).1,
    (ahj z).2.1, (ahj z).2.2, rfl⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT
theorem uN1
    {alpha beta : ℝ → d6}
    (ha : Qg ℝ ∞ alpha) (hb : Qg ℝ ∞ beta)
    {a A B b c : ℝ} (haA : a < A) (hBb : B < b) (hc : 0 < c)
    (hai : InjOn alpha (Icc a A)) (hbi : InjOn beta (Icc B b))
    (j6 : alpha A = beta B) (hreg : deriv alpha A ≠ 0)
    (aks : deriv beta B = c • deriv alpha A)
    {K U V : Set d6} (hK : Qd K) (hpK : alpha A ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = (alpha '' Icc a A ∪ beta '' Icc B b) ∪ K)
    (hfV : frontier V = frontier U) :
    ∃ (phi : d6 → ℝ) (ell : d6 →L[ℝ] ℝ),
      HasFDerivAt phi ell (alpha A) ∧ phi (alpha A) = 0 ∧ ell ≠ 0 ∧
        (∀ᶠ z in 𝓝 (alpha A), z ∈ closure U ↔ 0 ≤ phi z) := by
  obtain ⟨L, h, X, W, _, hX, hh, hd, hW, hpW, r7⟩ :=
    oHU ha hb haA hBb hc hai hbi
      j6 hreg aks hK hpK
  apply uLd L hX hh hd
    hU hV hdisj hfV hW hpW
  · rw [hfU]
    exact Or.inl (Or.inl ⟨A, right_mem_Icc.mpr haA.le, rfl⟩)
  · intro z hz
    rw [hfU]
    exact r7 z hz
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem oFr
    {alpha beta : ℝ → d6}
    (ha : ContDiff ℝ ∞ alpha) (hb : ContDiff ℝ ∞ beta)
    {A0 A B B1 c eta : ℝ} (haA : A0 < A) (hBb : B < B1) (hc : 0 < c) (jh : 0 < eta)
    (hai : InjOn alpha (Icc A0 A)) (hbi : InjOn beta (Icc B B1))
    (j6 : alpha A = beta B) (hreg : deriv alpha A ≠ 0)
    (aks : deriv beta B = c • deriv alpha A)
    (nZ : ∀ s ∈ Icc A0 A, ∀ t ∈ Icc B B1,
      alpha s = beta t → s = A ∧ t = B)
    (l7 : ∀ t ∈ Ioo A0 A, deriv alpha t ≠ 0)
    {K U V : Set d6} (hK : IsCompact K) (hpK : alpha A ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = alpha '' Icc A0 A ∪ beta '' Icc B B1 ∪ K)
    (hfV : frontier V = frontier U)
    (acX : ∀ t ∈ Ioo A0 A, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      alpha t + r • ajJ (deriv alpha t) ∈ U) :
    let w := ajJ (deriv alpha A)
    ∃ epsilon > 0, epsilon < eta ∧ A0 < A - epsilon ∧ B + epsilon < B1 ∧
      ∃ (L R : d6 ≃L[ℝ] (ℝ × ℝ))
        (G H : OpenPartialHomeomorph ℝ ℝ) (f g : ℝ → ℝ)
        (hf : ContDiffOn ℝ ∞ f G.target) (hg : ContDiffOn ℝ ∞ g H.target)
        (P : aF9 f (G (A - epsilon)) (G A)
          (L w).1 (L w).2 (L w).1 (L w).2)
        (Q : aF9 g (H B) (H (B + epsilon))
          (R w).1 (R w).2 (R w).1 (R w).2),
        let S := P.aIh L.symm G.open_target hf
        let T := Q.aIh R.symm H.open_target hg
        ∃ delta > 0, delta ≤ P.radius ∧ delta ≤ Q.radius ∧
          0 < inner ℝ (ajJ (deriv alpha (A - epsilon))) w ∧
          0 < inner ℝ (ajJ (deriv beta (B + epsilon))) w ∧
          (Icc (A - epsilon) A ⊆ G.source ∧ StrictMonoOn G G.source ∧
            ContDiffOn ℝ ∞ G G.source ∧
            (∀ t ∈ G.source, L (alpha t) = (G t, f (G t))) ∧
            G '' Icc (A - epsilon) A = Icc (G (A - epsilon)) (G A) ∧
            Icc (G (A - epsilon)) (G A) ⊆ G.target) ∧
          (Icc B (B + epsilon) ⊆ H.source ∧ StrictMonoOn H H.source ∧
            ContDiffOn ℝ ∞ H H.source ∧
            (∀ t ∈ H.source, R (beta t) = (H t, g (H t))) ∧
            H '' Icc B (B + epsilon) = Icc (H B) (H (B + epsilon)) ∧
            Icc (H B) (H (B + epsilon)) ⊆ H.target) ∧
          ((fun t => S (t, 0)) '' Icc (0 : ℝ) 1 = alpha '' Icc (A - epsilon) A) ∧
          ((fun t => T (t, 0)) '' Icc (0 : ℝ) 1 = beta '' Icc B (B + epsilon)) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) delta,
            (t, z) ∈ S.source ∧ S (t, z) ∈ closure U ∧ (0 < z → S (t, z) ∈ U)) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) delta,
            (t, z) ∈ T.source ∧ T (t, z) ∈ closure U ∧ (0 < z → T (t, z) ∈ U)) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
            ∀ z y : ℝ, |z| < delta → |y| < delta →
              (t, z) ∈ S.source ∧ (s, y) ∈ T.source ∧
                (S (t, z) = T (s, y) → t = 1 ∧ s = 0)) ∧
          ∀ h k : ℝ → ℝ,
            (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t < delta) →
            (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ k t ∧ k t < delta) →
            ∀ r : ℝ, 0 ≤ r → r ∈ P.right.parameter.source → r ∈ Q.left.parameter.source →
              h 1 = P.right.parameter r → k 0 = Q.left.parameter r →
              S '' {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ h q.1} ∩
                T '' {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ k q.1} =
                  segment ℝ (alpha A) (alpha A + r • w) := by
  intro w
  have eN3 : ∀ᶠ t in 𝓝 A, alpha t ∉ K :=
    ha.continuous.continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds hpK)
  have fLY : ∀ᶠ t in 𝓝 B, beta t ∉ K :=
    hb.continuous.continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds (j6 ▸ hpK))
  obtain ⟨rA, hrA, lgC⟩ := Metric.mem_nhds_iff.mp eN3
  obtain ⟨rB, hrB, dlm⟩ := Metric.mem_nhds_iff.mp fLY
  let bound := min eta (min (min (A - A0) (B1 - B)) (min rA rB))
  have hbound : 0 < bound := lt_min jh
    (lt_min (lt_min (sub_pos.mpr haA) (sub_pos.mpr hBb)) (lt_min hrA hrB))
  obtain ⟨epsilon, hepsilon, heB, hleft, hright, _, _, hlocal⟩ :=
    oHL ha hb hbound hc j6 hreg aks
  have fMd : epsilon < eta := heB.trans_le (min_le_left _ _)
  have oHM : epsilon < min (A - A0) (B1 - B) :=
    heB.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have heR : epsilon < min rA rB :=
    heB.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have eN7 : A0 < A - epsilon := by have h := oHM.trans_le (min_le_left _ _); linarith
  have d69 : B + epsilon < B1 := by have h := oHM.trans_le (min_le_right _ _); linarith
  have cHL (t : ℝ) (ht : t ∈ Icc (A - epsilon) A) : alpha t ∉ K := by
    apply lgC
    rw [Metric.mem_ball, Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_lt
      (heR.trans_le (min_le_left _ _))
  have cAb (t : ℝ) (ht : t ∈ Icc B (B + epsilon)) : beta t ∉ K := by
    apply dlm
    rw [Metric.mem_ball, Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_lt
      (heR.trans_le (min_le_right _ _))
  have heA : A - epsilon < A := sub_lt_self _ hepsilon
  have heB' : B < B + epsilon := lt_add_of_pos_right _ hepsilon
  obtain ⟨L, R, G, H, f, g, hf, hg, P, Q, d, hd, hdP, hdQ,
      bIx, bFB, c0g, c0h, hsep, hinter⟩ :=
    uHn ha hb heA heB' (deriv alpha A) w
      (fun t ht => (hleft t ht).1) (fun t ht => (hright t ht).1)
      (fun t ht => (hleft t ht).2) (fun t ht => (hright t ht).2) j6 hlocal
  obtain ⟨rho, jD, hrd, bkB, a6D⟩ :=
    uHe ha.continuous hb.continuous
      eN7.le heA heB' d69.le hai hbi j6 nZ hK cHL cAb cW
      L R G H hf hg bIx.1 bIx.2.1 bIx.2.2.2.1
      bIx.2.2.2.2.1 bIx.2.2.2.2.2
      bFB.1 bFB.2.1 bFB.2.2.2.1 bFB.2.2.2.2.1 bFB.2.2.2.2.2 P Q hd hsep
  have fLz : alpha (A - epsilon) ∉ beta '' Icc B B1 ∪ K := by
    rintro (⟨t, ht, heq⟩ | hp)
    · have he := (nZ _ ⟨eN7.le, heA.le⟩ t ht heq.symm).1
      exact heA.ne he
    · exact cHL _ (left_mem_Icc.mpr heA.le) hp
  have arA : frontier U = alpha '' Icc A0 A ∪ (beta '' Icc B B1 ∪ K) := by
    rw [cW, union_assoc]
  have h92 := oFE ha hai ⟨eN7, heA⟩
    l7 ((isCompact_Icc.image hb.continuous).union hK) fLz hU hV hUV arA hfV
    (acX _ ⟨eN7, heA⟩) (hleft _ (left_mem_Icc.mpr heA.le)).2
  have aM6 : L.symm (G A, f (G A)) = alpha A := by
    rw [← bIx.2.2.2.1 A (bIx.1 (right_mem_Icc.mpr heA.le)), L.symm_apply_apply]
  have aO8 : R.symm (H B, g (H B)) = alpha A := by
    rw [← bFB.2.2.2.1 B (bFB.1 (left_mem_Icc.mpr heB'.le)), R.symm_apply_apply, j6]
  have uNP : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      L.symm (G (A - epsilon), f (G (A - epsilon))) + r • L.symm ((L w).1, (L w).2) ∈ U := by
    rw [← bIx.2.2.2.1 _ (bIx.1 (left_mem_Icc.mpr heA.le))]
    simpa only [Prod.eta, L.symm_apply_apply] using h92
  obtain ⟨d7i, dAO⟩ := uG7
    L.symm R.symm G.open_target H.open_target hf hg P Q (w := w) aM6 aO8
    (by simp only [Prod.eta, L.symm_apply_apply])
    (by simp only [Prod.eta, R.symm_apply_apply]) hU jD bkB a6D uNP
  have kF : rho / 2 ≤ d := (half_le_self jD.le).trans hrd
  refine ⟨epsilon, hepsilon, fMd, eN7, d69,
    L, R, G, H, f, g, hf, hg, P, Q, rho / 2, half_pos jD,
    kF.trans hdP, kF.trans hdQ,
    (hleft _ (left_mem_Icc.mpr heA.le)).2, (hright _ (right_mem_Icc.mpr heB'.le)).2,
    bIx, bFB, c0g, c0h,
    d7i, dAO, ?_, ?_⟩
  · exact fun t ht s hs z y hz hy => hsep t ht s hs z y (hz.trans_le kF) (hy.trans_le kF)
  · intro h k hh hk
    exact hinter h k (fun t ht => ⟨(hh t ht).1, (hh t ht).2.trans_le kF⟩)
      (fun t ht => ⟨(hk t ht).1, (hk t ht).2.trans_le kF⟩)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT
theorem uN0
    {alpha beta : ℝ → d6}
    (ha : Qg ℝ ∞ alpha) (hb : Qg ℝ ∞ beta)
    {a A B b c : ℝ} (haA : a < A) (hBb : B < b) (hc : 0 < c)
    (hai : InjOn alpha (Icc a A)) (hbi : InjOn beta (Icc B b))
    (j6 : alpha A = beta B) (hreg : deriv alpha A ≠ 0)
    (aks : deriv beta B = c • deriv alpha A)
    {D U V : Set d6} (hD : Qd D) (hpD : alpha A ∉ D)
    (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (hfU : frontier U = (alpha '' Icc a A ∪ beta '' Icc B b) ∪ D)
    (hfV : frontier V = frontier U)
    {K : Set d6} (hK : IsClosed K)
    (bSL : closure (interior K) = K) (hKsub : K ⊆ closure U)
    (hpK : alpha A ∈ K) {N : Set d6} (hN : N ∈ 𝓝 (alpha A))
    (aHS : N ∩ frontier K ⊆ frontier U) :
    ∃ W : Set d6, IsOpen W ∧ alpha A ∈ W ∧ W ∩ closure U ⊆ K := by
  obtain ⟨L, h, X, W, _, hX, hh, _, hW, hpW, r7⟩ :=
    oHU ha hb haA hBb hc hai hbi
      j6 hreg aks hD hpD
  have ah0 : alpha A ∈ frontier U := by
    rw [hfU]
    exact Or.inl (Or.inl (mem_image_of_mem alpha (right_mem_Icc.mpr haA.le)))
  apply uLb L hX hh hU hV hd hfV
    hW hpW ah0 _ hK bSL hKsub hpK hN aHS
  intro z hz
  simpa only [hfU] using r7 z hz
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal Manifold ContDiff Bundle Matrix
namespace PoincareMT
theorem uNa
    {S : Set ℝ} (hS : MeasurableSet S) {height speed : ℝ → ℝ}
    (hh : Measurable height) (hs : Measurable speed) :
    (∫⁻ z in {z : d6 | z 0 ∈ S ∧ z 1 ∈ Icc 0 (height (z 0))},
      ENNReal.ofReal (speed (z 0))) =
      ∫⁻ s in S, ENNReal.ofReal (speed s) * ENNReal.ofReal (height s) := by
  let P : d6 → ℝ × ℝ := fun z => (z 0, z 1)
  have hP : MeasurePreserving P volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  let D : Set (ℝ × ℝ) := {z | z.1 ∈ S ∧ z.2 ∈ Icc 0 (height z.1)}
  let f : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (speed z.1)
  have hD : MeasurableSet D := (hS.preimage measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hh.comp measurable_fst)))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (hs.comp measurable_fst)
  change (∫⁻ z in P ⁻¹' D, f (P z)) = _
  rw [hP.setLIntegral_comp_preimage hD hf, ← lintegral_indicator hD]
  change (∫⁻ z, D.indicator f z ∂(volume : Measure ℝ).prod volume) = _
  rw [lintegral_prod _ (hf.indicator hD).aemeasurable]
  rw [← lintegral_indicator hS]
  apply lintegral_congr
  intro s
  by_cases hsS : s ∈ S
  · have heq : (fun t => D.indicator f (s, t)) =
        (Icc (0 : ℝ) (height s)).indicator (fun _ => ENNReal.ofReal (speed s)) := by
      funext t
      simp [D, f, hsS, Set.indicator]
    rw [heq, lintegral_indicator measurableSet_Icc]
    simp [hsS, lintegral_const, Real.volume_Icc, mul_comm]
  · have heq : (fun t => D.indicator f (s, t)) = fun _ : ℝ => 0 := by
      funext t
      simp [D, hsS]
    simp [heq, hsS]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace PoincareMT.M64.aES
open Poincare.Analysis.Sobolev
open Weak Euclidean aPG aOi
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Half" => acT 2
theorem uzs
    (k : ℕ) (B : apg 2 univ)
    {W V : Set Plane} (hW : IsOpen W) (hWc : Qd (closure W))
    (hV : IsOpen V) (hVc : Qd (closure V)) (hVW : closure V ⊆ W)
    {u f v : Plane → ℝ} (hu : ac4 (k + 2) 2 u (W ∩ Half))
    (hf : ac4 (k + 1) 2 f (W ∩ Half)) (hvc : Qk v)
    (hzero : ∀ z ∈ W, z 0 = 0 → v z = 0)
    (hv : v =ᵐ[volume.restrict (W ∩ Half)] afg 2 0 u (W ∩ Half))
    (heq : ∀ phi : Plane → ℝ, Qg ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ W ∩ Half →
      (∫ z in W ∩ Half, ∑ i, ∑ j,
        B.a z i j * afg 2 j u (W ∩ Half) z *
          fderiv ℝ phi z (EuclideanSpace.single i 1)) =
        ∫ z in W ∩ Half, f z * phi z) :
    ac4 (k + 2) 2 v (V ∩ Half) := by
  have hWH : IsOpen (W ∩ Half) := hW.inter ayw
  have hE7 : Qd (closure (W ∩ Half)) :=
    hWc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  have hv1 : awB 2 v (W ∩ Half) :=
    (h8H hWH hv).mpr (hu.bO8 0).aDZ
  obtain ⟨F, hF, hFeq⟩ := dN9.lbf
    k B hWH hE7 hu hf heq 0
  apply oCm k B hW hWc hV hVc hVW
    hvc hzero hv1 hF
  intro phi jw hpc hps
  rw [← hFeq phi jw hpc hps]
  apply integral_congr_ae
  have hp (i : Fin 2) := gu8 (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hWH hv i
  filter_upwards [eventually_all.mpr hp] with z hz
  simp only [hz]
theorem uyL
    (k : ℕ) {W V : Set Plane} (hW : IsOpen W) (hWc : Qd (closure W))
    (hV : IsOpen V) (hVc : Qd (closure V)) (hVW : closure V ⊆ W)
    {u f v : Plane → ℝ} (hu : ac4 (k + 2) 2 u (W ∩ Half))
    (hus : Qj ℝ 1 u (W ∩ Half)) (hf : ac4 (k + 1) 2 f (W ∩ Half))
    (hvc : Qk v) (hzero : ∀ z ∈ W, z 0 = 0 → v z = 0)
    (hv : ∀ z ∈ W ∩ Half, v z = fderiv ℝ u z (EuclideanSpace.single 0 1))
    (heq : ∀ phi : Plane → ℝ, Qg ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ W ∩ Half →
      (∫ z in W ∩ Half, ∑ i, afg 2 i u (W ∩ Half) z *
        fderiv ℝ phi z (EuclideanSpace.single i 1)) =
          ∫ z in W ∩ Half, f z * phi z) :
    ac4 (k + 3) 2 u (V ∩ Half) := by
  have hWH : IsOpen (W ∩ Half) := hW.inter ayw
  have hVH : IsOpen (V ∩ Half) := hV.inter ayw
  have hsub : V ∩ Half ⊆ W ∩ Half :=
    inter_subset_inter_left _ (subset_closure.trans hVW)
  have e9B : ∀ phi : Plane → ℝ, Qg ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ W ∩ Half →
      (∫ z in W ∩ Half, ∑ i, ∑ j,
        fKN.a z i j * afg 2 j u (W ∩ Half) z *
          fderiv ℝ phi z (EuclideanSpace.single i 1)) =
          ∫ z in W ∩ Half, f z * phi z := by
    intro phi jw hc hs
    simpa [fKN, Matrix.one_apply] using heq phi jw hc hs
  have hnormal : v =ᵐ[volume.restrict (W ∩ Half)] afg 2 0 u (W ∩ Half) := by
    have hc := fKt hWH hus
      (aXW hu.aDZ 0)
      (aMo hu.aDZ 0)
    filter_upwards [hc, ae_restrict_mem hWH.measurableSet] with z hz hzW
    exact (hv z hzW).trans hz.symm
  have dmI : ac4 (k + 2) 2 v (V ∩ Half) :=
    uzs k fKN hW hWc hV hVc hVW
      hu hf hvc hzero hnormal e9B
  have huV : ac4 2 2 u (V ∩ Half) :=
    (hu.le_of_le (by omega : 2 ≤ k + 2)).mono_set (by norm_num) hVH hsub
  have hn : afg 2 0 u (V ∩ Half) =ᵐ[volume.restrict (V ∩ Half)] v := by
    have hc := fKt hVH (hus.mono hsub)
      (aXW huV.aDZ 0)
      (aMo huV.aDZ 0)
    filter_upwards [hc, ae_restrict_mem hVH.measurableSet] with z hz hzV
    exact hz.trans (hv z (hsub hzV)).symm
  apply uyJ (k + 1) hVH huV
    (hf.mono_set (by norm_num) hVH hsub)
    ((bu0 (by norm_num) hVH hn).mpr dmI)
  intro phi jw hc hs
  have z8 := Poincare.Analysis.Elliptic.enZ hsub
    (a := fKN.a) (q := fun j => afg 2 j u (W ∩ Half))
    (fun _ _ => rfl) (fun _ _ _ => rfl) e9B phi jw hc hs
  simp only [fKN, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at z8
  rw [← z8]
  apply integral_congr_ae
  have hp (i : Fin 2) := fKR
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hVH hsub hu.aDZ i
  filter_upwards [eventually_all.mpr hp] with z hz
  simp only [hz]
end PoincareMT.M64.aES
end
end
section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Matrix.Norms.Elementwise
namespace Matrix
local instance : Ql (Matrix (Fin 2) (Fin 2) ℝ) :=
  inferInstanceAs (Ql (Fin 2 → Fin 2 → ℝ))
local instance : Qx (Matrix (Fin 2) (Fin 2) ℝ) :=
  inferInstanceAs (Qx (Fin 2 → Fin 2 → ℝ))
private theorem t7k :
    IsClosed {H : Matrix (Fin 2) (Fin 2) ℝ | H.PosSemidef} := by
  simp only [posSemidef_iff_dotProduct_mulVec, IsHermitian, ofPred_and, ofPred_forall]
  exact (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop))
private theorem t7l (C : ℝ) :
    Qd {H : Matrix (Fin 2) (Fin 2) ℝ | H.PosSemidef ∧ ‖H‖ ≤ C} := by
  simpa only [ofPred_inter_eq_sep, mem_closedBall_zero_iff, and_comm] using
    (isCompact_closedBall (0 : Matrix (Fin 2) (Fin 2) ℝ) C).inter_left
      t7k
private theorem orB
    (K H : Matrix (Fin 2) (Fin 2) ℝ) (hK : K.det ≠ 0) :
    Qu (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ =>
      cfJ p.1 p.2) (K, H) := by
  have hinv : Qu (fun p : Matrix (Fin 2) (Fin 2) ℝ ×
      Matrix (Fin 2) (Fin 2) ℝ => p.1⁻¹) (K, H) :=
    (continuousAt_matrix_inv K (by
      simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ hK))).comp continuousAt_fst
  have ht := (continuous_fst.mul continuous_snd).matrix_trace.continuousAt.comp
    (hinv.prodMk continuousAt_snd)
  exact (continuousAt_const.mul ht).mul
    (Real.continuous_sqrt.continuousAt.comp continuous_fst.matrix_det.continuousAt)
private theorem orC :
    Measurable (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ =>
      cfJ p.1 p.2) := by
  have hi : Measurable (fun K : Matrix (Fin 2) (Fin 2) ℝ => K⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact continuous_id.matrix_det.measurable.inv.smul
      continuous_id.matrix_adjugate.measurable
  have ht := (continuous_fst.mul continuous_snd).matrix_trace.measurable.comp
    ((hi.comp measurable_fst).prodMk measurable_snd)
  exact (measurable_const.mul ht).mul
    (Real.continuous_sqrt.measurable.comp continuous_fst.matrix_det.measurable)
private theorem orD (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ G H : Matrix (Fin 2) (Fin 2) ℝ,
      G.PosSemidef → ‖G‖ ≤ C → ‖H‖ ≤ C →
      ‖cfJ (G + δ • 1) H‖ ≤ B := by
  let S := {G : Matrix (Fin 2) (Fin 2) ℝ | G.PosSemidef ∧ ‖G‖ ≤ C}
  have hS : Qd S := t7l C
  have hc : Qi
      (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ =>
        cfJ (p.1 + δ • 1) p.2)
      (S ×ˢ closedBall 0 C) := by
    intro p hp
    have hmap : Qu (fun q : Matrix (Fin 2) (Fin 2) ℝ ×
        Matrix (Fin 2) (Fin 2) ℝ => (q.1 + δ • 1, q.2)) p :=
      (continuousAt_fst.add continuousAt_const).prodMk continuousAt_snd
    exact ((orB (p.1 + δ • 1) p.2
      (jtO p.1 hp.1.1 hδ).det_pos.ne').comp
        (f := fun q : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ =>
          (q.1 + δ • 1, q.2)) (x := p)
        hmap).continuousWithinAt
  obtain ⟨B, hB⟩ := (hS.prod (isCompact_closedBall 0 C)).exists_bound_of_continuousOn hc
  exact ⟨B, fun G H hG hGC hHC => hB (G, H)
    ⟨⟨hG, hGC⟩, mem_closedBall_zero_iff.mpr hHC⟩⟩
theorem ork
    {α : Type*} [Ql α] (μ : Measure α) [IsFiniteMeasure μ]
    (G H : α → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : AEStronglyMeasurable G μ) (hH : AEStronglyMeasurable H μ) {C : ℝ}
    (hGb : ∀ᵐ z ∂μ, (G z).PosSemidef ∧ ‖G z‖ ≤ C)
    (hHb : ∀ᵐ z ∂μ, ‖H z‖ ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun z => cfJ (G z + δ • 1) (H z)) μ := by
  obtain ⟨B, hB⟩ := orD C hδ
  have hpair : AEStronglyMeasurable
      (fun z => (G z + δ • (1 : Matrix (Fin 2) (Fin 2) ℝ), H z)) μ :=
    (hG.add aestronglyMeasurable_const).prodMk hH
  apply (integrable_const B).mono'
    (orC.comp_aemeasurable hpair.aemeasurable).aestronglyMeasurable
  filter_upwards [hGb, hHb] with z hz hHz
  exact hB (G z) (H z) hz.1 hz.2 hHz
theorem t6y
    {α : Type*} [Ql α] (μ : Measure α) [IsFiniteMeasure μ]
    (H : α → Matrix (Fin 2) (Fin 2) ℝ) (hH : AEStronglyMeasurable H μ) {C : ℝ}
    (hHb : ∀ᵐ z ∂μ, ‖H z‖ ≤ C) (δ : ℝ) :
    Integrable (fun z => Real.sqrt (H z + δ • 1).det) μ := by
  have hc : Qk (fun K : Matrix (Fin 2) (Fin 2) ℝ =>
      Real.sqrt (K + δ • 1).det) := by fun_prop
  have hcompact := isCompact_closedBall (0 : Matrix (Fin 2) (Fin 2) ℝ) C
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hc.continuousOn
  apply (integrable_const B).mono' (hc.comp_aestronglyMeasurable hH)
  filter_upwards [hHb] with z hz
  exact hB (H z) (mem_closedBall_zero_iff.mpr hz)
theorem t6x
    {α : Type*} [Ql α] (μ : Measure α) [IsFiniteMeasure μ]
    (H : α → Matrix (Fin 2) (Fin 2) ℝ)
    (hH : AEStronglyMeasurable H μ) {C : ℝ}
    (hHb : ∀ᵐ z ∂μ, (H z).PosSemidef ∧ ‖H z‖ ≤ C)
    (G : ℕ → α → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ n, AEStronglyMeasurable (G n) μ)
    (hGb : ∀ n, ∀ᵐ z ∂μ, (G n z).PosSemidef ∧ ‖G n z‖ ≤ C)
    (hlim : ∀ᵐ z ∂μ, Tendsto (fun n => G n z) atTop (𝓝 (H z)))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => ∫ z, cfJ (G n z + δ • 1) (H z) ∂μ)
      atTop (𝓝 (∫ z, cfJ (H z + δ • 1) (H z) ∂μ)) := by
  obtain ⟨B, hB⟩ := orD C hδ
  apply tendsto_integral_of_dominated_convergence (fun _ => B)
  · intro n
    have hpair : AEStronglyMeasurable
        (fun z => (G n z + δ • (1 : Matrix (Fin 2) (Fin 2) ℝ), H z)) μ :=
      ((hG n).add aestronglyMeasurable_const).prodMk hH
    exact (orC.comp_aemeasurable
      hpair.aemeasurable).aestronglyMeasurable
  · exact integrable_const B
  · intro n
    filter_upwards [hGb n, hHb] with z hz hHz
    exact hB (G n z) (H z) hz.1 hz.2 hHz.2
  · filter_upwards [hlim, hHb] with z hz hHz
    exact (orB (H z + δ • 1) (H z)
      (jtO (H z) hHz.1 hδ).det_pos.ne').tendsto.comp
        (f := fun n => (G n z + δ • (1 : Matrix (Fin 2) (Fin 2) ℝ), H z))
        ((hz.add tendsto_const_nhds).prodMk_nhds tendsto_const_nhds)
theorem t6w
    {α : Type*} [Ql α] (μ : Measure α) [IsFiniteMeasure μ]
    (H : α → Matrix (Fin 2) (Fin 2) ℝ)
    (hH : AEStronglyMeasurable H μ) {C : ℝ}
    (hHb : ∀ᵐ z ∂μ, ‖H z‖ ≤ C)
    (δ : ℕ → ℝ) (hδ : ∀ n, δ n ∈ Icc (0 : ℝ) 1)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, Real.sqrt (H z + δ n • 1).det ∂μ)
      atTop (𝓝 (∫ z, Real.sqrt (H z).det ∂μ)) := by
  have hc : Qk (fun p : Matrix (Fin 2) (Fin 2) ℝ × ℝ =>
      Real.sqrt (p.1 + p.2 • 1).det) := by fun_prop
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : Matrix (Fin 2) (Fin 2) ℝ) C).prod
    (isCompact_Icc : Qd (Icc (0 : ℝ) 1))).exists_bound_of_continuousOn hc.continuousOn
  apply tendsto_integral_of_dominated_convergence (fun _ => B)
  · intro n
    have hpair : AEStronglyMeasurable (fun z => (H z, δ n)) μ :=
      hH.prodMk aestronglyMeasurable_const
    exact hc.comp_aestronglyMeasurable (f := fun z => (H z, δ n)) hpair
  · exact integrable_const B
  · intro n
    filter_upwards [hHb] with z hz
    exact hB (H z, δ n) ⟨mem_closedBall_zero_iff.mpr hz, hδ n⟩
  · filter_upwards [] with z
    simpa only [Function.comp_apply, zero_smul, add_zero] using!
      (hc.tendsto (H z, 0)).comp (f := fun n => (H z, δ n))
        (tendsto_const_nhds.prodMk_nhds hlim)
end Matrix
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem t9M
    {n : ℕ} {M : Type u} [Qb M] [T2Space M]
    [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {a b : ℝ} {F : bY n M (Icc a b)}
    (hcompact : Qd (univ : Set M)) {circumference : ℕ → ℝ}
    (P : ∀ k, oY.ac5 F (circumference k))
    (c : ∀ k, ℝ → ℝ → (P k).charts.Point)
    (hc : ∀ k, aeE (P k).flow (c k))
    {r s C B₀ B₁ : ℝ} (hrs : r ≤ s) (hsub : Icc r s ⊆ Ioo a b)
    (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hRm : ∀ t ∈ Icc r s, ∀ q : M, (F.connection t).iQ q ≤ C)
    (hv : ∀ k t x, t ∈ Icc r s → oc (P k).flow (c k) t x ≤ B₀)
    (kq : ∀ k t x, t ∈ Icc r s → ah2 (P k).flow (c k) t x ≤ B₁)
    (q : C((Ioo r s ×ˢ (univ : Set ℝ) : Set (ℝ × ℝ)), M))
    (hpoint : ∀ z : (Ioo r s ×ˢ (univ : Set ℝ) : Set (ℝ × ℝ)),
      Tendsto (fun k => (c k z.1.2 z.1.1).1) atTop (𝓝 (q z))) :
    Tendsto (fun k => k54 (P k) (c k) (hc k) hsub)
      atTop (𝓝 q) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, q', hq'⟩ := osz
    hcompact (fun k => P (ns k)) (fun k => c (ns k)) (fun k => hc (ns k))
    hrs hsub hC hB₀ hB₁ hRm (fun k => hv (ns k)) (fun k => kq (ns k))
  have heq : q' = q := by
    ext z
    have h1 := ((continuous_eval_const z).tendsto q').comp hq'
    have h2 := (hpoint z).comp (hns.comp hms.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  exact ⟨ms, heq ▸ hq'⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
theorem ubh {circumference : ℝ}
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) (p : M) {t x : ℝ} (ht : t ∈ Icc a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    bAd F p (t, (chartAt (Qa ℝ (Fin n)) p) (c x t).1)
      (deriv (fun y => (chartAt (Qa ℝ (Fin n)) p) (c y t).1) x)
      (deriv (fun y => (chartAt (Qa ℝ (Fin n)) p) (c y t).1) x) =
      oc P.flow c t x ^ 2 * (1 - aoD P c t x ^ 2) := by
  have hd : deriv (fun y => (chartAt (Qa ℝ (Fin n)) p) (c y t).1) x =
      mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p) (c x t).1
        (jV (n := n) (fun y => (c y t).1) x) := by
    rw [k6i P c hc ht, map_smul]
    exact (gtR P c hc p ht hx).deriv
  rw [hd, gtN F p t hx]
  rw [← oY.cr6 F (fun y r => (c y r).1) t x]
  exact oth P c hc ht x
theorem ubi {circumference : ℝ}
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) (p : M) {t x : ℝ} (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    bAd F p (t, (chartAt (Qa ℝ (Fin n)) p) (c x t).1)
      (fderiv ℝ (bft P c p) (t, x) (0, 1)).2.1
      (fderiv ℝ (bft P c p) (t, x) (0, 1)).2.1 =
      oc P.flow c t x ^ 2 * (1 - aoD P c t x ^ 2) := by
  have hs := (fd8 P c hc p ht hx).differentiableAt
    (by simp)
  have hd := (hs.hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).hasDerivAt.deriv
  change deriv (fun y => bft P c p (t, y)) x =
    fderiv ℝ (bft P c p) (t, x) (0, 1) at hd
  rw [h6E P c hc p ht hx] at hd
  rw [← hd]
  exact ubh P c hc p (Ioo_subset_Icc_self ht) hx
theorem uau
    {circumference : ℕ → ℝ} (P : ∀ k, oY.ac5 F (circumference k))
    (c : ∀ k, ℝ → ℝ → (P k).charts.Point)
    (hc : ∀ k, aeE (P k).flow (c k)) (p : M)
    {Ω : Set (ℝ × ℝ)}
    (lC : ∀ k z, z ∈ Ω →
      (c k z.2 z.1).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    {Y : ℝ × ℝ → csE n}
    (nQ : ∀ m K, Qd K → K ⊆ Ω → Qn
      (fun k => iteratedFDeriv ℝ m (bft (P k) (c k) p))
      (iteratedFDeriv ℝ m Y) atTop K)
    {z : ℝ × ℝ} (hz : z ∈ Ω) (ht : z.1 ∈ Ioo a b)
    (hq : (Y z).2.1 ∈ (chartAt (Qa ℝ (Fin n)) p).target)
    (hv : 0 < (Y z).2.2.1) (hu : (Y z).2.2.2 = 0) :
    bAd F p (z.1, (Y z).2.1)
      (fderiv ℝ Y z (0, 1)).2.1 (fderiv ℝ Y z (0, 1)).2.1 = (Y z).2.2.1 ^ 2 ∧
      (fderiv ℝ Y z (0, 1)).2.1 ≠ 0 := by
  have ubj := (nQ 0 {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at
    (mem_singleton z)
  have h0 : Tendsto (fun k => bft (P k) (c k) p z) atTop
      (𝓝 (Y z)) := by
    have h := ((continuous_eval_const (fun _ : Fin 0 => (0, 0))).tendsto _).comp ubj
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using h
  have ubk := (nQ 1 {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at
    (mem_singleton z)
  have h1 : Tendsto (fun k =>
      (fderiv ℝ (bft (P k) (c k) p) z (0, 1)).2.1) atTop
      (𝓝 (fderiv ℝ Y z (0, 1)).2.1) := by
    have h := ((continuous_eval_const (fun _ : Fin 1 => (0, 1))).tendsto _).comp ubk
    simp only [Function.comp_def, iteratedFDeriv_one_apply] at h
    exact h.snd_nhds.fst_nhds
  have dxb : Tendsto (fun k => (z.1,
      (chartAt (Qa ℝ (Fin n)) p) (c k z.2 z.1).1)) atTop
      (𝓝 (z.1, (Y z).2.1)) := tendsto_const_nhds.prodMk_nhds h0.snd_nhds.fst_nhds
  have eMG := ((gtQ F p).continuousOn.continuousAt
    ((isOpen_Ioo.prod (chartAt (Qa ℝ (Fin n)) p).open_target).mem_nhds
      ⟨ht, hq⟩)).tendsto.comp dxb
  have heval : Qk (fun w :
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) ×
        EuclideanSpace ℝ (Fin n) => w.1 w.2 w.2) := by fun_prop
  have hleft := heval.continuousAt.tendsto.comp (eMG.prodMk_nhds h1)
  have hright : Tendsto (fun k => oc (P k).flow (c k) z.1 z.2 ^ 2 *
      (1 - aoD (P k) (c k) z.1 z.2 ^ 2)) atTop
      (𝓝 ((Y z).2.2.1 ^ 2 * (1 - (Y z).2.2.2 ^ 2))) :=
    (h0.snd_nhds.snd_nhds.fst_nhds.pow 2).mul
      (tendsto_const_nhds.sub (h0.snd_nhds.snd_nhds.snd_nhds.pow 2))
  have aap (k : ℕ) := ubi (P k) (c k) (hc k) p
    ht (lC k z hz)
  have heq := tendsto_nhds_unique hleft (hright.congr fun k => (aap k).symm)
  simp only [hu, zero_pow (by norm_num : 2 ≠ 0), sub_zero, mul_one] at heq
  refine ⟨heq, ?_⟩
  intro hzero
  simp only [hzero, map_zero] at heq
  exact (sq_pos_of_pos hv).ne' heq.symm
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T2Space M] {a b : ℝ} {F : bY n M (Icc a b)}
theorem osV {κ : Type*}
    {circumference : κ → ℝ} (P : ∀ k, oY.ac5 F (circumference k))
    (c : ∀ k, ℝ → ℝ → (P k).charts.Point) (p : M) {r s : ℝ}
    (hsub : Icc r s ⊆ Ioo a b) {K : Set M} (hK : Qd K)
    (hKs : K ⊆ (chartAt (Qa ℝ (Fin n)) p).source)
    (hbound : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ k t x, t ∈ Icc r s →
      ((P k).flow.metric t).cV (c k x t)
        (cao (P k).flow (c k) j t x) ≤ B)
    (N : ℕ) (hN : 0 < N) :
    ∃ C : Set (Fin N → Qa ℝ (Fin n) × ℝ), Qd C ∧
      (∀ z ∈ C, (z ⟨0, hN⟩).2 ∈ Ioo a b ∧
        (z ⟨0, hN⟩).1 ∈ (chartAt (Qa ℝ (Fin n)) p).target) ∧
      ∀ k t x, t ∈ Icc r s → (c k x t).1 ∈ K →
        (fun l : Fin N => dAa (P k) (c k) p l t x) ∈ C := by
  classical
  let E := Qa ℝ (Fin n)
  let e := chartAt E p
  let H : Set (E × ℝ) := (fun z : ℝ × E => (z.2, z.1)) '' (Icc r s ×ˢ (e '' K))
  have hH : Qd H := (isCompact_Icc.prod
    (hK.image_of_continuousOn (e.continuousOn.mono hKs))).image
      (continuous_snd.prodMk continuous_fst)
  have hHd : ∀ z ∈ H, z.2 ∈ Ioo a b ∧ z.1 ∈ e.target := by
    rintro z ⟨⟨t, y⟩, ⟨ht, q, hq, hqy⟩, rfl⟩
    refine ⟨hsub ht, ?_⟩
    change y ∈ e.target
    change e q = y at hqy
    rw [← hqy]
    exact e.map_source (hKs hq)
  choose B hB hb using fun j =>
    osW P c p hsub hK hKs hbound j
  let C : Set (Fin N → E × ℝ) :=
    {z | ∀ l : Fin N, z l ∈ Metric.closedBall 0 (B l)} ∩ (fun z => z ⟨0, hN⟩) ⁻¹' H
  have heval : Qk (fun z : Fin N → E × ℝ => z ⟨0, hN⟩) := continuous_apply _
  have hC : Qd C :=
    (isCompact_pi_infinite (fun l : Fin N => isCompact_closedBall (0 : E × ℝ) (B l))).inter_right
      (hH.isClosed.preimage heval)
  refine ⟨C, hC, fun z hz => hHd _ hz.2, ?_⟩
  intro k t x ht hx
  constructor
  · intro l
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hb l k t x ht hx
  · exact ⟨(t, e (c k x t).1), ⟨ht, ⟨_, hx, rfl⟩⟩, rfl⟩
theorem uaD {κ : Type*}
    {circumference : κ → ℝ} (P : ∀ k, oY.ac5 F (circumference k))
    (c : ∀ k, ℝ → ℝ → (P k).charts.Point) (p : M) {r s : ℝ}
    (hsub : Icc r s ⊆ Ioo a b) {K : Set M} (hK : Qd K)
    (hKs : K ⊆ (chartAt (Qa ℝ (Fin n)) p).source)
    (hbound : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ k t x, t ∈ Icc r s →
      ((P k).flow.metric t).cV (c k x t)
        (cao (P k).flow (c k) j t x) ≤ B)
    (hv : ∃ B : ℝ, 0 ≤ B ∧ ∀ k t x, t ∈ Icc r s →
      |oc (P k).flow (c k) t x| ≤ B) (j : ℕ) :
    ∃ C : Set (ℝ × (Fin (j + 2) → Qa ℝ (Fin n) × ℝ)), Qd C ∧
      C ⊆ h6C (a := a) (b := b) p j ∧
      ∀ k t x, t ∈ Icc r s → (c k x t).1 ∈ K →
        (oc (P k).flow (c k) t x,
          fun l : Fin (j + 2) => dAa (P k) (c k) p l t x) ∈ C := by
  obtain ⟨C, hC, hCd, hCr⟩ :=
    osV P c p hsub hK hKs hbound (j + 2) (by omega)
  obtain ⟨B, _hB, hb⟩ := hv
  refine ⟨Metric.closedBall 0 B ×ˢ C, (isCompact_closedBall 0 B).prod hC,
    fun z hz => hCd z.2 hz.2, ?_⟩
  intro k t x ht hx
  exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    using hb k t x ht, hCr k t x ht hx⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory Complex InnerProductSpace
open scoped Topology ContDiff
namespace PoincareMT.ak2
open amO
def bko {n : ℕ}
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (H N : ℂ → Qa ℝ (Fin n)) (w : ℂ → ℝ) (z : ℂ) :
    Qa ℝ (Fin n) :=
  w z • (toDual ℝ (Qa ℝ (Fin n))).symm
    (g.jd (H z) (N z))
theorem omv {n : ℕ}
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (H N : ℂ → Qa ℝ (Fin n)) (w : ℂ → ℝ)
    (z : ℂ) (v : Qa ℝ (Fin n)) :
    inner ℝ v (bko g H N w z) = w z * g.inner (H z) v (N z) := by
  rw [bko, inner_smul_right, real_inner_comm, toDual_symm_apply]
  rw [g.symm]
  rfl
theorem tTF {n : ℕ}
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    {H N : ℂ → Qa ℝ (Fin n)} {w : ℂ → ℝ}
    {K U : Set ℂ} (hK : Qd K) (hKU : UniqueDiffOn ℝ K)
    (hU : IsOpen U) (hUK : U ⊆ K)
    (hH : Qj ℝ 1 H K) (hw : Qj ℝ 1 w K)
    (hN : Qi N K) (hN1 : Qj ℝ 1 N U) (v : ℂ)
    (hDN : MemLp (fun z => fderiv ℝ N z v) 2 (volume.restrict (K ∩ U))) :
    Qi (bko g H N w) K ∧
      Qj ℝ 1 (bko g H N w) U ∧
      MemLp (fun z => fderiv ℝ (bko g H N w) z v)
        2 (volume.restrict (K ∩ U)) := by
  let E := Qa ℝ (Fin n)
  let R := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let q : ℂ → E × (E × ℝ) := fun z => (H z, N z, w z)
  let A : E × (E × ℝ) → E := fun p => p.2.2 • R (g.jd p.1 p.2.1)
  have hG : Qg ℝ 1 g.jd :=
    (contDiff_iff_contDiffAt.mpr g.afL).of_le (by simp)
  have hA : Qg ℝ 1 A :=
    (contDiff_snd.snd).smul
      (R.contDiff.comp ((hG.comp contDiff_fst).clm_apply contDiff_snd.fst))
  have hq : Qi q K := hH.continuousOn.prodMk (hN.prodMk hw.continuousOn)
  have hq1 : Qj ℝ 1 q U := (hH.mono hUK).prodMk (hN1.prodMk (hw.mono hUK))
  have hDH := fI4 hK hKU hU hUK hH v
  have hDw := fI4 hK hKU hU hUK hw v
  have z8 : MemLp (fun z => (fderiv ℝ H z v, fderiv ℝ N z v, fderiv ℝ w z v))
      2 (volume.restrict (K ∩ U)) :=
    memLp_prod_iff.mpr ⟨hDH, memLp_prod_iff.mpr ⟨hDN, hDw⟩⟩
  have hDq : MemLp (fun z => fderiv ℝ q z v) 2 (volume.restrict (K ∩ U)) := by
    apply z8.ae_eq
    filter_upwards [ae_restrict_mem (hK.measurableSet.inter hU.measurableSet)] with z hz
    have hHz := ((hH.mono hUK).contDiffAt (hU.mem_nhds hz.2)).differentiableAt one_ne_zero
    have hNz := (hN1.contDiffAt (hU.mem_nhds hz.2)).differentiableAt one_ne_zero
    have hwz := ((hw.mono hUK).contDiffAt (hU.mem_nhds hz.2)).differentiableAt one_ne_zero
    exact (congrArg (fun L : ℂ →L[ℝ] E × (E × ℝ) => L v)
      (hHz.hasFDerivAt.prodMk (hNz.hasFDerivAt.prodMk hwz.hasFDerivAt)).fderiv).symm
  have hcomp := jsc hK hU isOpen_univ hq hq1
    (mapsTo_univ _ _) hA.contDiffOn v hDq
  exact ⟨hA.continuous.comp_continuousOn hq, hA.comp_contDiffOn hq1, hcomp⟩
private theorem tTG
    {E : Type*} [Qe E] [Ja ℝ E]
    {T N : ℕ → ℝ → E} {U V : ℝ → E} {delta : ℕ → ℝ} {a b C L : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hd : ∀ n, 0 ≤ delta n) (hdt : Tendsto delta atTop (𝓝 0))
    (hT : ∀ n, ∀ t ∈ Icc a b, Qw ℝ 1 (T n) t)
    (hN : ∀ n, ∀ t ∈ Icc a b, Qw ℝ 1 (N n) t)
    (hU : ∀ t ∈ Icc a b, Qw ℝ 1 U t)
    (lZ : ∀ n, ∀ t ∈ Icc a b, ‖T n t - U t‖ ≤ C * Real.sqrt (delta n))
    (hbound : ∀ n, ∀ t ∈ Icc a b, ‖N n t‖ ≤ L)
    (tTH : ∀ t ∈ Icc a b, Tendsto (fun n => N n t) atTop (𝓝 (V t)))
    (zQ : Tendsto (fun n => delta n * ∫ t in a..b, ‖deriv (N n) t‖ ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in a..b, inner ℝ (deriv (T n) t) (N n t)) atTop
      (𝓝 (∫ t in a..b, inner ℝ (deriv U t) (V t))) := by
  let err := fun n => (∫ t in a..b, inner ℝ (deriv (T n) t) (N n t)) -
    ∫ t in a..b, inner ℝ (deriv U t) (N n t)
  have tTI : Tendsto (fun n => err n ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sq_nonneg (err n))
      (fun n => tS7 hab hC hL (hd n) (hT n) hU (hN n)
        (lZ n) (hbound n))
    have hh := (hdt.const_mul (8 * C ^ 2 * L ^ 2)).add
      (zQ.const_mul (2 * C ^ 2 * (b - a)))
    have heq : (fun n =>
        2 * C ^ 2 * delta n * (4 * L ^ 2 + (b - a) * ∫ t in a..b, ‖deriv (N n) t‖ ^ 2)) =
        (fun n => 8 * C ^ 2 * L ^ 2 * delta n +
          (2 * C ^ 2 * (b - a)) * (delta n * ∫ t in a..b, ‖deriv (N n) t‖ ^ 2)) := by
      funext n
      ring
    rw [heq]
    simpa only [mul_zero, zero_add] using hh
  have zL : Tendsto err atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp tTI
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using hh
  have hUd : Qi (deriv U) (Icc a b) := by
    intro t ht
    have hh := ((hU t ht).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
      (continuousAt_const (x := t) (y := (1 : ℝ)))
    simpa only [fderiv_apply_one_eq_deriv] using hh.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hUd
  let B0 := max B 0
  have hB0 : 0 ≤ B0 := le_max_right _ _
  have hBb (t : ℝ) (ht : t ∈ Icc a b) : ‖deriv U t‖ ≤ B0 :=
    (hB t ht).trans (le_max_left _ _)
  have nT : Tendsto (fun n => ∫ t in a..b, inner ℝ (deriv U t) (N n t)) atTop
      (𝓝 (∫ t in a..b, inner ℝ (deriv U t) (V t))) := by
    simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => B0 * L)
    · intro n
      exact (hUd.inner (𝕜 := ℝ) (fun t ht =>
        (hN n t ht).continuousAt.continuousWithinAt)).aestronglyMeasurable measurableSet_Icc
    · exact continuousOn_const.integrableOn_compact isCompact_Icc
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hBb t ht) (hbound n t ht) (norm_nonneg _) hB0)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact tendsto_const_nhds.inner (tTH t ht)
  have hh := zL.add nT
  simpa only [err, sub_add_cancel, zero_add] using hh
private theorem omw {F : Type*} [Qb F]
    {q : ℂ → F} {K : Set ℂ} (hq : Qi q K) {t : ℝ}
    (ht : (t : ℂ) ∈ K) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hmem : ∀ n, (t : ℂ) + (h n : ℂ) * I ∈ K) :
    Tendsto (fun n => q ((t : ℂ) + (h n : ℂ) * I)) atTop (𝓝 (q (t : ℂ))) := by
  have hm : Tendsto (fun n => (t : ℂ) + (h n : ℂ) * I) atTop (𝓝 (t : ℂ)) := by
    have hc := (continuous_ofReal.tendsto 0).comp hh
    simpa only [ofReal_zero, zero_mul, add_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (t : ℂ))).add (hc.mul_const I)
  exact (hq (t : ℂ) ht).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hm, Eventually.of_forall hmem⟩)
private theorem tTJ {E : Type*} [Qe E]
    [Qp ℝ E] {q : ℂ → E} {t h : ℝ}
    (hq : Qt ℝ q ((t : ℂ) + (h : ℂ) * I)) :
    deriv (fun s : ℝ => q ((s : ℂ) + (h : ℂ) * I)) t =
      fderiv ℝ q ((t : ℂ) + (h : ℂ) * I) 1 := by
  exact (hq.hasFDerivAt.comp_hasDerivAt t (ofRealCLM.hasDerivAt.add_const _)).deriv
private theorem omx {E : Type*} [Qe E]
    [Qp ℝ E] {q : ℝ → E} {S : Set ℝ}
    (hq : ∀ t ∈ S, Qw ℝ 1 q t) : Qi (deriv q) S := by
  intro t ht
  have hh := ((hq t ht).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
    (continuousAt_const (x := t) (y := (1 : ℝ)))
  simpa only [fderiv_apply_one_eq_deriv] using hh.continuousWithinAt
theorem olM {ι : Type*} [Finite ι] {n : ℕ}
    (g : ι → RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
    (D : ∀ i, aO (g i))
    (H T N : ι → ℂ → EuclideanSpace ℝ (Fin n)) (w : ι → ℂ → ℝ)
    {K U : ι → Set ℂ} (hK : ∀ i, IsCompact (K i))
    (hKU : ∀ i, UniqueDiffOn ℝ (K i)) (hU : ∀ i, IsOpen (U i))
    (hUK : ∀ i, U i ⊆ K i)
    (hH : ∀ i, ContDiffOn ℝ 1 (H i) (K i))
    (hw : ∀ i, ContDiffOn ℝ 1 (w i) (K i))
    (hT : ∀ i, ContinuousOn (T i) (K i))
    (hT1 : ∀ i, ContDiffOn ℝ 1 (T i) (U i))
    (hN : ∀ i, ContinuousOn (N i) (K i))
    (hN1 : ∀ i, ContDiffOn ℝ 1 (N i) (U i))
    (hDN : ∀ i, MemLp (fun z => fderiv ℝ (N i) z 1)
      2 (volume.restrict (K i ∩ U i)))
    (a b C : ι → ℝ) {delta : ℝ} (hd : 0 < delta)
    (hab : ∀ i, a i ≤ b i) (hC : ∀ i, 0 ≤ C i)
    (afm : ∀ i, ∀ t ∈ Icc (a i) (b i), ∀ h ∈ Icc (0 : ℝ) delta,
      (t : ℂ) + (h : ℂ) * I ∈ K i)
    (eLZ : ∀ i, ∀ t ∈ Icc (a i) (b i), ∀ h ∈ Ioo (0 : ℝ) delta,
      (t : ℂ) + (h : ℂ) * I ∈ U i)
    (hT0 : ∀ i, ∀ t ∈ Icc (a i) (b i),
      ContDiffAt ℝ 1 (fun s : ℝ => T i (s : ℂ)) t)
    (aru : ∀ i, ∀ z ∈ K i, ∀ y ∈ K i,
      ‖T i z - T i y‖ ≤ C i * Real.sqrt ‖z - y‖) :
    ∃ h : ℕ → ℝ, (∀ k, h k ∈ Ioo (0 : ℝ) delta) ∧ Tendsto h atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k => ∫ t in (a i)..(b i),
        let z := (t : ℂ) + (h k : ℂ) * I
        w i z * (g i).inner (H i z)
          (awK (D i) (H i) (T i) z 1) (N i z)) atTop
        (𝓝 (∫ t in (a i)..(b i), w i (t : ℂ) * (g i).inner (H i (t : ℂ))
          (deriv (fun s : ℝ => T i (s : ℂ)) t +
            ajw (D i) (H i (t : ℂ))
              (fderivWithin ℝ (H i) (K i) (t : ℂ) 1) (T i (t : ℂ))) (N i (t : ℂ)))) := by
  classical
  let V := fun i => bko (g i) (H i) (N i) (w i)
  have hV (i : ι) := tTF (g i) (hK i) (hKU i) (hU i)
    (hUK i) (hH i) (hw i) (hN i) (hN1 i) 1 (hDN i)
  have hzero (i : ι) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) : (t : ℂ) ∈ K i := by
    simpa only [ofReal_zero, zero_mul, add_zero] using afm i t ht 0 ⟨le_rfl, hd.le⟩
  have hsub (i : ι) : measurableEquivRealProd ⁻¹'
      (Icc (a i) (b i) ×ˢ Ioo (0 : ℝ) delta) ⊆ K i ∩ U i := by
    intro z hz
    have hu := eLZ i z.re hz.1 z.im hz.2
    rw [Complex.re_add_im] at hu
    exact ⟨hUK i hu, hu⟩
  have hDV (i : ι) : MemLp (fun z => fderiv ℝ (V i) z 1) 2 (volume.restrict
      (measurableEquivRealProd ⁻¹' (Icc (a i) (b i) ×ˢ Ioo (0 : ℝ) delta))) :=
    (hV i).2.2.mono_measure (Measure.restrict_mono (hsub i) le_rfl)
  obtain ⟨h, adX, hlim, zQ⟩ := tS0 V a b hd hab
    (fun i h hh t ht => ((hV i).2.1.contDiffAt
      ((hU i).mem_nhds (eLZ i t ht h hh))).differentiableAt one_ne_zero)
    hDV (Good := fun _ => True) (Eventually.of_forall fun _ => trivial)
  have hh (k : ℕ) : h k ∈ Ioo (0 : ℝ) delta := (adX k).1
  refine ⟨h, hh, hlim, ?_⟩
  intro i
  let J := Icc (a i) (b i)
  let z := fun (k : ℕ) (t : ℝ) => (t : ℂ) + (h k : ℂ) * I
  let Tk := fun k t => T i (z k t)
  let Vk := fun k t => V i (z k t)
  let T0 := fun t : ℝ => T i (t : ℂ)
  let V0 := fun t : ℝ => V i (t : ℂ)
  have hzK (k : ℕ) (t : ℝ) (ht : t ∈ J) : z k t ∈ K i :=
    afm i t ht _ ⟨(hh k).1.le, (hh k).2.le⟩
  have hzU (k : ℕ) (t : ℝ) (ht : t ∈ J) : z k t ∈ U i := eLZ i t ht _ (hh k)
  have hzC (k : ℕ) : ContDiff ℝ 1 (z k) := ofRealCLM.contDiff.add contDiff_const
  have hTk (k : ℕ) (t : ℝ) (ht : t ∈ J) : ContDiffAt ℝ 1 (Tk k) t :=
    ((hT1 i).contDiffAt ((hU i).mem_nhds (hzU k t ht))).comp t (hzC k).contDiffAt
  have hVk (k : ℕ) (t : ℝ) (ht : t ∈ J) : ContDiffAt ℝ 1 (Vk k) t :=
    ((hV i).2.1.contDiffAt ((hU i).mem_nhds (hzU k t ht))).comp t (hzC k).contDiffAt
  obtain ⟨L, hL⟩ := (hK i).exists_bound_of_continuousOn (hV i).1
  let L0 := max L 0
  have hL0 : 0 ≤ L0 := le_max_right _ _
  have emJ (k : ℕ) (t : ℝ) (ht : t ∈ J) : ‖Vk k t‖ ≤ L0 :=
    (hL _ (hzK k t ht)).trans (le_max_left _ _)
  have tTK (k : ℕ) (t : ℝ) (ht : t ∈ J) :
      ‖Tk k t - T0 t‖ ≤ C i * Real.sqrt (h k) := by
    have hh' := aru i _ (hzK k t ht) _ (hzero i t ht)
    simpa only [z, Tk, T0, add_sub_cancel_left, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hh k).1] using hh'
  have bE9 (t : ℝ) (ht : t ∈ J) : Tendsto (fun k => Vk k t) atTop (𝓝 (V0 t)) :=
    omw (hV i).1 (hzero i t ht) hlim (fun k => hzK k t ht)
  have b8P := tTG (hab i) (hC i) hL0
    (fun k => (hh k).1.le) hlim hTk hVk (hT0 i) tTK emJ bE9 (zQ i)
  let A := fun z => w i z * (g i).inner (H i z)
    (ajw (D i) (H i z) (fderivWithin ℝ (H i) (K i) z 1) (T i z)) (N i z)
  have hG : ContinuousOn (fun z => (g i).jd (H i z)) (K i) :=
    (contDiff_iff_contDiffAt.mpr
      (g i).afL).continuous.comp_continuousOn (hH i).continuousOn
  have hDH : ContinuousOn (fun z => fderivWithin ℝ (H i) (K i) z 1) (K i) :=
    ((hH i).continuousOn_fderivWithin (hKU i) le_rfl).clm_apply continuousOn_const
  have hΓ : ContinuousOn (fun z => ajw (D i) (H i z)) (K i) :=
    (bEz (D i)).continuous.comp_continuousOn (hH i).continuousOn
  have hA : ContinuousOn A (K i) :=
    (hw i).continuousOn.mul ((hG.clm_apply ((hΓ.clm_apply hDH).clm_apply (hT i))).clm_apply (hN i))
  have omy (k : ℕ) : ContinuousOn (fun t => A (z k t)) J :=
    hA.comp (hzC k).continuous.continuousOn (hzK k)
  have hA0 : ContinuousOn (fun t : ℝ => A (t : ℂ)) J :=
    hA.comp continuous_ofReal.continuousOn (hzero i)
  obtain ⟨B, hB⟩ := (hK i).exists_bound_of_continuousOn hA
  have aB6 : Tendsto (fun k => ∫ t in (a i)..(b i), A (z k t)) atTop
      (𝓝 (∫ t in (a i)..(b i), A (t : ℂ))) := by
    simp_rw [intervalIntegral.integral_of_le (hab i), ← integral_Icc_eq_integral_Ioc]
    apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => B)
    · intro k
      exact (omy k).aestronglyMeasurable measurableSet_Icc
    · exact continuousOn_const.integrableOn_compact isCompact_Icc
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hB _ (hzK k t ht)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact omw hA (hzero i t ht) hlim (fun k => hzK k t ht)
  have tTL (k : ℕ) : ContinuousOn (Vk k) J := fun t ht =>
    (hVk k t ht).continuousAt.continuousWithinAt
  have hV0 : ContinuousOn V0 J :=
    (hV i).1.comp continuous_ofReal.continuousOn (hzero i)
  have hsum := b8P.add aB6
  have hinterior (k : ℕ) :
      (∫ t in (a i)..(b i), inner ℝ (deriv (Tk k) t) (Vk k t)) +
        (∫ t in (a i)..(b i), A (z k t)) =
      ∫ t in (a i)..(b i), w i (z k t) * (g i).inner (H i (z k t))
        (awK (D i) (H i) (T i) (z k t) 1) (N i (z k t)) := by
    rw [← intervalIntegral.integral_add
      (((omx (hTk k)).inner
        (𝕜 := ℝ) (tTL k)).intervalIntegrable_of_Icc (hab i))
      ((omy k).intervalIntegrable_of_Icc (hab i))]
    apply intervalIntegral.integral_congr
    intro t ht
    have htJ : t ∈ J := by simpa only [J, uIcc_of_le (hab i)] using ht
    have hTd := ((hT1 i).contDiffAt ((hU i).mem_nhds (hzU k t htJ))).differentiableAt one_ne_zero
    have hderiv : deriv (Tk k) t = fderiv ℝ (T i) (z k t) 1 := tTJ hTd
    dsimp only
    rw [hderiv, omv]
    dsimp only [A, awK]
    rw [fderivWithin_of_mem_nhds (mem_of_superset ((hU i).mem_nhds (hzU k t htJ)) (hUK i)),
      map_add, add_apply, mul_add]
  have fq :
      (∫ t in (a i)..(b i), inner ℝ (deriv T0 t) (V0 t)) +
        (∫ t in (a i)..(b i), A (t : ℂ)) =
      ∫ t in (a i)..(b i), w i (t : ℂ) * (g i).inner (H i (t : ℂ))
        (deriv T0 t + ajw (D i) (H i (t : ℂ))
          (fderivWithin ℝ (H i) (K i) (t : ℂ) 1) (T i (t : ℂ))) (N i (t : ℂ)) := by
    rw [← intervalIntegral.integral_add
      (((omx (hT0 i)).inner (𝕜 := ℝ) hV0).intervalIntegrable_of_Icc (hab i))
      (hA0.intervalIntegrable_of_Icc (hab i))]
    apply intervalIntegral.integral_congr
    intro t _ht
    dsimp only
    rw [omv]
    simp only [A, T0, map_add, add_apply, mul_add]
  simp_rw [hinterior] at hsum
  rw [fq] at hsum
  exact hsum
end PoincareMT.ak2
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 5
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
namespace PoincareMT.aAy
open ak2
variable {M : Type*} [Qb M]
  [Qc lQ M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
private theorem tSK (S : aAy g connection gamma)
    {x : aW} (hx : x ∈ ball (0 : aW) 1) (v w : aW) :
    g.inner (S.disk.map x) (mfderiv (𝓡 2) (𝓡 3) S.disk.map x v)
      (mfderiv (𝓡 2) (𝓡 3) S.disk.map x w) = S.aAf x * inner ℝ v w := by
  have hmem : n7 ∈ 𝓝 x :=
    mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  have hnorm (u : aW) := S.jr2 (ball_subset_closedBall hx) u
  simp only [mfderivWithin_of_mem_nhds hmem] at hnorm
  have hsum := hnorm (v + w)
  simp only [map_add, add_apply, hnorm, norm_add_sq_real] at hsum
  have hsym := g.symm (S.disk.map x) (mfderiv (𝓡 2) (𝓡 3) S.disk.map x w)
    (mfderiv (𝓡 2) (𝓡 3) S.disk.map x v)
  linarith
private theorem tSL
    {h : RiemannianMetric 2 aW} (Ds : aO h)
    (S : aAy g connection gamma)
    {x : aW} (hx : x ∈ ball (0 : aW) 1) (u v : aW) :
    d5W connection Ds S.disk.map x u v =
      d5W connection Ds S.disk.map x v u := by
  let p := S.disk.map x
  let c := chartAt lQ p
  obtain ⟨gE, DE, hE⟩ := fIT g p
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id] at hE
  have hsrc : S.disk.map x ∈ c.source := mem_chart_source lQ p
  have hG : Qw ℝ ∞ (c ∘ S.disk.map) x :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' hsrc).comp x
      (S.clj.contMDiffAt (isOpen_ball.mem_nhds hx)))
  rw [k2o connection Ds DE p isOpen_ball
      S.clj hx hsrc hE u v,
    k2o connection Ds DE p isOpen_ball
      S.clj hx hsrc hE v u,
    fC1 DE Ds hG u v]
set_option maxHeartbeats 1800000 in
theorem tRG [T2Space M]
    (S : aAy g connection gamma)
    {x : aW} (hx : x ∈ ball (0 : aW) 1) (hpos : 0 < S.aAf x) :
    csu S.aAf x ≤
      c9x connection S.disk.map x -
        connection.aF (S.disk.map x) * abV g S.disk.map x / 2 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let lambda := S.aAf
  have aaY : Qj ℝ ∞ lambda (ball (0 : aW) 1) := by
    intro y hy
    let E := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
    have hEy : E.symm y ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      change ‖Complex.orthonormalBasisOneI.repr.symm y‖ < 1
      rw [Complex.orthonormalBasisOneI.repr.symm.norm_map]
      exact mem_ball_zero_iff.mp hy
    have hh := S.fI0.contDiffAt (isOpen_ball.mem_nhds hEy)
    have hreal := E.contDiffAt_comp_iff.mp hh
    simpa only [E.apply_symm_apply] using hreal.contDiffWithinAt (s := ball 0 1)
  let U := ball (0 : aW) 1 ∩ {y | 0 < lambda y}
  have hU : IsOpen U :=
    aaY.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_Ioi
  have hxU : x ∈ U := ⟨hx, hpos⟩
  let delta : aW →L[ℝ] aW →L[ℝ] ℝ := innerSL ℝ
  let A := fun y : aW => lambda y • delta
  have hA : Qj ℝ ∞ A U :=
    (((ContinuousLinearMap.id ℝ ℝ).smulRight delta).contDiff.comp_contDiffOn
      (aaY.mono inter_subset_left))
  obtain ⟨h, Ds, V, hV, hxV, hVU, heq⟩ := RiemannianMetric.aIZ
    hU hxU A hA
    (fun y _ v w => by
      change lambda y * inner ℝ v w = lambda y * inner ℝ w v
      rw [real_inner_comm])
    (fun y hy v hv => mul_pos hy.2 (real_inner_self_pos.mpr hv))
  have d7 : ∀ᶠ y in 𝓝 x, ∀ v w : aW,
      h.inner y v w = g.inner (S.disk.map y)
        (mfderiv (𝓡 2) (𝓡 3) S.disk.map y v) (mfderiv (𝓡 2) (𝓡 3) S.disk.map y w) := by
    filter_upwards [hV.mem_nhds hxV] with y hy v w
    change h.jd y v w = _
    rw [heq y hy]
    exact (S.tSK (hVU hy).1 v w).symm
  have abP (y : aW) (hy : y ∈ V) (i j : Fin 2) :
      h.jd y (e i) (e j) = if i = j then lambda y else 0 := by
    rw [heq y hy]
    change lambda y * inner ℝ (e i) (e j) = _
    simp only [e.inner_eq_ite, mul_ite, mul_one, mul_zero]
  have hR := olW Ds hV hxV
    (aaY.mono (hVU.trans inter_subset_left)) (fun y hy => (hVU hy).2) abP
  have dMg := tQM connection Ds isOpen_ball
    S.clj hx d7 (e 0) (e 1) (e 0) (e 1)
  let B := d5W connection Ds S.disk.map x
  have htrace : B (e 0) (e 0) + B (e 1) (e 1) = 0 := by
    have hh := tRd connection Ds S.disk.map
      (c := lambda) (Filter.Eventually.mono (hV.mem_nhds hxV) fun y hy => abP y hy)
    rw [S.harmonic x hx, Fin.sum_univ_two] at hh
    exact hh
  have k2P : B (e 1) (e 1) = -B (e 0) (e 0) := eq_neg_of_add_eq_zero_right htrace
  have tSM : B (e 1) (e 0) = B (e 0) (e 1) :=
    S.tSL Ds hx (e 1) (e 0)
  have hnonneg (v : Qh (𝓡 3) (S.disk.map x)) : 0 ≤ g.inner (S.disk.map x) v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos _ _ hv).le
  let a := fun i : Fin 2 => mfderiv (𝓡 2) (𝓡 3) S.disk.map x (e i)
  have ha (i j : Fin 2) : g.inner (S.disk.map x) (a i) (a j) =
      if i = j then lambda x else 0 := by
    simpa only [S.h4z hx, a, e, lambda] using
      S.jr1 (ball_subset_closedBall hx) i j
  have m5 := omc connection connection.dPh
    (S.disk.map x) (a 0) (a 1) hpos (by simpa using ha 0 0)
      (by simpa using ha 1 1) (by simpa using ha 0 1)
  have hQ : c9x connection S.disk.map x -
      connection.aF (S.disk.map x) * abV g S.disk.map x / 2 =
        connection.jW (S.disk.map x) (a 0) (a 1) (a 0) (a 1) / lambda x := by
    rw [k2F connection S.disk.map x
      (lambda x) (S.jr7 hx),
      h4B g S.disk.map x (lambda x) (S.jr7 hx),
      Fin.sum_univ_two]
    change connection.e4 (S.disk.map x) (a 0) (a 0) +
      connection.e4 (S.disk.map x) (a 1) (a 1) - _ = _
    linarith
  rw [hQ]
  change csu lambda x ≤ _
  change Ds.jW x (e 0) (e 1) (e 0) (e 1) / lambda x =
    csu lambda x at hR
  rw [← hR, dMg]
  change (connection.jW (S.disk.map x) (a 0) (a 1) (a 0) (a 1) +
    g.inner (S.disk.map x) (B (e 0) (e 0)) (B (e 1) (e 1)) -
    g.inner (S.disk.map x) (B (e 0) (e 1)) (B (e 1) (e 0))) / lambda x ≤ _
  rw [k2P, tSM, map_neg]
  apply div_le_div_of_nonneg_right _ hpos.le
  linarith [hnonneg (B (e 0) (e 0)), hnonneg (B (e 0) (e 1))]
end PoincareMT.aAy
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff ENNReal
namespace PoincareMT.avb
open aqW
theorem jto (x : aW) (r : ℝ) :
    bLy x ⁻¹' (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) Real.pi) =
      closedBall x r ∩ {z | x 1 ≤ z 1} := by
  ext z
  have harg : 0 ≤ (bLy x z).2 ↔ x 1 ≤ z 1 := by
    change 0 ≤ Complex.arg (Complex.equivRealProdCLM.symm
      (Proofs.lT.bl5 (z - x))) ↔ _
    rw [Complex.arg_nonneg_iff]
    change 0 ≤ (z - x) 1 ↔ _
    exact sub_nonneg
  simp only [mem_preimage, mem_prod, mem_Icc, ooD,
    norm_nonneg, true_and, mem_inter_iff, mem_closedBall, dist_eq_norm, mem_ofPred_eq]
  rw [and_iff_left (ooE x z).2, harg]
theorem jtp {E : Type*} [Qe E]
    {f : ℝ × ℝ → E} {p : ℝ≥0∞} {r : ℝ}
    (hf : MemLp f p (volume.restrict (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) Real.pi)))
    (x : aW) :
    MemLp (fun z => f (bLy x z)) p
      (volume.restrict (closedBall x r ∩ {z | x 1 ≤ z 1})) := by
  let S : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc (0 : ℝ) Real.pi
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have aE4 : b95.restrict S ≤ ENNReal.ofReal r • volume.restrict S := by
    rw [b95, restrict_withDensity hS]
    calc
      _ ≤ ((volume.restrict polarCoord.target).restrict S).withDensity
          (fun _ => ENNReal.ofReal r) := by
        apply withDensity_mono
        filter_upwards [ae_restrict_mem hS] with z hz
        exact ENNReal.ofReal_le_ofReal hz.1.2
      _ = ENNReal.ofReal r • (volume.restrict polarCoord.target).restrict S :=
        withDensity_const _
      _ ≤ _ := smul_le_smul_left _ (Measure.restrict_mono_measure Measure.restrict_le_self S)
  have hpull := (ooF x).restrict_preimage hS
  rw [jto] at hpull
  exact (hf.of_measure_le_smul ENNReal.ofReal_ne_top aE4).comp_measurePreserving hpull
theorem eMj {E : Type*} [Qe E] [Qp ℝ E]
    {g : Qa ℝ (Fin 3) → E}
    {v d : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    {r ρ K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : Qi v (Icc (0 : ℝ) Real.pi))
    (hg : Qj ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ)
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hD : ∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (x : aW) :
    MemLp (aYN g r v0 v x) 2
        (volume.restrict (closedBall x r ∩ {z | x 1 ≤ z 1})) ∧
      ∀ i, MemLp (aTu g r v0 v d x i) 2
        (volume.restrict (closedBall x r ∩ {z | x 1 ≤ z 1})) := by
  let S : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc (0 : ℝ) Real.pi
  have hS : Qd S := isCompact_Icc.prod isCompact_Icc
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  have hc := (dPr hr hρ hv hg h0 hvb).1
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hc
  have hm : MemLp (fun p : ℝ × ℝ => g (asZ r v0 v p.1 p.2)) 2
      (volume.restrict S) := by
    apply MemLp.of_bound (hc.aestronglyMeasurable hS.measurableSet) B
    filter_upwards [ae_restrict_mem hS.measurableSet] with p hp
    exact hB p hp
  exact ⟨jtp hm x, fun i => jtp
    (eL7 hr hρ hK hv hg h0 hvb hd hD i) x⟩
theorem h5R (f : aW → ℝ) (x : aW) (r : ℝ) :
    (∫ z in closedBall x r ∩ {z | x 1 ≤ z 1}, f z) =
      ∫ p in Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) Real.pi,
        p.1 * f (ad2 x p) := by
  classical
  let H : Set aW := {z | x 1 ≤ z 1}
  let A : Set (ℝ × ℝ) := {p | 0 ≤ p.2}
  have hH : MeasurableSet H := isClosed_le continuous_const (by fun_prop) |>.measurableSet
  have hA : MeasurableSet A := isClosed_le continuous_const continuous_snd |>.measurableSet
  have hset : A ∩ (Ioc (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi) =
      Ioc (0 : ℝ) r ×ˢ Ico (0 : ℝ) Real.pi := by
    ext p
    simp only [A, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioc, mem_Ioo, mem_Ico]
    constructor
    · rintro ⟨ha, hr, _, hb⟩
      exact ⟨hr, ha, hb⟩
    · rintro ⟨hr, ha, hb⟩
      exact ⟨ha, hr, by linarith [Real.pi_pos], hb⟩
  rw [inter_comm (closedBall x r) H, ← Measure.restrict_restrict hH,
    ← integral_indicator hH, jsI]
  calc
    _ = ∫ p in Ioc (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi,
        A.indicator (fun p => p.1 * f (ad2 x p)) p := by
      apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo)
      intro p hp
      have hm : ad2 x p ∈ H ↔ p ∈ A := by
        change x 1 ≤ (x + p.1 • Proofs.lT.lO p.2) 1 ↔ 0 ≤ p.2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Proofs.lT.lO, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left hp.1.1]
        constructor
        · intro hs
          by_contra hn
          exact (Real.sin_neg_of_neg_of_neg_pi_lt (lt_of_not_ge hn) hp.2.1).not_ge hs
        · intro hs
          exact Real.sin_nonneg_of_nonneg_of_le_pi hs hp.2.2.le
      by_cases h : p ∈ A
      · simp only [indicator_of_mem (hm.mpr h), indicator_of_mem h]
      · simp only [indicator_of_notMem (mt hm.mp h), indicator_of_notMem h, mul_zero]
    _ = ∫ p in Ioc (0 : ℝ) r ×ˢ Ico (0 : ℝ) Real.pi,
        p.1 * f (ad2 x p) := by
      rw [integral_indicator hA, Measure.restrict_restrict hA, hset]
    _ = _ := setIntegral_congr_set (Measure.set_prod_ae_eq
      (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))
      (Ico_ae_eq_Icc (α := ℝ) (μ := volume)))
theorem k4K {g : Qa ℝ (Fin 3) → ℝ}
    {v d : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    {r ρ K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : Qz v 0 Real.pi)
    (hg : Qj ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ)
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hinc : ∀ t ∈ Icc (0 : ℝ) Real.pi, ∀ u ∈ Icc (0 : ℝ) Real.pi,
      v u - v t = ∫ θ in t..u, d θ)
    (hD : ∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (x : aW) (test : aW → ℝ) (ht : Qg ℝ 1 test) (i : Fin 2) :
    (∫ p in Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) Real.pi,
      p.1 * (aW4 g r v0 v d p.1 p.2 i * test (ad2 x p) +
        g (asZ r v0 v p.1 p.2) *
          fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i))) =
      r * (∫ θ in (0 : ℝ)..Real.pi,
        g (v θ) * test (ad2 x (r, θ)) * Proofs.lT.lO θ i) +
      ∫ s in (0 : ℝ)..r,
        bg3 g r v0 v x test i s Real.pi -
          bg3 g r v0 v x test i s 0 := by
  let S : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc (0 : ℝ) Real.pi
  let R (p : ℝ × ℝ) := deriv (fun s => cad g r v0 v x test i s p.2) p.1
  let Q (p : ℝ × ℝ) := deriv (fun θ => bg3 g r v0 v x test i p.1 θ) p.2
  have hvc : Qi v (Icc (0 : ℝ) Real.pi) := by
    simpa only [uIcc_of_le Real.pi_pos.le] using hv.continuousOn
  have hI : IntervalIntegrable d volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mpr
      (hd.integrable (by norm_num : (1 : ENNReal) ≤ 2))
  have hR : IntegrableOn R S :=
    (gs8 hr hρ hvc hg h0 hvb x test ht i).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hQ : IntegrableOn Q S :=
    jsR hr hρ hK Real.pi_pos hvc hg h0 hvb hd hinc hD x test ht i
  have hprod : ∀ᵐ p ∂volume.restrict S, HasDerivAt v (d p.2) p.2 := by
    have h := (Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict (Icc (0 : ℝ) r))).ae (gs7 Real.pi_pos hI hinc)
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  have heq : (fun p : ℝ × ℝ =>
      p.1 * (aW4 g r v0 v d p.1 p.2 i * test (ad2 x p) +
        g (asZ r v0 v p.1 p.2) *
          fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i)))
      =ᵐ[volume.restrict S] fun p => R p + Q p := by
    filter_upwards [hprod, ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)]
      with p hp hpS
    have hm : asZ r v0 v p.1 p.2 ∈
        ball (0 : Qa ℝ (Fin 3)) (2 * ρ) :=
      (closedBall_subset_ball (by linarith))
        (cfI hr h0 (hvb hpS.2) hpS.1)
    exact (gs9 r v0 v d x test i p.1 p.2 hp
      ((hg.contDiffAt (isOpen_ball.mem_nhds hm)).differentiableAt one_ne_zero)
      (ht.differentiable one_ne_zero _)).symm
  have hRp : Integrable R
      ((volume.restrict (Icc (0 : ℝ) r)).prod (volume.restrict (Icc (0 : ℝ) Real.pi))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hQp : Integrable Q
      ((volume.restrict (Icc (0 : ℝ) r)).prod (volume.restrict (Icc (0 : ℝ) Real.pi))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hrad : (∫ p in S, R p) = r * ∫ θ in (0 : ℝ)..Real.pi,
      g (v θ) * test (ad2 x (r, θ)) * Proofs.lT.lO θ i := by
    have hf := integral_prod_symm R hRp
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hf
    calc
      _ = ∫ θ in Icc (0 : ℝ) Real.pi, ∫ s in Icc (0 : ℝ) r, R (s, θ) := hf
      _ = ∫ θ in Icc (0 : ℝ) Real.pi,
          r * (g (v θ) * test (ad2 x (r, θ)) * Proofs.lT.lO θ i) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro θ hθ
        dsimp only
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le]
        change (∫ s in (0 : ℝ)..r,
          deriv (fun q => cad g r v0 v x test i q θ) s) = _
        rw [jsS v hr hρ hg h0 θ (hvb hθ) x test ht i]
        ring
      _ = _ := by
        rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hang : (∫ p in S, Q p) = ∫ s in (0 : ℝ)..r,
      bg3 g r v0 v x test i s Real.pi -
        bg3 g r v0 v x test i s 0 := by
    have hf := integral_prod Q hQp
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hf
    calc
      _ = ∫ s in Icc (0 : ℝ) r, ∫ θ in Icc (0 : ℝ) Real.pi, Q (s, θ) := hf
      _ = ∫ s in Icc (0 : ℝ) r,
          bg3 g r v0 v x test i s Real.pi -
            bg3 g r v0 v x test i s 0 := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro s hs
        dsimp only
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
        exact (jsU hr hρ Real.pi_pos hv hg h0 hvb hI hinc
          hs x test ht i).integral_deriv_eq_sub
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le]
  change (∫ p in S, _) = _
  rw [integral_congr_ae heq, integral_add hR hQ, hrad, hang]
theorem k4C {g : Qa ℝ (Fin 3) → ℝ}
    {v d : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    {r ρ K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : Qz v 0 Real.pi)
    (hg : Qj ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ)
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hinc : ∀ t ∈ Icc (0 : ℝ) Real.pi, ∀ u ∈ Icc (0 : ℝ) Real.pi,
      v u - v t = ∫ θ in t..u, d θ)
    (hD : ∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (x : aW) (test : aW → ℝ) (ht : Qg ℝ 1 test) (i : Fin 2) :
    IntegrableOn (fun z => aTu g r v0 v d x i z * test z +
      aYN g r v0 v x z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (closedBall x r ∩ {z | x 1 ≤ z 1}) ∧
    (∫ z in closedBall x r ∩ {z | x 1 ≤ z 1},
      aTu g r v0 v d x i z * test z + aYN g r v0 v x z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      r * (∫ θ in (0 : ℝ)..Real.pi,
        g (v θ) * test (ad2 x (r, θ)) * Proofs.lT.lO θ i) +
      ∫ s in (0 : ℝ)..r,
        bg3 g r v0 v x test i s Real.pi -
          bg3 g r v0 v x test i s 0 := by
  have hvc : Qi v (Icc (0 : ℝ) Real.pi) := by
    simpa only [uIcc_of_le Real.pi_pos.le] using hv.continuousOn
  have hL := eMj hr hρ hK hvc hg h0 hvb hd hD x
  have hcompact : Qd (closedBall x r ∩ {z : aW | x 1 ≤ z 1}) :=
    (isCompact_closedBall x r).inter_right (isClosed_le continuous_const (by fun_prop))
  let : IsFiniteMeasure (volume.restrict (closedBall x r ∩ {z : aW | x 1 ≤ z 1})) :=
    isFiniteMeasure_restrict.mpr hcompact.measure_lt_top.ne
  have hdt : Qk (fun z =>
      fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
    (ht.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h1L : IntegrableOn (aTu g r v0 v d x i)
      (closedBall x r ∩ {z | x 1 ≤ z 1}) :=
    (hL.2 i).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have h0L : IntegrableOn (aYN g r v0 v x)
      (closedBall x r ∩ {z | x 1 ≤ z 1}) :=
    hL.1.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  refine ⟨(h1L.mul_continuousOn ht.continuous.continuousOn hcompact).add
    (h0L.mul_continuousOn hdt.continuousOn hcompact), ?_⟩
  have he : (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) Real.pi) =ᵐ[volume]
      Ioc (0 : ℝ) r ×ˢ Ioo (0 : ℝ) Real.pi :=
    (Measure.set_prod_ae_eq (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))
      (Ioo_ae_eq_Icc (α := ℝ) (μ := volume))).symm
  rw [h5R]
  calc
    _ = ∫ p in Ioc (0 : ℝ) r ×ˢ Ioo (0 : ℝ) Real.pi,
        p.1 * (aTu g r v0 v d x i (ad2 x p) * test (ad2 x p) +
          aYN g r v0 v x (ad2 x p) *
            fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
      setIntegral_congr_set he
    _ = ∫ p in Ioc (0 : ℝ) r ×ˢ Ioo (0 : ℝ) Real.pi,
        p.1 * (aW4 g r v0 v d p.1 p.2 i * test (ad2 x p) +
          g (asZ r v0 v p.1 p.2) *
            fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
      apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo)
      intro p hp
      have hpt : p ∈ polarCoord.target := ⟨hp.1.1, by linarith [hp.2.1, Real.pi_pos], hp.2.2⟩
      simp only [fJe g r v0 v d x i hpt, jsC g r v0 v x hpt]
    _ = ∫ p in Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) Real.pi,
        p.1 * (aW4 g r v0 v d p.1 p.2 i * test (ad2 x p) +
          g (asZ r v0 v p.1 p.2) *
            fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
      setIntegral_congr_set he.symm
    _ = _ := k4K hr hρ hK hv hg h0 hvb hd hinc hD x test ht i
theorem k4L {E : Type*}
    [Qe E] [Ja ℝ E]
    {g : Qa ℝ (Fin 3) → E}
    {v d : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    {r ρ K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : Qi v (Icc (0 : ℝ) Real.pi))
    (hg : Qj ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ)
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hD : ∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (x : aW) :
    IntegrableOn (fun z => ∑ i : Fin 2, ‖aTu g r v0 v d x i z‖ ^ 2)
      (closedBall x r ∩ {z | x 1 ≤ z 1}) ∧
    (∫ z in closedBall x r ∩ {z | x 1 ≤ z 1},
      ∑ i : Fin 2, ‖aTu g r v0 v d x i z‖ ^ 2) ≤
      (K ^ 2 / 2) * ∫ θ in Icc (0 : ℝ) Real.pi, (‖v θ - v0‖ ^ 2 + ‖d θ‖ ^ 2) := by
  let S : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc (0 : ℝ) Real.pi
  let A (θ : ℝ) := ‖v θ - v0‖ ^ 2 + ‖d θ‖ ^ 2
  let c := (r⁻¹) ^ 2 * K ^ 2
  have hS : Qd S := isCompact_Icc.prod isCompact_Icc
  have hA : IntegrableOn A (Icc (0 : ℝ) Real.pi) :=
    (((hv.sub continuousOn_const).norm.pow 2).integrableOn_compact isCompact_Icc).add
      ((memLp_two_iff_integrable_sq_norm hd.1).mp hd)
  have aKL : IntegrableOn
      (fun p : ℝ × ℝ => ∑ i : Fin 2, ‖aW4 g r v0 v d p.1 p.2 i‖ ^ 2) S := by
    apply integrable_finsetSum
    intro i _
    have hi := eL7 hr hρ hK hv hg h0 hvb hd hD i
    exact (memLp_two_iff_integrable_sq_norm hi.1).mp hi
  have aqO : IntegrableOn (fun p : ℝ × ℝ =>
      p.1 * ∑ i : Fin 2, ‖aW4 g r v0 v d p.1 p.2 i‖ ^ 2) S :=
    IntegrableOn.continuousOn_mul continuous_fst.continuousOn aKL hS
  have arJ : IntegrableOn (fun p : ℝ × ℝ => p.1 * (c * A p.2)) S := by
    have hrad : IntegrableOn (fun s : ℝ => s) (Icc (0 : ℝ) r) :=
      continuous_id.continuousOn.integrableOn_compact isCompact_Icc
    have h := hrad.mul_prod (hA.const_mul c)
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  have hbound : (∫ p in S,
      p.1 * ∑ i : Fin 2, ‖aW4 g r v0 v d p.1 p.2 i‖ ^ 2) ≤
        ∫ p in S, p.1 * (c * A p.2) := by
    apply integral_mono_ae aqO arJ
    filter_upwards [ae_restrict_mem hS.measurableSet] with p hp
    exact mul_le_mul_of_nonneg_left
      (jsB g r v0 v d p.1 p.2
        (hD _ (cfI hr h0 (hvb hp.2) hp.1))) hp.1.1
  have h5B : (∫ p in S, p.1 * (c * A p.2)) =
      (K ^ 2 / 2) * ∫ θ in Icc (0 : ℝ) Real.pi, A θ := by
    have hrad : (∫ s in Icc (0 : ℝ) r, s) = r ^ 2 / 2 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le, integral_id]
      ring
    change (∫ p in Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) Real.pi, p.1 * (c * A p.2)) = _
    rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun s : ℝ => s) (fun θ => c * A θ),
      hrad, integral_const_mul]
    dsimp only [c]
    field_simp
  refine ⟨?_, ?_⟩
  · apply integrable_finsetSum
    intro i _
    have hi := (eMj hr hρ hK hv hg h0 hvb hd hD x).2 i
    exact (memLp_two_iff_integrable_sq_norm hi.1).mp hi
  have he : (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) Real.pi) =ᵐ[volume]
      Ioc (0 : ℝ) r ×ˢ Ioo (0 : ℝ) Real.pi :=
    (Measure.set_prod_ae_eq (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))
      (Ioo_ae_eq_Icc (α := ℝ) (μ := volume))).symm
  rw [h5R]
  calc
    _ = ∫ p in Ioc (0 : ℝ) r ×ˢ Ioo (0 : ℝ) Real.pi,
        p.1 * ∑ i : Fin 2, ‖aTu g r v0 v d x i (ad2 x p)‖ ^ 2 :=
      setIntegral_congr_set he
    _ = ∫ p in Ioc (0 : ℝ) r ×ˢ Ioo (0 : ℝ) Real.pi,
        p.1 * ∑ i : Fin 2, ‖aW4 g r v0 v d p.1 p.2 i‖ ^ 2 := by
      apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo)
      intro p hp
      have hpt : p ∈ polarCoord.target := ⟨hp.1.1, by linarith [hp.2.1, Real.pi_pos], hp.2.2⟩
      simp only [fJe g r v0 v d x _ hpt]
    _ = ∫ p in S,
        p.1 * ∑ i : Fin 2, ‖aW4 g r v0 v d p.1 p.2 i‖ ^ 2 :=
      setIntegral_congr_set he.symm
    _ ≤ _ := hbound.trans_eq h5B
end PoincareMT.avb
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory Filter Metric
open scoped Manifold ContDiff Bundle Matrix.Norms.Elementwise
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc lQ M] [Qf (𝓡 3) ∞ M]
theorem tYQ [T2Space M]
    {g : RiemannianMetric 3 M} {γ : yW (M := M)}
    (D : aok g γ) :
    IntegrableOn (xZ g D.map) n7 volume ∧
      IntegrableOn (agl g D.map) n7 volume := by
  let : IsFiniteMeasure (volume.restrict n7) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : aW) 1).measure_ne_top
  have hm := tYR g (isCompact_closedBall 0 1)
    D.b4t D.beY
  have hi : IntegrableOn (xZ g D.map) n7 volume :=
    (integrable_const ((2 * D.axD) ^ 2)).mono' hm
      (oof D)
  let ev (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : (Fin 2 → Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))
  have he (i : Fin 2) : IntegrableOn (fun z => xZ g D.map z i i)
      n7 volume := (ev i).integrable_comp hi
  refine ⟨hi, ?_⟩
  change Integrable (fun z => (1 / 2 : ℝ) * (xZ g D.map z).trace)
    (volume.restrict n7)
  simpa only [Matrix.trace, Fin.sum_univ_two,
    Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply] using!
      ((he 0).add (he 1)).const_mul (1 / 2 : ℝ)
theorem tXd (g : RiemannianMetric 3 M)
    (f : aW → M) (φ : aW → aW) (z : aW)
    (hf : MDifferentiableAt (𝓡 2) (𝓡 3) f (φ z))
    (hφ : DifferentiableAt ℝ φ z) :
    let B := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ z).toLinearMap
    xZ g (f ∘ φ) z = B.transpose * xZ g f (φ z) * B := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let d := mfderiv (𝓡 2) (𝓡 3) f (φ z)
  let A := fderiv ℝ φ z
  let B := LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap
  have hB (i j : Fin 2) : B i j = (A (b j)) i := by
    simp only [B, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, b, EuclideanSpace.basisFun_repr]
    rfl
  have hrep (v : aW) : d v = v 0 • d (b 0) + v 1 • d (b 1) := by
    have hv : v = v 0 • b 0 + v 1 • b 1 := by
      simpa only [Fin.sum_univ_two, EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v).symm
    calc
      d v = d (v 0 • b 0 + v 1 • b 1) := congrArg d hv
      _ = _ := by rw [map_add, map_smul, map_smul]
  change xZ g (f ∘ φ) z = B.transpose * xZ g f (φ z) * B
  ext i j
  simp only [xZ, mfderiv_comp z hf hφ.mdifferentiableAt, mfderiv_eq_fderiv]
  change inner ℝ (d (A (b i))) (d (A (b j))) = _
  rw [hrep (A (b i)), hrep (A (b j))]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, hB]
  change _ =
    ((A (b i)) 0 * inner ℝ (d (b 0)) (d (b 0)) +
      (A (b i)) 1 * inner ℝ (d (b 1)) (d (b 0))) * (A (b j)) 0 +
    ((A (b i)) 0 * inner ℝ (d (b 0)) (d (b 1)) +
      (A (b i)) 1 * inner ℝ (d (b 1)) (d (b 1))) * (A (b j)) 1
  ring
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.aqW
theorem jsz {E G : Type*}
    [Qe E] [Qp ℝ E]
    [Qe G] [Qp ℝ G]
    (L : E →L[ℝ] G) {g : Qa ℝ (Fin 3) → E}
    (r : ℝ) (v0 : Qa ℝ (Fin 3))
    (v d : ℝ → Qa ℝ (Fin 3)) (s θ : ℝ) (i : Fin 2)
    (hg : Qt ℝ g (asZ r v0 v s θ)) :
    aW4 (L ∘ g) r v0 v d s θ i =
      L (aW4 g r v0 v d s θ i) := by
  have h := L.hasFDerivAt.comp (asZ r v0 v s θ) hg.hasFDerivAt
  simp only [aW4, h.fderiv, ContinuousLinearMap.comp_apply, map_smul, map_add]
theorem tWF {E : Type*} [Qe E] [Qp ℝ E]
    (L : E →L[ℝ] ℝ) {g : Qa ℝ (Fin 3) → E}
    {v d : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    {r ρ K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : Qz v (-Real.pi) Real.pi)
    (hper : v (-Real.pi) = v Real.pi)
    (hg : Qj ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ)
    (hvb : MapsTo v (Icc (-Real.pi) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (-Real.pi) Real.pi)))
    (hinc : ∀ t ∈ Icc (-Real.pi) Real.pi, ∀ u ∈ Icc (-Real.pi) Real.pi,
      v u - v t = ∫ θ in t..u, d θ)
    (hD : ∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (x : aW) (test : aW → ℝ) (ht : Qg ℝ 1 test) (i : Fin 2) :
    (∫ z in closedBall x r, L (aTu g r v0 v d x i z) * test z +
      L (aYN g r v0 v x z) *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      r * ∫ θ in (-Real.pi)..Real.pi,
        L (g (v θ)) * test (ad2 x (r, θ)) * Proofs.lT.lO θ i := by
  have hgL : Qj ℝ 1 (L ∘ g) (ball 0 (2 * ρ)) :=
    L.contDiff.comp_contDiffOn hg
  have hDL : ∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ,
      ‖fderiv ℝ (L ∘ g) y‖ ≤ ‖L‖ * K := by
    intro y hy
    have hym : y ∈ ball (0 : Qa ℝ (Fin 3)) (2 * ρ) :=
      (closedBall_subset_ball (by linarith)) hy
    have hgd := (hg.contDiffAt (isOpen_ball.mem_nhds hym)).differentiableAt one_ne_zero
    rw [(L.hasFDerivAt.comp y hgd.hasFDerivAt).fderiv]
    exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hD y hy) (norm_nonneg L))
  have h := (tWG hr hρ (mul_nonneg (norm_nonneg L) hK)
    hv hper hgL h0 hvb hd hinc hDL x test ht i).2
  calc
    _ = ∫ z in closedBall x r, aTu (L ∘ g) r v0 v d x i z * test z +
        aYN (L ∘ g) r v0 v x z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
      apply setIntegral_congr_fun isClosed_closedBall.measurableSet
      intro z hz
      have hm : asZ r v0 v (bLy x z).1 (bLy x z).2 ∈
          ball (0 : Qa ℝ (Fin 3)) (2 * ρ) :=
        (closedBall_subset_ball (by linarith)) (tWH hr h0 hvb x hz)
      have hgd := (hg.contDiffAt (isOpen_ball.mem_nhds hm)).differentiableAt one_ne_zero
      simp only [aTu, jsz L r v0 v d _ _ i hgd,
        aYN, Function.comp_apply]
    _ = _ := h
end PoincareMT.aqW
end
section
noncomputable section
open Set Filter MeasureTheory Manifold Bundle
open scoped Topology Manifold ContDiff Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [Qc lQ M]
  [Qf (𝓡 3) ∞ M] {N : ℕ}
set_option maxHeartbeats 1200000 in
theorem t1Q (g : RiemannianMetric 3 M)
    (e : M → Qa ℝ (Fin N)) (he : Qy (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (compact : Qd (univ : Set M)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ p q, edist (e p) (e q) ≤ (C : ℝ≥0∞) * g.edist p q := by
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨c, _B, hc, _hB, hb⟩ := eqk g e he hinj compact
  have hroot : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  let C : ℝ≥0 := ⟨(Real.sqrt c)⁻¹, (inv_pos.mpr hroot).le⟩
  have hC : 0 < C := inv_pos.mpr hroot
  have hnorm (p : M) : ‖mfderiv (𝓡 3) (𝓡 N) e p‖ ≤ (C : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg
    intro v
    have d7 := (hb p (mfderiv (𝓡 3) (𝓡 N) e p v)).1
    rw [jsA g e p (hinj p)] at d7
    change c * ‖(show EuclideanSpace ℝ (Fin N) from mfderiv (𝓡 3) (𝓡 N) e p v)‖ ^ 2 ≤
      inner ℝ v v at d7
    rw [real_inner_self_eq_norm_sq] at d7
    have hmul : Real.sqrt c *
        ‖(show EuclideanSpace ℝ (Fin N) from mfderiv (𝓡 3) (𝓡 N) e p v)‖ ≤ ‖v‖ := by
      apply (sq_le_sq₀ (by positivity) (norm_nonneg v)).mp
      rw [mul_pow, Real.sq_sqrt hc.le]
      exact d7
    rw [norm_tangentSpace_vectorSpace]
    have hh : ‖(show EuclideanSpace ℝ (Fin N) from mfderiv (𝓡 3) (𝓡 N) e p v)‖ ≤
        ‖v‖ / Real.sqrt c :=
      (le_div_iff₀ hroot).mpr (by simpa only [mul_comm] using hmul)
    calc
      _ ≤ ‖v‖ / Real.sqrt c := hh
      _ = (C : ℝ) * ‖v‖ := by
        change ‖v‖ / Real.sqrt c = (Real.sqrt c)⁻¹ * ‖v‖
        rw [div_eq_mul_inv, mul_comm]
  refine ⟨C, hC, fun p q => ?_⟩
  change edist (e p) (e q) ≤ (C : ℝ≥0∞) * Manifold.riemannianEDist (𝓡 3) p q
  rw [Manifold.riemannianEDist]
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  simp only [ENNReal.mul_iInf_of_ne hC0 ENNReal.coe_ne_top, le_iInf_iff]
  intro path abf
  rw [lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc]
  have hcomp : Qo 𝓘(ℝ, ℝ) (𝓡 3) 1
      (path ∘ projIcc 0 1 zero_le_one) (Icc 0 1) :=
    contMDiffOn_comp_projIcc_iff.mpr abf
  have hh := t1R isOpen_univ
    (he.of_le (by norm_num)).contMDiffOn C
    (fun y _ => M40.jtd (hnorm y)) hcomp
    (fun _ _ => mem_univ _)
  simpa using hh
theorem t1S
    (g : RiemannianMetric 3 M) (e : M → Qa ℝ (Fin N))
    (he : Qy (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (compact : Qd (univ : Set M)) {γ : yW (M := M)}
    (D : aok g γ) :
    ∃ C : ℝ≥0, LipschitzOnWith C (e ∘ D.map) n7 := by
  obtain ⟨C, _hC, hbound⟩ := t1Q g e he hinj compact
  let K : ℝ≥0 := ⟨D.axD, D.aLK⟩
  have hK : ENNReal.ofReal D.axD = (K : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal D.aLK
  refine ⟨C * K, fun x hx y hy => ?_⟩
  have hm : (C : ℝ≥0∞) * g.edist (D.map x) (D.map y) ≤
      C * (ENNReal.ofReal D.axD * ENNReal.ofReal ‖x - y‖) := by
    gcongr
    exact D.bZR ⟨x, hx⟩ ⟨y, hy⟩
  have hh := (hbound (D.map x) (D.map y)).trans
    hm
  simpa only [Function.comp_apply, hK, ENNReal.coe_mul, edist_dist, dist_eq_norm,
    mul_assoc] using hh
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aKP
local notation "ang" => (fun x : ℝ =>
  (Subtype.mk (Proofs.lT.lO x) (Proofs.lT.amC x) : q9))
private theorem or3 {M : Type u} {n : ℕ}
    (dQ : Fin n → M × ℝ → M) (beta : Fin n → aW → ℝ)
    (L : List (Fin n)) (p : Fin n → ℝ) (x y : ℝ)
    (hxy : Proofs.lT.lO x = Proofs.lT.lO y) (q : M) :
    bmA dQ (fun j r => beta j (Proofs.lT.lO r)) L p x q =
      bmA dQ (fun j r => beta j (Proofs.lT.lO r)) L p y q := by
  induction L with
  | nil => rfl
  | cons j L ih => simp only [bmA, ih, hxy]
variable {M : Type u} [Qb M] [Qc lQ M]
  [Qf (𝓡 3) ∞ M] {a b : ℝ} {F : bY 3 M (Icc a b)}
  {J : Set ℝ} {n : ℕ}
theorem or4 (C : bFj F J)
    (z w : lQ) (h : dPE z = dPE w) :
    z 2 = w 2 ∧
      qo (C.loops (z 2)) (z 0) = qo (C.loops (w 2)) (w 0) ∧
      qo (C.loops (z 2)) (z 1) = qo (C.loops (w 2)) (w 1) := by
  have ht : z 2 = w 2 := congrArg Prod.snd h
  have hx : ang (z 0) = ang (w 0) := congrArg (fun v => v.1.1) h
  have hy : ang (z 1) = ang (w 1) := congrArg (fun v => v.1.2) h
  refine ⟨ht, ?_, ?_⟩
  · calc
      _ = C.loops (z 2) (ang (z 0)) := (C.loops (z 2)).boundary (ang (z 0))
      _ = C.loops (w 2) (ang (w 0)) := by rw [ht, hx]
      _ = _ := ((C.loops (w 2)).boundary (ang (w 0))).symm
  · calc
      _ = C.loops (z 2) (ang (z 1)) := (C.loops (z 2)).boundary (ang (z 1))
      _ = C.loops (w 2) (ang (w 1)) := by rw [ht, hy]
      _ = _ := ((C.loops (w 2)).boundary (ang (w 1))).symm
theorem t8k (C : bFj F J)
    (dQ : Fin n → M × ℝ → M) (beta : Fin n → aW → ℝ)
    (L : List (Fin n)) (q : M) (z w : lQ) (h : dPE z = dPE w)
    (p : Fin n → ℝ) :
    cal C dQ (fun j x => beta j (Proofs.lT.lO x)) L q (p, z) =
      cal C dQ (fun j x => beta j (Proofs.lT.lO x)) L q (p, w) := by
  have hx := congrArg Subtype.val (congrArg (fun v => v.1.1) h)
  have hy := congrArg Subtype.val (congrArg (fun v => v.1.2) h)
  obtain ⟨_, hcx, hcy⟩ := or4 C z w h
  simp only [cal, hcx, hcy,
    or3 dQ beta L p (z 0) (w 0) hx,
    or3 dQ beta L p (z 1) (w 1) hy]
private theorem or5 {k : ℕ} (i : Fin k)
    (Q : (Fin (k * 3) → ℝ) × lQ → lQ)
    (w : (Fin (k * 3) → ℝ) × lQ) (hQ : Qt ℝ Q w) :
    (fderiv ℝ (fun p => Q (p, w.2)) w.1).comp (cQn i) =
      (fderiv ℝ Q w).comp ((cQn i).prod (0 : (Fin 3 → ℝ) →L[ℝ] lQ)) := by
  have u7 : fderiv ℝ (fun p => Q (p, w.2)) w.1 = (fderiv ℝ Q w).comp
      ((ContinuousLinearMap.id ℝ (Fin (k * 3) → ℝ)).prod
        (0 : (Fin (k * 3) → ℝ) →L[ℝ] lQ)) := by
    simpa +instances only [Function.comp_def, Prod.eta, id_eq] using!
      (hQ.hasFDerivAt.comp w.1
        ((hasFDerivAt_id (𝕜 := ℝ) w.1).prodMk (hasFDerivAt_const w.2 w.1))).fderiv
  rw [u7]
  rfl
theorem t8l {k : ℕ} (i : Fin k)
    (Q : (Fin (k * 3) → ℝ) × lQ → lQ)
    (w : (Fin (k * 3) → ℝ) × lQ) (hQ : Qw ℝ 1 Q w)
    (aPN : Function.Bijective
      ((fderiv ℝ (fun p => Q (p, w.2)) w.1).comp (cQn i))) :
    ∃ U : Set ((Fin (k * 3) → ℝ) × lQ),
      IsOpen U ∧ w ∈ U ∧ Qj ℝ 1 Q U ∧
      ∀ v ∈ U, Function.Bijective
        ((fderiv ℝ (fun p => Q (p, v.2)) v.1).comp (cQn i)) := by
  let B : ((Fin (k * 3) → ℝ) × lQ) → (Fin 3 → ℝ) →L[ℝ] lQ :=
    fun v => (fderiv ℝ Q v).comp ((cQn i).prod (0 : (Fin 3 → ℝ) →L[ℝ] lQ))
  have hB : Qu B w :=
    (hQ.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  have hBw : Function.Bijective (B w) := by
    change Function.Bijective ((fderiv ℝ Q w).comp
      ((cQn i).prod (0 : (Fin 3 → ℝ) →L[ℝ] lQ)))
    rw [← or5 i Q w hQ.differentiableAt_one]
    exact aPN
  let A : (Fin 3 → ℝ) ≃L[ℝ] lQ := ContinuousLinearEquiv.ofBijective (B w)
    (LinearMap.ker_eq_bot.mpr hBw.1) (LinearMap.range_eq_top.mpr hBw.2)
  have h6s : B w ∈ range ((↑) : ((Fin 3 → ℝ) ≃L[ℝ] lQ) →
      (Fin 3 → ℝ) →L[ℝ] lQ) := ⟨A, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  have iJ := hB.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds h6s)
  obtain ⟨O, hO, hQO⟩ := hQ.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUsub, hU, hwU⟩ := _root_.mem_nhds_iff.mp (inter_mem hO iJ)
  have hQU : Qj ℝ 1 Q U := hQO.mono (fun _ hx => (hUsub hx).1)
  refine ⟨U, hU, hwU, hQU, ?_⟩
  intro v hv
  rw [or5 i Q v (hQU.contDiffAt (hU.mem_nhds hv)).differentiableAt_one]
  obtain ⟨e, he⟩ := (hUsub hv).2
  change Function.Bijective (B v)
  rw [← he]
  exact e.bijective
end PoincareMT.aKP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aKP
local notation "ang" => (fun x : ℝ =>
  (Subtype.mk (Proofs.lT.lO x) (Proofs.lT.amC x) : q9))
def fJS (K : Set ℝ) : Set lQ :=
  {z | z 0 ∈ Icc 0 acA ∧ z 1 ∈ Icc 0 acA ∧ z 2 ∈ K}
theorem or0 (K : Set ℝ) (hK : Qd K) :
    Qd (fJS K) := by
  let f : (ℝ × ℝ) × ℝ → lQ := fun z => WithLp.toLp 2 ![z.1.1, z.1.2, z.2]
  have hf : Qk f :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
    (continuous_pi (fun i => by
      fin_cases i
      · exact continuous_fst.fst
      · exact continuous_fst.snd
      · exact continuous_snd))
  have himage : f '' ((Icc 0 acA ×ˢ Icc 0 acA) ×ˢ K) = fJS K := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw.1.1, hw.1.2, hw.2⟩
    · intro hz
      refine ⟨((z 0, z 1), z 2), ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩, ?_⟩
      ext i
      fin_cases i <;> rfl
  rw [← himage]
  exact ((isCompact_Icc.prod isCompact_Icc).prod hK).image hf
theorem t8e (K : Set ℝ) (x y : q9) (t : ℝ) (ht : t ∈ K) :
    ∃ z ∈ fJS K, dPE z = ((x, y), t) := by
  obtain ⟨u, hu, hux⟩ := Proofs.lT.cOw x
  obtain ⟨v, hv, hvy⟩ := Proofs.lT.cOw y
  refine ⟨WithLp.toLp 2 ![u, v, t], ⟨hu, hv, ht⟩, ?_⟩
  change ((ang u, ang v), t) = ((x, y), t)
  rw [show ang u = x from Subtype.ext hux, show ang v = y from Subtype.ext hvy]
variable {P : Type*} [Qe P] [Qp ℝ P]
  {M : Type u} [Qb M] [Qc lQ M]
  [Qf (𝓡 3) ∞ M]
theorem jt3 (Gamma : P → ℝ → yW (M := M))
    (J : Set ℝ) (d : ℝ) (hJ : IsOpen J)
    (ahj : Qo 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3) ∞
      (fun w => qo (Gamma w.1 w.2.2) w.2.1) (ball 0 d ×ˢ (univ ×ˢ J)))
    (w : P × lQ) (hp : w.1 ∈ ball 0 d) (ht : w.2 2 ∈ J) (i : Fin 3) :
    Qs 𝓘(ℝ, P × lQ) (𝓡 3) ∞
      (fun z => qo (Gamma z.1 (z.2 2)) (z.2 i)) w := by
  have ao3 : Qg ℝ ∞ (fun z : P × lQ => (z.1, (z.2 i, z.2 2))) :=
    contDiff_fst.prodMk (((EuclideanSpace.proj i : lQ →L[ℝ] ℝ).contDiff.comp
      contDiff_snd).prodMk
        ((EuclideanSpace.proj 2 : lQ →L[ℝ] ℝ).contDiff.comp contDiff_snd))
  exact (ahj.contMDiffAt ((isOpen_ball.prod (isOpen_univ.prod hJ)).mem_nhds
    ⟨hp, mem_univ _, ht⟩)).comp w ao3.contMDiff.contMDiffAt
variable [T2Space M]
set_option maxHeartbeats 600000 in
theorem t8f (Gamma : P → ℝ → yW (M := M))
    (J : Set ℝ) (d : ℝ) (hJ : IsOpen J) (hd : 0 < d)
    (ahj : Qo 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3) ∞
      (fun w => qo (Gamma w.1 w.2.2) w.2.1) (ball 0 d ×ˢ (univ ×ˢ J)))
    (S : Set lQ) (hS : Qd S) (hSJ : ∀ z ∈ S, z 2 ∈ J)
    (O : Set (P × lQ)) (hO : IsOpen O)
    (hcover : ∀ z ∈ S, qo (Gamma 0 (z 2)) (z 0) =
      qo (Gamma 0 (z 2)) (z 1) → (0, z) ∈ O) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ d ∧
      ∀ p ∈ ball 0 delta, ∀ z ∈ S, qo (Gamma p (z 2)) (z 0) =
        qo (Gamma p (z 2)) (z 1) → (p, z) ∈ O := by
  have ae3 : ∀ z ∈ S, ∀ᶠ w : P × lQ in 𝓝 (0, z),
      qo (Gamma w.1 (w.2 2)) (w.2 0) =
        qo (Gamma w.1 (w.2 2)) (w.2 1) → w ∈ O := by
    intro z hz
    by_cases hzo : (0, z) ∈ O
    · filter_upwards [hO.mem_nhds hzo] with w hw
      exact fun _ => hw
    · have hc0 := (jt3 Gamma J d hJ ahj (0, z)
        (mem_ball_self hd) (hSJ z hz) 0).continuousAt
      have hc1 := (jt3 Gamma J d hJ ahj (0, z)
        (mem_ball_self hd) (hSJ z hz) 1).continuousAt
      have hne : qo (Gamma 0 (z 2)) (z 0) ≠
          qo (Gamma 0 (z 2)) (z 1) := fun h => hzo (hcover z hz h)
      filter_upwards [(hc0.ne_iff_eventually_ne hc1).mp hne] with w hw
      exact fun h => (hw h).elim
  have hall := hS.eventually_forall_of_forall_eventually (x₀ := (0 : P))
    (P := fun p z => qo (Gamma p (z 2)) (z 0) =
      qo (Gamma p (z 2)) (z 1) → (p, z) ∈ O) ae3
  obtain ⟨eps, oQ, t8g⟩ := Metric.mem_nhds_iff.mp hall
  exact ⟨min eps d, lt_min oQ hd, min_le_right _ _,
    fun p hp => t8g (ball_subset_ball (min_le_left _ _) hp)⟩
theorem t8h [ProperSpace P]
    (Gamma : P → ℝ → yW (M := M)) (J K : Set ℝ) (d r rho : ℝ)
    (hJ : IsOpen J) (hrd : r < d) (hK : Qd K) (hKJ : K ⊆ J)
    (ahj : Qo 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3) ∞
      (fun w => qo (Gamma w.1 w.2.2) w.2.1) (ball 0 d ×ˢ (univ ×ˢ J))) :
    Qd {w : P × lQ | w.1 ∈ closedBall 0 r ∧ w.2 ∈ fJS K ∧
      rho ≤ dist (ang (w.2 0)) (ang (w.2 1)) ∧
      qo (Gamma w.1 (w.2 2)) (w.2 0) =
        qo (Gamma w.1 (w.2 2)) (w.2 1)} := by
  let S : Set (P × lQ) := closedBall 0 r ×ˢ fJS K
  have hS : Qd S := (isCompact_closedBall (0 : P) r).prod (or0 K hK)
  have hc (i : Fin 3) : Qi
      (fun w : P × lQ => qo (Gamma w.1 (w.2 2)) (w.2 i)) S := by
    intro w hw
    exact (jt3 Gamma J d hJ ahj w
      (closedBall_subset_ball hrd hw.1) (hKJ hw.2.2.2) i).continuousAt.continuousWithinAt
  have hang (i : Fin 3) : Qk (fun w : P × lQ => ang (w.2 i)) :=
    (Proofs.lT.aDi.continuous.comp
      ((EuclideanSpace.proj i : lQ →L[ℝ] ℝ).continuous.comp continuous_snd)).subtype_mk _
  have hsep : IsClosed {w : P × lQ | rho ≤ dist (ang (w.2 0)) (ang (w.2 1))} :=
    isClosed_le continuous_const ((hang 0).dist (hang 1))
  have heq := hS.isClosed.isClosed_eq (hc 0) (hc 1)
  have hcompact := (hS.of_isClosed_subset heq (fun _ hw => hw.1)).inter_right hsep
  convert hcompact using 1
  ext w
  simp only [S, mem_inter_iff, mem_ofPred_eq, mem_prod]
  tauto
end PoincareMT.aKP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "YR" => C(AddCircle c9, ℝ)
theorem tHD
    (F : bY n M (Icc a b)) (hcompact : Qd (univ : Set M))
    {e : M → W} (he : Qy (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qo 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {L : ℝ} (hL : 0 < L) {γ : ℝ → M} (hγp : Function.Periodic γ L)
    (hγ : Qy 𝓘(ℝ, ℝ) (𝓡 n) 2 γ)
    (ajq : ∀ x, jV (n := n) γ x ≠ 0)
    (hunit : ∀ x, oc F (fun y _ => γ y) a x = 1) :
    ∃ T : ℝ, a < T ∧ T < b ∧ ∃ c : ℝ → ℝ → M,
      akG F c (Icc a T) ∧
      (∀ x, c x a = γ ((L / c9) * x)) ∧
      bom F c (Icc a T) := by
  classical
  let : Fact (0 < L) := ⟨hL⟩
  let : Fact (0 < c9) := ⟨Real.two_pi_pos⟩
  have hab : a < b := by
    obtain ⟨s, hs, t, ht, hne⟩ := F.nontrivial
    by_contra! h
    apply hne
    linarith [hs.1, hs.2, ht.1, ht.2]
  let κ := L / c9
  have hκ : 0 < κ := div_pos hL Real.two_pi_pos
  obtain ⟨δ, hδ, hδb, R, J, hR, hJ, cn, a8S, hcn, bE7, tHE,
      z5, hcap, nQ, Rn, Sn, Hn, r, sigma, h, Vn, Wn, v, g,
      hRn, hSn, hHn, a2L, bz5, biO, bmp, dOJ,
      hv, hg, hV, hW, hrU, hr0, alA, _hv0, _hg0⟩ :=
    tHF F hab hcompact
      he hU heU hρ hρe hγp hγ ajq hunit
  have haT : a < a + δ := lt_add_of_pos_right a hδ
  have haB : a < a + 2 * δ := by linarith only [hδ]
  have hTB : a + δ < a + 2 * δ := by linarith only [hδ]
  have hTb : a + δ < b := hTB.trans hδb
  have fcK : Icc a (a + 2 * δ) ⊆ Icc a b := Icc_subset_Icc_right hδb.le
  have dlK : Icc a (a + δ) ⊆ Icc a b := Icc_subset_Icc_right hTb.le
  have dOE : Icc a (a + δ) ⊆ Icc a (a + 2 * δ) :=
    Icc_subset_Icc_right hTB.le
  let czn := bkh F a (a + 2 * δ) fcK haB
  let bE8 := bkh F a (a + δ) dlK haT
  have gri (j : ℕ) : aeE czn (cn j) :=
    bLl (hcn j) a (a + 2 * δ) Subset.rfl haB
  have dy9 (j : ℕ) : aeE bE8 (cn j) :=
    bLl (hcn j) a (a + δ) dOE haT
  obtain ⟨K, hK, af6, _hRm, _hRic⟩ := epA F hcompact
  have epF : awg bE8 K K K :=
    dlF af6 a (a + δ) dlK haT
  have grj (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a (a + δ)) (x : ℝ) :
      abB bE8 (cn j) t x ≤ R :=
    hcap j t (dOE (Ioo_subset_Icc_self ht)) x
  let c : ℝ → ℝ → M := fun x t =>
    ρ (r (projIcc a (a + δ) haT.le t) (x : Qr c9))
  obtain ⟨fcX, aKL, _hinitSpeed, anz⟩ :=
    ofl bE8 haT
      he hU heU hρ hρe hK hR epF (half_pos hκ)
      (show κ / 2 ≤ 3 * κ / 2 by linarith only [hκ]) cn dy9 a8S κ
      bE7 tHE z5 grj Rn Sn Hn r sigma h hRn hSn hHn
      a2L bz5 biO hrU Vn Wn v g bmp dOJ hv hg hV hW alA
  have hc : akG F c (Icc a (a + δ)) := {
    aIH := dlK
    periodic := fcX.periodic
    wA_regular := fcX.wA_regular
    bE3 := fcX.bE3
    immersed := fcX.immersed
    continuous := fcX.continuous
    bbX := fcX.bbX
    bdC := fcX.bdC
    equation := fcX.equation }
  have hc0 (x : ℝ) : c x a = γ (κ * x) := by
    change ρ (r (projIcc a (a + δ) haT.le a) (x : AddCircle c9)) = _
    rw [projIcc_of_mem haT.le ⟨le_rfl, haT.le⟩, hr0, hρe]
  let dzm := (3 * κ / 2) * Real.exp ((K + R) * δ)
  let B0 := K + 2 * K * Real.sqrt R
  let B1 := 4 * Real.sqrt R * J
  let Gmax := dzm ^ 2 * (B0 * δ + B1 * Real.sqrt δ)
  have ohb : 0 ≤ dzm := by dsimp only [dzm]; positivity
  have hB0 : 0 ≤ B0 := by dsimp only [B0]; positivity
  have hB1 : 0 ≤ B1 := by dsimp only [B1]; positivity
  have hGmax : 0 ≤ Gmax := by dsimp only [Gmax]; positivity
  have kY3 (j : ℕ) : 0 < a8S j := (half_pos hκ).trans_le (bE7 j).1
  have hve (j : ℕ) : a8S j * Real.exp ((K + R) * δ) ≤ dzm :=
    mul_le_mul_of_nonneg_right (bE7 j).2 (Real.exp_pos _).le
  have oM (j : ℕ) (t : ℝ) (ht : t ∈ Icc a (a + δ)) (x : ℝ) :
      |oc F (cn j) t x| + |deriv (oc F (cn j) t) x| ≤ dzm + Gmax := by
    have aoM : t - a ≤ δ := by linarith only [ht.2]
    have kY4 : 0 ≤ t - a := sub_nonneg.mpr ht.1
    have bHF := (dy5 bE8 (cn j) (dy9 j)
      epF x (fun u hu => grj j u hu x) ⟨le_rfl, haT.le⟩ ht ht.1).2
    change oc F (cn j) t x ≤
      oc F (cn j) a x * Real.exp ((K + R) * (t - a)) at bHF
    rw [z5] at bHF
    have kT2 : oc F (cn j) t x ≤ dzm :=
      bHF.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left aoM (add_nonneg hK hR))) (kY3 j).le).trans
          (hve j))
    have oR := gq9 bE8 (cn j) (dy9 j)
      hK hR hJ (kY3 j) epF (z5 j) (grj j)
      (fun u hu y => nQ j u ⟨hu.1, hu.2.le⟩ y) ht x
    have hspan : a + δ - a = δ := by ring
    rw [hspan] at oR
    have hcoeff : B0 * (t - a) + B1 * Real.sqrt (t - a) ≤
        B0 * δ + B1 * Real.sqrt δ :=
      add_le_add (mul_le_mul_of_nonneg_left aoM hB0)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt aoM) hB1)
    have tHG : |deriv (oc F (cn j) t) x| ≤ Gmax :=
      oR.trans (mul_le_mul
        (pow_le_pow_left₀ (mul_nonneg (kY3 j).le (Real.exp_pos _).le) (hve j) 2)
        hcoeff (by positivity) (sq_nonneg _))
    rw [abs_of_nonneg (oY.aPJ F (cn j) t x)]
    exact add_le_add kT2 tHG
  have hquot : IsOpenQuotientMap
      (fun z : Icc a (a + δ) × ℝ => (z.1, (z.2 : Qr c9))) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  have cZq (j : ℕ) : Qi (Vn j) (Icc a (a + δ)) := by
    have hlift : Qi (fun z : ℝ × ℝ => Vn j z.2 (z.1 : Qr c9))
        (univ ×ˢ Icc a (a + δ)) :=
      (oY.bdE bE8 (cn j) (dy9 j)).congr
        (fun z hz => bmp j z.2 hz.2 z.1)
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hquot.continuous_comp_iff.mp
      (hlift.comp_continuous
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
        (fun z => ⟨mem_univ _, z.1.2⟩))
  let Vm (j : ℕ) : C(Icc a (a + δ), YR) := ⟨fun t => Vn j t, (cZq j).domRestrict⟩
  let vm : C(Icc a (a + δ), YR) := ⟨fun t => v t, hv.domRestrict⟩
  have hVm : Tendsto Vm atTop (𝓝 vm) :=
    (hv.tendsto_domRestrict_iff_tendstoUniformlyOn cZq).mpr hV
  have tHH (j i : ℕ) (t x : ℝ) :
      abb czn (cn j) i t x = abb F (cn j) i t x := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih =>
      change arh F (cn j) t
        (fun y => abb czn (cn j) i t y) x =
        arh F (cn j) t (fun y => abb F (cn j) i t y) x
      rw [show (fun y => abb czn (cn j) i t y) =
        (fun y => abb F (cn j) i t y) from funext ih]
  have abC (tau s : ℝ) (hat : a < tau) (hts : tau < s) (hsT : s ≤ a + δ) :
      (∀ i (t : Icc tau s), Qy 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
        (fun x => (⟨c x t, abb F c i t x⟩ : TangentBundle (𝓡 n) M))) ∧
      ∀ i, Qi (fun z : ℝ × ℝ =>
        (⟨c z.1 z.2, abb F c i z.2 z.1⟩ : TangentBundle (𝓡 n) M))
        (univ ×ˢ Icc tau s) := by
    have hsub : Icc tau s ⊆ Icc a (a + δ) :=
      fun _ ht => ⟨hat.le.trans ht.1, ht.2.trans hsT⟩
    let inc : C(Icc tau s, Icc a (a + δ)) :=
      ⟨fun t => ⟨t, hsub t.property⟩, continuous_subtype_val.subtype_mk _⟩
    have qO : ∀ i : ℕ, ∃ Ki : ℝ, 0 ≤ Ki ∧ ∀ j (t : Icc tau s) (x : ℝ),
        (czn.metric t).cV (cn j x t) (abb czn (cn j) i t x) ≤ Ki := by
      intro i
      obtain ⟨Ci, _hCi, hYQ⟩ := gq6
        F hcompact i (alpha := a) (B := a + 2 * δ) (R := R) (delta := tau - a)
        le_rfl haB hδb.le hR (sub_pos.mpr hat)
      refine ⟨Real.sqrt Ci, Real.sqrt_nonneg _, ?_⟩
      intro j t x
      rw [tHH]
      change Real.sqrt (aiN F (cn j) i t x) ≤ Real.sqrt Ci
      apply Real.sqrt_le_sqrt
      exact hYQ (a + 2 * δ) haB le_rfl (cn j) (hcn j)
        (fun u hu y => hcap j u (Ioo_subset_Icc_self hu) y) t
        ⟨hat.trans_le t.2.1, (t.2.2.trans hsT).trans_lt hTB⟩
        (sub_le_sub_right t.2.1 a) x
    have tHI (t : Icc tau s) (z : Qr c9) : 0 < vm.comp inc t z := by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      exact alA t (hsub t.property) x
    obtain ⟨_G, η, hzero, _hGrep, _hGlim, hrec⟩ :=
      tDC czn hcompact hat hts (hsT.trans_lt hTB)
        he hU heU hρ hρe cn gri
        (fun j => (Rn j).comp inc) (fun j => (Sn j).comp inc)
        (fun j => (Hn j).comp inc) (fun j => (Vm j).comp inc)
        (r.comp inc) (sigma.comp inc) (h.comp inc) (vm.comp inc)
        ((inc.continuous_precomp.tendsto r).comp hRn)
        ((inc.continuous_precomp.tendsto sigma).comp hSn)
        ((inc.continuous_precomp.tendsto h).comp hHn)
        ((inc.continuous_precomp.tendsto vm).comp hVm)
        (fun j t x => a2L j (inc t) x) (fun j t x => bz5 j (inc t) x)
        (fun j t x => biO j (inc t) x) (fun j t x => bmp j t (hsub t.property) x)
        (fun t z => hrU (inc t) z) tHI qO
        ⟨dzm + Gmax, add_nonneg ohb hGmax,
          fun j t x => oM j t (hsub t.property) x⟩
    have hzero' (t : Icc tau s) (x : ℝ) : η 0 t (x : Qr c9) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x) := by
      rw [hzero]
      exact (aKL (inc t) x).2.2.1.symm
    have hid := kXu F hat hts
      (hsT.trans hTb.le) he hU heU hρ hρe (bsM hc hsub) η hzero' (by
        intro i t x
        have hd := hrec i t x
        change HasDerivAt (fun y : ℝ => η i t (y : AddCircle c9))
          (v t (x : Qr c9) •
            (η (i + 1) t (x : Qr c9) +
              auE (F.connection t) e (ρ (r (inc t) (x : Qr c9)))
                (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r (inc t) (x : Qr c9))
                  (sigma (inc t) (x : Qr c9)))
                (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r (inc t) (x : Qr c9))
                  (η i t (x : Qr c9))))) x at hd
        have hp : e (c x t) = r (inc t) (x : Qr c9) :=
          (aKL (inc t) x).1
        have hs : (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (afv F c t x) : W) =
            sigma (inc t) (x : Qr c9) := (aKL (inc t) x).2.1
        have hv' : oc F c t x = v t (x : Qr c9) :=
          (aKL (inc t) x).2.2.2.1
        erw [← hp, ← hs, ← hv'] at hd
        exact hd)
    exact ⟨hid.2.1, hid.2.2⟩
  refine ⟨a + δ, haT, hTb, c, hc, hc0, ?_⟩
  apply og8 F haT hc
    he hU heU hρ hρe
  · intro i t hat htT
    have hmid : a < (a + t) / 2 := by linarith only [hat]
    have ohc : (a + t) / 2 < t := by linarith only [hat]
    exact (abC ((a + t) / 2) t hmid ohc htT).1 i ⟨t, ohc.le, le_rfl⟩
  · intro tau s hat hts hsT i
    have hmid : a < (a + tau) / 2 := by linarith only [hat]
    have ohd : (a + tau) / 2 < tau := by linarith only [hat]
    exact ((abC ((a + tau) / 2) s hmid (ohd.trans_le hts) hsT).2 i).mono
      (prod_mono Subset.rfl (Icc_subset_Icc_left ohd.le))
  · intro tau t hat htt htT x
    exact anz tau t hat.le htt htT x
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
open amv
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L δ R J : ℝ} [Fact (0 < L)]
local notation "W" => EuclideanSpace ℝ ι
local notation "StateV" => State ((ℤ × Fin 2) × ι)
local notation "X" => C(AddCircle L, W)
local notation "Y" => C(AddCircle c9, W)
local notation "YR" => C(AddCircle c9, ℝ)
theorem tD1
    (F : bY n M (Icc a b)) (hcompact : IsCompact (univ : Set M))
    (hδ : 0 < δ) (aBe : 2 * δ ≤ 1) (hδb : a + 2 * δ < b)
    (hR : 0 ≤ R) (hJ : 0 ≤ J)
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (Vn : ℕ → C(Icc (0 : ℝ) δ, StateV))
    (V : C(Icc (0 : ℝ) δ, StateV))
    (hV : Tendsto Vn atTop (𝓝 V))
    (qn : ℕ → ℝ → ℝ → W)
    (hq : ∀ j, ContDiffOn ℝ ∞ (Function.uncurry (qn j)) (Icc 0 δ ×ˢ univ))
    (zW : ∀ j (t : Icc (0 : ℝ) δ), DifferentiableAt ℝ
      (fun r : ℝ => arK (L := L) r (Vn j t)) 0)
    (psi : ℕ → ℝ → ℝ → ℝ)
    (aad : ∀ j, ContDiffOn ℝ 1 (Function.uncurry (psi j)) (Icc 0 δ ×ˢ univ))
    (hshift : ∀ j t, t ∈ Icc 0 δ → ∀ x,
      psi j t (x + L) = psi j t x + L)
    (cG5 : ∀ j x, psi j 0 x = x)
    (ck6 : ∀ j t, t ∈ Icc 0 δ → ∀ x, 0 < deriv (psi j t) x)
    (azn : ∀ j t, t ∈ Ioo 0 δ → ∀ x,
      HasDerivAt (fun r => psi j r x)
        (deriv (fun y => awC F ρ (a + t)
          (qn j t y) (deriv (qn j t) y)) (psi j t x) / 2) t)
    (m : ℕ → ℝ) (grg : ℝ)
    (hm : ∀ j, m j ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (_hmstar : grg ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hU6 : Tendsto m atTop (𝓝 grg))
    (oM : ∀ j x, oc F (fun y _ => ρ (qn j 0 y)) a x = m j)
    (f : X) (hf : ContDiff ℝ 2 (fun x : ℝ => f (x : AddCircle L)))
    (oC : ∀ eps > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ x : ℝ,
      ‖qn j 0 x - f (x : AddCircle L)‖ < eps ∧
      ‖deriv (qn j 0) x - deriv (fun y : ℝ => f (y : AddCircle L)) x‖ < eps ∧
      ‖deriv (deriv (qn j 0)) x -
        deriv (deriv (fun y : ℝ => f (y : AddCircle L))) x‖ < eps) :
    let κ := L / c9
    let jet := fun (z : StateV) (x : AddCircle L) =>
      (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) z x),
        WithLp.toLp 2 (akB (L := L) 1 1 (by omega) z x))
    let cn := fun j x t => ρ (qn j (t - a) (psi j (t - a) (κ * x)))
    (∀ j (t : Icc (0 : ℝ) δ) (x : ℝ),
      jet (Vn j t) (x : AddCircle L) = (qn j t x, deriv (qn j t) x)) →
    (∀ j (t : Icc (0 : ℝ) δ) x, qn j t x ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (qn j t x) (deriv (qn j t) x) ≠ 0) →
    (∀ j (t : Icc (0 : ℝ) δ) x, qn j t x = e (ρ (qn j t x))) →
    (∀ (t : Icc (0 : ℝ) δ) (x : AddCircle L),
      (jet (V t) x).1 ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (jet (V t) x).1 (jet (V t) x).2 ≠ 0) →
    (∀ x : ℝ, (jet (V ⟨0, le_rfl, hδ.le⟩) (x : AddCircle L)).1 =
      f (x : AddCircle L)) →
    (∀ j, bxP F (cn j) (Icc a (a + 2 * δ))) →
    (∀ j t, t ∈ Icc a (a + 2 * δ) → ∀ x,
      abB F (cn j) t x ≤ R) →
    (∀ j t, t ∈ Ioo a (a + 2 * δ) → ∀ x,
      (F.metric t).cV (cn j x t) (abb F (cn j) 1 t x) ≤
        J / Real.sqrt (t - a)) →
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
      ∃ c0 : ℝ → ℝ → M,
        akG F c0 (Icc a (a + δ)) ∧
        (∀ x, c0 x a = ρ (f ((κ * x : ℝ) : AddCircle L))) ∧
        (∀ x, oc F c0 a x = κ * grg) ∧
        ∃ (Q0 Q1 Q2 : ℕ → C(Icc a (a + δ), Y))
          (q0 q1 q2 : C(Icc a (a + δ), Y)),
          Tendsto Q0 atTop (𝓝 q0) ∧ Tendsto Q1 atTop (𝓝 q1) ∧
          Tendsto Q2 atTop (𝓝 q2) ∧
          (∀ j (t : Icc a (a + δ)) (x : ℝ),
            Q0 j t (x : AddCircle c9) = e (cn (sigma j) x t) ∧
            Q1 j t (x : AddCircle c9) =
              deriv (fun y => e (cn (sigma j) y t)) x ∧
            Q2 j t (x : AddCircle c9) =
              deriv (deriv (fun y => e (cn (sigma j) y t))) x) ∧
          (∀ (t : Icc a (a + δ)) (x : ℝ),
            q0 t (x : AddCircle c9) = e (c0 x t) ∧
            q1 t (x : AddCircle c9) = deriv (fun y => e (c0 y t)) x ∧
            q2 t (x : AddCircle c9) = deriv (deriv (fun y => e (c0 y t))) x) ∧
          ∀ eps > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ (t : Icc a (a + δ)) (x : ℝ),
            ‖e (cn (sigma j) x t) - e (c0 x t)‖ < eps ∧
            ‖deriv (fun y => e (cn (sigma j) y t)) x -
              deriv (fun y => e (c0 y t)) x‖ < eps ∧
            ‖deriv (deriv (fun y => e (cn (sigma j) y t))) x -
              deriv (deriv (fun y => e (c0 y t))) x‖ < eps := by
  classical
  let : Fact (0 < c9) := ⟨Real.two_pi_pos⟩
  dsimp only
  intro aWj anG nT c8Z hzero hcn hcap nQ
  let κ := L / c9
  let jet : StateV → AddCircle L → W × W := fun z x =>
    (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) z x),
      WithLp.toLp 2 (akB (L := L) 1 1 (by omega) z x))
  let cn := fun j x t => ρ (qn j (t - a) (psi j (t - a) (κ * x)))
  have kXN (j : ℕ) (t : Icc (0 : ℝ) δ) (x : ℝ) :
      jet (Vn j t) (x : AddCircle L) = (qn j t x, deriv (qn j t) x) := aWj j t x
  have hκ : 0 < κ := div_pos Fact.out Real.two_pi_pos
  have haδ : a < a + δ := lt_add_of_pos_right a hδ
  have grh : a < a + 2 * δ := by linarith only [hδ]
  have jpr : a + δ < a + 2 * δ := by linarith only [hδ]
  have fcK : Icc a (a + 2 * δ) ⊆ Icc a b := Icc_subset_Icc_right hδb.le
  have dOE : Icc a (a + δ) ⊆ Icc a (a + 2 * δ) :=
    Icc_subset_Icc_right jpr.le
  have dlK : Icc a (a + δ) ⊆ Icc a b := dOE.trans fcK
  let czn := bkh F a (a + 2 * δ) fcK grh
  let bE8 := bkh F a (a + δ) dlK haδ
  have gri (j : ℕ) : aeE czn (cn j) :=
    bLl (hcn j) a (a + 2 * δ) Subset.rfl grh
  have dy9 (j : ℕ) : aeE bE8 (cn j) :=
    bLl (hcn j) a (a + δ) dOE haδ
  obtain ⟨b49, dza, af6, _hRm, _hRic⟩ :=
    epA F hcompact
  have epF : awg bE8 b49 b49 b49 :=
    dlF af6 a (a + δ) dlK haδ
  have tD2 : awg czn b49 b49 b49 :=
    dlF af6 a (a + 2 * δ) fcK grh
  have hT0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have d5l (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 δ) : ContDiff ℝ ∞ (qn j t) := by
    have hmap : ContDiff ℝ ∞ (fun x : ℝ => (t, x)) := contDiff_const.prodMk contDiff_id
    exact (hq j).comp_contDiff hmap (fun _ => ⟨ht, mem_univ _⟩)
  have hU7 (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 δ) : ContDiff ℝ 1 (psi j t) := by
    have hmap : ContDiff ℝ 1 (fun x : ℝ => (t, x)) := contDiff_const.prodMk contDiff_id
    exact (aad j).comp_contDiff hmap (fun _ => ⟨ht, mem_univ _⟩)
  have hU9 (j : ℕ) (t : Icc (0 : ℝ) δ) (x : AddCircle L) :
      (jet (Vn j t) x).1 ∈ U ∧
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (jet (Vn j t) x).1 (jet (Vn j t) x).2 ≠ 0 := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    erw [kXN]
    exact anG j t y
  obtain ⟨K, hK, hKU, _hK0, hKn, mu, Lambda, hmu, aA9,
      _LA, _LB, _LD, aCM, _hAlip, _hBlip, _hDlip⟩ :=
    oe3 F he hU hρ Vn V hV hU9 c8Z
  have hqmem (j : ℕ) (t : Icc (0 : ℝ) δ) (x : ℝ) :
      (qn j t x, deriv (qn j t) x) ∈ K := by
    have hx := hKn j t (x : AddCircle L)
    change jet (Vn j t) (x : AddCircle L) ∈ K at hx
    rwa [kXN] at hx
  have ag1 (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 δ) :
      MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun x => ρ (qn j t x)) := by
    intro x
    exact ((hρ.contMDiffAt (hU.mem_nhds (anG j ⟨t, ht⟩ x).1)).mdifferentiableAt
      (by simp)).comp x ((d5l j t ht).contMDiff.mdifferentiable (by simp) x)
  have aev (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 δ) (x : ℝ) :
      jV (n := n) (fun y => ρ (qn j t y)) x =
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (qn j t x) (deriv (qn j t) x) := by
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (ρ ∘ qn j t) x) 1 = _
    erw [mfderiv_comp x
      ((hρ.contMDiffAt (hU.mem_nhds (anG j ⟨t, ht⟩ x).1)).mdifferentiableAt (by simp))
      ((d5l j t ht).contMDiff.mdifferentiable (by simp) x),
      ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
    rfl
  have jpt (j : ℕ) (x : ℝ) : cn j x a = ρ (qn j 0 (κ * x)) := by
    change ρ (qn j (a - a) (psi j (a - a) (κ * x))) = _
    rw [sub_self, cG5]
  have fcL (j : ℕ) (x : ℝ) : oc F (cn j) a x = κ * m j := by
    calc
      _ = oc F (fun y (_ : ℝ) => ρ (qn j 0 (κ * y))) a x :=
        d5e F (jpt j)
      _ = κ * oc F (fun y (_ : ℝ) => ρ (qn j 0 y)) a (κ * x) :=
        cr5 F (fun y (_ : ℝ) => ρ (qn j 0 y)) (t := a) (x := x)
          (ag1 j 0 hT0 _) (by
          simpa only [mul_one, id_eq] using (hasDerivAt_id x).const_mul κ) hκ.le
      _ = κ * m j := congrArg (κ * ·) (oM j _)
  have c83 (t : ℝ) (ht : t ∈ Icc a (a + δ)) : t - a ∈ Icc (0 : ℝ) δ :=
    ⟨sub_nonneg.mpr ht.1, by linarith only [ht.2]⟩
  let ell := (1 / 2 : ℝ) * Real.exp (-(b49 + R) * ((a + δ) - a)) * Real.sqrt mu
  let upper := (3 / 2 : ℝ) * Real.exp ((b49 + R) * ((a + δ) - a)) * Real.sqrt Lambda
  have eLh (j : ℕ) : 0 < ell ∧ 0 < upper ∧
      ∀ t ∈ Icc (0 : ℝ) δ, ∀ x, ell ≤ deriv (psi j t) x ∧ deriv (psi j t) x ≤ upper := by
    have hb := ofh bE8 haδ
      (fun x t => ρ (qn j (t - a) x)) (fun t => psi j (t - a))
      hκ (hm j).1 (hm j).2 hmu aA9 dza hR epF
      (fun t ht => ag1 j (t - a) (c83 t ht))
      (fun t ht x => by
        rw [aev j (t - a) (c83 t ht)]
        exact (anG j ⟨t - a, c83 t ht⟩ x).2)
      (fun t ht => (hU7 j (t - a) (c83 t ht)).differentiable (by norm_num))
      (fun t ht => ck6 j (t - a) (c83 t ht))
      (fun x => by simpa only [sub_self] using cG5 j x)
      (fun x => by
        change oc F (fun y t => ρ (qn j (t - a) y)) a x = m j
        calc
          _ = oc F (fun y (_ : ℝ) => ρ (qn j 0 y)) a x :=
            d5e F (fun y => by rw [sub_self])
          _ = m j := oM j x)
      (fun t ht x => by
        have hp := aCM t (dlK ht) _ (hqmem j ⟨t - a, c83 t ht⟩ x)
        have heq : awC F ρ t (qn j (t - a) x)
            (deriv (qn j (t - a)) x) =
              (oc bE8 (fun y s => ρ (qn j (s - a) y)) t x ^ 2)⁻¹ := by
          unfold awC
          rw [← aev j (t - a) (c83 t ht)]
          exact congrArg (fun z : ℝ => z⁻¹) (oY.cr6 bE8
            (fun y s => ρ (qn j (s - a) y)) t x).symm
        rwa [heq] at hp)
      (dy9 j) (fun t ht => hcap j t (dOE (Ioo_subset_Icc_self ht)))
    refine ⟨hb.1, hb.2.1, ?_⟩
    intro t ht x
    have hat : a + t ∈ Icc a (a + δ) :=
      ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    simpa only [ell, upper, add_sub_cancel_left] using hb.2.2 (a + t) hat x
  have hell : 0 < ell := (eLh 0).1
  obtain ⟨sigma, Dn, d, oO, kXO, ck4, ck3, hd0⟩ :=
    ofi F hU hρ hδ
      (show δ < b - a by linarith only [hδb, hδ]) hK hKU Vn V hV qn hq
      (fun j t x => (congrArg Prod.fst (aWj j t x)).symm)
      zW hKn psi aad hshift cG5 azn hell
      (fun j t ht x => ((eLh j).2.2 t ht x).1)
      (fun j t ht x => ((eLh j).2.2 t ht x).2)
  let dlL := fun j => cn (sigma j)
  let a8S := fun j => κ * m (sigma j)
  have bE7 (j : ℕ) : a8S j ∈ Icc (κ / 2) (3 * κ / 2) := by
    have hlo := mul_le_mul_of_nonneg_left (hm (sigma j)).1 hκ.le
    have hhi := mul_le_mul_of_nonneg_left (hm (sigma j)).2 hκ.le
    constructor <;> dsimp only [a8S] <;> linarith only [hlo, hhi]
  have bOj : Tendsto a8S atTop (𝓝 (κ * grg)) := by
    simpa only [a8S, Function.comp_def] using
      (tendsto_const_nhds.mul (hU6.comp oO.tendsto_atTop))
  have hm0 : 0 < κ / 2 := half_pos hκ
  have hmV : κ / 2 ≤ 3 * κ / 2 := by linarith only [hκ]
  have ofj : (fun y : ℝ => (jet (V ⟨0, le_rfl, hδ.le⟩)
      (y : AddCircle L)).1) = (fun y : ℝ => f (y : AddCircle L)) := funext hzero
  obtain ⟨Rn, Sn, Hn, r, s, h, hRn, hSn, hHn, a2L, bz5, biO, hrU, hr0⟩ :=
    oe5 czn hcompact hδ
      (show δ ≤ 1 by linarith only [aBe, hδ]) jpr
      hR hm0 hmV he hU heU hρ hρe (fun j => Vn (sigma j)) V Dn d
      (fun j => psi (sigma j)) dlL a8S kXO ck4 (fun j => zW (sigma j))
      (fun j t x => hU9 (sigma j) t (x : AddCircle L))
      (fun j t x => by
        change (jet (Vn (sigma j) t) (x : AddCircle L)).1 =
          e (ρ ((jet (Vn (sigma j) t) (x : AddCircle L)).1))
        rw [kXN]
        exact nT (sigma j) t x)
      (fun t x => c8Z t (x : AddCircle L))
      (by
        change ContDiff ℝ 2 (fun y : ℝ =>
          (jet (V ⟨0, le_rfl, hδ.le⟩) (y : AddCircle L)).1)
        rw [ofj]
        exact hf)
      (by
        intro eps oQ
        obtain ⟨N, hN⟩ := oC eps oQ
        refine ⟨N, fun j hj x => ?_⟩
        have hn : (fun y : ℝ => (jet (Vn (sigma j) ⟨0, le_rfl, hδ.le⟩)
            (y : AddCircle L)).1) = qn (sigma j) 0 :=
          funext fun y => congrArg Prod.fst (aWj (sigma j) ⟨0, le_rfl, hδ.le⟩ y)
        change ‖deriv (deriv (fun y : ℝ => (jet (Vn (sigma j) ⟨0, le_rfl, hδ.le⟩)
          (y : AddCircle L)).1)) x - deriv (deriv (fun y : ℝ =>
            (jet (V ⟨0, le_rfl, hδ.le⟩) (y : AddCircle L)).1)) x‖ < eps
        rw [hn, ofj]
        exact (hN (sigma j) (hj.trans (oO.id_le j)) x).2.2)
      ell hell (fun j t => hU7 (sigma j) t t.property)
      (fun j t x => ((eLh (sigma j)).2.2 t t.property x).1) ck3
      (fun j => cG5 (sigma j)) (fun j => gri (sigma j)) bE7
      (fun j => fcL (sigma j))
      (fun j t ht => hcap (sigma j) t (Ioo_subset_Icc_self ht))
      (fun j t x => by
        change ρ (qn (sigma j) ((a + t) - a)
          (psi (sigma j) ((a + t) - a) (κ * x))) = _
        rw [add_sub_cancel_left]
        exact congrArg ρ (congrArg Prod.fst
          (aWj (sigma j) t (psi (sigma j) t (κ * x)))).symm) hd0
  have grj (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a (a + δ)) (x : ℝ) :
      abB bE8 (dlL j) t x ≤ R :=
    hcap (sigma j) t (dOE (Ioo_subset_Icc_self ht)) x
  have tD3 (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a (a + δ)) (x : ℝ) :
      (bE8.metric t).cV (dlL j x t) (abb bE8 (dlL j) 1 t x) ≤
        J / Real.sqrt (t - a) :=
    nQ (sigma j) t ⟨ht.1, ht.2.trans jpr⟩ x
  obtain ⟨Vs, Ws, v, g, hVs, hWs, hvc, hgc, jpu, jpv,
      fcM, _hv0, _hg0, _hvg⟩ :=
    ofk bE8 haδ hcompact he hU heU hρ hρe
      dza hR hJ epF hm0 hmV dlL (fun j => dy9 (sigma j))
      a8S (κ * grg) bE7 bOj (fun j => fcL (sigma j))
      grj tD3 Rn Sn Hn r s h hRn hSn hHn a2L bz5 biO hrU
  have alA (t : ℝ) (ht : t ∈ Icc a (a + δ)) (x : ℝ) :
      0 < v t (x : AddCircle c9) :=
    (mul_pos hm0 (Real.exp_pos _)).trans_le (fcM t ht x).1
  let c0 : ℝ → ℝ → M := fun x t =>
    ρ (r (projIcc a (a + δ) haδ.le t) (x : AddCircle c9))
  obtain ⟨eLi, aKL, bHF, _hprimitive⟩ :=
    ofl bE8 haδ
      he hU heU hρ hρe dza hR epF hm0 hmV
      dlL (fun j => dy9 (sigma j)) a8S (κ * grg) bE7 bOj
      (fun j => fcL (sigma j)) grj Rn Sn Hn r s h hRn hSn hHn
      a2L bz5 biO hrU Vs Ws v g hVs hWs hvc hgc jpu jpv alA
  have hc0 : akG F c0 (Icc a (a + δ)) := {
    aIH := dlK
    periodic := eLi.periodic
    wA_regular := eLi.wA_regular
    bE3 := eLi.bE3
    immersed := eLi.immersed
    continuous := eLi.continuous
    bbX := eLi.bbX
    bdC := eLi.bdC
    equation := eLi.equation }
  have tD4 (x : ℝ) : c0 x a = ρ (f ((κ * x : ℝ) : AddCircle L)) := by
    change ρ (r (projIcc a (a + δ) haδ.le a) (x : AddCircle c9)) = _
    rw [projIcc_of_mem haδ.le ⟨le_rfl, haδ.le⟩, hr0]
    exact congrArg ρ (hzero (κ * x))
  have hquot : IsOpenQuotientMap
      (fun z : Icc a (a + δ) × ℝ => (z.1, (z.2 : AddCircle c9))) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  have ofm (j : ℕ) : ContinuousOn (Vs j) (Icc a (a + δ)) := by
    have hlift : ContinuousOn (fun z : ℝ × ℝ => Vs j z.2 (z.1 : AddCircle c9))
        (univ ×ˢ Icc a (a + δ)) :=
      (oY.bdE bE8 (dlL j) (dy9 (sigma j))).congr
        (fun z hz => hVs j z.2 hz.2 z.1)
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hquot.continuous_comp_iff.mp
      (hlift.comp_continuous
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
        (fun z => ⟨mem_univ _, z.1.2⟩))
  have tD5 (j : ℕ) : ∃ G : C(Icc a (a + δ), YR),
      ∀ (t : Icc a (a + δ)) (x : ℝ),
        G t (x : AddCircle c9) = deriv (oc bE8 (dlL j) t) x := by
    exact tDz czn (dlL j) (gri (sigma j))
      dza hR hJ (hm0.trans_le (bE7 j).1) tD2
      (fcL (sigma j))
      (fun t ht => hcap (sigma j) t (Ioo_subset_Icc_self ht))
      (fun t ht => nQ (sigma j) t ht) haδ.le jpr
  have ofn (j : ℕ) : ContinuousOn (Ws j) (Icc a (a + δ)) := by
    obtain ⟨G, hG⟩ := tD5 j
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply G.continuous.congr
    intro t
    apply ContinuousMap.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact (hG t x).trans (hWs j t t.property x).symm
  let Vm (j : ℕ) : C(Icc a (a + δ), YR) := ⟨fun t => Vs j t, (ofm j).domRestrict⟩
  let Gm (j : ℕ) : C(Icc a (a + δ), YR) := ⟨fun t => Ws j t, (ofn j).domRestrict⟩
  let vm : C(Icc a (a + δ), YR) := ⟨fun t => v t, hvc.domRestrict⟩
  let gm : C(Icc a (a + δ), YR) := ⟨fun t => g t, hgc.domRestrict⟩
  have hVm : Tendsto Vm atTop (𝓝 vm) :=
    (hvc.tendsto_domRestrict_iff_tendstoUniformlyOn ofm).mpr jpu
  have hGm : Tendsto Gm atTop (𝓝 gm) :=
    (hgc.tendsto_domRestrict_iff_tendstoUniformlyOn ofn).mpr jpv
  obtain ⟨D, Z, d0, z0, hD, hZ, tD6, tD7, _hDZformula, _hdzformula, huniform⟩ :=
    tD8 bE8 he hU heU hρ hρe dlL c0
      (fun j => b0q (dy9 (sigma j))) eLi
      Rn Sn Hn Vm Gm r s h vm gm hRn hSn hHn hVm hGm a2L bz5 biO
      (fun j t => hVs j t t.property) (fun j t => hWs j t t.property)
      (fun t x => (aKL t x).1.symm)
      (fun t x => (aKL t x).2.1.symm)
      (fun t x => (aKL t x).2.2.1.symm)
      (fun t x => (aKL t x).2.2.2.1.symm)
      (fun t x => (aKL t x).2.2.2.2.symm)
  refine ⟨sigma, oO, c0, hc0, tD4, ?_, Rn, D, Z, r, d0, z0,
    hRn, hD, hZ, ?_, ?_, huniform⟩
  · intro x
    exact bHF x
  · intro j t x
    exact ⟨a2L j t x, tD6 j t x⟩
  · intro t x
    exact ⟨(aKL t x).1.symm, tD7 t x⟩
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 400000
open Set Filter Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.afq
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space bY.aK7 bY.aK8
  bY.aK9 bY.bsl
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Ql M] [Qx M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M] {K : oz n M}
noncomputable def fpt (S : afq K)
    (P : agf K)
    (q : (S.ar9 P 0).apv.f9.carrier) (j k : ℕ) :
    ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  fun z => ((S.rescaling ((S.ar9 P j).apv.subsequence k)).flow.metric
    z.1).c7 (S.eyH P j k ∘ (extChartAt (𝓡 n) q).symm) z.2
theorem yDP (S : afq K)
    (P : agf K)
    (q : (S.ar9 P 0).apv.f9.carrier) (j k : ℕ)
    (t : ℝ) {y : Qa ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡 n) q).target)
    (hs : S.blv P j ((extChartAt (𝓡 n) q).symm y) ∈
      (S.ar9 P j).apv.exhaustion k) :
    S.fpt P q j k (t, y) =
      S.eyG P q j k (t + 1, y) := by
  let f := S.dF4 P j k ∘ (extChartAt (𝓡 n) q).symm
  let e := (Poincare.Manifold.buK (𝓡 n) M).symm
  let R := S.rescaling ((S.ar9 P j).apv.subsequence k)
  have hf : Qq (𝓡 n) (𝓡 n) f y :=
    ((S.mdc P j k hs).comp y
      ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hy))).mdifferentiableAt (by simp)
  have hd := mfderiv_comp y (e.contMDiff.mdifferentiable (by simp) (f y)) hf
  have hm : (S.cTV j ((S.ar9 P j).apv.subsequence k)).w9
      (t + 1) = R.flow.shrink.metric t := by
    change R.flow.shrink.metric (t + 1 + -1) = _
    congr 1
    ring
  change (R.flow.metric t).c7 (e ∘ f) y =
    ((S.cTV j ((S.ar9 P j).apv.subsequence k)).w9
      (t + 1)).c7 f y
  rw [hm]
  ext v w
  change (R.flow.metric t).inner (e (f y))
      (mfderiv (𝓡 n) (𝓡 n) (e ∘ f) y v) (mfderiv (𝓡 n) (𝓡 n) (e ∘ f) y w) =
    (R.flow.shrink.metric t).inner (f y)
      (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w)
  rw [hd]
  rfl
theorem yDI (S : afq K)
    (P : agf K) {σ : ℕ → ℕ}
    (kH : ∀ j, S.blv P j ''
      closure ((S.ar9 P 0).apv.exhaustion j) ⊆
        (S.ar9 P j).apv.exhaustion (σ j))
    (qO : ∀ q : (S.ar9 P 0).apv.f9.carrier, ∀ r : ℕ,
      ∀ A : Set (ℝ × Qa ℝ (Fin n)), Qd A →
      A ⊆ Iio 1 ×ˢ (extChartAt (𝓡 n) q).target → Qn
        (fun j => iteratedFDeriv ℝ r (S.eyG P q j (σ j)))
        (iteratedFDeriv ℝ r (fun z : ℝ × Qa ℝ (Fin n) =>
          ((S.drq P).metric z.1).c7
            (extChartAt (𝓡 n) q).symm z.2)) atTop A)
    (q : (S.ar9 P 0).apv.f9.carrier) (r : ℕ)
    {A : Set (ℝ × Qa ℝ (Fin n))} (hA : Qd A)
    (hAU : A ⊆ Iio 0 ×ˢ (extChartAt (𝓡 n) q).target) :
    Qn (fun j => iteratedFDeriv ℝ r (S.fpt P q j (σ j)))
      (iteratedFDeriv ℝ r (fun z : ℝ × Qa ℝ (Fin n) =>
        ((S.dee P).flow.metric z.1).c7
          (extChartAt (𝓡 n) q).symm z.2)) atTop A := by
  let d : ℝ × Qa ℝ (Fin n) := (1, 0)
  let shift := fun z : ℝ × Qa ℝ (Fin n) => z + d
  have hshift : Qk shift := continuous_id.add continuous_const
  have mdg : shift '' A ⊆ Iio 1 ×ˢ (extChartAt (𝓡 n) q).target := by
    rintro _ ⟨z, hz, rfl⟩
    have hh := hAU hz
    exact ⟨by change z.1 + 1 < 1; have := hh.1; change z.1 < 0 at this; linarith,
      by simpa only [shift, d, Prod.snd_add, add_zero] using hh.2⟩
  have h := ((qO q r (shift '' A) (hA.image hshift) mdg).comp shift).mono
    (subset_preimage_image shift A)
  have hc : Qi (fun z : ℝ × Qa ℝ (Fin n) =>
      (extChartAt (𝓡 n) q).symm z.2) A :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.comp continuous_snd.continuousOn
      (fun z hz => (hAU hz).2)
  obtain ⟨s, hs⟩ := (S.ar9 P 0).apv.aoZ
    (hA.image_of_continuousOn hc)
  apply (h.congr ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop s] with j hj z hz
    let V := (extChartAt (𝓡 n) q).target ∩ (extChartAt (𝓡 n) q).symm ⁻¹'
      (S.ar9 P 0).apv.exhaustion j
    have hV : IsOpen V := (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 n) q)
      ((S.ar9 P 0).apv.ae9 j)
    have heq : EqOn (S.fpt P q j (σ j))
        (fun p => S.eyG P q j (σ j) (p + d))
        ((univ : Set ℝ) ×ˢ V) := by
      intro p hp
      change S.fpt P q j (σ j) (p.1, p.2) =
        S.eyG P q j (σ j) (p.1 + 1, p.2 + 0)
      rw [add_zero]
      exact S.yDP P q j (σ j) p.1 hp.2.1
        (kH j (mem_image_of_mem _ (subset_closure hp.2.2)))
    have hzV : z ∈ (univ : Set ℝ) ×ˢ V :=
      ⟨mem_univ _, (hAU hz).2, (S.ar9 P 0).apv.auQ hj
        (hs (mem_image_of_mem _ hz))⟩
    exact (iteratedFDeriv_comp_add_right (𝕜 := ℝ)
      (f := S.eyG P q j (σ j)) r d z).symm.trans
        (((baA (isOpen_univ.prod hV) heq r) hzV).symm)
  · intro z hz
    have heq : (fun p : ℝ × Qa ℝ (Fin n) =>
        ((S.drq P).metric (p + d).1).c7
          (extChartAt (𝓡 n) q).symm (p + d).2) =
        (fun p : ℝ × Qa ℝ (Fin n) =>
          ((S.dee P).flow.metric p.1).c7
            (extChartAt (𝓡 n) q).symm p.2) := by
      funext p
      change ((S.drq P).metric (p.1 + 1)).c7
        (extChartAt (𝓡 n) q).symm (p.2 + 0) = _
      rw [add_zero]
      rfl
    exact (iteratedFDeriv_comp_add_right (𝕜 := ℝ)
      (f := fun p : ℝ × Qa ℝ (Fin n) =>
        ((S.drq P).metric p.1).c7
          (extChartAt (𝓡 n) q).symm p.2) r d z).symm.trans
      (congrArg (fun f => iteratedFDeriv ℝ r f z) heq)
end PoincareMT.afq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem dTt {n : ℕ}
    {B B' : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ}
    (h : ∀ a b : Fin n, B (EuclideanSpace.basisFun (Fin n) ℝ a)
      (EuclideanSpace.basisFun (Fin n) ℝ b) =
        B' (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) :
    B = B' := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  intro a
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  exact h a
theorem d5.dpg
    {n : ℕ} (C : d5 n) (gM : C.metric) (DM : aO gM)
    (q : C.carrier) (t : ℝ) (p : Qa ℝ (Fin n))
    (hp : p ∈ (extChartAt (𝓡 n) q).target)
    (gE : RiemannianMetric n (Qa ℝ (Fin n))) (DE : aO gE)
    (h : ∀ᶠ x in 𝓝 p, ∀ a b : Fin n,
      gE.jd x (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) =
      C.ahT q (fun _ y v w ↦ gM.inner y v w) a b (t, x)) :
    DE.aF p = DM.aF ((extChartAt (𝓡 n) q).symm p) := by
  let c := extChartAt (𝓡 n) q
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp (inter_mem (extChartAt_target_mem_nhds' hp) h)
  apply DE.av9 DM hVo
    (fun x hx ↦ (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q
      (hV hx).1).contMDiffAt (extChartAt_target_mem_nhds' (hV hx).1)
        |>.contMDiffWithinAt) (x := p) (hx := hpV)
  intro x hx
  have hB : gE.jd x = gM.c7 c.symm x :=
    dTt (hV hx).2
  exact fun u v ↦ congrArg (fun B ↦ B u v) hB
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Ql M] [Qx M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M]
  {K : oz n M} {tau : ℝ} {R : aUH K tau}
theorem bMQ.dpg
    {L : ccf n} {J : Set ℝ} {U : Set L.carrier.carrier}
    (e : bMQ (R := R) L (J ×ˢ U)) (hU : IsOpen U)
    (q : L.carrier.carrier) (p : ℝ × Qa ℝ (Fin n)) (ht : J ∈ 𝓝 p.1)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target ∧ (extChartAt (𝓡 n) q).symm p.2 ∈ U)
    (gE : RiemannianMetric n (Qa ℝ (Fin n))) (DE : aO gE)
    (h : ∀ᶠ x in 𝓝 p.2, ∀ a b : Fin n,
      gE.jd x (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) = bUk e q a b (p.1, x)) :
    DE.aF p.2 = (R.flow.connection p.1).aF
      ((e.toFun (p.1, (extChartAt (𝓡 n) q).symm p.2)).2) := by
  let c := extChartAt (𝓡 n) q
  let f : L.carrier.carrier → M := fun y ↦ (e.toFun (p.1, y)).2
  let W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) hU
  have hc (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      Qs (𝓡 n) (𝓡 n) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx.1).contMDiffAt
      (extChartAt_target_mem_nhds' hx.1)
  have hf (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      Qs (𝓡 n) (𝓡 n) ∞ f (c.symm x) :=
    e.dF2 hU ht hx.2
  have hd (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x =
        (mfderiv (𝓡 n) (𝓡 n) f (c.symm x)).comp
          (mfderiv (𝓡 n) (𝓡 n) c.symm x) :=
    mfderiv_comp x ((hf x hx).mdifferentiableAt (by simp))
      ((hc x hx).mdifferentiableAt (by simp))
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp (inter_mem (hW.mem_nhds hp) h)
  apply DE.av9 (R.flow.connection p.1) hVo
    (fun x hx ↦ ((hf x (hV hx).1).comp x (hc x (hV hx).1)).contMDiffWithinAt)
    (x := p.2) (hx := hpV)
  intro x hx
  have hB : gE.jd x =
      (R.flow.metric p.1).c7 (f ∘ c.symm) x := by
    apply dTt
    intro a b
    rw [(hV hx).2 a b]
    change _ = (R.flow.metric p.1).inner (f (c.symm x))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin n) ℝ a))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin n) ℝ b))
    rw [hd x (hV hx).1]
    rfl
  exact fun u v ↦ congrArg (fun B ↦ B u v) hB
namespace ahf
variable {S : afq K} (G : ahf S)
theorem cRr (t : ℝ) (ht : t < 0) (x : G.limit.carrier.carrier) :
    Tendsto (fun k ↦ ((S.rescaling (G.subsequence k)).flow.connection t).aF
      ((G.embedding k).toFun (t, x)).2) atTop
      (𝓝 ((G.limit.flow.connection t).aF x)) := by
  classical
  let c := extChartAt (𝓡 n) x
  let p := c x
  have hp : p ∈ c.target := c.map_source (mem_extChartAt_source x)
  have hcx : (extChartAt (𝓡 n) x).symm p = x := c.left_inv (mem_extChartAt_source x)
  obtain ⟨g, D, V, hVo, hpV, _, heq⟩ := G.limit.carrier.bDa
    (G.limit.flow.metric t) x t p hp
  have hg : ∀ᶠ y in 𝓝 p, ∀ a b : Fin n,
      g.jd y (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) =
      G.limit.carrier.ahT x
        (fun _ y v w ↦ (G.limit.flow.metric t).inner y v w) a b (t, y) :=
    Filter.Eventually.mono (hVo.mem_nhds hpV) heq
  have hreal : ∀ᶠ k : ℕ in atTop,
      ∃ gd : Σ g : RiemannianMetric n (Qa ℝ (Fin n)), aO g,
        ∀ᶠ y in 𝓝 p, ∀ a b : Fin n,
          gd.1.jd y (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ b) =
          bUk (G.embedding k) x a b (t, y) := by
    filter_upwards [bq5 ht, G.f0E x]
      with k hkt hkx
    obtain ⟨gk, Dk, hk⟩ := (G.embedding k).bDa
      (G.ae9 k) x (t, p) hkt ⟨hp, by simpa only [hcx] using hkx⟩
    exact ⟨⟨gk, Dk⟩, hk⟩
  obtain ⟨gd, hgd⟩ := hreal.choice
  have hscalar := aO.d3a
    (l := atTop) (fun k ↦ (gd k).2) D p (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (by
      intro r _ a b
      simp only [OrthonormalBasis.coe_toBasis]
      erw [G.limit.carrier.bXw
        x _ t p g hg r a b]
      apply (G.gDx x r a b (t, p) ht hp).congr'
      filter_upwards [hgd] with k hk
      exact (G.limit.carrier.bXw
        x (dFS (G.embedding k)) t p (gd k).1 hk r a b).symm)
  have hlim : D.aF p = (G.limit.flow.connection t).aF x := by
    simpa only [hcx] using G.limit.carrier.dpg
      (G.limit.flow.metric t) (G.limit.flow.connection t) x t p hp g D hg
  rw [hlim] at hscalar
  apply hscalar.congr'
  filter_upwards [hgd, bq5 ht, G.f0E x]
    with k hk hkt hkx
  simpa only [hcx] using (G.embedding k).dpg
    (G.ae9 k) x (t, p) hkt ⟨hp, by simpa only [hcx] using hkx⟩
      (gd k).1 (gd k).2 hk
theorem cS9 (P : agf K)
    {s t : ℝ} (hst : s ≤ t) (ht : t < 0) (x : G.limit.carrier.carrier) :
    (G.limit.flow.connection s).aF x ≤
      (G.limit.flow.connection t).aF x := by
  obtain ⟨H⟩ := P.structural
  apply le_of_tendsto_of_tendsto (G.cRr s (lt_of_le_of_lt hst ht) x)
    (G.cRr t ht x)
  filter_upwards [bq5 (lt_of_le_of_lt hst ht),
    bq5 ht, G.f0E x] with k hks hkt hkx
  rw [(S.rescaling (G.subsequence k)).dDt s (lt_of_le_of_lt hst ht),
    (S.rescaling (G.subsequence k)).dDt t ht,
    G.wA_time_independent k s t x (mem_of_mem_nhds hks) (mem_of_mem_nhds hkt) hkx]
  exact mul_le_mul_of_nonneg_left ((H.structural M K).cS9 _ _
    (mul_le_mul_of_nonneg_left hst (S.iO _).le)
    (mul_nonpos_of_nonneg_of_nonpos (S.iO _).le ht.le) _)
    (S.iO _).le
theorem eWz (P : agf K)
    (t : ℝ) (ht : t < 0) (x : G.limit.carrier.carrier) :
    ∃ dR : ℝ, HasDerivWithinAt
      (fun s ↦ (G.limit.flow.connection s).aF x) dR (Iio 0) t ∧ 0 ≤ dR := by
  have hd : DifferentiableWithinAt ℝ
      (fun s ↦ (G.limit.flow.connection s).aF x) (Iio 0) t :=
    (G.limit.flow.gwk
    (show t ∈ interior (Iio 0) by simpa only [interior_Iio, mem_Iio] using ht)
    x).differentiableAt.differentiableWithinAt
  refine ⟨_, hd.hasDerivWithinAt, MonotoneOn.derivWithin_nonneg ?_⟩
  intro s hs u hu hsu
  exact G.cS9 P hsu hu x
end ahf
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bGs
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance yGZ (D : d5 3) : Qm D.carrier :=
  connectedSpace_iff_univ.mpr D.connected
variable (C : ℕ → d5.{0} 3)
  (F : ∀ k, bY 3 (C k).carrier (Iic 0)) (p : ∀ k, (C k).carrier)
theorem gLb
    (P : auG)
    {κ : ℝ} (hκ : 0 < κ)
    (hc : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (hnc : ∀ k, aBl (F k) κ)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
      |((F k).connection t).iQ x| ≤ 4)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : al3 C
        (fun k t => (F k).metric (t - δ)) p δ,
      G.f9.aio (G.m4.metric 0) := by
  classical
  let H := c3v C F p P hκ hc hop hnc L hL hbound
    (by norm_num : (-1 : ℝ) < 0) hδ le_rfl
  obtain ⟨σ, hσ, R, ρ, a, b, N, azl, hcovers⟩ :=
    H.fTA (by norm_num)
  let seq := H.sequence.subsequence σ
  let cover : ∀ k j, j ≤ k → axo (seq.flow k).flow.metric
      (seq.flow k).base (-1) δ ((j : ℝ) + 1) (R j) (ρ j) (a j) (b j) (N j) :=
    fun k j hjk => (hcovers k j hjk).choose
  have z8 := bY.jLZ
    (δ := δ) seq azl cover (by
      intro j I bF6 hI
      obtain ⟨l, hl⟩ := bF6.bddBelow
      let s := min (-1) (l - 1)
      have hs : s < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have htime : I ⊆ Ioo s δ := by
        intro t ht
        exact ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith [hl ht]), hI ht⟩
      let W := c3v (fun k => C (σ k)) (fun k => F (σ k))
        (fun k => p (σ k)) P hκ (fun k => hc (σ k)) (fun k => hop (σ k))
        (fun k => hnc (σ k)) (fun k => L (σ k)) (hL.comp hσ.tendsto_atTop)
        (fun k => hbound (σ k)) hs hδ le_rfl
      have hA : 0 < (j : ℝ) + 1 := by positivity
      obtain ⟨a', b', ha', hb', aBS⟩ :=
        W.gDH H.aTF (N := N j)
          hA (azl j).1 (azl j).2.1 (azl j).2.2.1 (azl j).2.2.2
      refine ⟨s, a', htime, ha', ?_, ?_⟩
      · filter_upwards [aBS] with k hk
        intro hjk i
        let cov : axo (W.sequence.flow k).w9
            (W.sequence.flow k).base (-1) δ ((j : ℝ) + 1) (R j) (ρ j) (a j) (b j) (N j) :=
          cover k j hjk
        constructor
        · simpa only [cov, anZ.w9, W, seq, H,
            c3v, edO, auw.subsequence,
            beo, cvu, bY.translate] using
            W.gDI k cov i
        · intro t ht x hx v
          simpa only [cov, anZ.w9, W, seq, H,
            c3v, edO, auw.subsequence,
            beo, cvu, bY.translate] using (hk cov i t ht x hx v).1
      · intro d
        obtain ⟨B, _, nQ⟩ :=
          W.mdx
            P H.aTF bF6 htime (N := N j)
            hA (azl j).1 (azl j).2.1 (azl j).2.2.1 (azl j).2.2.2 d
        exact ⟨B, nQ.mono fun k hk hjk => hk (cover k j hjk)⟩)
  let aeN (k : ℕ) : bY 3 (seq.carrier k).carrier
      ((fun t : ℝ => t - δ) ⁻¹' Iic 0) :=
    (F (σ k)).bd3 δ
  have htime : ∀ s t : ℝ, t < δ → ∀ᶠ k : ℕ in atTop,
      Icc s t ⊆ (fun u : ℝ => u - δ) ⁻¹' Iic 0 := by
    intro s t ht
    exact Eventually.of_forall fun k u hu => by
      change u - δ ≤ 0
      linarith [hu.2]
  obtain ⟨G, hG⟩ := axo.ioM
    aeN (fun _ => rfl) hδ htime cover
    (fun j => (azl j).1) (fun j => by linarith [(azl j).1, (azl j).2.1])
    (fun j => (azl j).2.2.1) z8
  exact ⟨G.c2f hσ, hG⟩
theorem mdH
    (P : auG)
    {κ : ℝ} (hκ : 0 < κ)
    (hc : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (hnc : ∀ k, aBl (F k) κ)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
      |((F k).connection t).iQ x| ≤ 4)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : al3 C
        (fun k t => (F k).metric (t - δ)) p δ,
      (∀ t ∈ Iio δ, G.f9.aio (G.m4.metric t)) ∧
      (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
        (G.m4.connection t).iQ x ≤ 4) ∧
      ∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
        (G.m4.connection t).aaO x := by
  obtain ⟨G, hcomplete⟩ :=
    gLb C F p P hκ hc hop hnc L hL hbound hδ
  let aeN (k : ℕ) := (F k).bd3 δ
  have htime : ∀ a b : ℝ, b < δ → ∀ᶠ k : ℕ in atTop,
      Icc a b ⊆ (fun t : ℝ => t - δ) ⁻¹' Iic 0 := by
    intro a b hb
    exact Eventually.of_forall fun k t ht => by
      change t - δ ≤ 0
      linarith [ht.2]
  have hnorm : ∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
      (G.m4.connection t).iQ x ≤ 4 := by
    apply G.ioL aeN hδ htime
    intro a b hb r _
    filter_upwards [hL.eventually_ge_atTop r] with k hk t ht x hx
    have ht0 : t - δ ≤ 0 := by linarith [ht.2]
    have hx0 := fpy C F P hop k (t - δ) ht0 (p k) r hx
    exact (le_abs_self _).trans
      (hbound k (t - δ) ht0 x (hx0.trans_le (ENNReal.ofReal_le_ofReal hk)))
  refine ⟨G, bY.piF G.f9
    hδ G.m4 G.base hcomplete (by norm_num) hnorm, hnorm, ?_⟩
  apply G.eSK aeN hδ htime
  intro t ht
  exact Eventually.of_forall fun k x => hop k (t - δ) (by
    have h : t < δ := ht
    linarith) x
end PoincareMT.bGs
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal BigOperators
namespace PoincareMT.bGs
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable (C : ℕ → d5.{0} 3)
  (F : ∀ k, bY 3 (C k).carrier (Iic 0)) (p : ∀ k, (C k).carrier)
private theorem yHJ
    {E E' : Type*} [Qe E] [Qp ℝ E]
    [Qe E'] [Qp ℝ E'] [Nontrivial E']
    (L : E' ≃L[ℝ] E) (T : E →L[ℝ] E →L[ℝ] ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hT : ∀ v, a * ‖v‖ ^ 2 ≤ T v v ∧ T v v ≤ b * ‖v‖ ^ 2)
    (v : E') :
    (a / ‖L.symm.toContinuousLinearMap‖ ^ 2) * ‖v‖ ^ 2 ≤
        RiemannianMetric.bCb L T v v ∧
      RiemannianMetric.bCb L T v v ≤
        (b * ‖L.toContinuousLinearMap‖ ^ 2) * ‖v‖ ^ 2 := by
  have hinv : 0 < ‖L.symm.toContinuousLinearMap‖ := L.norm_symm_pos
  have ioN : ‖v‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L v‖ := by
    simpa using L.symm.toContinuousLinearMap.le_opNorm (L v)
  have lHq : ‖v‖ ^ 2 ≤ ‖L.symm.toContinuousLinearMap‖ ^ 2 * ‖L v‖ ^ 2 := by
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ioN
  have lHr : ‖L v‖ ^ 2 ≤ ‖L.toContinuousLinearMap‖ ^ 2 * ‖v‖ ^ 2 := by
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg (L v)) (mul_nonneg (norm_nonneg _) (norm_nonneg v))).mpr
        (L.toContinuousLinearMap.le_opNorm v)
  simp only [RiemannianMetric.dkD]
  constructor
  · apply le_trans _ (hT (L v)).1
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hinv)).mpr
    nlinarith [mul_le_mul_of_nonneg_left lHq ha.le]
  · exact (hT (L v)).2.trans ((mul_le_mul_of_nonneg_left lHr hb).trans_eq (by ring))
theorem p59
    (P : auG)
    (hc : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (radius : ℕ → ℝ) (aao : Tendsto radius atTop atTop)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (radius k),
      |((F k).connection t).iQ x| ≤ 4)
    {E : Type*} [Qe E] [Qp ℝ E]
    (L : Qa ℝ (Fin 3) ≃L[ℝ] E)
    (d : ℕ) (Z : ℕ → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 ≤ R → ∀ᶠ k in atTop,
      ∀ {U : Set E}, IsOpen U →
      ∀ {e : E → (C k).carrier}, Qo 𝓘(ℝ, E) (𝓡 3) ∞ e U →
      (∀ y ∈ U, (mfderiv 𝓘(ℝ, E) (𝓡 3) e y).IsInvertible) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ {x : E}, x ∈ U →
      ((F k).metric 0).edist (p k) (e x) ≤ ENNReal.ofReal R →
      (∀ v, a * ‖v‖ ^ 2 ≤ ((F k).metric (-δ)).aiY e x v v ∧
        ((F k).metric (-δ)).aiY e x v v ≤ b * ‖v‖ ^ 2) →
      (∀ j ≤ d,
        ‖iteratedFDeriv ℝ j (((F k).metric (-δ)).aiY e) x‖ ≤ Z j) →
      ∀ j ≤ d,
        ‖iteratedFDeriv ℝ j (((F k).metric 0).aiY e) x -
          iteratedFDeriv ℝ j (((F k).metric (-δ)).aiY e) x‖ ≤ B * δ := by
  classical
  have lHs : 0 < ‖L.symm.toContinuousLinearMap‖ := L.norm_symm_pos
  let Z' := fun j => ‖L.toContinuousLinearMap‖ ^ (j + 2) * Z j
  obtain ⟨B₀, hB₀, htime⟩ := yHH C F p P
    hc hop radius aao hbound d Z'
    (a := a / ‖L.symm.toContinuousLinearMap‖ ^ 2)
    (b := b * ‖L.toContinuousLinearMap‖ ^ 2) (by positivity) (by positivity)
  let D : ℝ := ∑ j ∈ Finset.range (d + 1), ‖L.symm.toContinuousLinearMap‖ ^ (j + 2)
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => pow_nonneg (norm_nonneg _) _
  refine ⟨D * B₀, mul_nonneg hD hB₀, ?_⟩
  intro R hR
  filter_upwards [htime R hR] with k hk
  intro U hU e he hi δ hδ aBe x hx hdist hell oC j hj
  have hU' : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have he' := RiemannianMetric.nZE L he
  have hi' : ∀ y ∈ L ⁻¹' U, (mfderiv (𝓡 3) (𝓡 3) (e ∘ L) y).IsInvertible :=
    fun y hy => (RiemannianMetric.nZF L e y).mpr
      (hi (L y) hy)
  have hx' : L.symm x ∈ L ⁻¹' U := by simpa using hx
  have be0 : ((F k).metric 0).edist (p k) ((e ∘ L) (L.symm x)) ≤
      ENNReal.ofReal R := by simpa only [Function.comp_apply, L.apply_symm_apply] using hdist
  have hcoeff : ((F k).metric (-δ)).c7 (e ∘ L) (L.symm x) =
      RiemannianMetric.bCb L
        (((F k).metric (-δ)).aiY e x) := by
    change ((F k).metric (-δ)).aiY (e ∘ L) (L.symm x) = _
    simp only [RiemannianMetric.gor, L.apply_symm_apply]
  have fd7 : ∀ v,
      (a / ‖L.symm.toContinuousLinearMap‖ ^ 2) * ‖v‖ ^ 2 ≤
        ((F k).metric (-δ)).c7 (e ∘ L) (L.symm x) v v ∧
      ((F k).metric (-δ)).c7 (e ∘ L) (L.symm x) v v ≤
        (b * ‖L.toContinuousLinearMap‖ ^ 2) * ‖v‖ ^ 2 := by
    intro v
    rw [hcoeff]
    exact yHJ L _ ha hb hell v
  have cRi : ∀ l ≤ d,
      ‖iteratedFDeriv ℝ l (((F k).metric (-δ)).c7 (e ∘ L))
        (L.symm x)‖ ≤ Z' l := by
    intro l hl
    have h := ((F k).metric (-δ)).nZC
      L e l (L.symm x)
    simp only [L.apply_symm_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_left (oC l hl) (pow_nonneg (norm_nonneg _) _))
  have fCt := hk hU' he' hi' hδ aBe hx' be0 fd7 cRi j hj
  have aqe := RiemannianMetric.nZD
    ((F k).metric 0) ((F k).metric (-δ)) L e j (L.symm x)
  simp only [L.apply_symm_apply] at aqe
  have hjD : ‖L.symm.toContinuousLinearMap‖ ^ (j + 2) ≤ D :=
    Finset.single_le_sum (fun l _ => pow_nonneg (norm_nonneg L.symm.toContinuousLinearMap) (l + 2))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact aqe.trans ((mul_le_mul_of_nonneg_left fCt
    (pow_nonneg (norm_nonneg _) _)).trans
      ((mul_le_mul_of_nonneg_right hjD (mul_nonneg hB₀ hδ.le)).trans_eq (by ring)))
end PoincareMT.bGs
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.ami
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable {kappa : ℝ} (S : ami kappa)
local instance afnS (k : ℕ) : Qm (S.term k).carrier.carrier :=
  (S.term k).connectedSpace
variable (G : al3 (fun k => (S.term k).carrier)
  (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1)
theorem gLc :
    ∀ t : ℝ, t < 1 → ∀ x : G.f9.carrier,
      (G.m4.connection t).aaO x := by
  let F (k : ℕ) : bY 3 (S.term k).carrier.carrier
      ((fun t : ℝ => t - 1) ⁻¹' Iic 0) :=
    (S.term k).flow.flow.bd3 1
  apply G.eSK F (by norm_num) ?_ ?_
  · intro a b hb
    exact Eventually.of_forall fun k t ht => by
      change t - 1 ≤ 0
      linarith [ht.2]
  · intro t ht
    change t < 1 at ht
    exact Eventually.of_forall fun k x =>
      (S.term k).flow.au2 (t - 1) (by linarith) x
theorem iCG
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0)) :
    ∀ t : ℝ, t < 1 → G.f9.aio (G.m4.metric t) := by
  intro t ht
  obtain ⟨a, b, ha, hb, hb1, htw⟩ := cmY
    (by norm_num : (0 : ℝ) < 1) isCompact_singleton (singleton_subset_iff.mpr ht)
  let F (k : ℕ) : bY 3 (S.term k).carrier.carrier
      ((fun t : ℝ => t - 1) ⁻¹' Iic 0) :=
    (S.term k).flow.flow.bd3 1
  have hsub (k : ℕ) : Ioo a b ⊆ (fun t : ℝ => t - 1) ⁻¹' Iic 0 := by
    intro u hu
    change u - 1 ≤ 0
    linarith [hu.2]
  let selected : ami kappa :=
    ⟨S.aqS, fun k => S.term (G.subsequence k)⟩
  have aeG : bwv selected := by
    intro r hr
    obtain ⟨C, hC, hbound⟩ := adh r hr
    exact ⟨C, hC, fun k => hbound (G.subsequence k)⟩
  let H := selected.c3v P aeG ha hb hb1.le
  let W : adL H.sequence :=
    G.window F (ha.trans hb) hb1.le 0 hsub
  exact W.drp hcomplete t (htw (mem_singleton t))
end PoincareMT.ami
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.ami
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable {kappa : ℝ} (S : ami kappa)
local instance afnK (k : ℕ) : Qm (S.term k).carrier.carrier :=
  (S.term k).connectedSpace
theorem gLb
    (P : auG)
    (adh : bwv S) :
    ∃ G : al3 (fun k ↦ (S.term k).carrier)
        (fun k t ↦ (S.term k).flow.flow.metric (t - 1)) (fun k ↦ (S.term k).base) 1,
      G.f9.aio (G.m4.metric 0) := by
  classical
  let H := S.c3v P adh
    (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1) le_rfl
  obtain ⟨σ, hσ, R, ρ, a, b, N, azl, hcovers⟩ :=
    H.fTA (by norm_num)
  let seq := H.sequence.subsequence σ
  let selected : ami kappa :=
    ⟨S.aqS, fun k ↦ S.term (σ k)⟩
  have aeG : bwv selected := by
    intro r hr
    obtain ⟨C, hC, hbound⟩ := adh r hr
    exact ⟨C, hC, fun k ↦ hbound (σ k)⟩
  let cover : ∀ k j, j ≤ k → axo (seq.flow k).flow.metric
      (seq.flow k).base (-1) 1 ((j : ℝ) + 1) (R j) (ρ j) (a j) (b j) (N j) :=
    fun k j hjk ↦ (hcovers k j hjk).choose
  have z8 := bY.jLZ
    (δ := 1) seq azl cover (by
      intro j I bF6 hI
      obtain ⟨l, hl⟩ := bF6.bddBelow
      let s := min (-1) (l - 1)
      have hs : s < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have htime : I ⊆ Ioo s 1 := by
        intro t ht
        exact ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith [hl ht]), hI ht⟩
      let W := selected.c3v P aeG hs (by norm_num : (0 : ℝ) < 1) le_rfl
      have hA : 0 < (j : ℝ) + 1 := by positivity
      obtain ⟨a', b', ha', hb', aBS⟩ :=
        W.gDH H.aTF (N := N j)
          hA (azl j).1 (azl j).2.1 (azl j).2.2.1 (azl j).2.2.2
      refine ⟨s, a', htime, ha', ?_, ?_⟩
      · filter_upwards [aBS] with k hk
        intro hjk i
        let cov : axo (W.sequence.flow k).w9
            (W.sequence.flow k).base (-1) 1 ((j : ℝ) + 1) (R j) (ρ j) (a j) (b j) (N j) :=
          cover k j hjk
        constructor
        · simpa only [cov, anZ.w9, W, seq, H, selected,
            c3v, edO, auw.subsequence,
            awl.beo, awl.cvu,
            bY.translate] using W.gDI k cov i
        · intro t ht x hx v
          simpa only [cov, anZ.w9, W, seq, H, selected,
            c3v, edO, auw.subsequence,
            awl.beo, awl.cvu,
            bY.translate] using (hk cov i t ht x hx v).1
      · intro d
        obtain ⟨B, _, hbound⟩ :=
          W.mdx
            P H.aTF bF6 htime (N := N j)
            hA (azl j).1 (azl j).2.1 (azl j).2.2.1 (azl j).2.2.2 d
        exact ⟨B, hbound.mono fun k hk hjk ↦ hk (cover k j hjk)⟩)
  let aeN (k : ℕ) : bY 3 (seq.carrier k).carrier
      ((fun t : ℝ ↦ t - 1) ⁻¹' Iic 0) :=
    (S.term (σ k)).flow.flow.bd3 1
  have htime : ∀ s t : ℝ, t < 1 → ∀ᶠ k : ℕ in atTop,
      Icc s t ⊆ (fun u : ℝ ↦ u - 1) ⁻¹' Iic 0 := by
    intro s t ht
    exact Eventually.of_forall fun k u hu ↦ by
      change u - 1 ≤ 0
      linarith [hu.2]
  obtain ⟨G, hG⟩ := axo.ioM
    aeN (fun _ ↦ rfl) (by norm_num : (0 : ℝ) < 1) htime cover
    (fun j ↦ (azl j).1) (fun j ↦ by linarith [(azl j).1, (azl j).2.1])
    (fun j ↦ (azl j).2.2.1) z8
  exact ⟨G.c2f hσ, hG⟩
end PoincareMT.ami
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
namespace oz
variable {M : Type} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Ql M] [Qx M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M]
theorem yE0
    (K : oz 3 M) (P : auG)
    {t : ℝ} (ht : t ≤ 0) :
    a9p (K.flow.metric t) (K.flow.connection t) (K.kappa / 27) := by
  refine ⟨div_pos K.aqS (by norm_num), ?_⟩
  intro p r hr hbound
  have hr3 : 0 < r / 3 := by positivity
  have hsub : (K.flow.metric t).ball p (r / 3) ⊆ (K.flow.metric t).ball p r := by
    intro q hq
    exact lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith))
  have hvol := K.asd (r / 3) hr3 t ht p (r / 3) hr3 le_rfl (by
    intro s hs q hq
    have aya := P.bmQ M K s t hs.2 ht q
    have htrace := (K.flow.connection t).b82 q
    have yP := (le_abs_self _).trans (hbound q (hsub hq))
    rw [abs_of_nonneg (show 0 ≤ (K.flow.connection s).iQ q from
      Real.sqrt_nonneg _)]
    have jg : (r / 3)⁻¹ ^ 2 = 9 * r⁻¹ ^ 2 := by
      rw [inv_div, div_pow]
      norm_num [div_eq_mul_inv]
    rw [jg]
    norm_num at htrace
    nlinarith [sq_nonneg r⁻¹])
  have hconstant : K.kappa * (r / 3) ^ 3 = (K.kappa / 27) * r ^ 3 := by ring
  rw [hconstant] at hvol
  exact hvol.trans (MeasureTheory.measure_mono hsub)
end oz
namespace ami
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance yE1 (C : d5 3) : Qm C.carrier :=
  connectedSpace_iff_univ.mpr C.connected
variable {kappa : ℝ} (S : ami kappa)
theorem mdC
    (P : auG)
    (G : al3 (fun k => (S.term k).carrier)
      (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1)
    (hcomplete : ∀ t : ℝ, t < 1 → G.f9.aio (G.m4.metric t)) :
    ∀ t : ℝ, t < 1 → a9p
      (G.m4.metric t) (G.m4.connection t) (kappa / 27) := by
  let F (k : ℕ) : bY 3 (S.term k).carrier.carrier
      ((fun t : ℝ => t - 1) ⁻¹' Iic 0) :=
    (S.term k).flow.flow.bd3 1
  have htime (a b : ℝ) (hb : b < 1) :
      ∀ᶠ k : ℕ in atTop, Icc a b ⊆ (fun t : ℝ => t - 1) ⁻¹' Iic 0 :=
    Eventually.of_forall fun k t ht => by
      change t - 1 ≤ 0
      linarith [ht.2]
  have z9 := G.mdD F
    (by norm_num) htime hcomplete (kappa / 27) (by
      intro t ht
      refine Eventually.of_forall fun k x r hr kq => ?_
      have hnc := (S.term k).flow.yE0 P
        (show t - 1 ≤ 0 by change t < 1 at ht; linarith)
      rw [(S.term k).dct] at hnc
      change ENNReal.ofReal ((kappa / 27) * r ^ 3) ≤
        ((S.term k).flow.flow.metric (t - 1)).e6
          (((S.term k).flow.flow.metric (t - 1)).ball x r)
      simpa only [auP] using hnc.2 x r hr kq)
  intro t ht
  refine ⟨div_pos S.aqS (by norm_num), ?_⟩
  intro x r hr kq
  rw [auP]
  exact z9 t ht x r hr kq
end ami
end PoincareMT
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
namespace adL
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
  (G : adL S)
theorem yEI
    {t r ρ : ℝ} (htime : Icc (t - r ^ 2) t ⊆ Ioo T' T)
    (hcomplete : G.f9.aio (G.m4.w9 t))
    (p : G.f9.carrier) (hρ : 0 < ρ) (hρr : ρ < r)
    (kq : ∀ s ∈ Ioc (t - r ^ 2) t, ∀ x ∈ (G.m4.w9 t).ball p r,
      |(G.m4.flow.connection s).iQ x| ≤ r⁻¹ ^ 2) :
    ∀ᶠ k in atTop, ∀ s ∈ Ioc (t - ρ ^ 2) t,
      ∀ x ∈ ((S.flow (G.subsequence k)).w9 t).ball
        ((G.embedding k).toFun (t, p)).2 ρ,
        |((S.flow (G.subsequence k)).flow.connection s).iQ x| ≤ ρ⁻¹ ^ 2 := by
  let g := G.m4.w9 t
  let : EMetricSpace G.f9.carrier := G.f9.bck g
  have ht : t ∈ Ioo T' T := htime ⟨by nlinarith [sq_nonneg r], le_rfl⟩
  obtain ⟨a, hρa, har⟩ := exists_between hρr
  have hr : 0 < r := hρ.trans hρr
  let C := a / ρ
  have hC : 1 < C := (one_lt_div hρ).mpr hρa
  have hCr : C * ρ = a := div_mul_cancel₀ a hρ.ne'
  let A := closure (g.ball p a)
  have hA : Qd A := g.aLd hcomplete p a
  have hAr : A ⊆ g.ball p r := by
    intro x hx
    have hd : edist p x ≤ ENNReal.ofReal a :=
      closure_minimal (fun _ hy => le_of_lt hy)
        (isClosed_le (continuous_const.edist continuous_id) continuous_const) hx
    exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr har)
  have avE : Icc (t - ρ ^ 2) t ⊆ Ioc (t - r ^ 2) t := by
    intro s hs
    exact ⟨by nlinarith [hs.1], hs.2⟩
  have hrad : r⁻¹ ^ 2 < ρ⁻¹ ^ 2 := by
    have hi := (inv_lt_inv₀ hr hρ).mpr hρr
    nlinarith [inv_pos.mpr hρ, inv_pos.mpr hr]
  have hbounds := G.iCw (isCompact_Icc.prod hA)
    (fun z hz => htime ⟨(avE hz.1).1.le, (avE hz.1).2⟩)
    (fun z hz => (le_abs_self _).trans
      (kq z.1 (avE hz.1) z.2 (hAr hz.2)) |>.trans_lt hrad)
  obtain ⟨j, hj⟩ := G.aoZ hA
  filter_upwards [hbounds, G.mdB
    ht hcomplete p hρ hC, eventually_ge_atTop j] with k hk hcover hjk s hs x hx
  obtain ⟨y, hy, rfl⟩ := hcover hx
  rw [hCr] at hy
  have hyA : y ∈ A := subset_closure hy
  have hs' : s ∈ Icc (t - ρ ^ 2) t := ⟨hs.1.le, hs.2⟩
  have hsI : s ∈ Ioo T' T := htime ⟨(avE hs').1.le, hs.2⟩
  change |((S.flow (G.subsequence k)).flow.connection s).iQ
    ((G.embedding k).toFun (t, y)).2| ≤ ρ⁻¹ ^ 2
  rw [← (G.embedding k).f0N hsI ht
    (G.auQ hjk (hj hyA))]
  rw [abs_of_nonneg (show 0 ≤ ((S.flow (G.subsequence k)).flow.connection s).iQ
    ((G.embedding k).toFun (s, y)).2 from Real.sqrt_nonneg _)]
  exact (hk (s, y) ⟨hs', hyA⟩).le
theorem p5E
    {t r : ℝ} (htime : Icc (t - r ^ 2) t ⊆ Ioo T' T)
    (hcomplete : G.f9.aio (G.m4.w9 t))
    (p : G.f9.carrier) (hr : 0 < r) (κ : ℝ)
    (hsource : ∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ᶠ k in atTop,
      (∀ s ∈ Ioc (t - ρ ^ 2) t,
        ∀ x ∈ ((S.flow (G.subsequence k)).w9 t).ball
          ((G.embedding k).toFun (t, p)).2 ρ,
          |((S.flow (G.subsequence k)).flow.connection s).iQ x| ≤ ρ⁻¹ ^ 2) →
      ENNReal.ofReal (κ * ρ ^ n) ≤ ((S.flow (G.subsequence k)).w9 t).e6
        (((S.flow (G.subsequence k)).w9 t).ball ((G.embedding k).toFun (t, p)).2 ρ))
    (kq : ∀ s ∈ Ioc (t - r ^ 2) t, ∀ x ∈ (G.m4.w9 t).ball p r,
      |(G.m4.flow.connection s).iQ x| ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (κ * r ^ n) ≤
      (G.m4.w9 t).e6 ((G.m4.w9 t).ball p r) := by
  have ht : t ∈ Ioo T' T := htime ⟨by nlinarith [sq_nonneg r], le_rfl⟩
  have cQ (ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ < r) :
      ENNReal.ofReal (κ * ρ ^ n) ≤
        (G.m4.w9 t).e6 ((G.m4.w9 t).ball p r) := by
    have ae3 := (hsource ρ hρ hρr).mp
      ((G.yEI htime hcomplete p hρ hρr kq).mono
        fun _ hk ark => ark hk)
    have hv := ge_of_tendsto (G.p5F ht hcomplete p hρ) ae3
    exact hv.trans (measure_mono (fun _ hx =>
      hx.trans_le (ENNReal.ofReal_le_ofReal hρr.le)))
  apply le_of_tendsto (f := fun ρ : ℝ => ENNReal.ofReal (κ * ρ ^ n))
    (x := 𝓝[<] r)
    ((ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow n))).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds] with ρ hρr hρ
  exact cQ ρ hρ hρr
end adL
namespace ami
local instance afnR (C : d5 3) : Qm C.carrier :=
  connectedSpace_iff_univ.mpr C.connected
variable {kappa : ℝ} (S : ami kappa)
theorem j0h
    (G : al3 (fun k => (S.term k).carrier)
      (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1)
    (hcomplete : ∀ t : ℝ, t < 1 → G.f9.aio (G.m4.metric t))
    {t r : ℝ} (ht : t < 1) (p : G.f9.carrier) (hr : 0 < r)
    (kq : ∀ s ∈ Ioc (t - r ^ 2) t, ∀ x ∈ (G.m4.metric t).ball p r,
      |(G.m4.connection s).iQ x| ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (kappa * r ^ 3) ≤ m7 (G.m4.metric t)
      ((G.m4.metric t).ball p r) := by
  let F (k : ℕ) : bY 3 (S.term k).carrier.carrier
      ((fun t : ℝ => t - 1) ⁻¹' Iic 0) :=
    (S.term k).flow.flow.bd3 1
  obtain ⟨a, b, ha, hb, hb1, ko⟩ := cmY
    (by norm_num : (0 : ℝ) < 1) isCompact_Icc
    (show Icc (t - r ^ 2) t ⊆ Iio 1 from fun s hs => hs.2.trans_lt ht)
  have hsub : ∀ k : ℕ, Ioo a b ⊆ (fun u : ℝ => u - 1) ⁻¹' Iic 0 := by
    intro k u hu
    change u - 1 ≤ 0
    linarith [hu.2]
  let W := G.window F (ha.trans hb) hb1.le 0 hsub
  rw [auP]
  apply W.p5E
    ko (hcomplete t ht) p hr kappa ?_ kq
  intro ρ hρ _
  refine Eventually.of_forall fun k hk => ?_
  let B := S.term (G.subsequence (k + 0))
  have hnc := B.flow.asd ρ hρ (t - 1) (by linarith)
    (G.embedding (k + 0) p) ρ hρ le_rfl (by
      intro s hs x hx
      have hs' : s + 1 ∈ Ioc (t - ρ ^ 2) t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hbound := hk (s + 1) hs' x hx
      change |(B.flow.flow.connection (s + 1 - 1)).iQ x| ≤ ρ⁻¹ ^ 2 at hbound
      have hshift : s + 1 - 1 = s := by ring
      rw [hshift] at hbound
      exact hbound)
  rw [B.dct, auP] at hnc
  exact hnc
end ami
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.cck
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance yGZ (D : d5 3) : Qm D.carrier :=
  connectedSpace_iff_univ.mpr D.connected
variable (C : ℕ → d5.{0} 3)
  (K : ∀ k, oz 3 (C k).carrier) (p : ∀ k, (C k).carrier)
theorem gLb
    (P : auG)
    {κ : ℝ} (hκ : 0 < κ) (aaS : ∀ k, (K k).kappa = κ)
    (adh : ∀ r : ℝ, 0 < r → ∃ B : ℝ, 0 ≤ B ∧
      ∀ k t, t ≤ 0 → ∀ x ∈ ((K k).flow.metric 0).ball (p k) r,
        |((K k).flow.connection t).iQ x| ≤ B) :
    ∃ G : al3 C
        (fun k t => (K k).flow.metric (t - 1)) p 1,
      G.f9.aio (G.m4.metric 0) := by
  classical
  let H := c3v C K p P hκ aaS adh
    (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1) le_rfl
  obtain ⟨σ, hσ, R, ρ, a, b, N, azl, hcovers⟩ :=
    H.fTA (by norm_num)
  let seq := H.sequence.subsequence σ
  have aeG : ∀ r : ℝ, 0 < r → ∃ B : ℝ, 0 ≤ B ∧
      ∀ k t, t ≤ 0 → ∀ x ∈ ((K (σ k)).flow.metric 0).ball (p (σ k)) r,
        |((K (σ k)).flow.connection t).iQ x| ≤ B := by
    intro r hr
    obtain ⟨B, hB, hbound⟩ := adh r hr
    exact ⟨B, hB, fun k => hbound (σ k)⟩
  let cover : ∀ k j, j ≤ k → axo (seq.flow k).flow.metric
      (seq.flow k).base (-1) 1 ((j : ℝ) + 1) (R j) (ρ j) (a j) (b j) (N j) :=
    fun k j hjk => (hcovers k j hjk).choose
  have z8 := bY.jLZ
    (δ := 1) seq azl cover (by
      intro j I bF6 hI
      obtain ⟨l, hl⟩ := bF6.bddBelow
      let s := min (-1) (l - 1)
      have hs : s < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have htime : I ⊆ Ioo s 1 := by
        intro t ht
        exact ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith [hl ht]), hI ht⟩
      let W := c3v (fun k => C (σ k)) (fun k => K (σ k))
        (fun k => p (σ k)) P hκ (fun k => aaS (σ k)) aeG
        hs (by norm_num : (0 : ℝ) < 1) le_rfl
      have hA : 0 < (j : ℝ) + 1 := by positivity
      obtain ⟨a', b', ha', hb', aBS⟩ :=
        W.gDH H.aTF (N := N j)
          hA (azl j).1 (azl j).2.1 (azl j).2.2.1 (azl j).2.2.2
      refine ⟨s, a', htime, ha', ?_, ?_⟩
      · filter_upwards [aBS] with k hk
        intro hjk i
        let cov : axo (W.sequence.flow k).w9
            (W.sequence.flow k).base (-1) 1 ((j : ℝ) + 1) (R j) (ρ j) (a j) (b j) (N j) :=
          cover k j hjk
        constructor
        · simpa only [cov, anZ.w9, W, seq, H,
            c3v, edO, auw.subsequence,
            beo, cvu, bY.translate] using
            W.gDI k cov i
        · intro t ht x hx v
          simpa only [cov, anZ.w9, W, seq, H,
            c3v, edO, auw.subsequence,
            beo, cvu, bY.translate] using (hk cov i t ht x hx v).1
      · intro d
        obtain ⟨B, _, hbound⟩ :=
          W.mdx
            P H.aTF bF6 htime (N := N j)
            hA (azl j).1 (azl j).2.1 (azl j).2.2.1 (azl j).2.2.2 d
        exact ⟨B, hbound.mono fun k hk hjk => hk (cover k j hjk)⟩)
  let aeN (k : ℕ) : bY 3 (seq.carrier k).carrier
      ((fun t : ℝ => t - 1) ⁻¹' Iic 0) :=
    (K (σ k)).flow.bd3 1
  have htime : ∀ s t : ℝ, t < 1 → ∀ᶠ k : ℕ in atTop,
      Icc s t ⊆ (fun u : ℝ => u - 1) ⁻¹' Iic 0 := by
    intro s t ht
    exact Eventually.of_forall fun k u hu => by
      change u - 1 ≤ 0
      linarith [hu.2]
  obtain ⟨G, hG⟩ := axo.ioM
    aeN (fun _ => rfl) (by norm_num : (0 : ℝ) < 1) htime cover
    (fun j => (azl j).1) (fun j => by linarith [(azl j).1, (azl j).2.1])
    (fun j => (azl j).2.2.1) z8
  exact ⟨G.c2f hσ, hG⟩
end PoincareMT.cck
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem yLP
    {T0 : ℝ≥0∞} (T B : ℕ → ℝ)
    (hT : ∀ k, 0 < T k ∧ ENNReal.ofReal (T k) < T0)
    (ccm : Monotone T)
    (aV7 : ∀ s : ℝ, ENNReal.ofReal s < T0 →
      ∀ᶠ k in atTop, s < T k)
    {rho v : ℝ} (jD : 0 < rho) (hv : 0 < v)
    (N : ℕ → Type u)
    [∀ k, TopologicalSpace (N k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N k)]
    [∀ k, IsManifold (𝓡 3) ∞ (N k)]
    [∀ k, T3Space (N k)] [∀ k, SecondCountableTopology (N k)]
    [∀ k, ConnectedSpace (N k)]
    [∀ k, MeasurableSpace (N k)] [∀ k, BorelSpace (N k)]
    (O : ∀ k, bY 3 (N k) (Icc (-(T k)) 0))
    (p : ∀ k, N k)
    (kq : ∀ j k, j ≤ k → ∀ s ∈ Icc (-(T j)) 0, ∀ x : N k,
      ((O k).connection s).iQ x ≤ B j)
    (z9 : ∀ᶠ k in atTop, ENNReal.ofReal v ≤
      ((O k).metric 0).e6 (((O k).metric 0).ball (p k) rho))
    (hcompact : ∀ A : ℝ, 0 < A → ∀ᶠ k in atTop,
      IsCompact (closure (((O k).metric 0).ball (p k) A))) :
    let theta : ℝ := min 1 (T 0 / 2)
    let r : ℝ := theta / 2
    let J : ℕ → Set ℝ := fun k => Icc (r - T k) r
    let W : Set ℝ := {t | t < r ∧ ENNReal.ofReal (r - t) < T0}
    (0 < theta ∧ theta ≤ 1 ∧ theta < T 0) ∧
      IsOpen W ∧ W.OrdConnected ∧ Ioo (-theta / 2) (theta / 2) ⊆ W ∧
      ∃ aEf : axa 3 (-theta / 2) (theta / 2),
        ∃ e : ∀ k, (aEf.sequence.carrier k).carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N k,
          (∀ k, e k (aEf.sequence.flow k).base = p k) ∧
          let aeN : ∀ k,
              bY 3 (aEf.sequence.carrier k).carrier (J k) := fun k =>
            ((O k).a5z (e k)).translate (-r)
              (by
                rintro _ ⟨t, ht, rfl⟩
                exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
              ordConnected_Icc
              (by
                refine ⟨r - T k, ⟨le_rfl, ?_⟩, r, ⟨?_, le_rfl⟩, ?_⟩
                all_goals linarith [(hT k).1])
          (∀ k, (aeN k).metric = (aEf.sequence.flow k).flow.metric) ∧
            ∀ a b : ℝ, Icc a b ⊆ W →
              ∃ j : ℕ, 0 ≤ B j ∧ ∀ k, j ≤ k →
                Icc a b ⊆ J k ∧
                  ∀ t ∈ Icc a b, ∀ x : (aEf.sequence.carrier k).carrier,
                    ((aeN k).connection t).iQ x ≤ B j := by
  classical
  dsimp only
  let theta : ℝ := min 1 (T 0 / 2)
  let r : ℝ := theta / 2
  let W : Set ℝ := {t | t < r ∧ ENNReal.ofReal (r - t) < T0}
  have lX : 0 < theta := lt_min zero_lt_one (half_pos (hT 0).1)
  have a4a : theta ≤ 1 := min_le_left _ _
  have ct4 : theta < T 0 :=
    (min_le_right _ _).trans_lt (half_lt_self (hT 0).1)
  have yLQ (k : ℕ) : theta ≤ T k :=
    ct4.le.trans (ccm (Nat.zero_le k))
  have tO (k : ℕ) : Icc (-theta) 0 ⊆ Icc (-(T k)) 0 := by
    intro t ht
    exact ⟨(neg_le_neg (yLQ k)).trans ht.1, ht.2⟩
  have yLR : (Icc (-theta) 0).Nontrivial := by
    refine ⟨-theta, ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩, ?_⟩
    linarith
  let mfq (k : ℕ) : bY 3 (N k) (Icc (-theta) 0) :=
    Poincare.Geometry.bY.ad8.asr
      (O k) (tO k) ordConnected_Icc yLR
  have yLS (k : ℕ) (t : ℝ) (ht : t ∈ Icc (-theta) 0) (x : N k) :
      ((mfq k).connection t).iQ x ≤ B 0 :=
    kq 0 k (Nat.zero_le k) t
      ⟨(neg_le_neg ct4.le).trans ht.1, ht.2⟩ x
  obtain ⟨aEf, yLT⟩ :=
    p7E
      lX jD hv N mfq p yLS z9 hcompact
  choose e eWY mfr using yLT
  have yLU (k : ℕ) (t : ℝ) :
      ((O k).a5z (e k)).metric t =
        (aEf.sequence.flow k).flow.metric (t + theta / 2) :=
    p7K aEf.sequence mfq e mfr k t
  have amu : IsOpen W := by
    change IsOpen (Iio r ∩ (fun t : ℝ => ENNReal.ofReal (r - t)) ⁻¹' Iio T0)
    exact isOpen_Iio.inter (isOpen_Iio.preimage
      (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)))
  have cKv : W.OrdConnected := by
    refine ⟨?_⟩
    intro x hx y hy z hz
    exact ⟨hz.2.trans_lt hy.1,
      (ENNReal.ofReal_le_ofReal (sub_le_sub_left hz.1 r)).trans_lt hx.2⟩
  have ko : Ioo (-theta / 2) (theta / 2) ⊆ W := by
    intro t ht
    refine ⟨ht.2, ?_⟩
    have hrt : r - t ≤ T 0 := by dsimp [r]; linarith [ht.1]
    exact (ENNReal.ofReal_le_ofReal hrt).trans_lt (hT 0).2
  have hB (j : ℕ) : 0 ≤ B j := by
    have hnonneg : 0 ≤ ((O j).connection 0).iQ (p j) :=
      Real.sqrt_nonneg _
    exact hnonneg.trans (kq j j le_rfl 0 ⟨by linarith [(hT j).1], le_rfl⟩ (p j))
  refine ⟨⟨lX, a4a, ct4⟩, amu, cKv, ko, aEf, e, eWY, ?_, ?_⟩
  · intro k
    funext t
    change ((O k).a5z (e k)).metric (t + -r) =
      (aEf.sequence.flow k).flow.metric t
    rw [yLU]
    congr 1
    dsimp [r]
    ring
  · intro a b hab
    by_cases hab' : a ≤ b
    · have ha : a ∈ W := hab ⟨le_rfl, hab'⟩
      have hb : b < r := (hab ⟨hab', le_rfl⟩).1
      obtain ⟨j, hj⟩ := (aV7 (r - a) ha.2).exists
      refine ⟨j, hB j, ?_⟩
      intro k hjk
      constructor
      · intro t ht
        change t ∈ Icc (r - T k) r
        exact ⟨by linarith [ccm hjk, ht.1], ht.2.trans hb.le⟩
      · intro t ht x
        change (((O k).a5z (e k)).connection
          (t + -r)).iQ x ≤ B j
        rw [bY.ibj]
        exact kq j k hjk (t + -r)
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ (e k x)
    · refine ⟨0, hB 0, fun k _ => ⟨?_, ?_⟩⟩
      · intro t ht
        exact (hab' (ht.1.trans ht.2)).elim
      · intro t ht x
        exact (hab' (ht.1.trans ht.2)).elim
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.M30
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem p7J
    {alpha : Type v} {l : Filter alpha} [l.NeBot]
    {M : alpha → Type u} [∀ i, Qb (M i)]
    [∀ i, Qc (Qa ℝ (Fin 3)) (M i)]
    [∀ i, Qf (𝓡 3) ∞ (M i)]
    {aa1 : ∀ i, RiemannianMetric 3 (M i)}
    (aiq : ∀ i, aO (aa1 i))
    (phi : ∀ i, Qa ℝ (Fin 3) → M i)
    {g : RiemannianMetric 3 (Qa ℝ (Fin 3))}
    (D : aO g) (p : Qa ℝ (Fin 3))
    (jw : ∀ᶠ i in l, ∀ᶠ y in 𝓝 p,
      Qs (𝓡 3) (𝓡 3) ∞ (phi i) y ∧
        Function.Injective (mfderiv (𝓡 3) (𝓡 3) (phi i) y))
    (qO : ∀ r : ℕ, r ≤ 2 → ∀ a b : Fin 3,
      Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (aa1 i).c7 (phi i) y
          (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) p) l
        (𝓝 (iteratedFDeriv ℝ r
          (fun y => g.inner y (EuclideanSpace.basisFun (Fin 3) ℝ a)
            (EuclideanSpace.basisFun (Fin 3) ℝ b)) p)))
    (aDz : Tendsto (fun i => (aiq i).agn (phi i p))
      l (𝓝 0)) :
    Tendsto (fun i => (aiq i).aF (phi i p))
      l (𝓝 (D.aF p)) ∧
      D.aaO p := by
  classical
  have hreal : ∀ᶠ i in l,
      ∃ gd : Σ h : RiemannianMetric 3 (Qa ℝ (Fin 3)), aO h,
        (gd.1.jd =ᶠ[𝓝 p] (aa1 i).c7 (phi i)) ∧
        gd.2.aF p = (aiq i).aF (phi i p) ∧
        gd.2.agn p = (aiq i).agn (phi i p) := by
    filter_upwards [jw] with i hi
    obtain ⟨U, mfJ, hU, hpU⟩ := mem_nhds_iff.mp hi
    have hpos : ∀ y ∈ U, ∀ w, w ≠ 0 →
        0 < (aa1 i).c7 (phi i) y w w := by
      intro y hy w hw
      apply (aa1 i).pos (phi i y)
      intro hz
      apply hw
      apply (mfJ hy).2
      rw [map_zero]
      convert! hz using 1
    obtain ⟨h, Dh, V, hV, hpV, hVU, heq⟩ :=
      RiemannianMetric.aIZ hU hpU
        ((aa1 i).c7 (phi i))
        (fun y hy => ((aa1 i).aii
          (mfJ hy).1).contDiffWithinAt)
        (fun y _ a b => (aa1 i).symm (phi i y) _ _) hpos
    have hsmooth : Qo (𝓡 3) (𝓡 3) ∞ (phi i) V :=
      fun y hy => ((mfJ (hVU hy)).1).contMDiffWithinAt
    have d7 : ∀ y ∈ V, ∀ a b : Qh (𝓡 3) y,
        h.inner y a b = (aa1 i).inner (phi i y)
          (mfderiv (𝓡 3) (𝓡 3) (phi i) y a)
          (mfderiv (𝓡 3) (𝓡 3) (phi i) y b) := by
      intro y hy a b
      exact congrArg (fun A => A a b) (heq y hy)
    refine ⟨⟨h, Dh⟩, Filter.Eventually.mono (hV.mem_nhds hpV) heq, ?_, ?_⟩
    · exact Dh.av9 (aiq i) hV hsmooth d7 hpV
    · exact adY.ddj
        Dh (aiq i) hV hsmooth d7 hpV
  obtain ⟨gd, hgd⟩ := hreal.choice
  have hj (r : ℕ) (hr : r ≤ 2) (a b : Fin 3) :
      Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (gd i).1.inner y (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) p) l
        (𝓝 (iteratedFDeriv ℝ r
          (fun y => g.inner y (EuclideanSpace.basisFun (Fin 3) ℝ a)
            (EuclideanSpace.basisFun (Fin 3) ℝ b)) p)) := by
    apply (qO r hr a b).congr'
    filter_upwards [hgd] with i hi
    have heq : (fun y => (gd i).1.inner y (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 p]
        (fun y => (aa1 i).c7 (phi i) y
          (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) :=
      hi.1.mono (fun y hy => congrArg (fun A =>
        A (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) hy)
    exact ((heq.iteratedFDeriv ℝ r).self_of_nhds).symm
  have hd : Tendsto (fun i => (gd i).2.agn p) l (𝓝 0) :=
    aDz.congr' (hgd.mono fun i hi => hi.2.2.symm)
  have hs := aO.d3a
    (fun i => (gd i).2) D p (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis hj
  refine ⟨hs.congr' (hgd.mono fun i hi => hi.2.1), ?_⟩
  exact yMh
    (fun i => (gd i).2) D p (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis hj hd
end PoincareMT.M30
end
section
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem p7V
    (bJI : cTX.{0})
    {n : ℕ} {T τ : ℝ} (hτ : 0 < τ) (hτT : τ < T)
    {S : auw n (-T / 2) (T / 2)}
    (G : adL S)
    (axR : ∀ k, bY n (S.carrier k).carrier (Icc (-T) 0))
    (d7 : ∀ k t, (axR k).metric t =
      (S.flow k).flow.metric (t + T / 2))
    (q : G.f9.carrier) (x₀ : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x₀ r ⊆ (extChartAt (𝓡 n) q).target)
    (α : ℝ) (hα : 0 < α) :
    let U : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
    let Ω := Icc (-τ) 0 ×ˢ Metric.closedBall x₀ r
    let f := fun k (z : ℝ × EuclideanSpace ℝ (Fin n)) =>
      ((axR (G.subsequence k)).metric z.1).c7
        ((fun y => ((G.embedding k).toFun (0, y)).2) ∘
          (extChartAt (𝓡 n) q).symm) z.2
    let g := fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
      (G.m4.flow.metric (z.1 + T / 2)).c7
        (extChartAt (𝓡 n) q).symm z.2
    (∀ᶠ k : ℕ in atTop, ∀ z ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      α * ‖v‖ ^ 2 ≤ f k z v v) →
    (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ∀ z ∈ Ω,
      ‖iteratedFDerivWithin ℝ m (f k) Ω z‖ ≤ C) →
    ∃ B : (ℝ × EuclideanSpace ℝ (Fin n)) →
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      ∃ aGh : bY n U (Icc (-τ) 0),
        ContDiffOn ℝ ∞ B Ω ∧ EqOn B g (interior Ω) ∧
        (∀ z ∈ Ω, ∀ v w : EuclideanSpace ℝ (Fin n),
          B z v w = B z w v) ∧
        (∀ z ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
          α * ‖v‖ ^ 2 ≤ B z v v) ∧
        (∀ t ∈ Icc (-τ) 0, ∀ (x : U) (v w : TangentSpace (𝓡 n) x),
          (aGh.metric t).inner x v w = B (t, x) v w) ∧
        ∀ m : ℕ, TendstoUniformlyOn
          (fun k => iteratedFDerivWithin ℝ m (f k) Ω)
          (iteratedFDerivWithin ℝ m B Ω) atTop Ω := by
  classical
  intro U Ω f g f0Y hbounds
  obtain ⟨B, hB, hBg, hsymm, jG, qO⟩ :=
    yLw
      hτ hτT G axR d7 q x₀ hr hball α f0Y hbounds
  have htime : -τ < 0 := by linarith
  have hsub : Icc (-τ) 0 ⊆ Icc (-T) 0 := by
    rintro t ⟨ht, ht0⟩
    exact ⟨by linarith, ht0⟩
  have hnontrivial : (Icc (-τ) (0 : ℝ)).Nontrivial :=
    ⟨-τ, ⟨le_rfl, htime.le⟩, 0, ⟨htime.le, le_rfl⟩, htime.ne⟩
  let bE8 (j : ℕ) : bY n (S.carrier j).carrier (Icc (-τ) 0) :=
    Poincare.Geometry.bY.ad8.asr
      (axR j) hsub ordConnected_Icc hnontrivial
  have tO (j : ℕ) (t : ℝ) : (bE8 j).metric t = (axR j).metric t := rfl
  have hzero : -T / 2 < 0 ∧ 0 < T / 2 := by constructor <;> linarith
  obtain ⟨N, H, hH⟩ := yMk
    G hzero bE8 q U (Metric.closedBall x₀ r) (isCompact_closedBall x₀ r)
    Metric.ball_subset_closedBall hball
  let apT (k : ℕ) := f (max N k)
  have hcoeff (k : ℕ) (t : ℝ) (x : U) (v w : TangentSpace (𝓡 n) x) :
      ((H k).metric t).inner x v w = apT k (t, x) v w := by
    simpa only [apT, f, tO] using hH k t x v w
  have cvy (m : ℕ) : TendstoUniformlyOn
      (fun k => iteratedFDerivWithin ℝ m (apT k) Ω)
      (iteratedFDerivWithin ℝ m B Ω) atTop Ω := by
    apply (qO m).congr
    filter_upwards [eventually_ge_atTop N] with k hk
    intro z _
    change iteratedFDerivWithin ℝ m (f k) Ω z = iteratedFDerivWithin ℝ m (apT k) Ω z
    simp only [apT, max_eq_right hk]
  let Γ : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    Icc (-τ) 0 ×ˢ (U : Set (EuclideanSpace ℝ (Fin n)))
  let O : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    (univ : Set ℝ) ×ˢ (U : Set (EuclideanSpace ℝ (Fin n)))
  have hΓΩ : Γ ⊆ Ω := fun z hz =>
    ⟨hz.1, Metric.ball_subset_closedBall hz.2⟩
  have hΓ : Γ = Ω ∩ O := by
    ext z
    constructor
    · intro hz
      exact ⟨hΓΩ hz, ⟨mem_univ _, hz.2⟩⟩
    · intro hz
      exact ⟨hz.1.1, hz.2.2⟩
  have hO : IsOpen O := isOpen_univ.prod U.isOpen
  have nQ (A : ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (m : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin n)) (hz : z ∈ Γ) :
      iteratedFDerivWithin ℝ m A Γ z = iteratedFDerivWithin ℝ m A Ω z := by
    rw [hΓ]
    exact iteratedFDerivWithin_inter_open hO ⟨mem_univ _, hz.2⟩
  have hconv (m : ℕ) (K : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hKΓ : K ⊆ Γ) :
      TendstoUniformlyOn
        (fun k => iteratedFDerivWithin ℝ m (apT k) Γ)
        (iteratedFDerivWithin ℝ m B Γ) atTop K := by
    exact (((cvy m).mono (hKΓ.trans hΓΩ)).congr
      (Eventually.of_forall fun k z hz => (nQ (apT k) m z (hKΓ hz)).symm)).congr_right
      (fun z hz => (nQ B m z (hKΓ hz)).symm)
  obtain ⟨aGh, cbN⟩ := yL9 bJI U
    (uniqueDiffOn_Icc htime) H apT B (hB.mono hΓΩ)
    (fun k t _ x v w => hcoeff k t x v w)
    (fun t ht x hx v w => hsymm (t, x) (hΓΩ ⟨ht, hx⟩) v w)
    (fun t ht x hx => ⟨α, hα, fun v => jG (t, x) (hΓΩ ⟨ht, hx⟩) v⟩)
    (fun m K _ hKΓ => hconv m K hKΓ)
  exact ⟨B, aGh, hB, hBg, hsymm, jG, cbN, qO⟩
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem dS3.gCA
    (P : dS3.{u})
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M] [Ql M] [Qx M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Qm M]
    (K : oz 3 M) :
    (∀ t : ℝ, t ≤ 0 → bTx K t) ∨
      Nonempty (bfV K) ∨
      Nonempty (bvY K) ∨
      Nonempty (ais K) := by
  classical
  by_cases hpos : ∀ t : ℝ, t ≤ 0 → bTx K t
  · exact Or.inl hpos
  right
  simp only [bTx] at hpos
  push Not at hpos
  obtain ⟨t, ht, x, v, w, hv, hw, hvw, atw⟩ := hpos
  have aag : (K.flow.connection t).jW x v w v w = 0 := by
    apply le_antisymm _ ((K.flow.connection t).aLF
      x (K.au2 t ht x) v w)
    simpa only [aO.oH, hv, hw, hvw, one_mul,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, div_one] using atw
  obtain ⟨y, a, b, ha, hb, hab, hzero⟩ :=
    K.waF P ht x v w hv hw hvw aag
  exact K.waG P y a b ha hb hab hzero
theorem lCw
    (P : aJL.{u})
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M] [Ql M] [Qx M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Qm M]
    (K : oz 3 M) :
    (∀ t : ℝ, t ≤ 0 → bTx K t) ∨
      Nonempty (bfV K) ∨
      Nonempty (bvY K) ∨
      Nonempty (ais K) :=
  P.dDf.gCA K
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aFe
variable {kappa : ℝ} {S : ami kappa}
  (G : aFe S)
  (e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j))
theorem peC
    (N : d9 (G.limit.flow.flow.metric 0)) (ε : ℝ) (k : ℕ) :
    G.aWz e N ε k '' (univ ×ˢ ({0} : Set ℝ)) =
      (fun x => ((e k).toFun (0, x)).2) '' N.lK := by
  rw [N.amF, image_image]
  rfl
theorem wfb
    (N : d9 (G.limit.flow.flow.metric 0)) (ε : ℝ) (k : ℕ) :
    ((e k).toFun (0, N.center)).2 ∈
      G.aWz e N ε k '' (univ ×ˢ ({0} : Set ℝ)) := by
  rw [G.peC]
  exact mem_image_of_mem _ N.aay
theorem peD
    (N : d9 (G.limit.flow.flow.metric 0)) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hsource : (G.aWz e N ε k).source = univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) :
    let f := G.aWz e N ε k
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) ∧
    ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f.symm f.target ∧
    f '' (univ ×ˢ ({0} : Set ℝ)) ⊆ f.target := by
  let f := G.aWz e N ε k
  have hpair {z : e8} (hz : z ∈ univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) :
      z ∈ N.acG ∧ N.cO z ∈ G.exhaustion k := by
    have hz' : z ∈ f.source := hsource.symm ▸ hz
    exact hz'.1
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact (((e k).fjX (G.ae9 k)
      (t := 0) le_rfl (hpair hz).2).comp z
        (N.acz.contMDiffAt
          (N.aJf.mem_nhds (hpair hz).1))).contMDiffWithinAt
  · intro x hx
    have hxf := f.map_target hx
    rw [hsource] at hxf
    have yQ := (e k).lDj
      (G.ae9 k) (t := 0) le_rfl (hpair hxf).2
    have heq : ((e k).toFun (0, N.cO (f.symm x))).2 = x := f.right_inv hx
    rw [heq] at yQ
    have wL : ((e k).inverse (0, x)).2 = N.cO (f.symm x) := by
      have h := congrArg Prod.snd ((e k).tA (0, N.cO (f.symm x))
        ⟨by simp, (hpair hxf).2⟩)
      have aT8 : (e k).toFun (0, N.cO (f.symm x)) = (0, x) :=
        Prod.ext ((e k).bv0 _ _) heq
      simpa only [aT8] using h
    have hxN : ((e k).inverse (0, x)).2 ∈ N.carrier := by
      rw [wL]
      exact N.acj (hpair hxf).1
    exact ((N.afX.contMDiffAt
      (N.rO.mem_nhds hxN)).comp x yQ).contMDiffWithinAt
  · rintro _ ⟨z, hz, rfl⟩
    apply f.map_source
    rw [hsource]
    have hpos := inv_pos.mpr hε
    exact ⟨hz.1, by simpa only [mem_singleton_iff.mp hz.2] using
      (show          (0 : ℝ) ∈ Ioo (-ε⁻¹) ε⁻¹ from ⟨neg_neg_of_pos hpos, hpos⟩)⟩
theorem fSY
    (N : d9 (G.limit.flow.flow.metric 0)) (k : ℕ)
    (hN : N.carrier ⊆ G.exhaustion k) :
    (G.aWz e N N.epsilon k).source = N.acG := by
  change (N.acG ∩ N.cO ⁻¹' G.exhaustion k) ∩ N.acG = _
  apply inter_eq_right.mpr
  intro z hz
  exact ⟨hz, hN (N.acj hz)⟩
theorem wfc
    (N : d9 (G.limit.flow.flow.metric 0)) {ε : ℝ} (k : ℕ)
    (hsource : (G.aWz e N ε k).source = univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) :
    (G.aWz e N ε k).target =
      (fun x => ((e k).toFun (0, x)).2) '' N.region (-ε⁻¹) ε⁻¹ := by
  let f := G.aWz e N ε k
  have cQ {z : e8} (hz : z ∈ univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) :
      z ∈ N.acG := by
    have hz' : z ∈ f.source := hsource.symm ▸ hz
    exact hz'.1.1
  ext x
  constructor
  · intro hx
    have hz := f.map_target hx
    rw [hsource] at hz
    refine ⟨N.cO (f.symm x), ?_, f.right_inv hx⟩
    refine ⟨N.acj (cQ hz), ?_⟩
    rw [N.aib (cQ hz)]
    exact hz.2
  · rintro ⟨y, hy, rfl⟩
    have hz : N.dD y ∈ f.source := by
      rw [hsource]
      exact ⟨mem_univ _, hy.2⟩
    have h := f.map_source hz
    change ((e k).toFun (0, N.cO (N.dD y))).2 ∈ f.target at h
    rw [N.aif hy.1] at h
    exact h
theorem jK8
    (N : d9 (G.limit.flow.flow.metric 0)) (k : ℕ)
    (hN : N.carrier ⊆ G.exhaustion k) :
    (G.aWz e N N.epsilon k).target =
      (fun x => ((e k).toFun (0, x)).2) '' N.carrier := by
  rw [G.wfc e N k
    (G.fSY e N k hN)]
  congr 1
  ext x
  exact ⟨fun hx => hx.1, fun hx => ⟨hx, (N.aa3 x hx).2⟩⟩
theorem peE
    (N : d9 (G.limit.flow.flow.metric 0)) (k : ℕ)
    (hN : N.carrier ⊆ G.exhaustion k) {x : G.limit.carrier.carrier} (hx : x ∈ N.carrier) :
    (G.aWz e N N.epsilon k).symm ((e k).toFun (0, x)).2 =
      N.dD x := by
  let f := G.aWz e N N.epsilon k
  have hz : N.dD x ∈ f.source := by
    rw [G.fSY e N k hN]
    exact N.aa3 x hx
  have h := f.left_inv hz
  change f.symm ((e k).toFun (0, N.cO (N.dD x))).2 = _ at h
  rw [N.aif hx] at h
  exact h
theorem wfd
    (N : d9 (G.limit.flow.flow.metric 0)) (k : ℕ)
    (hN : N.carrier ⊆ G.exhaustion k) (a b : ℝ) :
    {x | x ∈ (G.aWz e N N.epsilon k).target ∧
      a < ((G.aWz e N N.epsilon k).symm x).2 ∧
      ((G.aWz e N N.epsilon k).symm x).2 < b} =
      (fun x => ((e k).toFun (0, x)).2) '' N.region a b := by
  ext x
  constructor
  · rintro ⟨hx, ha, hb⟩
    rw [G.jK8 e N k hN] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [G.peE e N k hN hy] at ha hb
    exact ⟨y, ⟨hy, ha, hb⟩, rfl⟩
  · rintro ⟨y, ⟨hy, ha, hb⟩, rfl⟩
    simp only [mem_ofPred_eq]
    rw [G.peE e N k hN hy,
      G.jK8 e N k hN]
    exact ⟨mem_image_of_mem _ hy, ha, hb⟩
theorem gDk
    (N : d9 (G.limit.flow.flow.metric 0)) (hN : IsCompact (closure N.carrier)) :
    ∀ᶠ k in atTop,
      let f := G.aWz e N N.epsilon k
      f.source = N.acG ∧
      f.target = (fun x => ((e k).toFun (0, x)).2) '' N.carrier ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f N.acG ∧
      ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f.symm f.target ∧
      f '' (univ ×ˢ ({0} : Set ℝ)) ⊆ f.target := by
  obtain ⟨j, hj⟩ := G.aoZ hN
  filter_upwards [eventually_ge_atTop j] with k hk
  have o7 : N.carrier ⊆ G.exhaustion k :=
    subset_closure.trans (hj.trans (G.auQ hk))
  have hsource := G.fSY e N k o7
  exact ⟨hsource, G.jK8 e N k o7,
    G.peD e N N.epsilon_pos k hsource⟩
end aFe
end PoincareMT
end
end
section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bY
open adY
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qc E M]
  [Qf (𝓡 3) ∞ M]
theorem wf5
    (F : bY 3 M (Iic 0)) (N : d9 (F.metric 0))
    (hcompact : Qd (closure N.carrier)) (cQ : N.epsilon < 1 / 200)
    {κ : Type*} {l : Filter κ} {r : ℝ} (hr : 0 < r)
    {s : κ → ℝ} (hs : Tendsto s l (𝓝 r))
    (tau : κ → ℝ) (kB : ∀ k, tau k ∈ Icc (-1 : ℝ) 0)
    {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ k in l, ∀ z : e8,
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j : ℕ, j ≤ ⌊N.epsilon⁻¹⌋₊ →
        ‖iteratedFDeriv ℝ j (fun y =>
          s k • (F.metric (tau k / s k)).aiY
            (aku N z.1 z.2) y -
          r • (F.metric (tau k / r)).aiY
            (aku N z.1 z.2) y) 0‖ ≤ eta := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E _
  let m := ⌊N.epsilon⁻¹⌋₊
  have hm : 1 ≤ m := by
    have htwo := N.fkh
    omega
  have hlocal (q : M) :
      ∃ U ∈ 𝓝 q, ∀ᶠ k in l, ∀ z : e8,
        z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → N.cO z ∈ U →
        ∀ j : ℕ, j ≤ m →
          ‖iteratedFDeriv ℝ j (fun y =>
            s k • (F.metric (tau k / s k)).aiY
              (aku N z.1 z.2) y -
            r • (F.metric (tau k / r)).aiY
              (aku N z.1 z.2) y) 0‖ ≤ eta := by
    obtain ⟨K, c79, aHh, hK⟩ := local_compact_nhds
      ((isOpen_extChartAt_source (I := 𝓡 3) q).mem_nhds (mem_extChartAt_source q))
    obtain ⟨C, hC, hCj⟩ := lFl
      N cQ q hK aHh m hm le_rfl
    let Z := {z : e8 //
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧ N.cO z ∈ K}
    let f := fun z : Z => aku N z.1.1 z.1.2
    have hf (z : Z) : ∃ U, IsOpen U ∧ (0 : E) ∈ U ∧
        Qo (𝓡 3) (𝓡 3) ∞ (f z) U := by
      refine ⟨aL0 N z.1.2, bjo N z.1.2,
        bmU N z.2.1, ?_⟩
      intro y hy
      exact (a9g N z.1.1 z.1.2 hy).contMDiffWithinAt
    have hmap (z : Z) : f z 0 ∈ K := by
      simpa only [f, cJg] using z.2.2
    have hj (z : Z) (j : ℕ) (_hj₀ : 1 ≤ j) (hj : j ≤ m + 1) :
        ‖iteratedFDeriv ℝ j ((extChartAt (𝓡 3) q) ∘ f z) 0‖ ≤ C :=
      hCj z z.2.1 z.2.2 j hj
    refine ⟨K, c79, ?_⟩
    filter_upwards [F.wfT
      q hK aHh f hf hmap m hC hj hr hs tau kB jh] with k hk z hz hKz j hj
    exact hk ⟨z, hz, hKz⟩ j hj
  choose U hU hbound using hlocal
  obtain ⟨t, _, ht⟩ := hcompact.elim_nhds_subcover U (fun q _ => hU q)
  filter_upwards [t.eventually_all.mpr (fun q _ => hbound q)] with k hk z hz j hj
  have ca6 : N.cO z ∈ closure N.carrier :=
    subset_closure (b6y N z ⟨mem_univ _, hz⟩)
  obtain ⟨q, hqt, hzq⟩ := mem_iUnion₂.mp (ht ca6)
  exact hk q hqt z hz hzq j hj
theorem wfz
    (F : bY 3 M (Iic 0)) (N : d9 (F.metric 0))
    (hcompact : Qd (closure N.carrier)) (cQ : N.epsilon < 1 / 200)
    {κ : Type*} {l : Filter κ} {r : ℝ} (hr : 0 < r)
    {s : κ → ℝ} (hs : Tendsto s l (𝓝 r)) {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ k in l, ∀ u ∈ Icc (-1 : ℝ) 0, ∀ z : e8,
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j : ℕ, j ≤ ⌊N.epsilon⁻¹⌋₊ →
        ‖iteratedFDeriv ℝ j (fun y =>
          s k • (F.metric (u / s k)).aiY
            (aku N z.1 z.2) y -
          r • (F.metric (u / r)).aiY
            (aku N z.1 z.2) y) 0‖ ≤ eta := by
  classical
  let Q (k : κ) (u : ℝ) : Prop := ∀ z : e8,
    z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
    ∀ j : ℕ, j ≤ ⌊N.epsilon⁻¹⌋₊ →
      ‖iteratedFDeriv ℝ j (fun y =>
        s k • (F.metric (u / s k)).aiY
          (aku N z.1 z.2) y -
        r • (F.metric (u / r)).aiY
          (aku N z.1 z.2) y) 0‖ ≤ eta
  let tau (k : κ) : ℝ :=
    if h : ∃ u ∈ Icc (-1 : ℝ) 0, ¬ Q k u then Classical.choose h else 0
  have kB (k : κ) : tau k ∈ Icc (-1 : ℝ) 0 := by
    dsimp only [tau]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · constructor <;> norm_num
  have adX : ∀ᶠ k in l, Q k (tau k) :=
    F.wf5
      N hcompact cQ hr hs tau kB jh
  change ∀ᶠ k in l, ∀ u ∈ Icc (-1 : ℝ) 0, Q k u
  filter_upwards [adX] with k hk u hu
  by_contra hQu
  have hbad : ∃ u ∈ Icc (-1 : ℝ) 0, ¬ Q k u := ⟨u, hu, hQu⟩
  have aOl : ¬ Q k (tau k) := by
    simpa only [tau, dif_pos hbad] using (Classical.choose_spec hbad).2
  exact aOl hk
end PoincareMT.bY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 500000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
open Poincare.Analysis.Calculus
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
local instance ae5e (C : d5.{0} 3) :
    Qm C.carrier := connectedSpace_iff_univ.mpr C.connected
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem lDl
    {E : Type*} [Qe E] [Qp ℝ E]
    [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → G.limit.carrier.carrier}
    (hf : Qo 𝓘(ℝ, E) (𝓡 3) ∞ f U) (τ : ℕ → ℝ) :
    ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ᶠ k in atTop, Qj ℝ ∞ (fun y =>
        ((S.term (G.subsequence k)).flow.flow.metric (τ k)).aiY
          (fun z => ((e k).toFun (0, f z)).2) y -
        (G.limit.flow.flow.metric (τ k)).aiY f y) W := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_between isCompact_singleton hU
    (singleton_subset_iff.mpr hx)
  obtain ⟨j, hj⟩ := G.aoZ₉₉
    (hK.image_of_continuousOn (hf.continuousOn.mono hKU))
  refine ⟨interior K, isOpen_interior, hxK (mem_singleton _), interior_subset.trans hKU, ?_⟩
  filter_upwards [eventually_ge_atTop j] with k hk y hy
  have hym := G.auQ hk (hj (mem_image_of_mem f (interior_subset hy)))
  have hfy := hf.contMDiffAt (hU.mem_nhds (hKU (interior_subset hy)))
  have hmap := ((e k).fj0 (t := 0) le_rfl).contMDiffAt
    ((G.ae9 k).mem_nhds hym) |>.comp y hfy
  exact (((S.term (G.subsequence k)).flow.flow.metric (τ k)).b4O
    hmap |>.sub ((G.limit.flow.flow.metric (τ k)).b4O hfy)).contDiffWithinAt
theorem v86
    (hconv : aqw G e)
    (nT : ∀ j (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion j →
        ((e j).toFun (s, x)).2 = ((e j).toFun (t, x)).2)
    {J : Set ℝ} (hJ : IsCompact J) (bCu : J ⊆ Iic 0)
    (τ : ℕ → ℝ) (hτ : ∀ k, τ k ∈ J) (q : G.limit.carrier.carrier) :
    let U := (extChartAt (𝓡 3) q).target
    let A := fun k y =>
      ((S.term (G.subsequence k)).flow.flow.metric (τ k)).c7
        ((fun x => ((e k).toFun (0, x)).2) ∘ (extChartAt (𝓡 3) q).symm) y -
      (G.limit.flow.flow.metric (τ k)).c7 (extChartAt (𝓡 3) q).symm y
    (∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (A k) W) ∧
    ∀ m K, IsCompact K → K ⊆ U → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (A k)) (fun _ => 0) atTop K := by
  let c := extChartAt (𝓡 3) q
  let B := fun k => ((S.term (G.subsequence k)).flow.flow.metric (τ k)).c7
    ((fun x => ((e k).toFun (0, x)).2) ∘ c.symm)
  let B₀ := fun k => (G.limit.flow.flow.metric (τ k)).c7 c.symm
  let A := fun k y => B k y - B₀ k y
  have hlocal : ∀ x ∈ c.target, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (A k) W := by
    intro x hx
    obtain ⟨W, hW, hxW, _, hs⟩ := lDl
      (e := e) (isOpen_extChartAt_target q) (contMDiffOn_extChartAt_symm (n := ∞) q) τ x hx
    exact ⟨W, hW, hxW, hs⟩
  refine ⟨hlocal, ?_⟩
  intro m K hK hKU
  obtain ⟨j, hj⟩ := G.aoZ₉₉
    (hK.image_of_continuousOn ((contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKU))
  have hreg : ∀ᶠ k in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ (A k) x :=
    b6v hK hKU hlocal
  apply (pbQ (B := fun _ => 0) hreg
    (fun _ _ => contDiffAt_const) m ?_).congr_right
      (fun _ _ => by simp)
  intro a b
  have z8 := hconv.v9c nT q j m a b
    (hJ.prod hK) (by intro p hp; exact ⟨bCu hp.1, hKU hp.2, hj (mem_image_of_mem c.symm hp.2)⟩)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η hη
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp z8 η hη,
    eventually_ge_atTop j] with k hk hkj x hx
  have hcx := (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds (hKU hx))
  have hem := ((e k).fj0 (t := 0) le_rfl).contMDiffAt
    ((G.ae9 k).mem_nhds
      (G.auQ hkj (hj (mem_image_of_mem c.symm hx))))
  have hBs := (((S.term (G.subsequence k)).flow.flow.metric (τ k)).aii
    (hem.comp x hcx) |>.clm_apply (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ a)))
      |>.clm_apply (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ b))
  have dTf := ((G.limit.flow.flow.metric (τ k)).aii hcx
    |>.clm_apply (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ a)))
      |>.clm_apply (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ b))
  have heq : (fun y => A k y (EuclideanSpace.basisFun (Fin 3) ℝ a)
      (EuclideanSpace.basisFun (Fin 3) ℝ b)) =
      (fun y => B k y (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) -
      (fun y => B₀ k y (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) := rfl
  rw [heq, iteratedFDeriv_sub_apply (hBs.of_le (by exact_mod_cast le_top))
    (dTf.of_le (by exact_mod_cast le_top))]
  simp only [zero_apply, iteratedFDeriv_fun_zero, Pi.zero_apply, dist_zero_left]
  rw [norm_sub_rev, ← dist_eq_norm]
  exact hk (τ k, x) ⟨hτ k, hx⟩
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem pb5 (D : aO g) (x : M)
    (u v : Qh (𝓡 n) x) (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    D.oH x (a • u + b • v) (c • u + d • v) =
      D.oH x u v := by
  let : Bundle.RiemannianBundle (Qh (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hnum : D.jW x (a • u + b • v) (c • u + d • v)
      (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) ^ 2 * D.jW x u v u v := by
    simp only [ceb, cki,
      cx2, b8Z,
      bnX, bxr,
      bN8, bst,
      cec, cGe]
    rw [awa, ayW,
      D.awa x v u u v]
    ring
  have acN : g.inner x (a • u + b • v) (a • u + b • v) *
        g.inner x (c • u + d • v) (c • u + d • v) -
        (g.inner x (a • u + b • v) (c • u + d • v)) ^ 2 =
      (a * d - b * c) ^ 2 *
        (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) := by
    change inner ℝ (a • u + b • v) (a • u + b • v) *
        inner ℝ (c • u + d • v) (c • u + d • v) -
        (inner ℝ (a • u + b • v) (c • u + d • v)) ^ 2 = _
    change _ = (a * d - b * c) ^ 2 *
      (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2)
    simp only [inner_add_left, inner_add_right, real_inner_smul_right, real_inner_comm]
    ring
  unfold oH
  rw [hnum, acN]
  field_simp [hdet]
theorem v9W (D : aO g) (x : M)
    (hsec : ∀ u v, g.inner x u u = 1 → g.inner x v v = 1 →
      g.inner x u v = 0 → 0 < D.oH x u v)
    {u v : Qh (𝓡 n) x} (huv : Qv ℝ ![u, v]) :
    0 < D.oH x u v := by
  let : Bundle.RiemannianBundle (Qh (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨a, b, c, d, hdet, hp, hq, hpq⟩ := dxl u v huv
  rw [← D.pb5 x u v a b c d hdet]
  exact hsec _ _ hp hq hpq
theorem v9X (_D : aO g) (x : M)
    {u v : Qh (𝓡 n) x} (huv : Qv ℝ ![u, v]) :
    g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 := by
  let : Bundle.RiemannianBundle (Qh (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨a, b, c, d, _, hp, hq, hpq⟩ := dxl u v huv
  have acN : g.inner x (a • u + b • v) (a • u + b • v) *
        g.inner x (c • u + d • v) (c • u + d • v) -
        (g.inner x (a • u + b • v) (c • u + d • v)) ^ 2 =
      (a * d - b * c) ^ 2 *
        (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) := by
    change inner ℝ (a • u + b • v) (a • u + b • v) *
        inner ℝ (c • u + d • v) (c • u + d • v) -
        (inner ℝ (a • u + b • v) (c • u + d • v)) ^ 2 = _
    change _ = (a * d - b * c) ^ 2 *
      (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2)
    simp only [inner_add_left, inner_add_right, real_inner_smul_right, real_inner_comm]
    ring
  rw [show g.inner x (a • u + b • v) (a • u + b • v) = 1 from hp,
    show g.inner x (c • u + d • v) (c • u + d • v) = 1 from hq,
    show g.inner x (a • u + b • v) (c • u + d • v) = 0 from hpq] at acN
  intro hz
  rw [hz] at acN
  norm_num at acN
end PoincareMT.aO
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem pb7
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (φ : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n))
    (hφ : ∀ᶠ y in 𝓝 x, Qs (𝓡 n) (𝓡 n) ∞ φ y ∧
      Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ y)) :
    ∃ gd : Σ h : RiemannianMetric n (Qa ℝ (Fin n)), aO h,
      (gd.1.jd =ᶠ[𝓝 0]
        fun y => g.c7 φ (y + x)) ∧
      ∀ u v : Qa ℝ (Fin n), gd.2.oH 0 u v =
        D.oH (φ x)
          (mfderiv (𝓡 n) (𝓡 n) φ x u) (mfderiv (𝓡 n) (𝓡 n) φ x v) := by
  obtain ⟨V, hVφ, hVo, hxV⟩ := mem_nhds_iff.mp hφ
  let U := (fun y => y + x) ⁻¹' V
  have hU : IsOpen U := hVo.preimage (continuous_id.add continuous_const)
  have h0 : (0 : Qa ℝ (Fin n)) ∈ U := by
    simpa only [U, mem_preimage, zero_add] using hxV
  have hshift : Qy (𝓡 n) (𝓡 n) ∞ (fun y : Qa ℝ (Fin n) => y + x) :=
    (contDiff_id.add contDiff_const).contMDiff
  have hd (y) (hy : y ∈ U) :
      mfderiv (𝓡 n) (𝓡 n) (fun z => φ (z + x)) y = mfderiv (𝓡 n) (𝓡 n) φ (y + x) := by
    have hh := mfderiv_comp y ((hVφ hy).1.mdifferentiableAt (by simp))
      (hshift.mdifferentiable (by simp) y)
    change mfderiv (𝓡 n) (𝓡 n) (φ ∘ (fun z => z + x)) y = _
    rw [hh]
    ext v
    simp +instances [mfderiv_eq_fderiv, fderiv_add_const]
    rfl
  have hpos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < g.c7 φ (y + x) v v := by
    intro y hy v hv
    apply g.pos (φ (y + x))
    intro hz
    apply hv
    apply (hVφ hy).2
    rw [map_zero]
    convert! hz using 1
  obtain ⟨h, Dh, W, hWo, h0W, hWU, heq⟩ := RiemannianMetric.aIZ hU h0
    (fun y => g.c7 φ (y + x))
    (fun y hy => ((g.aii (hVφ hy).1).comp y
      (contDiff_id.add contDiff_const).contDiffAt).contDiffWithinAt)
    (fun y _ v w => g.symm _ _ _) hpos
  refine ⟨⟨h, Dh⟩, Filter.Eventually.mono (hWo.mem_nhds h0W) heq, ?_⟩
  intro u v
  have hh := Dh.cyk D (f := fun y => φ (y + x)) hWo
    (fun y hy => ((hVφ (hWU hy)).1.comp y hshift.contMDiffAt).contMDiffWithinAt)
    (fun y hy a b => by
      change h.jd y a b = _
      rw [heq y hy]
      simp +instances only [hd y (hWU hy)]
      rfl) h0W u v
  rw [hd 0 (hWU h0W)] at hh
  refine hh.trans ?_
  exact congrArg (fun y : Qa ℝ (Fin n) =>
    D.oH (φ y) (mfderiv (𝓡 n) (𝓡 n) φ y u)
      (mfderiv (𝓡 n) (𝓡 n) φ y v)) (zero_add x)
end PoincareMT.aO
private theorem v9Y
    {α V ι κ : Type*} {l : Filter α}
    [Qe V] [Ja ℝ V]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis ι ℝ V)
    (A : α → MultilinearMap ℝ (fun _ : κ => V) ℝ)
    (B : MultilinearMap ℝ (fun _ : κ => V) ℝ)
    {v : α → κ → V} {w : κ → V}
    (hA : ∀ p : κ → ι, Tendsto (fun k => A k (fun j => b (p j))) l
      (𝓝 (B (fun j => b (p j)))))
    (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun k => A k (v k)) l (𝓝 (B w)) := by
  classical
  have heq (C : MultilinearMap ℝ (fun _ : κ => V) ℝ) (z : κ → V) :
      C z = ∑ p : κ → ι, (∏ j, b.repr (z j) (p j)) * C (fun j => b (p j)) := by
    conv_lhs => rw [show z = (fun j => ∑ i, b.repr (z j) i • b i) by
      funext j
      exact (b.sum_repr (z j)).symm]
    rw [C.map_sum]
    simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
  rw [show (fun k => A k (v k)) = (fun k => ∑ p : κ → ι,
    (∏ j, b.repr (v k j) (p j)) * A k (fun j => b (p j))) by
      funext k; exact heq _ _, heq B w]
  apply tendsto_finsetSum
  intro p _
  apply Tendsto.mul _ (hA p)
  apply tendsto_finsetProd
  intro j _
  simp only [b.repr_apply_apply]
  exact tendsto_const_nhds.inner ((continuous_apply j).tendsto _ |>.comp hv)
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem v9Z
    {α : Type*} {l : Filter α} {n : ℕ}
    {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (x : Qa ℝ (Fin n))
    {u v : α → Qa ℝ (Fin n)} {a b : Qa ℝ (Fin n)}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (hab : Qv ℝ ![a, b])
    (qO : ∀ r : ℕ, r ≤ 2 → ∀ i j : Fin n,
      Tendsto (fun k => iteratedFDeriv ℝ r (fun y => (aa1 k).inner y
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) x) l
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y
          (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) x))) :
    Tendsto (fun k => (aiq k).oH x (u k) (v k)) l
      (𝓝 (D.oH x a b)) := by
  classical
  obtain ⟨hzero, hone, htwo⟩ := RiemannianMetric.em9
    x (EuclideanSpace.basisFun (Fin n) ℝ).toBasis qO
  choose A hA using fun k => (aiq k).bRY x
  obtain ⟨B, hB⟩ := D.bRY x
  have hcomp (p : Fin 4 → Fin n) :
      Tendsto (fun k => A k (fun j => EuclideanSpace.basisFun (Fin n) ℝ (p j))) l
        (𝓝 (B (fun j => EuclideanSpace.basisFun (Fin n) ℝ (p j)))) := by
    simp only [← hA, ← hB]
    exact fDi aiq D x _ _ _ _ hzero hone htwo
  have daN : Tendsto (fun k => ![u k, v k, u k, v k]) l (𝓝 ![a, b, a, b]) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i <;> simpa using (by first | exact hu | exact hv)
  have hnum := v9Y
    (EuclideanSpace.basisFun (Fin n) ℝ) A B hcomp daN
  simp only [← hA, ← hB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hnum
  have hinner {u' v' : α → Qa ℝ (Fin n)}
      {a' b' : Qa ℝ (Fin n)}
      (hu' : Tendsto u' l (𝓝 a')) (hv' : Tendsto v' l (𝓝 b')) :
      Tendsto (fun k => (aa1 k).inner x (u' k) (v' k)) l (𝓝 (g.inner x a' b')) := by
    have h1 := (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      (hzero.prodMk_nhds hu')
    exact (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      (h1.prodMk_nhds hv')
  exact hnum.div (((hinner hu hu).mul (hinner hv hv)).sub ((hinner hu hv).pow 2))
    (D.v9X x hab)
theorem v90
    {α : Type*} {l : Filter α} [l.NeBot] {n : ℕ}
    {M : α → Type*} [∀ k, Qb (M k)]
    [∀ k, Qc (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qf (𝓡 n) ∞ (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} (D : ∀ k, aO (g k))
    (φ : ∀ k, Qa ℝ (Fin n) → M k)
    {h : RiemannianMetric n (Qa ℝ (Fin n))} (Dh : aO h)
    (x : α → Qa ℝ (Fin n)) (y : Qa ℝ (Fin n))
    {u v : α → Qa ℝ (Fin n)} {a b : Qa ℝ (Fin n)}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (hab : Qv ℝ ![a, b])
    (hφ : ∀ᶠ k in l, ∀ᶠ z in 𝓝 (x k), Qs (𝓡 n) (𝓡 n) ∞ (φ k) z ∧
      Function.Injective (mfderiv (𝓡 n) (𝓡 n) (φ k) z))
    (qO : ∀ r : ℕ, r ≤ 2 → ∀ i j : Fin n,
      Tendsto (fun k => iteratedFDeriv ℝ r (fun z =>
        (g k).c7 (φ k) z (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j)) (x k)) l
        (𝓝 (iteratedFDeriv ℝ r (fun z => h.inner z (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j)) y))) :
    Tendsto (fun k => (D k).oH (φ k (x k))
      (mfderiv (𝓡 n) (𝓡 n) (φ k) (x k) (u k))
      (mfderiv (𝓡 n) (𝓡 n) (φ k) (x k) (v k))) l
      (𝓝 (Dh.oH y a b)) := by
  have hreal := hφ.mono fun k hk => pb7 (D k) (φ k) (x k) hk
  obtain ⟨gd, hgd⟩ := hreal.choice
  obtain ⟨hd, hhd, adi⟩ := pb7 Dh id y
    (Eventually.of_forall (fun z => by
      refine ⟨contMDiffAt_id, ?_⟩
      rw [mfderiv_id]
      exact Function.injective_id))
  have hid : h.c7 id = h.jd := by
    ext z v w
    simp +instances [RiemannianMetric.c7, mfderiv_id,
      RiemannianMetric.jd]
    rfl
  rw [hid] at hhd
  have hj (r : ℕ) (hr : r ≤ 2) (i j : Fin n) :
      Tendsto (fun k => iteratedFDeriv ℝ r (fun z => (gd k).1.jd z
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) 0) l
        (𝓝 (iteratedFDeriv ℝ r (fun z => hd.1.jd z
          (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) 0)) := by
    have heq : (fun z => hd.1.inner z (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)) =ᶠ[𝓝 0]
        (fun z => h.inner (z + y) (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j)) := hhd.mono (fun z hz => congrArg
            (fun B => B (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) hz)
    have heq' := (heq.iteratedFDeriv ℝ r).self_of_nhds
    change iteratedFDeriv ℝ r (fun z => hd.1.jd z
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) 0 =
      iteratedFDeriv ℝ r ((fun z => h.jd z
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) ∘
          (fun z => z + y)) 0 at heq'
    have hs := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun z => h.jd z
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) r y 0
    have heq'' := heq'.trans hs
    simp only [zero_add] at heq''
    rw [heq'']
    apply (qO r hr i j).congr'
    filter_upwards [hgd] with k hk
    have hk' : (fun z => (gd k).1.inner z (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)) =ᶠ[𝓝 0]
        (fun z => (g k).c7 (φ k) (z + x k)
          (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) :=
      hk.1.mono (fun z hz => congrArg
        (fun B => B (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) hz)
    have hkj := (hk'.iteratedFDeriv ℝ r).self_of_nhds
    change iteratedFDeriv ℝ r (fun z => (gd k).1.jd z
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) 0 =
      iteratedFDeriv ℝ r ((fun z => (g k).c7 (φ k) z
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) ∘
          (fun z => z + x k)) 0 at hkj
    have hks := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun z => (g k).c7 (φ k) z
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) r (x k) 0
    simpa only [zero_add] using (hkj.trans hks).symm
  have ht := v9Z
    (fun k => (gd k).2) hd.2 0 hu hv hab hj
  have htarget : hd.2.oH 0 a b = Dh.oH y a b := by
    simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] using adi a b
  rw [htarget] at ht
  exact ht.congr' (hgd.mono fun k hk => hk.2 (u k) (v k))
end PoincareMT.aO
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
  normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
set_option maxHeartbeats 3000000 in
theorem v9T
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    {α : Type*} {l : Filter α} [l.NeBot]
    {k : α → ℕ} {x u v : α → EuclideanSpace ℝ (Fin 3)}
    {p a b : EuclideanSpace ℝ (Fin 3)}
    (hk : Tendsto k l atTop) (hx : Tendsto x l (𝓝 p))
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (hab : LinearIndependent ℝ ![a, b])
    (q : G.limit.carrier.carrier) (hp : p ∈ (extChartAt (𝓡 3) q).target) :
    Tendsto (fun i =>
      let φ := fun y => ((e (k i)).toFun (0, (extChartAt (𝓡 3) q).symm y)).2
      ((S.term (G.subsequence (k i))).flow.flow.connection 0).oH
        (φ (x i)) (mfderiv (𝓡 3) (𝓡 3) φ (x i) (u i))
          (mfderiv (𝓡 3) (𝓡 3) φ (x i) (v i))) l
      (𝓝 ((G.limit.flow.flow.connection 0).oH
        ((extChartAt (𝓡 3) q).symm p)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm p a)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm p b))) := by
  let c := extChartAt (𝓡 3) q
  obtain ⟨g, D, V, hVo, hpV, _, heq⟩ := G.limit.carrier.bDa
    (G.limit.flow.flow.metric 0) q 0 p hp
  have hg := Filter.Eventually.mono (hVo.mem_nhds hpV) heq
  let φ := fun i y => ((e (k i)).toFun (0, c.symm y)).2
  have hφ : ∀ᶠ i in l, ∀ᶠ y in 𝓝 (x i),
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (φ i) y ∧
        Function.Injective (mfderiv (𝓡 3) (𝓡 3) (φ i) y) := by
    filter_upwards [(hk.prodMk hx).eventually
      (lDA (G := G) q hp)] with i hi
    let W := c.target ∩ c.symm ⁻¹' G.exhaustion (k i)
    have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
      (isOpen_extChartAt_target q) (G.ae9 (k i))
    filter_upwards [hW.mem_nhds hi] with y hy
    exact (e (k i)).jKy (G.ae9 (k i)) q hy.1 hy.2
  have qO (r : ℕ) (_hr : r ≤ 2) (i j : Fin 3) :
      Tendsto (fun m => iteratedFDeriv ℝ r (fun z =>
        ((S.term (G.subsequence (k m))).flow.flow.metric 0).c7 (φ m) z
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) (x m)) l
        (𝓝 (iteratedFDeriv ℝ r (fun z => g.inner z (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ j)) p)) := by
    rw [G.limit.carrier.bXw
      q _ 0 p g hg r i j]
    have hj := hconv.pb8 nT q hp r i j
    have hmap : Tendsto (fun m => (k m, x m)) l (atTop ×ˢ 𝓝 p) := hk.prodMk hx
    have hj' := hj.comp hmap
    convert! hj' using 1
  have hs := aO.v90
    (M := fun i : α => (S.term (G.subsequence (k i))).carrier.carrier)
    (g := fun i : α => (S.term (G.subsequence (k i))).flow.flow.metric 0)
    (l := l) (u := u) (v := v) (a := a) (b := b)
    (fun i => (S.term (G.subsequence (k i))).flow.flow.connection 0)
    φ D x p hu hv hab hφ qO
  have v91 : D.oH p a b =
      (G.limit.flow.flow.connection 0).oH (c.symm p)
        (mfderiv (𝓡 3) (𝓡 3) c.symm p a) (mfderiv (𝓡 3) (𝓡 3) c.symm p b) := by
    obtain ⟨W, hW, hWo, hpW⟩ := mem_nhds_iff.mp
      (inter_mem (extChartAt_target_mem_nhds' hp) hg)
    apply D.cyk (G.limit.flow.flow.connection 0) hWo
      (fun z hz => (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q
        (hW hz).1).contMDiffAt (extChartAt_target_mem_nhds' (hW hz).1)
          |>.contMDiffWithinAt) (x := p) (hx := hpW)
    intro z hz u v
    have hB : g.jd z =
        (G.limit.flow.flow.metric 0).c7 c.symm z := by
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      intro i
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      exact (hW hz).2 i
    exact congrArg (fun B => B u v) hB
  rw [v91] at hs
  exact hs
end aqw
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
local notation "E3" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [T2Space M]
  [Qc E3 M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {X : Set M}
set_option maxHeartbeats 12800000 in
def oPP
    (P0 : kD.{0})
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤)
    (S : ll7 T A U hfinite)
    {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a ≤ m) : Prop :=
    let _ := P0
    let _ := hm
    let _ := ham
    let V : TopologicalSpace.Opens E3 := ⟨Metric.ball 0 a, Metric.isOpen_ball⟩
    let K : Set E3 := Metric.closedBall 0 (a / 64)
    let k : K → V := fun z =>
      ⟨z, Metric.closedBall_subset_ball (by linarith only [ha]) z.property⟩
    letI : Nonempty V := ⟨⟨0, Metric.mem_ball_self ha⟩⟩
    letI := V.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := V.isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    ∀ Fc : bY 3 V (Icc (-(1 / 8 : ℝ)) 0),
      (∀ t ∈ Icc (-(1 / 8 : ℝ)) 0, ∀ z : V,
        (Fc.connection t).aaO z) →
      (Fc.connection 0).aF ⟨0, Metric.mem_ball_self ha⟩ = 1 →
      letI := aD6 g U hfinite
      ∀ (q : ℕ → U) (R : ℕ → ℝ), (∀ i, 0 < R i) →
        Tendsto R atTop atTop →
        Tendsto (fun i => Real.sqrt (R i) *
          dist (q i : UniformSpace.Completion U) S.endPoint) atTop (𝓝 m) →
        ∀ x : ℕ → K → U,
          (∀ z w : K, (Fc.metric 0).edist (k z) (k w) ≠ ⊤) →
          (∀ z w : K, Tendsto
            (fun i => Real.sqrt (R i) * dist (x i z) (x i w))
            atTop (𝓝 ((Fc.metric 0).edist (k z) (k w)).toReal)) →
          (∀ᶠ i in atTop, ∀ z : K,
            Real.sqrt (R i) * dist (x i z) (q i) ≤ 3 * a / 64) → False
set_option maxHeartbeats 12800000 in
theorem u7x
    (P0 : kD.{0})
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤)
    (S : ll7 T A U hfinite)
    {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a ≤ m) :
    oPP P0 T A U hfinite S ha hm ham := by
  dsimp only [oPP]
  let V : TopologicalSpace.Opens E3 := ⟨Metric.ball 0 a, Metric.isOpen_ball⟩
  let K : Set E3 := Metric.closedBall 0 (a / 64)
  let k : K → V := fun z =>
    ⟨z, Metric.closedBall_subset_ball (by linarith only [ha]) z.property⟩
  let : Nonempty V := ⟨⟨0, Metric.mem_ball_self ha⟩⟩
  let := V.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := V.isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  intro Fc yZ hscalar
  let := aD6 g U hfinite
  intro q R aja dRf hcenter x jBv hsource tO
  let := S.cRt
  have hab : m / 2 ≤ 2 * m := by linarith only [hm]
  let := caZ (half_pos hm) hab S.jBw
  obtain ⟨j, u9H, gxO⟩ :=
    u9I T A U S.wall hfinite
      (fun u v => (Fc.metric 0).edist (k u) (k v)) S.endPoint S.alpha
      S.jA0 S.jA1
        S.jA2 S.llm S.cRt S.oPQ
        S.oPR S.oPS
        x q R aja dRf a m hm ham hcenter tO jBv hsource
        S.jBw
  let K' : Set V := {z | (z : E3) ∈ K}
  let j' : K' → b1g
      (UniformSpace.Completion (au1 S.endPoint S.alpha)) (m / 2) (2 * m) :=
    fun z => j ⟨z.val.val, z.property⟩
  have u9J : ∀ z w : K',
      edist (j' z) (j' w) = (Fc.metric 0).edist (z : V) (w : V) := by
    intro z w
    exact u9H ⟨z.val.val, z.property⟩ ⟨w.val.val, w.property⟩
  have u9K : ∀ z : K', ((j' z).2 : ℝ) ∈ Ioo (m / 2) (2 * m) := by
    intro z
    have hz := gxO ⟨z.val.val, z.property⟩
    exact ⟨(by linarith only [hm] : m / 2 < 3 * m / 4).trans_le hz.1,
      hz.2.trans_lt (by linarith only [hm] : 5 * m / 4 < 2 * m)⟩
  let V' : TopologicalSpace.Opens V :=
    ⟨(Subtype.val : V → E3) ⁻¹' Metric.ball 0 (a / 128),
      Metric.isOpen_ball.preimage continuous_subtype_val⟩
  have hVK : (V' : Set V) ⊆ K' := by
    intro z hz
    change (z : E3) ∈ Metric.closedBall 0 (a / 64)
    have hz' : dist (z : E3) 0 < a / 128 := hz
    exact Metric.mem_closedBall.mpr (by linarith only [hz', ha])
  let p : V' :=
    ⟨⟨0, Metric.mem_ball_self ha⟩, Metric.mem_ball_self (by positivity)⟩
  have ll8 : 0 < (Fc.connection 0).aF (p : V) := by
    change 0 < (Fc.connection 0).aF ⟨0, Metric.mem_ball_self ha⟩
    rw [hscalar]
    norm_num
  exact u9L P0
    (by norm_num : -(1 / 8 : ℝ) < 0) Fc yZ
      (half_pos hm) hab S.jBw K' V' hVK j'
        u9J u9K p ll8
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency true
open Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
noncomputable def RiemannianMetric.id6
    {n : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (x : Qa ℝ (Fin n)) {ι : Type*}
    (b : Module.Basis ι ℝ (Qa ℝ (Fin n))) :
    (r : Fin 3) → ι → ι →
      ContinuousMultilinearMap ℝ (fun _ : Fin r.val => Qa ℝ (Fin n)) ℝ :=
  fun r i j => iteratedFDeriv ℝ r.val (fun y => g.inner y (b i) (b j)) x
theorem aO.vaQ
    {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (D : aO g) (x : Qa ℝ (Fin n))
    {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (Qa ℝ (Fin n))) {α : ℝ} (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (h : RiemannianMetric n (Qa ℝ (Fin n))) (D' : aO h),
      (∀ r : ℕ, r ≤ 2 → ∀ i j : ι,
        ‖iteratedFDeriv ℝ r (fun y => h.inner y (b i) (b j)) x -
          iteratedFDeriv ℝ r (fun y => g.inner y (b i) (b j)) x‖ < δ) →
      |D'.aF x - D.aF x| < α ∧
        ∀ i j : ι, |D'.e4 x (b i) (b j) - D.e4 x (b i) (b j)| < α := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let Data := (h : RiemannianMetric n (Qa ℝ (Fin n))) × aO h
  let J := fun p : Data => p.1.id6 x b
  let L := Filter.comap J (𝓝 (g.id6 x b))
  have hJ : Tendsto J L (𝓝 (g.id6 x b)) := tendsto_comap
  have qO (r : ℕ) (hr : r ≤ 2) (i j : ι) :
      Tendsto (fun p : Data => iteratedFDeriv ℝ r
        (fun y => p.1.inner y (b i) (b j)) x) L
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b i) (b j)) x)) := by
    let k : Fin 3 := ⟨r, by omega⟩
    exact ((continuous_apply j).tendsto _).comp
      (((continuous_apply i).tendsto _).comp
        (((continuous_apply k).tendsto _).comp hJ))
  let F := fun p : Data =>
    (p.2.aF x, fun i j : ι => p.2.e4 x (b i) (b j))
  let y₀ := (D.aF x, fun i j : ι => D.e4 x (b i) (b j))
  have hF : Tendsto F L (𝓝 y₀) :=
    (aO.d3a
      (fun p : Data => p.2) D x b qO).prodMk_nhds
      (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
        aO.fDk
          (fun p : Data => p.2) D x (b i) (b j) b qO)
  obtain ⟨δ, hδ, hbound⟩ := (Metric.nhds_basis_ball.comap J).mem_iff.mp
    (hF (Metric.ball_mem_nhds y₀ hα))
  refine ⟨δ, hδ, ?_⟩
  intro h D' hj
  have lZ : J ⟨h, D'⟩ ∈ Metric.ball (g.id6 x b) δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro r
    rw [dist_pi_lt_iff hδ]
    intro i
    rw [dist_pi_lt_iff hδ]
    intro j
    simpa only [dist_eq_norm, J, RiemannianMetric.id6] using
      hj r.val (by omega) i j
  have h := hbound lZ
  simpa only [Set.mem_preimage, Metric.mem_ball, F, y₀, Prod.dist_eq,
    max_lt_iff, dist_pi_lt_iff hα, Real.dist_eq] using h
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem vpe :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A D₀ D : ℝ} (E : amR.{u} epsilon C A D₀ D)
        (S : a70 E),
        0 < E.flow.scalar ⟨E.time, E.basepoint⟩ → epsilon ≤ l8 →
        ∀ K : nJ (E.flow.metric E.time), K.epsilon = epsilon →
          K.aan ≤ C → ∀ x ∈ S.eQa, x ∈ K.carrier →
            K.carrier ⊆ S.aGk.cover.X ∧
              S.path 0 ∉ K.carrier ∧ S.path 1 ∉ K.carrier ∧
              Disjoint K.vQ (S.path '' Icc (0 : ℝ) 1) := by
  obtain ⟨aLY, aja, a2H, wD⟩ :=
    etF.{u}
  let l8 := min aLY bqP
  refine ⟨l8, lt_min aja fgv,
    (min_le_left _ _).trans a2H, ?_⟩
  intro epsilon C A D₀ D E S hQ cQ K hepsilon hKC x hx hxK
  obtain ⟨xO, _, hbounds⟩ :=
    wD E S hQ (cQ.trans (min_le_left _ _))
  obtain ⟨nW, tW⟩ := hbounds x hx
  let B := max C 2
  let Q := E.flow.scalar ⟨E.time, E.basepoint⟩
  have hB : 2 ≤ B := le_max_right C 2
  have am1 : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hKB : K.aan ≤ B := hKC.trans (le_max_left C 2)
  have b9g : 2 * B ≤ B ^ 2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hB am1.le
  have eP6 := mul_le_mul_of_nonneg_right b9g hQ.le
  have bRW : 16 * B * Q ≤ (E.flow.connection E.time).aF x := by
    change 16 * B * Q ≤ E.flow.scalar ⟨E.time, x⟩
    nlinarith only [nW, eP6]
  have hcap : K.carrier ⊆ S.aGk.cover.X := by
    have hsub := K.lqR
      (E.flow.connection E.time) hKB hQ hxK bRW
    change K.carrier ⊆ connectedComponentIn
      {p | 4 * Q < E.flow.scalar ⟨E.time, p⟩} x at hsub
    have heq := connectedComponentIn_eq
      (S.aGk.cgA ▸ xO hx)
    rw [← heq, ← S.aGk.cgA] at hsub
    exact hsub
  have hstart : S.path 0 ∉ K.carrier := by
    intro hmem
    have hratio := K.c05 (E.flow.connection E.time) hKB hmem hxK
    change E.flow.scalar ⟨E.time, x⟩ < B * E.flow.scalar ⟨E.time, S.path 0⟩
      at hratio
    have jg := mul_le_mul_of_nonneg_left S.aGk.ctV am1.le
    nlinarith only [hratio, jg, nW]
  have j6 : S.path 1 ∉ K.carrier := by
    intro hmem
    have hratio := K.c05 (E.flow.connection E.time) hKB hxK hmem
    change E.flow.scalar ⟨E.time, S.path 1⟩ < B * E.flow.scalar ⟨E.time, x⟩
      at hratio
    have j8 : E.flow.scalar ⟨E.time, S.path S.upper⟩ * (2 * B) =
        E.flow.scalar ⟨E.time, S.path 1⟩ := by
      rw [S.jDI]
      exact div_mul_cancel₀ _ (mul_pos (by norm_num) am1).ne'
    have jg := mul_le_mul_of_nonneg_left tW am1.le
    nlinarith only [hratio, j8, jg]
  refine ⟨hcap, hstart, j6, ?_⟩
  apply disjoint_left.mpr
  rintro y aMC ⟨t, ht, rfl⟩
  have tO : K.epsilon ≤ bqP := by
    rw [hepsilon]
    exact cQ.trans (min_le_right _ _)
  rcases K.lqS tO
      (hcap.trans S.aGk.gy1) ht S.byp
      S.aGk.cmc S.aGk.etP
      S.aGk.minimizing aMC with hzero | hone
  · exact hstart hzero
  · exact j6 hone
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem vny (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A D₀ D : ℝ} (E : amR.{u} epsilon C A D₀ D)
        (S : a70 E),
        0 < E.flow.scalar ⟨E.time, E.basepoint⟩ → epsilon ≤ l8 →
        ∀ N ∈ S.cover.vP,
          S.path 0 ∉ closure N.carrier ∧ S.path 1 ∉ closure N.carrier ∧
          ∀ t ∈ Icc (0 : ℝ) 1, S.path t ∈ closure N.carrier →
            ∃ J : zS E.flow E.time epsilon,
              J.center = S.path t ∧
              let W := bPt J S.aiJ
              W.carrier ⊆ S.aGk.cover.X ∧
                S.path 0 ∉ W.carrier ∧ S.path 1 ∉ W.carrier ∧
                ∀ p ∈ W.carrier,
                  9 * (max C 2) ^ 2 * E.flow.scalar ⟨E.time, E.basepoint⟩ ≤
                    E.flow.scalar ⟨E.time, p⟩ ∧
                  E.flow.scalar ⟨E.time, p⟩ ≤
                    (25 / 16 : ℝ) * E.flow.scalar ⟨E.time, S.path S.upper⟩ := by
  obtain ⟨avU, aAO, _, hscalar⟩ :=
    iG.fhs.{u} (delta := 1 / 4) (by norm_num)
  obtain ⟨bg9, hCpos, _, hcompact⟩ :=
    jC7 P
  let l8 := min avU (min bg9 (min bqP (1 / 1000)))
  refine ⟨l8,
    lt_min aAO (lt_min hCpos (lt_min fgv (by norm_num))),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
  intro epsilon C A D₀ D E S hQ cQ N hN
  let R : (E.flow.slice E.time).carrier → ℝ := fun p => E.flow.scalar ⟨E.time, p⟩
  let Q := R E.basepoint
  let B := max C 2
  have hB : 2 ≤ B := le_max_right C 2
  have am1 : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hBQ : 0 < B * Q := mul_pos am1 hQ
  have b9g : 2 * B ≤ B ^ 2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hB am1.le
  have eP6 := mul_le_mul_of_nonneg_right b9g hQ.le
  have lqO := mul_le_mul_of_nonneg_right hB hQ.le
  have bu8 : epsilon ≤ avU := cQ.trans (min_le_left _ _)
  have fhC : epsilon ≤ bg9 :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have tO : epsilon ≤ bqP :=
    cQ.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have afe : Continuous R := E.flow.gxz P E.time
  have hclosure (W : d9 (E.flow.metric E.time))
      (hW : W.epsilon ≤ avU) :
      ∀ p ∈ closure W.carrier,
        (3 / 4 : ℝ) * R W.center ≤ R p ∧ R p ≤ (5 / 4 : ℝ) * R W.center := by
    have hnorm := iG.c0X W (E.flow.connection E.time)
    change W.scale ^ 2 * R W.center = 1 at hnorm
    have jg : 0 < W.scale ^ 2 := pow_pos W.iO 2
    have hpoint : W.carrier ⊆ {p | (3 / 4 : ℝ) * R W.center ≤ R p ∧
        R p ≤ (5 / 4 : ℝ) * R W.center} := by
      intro p hp
      have zL := abs_lt.mp (hscalar (E.flow.slice E.time).carrier
        (E.flow.metric E.time) (E.flow.connection E.time) W hW p hp)
      change -(1 / 4 : ℝ) < W.scale ^ 2 * R p - 1 ∧
        W.scale ^ 2 * R p - 1 < 1 / 4 at zL
      constructor
      · apply (mul_le_mul_iff_right₀ jg).mp
        nlinarith only [zL.1, hnorm]
      · apply (mul_le_mul_iff_right₀ jg).mp
        nlinarith only [zL.2, hnorm]
    exact closure_minimal hpoint
      ((isClosed_le continuous_const afe).inter
        (isClosed_le afe continuous_const))
  have byk : N.epsilon = epsilon :=
    (S.cover.aR8 N hN).trans S.byi
  have aY0 : N.epsilon ≤ avU := by
    rw [byk]
    exact bu8
  have hcenter := S.gyT N hN
  rw [S.cgA] at hcenter
  obtain ⟨c, hc, hcenter⟩ := hcenter
  have gyZ := S.gyC c hc
  rw [hcenter] at gyZ
  have dnX (p : (E.flow.slice E.time).carrier) (hp : p ∈ closure N.carrier) :
      12 * B ^ 2 * Q ≤ R p ∧ R p ≤ (5 / 4 : ℝ) * R (S.path S.upper) := by
    have h := hclosure N aY0 p hp
    constructor <;> nlinarith only [h.1, h.2, gyZ.1, gyZ.2]
  have voh : 0 < R N.center := by
    change 0 < (E.flow.connection E.time).aF N.center
    rw [← N.connection.d8o (E.flow.connection E.time)]
    exact N.aiy
  have igk : 0 < R (S.path S.upper) := voh.trans_le gyZ.2
  have j8 : R (S.path S.upper) * (2 * B) = R (S.path 1) := by
    change E.flow.scalar ⟨E.time, S.path S.upper⟩ * (2 * B) = _
    rw [S.jDI]
    exact div_mul_cancel₀ _ (mul_pos (by norm_num) am1).ne'
  have jDJ := mul_le_mul_of_nonneg_right hB igk.le
  have voi : S.path 0 ∉ closure N.carrier := by
    intro hp
    have hlo := (dnX _ hp).1
    nlinarith only [hlo, S.aGk.ctV, eP6, hBQ]
  have voj : S.path 1 ∉ closure N.carrier := by
    intro hp
    have hhi := (dnX _ hp).2
    nlinarith only [hhi, j8, jDJ, igk]
  have lqP : closure N.carrier ⊆ S.aGk.cover.X := by
    have hcN := subset_closure (N.abQ N.aay)
    have ceK : closure N.carrier ⊆ {p | 4 * Q < R p} := by
      intro p hp
      have nW := (dnX p hp).1
      change 4 * Q < R p
      nlinarith only [nW, eP6, lqO, hQ]
    have hsub := N.c06.closure.subset_connectedComponentIn hcN ceK
    have heq := connectedComponentIn_eq (S.aGk.cgA ▸
      S.lqQ (S.gyT N hN))
    rw [← heq, ← S.aGk.cgA] at hsub
    exact hsub
  have hC : 0 < C := by
    rw [← S.aGk.lpE]
    exact S.aGk.cover.axN
  have cAg : R (S.path 0) ≤ 8 * (B * Q) := by
    simpa only [mul_assoc] using S.aGk.ctV
  have bvD : 32 * (max C 2) ^ 2 * (B * Q) < R (S.path 1) := by
    calc
      _ = 32 * B ^ 3 * Q := by ring
      _ < _ := S.aGk.fOS
  obtain ⟨xO, aeV⟩ := hcompact E.flow E.time epsilon C (B * Q)
    fhC hC hBQ S.path 0 1 zero_le_one S.byp.continuousOn cAg bvD
  refine ⟨voi, voj, ?_⟩
  intro t ht htN
  have oVi := lqP htN
  have gy0 := dnX _ htN
  have hcan : Nonempty
      (aRg (F := E.flow) E.time (S.path t) epsilon C) := by
    apply E.canonical
    change 4 * Q ≤ R (S.path t)
    nlinarith only [gy0.1, eP6, lqO, hQ]
  obtain ⟨hcan⟩ := hcan
  cases hcan with
  | b9 J hJ =>
    refine ⟨J, hJ, ?_⟩
    let W := bPt J S.aiJ
    have bkS : W.center = S.path t := hJ
    have dB2 (p : (E.flow.slice E.time).carrier) (hp : p ∈ W.carrier) :
        9 * B ^ 2 * Q ≤ R p ∧ R p ≤ (25 / 16 : ℝ) * R (S.path S.upper) := by
      have h := hclosure W bu8 p (subset_closure hp)
      rw [bkS] at h
      constructor <;> nlinarith only [h.1, h.2, gy0.1, gy0.2]
    have vok : W.carrier ⊆ S.aGk.cover.X := by
      have hcW := W.abQ W.aay
      have ceK : W.carrier ⊆ {p | 4 * Q < R p} := by
        intro p hp
        have nW := (dB2 p hp).1
        change 4 * Q < R p
        nlinarith only [nW, eP6, lqO, hQ]
      have hsub := W.c06.subset_connectedComponentIn hcW ceK
      rw [bkS] at hsub
      have heq := connectedComponentIn_eq (S.aGk.cgA ▸ oVi)
      rw [← heq, ← S.aGk.cgA] at hsub
      exact hsub
    refine ⟨vok, ?_, ?_, dB2⟩
    · intro hp
      have hlo := (dB2 _ hp).1
      nlinarith only [hlo, S.aGk.ctV, eP6, hBQ]
    · intro hp
      have hhi := (dB2 _ hp).2
      nlinarith only [hhi, j8, jDJ, igk]
  | cap K hepsilon hKC _hconnection lP =>
    exfalso
    have htK := K.d8q lP
    have hKB : K.aan ≤ B := hKC.trans (le_max_left C 2)
    have nW : 16 * B * Q ≤ (E.flow.connection E.time).aF (S.path t) := by
      change 16 * B * Q ≤ R (S.path t)
      nlinarith only [gy0.1, eP6, hBQ]
    have hcap := K.lqR
      (E.flow.connection E.time) hKB hQ htK nW
    change K.carrier ⊆ connectedComponentIn {p | 4 * Q < R p} (S.path t) at hcap
    have heq := connectedComponentIn_eq (S.aGk.cgA ▸ oVi)
    rw [← heq, ← S.aGk.cgA] at hcap
    have hstart : S.path 0 ∉ K.carrier := by
      intro hp
      have hr := K.c05 (E.flow.connection E.time) hKB hp htK
      change R (S.path t) < B * R (S.path 0) at hr
      have jg := mul_le_mul_of_nonneg_left S.aGk.ctV am1.le
      nlinarith only [hr, jg, gy0.1, eP6, hBQ]
    have j6 : S.path 1 ∉ K.carrier := by
      intro hp
      have hr := K.c05 (E.flow.connection E.time) hKB htK hp
      change R (S.path 1) < B * R (S.path t) at hr
      have jg := mul_le_mul_of_nonneg_left gy0.2 am1.le
      have hprod := mul_pos am1 igk
      nlinarith only [hr, jg, j8, hprod]
    have hclosed : S.path t ∈ K.vQ := by
      rw [K.ar6] at lP
      exact interior_subset lP
    rcases K.lqS
        (by simpa only [hepsilon] using tO)
        (hcap.trans S.aGk.gy1) ht S.byp
        S.aGk.cmc S.aGk.etP
        S.aGk.minimizing hclosed with hzero | hone
    · exact hstart hzero
    · exact j6 hone
  | component K hK =>
    exact (disjoint_left.mp (xO K) (mem_image_of_mem S.path ht) hK).elim
  | round K hK =>
    exact (disjoint_left.mp (aeV K) (mem_image_of_mem S.path ht) hK).elim
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.a70
variable {epsilon C A D₀ D : ℝ}
  {E : amR.{u} epsilon C A D₀ D}
theorem vm4 (S : a70 E) :
    ∃ h : ℝ, 0 < h ∧ ∀ N ∈ S.cover.vP, h ≤ N.scale := by
  let R := E.flow.scalar ⟨E.time, S.path S.upper⟩
  have hu : S.path S.upper ∈ S.cover.X := by
    rw [S.cgA]
    exact mem_image_of_mem _ (right_mem_Icc.mpr S.lower_lt_upper.le)
  obtain ⟨Nu, hNu, hcenter⟩ := S.cover.bCK _ hu
  have hR : 0 < R := by
    have h := Nu.aiy
    rw [Nu.connection.d8o (E.flow.connection E.time), hcenter] at h
    exact h
  refine ⟨min 1 R⁻¹, lt_min zero_lt_one (inv_pos.mpr hR), ?_⟩
  intro N hN
  have hc := S.gyT N hN
  rw [S.cgA] at hc
  obtain ⟨s, hs, hcenter⟩ := hc
  have j4 : E.flow.scalar ⟨E.time, N.center⟩ ≤ R := by
    rw [← hcenter]
    exact (S.gyC s hs).2
  have aC5 := iG.c0X N (E.flow.connection E.time)
  change N.scale ^ 2 * E.flow.scalar ⟨E.time, N.center⟩ = 1 at aC5
  have hsq : 1 ≤ N.scale ^ 2 * R := by
    rw [← aC5]
    exact mul_le_mul_of_nonneg_left j4 (sq_nonneg N.scale)
  by_cases abo : 1 ≤ N.scale
  · exact (min_le_left _ _).trans abo
  · have cQ : N.scale < 1 := lt_of_not_ge abo
    have aoK : N.scale ^ 2 ≤ N.scale := by nlinarith [N.iO]
    have hmul := mul_le_mul_of_nonneg_right aoK hR.le
    apply (min_le_right _ _).trans
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hR).mpr
    nlinarith only [hsq, hmul]
theorem vm5 (S : a70 E) :
    ∃ d : ℝ, 0 < d ∧ ∀ s ∈ Icc S.lower S.upper,
      ∀ N ∈ S.cover.vP, N.center = S.path s →
        ∀ t ∈ Icc S.lower S.upper, |t - s| < d → S.path t ∈ N.carrier := by
  let g := E.flow.metric E.time
  let M := (E.flow.slice E.time).carrier
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qh (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  obtain ⟨h, hh, jg⟩ := S.vm4
  have hepsilon : 0 < epsilon := S.byi ▸ S.cover.epsilon_pos
  let r := h * epsilon⁻¹ / 8
  have hr : 0 < r := by dsimp [r]; positivity
  have abf : Qi S.path (Icc S.lower S.upper) :=
    S.byp.continuousOn.mono
      (Icc_subset_Icc S.cRH.le S.cRI.le)
  have huniform := isCompact_Icc.uniformContinuousOn_of_continuous abf
  obtain ⟨delta, hdelta, hmod⟩ := EMetric.uniformContinuousOn_iff.mp huniform
    (ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr)
  obtain ⟨d, _, hd, vm6⟩ := ENNReal.lt_iff_exists_real_btwn.mp hdelta
  have akF : 0 < d := ENNReal.ofReal_pos.mp hd
  refine ⟨d, akF, ?_⟩
  intro s hs N hN hcenter t ht iJ
  have hst : edist s t < delta := by
    rw [edist_dist, Real.dist_eq, abs_sub_comm]
    exact ((ENNReal.ofReal_lt_ofReal_iff akF).mpr iJ).trans vm6
  have hball := hmod hs ht hst
  change g.edist (S.path s) (S.path t) < ENNReal.ofReal r at hball
  have oQ : N.epsilon = epsilon := (S.cover.aR8 N hN).trans S.byi
  have hrad : r ≤ N.scale * N.epsilon⁻¹ / 8 := by
    rw [oQ]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (jg N hN) (inv_nonneg.mpr hepsilon.le))
      (by norm_num)
  have cQ : S.path t ∈ g.ball N.center (N.scale * N.epsilon⁻¹ / 8) := by
    change g.edist N.center (S.path t) < _
    rw [hcenter]
    exact hball.trans_le (ENNReal.ofReal_le_ofReal hrad)
  exact (N.fOC N.aay cQ).1
theorem vm7 (S : a70 E) :
    ∃ N : ℝ → d9 (E.flow.metric E.time),
      (∀ s ∈ Icc S.lower S.upper,
        N s ∈ S.cover.vP ∧ (N s).center = S.path s) ∧
      ∃ l : List ℝ,
        (∀ s ∈ S.lower :: l, s ∈ Icc S.lower S.upper) ∧
        (S.lower :: l).IsChain (fun s t =>
          s < t ∧ S.path t ∈ frontier (N s).carrier ∧
            MapsTo S.path (Ico s t) (N s).carrier) ∧
        MapsTo S.path (Icc ((S.lower :: l).getLast (List.cons_ne_nil _ _)) S.upper)
          (N ((S.lower :: l).getLast (List.cons_ne_nil _ _))).carrier ∧
        MapsTo S.path (Icc S.lower S.upper)
          {x | ∃ s ∈ S.lower :: l, x ∈ (N s).carrier} := by
  classical
  have ao3 (s : ℝ) (hs : s ∈ Icc S.lower S.upper) :
      ∃ N ∈ S.cover.vP, N.center = S.path s := by
    apply S.cover.bCK
    rw [S.cgA]
    exact mem_image_of_mem _ hs
  let N₀ := Classical.choose (ao3 S.lower (left_mem_Icc.mpr S.lower_lt_upper.le))
  let N : ℝ → d9 (E.flow.metric E.time) := fun s =>
    if hs : s ∈ Icc S.lower S.upper then Classical.choose (ao3 s hs) else N₀
  have hN (s : ℝ) (hs : s ∈ Icc S.lower S.upper) :
      N s ∈ S.cover.vP ∧ (N s).center = S.path s := by
    dsimp only [N]
    rw [dif_pos hs]
    exact Classical.choose_spec (ao3 s hs)
  obtain ⟨d, hd, iJ⟩ := S.vm5
  obtain ⟨l, c8P, jDx, hlast⟩ := vm8 S.path
    (fun s => (N s).carrier) S.lower_lt_upper.le hd
    (S.byp.continuousOn.mono
      (Icc_subset_Icc S.cRH.le S.cRI.le))
    (fun s _ => (N s).rO)
    (fun s hs t ht hst => iJ s hs (N s) (hN s hs).1 (hN s hs).2 t ht hst)
  refine ⟨N, hN, l, c8P, ?_, hlast, ?_⟩
  · exact jDx.imp (fun _ _ h => ⟨by linarith [h.1], h.2⟩)
  · exact vm9 (jDx.imp (fun _ _ h => h.2.2)) hlast
end PoincareMT.nF.a70
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
noncomputable def aBk (H : adv E) (k : ℕ) :
    RiemannianMetric 3 ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier :=
  M13.ado ((E (k + H.shift)).flow.metric (E (k + H.shift)).time)
    ((E (k + H.shift)).flow.scalar
      ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩) (H.aez k)
noncomputable def bCQ (H : adv E) (k : ℕ) :
    aO (H.aBk k) :=
  M13.aol ((E (k + H.shift)).flow.connection (E (k + H.shift)).time)
    ((E (k + H.shift)).flow.scalar
      ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩) (H.aez k)
theorem b57 (H : adv E) (k : ℕ)
    (x : ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier) :
    (H.bCQ k).aF x =
      (E (k + H.shift)).flow.scalar ⟨(E (k + H.shift)).time, x⟩ /
        (E (k + H.shift)).flow.scalar
          ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩ := by
  exact M13.bgV _ _
    (Diffeomorph.refl (𝓡 3) _ ∞) _ (H.aez k)
    (M13.aNS _ _ (H.aez k)) _ _ x
theorem lpF (H : adv E) :
    Tendsto (fun k => (H.bCQ k).aF
      ((H.segment k).path (H.segment k).upper)) atTop atTop := by
  have hB : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  have ht := (tendsto_const_mul_atTop_of_pos
    (by positivity : 0 < 16 * (max C 2) ^ 2)).2 H.vnu
  convert ht using 1
  funext k
  rw [H.b57, (H.segment k).ctV]
  field_simp
theorem oTO (H : adv E) (k : ℕ) :
    (H.aBk k).pathELength (H.segment k).path
      (H.segment k).lower (H.segment k).upper <
        ENNReal.ofReal (A + 2 * bhq epsilon C) := by
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  have hQ : 0 < Q := H.aez k
  have abf := (H.segment k).byp.mono
    (Icc_subset_Icc (H.segment k).cRH.le (H.segment k).cRI.le)
  have uj := M13.dkN
    ((E (k + H.shift)).flow.metric (E (k + H.shift)).time)
    (H.aBk k) (Diffeomorph.refl (𝓡 3) _ ∞) Q hQ
    (M13.aNS _ Q hQ) (H.segment k).path
    (H.segment k).lower (H.segment k).upper abf
  change (H.aBk k).pathELength (H.segment k).path _ _ = _ at uj
  rw [uj]
  have hmul := (ENNReal.mul_right_strictMono
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ)).ne' ENNReal.ofReal_ne_top)
    (H.segment k).length_lt
  have jg : Real.sqrt Q *
      ((A + 2 * bhq epsilon C) * Q ^ (-1 / 2 : ℝ)) =
      A + 2 * bhq epsilon C := by
    rw [Real.rpow_div_two_eq_sqrt _ hQ.le, Real.rpow_neg_one]
    field_simp
  change ENNReal.ofReal (Real.sqrt Q) * _ < ENNReal.ofReal (Real.sqrt Q) *
    ENNReal.ofReal ((A + 2 * bhq epsilon C) *
      Q ^ (-1 / 2 : ℝ)) at hmul
  simpa only [← ENNReal.ofReal_mul (Real.sqrt_nonneg Q), jg] using hmul
end PoincareMT.nF.adv
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem oVo :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A D₀ D : ℝ} (E : amR.{u} epsilon C A D₀ D)
        (S : a70 E),
        0 < E.flow.scalar ⟨E.time, E.basepoint⟩ → epsilon ≤ l8 →
        ∀ N ∈ S.cover.vP, ∀ s ∈ Icc S.lower S.upper, S.path s = N.center →
          ∃ t₁ ∈ Ioo (0 : ℝ) s, ∃ t₂ ∈ Ioo s (1 : ℝ),
            (E.flow.metric E.time).pathELength S.path t₁ s =
              ENNReal.ofReal ((0.3 : ℝ) * N.scale * N.epsilon⁻¹) ∧
            (E.flow.metric E.time).pathELength S.path s t₂ =
              ENNReal.ofReal ((0.3 : ℝ) * N.scale * N.epsilon⁻¹) := by
  obtain ⟨cIl, hEpos, _, bfI⟩ :=
    jDj.{u}
  refine ⟨min cIl (1 / 1000), lt_min hEpos (by norm_num), min_le_right _ _, ?_⟩
  intro epsilon C A D₀ D E S hQ cQ N hN s hs hcenter
  let g := E.flow.metric E.time
  let : Bundle.RiemannianBundle
      (Qh (𝓡 3) : (E.flow.slice E.time).carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hs0 : 0 < s := S.cRH.trans_le hs.1
  have hs1 : s < 1 := hs.2.trans_lt S.cRI
  have oQ : N.epsilon ≤ 1 / 1000 := by
    rw [S.cover.aR8 N hN, S.byi]
    exact cQ.trans (min_le_right _ _)
  have hout := bfI E S hQ (cQ.trans (min_le_left _ _))
  have hleft := N.dbv oQ
    (fun hx => hout.1 ⟨N, hN, hx⟩)
  have hright := N.dbv oQ
    (fun hx => hout.2 ⟨N, hN, hx⟩)
  have igp := S.byp.mono (Icc_subset_Icc le_rfl hs1.le)
  have igq := S.byp.mono (Icc_subset_Icc hs0.le le_rfl)
  have lqZ : g.edist N.center (S.path 0) ≤ g.pathELength S.path 0 s := by
    rw [← hcenter]
    change Manifold.riemannianEDist (𝓡 3) (S.path s) (S.path 0) ≤ _
    rw [Manifold.riemannianEDist_comm]
    exact Manifold.riemannianEDist_le_pathELength igp rfl rfl hs0.le
  have lq0 : g.edist N.center (S.path 1) ≤ g.pathELength S.path s 1 := by
    rw [← hcenter]
    exact Manifold.riemannianEDist_le_pathELength igq rfl rfl hs1.le
  have hL : 0 < (0.3 : ℝ) * N.scale * N.epsilon⁻¹ := by
    exact mul_pos (mul_pos (by norm_num) N.iO) (inv_pos.mpr N.epsilon_pos)
  have aMU : ENNReal.ofReal ((0.3 : ℝ) * N.scale * N.epsilon⁻¹) <
      ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) := by
    apply ENNReal.ofReal_lt_ofReal_iff
      (mul_pos (mul_pos (by norm_num) N.iO) (inv_pos.mpr N.epsilon_pos)) |>.mpr
    nlinarith only [mul_pos N.iO (inv_pos.mpr N.epsilon_pos)]
  obtain ⟨t₁, ht₁, hlen₁⟩ := oRU g hs0 igp hL
    (aMU.trans_le (hleft.trans lqZ))
  obtain ⟨t₂, ht₂, hlen₂⟩ := oRV g hs1 igq hL
    (aMU.trans_le (hright.trans lq0))
  exact ⟨t₁, ht₁, t₂, ht₂, hlen₁, hlen₂⟩
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vGP
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hbase : G.e9.rW x = T) (Z : G.Horizontal x) :
    Qo (𝓘(ℝ, ℝ)) (gI n) ∞ (aNV G T x Z)
      {s | (Z, s) ∈ aXj G T x} := by
  have hreal {r : ℝ} (hr : 0 < r) {y : G.Point}
      (P : aIj G T (r ^ 2) x y Z) :
      Qo (𝓘(ℝ, ℝ)) (gI n) ∞ (aNV G T x Z) (Icc 0 r) := by
    have hC : nU 0 (r ^ 2) = Icc 0 r := by
      rw [nU, Real.sqrt_zero, Real.sqrt_sq hr.le]
    have h := (P.adZ.smooth.mono P.adZ.adn).congr
      (doD jo j5 P)
    rwa [hC] at h
  intro s hs
  rcases eq_or_lt_of_le (euk hs) with hs₀ | hs₀
  · subst s
    by_cases hpos : ∃ r : ℝ, 0 < r ∧ (Z, r) ∈ aXj G T x
    · obtain ⟨r, hr, akt⟩ := hpos
      obtain ⟨y, ⟨P⟩⟩ := (doE hr).mp akt
      have iJ : Icc 0 r ∈ 𝓝[{t | (Z, t) ∈ aXj G T x}] 0 := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t ht htr
        exact ⟨euk ht, htr.le⟩
      exact ((hreal hr P) 0 ⟨le_rfl, hr.le⟩).mono_of_mem_nhdsWithin iJ
    · have heq : EqOn (aNV G T x Z) (fun _ => x)
          {t | (Z, t) ∈ aXj G T x} := by
        intro t ht
        have ht₀ : t = 0 := le_antisymm
          (le_of_not_gt (fun h => hpos ⟨t, h, ht⟩)) (euk ht)
        rw [ht₀, fiz]
      exact (contMDiffOn_const (c := x)).congr heq 0 hs
  · obtain ⟨y, ⟨P⟩⟩ := (doE hs₀).mp hs
    obtain ⟨r, hsr, iJ, _, Q, _⟩ :=
      lwM jo j5 P
    rw [Real.sqrt_sq hs₀.le] at hsr iJ
    have ars : Icc 0 r ∈ 𝓝[{t | (Z, t) ∈ aXj G T x}] s :=
      nhdsWithin_mono s (fun _ ht => fQB hbase ht) iJ
    exact ((hreal (hs₀.trans_le hsr) Q) s ⟨hs₀.le, hsr⟩).mono_of_mem_nhdsWithin ars
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem o0D
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hbase : G.e9.rW x = T) (aeH : ∃ a ∈ I.domain, a < T)
    (Z : G.Horizontal x) :
    ∃ d : ℝ, 0 < d ∧ ∃ U : Set (G.Horizontal x), IsOpen U ∧ Z ∈ U ∧
      U ×ˢ Icc 0 d ⊆ aXj G T x ∧
      et6 G (aNV G T x) (U ×ˢ Icc 0 d) := by
  obtain ⟨b, ⟨t₀, x₀⟩, rfl⟩ := G.jN.covers x
  have ht₀ : t₀.val = T := ((G.jN.cylinder b).asE (t₀, x₀)).symm.trans hbase
  have ffO : ∃ a ∈ I.domain, a < t₀.val := by simpa only [ht₀] using aeH
  obtain ⟨bIT, aJh, htime⟩ :=
    o0B b t₀ (lvx b t₀ x₀ ffO)
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  obtain ⟨W⟩ := cmy b v8
  obtain ⟨d, hd, _, U, hU, hZU, ajU, hsm⟩ :=
    vFY jo j5 b W t₀ x₀ Z aJh htime
  exact ⟨d, hd, U, hU, hZU, ht₀ ▸ ajU, ht₀ ▸ hsm⟩
theorem vGi
    (hbase : G.e9.rW x = T) (aeH : ¬ ∃ a ∈ I.domain, a < T) :
    et6 G (aNV G T x) (aXj G T x) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qe (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : Ja ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨metric⟩
  apply (contMDiffOn_const (c := x)).congr
  intro z hz
  have ha := fQB hbase hz
  have hle : T ≤ T - z.2 ^ 2 := le_of_not_gt (fun hlt => aeH ⟨_, ha.2, hlt⟩)
  have hs : z.2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg z.2))
  rw [hs, fiz]
theorem vGj
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hbase : G.e9.rW x = T) (Z : G.Horizontal x) :
    let metric := G.e9.q8.toRiemannianMetric
    letI : NormedAddCommGroup (G.Horizontal x) :=
      (metric.toCore x).toNormedAddCommGroupOfTopology
        (metric.continuousAt x) (metric.isVonNBounded x)
    letI : InnerProductSpace ℝ (G.Horizontal x) :=
      .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
    ContMDiffWithinAt ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun z => aNV G T x z.1 z.2) (aXj G T x) (Z, 0) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨metric⟩
  by_cases aeH : ∃ a ∈ I.domain, a < T
  · obtain ⟨d, hd, U, hU, hZU, _, hsm⟩ :=
      o0D jo j5 hbase aeH Z
    have iJ : U ×ˢ Icc 0 d ∈ 𝓝[aXj G T x] (Z, (0 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((hU.prod isOpen_Iio).mem_nhds (show (Z, (0 : ℝ)) ∈ U ×ˢ Iio d from ⟨hZU, hd⟩))]
        with w hw hUw
      exact ⟨hUw.1, euk hw, hUw.2.le⟩
    exact (hsm (Z, 0) ⟨hZU, le_rfl, hd.le⟩).mono_of_mem_nhdsWithin iJ
  · exact vGi hbase aeH (Z, 0) (lwK Z)
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
theorem ihX (n : ℕ) : ao8.{u} n where
  jAA _ _ _ _ _ _ g := c7v g
  oNP _ _ _ _ _g D _ hU Y hY :=
    D.kJA hU Y hY
  gxk _ _ _ _ _g D := D.dBG
theorem etr (n : ℕ) :
    aaM.{u} n :=
  u4C n (fOK n)
    (ihX.{u} n) (ihX.{0} n)
theorem cIH (n : ℕ) :
    avd.{u} n :=
  vws n (etr n)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  {R : agU G p}
theorem vym
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hp : ajV p)
    (U : Set G.Point) (hU : IsOpen U) (hy : y ∈ U)
    (hf : Qo (gI n) (𝓘(ℝ, ℝ)) ∞
      (azw G T a x) U)
    (hq : G.e9.rW (R.curve (Real.sqrt b)) = T - b)
    {Y : ∀ r, G.Horizontal (R.curve r)}
    (EY : ahK G R.curve (nU a b) Y)
    (hleft : Y (Real.sqrt a) = 0) :
    baM G ⟨R.curve (Real.sqrt b), hq⟩
        (azw G T a x) (Y (Real.sqrt b)) (Y (Real.sqrt b)) ≤
      (∫ r in Real.sqrt a..Real.sqrt b, aIn R EY EY r) /
        (2 * Real.sqrt b) := by
  have hs : Real.sqrt b ∈ nU a b :=
    ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩
  have hpoint : R.curve (Real.sqrt b) = y := by
    rw [R.agrees _ hs, Real.sq_sqrt (p.akW.trans p.ad4.le), p.aQy]
  have hRU : R.curve (Real.sqrt b) ∈ U := by rwa [hpoint]
  have hY := dR1 EY (R.smooth.mono R.adn)
  obtain ⟨V, hfix, aaL, _⟩ :=
    jEM R j5 Y hY hleft
  obtain ⟨D⟩ := cgG V
  have o8 := oX1 j5 V hp hfix U hU hy hf
  have h := oXJ v8 jo j5 V D hp hfix
    (azw G T a x) U hU hRU hf o8
      (luc v8 j5 hp U hU hy hf) hq
  rwa [jEN V D EY aaL, aaL _ hs] at h
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
theorem vx4
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) (hp : ajV p)
    (R : agU G p)
    (U : Set G.Point) (hU : IsOpen U) (hy : y ∈ U)
    (hf : Qo (gI n) (𝓘(ℝ, ℝ)) ∞
      (azw G T a x) U) :
    aQB G (azw G T a x) (R.curve (Real.sqrt b)) =
      afA G.wC (R.curve (Real.sqrt b)) / 2 -
        G.e9.q8.inner (R.curve (Real.sqrt b))
          (R.zP (Real.sqrt b)) (R.zP (Real.sqrt b)) /
            (8 * (Real.sqrt b) ^ 2) -
        ag5 G p / (4 * (Real.sqrt b) ^ 3) := by
  have hb : 0 < b := p.akW.trans_lt p.ad4
  have hs : Real.sqrt b ∈ nU a b :=
    ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩
  have hC := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4) _ hs
  have hpoint : R.curve (Real.sqrt b) = y := by
    rw [R.agrees _ hs, Real.sq_sqrt hb.le, p.aQy]
  have hRU : R.curve (Real.sqrt b) ∈ U := by rwa [hpoint]
  have hchain := oXX R hs
    (((hf _ hRU).contMDiffAt (hU.mem_nhds hRU)).mdifferentiableAt (by simp))
  rw [luc v8 j5 hp U hU hy hf] at hchain
  have hnorm := vx5 j5 hp R
  have heq := (hchain.derivWithin hC).symm.trans (hnorm.derivWithin hC)
  dsimp only [bI0] at heq
  field_simp [(Real.sqrt_pos.mpr hb).ne'] at heq ⊢
  nlinarith [heq]
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem oXC
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n) :
    d8V G where
  idl := iia v8 j5
  vzg := vzk v8 j5
  idm := jES v8 j5
  iir := vzl v8 j5
  iis := vzm v8 jo j5
  vzh := vzn v8 jo j5
  vzi := vzo v8 jo j5
  jacobi := vzp jo j5
  vzj := vzq jo j5
end PoincareMT.k6
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
open Set Filter Metric TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY
private theorem wqA
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {ρ : ℝ} (hρ : 0 < ρ) (aeN : ℕ → bY n M (Iic 0))
    (Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (hsource : ∀ k, closedBall (0 : Qa ℝ (Fin n)) ρ ⊆ (Φ k).source)
    (yZ : ∀ k t, t ≤ 0 → ∀ x, ((aeN k).connection t).aaO x)
    (U : Opens (Qa ℝ (Fin n)))
    (hU : (U : Set (Qa ℝ (Fin n))) ⊆ ball 0 ρ)
    (F : bY n U (Iic 0))
    (B : ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qj ℝ ∞ B (Iic 0 ×ˢ closedBall 0 ρ))
    (hcoeff : ∀ t ≤ 0, ∀ (x : U) (v w : Qh (𝓡 n) x),
      (F.metric t).inner x v w = B (t, x) v w)
    (nQ : ∀ r K, Qd K → K ⊆ Iic 0 ×ˢ closedBall (0 : Qa ℝ (Fin n)) ρ →
      Qn
        (fun k => iteratedFDerivWithin ℝ r
          (fun z : ℝ × Qa ℝ (Fin n) =>
            ((aeN k).metric z.1).c7 (Φ k) z.2)
          (Iic 0 ×ˢ closedBall 0 ρ))
        (iteratedFDerivWithin ℝ r B (Iic 0 ×ˢ closedBall 0 ρ)) atTop K) :
    ∀ t ≤ 0, ∀ x : U, (F.connection t).aaO x ∧
      Tendsto (fun k => ((aeN k).connection t).aF (Φ k x)) atTop
        (𝓝 ((F.connection t).aF x)) := by
  intro t ht x
  have hsmooth (k : ℕ) :=
    ((aeN k).bdY (Φ k).open_source
      (Φ k).contMDiffOn_toFun).mono (prod_mono subset_rfl (hsource k))
  have sO : Qj ℝ ∞ (fun y => B (t, y)) U := by
    apply hB.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    exact fun y hy => ⟨ht, ball_subset_closedBall (hU hy)⟩
  obtain ⟨g, D, V, hVo, hxV, hVU, heq⟩ :=
    RiemannianMetric.aIZ U.isOpen x.property (fun y => B (t, y))
      sO (fun y hy v w => by
        rw [← hcoeff t ht ⟨y, hy⟩ v w, ← hcoeff t ht ⟨y, hy⟩ w v]
        exact (F.metric t).symm _ _ _)
      (fun y hy v hv => by
        rw [← hcoeff t ht ⟨y, hy⟩ v v]
        exact (F.metric t).pos _ v hv)
  have ae3 : g.jd =ᶠ[𝓝 (x : Qa ℝ (Fin n))]
      (fun y => B (t, y)) := Filter.Eventually.mono (hVo.mem_nhds hxV) heq
  have ag1 := (Poincare.air.wqn
    hρ (fun k (z : ℝ × Qa ℝ (Fin n)) =>
      ((aeN k).metric z.1).c7 (Φ k) z.2)
    B hsmooth hB nQ ht (hU x.property)).1
  obtain ⟨hpos, hscalar⟩ := aO.wql
    (fun k => (aeN k).metric t) (fun k => (aeN k).connection t) Φ D x
    (fun k => hsource k (ball_subset_closedBall (hU x.property)))
    (fun r _ => by
      rw [(ae3.iteratedFDeriv ℝ r).self_of_nhds]
      exact ag1 r)
    (Eventually.of_forall (fun k => yZ k t ht (Φ k x)))
  have hid (y : U) :
      mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → Qa ℝ (Fin n)) y =
        ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) := by
    change mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) y) y = _
    exact mfderiv_extChartAt_self
  have d7 : ∀ y ∈ (Subtype.val : U → Qa ℝ (Fin n)) ⁻¹' V,
      ∀ v w : Qh (𝓡 n) y,
        (F.metric t).inner y v w = g.inner (y : Qa ℝ (Fin n))
          (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → Qa ℝ (Fin n)) y v)
          (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → Qa ℝ (Fin n)) y w) := by
    intro y hy v w
    rw [hid]
    change (F.metric t).inner y v w = g.inner (y : EuclideanSpace ℝ (Fin n)) v w
    rw [hcoeff t ht]
    exact (congrArg (fun T => T v w) (heq y hy)).symm
  have hlocal : IsOpen ((Subtype.val : U → Qa ℝ (Fin n)) ⁻¹' V) :=
    hVo.preimage continuous_subtype_val
  have hmap : Qo (𝓡 n) (𝓡 n) ∞
      (Subtype.val : U → Qa ℝ (Fin n))
      ((Subtype.val : U → Qa ℝ (Fin n)) ⁻¹' V) :=
    contMDiff_subtype_val.contMDiffOn
  refine ⟨((F.connection t).bOd D
    hlocal hmap d7 hxV).2 hpos, ?_⟩
  rwa [← (F.connection t).av9 D
    hlocal hmap d7 hxV] at hscalar
set_option maxHeartbeats 600000 in
theorem wpS
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (hn : 1 ≤ n) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M) (q : ℕ → M)
    (hQ : ∀ i, 0 < (F.connection t₀).aF (q i))
    (hd : Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal) atTop atTop)
    {A C L : ℝ} (hA : 0 < A) (bdI : 0 ≤ C)
    (hratio : Tendsto (fun i => (F.connection t₀).aF (q i) *
      ((F.metric t₀).edist p (q i)).toReal ^ 2) atTop (𝓝 A))
    (avF : ∀ x, L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C) :
    ∃ K₀ S ρ : ℝ, 0 < K₀ ∧ 0 < S ∧ 0 < ρ ∧ ρ < S / 2 ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ L₀ : ℕ → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
      let G := fun k => F.aCg
        ((F.connection t₀).aF (q (σ k))) (hQ (σ k)) t₀ ht₀
      (∀ k s, s ≤ 0 → mC ((G k).metric s)) ∧
      (∀ k s, s ≤ 0 → ∀ x, ((G k).connection s).aaO x) ∧
      (∀ k s, s ≤ 0 → ∀ x ∈ ((G k).metric 0).ball (q (σ k)) (2 * S),
        ((G k).connection s).iQ x ≤ K₀) ∧
      (∀ k, ((G k).connection 0).aF (q (σ k)) = 1) ∧
      (∀ k, (Φ k).source = ball 0 S ∧
        (Φ k).target = ((G k).metric 0).ball (q (σ k)) S ∧ Φ k 0 = q (σ k) ∧
        (∀ v w, ((G k).metric 0).c7
          (extChartAt (𝓡 n) (q (σ k))).symm (extChartAt (𝓡 n) (q (σ k)) (q (σ k)))
            (L₀ k v) (L₀ k w) = inner ℝ v w) ∧
        HasFDerivAt (fun w => extChartAt (𝓡 n) (q (σ k)) (Φ k w))
          (L₀ k).toContinuousLinearMap 0 ∧
        (∀ w ∈ ball 0 S, ((G k).metric 0).og
          (fun t => Φ k (t • w)) {t : ℝ | t • w ∈ ball 0 S}) ∧
        ∀ w ∈ ball 0 S,
          ((G k).metric 0).edist (q (σ k)) (Φ k w) = ENNReal.ofReal ‖w‖) ∧
      ∃ B : ℝ × EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ B (Iic 0 ×ˢ closedBall 0 ρ) ∧
        (∀ m E, IsCompact E → E ⊆ Iic 0 ×ˢ closedBall 0 ρ → TendstoUniformlyOn
          (fun k => iteratedFDerivWithin ℝ m
            (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
              ((G k).metric z.1).c7 (Φ k) z.2)
            (Iic 0 ×ˢ closedBall 0 ρ))
          (iteratedFDerivWithin ℝ m B (Iic 0 ×ˢ closedBall 0 ρ)) atTop E) ∧
        ∃ (U : Opens (EuclideanSpace ℝ (Fin n))) (aO7 : 0 ∈ U),
          (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ ball 0 ρ ∧
          ∃ dDI : bY n U (Iic 0),
            (∀ t ≤ 0, ∀ (x : U) (v w : EuclideanSpace ℝ (Fin n)),
              (dDI.metric t).inner x v w = B (t, x) v w) ∧
            (∀ t ≤ 0, ∀ (x : U) (v : EuclideanSpace ℝ (Fin n)),
              (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (dDI.metric t).inner x v v) ∧
            (∀ t ≤ 0, ∀ x : U, (dDI.connection t).aaO x) ∧
            (dDI.connection 0).aF ⟨0, aO7⟩ = 1 ∧
            (∀ v w : EuclideanSpace ℝ (Fin n),
              (dDI.metric 0).inner ⟨0, aO7⟩ v w = inner ℝ v w) ∧
            (∀ t ≤ 0, ∀ x : U,
              Tendsto (fun k => ((G k).connection t).aF (Φ k x)) atTop
                (𝓝 ((dDI.connection t).aF x))) := by
  obtain ⟨K₀, S, ρ, hK₀, hS, hρ, hρS, σ, hσ, L₀, Φ,
    cmX, cgg, fTG, fNY, abp,
    _gTerminal, _DTerminal, _V, _hVo, _hzeroV, _hVS, _hVρ, _hnormTerminal, _hterminal,
    B, hB, _hterminalB, hnorm, qO⟩ :=
    F.wqB hC hcomplete yZ hK hbound
      hκ ark hn t₀ ht₀ p q hQ hd hA bdI hratio avF
  let G := fun k => F.aCg
    ((F.connection t₀).aF (q (σ k))) (hQ (σ k)) t₀ ht₀
  have hsource (k : ℕ) : closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆ (Φ k).source := by
    rw [(abp k).1]
    exact closedBall_subset_ball (by linarith : ρ < S)
  have hconv (t : ℝ) (ht : t ≤ 0) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ ball 0 ρ) :
      Tendsto (fun k => ((G k).metric t).c7 (Φ k) x) atTop (𝓝 (B (t, x))) := by
    have hpoint : (t, x) ∈ Iic 0 ×ˢ closedBall 0 ρ := ⟨ht, ball_subset_closedBall hx⟩
    have lHM := qO 0 {(t, x)} isCompact_singleton (singleton_subset_iff.mpr hpoint)
    have hvalue := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → ℝ × EuclideanSpace ℝ (Fin n))).comp_tendstoUniformlyOn lHM
    simpa only [Function.comp_def, iteratedFDerivWithin_zero_apply] using
      hvalue.tendsto_at (mem_singleton (t, x))
  have sO : ContDiffOn ℝ ∞ (fun x => B (0, x)) (closedBall 0 ρ) :=
    hB.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx => ⟨by simp, hx⟩)
  have hcont : ContinuousAt (fun x => B (0, x)) 0 :=
    (sO.contDiffAt (mem_of_superset
      (isOpen_ball.mem_nhds (mem_ball_self hρ)) ball_subset_closedBall)).continuousAt
  have m5 (k : ℕ) (t : ℝ) (ht : t ≤ 0) (x : M) (v : TangentSpace (𝓡 n) x) :
      0 ≤ ((G k).connection t).e4 x v v :=
    (((G k).connection t).aH9
      (hC.acO n M ((G k).metric t) ((G k).connection t)) x
      (cgg k t ht x) v).1
  obtain ⟨hsymm, _hmono, V, hVo, aNU, hVρ, jG⟩ :=
    wqx G m5
      (fun k => Φ k) isOpen_ball (mem_ball_self hρ) B hconv hcont hnorm
  let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨V, hVo⟩
  have hUρ : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ ball 0 ρ := hVρ
  obtain ⟨dDI, hcoeff⟩ := wqz
    hρ G Φ hsource U hUρ B hB
      (fun t ht x hx => hsymm t ht x (hUρ hx))
      (fun t ht x hx => ⟨1 / 2, by norm_num, jG t ht x hx⟩) qO
  have acn := wqA
    hρ G Φ hsource cgg U hUρ dDI B hB hcoeff qO
  have hscalar : (dDI.connection 0).aF ⟨0, aNU⟩ = 1 := by
    apply tendsto_nhds_unique (acn 0 (by simp) ⟨0, aNU⟩).2
    exact tendsto_const_nhds.congr (fun k => by
      change (1 : ℝ) = ((G k).connection 0).aF (Φ k 0)
      rw [(abp k).2.2.1]
      exact (fNY k).symm)
  refine ⟨K₀, S, ρ, hK₀, hS, hρ, hρS, σ, hσ, L₀, Φ,
    cmX, cgg, fTG, fNY, abp, B, hB, qO,
    U, aNU, hUρ, dDI, hcoeff, ?_,
    (fun t ht x => (acn t ht x).1), hscalar, ?_,
    (fun t ht x => (acn t ht x).2)⟩
  · intro t ht x v
    rw [hcoeff t ht]
    exact jG t ht x x.property v
  · intro v w
    exact (hcoeff 0 (by simp) ⟨0, aNU⟩ v w).trans (hnorm v w)
end PoincareMT.bY
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
theorem pky
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (aa1 : ℕ → RiemannianMetric n M) (aiq : ∀ k, aO (aa1 k))
    (Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x : Qa ℝ (Fin n)) (hx : ∀ k, x ∈ (Φ k).source)
    (qO : ∀ r : ℕ, r ≤ 2 →
      Tendsto (fun k => iteratedFDeriv ℝ r ((aa1 k).c7 (Φ k)) x)
        atTop (𝓝 (iteratedFDeriv ℝ r g.jd x))) :
    Tendsto (fun k => (aiq k).iQ (Φ k x)) atTop
      (𝓝 (D.iQ x)) := by
  have hreal (k : ℕ) :
      ∃ (g' : RiemannianMetric n (Qa ℝ (Fin n)))
        (_D' : aO g') (V : Set (Qa ℝ (Fin n))),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (Φ k).source ∧
          ∀ y ∈ V, g'.jd y = (aa1 k).c7 (Φ k) y := by
    apply RiemannianMetric.aIZ (Φ k).open_source (hx k)
      ((aa1 k).c7 (Φ k))
    · intro y hy
      exact ((aa1 k).aii
        ((Φ k).contMDiffOn.contMDiffAt ((Φ k).open_source.mem_nhds hy))).contDiffWithinAt
    · intro y _ a b
      exact (aa1 k).symm (Φ k y) _ _
    · intro y hy v hv
      apply (aa1 k).pos (Φ k y)
      intro hz
      apply hv
      have hd : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (Φ k) y :=
        ⟨Φ k, hy, Set.eqOn_refl _ _⟩
      apply (hd.mfderivToContinuousLinearEquiv (by simp)).injective
      change mfderiv (𝓡 n) (𝓡 n) (Φ k) y v = mfderiv (𝓡 n) (𝓡 n) (Φ k) y 0
      rw [map_zero]
      convert! hz using 1
  choose gs Ds V hVo hxV b54 heq using hreal
  have hnorm (k : ℕ) : (Ds k).iQ x =
      (aiq k).iQ (Φ k x) := by
    apply (Ds k).bj7 (aiq k) (hVo k)
      ((Φ k).contMDiffOn.mono (b54 k)) _ (hxV k)
    intro y hy a b
    exact congrArg (fun B => B a b) (heq k y hy)
  have bJa (r : ℕ) (hr : r ≤ 2) :
      Tendsto (fun k => iteratedFDeriv ℝ r (gs k).jd x)
        atTop (𝓝 (iteratedFDeriv ℝ r g.jd x)) := by
    apply (qO r hr).congr
    intro k
    symm
    have ae3 : (gs k).jd =ᶠ[𝓝 x] (aa1 k).c7 (Φ k) :=
      Filter.Eventually.mono ((hVo k).mem_nhds (hxV k)) (heq k)
    exact (ae3.iteratedFDeriv ℝ r).self_of_nhds
  let E := Qa ℝ (Fin n)
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hscalar (r : ℕ) (hr : r ≤ 2) (a c : Fin n) :
      Tendsto (fun k => iteratedFDeriv ℝ r (fun y => (gs k).inner y (b a) (b c)) x)
        atTop (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x)) := by
    let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (b c)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b a))
    have heval (g' : RiemannianMetric n E) :
        iteratedFDeriv ℝ r (fun y => g'.inner y (b a) (b c)) x =
          L.compContinuousMultilinearMap (iteratedFDeriv ℝ r g'.jd x) := by
      ext v
      exact g'.eJF x (b a) (b c) r v
    have hh := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin r => E) (E →L[ℝ] E →L[ℝ] ℝ) ℝ L).continuous.tendsto _).comp
        (bJa r hr)
    change Tendsto (fun k => L.compContinuousMultilinearMap
      (iteratedFDeriv ℝ r (gs k).jd x)) atTop
      (𝓝 (L.compContinuousMultilinearMap (iteratedFDeriv ℝ r g.jd x))) at hh
    rw [← heval g] at hh
    exact hh.congr (fun k => (heval (gs k)).symm)
  exact (e9j Ds D x b hscalar).congr hnorm
end PoincareMT.aO
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def d5.btL (n : ℕ) (M : Type u)
    [Qb M] [T3Space M] [SecondCountableTopology M] [Qm M]
    [Ql M] [Qx M]
    [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M] : d5 n where
  carrier := M
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := inferInstance
  abd := inferInstance
  connected := isConnected_univ
namespace bY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
def eaL (F : bY n M (Iic 0))
    (Q : ℝ) (hQ : 0 < Q) (t₀ : ℝ) : bY n M (Iio (-t₀ * Q)) :=
  F.cmV Q hQ t₀
    (fun s hs => by
      have h := (div_lt_iff₀ hQ).mpr hs
      change t₀ + s / Q ≤ 0
      linarith)
    ordConnected_Iio ⟨-t₀ * Q - 2, by simp, -t₀ * Q - 1, by simp, by linarith⟩
theorem wxE
    [T3Space M] [Ql M] [Qx M]
    (F : bY n M (Iic 0)) {κ : ℝ}
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (Q : ℝ) (hQ : 0 < Q) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (q : M)
    {r η : ℝ} (hη : 0 < η) (hηr : η ≤ r * Real.sqrt Q)
    (jg : 4 * (n : ℝ) ^ 2 ≤ η⁻¹ ^ 2)
    (kq : ∀ s ≤ t₀, ∀ x ∈ (F.metric t₀).ball q r,
      (F.connection s).iQ x ≤ 4 * (n : ℝ) ^ 2 * Q) :
    ENNReal.ofReal (κ * η ^ n) ≤
      ((F.eaL Q hQ t₀).metric 0).e6
        (((F.eaL Q hQ t₀).metric 0).ball q η) := by
  have yT : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hr : η / Real.sqrt Q ≤ r := (div_le_iff₀ yT).mpr hηr
  have bvy : 4 * (n : ℝ) ^ 2 * Q ≤ (η / Real.sqrt Q)⁻¹ ^ 2 := by
    calc
      _ ≤ η⁻¹ ^ 2 * Q := mul_le_mul_of_nonneg_right jg hQ.le
      _ = _ := by
        rw [inv_div, div_pow, Real.sq_sqrt hQ.le, div_eq_mul_inv, inv_pow]
        ring
  have z9 := ark t₀ ht₀ q (η / Real.sqrt Q) (div_pos hη yT)
    (fun s hs y hy => (kq s hs.2 y
      (lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal hr))).trans bvy)
  change ENNReal.ofReal (κ * η ^ n) ≤
    (ac3 (F.metric (t₀ + 0 / Q)) Q hQ).e6
      ((ac3 (F.metric (t₀ + 0 / Q)) Q hQ).ball q η)
  rw [djz, cJj, zero_div, add_zero]
  simp only [MeasureTheory.Measure.smul_apply, smul_eq_mul]
  have h := mul_le_mul' (le_refl (ENNReal.ofReal (Real.sqrt Q) ^ n)) z9
  have hid : ENNReal.ofReal (Real.sqrt Q) ^ n *
      ENNReal.ofReal (κ * (η / Real.sqrt Q) ^ n) = ENNReal.ofReal (κ * η ^ n) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg Q),
      ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg Q) n)]
    congr 1
    calc
      Real.sqrt Q ^ n * (κ * (η / Real.sqrt Q) ^ n) =
          κ * (Real.sqrt Q * (η / Real.sqrt Q)) ^ n := by rw [mul_pow]; ring
      _ = κ * η ^ n := by rw [mul_div_cancel₀ _ yT.ne']
  rwa [hid] at h
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
end bY
end PoincareMT
end
end
section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
attribute [local instance] aK7 aK8 aK9
theorem piC
    {m : ℕ} (hC : ai0.{u}) (hm : 0 < m)
    (C : ℕ → d5.{u} (m + 1)) (J : ℕ → Set ℝ)
    (F : ∀ k, bY (m + 1) (C k).carrier (J k))
    (p : ∀ k, (C k).carrier) (A L : ℕ → ℝ)
    (hA : Tendsto A atTop atTop) (hL : Tendsto L atTop atTop)
    (hJ : ∀ k, Icc (-A k) 0 ⊆ interior (J k))
    (hcomplete : ∀ k, ∀ t ∈ Icc (-A k) 0, mC ((F k).metric t))
    (yZ : ∀ k, ∀ t ∈ Icc (-A k) 0, ∀ x : (C k).carrier,
      ((F k).connection t).aaO x)
    (hscalar : ∀ k, ∀ t ∈ Icc (-A k) 0,
      ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
        ((F k).connection t).aF x ≤ 4)
    {ν : ℝ} (hν : 0 < ν)
    (z9 : ∀ᶠ k in atTop, ENNReal.ofReal ν ≤
      ((F k).metric 0).e6 (((F k).metric 0).ball (p k) 1))
    {δ : ℝ} (hδ : 0 < δ) (aBe : δ < 1) :
    ∃ G : al3 (fun k => (C k).shrink)
        (fun k t => (F k).shrink.metric (t - δ))
        (fun k => equivShrink (C k).carrier (p k)) δ,
      G.f9.aio (G.m4.metric 0) := by
  classical
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hA.eventually_ge_atTop 2)
  have hsub (k : ℕ) : Icc (-2 : ℝ) 0 ⊆ Icc (-A (k + k₀)) 0 :=
    Icc_subset_Icc (by linarith [hk₀ (k + k₀) (Nat.le_add_left k₀ k)]) le_rfl
  have hJ₀ : ∀ k, Icc (-2 : ℝ) 0 ⊆ interior (J (k + k₀)) :=
    fun k _ ht => hJ (k + k₀) (hsub k ht)
  have htail : Tendsto (fun k : ℕ => k + k₀) atTop atTop := tendsto_add_atTop_nat k₀
  obtain ⟨H₀, hseq⟩ := piz
    hC hm (fun k => C (k + k₀)) (fun k => J (k + k₀))
    (fun k => F (k + k₀)) (fun k => p (k + k₀)) (by norm_num : (-2 : ℝ) ≤ -1)
    hδ aBe.le (by linarith) hJ₀
    (fun k t ht => hcomplete (k + k₀) t (hsub k ht))
    (fun k t ht x => yZ (k + k₀) t (hsub k ht) x)
    (fun k => L (k + k₀)) (hL.comp htail)
    (fun k t ht x hx => hscalar (k + k₀) t (hsub k ht) x hx)
    hν (htail.eventually z9)
  rcases H₀ with ⟨hT, seq, hvol, hcompact, oD, hall, ark⟩
  dsimp only at hseq
  subst seq
  let H : axa (m + 1) (-2 + δ) δ :=
    ⟨hT, jLU (fun k => C (k + k₀)) (fun k => J (k + k₀))
      (fun k => F (k + k₀)) (fun k => p (k + k₀)) (-2) δ (by norm_num) hJ₀,
      hvol, hcompact, oD, hall, ark⟩
  obtain ⟨σ, hσ, R, ρ, a, b, N, azl, hcovers⟩ :=
    H.fTA (by omega)
  let S := H.sequence.subsequence σ
  let φ := fun k => σ k + k₀
  have hφ : StrictMono φ := fun i j hij => Nat.add_lt_add_right (hσ hij) k₀
  let cover : ∀ k j, j ≤ k → axo (S.flow k).flow.metric
      (S.flow k).base (-2 + δ) δ ((j : ℝ) + 1) (R j) (ρ j) (a j) (b j) (N j) :=
    fun k j hjk => (hcovers k j hjk).choose
  have z8 := jLZ
    (δ := δ) S azl cover (by
      intro j I bF6 hI
      obtain ⟨s, a', b', hs, htime, ha', hb', hsmooth, qO⟩ :=
        wo6
          hC hm (fun k => C (φ k)) (fun k => J (φ k)) (fun k => F (φ k))
          (fun k => p (φ k)) (fun k => A (φ k)) (fun k => L (φ k))
          (hA.comp hφ.tendsto_atTop) (hL.comp hφ.tendsto_atTop)
          (fun k => hJ (φ k)) (fun k => hcomplete (φ k))
          (fun k => yZ (φ k)) (fun k => hscalar (φ k))
          hν (hφ.tendsto_atTop.eventually z9) hδ aBe H.aTF
          (by positivity : 0 < (j : ℝ) + 1) (azl j).1
          (azl j).2.1 (azl j).2.2.1 (azl j).2.2.2
          (N := N j) bF6 hI
      refine ⟨s, a', htime, ha', ?_, ?_⟩
      · filter_upwards [hsmooth] with k hk
        intro hjk i
        exact ⟨(hk (cover k j hjk) i).1,
          fun t ht x hx v => ((hk (cover k j hjk) i).2 t ht x hx v).1⟩
      · intro d
        obtain ⟨B, _, hbound⟩ := qO d
        refine ⟨B, ?_⟩
        filter_upwards [hbound] with k hk
        exact fun hjk => hk (cover k j hjk))
  let aeN (k : ℕ) : bY (m + 1) (S.carrier k).carrier
      ((fun t : ℝ => t - δ) ⁻¹' J (φ k)) := (F (φ k)).shrink.bd3 δ
  have htime : ∀ s t : ℝ, t < δ → ∀ᶠ k in atTop,
      Icc s t ⊆ (fun u : ℝ => u - δ) ⁻¹' J (φ k) := by
    intro s t ht
    exact hφ.tendsto_atTop.eventually (fTp J A hA hJ δ s t ht)
  obtain ⟨G, hG⟩ := axo.ioM
    aeN (fun _ => rfl) hδ htime cover (fun j => (azl j).1)
    (fun j => by linarith [(azl j).1, (azl j).2.1])
    (fun j => (azl j).2.2.1) z8
  exact ⟨G.c2f hφ, hG⟩
end PoincareMT.bY
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.abd
attribute [local instance] aK7 aK8 aK9
theorem piD
    {n : ℕ} (hC : ai0.{u})
    (C : ℕ → d5.{u} n) (J : ℕ → Set ℝ)
    (F : ∀ k, bY n (C k).carrier (J k)) (p : ∀ k, (C k).carrier)
    (A L : ℕ → ℝ) (hA : Tendsto A atTop atTop) (hL : Tendsto L atTop atTop)
    (hJ : ∀ k, Icc (-A k) 0 ⊆ interior (J k))
    (yZ : ∀ k, ∀ t ∈ Icc (-A k) 0, ∀ x : (C k).carrier,
      ((F k).connection t).aaO x)
    (hscalar : ∀ k, ∀ t ∈ Icc (-A k) 0,
      ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
        ((F k).connection t).aF x ≤ 4)
    {δ : ℝ} (hδ : 0 < δ)
    (G : al3 (fun k => (C k).shrink)
      (fun k t => (F k).shrink.metric (t - δ))
      (fun k => equivShrink (C k).carrier (p k)) δ)
    (hcomplete : G.f9.aio (G.m4.metric 0)) :
    (∀ t ∈ Iio δ, G.f9.aio (G.m4.metric t)) ∧
    (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
      (G.m4.connection t).iQ x ≤ (n : ℝ) ^ 2 * 4) ∧
    (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
      (G.m4.connection t).aaO x) := by
  let aeN := fun k => (F k).shrink.bd3 δ
  have htime := fTp J A hA hJ δ
  have hnorm : ∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
      (G.m4.connection t).iQ x ≤ (n : ℝ) ^ 2 * 4 := by
    apply al3.ioL
      (C := fun k => (C k).shrink) aeN G hδ htime
    intro a b hb R _
    filter_upwards [hA.eventually_ge_atTop (δ - a), hL.eventually_ge_atTop R]
      with k hkA hkL t ht x hx
    have hs : t - δ ∈ Icc (-A k) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    change ((F k).shrink.connection (t - δ)).iQ x ≤ _
    rw [cQ5]
    apply (F k).piw hC
      (hJ k) (yZ k) (p k) (hscalar k) hs hs hkL
    change ((F k).shrink.metric (t - δ)).edist
      (equivShrink (C k).carrier (p k)) x < ENNReal.ofReal R at hx
    simpa only [RiemannianMetric.ball, mem_ofPred_eq, cj6,
      Equiv.symm_apply_apply] using hx
  refine ⟨piF G.f9 hδ
    G.m4 G.base hcomplete (by positivity) hnorm, hnorm, ?_⟩
  apply al3.eSK
    (C := fun k => (C k).shrink) aeN G hδ htime
  intro t ht
  filter_upwards [hA.eventually_ge_atTop (δ - t)] with k hk x
  apply ((F k).fMl (t - δ) x).mpr
  exact yZ k (t - δ) ⟨by linarith, by linarith [show t < δ from ht]⟩
    ((equivShrink (C k).carrier).symm x)
end PoincareMT.bY
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  bY.aMS bY.aTa
  cbE ezf
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Ql M] [Qx M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M]
  {K : oz 3 M} {S : afq K}
@[simp] theorem qi2
    (hC : kD.{u}) (L : awI S)
    (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : L.convergence.limit.carrier.carrier,
      |(L.convergence.limit.flow.connection (-1)).iQ x| ≤ B) :
    letI : ConnectedSpace L.convergence.limit.carrier.carrier :=
      connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
    (L.mmU hC (-1) (by norm_num) hbound).metric =
      (L.convergence.limit.flow.ulift :
        bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0)).metric (-1) := by
  let : ConnectedSpace L.convergence.limit.carrier.carrier :=
    connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
  change ac3 _ |(-1 : ℝ)|⁻¹ (by norm_num) = _
  simp only [abs_neg, abs_one, inv_one, ac3, one_smul]
theorem zha
    (hC : kD.{u}) (L : awI S)
    (hbound : ∀ t : ℝ, t < 0 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : L.convergence.limit.carrier.carrier,
        |(L.convergence.limit.flow.connection t).iQ x| ≤ B)
    (t : ℝ) (ht : t < 0) :
    Nonempty (bDC
      ((L.convergence.limit.flow.ulift :
        bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0)).metric (-1))
      (L.convergence.limit.flow.ulift.metric t) |t|) := by
  obtain ⟨d⟩ := L.qi1 hC hbound t ht
  let F := L.convergence.limit.flow
  let e := Poincare.Manifold.bdh (𝓡 3) L.convergence.limit.carrier.carrier
  let k := (e.trans d.map).trans e.symm
  refine ⟨{ map := k, inner_eq := ?_ }⟩
  intro x v w
  have hcomp : e ∘ k = d.map ∘ e := by
    funext y
    exact e.apply_symm_apply (d.map (e y))
  have hd (v : Qh (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) e (k x) (mfderiv (𝓡 3) (𝓡 3) k x v) =
        mfderiv (𝓡 3) (𝓡 3) d.map (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) := by
    have h : mfderiv (𝓡 3) (𝓡 3) (e ∘ k) x =
        mfderiv (𝓡 3) (𝓡 3) (d.map ∘ e) x := by rw [hcomp]
    rw [mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) _)
      (k.contMDiff.mdifferentiable (by simp) x),
      mfderiv_comp x (d.map.contMDiff.mdifferentiable (by simp) _)
        (e.contMDiff.mdifferentiable (by simp) x)] at h
    exact congrArg (fun A => A v) h
  change (F.metric t).inner (e x)
      (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) =
    |t| * (F.metric (-1)).inner (e (k x))
      (mfderiv (𝓡 3) (𝓡 3) e (k x) (mfderiv (𝓡 3) (𝓡 3) k x v))
      (mfderiv (𝓡 3) (𝓡 3) e (k x) (mfderiv (𝓡 3) (𝓡 3) k x w))
  rw [hd v, hd w, show e (k x) = d.map (e x) from congrFun hcomp x]
  exact d.inner_eq (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w)
def qiS
    (hC : kD.{u}) (L : awI S)
    (hbound : ∀ t : ℝ, t < 0 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : L.convergence.limit.carrier.carrier,
        |(L.convergence.limit.flow.connection t).iQ x| ≤ B) :
    letI : ConnectedSpace L.convergence.limit.carrier.carrier :=
      connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
    apL (L.mmU hC (-1) (by norm_num)
      (hbound (-1) (by norm_num))) := by
  letI : ConnectedSpace L.convergence.limit.carrier.carrier :=
    connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
  refine
    { flow := L.convergence.limit.flow.ulift
      drH := (L.qi2 hC _).symm
      ccu := ?_ }
  intro t ht
  rw [L.qi2 hC]
  exact L.zha hC hbound t ht
@[simp] theorem aftA
    (hC : kD.{u}) (L : awI S)
    (hbound : ∀ t : ℝ, t < 0 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : L.convergence.limit.carrier.carrier,
        |(L.convergence.limit.flow.connection t).iQ x| ≤ B) :
    letI : ConnectedSpace L.convergence.limit.carrier.carrier :=
      connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
    (L.qiS hC hbound).flow = L.convergence.limit.flow.ulift := rfl
end PoincareMT.awI
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "I" => Fin 3
local notation "V" => EuclideanSpace ℝ I
theorem xBt
    {g0 g1 : RiemannianMetric 3 V} (D0 : aO g0) (D1 : aO g1)
    (e : V ≃L[ℝ] V) (x : V)
    (hzero : ∀ u v : V, D0.aeZ u v x = 0) :
    let b := EuclideanSpace.basisFun I ℝ
    let H : r6 3 V 2 :=
      fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
    let A0 := M04.aXd g0 x e.toContinuousLinearMap
    let A := M04.aXd g1 x e.toContinuousLinearMap
    let P := fun i j k => D0.j7 H x ![e (b i), e (b j), e (b k)]
    let S := fun k i j => P i j k + P j i k - P k i j
    let Z := fun i j k l => D0.j7 (D0.j7 H) x
      ![e (b i), e (b j), e (b k), e (b l)]
    let U := fun i j k => fderiv ℝ
      (fun y => M04.aXd g1 y e.toContinuousLinearMap j k) x (e (b i))
    let B := fun k i j => inner ℝ (b k) (e.symm
      (D1.aeZ (e (b i)) (e (b j)) x -
        D0.aeZ (e (b i)) (e (b j)) x))
    D1.aF x - D0.aF x =
      (∑ i, ∑ j, (A i j - A0 i j) * D0.e4 x (e (b i)) (e (b j))) +
      (∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l / 2) *
        (Z k i j l + Z k j i l - Z k l i j - Z i k j l - Z i j k l + Z i l k j)) +
      ((1 / 2 : ℝ) *
        ((∑ i, ∑ j, ∑ k, ∑ l, A i j * U k k l * S l i j) -
          (∑ i, ∑ j, ∑ k, ∑ l, A i j * U i k l * S l k j)) +
        ((∑ i, ∑ j, ∑ k, ∑ l, A i j * B k k l * B l i j) -
          (∑ i, ∑ j, ∑ k, ∑ l, A i j * B k i l * B l k j))) := by
  let b := EuclideanSpace.basisFun I ℝ
  let H : r6 3 V 2 :=
    fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
  let A0 := M04.aXd g0 x e.toContinuousLinearMap
  let A := M04.aXd g1 x e.toContinuousLinearMap
  let P := fun i j k => D0.j7 H x ![e (b i), e (b j), e (b k)]
  let S := fun k i j => P i j k + P j i k - P k i j
  let Z := fun i j k l => D0.j7 (D0.j7 H) x
    ![e (b i), e (b j), e (b k), e (b l)]
  let U := fun i j k => fderiv ℝ
    (fun y => M04.aXd g1 y e.toContinuousLinearMap j k) x (e (b i))
  let Delta := fun u v y => D1.aeZ u v y - D0.aeZ u v y
  let B := fun k i j => inner ℝ (b k) (e.symm (Delta (e (b i)) (e (b j)) x))
  let dB := fun l k i j =>
    inner ℝ (b k) (e.symm (fderiv ℝ (Delta (e (b i)) (e (b j))) x (e (b l))))
  have hd (w k i j : I) : dB w k i j = (1 / 2 : ℝ) * ∑ l,
      (U w k l * S l i j + A k l * (Z w i j l + Z w j i l - Z w l i j)) :=
    pHw D0 D1 e x hzero (e (b i)) (e (b j)) (e (b w)) k
  have hr (i j : I) : D1.e4 x (e (b i)) (e (b j)) - D0.e4 x (e (b i)) (e (b j)) =
      ∑ k, ((dB k k i j - dB i k k j) + ∑ l, (B k k l * B l i j - B k i l * B l k j)) :=
    pIk D0 D1 e x hzero i j
  have hexpand :
      (∑ i, ∑ j, A i j * (D1.e4 x (e (b i)) (e (b j)) - D0.e4 x (e (b i)) (e (b j)))) =
      ∑ i, ∑ j, ∑ k, ∑ l,
        ((A i j * A k l / 2) *
          (Z k i j l + Z k j i l - Z k l i j - Z i k j l - Z i j k l + Z i l k j) +
          (1 / 2 : ℝ) * (A i j * U k k l * S l i j - A i j * U i k l * S l k j) +
          (A i j * B k k l * B l i j - A i j * B k i l * B l k j)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hr, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hd, hd]
    simp only [mul_add, mul_sub, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hsplit :
      (∑ i, ∑ j, ∑ k, ∑ l,
        ((A i j * A k l / 2) *
          (Z k i j l + Z k j i l - Z k l i j - Z i k j l - Z i j k l + Z i l k j) +
          (1 / 2 : ℝ) * (A i j * U k k l * S l i j - A i j * U i k l * S l k j) +
          (A i j * B k k l * B l i j - A i j * B k i l * B l k j))) =
      (∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l / 2) *
        (Z k i j l + Z k j i l - Z k l i j - Z i k j l - Z i j k l + Z i l k j)) +
      ((1 / 2 : ℝ) *
        ((∑ i, ∑ j, ∑ k, ∑ l, A i j * U k k l * S l i j) -
          (∑ i, ∑ j, ∑ k, ∑ l, A i j * U i k l * S l k j)) +
        ((∑ i, ∑ j, ∑ k, ∑ l, A i j * B k k l * B l i j) -
          (∑ i, ∑ j, ∑ k, ∑ l, A i j * B k i l * B l k j))) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hs := xCQ D0 D1 x e
  change D1.aF x - D0.aF x =
    (∑ i, ∑ j, (A i j - A0 i j) * D0.e4 x (e (b i)) (e (b j))) +
      ∑ i, ∑ j, A i j * (D1.e4 x (e (b i)) (e (b j)) - D0.e4 x (e (b i)) (e (b j))) at hs
  rw [hexpand, hsplit] at hs
  change D1.aF x - D0.aF x =
    (∑ i, ∑ j, (A i j - A0 i j) * D0.e4 x (e (b i)) (e (b j))) + _ + _
  exact hs.trans (add_assoc _ _ _).symm
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
theorem xDT
    {g0 : k5} {G : anL g0}
    {atlas : a4w} {v gamma epsilon : ℝ} {z : cZ}
    (N : a6W atlas G v gamma z (Ioc (-(1 + gamma)) 0))
    (hge : gamma < epsilon) (hepsilon : epsilon < 1 / 2) :
    ∃ A : ℝ, 0 < A ∧ ∃ E : d9 (G.metric v),
      E.epsilon = epsilon ∧ E.connection = G.connection v ∧ E.center = z ∧
      E.cO = N.patch.coordinate ∧
      E.carrier ⊆ g0.metric.ball 0 A := by
  obtain ⟨E, he, hD, hcenter, hmap, _hinverse⟩ :=
    xzT N hge.le hepsilon
  have hzero : (0 : ℝ) ∈ Ioc (-(1 + gamma)) 0 := by
    constructor <;> linarith only [N.epsilon_pos]
  let K := (N.gHS hzero).tod9
  have oT : epsilon⁻¹ < K.epsilon⁻¹ :=
    (inv_lt_inv₀ (N.epsilon_pos.trans hge) N.epsilon_pos).mpr hge
  have hcompact : Qd (K.cO '' (univ ×ˢ Icc (-epsilon⁻¹) epsilon⁻¹)) :=
    K.gFn (neg_lt_neg oT) oT
  obtain ⟨r, hr, adr⟩ := hcompact.isBounded.subset_ball_lt 0 (0 : cZ)
  have hA : 0 < M36.acJ g0 r := by
    simpa only [M36.aXq] using (M36.aRr g0) hr
  refine ⟨M36.acJ g0 r, hA, E, he, hD, hcenter, hmap, ?_⟩
  intro x hx
  rw [M36.bf2 g0 hA, M36.dTW]
  apply adr
  refine ⟨E.dD x, ?_, ?_⟩
  · have mJ := E.aa3 x hx
    rw [he] at mJ
    exact ⟨mem_univ _, mJ.2.1.le, mJ.2.2.le⟩
  · change N.patch.coordinate (E.dD x) = x
    rw [← hmap]
    exact (PoincareMT.d9.brh.aif E) hx
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.je
local notation "E" => cZ
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem xCK
    {X : Type u} [Qb X] [Qc E₃ X] [Qf (𝓡 3) ∞ X]
    (g : RiemannianMetric 3 X) (f : e8 → X)
    (lambda c : ℝ) (z : e8)
    (hf : Qq Ic (𝓡 3) f (ayO lambda c z))
    (v w : aiK z) :
    oP g (f ∘ ayO lambda c) z v w =
      awJ lambda c (oP g f) z v w := by
  have hA : Qq Ic Ic (ayO lambda c) z :=
    (eUV lambda c).contMDiffAt.mdifferentiableAt (by simp)
  have hchain := mfderiv_comp z hf hA
  simp only [oP, awJ, Function.comp_apply,
    hchain, ContinuousLinearMap.comp_apply, ivT]
theorem xCL
    {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6} {A : ℝ}
    {S : anL F.n5} {eta : ℝ}
    {J : Set ℝ} {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (hh : 0 < F.parameters.h t) {g g' : RiemannianMetric 3 E}
    (N : d9 g) (N' : d9 g')
    (hsource : N.carrier ⊆ F.n5.metric.ball 0 A)
    (sigma : ℝ → ℝ) (lB : MapsTo sigma (Icc (-1 : ℝ) 0) J)
    (rho lambda c : ℝ) (aaY : lambda ∈ Ioo (0 : ℝ) 1)
    (hc : |c| < (1 - lambda) * N.epsilon⁻¹)
    (apV : N'.cO = N.cO ∘ ayO lambda c)
    (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 0) {z : e8}
    (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v w : aiK z) :
    cJ2 e initial comparison hh N' sigma lB rho 1 0 u z v w =
      cJ2 e initial comparison hh N sigma lB rho lambda c u z v w := by
  let phi := aXu e initial comparison (sigma u) (lB hu)
  let q := (F.parameters.h t)⁻¹ ^ 2
  let metric := aEY (F.metric (t + sigma u / q)) q
    (sq_pos_of_pos (inv_pos.mpr hh))
  have mJ := dE2 N.epsilon_pos aaY hc
    ⟨hz.1.le, hz.2.le⟩
  have hzN : N.cO (ayO lambda c z) ∈ N.carrier :=
    N.a4z mJ
  have jw : N.cO (ayO lambda c z) ∈ phi.source := by
    rw [ddz]
    exact hsource hzN
  have hNd := (N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show ayO lambda c z ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from
        ⟨mem_univ _, mJ⟩))).mdifferentiableAt (by simp)
  have xCM := (phi.contMDiffOn_toFun.contMDiffAt
    (phi.open_source.mem_nhds jw)).mdifferentiableAt (by simp)
  have dyZ : Qq Ic (𝓡 3) (phi ∘ N.cO)
      (ayO lambda c z) := xCM.comp _ hNd
  have hunit (T : abl) : awJ 1 0 T = T := by
    have hA (p : e8) : ayO 1 0 p = p := by
      ext <;> simp [ayO]
    have hL (a : n6) : bDr 1 a = a := by
      ext <;> simp [bDr]
    funext p a b
    simp only [awJ, hL]
    exact congrArg (fun y : e8 => T y a b) (hA p)
  simp only [cJ2, dif_pos hu, hunit, apV]
  change rho * oP metric
      ((phi ∘ N.cO) ∘ ayO lambda c) z v w =
    rho * awJ lambda c
      (oP metric (phi ∘ N.cO)) z v w
  exact congrArg (rho * ·)
    (xCK metric (phi ∘ N.cO) lambda c z dyZ v w)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.je
open Proofs.je Proofs.wI
local notation "E" => cZ
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
  [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6} {A : ℝ}
  {S : anL F.n5} {eta : ℝ}
  {J : Set ℝ} {U : Set (F.slice t).carrier}
  (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
  (initial : asT F t hT i A)
  (comparison : atT F S A eta e initial.chart)
  (hh : 0 < F.parameters.h t) {g : RiemannianMetric 3 E} (N : d9 g)
  (hsource : N.carrier ⊆ F.n5.metric.ball 0 A)
  (s : ℝ) (hs : s ∈ J) (Q : ℝ) (hQ : 0 < Q)
  (lB : MapsTo (fun u : ℝ => s + u / ((F.parameters.h t) ^ 2 * Q))
    (Icc (-1 : ℝ) 0) J)
omit [Nonempty (F.slice t).carrier] in
include hh hQ in
private theorem lZR (u : ℝ) :
    (t + s / ((F.parameters.h t)⁻¹ ^ 2)) + u / Q =
      t + (s + u / ((F.parameters.h t) ^ 2 * Q)) / ((F.parameters.h t)⁻¹ ^ 2) := by
  field_simp [hh.ne', hQ.ne']
  ring
noncomputable def jUn :
    rJ F (F.slice (t + s / ((F.parameters.h t)⁻¹ ^ 2)))
      (t + s / ((F.parameters.h t)⁻¹ ^ 2)) Q (Ioc (-1 : ℝ) 0)
      (aXu e initial comparison s hs '' N.carrier) := by
  let rho := (F.parameters.h t) ^ 2 * Q
  have jD : 0 < rho := mul_pos (sq_pos_of_pos hh) hQ
  let sigma := fun u : ℝ => s + u / rho
  have hmem : MapsTo sigma (Ioc (-1 : ℝ) 0) J :=
    fun _ hu => lB (Ioc_subset_Icc_self hu)
  have hmono : StrictMonoOn sigma (Ioc (-1 : ℝ) 0) :=
    fun _ _ _ _ huv => add_lt_add_right ((div_lt_div_iff_of_pos_right jD).mpr huv) s
  have ht : ∀ u ∈ Ioc (-1 : ℝ) 0,
      (t + s / ((F.parameters.h t)⁻¹ ^ 2)) + u / Q =
        t + sigma u / ((F.parameters.h t)⁻¹ ^ 2) :=
    fun u _ => lZR hh s Q hQ u
  let raw := bm9 e hQ ordConnected_Ioc sigma hmem hmono ht
  have hU : IsOpen U := comparison.choose_spec.2.2.2.1 ▸
    (aVT initial).open_target
  let D := rH.aWD e hU s hs
  let V := aXu e initial comparison s hs '' N.carrier
  have hV : V ⊆ D.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem (e.forward s hs)
      (comparison.choose_spec.2.2.2.1 ▸ mem_image_of_mem initial.chart (hsource hx))
  have hmaps : MapsTo D.symm V U := fun _ hx => D.map_target (hV hx)
  exact eU0 raw D.symm V hV hmaps
theorem xFH
    (hzero : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0)
    (x : (F.slice (t + s / ((F.parameters.h t)⁻¹ ^ 2))).carrier)
    (hx : x ∈ aXu e initial comparison s hs '' N.carrier) :
    HEq ((jUn e initial comparison hh N hsource s hs Q hQ lB).forward
      0 hzero x) x := by
  let rho := (F.parameters.h t) ^ 2 * Q
  have jD : 0 < rho := mul_pos (sq_pos_of_pos hh) hQ
  let sigma := fun u : ℝ => s + u / rho
  have hmem : MapsTo sigma (Ioc (-1 : ℝ) 0) J :=
    fun _ hu => lB (Ioc_subset_Icc_self hu)
  have hmono : StrictMonoOn sigma (Ioc (-1 : ℝ) 0) :=
    fun _ _ _ _ huv => add_lt_add_right ((div_lt_div_iff_of_pos_right jD).mpr huv) s
  have ht : ∀ u ∈ Ioc (-1 : ℝ) 0,
      (t + s / ((F.parameters.h t)⁻¹ ^ 2)) + u / Q =
        t + sigma u / ((F.parameters.h t)⁻¹ ^ 2) :=
    fun u _ => lZR hh s Q hQ u
  have hU : IsOpen U := comparison.choose_spec.2.2.2.1 ▸
    (aVT initial).open_target
  let D := rH.aWD e hU s hs
  have hxD : x ∈ D.target := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact mem_image_of_mem (e.forward s hs)
      (comparison.choose_spec.2.2.2.1 ▸ mem_image_of_mem initial.chart (hsource hy))
  have he := bo7 e hQ ordConnected_Ioc sigma hmem hmono ht
    0 hzero (D.symm x)
  have aap : ∀ u (hu : u ∈ J), u = s →
      HEq (e.forward u hu (D.symm x)) (e.forward s hs (D.symm x)) := by
    intro u hu hus
    subst u
    rfl
  exact he.trans ((aap _ _ (by simp only [sigma, zero_div, add_zero])).trans
    (heq_of_eq (D.right_inv hxD)))
theorem xFI
    (u : ℝ) (hu : u ∈ Ioc (-1 : ℝ) 0) {z : e8}
    (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v w : aiK z) :
    azP
        (jUn e initial comparison hh N hsource s hs Q hQ lB)
        (aXu e initial comparison s hs ∘ N.cO) u z v w =
      cJ2 e initial comparison hh N
        (fun u : ℝ => s + u / ((F.parameters.h t) ^ 2 * Q)) lB
        ((F.parameters.h t) ^ 2 * Q) 1 0 u z v w := by
  let rho := (F.parameters.h t) ^ 2 * Q
  have jD : 0 < rho := mul_pos (sq_pos_of_pos hh) hQ
  let sigma := fun u : ℝ => s + u / rho
  have hmem : MapsTo sigma (Ioc (-1 : ℝ) 0) J :=
    fun _ hu => lB (Ioc_subset_Icc_self hu)
  have hmono : StrictMonoOn sigma (Ioc (-1 : ℝ) 0) :=
    fun _ _ _ _ huv => add_lt_add_right ((div_lt_div_iff_of_pos_right jD).mpr huv) s
  have ht : ∀ u ∈ Ioc (-1 : ℝ) 0,
      (t + s / ((F.parameters.h t)⁻¹ ^ 2)) + u / Q =
        t + sigma u / ((F.parameters.h t)⁻¹ ^ 2) :=
    fun u _ => lZR hh s Q hQ u
  let raw := bm9 e hQ ordConnected_Ioc sigma hmem hmono ht
  have hU : IsOpen U := comparison.choose_spec.2.2.2.1 ▸
    (aVT initial).open_target
  let D := rH.aWD e hU s hs
  let V := aXu e initial comparison s hs '' N.carrier
  have hV : V ⊆ D.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem (e.forward s hs)
      (comparison.choose_spec.2.2.2.1 ▸ mem_image_of_mem initial.chart (hsource hx))
  have hmaps : MapsTo D.symm V U := fun _ hx => D.map_target (hV hx)
  let P := initial.chart ∘ N.cO
  have hzN : N.cO z ∈ N.carrier := N.a4z hz
  have fnk := hsource hzN
  have hpoint : P z ∈ U := comparison.choose_spec.2.2.2.1 ▸
    mem_image_of_mem initial.chart fnk
  have hNd := (N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
  have hId := (initial.a4n.contMDiffAt
    ((aVT initial).open_source.mem_nhds fnk)).mdifferentiableAt
      (by simp)
  have hPd : Qq Ic (𝓡 3) P z := hId.comp z hNd
  have hDd := (D.contMDiffOn_toFun.contMDiffAt (hU.mem_nhds hpoint)).mdifferentiableAt
    (by simp)
  have hchain := mfderiv_comp z hDd hPd
  have hxV : D (P z) ∈ V := mem_image_of_mem _ hzN
  have kGw := pHY raw D V hV hmaps hU u hu
    hpoint hxV (mfderiv Ic (𝓡 3) P z v) (mfderiv Ic (𝓡 3) P z w)
  have pKY := eUY e hQ ordConnected_Ioc sigma hmem hmono ht
    u hu (P z) (mfderiv Ic (𝓡 3) P z v) (mfderiv Ic (𝓡 3) P z w)
  have hratio : Q / ((F.parameters.h t)⁻¹ ^ 2) = rho := by
    dsimp only [rho]
    field_simp [hh.ne']
  rw [hratio] at pKY
  have hleft : azP
      (jUn e initial comparison hh N hsource s hs Q hQ lB)
      (aXu e initial comparison s hs ∘ N.cO) u z v w =
      raw.abL u hu (P z) (mfderiv Ic (𝓡 3) P z v)
        (mfderiv Ic (𝓡 3) P z w) := by
    change azP (eU0 raw D.symm V hV hmaps)
      (D ∘ P) u z v w = _
    simp only [azP, dif_pos hu, Function.comp_apply,
      hchain, ContinuousLinearMap.comp_apply]
    exact kGw
  rw [hleft, pKY]
  have aFd := ((e.aa6 (sigma u) (hmem hu)).contMDiffAt
    (hU.mem_nhds hpoint)).mdifferentiableAt (by simp)
  have xFJ := mfderiv_comp z aFd hPd
  have hunit (T : abl) : awJ 1 0 T = T := by
    have hA (p : e8) : ayO 1 0 p = p := by
      ext <;> simp [ayO]
    have hL (a : n6) : bDr 1 a = a := by
      ext <;> simp [bDr]
    funext p a b
    simp only [awJ, hL]
    exact congrArg (fun y : e8 => T y a b) (hA p)
  simp only [cJ2, dif_pos (Ioc_subset_Icc_self hu), hunit]
  change rho * (((F.parameters.h t)⁻¹ ^ 2) *
      (F.metric (t + sigma u / ((F.parameters.h t)⁻¹ ^ 2))).inner
        (e.forward (sigma u) (hmem hu) (P z))
        (mfderiv (𝓡 3) (𝓡 3) (e.forward (sigma u) (hmem hu)) (P z)
          (mfderiv Ic (𝓡 3) P z v))
        (mfderiv (𝓡 3) (𝓡 3) (e.forward (sigma u) (hmem hu)) (P z)
          (mfderiv Ic (𝓡 3) P z w))) =
    rho * (((F.parameters.h t)⁻¹ ^ 2) *
      (F.metric (t + sigma u / ((F.parameters.h t)⁻¹ ^ 2))).inner
        ((e.forward (sigma u) (hmem hu) ∘ P) z)
        (mfderiv Ic (𝓡 3) (e.forward (sigma u) (hmem hu) ∘ P) z v)
        (mfderiv Ic (𝓡 3) (e.forward (sigma u) (hmem hu) ∘ P) z w))
  rw [xFJ]
  rfl
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.je nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem xHj {f k g : V → ℝ} {x : V}
    (hf : Qw ℝ ∞ f x) (hk : Qw ℝ ∞ k x)
    (hg : Qw ℝ ∞ g x) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => f y - g y) x‖ ≤
      ‖iteratedFDeriv ℝ j (fun y => f y - k y) x‖ +
        ‖iteratedFDeriv ℝ j (fun y => k y - g y) x‖ := by
  change ‖iteratedFDeriv ℝ j (f - g) x‖ ≤
    ‖iteratedFDeriv ℝ j (f - k) x‖ + ‖iteratedFDeriv ℝ j (k - g) x‖
  rw [iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast le_top))
      (hg.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast le_top))
      (hk.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_sub_apply (hk.of_le (by exact_mod_cast le_top))
      (hg.of_le (by exact_mod_cast le_top))]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _
theorem xFX
    {g0 : k5} (standard : agj g0)
    {theta A v gamma : ℝ} (lX : theta < 1) (hA : 0 < A) (jUj : v ≤ theta)
    {z : cZ}
    (N : a6W standard.atlas standard.flow v gamma z
      (Ioc (-(1 + gamma)) 0))
    (E : d9 (standard.flow.metric v)) (hge : gamma ≤ E.epsilon)
    (hmap : E.cO = N.patch.coordinate)
    (hsource : E.carrier ⊆ g0.metric.ball 0 A) :
    ∃ lambda adu delta : ℝ,
      lambda ∈ Ioo (0 : ℝ) 1 ∧ 0 < adu ∧ 0 < delta ∧
      (∀ s rho c : ℝ, |s - v| < delta →
        |rho - (standard.flow.connection v).aF z| < delta → |c| < delta →
        0 < rho ∧ |c| < (1 - lambda) * E.epsilon⁻¹ ∧
        aiP E.epsilon (Icc (-1 : ℝ) 0)
          (fun u p a b => rho * awJ lambda c
            (oP (standard.flow.metric (s + u / rho)) E.cO)
            p a b)) ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5), HEq S standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      ∀ (comparison : atT F S A eta e initial.chart)
        (hh : 0 < F.parameters.h t) (s rho c : ℝ), s ≤ theta →
      Icc 0 s ⊆ J → |s - v| < delta →
      |rho - (standard.flow.connection v).aF z| < delta → |c| < delta →
      ∃ lB : MapsTo (fun u : ℝ => s + u / rho) (Icc (-1 : ℝ) 0) J,
        aiP E.epsilon (Icc (-1 : ℝ) 0)
          (cJ2 e initial comparison hh E
            (fun u : ℝ => s + u / rho) lB rho lambda c) := by
  let q := (standard.flow.connection v).aF z
  have hq : 0 < q := N.ahx
  obtain ⟨lambda, aaY, hbase, oq⟩ :=
    xzV standard N (jUj.trans_lt lX) E hge hmap
  let D : ℝ → abl := fun u p a b => q *
    awJ lambda 0
      (oP (standard.flow.metric (v + u / q)) E.cO) p a b
  obtain ⟨kappa, aaS, acg⟩ :=
    xGd E.epsilon_pos D hbase
  obtain ⟨iwH, lY3, pLt⟩ := oq (kappa / 2) (half_pos aaS)
  obtain ⟨fX1, exk, lZT⟩ := pKD hq
    (lYu N) zero_lt_one
  let L := q + 1
  have hL : 0 < L := by dsimp only [L]; linarith only [hq]
  let m := Nat.floor E.epsilon⁻¹
  obtain ⟨C, hC, aar⟩ := pJH
    standard lX hA hL E hsource m le_rfl
  let adu := min (1 / ((m : ℝ) + 1)) (kappa / (2 * C))
  have aqQ : 0 < adu := lt_min (by positivity) (div_pos aaS (by positivity))
  let delta := min (min iwH fX1) 1
  have hdelta : 0 < delta := lt_min (lt_min lY3 exk) zero_lt_one
  have hdM : delta ≤ iwH := (min_le_left _ _).trans (min_le_left _ _)
  have hdC : delta ≤ fX1 := (min_le_left _ _).trans (min_le_right _ _)
  have hd1 : delta ≤ 1 := min_le_right _ _
  let model (s rho c : ℝ) : ℝ → abl := fun u p a b =>
    rho * awJ lambda c
      (oP (standard.flow.metric (s + u / rho)) E.cO) p a b
  have pLu (s rho c : ℝ)
      (hc : |c| < (1 - lambda) * E.epsilon⁻¹) (u : ℝ) :
      akJ E.epsilon (model s rho c u) := by
    let B : e8 → V →L[ℝ] V →L[ℝ] ℝ := fun p =>
      let T : E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
        (standard.flow.metric (s + u / rho)).inner (E.cO p)
      let J := mfderiv Ic (𝓡 3) E.cO p
      T.bilinearComp J J
    have hB : akJ E.epsilon (fun p a b => B p a b) :=
      b2g
        (standard.flow.metric (s + u / rho)) E.acz
    exact (jTO
      E.epsilon_pos aaY hc B hB).const_mul
  refine ⟨lambda, adu, delta, aaY, aqQ, hdelta, ?_, ?_⟩
  · intro s rho c hs jD hc
    obtain ⟨iwV, hshift, qO⟩ := pLt s rho c
      (hs.trans_le hdM) (jD.trans_le hdM) (hc.trans_le hdM)
    refine ⟨iwV, hshift, acg (model s rho c)
      (fun u _ => pLu s rho c hshift u) ?_⟩
    intro u hu p r hr j hj i l
    exact ((qO u hu).2 p r ⟨hr.1.le, hr.2.le⟩ j hj i l).le.trans
      (half_le_self aaS.le)
  · intro F z5 S hS t hT hn i J U e initial eta jh auU comparison hh
      s rho c hst hJ hs jD hc
    obtain ⟨iwV, hshift, qO⟩ := pLt s rho c
      (hs.trans_le hdM) (jD.trans_le hdM) (hc.trans_le hdM)
    obtain ⟨_, gH5⟩ := lZT s rho (hs.trans_le hdC) (jD.trans_le hdC)
    have lB : MapsTo (fun u : ℝ => s + u / rho) (Icc (-1 : ℝ) 0) J := by
      intro u hu
      exact hJ ⟨(gH5 u hu).1.1.le, (gH5 u hu).1.2⟩
    have lY0 : rho ≤ L := by
      have h := (abs_lt.mp (jD.trans_le hd1)).2
      dsimp only [L]
      linarith only [h]
    have eVc : eta ≤ 1 / ((m : ℝ) + 1) := auU.trans (min_le_left _ _)
    have ad7 : C * eta ≤ kappa / 2 := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp
        (auU.trans (min_le_right _ _))
      nlinarith only [h]
    have zL := aar F z5 S hS t hT hn i J U e initial eta jh eVc
      comparison hh
    cases z5
    cases hS
    let B := cJ2 e initial comparison hh E
      (fun u : ℝ => s + u / rho) lB rho lambda c
    have aHj := xEp e initial comparison hh E
      (fun u : ℝ => s + u / rho) lB rho lambda c hsource aaY hshift
    have yJ := xEq e initial comparison hh E
      (fun u : ℝ => s + u / rho) lB rho lambda c hsource aaY hshift m (C * eta)
      (fun u hu => zL (s + u / rho) (lB hu)
        ((gH5 u hu).1.2.trans hst) rho iwV lY0)
    refine ⟨lB, acg B aHj ?_⟩
    intro u hu p r hr j hj i l
    have hpoint : (0, r) ∈ (chartAt E₂ p).target ×ˢ
        Ioo (-E.epsilon⁻¹) E.epsilon⁻¹ := by
      refine ⟨?_, hr⟩
      rw [bfL]
      trivial
    have hnhds := ((chartAt E₂ p).open_target.prod isOpen_Ioo).mem_nhds hpoint
    have hf := (aHj u hu p i l).contDiffAt hnhds
    have hk := (pLu s rho c hshift u p i l).contDiffAt hnhds
    have hg := (hbase.1 u hu p i l).contDiffAt hnhds
    have adp := xHj hf hk hg j
    have he1 := yJ u hu p r ⟨hr.1.le, hr.2.le⟩ j hj i l
    have he2 := (qO u hu).2 p r ⟨hr.1.le, hr.2.le⟩ j hj i l
    exact adp.trans (add_le_add (he1.trans ad7) he2.le |>.trans
      (by linarith only [aaS]))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
variable {F : kW.{u}} {W : al9 F}
  (H : apc W) {base : ℝ} (ht : base ∈ H.generalized.interval)
theorem pKG
    (hT : base ∈ F.lG) [Nonempty (F.slice base).carrier]
    (z : (F.slice base).carrier)
    (hz : z ∉ range (H.history.forward base ht)) :
    ∃ i : Fin (F.event base hT).w6, z ∈ ((F.event base hT).caps i).carrier := by
  classical
  let E := F.event base hT
  let K : Set (F.slice base).carrier := ⋃ i : Fin E.w6, (E.caps i).carrier
  have hK : IsClosed K := isClosed_iUnion_of_finite (fun i => (E.caps i).cBG.isClosed)
  have hret : Kᶜ ⊆ interior E.at5 := by
    apply hK.isOpen_compl.subset_interior_iff.mpr
    intro y hy
    have hcover : y ∈ E.at5 ∪ K := by
      change y ∈ E.at5 ∪ ⋃ i, (E.caps i).carrier
      rw [E.b13]
      exact mem_univ y
    exact hcover.resolve_right hy
  have hcap : z ∈ K := by
    by_contra hnot
    apply hz
    rw [H.b2n]
    intro hT'
    exact hret hnot
  exact mem_iUnion.mp hcap
theorem xEA
    {Q A D : ℝ} (hQ : 0 < Q)
    (x : (H.generalized.slice base).carrier)
    (jg : H.generalized.scalar ⟨base, x⟩ = Q)
    (aWf : esL H.generalized A D base x)
    (hT : base ∈ F.lG) [Nonempty (F.slice base).carrier]
    (i : Fin (F.event base hT).w6) (y : (F.slice base).carrier)
    (hy : y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q))
    (bqO : y ∈ ((F.event base hT).caps i).carrier) :
    ∃ j : Fin (F.event base hT).w6, ∃ z : (F.slice base).carrier,
      z ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) ∧
      z ∈ ((F.event base hT).caps j).carrier ∧
      (F.connection base).aF z ≤ D * Q := by
  classical
  obtain ⟨gamma, hzero, hone, kN, uj, hball⟩ :=
    (F.metric base).cY5 (H.history.forward base ht x) y hy
  let V := range (H.history.forward base ht)
  have hV : IsOpen V := (H.history.az5 base ht).isOpen_range
  by_cases alI : MapsTo gamma (Icc (0 : ℝ) 1) V
  · refine ⟨i, y, hy, bqO, ?_⟩
    have hbound := pJ1 H ht hQ x jg aWf
      kN hzero uj (show (1 : ℝ) ∈ Icc 0 1 by norm_num) alI
    simpa only [hone] using hbound
  · obtain ⟨b, hb, lZA⟩ : ∃ b ∈ Icc (0 : ℝ) 1, gamma b ∉ V := by
      by_contra hnot
      apply alI
      intro b hb
      by_contra lZA
      exact hnot ⟨b, hb, lZA⟩
    obtain ⟨t, ht', cW, aeP⟩ :=
      (kN.continuousOn.mono (Icc_subset_Icc le_rfl hb.2)).ir4
        hb.1 hV (by rw [hzero]; exact mem_range_self x) lZA
    have biM : t ∈ Icc (0 : ℝ) 1 := ⟨ht'.1.le, ht'.2.trans hb.2⟩
    have xEB : gamma t ∉ V := by
      simpa only [hV.interior_eq] using cW.2
    obtain ⟨j, hj⟩ := pKG H ht hT (gamma t) xEB
    refine ⟨j, gamma t, hball biM, hj, ?_⟩
    have xEC : (fun s => (F.connection base).aF (gamma s)) ''
        Ico (0 : ℝ) t ⊆ Iic (D * Q) := by
      rintro _ ⟨s, hs, rfl⟩
      apply pJ1 H ht hQ x jg aWf
        kN hzero uj ⟨hs.1, hs.2.le.trans biM.2⟩
      intro v hv
      exact aeP v ⟨hv.1, hv.2.trans_lt hs.2⟩
    have afe : ContinuousWithinAt
        (fun s => (F.connection base).aF (gamma s)) (Ico (0 : ℝ) t) t :=
      (((nD.atH (F.connection base)).continuous.comp_continuousOn
        kN.continuousOn) t biM).mono
          (fun s hs => ⟨hs.1, hs.2.le.trans biM.2⟩)
    have fMf : t ∈ closure (Ico (0 : ℝ) t) := by
      rw [closure_Ico ht'.1.ne]
      exact ⟨ht'.1.le, le_rfl⟩
    exact closure_minimal xEC isClosed_Iic
      (afe.mem_closure_image fMf)
theorem xyI
    (S : afB.{u}) {epsilon C A : ℝ}
    (hepsilon : 0 < epsilon) (b50 : epsilon ≤ S.aiz.bwf)
    (hC : 0 < C) (hA : 0 ≤ A) :
    ∃ D0 D : ℝ, 0 < D0 ∧ 0 < D ∧
      ∀ (F : kW.{u}) (W : al9 F)
        (H : apc W) {base Q r : ℝ}
        (ht : base ∈ H.generalized.interval), 0 < base → 0 < Q →
      F.parameters.epsilon = epsilon → F.parameters.C = C →
      ai7 F → apl F (Ico 0 base) r →
      r⁻¹ ^ 2 ≤ Q → ∀ x : (H.generalized.slice base).carrier,
      H.generalized.scalar ⟨base, x⟩ = Q → D0 ≤ Q →
      ∀ (hT : base ∈ F.lG), ∀ [Nonempty (F.slice base).carrier],
      ∀ (i : Fin (F.event base hT).w6) (y : (F.slice base).carrier),
      y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) →
      y ∈ ((F.event base hT).caps i).carrier →
      ∃ j : Fin (F.event base hT).w6, ∃ z : (F.slice base).carrier,
        z ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) ∧
        z ∈ ((F.event base hT).caps j).carrier ∧
        (F.connection base).aF z ≤ D * Q := by
  obtain ⟨D0, D, hD0, hD, estimate⟩ :=
    lVv S epsilon hepsilon b50 C hC A hA
  refine ⟨D0, D, hD0, hD, ?_⟩
  intro F W H base Q r ht hbase hQ he aLJ ab5 aya ap3 x jg
    abo hT hn i y hy bqO
  apply xEA H ht hQ x jg
    (hT := hT) (i := i) (y := y) (hy := hy) (bqO := bqO)
  apply estimate F W H (fun s hs => ab5 s (W.afN hs)) base ht hbase x
    (by simpa only [jg] using abo)
  intro s hs hsb _hregular z hz
  have b1n : Q ≤ (F.connection s).aF z := by
    rw [jg] at hz
    linarith only [hz, hQ]
  have hc := aya s ⟨F.ao7 (W.afN hs), hsb⟩
    (W.afN hs) z (ap3.trans b1n)
  simpa only [he, aLJ] using hc
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem pKZ
    (P : aBn.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C) {A : ℝ} (hA : 0 ≤ A) :
    ∃ Q0 tau K : ℝ, 0 < Q0 ∧ 0 < tau ∧ tau ≤ 1 ∧ 0 < K ∧
      ∀ (p : afC S.constants) (F : kW.{u})
        (O : adG F),
      F.n5 = S.setup.n5 → F.aj5 = S.constants →
      F.parameters.epsilon = S.setup.epsilon → F.parameters.C = S.setup.C →
      ∀ (W : al9 F) (H : apc W)
        {base Q r a : ℝ} (ht : base ∈ H.generalized.interval),
      base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → r⁻¹ ^ 2 ≤ Q →
      ai7 F →
      apl F (abg O ∩ Iio base) r →
      (∀ t ∈ abg O ∩ Ico (wO (p.i - 1)) O.H,
        F.parameters.delta t ≤ B.delta S.setup.n5 S.constants) →
      a ∈ Ico (-tau) 0 → ∀ x : (H.generalized.slice base).carrier,
      H.generalized.scalar ⟨base, x⟩ = Q →
      ∀ e : rJ F (F.slice base) base Q (Icc a 0)
        ((F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q)),
      (∀ hs y,
        y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) →
          HEq (e.forward 0 hs y) y) →
      ∀ s (hs : s ∈ Icc a 0),
        ∀ y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q),
          (F.connection (base + s / Q)).aF (e.forward s hs y) ≤ K * Q ∧
          |(F.connection (base + s / Q)).iQ (e.forward s hs y)| ≤ K * Q ∧
          ∀ v : Qh (𝓡 3) y,
            (F.metric base).inner y v v ≤
              2 * (F.metric (base + s / Q)).inner (e.forward s hs y)
                (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) y v)
                (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) y v) ∧
            (F.metric (base + s / Q)).inner (e.forward s hs y)
                (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) y v)
                (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) y v) ≤
              2 * (F.metric base).inner y v v := by
  obtain ⟨gH9, aGF, K0, flV, bSO, cnl, hK0, hscalar⟩ :=
    xB0 S B hA
  let K := 13 * max K0 1
  let tau := min aGF (12 * K)⁻¹
  let Q0 := max gH9 (bP8 K0 1)
  have hK : 0 < K := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_right _ _))
  have b9V : K0 ≤ K := by
    have hm : 0 ≤ max K0 1 := le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right _ _)
    dsimp only [K]
    linarith only [le_max_left K0 1, hm]
  refine ⟨Q0, tau, K, flV.trans_le (le_max_left _ _),
    lt_min bSO (inv_pos.mpr (mul_pos (by norm_num) hK)),
    (min_le_left _ _).trans cnl, hK, ?_⟩
  intro p F O awR aPY he hC W H base Q r a ht hBase aAE aCi
    awX auz aGp ha x jg e agZ
  let P44 : aqZ.{u} := ⟨P.m04, P.m13.a4h⟩
  have hQ := e.iO
  have ha0 : a ∈ Ico (-aGF) 0 :=
    ⟨(neg_le_neg (min_le_left aGF (12 * K)⁻¹)).trans ha.1, ha.2⟩
  have hR := hscalar p P44 F O awR aPY he hC W H ht hBase
    ((le_max_left _ _).trans aAE) aCi awX auz aGp ha0 x jg e agZ
  have hRm (s : ℝ) (hs : s ∈ Icc a 0)
      (y : (F.slice base).carrier)
      (hy : y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q)) :
      |(F.connection (base + s / Q)).iQ (e.forward s hs y)| ≤ K * Q :=
    (gHW P
      (awX _ (e.afN (mem_image_of_mem _ hs))) hK0.le zero_lt_one
      ((le_max_right _ _).trans aAE) (mem_univ _) (hR s hs y hy)).1
  have tO : 6 * K * (-a) ≤ 1 / 2 := by
    have htime : -a ≤ (12 * K)⁻¹ :=
      (show -a ≤ tau by linarith only [ha.1]).trans (min_le_right _ _)
    calc
      _ ≤ (6 * K) * (12 * K)⁻¹ :=
        mul_le_mul_of_nonneg_left htime (mul_nonneg (by norm_num) hK.le)
      _ = 1 / 2 := by field_simp [hK.ne']; ring
  have d7 := pGL P44 awX e
    (M04.bcl _ _ _) ha.2.le hK.le agZ
    (fun s hs y hy => (le_abs_self _).trans (hRm s hs y hy)) tO
  intro s hs y hy
  exact ⟨(hR s hs y hy).trans (mul_le_mul_of_nonneg_right b9V hQ.le),
    hRm s hs y hy, d7 s hs y hy⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.Proofs.je
open PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
private theorem lXx {a b c gamma : ℝ}
    (ha : |a| ≤ gamma) (hb : |b| ≤ gamma) (hc : |c| ≤ gamma) :
    |a + b - c| ≤ 3 * gamma := by
  calc
    _ ≤ |a + b| + |c| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (a + b) (-c)
    _ ≤ (|a| + |b|) + |c| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by linarith
theorem pFy {g0 g1 : RiemannianMetric 3 E}
    (D0 : aO g0) (D1 : aO g1) (x : E) (e : E ≃L[ℝ] E)
    (he : ∀ v w : E, g0.inner x (e v) (e w) = inner ℝ v w)
    {gamma : ℝ} (_hgamma : 0 ≤ gamma) (cQ : gamma ≤ 1 / 2)
    (aYE : g0.acp (fun y (v : Fin 2 → Qh (𝓡 3) y) =>
      g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)) x ≤ gamma)
    (bIo : g0.acp (D0.j7
      (fun y (v : Fin 2 → Qh (𝓡 3) y) =>
        g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1))) x ≤ gamma)
    (i j k : Fin 3) :
    |inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) (e.symm
      (D1.aeZ (e (EuclideanSpace.basisFun (Fin 3) ℝ j))
          (e (EuclideanSpace.basisFun (Fin 3) ℝ k)) x -
        D0.aeZ (e (EuclideanSpace.basisFun (Fin 3) ℝ j))
          (e (EuclideanSpace.basisFun (Fin 3) ℝ k)) x))| ≤ 9 * gamma := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let H : r6 3 E 2 :=
    fun y v => g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)
  let H1 := D0.j7 H
  have hH : vX H := cCk g0 g1
  have hH1 := M04.aBA D0 hH
  have xO (a c d : Fin 3) : |H1 x ![e (b a), e (b c), e (b d)]| ≤ gamma :=
    gHo g0 x e he H1 hH1 bIo ![a, c, d]
  let S := fun l => H1 x ![e (b j), e (b k), e (b l)] +
    H1 x ![e (b k), e (b j), e (b l)] - H1 x ![e (b l), e (b j), e (b k)]
  have hS (l : Fin 3) : |S l| ≤ 3 * gamma :=
    lXx (xO j k l) (xO k j l) (xO l j k)
  have hA := (lXy x e he cQ aYE).2
  rw [lXz D0 D1 e x]
  change |(1 / 2 : ℝ) * ∑ l, M04.aXd g1 x e.toContinuousLinearMap i l * S l| ≤ _
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ l : Fin 3,
        |M04.aXd g1 x e.toContinuousLinearMap i l * S l| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑ _l : Fin 3, 2 * (3 * gamma) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul]
      exact mul_le_mul (hA i l) (hS l) (abs_nonneg _) (by norm_num)
    _ = _ := by simp; ring
theorem pFz {g0 g1 : RiemannianMetric 3 E}
    (D0 : aO g0) (D1 : aO g1) (x : E) (e : E ≃L[ℝ] E)
    (he : ∀ v w : E, g0.inner x (e v) (e w) = inner ℝ v w)
    (hzero : ∀ u v : E, D0.aeZ u v x = 0)
    {gamma : ℝ} (kN : 0 ≤ gamma) (cQ : gamma ≤ 1 / 2)
    (aYE : g0.acp (fun y (v : Fin 2 → Qh (𝓡 3) y) =>
      g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)) x ≤ gamma)
    (bIo : g0.acp (D0.j7
      (fun y (v : Fin 2 → Qh (𝓡 3) y) =>
        g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1))) x ≤ gamma)
    (dUG : g0.acp (D0.j7 (D0.j7
      (fun y (v : Fin 2 → Qh (𝓡 3) y) =>
        g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)))) x ≤ gamma)
    (i j k l : Fin 3) :
    |inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) (e.symm
      (fderiv ℝ (fun y =>
        D1.aeZ (e (EuclideanSpace.basisFun (Fin 3) ℝ j))
            (e (EuclideanSpace.basisFun (Fin 3) ℝ k)) y -
          D0.aeZ (e (EuclideanSpace.basisFun (Fin 3) ℝ j))
            (e (EuclideanSpace.basisFun (Fin 3) ℝ k)) y) x
        (e (EuclideanSpace.basisFun (Fin 3) ℝ l))))| ≤ 9 * gamma + 162 * gamma ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let H : r6 3 E 2 :=
    fun y v => g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)
  let H1 := D0.j7 H
  let H2 := D0.j7 H1
  have hH : vX H := cCk g0 g1
  have hH1 := M04.aBA D0 hH
  have hH2 := M04.aBA D0 hH1
  have hc1 (a c d : Fin 3) : |H1 x ![e (b a), e (b c), e (b d)]| ≤ gamma :=
    gHo g0 x e he H1 hH1 bIo ![a, c, d]
  have hc2 (a c d f : Fin 3) :
      |H2 x ![e (b a), e (b c), e (b d), e (b f)]| ≤ gamma :=
    gHo g0 x e he H2 hH2 dUG ![a, c, d, f]
  let S := fun m => H1 x ![e (b j), e (b k), e (b m)] +
    H1 x ![e (b k), e (b j), e (b m)] - H1 x ![e (b m), e (b j), e (b k)]
  let T := fun m => H2 x ![e (b l), e (b j), e (b k), e (b m)] +
    H2 x ![e (b l), e (b k), e (b j), e (b m)] -
      H2 x ![e (b l), e (b m), e (b j), e (b k)]
  have hS (m : Fin 3) : |S m| ≤ 3 * gamma :=
    lXx (hc1 j k m) (hc1 k j m) (hc1 m j k)
  have hT (m : Fin 3) : |T m| ≤ 3 * gamma :=
    lXx (hc2 l j k m) (hc2 l k j m) (hc2 l m j k)
  let A := fun m => M04.aXd g1 x e.toContinuousLinearMap i m
  let dA := fun m => fderiv ℝ
    (fun y => M04.aXd g1 y e.toContinuousLinearMap i m) x (e (b l))
  have hA (m : Fin 3) : |A m| ≤ 2 :=
    (lXy x e he cQ aYE).2 i m
  have hdA (m : Fin 3) : |dA m| ≤ 36 * gamma :=
    xvl D0 x e he hzero kN cQ aYE bIo i m l
  rw [pHw D0 D1 e x hzero]
  change |(1 / 2 : ℝ) * ∑ m : Fin 3, (dA m * S m + A m * T m)| ≤ _
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ m : Fin 3, |dA m * S m + A m * T m| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑ _m : Fin 3, (36 * gamma * (3 * gamma) + 2 * (3 * gamma)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro m _
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (hdA m) (hS m) (abs_nonneg _) (by positivity))
        (mul_le_mul (hA m) (hT m) (abs_nonneg _) (by norm_num))
    _ = _ := by simp; ring
end PoincareMT.Proofs.je
end
