/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.SetTheory.Cardinal.Finite
import PoincareCore.Part112
import PoincareCore.Part113
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => EuclideanSpace
local notation:max "Qe" => TopologicalSpace
local notation:max "Qf" => IsCompact
local notation:max "Qg" => HasCompactSupport
local notation:max "Qh" => DecidableEq
local notation:max "Qi" => ContDiff
local notation:max "Qj" => Diffeomorph
local notation:max "Qk" => ContMDiffOn
local notation:max "Ql" => ContMDiff
local notation:max "Qm" => ContinuousOn
local notation:max "Qn" => ContractibleSpace
local notation:max "Qo" => ContDiffAt
local notation:max "Qp" => Continuous
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.q6
open ah8 abq
variable {P E : Type*}
  [Qa P] [Qc ℝ P]
  [Qa E] [Qc ℝ E]
theorem sO0
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {u : P → E}
    {G : P → E →L[ℝ] E →L[ℝ] ℝ} {a : P → ℝ} {O : Set P} {p : P}
    (hO : IsOpen O) (hp : p ∈ O) (d e : P)
    (hu : ContDiffOn ℝ ∞ u O) (hG : ContDiffOn ℝ ∞ G O)
    (hΓ : ∀ q ∈ O, Qo ℝ ∞ Γ (u q))
    (lV : ∀ q ∈ O, ∀ v : P, ∀ b c : E,
      fderiv ℝ (fun r => G r b c) q v =
        G q (Γ (u q) (fderiv ℝ u q v) b) c +
          G q b (Γ (u q) (fderiv ℝ u q v) c))
    (bK2 : ∀ b c : E, G p b c = G p c b)
    (gm8 : ∀ v, 0 ≤ G p v v)
    (bHS : ∀ q ∈ O, ∀ b c, Γ (u q) b c = Γ (u q) c b)
    (ai3 : ∀ q ∈ O,
      aco Γ u (fun r => fderiv ℝ u r d) d q +
        aco Γ u (fun r => fderiv ℝ u r e) e q = 0)
    (hdd : ∀ q ∈ O, G q (fderiv ℝ u q d) (fderiv ℝ u q d) = a q)
    (hee : ∀ q ∈ O, G q (fderiv ℝ u q e) (fderiv ℝ u q e) = a q)
    (hde : ∀ q ∈ O, G q (fderiv ℝ u q d) (fderiv ℝ u q e) = 0)
    (ha : 0 < a p) :
    ((fderiv ℝ a p d) ^ 2 + (fderiv ℝ a p e) ^ 2) / a p -
      2 * G p (aWd Γ (u p) (fderiv ℝ u p d)
        (fderiv ℝ u p e) (fderiv ℝ u p e)) (fderiv ℝ u p d) ≤
      fderiv ℝ (fun q => fderiv ℝ a q d) p d +
        fderiv ℝ (fun q => fderiv ℝ a q e) p e := by
  have hub := hu.contDiffAt (hO.mem_nhds hp)
  have hdu (v : P) : Qo ℝ ∞ (fun q => fderiv ℝ u q v) p :=
    (hub.fderiv_right (by simp)).clm_apply contDiffAt_const
  have bl7 := d3N
    (hub.of_le (WithTop.coe_le_coe.mpr le_top)) (bHS p hp) d e
  have oR := sOB
    (Γ := dkg Γ u) d e
    ((hG.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp))
    ((hdu d).differentiableAt (by simp)) ((hdu e).differentiableAt (by simp))
    (lV p hp) bK2 gm8
    (Filter.Eventually.mono (hO.mem_nhds hp) fun q hq => hdd q hq)
    (Filter.Eventually.mono (hO.mem_nhds hp) fun q hq => hee q hq)
    (Filter.Eventually.mono (hO.mem_nhds hp) fun q hq => hde q hq) bl7 ha
  simp only [kMe] at oR
  have hb := sOZ hO hp d e hu hG hΓ lV
    bK2 bHS ai3 hdd
  have bgF : aWd Γ (u p) (fderiv ℝ u p e)
      (fderiv ℝ u p d) (fderiv ℝ u p e) =
      -aWd Γ (u p) (fderiv ℝ u p d)
        (fderiv ℝ u p e) (fderiv ℝ u p e) := by
    simp only [aWd]
    abel
  rw [bgF, map_neg, neg_apply] at hb
  linarith
variable [CompleteSpace E]
theorem sO1
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {u : P → E} {a : P → ℝ}
    {O : Set P} {V : Set E} {p : P}
    (hO : IsOpen O) (hV : IsOpen V) (hp : p ∈ O) (d e : P)
    (hu : ContDiffOn ℝ ∞ u O) (hB : ContDiffOn ℝ ∞ B V)
    (hmap : MapsTo u O V)
    (a8J : ∀ x ∈ V, ∀ b c, B x b c = B x c b)
    (hinv : ∀ x ∈ V, (B x).IsInvertible)
    (hnonneg : ∀ v, 0 ≤ B (u p) v v)
    (ai3 : ∀ q ∈ O,
      aco (aaZ B) u (fun r => fderiv ℝ u r d) d q +
        aco (aaZ B) u (fun r => fderiv ℝ u r e) e q = 0)
    (hdd : ∀ q ∈ O, B (u q) (fderiv ℝ u q d) (fderiv ℝ u q d) = a q)
    (hee : ∀ q ∈ O, B (u q) (fderiv ℝ u q e) (fderiv ℝ u q e) = a q)
    (hde : ∀ q ∈ O, B (u q) (fderiv ℝ u q d) (fderiv ℝ u q e) = 0)
    (ha : 0 < a p) :
    ((fderiv ℝ a p d) ^ 2 + (fderiv ℝ a p e) ^ 2) / a p -
      2 * B (u p) (be2 B (u p) (fderiv ℝ u p d)
        (fderiv ℝ u p e) (fderiv ℝ u p e)) (fderiv ℝ u p d) ≤
      fderiv ℝ (fun q => fderiv ℝ a q d) p d +
        fderiv ℝ (fun q => fderiv ℝ a q e) p e := by
  have hBq (q : P) (hq : q ∈ O) : Qo ℝ ∞ B (u q) :=
    hB.contDiffAt (hV.mem_nhds (hmap hq))
  have nU3 (q : P) (hq : q ∈ O) :
      ∀ᶠ x in 𝓝 (u q), ∀ b c, B x b c = B x c b :=
    Filter.Eventually.mono (hV.mem_nhds (hmap hq)) fun x hx => a8J x hx
  have hΓ (q : P) (hq : q ∈ O) : Qo ℝ ∞ (aaZ B) (u q) :=
    aOg (hBq q hq) (hinv _ (hmap hq))
  have lV (q : P) (hq : q ∈ O) (v : P) (b c : E) :
      fderiv ℝ (fun r => B (u r) b c) q v =
        B (u q) (aaZ B (u q) (fderiv ℝ u q v) b) c +
          B (u q) b (aaZ B (u q) (fderiv ℝ u q v) c) := by
    have hdB := (hBq q hq).differentiableAt (by simp)
    have hdu := (hu.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)
    have hd := ((hdB.hasFDerivAt.comp q hdu.hasFDerivAt).clm_apply
      (hasFDerivAt_const b q)).clm_apply (hasFDerivAt_const c q)
    dsimp only [Function.comp_def] at hd
    rw [hd.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add]
    exact djO hdB (hinv _ (hmap hq)) (nU3 q hq) b c _
  rw [dxM ((hΓ p hp).differentiableAt (by simp))]
  exact sO0 hO hp d e hu (hB.comp hu hmap) hΓ lV
    (a8J _ (hmap hp)) hnonneg
    (fun q hq => cqW ((hBq q hq).differentiableAt (by simp))
      (nU3 q hq)) ai3 hdd hee hde ha
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qd ℝ (Fin n))}
lemma cOA (D : aO g)
    {f : Qd ℝ (Fin n) → ℝ} {x : Qd ℝ (Fin n)}
    (hf : Qo ℝ ∞ f x) (v w : Qd ℝ (Fin n)) :
    D.k8 f x v w = fderiv ℝ (fderiv ℝ f) x v w -
      fderiv ℝ f x (abq.aaZ g.jd x v w) := by
  have hfm : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x :=
    contMDiffAt_iff_contDiffAt.mpr hf
  have hw : MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (fun y : Qd ℝ (Fin n) ↦ Bundle.TotalSpace.mk'
        (Qd ℝ (Fin n)) y (E := TangentSpace (𝓡 n)) w) x := by
    apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
    rw [Bundle.contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using (contMDiffAt_const
      (I := 𝓡 n) (I' := 𝓡 n) (c := w) (x := x) (n := ∞))⟩
  have h := D.gmg hfm
    (fun _ ↦ v) hw
  rw [← D.aHf hfm v w] at h
  rw [← h, axg, D.bbL]
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have heval := hd.clm_apply (hasFDerivAt_const w x)
  simp +instances only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
  change fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v - _ = _
  rw [heval.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add]
  rfl
lemma sIs (D : aO g)
    {f : Qd ℝ (Fin n) → ℝ} {x : Qd ℝ (Fin n)}
    (hf : Qo ℝ ∞ f x) {B₁ B₂ G : ℝ}
    (fO : ‖fderiv ℝ f x‖ ≤ B₁)
    (kJ : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B₂)
    (hconn : ‖abq.aaZ g.jd x‖ ≤ G)
    (v w : Qd ℝ (Fin n)) :
    |D.k8 f x v w| ≤ (B₂ + B₁ * G) * ‖v‖ * ‖w‖ := by
  have hB₁ : 0 ≤ B₁ := (norm_nonneg _).trans fO
  rw [D.cOA hf v w]
  have bVN : |fderiv ℝ (fderiv ℝ f) x v w| ≤ B₂ * ‖v‖ * ‖w‖ := by
    exact (fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ v w |>.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kJ (norm_nonneg v))
        (norm_nonneg w))
  have c7w : ‖abq.aaZ g.jd x v w‖ ≤
      G * ‖v‖ * ‖w‖ :=
    (abq.aaZ g.jd x).le_opNorm₂ v w |>.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconn (norm_nonneg v))
        (norm_nonneg w))
  have a1l : |fderiv ℝ f x
      (abq.aaZ g.jd x v w)| ≤
      B₁ * (G * ‖v‖ * ‖w‖) :=
    (fderiv ℝ f x).le_opNorm _ |>.trans (mul_le_mul fO c7w (norm_nonneg _) hB₁)
  calc
    _ ≤ |fderiv ℝ (fderiv ℝ f) x v w| +
        |fderiv ℝ f x (abq.aaZ g.jd x v w)| :=
      abs_sub _ _
    _ ≤ B₂ * ‖v‖ * ‖w‖ + B₁ * (G * ‖v‖ * ‖w‖) := add_le_add bVN a1l
    _ = _ := by ring
lemma nSx (D : aO g)
    {f : Qd ℝ (Fin n) → ℝ} {x : Qd ℝ (Fin n)}
    (hf : Qo ℝ ∞ f x) {a B₁ B₂ G : ℝ} (ha : 0 < a)
    (hell : ∀ v : Qd ℝ (Fin n), a * ‖v‖ ^ 2 ≤ g.inner x v v)
    (fO : ‖fderiv ℝ f x‖ ≤ B₁)
    (kJ : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B₂)
    (d7 : ‖fderiv ℝ g.jd x‖ ≤ G)
    (v w : Qd ℝ (Fin n)) :
    |D.k8 f x v w| ≤ ((B₂ + B₁ * ((3 / (2 * a)) * G)) / a) *
      g.cV x v * g.cV x w := by
  have hconn := (abq.nSy
    g.jd x ha hell).trans
      (mul_le_mul_of_nonneg_left d7 (by positivity))
  have jU := D.sIs hf fO kJ hconn v w
  have hB₁ : 0 ≤ B₁ := (norm_nonneg _).trans fO
  have hB₂ : 0 ≤ B₂ := (norm_nonneg _).trans kJ
  have hG : 0 ≤ G := (norm_nonneg _).trans d7
  have yT : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hnorm (z : Qd ℝ (Fin n)) :
      ‖z‖ ≤ g.cV x z / Real.sqrt a := by
    apply (le_div_iff₀ yT).mpr
    have h := Real.sqrt_le_sqrt (hell z)
    simpa only [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg z),
      RiemannianMetric.cV, mul_comm] using h
  calc
    _ ≤ (B₂ + B₁ * ((3 / (2 * a)) * G)) * ‖v‖ * ‖w‖ := jU
    _ ≤ (B₂ + B₁ * ((3 / (2 * a)) * G)) *
        (g.cV x v / Real.sqrt a) *
        (g.cV x w / Real.sqrt a) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (hnorm v) (by positivity)
      · exact hnorm w
      · exact norm_nonneg w
      · exact mul_nonneg (by positivity) (div_nonneg (Real.sqrt_nonneg _) yT.le)
    _ = _ := by
      field_simp
      rw [Real.sq_sqrt ha.le]
      ring
lemma nSz (D : aO g)
    {M : Type*} [Qe M]
    [ChartedSpace (Qd ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {h : RiemannianMetric n M} (D' : aO h)
    {e : Qd ℝ (Fin n) → M} {x : Qd ℝ (Fin n)}
    {φ : M → ℝ} (c : ℝ)
    (he : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible)
    (hpull : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace (𝓡 n) y,
      g.inner y v w = h.inner (e y)
        (mfderiv (𝓡 n) (𝓡 n) e y v) (mfderiv (𝓡 n) (𝓡 n) e y w))
    (hφ : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ (e x))
    {a B₁ B₂ G : ℝ} (ha : 0 < a)
    (hell : ∀ v : Qd ℝ (Fin n), a * ‖v‖ ^ 2 ≤ g.inner x v v)
    (fO : ‖fderiv ℝ (fun y ↦ φ (e y) - c) x‖ ≤ B₁)
    (kJ : ‖fderiv ℝ (fderiv ℝ (fun y ↦ φ (e y) - c)) x‖ ≤ B₂)
    (d7 : ‖fderiv ℝ g.jd x‖ ≤ G)
    (v w : TangentSpace (𝓡 n) (e x)) :
    |D'.k8 φ (e x) v w| ≤ ((B₂ + B₁ * ((3 / (2 * a)) * G)) / a) *
      h.cV (e x) v * h.cV (e x) w := by
  simp_rw [fderiv_sub_const] at fO kJ
  have hshift : fderiv ℝ (fun y ↦ φ (e y) - c) = fderiv ℝ (φ ∘ e) := by
    funext y
    exact fderiv_sub_const c
  rw [hshift] at kJ
  apply D.kKG D' he hinv hpull hφ ?_ v w
  intro v' w'
  exact D.nSx
    (contMDiffAt_iff_contDiffAt.mp (hφ.comp x he)) ha hell fO kJ d7 v' w'
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory VectorField
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
open Dirichlet
variable {n : ℕ} {M : Type*} [Qe M] [T3Space M]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (Qd ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem g8B (F : Qd ℝ (Fin n) →L[ℝ] ℝ) :
    F = ∑ j, F (EuclideanSpace.single j 1) • EuclideanSpace.proj j := by
  ext v
  have h := congrArg F ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr v)
  simpa only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, sum_apply,
    smul_apply, PiLp.proj_apply, mul_comm] using h.symm
omit [T3Space M] [MeasurableSpace M] [BorelSpace M] in
theorem sVl
    (D : aO g)
    (e : Qb (Qd ℝ (Fin n)) M)
    (he : Qk (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qk (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {u : M → ℝ} {x : Qd ℝ (Fin n)} (hx : x ∈ e.source)
    (hu : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ u (e x)) (i : Fin n) :
    g.zR e x *
      WithLp.ofLp (mpullback (𝓡 n) (𝓡 n) e (D.gradient u) x) i =
      ∑ j, as3 g e x i j *
        fderiv ℝ (u ∘ e) x (EuclideanSpace.single j 1) := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hA : (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible := ⟨hD.mfderiv hx, rfl⟩
  have hB := g.aVi (hD.mfderiv_injective hx)
  have oR : g.c7 e x
      (mpullback (𝓡 n) (𝓡 n) e (D.gradient u) x) = fderiv ℝ (u ∘ e) x := by
    ext v
    change g.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x
      ((mfderiv (𝓡 n) (𝓡 n) e x).inverse (D.gradient u (e x))))
      (mfderiv (𝓡 n) (𝓡 n) e x v) = _
    rw [hA.self_apply_inverse, D.aha]
    have h := congrArg (fun L => L v) (mvfderiv_comp x
      (hu.mdifferentiableAt (by simp)) (hD.mdifferentiableAt hx))
    simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace,
      ContinuousLinearMap.comp_apply] at h
    exact h.symm
  have ckC := congrArg (g.c7 e x).inverse oR
  rw [hB.inverse_apply_self] at ckC
  rw [ckC]
  nth_rw 1 [g8B (fderiv ℝ (u ∘ e) x)]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, Finset.mul_sum, as3, PiLp.proj_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem sVm
    (D : aO g) {f : M → ℝ} (hf : Qp f)
    (aaj : ∀ ψ : M → ℝ, Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ →
      Qg ψ → (∫ y, f y * D.laplacian ψ y ∂g.e6) = 0)
    (e : Qb (Qd ℝ (Fin n)) M)
    (he : Qk (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qk (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {φ : Qd ℝ (Fin n) → ℝ}
    (hφ : Qi ℝ ∞ φ) (hc : Qg φ) (hs : tsupport φ ⊆ e.source) :
    (∫ x in e.source, f (e x) * ∑ i, fderiv ℝ
      (fun z => g.zR e z *
        WithLp.ofLp (mpullback (𝓡 n) (𝓡 n) e
          (D.gradient (c7D e φ)) z) i) x
      (EuclideanSpace.basisFun (Fin n) ℝ i)) = 0 := by
  let ψ : M → ℝ := c7D e φ
  have hψ : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ :=
    g8F e hei hφ hc hs
  have hψc : Qg ψ := jha e hc hs
  have hψs : tsupport ψ ⊆ e.target :=
    (dj8 e hc hs).trans (by
      rintro _ ⟨x, hx, rfl⟩
      exact e.map_source (hs hx))
  calc
    _ = ∫ x in e.source, (f (e x) * D.laplacian ψ (e x)) *
        g.zR e x := by
      apply setIntegral_congr_fun e.open_source.measurableSet
      intro x hx
      dsimp only
      rw [← D.e9Q e he hei hx (hψ (e x))]
      ring
    _ = ∫ y in e.target, f y * D.laplacian ψ y ∂g.e6 :=
      (g.kKU e he hei
        (hf.measurable.mul (D.bir hψ).measurable)).symm
    _ = ∫ y, f y * D.laplacian ψ y ∂g.e6 := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [D.dML (fun h => hy (hψs h)), mul_zero]
    _ = 0 := aaj ψ hψ hψc
theorem sVn
    (D : aO g) {f : M → ℝ} (hf : Qp f)
    (aaj : ∀ ψ : M → ℝ, Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ →
      Qg ψ → (∫ y, f y * D.laplacian ψ y ∂g.e6) = 0)
    (e : Qb (Qd ℝ (Fin n)) M)
    (he : Qk (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qk (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {φ : Qd ℝ (Fin n) → ℝ}
    (hφ : Qi ℝ ∞ φ) (hc : Qg φ) (hs : tsupport φ ⊆ e.source) :
    (∫ x in e.source, f (e x) * ∑ i, fderiv ℝ
      (fun z => ∑ j, as3 g e z i j *
        fderiv ℝ φ z (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1)) = 0 := by
  rw [← D.sVm hf aaj e he hei hφ hc hs]
  apply setIntegral_congr_fun e.open_source.measurableSet
  intro x hx
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have heq : (fun z => g.zR e z *
      WithLp.ofLp (mpullback (𝓡 n) (𝓡 n) e
        (D.gradient (c7D e φ)) z) i) =ᶠ[𝓝 x]
      (fun z => ∑ j, as3 g e z i j *
        fderiv ℝ φ z (EuclideanSpace.single j 1)) := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    rw [D.sVl e he hei hz
      (g8F e hei hφ hc hs (e z)) i]
    have hcomp : (c7D e φ ∘ e) =ᶠ[𝓝 z] φ := by
      filter_upwards [e.open_source.mem_nhds hz] with w hw
      exact gms e φ hw
    rw [hcomp.fderiv_eq]
  simpa only [EuclideanSpace.basisFun_apply] using
    congrArg (fun L : Qd ℝ (Fin n) →L[ℝ] ℝ =>
      L (EuclideanSpace.single i 1)) heq.fderiv_eq.symm
theorem sVo
    (D : aO g) {f : M → ℝ} (hf : Qp f)
    (aaj : ∀ ψ : M → ℝ, Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ →
      Qg ψ → (∫ y, f y * D.laplacian ψ y ∂g.e6) = 0)
    (e : Qb (Qd ℝ (Fin n)) M)
    (he : Qk (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qk (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (Qd ℝ (Fin n))} (hO : O ⊆ e.source)
    {φ : Qd ℝ (Fin n) → ℝ}
    (hφ : Qi ℝ ∞ φ) (hc : Qg φ) (hs : tsupport φ ⊆ O) :
    (∫ x in O, f (e x) * ∑ i, fderiv ℝ
      (fun z => ∑ j, as3 g e z i j *
        fderiv ℝ φ z (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1)) = 0 := by
  let F (i : Fin n) (z : Qd ℝ (Fin n)) :=
    ∑ j, as3 g e z i j * fderiv ℝ φ z (EuclideanSpace.single j 1)
  have hsF (i : Fin n) : tsupport (F i) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro y hy
    by_contra hnot
    have hz (j : Fin n) : fderiv ℝ φ y (EuclideanSpace.single j 1) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ φ z
        (EuclideanSpace.single j 1)) (fun h => hnot
        (tsupport_fderiv_apply_subset (f := φ) ℝ (EuclideanSpace.single j 1) h))
    exact hy (by simp only [F, hz, mul_zero, Finset.sum_const_zero])
  have hzero (x : Qd ℝ (Fin n)) (hx : x ∉ O) :
      f (e x) * ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1) = 0 := by
    have hz (i : Fin n) : fderiv ℝ (F i) x (EuclideanSpace.single i 1) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ (F i) z
        (EuclideanSpace.single i 1)) (fun h => hx
        (hs (hsF i (tsupport_fderiv_apply_subset (f := F i) ℝ
          (EuclideanSpace.single i 1) h))))
    simp only [hz, Finset.sum_const_zero, mul_zero]
  change (∫ x in O, f (e x) * ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) = 0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hzero x (fun h => hx (hO h)))]
  exact D.sVn
    hf aaj e he hei hφ hc (hs.trans hO)
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
open Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qe M]
  [ChartedSpace (Qd ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem g98
    {D : aO g} {f : M → ℝ}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (a : M)
    {x : Qd ℝ (Fin n)} (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    Qo ℝ ∞
      (mpullback (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm (D.gradient f)) x := by
  have hc := (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) a hx).contMDiffAt
    (extChartAt_target_mem_nhds' hx)
  have hi : (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm x).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hx
  have hG := (D.aH7 (hf ((extChartAt (𝓡 n) a).symm x))).mpullback_vectorField_preimage
    hc hi (by simp)
  rw [Bundle.contMDiffAt_totalSpace] at hG
  apply contMDiffAt_iff_contDiffAt.mp
  simpa using hG.2
theorem nXJ
    {D : aO g} {f : M → ℝ}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hzero : aIC D f)
    (a : M) {x : Qd ℝ (Fin n)}
    (hx : x ∈ (extChartAt (𝓡 n) a).target) (v : Qd ℝ (Fin n)) :
    fderiv ℝ (mpullback (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm (D.gradient f)) x v =
      -ajp (g.c7 (extChartAt (𝓡 n) a).symm) x v
        (mpullback (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm (D.gradient f) x) := by
  let c := extChartAt (𝓡 n) a
  let G := mpullback (𝓡 n) (𝓡 n) c.symm (D.gradient f)
  have hc (y : Qd ℝ (Fin n)) (hy : y ∈ c.target) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) a hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hi (y : Qd ℝ (Fin n)) (hy : y ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  obtain ⟨gE, DE, V, hVo, hxV, _, hE⟩ :=
    aIZ (isOpen_extChartAt_target a) hx
      (g.c7 c.symm) (g.apf a)
      (fun y _ b d => g.symm _ _ _)
      (fun y hy b hb => by
        apply g.pos (c.symm y)
        intro hzero
        apply hb
        apply (hi y hy).injective
        rw [map_zero]
        exact hzero)
  have heq : gE.jd =ᶠ[𝓝 x] g.c7 c.symm := by
    filter_upwards [hVo.mem_nhds hxV] with y hy
    exact hE y hy
  have hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible :=
    Filter.mem_of_superset (extChartAt_target_mem_nhds' hx) hi
  have d7 : ∀ᶠ y in 𝓝 x, ∀ b d : Qd ℝ (Fin n),
      gE.inner y b d = g.inner (c.symm y)
        (mfderiv (𝓡 n) (𝓡 n) c.symm y b)
        (mfderiv (𝓡 n) (𝓡 n) c.symm y d) := by
    filter_upwards [heq] with y hy b d
    exact congrArg (fun B => B b d) hy
  have hG : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% G) x :=
    (D.aH7 (hf (c.symm x))).mpullback_vectorField_preimage
      (hc x hx) (hi x hx) (by simp)
  have hGd : DifferentiableAt ℝ G x := by
    rw [Bundle.contMDiffAt_totalSpace] at hG
    have hG' : ContMDiffAt (𝓡 n) (𝓡 n) ∞ G x := by simpa using hG.2
    exact (contMDiffAt_iff_contDiffAt.mp hG').differentiableAt (by simp)
  have hconn := DE.bZP D (hc x hx) hinv d7
    ((D.aH7 (hf (c.symm x))).mdifferentiableAt (by simp)) v
  rw [fEU hf hzero, map_zero] at hconn
  change DE.connection G x v = 0 at hconn
  rw [DE.buP hGd] at hconn
  unfold aO.aeZ at hconn
  rw [DE.bbL] at hconn
  change fderiv ℝ G x v + ajp gE.jd x v (G x) = 0 at hconn
  simp only [ajp, heq.self_of_nhds, heq.fderiv_eq] at hconn
  exact eq_neg_of_add_eq_zero_left hconn
theorem kNO
    {D : aO g} {f : M → ℝ} (a : M)
    {x : Qd ℝ (Fin n)} (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    mpullback (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm (D.gradient f) x =
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) ((extChartAt (𝓡 n) a).symm x)
        (D.gradient f ((extChartAt (𝓡 n) a).symm x)) := by
  let c := extChartAt (𝓡 n) a
  have hi : (mfderiv (𝓡 n) (𝓡 n) c.symm x).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hx
  have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓡 n) (c.map_target hx)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hcomp
  change (mfderiv (𝓡 n) (𝓡 n) c.symm (c (c.symm x))).comp
    (mfderiv (𝓡 n) (𝓡 n) c (c.symm x)) = ContinuousLinearMap.id ℝ _ at hcomp
  rw [c.right_inv hx] at hcomp
  apply hi.injective
  rw [mpullback, hi.self_apply_inverse]
  have h := congrArg (fun L => L (D.gradient f (c.symm x))) hcomp
  change mfderiv (𝓡 n) (𝓡 n) c.symm x
    (mfderiv (𝓡 n) (𝓡 n) c (c.symm x) (D.gradient f (c.symm x))) =
      D.gradient f (c.symm x) at h
  exact h.symm
theorem sWe
    {D : aO g} {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hzero : aIC D f)
    (a : M) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (extChartAt (𝓡 n) a).target) (v w : EuclideanSpace ℝ (Fin n)) :
    let B := g.c7 (extChartAt (𝓡 n) a).symm
    let G := mpullback (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm (D.gradient f)
    fderiv ℝ B x (G x) v w + B x (fderiv ℝ G x v) w + B x v (fderiv ℝ G x w) = 0 := by
  let B := g.c7 (extChartAt (𝓡 n) a).symm
  let G := mpullback (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm (D.gradient f)
  have hBd : DifferentiableAt ℝ B x :=
    ((g.apf a).contDiffAt
      (extChartAt_target_mem_nhds' hx)).differentiableAt (by simp)
  have a8J : ∀ᶠ y in 𝓝 x, ∀ v w, B y v w = B y w v :=
    Filter.Eventually.of_forall (fun y v w => g.symm _ _ _)
  have hsymm (u v : EuclideanSpace ℝ (Fin n)) :
      ajp B x u v = ajp B x v u :=
    abq.cqW hBd a8J u v
  change fderiv ℝ B x (G x) v w + B x (fderiv ℝ G x v) w +
    B x v (fderiv ℝ G x w) = 0
  rw [nXJ hf hzero a hx v,
    nXJ hf hzero a hx w,
    abq.djO hBd
      (g.aDh a hx) a8J]
  rw [hsymm v, hsymm w]
  simp only [map_neg, neg_apply]
  ring
end PoincareMT.RiemannianMetric
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {M : Type*} [Qe M]
  [ChartedSpace (Qd ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SecondCountableTopology M] [Nonempty M]
noncomputable def fqr (g : ℝ → RiemannianMetric n M)
    (I : mO) (hg : RiemannianMetric.ahF g I.domain)
    (t : I.domain) : Qj (𝓡 n) (𝓡 n) M
      (eXX (bDF g I hg) t.val).Point ∞ where
  toFun x := ⟨(t, x), rfl⟩
  invFun p := p.val.2
  left_inv := fun _ ↦ rfl
  right_inv := by
    intro p
    apply Subtype.ext
    exact Prod.ext (Subtype.ext p.property.symm) rfl
  contMDiff_toFun := by
    apply (zqL (J := 𝓡 n) (bDF g I hg) t.val _).mpr
    exact (drN g I hg).contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := by
    let := bhP (bDF g I hg) t.val
    exact ((drN g I hg).symm.contMDiff.comp
      (fqs (bDF g I hg) t.val)).snd
theorem qlG (g : ℝ → RiemannianMetric n M)
    (I : mO) (hg : RiemannianMetric.ahF g I.domain)
    (t : I.domain) (x : M) (v : Qd ℝ (Fin n)) :
    c3F (bDF g I hg) t.val (fqr g I hg t x)
        (mfderiv (𝓡 n) (𝓡 n) (fqr g I hg t) x v) =
      cce (eX0 g I hg) t x v := by
  let := aHZ (bDF g I hg)
  let := bhP (bDF g I hg) t.val
  apply Subtype.ext
  rw [gNn, f0r]
  have h := mfderiv_comp_apply x
    ((fqs (bDF g I hg) t.val
      (fqr g I hg t x)).mdifferentiableAt (by simp))
    (((fqr g I hg t).contMDiff x).mdifferentiableAt (by simp)) v
  exact h.symm
theorem zqI (g : ℝ → RiemannianMetric n M)
    (I : mO) (hg : RiemannianMetric.ahF g I.domain)
    (t : I.domain) (x : M) (v w : Qd ℝ (Fin n)) :
    (eXX (bDF g I hg) t.val).abN.inner
        (fqr g I hg t x)
        (mfderiv (𝓡 n) (𝓡 n) (fqr g I hg t) x v)
        (mfderiv (𝓡 n) (𝓡 n) (fqr g I hg t) x w) =
      (g t.val).inner x v w := by
  rw [(eXX (bDF g I hg) t.val).ahN]
  change (bYd (bDF g I hg)).q8.inner _
    (c3F (bDF g I hg) t.val _ _)
    (c3F (bDF g I hg) t.val _ _) = _
  rw [qlG, qlG]
  exact qlE g I hg t x v w
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qe X]
theorem qlQ (A : apE n X)
    (L : cCK A) (b : A.alS) (t : ℝ)
    (ht : t ∈ (A.box b).interval.domain) (x : (A.box b).wA)
    (v : EuclideanSpace ℝ (Fin n)) :
    letI := bhP A t
    mfderiv (𝓡 n) (𝓡 n) (cUf A L t) (L.bUe b t ht x)
        (fqu A L b t ht x v) =
      ezn A b t ht x v := by
  let := bhP A t
  have h := mfderiv_comp_apply x
    (((cUf A L t).contMDiff (L.bUe b t ht x)).mdifferentiableAt (by simp))
    ((L.gKD b t ht x).mdifferentiableAt (by simp)) v
  have heq : (cUf A L t) ∘ L.bUe b t ht =
      cKJ (A.box b) t ht := funext (mnZ A L b t ht)
  rw [heq] at h
  exact h.symm
theorem zq5 (A : apE n X)
    (L : cCK A) (b : A.alS) (t : ℝ)
    (ht : t ∈ (A.box b).interval.domain) (x : (A.box b).wA)
    (v w : EuclideanSpace ℝ (Fin n)) :
    letI := bhP A t
    fqt A t (cUf A L t (L.bUe b t ht x))
        (mfderiv (𝓡 n) (𝓡 n) (cUf A L t) (L.bUe b t ht x)
          (fqu A L b t ht x v))
        (mfderiv (𝓡 n) (𝓡 n) (cUf A L t) (L.bUe b t ht x)
          (fqu A L b t ht x w)) =
      (L.slice t).metric.inner (L.bUe b t ht x)
        (fqu A L b t ht x v) (fqu A L b t ht x w) := by
  let := bhP A t
  rw [qlQ, qlQ]
  have hp : cUf A L t (L.bUe b t ht x) =
      cKJ (A.box b) t ht x := mnZ A L b t ht x
  rw [hp, qlM]
  exact (L.ahN b t ht x v w).symm
theorem zq6 (A : apE n X)
    (L : cCK A) (t : ℝ) (p : (L.slice t).carrier)
    (v w : EuclideanSpace ℝ (Fin n)) :
    letI := bhP A t
    fqt A t (cUf A L t p)
        (mfderiv (𝓡 n) (𝓡 n) (cUf A L t) p v)
        (mfderiv (𝓡 n) (𝓡 n) (cUf A L t) p w) =
      (L.slice t).metric.inner p v w := by
  let := bhP A t
  obtain ⟨b, hp⟩ := qlP A L t p
  let x := (dGB A L b.val t b.property).symm p
  have heq : L.bUe b.val t b.property x = p :=
    (j4O A L b.val t b.property x).symm.trans
      ((dGB A L b.val t b.property).right_inv hp)
  have h := zq5 A L b.val t b.property x
    ((fqu A L b.val t b.property x).symm v)
    ((fqu A L b.val t b.property x).symm w)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h
  exact heq ▸ h
noncomputable def zpv [T2Space X] [SecondCountableTopology X]
    (A : apE n X) (L : cCK A) (t : ℝ) :
    fo5 (bYd A) t (eXX A t) (L.slice t) where
  identification := cUf A L t
  b5T := fun _ ↦ rfl
  iBO := by
    let := aHZ A
    let := bhP A t
    intro p v
    change (c3F A t (cUf A L t p)
      (mfderiv (𝓡 n) (𝓡 n) (cUf A L t) p v)).val = _
    rw [gNn]
    exact (mfderiv_comp_apply p
      ((fqs A t (cUf A L t p)).mdifferentiableAt (by simp))
      (((cUf A L t).contMDiff p).mdifferentiableAt (by simp)) v).symm
  ahN := zq6 A L t
  measurable := by
    let := bhP A t
    let : MeasurableSpace (bes A.time t) :=
      (eXX A t).measurableSpace
    let : BorelSpace (bes A.time t) := (eXX A t).borelSpace
    exact ⟨(cUf A L t).continuous.measurable,
      (cUf A L t).symm.continuous.measurable⟩
end Poincare.l9.Realization
end
section
open Poincare.Manifold.kG.Plane
open Set Function
open scoped ContDiff Manifold Topology
namespace PoincareMT.M25.abJ
theorem adjZ
    (F : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ))
    (w8 : Qi ℝ ∞ (fun p : ℝ × ℝ => F p.1 (p.2, 0)))
    (hinj : ∀ z, Injective (fun u : ℝ => F z (u, 0)))
    (hreg : ∀ z u : ℝ, deriv (fun s => F z (s, 0)) u ≠ 0)
    {Q : Set (ℝ × ℝ)} (hQ : Qf Q) (a16 : ∀ z x, x ∉ Q → F z x = x)
    (rP : ∀ z, z ≤ 1 / 3 ∨ 2 / 3 ≤ z → ∀ u : ℝ, F z (u, 0) = (u, 0)) :
    ∃ G : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ),
      Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) ∧
      (∃ S : Set (ℝ × ℝ), Qf S ∧ ∀ z x, x ∉ S → G z x = x) ∧
      (∀ z, z ≤ 0 ∨ 1 ≤ z → ∀ x, G z x = x) ∧
      ∀ z u : ℝ, (G z (F z (u, 0))).2 = 0 := by
  obtain ⟨R, hR, hbound⟩ := hQ.isBounded.exists_pos_norm_lt
  let C : ℝ × ℝ → ℝ × ℝ := fun p => F p.1 (p.2, 0)
  have hC : Qi ℝ ∞ C := w8
  have hCi (t : ℝ) : Injective (fun u : ℝ => C (t, u)) := hinj t
  have hCr (t u : ℝ) : fderiv ℝ (fun v : ℝ => C (t, v)) u 1 ≠ 0 := by
    simpa only [C, fderiv_apply_one_eq_deriv] using hreg t u
  have hCt (t u : ℝ) (hu : R ≤ |u|) : C (t, u) = (u, 0) := by
    apply a16
    intro huQ
    have hb := (norm_fst_le ((u, 0) : ℝ × ℝ)).trans_lt (hbound (u, 0) huQ)
    change ‖u‖ < R at hb
    rw [Real.norm_eq_abs] at hb
    exact (not_lt_of_ge hu) hb
  have hCa (t : ℝ) (ht : t ≤ 1 / 6 ∨ 5 / 6 ≤ t) (u : ℝ) : C (t, u) = (u, 0) := by
    apply rP
    exact ht.imp (fun h => by linarith) (fun h => by linarith)
  have hCs (t : ℝ) (ht : t ≤ 0 ∨ 1 ≤ t) (u : ℝ) : C (t, u) = (u, 0) :=
    hCa t (ht.imp (fun h => by linarith) (fun h => by linarith)) u
  let C0 : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun p => C (p.1.1, p.2)
  have hC0 : Qi ℝ ∞ C0 := hC.comp (contDiff_fst.fst.prodMk contDiff_snd)
  let K0 : Set (ℝ × ℝ) := Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1
  obtain ⟨e, he, _, w, hw, _, T, hTs, hTf, hT, hInv, _⟩ :=
    nrG C0 (a := -1) (b := 2) (c := -1) (d := 1)
      (by norm_num) (by norm_num) hR hC0 (fun z _ => hCi z.1)
      (fun z _ u => hCr z.1 u) (fun z u hu => hCt z.1 u hu)
  let U : Set (ℝ × ℝ) := Ioo (-1 - e) (2 + e) ×ˢ Ioo (-1 - e) (1 + e)
  have cHg : K0 ⊆ U := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hzero (z : ℝ × ℝ) (u : ℝ) : T (z, (u, 0)) = (z, C0 (z, u)) := by
    simpa only [zero_smul, add_zero] using hTf (z, (u, 0))
  have hsrc (z : ℝ × ℝ) (hz : z ∈ K0) (u : ℝ) : (z, (u, (0 : ℝ))) ∈ T.source := by
    rw [hTs]
    exact ⟨cHg hz, by simpa using hw⟩
  have htarget (z : ℝ × ℝ) (hz : z ∈ K0) (u : ℝ) : (z, C0 (z, u)) ∈ T.target := by
    rw [← hzero]
    exact T.map_source (hsrc z hz u)
  have aMW (z : ℝ × ℝ) (hz : z ∈ K0) (u : ℝ) :
      T.symm (z, C0 (z, u)) = (z, (u, 0)) := by
    rw [← hzero]
    exact T.left_inv (hsrc z hz u)
  obtain ⟨η, hη, _, fo4⟩ :=
    adk6 C0 hC0 hR
      (fun z u hu => hCt z.1 u hu) T hInv (isCompact_Icc.prod isCompact_Icc)
      htarget aMW (half_pos hw)
  obtain ⟨n, r, hRr, m, hm, hm0, hml, i65, cQ, P, hP, hPg⟩ :=
    adk9 C hR hη hC hCi hCr hCt hCs
  have hr : 0 < r := hR.trans hRr
  let h : ℝ := 2 * r / (n + 2)
  have hh : 0 < h := by dsimp [h]; positivity
  have rUn : -r + h * ((n + 1 + 1 : ℕ) : ℝ) = r := by
    dsimp [h]
    push_cast
    field_simp
    ring
  have hmf (j : Fin (n + 3)) : m j = -r + h * (j.val : ℝ) := by
    rw [i65]
    dsimp [h]
    ring
  have hPs (j : Fin (n + 3)) : Qi ℝ ∞ (fun t => P t j) := by
    have heq : (fun t => P t j) = fun t => C (t, m j) := funext (fun t => hP t j)
    rw [heq]
    exact hC.comp (contDiff_id.prodMk contDiff_const)
  have hmI (j : Fin (n + 3)) : m j ∈ Icc (-r) r := by
    rw [← hm0, ← hml]
    exact ⟨hm.monotone (Fin.zero_le j), hm.monotone (Fin.le_last j)⟩
  have gV3 (j : Fin (n + 3)) : (m j, 0) ∈
      segment ℝ ((-r, 0) : ℝ × ℝ) ((r, 0) : ℝ × ℝ) := by
    have hi : m j ∈ segment ℝ (-r) r := by
      rw [segment_eq_Icc (by linarith : -r ≤ r)]
      exact hmI j
    have hi' := mem_image_of_mem (LinearMap.inl ℝ ℝ ℝ).toAffineMap hi
    rw [image_segment] at hi'
    simpa only [LinearMap.coe_toAffineMap, LinearMap.inl_apply] using hi'
  have rUo (t : ℝ) (ht : t ≤ 1 / 6 ∨ 5 / 6 ≤ t) (j : Fin (n + 3)) :
      P t j = (m j, 0) := (hP t j).trans (hCa t ht (m j))
  have dlH (t : ℝ) (ht : |t| < 1 / 6) (j : Fin (n + 3)) :
      P t j ∈ segment ℝ ((-r, 0) : ℝ × ℝ) ((r, 0) : ℝ × ℝ) := by
    rw [rUo t (Or.inl (abs_lt.mp ht).2.le) j]
    exact gV3 j
  have gM1 (t : ℝ) (ht : |t - 1| < 1 / 6) (j : Fin (n + 3)) :
      P t j ∈ segment ℝ ((-r, 0) : ℝ × ℝ) ((r, 0) : ℝ × ℝ) := by
    rw [rUo t (Or.inr (by linarith [(abs_lt.mp ht).1])) j]
    exact gV3 j
  obtain ⟨ν, hν, _, Φ, hΦs, hΦg, hΦ0, _, adlb, adlc⟩ :=
    adld (E := ℝ × ℝ) (by simp) (n + 1)
      (-r, 0) (r, 0) (LinearMap.fst ℝ ℝ ℝ) (by change -r < r; linarith)
      P hPs hPg (by norm_num : 0 < (1 / 6 : ℝ)) (by norm_num) dlH gM1
  have adle (s t : ℝ) (ht : t ≤ 0 ∨ 1 ≤ t) (j : Fin (n + 3)) :
      Φ (s, t) j = (-r + h * (j.val : ℝ), 0) := by
    rw [adlb s t (ht.imp (fun ht => ht.trans hν.le) (fun ht => by linarith)),
      hP, hCs t ht, hmf]
  have adlf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin (n + 3)) :
      (Φ (1, t) j).2 = 0 := by
    have hx := mem_image_of_mem (LinearMap.snd ℝ ℝ ℝ).toAffineMap (adlc t ht j)
    rw [image_segment] at hx
    simpa using hx
  obtain ⟨δ, hδ, bOb, ρ, hρ, nrR, hF9, nrS,
      J, hJ, _, ⟨QJ, hQJ, bXY⟩, adlg, fJ9⟩ :=
    adlh (n := n + 1) (-r) h hh Φ hΦs
      (fun s _ t _ => by simpa only [rUn, LinearMap.fst_apply] using hΦg s t)
      adle adlf
  let γ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun p =>
    aFU ρ (fun i : ℤ => C0 (p.1, -r + h * i)) ((p.2 - -r) / h)
  obtain ⟨hγ, mjy, hγid, adlj⟩ :=
    fo4 (-r) h hh cQ δ hδ (by linarith) ρ hρ nrR hF9 nrS
  change ContDiff ℝ ∞ γ at hγ
  have bE4 (t u : ℝ) :
      nrT ρ (-r) h (Φ (0, t)) u = γ ((t, 0), u) := by
    apply adlk hh (fun v => C (t, v))
      (Φ (0, t)) (by linarith) (by rw [rUn]; exact hRr.le) (hCt t)
    intro j
    rw [hΦ0 0 t le_rfl, hP, hmf]
  let V : Set (ℝ × ℝ) := Ioo (-1 / 2 : ℝ) (3 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)
  let K : Set (ℝ × ℝ) := Icc (-1 / 4 : ℝ) (5 / 4) ×ˢ Icc (-1 / 4 : ℝ) (1 / 4)
  have nrU : V ⊆ K0 := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hKV : K ⊆ V := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have iJ (z : ℝ × ℝ) (hz : z ∈ V) (u : ℝ) :
      (z, γ (z, u)) ∈ T.target ∧
        0 < fderiv ℝ (fun p : (ℝ × ℝ) × ℝ => (T.symm (p.1, γ p)).2.1)
          (z, u) (0, 1) ∧ |(T.symm (z, γ (z, u))).2.2| < w / 2 := by
    obtain ⟨hmem, hpos, ju⟩ := adlj z (nrU hz) u
    refine ⟨hmem, ?_, ju⟩
    let L : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => (T.symm p).2.1
    have hL : DifferentiableAt ℝ L (z, γ (z, u)) :=
      (hInv.snd.fst.contDiffAt (T.open_target.mem_nhds hmem)).differentiableAt (by simp)
    have harg : Qi ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => (p.1, γ p)) :=
      contDiff_fst.prodMk hγ
    have hcomp := hL.comp (z, u) (harg.differentiable (by simp) (z, u))
    have hd1 := j6P hcomp.hasFDerivAt
    have sO : HasDerivAt (fun v : ℝ => γ (z, v))
        (deriv (fun v : ℝ => γ (z, v)) u) u :=
      ((hγ.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) u).hasDerivAt
    have hd2 := hL.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_const u z).prodMk sO)
    have heq := hd1.unique (by simpa only [Function.comp_def] using hd2)
    change 0 < fderiv ℝ (L ∘ fun p : (ℝ × ℝ) × ℝ => (p.1, γ p)) (z, u) (0, 1)
    rw [heq]
    exact hpos
  have adll (z : ℝ × ℝ) (hz : z ∈ V) (u : ℝ) (hu : R + 2 ≤ |u|) :
      T.symm (z, γ (z, u)) = (z, (u, 0)) := by
    have hγC : γ (z, u) = C0 (z, u) :=
      (mjy z u hu).trans (hCt z.1 u (by linarith)).symm
    rw [hγC]
    exact aMW z (nrU hz) u
  obtain ⟨τt, hτt, nrV, hτt1, hτt0⟩ :=
    fqN 0 1 (by norm_num : 0 < (1 / 4 : ℝ))
  obtain ⟨τs, hτs, nrW, hτs1, hτs0⟩ :=
    fqN 0 0 (by norm_num : 0 < (1 / 4 : ℝ))
  let τ : ℝ × ℝ → ℝ := fun z => τt z.1 * τs z.2
  have hτ : Qi ℝ ∞ τ := (hτt.comp contDiff_fst).mul (hτs.comp contDiff_snd)
  have fEt (z : ℝ × ℝ) : 0 ≤ τ z ∧ τ z ≤ 1 := by
    refine ⟨mul_nonneg (nrV z.1).1 (nrW z.2).1, ?_⟩
    dsimp only [τ]
    nlinarith [(nrV z.1).1, (nrV z.1).2, (nrW z.2).1, (nrW z.2).2]
  have abY {l b x : ℝ} (hx : x ∉ Icc l b) : x ≤ l ∨ b ≤ x := by
    by_cases hl : l ≤ x
    · exact Or.inr (le_of_not_gt (fun ht => hx ⟨hl, ht.le⟩))
    · exact Or.inl (lt_of_not_ge hl).le
  have eaJ (z : ℝ × ℝ) (hz : z ∉ K) : τ z = 0 := by
    by_cases ht : z.1 ∈ Icc (-1 / 4 : ℝ) (5 / 4)
    · have hs : z.2 ∉ Icc (-1 / 4 : ℝ) (1 / 4) := fun hs => hz ⟨ht, hs⟩
      have cAY : τs z.2 = 0 := hτs0 z.2 (by
        rcases abY hs with hs | hs
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith))
      simp only [τ, cAY, mul_zero]
    · have dP4 : τt z.1 = 0 := hτt0 z.1 (by
        rcases abY ht with ht | ht
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith))
      simp only [τ, dP4, zero_mul]
  obtain ⟨I, hI, _, ⟨QI, hQI, adlr⟩, _, adls, adlt⟩ :=
    adkO T (isOpen_Ioo.prod isOpen_Ioo)
      (fun z hz => cHg (nrU hz)) (isCompact_Icc.prod isCompact_Icc) hKV
      (half_pos hw) (by linarith) (by linarith : 0 < R + 2) hTs
      (fun p => by rw [hTf]) hT hInv γ hγ iJ adll
      τ hτ fEt eaJ
  have adlu (t : ℝ) (ht : t ≤ 0 ∨ 1 ≤ t) (x : ℝ × ℝ) : I (t, 0) x = x := by
    apply (adls (t, 0) ?_ x).1
    intro u
    rw [hzero]
    change γ ((t, 0), u) = C (t, u)
    rw [hCs t ht]
    exact hγid (t, 0) (hCs t ht) u
  have hrange (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      range (fun u : ℝ => I (t, 0) (C (t, u))) = range (fun u : ℝ => γ ((t, 0), u)) := by
    have hVt : (t, (0 : ℝ)) ∈ V :=
      ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by norm_num⟩
    have fqM : τ (t, 0) = 1 := by
      simp only [τ, hτt1 t ht, hτs1 0 (by simp), one_mul]
    simpa only [hzero, C0] using adlt (t, 0) hVt fqM
  let G : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) := fun t => (I (t, 0)).trans (J t)
  have hIs : Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => I (p.1, 0) p.2) :=
    hI.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  have hG : Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) :=
    hJ.comp (contDiff_fst.prodMk hIs)
  have efn (t : ℝ) (ht : t ≤ 0 ∨ 1 ≤ t) (x : ℝ × ℝ) : G t x = x := by
    change J t (I (t, 0) x) = x
    rw [adlu t ht, (adlg t ht x).1]
  refine ⟨G, hG, ⟨QI ∪ QJ, hQI.union hQJ, ?_⟩, efn, ?_⟩
  · intro t x hx
    change J t (I (t, 0) x) = x
    rw [(adlr (t, 0) x (fun h => hx (Or.inl h))).1,
      (bXY t x (fun h => hx (Or.inr h))).1]
  · intro t u
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have hmem : I (t, 0) (C (t, u)) ∈ range (fun v : ℝ => γ ((t, 0), v)) := by
        rw [← hrange t ht]
        exact ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := hmem
      change γ ((t, 0), v) = I (t, 0) (C (t, u)) at hv
      change (J t (I (t, 0) (C (t, u)))).2 = 0
      rw [← hv, ← bE4 t v]
      exact fJ9 t ht v
    · have ht' : t ≤ 0 ∨ 1 ≤ t := abY ht
      rw [efn t ht']
      change (C (t, u)).2 = 0
      rw [hCs t ht']
end PoincareMT.M25.abJ
end
section
open Set Metric TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Rounding
variable {E M : Type*} [Qa E] [Qc Real E]
  [FiniteDimensional Real E] [Qe M]
theorem qpP
    (C : Opens M) (e : C ≃ₜ E × Real) {B U : Set M}
    (hB : Qf B) (hU : IsOpen U)
    (abC : B ∩ C = (fun p : E × Real => (e.symm p : M)) ''
      {p | 0 ≤ p.2 ∧ p.2 ≤ 1})
    (u6 : B \ C ⊆ U) :
    ∃ b : E → Real, Qi Real ∞ b ∧ Qg b ∧
      (∀ x, b x ∈ Icc (0 : Real) 1) ∧
      (∀ x t, t ∈ Icc (0 : Real) 1 → (e.symm (x, t * b x) : M) ∈ B) ∧
      (∀ p : E × Real, (e.symm p : M) ∈ B \ U → b p.1 = 1) ∧
      (((fun p : E × Real => (e.symm p : M)) ''
        {p | 0 ≤ p.2 ∧ p.2 ≤ b p.1}) \ U) = B \ U := by
  let q : E × Real → M := fun p => (e.symm p : M)
  have hBC (x : M) (hx : x ∈ B \ U) : x ∈ C := by
    by_contra hn
    exact hx.2 (u6 ⟨hx.1, hn⟩)
  have hc : Qf ((Subtype.val : C → M) ⁻¹' (B \ U)) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage'
      (hB.diff hU)
      (by simpa only [Subtype.range_coe] using (show B \ U ⊆ C from hBC))
  let P : Set E := Prod.fst '' (e '' ((Subtype.val : C → M) ⁻¹' (B \ U)))
  have hP : Qf P := (hc.image e.continuous).image continuous_fst
  obtain ⟨L, hL, hPL, _⟩ := exists_compact_between hP isOpen_univ (subset_univ P)
  obtain ⟨b, qtM, pGM, iIF⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(Real, E)
      hP.isClosed hPL (n := ⊤)
  have hbc : Qg (b : E → Real) := by
    apply hL.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hL.isClosed
    intro x hx
    by_contra hn
    exact hx (pGM x hn)
  have hqB (p : E × Real) (hp : 0 ≤ p.2 ∧ p.2 ≤ 1) : q p ∈ B := by
    have hm : q p ∈ B ∩ C := abC.symm ▸ mem_image_of_mem q hp
    exact hm.1
  have dA8 (p : E × Real) (hp : (e.symm p : M) ∈ B \ U) : b p.1 = 1 := by
    apply qtM.self_of_nhdsSet
    exact ⟨p, ⟨e.symm p, hp, e.apply_symm_apply p⟩, rfl⟩
  refine ⟨b, b.contMDiff.contDiff, hbc, iIF, ?_, dA8, ?_⟩
  · intro x t ht
    apply hqB
    exact ⟨mul_nonneg ht.1 (iIF x).1,
      (mul_le_mul ht.2 (iIF x).2 (iIF x).1 zero_le_one).trans (by norm_num)⟩
  · ext y
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hyU⟩
      exact ⟨hqB p ⟨hp.1, hp.2.trans (iIF p.1).2⟩, hyU⟩
    · intro hy
      obtain ⟨p, hp, hpy⟩ :=
        (show y ∈ q '' {p | 0 ≤ p.2 ∧ p.2 ≤ 1} from abC ▸ ⟨hy.1, hBC y hy⟩)
      have hpP : p.1 ∈ P := by
        refine ⟨p, ?_, rfl⟩
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        change q p ∈ B \ U
        rwa [hpy]
      have hbp : b p.1 = 1 := qtM.self_of_nhdsSet _ hpP
      exact ⟨⟨p, ⟨hp.1, by simpa only [hbp] using hp.2⟩, hpy⟩, hy.2⟩
end Poincare.Manifold.kG.Rounding
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric TopologicalSpace Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
variable {E A H M : Type*} [Qa E] [Qc Real E]
  [FiniteDimensional Real E] [Qa A] [Qc Real A]
  [Qe H] [Qe M] [ChartedSpace H M] [T2Space M]
  {I : ModelWithCorners Real A H}
theorem zGA
    (e : Qb E M)
    (he : Qk 𝓘(Real, E) I ∞ e e.source)
    (hei : Qk I 𝓘(Real, E) ∞ e.symm e.target)
    {r c : Real} (hr : 0 < r) (hc : 0 < c) (hc1 : c ≤ 1)
    (hball : closedBall (0 : E) r ⊆ e.source) :
    ∃ K : Set M, Qf K ∧ K ⊆ e.target ∧
      ∃ dQ : Real -> Qj I I M M ∞,
      (∀ x, dQ 0 x = x) ∧
      Ql (𝓘(Real, Real).prod I) I ∞ (fun p : Real × M => dQ p.1 p.2) ∧
      (∀ t x, x ∉ K -> dQ t x = x) ∧
      ∀ t ∈ Icc (0 : Real) 1, ∀ x ∈ closedBall (0 : E) r,
        dQ t (e x) = e (Real.exp (t * Real.log c) • x) := by
  classical
  obtain ⟨delta, hd, enW⟩ := (isCompact_closedBall (0 : E) r).exists_cthickening_subset_open
    e.open_source hball
  rw [cthickening_closedBall hd.le hr.le] at enW
  let R := delta + r
  have hrR : r < R := by dsimp [R]; linarith
  obtain ⟨F, hF0, hFs, arE, aR1⟩ :=
    zGk (E := E) hr hrR hc hc1
  have hR : closedBall (0 : E) R ⊆ e.source := enW
  obtain ⟨hK, hKU, dQ, hi, hs, hfix, jU⟩ :=
    iIs e he hei (isCompact_closedBall 0 R) hR F hF0 hFs arE
  refine ⟨e '' closedBall (0 : E) R, hK, hKU, dQ, hi, hs, hfix, ?_⟩
  intro t ht x hx
  rw [jU t x (hball hx), aR1 t ht x hx]
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qd Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
theorem zGs
    {a b : Real} (hab : a ≤ b)
    (f : Real × sphere (0 : Qd Real (Fin 2)) 1 ->
      Qd Real (Fin 2))
    (hf : Ql (𝓘(Real, Real).prod (𝓡 1)) (𝓡 2) ∞ f)
    (hemb : ∀ t ∈ Icc a b, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞
      (fun p : sphere (0 : Qd Real (Fin 2)) 1 => f (t, p))) :
    ∃ dQ : Real -> Qj (𝓡 2) (𝓡 2)
        (Qd Real (Fin 2)) (Qd Real (Fin 2)) ∞,
      (∀ x, dQ a x = x) ∧
      Qi Real ∞ (fun z : Real × Qd Real (Fin 2) => dQ z.1 z.2) ∧
      (∃ K : Set (Qd Real (Fin 2)), Qf K ∧
        ∀ t x, x ∉ K -> dQ t x = x) ∧
      ∀ t ∈ Icc a b, ∀ p : sphere (0 : Qd Real (Fin 2)) 1,
        dQ t (f (a, p)) = f (t, p) := by
  obtain ⟨G, hG, heq⟩ := msM
    (T := Icc a b) isCompact_Icc f hf
  have iIt : ∀ t ∈ Icc a b, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞
      (fun p : S1 => G (t, p)) := by
    intro t ht
    simpa only [funext (heq t ht)] using hemb t ht
  obtain ⟨e, he, _, _, hei, _, hagree⟩ :=
    msN isCompact_Icc G hG iIt
  obtain ⟨dQ, hi, hs, hfix, aR1⟩ :=
    j5A (isCompact_sphere 0 1) G hG e he hei
      (fun t ht x hx => hagree t ht ⟨x, hx⟩)
  refine ⟨dQ, hi, hs, hfix, fun t ht p => ?_⟩
  simpa only [heq a ⟨le_rfl, hab⟩ p, heq t ht p] using aR1 t ht p p.property
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
theorem zGF
    {ι E F : Type*} [Finite ι] [Qa E] [Qc Real E]
    [FiniteDimensional Real E] [Qa F] [Qc Real F]
    (K : ι → Set E) (hK : ∀ i, Qf (K i))
    (hpair : Pairwise (fun i j => Disjoint (K i) (K j)))
    (V : ι → E → F) (hV : ∀ i, Qi Real ∞ (V i))
    (hVc : ∀ i, Qg (V i)) :
    ∃ W : E → F, Qi Real ∞ W ∧ Qg W ∧
      ∀ i x, x ∈ K i → W x = V i x := by
  classical
  let := Fintype.ofFinite ι
  have aix (i : ι) : ∃ χ : E → Real, Qi Real ∞ χ ∧
      (∀ x ∈ K i, χ x = 1) ∧ ∀ j, j ≠ i → ∀ x ∈ K j, χ x = 0 := by
    let J := Finset.univ.erase i
    let O := ⋃ j ∈ J, K j
    have hO : IsClosed O := J.finite_toSet.isClosed_biUnion (fun j _ => (hK j).isClosed)
    have hdis : Disjoint O (K i) := by
      apply Set.disjoint_left.mpr
      intro x hx hxi
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
      exact Set.disjoint_left.mp (hpair (Finset.mem_erase.mp hj).1) hxj hxi
    obtain ⟨χ, hzero, hone, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
      𝓘(Real, E) hO (hK i).isClosed hdis (n := ⊤)
    refine ⟨χ, χ.contMDiff.contDiff, fun x hx => hone.self_of_nhdsSet x hx, ?_⟩
    intro j hji x hx
    apply hzero.self_of_nhdsSet
    exact mem_iUnion_of_mem j (mem_iUnion_of_mem (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hx)
  choose χ hχ hone hzero using aix
  let W : E → F := fun x => ∑ i, χ i x • V i x
  refine ⟨W, ContDiff.sum (fun i _ => (hχ i).smul (hV i)), ?_, ?_⟩
  · have hfun : W = ∑ i, χ i • V i := by
      funext x
      simp only [W, Finset.sum_apply, Pi.smul_apply']
    rw [hfun]
    exact HasCompactSupport.finset_sum (fun i _ => (hVc i).smul_left)
  · intro j x hx
    dsimp only [W]
    rw [Finset.sum_eq_single j]
    · rw [hone j x hx, one_smul]
    · intro i _ hij
      rw [hzero i j hij.symm x hx, zero_smul]
    · simp
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
variable {E : Type*} [Qa E] [Qc Real E]
  [FiniteDimensional Real E]
theorem f3B
    {a b : Real} {K : Set E} (hK : Qf K)
    (G : Real × E -> E) (hG : Qi Real ∞ G)
    (hinj : ∀ t ∈ Icc a b, InjOn (fun x => G (t, x)) K)
    (hder : ∀ t ∈ Icc a b, ∀ x ∈ K,
      Function.Bijective (fderiv Real (fun y => G (t, y)) x)) :
    ∃ e : Qb (Real × E) (Real × E),
      Icc a b ×ˢ K ⊆ e.source ∧
      EqOn e (fun z => (z.1, G z)) e.source ∧
      Qk 𝓘(Real, Real × E) 𝓘(Real, Real × E) ∞ e e.source ∧
      Qk 𝓘(Real, Real × E) 𝓘(Real, Real × E) ∞ e.symm e.target := by
  let H : Real × E -> Real × E := fun z => (z.1, G z)
  have hH : Qi Real ∞ H := contDiff_fst.prodMk hG
  have zGf (t : Real) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ K) :
      Function.Bijective (fderiv Real H (t, x)) := by
    have hderiv : fderiv Real H (t, x) =
        (ContinuousLinearMap.fst Real Real E).prod (fderiv Real G (t, x)) := by
      change fderiv Real (fun z : Real × E => (z.1, G z)) (t, x) = _
      have h := ((contDiff_fst (𝕜 := Real) (n := ∞)).differentiable (by simp)
        (t, x)).fderiv_prodMk (hG.differentiable (by simp) (t, x))
      rwa [fderiv_fst] at h
    have htime (u : Real × E) : (fderiv Real H (t, x) u).1 = u.1 := by
      rw [hderiv]
      rfl
    have aJ1 (v : E) :
        (fderiv Real H (t, x) (0, v)).2 = fderiv Real (fun y => G (t, y)) x v := by
      have h := ((hG.differentiable (by simp) (t, x)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right t x)).fderiv
      rw [hderiv]
      have hv := congrArg (fun L : E →L[Real] E => L v) h.symm
      change fderiv Real G (t, x) (0, v) = fderiv Real (fun y => G (t, y)) x v at hv
      simpa using hv
    have hi : Function.Injective (fderiv Real H (t, x)) := by
      intro u v huv
      have fO : u.1 = v.1 := by
        simpa only [htime] using congrArg Prod.fst huv
      have hzero : fderiv Real H (t, x) (0, u.2 - v.2) = 0 := by
        have he : (0, u.2 - v.2) = u - v := by ext <;> simp [fO]
        rw [he, map_sub, huv, sub_self]
      have kJ : u.2 - v.2 = 0 := (hder t ht x hx).1 (by
        simpa only [aJ1, Prod.snd_zero, map_zero] using congrArg Prod.snd hzero)
      exact Prod.ext fO (sub_eq_zero.mp kJ)
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  have c98 : InjOn H (Icc a b ×ˢ K) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩ ⟨s, y⟩ ⟨_, hy⟩ heq
    have hts : t = s := congrArg Prod.fst heq
    subst s
    exact Prod.ext rfl (hinj t ht hx hy (congrArg Prod.snd heq))
  obtain ⟨e, he, _, heq, hes, hei⟩ :=
    Poincare.c0q (isCompact_Icc.prod hK) c98
      (fun z hz => gOp hH
        (zGf z.1 hz.1 z.2 hz.2))
  exact ⟨e, he, heq, hes, hei⟩
theorem qs4
    {a b : Real} {K : Set E} (hK : Qf K)
    (G : Real × E -> E) (hG : Qi Real ∞ G)
    (hinj : ∀ t ∈ Icc a b, InjOn (fun x => G (t, x)) K)
    (hder : ∀ t ∈ Icc a b, ∀ x ∈ K,
      Function.Bijective (fderiv Real (fun y => G (t, y)) x)) :
    ∃ dQ : Real -> Qj 𝓘(Real, E) 𝓘(Real, E) E E ∞,
      (∀ x, dQ a x = x) ∧
      Qi Real ∞ (fun p : Real × E => dQ p.1 p.2) ∧
      (∃ S : Set E, Qf S ∧ ∀ t x, x ∉ S -> dQ t x = x) ∧
      ∀ t ∈ Icc a b, ∀ x ∈ K, dQ t (G (a, x)) = G (t, x) := by
  obtain ⟨e, he, heq, _, hei⟩ :=
    f3B hK G hG hinj hder
  exact j5A hK G hG e he hei
    (fun t ht x hx => heq (he ⟨ht, hx⟩))
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
variable {E : Type*} [Qa E] [Qc Real E]
  [FiniteDimensional Real E]
theorem zG3
    (l : E →L[Real] Real) (v : E) (hlv : l v = 1) (c : Real)
    (F : Qj 𝓘(Real, E) 𝓘(Real, E) E E ∞)
    (hF : EqOn F id {x | c ≤ l x}) {K : Set E} (hK : Qf K)
    (m : E →L[Real] Real) (aj7 : ∀ x, m (F x) = m x) :
    ∃ S : Set E, Qf S ∧
      ∃ G : Qj 𝓘(Real, E) 𝓘(Real, E) E E ∞,
        (∀ x ∉ S, G x = x) ∧ EqOn G id {x | c ≤ l x} ∧
        (∀ x, m (G x) = m x) ∧ EqOn G F K := by
  obtain ⟨a, ha⟩ := (hK.image l.continuous).bddBelow
  let σ : Real → Real := fun t => max 0 (c - a) * (t - 1) ^ 2
  have hσ : Qi Real ∞ σ := contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  have a6u (t : Real) : 0 ≤ σ t := mul_nonneg (le_max_left _ _) (sq_nonneg _)
  let T (t : Real) : Qj 𝓘(Real, E) 𝓘(Real, E) E E ∞ := {
    toEquiv := Equiv.addRight (σ t • v)
    contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
    contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  let Φ (t : Real) := ((T t).trans F).trans (T t).symm
  have hΦ (t : Real) (x : E) : Φ t x = F (x + σ t • v) - σ t • v := by
    change F (x + σ t • v) + -(σ t • v) = _
    rw [sub_eq_add_neg]
  have lGz : Qi Real ∞ (fun z : Real × E => Φ z.1 z.2) := by
    change ContDiff Real ∞ (fun z : Real × E => F (z.2 + σ z.1 • v) + -(σ z.1 • v))
    exact (F.contMDiff.contDiff.comp (contDiff_snd.add
      ((hσ.comp contDiff_fst).smul contDiff_const))).add
        (((hσ.comp contDiff_fst).smul contDiff_const).neg)
  have zG4 : Qi Real ∞ (fun z : Real × E => (Φ z.1).symm z.2) := by
    change ContDiff Real ∞ (fun z : Real × E => F.symm (z.2 + σ z.1 • v) + -(σ z.1 • v))
    exact (F.symm.contMDiff.contDiff.comp (contDiff_snd.add
      ((hσ.comp contDiff_fst).smul contDiff_const))).add
        (((hσ.comp contDiff_fst).smul contDiff_const).neg)
  have hzero (x : E) (hx : x ∈ K) : Φ 0 x = x := by
    have hml : a ≤ l x := ha (mem_image_of_mem l hx)
    have hshift : c ≤ l (x + σ 0 • v) := by
      rw [map_add, map_smul, hlv]
      simp only [σ, zero_sub, neg_one_sq, mul_one, smul_eq_mul]
      linarith [le_max_right (0 : Real) (c - a)]
    rw [hΦ, hF hshift, id_eq, add_sub_cancel_right]
  have aX7 (t : Real) (x : E) (hx : x ∈ {x | c ≤ l x}) : Φ t x = x := by
    have hshift : c ≤ l (x + σ t • v) := by
      rw [map_add, map_smul, hlv, smul_eq_mul, mul_one]
      exact hx.trans (le_add_of_nonneg_right (a6u t))
    rw [hΦ, hF hshift, id_eq, add_sub_cancel_right]
  have oW (t : Real) (x : E) : m (Φ t x) = m x := by
    rw [hΦ, map_sub, aj7, map_add, add_sub_cancel_right]
  obtain ⟨S, hS, _, G, hfix, nT, zG5, hagree⟩ :=
    zG6
      Φ lGz zG4 hK
      isOpen_univ (fun _ _ _ _ => mem_univ _) hzero aX7 m oW
  refine ⟨S, hS, G, hfix, nT, zG5, ?_⟩
  intro x hx
  have hh := hagree hx
  simpa only [hΦ, σ, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
    zero_smul, add_zero, sub_zero] using hh
theorem j63
    (l : E →L[Real] Real) (v : E) (hlv : l v = 1) (c : Real)
    (F : Qj 𝓘(Real, E) 𝓘(Real, E) E E ∞)
    (hF : EqOn F id {x | c ≤ l x}) {K : Set E} (hK : Qf K) :
    ∃ S : Set E, Qf S ∧
      ∃ G : Qj 𝓘(Real, E) 𝓘(Real, E) E E ∞,
        (∀ x ∉ S, G x = x) ∧ EqOn G id {x | c ≤ l x} ∧ EqOn G F K := by
  obtain ⟨S, hS, G, hfix, kF, _, hagree⟩ :=
    zG3
      l v hlv c F hF hK 0 (by simp)
  exact ⟨S, hS, G, hfix, kF, hagree⟩
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Qd Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
private def frj (s : Real) : Real :=
  Real.smoothTransition (4 * s ^ 2 - 2)
private theorem mtz {s : Real} (hs : s ^ 2 ≤ 1 / 2) :
    frj s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
private theorem zI2 {s : Real} (hs : 3 / 4 ≤ s ^ 2) :
    frj s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
private def cUw (s : Real) : Real :=
  (1 - frj s) * (1 - s ^ 2) + frj s * s ^ 2
private theorem qt7 (s : Real) :
    1 / 4 ≤ cUw s := by
  have ha0 : 0 ≤ frj s := Real.smoothTransition.nonneg _
  have ha1 : frj s ≤ 1 := Real.smoothTransition.le_one _
  by_cases h0 : s ^ 2 ≤ 1 / 2
  · simp only [cUw, mtz h0,
      sub_zero, one_mul, zero_mul, add_zero]
    linarith
  by_cases h1 : 3 / 4 ≤ s ^ 2
  · simp only [cUw, zI2 h1,
      sub_self, zero_mul, one_mul, zero_add]
    linarith
  have hB := mul_nonneg (sub_nonneg.mpr ha1) (show 0 ≤ 1 - s ^ 2 - 1 / 4 by linarith)
  have hC := mul_nonneg ha0 (show 0 ≤ s ^ 2 - 1 / 4 by linarith)
  dsimp only [cUw]
  nlinarith
private theorem f3G (s : Real) :
    0 < cUw s := by
  linarith [qt7 s]
private theorem zI3 (s : Real) :
    1 - s ^ 2 ≤ cUw s := by
  by_cases h0 : s ^ 2 ≤ 1 / 2
  · simp [cUw, mtz h0]
  have ha0 : 0 ≤ frj s := Real.smoothTransition.nonneg _
  have h := mul_nonneg ha0 (show 0 ≤ 2 * s ^ 2 - 1 by linarith)
  dsimp only [cUw]
  nlinarith
def aKu (v : E3) (p : S2) : Real :=
  (Real.sqrt (cUw (inner Real v (p : E3))))⁻¹
theorem ciu (v : E3) (p : S2) :
    0 < aKu v p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (f3G _))
theorem zI4 (v : E3) (p : S2) :
    aKu v p ≤ 2 := by
  have hs : 1 / 2 ≤ Real.sqrt (cUw (inner Real v (p : E3))) := by
    have h := qt7 (inner Real v (p : E3))
    have heq := Real.sq_sqrt (f3G (inner Real v (p : E3))).le
    nlinarith [Real.sqrt_nonneg (cUw (inner Real v (p : E3)))]
  dsimp only [aKu]
  rw [← one_div, div_le_iff₀ (Real.sqrt_pos.mpr (f3G _))]
  linarith
theorem gOv (v : E3) :
    Ql (𝓡 2) 𝓘(Real, Real) ∞ (aKu v) := by
  have hh : Ql (𝓡 2) 𝓘(Real, Real) ∞ (fun p : S2 => inner Real v (p : E3)) :=
    (innerSL Real v).contMDiff.comp (fun p => contMDiff_coe_sphere (n := 2) p)
  have ha : Ql (𝓡 2) 𝓘(Real, Real) ∞
      (fun p : S2 => frj (inner Real v (p : E3))) :=
    Real.smoothTransition.contDiff.contMDiff.comp
      ((contMDiff_const.mul (hh.pow 2)).sub contMDiff_const)
  have hD : Ql (𝓡 2) 𝓘(Real, Real) ∞
      (fun p : S2 => cUw (inner Real v (p : E3))) :=
    ((contMDiff_const.sub ha).mul (contMDiff_const.sub (hh.pow 2))).add
      (ha.mul (hh.pow 2))
  have hs : Ql (𝓡 2) 𝓘(Real, Real) ∞
      (fun p : S2 => Real.sqrt (cUw (inner Real v (p : E3)))) := by
    intro p
    exact (Real.contDiffAt_sqrt (f3G _).ne').contMDiffAt.comp p (hD p)
  exact hs.inv₀ (fun p => (Real.sqrt_pos.mpr (f3G _)).ne')
theorem gOu (v : E3) (p : S2)
    (hp : |inner Real v (p : E3)| ≤ 1 / 2) :
    aKu v p = (Real.sqrt (1 - inner Real v (p : E3) ^ 2))⁻¹ := by
  have hsq : inner Real v (p : E3) ^ 2 ≤ 1 / 2 := by
    have := (sq_le_sq₀ (abs_nonneg (inner Real v (p : E3)))
      (by norm_num : (0 : Real) ≤ 1 / 2)).mpr hp
    nlinarith [sq_abs (inner Real v (p : E3))]
  simp [aKu, cUw, mtz hsq]
theorem iIK (v : E3) (hv : ‖v‖ = 1) (p : S2) :
    ‖(Hemisphere.Plane v).orthogonalProjectionOnto
      (aKu v p • (p : E3))‖ ≤ 1 := by
  have hvv : inner Real v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hpp : inner Real (p : E3) p = 1 := by simp
  have r8 : ‖(Hemisphere.Plane v).orthogonalProjectionOnto (p : E3)‖ ^ 2 =
      1 - inner Real v (p : E3) ^ 2 := by
    change ‖((Hemisphere.Plane v).orthogonalProjectionOnto (p : E3) : E3)‖ ^ 2 = _
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton Real hv, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      hvv, hpp, real_inner_comm (p : E3) v]
    ring
  have hnorm : ‖(Hemisphere.Plane v).orthogonalProjectionOnto (p : E3)‖ ≤
      Real.sqrt (cUw (inner Real v (p : E3))) := by
    have hs := Real.sq_sqrt (f3G (inner Real v (p : E3))).le
    have hh := zI3 (inner Real v (p : E3))
    nlinarith [norm_nonneg ((Hemisphere.Plane v).orthogonalProjectionOnto (p : E3)),
      Real.sqrt_nonneg (cUw (inner Real v (p : E3)))]
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (ciu v p)]
  calc
    _ ≤ aKu v p *
        Real.sqrt (cUw (inner Real v (p : E3))) :=
      mul_le_mul_of_nonneg_left hnorm (ciu v p).le
    _ = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr (f3G _)).ne'
theorem mtA (v : E3) (hv : ‖v‖ = 1) (p : S2) :
    |inner Real v (aKu v p • (p : E3))| ≤ 2 := by
  have hh : |inner Real v (p : E3)| ≤ 1 := by
    simpa [hv] using abs_real_inner_le_norm v (p : E3)
  rw [inner_smul_right, abs_mul, abs_of_pos (ciu v p)]
  calc
    _ ≤ aKu v p * 1 :=
      mul_le_mul_of_nonneg_left hh (ciu v p).le
    _ ≤ 2 := by simpa using zI4 v p
theorem qt2 (v : E3) (hv : ‖v‖ = 1) :
    ∃ F : Qj (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∃ K : Set E3, Qf K ∧ ∀ x ∉ K, F x = x) ∧
      (∀ p : S2, F p = aKu v p • (p : E3)) ∧
      (∀ p : S2, ‖(Hemisphere.Plane v).orthogonalProjectionOnto (F p)‖ ≤ 1) ∧
      (∀ p : S2, |inner Real v (F p)| ≤ 2) := by
  obtain ⟨F, hsupport, hF⟩ := qs7 (aKu v)
    (gOv v) (ciu v)
  refine ⟨F, hsupport, hF, ?_, ?_⟩
  · intro p
    rw [hF]
    exact iIK v hv p
  · intro p
    rw [hF]
    exact mtA v hv p
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
variable {E : Type*} [Qa E] [Qc Real E]
  [FiniteDimensional Real E]
theorem qyG
    (α b : E → Real) (hb : Qi Real ∞ b) (hbc : Qg b)
    (hα : Qm α (tsupport b))
    {O : Set (E × Real)} (hO : IsOpen O)
    (htrace : ∀ x ∈ tsupport b, ∀ t ∈ Icc (0 : Real) 1,
      (x, α x + t * b x) ∈ O) :
    ∃ K : Set (E × Real), Qf K ∧ K ⊆ O ∧
      ∃ F : Qj 𝓘(Real, E × Real) 𝓘(Real, E × Real)
          (E × Real) (E × Real) ∞,
        (∀ p, (F p).1 = p.1) ∧
        (∀ p ∉ K, F p = p) ∧
        ∀ x, F (x, α x) = (x, α x + b x) := by
  let T : Set (E × Real) :=
    (fun p : E × Real => (p.1, α p.1 + p.2 * b p.1)) '' (tsupport b ×ˢ Icc 0 1)
  have hT : Qf T := (hbc.prod isCompact_Icc).image_of_continuousOn
    (continuousOn_fst.prodMk ((hα.comp continuousOn_fst (fun _ hp => hp.1)).add
      (continuousOn_snd.mul (hb.continuous.comp continuous_fst).continuousOn)))
  have hTO : T ⊆ O := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact htrace x hx t ht
  obtain ⟨K, hK, hTK, hKO⟩ := exists_compact_between hT hO hTO
  obtain ⟨χ, hχ, bsI, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(Real, E × Real)
      hT.isClosed hTK (n := ⊤)
  let V : E × Real → E × Real := fun p => (0, χ p * b p.1)
  have hV : Qi Real ∞ V :=
    contDiff_const.prodMk (χ.contMDiff.contDiff.mul (hb.comp contDiff_fst))
  have bWj (p : E × Real) (hp : p ∉ K) : V p = 0 := by
    simp [V, bsI p hp]
  have iHi (x : E) (t : Real) (ht : t ∈ Icc (0 : Real) 1) :
      V (x, α x + t * b x) = (0, b x) := by
    by_cases hx : x ∈ tsupport b
    · have hmem : (x, α x + t * b x) ∈ T := ⟨(x, t), ⟨hx, ht⟩, rfl⟩
      simp only [V, hχ.self_of_nhdsSet _ hmem, one_mul]
    · simp [V, image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨Φ, hi, hs, ho, hfix⟩ :=
    dr6
      (fun p : Real × (E × Real) => V p.2) (hV.comp contDiff_snd) hK
      (fun _ p hp => bWj p hp)
  have fO (s t : Real) (p : E × Real) : (Φ s t p).1 = p.1 := by
    have hd (r : Real) : HasDerivAt (fun r => (Φ s r p).1) 0 r := by
      exact (ContinuousLinearMap.fst Real E Real).hasFDerivAt.comp_hasDerivAt r
        (ho s p r)
    have he := is_const_of_deriv_eq_zero
      (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t s
    simpa only [hi] using he
  have hVc : Qg V := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_contra hn
    exact hp (bWj p hn)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hVc hV (by simp)
  refine ⟨K, hK, hKO, Φ 0 1, fO 0 1, hfix 0 1, ?_⟩
  intro x
  have hd (t : Real) : HasDerivAt (fun r : Real => (x, α x + r * b x)) (0, b x) t := by
    simpa using (hasDerivAt_const t x).prodMk
      (((hasDerivAt_id t).mul_const (b x)).const_add (α x))
  have he := ODE_solution_unique (v := fun _ => V) (fun _ => hL)
    (f := fun t => Φ 0 t (x, α x)) (g := fun t : Real => (x, α x + t * b x))
    ((hs 0).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun t _ => (ho 0 (x, α x) t).hasDerivWithinAt)
    (continuous_const.prodMk (continuous_const.add
      (continuous_id.mul continuous_const))).continuousOn
    (fun t ht => by
      rw [iHi x t ⟨ht.1, ht.2.le⟩]
      exact (hd t).hasDerivWithinAt)
    (by simp only [hi, zero_mul, add_zero])
  simpa only [one_mul] using he (show (1 : Real) ∈ Icc 0 1 by simp)
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Compression
variable {E : Type*} [Qa E] [Qc Real E]
  [FiniteDimensional Real E]
theorem zzc
    (b : E → Real) (hb : Qi Real ∞ b) (hbc : Qg b)
    {O : Set (E × Real)} (hO : IsOpen O)
    (htrace : ∀ x ∈ tsupport b, ∀ t ∈ Icc (0 : Real) 1, (x, t * b x) ∈ O) :
    ∃ K : Set (E × Real), Qf K ∧ K ⊆ O ∧
      ∃ Φ : Real → Qj 𝓘(Real, E × Real) 𝓘(Real, E × Real)
          (E × Real) (E × Real) ∞,
        (∀ p, Φ 0 p = p) ∧
        Qi Real ∞ (fun z : Real × (E × Real) => Φ z.1 z.2) ∧
        (∀ t p, (Φ t p).1 = p.1) ∧
        (∀ t p, p ∉ K → Φ t p = p) ∧
        ∀ x, Φ 1 (x, 0) = (x, b x) := by
  let T : Set (E × Real) :=
    (fun p : E × Real => (p.1, p.2 * b p.1)) '' (tsupport b ×ˢ Icc 0 1)
  have hT : Qf T := (hbc.prod isCompact_Icc).image
    (continuous_fst.prodMk (continuous_snd.mul (hb.continuous.comp continuous_fst)))
  have hTO : T ⊆ O := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact htrace x hx t ht
  obtain ⟨K, hK, hTK, hKO⟩ := exists_compact_between hT hO hTO
  obtain ⟨oF, alb, c7N, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(Real, E × Real)
      hT.isClosed hTK (n := ⊤)
  let V : E × Real → E × Real := fun p => (0, oF p * b p.1)
  have hV : Qi Real ∞ V :=
    contDiff_const.prodMk (oF.contMDiff.contDiff.mul (hb.comp contDiff_fst))
  have bWj (p : E × Real) (hp : p ∉ K) : V p = 0 := by
    simp [V, c7N p hp]
  have iHi (x : E) (t : Real) (ht : t ∈ Icc (0 : Real) 1) :
      V (x, t * b x) = (0, b x) := by
    by_cases hx : x ∈ tsupport b
    · have hmem : (x, t * b x) ∈ T := ⟨(x, t), ⟨hx, ht⟩, rfl⟩
      simp only [V, alb.self_of_nhdsSet _ hmem, one_mul]
    · simp [V, image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨Φ, hi, hs, ho, hfix⟩ :=
    dr6
      (fun p : Real × (E × Real) => V p.2) (hV.comp contDiff_snd) hK
      (fun _ p hp => bWj p hp)
  have fO (s t : Real) (p : E × Real) : (Φ s t p).1 = p.1 := by
    have hd (r : Real) : HasDerivAt (fun r => (Φ s r p).1) 0 r := by
      exact (ContinuousLinearMap.fst Real E Real).hasFDerivAt.comp_hasDerivAt r
        (ho s p r)
    have he := is_const_of_deriv_eq_zero
      (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t s
    simpa only [hi] using he
  have hVc : Qg V := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_contra hn
    exact hp (bWj p hn)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hVc hV (by simp)
  refine ⟨K, hK, hKO, Φ 0, hi 0, hs 0, fO 0, hfix 0, ?_⟩
  intro x
  have hd (t : Real) : HasDerivAt (fun r : Real => (x, r * b x)) (0, b x) t := by
    simpa using (hasDerivAt_const t x).prodMk ((hasDerivAt_id t).mul_const (b x))
  have he := ODE_solution_unique (v := fun _ => V) (fun _ => hL)
    (f := fun t => Φ 0 t (x, 0)) (g := fun t : Real => (x, t * b x))
    ((hs 0).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun t _ => (ho 0 (x, 0) t).hasDerivWithinAt)
    (continuous_const.prodMk (continuous_id.mul continuous_const)).continuousOn
    (fun t ht => by
      rw [iHi x t ⟨ht.1, ht.2.le⟩]
      exact (hd t).hasDerivWithinAt)
    (by simp only [hi, zero_mul])
  simpa only [one_mul] using he (show (1 : Real) ∈ Icc 0 1 by simp)
end Poincare.Manifold.kG.akl.Compression
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)]
theorem qoS
    (o : Orientation ℝ E (Fin 2)) (q0 : sphere (0 : E) 1)
    (c : ℝ → sphere (0 : E) 1 → E)
    (hc : Ql (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × sphere (0 : E) 1 => c p.1 p.2))
    {a b : ℝ} (hab : a ≤ b)
    (hi : ∀ t ∈ Icc a b, Injective (c t))
    (hm : ∀ t ∈ Icc a b, ∀ q : sphere (0 : E) 1,
      Injective (mfderiv (𝓡 1) 𝓘(ℝ, E) (c t) q)) :
    ∃ dQ : ℝ → Qj 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      (∀ x, dQ a x = x) ∧
      Qi ℝ ∞ (fun p : ℝ × E => dQ p.1 p.2) ∧
      (∃ S : Set E, Qf S ∧ ∀ t x, x ∉ S → dQ t x = x) ∧
      ∀ t ∈ Icc a b, ∀ q : sphere (0 : E) 1, dQ t (c a q) = c t q := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [show Module.finrank ℝ E = 2 from Fact.out]
    norm_num)
  obtain ⟨m, hm0, w, hw0, _, T, hs, he, hT, hInv⟩ :=
    qnM o q0 c hc hab hi hm
  have hsource : Icc a b ×ˢ sphere (0 : E) 1 ⊆ T.source := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [hs]
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    change |‖x‖ - 1| < w
    rw [show ‖x‖ = 1 from norm_eq_of_mem_sphere ⟨x, hx⟩]
    simpa using hw0
  obtain ⟨G, V, hG, _, hKV, _, hEq⟩ :=
    Poincare.Analysis.do3
      (isCompact_Icc.prod (isCompact_sphere (0 : E) 1)) T.open_source hsource
      (fun p : ℝ × E => (T p).2) hT.snd
  have hGc (t : ℝ) (ht : t ∈ Icc a b) (q : sphere (0 : E) 1) :
      G (t, (q : E)) = c t q := by
    rw [hEq (hKV ⟨ht, q.property⟩)]
    change (T (t, (q : E))).2 = c t q
    rw [he]
    exact iGY o q0 c t q
  have hagree : ∀ t ∈ Icc a b, ∀ x ∈ sphere (0 : E) 1,
      T (t, x) = (t, G (t, x)) := by
    intro t ht x hx
    rw [he, hGc t ht ⟨x, hx⟩, iGY o q0 c t ⟨x, hx⟩]
  obtain ⟨dQ, bi2, cDb, zwJ, zwK⟩ :=
    j5A (isCompact_sphere (0 : E) 1)
      G hG T hsource hInv.contMDiffOn hagree
  refine ⟨dQ, bi2, cDb, zwJ, ?_⟩
  intro t ht q
  simpa only [hGc a ⟨le_rfl, hab⟩ q, hGc t ht q] using
    zwK t ht (q : E) q.property
end Poincare.Manifold.kG.Plane
end
section
open Set Geometry
namespace ContinuousAffineMap
theorem qSk
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E]
    (a b : E →ᴬ[ℝ] ℝ) (v w : E)
    (hav : a.contLinear v = 1) (hbv : b.contLinear v = 0)
    (haw : a.contLinear w = 0) (hbw : b.contLinear w = 1) :
    ∃ H : E ≃ₜ E, H.toOpenPartialHomeomorph ∈ jz E ∧
      (∀ y, a (H y) = max (a y) (b y)) ∧
      (∀ y, b (H y) = b y - a y) ∧
      (∀ y, a y = 0 → b y = 0 → H y = y) ∧
      (∀ y, (0 ≤ a y ∨ 0 ≤ b y) ↔ 0 ≤ a (H y)) ∧
      ∀ y, a (H y) = 0 ↔
        (a y = 0 ∧ b y ≤ 0) ∨ (b y = 0 ∧ a y ≤ 0) := by
  have kmE : (-a).contLinear (-v) = 1 := by
    change -a.contLinear (-v) = 1
    rw [map_neg, neg_neg, hav]
  have m17 : (-b).contLinear (-v) = 0 := by
    change -b.contLinear (-v) = 0
    rw [map_neg, neg_neg, hbv]
  have m19 : (-a).contLinear (-w) = 0 := by
    change -a.contLinear (-w) = 0
    rw [map_neg, neg_neg, haw]
  have hbnw : (-b).contLinear (-w) = 1 := by
    change -b.contLinear (-w) = 1
    rw [map_neg, neg_neg, hbw]
  obtain ⟨H, apQ, hmin, hdiff, hfix, _, _, _⟩ :=
    (-a).gWF (-b) (-v) (-w) kmE m17 m19 hbnw
  have hmax (y : E) : a (H y) = max (a y) (b y) := by
    have h := hmin y
    change -a (H y) = min (-a y) (-b y) at h
    rw [min_neg_neg] at h
    exact neg_injective h
  refine ⟨H, apQ, hmax, ?_, ?_, ?_, ?_⟩
  · intro y
    have h := hdiff y
    change -b (H y) = -b y - -a y at h
    linarith
  · intro y hay hby
    exact hfix y (by simp only [neg_apply, hay, neg_zero])
      (by simp only [neg_apply, hby, neg_zero])
  · intro y
    rw [hmax]
    exact le_max_iff.symm
  · intro y
    rw [hmax, max_eq_iff]
    constructor
    · rintro (⟨ha, hba⟩ | ⟨hb, hab⟩)
      · exact Or.inl ⟨ha, by simpa only [ha] using hba⟩
      · exact Or.inr ⟨hb, by simpa only [hb] using hab⟩
    · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
      · exact Or.inl ⟨ha, by simpa only [ha] using hb⟩
      · exact Or.inr ⟨hb, by simpa only [hb] using ha⟩
end ContinuousAffineMap
end
section
open Set Geometry
namespace Geometry
theorem e5.qSS
    {E X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qe X]
    {e : ι → Qb X E} {f : ℝ → X}
    (hf : e5 e f (Icc (0 : ℝ) 1))
    (hi : InjOn f (Icc (0 : ℝ) 1))
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (B : Qb X E)
    (lV : ∀ i, (e i).symm.trans B ∈ jz E)
    (hxB : f a ∈ B.source) (hzero : B (f a) = 0) :
    ∃ u v : E, u ≠ 0 ∧ v ≠ 0 ∧ (∀ c : ℝ, 0 < c → u ≠ c • v) ∧
      ∃ δm ∈ Ioo (0 : ℝ) 1, ∃ δp ∈ Ioo (0 : ℝ) 1,
        MapsTo (fun t => f (a - a * t)) (Icc 0 δm) B.source ∧
        MapsTo (fun t => f (a + (1 - a) * t)) (Icc 0 δp) B.source ∧
        (∀ t ∈ Icc 0 δm, B (f (a - a * t)) = t • u) ∧
        ∀ t ∈ Icc 0 δp, B (f (a + (1 - a) * t)) = t • v := by
  let Am : ℝ →ᴬ[ℝ] ℝ :=
    ContinuousAffineMap.const ℝ ℝ a - a • ContinuousAffineMap.id ℝ ℝ
  let Ap : ℝ →ᴬ[ℝ] ℝ :=
    ContinuousAffineMap.const ℝ ℝ a + (1 - a) • ContinuousAffineMap.id ℝ ℝ
  have hAm : MapsTo Am (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro t ht
    change a - a * t ∈ Icc (0 : ℝ) 1
    constructor <;> nlinarith [ht.1, ht.2, ha.1, ha.2]
  have hAp : MapsTo Ap (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro t ht
    change a + (1 - a) * t ∈ Icc (0 : ℝ) 1
    constructor <;> nlinarith [ht.1, ht.2, ha.1, ha.2]
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 from zero_lt_one)
  have hPL (A : ℝ →ᴬ[ℝ] ℝ) (hA : MapsTo A (Icc 0 1) (Icc 0 1)) :
      e5 e (f ∘ A) (Icc (0 : ℝ) 1) := by
    rw [← hKs]
    exact hf.afH K hK
      ((K.wY A).afb hK)
      (fun _ ht => hA (hKs.subset ht))
  have him : InjOn (f ∘ Am) (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    have heq := hi (hAm hs) (hAm ht) hst
    change a - a * s = a - a * t at heq
    exact (mul_left_cancel₀ ha.1.ne') (by linarith)
  have hip : InjOn (f ∘ Ap) (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    have heq := hi (hAp hs) (hAp ht) hst
    change a + (1 - a) * s = a + (1 - a) * t at heq
    exact (mul_left_cancel₀ (sub_pos.mpr ha.2).ne') (by linarith)
  have hm0 : (f ∘ Am) 0 = f a := by
    change f (a - a * 0) = f a
    simp
  have hp0 : (f ∘ Ap) 0 = f a := by
    change f (a + (1 - a) * 0) = f a
    simp
  obtain ⟨u, hu, δm, hδm, egI, egK⟩ :=
    (hPL Am hAm).iOO him B lV
      (by simpa only [hm0] using hxB) (by simpa only [hm0] using hzero)
  obtain ⟨v, hv, δp, hδp, egJ, egL⟩ :=
    (hPL Ap hAp).iOO hip B lV
      (by simpa only [hp0] using hxB) (by simpa only [hp0] using hzero)
  refine ⟨u, v, hu, hv, ?_, δm, hδm, δp, hδp, egI, egJ, egK, egL⟩
  intro c hc huv
  let s : ℝ := min (δm / 2) (δp / (2 * c))
  have hs : 0 < s := lt_min (by linarith [hδm.1])
    (div_pos hδp.1 (mul_pos zero_lt_two hc))
  have hsm : s ≤ δm := (min_le_left _ _).trans (by linarith [hδm.1])
  have hsp : c * s ≤ δp := by
    have z8 : s ≤ δp / (2 * c) := min_le_right _ _
    have hbound := (le_div_iff₀ (mul_pos zero_lt_two hc)).mp z8
    nlinarith [mul_pos hc hs]
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.le, hsm.trans hδm.2.le⟩
  have mJp : c * s ∈ Icc (0 : ℝ) 1 :=
    ⟨(mul_pos hc hs).le, hsp.trans hδp.2.le⟩
  have jU : B ((f ∘ Am) s) = B ((f ∘ Ap) (c * s)) := by
    rw [egK s ⟨hs.le, hsm⟩, egL (c * s) ⟨(mul_pos hc hs).le, hsp⟩,
      huv, smul_smul, mul_comm s c]
  have heq := hi (hAm hsI) (hAp mJp)
    (B.injOn (egI ⟨hs.le, hsm⟩) (egJ ⟨(mul_pos hc hs).le, hsp⟩) jU)
  change a - a * s = a + (1 - a) * (c * s) at heq
  nlinarith [mul_pos ha.1 hs, mul_pos (sub_pos.mpr ha.2) (mul_pos hc hs)]
end Geometry
end
section
open Set Metric
namespace OpenPartialHomeomorph
theorem f7a
    {X E : Type*} [Qe X] [T2Space X]
    [Qa E] [Qc ℝ E]
    (B : Qb X E) {f : ℝ → X}
    (hf : Qm f (Icc (0 : ℝ) 1)) (hi : InjOn f (Icc (0 : ℝ) 1))
    (hxB : f 0 ∈ B.source) (hzero : B (f 0) = 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {d : E} (hd : d ≠ 0)
    (hmap : MapsTo f (Icc 0 δ) B.source)
    (oA : ∀ t ∈ Icc 0 δ, B (f t) = t • d)
    {W : Set X} (hW : IsOpen W) (hxW : f 0 ∈ W) :
    ∃ U : Set X, IsOpen U ∧ f 0 ∈ U ∧ U ⊆ B.source ∩ W ∧
      ∀ x ∈ U, x ∈ f '' Icc (0 : ℝ) 1 ↔ ∃ t : ℝ, 0 ≤ t ∧ B x = t • d := by
  let T : Set X := f '' Icc (δ / 2) 1
  have hTI : Icc (δ / 2) 1 ⊆ Icc (0 : ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hT : Qf T := isCompact_Icc.image_of_continuousOn (hf.mono hTI)
  have hxT : f 0 ∉ T := by
    rintro ⟨t, ht, hft⟩
    have ht0 := hi (hTI ht) ⟨le_rfl, zero_le_one⟩ hft
    linarith [ht.1]
  have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let r : ℝ := (δ / 2) * ‖d‖
  have hr : 0 < r := mul_pos (by linarith) hnorm
  let U : Set X := ((B.source ∩ B ⁻¹' ball 0 r) ∩ W) ∩ Tᶜ
  have hU : IsOpen U :=
    ((B.isOpen_inter_preimage isOpen_ball).inter hW).inter hT.isClosed.isOpen_compl
  have hxU : f 0 ∈ U := by
    refine ⟨⟨⟨hxB, ?_⟩, hxW⟩, hxT⟩
    change B (f 0) ∈ ball 0 r
    rw [hzero]
    exact mem_ball_self hr
  refine ⟨U, hU, hxU, fun _ hx => ⟨hx.1.1.1, hx.1.2⟩, ?_⟩
  intro x hx
  constructor
  · rintro ⟨t, ht, hft⟩
    have tO : t < δ / 2 := lt_of_not_ge
      (fun h => hx.2 ⟨t, ⟨h, ht.2⟩, hft⟩)
    refine ⟨t, ht.1, ?_⟩
    rw [← hft]
    exact oA t ⟨ht.1, by linarith⟩
  · rintro ⟨t, ht, hxt⟩
    have cQ : ‖B x‖ < r := mem_ball_zero_iff.mp hx.1.1.2
    rw [hxt, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at cQ
    change t * ‖d‖ < (δ / 2) * ‖d‖ at cQ
    have tO : t < δ / 2 := by nlinarith
    have htδ : t ∈ Icc 0 δ := ⟨ht, by linarith⟩
    refine ⟨t, ⟨ht, by linarith⟩, ?_⟩
    exact B.injOn (hmap htδ) hx.1.1.1 ((oA t htδ).trans hxt.symm)
end OpenPartialHomeomorph
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "K2" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "I+" => Icc (0 : ℝ) 1
theorem abwP
    {X E ι : Type*} [Qe X]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {D W O : Set X} {A S : Set E}
    (F : X → E) (g : E → X)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hg : e5 e g A) (hgi : InjOn g A)
    (f : E × ℝ → E) (hf : fF f (S ×ˢ I))
    (hfi : InjOn f (S ×ˢ I)) (hfA : MapsTo f (S ×ˢ I) A)
    (hf0 : ∀ x ∈ S, f (x, 0) = x)
    (hfW : ∀ z ∈ S ×ˢ I, g (f z) ∈ W)
    (hfD : ∀ z ∈ S ×ˢ I, g (f z) ∈ D ↔ 0 ≤ z.2)
    (iOX : ∀ z ∈ S ×ˢ I, g (f z) ∈ frontier D ↔ z.2 = 0)
    (mJM : ∀ z ∈ S ×ˢ I, g (f z) ∈ frontier W ↔ g z.1 ∈ frontier W)
    (j : V2 → X) (hj : e5 e j K2) (hji : InjOn j K2)
    (hjS : MapsTo (F ∘ j) K2 S) (hgj : ∀ z ∈ K2, g (F (j z)) = j z)
    (hO : IsOpen O) (hjO : j '' K2 ⊆ O) :
    ∃ (δ : ℝ) (k : V2 × ℝ → X), 0 < δ ∧ δ ≤ 1 / 2 ∧
      (∀ z, k z = g (f (F (j z.1), δ * z.2))) ∧
      e5 e k (K2 ×ˢ I+) ∧ InjOn k (K2 ×ˢ I+) ∧
      MapsTo k (K2 ×ˢ I+) (D ∩ W ∩ O) ∧
      (∀ z ∈ K2, k (z, 0) = j z) ∧
      (∀ z ∈ K2 ×ˢ I+, k z ∈ frontier D ↔ z.2 = 0) ∧
      ∀ z ∈ K2 ×ˢ I+, k z ∈ frontier W ↔ j z.1 ∈ frontier W := by
  classical
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 2)
  have hjK : e5 e j K.space := hKs.symm ▸ hj
  let b : V2 → E := F ∘ j
  have hb : fF b K2 :=
    hKs ▸ hjK.aQN K hK hF
  have hbi : InjOn b K2 := by
    intro x hx y hy he
    apply hji hx hy
    exact (hgj x hx).symm.trans ((congrArg g he).trans (hgj y hy))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ :=
    aa2 (show (-1 : ℝ) < 1 by norm_num)
  have hid : fF (id : ℝ → ℝ) I :=
    ⟨J, hJ, hJs, J.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  let q : V2 × ℝ → E := f ∘ Prod.map b id
  have u7 : MapsTo (Prod.map b (id : ℝ → ℝ)) (K2 ×ˢ I) (S ×ˢ I) :=
    fun _ hx ↦ ⟨hjS hx.1, hx.2⟩
  have hq : fF q (K2 ×ˢ I) := hf.comp (hb.prodMap hid) u7
  have hqA : MapsTo q (K2 ×ˢ I) A := fun _ hx ↦ hfA (u7 hx)
  let P : V2 × ℝ → X := g ∘ q
  have hP : e5 e P (K2 ×ˢ I) := by
    obtain ⟨L, hL, hLs, q7⟩ := hq
    rw [← hLs]
    exact hg.afH L hL ⟨L, hL, rfl, q7⟩
      (fun _ hx ↦ hqA (hLs.subset hx))
  have hPi : InjOn P (K2 ×ˢ I) := by
    intro x hx y hy he
    have hxy := hfi (u7 hx) (u7 hy) (hgi (hqA hx) (hqA hy) he)
    apply Prod.ext
    · exact hbi hx.1 hy.1 (congrArg (fun z : E × ℝ ↦ z.1) hxy)
    · exact congrArg (fun z : E × ℝ ↦ z.2) hxy
  have hP0 (z : V2) (hz : z ∈ K2) : P (z, 0) = j z := by
    change g (f (b z, 0)) = j z
    rw [hf0 (b z) (hjS hz)]
    exact hgj z hz
  let P0 : K2 × I → X := fun z ↦ P ((z.1 : V2), (z.2 : ℝ))
  have hP0c : Qp P0 :=
    hP.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun z ↦ ⟨z.1.property, z.2.property⟩)
  let : CompactSpace K2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V2) 1)
  obtain ⟨δ, hδ, aqC, aG1⟩ := hP0c.ciJ hO (by
    intro z
    change P ((z : V2), 0) ∈ O
    rw [hP0 z z.property]
    exact hjO ⟨z, z.property, rfl⟩)
  let a : ℝ →ᴬ[ℝ] ℝ := δ • ContinuousAffineMap.id ℝ ℝ
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLs, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  have ha : fF a I+ := ⟨L, hL, hLs, L.wY a⟩
  have hId : fF (id : V2 → V2) K2 :=
    ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ V2)⟩
  have haI (t : ℝ) (ht : t ∈ I+) : δ * t ∈ I := by
    constructor <;> nlinarith [ht.1, ht.2]
  let r : V2 × ℝ → V2 × ℝ := Prod.map id a
  have hr : fF r (K2 ×ˢ I+) := hId.prodMap ha
  have hrI : MapsTo r (K2 ×ˢ I+) (K2 ×ˢ I) := fun x hx ↦ ⟨hx.1, haI x.2 hx.2⟩
  let k : V2 × ℝ → X := P ∘ r
  have hk : e5 e k (K2 ×ˢ I+) := by
    obtain ⟨M, hM, hMs, q7⟩ := hr
    rw [← hMs]
    exact hP.afH M hM ⟨M, hM, rfl, q7⟩
      (fun _ hx ↦ hrI (hMs.subset hx))
  have anc (x : V2 × ℝ) (hx : x ∈ K2 ×ˢ I+) :
      (F (j x.1), δ * x.2) ∈ S ×ˢ I := ⟨hjS hx.1, haI x.2 hx.2⟩
  refine ⟨δ, k, hδ, aqC, fun _ ↦ rfl, hk, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy he
    have hxy := hPi (hrI hx) (hrI hy) he
    apply Prod.ext
    · simpa only [r, Prod.map_fst, id_eq] using congrArg (fun z : V2 × ℝ ↦ z.1) hxy
    · exact mul_left_cancel₀ hδ.ne' (congrArg (fun z : V2 × ℝ ↦ z.2) hxy)
  · intro x hx
    refine ⟨⟨(hfD _ (anc x hx)).mpr (mul_nonneg hδ.le hx.2.1),
      hfW _ (anc x hx)⟩, ?_⟩
    exact aG1 ⟨x.1, hx.1⟩ ⟨δ * x.2, haI x.2 hx.2⟩ (by
      rw [abs_of_nonneg (mul_nonneg hδ.le hx.2.1)]
      exact mul_le_of_le_one_right hδ.le hx.2.2)
  · intro z hz
    change P (z, δ * 0) = j z
    simpa using hP0 z hz
  · intro z hz
    change g (f (F (j z.1), δ * z.2)) ∈ frontier D ↔ z.2 = 0
    rw [iOX _ (anc z hz), mul_eq_zero]
    exact or_iff_right hδ.ne'
  · intro z hz
    change g (f (F (j z.1), δ * z.2)) ∈ frontier W ↔ j z.1 ∈ frontier W
    rw [mJM _ (anc z hz), hgj z.1 hz.1]
end PoincareMT.aY
end
section
open Set Metric
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
private theorem abuy
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hUK : U ⊆ K.space) (hUL : U ⊆ L.space) :
    ∃ (t : K.b3E U) (u : L.b3E U),
      (U ∩ (interior (convexHull ℝ (t.val : Set E)) ∩
        interior (convexHull ℝ (u.val : Set E)))).Nonempty := by
  classical
  let S : Set (Finset E) :=
    {s | (s ∈ K.faces ∨ s ∈ L.faces) ∧ affineSpan ℝ (s : Set E) ≠ ⊤}
  have hS : S.Finite := (hK.union hL).subset (fun _ hs => hs.1)
  let : Finite S := hS.to_subtype
  let A : S → AffineSubspace ℝ E := fun s => affineSpan ℝ (s.val : Set E)
  obtain ⟨y, hyU, hyA⟩ :=
    (AffineSubspace.eg1 A (fun s => s.property.2)).inter_open_nonempty U hU hne
  obtain ⟨t, ht, hyt⟩ := K.aYl hK (hUK hyU)
  obtain ⟨u, hu, hyu⟩ := L.aYl hL (hUL hyU)
  have abuz : affineSpan ℝ (t : Set E) = ⊤ := by
    by_contra hn
    exact hyA (mem_iUnion.mpr
      ⟨⟨t, Or.inl ht, hn⟩, convexHull_subset_affineSpan _ (intrinsicInterior_subset hyt)⟩)
  have huspan : affineSpan ℝ (u : Set E) = ⊤ := by
    by_contra hn
    exact hyA (mem_iUnion.mpr
      ⟨⟨u, Or.inr hu, hn⟩, convexHull_subset_affineSpan _ (intrinsicInterior_subset hyu)⟩)
  have htc : t.card = Module.finrank ℝ E + 1 := by
    have hs : affineSpan ℝ (range ((↑) : t → E)) = ⊤ := by
      have hrange : range ((↑) : t → E) = (t : Set E) := by ext x; simp
      rw [hrange]
      exact abuz
    simpa using (K.indep ht).affineSpan_eq_top_iff_card_eq_finrank_add_one.mp hs
  have huc : u.card = Module.finrank ℝ E + 1 := by
    have hs : affineSpan ℝ (range ((↑) : u → E)) = ⊤ := by
      have hrange : range ((↑) : u → E) = (u : Set E) := by ext x; simp
      rw [hrange]
      exact huspan
    simpa using (L.indep hu).affineSpan_eq_top_iff_card_eq_finrank_add_one.mp hs
  have abuA : y ∈ interior (convexHull ℝ (t : Set E)) := by
    let b := (K.indep ht).bY5 htc
    have h : y ∈ interior (convexHull ℝ (range b)) :=
      b.eBW (by simpa [b] using hyt)
    simpa [b] using h
  have abuB : y ∈ interior (convexHull ℝ (u : Set E)) := by
    let b := (L.indep hu).bY5 huc
    have h : y ∈ interior (convexHull ℝ (range b)) :=
      b.eBW (by simpa [b] using hyu)
    simpa [b] using h
  exact ⟨⟨t, ht, htc, y, intrinsicInterior_subset hyt, hyU⟩,
    ⟨u, hu, huc, y, intrinsicInterior_subset hyu, hyU⟩, y, hyU, abuA, abuB⟩
theorem n9.abuC
    {K L : SimplicialComplex ℝ E} {f g : E → E}
    (hf : K.n9 f) (hg : L.n9 g)
    (hi : InjOn f K.space) (hj : InjOn g L.space)
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    {U : Set E} (hU : IsOpen U) (hcv : Convex ℝ U) (hne : U.Nonempty)
    (hUK : U ⊆ K.space) (hUL : U ⊆ L.space) (hfg : EqOn f g U)
    (t : K.b3E U) (u : L.b3E U) (A B : E →ᴬ[ℝ] E)
    (hA : EqOn f A (convexHull ℝ (t.val : Set E)))
    (hB : EqOn g B (convexHull ℝ (u.val : Set E))) :
    LinearMap.det A.toAffineMap.linear ≠ 0 ∧
      LinearMap.det B.toAffineMap.linear ≠ 0 ∧
      0 < LinearMap.det A.toAffineMap.linear * LinearMap.det B.toAffineMap.linear := by
  obtain ⟨v, w, nZ⟩ := abuy K L hK hL hU hne hUK hUL
  obtain ⟨C, hC⟩ := hf v.val v.property.1
  obtain ⟨D, hD⟩ := hg w.val w.property.1
  have hCD : C = D := by
    apply ContinuousAffineMap.toAffineMap_injective
    apply AffineMap.ext_on ((hU.inter (isOpen_interior.inter isOpen_interior)).affineSpan_eq_top
      nZ)
    intro x hx
    exact (hC (interior_subset hx.2.1)).symm.trans
      ((hfg hx.1).trans (hD (interior_subset hx.2.2)))
  subst D
  have hAC := hf.kl5 hi hK hU hcv hne hUK t v A C hA hC
  have hCB := hg.kl5 hj hL hU hcv hne hUL w u C B hD hB
  refine ⟨hAC.1, hCB.2.1, ?_⟩
  rcases mul_pos_iff.mp hAC.2.2 with ⟨ha, hc⟩ | ⟨ha, hc⟩
  · rcases mul_pos_iff.mp hCB.2.2 with ⟨_, hb⟩ | ⟨hc', _⟩
    · exact mul_pos ha hb
    · exact (lt_asymm hc hc').elim
  · rcases mul_pos_iff.mp hCB.2.2 with ⟨hc', _⟩ | ⟨_, hb⟩
    · exact (lt_asymm hc hc').elim
    · exact mul_pos_of_neg_of_neg ha hb
end Geometry.SimplicialComplex
namespace Geometry
theorem abuD
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E]
    (h : Qb E E) (hh : h ∈ jz E)
    {x : E} (hx : x ∈ h.source) :
    ∃ K : SimplicialComplex ℝ E,
      K.faces.Finite ∧ x ∈ interior K.space ∧ K.space ⊆ h.source ∧
      K.n9 h ∧ InjOn h K.space ∧
      ∃ r : ℝ, 0 < r ∧ ball x r ⊆ K.space ∧
        ∀ (t u : K.b3E (ball x r)) (A B : E →ᴬ[ℝ] E),
          EqOn h A (convexHull ℝ (t.val : Set E)) →
          EqOn h B (convexHull ℝ (u.val : Set E)) →
          LinearMap.det A.toAffineMap.linear ≠ 0 ∧
            LinearMap.det B.toAffineMap.linear ≠ 0 ∧
            0 < LinearMap.det A.toAffineMap.linear * LinearMap.det B.toAffineMap.linear := by
  obtain ⟨K, hK, hxK, hsource, hf, hi, _⟩ :=
    gWn h hh hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxK)
  refine ⟨K, hK, hxK, hsource, hf, hi, r, hr, hball, ?_⟩
  intro t u A B hA hB
  exact hf.kl5 hi hK isOpen_ball (convex_ball x r)
    ⟨x, mem_ball_self hr⟩ hball t u A B hA hB
end Geometry
end
section
open Set PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
theorem abtT
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (C : K.lJ.pZ.ConnectedComponent)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space) :
    let J := K.abX C
    let : Fintype J.vertices :=
      (J.asy (hK.subset (K.aqj C))).fintype
    let A := J.lJ.toPreAbstractSimplicialComplex
    Nat.card J.vertices + Nat.card (Triangle A) < Nat.card (Edge A) + 2 →
      ∃ (z : Edge A → ZMod 2) (hz : ak5 A z = 0)
        (v : J.vertices) (c : J.lJ.pZ.Walk v v),
        c.IsCycle ∧ (ci9 A z hz).dZL c = 1 := by
  classical
  let J := K.abX C
  let : Fintype J.vertices :=
    (J.asy (hK.subset (K.aqj C))).fintype
  dsimp only
  intro mo
  obtain ⟨P, hP, duN, D, hD, dhB, L, hL, _, hcount⟩ :=
    K.klW hK C hpure k9 abz
  have alq : 0 < L.card := by omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp alq
  obtain ⟨s, _, hs⟩ := (hL e).mp he
  exact J.lJ.abtU
    (K.f8B C k9)
    P hP duN.connected D hD dhB.connected s hs
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
omit [Fintype K.faces] in
theorem m0P
    (R : SimplicialComplex ℝ E) (hRK : R.aqi K) {F : E → E} {h : E → ℝ}
    (hF : R.n9 F) (hh : K.n9 h)
    (hmarks : ∀ L : SimplicialComplex ℝ E, L ≤ K → F '' L.space = L.space) :
    R.n9 (h ∘ F) := by
  classical
  apply hF.rd5 hh
  intro s hs
  obtain ⟨t, ht, hst⟩ := hRK.bDU s hs
  let L := K.bD0 {⟨t, ht⟩}
  have hL : L.space = convexHull ℝ (t : Set E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, hxu⟩ := mem_space_iff.mp hx
      obtain ⟨_, v, hv, huv⟩ := (K.dYi {⟨t, ht⟩} u).mp hu
      have hvt : v = ⟨t, ht⟩ := Finset.mem_singleton.mp hv
      subst v
      exact convexHull_mono huv hxu
    · intro hx
      apply L.convexHull_subset_space (s := t) _ hx
      exact (K.dYi {⟨t, ht⟩} t).mpr
        ⟨K.nonempty_of_mem_faces ht, ⟨t, ht⟩, Finset.mem_singleton_self _, Subset.rfl⟩
  have himage := hmarks L (K.dJE {⟨t, ht⟩})
  rw [hL] at himage
  exact ⟨t, ht, fun x hx => himage.subset ⟨x, hst hx, rfl⟩⟩
variable [Qh E]
theorem rdX
    (A : SimplicialComplex ℝ E) (hAK : A ≤ K)
    (kL : ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ A.vertices) → t ∈ A.faces)
    {F : E → E} {h : E → ℝ}
    (hF : K.aaB.n9 F) (hh : K.n9 h)
    (akf : ∀ t : K.faces, F (t.val.centroid ℝ id) = t.val.br3 A.vertices)
    (ae5 : ∀ v ∈ K.vertices,
      (v ∈ A.vertices → h v = 1) ∧ (v ∉ A.vertices → h v = 0))
    (hmarks : ∀ L : SimplicialComplex ℝ E, L ≤ K → F '' L.space = L.space)
    {s : Finset E} (hsA : s ∈ A.faces)
    (hmax : ∀ t ∈ A.faces, s ⊆ t → t = s) :
    F '' ((K.m6 s).link (s.centroid ℝ id)).space =
        (F '' (K.m6 s).space) ∩ {x | h x = (1 / 2 : ℝ)} ∧
      F '' ((K.m6 s).space \
          ((K.m6 s).link (s.centroid ℝ id)).space) =
        (F '' (K.m6 s).space) ∩ {x | (1 / 2 : ℝ) < h x} := by
  classical
  let N := K.m6 s
  let c := s.centroid ℝ id
  let k := h ∘ F
  have hsK : s ∈ K.faces := hAK hsA
  have hk : N.n9 k :=
    fun t ht => K.m0P
      K.aaB K.azA hF hh hmarks t ht.1
  have cMO : k c = 1 := by
    change h (F (s.centroid ℝ id)) = 1
    rw [akf ⟨s, hsK⟩]
    apply hh.gWp hsK A.vertices 1
    intro v hv
    exact (ae5 v (K.ala hsK hv)).1 (A.ala hsA hv)
  have abZ (v : E) (hv : v ∈ N.vertices) (hvc : v ≠ c) : k v = (1 / 2 : ℝ) := by
    obtain ⟨t, ht, hst, htv⟩ := hv.2 v (Finset.mem_singleton_self v)
    have hts : t ≠ s := by
      intro he
      subst t
      exact hvc htv.symm
    have aeG : ∃ z ∈ t, z ∈ A.vertices := by
      obtain ⟨z, hz⟩ := A.nonempty_of_mem_faces hsA
      exact ⟨z, hst hz, A.ala hsA hz⟩
    have abvD : ∃ z ∈ t, z ∉ A.vertices := by
      by_contra hn
      push Not at hn
      exact hts (hmax t (kL t ht hn) hst)
    rw [← htv]
    change h (F (t.centroid ℝ id)) = (1 / 2 : ℝ)
    rw [akf ⟨t, ht⟩]
    apply hh.kl1 ht A.vertices
    · exact ⟨Finset.filter_nonempty_iff.mpr aeG,
        Finset.filter_nonempty_iff.mpr abvD⟩
    · intro z hz
      exact ae5 z (K.ala ht hz)
  obtain ⟨jG, ace⟩ := hk.rdR c (1 / 2 : ℝ)
    (K.bpt hsK) (by rw [cMO]; norm_num) abZ
  constructor
  · change F '' (N.link c).space = (F '' N.space) ∩ {x | h x = (1 / 2 : ℝ)}
    rw [ace]
    ext y
    constructor
    · rintro ⟨x, ⟨hx, oW⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, oW⟩
    · rintro ⟨⟨x, hx, rfl⟩, oW⟩
      exact ⟨x, ⟨hx, oW⟩, rfl⟩
  · change F '' (N.space \ (N.link c).space) =
      (F '' N.space) ∩ {x | (1 / 2 : ℝ) < h x}
    rw [ace]
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxnot⟩, rfl⟩
      have hne : k x ≠ (1 / 2 : ℝ) := fun he => hxnot ⟨hx, he⟩
      exact ⟨⟨x, hx, rfl⟩, lt_of_le_of_ne (jG x hx) hne.symm⟩
    · rintro ⟨⟨x, hx, rfl⟩, tW⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      rintro ⟨_, he⟩
      exact tW.ne' he
end Geometry.SimplicialComplex
end
section
open AbstractSimplicialComplex
namespace PreAbstractSimplicialComplex.afK
variable {V : Type*} [Fintype V] (A : PreAbstractSimplicialComplex V)
open Classical in
noncomputable def eD9 (p : Triangle A → Fin 3 → V)
    (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (t : Triangle A) (i : Fin 3) : br4 A :=
  let s := (Finset.univ.erase i).image (p t)
  have hst : s ⊆ t.val := himage t ▸ Finset.image_subset_image (Finset.erase_subset _ _)
  have hcard : s.card = 2 := by
    rw [Finset.card_image_iff.mpr (hp t).injOn]
    simp
  let e : Edge A := ⟨s, (A.isRelLowerSet_faces t.property.1).2 hst
    (Finset.card_pos.mp (by omega)), hcard⟩
  ⟨e, t, by simpa only [azV, Finset.mem_filter, Finset.mem_univ, true_and] using hst⟩
open Classical in
theorem abCI (p : Triangle A → Fin 3 → V)
    (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (t : Triangle A) (i : Fin 3) :
    (eD9 A p hp himage t i).2.val = t := rfl
open Classical in
theorem abCJ (p : Triangle A → Fin 3 → V)
    (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val) :
    Function.Injective (fun a : Triangle A × Fin 3 => eD9 A p hp himage a.1 a.2) := by
  rintro ⟨t, i⟩ ⟨u, j⟩ he
  have htu : t = u := congrArg (fun d : br4 A => d.2.val) he
  subst u
  have hs := congrArg (fun d : br4 A => d.1.val) he
  have hij := (Finset.erase_inj (Finset.univ : Finset (Fin 3)) (Finset.mem_univ i)).mp
    (Finset.image_injective (hp t) hs)
  exact Prod.ext rfl hij
open Classical in
theorem e4f (p : Triangle A → Fin 3 → V)
    (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val) :
    Function.Surjective (fun a : Triangle A × Fin 3 => eD9 A p hp himage a.1 a.2) := by
  intro d
  have hst : d.1.val ⊆ d.2.val.val := by
    simpa only [azV, Finset.mem_filter, Finset.mem_univ, true_and] using d.2.property
  obtain ⟨i, hi⟩ := m2X (p d.2.val) (hp d.2.val)
    d.1.val d.2.val.val (himage d.2.val) hst d.1.property.2
  refine ⟨⟨d.2.val, i⟩, ?_⟩
  apply Sigma.ext (Subtype.ext hi)
  apply (Subtype.heq_iff_coe_eq (by
    intro t
    rw [show (eD9 A p hp himage d.2.val i).1 = d.1 from Subtype.ext hi])).mpr
  rfl
open Classical in
noncomputable def fxi (p : Triangle A → Fin 3 → V)
    (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val) :
    (Triangle A × Fin 3) ≃ br4 A :=
  Equiv.ofBijective _ ⟨abCJ A p hp himage,
    e4f A p hp himage⟩
open Classical in
theorem abCK :
    Fintype.card (br4 A) = 3 * Fintype.card (Triangle A) := by
  have hex (t : Triangle A) : ∃ p : Fin 3 → V,
      Function.Injective p ∧ Finset.univ.image p = t.val := by
    let index := Finset.equivFinOfCardEq t.property.2
    refine ⟨fun i => (index.symm i).val, ?_, ?_⟩
    · exact Subtype.val_injective.comp index.symm.injective
    · ext v
      constructor
      · rintro hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        exact (index.symm i).property
      · intro hv
        exact Finset.mem_image.mpr ⟨index ⟨v, hv⟩, Finset.mem_univ _, by simp⟩
  choose p hp himage using hex
  have h := Fintype.card_congr (fxi A p hp himage)
  simpa [Fintype.card_prod, Nat.mul_comm] using h.symm
open Classical in
theorem abCL
    (k9 : ∀ e : Edge A, (azV A e).card = 2) :
    2 * Fintype.card (Edge A) = 3 * Fintype.card (Triangle A) :=
  (m27 A k9).symm.trans (abCK A)
open Classical in
theorem abCM
    (k9 : ∀ e : Edge A, (azV A e).card = 2) :
    Even (Fintype.card (Triangle A)) := by
  have h := abCL A k9
  exact Nat.even_iff.mpr (by omega)
end PreAbstractSimplicialComplex.afK
end
section
open Set
namespace Geometry.SimplicialComplex
private theorem abhV {X : Type*} [Qe X] {n : ℕ}
    (p : Fin (n + 1) → X)
    (F : (i : Fin n) → Path (p i.castSucc) (p i.succ)) {S : Set X}
    (hzero : p 0 ∈ S) (hF : ∀ i, range (F i) ⊆ S) :
    range (Path.concat p F) ⊆ S := by
  induction n with
  | zero =>
    rw [Path.concat_zero, Path.refl_range]
    exact singleton_subset_iff.mpr hzero
  | succ n ih =>
    erw [Path.concat_succ, Path.trans_range]
    exact union_subset
      (ih (p ∘ Fin.castSucc) (fun i => F i.castSucc) hzero (fun i => hF i.castSucc))
      (hF (Fin.last n))
variable {E : Type*} [Qa E] [Qc ℝ E] [Qh E]
  (K : SimplicialComplex ℝ E)
theorem abhW
    (hK : K.faces.Finite) (hdim : ∀ s ∈ K.faces, s.card ≤ 2)
    (A : ℝ →ᴬ[ℝ] E) {l u : ℝ} (hlu : l < u)
    (hA : MapsTo A (Icc l u) K.space)
    {a b : K.vertices} (ha : (a : E) = A l) (hb : (b : E) = A u)
    (p : Path (⟨a, K.vertices_subset_space a.property⟩ : K.space)
      ⟨b, K.vertices_subset_space b.property⟩)
    (hp : ∀ z, (p z : E) ∈ segment ℝ (A l) (A u)) :
    ∃ w : K.lJ.pZ.Walk a b,
      (K.bBq w).Homotopic p := by
  have himage : A '' Icc l u = segment ℝ (A l) (A u) := by
    rw [← segment_eq_Icc hlu.le]
    exact image_segment ℝ A.toAffineMap _ _
  have acW : segment ℝ (A l) (A u) ⊆ K.space := by
    rw [← himage]
    exact image_subset_iff.mpr hA
  rcases A.abhS with hinj | hconst
  · obtain ⟨n, t, ht, ht0, ht1, aeu, q7⟩ :=
      K.abhT hK hdim A hinj hlu hA
        (ha ▸ a.property) (hb ▸ b.property)
    let r : Fin (n + 2) → K.vertices := fun i => ⟨A (t i), aeu i⟩
    have hr0 : r 0 = a := Subtype.ext ((congrArg A ht0).trans ha.symm)
    have hr1 : r (Fin.last (n + 1)) = b :=
      Subtype.ext ((congrArg A ht1).trans hb.symm)
    subst a
    subst b
    have u7 (i : Fin (n + 2)) : t i ∈ Icc l u := by
      constructor
      · rw [← ht0]
        exact ht.monotone (Fin.zero_le i)
      · rw [← ht1]
        exact ht.monotone (Fin.le_last i)
    have hr (i : Fin (n + 2)) : (r i : E) ∈ segment ℝ (A l) (A u) :=
      himage.subset (mem_image_of_mem A (u7 i))
    have u6 (i : Fin (n + 1)) :
        K.lJ.pZ.Adj (r i.castSucc) (r i.succ) := by
      constructor
      · intro he
        exact (ne_of_lt (ht Fin.castSucc_lt_succ)) (hinj (congrArg Subtype.val he))
      · change ({r i.castSucc, r i.succ} : Finset K.vertices).map
          (Function.Embedding.subtype _) ∈ K.faces
        simpa only [r, Finset.map_insert, Finset.map_singleton,
          Function.Embedding.coe_subtype] using q7 i
    let w : (i : Fin (n + 1)) →
        K.lJ.pZ.Walk (r i.castSucc) (r i.succ) :=
      fun i => .cons (u6 i) .nil
    let j : K.vertices → K.space := fun x => ⟨x, K.vertices_subset_space x.property⟩
    have hstep (i : Fin (n + 1)) : range (K.bBq (w i)) ⊆
        Subtype.val ⁻¹' segment ℝ (A l) (A u) := by
      change range ((K.cVS (u6 i)).trans (Path.refl (j (r i.succ)))) ⊆ _
      rw [Path.trans_range, Path.refl_range]
      refine union_subset ?_ (singleton_subset_iff.mpr (hr i.succ))
      rintro _ ⟨z, rfl⟩
      exact (convex_segment (A l) (A u)).lineMap_mem (hr i.castSucc) (hr i.succ) z.property
    have e3p := abhV (j ∘ r)
      (fun i => K.bBq (w i)) (hr 0) hstep
    refine ⟨SimpleGraph.Walk.dJv r w, ?_⟩
    have hreal : (K.bBq (SimpleGraph.Walk.dJv r w)).Homotopic
        (Path.concat (j ∘ r) (fun i => K.bBq (w i))) :=
      Path.Homotopic.Quotient.eq.mp
        (SimpleGraph.Walk.mXu j (fun h => K.cVS h) r w)
    exact hreal.trans (Path.e2J (convex_segment _ _) acW
      _ p (fun z => e3p (mem_range_self z)) hp)
  · have hab : a = b := Subtype.ext
      (ha.trans ((hconst l).trans ((hconst u).symm.trans hb.symm)))
    subst b
    refine ⟨.nil, ?_⟩
    apply Path.e2J (convex_segment _ _) acW _ p _ hp
    intro z
    change (a : E) ∈ segment ℝ (A l) (A u)
    rw [ha]
    exact left_mem_segment ℝ _ _
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
theorem e5.q8L
    {E E' F X Y ι κ : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa E'] [Qc ℝ E'] [FiniteDimensional ℝ E']
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    [Qe X] [T2Space X] [Qe Y] [T2Space Y]
    {e : ι → Qb X F} {e' : κ → Qb Y F}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (L : SimplicialComplex ℝ E') (hL : L.faces.Finite)
    {f : E → X} (hf : e5 e f K.space) (hfi : InjOn f K.space)
    {g : E' → Y} (hg : e5 e' g L.space) (hgi : InjOn g L.space)
    (Q : Qb X F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz F)
    (B : Qb Y F)
    (hB : ∀ i, (e' i).symm.trans B ∈ jz F)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) (hJB : J.space ⊆ B.target)
    {C : Set F} (hCJ : C ⊆ J.space) (T : Finset (AffineSubspace ℝ F)) {d : ℕ}
    (hd : ∀ A ∈ T, Module.finrank ℝ A.direction ≤ d)
    (hcover : ∀ w ∈ C, ∃ A ∈ T, w ∈ A) :
    ∃ U : Finset (AffineSubspace ℝ (E × E')),
      (∀ A ∈ U, Module.finrank ℝ A.direction ≤ d) ∧
      ∀ x ∈ K.space, ∀ y ∈ L.space,
        f x ∈ Q.source → g y ∈ B.source → Q (f x) = B (g y) → Q (f x) ∈ C →
        ∃ A ∈ U, (x, y) ∈ A := by
  obtain ⟨I₁, a, hI₁, hI₁s, ha, _, _, hal⟩ :=
    hf.egd K hK hfi Q hQ J hJ hJQ
  obtain ⟨I₂, b, hI₂, hI₂s, hb, _, _, hbl⟩ :=
    hg.egd L hL hgi B hB J hJ hJB
  obtain ⟨N, hN, hNs⟩ := I₁.a2f I₂ hI₁ hI₂
  have haN := ha.restrict N hN (hNs.subset.trans inter_subset_left)
  have hbN := hb.restrict N hN (hNs.subset.trans inter_subset_right)
  obtain ⟨U, hU, hUc⟩ := (haN.prod_mk hbN).mXt
    (C := C ∩ N.space) inter_subset_right T hd (fun w hw => hcover w hw.1)
  refine ⟨U, hU, ?_⟩
  intro x hx y hy hfx hgy heq hw
  have hwJ : Q (f x) ∈ J.space := hCJ hw
  have hyJ : B (g y) ∈ J.space := heq ▸ hwJ
  have hwN : Q (f x) ∈ N.space := by
    rw [hNs, hI₁s, hI₂s]
    exact ⟨⟨⟨f x, ⟨mem_image_of_mem f hx, hfx⟩, rfl⟩, hwJ⟩,
      ⟨⟨g y, ⟨mem_image_of_mem g hy, hgy⟩, heq.symm⟩, hwJ⟩⟩
  have hpair : (a (Q (f x)), b (Q (f x))) = (x, y) := by
    apply Prod.ext (hal x hx hfx hwJ)
    rw [heq]
    exact hbl y hy hgy hyJ
  exact hUc (x, y) ⟨Q (f x), ⟨hw, hwN⟩, hpair⟩
end Geometry
end
section
open Set Metric Geometry Topology NormedSpace
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable (L : Submodule ℤ V2) {α : Type*}
  {e : α → Qb (lY (Fin 1) (Fin 2) L) V3}
  {h : Qb (V1 × V2) V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
local notation "U" => aIU L retained
local notation "pi" => awr (Fin 1) (Fin 2) L
theorem abam (z : U) :
    (e retained.index).symm (z : V3) ∈ retained.cVM.target := by
  obtain ⟨v, hv, hve⟩ := z.property.2.2
  exact ⟨(((e retained.index).symm z).1, v),
    ⟨mem_univ _, mem_ball_zero_iff.mpr hv.2⟩, Prod.ext rfl hve⟩
noncomputable def gUC : C(U, V1 × V2) where
  toFun z := retained.cVM.symm ((e retained.index).symm (z : V3))
  continuous_toFun := retained.cVM.symm.continuousOn.comp_continuous
    ((e retained.index).symm.continuousOn.comp_continuous continuous_subtype_val
      (fun z ↦ z.property.1)) (abam L retained)
theorem aban (z : U) :
    1 < ‖(gUC L retained z).2‖ ∧ ‖(gUC L retained z).2‖ < 2 := by
  obtain ⟨v, hv, hve⟩ := z.property.2.2
  let x : V1 × V2 := (((e retained.index).symm z).1, v)
  have hx : x ∈ retained.cVM.source :=
    ⟨mem_univ _, mem_ball_zero_iff.mpr hv.2⟩
  have heq : retained.cVM x = (e retained.index).symm z := Prod.ext rfl hve
  change 1 < ‖(retained.cVM.symm ((e retained.index).symm z)).2‖ ∧
    ‖(retained.cVM.symm ((e retained.index).symm z)).2‖ < 2
  rw [← heq, retained.cVM.left_inv hx]
  exact hv
private theorem q4P (z : U) :
    (gUC L retained z).2 ≠ 0 := by
  intro heq
  have hp := (aban L retained z).1
  rw [heq, norm_zero] at hp
  linarith
noncomputable def eDe : C(U, Q2) where
  toFun z := ⟨normalize (gUC L retained z).2,
    mem_sphere_zero_iff_norm.mpr (norm_normalize
      (q4P L retained z))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ContinuousAt.comp (f := fun z : U ↦ (gUC L retained z).2)
      (khb (q4P L retained z))
      (continuous_snd.comp (gUC L retained).continuous).continuousAt
theorem abag
    {z : U} (b : Bool) (u : Q2)
    (hz : (z : V3) = h (coordinates (endpoint b, u))) :
    eDe L retained z = u := by
  have q4Q : coordinates (endpoint b, (u : V2)) ∈ eCC :=
    dtY ⟨sphere_subset_closedBall (aOb b), u.property⟩
  have ko : coordinates (endpoint b, (u : V2)) ∈ retained.cVM.source :=
    ⟨mem_univ _, mem_ball_zero_iff.mpr q4Q.2.2⟩
  apply Subtype.ext
  change normalize (retained.cVM.symm ((e retained.index).symm z)).2 = (u : V2)
  rw [hz, gTw L retained q4Q,
    ← retained.aa0V, retained.cVM.left_inv ko]
  change normalize ((3 / 2 : ℝ) • (u : V2)) = (u : V2)
  rw [normalize_smul_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.property)
end PoincareMT.aY.dO.afx
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
noncomputable def bQ5 : E →ᴬ[ℝ] (E × ℝ) :=
  (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 1)
def gU2 (S : Set E) : Set (E × ℝ) :=
  convexJoin ℝ {0} (bQ5 '' S)
omit [FiniteDimensional ℝ E] in
theorem q6J (S : Set E) (x : E × ℝ) :
    x ∈ gU2 S ↔ ∃ y ∈ S, ∃ r ∈ Icc (0 : ℝ) 1, x = (r • y, r) := by
  rw [gU2, aTU]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, r, hr, rfl⟩
    exact ⟨y, hy, r, hr, by ext <;> simp [bQ5]⟩
  · rintro ⟨y, hy, r, hr, rfl⟩
    refine ⟨bQ5 y, mem_image_of_mem _ hy, r, hr, ?_⟩
    ext <;> simp [bQ5]
theorem abdE {S : Set E}
    (b : Q2 ≃ₜ S) (hb : b.f8) :
    c8 V2 (gU2 S) (bQ5 '' S) := by
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hb.symm
  have hlift : fF (bQ5 : E → E × ℝ) S :=
    ⟨K, hK, hKs, K.wY bQ5⟩
  obtain ⟨c, hc, _⟩ := hlift.akI
    (fun x _ y _ hxy ↦ congrArg Prod.fst hxy)
  let d := c.symm.trans b.symm
  have hd : d.f8 := hc.symm.trans hb.symm
  have cW : Q2 = frontier (closedBall (0 : V2) 1) :=
    (frontier_closedBall (0 : V2) one_ne_zero).symm
  have hd' := hd.setCongr rfl cW
  have hcv : Convex ℝ ((univ : Set E) ×ˢ Iic (1 : ℝ)) := convex_univ.prod (convex_Iic 1)
  have hzero : (0 : E × ℝ) ∈ interior ((univ : Set E) ×ˢ Iic (1 : ℝ)) := by
    simp only [interior_prod_eq, interior_univ, interior_Iic, mem_prod, mem_univ,
      mem_Iio, true_and]
    norm_num
  have fq : bQ5 '' S ⊆ frontier ((univ : Set E) ×ˢ Iic (1 : ℝ)) := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [frontier_prod_eq, frontier_univ, empty_prod, union_empty,
      closure_univ, frontier_Iic, mem_prod, mem_univ, mem_singleton_iff, true_and]
    rfl
  have hne : (bQ5 '' S).Nonempty := by
    exact ⟨_, mem_image_of_mem _ (b ⟨fun _ ↦ 1, by simp⟩).property⟩
  exact hd'.iPf hcv hzero fq hne
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
def a6a (positive : Bool) : ℝ := if positive then 1 else -1
noncomputable def dur (positive : Bool) : (E × ℝ) →ᴬ[ℝ] (E × ℝ) :=
  (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
    ((ContinuousAffineMap.const ℝ (E × ℝ) (a6a positive)) -
      a6a positive • (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
omit [FiniteDimensional ℝ E] in
theorem mVB (positive : Bool) :
    Function.Injective (dur (E := E) positive) := by
  intro x y hxy
  have hf := congrArg Prod.fst hxy
  change x.1 = y.1 at hf
  apply Prod.ext hf
  have ht := congrArg Prod.snd hxy
  change a6a positive - a6a positive * x.2 =
    a6a positive - a6a positive * y.2 at ht
  cases positive <;> simp only [a6a, Bool.false_eq_true, if_false, if_true] at ht <;> linarith
def aU5 (positive : Bool) (S : Set E) : Set (E × ℝ) :=
  dur positive '' gU2 S
omit [FiniteDimensional ℝ E] in
theorem eDu (positive : Bool) (S : Set E) (x : E × ℝ) :
    x ∈ aU5 positive S ↔
      ∃ y ∈ S, ∃ r ∈ Icc (0 : ℝ) 1, x = (r • y, a6a positive * (1 - r)) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy, r, hr, rfl⟩ := (q6J S z).mp hz
    refine ⟨y, hy, r, hr, ?_⟩
    apply Prod.ext
    · rfl
    · change a6a positive - a6a positive * r = a6a positive * (1 - r)
      ring
  · rintro ⟨y, hy, r, hr, rfl⟩
    refine ⟨(r • y, r), (q6J S _).mpr ⟨y, hy, r, hr, rfl⟩, ?_⟩
    apply Prod.ext
    · rfl
    · change a6a positive - a6a positive * r = a6a positive * (1 - r)
      ring
omit [FiniteDimensional ℝ E] in
theorem eh7 (positive : Bool) (S : Set E) :
    aU5 positive S ∩ ((univ : Set E) ×ˢ {0}) = S ×ˢ {0} := by
  ext x
  constructor
  · rintro ⟨hx, f9G⟩
    obtain ⟨y, hy, r, hr, rfl⟩ := (eDu positive S x).mp hx
    have ht : a6a positive * (1 - r) = 0 := f9G.2
    have hr1 : r = 1 := by cases positive <;> simp [a6a] at ht <;> linarith
    simpa only [hr1, one_smul, sub_self, mul_zero, mem_prod, mem_singleton_iff, and_true]
      using hy
  · rintro ⟨hx, hx0⟩
    refine ⟨(eDu positive S x).mpr
      ⟨x.1, hx, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩, mem_univ _, hx0⟩
    exact Prod.ext (one_smul ℝ x.1).symm (by simpa using hx0)
omit [FiniteDimensional ℝ E] in
theorem q6F {S T : Set E} (hST : Disjoint S T) :
    Disjoint (aU5 false S) (aU5 true T) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨y, hyS, r, hr, hx⟩ := (eDu false S x).mp hx
  obtain ⟨z, hzT, t, ht, hy⟩ := (eDu true T x).mp hy
  have ju := congrArg Prod.snd (hx.symm.trans hy)
  simp only [a6a, Bool.false_eq_true, if_false, if_true, neg_mul, one_mul] at ju
  have hr1 : r = 1 := by linarith [hr.2, ht.2]
  have ht1 : t = 1 := by linarith [hr.2, ht.2]
  have heq := congrArg Prod.fst (hx.symm.trans hy)
  simp only [hr1, ht1, one_smul] at heq
  exact disjoint_left.mp hST hyS (heq.symm ▸ hzT)
theorem f9F (positive : Bool) {S : Set E}
    (b : Q2 ≃ₜ S) (hb : b.f8) :
    c8 V2 (aU5 positive S) (S ×ˢ {0}) := by
  have hd := (abdE b hb).affine_image
    (dur positive) (mVB positive).injOn
  have himage : dur positive '' (bQ5 '' S) = S ×ˢ {0} := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨hy, by change a6a positive - a6a positive * 1 = 0; ring⟩
    · rintro ⟨hx, hx0⟩
      refine ⟨bQ5 x.1, mem_image_of_mem _ hx, ?_⟩
      apply Prod.ext (show ((dur positive) (bQ5 x.1)).1 = x.1 from rfl)
      change a6a positive - a6a positive * 1 = x.2
      rw [show x.2 = 0 from hx0]
      ring
  rwa [himage] at hd
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry
open PoincareMT.aY.dO
namespace Geometry.SimplicialComplex
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem q4W
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    (γ : Bool → V2 → E) (hγ : ∀ b, fF (γ b) Q2)
    (hinj : ∀ b, InjOn (γ b) Q2) (hγA : ∀ b, MapsTo (γ b) Q2 A.space)
    (hdis : Disjoint (γ false '' Q2) (γ true '' Q2)) :
    ∃ (R B U : SimplicialComplex ℝ E) (L : Bool → SimplicialComplex ℝ E)
      (n : Bool → ℕ) (P : ∀ b, Polygon E (n b + 3))
      (Γ : ∀ b, Q2 ≃ₜ (L b).space),
      R.faces.Finite ∧ R.aqi K ∧ B ≤ R ∧ B.space = A.space ∧
      (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ B.vertices) → s ∈ B.faces) ∧
      U ≤ B ∧ U.faces = (L false).faces ∪ (L true).faces ∧
      U.space = (γ false '' Q2) ∪ (γ true '' Q2) ∧
      (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ U.vertices) → s ∈ U.faces) ∧
      Disjoint (L false).space (L true).space ∧
      ∀ b, L b ≤ U ∧ L b ≤ B ∧ (L b).space = γ b '' Q2 ∧
        (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (L b).vertices) → s ∈ (L b).faces) ∧
        (P b).vH ∧ Function.Injective (P b) ∧
        (P b).boundary ℝ = (L b).space ∧ (Γ b).f8 ∧
        (Γ b).symm.f8 ∧ ∀ u : Q2, (Γ b u : E) = γ b u := by
  classical
  have bYG (b : Bool) : ∃ (n : ℕ) (P : Polygon E (n + 3)),
      P.vH ∧ Function.Injective P ∧ P.boundary ℝ = γ b '' Q2 := by
    obtain ⟨n, P, hPi, hP, hPs⟩ := aK2.brO
      a7i fvl (hγ b)
      bD9.subset (bD9.symm ▸ hinj b)
    exact ⟨n, P, hP, hPi, by rwa [bD9] at hPs⟩
  choose n P hP hPi aZv using bYG
  let C (b : Bool) := (P b).aSn (hP b)
  have hC (b : Bool) : (C b).faces.Finite :=
    (P b).bew (hP b)
  have hCs (b : Bool) : (C b).space = γ b '' Q2 :=
    ((P b).a69 (hP b)).trans (aZv b)
  have ctf (b : Bool) : γ b '' Q2 ⊆ A.space := by
    rintro _ ⟨x, hx, rfl⟩
    exact hγA b hx
  have mD : ∀ s ∈ (C false).faces, ∀ t ∈ (C true).faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ t) := by
    intro s hs t ht x hx
    exact False.elim (Set.disjoint_left.mp hdis
      (hCs false ▸ (C false).convexHull_subset_space hs hx.1)
      (hCs true ▸ (C true).convexHull_subset_space ht hx.2))
  let CU := (C false).cEB (C true) mD
  have hCU : CU.faces.Finite :=
    q4X _ _ mD (hC false) (hC true)
  have q4Y : CU.space = (γ false '' Q2) ∪ (γ true '' Q2) := by
    rw [dIM, hCs, hCs]
  let marks : Bool ⊕ Bool → SimplicialComplex ℝ E
    | .inl false => A
    | .inl true => CU
    | .inr b => C b
  have hmarks : ∀ i, (marks i).faces.Finite := by
    rintro (b | b)
    · cases b
      · exact hK.subset hAK
      · exact hCU
    · exact hC b
  have hsub : ∀ i, (marks i).space ⊆ K.space := by
    rintro (b | b)
    · cases b
      · exact zV hAK
      · change CU.space ⊆ K.space
        rw [q4Y]
        exact union_subset
          ((ctf false).trans (zV hAK))
          ((ctf true).trans (zV hAK))
    · change (C b).space ⊆ K.space
      rw [hCs]
      exact (ctf b).trans (zV hAK)
  obtain ⟨R, M, hR, hRK, hM⟩ :=
    K.b27 hK marks hmarks hsub
  let B := M (.inl false)
  let U := M (.inl true)
  let L (b : Bool) := M (.inr b)
  have hBR : B ≤ R := (hM (.inl false)).1
  have hUR : U ≤ R := (hM (.inl true)).1
  have hLR (b : Bool) : L b ≤ R := (hM (.inr b)).1
  have hBs : B.space = A.space := (hM (.inl false)).2.1
  have hUs : U.space = (γ false '' Q2) ∪ (γ true '' Q2) :=
    (hM (.inl true)).2.1.trans q4Y
  have hLs (b : Bool) : (L b).space = γ b '' Q2 :=
    (hM (.inr b)).2.1.trans (hCs b)
  have hUB : U ≤ B := R.bYR U B hUR hBR (by
    rw [hUs, hBs]
    exact union_subset (ctf false) (ctf true))
  have hLU (b : Bool) : L b ≤ U :=
    R.bYR (L b) U (hLR b) hUR (by
      rw [hLs, hUs]
      cases b
      · exact subset_union_left
      · exact subset_union_right)
  have abaH : ∀ s ∈ (L false).faces, ∀ t ∈ (L true).faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ t) :=
    fun _ hs _ ht ↦ R.inter_subset_convexHull (hLR false hs) (hLR true ht)
  let LU := (L false).cEB (L true) abaH
  have q4Z : LU ≤ R := fun _ hs ↦ hs.elim (fun hs ↦ hLR false hs)
    (fun hs ↦ hLR true hs)
  have q40 : LU.space = U.space := by
    rw [dIM, hLs, hLs, hUs]
  have abaI : LU = U := le_antisymm
    (R.bYR LU U q4Z hUR q40.subset)
    (R.bYR U LU hUR q4Z q40.symm.subset)
  have e02 : U.faces = (L false).faces ∪ (L true).faces := by
    rw [← abaI]
    rfl
  have hΓ (b : Bool) : ∃ Γ : Q2 ≃ₜ (L b).space,
      Γ.f8 ∧ Γ.symm.f8 ∧ ∀ u : Q2, (Γ u : E) = γ b u := by
    obtain ⟨Γ, hΓ, hΓv⟩ := (hγ b).akI (hinj b)
    let Γ' := Γ.trans (Homeomorph.setCongr (hLs b).symm)
    have hΓ' : Γ'.f8 := hΓ.setCongr rfl (hLs b).symm
    exact ⟨Γ', hΓ', hΓ'.symm, hΓv⟩
  choose Γ hΓPL abaK hΓv using hΓ
  refine ⟨R, B, U, L, n, P, Γ, hR, hRK, hBR, hBs, (hM (.inl false)).2.2,
    hUB, e02, hUs, (hM (.inl true)).2.2, ?_, ?_⟩
  · rwa [hLs, hLs]
  · intro b
    exact ⟨hLU b, (hLU b).trans hUB, hLs b, (hM (.inr b)).2.2, hP b, hPi b,
      (aZv b).trans (hLs b).symm, hΓPL b, abaK b, hΓv b⟩
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry Topology
open scoped unitInterval
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
private theorem abah (x : closedBall (0 : V1) 1) :
    -1 ≤ (x : V1) 0 ∧ (x : V1) 0 ≤ 1 := by
  have hx : ‖(x : V1)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
  exact abs_le.mp ((norm_le_pi_norm (x : V1) 0).trans hx)
noncomputable def cylinder : (unitInterval × Q2) ≃ₜ source where
  toFun p := ⟨((fun _ : Fin 1 ↦ 2 * (p.1 : ℝ) - 1), p.2), by
    refine ⟨?_, p.2.property⟩
    rw [mem_closedBall, dist_zero_right, pi_norm_const, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [p.1.property.1], by linarith [p.1.property.2]⟩⟩
  invFun x := (⟨((x : V1 × V2).1 0 + 1) / 2, by
    have hx := abah ⟨(x : V1 × V2).1, x.property.1⟩
    constructor <;> linarith⟩, ⟨(x : V1 × V2).2, x.property.2⟩)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change (2 * (p.1 : ℝ) - 1 + 1) / 2 = (p.1 : ℝ)
      ring
    · rfl
  right_inv x := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change 2 * (((x : V1 × V2).1 0 + 1) / 2) - 1 = (x : V1 × V2).1 0
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem cylinder_zero (u : Q2) : cylinder (0, u) =
    ⟨(endpoint false, u), sphere_subset_closedBall (aOb false), u.property⟩ := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  funext i
  change 2 * (0 : ℝ) - 1 = -1
  norm_num
theorem q4L (u : Q2) : cylinder (1, u) =
    ⟨(endpoint true, u), sphere_subset_closedBall (aOb true), u.property⟩ := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  funext i
  change 2 * (1 : ℝ) - 1 = 1
  norm_num
theorem abai
    {M X : Type*} [Qe M] [Qe X]
    {p : X → M} (hp : IsCoveringMap p)
    (F : C(source, M)) (negative : C(Q2, X))
    (abH : ∀ u : Q2, p (negative u) =
      F ⟨(endpoint false, u), sphere_subset_closedBall (aOb false), u.property⟩) :
    ∃ G : C(source, X), (∀ x, p (G x) = F x) ∧
      ∀ u : Q2,
        G ⟨(endpoint false, u), sphere_subset_closedBall (aOb false), u.property⟩ =
          negative u := by
  let H : C(unitInterval × Q2, M) := F.comp ⟨cylinder, cylinder.continuous⟩
  have hzero (u : Q2) : H (0, u) = p (negative u) := by
    change F (cylinder (0, u)) = _
    rw [cylinder_zero]
    exact (abH u).symm
  let lift := hp.liftHomotopy H negative hzero
  let G : C(source, X) := lift.comp ⟨cylinder.symm, cylinder.symm.continuous⟩
  refine ⟨G, ?_, ?_⟩
  · intro x
    have hv := congrFun (hp.liftHomotopy_lifts H negative hzero) (cylinder.symm x)
    change p (G x) = F (cylinder (cylinder.symm x)) at hv
    simpa only [cylinder.apply_symm_apply] using hv
  · intro u
    rw [← cylinder_zero]
    change lift (cylinder.symm (cylinder (0, u))) = negative u
    rw [cylinder.symm_apply_apply]
    exact hp.liftHomotopy_zero H negative hzero u
theorem dIE :
    ∃ K : SimplicialComplex ℝ (V1 × V2), K.faces.Finite ∧ K.space = source := by
  classical
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    Set.arl (ι := Fin 1)
  let J := aK2.aSn a7i
  have hJ : J.faces.Finite :=
    aK2.bew a7i
  have hJs : J.space = Q2 :=
    (aK2.a69 a7i).trans
      bD9
  obtain ⟨A, hA, hAs, _⟩ := K.bwJ J hK hJ
  exact ⟨A, hA, hAs.trans (by rw [hKs, hJs]; rfl)⟩
theorem abaj
    {E M X ι : Type*} [Qa E] [Qc ℝ E]
    [Qe M] [Qe X]
    {p : X → M} (hp : IsCoveringMap p)
    {c : ι → Qb M E}
    (d : ι × X → Qb X E)
    (hcenter : ∀ i x, p x ∈ (c i).source → x ∈ (d (i, x)).source)
    (hval : ∀ k, EqOn (d k) ((c k.1) ∘ p) (d k).source)
    {f : (V1 × V2) → M} (hf : e5 c f source)
    (negative : C(Q2, X))
    (abH : ∀ u : Q2, p (negative u) = f (endpoint false, u)) :
    ∃ g : (V1 × V2) → X, e5 d g source ∧
      EqOn (p ∘ g) f source ∧
      ∀ u : Q2, g (endpoint false, u) = negative u := by
  classical
  let F : C(source, M) := ⟨fun x ↦ f x, hf.continuousOn.domRestrict⟩
  obtain ⟨G, hG, q4M⟩ := abai hp F negative abH
  let g : (V1 × V2) → X := fun x ↦
    if hx : x ∈ source then G ⟨x, hx⟩ else negative ajf
  have hg (x : source) : g x = G x := by simp only [g, dif_pos x.property]
  have hgc : Qm g source := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact G.continuous.congr (fun x ↦ (hg x).symm)
  have hpg : EqOn (p ∘ g) f source := by
    intro x hx
    change p (g x) = f x
    rw [hg ⟨x, hx⟩]
    exact hG ⟨x, hx⟩
  obtain ⟨K, hK, hKs⟩ := dIE
  have abw : e5 d g K.space :=
    (hKs.symm ▸ hf).lift d hcenter hval K hK (hKs.symm ▸ hgc) (hKs.symm ▸ hpg)
  refine ⟨g, hKs ▸ abw, hpg, ?_⟩
  intro u
  rw [hg ⟨(endpoint false, u),
    sphere_subset_closedBall (aOb false), u.property⟩]
  exact q4M u
end PoincareMT.aY.dO.afx
end
section
open Set Metric Geometry
namespace dO
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem abiD
    {E : Type*} [Qe E] {K A : Set E}
    (hK : IsPreconnected K) (hA : IsClosed A) (kO : Disjoint K (frontier A)) :
    K ⊆ interior A ∨ K ⊆ Aᶜ := by
  apply hK.subset_or_subset isOpen_interior hA.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset)
  intro x hx
  by_cases hxA : x ∈ A
  · by_cases hxi : x ∈ interior A
    · exact Or.inl hxi
    · exact False.elim (disjoint_left.mp kO hx ⟨subset_closure hxA, hxi⟩)
  · exact Or.inr hxA
end dO
end
section
open Set Metric Geometry
namespace dO
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1
private theorem q8V {A B : Set V2} (H : A ≃ₜ B)
    {j : V2 → V2} (hj : ∀ x : A, (H x : V2) = j x) : j '' A = B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← hj ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  · intro hy
    refine ⟨H.symm ⟨y, hy⟩, (H.symm ⟨y, hy⟩).property, ?_⟩
    rw [← hj, H.apply_symm_apply]
private theorem q8W {A B : Set V2} (H : A ≃ₜ B)
    {j : V2 → V2} (hj : ∀ x : A, (H x : V2) = j x) :
    Topology.IsEmbedding (fun x : A => j x) := by
  have heq : (fun x : A => j x) = fun x : A => (H x : V2) :=
    funext fun x => (hj x).symm
  rw [heq]
  exact Topology.IsEmbedding.subtypeVal.comp H.isEmbedding
theorem abh9 {m n : ℕ}
    (P : Polygon V2 (m + 3)) (Q : Polygon V2 (n + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hQ : Q.vH) (aOO : Function.Injective Q)
    (bh7 : P.boundary ℝ ⊆ ball 0 1)
    (cpM : Q.boundary ℝ ⊆ ball 0 1)
    (hdisj : Disjoint (closure P.inside) (closure Q.inside))
    (eb : P.boundary ℝ ≃ₜ Q.boundary ℝ) (heb : eb.f8) :
    ∃ (H : closure P.inside ≃ₜ closure Q.inside) (jP jQ : V2 → V2),
      H.f8 ∧
      fF jP (closure P.inside) ∧
      fF jQ (closure Q.inside) ∧
      (∀ x : closure P.inside, jP x = (H x : V2)) ∧
      (∀ x : closure Q.inside, jQ x = (H.symm x : V2)) ∧
      Topology.IsEmbedding (fun x : closure P.inside => jP x) ∧
      Topology.IsEmbedding (fun x : closure Q.inside => jQ x) ∧
      jP '' closure P.inside = closure Q.inside ∧
      jQ '' closure Q.inside = closure P.inside ∧
      (∀ x ∈ closure P.inside, jQ (jP x) = x) ∧
      (∀ x ∈ closure Q.inside, jP (jQ x) = x) ∧
      (∀ x : P.boundary ℝ, jP x = (eb x : V2)) ∧
      (∀ x : Q.boundary ℝ, jQ x = (eb.symm x : V2)) ∧
      (∀ x ∈ closure P.inside, ∀ y ∈ D \ (P.inside ∪ Q.inside),
        jP x = y ↔ ∃ hx : x ∈ P.boundary ℝ, (eb ⟨x, hx⟩ : V2) = y) ∧
      (∀ x ∈ closure Q.inside, ∀ y ∈ D \ (P.inside ∪ Q.inside),
        jQ x = y ↔ ∃ hx : x ∈ Q.boundary ℝ, (eb.symm ⟨x, hx⟩ : V2) = y) ∧
      Disjoint (jP '' closure P.inside) (jQ '' closure Q.inside) ∧
      jP '' closure P.inside ∩ (D \ (P.inside ∪ Q.inside)) = Q.boundary ℝ ∧
      jQ '' closure Q.inside ∩ (D \ (P.inside ∪ Q.inside)) = P.boundary ℝ ∧
      ((jP '' closure P.inside) ∪ (jQ '' closure Q.inside)) ∪
        (D \ (P.inside ∪ Q.inside)) = D ∧
      c8 V2 (((jP '' closure P.inside) ∪ (jQ '' closure Q.inside)) ∪
        (D \ (P.inside ∪ Q.inside))) R ∧
      R ⊆ D \ (P.inside ∪ Q.inside) ∧
      Disjoint ((jP '' closure P.inside) ∪ (jQ '' closure Q.inside)) R ∧
      (closure P.inside ∩ (D \ (P.inside ∪ Q.inside)) = P.boundary ℝ) ∧
      (closure Q.inside ∩ (D \ (P.inside ∪ Q.inside)) = Q.boundary ℝ) := by
  obtain ⟨hdP, hiP, hfP, hsP⟩ := cET P
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hP amM (convex_ball _ _) bh7
  obtain ⟨hdQ, hiQ, hfQ, hsQ⟩ := cET Q
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hQ aOO (convex_ball _ _) cpM
  obtain ⟨H, hH, hHb, bfl⟩ := hdP.exists_extension hdQ eb heb
  obtain ⟨jP, hjP, hHP⟩ := hH
  obtain ⟨jQ, hjQ, hHQ⟩ := (show H.f8 from ⟨jP, hjP, hHP⟩).symm
  have gVs := q8V H hHP
  have gVt := q8V H.symm hHQ
  have hbP (x : P.boundary ℝ) : jP x = (eb x : V2) := by
    have h := congrArg Subtype.val (hHb x)
    rwa [hHP] at h
  have hbQ (x : Q.boundary ℝ) : jQ x = (eb.symm x : V2) := by
    have h := hHb (eb.symm x)
    have h' : H ⟨eb.symm x, hdP.1 (eb.symm x).property⟩ = ⟨x, hdQ.1 x.property⟩ := by
      simpa only [eb.apply_symm_apply] using h
    have h'' := congrArg (fun y => (H.symm y : V2)) h'
    simpa only [H.symm_apply_apply, hHQ] using h''.symm
  have hPD : closure P.inside ⊆ D := hsP.trans ball_subset_closedBall
  have hQD : closure Q.inside ⊆ D := hsQ.trans ball_subset_closedBall
  have hcP : closure P.inside ∩ (D \ (P.inside ∪ Q.inside)) = P.boundary ℝ := by
    rw [← hfP, frontier, isClosed_closure.closure_eq, hiP]
    ext x
    constructor
    · exact fun hx => ⟨hx.1, fun h => hx.2.2 (Or.inl h)⟩
    · rintro ⟨hx, hxi⟩
      refine ⟨hx, hPD hx, ?_⟩
      rintro (h | h)
      · exact hxi h
      · exact Set.disjoint_left.mp hdisj hx (subset_closure h)
  have hcQ : closure Q.inside ∩ (D \ (P.inside ∪ Q.inside)) = Q.boundary ℝ := by
    rw [← hfQ, frontier, isClosed_closure.closure_eq, hiQ]
    ext x
    constructor
    · exact fun hx => ⟨hx.1, fun h => hx.2.2 (Or.inr h)⟩
    · rintro ⟨hx, hxi⟩
      refine ⟨hx, hQD hx, ?_⟩
      rintro (h | h)
      · exact Set.disjoint_left.mp hdisj (subset_closure h) hx
      · exact hxi h
  have hcover : (jP '' closure P.inside ∪ jQ '' closure Q.inside) ∪
      (D \ (P.inside ∪ Q.inside)) = D := by
    rw [gVs, gVt]
    apply Subset.antisymm (union_subset (union_subset hQD hPD) sdiff_subset)
    intro x hx
    by_cases hp : x ∈ P.inside
    · exact Or.inl (Or.inr (subset_closure hp))
    by_cases hq : x ∈ Q.inside
    · exact Or.inl (Or.inl (subset_closure hq))
    exact Or.inr ⟨hx, fun h => h.elim hp hq⟩
  refine ⟨H, jP, jQ, ⟨jP, hjP, hHP⟩, hjP, hjQ,
    fun x => (hHP x).symm, fun x => (hHQ x).symm,
    q8W H hHP, q8W H.symm hHQ,
    gVs, gVt, ?_, ?_, hbP, hbQ, ?_, ?_, ?_, ?_, ?_, hcover, ?_, ?_, ?_, hcP, hcQ⟩
  · intro x hx
    rw [← hHP ⟨x, hx⟩, ← hHQ, H.symm_apply_apply]
  · intro x hx
    rw [← hHQ ⟨x, hx⟩, ← hHP, H.apply_symm_apply]
  · intro x hx y hy
    constructor
    · intro heq
      have hxb : x ∈ P.boundary ℝ := (bfl ⟨x, hx⟩).mpr (by
        rw [hHP, heq]
        exact hcQ ▸ ⟨heq ▸ (gVs ▸ mem_image_of_mem jP hx), hy⟩)
      exact ⟨hxb, (hbP ⟨x, hxb⟩).symm.trans heq⟩
    · rintro ⟨hxb, heq⟩
      exact (hbP ⟨x, hxb⟩).trans heq
  · intro x hx y hy
    constructor
    · intro heq
      have hyb : y ∈ P.boundary ℝ :=
        hcP ▸ ⟨heq ▸ (gVt ▸ mem_image_of_mem jQ hx), hy⟩
      have hxb : x ∈ Q.boundary ℝ := by
        have h := (bfl (H.symm ⟨x, hx⟩)).mp (by rwa [hHQ, heq])
        simpa only [H.apply_symm_apply] using h
      exact ⟨hxb, (hbQ ⟨x, hxb⟩).symm.trans heq⟩
    · rintro ⟨hxb, heq⟩
      exact (hbQ ⟨x, hxb⟩).trans heq
  · rw [gVs, gVt]
    exact hdisj.symm
  · rwa [gVs]
  · rwa [gVt]
  · rw [hcover]
    exact arl
  · intro x hx
    refine ⟨sphere_subset_closedBall hx, ?_⟩
    rintro (hp | hq)
    · exact (ne_of_lt (hsP (subset_closure hp))) hx
    · exact (ne_of_lt (hsQ (subset_closure hq))) hx
  · rw [gVs, gVt]
    apply Set.disjoint_left.mpr
    rintro x (hq | hp) hx
    · exact (ne_of_lt (hsQ hq)) hx
    · exact (ne_of_lt (hsP hp)) hx
end dO
end
section
open Set Metric Geometry
namespace dO
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1
theorem abh8 {m n : ℕ}
    (P : Polygon V2 (m + 3)) (Q : Polygon V2 (n + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hQ : Q.vH) (aOO : Function.Injective Q)
    (bh7 : P.boundary ℝ ⊆ ball 0 1)
    (cpM : Q.boundary ℝ ⊆ ball 0 1)
    (ake : closure Q.inside ⊆ P.inside)
    (eb : Q.boundary ℝ ≃ₜ P.boundary ℝ) (heb : eb.f8) :
    ∃ (H : closure Q.inside ≃ₜ closure P.inside) (j : V2 → V2),
      H.f8 ∧ fF j (closure Q.inside) ∧
      (∀ x : closure Q.inside, j x = (H x : V2)) ∧
      Topology.IsEmbedding (fun x : closure Q.inside => j x) ∧
      j '' closure Q.inside = closure P.inside ∧
      (∀ x : Q.boundary ℝ, j x = (eb x : V2)) ∧
      (∀ x ∈ closure Q.inside, ∀ y ∈ D \ P.inside,
        j x = y ↔ ∃ hx : x ∈ Q.boundary ℝ, (eb ⟨x, hx⟩ : V2) = y) ∧
      j '' closure Q.inside ∪ (D \ P.inside) = D ∧
      j '' closure Q.inside ∩ (D \ P.inside) = P.boundary ℝ ∧
      c8 V2 (j '' closure Q.inside ∪ (D \ P.inside)) R ∧
      R ⊆ D \ P.inside ∧
      Disjoint (j '' closure Q.inside) R ∧
      Disjoint (closure Q.inside) (D \ P.inside) ∧
      D \ ((closure Q.inside) ∪ (D \ P.inside)) = P.inside \ closure Q.inside := by
  obtain ⟨hdP, hiP, hfP, hsP⟩ := cET P
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hP amM (convex_ball _ _) bh7
  obtain ⟨hdQ, _, _, _⟩ := cET Q
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hQ aOO (convex_ball _ _) cpM
  obtain ⟨H, hH, hHb, bfl⟩ := hdQ.exists_extension hdP eb heb
  obtain ⟨j, hj, hHj⟩ := hH
  have himage : j '' closure Q.inside = closure P.inside := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hHj ⟨x, hx⟩]
      exact (H ⟨x, hx⟩).property
    · intro hy
      refine ⟨H.symm ⟨y, hy⟩, (H.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hHj, H.apply_symm_apply]
  have fq (x : Q.boundary ℝ) : j x = (eb x : V2) := by
    have h := congrArg Subtype.val (hHb x)
    rwa [hHj] at h
  have a98 : closure P.inside ⊆ D := hsP.trans ball_subset_closedBall
  have hcover : j '' closure Q.inside ∪ (D \ P.inside) = D := by
    rw [himage]
    apply Subset.antisymm (union_subset a98 sdiff_subset)
    intro x hx
    by_cases hxi : x ∈ P.inside
    · exact Or.inl (subset_closure hxi)
    · exact Or.inr ⟨hx, hxi⟩
  have kS : j '' closure Q.inside ∩ (D \ P.inside) = P.boundary ℝ := by
    rw [himage, ← hfP, frontier, isClosed_closure.closure_eq, hiP]
    ext x
    constructor
    · exact fun hx => ⟨hx.1, hx.2.2⟩
    · exact fun hx => ⟨hx.1, a98 hx.1, hx.2⟩
  have lW : R ⊆ D \ P.inside := by
    intro x hx
    refine ⟨sphere_subset_closedBall hx, ?_⟩
    intro hxi
    have apn := hsP (subset_closure hxi)
    exact (ne_of_lt apn) hx
  refine ⟨H, j, ⟨j, hj, hHj⟩, hj, fun x => (hHj x).symm, ?_, himage,
    fq, ?_, hcover, kS, ?_, lW, ?_, ?_, ?_⟩
  · have hfun : (fun x : closure Q.inside => j x) =
        fun x : closure Q.inside => (H x : V2) := funext fun x => (hHj x).symm
    rw [hfun]
    exact Topology.IsEmbedding.subtypeVal.comp H.isEmbedding
  · intro x hx y hy
    constructor
    · intro hxy
      have hjb : j x ∈ P.boundary ℝ := kS ▸
        (show j x ∈ j '' closure Q.inside ∩ (D \ P.inside) from
          ⟨mem_image_of_mem j hx, hxy.symm ▸ hy⟩)
      have hxb : x ∈ Q.boundary ℝ := (bfl ⟨x, hx⟩).mpr (by rwa [hHj])
      exact ⟨hxb, (fq ⟨x, hxb⟩).symm.trans hxy⟩
    · rintro ⟨hxb, hxy⟩
      exact (fq ⟨x, hxb⟩).trans hxy
  · rw [hcover]
    exact arl
  · rw [himage]
    exact Set.disjoint_left.mpr fun x hx hy => (ne_of_lt (hsP hx)) hy
  · exact Set.disjoint_left.mpr fun x hx hy => hy.2 (ake hx)
  · ext x
    constructor
    · rintro ⟨hx, hnot⟩
      have hxi : x ∈ P.inside := by
        by_contra h
        exact hnot (Or.inr ⟨hx, h⟩)
      exact ⟨hxi, fun h => hnot (Or.inl h)⟩
    · rintro ⟨hxi, hxQ⟩
      refine ⟨a98 (subset_closure hxi), ?_⟩
      rintro (hx | hx)
      · exact hxQ hx
      · exact hx.2 hxi
end dO
end
section
open Set Geometry
namespace dO
local notation "P2" => (ℝ × ℝ)
theorem abiC {n : ℕ}
    (P : Polygon P2 (n + 3)) (hP : P.vH)
    (amM : Function.Injective P) {D : Set P2}
    (hD : c8 P2 D (P.boundary ℝ)) : closure P.inside = D := by
  have hi := P.kku hP amM isOpen_interior
    (hD.isCompact.isBounded.subset interior_subset)
    (hD.dIt rfl).nonempty
    (hD.dYC rfl)
  rw [hi]
  exact hD.bJ9 rfl
theorem q9b
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {a b q r : Set E} {T : Set P2} {m n : ℕ}
    (hs : c8 P2 (a ∪ b) r) (ha : c8 P2 a q)
    (hinter : a ∩ b = q) (hrb : r ⊆ b)
    (P : Polygon P2 (m + 3)) (Q : Polygon P2 (n + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hQ : Q.vH) (aOO : Function.Injective Q)
    (hdis : Disjoint (P.boundary ℝ) (Q.boundary ℝ))
    (e : b ≃ₜ T) (he : e.f8)
    (hmem : ∀ x : b, (x : E) ∈ q ↔ (e x : P2) ∈ P.boundary ℝ)
    (hcap : closure P.inside ∩ T = P.boundary ℝ)
    {f : E → P2} (hf : ∀ x : b, (e x : P2) = f x)
    (lW : f '' r = Q.boundary ℝ) :
    closure P.inside ⊆ Q.inside ∧ T = closure Q.inside \ P.inside := by
  obtain ⟨hball, _⟩ := hs.kco ha
    (P.aK1 hP amM) hinter hcap hrb e he hmem hf
  rw [lW] at hball
  have hclosed : closure Q.inside = closure P.inside ∪ T :=
    abiC Q hQ aOO hball
  have fq : P.boundary ℝ ⊆ Q.inside := by
    intro x hx
    have hcl : x ∈ closure Q.inside := hclosed.symm ▸ Or.inl
      ((P.aK1 hP amM).1 hx)
    rw [closure_eq_self_union_frontier, Q.aDc hQ aOO] at hcl
    exact hcl.resolve_right (Set.disjoint_left.mp hdis hx)
  refine ⟨Q.ef8 P
    hQ aOO hP amM fq, ?_⟩
  rw [hclosed]
  ext x
  constructor
  · intro hx
    refine ⟨Or.inr hx, ?_⟩
    intro hxi
    have hxb : x ∈ P.boundary ℝ := hcap ▸ And.intro (subset_closure hxi) hx
    exact hxi.1 hxb
  · rintro ⟨hx | hx, hxi⟩
    · have hxb : x ∈ P.boundary ℝ := by
        rw [closure_eq_self_union_frontier, P.aDc hP amM] at hx
        exact hx.resolve_left hxi
      exact (hcap.symm ▸ hxb).2
    · exact hx
end dO
end
section
open Set Metric Geometry
namespace dO
private theorem abih {E : Type*} [Qe E]
    {S A : Set E} (hS : IsClosed S) (hA : IsClosed A)
    (abii : closure (interior S) = S) (b0A : closure (interior A) = A)
    (hAS : A ⊆ interior S) :
    closure (interior (S \ interior A)) = S \ interior A ∧
      frontier (S \ interior A) = frontier S ∪ frontier A := by
  have hi : interior (S \ interior A) = interior S \ A := by
    simp only [sdiff_eq, interior_inter, interior_compl, b0A]
  have hclosed : IsClosed (S \ interior A) := hS.sdiff isOpen_interior
  have hreg : closure (interior (S \ interior A)) = S \ interior A := by
    apply Subset.antisymm (closure_minimal interior_subset hclosed)
    intro x hx
    rw [hi]
    by_cases hxS : x ∈ interior S
    · have an3 : x ∈ closure (Aᶜ) := by
        rw [closure_compl]
        exact hx.2
      have h := isOpen_interior.closure_inter (s := Aᶜ) ⟨an3, hxS⟩
      simpa only [inter_comm, Set.sdiff_eq] using h
    · have hxA : x ∉ A := fun h => hxS (hAS h)
      exact hA.isOpen_compl.closure_inter ⟨abii.symm ▸ hx.1, hxA⟩
  refine ⟨hreg, ?_⟩
  rw [frontier, hclosed.closure_eq, hi, frontier, hS.closure_eq, frontier, hA.closure_eq]
  ext x
  constructor
  · rintro ⟨⟨hxS, eBC⟩, hxnot⟩
    by_cases iUM : x ∈ interior S
    · exact Or.inr ⟨by by_contra hxA; exact hxnot ⟨iUM, hxA⟩, eBC⟩
    · exact Or.inl ⟨hxS, iUM⟩
  · rintro (⟨hxS, iUM⟩ | ⟨hxA, eBC⟩)
    · exact ⟨⟨hxS, fun h => iUM (hAS (interior_subset h))⟩, fun h => iUM h.1⟩
    · exact ⟨⟨interior_subset (hAS hxA), eBC⟩, fun h => h.2 hxA⟩
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1
theorem gVq {n : ℕ} (P : Polygon V2 (n + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (bh7 : P.boundary ℝ ⊆ ball 0 1) :
    frontier (D \ P.inside) = R ∪ P.boundary ℝ ∧
      ∃ K : SimplicialComplex ℝ V2, K.faces.Finite ∧ K.space = D \ P.inside := by
  obtain ⟨_, hiP, hfP, hsP⟩ := cET P
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hP amM (convex_ball _ _) bh7
  have mXw : closure (interior D) = D := by
    rw [interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]
  have mXx : closure (interior (closure P.inside)) = closure P.inside := by rw [hiP]
  have hPD : closure P.inside ⊆ interior D := by
    rw [interior_closedBall _ one_ne_zero]
    exact hsP
  obtain ⟨hreg, hf⟩ := abih isClosed_closedBall isClosed_closure
    mXw mXx hPD
  rw [hiP] at hreg hf
  rw [frontier_closedBall _ one_ne_zero, hfP] at hf
  refine ⟨hf, ?_⟩
  let U := PoincareMT.aY.dO.aK2
  have hU : U.vH := PoincareMT.aY.dO.a7i
  obtain ⟨J, hJ, hJs⟩ := (U.aSn hU).a8k
    (P.aSn hP) (U.bew hU)
    (P.bew hP)
  have cW : J.space = frontier (D \ P.inside) := by
    rw [hJs, U.a69 hU, P.a69 hP, hf]
    exact congrArg (fun s => s ∪ P.boundary ℝ) PoincareMT.aY.dO.bD9
  have hclosed : IsClosed (D \ P.inside) := by
    rw [← hiP]
    exact isClosed_closedBall.sdiff isOpen_interior
  obtain ⟨K, _, hK, _, hKs, _⟩ :=
    SimplicialComplex.q80
      ((isCompact_closedBall (0 : V2) 1).of_isClosed_subset hclosed sdiff_subset)
      hreg J hJ cW
  exact ⟨K, hK, hKs⟩
theorem abij {m n : ℕ}
    (P : Polygon V2 (m + 3)) (Q : Polygon V2 (n + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hQ : Q.vH) (aOO : Function.Injective Q)
    (bh7 : P.boundary ℝ ⊆ ball 0 1) (cpM : Q.boundary ℝ ⊆ ball 0 1) :
    ∃ K : SimplicialComplex ℝ V2, K.faces.Finite ∧
      K.space = D \ (P.inside ∪ Q.inside) := by
  obtain ⟨_, K, hK, hKs⟩ := gVq P hP amM bh7
  obtain ⟨_, L, hL, hLs⟩ := gVq Q hQ aOO cpM
  obtain ⟨J, hJ, hJs⟩ := K.a2f L hK hL
  refine ⟨J, hJ, ?_⟩
  rw [hJs, hKs, hLs]
  ext x
  simp only [mem_inter_iff, mem_sdiff, mem_union]
  tauto
end dO
end
section
open Set Metric Geometry
open scoped Pointwise
namespace Geometry.SimplicialComplex
theorem eBB
    {ι : Type*} [Fintype ι] (z : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ J : SimplicialComplex ℝ (ι → ℝ),
      J.faces.Finite ∧ J.space = closedBall z r := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    arl (ι := ι)
  let A : (ι → ℝ) →ᴬ[ℝ] (ι → ℝ) :=
    ContinuousAffineMap.const ℝ (ι → ℝ) z + r • ContinuousAffineMap.id ℝ (ι → ℝ)
  obtain ⟨J, hJ, hJs, _⟩ := (K.wY A).a9z hK
  refine ⟨J, hJ, hJs.trans ?_⟩
  rw [hKs]
  have himage : A '' closedBall (0 : ι → ℝ) 1 =
      (fun y => z + y) '' ((fun y : ι → ℝ => r • y) '' closedBall 0 1) := by
    rw [image_image]
    rfl
  rw [himage]
  change z +ᵥ r • closedBall (0 : ι → ℝ) 1 = closedBall z r
  exact affinity_unitClosedBall hr z
theorem ef5
    {ι : Type*} [Fintype ι] {O : Set (ι → ℝ)} (hO : IsOpen O)
    {z : ι → ℝ} (hz : z ∈ O) :
    ∃ (r : ℝ) (J : SimplicialComplex ℝ (ι → ℝ)),
      0 < r ∧ J.faces.Finite ∧ J.space = closedBall z (3 * r) ∧
      J.space ⊆ O ∧ closure (ball z r) ⊆ ball z (2 * r) ∧
      closure (ball z (2 * r)) ⊆ interior J.space := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO z hz
  let r := ε / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have h3r : 0 ≤ 3 * r := by positivity
  obtain ⟨J, hJ, hJs⟩ := eBB z h3r
  have hclosure (s : ℝ) : closure (ball z s) ⊆ closedBall z s :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  refine ⟨r, J, hr, hJ, hJs, ?_, ?_, ?_⟩
  · rw [hJs]
    intro y hy
    apply hball
    exact (mem_closedBall.mp hy).trans_lt (by dsimp [r]; linarith)
  · intro y hy
    exact (mem_closedBall.mp (hclosure r hy)).trans_lt (by linarith)
  · rw [hJs]
    intro y hy
    apply ball_subset_interior_closedBall
    exact (mem_closedBall.mp (hclosure (2 * r) hy)).trans_lt (by linarith)
end Geometry.SimplicialComplex
end
section
open Set Geometry Filter
open scoped Topology
namespace OpenPartialHomeomorph
variable {M E ι : Type*} [Qe M] [T2Space M]
  [LocallyCompactSpace M] [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abhz
    (e : ι → Qb M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ y : M, ∃ i, y ∈ (e i).source)
    {R : Set M} (B : Qb M E) (ell : E →ᴬ[ℝ] ℝ)
    (v : E) (hnorm : ell.contLinear v = 1)
    (aXD : ∀ i, (e i).symm.trans B ∈ jz E)
    (hBR : ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))
    {x : M} (hxB : x ∈ B.source) :
    ∃ (g : M → ℝ) (V : Set M), IsOpen V ∧ x ∈ V ∧ Qp g ∧
      (∀ i, k7 (g ∘ (e i).symm) (e i).target) ∧
      (∀ y ∈ R, 0 ≤ g y) ∧ (∀ y, y ∉ R → g y ≤ 0) ∧
      (∀ y ∈ frontier R, g y = 0) ∧
      (∀ y ∈ V, y ∈ interior R → 0 < g y) ∧
      ∀ y ∈ V, y ∉ R → g y < 0 := by
  classical
  obtain ⟨w, C, V, hC, hCB, hV, hxV, hwc, hwu, cl4, ara, blT⟩ :=
    gUe e lV hcover
      isCompact_singleton B.open_source (singleton_subset_iff.mpr hxB)
  let g : M → ℝ := B.source.indicator
    (fun y => max (-w y) (min (w y) (ell (B y))))
  have bU9 (y : M) (hy : y ∈ B.source) :
      g y = max (-w y) (min (w y) (ell (B y))) := indicator_of_mem hy _
  have b3C (y : M) (hy : y ∉ B.source) : g y = 0 := indicator_of_notMem hy _
  have aLD (y : M) (hy : y ∉ C) : g y = 0 := by
    by_cases hyB : y ∈ B.source
    · rw [bU9 y hyB, ara y hy, neg_zero]
      exact max_eq_left (min_le_left _ _)
    · exact b3C y hyB
  have hgc : Qp g := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hyB : y ∈ B.source
    · have oA : ContinuousAt
          (fun z => max (-w z) (min (w z) (ell (B z)))) y :=
        hwc.continuousAt.neg.max (hwc.continuousAt.min
          (ell.continuous.continuousAt.comp (B.continuousAt hyB)))
      apply ContinuousAt.congr oA
      filter_upwards [B.open_source.mem_nhds hyB] with z hz
      exact (bU9 z hz).symm
    · apply (continuousAt_const : ContinuousAt (fun _ : M => (0 : ℝ)) y).congr_of_eventuallyEq
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds
        (show y ∉ C from fun hy => hyB (hCB hy))] with z hz
      exact aLD z hz
  have abw (i : ι) : k7 (g ∘ (e i).symm) (e i).target := by
    let T := (e i).symm.trans B
    have hT : k7 (T : E → E) T.source :=
      ((aTW E T).mp (aXD i)).1
    have hell : k7 (ell ∘ T) T.source := by
      simpa only [preimage_univ, inter_univ] using
        (adV ell isOpen_univ).comp hT
    have hwT := (blT i).mono T.open_source (fun _ hy => hy.1)
    have hlocal : k7 (g ∘ (e i).symm) T.source := by
      apply (hwT.neg.max (hwT.min hell)).congr
      intro y hy
      exact (bU9 ((e i).symm y) hy.2).symm
    let W : Set E := (e i).target ∩ (e i).symm ⁻¹' Cᶜ
    have hW : IsOpen W := (e i).symm.continuousOn.isOpen_inter_preimage
      (e i).open_target hC.isClosed.isOpen_compl
    have cU5 : k7 (g ∘ (e i).symm) W := by
      apply (adV (ContinuousAffineMap.const ℝ E (0 : ℝ)) hW).congr
      intro y hy
      exact (aLD ((e i).symm y) hy.2).symm
    apply k7.locality
    intro y hy
    by_cases hyB : (e i).symm y ∈ B.source
    · exact ⟨T.source, ⟨hy, hyB⟩,
        hlocal.mono ((e i).open_target.inter T.open_source) inter_subset_right⟩
    · exact ⟨W, ⟨hy, fun hz => hyB (hCB hz)⟩,
        cU5.mono ((e i).open_target.inter hW) inter_subset_right⟩
  have hlin : ell.toAffineMap.linear ≠ 0 := by
    intro hzero
    have hv : ell.toAffineMap.linear v = 1 := hnorm
    rw [hzero, LinearMap.zero_apply] at hv
    exact zero_ne_one hv
  have cW := B.aN7 ell hlin hBR
  have hVB : V ⊆ B.source := by
    intro y hy
    apply hCB
    by_contra hyC
    exact one_ne_zero ((cl4 hy).symm.trans (ara y hyC))
  refine ⟨g, V, hV, hxV (mem_singleton x), hgc, abw, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hyR
    by_cases hyB : y ∈ B.source
    · rw [bU9 y hyB]
      exact (le_min (hwu y).1 ((hBR y hyB).mp hyR)).trans (le_max_right _ _)
    · exact (b3C y hyB).symm.le
  · intro y hyR
    by_cases hyB : y ∈ B.source
    · rw [bU9 y hyB]
      have mXp : ell (B y) < 0 := lt_of_not_ge (fun h => hyR ((hBR y hyB).mpr h))
      exact max_le (neg_nonpos.mpr (hwu y).1) ((min_le_right _ _).trans mXp.le)
    · exact (b3C y hyB).le
  · intro y hyR
    by_cases hyB : y ∈ B.source
    · rw [bU9 y hyB, (cW.apply_mem_iff hyB).mpr hyR,
        min_eq_right (hwu y).1, max_eq_right (neg_nonpos.mpr (hwu y).1)]
    · exact b3C y hyB
  · intro y hyV hyR
    have hyB := hVB hyV
    have hnonneg := (hBR y hyB).mp (interior_subset hyR)
    have hne : ell (B y) ≠ 0 := by
      intro hzero
      exact disjoint_left.mp disjoint_interior_frontier hyR
        ((cW.apply_mem_iff hyB).mp hzero)
    rw [bU9 y hyB]
    have ar3 : 0 < w y := by rw [cl4 hyV]; norm_num
    exact (lt_min ar3 (lt_of_le_of_ne hnonneg hne.symm)).trans_le (le_max_right _ _)
  · intro y hyV hyR
    have hyB := hVB hyV
    have mXp : ell (B y) < 0 := lt_of_not_ge (fun h => hyR ((hBR y hyB).mpr h))
    rw [bU9 y hyB]
    apply max_lt
    · rw [cl4 hyV]
      norm_num
    · exact (min_le_right _ _).trans_lt mXp
end OpenPartialHomeomorph
end
section
open Set Topology
namespace PoincareMT.aY.dO
theorem q3d {X : Type*} [Qe X]
    {U : Set X} (hU : IsOpen U) (f : ℝ → X) (hf : Qp f)
    {T : ℝ} (hT : 0 < T) (hzero : f 0 ∈ U) (j6 : f T ∉ U) :
    ∃ t ∈ Ioc (0 : ℝ) T, f t ∈ frontier U ∧ MapsTo f (Ico 0 t) U := by
  let A := Icc (0 : ℝ) T ∩ f ⁻¹' Uᶜ
  have hA : Qf A := isCompact_Icc.inter_right (hU.isClosed_compl.preimage hf)
  obtain ⟨t, ht, asM⟩ := hA.exists_isLeast ⟨T, ⟨hT.le, le_rfl⟩, j6⟩
  have htpos : 0 < t := lt_of_le_of_ne ht.1.1 (by
    intro heq
    exact ht.2 (heq ▸ hzero))
  have aeP : MapsTo f (Ico 0 t) U := by
    intro s hs
    by_contra hnot
    exact (not_le_of_gt hs.2) (asM ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, hnot⟩)
  refine ⟨t, ⟨htpos, ht.1.2⟩, ?_, aeP⟩
  refine ⟨?_, fun hi ↦ ht.2 (interior_subset hi)⟩
  apply closure_mono aeP.image_subset
  apply mem_closure_image hf.continuousAt
  rw [closure_Ico htpos.ne]
  exact ⟨htpos.le, le_rfl⟩
theorem aa7K {S : Set (ℝ × ℝ)} (hS : Qf S)
    (hne : (interior S).Nonempty) :
    ∃ a ∈ frontier S, ∃ b ∈ frontier S, a.1 < b.1 ∧
      ∀ z ∈ S, a.1 ≤ z.1 ∧ z.1 ≤ b.1 := by
  have hSne : S.Nonempty := hne.mono interior_subset
  obtain ⟨a, ha, hmin⟩ := hS.exists_isMinOn hSne continuous_fst.continuousOn
  obtain ⟨b, hb, hmax⟩ := hS.exists_isMaxOn hSne continuous_fst.continuousOn
  have hbounds : ∀ z ∈ S, a.1 ≤ z.1 ∧ z.1 ≤ b.1 := fun z hz ↦ ⟨hmin hz, hmax hz⟩
  have hopen : IsOpen (Prod.fst '' interior S) := isOpenMap_fst _ isOpen_interior
  have hsub : Prod.fst '' interior S ⊆ Icc a.1 b.1 := by
    rintro z ⟨w, hw, rfl⟩
    exact hbounds w (interior_subset hw)
  have hstrict : ∀ z ∈ interior S, a.1 < z.1 ∧ z.1 < b.1 := by
    intro z hz
    have hh := interior_maximal hsub hopen (mem_image_of_mem Prod.fst hz)
    simpa only [interior_Icc, mem_Ioo] using hh
  obtain ⟨z, hz⟩ := hne
  refine ⟨a, ⟨subset_closure ha, ?_⟩, b, ⟨subset_closure hb, ?_⟩,
    ((hstrict z hz).1.trans (hstrict z hz).2), hbounds⟩
  · exact fun hi ↦ (lt_irrefl a.1) (hstrict a hi).1
  · exact fun hi ↦ (lt_irrefl b.1) (hstrict b hi).2
theorem aa7L {S T : Set (ℝ × ℝ)}
    (hS : Qf S) (hSne : (interior S).Nonempty) (hT : Qf T)
    (hST : S ⊆ interior T) :
    ∃ a ∈ frontier S, ∃ b ∈ frontier S, ∃ l r : ℝ,
      0 < l ∧ 0 < r ∧ a.1 < b.1 ∧
      (a.1 - l, a.2) ∈ frontier T ∧ (b.1 + r, b.2) ∈ frontier T ∧
      (∀ u ∈ Ico (0 : ℝ) l, (a.1 - u, a.2) ∈ interior T) ∧
      (∀ u ∈ Ico (0 : ℝ) r, (b.1 + u, b.2) ∈ interior T) ∧
      (∀ u : ℝ, 0 < u → (a.1 - u, a.2) ∉ S) ∧
      (∀ u : ℝ, 0 < u → (b.1 + u, b.2) ∉ S) ∧
      Disjoint ((fun u : ℝ ↦ (a.1 - u, a.2)) '' Icc 0 l)
        ((fun u : ℝ ↦ (b.1 + u, b.2)) '' Icc 0 r) := by
  obtain ⟨a, ha, b, hb, hab, hbounds⟩ := aa7K hS hSne
  have haS := hS.isClosed.frontier_subset ha
  have hbS := hS.isClosed.frontier_subset hb
  obtain ⟨M, hM, hbound⟩ := hT.isBounded.exists_pos_norm_le
  let L := M + |a.1| + 1
  let R := M + |b.1| + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hleft : (a.1 - L, a.2) ∉ interior T := by
    intro hx
    have hh := (norm_fst_le (a.1 - L, a.2)).trans (hbound _ (interior_subset hx))
    rw [Real.norm_eq_abs] at hh
    have ha' := le_abs_self a.1
    have hh' := neg_le_abs (a.1 - L)
    dsimp [L] at *
    linarith
  have hright : (b.1 + R, b.2) ∉ interior T := by
    intro hx
    have hh := (norm_fst_le (b.1 + R, b.2)).trans (hbound _ (interior_subset hx))
    rw [Real.norm_eq_abs] at hh
    have hb' := neg_le_abs b.1
    have hh' := le_abs_self (b.1 + R)
    dsimp [R] at *
    linarith
  obtain ⟨l, hl, mSp, aa7M⟩ := q3d isOpen_interior
    (fun u : ℝ ↦ (a.1 - u, a.2)) (by fun_prop) hL (by simpa using hST haS) hleft
  obtain ⟨r, hr, bx9, aa7N⟩ := q3d isOpen_interior
    (fun u : ℝ ↦ (b.1 + u, b.2)) (by fun_prop) hR (by simpa using hST hbS) hright
  have cW : frontier (interior T) ⊆ frontier T := frontier_interior_subset
  refine ⟨a, ha, b, hb, l, r, hl.1, hr.1, hab, cW mSp, cW bx9,
    aa7M, aa7N, ?_, ?_, ?_⟩
  · intro u hu hx
    have hh := (hbounds _ hx).1
    dsimp at hh
    linarith
  · intro u hu hx
    have hh := (hbounds _ hx).2
    dsimp at hh
    linarith
  · apply Set.disjoint_left.mpr
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
    have hh := congrArg Prod.fst heq
    dsimp at hh
    linarith [hu.1, hv.1]
end PoincareMT.aY.dO
end
section
open Set Metric Topology
namespace PoincareMT.aY.dO
open PoincareMT Poincare.Manifold.kG
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Plane" => (ℝ × ℝ)
theorem aa7I
    {n : ℕ} (P : Polygon Plane (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    {U : Set Plane} (hPU : closure P.inside ⊆ U)
    (gamma : C(Q2, U)) (kN : ∀ x, (gamma x : Plane) ∈ closure P.inside) :
    FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) = 1 := by
  obtain ⟨e, _⟩ := P.qVe hP hinj
  let : Qn (closedBall (0 : Plane) 1) :=
    (convex_closedBall (0 : Plane) 1).contractibleSpace
      ⟨0, mem_closedBall_self (by norm_num)⟩
  let : Qn (closure P.inside) := e.contractibleSpace
  let lifted : C(Q2, closure P.inside) :=
    ⟨fun x ↦ ⟨gamma x, kN x⟩,
      (continuous_subtype_val.comp gamma.continuous).subtype_mk _⟩
  let inclusion : C(closure P.inside, U) :=
    ⟨fun x ↦ ⟨x, hPU x.property⟩, continuous_subtype_val.subtype_mk _⟩
  have aag := (SimplyConnectedSpace.paths_homotopic
    (acZ.map lifted.continuous) (Path.refl (lifted ajf))).map inclusion
  exact Path.Homotopic.Quotient.eq.mpr aag
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem aa3H
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {D S R : Set E} (hD : c8 V2 D S)
    (cW : D ∩ frontier R = S) (gamma : Q2 ≃ₜ S) (kN : gamma.f8) :
    ∃ b : D2 ≃ₜ D, b.f8 ∧
      (∀ x : Q2, (b ⟨x, sphere_subset_closedBall x.property⟩ : E) = (gamma x : E)) ∧
      ∀ x : D2, (b x : E) ∈ frontier R ↔ (x : V2) ∈ Q2 := by
  obtain ⟨b, hb, ae5, fq⟩ :=
    arl.exists_extension hD gamma kN
  refine ⟨b, hb, fun x ↦ congrArg Subtype.val (ae5 x), ?_⟩
  intro x
  have hmem : (b x : E) ∈ S ↔ (b x : E) ∈ frontier R := by
    rw [← cW]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(b x).property, h⟩⟩
  exact hmem.symm.trans (fq x).symm
end PoincareMT.aY.dO
end
section
open AbstractSimplicialComplex PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.dO
def aSr {V : Type*} [Qh V]
    (number : V → ℕ) (t : Finset V) (a b : V) : ZMod 2 :=
  aqM number t {a, b} + if number b < number a then 1 else 0
theorem mSZ {V : Type*} [Qh V]
    (number : V → ℕ) (t : Finset V) {a b : V} (hn : number a ≠ number b) :
    aSr number t a b + aSr number t b a = 1 := by
  rcases lt_or_gt_of_ne hn with h | h
  · simp only [aSr, Finset.pair_comm b a,
      if_pos h, if_neg (not_lt_of_gt h)]
    rw [add_zero, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · simp only [aSr, Finset.pair_comm b a,
      if_pos h, if_neg (not_lt_of_gt h)]
    rw [add_zero, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
theorem mS0 {V : Type*} [Qh V]
    (number : V → ℕ) {v a b : V} (kiN : number v ≠ number a)
    (q3H : number v ≠ number b) (hnab : number a ≠ number b) :
    aSr number {v, a, b} v a +
      aSr number {v, a, b} v b = 1 := by
  have hva : v ≠ a := fun h ↦ kiN (congrArg number h)
  have hvb : v ≠ b := fun h ↦ q3H (congrArg number h)
  have hab : a ≠ b := fun h ↦ hnab (congrArg number h)
  have hda : ({v, a, b} : Finset V) \ {v, a} = {b} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hdb : ({v, a, b} : Finset V) \ {v, b} = {a} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    grind
  simp only [aSr, aqM, hda, hdb, Finset.sum_singleton]
  rcases lt_or_gt_of_ne kiN with h₀ | h₀ <;>
    rcases lt_or_gt_of_ne q3H with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne hnab with h₂ | h₂
  all_goals first | omega | skip
  all_goals
    norm_num [hva, hvb, hab, h₀, h₁, h₂, not_lt_of_gt h₀, not_lt_of_gt h₁,
      not_lt_of_gt h₂, Finset.filter_insert, Finset.filter_singleton]
    decide
theorem iSm {V : Type*} [Qh V]
    (number : V → ℕ) (t u : Finset V) (a b : V) (st su : ZMod 2)
    (h : (st + aqM number t {a, b}) +
      (su + aqM number u {a, b}) = 1) :
    (st + aSr number t a b) +
      (su + aSr number u a b) = 1 := by
  unfold aSr
  calc
    _ = ((st + aqM number t {a, b}) +
        (su + aqM number u {a, b})) +
        ((if number b < number a then 1 else 0 : ZMod 2) +
          (if number b < number a then 1 else 0 : ZMod 2)) := by ring
    _ = 1 := by rw [h, CharTwo.add_self_eq_zero, add_zero]
theorem q3I {V : Type*} [Qh V]
    (number : V → ℕ) (v : V) (p : ℕ → V) (t : ℕ → Finset V)
    (sigma : ℕ → ZMod 2) (n : ℕ)
    (adp : ∀ k ≤ n, t k = {v, p k, p (k + 1)})
    (aeu : ∀ k ≤ n, number v ≠ number (p k) ∧
      number v ≠ number (p (k + 1)) ∧ number (p k) ≠ number (p (k + 1)))
    (hcancel : ∀ k < n,
      (sigma k + aqM number (t k) {v, p (k + 1)}) +
        (sigma (k + 1) + aqM number (t (k + 1)) {v, p (k + 1)}) = 1) :
    (sigma 0 + aSr number (t 0) v (p 0)) +
      (sigma n + aSr number (t n) v (p (n + 1))) = 1 := by
  induction n with
  | zero =>
      have hp := aeu 0 (Nat.le_refl 0)
      have h := mS0 number hp.1 hp.2.1 hp.2.2
      rw [← adp 0 (Nat.le_refl 0)] at h
      calc
        _ = (sigma 0 + sigma 0) +
            (aSr number (t 0) v (p 0) +
              aSr number (t 0) v (p 1)) := by ring
        _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add, h]
  | succ n ih =>
      have aeH := ih (fun k hk ↦ adp k (hk.trans (Nat.le_succ n)))
        (fun k hk ↦ aeu k (hk.trans (Nat.le_succ n)))
        (fun k hk ↦ hcancel k (hk.trans_le (Nat.le_succ n)))
      have mD := iSm number (t n) (t (n + 1))
        v (p (n + 1)) (sigma n) (sigma (n + 1)) (hcancel n (Nat.lt_succ_self n))
      have hp := aeu (n + 1) (Nat.le_refl _)
      have hlast := mS0 number hp.1 hp.2.1 hp.2.2
      rw [← adp (n + 1) (Nat.le_refl _)] at hlast
      have hlast' :
          (sigma (n + 1) + aSr number (t (n + 1)) v (p (n + 1))) +
            (sigma (n + 1) + aSr number (t (n + 1)) v (p (n + 1 + 1))) =
            1 := by
        calc
          _ = (sigma (n + 1) + sigma (n + 1)) +
              (aSr number (t (n + 1)) v (p (n + 1)) +
                aSr number (t (n + 1)) v (p (n + 1 + 1))) := by ring
          _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add, hlast]
      linear_combination aeH - mD + hlast'
theorem aa8H {V : Type*} [Qh V]
    (number : V → ℕ) (v : V) (p : ℕ → V) (t : ℕ → Finset V)
    (sigma : ℕ → ZMod 2) (n : ℕ)
    (adp : ∀ k ≤ n, t k = {v, p k, p (k + 1)})
    (aeu : ∀ k ≤ n, number v ≠ number (p k) ∧
      number v ≠ number (p (k + 1)) ∧ number (p k) ≠ number (p (k + 1)))
    (hcancel : ∀ k < n,
      (sigma k + aqM number (t k) {v, p (k + 1)}) +
        (sigma (k + 1) + aqM number (t (k + 1)) {v, p (k + 1)}) = 1) :
    sigma 0 + aSr number (t 0) (p 0) v =
      sigma n + aSr number (t n) v (p (n + 1)) := by
  have hchain := q3I number v p t sigma n
    adp aeu hcancel
  have ano := mSZ number (t 0)
    (aeu 0 (Nat.zero_le n)).1
  have aEM : sigma 0 + sigma 0 = 0 := CharTwo.add_self_eq_zero _
  linear_combination ano - hchain + aEM
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
open scoped unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem aa3L
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) {b : Set E}
    (hb : c8 (ℝ × ℝ) b (P.boundary ℝ)) :
    ∃ (e : Q ≃ₜ P.boundary ℝ) (d : V2 → E), e.f8 ∧
      fF d D ∧ Topology.IsEmbedding (fun x : D => d x) ∧
      d '' D = b ∧ (∀ x : Q, d x = (e x : E)) ∧
      (∀ x : D, d x ∈ P.boundary ℝ ↔ (x : V2) ∈ Q) ∧
      (e ajf : E) = P 0 ∧
      ∀ (i : Fin (n + 3)) (u s : unitInterval),
        (n + 3 : ℝ) * (s : ℝ) = (i : ℝ) + (u : ℝ) →
        (e (acZ s) : E) =
          AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) (u : ℝ) := by
  obtain ⟨e, he, hbase, oA⟩ := kia P hP hinj
  obtain ⟨H, hH, fq, hiff⟩ :=
    (arl (ι := Fin 2)).exists_extension hb e he
  obtain ⟨d, hd, hHd⟩ := hH
  have hemb : Topology.IsEmbedding (fun x : D => d x) := by
    have hfun : (fun x : D => d x) = fun x : D => (H x : E) :=
      funext fun x => (hHd x).symm
    rw [hfun]
    exact Topology.IsEmbedding.subtypeVal.comp H.isEmbedding
  have himage : d '' D = b := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hHd ⟨x, hx⟩]
      exact (H ⟨x, hx⟩).property
    · intro hy
      refine ⟨H.symm ⟨y, hy⟩, (H.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hHd, H.apply_symm_apply]
  refine ⟨e, d, he, hd, hemb, himage, ?_, ?_, hbase, oA⟩
  · intro x
    have h := congrArg Subtype.val (fq x)
    rw [hHd] at h
    exact h
  · intro x
    have h := hiff x
    rw [hHd] at h
    exact h.symm
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
open scoped unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
theorem mJZ
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {S U V : Set E} {a b : E} (hS : c8 (ℝ × ℝ) S (U ∪ V))
    (hab : a ≠ b) (hUV : U ∩ V = {a, b})
    (p0 : I01 ≃ₜ U) (p1 : I01 ≃ₜ V)
    (hp0 : p0.f8) (hp1 : p1.f8)
    (bBu : (p0 (0 : unitInterval) : E) = a)
    (bvx : (p0 (1 : unitInterval) : E) = b)
    (bwh : (p1 (0 : unitInterval) : E) = a)
    (bGo : (p1 (1 : unitInterval) : E) = b) :
    ∃ (H : Q ≃ₜ (U ∪ V : Set E)) (d : V2 → E),
      H.f8 ∧ fF d D ∧
      Topology.IsEmbedding (fun x : D => d x) ∧ d '' D = S ∧
      (∀ x : Q, d x = (H x : E)) ∧
      (∀ x : D, d x ∈ U ∪ V ↔ (x : V2) ∈ Q) ∧
      (∀ t : I01, d (acZ (bNm false t)) = p0 t) ∧
      (∀ t : I01, d (acZ (bNm true t)) = p1 t) ∧
      ∃ hbase : (H ajf : E) = a,
        ((acZ.map (continuous_subtype_val.comp H.continuous)).cast
          hbase.symm hbase.symm) =
          ((cwV p0).cast bBu.symm bvx.symm).trans
            ((cwV p1).cast bwh.symm bGo.symm).symm := by
  obtain ⟨H, hH, h0, h1, hbase, aM0⟩ :=
    q1R hab hUV p0 p1 hp0 hp1 bBu bvx bwh bGo
  obtain ⟨G, hG, lW, hiff⟩ :=
    (arl (ι := Fin 2)).exists_extension hS H hH
  obtain ⟨d, hd, hval⟩ := hG
  have hemb : Topology.IsEmbedding (fun x : D => d x) := by
    have heq : (fun x : D => d x) = fun x : D => (G x : E) := funext fun x => (hval x).symm
    rw [heq]
    exact Topology.IsEmbedding.subtypeVal.comp G.isEmbedding
  have himage : d '' D = S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hval ⟨x, hx⟩ ▸ (G ⟨x, hx⟩).property
    · intro hy
      refine ⟨G.symm ⟨y, hy⟩, (G.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hval, G.apply_symm_apply]
  have hdH (x : Q) : d x = (H x : E) := by
    have h := congrArg Subtype.val (lW x)
    rwa [hval] at h
  refine ⟨H, d, hH, hd, hemb, himage, hdH, ?_, ?_, ?_, hbase, aM0⟩
  · intro x
    have h := hiff x
    rw [hval] at h
    exact h.symm
  · intro t
    exact (hdH _).trans (h0 t)
  · intro t
    exact (hdH _).trans (h1 t)
theorem aa4D
    {E F X ι : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    [Qe X] (e : ι → Qb X F)
    {S : Set E} {f : E → X} (hf : e5 e f S)
    {d : V2 → E} (hd : fF d D) (himage : d '' D = S) :
    e5 e (f ∘ d) D ∧ (f ∘ d) '' D = f '' S := by
  have hcopy := hd
  obtain ⟨K, hK, hKs, _⟩ := hcopy
  have hdK : fF d K.space := by simpa only [hKs] using hd
  have hmaps : MapsTo d K.space S := fun x hx => himage.subset ⟨x, hKs.subset hx, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa only [hKs] using hf.afH K hK hdK hmaps
  · rw [image_comp, himage]
end PoincareMT.aY.dO
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dO
theorem f5W
    {E V X ι κ : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qh E] [Qa V] [Qc ℝ V]
    [FiniteDimensional ℝ V] [Qe X] [Finite κ]
    (e : ι → Qb X V)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space)
    {A : Set X} (hA : IsClosed A)
    (G : ↥(K.space ∩ f ⁻¹' A) → Qb X V)
    (hG : ∀ q i, (e i).symm.trans (G q) ∈ jz V)
    (hpoint : ∀ q, f q ∈ (G q).source)
    (J : κ → SimplicialComplex ℝ E) (hJ : ∀ a, (J a).faces.Finite)
    (hJK : ∀ a, (J a).space ⊆ K.space) (a : κ)
    (hJa : (J a).space = K.space ∩ f ⁻¹' A) :
    ∃ (N : SimplicialComplex ℝ E) (L : κ → SimplicialComplex ℝ E),
      N.faces.Finite ∧ N.aqi K ∧
      (∀ j, L j ≤ N ∧ (L j).space = (J j).space ∧
        ∀ s ∈ N.faces, (∀ v ∈ s, v ∈ (L j).vertices) → s ∈ (L j).faces) ∧
      ∀ p ∈ (L a).vertices, ∃ q : ↥(K.space ∩ f ⁻¹' A),
        MapsTo f (N.jZ p).space (G q).source ∧
        (N.jZ p).n9 (G q ∘ f) := by
  classical
  choose idx hidx using hcover
  let H (q : K.space) : Qb X V :=
    if h : f q ∈ A then G ⟨q, q.property, h⟩
    else (e (idx (f q))).restrOpen Aᶜ hA.isOpen_compl
  have hH (q : K.space) (i : ι) : (e i).symm.trans (H q) ∈ jz V := by
    dsimp only [H]
    split_ifs with h
    · exact hG _ i
    · apply (amL _).mpr
      exact ((amL _).mp (he i (idx (f q)))).mono
        ((e i).symm.trans ((e (idx (f q))).restrOpen Aᶜ hA.isOpen_compl)).open_source
        (fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
  have hHp (q : K.space) : f q ∈ (H q).source := by
    dsimp only [H]
    split_ifs with h
    · exact hpoint _
    · exact ⟨hidx (f q), h⟩
  obtain ⟨N, L, hN, hNK, hL, ac6⟩ :=
    hf.egu K hK H hH hHp J hJ hJK
  refine ⟨N, L, hN, hNK, hL, ?_⟩
  intro p hp
  have hpN : p ∈ N.vertices := (hL a).1 hp
  have hpA : f p ∈ A := (hJa.subset ((hL a).2.1.subset ((L a).vertices_subset_space hp))).2
  have aJo : p ∈ (N.jZ p).space :=
    (N.jZ p).vertices_subset_space ⟨hpN, by
      simpa only [Finset.pair_eq_singleton] using (show {p} ∈ N.faces from hpN)⟩
  obtain ⟨q, hmap, n8⟩ := ac6 p hpN
  have hq : f q ∈ A := by
    by_contra hn
    have hpH := hmap aJo
    dsimp only [H] at hpH
    rw [dif_neg hn] at hpH
    exact hpH.2 hpA
  refine ⟨⟨q, q.property, hq⟩, ?_⟩
  simpa only [H, dif_pos hq] using And.intro hmap n8
end PoincareMT.aY.dO
end
section
open Set
namespace Geometry
theorem e5.mVn
    {E F X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qe X] [T2Space X]
    {e : ι → Qb X F}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space)
    (hlocal : IsLocallyInjective (fun x : K.space => f x)) :
    ∃ L : SimplicialComplex ℝ (E × E), L.faces.Finite ∧
      L.space = {z | z.1 ∈ K.space ∧ z.2 ∈ K.space ∧
        f z.1 = f z.2 ∧ z.1 ≠ z.2} := by
  classical
  let : CompactSpace K.space :=
    isCompact_iff_compactSpace.mp (K.adC hK)
  let B : Set (K.space × K.space) := {z | f z.1 = f z.2 ∧ z.1 ≠ z.2}
  have hB : Qf B := hlocal.abpt hf.continuousOn.domRestrict
  choose L W hL hW hzW hLB hWL using fun z : B =>
    hf.abpm he K hK z.val.1 z.val.2
      z.property.1 z.property.2
  obtain ⟨T, hT⟩ := hB.elim_finite_subcover W hW
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzW ⟨z, hz⟩⟩)
  obtain ⟨J, hJ, hJs, _⟩ := SimplicialComplex.bcW
    (fun z : T => L z) (fun z => hL z)
  refine ⟨J, hJ, hJs.trans ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := mem_iUnion.mp hz
    exact hLB a ha
  · intro hz
    let pair : K.space × K.space := (⟨z.1, hz.1⟩, ⟨z.2, hz.2.1⟩)
    have hpair : pair ∈ B :=
      ⟨hz.2.2.1, fun h => hz.2.2.2 (congrArg Subtype.val h)⟩
    obtain ⟨a, haT, hpa⟩ := mem_iUnion₂.mp (hT hpair)
    exact mem_iUnion.mpr ⟨⟨a, haT⟩, hWL a pair hpa hz.2.2.1⟩
end Geometry
end
section
open Set Geometry
namespace Geometry
theorem abpu
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (c d : ℝ)
    (hinter : ∀ x : E × ℝ,
      x ∈ convexHull ℝ ({(0, a), (0, b), (u, c)} : Set (E × ℝ)) →
      x ∈ convexHull ℝ ({(0, a), (0, b), (v, d)} : Set (E × ℝ)) → x.1 = 0) :
    ∀ t : ℝ, 0 < t → u ≠ t • v := by
  obtain ⟨U, hU, aO7, iRf⟩ := dXT hu ha hb c
  obtain ⟨V, hV, aNU, f8G⟩ := dXT hv ha hb d
  intro t ht heq
  obtain ⟨r, hr, klz⟩ := Set.eBU
    ((hU.inter hV).mem_nhds ⟨aO7, aNU⟩) ((u, 0) : E × ℝ)
  have fO := (iRf _ klz.1).mpr ⟨r, hr.1.le, rfl⟩
  have kJ := (f8G _ klz.2).mpr
    ⟨r * t, mul_nonneg hr.1.le ht.le, by
      change r • u = (r * t) • v
      rw [heq, mul_smul]⟩
  exact smul_ne_zero hr.1.ne' hu (hinter _ fO kJ)
local notation "V2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem mHI
    {u v : V2} (hu : u ≠ 0) (hv : v ≠ 0) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (c d : ℝ)
    (hinter : ∀ x : C3,
      x ∈ convexHull ℝ ({(0, a), (0, b), (u, c)} : Set C3) →
      x ∈ convexHull ℝ ({(0, a), (0, b), (v, d)} : Set C3) → x.1 = 0)
    {O : Set C3} (hO : IsOpen O) (dgP : (0 : C3) ∈ O) :
    ∃ H : Qb C3 C3,
      (0 : C3) ∈ H.source ∧ H.source ⊆ O ∧ H 0 = 0 ∧
      H ∈ jz C3 ∧
      (∀ x ∈ H.source, (H x).2 = x.2) ∧
      ∀ x ∈ H.source,
        (x ∈ convexHull ℝ ({(0, a), (0, b), (u, c)} : Set C3) ∪
          convexHull ℝ ({(0, a), (0, b), (v, d)} : Set C3)) ↔ (H x).1.1 = 0 := by
  have bAh := abpu hu hv ha hb c d hinter
  obtain ⟨F, akw, avB, mZq, mZr⟩ :=
    ContinuousLinearMap.abpv hu hv bAh
  obtain ⟨V, hV, aNU, f8G⟩ := dXT hu ha hb c
  obtain ⟨W, hW, aTp, abpw⟩ := dXT hv ha hb d
  let U := O ∩ (V ∩ W)
  have hU : IsOpen U := hO.inter (hV.inter hW)
  let H := F.toOpenPartialHomeomorphOfImageEq U hU (F '' U) rfl
  have hsource : H.source = U := rfl
  have yI (x : C3) : H x = F x := rfl
  have hF : k7 F univ ∧
      k7 F.symm univ := akw
  refine ⟨H, ⟨dgP, aNU, aTp⟩, fun _ hx => hx.1, avB, ?_,
    fun x _ => mZq x, ?_⟩
  · exact ⟨hF.1.mono H.open_source (subset_univ _),
      hF.2.mono H.open_target (subset_univ _)⟩
  · intro x hx
    have hxU := hsource.subset hx
    rw [yI]
    exact (or_congr (f8G x hxU.2.1) (abpw x hxU.2.2)).trans (mZr x)
end Geometry
end
section
open Set Geometry
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U G X ι : Type*}
  [Qa U] [Qc ℝ U] [FiniteDimensional ℝ U]
  [Qa G] [Qc ℝ G] [FiniteDimensional ℝ G]
  [Qh G] [Qe X]
theorem mPY
    {e : ι → Qb X V3} {N : Set X}
    (he : PoincareMT.aY.j3 e N)
    (S : SimplicialComplex ℝ U) (hS : S.faces.Finite)
    {f : U → X} (hf : e5 e f S.space) (v0 : S.space)
    (hfN : MapsTo f S.space N)
    (F : X → G)
    (akw : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (K0 L0 : SimplicialComplex ℝ G) (hK0 : K0.faces.Finite) (gRa : L0 ≤ K0)
    (aGr : K0.space = F '' N) (e0r : L0.space = F '' frontier N)
    (J0 : N ≃ₜ K0.space) (hJF : ∀ x : N, (J0 x : G) = F x)
    (r8 : ∀ x ∈ N, ∃ (i : ι) (V : Set X) (a : G →ᴬ[ℝ] V3),
      IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V) :
    ∃ (K : SimplicialComplex ℝ G) (A : Fin 2 → SimplicialComplex ℝ G)
      (J : N ≃ₜ K.space) (g : G → N),
      K.faces.Finite ∧ K.aqi K0 ∧
      (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
      K.space = F '' N ∧ (A 0).space = F '' frontier N ∧
      (A 1).space = F '' (f '' S.space) ∧
      (∀ x : N, (J x : G) = F x) ∧
      Qm g K.space ∧
      (∀ z : K.space, (g z : X) = (J.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      (∀ p ∈ K.vertices, ∃ B : Qb X V3,
        MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        (K.jZ p).n9 (fun z => B (g z)) ∧
        (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y))) ∧
      ∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4 := by
  classical
  obtain ⟨D0, hD0, mHF⟩ :=
    (hf.aQN S hS akw).a9z
  have q04 : D0.space = F '' (f '' S.space) := by
    rw [mHF, image_image]
    rfl
  let A0 : Fin 2 → SimplicialComplex ℝ G := ![L0, D0]
  have hA0 (a : Fin 2) : (A0 a).faces.Finite := by
    fin_cases a
    · exact hK0.subset gRa
    · exact hD0
  have f8y (a : Fin 2) : (A0 a).space ⊆ K0.space := by
    fin_cases a
    · exact SimplicialComplex.zV gRa
    · change D0.space ⊆ K0.space
      rw [q04, aGr]
      exact image_mono (image_subset_iff.mpr hfN)
  let x0 : N := ⟨f v0, hfN v0.property⟩
  obtain ⟨g, hgc, ag6, abw⟩ :=
    PoincareMT.aY.c4w e K0 hK0 J0 F
      (subset_refl N) x0 hJF r8
  choose B eIx dtD aa16 using
    fun q : K0.space => he.f6L (g q)
  obtain ⟨K, A, hK, asp, hA, ac6⟩ :=
    abw.egu K0 hK0 B dtD eIx A0 hA0 f8y
  let J : N ≃ₜ K.space := J0.trans (Homeomorph.setCongr asp.aaN.symm)
  have gTL (x : N) : (J x : G) = F x := hJF x
  have kdN (z : K.space) : (g z : X) = (J.symm z : X) :=
    ag6 ⟨z, asp.aaN.subset z.property⟩
  have hgc' : Qm g K.space := asp.aaN.symm ▸ hgc
  have mHG : e5 e (fun z => (g z : X)) K.space :=
    asp.aaN.symm ▸ abw
  have ehq (p : G) (hp : p ∈ K.vertices) :
      ∃ B : Qb X V3,
        MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        (K.jZ p).n9 (fun z => B (g z)) ∧
        (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) := by
    obtain ⟨q, hmap, n8⟩ := ac6 p hp
    refine ⟨B q, hmap, dtD q, n8, ?_⟩
    rcases aa16 q with hint | ⟨ell, v, hv, _, kF⟩
    · exact Or.inl hint
    · exact Or.inr ⟨ell, v, hv, kF⟩
  refine ⟨K, A, J, g, hK, asp,
    fun a => ⟨(hA a).1, hK.subset (hA a).1, (hA a).2.2⟩,
    asp.aaN.trans aGr, (hA 0).2.1.trans e0r,
    (hA 1).2.1.trans q04, gTL, hgc', kdN, mHG, ehq, ?_⟩
  apply PoincareMT.aY.gQW K hK J g kdN
  intro p hp
  obtain ⟨B, hsource, _, n8, wD⟩ := ehq p hp
  exact ⟨B, hsource, n8, wD⟩
end Geometry.aaU
end
section
open Set Geometry PreAbstractSimplicialComplex.afK
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {G X : Type*} [Qa G] [Qc ℝ G]
  [FiniteDimensional ℝ G] [Qh G] [Qe X]
  (K : SimplicialComplex ℝ G) (hK : K.faces.Finite) [Fintype K.vertices]
  (L : SimplicialComplex ℝ G) (hLK : L ≤ K)
  (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ L.vertices) → s ∈ L.faces)
  {N : Set X} (hN : IsClosed N) (J : N ≃ₜ K.space) (F : X → G) (g : G → N)
  (hJF : ∀ x : N, (J x : G) = F x)
  (hg : ∀ z : K.space, (g z : X) = (J.symm z : X))
  (hLs : L.space = F '' frontier N)
  (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
  (ac6 : ∀ p ∈ K.vertices, ∃ B : Qb X V3,
    MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
    (K.jZ p).n9 (fun z => B (g z)) ∧
    (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)))
include hK hLK kL hN J F g hJF hg hLs hpure ac6
omit [Fintype K.vertices] in
theorem q03 (hconn : IsConnected K.space) :
    (dt4 K.lJ.toPreAbstractSimplicialComplex).Connected := by
  have fq (z : G) (hz : z ∈ K.space) :
      (g z : X) ∈ frontier N ↔ z ∈ L.space := by
    rw [hLs]
    exact PoincareMT.aY.bUK J F g hJF hg
      hN.frontier_subset ⟨z, hz⟩
  have abz := PoincareMT.aY.mNz
    K hK L hLK kL J g hg fq ac6
  exact K.aa14
    (K.aa15 hK hpure hconn abz)
end Geometry.aaU
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qh E] [Qe X]
open Classical in
theorem aa03
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    {R : Set X} (hFR : frontier R ⊆ R) (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (fq : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ A.space)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
      MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)))
    {p : E} (hp : p ∈ K.vertices) :
    let Q := K.aaQ {p}
    (∀ s ∈ Q.faces, ∃ t ∈ Q.faces, s ⊆ t ∧ t.card = 3) ∧
      IsConnected Q.space ∧
      (∀ q ∈ Q.vertices, IsConnected (Q.aaQ {q}).space) ∧
      (∀ e ∈ Q.faces, e.card = 2 →
        {t : Finset E | t ∈ Q.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard =
          if insert p e ∈ A.faces then 1 else 2) ∧
      (p ∈ A.vertices → ∃ e ∈ Q.faces, e.card = 2 ∧
        {t : Finset E | t ∈ Q.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 1) ∧
      (p ∉ A.vertices → ∀ e ∈ Q.faces, e.card = 2 →
        {t : Finset E | t ∈ Q.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2) := by
  classical
  let Q := K.aaQ {p}
  have hpure := gQW K hK H g hg ac6
  have hfac := iNW
    K hK A hAK kL H g hg fq hpure ac6
  have abz := mNz
    K hK A hAK kL H g hg fq ac6
  have hcount (e : Finset E) (he : e ∈ Q.faces) (hec : e.card = 2) :
      {t : Finset E | t ∈ Q.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard =
        if insert p e ∈ A.faces then 1 else 2 := by
    rw [K.aa1M he hec]
    have hjoin : insert p e ∈ K.faces := by
      simpa only [Finset.singleton_union] using he.2.2
    have hcard : (insert p e).card = 3 := by
      rw [Finset.card_insert_of_notMem (Finset.disjoint_singleton_left.mp he.2.1), hec]
    by_cases hb : insert p e ∈ A.faces
    · rw [if_pos hb]
      exact (hfac _ hjoin hcard).1 hb
    · rw [if_neg hb]
      exact (hfac _ hjoin hcard).2 hb
  refine ⟨K.aa1N hpure p,
    abz {p} hp (by simp), ?_, hcount, ?_, ?_⟩
  · intro q hq
    rw [K.khs _ _ hq.2.1]
    apply abz _ hq.2.2
    have hpq : p ≠ q := by
      simpa only [Finset.disjoint_singleton_left, Finset.mem_singleton] using hq.2.1
    rw [Finset.singleton_union, Finset.card_pair hpq]
    omega
  · intro hpA
    have awY := dtL
      K A hK hAK hFR H g hg fq ac6
    obtain ⟨e, he, hec, heA⟩ := K.aa1O A hAK awY.1 hpA
    refine ⟨e, he, hec, ?_⟩
    rw [hcount e he hec, if_pos heA]
  · intro hpA e he hec
    rw [hcount e he hec, if_neg
      (SimplicialComplex.aa1P A hpA e)]
end PoincareMT.aY
end
section
open Set Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qh E] [Qe X]
noncomputable def q7I
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    [Fintype A.vertices]
    {R : Set X} (hFR : frontier R ⊆ R) (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (fq : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ A.space)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qb X V3,
      MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) :
    LinearMap.ker (apR A.lJ.toPreAbstractSimplicialComplex)
      ≃ₗ[ZMod 2] LinearMap.ker
        (ak5 A.lJ.toPreAbstractSimplicialComplex).dualMap := by
  classical
  have hA : A.faces.Finite := hK.subset hAK
  obtain ⟨hpure, aKZ, abz⟩ := dtL
    K A hK hAK hFR H g hg fq ac6
  apply A.abk0 hpure
  · intro e
    rw [A.cwO e]
    let s : Finset E := e.val.map (Function.Embedding.subtype _)
    have hs : s ∈ A.faces := e.property.1
    have hsc : s.card = 2 := by
      simpa only [s, Finset.card_map] using e.property.2
    have ace : (A.aaQ s).vertices.ncard =
        {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard := by
      simpa only [hsc] using A.a7d s
    exact ace.symm.trans (aKZ s hs hsc)
  · intro p
    exact ((A.aaQ {p.val}).bns
      (SimplicialComplex.cwM hA _) (abz p.val p.property)).preconnected
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
theorem q4j
    {E X : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qe X] {Q U V : Set E} {a b : E} {Z : Set X}
    (hab : a ≠ b) (hUV : U ∩ V = {a, b}) (hcover : U ∪ V = Q)
    (hV : c8 ℝ V {a, b})
    (p : I01 ≃ₜ U) (hp : p.f8)
    (hp0 : (p (0 : unitInterval) : E) = a) (hp1 : (p (1 : unitInterval) : E) = b)
    (f : E → X) (hf : Qm f Q) (hfZ : MapsTo f Q Z)
    (P : Path a b) (hP : ∀ t, P t ∈ V) {x y : Z} (A B : Path x y)
    (hA : ∀ t : I01, (A t : X) = f (p t))
    (hB : ∀ t : I01, (B t : X) = f (P t)) :
    ∃ (H : Q2 ≃ₜ Q) (R : Path x x), H.f8 ∧
      (H ajf : E) = a ∧
      (∀ t : I01, (R t : X) = f (H (acZ t))) ∧
      R.Homotopic (A.trans B.symm) := by
  obtain ⟨q, hq, hq0, hq1⟩ := hV.aDH hab
  obtain ⟨G, hG, _, _, hbase, aM0⟩ :=
    q1R hab hUV p q hp hq hp0 hp1 hq0 hq1
  let H : Q2 ≃ₜ Q := (Homeomorph.setCongr rfl).trans
    (G.trans (Homeomorph.setCongr hcover))
  have hH : H.f8 := hG.setCongr rfl hcover
  have hVQ : V ⊆ Q := subset_union_right.trans hcover.subset
  have hx : (x : X) = f a := by simpa only [Path.source] using hB 0
  have hy : (y : X) = f b := by simpa only [Path.target] using hB 1
  let C : Path x y :=
    { toFun t := ⟨f (q t), hfZ (hVQ (q t).property)⟩
      continuous_toFun := (hf.comp_continuous
        (continuous_subtype_val.comp q.continuous) (fun t ↦ hVQ (q t).property)).subtype_mk _
      source' := Subtype.ext ((congrArg f hq0).trans hx.symm)
      target' := Subtype.ext ((congrArg f hq1).trans hy.symm) }
  have hhom : C.Homotopic B :=
    kih q f (hf.mono hVQ) (hfZ.mono hVQ Subset.rfl)
      ((cwV q).cast hq0.symm hq1.symm) P
      (fun t ↦ (q t).property) hP C B (fun _ ↦ rfl) hB
  have hval (t : I01) : ((A.trans C.symm) t : X) = f (H (acZ t)) := by
    have hv := congrArg (fun r : Path a a ↦ r t) aM0
    change (G (acZ t) : E) =
      (((cwV p).cast hp0.symm hp1.symm).trans
        ((cwV q).cast hq0.symm hq1.symm).symm) t at hv
    change ((A.trans C.symm) t : X) = f (G (acZ t))
    rw [hv]
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact hA _
    · rfl
  exact ⟨H, A.trans C.symm, hH, hbase, hval, (Path.Homotopic.refl A).hcomp hhom.symm₂⟩
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.ehe
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
variable (L : Submodule ℤ V1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "pi" => awr (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
def fuD (b : Bool) : Set X :=
  univ ×ˢ ((QuotientAddGroup.mk : V1 → V1 ⧸ L.toAddSubgroup) '' transverse b)
theorem aa0b (b : Bool) : IsOpen (fuD L b) :=
  isOpen_univ.prod (QuotientAddGroup.isOpenMap_coe _ (aa0c b))
theorem e17 (b : Bool) :
    wQ b ⊆ D2 ×ˢ closedBall (0 : V1) 2 := by
  intro x hx
  exact ⟨hx.1, mem_closedBall_zero_iff.mpr (mOn hx.2).2.le⟩
theorem aa0d {b : Bool} {x : V2 × V1} (hx : x ∈ wQ b) :
    pi x ∈ fuD L b := ⟨mem_univ _, x.2, hx.2, rfl⟩
variable {α : Type*}
  {e : α → Qb (lY (Fin 2) (Fin 1) L) V3}
  {h : Qb (V2 × V1) V3}
  (retained : aQR (Fin 2) (Fin 1) L e h)
include retained
theorem aa0a : Disjoint (fuD L false) (fuD L true) := by
  apply disjoint_left.mpr
  rintro z ⟨_, y, hy, hyz⟩ ⟨_, w, hw, hwz⟩
  have h0 : (0 : V2) ∈ D2 := by simp
  have heq : pi (0, y) = pi (0, w) := Prod.ext rfl (hyz.trans hwz.symm)
  have hi := retained.cEw
    (e17 false ⟨h0, hy⟩) (e17 true ⟨h0, hw⟩) heq
  have hyw : y = w := congrArg Prod.snd hi
  subst w
  exact disjoint_left.mp aa0e hy hw
def ehf (b : Bool) : TopologicalSpace.Opens V3 :=
  ⟨(e retained.index).target ∩ (e retained.index).symm ⁻¹' fuD L b,
    (e retained.index).symm.continuousOn.isOpen_inter_preimage
      (e retained.index).open_target (aa0b L b)⟩
theorem aaZ5 (b : Bool) :
    (ehf L retained b : Set V3) ⊆ (e retained.index).target := inter_subset_left
theorem gTv {b : Bool} {x : V2 × V1} (hx : x ∈ wQ b) :
    (e retained.index).symm (h x) = pi x := by
  rw [← retained.formula x (e17 b hx)]
  exact (e retained.index).left_inv (retained.contains x (e17 b hx))
theorem mOo (b : Bool) : slab h b ⊆ (ehf L retained b : Set V3) := by
  rintro z ⟨x, hx, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [← retained.formula x (e17 b hx)]
    exact (e retained.index).mapsTo (retained.contains x (e17 b hx))
  · change (e retained.index).symm (h x) ∈ fuD L b
    rw [gTv L retained hx]
    exact aa0d L hx
theorem aaZ4 (b : Bool) : Nonempty (ehf L retained b) := by
  have hx : ((0 : V2), height b) ∈ wQ b :=
    ⟨by simp, iQx b⟩
  exact ⟨⟨h (0, height b), mOo L retained b ⟨_, hx, rfl⟩⟩⟩
theorem aa0f (b : Bool) :
    (Subtype.val : ehf L retained b → V3) ''
        {z : ehf L retained b | (e retained.index).symm (z : V3) ∈ R} = slab h b := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, hve⟩ := y.property.2.2
    let x : V2 × V1 := (((e retained.index).symm y).1, v)
    have hx : x ∈ wQ b := ⟨hy.1, hv⟩
    have r8 : pi x = (e retained.index).symm y := Prod.ext rfl hve
    refine ⟨x, hx, ?_⟩
    rw [← retained.formula x (e17 b hx), r8]
    exact (e retained.index).right_inv y.property.1
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨h x, mOo L retained b ⟨x, hx, rfl⟩⟩, ?_, rfl⟩
    change (e retained.index).symm (h x) ∈ R
    rw [gTv L retained hx]
    exact ⟨hx.1, mem_univ _⟩
theorem aa0g {b : Bool} {x : V2 × V1} (hx : x ∈ wQ b) :
    pi x ∈ bD1 (Fin 2) (Fin 1) L 2 \
      bD1 (Fin 2) (Fin 1) L 1 := by
  refine ⟨⟨x, e17 b hx, rfl⟩, ?_⟩
  rintro ⟨y, hy, heq⟩
  have hy2 : y ∈ D2 ×ˢ closedBall (0 : V1) 2 :=
    ⟨hy.1, closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2) hy.2⟩
  have hi : y = x := retained.cEw hy2 (e17 b hx) heq
  have hx1 : ‖x.2‖ ≤ 1 := mem_closedBall_zero_iff.mp (hi ▸ hy.2)
  exact (not_le_of_gt (mOn hx.2).1) hx1
omit retained in
theorem aa0h {b : Bool} {x : V2 × V1} (hx : x ∈ wQ b) :
    pi x ∈ pi '' (D2 ×ˢ ball (0 : V1) 2) :=
  ⟨x, ⟨hx.1, mem_ball_zero_iff.mpr (mOn hx.2).2⟩, rfl⟩
theorem aa0i (b : Bool) (x : D2) :
    (e retained.index).symm (bUY h b x) ∈ frontier R ↔ (x : V2) ∈ Q2 := by
  rw [show bUY h b x = h ((x : V2), height b) from rfl,
    gTv L retained ⟨x.property, iQx b⟩]
  rw [p7, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
  exact and_iff_left (mem_univ _)
def aNW (b : Bool) : Set (ehf L retained b) :=
  {z | (e retained.index).symm (z : V3) ∈ R}
theorem aa0j (b : Bool) (x : D2) :
    (e retained.index).symm (bUY h b x) ∈ R := by
  change (e retained.index).symm (h ((x : V2), height b)) ∈ R
  rw [gTv L retained ⟨x.property, iQx b⟩]
  exact ⟨x.property, mem_univ _⟩
noncomputable def q0g
    (hsource : D2 ×ˢ (univ : Set V1) ⊆ h.source) (b : Bool) :
    C(D2, aNW L retained b) where
  toFun x := ⟨⟨bUY h b x, mOo L retained b
    ⟨((x : V2), height b), ⟨x.property, iQx b⟩, rfl⟩⟩,
      aa0j L retained b x⟩
  continuous_toFun := ((h.continuousOn.comp_continuous
    (continuous_subtype_val.prodMk continuous_const)
    (fun x => hsource ⟨x.property, mem_univ _⟩)).subtype_mk _).subtype_mk _
theorem aaZ7
    (hsource : D2 ×ˢ (univ : Set V1) ⊆ h.source) (b : Bool) (x : Q2) :
    ((q0g L retained hsource b ⟨x, sphere_subset_closedBall x.property⟩ :
      ehf L retained b) : V3) = (rim h hsource b x : V3) := rfl
theorem aaZ8
    (hsource : D2 ×ˢ (univ : Set V1) ⊆ h.source) (b : Bool) (x : Q2) :
    (e retained.index).symm (rim h hsource b x) ∈ frontier R :=
  (aa0i L retained b
    ⟨x, sphere_subset_closedBall x.property⟩).mpr x.property
theorem aaZ9 (b : Bool) (z : aNW L retained b) :
    (e retained.index).symm ((z : ehf L retained b) : V3) ∈
        bD1 (Fin 2) (Fin 1) L 2 \
          bD1 (Fin 2) (Fin 1) L 1 ∧
      (e retained.index).symm ((z : ehf L retained b) : V3) ∈
        pi '' (D2 ×ˢ ball (0 : V1) 2) := by
  have hz : ((z : ehf L retained b) : V3) ∈ slab h b :=
    (aa0f L retained b).subset ⟨z, z.property, rfl⟩
  obtain ⟨x, hx, heq⟩ := hz
  rw [← heq, gTv L retained hx]
  exact ⟨aa0g L retained hx, aa0h L hx⟩
end PoincareMT.aY.dO.ehe
end
section
open Set Metric
namespace PoincareMT.aY.dO
theorem q0h
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] {α : Type*}
    (e : α → Qb (lY ι κ L) (Fin 3 → ℝ))
    {h : Qb ((ι → ℝ) × (κ → ℝ)) (Fin 3 → ℝ)}
    (retained : aQR ι κ L e h)
    {U K : Set ((ι → ℝ) × (κ → ℝ))}
    (hU : IsOpen U) (hbounded : Bornology.IsBounded U) (hK : IsClosed K)
    (lU : K ⊆ (closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 2) \
      (closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 1))
    (o9 : K ⊆ closedBall (0 : ι → ℝ) 1 ×ˢ ball (0 : κ → ℝ) 2)
    (eRq : K ∩ (sphere (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ))) ⊆
      sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2))
    (cW : frontier U = K ∪
      (sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2)))
    (iQy : frontier (closure U) = frontier U)
    (s : oG e ((awr ι κ L '' K) ∪
      aCn ι κ L (3 / 2))) :
    Nonempty (dgT ι κ L e
      (awr ι κ L '' K)) := by
  let pi := awr ι κ L
  obtain ⟨hbounds, hstrict, lP, bkK, htrace⟩ :=
    aa0J hU hbounded hK lU o9 eRq cW
  have hcompact : Qf (closure U) := hbounded.isCompact_closure
  have ko : closure U ⊆ (univ : Set (ι → ℝ)) ×ˢ ball (0 : κ → ℝ) 2 :=
    fun x hx ↦ ⟨mem_univ _, (hstrict hx).2⟩
  have q0o : frontier (pi '' closure U) =
      (pi '' K) ∪ aCn ι κ L (3 / 2) := by
    rw [retained.aa0R hcompact ko, iQy, cW, image_union]
    rfl
  refine ⟨{
    region := pi '' closure U
    compact := hcompact.image iQB
    bem := image_mono lP
    iQC := image_mono hbounds
    mOF := image_mono hstrict
    mOG := ?_
    frontier_eq := q0o
    gTx := ?_
    sphere := q0o.symm ▸ s
  }⟩
  · intro q hq
    obtain ⟨x, hx, heq⟩ := hq
    let xr : closedBall (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ)) :=
      ⟨x, hx.1, mem_univ _⟩
    have hxr : khe (L := L) xr = q := Subtype.ext heq
    rw [← hxr]
    exact (retained.aa0S ko xr
      ⟨mem_univ _, closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hx.2⟩).mpr
        (bkK hx)
  · rw [aa0T]
    exact congrArg (fun A ↦ pi '' A) htrace
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qh E] [Qe X]
theorem aa17
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {p : E} (hp : p ∈ K.vertices) (ah0 : (g p : X) ∈ frontier R)
    (B : Qb X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z)))
    (wD : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    Qn (K.aaQ {p}).space := by
  classical
  let a : E → V3 := fun z => B (g z)
  let S := K.jZ p
  have a7e : {p} ∈ K.faces := K.mem_vertices.mp hp
  have hsS : {p} ∈ S.faces := ⟨a7e, by simpa using a7e⟩
  have hpS : p ∈ S.space := S.subset_space hsS (Finset.mem_singleton_self p)
  rcases wD with hinterior | ⟨ell, v, hv, kF⟩
  · exact False.elim (ah0.2
      (interior_maximal hinterior B.open_source (hsource hpS)))
  obtain ⟨hinj, O, hO, hpO, hOB, hOR⟩ :=
    K.gRz hK H g hg hp B hsource
  let J := n8.afc hinj
  have hS : S.faces.Finite := hK.subset (fun _ ht => ht.1)
  have hJ : J.faces.Finite := n8.apx hinj hS
  have hpJ : a p ∈ J.vertices := by
    apply J.mem_vertices.mpr
    have hsJ := (n8.aNm hinj (S.subset_space hsS)).mpr hsS
    simpa only [Finset.image_singleton] using hsJ
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    exact zero_ne_one hval
  have cW := B.aN7 ell hell kF
  have hzero : ell (a p) = 0 :=
    (cW.apply_mem_iff (hsource hpS)).mpr ah0
  have ate : Qn (J.aaQ {a p}).space := by
    apply J.aa2d hJ hpJ ell hell hzero
      (V := B '' O)
    · rw [n8.akX hinj]
      rintro _ ⟨z, hz, rfl⟩
      exact (kF (g z) (hsource hz)).mp (g z).property
    · exact B.isOpen_image_of_subset_source hO hOB
    · exact mem_image_of_mem B hpO
    · rw [n8.akX hinj]
      rintro z ⟨⟨x, xQ, rfl⟩, e0g⟩
      obtain ⟨y, hy, hyx⟩ := hOR ⟨xQ, (kF x (hOB xQ)).mpr e0g⟩
      exact ⟨y, hy, congrArg B hyx⟩
  let : Qn (J.aaQ (({p} : Finset E).image a)).space := by
    rw [Finset.image_singleton]
    exact ate
  have iUE :=
    (n8.q3P hinj hS hsS).contractibleSpace
  have hSl : S.aaQ {p} = K.aaQ {p} := by
    change (K.jZ p).aaQ {p} = K.aaQ {p}
    rw [← K.bUL]
    exact K.coZ (Finset.Subset.refl _)
  rwa [hSl] at iUE
end PoincareMT.aY
end
section
open Set
namespace Geometry
theorem q7k
    {E F X Y ι κ : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    [Qe X] [T2Space X] [Qe Y] [T2Space Y]
    {e : ι → Qb X F} {d : κ → Qb Y F}
    (K K₀ K₁ : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hK₀ : K₀ ≤ K₁) (hK₁ : K₁ ≤ K)
    {f : E → X} (hf : e5 e f K.space)
    {h : E → Y} (hh : e5 d h K.space)
    (σ : Finset E) (hsource : K₁.space = K₀.space ∪ convexHull ℝ (σ : Set E))
    (Q : Qb X F) (B : Qb Y F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz F)
    (hB : ∀ i, (d i).symm.trans B ∈ jz F)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite) (hcv : Convex ℝ J.space)
    (hJQ : J.space ⊆ Q.target) (hJB : J.space ⊆ B.target)
    (hfree : ∀ x ∈ convexHull ℝ (σ : Set E),
      x ∉ K₀.space → Q (f x) ∈ interior J.space)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P P₀ : SimplicialComplex ℝ F) (L : K₀.faces → SimplicialComplex ℝ F),
      P.faces.Finite ∧ P₀.faces.Finite ∧
      P.space = Q '' (f '' K₁.space ∩ Q.source) ∩ J.space ∧
      P₀.space = Q '' (f '' K₀.space ∩ Q.source) ∩ J.space ∧
      P₀.space ⊆ P.space ∧ P.space ⊆ J.space ∧
      P.space ∩ frontier J.space ⊆ P₀.space ∧
      (∀ τ : K₀.faces, (L τ).faces.Finite ∧
        (L τ).space = B '' (h '' convexHull ℝ (τ.val : Set E) ∩ B.source) ∩ J.space ∧
        ∀ a ∈ (L τ).faces, a.card ≤ τ.val.card) ∧
      ∃ R T T₀ : SimplicialComplex ℝ F,
        R.faces.Finite ∧ R.aqi J ∧ T ≤ R ∧ T.space = P.space ∧
        T₀ ≤ T ∧ T₀.space = P₀.space ∧
        (∀ a ∈ T.faces, (∀ v ∈ a, v ∈ T₀.vertices) → a ∈ T₀.faces) ∧
        ∃ H : aCl J.space P₀.space ε,
          R.n9 (H.map 1) ∧
          (∃ V : SimplicialComplex ℝ F,
            V.faces.Finite ∧ V.space = H.map 1 '' P.space) ∧
          ∀ τ a, a ∈ T.faces → a ∉ T₀.faces → ∀ b, b ∈ (L τ).faces →
            affineSpan ℝ (H.map 1 '' (a : Set F) ∪ (b : Set F)) = ⊤ ∨
              Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (a : Set F))))
                (convexHull ℝ (b : Set F)) := by
  have f92 : K₁.faces.Finite := hK.subset hK₁
  have gVl : K₀.faces.Finite := f92.subset hK₀
  let : Finite K₀.faces := gVl.to_subtype
  have hf₁ := hf.restrict_finite K₁ f92 (SimplicialComplex.zV hK₁)
  obtain ⟨P, P₀, hP, hP₀, hPs, a55, aGq, hPJ, cW⟩ :=
    hf₁.q77 K₁ K₀ f92 hK₀ hsource Q hQ J hJ hJQ hfree
  choose L hL hLs mW7 using fun τ : K₀.faces =>
    hh.gRN K hK (hK₁ (hK₀ τ.property)) B hB J hJ hJB
  obtain ⟨R, T, T₀, hR, hRJ, hT, hTs, hT₀, cK7, kL, H, a18, bUh, bUM⟩ :=
    J.qMt P P₀ hJ hP hP₀ hcv aGq hPJ cW
      L hL hε
  exact ⟨P, P₀, L, hP, hP₀, hPs, a55, aGq, hPJ, cW,
    fun τ => ⟨hL τ, hLs τ, mW7 τ⟩,
    R, T, T₀, hR, hRJ, hT, hTs, hT₀, cK7, kL, H, a18, bUh, bUM⟩
end Geometry
end
section
open Set
namespace Geometry
theorem abg1
    {E F X Y ι κ : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    [Qe X] [T2Space X] [Qe Y] [T2Space Y]
    {e : ι → Qb X F} {d : κ → Qb Y F}
    (K K₀ K₁ : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hK₀ : K₀ ≤ K₁) (hK₁ : K₁ ≤ K)
    {f : E → X} (hf : e5 e f K.space)
    {h : E → Y} (hh : e5 d h K.space)
    (σ : Finset E) (hsource : K₁.space = K₀.space ∪ convexHull ℝ (σ : Set E))
    (Q : Qb X F) (B : Qb Y F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz F)
    (hB : ∀ i, (d i).symm.trans B ∈ jz F)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite) (hcv : Convex ℝ J.space)
    (hJQ : J.space ⊆ Q.target) (hJB : J.space ⊆ B.target)
    (hfree : ∀ x ∈ convexHull ℝ (σ : Set E),
      x ∉ K₀.space → Q (f x) ∈ interior J.space)
    (A : AffineSubspace ℝ F)
    (cSz : ∀ x ∈ K₁.space, f x ∈ Q.source → Q (f x) ∈ A)
    (h9Q : ∀ x ∈ K₀.space, h x ∈ B.source → B (h x) ∈ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P P₀ : SimplicialComplex ℝ F) (L : K₀.faces → SimplicialComplex ℝ F),
      P.faces.Finite ∧ P₀.faces.Finite ∧
      P.space = Q '' (f '' K₁.space ∩ Q.source) ∩ J.space ∧
      P₀.space = Q '' (f '' K₀.space ∩ Q.source) ∩ J.space ∧
      P₀.space ⊆ P.space ∧ P.space ⊆ J.space ∧
      P.space ∩ frontier J.space ⊆ P₀.space ∧ P.space ⊆ A ∧
      (∀ τ : K₀.faces, (L τ).faces.Finite ∧
        (L τ).space = B '' (h '' convexHull ℝ (τ.val : Set E) ∩ B.source) ∩ J.space ∧
        (∀ a ∈ (L τ).faces, a.card ≤ τ.val.card) ∧ (L τ).space ⊆ A) ∧
      ∃ R T T₀ : SimplicialComplex ℝ F,
        R.faces.Finite ∧ R.aqi J ∧ T ≤ R ∧ T.space = P.space ∧
        T₀ ≤ T ∧ T₀.space = P₀.space ∧
        (∀ a ∈ T.faces, (∀ v ∈ a, v ∈ T₀.vertices) → a ∈ T₀.faces) ∧
        ∃ H : aCl J.space P₀.space ε,
          R.n9 (H.map 1) ∧
          (∀ t x, H.map t x - x ∈ A.direction) ∧
          (∃ V : SimplicialComplex ℝ F,
            V.faces.Finite ∧ V.space = H.map 1 '' P.space) ∧
          ∀ τ a, a ∈ T.faces → a ∉ T₀.faces → ∀ b, b ∈ (L τ).faces →
            affineSpan ℝ (H.map 1 '' (a : Set F) ∪ (b : Set F)) = A ∨
              Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (a : Set F))))
                (convexHull ℝ (b : Set F)) := by
  have f92 : K₁.faces.Finite := hK.subset hK₁
  have gVl : K₀.faces.Finite := f92.subset hK₀
  let : Finite K₀.faces := gVl.to_subtype
  have hf₁ := hf.restrict_finite K₁ f92 (SimplicialComplex.zV hK₁)
  obtain ⟨P, P₀, hP, hP₀, hPs, a55, aGq, hPJ, cW⟩ :=
    hf₁.q77 K₁ K₀ f92 hK₀ hsource Q hQ J hJ hJQ hfree
  have hPA : P.space ⊆ A := by
    intro z hz
    obtain ⟨⟨y, ⟨⟨x, hx, rfl⟩, hfx⟩, rfl⟩, _⟩ := hPs.subset hz
    exact cSz x hx hfx
  choose L hL hLs mW7 using fun τ : K₀.faces =>
    hh.gRN K hK (hK₁ (hK₀ τ.property)) B hB J hJ hJB
  have hLA (τ : K₀.faces) : (L τ).space ⊆ A := by
    intro z hz
    obtain ⟨⟨y, ⟨⟨x, hx, rfl⟩, hhx⟩, rfl⟩, _⟩ := (hLs τ).subset hz
    exact h9Q x (K₀.convexHull_subset_space τ.property hx) hhx
  obtain ⟨R, T, T₀, hR, hRJ, hT, hTs, hT₀, cK7, kL,
    H, a18, eDB, bUh, bUM⟩ :=
    J.abg2 P P₀ hJ hP hP₀ hcv aGq hPJ
      cW A hPA L hL hLA hε
  exact ⟨P, P₀, L, hP, hP₀, hPs, a55, aGq, hPJ, cW, hPA,
    fun τ => ⟨hL τ, hLs τ, mW7 τ, hLA τ⟩,
    R, T, T₀, hR, hRJ, hT, hTs, hT₀, cK7, kL,
    H, a18, eDB, bUh, bUM⟩
end Geometry
end
section
open Set Metric
namespace Geometry.SimplicialComplex
theorem mWR
    {E ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E]
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hA : A.faces.Finite)
    (hAK : A.space ⊆ K.space)
    (U : ι → Set K.space) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x : K.space, ∃ i, x ∈ U i) :
    ∃ R B : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.aqi K ∧ B.faces.Finite ∧ B ≤ R ∧
      B.space = A.space ∧
      (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ B.vertices) → s ∈ B.faces) ∧
      ∀ s ∈ R.faces, ∃ i, ∀ x : K.space,
        (x : E) ∈ convexHull ℝ (s : Set E) → x ∈ U i := by
  classical
  obtain ⟨L, hL, hLK, ac6⟩ := K.fv8 hK U hU hcover
  have hAL : A.space ⊆ L.space := hAK.trans hLK.aaN.symm.subset
  obtain ⟨R, B, hR, hRL, hB⟩ :=
    L.b27 hL (fun _ : Unit => A)
      (fun _ => hA) (fun _ => hAL)
  refine ⟨R, B (), hR, hRL.trans hLK, hR.subset (hB ()).1,
    (hB ()).1, (hB ()).2.1, (hB ()).2.2, ?_⟩
  intro s hs
  obtain ⟨t, ht, hst⟩ := hRL.bDU s hs
  obtain ⟨p, hpt⟩ := L.nonempty_of_mem_faces ht
  have hp : {p} ∈ L.faces :=
    L.down_closed ht (Finset.singleton_subset_iff.mpr hpt) (Finset.singleton_nonempty p)
  have eB2 : {p} ⊆ t := Finset.singleton_subset_iff.mpr hpt
  have bcP : t ∈ (L.ags {p}).faces :=
    ⟨ht, by simpa only [Finset.union_eq_right.mpr eB2] using ht⟩
  have ab8 : convexHull ℝ (t : Set E) ⊆ (L.ags {p}).space :=
    (L.ags {p}).convexHull_subset_space bcP
  obtain ⟨i, hi⟩ := ac6 p hp
  exact ⟨i, fun x hx => hi x (ab8 (hst hx))⟩
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem abgK
    {ι : Type*} (U : ι → Set D) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x : D, ∃ i, x ∈ U i) :
    ∃ K A : SimplicialComplex ℝ V2,
      K.faces.Finite ∧ K.space = D ∧ A.faces.Finite ∧ A ≤ K ∧ A.space = Q ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces) ∧
      ∀ s ∈ K.faces, ∃ i, ∀ x : D,
        (x : V2) ∈ convexHull ℝ (s : Set V2) → x ∈ U i := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K₀, hK₀, aw5, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 2)
  let A₀ := K₀.aVZ D
  have hA₀ : A₀.faces.Finite := K₀.a8i D hK₀
  have duw : A₀.space = Q := by
    rw [K₀.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ aw5,
      frontier_closedBall _ one_ne_zero]
  have e3m : A₀.space ⊆ K₀.space := by
    rw [duw, aw5]
    exact sphere_subset_closedBall
  let H : K₀.space ≃ₜ D := Homeomorph.setCongr aw5
  let V (i : ι) : Set K₀.space := H ⁻¹' U i
  have hV (i : ι) : IsOpen (V i) := (hU i).preimage H.continuous
  have dUY (x : K₀.space) : ∃ i, x ∈ V i := hcover (H x)
  obtain ⟨K, A, hK, iPr, hA, hAK, hAs, kL, q7⟩ :=
    K₀.mWR A₀ hK₀ hA₀ e3m V hV dUY
  refine ⟨K, A, hK, iPr.aaN.trans aw5, hA, hAK, hAs.trans duw,
    kL, ?_⟩
  intro s hs
  obtain ⟨i, hi⟩ := q7 s hs
  exact ⟨i, fun x hx => hi ⟨x, aw5.symm.subset x.property⟩ hx⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aaBH {ι : Type*} [Finite ι] [Nonempty ι]
    (n : ι → ℕ) (P : ∀ i, Polygon (ℝ × ℝ) (n i + 3))
    (hP : ∀ i, (P i).vH) (hinj : ∀ i, Function.Injective (P i))
    (hdisj : Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)))
    (a : (ℝ × ℝ) →ᴬ[ℝ] E) (ha : Function.Injective a) (S : Set E)
    (adi : a ⁻¹' S = ⋃ i, (P i).boundary ℝ) :
    ∃ i, c8 (ℝ × ℝ) (a '' closure (P i).inside)
        (a '' (P i).boundary ℝ) ∧
      (a '' closure (P i).inside) ∩ S = a '' (P i).boundary ℝ ∧
      Disjoint (a '' (P i).inside) S := by
  obtain ⟨i, aj9, hinter, aso⟩ := iNo n P hP hinj hdisj
  refine ⟨i, aj9.affine_image a ha.injOn, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨⟨x, hx, rfl⟩, hxS⟩
      exact ⟨x, hinter ▸ (show x ∈ closure (P i).inside ∩ ⋃ j, (P j).boundary ℝ from
        ⟨hx, adi ▸ hxS⟩), rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟨x, aj9.1 hx, rfl⟩, ?_⟩
      change x ∈ a ⁻¹' S
      rw [adi]
      exact mem_iUnion.mpr ⟨i, hx⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hxS
    exact Set.disjoint_left.mp aso hx (adi ▸ hxS)
end Polygon
end
section
open Set NormedSpace
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qh E]
theorem gQA
    (K : SimplicialComplex ℝ E) {C : Set E}
    (hC : Qf C) (hcv : Convex ℝ C) (hzero : (0 : E) ∈ interior C)
    (hdisj : Disjoint C (K.link 0).space)
    (hne : ((K.jZ 0).space ∩ frontier C).Nonempty) :
    convexJoin ℝ {0} ((K.jZ 0).space ∩ frontier C) =
      (K.jZ 0).space ∩ C := by
  ext x
  rw [aTU]
  constructor
  · rintro ⟨y, hy, r, hr, rfl⟩
    exact ⟨K.kdP hy.1 hr,
      hcv.smul_mem_of_zero_mem (interior_subset hzero)
        (hC.isClosed.frontier_subset hy.2) hr⟩
  · rintro ⟨ciO, hxC⟩
    by_cases hx0 : x = 0
    · obtain ⟨y, hy⟩ := hne
      exact ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp [hx0]⟩
    obtain ⟨z, hzC, r, hr, hxz⟩ := hC.fxN hcv hzero hxC hx0
    obtain ⟨y, hy, t, ht, hxy⟩ := dts ciO hx0
    have hdir : normalize y = normalize z := by
      have he := congrArg (normalize : E → E) (hxy.symm.trans hxz)
      simpa only [normalize_smul_of_pos ht.1, normalize_smul_of_pos hr.1] using he
    have cje : z ∈ (K.jZ 0).space ∩ frontier C := by
      rw [← K.gW9 hC.isClosed hcv hzero hdisj]
      exact ⟨hzC, y, hy, hdir⟩
    exact ⟨z, cje, r, ⟨hr.1.le, hr.2⟩, hxz⟩
variable [FiniteDimensional ℝ E]
omit [Qh E] in
theorem kcN
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hcard : ∀ s ∈ K.faces, s.card ≤ Module.finrank ℝ E) :
    interior K.space = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨s, hs, hscard, _⟩ := K.dZM hK hx
  have hle := hcard s hs
  omega
omit [FiniteDimensional ℝ E] in
theorem m37
    (K : SimplicialComplex ℝ E) (hint : interior K.space = ∅)
    (cla : (0 : E) ∈ K.space) {C : Set E}
    (hC : Qf C) (hcv : Convex ℝ C) (hzero : (0 : E) ∈ interior C) :
    ∃ p : frontier C, (p : E) ∉ (K.jZ 0).space := by
  have hnot : ¬ interior C ⊆ K.space := by
    intro hs
    have hsub : interior C ⊆ interior K.space :=
      interior_maximal hs isOpen_interior
    exact Set.notMem_empty 0 (hint ▸ hsub hzero)
  obtain ⟨x, hxC, hxK⟩ := Set.not_subset.mp hnot
  have hx0 : x ≠ 0 := fun he => hxK (he.symm ▸ cla)
  obtain ⟨p, hp, r, hr, hxp⟩ :=
    hC.fxN hcv hzero (interior_subset hxC) hx0
  refine ⟨⟨p, hp⟩, fun aJo => hxK ?_⟩
  rw [hxp]
  exact zV (show K.jZ 0 ≤ K from fun _ hs => hs.1)
    (K.kdP aJo ⟨hr.1.le, hr.2⟩)
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] [Nonempty ι]
theorem IsCompact.qQa
    {S U : Set E} (hS : Qf S) (i3N : Convex ℝ S)
    (cAY : (0 : E) ∈ S) (hU : IsOpen U) (hSU : S ⊆ U)
    (c : E ≃L[ℝ] (ι → ℝ)) :
    ∃ (C : Set E) (L : Finset (E →ₗ[ℝ] ℝ)) (J : SimplicialComplex ℝ E),
      Qf C ∧ Convex ℝ C ∧ S ⊆ interior C ∧ C ⊆ U ∧
      L.Nonempty ∧ (∀ A ∈ L, A ≠ 0) ∧ C = {x | ∀ A ∈ L, A x ≤ 1} ∧
      J.faces.Finite ∧ J.space = frontier C := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨R, hR, mNS⟩ := (hS.image c.continuous).isBounded.exists_pos_norm_lt
  let B : Set E := c ⁻¹' closedBall (0 : ι → ℝ) R
  have hB : Qf B := c.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  let G : (ι ⊕ ι) → E →ₗ[ℝ] ℝ := fun i =>
    R⁻¹ • (bwR i).comp c.toLinearMap
  have hG (i : ι ⊕ ι) : G i ≠ 0 := by
    intro he
    apply gYE i
    apply LinearMap.ext
    intro y
    have h := congrArg (fun f : E →ₗ[ℝ] ℝ => f (c.symm y)) he
    change R⁻¹ * bwR i (c (c.symm y)) = 0 at h
    rw [c.apply_symm_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hR.ne')
  have hGS (x : E) (hx : x ∈ S) (i : ι ⊕ ι) : G i x < 1 := by
    change R⁻¹ * bwR i (c x) < 1
    rw [← div_eq_inv_mul, div_lt_one hR]
    exact (eg8 i (c x)).trans_lt
      (mNS (c x) (mem_image_of_mem c hx))
  have hBG : B = {x | ∀ i, G i x ≤ 1} := by
    ext x
    change ‖c x - 0‖ ≤ R ↔ ∀ i, G i x ≤ 1
    rw [sub_zero]
    have zF (i : ι ⊕ ι) : G i x ≤ 1 ↔ bwR i (c x) ≤ R := by
      change R⁻¹ * bwR i (c x) ≤ 1 ↔ _
      rw [← div_eq_inv_mul, div_le_one hR]
    simp_rw [zF]
    constructor
    · exact fun hx i => (eg8 i (c x)).trans hx
    · intro hx
      apply (pi_norm_le_iff_of_nonneg hR.le).mpr
      intro i
      rw [Real.norm_eq_abs]
      have hp : c x i ≤ R := hx (.inl i)
      have hn : -c x i ≤ R := hx (.inr i)
      exact abs_le.mpr ⟨by linarith, hp⟩
  let D := B \ U
  have hD : Qf D := hB.inter_right hU.isClosed_compl
  have aDB (p : D) : ∃ f : E →ₗ[ℝ] ℝ,
      f ≠ 0 ∧ (∀ x ∈ S, f x < 1) ∧ 1 < f p := by
    obtain ⟨g, b, hgS, hgp⟩ := geometric_hahn_banach_closed_point i3N hS.isClosed
      (show (p : E) ∉ S from fun hp => p.property.2 (hSU hp))
    have hb : 0 < b := by simpa only [map_zero] using hgS 0 cAY
    let f : E →ₗ[ℝ] ℝ := b⁻¹ • g.toLinearMap
    have hfp : 1 < f p := by
      change 1 < b⁻¹ * g p
      rw [← div_eq_inv_mul, one_lt_div hb]
      exact hgp
    refine ⟨f, ?_, ?_, hfp⟩
    · intro hf
      rw [hf, LinearMap.zero_apply] at hfp
      exact (by norm_num : ¬ (1 : ℝ) < 0) hfp
    · intro x hx
      change b⁻¹ * g x < 1
      rw [← div_eq_inv_mul, div_lt_one hb]
      exact hgS x hx
  choose f hf hfS hfp using aDB
  obtain ⟨T, hT⟩ := hD.elim_finite_subcover (fun p : D => {x | 1 < f p x})
    (fun p => isOpen_lt continuous_const (f p).continuous_of_finiteDimensional)
    (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hfp ⟨p, hp⟩⟩)
  let L : Finset (E →ₗ[ℝ] ℝ) := Finset.univ.image G ∪ T.image f
  have dEB : L.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨G (.inl i), Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨.inl i, Finset.mem_univ _, rfl⟩)⟩
  have hL (A : E →ₗ[ℝ] ℝ) (hA : A ∈ L) : A ≠ 0 := by
    rcases Finset.mem_union.mp hA with hA | hA
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      exact hG i
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hA
      exact hf p
  have hLS (x : E) (hx : x ∈ S) (A : E →ₗ[ℝ] ℝ) (hA : A ∈ L) : A x < 1 := by
    rcases Finset.mem_union.mp hA with hA | hA
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      exact hGS x hx i
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hA
      exact hfS p x hx
  let C : Set E := {x | ∀ A ∈ L, A x ≤ 1}
  have bSD : IsClosed C := by
    simp only [C, ofPred_forall]
    exact isClosed_biInter fun A _ =>
      isClosed_le A.continuous_of_finiteDimensional continuous_const
  have hCB : C ⊆ B := by
    intro x hx
    rw [hBG]
    intro i
    exact hx (G i) (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hC : Qf C := hB.of_isClosed_subset bSD hCB
  have hcv : Convex ℝ C := by
    simp only [C, ofPred_forall]
    exact convex_iInter fun A => convex_iInter fun _ =>
      (convex_Iic (1 : ℝ)).linear_preimage A
  have hSC : S ⊆ interior C := by
    have hopen : IsOpen {x : E | ∀ A ∈ L, A x < 1} := by
      simp only [ofPred_forall]
      exact isOpen_biInter_finset fun A _ =>
        isOpen_lt A.continuous_of_finiteDimensional continuous_const
    have hsub : {x : E | ∀ A ∈ L, A x < 1} ⊆ C :=
      fun x hx A hA => (hx A hA).le
    exact fun x hx => interior_maximal hsub hopen (hLS x hx)
  have hCU : C ⊆ U := by
    intro x hx
    by_contra hxU
    obtain ⟨p, hpT, hxp⟩ := mem_iUnion₂.mp (hT ⟨hCB hx, hxU⟩)
    exact (not_lt_of_ge (hx (f p)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hpT, rfl⟩)))) hxp
  let H : Finset (E →ᵃ[ℝ] ℝ) :=
    L.image fun A => A.toAffineMap - AffineMap.const ℝ E 1
  have nma : C = {x | ∀ A ∈ H, A x ≤ 0} := by
    ext x
    simp only [C, H, mem_setOf_eq, Finset.forall_mem_image,
      AffineMap.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap,
      AffineMap.const_apply, sub_nonpos]
  obtain ⟨K, hK, hKC⟩ := hC.b3f H nma
  exact ⟨C, L, K.aVZ C, hC, hcv, hSC, hCU, dEB, hL, rfl,
    K.a8i C hK,
    K.a8j bSD hcv ⟨0, hSC cAY⟩ hKC⟩
end Set
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem ac0R
    (K : SimplicialComplex ℝ (E × ℝ)) (hK : K.faces.Finite)
    {Q C : Set E} (hQ : Qf Q) (hC : Qf C)
    (bNr : Convex ℝ Q) (a3t : Convex ℝ C)
    (hQ0 : (0 : E) ∈ interior Q) (hQC : Q ⊆ interior C)
    (oD : K.space = frontier (C ×ˢ Icc (-1 : ℝ) 1))
    {ι : Type*} [Finite ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : Q = {x | ∀ i, L i x ≤ 1}) :
    ∃ (f : E × ℝ → E × ℝ)
      (e : frontier (C ×ˢ Icc (-1 : ℝ) 1) ≃ₜ frontier (Q ×ˢ Icc (-1 : ℝ) 2)),
      fF f (frontier (C ×ˢ Icc (-1 : ℝ) 1)) ∧
      e.f8 ∧ (∀ x, (e x : E × ℝ) = f x) ∧
      MapsTo f (Q ×ˢ {(1 : ℝ)}) {y | 1 ≤ y.2} ∧
      MapsTo f (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior Q ×ˢ {1})
        {y | y.2 ≤ 1} := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let A (i : ι) : (E × ℝ) →ᵃ[ℝ] ℝ :=
    ((L i).comp (LinearMap.fst ℝ E ℝ)).toAffineMap - AffineMap.const ℝ (E × ℝ) 1
  let T : (E × ℝ) →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ (E × ℝ) 1 - (LinearMap.snd ℝ E ℝ).toAffineMap
  let B : (E × ℝ) →ᵃ[ℝ] ℝ :=
    (LinearMap.snd ℝ E ℝ).toAffineMap + AffineMap.const ℝ (E × ℝ) 1
  let H := (Finset.univ.image A ∪ Finset.univ.image (fun i => -A i)) ∪ {T, B}
  let N := hK.toFinset.sup Finset.card
  have hN (u : Finset (E × ℝ)) (hu : u ∈ K.faces) : u.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hu)).trans (Nat.le_succ N)
  obtain ⟨J, hJ, hJK, _, hJH⟩ := K.bNi hK hN H
  have rMQ : (0 : E × ℝ) ∈ interior (C ×ˢ Icc (-1 : ℝ) 1) := by
    rw [interior_prod_eq, interior_Icc]
    exact ⟨hQC (interior_subset hQ0), by norm_num, by norm_num⟩
  have rMR : (0 : E × ℝ) ∈ interior (Q ×ˢ Icc (-1 : ℝ) 2) := by
    rw [interior_prod_eq, interior_Icc]
    exact ⟨hQ0, by norm_num, by norm_num⟩
  obtain ⟨D, hD, hDJ, f, hf, hfv, e, he, hef⟩ :=
    J.ac03 hJ
      (hC.prod isCompact_Icc) (hQ.prod isCompact_Icc)
      (a3t.prod (convex_Icc _ _)) (bNr.prod (convex_Icc _ _))
      rMQ rMR (hJK.aaN.trans oD) (LinearMap.i41 L)
      (LinearMap.ac04 L hL)
      (LinearMap.rMM L hrep)
  have hDs : D.space = frontier (C ×ˢ Icc (-1 : ℝ) 1) :=
    hDJ.aaN.trans (hJK.aaN.trans oD)
  have hDH (F : (E × ℝ) →ᵃ[ℝ] ℝ) (hF : F ∈ H) : D.aTV F :=
    hDJ.eEk (hJH F hF)
  have hDA (i : ι) : D.aTV (A i) := hDH _ (by simp [H])
  have hDnA (i : ι) : D.aTV (-A i) := hDH _ (by simp [H])
  have hDT : D.aTV T := hDH _ (by simp [H])
  have hDB : D.aTV B := hDH _ (by simp [H])
  let r (v : E × ℝ) : ℝ := (gauge (Q ×ˢ Icc (-1 : ℝ) 2) v)⁻¹
  have hrad (v : E × ℝ) (hv : v ∈ D.vertices) :
      0 < r v ∧ r v • v ∈ frontier (Q ×ˢ Icc (-1 : ℝ) 2) := by
    apply (hQ.prod isCompact_Icc).c5G
      (bNr.prod (convex_Icc _ _)) rMR
    intro heq
    have hvf := hDs.subset (D.vertices_subset_space hv)
    exact hvf.2 (heq ▸ rMQ)
  have hbounds (v : E × ℝ) (hv : v ∈ D.vertices) : -1 ≤ v.2 ∧ v.2 ≤ 1 :=
    ((hC.isClosed.prod isClosed_Icc).frontier_subset
      (hDs.subset (D.vertices_subset_space hv))).2
  have hfx (v : E × ℝ) (hv : v ∈ D.vertices) : f v = r v • v := hfv hv
  have lRS : fF f (frontier (C ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [← hDs]
    exact hf.afb hD
  refine ⟨f, e, lRS, he, hef, ?_, ?_⟩
  · let U := Finset.univ.image A ∪ {T}
    have hDU : ∀ F ∈ U, D.aTV F := by
      intro F hF
      rcases Finset.mem_union.mp hF with hF | hF
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF
        exact hDA i
      · have heq : F = T := Finset.mem_singleton.mp hF
        subst F
        exact hDT
    intro x hx
    refine hf.koI U hDU
      ((convex_Ici (1 : ℝ)).affine_preimage (LinearMap.snd ℝ E ℝ).toAffineMap)
      ?_ x
      (hDs.symm.subset (dgS
        (hQC.trans interior_subset) hx)) ?_
    · intro v hv hvU
      have hvQ : v.1 ∈ Q := by
        apply hrep.symm.subset
        intro i
        have h := hvU (A i) (by simp [U])
        change L i v.1 - 1 ≤ 0 at h
        linarith
      have dnz : v.2 = 1 := by
        have h := hvU T (by simp [U])
        change 1 - v.2 ≤ 0 at h
        exact le_antisymm (hbounds v hv).2 (by linarith)
      have kNv : v = (v.1, (1 : ℝ)) := Prod.ext rfl dnz
      have hone := bNr.ac06 hQ0 hvQ
        (hrad v hv).1 (by simpa only [← kNv] using (hrad v hv).2)
      change 1 ≤ (f v).2
      rw [hfx v hv]
      change 1 ≤ r v * v.2
      simpa only [dnz, mul_one] using hone
    · intro F hF
      rcases Finset.mem_union.mp hF with hF | hF
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF
        change L i x.1 - 1 ≤ 0
        exact sub_nonpos.mpr ((hrep.subset hx.1) i)
      · have heq : F = T := Finset.mem_singleton.mp hF
        subst F
        change 1 - x.2 ≤ 0
        rw [show x.2 = 1 from hx.2]
        norm_num
  · intro x hx
    have hxD : x ∈ D.space := hDs.symm.subset hx.1
    have hconv : Convex ℝ {y : E × ℝ | y.2 ≤ 1} :=
      (convex_Iic (1 : ℝ)).affine_preimage (LinearMap.snd ℝ E ℝ).toAffineMap
    rcases ac07 hQC hx with acR | hout
    · refine hf.koI {B}
        (by intro F hF; simpa only [Finset.mem_singleton.mp hF] using hDB)
        hconv ?_ x hxD ?_
      · intro v hv hvB
        have h := hvB B (by simp)
        change v.2 + 1 ≤ 0 at h
        have ac08 : v.2 = -1 := le_antisymm (by linarith) (hbounds v hv).1
        change (f v).2 ≤ 1
        rw [hfx v hv]
        change r v * v.2 ≤ 1
        rw [ac08]
        linarith [(hrad v hv).1]
      · intro F hF
        have heq : F = B := Finset.mem_singleton.mp hF
        subst F
        change x.2 + 1 ≤ 0
        rw [acR]
        norm_num
    · obtain ⟨i, hi⟩ := ac09 L hL hrep hout
      refine hf.koI {-A i}
        (by intro F hF; simpa only [Finset.mem_singleton.mp hF] using hDnA i)
        hconv ?_ x hxD ?_
      · intro v hv hvA
        have h := hvA (-A i) (by simp)
        change -(L i v.1 - 1) ≤ 0 at h
        have dPT : 1 ≤ L i v.1 := by linarith
        have hbase : r v • v.1 ∈ Q :=
          ((hQ.isClosed.prod isClosed_Icc).frontier_subset (hrad v hv).2).1
        have hunit : L i (r v • v.1) ≤ 1 := (hrep.subset hbase) i
        change (f v).2 ≤ 1
        rw [hfx v hv]
        exact (L i).ac1a (hrad v hv).1.le
          (hbounds v hv).2 dPT hunit
      · intro F hF
        have heq : F = -A i := Finset.mem_singleton.mp hF
        subst F
        change -(L i x.1 - 1) ≤ 0
        linarith
end Geometry.SimplicialComplex
end
section
open Set Geometry alF
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abHO
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (hdim : Module.finrank ℝ E = 3)
    (A : E →ᵃ[ℝ] ℝ) (hA : InjOn A K.vertices) (c : ℝ)
    {ι : Type*} [Finite ι] (p : ι → E) (hinj : Function.Injective p)
    (ju : ∀ i, A (p i) = c)
    (hmark : ∀ i, ∃ s ∈ K.faces, s.card = 3 ∧
      p i ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (W : ι → Set E) (hW : ∀ i, IsOpen (W i)) (hpW : ∀ i, p i ∈ W i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (f : ι → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E),
      r ∈ Ioo 0 ε ∧
      (∀ i, f i 0 = p i ∧ f i '' box r ⊆ W i ∧
        p i ∈ interior (f i '' box r) ∧
        (∀ x, A (f i x) = c + x.1.1) ∧
        ∀ x ∈ box r, f i x ∈ K.space ↔ x.2 = 0) ∧
      Pairwise fun i j => Disjoint (f i '' box r) (f j '' box r) := by
  classical
  obtain ⟨V, hV, ac1W⟩ := (finite_range p).t2_separation
  have hlocal (i : ι) :
      ∃ (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (r : ℝ),
        0 < r ∧ f 0 = p i ∧ f '' box r ⊆ V (p i) ∩ W i ∧
        p i ∈ interior (f '' box r) ∧
        (∀ x, A (f x) = c + x.1.1) ∧
        ∀ x ∈ box r, f x ∈ K.space ↔ x.2 = 0 := by
    obtain ⟨s, hs, hsc, hps⟩ := hmark i
    simpa only [ju i] using
      K.acUr hK hbound hdim hs hsc A hA hps
        ((hV (p i)).2.inter (hW i)) ⟨(hV (p i)).1, hpW i⟩
  choose f r hr hf0 hfsub _ bJQ dal using hlocal
  obtain ⟨δ, hδ, hδr⟩ :=
    (Set.toFinite (univ : Set ι)).eit r hε
  have cQ (i : ι) : box δ ⊆ box (r i) := by
    rw [bUT, bUT]
    exact Metric.closedBall_subset_closedBall (hδr i (mem_univ i) (hr i)).le
  have ebJ (i : ι) : f i '' box δ ⊆ V (p i) ∩ W i :=
    (image_mono (cQ i)).trans (hfsub i)
  refine ⟨δ, f, hδ, ?_, ?_⟩
  · intro i
    refine ⟨hf0 i, (ebJ i).trans inter_subset_right, ?_, bJQ i,
      fun x hx => dal i x (cQ i hx)⟩
    change p i ∈ interior ((f i).toHomeomorph '' box δ)
    rw [← (f i).toHomeomorph.image_interior]
    exact ⟨0, fxO hδ.1, hf0 i⟩
  · intro i j hij
    exact (ac1W (mem_range_self i) (mem_range_self j)
      (fun h => hij (hinj h))).mono
        ((ebJ i).trans inter_subset_left) ((ebJ j).trans inter_subset_left)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
theorem c8.kcm {n : ℕ}
    {d : Set (ℝ × ℝ)} (P : Polygon (ℝ × ℝ) (n + 3))
    (hd : c8 (ℝ × ℝ) d (P.boundary ℝ))
    (hP : P.vH) (hinj : Function.Injective P) :
    d = closure P.inside := by
  rw [P.kku hP hinj isOpen_interior
    (hd.isCompact.isBounded.subset interior_subset)
    (hd.dIt rfl).nonempty
    (hd.dYC rfl)]
  exact (hd.bJ9 rfl).symm
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.iYq {n : ℕ}
    {d C : Set E} (P : Polygon E (n + 3))
    (hd : c8 (ℝ × ℝ) d (P.boundary ℝ))
    (hP : P.vH) (hinj : Function.Injective P)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (hdim : Module.finrank ℝ E = 3)
    (aiW : d ⊆ {x | A x = 0}) (hC : Convex ℝ C) (hPC : range P ⊆ C) :
    d ⊆ C := by
  obtain ⟨a, r, _, hright, _⟩ := A.ccX hA
    (F := ℝ × ℝ) (by simp [hdim, Module.finrank_prod])
  let Q := P.aUZ r.toAffineMap
  have hQ := P.cLE hP hinj r.toAffineMap a.toAffineMap
    (fun x hx => hright (aiW (hd.1 hx)))
  have hdQ : c8 (ℝ × ℝ) (r '' d) (Q.boundary ℝ) := by
    simpa only [Q, Polygon.bYD, ContinuousAffineMap.coe_toAffineMap] using
      hd.affine_image r (hright.injOn.mono aiW)
  have heq := hdQ.kcm Q hQ.2.1 hQ.1
  have aeu : range Q ⊆ a ⁻¹' C := by
    rintro y ⟨i, rfl⟩
    change a (r (P i)) ∈ C
    rw [hright (aiW (hd.1 (P.aWK i)))]
    exact hPC (mem_range_self i)
  have lU := Q.c4B hQ.2.1 hQ.1
    (hC.affine_preimage a.toAffineMap) aeu
  intro x hx
  have hax := lU (heq.subset (mem_image_of_mem r hx))
  change a (r x) ∈ C at hax
  rwa [hright (aiW hx)] at hax
end Set
end
section
open Set Filter AffineMap alF
open scoped Topology
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E] {n : ℕ}
private theorem rNf
    (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) {a b : E} {t : ℝ}
    (hzero : f.symm (lineMap a b t) = 0) (u : ℝ) :
    (f.symm (lineMap a b u)).1.2 =
      ((f.symm b).1.2 - (f.symm a).1.2) * (u - t) := by
  have zF (v : ℝ) : (f.symm (lineMap a b v)).1.2 =
      v * ((f.symm b).1.2 - (f.symm a).1.2) + (f.symm a).1.2 := by
    have h := congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.2)
      (f.symm.toAffineEquiv.apply_lineMap a b v)
    simpa only [fst_lineMap, snd_lineMap, lineMap_apply_ring',
      ContinuousAffineEquiv.coe_coe] using h
  have ht := zF t
  rw [hzero] at ht
  change 0 = t * ((f.symm b).1.2 - (f.symm a).1.2) + (f.symm a).1.2 at ht
  rw [zF]
  nlinarith
private theorem ac2m
    (P : Polygon E (n + 3)) (hinj : Function.Injective P)
    (t : Fin (n + 3) → ℝ) (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1)
    (i : Fin (n + 3)) (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E)
    (hf0 : f 0 = P.atc t i) {r : ℝ}
    (adi : ∀ x ∈ box r, f x ∈ P.boundary ℝ ↔ x.1.1 = 0 ∧ x.2 = 0)
    (hlocal : ∀ x ∈ box r,
      (f x ∈ P.boundary ℝ ↔ f x ∈ P.edgeSet ℝ i) ∧
      (f x ∈ P.aT2 t i ↔
        f x ∈ lineMap (P i) (P (finRotate (n + 3) i)) '' Icc (t i) 1) ∧
      (f x ∈ P.aT2 t ((finRotate (n + 3)).symm i) ↔
        f x ∈ lineMap (P i) (P (finRotate (n + 3) i)) '' Icc 0 (t i)))
    (hslope : 0 < (f.symm (P (finRotate (n + 3) i))).1.2 - (f.symm (P i)).1.2) :
    ∀ x ∈ box r,
      (f x ∈ P.aT2 t i ↔ x.1.1 = 0 ∧ x.2 = 0 ∧ 0 ≤ x.1.2) ∧
      (f x ∈ P.aT2 t ((finRotate (n + 3)).symm i) ↔
        x.1.1 = 0 ∧ x.2 = 0 ∧ x.1.2 ≤ 0) := by
  have hzero : f.symm (lineMap (P i) (P (finRotate (n + 3) i)) (t i)) = 0 := by
    change f.symm (P.atc t i) = 0
    rw [← hf0, f.symm_apply_apply]
  have rNg (k : Fin (n + 3)) : P.aT2 t k ⊆ P.boundary ℝ :=
    (subset_iUnion (fun j => P.aT2 t j) k).trans
      (P.i4t t (fun j => ⟨(ht j).1.le, (ht j).2.le⟩)).subset
  intro x hx
  have chy (hxb : f x ∈ P.boundary ℝ) :
      (f x ∈ P.aT2 t i ↔ 0 ≤ x.1.2) ∧
      (f x ∈ P.aT2 t ((finRotate (n + 3)).symm i) ↔ x.1.2 ≤ 0) := by
    obtain ⟨u, hu, huf⟩ := (hlocal x hx).1.mp hxb
    have apV : x.1.2 =
        ((f.symm (P (finRotate (n + 3) i))).1.2 - (f.symm (P i)).1.2) * (u - t i) := by
      simpa only [huf, f.symm_apply_apply] using rNf f hzero u
    have j4 : f x ∈ lineMap (P i) (P (finRotate (n + 3) i)) '' Icc (t i) 1 ↔
        t i ≤ u := by
      constructor
      · rintro ⟨v, hv, hvf⟩
        have hvu := lineMap_injective ℝ (P.c6i hinj i)
          (hvf.trans huf.symm)
        exact hvu ▸ hv.1
      · intro htu
        exact ⟨u, ⟨htu, hu.2⟩, huf⟩
    have jG : f x ∈ lineMap (P i) (P (finRotate (n + 3) i)) '' Icc 0 (t i) ↔
        u ≤ t i := by
      constructor
      · rintro ⟨v, hv, hvf⟩
        have hvu := lineMap_injective ℝ (P.c6i hinj i)
          (hvf.trans huf.symm)
        exact hvu ▸ hv.2
      · intro hut
        exact ⟨u, ⟨hu.1, hut⟩, huf⟩
    have mo : 0 ≤ x.1.2 ↔ t i ≤ u := by
      rw [apV]
      simpa only [mul_zero, sub_nonneg] using
        (mul_le_mul_iff_of_pos_left hslope :
          ((f.symm (P (finRotate (n + 3) i))).1.2 - (f.symm (P i)).1.2) * 0 ≤
            ((f.symm (P (finRotate (n + 3) i))).1.2 - (f.symm (P i)).1.2) * (u - t i) ↔
          0 ≤ u - t i)
    have abH : x.1.2 ≤ 0 ↔ u ≤ t i := by
      rw [apV]
      simpa only [mul_zero, sub_nonpos] using
        (mul_le_mul_iff_of_pos_left hslope :
          ((f.symm (P (finRotate (n + 3) i))).1.2 - (f.symm (P i)).1.2) * (u - t i) ≤
            ((f.symm (P (finRotate (n + 3) i))).1.2 - (f.symm (P i)).1.2) * 0 ↔
          u - t i ≤ 0)
    exact ⟨(hlocal x hx).2.1.trans (j4.trans mo.symm),
      (hlocal x hx).2.2.trans (jG.trans abH.symm)⟩
  constructor
  · constructor
    · intro hxa
      have hxb := rNg i hxa
      exact ⟨(adi x hx).mp hxb |>.1, (adi x hx).mp hxb |>.2,
        (chy hxb).1.mp hxa⟩
    · rintro ⟨a7N, f9G, nmi⟩
      exact (chy ((adi x hx).mpr ⟨a7N, f9G⟩)).1.mpr nmi
  · constructor
    · intro hxa
      have hxb := rNg ((finRotate (n + 3)).symm i) hxa
      exact ⟨(adi x hx).mp hxb |>.1, (adi x hx).mp hxb |>.2,
        (chy hxb).2.mp hxa⟩
    · rintro ⟨a7N, f9G, nmi⟩
      exact (chy ((adi x hx).mpr ⟨a7N, f9G⟩)).2.mpr nmi
theorem acSb
    (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (t : Fin (n + 3) → ℝ)
    (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1) (i : Fin (n + 3))
    (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (hf0 : f 0 = P.atc t i)
    {R : ℝ} (hR : 0 < R)
    (adi : ∀ x ∈ box R, f x ∈ P.boundary ℝ ↔ x.1.1 = 0 ∧ x.2 = 0) :
    ∃ (g : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (r : ℝ),
      0 < r ∧ r ≤ R ∧
      (g = f ∨ g = cdH.toContinuousAffineEquiv.trans f) ∧
      g 0 = P.atc t i ∧ (∀ a, g '' box a = f '' box a) ∧
      ∀ x ∈ box r,
        (g x ∈ P.aT2 t i ↔ x.1.1 = 0 ∧ x.2 = 0 ∧ 0 ≤ x.1.2) ∧
        (g x ∈ P.aT2 t ((finRotate (n + 3)).symm i) ↔
          x.1.1 = 0 ∧ x.2 = 0 ∧ x.1.2 ≤ 0) := by
  obtain ⟨V, asj, hV, hqV⟩ :=
    mem_nhds_iff.mp (P.acUj hP hinj t ht i)
  have hfV : IsOpen (f ⁻¹' V) := hV.preimage f.continuous
  have aNU : (0 : (ℝ × ℝ) × ℝ) ∈ f ⁻¹' V := by
    change f 0 ∈ V
    rw [hf0]
    exact hqV
  obtain ⟨ρ, hρ, hρV⟩ := iOS hfV aNU
  let δ := min R ρ
  have hδ : 0 < δ := lt_min hR hρ
  have cQ : box δ ⊆ box R := by
    rw [bUT, bUT]
    exact Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hδV : f '' box δ ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    apply hρV
    apply (show box δ ⊆ box ρ from ?_) hx
    rw [bUT, bUT]
    exact Metric.closedBall_subset_closedBall (min_le_right _ _)
  have hzero : f.symm (lineMap (P i) (P (finRotate (n + 3) i)) (t i)) = 0 := by
    change f.symm (P.atc t i) = 0
    rw [← hf0, f.symm_apply_apply]
  let d := (f.symm (P (finRotate (n + 3) i))).1.2 - (f.symm (P i)).1.2
  have hd : d ≠ 0 := by
    intro hd
    let z : (ℝ × ℝ) × ℝ := ((0, δ / 2), 0)
    have hz : z ∈ box δ := by
      change ((-δ ≤ (0 : ℝ) ∧ 0 ≤ δ) ∧ (-δ ≤ δ / 2 ∧ δ / 2 ≤ δ)) ∧
        -δ ≤ 0 ∧ 0 ≤ δ
      exact ⟨⟨⟨neg_nonpos.mpr hδ.le, hδ.le⟩, by constructor <;> linarith⟩,
        neg_nonpos.mpr hδ.le, hδ.le⟩
    have hzb : f z ∈ P.boundary ℝ := (adi z (cQ hz)).mpr ⟨rfl, rfl⟩
    obtain ⟨u, _, huf⟩ := (asj (hδV ⟨z, hz, rfl⟩)).1.mp hzb
    have jU := rNf f hzero u
    change (f.symm (lineMap (P i) (P (finRotate (n + 3) i)) u)).1.2 = d * (u - t i)
      at jU
    rw [huf, f.symm_apply_apply, hd, zero_mul] at jU
    change δ / 2 = 0 at jU
    linarith
  have ax8 (g : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E)
      (atG : g = f ∨ g = cdH.toContinuousAffineEquiv.trans f)
      (hg0 : g 0 = P.atc t i) (himage : ∀ a, g '' box a = f '' box a)
      (hslope : 0 < (g.symm (P (finRotate (n + 3) i))).1.2 - (g.symm (P i)).1.2) :
      ∀ x ∈ box δ,
        (g x ∈ P.aT2 t i ↔ x.1.1 = 0 ∧ x.2 = 0 ∧ 0 ≤ x.1.2) ∧
        (g x ∈ P.aT2 t ((finRotate (n + 3)).symm i) ↔
          x.1.1 = 0 ∧ x.2 = 0 ∧ x.1.2 ≤ 0) := by
    apply ac2m P hinj t ht i g hg0 ?_ ?_ hslope
    · intro x hx
      rcases atG with rfl | rfl
      · exact adi x (cQ hx)
      · change f (cdH x) ∈ P.boundary ℝ ↔ x.1.1 = 0 ∧ x.2 = 0
        simpa only [g0n] using
          adi (cdH x)
            (cQ ((ku7 δ x).mpr hx))
    · intro x hx
      apply asj
      apply hδV
      rw [← himage δ]
      exact ⟨x, hx, rfl⟩
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · let g := cdH.toContinuousAffineEquiv.trans f
    have hg0 : g 0 = P.atc t i := by
      change f (cdH 0) = P.atc t i
      rw [acZW, hf0]
    have himage (a : ℝ) : g '' box a = f '' box a := acZY f a
    have hslope : 0 < (g.symm (P (finRotate (n + 3) i))).1.2 -
        (g.symm (P i)).1.2 := by
      simp only [g, acZZ, g0n]
      change (f.symm (P (finRotate (n + 3) i))).1.2 - (f.symm (P i)).1.2 < 0 at hneg
      linarith
    exact ⟨g, δ, hδ, min_le_left _ _, Or.inr rfl, hg0, himage,
      ax8 g (Or.inr rfl) hg0 himage hslope⟩
  · exact ⟨f, δ, hδ, min_le_left _ _, Or.inl rfl, hf0, fun _ => rfl,
      ax8 f (Or.inl rfl) hf0 (fun _ => rfl) hpos⟩
end Polygon
end
section
open Set Geometry AffineMap
namespace aKz
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acMc {q w : E} (hqw : q ≠ w)
    {β : ℝ} (hβ : 0 < β) :
    ∃ a : E →ᴬ[ℝ] ℝ, a q = 0 ∧ a w = β ∧
      (∀ x ∈ segment ℝ q w, a x ∈ Icc 0 β) ∧
      cdE q w β = {p : E × ℝ | p.1 ∈ segment ℝ q w ∧ p.2 ∈ Icc 0 (a p.1)} := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℝ (sub_ne_zero.mpr hqw.symm)
  let a : E →ᴬ[ℝ] ℝ := β • ((LinearMap.toContinuousLinearMap l).toContinuousAffineMap.comp
    (ContinuousAffineMap.id ℝ E - ContinuousAffineMap.const ℝ E q))
  have hval (x : E) : a x = β * l (x - q) := rfl
  have w8 (s : ℝ) : a (lineMap q w s) = β * s := by
    rw [hval, lineMap_apply_module', add_sub_cancel_right, map_smul, hl]
    simp only [smul_eq_mul, mul_one]
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · rw [hval, sub_self, map_zero, mul_zero]
  · rw [hval, hl, mul_one]
  · intro x hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    rw [w8]
    exact ⟨mul_nonneg hβ.le hs.1, mul_le_of_le_one_right hβ.le hs.2⟩
  · ext p
    rw [e5T hβ]
    constructor
    · rintro ⟨s, hs, hbase, ht⟩
      refine ⟨hbase ▸ lineMap_mem_segment ℝ q w hs, ?_⟩
      rwa [hbase, w8]
    · rintro ⟨hx, ht⟩
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨s, hs, rNe⟩ := hx
      refine ⟨s, hs, rNe.symm, ?_⟩
      simpa only [← rNe, w8] using ht
end aKz
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E] [Qh E]
theorem cEv
    (K L : SimplicialComplex ℝ E) (hLK : L ≤ K) (p : E)
    (ab8 : L.jZ p = L) :
    (L.link p).space = L.space ∩ (K.link p).space := by
  ext x
  constructor
  · intro hx
    have hsource : L.link p ≤ L := fun _ ht => ht.1
    have htarget : L.link p ≤ K.link p :=
      fun _ ht => ⟨hLK ht.1, ht.2.1, hLK ht.2.2⟩
    exact ⟨zV hsource hx, zV htarget hx⟩
  · intro hx
    obtain ⟨t, htL, htK, hxt⟩ := K.gU6
      L (K.link p) hLK (fun _ ht => ht.1) hx
    have bcP : t ∈ (L.jZ p).faces := ab8.symm ▸ htL
    exact (L.link p).convexHull_subset_space ⟨htL, htK.2.1, bcP.2⟩ hxt
variable (K : SimplicialComplex ℝ E) [Fintype K.faces]
omit [Qh E] in
theorem bG0
    (L : SimplicialComplex ℝ E) [Fintype L.faces] (hLK : L ≤ K) (s : Finset E) :
    L.m6 s ≤ K.m6 s := by
  intro t ht
  refine ⟨L.c44 hLK ht.1, ?_⟩
  intro x hx
  obtain ⟨u, hu, hsu, hux⟩ := ht.2 x hx
  exact ⟨u, hLK hu, hsu, hux⟩
theorem ef6
    {n : ℕ} (hcard : ∀ v ∈ K.faces, v.card ≤ n + 1)
    {s t u : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hscard : s.card = n) (htcard : t.card = n + 1) (hucard : u.card = n + 1)
    (hst : s ⊆ t) (hsu : s ⊆ u)
    (k9 : ∀ v ∈ K.faces, s ⊆ v → v.card = n + 1 → v = t ∨ v = u) :
    ((K.m6 s).link (s.centroid ℝ id)).space =
      {t.centroid ℝ id, u.centroid ℝ id} := by
  classical
  let N := K.m6 s
  let c : Finset E → E := fun v => v.centroid ℝ id
  have bbZ {v w : Finset E} (hv : v ∈ K.faces) (hw : w ∈ K.faces)
      (he : c v = c w) : v = w := by
    have h : (⟨v, hv⟩ : K.faces) = ⟨w, hw⟩ := K.aGt he
    exact congrArg Subtype.val h
  have hmark (v : Finset E) (hv : v ∈ K.faces) (hsv : s ⊆ v)
      (hvc : v.card = n + 1) : c v ∈ (N.link (c s)).space := by
    have agu : c v ∈ N.vertices := by
      refine ⟨(K.cEE _).mpr ⟨v, hv, rfl⟩, ?_⟩
      intro x hx
      exact ⟨v, hv, hsv, (Finset.mem_singleton.mp hx).symm⟩
    have ab8 : ({c v} : Finset E) ∈ (N.jZ (c s)).faces :=
      (K.bpt hs).symm ▸ agu
    apply vertices_subset_space
    refine ⟨agu, ?_, ab8.2⟩
    intro h
    have he := bbZ hs hv (Finset.mem_singleton.mp h)
    rw [he] at hscard
    omega
  ext x
  constructor
  · intro hx
    obtain ⟨f, hf, hxf⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha, q7, hchain, hfa⟩ :=
      (K.bD8 f).mp hf.1.1
    have aEF (v : Finset E) (hv : v ∈ a) : s ⊆ v := by
      obtain ⟨w, hw, hsw, hwv⟩ := hf.1.2 _
        (hfa.symm ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩)
      exact bbZ hw (q7 v hv) hwv ▸ hsw
    have hsize (v : Finset E) (hv : v ∈ a) : v.card = n + 1 := by
      have hne : s ≠ v := by
        intro h
        apply hf.2.1
        rw [hfa]
        exact Finset.mem_image.mpr ⟨v, hv, congrArg c h.symm⟩
      have hlt := Finset.card_lt_card ((aEF v hv).ssubset_of_ne hne)
      have hle := hcard v (q7 v hv)
      omega
    obtain ⟨v, hv⟩ := ha
    have aap (w : Finset E) (hw : w ∈ a) : w = v := by
      rcases hchain w hw v hv with h | h
      · exact Finset.eq_of_subset_of_card_le h (by rw [hsize w hw, hsize v hv])
      · exact (Finset.eq_of_subset_of_card_le h (by rw [hsize w hw, hsize v hv])).symm
    have hsub : (f : Set E) ⊆ {c v} := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hfa ▸ hy)
      exact congrArg c (aap w hw)
    have hxv : x = c v := by
      simpa only [convexHull_singleton, mem_singleton_iff] using convexHull_mono hsub hxf
    rcases k9 v (q7 v hv) (aEF v hv) (hsize v hv) with he | he
    · exact Or.inl (hxv.trans (congrArg c he))
    · exact Or.inr (hxv.trans (congrArg c he))
  · rintro (rfl | rfl)
    · exact hmark t ht hst htcard
    · exact hmark u hu hsu hucard
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.aIv
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem bRc.kuK
    {W : aIv E} (hW : W.bRc)
    (L : aIv E) {s s' d : Set E} (H : E ≃ₜ E)
    (hL : L.carrier = H '' (s ∪ d)) (hLA : L.height = W.height)
    (hsupport : Function.support L.aDx ⊆ Function.support W.aDx)
    (hs : IsClosed s) (hs' : IsClosed s') (hunion : s ∪ s' = W.carrier)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKs : K.space = s)
    (j8 : s ∩ s' ⊆ {x | W.height x = 0}) (hd : d ⊆ {x | W.height x = 0})
    {δ : ℝ} (hδ : 0 < δ)
    (o8 : ∀ c, W.aDx c ≠ 0 → c ≠ 0 → δ < |c|)
    (hfix : ∀ x, δ ≤ |W.height x| → H x = x)
    {m : ℕ} (n : Fin m → ℕ) (P : ∀ i, Polygon E (n i + 3)) {q : E}
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    (kL : W.carrier ∩ {x | W.height x = 0} = ⋃ i, (P i).boundary ℝ)
    (hpair : Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q}))
    (aeG : (H '' (s ∪ d)) ∩ {x | W.height x = 0} ⊆
      s ∩ {x | W.height x = 0})
    {β γ : ℝ} (aMH : q ∈ s →
      Nonempty (aml (H '' (s ∪ d)) W.height q β) ∧
      Nonempty (aml (H '' (s ∪ d)) (-W.height) q γ)) :
    L.bRc := by
  intro c hc
  have aGe : aP9
      ((H '' (s ∪ d)) ∩ {x | W.height x = c}) (L.aDx c) := by
    simpa only [hL, hLA] using L.presentation c
  by_cases hc0 : c = 0
  · subst c
    obtain ⟨k, N, Q, hk, hQ, gft, b1I, ajQ, hcount, _, hacc, cQ⟩ :=
      Geometry.acSR
        (subset_union_left.trans hunion.subset) aeG aMH
        n P hP kL hpair aGe hc
    refine ⟨k, N, Q, q, hk, hQ, ?_, b1I, ajQ, hcount, ?_, ?_⟩
    · simpa only [hL, hLA] using gft
    · simpa only [hL, hLA] using hacc
    · intro ε hε
      have hzero : W.height - AffineMap.const ℝ E 0 = W.height := by
        ext x
        change W.height x - 0 = W.height x
        exact sub_zero _
      simpa only [hL, hLA, hzero] using cQ ε hε
  · have hcW : W.aDx c ≠ 0 := hsupport hc
    obtain ⟨k, N, Q, p, _, hQ, gft, b1I, _, _, _, cQ⟩ := hW c hcW
    obtain ⟨β', _, γ', _, ⟨M⟩, ⟨bby⟩⟩ := cQ 1 zero_lt_one
    obtain ⟨_, l, N', Q', hl, hQ', acSS, acST, ajQ, hcount,
        _, hacc, acSU⟩ :=
      M.acSB bby hs hs' hunion K hK hKs j8 hd
        N Q hQ gft b1I hδ (o8 c hcW hc0) H hfix aGe hc
    refine ⟨l, N', Q', p, hl, hQ', ?_, acST, ajQ, hcount, ?_, ?_⟩
    · simpa only [hL, hLA] using acSS
    · simpa only [hL, hLA] using hacc
    · intro ε hε
      obtain ⟨β'', hβ'', γ'', hγ'', _, _, hpos, hneg⟩ := acSU ε hε
      simpa only [hL, hLA] using
        (show ∃ b : ℝ, b ∈ Ioo 0 ε ∧ ∃ g : ℝ, g ∈ Ioo 0 ε ∧
          Nonempty (aml (H '' (s ∪ d))
            (W.height - AffineMap.const ℝ E c) p b) ∧
          Nonempty (aml (H '' (s ∪ d))
            (-(W.height - AffineMap.const ℝ E c)) p g) from
          ⟨β'', hβ'', γ'', hγ'', hpos, hneg⟩)
end Geometry.aIv
end
section
open Set Geometry
namespace aoI
theorem acS6
    (K : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (hK : K.faces.Finite)
    (hKh : K.space ⊆ aqr 1) (hKd : K.space ∩ disk ⊆ rim) :
    ∃ t : ℝ, t ∈ Ioo 0 1 ∧ K.space ∩ eE3 t ⊆ rim ∧
      eE3 t ⊆ aqr 1 ∧ eE3 t ∩ cap 1 = rim ∧
      c8 ((ℝ × ℝ) × ℝ) (eE3 t) (cap t ∪ disk) := by
  let a := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap
  have hbase : MapsTo a K.space base := by
    intro p hp
    have hh := hKh hp
    change 0 ≤ (1 : ℝ) * p.2 ∧ (1 : ℝ) * p.2 ≤ avx p.1 at hh
    exact (b76 p.1).mp (hh.1.trans hh.2)
  have hf : fF (fun p : (ℝ × ℝ) × ℝ => avx p.1) K.space :=
    i35.comp
      ⟨K, hK, rfl, K.wY a⟩ hbase
  have hg : fF (fun p : (ℝ × ℝ) × ℝ => p.2) K.space :=
    ⟨K, hK, rfl, K.wY
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap⟩
  have hgn (p : (ℝ × ℝ) × ℝ) (hp : p ∈ K.space) : 0 ≤ p.2 := by
    have hh := hKh hp
    change 0 ≤ (1 : ℝ) * p.2 ∧ (1 : ℝ) * p.2 ≤ avx p.1 at hh
    simpa only [one_mul] using hh.1
  have hzero (p : (ℝ × ℝ) × ℝ) (hp : p ∈ K.space) (hpzero : p.2 = 0) :
      avx p.1 ≤ 0 := by
    have hpd : p ∈ disk := (gXu p).mpr ⟨hbase hp, hpzero⟩
    exact ((kuN p).mp (hKd ⟨hp, hpd⟩)).1.le
  obtain ⟨ε, hε, hbound⟩ := hf.rF6 hg hgn hzero
  let t := min ε (1 / 2)
  have ht : 0 < t := lt_min hε (by norm_num)
  have htε : t ≤ ε := min_le_left _ _
  have htone : t < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
  refine ⟨t, ⟨ht, htone⟩, ?_, acS7 ht htone.le,
    acS8 htone, acS9 ht⟩
  rintro p ⟨hpK, hpt⟩
  change 0 ≤ p.2 ∧ p.2 ≤ t * avx p.1 at hpt
  by_cases hpzero : p.2 = 0
  · exact hKd ⟨hpK, (gXu p).mpr ⟨hbase hpK, hpzero⟩⟩
  · have hpos : 0 < p.2 := lt_of_le_of_ne (hgn p hpK) (Ne.symm hpzero)
    exact ((not_lt_of_ge hpt.2) (hbound t ⟨ht.le, htε⟩ p hpK hpos)).elim
end aoI
end
section
open Set Geometry
namespace AffineMap
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
theorem acTf
    (A : E →ᵃ[ℝ] ℝ) {q u v : E}
    (hi : AffineIndependent ℝ ![q, u, v]) (hq : A q = 0)
    (hu : A u < 0) (hv : 0 < A v) {β : ℝ} (hβ : 0 < β) (hβv : β < A v) :
    ∃ G : aKz.cdE q (A.aHA u v) β ≃ₜ
        convexHull ℝ (insert q ({A.aHA u v,
          A.as1 (A.aHA u v) v β} : Set E)),
      G.f8 ∧
        (∀ p, (G p : E) = (p : E × ℝ).1 +
          (p : E × ℝ).2 • A.bBC (A.aHA u v) v) ∧
        (∀ p, A (G p) = (p : E × ℝ).2) ∧
        (∀ p : aKz.cdE q (A.aHA u v) β,
          (p : E × ℝ).2 = 0 → (G p : E) = (p : E × ℝ).1) ∧
        (convexHull ℝ (insert q ({A.aHA u v,
          A.as1 (A.aHA u v) v β} : Set E)) ⊆
          convexHull ℝ (insert q ({u, v} : Set E))) ∧
        (convexHull ℝ (insert q ({u, v} : Set E)) ∩ {x | A x = 0} =
          segment ℝ q (A.aHA u v)) ∧
        ∀ e : Finset E, e.card = 2 → e ⊆ {q, u, v} →
          ∀ p : aKz.cdE q (A.aHA u v) β,
            (p : E × ℝ).1 ∈ convexHull ℝ (e : Set E) ↔
              (G p : E) ∈ convexHull ℝ (e : Set E) := by
  obtain ⟨H, hH, hval, ju, hsub, adi, kH, hneg, acH⟩ :=
    A.acS1 hi hq hu hv hβ hβv
  let w := A.aHA u v
  have hqw : q ≠ w := by
    intro h
    let p0 : aKz.domain β := ⟨(0, 0), by simp [aKz.domain]⟩
    let p1 : aKz.domain β := ⟨(1, 0), by simp [aKz.domain, hβ.le]⟩
    have heq : H p0 = H p1 := by
      apply Subtype.ext
      rw [hval, hval]
      change A.bZf q w v (0, 0) = A.bZf q w v (1, 0)
      rw [ekv, ekv,
        lineMap_apply_zero, lineMap_apply_one]
      exact h
    have h01 := congrArg (fun z : aKz.domain β => (z : ℝ × ℝ).1) (H.injective heq)
    norm_num [p0, p1] at h01
  obtain ⟨e, he, heval⟩ := aKz.acNm hqw hβ
  let G := e.symm.trans H
  have hbase (p : aKz.cdE q w β) :
      lineMap q w (e.symm p : ℝ × ℝ).1 = (p : E × ℝ).1 := by
    have h := congrArg Prod.fst (heval (e.symm p))
    rw [e.apply_symm_apply] at h
    exact h.symm
  have ht (p : aKz.cdE q w β) :
      (e.symm p : ℝ × ℝ).2 = (p : E × ℝ).2 := by
    have h := congrArg Prod.snd (heval (e.symm p))
    rw [e.apply_symm_apply] at h
    exact h.symm
  let b : aKz.domain β → aKz.domain β := fun z =>
    ⟨((z : ℝ × ℝ).1, 0), z.property.1, le_rfl, mul_nonneg hβ.le z.property.1.1⟩
  have hb (z : aKz.domain β) : (H (b z) : E) = lineMap q w (z : ℝ × ℝ).1 := by
    rw [hval]
    exact A.ekv q w v (z : ℝ × ℝ).1
  have bJg (z : aKz.domain β) :
      (b z : ℝ × ℝ) = (0, 0) ↔ (z : ℝ × ℝ) = (0, 0) := by
    constructor
    · intro hz
      have hs : (z : ℝ × ℝ).1 = 0 := congrArg Prod.fst hz
      apply Prod.ext hs
      exact le_antisymm (by simpa only [hs, mul_zero] using z.property.2.2) z.property.2.1
    · intro hz
      change ((z : ℝ × ℝ).1, 0) = (0, 0)
      rw [hz]
  have acTE (p : aKz.cdE q w β) :
      (p : E × ℝ).1 ∈ segment ℝ u v ↔ (G p : E) ∈ segment ℝ u v := by
    rw [← hbase p, ← hb (e.symm p)]
    exact (kH (b (e.symm p))).trans (kH (e.symm p)).symm
  have acTF (p : aKz.cdE q w β) :
      (p : E × ℝ).1 ∈ segment ℝ q u ↔ (G p : E) ∈ segment ℝ q u := by
    rw [← hbase p, ← hb (e.symm p)]
    exact (hneg (b (e.symm p))).trans ((bJg (e.symm p)).trans (hneg (e.symm p)).symm)
  have acTG (p : aKz.cdE q w β) :
      (p : E × ℝ).1 ∈ segment ℝ q v ↔ (G p : E) ∈ segment ℝ q v := by
    rw [← hbase p, ← hb (e.symm p)]
    exact (acH (b (e.symm p))).trans ((bJg (e.symm p)).trans (acH (e.symm p)).symm)
  refine ⟨G, he.symm.trans hH, ?_, fun p => (ju (e.symm p)).trans (ht p),
    ?_, hsub, adi, ?_⟩
  · intro p
    change (H (e.symm p) : E) = _
    calc
      _ = lineMap q w (e.symm p : ℝ × ℝ).1 +
          (e.symm p : ℝ × ℝ).2 • A.bBC w v := by
        rw [hval, fzq, lineMap_apply_module']
        module
      _ = _ := by rw [hbase p, ht p]
  · intro p hp
    have ht0 : (e.symm p : ℝ × ℝ).2 = 0 := (ht p).trans hp
    have hp0 : (e.symm p : ℝ × ℝ) = ((e.symm p : ℝ × ℝ).1, 0) := Prod.ext rfl ht0
    change (H (e.symm p) : E) = _
    rw [hval, hp0, ekv]
    exact hbase p
  · intro f hf hfs p
    rcases Finset.nkY hf hfs with rfl | rfl | rfl
    · simpa only [Finset.coe_pair, convexHull_pair] using acTF p
    · simpa only [Finset.coe_pair, convexHull_pair] using acTG p
    · simpa only [Finset.coe_pair, convexHull_pair] using acTE p
end AffineMap
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem k7.abNB
    {T : E → E} {U : Set E} (hT : k7 T U)
    (a : E →L[ℝ] ℝ) (v : E)
    (hzero : ∀ x ∈ U, a x = 0 → a (T x) = 0) :
    let Z : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - a.smulRight v
    k7
      (fun x => if 0 ≤ a x then T x else a x • v + Z (T (Z x)))
      (U ∩ Z ⁻¹' U) := by
  dsimp only
  let Z : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - a.smulRight v
  let V : Set E := U ∩ Z ⁻¹' U
  have hV : IsOpen V := hT.isOpen.inter (hT.isOpen.preimage Z.continuous)
  have hTZ : k7 (T ∘ Z) V :=
    (hT.comp (adV Z.toContinuousAffineMap isOpen_univ)).mono
      hV (fun _ hx => ⟨mem_univ _, hx.2⟩)
  have hZTZ : k7 (Z ∘ (T ∘ Z)) V := by
    have h := (adV Z.toContinuousAffineMap isOpen_univ).comp hTZ
    change k7 (Z ∘ (T ∘ Z)) (V ∩ (T ∘ Z) ⁻¹' univ) at h
    simpa only [preimage_univ, inter_univ] using h
  have hnormal : k7 (fun x => a x • v) V :=
    adV (a.smulRight v).toContinuousAffineMap hV
  let addMap : E × E →L[ℝ] E :=
    ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E
  have abH : k7 (fun x => a x • v + Z (T (Z x))) V := by
    have h := (adV addMap.toContinuousAffineMap isOpen_univ).comp
      (hnormal.prod_mk hZTZ)
    change k7 (fun x => a x • v + Z (T (Z x)))
      (V ∩ (fun x => (a x • v, Z (T (Z x)))) ⁻¹' univ) at h
    simpa only [preimage_univ, inter_univ] using h
  apply (hT.mono hV inter_subset_left).rgR abH a.toLinearMap.toAffineMap
  intro x hx hax
  change a x = 0 at hax
  have hZx : Z x = x := by
    change x - a x • v = x
    rw [hax, zero_smul, sub_zero]
  have hTx : a (T x) = 0 := hzero x hx.1 hax
  change T x = a x • v + (T (Z x) - a (T (Z x)) • v)
  rw [hZx, hax, hTx, zero_smul, sub_zero, zero_add]
end Geometry
end
section
open Set Geometry bD2
namespace AffineMap
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem acSY (A : E →ᵃ[ℝ] ℝ) {v u w : E} {c : ℝ}
    (hv : c < A v) (hu : A u < c) (hw : A w < c) :
    convexHull ℝ (insert v ({u, w} : Set E)) ∩ {x | A x = c} =
      segment ℝ (A.as1 v u c) (A.as1 v w c) := by
  have h := (-A).g0k (neg_lt_neg hv) (neg_lt_neg hu) (neg_lt_neg hw)
  rw [A.fzo (ne_of_lt (hu.trans hv)), A.fzo (ne_of_lt (hw.trans hv))] at h
  convert h using 2
  ext x
  change A x = c ↔ -A x = -c
  exact neg_inj.symm
variable [FiniteDimensional ℝ E]
theorem acSZ (A : E →ᵃ[ℝ] ℝ) {v u w : E} {α β : ℝ}
    (hi : AffineIndependent ℝ ![v, u, w]) (hαβ : α < β)
    (kH : (A v < α ∧ β < A u ∧ β < A w) ∨
      (β < A v ∧ A u < α ∧ A w < α)) :
    (convexHull ℝ (insert v ({u, w} : Set E)) ∩ {x | A x = α} =
      segment ℝ (A.as1 v u α) (A.as1 v w α)) ∧
    ∃ H : (segment ℝ (A.as1 v u α) (A.as1 v w α) ×ˢ Icc α β : Set (E × ℝ)) ≃ₜ
        (convexHull ℝ (insert v ({u, w} : Set E)) ∩ {x | A x ∈ Icc α β} : Set E),
      H.f8 ∧
      (∀ p, A (H p) = (p : E × ℝ).2) ∧
      (∀ (x : E) (hx : x ∈ segment ℝ (A.as1 v u α) (A.as1 v w α)),
        (H ⟨(x, α), ⟨hx, ⟨le_rfl, hαβ.le⟩⟩⟩ : E) = x) ∧
      ∀ (t : ℝ) (ht : t ∈ Icc α β),
        (H ⟨(A.as1 v u α, t),
          ⟨left_mem_segment ℝ _ _, ht⟩⟩ : E) = A.as1 v u t ∧
        (H ⟨(A.as1 v w α, t),
          ⟨right_mem_segment ℝ _ _, ht⟩⟩ : E) = A.as1 v w t := by
  have hav : α ≠ A v := by
    rcases kH with h | h
    · exact h.1.ne'
    · exact (hαβ.trans h.1).ne
  have huv : A u ≠ A v := by
    rcases kH with h | h
    · exact (h.1.trans (hαβ.trans h.2.1)).ne'
    · exact (h.2.1.trans (hαβ.trans h.1)).ne
  have hlr : A.as1 v u α ≠ A.as1 v w α := by
    intro h
    apply A.rJU hi huv
    exact smul_right_injective E (sub_ne_zero.mpr hav) (add_right_cancel h)
  rcases kH with ⟨hv, hu, hw⟩ | ⟨hv, hu, hw⟩
  · refine ⟨A.g0k hv (hαβ.trans hu) (hαβ.trans hw), ?_⟩
    obtain ⟨e, he, _, ju, ao6, rP⟩ := A.rJV hi hv hαβ hu hw
    exact he.rJW A hlr hαβ (A.as1 v u) (A.as1 v w)
      ju (fun s hs => (rP s hs).1) ao6
  · refine ⟨A.acSY (hαβ.trans hv) hu hw, ?_⟩
    obtain ⟨e, he, ju, ao6, rP⟩ := A.acS0 hi hv hαβ hu hw
    exact he.rJW A hlr hαβ (A.as1 v u) (A.as1 v w)
      ju (fun s hs => (rP s hs).1) ao6
end AffineMap
end
section
open Set Geometry
namespace aKz
theorem rJ3 {β γ : ℝ}
    (hβ : 0 ≤ β) (hβγ : β ≤ γ) {p : ℝ × ℝ} (hp : p ∈ domain β) :
    p ∈ cXh β γ ↔ p.2 = β * p.1 := by
  constructor
  · intro hr
    exact le_antisymm hp.2.2 hr.2.1.1
  · intro ht
    refine ⟨hp.1, ⟨ht.ge, ?_⟩, ?_⟩
    · rw [ht]
      exact mul_le_of_le_one_right hβ hp.1.2
    · rw [ht]
      exact mul_le_mul_of_nonneg_right hβγ hp.1.1
end aKz
namespace AffineMap
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem rJ4 (A : E →ᵃ[ℝ] ℝ) {q w v : E}
    (hqw : q ≠ w) (hq : A q = 0) (hw : A w = 0)
    {β : ℝ} (hβ : 0 < β) (hβv : β < A v)
    {p : ℝ × ℝ} (hp : p ∈ aKz.domain β) :
    A.bZf q w v p ∈
        convexHull ℝ (insert q ({A.as1 w v β, A.as1 q v β} : Set E)) ↔
      p.2 = β * p.1 := by
  rw [← A.kud hq hw hβ hβv]
  have hinj := A.e5M hqw hq hw (hβ.trans hβv).ne'
  constructor
  · rintro ⟨z, hz, heq⟩
    have hzp : z = p := hinj heq
    exact (aKz.rJ3 hβ.le hβv.le hp).mp (hzp ▸ hz)
  · intro ht
    exact ⟨p, (aKz.rJ3 hβ.le hβv.le hp).mpr ht, rfl⟩
theorem acTD (A : E →ᵃ[ℝ] ℝ) {q w v : E}
    (hqw : q ≠ w) (hq : A q = 0) (hw : A w = 0)
    {β : ℝ} (hβ : 0 < β) (hβv : β < A v)
    (a : E →ᵃ[ℝ] ℝ) (haq : a q = 0) (haw : a w = β)
    {p : E × ℝ} (hp : p ∈ aKz.cdE q w β) :
    p.1 + p.2 • A.bBC w v ∈
        convexHull ℝ (insert q ({A.as1 w v β, A.as1 q v β} : Set E)) ↔
      p.2 = a p.1 := by
  obtain ⟨s, hs, hbase, ht⟩ := (aKz.e5T hβ).mp hp
  have jU : A.bZf q w v (s, p.2) =
      p.1 + p.2 • A.bBC w v := by
    rw [fzq, hbase, lineMap_apply_module']
    module
  have aZf : a p.1 = β * s := by
    rw [hbase, a.apply_lineMap, haq, haw, lineMap_apply_module']
    simp [mul_comm]
  rw [← jU, A.rJ4 hqw hq hw hβ hβv
    (show (s, p.2) ∈ aKz.domain β from ⟨hs, ht⟩), aZf]
end AffineMap
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem f8.acSN
    {B : Set E} {T₀ T₁ R : Set F} {fzm fzn upper : E → ℝ}
    {C₀ : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (fzm p.1) (upper p.1)} ≃ₜ T₀}
    {C₁ : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (fzn p.1) (upper p.1)} ≃ₜ T₁}
    (hC₀ : C₀.f8) (hC₁ : C₁.f8) (A : F →ᵃ[ℝ] ℝ)
    (dGR : ∀ p, A (C₀ p) = (p : E × ℝ).2)
    (dBZ : ∀ p, A (C₁ p) = (p : E × ℝ).2)
    (aWG : ∀ p, (C₀ p : F) ∈ R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1)
    (a4L : ∀ p, (C₁ p : F) ∈ R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1)
    (aFy : ∀ p₀ : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (fzm p.1) (upper p.1)},
      ∀ p₁ : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (fzn p.1) (upper p.1)},
        (p₀ : E × ℝ) = (p₁ : E × ℝ) →
        (p₀ : E × ℝ).2 = upper (p₀ : E × ℝ).1 → (C₀ p₀ : F) = C₁ p₁)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite) (hJR : J.space = R)
    {a b : ℝ} (dtl : ∀ x ∈ B, fzm x ≤ a)
    (eEN : ∀ x ∈ B, fzn x ≤ a) :
    ∃ G : ((T₀ ∪ R) ∩ {y | A y ∈ Icc a b} : Set F) ≃ₜ
        ((T₁ ∪ R) ∩ {y | A y ∈ Icc a b} : Set F), G.f8 ∧
      (∀ x, A (G x) = A x) ∧
      ∀ x : (R ∩ {y | A y ∈ Icc a b} : Set F),
        (G ⟨x, ⟨Or.inr x.property.1, x.property.2⟩⟩ : F) = x := by
  let W : Set (E × ℝ) := {p | p.1 ∈ B ∧ p.2 ∈ Icc a b ∧ p.2 ≤ upper p.1}
  let Rb := R ∩ {y | A y ∈ Icc a b}
  obtain ⟨D₀, D₁, hD₀, hD₁, mrE, qyw, nkT, nkU⟩ :=
    hC₀.acSO hC₁ A dGR dBZ dtl eEN
  let i₀ : W → {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (fzm p.1) (upper p.1)} :=
    fun p => ⟨p, p.property.1,
      (dtl _ p.property.1).trans p.property.2.1.1, p.property.2.2⟩
  let i₁ : W → {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (fzn p.1) (upper p.1)} :=
    fun p => ⟨p, p.property.1,
      (eEN _ p.property.1).trans p.property.2.1.1, p.property.2.2⟩
  have hR₀ (p : W) : (D₀ p : F) ∈ Rb ↔
      (p : E × ℝ).2 = upper (p : E × ℝ).1 := by
    constructor
    · intro hp
      rw [nkT] at hp
      exact (aWG (i₀ p)).mp hp.1
    · intro hp
      refine ⟨?_, (D₀ p).property.2⟩
      rw [nkT]
      exact (aWG (i₀ p)).mpr hp
  have hR₁ (p : W) : (D₁ p : F) ∈ Rb ↔
      (p : E × ℝ).2 = upper (p : E × ℝ).1 := by
    constructor
    · intro hp
      rw [nkU] at hp
      exact (a4L (i₁ p)).mp hp.1
    · intro hp
      refine ⟨?_, (D₁ p).property.2⟩
      rw [nkU]
      exact (a4L (i₁ p)).mpr hp
  have acSP (p : W) (hp : (p : E × ℝ).2 = upper (p : E × ℝ).1) :
      (D₀ p : F) = D₁ p := by
    rw [nkT, nkU]
    exact aFy (i₀ p) (i₁ p) rfl hp
  obtain ⟨Jb, hJb, rJT⟩ := J.fs5 hJ A a b
  rw [hJR] at rJT
  obtain ⟨F, hF, hFA, hFR, _, _, _⟩ :=
    hD₀.niX
      (q := {p : E × ℝ | p.2 = upper p.1}) hD₁ hR₀ hR₁ acSP Jb hJb rJT A
      (fun p => (qyw p).trans (mrE p).symm)
  have hsrc : ((T₀ ∩ {y | A y ∈ Icc a b}) ∪ Rb) =
      (T₀ ∪ R) ∩ {y | A y ∈ Icc a b} := (union_inter_distrib_right _ _ _).symm
  have aKg : ((T₁ ∩ {y | A y ∈ Icc a b}) ∪ Rb) =
      (T₁ ∪ R) ∩ {y | A y ∈ Icc a b} := (union_inter_distrib_right _ _ _).symm
  let G := (Homeomorph.setCongr hsrc.symm).trans (F.trans (Homeomorph.setCongr aKg))
  exact ⟨G, hF.setCongr hsrc aKg,
    fun x => hFA ⟨x, hsrc.symm ▸ x.property⟩, fun x => hFR x⟩
end Homeomorph
end
section
open Set Geometry
namespace AddCircle
variable (p : ℝ) [Fact (0 < p)]
noncomputable def bRf :
    Qb ayp.Ambient ((AddCircle p × AddCircle p) × AddCircle p) :=
  let A := ContinuousAffineEquiv.constVAdd ℝ ayp.Ambient ((p / 2, p / 2), p / 2)
  A.toHomeomorph.toOpenPartialHomeomorph.trans
    (((openPartialHomeomorphCoe p 0).prod (openPartialHomeomorphCoe p 0)).prod
      (openPartialHomeomorphCoe p 0))
theorem m4R (x : ayp.Ambient) :
    bRf p x =
      ((((p / 2 + x.1.1 : ℝ) : AddCircle p), ((p / 2 + x.1.2 : ℝ) : AddCircle p)),
        ((p / 2 + x.2 : ℝ) : AddCircle p)) := rfl
theorem e4t :
    (bRf p).source = {x | ‖x‖ < p / 2} := by
  have jU (s : ℝ) : p / 2 + s ∈ Ioo 0 (0 + p) ↔ |s| < p / 2 := by
    rw [abs_lt]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  ext x
  change (x ∈ univ ∧
    ((p / 2 + x.1.1 ∈ Ioo 0 (0 + p) ∧ p / 2 + x.1.2 ∈ Ioo 0 (0 + p)) ∧
      p / 2 + x.2 ∈ Ioo 0 (0 + p))) ↔ ‖x‖ < p / 2
  simp only [mem_univ, true_and, jU, Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
theorem rjA :
    (bRf p).target =
      {z | (z.1.1 ≠ 0 ∧ z.1.2 ≠ 0) ∧ z.2 ≠ 0} := by
  ext z
  change ((((z.1.1 ≠ ((0 : ℝ) : AddCircle p)) ∧
    (z.1.2 ≠ ((0 : ℝ) : AddCircle p))) ∧ (z.2 ≠ ((0 : ℝ) : AddCircle p))) ∧ True) ↔
      ((z.1.1 ≠ 0 ∧ z.1.2 ≠ 0) ∧ z.2 ≠ 0)
  simp
theorem acMF (a b c : ℝ) :
    (((openPartialHomeomorphCoe p a).prod (openPartialHomeomorphCoe p b)).prod
      (openPartialHomeomorphCoe p c)).trans (bRf p).symm ∈
        jz ayp.Ambient := by
  let A := ContinuousAffineEquiv.constVAdd ℝ ayp.Ambient ((p / 2, p / 2), p / 2)
  have hA : A.symm.toHomeomorph.toOpenPartialHomeomorph ∈
      jz ayp.Ambient :=
    ⟨adV A.symm.toContinuousAffineMap isOpen_univ,
      adV A.toContinuousAffineMap isOpen_univ⟩
  change (((openPartialHomeomorphCoe p a).prod (openPartialHomeomorphCoe p b)).prod
    (openPartialHomeomorphCoe p c)).trans
    ((((openPartialHomeomorphCoe p 0).prod (openPartialHomeomorphCoe p 0)).prod
      (openPartialHomeomorphCoe p 0)).symm.trans
        A.symm.toHomeomorph.toOpenPartialHomeomorph) ∈ _
  rw [← OpenPartialHomeomorph.trans_assoc]
  simp only [OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_trans]
  exact (jz ayp.Ambient).trans
    (fv5 _ _
      (fv5 _ _
        (gfD p a 0)
        (gfD p b 0))
      (gfD p c 0)) hA
theorem acME
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ((AddCircle p × AddCircle p) × AddCircle p) → F)
    (U : Set ((AddCircle p × AddCircle p) × AddCircle p))
    (hf : let T := ((openPartialHomeomorphCoe p 0).prod
        (openPartialHomeomorphCoe p 0)).prod (openPartialHomeomorphCoe p 0)
      k7 (f ∘ T) (T.source ∩ T ⁻¹' U)) :
    k7 (f ∘ bRf p)
      ((bRf p).source ∩ bRf p ⁻¹' U) := by
  let A := ContinuousAffineEquiv.constVAdd ℝ ayp.Ambient ((p / 2, p / 2), p / 2)
  let T := ((openPartialHomeomorphCoe p 0).prod
    (openPartialHomeomorphCoe p 0)).prod (openPartialHomeomorphCoe p 0)
  have hA : k7 A (univ : Set ayp.Ambient) :=
    adV A.toContinuousAffineMap isOpen_univ
  have hcomp := hf.comp hA
  change k7 ((f ∘ T) ∘ A)
    ((univ ∩ A ⁻¹' T.source) ∩ (fun x => T (A x)) ⁻¹' U)
  convert hcomp using 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_univ, true_and]
  rfl
end AddCircle
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem f8.ftn {C : Set E} {T : Set F}
    {e : C ≃ₜ T} (he : e.f8)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ H : Qb E F,
      H.source = interior C ∧ H.target = interior T ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      fF (H : E → F) C ∧
      fF (H.symm : F → E) T ∧
      (∀ x : C, H x = (e x : F)) ∧
      ∀ y : T, H.symm y = (e.symm y : E) := by
  obtain ⟨g, hg, heg⟩ := he.symm
  obtain ⟨f, hf, hef⟩ := he
  have hPL : e.f8 := ⟨f, hf, hef⟩
  have hmap : MapsTo f (interior C) (interior T) := by
    intro x hx
    rw [← hef ⟨x, interior_subset hx⟩]
    exact hPL.mem_interior hdim (x := ⟨x, interior_subset hx⟩) hx
  have geZ : MapsTo g (interior T) (interior C) := by
    intro y hy
    rw [← heg ⟨y, interior_subset hy⟩]
    exact hPL.symm.mem_interior hdim.symm (x := ⟨y, interior_subset hy⟩) hy
  have hleft : LeftInvOn g f (interior C) := by
    intro x hx
    rw [← hef ⟨x, interior_subset hx⟩, ← heg, e.symm_apply_apply]
  have hright : LeftInvOn f g (interior T) := by
    intro y hy
    rw [← heg ⟨y, interior_subset hy⟩, ← hef, e.apply_symm_apply]
  let H : Qb E F :=
    { toFun := f
      invFun := g
      source := interior C
      target := interior T
      map_source' := hmap
      map_target' := geZ
      left_inv' := hleft
      right_inv' := hright
      continuousOn_toFun := hf.continuousOn.mono interior_subset
      continuousOn_invFun := hg.continuousOn.mono interior_subset
      open_source := isOpen_interior
      open_target := isOpen_interior }
  exact ⟨H, rfl, rfl,
    hf.c4Q isOpen_interior Subset.rfl,
    hg.c4Q isOpen_interior Subset.rfl,
    hf, hg, fun x => (hef x).symm, fun y => (heg y).symm⟩
end Homeomorph
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
theorem acRj
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → ℝ} (hf : K.n9 f) {x : E}
    (hx : x ∈ interior K.space) (hreg : ∀ v ∈ K.vertices, f v ≠ f x)
    (B : SimplicialComplex ℝ E) (hBK : B ≤ K) (hxB : x ∈ B.space)
    (psi : E →ᴬ[ℝ] ℝ) (hzero : ∀ y ∈ B.space, psi y = 0)
    (u : E) (hu : psi.contLinear u = 1) :
    ∃ (b : E →ᴬ[ℝ] ℝ) (w : E) (T : Qb E E),
      b.contLinear w = 1 ∧ psi.contLinear w = 0 ∧ b x = 0 ∧
      x ∈ T.source ∧ T x = x ∧ T.source ⊆ interior K.space ∧
      T ∈ jz E ∧
      (∀ y ∈ T.source, (0 ≤ psi y ∧ f x ≤ f y) ↔ 0 ≤ psi (T y)) ∧
      (∀ y ∈ T.source,
        (psi y = 0 ∧ f x ≤ f y) ↔ (psi (T y) = 0 ∧ 0 ≤ b (T y))) ∧
      ∀ y ∈ T.source,
        (f y = f x ∧ 0 ≤ psi y) ↔ (psi (T y) = 0 ∧ b (T y) ≤ 0) := by
  have gby : psi x = 0 := hzero x hxB
  obtain ⟨ell, w, H, cVn, cpe, hxH, hHx, hHs, _, apQ, ju, iWm, _⟩ :=
    K.iOP hK hf hx hreg B hBK hxB
      psi (fun y hy => (hzero y hy).trans gby.symm)
  let b := ell - ContinuousAffineMap.const ℝ E (f x)
  have hbw : b.contLinear w = 1 := by
    simpa only [b, ContinuousAffineMap.sub_contLinear,
      ContinuousAffineMap.const_contLinear, sub_zero] using cVn
  have hbx : b x = 0 := by
    have egM : ell x = f x := by simpa only [hHx] using ju x hxH
    change ell x - f x = 0
    rw [egM, sub_self]
  let v : E := u - b.contLinear u • w
  have iZu : psi.contLinear v = 1 := by
    dsimp only [v]
    rw [map_sub, map_smul, hu, cpe, smul_zero, sub_zero]
  have hbv : b.contLinear v = 0 := by
    dsimp only [v]
    rw [map_sub, map_smul, hbw]
    change b.contLinear u - b.contLinear u * 1 = 0
    ring
  obtain ⟨C, aXy, _, _, bM2, ac0c, iPM, ac0d⟩ :=
    psi.gWF b v w iZu hbv cpe hbw
  let T := H.trans C.toOpenPartialHomeomorph
  have hbH (y : E) (hy : y ∈ H.source) : b (H y) = f y - f x := by
    change ell (H y) - f x = f y - f x
    rw [ju y hy]
  refine ⟨b, w, T, hbw, cpe, hbx, ⟨hxH, mem_univ _⟩, ?_,
    (fun y hy => hHs hy.1), (jz E).trans apQ aXy, ?_, ?_, ?_⟩
  · change C (H x) = x
    rw [hHx]
    exact bM2 x gby hbx
  · intro y hy
    change (0 ≤ psi y ∧ f x ≤ f y) ↔ 0 ≤ psi (C (H y))
    simpa only [iWm y, hbH y hy.1, sub_nonneg] using ac0c (H y)
  · intro y hy
    change (psi y = 0 ∧ f x ≤ f y) ↔ (psi (C (H y)) = 0 ∧ 0 ≤ b (C (H y)))
    simpa only [iWm y, hbH y hy.1, sub_nonneg] using iPM (H y)
  · intro y hy
    change (f y = f x ∧ 0 ≤ psi y) ↔ (psi (C (H y)) = 0 ∧ b (C (H y)) ≤ 0)
    simpa only [iWm y, hbH y hy.1, sub_eq_zero] using ac0d (H y)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem fF.rJR
    {B : Set E} {lower upper : E → ℝ} {T : Set F} {f : E × ℝ → F}
    (hlu : ∀ x ∈ B, lower x ≤ upper x)
    (hf : fF f
      {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)})
    (H : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)} ≃ₜ T)
    (hH : ∀ p, (H p : F) = f p) (A : F →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (H p) = (p : E × ℝ).2)
    {g : F → ℝ} (hg : fF g T) (v : F) (hv : A.linear v = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ → ∀ D : F ≃ₜ F,
      fF (D : F → F) T →
      (∀ y ∈ T, D y = y + (ε * g y) • v) → ∀ c : ℝ,
      ∃ G : {x : E | x ∈ B ∧ c ∈
          Icc (lower x + ε * g (f (x, lower x)))
            (upper x + ε * g (f (x, upper x)))} ≃ₜ
          ((D '' T) ∩ {y | A y = c} : Set F),
        G.f8 ∧
        ∀ x : {x : E | x ∈ B ∧ c ∈
            Icc (lower x + ε * g (f (x, lower x)))
              (upper x + ε * g (f (x, upper x)))},
          ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)},
            (p : E × ℝ).1 = (x : E) ∧ (G x : F) = D (H p) ∧
            (lower x + ε * g (f (x, lower x)) = c ↔ (p : E × ℝ).2 = lower x) ∧
            (upper x + ε * g (f (x, upper x)) = c ↔ (p : E × ℝ).2 = upper x) := by
  let S : Set (E × ℝ) :=
    {p | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)}
  have hmap : MapsTo f S T := by
    intro p hp
    rw [← hH ⟨p, hp⟩]
    exact (H ⟨p, hp⟩).property
  have hgf : fF (g ∘ f) S := hg.comp hf hmap
  obtain ⟨δ, hδ, abp⟩ := hgf.acLP hlu
  refine ⟨δ, hδ, fun ε hε D hD bvi c => ?_⟩
  obtain ⟨L, hL, hbase, jG, j4⟩ := abp ε hε c
  let R := H.trans (D.image T)
  have hR : R.f8 :=
    (show H.f8 from ⟨f, hf, hH⟩).trans ⟨D, hD, fun _ => rfl⟩
  have kvT (p : S) : A (R p) = (p : E × ℝ).2 + ε * (g ∘ f) p := by
    change A (D (H p)) = _
    rw [bvi (H p) (H p).property, add_comm (H p : F)]
    change A ((ε * g (H p)) • v +ᵥ (H p : F)) = _
    rw [A.map_vadd, map_smul, hv, ju p]
    change ε * g (H p) * 1 + (p : E × ℝ).2 =
      (p : E × ℝ).2 + ε * g (f p)
    rw [hH p, mul_one, add_comm]
  obtain ⟨G, hG, axV⟩ := hR.rJ1 kvT L hL
  refine ⟨G, hG, fun x => ?_⟩
  let p : S := ⟨L x, (L x).property.1⟩
  exact ⟨p, hbase x, axV x, jG x, j4 x⟩
end Geometry
end
section
open Set Geometry
namespace Set
variable {E X : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa X] [Qc ℝ X]
  [FiniteDimensional ℝ X]
theorem c8.rMy {s b : Set X}
    (hs : c8 E s b) {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : E ≃L[ℝ] (ι → ℝ)) (p : b) :
    ∃ e : s ≃ₜ Metric.closedBall (0 : ι → ℝ) 1, e.f8 ∧
      (∀ x : s, (x : X) ∈ b ↔
        (e x : ι → ℝ) ∈ frontier (Metric.closedBall (0 : ι → ℝ) 1)) ∧
      (e ⟨p, hs.1 p.property⟩ : ι → ℝ) = fun _ => 1 := by
  obtain ⟨e, he, heb⟩ := hs.aXz c
  let T := Metric.closedBall (0 : ι → ℝ) 1
  have hT : Qf T := isCompact_closedBall _ _
  have bun : Convex ℝ T := convex_closedBall _ _
  have bqc : (interior T).Nonempty :=
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩
  have htri := he.symm
  obtain ⟨_, ⟨K, hK, oD, _⟩, _⟩ := htri
  let q : frontier T := ⟨e ⟨p, hs.1 p.property⟩, (heb _).mp p.property⟩
  obtain ⟨eb, g0D, i4C⟩ :=
    (K.aVZ T).iXr
      (K.a8i T hK) hT bun bqc
      (K.a8j hT.isClosed bun bqc oD)
      (ContinuousLinearEquiv.refl ℝ (ι → ℝ)) q
  obtain ⟨H, hH, hHb, bfl⟩ := g0D.nl2 hT hT bun bun bqc bqc
  refine ⟨e.trans H, he.trans hH, fun x => (heb x).trans (bfl (e x)), ?_⟩
  have hq : e ⟨p, hs.1 p.property⟩ = ⟨q, hT.isClosed.frontier_subset q.property⟩ :=
    Subtype.ext rfl
  change (H (e ⟨p, hs.1 p.property⟩) : ι → ℝ) = fun _ => 1
  rw [hq, hHb]
  exact i4C
theorem c8.rI7 [Nontrivial E]
    {Y : Type*} [Qa Y] [Qc ℝ Y] [FiniteDimensional ℝ Y]
    {s b : Set X} {t d : Set Y} (hs : c8 E s b)
    (ht : c8 E t d) (p : b) (q : d) :
    ∃ e : s ≃ₜ t, e.f8 ∧
      (∀ x : s, (x : X) ∈ b ↔ (e x : Y) ∈ d) ∧
      e ⟨p, hs.1 p.property⟩ = ⟨q, ht.1 q.property⟩ := by
  let n := Module.finrank ℝ E
  have hn : 0 < n := Module.finrank_pos
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let c : E ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  obtain ⟨e, he, heb, hep⟩ := hs.rMy c p
  obtain ⟨f, hf, hfd, hfq⟩ := ht.rMy c q
  refine ⟨e.trans f.symm, he.trans hf.symm, fun x => ?_, ?_⟩
  · have h := hfd (f.symm (e x))
    rw [f.apply_symm_apply] at h
    exact (heb x).trans h.symm
  · apply f.injective
    change f (f.symm (e ⟨p, hs.1 p.property⟩)) = f ⟨q, ht.1 q.property⟩
    rw [f.apply_symm_apply]
    exact Subtype.ext (hep.trans hfq.symm)
end Set
end
section
open Set NormedSpace
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem ac0u
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (aS4 : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (bc9 : InjOn (NormedSpace.normalize : E → E) K.space)
    (A : E →ₗ[ℝ] ℝ) (hA : K.aTV A.toAffineMap)
    {C : Set E} (hC : Qf C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ e : K.space ≃ₜ
        (frontier C ∩ (NormedSpace.normalize ⁻¹'
          (NormedSpace.normalize '' K.space)) : Set E),
      e.f8 ∧ ∀ x : K.space, A (e x : E) = 0 ↔ A (x : E) = 0 := by
  classical
  obtain ⟨D, hD, hDK, hmin⟩ := K.g0E hK
    (fun i => -(L i).toAffineMap)
  have hlin := hDK.i4s aS4
  have hrad : InjOn (NormedSpace.normalize : E → E) D.space :=
    bc9.mono hDK.aaN.subset
  have asP : (0 : E) ∉ D.space := by
    intro hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    exact (hlin s hs).b8f hzs
  let r : E → ℝ := fun x => (gauge C x)⁻¹
  have cW (x : E) (hx : x ∈ D.space) :
      0 < r x ∧ r x • x ∈ frontier C :=
    hC.c5G hcv hzero (fun he => asP (he ▸ hx))
  have hr (x : E) (hx : x ∈ D.vertices) : 0 < r x :=
    (cW x (D.vertices_subset_space hx)).1
  let R := D.cxv hlin hrad r hr
  have aJ4 : R.space ⊆ frontier C := by
    intro y hy
    obtain ⟨_, ⟨s, hs, rfl⟩, hys⟩ := mem_space_iff.mp hy
    rw [Finset.coe_image] at hys
    obtain ⟨i, hi⟩ := hmin s hs
    have aeu (v : E) (hv : v ∈ s) : L i (r v • v) = 1 := by
      apply i4Y L hL
        (hr v (D.ala hs hv))
      · intro j
        have h := hi v (subset_convexHull ℝ _ hv) j
        change -L i v ≤ -L j v at h
        exact neg_le_neg_iff.mp h
      · rw [← hrep]
        exact (cW v (D.subset_space hs hv)).2
    have hyC : y ∈ C := convexHull_min (by
      rintro _ ⟨v, hv, rfl⟩
      exact hC.isClosed.frontier_subset (cW v (D.subset_space hs hv)).2) hcv hys
    have hyi : L i y = 1 := (L i).g0v (by
      rintro _ ⟨v, hv, rfl⟩
      exact aeu v hv) y hys
    rw [hrep, eEE L hL]
    exact ⟨by simpa only [hrep, mem_ofPred_eq] using hyC, i, hyi⟩
  have fzu : NormedSpace.normalize '' R.space =
      NormedSpace.normalize '' K.space := by
    rw [D.ge1 hlin hrad r hr, hDK.aaN]
  have hRs : R.space = (frontier C ∩ (NormedSpace.normalize ⁻¹'
      (NormedSpace.normalize '' K.space)) : Set E) := by
    apply Subset.antisymm
    · exact fun y hy => ⟨aJ4 hy, fzu ▸ mem_image_of_mem _ hy⟩
    · rintro y ⟨hyC, i4Z⟩
      obtain ⟨z, hz, hzy⟩ := fzu.symm ▸ i4Z
      exact (hcv.bNb hzero (aJ4 hz) hyC hzy) ▸ hz
  obtain ⟨f, _, e, hf, _, hfv, hef, _⟩ :=
    D.geW hD hlin hrad r hr
  have he : e.f8 := ⟨f, ⟨D, hD, rfl, hf⟩, hef⟩
  refine ⟨(Homeomorph.setCongr hDK.aaN.symm).trans
    (e.trans (Homeomorph.setCongr hRs)), he.setCongr hDK.aaN hRs, ?_⟩
  intro x
  change A (e ⟨x, hDK.aaN.symm.subset x.property⟩ : E) = 0 ↔ A (x : E) = 0
  rw [hef]
  exact hf.kuC r hr hfv A
    (hDK.eEk hA) x (hDK.aaN.symm.subset x.property)
theorem rip
    [Qh E] (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (A : E →ₗ[ℝ] ℝ) (hA : (K.link 0).aTV A.toAffineMap)
    {C : Set E} (hC : Qf C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (hdisj : Disjoint C (K.link 0).space)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ e : (K.link 0).space ≃ₜ ((K.jZ 0).space ∩ frontier C : Set E),
      e.f8 ∧ ∀ x : (K.link 0).space, A (e x : E) = 0 ↔ A (x : E) = 0 := by
  obtain ⟨e, he, heA⟩ := (K.link 0).ac0u
    (bGT hK 0) (fun _ hs => cLt hs)
    K.ciF A hA hC hcv hzero L hL hrep
  have heq := K.gW9 hC.isClosed hcv hzero hdisj
  exact ⟨e.trans (Homeomorph.setCongr heq), he.setCongr rfl heq, heA⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem f8.ac0y
    {S P : Set E} {D : Set F} {H : frontier S ≃ₜ frontier D} (hH : H.f8)
    (hS : Qf S) (b3H : Convex ℝ S) (bSS : (0 : E) ∈ interior S)
    (brQ : Convex ℝ D) (asP : (0 : F) ∈ interior D)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (A : E →ₗ[ℝ] ℝ) (B C : F →ₗ[ℝ] ℝ)
    (hpos : ∀ x : frontier S, 0 ≤ A x ↔ 0 ≤ B (H x))
    (hneg : ∀ x : frontier S, A x ≤ 0 ↔ B (H x) ≤ 0)
    (hPC : P ⊆ frontier S) (bIh : P.Nonempty)
    (adH : ∀ x : frontier S, (x : E) ∈ P ↔ C (H x) = 0)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite)
    (hJD : J.space ⊆ frontier D)
    (i40 : ∀ y : frontier D, (y : F) ∈ J.space → A (H.symm y) = B y) :
    ∃ (T : SimplicialComplex ℝ F) (e : S ≃ₜ T.space),
      T.faces.Finite ∧ e.f8 ∧ (0 : F) ∈ interior T.space ∧
      (e ⟨0, interior_subset bSS⟩ : F) = 0 ∧
      (∀ x : S, B (e x) = A x) ∧
      (∀ x : S, C (e x) = 0 ↔ (x : E) ∈ convexJoin ℝ {0} P) ∧
      ∀ (L : E →ₗ[ℝ] F) (Q : Set E), Q ⊆ frontier S →
        (∀ x : frontier S, (x : E) ∈ Q → (H x : F) = L x) →
        (∀ x : frontier S, (x : E) ∈ Q → (H x : F) ∈ J.space) →
        ∀ x : S, (x : E) ∈ convexJoin ℝ {0} Q → (e x : F) = L x := by
  classical
  obtain ⟨K, f, hf, hinj, hK, hKs, cLs, bGQ, _, G, _, hGf,
      ju, ac0z, hfix⟩ :=
    hH.ac0A brQ asP A B C
      hpos hneg adH J hJ hJD i40
  have aS4 := K.cLu b3H bSS hKs.subset
  have bc9 : InjOn (NormedSpace.normalize : E → E) K.space :=
    (b3H.bNb bSS).mono hKs.subset
  have bJQ (x : E) (hx : x ∈ K.space) : B (f x) = A x := by
    rw [← hGf ⟨x, hKs ▸ hx⟩]
    exact ju ⟨x, hKs ▸ hx⟩
  have g0F (x : E) (hx : x ∈ K.space) : C (f x) = 0 ↔ x ∈ P := by
    rw [← hGf ⟨x, hKs ▸ hx⟩]
    exact ac0z ⟨x, hKs ▸ hx⟩
  obtain ⟨e, he, he0, a5D, e4o, _, g, hg, hg0, cHc, heg⟩ :=
    hf.acIv hinj hK aS4 bc9
      cLs bGQ A B C bJQ (hPC.trans hKs.symm.subset) bIh g0F
  have hsource := K.ei6 aS4 bc9 hS b3H bSS hKs
  let T := (hf.afc hinj).aNl cLs bGQ
  let e' := (Homeomorph.setCongr hsource.symm).trans e
  have he' : e'.f8 := he.setCongr hsource rfl
  have he'0 : (e' ⟨0, interior_subset bSS⟩ : F) = 0 := he0
  have aGz : (0 : F) ∈ interior T.space := by
    have h := he'.mem_interior hdim (x := ⟨0, interior_subset bSS⟩) bSS
    rwa [he'0] at h
  refine ⟨T, e', SimplicialComplex.cU2
    (hf.apx hinj hK) cLs bGQ,
    he', aGz, he'0, ?_, ?_, ?_⟩
  · intro x
    exact a5D ⟨x, hsource.symm ▸ x.property⟩
  · intro x
    exact e4o ⟨x, hsource.symm ▸ x.property⟩
  · intro L Q hQ hHL hHJ x hx
    have hQK : Q ⊆ K.space := hQ.trans hKs.symm.subset
    have hfL : EqOn f L Q := by
      intro y hy
      let z : frontier S := ⟨y, hQ hy⟩
      exact (hGf z).symm.trans ((hfix z (hHJ z hy)).trans (hHL z hy))
    have hgL : EqOn g L Q := (cHc.mono hQK).trans hfL
    have hcone := hg.acRa hg0 L hQK hgL
    exact (heg ⟨x, hsource.symm ▸ x.property⟩).trans (hcone hx)
end Homeomorph
end
section
open Set alF
namespace alF
theorem rMJ {r R : ℝ}
    (hr : r ≠ 0) (hR : R ≠ 0) (a b : ℝ) (x : (ℝ × ℝ) × ℝ) :
    aYr R a b (aYr r (-R) R x) =
      aYr r a b x := by
  simp only [i4u]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  field_simp [hr, hR]
  <;> ring
end alF
namespace OpenPartialHomeomorph
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem acQ3
    (H : OpenPartialHomeomorph E ((ℝ × ℝ) × ℝ))
    {r R a b : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R) (hab : a < b)
    (F : ((ℝ × ℝ) × ℝ) → E)
    (hF : F = H.symm ∘ aYr R a b)
    (hsource : F '' box R ⊆ H.source)
    (yI : ∀ x ∈ box R, H (F x) = aYr R a b x) :
    let G := F ∘ aYr r (-R) R
    G = H.symm ∘ aYr r a b ∧
      G '' box r = F '' ((Icc (-r) r ×ˢ Icc (-R) R) ×ˢ Icc (-r) r) ∧
      G '' box r = H.symm '' ((Icc (-r) r ×ˢ Icc a b) ×ˢ Icc (-r) r) ∧
      G '' box r ⊆ H.source ∧
      (Icc (-r) r ×ˢ Icc a b) ×ˢ Icc (-r) r ⊆ H.target ∧
      ∀ x ∈ box r, H (G x) = aYr r a b x := by
  let M := aYr r (-R) R
  let G := F ∘ M
  have rMK : M '' box r =
      (Icc (-r) r ×ˢ Icc (-R) R) ×ˢ Icc (-r) r :=
    (e4q hr (show -R < R by linarith)).2.1
  have dsp := (e4q hr hab).2.1
  have ahM : Icc (-r) r ⊆ Icc (-R) R := by
    intro x hx
    exact ⟨(neg_le_neg hrR).trans hx.1, hx.2.trans hrR⟩
  have hmap (x : (ℝ × ℝ) × ℝ) (hx : x ∈ box r) : M x ∈ box R := by
    have hm := rMK.subset (mem_image_of_mem M hx)
    exact ⟨⟨ahM hm.1.1, hm.1.2⟩, ahM hm.2⟩
  have caK : G '' box r ⊆ H.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact hsource ⟨M x, hmap x hx, rfl⟩
  have gLO (x : (ℝ × ℝ) × ℝ) (hx : x ∈ box r) :
      H (G x) = aYr r a b x := by
    change H (F (M x)) = _
    rw [yI (M x) (hmap x hx)]
    exact rMJ hr.ne' hR.ne' a b x
  have aQ4 : G = H.symm ∘ aYr r a b := by
    funext x
    change F (M x) = H.symm (aYr r a b x)
    rw [hF, Function.comp_apply]
    exact congrArg H.symm (rMJ hr.ne' hR.ne' a b x)
  have ac0E : G '' box r =
      F '' ((Icc (-r) r ×ˢ Icc (-R) R) ×ˢ Icc (-r) r) := by
    calc
      G '' box r = F '' (M '' box r) := (image_image F M (box r)).symm
      _ = _ := congrArg (F '' ·) rMK
  have ac0F : G '' box r =
      H.symm '' ((Icc (-r) r ×ˢ Icc a b) ×ˢ Icc (-r) r) := by
    rw [aQ4]
    calc
      (H.symm ∘ aYr r a b) '' box r =
          H.symm '' (aYr r a b '' box r) :=
        (image_image H.symm (aYr r a b) (box r)).symm
      _ = _ := congrArg (H.symm '' ·) dsp
  have htarget : (Icc (-r) r ×ˢ Icc a b) ×ˢ Icc (-r) r ⊆ H.target := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := dsp.symm.subset hy
    rw [← hxy, ← gLO x hx]
    exact H.map_source (caK (mem_image_of_mem G hx))
  exact ⟨aQ4, ac0E, ac0F, caK, htarget, gLO⟩
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace wZ
noncomputable def bNI (L : ℝ) : Fin 4 → (ℝ × ℝ) →ᴬ[ℝ] (ℝ × ℝ) :=
  let x := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let y := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let c := ContinuousAffineMap.const ℝ (ℝ × ℝ) L
  ![x.prod y, (c - y).prod x, (c - x).prod (c - y), y.prod (c - x)]
def bnF (L d : ℝ) : Fin 4 → Set (ℝ × ℝ) :=
  ![trapezoid L d, g0A L d, g0B L d, g0C L d]
theorem acZR (L : ℝ) (i : Fin 4) :
    Function.Injective (bNI L i) := by
  fin_cases i <;> intro p q hpq
  all_goals
    have h₁ := congrArg Prod.fst hpq
    have h₂ := congrArg Prod.snd hpq
    dsimp [bNI] at h₁ h₂
    exact Prod.ext (by linarith) (by linarith)
theorem i1v (L d : ℝ) (i : Fin 4) :
    bNI L i '' trapezoid L d = bnF L d i := by
  fin_cases i
  · change (fun p : ℝ × ℝ => (p.1, p.2)) '' trapezoid L d = trapezoid L d
    exact image_id _
  · ext p
    change p ∈ (fun q : ℝ × ℝ => (L - q.2, q.1)) '' trapezoid L d ↔
      p ∈ g0A L d
    constructor
    · rintro ⟨q, ⟨ht, hx⟩, rfl⟩
      change L - (L - q.2) ∈ Icc (-d) d ∧ q.1 ∈ Icc (L - (L - q.2)) (L - q.2)
      simpa only [sub_sub_cancel] using And.intro ht hx
    · rintro ⟨ht, hx⟩
      refine ⟨(p.2, L - p.1), ⟨ht, ?_⟩, Prod.ext ?_ rfl⟩
      · change p.2 ∈ Icc (L - p.1) (L - (L - p.1))
        simpa only [sub_sub_cancel] using hx
      · ring
  · ext p
    change p ∈ (fun q : ℝ × ℝ => (L - q.1, L - q.2)) '' trapezoid L d ↔
      p ∈ g0B L d
    constructor
    · rintro ⟨q, ⟨ht, hx⟩, rfl⟩
      change L - (L - q.2) ∈ Icc (-d) d ∧
        L - q.1 ∈ Icc (L - (L - q.2)) (L - q.2)
      refine ⟨by simpa only [sub_sub_cancel] using ht, ?_⟩
      constructor <;> linarith [hx.1, hx.2]
    · rintro ⟨ht, hx⟩
      refine ⟨(L - p.1, L - p.2), ⟨ht, ?_⟩, Prod.ext ?_ ?_⟩
      · change L - p.1 ∈ Icc (L - p.2) (L - (L - p.2))
        constructor <;> linarith [hx.1, hx.2]
      · ring
      · ring
  · ext p
    change p ∈ (fun q : ℝ × ℝ => (q.2, L - q.1)) '' trapezoid L d ↔
      p ∈ g0C L d
    constructor
    · rintro ⟨q, ⟨ht, hx⟩, rfl⟩
      change q.2 ∈ Icc (-d) d ∧ L - q.1 ∈ Icc q.2 (L - q.2)
      exact ⟨ht, by constructor <;> linarith [hx.1, hx.2]⟩
    · rintro ⟨ht, hx⟩
      refine ⟨(L - p.2, p.1), ⟨ht, ?_⟩, Prod.ext rfl ?_⟩
      · change L - p.2 ∈ Icc p.1 (L - p.1)
        constructor <;> linarith [hx.1, hx.2]
      · ring
theorem gai {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) :
    ∀ i : Fin 4, ∃ e : rectangle L d ≃ₜ bnF L d i,
      e.f8 ∧ ∀ p : rectangle L d,
        (e p : ℝ × ℝ) = bNI L i (aZk L p) := by
  obtain ⟨e₀, he₀, e5V⟩ := rIm hd oT
  obtain ⟨f, hf, aeh⟩ := he₀
  have hPL : fF (aZk L) (rectangle L d) :=
    hf.congr fun p hp => (aeh ⟨p, hp⟩).symm.trans (e5V ⟨p, hp⟩)
  intro i
  have alH := hPL.postcomp (bNI L i)
  have hinj : InjOn ((bNI L i) ∘ aZk L) (rectangle L d) := by
    intro p hp q hq he
    exact rMt oT hp hq ((acZR L i) he)
  have himage : ((bNI L i) ∘ aZk L) '' rectangle L d = bnF L d i := by
    rw [image_comp, i1w oT, i1v]
  have he := alH.akI hinj
  rw [himage] at he
  exact he
end wZ
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.bIv {d b : Set E}
    (hd : c8 (ℝ × ℝ) d b) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)),
      Function.Injective P ∧ P.vH ∧ P.boundary ℝ = b := by
  let T := Polygon.dh6 0
  let P := Polygon.cdG 0
  let C : Set (ℝ × ℝ) := convexHull ℝ (range T)
  have hT : AffineIndependent ℝ T := Polygon.gdE 0
  have hC : c8 (ℝ × ℝ) C (frontier C) :=
    T.dgr hT
  have hPb : P.boundary ℝ = frontier C :=
    Polygon.rIS 0
  have hPC : P.boundary ℝ ⊆ C := by
    rw [hPb]
    exact ((finite_range T).isCompact_convexHull ℝ).isClosed.frontier_subset
  obtain ⟨e, he, heb⟩ := hC.buh hd
  obtain ⟨f, hf, hef⟩ := he
  have hfi : InjOn f C := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  have himage : f '' P.boundary ℝ = b := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hPC hx⟩]
      exact (heb ⟨x, hPC hx⟩).mp (hPb.subset hx)
    · intro hy
      let x : C := e.symm ⟨y, hd.1 hy⟩
      have hex : e x = ⟨y, hd.1 hy⟩ := e.apply_symm_apply _
      have hx : (x : ℝ × ℝ) ∈ P.boundary ℝ := by
        rw [hPb]
        apply (heb x).mpr
        simpa only [hex] using hy
      refine ⟨x, hx, ?_⟩
      rw [← hef x, hex]
  obtain ⟨n, Q, hQi, hQe, hQb⟩ := P.brO
    (Polygon.rIT 0)
    (Polygon.rIU 0) hf hPC (hfi.mono hPC)
  exact ⟨n, Q, hQi, hQe, hQb.trans himage⟩
end Set
end
section
open Set Geometry
namespace aoI
theorem rI4 (p : ℝ × ℝ) : avx p ≤ 1 / 3 := by
  have h1 : avx p ≤ p.1 := min_le_left _ _
  have h2 : avx p ≤ p.2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : avx p ≤ 1 - p.1 - p.2 := (min_le_right _ _).trans (min_le_right _ _)
  linarith
theorem rI5 (p : ℝ × ℝ) :
    avx p = 1 / 3 ↔ p = (1 / 3, 1 / 3) := by
  constructor
  · intro h
    have h1 : avx p ≤ p.1 := min_le_left _ _
    have h2 : avx p ≤ p.2 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : avx p ≤ 1 - p.1 - p.2 := (min_le_right _ _).trans (min_le_right _ _)
    apply Prod.ext <;> change _ = (1 / 3 : ℝ) <;> linarith
  · rintro rfl
    norm_num [avx]
end aoI
namespace Set
open aoI
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.acpO {d b : Set E}
    (hd : c8 (ℝ × ℝ) d b) :
    ∃ r : E → ℝ, fF r d ∧
      (∀ x ∈ d, 0 ≤ r x ∧ (r x = 0 ↔ x ∈ b)) ∧
      ∃ p ∈ d \ b, r p = 1 / 3 ∧
        ∀ x ∈ d, r x ≤ 1 / 3 ∧ (r x = 1 / 3 ↔ x = p) := by
  classical
  obtain ⟨e, he, heb⟩ := hd.buh bNf
  obtain ⟨g, hg, heval⟩ := he
  have hmap : MapsTo g d base := by
    intro x hx
    rw [← heval ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  let r : E → ℝ := avx ∘ g
  have hr : fF r d := i35.comp hg hmap
  have hzero (x : E) (hx : x ∈ d) : r x = 0 ↔ x ∈ b := by
    have hb := heb ⟨x, hx⟩
    rw [heval, cVA] at hb
    exact hb.symm
  have hcenter : ((1 / 3, 1 / 3) : ℝ × ℝ) ∈ base :=
    (b76 _).mp (by norm_num [avx])
  let p : d := e.symm ⟨(1 / 3, 1 / 3), hcenter⟩
  have hp : r p = 1 / 3 := by
    change avx (g p) = 1 / 3
    rw [← heval p]
    change avx (e (e.symm ⟨(1 / 3, 1 / 3), hcenter⟩)) = 1 / 3
    rw [e.apply_symm_apply]
    norm_num [avx]
  refine ⟨r, hr, fun x hx => ⟨(b76 _).mpr (hmap hx), hzero x hx⟩,
    p, ⟨p.property, ?_⟩, hp, fun x hx => ⟨rI4 _, ?_⟩⟩
  · intro hb
    have hz := (hzero p p.property).mpr hb
    linarith
  · constructor
    · intro hxmax
      have f12 : g x = (1 / 3, 1 / 3) := (rI5 _).mp hxmax
      have heq : e ⟨x, hx⟩ = ⟨(1 / 3, 1 / 3), hcenter⟩ := by
        apply Subtype.ext
        rw [heval]
        exact f12
      have hxp : (⟨x, hx⟩ : d) = p := by
        apply e.injective
        exact heq.trans (e.apply_symm_apply _).symm
      exact congrArg Subtype.val hxp
    · rintro rfl
      exact hp
end Set
end
section
open Set Geometry
namespace Set
theorem kot {X : Type*} (U S : Bool × Bool → Set X)
    (hS : ∀ i, U (false, i.2) ∪ U (true, i.1) ⊆ S i)
    (hSi : Pairwise (fun i j => S i ∩ S j ⊆ U (false, i.2) ∪ U (true, i.1))) :
    (∀ i, S i ∩ (⋃ j, U j) = U (false, i.2) ∪ U (true, i.1)) ∧
      Pairwise (fun i j => S i ∩ S j ⊆ ⋃ j, U j) ∧
      (⋃ j, U j) ⊆ ⋃ i, S i := by
  have lW (i : Bool × Bool) : U (false, i.2) ∪ U (true, i.1) ⊆ ⋃ j, U j := by
    intro x hx
    exact hx.elim (fun h => mem_iUnion.mpr ⟨(false, i.2), h⟩)
      (fun h => mem_iUnion.mpr ⟨(true, i.1), h⟩)
  refine ⟨?_, fun i j hij => (hSi hij).trans (lW i), ?_⟩
  · intro i
    apply Subset.antisymm
    · rintro x ⟨hxi, hxU⟩
      obtain ⟨⟨k, l⟩, hxl⟩ := mem_iUnion.mp hxU
      cases k with
      | false =>
        by_cases hi : i = (false, l)
        · subst i
          exact Or.inl hxl
        · exact hSi hi ⟨hxi, hS (false, l) (Or.inl hxl)⟩
      | true =>
        by_cases hi : i = (l, false)
        · subst i
          exact Or.inr hxl
        · exact hSi hi ⟨hxi, hS (l, false) (Or.inr hxl)⟩
    · exact fun x hx => ⟨hS i hx, lW i hx⟩
  · intro x hx
    obtain ⟨⟨k, l⟩, hxl⟩ := mem_iUnion.mp hx
    cases k with
    | false => exact mem_iUnion.mpr ⟨(false, l), hS (false, l) (Or.inl hxl)⟩
    | true => exact mem_iUnion.mpr ⟨(l, false), hS (l, false) (Or.inr hxl)⟩
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem aboo
    (A D : Bool × Bool → Set E) (B T : Bool × Bool → Set F)
    {a b : E} {c d : F} (hab : a ≠ b) (hcd : c ≠ d)
    (hA : ∀ i, c8 ℝ (A i) {a, b})
    (hB : ∀ i, c8 ℝ (B i) {c, d})
    (hAi : Pairwise (fun i j => A i ∩ A j = {a, b}))
    (hBi : Pairwise (fun i j => B i ∩ B j = {c, d}))
    (hD : ∀ i, c8 (ℝ × ℝ) (D i) (A (false, i.2) ∪ A (true, i.1)))
    (hT : ∀ i, c8 (ℝ × ℝ) (T i) (B (false, i.2) ∪ B (true, i.1)))
    (hDi : Pairwise (fun i j => D i ∩ D j ⊆ A (false, i.2) ∪ A (true, i.1)))
    (hTi : Pairwise (fun i j => T i ∩ T j ⊆ B (false, i.2) ∪ B (true, i.1))) :
    ∃ H : (⋃ i, D i) ≃ₜ (⋃ i, T i), H.f8 ∧
      (∀ i (x : ⋃ i, D i), (x : E) ∈ D i ↔ (H x : F) ∈ T i) ∧
      (∀ i (x : ⋃ i, D i), (x : E) ∈ A i ↔ (H x : F) ∈ B i) ∧
      (∀ x : ⋃ i, D i, (H x : F) = c ↔ (x : E) = a) ∧
      (∀ x : ⋃ i, D i, (H x : F) = d ↔ (x : E) = b) := by
  obtain ⟨eYf, fN1, hAD⟩ := kot A D (fun i => (hD i).1) hDi
  obtain ⟨cKQ, bTd, hBT⟩ := kot B T (fun i => (hT i).1) hTi
  obtain ⟨e, he, kuS, hea, heb⟩ := acQg A B hA hB hab hcd hAi hBi
  have hmem (i : Bool × Bool) (x : ⋃ j, A j) :
      (x : E) ∈ A (false, i.2) ∪ A (true, i.1) ↔
        (e x : F) ∈ B (false, i.2) ∪ B (true, i.1) :=
    or_congr (kuS (false, i.2) x) (kuS (true, i.1) x)
  obtain ⟨H, hH, aas, aiE⟩ := c8.acQh
    D (fun i => A (false, i.2) ∪ A (true, i.1))
    T (fun i => B (false, i.2) ∪ B (true, i.1))
    hD hT eYf cKQ fN1 bTd hAD hBT e he hmem
  have r7 := H.aH0 e hAD hBT aas
  have hval (x : ⋃ j, A j) : (H ⟨x, hAD x.property⟩ : F) = e x :=
    congrArg Subtype.val (aas x)
  have m6J (i : Bool × Bool) (x : ⋃ j, D j) : (x : E) ∈ A i ↔ (H x : F) ∈ B i := by
    constructor
    · intro hxi
      have hxg : (x : E) ∈ ⋃ j, A j := mem_iUnion.mpr ⟨i, hxi⟩
      have hyi := (kuS i ⟨x, hxg⟩).mp hxi
      rwa [← hval] at hyi
    · intro hyi
      have hyg : (H x : F) ∈ ⋃ j, B j := mem_iUnion.mpr ⟨i, hyi⟩
      have hxg := (r7 x).mpr hyg
      apply (kuS i ⟨x, hxg⟩).mpr
      rwa [← hval]
  have haG : a ∈ ⋃ j, A j := mem_iUnion.mpr ⟨(false, false), (hA _).1 (by simp)⟩
  have hbG : b ∈ ⋃ j, A j := mem_iUnion.mpr ⟨(false, false), (hA _).1 (by simp)⟩
  have haH : (H ⟨a, hAD haG⟩ : F) = c :=
    (hval ⟨a, haG⟩).trans ((hea ⟨a, haG⟩).mpr rfl)
  have hbH : (H ⟨b, hAD hbG⟩ : F) = d :=
    (hval ⟨b, hbG⟩).trans ((heb ⟨b, hbG⟩).mpr rfl)
  refine ⟨H, hH, aiE, m6J, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      exact congrArg Subtype.val (H.injective (Subtype.ext (hx.trans haH.symm)))
    · intro hx
      have h : x = ⟨a, hAD haG⟩ := Subtype.ext hx
      simpa only [h] using haH
  · intro x
    constructor
    · intro hx
      exact congrArg Subtype.val (H.injective (Subtype.ext (hx.trans hbH.symm)))
    · intro hx
      have h : x = ⟨b, hAD hbG⟩ := Subtype.ext hx
      simpa only [h] using hbH
end Set
end
section
open Set Geometry
namespace Polygon
variable {E F ι : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
theorem mIF
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hPe : ∀ i, (P i).vH) (hPi : ∀ i, Function.Injective (P i))
    (hpair : Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)))
    {s₀ s₁ : Set E} (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁)
    (hsep : Disjoint s₀ s₁) (hcover : s₀ ∪ s₁ = ⋃ i, (P i).boundary ℝ) :
    ∃ I : Set ι,
      s₀ = ⋃ i : I, (P i).boundary ℝ ∧
      s₁ = ⋃ i : (Iᶜ : Set ι), (P i).boundary ℝ ∧
      Pairwise (fun i j : I => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)) ∧
      Pairwise (fun i j : (Iᶜ : Set ι) =>
        Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)) := by
  have hpre (i : ι) : IsPreconnected ((P i).boundary ℝ) := by
    obtain ⟨e⟩ := (P i).blL (hPe i) (hPi i)
    exact (isConnected_iff_connectedSpace.mpr
      (e.connectedSpace_iff.mpr inferInstance)).isPreconnected
  obtain ⟨I, _, _, h₀, h₁⟩ := njy hs₀ hs₁
    (fun i => (P i).boundary ℝ) hpre
    (fun i x hx => hcover.symm.subset (mem_iUnion.mpr ⟨i, hx⟩))
    (fun _ => by rw [hsep.inter_eq, inter_empty])
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · rw [← hcover, union_inter_cancel_left] at h₀
    exact h₀
  · rw [← hcover, union_inter_cancel_right] at h₁
    exact h₁
  · intro i j hij
    exact hpair (fun h => hij (Subtype.ext h))
  · intro i j hij
    exact hpair (fun h => hij (Subtype.ext h))
theorem rHf
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hPe : ∀ i, (P i).vH) (hPi : ∀ i, Function.Injective (P i))
    (hpair : Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)))
    {s : Set E} {t : Set F} (hcover : s = ⋃ i, (P i).boundary ℝ)
    (e : s ≃ₜ t) (he : e.f8) :
    ∃ (N : ι → ℕ) (Q : ∀ i, Polygon F (N i + 3)),
      (∀ i, Function.Injective (Q i) ∧ (Q i).vH) ∧
      t = ⋃ i, (Q i).boundary ℝ ∧
      Pairwise (fun i j => Disjoint ((Q i).boundary ℝ) ((Q j).boundary ℝ)) := by
  have hsrc : s = (∅ : Set E) ∪ ⋃ i, (P i).boundary ℝ := by
    simpa only [empty_union] using hcover
  have hp : Pairwise (fun i j =>
      (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ (∅ : Set E)) := by
    intro i j hij
    rw [(hpair hij).inter_eq]
  obtain ⟨f, N, Q, _, _, hQ, htarget, acLA⟩ :=
    njh n P hPe hPi hsrc hp e he
  refine ⟨N, Q, fun i => ⟨(hQ i).1, (hQ i).2.1⟩, ?_, ?_⟩
  · simpa only [image_empty, empty_union] using htarget
  · intro i j hij
    apply disjoint_iff_inter_eq_empty.mpr
    exact subset_empty_iff.mp (by simpa only [image_empty] using acLA hij)
theorem acLB
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hPe : ∀ i, (P i).vH) (hPi : ∀ i, Function.Injective (P i))
    (hpair : Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)))
    {b X : Set E} {Y : Set F} (hb : IsClosed b)
    (hsep : Disjoint b X) (hcover : b ∪ X = ⋃ i, (P i).boundary ℝ)
    (e : X ≃ₜ Y) (he : e.f8) :
    ∃ (I : Set ι) (N : I → ℕ) (Q : ∀ i, Polygon F (N i + 3)),
      (∀ i, Function.Injective (Q i) ∧ (Q i).vH) ∧
      Y = ⋃ i, (Q i).boundary ℝ ∧
      Pairwise (fun i j => Disjoint ((Q i).boundary ℝ) ((Q j).boundary ℝ)) := by
  have hcopy := he
  obtain ⟨_, ⟨K, hK, hKX, _⟩, _⟩ := hcopy
  have hX : IsClosed X := by
    rw [← hKX]
    exact (K.adC hK).isClosed
  obtain ⟨I, _, hIX, _, mIE⟩ := mIF
    n P hPe hPi hpair hb hX hsep hcover
  obtain ⟨N, Q, hQ, hY, b1I⟩ := rHf
    (fun i : (Iᶜ : Set ι) => n i) (fun i => P i)
    (fun i => hPe i) (fun i => hPi i) mIE hIX e he
  exact ⟨Iᶜ, N, Q, hQ, hY, b1I⟩
end Polygon
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acLy
    {S s s' b d : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    (hs : IsClosed s) (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (hinter : s ∩ s' ⊆ b) (hcap : d ∩ S = b)
    (N Ks Kb : SimplicialComplex ℝ E)
    (hN : N.faces.Finite) (hKs : Ks.faces.Finite) (blV : Ks.space = s)
    (hKb : Kb.faces.Finite) (e5O : Kb.space = b)
    (hB : S ∩ {x | A x = 0} = b ∪ N.space) (ayF : Disjoint b N.space)
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ b → (M.chart p : E) ∈ s)
    {g : E → ℝ} (hg : fF g M.collar)
    (hgN : ∀ x ∈ N.space, g x = 0) (hgR : ∀ x ∈ M.residual, g x = 0)
    (v : E) (hv : A.linear v = 1) :
    ∃ TX TY : Set E, TX ⊆ M.collar ∧ TY ⊆ M.collar ∧ TX ⊆ s ∧ TY ⊆ s ∧
      M.collar ∩ s = TX ∪ TY ∧ Disjoint TX TY ∧ Disjoint d TX ∧
      (∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
          p.2 ∈ Icc 0 (M.upper p.1)},
        (M.chart p : E) ∈ TX ↔ (p : E × ℝ).1 ∈ N.space ∩ s) ∧
      (∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
          p.2 ∈ Icc 0 (M.upper p.1)},
        (M.chart p : E) ∈ TY ↔ (p : E × ℝ).1 ∈ b) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ H : E ≃ₜ E,
        (∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
          fF (H : E → E) L.space) →
        (∀ x : E, H x = x + (t * g x) • v) →
        ∃ F : (TX ∪ (M.residual ∩ s) : Set E) ≃ₜ
            ((H '' TX) ∪ (M.residual ∩ s) : Set E), F.f8 ∧
          (∀ x : (TX ∪ (M.residual ∩ s) : Set E), A (F x) = A x) ∧
          (∀ x : (M.residual ∩ s : Set E), (F ⟨x, Or.inr x.property⟩ : E) = x) ∧
          (∀ x : (TX ∪ (M.residual ∩ s) : Set E),
            (x : E) ∈ TX ↔ (F x : E) ∈ H '' TX) ∧
          ∀ x : (TX ∪ (M.residual ∩ s) : Set E),
            (x : E) ∈ M.residual ∩ s ↔ (F x : E) ∈ M.residual ∩ s := by
  classical
  let X := N.space ∩ s
  have hXB : X ⊆ S ∩ {x | A x = 0} :=
    inter_subset_left.trans (subset_union_right.trans hB.symm.subset)
  have hbB : b ⊆ S ∩ {x | A x = 0} := subset_union_left.trans hB.symm.subset
  obtain ⟨KX, hKX, c6g⟩ := N.a2f Ks hN hKs
  rw [blV] at c6g
  obtain ⟨TX, hTX, C, hC, aMK, hCX⟩ :=
    M.bG9.gZ0 M.anr
      (fun x hx => (M.bzr x hx).2) hXB KX hKX c6g
  obtain ⟨TY, hTY, _, _, _, hCY⟩ :=
    M.bG9.gZ0 M.anr
      (fun x hx => (M.bzr x hx).2) hbB Kb hKb e5O
  obtain ⟨hXs, hYs, hsplit, hdisj, dNM⟩ :=
    M.acLz hs hs' hunion hinter hB ayF hcap
      aeG hTX hTY hCX hCY
  have b0Q : ∀ p, A (C p) = (p : E × ℝ).2 := by
    intro p
    rw [aMK]
    exact M.height _
  have dAM : ∀ p, (C p : E) ∈ M.residual ↔
      (p : E × ℝ).2 = M.upper (p : E × ℝ).1 := by
    intro p
    rw [aMK]
    exact M.avx_contact _
  have hcopy := hC.symm
  obtain ⟨_, ⟨KT, hKT, ge2, _⟩, _⟩ := hcopy
  have hgT : fF g TX :=
    ge2 ▸ hg.restrict KT hKT (ge2.subset.trans hTX)
  have cFp (p : {p : E × ℝ | p.1 ∈ X ∧ p.2 ∈ Icc 0 (M.upper p.1)})
      (hp : (p : E × ℝ).2 = 0) : g (C p) = 0 := by
    rw [aMK, M.bottom _ hp]
    exact hgN _ p.property.1.1
  obtain ⟨δ, hδ, aae⟩ := hC.rG0
    (fun x hx => (M.bzr x (hXB hx)).1) A b0Q dAM hgT
    cFp (fun p hp => hgR _ ((dAM p).mpr hp)) v hv
  refine ⟨TX, TY, hTX, hTY, hXs, hYs, hsplit, hdisj, dNM, hCX, hCY,
    δ, hδ, fun t ht H ahv oA => ?_⟩
  obtain ⟨D, hD, axY, aUU, c0j⟩ := aae t ht H
    (ge2 ▸ ahv KT hKT) (fun x _ => oA x)
  have coT (x : E) (hx : x ∈ M.residual) : H x = x := by
    rw [oA, hgR x hx, mul_zero, zero_smul, add_zero]
  have iQ3 : H '' M.residual = M.residual := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      rwa [coT y hy]
    · exact fun x hx => ⟨x, hx, coT x hx⟩
  have i3X : ∀ p : {p : E × ℝ | p.1 ∈ X ∧ p.2 ∈ Icc 0 (M.upper p.1)},
      (C p : E) ∈ M.residual ∩ s ↔ (p : E × ℝ).2 = M.upper (p : E × ℝ).1 := by
    intro p
    exact ⟨fun hp => (dAM p).mp hp.1,
      fun hp => ⟨(dAM p).mpr hp, hXs (C p).property⟩⟩
  have njm : ∀ p : {p : E × ℝ | p.1 ∈ X ∧ p.2 ∈ Icc 0 (M.upper p.1)},
      (D p : E) ∈ M.residual ∩ s ↔ (p : E × ℝ).2 = M.upper (p : E × ℝ).1 := by
    intro p
    constructor
    · exact fun hp => (c0j p).mp (iQ3.symm.subset hp.1)
    · intro hp
      rw [aUU p (Or.inr hp)]
      exact (i3X p).mpr hp
  obtain ⟨JR, hJR, i3Y⟩ := M.b3I.a2f Ks
    M.cpW hKs
  rw [M.cpX, blV] at i3Y
  obtain ⟨F, hF, hFA, hFR, _, hFT, e5H⟩ :=
    hC.niX
      (q := {p : E × ℝ | p.2 = M.upper p.1}) hD i3X njm
      (fun p hp => (aUU p (Or.inr hp)).symm) JR hJR i3Y A
      (fun p => (axY p).trans (b0Q p).symm)
  exact ⟨F, hF, hFA, hFR, hFT, e5H⟩
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acJ8
    {S s s' d b N : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    (hs : IsClosed s) (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (hinter : s ∩ s' ⊆ b) (hbs : b ⊆ s) (hbd : b ⊆ d)
    (aiW : d ⊆ {x | A x = 0})
    (adi : S ∩ {x | A x = 0} = b ∪ N)
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ b → (M.chart p : E) ∈ s)
    (Ks : SimplicialComplex ℝ E) (hKs : Ks.faces.Finite) (blV : Ks.space = s)
    {g : E → ℝ} (hg : fF g M.collar)
    (hgN : ∀ x ∈ N, g x = 0) (hgq : g q = 0)
    (hgR : ∀ x ∈ M.residual, g x = 0)
    (cDv : ∀ x ∈ d, g x ≤ 2)
    (geX : ∀ x ∈ d, g x = 2 → x ∈ b)
    (i2H : ∀ x ∈ d, 0 < g x → x ∈ closure (d ∩ {y | g y < g x}))
    (ksm : ∀ x ∈ d, g x < 2 → x ∈ closure (d ∩ {y | g x < g y}))
    (v : E) (hv : A.linear v = 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, 0 < t → |t| < κ → ∀ H : E ≃ₜ E,
      (∀ J : SimplicialComplex ℝ E, J.faces.Finite →
        fF (H : E → E) J.space) →
      (∀ x : E, H x = x + (t * g x) • v) →
      (∀ x ∈ s, A x ≤ A (H x)) →
      (∀ x ∈ s, A x < 0 → H x = x) →
      (∀ x ∈ S, A x ∈ Ioo (0 : ℝ) β →
        x ∈ closure (S ∩ {y | A y < A x}) ∧
          x ∈ closure (S ∩ {y | A x < A y})) →
      ∀ x ∈ H '' (s ∪ d), A x ∈ Ioo (0 : ℝ) β →
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
          x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y}) := by
  have hsS : s ⊆ S := subset_union_left.trans hunion.subset
  have aDA : b ⊆ {x | A x = 0} := hbd.trans aiW
  obtain ⟨C, hC, aMK, hCA, ni8⟩ := M.rGC
    hs hs' hunion hinter hbs aDA aeG Ks hKs blV
  let B := s ∩ {x | A x = 0}
  have hB : B ⊆ S ∩ {x | A x = 0} := fun _ hx => ⟨hsS hx.1, hx.2⟩
  have j4 (x : E) (hx : x ∈ B) : 0 ≤ M.upper x :=
    (M.bzr x (hB hx)).1
  have hCb (p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (M.upper p.1)})
      (hp : (p : E × ℝ).2 = 0) : (C p : E) = (p : E × ℝ).1 := by
    rw [aMK]
    exact M.bottom _ hp
  obtain ⟨_, ⟨J, hJ, hJs, _⟩, _⟩ := hC.symm
  have hgC : fF g (M.collar ∩ s) := by
    rw [← hJs]
    exact hg.restrict J hJ (hJs.subset.trans inter_subset_left)
  have acJ9 (p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (M.upper p.1)})
      (hp : (p : E × ℝ).2 = M.upper (p : E × ℝ).1) : g (C p) = 0 :=
    hgR _ ((ni8 p).mpr hp).1
  obtain ⟨δ, hδ, aae⟩ := hC.rGD
    j4 A hCA hgC (fun p hp => congrArg g (hCb p hp)) acJ9 v hv
  obtain ⟨η, hη, hstrict⟩ := M.acKa hg v hv
  refine ⟨min δ η, lt_min hδ hη, fun t ht htκ H ahv oA aD3 hneg hsource => ?_⟩
  have htδ : |t| < δ := htκ.trans_le (min_le_left _ _)
  have htη : |t| < η := htκ.trans_le (min_le_right _ _)
  have hHT : fF (H : E → E) (M.collar ∩ s) := by
    rw [← hJs]
    exact ahv J hJ
  obtain ⟨D, _, hDA, ni9, bkJ⟩ := aae t htδ H hHT (fun x _ => oA x)
  have hfix (x : E) (hx : x ∈ M.residual) : H x = x := by
    rw [oA, hgR x hx, mul_zero, zero_smul, add_zero]
  have rGE (p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (M.upper p.1)})
      (hp : 0 < (p : E × ℝ).2) : t * g (p : E × ℝ).1 < A (H (C p)) := by
    rw [aMK]
    exact (hstrict t htη H (fun x _ => oA x) ⟨p, hB p.property.1, p.property.2⟩).2 hp
  have e5K (x : E) (hx : x ∈ d) : A (H x) = t * g x := by
    rw [oA, add_comm x]
    change A ((t * g x) • v +ᵥ x) = t * g x
    rw [A.map_vadd, map_smul, hv]
    change t * g x * 1 + A x = t * g x
    rw [aiW hx, mul_one, add_zero]
  have acR (p : {p : E × ℝ | p.1 ∈ B ∧
      p.2 ∈ Icc (t * g p.1) (M.upper p.1)})
      (hp : (p : E × ℝ).2 = t * g (p : E × ℝ).1)
      (hpos : 0 < A (D p)) : (D p : E) ∈ H '' d := by
    obtain ⟨z, cbq, aB0, _⟩ := bkJ p
    have hz0 : (z : E × ℝ).2 = 0 := by
      apply le_antisymm _ z.property.2.1
      by_contra hn
      have hlt := rGE z (lt_of_not_ge hn)
      rw [cbq, ← aB0, hDA p, hp] at hlt
      exact (lt_irrefl _ hlt).elim
    have cRw : 0 < g (p : E × ℝ).1 := by
      rw [hDA p, hp] at hpos
      exact (mul_pos_iff_of_pos_left ht).mp hpos
    have hpb : (p : E × ℝ).1 ∈ b := by
      rcases adi.subset (hB p.property.1) with h | h
      · exact h
      · exact (cRw.ne' (hgN _ h)).elim
    refine ⟨(p : E × ℝ).1, hbd hpb, ?_⟩
    rw [aB0, hCb z hz0, cbq]
  have lW (x : E) (hxb : x ∈ b) (cRw : 0 < g x) :
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (t * g p.1) (M.upper p.1)},
        (D p : E) = H x ∧ (p : E × ℝ).2 < M.upper (p : E × ℝ).1 := by
    have hxB : x ∈ B := ⟨hbs hxb, aDA hxb⟩
    let z₀ : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (M.upper p.1)} :=
      ⟨(x, 0), hxB, le_rfl, j4 x hxB⟩
    have bWl : (C z₀ : E) = x := hCb z₀ rfl
    have hxT : x ∈ M.collar ∩ s := bWl ▸ (C z₀).property
    let p := D.symm ⟨H x, mem_image_of_mem H hxT⟩
    have hp : (D p : E) = H x := congrArg Subtype.val (D.apply_symm_apply _)
    obtain ⟨z, cbq, aB0, _⟩ := bkJ p
    have hCz : (C z : E) = x := H.injective (aB0.symm.trans hp)
    have hz0 : (z : E × ℝ).2 = 0 :=
      (hCA z).symm.trans ((congrArg A hCz).trans (aDA hxb))
    have hbase : (p : E × ℝ).1 = x :=
      cbq.symm.trans ((hCb z hz0).symm.trans hCz)
    have hxq : x ≠ q := by
      intro heq
      exact cRw.ne' ((congrArg g heq).trans hgq)
    have d8r : 0 < M.upper x := M.bVb x (hB hxB) hxq
    let kub : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (M.upper p.1)} :=
      ⟨(x, M.upper x), hxB, d8r.le, le_rfl⟩
    have o8 : t * g x < M.upper x := by
      have h := rGE kub d8r
      rw [hfix (C kub) ((ni8 kub).mpr rfl).1, hCA kub] at h
      exact h
    refine ⟨p, hp, ?_⟩
    rw [← hDA p, hp, e5K x (hbd hxb), hbase]
    exact o8
  have htarget : H '' (M.collar ∩ s) ⊆ H '' (s ∪ d) :=
    image_mono (inter_subset_right.trans subset_union_left)
  have hcap := H.acKb
    (s := s) (d := d) (b := b) (B := B) (T := H '' (M.collar ∩ s))
    (lower := fun x => t * g x) (upper := M.upper) A g ht e5K
    cDv geX i2H ksm D hDA htarget lW
  exact M.acKc
    (B := B) (lower := fun x => t * g x) (upper := M.upper) hs' hunion
    (hinter.trans aDA) H aD3 hneg hfix D hDA
    (fun p hp => by rw [ni9 p hp]; exact (ni8 _).mpr rfl)
    acR hsource (fun x hx hxA => hcap x hx hxA.1)
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acKT
    {S s s' b d : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    (hs : IsClosed s) (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (hinter : s ∩ s' ⊆ b) (hqs : q ∈ s)
    (hcap : d ∩ S = b) (hbd : b ⊆ d) (hd : d ⊆ {x | A x = 0})
    (N Ks Kd Kb : SimplicialComplex ℝ E)
    (hN : N.faces.Finite) (hKs : Ks.faces.Finite) (blV : Ks.space = s)
    (hKd : Kd.faces.Finite) (dvK : Kd.space = d)
    (hKb : Kb.faces.Finite) (e5O : Kb.space = b)
    (hB : S ∩ {x | A x = 0} = b ∪ N.space) (hdN : d ∩ N.space ⊆ {q})
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ b → (M.chart p : E) ∈ s)
    {g : E → ℝ} (hg : fF g M.collar)
    (hgN : ∀ x ∈ N.space, g x = 0) (hgq : g q = 0)
    (hgR : ∀ x ∈ M.residual, g x = 0)
    (v : E) (hv : A.linear v = 1) {ε : ℝ} (hε : 0 < ε)
    (H : Icc (-ε) ε → E ≃ₜ E)
    (ahv : ∀ (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E), L.faces.Finite →
      fF (H t : E → E) L.space)
    (oA : ∀ (t : Icc (-ε) ε) (x : E), H t x = x + ((t : ℝ) * g x) • v)
    (hall : ∀ t : Icc (-ε) ε, 0 < (t : ℝ) →
      (∀ x, A x ≤ A (H t x)) ∧
      (∀ x ∈ s, A x < 0 → H t x = x) ∧
      (∀ x, β ≤ A x → H t x = x) ∧
      ((H t '' (s ∪ d)) ∩ {x | A x = 0} = (N.space ∩ s) ∪ {q})) :
    ∃ t : Icc (-ε) ε, 0 < (t : ℝ) ∧
      Nonempty (aml (H t '' (s ∪ d)) A q β) ∧
      ∃ TX TY : Set E, TX ⊆ M.collar ∧ TY ⊆ M.collar ∧ TX ⊆ s ∧ TY ⊆ s ∧
        M.collar ∩ s = TX ∪ TY ∧
        (∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
            p.2 ∈ Icc 0 (M.upper p.1)},
          (M.chart p : E) ∈ TX ↔ (p : E × ℝ).1 ∈ (N.space ∩ s) ∪ {q}) ∧
        (∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
            p.2 ∈ Icc 0 (M.upper p.1)},
          (M.chart p : E) ∈ TY ↔ (p : E × ℝ).1 ∈ b) ∧
        ∃ F : (TX ∪ (M.residual ∩ s) : Set E) ≃ₜ
            ((H t '' TX) ∪ (M.residual ∩ s) : Set E), F.f8 ∧
          (∀ x : (TX ∪ (M.residual ∩ s) : Set E), A (F x) = A x) ∧
          (∀ x : (M.residual ∩ s : Set E), (F ⟨x, Or.inr x.property⟩ : E) = x) ∧
          (∀ x : (TX ∪ (M.residual ∩ s) : Set E),
            (x : E) ∈ TX ↔ (F x : E) ∈ H t '' TX) ∧
          ∀ x : (TX ∪ (M.residual ∩ s) : Set E),
            (x : E) ∈ M.residual ∩ s ↔ (F x : E) ∈ M.residual ∩ s := by
  classical
  let X : Set E := (N.space ∩ s) ∪ {q}
  have hsS : s ⊆ S := subset_union_left.trans hunion.subset
  have hbB : b ⊆ S ∩ {x | A x = 0} := subset_union_left.trans hB.symm.subset
  have hkB : N.space ⊆ S ∩ {x | A x = 0} := subset_union_right.trans hB.symm.subset
  have hXB : X ⊆ S ∩ {x | A x = 0} := by
    rintro x (hx | hx)
    · exact hkB hx.1
    · exact (mem_singleton_iff.mp hx).symm ▸ And.intro M.cWE M.cpV
  have hqX : q ∈ X := Or.inr rfl
  obtain ⟨J₀, hJ₀, dgJ⟩ := N.a2f Ks hN hKs
  rw [blV] at dgJ
  obtain ⟨Jq, hJq, nji, _⟩ := SimplicialComplex.dtt
    (fun _ : Unit => ({q} : Finset E)) (fun _ => affineIndependent_of_subsingleton ℝ _)
  have njj : Jq.space = {q} := by simpa using nji
  obtain ⟨KX, hKX, c6g⟩ := J₀.a8k Jq hJ₀ hJq
  rw [dgJ, njj] at c6g
  obtain ⟨TX, hTX, C, hC, aMK, hCX⟩ :=
    M.bG9.gZ0 M.anr
      (fun x hx => (M.bzr x hx).2) hXB KX hKX c6g
  obtain ⟨TY, hTY, CY, hCY, _, njk⟩ :=
    M.bG9.gZ0 M.anr
      (fun x hx => (M.bzr x hx).2) hbB Kb hKb e5O
  have hcopy := hCY.symm
  obtain ⟨_, ⟨KY, hKY, njl, _⟩, _⟩ := hcopy
  have ayF : b ∩ N.space ⊆ {q} := fun _ hx => hdN ⟨hbd hx.1, hx.2⟩
  obtain ⟨hXs, hYs, hsplit, _, _, kS⟩ := M.acKx
    hs hs' hunion hinter hB ayF hqs hcap aeG hTX hTY hCX njk
  have i3W : TY ∩ {x | A x = 0} ⊆ d :=
    (M.rGZ hTY (fun p hp => (njk p).mp hp)).trans hbd
  have b0Q : ∀ p, A (C p) = (p : E × ℝ).2 := by
    intro p
    rw [aMK]
    exact M.height _
  have dAM : ∀ p, (C p : E) ∈ M.residual ↔
      (p : E × ℝ).2 = M.upper (p : E × ℝ).1 := by
    intro p
    rw [aMK]
    exact M.avx_contact _
  have cVf := hC.symm
  obtain ⟨_, ⟨KT, hKT, ge2, _⟩, _⟩ := cVf
  have hgT : fF g TX :=
    ge2 ▸ hg.restrict KT hKT (ge2.subset.trans hTX)
  have cFp (p : {p : E × ℝ | p.1 ∈ X ∧ p.2 ∈ Icc 0 (M.upper p.1)})
      (hp : (p : E × ℝ).2 = 0) : g (C p) = 0 := by
    rw [aMK, M.bottom _ hp]
    rcases p.property.1 with hx | hx
    · exact hgN _ hx.1
    · exact (mem_singleton_iff.mp hx).symm ▸ hgq
  obtain ⟨δ, hδ, aae⟩ := hC.rG0
    (fun x hx => (M.bzr x (hXB hx)).1) A b0Q dAM hgT
    cFp (fun p hp => hgR _ ((dAM p).mpr hp)) v hv
  let r := min ε δ / 2
  have hr : 0 < r := half_pos (lt_min hε hδ)
  have hrε : r < ε := (half_lt_self (lt_min hε hδ)).trans_le (min_le_left _ _)
  have hrδ : r < δ := (half_lt_self (lt_min hε hδ)).trans_le (min_le_right _ _)
  let t : Icc (-ε) ε := ⟨r, by constructor <;> linarith⟩
  have ht : 0 < (t : ℝ) := hr
  have habs : |(t : ℝ)| < δ := by rw [abs_of_pos ht]; exact hrδ
  have hHt : fF (H t : E → E) TX := ge2 ▸ ahv t KT hKT
  obtain ⟨D, hD, axY, aUU, c0j⟩ := aae t habs (H t) hHt
    (fun x _ => oA t x)
  obtain ⟨aD3, hneg, tW, gZ5⟩ := hall t ht
  have coT (x : E) (hx : x ∈ M.residual) : H t x = x := by
    rw [oA, hgR x hx, mul_zero, zero_smul, add_zero]
  have gZ9 : (H t '' d) ∩ {x | A x = 0} ⊆ {q} := by
    rintro y ⟨⟨x, hx, hxy⟩, hyzero⟩
    have hyX : y ∈ X := gZ5.subset ⟨⟨x, Or.inr hx, hxy⟩, hyzero⟩
    have hgy : g y = 0 := by
      rcases hyX with hy | hy
      · exact hgN y hy.1
      · exact (mem_singleton_iff.mp hy).symm ▸ hgq
    have acKU : H t y = y := by rw [oA, hgy, mul_zero, zero_smul, add_zero]
    have hxy' : x = y := (H t).injective (hxy.trans acKU.symm)
    rcases hyX with hy | hy
    · exact hdN ⟨hxy' ▸ hx, hy.1⟩
    · exact hy
  have cmf := M.acKV hsS hsplit hd kS i3W
    (H t) aD3 hneg tW coT gZ9 (ahv t) gZ5 hXB hqX
    Ks Kd KY KX hKs blV hKd dvK hKY njl hKX c6g D hD axY
    (fun p hp => (aUU p (Or.inl hp)).trans ((aMK p).trans (M.bottom _ hp))) c0j
  have iQ3 : H t '' M.residual = M.residual := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      rwa [coT y hy]
    · exact fun x hx => ⟨x, hx, coT x hx⟩
  have i3X : ∀ p : {p : E × ℝ | p.1 ∈ X ∧ p.2 ∈ Icc 0 (M.upper p.1)},
      (C p : E) ∈ M.residual ∩ s ↔ (p : E × ℝ).2 = M.upper (p : E × ℝ).1 := by
    intro p
    exact ⟨fun hp => (dAM p).mp hp.1,
      fun hp => ⟨(dAM p).mpr hp, hXs (C p).property⟩⟩
  have njm : ∀ p : {p : E × ℝ | p.1 ∈ X ∧ p.2 ∈ Icc 0 (M.upper p.1)},
      (D p : E) ∈ M.residual ∩ s ↔ (p : E × ℝ).2 = M.upper (p : E × ℝ).1 := by
    intro p
    constructor
    · exact fun hp => (c0j p).mp (iQ3.symm.subset hp.1)
    · intro hp
      rw [aUU p (Or.inr hp)]
      exact (i3X p).mpr hp
  obtain ⟨JR, hJR, i3Y⟩ := M.b3I.a2f Ks
    M.cpW hKs
  rw [M.cpX, blV] at i3Y
  obtain ⟨F, hF, hFA, hFR, _, hFT, e5H⟩ :=
    hC.niX
      (q := {p : E × ℝ | p.2 = M.upper p.1}) hD i3X njm
      (fun p hp => (aUU p (Or.inr hp)).symm) JR hJR i3Y A
      (fun p => (axY p).trans (b0Q p).symm)
  exact ⟨t, ht, cmf, TX, TY, hTX, hTY, hXs, hYs, hsplit,
    hCX, njk, F, hF, hFA, hFR, hFT, e5H⟩
theorem aml.rG1
    {S s s' b d : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    (hs : IsClosed s) (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (hinter : s ∩ s' ⊆ b) (hqs : q ∈ s)
    (hcap : d ∩ S = b) (hbd : b ⊆ d) (hd : d ⊆ {x | A x = 0})
    (N Ks Kd Kb : SimplicialComplex ℝ E)
    (hN : N.faces.Finite) (hKs : Ks.faces.Finite) (blV : Ks.space = s)
    (hKd : Kd.faces.Finite) (dvK : Kd.space = d)
    (hKb : Kb.faces.Finite) (e5O : Kb.space = b)
    (hB : S ∩ {x | A x = 0} = b ∪ N.space) (hdN : d ∩ N.space ⊆ {q})
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ b → (M.chart p : E) ∈ s)
    {g : E → ℝ} (hg : fF g M.collar)
    (hgN : ∀ x ∈ N.space, g x = 0) (hgq : g q = 0)
    (hgR : ∀ x ∈ M.residual, g x = 0)
    (v : E) (hv : A.linear v = 1) {ε : ℝ} (hε : 0 < ε)
    (H : Icc (-ε) ε → E ≃ₜ E)
    (ahv : ∀ (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E), L.faces.Finite →
      fF (H t : E → E) L.space)
    (oA : ∀ (t : Icc (-ε) ε) (x : E), H t x = x + ((t : ℝ) * g x) • v)
    (hall : ∀ t : Icc (-ε) ε, 0 < (t : ℝ) →
      (∀ x, A x ≤ A (H t x)) ∧
      (∀ x ∈ s, A x < 0 → H t x = x) ∧
      (∀ x, β ≤ A x → H t x = x) ∧
      ((H t '' (s ∪ d)) ∩ {x | A x = 0} = (N.space ∩ s) ∪ {q})) :
    ∃ t : Icc (-ε) ε, 0 < (t : ℝ) ∧
      Nonempty (aml (H t '' (s ∪ d)) A q β) := by
  obtain ⟨t, ht, cmf, _⟩ := M.acKT
    hs hs' hunion hinter hqs hcap hbd hd N Ks Kd Kb hN hKs blV hKd dvK hKb e5O
    hB hdN aeG hg hgN hgq hgR v hv hε H ahv oA hall
  exact ⟨t, ht, cmf⟩
end Geometry
end
section
open Set Geometry alF
namespace Geometry
variable {E ι : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Finite ι]
theorem acKO
    (R : ι → ℝ) (hR : ∀ i, 0 < R i) (F : ι → ((ℝ × ℝ) × ℝ) → E)
    (hF : ∀ i, fF (F i) (box (R i)))
    (hinj : ∀ i, InjOn (F i) (box (R i)))
    (A : E → ℝ) (c : ℝ)
    (ju : ∀ i x, x ∈ box (R i) → A (F i x) = c + x.1.1)
    {S : Set E} (adH : ∀ i x, x ∈ box (R i) → (F i x ∈ S ↔ x.2 = 0))
    (f : ι → Bool → ((ℝ × ℝ) × ℝ) → E)
    (ahi : ∀ i j t z, t ∈ Icc (-R i) (R i) → z ∈ Icc (-R i) (R i) →
      F i ((t, if j then R i else -R i), z) = f i j ((t, 0), z))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (G : ι → ((ℝ × ℝ) × ℝ) → E),
      r ∈ Ioo 0 ε ∧ (∀ i, r < R i) ∧
      ∀ i,
        G i = F i ∘ aYr r (-R i) (R i) ∧
        fF (G i) (box r) ∧ InjOn (G i) (box r) ∧
        G i '' box r = F i '' ((Icc (-r) r ×ˢ Icc (-R i) (R i)) ×ˢ Icc (-r) r) ∧
        G i '' box r ⊆ F i '' box (R i) ∧
        c8 ((ℝ × ℝ) × ℝ) (G i '' box r) (G i '' cpZ r) ∧
        (∀ x ∈ box r, A (G i x) = c + x.1.1) ∧
        (∀ x ∈ box r, G i x ∈ S ↔ x.2 = 0) ∧
        ∀ j t z, t ∈ Icc (-r) r → z ∈ Icc (-r) r →
          G i ((t, if j then r else -r), z) = f i j ((t, 0), z) := by
  classical
  obtain ⟨r, hr, cQ⟩ :=
    (Set.toFinite (univ : Set ι)).eit R hε
  have hrR (i : ι) : r < R i := cQ i (mem_univ i) (hR i)
  have ahM (i : ι) : Icc (-r) r ⊆ Icc (-R i) (R i) := by
    intro x hx
    exact ⟨(neg_le_neg (hrR i).le).trans hx.1, hx.2.trans (hrR i).le⟩
  let N (i : ι) := aYr r (-R i) (R i)
  let G (i : ι) : ((ℝ × ℝ) × ℝ) → E := F i ∘ N i
  have aFO (i : ι) :
      (Icc (-r) r ×ˢ Icc (-R i) (R i)) ×ˢ Icc (-r) r ⊆ box (R i) := by
    intro x hx
    exact ⟨⟨ahM i hx.1.1, hx.1.2⟩, ahM i hx.2⟩
  have aDX (i : ι) :=
    e4q hr.1 (show -R i < R i by linarith [hR i])
  have hmap (i : ι) : MapsTo (N i) (box r) (box (R i)) := by
    intro x hx
    exact aFO i ((aDX i).2.1.subset (mem_image_of_mem _ hx))
  have hcopy := ei1 hr.1
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have hN (i : ι) : fF (N i) (box r) :=
    ⟨K, hK, hKs, K.wY (N i)⟩
  refine ⟨r, G, hr, hrR, ?_⟩
  intro i
  have hGi : fF (G i) (box r) := (hF i).comp (hN i) (hmap i)
  have bqU : InjOn (G i) (box r) := by
    intro x hx y hy hxy
    exact (aDX i).1 ((hinj i) (hmap i hx) (hmap i hy) hxy)
  have a15 : G i '' box r =
      F i '' ((Icc (-r) r ×ˢ Icc (-R i) (R i)) ×ˢ Icc (-r) r) := by
    change (F i ∘ N i) '' box r = _
    calc
      (F i ∘ N i) '' box r = F i '' (N i '' box r) :=
        (image_image (F i) (N i) (box r)).symm
      _ = _ := congrArg (F i '' ·) (aDX i).2.1
  refine ⟨rfl, hGi, bqU, a15, ?_, (ei1 hr.1).image hGi bqU,
    ?_, ?_, ?_⟩
  · rw [a15]
    exact image_mono (aFO i)
  · intro x hx
    exact ju i (N i x) (hmap i hx)
  · intro x hx
    exact adH i (N i x) (hmap i hx)
  · intro j t z ht hz
    cases j
    · change F i (N i ((t, -r), z)) = f i false ((t, 0), z)
      rw [(aDX i).2.2.1]
      exact ahi i false t z (ahM i ht) (ahM i hz)
    · change F i (N i ((t, r), z)) = f i true ((t, 0), z)
      rw [(aDX i).2.2.2]
      exact ahi i true t z (ahM i ht) (ahM i hz)
end Geometry
end
section
open Set alF
namespace Geometry
theorem acKt
    {E ι : Type*} (next : ι → ι) (F f : ι → ((ℝ × ℝ) × ℝ) → E)
    {r : ℝ} (hr : 0 < r) (hinj : ∀ i, InjOn (F i) (box r))
    (ahi : ∀ i (j : Bool) u z, u ∈ Icc (-r) r → z ∈ Icc (-r) r →
      F i ((u, if j then r else -r), z) = f (if j then next i else i) ((u, 0), z))
    (kS : ∀ i, (F i '' box r) ∩ (F (next i) '' box r) =
      f (next i) '' ((Icc (-r) r ×ˢ {0}) ×ˢ Icc (-r) r))
    (hdisjoint : ∀ i j, i ≠ j → next i ≠ j → next j ≠ i →
      Disjoint (F i '' box r) (F j '' box r))
    (i j : ι) {x y : (ℝ × ℝ) × ℝ} (hx : x ∈ box r) (hy : y ∈ box r) :
    F i x = F j y ↔
      (F i ((0, x.1.2), 0), (x.1.1, x.2)) =
        (F j ((0, y.1.2), 0), (y.1.1, y.2)) := by
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
  have aj8 : ((0, x.1.2), 0) ∈ box r := ⟨⟨hzero, hx.1.2⟩, hzero⟩
  have aMC : ((0, y.1.2), 0) ∈ box r := ⟨⟨hzero, hy.1.2⟩, hzero⟩
  by_cases hij : i = j
  · subst j
    constructor
    · intro h
      rw [hinj i hx hy h]
    · intro h
      have hc := congrArg Prod.fst h
      have agG := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.2)
        (hinj i aj8 aMC hc)
      change x.1.2 = y.1.2 at agG
      have aae := congrArg Prod.snd h
      have hu := congrArg (fun q : ℝ × ℝ => q.1) aae
      change x.1.1 = y.1.1 at hu
      have hz := congrArg (fun q : ℝ × ℝ => q.2) aae
      change x.2 = y.2 at hz
      exact congrArg (F i) (Prod.ext
        (Prod.ext hu agG) hz)
  by_cases hnext : next i = j
  · subst j
    exact rGz (F i) (F (next i)) (f (next i)) hr
      (hinj i) (hinj (next i)) (ahi i true) (ahi (next i) false)
      (kS i) hx hy
  by_cases aeH : next j = i
  · subst i
    have h := rGz (F j) (F (next j)) (f (next j)) hr
      (hinj j) (hinj (next j)) (ahi j true) (ahi (next j) false)
      (kS j) hy hx
    exact ⟨fun heq => ((h.mp heq.symm).symm), fun heq => (h.mpr heq.symm).symm⟩
  have hd := hdisjoint i j hij hnext aeH
  constructor
  · intro h
    exact (disjoint_left.mp hd (mem_image_of_mem _ hx) ⟨y, hy, h.symm⟩).elim
  · intro h
    have hc := congrArg Prod.fst h
    exact (disjoint_left.mp hd (mem_image_of_mem _ aj8)
      ⟨((0, y.1.2), 0), aMC, hc.symm⟩).elim
end Geometry
end
section
open Set Geometry cwG
namespace cwG
private theorem rGu {t : ℝ} (ht : t ≠ 0) :
    c8 ℝ (uIcc 0 t) {0, t} := by
  rcases lt_or_gt_of_ne ht.symm with h | h
  · rw [uIcc_of_le h.le]
    exact aa2 h
  · rw [uIcc_of_ge h.le, pair_comm]
    exact aa2 h
theorem acJM {z : ℝ} (hz : z ≠ 0) :
    c8 ℝ ({(0 : ℝ)} ×ˢ uIcc 0 z) {(0, 0), (0, z)} := by
  let v : ℝ →ᴬ[ℝ] ℝ × ℝ :=
    (ContinuousAffineMap.const ℝ ℝ (0 : ℝ)).prod (ContinuousAffineMap.id ℝ ℝ)
  have hv : Function.Injective v := fun _ _ h => congrArg Prod.snd h
  have hvs : v '' uIcc 0 z = ({0} ×ˢ uIcc 0 z : Set (ℝ × ℝ)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨rfl, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨x.2, hy, Prod.ext hx.symm rfl⟩
  have atL (y : ℝ) : v y = ((0 : ℝ), y) := rfl
  have lbv : v '' {0, z} = {((0 : ℝ), 0), (0, z)} := by
    simpa only [atL] using image_pair (v : ℝ → ℝ × ℝ) 0 z
  simpa only [hvs, lbv] using (rGu hz).affine_image v hv.injOn
theorem acJN {t : ℝ} (ht : t ≠ 0) :
    c8 ℝ (uIcc 0 t ×ˢ {(0 : ℝ)}) {(0, 0), (t, 0)} := by
  let h : ℝ →ᴬ[ℝ] ℝ × ℝ :=
    (ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ (0 : ℝ))
  have hh : Function.Injective h := fun _ _ heq => congrArg Prod.fst heq
  have hhs : h '' uIcc 0 t = (uIcc 0 t ×ˢ {0} : Set (ℝ × ℝ)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, rfl⟩
    · rintro ⟨hx, hy⟩
      exact ⟨x.1, hx, Prod.ext rfl hy.symm⟩
  have acJO (y : ℝ) : h y = (y, (0 : ℝ)) := rfl
  have acJP : h '' {0, t} = {((0 : ℝ), 0), (t, 0)} := by
    simpa only [acJO] using image_pair (h : ℝ → ℝ × ℝ) 0 t
  simpa only [hhs, acJP] using (rGu ht).affine_image h hh.injOn
end cwG
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem fF.acJQ
    {ψ : (ℝ × ℝ) → E} {T : Set (ℝ × ℝ)}
    (hψ : fF ψ T) (hinj : Function.Injective ψ)
    {a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d)
    (afm : (uIcc a b ×ˢ uIcc c d) ⊆ T) :
    c8 (ℝ × ℝ) (ψ '' (uIcc a b ×ˢ uIcc c d))
      ((ψ '' aZg a b c d) ∪ (ψ '' aZg b a d c)) ∧
    c8 ℝ (ψ '' aZg a b c d) {ψ (a, d), ψ (b, c)} ∧
    c8 ℝ (ψ '' aZg b a d c) {ψ (a, d), ψ (b, c)} ∧
    (ψ '' aZg a b c d) ∩ (ψ '' aZg b a d c) =
      {ψ (a, d), ψ (b, c)} := by
  have hinner : aZg a b c d ⊆ T :=
    (i3J a b c d).trans afm
  have o9 : aZg b a d c ⊆ T := by
    apply Subset.trans (i3J b a d c)
    simpa only [uIcc_comm b a, uIcc_comm d c] using afm
  have acJR : c8 ℝ (aZg b a d c) {(a, d), (b, c)} := by
    simpa only [pair_comm] using mLL hab.symm hcd.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [image_union] using
      (kkK hab hcd).aqT hψ afm hinj.injOn
  · simpa only [image_pair] using
      (mLL hab hcd).aqT hψ hinner hinj.injOn
  · simpa only [image_pair] using acJR.aqT hψ o9 hinj.injOn
  · rw [← image_inter hinj, rGv hab hcd, image_pair]
theorem fF.acJS
    {ψ : (ℝ × ℝ) → E} {T : Set (ℝ × ℝ)}
    (hψ : fF ψ T) (hinj : Function.Injective ψ)
    {t z : ℝ} (ht : t ≠ 0) (hz : z ≠ 0)
    (afm : (uIcc 0 t ×ˢ uIcc 0 z) ⊆ T) :
    c8 ℝ (ψ '' ({0} ×ˢ uIcc 0 z)) {ψ 0, ψ (0, z)} ∧
    c8 ℝ (ψ '' (uIcc 0 t ×ˢ {0})) {ψ 0, ψ (t, 0)} ∧
    (ψ '' ({0} ×ˢ uIcc 0 z)) ∩ (ψ '' (uIcc 0 t ×ˢ {0})) = {ψ 0} := by
  have hv : ({0} ×ˢ uIcc 0 z : Set (ℝ × ℝ)) ⊆ T := by
    rintro x ⟨hx, hy⟩
    apply afm
    exact ⟨hx ▸ left_mem_uIcc, hy⟩
  have hh : (uIcc 0 t ×ˢ {0} : Set (ℝ × ℝ)) ⊆ T := by
    rintro x ⟨hx, hy⟩
    apply afm
    exact ⟨hx, hy ▸ left_mem_uIcc⟩
  have hinter : ({0} ×ˢ uIcc 0 z : Set (ℝ × ℝ)) ∩ (uIcc 0 t ×ˢ {0}) = {0} := by
    ext x
    constructor
    · rintro ⟨hx, hy⟩
      exact Prod.ext hx.1 hy.2
    · rintro rfl
      exact ⟨⟨rfl, left_mem_uIcc⟩, left_mem_uIcc, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [image_pair, Prod.zero_eq_mk] using
      (acJM hz).aqT hψ hv hinj.injOn
  · simpa only [image_pair, Prod.zero_eq_mk] using
      (acJN ht).aqT hψ hh hinj.injOn
  · rw [← image_inter hinj, hinter, image_singleton]
end Geometry
end
section
open Set
namespace AffineMap
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem acLO (A : E →ᵃ[ℝ] ℝ) {q u v : E}
    (hq : A q = 0) (hu : A u < 0) {β c : ℝ} (hβ : 0 < β) (hβv : β < A v)
    (hqw : q ≠ A.aHA u v) (hc : c ∈ Icc 0 β) :
    (convexHull ℝ (insert q ({A.aHA u v,
          A.as1 (A.aHA u v) v β} : Set E)) ∩
        convexHull ℝ (insert q ({A.as1 (A.aHA u v) v β,
          A.as1 q v β} : Set E))) ∩ {x | A x = c} =
      homothety q (c / β) '' (segment ℝ u v ∩ {x | A x = β}) := by
  let w := A.aHA u v
  let p := A.as1 w v β
  have hv : 0 < A v := hβ.trans hβv
  have hw : A w = 0 := A.e0W (hu.trans hv).ne
  have hpA : A p = β := A.fy9 (by rw [hw]; exact hv.ne') β
  have b7h : p ∈ segment ℝ u v :=
    ((A.rGL hq hu hβ hβv hqw).symm.subset
      (mem_singleton p)).2
  have adi : segment ℝ u v ∩ {x | A x = β} = {p} := by
    ext x
    constructor
    · intro hx
      have hspan (y : E) (hy : y ∈ segment ℝ u v) :
          y ∈ affineSpan ℝ ({u, v} : Set E) :=
        convexHull_subset_affineSpan _ (by simpa only [convexHull_pair] using hy)
      exact mem_singleton_iff.mpr
        ((A.eEX (hu.trans hv).ne' (hspan x hx.1) hx.2).trans
          (A.eEX (hu.trans hv).ne' (hspan p b7h) hpA).symm)
    · rintro rfl
      exact ⟨b7h, hpA⟩
  rw [(A.rHj hq hu hβ hβv hqw).2, adi,
    ← convexHull_pair]
  simpa only [convexHull_singleton] using
    A.rHk hq (singleton_nonempty p) hβ
      (fun x hx => (mem_singleton_iff.mp hx) ▸ hpA) hc
end AffineMap
end
section
open Set Geometry
namespace aJT
theorem njp {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p : ℝ × ℝ} (hp : p ∈ ekp a b) : dvM a b p ∈ ab0 a b :=
  (njq ha hb).subset (mem_image_of_mem _ hp)
theorem rG7 {a b r s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : r ∈ Icc a b) :
    coordinate a b s r = -r ↔ s = 0 := by
  constructor
  · intro h
    apply (kuj ha hb r).injective
    exact h.trans (bHg hr).1.symm
  · rintro rfl
    exact (bHg hr).1
theorem rG8 {a b r s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : r ∈ Icc a b) :
    coordinate a b s r = r ↔ s = 1 := by
  constructor
  · intro h
    apply (kuj ha hb r).injective
    exact h.trans (bHg hr).2.symm
  · rintro rfl
    exact (bHg hr).2
theorem acLl {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) :
    ∃ e : ab0 a b ≃ₜ ab0 c d, e.f8 ∧
      ∀ p : ekp a b,
        (e ⟨dvM a b p, njp ha (ha.trans hab) p.property⟩ : ℝ × ℝ) =
          dvM c d ((p : ℝ × ℝ).1, aZl a b c d (p : ℝ × ℝ).2) := by
  obtain ⟨A, hA, a53⟩ := niV ha hab
  obtain ⟨B, hB, a2K⟩ := niV hc hcd
  obtain ⟨D, hD, bvi⟩ := acLm hab hcd
  let e := A.symm.trans (D.trans B)
  refine ⟨e, hA.symm.trans (hD.trans hB), ?_⟩
  intro p
  have anc :
      (⟨dvM a b p, njp ha (ha.trans hab) p.property⟩ : ab0 a b) = A p :=
    Subtype.ext (a53 p).symm
  rw [anc]
  change (B (D (A.symm (A p))) : ℝ × ℝ) = _
  rw [A.symm_apply_apply, a2K, bvi]
theorem rFM {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) :
    ∃ e : ab0 a b ≃ₜ ab0 c d, e.f8 ∧
      ∀ x : ab0 a b,
        (e x : ℝ × ℝ).2 = aZl a b c d (x : ℝ × ℝ).2 ∧
        ((x : ℝ × ℝ).1 = -(x : ℝ × ℝ).2 ↔ (e x : ℝ × ℝ).1 = -(e x : ℝ × ℝ).2) ∧
        ((x : ℝ × ℝ).1 = (x : ℝ × ℝ).2 ↔ (e x : ℝ × ℝ).1 = (e x : ℝ × ℝ).2) ∧
        ((x : ℝ × ℝ).2 = a → (e x : ℝ × ℝ) = (c / a) • (x : ℝ × ℝ)) ∧
        ((x : ℝ × ℝ).2 = b → (e x : ℝ × ℝ) = (d / b) • (x : ℝ × ℝ)) := by
  obtain ⟨e, he, acLn⟩ := acLl ha hab hc hcd
  refine ⟨e, he, ?_⟩
  intro x
  have hx : (x : ℝ × ℝ) ∈ dvM a b '' ekp a b := by
    rw [njq ha (ha.trans hab)]
    exact x.property
  obtain ⟨p, hp, hpx⟩ := hx
  have hxval : (x : ℝ × ℝ) = dvM a b p := hpx.symm
  have c6h : x = ⟨dvM a b p, njp ha (ha.trans hab) hp⟩ :=
    Subtype.ext hxval
  have heval : (e x : ℝ × ℝ) = dvM c d (p.1, aZl a b c d p.2) := by
    rw [c6h]
    exact acLn ⟨p, hp⟩
  have hr : aZl a b c d p.2 ∈ Icc c d := by
    rw [← rG9 hab hcd]
    exact mem_image_of_mem _ hp.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hxval, heval]
    rfl
  · rw [hxval, heval]
    change coordinate a b p.1 p.2 = -p.2 ↔
      coordinate c d p.1 (aZl a b c d p.2) = -aZl a b c d p.2
    exact (rG7 ha (ha.trans hab) hp.2).trans
      (rG7 hc (hc.trans hcd) hr).symm
  · rw [hxval, heval]
    change coordinate a b p.1 p.2 = p.2 ↔
      coordinate c d p.1 (aZl a b c d p.2) = aZl a b c d p.2
    exact (rG8 ha (ha.trans hab) hp.2).trans
      (rG8 hc (hc.trans hcd) hr).symm
  · intro hxa
    have hpa : p.2 = a := by rw [hxval] at hxa; exact hxa
    rw [hxval, heval]
    change (coordinate c d p.1 (aZl a b c d p.2), aZl a b c d p.2) =
      (c / a) • (coordinate a b p.1 p.2, p.2)
    rw [hpa, (eg7 (c := c) (d := d) hab).1,
      rHa hcd.le hp.1, rHa hab.le hp.1]
    apply Prod.ext <;> dsimp <;> field_simp [ha.ne']
  · intro hxb
    have hpb : p.2 = b := by rw [hxval] at hxb; exact hxb
    rw [hxval, heval]
    change (coordinate c d p.1 (aZl a b c d p.2), aZl a b c d p.2) =
      (d / b) • (coordinate a b p.1 p.2, p.2)
    rw [hpb, (eg7 (c := c) (d := d) hab).2,
      rHb hcd.le hp.1, rHb hab.le hp.1]
    apply Prod.ext <;> dsimp <;> field_simp [(ha.trans hab).ne']
end aJT
end
section
open Set Geometry Topology
namespace OpenPartialHomeomorph
variable {M E : Type*} [Qe M] [T2Space M]
  [CompactSpace M] [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem ac3U
    {ι : Type*} [Fintype ι] (e : ι → Qb M E)
    (Q : ι → Set M)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hQ : ∀ i, Qf (Q i)) (hQe : ∀ i, Q i ⊆ (e i).source)
    (hcover : ∀ x : M, ∃ i, x ∈ Q i) :
    ∃ F : M → (ι → ℝ × E), IsClosedEmbedding F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      ∀ i, EqOn (fun x => F x i) (fun x => (1, e i x)) (Q i) := by
  classical
  choose f C hC hCe hfcont hfzero hfeq aDS nmB asx using
    fun i => (e i).nkJ (hQ i) (hQe i)
  let F : M → (ι → ℝ × E) := fun x i => f i x
  have bzN : Qp F := continuous_pi hfcont
  have awv : Function.Injective F := by
    intro x y hxy
    obtain ⟨i, hxi⟩ := hcover x
    have aPN : f i x = f i y := congrFun hxy i
    have hfx : f i x = (1, e i x) := hfeq i hxi
    have hfy : (f i y).1 = 1 := by rw [← aPN, hfx]
    obtain ⟨hye, bHz⟩ := nmB i y hfy
    apply (e i).injOn (hQe i hxi) hye
    have jU := congrArg Prod.snd aPN
    simpa only [hfx, bHz] using jU
  refine ⟨F, bzN.isClosedEmbedding awv, ?_, hfeq⟩
  intro i
  exact k7.pi (e i).open_target
    (fun j => asx j (e i) (lV i j))
end OpenPartialHomeomorph
namespace ChartedSpace
variable {M E : Type*} [Qe M] [T2Space M]
  [CompactSpace M] [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M]
theorem ac0H
    (hlocal : OpenPartialHomeomorph.fxM
      (M := M) (E := E)) :
    ∃ (s : Finset (Qb M E))
      (F : M → (s → ℝ × E)) (U : s → Set M), IsClosedEmbedding F ∧
      (∀ i : s, k7
        (F ∘ (i : Qb M E).symm)
        (i : Qb M E).target) ∧
      (∀ i, IsOpen (U i)) ∧
      (∀ i, U i ⊆ (i : Qb M E).source) ∧
      (∀ x : M, ∃ i, x ∈ U i) ∧
      (∀ i, EqOn (fun x => (F x i).2) (i : Qb M E) (U i)) := by
  classical
  obtain ⟨s, Q, lV, hQ, hQs, hcover⟩ :=
    ac3V hlocal
  have fLU (x : M) : ∃ i, x ∈ Q i := by
    obtain ⟨i, hxi⟩ := hcover x
    exact ⟨i, interior_subset hxi⟩
  obtain ⟨F, hF, akw, hFQ⟩ :=
    OpenPartialHomeomorph.ac3U
      (fun i : s => (i : Qb M E)) Q lV hQ hQs fLU
  refine ⟨s, F, fun i => interior (Q i), hF, akw, fun _ => isOpen_interior,
    fun i => interior_subset.trans (hQs i), hcover, ?_⟩
  intro i x hx
  exact congrArg Prod.snd (hFQ i (interior_subset hx))
end ChartedSpace
end
section
open Set
namespace alF
noncomputable def cjC : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr
    (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ)
theorem ktZ (x : (ℝ × ℝ) × ℝ) :
    cjC x = (x.1, -x.2) := rfl
theorem acIe : Function.Involutive cjC := by
  intro x
  simp only [ktZ, neg_neg, Prod.eta]
theorem acIf : cjC 0 = 0 :=
  map_zero cjC
theorem kt0 (r : ℝ) (x : (ℝ × ℝ) × ℝ) :
    cjC x ∈ box r ↔ x ∈ box r := by
  simp only [bUT, Metric.mem_closedBall, dist_zero_right,
    ktZ, Prod.norm_def, norm_neg]
theorem acIg (r : ℝ) :
    cjC '' box r = box r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (kt0 r y).mpr hy
  · intro hx
    exact ⟨cjC x, (kt0 r x).mpr hx,
      acIe x⟩
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem acIh (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (r : ℝ) :
    (cjC.toContinuousAffineEquiv.trans f) '' box r = f '' box r := by
  change (f ∘ cjC) '' box r = f '' box r
  rw [image_comp, acIg]
end alF
end
section
open Set NormedSpace alF
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qh E]
theorem abHa
    (K : SimplicialComplex ℝ E) {C : Set E}
    (hC : IsClosed C) (hcv : Convex ℝ C) (hzero : (0 : E) ∈ interior C)
    (ace : Disjoint C (K.link 0).space)
    {a p : E} (ha : a ∈ (K.jZ 0).space) (hp : p ∈ frontier C)
    {ρ : ℝ} (hρ : 0 < ρ) (hpa : p = ρ • a) : p ∈ (K.jZ 0).space := by
  have ha0 : a ≠ 0 := by
    intro ha0
    have hp0 : p = 0 := by rw [hpa, ha0, smul_zero]
    exact hp.2 (by simpa only [hp0] using hzero)
  obtain ⟨y, hy, t, ht, hay⟩ := dts ha ha0
  have hdir : normalize y = normalize p := by
    rw [hpa, normalize_smul_of_pos hρ, hay, normalize_smul_of_pos ht.1]
  have acQP : p ∈ (K.jZ 0).space ∩ frontier C := by
    rw [← K.gW9 hC hcv hzero ace]
    exact ⟨hp, y, hy, hdir⟩
  exact acQP.1
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Polygon
variable {E ι : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Finite ι]
theorem acQm
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hPe : ∀ i, (P i).vH) (hPi : ∀ i, Function.Injective (P i))
    {s₀ s₁ r t₀ t₁ : Set E} (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁)
    (A : E →ᵃ[ℝ] ℝ) (j8 : s₀ ∩ s₁ ⊆ {x | A x = 0})
    {c : ℝ} (hc : c ≠ 0)
    (adi : (s₀ ∪ s₁) ∩ {x | A x = c} = r ∪ ⋃ i, (P i).boundary ℝ)
    (hpair : Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ r))
    (e₀ : (s₀ ∩ {x | A x = c} : Set E) ≃ₜ t₀) (he₀ : e₀.f8)
    (e₁ : (s₁ ∩ {x | A x = c} : Set E) ≃ₜ t₁) (he₁ : e₁.f8) :
    ∃ I : Set ι,
      (∀ i ∈ I, (P i).boundary ℝ ⊆ s₀) ∧
      (∀ i ∉ I, (P i).boundary ℝ ⊆ s₁) ∧
      Nat.card I + Nat.card (Iᶜ : Set ι) = Nat.card ι ∧
      (∃ (f : E → E) (N : I → ℕ) (Q : ∀ i, Polygon E (N i + 3)),
        fF f (s₀ ∩ {x | A x = c}) ∧
        (∀ x : (s₀ ∩ {x | A x = c} : Set E), (e₀ x : E) = f x) ∧
        (∀ i, Function.Injective (Q i) ∧ (Q i).vH ∧
          (Q i).boundary ℝ = f '' (P i).boundary ℝ) ∧
        t₀ = f '' (r ∩ s₀) ∪ ⋃ i, (Q i).boundary ℝ ∧
        Pairwise (fun i j => (Q i).boundary ℝ ∩ (Q j).boundary ℝ ⊆ f '' (r ∩ s₀))) ∧
      (∃ (f : E → E) (N : (Iᶜ : Set ι) → ℕ) (Q : ∀ i, Polygon E (N i + 3)),
        fF f (s₁ ∩ {x | A x = c}) ∧
        (∀ x : (s₁ ∩ {x | A x = c} : Set E), (e₁ x : E) = f x) ∧
        (∀ i, Function.Injective (Q i) ∧ (Q i).vH ∧
          (Q i).boundary ℝ = f '' (P i).boundary ℝ) ∧
        t₁ = f '' (r ∩ s₁) ∪ ⋃ i, (Q i).boundary ℝ ∧
        Pairwise (fun i j => (Q i).boundary ℝ ∩ (Q j).boundary ℝ ⊆ f '' (r ∩ s₁))) := by
  classical
  have hpre (i : ι) : IsPreconnected ((P i).boundary ℝ) := by
    obtain ⟨e⟩ := (P i).blL (hPe i) (hPi i)
    exact (isConnected_iff_connectedSpace.mpr
      (e.connectedSpace_iff.mpr inferInstance)).isPreconnected
  have rJp (i : ι) : (P i).boundary ℝ ⊆ (s₀ ∪ s₁) ∩ {x | A x = c} := by
    intro x hx
    exact adi.symm.subset (Or.inr (mem_iUnion.mpr ⟨i, hx⟩))
  have c30 (i : ι) : (P i).boundary ℝ ∩ (s₀ ∩ s₁) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hc ((rJp i hx.1).2.symm.trans (j8 hx.2))
  obtain ⟨I, h₀, h₁, hI₀, hI₁⟩ := njy hs₀ hs₁
    (fun i => (P i).boundary ℝ) hpre (fun i x hx => (rJp i hx).1) c30
  have acQv : s₀ ∩ {x | A x = c} =
      (r ∩ s₀) ∪ ⋃ i : I, (P i).boundary ℝ := by
    calc
      s₀ ∩ {x | A x = c} = ((s₀ ∪ s₁) ∩ {x | A x = c}) ∩ s₀ := by
        ext x
        simp only [mem_inter_iff, mem_union]
        tauto
      _ = (r ∩ s₀) ∪ ⋃ i : I, (P i).boundary ℝ := by
        rw [adi, union_inter_distrib_right, hI₀]
  have acQw : s₁ ∩ {x | A x = c} =
      (r ∩ s₁) ∪ ⋃ i : (Iᶜ : Set ι), (P i).boundary ℝ := by
    calc
      s₁ ∩ {x | A x = c} = ((s₀ ∪ s₁) ∩ {x | A x = c}) ∩ s₁ := by
        ext x
        simp only [mem_inter_iff, mem_union]
        tauto
      _ = (r ∩ s₁) ∪ ⋃ i : (Iᶜ : Set ι), (P i).boundary ℝ := by
        rw [adi, union_inter_distrib_right, hI₁]
  have djI : Pairwise (fun i j : I =>
      (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ r ∩ s₀) := by
    intro i j hij x hx
    exact ⟨hpair (fun h => hij (Subtype.ext h)) hx, (h₀ i i.property).1 hx.1⟩
  have i3U : Pairwise (fun i j : (Iᶜ : Set ι) =>
      (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ r ∩ s₁) := by
    intro i j hij x hx
    exact ⟨hpair (fun h => hij (Subtype.ext h)) hx, (h₁ i i.property).1 hx.1⟩
  refine ⟨I, fun i hi => (h₀ i hi).1, fun i hi => (h₁ i hi).1, ?_, ?_, ?_⟩
  · rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.Set.sumCompl I)
  · exact njh (fun i : I => n i) (fun i => P i)
      (fun i => hPe i) (fun i => hPi i) acQv djI e₀ he₀
  · exact njh (fun i : (Iᶜ : Set ι) => n i) (fun i => P i)
      (fun i => hPe i) (fun i => hPi i) acQw i3U e₁ he₁
end Polygon
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem aml.knD {S : Set E}
    {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ} (M : aml S A q β)
    {x : E} (hx : x ∈ S ∩ {z | A z = 0}) (hxq : x ≠ q) :
    ∃ v : E, A.linear v = 1 := by
  let p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
      p.2 ∈ Icc 0 (M.upper p.1)} :=
    ⟨(x, M.upper x), hx, (M.bzr x hx).1, le_rfl⟩
  have hnonzero : A.linear ≠ 0 := by
    intro hz
    have h := A.linearMap_vsub (M.chart p : E) q
    change A.linear ((M.chart p : E) - q) = A (M.chart p) - A q at h
    rw [hz, LinearMap.zero_apply, M.cpV, sub_zero, M.height] at h
    exact (M.bVb x hx hxq).ne' h.symm
  exact LinearMap.surjective hnonzero 1
theorem aml.rH7 {S : Set E}
    {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ} (M : aml S A q β)
    {n : ℕ} (P : Polygon E (n + 3))
    (hPe : P.vH) (hPi : Function.Injective P)
    {d s₀ s₁ : Set E} (hd : c8 (ℝ × ℝ) d (P.boundary ℝ))
    (hs₀ : c8 (ℝ × ℝ) s₀ (P.boundary ℝ))
    (hs₁ : c8 (ℝ × ℝ) s₁ (P.boundary ℝ))
    (hunion : s₀ ∪ s₁ = S) (hinter : s₀ ∩ s₁ = P.boundary ℝ)
    (aiW : d ⊆ {x | A x = 0}) (hcap : d ∩ S = P.boundary ℝ)
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite)
    (adi : S ∩ {x | A x = 0} = P.boundary ℝ ∪ N.space)
    (hdN : d ∩ N.space ⊆ {q}) :
    ∃ s s' : Set E, ((s = s₀ ∧ s' = s₁) ∨ (s = s₁ ∧ s' = s₀)) ∧
      c8 (ℝ × ℝ) s (P.boundary ℝ) ∧
      c8 (ℝ × ℝ) s' (P.boundary ℝ) ∧
      s ∪ s' = S ∧ s ∩ s' = P.boundary ℝ ∧
      (∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
          p.2 ∈ Icc 0 (M.upper p.1)},
        (p : E × ℝ).1 ∈ P.boundary ℝ → (M.chart p : E) ∈ s) ∧
      d ∩ closure ((s ∪ d) ∩ {x | A x < 0}) ⊆ {q} ∧
      P.boundary ℝ \ {q} ⊆ closure ((s ∪ d) ∩ {x | 0 < A x}) := by
  have hP : P.boundary ℝ ⊆ S ∩ {x | A x = 0} :=
    subset_union_left.trans adi.symm.subset
  have hTS : M.collar ⊆ S :=
    (subset_union_left.trans M.cover.subset).trans inter_subset_left
  have atG := P.rIR hPe hPi M.chart M.height M.bottom hP
    M.cE1 q M.cpY (fun x hx => M.bVb x (hP hx))
    hs₀ hs₁ (hTS.trans hunion.symm.subset) hinter (hP.trans inter_subset_right)
  have hchoose : ∃ s s' : Set E,
      ((s = s₀ ∧ s' = s₁) ∨ (s = s₁ ∧ s' = s₀)) ∧
      c8 (ℝ × ℝ) s (P.boundary ℝ) ∧
      c8 (ℝ × ℝ) s' (P.boundary ℝ) ∧
      s ∪ s' = S ∧ s ∩ s' = P.boundary ℝ ∧
      ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
          p.2 ∈ Icc 0 (M.upper p.1)},
        (p : E × ℝ).1 ∈ P.boundary ℝ → (M.chart p : E) ∈ s := by
    rcases atG with h | h
    · exact ⟨s₀, s₁, Or.inl ⟨rfl, rfl⟩, hs₀, hs₁, hunion, hinter, fun p hp => (h p hp).1⟩
    · exact ⟨s₁, s₀, Or.inr ⟨rfl, rfl⟩, hs₁, hs₀,
        (union_comm _ _).trans hunion, (inter_comm _ _).trans hinter,
        fun p hp => (h p hp).1⟩
  obtain ⟨s, s', ae0, hs, hs', hss, bnH, aeG⟩ := hchoose
  have hsS : s ⊆ S := subset_union_left.trans hss.subset
  have gfb : d ∩ s ⊆ P.boundary ℝ :=
    (inter_subset_inter_right _ hsS).trans hcap.subset
  have aUI : (s ∩ {x | A x = 0}) \ P.boundary ℝ ⊆ N.space := by
    rintro x ⟨hx, dfa⟩
    exact (adi.subset ⟨hsS hx.1, hx.2⟩).resolve_left dfa
  obtain ⟨ec⟩ := P.blL hPe hPi
  have cxe := dZ1 (P.boundary ℝ) ec q
  have hbN : P.boundary ℝ ∩ N.space ⊆ {q} := fun _ hx => hdN ⟨hd.1 hx.1, hx.2⟩
  have kH := hs.rHM M.chart M.height M.bottom hP hd.1
    A.continuous_of_finiteDimensional.continuousOn aiW gfb q cxe
    (N.adC hN).isClosed hbN aUI
    (fun x hx => M.bVb x (hP hx)) aeG
  refine ⟨s, s', ae0, hs, hs', hss, bnH, aeG, kH, ?_⟩
  intro x hx
  apply closure_mono (inter_subset_inter_left _ subset_union_left)
  exact M.chart.kuy M.height M.bottom (hP hx.1)
    (M.bVb x (hP hx.1) hx.2)
    (fun p heq _ => aeG p (heq.symm ▸ hx.1))
end Geometry
end
section
open Set AffineMap
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E] {n : ℕ}
def g0o (U V : Fin n → Set E) : Fin (n * 2) → Set E := fun k =>
  let ij := finProdFinEquiv.symm k
  if ij.2 = 0 then V ij.1 else U (finRotate n ij.1)
theorem acSd (P : Polygon E n)
    (α β : Fin n → ℝ) (hα : ∀ i, α i ∈ Ioo (0 : ℝ) (1 / 2))
    (hβ : ∀ i, β i ∈ Ioo (1 / 2 : ℝ) 1)
    (U V : Fin n → Set E) (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hconv : ∀ i, Convex ℝ (U i)) (hPU : ∀ i, P i ∈ U i)
    (hαU : ∀ i, P.atc α i ∈ U i)
    (hβU : ∀ i, P.atc β i ∈ U (finRotate n i))
    (ahG : ∀ i, segment ℝ (P.atc α i) (P.atc β i) ⊆ V i) :
    let Q := P.c5Q
    let τ := cWI α β
    let W := g0o U V
    ∀ k, IsOpen (W k) ∧ Q.aT2 τ k ⊆ W k ∧
      Q (finRotate (n * 2) k) ∈ W k ∧
      Q.atc τ k ∈ W k ∩ W ((finRotate (n * 2)).symm k) := by
  let Q := P.c5Q
  let τ := cWI α β
  let W := g0o U V
  have ht (k) : τ k ∈ Icc (0 : ℝ) 1 :=
    ⟨(iYG α β hα hβ k).1.le,
      (iYG α β hα hβ k).2.le⟩
  have hW (k) : IsOpen (W k) := by
    dsimp only [W, g0o]
    split_ifs
    · exact hV _
    · exact hU _
  have afn (k) : Q.aT2 τ k ⊆ W k := by
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · have hsub : Q.aT2 τ (finProdFinEquiv (i, (0 : Fin 2))) ⊆ V i := by
        rw [P.acSe α β hα hβ]
        exact ahG i
      simpa [W, g0o] using hsub
    · have hsub : Q.aT2 τ (finProdFinEquiv (i, (1 : Fin 2))) ⊆
          U (finRotate n i) := by
        rw [Q.gca τ ht, knz]
        change segment ℝ
            (P.c5Q.atc (cWI α β)
              (finProdFinEquiv (i, (1 : Fin 2))))
            (P.c5Q (finProdFinEquiv (finRotate n i, (0 : Fin 2)))) ∪
          segment ℝ (P.c5Q (finProdFinEquiv (finRotate n i, (0 : Fin 2))))
            (P.c5Q.atc (cWI α β)
              (finProdFinEquiv (finRotate n i, (0 : Fin 2)))) ⊆ _
        rw [iYI, knA,
          iYH]
        exact union_subset ((hconv _).segment_subset (hβU i) (hPU _))
          ((hconv _).segment_subset (hPU _) (hαU _))
      simpa [W, g0o] using hsub
  dsimp only
  intro k
  refine ⟨hW k, afn k, ?_, ?_, ?_⟩
  · apply afn k
    rw [Q.gca τ ht]
    exact Or.inl (right_mem_segment ℝ _ _)
  · exact afn k (Q.ku8 τ ht k (Or.inl rfl))
  · apply afn ((finRotate (n * 2)).symm k)
    have j6 := Q.ku8 τ ht ((finRotate (n * 2)).symm k)
    apply j6
    simp only [Equiv.apply_symm_apply, mem_insert_iff, mem_singleton_iff]
    exact Or.inr rfl
theorem abHA (P : Polygon E n)
    (U : Fin n → Set E) (hU : ∀ i, IsOpen (U i))
    (hconv : ∀ i, Convex ℝ (U i)) (hPU : ∀ i, P i ∈ U i) :
    ∃ α β : Fin n → ℝ,
      (∀ i, α i ∈ Ioo (0 : ℝ) (1 / 2) ∧ β i ∈ Ioo (1 / 2 : ℝ) 1 ∧
        P.atc α i ∈ U i ∧ P.atc β i ∈ U (finRotate n i) ∧
        P.atc (fun _ => (1 / 2 : ℝ)) i ∈
          segment ℝ (P.atc α i) (P.atc β i) ∧
        segment ℝ (P.atc α i) (P.atc β i) ⊆
          lineMap (P i) (P (finRotate n i)) '' Ioo (0 : ℝ) 1) ∧
      ∀ V : Fin n → Set E, (∀ i, IsOpen (V i)) →
        (∀ i, segment ℝ (P.atc α i) (P.atc β i) ⊆ V i) →
        let Q := P.c5Q
        let τ := cWI α β
        let W := g0o U V
        ∀ k, IsOpen (W k) ∧ Q.aT2 τ k ⊆ W k ∧
          Q (finRotate (n * 2) k) ∈ W k ∧
          Q.atc τ k ∈ W k ∩ W ((finRotate (n * 2)).symm k) := by
  obtain ⟨α, β, h⟩ := P.acRI U hU hPU
    (fun _ => (1 / 2 : ℝ)) (by intro i; constructor <;> norm_num)
  refine ⟨α, β, ?_, ?_⟩
  · intro i
    obtain ⟨hα, hβ, hαU, hβU, _, hmid, acW⟩ := h i
    exact ⟨hα, hβ, hαU, hβU, hmid, acW⟩
  · intro V hV ahG
    exact P.acSd α β (fun i => (h i).1)
      (fun i => (h i).2.1) U V hU hV hconv hPU (fun i => (h i).2.2.1)
      (fun i => (h i).2.2.2.1) ahG
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qh E] {n : ℕ}
theorem abPY
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (A : E →ₗ[ℝ] ℝ)
    (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P)
    (adi : P.boundary ℝ = K.space ∩ {x | A x = 0})
    (t : Fin (n + 3) → ℝ) (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1)
    (i : Fin (n + 3)) (agu : P (finRotate (n + 3) i) = 0)
    (hpos : (0 : E) ∈ closure (K.space ∩ {x | 0 < A x}))
    (hneg : (0 : E) ∈ closure (K.space ∩ {x | A x < 0})) :
    (NormedSpace.normalize '' ((K.link 0).space ∩ {x | A x = 0}) =
      {NormedSpace.normalize (P.atc t i),
        NormedSpace.normalize (P.atc t (finRotate (n + 3) i))}) ∧
      ((K.link 0).space ∩ {x | A x = 0}).ncard = 2 ∧
      (∃ x ∈ (K.link 0).space, A x < 0) ∧
      ∃ x ∈ (K.link 0).space, 0 < A x := by
  obtain ⟨hpair, hcard⟩ := K.acQr hK hzero A
    P hP hinj adi t ht i agu
  obtain ⟨mo, abH⟩ :=
    K.f8f hK hzero A hpos hneg
  exact ⟨hpair, hcard, abH, mo⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem IsCompact.abO9
    {Q : Set E} (hQ : Qf Q) (hcv : Convex ℝ Q)
    {ι : Type*} [Finite ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : Q = {x | ∀ i, L i x ≤ 1})
    (A : E →ₗ[ℝ] ℝ) (hA : A ≠ 0) {β : ℝ} (hβ : 0 < β) :
    ∃ (M : (ι ⊕ Unit) → E →ₗ[ℝ] ℝ) (K : SimplicialComplex ℝ E),
      (∀ i, M i ≠ 0) ∧
      Q ∩ {x | A x ≤ β} = {x | ∀ i, M i x ≤ 1} ∧
      Qf (Q ∩ {x | A x ≤ β}) ∧ Convex ℝ (Q ∩ {x | A x ≤ β}) ∧
      (0 : E) ∈ interior (Q ∩ {x | A x ≤ β}) ∧
      K.faces.Finite ∧ K.space = frontier (Q ∩ {x | A x ≤ β}) ∧
      Q ∩ {x | A x = β} ⊆ frontier (Q ∩ {x | A x ≤ β}) ∧
      ∃ p ∈ frontier (Q ∩ {x | A x ≤ β}), A p < 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let M : (ι ⊕ Unit) → E →ₗ[ℝ] ℝ := Sum.elim L (fun _ => β⁻¹ • A)
  have hM (i : ι ⊕ Unit) : M i ≠ 0 := by
    cases i with
    | inl i => exact hL i
    | inr u => exact smul_ne_zero (inv_ne_zero hβ.ne') hA
  let R := Q ∩ {x | A x ≤ β}
  have a2L : R = {x | ∀ i, M i x ≤ 1} := by
    ext x
    constructor
    · intro hx i
      cases i with
      | inl i => exact (hrep.subset hx.1) i
      | inr u =>
        change β⁻¹ * A x ≤ 1
        rw [← div_eq_inv_mul, div_le_one hβ]
        exact hx.2
    · intro hx
      refine ⟨hrep.symm.subset (fun i => hx (Sum.inl i)), ?_⟩
      have h := hx (Sum.inr ())
      change β⁻¹ * A x ≤ 1 at h
      rwa [← div_eq_inv_mul, div_le_one hβ] at h
  have hRc : Qf R :=
    hQ.inter_right (isClosed_le A.continuous_of_finiteDimensional continuous_const)
  have dH4 : Convex ℝ R := hcv.inter ((convex_Iic β).linear_preimage A)
  have hR0 : (0 : E) ∈ interior R := by
    rw [a2L, rJq M hM]
    intro i
    simp only [map_zero, zero_lt_one]
  let B : (ι ⊕ Unit) → E →ᵃ[ℝ] ℝ := fun i =>
    (M i).toAffineMap - AffineMap.const ℝ E 1
  let H := Finset.univ.image B
  have acQA : R = {x | ∀ b ∈ H, b x ≤ 0} := by
    rw [a2L]
    ext x
    simp only [H, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, B, AffineMap.coe_sub, Pi.sub_apply,
      LinearMap.coe_toAffineMap, AffineMap.const_apply, sub_nonpos]
  obtain ⟨J, hJ, hJR⟩ := hRc.b3f H acQA
  have htop : Q ∩ {x | A x = β} ⊆ frontier R := by
    intro x hx
    rw [a2L, eEE M hM]
    refine ⟨a2L.subset ⟨hx.1, hx.2.le⟩, Sum.inr (), ?_⟩
    change β⁻¹ * A x = 1
    rw [hx.2, inv_mul_cancel₀ hβ.ne']
  obtain ⟨v, hv⟩ := LinearMap.surjective hA (-1 : ℝ)
  have aZy : v ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hv
    norm_num at hv
  obtain ⟨hr, hp⟩ := hRc.c5G dH4 hR0 aZy
  have abH : A ((gauge R v)⁻¹ • v) < 0 := by
    rw [map_smul, smul_eq_mul, hv, mul_neg_one]
    exact neg_neg_of_pos hr
  exact ⟨M, J.aVZ R, hM, a2L, hRc, dH4, hR0,
    J.a8i R hJ,
    J.a8j hRc.isClosed dH4 ⟨0, hR0⟩ hJR,
    htop, _, hp, abH⟩
end Set
end
section
open Set Geometry
namespace aoI
theorem ku3 : frontier base =
    (segment ℝ (0, 0) (1, 0) ∪ segment ℝ (0, 0) (0, 1)) ∪
      segment ℝ (1, 0) (0, 1) := by
  have h : frontier base = segment ℝ (0, 0) (1, 0) ∪
      segment ℝ (1, 0) (0, 1) ∪ segment ℝ (0, 1) (0, 0) := by
    rw [bD3,
      aDv.atV.dgk
        aDv.ciL]
    ext x
    simp [Polygon.boundary, Polygon.edgeSet, aDv.atV,
      Fin.exists_fin_succ, affineSegment_eq_segment, or_assoc]
  rw [h, segment_symm ℝ ((0, 1) : ℝ × ℝ) (0, 0)]
  ac_rfl
theorem acRU {f : (ℝ × ℝ) → ℝ}
    (hf : fF f (frontier base)) (hzero : f (0, 0) = 0)
    (hpos : ∀ p ∈ frontier base, p ≠ (0, 0) → 0 < f p) :
    ∃ m₁ m₂ η : ℝ, 0 < m₁ ∧ 0 < m₂ ∧ 0 < η ∧ η < min m₁ m₂ ∧
      ∀ c ∈ Icc 0 η, ∀ p ∈ frontier base,
        (f p ≤ c ↔ m₁ * p.1 + m₂ * p.2 ≤ c) ∧
        (f p = c ↔ m₁ * p.1 + m₂ * p.2 = c) ∧
        (c ≤ f p ↔ c ≤ m₁ * p.1 + m₂ * p.2) := by
  let ax : ℝ →ᴬ[ℝ] (ℝ × ℝ) :=
    (ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ 0)
  let ay : ℝ →ᴬ[ℝ] (ℝ × ℝ) :=
    (ContinuousAffineMap.const ℝ ℝ 0).prod (ContinuousAffineMap.id ℝ ℝ)
  have aPP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ax t ∈ segment ℝ (0, 0) (1, 0) := by
    simpa [ax, AffineMap.lineMap_apply_module'] using
      lineMap_mem_segment ℝ ((0, 0) : ℝ × ℝ) (1, 0) ht
  have cUZ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ay t ∈ segment ℝ (0, 0) (0, 1) := by
    simpa [ay, AffineMap.lineMap_apply_module'] using
      lineMap_mem_segment ℝ ((0, 0) : ℝ × ℝ) (0, 1) ht
  have hax : MapsTo ax (Icc (0 : ℝ) 1) (frontier base) := by
    intro t ht
    rw [ku3]
    exact Or.inl (Or.inl (aPP t ht))
  have hay : MapsTo ay (Icc (0 : ℝ) 1) (frontier base) := by
    intro t ht
    rw [ku3]
    exact Or.inl (Or.inr (cUZ t ht))
  obtain ⟨η₁, hη₁, m₁, hm₁, acRV⟩ := hf.rJo ax hax hzero
    (fun t ht => hpos _ (hax ⟨ht.1.le, ht.2⟩)
      (fun h => ht.1.ne' (congrArg Prod.fst h)))
  obtain ⟨η₂, hη₂, m₂, hm₂, acRW⟩ := hf.rJo ay hay hzero
    (fun t ht => hpos _ (hay ⟨ht.1.le, ht.2⟩)
      (fun h => ht.1.ne' (congrArg Prod.snd h)))
  have hoff : segment ℝ ((1, 0) : ℝ × ℝ) (0, 1) ⊆ frontier base := by
    rw [ku3]
    exact subset_union_right
  have acRX (p : ℝ × ℝ) (hp : p ∈ segment ℝ (1, 0) (0, 1)) : p.1 + p.2 = 1 := by
    let L := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
    have hL : p ∈ {z | L z = 1} := convexHull_min
      (s := ({(1, 0), (0, 1)} : Set (ℝ × ℝ)))
      (by rintro z (rfl | rfl) <;> norm_num [L])
      ((convex_singleton (1 : ℝ)).linear_preimage L)
      (by simpa only [convexHull_pair] using hp)
    exact hL
  have acRY : Qf (segment ℝ ((1, 0) : ℝ × ℝ) (0, 1)) := by
    rw [← convexHull_pair]
    exact ((finite_singleton ((0, 1) : ℝ × ℝ)).insert (1, 0)).isCompact_convexHull ℝ
  obtain ⟨b, hb, hbound⟩ := acRY.exists_forall_le'
    (hf.continuousOn.mono hoff) (fun p hp => hpos p (hoff hp) (by
      intro h
      have hsum := acRX p hp
      rw [h] at hsum
      norm_num at hsum))
  let θ := min (min η₁ η₂) (min (min m₁ m₂) b)
  let η := θ / 2
  have hθ : 0 < θ := lt_min (lt_min hη₁ hη₂) (lt_min (lt_min hm₁ hm₂) hb)
  have hη : 0 < η := half_pos hθ
  have hηθ : η < θ := half_lt_self hθ
  have acRZ : η ≤ η₁ := hηθ.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have acR0 : η ≤ η₂ := hηθ.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have gnJ : η < min m₁ m₂ :=
    hηθ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηb : η < b := hηθ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨m₁, m₂, η, hm₁, hm₂, hη, gnJ, fun c hc p hp => ?_⟩
  rw [ku3] at hp
  rcases hp with (hp | hp) | hp
  · rw [segment_eq_image_lineMap] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    have hcmp := (acRV c ⟨hc.1, hc.2.trans acRZ⟩).2 t ht
    have h := And.intro (hcmp.1.trans (le_div_iff₀ hm₁))
      (And.intro (hcmp.2.1.trans (eq_div_iff hm₁.ne')) (hcmp.2.2.trans (div_le_iff₀ hm₁)))
    simpa [ax, AffineMap.lineMap_apply_module', mul_comm] using h
  · rw [segment_eq_image_lineMap] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    have hcmp := (acRW c ⟨hc.1, hc.2.trans acR0⟩).2 t ht
    have h := And.intro (hcmp.1.trans (le_div_iff₀ hm₂))
      (And.intro (hcmp.2.1.trans (eq_div_iff hm₂.ne')) (hcmp.2.2.trans (div_le_iff₀ hm₂)))
    simpa [ay, AffineMap.lineMap_apply_module', mul_comm] using h
  · let L := m₁ • LinearMap.fst ℝ ℝ ℝ + m₂ • LinearMap.snd ℝ ℝ ℝ
    have hL : min m₁ m₂ ≤ m₁ * p.1 + m₂ * p.2 := by
      have hpL : p ∈ {z | min m₁ m₂ ≤ L z} := convexHull_min
        (s := ({(1, 0), (0, 1)} : Set (ℝ × ℝ)))
        (by
          rintro z (rfl | rfl)
          · simp [L]
          · simp [L])
        ((convex_Ici (min m₁ m₂)).linear_preimage L)
        (by simpa only [convexHull_pair] using hp)
      exact hpL
    have hcf : c < f p := (hc.2.trans_lt hηb).trans_le (hbound p hp)
    have hcL : c < m₁ * p.1 + m₂ * p.2 := (hc.2.trans_lt gnJ).trans_le hL
    exact ⟨iff_of_false hcf.not_ge hcL.not_ge, iff_of_false hcf.ne' hcL.ne',
      iff_of_true hcf.le hcL.le⟩
end aoI
end
section
open Set Geometry
namespace Polygon
theorem acUU {m n k : ℕ}
    (K : SimplicialComplex ℝ (ℝ × ℝ))
    (u : Fin (m + 4) → ℝ × ℝ) (v : Fin (n + 4) → ℝ × ℝ)
    (w : Fin (k + 4) → ℝ × ℝ)
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (huv : u (Fin.last (m + 3)) = v 0)
    (hvu : v (Fin.last (n + 3)) = u 0)
    (hwu : w 0 = u 0) (hwv : w (Fin.last (k + 3)) = v 0)
    (huK : ∀ i : Fin (m + 3), ({u i.castSucc, u i.succ} : Finset (ℝ × ℝ)) ∈ K.faces)
    (hvK : ∀ i : Fin (n + 3), ({v i.castSucc, v i.succ} : Finset (ℝ × ℝ)) ∈ K.faces)
    (hwK : ∀ i : Fin (k + 3), ({w i.castSucc, w i.succ} : Finset (ℝ × ℝ)) ∈ K.faces)
    (hinter : auJ u ∩ auJ v ⊆ {u 0, v 0})
    (kZ : auJ w \ {u 0, v 0} ⊆ (bcV u v).inside) :
    ∃ d₀ d₁ : Set (ℝ × ℝ),
      c8 (ℝ × ℝ) d₀ (auJ u ∪ auJ w) ∧
      c8 (ℝ × ℝ) d₁ (auJ w ∪ auJ v) ∧
      d₀ ∪ d₁ = closure (bcV u v).inside ∧
      d₀ ∩ d₁ = auJ w ∧
      d₀ ∩ (bcV u v).boundary ℝ = auJ u ∧
      d₁ ∩ (bcV u v).boundary ℝ = auJ v := by
  classical
  let P := bcV u v
  let Q := bcV u (fun i => w i.rev)
  let R := bcV w v
  have hrange {j : ℕ} (a : Fin (j + 2) → ℝ × ℝ) : range a ⊆ auJ a := by
    rintro _ ⟨i, rfl⟩
    exact dtn a i
  have hP : P.vH := kvn K u v huv hvu huK hvK
  have hiP : Function.Injective P := iNV u v hu hv huv hvu
    ((inter_subset_inter (hrange u) (hrange v)).trans hinter)
  have hPb : P.boundary ℝ = auJ u ∪ auJ v := fs6 u v huv hvu
  have j2u : {u 0, v 0} ⊆ auJ w := by
    rintro x (rfl | hx)
    · rw [← hwu]
      exact dtn w 0
    · have hx' : x = v 0 := hx
      rw [hx', ← hwv]
      exact dtn w (Fin.last (k + 3))
  have rKJ : {u 0, v 0} ⊆ auJ u := by
    rintro x (rfl | hx)
    · exact dtn u 0
    · have hx' : x = v 0 := hx
      rw [hx', ← huv]
      exact dtn u (Fin.last (m + 3))
  have acUV : {u 0, v 0} ⊆ auJ v := by
    rintro x (rfl | hx)
    · rw [← hvu]
      exact dtn v (Fin.last (n + 3))
    · have hx' : x = v 0 := hx
      rw [hx']
      exact dtn v 0
  have fzk : auJ w ∩ (auJ u ∪ auJ v) ⊆ {u 0, v 0} := by
    intro x hx
    by_contra hn
    exact (kZ ⟨hx.1, hn⟩).1 (hPb.symm ▸ hx.2)
  have hwP : auJ w ⊆ closure P.inside := by
    intro x hx
    by_cases he : x ∈ ({u 0, v 0} : Set (ℝ × ℝ))
    · apply frontier_subset_closure
      rw [P.aDc hP hiP, hPb]
      exact Or.inl (rKJ he)
    · exact subset_closure (kZ ⟨hx, he⟩)
  have huv' : u (Fin.last (m + 3)) = (fun i : Fin (k + 4) => w i.rev) 0 := by
    simpa only [Fin.rev_zero] using huv.trans hwv.symm
  have bW7 : (fun i => w i.rev) (Fin.last (k + 3)) = u 0 := by
    simpa only [Fin.rev_last] using hwu
  have hwK' : ∀ i : Fin (k + 3),
      ({w i.castSucc.rev, w i.succ.rev} : Finset (ℝ × ℝ)) ∈ K.faces := by
    intro i
    simpa only [Fin.rev_castSucc, Fin.rev_succ, Finset.pair_comm] using hwK i.rev
  have hQ : Q.vH :=
    kvn K u (fun i => w i.rev) huv' bW7 huK hwK'
  have hR : R.vH :=
    kvn K w v hwv (hvu.trans hwu.symm) hwK hvK
  have hiQ : Function.Injective Q := by
    apply iNV u (fun i => w i.rev) hu (hw.comp Fin.rev_injective) huv' bW7
    intro x hx
    have hxw : x ∈ auJ w := by
      rw [← kvi w]
      exact hrange (fun i => w i.rev) hx.2
    simpa only [Fin.rev_zero, hwv] using fzk ⟨hxw, Or.inl (hrange u hx.1)⟩
  have hiR : Function.Injective R := by
    apply iNV w v hw hv hwv (hvu.trans hwu.symm)
    intro x hx
    simpa only [hwu] using fzk ⟨hrange w hx.1, Or.inr (hrange v hx.2)⟩
  obtain ⟨_, oL, agh⟩ := acUx u v w huv hvu hwu hwv
    hP hiP hQ hiQ hR hiR hwP (hinter.trans j2u)
  have hQb : Q.boundary ℝ = auJ u ∪ auJ w := by
    dsimp only [Q]
    rw [fs6 u (fun i => w i.rev) huv' bW7, kvi]
  have hRb : R.boundary ℝ = auJ w ∪ auJ v :=
    fs6 w v hwv (hvu.trans hwu.symm)
  have hd₀ : c8 (ℝ × ℝ) (closure Q.inside) (auJ u ∪ auJ w) := by
    rw [← hQb]
    exact Q.aK1 hQ hiQ
  have hd₁ : c8 (ℝ × ℝ) (closure R.inside) (auJ w ∪ auJ v) := by
    rw [← hRb]
    exact R.aK1 hR hiR
  refine ⟨closure Q.inside, closure R.inside, hd₀, hd₁, oL.symm, agh, ?_, ?_⟩
  · rw [hPb]
    ext x
    constructor
    · rintro ⟨hx, hu' | hv'⟩
      · exact hu'
      · have hxw : x ∈ auJ w := agh ▸ And.intro hx (hd₁.1 (Or.inr hv'))
        exact rKJ (fzk ⟨hxw, Or.inr hv'⟩)
    · exact fun hx => ⟨hd₀.1 (Or.inl hx), Or.inl hx⟩
  · rw [hPb]
    ext x
    constructor
    · rintro ⟨hx, hu' | hv'⟩
      · have hxw : x ∈ auJ w := agh ▸ And.intro (hd₀.1 (Or.inl hu')) hx
        exact acUV (fzk ⟨hxw, Or.inl hu'⟩)
      · exact hv'
    · exact fun hx => ⟨hd₁.1 (Or.inr hx), Or.inr hx⟩
end Polygon
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.abRc {d q A U : Set E}
    (hd : c8 (ℝ × ℝ) d q) {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (hAc : Qf A) (hA : A ⊆ d \ q) (hcl : closure U = A)
    (hint : interior ((Subtype.val : d → E) ⁻¹' A) = (Subtype.val : d → E) ⁻¹' U)
    (hbound : A \ U = P.boundary ℝ) (hne : U.Nonempty) :
    c8 (ℝ × ℝ) A (P.boundary ℝ) := by
  have hUA : U ⊆ A := hcl ▸ subset_closure
  have hAd : A ⊆ d := hA.trans sdiff_subset
  have hUd : U ⊆ d := hUA.trans hAd
  have hBA : P.boundary ℝ ⊆ A := by rw [← hbound]; exact sdiff_subset
  have hBd : P.boundary ℝ ⊆ d := hBA.trans hAd
  obtain ⟨_, C, _, _, _, e, he, heb⟩ := hd
  have bjN := he
  obtain ⟨f, hf, heval⟩ := bjN
  obtain ⟨g, hg, ag6⟩ := he.symm
  have hgf : LeftInvOn g f d := by
    intro x hx
    rw [← heval ⟨x, hx⟩, ← ag6, e.symm_apply_apply]
  have hfg : LeftInvOn f g C := by
    intro y hy
    rw [← ag6 ⟨y, hy⟩, ← heval, e.apply_symm_apply]
  have aEP (x : E) (hx : x ∈ d) : f x ∈ C := by
    rw [← heval ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  have hpre {b : Set E} (hb : b ⊆ d) :
      (Subtype.val : C → (ℝ × ℝ)) ⁻¹' (f '' b) =
        e.symm ⁻¹' ((Subtype.val : d → E) ⁻¹' b) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      change (e.symm y : E) ∈ b
      rw [ag6, ← hxy, hgf (hb hx)]
      exact hx
    · intro hy
      refine ⟨e.symm y, hy, ?_⟩
      rw [← heval (e.symm y), e.apply_symm_apply]
  have fem : f '' A ⊆ interior C := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hnot
    have cW : f x ∈ frontier C := ⟨subset_closure (aEP x (hAd hx)), hnot⟩
    have hq := (heb ⟨x, hAd hx⟩).mpr (by rwa [heval])
    exact (hA hx).2 hq
  have hYC : f '' A ⊆ C := fem.trans interior_subset
  have hVC : f '' U ⊆ C := (image_mono hUA).trans hYC
  have acVO : interior (f '' A) = f '' U := by
    have hrel : interior ((Subtype.val : C → (ℝ × ℝ)) ⁻¹' (f '' A)) =
        (Subtype.val : C → (ℝ × ℝ)) ⁻¹' (f '' U) := by
      rw [hpre hAd, ← e.symm.preimage_interior, hint, ← hpre hUd]
    rw [niZ fem] at hrel
    have heq := congrArg (fun b : Set C => (Subtype.val : C → (ℝ × ℝ)) '' b) hrel
    rwa [image_preimage_eq_of_subset (by
      simpa using (interior_subset.trans hYC : interior (f '' A) ⊆ C)),
      image_preimage_eq_of_subset (by simpa using hVC)] at heq
  have hYc : Qf (f '' A) := hAc.image_of_continuousOn (hf.continuousOn.mono hAd)
  have eo2 : closure (f '' U) = f '' A := by
    apply Subset.antisymm (closure_minimal (image_mono hUA) hYc.isClosed)
    have hc : Qm f (closure U) := by
      rw [hcl]
      exact hf.continuousOn.mono hAd
    simpa only [hcl] using hc.image_closure
  obtain ⟨N, R, hRi, hRs, hRb⟩ :=
    P.brO hP hinj hf hBd (hgf.injOn.mono hBd)
  have hVo : IsOpen (f '' U) := acVO ▸ isOpen_interior
  have cW : frontier (f '' U) = R.boundary ℝ := by
    rw [frontier, eo2, hVo.interior_eq,
      ← (hgf.injOn.mono hAd).image_sdiff_subset hUA, hbound, ← hRb]
  have lU : R.inside = f '' U := R.kku hRs hRi
    hVo (hYc.isBounded.subset (image_mono hUA)) (hne.image f) cW
  have aAc : closure R.inside = f '' A := by rw [lU, eo2]
  obtain ⟨J, hJ⟩ := R.d7h hRs hRi
  have hgD : fF g (closure R.inside) := by
    rw [← hJ.aaN]
    apply hg.restrict J hJ.e0D
    rw [hJ.aaN, aAc]
    exact hYC
  have hDC : closure R.inside ⊆ C := by rwa [aAc]
  have wL {b : Set E} (hb : b ⊆ d) : g '' (f '' b) = b := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      rw [hgf (hb hy)] at hxy
      exact hxy ▸ hy
    · intro hx
      exact ⟨f x, mem_image_of_mem f hx, hgf (hb hx)⟩
  have hpair := (R.aK1 hRs hRi).image hgD (hfg.injOn.mono hDC)
  rwa [aAc, hRb, wL hAd, wL hBd] at hpair
end Set
end
section
open Set Filter
open scoped Topology
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
theorem abmh
    (P : Polygon E (n + 3)) (hP : P.vH) (hinj : Function.Injective P)
    (A : E →ᵃ[ℝ] ℝ) {p q : E} (hpq : p ≠ q)
    (hzero : P.boundary ℝ ∩ {x | A x = 0} = {p, q})
    (ajv : ∀ x ∈ P.boundary ℝ, A x = 0 →
      x ∈ closure (P.boundary ℝ ∩ {y | 0 < A y}) ∧
      x ∈ closure (P.boundary ℝ ∩ {y | A y < 0}))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∃ l r : Set E,
      Disjoint l r ∧ P.boundary ℝ ∩ {x | A x ∈ Icc (-δ) δ} = l ∪ r ∧
      ∃ d₀ : Icc (-δ) δ ≃ₜ l, ∃ d₁ : Icc (-δ) δ ≃ₜ r,
        d₀.f8 ∧ d₁.f8 ∧
        (∀ t, A (d₀ t) = (t : ℝ)) ∧ (∀ t, A (d₁ t) = (t : ℝ)) ∧
        (∀ hz : (0 : ℝ) ∈ Icc (-δ) δ, (d₀ ⟨0, hz⟩ : E) = p) ∧
        (∀ hz : (0 : ℝ) ∈ Icc (-δ) δ, (d₁ ⟨0, hz⟩ : E) = q) := by
  have hp := hzero.symm.subset (mem_insert p {q})
  have hq := hzero.symm.subset (mem_insert_of_mem p (mem_singleton q))
  obtain ⟨ap, bp, hap, hbp, Np, hNp, dp, hdp, rLi, rLj, mWU⟩ :=
    P.rLe hP hinj A hp.1 hp.2
      (ajv p hp.1 hp.2).1 (ajv p hp.1 hp.2).2
  obtain ⟨aq, bq, haq, hbq, Nq, hNq, dq, hdq, rLk, rLl, cg2⟩ :=
    P.rLe hP hinj A hq.1 hq.2
      (ajv q hq.1 hq.2).1 (ajv q hq.1 hq.2).2
  have hNpc : Qf Np := isCompact_iff_compactSpace.mpr dp.compactSpace
  have hNqc : Qf Nq := isCompact_iff_compactSpace.mpr dq.compactSpace
  have hunique {N : Set E} {a b : ℝ} (d : Icc a b ≃ₜ N)
      (hdA : ∀ t, A (d t) = (t : ℝ)) {z : E}
      (hz : (0 : ℝ) ∈ Icc a b) (hd0 : (d ⟨0, hz⟩ : E) = z)
      {x : E} (hx : x ∈ N) (hAx : A x = 0) : x = z := by
    have ht : (d.symm ⟨x, hx⟩ : ℝ) = 0 := by
      rw [← hdA, d.apply_symm_apply]
      exact hAx
    calc
      x = (d (d.symm ⟨x, hx⟩) : E) :=
        (congrArg Subtype.val (d.apply_symm_apply ⟨x, hx⟩)).symm
      _ = d ⟨0, hz⟩ := congrArg (fun t => (d t : E)) (Subtype.ext ht)
      _ = z := hd0
  let U : Set E := interior {x | x ∈ P.boundary ℝ → x ∈ Np ∪ Nq}
  have hpU : p ∈ U := mem_interior_iff_mem_nhds.mpr
    (mWU.mono fun x hx hxP => Or.inl (hx.mp hxP))
  have hqU : q ∈ U := mem_interior_iff_mem_nhds.mpr
    (cg2.mono fun x hx hxP => Or.inr (hx.mp hxP))
  have aO7 : P.boundary ℝ ∩ {x | A x = 0} ⊆ U := by
    rw [hzero]
    exact pair_subset hpU hqU
  obtain ⟨η, hη, acV0⟩ :=
    P.bJ6.kol
      isOpen_interior A.continuous_of_finiteDimensional.continuousOn aO7
  have dJJ : (Np ∩ Nq) ∩ {x | A x = 0} ⊆ (∅ : Set E) := by
    intro x hx
    have hxp := hunique dp rLi ⟨hap.le, hbp.le⟩ (rLj _) hx.1.1 hx.2
    have hxq := hunique dq rLk ⟨haq.le, hbq.le⟩ (rLl _) hx.1.2 hx.2
    exact (hpq (hxp.symm.trans hxq)).elim
  obtain ⟨θ, hθ, acV1⟩ :=
    (hNpc.inter_right hNqc.isClosed).kol
      isOpen_empty A.continuous_of_finiteDimensional.continuousOn dJJ
  let δ := min ε (min η (min θ (min (-ap) (min bp (min (-aq) bq))))) / 2
  have hm : 0 < min ε (min η (min θ (min (-ap) (min bp (min (-aq) bq))))) := by
    simp only [lt_min_iff, neg_pos]
    exact ⟨hε, hη, hθ, hap, hbp, haq, hbq⟩
  have hδ : 0 < δ := half_pos hm
  have hδm : δ < min ε (min η (min θ (min (-ap) (min bp (min (-aq) bq))))) :=
    half_lt_self hm
  simp only [lt_min_iff] at hδm
  obtain ⟨hδε, hδη, hδθ, hδap, hδbp, hδaq, hδbq⟩ := hδm
  have jhq : Icc (-δ) δ ⊆ Icc ap bp := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have kvz : Icc (-δ) δ ⊆ Icc aq bq := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let l := Np ∩ {x | A x ∈ Icc (-δ) δ}
  let r := Nq ∩ {x | A x ∈ Icc (-δ) δ}
  have hdisj : Disjoint l r := by
    apply disjoint_left.mpr
    intro x hx hy
    exact acV1 x ⟨hx.1, hy.1⟩ ((abs_le.mpr hx.2).trans hδθ.le)
  have hcover : P.boundary ℝ ∩ {x | A x ∈ Icc (-δ) δ} = l ∪ r := by
    apply Subset.antisymm
    · intro x hx
      have hxU := acV0 x hx.1 ((abs_le.mpr hx.2).trans hδη.le)
      rcases interior_subset hxU hx.1 with hxp | hxq
      · exact Or.inl ⟨hxp, hx.2⟩
      · exact Or.inr ⟨hxq, hx.2⟩
    · rintro x (hx | hx)
      · exact ⟨hNp hx.1, hx.2⟩
      · exact ⟨hNq hx.1, hx.2⟩
  obtain ⟨d₀, hd₀, hd₀A, i2f⟩ := hdp.rJI A rLi jhq
  obtain ⟨d₁, hd₁, hd₁A, i2g⟩ := hdq.rJI A rLk kvz
  exact ⟨δ, hδ, hδε, l, r, hdisj, hcover, d₀, d₁, hd₀, hd₁, hd₀A, hd₁A,
    fun hz => (i2f ⟨0, hz⟩).trans (rLj _),
    fun hz => (i2g ⟨0, hz⟩).trans (rLl _)⟩
end Polygon
end
section
open Set Geometry
namespace alF
def c5P (r : ℝ) (i : Bool × Bool) : Set (ℝ × ℝ) :=
  uIcc 0 (if i.1 then -r else r) ×ˢ uIcc 0 (if i.2 then -r else r)
private theorem kvA {r x : ℝ} (hr : 0 ≤ r) :
    x ∈ Icc (-r) r ↔ ∃ i : Bool, x ∈ uIcc 0 (if i then -r else r) := by
  constructor
  · intro hx
    by_cases hx0 : x ≤ 0
    · refine ⟨true, ?_⟩
      change x ∈ uIcc 0 (-r)
      rw [uIcc_of_ge (neg_nonpos.mpr hr)]
      exact ⟨hx.1, hx0⟩
    · refine ⟨false, ?_⟩
      change x ∈ uIcc 0 r
      rw [uIcc_of_le hr]
      exact ⟨(lt_of_not_ge hx0).le, hx.2⟩
  · rintro ⟨i, hi⟩
    cases i
    · change x ∈ uIcc 0 r at hi
      rw [uIcc_of_le hr] at hi
      exact ⟨(neg_nonpos.mpr hr).trans hi.1, hi.2⟩
    · change x ∈ uIcc 0 (-r) at hi
      rw [uIcc_of_ge (neg_nonpos.mpr hr)] at hi
      exact ⟨hi.1, hi.2.trans hr⟩
theorem m6I {r : ℝ} (hr : 0 ≤ r) :
    base r = ⋃ i : Bool × Bool, c5P r i := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := (kvA hr).mp hx.1
    obtain ⟨j, hj⟩ := (kvA hr).mp hx.2
    exact mem_iUnion.mpr ⟨(i, j), hi, hj⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨(kvA hr).mpr ⟨i.1, hi.1⟩,
      (kvA hr).mpr ⟨i.2, hi.2⟩⟩
theorem acV9 {E : Type*}
    (ψ : (ℝ × ℝ) → E) {r : ℝ} (hr : 0 ≤ r) :
    ψ '' base r = ⋃ i : Bool × Bool, ψ '' c5P r i := by
  rw [m6I hr, image_iUnion]
theorem acWa
    {E : Type*} [Qa E] [Qc ℝ E]
    (ψ : (ℝ × ℝ) → E) {r : ℝ} (hr : 0 ≤ r) :
    convexJoin ℝ {0} (ψ '' base r) =
      ⋃ i : Bool × Bool, convexJoin ℝ {0} (ψ '' c5P r i) := by
  rw [acV9 ψ hr, convexJoin_iUnion_right]
end alF
open alF
theorem ContinuousAffineEquiv.acWb
    {E F : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F]
    (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E)
    {C O : Set E} (hcv : Convex ℝ C) (hzero : (0 : E) ∈ interior C)
    {p q : E} (hf0 : f 0 = p) (hq : q ∈ frontier C)
    {ρ : ℝ} (hρ : 1 < ρ) (hqp : q = ρ • p)
    (ψ : (ℝ × ℝ) → E) {r : ℝ} (hr : 0 ≤ r)
    (hO : IsOpen O) (hqO : q ∈ O) (hOP : frontier C ∩ O ⊆ ψ '' base r)
    (g : C → F) (L : E →ₗ[ℝ] F)
    (aas : ∀ i : Bool × Bool, ∀ x : C,
      (x : E) ∈ convexJoin ℝ {0} (ψ '' c5P r i) → g x = L x) :
    ∃ δ : ℝ, 0 < δ ∧ f '' box δ ⊆ interior C ∧
      ∀ x : C, (x : E) ∈ f '' box δ → g x = L x := by
  obtain ⟨δ, hδ, agg⟩ := f.acWc
    hcv hzero hf0 hq hρ hqp hO hqO hOP
  refine ⟨δ, hδ, fun x hx => (agg hx).1, ?_⟩
  intro x hx
  have dpp := (agg hx).2
  rw [acWa ψ hr] at dpp
  obtain ⟨i, hi⟩ := mem_iUnion.mp dpp
  exact aas i x hi
end
section
open Set alF
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E] {n : ℕ}
theorem acQ0
    (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (t : Fin (n + 3) → ℝ)
    (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1)
    (R : Fin (n + 3) → ℝ) (hR : ∀ i, 0 < R i)
    (F : Fin (n + 3) → ((ℝ × ℝ) × ℝ) → E)
    (hF : ∀ i, Qm (F i) (box (R i)))
    (lP : ∀ i, F i '' (({0} ×ˢ Icc (-R i) (R i)) ×ˢ {0}) = P.aT2 t i)
    (f : Fin (n + 3) → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E)
    (hfzero : ∀ i, f i 0 = P.atc t i) {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    ∃ r : ℝ, r ∈ Ioo 0 ε ∧ r < q ∧ (∀ i, r < R i) ∧
      ∀ δ : ℝ, δ ≤ r →
        (∀ i, (F i '' ((Icc (-δ) δ ×ˢ Icc (-R i) (R i)) ×ˢ Icc (-δ) δ)) ∩
          (F (finRotate (n + 3) i) ''
            ((Icc (-δ) δ ×ˢ Icc (-R (finRotate (n + 3) i))
              (R (finRotate (n + 3) i))) ×ˢ Icc (-δ) δ)) ⊆
                f (finRotate (n + 3) i) '' interior (box q)) ∧
        ∀ i j, i ≠ j → finRotate (n + 3) i ≠ j → finRotate (n + 3) j ≠ i →
          Disjoint
            (F i '' ((Icc (-δ) δ ×ˢ Icc (-R i) (R i)) ×ˢ Icc (-δ) δ))
            (F j '' ((Icc (-δ) δ ×ˢ Icc (-R j) (R j)) ×ˢ Icc (-δ) δ)) := by
  classical
  let V (i : Fin (n + 3)) : Set E := f i '' interior (box q)
  have hV (i : Fin (n + 3)) : IsOpen (V i) :=
    (f i).toHomeomorph.isOpenMap _ isOpen_interior
  have hmark (i : Fin (n + 3)) : P.atc t i ∈ V i :=
    ⟨0, fxO hq, hfzero i⟩
  let W (i j : Fin (n + 3)) : Set E := if i = j then univ else
    (if finRotate (n + 3) i = j then V j else ∅) ∪
      (if finRotate (n + 3) j = i then V i else ∅)
  have hW (i j : Fin (n + 3)) : IsOpen (W i j) := by
    dsimp only [W]
    split_ifs
    all_goals first
      | exact isOpen_univ
      | apply IsOpen.union <;> first | exact isOpen_empty | exact hV _
  have e5Q (i j : Fin (n + 3)) :
      (F i '' (({0} ×ˢ Icc (-R i) (R i)) ×ˢ {0})) ∩
        (F j '' (({0} ×ˢ Icc (-R j) (R j)) ×ˢ {0})) ⊆ W i j := by
    rw [lP i, lP j]
    by_cases hij : i = j
    · simp only [W, if_pos hij, subset_univ]
    rw [P.acUQ hP hinj t ht hij]
    rintro x ⟨hi | hi, hj | hj⟩
    · exact (hij (P.gXc hP hinj t ht (hi.symm.trans hj))).elim
    · have hji : finRotate (n + 3) j = i :=
        (P.gXc hP hinj t ht (hi.symm.trans hj)).symm
      simp only [W, if_neg hij, if_pos hji]
      exact Or.inr (hi.symm ▸ hmark i)
    · have hij' : finRotate (n + 3) i = j :=
        P.gXc hP hinj t ht (hi.symm.trans hj)
      simp only [W, if_neg hij, if_pos hij']
      exact Or.inl (hj.symm ▸ hmark j)
    · exact (hij ((finRotate (n + 3)).injective
        (P.gXc hP hinj t ht (hi.symm.trans hj)))).elim
  have aqI (i j : Fin (n + 3)) :
      ∃ s : ℝ, s ∈ Ioo 0 ε ∧ s < R i ∧ s < R j ∧
        ∀ δ : ℝ, δ ≤ s →
          (F i '' ((Icc (-δ) δ ×ˢ Icc (-R i) (R i)) ×ˢ Icc (-δ) δ)) ∩
            (F j '' ((Icc (-δ) δ ×ˢ Icc (-R j) (R j)) ×ˢ Icc (-δ) δ)) ⊆ W i j :=
    ac2B (hR i) (hR j) (hF i) (hF j) (hW i j)
      (e5Q i j) hε
  choose s hs hsR hsS adh using aqI
  obtain ⟨r, hr, cQ⟩ :=
    (Set.toFinite (univ : Set (Fin (n + 3) × Fin (n + 3)))).eit
      (fun p => s p.1 p.2) (lt_min hε hq)
  have hrs (i j : Fin (n + 3)) : r < s i j :=
    cQ (i, j) (mem_univ _) (hs i j).1
  have cHf (i : Fin (n + 3)) : i ≠ finRotate (n + 3) i := by
    intro h
    exact P.c6i hinj i (congrArg P h)
  have ac2C (i : Fin (n + 3)) :
      finRotate (n + 3) (finRotate (n + 3) i) ≠ i := by
    simp only [finRotate_apply, add_assoc]
    intro h
    have htwo : (1 : Fin (n + 3)) + 1 = 0 := add_left_cancel
      (show i + (1 + 1) = i + 0 by simpa only [add_zero] using h)
    have hval := congrArg Fin.val htwo
    change (1 % (n + 3) + 1 % (n + 3)) % (n + 3) = 0 at hval
    rw [Nat.mod_eq_of_lt (by omega : 1 < n + 3)] at hval
    norm_num only [Nat.reduceAdd] at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega
  refine ⟨r, ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩,
    hr.2.trans_le (min_le_right _ _), fun i => (hrs i i).trans (hsR i i), ?_⟩
  intro δ hδ
  constructor
  · intro i
    have h := adh i (finRotate (n + 3) i) δ
      (hδ.trans (hrs i (finRotate (n + 3) i)).le)
    simpa only [W, V, if_neg (cHf i), if_pos rfl, if_true,
      if_neg (ac2C i), union_empty]
      using h
  · intro i j hij hi hj
    have h := adh i j δ (hδ.trans (hrs i j).le)
    have hempty : W i j = ∅ := by simp only [W, if_neg hij, if_neg hi, if_neg hj, union_self]
    rw [hempty] at h
    exact disjoint_iff_inter_eq_empty.mpr (Subset.antisymm h (empty_subset _))
end Polygon
end
