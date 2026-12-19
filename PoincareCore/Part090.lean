/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.LocallyConstant.Basic
import PoincareCore.Part085
import PoincareCore.Part086
import PoincareCore.Part087
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => DifferentiableAt
local notation:max "Qh" => HasCompactSupport
local notation:max "Qi" => ContMDiffAt
local notation:max "Qj" => ContMDiff
local notation:max "Qk" => MeasurableSpace
local notation:max "Ql" => ContDiff
local notation:max "Qm" => NormedAddCommGroup
local notation:max "Qn" => ContDiffAt
local notation:max "Qo" => IsCompact
local notation:max "Qp" => BorelSpace
local notation:max "Qq" => OpenPartialHomeomorph
local notation:max "Qr" => PartialDiffeomorph
local notation:max "Qs" => ConnectedSpace
local notation:max "Qt" => IsContinuousRiemannianBundle
local notation:max "Qu" => ContinuousOn
local notation:max "Qv" => NormedSpace
local notation:max "Qw" => Continuous
local notation:max "Qx" => HasDerivAt
local notation:max "Qy" => TendstoUniformlyOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff ENNReal
namespace Poincare.Analysis.Sobolev.aPG
open Weak aOi Poincare.Analysis.Sobolev.Euclidean
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private theorem gi8 {O V : Set E} (hs : V ⊆ O)
    {a : E → Matrix (Fin d) (Fin d) ℝ} {p : Fin d → E → ℝ} {f : E → ℝ}
    (heq : ∀ φ : E → ℝ, Ql ℝ ∞ φ → Qh φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i, ∑ j, a x i j * p j x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, f x * φ x) :
    ∀ φ : E → ℝ, Ql ℝ ∞ φ → Qh φ → tsupport φ ⊆ V →
      (∫ x in V, ∑ i, ∑ j, a x i j * p j x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in V, f x * φ x := by
  intro φ hφ hc ht
  simpa only [Finset.sum_mul] using
    Poincare.Analysis.Elliptic.enZ hs
      (a := a) (q := p) (fun _ _ => rfl) (fun _ _ _ => rfl) heq φ hφ hc ht
omit [NeZero d] in
private theorem nFN {O V : Set E} (hV : IsOpen V) (hs : V ⊆ O)
    {a : E → Matrix (Fin d) (Fin d) ℝ} {u f : E → ℝ} (hu : awB 2 u O)
    (heq : ∀ φ : E → ℝ, Ql ℝ ∞ φ → Qh φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i, ∑ j, a x i j * afg 2 j u O x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, f x * φ x) :
    ∀ φ : E → ℝ, Ql ℝ ∞ φ → Qh φ → tsupport φ ⊆ V →
      (∫ x in V, ∑ i, ∑ j, a x i j * afg 2 j u V x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in V, f x * φ x := by
  have hp (j : Fin d) := fKR (by norm_num) hV hs hu j
  intro φ hφ hc ht
  rw [← gi8 hs heq φ hφ hc ht]
  apply integral_congr_ae
  filter_upwards [eventually_all.mpr hp] with x hx
  simp only [← hx]
omit [NeZero d] in
private theorem aewA {O : Set E} (hO : IsOpen O)
    {a : E → Matrix (Fin d) (Fin d) ℝ} {u v f : E → ℝ}
    (huv : u =ᵐ[volume.restrict O] v)
    (heq : ∀ φ : E → ℝ, Ql ℝ ∞ φ → Qh φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i, ∑ j, a x i j * afg 2 j u O x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, f x * φ x) :
    ∀ φ : E → ℝ, Ql ℝ ∞ φ → Qh φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i, ∑ j, a x i j * afg 2 j v O x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, f x * φ x := by
  have hp (j : Fin d) := gu8 (p := 2) (by norm_num) hO huv j
  intro φ hφ hc ht
  rw [← heq φ hφ hc ht]
  apply integral_congr_ae
  filter_upwards [eventually_all.mpr hp] with x hx
  simp only [← hx]
omit [NeZero d] in
private theorem cqt {W O : Set E} (hWc : Qo (closure W))
    (hO : IsOpen O) (hs : O ⊆ W) {a v : E → ℝ} (ha : Qw a)
    (hv : MemLp v 2 (volume.restrict O)) :
    MemLp (fun x => a x * v x) 2 (volume.restrict O) := by
  obtain ⟨C, hC⟩ := hWc.exists_bound_of_continuousOn ha.continuousOn
  apply hv.of_le_mul (c := C) (ha.aestronglyMeasurable.mul hv.1)
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  simp only [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x (subset_closure (hs hx))) (norm_nonneg _)
private theorem aewB
    (B : apg d univ)
    {W V : Set E} (hW : IsOpen W) (hWc : Qo (closure W))
    (hV : IsOpen V) (hVc : Qo (closure V)) (hVW : closure V ⊆ W)
    {u f : E → ℝ} {p : Fin d → E → ℝ}
    (hu : aLR 2 u (acT d))
    (hf : MemLp f 2 (volume.restrict (W ∩ acT d)))
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict (acT d)))
    (hw : ∀ i, aaK i (p i) u (acT d))
    (heq : ∀ φ : E → ℝ, Ql ℝ ∞ φ → Qh φ →
      tsupport φ ⊆ W ∩ acT d →
      (∫ x in W ∩ acT d, ∑ i, ∑ j, B.a x i j * p j x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in W ∩ acT d, f x * φ x) :
    ac4 2 2 u (V ∩ acT d) := by
  have hWH := hW.inter ayw
  have hVH := hV.inter ayw
  have hsub : V ∩ acT d ⊆ W ∩ acT d :=
    inter_subset_inter_left _ (subset_closure.trans hVW)
  have hF (j : Fin d) : MemLp (fun x => ∑ i : Fin d, B.a x i j * p i x)
      2 (volume.restrict (W ∩ acT d)) :=
    memLp_finsetSum _ (fun i _ => cqt hWc hWH inter_subset_left
      (B.bxB i j).continuous
      ((hp i).mono_measure (Measure.restrict_mono_set volume inter_subset_right)))
  have heq' : ∀ φ : E → ℝ, Ql ℝ ∞ φ → Qh φ →
      tsupport φ ⊆ W ∩ acT d →
      (∫ x in W ∩ acT d, ∑ j : Fin d,
        (∑ i : Fin d, B.a x i j * p i x) *
          fderiv ℝ φ x (EuclideanSpace.single j 1)) =
        ∫ x in W ∩ acT d, f x * φ x := by
    intro φ hφ hc hs
    rw [← heq φ hφ hc hs]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [B.symm x j i]
  apply dN9.hE5 B hVH
    (hVc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left))
    (hu.1.1.mono_measure (Measure.restrict_mono_set volume inter_subset_right))
    (hf.mono_measure (Measure.restrict_mono_set volume hsub))
    (fun i => (hp i).mono_measure (Measure.restrict_mono_set volume inter_subset_right))
    (fun i => (hw i).restrict hVH inter_subset_right)
    (kTv B hW hV hVc hVW hu hf hp hw hF heq')
  exact gi8 hsub heq
private theorem aewC
    (k : ℕ) (B : apg d univ)
    {V : Set E} (hV : IsOpen V) (hVc : Qo (closure V))
    {u f : E → ℝ} (hu0 : aLR 2 u (acT d))
    (hu : ac4 (k + 1) 2 u (acT d)) (hf : ac4 k 2 f (acT d))
    (heq : ∀ φ : E → ℝ, Ql ℝ ∞ φ → Qh φ →
      tsupport φ ⊆ acT d →
      (∫ x in acT d, ∑ i, ∑ j,
        B.a x i j * afg 2 j u (acT d) x *
          fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in acT d, f x * φ x) :
    ac4 (k + 2) 2 u (V ∩ acT d) := by
  induction k generalizing V u f with
  | zero =>
    obtain ⟨W, hW, hVW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hVc
    exact aewB B hW hWc hV hVc hVW hu0
      (hf.memLp.mono_measure (Measure.restrict_mono_set volume inter_subset_right))
      (fun i => aXW hu.aDZ i)
      (fun i => aMo hu.aDZ i)
      (gi8 inter_subset_right heq)
  | succ k ih =>
    let H := acT d
    have hVH : IsOpen (V ∩ H) := hV.inter ayw
    have fGN : Qo (closure (V ∩ H)) :=
      hVc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
    have huV : ac4 (k + 2) 2 u (V ∩ H) :=
      hu.mono_set (by norm_num) hVH inter_subset_right
    have hfV : ac4 (k + 1) 2 f (V ∩ H) :=
      hf.mono_set (by norm_num) hVH inter_subset_right
    have dkm := nFN hVH inter_subset_right hu.aDZ heq
    apply dN9.aewD (k + 1) B hVH fGN
      huV hfV (heq := dkm)
    intro ell hell
    obtain ⟨U, hU, hVU, hUc⟩ := exists_isOpen_superset_and_isCompact_closure hVc
    have hUH : IsOpen (U ∩ H) := hU.inter ayw
    have h7y : Qo (closure (U ∩ H)) :=
      hUc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
    have huU : ac4 (k + 2) 2 u (U ∩ H) :=
      hu.mono_set (by norm_num) hUH inter_subset_right
    have hfU : ac4 (k + 1) 2 f (U ∩ H) :=
      hf.mono_set (by norm_num) hUH inter_subset_right
    obtain ⟨F, hF, hFeq⟩ :=
      dN9.lbf k B hUH h7y huU hfU
        (nFN hUH inter_subset_right hu.aDZ heq) ell
    let p := afg 2 ell u H
    have hp : ac4 (k + 1) 2 p H := hu.bO8 ell
    have hpU : ac4 (k + 1) 2 p (U ∩ H) :=
      hp.mono_set (by norm_num) hUH inter_subset_right
    have a5m : p =ᵐ[volume.restrict (U ∩ H)] afg 2 ell u (U ∩ H) :=
      fKR (by norm_num) hUH inter_subset_right hu.aDZ ell
    have aewE := aewA hUH a5m.symm hFeq
    obtain ⟨χ, hχ, hc, _, hone, hs⟩ :=
      apg.bzR hVc hU hVU
    let v : E → ℝ := fun x => χ x * p x
    have hv0 : aLR 2 v H :=
      sfD hu0
        (hu.le_of_le (by omega : 2 ≤ k + 1 + 1)) hχ hc ell hell
    have hv : ac4 (k + 1) 2 v H :=
      b9A.cfe (k + 1)
        ayw hU hpU hχ hc hs
    obtain ⟨G, hG, aQ4⟩ : ∃ G : E → ℝ, ac4 k 2 G H ∧
        ∀ φ : E → ℝ, Ql ℝ ∞ φ → Qh φ → tsupport φ ⊆ H →
          (∫ x in H, ∑ i, ∑ j, B.a x i j * afg 2 j v H x *
            fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in H, G x * φ x :=
      ⟨_, b9A.k8x k ayw hU
        B.a B.bxB hpU hF hχ hc hs aewE⟩
    have dmI : ac4 (k + 2) 2 v (V ∩ H) := ih hV hVc hv0 hv hG aQ4
    apply (bu0 (by norm_num) hVH
      (v := afg 2 ell u (V ∩ H)) ?_).mp dmI
    have hpV := fKR (by norm_num) hVH inter_subset_right hu.aDZ ell
    filter_upwards [hpV, ae_restrict_mem hVH.measurableSet] with x hx hxV
    change χ x * p x = _
    rw [hone x (subset_closure hxV.1), one_mul]
    exact hx
private theorem sfE
    (k : ℕ) (B : apg d univ)
    {W V : Set E} (hW : IsOpen W) (hV : IsOpen V)
    (hVc : Qo (closure V)) (hVW : closure V ⊆ W)
    {u f : E → ℝ} (hu0 : aLR 2 u (acT d))
    (hu : ac4 (k + 1) 2 u (W ∩ acT d))
    (hf : ac4 k 2 f (W ∩ acT d))
    (heq : ∀ φ : E → ℝ, Ql ℝ ∞ φ → Qh φ →
      tsupport φ ⊆ W ∩ acT d →
      (∫ x in W ∩ acT d, ∑ i, ∑ j,
        B.a x i j * afg 2 j u (W ∩ acT d) x *
          fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in W ∩ acT d, f x * φ x) :
    ac4 (k + 2) 2 u (V ∩ acT d) := by
  obtain ⟨χ, hχ, hc, _, hone, hs⟩ :=
    apg.bzR hVc hW hVW
  let v : E → ℝ := fun x => χ x * u x
  have hv0 : aLR 2 v (acT d) := fGP ayw hu0 hχ hc
  have hv : ac4 (k + 1) 2 v (acT d) :=
    b9A.cfe (k + 1)
      ayw hW hu hχ hc hs
  obtain ⟨F, hF, hFeq⟩ : ∃ F : E → ℝ, ac4 k 2 F (acT d) ∧
      ∀ φ : E → ℝ, Ql ℝ ∞ φ → Qh φ → tsupport φ ⊆ acT d →
        (∫ x in acT d, ∑ i, ∑ j, B.a x i j *
          afg 2 j v (acT d) x *
          fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in acT d, F x * φ x :=
    ⟨_, b9A.k8x k ayw hW
      B.a B.bxB hu hf hχ hc hs heq⟩
  have dmI := aewC k B hV hVc hv0 hv hF hFeq
  apply (bu0 (by norm_num) (hV.inter ayw) (v := u) ?_).mp dmI
  filter_upwards [ae_restrict_mem (hV.inter ayw).measurableSet] with x hx
  exact congrArg (· * u x) (hone x (subset_closure hx.1)) |>.trans (one_mul _)
omit [NeZero d] in
private theorem aewF {W V : Set E}
    (hW : IsOpen W) (hVc : Qo (closure V)) (hVW : closure V ⊆ W) :
    ∃ U, IsOpen U ∧ closure V ⊆ U ∧ Qo (closure U) ∧ closure U ⊆ W := by
  obtain ⟨U₀, hU₀, nFH, nFI⟩ := exists_isOpen_superset_and_isCompact_closure hVc
  obtain ⟨U, hU, hVU, hUW⟩ := hVc.exists_isOpen_closure_subset
    ((hW.inter hU₀).mem_nhdsSet.mpr (subset_inter hVW nFH))
  refine ⟨U, hU, hVU, ?_, fun x hx => (hUW hx).1⟩
  exact nFI.of_isClosed_subset isClosed_closure
    (fun x hx => subset_closure (hUW hx).2)
theorem kTz
    (k : ℕ) (B : apg d univ)
    {W V : Set E} (hW : IsOpen W) (hV : IsOpen V)
    (hVc : Qo (closure V)) (hVW : closure V ⊆ W)
    {u f : E → ℝ} (hu0 : aLR 2 u (acT d))
    (hf : ac4 k 2 f (W ∩ acT d))
    (heq : ∀ φ : E → ℝ, Ql ℝ ∞ φ → Qh φ →
      tsupport φ ⊆ W ∩ acT d →
      (∫ x in W ∩ acT d, ∑ i, ∑ j,
        B.a x i j * afg 2 j u (W ∩ acT d) x *
          fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in W ∩ acT d, f x * φ x) :
    ac4 (k + 2) 2 u (V ∩ acT d) := by
  induction k generalizing V with
  | zero =>
    exact sfE 0 B hW hV hVc hVW hu0
      (ac4.cOY.mpr (awB.mono_set (hW.inter ayw)
        inter_subset_right hu0.1)) hf heq
  | succ k ih =>
    obtain ⟨U, hU, hVU, hUc, hUW⟩ := aewF hW hVc hVW
    have huU : ac4 (k + 2) 2 u (U ∩ acT d) := ih hU hUc hUW hf.le_succ
    have hs : U ∩ acT d ⊆ W ∩ acT d :=
      inter_subset_inter_left _ (subset_closure.trans hUW)
    exact sfE (k + 1) B hU hV hVc hVU hu0 huU
      (hf.mono_set (by norm_num) (hU.inter ayw) hs)
      (nFN (hU.inter ayw) hs
        (awB.mono_set (hW.inter ayw) inter_subset_right hu0.1) heq)
end Poincare.Analysis.Sobolev.aPG
end
end
section
open Set Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem y1n (g : RiemannianMetric n M) (D : aO g)
    {f : M → ℝ} (q₀ : M) {y : Qa ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) q₀).target)
    (hf : Qi (𝓡 n) (𝓘(ℝ, ℝ)) 2 f ((extChartAt (𝓡 n) q₀).symm y))
    (v : Qa ℝ (Fin n)) :
    let e := extChartAt (𝓡 n) q₀
    let B := axQ g e.symm
    let a := (B y).inverse (fderiv ℝ (f ∘ e.symm) y)
    fderiv ℝ (fderiv ℝ (f ∘ e.symm)) y v v =
      D.k8 f (e.symm y)
          (mfderiv (𝓡 n) (𝓡 n) e.symm y v) (mfderiv (𝓡 n) (𝓡 n) e.symm y v) +
        fderiv ℝ B y v v a - fderiv ℝ B y a v v / 2 := by
  let e := extChartAt (𝓡 n) q₀
  let B := axQ g e.symm
  let a := (B y).inverse (fderiv ℝ (f ∘ e.symm) y)
  have hq : e.symm y ∈ (chartAt (Qa ℝ (Fin n)) q₀).source := by
    simpa only [e, extChartAt_source] using e.map_target hy
  have hh := qdo g D q₀ hq hf v
  have hk := qdl g D q₀ v a hq
  have aaL (w : Qa ℝ (Fin n)) :
      FiberBundle.extend (Qa ℝ (Fin n))
          (E := Qb (𝓡 n)) (x := q₀) w (e.symm y) =
        mfderiv (𝓡 n) (𝓡 n) e.symm y w := by
    rw [f1N q₀ w hq, e.right_inv hy]
  dsimp only at hh hk
  rw [e.right_inv hy, aaL v] at hh
  rw [← j2B g q₀ hy v v a,
    ← j2B g q₀ hy a v v, aaL a,
    g.symm, qdp g q₀ hy (hf.mdifferentiableAt two_ne_zero),
    aaL v] at hk
  dsimp only
  change fderiv ℝ (fderiv ℝ (f ∘ e.symm)) y v v =
    D.k8 f (e.symm y)
        (mfderiv (𝓡 n) (𝓡 n) e.symm y v) (mfderiv (𝓡 n) (𝓡 n) e.symm y v) +
      fderiv ℝ B y v v a - fderiv ℝ B y a v v / 2
  linarith
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qs M] [T3Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
omit [T3Space M] in
theorem mjY
    (hL : an6 F T iE) (G : alj F T iE p)
    {a b : ℝ} (ha : 0 < a) (hbmax : b < iE) :
    ∃ L : ℝ, ∀ τ ∈ Icc a b, ∃ q : M, aat F T p q τ ≤ L := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let Z : Qb (𝓡 n) p := 0
  let A := fun τ : ℝ ↦ G.toapa.action Z τ / (2 * Real.sqrt τ)
  have hA : Qu A (Icc a b) := by
    dsimp only [A]
    refine ContinuousOn.div ?_ (by fun_prop) ?_
    · apply G.cSo.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn
      intro τ hτ
      exact ⟨mem_univ _, ha.trans_le hτ.1, hτ.2.trans_lt hbmax⟩
    · intro τ hτ
      exact mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
        (Real.sqrt_pos.mpr (ha.trans_le hτ.1)).ne'
  obtain ⟨L, biT⟩ := isCompact_Icc.bddAbove_image hA
  refine ⟨L, ?_⟩
  intro τ hτ
  refine ⟨G.gamma Z τ, (iE0 hL G Z τ
    (ha.trans_le hτ.1) (hτ.2.trans_lt hbmax)).trans ?_⟩
  exact biT (mem_image_of_mem A hτ)
theorem qea
    (hL : an6 F T iE) (G : alj F T iE p)
    (akk : aKl F T iE)
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbmax : b < iE) :
    Qu (fun τ : ℝ ↦ sInf (range (fun q ↦ aat F T p q τ))) (Icc a b) ∧
      ∀ τ ∈ Icc a b, ∃ q : M,
        aat F T p q τ = sInf (range (fun y ↦ aat F T p y τ)) := by
  obtain ⟨L, hcomp⟩ := mjY hL G ha hbmax
  obtain ⟨K, hK, hsub⟩ := y3C hL G ko acn
    (ha.trans_le hab) hbmax L
  have hf : Qw (fun z : Icc a b × M ↦ aat F T p z.2 z.1) :=
    (eXw hL akk p).comp_continuous
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
      (fun z ↦ ⟨mem_univ _, ha.trans_le z.1.property.1, z.1.property.2.trans_lt hbmax⟩)
  constructor
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact y3D
      (f := fun τ : Icc a b ↦ fun q ↦ aat F T p q τ) hf hK
      (fun τ q hq ↦ hsub τ (ha.trans_le τ.property.1) τ.property.2 q hq)
      (fun τ ↦ hcomp τ τ.property)
  · intro τ hτ
    have sO : Qw (fun q : M ↦ aat F T p q τ) :=
      (eXw hL akk p).comp_continuous
        (continuous_id.prodMk continuous_const)
        (fun _ ↦ ⟨mem_univ _, ha.trans_le hτ.1, hτ.2.trans_lt hbmax⟩)
    obtain ⟨q, _, _, hq⟩ := qeb sO hK
      (hsub τ (ha.trans_le hτ.1) hτ.2) (hcomp τ hτ)
    exact ⟨q, hq⟩
theorem y3B
    (hL : an6 F T iE) (G : alj F T iE p)
    (akk : aKl F T iE)
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T)) :
    Qu (fun τ : ℝ ↦ sInf (range (fun q ↦ aat F T p q τ))) (Ioo 0 iE) ∧
      ∀ τ ∈ Ioo 0 iE, ∃ q : M,
        aat F T p q τ = sInf (range (fun y ↦ aat F T p y τ)) := by
  constructor
  · intro τ hτ
    have hc := (qea hL G akk ko acn
      (a := τ / 2) (b := (τ + iE) / 2) (by linarith [hτ.1])
      (by linarith [hτ.1, hτ.2]) (by linarith [hτ.2])).1
    exact (hc.continuousAt (Icc_mem_nhds (by linarith [hτ.1])
      (by linarith [hτ.2]))).continuousWithinAt
  · intro τ hτ
    exact (qea hL G akk ko acn
      hτ.1 le_rfl hτ.2).2 τ ⟨le_rfl, le_rfl⟩
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qs M] [T3Space M] [Qk M] [Qp M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ}
theorem qcY
    (hL : an6 F T iE)
    (akk : aKl F T iE)
    (ko : Icc (T - iE) T ⊆ J) (p : M) :
    Nonempty (fpl F T iE p) := by
  obtain ⟨G⟩ := akk.euq p
  exact ⟨{
    ahS := G.cBb
    ahS_open := G.aJi.open_target
    ahS_time := G.qd4
    dFY := fun z hz ↦ ⟨G.cBc z hz⟩
    iCj := fun _ hτ hmax ↦
      jGh hL akk ko G hτ hmax
    continuous := eXw hL akk p
    jZS := qdh hL akk ko p
    qc2 := y0k akk G }⟩
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem qdr (g : RiemannianMetric n M) (D : aO g)
    {f : M → ℝ} (q₀ : M) {y : Qa ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) q₀).target)
    (hf : Qi (𝓡 n) (𝓘(ℝ, ℝ)) 2 f ((extChartAt (𝓡 n) q₀).symm y)) :
    let e := extChartAt (𝓡 n) q₀
    let B := axQ g e.symm
    let ρ := asc g e.symm
    let a := fun z ↦ (B z).inverse (fderiv ℝ (f ∘ e.symm) z)
    ρ y * D.laplacian f (e.symm y) =
      LinearMap.trace ℝ (Qa ℝ (Fin n))
        (fderiv ℝ (fun z ↦ ρ z • a z) y).toLinearMap := by
  let e := extChartAt (𝓡 n) q₀
  let B := axQ g e.symm
  let ρ := asc g e.symm
  let a := fun z ↦ (B z).inverse (fderiv ℝ (f ∘ e.symm) z)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hB : Qn ℝ 1 B y :=
    ((euD g q₀).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q₀).mem_nhds hy)).of_le (by simp)
  have hρ : Qg ℝ ρ y :=
    ((j2C g q₀).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q₀).mem_nhds hy)).differentiableAt (by simp)
  have hD := gMt q₀ hy
  have j2F : Function.Injective (mfderiv (𝓡 n) (𝓡 n) e.symm y) := by
    obtain ⟨L, hL⟩ := hD
    rw [← hL]
    exact L.injective
  obtain ⟨C, hC⟩ := j0x g hD
  have hnorm (v w : Qa ℝ (Fin n)) : B y (C v) (C w) = inner ℝ v w := by
    change g.inner (e.symm y)
      (mfderiv (𝓡 n) (𝓡 n) e.symm y (C v))
      (mfderiv (𝓡 n) (𝓡 n) e.symm y (C w)) = _
    rw [hC, hC, f0S]
  have hi := f1O (B y)
    (fun _ hv ↦ gMu g q₀ hy hv)
  have ha : Qg ℝ a y :=
    (j2D hB (iE5 q₀ hy hf) hi).differentiableAt
      one_ne_zero
  have htrace := qdw b (B y) C hnorm (fderiv ℝ a y).toLinearMap
  have ab7 : D.laplacian f (e.symm y) =
      LinearMap.trace ℝ (Qa ℝ (Fin n)) (fderiv ℝ a y).toLinearMap +
        (∑ i : Fin n, fderiv ℝ B y (a y) (C (b i)) (C (b i))) / 2 := by
    rw [← qdv g D f (e.symm y), htrace]
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [e, B, a, b, ContinuousLinearMap.coe_coe, hC] using
      y1u g D q₀ hy hf (C (b i))
  have hdρ := y3w g hB j2F C hC (a y)
  have hprod := qdx hρ ha
  dsimp only
  change ρ y * D.laplacian f (e.symm y) = _
  rw [hprod, ab7, hdρ]
  ring
end PoincareMT.abG
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
open PoincareMT.Homothety
namespace PoincareMT.aNR
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
omit [Qe (𝓡 n) ∞ M] in
theorem yKT [T2Space M] (Q : ℝ) (_hQ : 0 < Q) (a : ℝ) :
    Qj ((𝓘(ℝ)).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)) ∞
      (fun p : ℝ × M ↦ (am6 Q a p.1, p.2)) := by
  have ht : Qj ((𝓘(ℝ)).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun p : ℝ × M ↦ am6 Q a p.1) := by
    change Qj ((𝓘(ℝ)).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun p : ℝ × M ↦ a + p.1 / Q)
    have lB : Ql ℝ ∞ (fun t : ℝ ↦ a + t / Q) :=
      contDiff_const.add (contDiff_id.div_const Q)
    exact lB.contMDiff.comp contMDiff_fst
  exact ht.prodMk contMDiff_snd
theorem aNS (g : RiemannianMetric n M) (Q : ℝ) (hQ : 0 < Q) :
    ame g (ado g Q hQ)
      (Diffeomorph.refl (𝓡 n) M ∞) Q := by
  intro x u v
  rw [Diffeomorph.coe_refl]
  change ((ado g Q hQ).inner x)
      (mfderiv (𝓡 n) (𝓡 n) (fun y : M => y) x u)
      (mfderiv (𝓡 n) (𝓡 n) (fun y : M => y) x v) = Q * (g.inner x u) v
  have hfun : (fun y : M => y) = (@id M) := rfl
  rw [hfun, mfderiv_id]
  simp only [ContinuousLinearMap.id_apply, bHZ]
theorem yKU
    [T2Space M] [SecondCountableTopology M]
    (I : mO) (F : bY n M I.domain)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    RiemannianMetric.ahF
      (fun s ↦ ado (F.metric (am6 Q a s)) Q hQ)
      (alD Q hQ a I).domain := by
  unfold RiemannianMetric.ahF
  let r : ℝ × M → ℝ × M := fun p ↦ (am6 Q a p.1, p.2)
  let f0W : ℝ × M → Bundle.TotalSpace
      (Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ)
      (fun x : M ↦ Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ) :=
    fun p ↦ Bundle.TotalSpace.mk'
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      (E := fun x : M ↦ Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)
      p.2 ((F.metric p.1).inner p.2)
  let edS : ℝ × M → Bundle.TotalSpace
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      (fun x : M ↦ Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ) :=
    fun p ↦ Bundle.TotalSpace.mk'
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      (E := fun x : M ↦ Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)
      p.2 ((ado (F.metric (am6 Q a p.1)) Q hQ).inner p.2)
  have hr : Qj ((𝓘(ℝ)).prod (𝓡 n)) ((𝓘(ℝ)).prod (𝓡 n)) ∞ r := by
    exact yKT Q hQ a
  have hmap : (alD Q hQ a I).domain ×ˢ Set.univ ⊆
      r ⁻¹' (I.domain ×ˢ Set.univ) := by
    intro p hp
    exact ⟨(a4i Q hQ a I p.1).1 hp.1, trivial⟩
  have hcomp : Qf ((𝓘(ℝ)).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ,
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (f0W ∘ r) ((alD Q hQ a I).domain ×ˢ Set.univ) := by
    exact F.smooth.comp hr.contMDiffOn hmap
  intro p hp
  have hold := Bundle.contMDiffWithinAt_totalSpace.mp (hcomp p hp)
  let e := trivializationAt
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      (fun x : M ↦ Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ) p.2
  have hbase : (fun q : ℝ × M ↦ q.2) ⁻¹' e.baseSet ∈
      𝓝[(alD Q hQ a I).domain ×ˢ Set.univ] p := by
    apply mem_nhdsWithin_of_mem_nhds
    exact (continuousAt_snd.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _)))
  let : ∀ x : M, IsTopologicalAddGroup (Qb (𝓡 n) x →L[ℝ] ℝ) := by
    intro x
    infer_instance
  let : ∀ x : M, IsTopologicalAddGroup
      (Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ) := by
    intro x
    infer_instance
  let : ∀ x : M, ContinuousAdd (Qb (𝓡 n) x →L[ℝ] ℝ) := by
    intro x
    exact (inferInstance :
      IsTopologicalAddGroup (Qb (𝓡 n) x →L[ℝ] ℝ)).toContinuousAdd
  let : ∀ x : M, ContinuousSMul ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := by
    intro x
    infer_instance
  let : e.IsLinear ℝ := by
    dsimp [e]
    rw [hom_trivializationAt]
    refine ⟨?_⟩
    intro b hb
    exact (Bundle.Pretrivialization.continuousLinearMap.isLinear
      (RingHom.id ℝ)
      (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p.2)
      (trivializationAt (Qa ℝ (Fin n) →L[ℝ] ℝ)
        (fun x : M ↦ Qb (𝓡 n) x →L[ℝ] ℝ) p.2)).linear b hb
  have jU := (contMDiffWithinAt_const (I := (𝓘(ℝ)).prod (𝓡 n))
      (I' := 𝓘(ℝ))
      (n := ∞) (x := p) (c := Q)).smul hold.2
  change ContMDiffWithinAt ((𝓘(ℝ)).prod (𝓡 n))
    ((𝓡 n).prod 𝓘(ℝ,
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
    edS ((alD Q hQ a I).domain ×ˢ Set.univ) p
  refine Bundle.contMDiffWithinAt_totalSpace.mpr ⟨?_, ?_⟩
  · exact contMDiffWithinAt_snd
  · refine jU.congr_of_eventuallyEq ?_ ?_
    · apply Filter.eventually_of_mem
      · exact hbase
      · intro q hq
        change q.2 ∈ e.baseSet at hq
        change (e (edS q)).2 = Q • (e (f0W (r q))).2
        apply (e.linear ℝ hq).2
    · change (e (edS p)).2 = Q • (e (f0W (r p))).2
      apply (e.linear ℝ (FiberBundle.mem_baseSet_trivializationAt' p.2)).2
theorem fNN
    [T2Space M] [SecondCountableTopology M]
    (I : mO) (F : bY n M I.domain)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    Nonempty (bIN F Q hQ a) := by
  let g : ℝ → RiemannianMetric n M :=
    fun s ↦ ado (F.metric (am6 Q a s)) Q hQ
  let D : ∀ s, aO (g s) :=
    fun s ↦ aol (F.connection (am6 Q a s)) Q hQ
  let J := (alD Q hQ a I).domain
  let an1 : bY n M J := by
    refine {
      metric := g
      connection := D
      interval := (alD Q hQ a I).ordConnected
      nontrivial := (alD Q hQ a I).nontrivial
      smooth := ?_
      equation := ?_ }
    · exact yKU I F Q hQ a
    · intro t ht x u v
      let t₀ := am6 Q a t
      have ht₀ : t₀ ∈ I.domain := (a4i Q hQ a I t).1 ht
      have lB : HasDerivWithinAt (fun s : ℝ ↦ am6 Q a s)
          (1 / Q) J t := by
        simpa [am6, Function.id_def] using
          (((hasDerivAt_id t).div_const Q).const_add a).hasDerivWithinAt
      have yKV : Set.MapsTo (fun s : ℝ ↦ am6 Q a s) J I.domain := by
        intro s hs
        exact (a4i Q hQ a I s).1 hs
      have heq := (F.equation t₀ ht₀ x u v).comp t lB yKV
      have p7n := heq.const_mul Q
      change HasDerivWithinAt
        (fun s : ℝ ↦ Q * (F.metric (am6 Q a s)).inner x u v)
        _ J t at p7n
      have asQ := cGE
        (F.metric t₀) (ado (F.metric t₀) Q hQ)
        (Diffeomorph.refl (𝓡 n) M ∞) Q hQ
        (aNS (F.metric t₀) Q hQ)
        (F.connection t₀) (aol (F.connection t₀) Q hQ) x u v
      have l3w :
          (aol (F.connection t₀) Q hQ).e4 x u v =
            (F.connection t₀).e4 x u v := by
        rw [Diffeomorph.coe_refl] at asQ
        change (aol (F.connection t₀) Q hQ).e4 x
            (mfderiv (𝓡 n) (𝓡 n) (fun y : M => y) x u)
            (mfderiv (𝓡 n) (𝓡 n) (fun y : M => y) x v) =
          (F.connection t₀).e4 x u v at asQ
        have hfun : (fun y : M => y) = (@id M) := rfl
        rw [hfun, mfderiv_id] at asQ
        simpa only [ContinuousLinearMap.id_apply] using asQ
      have hderiv : -2 * (D t).e4 x u v =
          Q * (-2 * (F.connection t₀).e4 x u v * (1 / Q)) := by
        dsimp [D, t₀]
        rw [← l3w]
        field_simp [hQ.ne']
        ring
      rw [hderiv]
      simpa [g, bHZ] using p7n
  refine ⟨{ flow := an1, ahN := ?_, bkE := ?_, ctA := ?_ }⟩
  · intro s x u v
    dsimp [an1]
    simp [g, bHZ]
  · intro s
    dsimp [an1]
    exact aNS (F.metric (am6 Q a s)) Q hQ
  · intro _ _ _ s
    dsimp [an1]
    exact b4U
      (F.metric (am6 Q a s)) (g s)
      (Diffeomorph.refl (𝓡 n) M ∞) Q hQ
      (aNS (F.metric (am6 Q a s)) Q hQ)
end PoincareMT.aNR
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Bundle
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J K : Set ℝ}
noncomputable def cmV
    (F : bY n M J) (c : ℝ) (hc : 0 < c) (τ : ℝ)
    (hKJ : MapsTo (fun s : ℝ ↦ τ + s / c) K J)
    (hK : K.OrdConnected) (hne : K.Nontrivial) : bY n M K where
  metric s := ac3 (F.metric (τ + s / c)) c hc
  connection s := asA (F.metric (τ + s / c))
    (F.connection (τ + s / c)) c hc
  interval := hK
  nontrivial := hne
  smooth := by
    have hf : Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M ↦ p.1) (K ×ˢ univ) := contMDiffOn_fst
    have hcst : Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun _ : ℝ × M ↦ c⁻¹) (K ×ˢ univ) := contMDiffOn_const
    have htime : Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun p : ℝ × M ↦ (τ + p.1 / c, p.2)) (K ×ˢ univ) := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, div_eq_mul_inv,
        mul_comm c⁻¹] using
        ((contMDiffOn_const (c := τ)).add (hcst.smul hf)).prodMk
          (contMDiffOn_snd (M := ℝ) (N := M))
    have hs := F.smooth.comp htime (fun p hp ↦ ⟨hKJ hp.1, hp.2⟩)
    intro p hp
    have hsp := hs p hp
    rw [Bundle.contMDiffWithinAt_totalSpace] at hsp ⊢
    refine ⟨hsp.1, ?_⟩
    let E := Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ
    let : Qm E := inferInstanceAs
      (Qm
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ))
    let : Qv ℝ E := inferInstanceAs
      (Qv ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ))
    let V := fun x : M ↦ Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ
    let (x : M) : ContinuousAdd (Qb (𝓡 n) x →L[ℝ] ℝ) :=
      inferInstanceAs (ContinuousAdd (Qa ℝ (Fin n) →L[ℝ] ℝ))
    let : VectorBundle ℝ E V := inferInstanceAs
      (VectorBundle ℝ
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
        (fun x : M ↦ Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ))
    let e := trivializationAt E V p.2
    let : e.IsLinear ℝ := trivialization_linear ℝ (F := E) (E := V) e
    have he : ∀ᶠ q : ℝ × M in 𝓝[K ×ˢ univ] p, q.2 ∈ e.baseSet :=
      continuous_snd.continuousWithinAt (e.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt E V p.2))
    have hconst : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun _ : ℝ × M ↦ c) (K ×ˢ univ) p := contMDiffWithinAt_const
    apply (hconst.smul hsp.2).congr_of_eventuallyEq
    · filter_upwards [he] with q hq
      exact ((e.linear ℝ hq).map_smul c
        ((F.metric (τ + q.1 / c)).inner q.2))
    · exact ((e.linear ℝ (FiberBundle.mem_baseSet_trivializationAt E V p.2)).map_smul c
        ((F.metric (τ + p.1 / c)).inner p.2))
  equation := by
    intro s hs x u v
    have hinner : HasDerivWithinAt (fun r : ℝ ↦ τ + r / c) c⁻¹ K s := by
      simpa only [one_div, id_eq] using
        (((hasDerivAt_id s).div_const c).const_add τ).hasDerivWithinAt
    have o9 := F.equation (τ + s / c) (hKJ hs) x u v
    have hcomp := (o9.comp s hinner hKJ).const_mul c
    simpa only [Function.comp_def, a0l, dj1,
      show c * (-2 * (F.connection (τ + s / c)).e4 x u v * c⁻¹) =
        -2 * (F.connection (τ + s / c)).e4 x u v by field_simp] using hcomp
theorem p7m
    (F : bY n M J) (c : ℝ) (hc : 0 < c) (τ : ℝ)
    (hKJ : MapsTo (fun s : ℝ ↦ τ + s / c) K J)
    (hK : K.OrdConnected) (hne : K.Nontrivial) (s : ℝ) :
    (F.cmV c hc τ hKJ hK hne).metric s =
      ac3 (F.metric (τ + s / c)) c hc := rfl
end PoincareMT.bY
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
private theorem kIL {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ι → ι → ι → κ → κ → κ → κ → ℝ) :
    (∑ a, ∑ b, ∑ d, ∑ e, ∑ i, ∑ j, ∑ k, ∑ l, f a b d e i j k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b, ∑ d, ∑ e, f a b d e i j k l := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a : (ι × ι) × (ι × ι) ↦
      fun i : (κ × κ) × (κ × κ) ↦
        f a.1.1 a.1.2 a.2.1 a.2.2 i.1.1 i.1.2 i.2.1 i.2.2))
private theorem emU {ι : Type*} [Fintype ι] {d : ℕ}
    (f : (Fin (d + 1) → ι) → ℝ) :
    (∑ p, f p) = ∑ a, ∑ q, f (Fin.cons a q) := by
  calc
    (∑ p, f p) = ∑ p : ι × (Fin d → ι), f (Fin.cons p.1 p.2) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) ↦ ι)).symm _ _
        (fun p ↦ congrArg f (Fin.cons_self_tail p).symm)
    _ = _ := Fintype.sum_prod_type _
private theorem kIM {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] (b : Module.Basis ι ℝ E)
    (R : MultilinearMap ℝ (fun _ : Fin 4 ↦ E) ℝ) (v : Fin 4 → E) :
    R v = ∑ i, ∑ j, ∑ k, ∑ l,
      (b.repr (v 0) i * b.repr (v 1) j * b.repr (v 2) k * b.repr (v 3) l) *
        R ![b i, b j, b k, b l] := by
  classical
  conv_lhs => rw [show v = (fun a ↦ ∑ i, b.repr (v a) i • b i) by
    funext a; exact (b.sum_repr (v a)).symm]
  rw [R.map_sum]
  simp only [R.map_smul_univ, smul_eq_mul, emU, Fin.cons_zero,
    Fintype.sum_unique, Fin.prod_univ_succ, Fin.prod_univ_zero]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  simp only [Fin.cons_succ, mul_one]
  ring_nf
  congr 1
  apply congrArg R
  funext a
  fin_cases a <;> rfl
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem jL1
    (g : RiemannianMetric n M) (D : aO g)
    (c : ℝ) (hc : 0 < c) (x : M) (hD : D.aaO x) :
    (asA g D c hc).aaO x := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := (g.orthonormalBasis x).toBasis
  let v := (ac3 g c hc).orthonormalBasis x
  let U := fun a i ↦ b.repr (v a) i
  obtain ⟨R, hR⟩ := D.ene x
  intro A hA
  let B := fun i j ↦ ∑ a, ∑ d, A a d * U a i * U d j
  have hB : aO.dMi _ B := by
    intro i j
    dsimp only [B]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro a _
    rw [hA d a]
    ring
  have hexpand (a d e f) : D.jW x (v a) (v d) (v e) (v f) =
      ∑ i, ∑ j, ∑ k, ∑ l, (U a i * U d j * U e k * U f l) *
        D.jW x (b i) (b j) (b k) (b l) := by
    simpa [← hR, aO.wX, U] using
      kIM b R ![v a, v d, v e, v f]
  have afR : (∑ a, ∑ d, ∑ e, ∑ f,
      A a d * A e f * D.jW x (v a) (v d) (v e) (v f)) =
      D.bVG x B := by
    simp only [hexpand, Finset.mul_sum]
    rw [kIL]
    unfold aO.bVG
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [B]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    change _ = A a d * U a i * U d j * (A e f * U e k * U f l) *
      D.jW x (b i) (b j) (b k) (b l)
    ring
  change 0 ≤ ∑ a, ∑ d, ∑ e, ∑ f,
    A a d * A e f * (asA g D c hc).jW
      x (v a) (v d) (v e) (v f)
  simp only [c7x]
  simp_rw [show ∀ a d e f, A a d * A e f *
      (c * D.jW x (v a) (v d) (v e) (v f)) =
      c * (A a d * A e f * D.jW x (v a) (v d) (v e) (v f)) by
    intros; ring]
  simp_rw [← Finset.mul_sum]
  rw [afR]
  exact mul_nonneg hc.le (hD B hB)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aNR
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {I : mO} {g : ℝ → RiemannianMetric n M}
noncomputable def drt
    (P : aYX g I) (p : P.e9.Point) :
    Qb (𝓡 n) p.2 ≃L[ℝ] P.e9.Horizontal p :=
  (P.aGg.abS p.1 p.2).trans
    (ContinuousLinearEquiv.ofEq
      (bUp P.e9.rW (P.amx.tol9 p))
      (bUp P.e9.rW p)
      (congrArg (fun q : P.e9.Point ↦
        (show Submodule ℝ (ahC n) from
          bUp P.e9.rW q)) (P.bIM p)))
theorem p7q
    (P : aYX g I) (p : P.e9.Point)
    (v : Qb (𝓡 n) p.2) :
    (drt P p v).val =
      mfderiv (gI n) (gI n) P.aLW p (0, v) := by
  let : Qd (EuclideanHalfSpace 1) I.domain := (P.oZ.interval I).chartedSpace
  let : Qe (𝓡∂ 1) ∞ I.domain := (P.oZ.interval I).isManifold
  change (P.aGg.abS p.1 p.2 v).val = _
  let j : M → (P.oZ.interval I).Point × M := fun y ↦ (p.1, y)
  have hj : MDifferentiable (𝓡 n) (gI n) j :=
    mdifferentiable_const.prodMk mdifferentiable_id
  have hfun : (fun y : M ↦ P.amx.tol9 (p.1, y)) =
      P.aLW ∘ j := by
    funext y
    exact (P.bIM _).trans (P.c0K _).symm
  have heq := mfderiv_congr (I := 𝓡 n) (I' := gI n) (x := p.2) hfun
  have hcomp := mfderiv_comp p.2 (P.aLW.mdifferentiable (by simp) _)
    (hj p.2)
  have hvalue := congrArg (fun L : Qa ℝ (Fin n) →L[ℝ]
      ahC n ↦ L v) (heq.trans hcomp)
  change mfderiv (𝓡 n) (gI n)
      (fun y : M ↦ P.amx.tol9 (p.1, y)) p.2 v =
    mfderiv (gI n) (gI n) P.aLW p
      (mfderiv (𝓡 n) (gI n) j p.2 v) at hvalue
  have hright : mfderiv (𝓡 n) (gI n) j p.2 v = (0, v) := by
    rw [show mfderiv (𝓡 n) (gI n) j p.2 =
      ContinuousLinearMap.inr ℝ (TangentSpace (𝓡∂ 1) p.1) (TangentSpace (𝓡 n) p.2) from
      mfderiv_prod_right]
    rfl
  rw [hright] at hvalue
  exact (P.aGg.abS_eq p.1 p.2 v).trans hvalue
theorem p7r
    (P : aYX g I) (p : P.e9.Point)
    (u v : Qb (𝓡 n) p.2) :
    P.e9.q8.inner p (drt P p u)
      (drt P p v) = (g p.1.val).inner p.2 u v := by
  have d7 := P.aGg.ahN p.1 p.2 u v
  rw [P.dQ4] at d7
  have aeF (q : P.e9.Point) (hq : q = p)
      (e : Qb (𝓡 n) p.2 ≃L[ℝ] P.e9.Horizontal q) :
      P.e9.q8.inner p
        (e.trans (ContinuousLinearEquiv.ofEq
          (bUp P.e9.rW q)
          (bUp P.e9.rW p)
          (congrArg (fun r : P.e9.Point ↦
            (show Submodule ℝ (ahC n) from
              bUp P.e9.rW r)) hq)) u)
        (e.trans (ContinuousLinearEquiv.ofEq
          (bUp P.e9.rW q)
          (bUp P.e9.rW p)
          (congrArg (fun r : P.e9.Point ↦
            (show Submodule ℝ (ahC n) from
              bUp P.e9.rW r)) hq)) v) =
      P.e9.q8.inner q (e u) (e v) := by
    subst q
    rfl
  exact (aeF _ (P.bIM p) _).trans d7.symm
noncomputable def cCR
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (source : aYX g I)
    {g' : ℝ → RiemannianMetric n M}
    (target : aYX g' (alD Q hQ a I)) :
    Diffeomorph (gI n) (gI n)
      target.e9.Point source.e9.Point ∞ :=
  target.aLW.symm.trans
    (((f0X I Q hQ a (source.oZ.interval I)
      (target.oZ.interval (alD Q hQ a I))).symm.prodCongr
        (Diffeomorph.refl (𝓡 n) M ∞)).trans source.aLW)
theorem me8
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (source : aYX g I)
    {g' : ℝ → RiemannianMetric n M}
    (target : aYX g' (alD Q hQ a I))
    (p : (target.oZ.interval (alD Q hQ a I)).Point × M) :
    cCR Q hQ a source target (target.aLW p) =
      source.aLW (dVG Q hQ a I p) := by
  simp only [cCR, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.symm_apply_apply]
  rfl
theorem j0B
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (source : aYX g I)
    {g' : ℝ → RiemannianMetric n M}
    (target : aYX g' (alD Q hQ a I))
    (p : target.e9.Point) :
    cCR Q hQ a source target p =
      dVG Q hQ a I p := by
  have h := me8 Q hQ a source target p
  simpa only [target.c0K, source.c0K] using h
theorem me9
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (source : aYX g I)
    {g' : ℝ → RiemannianMetric n M}
    (target : aYX g' (alD Q hQ a I))
    (p : (target.oZ.interval (alD Q hQ a I)).Point × M)
    (b : ℝ) (v : Qb (𝓡 n) p.2) :
    mfderiv (gI n) (gI n)
      (cCR Q hQ a source target) (target.aLW p)
      (mfderiv (gI n) (gI n) target.aLW p
        (b • (target.oZ.interval (alD Q hQ a I)).apD p.1,
          v)) =
    mfderiv (gI n) (gI n) source.aLW
      (dVG Q hQ a I p)
      ((b / Q) • (source.oZ.interval I).apD
        (dVG Q hQ a I p).1, v) := by
  let e := (f0X I Q hQ a (source.oZ.interval I)
    (target.oZ.interval (alD Q hQ a I))).symm
  let d := e.prodCongr (Diffeomorph.refl (𝓡 n) M ∞)
  let f := cCR Q hQ a source target
  have hd : mfderiv (gI n) (gI n) d p
      (b • (target.oZ.interval (alD Q hQ a I)).apD p.1,
        v) =
      ((b / Q) • (source.oZ.interval I).apD (d p).1, v) := by
    rw [Diffeomorph.coe_prodCongr, mfderiv_prodMap
      (e.mdifferentiable (by simp) _) ((Diffeomorph.refl (𝓡 n) M ∞).mdifferentiable (by simp) _)]
    change (mfderiv (𝓡∂ 1) (𝓡∂ 1) e p.1
        (b • (target.oZ.interval (alD Q hQ a I)).apD p.1),
      mfderiv (𝓡 n) (𝓡 n) (Diffeomorph.refl (𝓡 n) M ∞) p.2 v) =
      ((b / Q) • (source.oZ.interval I).apD (e p.1), v)
    have he : mfderiv (𝓡∂ 1) (𝓡∂ 1) e p.1
        ((target.oZ.interval (alD Q hQ a I)).apD p.1) =
        (1 / Q : ℝ) • (source.oZ.interval I).apD (e p.1) :=
      p7s I Q hQ a _ _ p.1
    have hi : mfderiv (𝓡 n) (𝓡 n) (Diffeomorph.refl (𝓡 n) M ∞) p.2 v = v := by
      change mfderiv (𝓡 n) (𝓡 n) (@id M) p.2 v = v
      rw [mfderiv_id]
      rfl
    rw [map_smul, he, hi, smul_smul, mul_one_div]
  have hfun : f ∘ target.aLW = source.aLW ∘ d := by
    funext q
    exact me8 Q hQ a source target q
  have hdiff := mfderiv_congr (I := gI n) (I' := gI n)
    (x := p) hfun
  rw [mfderiv_comp _ (f.mdifferentiable (by simp) _)
      (target.aLW.mdifferentiable (by simp) _),
    mfderiv_comp _ (source.aLW.mdifferentiable (by simp) _)
      (d.mdifferentiable (by simp) _)] at hdiff
  have hvalue := congrArg (fun L : ahC n →L[ℝ] ahC n ↦
      L (b • (target.oZ.interval (alD Q hQ a I)).apD p.1,
        v)) hdiff
  change mfderiv (gI n) (gI n) f (target.aLW p)
      (mfderiv (gI n) (gI n) target.aLW p
        (b • (target.oZ.interval (alD Q hQ a I)).apD p.1,
          v)) =
    mfderiv (gI n) (gI n) source.aLW (d p)
      (mfderiv (gI n) (gI n) d p
        (b • (target.oZ.interval (alD Q hQ a I)).apD p.1,
          v)) at hvalue
  rw [hd] at hvalue
  exact hvalue
theorem yK0
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (source : aYX g I)
    {g' : ℝ → RiemannianMetric n M}
    (target : aYX g' (alD Q hQ a I))
    (p : target.e9.Point) :
    mfderiv (gI n) (gI n)
      (cCR Q hQ a source target) p (target.e9.ajt p) =
      (1 / Q : ℝ) • source.e9.ajt
        (cCR Q hQ a source target p) := by
  have h := me9 Q hQ a source target p 1 0
  have hs := congrArg (fun v ↦ (1 / Q : ℝ) • v)
    (source.mfa (dVG Q hQ a I p))
  rw [← map_smul] at hs
  change mfderiv (gI n) (gI n) source.aLW
      (dVG Q hQ a I p)
      ((1 / Q : ℝ) • (source.oZ.interval I).apD
        (dVG Q hQ a I p).1,
        (1 / Q : ℝ) • (0 : Qb (𝓡 n) p.2)) = _ at hs
  rw [smul_zero] at hs
  have hp := mfderiv_congr_point (I := gI n) (I' := gI n)
    (f := cCR Q hQ a source target) (target.c0K p)
  rw [hp] at h
  change @Eq (ahC n) _ _ at h hs ⊢
  have hvalue := h.trans hs
  simp only [one_smul, target.mfa] at hvalue
  let L : ahC n →L[ℝ] ahC n :=
    mfderiv (gI n) (gI n)
      (cCR Q hQ a source target) p
  let χt : target.e9.Point → ahC n := target.e9.ajt
  let χs : source.e9.Point → ahC n := source.e9.ajt
  change L (χt (target.aLW p)) =
    (1 / Q : ℝ) • χs (source.aLW (dVG Q hQ a I p)) at hvalue
  change L (χt p) = (1 / Q : ℝ) • χs (cCR Q hQ a source target p)
  simpa only [target.c0K, source.c0K,
    j0B] using hvalue
noncomputable def p7v
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (source : aYX g I)
    {g' : ℝ → RiemannianMetric n M}
    (target : aYX g' (alD Q hQ a I))
    (p : target.e9.Point) :
    target.e9.Horizontal p ≃L[ℝ]
      source.e9.Horizontal (cCR Q hQ a source target p) :=
  (drt target p).symm.trans
    (drt source (cCR Q hQ a source target p))
theorem yK1
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (source : aYX g I)
    {g' : ℝ → RiemannianMetric n M}
    (target : aYX g' (alD Q hQ a I))
    (p : target.e9.Point) (v : target.e9.Horizontal p) :
    (p7v Q hQ a source target p v).val =
      mfderiv (gI n) (gI n)
        (cCR Q hQ a source target) p v.val := by
  let w := (drt target p).symm v
  have hv : v.val =
      mfderiv (gI n) (gI n) target.aLW p (0, w) := by
    rw [← p7q]
    exact congrArg Subtype.val ((drt target p).apply_symm_apply v).symm
  change (drt source
    (cCR Q hQ a source target p) w).val = _
  rw [p7q, j0B, hv]
  have h := me9 Q hQ a source target p 0 w
  have hp := mfderiv_congr_point (I := gI n) (I' := gI n)
    (f := cCR Q hQ a source target) (target.c0K p)
  rw [hp] at h
  change @Eq (ahC n) _ _ at h ⊢
  simp only [zero_smul, zero_div] at h
  exact h.symm
theorem yKZ [Nonempty M]
    (F : bY n M I.domain) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (R : bIN F Q hQ a)
    (source : asF F.metric I)
    (target : asF R.flow.metric (alD Q hQ a I)) :
    Nonempty (p7p R source target) := by
  refine ⟨{
    j0C := (source.equation_iff F.connection).2 F.equation
    yK2 := (target.equation_iff R.flow.connection).2 R.flow.equation
    comparison := cCR Q hQ a source.product target.product
    ev5 := j0B Q hQ a source.product target.product
    aLn := me8 Q hQ a source.product target.product
    yK3 := me9 Q hQ a
      source.product target.product
    lkz := yK0 Q hQ a source.product target.product
    j0D := p7v Q hQ a source.product target.product
    yK4 := yK1 Q hQ a
      source.product target.product
    lxd := ?_ }⟩
  intro p u v
  let u' := (drt target.product p).symm u
  let v' := (drt target.product p).symm v
  change target.product.e9.q8.inner p u v =
    Q * source.product.e9.q8.inner
      (cCR Q hQ a source.product target.product p)
      (drt source.product
        (cCR Q hQ a source.product target.product p) u')
      (drt source.product
        (cCR Q hQ a source.product target.product p) v')
  rw [p7r, j0B]
  have ht := p7r target.product p u' v'
  rw [(drt target.product p).apply_symm_apply,
    (drt target.product p).apply_symm_apply] at ht
  rw [ht]
  exact R.ahN p.1.val p.2 u' v'
end PoincareMT.aNR
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qk M] [Qp M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qs M]
theorem zda
    {S : akq 3 M} {G : apL S}
    (q : a3l G) : Nonempty (mmm q) := by
  let := q.a4E
  let := q.a61
  let := q.a62
  let := q.product.aFT
  let := q.product.aUV
  let := q.product.aZ7
  let := q.bAN
  let := q.bF1
  let := q.bTy
  obtain ⟨e, he⟩ := q.f0z
  refine ⟨{
    mmn := q.mmq
    f2e := e
    imw := he
    lTe_transport := ?_
    zdd := ?_ }⟩
  · intro t ht x v w
    unfold aO.oH
    rw [(q.product.f0B t).bdj
      (q.dDe t) isOpen_univ q.do7.contMDiffOn
      (fun y _ a b => q.eWA t ht y a b) (mem_univ x)]
    rw [q.eWA t ht x v v,
      q.eWA t ht x w w, q.eWA t ht x v w]
  · intro t ht x v w
    unfold aO.oH
    rw [(G.flow.connection t).bdj
      (q.dDe t) isOpen_univ e.contMDiff.contMDiffOn
      (fun y _ a b => he t ht y a b) (mem_univ x)]
    rw [he t ht x v v, he t ht x w w, he t ht x v w]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
private theorem zkY {V : Type*} [Qm V] [Qv ℝ V]
    (u v : V) : Ql ℝ ∞
      (fun B : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ => asL B u v) := by
  have hf : Ql ℝ ∞ (fun B : V →L[ℝ] V →L[ℝ] ℝ => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).contDiff
  have hf' : Ql ℝ ∞ (fun B : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V (V →L[ℝ] ℝ)).contDiff
  unfold asL
  fun_prop
variable {n : ℕ} {α : Type*} {l : Filter α}
  {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
  {g : RiemannianMetric n (Qa ℝ (Fin n))}
private theorem qjZ
    (aiq : ∀ i, aO (aa1 i)) (D : aO g)
    (a75 : α → Qa ℝ (Fin n)) (x u : Qa ℝ (Fin n))
    {ckj : α → Qa ℝ (Fin n)} {v : Qa ℝ (Fin n)}
    (hzero : Tendsto (fun i => (aa1 i).jd (a75 i)) l
      (𝓝 (g.jd x)))
    (hone : Tendsto (fun i => fderiv ℝ (aa1 i).jd (a75 i)) l
      (𝓝 (fderiv ℝ g.jd x)))
    (hv : Tendsto ckj l (𝓝 v)) :
    Tendsto (fun i => (aiq i).aeZ u (ckj i) (a75 i)) l
      (𝓝 (D.aeZ u v x)) := by
  let V := Qa ℝ (Fin n)
  have hinv : (g.jd x).IsInvertible := by convert! g.akx x
  have hi := (hinv.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp hzero
  have hk : Qw (fun p : (V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) × V =>
      asL p.1 u p.2) := by
    have hf : Qw (fun B : V →L[ℝ] V →L[ℝ] ℝ => B.flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous
    have hf' : Qw (fun B : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ => B.flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ V V (V →L[ℝ] ℝ)).continuous
    unfold asL
    fun_prop
  have hK := hk.continuousAt.tendsto.comp (hone.prodMk_nhds hv)
  simp_rw [aeZ, bbL]
  convert! (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    (hi.prodMk_nhds hK) using 1
private theorem zkZ
    (aiq : ∀ i, aO (aa1 i)) (D : aO g)
    (a75 : α → Qa ℝ (Fin n)) (x u v : Qa ℝ (Fin n))
    (hzero : Tendsto (fun i => (aa1 i).jd (a75 i)) l
      (𝓝 (g.jd x)))
    (hone : Tendsto (fun i => fderiv ℝ (aa1 i).jd (a75 i)) l
      (𝓝 (fderiv ℝ g.jd x)))
    (htwo : Tendsto (fun i => fderiv ℝ (fderiv ℝ (aa1 i).jd) (a75 i)) l
      (𝓝 (fderiv ℝ (fderiv ℝ g.jd) x))) :
    Tendsto (fun i => fderiv ℝ ((aiq i).aeZ u v) (a75 i)) l
      (𝓝 (fderiv ℝ (D.aeZ u v) x)) := by
  let V := Qa ℝ (Fin n)
  let G := V →L[ℝ] V →L[ℝ] ℝ
  let B := V →L[ℝ] G
  let Φ : G × B → V := fun q => q.1.inverse (asL q.2 u v)
  have hΦ (g₀ : RiemannianMetric n V) (y : V) :
      Qn ℝ ∞ Φ (g₀.jd y, fderiv ℝ g₀.jd y) := by
    have hi : (g₀.jd y).IsInvertible := by convert! g₀.akx y
    have hI : Qn ℝ ∞ (fun q : G × B => q.1.inverse)
        (g₀.jd y, fderiv ℝ g₀.jd y) := by
      have hh : Qn ℝ ∞ (ContinuousLinearMap.inverse : G → _) (g₀.jd y) :=
        hi.contDiffAt_map_inverse
      exact hh.comp (g₀.jd y, fderiv ℝ g₀.jd y)
        contDiffAt_fst
    have hK : Qn ℝ ∞ (fun q : G × B => asL q.2 u v)
        (g₀.jd y, fderiv ℝ g₀.jd y) :=
      (zkY u v).contDiffAt.comp _ contDiffAt_snd
    exact hI.clm_apply hK
  have hchain (g₀ : RiemannianMetric n V) (D₀ : aO g₀) (y : V) :
      fderiv ℝ (D₀.aeZ u v) y =
        (fderiv ℝ Φ (g₀.jd y, fderiv ℝ g₀.jd y)).comp
          ((fderiv ℝ g₀.jd y).prod
            (fderiv ℝ (fderiv ℝ g₀.jd) y)) := by
    have hG := g₀.afL y
    have hB := hG.fderiv_right (m := ∞) (by simp)
    have hc := ((hΦ g₀ y).differentiableAt (by simp)).hasFDerivAt.comp y
      (((hG.differentiableAt (by simp)).hasFDerivAt).prodMk
        ((hB.differentiableAt (by simp)).hasFDerivAt))
    have heq : D₀.aeZ u v =
        Φ ∘ (fun z => (g₀.jd z, fderiv ℝ g₀.jd z)) := by
      funext z
      exact D₀.bbL z u v
    rw [heq]
    exact hc.fderiv
  simp_rw [hchain]
  have hdΦ := ((hΦ g x).continuousAt_fderiv (by simp)).tendsto.comp (hzero.prodMk_nhds hone)
  have hp : Qw (fun q : B × (V →L[ℝ] B) => q.1.prod q.2) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous
  have hd := hp.continuousAt.tendsto.comp (hone.prodMk_nhds htwo)
  exact (continuous_fst.clm_comp continuous_snd).continuousAt.tendsto.comp (hdΦ.prodMk_nhds hd)
theorem p41
    (aiq : ∀ i, aO (aa1 i)) (D : aO g)
    (a75 : α → Qa ℝ (Fin n)) (x u v w z : Qa ℝ (Fin n))
    (hzero : Tendsto (fun i => (aa1 i).jd (a75 i)) l
      (𝓝 (g.jd x)))
    (hone : Tendsto (fun i => fderiv ℝ (aa1 i).jd (a75 i)) l
      (𝓝 (fderiv ℝ g.jd x)))
    (htwo : Tendsto (fun i => fderiv ℝ (fderiv ℝ (aa1 i).jd) (a75 i)) l
      (𝓝 (fderiv ℝ (fderiv ℝ g.jd) x))) :
    Tendsto (fun i => (aiq i).jW (a75 i) u v w z) l
      (𝓝 (D.jW x u v w z)) := by
  have hc a b := qjZ aiq D a75 x a hzero hone
    (tendsto_const_nhds (x := b))
  have hd a b (c : Qa ℝ (Fin n)) :=
    (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      ((zkZ aiq D a75 x a b hzero hone htwo).prodMk_nhds
        (tendsto_const_nhds (x := c)))
  have hn a b c := qjZ aiq D a75 x a hzero hone (hc b c)
  have kq : Tendsto (fun i => (aiq i).curvature (a75 i) u v z) l
      (𝓝 (D.curvature x u v z)) := by
    simp_rw [bZJ]
    convert! ((hd v z u).add (hn u v z)).sub ((hd u z v).add (hn v u z)) using 1
  have hp := (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    (hzero.prodMk_nhds kq)
  convert! (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    (hp.prodMk_nhds (tendsto_const_nhds (x := w))) using 1
theorem zk0
    {aa1 : α → RiemannianMetric 2 (Qa ℝ (Fin 2))}
    {g : RiemannianMetric 2 (Qa ℝ (Fin 2))}
    (aiq : ∀ i, aO (aa1 i)) (D : aO g)
    (a75 : α → Qa ℝ (Fin 2)) (x : Qa ℝ (Fin 2))
    (hzero : Tendsto (fun i => (aa1 i).jd (a75 i)) l
      (𝓝 (g.jd x)))
    (hone : Tendsto (fun i => fderiv ℝ (aa1 i).jd (a75 i)) l
      (𝓝 (fderiv ℝ g.jd x)))
    (htwo : Tendsto (fun i => fderiv ℝ (fderiv ℝ (aa1 i).jd) (a75 i)) l
      (𝓝 (fderiv ℝ (fderiv ℝ g.jd) x))) :
    Tendsto (fun i => (aiq i).aF (a75 i)) l (𝓝 (D.aF x)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hdet (g₀ : RiemannianMetric 2 (Qa ℝ (Fin 2))) (y : Qa ℝ (Fin 2)) :
      g₀.inner y (b 0) (b 0) * g₀.inner y (b 1) (b 1) -
        g₀.inner y (b 0) (b 1) * g₀.inner y (b 1) (b 0) ≠ 0 := by
    have h := g₀.jjf y (LinearMap.id) Function.injective_id
    change (Matrix.of (fun a c : Fin 2 => g₀.inner y (b a) (b c))).det ≠ 0 at h
    simpa only [Matrix.det_fin_two, Matrix.of_apply] using h
  have heq (g₀ : RiemannianMetric 2 (Qa ℝ (Fin 2))) (D₀ : aO g₀)
      (y : Qa ℝ (Fin 2)) :
      D₀.aF y = 2 * D₀.jW y (b 0) (b 1) (b 0) (b 1) /
        (g₀.inner y (b 0) (b 0) * g₀.inner y (b 1) (b 1) -
          g₀.inner y (b 0) (b 1) * g₀.inner y (b 1) (b 0)) := by
    rw [D₀.cYp]
    field_simp [hdet g₀ y]
  have hcoeff (a c : Fin 2) :=
    ((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      (((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
        (hzero.prodMk_nhds (tendsto_const_nhds (x := b a)))).prodMk_nhds
          (tendsto_const_nhds (x := b c))))
  have kq := p41 aiq D a75 x
    (b 0) (b 1) (b 0) (b 1) hzero hone htwo
  simp_rw [heq]
  exact (tendsto_const_nhds.mul kq).div
    (((hcoeff 0 0).mul (hcoeff 1 1)).sub ((hcoeff 0 1).mul (hcoeff 1 0))) (hdet g x)
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric
theorem p40
    {n : ℕ} {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (a75 : α → Qa ℝ (Fin n)) (x : Qa ℝ (Fin n))
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (Qa ℝ (Fin n)))
    (h : ∀ r : ℕ, r ≤ 2 → ∀ a c : ι,
      Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (aa1 i).inner y (b a) (b c)) (a75 i)) l
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x))) :
    Tendsto (fun i => (aa1 i).jd (a75 i)) l
      (𝓝 (g.jd x)) ∧
    Tendsto (fun i => fderiv ℝ (aa1 i).jd (a75 i)) l
      (𝓝 (fderiv ℝ g.jd x)) ∧
    Tendsto (fun i => fderiv ℝ (fderiv ℝ (aa1 i).jd) (a75 i)) l
      (𝓝 (fderiv ℝ (fderiv ℝ g.jd) x)) := by
  have hev (r : ℕ) (hr : r ≤ 2) (a c : ι)
      (v : Fin r → Qa ℝ (Fin n)) :
      Tendsto (fun i => (iteratedFDeriv ℝ r (aa1 i).jd (a75 i) v)
        (b a) (b c)) l
        (𝓝 ((iteratedFDeriv ℝ r g.jd x v) (b a) (b c))) := by
    have hh := (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin r => Qa ℝ (Fin n)) ℝ v).continuous.continuousAt.tendsto.comp
        (h r hr a c)
    simpa only [Function.comp_def, ContinuousMultilinearMap.apply_apply,
      eJF] using hh
  refine ⟨?_, ?_, ?_⟩
  · apply Poincare.Analysis.ceV b
    intro a
    apply Poincare.Analysis.ceV b
    intro c
    simpa using hev 0 (by omega) a c (fun i => Fin.elim0 i)
  · apply Poincare.Analysis.ceV b
    intro u
    apply Poincare.Analysis.ceV b
    intro a
    apply Poincare.Analysis.ceV b
    intro c
    simpa using hev 1 (by omega) a c (fun _ => b u)
  · apply Poincare.Analysis.ceV b
    intro u
    apply Poincare.Analysis.ceV b
    intro v
    apply Poincare.Analysis.ceV b
    intro a
    apply Poincare.Analysis.ceV b
    intro c
    simpa [iteratedFDeriv_two_apply] using
      hev 2 (by omega) a c (fun j => if j = 0 then b u else b v)
end PoincareMT.RiemannianMetric
namespace PoincareMT.aO
theorem zk1
    {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric 2 (Qa ℝ (Fin 2))}
    {g : RiemannianMetric 2 (Qa ℝ (Fin 2))}
    (aiq : ∀ i, aO (aa1 i)) (D : aO g)
    (a75 : α → Qa ℝ (Fin 2)) (x : Qa ℝ (Fin 2))
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (Qa ℝ (Fin 2)))
    (h : ∀ r : ℕ, r ≤ 2 → ∀ a c : ι,
      Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (aa1 i).inner y (b a) (b c)) (a75 i)) l
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x))) :
    Tendsto (fun i => (aiq i).aF (a75 i)) l (𝓝 (D.aF x)) := by
  obtain ⟨hzero, hone, htwo⟩ :=
    RiemannianMetric.p40 a75 x b h
  exact zk0 aiq D a75 x hzero hone htwo
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem qgB (g : RiemannianMetric n M)
    {γ : ℝ → M} {I : Set ℝ} (hI : IsOpen I)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 n) 1 γ I) :
    Qu (fun t => g.cV (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) I := by
  have hunit : Qj 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 0
      (fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    intro t
    apply contMDiffAt_totalSpace.mpr
    refine ⟨contMDiffAt_id, ?_⟩
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
        (n := 0) (x := t) (c := (1 : ℝ)))
  have hv : Qf 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 0
      (fun t => (⟨γ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ)⟩ :
        TotalSpace (Qa ℝ (Fin n)) (Qb (𝓡 n)))) I := by
    have h := (hγ.contMDiffOn_tangentMapWithin (m := 0) (by norm_num)
      hI.uniqueMDiffOn).comp hunit.contMDiffOn (fun t ht => ht)
    apply h.congr
    intro t ht
    simp only [Function.comp_def, tangentMapWithin]
    rw [mfderivWithin_of_mem_nhds (hI.mem_nhds ht)]
  intro t ht
  have hγt := ((hγ t ht).of_le (by norm_num : (0 : ℕ∞ω) ≤ 1)).contMDiffAt
    (hI.mem_nhds ht)
  have hvt := (hv t ht).contMDiffAt (hI.mem_nhds ht)
  have h := (((g.contMDiff (γ t)).of_le (by simp : (0 : ℕ∞ω) ≤ ∞)).comp t hγt).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := fun _ : M => ℝ) hvt hvt
  have hh := (contMDiffAt_totalSpace.mp h).2
  exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
    hh.continuousAt.continuousWithinAt
theorem toReal_edist_endpoints_le_of_interior_bound [T3Space M] [PreconnectedSpace M]
    (g : RiemannianMetric n M) {γ : ℝ → M} {τ B : ℝ} (hτ : 0 < τ)
    (hγ : Qu γ (Icc 0 τ))
    (hB : ∀ a b : ℝ, 0 < a → a ≤ b → b < τ → (g.edist (γ a) (γ b)).toReal ≤ B) :
    (g.edist (γ 0) (γ τ)).toReal ≤ B := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < τ / 2 :=
    Ioo_mem_nhdsGT (by positivity)
  have he0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have heτ : Tendsto (fun ε : ℝ => τ - ε) (𝓝[>] 0) (𝓝 τ) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub he0
  have h0 : Tendsto (fun ε : ℝ => γ ε) (𝓝[>] 0) (𝓝 (γ 0)) := by
    apply (hγ 0 ⟨le_rfl, hτ.le⟩).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨he0, hev.mono (fun ε hε => ⟨hε.1.le, by linarith⟩)⟩
  have ht : Tendsto (fun ε : ℝ => γ (τ - ε)) (𝓝[>] 0) (𝓝 (γ τ)) := by
    apply (hγ τ ⟨hτ.le, le_rfl⟩).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨heτ, hev.mono (fun ε hε => ⟨by linarith, by linarith⟩)⟩
  have hd : Tendsto (fun ε : ℝ => g.edist (γ ε) (γ (τ - ε))) (𝓝[>] 0)
      (𝓝 (g.edist (γ 0) (γ τ))) := h0.edist ht
  apply le_of_tendsto ((ENNReal.continuousAt_toReal (g.edist_ne_top _ _)).tendsto.comp hd)
  exact hev.mono (fun ε hε => hB ε (τ - ε) hε.1 (by linarith) (by linarith))
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
namespace aO
theorem dcv {g : RiemannianMetric 2 M}
    (D : aO g) (x : M) (u v : Qb (𝓡 2) x) :
    D.e4 x u v = D.aF x / 2 * g.inner x u v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hd : Module.finrank ℝ (Qb (𝓡 2) x) = 2 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace]
    simp
  have hnorm (i) : g.inner x (b i) (b i) = 1 := b.inner_eq_ite i i |>.trans (if_pos rfl)
  have dMA : (∑ i, g.inner x u (b i) * g.inner x (b i) v) = g.inner x u v :=
    b.sum_inner_mul_inner u v
  dsimp only [b] at hnorm dMA
  unfold e4
  simp_rw [D.cYp, hnorm, mul_one]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, dMA]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hd, nsmul_eq_mul]
  ring
end aO
namespace akq
end akq
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.bY.Splitting
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem dSn
    (D : aO g) (hD : D.adt) (x : M)
    (m5 : ∀ v : Qb (𝓡 n) x, 0 ≤ D.e4 x v v)
    {v : Qb (𝓡 n) x} (hv : D.e4 x v v = 0)
    (w : Qb (𝓡 n) x) : D.e4 x v w = 0 := by
  let B : LinearMap.BilinForm ℝ (Qb (𝓡 n) x) :=
    ∑ i, D.a3N x
    (g.orthonormalBasis x i) (g.orthonormalBasis x i)
  have hB (u z : Qb (𝓡 n) x) : B u z = D.e4 x u z := by
    simp [B, aO.e4, LinearMap.sum_apply]
  have hsym : LinearMap.IsSymm B := by
    constructor
    intro u z
    change B u z = B z u
    rw [hB, hB]
    exact (hD.2.2.2.1 x u z u z).2.2.2
  have hk := (B.apply_apply_same_eq_zero_iff (by simpa only [hB] using m5) hsym).mp
    (by simpa only [hB] using hv)
  have heq := LinearMap.congr_fun (LinearMap.mem_ker.mp hk) w
  simpa only [hB, LinearMap.zero_apply] using heq
theorem vL0
    (D : aO g) (hD : D.adt) (x : M)
    (hsec : ∀ u w : Qb (𝓡 n) x, 0 ≤ D.jW x u w u w)
    {v : Qb (𝓡 n) x} (hv : D.e4 x v v = 0)
    (u w : Qb (𝓡 n) x) : D.jW x u v w v = 0 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let B : LinearMap.BilinForm ℝ (Qb (𝓡 n) x) :=
    D.a3N x v v
  let b := g.orthonormalBasis x
  have hB (z q : Qb (𝓡 n) x) : B z q = D.jW x z v q v := rfl
  have hsym : LinearMap.IsSymm B := ⟨fun z q => (hD.2.2.2.1 x z v q v).2.1⟩
  have hnonneg : ∀ z, 0 ≤ B z z := fun z => hsec z v
  have htrace : (∑ i, B (b i) (b i)) = 0 := by
    have heq (i) : B (b i) (b i) = D.jW x v (b i) v (b i) := by
      rw [hB, D.awa, D.ayW, neg_neg]
    simp_rw [heq]
    exact hv
  have hzero (i) : B (b i) = 0 := by
    apply LinearMap.mem_ker.mp
    apply (B.apply_apply_same_eq_zero_iff hnonneg hsym).mp
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg (b j))).mp htrace i
      (Finset.mem_univ i)
  rw [← hB, ← b.sum_repr' u]
  simp only [map_sum, map_smul, hzero, smul_zero, Finset.sum_const_zero,
    LinearMap.zero_apply]
theorem fiK
    (D : aO g) (hD : D.adt) (x : M)
    (hsec : ∀ u w : Qb (𝓡 n) x, 0 ≤ D.jW x u w u w)
    {v : Qb (𝓡 n) x} (hv : D.e4 x v v = 0)
    (u w z : Qb (𝓡 n) x) : D.jW x v u w z = 0 := by
  have hdiag (y : Qb (𝓡 n) x) : D.jW x v y v y = 0 := by
    rw [D.awa, D.ayW, neg_neg]
    exact vL0 D hD x hsec hv y y
  have hrad (y q : Qb (𝓡 n) x) : D.jW x v y q y = 0 := by
    let B : LinearMap.BilinForm ℝ (Qb (𝓡 n) x) :=
      D.a3N x y y
    have hsym : LinearMap.IsSymm B := ⟨fun c d => (hD.2.2.2.1 x c y d y).2.1⟩
    have hk := (B.apply_apply_same_eq_zero_iff (fun c => hsec c y) hsym).mp (hdiag y)
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hk) q
  have mD (y q r : Qb (𝓡 n) x) :
      D.jW x v y q r + D.jW x v r q y = 0 := by
    have h := hrad (y + r) q
    simp only [D.cki, D.b8Z] at h
    rw [hrad y q, hrad r q] at h
    linarith
  have cuj := (hD.2.2.2.1 x v u w z).2.2.1
  have h1 := mD u w z
  have h2 := mD w u z
  have h3 := (hD.2.2.2.1 x u w v z).2.1
  have h4 := D.awa x w v u z
  have h5 := D.ayW x v z w u
  linarith
theorem o2P
    (D : aO g) (hD : D.adt) (x : M)
    (hsec : ∀ u w : Qb (𝓡 n) x, 0 ≤ D.jW x u w u w)
    {v : Qb (𝓡 n) x} (hv : D.e4 x v v = 0)
    (w : Qb (𝓡 n) x) : D.bhf x v w = 0 := by
  have m5 : ∀ u : Qb (𝓡 n) x, 0 ≤ D.e4 x u u :=
    fun u => Finset.sum_nonneg fun i _ => hsec u (g.orthonormalBasis x i)
  unfold aO.bhf
  simp only [fiK D hD x hsec hv,
    dSn D hD x m5 hv,
    zero_mul, Finset.sum_const_zero, mul_zero, sub_self]
end PoincareMT.bY.Splitting
end
section
open Set
universe u
namespace PoincareMT.je
theorem lZi
    {K : agd} (p : afC K)
    {F : kW.{u}} {O : adG F}
    {base Q T : ℝ} (hBase : base ∈ Ico (wO p.i) O.H)
    (hH : O.H ≤ wO (p.i + 1)) (hQ : 128 ≤ Q)
    (aoM : Q * (base - T) ∈ Icc (0 : ℝ) 1) :
    T ∈ abg O ∩ aOG p := by
  have a3W : 0 < Q := by linarith only [hQ]
  have axr : T ≤ base := by
    have h := nonneg_of_mul_nonneg_right aoM.1 a3W
    linarith only [h]
  have eLP : base - T ≤ 1 / Q := by
    apply (le_div_iff₀ a3W).mpr
    nlinarith only [aoM.2]
  have bCI : 1 / Q ≤ (1 / 128 : ℝ) :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) hQ
  have gHZ : 1 / 32 ≤ wO (p.i - 1) :=
    div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (by norm_num)
  have cJ0 : wO p.i = 2 * wO (p.i - 1) := by
    calc
      wO p.i = wO (p.i - 1 + 1) := by
        rw [Nat.sub_add_cancel p.i_pos]
      _ = 2 * wO (p.i - 1) := by
        unfold wO
        rw [pow_succ]
        ring
  have pKv := hBase.1
  rw [cJ0] at pKv
  have a6x : wO (p.i - 1) < T := by
    linarith only [pKv, eLP, bCI, gHZ]
  have clP : T < O.H := axr.trans_lt hBase.2
  exact ⟨⟨by linarith only [a6x, gHZ], clP⟩,
    a6x.le, clP.trans_le hH⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
theorem xvX
    {F : kW.{u}} {C : l5.{u}}
    {origin scale a b : ℝ} {U : Set C.carrier}
    (e : rJ F C origin scale (Icc a 0) U)
    (hU : IsOpen U) (ha : a ≤ 0) (hb : 0 < b)
    (hJ : Icc origin (origin + b / scale) ⊆ F.vO)
    (hfree : Disjoint F.lG (Ioc origin (origin + b / scale))) :
    ∃ E : rJ F C origin scale (Icc a b) U,
      ∀ s (hs : s ∈ Icc a 0) (hs' : s ∈ Icc a b) x,
        E.forward s hs' x = e.forward s hs x := by
  classical
  have lB : StrictMono (fun s : ℝ => origin + s / scale) := by
    intro s t hst
    simpa only [add_comm] using
      add_lt_add_left ((div_lt_div_iff_of_pos_right e.iO).mpr hst) origin
  have hJ' : Icc (origin + 0 / scale) (origin + b / scale) ⊆ F.vO := by
    simpa only [zero_div, add_zero] using hJ
  have aGM : Disjoint F.lG
      (Ioc (origin + 0 / scale) (origin + b / scale)) := by
    simpa only [zero_div, add_zero] using hfree
  let S := F.am3 _ _ (lB hb) hJ' aGM
  let initial : Icc (origin + 0 / scale) (origin + b / scale) :=
    ⟨origin + 0 / scale, ⟨le_rfl, (lB hb).le⟩⟩
  let bridge := (rH.aWD e hU 0 ⟨ha, le_rfl⟩).trans
    (S.identify initial).symm.toPartialDiffeomorph
  have bix : bridge.source = U := by
    change U ∩ (e.forward 0 ⟨ha, le_rfl⟩) ⁻¹' univ = U
    simp only [preimage_univ, inter_univ]
  have xvY (x : C.carrier) :
      S.identify initial (bridge x) = e.forward 0 ⟨ha, le_rfl⟩ x :=
    (S.identify initial).apply_symm_apply _
  have chs (s : ℝ) (h0s : 0 ≤ s) (hsb : s ≤ b) :
      origin + s / scale ∈ Icc (origin + 0 / scale) (origin + b / scale) :=
    ⟨lB.monotone h0s, lB.monotone hsb⟩
  let chart (s : ℝ) (hs : s ∈ Icc a b) :
      Qr (𝓡 3) (𝓡 3) C.carrier
        (F.slice (origin + s / scale)).carrier ∞ :=
    if hs0 : s ≤ 0 then rH.aWD e hU s ⟨hs.1, hs0⟩
    else bridge.trans (S.identify
      ⟨origin + s / scale, chs s (lt_of_not_ge hs0).le hs.2⟩).toPartialDiffeomorph
  have hsource (s : ℝ) (hs : s ∈ Icc a b) : (chart s hs).source = U := by
    dsimp only [chart]
    split_ifs
    · rfl
    · change bridge.source ∩ bridge ⁻¹' univ = U
      simp only [preimage_univ, inter_univ, bix]
  have hold (s : ℝ) (hs : s ∈ Icc a b) (hs0 : s ≤ 0) (x : C.carrier) :
      chart s hs x = e.forward s ⟨hs.1, hs0⟩ x := by
    dsimp only [chart]
    rw [dif_pos hs0]
    rfl
  have hnew (s : ℝ) (hs : s ∈ Icc a b) (h0s : 0 < s) (x : C.carrier) :
      chart s hs x = S.identify
        ⟨origin + s / scale, chs s h0s.le hs.2⟩ (bridge x) := by
    dsimp only [chart]
    rw [dif_neg (not_le_of_gt h0s)]
    rfl
  have ivU (l h : ℝ) (hlh : l < h)
      (hK : Icc l h ⊆ F.vO) (hNo : Disjoint F.lG (Ioc l h))
      (s : ℝ) (hs : s ∈ Icc 0 b) (t : ℝ) (ht : t ∈ Icc 0 b)
      (hs' : origin + s / scale ∈ Icc l h) (ht' : origin + t / scale ∈ Icc l h)
      (x : C.carrier) :
      (F.am3 l h hlh hK hNo).transport
        ⟨origin + s / scale, hs'⟩ ⟨origin + t / scale, ht'⟩
        (S.identify ⟨origin + s / scale, chs s hs.1 hs.2⟩ (bridge x)) =
          S.identify ⟨origin + t / scale, chs t ht.1 ht.2⟩ (bridge x) := by
    rw [F.clT l h _ _ hlh hK hNo (lB hb) hJ' aGM
      _ _ hs' ht' (chs s hs.1 hs.2) (chs t ht.1 ht.2)]
    exact congrArg (S.identify ⟨origin + t / scale, chs t ht.1 ht.2⟩)
      ((S.identify ⟨origin + s / scale, chs s hs.1 hs.2⟩).symm_apply_apply _)
  have mD (l h : ℝ) (hlh : l < h)
      (hK : Icc l h ⊆ F.vO) (hNo : Disjoint F.lG (Ioc l h))
      (s : ℝ) (hs : s ∈ Icc a 0) (t : ℝ) (ht : t ∈ Icc a b) (h0t : 0 < t)
      (hs' : origin + s / scale ∈ Icc l h) (ht' : origin + t / scale ∈ Icc l h)
      (x : C.carrier) (hx : x ∈ U) :
      (F.am3 l h hlh hK hNo).transport
        ⟨origin + s / scale, hs'⟩ ⟨origin + t / scale, ht'⟩ (e.forward s hs x) =
          chart t ht x := by
    have hz : origin + 0 / scale ∈ Icc l h :=
      ⟨hs'.1.trans (lB.monotone hs.2), (lB.monotone h0t.le).trans ht'.2⟩
    have he := e.aNd l h hlh hK hNo
      s hs 0 ⟨ha, le_rfl⟩ hs' hz x hx
    have hn := ivU l h hlh hK hNo 0 ⟨le_rfl, hb.le⟩
      t ⟨h0t.le, ht.2⟩ hz ht' x
    rw [xvY, ← hnew t ht h0t x, ← he,
      az4.eat] at hn
    exact hn
  have ae3 (s : ℝ) (hs : s ∈ Icc a b)
      (hT : origin + s / scale ∈ F.lG) : s ≤ 0 := by
    by_contra hs0
    exact Set.disjoint_left.mp aGM hT
      ⟨lB (lt_of_not_ge hs0), lB.monotone hs.2⟩
  let E : rJ F C origin scale (Icc a b) U := {
    iO := e.iO
    aJd := ordConnected_Icc
    afN := by
      rintro _ ⟨s, hs, rfl⟩
      by_cases hs0 : s ≤ 0
      · exact e.afN (mem_image_of_mem _ ⟨hs.1, hs0⟩)
      · exact hJ' (chs s (lt_of_not_ge hs0).le hs.2)
    forward := fun s hs => chart s hs
    inverse := fun s hs => (chart s hs).symm
    aa6 := by
      intro s hs
      simpa only [hsource] using (chart s hs).contMDiffOn
    yF := by
      intro s hs
      have himage : chart s hs '' U = (chart s hs).target := by
        rw [← hsource s hs]
        exact (chart s hs).toPartialEquiv.image_source_eq_target
      rw [himage]
      exact (chart s hs).contMDiffOn_invFun
    tA := fun s hs x hx => (chart s hs).left_inv (hsource s hs ▸ hx)
    z7 := by
      rintro s hs _ ⟨x, hx, rfl⟩
      exact (chart s hs).right_inv ((chart s hs).map_source (hsource s hs ▸ hx))
    aNd := by
      intro l h hlh hK hNo s hs t ht hs' ht' x hx
      by_cases hs0 : s ≤ 0
      · by_cases ht0 : t ≤ 0
        · rw [hold s hs hs0 x, hold t ht ht0 x]
          exact e.aNd l h hlh hK hNo
            s ⟨hs.1, hs0⟩ t ⟨ht.1, ht0⟩ hs' ht' x hx
        · rw [hold s hs hs0 x]
          exact mD l h hlh hK hNo s ⟨hs.1, hs0⟩ t ht (lt_of_not_ge ht0) hs' ht' x hx
      · by_cases ht0 : t ≤ 0
        · rw [hold t ht ht0 x]
          have k4H := mD l h hlh hK hNo t ⟨ht.1, ht0⟩ s hs
            (lt_of_not_ge hs0) ht' hs' x hx
          have hi := congrArg ((F.am3 l h hlh hK hNo).transport
            ⟨origin + s / scale, hs'⟩ ⟨origin + t / scale, ht'⟩) k4H
          simpa only [az4.eat,
            az4.iqj] using hi.symm
        · rw [hnew s hs (lt_of_not_ge hs0) x, hnew t ht (lt_of_not_ge ht0) x]
          exact ivU l h hlh hK hNo
            s ⟨(lt_of_not_ge hs0).le, hs.2⟩ t ⟨(lt_of_not_ge ht0).le, ht.2⟩ hs' ht' x
    bcA := by
      intro s hs hT _ aXo
      have hs0 := ae3 s hs hT
      rintro _ ⟨x, hx, rfl⟩
      rw [hold s hs hs0 x]
      obtain ⟨t, ht, hts⟩ := aXo
      exact e.bcA s ⟨hs.1, hs0⟩ hT
        ⟨t, ⟨ht.1, (hts.trans_le hs0).le⟩, hts⟩ (mem_image_of_mem _ hx)
    aVR := by
      intro s hs hT _ t ht ht' x hx
      have hs0 := ae3 s hs hT
      have ht0 : t ≤ 0 := (lB.lt_iff_lt.mp ht'.2).le.trans hs0
      rw [hold t ht ht0 x]
      exact e.aVR s ⟨hs.1, hs0⟩ hT t ⟨ht.1, ht0⟩ ht' x hx
    aY5 := by
      intro s hs hT _ t ht ht' x hx
      have hs0 := ae3 s hs hT
      have ht0 : t ≤ 0 := (lB.lt_iff_lt.mp ht'.2).le.trans hs0
      rw [hold t ht ht0 x, hold s hs hs0 x]
      exact e.aY5 s ⟨hs.1, hs0⟩ hT t ⟨ht.1, ht0⟩ ht' x hx
  }
  exact ⟨E, fun s hs hs' x => hold s hs' hs.2 x⟩
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem dUF
    {F : kW.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : rJ F C origin scale I U)
    (hopen : IsOpen U) (hcompact : Qo U) (hconnected : IsConnected U)
    (s : ℝ) (hs : s ∈ I) {x : C.carrier} (hx : x ∈ U) :
    e.forward s hs '' U = connectedComponent (e.forward s hs x) := by
  have eUL := (rH.aWD e hopen s hs).open_target
  have afe := (e.aa6 s hs).continuousOn
  have xmT := hcompact.image_of_continuousOn afe
  have xmU := hconnected.image (e.forward s hs) afe
  have hpoint := mem_image_of_mem (e.forward s hs) hx
  exact Subset.antisymm (xmU.subset_connectedComponent hpoint)
    ((show IsClopen _ from ⟨xmT.isClosed, eUL⟩).connectedComponent_subset hpoint)
theorem iuR
    (F : kW.{u}) (origin : ℝ) (htime : origin ∈ F.vO)
    (U : Set (F.slice origin).carrier) :
    ∃ e : rJ F (F.slice origin) origin 1 (Icc 0 0) U,
      ∀ hs x, x ∈ U → HEq (e.forward 0 hs x) x := by
  have hzero (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 0) : s = 0 := le_antisymm hs.2 hs.1
  let chart (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 0) :
      Diffeomorph (𝓡 3) (𝓡 3) (F.slice origin).carrier
        (F.slice (origin + s / 1)).carrier ∞ :=
    Eq.ndrec (motive := fun r => Diffeomorph (𝓡 3) (𝓡 3)
      (F.slice origin).carrier (F.slice r).carrier ∞)
      (Diffeomorph.refl (𝓡 3) (F.slice origin).carrier ∞)
      (by rw [hzero s hs, zero_div, add_zero])
  let e : rJ F (F.slice origin) origin 1 (Icc 0 0) U := {
    iO := zero_lt_one
    aJd := ordConnected_Icc
    afN := by
      rintro _ ⟨s, hs, rfl⟩
      simpa only [hzero s hs, zero_div, add_zero] using htime
    forward := fun s hs => chart s hs
    inverse := fun s hs => (chart s hs).symm
    aa6 := fun s hs => (chart s hs).contMDiff.contMDiffOn
    yF := fun s hs => (chart s hs).symm.contMDiff.contMDiffOn
    tA := fun s hs x _ => (chart s hs).symm_apply_apply x
    z7 := fun s hs x _ => (chart s hs).apply_symm_apply x
    aNd := by
      intro a b hab hJ hfree s hs t ht hs' ht' x _hx
      have hs0 := hzero s hs
      have ht0 := hzero t ht
      subst s
      subst t
      exact az4.iqj _ _ _
    bcA := by
      intro s hs _hT _ aXo
      obtain ⟨t, ht, hts⟩ := aXo
      have hs0 := hzero s hs
      have ht0 := hzero t ht
      exact (by linarith : False).elim
    aVR := by
      intro s hs _hT _ t ht ht' _x _hx
      have hs0 := hzero s hs
      have ht0 := hzero t ht
      have hlt := ht'.2
      simp only [hs0, ht0] at hlt
      exact (lt_irrefl _ hlt).elim
    aY5 := by
      intro s hs _hT _ t ht ht' _x _hx
      have hs0 := hzero s hs
      have ht0 := hzero t ht
      have hlt := ht'.2
      simp only [hs0, ht0] at hlt
      exact (lt_irrefl _ hlt).elim
  }
  refine ⟨e, ?_⟩
  intro hs x _hx
  have hid (b : ℝ) (hb : origin = b) :
      HEq ((Eq.ndrec (motive := fun r => Diffeomorph (𝓡 3) (𝓡 3)
        (F.slice origin).carrier (F.slice r).carrier ∞)
        (Diffeomorph.refl (𝓡 3) (F.slice origin).carrier ∞) hb) x) x := by
    cases hb
    rfl
  exact hid (origin + 0 / 1) _
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
variable {G : uO.{u}} {F : kW.{u}}
  {C : l5.{u}} {origin scale : ℝ}
  {I : Set ℝ} {U : Set C.carrier}
noncomputable def cCx
    (e : abI G C origin scale I U) (hU : IsOpen U)
    (R : aG8 G F) (s : ℝ) (hs : s ∈ I)
    (ht : origin + s / scale ∈ G.interval) :
    Qr (𝓡 3) (𝓡 3) C.carrier
      (F.slice (origin + s / scale)).carrier ∞ :=
  (l1Z e hU s hs).trans
    (xNL R (origin + s / scale) ht)
theorem ddH
    (e : abI G C origin scale I U) (hU : IsOpen U)
    (R : aG8 G F) (s : ℝ) (hs : s ∈ I)
    (ht : origin + s / scale ∈ G.interval) :
    (cCx e hU R s hs ht).source = U := by
  change U ∩ (e.forward s hs) ⁻¹' univ = U
  simp
theorem jU4
    (e : abI G C origin scale I U) (hU : IsOpen U)
    (R : aG8 G F) (s : ℝ) (hs : s ∈ I)
    (ht : origin + s / scale ∈ G.interval) {x : C.carrier} (hx : x ∈ U)
    (v w : Qb (𝓡 3) x) :
    scale * (F.metric (origin + s / scale)).inner
        (cCx e hU R s hs ht x)
        (mfderiv (𝓡 3) (𝓡 3) (cCx e hU R s hs ht) x v)
        (mfderiv (𝓡 3) (𝓡 3) (cCx e hU R s hs ht) x w) =
      e.abL s hs x v w := by
  have he := ((e.aa6 s hs).contMDiffAt
    (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hR := (R.aa6 (origin + s / scale) ht).mdifferentiableAt
    (x := e.forward s hs x) (by simp)
  have hchain := mfderiv_comp x hR he
  change scale * (F.metric _).inner (R.forward _ ht (e.forward s hs x))
      (mfderiv (𝓡 3) (𝓡 3) (R.forward _ ht ∘ e.forward s hs) x v)
      (mfderiv (𝓡 3) (𝓡 3) (R.forward _ ht ∘ e.forward s hs) x w) = _
  rw [hchain]
  exact congrArg (scale * ·) (R.amg _ ht (e.forward s hs x)
    (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
    (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x w))
theorem gIG
    (e : abI G C origin scale I U) (hU : IsOpen U)
    (R : aG8 G F) (s : ℝ) (hs : s ∈ I)
    (ht : origin + s / scale ∈ G.interval) (x : C.carrier)
    (q : G.point) (hq : q.1 ∈ G.interval) (hbase : e.aaF s hs x = q) :
    (⟨origin + s / scale, cCx e hU R s hs ht x⟩ :
        (t : ℝ) × (F.slice t).carrier) =
      ⟨q.1, R.forward q.1 hq q.2⟩ := by
  have heq : (⟨e.aaF s hs x, ht⟩ : {p : G.point // p.1 ∈ G.interval}) =
      ⟨q, hq⟩ := Subtype.ext hbase
  exact congrArg (fun p : {p : G.point // p.1 ∈ G.interval} =>
    (⟨p.val.1, R.forward p.val.1 p.property p.val.2⟩ :
      (t : ℝ) × (F.slice t).carrier)) heq
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
variable {F : uO.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
noncomputable def fYy
    (e : abI F C origin scale I U)
    (q : C.carrier) (t : ℝ) (ht : t ∈ I) (z : Qa ℝ (Fin 3)) :
    Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ :=
  scale • (F.metric (origin + t / scale)).c7
    (e.forward t ht ∘ (extChartAt (𝓡 3) q).symm) z
theorem l1Y
    (e : abI F C origin scale I U) (hU : IsOpen U)
    (q : C.carrier) (t : ℝ) (ht : t ∈ I) (z : Qa ℝ (Fin 3))
    (hz : z ∈ (extChartAt (𝓡 3) q).target)
    (hzu : (extChartAt (𝓡 3) q).symm z ∈ U)
    (v w : Qa ℝ (Fin 3)) :
    fYy e q t ht z v w =
      e.abL t ht ((extChartAt (𝓡 3) q).symm z)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm z v)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm z w) := by
  have he := ((e.aa6 t ht).mdifferentiableOn (by simp) _ hzu).mdifferentiableAt
    (hU.mem_nhds hzu)
  have hc := ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hz)).mdifferentiableAt (by simp)
  change scale * (F.metric _).inner _
      (mfderiv (𝓡 3) (𝓡 3) (e.forward t ht ∘ (extChartAt (𝓡 3) q).symm) z v)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward t ht ∘ (extChartAt (𝓡 3) q).symm) z w) = _
  rw [mfderiv_comp z he hc]
  rfl
theorem xNr {J : Set ℝ} {L : akC.{u} J}
    {U : Set L.rS.carrier}
    (e : abI F L.rS origin scale I U) (hU : IsOpen U)
    (q : L.rS.carrier) (t : ℝ) (ht : t ∈ I)
    (z : Qa ℝ (Fin 3)) (hz : z ∈ (extChartAt (𝓡 3) q).target)
    (hzu : (extChartAt (𝓡 3) q).symm z ∈ U) (a b : Fin 3) :
    fYy e q t ht z (EuclideanSpace.basisFun (Fin 3) ℝ a)
      (EuclideanSpace.basisFun (Fin 3) ℝ b) = azQ e q a b (t, z) := by
  rw [l1Y e hU q t ht z hz hzu]
  simp only [azQ, dif_pos ht]
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
variable {F : uO.{u}} {C B : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
  (e : abI F C origin scale I U)
  (D : Qr (𝓡 3) (𝓡 3) B.carrier C.carrier ∞)
  (V : Set B.carrier) (hV : V ⊆ D.source) (hmaps : MapsTo D V U)
noncomputable def xMY :
    abI F B origin scale I V := by
  have himage (s : ℝ) (hs : s ∈ I) :
      (e.forward s hs ∘ D) '' V ⊆ e.forward s hs '' U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨D x, hmaps hx, rfl⟩
  refine {
    iO := e.iO
    forward := fun s hs => e.forward s hs ∘ D
    inverse := fun s hs => D.symm ∘ e.inverse s hs
    aa6 := fun s hs => (e.aa6 s hs).comp
      (D.contMDiffOn.mono hV) hmaps
    yF := ?_
    tA := ?_
    z7 := ?_
    embedding := ?_
    aAZ := fun s hs x hx => e.aAZ s hs _ (hmaps hx)
  }
  · intro s hs
    apply D.symm.contMDiffOn.comp ((e.yF s hs).mono (himage s hs))
    rintro _ ⟨x, hx, rfl⟩
    change e.inverse s hs (e.forward s hs (D x)) ∈ D.target
    rw [e.tA s hs (hmaps hx)]
    exact D.map_source (hV hx)
  · intro s hs x hx
    dsimp only [Function.comp_apply]
    rw [e.tA s hs (hmaps hx)]
    exact D.left_inv (hV hx)
  · rintro s hs _ ⟨x, hx, rfl⟩
    dsimp only [Function.comp_apply]
    rw [e.tA s hs (hmaps hx)]
    exact congrArg (fun z => e.forward s hs (D z)) (D.left_inv (hV hx))
  · have hd : Topology.IsEmbedding (fun x : V => D x.val) :=
      D.toOpenPartialHomeomorph.isEmbedding_restrict.comp
        (Topology.IsEmbedding.inclusion hV)
    exact e.embedding.comp (Topology.IsEmbedding.id.prodMap
      (hd.codRestrict U (fun x => hmaps x.property)))
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
section Transfer
variable {G : uO.{u}} {F : kW.{u}}
  {C : l5.{u}} [Qs C.carrier]
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
  {K : oz 3 C.carrier}
noncomputable def pN0
    (e : abI G C origin scale I U)
    (R : aG8 G F) (s : ℝ) (hs : s ∈ I)
    (ht : origin + s / scale ∈ G.interval)
    (D : bvY K) :
    aSh × Ioo (-1 : ℝ) 1 → (F.slice (origin + s / scale)).carrier :=
  gIv e R s hs ht ∘ jVd D.do8
theorem xNI
    (e : abI G C origin scale I U) (hU : IsOpen U)
    (R : aG8 G F) (s : ℝ) (hs : s ∈ I)
    (ht : origin + s / scale ∈ G.interval)
    (D : bvY K)
    (hcover : ix3 D.do8 ⊆ U) :
    Topology.IsOpenEmbedding (pN0 e R s hs ht D) := by
  exact (xNJ e hU R s hs ht).comp
    (xNF D.do8 hU hcover)
end Transfer
theorem xNK
    {S : aew.{u}} {J : Set ℝ}
    (C : ab9 S J)
    (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (S.flow i) (F i)) :
    letI : Qs C.limit.rS.carrier := C.limit.connectedSpace
    ∀ K : oz 3 C.limit.rS.carrier,
      ¬ Nonempty (bvY K) := by
  let : Qs C.limit.rS.carrier := C.limit.connectedSpace
  intro K ⟨D⟩
  obtain ⟨k, hk⟩ := xNH C.exhaustion D.do8
  have hzero : 0 ∈ Icc (-C.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
  have ht : (S.base (C.subsequence k)).1 + 0 / S.scale (C.subsequence k) ∈
      (S.flow (C.subsequence k)).interval :=
    ((S.flow (C.subsequence k)).aXf _).mp
      ⟨(C.embedding k).forward 0 hzero C.limit.base⟩
  exact (F (C.subsequence k)).cJs _
    ((R (C.subsequence k)).afN ht)
    ⟨pN0 (C.embedding k) (R (C.subsequence k)) 0 hzero ht D,
      xNI (C.embedding k)
        (C.exhaustion.ak0 k) (R (C.subsequence k)) 0 hzero ht D hk⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aKp
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T2Space M] {g : RiemannianMetric 3 M}
theorem lV0 (D : aO g)
    (hD : D.adt) (x : M) {delta : ℝ}
    (ab5 : ∀ v : Qb (𝓡 3) x, g.inner x v v = 1 →
      delta * D.aF x ≤ D.e4 x v v) :
    ∃ a b c : ℝ, b ≤ a ∧ c ≤ b ∧ delta * D.aF x ≤ c ∧
      D.aF x = a + b + c ∧ D.z6 x = a ^ 2 + b ^ 2 + c ^ 2 ∧
      (∑ i, ∑ j, ∑ k,
        D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x j) *
        D.e4 x (g.orthonormalBasis x j) (g.orthonormalBasis x k) *
        D.e4 x (g.orthonormalBasis x k) (g.orthonormalBasis x i)) =
          a ^ 3 + b ^ 3 + c ^ 3 := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let C : Matrix _ _ ℝ := fun i j => D.e4 x (b i) (b j)
  let T : Qb (𝓡 3) x →ₗ[ℝ] Qb (𝓡 3) x :=
    C.toLin b.toBasis b.toBasis
  have hsym (i j) : C i j = C j i :=
    (hD.2.2.2.1 x (b i) (b j) (b i) (b j)).2.2.2
  have hT : T.IsSymmetric := (Matrix.isSymmetric_toLin_iff b).mpr (by
    ext i j
    exact hsym j i)
  have hd : Module.finrank ℝ (Qb (𝓡 3) x) = 3 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 3)), finrank_euclideanSpace]
    simp
  let e := hT.eigenvalues hd
  let v := hT.eigenvectorBasis hd
  have hentry (i j) : inner ℝ (b i) (T (b j)) = C i j := by
    have hm : LinearMap.toMatrix b.toBasis b.toBasis T = C :=
      LinearMap.toMatrix_toLin b.toBasis b.toBasis C
    simpa only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply] using
      congrFun (congrFun hm i) j
  have zF (v w : Qb (𝓡 3) x) : inner ℝ v (T w) = D.e4 x v w := by
    rw [D.emT x v w]
    conv_lhs => rw [← b.sum_repr' v, ← b.sum_repr' w]
    simp only [map_sum, map_smul, inner_sum, sum_inner,
      real_inner_smul_left, real_inner_smul_right, hentry]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change _ = C i j * inner ℝ (b i) v * inner ℝ (b j) w
    ring
  have asM : delta * D.aF x ≤ e 2 := by
    have hunit : g.inner x (v 2) (v 2) = 1 := by
      change inner ℝ (v 2) (v 2) = 1
      simp only [v, OrthonormalBasis.inner_eq_ite, if_true]
    have h := ab5 (v 2) hunit
    rw [← zF, hT.apply_eigenvectorBasis hd] at h
    simpa [v, e, real_inner_smul_right, OrthonormalBasis.inner_eq_ite] using h
  have htrace (k : ℕ) : Matrix.trace (C ^ k) = ∑ i, (e i) ^ k := by
    have hm : LinearMap.toMatrix b.toBasis b.toBasis T = C :=
      LinearMap.toMatrix_toLin b.toBasis b.toBasis C
    rw [← hm, LinearMap.toMatrix_pow,
      ← LinearMap.trace_eq_matrix_trace ℝ b.toBasis,
      LinearMap.trace_eq_matrix_trace ℝ v.toBasis,
      ← LinearMap.toMatrix_pow, hT.toMatrix_eigenvectorBasis hd,
      Matrix.diagonal_pow, Matrix.trace_diagonal]
    rfl
  refine ⟨e 0, e 1, e 2, hT.eigenvalues_antitone hd (by decide),
    hT.eigenvalues_antitone hd (by decide), asM, ?_, ?_, ?_⟩
  · simpa only [pow_one, Matrix.trace, Matrix.diag_apply, C, b,
      Fin.sum_univ_three, aO.aF] using htrace 1
  · have h := htrace 2
    simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] at h
    simp_rw [hsym] at h
    simpa only [C, b, ← pow_two, Fin.sum_univ_three, aO.z6] using h
  · have h := htrace 3
    have c7S : Matrix.trace (C ^ 3) = ∑ i, ∑ j, ∑ k, C i j * C j k * C k i := by
      rw [show C ^ 3 = C * C * C by noncomm_ring]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    rw [c7S] at h
    simpa only [C, b, Fin.sum_univ_three] using h
theorem pEU (D : aO g)
    (hD : D.adt) (x : M) {delta epsilon : ℝ}
    (hdelta : 0 ≤ delta) (hR : 0 < D.aF x)
    (ab5 : ∀ v : Qb (𝓡 3) x, g.inner x v v = 1 →
      delta * D.aF x ≤ D.e4 x v v)
    (hepsilon : epsilon ≤ 2 * delta ^ 2) :
    epsilon * D.z6 x * (D.z6 x - D.aF x ^ 2 / 3) -
      (2 * D.z6 x ^ 2 - 2 * D.aF x *
        (∑ i, ∑ j, D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x j) *
          (∑ a, ∑ c, D.jW x (g.orthonormalBasis x i)
            (g.orthonormalBasis x a) (g.orthonormalBasis x j) (g.orthonormalBasis x c) *
            D.e4 x (g.orthonormalBasis x a) (g.orthonormalBasis x c)))) ≤ 0 := by
  obtain ⟨a, b, c, hab, hbc, asM, hscalar, hnorm, bav⟩ :=
    lV0 D hD x ab5
  have hc : 0 ≤ c := (mul_nonneg hdelta hR.le).trans asM
  have hp : delta * Poincare.cJQ.scalar a b c ≤ c := by
    simpa only [Poincare.cJQ.scalar, ← hscalar] using asM
  have h := Poincare.cJQ.xog
    hab hbc hc hdelta hp hepsilon
  rw [Poincare.cJQ.pE1] at h
  rw [D.pE2 hD, hscalar, hnorm, bav]
  exact h
theorem xm9 {R S A G p : ℝ}
    (hR : 0 < R) (hD : 0 ≤ S - R ^ 2 / 3) (hG : 0 ≤ G)
    (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hK : (p * (S - R ^ 2 / 3) / R + 2 * R / 3) ^ 2 * G ≤ 4 * S * A) :
    -2 * A + (2 / 3 + p * (p - 1) * (S - R ^ 2 / 3) / R ^ 2) * G ≤ 0 := by
  have hS : 0 < S := by nlinarith [sq_pos_of_pos hR]
  have hid : (p * (S - R ^ 2 / 3) / R + 2 * R / 3) ^ 2 -
      2 * S * (2 / 3 + p * (p - 1) * (S - R ^ 2 / 3) / R ^ 2) =
      (2 - p) * (S - R ^ 2 / 3) *
        (p * (S - R ^ 2 / 3) / R ^ 2 + (2 / 3) * (p - 1)) := by
    field_simp [hR.ne']
    ring
  have hsign : 0 ≤ (2 - p) * (S - R ^ 2 / 3) *
      (p * (S - R ^ 2 / 3) / R ^ 2 + (2 / 3) * (p - 1)) := by
    have hp0 : 0 ≤ p := by linarith
    have hp1 : 0 ≤ p - 1 := by linarith
    have hp2 : 0 ≤ 2 - p := by linarith
    positivity
  have hbound := mul_le_mul_of_nonneg_right (sub_nonneg.mp (hid.symm ▸ hsign)) hG
  have hmul : (2 * S) *
      (-2 * A + (2 / 3 + p * (p - 1) * (S - R ^ 2 / 3) / R ^ 2) * G) ≤ 0 := by
    nlinarith only [hbound, hK]
  exact nonpos_of_mul_nonpos_right hmul (mul_pos (by norm_num) hS)
end PoincareMT.aKp
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.je
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem xo5
    {M : Type u} {X : Type v} [Qc M] [Qc X]
    [Qd E₃ M] [Qd E₃ X]
    [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ X]
    {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X}
    (N : d9 g) (D : aO h)
    (phi : Qr (𝓡 3) (𝓡 3) M X ∞)
    (cQ : 2 * N.epsilon < 1 / 2)
    (hsource : N.region (-(2 * N.epsilon)⁻¹) (2 * N.epsilon)⁻¹ ⊆ phi.source)
    (hR : 0 < D.aF (phi N.center))
    (lZ : acF (2 * N.epsilon) 0 (fun z u u' =>
      D.aF (phi N.center) * oP h (phi ∘ N.cO) z u u')) :
    ∃ E : d9 h,
      E.epsilon = 2 * N.epsilon ∧ E.center = phi N.center ∧ E.connection = D ∧
      E.carrier = phi '' N.region (-(2 * N.epsilon)⁻¹) (2 * N.epsilon)⁻¹ ∧
      E.cO = phi ∘ N.cO := by
  classical
  have hcenter := N.aay
  rw [N.amF] at hcenter
  obtain ⟨⟨q, z⟩, hz, hq⟩ := hcenter
  have hz0 : z = 0 := hz.2
  subst z
  let r := D.aF (phi N.center) ^ (-1 / 2 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hR _
  have jg : r⁻¹ ^ 2 = D.aF (phi N.center) := by
    dsimp only [r]
    rw [inv_pow, ← Real.rpow_mul_natCast hR.le (-1 / 2) 2]
    norm_num [Real.rpow_neg_one]
  have hepsilon : 0 < 2 * N.epsilon := mul_pos (by norm_num) N.epsilon_pos
  have hinv : (2 * N.epsilon)⁻¹ ≤ N.epsilon⁻¹ :=
    inv_anti₀ N.epsilon_pos (by linarith [N.epsilon_pos])
  have hdom : Ioo (-(2 * N.epsilon)⁻¹ + 0) ((2 * N.epsilon)⁻¹ + 0) ⊆
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    simp only [add_zero]
    exact fun _ hz => ⟨(neg_le_neg hinv).trans_lt hz.1, hz.2.trans_le hinv⟩
  have aUu : N.region (-(2 * N.epsilon)⁻¹ + 0) ((2 * N.epsilon)⁻¹ + 0) ⊆
      phi.source := by simpa only [add_zero] using hsource
  have hR' : 0 < D.aF (phi (N.cO (q, 0))) := by
    simpa only [hq] using hR
  have hr' : r = D.aF (phi (N.cO (q, 0))) ^ (-1 / 2 : ℝ) := by
    rw [hq]
  have cmT : acF (2 * N.epsilon) 0 (fun z u u' => r⁻¹ ^ 2 *
      oP h (fun z => phi (N.cO (z.1, z.2 + 0))) z u u') := by
    simpa only [add_zero, jg, Function.comp_def, Prod.mk.eta] using lZ
  let E := N.flX phi.toOpenPartialHomeomorph phi.contMDiffOn_toFun
    phi.contMDiffOn_invFun hepsilon cQ hdom aUu D q hr hR' hr' cmT
  refine ⟨E, rfl, congrArg phi hq, rfl, ?_, ?_⟩
  · change phi '' N.region (-(2 * N.epsilon)⁻¹ + 0) ((2 * N.epsilon)⁻¹ + 0) = _
    simp only [add_zero]
  · funext z
    change phi (N.cO (z.1, z.2 + 0)) = phi (N.cO z)
    simp only [add_zero]
end PoincareMT.je
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem kW.chl
    (F : kW.{u}) {K : Set ℝ} (hK : Qo K)
    (hKF : K ⊆ F.vO) : (F.lG ∩ K).Finite := by
  classical
  choose d hd hfinite using
    (fun t : K => F.eTc t.1 (hKF t.2))
  let U (t : K) : Set ℝ := Set.Ioo (t.1 - d t) (t.1 + d t)
  obtain ⟨cover, hcover⟩ := hK.elim_finite_subcover U
    (fun _ => isOpen_Ioo) (by
      intro t ht
      exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, by
        change t - d ⟨t, ht⟩ < t ∧ t < t + d ⟨t, ht⟩
        constructor <;> linarith [hd ⟨t, ht⟩]⟩)
  apply (cover.finite_toSet.biUnion (fun t _ => hfinite t)).subset
  intro t ht
  obtain ⟨s, hs, htU⟩ := Set.mem_iUnion₂.mp (hcover ht.2)
  exact Set.mem_iUnion₂.mpr ⟨s, hs, ht.1, htU⟩
theorem aRq.pVp
    {F : kW.{u}} {T : ℝ} (P : aRq F T) :
    Set.Ico 0 T ⊆ F.vO := by
  intro t ht
  by_cases h : t ≤ P.start
  · exact F.aJc.out F.zero_mem P.ea6 ⟨ht.1, h⟩
  · exact P.afN ⟨(lt_of_not_ge h).le, ht.2⟩
theorem aRq.yaa
    {F : kW.{u}} {T : ℝ} (P : aRq F T) :
    ∀ t ∈ Set.Ico 0 T, Nonempty (F.slice t).carrier := by
  obtain ⟨s, _, x, _⟩ := P.ip2 0 P.start P.start_lt
  intro t ht
  by_cases h : P.start ≤ t
  · exact ⟨P.identify ⟨t, h, ht.2⟩ x⟩
  · by_contra hne
    exact (F.bMs t P.start (P.pVp ht)
      P.ea6 (lt_of_not_ge h).le ⟨fun y => hne ⟨y⟩⟩).false x
theorem aRq.l66
    {F : kW.{u}} {T : ℝ} (P : aRq F T) :
    (F.lG ∩ Set.Ico 0 T).Finite := by
  have hprefix : Set.Icc 0 P.start ⊆ F.vO :=
    F.aJc.out F.zero_mem P.ea6
  apply (F.chl isCompact_Icc hprefix).subset
  intro t ht
  refine ⟨ht.1, ht.2.1, ?_⟩
  by_contra h
  exact Set.disjoint_left.mp P.dD8 ht.1 ⟨lt_of_not_ge h, ht.2.2⟩
def aRq.cvl
    {F : kW.{u}} {T : ℝ} (P : aRq F T) :
    al9 F where
  interval := Set.Ico 0 T
  aJd := Set.ordConnected_Ico
  cAw := by
    have hT : 0 < T := lt_of_le_of_lt
      (F.ao7 P.ea6) P.start_lt
    refine ⟨0, ⟨le_rfl, hT⟩, T / 2, ⟨by linarith, by linarith⟩, ?_⟩
    linarith
  zero_mem := ⟨le_rfl, lt_of_le_of_lt
    (F.ao7 P.ea6) P.start_lt⟩
  afN := P.pVp
  cm9 := P.yaa
  eTg := P.l66
def kW.fkU (F : kW.{u})
    (H : ℝ) (hH : 0 < H) (bfl : H ∈ F.vO)
    (hne : Nonempty (F.slice H).carrier) : al9 F where
  interval := Set.Icc 0 H
  aJd := Set.ordConnected_Icc
  cAw := ⟨0, ⟨le_rfl, hH.le⟩, H, ⟨hH.le, le_rfl⟩, hH.ne⟩
  zero_mem := ⟨le_rfl, hH.le⟩
  afN := F.aJc.out F.zero_mem bfl
  cm9 := by
    intro t ht
    by_contra hempty
    obtain ⟨x⟩ := hne
    exact (F.bMs t H
      (F.aJc.out F.zero_mem bfl ht) bfl ht.2
      ⟨fun y => hempty ⟨y⟩⟩).false x
  eTg := F.chl isCompact_Icc
    (F.aJc.out F.zero_mem bfl)
theorem eb9 (F : kW.{u}) (t : ℝ)
    (ht : t ∉ F.lG) : aUP F t = Set.univ := by
  ext x
  simp [aUP, ht]
theorem gJH (F : kW.{u}) (t : ℝ)
    (ht : t ∈ F.lG) [Nonempty (F.slice t).carrier] :
    aUP F t = interior (F.event t ht).at5 := by
  ext x
  exact ⟨fun h => h ht, fun h _ => h⟩
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem a11.fZK
    {A B : a11.bln.{u}} (h : A = B)
    (x : A.1.carrier) (v w : Qb (𝓡 3) x) :
    B.2.inner (a11.identify A B h x)
      (mfderiv (𝓡 3) (𝓡 3) (a11.identify A B h) x v)
      (mfderiv (𝓡 3) (𝓡 3) (a11.identify A B h) x w) =
      A.2.inner x v w := by
  subst B
  simp [a11.identify]
namespace alE.ajG
variable (F : kW.{u}) (T : ℝ) (C : l5.{u})
  {B : ℝ≥0∞} (R : bY 3 C.carrier {t : ℝ | T ≤ t ∧ ENNReal.ofReal t < B})
def connection (t : ℝ) : aO (metric F T C R t) := by
  classical
  by_cases ht : t < T
  · exact a11.relabel (C := fun p => aO p.2)
      (bA9 F T C R ht).symm (F.connection t)
  · exact a11.relabel (C := fun p => aO p.2)
      (cnY F T C R (le_of_not_gt ht)).symm (R.connection t)
theorem jXs (t : ℝ) (ht : t < T)
    (x : (F.slice t).carrier) (v w : Qb (𝓡 3) x) :
    (metric F T C R t).inner (bel F T C R t ht x)
      (mfderiv (𝓡 3) (𝓡 3) (bel F T C R t ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (bel F T C R t ht) x w) =
      (F.metric t).inner x v w :=
  a11.fZK (bA9 F T C R ht).symm x v w
theorem ybs (t : ℝ) (ht : T ≤ t)
    (x : C.carrier) (v w : Qb (𝓡 3) x) :
    (metric F T C R t).inner (dFD F T C R t ht x)
      (mfderiv (𝓡 3) (𝓡 3) (dFD F T C R t ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (dFD F T C R t ht) x w) =
      (R.metric t).inner x v w :=
  a11.fZK (cnY F T C R ht).symm x v w
theorem ybt (t : ℝ) (ht : t < T) (x : (F.slice t).carrier) :
    (connection F T C R t).iQ (bel F T C R t ht x) =
      (F.connection t).iQ x :=
  ((F.connection t).bj7
    (connection F T C R t) isOpen_univ
    (bel F T C R t ht).contMDiff.contMDiffOn
    (fun y _ v w => (jXs F T C R t ht y v w).symm)
    (Set.mem_univ x)).symm
theorem ybu (t : ℝ) (ht : T ≤ t) (x : C.carrier) :
    (connection F T C R t).iQ (dFD F T C R t ht x) =
      (R.connection t).iQ x :=
  ((R.connection t).bj7
    (connection F T C R t) isOpen_univ
    (dFD F T C R t ht).contMDiff.contMDiffOn
    (fun y _ v w => (ybs F T C R t ht y v w).symm)
    (Set.mem_univ x)).symm
end alE.ajG
end PoincareMT
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem cSF (D : aO g) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qb (𝓡 n) x)) :
    D.aF x = ∑ i, ∑ j,
      (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j * D.e4 x (b i) (b j) := by
  let : Bundle.RiemannianBundle
      (Qb (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let B := ∑ i, D.a3N x
    (g.orthonormalBasis x i) (g.orthonormalBasis x i)
  have h := cew (E := Qb (𝓡 n) x)
    B b (g.orthonormalBasis x)
  change (∑ i, B (g.orthonormalBasis x i) (g.orthonormalBasis x i)) =
    ∑ i, ∑ j, (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j * B (b i) (b j) at h
  simpa only [B, LinearMap.sum_apply, bEt,
    e4, aF] using h
theorem pWV (D : aO g) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qb (𝓡 n) x))
    (u v : Qb (𝓡 n) x) :
    D.e4 x u v = ∑ i, ∑ j,
      (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j *
        D.jW x u (b i) v (b j) := by
  let : Bundle.RiemannianBundle
      (Qb (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have h := cew
    (D.a3N x u v) b (g.orthonormalBasis x)
  change (∑ i, D.jW x (g.orthonormalBasis x i) u
      (g.orthonormalBasis x i) v) =
    ∑ i, ∑ j, (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j *
      D.jW x (b i) u (b j) v at h
  have hswap (a c : Qb (𝓡 n) x) :
      D.jW x a u c v = D.jW x u a v c := by
    rw [D.awa, D.ayW x u a c v, neg_neg]
  simpa only [bEt, hswap, e4] using h
theorem ydD (D : aO g) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qb (𝓡 n) x)) :
    D.aF x = ∑ i, ∑ j, ∑ k, ∑ l,
      (Matrix.of (fun a c => g.inner x (b a) (b c)))⁻¹ i j *
        (Matrix.of (fun a c => g.inner x (b a) (b c)))⁻¹ k l *
          D.jW x (b i) (b k) (b j) (b l) := by
  rw [D.cSF x b]
  simp only [D.pWV x b, Finset.mul_sum, mul_assoc]
end PoincareMT.aO
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace Poincare.Analysis.Calculus
theorem ygK
    {ι α β E F : Type*} [Fintype ι]
    [Qm E] [Qv ℝ E]
    [Qm F] [Qv ℝ F] [FiniteDimensional ℝ F]
    (e : ι → E →L[ℝ] F)
    (hsep : ∀ x y, (∀ i, e i x = e i y) → x = y)
    {l : Filter α} {K : Set β} {f : α → β → E} {g : β → E}
    (h : ∀ i, Qy (fun t x => e i (f t x))
      (fun x => e i (g x)) l K) : Qy f g l K := by
  let P : E →L[ℝ] (ι → F) := ContinuousLinearMap.pi e
  have hP : Function.Injective P := fun x y hxy =>
    hsep x y (fun i => congrFun hxy i)
  obtain ⟨R, hR⟩ :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hP
  have hc : Qy (fun t x => P (f t x)) (fun x => P (g x)) l K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have he : ∀ᶠ t in l, ∀ i, ∀ x ∈ K, dist (e i (g x)) (e i (f t x)) < ε :=
      eventually_all.mpr fun i => (Metric.tendstoUniformlyOn_iff.mp (h i)) ε hε
    filter_upwards [he] with t ht x hx
    exact (dist_pi_lt_iff hε).mpr fun i => ht i x hx
  have hR' (x : E) : R (P x) = x := hR x
  simpa only [Function.comp_def, hR'] using R.uniformContinuous.comp_tendstoUniformlyOn hc
theorem ygW
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {d : ℕ} {U V : Set (Qa ℝ (Fin d))}
    (hU : IsOpen U) (hV : IsOpen V)
    {B : α → Qa ℝ (Fin d) → Qa ℝ (Fin d) →L[ℝ]
      Qa ℝ (Fin d) →L[ℝ] ℝ}
    {B₀ : Qa ℝ (Fin d) → Qa ℝ (Fin d) →L[ℝ]
      Qa ℝ (Fin d) →L[ℝ] ℝ}
    {a : Qa ℝ (Fin d) → Qa ℝ (Fin d)}
    (hB₀ : ContDiffOn ℝ ∞ B₀ U) (ha : ContDiffOn ℝ ∞ a V)
    (haU : MapsTo a V U)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) U)
    (nQ : ∀ m K, Qo K → K ⊆ U → Qy
      (fun t => iteratedFDeriv ℝ m (B t)) (iteratedFDeriv ℝ m B₀) l K)
    (m : ℕ) (K : Set (Qa ℝ (Fin d)))
    (hK : Qo K) (hKV : K ⊆ V) :
    Qy
      (fun t => iteratedFDeriv ℝ m (fun y => (B t (a y)).bilinearComp
        (fderiv ℝ a y) (fderiv ℝ a y)))
      (iteratedFDeriv ℝ m (fun y => (B₀ (a y)).bilinearComp
        (fderiv ℝ a y) (fderiv ℝ a y))) l K := by
  apply tendstoUniformlyOn_of_seq_tendstoUniformlyOn
  intro s hs
  exact (jME hU hV hB₀ ha haU
    (fun x hx => ⟨U, hU, hx, Eventually.of_forall fun k => hB (s k)⟩)
    (fun x hx => ⟨V, hV, hx, Eventually.of_forall fun _ => ha⟩)
    (fun m C hC hCU => (nQ m C hC hCU).seq_tendstoUniformlyOn s hs)
    (fun _ _ _ _ => Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      Eventually.of_forall fun _ _ _ => by simpa using hε)).2 m K hK hKV
end Poincare.Analysis.Calculus
namespace PoincareMT
theorem ecP.tendstoUniformlyOn
    {G : uO.{u}} {T : ℝ}
    {M X : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [Qc X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    {R : a5T G T M} {gT : RiemannianMetric 3 X} {i : X → M}
    (h : ecP R gT i) (q : X) (a b : Fin 3) (k : ℕ)
    (K : Set (Qa ℝ (Fin 3))) (hK : Qo K)
    (hKt : K ⊆ (extChartAt (𝓡 3) q).target) :
    Qy
      (fun t => iteratedFDeriv ℝ k
        (ea7 (bax (R.flow.metric t) i) q a b))
      (iteratedFDeriv ℝ k (bmZ gT q a b)) (𝓝[<] T) K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨t₀, _, ht₀, hbound⟩ := h q a b k K hK hKt ε hε
  filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht x hx
  simpa only [dist_eq_norm, norm_sub_rev] using hbound t ht.1 ht.2 x hx
end PoincareMT
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.ajG
variable (F : kW.{u}) (T : ℝ) (C : l5.{u})
  {B : ℝ≥0∞} (R : bY 3 C.carrier {t : ℝ | T ≤ t ∧ ENNReal.ofReal t < B})
def cnZ (U : ℝ) (hU : U ∈ F.lG) (hUT : U < T)
    [Nonempty (F.slice U).carrier] :
    amG F.n5 F.aj5 F.parameters
      (slice F T C R) (metric F T C R) U :=
  (F.event U hU).dq7 (future := family F T C R)
    (fun _t ht => (bA9 F T C R (ht.2.trans_lt hUT)).symm)
@[simp] theorem aflu (U : ℝ) (hU : U ∈ F.lG) (hUT : U < T)
    [Nonempty (F.slice U).carrier] :
    (cnZ F T C R U hU hUT).kQ = (F.event U hU).kQ := rfl
theorem fZ2 (U : ℝ) (hU : U ∈ F.lG) (hUT : U < T)
    [Nonempty (F.slice U).carrier] (t : Ico (F.event U hU).kQ U)
    (x : (F.slice (F.event U hU).kQ).carrier) :
    (cnZ F T C R U hU hUT).abr t
      (bel F T C R _ ((F.event U hU).ag9.trans hUT) x) =
        bel F T C R t.1 (t.2.2.trans hUT) ((F.event U hU).abr t x) :=
  (F.event U hU).yag
    (past := fun q => ⟨F.slice q, F.metric q⟩) (future := family F T C R)
    (fun _q hq => (bA9 F T C R (hq.2.trans_lt hUT)).symm) t x
theorem jXU (U : ℝ) (hU : U ∈ F.lG) (hUT : U < T)
    [Nonempty (F.slice U).carrier] (t : Ico (F.event U hU).kQ U)
    (x : (F.slice (F.event U hU).kQ).carrier) :
    ((cnZ F T C R U hU hUT).abr t).symm
      (bel F T C R t.1 (t.2.2.trans hUT) ((F.event U hU).abr t x)) =
        bel F T C R _ ((F.event U hU).ag9.trans hUT) x := by
  apply ((cnZ F T C R U hU hUT).abr t).injective
  exact (((cnZ F T C R U hU hUT).abr t).apply_symm_apply _).trans
    (fZ2 F T C R U hU hUT t x).symm
theorem jXS (U : ℝ) (hU : U ∈ F.lG) (hUT : U < T)
    [Nonempty (F.slice U).carrier] :
    bel F T C R _ ((F.event U hU).ag9.trans hUT) ''
      (F.event U hU).acu = (cnZ F T C R U hU hUT).acu :=
  (F.event U hU).pVq
    (past := fun q => ⟨F.slice q, F.metric q⟩) (future := family F T C R)
    (fun _q hq => (bA9 F T C R (hq.2.trans_lt hUT)).symm)
theorem pXn (U : ℝ) (hU : U ∈ F.lG) (hUT : U < T)
    [Nonempty (F.slice U).carrier] :
    bel F T C R U hUT '' (F.event U hU).at5 =
      (cnZ F T C R U hU hUT).at5 :=
  (F.event U hU).yah
    (past := fun q => ⟨F.slice q, F.metric q⟩) (future := family F T C R)
    (fun _q hq => (bA9 F T C R (hq.2.trans_lt hUT)).symm)
theorem pXo (U : ℝ) (hU : U ∈ F.lG) (hUT : U < T)
    [Nonempty (F.slice U).carrier] (x : (F.slice (F.event U hU).kQ).carrier) :
    (cnZ F T C R U hU hUT).abT.map
      (bel F T C R _ ((F.event U hU).ag9.trans hUT) x) =
        bel F T C R U hUT ((F.event U hU).abT.map x) :=
  (F.event U hU).yaj
    (past := fun q => ⟨F.slice q, F.metric q⟩) (future := family F T C R)
    (fun _q hq => (bA9 F T C R (hq.2.trans_lt hUT)).symm) x
theorem pXp (U : ℝ) (hU : U ∈ F.lG) (hUT : U < T)
    [Nonempty (F.slice U).carrier] :
    eTn (F.event U hU) (cnZ F T C R U hU hUT) :=
  (F.event U hU).yak
    (past := fun q => ⟨F.slice q, F.metric q⟩) (future := family F T C R)
    (fun _q hq => (bA9 F T C R (hq.2.trans_lt hUT)).symm)
theorem pXq (U : ℝ) (hU : U ∈ F.lG) (hUT : U < T)
    [Nonempty (F.slice U).carrier] (x : (F.event U hU).terminal.carrier) :
    (cnZ F T C R U hU hUT).aaA.inverse x =
      bel F T C R _ ((F.event U hU).ag9.trans hUT)
        ((F.event U hU).aaA.inverse x) := by
  have hcopy {p q : a11.bln.{u}} (h : p = q)
      (S : l5.{u}) (A : Set p.1.carrier) (B : Set S.carrier)
      (e : ak4 p.1 S A B) (y : S.carrier) :
      (a11.dD3 h S A B e).inverse y =
        a11.identify p q h (e.inverse y) := by
    subst q
    rfl
  exact hcopy
    (ajG.bA9 F T C R ((F.event U hU).ag9.trans hUT)).symm
    (F.event U hU).terminal (F.event U hU).aBF univ
    (F.event U hU).aaA x
def bTM (V : aTG F.parameters F.slice F.metric T) :
    aTG F.parameters (slice F T C R) (metric F T C R) T :=
  V.eWc (future := family F T C R)
    (fun _t ht => (bA9 F T C R ht.2).symm)
@[simp] theorem pm4
    (V : aTG F.parameters F.slice F.metric T) :
    (bTM F T C R V).kQ = V.kQ := rfl
theorem jXQ
    (V : aTG F.parameters F.slice F.metric T)
    (t : Ico V.kQ T) (x : (F.slice V.kQ).carrier) :
    (bTM F T C R V).abr t
      (bel F T C R _ V.ag9 x) =
        bel F T C R t.1 t.2.2 (V.abr t x) :=
  V.yeC
    (past := fun q => ⟨F.slice q, F.metric q⟩) (future := family F T C R)
    (fun _q hq => (bA9 F T C R hq.2).symm) t x
theorem pXm (hF : F.vO = Ico 0 T)
    (U : ℝ) (hU : U ∈ F.lG) (hUT : U < T) [Nonempty (F.slice U).carrier]
    (a b : ℝ) (hab : a < b)
    (hJ : Icc a b ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < B})
    (hfree : Disjoint (bUf F T) (Ioc a b))
    (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : s ∈ Ico (F.event U hU).kQ U)
    (ht' : t ∈ Ico (F.event U hU).kQ U)
    (x : (slice F T C R (F.event U hU).kQ).carrier) :
    (bAT F T C R hF hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
        ((cnZ F T C R U hU hUT).abr ⟨s, hs'⟩ x) =
      (cnZ F T C R U hU hUT).abr ⟨t, ht'⟩ x := by
  have hb : b < T := (foy F T hfree).resolve_right
    (fun ha => (not_lt_of_ge (ha.trans hs.1)) (hs'.2.trans hUT))
  have hold : Icc a b ⊆ F.vO := by
    intro r hr
    rw [hF]
    exact ⟨(hJ hr).1, hr.2.trans_lt hb⟩
  have c3h := hfree.mono_left (subset_insert T F.lG)
  obtain ⟨y, rfl⟩ := (bel F T C R _ ((F.event U hU).ag9.trans hUT)).surjective x
  exact (congrArg ((bAT F T C R hF hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩)
    (fZ2 F T C R U hU hUT ⟨s, hs'⟩ y)).trans
      ((fZN F T C R hF hab hJ hfree hb hold c3h
        ⟨s, hs⟩ ⟨t, ht⟩ ((F.event U hU).abr ⟨s, hs'⟩ y)).trans
        ((congrArg (bel F T C R t (ht'.2.trans hUT))
          (F.cH5 U hU a b hab hold c3h s t hs ht hs' ht' y)).trans
            (fZ2 F T C R U hU hUT ⟨t, ht'⟩ y).symm))
theorem iAJ (hF : F.vO = Ico 0 T)
    (V : aTG F.parameters F.slice F.metric T)
    (hV : ∀ a b hab hJ hfree, ∀ s t : ℝ, ∀ hs : s ∈ Icc a b, ∀ ht : t ∈ Icc a b,
      ∀ hs' : s ∈ Ico V.kQ T, ∀ ht' : t ∈ Ico V.kQ T, ∀ x,
        (F.am3 a b hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
          (V.abr ⟨s, hs'⟩ x) = V.abr ⟨t, ht'⟩ x)
    (a b : ℝ) (hab : a < b)
    (hJ : Icc a b ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < B})
    (hfree : Disjoint (bUf F T) (Ioc a b))
    (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : s ∈ Ico V.kQ T) (ht' : t ∈ Ico V.kQ T)
    (x : (slice F T C R V.kQ).carrier) :
    (bAT F T C R hF hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
        ((bTM F T C R V).abr ⟨s, hs'⟩ x) =
      (bTM F T C R V).abr ⟨t, ht'⟩ x := by
  have hb : b < T := (foy F T hfree).resolve_right
    (fun ha => (not_lt_of_ge (ha.trans hs.1)) hs'.2)
  have hold : Icc a b ⊆ F.vO := by
    intro r hr
    rw [hF]
    exact ⟨(hJ hr).1, hr.2.trans_lt hb⟩
  have c3h := hfree.mono_left (subset_insert T F.lG)
  obtain ⟨y, rfl⟩ := (bel F T C R _ V.ag9).surjective x
  exact (congrArg ((bAT F T C R hF hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩)
    (jXQ F T C R V ⟨s, hs'⟩ y)).trans
      ((fZN F T C R hF hab hJ hfree hb hold c3h
        ⟨s, hs⟩ ⟨t, ht⟩ (V.abr ⟨s, hs'⟩ y)).trans
        ((congrArg (bel F T C R t ht'.2)
          (hV a b hab hold c3h s t hs ht hs' ht' y)).trans
            (jXQ F T C R V ⟨t, ht'⟩ y).symm))
end PoincareMT.alE.ajG
end
end
section
universe u
namespace PoincareMT
theorem fk1.ipH
    {F : kW.{u}} {T : Real}
    {I : aGo F T}
    (D : fk1 I)
    (policy : aIo F F.vO) :
    aIo D.extension.extended D.extension.extended.vO := by
  have old := D.jXf.fkY (Set.Subset.refl _) policy
  have frontier := D.gJE.gJF
  have pU1 : ∀ t ∈ D.extension.extended.vO,
      t ∈ D.extension.extended.lG → t ∈ F.vO ∨ t = T := by
    intro t ht hs
    have hle : t ≤ T := le_of_not_gt (fun hgt => D.dVf t ht hgt hs)
    rcases lt_or_eq_of_le hle with hlt | heq
    · left
      rw [I.azJ]
      exact ⟨D.extension.extended.ao7 ht, hlt⟩
    · exact Or.inr heq
  constructor
  · intro t ht hs hpost
    rcases pU1 t ht hs with hold | heq
    · exact old.nonempty t hold hs
    · exact frontier.nonempty t (Set.mem_singleton_iff.mpr heq) hs
  · intro t ht hs hempty
    rcases pU1 t ht hs with hold | heq
    · exact old.vanishing t hold hs
    · exact frontier.vanishing t (Set.mem_singleton_iff.mpr heq) hs
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure x9A : Prop where
  continuation : ∀ {F : kW.{u}} {T : ℝ}
    (I : aGo F T) (branch : cKg I),
    I.bjz.Nonempty → Nonempty (pUT I branch)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators intervalIntegral
universe u
namespace PoincareMT
structure l6I : Prop where
  dpz : ∀ (F : kW.{u}) (W : al9 F),
    Nonempty (apc W)
  continuation : ∀ {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [Qk M] [Qp M]
    [T2Space M] [T3Space M] [SecondCountableTopology M],
    ∀ {F : kW.{u}} {T : ℝ},
    ∀ I : aGo F T,
    ∀ {G : uO.{u}},
    ∀ H : zX G T M,
    ∀ L : bjx H,
    ∀ N : btY H,
    aGO H L N I →
      Nonempty (cKg I)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure x9P
    {F : kW.{u}} {T : ℝ}
    (I : aGo F T)
    (branch : cKg I) where
  terminal : Sum (pUT I branch)
    (pU0 I branch)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure x9O : Prop where
  continuation : ∀ {F : kW.{u}} {T : ℝ}
    (I : aGo F T) (branch : cKg I),
    I.bjz = ∅ → Nonempty (pU0 I branch)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure l6G
    (K : agd)
    (setup : a76 K) (dcI bd7 : ℝ)
    (g₀ : k5)
    (P : bTO.{u} g₀)
    (gtU : setup.n5 = g₀)
    (afkZ : P.dTO.constants = K) where
  aLZ : ℝ
  byB : ℝ
  bwf : ℝ
  x9q : 0 < aLZ
  lWt : fW9.{u} aLZ
  x9r : 0 < byB
  x9s : 0 < bwf
  fXa : bwf ≤ 1 / 200
  fmR : 2 * setup.epsilon ≤ bwf
  x9t :
    ∀ eta : ℝ, 0 < eta → eta ≤ bwf →
      ∀ C' : ℝ, 0 < C' → ∀ a : ℝ, 0 ≤ a →
        ∃ D₀ D : ℝ, 0 < D₀ ∧ 0 < D ∧
          ∀ F : uO.{u},
            F.interval ⊆ Set.Ici 0 → eOJ F →
            ∀ t, t ∈ F.interval → ∀ x : (F.slice t).carrier,
              D₀ ≤ F.scalar ⟨t, x⟩ →
              esK F eta C' t x →
              esL F a D t x
  pEh : jA4.{u} bwf
  cKf : aKf.{u}
  dVe : ℝ
  x9u : 0 < dVe
  l6H :
    anJ * dVe ≤ cKf.l8
  x9v : 2 * dVe ≤ 1 / 200
  jXc : 2 * setup.epsilon ≤ dVe
  pUP :
    ∀ {M : Type u} [Qc M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qk M] [Qp M]
      [T2Space M] [T3Space M] [SecondCountableTopology M]
      {F : uO.{u}} {T : ℝ},
      ∀ H : zX F T M,
        H.epsilon ≤ dVe → Nonempty (bjx H)
  fXb :
    setup.epsilon ≤
      min (1 / 200 : ℝ)
        (min ((Real.sqrt P.agW.bf0.bDf *
          (g₀.s9.radius + 5))⁻¹)
          (min (aLZ / 2) (min (byB / 2) bwf)))
  beta : ℝ
  beta_pos : 0 < beta
  c2q : beta < 1 / 2
  gluing : fXQ.{u} setup.epsilon beta
  dU1 : ℝ
  ddy : ℝ
  x9w : 0 < dU1
  x9x : 0 < ddy
  ivI : setup.C = max dU1 (ddy + 1)
  cnL : iz2.{u}
  pOE :
    ∀ {M : Type u} [Qc M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qk M] [Qp M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [Qs M],
      ∀ K : oz 3 M,
        ¬ Nonempty (bvY K) →
        ∀ eta : ℝ, (eta = setup.epsilon ∨ eta = 2 * setup.epsilon) →
          ∀ t, t ≤ 0 → ∀ x : M, c1U K t x eta dU1
  x9y :
    ∀ {M : Type u} [Qc M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qk M] [Qp M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [Qs M],
      ∀ K : oz 3 M, fjF K dU1
  jTy :
    ∀ t ∈ Set.Ico 0 P.agW.flow.base.lifetime,
      ∀ x : cZ,
        c2u P.agW.atlas P.agW.flow t x
          (beta * setup.epsilon / 3) ddy
  lXf : ∀ t : ℝ, ∀ x : cZ,
    ∀ N : bm4 P.agW.atlas P.agW.flow t
      (beta * setup.epsilon / 3) ddy x,
      Nonempty (l6E N)
  lJJ : 0 < dcI
  x9z :
    ∀ {M : Type u} [Qc M] [Qk M]
      [Qp M] [T2Space M] [T3Space M]
      [CompactSpace M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [SecondCountableTopology M],
      ∀ N : aPs (M := M),
        ∃ F : bY 3 M (Set.Icc 0 (1 / 16 : ℝ)),
          F.metric 0 = N.metric ∧
          HEq (F.connection 0) N.connection ∧
          (∀ t ∈ Set.Icc 0 (1 / 16 : ℝ), ∀ x : M,
            (F.connection t).iQ x ≤ 2) ∧
          (∀ t ∈ Set.Icc 0 (1 / 16 : ℝ), ∀ x : M, ∀ r : ℝ,
            0 < r → r ≤ setup.epsilon →
              ENNReal.ofReal (dcI * r ^ 3) ≤
                m7 (F.metric t) ((F.metric t).ball x r))
  gEy : pUQ.{u} setup.epsilon dcI
  eTj : ℝ
  ipF : 0 < eTj
  jXd : eTj ≤ K.a2X
  pmR_eq :
    bd7 = min (beta * setup.epsilon / 3)
      (min eTj
        (min P.agW.bf0.gEf⁻¹
          P.agW.bf0.bDf⁻¹))
  awW : ℝ
  bGd : 0 < awW
  pUR : ∀ A : ℝ, 0 < A →
    Nonempty (c2Z.{u} setup.epsilon setup.C A)
  fZA :
    c2Z.{u} setup.epsilon setup.C awW
  jXe : setup.selector = fZA.topOS
  iz4 :
    setup.selector.h (bd7 * setup.epsilon) bd7 ≤
      K.R₀ ^ (-1 / 2 : ℝ)
structure afB where
  constants : agd
  setup : a76 constants
  dcI : ℝ
  bd7 : ℝ
  n5 : k5
  brb : setup.n5 = n5
  apM : bTO.{u} n5
  gH8 : apM.dTO.constants = constants
  b6Y : HEq setup.anT
    apM.agW.flow
  aiz :
    l6G.{u} constants setup dcI bd7 n5
      apM brb gH8
structure afB.avL
    (S : afB.{u})
    (p : afC S.constants) : Prop where
  ayk : p.setup = S.setup
  wBz_eq : p.kappa 0 = S.dcI
  gJD : p.Delta 0 = S.bd7
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure dpE
    {K : agd} (schedule : byd K)
    (delta : ℝ → ℝ) (flow : kW.{u}) (jNF : ℝ) : Prop where
  cSP : 0 < jNF
  azJ : flow.vO = Set.Ico 0 jNF
  aZ0 : flow.aj5 = K
  alW : flow.n5 = schedule.setup.n5
  ae7A_eq : flow.parameters.epsilon = schedule.setup.epsilon
  ae7B_eq : flow.parameters.C = schedule.setup.C
  admissible : ayj flow
  a6U : aIo flow flow.vO
  amQ : ai7 flow
  canonical : evO flow
  asd : evP flow
  eTk : ∀ t, 0 ≤ t → flow.parameters.delta t = delta t
  cBH : ∀ j : ℕ, ∀ t ∈ auk j,
    0 ≤ t →
      flow.parameters.r t = schedule.r j ∧
      flow.parameters.kappa t = schedule.kappa j ∧
      flow.parameters.h t = schedule.setup.selector.h
        (delta t * flow.parameters.r t) (delta t)
structure fT8
    {K : agd} (schedule : byd K)
    (flow : kW.{u}) where
  extension : aC8 flow
  azJ : extension.extended.vO = Set.Ici 0
  admissible : ayj extension.extended
  a6U :
    aIo extension.extended extension.extended.vO
  amQ : ai7 extension.extended
  canonical : evO extension.extended
  asd : evP extension.extended
  cBH : ∀ j : ℕ, ∀ t ∈ auk j,
    t ∈ extension.extended.vO →
      extension.extended.parameters.r t = schedule.r j ∧
      extension.extended.parameters.kappa t = schedule.kappa j ∧
      extension.extended.parameters.delta t ≤ schedule.Delta j ∧
      extension.extended.parameters.h t = schedule.setup.selector.h
        (extension.extended.parameters.delta t * extension.extended.parameters.r t)
        (extension.extended.parameters.delta t)
  cRf : ∀ aXg : Set ℝ, Qo aXg →
    (extension.extended.lG ∩ aXg).Finite
  gEh : ∀ T : ℝ, T ∉ extension.extended.lG →
    ∃ d : ℝ, 0 < d ∧
      (extension.extended.lG ∩ Set.Ioo (T - d) (T + d)).Finite
structure gEn
    {M : Type u} [Qc M] [Qk M] [Qp M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M]
    (N : aPs (M := M)) where
  flow : kW.{u}
  schedule : byd flow.aj5
  wCH : ∀ i : ℕ, 0 < i →
    Nonempty (pUN flow.aj5 schedule i)
  cH1 : ℝ → ℝ
  jNk : AntitoneOn cH1 (Set.Ici 0)
  jNl : ∀ t ∈ flow.vO, 0 < cH1 t
  ipO : ∀ t ∈ flow.vO,
    flow.parameters.delta t = cH1 t
  ae7A_eq : flow.parameters.epsilon = schedule.setup.epsilon
  ae7B_eq : flow.parameters.C = schedule.setup.C
  admissible : ayj flow
  a6U : aIo flow flow.vO
  amQ : ai7 flow
  canonical : evO flow
  asd : evP flow
  jNm : schedule.setup.n5 = flow.n5
  pnm : ip4 flow
  pnn : ip5 flow
  pnp : jM3 flow
  fUh : cbQ flow {
    admissible := admissible
    amQ := amQ
    jNx := pnm
    lKq := pnn
    gEx := pnp }
  azJ : flow.vO = Set.Ici 0
  cH0 : Diffeomorph (𝓡 3) (𝓡 3) M
    (flow.slice 0).carrier ∞
  aPW_pullback : ∀ x v w,
    (flow.metric 0).inner (cH0 x)
      (mfderiv (𝓡 3) (𝓡 3) cH0 x v)
      (mfderiv (𝓡 3) (𝓡 3) cH0 x w) =
        N.metric.inner x v w
  cBH : ∀ j : ℕ, ∀ t ∈ auk j,
    t ∈ flow.vO →
      flow.parameters.r t = schedule.r j ∧
      flow.parameters.kappa t = schedule.kappa j ∧
      flow.parameters.delta t ≤ schedule.Delta j ∧
      flow.parameters.h t = schedule.setup.selector.h
        (flow.parameters.delta t * flow.parameters.r t)
        (flow.parameters.delta t)
  cRf : ∀ aXg : Set ℝ, Qo aXg →
    (flow.lG ∩ aXg).Finite
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.dpH
theorem wCy (F : kW.{u}) (hS : F.lG = ∅) :
    ayj F where
  eTe := by intro T hT; simp only [hS, mem_empty_iff_false] at hT
  eTf := by intro T hT; simp only [hS, mem_empty_iff_false] at hT
  fT3 := by intro T hT; simp only [hS, mem_empty_iff_false] at hT
variable {M : Type u} [Qc M] [Qk M] [Qp M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [CompactSpace M] [Nonempty M]
  (g0 : k5) (K : agd) (P : aEX)
  (I : aPs (M := M))
  (hRP : dnf (M := M))
  {J : Set ℝ} (F : bY 3 M J) (h0 : F.metric 0 = I.metric)
  (asM : IsLeast J 0)
  (hmax : ∀ b : ℝ, 0 < b → Ico 0 b ⊆ J → b ∉ J →
    ∀ L s : ℝ, s < b → ∃ t ∈ Ioo (max 0 s) b, ∃ x : M,
      L < (F.connection t).iQ x)
noncomputable def pnk (T : ℝ) (hT : 0 < T) (hJ : J = Ico 0 T) :
    aRq (jNj g0 K P I hRP F h0 asM hmax) T where
  start := 0
  ea6 := asM.1
  start_lt := hT
  lKu := Or.inl rfl
  afN := hJ ▸ Subset.rfl
  dD8 := by simp [jNj]
  flow := dD2.restrict F (hJ ▸ Subset.rfl) ordConnected_Ico (by
    refine ⟨0, ⟨le_rfl, hT⟩, T / 2, ⟨by linarith, by linarith⟩, ?_⟩
    linarith)
  identify := fun _ => Diffeomorph.refl (𝓡 3) M ∞
  bqI := fun _ => rfl
  amg := by
    intro t x v w
    dsimp only [jNj] at x v w ⊢
    change (F.metric t.1).inner (id x)
      (mfderiv (𝓡 3) (𝓡 3) (id : M → M) x v)
      (mfderiv (𝓡 3) (𝓡 3) (id : M → M) x w) = _
    simp only [mfderiv_id]
    rfl
  ea3 := by intros; rfl
  ip2 := hmax T hT (hJ ▸ Subset.rfl) (by simp [hJ])
@[simp] theorem ae7S (T : ℝ) (hT : 0 < T) (hJ : J = Ico 0 T) :
    (pnk g0 K P I hRP F h0 asM hmax T hT hJ).start = 0 := rfl
end PoincareMT.dpH
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
namespace M48
theorem jK1 {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ D.aF := by
  have h := aaH.oJ5 g (k := 0)
    (aaH.isSmoothCovariantTensor_ricciEvaluation D) isOpen_univ
    (V := fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)
  have htrace (x : M) (v : Fin 0 → Qb (𝓡 n) x) :
      aaH.a2W g D.v9 x v = D.aF x := by
    have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hv]
    simp [aaH.a2W, aO.v9,
      aO.aF]
  simpa only [htrace, contMDiffOn_univ] using h
theorem ysT {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g) (x : M) :
    BddAbove (range (fun v : {v : Qb (𝓡 3) x // g.inner x v v = 1} =>
      |mvfderiv (𝓡 3) D.aF x v.1|)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  refine ⟨‖mvfderiv (𝓡 3) D.aF x‖, ?_⟩
  rintro _ ⟨v, rfl⟩
  have hv : ‖v.1‖ = 1 := by
    rw [norm_eq_sqrt_real_inner]
    change Real.sqrt (g.inner x v.1 v.1) = 1
    rw [v.2, Real.sqrt_one]
  simpa only [Real.norm_eq_abs, hv, mul_one] using
    (mvfderiv (𝓡 3) D.aF x).le_opNorm v.1
theorem ysU {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g) (x : M)
    (v : Qb (𝓡 3) x) (hv : g.inner x v v = 1) :
    |mvfderiv (𝓡 3) D.aF x v| ≤ aje g D x :=
  le_csSup (ysT g D x) ⟨⟨v, hv⟩, rfl⟩
end M48
namespace apc
variable {F : kW.{u}} {W : al9 F}
  (H : apc W)
theorem lM6 {J : Set ℝ} {r C : ℝ}
    (hJ : H.generalized.interval ⊆ J)
    (analytic : iz3 F J r C)
    (t : ℝ) (ht : t ∈ H.generalized.interval)
    (x : (H.generalized.slice t).carrier)
    (hQ : r⁻¹ ^ 2 ≤ (H.generalized.connection t).aF x)
    (v : Qb (𝓡 3) x) (hv : (H.generalized.metric t).inner x v v = 1) :
    |mvfderiv (𝓡 3) (H.generalized.connection t).aF x v| ≤
      C * (H.generalized.connection t).aF x ^ (3 / 2 : ℝ) := by
  let f := H.history.forward t ht
  let w := mfderiv (𝓡 3) (𝓡 3) f x v
  have hw : (F.metric t).inner (f x) w w = 1 :=
    (H.history.amg t ht x v v).trans hv
  have hscalar : (F.connection t).aF ∘ f =
      (H.generalized.connection t).aF :=
    funext (H.aBH t ht)
  have hderiv := mvfderiv_comp_apply x
    ((M48.jK1 (F.connection t)).mdifferentiable (by simp) (f x))
    ((H.history.aa6 t ht).mdifferentiable (by simp) x) v
  rw [hscalar] at hderiv
  rw [hderiv]
  apply (M48.ysU (F.metric t) (F.connection t) (f x) w hw).trans
  have adD : r⁻¹ ^ 2 ≤ (F.connection t).aF (f x) := by
    simpa only [f, H.aBH] using hQ
  simpa only [f, H.aBH] using
    (analytic t (hJ ht) (W.afN (H.aPg ▸ ht)) (f x) adD).1
theorem p1r (t : ℝ) (ht : t ∈ H.generalized.interval)
    (h : aUJ (F.connection t) t) :
    aUJ (H.generalized.connection t) t := by
  refine ⟨h.1, ?_, ?_⟩
  · intro x _
    simpa only [H.aBH] using h.2.1 (H.history.forward t ht x) (mem_univ _)
  · intro x _ hx
    have hy : 0 < (F.connection t).agn (H.history.forward t ht x) := by
      simpa only [H.ewU] using hx
    simpa only [H.aBH, H.ewU] using
      h.2.2 (H.history.forward t ht x) (mem_univ _) hy
theorem clO (t : ℝ) (ht : t ∈ H.generalized.interval)
    (h : aUJ (F.connection t) t) (x : (H.generalized.slice t).carrier) :
    -6 ≤ (H.generalized.connection t).aF x := by
  have ab5 := (H.p1r t ht h).2.1 x (mem_univ _)
  have lB : 0 < 1 + 4 * t := by linarith [h.1]
  have hquot : -6 ≤ (-6 : ℝ) / (1 + 4 * t) := by
    apply (le_div_iff₀ lB).2
    nlinarith [h.1]
  exact hquot.trans ab5
end apc
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qk M] [Qp M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qs M]
  {K : oz 3 M} {t : ℝ} {x : M} {epsilon C C' : ℝ}
def d93.bkZ
    (N : d93 K t x epsilon C) (hCC' : C ≤ C') :
    d93 K t x epsilon C' :=
  { N with eOI := N.eOI.trans hCC' }
theorem d94.bkZ
    (N : d94 K t C) (hCC' : C ≤ C') :
    d94 K t C' := by
  have hC' : 0 < C' := N.an2.trans_le hCC'
  have hinv : C'⁻¹ ≤ C⁻¹ := (inv_le_inv₀ hC' N.an2).2 hCC'
  have hdiam : 0 ≤ au4 (K.flow.metric t) Set.univ := by
    unfold au4
    apply Real.sSup_nonneg
    rintro y ⟨p, rfl⟩
    exact ENNReal.toReal_nonneg
  have hinf : 0 < sInf (Set.range (fun y : M =>
      (K.flow.connection t).aF y ^ (-1 / 2 : ℝ))) :=
    pos_of_mul_pos_right (hdiam.trans_lt N.bvH) N.an2.le
  refine { N with
    an2 := hC'
    gCx := ?_
    bIJ := ?_
    bvH := ?_ }
  · obtain ⟨B, hB, b1Q⟩ := N.gCx
    exact ⟨B, hinv.trans_lt hB, b1Q⟩
  · by_cases hsup : 0 ≤ sSup (Set.range (fun y : M =>
        (K.flow.connection t).aF y ^ (-1 / 2 : ℝ)))
    · exact (mul_le_mul_of_nonneg_right hinv hsup).trans_lt N.bIJ
    · exact (mul_neg_of_pos_of_neg (inv_pos.mpr hC')
        (lt_of_not_ge hsup)).trans_le hdiam
  · exact N.bvH.trans_le (mul_le_mul_of_nonneg_right hCC' hinf.le)
theorem c1U.bkZ
    (h : c1U K t x epsilon C) (hCC' : C ≤ C') :
    c1U K t x epsilon C' := by
  cases h with
  | b9 N hcenter => exact .b9 N hcenter
  | cap N => exact .cap (N.bkZ hCC')
  | component N => exact .component (N.bkZ hCC')
  | round N => exact .round N
theorem fjF.bkZ
    (h : fjF K C) (hCC' : C ≤ C') :
    fjF K C' := by
  obtain ⟨B, hB, hBC, hbounds⟩ := h
  exact ⟨B, hB, hBC.trans_le hCC', hbounds⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aC8
variable {F : kW.{u}} (E : aC8 F)
  {C : l5.{u}} {a q : ℝ} {J : Set ℝ} {U : Set C.carrier}
theorem eaX (d : rJ F C a q J U)
    (hU : IsOpen U) (s : ℝ) (hs : s ∈ J)
    (x : C.carrier) (hx : x ∈ U) (v w : Qb (𝓡 3) x) :
    (E.c2r d).abL s hs x v w = d.abL s hs x v w := by
  let f := E.identify (a + s / q) (d.afN ⟨s, hs, rfl⟩)
  have hd := ((d.aa6 s hs).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hf := f.contMDiff.mdifferentiable (by simp) (d.forward s hs x)
  change q * (E.extended.metric (a + s / q)).inner (f (d.forward s hs x))
      (mfderiv (𝓡 3) (𝓡 3) (f ∘ d.forward s hs) x v)
      (mfderiv (𝓡 3) (𝓡 3) (f ∘ d.forward s hs) x w) = _
  rw [mfderiv_comp x hf hd]
  change q * (E.extended.metric (a + s / q)).inner (f (d.forward s hs x))
      (mfderiv (𝓡 3) (𝓡 3) f (d.forward s hs x)
        (mfderiv (𝓡 3) (𝓡 3) (d.forward s hs) x v))
      (mfderiv (𝓡 3) (𝓡 3) f (d.forward s hs x)
        (mfderiv (𝓡 3) (𝓡 3) (d.forward s hs) x w)) = _
  rw [E.amg]
  rfl
end PoincareMT.aC8
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {F : kW.{u}} {C : l5.{u}}
  {a q : ℝ} {J : Set ℝ} {U : Set C.carrier}
theorem rJ.dds
    (e : rJ F C a q J U) {s : ℝ} (hs : s ∈ J)
    (aXo : ∃ s' ∈ J, s' < s) :
    e.forward s hs '' U ⊆ aUP F (a + s / q) := by
  intro y hy hT
  let : Nonempty (F.slice (a + s / q)).carrier := ⟨y⟩
  exact e.bcA s hs hT aXo hy
theorem rJ.lVs
    {l b : ℝ} (e : rJ F C a q (Ioc l b) U)
    {s : ℝ} (hs : s ∈ Ioc l b) :
    e.forward s hs '' U ⊆ aUP F (a + s / q) := by
  apply e.dds hs
  exact ⟨(l + s) / 2, ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩,
    by linarith [hs.1]⟩
theorem rJ.jUC
    {r rho : ℝ} (jD : 0 < rho) (hlt : rho < r)
    (e : rJ F C a q (Icc (-r ^ 2) 0) U)
    {s : ℝ} (hs : s ∈ Icc (-rho ^ 2) 0) :
    ∃ hs' : s ∈ Icc (-r ^ 2) 0,
      e.forward s hs' '' U ⊆ aUP F (a + s / q) := by
  have hsq : rho ^ 2 < r ^ 2 := by nlinarith
  have hs' : s ∈ Icc (-r ^ 2) 0 := ⟨by linarith [hs.1], hs.2⟩
  refine ⟨hs', e.dds hs' ?_⟩
  exact ⟨(-r ^ 2 + s) / 2, ⟨by linarith [hs.1], by nlinarith [hs.2]⟩,
    by linarith [hs.1]⟩
theorem rJ.l0r {t r : ℝ}
    (x : (F.slice t).carrier) (hr : 0 < r)
    (e : rJ F (F.slice t) t 1 (Icc (-r ^ 2) 0)
      ((F.metric t).ball x r))
    (hbase : ∀ h y, y ∈ (F.metric t).ball x r → HEq (e.forward 0 h y) y) :
    (F.metric t).ball x r ⊆ aUP F t := by
  have hzero : (0 : ℝ) ∈ Icc (-r ^ 2) 0 := ⟨neg_nonpos.mpr (sq_nonneg r), le_rfl⟩
  have hreg := e.dds hzero
    ⟨-r ^ 2, ⟨le_rfl, neg_nonpos.mpr (sq_nonneg r)⟩,
      neg_lt_zero.mpr (sq_pos_of_pos hr)⟩
  intro y hy
  have he : (⟨t + 0 / 1, e.forward 0 hzero y⟩ : Σ s, (F.slice s).carrier) = ⟨t, y⟩ :=
    Sigma.ext (by simp) (hbase hzero y hy)
  exact (congrArg (fun p : Σ s, (F.slice s).carrier =>
    p.2 ∈ aUP F p.1) he).mp (hreg ⟨y, hy, rfl⟩)
theorem apc.yje
    {W : al9 F} (H : apc W)
    (hU : IsOpen U) (htime : ∀ s ∈ J, a + s / q ∈ H.generalized.interval)
    (e : rJ F C a q J U)
    (aXo : ∀ s ∈ J, ∃ s' ∈ J, s' < s) :
    ∃ d : abI H.generalized C a q J U,
      (∀ s hs x, x ∈ U → H.history.forward (a + s / q) (htime s hs)
        (d.forward s hs x) = e.forward s hs x) ∧
      (∀ s hs x, x ∈ U → ∀ v w : Qb (𝓡 3) x,
        d.abL s hs x v w = e.abL s hs x v w) :=
  H.cJP C a q J U hU htime e
    (fun s hs => e.dds hs (aXo s hs))
end PoincareMT
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
private theorem p1t {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (γ : ℝ → M) :
    g.pathELength γ 0 1 = ∫⁻ s in Icc (0 : ℝ) 1,
      ENNReal.ofReal (g.cV (γ s)
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc 0 1) s 1)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.pathELength (𝓡 n) γ 0 1 = _
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro s _
  dsimp only
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl
private theorem maT {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {γ : ℝ → M} {a b : ℝ}
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b)) (hab : a ≤ b) :
    g.edist (γ a) (γ b) ≤ g.pathELength γ a b := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab
variable {G : uO.{u}} {F : kW.{u}}
  (H : aG8 G F) (t : ℝ) (ht : t ∈ G.interval)
theorem aG8.p1u
    (γ : ℝ → (G.slice t).carrier)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc 0 1)) :
    (F.metric t).pathELength (H.forward t ht ∘ γ) 0 1 =
      (G.metric t).pathELength γ 0 1 := by
  rw [p1t, p1t]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro s hs
  dsimp only
  have hderiv := mfderiv_comp_mfderivWithin s
    ((H.aa6 t ht).mdifferentiable (by simp) (γ s))
    (hγ.mdifferentiableOn one_ne_zero s hs)
    ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn s hs)
  rw [hderiv]
  congr 1
  exact congrArg Real.sqrt (H.amg t ht (γ s) _ _)
theorem aG8.ysw
    (x y : (G.slice t).carrier) :
    (F.metric t).edist (H.forward t ht x) (H.forward t ht y) ≤
      (G.metric t).edist x y := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro L hL
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : (G.slice t).carrier → Type _) :=
    ⟨(G.metric t).toRiemannianMetric⟩
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hL
  have hcomp : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 (H.forward t ht ∘ γ) (Icc 0 1) :=
    (H.aa6 t ht).of_le (by simp) |>.comp_contMDiffOn hγ
  have h := maT (F.metric t) hcomp zero_le_one
  rw [H.p1u t ht γ hγ] at h
  simpa only [Function.comp_apply, h0, h1] using h.trans hlen.le
theorem aG8.ixf
    (x : (G.slice t).carrier) (r : ℝ) :
    H.forward t ht '' (G.metric t).ball x r ⊆
      (F.metric t).ball (H.forward t ht x) r := by
  rintro _ ⟨y, hy, rfl⟩
  exact (H.ysw t ht x y).trans_lt hy
theorem aG8.jTw
    (x : (G.slice t).carrier) (r : ℝ)
    (hball : (F.metric t).ball (H.forward t ht x) r ⊆ Set.range (H.forward t ht)) :
    H.forward t ht '' (G.metric t).ball x r =
      (F.metric t).ball (H.forward t ht x) r := by
  apply Set.Subset.antisymm (H.ixf t ht x r)
  intro y hy
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : (F.slice t).carrier → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hy
  have alI : MapsTo γ (Icc (0 : ℝ) 1) (Set.range (H.forward t ht)) := by
    intro s hs
    apply hball
    have hd := maT (F.metric t)
      (hγ.mono (Icc_subset_Icc le_rfl hs.2)) hs.1
    have hmono : (F.metric t).pathELength γ 0 s ≤ (F.metric t).pathELength γ 0 1 :=
      Manifold.pathELength_mono le_rfl hs.2
    simpa only [RiemannianMetric.ball, mem_ofPred_eq, h0] using
      hd.trans_lt (hmono.trans_lt hlen)
  let β := H.inverse t ht ∘ γ
  have hβ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 β (Icc 0 1) :=
    ((H.yF t ht).of_le (by simp)).comp hγ alI
  have uj : (G.metric t).pathELength β 0 1 = (F.metric t).pathELength γ 0 1 := by
    rw [← H.p1u t ht β hβ]
    exact Manifold.pathELength_congr (fun s hs => H.z7 t ht (alI hs))
  refine ⟨H.inverse t ht y, ?_, H.z7 t ht (hball hy)⟩
  have hd := maT (G.metric t) hβ zero_le_one
  rw [uj] at hd
  simpa only [RiemannianMetric.ball, mem_ofPred_eq, β, Function.comp_apply,
    h0, h1, H.tA t ht x] using
    hd.trans_lt hlen
theorem apc.pGc
    {W : al9 F} (D : apc W)
    (t : ℝ) (ht : t ∈ D.generalized.interval) (x : (D.generalized.slice t).carrier) (r : ℝ)
    (hball : (F.metric t).ball (D.history.forward t ht x) r ⊆ aUP F t) :
    m7 (D.generalized.metric t) ((D.generalized.metric t).ball x r) =
      m7 (F.metric t) ((F.metric t).ball (D.history.forward t ht x) r) := by
  rw [← D.b4V t ht, D.history.jTw t ht x r]
  simpa only [D.b2n] using hball
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rJ
variable {F : kW.{u}} {C : l5.{u}}
  {a q : ℝ} {J J' : Set ℝ} {U U' : Set C.carrier}
  (e : rJ F C a q J U)
  (hJ : J' ⊆ J) (hconnected : J'.OrdConnected) (hU : U' ⊆ U)
noncomputable def restrict : rJ F C a q J' U' where
  iO := e.iO
  aJd := hconnected
  afN := (image_mono hJ).trans e.afN
  forward := fun s hs => e.forward s (hJ hs)
  inverse := fun s hs => e.inverse s (hJ hs)
  aa6 := fun s hs => (e.aa6 s (hJ hs)).mono hU
  yF := fun s hs => (e.yF s (hJ hs)).mono (image_mono hU)
  tA := fun s hs x hx => e.tA s (hJ hs) (hU hx)
  z7 := fun s hs x hx => e.z7 s (hJ hs) (image_mono hU hx)
  aNd := fun a b hab ht hs s hsm t htm hs' ht' x hx =>
    e.aNd a b hab ht hs s (hJ hsm) t (hJ htm) hs' ht' x (hU hx)
  bcA := by
    intro s hs hT _ aXo
    apply (image_mono hU).trans
    apply e.bcA s (hJ hs) hT
    obtain ⟨s', hs', hlt⟩ := aXo
    exact ⟨s', hJ hs', hlt⟩
  aVR := fun s hs hT _ t ht ht' x hx =>
    e.aVR s (hJ hs) hT t (hJ ht) ht' x (hU hx)
  aY5 := fun s hs hT _ t ht ht' x hx =>
    e.aY5 s (hJ hs) hT t (hJ ht) ht' x (hU hx)
theorem pKo (s : ℝ) (hs : s ∈ J') (x : C.carrier) :
    (e.restrict hJ hconnected hU).forward s hs x = e.forward s (hJ hs) x := rfl
end PoincareMT.rJ
end
section
universe u
namespace PoincareMT
private theorem ma0 {n : ℕ} {f : Fin (n + 1) → ℝ}
    {a : ℝ} (hf : Antitone f) (ha : a ≤ f (Fin.last n)) :
    Antitone (Fin.snoc f a) := by
  intro j k hjk
  cases j using Fin.lastCases with
  | last =>
      have hk : k = Fin.last (n + 1) := le_antisymm (Fin.le_last k) hjk
      subst k
      exact le_rfl
  | cast j =>
      cases k using Fin.lastCases with
      | last =>
          simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
            ha.trans (hf (Fin.le_last j))
      | cast k =>
          simpa only [Fin.snoc_castSucc] using hf hjk
private theorem yto {n : ℕ} {f : Fin (n + 1) → ℝ}
    {a : ℝ} (hf : Antitone f) (ha : a ≤ f (Fin.last n)) :
    Antitone (Function.update f (Fin.last n) a) := by
  intro j k hjk
  by_cases hk : k = Fin.last n
  · subst k
    by_cases hj : j = Fin.last n
    · subst j
      exact le_rfl
    · simpa [Function.update, hj] using ha.trans (hf (Fin.le_last j))
  · have hj : j ≠ Fin.last n := by
      intro heq
      subst j
      exact hk (le_antisymm (Fin.le_last k) hjk)
    simpa [Function.update, hj, hk] using hf hjk
namespace afC
variable {K : agd}
    (p : afC K) (Q : cbO.{u} p)
    (R : bMu p Q)
theorem ma1 : R.bo1 ≤ p.Delta (Fin.last p.i) :=
  R.jTT.trans (Q.dcJ R.nO R.r_pos R.evT).2
noncomputable def bJk : afC K where
  setup := p.setup
  i := p.i + 1
  i_pos := Nat.succ_pos _
  r := Fin.snoc p.r R.nO
  kappa := Fin.snoc p.kappa Q.bv7
  Delta := Fin.snoc
    (Function.update p.Delta (Fin.last p.i) R.bo1) R.bo1
  r_pos := by
    intro j
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using R.r_pos
    | cast j => simpa only [Fin.snoc_castSucc] using p.r_pos j
  aqS := by
    intro j
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using Q.aqS
    | cast j => simpa only [Fin.snoc_castSucc] using p.aqS j
  cna := by
    intro j
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using R.avI
    | cast j =>
        by_cases hj : j = Fin.last p.i
        · subst j
          simpa using R.avI
        · simpa [Function.update, hj] using p.cna j
  che := ma0 p.che R.evT
  c2n := ma0 p.c2n Q.lJ8
  dpB := ma0
    (yto p.dpB (p.ma1 Q R))
    (by simp)
  r_zero := by
    change Fin.snoc (α := fun _ => ℝ) p.r R.nO
      (0 : Fin (p.i + 1 + 1)) = p.setup.epsilon
    rw [Fin.snoc_apply_zero]
    exact p.r_zero
  bd5 := by
    intro j
    cases j using Fin.lastCases with
    | last =>
        simpa only [Fin.snoc_last] using
          R.evT.trans (p.bd5 (Fin.last p.i))
    | cast j => simpa only [Fin.snoc_castSucc] using p.bd5 j
  fZz := by
    have hdelta : R.bo1 ≤ K.a2X :=
      (p.ma1 Q R).trans (p.fZz (Fin.last p.i))
    intro j
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hdelta
    | cast j =>
        by_cases hj : j = Fin.last p.i
        · subst j
          simpa using hdelta
        · simpa [Function.update, hj] using p.fZz j
@[simp] theorem yti : (p.bJk Q R).setup = p.setup := rfl
@[simp] theorem wBN : (p.bJk Q R).i = p.i + 1 := rfl
@[simp] theorem lJM (j : Fin (p.i + 1)) :
    (p.bJk Q R).r j.castSucc = p.r j := by
  change Fin.snoc (α := fun _ => ℝ) p.r R.nO j.castSucc = p.r j
  exact Fin.snoc_castSucc (α := fun _ => ℝ) R.nO p.r j
@[simp] theorem lJN (j : Fin (p.i + 1)) :
    (p.bJk Q R).kappa j.castSucc = p.kappa j := by
  change Fin.snoc (α := fun _ => ℝ) p.kappa Q.bv7 j.castSucc = p.kappa j
  exact Fin.snoc_castSucc (α := fun _ => ℝ) Q.bv7 p.kappa j
theorem ma2 (j : Fin (p.i + 1)) :
    (p.bJk Q R).Delta j.castSucc =
      Function.update p.Delta (Fin.last p.i) R.bo1 j := by
  change Fin.snoc (α := fun _ => ℝ)
    (Function.update p.Delta (Fin.last p.i) R.bo1)
    R.bo1 j.castSucc = _
  exact Fin.snoc_castSucc (α := fun _ => ℝ) R.bo1 _ j
theorem pmV (j : Fin (p.i + 1)) (hj : j.val < p.i) :
    (p.bJk Q R).Delta j.castSucc = p.Delta j := by
  have hne : j ≠ Fin.last p.i := by
    intro heq
    have hval := congrArg Fin.val heq
    exact (Nat.ne_of_lt hj) hval
  simp [ma2, Function.update, hne]
@[simp] theorem pmT :
    (p.bJk Q R).Delta (Fin.last p.i).castSucc = R.bo1 := by
  simp [ma2]
@[simp] theorem lJH :
    (p.bJk Q R).r (Fin.last (p.i + 1)) = R.nO := by
  change Fin.snoc (α := fun _ => ℝ) p.r R.nO (Fin.last (p.i + 1)) = R.nO
  exact Fin.snoc_last (α := fun _ => ℝ) R.nO p.r
@[simp] theorem lJI :
    (p.bJk Q R).kappa (Fin.last (p.i + 1)) = Q.bv7 := by
  change Fin.snoc (α := fun _ => ℝ) p.kappa Q.bv7
    (Fin.last (p.i + 1)) = Q.bv7
  exact Fin.snoc_last (α := fun _ => ℝ) Q.bv7 p.kappa
@[simp] theorem ytn :
    (p.bJk Q R).Delta (Fin.last (p.i + 1)) = R.bo1 := by
  change Fin.snoc (α := fun _ => ℝ)
    (Function.update p.Delta (Fin.last p.i) R.bo1)
    R.bo1 (Fin.last (p.i + 1)) = R.bo1
  exact Fin.snoc_last (α := fun _ => ℝ) R.bo1 _
theorem wBP (j : Fin (p.i + 1)) :
    (p.bJk Q R).Delta j.castSucc ≤ p.Delta j := by
  by_cases hj : j = Fin.last p.i
  · subst j
    simpa using p.ma1 Q R
  · simp [ma2, Function.update, hj]
@[simp] theorem afns : (p.bJk Q R).r 0 = p.r 0 := by
  change Fin.snoc (α := fun _ => ℝ) p.r R.nO
    (0 : Fin (p.i + 1 + 1)) = p.r 0
  exact Fin.snoc_apply_zero (α := fun _ => ℝ) R.nO p.r
@[simp] theorem ytj :
    (p.bJk Q R).kappa 0 = p.kappa 0 := by
  change Fin.snoc (α := fun _ => ℝ) p.kappa Q.bv7
    (0 : Fin (p.i + 1 + 1)) = p.kappa 0
  exact Fin.snoc_apply_zero (α := fun _ => ℝ) Q.bv7 p.kappa
@[simp] theorem ytk : (p.bJk Q R).Delta 0 = p.Delta 0 := by
  change Fin.snoc (α := fun _ => ℝ)
    (Function.update p.Delta (Fin.last p.i) R.bo1) R.bo1
    (0 : Fin (p.i + 1 + 1)) = p.Delta 0
  rw [Fin.snoc_apply_zero]
  have hne : (0 : Fin (p.i + 1)) ≠ Fin.last p.i := by
    intro heq
    exact (Nat.ne_of_lt p.i_pos) (congrArg Fin.val heq)
  simp [Function.update, hne]
end afC
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.Proofs.wI
variable {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) N]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ N]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
theorem fWZ
    (D : aO g) (D' : aO h)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 3) (𝓡 3) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 3) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y u)
        (mfderiv (𝓡 3) (𝓡 3) f y v))
    {x : M} (hx : x ∈ U) :
    (∀ u v : Qb (𝓡 3) x,
      aO.afl g x u v →
        0 < D.oH x u v) ↔
    (∀ u v : Qb (𝓡 3) (f x),
      aO.afl h (f x) u v →
        0 < D'.oH (f x) u v) := by
  have kq (u v : Qb (𝓡 3) x) :
      D.oH x u v = D'.oH (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x u) (mfderiv (𝓡 3) (𝓡 3) f x v) := by
    unfold aO.oH
    rw [D.bdj D' hU hf d7 hx,
      d7 x hx u u, d7 x hx v v, d7 x hx u v]
  have hpair (u v : Qb (𝓡 3) x) :
      aO.afl g x u v ↔
      aO.afl h (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x u) (mfderiv (𝓡 3) (𝓡 3) f x v) := by
    unfold aO.afl
    rw [d7 x hx u u, d7 x hx v v, d7 x hx u v]
  constructor
  · intro hpos u v huv
    have hsurj := (g.aXJ h x
      (fun a b => (d7 x hx a b).symm)).2
    obtain ⟨a, rfl⟩ := hsurj u
    obtain ⟨b, rfl⟩ := hsurj v
    rw [← kq]
    exact hpos a b ((hpair a b).mpr huv)
  · intro hpos u v huv
    rw [kq]
    exact hpos _ _ ((hpair u v).mp huv)
theorem ykT
    (D D' : aO g) (x : M) :
    (∀ u v : Qb (𝓡 3) x,
      aO.afl g x u v →
        0 < D.oH x u v) ↔
    (∀ u v : Qb (𝓡 3) x,
      aO.afl g x u v →
        0 < D'.oH x u v) := by
  simpa only [id_eq] using fWZ D D'
    (f := id) isOpen_univ contMDiff_id.contMDiffOn
    (fun y _ u v => by rw [mfderiv_id]; rfl)
    (mem_univ x)
theorem jSY
    (D : aO g) (D' : aO h)
    (e : Diffeomorph (𝓡 3) (𝓡 3) M N ∞)
    (d7 : ∀ y, ∀ u v : Qb (𝓡 3) y,
      g.inner y u v = h.inner (e y) (mfderiv (𝓡 3) (𝓡 3) e y u)
        (mfderiv (𝓡 3) (𝓡 3) e y v)) (x : M) :
    (∀ y ∈ connectedComponent x, ∀ u v : Qb (𝓡 3) y,
      aO.afl g y u v →
        0 < D.oH y u v) ↔
    (∀ y ∈ connectedComponent (e x), ∀ u v : Qb (𝓡 3) y,
      aO.afl h y u v →
        0 < D'.oH y u v) := by
  have hpoint (y : M) := fWZ D D'
    isOpen_univ e.contMDiff.contMDiffOn (fun z _ => d7 z) (mem_univ y)
  constructor
  · intro hpos y hy
    have hpre : e.symm y ∈ connectedComponent x := by
      simpa only [e.symm_apply_apply] using
        e.symm.continuous.image_connectedComponent_subset (e x) (mem_image_of_mem e.symm hy)
    have h := (hpoint (e.symm y)).mp (hpos _ hpre)
    exact e.apply_symm_apply y ▸ h
  · intro hpos y hy
    exact (hpoint y).mpr (hpos _
      (e.continuous.image_connectedComponent_subset x (mem_image_of_mem e hy)))
end PoincareMT.Proofs.wI
end
section
universe u
namespace PoincareMT
theorem bTO.yjl
    {g₀ : k5} (P : bTO.{u} g₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Ico 0 P.agW.flow.base.lifetime,
      ∀ x : cZ,
        c / (1 - t) ≤ (P.agW.flow.connection t).aF x := by
  obtain ⟨U⟩ := P.eba
  exact U.clO
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.wI
theorem fmO
    {F : kW.{u}} {C : l5.{u}}
    {origin scale c d : ℝ} {U : Set C.carrier}
    (e : rJ F C origin scale (Icc c 0) U)
    (hU : IsOpen U) (hc : c ≤ 0) (hdc : d < c)
    (hJ : Icc (origin + d / scale) (origin + c / scale) ⊆ F.vO)
    (hfree : Disjoint F.lG (Ioc (origin + d / scale) (origin + c / scale))) :
    ∃ E : rJ F C origin scale (Icc d 0) U,
      ∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc d 0) x,
        E.forward s hs' x = e.forward s hs x := by
  classical
  have lB : StrictMono (fun s : ℝ => origin + s / scale) := by
    intro s t hst
    simpa only [add_comm] using
      add_lt_add_left ((div_lt_div_iff_of_pos_right e.iO).mpr hst) origin
  let S := F.am3 _ _ (lB hdc) hJ hfree
  let endpoint : Icc (origin + d / scale) (origin + c / scale) :=
    ⟨origin + c / scale, ⟨(lB hdc).le, le_rfl⟩⟩
  let bridge := (rH.aWD e hU c ⟨le_rfl, hc⟩).trans
    (S.identify endpoint).symm.toPartialDiffeomorph
  have bix : bridge.source = U := by
    change U ∩ (e.forward c ⟨le_rfl, hc⟩) ⁻¹' univ = U
    simp only [preimage_univ, inter_univ]
  have pZA (x : C.carrier) :
      S.identify endpoint (bridge x) = e.forward c ⟨le_rfl, hc⟩ x :=
    (S.identify endpoint).apply_symm_apply _
  have b6V (s : ℝ) (hds : d ≤ s) (hsc : s ≤ c) :
      origin + s / scale ∈ Icc (origin + d / scale) (origin + c / scale) :=
    ⟨lB.monotone hds, lB.monotone hsc⟩
  let chart (s : ℝ) (hs : s ∈ Icc d 0) :
      Qr (𝓡 3) (𝓡 3) C.carrier
        (F.slice (origin + s / scale)).carrier ∞ :=
    if hcs : c ≤ s then rH.aWD e hU s ⟨hcs, hs.2⟩
    else bridge.trans (S.identify
      ⟨origin + s / scale, b6V s hs.1 (lt_of_not_ge hcs).le⟩).toPartialDiffeomorph
  have hsource (s : ℝ) (hs : s ∈ Icc d 0) : (chart s hs).source = U := by
    dsimp only [chart]
    split_ifs
    · rfl
    · change bridge.source ∩ bridge ⁻¹' univ = U
      simp only [preimage_univ, inter_univ, bix]
  have hold (s : ℝ) (hs : s ∈ Icc d 0) (hcs : c ≤ s) (x : C.carrier) :
      chart s hs x = e.forward s ⟨hcs, hs.2⟩ x := by
    dsimp only [chart]
    rw [dif_pos hcs]
    rfl
  have hnew (s : ℝ) (hs : s ∈ Icc d 0) (hsc : s < c) (x : C.carrier) :
      chart s hs x = S.identify
        ⟨origin + s / scale, b6V s hs.1 hsc.le⟩ (bridge x) := by
    dsimp only [chart]
    rw [dif_neg (not_le_of_gt hsc)]
    rfl
  have ivU (a b : ℝ) (hab : a < b)
      (hK : Icc a b ⊆ F.vO) (hNo : Disjoint F.lG (Ioc a b))
      (s : ℝ) (hs : s ∈ Icc d c) (t : ℝ) (ht : t ∈ Icc d c)
      (hs' : origin + s / scale ∈ Icc a b) (ht' : origin + t / scale ∈ Icc a b)
      (x : C.carrier) :
      (F.am3 a b hab hK hNo).transport
        ⟨origin + s / scale, hs'⟩ ⟨origin + t / scale, ht'⟩
        (S.identify ⟨origin + s / scale, b6V s hs.1 hs.2⟩ (bridge x)) =
          S.identify ⟨origin + t / scale, b6V t ht.1 ht.2⟩ (bridge x) := by
    rw [F.clT a b _ _ hab hK hNo (lB hdc) hJ hfree
      _ _ hs' ht' (b6V s hs.1 hs.2) (b6V t ht.1 ht.2)]
    exact congrArg (S.identify ⟨origin + t / scale, b6V t ht.1 ht.2⟩)
      ((S.identify ⟨origin + s / scale, b6V s hs.1 hs.2⟩).symm_apply_apply _)
  have mD (a b : ℝ) (hab : a < b)
      (hK : Icc a b ⊆ F.vO) (hNo : Disjoint F.lG (Ioc a b))
      (s : ℝ) (hs : s ∈ Icc d 0) (hsc : s < c)
      (t : ℝ) (ht : t ∈ Icc c 0)
      (hs' : origin + s / scale ∈ Icc a b) (ht' : origin + t / scale ∈ Icc a b)
      (x : C.carrier) (hx : x ∈ U) :
      (F.am3 a b hab hK hNo).transport
        ⟨origin + s / scale, hs'⟩ ⟨origin + t / scale, ht'⟩ (chart s hs x) =
          e.forward t ht x := by
    have hc' : origin + c / scale ∈ Icc a b :=
      ⟨hs'.1.trans (lB.monotone hsc.le), (lB.monotone ht.1).trans ht'.2⟩
    have hp := ivU a b hab hK hNo s ⟨hs.1, hsc.le⟩
      c ⟨hdc.le, le_rfl⟩ hs' hc' x
    rw [pZA] at hp
    rw [← hnew s hs hsc x] at hp
    have he := e.aNd a b hab hK hNo
      c ⟨le_rfl, hc⟩ t ht hc' ht' x hx
    rw [← hp, az4.eat] at he
    exact he
  have ae3 (s : ℝ) (hs : s ∈ Icc d 0)
      (hS : origin + s / scale ∈ F.lG) : s = d ∨ c < s := by
    by_cases hcs : c < s
    · exact Or.inr hcs
    left
    apply le_antisymm _ hs.1
    by_contra hsd
    exact Set.disjoint_left.mp hfree hS
      ⟨lB (lt_of_not_ge hsd), lB.monotone (le_of_not_gt hcs)⟩
  have pZB (s : ℝ) (hcs : c < s)
      (hS : origin + s / scale ∈ F.lG)
      [Nonempty (F.slice (origin + s / scale)).carrier]
      (t : ℝ) (ht : t ∈ Icc d 0) (htc : t < c)
      (ht' : origin + t / scale ∈ Ico
        (F.event (origin + s / scale) hS).kQ (origin + s / scale)) (x : C.carrier) :
      ((F.event (origin + s / scale) hS).abr
        ⟨origin + t / scale, ht'⟩).symm (chart t ht x) =
      ((F.event (origin + s / scale) hS).abr
        ⟨origin + c / scale, ⟨ht'.1.trans (lB.monotone htc.le), lB hcs⟩⟩).symm
        (e.forward c ⟨le_rfl, hc⟩ x) := by
    let event := F.event (origin + s / scale) hS
    have hce : origin + c / scale ∈ Ico event.kQ (origin + s / scale) :=
      ⟨ht'.1.trans (lB.monotone htc.le), lB hcs⟩
    have h := F.cH5 _ hS _ _ (lB hdc) hJ hfree
      _ _ (b6V t ht.1 htc.le) endpoint.property ht' hce
      ((event.abr ⟨origin + t / scale, ht'⟩).symm (chart t ht x))
    rw [Diffeomorph.apply_symm_apply, hnew t ht htc x] at h
    change S.identify endpoint
      ((S.identify ⟨origin + t / scale, b6V t ht.1 htc.le⟩).symm
        (S.identify ⟨origin + t / scale, b6V t ht.1 htc.le⟩ (bridge x))) = _ at h
    rw [Diffeomorph.symm_apply_apply, pZA] at h
    rw [← hnew t ht htc x] at h
    change e.forward c ⟨le_rfl, hc⟩ x =
      event.abr ⟨origin + c / scale, hce⟩
        ((event.abr ⟨origin + t / scale, ht'⟩).symm (chart t ht x)) at h
    have hinv := congrArg (event.abr ⟨origin + c / scale, hce⟩).symm h
    simpa only [Diffeomorph.symm_apply_apply] using hinv.symm
  let E : rJ F C origin scale (Icc d 0) U := {
    iO := e.iO
    aJd := ordConnected_Icc
    afN := by
      rintro _ ⟨s, hs, rfl⟩
      by_cases hcs : c ≤ s
      · exact e.afN (mem_image_of_mem _ ⟨hcs, hs.2⟩)
      · exact hJ (b6V s hs.1 (lt_of_not_ge hcs).le)
    forward := fun s hs => chart s hs
    inverse := fun s hs => (chart s hs).symm
    aa6 := by
      intro s hs
      simpa only [hsource] using (chart s hs).contMDiffOn
    yF := by
      intro s hs
      have himage : chart s hs '' U = (chart s hs).target := by
        rw [← hsource s hs]
        exact (chart s hs).toPartialEquiv.image_source_eq_target
      rw [himage]
      exact (chart s hs).contMDiffOn_invFun
    tA := by
      intro s hs x hx
      exact (chart s hs).left_inv (hsource s hs ▸ hx)
    z7 := by
      intro s hs y hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact (chart s hs).right_inv ((chart s hs).map_source (hsource s hs ▸ hx))
    aNd := by
      intro a b hab hK hNo s hs t ht hs' ht' x hx
      by_cases hcs : c ≤ s
      · by_cases hct : c ≤ t
        · rw [hold s hs hcs x, hold t ht hct x]
          exact e.aNd a b hab hK hNo
            s ⟨hcs, hs.2⟩ t ⟨hct, ht.2⟩ hs' ht' x hx
        · rw [hold s hs hcs x]
          have h := mD a b hab hK hNo t ht (lt_of_not_ge hct)
            s ⟨hcs, hs.2⟩ ht' hs' x hx
          have hi := congrArg ((F.am3 a b hab hK hNo).transport
            ⟨origin + s / scale, hs'⟩ ⟨origin + t / scale, ht'⟩) h
          simpa only [az4.eat, az4.iqj]
            using hi.symm
      · by_cases hct : c ≤ t
        · rw [hold t ht hct x]
          exact mD a b hab hK hNo s hs (lt_of_not_ge hcs)
            t ⟨hct, ht.2⟩ hs' ht' x hx
        · rw [hnew s hs (lt_of_not_ge hcs) x, hnew t ht (lt_of_not_ge hct) x]
          exact ivU a b hab hK hNo s ⟨hs.1, (lt_of_not_ge hcs).le⟩
            t ⟨ht.1, (lt_of_not_ge hct).le⟩ hs' ht' x
    bcA := by
      intro s hs hS _ aXo
      rcases ae3 s hs hS with hsd | hcs
      · obtain ⟨t, ht, hts⟩ := aXo
        exact (not_lt_of_ge ht.1 (hsd ▸ hts)).elim
      · rintro _ ⟨x, hx, rfl⟩
        rw [hold s hs hcs.le x]
        exact e.bcA s ⟨hcs.le, hs.2⟩ hS
          ⟨c, ⟨le_rfl, hc⟩, hcs⟩ (mem_image_of_mem _ hx)
    aVR := by
      intro s hs hS _ t ht ht' x hx
      have hts := lB.lt_iff_lt.mp ht'.2
      rcases ae3 s hs hS with hsd | hcs
      · exact (not_lt_of_ge ht.1 (hsd ▸ hts)).elim
      · by_cases hct : c ≤ t
        · rw [hold t ht hct x]
          exact e.aVR s ⟨hcs.le, hs.2⟩ hS
            t ⟨hct, ht.2⟩ ht' x hx
        · rw [pZB s hcs hS t ht (lt_of_not_ge hct) ht' x]
          exact e.aVR s ⟨hcs.le, hs.2⟩ hS
            c ⟨le_rfl, hc⟩ _ x hx
    aY5 := by
      intro s hs hS _ t ht ht' x hx
      have hts := lB.lt_iff_lt.mp ht'.2
      rcases ae3 s hs hS with hsd | hcs
      · exact (not_lt_of_ge ht.1 (hsd ▸ hts)).elim
      · rw [hold s hs hcs.le x]
        by_cases hct : c ≤ t
        · rw [hold t ht hct x]
          exact e.aY5 s ⟨hcs.le, hs.2⟩ hS
            t ⟨hct, ht.2⟩ ht' x hx
        · rw [pZB s hcs hS t ht (lt_of_not_ge hct) ht' x]
          exact e.aY5 s ⟨hcs.le, hs.2⟩ hS
            c ⟨le_rfl, hc⟩ _ x hx
  }
  exact ⟨E, fun s hs hs' x => hold s hs' hs.1 x⟩
end PoincareMT.Proofs.wI
end
section
open scoped Manifold ContDiff Topology
namespace PoincareMT.adY
noncomputable def ddl (g₀ : k5)
    (z : amy) : cZ :=
  auy g₀ z.2 • z.1.1
theorem lUt (g₀ : k5) :
    Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (ddl g₀) := by
  let : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp⟩
  have hs : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : amy => auy g₀ z.2) :=
    (gES g₀).contMDiff.comp contMDiff_snd
  have ht : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (fun z : amy => z.1.1) :=
    (contMDiff_coe_sphere (E := cZ) (n := 2)).comp contMDiff_fst
  exact hs.smul ht
theorem xhh (g₀ : k5) :
    Qw (ddl g₀) := (lUt g₀).continuous
theorem pCp (g₀ : k5) (theta : aZ) :
    ddl g₀ (theta, 0) = 0 := by
  simp [ddl, gET]
theorem lUu (g₀ : k5)
    (z : amy) (hs : 0 ≤ z.2) :
    ‖ddl g₀ z‖ = auy g₀ z.2 := by
  have hnorm : ‖z.1.1‖ = 1 := by simp
  have hr : 0 ≤ auy g₀ z.2 := by
    simpa only [gET] using
      (fmG g₀).monotone hs
  simp [ddl, norm_smul, hnorm, abs_of_nonneg hr]
theorem pCq (g₀ : k5)
    (z : amy) (hs : 0 ≤ z.2) :
    acJ g₀ ‖ddl g₀ z‖ = z.2 := by
  rw [lUu g₀ z hs, cS0]
noncomputable def eUF (g₀ : k5)
    (A : ℝ) (z : amy) : cZ :=
  ddl g₀ (z.1, max (A - z.2) 0)
theorem xhj (g₀ : k5) (A : ℝ) :
    Qw (eUF g₀ A) :=
  (xhh g₀).comp
    (continuous_fst.prodMk ((continuous_const.sub continuous_snd).max continuous_const))
theorem pCr (g₀ : k5) (A : ℝ)
    (z : amy) (hz : z.2 < A) :
    eUF g₀ A z = ddl g₀ (z.1, A - z.2) := by
  simp [eUF, max_eq_left (sub_pos.mpr hz).le]
theorem xhk (g₀ : k5) (A : ℝ)
    (z : amy) (hz : A ≤ z.2) :
    eUF g₀ A z = 0 := by
  simp [eUF, max_eq_right (sub_nonpos.mpr hz), pCp]
theorem xhl (g₀ : k5) (A : ℝ) :
    Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (eUF g₀ A) {z | z.2 < A} := by
  have h : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (fun z : amy => ddl g₀ (z.1, A - z.2)) :=
    (lUt g₀).comp
      (contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd))
  apply h.contMDiffOn.congr
  intro z hz
  exact pCr g₀ A z hz
theorem xhm (g₀ : k5) (A : ℝ)
    (z : amy) :
    acJ g₀ ‖eUF g₀ A z‖ = max (A - z.2) 0 :=
  pCq g₀ _ (le_max_right _ _)
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.adY
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem xgv
    (g : RiemannianMetric 3 M) (D : aO g)
    (F : M → ℝ) (hF : Qj (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (D' : aO (aHK g (fun y => Real.exp (-2 * F y))
      (be1 hF) (fun _ => Real.exp_pos _))) (x : M) :
    D'.aF x = Real.exp (2 * F x) *
      (D.aF x + 4 * D.laplacian F x -
        2 * g.inner x (D.gradient F x) (D.gradient F x)) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qb (𝓡 3) x) = 3 := by
    change Module.finrank ℝ (Qa ℝ (Fin 3)) = 3
    simp
  let b := (g.orthonormalBasis x).reindex (finCongr hdim)
  have hb (i j : Fin 3) : g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    b.inner_eq_ite i j
  have ab7 : (∑ i : Fin 3, D.k8 F x (b i) (b i)) = D.laplacian F x := by
    simp only [b, OrthonormalBasis.reindex_apply, aO.laplacian]
    exact Equiv.sum_comp (finCongr hdim).symm
      (fun i => D.k8 F x (g.orthonormalBasis x i) (g.orthonormalBasis x i))
  have oR : (∑ i : Fin 3, (mvfderiv (𝓡 3) F x (b i)) ^ 2) =
      g.inner x (D.gradient F x) (D.gradient F x) := by
    simp_rw [← D.aha F x]
    exact (b.sum_sq_inner_left (D.gradient F x)).trans
      (real_inner_self_eq_norm_sq (D.gradient F x)).symm
  have hold := lTR D x b
  have hnew : D'.aF x =
      ∑ i : Fin 3, ∑ j : Fin 3, D'.oH x (b i) (b j) := by
    let a := Real.exp (F x)
    have ha : a ≠ 0 := Real.exp_ne_zero _
    let B := b.toBasis.unitsSMul (fun _ => Units.mk0 a ha)
    have a2K (i : Fin 3) : B i = a • b i := by
      simp [B, Module.Basis.unitsSMul_apply]
    let h := aHK g (fun y => Real.exp (-2 * F y))
      (be1 hF) (fun _ => Real.exp_pos _)
    have hexp : Real.exp (-2 * F x) * a * a = 1 := by
      dsimp [a]
      rw [← Real.exp_add, ← Real.exp_add]
      rw [show -2 * F x + F x + F x = 0 by ring, Real.exp_zero]
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
      ⟨h.toRiemannianMetric⟩
    have hB : Orthonormal ℝ B := by
      apply orthonormal_iff_ite.mpr
      intro i j
      change h.inner x (B i) (B j) = _
      rw [a2K, a2K]
      change Real.exp (-2 * F x) * g.inner x (a • b i) (a • b j) = _
      simp only [map_smul, smul_apply, smul_eq_mul, hb]
      by_cases hij : i = j
      · simp only [if_pos hij, mul_one]
        nlinarith only [hexp]
      · simp [hij]
    let c := B.toOrthonormalBasis hB
    have hc (i : Fin 3) : c i = a • b i := by
      rw [show c i = B i from congrFun (Module.Basis.coe_toOrthonormalBasis B hB) i]
      exact a2K i
    rw [lTR D' x c]
    simp only [hc, eu2 D' x _ _ ha ha]
  have hsec (i j : Fin 3) (hij : i ≠ j) :
      D'.oH x (b i) (b j) = Real.exp (2 * F x) *
        (D.oH x (b i) (b j) +
          D.k8 F x (b i) (b i) + D.k8 F x (b j) (b j) +
          (mvfderiv (𝓡 3) F x (b i)) ^ 2 + (mvfderiv (𝓡 3) F x (b j)) ^ 2 -
          g.inner x (D.gradient F x) (D.gradient F x)) :=
    gm2 g D F hF D' x (b i) (b j)
      (b.inner_eq_one i) (b.inner_eq_one j) (b.inner_eq_zero hij)
  rw [hnew, hold]
  simp only [Fin.sum_univ_three, lTS] at ab7 oR ⊢
  rw [hsec 0 1 (by decide), hsec 0 2 (by decide), hsec 1 0 (by decide),
    hsec 1 2 (by decide), hsec 2 0 (by decide), hsec 2 1 (by decide)]
  linear_combination (4 * Real.exp (2 * F x)) * ab7 +
    (4 * Real.exp (2 * F x)) * oR
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
open Filter Set Topology
namespace PoincareMT.adY
private noncomputable def bXQ (g₀ : k5) (r : ℝ) : ℝ :=
  (ai8 g₀ r - anU g₀ r) / r ^ 2
private noncomputable def dUA (g₀ : k5) (r : ℝ) : ℝ :=
  deriv (anU g₀) r / (2 * r)
private noncomputable def fmI (g₀ : k5) (r : ℝ) : ℝ :=
  deriv (bXQ g₀) r / (2 * r)
private noncomputable def fWO (g₀ : k5) (r : ℝ) : ℝ :=
  dUA g₀ r / anU g₀ r
private noncomputable def gG0 (g₀ : k5) (r : ℝ) : ℝ :=
  (bXQ g₀ r - dUA g₀ r) / ai8 g₀ r
private noncomputable def jSx (g₀ : k5) (r : ℝ) : ℝ :=
  (fmI g₀ r - 2 * fWO g₀ r * bXQ g₀ r) / ai8 g₀ r
private noncomputable def dEQ (g₀ : k5)
    (x v w : cZ) : cZ :=
  fWO g₀ ‖x‖ • (inner ℝ x v • w + inner ℝ x w • v) +
    (gG0 g₀ ‖x‖ * inner ℝ v w + jSx g₀ ‖x‖ * inner ℝ x v * inner ℝ x w) • x
private noncomputable def dUB (v w : cZ) : ℝ :=
  inner ℝ v v * inner ℝ w w - (inner ℝ v w) ^ 2
private noncomputable def cu0 (x v w : cZ) : ℝ :=
  (inner ℝ x v) ^ 2 * inner ℝ w w + (inner ℝ x w) ^ 2 * inner ℝ v v -
    2 * inner ℝ x v * inner ℝ x w * inner ℝ v w
private noncomputable def ddn (g₀ : k5) (r : ℝ) : ℝ :=
  bXQ g₀ r - 2 * dUA g₀ r -
    ai8 g₀ r * r ^ 2 * (gG0 g₀ r) ^ 2
private noncomputable def dUC (g₀ : k5) (r : ℝ) : ℝ :=
  fmI g₀ r - deriv (dUA g₀) r / r +
    anU g₀ r * (fWO g₀ r) ^ 2 -
      ai8 g₀ r * gG0 g₀ r *
        (2 * fWO g₀ r + r ^ 2 * jSx g₀ r)
private theorem pCQ (g₀ : k5) {r : ℝ} (hr : r ≠ 0) :
    Qn ℝ ∞ (bXQ g₀) r :=
  ((b2l g₀).contDiffAt.sub
    (ddm g₀).contDiffAt).div
      (contDiffAt_id.pow 2) (pow_ne_zero 2 hr)
private theorem xhZ (g₀ : k5) {r : ℝ} (hr : r ≠ 0) :
    Qn ℝ ∞ (dUA g₀) r :=
  ((contDiff_infty_iff_deriv.mp (ddm g₀)).2.contDiffAt).div
    (contDiffAt_const.mul contDiffAt_id) (mul_ne_zero (by norm_num) hr)
private theorem xh0 (g₀ : k5) {r : ℝ} (hr : r ≠ 0) :
    Qn ℝ ∞ (fmI g₀) r :=
  ((pCQ g₀ hr).derivWithin (m := ∞) (by simp)).div
    (contDiffAt_const.mul contDiffAt_id) (mul_ne_zero (by norm_num) hr)
private theorem fmJ (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w : cZ) :
    g₀.metric.inner x v w = anU g₀ ‖x‖ * inner ℝ v w +
      bXQ g₀ ‖x‖ * inner ℝ x v * inner ℝ x w := by
  rw [iuF g₀ x hx]
  simp only [real_inner_smul_left]
  dsimp only [bXQ]
  ring
private theorem xh1 (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v : cZ) :
    g₀.metric.inner x x v = ai8 g₀ ‖x‖ * inner ℝ x v := by
  rw [fmJ g₀ hx, real_inner_self_eq_norm_sq]
  dsimp only [bXQ]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring
private theorem lUG (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w z : cZ) :
    g₀.metric.inner x (g₀.connection.connection (fun _ => w) x v) z =
      dUA g₀ ‖x‖ * (inner ℝ x v * inner ℝ w z + inner ℝ x w * inner ℝ v z) +
      (bXQ g₀ ‖x‖ - dUA g₀ ‖x‖) * inner ℝ v w * inner ℝ x z +
      fmI g₀ ‖x‖ * inner ℝ x v * inner ℝ x w * inner ℝ x z :=
  gGZ g₀ hx v w z
private theorem jSy (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w : cZ) :
    g₀.connection.connection (fun _ => w) x v = dEQ g₀ x v w := by
  have hp (z : cZ) :
      g₀.metric.inner x (g₀.connection.connection (fun _ => w) x v) z =
        g₀.metric.inner x (dEQ g₀ x v w) z := by
    rw [lUG g₀ hx]
    let G : cZ →L[ℝ] cZ →L[ℝ] ℝ := g₀.metric.inner x
    change _ = G (dEQ g₀ x v w) z
    simp only [dEQ, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [show G w z = _ from fmJ g₀ hx w z,
      show G v z = _ from fmJ g₀ hx v z,
      show G x z = _ from xh1 g₀ hx z]
    dsimp only [fWO, gG0, jSx]
    field_simp [(az8 g₀ ‖x‖).ne',
      (brm g₀ ‖x‖).ne']
    ring
  let u : cZ := g₀.connection.connection (fun _ => w) x v
  change u = dEQ g₀ x v w
  by_contra hne
  have hpos := g₀.metric.pos x _ (sub_ne_zero.mpr hne)
  let G : cZ →L[ℝ] cZ →L[ℝ] ℝ := g₀.metric.inner x
  have hz : G u (u - dEQ g₀ x v w) =
      G (dEQ g₀ x v w) (u - dEQ g₀ x v w) := hp _
  have hzero : g₀.metric.inner x
      (u - dEQ g₀ x v w) (u - dEQ g₀ x v w) = 0 := by
    change G (u - dEQ g₀ x v w) (u - dEQ g₀ x v w) = 0
    rw [map_sub G, sub_apply, hz, sub_self]
  exact hpos.ne' hzero
private theorem pCR (x v w : cZ) :
    fderiv ℝ (fun y : cZ => inner ℝ y w) x v = inner ℝ v w := by
  change fderiv ℝ ((innerSL ℝ).flip w) x v = _
  rw [ContinuousLinearMap.fderiv]
  rfl
private theorem pCS {f : ℝ → ℝ} {x : cZ}
    (hf : Qg ℝ f ‖x‖) (hx : x ≠ 0) (v z : cZ) :
    fderiv ℝ (fun y : cZ => f ‖y‖ * inner ℝ y v) x z =
      deriv f ‖x‖ * (inner ℝ x z / ‖x‖) * inner ℝ x v +
        f ‖x‖ * inner ℝ z v := by
  erw [fderiv_fun_mul (hf.comp x ((differentiableAt_id (𝕜 := ℝ)).norm ℝ hx))
    (differentiableAt_id.inner ℝ (differentiableAt_const v))]
  simp only [Function.comp_def, id_eq]
  simp only [add_apply, smul_apply, smul_eq_mul,
    jSw hf hx, pCR]
  ring
private theorem xh2 {f : ℝ → ℝ} {x : cZ}
    (hf : Qg ℝ f ‖x‖) (hx : x ≠ 0) (v w z : cZ) :
    fderiv ℝ (fun y : cZ =>
      f ‖y‖ * (inner ℝ y w) ^ 2 * inner ℝ y v) x z =
      deriv f ‖x‖ * (inner ℝ x z / ‖x‖) * (inner ℝ x w) ^ 2 * inner ℝ x v +
        2 * f ‖x‖ * inner ℝ x w * inner ℝ z w * inner ℝ x v +
          f ‖x‖ * (inner ℝ x w) ^ 2 * inner ℝ z v := by
  have hv : Qg ℝ (fun y : cZ => inner ℝ y v) x :=
    differentiableAt_id.inner ℝ (differentiableAt_const v)
  have hw : Qg ℝ (fun y : cZ => inner ℝ y w) x :=
    differentiableAt_id.inner ℝ (differentiableAt_const w)
  have hf' := hf.comp x ((differentiableAt_id (𝕜 := ℝ)).norm ℝ hx)
  erw [fderiv_fun_mul (hf'.mul (hw.pow 2)) hv,
    fderiv_fun_mul hf' (hw.pow 2), fderiv_fun_pow 2 hw]
  simp only [Function.comp_def, Pi.mul_def, Pi.pow_def]
  simp only [add_apply, smul_apply, smul_eq_mul,
    jSw hf hx, pCR, Nat.reduceSub, pow_one]
  ring
private theorem pCT {f g h : ℝ → ℝ} {x : cZ}
    (hf : Qg ℝ f ‖x‖) (hg : Qg ℝ g ‖x‖)
    (hh : Qg ℝ h ‖x‖) (hx : x ≠ 0)
    (A B : ℝ) (v w z : cZ) :
    fderiv ℝ (fun y : cZ => A * (f ‖y‖ * inner ℝ y v) +
      B * (g ‖y‖ * inner ℝ y w) + h ‖y‖ * (inner ℝ y v) ^ 2 * inner ℝ y w) x z =
      A * (deriv f ‖x‖ * (inner ℝ x z / ‖x‖) * inner ℝ x v + f ‖x‖ * inner ℝ z v) +
      B * (deriv g ‖x‖ * (inner ℝ x z / ‖x‖) * inner ℝ x w + g ‖x‖ * inner ℝ z w) +
      (deriv h ‖x‖ * (inner ℝ x z / ‖x‖) * (inner ℝ x v) ^ 2 * inner ℝ x w +
        2 * h ‖x‖ * inner ℝ x v * inner ℝ z v * inner ℝ x w +
          h ‖x‖ * (inner ℝ x v) ^ 2 * inner ℝ z w) := by
  have hn := (differentiableAt_id (𝕜 := ℝ) (x := x)).norm ℝ hx
  have hv : Qg ℝ (fun y : cZ => inner ℝ y v) x :=
    differentiableAt_id.inner ℝ (differentiableAt_const v)
  have hw : Qg ℝ (fun y : cZ => inner ℝ y w) x :=
    differentiableAt_id.inner ℝ (differentiableAt_const w)
  have hf' := (hf.comp x hn).mul hv
  have hg' := (hg.comp x hn).mul hw
  have hh' := ((hh.comp x hn).mul (hv.pow 2)).mul hw
  erw [fderiv_fun_add ((hf'.const_mul A).add (hg'.const_mul B)) hh',
    fderiv_fun_add (hf'.const_mul A) (hg'.const_mul B),
    fderiv_const_mul hf' A, fderiv_const_mul hg' B]
  simp only [Function.comp_def, Pi.mul_def, Pi.pow_def]
  simp only [add_apply, smul_apply, smul_eq_mul,
    pCS hf hx, pCS hg hx, xh2 hh hx]
private theorem xh3 (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w : cZ) :
    fderiv ℝ (fun y => g₀.metric.inner y
      (g₀.connection.connection (fun _ => w) y w) v) x v -
    fderiv ℝ (fun y => g₀.metric.inner y
      (g₀.connection.connection (fun _ => w) y v) v) x w =
      (bXQ g₀ ‖x‖ - 2 * dUA g₀ ‖x‖) * dUB v w +
        (fmI g₀ ‖x‖ - deriv (dUA g₀) ‖x‖ / ‖x‖) * cu0 x v w := by
  have hwv : inner ℝ w v = inner ℝ v w := real_inner_comm v w
  have hS : (fun y => g₀.metric.inner y
      (g₀.connection.connection (fun _ => w) y w) v) =ᶠ[𝓝 x]
      (fun y => (2 * inner ℝ v w) * (dUA g₀ ‖y‖ * inner ℝ y w) +
        inner ℝ w w * ((bXQ g₀ ‖y‖ - dUA g₀ ‖y‖) * inner ℝ y v) +
          fmI g₀ ‖y‖ * (inner ℝ y w) ^ 2 * inner ℝ y v) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [lUG g₀ hy, hwv]
    ring
  have hT : (fun y => g₀.metric.inner y
      (g₀.connection.connection (fun _ => w) y v) v) =ᶠ[𝓝 x]
      (fun y => inner ℝ v w * (bXQ g₀ ‖y‖ * inner ℝ y v) +
        inner ℝ v v * (dUA g₀ ‖y‖ * inner ℝ y w) +
          fmI g₀ ‖y‖ * (inner ℝ y v) ^ 2 * inner ℝ y w) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [lUG g₀ hy, hwv]
    ring
  have hE := (pCQ g₀ (norm_ne_zero_iff.mpr hx)).differentiableAt (by simp)
  have hd := (xhZ g₀ (norm_ne_zero_iff.mpr hx)).differentiableAt (by simp)
  have he := (xh0 g₀ (norm_ne_zero_iff.mpr hx)).differentiableAt (by simp)
  rw [hS.fderiv_eq, hT.fderiv_eq]
  erw [pCT hd (hE.sub hd) he hx,
    pCT hE hd he hx]
  rw [deriv_sub hE hd, hwv]
  dsimp only [fmI, dUB, cu0, Pi.sub_apply]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring
private theorem xh4 (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w : cZ) :
    -g₀.metric.inner x (g₀.connection.connection (fun _ => w) x w)
        (g₀.connection.connection (fun _ => v) x v) +
      g₀.metric.inner x (g₀.connection.connection (fun _ => w) x v)
        (g₀.connection.connection (fun _ => v) x w) =
      -(ai8 g₀ ‖x‖ * ‖x‖ ^ 2 * (gG0 g₀ ‖x‖) ^ 2) *
        dUB v w +
      (anU g₀ ‖x‖ * (fWO g₀ ‖x‖) ^ 2 -
        ai8 g₀ ‖x‖ * gG0 g₀ ‖x‖ *
          (2 * fWO g₀ ‖x‖ + ‖x‖ ^ 2 * jSx g₀ ‖x‖)) *
        cu0 x v w := by
  rw [jSy g₀ hx, jSy g₀ hx,
    jSy g₀ hx, jSy g₀ hx,
    fmJ g₀ hx, fmJ g₀ hx]
  have ha : ai8 g₀ ‖x‖ =
      anU g₀ ‖x‖ + bXQ g₀ ‖x‖ * ‖x‖ ^ 2 := by
    dsimp only [bXQ]
    field_simp [norm_ne_zero_iff.mpr hx]
    ring
  have hxx : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  have hvx : inner ℝ v x = inner ℝ x v := real_inner_comm x v
  have hwx : inner ℝ w x = inner ℝ x w := real_inner_comm x w
  have hwv : inner ℝ w v = inner ℝ v w := real_inner_comm v w
  dsimp only [dEQ, dUB, cu0]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hxx, hvx, hwx, hwv]
  rw [ha]
  ring
private theorem pCU (v : cZ) :
    Qj (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞
      (fun x : cZ => (⟨x, v⟩ : TangentBundle (𝓡 3) cZ)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
private theorem xh5 (v w : cZ) :
    VectorField.mlieBracket (𝓡 3) (fun _ : cZ => v)
      (fun _ : cZ => w) = 0 := by
  unfold VectorField.mlieBracket
  erw [VectorField.mlieBracketWithin_eq_lieBracketWithin,
    VectorField.lieBracketWithin_univ]
  simp [VectorField.lieBracket]
  rfl
private theorem lUH (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w : cZ) :
    g₀.connection.jW x v w v w =
      ddn g₀ ‖x‖ * dUB v w +
        dUC g₀ ‖x‖ * cu0 x v w := by
  let X := fun _ : cZ => v
  let Y := fun _ : cZ => w
  let W := fun y => g₀.connection.connection Y y w
  let V := fun y => g₀.connection.connection Y y v
  have hX := pCU v
  have hY := pCU w
  have hW := g₀.connection.cGl isOpen_univ Y Y
    hY.contMDiffOn hY.contMDiffOn
  have hV := g₀.connection.cGl isOpen_univ X Y
    hX.contMDiffOn hY.contMDiffOn
  have hDW := g₀.connection.cYa X W X
    ((hW.contMDiffAt (x := x) (by simp)).mdifferentiableAt (by simp))
    ((hX x).mdifferentiableAt (by simp))
  have hDV := g₀.connection.cYa Y V X
    ((hV.contMDiffAt (x := x) (by simp)).mdifferentiableAt (by simp))
    ((hX x).mdifferentiableAt (by simp))
  simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    NormedSpace.fromTangentSpace] at hDW hDV
  change fderiv ℝ (fun y => g₀.metric.inner y (W y) v) x v =
    g₀.metric.inner x (g₀.connection.connection W x v) v +
      g₀.metric.inner x (W x) (g₀.connection.connection X x v) at hDW
  change fderiv ℝ (fun y => g₀.metric.inner y (V y) v) x w =
    g₀.metric.inner x (g₀.connection.connection V x w) v +
      g₀.metric.inner x (V x) (g₀.connection.connection X x w) at hDV
  have hdiff := xh3 g₀ hx v w
  have bn1 := xh4 g₀ hx v w
  unfold aO.jW
  rw [← aaH.bOc g₀.connection isOpen_univ
    hX.contMDiffOn hY.contMDiffOn hY.contMDiffOn (mem_univ x)]
  change g₀.metric.inner x (g₀.connection.connection W x v -
    g₀.connection.connection V x w -
    g₀.connection.connection Y x (VectorField.mlieBracket (𝓡 3) X Y x)) v = _
  rw [show VectorField.mlieBracket (𝓡 3) X Y x = 0 by
    exact congrFun (xh5 v w) x, map_zero, sub_zero]
  simp only [map_sub, sub_apply]
  dsimp only [ddn, dUC]
  change fderiv ℝ (fun y => g₀.metric.inner y (W y) v) x v -
    fderiv ℝ (fun y => g₀.metric.inner y (V y) v) x w = _ at hdiff
  change -g₀.metric.inner x (W x) (g₀.connection.connection X x v) +
    g₀.metric.inner x (V x) (g₀.connection.connection X x w) = _ at bn1
  nlinarith only [hDW, hDV, hdiff, bn1]
private theorem lUI (i j : Fin 3) :
    inner ℝ (ahs i) (ahs j) = if i = j then 1 else 0 := by
  simp [ahs, EuclideanSpace.inner_single_left]
private theorem lUJ {r : ℝ} (hr : 0 < r) : ‖at7 r‖ = r := by
  rw [cTj]
  simp [ahs, norm_smul, abs_of_pos hr]
private theorem pCV {r : ℝ} (hr : 0 < r) : at7 r ≠ 0 := by
  exact norm_ne_zero_iff.mp ((lUJ hr).trans_ne hr.ne')
private theorem pCW (r : ℝ) (i : Fin 3) :
    inner ℝ (at7 r) (ahs i) = r * (if 0 = i then 1 else 0) := by
  rw [cTj, real_inner_smul_left, lUI]
private theorem xh6 (g₀ : k5) {r : ℝ}
    (hr : 0 < r) :
    ddn g₀ r = (anU g₀ r) ^ 2 *
      g₀.connection.oH (at7 r) (ahs 1) (ahs 2) := by
  have hnum := lUH g₀ (pCV hr)
    (ahs 1) (ahs 2)
  have iuK : g₀.connection.jW (at7 r)
      (ahs 1) (ahs 2) (ahs 1) (ahs 2) =
      ddn g₀ r := by
    simp only [dUB, cu0, pCW, lUI,
      lUJ hr] at hnum
    norm_num [Fin.ext_iff] at hnum
    exact hnum
  have hc : anU g₀ r ≠ 0 :=
    (brm g₀ r).ne'
  unfold aO.oH
  rw [iuK, jSu, ← jSt]
  change ddn g₀ r = (anU g₀ r) ^ 2 *
    (ddn g₀ r /
      (anU g₀ r * anU g₀ r - 0 ^ 2))
  field_simp [hc]
  ring
private theorem xh7 (g₀ : k5) {r : ℝ}
    (hr : 0 < r) :
    ddn g₀ r + r ^ 2 * dUC g₀ r =
      ai8 g₀ r * anU g₀ r *
        g₀.connection.oH (at7 r) (ahs 0) (ahs 1) := by
  have hnum := lUH g₀ (pCV hr)
    (ahs 0) (ahs 1)
  have iuK : g₀.connection.jW (at7 r)
      (ahs 0) (ahs 1) (ahs 0) (ahs 1) =
      ddn g₀ r + r ^ 2 * dUC g₀ r := by
    simp only [dUB, cu0, pCW, lUI,
      lUJ hr] at hnum
    norm_num at hnum
    simpa only [mul_comm] using hnum
  have ha : ai8 g₀ r ≠ 0 :=
    (az8 g₀ r).ne'
  have hc : anU g₀ r ≠ 0 :=
    (brm g₀ r).ne'
  unfold aO.oH
  rw [iuK, gG1]
  change ddn g₀ r + r ^ 2 * dUC g₀ r =
    ai8 g₀ r * anU g₀ r *
      ((ddn g₀ r + r ^ 2 * dUC g₀ r) /
        (ai8 g₀ r * anU g₀ r - 0 ^ 2))
  field_simp [ha, hc]
  ring
private theorem pCX (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w : cZ)
    (hvv : g₀.metric.inner x v v = 1) (hww : g₀.metric.inner x w w = 1)
    (hvw : g₀.metric.inner x v w = 0) :
    let c := anU g₀ ‖x‖
    let e := bXQ g₀ ‖x‖
    c * inner ℝ v v + e * (inner ℝ x v) ^ 2 = 1 ∧
      c * inner ℝ w w + e * (inner ℝ x w) ^ 2 = 1 ∧
      c * inner ℝ v w + e * inner ℝ x v * inner ℝ x w = 0 := by
  dsimp only
  constructor
  · rw [fmJ g₀ hx] at hvv
    nlinarith only [hvv]
  constructor
  · rw [fmJ g₀ hx] at hww
    nlinarith only [hww]
  · rw [← fmJ g₀ hx]
    exact hvw
private theorem pCY (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w : cZ)
    (hvv : g₀.metric.inner x v v = 1) (hww : g₀.metric.inner x w w = 1)
    (hvw : g₀.metric.inner x v w = 0) :
    anU g₀ ‖x‖ * cu0 x v w =
      (inner ℝ x v) ^ 2 + (inner ℝ x w) ^ 2 := by
  have he := pCX g₀ hx v w hvv hww hvw
  dsimp only at he
  dsimp only [cu0]
  linear_combination
    (inner ℝ x v) ^ 2 * he.2.1 +
      (inner ℝ x w) ^ 2 * he.1 -
      2 * inner ℝ x v * inner ℝ x w * he.2.2
private theorem xh8 (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w : cZ)
    (hvv : g₀.metric.inner x v v = 1) (hww : g₀.metric.inner x w w = 1)
    (hvw : g₀.metric.inner x v w = 0) :
    (anU g₀ ‖x‖) ^ 2 * dUB v w +
      anU g₀ ‖x‖ * bXQ g₀ ‖x‖ *
        cu0 x v w = 1 := by
  have he := pCX g₀ hx v w hvv hww hvw
  have hw := pCY g₀ hx v w hvv hww hvw
  dsimp only at he
  have hvv' := eq_sub_of_add_eq he.1
  have hww' := eq_sub_of_add_eq he.2.1
  have hvw' : anU g₀ ‖x‖ * inner ℝ v w =
      -bXQ g₀ ‖x‖ * inner ℝ x v * inner ℝ x w := by
    nlinarith only [he.2.2]
  dsimp only [dUB]
  calc
    (anU g₀ ‖x‖) ^ 2 *
          (inner ℝ v v * inner ℝ w w - (inner ℝ v w) ^ 2) +
        anU g₀ ‖x‖ * bXQ g₀ ‖x‖ *
          cu0 x v w =
      (anU g₀ ‖x‖ * inner ℝ v v) *
          (anU g₀ ‖x‖ * inner ℝ w w) -
        (anU g₀ ‖x‖ * inner ℝ v w) ^ 2 +
        bXQ g₀ ‖x‖ *
          (anU g₀ ‖x‖ * cu0 x v w) := by ring
    _ = (1 - bXQ g₀ ‖x‖ * (inner ℝ x v) ^ 2) *
          (1 - bXQ g₀ ‖x‖ * (inner ℝ x w) ^ 2) -
        (-bXQ g₀ ‖x‖ * inner ℝ x v * inner ℝ x w) ^ 2 +
        bXQ g₀ ‖x‖ *
          ((inner ℝ x v) ^ 2 + (inner ℝ x w) ^ 2) := by
      rw [hvv', hww', hvw', hw]
    _ = 1 := by ring
private theorem xh9 (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w : cZ)
    (hvv : g₀.metric.inner x v v = 1) (hww : g₀.metric.inner x w w = 1)
    (hvw : g₀.metric.inner x v w = 0) :
    (mvfderiv (𝓡 3) (fun y : cZ =>
      acJ g₀ ‖y‖) x v) ^ 2 +
      (mvfderiv (𝓡 3) (fun y : cZ =>
        acJ g₀ ‖y‖) x w) ^ 2 =
      ai8 g₀ ‖x‖ * anU g₀ ‖x‖ *
        cu0 x v w / ‖x‖ ^ 2 := by
  rw [fmH g₀ hx,
    fmH g₀ hx]
  have hs : (aEe g₀ ‖x‖) ^ 2 = ai8 g₀ ‖x‖ := by
    exact Real.sq_sqrt (az8 g₀ ‖x‖).le
  have hc := pCY g₀ hx v w hvv hww hvw
  simp only [mul_pow, div_pow, hs]
  calc
    ai8 g₀ ‖x‖ / ‖x‖ ^ 2 * (inner ℝ x v) ^ 2 +
        ai8 g₀ ‖x‖ / ‖x‖ ^ 2 * (inner ℝ x w) ^ 2 =
      ai8 g₀ ‖x‖ / ‖x‖ ^ 2 *
        ((inner ℝ x v) ^ 2 + (inner ℝ x w) ^ 2) := by ring
    _ = _ := by rw [← hc]; ring
theorem xia (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w : cZ)
    (hvv : g₀.metric.inner x v v = 1) (hww : g₀.metric.inner x w w = 1)
    (hvw : g₀.metric.inner x v w = 0) :
    let b := (mvfderiv (𝓡 3) (fun y : cZ =>
      acJ g₀ ‖y‖) x v) ^ 2 +
      (mvfderiv (𝓡 3) (fun y : cZ =>
        acJ g₀ ‖y‖) x w) ^ 2
    g₀.connection.oH x v w =
      b * g₀.connection.oH (at7 ‖x‖)
          (ahs 0) (ahs 1) +
        (1 - b) * g₀.connection.oH (at7 ‖x‖)
          (ahs 1) (ahs 2) := by
  dsimp only
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr0 : ‖x‖ ≠ 0 := hr.ne'
  have hc : anU g₀ ‖x‖ ≠ 0 :=
    (brm g₀ ‖x‖).ne'
  have hden : g₀.metric.inner x v v * g₀.metric.inner x w w -
      (g₀.metric.inner x v w) ^ 2 = 1 := by
    rw [hvv, hww, hvw]
    norm_num
  have hnum := lUH g₀ hx v w
  have hg := xh8 g₀ hx v w hvv hww hvw
  have hb := xh9 g₀ hx v w hvv hww hvw
  have hA := xh6 g₀ hr
  have hAB := xh7 g₀ hr
  have hB : dUC g₀ ‖x‖ =
      (ai8 g₀ ‖x‖ * anU g₀ ‖x‖ *
          g₀.connection.oH (at7 ‖x‖)
            (ahs 0) (ahs 1) -
        (anU g₀ ‖x‖) ^ 2 *
          g₀.connection.oH (at7 ‖x‖)
            (ahs 1) (ahs 2)) / ‖x‖ ^ 2 := by
    calc
      dUC g₀ ‖x‖ =
          ((ddn g₀ ‖x‖ + ‖x‖ ^ 2 *
              dUC g₀ ‖x‖) - ddn g₀ ‖x‖) /
            ‖x‖ ^ 2 := by
              field_simp [hr0]
              ring
      _ = (ai8 g₀ ‖x‖ * anU g₀ ‖x‖ *
          g₀.connection.oH (at7 ‖x‖)
            (ahs 0) (ahs 1) -
        (anU g₀ ‖x‖) ^ 2 *
          g₀.connection.oH (at7 ‖x‖)
            (ahs 1) (ahs 2)) / ‖x‖ ^ 2 := by
              rw [hAB, hA]
  have hGc : (anU g₀ ‖x‖) ^ 2 * dUB v w =
      1 - anU g₀ ‖x‖ * bXQ g₀ ‖x‖ *
        cu0 x v w := by
    nlinarith only [hg]
  change g₀.connection.jW x v w v w /
      (g₀.metric.inner x v v * g₀.metric.inner x w w -
        (g₀.metric.inner x v w) ^ 2) = _
  rw [hden, div_one, hnum, hb]
  calc
    ddn g₀ ‖x‖ * dUB v w +
        dUC g₀ ‖x‖ * cu0 x v w =
      (ddn g₀ ‖x‖ /
        (anU g₀ ‖x‖) ^ 2) *
          ((anU g₀ ‖x‖) ^ 2 * dUB v w) +
        dUC g₀ ‖x‖ * cu0 x v w := by
          field_simp [hc]
    _ = (ddn g₀ ‖x‖ /
        (anU g₀ ‖x‖) ^ 2) *
          (1 - anU g₀ ‖x‖ *
            bXQ g₀ ‖x‖ * cu0 x v w) +
        dUC g₀ ‖x‖ * cu0 x v w := by rw [hGc]
    _ = (ai8 g₀ ‖x‖ * anU g₀ ‖x‖ *
          g₀.connection.oH (at7 ‖x‖)
            (ahs 0) (ahs 1) * cu0 x v w /
          ‖x‖ ^ 2) +
        (1 - ai8 g₀ ‖x‖ * anU g₀ ‖x‖ *
          cu0 x v w / ‖x‖ ^ 2) *
          g₀.connection.oH (at7 ‖x‖)
            (ahs 1) (ahs 2) := by
          rw [hA, hB]
          dsimp only [bXQ]
          field_simp [hr0, hc]
          ring
    _ = _ := by ring
private theorem xib (g₀ : k5)
    {r : ℝ} (hr : 0 < r) :
    (2 * anU g₀ r +
      r * deriv (anU g₀) r) /
        (2 * r * anU g₀ r * aEe g₀ r) =
      beb g₀ r / bf5 g₀ r := by
  rw [lUK, bf5]
  have hc := brm g₀ r
  have hs := Real.sq_sqrt hc.le
  have hs0 := (Real.sqrt_pos.mpr hc).ne'
  generalize Real.sqrt (anU g₀ r) = s at *
  rw [← hs]
  field_simp [hr.ne', hs0, (bDh g₀ r).ne']
theorem xic (g₀ : k5)
    (F : cZ → ℝ) (hFs : Qj (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (D' : aO (aHK g₀.metric (fun y => Real.exp (-2 * F y))
      (be1 hFs) (fun _ => Real.exp_pos _)))
    {x : cZ} (hx : x ≠ 0) {h : ℝ → ℝ} (hh : Ql ℝ ∞ h)
    (hF : F =ᶠ[𝓝 x] fun y : cZ => h (acJ g₀ ‖y‖))
    (v w : cZ)
    (hvv : g₀.metric.inner x v v = 1) (hww : g₀.metric.inner x w w = 1)
    (hvw : g₀.metric.inner x v w = 0) :
    let rho := fun y : cZ => acJ g₀ ‖y‖
    let b := (mvfderiv (𝓡 3) rho x v) ^ 2 + (mvfderiv (𝓡 3) rho x w) ^ 2
    let z := beb g₀ ‖x‖ / bf5 g₀ ‖x‖
    D'.oH x v w = Real.exp (2 * F x) *
      (b * (g₀.connection.oH (at7 ‖x‖)
          (ahs 0) (ahs 1) + deriv (deriv h) (rho x) +
            deriv h (rho x) * z) +
        (1 - b) * (g₀.connection.oH (at7 ‖x‖)
          (ahs 1) (ahs 2) + 2 * deriv h (rho x) * z -
            (deriv h (rho x)) ^ 2)) := by
  dsimp only
  rw [xhY g₀ F hFs D'
    hx hh hF v w hvv hww hvw,
    xib g₀ (norm_pos_iff.mpr hx),
    xia g₀ hx v w hvv hww hvw]
  ring
theorem xid (g₀ : k5)
    (F : cZ → ℝ) (hFs : Qj (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (D' : aO (aHK g₀.metric (fun y => Real.exp (-2 * F y))
      (be1 hFs) (fun _ => Real.exp_pos _)))
    {x : cZ} (hx : x ≠ 0) {h : ℝ → ℝ} (hh : Ql ℝ ∞ h)
    (hF : F =ᶠ[𝓝 x] fun y : cZ => h (acJ g₀ ‖y‖))
    (hR : 0 < g₀.connection.oH (at7 ‖x‖)
      (ahs 0) (ahs 1) + deriv (deriv h) (acJ g₀ ‖x‖) +
        deriv h (acJ g₀ ‖x‖) *
          (beb g₀ ‖x‖ / bf5 g₀ ‖x‖))
    (hT : 0 < g₀.connection.oH (at7 ‖x‖)
      (ahs 1) (ahs 2) + 2 * deriv h (acJ g₀ ‖x‖) *
        (beb g₀ ‖x‖ / bf5 g₀ ‖x‖) -
          (deriv h (acJ g₀ ‖x‖)) ^ 2)
    (v w : cZ)
    (hvv : g₀.metric.inner x v v = 1) (hww : g₀.metric.inner x w w = 1)
    (hvw : g₀.metric.inner x v w = 0) :
    0 < D'.oH x v w := by
  rw [xic g₀ F hFs D'
    hx hh hF v w hvv hww hvw]
  let b := (mvfderiv (𝓡 3) (fun y : cZ =>
    acJ g₀ ‖y‖) x v) ^ 2 +
      (mvfderiv (𝓡 3) (fun y : cZ =>
        acJ g₀ ‖y‖) x w) ^ 2
  have hb0 : 0 ≤ b := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb1 : b ≤ 1 := xhW g₀ hx v w hvv hww hvw
  apply mul_pos (Real.exp_pos _)
  by_cases hb : b = 0
  · change 0 < b * _ + (1 - b) * _
    simpa only [hb, zero_mul, sub_zero, one_mul, zero_add] using hT
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hb0 (Ne.symm hb)) hR)
      (mul_nonneg (sub_nonneg.mpr hb1) hT.le)
end PoincareMT.adY
end
section
open scoped ENNReal Topology
namespace PoincareMT.adY
theorem bf2 (g₀ : k5) {r : ℝ} (hr : 0 < r) :
    g₀.metric.ball 0 r = Metric.ball 0 (auy g₀ r) := by
  ext x
  change g₀.metric.edist 0 x < ENNReal.ofReal r ↔ dist x 0 < auy g₀ r
  rw [cht, ENNReal.ofReal_lt_ofReal_iff hr, dist_zero_right]
  simpa only [cS0] using
    (aRr g₀).lt_iff_lt (a := ‖x‖) (b := auy g₀ r)
theorem iuL (g₀ : k5)
    {r : ℝ} (hr : 0 ≤ r) :
    {x | g₀.metric.edist 0 x ≤ ENNReal.ofReal r} =
      Metric.closedBall 0 (auy g₀ r) := by
  ext x
  change g₀.metric.edist 0 x ≤ ENNReal.ofReal r ↔ dist x 0 ≤ auy g₀ r
  rw [cht, ENNReal.ofReal_le_ofReal_iff hr, dist_zero_right]
  simpa only [cS0] using
    (aRr g₀).le_iff_le (a := ‖x‖) (b := auy g₀ r)
theorem byJ (g₀ : k5)
    {r : ℝ} (hr : 0 ≤ r) :
    Qo {x | g₀.metric.edist 0 x ≤ ENNReal.ofReal r} := by
  rw [iuL g₀ hr]
  exact isCompact_closedBall 0 _
theorem dcR (g₀ : k5) {r : ℝ} (hr : 0 < r) :
    closure (g₀.metric.ball 0 r) = {x | g₀.metric.edist 0 x ≤ ENNReal.ofReal r} := by
  rw [bf2 g₀ hr, iuL g₀ hr.le]
  exact closure_ball 0 ((bPU g₀ r).mpr hr).ne'
theorem lLJ (g₀ : k5) {r : ℝ} (hr : 0 < r) :
    frontier (g₀.metric.ball 0 r) = {x | g₀.metric.edist 0 x = ENNReal.ofReal r} := by
  rw [bf2 g₀ hr,
    frontier_ball 0 ((bPU g₀ r).mpr hr).ne']
  ext x
  change dist x 0 = auy g₀ r ↔
    g₀.metric.edist 0 x = ENNReal.ofReal r
  have hnonneg : 0 ≤ acJ g₀ ‖x‖ := by
    simpa only [aXq] using
      (aRr g₀).monotone (norm_nonneg x)
  rw [dist_zero_right, cht, ENNReal.ofReal_eq_ofReal_iff hnonneg hr.le]
  constructor
  · intro hx
    rw [hx, cS0]
  · intro hx
    apply (aRr g₀).injective
    exact hx.trans (cS0 g₀ r).symm
end PoincareMT.adY
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M32
theorem ddj
    {X Y : Type*} [Qc X] [Qc Y]
    [Qd (Qa ℝ (Fin 3)) X]
    [Qd (Qa ℝ (Fin 3)) Y]
    [Qe (𝓡 3) ∞ X] [Qe (𝓡 3) ∞ Y]
    {g : RiemannianMetric 3 X} {g' : RiemannianMetric 3 Y}
    (D : aO g) (D' : aO g')
    {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : Qf (𝓡 3) (𝓡 3) ∞ f U)
    (d7 : ∀ x ∈ U, ∀ v w : Qb (𝓡 3) x,
      g.inner x v w = g'.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x w))
    {x : X} (hx : x ∈ U) :
    D.agn x = D'.agn (f x) := by
  have hbij := g.aXJ g' x
    (fun v w => (d7 x hx v w).symm)
  have horth (v w : Qb (𝓡 3) x) :
      aO.afl g' (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) ↔
      aO.afl g x v w := by
    simp only [aO.afl, ← d7 x hx]
  have kq := D.bdj D' hU hf d7 hx
  have asM : D.a1j x = D'.a1j (f x) := by
    unfold aO.a1j
    congr 1
    ext a
    constructor
    · rintro ⟨v, w, hvw, ha⟩
      exact ⟨_, _, (horth v w).mpr hvw, ha.trans (kq v w v w)⟩
    · rintro ⟨v, w, hvw, ha⟩
      obtain ⟨v', rfl⟩ := hbij.2 v
      obtain ⟨w', rfl⟩ := hbij.2 w
      exact ⟨v', w', (horth v' w').mp hvw, ha.trans (kq v' w' v' w').symm⟩
  simp only [aO.agn, asM]
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qk M] [Qp M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem l2K
    (E : awo F T) (t : ℝ) (ht : t ∈ F.interval)
    (x : (F.slice t).carrier) :
    (E.extended.connection t).agn (E.forward t ht x) =
      (F.connection t).agn x := by
  exact (ddj (F.connection t)
    (E.extended.connection t) isOpen_univ (E.aa6 t ht).contMDiffOn
    (fun y _ v w => (E.amg t ht y v w).symm) (mem_univ x)).symm
theorem gIS
    (H : zX F T M) (E : awo F T)
    (t : ℝ) (ht : t ∈ F.interval) : icZ E.extended t := by
  refine ⟨E.bhC ht, H.dU2 ht, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := (E.z7 t ht).surjective x
    change -6 / (1 + 4 * t) ≤ (E.extended.connection t).aF _
    rw [E.aBH]
    have h := H.l2A ⟨t, y⟩ ht
    change 0 ≤ (F.connection t).aF y + 6 / (1 + 4 * t) at h
    rw [neg_div]
    linarith
  · intro x
    obtain ⟨y, rfl⟩ := (E.z7 t ht).surjective x
    change 0 < (E.extended.connection t).agn _ → _
    rw [l2K]
    change 0 < (F.connection t).agn y →
      _ ≤ (E.extended.connection t).aF _
    rw [E.aBH]
    exact H.jVy ⟨t, y⟩ ht
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
theorem aO.ddj
    {X Y : Type*} [Qc X] [Qc Y]
    [Qd (Qa ℝ (Fin 3)) X]
    [Qd (Qa ℝ (Fin 3)) Y]
    [Qe (𝓡 3) ∞ X] [Qe (𝓡 3) ∞ Y]
    {g : RiemannianMetric 3 X} {g' : RiemannianMetric 3 Y}
    (D : aO g) (D' : aO g')
    {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : Qf (𝓡 3) (𝓡 3) ∞ f U)
    (d7 : ∀ x ∈ U, ∀ v w : Qb (𝓡 3) x,
      g.inner x v w = g'.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x w))
    {x : X} (hx : x ∈ U) :
    D.agn x = D'.agn (f x) := by
  have hbij := g.aXJ g' x
    (fun v w => (d7 x hx v w).symm)
  have horth (v w : Qb (𝓡 3) x) :
      aO.afl g' (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) ↔
      aO.afl g x v w := by
    simp only [aO.afl, ← d7 x hx]
  have kq := D.bdj D' hU hf d7 hx
  have asM : D.a1j x = D'.a1j (f x) := by
    unfold aO.a1j
    congr 1
    ext a
    constructor
    · rintro ⟨v, w, hvw, ha⟩
      exact ⟨_, _, (horth v w).mpr hvw, ha.trans (kq v w v w)⟩
    · rintro ⟨v, w, hvw, ha⟩
      obtain ⟨v', rfl⟩ := hbij.2 v
      obtain ⟨w', rfl⟩ := hbij.2 w
      exact ⟨v', w', (horth v' w').mp hvw, ha.trans (kq v' w' v' w').symm⟩
  simp only [aO.agn, asM]
namespace aEd
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qk M] [Qp M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem l2K
    (E : awo F T) (t : ℝ) (ht : t ∈ F.interval)
    (x : (F.slice t).carrier) :
    (E.extended.connection t).agn (E.forward t ht x) =
      (F.connection t).agn x := by
  exact ((F.connection t).ddj
    (E.extended.connection t) isOpen_univ (E.aa6 t ht).contMDiffOn
    (fun y _ v w => (E.amg t ht y v w).symm) (mem_univ x)).symm
theorem gIS
    (H : zX F T M) (E : awo F T)
    (t : ℝ) (ht : t ∈ F.interval) : icZ E.extended t := by
  refine ⟨E.bhC ht, H.dU2 ht, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := (E.z7 t ht).surjective x
    change -6 / (1 + 4 * t) ≤ (E.extended.connection t).aF _
    rw [E.aBH]
    have h := H.l2A ⟨t, y⟩ ht
    change 0 ≤ (F.connection t).aF y + 6 / (1 + 4 * t) at h
    rw [neg_div]
    linarith
  · intro x
    obtain ⟨y, rfl⟩ := (E.z7 t ht).surjective x
    change 0 < (E.extended.connection t).agn _ → _
    rw [l2K]
    change 0 < (F.connection t).agn y →
      _ ≤ (E.extended.connection t).aF _
    rw [E.aBH]
    exact H.jVy ⟨t, y⟩ ht
end aEd
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.d9
variable {M : Type u} {X : Type v} [Qc M] [Qc X]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ X]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X} (N : d9 g)
  (e : Qq M X)
  (hf : Qf (𝓡 3) (𝓡 3) ∞ e e.source)
  (hi : Qf (𝓡 3) (𝓡 3) ∞ e.symm e.target)
  {epsilon c r : ℝ} (hepsilon : 0 < epsilon) (bSG : epsilon < 1 / 2)
  (hdom : Ioo (-epsilon⁻¹ + c) (epsilon⁻¹ + c) ⊆
    Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
  (hsource : N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c) ⊆ e.source)
  (D : aO h) (q₀ : aZ) (hr : 0 < r)
  (hscalar : 0 < D.aF (e (N.cO (q₀, c))))
  (jg : r = D.aF (e (N.cO (q₀, c))) ^ (-1 / 2 : ℝ))
  (lZ : acF epsilon 0 (fun z v w => r⁻¹ ^ 2 *
    oP h (fun z => e (N.cO (z.1, z.2 + c))) z v w))
local notation "Nimage" =>
  N.flX e hf hi hepsilon bSG hdom hsource D q₀ hr hscalar jg lZ
theorem wTb :
    (Nimage).epsilon = epsilon ∧ (Nimage).scale = r ∧
      (Nimage).center = e (N.cO (q₀, c)) ∧ (Nimage).connection = D ∧
      (Nimage).carrier = e '' N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c) ∧
      (Nimage).lK = e '' (N.cO '' (univ ×ˢ ({c} : Set ℝ))) ∧
      (Nimage).cO = fun z => e (N.cO (z.1, z.2 + c)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem jPJ (a b : ℝ) (ha : -epsilon⁻¹ ≤ a) (hb : b ≤ epsilon⁻¹) :
    (Nimage).region a b = e '' N.region (a + c) (b + c) := by
  ext x
  change (x ∈ e '' N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c) ∧
    a < (N.dD (e.symm x)).2 - c ∧
      (N.dD (e.symm x)).2 - c < b) ↔ _
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hlo, hhi⟩
    rw [e.left_inv (hsource hy)] at hlo hhi
    refine ⟨y, ⟨hy.1, ?_, ?_⟩, rfl⟩ <;> linarith
  · rintro ⟨y, hy, rfl⟩
    have ko : y ∈ N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c) := by
      refine ⟨hy.1, ?_, ?_⟩ <;> linarith [hy.2.1, hy.2.2]
    refine ⟨⟨y, ko, rfl⟩, ?_⟩
    rw [e.left_inv (hsource ko)]
    constructor <;> linarith [hy.2.1, hy.2.2]
theorem jPR (hc : c = 0) (he : epsilon = N.epsilon) :
    (Nimage).carrier = e '' N.carrier ∧
      (Nimage).lK = e '' N.lK := by
  change e '' N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c) = e '' N.carrier ∧
    e '' (N.cO '' (univ ×ˢ ({c} : Set ℝ))) = e '' N.lK
  rw [hc, he]
  simp only [add_zero]
  constructor
  · congr 1
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, (N.aa3 x hx).2⟩⟩
  · rw [N.amF]
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem wUU {n : ℕ}
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (x z : Qa ℝ (Fin n)) :
    M10.axQ g (eT2 (𝕜 := ℝ) x) z =
      M10.axQ g id (x + z) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change g.inner (x + z)
    (mfderiv (𝓡 n) (𝓡 n) (eT2 (𝕜 := ℝ) x) z v)
    (mfderiv (𝓡 n) (𝓡 n) (eT2 (𝕜 := ℝ) x) z w) =
      g.inner (x + z) (mfderiv (𝓡 n) (𝓡 n) id (x + z) v)
        (mfderiv (𝓡 n) (𝓡 n) id (x + z) w)
  rw [lOY, mfderiv_id]
  rfl
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem wUV (g : RiemannianMetric n M)
    (e : Qr (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (x z : Qa ℝ (Fin n)) (hxz : x + z ∈ e.source) :
    M10.axQ g (fVL e x) z =
      M10.axQ g e (x + z) := by
  have hd := mfderiv_comp z (e.mdifferentiableAt (by simp) hxz)
    ((eT2 (𝕜 := ℝ) x).contMDiffAt.mdifferentiableAt (by simp))
  change mfderiv (𝓡 n) (𝓡 n) (fun y => e (x + y)) z =
    (mfderiv (𝓡 n) (𝓡 n) e (x + z)).comp
      (mfderiv (𝓡 n) (𝓡 n) (eT2 (𝕜 := ℝ) x) z) at hd
  rw [lOY] at hd
  have hderiv : mfderiv (𝓡 n) (𝓡 n) (fVL e x) z =
      mfderiv (𝓡 n) (𝓡 n) e (x + z) := by
    convert! hd using 1
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change g.inner (e (x + z))
    (mfderiv (𝓡 n) (𝓡 n) (fVL e x) z v)
    (mfderiv (𝓡 n) (𝓡 n) (fVL e x) z w) = _
  rw [hderiv]
  rfl
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff ENNReal NNReal
namespace PoincareMT.nD
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem puZ
    (g : RiemannianMetric n M) (f : Qa ℝ (Fin n) → M)
    (x : Qa ℝ (Fin n)) {b : ℝ} (hb : 0 ≤ b)
    (hB : ‖M10.axQ g f x‖ ≤ b) (v : Qa ℝ (Fin n)) :
    g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) ≤ Real.sqrt b * ‖v‖ := by
  change Real.sqrt (M10.axQ g f x v v) ≤ _
  apply (Real.sqrt_le_iff).mpr
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
  calc
    _ ≤ ‖M10.axQ g f x v v‖ := le_abs_self _
    _ ≤ ‖M10.axQ g f x‖ * ‖v‖ * ‖v‖ :=
      (M10.axQ g f x).le_opNorm₂ v v
    _ ≤ b * ‖v‖ * ‖v‖ := by gcongr
    _ = (Real.sqrt b * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hb]
      ring
theorem wUF (g : RiemannianMetric n M)
    (f : EuclideanSpace ℝ (Fin n) → M) {delta c r : ℝ}
    (hdelta : 0 < delta) (hc : 0 < c) (hr : 0 < r) (jzr : r ≤ delta)
    (hf : ContMDiffOn (𝓡 n) (𝓡 n) 1 f (Metric.ball 0 (2 * delta)))
    (hbound : ∀ x ∈ Metric.ball 0 (2 * delta), ∀ v : EuclideanSpace ℝ (Fin n),
      g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) ≤ c * ‖v‖) :
    f '' Metric.ball 0 r ⊆ g.ball (f 0) (c * r) := by
  let C : ℝ≥0 := ⟨c, hc.le⟩
  have hC : (C : ℝ≥0∞) = ENNReal.ofReal c :=
    (ENNReal.ofReal_eq_coe_nnreal hc.le).symm
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z ∈ Metric.ball 0 (2 * delta) :=
    Metric.ball_subset_ball (by linarith) hz
  have hzero : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 (2 * delta) := by
    simpa only [Metric.mem_ball, dist_self] using (show 0 < 2 * delta by positivity)
  have hd := M10.isl g (convex_ball _ _) Metric.isOpen_ball
    hf (C := C) hbound hzero hz'
  rw [hC, edist_dist, dist_zero_left] at hd
  change g.edist (f 0) (f z) < ENNReal.ofReal (c * r)
  rw [ENNReal.ofReal_mul hc.le]
  apply hd.trans_lt
  apply ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
  apply (ENNReal.ofReal_lt_ofReal_iff hr).mpr
  simpa only [Metric.mem_ball, dist_zero_right] using hz
end PoincareMT.nD
end
section
open Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aO
namespace brh
theorem cSF
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M] [T2Space M]
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qb (𝓡 n) x)) :
    D.aF x = ∑ i, ∑ j,
      (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j * D.e4 x (b i) (b j) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact cew (M13.a9V D x) b (g.orthonormalBasis x)
end brh
export brh (cSF)
theorem wRJ
    {n : ℕ} {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ a, aO (aa1 a)) (D : aO g)
    (x : Qa ℝ (Fin n)) {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (Qa ℝ (Fin n)))
    (h : ∀ r : ℕ, r ≤ 2 → ∀ a c : ι,
      Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (aa1 i).inner y (b a) (b c)) x) l
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x))) :
    Tendsto (fun i => (aiq i).aF x) l (𝓝 (D.aF x)) := by
  classical
  let := Fintype.ofFinite ι
  have hzero := (RiemannianMetric.em9 x b h).1
  let bvd : α → Matrix ι ι ℝ := fun a i j => (aa1 a).inner x (b i) (b j)
  let G : Matrix ι ι ℝ := fun i j => g.inner x (b i) (b j)
  have a7E : Tendsto bvd l (𝓝 G) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact ((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.continuousAt.tendsto.comp
      ((ContinuousLinearMap.apply ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ)
        (b i)).continuous.continuousAt.tendsto.comp hzero))
  have hdet : G.det ≠ 0 := by
    let : Bundle.RiemannianBundle
        (Qb (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change (Matrix.gram ℝ (show Module.Basis ι ℝ (TangentSpace (𝓡 n) x) from b)).det ≠ 0
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr b.linearIndependent
  have hinv : Tendsto (fun a => (bvd a)⁻¹) l (𝓝 G⁻¹) := by
    apply (continuousAt_matrix_inv G ?_).tendsto.comp a7E
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hdet
  simp_rw [PoincareMT.aO.brh.cSF _ x b]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv i)) j).mul
    (fDk aiq D x (b i) (b j) b h)
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter VectorField
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
  {g₀ g₁ : RiemannianMetric n M} {h₀ h₁ : RiemannianMetric n N}
theorem ptM
    (D₀ : aO g₀) (D₁ : aO g₁)
    (E₀ : aO h₀) (E₁ : aO h₁)
    {f : M → N} {x : M} (hf : Qi (𝓡 n) (𝓡 n) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (ib5 : ∀ᶠ y in 𝓝 x, ∀ a b : Qb (𝓡 n) y,
      g₀.inner y a b = h₀.inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y a) (mfderiv (𝓡 n) (𝓡 n) f y b))
    (wT4 : ∀ᶠ y in 𝓝 x, ∀ a b : Qb (𝓡 n) y,
      g₁.inner y a b = h₁.inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y a) (mfderiv (𝓡 n) (𝓡 n) f y b))
    (u v : Qb (𝓡 n) x) :
    CovariantDerivative.difference D₀.connection D₁.connection x u v =
      (mfderiv (𝓡 n) (𝓡 n) f x).inverse
        (CovariantDerivative.difference E₀.connection E₁.connection (f x)
          (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v)) := by
  let Y := FiberBundle.extend (Qa ℝ (Fin n))
    (mfderiv (𝓡 n) (𝓡 n) f x u)
  have hY := FiberBundle.mdifferentiableAt_extend (𝓡 n)
    (Qa ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) f x u)
  have hpY := hY.mpullback_vectorField (hf.of_le (by norm_cast))
    hinv.self_of_nhds le_rfl
  have hvalue : mpullback (𝓡 n) (𝓡 n) f Y x = u := by
    simp only [Y, mpullback_apply, FiberBundle.extend_apply_self,
      hinv.self_of_nhds.inverse_apply_self]
  have hsource := D₀.connection.isCovariantDerivativeOnUniv.difference_apply
    D₁.connection.isCovariantDerivativeOnUniv (mem_univ x) hpY
  have htarget := E₀.connection.isCovariantDerivativeOnUniv.difference_apply
    E₁.connection.isCovariantDerivativeOnUniv (mem_univ (f x)) hY
  have hs := congrArg (fun L => L v) hsource
  have ht := congrArg (fun L => L (mfderiv (𝓡 n) (𝓡 n) f x v)) htarget
  change CovariantDerivative.difference D₀.connection D₁.connection x
    (mpullback (𝓡 n) (𝓡 n) f Y x) v =
      D₀.connection (mpullback (𝓡 n) (𝓡 n) f Y) x v -
        D₁.connection (mpullback (𝓡 n) (𝓡 n) f Y) x v at hs
  change CovariantDerivative.difference E₀.connection E₁.connection (f x)
    (Y (f x)) (mfderiv (𝓡 n) (𝓡 n) f x v) =
      E₀.connection Y (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) -
        E₁.connection Y (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) at ht
  rw [hvalue, D₀.bZP E₀ hf hinv ib5 hY,
    D₁.bZP E₁ hf hinv wT4 hY, ← map_sub] at hs
  simpa only [Y, FiberBundle.extend_apply_self] using
    hs.trans (congrArg (mfderiv (𝓡 n) (𝓡 n) f x).inverse ht.symm)
theorem lN9
    (D : aO g₀) (E : aO h₀)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ a b : Qb (𝓡 n) y,
      g₀.inner y a b = h₀.inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y a) (mfderiv (𝓡 n) (𝓡 n) f y b))
    {x : M} (hx : x ∈ U) (hinv : (mfderiv (𝓡 n) (𝓡 n) f x).IsInvertible)
    (u v w : Qb (𝓡 n) x) :
    D.curvature x u v w = (mfderiv (𝓡 n) (𝓡 n) f x).inverse
      (E.curvature (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
        (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g₀.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro z
  change g₀.inner x _ z = g₀.inner x _ z
  have h := D.bdj E hU hf d7 hx u v z w
  change g₀.inner x (D.curvature x u v w) z =
    h₀.inner (f x) (E.curvature (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
      (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w))
        (mfderiv (𝓡 n) (𝓡 n) f x z) at h
  rw [h, d7 x hx, hinv.self_apply_inverse]
end PoincareMT.aO
end
section
open Filter
open scoped Topology ContDiff
namespace PoincareMT.nD
theorem itr (g₀ : k5) (r : ℝ) :
    cTd g₀ r = bDl g₀ r ^ 2 :=
  (Real.sq_sqrt (dc9 g₀ r).1.le).symm
theorem itt (g₀ : k5) {r : ℝ} (hr : r ≠ 0) :
    bTY g₀ r = bjt g₀ r ^ 2 / r ^ 2 := by
  unfold bjt
  rw [mul_pow, Real.sq_sqrt (dc9 g₀ r).2.le]
  field_simp
theorem w2e (g₀ : k5) (r : ℝ) :
    Qx (cTd g₀)
      (2 * bDl g₀ r * deriv (bDl g₀) r) r := by
  have h := (((gGh g₀).differentiable (by simp)) r).hasDerivAt.pow 2
  have he : cTd g₀ = fun s => bDl g₀ s ^ 2 :=
    funext (itr g₀)
  rw [he]
  convert! h using 1
  norm_num
theorem lQ3 (g₀ : k5)
    {r : ℝ} (hr : r ≠ 0) :
    Qx (bTY g₀)
      (2 * bjt g₀ r * (r * deriv (bjt g₀) r -
        bjt g₀ r) / r ^ 3) r := by
  have he : bTY g₀ =ᶠ[𝓝 r]
      (fun s => bjt g₀ s ^ 2 / s ^ 2) := by
    filter_upwards [eventually_ne_nhds hr] with s hs
    exact itt g₀ hs
  have hf := (((gGg g₀).differentiable (by simp)) r).hasDerivAt
  have h := (hf.pow 2).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr)
  convert! h.congr_of_eventuallyEq he using 1
  simp only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one]
  field_simp
  ring
theorem w2f (g₀ : k5)
    {r : ℝ} (hr : r ≠ 0) :
    Qx (cB4 g₀)
      ((2 * bDl g₀ r * deriv (bDl g₀) r * r ^ 3 -
        2 * bDl g₀ r ^ 2 * r ^ 2 -
        2 * r * bjt g₀ r * deriv (bjt g₀) r +
        4 * bjt g₀ r ^ 2) / r ^ 5) r := by
  have h := ((w2e g₀ r).sub
    (lQ3 g₀ hr)).div ((hasDerivAt_id r).pow 2)
      (pow_ne_zero 2 hr)
  convert! h using 1
  simp only [Pi.sub_apply, Pi.pow_apply, id_eq, Nat.reduceSub, pow_one]
  rw [itr, itt g₀ hr]
  field_simp
  ring
theorem lQ4 (g₀ : k5) {r : ℝ}
    (hr : r ≠ 0) (hf : bjt g₀ r ≠ 0) :
    cJN g₀ r =
      deriv (bjt g₀) r / (r * bjt g₀ r) - 1 / r ^ 2 := by
  rw [cJN, (lQ3 g₀ hr).deriv,
    itt g₀ hr]
  field_simp
theorem jQM (g₀ : k5) {r : ℝ} (hr : r ≠ 0) :
    cuV g₀ r = 1 / r ^ 2 -
      bjt g₀ r * deriv (bjt g₀) r /
        (bDl g₀ r ^ 2 * r ^ 3) := by
  have ha := (dUi g₀ r).ne'
  rw [cuV, (lQ3 g₀ hr).deriv,
    cB4, itr, itt g₀ hr]
  field_simp
  ring
theorem w2g (g₀ : k5) {r : ℝ}
    (hr : r ≠ 0) (hf : bjt g₀ r ≠ 0) :
    ebP g₀ r =
      (deriv (bDl g₀) r / (bDl g₀ r * r) -
        2 * cJN g₀ r - cuV g₀ r) / r ^ 2 := by
  have ha := (dUi g₀ r).ne'
  rw [ebP, (w2f g₀ hr).deriv,
    lQ4 g₀ hr hf, jQM g₀ hr,
    cB4, itr, itt g₀ hr]
  field_simp
  ring
end PoincareMT.nD
end
section
namespace PoincareMT.nD
theorem wW5 (a : ℝ) {r : ℝ} (hr : r ≠ 0)
    (hf : aSj a r ≠ 0) :
    c2E a r - cJH a r +
        cJH a r * c2E a r * r ^ 2 =
      (1 - a5Q a r ^ 2) / r ^ 2 := by
  rw [isD a hr hf, isE a hr]
  field_simp
  ring
theorem wW6 (a : ℝ) {r : ℝ} (hr : r ≠ 0)
    (hf : aSj a r ≠ 0) :
    dEw a r - deriv (cJH a) r / r + cJH a r ^ 2 +
        cJH a r * dEw a r * r ^ 2 =
      -deriv (a5Q a) r / (aSj a r * r ^ 2) -
        (1 - a5Q a r ^ 2) / r ^ 4 := by
  rw [lPv a hr hf, (lPC a hr hf).deriv,
    isD a hr hf, isE a hr]
  field_simp
  ring
theorem wW7 (a : ℝ) {r : ℝ} (hr : r ≠ 0)
    (hf : aSj a r ≠ 0) :
    deriv (c2E a) r / r - dEw a r + c2E a r ^ 2 +
        c2E a r * dEw a r * r ^ 2 =
      (a5Q a r ^ 2 - 1 - aSj a r * deriv (a5Q a) r) / r ^ 4 := by
  rw [lPv a hr hf, (lPD a hr).deriv,
    isD a hr hf, isE a hr]
  field_simp
  ring
end PoincareMT.nD
end
section
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.nD
theorem pvS (u : aZ) (v : Qb (𝓡 2) u) :
    inner ℝ (u : cZ)
      (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1) u v) = 0 := by
  have : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp [cZ]⟩
  have hmem : mvfderiv (𝓡 2) (fun q : aZ => q.1) u v ∈
      (mvfderiv (𝓡 2) (fun q : aZ => q.1) u).range := ⟨v, rfl⟩
  rw [range_mvfderiv_subtypeVal] at hmem
  convert! Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem using 1
set_option backward.isDefEq.respectTransparency false in
theorem pvT (R : ℝ) (z : amy)
    (v : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (dqa R) z v =
      (R + z.2) • mvfderiv (𝓡 2) (fun q : aZ => q.1) z.1 v.1 +
        v.2 • (z.1 : cZ) := by
  have : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp [cZ]⟩
  have aaW : Qj (𝓡 2) (𝓡 3) ∞ (fun q : aZ => q.1) :=
    contMDiff_coe_sphere
  have hscalar : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : amy => R + q.2) := contMDiff_const.add contMDiff_snd
  have aTm : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (fun q : amy => q.1.1) := aaW.comp contMDiff_fst
  have hds : mvfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun q : amy => R + q.2) z v = v.2 := by
    rw [mvfderiv_fun_add mdifferentiableAt_const mdifferentiableAt_snd, mvfderiv_const]
    simp only [zero_add]
    change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd z v = v.2
    rw [mfderiv_snd]
    rfl
  have hda : mvfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun q : amy => q.1.1) z v =
        mvfderiv (𝓡 2) (fun q : aZ => q.1) z.1 v.1 := by
    have hcomp : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        ((fun q : aZ => q.1) ∘ Prod.fst) z =
          (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1) z.1).comp
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 2) Prod.fst z) :=
      mfderiv_comp z (aaW.mdifferentiable (by simp) z.1) mdifferentiableAt_fst
    have happ := congrArg (fun L => L v) hcomp
    simp only [mfderiv_fst] at happ
    convert! happ using 1
  change mvfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (fun q : amy => (R + q.2) • q.1.1) z v = _
  rw [mvfderiv_fun_smul (hscalar.mdifferentiable (by simp) z)
    (aTm.mdifferentiable (by simp) z)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hds, hda]
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T3Space M] [Qk M] [Qp M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
def wOo (M : Type u) [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [T3Space M] [Qk M] [Qp M] [SecondCountableTopology M] :
    l5 where
  carrier := M
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := inferInstance
  abd := inferInstance
noncomputable def wOp (R : aYX F.metric I) :
    c0H (flC R)
      (fun t => (R.slices t).abN) I.domain where
  carrier := wOo M
  interval := I.domain
  bi9 := ⟨univ, isOpen_univ, (inter_univ _).symm⟩
  flow := F
  forward := fun t ht => R.ag2 ⟨t, ht⟩
  inverse := fun t ht => (R.ag2 ⟨t, ht⟩).symm
  az5 := fun t ht => (R.ag2 ⟨t, ht⟩).toHomeomorph.isOpenEmbedding
  aa6 := fun t ht => (R.ag2 ⟨t, ht⟩).contMDiff
  yF := fun t ht => (R.ag2 ⟨t, ht⟩).symm.contMDiff.contMDiffOn
  tA := fun t ht => (R.ag2 ⟨t, ht⟩).left_inv
  z7 := fun t ht x _ => (R.ag2 ⟨t, ht⟩).right_inv x
  amg := fun t ht => R.dBx ⟨t, ht⟩
set_option backward.isDefEq.respectTransparency false in
noncomputable def aza (R : asF F.metric I) :
    uO where
  slice := flC R.product
  interval := I.domain
  aJd := I.ordConnected
  cAw := I.nontrivial
  aXf := prJ R.product
  metric := fun t => (R.product.slices t).abN
  connection := R.aIM.at1
  esJ := eTR R.product
  dni := by
    let := eTR R.product
    let : T2Space R.product.e9.Point := R.product.e9.t2Space
    exact (flE R.product).isEmbedding.t2Space
  gxd := by
    let := eTR R.product
    let : SecondCountableTopology R.product.e9.Point :=
      R.product.e9.abd
    exact (flE R.product).isEmbedding.secondCountableTopology
  cf8 := by
    let := eTR R.product
    have hc : Qw R.product.e9.rW :=
      continuous_subtype_val.comp continuous_fst
    have h := hc.comp
      (flE R.product).continuous
    exact h.congr (fun z => z.2.property)
  dBs := by
    let := eTR R.product
    intro t
    apply (flE R.product).isEmbedding.of_comp_iff.mp
    exact (R.product.slices t).flD
  alS := ULift.{u} Unit
  box := fun _ => wOp (F := F) R.product
  ctu := by
    let := eTR R.product
    intro _
    have he : (fun p : I.domain × M =>
        (⟨p.1.val, R.product.ag2 p.1 p.2⟩ :
          Σ t : ℝ, (flC R.product t).carrier)) =
        (flE R.product).symm := by
      funext p
      apply (iq8 R.product).injective
      exact R.product.b1d p.1 p.2
    change Topology.IsOpenEmbedding
      (fun p : I.domain × M => (⟨p.1.val, R.product.ag2 p.1 p.2⟩ :
        Σ t : ℝ, (flC R.product t).carrier))
    rw [he]
    exact (flE R.product).symm.isOpenEmbedding
  bIK := by
    intro t x
    have ht : t ∈ I.domain := (prJ R.product t).mp ⟨x⟩
    exact ⟨⟨()⟩, ht, (R.product.ag2 ⟨t, ht⟩).symm x,
      (R.product.ag2 ⟨t, ht⟩).apply_symm_apply x⟩
  aAZ := by
    intro _ _ t ht hc x y hxy s hs hs'
    have h : x = y := (R.product.ag2 ⟨t, ht⟩).injective hxy
    subst y
    rfl
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nJ
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qk M] [Qp M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
noncomputable def bjr (f : ℝ → ℝ) (x : M) : M := by
  classical
  exact if x ∈ N.j9.carrier then
    N.j9.cO ((N.j9.dD x).1,
      f (N.j9.dD x).2) else x
theorem pr7 (f : ℝ → ℝ) {x : M}
    (hx : x ∈ N.vQ) : N.bjr f x = x := by
  rw [N.al8] at hx
  simp only [bjr, if_neg hx.2]
theorem pr8 {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ s ≤ c, f s = s) : EqOn (N.bjr f) id (N.awn c) := by
  intro x hx
  rcases hx with hx | hx
  · exact N.pr7 f hx
  · simp only [bjr, if_pos hx.1, hf _ hx.2.2.le]
    exact N.j9.aif hx.1
theorem pr9 {f : ℝ → ℝ} {c : ℝ} {S : Set M}
    (hc : -N.epsilon⁻¹ < c) (hc' : c < N.epsilon⁻¹) (hS : S ⊆ N.carrier)
    (hf : Ql ℝ ∞ f) (hfix : ∀ s ≤ c, f s = s)
    (hvalid : ∀ x ∈ S, x ∈ N.j9.carrier →
      f (N.j9.dD x).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qf (𝓡 3) (𝓡 3) ∞ (N.bjr f) S := by
  intro x hx
  by_cases he : x ∈ N.j9.carrier
  · have hinv := N.j9.afX.contMDiffAt
      (N.j9.rO.mem_nhds he)
    have hp : Qi (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun y => ((N.j9.dD y).1,
          f (N.j9.dD y).2)) x :=
      hinv.fst.prodMk (hf.contMDiff.contMDiffAt.comp x hinv.snd)
    have ju : f (N.j9.dD x).2 ∈
        Ioo (-N.j9.epsilon⁻¹) N.j9.epsilon⁻¹ := by
      simpa only [N.afa] using hvalid x hx he
    have hm : Qi ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        N.j9.cO
        ((N.j9.dD x).1, f (N.j9.dD x).2) :=
      N.j9.acz.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, ju⟩)
    apply ((hm.comp x hp).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [N.j9.rO.mem_nhds he] with y hy
    simp only [bjr, if_pos hy, Function.comp_apply]
  · have hy : x ∈ N.vQ := by
      rw [N.al8]
      exact ⟨hS hx, he⟩
    have hU : N.awn c ∈ 𝓝 x :=
      (N.cuR hc hc').mem_nhds (Or.inl hy)
    apply (contMDiffAt_id.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hU] with y hy
    exact N.pr8 hfix hy
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
noncomputable def cJB (q : aZ) (s : ℝ)
    (x : E₃) : e8 :=
  bk9 s (b6N q x)
theorem psI (q : aZ) (s : ℝ) :
    Qj (𝓡 3) Ic ∞ (cJB q s) :=
  (flL s).comp (irw q)
theorem gFl (q : aZ) (s : ℝ) (x v : E₃) :
    mfderiv (𝓡 3) Ic (cJB q s) x v =
      (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm
        (bwb x) (bwb v), v 2) := by
  have h := mfderiv_comp x
    ((flL s _).mdifferentiableAt (by simp))
    ((irw q x).mdifferentiableAt (by simp))
  have he := congrArg (fun A => A v) h
  change mfderiv (𝓡 3) Ic (cJB q s) x v =
    mfderiv Ic Ic (bk9 s) (b6N q x)
      (mfderiv (𝓡 3) Ic (b6N q) x v) at he
  rw [jPc,
    gFs] at he
  exact he
theorem dT5 (q : aZ) (s : ℝ) :
    cJB q s 0 = (q, s) := by
  have hq : (chartAt E₂ q).symm 0 = q := by
    rw [← aVm q]
    exact (chartAt E₂ q).left_inv (mem_chart_source E₂ q)
  simp [cJB, b6N, bk9, hq]
theorem prZ (q : aZ) (s : ℝ) (x v w : E₃) :
    ada 0 (cJB q s x)
      (mfderiv (𝓡 3) Ic (cJB q s) x v)
      (mfderiv (𝓡 3) Ic (cJB q s) x w) =
        btP 2 x v w := by
  rw [gFl, gFl]
  have h := psJ q 0 x v w
  rw [gFs, gFs] at h
  simpa only [ada, cST,
    cJB, bk9, b6N,
    sub_zero, mul_one] using h
end PoincareMT.nD
namespace PoincareMT.d9
open nD
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type u} [Qc M] [Qd E₃ M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M} (N : d9 g)
noncomputable def bhF (q : aZ) (s : ℝ) : E₃ → M :=
  N.cO ∘ cJB q s
theorem cnp (q : aZ) (s : ℝ)
    {x : E₃} (hx : x 2 + s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qi (𝓡 3) (𝓡 3) ∞ (N.bhF q s) x := by
  have hz : cJB q s x ∈
      univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := ⟨mem_univ _, hx⟩
  exact ((N.acz _ hz).contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)).comp x
      (psI q s x)
theorem gFk (q : aZ) (s : ℝ)
    {x : E₃} (hx : x 2 + s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v : E₃) :
    mfderiv (𝓡 3) (𝓡 3) (N.bhF q s) x v =
      mfderiv Ic (𝓡 3) N.cO (cJB q s x)
        (mfderiv (𝓡 3) Ic (cJB q s) x v) := by
  have hz : cJB q s x ∈
      univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := ⟨mem_univ _, hx⟩
  exact congrArg (fun A => A v) (mfderiv_comp x
    (((N.acz _ hz).contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)).mdifferentiableAt (by simp))
    ((psI q s x).mdifferentiableAt (by simp)))
theorem lM0 (q : aZ) (s : ℝ)
    {x : E₃} (hx : x 2 + s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a b : Fin 3) :
    N.scale⁻¹ ^ 2 * g.c7 (N.bhF q s) x
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      vh
        (fun z v w => N.scale⁻¹ ^ 2 * oP g N.cO z v w)
        (chartAt E₂ q) (a4y x + (0, s)) a b := by
  have hp : a4y x + (0, s) =
      (bwb x, x 2 + s) := by
    apply Prod.ext
    · change bwb x + 0 = bwb x
      exact add_zero _
    · rfl
  rw [hp]
  change N.scale⁻¹ ^ 2 * g.inner _
    (mfderiv (𝓡 3) (𝓡 3) (N.bhF q s) x _)
    (mfderiv (𝓡 3) (𝓡 3) (N.bhF q s) x _) = _
  rw [N.gFk q s hx,
    N.gFk q s hx,
    gFl, gFl]
  have ha := jO3 a
  have hb := jO3 b
  have ha₁ := congrArg Prod.fst ha
  have ha₂ := congrArg Prod.snd ha
  have hb₁ := congrArg Prod.fst hb
  have hb₂ := congrArg Prod.snd hb
  change bwb _ = _ at ha₁ hb₁
  change (EuclideanSpace.basisFun (Fin 3) ℝ a) 2 = _ at ha₂
  change (EuclideanSpace.basisFun (Fin 3) ℝ b) 2 = _ at hb₂
  rw [ha₁, ha₂, hb₁, hb₂]
  rfl
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nJ
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qk M] [Qp M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem ewe {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹) :
    Qo (closure (N.awn b)) ∧
      closure (N.awn b) ⊆ N.carrier := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin 3)) M
  obtain ⟨W, hW, hYW, hWV, hWc⟩ := exists_open_between_and_isCompact_closure
    N.aCB N.rO (PoincareMT.nJ.brh.a3e N)
  have cW : frontier W ⊆ N.j9.carrier := by
    intro x hx
    by_contra he
    have hy : x ∈ N.vQ := by
      rw [N.al8]
      exact ⟨hWV hx.1, he⟩
    exact hx.2 (hW.interior_eq.symm ▸ hYW hy)
  have hfc : Qo (frontier W) :=
    hWc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨d, hd, crV⟩ := hfc.exists_forall_le'
    (N.j9.afX.continuousOn.snd.mono cW)
    (a := -N.epsilon⁻¹) (by
      intro x hx
      have ht := (N.j9.aa3 x (cW hx)).2.1
      simpa only [N.afa] using ht)
  let c := min ((-N.epsilon⁻¹ + b) / 2) ((-N.epsilon⁻¹ + d) / 2)
  have hc : -N.epsilon⁻¹ < c := by
    apply lt_min <;> linarith
  have hcb : c < b := (min_le_left _ _).trans_lt (by linarith)
  have hcd : c < d := (min_le_right _ _).trans_lt (by linarith)
  have hSc : IsPreconnected (N.j9.region (-N.epsilon⁻¹) c) := by
    apply N.j9.fU8
    · rw [N.afa]
    · rw [N.afa]
      exact (hcb.trans hb').le
  have hcenter : N.tZ.center ∈ N.aa4 :=
    N.ar5.symm ▸ N.tZ.aay
  obtain ⟨y, hyW, hyS⟩ := mem_closure_iff.mp
    (N.jPa hc hcenter) W hW
    (hYW ((PoincareMT.nJ.brh.boX N) hcenter))
  have hSW : N.j9.region (-N.epsilon⁻¹) c ⊆ W := by
    apply hSc.subset_of_closure_inter_subset hW ⟨y, hyS, hyW⟩
    intro x hx
    by_contra hxW
    have hxF : x ∈ frontier W := ⟨hx.1, by simpa only [hW.interior_eq] using hxW⟩
    exact (not_lt_of_ge (crV x hxF)) (hx.2.2.2.trans hcd)
  let K := N.j9.cO '' (univ ×ˢ Icc c b)
  have hK : Qo K := N.j9.gFn
    (by simpa only [N.afa] using hc)
    (by simpa only [N.afa] using hb')
  have hKV : K ⊆ N.carrier :=
    (N.j9.jO9
      (by simpa only [N.afa] using hc)
      (by simpa only [N.afa] using hb')).trans N.aoh
  have hsplit : N.awn b ⊆ W ∪ K := by
    intro x hx
    rcases hx with hxY | hxE
    · exact Or.inl (hYW hxY)
    · by_cases hxc : (N.j9.dD x).2 < c
      · exact Or.inl (hSW ⟨hxE.1, hxE.2.1, hxc⟩)
      · exact Or.inr ⟨N.j9.dD x,
          ⟨mem_univ _, le_of_not_gt hxc, hxE.2.2.le⟩,
          N.j9.aif hxE.1⟩
  have hcl : closure (N.awn b) ⊆ closure W ∪ K := by
    simpa only [closure_union, hK.isClosed.closure_eq] using closure_mono hsplit
  exact ⟨(hWc.union hK).of_isClosed_subset isClosed_closure hcl,
    hcl.trans (union_subset hWV hKV)⟩
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem wOU (epsilon tau : ℝ)
    (hepsilon : 0 < epsilon) (kB : 0 < tau) :
    ∃ aeY : ℝ, 0 < aeY ∧ aeY ≤ epsilon ∧
      ∀ delta : ℝ, 0 < delta → delta < aeY →
      Nat.floor epsilon⁻¹ + 1 ≤ Nat.floor delta⁻¹ ∧
      ∀ B : abl, acF delta 0 B →
      ∀ (q : aZ) (s : ℝ), s ∈ Ioo (-delta⁻¹) delta⁻¹ →
      ∀ j ≤ Nat.floor epsilon⁻¹, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh B (chartAt E₂ q) y a b -
            ab6 0 (chartAt E₂ q) y a b) (0, s)‖ ≤ tau / 2 := by
  let m := Nat.floor epsilon⁻¹
  obtain ⟨K, hK, hbound⟩ := wOV m
  let aeY := min epsilon (min ((m + 2 : ℕ) : ℝ)⁻¹ (tau / (2 * (K + 1))))
  have aPB : 0 < aeY := lt_min hepsilon (lt_min (by positivity)
    (div_pos kB (by positivity)))
  refine ⟨aeY, aPB, min_le_left _ _, ?_⟩
  intro delta hdelta hd
  have cQ : delta < ((m + 2 : ℕ) : ℝ)⁻¹ :=
    hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hcast : ((m + 1 : ℕ) : ℝ) ≤ delta⁻¹ := by
    have hi : ((m + 2 : ℕ) : ℝ) < delta⁻¹ :=
      by simpa only [inv_inv] using
        (inv_lt_inv₀ (by positivity : 0 < ((m + 2 : ℕ) : ℝ)⁻¹) hdelta).mpr cQ
    have hstep : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (m + 1)
    exact hstep.trans hi.le
  have hm : m + 1 ≤ Nat.floor delta⁻¹ :=
    (Nat.le_floor_iff (inv_nonneg.mpr hdelta.le)).mpr hcast
  refine ⟨hm, ?_⟩
  intro B hB q s hs j hj a b
  have aZL : delta ≤ tau / (2 * (K + 1)) :=
    hd.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hprod : delta * (2 * (K + 1)) ≤ tau :=
    (le_div_iff₀ (by positivity : 0 < 2 * (K + 1))).mp aZL
  exact (hbound delta hdelta B hB (Nat.le_trans (Nat.le_succ m) hm)
    q s hs j hj a b).trans (by nlinarith)
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
open nD
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
noncomputable def irk (z : E₃ × ℝ) : M :=
  N.cO (eTT z.1, z.2)
theorem lM7 (q : aZ) (s : ℝ) :
    N.irk ((q : E₃), s) = N.cO (q, s) := by
  have hq : eTT (q : E₃) = q := by
    simpa only [one_smul] using pr4 zero_lt_one q
  exact congrArg (fun p => N.cO (p, s)) hq
theorem wOs {z : E₃ × ℝ} (hz : z.1 ≠ 0)
    (hs : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qi 𝓘(ℝ, E₃ × ℝ) (𝓡 3) ∞ N.irk z := by
  have hn : Qi ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ N.cO
      (eTT z.1, z.2) := N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hs⟩)
  have hf : Qi 𝓘(ℝ, E₃ × ℝ) (𝓡 3) ∞ Prod.fst z :=
    (contDiffAt_fst (𝕜 := ℝ) (n := ∞)).contMDiffAt
  have ht : Qi 𝓘(ℝ, E₃ × ℝ) 𝓘(ℝ, ℝ) ∞ Prod.snd z :=
    (contDiffAt_snd (𝕜 := ℝ) (n := ∞)).contMDiffAt
  exact hn.comp z
    (((pr5 hz).comp z hf).prodMk ht)
theorem pr6 (q : M) {z : E₃ × ℝ} (hz : z.1 ≠ 0)
    (hs : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hq : N.irk z ∈ (extChartAt (𝓡 3) q).source) :
    Qn ℝ ∞ ((extChartAt (𝓡 3) q) ∘ N.irk) z := by
  apply contMDiffAt_iff_contDiffAt.mp
  exact ((contMDiffOn_extChartAt (I := 𝓡 3) (x := q)).contMDiffAt
    (by simpa only [extChartAt_source] using
      (isOpen_extChartAt_source q).mem_nhds hq)).comp z
      (N.wOs hz hs)
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem psU (n : ℕ) (delta : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (B : abl),
      acF delta 0 B → n ≤ Nat.floor delta⁻¹ →
      ∀ (q : aZ) (s : ℝ), s ∈ Ioo (-delta⁻¹) delta⁻¹ →
      ∀ (g : RiemannianMetric 3 E₃),
      (∀ a b : Fin 3, (fun x => g.jd x
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b))
        =ᶠ[𝓝 (0 : E₃)] (fun x => vh B (chartAt E₂ q)
          (a4y x + (0, s)) a b)) →
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j g.jd 0‖ ≤ K := by
  obtain ⟨C, hC, hCb⟩ := prV n
  obtain ⟨D, hD, hDb⟩ := irb
    (p := 2) (q := 2) (𝕜 := ℝ) (I := Fin 3) (J := Fin 3) (E := E₃) (F := ℝ)
  let g0 := dEl 2 (by norm_num)
  obtain ⟨M, hM⟩ := Finite.exists_le
    (fun j : Fin (n + 1) => ‖iteratedFDeriv ℝ j g0.jd 0‖)
  let A := C * Real.sqrt (delta ^ 2 / (1 / 2 : ℝ) ^ (2 + n))
  refine ⟨max 1 (D * A + M), le_max_left _ _, ?_⟩
  intro B hB hn q s hs g acP j hj
  let f : E₃ → Fin 3 → Fin 3 → ℝ := fun x a b =>
    g.jd x (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) -
      g0.jd x (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)
  have hf (a b : Fin 3) : Qn ℝ ∞ (fun x => f x a b) 0 :=
    (((g.afL 0).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).sub
      (((g0.afL 0).clm_apply contDiffAt_const).clm_apply
        contDiffAt_const)
  have hb (a b : Fin 3) : ‖iteratedFDeriv ℝ j (fun x => f x a b) 0‖ ≤ A := by
    have he := (acP a b).sub (Filter.EventuallyEq.refl _ _ :
      (fun x : E₃ => btP 2 x
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b))
        =ᶠ[𝓝 (0 : E₃)] _)
    have hd : iteratedFDeriv ℝ j (fun x => f x a b) 0 =
        iteratedFDeriv ℝ j (fun x => vh B (chartAt E₂ q)
          (a4y x + (0, s)) a b -
            btP 2 x
              (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b))
          0 := (he.iteratedFDeriv ℝ j).self_of_nhds
    rw [hd]
    exact hCb delta B hB hn q s hs j hj a b
  have heq : (fun x => ContinuousLinearMap.a77
      (p := 2) (q := 2) (𝕜 := ℝ) (f x)) =
      (fun x => g.jd x - g0.jd x) := by
    funext x
    simpa only [f, EuclideanSpace.basisFun_apply, sub_apply] using
      ContinuousLinearMap.fU2
        (g.jd x - g0.jd x)
  have hbound := hDb j f 0 (fun a b => (hf a b).of_le
    (by exact_mod_cast le_top)) A hb
  rw [heq] at hbound
  change ‖iteratedFDeriv ℝ j (g.jd - g0.jd) 0‖ ≤ _
    at hbound
  rw [iteratedFDeriv_sub_apply
    ((g.afL 0).of_le (by exact_mod_cast le_top))
    ((g0.afL 0).of_le (by exact_mod_cast le_top))] at hbound
  calc
    _ ≤ ‖iteratedFDeriv ℝ j g.jd 0 -
          iteratedFDeriv ℝ j g0.jd 0‖ +
        ‖iteratedFDeriv ℝ j g0.jd 0‖ := norm_le_norm_sub_add _ _
    _ ≤ D * A + M := add_le_add hbound (hM ⟨j, by omega⟩)
    _ ≤ _ := le_max_right _ _
end PoincareMT.nD
end
section
open scoped Manifold ContDiff
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
noncomputable def bTT : n6 →L[ℝ] E₃ :=
  ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ E₂ ℝ)).smulRight
      (EuclideanSpace.single 0 1) +
    ((EuclideanSpace.proj 1).comp (ContinuousLinearMap.fst ℝ E₂ ℝ)).smulRight
      (EuclideanSpace.single 1 1) +
    (ContinuousLinearMap.snd ℝ E₂ ℝ).smulRight (EuclideanSpace.single 2 1)
theorem ps0 (p : n6) :
    bTT p = WithLp.toLp 2 ![p.1 0, p.1 1, p.2] := by
  ext i
  fin_cases i <;> simp [bTT]
theorem wP9 (p : n6) :
    a4y (bTT p) = p := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [a4y,
      gFx, ps0]
  · simp [a4y, ps0]
theorem fVf
    {F : Type*} [Qm F] [Qv ℝ F]
    (f : n6 → F) (s : ℝ) (j : ℕ)
    (hf : Qn ℝ (j : ℕ∞ω)
      (fun x : E₃ => f (a4y x + (0, s))) 0) :
    ‖iteratedFDeriv ℝ j f (0, s)‖ ≤
      ‖iteratedFDeriv ℝ j (fun x : E₃ =>
        f (a4y x + (0, s))) 0‖ *
          ‖bTT‖ ^ j := by
  let F0 := fun x : E₃ => f (a4y x + (0, s))
  have heq : F0 ∘ bTT =
      (fun y : n6 => f (y + (0, s))) := by
    funext y
    simp only [Function.comp_apply, F0, wP9]
  have h := bTT.fVg
    (x := (0 : n6)) (by simpa only [map_zero] using hf)
  rw [heq, iteratedFDeriv_comp_add_right, zero_add, map_zero] at h
  exact h
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
noncomputable def pxh (e : ahQ g)
    {H : ℝ} (hH : 3 ≤ H) :
    Qr (𝓡 3) (𝓡 3) cZ cZ ∞ where
  toFun := amH e (H - 4)
  invFun := amH e (-(H - 4))
  source := aoG e
  target := e.coordinate '' (univ ×ˢ Ioo (H - 1) (H + 1))
  map_source' := by
    rintro _ ⟨z, hz, rfl⟩
    rw [bPY e (H - 4) (show 0 ≤ z.2 by linarith [hz.2.1])]
    exact ⟨(z.1, z.2 + (H - 4)), ⟨mem_univ _, by
      constructor <;> dsimp <;> linarith [hz.2.1, hz.2.2]⟩, rfl⟩
  map_target' := by
    rintro _ ⟨z, hz, rfl⟩
    rw [bPY e (-(H - 4)) (show 0 ≤ z.2 by linarith [hz.2.1])]
    exact ⟨(z.1, z.2 + -(H - 4)), ⟨mem_univ _, by
      constructor <;> dsimp <;> linarith [hz.2.1, hz.2.2]⟩, rfl⟩
  left_inv' := by
    rintro _ ⟨z, hz, rfl⟩
    rw [bPY e (H - 4) (show 0 ≤ z.2 by linarith [hz.2.1]),
      bPY e (-(H - 4))
        (show 0 ≤ z.2 + (H - 4) by linarith [hz.2.1])]
    congr 1
    apply Prod.ext
    · rfl
    · dsimp
      ring
  right_inv' := by
    rintro _ ⟨z, hz, rfl⟩
    rw [bPY e (-(H - 4))
        (show 0 ≤ z.2 by linarith [hz.2.1]),
      bPY e (H - 4)
        (show 0 ≤ z.2 + -(H - 4) by linarith [hz.2.1])]
    congr 1
    apply Prod.ext
    · rfl
    · dsimp
      ring
  open_source := aj6 e
  open_target := ebD e (isOpen_univ.prod isOpen_Ioo)
    (fun z hz => by linarith [hz.2.1])
  contMDiffOn_toFun := lO1 e hH
  contMDiffOn_invFun := by
    rintro _ ⟨z, hz, rfl⟩
    exact (flZ e (-(H - 4))
      (by linarith [hz.2.1]) (by linarith [hz.2.1])).contMDiffWithinAt
theorem w1h (e : ahQ g)
    {H : ℝ} (hH : 3 ≤ H) {x : cZ} (hx : x ∈ aoG e) :
    M10.axQ g (pxh e hH) x =
      M10.axQ g id x := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change g.inner (amH e (H - 4) x)
    (mfderiv (𝓡 3) (𝓡 3) (amH e (H - 4)) x v)
    (mfderiv (𝓡 3) (𝓡 3) (amH e (H - 4)) x w) =
      g.inner x (mfderiv (𝓡 3) (𝓡 3) id x v) (mfderiv (𝓡 3) (𝓡 3) id x w)
  rw [mfderiv_id]
  exact (jP0 e hH hx v w).symm
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
structure c2y {constants : agd}
    (setup : a76 constants) (start nO A eta theta cutoff : ℝ) where
  flow : kW.{u}
  observation : adG flow
  poE : HEq observation.anT setup.anT
  cBO : cbR setup flow observation start nO cutoff
  admissible : ayj flow
  amQ : ai7 flow
  canonical : apl flow (abg observation) nO
  time : ℝ
  cuL : time ∈ flow.lG
  iqv : Nonempty (flow.slice time).carrier
  gEL : time ∈ abg observation
  wFQ : start ≤ time
  jNN : flow.parameters.delta time ≤ cutoff
  cap : Fin (@kW.event flow time cuL iqv).w6
  failure : ¬ @bJn flow observation time cuL
    iqv cap A eta theta
theorem wFV
    {constants : agd} (setup : a76 constants)
    (start nO A eta theta : ℝ)
    (hnot : ¬ ∃ cutoff : ℝ, 0 < cutoff ∧
      ∀ (F : kW.{u}) (O : adG F),
        HEq O.anT setup.anT →
        cbR setup F O start nO cutoff →
        ayj F → ai7 F →
        apl F (abg O) nO →
        ∀ (t : ℝ) (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier],
          t ∈ abg O → start ≤ t → F.parameters.delta t ≤ cutoff →
          ∀ i : Fin (F.event t hT).w6,
            bJn F O t hT i A eta theta)
    (aA4 : ℕ → ℝ) (cJy : ∀ n, 0 < aA4 n) :
    Nonempty (∀ n, c2y.{u} setup start nO A eta theta (aA4 n)) := by
  classical
  have hbad (cutoff : ℝ) (aix : 0 < cutoff) :
      Nonempty (c2y.{u} setup start nO A eta theta cutoff) := by
    by_contra hnone
    apply hnot
    refine ⟨cutoff, aix, ?_⟩
    intro F O oq aSb aGd ab5 ae8 t hT hn auN hstart hdelta i
    by_contra cs0
    exact hnone ⟨⟨F, O, oq, aSb, aGd, ab5, ae8, t, hT, hn,
      auN, hstart, hdelta, i, cs0⟩⟩
  exact ⟨fun n => Classical.choice (hbad (aA4 n) (cJy n))⟩
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
noncomputable def brf
    (e : rJ F C origin scale I U) (f : E → C.carrier)
    (r : ℝ) (hr : r ∈ I) (p : ℝ × E) : E →L[ℝ] E →L[ℝ] ℝ := by
  classical
  exact if hs : scale * (p.1 - origin) ∈ I then
    dcS e f (scale * (p.1 - origin)) hs p.2
  else dcS e f r hr p.2
theorem eTL
    (e : rJ F C origin scale I U) (t : ℝ) :
    origin + (scale * (t - origin)) / scale = t := by
  field_simp [ne_of_gt e.iO]
  ring
theorem pqP
    (e : rJ F C origin scale I U) (B t : ℝ) :
    scale * (t - origin) ∈ Ico 0 B ↔ t ∈ Ico origin (origin + B / scale) := by
  have lB := eTL e t
  constructor
  · intro h
    exact ⟨by linarith [div_nonneg h.1 e.iO.le],
      by linarith [(div_lt_div_iff_of_pos_right e.iO).mpr h.2]⟩
  · intro h
    refine ⟨mul_nonneg e.iO.le (sub_nonneg.mpr h.1), ?_⟩
    apply (div_lt_div_iff_of_pos_right e.iO).mp
    linarith [h.2]
theorem wK2
    (e : rJ F C origin scale I U) {t : ℝ}
    (ht : scale * (t - origin) ∈ I) : t ∈ F.vO := by
  have h := e.afN (mem_image_of_mem (fun s => origin + s / scale) ht)
  rwa [eTL e] at h
theorem wKZ
    (e : rJ F C origin scale I U) (f : E → C.carrier)
    (r : ℝ) (hr : r ∈ I) (s : ℝ) (hs : s ∈ I) (x : E) :
    brf e f r hr (origin + s / scale, x) =
      dcS e f s hs x := by
  have heq : scale * (origin + s / scale - origin) = s := by
    field_simp [ne_of_gt e.iO]
    ring
  have hs' : scale * (origin + s / scale - origin) ∈ I := by rwa [heq]
  simp only [brf, dif_pos hs']
  simp only [heq]
theorem wKO
    (e : rJ F C origin scale I U)
    {f : E → C.carrier} {V : Set E} (hV : IsOpen V)
    (hf : Qf (𝓡 3) (𝓡 3) ∞ f V) (hmap : MapsTo f V U)
    (r : ℝ) (hr : r ∈ I) (t : ℝ) :
    ContDiffOn ℝ ∞ (fun x => brf e f r hr (t, x)) V := by
  by_cases hs : scale * (t - origin) ∈ I
  · simpa only [brf, dif_pos hs] using
      lMr e hV hf hmap _ hs
  · simpa only [brf, dif_neg hs] using
      lMr e hV hf hmap r hr
theorem wKP
    (e : rJ F C origin scale I U) (f : E → C.carrier)
    (r : ℝ) (hr : r ∈ I) (t : ℝ) (x v w : E) :
    brf e f r hr (t, x) v w =
      brf e f r hr (t, x) w v := by
  unfold brf
  split_ifs
  all_goals exact wK4 e f _ _ x v w
theorem wKQ
    (e : rJ F C origin scale I U) (hU : IsOpen U)
    (f : Qr (𝓡 3) (𝓡 3) E C.carrier ∞)
    (hmap : f.target ⊆ U) (r : ℝ) (hr : r ∈ I) (t : ℝ)
    {x : E} (hx : x ∈ f.source) (v : E) (hv : v ≠ 0) :
    0 < brf e f r hr (t, x) v v := by
  unfold brf
  split_ifs
  all_goals exact wK3 e hU f hmap _ _ hx v hv
theorem wK0
    (e : rJ F C origin scale I U)
    {f : E → C.carrier} {V : Set E} (hV : IsOpen V)
    (hf : Qf (𝓡 3) (𝓡 3) ∞ f V) (hmap : MapsTo f V U)
    (r0 : ℝ) (hr0 : r0 ∈ I)
    {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ F.vO)
    (hNo : Disjoint F.lG (Ioc a b))
    (r : ℝ) (hr : r ∈ I) (hr' : origin + r / scale ∈ Icc a b)
    {t : ℝ} (ht : scale * (t - origin) ∈ I) (ht' : t ∈ Icc a b)
    {x : E} (hx : x ∈ V) :
    brf e f r0 hr0 (t, x) =
      ((F.am3 a b hab hJ hNo).flow.metric t).c7
        (((F.am3 a b hab hJ hNo).identify ⟨origin + r / scale, hr'⟩).symm ∘
          e.forward r hr ∘ f) x := by
  have fUX : origin + (scale * (t - origin)) / scale ∈ Icc a b := by
    rwa [eTL e]
  simpa only [brf, dif_pos ht, eTL e]
    using pqS e hV hf hmap hab hJ hNo
      r hr hr' _ ht fUX hx
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
theorem wKU
    (e : rJ F C origin scale I U)
    {f : E → C.carrier} {V : Set E} (hV : IsOpen V)
    (hf : Qf (𝓡 3) (𝓡 3) ∞ f V) (hmap : MapsTo f V U)
    (c : ℝ) (hc : c ∈ I) (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (r : ℝ) (hr : r ∈ I)
    (hr' : origin + r / scale ∈
      Ico (F.event (origin + c / scale) hT).kQ (origin + c / scale))
    {b : ℝ} (hTb : origin + c / scale < b)
    (hJ : Icc (origin + c / scale) b ⊆ F.vO)
    (hNo : Disjoint F.lG (Ioc (origin + c / scale) b))
    (s : ℝ) (hs : s ∈ I) (hs' : origin + s / scale ∈ Icc (origin + c / scale) b)
    {x : E} (hx : x ∈ V) :
    dcS e f s hs x =
      ((F.am3 (origin + c / scale) b hTb hJ hNo).flow.metric
        (origin + s / scale)).c7
          ((F.event (origin + c / scale) hT).abT.map ∘
            ((F.event (origin + c / scale) hT).abr
              ⟨origin + r / scale, hr'⟩).symm ∘ e.forward r hr ∘ f) x := by
  let S := F.am3 (origin + c / scale) b hTb hJ hNo
  have hc' : origin + c / scale ∈ Icc (origin + c / scale) b := ⟨le_rfl, hTb.le⟩
  rw [pqS e hV hf hmap hTb hJ hNo c hc hc' s hs hs' hx]
  apply fUP
  have oC (y : (F.slice (origin + c / scale)).carrier) :
      (S.identify ⟨origin + c / scale, hc'⟩).symm y = y := by
    have h := S.bqI ((S.identify ⟨origin + c / scale, hc'⟩).symm y)
    rw [Diffeomorph.apply_symm_apply] at h
    exact h.symm
  filter_upwards [hV.mem_nhds hx] with y hy
  change (S.identify ⟨origin + c / scale, hc'⟩).symm (e.forward c hc (f y)) = _
  rw [oC]
  exact (e.aY5 c hc hT r hr hr' (f y) (hmap hy)).symm
end PoincareMT.rH
end
section
set_option autoImplicit true
namespace PoincareMT
alias aEY := ac3
alias ppH := d2v
alias byK := asA
alias ppI := c7x
alias iqQ := beT
alias dpM := a0l
alias wHB := gl1
attribute [reducible] aEY byK
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure d7H : Prop where
  pns : ∀ F : kW.{u},
    ∀ C : cBK F,
      ∀ V : cbQ F C,
        Nonempty (jNr F C V)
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
lemma zpf
    (hC : ai0.{u}) (F : bY n M J)
    {T W : ℝ → r6 n M 3} {t : ℝ} (ht : t ∈ interior J)
    (hT : ∀ s, vX (T s))
    (hreg : ∀ (y : M) (X : Fin 3 → (z : M) → Qb (𝓡 n) z),
      (∀ i, Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (T% (X i)) y) →
      Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => T p.1 p.2 (fun i => X i p.2)) (t, y))
    (hW : ∀ (y : M) (z : Fin 3 → Qb (𝓡 n) y),
      Qx (fun s => T s y z) (W t y z) t)
    (x : M) (a b c d : Qb (𝓡 n) x) :
    let D := F.connection t
    let e := (F.metric t).orthonormalBasis x
    deriv (fun s => (F.connection s).j7 (T s) x ![a, b, c, d]) t -
        D.agS (D.j7 (T t)) x ![a, b, c, d] -
        (D.j7 (W t) x ![a, b, c, d] -
          D.j7 (D.agS (T t)) x ![a, b, c, d]) =
      2 * (∑ i, ∑ j, D.jW x a (e i) b (e j) *
        D.j7 (T t) x ![e i, e j, c, d]) +
      2 * (∑ i, ∑ j, D.jW x a (e i) c (e j) *
        D.j7 (T t) x ![e i, b, e j, d]) +
      2 * (∑ i, ∑ j, D.jW x a (e i) d (e j) *
        D.j7 (T t) x ![e i, b, c, e j]) -
      (∑ i, D.e4 x a (e i) * D.j7 (T t) x ![e i, b, c, d]) +
      (∑ j, D.j7 D.v9 x ![a, b, e j] * T t x ![e j, c, d]) +
      (∑ j, D.j7 D.v9 x ![a, c, e j] * T t x ![b, e j, d]) +
      (∑ j, D.j7 D.v9 x ![a, d, e j] * T t x ![b, c, e j]) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let D := F.connection t
  let e := (F.metric t).orthonormalBasis x
  let A := fun q : Qb (𝓡 n) x => deriv (fun s =>
    (F.connection s).connection (FiberBundle.extend (Qa ℝ (Fin n)) q) x) t
  have hD := hC.acO n M (F.metric t) D
  have htime := (F.jMV ht x hT hreg hW a ![b, c, d]).deriv
  have ab7 := D.tz5 hD (hT t) x a b c d
  have aFt (r : Fin 3) : T t x (Function.update ![b, c, d] r (A (![b, c, d] r) a)) =
      ∑ j, (-D.j7 D.v9 x ![a, ![b, c, d] r, e j] -
        D.j7 D.v9 x ![![b, c, d] r, a, e j] +
        D.j7 D.v9 x ![e j, a, ![b, c, d] r]) *
          T t x (Function.update ![b, c, d] r (e j)) := by
    rw [(hT t).dkJ (F.metric t) x ![b, c, d] r (A (![b, c, d] r) a)]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact F.pgE ht hD x a (![b, c, d] r) (e j)
  have hup (w : Qb (𝓡 n) x) :
      Function.update ![b, c, d] 0 w = ![w, c, d] ∧
      Function.update ![b, c, d] 1 w = ![b, w, d] ∧
      Function.update ![b, c, d] 2 w = ![b, c, w] := by
    constructor
    · ext i; fin_cases i <;> simp
    constructor <;> (ext i; fin_cases i <;> simp)
  change _ = D.j7 (W t) x ![a, b, c, d] -
    ∑ r : Fin 3, T t x (Function.update ![b, c, d] r (A (![b, c, d] r) a)) at htime
  simp_rw [aFt] at htime
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    hup, sub_mul, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib] at htime
  dsimp only at ab7 ⊢
  simp only [sub_mul, Finset.sum_sub_distrib] at ab7
  dsimp only [D, e] at htime ab7
  simp only [Matrix.Fin.cons_vecCons, Matrix.head_cons, Matrix.tail_cons] at htime
  linarith only [htime, ab7]
lemma wAQ
    (hC : ai0.{u}) (F : bY n M J)
    {T W : ℝ → r6 n M 3} {t : ℝ} (ht : t ∈ interior J)
    (hT : ∀ s, vX (T s))
    (hreg : ∀ (y : M) (X : Fin 3 → (z : M) → Qb (𝓡 n) z),
      (∀ i, Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (T% (X i)) y) →
      Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => T p.1 p.2 (fun i => X i p.2)) (t, y))
    (hW : ∀ (y : M) (z : Fin 3 → Qb (𝓡 n) y),
      Qx (fun s => T s y z) (W t y z) t)
    (x : M) (a b c d : Qb (𝓡 n) x) :
    let D := F.connection t
    let e := (F.metric t).orthonormalBasis x
    aIL F (fun s => (F.connection s).j7 (T s)) t x ![a, b, c, d] -
      D.j7 (aIL F T t) x ![a, b, c, d] =
      2 * (∑ i, ∑ j, D.jW x a (e i) b (e j) *
        D.j7 (T t) x ![e i, e j, c, d]) +
      2 * (∑ i, ∑ j, D.jW x a (e i) c (e j) *
        D.j7 (T t) x ![e i, b, e j, d]) +
      2 * (∑ i, ∑ j, D.jW x a (e i) d (e j) *
        D.j7 (T t) x ![e i, b, c, e j]) := by
  let D := F.connection t
  let e := (F.metric t).orthonormalBasis x
  have hD := hC.acO n M (F.metric t) D
  have hWs := zo6 hT hreg hW
  have hLs : vX (D.agS (T t)) :=
    (hD.2.2.1 _ _ (hD.2.2.1 _ _ (hT t))).ak7
  have hAs := D.zpd hD (hT t)
  have alz : aIL F T t = fun y z =>
      W t y z + D.aWq (T t) y z - D.agS (T t) y z := by
    funext y z
    exact congrArg (fun q => q + D.aWq (T t) y z -
      D.agS (T t) y z) (hW y z).deriv
  have hder : D.j7 (aIL F T t) x ![a, b, c, d] =
      D.j7 (W t) x ![a, b, c, d] +
        D.j7 (D.aWq (T t)) x ![a, b, c, d] -
        D.j7 (D.agS (T t)) x ![a, b, c, d] := by
    rw [alz, D.cYN (hWs.add hAs) hLs,
      D.crw hWs hAs]
  have hfix := F.zpf hC ht hT hreg hW x a b c d
  have awc := D.zpe hD (hT t) x a ![b, c, d]
  have lzK (w : Qb (𝓡 n) x) :
      Function.update ![b, c, d] 0 w = ![w, c, d] ∧
      Function.update ![b, c, d] 1 w = ![b, w, d] ∧
      Function.update ![b, c, d] 2 w = ![b, c, w] := by
    constructor
    · ext i; fin_cases i <;> simp
    constructor <;> (ext i; fin_cases i <;> simp)
  have lzL (w : Qb (𝓡 n) x) :
      Function.update ![a, b, c, d] 0 w = ![w, b, c, d] ∧
      Function.update ![a, b, c, d] 1 w = ![a, w, c, d] ∧
      Function.update ![a, b, c, d] 2 w = ![a, b, w, d] ∧
      Function.update ![a, b, c, d] 3 w = ![a, b, c, w] := by
    constructor
    · ext i; fin_cases i <;> simp
    constructor
    · ext i; fin_cases i <;> simp
    constructor <;> (ext i; fin_cases i <;> simp)
  have hact : D.aWq (D.j7 (T t)) x ![a, b, c, d] =
      (∑ i, D.e4 x a (e i) * D.j7 (T t) x ![e i, b, c, d]) +
      (∑ i, D.e4 x b (e i) * D.j7 (T t) x ![a, e i, c, d]) +
      (∑ i, D.e4 x c (e i) * D.j7 (T t) x ![a, b, e i, d]) +
      (∑ i, D.e4 x d (e i) * D.j7 (T t) x ![a, b, c, e i]) := by
    unfold aO.aWq
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, lzL]
    rfl
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, lzK, Matrix.Fin.cons_vecCons, Finset.sum_add_distrib] at awc
  dsimp only at hfix ⊢
  change deriv (fun s => (F.connection s).j7 (T s) x ![a, b, c, d]) t +
    D.aWq (D.j7 (T t)) x ![a, b, c, d] -
    D.agS (D.j7 (T t)) x ![a, b, c, d] -
    D.j7 (aIL F T t) x ![a, b, c, d] = _
  rw [hder, hact]
  dsimp only [D, e] at awc ⊢
  simp only [Matrix.head_cons, Matrix.tail_cons] at awc
  linarith only [hfix, awc]
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {k : ℕ}
lemma pmu
    (F : bY n M J) {S T : ℝ → r6 n M k} {t : ℝ}
    (hS : vX (S t)) (hT : vX (T t))
    (hDS : vX ((F.connection t).j7 (S t)))
    (hDT : vX ((F.connection t).j7 (T t)))
    (x : M) (v : Fin k → Qb (𝓡 n) x)
    (hdS : Qg ℝ (fun s => S s x v) t)
    (hdT : Qg ℝ (fun s => T s x v) t) :
    F.aIL (fun s y z => S s y z + T s y z) t x v =
      F.aIL S t x v + F.aIL T t x v := by
  unfold aIL
  have hd := (hdS.hasDerivAt.add hdT.hasDerivAt).deriv
  change deriv (fun s => S s x v + T s x v) t =
    deriv (fun s => S s x v) t + deriv (fun s => T s x v) t at hd
  rw [hd, (F.connection t).hOk hS hT hDS hDT]
  simp only [aO.aWq, mul_add, Finset.sum_add_distrib]
  ring
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {J : Set ℝ}
lemma aO.zo8 {k : ℕ} (D : aO g)
    (T : r6 n M k) (σ : Equiv.Perm (Fin k))
    (x : M) (v : Fin k → Qb (𝓡 n) x) :
    D.aWq (fun y w => T y (w ∘ σ)) x v =
      D.aWq T x (v ∘ σ) := by
  unfold aO.aWq
  rw [← Equiv.sum_comp σ]
  simp only [Function.update_comp_eq_of_injective v σ.injective, Function.comp_apply]
lemma bY.phg {k : ℕ} (F : bY n M J)
    (T : ℝ → r6 n M k) (σ : Equiv.Perm (Fin k))
    (t : ℝ) (x : M) (v : Fin k → Qb (𝓡 n) x) :
    F.aIL (fun s y w => T s y (w ∘ σ)) t x v =
      F.aIL T t x (v ∘ σ) := by
  simp only [bY.aIL, aO.zo8,
    aO.joE]
lemma aO.qjB {k l : ℕ}
    (D : aO g) (S : r6 n M k)
    (T : r6 n M l)
    (x : M) (v : Fin (k + l) → Qb (𝓡 n) x) :
    D.aWq (tensorProduct S T) x v =
      D.aWq S x (fun i => v (Fin.castAdd l i)) *
        T x (fun i => v (Fin.natAdd k i)) +
      S x (fun i => v (Fin.castAdd l i)) *
        D.aWq T x (fun i => v (Fin.natAdd k i)) := by
  have hne (i : Fin k) (j : Fin l) : Fin.castAdd l i ≠ Fin.natAdd k j := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
    omega
  simp only [aO.aWq, tensorProduct, Fin.sum_univ_add,
    Function.update_comp_eq_of_injective' v (Fin.castAdd_injective k l),
    Function.update_comp_eq_of_injective' v (Fin.natAdd_injective l k),
    Function.update_comp_eq_of_forall_ne' v _ (fun j => (hne _ j).symm),
    Function.update_comp_eq_of_forall_ne' v _ (fun i => hne i _),
    Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm]
lemma bY.wmk
    (F : bY n M J)
    {S : ℝ → r6 n M 4}
    {T : ℝ → r6 n M 2} {t : ℝ}
    (hS : vX (S t)) (hT : vX (T t))
    (hDS : vX ((F.connection t).j7 (S t)))
    (hDT : vX ((F.connection t).j7 (T t)))
    (hSt : ∀ y z, Qg ℝ (fun s => S s y z) t)
    (hTt : ∀ y z, Qg ℝ (fun s => T s y z) t)
    (x : M) (a b c d e f : Qb (𝓡 n) x) :
    F.aIL (fun s => tensorProduct (S s) (T s)) t x ![a,b,c,d,e,f] =
      F.aIL S t x ![a,b,c,d] * T t x ![e,f] +
      S t x ![a,b,c,d] * F.aIL T t x ![e,f] -
      2 * ∑ i,
        (F.connection t).j7 (S t) x
          ![(F.metric t).orthonormalBasis x i,a,b,c,d] *
        (F.connection t).j7 (T t) x
          ![(F.metric t).orthonormalBasis x i,e,f] := by
  have hp (s : ℝ) : tensorProduct (S s) (T s) x ![a,b,c,d,e,f] =
      S s x ![a,b,c,d] * T s x ![e,f] := by
    unfold tensorProduct
    congr 1 <;> congr 1 <;> ext i <;> fin_cases i <;> rfl
  have ha := (F.connection t).qjB (S t) (T t)
    x ![a,b,c,d,e,f]
  have hv₁ : (fun i : Fin 4 => ![a,b,c,d,e,f] (Fin.castAdd 2 i)) = ![a,b,c,d] := by
    ext i; fin_cases i <;> rfl
  have hv₂ : (fun i : Fin 2 => ![a,b,c,d,e,f] (Fin.natAdd 4 i)) = ![e,f] := by
    ext i; fin_cases i <;> rfl
  rw [hv₁, hv₂] at ha
  simp only [bY.aIL, hp, deriv_fun_mul (hSt _ _) (hTt _ _), ha,
    aO.tAO _ hS hT hDS hDT]
  ring
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {J : Set ℝ}
lemma aO.zo1
    (D : aO g) (hD : D.adt)
    (T : r6 n M 4) (x : M)
    (u v : Qb (𝓡 n) x) :
    let b := g.orthonormalBasis x
    g.ak7 (D.aWq T) x ![u, v] =
      D.aWq (g.ak7 T) x ![u, v] +
        2 * ∑ i, ∑ j, D.e4 x (b i) (b j) * T x ![b i, b j, u, v] := by
  let b := g.orthonormalBasis x
  have hexpand (a c d e : Qb (𝓡 n) x) :
      D.aWq T x ![a, c, d, e] =
        (∑ j, D.e4 x a (b j) * T x ![b j, c, d, e]) +
        (∑ j, D.e4 x c (b j) * T x ![a, b j, d, e]) +
        (∑ j, D.e4 x d (b j) * T x ![a, c, b j, e]) +
        (∑ j, D.e4 x e (b j) * T x ![a, c, d, b j]) := by
    have hu (w : Qb (𝓡 n) x) :
        Function.update ![a, c, d, e] 0 w = ![w, c, d, e] ∧
        Function.update ![a, c, d, e] 1 w = ![a, w, d, e] ∧
        Function.update ![a, c, d, e] 2 w = ![a, c, w, e] ∧
        Function.update ![a, c, d, e] 3 w = ![a, c, d, w] := by
      constructor
      · ext i; fin_cases i <;> simp
      constructor
      · ext i; fin_cases i <;> simp
      constructor <;> (ext i; fin_cases i <;> simp)
    unfold aO.aWq
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, hu]
    rfl
  have aCw : (∑ i, ∑ j, D.e4 x (b i) (b j) * T x ![b j, b i, u, v]) =
      ∑ i, ∑ j, D.e4 x (b i) (b j) * T x ![b i, b j, u, v] := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [(hD.2.2.2.1 x (b j) (b i) u v).2.2.2]
  dsimp only
  change (∑ i, D.aWq T x ![b i, b i, u, v]) = _
  simp only [hexpand, Finset.sum_add_distrib]
  rw [D.jyR]
  simp only [RiemannianMetric.ak7, Matrix.Fin.cons_vecCons,
    Finset.mul_sum, Finset.sum_add_distrib]
  dsimp only [b] at aCw ⊢
  rw [aCw]
  have hleft : (∑ i, ∑ j, D.e4 x u (b j) * T x ![b i, b i, b j, v]) =
      ∑ j, ∑ i, D.e4 x u (b j) * T x ![b i, b i, b j, v] := Finset.sum_comm
  have hright : (∑ i, ∑ j, D.e4 x v (b j) * T x ![b i, b i, u, b j]) =
      ∑ j, ∑ i, D.e4 x v (b j) * T x ![b i, b i, u, b j] := Finset.sum_comm
  dsimp only [b] at hleft hright
  rw [hleft, hright]
  simp only [← Finset.mul_sum]
  ring
lemma bY.lGM
    (hC : ai0.{u}) (F : bY n M J)
    {T W : ℝ → r6 n M 4} {t : ℝ} (ht : t ∈ interior J)
    (hT : ∀ s, vX (T s))
    (hW : ∀ (y : M) (z : Fin 4 → Qb (𝓡 n) y),
      Qx (fun s => T s y z) (W t y z) t)
    (x : M) (u v : Qb (𝓡 n) x) :
    F.aIL (fun s => (F.metric s).ak7 (T s)) t x ![u, v] =
      (F.metric t).ak7 (F.aIL T t) x ![u, v] := by
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  have hD := hC.acO n M (F.metric t) D
  have htime := (F.dQH ht x hT (hW x) ![u, v]).deriv
  have ab7 := D.odi (hT t) (hD.2.2.1 _ _ (hT t)) x u v
  have hact := D.zo1 hD (T t) x u v
  have htrace : (F.metric t).ak7 (F.aIL T t) x ![u, v] =
      (F.metric t).ak7 (W t) x ![u, v] +
      (F.metric t).ak7 (D.aWq (T t)) x ![u, v] -
      (F.metric t).ak7 (D.agS (T t)) x ![u, v] := by
    simp only [RiemannianMetric.ak7, bY.aIL, (hW _ _).deriv,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rfl
  dsimp only at htime hact
  simp only [Matrix.Fin.cons_vecCons] at htime
  unfold bY.aIL
  rw [htime]
  change _ + D.aWq ((F.metric t).ak7 (T t)) x ![u, v] -
    D.agS ((F.metric t).ak7 (T t)) x ![u, v] = _
  rw [ab7]
  change _ = (F.metric t).ak7 (F.aIL T t) x ![u, v]
  rw [htrace]
  linarith only [hact]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {k : ℕ}
lemma wAJ
    (F : bY n M J) {T : ℝ → r6 n M k}
    {f : ℝ → ℝ} {f' t : ℝ} (hf : Qx f f' t)
    (hT : vX (T t))
    (hDT : vX ((F.connection t).j7 (T t)))
    (x : M) (v : Fin k → Qb (𝓡 n) x)
    (hd : Qg ℝ (fun s => T s x v) t) :
    F.aIL (fun s y z => f s * T s y z) t x v =
      f t * F.aIL T t x v + f' * T t x v := by
  have hact : (F.connection t).aWq (fun y z => f t * T t y z) x v =
      f t * (F.connection t).aWq (T t) x v := by
    simp only [aO.aWq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold aIL
  have hprod := (hf.mul hd.hasDerivAt).deriv
  simp only [Pi.mul_def] at hprod
  rw [hprod, hact,
    (F.connection t).joF hT hDT]
  ring
end PoincareMT.bY
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.ahq
theorem yKw
    {g₀ : k5} {K : agd}
    {S : l5.{u}} {g : RiemannianMetric 3 S.carrier}
    {I : aPV K g} (R : aCQ g₀ I)
    {eta : ℝ} (jh : 0 < eta) (meI : eta < 1)
    (o8 : g₀.s9.radius + 5 < eta⁻¹)
    (f0G : ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, |A i j - if i = j then 1 else 0| ≤ eta) →
        (1 / 2 : ℝ) ≤ Real.sqrt A.det ∧ Real.sqrt A.det ≤ 2)
    (oQ : I.b9.epsilon ≤ K.cBN eta) :
    m7 R.metric
        (closure (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4))) ≤
      ENNReal.ofReal (2 * I.b9.scale ^ 3) *
        m7 g₀.metric (g₀.metric.ball 0 eta⁻¹) := by
  obtain ⟨C⟩ := R.jOw eta jh oQ
  have aor : closure (R.at6 ''
      g₀.metric.ball 0 (g₀.s9.radius + 4)) ⊆
        C.map '' g₀.metric.ball 0 eta⁻¹ :=
    (closure_mono R.lTO).trans
      ((yKx R.metric R.tip
        (mul_pos I.b9.iO (inv_pos.mpr jh))
        (mul_lt_mul_of_pos_left o8 I.b9.iO)).trans C.gE3)
  exact (measure_mono aor).trans
    (yKr C meI f0G
      (jLP g₀.metric 0 eta⁻¹).measurableSet subset_rfl)
set_option backward.isDefEq.respectTransparency false in
theorem yKy (g₀ : k5) :
    ∃ bMJ : ℝ, 0 < bMJ ∧ ∀ K : agd,
      ∃ d : ℝ, 0 < d ∧ d ≤ K.a2X ∧
        ∀ (S : l5.{u}) (g : RiemannianMetric 3 S.carrier)
          (I : aPV K g) (R : aCQ g₀ I),
          I.b9.epsilon ≤ d →
            m7 R.metric
                (closure (R.at6 ''
                  g₀.metric.ball 0 (g₀.s9.radius + 4))) ≤
              ENNReal.ofReal (bMJ * I.b9.scale ^ 3) := by
  obtain ⟨e, he, a7E⟩ := Matrix.yJY (Fin 3)
  let eta : ℝ := min e (min (1 / 2) (g₀.s9.radius + 6)⁻¹)
  have hrad : 0 < g₀.s9.radius + 6 := by
    linarith [g₀.s9.radius_pos]
  have jh : 0 < eta := lt_min he (lt_min (by norm_num) (inv_pos.mpr hrad))
  have meI : eta < 1 :=
    ((min_le_right e _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have cQ : eta ≤ (g₀.s9.radius + 6)⁻¹ :=
    (min_le_right e _).trans (min_le_right _ _)
  have abo : g₀.s9.radius + 6 ≤ eta⁻¹ := by
    simpa only [inv_inv] using
      (inv_le_inv₀ (inv_pos.mpr hrad) jh).mpr cQ
  have o8 : g₀.s9.radius + 5 < eta⁻¹ := by linarith
  have f0G : ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, |A i j - if i = j then 1 else 0| ≤ eta) →
        (1 / 2 : ℝ) ≤ Real.sqrt A.det ∧ Real.sqrt A.det ≤ 2 := by
    intro A hA
    have hc := a7E A (fun i j => by
      have heA := (hA i j).trans (min_le_left e _)
      by_cases hij : i = j
      · simpa only [if_pos hij] using heA
      · simpa only [if_neg hij] using heA)
    have hdec : (fun i j : Fin 3 => Classical.propDecidable (i = j)) =
        (inferInstance : DecidableEq (Fin 3)) := Subsingleton.elim _ _
    have hdet := congrArg (fun d : DecidableEq (Fin 3) =>
      @Matrix.det (Fin 3) d (Fin.fintype 3) ℝ Real.commRing A) hdec
    rw [hdet] at hc
    exact hc
  let V := m7 g₀.metric (g₀.metric.ball 0 eta⁻¹)
  have hV : V ≠ ⊤ := (yKz
    g₀.metric g₀.complete 0 eta⁻¹).ne
  refine ⟨2 * V.toReal + 1, by positivity, ?_⟩
  intro K
  refine ⟨min K.a2X (K.cBN eta),
    lt_min K.eb4 (K.iq3 eta jh), min_le_left _ _, ?_⟩
  intro S g I R oQ
  have hh := I.b9.iO
  have hbound := yKw R jh meI o8 f0G
    (oQ.trans (min_le_right _ _))
  apply hbound.trans
  change ENNReal.ofReal (2 * I.b9.scale ^ 3) * V ≤ _
  calc
    _ = ENNReal.ofReal (2 * I.b9.scale ^ 3 * V.toReal) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * I.b9.scale ^ 3),
        ENNReal.ofReal_toReal hV]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [pow_nonneg hh.le 3])
end PoincareMT.ahq
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal BigOperators
universe u
namespace PoincareMT.ahq
theorem yJt {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (x : M) (r : ℝ) :
    g.ball x r ⊆ connectedComponent x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro y hy
  change Manifold.riemannianEDist (𝓡 n) x y < ENNReal.ofReal r at hy
  obtain ⟨γ, hγx, hγy, hγ, _⟩ := Manifold.exists_lt_of_riemannianEDist_lt hy
  have hc : IsPreconnected (γ '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ hγ.continuousOn
  exact hc.subset_connectedComponent ⟨0, by norm_num, hγx⟩ ⟨1, by norm_num, hγy⟩
theorem meu (F : kW.{u}) {t : ℝ}
    (ht : t ∈ F.vO) : Finite (ConnectedComponents (F.slice t).carrier) := by
  let : CompactSpace (F.slice t).carrier := isCompact_univ_iff.mp (F.aLV t ht)
  let : LocallyConnectedSpace (F.slice t).carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) (F.slice t).carrier
  infer_instance
theorem p6X :
    0 < a3R.toReal / 2 := by
  apply div_pos _ (by norm_num)
  apply ENNReal.toReal_pos
  · exact (Metric.measure_ball_pos volume (0 : Qa ℝ (Fin 3))
      (by norm_num : (0 : ℝ) < 1)).ne'
  · exact measure_ball_lt_top.ne
theorem yJu (F : kW.{u})
    (x : (F.slice 0).carrier) :
    ENNReal.ofReal (a3R.toReal / 2) ≤
      m7 (F.metric 0) (connectedComponent x) := by
  have hball := (F.cJt x).2 1 (by norm_num) le_rfl
  simp only [one_pow, mul_one] at hball
  exact hball.trans (measure_mono (yJt (F.metric 0) x 1))
theorem yJv (F : kW.{u}) :
    (Nat.card (ConnectedComponents (F.slice 0).carrier) : ℝ≥0∞) *
        ENNReal.ofReal (a3R.toReal / 2) ≤
      m7 (F.metric 0) univ := by
  classical
  let : Finite (ConnectedComponents (F.slice 0).carrier) :=
    meu F F.zero_mem
  let : Fintype (ConnectedComponents (F.slice 0).carrier) := Fintype.ofFinite _
  let p : ConnectedComponents (F.slice 0).carrier → (F.slice 0).carrier :=
    fun c => (ConnectedComponents.surjective_coe c).choose
  have hp (c : ConnectedComponents (F.slice 0).carrier) : ConnectedComponents.mk (p c) = c :=
    (ConnectedComponents.surjective_coe c).choose_spec
  let A : ConnectedComponents (F.slice 0).carrier → Set (F.slice 0).carrier :=
    fun c => {x | ConnectedComponents.mk x = c}
  have hA (c : ConnectedComponents (F.slice 0).carrier) : A c = connectedComponent (p c) := by
    change ConnectedComponents.mk ⁻¹' {c} = _
    simpa only [hp c] using (connectedComponents_preimage_singleton (x := p c))
  have hd : Pairwise (fun c d => Disjoint (A c) (A d)) := by
    intro c d hcd
    exact disjoint_left.mpr (fun _ hx hy => hcd (hx.symm.trans hy))
  calc
    _ = ∑ _c : ConnectedComponents (F.slice 0).carrier,
        ENNReal.ofReal (a3R.toReal / 2) := by
      simp [Nat.card_eq_fintype_card, nsmul_eq_mul]
    _ ≤ ∑ c : ConnectedComponents (F.slice 0).carrier,
        m7 (F.metric 0) (A c) := by
      apply Finset.sum_le_sum
      intro c _
      rw [hA]
      exact yJu F (p c)
    _ ≤ _ := sum_measure_le_measure_univ
      (fun c _ => by rw [hA]; exact isClosed_connectedComponent.measurableSet.nullMeasurableSet)
      (fun _ _ _ _ hcd => (hd hcd).aedisjoint)
theorem yJw (V₀ : ℝ≥0∞) (hV₀ : V₀ ≠ ⊤) :
    ∃ n : ℕ, ∀ F : kW.{u},
      m7 (F.metric 0) univ ≤ V₀ →
        Nat.card (ConnectedComponents (F.slice 0).carrier) ≤ n := by
  obtain ⟨n, hn⟩ := exists_nat_ge (V₀.toReal / (a3R.toReal / 2))
  refine ⟨n, fun F hF => ?_⟩
  have hc := ENNReal.toReal_mono hV₀ ((yJv F).trans hF)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal p6X.le] at hc
  have hn' := ((le_div_iff₀ p6X).mpr hc).trans hn
  exact_mod_cast hn'
end PoincareMT.ahq
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ahq
variable {g₀ : k5} {K : agd} {P : aEX}
  {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
set_option backward.isDefEq.respectTransparency false in
theorem yKm
    (E : amG g₀ K P slice metric T) :
    m7 (metric T) (E.abT.map '' interior E.acu) =
      m7 E.ani
        (E.aaA.map '' interior E.acu) := by
  let L := p7g E.aaA E.aBF_open isOpen_univ
  let U := L '' interior E.acu
  let f := E.abT.map ∘ L.symm
  let j := L ∘ E.abT.inverse
  have hs : interior E.acu ⊆ L.source :=
    interior_subset.trans E.bjp
  have hU : IsOpen U := L.isOpen_image_of_subset_source isOpen_interior hs
  have hx (y : E.terminal.carrier) (hy : y ∈ U) : L.symm y ∈ interior E.acu := by
    obtain ⟨x, hx, rfl⟩ := hy
    rwa [L.left_inv (hs hx)]
  have hLd : L.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨E.aaA.agA.mdifferentiableOn (by simp),
      E.aaA.yF.mdifferentiableOn (by simp)⟩
  have hf : Qf (𝓡 3) (𝓡 3) ∞ f U :=
    E.abT.agA.comp
      (E.aaA.yF.mono (subset_univ U))
      (fun y hy => (show L.symm y ∈ E.acu from interior_subset (hx y hy)))
  have hpost : f '' U ⊆ E.at5 := by
    rintro _ ⟨y, hy, rfl⟩
    exact E.abT.aoi.subset
      ⟨L.symm y, interior_subset (hx y hy), rfl⟩
  have hj : Qf (𝓡 3) (𝓡 3) ∞ j (f '' U) :=
    E.aaA.agA.comp (E.abT.yF.mono hpost)
      (fun y hy => E.bjp
        (E.abT.axZ.subset ⟨y, hpost hy, rfl⟩))
  have hleft : LeftInvOn j f U := by
    intro y hy
    change L (E.abT.inverse (E.abT.map (L.symm y))) = y
    rw [E.abT.tA (interior_subset (hx y hy)), L.right_inv (mem_univ y)]
  have d7 (y : E.terminal.carrier) (hy : y ∈ U)
      (a b : Qb (𝓡 3) y) :
      (metric T).inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y a)
        (mfderiv (𝓡 3) (𝓡 3) f y b) = E.ani.inner y a b := by
    have hret : MDifferentiableAt (𝓡 3) (𝓡 3) E.abT.map (L.symm y) :=
      (E.abT.agA.contMDiffAt
        (mem_of_superset (isOpen_interior.mem_nhds (hx y hy)) interior_subset)).mdifferentiableAt
          (by simp)
    have hdf : mfderiv (𝓡 3) (𝓡 3) f y =
        (mfderiv (𝓡 3) (𝓡 3) E.abT.map (L.symm y)).comp
          (mfderiv (𝓡 3) (𝓡 3) L.symm y) :=
      mfderiv_comp y hret (hLd.mdifferentiableAt_symm (mem_univ y))
    have hdi (v : Qb (𝓡 3) y) :
        mfderiv (𝓡 3) (𝓡 3) L (L.symm y)
          (mfderiv (𝓡 3) (𝓡 3) L.symm y v) = v :=
      congrArg (fun D => D v) (hLd.comp_symm_deriv (mem_univ y))
    have hp := E.bTJ (L.symm y) (interior_subset (hx y hy))
      (mfderiv (𝓡 3) (𝓡 3) L.symm y a) (mfderiv (𝓡 3) (𝓡 3) L.symm y b)
    change (metric T).inner (f y)
      (mfderiv (𝓡 3) (𝓡 3) E.abT.map (L.symm y)
        (mfderiv (𝓡 3) (𝓡 3) L.symm y a))
      (mfderiv (𝓡 3) (𝓡 3) E.abT.map (L.symm y)
        (mfderiv (𝓡 3) (𝓡 3) L.symm y b)) =
      E.ani.inner (L (L.symm y))
        (mfderiv (𝓡 3) (𝓡 3) L (L.symm y)
          (mfderiv (𝓡 3) (𝓡 3) L.symm y a))
        (mfderiv (𝓡 3) (𝓡 3) L (L.symm y)
          (mfderiv (𝓡 3) (𝓡 3) L.symm y b)) at hp
    erw [L.right_inv (mem_univ y), hdi a, hdi b] at hp
    erw [hdf]
    exact hp
  let e := meA f j U hU hf hj hleft
    (fun y hy => E.ani.aXJ
      (metric T) y (d7 y hy))
  have hvol := p7h
    E.ani (metric T) e (hf.of_le (by simp)) (hj.of_le (by simp))
    d7 hU.measurableSet (subset_refl U)
  change m7 (metric T) (f '' U) =
    m7 E.ani U at hvol
  have himage : f '' U = E.abT.map '' interior E.acu := by
    change f '' (L '' interior E.acu) = _
    rw [image_image]
    apply image_congr
    intro x hx
    change E.abT.map (L.symm (L x)) = E.abT.map x
    rw [L.left_inv (hs hx)]
  rwa [himage] at hvol
theorem p7c
    (E : amG g₀ K P slice metric T) :
    m7 (metric T) E.at5 =
      m7 E.ani (E.aaA.map '' E.acu) := by
  have hR : E.acu = interior E.acu ∪ frontier E.acu := by
    simpa only [E.bq8.isClosed.closure_eq] using
      closure_eq_interior_union_frontier E.acu
  have hpost : m7 (metric T) (E.abT.map '' E.acu) =
      m7 (metric T) (E.abT.map '' interior E.acu) := by
    apply le_antisymm
    · calc
        _ = m7 (metric T)
            ((E.abT.map '' interior E.acu) ∪
              (E.abT.map '' frontier E.acu)) := by rw [← image_union, ← hR]
        _ ≤ _ + m7 (metric T)
            (E.abT.map '' frontier E.acu) := measure_union_le _ _
        _ = _ := by rw [yKd E, add_zero]
    · exact measure_mono (image_mono interior_subset)
  have yP : m7 E.ani
      (E.aaA.map '' E.acu) = m7 E.ani
        (E.aaA.map '' interior E.acu) := by
    apply le_antisymm
    · calc
        _ = m7 E.ani
            ((E.aaA.map '' interior E.acu) ∪
              (E.aaA.map '' frontier E.acu)) := by rw [← image_union, ← hR]
        _ ≤ _ + m7 E.ani
            (E.aaA.map '' frontier E.acu) := measure_union_le _ _
        _ = _ := by rw [yKc E, add_zero]
    · exact measure_mono (image_mono interior_subset)
  rw [← E.abT.aoi, hpost, yP]
  exact yKm E
end PoincareMT.ahq
end
section
open Set Filter
open scoped Topology ENNReal BigOperators
universe u
namespace PoincareMT.gLi
theorem yJ6
    (F : kW.{u}) (C : cBK F)
    (V : cbQ F C) (sigma : ℝ) (S : Finset ℝ)
    (hS : ∀ T ∈ S, ∃ hT : T ∈ F.lG,
      ∃ hN : Nonempty (F.slice T).carrier,
        letI := hN
        ENNReal.ofReal sigma ≤ (V.fZ8 T hT).loss) :
    ∑ T ∈ S, ENNReal.ofReal (Real.exp (-(6 * T))) * ENNReal.ofReal sigma ≤
      m7 (F.metric 0) univ := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  let b := S.max' hne
  obtain ⟨hb, _hN, _hloss⟩ := hS b (S.max'_mem hne)
  have hb0 : 0 ≤ b := (ahq.j0v F hb).le
  have hJ : Icc 0 b ⊆ F.vO :=
    ahq.gLj F (F.aiI hb)
  have hSI : (S : Set ℝ) ⊆ Ioc 0 b := by
    intro T hTS
    obtain ⟨hT, _hN, _hloss⟩ := hS T hTS
    exact ⟨ahq.j0v F hT, S.le_max' T hTS⟩
  have bqz := ENNReal.p69 6
    (V := fun t => m7 (F.metric t) univ)
    (loss := fun _ => ENNReal.ofReal sigma) S hb0 hSI (by
      intro x hx y hy hxy _hdis
      exact V.jYm x y (hJ hx) (hJ hy) hxy) (by
      intro T hTS
      obtain ⟨hT, hN, bdl⟩ := hS T hTS
      let := hN
      let E := F.event T hT
      let D := V.fZ8 T hT
      have hleft : 𝓝[<] T ≤ 𝓝[F.vO ∩ Iio T] T := by
        rw [← nhdsWithin_Ico_eq_nhdsLT E.ag9]
        exact nhdsWithin_mono _ (fun t ht =>
          ⟨C.jNx T hT ht, ht.2⟩)
      exact ⟨D.bJi, D.dcG.mono_left hleft,
        (add_le_add le_rfl bdl).trans
          (D.iAZ.trans D.aBF_volume_le_left_limit)⟩)
  have hsum := (le_add_of_nonneg_left (bot_le : (0 : ℝ≥0∞) ≤
    ENNReal.ofReal (Real.exp (-(6 * b))) *
      m7 (F.metric b) univ)).trans bqz
  simpa only [mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] using hsum
end PoincareMT.gLi
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter VectorField
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem n92 (D : aO g)
    (e : Qq (Qa ℝ (Fin n)) M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) (hx0 : x ≠ 0)
    (afr : ∀ v : Qa ℝ (Fin n),
      g.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) = inner ℝ x v) :
    g.inner (e x) (D.gradient (fun y => ‖e.symm y‖) (e x))
      (D.gradient (fun y => ‖e.symm y‖) (e x)) = 1 := by
  rw [D.jgl e he hei hx hx0 afr]
  simp only [map_smul, smul_apply, smul_eq_mul, afr, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hx0]
theorem tqK (D : aO g)
    (e : Qq (Qa ℝ (Fin n)) M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) (hx0 : x ≠ 0)
    (afr : ∀ᶠ y in 𝓝 x, ∀ v : Qa ℝ (Fin n),
      g.inner (e y) (mfderiv (𝓡 n) (𝓡 n) e y y)
        (mfderiv (𝓡 n) (𝓡 n) e y v) = inner ℝ y v) :
    D.laplacian (fun y => ‖e.symm y‖) (e x) =
      ((n : ℝ) - 1) / ‖x‖ +
        fderiv ℝ (g.zR e) x x /
          (‖x‖ * g.zR e x) := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ := g.aFq
    (he.contMDiffAt (e.open_source.mem_nhds hx)) (hD.mfderiv_injective hx)
  have hu : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => ‖e.symm y‖) (e x) := by
    have hn := (contDiffAt_norm ℝ
      (show e.symm (e x) ≠ 0 by simpa only [e.left_inv hx] using hx0) (n := ∞)).contMDiffAt
    exact hn.comp (e x) (hei.contMDiffAt (e.open_target.mem_nhds (e.map_source hx)))
  have oR : mpullback (𝓡 n) (𝓡 n) e
      (D.gradient (fun y => ‖e.symm y‖)) =ᶠ[𝓝 x]
        (fun y : Qa ℝ (Fin n) => ‖y‖⁻¹ • y) := by
    filter_upwards [e.open_source.mem_nhds hx, eventually_ne_nhds hx0, afr]
      with y hy hy0 hgy
    rw [mpullback, D.jgl e he hei hy hy0 hgy]
    exact (show (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible from
      ⟨hD.mfderiv hy, rfl⟩).inverse_apply_self _
  have aqc (i : Fin n) :
      (fun y => g.zR e y * WithLp.ofLp
        (mpullback (𝓡 n) (𝓡 n) e (D.gradient (fun z => ‖e.symm z‖)) y) i) =ᶠ[𝓝 x]
      (fun y => (g.zR e y / ‖y‖) * WithLp.ofLp y i) := by
    filter_upwards [oR] with y hy
    rw [hy]
    simp [div_eq_mul_inv, mul_assoc]
  have ab7 := D.e9Q e he hei hx hu
  simp_rw [(aqc _).fderiv_eq] at ab7
  rw [sIw (hρ.1.differentiableAt (by simp)) hx0] at ab7
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  apply (mul_left_inj' hρ.2.ne').mp
  calc
    D.laplacian (fun y => ‖e.symm y‖) (e x) * g.zR e x =
        fderiv ℝ (g.zR e) x x / ‖x‖ +
          ((n : ℝ) - 1) * g.zR e x / ‖x‖ := by
      simpa only [mul_comm] using ab7
    _ = (((n : ℝ) - 1) / ‖x‖ +
        fderiv ℝ (g.zR e) x x /
          (‖x‖ * g.zR e x)) * g.zR e x := by
      field_simp [hρ.2.ne']
      ring
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tqL (g : RiemannianMetric n M)
    {e f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (h : e =ᶠ[𝓝 x] f) : g.zR e =ᶠ[𝓝 x] g.zR f := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  change e =ᶠ[𝓝 y] f at hy
  unfold zR
  rw [hy.mfderiv_eq, hy.self_of_nhds]
theorem jgk (g : RiemannianMetric n M) (D : aO g)
    {e : Qa ℝ (Fin n) → M}
    (B : Qq (Qa ℝ (Fin n)) M)
    (heB : EqOn e B B.source)
    (hB : Qf (𝓡 n) (𝓡 n) ∞ B B.source)
    (hBi : Qf (𝓡 n) (𝓡 n) ∞ B.symm B.target)
    {v : Qa ℝ (Fin n)} (hv : v ∈ B.source) (hv0 : v ≠ 0)
    (afr : ∀ w : Qa ℝ (Fin n),
      g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v v)
        (mfderiv (𝓡 n) (𝓡 n) e v w) = inner ℝ v w) :
    g.inner (e v) (D.gradient (fun y => ‖B.symm y‖) (e v))
      (D.gradient (fun y => ‖B.symm y‖) (e v)) = 1 := by
  have hlocal : e =ᶠ[𝓝 v] B :=
    Filter.eventuallyEq_of_mem (B.open_source.mem_nhds hv) heB
  rw [hlocal.mfderiv_eq, heB hv] at afr
  rw [heB hv]
  exact D.n92 B hB hBi hv hv0 afr
theorem tqM (g : RiemannianMetric n M) (D : aO g)
    {e : Qa ℝ (Fin n) → M}
    (B : Qq (Qa ℝ (Fin n)) M)
    (heB : EqOn e B B.source)
    (hB : Qf (𝓡 n) (𝓡 n) ∞ B B.source)
    (hBi : Qf (𝓡 n) (𝓡 n) ∞ B.symm B.target)
    {x : Qa ℝ (Fin n)} (hx : x ∈ B.source) (hx0 : x ≠ 0)
    (afr : ∀ᶠ y in 𝓝 x, ∀ v : Qa ℝ (Fin n),
      g.inner (e y) (mfderiv (𝓡 n) (𝓡 n) e y y)
        (mfderiv (𝓡 n) (𝓡 n) e y v) = inner ℝ y v) :
    D.laplacian (fun y => ‖B.symm y‖) (e x) =
      ((n : ℝ) - 1) / ‖x‖ + fderiv ℝ (g.zR e) x x /
        (‖x‖ * g.zR e x) := by
  have hlocal : e =ᶠ[𝓝 x] B :=
    Filter.eventuallyEq_of_mem (B.open_source.mem_nhds hx) heB
  have tqN : ∀ᶠ y in 𝓝 x, ∀ v : Qa ℝ (Fin n),
      g.inner (B y) (mfderiv (𝓡 n) (𝓡 n) B y y)
        (mfderiv (𝓡 n) (𝓡 n) B y v) = inner ℝ y v := by
    filter_upwards [eventually_eventually_nhds.mpr hlocal, afr] with y hy hgy
    change e =ᶠ[𝓝 y] B at hy
    rw [hy.mfderiv_eq, hy.self_of_nhds] at hgy
    exact hgy
  have hdensity := g.tqL hlocal
  rw [heB hx, D.tqK B hB hBi hx hx0 tqN,
    hdensity.fderiv_eq, hdensity.self_of_nhds]
end PoincareMT.RiemannianMetric
end
end
section
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter VectorField
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem kVh (D : aO g)
    {X Y : (x : M) → Qb (𝓡 n) x} {x : M}
    (hX : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (v : Qb (𝓡 n) x) :
    D.connection (D.aiR X Y) x v -
      D.connection (D.aiR Y X) x v =
        D.connection (mlieBracket (𝓡 n) X Y) x v := by
  have hXY := D.aPr hX hY
  have hYX := D.aPr hY hX
  have heq : D.aiR X Y - D.aiR Y X =ᶠ[𝓝 x]
      mlieBracket (𝓡 n) X Y := by
    filter_upwards [bHI hX,
      bHI hY] with y hyX hyY
    exact D.cqV hyX hyY
  have hc := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hXY.sub_section hYX).mdifferentiableAt (by simp))
    ((cqZ hX hY).mdifferentiableAt (by simp)) (by simp) heq
  rw [D.glD (hXY.mdifferentiableAt (by simp))
    (hYX.mdifferentiableAt (by simp))] at hc
  exact congrArg (fun L => L v) hc
theorem txw (D : aO g)
    {X Y Z : (x : M) → Qb (𝓡 n) x} {x : M}
    (hX : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x) :
    D.abO X Y Z x + D.abO Y Z X x +
      D.abO Z X Y x = 0 := by
  have d1 := kVh D hY hZ (X x)
  have d2 := kVh D hZ hX (Y x)
  have d3 := kVh D hX hY (Z x)
  have t1 := D.cqV (hX.mdifferentiableAt (by simp))
    ((cqZ hY hZ).mdifferentiableAt (by simp))
  have t2 := D.cqV (hY.mdifferentiableAt (by simp))
    ((cqZ hZ hX).mdifferentiableAt (by simp))
  have t3 := D.cqV (hZ.mdifferentiableAt (by simp))
    ((cqZ hX hY).mdifferentiableAt (by simp))
  have : Qe (𝓡 n) (minSmoothness ℝ 3) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : Qe (𝓡 n) 3 M)
  have hj := leibniz_identity_mlieBracket_apply (I := 𝓡 n)
    (hX.of_le (show minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) by
      rw [minSmoothness_of_isRCLikeNormedField]; norm_cast))
    (hY.of_le (show minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) by
      rw [minSmoothness_of_isRCLikeNormedField]; norm_cast))
    (hZ.of_le (show minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) by
      rw [minSmoothness_of_isRCLikeNormedField]; norm_cast))
  have hn : mlieBracket (𝓡 n) Y (mlieBracket (𝓡 n) X Z) x =
      -mlieBracket (𝓡 n) Y (mlieBracket (𝓡 n) Z X) x := by
    rw [mlieBracket_swap (V := X) (W := Z)]
    rw [show -mlieBracket (𝓡 n) Z X = (-1 : ℝ) • mlieBracket (𝓡 n) Z X by simp]
    rw [mlieBracket_const_smul_right
      ((cqZ hZ hX).mdifferentiableAt (by simp))]
    simp
  rw [hn, mlieBracket_swap_apply (V := mlieBracket (𝓡 n) X Y) (W := Z)] at hj
  unfold aiR at d1 d2 d3 t1 t2 t3
  unfold abO
  linear_combination (norm := abel) d1 + d2 + d3 + t1 + t2 + t3 + hj
theorem hi5₉₉ (D : aO g) (x : M)
    (u v w : Qb (𝓡 n) x) :
    D.curvature x u v w + D.curvature x v w u + D.curvature x w u v = 0 := by
  exact D.txw
    (FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) u)
    (FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) v)
    (FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) w)
theorem kIc (D : aO g) (x : M)
    (v u w : Qb (𝓡 n) x) :
    g.inner x (D.emY x v u) w =
      g.inner x u (D.emY x v w) := by
  have hb := congrArg (fun z => g.inner x z v) (D.hi5₉₉ x u v w)
  simp only [map_add, add_apply, map_zero, zero_apply] at hb
  change D.jW x u v w v = g.inner x u (D.curvature x w v v)
  rw [g.symm x u]
  change D.jW x u v w v = D.jW x w v u v
  change D.jW x u v v w + D.jW x v w v u +
    D.jW x w u v v = 0 at hb
  rw [D.ayW x u v v w,
    D.awa x v w v u,
    D.ayW x w v v u,
    D.cGe] at hb
  linarith
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private theorem s1R
    (L : Qa ℝ (Fin n) →L[ℝ] ℝ) (v : Qa ℝ (Fin n)) :
    L v = ∑ i, L (EuclideanSpace.basisFun (Fin n) ℝ i) * v i := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr v)
  simpa only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    mul_comm] using h.symm
theorem s1S (D : aO g)
    {V : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin n)} (hV : Qg ℝ V x) :
    LinearMap.trace ℝ (Qa ℝ (Fin n)) (D.connection V x).toLinearMap =
      ∑ i, (fderiv ℝ V x (EuclideanSpace.basisFun (Fin n) ℝ i)) i +
        ∑ i, (D.aeZ (EuclideanSpace.basisFun (Fin n) ℝ i)
          (V x) x) i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  change (∑ i, WithLp.ofLp (show EuclideanSpace ℝ (Fin n) from
    D.connection V x (EuclideanSpace.basisFun (Fin n) ℝ i)) i) = _
  simp_rw [D.buP hV]
  simpa using Finset.sum_add_distrib
    (s := Finset.univ)
    (f := fun i => (fderiv ℝ V x (EuclideanSpace.basisFun (Fin n) ℝ i)) i)
    (g := fun i => (D.aeZ (EuclideanSpace.basisFun (Fin n) ℝ i)
      (V x) x) i)
theorem s1T (D : aO g)
    {V : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin n)} (hV : Qg ℝ V x) :
    g.zR id x *
        LinearMap.trace ℝ (Qa ℝ (Fin n)) (D.connection V x).toLinearMap =
      ∑ i, fderiv ℝ (fun y => g.zR id y * WithLp.ofLp (V y) i)
        x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  have jD : Qg ℝ (g.zR id) x :=
    (g.aFq (f := id) contMDiffAt_id
      (by simpa using Function.injective_id)).1.differentiableAt (by simp)
  have aqc (i : Fin n) :
      fderiv ℝ (fun y => g.zR id y * WithLp.ofLp (V y) i)
        x (EuclideanSpace.basisFun (Fin n) ℝ i) =
      fderiv ℝ (g.zR id) x (EuclideanSpace.basisFun (Fin n) ℝ i) *
        WithLp.ofLp (V x) i + g.zR id x *
          WithLp.ofLp (fderiv ℝ V x (EuclideanSpace.basisFun (Fin n) ℝ i)) i := by
    have hp := (EuclideanSpace.proj i).hasFDerivAt.comp x hV.hasFDerivAt
    have h := congrArg (fun L : Qa ℝ (Fin n) →L[ℝ] ℝ =>
      L (EuclideanSpace.basisFun (Fin n) ℝ i)) (jD.hasFDerivAt.mul hp).fderiv
    simpa only [Pi.mul_def, Function.comp_def, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, EuclideanSpace.coe_proj,
      mul_comm, add_comm] using! h
  simp_rw [aqc]
  rw [Finset.sum_add_distrib, ← s1R, ← Finset.mul_sum,
    D.nSa, D.s1S hV]
  ring
private theorem s1U
    (f : Qa ℝ (Fin n) → ℝ) :
    (∫ x, f x ∂g.e6) = ∫ x, f x * g.zR id x := by
  have hvol : g.e6 =
      volume.withDensity (fun x => ENNReal.ofReal (g.zR id x)) := by
    simpa using g.dxu
      (OpenPartialHomeomorph.refl (Qa ℝ (Fin n))) contMDiffOn_id contMDiffOn_id
  have hs (x : Qa ℝ (Fin n)) := g.aFq
    (f := id) (x := x) contMDiffAt_id (by simpa using Function.injective_id)
  have hm : Measurable (fun x => ENNReal.ofReal (g.zR id x)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (continuous_iff_continuousAt.mpr (fun x => (hs x).1.continuousAt)).measurable
  rw [hvol, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hs _).2.le, smul_eq_mul, mul_comm]
private theorem s1V
    {f : Qa ℝ (Fin n) → ℝ} (hf : Ql ℝ 1 f)
    (hc : Qh f) (v : Qa ℝ (Fin n)) :
    (∫ x, fderiv ℝ f x v) = 0 := by
  have hi : Integrable (fun x => fderiv ℝ f x v) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : Qa ℝ (Fin n) => (1 : ℝ)) (g := f) (v := v)
    (by simp) (by simpa using hi)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const 1) (fun x _ => hf.differentiable one_ne_zero x)
  simpa using h
theorem n0q (D : aO g)
    {V : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hV : Ql ℝ 1 V) (hc : Qh V) :
    (∫ x, LinearMap.trace ℝ (Qa ℝ (Fin n))
      (D.connection V x).toLinearMap ∂g.e6) = 0 := by
  let F : Fin n → Qa ℝ (Fin n) → ℝ :=
    fun i x => g.zR id x * WithLp.ofLp (V x) i
  have hF (i : Fin n) : Ql ℝ 1 (F i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have jD := (g.aFq (f := id) (x := x) contMDiffAt_id
      (by simpa using Function.injective_id)).1
    have hp := (EuclideanSpace.proj i).contDiff.contDiffAt.comp x hV.contDiffAt
    exact (jD.of_le (by simp)).mul hp
  have hFc (i : Fin n) : Qh (F i) := by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    by_contra hx'
    exact hx (by simp [F, image_eq_zero_of_notMem_tsupport hx'])
  rw [s1U]
  simp_rw [mul_comm _ (g.zR id _),
    D.s1T (hV.differentiable one_ne_zero _)]
  change (∫ x, ∑ i, fderiv ℝ (F i) x (EuclideanSpace.basisFun (Fin n) ℝ i)) = 0
  rw [integral_finsetSum _ (fun i _ =>
    (((hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hFc i).fderiv_apply ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)))]
  simp_rw [s1V (hF _) (hFc _)]
  simp
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem bgB
    (D : aO g) (D' : aO h)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) (u v : Qb (𝓡 n) x) :
    D.e4 x u v = D'.e4 (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) := by
  let e : Qb (𝓡 n) x ≃ₗ[ℝ] Qb (𝓡 n) (f x) :=
    LinearEquiv.ofBijective (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
      (g.aXJ h x (fun a b => (d7 x hx a b).symm))
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let e' := e.isometryOfInner (fun a b => (d7 x hx a b).symm)
  have htrace := bRM
    (D'.a3N (f x) (e u) (e v))
    ((g.orthonormalBasis x).map e') (h.orthonormalBasis (f x))
  change (∑ i, D'.jW (f x)
      (e (g.orthonormalBasis x i)) (e u) (e (g.orthonormalBasis x i)) (e v)) =
    ∑ i, D'.jW (f x)
      (h.orthonormalBasis (f x) i) (e u) (h.orthonormalBasis (f x) i) (e v) at htrace
  have hswap (a b : Qb (𝓡 n) (f x)) :
      D'.jW (f x) a (e u) b (e v) =
        D'.jW (f x) (e u) a (e v) b := by
    rw [D'.awa, D'.ayW, neg_neg]
  simp_rw [hswap] at htrace
  have kq (a b c d : Qb (𝓡 n) x) :
      D'.jW (f x) (e a) (e b) (e c) (e d) =
        D.jW x a b c d :=
    (D.bdj D' hU hf d7 hx a b c d).symm
  simp_rw [kq] at htrace
  simpa only [e4, e, LinearEquiv.ofBijective_apply,
    ContinuousLinearMap.coe_coe] using htrace
theorem sre
    (D : aO g) (D' : aO h)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    {x : M} (hx : x ∈ U)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    (u v : Qb (𝓡 n) x) :
    D.e4 x u v = D'.e4 (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) := by
  obtain ⟨V, asj, hVo, hxV⟩ := mem_nhds_iff.mp d7
  exact D.bgB D' (hU.inter hVo)
    (hf.mono inter_subset_left) (fun y hy => asj hy.2) ⟨hx, hxV⟩ u v
end PoincareMT.aO
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem cyk
    (D : aO g) (D' : aO h)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) (u v : Qb (𝓡 n) x) :
    D.oH x u v = D'.oH (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) := by
  unfold oH
  rw [D.bdj D' hU hf d7 hx,
    d7 x hx u u, d7 x hx v v, d7 x hx u v]
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle
private theorem tpl {X : Type*} [PseudoEMetricSpace X]
    {γ : ℝ → X} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hγ : Qu γ (Icc a b))
    (hlocal : ∀ x ∈ Ico a b, ∀ᶠ z in 𝓝[>] x,
      edist (γ x) (γ z) ≤ ENNReal.ofReal (K * (z - x))) :
    edist (γ a) (γ b) ≤ ENNReal.ofReal (K * (b - a)) := by
  let S := {x : ℝ | edist (γ a) (γ x) ≤ ENNReal.ofReal (K * (x - a))}
  have hclosed : IsClosed (S ∩ Icc a b) := by
    have hc : Qu (fun x => (edist (γ a) (γ x),
        ENNReal.ofReal (K * (x - a)))) (Icc a b) :=
      (continuous_edist.comp_continuousOn (continuousOn_const.prodMk hγ)).prodMk
        (ENNReal.continuous_ofReal.comp (continuous_const.mul
          (continuous_id.sub continuous_const))).continuousOn
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc
      OrderClosedTopology.isClosed_le'
  have ha : a ∈ S := by simp [S]
  apply hclosed.Icc_subset_of_forall_exists_gt ha ?_ ⟨hab, le_rfl⟩
  intro x hx y hy
  obtain ⟨z, hz, tpm⟩ :=
    ((show ∀ᶠ z in 𝓝[>] x, z ∈ Ioc x y from Ioc_mem_nhdsGT hy).and
      (hlocal x hx.2)).exists
  refine ⟨z, ?_, hz⟩
  change edist (γ a) (γ z) ≤ ENNReal.ofReal (K * (z - a))
  calc
    edist (γ a) (γ z) ≤ edist (γ a) (γ x) + edist (γ x) (γ z) :=
      edist_triangle _ _ _
    _ ≤ ENNReal.ofReal (K * (x - a)) + ENNReal.ofReal (K * (z - x)) :=
      add_le_add hx.1 tpm
    _ = ENNReal.ofReal (K * (z - a)) := by
      rw [← ENNReal.ofReal_add (mul_nonneg hK (sub_nonneg.mpr hx.2.1))
        (mul_nonneg hK (sub_nonneg.mpr hz.1.le))]
      congr 1
      ring
private theorem tpn {X : Type*} [PseudoEMetricSpace X]
    {γ : ℝ → X} {s : Set ℝ} {C : ℝ}
    (hlocal : ∀ x ∈ s, ∀ᶠ z in 𝓝[s] x,
      edist (γ x) (γ z) ≤ ENNReal.ofReal (C * |z - x|)) :
    Qu γ s := by
  intro x hx
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  have hc : Tendsto (fun z : ℝ => ENNReal.ofReal (C * |z - x|))
      (𝓝[s] x) (𝓝 0) := by
    have hcont : Qw (fun z : ℝ => ENNReal.ofReal (C * |z - x|)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul
        (continuous_id.sub continuous_const).abs)
    simpa using (hcont.tendsto x).mono_left (show 𝓝[s] x ≤ 𝓝 x from nhdsWithin_le_nhds)
  filter_upwards [hlocal x hx, (tendsto_order.mp hc).2 ε hε] with z hz hεz
  exact (edist_comm _ _).trans_le hz |>.trans_lt hεz
private theorem tpo {X : Type*} [PseudoEMetricSpace X]
    {γ : ℝ → X} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hlocal : ∀ K : ℝ, C < K → ∀ x ∈ Icc a b, ∀ᶠ z in 𝓝[Icc a b] x,
      edist (γ x) (γ z) ≤ ENNReal.ofReal (K * |z - x|)) :
    edist (γ a) (γ b) ≤ ENNReal.ofReal (C * (b - a)) := by
  have hγ : Qu γ (Icc a b) :=
    tpn (hlocal (C + 1) (by linarith))
  have bKL : ∀ K : ℝ, C < K →
      edist (γ a) (γ b) ≤ ENNReal.ofReal (K * (b - a)) := by
    intro K hK
    apply tpl hab (hC.trans hK.le) hγ
    intro x hx
    have hloc := (hlocal K hK x ⟨hx.1, hx.2.le⟩).filter_mono
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem hx))
    filter_upwards [hloc, eventually_mem_nhdsWithin] with z hz hzx
    simpa only [abs_of_nonneg (sub_nonneg.mpr (le_of_lt (show x < z from hzx)))] using hz
  have hcont : Qw (fun K : ℝ => ENNReal.ofReal (K * (b - a))) :=
    ENNReal.continuous_ofReal.comp (continuous_id.mul continuous_const)
  apply ge_of_tendsto ((hcont.tendsto C).mono_left
    (show 𝓝[>] C ≤ 𝓝 C from nhdsWithin_le_nhds))
  filter_upwards [eventually_mem_nhdsWithin] with K hK
  exact bKL K hK
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem em5 (g : RiemannianMetric n M)
    {γ : ℝ → M} {I : Set ℝ} (hI : IsOpen I)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I)
    {a b K : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ I)
    (oM : ∀ u ∈ Icc a b, g.cV (γ u)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1) ≤ K) :
    g.edist (γ a) (γ b) ≤ ENNReal.ofReal (K * (b - a)) := by
  have hc := (g.enz hI hγ).mono hsub
  apply (g.eIb hab
    ((hγ.mono hsub).of_le (by simp)) hc).trans
  apply ENNReal.ofReal_le_ofReal
  have hi := intervalIntegral.integral_mono_on hab
    (hc.intervalIntegrable_of_Icc hab)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => K) volume a b) oM
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hi
theorem jne (g : RiemannianMetric n M)
    {γ : ℝ → M} {I : Set ℝ} (hI : IsOpen I)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I)
    {x K : ℝ} (hx : x ∈ I)
    (hK : g.cV (γ x) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ x 1) < K) :
    ∀ᶠ z in 𝓝 x, g.edist (γ x) (γ z) ≤ ENNReal.ofReal (K * |z - x|) := by
  have hc := (g.enz hI hγ x hx).continuousAt
    (hI.mem_nhds hx)
  have hn : I ∩ {z | g.cV (γ z)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ z 1) < K} ∈ 𝓝 x :=
    inter_mem (hI.mem_nhds hx) (hc.preimage_mem_nhds (Iio_mem_nhds hK))
  obtain ⟨a, b, aga, hint⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  filter_upwards [isOpen_Ioo.mem_nhds aga] with z hz
  rcases le_total x z with hxz | hzx
  · have hsub : Icc x z ⊆ Ioo a b := fun u hu =>
      ⟨aga.1.trans_le hu.1, hu.2.trans_lt hz.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hxz)]
    exact g.em5 hI hγ hxz (fun _ hu => (hint (hsub hu)).1)
      (fun _ hu => (hint (hsub hu)).2.le)
  · have hsub : Icc z x ⊆ Ioo a b := fun u hu =>
      ⟨hz.1.trans_le hu.1, hu.2.trans_lt aga.2⟩
    have hbound := g.em5 hI hγ hzx
      (fun _ hu => (hint (hsub hu)).1) (fun _ hu => (hint (hsub hu)).2.le)
    have hsym : g.edist (γ x) (γ z) = g.edist (γ z) (γ x) := by
      let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      exact Manifold.riemannianEDist_comm
    rw [hsym, abs_of_nonpos (sub_nonpos.mpr hzx)]
    convert hbound using 1
    congr 1
    ring
end PoincareMT.RiemannianMetric
theorem PoincareMT.RiemannianMetric.nX9
    {n : ℕ} {M : Type*} [Qc M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M)
    {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (q : ℝ → ℝ) (hq : Qu q (Icc a b))
    (fb3 fb4 : ℝ → M) {eI6 eI7 : Set ℝ}
    (gnX : IsOpen eI6) (dkz : IsOpen eI7)
    (n9y : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ fb3 eI6)
    (n9z : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ fb4 eI7)
    (crp : ∀ t ∈ Icc a b, q t ≤ 0 → t ∈ eI6)
    (dNe : ∀ t ∈ Icc a b, 0 ≤ q t → t ∈ eI7)
    (heq : ∀ t ∈ Icc a b, q t = 0 → fb3 t = fb4 t)
    (gnY : ∀ t ∈ Icc a b, q t ≤ 0 →
      g.cV (fb3 t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) fb3 t 1) ≤ C)
    (gnZ : ∀ t ∈ Icc a b, 0 ≤ q t →
      g.cV (fb4 t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) fb4 t 1) ≤ C) :
    let γ := fun t => if q t ≤ 0 then fb3 t else fb4 t
    g.edist (γ a) (γ b) ≤ ENNReal.ofReal (C * (b - a)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  dsimp only
  apply tpo (γ := fun t => if q t ≤ 0 then fb3 t else fb4 t) hab hC
  intro K hK x hx
  change ∀ᶠ z in 𝓝[Icc a b] x,
    g.edist (if q x ≤ 0 then fb3 x else fb4 x)
      (if q z ≤ 0 then fb3 z else fb4 z) ≤ ENNReal.ofReal (K * |z - x|)
  by_cases hxneg : q x < 0
  · have hsign : ∀ᶠ z in 𝓝[Icc a b] x, q z < 0 :=
      (hq x hx) (Iio_mem_nhds hxneg)
    have hbound := (g.jne gnX n9y
      (crp x hx hxneg.le) ((gnY x hx hxneg.le).trans_lt hK)).filter_mono
      (show 𝓝[Icc a b] x ≤ 𝓝 x from nhdsWithin_le_nhds)
    filter_upwards [hsign, hbound] with z hz kTN
    simpa only [if_pos hxneg.le, if_pos hz.le] using kTN
  · by_cases hxpos : 0 < q x
    · have hsign : ∀ᶠ z in 𝓝[Icc a b] x, 0 < q z :=
        (hq x hx) (Ioi_mem_nhds hxpos)
      have hbound := (g.jne dkz n9z
        (dNe x hx hxpos.le) ((gnZ x hx hxpos.le).trans_lt hK)).filter_mono
        (show 𝓝[Icc a b] x ≤ 𝓝 x from nhdsWithin_le_nhds)
      filter_upwards [hsign, hbound] with z hz kTN
      simpa only [if_neg (not_le.mpr hxpos), if_neg (not_le.mpr hz)] using kTN
    · have amE : q x = 0 := le_antisymm (not_lt.mp hxpos) (not_lt.mp hxneg)
      have tpp := (g.jne gnX n9y
        (crp x hx amE.le) ((gnY x hx amE.le).trans_lt hK)).filter_mono
        (show 𝓝[Icc a b] x ≤ 𝓝 x from nhdsWithin_le_nhds)
      have hG5 := (g.jne dkz n9z
        (dNe x hx amE.ge) ((gnZ x hx amE.ge).trans_lt hK)).filter_mono
        (show 𝓝[Icc a b] x ≤ 𝓝 x from nhdsWithin_le_nhds)
      filter_upwards [tpp, hG5] with z hn hp
      by_cases hz : q z ≤ 0
      · simpa only [if_pos amE.le, if_pos hz] using hn
      · simpa only [if_pos amE.le, if_neg hz, heq x hx amE] using hp
end
section
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem eo7
    (g : RiemannianMetric n M) {γ : ℝ → M} {I : Set ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hI : IsOpen I) (hsub : Icc a b ⊆ I)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I)
    (_hC : 0 ≤ C)
    (oM : ∀ t ∈ Icc a b,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) ≤ C) :
    g.edist (γ a) (γ b) ≤ ENNReal.ofReal (C * (b - a)) := by
  have hbase := g.eIb hab
    ((hγ.mono hsub).of_le (by simp))
    ((g.enz hI hγ).mono hsub)
  have hbound : (∫ t in a..b,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) ≤ C * (b - a) := by
    have hcont := (g.enz hI hγ).mono hsub
    have hfi : IntervalIntegrable
        (fun t => g.cV (γ t)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) volume a b :=
      ContinuousOn.intervalIntegrable (by
        simpa only [uIcc_of_le hab] using hcont)
    have hci : IntervalIntegrable (fun _ : ℝ => C) volume a b :=
      continuousOn_const.intervalIntegrable
    calc
      _ ≤ ∫ _ in a..b, C :=
        intervalIntegral.integral_mono_on hab hfi hci oM
      _ = C * (b - a) := by rw [intervalIntegral.integral_const]; ring
  exact hbase.trans (ENNReal.ofReal_le_ofReal hbound)
end PoincareMT.RiemannianMetric
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aO
theorem tk9
    {n : ℕ} {M : Type u} [Qc M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [PreconnectedSpace M] {g : RiemannianMetric n M}
    (D : aO g) (hn : 0 < n) (hcomplete : mC g)
    {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qb (𝓡 n) x), -k * g.inner x v v ≤ D.e4 x v v)
    (O : M) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ Ω : Set M, IsOpen Ω →
      {z | (g.edist O z).toReal ≤ 5 * R} ⊆ Ω → ∀ u : ℝ × M → ℝ,
      Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ u (Ioi 0 ×ˢ Ω) →
      (∀ t, 0 < t → ∀ x ∈ Ω, 0 < u (t, x)) →
      (∀ t, 0 < t → ∀ x ∈ Ω, Qx (fun s => u (s, x))
        (D.laplacian (fun y => u (t, y)) x) t) →
      ∀ t, 0 < t → ∀ x, (g.edist O x).toReal ≤ R →
        g.inner x (D.gradient (fun y => Real.log (u (t, y))) x)
          (D.gradient (fun y => Real.log (u (t, y))) x) -
          2 * deriv (fun s => Real.log (u (s, x))) t ≤ 4 * (n : ℝ) / t + C := by
  obtain ⟨η, B, hB, hηs, hηc, hη, hone, hsupport, oR, ab7⟩ :=
    D.tjN hcomplete O hR
  let A := 4 * (bOC / R) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C := 4 * (n : ℝ) * (B + ((n : ℝ) + 2) * A + k)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro Ω hΩ an4 u hu hpos alz t ht x hx
  have hxΩ : x ∈ Ω := an4 (show (g.edist O x).toReal ≤ 5 * R by linarith)
  have h := D.n8u hn hk hA hB.le m5 hΩ hu hpos alz
    hηs.continuous hηc (hsupport.trans an4) hη (fun y _ => ?_) t ht x hxΩ
  · rw [hone x hx, mul_one] at h
    apply (mul_le_mul_iff_right₀ ht).mp
    have he : t * (4 * (n : ℝ) / t + C) =
        4 * (n : ℝ) * (1 + (B + ((n : ℝ) + 2) * A + k) * t) := by
      dsimp [C]
      field_simp
    rw [he]
    exact h
  · exact ⟨univ, η, isOpen_univ, mem_univ y, hηs.contMDiffOn, rfl,
      fun _ _ => le_rfl, oR y, (abs_le.mp (ab7 y)).1⟩
end PoincareMT.aO
end
section
universe u
namespace PoincareMT
theorem gl3 : bR3.{u} := by
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · intro M _ _ _ _ _ g hcompact basepoint hpi
    exact LoopSpace.jgr g hcompact basepoint hpi
  · intro M _ _ _ _ _ g hcompact hconnected basepoint hpi
    obtain ⟨ζ, hζ, acg⟩ :=
      LoopSpace.jgs g hcompact hconnected basepoint hpi
    exact ⟨ζ, hζ, fun source _ uj => acg source uj⟩
  · intro M _ _ _ _ _ g hcompact η hη
    exact LoopSpace.gl4 g hcompact η hη
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem kKn
    (L : Qa ℝ (Fin n) →L[ℝ] ℝ) (v : Qa ℝ (Fin n)) :
    L v = ∑ i, L (EuclideanSpace.basisFun (Fin n) ℝ i) * v i := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr v)
  simpa only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    mul_comm] using h.symm
theorem tyu
    (D : aO g)
    (e : Qq (Qa ℝ (Fin n)) M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {u v : M → ℝ}
    (hu : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ v)
    (hc : Qh u) (hs : tsupport u ⊆ e.target) :
    (∫ x in e.source, u (e x) * D.laplacian v (e x) * g.zR e x) =
      -(∫ x in e.source, g.inner (e x) (D.gradient u (e x)) (D.gradient v (e x)) *
        g.zR e x) := by
  let U := azX e u
  let V : Fin n → Qa ℝ (Fin n) → ℝ := fun i x =>
    g.zR e x * WithLp.ofLp (mpullback (𝓡 n) (𝓡 n) e (D.gradient v) x) i
  have hU : Ql ℝ ∞ U := eo5 e he hu hc hs
  have hUc : Qh U := dN8 e hc hs
  have hUs : tsupport U ⊆ e.source := gp7 e hc hs
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hinv (x) (hx : x ∈ e.source) : (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible :=
    ⟨hD.mfderiv hx, rfl⟩
  have hV (i) (x) (hx : x ∈ tsupport U) : Qn ℝ 1 (V i) x := by
    have hx' := hUs hx
    have hef := he.contMDiffAt (e.open_source.mem_nhds hx')
    have hρ := (g.aFq hef (hD.mfderiv_injective hx')).1
    have oR := (D.aH7 (hv (e x))).mpullback_vectorField_preimage
      hef (hinv x hx') (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    have hvec : Qn ℝ ∞ (mpullback (𝓡 n) (𝓡 n) e (D.gradient v)) x := by
      exact contMDiffAt_iff_contDiffAt.mp (by simpa using (Bundle.contMDiffAt_totalSpace.mp oR).2)
    exact (hρ.mul ((EuclideanSpace.proj i).contDiff.contDiffAt.comp x hvec)).of_le
      (by norm_cast : (1 : ℕ∞ω) ≤ ∞)
  have aqU := Poincare.nVx (hU.of_le (by simp)) hUc hV
  have hleft (x) (hx : x ∈ e.source) :
      U x * ∑ i, fderiv ℝ (V i) x (EuclideanSpace.basisFun (Fin n) ℝ i) =
        u (e x) * D.laplacian v (e x) * g.zR e x := by
    rw [show U x = u (e x) from b9z e u hx,
      ← D.e9Q e he hei hx (hv (e x))]
    ring
  have hright (x) (hx : x ∈ e.source) :
      (∑ i, fderiv ℝ U x (EuclideanSpace.basisFun (Fin n) ℝ i) * V i x) =
        g.inner (e x) (D.gradient u (e x)) (D.gradient v (e x)) *
          g.zR e x := by
    have hd (w : Qb (𝓡 n) x) : fderiv ℝ U x w =
        mvfderiv (𝓡 n) u (e x) (mfderiv (𝓡 n) (𝓡 n) e x w) := by
      rw [(hE4 e u hx).fderiv_eq]
      have hh := mvfderiv_comp x ((hu (e x)).mdifferentiableAt (by simp))
        (hD.mdifferentiableAt hx)
      have hh' := congrArg (fun L => L w) hh
      simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at hh'
      exact hh'
    calc
      _ = fderiv ℝ U x (mpullback (𝓡 n) (𝓡 n) e (D.gradient v) x) *
          g.zR e x := by
        rw [kKn, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [V]
        ring
      _ = _ := by
        rw [hd, mpullback,
          (hinv x hx).self_apply_inverse, D.aha]
  have hlzero (x) (hx : x ∉ e.source) :
      U x * ∑ i, fderiv ℝ (V i) x (EuclideanSpace.basisFun (Fin n) ℝ i) = 0 := by
    simp [U, azX, indicator_of_notMem hx]
  have bBO (x) (hx : x ∉ e.source) :
      (∑ i, fderiv ℝ U x (EuclideanSpace.basisFun (Fin n) ℝ i) * V i x) = 0 := by
    have hxU : x ∉ tsupport U := fun h => hx (hUs h)
    have hd : fderiv ℝ U x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hxU (tsupport_fderiv_subset ℝ h))
    simp [hd]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hlzero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero bBO] at aqU
  convert aqU using 1
  · exact setIntegral_congr_fun e.open_source.measurableSet (fun x hx => (hleft x hx).symm)
  · congr 1
    exact setIntegral_congr_fun e.open_source.measurableSet (fun x hx => (hright x hx).symm)
variable [Qk M] [Qp M] [T3Space M]
theorem kKR
    (D : aO g)
    (e : Qq (Qa ℝ (Fin n)) M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {u v : M → ℝ}
    (hu : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ v)
    (hc : Qh u) (hs : tsupport u ⊆ e.target) :
    (∫ x, u x * D.laplacian v x ∂g.e6) =
      -(∫ x, g.inner x (D.gradient u x) (D.gradient v x) ∂g.e6) := by
  have hl : (∫ x in e.target, u x * D.laplacian v x ∂g.e6) =
      ∫ x, u x * D.laplacian v x ∂g.e6 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_mul]
  have hr : (∫ x in e.target, g.inner x (D.gradient u x) (D.gradient v x) ∂g.e6) =
      ∫ x, g.inner x (D.gradient u x) (D.gradient v x) ∂g.e6 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [D.bVB (fun h => hx (hs h)), map_zero]
      rfl
  rw [← hl, ← hr,
    g.dki e he hei
      (f := fun x => u x * D.laplacian v x)
      (hu.continuous.mul (D.bir hv)).continuousOn,
    g.dki e he hei
      (D.bsj hu hv).continuousOn]
  exact D.tyu e he hei hu hv hc hs
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M] [Qs M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private theorem toReal_edist_le_exp_of_linear_speed_unit
    (g : RiemannianMetric n M) (p : M) {γ : ℝ → M} {I : Set ℝ}
    (hI : IsOpen I) (hsub : Icc (0 : ℝ) 1 ⊆ I)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I)
    {A : ℝ} (hA : 0 ≤ A)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) ≤
        A * (1 + (g.edist p (γ t)).toReal)) :
    (g.edist p (γ 1)).toReal ≤ (1 + (g.edist p (γ 0)).toReal) * Real.exp A := by
  let v := fun t => g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
  let q := fun t => 1 + (g.edist p (γ 0)).toReal + ∫ r in (0 : ℝ)..t, v r
  have hv : Qu v I := g.enz hI hγ
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Qx q (v t) t := by
    have hint : IntervalIntegrable v volume 0 t :=
      ((hv.mono hsub).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have hi := intervalIntegral.integral_hasDerivAt_right hint
      (ContinuousOn.stronglyMeasurableAtFilter hI hv t (hsub ht))
      (hv.continuousAt (hI.mem_nhds (hsub ht)))
    simpa only [zero_add] using hi.const_add (1 + (g.edist p (γ 0)).toReal)
  have arJ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      1 + (g.edist p (γ t)).toReal ≤ q t := by
    have uj := g.toReal_edist_le_integral_speed ht.1 hI
      (fun r hr => hsub ⟨hr.1, hr.2.trans ht.2⟩) hγ
    have htri := g.toReal_edist_triangle p (γ 0) (γ t)
    dsimp only [q, v]
    linarith
  have hq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ q t :=
    (by positivity : 0 ≤ 1 + (g.edist p (γ t)).toReal).trans (arJ t ht)
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖v t‖ ≤ A * ‖q t‖ + 0 := by
    have hv0 : 0 ≤ v t := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv0,
      abs_of_nonneg (hq t (Ico_subset_Icc_self ht)), add_zero]
    exact (oM t (Ico_subset_Icc_self ht)).trans
      (mul_le_mul_of_nonneg_left (arJ t (Ico_subset_Icc_self ht)) hA)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (δ := 1 + (g.edist p (γ 0)).toReal) (K := A) (ε := 0)
    (by simp only [q, intervalIntegral.integral_same, add_zero, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1 + (g.edist p (γ 0)).toReal)]; exact le_rfl)
    hbound 1 (by simp)
  rw [Real.norm_eq_abs, abs_of_nonneg (hq 1 (by simp)), gronwallBound_ε0,
    sub_zero, mul_one] at hg
  linarith [arJ 1 (by simp)]
theorem toReal_edist_le_exp_of_linear_speed
    (g : RiemannianMetric n M) (p : M) {γ : ℝ → M} {I : Set ℝ}
    (hI : IsOpen I) (hcI : Convex ℝ I)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {A : ℝ} (hA : 0 ≤ A)
    (oM : ∀ r ∈ uIcc s t,
      g.cV (γ r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ r 1) ≤
        A * (1 + (g.edist p (γ r)).toReal)) :
    (g.edist p (γ t)).toReal ≤
      (1 + (g.edist p (γ s)).toReal) * Real.exp (A * |t - s|) := by
  let l : ℝ → ℝ := fun r => (t - s) * r + s
  let J := l ⁻¹' I
  let δ := γ ∘ l
  have hl : Qj 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ l :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  have hJ : IsOpen J := hI.preimage hl.continuous
  have h01 : Icc (0 : ℝ) 1 ⊆ J := by
    intro r hr
    have h := hcI.add_smul_mem hs (show s + (t - s) ∈ I by simpa using ht) hr
    simpa only [smul_eq_mul, add_comm, mul_comm, J, mem_preimage, l] using h
  have hδ : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ δ J :=
    hγ.comp hl.contMDiffOn (fun _ h => h)
  have sWI (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      g.cV (δ r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) δ r 1) ≤
        (A * |t - s|) * (1 + (g.edist p (δ r)).toReal) := by
    have hqr := hγ.contMDiffAt (hI.mem_nhds (h01 hr))
    have hd : Qx l (t - s) r := by
      simpa only [l, mul_one, id_eq] using ((hasDerivAt_id r).const_mul (t - s)).add_const s
    have hderiv := congrArg (fun L => L (1 : ℝ))
      (mfderiv_comp r (hqr.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt)
    have hlin : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) l r 1 = t - s := by
      have he : fderiv ℝ l r 1 = t - s := by
        rw [fderiv_eq_smul_deriv, one_smul, hd.deriv]
      simpa only [mfderiv_eq_fderiv] using! he
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) δ r 1 =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (l r)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) l r 1) at hderiv
    rw [hlin] at hderiv
    have jg : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) δ r 1 =
        (t - s) • mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (l r) 1 := by
      rw [hderiv]
      simpa only [smul_eq_mul, mul_one] using
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (l r)).map_smul (t - s) (1 : ℝ)
    rw [jg]
    have hnorm : g.cV (δ r)
        ((t - s) • mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (l r) 1) =
        |t - s| * g.cV (δ r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (l r) 1) := by
      simp only [cV, map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rw [hnorm]
    have ahG : l r ∈ uIcc s t := by
      have h := (convex_uIcc s t).add_smul_mem left_mem_uIcc
        (show s + (t - s) ∈ uIcc s t by simp) hr
      simpa only [l, smul_eq_mul, add_comm, mul_comm] using h
    exact (mul_le_mul_of_nonneg_left (oM (l r) ahG) (abs_nonneg _)).trans_eq
      (by dsimp [δ]; ring)
  have h := g.toReal_edist_le_exp_of_linear_speed_unit p hJ h01 hδ
    (mul_nonneg hA (abs_nonneg _)) sWI
  simpa only [δ, Function.comp_apply, l, mul_one, sub_add_cancel, mul_zero, zero_add] using h
theorem nX1
    (g : RiemannianMetric n M) (hg : mC g) (p x : M)
    {X : ℝ → (y : M) → Qb (𝓡 n) y}
    {a b s A : ℝ} (hs : s ∈ Icc a b) (hA : 0 ≤ A)
    (hgrowth : ∀ t ∈ Icc a b, ∀ y : M,
      g.cV y (X t y) ≤ A * (1 + (g.edist p y).toReal)) :
    ∃ K : Set M, Qo K ∧ ∀ (I : Set ℝ), IsOpen I → Convex ℝ I → s ∈ I →
      ∀ (γ : ℝ → M), γ s = x →
        Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I →
        (∀ t ∈ I, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) γ t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t)))) →
        ∀ t ∈ I ∩ Icc a b, γ t ∈ K := by
  let R := (1 + (g.edist p x).toReal) * Real.exp (A * (b - a))
  refine ⟨{y | g.edist p y ≤ ENNReal.ofReal R},
    g.aEl hg p R, ?_⟩
  intro I hI hcI hsI γ oC hγ cNW t ht
  have sWJ : uIcc s t ⊆ I := hcI.ordConnected.uIcc_subset hsI ht.1
  have ahG : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht.2
  have oM (r : ℝ) (hr : r ∈ uIcc s t) :
      g.cV (γ r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ r 1) ≤
        A * (1 + (g.edist p (γ r)).toReal) := by
    rw [(cNW r (sWJ hr)).mfderiv]
    change g.cV (γ r) ((1 : ℝ) • X r (γ r)) ≤ _
    simpa only [one_smul] using hgrowth r (ahG hr) (γ r)
  have hbound := g.toReal_edist_le_exp_of_linear_speed p hI hcI hγ hsI ht.1 hA oM
  rw [oC] at hbound
  have htime : |t - s| ≤ b - a :=
    abs_le.mpr ⟨by linarith [hs.2, ht.2.1], by linarith [hs.1, ht.2.2]⟩
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime hA)
  have hR : (g.edist p (γ t)).toReal ≤ R := hbound.trans
    (mul_le_mul_of_nonneg_left hexp (by positivity))
  exact (ENNReal.le_ofReal_iff_toReal_le (g.edist_ne_top p (γ t)) (by
    dsimp [R]; positivity)).mpr hR
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped Manifold ContDiff Topology
universe u
noncomputable section
namespace PoincareMT
local notation "E" => aW
local notation "T" => TangentSpace (𝓡 2) (M := aZ)
local notation "V" => (fun p : aZ => T p →L[ℝ] T p →L[ℝ] ℝ)
local instance aeYg (p : aZ) :
    Qm (T p) :=
  inferInstanceAs (Qm E)
local instance aeYh (p : aZ) : Qv ℝ (T p) :=
  inferInstanceAs (Qv ℝ E)
local instance aeYi :
    ∀ p : aZ, ContinuousAdd (T p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))
local instance aeYj : ∀ p : aZ, AddCommGroup (V p) :=
  fun _ => inferInstanceAs (AddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))
local instance aeYk : ∀ p : aZ, Module ℝ (V p) :=
  fun _ => inferInstanceAs (Module ℝ (E →L[ℝ] E →L[ℝ] ℝ))
private theorem sQm (L H : E →L[ℝ] E →L[ℝ] ℝ) :
    Convex ℝ {B : E →L[ℝ] E →L[ℝ] ℝ | (∀ v w, B v w = B w v) ∧
      ∀ v, v ≠ 0 → L v v < B v v ∧ B v v < H v v} := by
  intro B hB C hC a b ha hb hab
  refine ⟨?_, ?_⟩
  · intro v w
    simp only [add_apply, smul_apply, smul_eq_mul, hB.1 v w, hC.1 v w]
  · intro v hv
    have hBv := hB.2 v hv
    have hCv := hC.2 v hv
    simp only [add_apply, smul_apply, smul_eq_mul]
    by_cases haz : a = 0
    · have hb1 : b = 1 := by linarith
      simpa only [haz, hb1, zero_mul, one_mul, zero_add] using hCv
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
      have nW := add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left hBv.1 hap) (mul_le_mul_of_nonneg_left hCv.1.le hb)
      have apz := add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left hBv.2 hap) (mul_le_mul_of_nonneg_left hCv.2.le hb)
      rw [← add_mul, hab, one_mul] at nW apz
      exact ⟨nW, apz⟩
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
set_option maxHeartbeats 800000 in
theorem sQn (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qj (𝓡 2) (𝓡 n) 1 f)
    (delta : ℝ) (hdelta : 0 < delta) :
    ∃ q : RiemannianMetric 2 aZ,
      ∀ (p : aZ) (v : T p),
        q6.aGB (n := 2) g f p v v +
          delta * auC.inner p v v ≤ q.inner p v v ∧
        q.inner p v v ≤ q6.aGB (n := 2) g f p v v +
          2 * delta * auC.inner p v v := by
  let A := q6.aGB (n := 2) g f
  let R := auC.inner
  let L : (p : aZ) → V p := fun p => A p + delta • R p
  let H : (p : aZ) → V p := fun p => A p + (2 * delta) • R p
  let t : (p : aZ) → Set (V p) := fun p =>
    {B | (∀ v w, B v w = B w v) ∧ ∀ v, v ≠ 0 → L p v v < B v v ∧ B v v < H p v v}
  have hA (p : aZ) :
      Qi (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
        (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (A x)) p :=
    q6.sO3 g (hf p)
  have hR (p : aZ) :
      Qi (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
        (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (R x)) p :=
    (auC.contMDiff p).of_le (by simp)
  have hloc (p : aZ) : ∃ U ∈ 𝓝 p, ∃ s : (x : aZ) → V x,
      Qf (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (s x)) U ∧
      ∀ x ∈ U, s x ∈ t x := by
    let B := A p + ((3 / 2 : ℝ) * delta) • R p
    have hB : ∀ v w, B v w = B w v := by
      intro v w
      change g.inner (f p) (mfderiv (𝓡 2) (𝓡 n) f p v) (mfderiv (𝓡 2) (𝓡 n) f p w) +
        _ * auC.inner p v w = _
      rw [g.symm, auC.symm]
      rfl
    obtain ⟨U, hU, s, hs, hsp, hsym⟩ := q6.sO5 p B hB
    have hs₀ := ((hs p (mem_of_mem_nhds hU)).contMDiffAt hU).of_le (show 0 ≤ ∞ by simp)
    have nW : ∀ᶠ x in 𝓝 p, ∀ v : T x, v ≠ 0 → 0 < (s x - L x) v v := by
      apply q6.nU4 (fun x => s x - L x)
        (hs₀.sub_section ((hA p).add_section ((hR p).const_smul_section))).continuousAt
      intro v hv
      rw [hsp]
      change 0 < A p v v + ((3 / 2 : ℝ) * delta) * R p v v -
        (A p v v + delta * R p v v)
      have hr : 0 < R p v v := auC.pos p v hv
      nlinarith [mul_pos hdelta hr]
    have apz : ∀ᶠ x in 𝓝 p, ∀ v : T x, v ≠ 0 → 0 < (H x - s x) v v := by
      apply q6.nU4 (fun x => H x - s x)
        (((hA p).add_section ((hR p).const_smul_section)).sub_section hs₀).continuousAt
      intro v hv
      rw [hsp]
      change 0 < (A p v v + (2 * delta) * R p v v) -
        (A p v v + ((3 / 2 : ℝ) * delta) * R p v v)
      have hr : 0 < R p v v := auC.pos p v hv
      nlinarith [mul_pos hdelta hr]
    refine ⟨U ∩ {x | (∀ v : T x, v ≠ 0 → 0 < (s x - L x) v v) ∧
      ∀ v : T x, v ≠ 0 → 0 < (H x - s x) v v},
      inter_mem hU (nW.and apz), s, hs.mono inter_subset_left, ?_⟩
    intro x hx
    refine ⟨hsym x hx.1, ?_⟩
    intro v hv
    have hlo := hx.2.1 v hv
    have hhi := hx.2.2 v hv
    change 0 < s x v v - L x v v at hlo
    change 0 < H x v v - s x v v at hhi
    exact ⟨sub_pos.mp hlo, sub_pos.mp hhi⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 2) V t
    (fun p => sQm (L p) (H p)) hloc
  have hnonneg (p : aZ) (v : T p) : 0 ≤ A p v v := by
    change 0 ≤ g.inner (f p) (mfderiv (𝓡 2) (𝓡 n) f p v) (mfderiv (𝓡 2) (𝓡 n) f p v)
    by_cases hv : mfderiv (𝓡 2) (𝓡 n) f p v = 0
    · simp [hv]
    · exact (g.pos _ _ hv).le
  have hbounds (p : aZ) (v : T p) : L p v v ≤ s p v v ∧ s p v v ≤ H p v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ⟨((hs p).2 v hv).1.le, ((hs p).2 v hv).2.le⟩
  let q : RiemannianMetric 2 aZ := {
    inner := s
    symm := fun p => (hs p).1
    pos := fun p v hv => by
      have h := (hbounds p v).1
      change A p v v + delta * R p v v ≤ s p v v at h
      exact lt_of_lt_of_le
        (add_pos_of_nonneg_of_pos (hnonneg p v)
          (mul_pos hdelta (auC.pos p v hv))) h
    isVonNBounded := fun p => by
      let D : T p →L[ℝ] T p := (Real.sqrt delta)⁻¹ • ContinuousLinearMap.id ℝ (T p)
      refine ((auC.isVonNBounded p).image D).subset ?_
      intro v hv
      refine ⟨Real.sqrt delta • v, ?_, ?_⟩
      · change R p (Real.sqrt delta • v) (Real.sqrt delta • v) < 1
        simp only [map_smul, smul_apply, smul_eq_mul]
        rw [← mul_assoc, Real.mul_self_sqrt hdelta.le]
        have h := (hbounds p v).1
        change A p v v + delta * R p v v ≤ s p v v at h
        change s p v v < 1 at hv
        linarith [hnonneg p v]
      · change (Real.sqrt delta)⁻¹ • (Real.sqrt delta • v) = v
        rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hdelta), one_smul]
    contMDiff := s.contMDiff }
  exact ⟨q, hbounds⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
namespace PoincareMT
theorem sQj (g : RiemannianMetric 2 aZ)
    (p : aZ) : g.e6 {p} = 0 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : aZ → Type) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt aW
      (Qb (𝓡 2) : aZ → Type) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace aZ := EMetricSpace.ofRiemannianMetric (𝓡 2) aZ
  let : NullSingletonClass (Measure.hausdorffMeasure (2 : ℝ) : Measure aZ) :=
    Measure.nullSingletonClass_hausdorff aZ (by norm_num)
  change (Measure.euclideanHausdorffMeasure 2 : Measure aZ) {p} = 0
  rw [Measure.euclideanHausdorffMeasure_def]
  simp
theorem sQk (g : RiemannianMetric 2 aZ)
    (F : aW → aZ) (z : aW) :
    g.zR F z = abV g F z := by
  unfold RiemannianMetric.zR abV
  rw [max_eq_right (dj4 g F z)]
  rfl
theorem nVl (g : RiemannianMetric 2 aZ)
    (phi : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ) :
    aGY g phi = g.e6.real univ := by
  let e : Qq aW aZ :=
    arU.symm.trans phi.toHomeomorph.toOpenPartialHomeomorph
  have hsource : e.source = univ := by
    simp [e, arU]
  have htarget : e.target = {phi aF6}ᶜ := by
    ext p
    simp only [e, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, OpenPartialHomeomorph.symm_target,
      mem_inter_iff, mem_univ, true_and, mem_preimage, mem_compl_iff, mem_singleton_iff]
    simp only [arU, stereographic'_source, mem_compl_iff, mem_singleton_iff]
    exact not_congr phi.toEquiv.symm_apply_eq
  have he : Qf (𝓡 2) (𝓡 2) ∞ e e.source :=
    (phi.contMDiff.comp bds).contMDiffOn
  have hei : Qf (𝓡 2) (𝓡 2) ∞ e.symm e.target := by
    change Qf (𝓡 2) (𝓡 2) ∞ (arU ∘ phi.symm) e.target
    have hc : Qf (𝓡 2) (𝓡 2) ∞ arU arU.source := by
      rw [cOB]
      exact contMDiffOn_chart
    refine hc.comp phi.symm.contMDiff.contMDiffOn ?_
    intro p hp
    have ht : e.target = phi.symm ⁻¹' arU.source := by
      simp [e]
    exact ht ▸ hp
  have hi := g.dki e he hei
    (f := fun _ => (1 : ℝ)) continuousOn_const
  have hae : ∀ᵐ p ∂g.e6, p ∈ e.target := by
    rw [ae_iff, htarget]
    simpa only [not_not, mem_compl_iff, ofPred_mem_eq] using
      sQj g (phi aF6)
  rw [← integral_eq_setIntegral hae (fun _ => (1 : ℝ)), hsource, setIntegral_univ] at hi
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at hi
  rw [hi]
  unfold aGY a3S
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z =>
    (sQk g (phi ∘ aeJ) z).symm
theorem sQl (g : RiemannianMetric 2 aZ)
    (phi : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ) :
    aGY g phi = aGY g id := by
  rw [nVl g phi]
  exact (nVl g (Diffeomorph.refl (𝓡 2) aZ ∞)).symm
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT.q6
universe u
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
theorem sNM
    (g : RiemannianMetric 2 M) (D : _root_.PoincareMT.aO g)
    (F : M → ℝ) (hF : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ F)
    (D' : _root_.PoincareMT.aO (M36.aHK g (fun y => Real.exp (-2 * F y))
      (M36.be1 hF) (fun _ => Real.exp_pos _))) (x : M) :
    D'.aF x = Real.exp (2 * F x) *
      (D.aF x + 2 * D.laplacian F x) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qb (𝓡 2) x) = 2 := by
    change Module.finrank ℝ (Qa ℝ (Fin 2)) = 2
    simp
  let b := (g.orthonormalBasis x).reindex (finCongr hdim)
  have hb (i j : Fin 2) : g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    b.inner_eq_ite i j
  have ab7 : (∑ i : Fin 2, D.k8 F x (b i) (b i)) = D.laplacian F x := by
    simp only [b, OrthonormalBasis.reindex_apply, aO.laplacian]
    exact Equiv.sum_comp (finCongr hdim).symm
      (fun i => D.k8 F x (g.orthonormalBasis x i) (g.orthonormalBasis x i))
  have oR : (∑ i : Fin 2, (mvfderiv (𝓡 2) F x (b i)) ^ 2) =
      g.inner x (D.gradient F x) (D.gradient F x) := by
    simp_rw [← D.aha F x]
    exact (b.sum_sq_inner_left (D.gradient F x)).trans
      (real_inner_self_eq_norm_sq (D.gradient F x)).symm
  have hsec := M36.gm2 g D F hF D' x (b 0) (b 1)
    (b.inner_eq_one 0) (b.inner_eq_one 1) (b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1))
  have acN : g.inner x (b 0) (b 0) * g.inner x (b 1) (b 1) -
      (g.inner x (b 0) (b 1)) ^ 2 ≠ 0 := by norm_num [hb]
  have e81 :
      (M36.aHK g (fun y => Real.exp (-2 * F y))
        (M36.be1 hF) (fun _ => Real.exp_pos _)).inner x (b 0) (b 0) *
      (M36.aHK g (fun y => Real.exp (-2 * F y))
        (M36.be1 hF) (fun _ => Real.exp_pos _)).inner x (b 1) (b 1) -
      ((M36.aHK g (fun y => Real.exp (-2 * F y))
        (M36.be1 hF) (fun _ => Real.exp_pos _)).inner x (b 0) (b 1)) ^ 2 ≠ 0 := by
    simp only [M36.jhS, hb]
    norm_num [Real.exp_ne_zero]
  rw [D.e8Q x (b 0) (b 1) acN,
    D'.e8Q x (b 0) (b 1) e81] at hsec
  simp only [Fin.sum_univ_two] at ab7 oR
  linear_combination 2 * hsec + (2 * Real.exp (2 * F x)) * ab7 +
    (2 * Real.exp (2 * F x)) * oR
end PoincareMT.q6
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem sEP (D : aO g)
    (B : ℝ) (hB : ∀ x : M, ∀ v : Fin 4 → Qb (𝓡 3) x,
      |D.wX x v| ≤ B * ∏ i, g.cV x (v i))
    (c : ℝ) (hc : 0 < c) (hcB : 9 * B ≤ c) (x : M) :
    (asA g D c hc).iQ x ≤ 1 := by
  let g' := ac3 g c hc
  let D' := asA g D c hc
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g'.toRiemannianMetric⟩
  let b := g'.orthonormalBasis x
  have yT : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hnorm (i : Fin (Module.finrank ℝ (Qb (𝓡 3) x))) :
      g.cV x (b i) = 1 / Real.sqrt c := by
    have hb : g'.cV x (b i) = 1 := by
      rw [show g'.cV x (b i) = ‖b i‖ from (norm_eq_sqrt_real_inner (b i)).symm]
      exact b.norm_eq_one i
    change (ac3 g c hc).cV x (b i) = 1 at hb
    rw [jgo] at hb
    apply (eq_div_iff yT).mpr
    nlinarith
  have xO (i j k l : Fin (Module.finrank ℝ (Qb (𝓡 3) x))) :
      |D'.jW x (b i) (b j) (b k) (b l)| ≤ 1 / 9 := by
    have h := hB x ![b i, b j, b k, b l]
    simp only [aO.wX, Fin.prod_univ_succ, Fin.prod_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, hnorm, mul_one] at h
    have aCV : Real.sqrt c ^ 4 = c ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hc.le]
    calc
      |D'.jW x (b i) (b j) (b k) (b l)| =
          c * |D.jW x (b i) (b j) (b k) (b l)| := by
        rw [c7x, abs_mul, abs_of_pos hc]
      _ ≤ c * (B * ((1 / Real.sqrt c) * ((1 / Real.sqrt c) *
          ((1 / Real.sqrt c) * (1 / Real.sqrt c))))) := mul_le_mul_of_nonneg_left h hc.le
      _ = B / c := by
        rw [show (1 / Real.sqrt c) * ((1 / Real.sqrt c) *
          ((1 / Real.sqrt c) * (1 / Real.sqrt c))) = (1 / Real.sqrt c) ^ 4 by ring]
        rw [div_pow, one_pow, aCV]
        field_simp
      _ ≤ 1 / 9 := (div_le_iff₀ hc).mpr (by linarith)
  have hsq (i j k l : Fin (Module.finrank ℝ (Qb (𝓡 3) x))) :
      (D'.jW x (b i) (b j) (b k) (b l)) ^ 2 ≤ 1 / 81 := by
    have h := xO i j k l
    nlinarith [sq_abs (D'.jW x (b i) (b j) (b k) (b l)),
      abs_nonneg (D'.jW x (b i) (b j) (b k) (b l))]
  apply Real.sqrt_le_iff.mpr
  refine ⟨zero_le_one, ?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
        Finset.sum_le_sum (s := Finset.univ) (fun l _ => hsq i j k l))))
  norm_num [g75] at hsum
  simpa only [one_pow] using hsum
end PoincareMT
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem cN6
    (g : RiemannianMetric n M) (D : aO g)
    (c : ℝ) (hc : 0 < c) (x : M) (v w : Qb (𝓡 n) x) :
    (asA g D c hc).oH x v w =
      c⁻¹ * D.oH x v w := by
  simp only [aO.oH, c7x,
    a0l]
  have hden : c * g.inner x v v * (c * g.inner x w w) -
      (c * g.inner x v w) ^ 2 =
      c * (c * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2)) := by ring
  rw [hden, mul_div_mul_left _ _ hc.ne']
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
theorem cj3 [T3Space M]
    (g : RiemannianMetric n M) (c : ℝ) (hc : 0 < c)
    (hcomplete : mC g) : mC (ac3 g c hc) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let m₁ : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let g' := ac3 g c hc
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g'.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g'.inner, g'.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let m₂ : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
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
  have hui : @IsUniformInducing M M m₁.toUniformSpace m₂.toUniformSpace id :=
    @AntilipschitzWith.isUniformInducing M M m₁.toPseudoEMetricSpace
      m₂.toPseudoEMetricSpace C⁻¹ id fDA
      (@LipschitzWith.uniformContinuous M M m₁.toPseudoEMetricSpace
        m₂.toPseudoEMetricSpace C id zO)
  exact (@IsUniformInducing.completeSpace_congr M M m₁.toUniformSpace
    m₂.toUniformSpace id hui Function.surjective_id).mp hcomplete
theorem kGj
    (g : RiemannianMetric n M) (D : aO g)
    (c : ℝ) (hc : 0 < c) (K : ℝ)
    (hsec : ∀ (x : M) (v w : Qb (𝓡 n) x),
      -K ≤ D.oH x v w) :
    ∀ (x : M) (v w : Qb (𝓡 n) x),
      -(K / c) ≤ (asA g D c hc).oH x v w := by
  intro x v w
  rw [cN6]
  have h := mul_le_mul_of_nonneg_left (hsec x v w) (inv_nonneg.mpr hc.le)
  simpa only [mul_neg, div_eq_mul_inv, mul_comm] using h
end PoincareMT
end
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem kJi
    (D : aO g) (x : M) {κ : ℝ}
    (hsec : ∀ u v : Qb (𝓡 n) x,
      g.inner x u u = 1 → g.inner x v v = 1 → g.inner x u v = 0 →
      κ ≤ D.oH x u v)
    (u v : Qb (𝓡 n) x) :
    κ * (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) ≤
      D.jW x u v u v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  by_cases hxy : LinearIndependent ℝ ![u, v]
  · obtain ⟨a, b, c, d, hdet, hp, hq, hpq⟩ :=
      dxl u v hxy
    let p := a • u + b • v
    let q := c • u + d • v
    have hnum : D.jW x p q p q =
        (a * d - b * c) ^ 2 * D.jW x u v u v := by
      simp only [p, q, ceb, cki,
        cx2, b8Z,
        bnX, bxr,
        bN8, bst,
        cec, cGe]
      rw [awa, ayW,
        D.awa x v u u v]
      ring
    have acN : g.inner x p p * g.inner x q q - (g.inner x p q) ^ 2 =
        (a * d - b * c) ^ 2 *
          (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) := by
      change inner ℝ p p * inner ℝ q q - (inner ℝ p q) ^ 2 =
        (a * d - b * c) ^ 2 *
          (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2)
      simp only [p, q, inner_add_left, inner_add_right,
        real_inner_smul_right, real_inner_comm]
      ring
    have sEk : (a * d - b * c) ^ 2 *
        (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) = 1 := by
      rw [show g.inner x p p = 1 from hp,
        show g.inner x q q = 1 from hq,
        show g.inner x p q = 0 from hpq] at acN
      simpa using acN.symm
    have hbound := hsec p q hp hq hpq
    unfold oH at hbound
    rw [show g.inner x p p = 1 from hp,
      show g.inner x q q = 1 from hq,
      show g.inner x p q = 0 from hpq, hnum] at hbound
    norm_num only [one_mul, zero_pow, sub_zero, div_one] at hbound
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_ne_zero hdet)
    calc
      (a * d - b * c) ^ 2 *
          (κ * (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2)) =
          κ * ((a * d - b * c) ^ 2 *
            (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2)) := by ring
      _ = κ := by rw [sEk, mul_one]
      _ ≤ (a * d - b * c) ^ 2 * D.jW x u v u v := hbound
  · rw [linearIndependent_fin2] at hxy
    by_cases hv : v = 0
    · have hnum : D.jW x u 0 u 0 = 0 := by
        have hz := D.bxr x 0 u 0 u 0
        simpa only [zero_smul, zero_mul] using hz
      simp [hv, hnum]
    · obtain ⟨a, ha⟩ : ∃ a : ℝ, a • v = u := by
        by_contra hn
        push Not at hn
        exact (hxy ⟨hv, hn⟩).elim
      have hnum : D.jW x u v u v = 0 := by
        rw [← ha, bnX, cec]
        simp
      have acN : g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 = 0 := by
        rw [← ha]
        change inner ℝ (a • v) (a • v) * inner ℝ v v -
          (inner ℝ (a • v) v) ^ 2 = 0
        simp only [real_inner_smul_left, real_inner_smul_right]
        ring
      rw [hnum, acN, mul_zero]
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped ContDiff Topology BigOperators
namespace Poincare.Riemannian.aVo
variable {E F : Type*}
  [Qm E] [Qv ℝ E]
  [Qm F] [Qv ℝ F]
lemma jh6
    {Γ : E → E →L[ℝ] F →L[ℝ] F} {Y : E → F} {x : E}
    (hΓ : Qn ℝ ∞ Γ x) (hY : Qn ℝ ∞ Y x) (u : E) :
    Qn ℝ ∞ (fun z => awb Γ Y z u) x := by
  exact ((hY.fderiv_right (by simp)).clm_apply contDiffAt_const).add
    ((hΓ.clm_apply contDiffAt_const).clm_apply hY)
lemma d3M
    {Γ : E → E →L[ℝ] F →L[ℝ] F}
    {G : E → F →L[ℝ] F →L[ℝ] ℝ} {Y Z : E → F} {x : E}
    (hG : Qg ℝ G x) (hY : Qg ℝ Y x)
    (hZ : Qg ℝ Z x)
    (lV : ∀ u : E, ∀ a b : F,
      fderiv ℝ (fun z => G z a b) x u =
        G x (Γ x u a) b + G x a (Γ x u b)) (u : E) :
    fderiv ℝ (fun z => G z (Y z) (Z z)) x u =
      G x (awb Γ Y x u) (Z x) +
        G x (Y x) (awb Γ Z x u) := by
  have hd := (hG.hasFDerivAt.clm_apply hY.hasFDerivAt).clm_apply hZ.hasFDerivAt
  have heq := congrArg (fun L => L u) hd.fderiv
  have hc : fderiv ℝ G x u (Y x) (Z x) =
      G x (Γ x u (Y x)) (Z x) + G x (Y x) (Γ x u (Z x)) := by
    rw [← fcp hG]
    exact lV u _ _
  rw [heq]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, awb, map_add, hc]
  ring
end Poincare.Riemannian.aVo
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma gqJ {p x : M}
    (hx : x ∈ (extChartAt (𝓡 n) p).source) :
    x ∈ (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).baseSet := by
  simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
def cZf (p : M) : Set (Qa ℝ (Fin n)) :=
  {z | extChartAt (𝓡 n) p p + z ∈ (extChartAt (𝓡 n) p).target}
omit [Qe (𝓡 n) ∞ M] in
lemma joB (p : M) : IsOpen (cZf (n := n) p) :=
  (isOpen_extChartAt_target (I := 𝓡 n) p).preimage (continuous_const.add continuous_id)
omit [Qe (𝓡 n) ∞ M] in
lemma kV3 (p : M) : (0 : Qa ℝ (Fin n)) ∈ cZf p := by
  simpa only [cZf, mem_ofPred_eq, add_zero] using
    (extChartAt (𝓡 n) p).map_source (mem_extChartAt_source p)
def cPH (D : aO g) (p : M)
    (z : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) :=
  D.bZ4 p
    ((extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p p + z))
lemma odw (D : aO g) (p : M) :
    ContDiffOn ℝ ∞ (D.cPH p) (cZf p) := by
  intro z hz
  have hsymm : Qi (𝓡 n) (𝓡 n) ∞
      (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p p + z) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hz)
  have hx := gqJ ((extChartAt (𝓡 n) p).map_target hz)
  have hcoeff := D.tAF p hx
  have adx : Qi (𝓡 n) (𝓡 n) ∞
      (fun w : Qa ℝ (Fin n) => extChartAt (𝓡 n) p p + w) z :=
    contMDiffAt_const.add contMDiffAt_id
  have h := hcoeff.comp z (hsymm.comp z adx)
  exact (contMDiffAt_iff_contDiffAt.mp h).contDiffWithinAt
def aVB (p : M)
    (Y : Qa ℝ (Fin n) → Qa ℝ (Fin n))
    (x : M) : Qb (𝓡 n) x :=
  aOj p (Y (extChartAt (𝓡 n) p x - extChartAt (𝓡 n) p p)) x
lemma kV8 (p : M)
    (Y : Qa ℝ (Fin n) → Qa ℝ (Fin n)) {x : M}
    (hx : x ∈ (extChartAt (𝓡 n) p).source) :
    azr p (aVB p Y) x =
      Y (extChartAt (𝓡 n) p x - extChartAt (𝓡 n) p p) := by
  exact Trivialization.continuousLinearMapAt_symmL (R := ℝ) _
    (gqJ hx) _
lemma dlC (p : M)
    {Y : Qa ℝ (Fin n) → Qa ℝ (Fin n)} {x : M}
    (hY : Qn ℝ ∞ Y (extChartAt (𝓡 n) p x - extChartAt (𝓡 n) p p))
    (hx : x ∈ (extChartAt (𝓡 n) p).source) :
    Qi (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (aVB p Y)) x := by
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qb (𝓡 n)) p
  have lC := contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) (x := p)
    (show x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source by
      simpa only [extChartAt_source] using hx)
  have hYc : Qi (𝓡 n) (𝓡 n) ∞
      (fun y => Y (extChartAt (𝓡 n) p y - extChartAt (𝓡 n) p p)) x :=
    (contMDiffAt_iff_contDiffAt.mpr hY).comp x (lC.sub contMDiffAt_const)
  have hv : Qi (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y => TotalSpace.mk' E y (Y (extChartAt (𝓡 n) p y - extChartAt (𝓡 n) p p))) x := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using hYc⟩
  exact (e.contMDiffAt_symmL (IB := 𝓡 n) (n := ∞)
    (gqJ hx)).clm_bundle_apply hv
lemma kV9 (D : aO g) (p : M)
    {Y : Qa ℝ (Fin n) → Qa ℝ (Fin n)} {x : M}
    (hY : Qn ℝ ∞ Y (extChartAt (𝓡 n) p x - extChartAt (𝓡 n) p p))
    (hx : x ∈ (extChartAt (𝓡 n) p).source) (u : Qb (𝓡 n) x) :
    (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).continuousLinearMapAt
      ℝ x (D.connection (aVB p Y) x u) =
      Poincare.Riemannian.aVo.awb
        (D.cPH p) Y
        (extChartAt (𝓡 n) p x - extChartAt (𝓡 n) p p)
        ((trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).continuousLinearMapAt
          ℝ x u) := by
  let c := extChartAt (𝓡 n) p
  have hx' := gqJ hx
  have hZ := (dlC p hY hx).mdifferentiableAt (by simp)
  have hrep : (azr p (aVB p Y) ∘ c.symm)
      =ᶠ[𝓝 (c x)] (fun z => Y (z - c p)) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds (c.map_source hx)]
      with z hz
    change azr p (aVB p Y) (c.symm z) = _
    rw [kV8 p Y (c.map_target hz)]
    change Y (c (c.symm z) - c p) = _
    rw [c.right_inv hz]
  have hder : fderiv ℝ (fun z => Y (z - c p)) (c x) = fderiv ℝ Y (c x - c p) := by
    have h := (hY.differentiableAt (by simp)).hasFDerivAt.comp (c x)
      ((hasFDerivAt_id (c x)).sub_const (c p))
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h.fderiv
  rw [D.tAG p hx' hZ u,
    tAC p hx' hZ u,
    hrep.fderiv_eq, hder,
    kV8 p Y hx]
  unfold Poincare.Riemannian.aVo.awb cPH
  have hcenter : c p + (c x - c p) = c x := by abel
  rw [show extChartAt (𝓡 n) p p +
    (extChartAt (𝓡 n) p x - extChartAt (𝓡 n) p p) = c x from hcenter, c.left_inv hx]
lemma tAH (p : M) (a : Qb (𝓡 n) p) {x : M}
    (hx : x ∈ (extChartAt (𝓡 n) p).source) :
    azr p (FiberBundle.extend (Qa ℝ (Fin n)) a) x =
      (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).continuousLinearMapAt
        ℝ p a := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  have hx' := gqJ hx
  have hp := FiberBundle.mem_baseSet_trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n)) p
  change e.continuousLinearMapAt ℝ x (e.symm x (e ⟨p, a⟩).2) = _
  rw [← e.symmL_apply (R := ℝ) hx', e.continuousLinearMapAt_symmL (R := ℝ) hx']
  exact (e.continuousLinearMapAt_apply_of_mem ℝ hp a).symm
lemma tAI (D : aO g) (p : M)
    {Y : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hY : Ql ℝ ∞ Y)
    (fO : ∀ u, Poincare.Riemannian.aVo.awb
      (D.cPH p) Y 0 u = 0) (a : Qb (𝓡 n) p) :
    D.connection (aVB p Y) p a = 0 := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  have jU := D.kV9 p
    hY.contDiffAt (mem_extChartAt_source p) a
  simp only [sub_self, fO] at jU
  have h := congrArg (e.symmL ℝ p) jU
  rw [e.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt _ _ p), map_zero] at h
  exact h
lemma tAJ (D : aO g) (p : M)
    {Y : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hY : Ql ℝ ∞ Y)
    (kJ : ∀ u, Poincare.Riemannian.aVo.awb
      (D.cPH p)
      (fun z => Poincare.Riemannian.aVo.awb
        (D.cPH p) Y z u) 0 u = 0)
    (a : Qb (𝓡 n) p) :
    D.connection (D.aiR
      (FiberBundle.extend (Qa ℝ (Fin n)) a)
      (aVB p Y)) p a = 0 := by
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qb (𝓡 n)) p
  let u := e.continuousLinearMapAt ℝ p a
  let Γ := D.cPH p
  let H : E → E := fun z => Poincare.Riemannian.aVo.awb Γ Y z u
  let Z := aVB p Y
  let X := FiberBundle.extend E a
  have hp := mem_extChartAt_source (I := 𝓡 n) p
  have hΓ : Qn ℝ ∞ Γ 0 := (D.odw p).contDiffAt
    ((joB p).mem_nhds (kV3 p))
  have hH : Qn ℝ ∞ H 0 :=
    (((hY.fderiv_right (by simp)).clm_apply contDiff_const).contDiffAt).add
      ((hΓ.clm_apply contDiffAt_const).clm_apply hY.contDiffAt)
  have hZ := dlC p hY.contDiffAt hp
  have hX := FiberBundle.contMDiffAt_extend (𝓡 n) E (k := ∞) a
  have hW := D.aPr hX hZ
  have joD := dlC p
    (by simpa only [sub_self] using hH) hp
  have heq : D.aiR X Z =ᶠ[𝓝 p]
      aVB p H := by
    filter_upwards [(extChartAt_source_mem_nhds (I := 𝓡 n) p)] with x hx
    have hx' := gqJ hx
    have hc := D.kV9 p hY.contDiffAt hx (X x)
    have hxu : e.continuousLinearMapAt ℝ x (X x) = u :=
      tAH p a hx
    rw [hxu] at hc
    have jU : e.continuousLinearMapAt ℝ x (D.aiR X Z x) =
        e.continuousLinearMapAt ℝ x (aVB p H x) := by
      rw [show e.continuousLinearMapAt ℝ x (aVB p H x) =
          H (extChartAt (𝓡 n) p x - extChartAt (𝓡 n) p p) from
        kV8 p H hx]
      exact hc
    have hh := congrArg (e.symmL ℝ x) jU
    simpa only [e.symmL_continuousLinearMapAt hx'] using hh
  have hconn := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hW.mdifferentiableAt (by simp)) (joD.mdifferentiableAt (by simp)) (by simp) heq
  change D.connection (D.aiR X Z) p a = 0
  rw [hconn]
  have hc := D.kV9 p
    (by simpa only [sub_self] using hH) hp a
  simp only [sub_self] at hc
  have hz : Poincare.Riemannian.aVo.awb Γ H 0 u = 0 := kJ u
  rw [hz] at hc
  have hh := congrArg (e.symmL ℝ p) hc
  change e.symmL ℝ p (e.continuousLinearMapAt ℝ p
    (D.connection (aVB p H) p a)) = e.symmL ℝ p 0 at hh
  rw [e.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt _ _ p), map_zero] at hh
  exact hh
theorem kV2 (D : aO g) (p : M)
    (v : Qb (𝓡 n) p) :
    ∃ (r : ℝ) (Y : Qa ℝ (Fin n) → Qa ℝ (Fin n)),
      0 < r ∧ Metric.ball 0 r ⊆ cZf (n := n) p ∧ Ql ℝ ∞ Y ∧
      aVB p Y p = v ∧
      (∀ u ∈ Metric.ball 0 r, ∀ t ∈ Icc (-1 : ℝ) 1,
        Qx (fun s : ℝ => Y (s • u))
          (-(D.cPH p (t • u) u (Y (t • u)))) t) ∧
      (∀ a, D.connection (aVB p Y) p a = 0) ∧
      (∀ a, D.connection (D.aiR
        (FiberBundle.extend (Qa ℝ (Fin n)) a)
        (aVB p Y)) p a = 0) := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  obtain ⟨r, Y, hr, hrU, hY, hY0, hpar, fO, kJ⟩ :=
    Poincare.Riemannian.aVo.tAK
      (joB p) (kV3 p)
      (D.odw p) (e.continuousLinearMapAt ℝ p v)
  refine ⟨r, Y, hr, hrU, hY, ?_, hpar,
    D.tAI p hY fO,
    D.tAJ p hY kJ⟩
  change e.symmL ℝ p (Y (extChartAt (𝓡 n) p p - extChartAt (𝓡 n) p p)) = v
  rw [sub_self, hY0, e.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt _ _ p)]
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
open Bundle Set
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
theorem zrK
    (bvI : ao8.{u} n) (D : arj F S)
    (bFf : cC5 F (k := 4)
      (fun p v => byg D p (v 0) (v 1) (v 2) (v 3)))
    (asq : cC5 F (k := 2)
      (fun p v => arB D p (v 0) (v 1)))
    (bau : Qj (gI n) 𝓘(ℝ) ∞ (afA D))
    (j4Q : Qj (gI n) 𝓘(ℝ) ∞ (cKL D))
    (fNl : ∀ U : Set F.Point, IsOpen U →
      ∀ V : as6 F, aBV F V U →
        Qf (gI n)
          ((gI n).prod
            𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))) ∞
          (fun p => TotalSpace.mk'
            (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
            p (aUw D V p)) U) : dnn D := by
  refine
    { zro := zrI
      zrp := zrL
      ijI := ?_
      zrq := ?_
      zrr := bFf
      e4_tensor := asq
      ena := D.zrM bvI
      bdO := bau
      zrs := j4Q
      pZW := ?_
      dde := fun t => bvI.gxk (S t).Point
        (S t).abN (D.at1 t)
      zrt := D.zrN
      e4_choice := D.ql7
      zrv := D.jED
      zrw := D.jZD
      zrx := D.zrO
      zry := D.zrP
      zrz := fNl
      zrA := ?_
      qlU := ?_
      zrB := ?_
      idw := ⟨zrl D fNl⟩ }
  · intro U hU V W hV hW p hp
    exact ql4 hU hV hW hp
  · intro U hU V hV p hp
    exact ql6 hU hV hp
  · have heq : bfH D =
        fun p => Real.sqrt (cKL D p) := by
      funext p
      exact (Real.sqrt_sq (show 0 ≤ bfH D p from
        Real.sqrt_nonneg _)).symm
    rw [heq]
    exact Real.continuous_sqrt.comp j4Q.continuous
  · intro U hU V W hV hW
    exact (fNl U hU W hW).clm_bundle_apply hV
  · intro D' U hU V hV p hp
    exact D.qlW D'
      ((hV.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
  · intro D' U hU V hV p hp
    exact D.zrF D'
      ((hV.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
theorem zrQ
    (bvI : ao8.{u} n)
    (v8 : ao8.{0} n)
    (D : arj F S) {T : a83}
    (cover : b08 F T)
    (bFf : cC5 F (k := 4)
      (fun p v => byg D p (v 0) (v 1) (v 2) (v 3)))
    (asq : cC5 F (k := 2)
      (fun p v => arB D p (v 0) (v 1)))
    (bau : Qj (gI n) 𝓘(ℝ) ∞ (afA D))
    (j4Q : Qj (gI n) 𝓘(ℝ) ∞ (cKL D)) :
    dnn D :=
  zrK bvI D bFf asq bau j4Q
    (fun _ hO _ hV => zri v8 D cover hO hV)
end PoincareMT
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X]
noncomputable def b7g (A : apE n X) (b : A.alS) :
    TopologicalSpace.Opens X :=
  ⟨(arN (A.box b)).target, (arN (A.box b)).open_target⟩
noncomputable def j4G (A : apE n X) (b c : A.alS)
    (p : X) : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  mnT A b c ((arN (A.box b)).symm p)
theorem qlB (A : apE n X) (b c : A.alS) :
    letI := aHZ A
    Qf (gI n)
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) ∞
      (j4G A b c) ((b7g A b : Set X) ∩ b7g A c) := by
  let := aAo (A.box b).interval
  let := aHZ A
  apply (zqb A b c).comp
    ((ezl A b).mono inter_subset_left)
  intro p hp
  refine ⟨mem_univ _, ?_⟩
  change (A.box b).tol9 ((arN (A.box b)).symm p) ∈
    (arN (A.box c)).target
  rw [drM (A.box b) hp.1]
  exact hp.2
theorem qll (A : apE n X) (b c : A.alS)
    (p : X) (hp : p ∈ (b7g A b : Set X) ∩ b7g A c)
    (v : Qa ℝ (Fin n)) :
    j4G A b c p v =
      (bQq A c p hp.2).symm (bQq A b p hp.1 v) :=
  (zpV A b c p hp.1 hp.2 v).symm
noncomputable def gNm (A : apE n X) :
    VectorPrebundle ℝ (Qa ℝ (Fin n)) (fun p ↦ bDE A p) :=
  letI := aHZ A
  qlC (b7g A) (fun b p hp ↦ (bQq A b p hp).symm)
    (bUv A) (j4G A)
    (fun b c ↦ (qlB A b c).continuousOn)
    (qll A)
theorem zqE (A : apE n X) :
    letI := aHZ A
    (gNm A).IsContMDiff (gI n) ∞ := by
  let := aHZ A
  apply zqF
  exact qlB A
noncomputable abbrev bUu (A : apE n X) :
    Qc (TotalSpace (Qa ℝ (Fin n)) (fun p ↦ bDE A p)) :=
  (gNm A).totalSpaceTopology
noncomputable abbrev b7f (A : apE n X) :
    letI := bUu A
    FiberBundle (Qa ℝ (Fin n)) (fun p ↦ bDE A p) :=
  (gNm A).toFiberBundle
theorem cvK (A : apE n X) :
    letI := bUu A
    letI := b7f A
    VectorBundle ℝ (Qa ℝ (Fin n)) (fun p ↦ bDE A p) :=
  (gNm A).toVectorBundle
theorem drK (A : apE n X) :
    letI := aHZ A
    letI := bUu A
    letI := b7f A
    letI := cvK A
    ContMDiffVectorBundle ∞ (Qa ℝ (Fin n)) (fun p ↦ bDE A p)
      (gI n) := by
  let := aHZ A
  let := bUu A
  let := b7f A
  let := cvK A
  let := zqE A
  exact (gNm A).contMDiffVectorBundle (gI n)
noncomputable def fqq (A : apE n X) (b : A.alS) :
    letI := bUu A
    Trivialization (Qa ℝ (Fin n))
      (π (Qa ℝ (Fin n)) (fun p ↦ bDE A p)) :=
  (gNm A).trivializationOfMemPretrivializationAtlas ⟨b, rfl⟩
theorem iGp (A : apE n X) (b : A.alS) :
    letI := bUu A
    letI := b7f A
    MemTrivializationAtlas (fqq A b) := by
  let := bUu A
  let := b7f A
  exact ⟨_, ⟨b, rfl⟩, rfl⟩
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure p7o {n : ℕ} {X : Type u} [Qc X]
    {A : apE n X} (R : GeneralizedFlowCarrierConclusion A)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) where
  geometry : bJN R Q hQ a
  horizontal : moa geometry
  zsq : qmb geometry
  bounds : qmc geometry
  domains : cvL.{u, u} geometry
  zss : mok domains
  qmh : cvL.{u, 0} geometry
  zst : mok qmh
  zsu : ∀ (t : ℝ) (p : (R.slices t).Point) (r : ℝ), 0 < r →
    ∀ K : mO, Nonempty (qme geometry t p r K)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
open PoincareMT.Homothety
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qc X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
  {P : bJN R Q hQ a}
noncomputable def j4Y (D : cvL.{u, u} P)
    (t : ℝ) (p : (R.slices t).Point) (r : ℝ) (K : mO)
    (e : eew R.e9 R.slices R.oZ t p r K) :
    eew P.realization.e9 P.realization.slices
      R.oZ (afw Q a t) (P.ag2 t p)
      (Real.sqrt Q * r) (alD Q hQ a K) := by
  let f := c3G P t p r
  refine {
    radius_pos := mul_pos (Real.sqrt_pos.mpr hQ) e.radius_pos
    aKG := (cmD Q hQ a K t).2 e.aKG
    embedding := mos
      (D.b7i _ K e.embedding) f.symm
    based := ?_ }
  intro x
  change (D.b7i _ K e.embedding).tol9
    (⟨afw Q a t,
      (cmD Q hQ a K t).2 e.aKG⟩,
      f.symm x) = x.val.val
  rw [D.eex]
  have htime : (P.bQr.diffeomorph K).symm
      ⟨afw Q a t,
        (cmD Q hQ a K t).2 e.aKG⟩ =
          ⟨t, e.aKG⟩ := by
    apply Subtype.ext
    rw [P.bQr.inverse_eq]
    exact caW Q hQ a t
  rw [htime]
  exact (e.based (f.symm x)).trans (ztd P t p r x)
noncomputable def mou (D : cvL.{u, u} P)
    (t : ℝ) (p : (R.slices t).Point) (r : ℝ) (hr : 0 < r) (K : mO)
    (e : eew P.realization.e9 P.realization.slices
      R.oZ (afw Q a t) (P.ag2 t p)
      (Real.sqrt Q * r) (alD Q hQ a K)) :
    eew R.e9 R.slices R.oZ t p r K := by
  let f := c3G P t p r
  refine {
    radius_pos := hr
    aKG := (cmD Q hQ a K t).1 e.aKG
    embedding := (D.b7i _ K).symm
      (mos e.embedding f)
    based := ?_ }
  intro x
  rw [D.j4S]
  change e.embedding.tol9 (P.bQr.diffeomorph K
    ⟨t, (cmD Q hQ a K t).1 e.aKG⟩, f x) = x.val.val
  have htime : P.bQr.diffeomorph K
      ⟨t, (cmD Q hQ a K t).1 e.aKG⟩ =
      ⟨afw Q a t, e.aKG⟩ := by
    apply Subtype.ext
    rw [P.bQr.ew2]
    rfl
  rw [htime]
  exact (e.based (f x)).trans (mot P t p r x)
theorem iGv (D : cvL.{u, u} P)
    (t : ℝ) (p : (R.slices t).Point) (r : ℝ) (K : mO)
    (e : eew R.e9 R.slices R.oZ t p r K)
    (s : (R.oZ.interval (alD Q hQ a K)).Point)
    (x : (P.realization.slices (afw Q a t)).abN.ball
      (P.ag2 t p) (Real.sqrt Q * r)) :
    (j4Y D t p r K e).embedding.tol9 (s, x) =
      e.embedding.tol9 ((P.bQr.diffeomorph K).symm s,
        (c3G P t p r).symm x) :=
  D.eex _ K e.embedding s ((c3G P t p r).symm x)
theorem mov (D : cvL.{u, u} P)
    (t : ℝ) (p : (R.slices t).Point) (r : ℝ) (hr : 0 < r) (K : mO)
    (e : eew P.realization.e9 P.realization.slices
      R.oZ (afw Q a t) (P.ag2 t p)
      (Real.sqrt Q * r) (alD Q hQ a K))
    (s : (R.oZ.interval K).Point) (x : (R.slices t).abN.ball p r) :
    (mou D t p r hr K e).embedding.tol9 (s, x) =
      e.embedding.tol9 (P.bQr.diffeomorph K s,
        c3G P t p r x) :=
  D.j4S _ K
    (mos e.embedding (c3G P t p r)) s x
noncomputable def ztj (D : cvL.{u, u} P)
    (t : ℝ) (p : (R.slices t).Point) (r : ℝ) (hr : 0 < r) (K : mO) :
    eew R.e9 R.slices R.oZ t p r K ≃
      eew P.realization.e9 P.realization.slices
        R.oZ (afw Q a t) (P.ag2 t p)
        (Real.sqrt Q * r) (alD Q hQ a K) where
  toFun := j4Y D t p r K
  invFun := mou D t p r hr K
  left_inv e := by
    apply qmI
    apply gNr
    funext z
    rcases z with ⟨s, x⟩
    rw [mov, iGv,
      Diffeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  right_inv e := by
    apply qmI
    apply gNr
    funext z
    rcases z with ⟨s, x⟩
    rw [iGv, mov,
      Diffeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
theorem zsv (D : cvL.{u, u} P)
    (t : ℝ) (p : (R.slices t).Point) (r : ℝ) (hr : 0 < r) (K : mO) :
    Nonempty (qme P t p r K) := by
  refine ⟨{
    gNp := c3G P t p r
    zsl := ztb P t p r
    fUw := ztc P t p r
    zso := mot P t p r
    j4T := ztj D t p r hr K
    zsp := ?_
    moh := ?_
    image_eq := ?_
    moi := moi Q hQ a K
    moj := moj Q hQ a K t r }⟩
  · intro e s x
    change (j4Y D t p r K e).embedding.tol9
      (s, c3G P t p r x) = _
    rw [iGv, Homeomorph.symm_apply_apply]
  · intro e s x
    change (mou D t p r hr K e).embedding.tol9
      (s, (c3G P t p r).symm x) = _
    rw [mov, Homeomorph.apply_symm_apply]
  · intro e
    ext q
    constructor
    · rintro ⟨⟨s, x⟩, rfl⟩
      exact ⟨((P.bQr.diffeomorph K).symm s,
        (c3G P t p r).symm x),
        (iGv D t p r K e s x).symm⟩
    · rintro ⟨⟨s, x⟩, rfl⟩
      refine ⟨(P.bQr.diffeomorph K s, c3G P t p r x), ?_⟩
      change (j4Y D t p r K e).embedding.tol9 _ = _
      rw [iGv, Diffeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
end PoincareMT.aNR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u v
open PoincareMT.Homothety
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qc X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
theorem qmg
    (H : dGw.{u, v} R.e9 R.oZ) :
    mok (f2r.{u, v} R Q hQ a) := by
  let D := f2r.{u, v} R Q hQ a
  refine {
    zsz := zto D
    zsA := qmO D
    zsB := ztp D
    zsC := qmP D
    zsD := ztq D
    zsE := qmJ D
    iGh := qmL D
    fgq := qmQ D
    iGi := ?_
    fgr := ?_
    j4U := j4U Q hQ a
    j4V := j4V Q hQ a
    iGj := ?_
    zsF := zth D
    zsG := zti D
    zsH := ztg H
    d7P := ztf }
  · intro C C' _ _ K e r j hr s x
    rw [D.eex, D.eex, hr]
  · intro C _ _ _ K e U r hr s x
    rw [D.iGu, D.iGu, hr]
  · intro C _ _ _ K B J h e dGx he b s x
    exact (qmQ D C K (J b) (h b) e (dGx b)
      (fun t y ↦ (he b t y).symm) s x).symm
end PoincareMT.aNR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
open PoincareMT.Homothety
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qc X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
theorem iGy (t : ℝ) :
    aI5 (R.slices t).abN
      ((aYh R Q hQ a).realization.slices (afw Q a t)).abN
      ((aYh R Q hQ a).ag2 t) Q :=
  b4U _ _ _ Q hQ ((aYh R Q hQ a).ijE t)
theorem iGz (p : R.e9.Point) :
    (aYh R Q hQ a).ag2 (R.e9.rW p)
      (aOx R.slices p) =
        aOx (aYh R Q hQ a).realization.slices p := by
  apply Subtype.ext
  exact (aYh R Q hQ a).b1d _ _
theorem gNt (p : R.e9.Point) (v : R.e9.Horizontal p) :
    mfderiv (𝓡 n) (𝓡 n)
      ((aYh R Q hQ a).ag2 (R.e9.rW p))
      (aOx R.slices p)
      (((R.slices (R.e9.rW p)).aoE
        (aOx R.slices p)).symm v) =
      (((aYh R Q hQ a).realization.slices
        ((aYh R Q hQ a).realization.e9.rW p)).aoE
        (aOx (aYh R Q hQ a).realization.slices p)).symm
          ((aYh R Q hQ a).horizontal p v) := by
  let P := aYh R Q hQ a
  apply ((P.realization.slices (P.realization.e9.rW p)).aoE
    (aOx P.realization.slices p)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply Subtype.ext
  have h := P.jGl (R.e9.rW p) (aOx R.slices p)
    (((R.slices (R.e9.rW p)).aoE
      (aOx R.slices p)).symm v)
  rw [iGz] at h
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h
variable (D : arj R.e9 R.slices)
  (D' : arj (aYh R Q hQ a).realization.e9
    (aYh R Q hQ a).realization.slices)
theorem zts (p : R.e9.Point)
    (v w z q : R.e9.Horizontal p) :
    byg D' p ((aYh R Q hQ a).horizontal p v)
      ((aYh R Q hQ a).horizontal p w)
      ((aYh R Q hQ a).horizontal p z)
      ((aYh R Q hQ a).horizontal p q) = Q * byg D p v w z q := by
  let x := aOx R.slices p
  let j := (R.slices (R.e9.rW p)).aoE x
  have h := (iGy (R := R) (Q := Q) (hQ := hQ) (a := a)
    (R.e9.rW p)).dNA (D.at1 (R.e9.rW p))
      (D'.at1 (afw Q a (R.e9.rW p))) x
      (j.symm v) (j.symm w) (j.symm z) (j.symm q)
  dsimp only [x, j] at h
  erw [iGz, gNt (R := R) (Q := Q) (a := a) p v,
    gNt (R := R) (Q := Q) (a := a) p w,
    gNt (R := R) (Q := Q) (a := a) p z,
    gNt (R := R) (Q := Q) (a := a) p q] at h
  exact h
theorem moA (p : R.e9.Point) (v w : R.e9.Horizontal p) :
    arB D' p ((aYh R Q hQ a).horizontal p v)
      ((aYh R Q hQ a).horizontal p w) = arB D p v w := by
  let x := aOx R.slices p
  let j := (R.slices (R.e9.rW p)).aoE x
  have h := (iGy (R := R) (Q := Q) (hQ := hQ) (a := a)
    (R.e9.rW p)).b86 (D.at1 (R.e9.rW p))
      (D'.at1 (afw Q a (R.e9.rW p))) x (j.symm v) (j.symm w)
  dsimp only [x, j] at h
  erw [iGz, gNt (R := R) (Q := Q) (a := a) p v,
    gNt (R := R) (Q := Q) (a := a) p w] at h
  exact h
theorem ztt (p : R.e9.Point) :
    afA D' p = afA D p / Q := by
  have h := (iGy (R := R) (Q := Q) (hQ := hQ) (a := a)
    (R.e9.rW p)).scalar_eq (D.at1 (R.e9.rW p))
      (D'.at1 (afw Q a (R.e9.rW p)))
      (aOx R.slices p)
  rw [iGz] at h
  exact h
theorem qmT (p : R.e9.Point) :
    bfH D' p = bfH D p / Q := by
  have h := (iGy (R := R) (Q := Q) (hQ := hQ) (a := a)
    (R.e9.rW p)).bEU (D.at1 (R.e9.rW p))
      (D'.at1 (afw Q a (R.e9.rW p)))
      (aOx R.slices p)
  rw [iGz] at h
  exact h
theorem ztu (p : R.e9.Point) :
    cKL D' p = cKL D p / Q ^ 2 := by
  unfold cKL
  rw [qmT D D', div_pow]
end PoincareMT.aNR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qc X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
theorem zsf (P : bJN R Q hQ a)
    (H : moa P) : qmc P where
  apC D D' E K := by
    simp only [H.norm_eq D D', div_le_div_iff_of_pos_right hQ]
  zsg D D' E r _hr := by
    have aao : 1 / (Real.sqrt Q * r) ^ 2 = (1 / r ^ 2) / Q := by
      rw [mul_pow, Real.sq_sqrt hQ.le, div_div, mul_comm]
    simp only [H.norm_eq D D', aao, div_le_div_iff_of_pos_right hQ]
  aUB t x r κ _hr _hκ := by
    have hs : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
    have xg : Real.rpow Q ((n : ℝ) / 2) = Real.sqrt Q ^ n := by
      rw [Real.rpow_eq_pow, Real.rpow_div_two_eq_sqrt (n : ℝ) hQ.le, Real.rpow_natCast]
    have z9 := (H.dde t).b4V ((R.slices t).abN.ball x r)
    rw [(H.dde t).ceW] at z9
    rw [z9, xg]
    have hleft : ENNReal.ofReal (κ * (Real.sqrt Q * r) ^ n) =
        ENNReal.ofReal (Real.sqrt Q ^ n) * ENNReal.ofReal (κ * r ^ n) := by
      rw [mul_pow]
      have heq : κ * (Real.sqrt Q ^ n * r ^ n) = Real.sqrt Q ^ n * (κ * r ^ n) := by ring
      rw [heq, ENNReal.ofReal_mul (pow_nonneg hs.le n)]
    rw [hleft]
    exact ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr (pow_pos hs n)).ne' ENNReal.ofReal_ne_top
  zsh r r₀ := by
    have hs : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
    simp only [mul_pos_iff_of_pos_left hs, mul_le_mul_iff_right₀ hs]
  zsi D D' p hscalar htime := by
    constructor
    · change P.cik.atlas.time p = 0
      rw [P.cik.asE]
      change afw Q a (R.e9.rW p) = 0
      rw [← htime]
      simp only [afw, sub_self, mul_zero]
    · rw [H.scalar_eq D D' p, ← hscalar, div_self hQ.ne']
end PoincareMT.aNR
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure qnk
    (F : kW.{u})
    (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier]
    (C : a8b
      (F.slice (F.event T hT).kQ) (F.slice T)) where
  moO : ∀ i : Fin (F.event T hT).w6,
    ∃ j : Fin C.a4D, C.kind j = .awG ∧
      Set.Subset ((F.event T hT).caps i).carrier (C.bA8 j)
structure fqC
    (F : kW.{u})
    (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] where
  conclusion : a8b
    (F.slice (F.event T hT).kQ) (F.slice T)
  gNx : qnk F T hT conclusion
structure iGG
    (F : kW.{u})
    (T : ℝ) (hT : T ∈ F.lG)
    [IsEmpty (F.slice T).carrier] where
  conclusion : a8b
    (F.slice (F.aPe T hT).kQ) (F.slice T)
  qnl : ∀ i, conclusion.kind i ≠ .awG
structure bIG (F : kW.{u}) where
  admissible : ayj F
  fZt :
    ∀ (T : ℝ) (hT : T ∈ F.lG)
      [Nonempty (F.slice T).carrier],
      Nonempty (fqC F T hT)
  moL :
    ∀ (T : ℝ) (hT : T ∈ F.lG)
      [IsEmpty (F.slice T).carrier],
      Nonempty (iGG F T hT)
abbrev ytL
    {g₀ : k5} (D : ayb.{u} g₀)
    (T : ℝ) (hT : T ∈ D.flow.lG)
    [Nonempty (D.flow.slice T).carrier] :=
  fqC D.flow T hT
abbrev pUm
    {g₀ : k5} (D : ayb.{u} g₀) :=
  bIG D.flow
end PoincareMT
end
section
noncomputable section
open CategoryTheory HomologicalComplex
open Poincare.Topology
open scoped unitInterval
universe u
namespace PoincareMT.Topology.a41
variable {E : Type u} [Qc E] (D : Set E) (t : ℝ)
def kv9 : Set (E × ℝ) :=
  {p | (p.2 = 0 ∨ p.1 ∉ D) ∧ |p.2| < t}
def kv8 : C(kv9 D t, E) :=
  ⟨fun p => p.val.1, continuous_fst.comp continuous_subtype_val⟩
def i49 (ht : 0 < t) : C(E, kv9 D t) :=
  ⟨fun u => ⟨(u, 0), Or.inl rfl, by simpa using ht⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
def ac5Y (ht : 0 < t) :
    ContinuousMap.Homotopy
      ((i49 D t ht).comp (kv8 D t))
      (ContinuousMap.id (kv9 D t)) where
  toFun q := ⟨(q.2.val.1, (q.1 : ℝ) * q.2.val.2), by
    have hb : |(q.1 : ℝ) * q.2.val.2| ≤ |q.2.val.2| := by
      rw [abs_mul, abs_of_nonneg q.1.property.1]
      exact mul_le_of_le_one_left (abs_nonneg _) q.1.property.2
    refine ⟨?_, hb.trans_lt q.2.property.2⟩
    rcases q.2.property.1 with hz | hu
    · exact Or.inl (by rw [hz, mul_zero])
    · exact Or.inr hu⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_snd).fst.prodMk
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd).snd)
  map_zero_left x := by
    apply Subtype.ext
    change (x.val.1, (0 : ℝ) * x.val.2) = (x.val.1, 0)
    rw [zero_mul]
  map_one_left x := by
    apply Subtype.ext
    change (x.val.1, (1 : ℝ) * x.val.2) = x.val
    simp only [one_mul, Prod.mk.eta]
theorem ac5P (ht : 0 < t) (n : Nat) :
    IsIso (homologyMap (aqg (i49 D t ht)
      (A := Dᶜ) (B := (kv8 D t) ⁻¹' Dᶜ) (fun _ hx => hx)) n) := by
  exact ac5Z
    (i49 D t ht) (kv8 D t)
    (fun _ hx => hx) (fun _ hx => hx) (ContinuousMap.Homotopy.refl _)
    (ac5Y D t ht) (fun _ _ hx => hx) (fun _ _ hx => hx) n
end PoincareMT.Topology.a41
end
end
section
open Set
universe u
namespace PoincareMT.Topology.a41
open Poincare.Topology
variable {X : Type u} [Qc X] [T2Space X] {d : Nat}
theorem ac6x
    (A : g0L X d) (K : Set X)
    (a : aiG K d) :
    IsLocallyConstant (fun x : K =>
      Even (ahH (singleton_subset_iff.mpr x.property) d a)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  let ax := ahH
    (singleton_subset_iff.mpr x.property) d a
  let m : Int := (A.localFrame x x (A.diE x)).symm ax
  let b := A.basis x m
  have hxS : (x : X) ∈ A.support x := A.d03 x (A.diE x)
  have hax : ax = ahH
      (singleton_subset_iff.mpr hxS) d b := by
    change ax = A.localFrame x x (A.diE x) m
    exact ((A.localFrame x x (A.diE x)).apply_symm_apply ax).symm
  obtain ⟨V, hV, hxV, heq⟩ := nmW
    K (A.support x) d a b x x.property hxS hax
  let U : Set K := (Subtype.val : K → X) ⁻¹' (A.baseSet x ∩ V)
  refine ⟨U, ((A.isOpen_baseSet x).inter hV).preimage continuous_subtype_val,
    ⟨A.diE x, hxV⟩, ?_⟩
  intro y hy
  apply propext
  have hyS : (y : X) ∈ A.support x := A.d03 x hy.1
  have hey := heq y ⟨⟨y.property, hyS⟩, hy.2⟩
  have hby : ahH
      (singleton_subset_iff.mpr hyS) d b = A.localFrame x y hy.1 m := rfl
  change Even (ahH
    (singleton_subset_iff.mpr y.property) d a) ↔ Even ax
  rw [hey, hby]
  have ac6y : A.localFrame x x (A.diE x) m = ax :=
    (A.localFrame x x (A.diE x)).apply_symm_apply ax
  rw [← ac6y]
  exact ((A.localFrame x y hy.1).toAddEquiv.ekB m).trans
    ((A.localFrame x x (A.diE x)).toAddEquiv.ekB m).symm
theorem ac6z
    (A : g0L X d) (K : Set X) (hK : IsPreconnected K)
    (a : aiG K d) {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    Even (ahH (singleton_subset_iff.mpr hx) d a) ↔
      Even (ahH (singleton_subset_iff.mpr hy) d a) := by
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  exact Iff.of_eq
    ((ac6x A K a).apply_eq_of_preconnectedSpace
      ⟨x, hx⟩ ⟨y, hy⟩)
theorem ac57
    [Qd (Qa ℝ (Fin 3)) X]
    (K : Set X) (hK : IsPreconnected K) (a : aiG K 3)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    Even (ahH (singleton_subset_iff.mpr hx) 3 a) ↔
      Even (ahH (singleton_subset_iff.mpr hy) 3 a) := by
  obtain ⟨A⟩ := fzy (X := X)
  exact ac6z A K hK a hx hy
end PoincareMT.Topology.a41
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.bhy
private theorem adrO {G : Type*} [Group G]
    (f : G →* DihedralGroup 0)
    (hzero : DihedralGroup.sr 0 ∈ f.range) (hone : DihedralGroup.sr 1 ∈ f.range) :
    ¬ Finite G := by
  intro hfinite
  let : Finite G := hfinite
  have hr : DihedralGroup.r 1 ∈ f.range := by
    simpa only [DihedralGroup.sr_mul_sr, sub_zero] using f.range.mul_mem hzero hone
  have hk (k : ℤ) : DihedralGroup.r (k : ZMod 0) ∈ f.range := by
    have he : (DihedralGroup.r (1 : ZMod 0)) ^ k = DihedralGroup.r (k : ZMod 0) := by
      rw [DihedralGroup.r_zpow, one_mul]
      rfl
    rw [← he]
    exact f.range.zpow_mem hr k
  let : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hi : Function.Injective (fun k : ℤ =>
      (⟨DihedralGroup.r (k : ZMod 0), hk k⟩ : f.range)) := by
    intro a b h
    exact DihedralGroup.r.inj (congrArg Subtype.val h)
  let : Finite ℤ := Finite.of_injective _ hi
  exact not_finite ℤ
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
theorem wck (D : bhy M) :
    ∃ b : M, Infinite (FundamentalGroup M b) := by
  let U := D.ayh ∪ D.c6s
  let V := D.aGn ∪ D.c6s
  have hU : IsOpen U := D.bC6.union D.bMk
  have hV : IsOpen V := D.bAM.union D.bMk
  have hUV : IsSimplyConnected (U ∩ V) := by
    change IsSimplyConnected
      ((D.ayh ∪ D.c6s) ∩ (D.aGn ∪ D.c6s))
    rw [D.adrP]
    exact D.kyr
  obtain ⟨b, hb⟩ := D.kyr.nonempty
  let bU : U := ⟨b, Or.inr hb⟩
  let bV : V := ⟨b, Or.inr hb⟩
  obtain ⟨f, hf⟩ := VanKampen.rWf D.ayh D.c6s
    D.bC6 D.bMk D.kyr.isPathConnected
    D.adrQ (DihedralGroup.sr 0)
    (fun x => D.cJa.rWe x 0) bU hb
  obtain ⟨g, hg⟩ := VanKampen.rWf D.aGn D.c6s
    D.bAM D.bMk D.kyr.isPathConnected
    D.adrR (DihedralGroup.sr 1)
    (fun x => D.fSg.rWe x 1) bV hb
  obtain ⟨φ, hφf, hφg⟩ := VanKampen.adrT U V hUV bU
    (Or.inr hb) hU hV D.adrU f g
  exact ⟨b, not_finite_iff_infinite.mp
    (adrO φ (hφf hf) (hφg hg))⟩
end PoincareMT.bhy
end
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
theorem abyg
    {X E : Type*} [Qc X]
    [Qm E] [Qv ℝ E]
    {L C : Set X} (hL : IsClosed L) (hLC : L ⊆ C)
    {q : ℝ → X}
    (hzero : q 0 ∈ frontier L) (hone : q 1 ∈ frontier L)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, q t ∉ L)
    (hqC : MapsTo q (Icc (0 : ℝ) 1) C)
    {F : X → E} (hF : InjOn F C)
    (K A P D : SimplicialComplex ℝ E) (hAK : A ≤ K) (hDK : D ≤ K)
    (hA : A.space = F '' (q '' Icc (0 : ℝ) 1))
    (hP : P.space = F '' L) (hD : D.space = F '' frontier L) :
    A.space ∩ P.space = {F (q 0), F (q 1)} ∧
    A.space ∩ D.space = {F (q 0), F (q 1)} ∧
    F (q 0) ∈ A.vertices ∧ F (q 0) ∈ D.vertices ∧
    F (q 1) ∈ A.vertices ∧ F (q 1) ∈ D.vertices := by
  classical
  have hqL : q '' Icc (0 : ℝ) 1 ∩ L = {q 0, q 1} := by
    ext x
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, htL⟩
      by_cases ht0 : t = 0
      · subst t
        exact mem_insert _ _
      by_cases ht1 : t = 1
      · subst t
        exact mem_insert_of_mem _ (mem_singleton _)
      exact False.elim (kZ t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),
        lt_of_le_of_ne ht.2 ht1⟩ htL)
    · intro hx
      rcases mem_insert_iff.mp hx with rfl | hx
      · exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hL.frontier_subset hzero⟩
      · rcases mem_singleton_iff.mp hx with rfl
        exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hL.frontier_subset hone⟩
  have hqD : q '' Icc (0 : ℝ) 1 ∩ frontier L = {q 0, q 1} := by
    apply Subset.antisymm
    · exact (inter_subset_inter_right _ hL.frontier_subset).trans hqL.subset
    · intro x hx
      rcases mem_insert_iff.mp hx with rfl | hx
      · exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hzero⟩
      · rcases mem_singleton_iff.mp hx with rfl
        exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hone⟩
  have d9K : q '' Icc (0 : ℝ) 1 ⊆ C := image_subset_iff.mpr hqC
  have hAP : A.space ∩ P.space = {F (q 0), F (q 1)} := by
    rw [hA, hP, ← hF.image_inter d9K hLC, hqL, image_pair]
  have hAD : A.space ∩ D.space = {F (q 0), F (q 1)} := by
    rw [hA, hD, ← hF.image_inter d9K (hL.frontier_subset.trans hLC), hqD, image_pair]
  have hfinite : (A.space ∩ D.space).Finite := by
    rw [hAD]
    exact (finite_singleton _).insert _
  have h0 : F (q 0) ∈ A.space ∩ D.space := hAD.symm.subset (mem_insert _ _)
  have h1 : F (q 1) ∈ A.space ∩ D.space :=
    hAD.symm.subset (mem_insert_of_mem _ (mem_singleton _))
  have hv0 := dZA hAK hDK hfinite h0.1 h0.2
  have hv1 := dZA hAK hDK hfinite h1.1 h1.2
  exact ⟨hAP, hAD, hv0.1, hv0.2, hv1.1, hv1.2⟩
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
theorem m0O
    {E : Type*} [Qm E] [Qv ℝ E]
    {K A D : SimplicialComplex ℝ E} (hAK : A ≤ K)
    (kL : ∀ t ∈ K.faces, (∀ p ∈ t, p ∈ D.vertices) → t ∈ D.faces)
    (hfinite : (A.space ∩ D.space).Finite)
    {s : Finset E} (hs : s ∈ A.faces) (hcard : s.card = 2) :
    ∃ p ∈ s, p ∉ D.vertices := by
  classical
  by_contra h
  have hall : ∀ p ∈ s, p ∈ D.vertices := by
    intro p hp
    by_contra hpD
    exact h ⟨p, hp, hpD⟩
  have hsD : s ∈ D.faces := kL s (hAK hs) hall
  have cQ : MapsTo id (convexHull ℝ (s : Set E)) (A.space ∩ D.space) :=
    fun _ hx => ⟨A.convexHull_subset_space hs hx, D.convexHull_subset_space hsD hx⟩
  have hle : s.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact (convex_convexHull ℝ (s : Set E)).isPreconnected.constant_of_mapsTo
      hfinite.isDiscrete continuousOn_id cQ
      (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy)
  omega
end Geometry.SimplicialComplex
end
