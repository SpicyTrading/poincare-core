/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Instances.Shrink
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Basic
import PoincareCore.Part018
import PoincareCore.Part017
import PoincareCore.Part019
import PoincareCore.Part021
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => MDifferentiableAt
local notation:max "Qg" => IsManifold
local notation:max "Qh" => NormedSpace
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => ContMDiffAt
local notation:max "Qk" => HasDerivAt
local notation:max "Ql" => ContDiffAt
local notation:max "Qm" => IsContinuousRiemannianBundle
local notation:max "Qn" => OpenPartialHomeomorph
local notation:max "Qo" => ContDiffOn
local notation:max "Qp" => ContMDiffOn
local notation:max "Qq" => MeasurableSpace
local notation:max "Qr" => IsCompact
local notation:max "Qs" => InnerProductSpace
local notation:max "Qt" => HasCompactSupport
local notation:max "Qu" => Continuous
local notation:max "Qv" => BorelSpace
local notation:max "Qw" => ContDiff
local notation:max "Qx" => IntervalIntegrable
local notation:max "Qy" => DifferentiableAt
local notation:max "Qz" => ContMDiff
local notation:max "Ja" => MetricSpace
local notation:max "Jb" => IsLocalDiffeomorph
local notation:max "Jc" => EMetricSpace
local notation:max "Jd" => CompleteSpace
local notation:max "Je" => EuclideanHalfSpace
local notation:max "Jf" => LipschitzOnWith
local notation:max "Jg" => LocallyCompactSpace
local notation:max "Jh" => OrthonormalBasis
local notation:max "Ji" => TendstoUniformlyOn
local notation:max "Jj" => ContinuousMap
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
section
set_option autoImplicit true
open Set Function
open scoped Topology ContDiff Manifold
noncomputable section
namespace Poincare.Manifold
variable {n : ℕ} {E : Type*} [Qd E] [Qh ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [Qc M]
  [Qe E M] [Qg 𝓘(ℝ, E) ∞ M]
theorem kFS
    (hn : Module.finrank ℝ E = n + 1) (K : Set M)
    (amb : K → Qn M (Qa ℝ (Fin (n + 1))))
    (bpR : ∀ a : K, (a : M) ∈ (amb a).source ∧
      Qp 𝓘(ℝ, E) (𝓡 (n + 1)) ∞ (amb a) (amb a).source ∧
      Qp (𝓡 (n + 1)) 𝓘(ℝ, E) ∞ (amb a).symm (amb a).target ∧
      (amb a).IsImage K {y | 0 ≤ y 0}) :
    ∃ (CS : Qe (Je (n + 1)) K)
      (rel : K → Qn K (Je (n + 1)))
      (hsource : ∀ x : K, x ∈ (rel x).source),
      CS = kFQ rel hsource ∧
      @IsManifold ℝ _ (Qa ℝ (Fin (n + 1))) _ _
        (Je (n + 1)) _ (𝓡∂ (n + 1)) ∞ K _ CS ∧
      Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞
        (fun x : K => (x : M)) := by
  let H := Je (n + 1)
  let I := 𝓡∂ (n + 1)
  let rel : K → Qn K H := fun a =>
    fCl (amb a) (bpR a).2.2.2 a (bpR a).1
  have hsource (a : K) : a ∈ (rel a).source := by
    change a.1 ∈ (amb a).source
    exact (bpR a).1
  let CS : Qe H K := kFQ rel hsource
  have cj2 : @IsManifold ℝ _ (Qa ℝ (Fin (n + 1))) _ _
      H _ I ∞ K _ CS := by
    letI : Qe H K := CS
    apply isManifold_of_contDiffOn I ∞ K
    rintro e e' ⟨a, rfl⟩ ⟨b, rfl⟩
    let ea := amb a
    let eb := amb b
    let k := ea.symm.trans eb
    let r := I.symm ⁻¹' ((rel a).symm.trans (rel b)).source ∩ range I
    have hk : Qo ℝ ∞ k k.source := by
      apply (contMDiffOn_iff_contDiffOn).mp
      exact (bpR b).2.1.comp ((bpR a).2.2.1.mono (fun x hx => hx.1))
        (fun x hx => hx.2)
    apply so7 I k.open_source hk
      (fun x hx => by
        rcases hx.1 with h
        have bKI := h.1
        have hB := h.2
        have hxI : I (I.symm x) = x := I.right_inv hx.2
        have nLS : ((I.symm x).val : Qa ℝ (Fin (n + 1))) ∈ ea.target := by
          change ((I.symm x).val : Qa ℝ (Fin (n + 1))) ∈ ea.target at bKI
          exact bKI
        have hAx : x ∈ ea.target := by
          rw [← hxI]
          exact nLS
        have hco :
            (((rel a).symm (I.symm x) : K) : M) = ea.symm x := by
          have hc := nLR ea (bpR a).2.2.2 a
            (bpR a).1 nLS
          have kFT : ((I.symm x).val : Qa ℝ (Fin (n + 1))) = x := by
            exact I.right_inv hx.2
          change (((rel a).symm (I.symm x) : K) : M) = ea.symm ((I.symm x).val) at hc
          rw [kFT] at hc
          exact hc
        have hBx : ea.symm x ∈ eb.source := by
          change (((rel a).symm (I.symm x) : K) : M) ∈ eb.source at hB
          rw [hco] at hB
          exact hB
        exact ⟨hAx, hBx⟩)
    intro x hx
    have hxI : I (I.symm x) = x := I.right_inv hx.2
    have bKI := hx.1.1
    change ((I.symm x).val : Qa ℝ (Fin (n + 1))) ∈ ea.target at bKI
    have kFU :
        (((rel a).symm (I.symm x) : K) : M) = ea.symm x := by
      have hc := nLR ea (bpR a).2.2.2 a
        (bpR a).1 bKI
      have kFT : ((I.symm x).val : Qa ℝ (Fin (n + 1))) = x := by
        exact I.right_inv hx.2
      change (((rel a).symm (I.symm x) : K) : M) = ea.symm ((I.symm x).val) at hc
      rw [kFT] at hc
      exact hc
    have kFV := hx.1.2
    change ((rel b) ((rel a).symm (I.symm x)) : H).val = k x
    have bBJ : (rel a).symm (I.symm x) ∈ (rel b).source := kFV
    have kFW :
        (((rel b) ((rel a).symm (I.symm x)) : H).val :
          Qa ℝ (Fin (n + 1))) =
          eb (((rel a).symm (I.symm x) : K) : M) := by
      exact nLQ (amb b) (bpR b).2.2.2 b
        (bpR b).1 bBJ
    rw [kFW, kFU]
    rfl
  refine ⟨CS, rel, hsource, rfl, cj2, ?_⟩
  letI : Qe H K := CS
  letI : @IsManifold ℝ _ (Qa ℝ (Fin (n + 1))) _ _
      H _ I ∞ K _ CS := cj2
  refine ⟨?_, Topology.IsEmbedding.subtypeVal⟩
  refine ⟨PUnit, by infer_instance, by infer_instance, ?_⟩
  intro a
  have ha : a ∈ (rel a).source := hsource a
  let B : Qa ℝ (Fin (n + 1)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hn])
  let cod : Qn M E :=
    (amb a).trans B.toHomeomorph.toOpenPartialHomeomorph
  have jdZ : cod ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := by
    apply cod.mem_maximalAtlas_of_contMDiffOn
    · simpa [cod, OpenPartialHomeomorph.trans_source, Function.comp_def] using
        ((ContinuousLinearEquiv.contDiff B).contMDiff.contMDiffOn.comp
          (bpR a).2.1 (fun x hx => (amb a).map_source hx))
    · simpa [cod, OpenPartialHomeomorph.trans_target, Function.comp_def] using
        ((bpR a).2.2.1.comp
          (ContinuousLinearEquiv.contDiff B.symm).contMDiff.contMDiffOn
          (by
            intro x hx
            change B.symm x ∈ (amb a).target at hx
            exact hx))
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts
    (x := a) (f := fun x : K => (x : M))
    ((ContinuousLinearEquiv.prodUnique ℝ
      (Qa ℝ (Fin (n + 1))) _).trans B)
    (rel a) cod ?_ ?_ ?_ ?_ ?_ ?_
  · exact ha
  · simpa [cod, OpenPartialHomeomorph.trans_source] using (bpR a).1
  · change rel a ∈ IsManifold.maximalAtlas I ∞ K
    exact IsManifold.subset_maximalAtlas (chart_mem_atlas H a)
  · exact jdZ
  · intro x hx
    change (x : M) ∈ (amb a).source at hx
    simpa [cod, OpenPartialHomeomorph.trans_source] using hx
  · intro x hx
    let y : K := ((rel a).extend I).symm x
    change (cod.extend 𝓘(ℝ, E)) (y : M) =
      ((ContinuousLinearEquiv.prodUnique ℝ
        (Qa ℝ (Fin (n + 1))) _).trans B) (x, 0)
    have hy : y ∈ (rel a).source := by
      simpa [y, OpenPartialHomeomorph.extend_source] using
        ((rel a).extend I).map_target hx
    have hrel := nLQ (amb a) (bpR a).2.2.2 a
      (bpR a).1 hy
    have hI : I (rel a (y : K)) = x := by
      have hright := (rel a).extend I |>.right_inv hx
      simpa [y, OpenPartialHomeomorph.extend_coe] using hright
    calc
      (cod.extend 𝓘(ℝ, E)) (y : M) = B (amb a (y : M)) := by
        simp [cod, Function.comp_apply]
      _ = B (I (rel a y)) := by
        congr 1
        exact hrel.symm
      _ = B x := by rw [hI]
      _ = ((ContinuousLinearEquiv.prodUnique ℝ
        (Qa ℝ (Fin (n + 1))) PUnit.{u_1+1}).trans B) (x, 0) := by
        rfl
theorem nLT
    (hn : Module.finrank ℝ E = n + 1) {f : M → ℝ}
    (hf : Qz 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (c : ℝ)
    (hc : ∀ x, f x = c →
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)) :
    ∃ (K : Set M) (CS : Qe (Je (n + 1)) K)
      (rel : K → Qn K (Je (n + 1)))
      (hsource : ∀ x : K, x ∈ (rel x).source),
      K = {x | c ≤ f x} ∧
      CS = kFQ rel hsource ∧
      @IsManifold ℝ _ (Qa ℝ (Fin (n + 1))) _ _
        (Je (n + 1)) _ (𝓡∂ (n + 1)) ∞ K _ CS ∧
      Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞
        (fun x : K => (x : M)) := by
  let K : Set M := {x | c ≤ f x}
  choose amb bpR using fun a : K =>
    spe hn hf c hc a.1 a.2
  obtain ⟨CS, rel, hsource, heq, cj2, hemb⟩ :=
    kFS hn K amb bpR
  exact ⟨K, CS, rel, hsource, rfl, heq, cj2, hemb⟩
end Poincare.Manifold
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff
namespace PoincareMT.bcx
local notation "I₃" => 𝓘(ℝ, bjC)
theorem yIb
    {M Y : Type*} [Qc M] [Qc Y] [CompactSpace Y]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    {s : ℝ} (hs : 0 < s) (e : (Y × Ioo (-s) s) ≃ₜ U)
    (hcenter : ∀ y : Y, (e (y, ⟨0, neg_lt_zero.mpr hs, hs⟩) : M) ∈ V) :
    ∃ (t : ℝ) (ht : 0 < t) (W : Set M), IsOpen W ∧ W ⊆ V ∧
      ∃ d : (Y × Ioo (-t) t) ≃ₜ W,
        ∀ y : Y, (d (y, ⟨0, neg_lt_zero.mpr ht, ht⟩) : M) =
          (e (y, ⟨0, neg_lt_zero.mpr hs, hs⟩) : M) := by
  let z : Ioo (-s) s := ⟨0, neg_lt_zero.mpr hs, hs⟩
  let O : Set (Y × Ioo (-s) s) := (fun q => (e q : M)) ⁻¹' V
  have hO : IsOpen O := hV.preimage (continuous_subtype_val.comp e.continuous)
  have hzero : (univ : Set Y) ×ˢ ({z} : Set (Ioo (-s) s)) ⊆ O := by
    rintro ⟨y, v⟩ ⟨_, hv⟩
    have hvz : v = z := hv
    subst v
    exact hcenter y
  obtain ⟨A, B, _, hB, hYA, hzB, hAB⟩ := generalized_tube_lemma
    (isCompact_univ : Qr (univ : Set Y)) isCompact_singleton hO hzero
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp hB z (hzB (mem_singleton z))
  let t := min r s / 2
  have ht : 0 < t := half_pos (lt_min hr hs)
  have htr : t < r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)
  have hts : t < s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
  have hsub : Ioo (-t) t ⊆ Ioo (-s) s := Ioo_subset_Ioo (by linarith) hts.le
  let j : (Y × Ioo (-t) t) → (Y × Ioo (-s) s) := Prod.map id (inclusion hsub)
  have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap
    (IsOpenEmbedding.inclusion hsub (isOpen_Ioo.preimage continuous_subtype_val))
  let F : (Y × Ioo (-t) t) → M := fun q => (e (j q) : M)
  have hF : IsOpenEmbedding F := hU.isOpenEmbedding_subtypeVal.comp
    (e.isOpenEmbedding.comp hj)
  refine ⟨t, ht, range F, hF.isOpen_range, ?_, hF.isEmbedding.toHomeomorph, ?_⟩
  · rintro _ ⟨⟨y, v⟩, rfl⟩
    apply hAB
    refine ⟨hYA (mem_univ y), hrB ?_⟩
    change dist (v : ℝ) 0 < r
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [v.property.1], by linarith [v.property.2]⟩
  · intro y
    rfl
theorem yIe
    {M Y : Type*} [Qc M] [Qc Y]
    [CompactSpace Y] [ConnectedSpace Y]
    (e : Qn M bjC)
    {U : Set M} (hU : IsOpen U) (hUe : U ⊆ e.source)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (c : (Y × Ioo (-s) s) ≃ₜ U)
    (himage : ∀ y : Y, e (c (y, ⟨0, neg_lt_zero.mpr hs, hs⟩)) ∈ ball 0 r)
    {f : M → ℝ} (hf : Qi (f ∘ e.symm) (closedBall 0 r)) {a : ℝ}
    (oW : ∀ y : Y, f (c (y, ⟨0, neg_lt_zero.mpr hs, hs⟩)) = a) :
    ∃ x ∈ ball (0 : bjC) r, fderiv ℝ (f ∘ e.symm) x = 0 := by
  let d : (Y × Ioo (-s) s) ≃ₜ e '' U :=
    c.trans (e.homeomorphOfImageSubsetSource hUe rfl)
  apply yH6
    (e.isOpen_image_of_subset_source hU hUe) hs hr d
      (by rintro _ ⟨y, rfl⟩; exact himage y) hf
  intro y
  change f (e.symm (e (c (y, ⟨0, neg_lt_zero.mpr hs, hs⟩)))) = a
  rw [e.left_inv (hUe (c (y, ⟨0, neg_lt_zero.mpr hs, hs⟩)).property)]
  exact oW y
theorem yIf
    {M : Type*} [Qc M]
    [Qe bjC M]
    (e : Qn M bjC)
    {f : M → ℝ} {x : bjC} (hx : x ∈ e.target)
    (hf : Qf I₃ 𝓘(ℝ, ℝ) f (e.symm x))
    (he : Qf I₃ I₃ e (e.symm x))
    (hei : Qf I₃ I₃ e.symm x)
    (hzero : fderiv ℝ (f ∘ e.symm) x = 0) :
    mfderiv I₃ 𝓘(ℝ, ℝ) f (e.symm x) = 0 := by
  have hcomp := mfderiv_comp x hf hei
  rw [mfderiv_eq_fderiv, hzero] at hcomp
  have hinv : (e.symm ∘ e) =ᶠ[𝓝 (e.symm x)] id := by
    filter_upwards [e.open_source.mem_nhds (e.map_target hx)] with y hy
    exact e.left_inv hy
  have hchain := mfderiv_comp (e.symm x) (by simpa only [e.right_inv hx] using hei) he
  rw [hinv.mfderiv_eq, mfderiv_id, e.right_inv hx] at hchain
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun L : bjC →L[ℝ] bjC => L v) hchain
  have hz := congrArg (fun L : bjC →L[ℝ] ℝ =>
    L (mfderiv I₃ I₃ e (e.symm x) v)) hcomp
  change v = mfderiv I₃ I₃ e.symm x (mfderiv I₃ I₃ e (e.symm x) v) at hv
  change 0 = mfderiv I₃ 𝓘(ℝ, ℝ) f (e.symm x)
    (mfderiv I₃ I₃ e.symm x (mfderiv I₃ I₃ e (e.symm x) v)) at hz
  rw [← hv] at hz
  exact hz.symm
theorem yIa
    {M Y : Type*} [Qc M] [Qc Y]
    [Qe bjC M] [CompactSpace Y] [ConnectedSpace Y]
    (e : Qn M bjC)
    {U : Set M} (hU : IsOpen U)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (c : (Y × Ioo (-s) s) ≃ₜ U)
    (hcenter : ∀ y : Y, (c (y, ⟨0, neg_lt_zero.mpr hs, hs⟩) : M) ∈ e.source)
    (himage : ∀ y : Y, e (c (y, ⟨0, neg_lt_zero.mpr hs, hs⟩)) ∈ ball 0 r)
    (hball : closedBall (0 : bjC) r ⊆ e.target)
    {f : M → ℝ}
    (hf : MDifferentiableOn I₃ 𝓘(ℝ, ℝ) f e.source)
    (he : MDifferentiableOn I₃ I₃ e e.source)
    (hei : MDifferentiableOn I₃ I₃ e.symm e.target)
    {a : ℝ} (oW : ∀ y : Y, f (c (y, ⟨0, neg_lt_zero.mpr hs, hs⟩)) = a) :
    ∃ x ∈ e.source, e x ∈ ball (0 : bjC) r ∧
      mfderiv I₃ 𝓘(ℝ, ℝ) f x = 0 := by
  obtain ⟨t, ht, W, hW, hWe, d, hd⟩ :=
    yIb hU e.open_source hs c hcenter
  have hcont : Qi (f ∘ e.symm) (closedBall (0 : bjC) r) :=
    (hf.continuousOn.comp e.continuousOn_symm e.mapsTo_symm).mono hball
  obtain ⟨x, hx, aqb⟩ :=
    yIe e hW hWe ht hr d
      (fun y => by simpa only [hd y] using himage y) hcont
      (fun y => by simpa only [hd y] using oW y)
  have hxt : x ∈ e.target := hball (ball_subset_closedBall hx)
  have hxs : e.symm x ∈ e.source := e.map_target hxt
  refine ⟨e.symm x, hxs, by simpa only [e.right_inv hxt] using hx, ?_⟩
  exact yIf e hxt
    ((hf _ hxs).mdifferentiableAt (e.open_source.mem_nhds hxs))
    ((he _ hxs).mdifferentiableAt (e.open_source.mem_nhds hxs))
    ((hei _ hxt).mdifferentiableAt (e.open_target.mem_nhds hxt)) aqb
end PoincareMT.bcx
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
private instance : ConnectedSpace aZ := by
  apply isConnected_iff_connectedSpace.mp
  exact isConnected_sphere
    (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
private theorem yIX (h : e8 → ℝ)
    (p : e8)
    (hh : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h p)
    {a : ℝ} (ha : a ≠ 0)
    (hderiv : Qk (fun t => h (p.1, t)) a p.2) :
    Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun z => (z.1, h z)) p) := by
  let D : (Qa ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) h p
  let Q : Qa ℝ (Fin 2) →L[ℝ] ℝ :=
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q => h (q, p.2)) p.1
  have aJ1 (v : Qa ℝ (Fin 2) × ℝ) :
      D v = Q v.1 + a * v.2 := by
    dsimp only [D, Q]
    erw [mfderiv_prod_eq_add_apply (hh.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, fderiv_eq_deriv_mul (𝕜 := ℝ), hderiv.deriv]
    rfl
  have ajC : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun z => (z.1, h z)) p =
      (ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ).prod D := by
    rw [mfderiv_prodMk mdifferentiableAt_fst (hh.mdifferentiableAt (by simp)),
      mfderiv_fst]
    rfl
  have hinj : Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun z => (z.1, h z)) p) := by
    intro v w hvw
    rw [ajC] at hvw
    have fO := congrArg Prod.fst hvw
    change v.1 = w.1 at fO
    have kJ : D v = D w := congrArg Prod.snd hvw
    rw [aJ1, aJ1, fO] at kJ
    exact Prod.ext fO (mul_left_cancel₀ ha (add_left_cancel kJ))
  let L : (Qa ℝ (Fin 2) × ℝ) →L[ℝ]
      (Qa ℝ (Fin 2) × ℝ) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun z : e8 => (z.1, h z)) p
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hinj⟩
private theorem yIY {F : ℝ → ℝ} {W m : ℝ} (hm : 0 < m)
    (hF : ∀ t ∈ Icc (-W) W, Ql ℝ ∞ F t)
    (hd : ∀ t ∈ Icc (-W) W, m ≤ |deriv F t|) : InjOn F (Ioo (-W) W) := by
  have hlt {s t : ℝ} (hs : s ∈ Ioo (-W) W) (ht : t ∈ Ioo (-W) W)
      (hst : s < t) (heq : F s = F t) : False := by
    have hc : Qi F (Icc s t) := fun x hx =>
      (hF x ⟨hs.1.le.trans hx.1, hx.2.trans ht.2.le⟩).continuousAt.continuousWithinAt
    obtain ⟨x, hx, hzero⟩ := exists_deriv_eq_zero hst hc heq
    have hb := hd x ⟨hs.1.le.trans hx.1.le, hx.2.le.trans ht.2.le⟩
    rw [hzero, abs_zero] at hb
    exact (not_le_of_gt hm) hb
  intro s hs t ht heq
  rcases lt_trichotomy s t with h | h | h
  · exact False.elim (hlt hs ht h heq)
  · exact h
  · exact False.elim (hlt ht hs h heq.symm)
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
theorem yIV
    (Φ : e8 → M) {s : ℝ}
    (hΦ : Qp ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ
      (univ ×ˢ Ioo (-s) s))
    {f : M → ℝ} (hf : Qz (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {W m c : ℝ} (hW : 0 < W) (hWs : W < s) (hm : 0 < m)
    (hd : ∀ (q : aZ) (t : ℝ), t ∈ Icc (-W) W →
      m ≤ |deriv (fun a : ℝ => f (Φ (q, a))) t|)
    (hcenter : ∀ q : aZ, |f (Φ (q, 0)) - c| < m * W) :
    ∃ h : aZ → ℝ, Qz (𝓡 2) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ q, h q ∈ Ioo (-W) W) ∧
      (∀ q, f (Φ (q, h q)) = c) ∧
      Qz (𝓡 2) (𝓡 3) ∞ (fun q => Φ (q, h q)) ∧
      {x | x ∈ Φ '' (univ ×ˢ Ioo (-W) W) ∧ f x = c} =
        range (fun q => Φ (q, h q)) ∧
      (∀ q t, t ∈ Ioo (-W) W → f (Φ (q, t)) = c → t = h q) := by
  let S : Set e8 := univ ×ˢ Ioo (-W) W
  let H : e8 → ℝ := f ∘ Φ
  let T : e8 → e8 := fun z => (z.1, H z)
  have hopen : IsOpen S := isOpen_univ.prod isOpen_Ioo
  have hdom {q : aZ} {t : ℝ} (ht : t ∈ Icc (-W) W) :
      (q, t) ∈ univ ×ˢ Ioo (-s) s :=
    ⟨mem_univ _, (neg_lt_neg hWs).trans_le ht.1, ht.2.trans_lt hWs⟩
  have hHs (q : aZ) (t : ℝ) (ht : t ∈ Icc (-W) W) :
      Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ H (q, t) :=
    (hf _).comp (q, t) (hΦ.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds (hdom ht)))
  have hF (q : aZ) (t : ℝ) (ht : t ∈ Icc (-W) W) :
      Ql ℝ ∞ (fun a : ℝ => f (Φ (q, a))) t := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (hHs q t ht).comp t (contMDiffAt_const.prodMk contMDiffAt_id)
  have hroot (q : aZ) :
      ∃! t : ℝ, t ∈ Ioo (-W) W ∧ f (Φ (q, t)) = c :=
    Poincare.Analysis.p6D hW hm
      (hF q) (hd q) (hcenter q)
  choose h eyN p6O using hroot
  have bt2 : InjOn T S := by
    rintro ⟨q, a⟩ ha ⟨p, b⟩ hb heq
    have hq : q = p := congrArg Prod.fst heq
    subst p
    exact Prod.ext rfl (yIY hm (hF q) (hd q)
      ha.2 hb.2 (congrArg Prod.snd heq))
  let J := invFunOn T S
  have hleft : LeftInvOn J T S := bt2.leftInvOn_invFunOn
  have hinv (q : aZ) : J (q, c) = (q, h q) := by
    rw [show (q, c) = T (q, h q) from Prod.ext rfl (eyN q).2.symm]
    exact hleft ⟨mem_univ _, (eyN q).1⟩
  have hJs (q : aZ) :
      Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ J (q, c) := by
    have hp := (eyN q).1
    have ht := hHs q (h q) ⟨hp.1.le, hp.2.le⟩
    have hax : deriv (fun t => H (q, t)) (h q) ≠ 0 := by
      intro hz
      have hb := hd q (h q) ⟨hp.1.le, hp.2.le⟩
      change m ≤ |deriv (fun t => H (q, t)) (h q)| at hb
      rw [hz, abs_zero] at hb
      exact (not_le_of_gt hm) hb
    have hder : Qk (fun t => H (q, t))
        (deriv (fun t => H (q, t)) (h q)) (h q) :=
      ((hF q (h q) ⟨hp.1.le, hp.2.le⟩).differentiableAt (by simp)).hasDerivAt
    have ht' := contMDiffAt_fst.prodMk ht
    have hd' := yIX H (q, h q) ht hax hder
    have hl : ∀ᶠ z in 𝓝 (q, h q), J (T z) = z :=
      Filter.Eventually.mono (hopen.mem_nhds (show (q, h q) ∈ S from ⟨mem_univ _, hp⟩))
        (fun _ hz => hleft hz)
    let : Qe (Qa ℝ (Fin 2) × ℝ) e8 :=
      prodChartedSpace _ _ _ _
    let : Qg 𝓘(ℝ, Qa ℝ (Fin 2) × ℝ) ∞ e8 := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) aZ ℝ
    have heq : T (q, h q) = (q, c) := Prod.ext rfl (eyN q).2
    rw [← modelWithCornersSelf_prod] at ht' hd' ⊢
    rw [← heq]
    exact Poincare.Geometry.Manifold.gkx ht' hd' hl
  have hsmooth : Qz (𝓡 2) 𝓘(ℝ, ℝ) ∞ h := by
    have heq : h = fun q => (J (q, c)).2 := funext (fun q => (congrArg Prod.snd (hinv q)).symm)
    rw [heq]
    intro q
    exact contMDiffAt_snd.comp q ((hJs q).comp q (contMDiffAt_id.prodMk contMDiffAt_const))
  refine ⟨h, hsmooth, fun q => (eyN q).1, fun q => (eyN q).2, ?_, ?_, ?_⟩
  · intro q
    exact (hΦ.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (hdom ⟨(eyN q).1.1.le, (eyN q).1.2.le⟩))).comp q
        (contMDiffAt_id.prodMk (hsmooth q))
  · ext x
    constructor
    · rintro ⟨⟨⟨q, t⟩, ht, rfl⟩, hc⟩
      exact ⟨q, congrArg (fun t => Φ (q, t)) (p6O q t ⟨ht.2, hc⟩).symm⟩
    · rintro ⟨q, rfl⟩
      exact ⟨⟨(q, h q), ⟨mem_univ _, (eyN q).1⟩, rfl⟩, (eyN q).2⟩
  · intro q t ht hc
    exact p6O q t ⟨ht, hc⟩
omit [Qc M] [Qe (Qa ℝ (Fin 3)) M]
  in
theorem yIW
    (Φ : e8 → M) {f : M → ℝ} {h : aZ → ℝ} {W c : ℝ}
    (hdom : ∀ q, h q ∈ Ioo (-W) W)
    (oW : ∀ q, f (Φ (q, h q)) = c)
    (hunique : ∀ q t, t ∈ Ioo (-W) W → f (Φ (q, t)) = c → t = h q)
    (hanti : ∀ q t, t ∈ Ioo (-W) W → Φ (-q, t) = Φ (q, t)) :
    ∀ q, h (-q) = h q := by
  intro q
  exact (hunique (-q) (h q) (hdom q) (by rw [hanti q _ (hdom q), oW q])).symm
end PoincareMT
end
end
section
open Set Filter Metric
open scoped Topology ContDiff
namespace PoincareMT.bcx
variable {X Y : Type*} [Qd X] [Qh ℝ X]
  [FiniteDimensional ℝ X] [Qd Y] [Qh ℝ Y]
  [FiniteDimensional ℝ Y]
theorem yFO
    {x₀ : X} {ρ : ℝ} (hρ : 0 < ρ) (f : ℕ → ℝ × X → Y)
    (hf : ∀ᶠ k : ℕ in atTop, Qo ℝ ∞ (f k) (Iic 0 ×ˢ closedBall x₀ ρ))
    (g : (m : ℕ) → ℝ × X → (ℝ × X) [×m]→L[ℝ] Y)
    (hinterior : ∀ m K, Qr K → K ⊆ Iio 0 ×ˢ closedBall x₀ ρ →
      Ji
        (fun k => iteratedFDerivWithin ℝ m (f k) (Iic 0 ×ˢ closedBall x₀ ρ))
        (g m) atTop K)
    (hbound : ∀ K : Set (ℝ × X), Qr K →
      K ⊆ Iic 0 ×ˢ closedBall x₀ ρ → ∀ m : ℕ,
        ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop, ∀ z ∈ K,
          ‖iteratedFDerivWithin ℝ m (f k) (Iic 0 ×ˢ closedBall x₀ ρ) z‖ ≤ B) :
    ∃ F : ℝ × X → Y, Qo ℝ ∞ F (Iic 0 ×ˢ closedBall x₀ ρ) ∧
      ∀ m K, Qr K → K ⊆ Iic 0 ×ˢ closedBall x₀ ρ →
        Ji
          (fun k => iteratedFDerivWithin ℝ m (f k) (Iic 0 ×ˢ closedBall x₀ ρ))
          (iteratedFDerivWithin ℝ m F (Iic 0 ×ˢ closedBall x₀ ρ)) atTop K := by
  let Ω : Set (ℝ × X) := Iic 0 ×ˢ closedBall x₀ ρ
  have hclosed : IsClosed Ω := isClosed_Iic.prod isClosed_closedBall
  have hconvex : Convex ℝ Ω := (convex_Iic 0).prod (convex_closedBall x₀ ρ)
  have hne : (interior Ω).Nonempty := by
    rw [show Ω = Iic 0 ×ˢ closedBall x₀ ρ from rfl,
      interior_prod_eq, interior_Iic, interior_closedBall x₀ hρ.ne']
    exact ⟨(-1, x₀), by simp [hρ]⟩
  have hunique := uniqueDiffOn_convex hconvex hne
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  let f' := fun k => f (max k N)
  have hf' (k : ℕ) : Qo ℝ ∞ (f' k) Ω := hN _ (le_max_right k N)
  have heq : ∀ᶠ k : ℕ in atTop, f' k = f k :=
    (eventually_ge_atTop N).mono fun k hk => congrArg f (max_eq_left hk)
  have aWT (K : Set (ℝ × X)) (hK : Qr K) (hKΩ : K ⊆ Ω) (m : ℕ) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ k z, z ∈ K → ‖iteratedFDerivWithin ℝ m (f' k) Ω z‖ ≤ B := by
    obtain ⟨B, hB, ae3⟩ := hbound K hK hKΩ m
    obtain ⟨M, hM⟩ := eventually_atTop.mp ae3
    have hfinite (k : Fin M) : ∃ C : ℝ, ∀ z ∈ K,
        ‖iteratedFDerivWithin ℝ m (f' k) Ω z‖ ≤ C :=
      hK.exists_bound_of_continuousOn
        (((hf' k).continuousOn_iteratedFDerivWithin
          (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)) hunique).mono hKΩ)
    choose C hC using hfinite
    let D := ∑ k : Fin M, max (C k) 0
    have hD : 0 ≤ D := Finset.sum_nonneg fun k _ => le_max_right (C k) 0
    refine ⟨max B D, le_max_of_le_left hB, ?_⟩
    intro k z hz
    by_cases hk : M ≤ k
    · exact (hM (max k N) (hk.trans (le_max_left k N)) z hz).trans (le_max_left B D)
    · have hkM : k < M := lt_of_not_ge hk
      have hCD : C ⟨k, hkM⟩ ≤ D :=
        (le_max_left (C ⟨k, hkM⟩) 0).trans
          (Finset.single_le_sum (fun i _ => le_max_right (C i) 0)
            (Finset.mem_univ (⟨k, hkM⟩ : Fin M)))
      exact (hC ⟨k, hkM⟩ z hz).trans (hCD.trans (le_max_right B D))
  obtain ⟨σ, hσ, F, hF, qO⟩ :=
    Poincare.air.lHJ
      hclosed hconvex hne f' hf' aWT
  have aap (m : ℕ) : EqOn (g m) (iteratedFDerivWithin ℝ m F Ω)
      (Iio 0 ×ˢ closedBall x₀ ρ) := by
    intro z hz
    have lU := hinterior m {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    have c82 : Ji
        (fun k => iteratedFDerivWithin ℝ m (f' k) Ω) (g m) atTop {z} :=
      lU.congr (heq.mono fun k hk y _ => by rw [hk])
    apply tendsto_nhds_unique
      ((c82.tendsto_at (mem_singleton z)).comp hσ.tendsto_atTop)
    exact (qO m {z} isCompact_singleton
      (singleton_subset_iff.mpr ⟨le_of_lt (show z.1 < 0 from hz.1), hz.2⟩)).tendsto_at
        (mem_singleton z)
  refine ⟨F, hF, ?_⟩
  intro m K hK hKΩ
  apply yEK
    (U := closedBall x₀ ρ) ?_ ?_ ?_ hK hKΩ
  · intro A hA hAU
    exact (hinterior m A hA hAU).congr_right fun z hz => aap m (hAU hz)
  · intro x hx
    have hc := hF.continuousOn_iteratedFDerivWithin
      (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)) hunique
    exact hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht.2, hx⟩)
  · intro V hV hVU
    obtain ⟨B, hB, a34⟩ := hbound (Icc (-1) 0 ×ˢ V)
      (isCompact_Icc.prod hV) (prod_mono (fun _ ht => ht.2) hVU) (m + 1)
    refine ⟨B, hB, ?_⟩
    filter_upwards [hf, a34] with k hk hBk x hx s hs t ht
    let Q : Set (ℝ × X) := Icc (-1) 0 ×ˢ {x}
    have hQ : Convex ℝ Q := (convex_Icc (-1) 0).prod (convex_singleton x)
    have hQΩ : Q ⊆ Ω := by
      rintro ⟨u, y⟩ ⟨hu, hy⟩
      rcases mem_singleton_iff.mp hy with rfl
      exact ⟨hu.2, hVU hx⟩
    have hdiff := hk.differentiableOn_iteratedFDerivWithin
      (ENat.natCast_lt_of_coe_top_le_withTop (N := (∞ : ℕ∞ω)) le_rfl m) hunique
    have hnorm : ‖iteratedFDerivWithin ℝ m (f k) Ω (s, x) -
        iteratedFDerivWithin ℝ m (f k) Ω (t, x)‖ ≤ B * ‖(s, x) - (t, x)‖ := by
      apply hQ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz => (hdiff z (hQΩ hz)).hasFDerivWithinAt.mono hQΩ)
        (fun z hz => ?_) ⟨ht, mem_singleton x⟩ ⟨hs, mem_singleton x⟩
      rw [norm_fderivWithin_iteratedFDerivWithin]
      exact hBk z ⟨hz.1, (mem_singleton_iff.mp hz.2) ▸ hx⟩
    simpa only [dist_eq_norm, Prod.mk_sub_mk, sub_self, Prod.norm_def,
      norm_zero, Real.norm_eq_abs, max_eq_left (abs_nonneg (s - t))] using hnorm
end PoincareMT.bcx
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators
namespace PoincareMT.bfX
variable {E : Type*} [Qd E] [Qs ℝ E]
  [FiniteDimensional ℝ E]
def cn3 (c : ℝ) : Set (E →L[ℝ] E) :=
  {A | A.toLinearMap.IsSymmetric ∧
    (∀ v : E, ‖v‖ = 1 → 0 ≤ inner ℝ v (A v)) ∧
    ∀ v w : E, ‖v‖ = 1 → ‖w‖ = 1 → inner ℝ v (A v) ≤ c * inner ℝ w (A w)}
omit [FiniteDimensional ℝ E] in
theorem yzf (c : ℝ) : (0 : E →L[ℝ] E) ∈ cn3 c := by
  refine ⟨LinearMap.IsSymmetric.zero, ?_, ?_⟩ <;> simp
omit [FiniteDimensional ℝ E] in
theorem yzg (c : ℝ) : IsClosed (cn3 (E := E) c) := by
  have heval (v : E) : Qu (fun A : E →L[ℝ] E => inner ℝ v (A v)) :=
    continuous_const.inner (ContinuousLinearMap.apply ℝ E v).continuous
  simp only [cn3, ofPred_and, ofPred_forall]
  exact Poincare.aPh.p3q.inter
    ((isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_le continuous_const (heval v)).inter
      (isClosed_iInter fun v => isClosed_iInter fun w => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_le (heval v) (continuous_const.mul (heval w))))
omit [FiniteDimensional ℝ E] in
theorem yzh (c : ℝ) : Convex ℝ (cn3 (E := E) c) := by
  intro A hA B hB a b ha hb _
  refine ⟨(hA.1.smul (by simp)).add (hB.1.smul (by simp)), ?_, ?_⟩
  · intro v hv
    simp only [add_apply, smul_apply, inner_add_right, inner_smul_right]
    exact add_nonneg (mul_nonneg ha (hA.2.1 v hv)) (mul_nonneg hb (hB.2.1 v hv))
  · intro v w hv hw
    have h := add_le_add (mul_le_mul_of_nonneg_left (hA.2.2 v w hv hw) ha)
      (mul_le_mul_of_nonneg_left (hB.2.2 v w hv hw) hb)
    simpa only [add_apply, smul_apply,
      inner_add_right, inner_smul_right, smul_eq_mul] using (show
        a * inner ℝ v (A v) + b * inner ℝ v (B v) ≤
          c * (a * inner ℝ w (A w) + b * inner ℝ w (B w)) by nlinarith [h])
theorem yzi
    {F : Type*} [Qd F] [Qs ℝ F]
    [FiniteDimensional ℝ F] (e : E ≃ₗᵢ[ℝ] F) (c : ℝ) (A : E →ₗ[ℝ] E) :
    LinearMap.toContinuousLinearMap (e.toLinearEquiv.conj A) ∈ cn3 c ↔
      A.toContinuousLinearMap ∈ cn3 c := by
  change (e.toLinearEquiv.conj A).IsSymmetric ∧ _ ↔ A.IsSymmetric ∧ _
  have hsymm : (e.toLinearEquiv.conj A).IsSymmetric ↔ A.IsSymmetric :=
    LinearMap.isSymmetric_linearIsometryEquiv_conj_iff A e
  rw [hsymm]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨hpos, hratio⟩
    constructor
    · intro v hv
      simpa [LinearEquiv.conj_apply] using hpos (e v) (by simpa using hv)
    · intro v w hv hw
      simpa [LinearEquiv.conj_apply] using hratio (e v) (e w)
        (by simpa using hv) (by simpa using hw)
  · rintro ⟨hpos, hratio⟩
    constructor
    · intro v hv
      simpa [LinearEquiv.conj_apply, LinearIsometryEquiv.inner_map_eq_flip] using
        hpos (e.symm v) (by simpa using hv)
    · intro v w hv hw
      simpa [LinearEquiv.conj_apply, LinearIsometryEquiv.inner_map_eq_flip] using
        hratio (e.symm v) (e.symm w) (by simpa using hv) (by simpa using hw)
omit [FiniteDimensional ℝ E] in
private theorem yzj {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (e : Jh (Fin 3) ℝ E) {d : Fin 3 → ℝ}
    (hd : ∀ i, A (e i) = d i • e i) (horder : Antitone d)
    {v : E} (hv : ‖v‖ = 1) : inner ℝ v (A v) ≤ d 0 := by
  have hsq : ∑ i, (inner ℝ (e i) v) ^ 2 = 1 := by
    simpa [hv] using e.sum_sq_inner_right v
  rw [Poincare.aPh.p3r hA e hd]
  calc
    _ ≤ ∑ i, d 0 * (inner ℝ (e i) v) ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (horder (by omega)) (sq_nonneg _)
    _ = d 0 := by rw [← Finset.mul_sum, hsq, mul_one]
theorem mcb {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (e : Jh (Fin 3) ℝ E) {d : Fin 3 → ℝ}
    (hd : ∀ i, A (e i) = d i • e i) (horder : Antitone d)
    {c : ℝ} (hc : 0 ≤ c) :
    A.toContinuousLinearMap ∈ cn3 c ↔ 0 ≤ d 2 ∧ d 0 ≤ c * d 2 := by
  constructor
  · intro h
    constructor
    · simpa [hd, inner_smul_right, e.orthonormal.1 2] using
        h.2.1 (e 2) (e.orthonormal.1 2)
    · simpa [hd, inner_smul_right, e.orthonormal.1 0, e.orthonormal.1 2] using
        h.2.2 (e 0) (e 2) (e.orthonormal.1 0) (e.orthonormal.1 2)
  · rintro ⟨hpos, hratio⟩
    refine ⟨hA, ?_, ?_⟩
    · intro v hv
      exact hpos.trans (Poincare.aPh.mcg hA e hd horder hv)
    · intro v w hv hw
      exact (yzj hA e hd horder hv).trans
        (hratio.trans (mul_le_mul_of_nonneg_left
          (Poincare.aPh.mcg hA e hd horder hw) hc))
theorem mca (hn : Module.finrank ℝ E = 3)
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) {c : ℝ} (hc : 0 ≤ c) :
    A.toContinuousLinearMap ∈ cn3 c ↔
      0 ≤ hA.eigenvalues hn 2 ∧ hA.eigenvalues hn 0 ≤ c * hA.eigenvalues hn 2 :=
  mcb hA (hA.eigenvectorBasis hn)
    (hA.apply_eigenvectorBasis hn) (hA.eigenvalues_antitone hn) hc
theorem yze (hn : Module.finrank ℝ E = 3)
    {A : E →ₗ[ℝ] E}
    (hA : ∀ c : ℝ, 1 < c → A.toContinuousLinearMap ∈ cn3 c) :
    ∃ r : ℝ, 0 ≤ r ∧ A = r • LinearMap.id := by
  let hs : A.IsSymmetric := (hA 2 (by norm_num)).1
  have hpos : 0 ≤ hs.eigenvalues hn 2 :=
    ((mca hn hs (by norm_num)).mp (hA 2 (by norm_num))).1
  have hle : hs.eigenvalues hn 0 ≤ hs.eigenvalues hn 2 := by
    apply (le_iff_forall_one_lt_le_mul₀ hpos).mpr
    intro c hc
    simpa [mul_comm] using
      ((mca hn hs (show 0 ≤ c by linarith)).mp (hA c hc)).2
  have dnI (i : Fin 3) : hs.eigenvalues hn i = hs.eigenvalues hn 2 :=
    le_antisymm ((hs.eigenvalues_antitone hn (by omega : (0 : Fin 3) ≤ i)).trans hle)
      (hs.eigenvalues_antitone hn (by omega : i ≤ (2 : Fin 3)))
  refine ⟨hs.eigenvalues hn 2, hpos, ?_⟩
  apply (hs.eigenvectorBasis hn).toBasis.ext
  intro i
  simpa only [LinearMap.smul_apply, LinearMap.id_apply, OrthonormalBasis.coe_toBasis, dnI,
    RCLike.ofReal_real_eq_id, id_eq] using
    hs.apply_eigenvectorBasis hn i
end PoincareMT.bfX
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT
variable {M : Type u} {N : Type v}
  [Qc M] [Qe (Qa ℝ (Fin 3)) M]
  [Qc N] [Qe (Qa ℝ (Fin 3)) N]
noncomputable def aRl.wc5 {kind : bkU}
    {p : akp} {U : Set N} (K : aRl kind p U)
    (e : Diffeomorph (𝓡 3) (𝓡 3) M N ∞) :
    aRl kind p (e ⁻¹' U) := by
  let : Qc K.model := K.az6
  let : Qe (Qa ℝ (Fin 3)) K.model := K.aEV
  let : Qg (𝓡 3) ∞ K.model := K.aKT
  let : Small.{0} K.model := by
    cases kind <;> exact Small.mk' (K.aXi.toEquiv.trans Equiv.ulift)
  let s : K.model ≃ₜ Shrink.{0} K.model := Shrink.homeomorph K.model
  let : Qe (Qa ℝ (Fin 3)) (Shrink.{0} K.model) :=
    Poincare.Manifold.emv.chartedSpace s
  let : Qg (𝓡 3) ∞ (Shrink.{0} K.model) :=
    Poincare.Manifold.emv.isManifold s (𝓡 3) ∞
  let S : Diffeomorph (𝓡 3) (𝓡 3) K.model (Shrink.{0} K.model) ∞ :=
    Poincare.Manifold.emv.diffeomorph s (𝓡 3) ∞
  let : Qe (Qa ℝ (Fin 3)) (ULift.{u} (Shrink.{0} K.model)) :=
    Poincare.Manifold.aMS _ (Shrink.{0} K.model)
  let : Qg (𝓡 3) ∞ (ULift.{u} (Shrink.{0} K.model)) :=
    Poincare.Manifold.aTa (𝓡 3) (Shrink.{0} K.model)
  let D : Diffeomorph (𝓡 3) (𝓡 3) (ULift.{u} (Shrink.{0} K.model)) K.model ∞ :=
    (Poincare.Manifold.bdh (𝓡 3) (Shrink.{0} K.model)).trans S.symm
  refine {
    model := ULift.{u} (Shrink.{0} K.model)
    az6 := inferInstance
    aEV := inferInstance
    aKT := inferInstance
    aXi := ?_
    aZO := ?_
    forward := D.symm ∘ K.forward ∘ e
    inverse := e.symm ∘ K.inverse ∘ D
    auh := fun y => by simpa using K.auh (D y)
    tA := ?_
    z7 := ?_
    aa6 := ?_
    yF := ?_ }
  · cases kind <;>
      exact ((D.toHomeomorph.trans K.aXi).trans Homeomorph.ulift).trans
        Homeomorph.ulift.symm
  · cases kind with
    | euclidean =>
        obtain ⟨d⟩ := K.aZO
        exact ⟨D.trans d⟩
    | bcw =>
        obtain ⟨C⟩ := K.aZO
        refine ⟨{
          cover := D.symm ∘ C.cover
          image_eq := ?_
          fibers := fun x y hx hy => D.symm.injective.eq_iff.trans (C.fibers x y hx hy)
          aHq := fun x => (C.aHq x).comp (𝓡 3)
            (ULift.{u} (Shrink.{0} K.model)) (D.symm.isLocalDiffeomorph _) }⟩
        rw [image_comp, C.image_eq]
        exact image_univ_of_surjective D.symm.surjective
  · intro x hx
    dsimp only [Function.comp_apply]
    rw [D.apply_symm_apply, K.tA (e x) hx, e.symm_apply_apply]
  · intro y
    dsimp only [Function.comp_apply]
    rw [e.apply_symm_apply, K.z7, D.symm_apply_apply]
  · exact D.symm.contMDiff.comp_contMDiffOn
      (K.aa6.comp e.contMDiff.contMDiffOn (fun _ hx => hx))
  · exact e.symm.contMDiff.comp_contMDiffOn
      (K.yF.comp D.contMDiff.contMDiffOn (fun _ _ => mem_univ _))
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.b1A
variable (u : ℝ)
  (c : Qn aZ (Qa ℝ (Fin 2)))
theorem lFq (p : n6) (a b : Fin 3) :
    ab6 u c p a b =
      sign a * sign b * ab6 u c (coordinates p) a b := by
  let L : Qa ℝ (Fin 2) →L[ℝ] Qa ℝ (Fin 3) :=
    (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) (c.symm p.1)).comp
      (mfderiv (𝓡 2) (𝓡 2) c.symm p.1)
  change 2 * (1 - u) * inner ℝ (L (oK a).1)
      (L (oK b).1) +
      (oK a).2 * (oK b).2 =
    sign a * sign b * (2 * (1 - u) * inner ℝ (L (oK a).1)
      (L (oK b).1) +
      (oK a).2 * (oK b).2)
  fin_cases a <;> fin_cases b <;>
    simp [oK, sign]
theorem peZ (p : n6) (a b : Fin 3) :
    (ab6 u c p)⁻¹ a b =
      sign a * sign b * (ab6 u c (coordinates p))⁻¹ a b := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal sign
  have hD : D⁻¹ = D := by
    dsimp only [D]
    rw [Matrix.inv_diagonal]
    congr 1
    exact Ring.inverse_unit
      ⟨sign, sign, funext sign_mul_self, funext sign_mul_self⟩
  have hG : ab6 u c p = D * ab6 u c (coordinates p) * D := by
    ext i j
    simpa [D, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc, mul_comm, mul_left_comm]
      using lFq u c p i j
  have hI := congrArg (fun G : Matrix (Fin 3) (Fin 3) ℝ => G⁻¹) hG
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hD] at hI
  have hab := congrArg (fun G : Matrix (Fin 3) (Fin 3) ℝ => G a b) hI
  simpa [D, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc, mul_comm, mul_left_comm]
    using hab
theorem lFr (p : n6) (a b d : Fin 3) :
    fderiv ℝ (fun q => ab6 u c q a b) p (oK d) =
      sign a * sign b * sign d *
        fderiv ℝ (fun q => ab6 u c q a b)
          (coordinates p) (oK d) := by
  have hf : (fun q => ab6 u c q a b) =
      fun q => (sign a * sign b) * ab6 u c (coordinates q) a b :=
    funext fun q => lFq u c q a b
  conv_lhs => rw [hf]
  exact peX (sign a * sign b)
    (fun q => ab6 u c q a b) p d
theorem wgy (p : n6) (a b d : Fin 3) :
    akc u c p a b d =
      sign a * sign b * sign d * akc u c (coordinates p) a b d := by
  unfold akc
  rw [← mul_assoc (sign a * sign b * sign d),
    mul_comm (sign a * sign b * sign d) (1 / 2), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [peZ u c p a j, lFr u c p d j b,
    lFr u c p b j d, lFr u c p b d j]
  ring_nf
  simp only [peY, mul_one]
end PoincareMT.b1A
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Qe (Qa ℝ (Fin n)) N] [Qg (𝓡 n) ∞ N]
private theorem eSj
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    {f : M → N} {p : M} {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hf : ∀ z ∈ g.ball p (3 * r), Qj (𝓡 n) (𝓡 n) 1 f z)
    (hbound : ∀ z ∈ g.ball p (3 * r), ∀ v : Qb (𝓡 n) z,
      h.cV (f z) (mfderiv (𝓡 n) (𝓡 n) f z v) ≤
        C * g.cV z v)
    {x y : M} (hx : x ∈ g.ball p r) (hy : y ∈ g.ball p r) :
    h.edist (f x) (f y) ≤ ENNReal.ofReal C * g.edist x y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hxy : g.edist x y < ENNReal.ofReal (2 * r) := by
    calc
      g.edist x y ≤ g.edist x p + g.edist p y := Manifold.riemannianEDist_triangle
      _ < ENNReal.ofReal r + ENNReal.ofReal r :=
        ENNReal.add_lt_add (by simpa [ball, edist, Manifold.riemannianEDist_comm] using hx) hy
      _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr.le hr.le]; congr 1; ring
  have hdiv : h.edist (f x) (f y) / ENNReal.ofReal C ≤ g.edist x y := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro b hb
    obtain ⟨γ, hγ0, hγ1, aFm, bxq, _⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt (lt_min hb hxy) zero_lt_one
    have bKQ : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ g.ball p (3 * r) := by
      intro u hu
      have hxu : g.edist x (γ u) < ENNReal.ofReal (2 * r) := by
        exact ((Manifold.riemannianEDist_le_pathELength
          aFm.contMDiffOn hγ0 rfl hu.1).trans
          (Manifold.pathELength_mono le_rfl hu.2)).trans_lt
          (bxq.trans_le (min_le_right _ _))
      calc
        g.edist p (γ u) ≤ g.edist p x + g.edist x (γ u) :=
          Manifold.riemannianEDist_triangle
        _ < ENNReal.ofReal r + ENNReal.ofReal (2 * r) := ENNReal.add_lt_add hx hxu
        _ = ENNReal.ofReal (3 * r) := by
          rw [← ENNReal.ofReal_add hr.le (by positivity : 0 ≤ 2 * r)]; congr 1; ring
    have uj := g.gIz h hC.le aFm
      (fun u hu ↦ hf (γ u) (bKQ u hu))
      (fun u hu ↦ hbound (γ u) (bKQ u hu))
    have hdist : h.edist (f x) (f y) ≤ h.pathELength (f ∘ γ) 0 1 := by
      let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
        ⟨h.toRiemannianMetric⟩
      apply Manifold.riemannianEDist_le_pathELength _ (congrArg f hγ0)
        (congrArg f hγ1) zero_le_one
      exact (show ContMDiffOn (𝓡 n) (𝓡 n) 1 f (g.ball p (3 * r)) from
        fun z hz ↦ (hf z hz).contMDiffWithinAt).comp aFm.contMDiffOn bKQ
    apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hC))
      ENNReal.ofReal_ne_top).mpr
    calc
      h.edist (f x) (f y) ≤ ENNReal.ofReal C * g.pathELength γ 0 1 := hdist.trans uj
      _ ≤ b * ENNReal.ofReal C := by
        rw [mul_comm b]
        exact mul_le_mul_right (bxq.le.trans (min_le_left _ _)) _
  simpa only [mul_comm] using (ENNReal.div_le_iff
    (ne_of_gt (ENNReal.ofReal_pos.mpr hC)) ENNReal.ofReal_ne_top).mp hdiv
variable [T3Space M]
theorem jjn
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    {f : M → N} {s : Set M} {p : M} (hs : s ∈ 𝓝 p)
    (hf : ∀ z ∈ s, Qj (𝓡 n) (𝓡 n) 1 f z)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ z ∈ s, ∀ v : Qb (𝓡 n) z,
      h.cV (f z) (mfderiv (𝓡 n) (𝓡 n) f z v) ≤
        C * g.cV z v) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ s ∧
      ∀ x ∈ U, ∀ y ∈ U, h.edist (f x) (f y) ≤ ENNReal.ofReal C * g.edist x y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qm (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  obtain ⟨c, hc, hcs⟩ := setOfPred_riemannianEDist_lt_subset_nhds (𝓡 n) hs
  let r : ℝ := (c : ℝ) / 3
  have hr : 0 < r := by dsimp [r]; positivity
  have h3r : ENNReal.ofReal (3 * r) = c := by
    dsimp [r]
    rw [mul_div_cancel₀ _ (by norm_num), ENNReal.ofReal_coe_nnreal]
  have hball : g.ball p (3 * r) ⊆ s := by
    simpa only [ball, edist, h3r] using hcs
  have cQ : g.ball p r ⊆ g.ball p (3 * r) := by
    intro z hz
    exact hz.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  let : Jc M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  refine ⟨g.ball p r, ?_, ?_, cQ.trans hball, ?_⟩
  · have hb : g.ball p r = Metric.eball p (ENNReal.ofReal r) := by
      ext z
      change Manifold.riemannianEDist (𝓡 n) p z < ENNReal.ofReal r ↔
        Manifold.riemannianEDist (𝓡 n) z p < ENNReal.ofReal r
      rw [Manifold.riemannianEDist_comm]
    rw [hb]
    exact Metric.isOpen_eball
  · change g.edist p p < ENNReal.ofReal r
    simp only [edist, Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr hr
  · intro x hx y hy
    exact g.eSj h hr hC
      (fun z hz ↦ hf z (hball hz)) (fun z hz ↦ hbound z (hball hz)) hx hy
variable [T3Space N] [Qq M] [Qv M] [SecondCountableTopology M]
  [Qq N] [Qv N]
theorem ckW
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (e : Qn M N) {V : Set M} (hV : IsOpen V)
    (hVe : V ⊆ e.source)
    (he : Qp (𝓡 n) (𝓡 n) 1 e e.source)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ z ∈ V, ∀ v : Qb (𝓡 n) z,
      h.cV (e z) (mfderiv (𝓡 n) (𝓡 n) e z v) ≤
        C * g.cV z v)
    {s : Set M} (hs : MeasurableSet s) (hsV : s ⊆ V) :
    h.e6 (e '' s) ≤ ENNReal.ofReal C ^ n * g.e6 s := by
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
  rw [← hμ s hs (hsV.trans hVe)]
  change μ s ≤ (ENNReal.ofReal C ^ n • g.e6) s
  apply Poincare.dx2.jod hs
  intro p hp
  obtain ⟨U, hU, hpU, hUV, hdist⟩ :=
    g.jjn h (hV.mem_nhds (hsV hp))
      (fun z hz ↦ he.contMDiffAt (e.open_source.mem_nhds (hVe hz))) hC hbound
  refine ⟨U, hU, hpU, fun t ht hts ↦ ?_⟩
  rw [hμ t ht ((hts.trans inter_subset_left).trans (hUV.trans hVe))]
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qm (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Jc M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : Qm (Qa ℝ (Fin n))
      (Qb (𝓡 n) : N → Type _) :=
    ⟨⟨h.inner, h.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Jc N := EMetricSpace.ofRiemannianMetric (𝓡 n) N
  let K : ℝ≥0 := ⟨C, hC.le⟩
  have hK : (K : ℝ≥0∞) = ENNReal.ofReal C := ENNReal.coe_nnreal_eq K
  have zO : Jf K e t := by
    intro x hx y hy
    change h.edist (e x) (e y) ≤ (K : ℝ≥0∞) * g.edist x y
    rw [hK]
    exact hdist x (hts hx).1 y (hts hy).1
  change Measure.euclideanHausdorffMeasure n (e '' t) ≤
    (ENNReal.ofReal C ^ n • Measure.euclideanHausdorffMeasure n) t
  simpa only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    hK] using
    Poincare.dx2.eJb zO n
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter
open scoped ContDiff Topology BigOperators
namespace PoincareMT.aaI
variable {D E F G : Type*}
  [Qd D] [Qh ℝ D]
  [Qd E] [Qh ℝ E]
  [Qd F] [Qh ℝ F]
  [Qd G] [Qh ℝ G]
theorem fGD
    (L : E →L[ℝ] F →L[ℝ] G) {f : D → E} {g : D → F} {x : D}
    (hf : Ql ℝ ∞ f x) (hg : Ql ℝ ∞ g x) (q : ℕ) :
    ‖iteratedFDeriv ℝ q (fun y => L (f y) (g y)) x‖ ≤
      ‖L‖ * ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (q - i) g x‖ := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (q : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (q : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨v, hv, hvo, hxv⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have h := L.norm_iteratedFDerivWithin_le_of_bilinear
    (hfs.mono (fun _ hy => (hv hy).1)) (hgt.mono (fun _ hy => (hv hy).2))
    hvo.uniqueDiffOn hxv (le_refl (q : ℕ∞ω))
  simpa only [iteratedFDerivWithin_of_isOpen _ hvo hxv] using h
theorem zmr
    (L : E →L[ℝ] F →L[ℝ] G) {f : D → E} {g : D → F} {x : D}
    (hf : Ql ℝ ∞ f x) (hg : Ql ℝ ∞ g x) (q : ℕ)
    {A B A' B' T : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hA' : 0 ≤ A') (hB' : 0 ≤ B')
    (hT : 1 ≤ T)
    (an1 : ∀ j ≤ q, ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (iGa : ∀ j ≤ q, ‖iteratedFDeriv ℝ j g x‖ ≤ B)
    (hftop : ‖iteratedFDeriv ℝ (q + 1) f x‖ ≤ A' * T)
    (hgtop : ‖iteratedFDeriv ℝ (q + 1) g x‖ ≤ B' * T) :
    ‖iteratedFDeriv ℝ (q + 1) (fun y => L (f y) (g y)) x‖ ≤
      (‖L‖ * (A * B' + A' * B + A * B) *
        ∑ i ∈ Finset.range (q + 2), ((q + 1).choose i : ℝ)) * T := by
  have hT0 : 0 ≤ T := le_trans zero_le_one hT
  let C : ℝ := A * B' + A' * B + A * B
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  have hAB' : 0 ≤ A * B' := mul_nonneg hA hB'
  have hA'B : 0 ≤ A' * B := mul_nonneg hA' hB
  have hterm (i : ℕ) (hi : i ≤ q + 1) :
      ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (q + 1 - i) g x‖ ≤ C * T := by
    by_cases hi0 : i = 0
    · subst i
      simp only [Nat.sub_zero]
      apply (mul_le_mul (an1 0 (by omega)) hgtop (norm_nonneg _) hA).trans
      dsimp [C]
      nlinarith [mul_nonneg hA'B hT0, mul_nonneg hAB hT0]
    by_cases uVx : i = q + 1
    · subst i
      rw [Nat.sub_self]
      apply (mul_le_mul hftop (iGa 0 (by omega)) (norm_nonneg _)
        (mul_nonneg hA' hT0)).trans
      dsimp [C]
      nlinarith [mul_nonneg hAB' hT0, mul_nonneg hAB hT0]
    · apply (mul_le_mul (an1 i (by omega)) (iGa (q + 1 - i) (by omega))
        (norm_nonneg _) hA).trans
      dsimp [C]
      nlinarith [mul_nonneg hAB' hT0, mul_nonneg hA'B hT0]
  apply (fGD L hf hg (q + 1)).trans
  calc
    _ ≤ ‖L‖ * ∑ i ∈ Finset.range (q + 2), ((q + 1).choose i : ℝ) * (C * T) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg L)
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hterm i (by have := Finset.mem_range.mp hi; omega))
        (Nat.cast_nonneg _)
    _ = _ := by simp only [← Finset.sum_mul, C]; ring
theorem zms
    {f : E → F} {g : F → G} {x : E}
    (hf : Ql ℝ ∞ f x) (hg : Ql ℝ ∞ g (f x))
    (q : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B)
    (o9 : ∀ j ≤ q + 1, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ A)
    (hinner : ∀ j, 1 ≤ j → j ≤ q → ‖iteratedFDeriv ℝ j f x‖ ≤ B ^ j) :
    ‖iteratedFDeriv ℝ (q + 1) (g ∘ f) x‖ ≤
      (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * (i.factorial * A * B ^ i)) *
        (‖iteratedFDeriv ℝ (q + 1) f x‖ + B ^ (q + 1)) := by
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hdg : ContDiffAt ℝ ∞ (fderiv ℝ g) (f x) := hg.fderiv_right (by simp)
  have hchain : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ g (f y)).comp (fderiv ℝ f y)) := by
    have hfe := (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
    have hge := (hg.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [hfe, hf.continuousAt.tendsto.eventually hge] with y hfy hgy
    exact ((hgy.differentiableAt (by simp)).hasFDerivAt.comp y
      (hfy.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hprod := fGD
    (ContinuousLinearMap.compL ℝ E F G) (hdg.comp x hf) hdf q
  have cZD : 0 ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i ((fderiv ℝ g) ∘ f) x‖ *
      ‖iteratedFDeriv ℝ (q - i) (fderiv ℝ f) x‖ :=
    Finset.sum_nonneg (fun i _ => by positivity)
  have cOF := hprod.trans (mul_le_of_le_one_left cZD
    (ContinuousLinearMap.norm_compL_le ℝ E F G))
  rw [← norm_iteratedFDeriv_fderiv]
  rw [(hchain.iteratedFDeriv (𝕜 := ℝ) q).eq_of_nhds]
  apply cOF.trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hiq : i ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hout : ‖iteratedFDeriv ℝ i ((fderiv ℝ g) ∘ f) x‖ ≤ i.factorial * A * B ^ i := by
    apply Poincare.Analysis.Calculus.cyN hf hdg i
    · intro j hj
      rw [norm_iteratedFDeriv_fderiv]
      exact o9 (j + 1) (by omega)
    · intro j hj hj'
      exact hinner j hj (hj'.trans hiq)
  have hin : ‖iteratedFDeriv ℝ (q - i) (fderiv ℝ f) x‖ ≤
      ‖iteratedFDeriv ℝ (q + 1) f x‖ + B ^ (q + 1) := by
    rw [norm_iteratedFDeriv_fderiv]
    by_cases hi0 : i = 0
    · subst i
      simp only [Nat.sub_zero]
      exact le_add_of_nonneg_right (pow_nonneg hB0 _)
    · apply (hinner (q - i + 1) (by omega) (by omega)).trans
      apply le_trans (pow_le_pow_right₀ hB (by omega : q - i + 1 ≤ q + 1))
      exact le_add_of_nonneg_left (norm_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hout (Nat.cast_nonneg _)) hin
    (norm_nonneg _) (by positivity)
end PoincareMT.aaI
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.adN
variable {ι : Type*} {X : ι → Type*} [∀ i, Qc (X i)]
theorem gD0
    [∀ i, WeaklyLocallyCompactSpace (X i)] (O : Poincare.Gluing.avO X)
    {Q : Set (Quotient O.setoid)} (hQ : Qr Q) (hQc : IsClosed Q) :
    ∃ s : Finset (Σ i, X i), ∃ K : ∀ a : Σ i, X i, Set (X a.1),
      (∀ a ∈ s, Qr (K a)) ∧ (⋃ a ∈ s, O.include a.1 '' K a) = Q := by
  classical
  choose K hK hKn using fun a : Σ i, X i => exists_compact_mem_nhds a.2
  let V := fun a : Σ i, X i => O.include a.1 '' interior (K a)
  have hVo (a) : IsOpen (V a) := O.gM9 a.1 _ isOpen_interior
  have hcover : Q ⊆ ⋃ a, V a := by
    intro q _
    induction q using Quotient.inductionOn with
    | h a =>
      exact mem_iUnion.mpr ⟨a, mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr (hKn a))⟩
  obtain ⟨s, hs⟩ := hQ.elim_finite_subcover V hVo hcover
  refine ⟨s, fun a => K a ∩ O.include a.1 ⁻¹' Q, ?_, ?_⟩
  · intro a _
    exact (hK a).inter_right (hQc.preimage (O.buM a.1).continuous)
  · apply Subset.antisymm
    · intro q hq
      obtain ⟨a, _, x, hx, rfl⟩ := by
        simpa only [mem_iUnion, exists_prop, mem_image] using hq
      exact hx.2
    · intro q hq
      obtain ⟨a, ha, x, hx, rfl⟩ := by
        simpa only [mem_iUnion, exists_prop, mem_image, V] using hs hq
      exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, x, ⟨interior_subset hx, hq⟩, rfl⟩⟩
variable {M : ℕ → Type*} [∀ k, PseudoMetricSpace (M k)]
    {e : ∀ k i, X i → M k} {D : ∀ i j, X i × X j → ℝ}
    (hD : ∀ i j, TendstoLocallyUniformly
      (fun k (p : X i × X j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
include hD
theorem znl
    {i₀ : ι} (p : X i₀) (s : Finset (Σ i, X i))
    (K : ∀ a : Σ i, X i, Set (X a.1)) (hK : ∀ a ∈ s, Qr (K a))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ a ∈ s, ∀ x ∈ K a,
      |dist (e k i₀ p) (e k a.1 x) - D i₀ a.1 (p, x)| < ε := by
  have h := fun a ha => ips hD
    ({p} ×ˢ K a) (isCompact_singleton.prod (hK a ha)) hε
  filter_upwards [s.eventually_all.mpr h] with k hk a ha x hx
  exact hk a ha (p, x) ⟨mem_singleton p, hx⟩
end PoincareMT.adN
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace Poincare.Gluing.avO
variable {n : ℕ} {ι : Type u} [Countable ι]
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i))
    (hsmooth : buN U hU O)
    (hclosed : ∀ i j, IsClosed {q : Piece U i × Piece U j |
      O.Rel ⟨i, q.1⟩ ⟨j, q.2⟩})
    [ConnectedSpace (Quotient O.setoid)]
@[implicit_reducible]
noncomputable def cl1 : PoincareMT.d5.{u} n := by
  let := atE U hU O
  let := aQU U hU O hsmooth
  let : T2Space (Quotient O.setoid) := O.ePa hclosed
  let : Jg (Quotient O.setoid) :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) _
  let : SecondCountableTopology (Quotient O.setoid) :=
    O.gxI
  let : Qq (Quotient O.setoid) := borel (Quotient O.setoid)
  let : Qv (Quotient O.setoid) := ⟨rfl⟩
  exact
    { carrier := Quotient O.setoid
      topologicalSpace := inferInstance
      measurableSpace := inferInstance
      borelSpace := inferInstance
      chartedSpace := atE U hU O
      isManifold := inferInstance
      t2Space := inferInstance
      t3Space := inferInstance
      abd := inferInstance
      connected := isConnected_univ }
@[simp] theorem aft4 :
    (cl1 U hU O hsmooth hclosed).carrier = Quotient O.setoid := rfl
@[simp] theorem aft5 :
    (cl1 U hU O hsmooth hclosed).topologicalSpace =
      (inferInstance : Qc (Quotient O.setoid)) := rfl
@[simp] theorem aft6 :
    (cl1 U hU O hsmooth hclosed).chartedSpace =
      atE U hU O := rfl
@[simp] theorem aft7 :
    (cl1 U hU O hsmooth hclosed).measurableSpace =
      borel (Quotient O.setoid) := rfl
end Poincare.Gluing.avO
end
section
open Set Filter Metric
open scoped Topology NNReal
namespace PoincareMT.adN
variable {ι : Type*} {X : ι → Type*}
def overlap (D : ∀ i j, X i × X j → ℝ) (i j : ι) : Set (X i) :=
  {x | ∃ y, D i j (x, y) = 0}
noncomputable def transition [∀ i, Nonempty (X i)]
    (D : ∀ i j, X i × X j → ℝ) (i j : ι) (x : X i) : X j := by
  classical
  exact if h : x ∈ overlap D i j then Classical.choose h else Classical.ofNonempty
theorem eXV [∀ i, Nonempty (X i)]
    (D : ∀ i j, X i × X j → ℝ) {i j : ι} {x : X i}
    (hx : x ∈ overlap D i j) : D i j (x, transition D i j x) = 0 := by
  classical
  simpa only [transition, dif_pos hx] using Classical.choose_spec hx
variable [∀ i, Ja (X i)]
    {M : ℕ → Type*} [∀ k, Ja (M k)]
    {e : ∀ k i, X i → M k} {D : ∀ i j, X i × X j → ℝ}
    (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
      (𝓝 (D i j (x, y))))
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
include hD in
omit [∀ i, Ja (X i)] in
theorem qkt (i : ι) : overlap D i i = univ := by
  ext x
  exact ⟨fun _ => mem_univ _, fun _ => ⟨x, self hD i x⟩⟩
include hD he jG hc in
theorem iGb [∀ i, Jg (X i)]
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r)) (i j : ι) :
    IsOpen (overlap D i j) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨y, hxy⟩
  exact znB hD L he hopen c hc jG hconn hxy
variable [∀ i, Nonempty (X i)]
include hD jG hc in
theorem esU {i j : ι} {x : X i} {y : X j} :
    D i j (x, y) = 0 ↔ x ∈ overlap D i j ∧ transition D i j x = y := by
  constructor
  · intro h
    have hx : x ∈ overlap D i j := ⟨y, h⟩
    exact ⟨hx, znp hD c hc jG (eXV D hx) h⟩
  · rintro ⟨hx, rfl⟩
    exact eXV D hx
include hD in
omit [∀ i, Ja (X i)] in
theorem mnA {i j : ι} {x : X i} (hx : x ∈ overlap D i j) :
    transition D i j x ∈ overlap D j i :=
  ⟨x, (comm hD j i _ _).trans (eXV D hx)⟩
include hD jG hc in
theorem mnB {i j : ι} {x : X i} (hx : x ∈ overlap D i j) :
    transition D j i (transition D i j x) = x :=
  (esU hD c hc jG).mp
    ((comm hD j i _ _).trans (eXV D hx)) |>.2
include hD jG hc in
theorem mnx (i : ι) (x : X i) : transition D i i x = x :=
  (esU hD c hc jG).mp (self hD i x) |>.2
include hD he jG hc in
theorem qky (i j : ι) :
    Jf (Real.toNNReal ((L i : ℝ) / c j))
      (transition D i j) (overlap D i j) := by
  apply LipschitzOnWith.of_dist_le'
  intro x hx y hy
  have hx0 := eXV D hx
  have hy0 := eXV D hy
  have h1 := triangle hD j i j (transition D i j x) x (transition D i j y)
  have h2 := triangle hD i i j x y (transition D i j y)
  rw [(comm hD j i _ _).trans hx0, zero_add] at h1
  rw [hy0, add_zero] at h2
  have h := (lower hD c jG j _ _).trans
    (h1.trans (h2.trans (upper hD L he i x y)))
  calc
    dist (transition D i j x) (transition D i j y) ≤
        ((L i : ℝ) * dist x y) / c j :=
      (le_div_iff₀ (hc j)).2 (by simpa only [mul_comm] using h)
    _ = (L i : ℝ) / c j * dist x y := by ring
include hD he jG hc in
noncomputable def qks [∀ i, Jg (X i)]
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r)) (i j : ι) :
    Qn (X i) (X j) where
  toFun := transition D i j
  invFun := transition D j i
  source := overlap D i j
  target := overlap D j i
  map_source' := fun _ hx => mnA hD hx
  map_target' := fun _ hx => mnA hD hx
  left_inv' := fun _ hx => mnB hD c hc jG hx
  right_inv' := fun _ hx => mnB hD c hc jG hx
  open_source := iGb hD L he c hc jG hopen hconn i j
  open_target := iGb hD L he c hc jG hopen hconn j i
  continuousOn_toFun := (qky hD L he c hc jG i j).continuousOn
  continuousOn_invFun := (qky hD L he c hc jG j i).continuousOn
include hD jG hc in
theorem mny {i j l : ι} {x : X i}
    (hx : x ∈ overlap D i j) (hy : transition D i j x ∈ overlap D j l) :
    x ∈ overlap D i l ∧
      transition D j l (transition D i j x) = transition D i l x := by
  have h := qkx hD (eXV D hx) (eXV D hy)
  obtain ⟨hx', heq⟩ := (esU hD c hc jG).mp h
  exact ⟨hx', heq.symm⟩
end PoincareMT.adN
end
section
open scoped Manifold ContDiff Bundle
open Function Topology
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem cON {f : M → ℝ}
    {X : (x : M) → Qb (𝓡 n) x} {x : M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (hX : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) x) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ mvfderiv (𝓡 n) f y (X y)) x := by
  have hϕ := hf.mfderiv_const (m := ∞) (by simp)
  have happ := ContMDiffAt.clm_apply_of_inCoordinates
    (F₁ := Qa ℝ (Fin n)) (F₂ := ℝ)
    (B₁ := M) (B₂ := ℝ) (E₁ := fun y : M ↦ Qb (𝓡 n) y)
    (E₂ := fun y : ℝ ↦ Qb 𝓘(ℝ, ℝ) y)
    (b₁ := id) (b₂ := f) (m₀ := x)
    (ϕ := fun y ↦ mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f y)
    (v := X) hϕ hX hf
  have hsnd := contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℝ 𝓘(ℝ, ℝ)
  exact (hsnd _).comp x happ
theorem ffJ {U : Set M} (hU : IsOpen U)
    {f : M → ℝ} {X : (x : M) → Qb (𝓡 n) x}
    (hf : Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hX : Qp (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) U) :
    Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ mvfderiv (𝓡 n) f y (X y)) U := by
  intro x hx
  exact (cON
    ((hf x hx).contMDiffAt (hU.mem_nhds hx))
    ((hX x hx).contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt
private theorem lh0 {U : Set M} (hU : IsOpen U)
    {X Y : (x : M) → Qb (𝓡 n) x}
    (hX : Qp (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) U)
    (hY : Qp (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) U) :
    Qp (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (VectorField.mlieBracket (𝓡 n) X Y)) U := by
  intro x hx
  have hX' := (hX x hx).contMDiffAt (hU.mem_nhds hx)
  have hY' := (hY x hx).contMDiffAt (hU.mem_nhds hx)
  letI : Qg (𝓡 n) (minSmoothness ℝ 2) M := by
    apply IsManifold.of_le (n := (↑(⊤ : ℕ∞) : ℕ∞ω))
    simpa [minSmoothness_eq_infty] using
      (minSmoothness_monotone (𝕜 := ℝ)
        (by
          exact WithTop.coe_le_coe.mpr
            (show (2 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)))
  letI : Qg (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  exact (hX'.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY' (by simp)).contMDiffWithinAt
theorem b5J (D : aO g)
    {U : Set M} (hU : IsOpen U) {X Y Z : (x : M) → Qb (𝓡 n) x}
    (hX : Qp (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) U)
    (hY : Qp (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) U)
    (hZ : Qp (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z) U) :
    Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y ↦ g.inner y (D.connection Y y (X y)) (Z y)) U := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h1 := ffJ hU (hY.inner_bundle hZ) hX
  have h2 := ffJ hU (hZ.inner_bundle hX) hY
  have h3 := ffJ hU (hX.inner_bundle hY) hZ
  have hb1 := (lh0 hU hX hY).inner_bundle hZ
  have hb2 := (lh0 hU hY hZ).inner_bundle hX
  have hb3 := (lh0 hU hZ hX).inner_bundle hY
  have hs := (((((h1.add h2).sub h3).add hb1).sub hb2).add hb3).div_const (2 : ℝ)
  apply hs.congr
  intro y hy
  have hk := ffI D
    (((hX y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
    (((hY y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
    (((hZ y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
  have hinner : ∀ (q : M) (u v : Qb (𝓡 n) q),
      g.inner q u v = inner ℝ u v := by
    intro q u v
    rfl
  rw [hinner]
  rw [hinner] at hk
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
  simpa [mul_comm, hinner] using hk
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Function Topology Filter
universe u v w
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem bkb
    {E : Type v} [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    {F : Type w} [Qd F] [Qh ℝ F]
    {L : M → E →L[ℝ] F} {x : M}
    (hL : ∀ v : E, Qj (𝓡 n) 𝓘(ℝ, F) ∞ (fun y ↦ L y v) x) :
    Qj (𝓡 n) 𝓘(ℝ, E →L[ℝ] F) ∞ L x := by
  let d := Module.finrank ℝ E
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  have jU : Qj (𝓡 n) 𝓘(ℝ, Fin d → F) ∞ (fun y ↦ e₂ (L y)) x := by
    apply contMDiffAt_pi_space.mpr
    intro i
    exact hL _
  have h := e₂.symm.toContinuousLinearMap.contMDiffAt.comp x jU
  have heq : (fun y ↦ e₂.symm (e₂ (L y))) = L := by
    funext y
    exact e₂.symm_apply_apply (L y)
  have h' : Qj (𝓡 n) 𝓘(ℝ, E →L[ℝ] F) ∞
      (fun y ↦ e₂.symm (e₂ (L y))) x := by
    simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe] using! h
  rw [heq] at h'
  exact h'
theorem cAo (g : RiemannianMetric n M)
    (σ : (y : M) → Qb (𝓡 n) y) {x : M}
    (hσ : ∀ v : Qb (𝓡 n) x,
      Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y ↦ g.inner y (σ y)
          (FiberBundle.extend (Qa ℝ (Fin n)) v y)) x) :
    Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% σ) x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E := Qa ℝ (Fin n)
  let t := trivializationAt E (Qb (𝓡 n) : M → Type _) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let S := fun y ↦ t.symmL ℝ y
  have b5K (v : E) {y : M} (hy : y ∈ t.baseSet) :
      FiberBundle.extend E (S x v) y = S y v := by
    change t.symm y (t ⟨x, t.symmL ℝ x v⟩).2 = t.symmL ℝ y v
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) t hx,
      t.continuousLinearMapAt_symmL hx, t.symmL_apply hy]
  have hS (v : E) :
      Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
        (T% (fun y ↦ S y v)) x := by
    have he := (avC (S x v)).contMDiffAt (t.open_baseSet.mem_nhds hx)
    apply he.congr_of_eventuallyEq
    filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
    exact congrArg (Bundle.TotalSpace.mk y) (b5K v hy).symm
  let B : M → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
    (g.inner y).bilinearComp (S y) (S y)
  let P : M → E →L[ℝ] ℝ := fun y ↦ (g.inner y (σ y)).comp (S y)
  let Q := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  let A : M → E →L[ℝ] E := fun y ↦ Q.toContinuousLinearMap.comp (B y)
  have hB : Qj (𝓡 n) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B x := by
    apply bkb
    intro v
    apply bkb
    intro w
    exact (hS v).inner_bundle (hS w)
  have hP : Qj (𝓡 n) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ P x := by
    apply bkb
    intro v
    apply (hσ (S x v)).congr_of_eventuallyEq
    filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
    exact congrArg (g.inner y (σ y)) (b5K v hy).symm
  have hA : Qj (𝓡 n) 𝓘(ℝ, E →L[ℝ] E) ∞ A x :=
    contMDiffAt_const.clm_comp hB
  have hInv {y : M} (hy : y ∈ t.baseSet) : (A y).IsInvertible := by
    have hz (v : E) (hv : A y v = 0) : v = 0 := by
      have hBv : B y v = 0 := Q.injective (by simpa [A] using hv)
      have hinner : g.inner y (S y v) (S y v) = 0 := by
        simpa [B] using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hBv
      have hSv : S y v = 0 := by
        by_contra hne
        exact (ne_of_gt (g.pos y _ hne)) hinner
      have hv' := congrArg (t.continuousLinearMapAt ℝ y) hSv
      simpa only [S, t.continuousLinearMapAt_symmL hy, map_zero] using hv'
    have hinj : Function.Injective (A y) := by
      intro v w h
      apply sub_eq_zero.mp
      apply hz
      rw [map_sub, h, sub_self]
    have hsurj : Function.Surjective (A y) :=
      (LinearMap.injective_iff_surjective).mp hinj
    exact ⟨(LinearEquiv.ofBijective (A y).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
      by ext v; rfl⟩
  have hAi : Qj (𝓡 n) 𝓘(ℝ, E →L[ℝ] E) ∞ (fun y ↦ (A y).inverse) x :=
    (hInv hx).contDiffAt_map_inverse.contMDiffAt.comp x hA
  have hrec : Qj (𝓡 n) 𝓘(ℝ, E) ∞
      (fun y ↦ (A y).inverse (Q (P y))) x :=
    hAi.clm_apply (Q.toContinuousLinearMap.contMDiffAt.comp x hP)
  rw [t.contMDiffAt_section_iff hx]
  apply hrec.congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) t hy]
  apply Eq.symm
  apply (hInv hy).inverse_apply_eq.mpr
  change Q (P y) = Q (B y (t.continuousLinearMapAt ℝ y (σ y)))
  apply congrArg Q
  ext v
  change g.inner y (σ y) (S y v) =
    g.inner y (S y (t.continuousLinearMapAt ℝ y (σ y))) (S y v)
  rw [t.symmL_continuousLinearMapAt hy]
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal unitInterval
universe u
namespace PoincareMT
structure aGf where
  map : Jj (Fin 2 → I) abk
  pole : abk
  surjective : Function.Surjective map
  cf7 : ∀ y ∈ Cube.boundary (Fin 2), map y = pole
  dQZ : ∀ y z, map y = map z ↔
    y = z ∨ (y ∈ Cube.boundary (Fin 2) ∧ z ∈ Cube.boundary (Fin 2))
section Carrier
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
def boF (Gamma : beX (M := M)) :
    Jj abk (yW (M := M)) :=
  ⟨Gamma.family, Gamma.continuous⟩
def bvG (q : aGf) (x : M)
    (Gamma : beX (M := M)) : Prop :=
  Gamma.basepoint = x ∧ Gamma.bCG.b5U = q.map
def daW (x : M)
    (F : Jj (Fin 2 → I) (yW (M := M))) : Prop :=
  (∀ z, z 0 = 0 ∨ z 1 = 0 ∨ z 1 = 1 → F z = aky x) ∧
    ∀ z, z 0 = 1 → ∃ p : M, F z = aky p
end Carrier
section Postcomposition
variable {M N : Type u}
  [Qc M] [Qe lQ M] [Qg (𝓡 3) ∞ M]
  [Qc N] [Qe lQ N] [Qg (𝓡 3) ∞ N]
structure bto (f : Jj M N) where
  map : Jj (yW (M := M)) (yW (M := N))
  dQ0 : ∀ gamma z, (map gamma).extension z = f (gamma.extension z)
  cto : ∀ p : M, map (aky p) = aky (f p)
theorem bto.caT {f : Jj M N}
    (L : bto f) {x : M} {y : N} (based : f x = y) :
    L.map (aky x) = aky y :=
  (L.cto x).trans (congrArg aky based)
end Postcomposition
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
def gl8 (γ₁ γ₂ : yW (M := M)) : Prop :=
  ∃ r : b4v, ∀ z : q9,
    γ₁ z = γ₂ (r.map z)
end PoincareMT
end
section
namespace PoincareMT.Proofs.M61
instance ae1Q : CompactSpace abk := by
  let e : (Metric.sphere (0 : lQ) 1) ≃ₜ abk :=
    Homeomorph.setCongr (by ext z; exact mem_sphere_zero_iff_norm)
  exact e.compactSpace
instance u03 : Nonempty abk :=
  ⟨⟨EuclideanSpace.basisFun (Fin 3) ℝ 0,
    (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0⟩⟩
end PoincareMT.Proofs.M61
end
section
open Set Filter Metric
open scoped Topology ContDiff
namespace Poincare.air
variable {X Y : Type*} [Qd X] [Qh ℝ X]
  [FiniteDimensional ℝ X] [Qd Y] [Qh ℝ Y]
  [FiniteDimensional ℝ Y]
theorem wqq
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (f : ℕ → ℝ × X → Y)
    (hf : ∀ j, Qo ℝ ∞ (f j) (Iic 0 ×ˢ ball 0 R))
    (hbound : ∀ a : ℝ, 0 < a → ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ j t, t ∈ Ioo (-a) 0 → ∀ x ∈ closedBall (0 : X) ρ,
        ‖iteratedFDeriv ℝ m (f j) (t, x)‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ F : ℝ × X → Y,
      Qo ℝ ∞ F (Iic 0 ×ˢ closedBall 0 ρ) ∧
      ∀ m K, Qr K → K ⊆ Iic 0 ×ˢ closedBall (0 : X) ρ →
        Ji
          (fun j => iteratedFDerivWithin ℝ m (f (σ j)) (Iic 0 ×ˢ closedBall 0 ρ))
          (iteratedFDerivWithin ℝ m F (Iic 0 ×ˢ closedBall 0 ρ)) atTop K := by
  let Ω : Set (ℝ × X) := Iic 0 ×ˢ closedBall 0 ρ
  have hclosed : IsClosed Ω := isClosed_Iic.prod isClosed_closedBall
  have hconvex : Convex ℝ Ω := (convex_Iic 0).prod (convex_closedBall 0 ρ)
  have hne : (interior Ω).Nonempty := by
    rw [show Ω = Iic 0 ×ˢ closedBall (0 : X) ρ from rfl,
      interior_prod_eq, interior_Iic, interior_closedBall (0 : X) hρ.ne']
    exact ⟨(-1, 0), by simp [hρ]⟩
  have hunique := uniqueDiffOn_convex hconvex hne
  have hΩ : Ω ⊆ Iic 0 ×ˢ ball (0 : X) R :=
    prod_mono subset_rfl (closedBall_subset_ball hρR)
  have hfs (j : ℕ) : Qo ℝ ∞ (f j) Ω := (hf j).mono hΩ
  apply lHJ hclosed hconvex hne f hfs
  intro K hK hKΩ m
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn
    (continuous_fst.continuousOn : Qi (fun z : ℝ × X => z.1) K)
  let a := max b 0 + 1
  have ha : 0 < a := by dsimp [a]; linarith [le_max_right b 0]
  obtain ⟨B, hB, a34⟩ := hbound a ha m
  refine ⟨B, hB, fun j z hz => ?_⟩
  let U : Set (ℝ × X) := Ioo (-a) 0 ×ˢ ball 0 ρ
  have hUo : IsOpen U := isOpen_Ioo.prod isOpen_ball
  have hUΩ : U ⊆ Ω := prod_mono (fun t ht => ht.2.le) ball_subset_closedBall
  have dDN : z ∈ closure U := by
    rw [show U = Ioo (-a) 0 ×ˢ ball (0 : X) ρ from rfl, closure_prod_eq,
      closure_Ioo (by linarith : -a ≠ 0), closure_ball (0 : X) hρ.ne']
    refine ⟨⟨?_, (hKΩ hz).1⟩, (hKΩ hz).2⟩
    have hbz : -b ≤ z.1 := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hb z hz)).1
    dsimp [a]
    linarith [le_max_left b 0]
  have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)
  apply ContinuousWithinAt.closure_le dDN
    (((hfs j).continuousOn_iteratedFDerivWithin hm hunique z (hKΩ hz)).norm.mono hUΩ)
    continuousWithinAt_const
  intro y hy
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hunique
    (((hfs j).contDiffAt (mem_of_superset (hUo.mem_nhds hy) hUΩ)).of_le hm) (hUΩ hy)]
  exact a34 j y.1 hy.1 y.2 (ball_subset_closedBall hy.2)
end Poincare.air
end
section
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace Poincare.air.alU
variable {X : Type*} [Ja X] {p : X}
def a3f (p : X) (mK : ap7 p) :=
  @SeparationQuotient (awm p)
    (ipi mK).toUniformSpace.toTopologicalSpace
instance ae7a (mK : ap7 p) :
    Ja (a3f p mK) := by
  letI := ipi mK
  exact SeparationQuotient.instMetricSpace
def byF (mK : ap7 p)
    (γ : awm p) : a3f p mK :=
  @SeparationQuotient.mk (awm p)
    (ipi mK).toUniformSpace.toTopologicalSpace γ
theorem gDV (mK : ap7 p)
    (γ η : awm p) :
    dist (byF mK γ) (byF mK η) =
      bMr γ η := by
  let := ipi mK
  exact SeparationQuotient.dist_mk γ η
theorem dTB (mK : ap7 p) :
    Function.Surjective (byF mK) := by
  exact @SeparationQuotient.surjective_mk (awm p)
    (ipi mK).toUniformSpace.toTopologicalSpace
theorem jMr (mK : ap7 p) :
    Qu (byF mK) := by
  apply continuous_iff_continuousAt.mpr
  intro γ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have heval : Qu (fun η : awm p => η.1 1) :=
    (continuous_apply 1).comp continuous_subtype_val
  filter_upwards [heval.continuousAt.eventually (Metric.ball_mem_nhds (γ.1 1) hε)] with η hη
  rw [gDV]
  exact (wtg mK η γ).trans_lt hη
instance ae7b [ProperSpace X] (mK : ap7 p) :
    CompactSpace (a3f p mK) :=
  (dTB mK).compactSpace
    (jMr mK)
end Poincare.air.alU
end
end
section
open Set Filter Metric
open scoped Topology
namespace PoincareMT.adN
theorem wvV
    {X M : Type*} [Ja X] [Ja M]
    {e f : X → M} {x : X} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hcompact : Qr (closedBall x r))
    (hf : Qi f (closedBall x r))
    (hopen : IsOpen (f '' ball x r))
    (jG : ∀ y ∈ closedBall x r, c * dist y x ≤ dist (e y) (e x))
    (lZ : ∀ y ∈ closedBall x r, dist (f y) (e y) < c * r / 4)
    (hconn : IsPreconnected (ball (e x) (c * r / 2))) :
    ball (e x) (c * r / 2) ⊆ f '' ball x r := by
  have hcr : 0 < c * r := mul_pos hc hr
  have hclosed : IsClosed (f '' closedBall x r) := (hcompact.image_of_continuousOn hf).isClosed
  have hclosure : closure (f '' ball x r) ⊆ f '' closedBall x r :=
    closure_minimal (image_mono ball_subset_closedBall) hclosed
  apply hconn.subset_of_closure_inter_subset hopen
  · refine ⟨f x, ?_, mem_image_of_mem f (mem_ball_self hr)⟩
    have hx := lZ x (mem_closedBall_self hr.le)
    change dist (f x) (e x) < c * r / 2
    linarith
  · rintro _ ⟨hz, aYy⟩
    obtain ⟨y, hy, rfl⟩ := hclosure hz
    apply mem_image_of_mem
    have hdist : c * dist y x < c * r := by
      have htri := dist_triangle (e y) (f y) (e x)
      have iJ := lZ y hy
      rw [dist_comm (e y) (f y)] at htri
      have fCP : dist (f y) (e x) < c * r / 2 := aYy
      linarith [jG y hy]
    exact (mul_lt_mul_iff_right₀ hc).mp hdist
theorem wvW
    {X : Type*} [Ja X] {M : ℕ → Type*} [∀ k, Ja (M k)]
    {e f : ∀ k, X → M k} {x : X} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hcompact : Qr (closedBall x r))
    (hf : ∀ᶠ k in atTop, Qi (f k) (closedBall x r))
    (hopen : ∀ᶠ k in atTop, IsOpen (f k '' ball x r))
    (jG : ∀ k y, y ∈ closedBall x r → c * dist y x ≤ dist (e k y) (e k x))
    (lZ : Ji (fun k y => dist (f k y) (e k y))
      (fun _ => 0) atTop (closedBall x r))
    (hconn : ∀ k, IsPreconnected (ball (e k x) (c * r / 2))) :
    ∀ᶠ k in atTop, ball (e k x) (c * r / 2) ⊆ f k '' ball x r := by
  have cQ : ∀ᶠ k in atTop, ∀ y ∈ closedBall x r,
      dist (f k y) (e k y) < c * r / 4 := by
    have h := Metric.tendstoUniformlyOn_iff.mp lZ (c * r / 4)
      (div_pos (mul_pos hc hr) (by norm_num))
    filter_upwards [h] with k hk y hy
    simpa only [dist_zero_left, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hk y hy
  filter_upwards [hf, hopen, cQ] with k hfk hok hsk
  exact wvV hr hc hcompact hfk hok
    (jG k) hsk (hconn k)
end PoincareMT.adN
end
section
set_option maxHeartbeats 1000000
open scoped Manifold ContDiff Bundle Topology
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
theorem g8b
    [Qg (𝓡 n) ∞ M]
    {F G : Type*} [Qd F] [Qh ℝ F]
    [Qd G] [Qh ℝ G] [FiniteDimensional ℝ F]
    {f : M → F →L[ℝ] G} {p : M} :
    Qj (𝓡 n) 𝓘(ℝ, F →L[ℝ] G) ∞ f p ↔
      ∀ v : F, Qj (𝓡 n) 𝓘(ℝ, G) ∞ (fun q ↦ f q v) p := by
  constructor
  · intro h v
    exact h.clm_apply contMDiffAt_const
  · intro h
    let d := Module.finrank ℝ F
    have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
    let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
    let e₂ := (e₁.arrowCongr (ContinuousLinearEquiv.refl ℝ G)).trans
      (ContinuousLinearEquiv.piRing (Fin d))
    have hc : Qj (𝓡 n) 𝓘(ℝ, Fin d → G) ∞ (fun q ↦ e₂ (f q)) p := by
      apply contMDiffAt_pi_space.mpr
      intro i
      change Qj (𝓡 n) 𝓘(ℝ, G) ∞
        (fun q ↦ f q (e₁.symm (Pi.single i 1))) p
      exact h (e₁.symm (Pi.single i 1))
    have hb := (contMDiffAt_const (c := e₂.symm.toContinuousLinearMap)).clm_apply hc
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using hb
variable [Qg (𝓡 n) ∞ M]
theorem vTN
    (g : RiemannianMetric n M) {U : Set M} (hU : IsOpen U)
    (X Y Z : (x : M) → Qb (𝓡 n) x)
    (hX : Qp (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) ∞ (T% X) U)
    (hY : Qp (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) ∞ (T% Y) U)
    (hZ : Qp (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) ∞ (T% Z) U) :
    Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x ↦
        mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) +
        mvfderiv (𝓡 n) (fun y ↦ g.inner y (Z y) (X y)) x (Y x) -
        mvfderiv (𝓡 n) (fun y ↦ g.inner y (X y) (Y y)) x (Z x) +
        g.inner x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x) -
        g.inner x (Y x) (VectorField.mlieBracket (𝓡 n) X Z x) -
        g.inner x (X x) (VectorField.mlieBracket (𝓡 n) Y Z x)) U := by
  intro x hx
  have hXp := (hX x hx).contMDiffAt (hU.mem_nhds hx)
  have hYp := (hY x hx).contMDiffAt (hU.mem_nhds hx)
  have hZp := (hZ x hx).contMDiffAt (hU.mem_nhds hx)
  let : Qg (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞)
      (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  let : Qg (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hXY := hX.inner_bundle hY
  have hZX := hZ.inner_bundle hX
  have hYZ := hY.inner_bundle hZ
  have g8c := (hXY x hx).contMDiffAt (hU.mem_nhds hx)
  have g8d := (hZX x hx).contMDiffAt (hU.mem_nhds hx)
  have g8e := (hYZ x hx).contMDiffAt (hU.mem_nhds hx)
  have g8f := ContMDiffAt.clm_apply_of_inCoordinates
    (b₁ := id) (b₂ := fun q ↦ (g.inner q) (Y q) (Z q))
    (g8e.mfderiv_const (m := ∞) (n := ∞) (by simp)) hXp g8e
  have g8g := ContMDiffAt.clm_apply_of_inCoordinates
    (b₁ := id) (b₂ := fun q ↦ (g.inner q) (Z q) (X q))
    (g8d.mfderiv_const (m := ∞) (n := ∞) (by simp)) hYp g8d
  have g8h := ContMDiffAt.clm_apply_of_inCoordinates
    (b₁ := id) (b₂ := fun q ↦ (g.inner q) (X q) (Y q))
    (g8c.mfderiv_const (m := ∞) (n := ∞) (by simp)) hZp g8c
  have fDx := hXp.mlieBracket_vectorField (m := ⊤) (n := ⊤) hYp (by simp)
  have fDy := hXp.mlieBracket_vectorField (m := ⊤) (n := ⊤) hZp (by simp)
  have fDz := hYp.mlieBracket_vectorField (m := ⊤) (n := ⊤) hZp (by simp)
  have kJE := (Bundle.contMDiffAt_totalSpace.mp g8f).2
  have kJF := (Bundle.contMDiffAt_totalSpace.mp g8g).2
  have kJG := (Bundle.contMDiffAt_totalSpace.mp g8h).2
  have hsum := (((((kJE.add kJF).sub kJG).add
    (fDx.inner_bundle hZp)).sub (hYp.inner_bundle fDy)).sub
    (hXp.inner_bundle fDz))
  convert hsum.contMDiffWithinAt using 1
  funext y
  simp only [trivializationAt_model_space_apply, Pi.add_apply]
  rfl
theorem g8a
    (g : RiemannianMetric n M)
    (A : (Y : (x : M) → Qb (𝓡 n) x) →
      (x : M) → Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x)
    (hA : ∀ (X Y Z : (x : M) → Qb (𝓡 n) x) {x : M},
      Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) (T% X) x →
      Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) (T% Y) x →
      Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) (T% Z) x →
      g.inner x (A Y x (X x)) (Z x) = (1 / 2 : ℝ) *
        (mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) +
        mvfderiv (𝓡 n) (fun y ↦ g.inner y (Z y) (X y)) x (Y x) -
        mvfderiv (𝓡 n) (fun y ↦ g.inner y (X y) (Y y)) x (Z x) +
        g.inner x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x) -
        g.inner x (Y x) (VectorField.mlieBracket (𝓡 n) X Z x) -
        g.inner x (X x) (VectorField.mlieBracket (𝓡 n) Y Z x)))
    {U : Set M} (hU : IsOpen U)
    (Y : (x : M) → Qb (𝓡 n) x)
    (hY : Qp (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) ∞ (T% Y) U) :
    Qp (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)))) ∞
      (fun x ↦ Bundle.TotalSpace.mk' ((Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n))) x (A Y x)) U := by
  intro p hp
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  have hep : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  let frame (v : (Qa ℝ (Fin n))) (q : M) : Qb (𝓡 n) q := e.symmL ℝ q v
  have hframe (v : (Qa ℝ (Fin n))) : Qp (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) ∞
      (T% (frame v)) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff (IB := (𝓡 n)) (n := ∞)]
    refine (contMDiffOn_const (c := v)).congr ?_
    intro q hq
    simpa [frame, Trivialization.symmL_apply _ hq] using
      congrArg Prod.snd (e.apply_mk_symm hq v)
  let K (X Y Z : (x : M) → Qb (𝓡 n) x) (x : M) : ℝ :=
    mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) +
    mvfderiv (𝓡 n) (fun y ↦ g.inner y (Z y) (X y)) x (Y x) -
    mvfderiv (𝓡 n) (fun y ↦ g.inner y (X y) (Y y)) x (Z x) +
    g.inner x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x) -
    g.inner x (Y x) (VectorField.mlieBracket (𝓡 n) X Z x) -
    g.inner x (X x) (VectorField.mlieBracket (𝓡 n) Y Z x)
  let G (q : M) : (Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)) →L[ℝ] ℝ :=
    ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n)) (Qb (𝓡 n))
      ((Qa ℝ (Fin n)) →L[ℝ] ℝ) (fun x ↦ Qb (𝓡 n) x →L[ℝ] ℝ) p q p q (g.inner q)
  let B (q : M) : (Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)) :=
    ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n)) (Qb (𝓡 n)) (Qa ℝ (Fin n)) (Qb (𝓡 n))
      p q p q (A Y q)
  have hG : Qj (𝓡 n) 𝓘(ℝ, (Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)) →L[ℝ] ℝ) ∞ G p := by
    exact ((contMDiffAt_hom_bundle (fun q ↦
      (TotalSpace.mk' ((Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)) →L[ℝ] ℝ) q (g.inner q) :
        TotalSpace ((Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)) →L[ℝ] ℝ)
          (fun x ↦ Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)))).mp
      (g.contMDiff p)).2
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have apS (q : M) (hq : q ∈ e.baseSet) : (G q).IsInvertible := by
    rw [show G q =
      (e.continuousLinearEquivAt ℝ q hq).arrowCongr (1 : ℝ ≃L[ℝ] ℝ) ∘L
        (g.inner q) ∘L (e.continuousLinearEquivAt ℝ q hq).symm by
      ext a b
      dsimp [G]
      rw [inCoordinates_apply_eq₂ (F₁ := (EuclideanSpace ℝ (Fin n))) (F₂ := (EuclideanSpace ℝ (Fin n))) (F₃ := ℝ)
        (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
        (E₃ := fun _ : M ↦ ℝ) hq hq (by simp)]
      simp [e]
      rfl]
    let : FiniteDimensional ℝ (Qb (𝓡 n) q) :=
      VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n)) (Qb (𝓡 n) : M → Type _) q
    have hinj : Function.Injective (g.inner q).toLinearMap := by
      intro a b hab
      apply ext_inner_right ℝ
      intro c
      exact congrArg (fun L : Qb (𝓡 n) q →L[ℝ] ℝ ↦ L c) hab
    have hdim : Module.finrank ℝ (Qb (𝓡 n) q) =
        Module.finrank ℝ (Qb (𝓡 n) q →L[ℝ] ℝ) := by
      calc
        _ = Module.finrank ℝ (Module.Dual ℝ (Qb (𝓡 n) q)) :=
          Subspace.dual_finrank_eq.symm
        _ = _ := (LinearMap.toContinuousLinearMap :
          (Qb (𝓡 n) q →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Qb (𝓡 n) q →L[ℝ] ℝ)).finrank_eq
    let j : Qb (𝓡 n) q ≃L[ℝ] (Qb (𝓡 n) q →L[ℝ] ℝ) :=
      ((g.inner q).toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv
    have hi : (g.inner q).IsInvertible := by
      rw [show g.inner q = j by
        ext a b
        rfl]
      exact ContinuousLinearMap.isInvertible_equiv
    have ays : ((e.continuousLinearEquivAt ℝ q hq).arrowCongr
        (1 : ℝ ≃L[ℝ] ℝ) :
        (Qb (𝓡 n) q →L[ℝ] ℝ) →L[ℝ] ((Qa ℝ (Fin n)) →L[ℝ] ℝ)).IsInvertible :=
      ContinuousLinearMap.isInvertible_equiv
    have hT : ((e.continuousLinearEquivAt ℝ q hq).symm :
        (Qa ℝ (Fin n)) →L[ℝ] Qb (𝓡 n) q).IsInvertible := ContinuousLinearMap.isInvertible_equiv
    exact ays.comp (hi.comp hT)
  have g8i : Qj (𝓡 n) 𝓘(ℝ, ((Qa ℝ (Fin n)) →L[ℝ] ℝ) →L[ℝ] (Qa ℝ (Fin n))) ∞
      (fun q ↦ ContinuousLinearMap.inverse (G q)) p :=
    (apS p hep).contDiffAt_map_inverse.contMDiffAt.comp p hG
  have hB : Qj (𝓡 n) 𝓘(ℝ, (Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n))) ∞ B p := by
    apply g8b.mpr
    intro v
    have hQv : Qj (𝓡 n) 𝓘(ℝ, (Qa ℝ (Fin n)) →L[ℝ] ℝ) ∞
        (fun q ↦ (G q).comp (B q) v) p := by
      apply g8b.mpr
      intro w
      have hR : Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ (K (frame v) Y (frame w))
          (U ∩ e.baseSet) :=
        vTN g (hU.inter e.open_baseSet)
          (frame v) Y (frame w) ((hframe v).mono inter_subset_right)
          (hY.mono inter_subset_left) ((hframe w).mono inter_subset_right)
      have heq : ∀ᶠ q in 𝓝 p, (G q) (B q v) w =
          (1 / 2 : ℝ) * K (frame v) Y (frame w) q := by
        filter_upwards [hU.mem_nhds hp, e.open_baseSet.mem_nhds hep] with q hq hqe
        have hXq := ((hframe v q hqe).contMDiffAt
          (e.open_baseSet.mem_nhds hqe)).mdifferentiableAt (by simp)
        have hYq := ((hY q hq).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
        have hZq := ((hframe w q hqe).contMDiffAt
          (e.open_baseSet.mem_nhds hqe)).mdifferentiableAt (by simp)
        rw [show (G q) (B q v) w = g.inner q (A Y q (frame v q)) (frame w q) by
          dsimp [G, B]
          rw [inCoordinates_apply_eq₂ (F₁ := (EuclideanSpace ℝ (Fin n))) (F₂ := (EuclideanSpace ℝ (Fin n))) (F₃ := ℝ)
            (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
            (E₃ := fun _ : M ↦ ℝ) hqe hqe (by simp)]
          rw [ContinuousLinearMap.inCoordinates_eq hqe hqe]
          simp only [Trivial.fiberBundle_trivializationAt',
            Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq,
            ContinuousLinearMap.comp_apply]
          have hcancel (z : TangentSpace (𝓡 n) q) :
              e.symmL ℝ q ((e.continuousLinearEquivAt ℝ q hqe) z) = z := by
            rw [← e.symm_continuousLinearEquivAt_eq' hqe]
            exact (e.continuousLinearEquivAt ℝ q hqe).symm_apply_apply z
          rw [← Trivialization.symmL_apply (R := ℝ) e hqe]
          rw [Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) e hqe]
          change g.inner q (e.symmL ℝ q ((e.continuousLinearEquivAt ℝ q hqe)
            (A Y q (e.symmL ℝ q v)))) (e.symm q w) = _
          rw [hcancel]
          rw [← Trivialization.symmL_apply (R := ℝ) e hqe w]]
        exact hA _ _ _ hXq hYq hZq
      have kF : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun _ : M ↦ (1 / 2 : ℝ)) p :=
        contMDiffAt_const
      have hscalar := (kF.smul
        ((hR p ⟨hp, hep⟩).contMDiffAt
          ((hU.inter e.open_baseSet).mem_nhds ⟨hp, hep⟩))).congr_of_eventuallyEq heq
      simpa only [ContinuousLinearMap.comp_apply] using hscalar
    have hBv := g8i.clm_apply hQv
    have heq : ∀ᶠ q in 𝓝 p,
        (ContinuousLinearMap.inverse (G q)) ((G q).comp (B q) v) = B q v := by
      filter_upwards [e.open_baseSet.mem_nhds hep] with q hq
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        congrArg (fun L : (Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)) ↦ L (B q v))
          (ContinuousLinearMap.IsInvertible.inverse_comp_self (apS q hq))
    exact hBv.congr_of_eventuallyEq (Filter.EventuallyEq.symm heq)
  have ajC := (contMDiffAt_hom_bundle (fun q ↦
    (TotalSpace.mk' ((Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n))) q (A Y q) :
      TotalSpace ((Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n))) (fun x ↦ Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x)))).mpr
        ⟨contMDiffAt_id, hB⟩
  exact ajC.contMDiffWithinAt
end PoincareMT.bY.Local
end
section
open scoped BigOperators
namespace PoincareMT.bY.Local
theorem ikb
    {I B : Type*} [Fintype I] [Fintype B]
    (c : I → B → ℝ) (x : B → ℝ) :
    (∑ i, (∑ b, c i b * x b) ^ 2) ≤
      (∑ i, ∑ b, (c i b) ^ 2) * (∑ b, (x b) ^ 2) := by
  calc
    (∑ i, (∑ b, c i b * x b) ^ 2) ≤
        ∑ i, (∑ b, (c i b) ^ 2) * (∑ b, (x b) ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [mul_comm] using
        (Finset.sum_mul_sq_le_sq_mul_sq
          (s := Finset.univ) (f := fun b => c i b) (g := fun b => x b))
    _ = (∑ i, ∑ b, (c i b) ^ 2) * (∑ b, (x b) ^ 2) := by
      rw [← Finset.sum_mul]
theorem ikc
    {I B : Type*} [Fintype I] [Fintype B]
    (c : I → B → ℝ) (a : I → ℝ) (x : B → ℝ)
    {ε C : ℝ} (hε : 0 < ε)
    (hc : (∑ i, ∑ b, (c i b) ^ 2) ≤ C)
    (hC : 0 ≤ C) :
    (∑ i, 2 * a i * (∑ b, c i b * x b)) ≤
      ε * (∑ b, (x b) ^ 2) + (C / ε) * (∑ i, (a i) ^ 2) := by
  let A₂ : ℝ := ∑ i, (a i) ^ 2
  let X₂ : ℝ := ∑ b, (x b) ^ 2
  let P : ℝ := ∑ i, a i * (∑ b, c i b * x b)
  have hA : 0 ≤ A₂ := by
    dsimp [A₂]
    positivity
  have hX : 0 ≤ X₂ := by
    dsimp [X₂]
    positivity
  have mD : P ^ 2 ≤ A₂ * (∑ i, (∑ b, c i b * x b) ^ 2) := by
    simpa only [mul_comm] using
      (Finset.sum_mul_sq_le_sq_mul_sq
        (s := Finset.univ) (f := fun i => a i)
        (g := fun i => ∑ b, c i b * x b))
  have hcoeff : (∑ i, (∑ b, c i b * x b) ^ 2) ≤ C * X₂ := by
    exact (ikb c x).trans
      (mul_le_mul_of_nonneg_right hc hX)
  have hP : 2 * P ≤ ε * X₂ + (C / ε) * A₂ := by
    by_cases hX0 : X₂ = 0
    · have hsum : ∑ i, (∑ b, c i b * x b) ^ 2 = 0 := by
        have hcoeff0 := hcoeff
        simp [hX0] at hcoeff0
        exact le_antisymm hcoeff0 (by positivity)
      have hP0 : P = 0 := by
        have hzero : ∀ i, (∑ b, c i b * x b) = 0 := by
          intro i
          have hi := (Finset.sum_eq_zero_iff_of_nonneg
            (s := Finset.univ)
            (fun k _ => sq_nonneg (∑ b, c k b * x b))).mp hsum
          exact sq_eq_zero_iff.mp (hi i (Finset.mem_univ i))
        simp [P, hzero]
      simp [hX0, hP0]
      exact mul_nonneg (div_nonneg hC (le_of_lt hε)) hA
    · have cBf : 0 < X₂ := lt_of_le_of_ne hX (Ne.symm hX0)
      have fdk : 2 * P ≤ ε * X₂ + P ^ 2 / (ε * X₂) := by
        have aek := sq_nonneg (ε * X₂ - P)
        field_simp
        nlinarith
      have hquot : P ^ 2 / (ε * X₂) ≤ (C / ε) * A₂ := by
        apply (div_le_iff₀ (mul_pos hε cBf)).mpr
        calc
          P ^ 2 ≤ A₂ * (∑ i, (∑ b, c i b * x b) ^ 2) := mD
          _ ≤ A₂ * (C * X₂) :=
            mul_le_mul_of_nonneg_left hcoeff hA
          _ = (C / ε) * A₂ * (ε * X₂) := by field_simp
      exact fdk.trans (by nlinarith [hquot])
  simpa [A₂, X₂, P, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hP
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle MeasureTheory Set
universe u v w
namespace PoincareMT.bY.Local
theorem vNr
    {n d : ℕ} {M : Type u} [Qc M] [T2Space M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {F : Type v} [Qd F] [Qh ℝ F]
    {E : M → Type w} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [Qc (TotalSpace F E)] [∀ x, Qc (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    (q : F ≃L[ℝ] Qa ℝ (Fin d))
    (s : Finset M) (K L : M → Set (Qa ℝ (Fin n)))
    (φ : M → Qa ℝ (Fin n) → ℝ)
    (hK : ∀ c ∈ s, Qr (K c))
    (hKt : ∀ c ∈ s, K c ⊆ (chartAt (Qa ℝ (Fin n)) c).target)
    (hL : ∀ c ∈ s, Qr (L c))
    (hLt : ∀ c ∈ s, L c ⊆ (chartAt (Qa ℝ (Fin n)) c).target)
    (hφ : ∀ c ∈ s, Qu (φ c))
    (hφc : ∀ c ∈ s, Qt (φ c))
    (hφt : ∀ c ∈ s, tsupport (φ c) ⊆
      (chartAt (Qa ℝ (Fin n)) c).target)
    (hD4 : ∀ c ∈ s, EqOn (φ c) (fun _ => 1) (L c))
    (hbase : ∀ c ∈ s, (chartAt (Qa ℝ (Fin n)) c).source ⊆
      (trivializationAt F E c).baseSet)
    (hcover : ∀ a ∈ s, ∀ x ∈
      (chartAt (Qa ℝ (Fin n)) a).symm '' K a,
      ∃ b ∈ s, x ∈ (chartAt (Qa ℝ (Fin n)) b).symm '' L b) :
    letI : Qq (Qa ℝ (Fin n)) := borel _
    letI : Qv (Qa ℝ (Fin n)) := ⟨rfl⟩
    let c := chartAt (Qa ℝ (Fin n))
    let e := trivializationAt F E
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : (x : M) → E x,
      Qu (fun x => TotalSpace.mk' F x (v x)) → ∀ a ∈ s,
      (∫ z in K a, ∑ i, (q ((e a) (TotalSpace.mk' F
        ((c a).symm z) (v ((c a).symm z)))).2 i) ^ 2) ≤
        C * (∑ b ∈ s, ∫ z, φ b z ^ 2 *
          ∑ i, (q ((e b) (TotalSpace.mk' F
            ((c b).symm z) (v ((c b).symm z)))).2 i) ^ 2) := by
  let : Qq (Qa ℝ (Fin n)) := borel _
  let : Qv (Qa ℝ (Fin n)) := ⟨rfl⟩
  classical
  let c (a : M) := chartAt (Qa ℝ (Fin n)) a
  let e (a : M) := trivializationAt F E a
  let X (a : M) : Set M := (c a).symm '' K a
  let Y (b : M) : Set M := (c b).symm '' L b
  let W (a b : M) : Set M := X a ∩ Y b
  let Q (a b : M) : Set (Qa ℝ (Fin n)) := c b '' W a b
  let Z (a b : M) : Set (Qa ℝ (Fin n)) := c a '' W a b
  let T (a b : M) := (c b).symm.trans (c a)
  have hXs (a : M) (ha : a ∈ s) : X a ⊆ (c a).source := by
    rintro x ⟨z, hz, rfl⟩
    exact (c a).map_target (hKt a ha hz)
  have hYs (b : M) (hb : b ∈ s) : Y b ⊆ (c b).source := by
    rintro x ⟨z, hz, rfl⟩
    exact (c b).map_target (hLt b hb hz)
  have hWc (a b : M) (ha : a ∈ s) (hb : b ∈ s) : Qr (W a b) :=
    ((hK a ha).image_of_continuousOn ((c a).continuousOn_symm.mono (hKt a ha))).inter
      ((hL b hb).image_of_continuousOn ((c b).continuousOn_symm.mono (hLt b hb)))
  have hQc (a b : M) (ha : a ∈ s) (hb : b ∈ s) : Qr (Q a b) :=
    (hWc a b ha hb).image_of_continuousOn
      ((c b).continuousOn.mono (fun _ hx => hYs b hb hx.2))
  have hZc (a b : M) (ha : a ∈ s) (hb : b ∈ s) : Qr (Z a b) :=
    (hWc a b ha hb).image_of_continuousOn
      ((c a).continuousOn.mono (fun _ hx => hXs a ha hx.1))
  have hQL (a b : M) (hb : b ∈ s) : Q a b ⊆ L b := by
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨y, hy, heq⟩ := hx.2
    rw [← heq, (c b).right_inv (hLt b hb hy)]
    exact hy
  have hZK (a b : M) (ha : a ∈ s) : Z a b ⊆ K a := by
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨y, hy, heq⟩ := hx.1
    rw [← heq, (c a).right_inv (hKt a ha hy)]
    exact hy
  have hT (a b : M) : Qo ℝ 1 (T a b) (T a b).source := by
    change Qo ℝ 1 (c a ∘ (c b).symm) (T a b).source
    have h := (contDiffOn_ext_coord_change (I := 𝓡 n) a b).of_le
      (show (1 : ℕ∞ω) ≤ ∞ by simp)
    simpa only [ext_coord_change_source, extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, image_id,
      Function.id_comp, Function.comp_id] using h
  have hQT (a b : M) (ha : a ∈ s) (hb : b ∈ s) : Q a b ⊆ (T a b).source := by
    rintro z ⟨x, hx, rfl⟩
    change c b x ∈ (c b).target ∧ (c b).symm (c b x) ∈ (c a).source
    refine ⟨(c b).map_source (hYs b hb hx.2), ?_⟩
    rw [(c b).left_inv (hYs b hb hx.2)]
    exact hXs a ha hx.1
  have hTZ (a b : M) (hb : b ∈ s) : T a b '' Q a b = Z a b := by
    ext z
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      change c a x = c a ((c b).symm (c b x))
      rw [(c b).left_inv (hYs b hb hx.2)]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨c b x, ⟨x, hx, rfl⟩, ?_⟩
      change c a ((c b).symm (c b x)) = c a x
      rw [(c b).left_inv (hYs b hb hx.2)]
  have hpair (a b : M) : ∃ J : ℝ, 0 ≤ J ∧ ∀ (_ha : a ∈ s) (_hb : b ∈ s),
      ∀ g : Qa ℝ (Fin n) → ℝ,
      Qi g (Z a b) → (∀ y ∈ Z a b, 0 ≤ g y) →
      (∫ y in Z a b, g y) ≤ J * (∫ x in Q a b, g (T a b x)) := by
    by_cases ha : a ∈ s
    · by_cases hb : b ∈ s
      · obtain ⟨J, hJ, hcomp⟩ := jGN
          (T a b).open_source (hT a b) (T a b).injOn (hQc a b ha hb) (hQT a b ha hb)
        rw [hTZ a b hb] at hcomp
        exact ⟨J, hJ, fun _ _ => hcomp⟩
      · exact ⟨0, le_rfl, fun _ hb' => (hb hb').elim⟩
    · exact ⟨0, le_rfl, fun ha' => (ha ha').elim⟩
  choose J hJ0 hJ using hpair
  let A : ℝ := ‖(q : F →L[ℝ] Qa ℝ (Fin d))‖ ^ 2
  let B : ℝ := ‖(q.symm : Qa ℝ (Fin d) →L[ℝ] F)‖ ^ 2
  have hA : 0 ≤ A := sq_nonneg _
  have hB : 0 ≤ B := sq_nonneg _
  have hq (u : F) : ‖q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 := by
    calc
      ‖q u‖ ^ 2 ≤ (‖(q : F →L[ℝ] Qa ℝ (Fin d))‖ * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (q.toContinuousLinearMap.le_opNorm u) 2
      _ = A * ‖u‖ ^ 2 := mul_pow _ _ _
  have hqi (u : F) : ‖u‖ ^ 2 ≤ B * ‖q u‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (q.symm.toContinuousLinearMap.le_opNorm (q u)) 2
    simpa only [ContinuousLinearEquiv.coe_coe, q.symm_apply_apply, mul_pow] using h
  have d5h (a b : M) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (_ha : a ∈ s) (_hb : b ∈ s),
      ∀ x ∈ W a b, ∀ v : E x,
      ‖q ((e a) (TotalSpace.mk' F x v)).2‖ ^ 2 ≤
        D * ‖q ((e b) (TotalSpace.mk' F x v)).2‖ ^ 2 := by
    by_cases ha : a ∈ s
    · by_cases hb : b ∈ s
      · obtain ⟨D, hD0, hD⟩ := vNs
          (F := F) (E := E) a b (hWc a b ha hb)
          (fun x hx => hbase a ha (hXs a ha hx.1))
          (fun x hx => hbase b hb (hYs b hb hx.2))
        refine ⟨A * B * D, mul_nonneg (mul_nonneg hA hB) hD0, ?_⟩
        intro _ _ x hx v
        calc
          ‖q ((e a) (TotalSpace.mk' F x v)).2‖ ^ 2 ≤
              A * ‖((e a) (TotalSpace.mk' F x v)).2‖ ^ 2 := hq _
          _ ≤ A * (D * ‖((e b) (TotalSpace.mk' F x v)).2‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hD x hx v) hA
          _ ≤ A * (D * (B * ‖q ((e b) (TotalSpace.mk' F x v)).2‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hqi _) hD0) hA
          _ = (A * B * D) * ‖q ((e b) (TotalSpace.mk' F x v)).2‖ ^ 2 := by ring
      · exact ⟨0, le_rfl, fun _ hb' => (hb hb').elim⟩
    · exact ⟨0, le_rfl, fun ha' => (ha ha').elim⟩
  choose D hD0 hD using d5h
  let C : ℝ := ∑ a ∈ s, ∑ b ∈ s, J a b * D a b
  have jGO (a b : M) : 0 ≤ J a b * D a b := mul_nonneg (hJ0 a b) (hD0 a b)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => jGO a b))
  have hDC (a b : M) (ha : a ∈ s) (hb : b ∈ s) : J a b * D a b ≤ C :=
    (Finset.single_le_sum (fun j _ => jGO a j) hb).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => jGO i j)) ha)
  refine ⟨C, hC, ?_⟩
  intro v hv a ha
  let g (b : M) (z : Qa ℝ (Fin n)) : ℝ :=
    ‖q ((e b) (TotalSpace.mk' F ((c b).symm z) (v ((c b).symm z)))).2‖ ^ 2
  let H (b : M) (z : Qa ℝ (Fin n)) : ℝ := φ b z ^ 2 * g b z
  let energy (b : M) : ℝ := ∫ z, H b z
  have hg (b : M) (hb : b ∈ s) : Qi (g b) (c b).target := by
    have he : Qi
        (fun z => (e b) (TotalSpace.mk' F ((c b).symm z) (v ((c b).symm z))))
        (c b).target :=
      (e b).continuousOn.comp (hv.comp_continuousOn (c b).continuousOn_symm)
        (fun z hz => (e b).mem_source.mpr (hbase b hb ((c b).map_target hz)))
    exact (q.continuous.comp_continuousOn he.snd).norm.pow 2
  have hg0 (b : M) (z : Qa ℝ (Fin n)) : 0 ≤ g b z := sq_nonneg _
  have hH0 (b : M) (z : Qa ℝ (Fin n)) : 0 ≤ H b z :=
    mul_nonneg (sq_nonneg _) (hg0 b z)
  have hHi (b : M) (hb : b ∈ s) : Integrable (H b) := by
    have hsupport : tsupport (H b) ⊆ tsupport (φ b) := by
      apply closure_mono
      intro z hz
      by_contra hzφ
      apply hz
      change φ b z ^ 2 * g b z = 0
      rw [Function.notMem_support.mp hzφ, zero_pow (by decide : 2 ≠ 0), zero_mul]
    have hHc : Qu (H b) :=
      (((hφ b hb).continuousOn.pow 2).mul (hg b hb)).continuous_of_tsupport_subset
        (c b).open_target (hsupport.trans (hφt b hb))
    have cZe : Qt (H b) :=
      (hφc b hb).of_isClosed_subset (isClosed_tsupport _) hsupport
    exact hHc.integrable_of_hasCompactSupport cZe
  have hE0 (b : M) : 0 ≤ energy b := integral_nonneg (hH0 b)
  have hZi (b : M) (hb : b ∈ s) : IntegrableOn (g a) (Z a b) :=
    ContinuousOn.integrableOn_compact (hZc a b ha hb)
      ((hg a ha).mono ((hZK a b ha).trans (hKt a ha)))
  have hKi : IntegrableOn (g a) (K a) :=
    ContinuousOn.integrableOn_compact (hK a ha) ((hg a ha).mono (hKt a ha))
  have vNt (z : Qa ℝ (Fin n)) (hz : z ∈ K a) :
      ∃ b ∈ s, z ∈ Z a b := by
    obtain ⟨b, hb, hxb⟩ := hcover a ha ((c a).symm z) ⟨z, hz, rfl⟩
    exact ⟨b, hb, (c a).symm z, ⟨⟨z, hz, rfl⟩, hxb⟩, (c a).right_inv (hKt a ha hz)⟩
  have vNu : (∫ z in K a, g a z) ≤ ∑ b ∈ s, ∫ z in Z a b, g a z := by
    have hpoint : ∀ z, (K a).indicator (g a) z ≤ ∑ b ∈ s, (Z a b).indicator (g a) z := by
      intro z
      have hnonneg (b : M) : 0 ≤ (Z a b).indicator (g a) z := by
        by_cases hz : z ∈ Z a b
        · simpa only [indicator_of_mem hz] using hg0 a z
        · rw [indicator_of_notMem hz]
      by_cases hz : z ∈ K a
      · obtain ⟨b, hb, hzb⟩ := vNt z hz
        rw [indicator_of_mem hz]
        have h := Finset.single_le_sum (fun b _ => hnonneg b) hb
        simpa only [indicator_of_mem hzb] using h
      · rw [indicator_of_notMem hz]
        exact Finset.sum_nonneg (fun b _ => hnonneg b)
    have hiZ (b : M) (hb : b ∈ s) : Integrable ((Z a b).indicator (g a)) :=
      (hZi b hb).integrable_indicator (hZc a b ha hb).isClosed.measurableSet
    calc
      (∫ z in K a, g a z) = ∫ z, (K a).indicator (g a) z :=
        (integral_indicator (hK a ha).isClosed.measurableSet).symm
      _ ≤ ∫ z, ∑ b ∈ s, (Z a b).indicator (g a) z :=
        integral_mono (hKi.integrable_indicator (hK a ha).isClosed.measurableSet)
          (integrable_finsetSum s hiZ) hpoint
      _ = ∑ b ∈ s, ∫ z in Z a b, g a z := by
        rw [integral_finsetSum s hiZ]
        apply Finset.sum_congr rfl
        intro b hb
        exact integral_indicator (hZc a b ha hb).isClosed.measurableSet
  have acM (b : M) (hb : b ∈ s) :
      (∫ z in Z a b, g a z) ≤ (J a b * D a b) * energy b := by
    have hpoint : ∀ z ∈ Q a b, g a (T a b z) ≤ D a b * H b z := by
      rintro z ⟨x, hx, rfl⟩
      have hxb := hYs b hb hx.2
      have hxa := hXs a ha hx.1
      have hone := hD4 b hb (hQL a b hb ⟨x, hx, rfl⟩)
      change ‖q ((e a) (TotalSpace.mk' F
          ((c a).symm (c a ((c b).symm (c b x))))
          (v ((c a).symm (c a ((c b).symm (c b x))))))).2‖ ^ 2 ≤
        D a b * (φ b (c b x) ^ 2 *
          ‖q ((e b) (TotalSpace.mk' F ((c b).symm (c b x))
            (v ((c b).symm (c b x))))).2‖ ^ 2)
      rw [(c b).left_inv hxb, (c a).left_inv hxa, hone, one_pow, one_mul]
      exact hD a b ha hb x hx (v x)
    have hcomp : Qi (fun z => g a (T a b z)) (Q a b) :=
      ((hg a ha).mono ((hZK a b ha).trans (hKt a ha))).comp
        ((hT a b).continuousOn.mono (hQT a b ha hb)) (fun z hz => by
          rw [← hTZ a b hb]
          exact mem_image_of_mem _ hz)
    have lyw : IntegrableOn (fun z => g a (T a b z)) (Q a b) :=
      ContinuousOn.integrableOn_compact (hQc a b ha hb) hcomp
    calc
      (∫ z in Z a b, g a z) ≤ J a b * (∫ z in Q a b, g a (T a b z)) :=
        hJ a b ha hb (g a) ((hg a ha).mono ((hZK a b ha).trans (hKt a ha)))
          (fun z _ => hg0 a z)
      _ ≤ J a b * (∫ z in Q a b, D a b * H b z) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on lyw ((hHi b hb).integrableOn.const_mul _)
            (hQc a b ha hb).isClosed.measurableSet hpoint) (hJ0 a b)
      _ = (J a b * D a b) * (∫ z in Q a b, H b z) := by
        rw [integral_const_mul, mul_assoc]
      _ ≤ (J a b * D a b) * energy b := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral (hHi b hb) (Filter.Eventually.of_forall (hH0 b))) (jGO a b)
  have akj : (∫ z in K a, g a z) ≤ C * ∑ b ∈ s, energy b := by
    calc
      (∫ z in K a, g a z) ≤ ∑ b ∈ s, ∫ z in Z a b, g a z := vNu
      _ ≤ ∑ b ∈ s, (J a b * D a b) * energy b := Finset.sum_le_sum acM
      _ ≤ ∑ b ∈ s, C * energy b := Finset.sum_le_sum (fun b hb =>
        mul_le_mul_of_nonneg_right (hDC a b ha hb) (hE0 b))
      _ = C * ∑ b ∈ s, energy b := (Finset.mul_sum s (fun b => energy b) C).symm
  simpa only [g, H, energy, EuclideanSpace.real_norm_sq_eq] using akj
end PoincareMT.bY.Local
end
section
open scoped ContDiff Topology
open Set
universe u
namespace PoincareMT.bY.Local
theorem vNB
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [CompactSpace M] :
    ∃ (s : Finset M) (r R : M → ℝ)
      (φ : M → Qa ℝ (Fin n) → ℝ),
      (∀ c ∈ s,
        0 < r c ∧ r c < R c ∧
        Metric.closedBall (chartAt (Qa ℝ (Fin n)) c c) (R c) ⊆
          (chartAt (Qa ℝ (Fin n)) c).target ∧
        Qw ℝ ∞ (φ c) ∧ Qt (φ c) ∧
        (∀ z, φ c z ∈ Icc (0 : ℝ) 1) ∧
        EqOn (φ c) (fun _ => 1)
          (Metric.closedBall (chartAt (Qa ℝ (Fin n)) c c) (r c)) ∧
        tsupport (φ c) ⊆
          Metric.closedBall (chartAt (Qa ℝ (Fin n)) c c) (R c) ∧
        Qr ((chartAt (Qa ℝ (Fin n)) c).symm '' tsupport (φ c)) ∧
        (chartAt (Qa ℝ (Fin n)) c).symm '' tsupport (φ c) ⊆
          (chartAt (Qa ℝ (Fin n)) c).source) ∧
      ∀ x : M, ∃ c ∈ s,
        x ∈ (chartAt (Qa ℝ (Fin n)) c).source ∧
        chartAt (Qa ℝ (Fin n)) c x ∈
          Metric.ball (chartAt (Qa ℝ (Fin n)) c c) (r c) := by
  classical
  choose ε hε hεV using fun c : M =>
    Metric.mem_nhds_iff.mp (chart_target_mem_nhds (Qa ℝ (Fin n)) c)
  have hr (c : M) : 0 < ε c / 4 := div_pos (hε c) (by norm_num)
  have hrR (c : M) : ε c / 4 < ε c / 2 := by linarith [hε c]
  choose φ hφ hφc vNC hD4 fiO using fun c : M =>
    vNz
      (chartAt (Qa ℝ (Fin n)) c c) (hr c) (hrR c)
  let U : M → Set M := fun c =>
    (chartAt (Qa ℝ (Fin n)) c).source ∩
      (chartAt (Qa ℝ (Fin n)) c) ⁻¹'
        Metric.ball (chartAt (Qa ℝ (Fin n)) c c) (ε c / 4)
  have hUo (c : M) : IsOpen (U c) :=
    (chartAt (Qa ℝ (Fin n)) c).continuousOn.isOpen_inter_preimage
      (chartAt (Qa ℝ (Fin n)) c).open_source Metric.isOpen_ball
  have hUcover : (univ : Set M) ⊆ ⋃ c, U c := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_chart_source _ x, Metric.mem_ball_self (hr x)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo hUcover
  refine ⟨s, (fun c => ε c / 4), (fun c => ε c / 2), φ, ?_, ?_⟩
  · intro c _
    have o9 : Metric.closedBall (chartAt (Qa ℝ (Fin n)) c c)
        (ε c / 2) ⊆ (chartAt (Qa ℝ (Fin n)) c).target :=
      (Metric.closedBall_subset_ball (by linarith [hε c])).trans (hεV c)
    have htarget := (fiO c).trans o9
    refine ⟨hr c, hrR c, o9, hφ c, hφc c, vNC c, hD4 c, fiO c, ?_, ?_⟩
    · exact (hφc c).image_of_continuousOn
        ((chartAt (Qa ℝ (Fin n)) c).continuousOn_symm.mono htarget)
    · rintro _ ⟨z, hz, rfl⟩
      exact (chartAt (Qa ℝ (Fin n)) c).map_target (htarget hz)
  · intro x
    obtain ⟨c, hc⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨hcs, hx⟩ := mem_iUnion.mp hc
    exact ⟨c, hcs, hx⟩
end PoincareMT.bY.Local
end
section
open scoped ContDiff Topology BigOperators
open MeasureTheory Set
namespace PoincareMT.bY.Local
theorem lyC
    {n : ℕ} {V : Set (Qa ℝ (Fin n))} (hV : IsOpen V)
    {φ : Qa ℝ (Fin n) → ℝ}
    (hφ : Qw ℝ 1 φ) (hφc : Qt φ)
    (hφV : tsupport φ ⊆ V) :
    letI : Qq (Qa ℝ (Fin n)) := borel _
    letI : Qv (Qa ℝ (Fin n)) := ⟨rfl⟩
    ∃ A : ℝ, 0 ≤ A ∧ ∀ epsilon : ℝ, 0 < epsilon →
      ∀ f : Qa ℝ (Fin n) → ℝ,
      Qo ℝ 1 f V →
      ∀ U : Qa ℝ (Fin n) → Fin n → ℝ,
      (∀ i, Qo ℝ 1 (fun x => U x i) V) →
      (∫ x, φ x ^ 2 * f x *
        ∑ i, fderiv ℝ (fun y => U y i) x (EuclideanSpace.single i 1)) ≤
        epsilon * (∫ x, φ x ^ 2 *
          ∑ i, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2) +
        A * (∫ x in tsupport φ, f x ^ 2) +
        (1 + 1 / (4 * epsilon)) * (∫ x, φ x ^ 2 * ∑ i, (U x i) ^ 2) := by
  let : Qq (Qa ℝ (Fin n)) := borel _
  let : Qv (Qa ℝ (Fin n)) := ⟨rfl⟩
  classical
  let e (i : Fin n) : Qa ℝ (Fin n) := EuclideanSpace.single i 1
  let d (i : Fin n) (x : Qa ℝ (Fin n)) : ℝ := fderiv ℝ φ x (e i)
  let S (x : Qa ℝ (Fin n)) : ℝ := ∑ i, d i x ^ 2
  have hd (i : Fin n) : Qu (d i) :=
    (hφ.continuous_fderiv (by decide)).clm_apply continuous_const
  have hS : Qu S := continuous_finsetSum _ (fun i _ => (hd i).pow 2)
  obtain ⟨b, hb⟩ := hφc.exists_bound_of_continuousOn hS.continuousOn
  let A : ℝ := max b 0
  have hbound : ∀ x ∈ tsupport φ, S x ≤ A := by
    intro x hx
    exact (le_abs_self (S x)).trans ((hb x hx).trans (le_max_left b 0))
  refine ⟨A, le_max_right b 0, ?_⟩
  intro epsilon hepsilon f hf U hU
  let p (i : Fin n) (x : Qa ℝ (Fin n)) : ℝ := fderiv ℝ f x (e i)
  have hp (i : Fin n) : Qi (p i) V :=
    (hf.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const
  have amm : ∀ Q : Qa ℝ (Fin n) → ℝ, Qi Q V →
      (∀ x ∉ tsupport φ, Q x = 0) → Integrable Q := by
    intro Q hQ hzero
    have hQc : Qt Q := by
      apply hφc.mono'
      intro x hx
      by_contra hxφ
      exact hx (hzero x hxφ)
    have dSs : Qu Q := by
      apply continuous_iff_continuousAt.mpr
      intro x
      by_cases hx : x ∈ V
      · exact hQ.continuousAt (hV.mem_nhds hx)
      · have hxφ : x ∈ (tsupport φ)ᶜ := fun h => hx (hφV h)
        apply continuousAt_const.congr_of_eventuallyEq
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxφ] with y hy
        exact hzero y hy
    exact dSs.integrable_of_hasCompactSupport hQc
  let L (i : Fin n) (x : Qa ℝ (Fin n)) : ℝ :=
    φ x ^ 2 * f x * fderiv ℝ (fun y => U y i) x (e i)
  let R (i : Fin n) (x : Qa ℝ (Fin n)) : ℝ :=
    (φ x ^ 2 * p i x + 2 * φ x * d i x * f x) * U x i
  let G (x : Qa ℝ (Fin n)) : ℝ := φ x ^ 2 * ∑ i, p i x ^ 2
  let H (x : Qa ℝ (Fin n)) : ℝ := φ x ^ 2 * ∑ i, (U x i) ^ 2
  have hLi (i : Fin n) : Integrable (L i) := amm _
    (((hφ.continuous.continuousOn.pow 2).mul hf.continuousOn).mul
      (((hU i).continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const))
    (fun x hx => by simp [L, image_eq_zero_of_notMem_tsupport hx])
  have hRi (i : Fin n) : Integrable (R i) := amm _
    ((((hφ.continuous.continuousOn.pow 2).mul (hp i)).add
      (((continuousOn_const.mul hφ.continuous.continuousOn).mul
        (hd i).continuousOn).mul hf.continuousOn)).mul (hU i).continuousOn)
    (fun x hx => by simp [R, image_eq_zero_of_notMem_tsupport hx])
  have hGi : Integrable G := amm _
    ((hφ.continuous.continuousOn.pow 2).mul
      (continuousOn_finsetSum _ (fun i _ => (hp i).pow 2)))
    (fun x hx => by simp [G, image_eq_zero_of_notMem_tsupport hx])
  have hHi : Integrable H := amm _
    ((hφ.continuous.continuousOn.pow 2).mul
      (continuousOn_finsetSum _ (fun i _ => (hU i).continuousOn.pow 2)))
    (fun x hx => by simp [H, image_eq_zero_of_notMem_tsupport hx])
  have hKi : Integrable ((tsupport φ).indicator (fun x => f x ^ 2)) :=
    (ContinuousOn.integrableOn_compact hφc
      ((hf.continuousOn.pow 2).mono hφV)).integrable_indicator (isClosed_tsupport φ).measurableSet
  have b96 (i : Fin n) : (∫ x, L i x) = -(∫ x, R i x) :=
    jGR hV hf (hU i) hφ hφc hφV (e i)
  have hsum : (∫ x, ∑ i, L i x) = -(∫ x, ∑ i, R i x) := by
    rw [integral_finsetSum _ (fun i _ => hLi i), integral_finsetSum _ (fun i _ => hRi i)]
    simp only [b96, Finset.sum_neg_distrib]
  have aRM (u v : ℝ) : -u * v ≤ epsilon * u ^ 2 + (1 / (4 * epsilon)) * v ^ 2 := by
    apply (mul_le_mul_iff_left₀ (show 0 < 4 * epsilon by positivity)).mp
    field_simp
    nlinarith [sq_nonneg (2 * epsilon * u + v)]
  have hpoint : ∀ x, -(∑ i, R i x) ≤ epsilon * G x +
      A * (tsupport φ).indicator (fun y => f y ^ 2) x +
      (1 + 1 / (4 * epsilon)) * H x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hterm (i : Fin n) : -R i x ≤ epsilon * (φ x * p i x) ^ 2 +
          (f x * d i x) ^ 2 + (1 + 1 / (4 * epsilon)) * (φ x * U x i) ^ 2 := by
        have fO := aRM (φ x * p i x) (φ x * U x i)
        have kJ := sq_nonneg (f x * d i x + φ x * U x i)
        dsimp only [R]
        nlinarith only [fO, kJ]
      have ajC : -(∑ i, R i x) ≤ epsilon * G x + f x ^ 2 * S x +
          (1 + 1 / (4 * epsilon)) * H x := by
        calc
          -(∑ i, R i x) = ∑ i, -R i x := by rw [Finset.sum_neg_distrib]
          _ ≤ ∑ i, (epsilon * (φ x * p i x) ^ 2 + (f x * d i x) ^ 2 +
              (1 + 1 / (4 * epsilon)) * (φ x * U x i) ^ 2) :=
            Finset.sum_le_sum (fun i _ => hterm i)
          _ = _ := by
            simp only [G, H, S, mul_pow, Finset.sum_add_distrib, Finset.mul_sum]
      have awd := mul_le_mul_of_nonneg_left (hbound x hx) (sq_nonneg (f x))
      rw [indicator_of_mem hx]
      nlinarith only [ajC, awd]
    · simp [R, G, H, indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  change (∫ x, φ x ^ 2 * f x * ∑ i, fderiv ℝ (fun y => U y i) x (e i)) ≤
    epsilon * (∫ x, G x) + A * (∫ x in tsupport φ, f x ^ 2) +
      (1 + 1 / (4 * epsilon)) * (∫ x, H x)
  have hleft : (∫ x, φ x ^ 2 * f x * ∑ i, fderiv ℝ (fun y => U y i) x (e i)) =
      ∫ x, ∑ i, L i x := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [L, Finset.mul_sum]
  rw [hleft, hsum, ← integral_neg]
  calc
    (∫ x, -(∑ i, R i x)) ≤ ∫ x, epsilon * G x +
        A * (tsupport φ).indicator (fun y => f y ^ 2) x + (1 + 1 / (4 * epsilon)) * H x :=
      integral_mono (integrable_finsetSum _ (fun i _ => hRi i)).neg
        (((hGi.const_mul _).add (hKi.const_mul _)).add (hHi.const_mul _)) hpoint
    _ = _ := by
      have dmg : Integrable (fun x => epsilon * G x +
          A * (tsupport φ).indicator (fun y => f y ^ 2) x) :=
        (hGi.const_mul _).add (hKi.const_mul _)
      rw [integral_add dmg (hHi.const_mul _),
        integral_add (hGi.const_mul _) (hKi.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_indicator (isClosed_tsupport φ).measurableSet]
end PoincareMT.bY.Local
end
section
open scoped ContDiff Topology BigOperators
open MeasureTheory Set
universe u
namespace PoincareMT.bY.Local
theorem vND
    {n : ℕ} {X : Type u} [Qc X]
    {K : Set X} (hK : Qr K)
    {V : Set (Qa ℝ (Fin n))} (hV : IsOpen V)
    {a : X → Qa ℝ (Fin n) → Fin n → Fin n → ℝ}
    (hac : ∀ i j, Qi
      (fun p : X × Qa ℝ (Fin n) => a p.1 p.2 i j) (K ×ˢ V))
    (ha : ∀ t ∈ K, ∀ i j, Qo ℝ 1 (fun x => a t x i j) V)
    {φ : Qa ℝ (Fin n) → ℝ}
    (hφ : Qw ℝ 1 φ) (hφc : Qt φ)
    (hφV : tsupport φ ⊆ V) {lambda : ℝ} (aaY : 0 < lambda)
    (eRe : ∀ t ∈ K, ∀ x ∈ tsupport φ, ∀ z : Fin n → ℝ,
      lambda * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, a t x i j * z i * z j) :
    letI : Qq (Qa ℝ (Fin n)) := borel _
    letI : Qv (Qa ℝ (Fin n)) := ⟨rfl⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ f : Qa ℝ (Fin n) → ℝ,
      Qo ℝ 2 f V →
      (∫ x, φ x ^ 2 * f x *
        ∑ i, fderiv ℝ
          (fun y => ∑ j, a t y i j * fderiv ℝ f y (EuclideanSpace.single j 1))
          x (EuclideanSpace.single i 1)) ≤
        -(lambda / 2) * (∫ x, φ x ^ 2 *
          ∑ i, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2) +
        C * (∫ x in tsupport φ, f x ^ 2) := by
  let : Qq (Qa ℝ (Fin n)) := borel _
  let : Qv (Qa ℝ (Fin n)) := ⟨rfl⟩
  classical
  let e (i : Fin n) : Qa ℝ (Fin n) := EuclideanSpace.single i 1
  let B (j : Fin n) (p : X × Qa ℝ (Fin n)) : ℝ :=
    ∑ i, fderiv ℝ φ p.2 (e i) * a p.1 p.2 i j
  let S (p : X × Qa ℝ (Fin n)) : ℝ := ∑ j, B j p ^ 2
  have hφd (i : Fin n) : Qu (fun x => fderiv ℝ φ x (e i)) :=
    (hφ.continuous_fderiv (by decide)).clm_apply continuous_const
  have hB (j : Fin n) : Qi (B j) (K ×ˢ V) :=
    continuousOn_finsetSum _ (fun i _ =>
      ((hφd i).continuousOn.comp continuousOn_snd (fun p hp => hp.2)).mul (hac i j))
  have hS : Qi S (K ×ˢ V) :=
    continuousOn_finsetSum _ (fun j _ => (hB j).pow 2)
  obtain ⟨b, hb⟩ := (hK.prod hφc).exists_bound_of_continuousOn
    (hS.mono (Set.prod_mono subset_rfl hφV))
  have hbound : ∀ t ∈ K, ∀ x ∈ tsupport φ, S (t, x) ≤ max b 0 := by
    intro t ht x hx
    exact (le_abs_self (S (t, x))).trans
      ((hb (t, x) ⟨ht, hx⟩).trans (le_max_left b 0))
  let C : ℝ := (2 / lambda) * max b 0
  have hC : 0 ≤ C := mul_nonneg (div_nonneg (by norm_num) aaY.le) (le_max_right b 0)
  refine ⟨C, hC, ?_⟩
  intro t ht f hf
  let p (i : Fin n) (x : Qa ℝ (Fin n)) : ℝ := fderiv ℝ f x (e i)
  let q (i : Fin n) (x : Qa ℝ (Fin n)) : ℝ := ∑ j, a t x i j * p j x
  have hp (i : Fin n) : Qo ℝ 1 (p i) V :=
    (hf.fderiv_of_isOpen hV (by norm_num)).clm_apply contDiffOn_const
  have hq (i : Fin n) : Qo ℝ 1 (q i) V :=
    ContDiffOn.sum (fun j _ => (ha t ht i j).mul (hp j))
  have hf1 : ContDiffOn ℝ 1 f V := hf.of_le (by norm_num)
  have amm : ∀ Q : Qa ℝ (Fin n) → ℝ, Qi Q V →
      (∀ x ∉ tsupport φ, Q x = 0) → Integrable Q := by
    intro Q hQ hzero
    have hQc : Qt Q := by
      apply hφc.mono'
      intro x hx
      by_contra hxφ
      exact hx (hzero x hxφ)
    have dSs : Qu Q := by
      apply continuous_iff_continuousAt.mpr
      intro x
      by_cases hx : x ∈ V
      · exact hQ.continuousAt (hV.mem_nhds hx)
      · have hxφ : x ∈ (tsupport φ)ᶜ := fun h => hx (hφV h)
        apply continuousAt_const.congr_of_eventuallyEq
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
      φ x ^ 2 * (∑ i, ∑ j, a t x i j * p i x * p j x) +
        2 * φ x * f x * (∑ j, B j (t, x) * p j x) := by
    have mD : (∑ i, ∑ j, fderiv ℝ φ x (e i) * a t x i j * p j x) =
        ∑ j, B j (t, x) * p j x := by
      rw [Finset.sum_comm]
      simp only [B, Finset.sum_mul]
    calc
      (∑ i, R i x) = ∑ i, ∑ j,
          (φ x ^ 2 * (a t x i j * p i x * p j x) +
            2 * φ x * f x * (fderiv ℝ φ x (e i) * a t x i j * p j x)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [R, q]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = φ x ^ 2 * (∑ i, ∑ j, a t x i j * p i x * p j x) +
          2 * φ x * f x * (∑ i, ∑ j, fderiv ℝ φ x (e i) * a t x i j * p j x) := by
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
    · have hell := mul_le_mul_of_nonneg_left (eRe t ht x hx (fun i => p i x)) (sq_nonneg (φ x))
      have yJ : -2 * φ x * f x * (∑ j, B j (t, x) * p j x) ≤
          lambda / 2 * G x + (2 / lambda) * f x ^ 2 * S (t, x) := by
        calc
          -2 * φ x * f x * (∑ j, B j (t, x) * p j x) =
              ∑ j, -2 * (φ x * p j x) * (f x * B j (t, x)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ ≤ ∑ j, (lambda / 2 * (φ x * p j x) ^ 2 +
              (2 / lambda) * (f x * B j (t, x)) ^ 2) :=
            Finset.sum_le_sum (fun j _ => aRM (φ x * p j x) (f x * B j (t, x)))
          _ = _ := by
            dsimp only [G, S]
            simp only [mul_pow, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro j _
            ring
      have awd : (2 / lambda) * f x ^ 2 * S (t, x) ≤ C * f x ^ 2 := by
        have h := mul_le_mul_of_nonneg_left (hbound t ht x hx)
          (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) aaY.le) (sq_nonneg (f x)))
        dsimp only [C]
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
        integral_const_mul, integral_const_mul, integral_indicator (isClosed_tsupport φ).measurableSet]
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1200000
open scoped Manifold ContDiff Bundle BigOperators
open Matrix
noncomputable section
universe u
namespace PoincareMT.anS
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
def aq6 (g : RiemannianMetric n M)
    (F : Fin n → (x : M) → Qb (𝓡 n) x) (x : M) :
    boS (n := n) where
  value i j := g.inner x (F i x) (F j x)
  first a i j :=
    mvfderiv (𝓡 n) (fun y => g.inner y (F i y) (F j y)) x (F a x)
  second a b i j :=
    mvfderiv (𝓡 n)
      (fun y => mvfderiv (𝓡 n)
        (fun z => g.inner z (F i z) (F j z)) y (F b y)) x (F a x)
theorem v5y (g : RiemannianMetric n M)
    (F : Fin n → (x : M) → Qb (𝓡 n) x)
    (x : M) (a i j : Fin n) :
    (aq6 g F x).first a i j =
      (aq6 g F x).first a j i := by
  exact congrArg (fun f : M → ℝ => mvfderiv (𝓡 n) f x (F a x))
    (funext fun y => g.symm y (F i y) (F j y))
theorem euQ (g : RiemannianMetric n M)
    (F : Fin n → (x : M) → Qb (𝓡 n) x)
    (x : M) (b : Module.Basis (Fin n) ℝ (Qb (𝓡 n) x))
    (hF : ∀ i, F i x = b i) :
    (aq6 g F x).value.PosDef := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have acN : (aq6 g F x).value = Matrix.gram ℝ b := by
    ext i j
    change g.inner x (F i x) (F j x) = g.inner x (b i) (b j)
    rw [hF i, hF j]
  rw [acN]
  exact Matrix.posDef_gram_of_linearIndependent b.linearIndependent
theorem lA9
    {g : RiemannianMetric n M} (D : aO g)
    (F : Fin n → (x : M) → Qb (𝓡 n) x)
    {x : M} (b : Module.Basis (Fin n) ℝ (Qb (𝓡 n) x))
    (hF : ∀ a, F a x = b a)
    (l7 : ∀ a, Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% (F a)) x)
    (a3X : ∀ a c, VectorField.mlieBracket (𝓡 n) (F a) (F c) x = 0)
    (k i j : Fin n) :
    b.repr (D.connection (F j) x (F i x)) k =
      bI8 (aq6 g F x) k i j := by
  classical
  let G := (aq6 g F x).value
  let V := D.connection (F j) x (F i x)
  let A : Fin n → ℝ := fun r => b.repr V r
  let P : Fin n → ℝ := fun l =>
    (aq6 g F x).first i l j +
      (aq6 g F x).first j l i -
      (aq6 g F x).first l i j
  have hpair (l : Fin n) :
      g.inner x V (F l x) = ∑ r, G l r * A r := by
    calc
      g.inner x V (F l x) =
          g.inner x (∑ r, b.repr V r • b r) (b l) := by
        rw [b.sum_repr V, hF l]
      _ = ∑ r, G l r * A r := by
        simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro r _
        dsimp [G, A, aq6]
        rw [hF l, hF r, g.symm x (b r) (b l)]
        ring
  have euG (l : Fin n) : 2 * g.inner x V (F l x) = P l := by
    have h := D.eRv (F i) (F j) (F l)
      (l7 i) (l7 j) (l7 l)
    rw [a3X i j, a3X i l, a3X j l] at h
    simp only [map_zero, ContinuousLinearMap.zero_apply, add_zero, sub_zero] at h
    change 2 * g.inner x V (F l x) =
      (aq6 g F x).first i j l +
        (aq6 g F x).first j l i -
        (aq6 g F x).first l i j at h
    rw [v5y g F x i j l] at h
    exact h
  have a7E : G *ᵥ A = fun l => (1 / 2 : ℝ) * P l := by
    funext l
    change (∑ r, G l r * A r) = (1 / 2 : ℝ) * P l
    rw [← hpair l]
    linarith only [euG l]
  have hpos : G.PosDef := euQ g F x b hF
  have yQ : G⁻¹ *ᵥ (G *ᵥ A) = A := by
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr (ne_of_gt hpos.det_pos)),
      Matrix.one_mulVec]
  change A k = bI8 (aq6 g F x) k i j
  calc
    A k = (G⁻¹ *ᵥ (G *ᵥ A)) k := (congrFun yQ k).symm
    _ = (∑ l, G⁻¹ k l * ((1 / 2 : ℝ) * P l)) := by
      rw [a7E]
      rfl
    _ = bI8 (aq6 g F x) k i j := by
      change (∑ l, G⁻¹ k l * ((1 / 2 : ℝ) * P l)) =
        (1 / 2 : ℝ) * ∑ l, G⁻¹ k l * P l
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
end PoincareMT.anS
end
end
section
open Set Metric Manifold
open ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
namespace PoincareMT.o4z
theorem vRs
    {E : Type*} [Qd E] [Qh ℝ E] [Jd E]
    {f : E → E} {x₀ : E} (hf : Ql ℝ 1 f x₀)
    {s : Set E} (hs : s ∈ 𝓝 x₀) :
    ∃ r > 0, ∃ ε > 0, ∃ α : E × ℝ → E,
      (∀ x ∈ ball x₀ r, α (x, 0) = x) ∧
      (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (-ε) ε,
        Qk (fun u => α (x, u)) (f (α (x, t))) t ∧ α (x, t) ∈ s) ∧
      Qi α (ball x₀ r ×ˢ Ioo (-ε) ε) := by
  obtain ⟨δ, hδ, a, r₀, L, K, hr₀, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨α, hα, hcont⟩ :=
    (hPL 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hzero : α (x₀, 0) = x₀ := (hα x₀ (mem_closedBall_self hr₀.le)).1
  have hdomain : closedBall x₀ (r₀ : ℝ) ×ˢ Icc (0 - δ) (0 + δ) ∈
      𝓝 (x₀, (0 : ℝ)) :=
    prod_mem_nhds (closedBall_mem_nhds _ hr₀) (Icc_mem_nhds (by linarith) (by linarith))
  have hs' : α ⁻¹' s ∈ 𝓝 (x₀, (0 : ℝ)) :=
    (hcont.continuousAt hdomain).preimage_mem_nhds (hzero.symm ▸ hs)
  obtain ⟨ρ, hρ, cQ⟩ := Metric.mem_nhds_iff.mp
    (show α ⁻¹' s ∩ (closedBall x₀ (r₀ : ℝ) ×ˢ Icc (0 - δ) (0 + δ)) ∈
      𝓝 (x₀, (0 : ℝ)) from Filter.inter_mem hs' hdomain)
  let ε := min ρ δ
  have hε : 0 < ε := lt_min hρ hδ
  have hmem {x : E} (hx : x ∈ ball x₀ ρ) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
      (x, t) ∈ α ⁻¹' s ∩ (closedBall x₀ (r₀ : ℝ) ×ˢ Icc (0 - δ) (0 + δ)) := by
    apply cQ
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨Metric.mem_ball.mp hx, ?_⟩
    rw [Real.dist_eq]
    have ht' : |(x, t).2 - (x₀, (0 : ℝ)).2| < ε := by
      simpa using (abs_lt.mpr ht)
    exact lt_of_lt_of_le ht' (min_le_left _ _)
  refine ⟨ρ, hρ, ε, hε, α, ?_, ?_, ?_⟩
  · intro x hx
    exact (hα x (hmem hx ⟨neg_lt_zero.mpr hε, hε⟩).2.1).1
  · intro x hx t ht
    have hm := hmem hx ht
    have htδ : t ∈ Ioo (0 - δ) (0 + δ) := by
      constructor
      · linarith [ht.1, min_le_right ρ δ]
      · linarith [ht.2, min_le_right ρ δ]
    refine ⟨((hα x hm.2.1).2 t hm.2.2).hasDerivAt (Icc_mem_nhds htδ.1 htδ.2), hm.1⟩
  · exact hcont.mono (fun xt hxt => (hmem hxt.1 hxt.2).2)
variable {n : ℕ} {M : Type*}
  [Qc M] [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local notation "I" => 𝓡 n
local notation "E" => EuclideanSpace ℝ (Fin n)
end PoincareMT.o4z
end
end
section
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
universe u v
namespace PoincareMT.bg2
section vSv
variable {X : Type v} [Qq X] {μ : Measure X}
theorem k4u (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  calc
    ‖f‖ ^ 2 = inner ℝ f f := (real_inner_self_eq_norm_sq f).symm
    _ = ∫ x, inner ℝ (f x) (f x) ∂μ := L2.inner_def f f
    _ = _ := by simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
end vSv
variable {n : ℕ} {M : Type u} [Qc M] [Qq M] [Qv M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem dyM (e : Qn M E) {A : Set E}
    (hA : MeasurableSet A) (hAt : A ⊆ e.target) {μ : Measure M} {c : ℝ}
    (hc : 0 < c) (hdom : ENNReal.ofReal c • (volume.restrict A).map e.symm ≤ μ)
    {f : M → ℝ} (hf : MemLp f 2 μ) : MemLp (f ∘ e.symm) 2 (volume.restrict A) :=
  MemLp.ae_eq (gBe e hA hAt hc hdom hf)
    (Lp.memLp (dCV e hA hAt hc hdom (hf.toLp f)))
theorem o4U (e : Qn M E) {A : Set E}
    (hA : MeasurableSet A) (hAt : A ⊆ e.target) {μ : Measure M} {c : ℝ}
    (hc : 0 < c) (hdom : ENNReal.ofReal c • (volume.restrict A).map e.symm ≤ μ)
    {f : M → ℝ} (hf : MemLp f 2 μ) :
    (∫ z in A, f (e.symm z) ^ 2) ≤
      ‖(dCV e hA hAt hc hdom : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (volume.restrict A))‖ ^ 2 *
        ‖hf.toLp f‖ ^ 2 := by
  let L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (volume.restrict A) := dCV e hA hAt hc hdom
  calc
    _ = ∫ z in A, L (hf.toLp f) z ^ 2 := by
      apply integral_congr_ae
      filter_upwards [gBe e hA hAt hc hdom hf] with z hz
      exact congrArg (fun t : ℝ => t ^ 2) hz.symm
    _ = ‖L (hf.toLp f)‖ ^ 2 := (k4u _).symm
    _ ≤ (‖L‖ * ‖hf.toLp f‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (L.le_opNorm _)
    _ = _ := mul_pow _ _ _
end PoincareMT.bg2
end
end
section
open scoped Manifold ContDiff Bundle
noncomputable section
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u}
  [Qc M] [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem vSA
    (g : ℝ → RiemannianMetric n M)
    (Φ : ℝ → Diffeomorph (𝓡 n) (𝓡 n) M M ∞)
    (hsmooth : ∀ s : ℝ,
      Qz (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun y : M => Bundle.TotalSpace.mk'
          (E →L[ℝ] E →L[ℝ] ℝ) y
          (cgQ (g s) (Φ s) y)))
    {J : Set ℝ} {t : ℝ} {x : M}
    {u v : Qb (𝓡 n) x}
    {L : (ℝ × ℝ) →L[ℝ] ℝ}
    (hF : HasFDerivWithinAt
      (fun q : ℝ × ℝ =>
        (g q.1).inner (Φ q.2 x)
          (mfderiv (𝓡 n) (𝓡 n) (Φ q.2) x u)
          (mfderiv (𝓡 n) (𝓡 n) (Φ q.2) x v))
      L (J ×ˢ J) (t, t)) :
    HasDerivWithinAt
      (fun s : ℝ =>
        (aOU (g s) (Φ s) (hsmooth s)).inner x u v)
      (L (1, 1)) J t := by
  let diag : ℝ → ℝ × ℝ := fun s => (s, s)
  have hdiag : HasDerivWithinAt diag (1, 1) J t := by
    simpa only [diag, id_eq] using
      (hasDerivWithinAt_id t J).prodMk (hasDerivWithinAt_id t J)
  have hmaps : Set.MapsTo diag J (J ×ˢ J) := by
    intro s hs
    exact ⟨hs, hs⟩
  have hF' : HasFDerivWithinAt
      (fun q : ℝ × ℝ =>
        (g q.1).inner (Φ q.2 x)
          (mfderiv (𝓡 n) (𝓡 n) (Φ q.2) x u)
          (mfderiv (𝓡 n) (𝓡 n) (Φ q.2) x v))
      L (J ×ˢ J) (diag t) := by
    simpa [diag] using hF
  have hcomp := HasFDerivWithinAt.comp_hasDerivWithinAt t hF' hdiag hmaps
  apply hcomp.congr
  · intro s hs
    rw [eRu]
    rfl
  · rw [eRu]
    rfl
end PoincareMT
end
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aO
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
def afl (g : RiemannianMetric 3 M) (x : M)
    (u v : Qb (𝓡 3) x) : Prop :=
  g.inner x u u = 1 ∧ g.inner x v v = 1 ∧ g.inner x u v = 0
noncomputable def a1j (D : aO g) (x : M) : ℝ :=
  sInf {k : ℝ | ∃ u v : Qb (𝓡 3) x,
    afl g x u v ∧ k = D.jW x u v u v}
noncomputable def agn (D : aO g) (x : M) : ℝ :=
  max (-D.a1j x) 0
end PoincareMT.aO
end
section
set_option autoImplicit true
namespace Poincare.aPh
open Set
private theorem qa5
    {a b : ℝ} (hab : a ≤ b) {f c : ℝ → ℝ}
    (hf : Qi f (Icc a b)) (hc : Qi c (Icc a b))
    (hd : ∀ t ∈ Ioo a b, Qk f (c t * f t) t)
    (ha : 0 ≤ f a) : ∀ t ∈ Icc a b, 0 ≤ f t := by
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc
  let K := c u + 1
  let g : ℝ → ℝ := fun t => Real.exp (-K * t) * f t
  have hgc : Qi g (Icc a b) := by
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf
  have hga : 0 ≤ g a := mul_nonneg (Real.exp_pos _).le ha
  have hg := Poincare.jZK hab hgc hga (by
    intro t ht hneg
    have hft : f t < 0 := by
      by_contra hn
      exact (not_lt_of_ge (mul_nonneg (Real.exp_pos _).le (le_of_not_gt hn))) hneg
    have hct : c t - K < 0 := by
      have : c t ≤ c u := hmax (Ioo_subset_Icc_self ht)
      dsimp [K]
      linarith
    refine ⟨Real.exp (-K * t) * ((c t - K) * f t), ?_,
      mul_pos (Real.exp_pos _) (mul_pos_of_neg_of_neg hct hft)⟩
    convert! ((((hasDerivAt_id t).const_mul (-K)).exp).mul (hd t ht)) using 1
    simp only [id_eq]
    ring)
  intro t ht
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp (hg t ht)
theorem jZL
    {a b : ℝ} (hab : a ≤ b) {lam mu nu : ℝ → ℝ}
    (aq3 : Qi lam (Icc a b))
    (hmu : Qi mu (Icc a b))
    (hnu : Qi nu (Icc a b))
    (dVz : ∀ t ∈ Ioo a b,
      Qk lam (2 * (lam t ^ 2 + mu t * nu t)) t)
    (dVA : ∀ t ∈ Ioo a b,
      Qk mu (2 * (mu t ^ 2 + lam t * nu t)) t)
    (drl : ∀ t ∈ Ioo a b,
      Qk nu (2 * (nu t ^ 2 + lam t * mu t)) t)
    (oC : mu a ≤ lam a ∧ nu a ≤ mu a) :
    ∀ t ∈ Icc a b, mu t ≤ lam t ∧ nu t ≤ mu t := by
  have fO := qa5 hab (aq3.sub hmu)
    (continuousOn_const.mul ((aq3.add hmu).sub hnu))
    (c := fun t => 2 * (lam t + mu t - nu t))
    (by
      intro t ht
      convert! (dVz t ht).sub (dVA t ht) using 1
      simp only [Pi.sub_apply]
      ring)
    (sub_nonneg.mpr oC.1)
  have kJ := qa5 hab (hmu.sub hnu)
    (continuousOn_const.mul ((hmu.add hnu).sub aq3))
    (c := fun t => 2 * (mu t + nu t - lam t))
    (by
      intro t ht
      convert! (dVA t ht).sub (drl t ht) using 1
      simp only [Pi.sub_apply]
      ring)
    (sub_nonneg.mpr oC.2)
  exact fun t ht => ⟨sub_nonneg.mp (fO t ht), sub_nonneg.mp (kJ t ht)⟩
theorem yVs {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    b2C s ⊆ b2C t := by
  intro p hp
  have htt : 0 < 1 + t := by linarith
  have hss : 0 < 1 + s := by linarith
  have hden : 1 + t ≤ 1 + s := by linarith
  have j8 : cutoff s ≤ cutoff t :=
    div_le_div_of_nonneg_left j1w.le htt hden
  refine ⟨?_, ?_⟩
  · have hh : -3 / (1 + t) ≤ -3 / (1 + s) := by
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) htt hden
      simpa only [neg_div] using neg_le_neg hdiv
    exact hh.trans hp.1
  · intro hx
    have hpos : 0 ≤ p.2 := (ed3 ht).le.trans hx
    have hlog := Real.log_le_log htt hden
    have hbar : bhM t p.2 ≤ bhM s p.2 := by
      unfold bhM
      exact mul_le_mul_of_nonneg_left (by linarith) hpos
    exact hbar.trans (hp.2 (j8.trans hx))
theorem yUp
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {lam mu nu : ℝ → ℝ}
    (aq3 : Qi lam (Icc a b))
    (hmu : Qi mu (Icc a b))
    (hnu : Qi nu (Icc a b))
    (dVz : ∀ t ∈ Ioo a b,
      Qk lam (2 * (lam t ^ 2 + mu t * nu t)) t)
    (dVA : ∀ t ∈ Ioo a b,
      Qk mu (2 * (mu t ^ 2 + lam t * nu t)) t)
    (drl : ∀ t ∈ Ioo a b,
      Qk nu (2 * (nu t ^ 2 + lam t * mu t)) t)
    (horder : mu a ≤ lam a ∧ nu a ≤ mu a)
    (oC : (lam a + mu a + nu a, max (-nu a) 0) ∈ b2C a) :
    ∀ t ∈ Icc a b,
      (lam t + mu t + nu t, max (-nu t) 0) ∈ b2C t := by
  let B : ℝ := a + 2 * (b - a)
  let τ : ℝ → ℝ := fun s => a + (s - a) / 2
  have hab' : a ≤ B := by dsimp [B]; linarith
  have hτa : τ a = a := by dsimp [τ]; ring
  have j1E : MapsTo τ (Icc a B) (Icc a b) := by
    intro s hs
    dsimp [τ, B] at *
    constructor <;> linarith [hs.1, hs.2]
  have mhE : MapsTo τ (Ioo a B) (Ioo a b) := by
    intro s hs
    dsimp [τ, B] at *
    constructor <;> linarith [hs.1, hs.2]
  have hτc : Continuous τ := by fun_prop
  have hτd : ∀ s : ℝ, Qk τ (1 / 2) s := by
    intro s
    simpa [τ] using (((hasDerivAt_id s).sub_const a).div_const 2).const_add a
  have hord := jZL hab aq3 hmu hnu dVz dVA drl horder
  have abK := yUU ha hab'
    (aq3.comp hτc.continuousOn j1E)
    (hmu.comp hτc.continuousOn j1E)
    (hnu.comp hτc.continuousOn j1E)
    (fun s hs => hord (τ s) (j1E hs))
    (by
      intro s hs
      convert! (dVz (τ s) (mhE hs)).comp s (hτd s) using 1
      simp only [Function.comp_apply]
      ring)
    (by
      intro s hs
      convert! (dVA (τ s) (mhE hs)).comp s (hτd s) using 1
      simp only [Function.comp_apply]
      ring)
    (by
      intro s hs
      convert! (drl (τ s) (mhE hs)).comp s (hτd s) using 1
      simp only [Function.comp_apply]
      ring)
    (by simpa only [Function.comp_apply, hτa] using oC)
  intro t ht
  have hst : a + 2 * (t - a) ∈ Icc a B := by
    dsimp [B]
    constructor <;> linarith [ht.1, ht.2]
  have wL : τ (a + 2 * (t - a)) = t := by dsimp [τ]; ring
  have hmem := abK (a + 2 * (t - a)) hst
  simp only [Function.comp_apply, wL] at hmem
  exact yVs (ha.trans ht.1) (by linarith [ht.1]) hmem
end Poincare.aPh
end
section
open scoped Manifold ContDiff Bundle
open Set Topology
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem ljs [CompactSpace M] :
    ∃ (s : Finset M) (K : M → Set M),
      (∀ c, Qr (K c)) ∧
      (∀ c, K c ⊆ (trivializationAt (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) c).baseSet) ∧
      (Set.univ : Set M) = ⋃ c ∈ s, K c := by
  classical
  letI : Jg M := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let e := fun c : M ↦ trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n) : M → Type _) c
  have hlocal (c : M) : ∃ K : Set M,
      Qr K ∧ c ∈ interior K ∧ K ⊆ (e c).baseSet :=
    exists_compact_subset (e c).open_baseSet (FiberBundle.mem_baseSet_trivializationAt' c)
  choose K hK hmem hsub using hlocal
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun c ↦ interior (K c))
    (fun _ ↦ isOpen_interior)
    (show (univ : Set M) ⊆ ⋃ c, interior (K c) from
      fun c _ ↦ mem_iUnion.mpr ⟨c, hmem c⟩)
  refine ⟨s, K, hK, hsub, subset_antisymm ?_ (subset_univ _)⟩
  intro y hy
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp (hs hy)
  exact mem_iUnion₂.mpr ⟨c, hc, interior_subset hyc⟩
end PoincareMT.aaH
end
section
set_option maxSynthPendingDepth 3
open scoped ContDiff Topology
namespace PoincareMT.xT
variable {E V : Type*} [Qd E] [Qh ℝ E]
  [Qd V] [Qh ℝ V]
set_option backward.isDefEq.respectTransparency false in
theorem y6P (f : E × ℝ → V) (U : Set (E × ℝ))
    (hU : IsOpen U) (hf : Qo ℝ ∞ f U)
    (aO7 : ∀ x, (x, (0 : ℝ)) ∈ U) (q : V) (hzero : ∀ x, f (x, 0) = q)
    (L : E →L[ℝ] V) (nQ : ∀ x, Qk (fun t ↦ f (x, t)) (L x) 0)
    (K : Set E) (hK : Qr K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ s, 0 ≤ s → s < δ →
      (x, s) ∈ U ∧ ‖fderiv ℝ (fun y ↦ f (y, s)) x - s • L‖ ≤ ε * s := by
  let B : E × ℝ → E →L[ℝ] V := fun z ↦ fderiv ℝ (fun y ↦ f (y, z.2)) z.1
  let C : E × ℝ → E →L[ℝ] V := fun z ↦ deriv (fun t ↦ B (z.1, t)) z.2
  have hB : Qo ℝ ∞ B U := qgd f U hU hf
  have hC : Qo ℝ ∞ C U := y8P B U hU hB
  have aQp (x : E) : B (x, 0) = 0 := y8Q f q hzero x
  have bWl (x : E) : C (x, 0) = L :=
    (y8R f U hU hf aO7 L nQ x).deriv
  let W := U ∩ C ⁻¹' Metric.ball L ε
  have hW : IsOpen W := hC.continuousOn.isOpen_inter_preimage hU Metric.isOpen_ball
  have hKW : K ×ˢ {(0 : ℝ)} ⊆ W := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have ht0 : t = 0 := ht
    subst t
    refine ⟨aO7 x, ?_⟩
    simpa only [Set.mem_preimage, bWl, Metric.mem_ball, dist_self] using hε
  obtain ⟨N, V0, _, hV0, hKN, aNU, hNV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hW hKW
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp
    (hV0.mem_nhds (aNU (Set.mem_singleton 0)))
  have iJ (x : E) (hx : x ∈ K) (r : ℝ) (hr : 0 ≤ r) (hrδ : r < δ) :
      (x, r) ∈ W := by
    apply hNV
    refine ⟨hKN hx, hδV ?_⟩
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hr] using hrδ
  refine ⟨δ, hδ, ?_⟩
  intro x hx s hs hsδ
  refine ⟨(iJ x hx s hs hsδ).1, ?_⟩
  let H : ℝ → E →L[ℝ] V := fun r ↦ B (x, r) - r • L
  have hD (r : ℝ) (hr : r ∈ Set.Icc 0 s) : Qk H (C (x, r) - L) r := by
    have hb : Qy ℝ (fun t ↦ B (x, t)) r :=
      ((hB.contDiffAt (hU.mem_nhds (iJ x hx r hr.1 (hr.2.trans_lt hsδ)).1)).comp r
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    convert! hb.hasDerivAt.sub ((hasDerivAt_id r).smul_const L) using 1 <;>
      simp only [H, C, Pi.sub_apply, id_eq, one_smul]
  have hbound (r : ℝ) (hr : r ∈ Set.Ico 0 s) : ‖C (x, r) - L‖ ≤ ε := by
    have h := (iJ x hx r hr.1 (hr.2.trans hsδ)).2
    exact (show ‖C (x, r) - L‖ < ε by
      simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using h).le
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r hr ↦ (hD r hr).hasDerivWithinAt) hbound s ⟨hs, le_rfl⟩
  simpa only [H, aQp, zero_smul, sub_self, sub_zero] using hm
end PoincareMT.xT
end
section
open scoped ContDiff Topology
open Filter
namespace PoincareMT.xT
theorem c1v
    {A E V : Type*} [Qd A] [Qh ℝ A]
    [Qd E] [Qh ℝ E]
    [Qd V] [Qh ℝ V]
    (G : A → E →L[ℝ] E →L[ℝ] V) (z : A) (hG : Qy ℝ G z)
    (hsym : ∀ᶠ q in 𝓝 z, ∀ v w, G q v w = G q w v) (d : A) (v w : E) :
    fderiv ℝ G z d v w = fderiv ℝ G z d w v := by
  have fO := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).clm_apply
    (hasFDerivAt_const w z)
  have kJ := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const w z)).clm_apply
    (hasFDerivAt_const v z)
  have heq : (fun q ↦ G q v w) =ᶠ[𝓝 z] (fun q ↦ G q w v) := hsym.mono fun _ h ↦ h v w
  have h := (fO.congr_of_eventuallyEq heq.symm).unique kJ
  simpa using congrArg (fun L : A →L[ℝ] V ↦ L d) h
variable {E : Type*} [Qd E] [Qs ℝ E]
  [FiniteDimensional ℝ E]
theorem fQv (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (hG : Qy ℝ G z)
    (hsym : ∀ᶠ q in 𝓝 z, ∀ v w, G q v w = G q w v) (v w : E) :
    a9u G z v w = a9u G z w v := by
  have hc : deL G z v w = deL G z w v := by
    ext u
    simp only [iFt,
      c1v G z hG hsym (0, u) v w]
    ring
  exact congrArg (G z).inverse hc
theorem qe4 (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (hG : Qy ℝ G z)
    (hsym : ∀ᶠ q in 𝓝 z, ∀ v w, G q v w = G q w v)
    (hpos : ∀ v : E, v ≠ 0 → 0 < G z v v) (u v w : E) :
    fderiv ℝ G z (0, u) v w =
      G z (a9u G z u v) w + G z v (a9u G z u w) := by
  have hpoint := hsym.self_of_nhds
  rw [hpoint v (a9u G z u w),
    fQg G z hpos u v w,
    fQg G z hpos u w v,
    c1v G z hG hsym (0, u) w v]
  ring
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped ContDiff Topology
open Filter
namespace PoincareMT.xT
variable {E : Type*} [Qd E] [Qs ℝ E]
  [FiniteDimensional ℝ E]
set_option backward.isDefEq.respectTransparency false in
theorem jFW
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set (ℝ × E))
    (hU : IsOpen U) (hG : Qo ℝ ∞ G U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < G z v v)
    (s : ℝ) (y : E) (hz : (s, y) ∈ U) (v w u : E) :
    let C := a36 G
    let H : E → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ fderiv ℝ G (s, x) (1, 0)
    G (s, y) (fderiv ℝ C (s, y) (1, 0) v w) u =
      (1 / 2 : ℝ) * (fderiv ℝ H y v w u + fderiv ℝ H y w v u - fderiv ℝ H y u v w) -
        H y (C (s, y) v w) u := by
  let C := a36 G
  let H : E → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ fderiv ℝ G (s, x) (1, 0)
  have hGa := hG.contDiffAt (hU.mem_nhds hz)
  have hCa : Ql ℝ ∞ C (s, y) :=
    (dCx G U hU hG hpos).contDiffAt
    (hU.mem_nhds hz)
  have hGt : Qk (fun r ↦ G (r, y)) (fderiv ℝ G (s, y) (1, 0)) s :=
    (hGa.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
  have ojn := (hCa.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
  have hCt : Qk (C ∘ fun r : ℝ ↦ (r, y))
      (fderiv ℝ C (s, y) (1, 0)) s := ojn
  have y6T := (hCt.clm_apply (hasDerivAt_const s v)).clm_apply (hasDerivAt_const s w)
  have y6U : Qk (fun r ↦ C (r, y) v w)
      (fderiv ℝ C (s, y) (1, 0) v w) s := by
    simpa only [Function.comp_def, map_zero, add_zero, zero_apply] using y6T
  have hleft : Qk (fun r ↦ G (r, y) (C (r, y) v w) u)
      (G (s, y) (fderiv ℝ C (s, y) (1, 0) v w) u + H y (C (s, y) v w) u) s := by
    simpa [H, add_comm] using (hGt.clm_apply y6U).clm_apply (hasDerivAt_const s u)
  have fO : Qk (fun r ↦ fderiv ℝ G (r, y) (0, v) w u)
      (fderiv ℝ H y v w u) s := by
    simpa only [map_zero, add_zero] using
      ((j29 G s y v hGa).clm_apply
        (hasDerivAt_const s w)).clm_apply (hasDerivAt_const s u)
  have kJ : Qk (fun r ↦ fderiv ℝ G (r, y) (0, w) v u)
      (fderiv ℝ H y w v u) s := by
    simpa only [map_zero, add_zero] using
      ((j29 G s y w hGa).clm_apply
        (hasDerivAt_const s v)).clm_apply (hasDerivAt_const s u)
  have apq : Qk (fun r ↦ fderiv ℝ G (r, y) (0, u) v w)
      (fderiv ℝ H y u v w) s := by
    simpa only [map_zero, add_zero] using
      ((j29 G s y u hGa).clm_apply
        (hasDerivAt_const s v)).clm_apply (hasDerivAt_const s w)
  have hright := ((fO.add kJ).sub apq).const_mul (1 / 2 : ℝ)
  have heq : (fun r ↦ G (r, y) (C (r, y) v w) u) =ᶠ[𝓝 s]
      (fun r ↦ (1 / 2 : ℝ) * (fderiv ℝ G (r, y) (0, v) w u +
        fderiv ℝ G (r, y) (0, w) v u - fderiv ℝ G (r, y) (0, u) v w)) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hz)] with r hr
    exact fQg G (r, y) (hpos (r, y) hr) v w u
  have h := (hleft.congr_of_eventuallyEq heq.symm).unique hright
  linarith
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology
open scoped intervalIntegral ContDiff
namespace PoincareMT.aaE.aun
theorem qcj {a b : ℝ} (hab : a < b)
    (d : ℝ → ℝ) (hd : Qw ℝ ∞ d) (hds : tsupport d ⊆ Ioo a b)
    (b9S : (∫ s in a..b, d s) = 0) :
    ∃ f : ℝ → ℝ, Qw ℝ ∞ f ∧ Qt f ∧
      tsupport f ⊆ Ioo a b ∧ deriv f = d := by
  obtain ⟨f, hf, hfa, hfb, hfd⟩ := j2f hab 0 0 d hd
  have hderiv (s : ℝ) : Qk f (d s) s := by
    simpa only [b9S, sub_zero, smul_zero, add_zero] using hfd s
  have hleft {s : ℝ} (hs : s ≤ a) : f s = 0 :=
    (j2d hd.continuous hderiv hds hs).trans hfa
  have hright {s : ℝ} (hs : b ≤ s) : f s = 0 :=
    (j2e hd.continuous hderiv hds hs).trans hfb
  have hsupp : Function.support f ⊆ Icc a b := by
    intro s hs
    constructor
    · by_contra h
      exact hs (hleft (le_of_not_ge h))
    · by_contra h
      exact hs (hright (le_of_not_ge h))
  have eHV : tsupport f ⊆ Icc a b := closure_minimal hsupp isClosed_Icc
  have hnot (t : ℝ) (ht : t ∉ tsupport d) (hft : f t = 0) : t ∉ tsupport f := by
    have hg : f =ᶠ[𝓝 t] fun _ ↦ 0 := by
      simpa only [hft] using gMn hderiv ht
    intro ht'
    have hfreq := mem_closure_iff_frequently.mp ht'
    obtain ⟨s, hs, hzero⟩ := (hfreq.and_eventually hg).exists
    exact hs hzero
  have ha : a ∉ tsupport f := hnot a
    (fun h ↦ (lt_irrefl a) (hds h).1) hfa
  have hb : b ∉ tsupport f := hnot b
    (fun h ↦ (lt_irrefl b) (hds h).2) hfb
  refine ⟨f, hf, isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) eHV, ?_, ?_⟩
  · intro s hs
    exact ⟨lt_of_le_of_ne (eHV hs).1 (fun h ↦ ha (h ▸ hs)),
      lt_of_le_of_ne (eHV hs).2 (fun h ↦ hb (h ▸ hs))⟩
  · funext s
    exact (hderiv s).deriv
theorem qck {a b : ℝ}
    {Q φ : ℝ → ℝ} (hQ : Qx Q volume a b)
    (hφ : Qw ℝ ∞ φ) (hφa : φ a = 0) (hφb : φ b = 0) :
    (∫ s in a..b, deriv φ s * (∫ r in a..s, Q r)) =
      -(∫ s in a..b, φ s * Q s) := by
  have hH := hQ.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have zbZ : AbsolutelyContinuousOnInterval φ a b :=
    (hφ.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  have aqU := hH.integral_mul_deriv_eq_deriv_mul zbZ
  have heq : (∫ s in a..b, deriv (fun t ↦ ∫ r in a..t, Q r) s * φ s) =
      ∫ s in a..b, Q s * φ s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hQ.ae_hasDerivAt_integral] with s hs hmem
    rw [(hs (uIoc_subset_uIcc hmem) a left_mem_uIcc).deriv]
  rw [heq, hφa, hφb] at aqU
  simpa only [mul_zero, zero_mul, sub_self, zero_sub, mul_comm] using aqU
variable {E : Type*} [Qd E] [Qh ℝ E] [Jd E]
theorem jvU {a b : ℝ} (hab : a < b)
    (R : ℝ → E) (hR : Qx R volume a b)
    (aaj : ∀ φ : ℝ → ℝ, Qw ℝ ∞ φ → Qt φ →
      tsupport φ ⊆ Ioo a b → (∫ s in a..b, deriv φ s • R s) = 0) :
    ∃ c : E, ∀ᵐ s ∂volume.restrict (Icc a b), R s = c := by
  obtain ⟨β, hβ, hβc, hβs, iEI⟩ := j2c hab
  let c : E := ∫ s in a..b, β s • R s
  have af3 (ψ : ℝ → ℝ) (hψ : Qw ℝ ∞ ψ) (hψc : Qt ψ)
      (hψs : tsupport ψ ⊆ Ioo a b) :
      (∫ s in a..b, ψ s • (R s - c)) = 0 := by
    let z : ℝ := ∫ s in a..b, ψ s
    let d : ℝ → ℝ := fun s ↦ ψ s - z * β s
    have hd : Qw ℝ ∞ d := hψ.sub (contDiff_const.mul hβ)
    have hds : tsupport d ⊆ Ioo a b :=
      (tsupport_sub ψ (fun s ↦ z * β s)).trans
        (union_subset hψs (tsupport_mul_subset_right.trans hβs))
    have b9S : (∫ s in a..b, d s) = 0 := by
      change (∫ s in a..b, ψ s - z * β s) = 0
      rw [intervalIntegral.integral_sub (f := ψ) (g := fun s ↦ z * β s)
        (hψ.continuous.intervalIntegrable a b)
        (((continuous_const (y := z)).mul hβ.continuous).intervalIntegrable a b),
        intervalIntegral.integral_const_mul, iEI, mul_one]
      exact sub_self z
    obtain ⟨f, hf, hfc, hfs, hfderiv⟩ :=
      qcj hab d hd hds b9S
    have hzero := aaj f hf hfc hfs
    rw [hfderiv] at hzero
    have ji9 : Qx (fun s ↦ ψ s • R s) volume a b :=
      hR.continuousOn_smul hψ.continuous.continuousOn
    have zb0 : Qx (fun s ↦ β s • R s) volume a b :=
      hR.continuousOn_smul hβ.continuous.continuousOn
    have hmain : (∫ s in a..b, ψ s • R s) - z • c = 0 := by
      simp only [d, sub_smul, mul_smul] at hzero
      rw [intervalIntegral.integral_sub (f := fun s ↦ ψ s • R s)
        (g := fun s ↦ z • (β s • R s)) ji9 (zb0.smul z),
        intervalIntegral.integral_smul] at hzero
      exact hzero
    simp_rw [smul_sub]
    rw [intervalIntegral.integral_sub (f := fun s ↦ ψ s • R s)
      (g := fun s ↦ ψ s • c) ji9
      ((hψ.continuous.smul (continuous_const (y := c))).intervalIntegrable a b),
      intervalIntegral.integral_smul_const]
    exact hmain
  have zb1 : IntegrableOn R (Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hR
  have hlocal : LocallyIntegrableOn (fun s ↦ R s - c) (Ioo a b) volume :=
    zb1.locallyIntegrableOn.sub (locallyIntegrableOn_const c)
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal
    (fun ψ hψ hψc hψs ↦ by
      rw [← intervalIntegral.integral_eq_integral_of_support_subset
        (f := fun s ↦ ψ s • (R s - c))
        ((Function.support_smul_subset_left ψ (fun s ↦ R s - c)).trans
          ((subset_tsupport ψ).trans (hψs.trans Ioo_subset_Ioc_self)))]
      exact af3 ψ hψ hψc hψs)
  refine ⟨c, ?_⟩
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae] with s hs hmem
  exact sub_eq_zero.mp (hs hmem)
section InnerProduct
variable {F : Type*} [Qd F] [Qs ℝ F] [Jd F]
theorem qcl {a b : ℝ}
    {Q : ℝ → F} {φ : ℝ → ℝ} (hQ : Qx Q volume a b)
    (hφ : Qw ℝ ∞ φ) (hφa : φ a = 0) (hφb : φ b = 0) :
    (∫ s in a..b, deriv φ s • (∫ r in a..s, Q r)) =
      -(∫ s in a..b, φ s • Q s) := by
  have biK : Qi (fun s ↦ ∫ r in a..s, Q r) (uIcc a b) :=
    intervalIntegral.continuousOn_primitive_interval' hQ left_mem_uIcc
  have hL : Qx
      (fun s ↦ deriv φ s • (∫ r in a..s, Q r)) volume a b :=
    ((hφ.continuous_deriv (by norm_num)).intervalIntegrable a b).smul_continuousOn biK
  have hR : Qx (fun s ↦ φ s • Q s) volume a b :=
    hQ.continuousOn_smul hφ.continuous.continuousOn
  apply ext_inner_left ℝ
  intro z
  let l : F →L[ℝ] ℝ := innerSL ℝ z
  have hQl : Qx (fun s ↦ l (Q s)) volume a b :=
    ⟨l.integrable_comp hQ.1, l.integrable_comp hQ.2⟩
  have anz (s : ℝ) (hs : s ∈ uIcc a b) :
      l (∫ r in a..s, Q r) = ∫ r in a..s, l (Q r) :=
    (l.intervalIntegral_comp_comm (hQ.mono_set (uIcc_subset_uIcc left_mem_uIcc hs))).symm
  change l (∫ s in a..b, deriv φ s • (∫ r in a..s, Q r)) =
    l (-(∫ s in a..b, φ s • Q s))
  rw [map_neg, ← l.intervalIntegral_comp_comm hL, ← l.intervalIntegral_comp_comm hR]
  simp only [map_smul, smul_eq_mul]
  calc
    _ = ∫ s in a..b, deriv φ s * (∫ r in a..s, l (Q r)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact congrArg (fun v : ℝ ↦ deriv φ s * v) (anz s hs)
    _ = _ := qck hQl hφ hφa hφb
theorem eNe {a b : ℝ} (hab : a < b)
    (P Q : ℝ → F) (hP : Qx P volume a b)
    (hQ : Qx Q volume a b)
    (aaj : ∀ φ : ℝ → ℝ, Qw ℝ ∞ φ → Qt φ →
      tsupport φ ⊆ Ioo a b → (∫ s in a..b, deriv φ s • P s) =
        -(∫ s in a..b, φ s • Q s)) :
    ∃ c : F, ∀ᵐ s ∂volume.restrict (Icc a b),
      P s = c + ∫ r in a..s, Q r := by
  let H : ℝ → F := fun s ↦ ∫ r in a..s, Q r
  have biK : Qi H (uIcc a b) :=
    intervalIntegral.continuousOn_primitive_interval' hQ left_mem_uIcc
  obtain ⟨c, hc⟩ := jvU hab (fun s ↦ P s - H s)
    (hP.sub biK.intervalIntegrable) (fun φ hφ hφc hφs ↦ by
      have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport
        (fun h ↦ (lt_irrefl a) (hφs h).1)
      have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport
        (fun h ↦ (lt_irrefl b) (hφs h).2)
      have hD : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
      simp_rw [smul_sub]
      rw [intervalIntegral.integral_sub (f := fun s ↦ deriv φ s • P s)
        (g := fun s ↦ deriv φ s • H s)
        (hP.continuousOn_smul hD.continuousOn)
        ((hD.intervalIntegrable a b).smul_continuousOn biK),
        aaj φ hφ hφc hφs]
      change -(∫ s in a..b, φ s • Q s) -
        (∫ s in a..b, deriv φ s • (∫ r in a..s, Q r)) = 0
      rw [qcl hQ hφ hφa hφb, sub_self])
  refine ⟨c, hc.mono ?_⟩
  intro s hs
  exact sub_eq_iff_eq_add.mp hs
end InnerProduct
end PoincareMT.aaE.aun
end
section
open scoped ContDiff Topology
open Set Filter Metric
namespace PoincareMT.xT
variable {E : Type*} [Qd E] [Qh ℝ E]
  [FiniteDimensional ℝ E]
theorem mlu (f : C(E, E)) (hf : Qw ℝ ∞ f) (x0 : E) :
    ∃ (alpha : E × ℝ → E) (V : Set E) (d : ℝ),
      IsOpen V ∧ x0 ∈ V ∧ 0 < d ∧
      Qo ℝ ∞ alpha (V ×ˢ Set.Ioo (-d) d) ∧
      (∀ x ∈ V, alpha (x, 0) = x) ∧
      ∀ x ∈ V, ∀ a ∈ Set.Ioo (-d) d,
        Qk (fun t ↦ alpha (x, t)) (f (alpha (x, a))) a := by
  obtain ⟨sigma, U, W, hU, hxU, hW, hxW, oO, hsmooth, heq, huniq⟩ :=
    y7p f hf x0
  let endpoint : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  let alpha : E × ℝ → E := fun p ↦ sigma p endpoint
  have faZ : Qo ℝ ∞ alpha U :=
    (ContinuousMap.evalCLM (R := ℝ) (M := E) endpoint).contDiff.comp_contDiffOn hsmooth
  obtain ⟨e, he, heW⟩ := Metric.isOpen_iff.mp hW _ hxW
  have hcont : ContinuousAt sigma (x0, (0 : ℝ)) :=
    (hsmooth.contDiffAt (hU.mem_nhds hxU)).continuousAt
  have lZ : ∀ᶠ p in 𝓝 (x0, (0 : ℝ)),
      dist (sigma p) (ContinuousMap.const _ x0) < e := by
    simpa only [oO, Metric.mem_ball] using
      hcont.tendsto.eventually (Metric.ball_mem_nhds (sigma (x0, 0)) he)
  obtain ⟨b, hb, dyT⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds hxU) lZ)
  let r := min b e
  have hr : 0 < r := lt_min hb he
  have hrb : r ≤ b := min_le_left _ _
  have hre : r ≤ e := min_le_right _ _
  have u7 {x : E} {a : ℝ} (hx : dist x x0 < r / 2) (ha : |a| ≤ r / 2) :
      (x, a) ∈ U ∧ dist (sigma (x, a)) (ContinuousMap.const _ x0) < e := by
    apply dyT
    change dist (x, a) (x0, (0 : ℝ)) < b
    rw [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (by linarith) (by linarith)
  have afm : ball x0 (r / 2) ×ˢ Set.Ioo (-(r / 4)) (r / 4) ⊆ U := by
    intro z hz
    exact (u7 hz.1 (by have h := abs_lt.mpr hz.2; linarith)).1
  refine ⟨alpha, ball x0 (r / 2), r / 4, isOpen_ball,
    mem_ball_self (by positivity), by positivity, faZ.mono afm, ?_, ?_⟩
  · intro x hx
    have hx0 := u7 hx (a := 0) (by simp only [abs_zero]; positivity)
    have h := congrArg (fun v : C(Set.Icc (-1 : ℝ) 1, E) ↦ v endpoint)
      (heq (x, 0) hx0.1).2
    simpa only [zero_smul, add_zero, ContinuousMap.const_apply] using h
  · intro x hx a ha
    let a0 := r / 2
    have ha0 : 0 < a0 := by dsimp [a0]; positivity
    have y7w : |a0| ≤ r / 2 := by rw [abs_of_pos ha0]
    have hx0 := u7 hx y7w
    let v0 := sigma (x, a0)
    have hv0 : v0 = ContinuousMap.const _ x + a0 • dVX (f.comp v0) :=
      (heq (x, a0) hx0.1).2
    have jg {t : ℝ} (ht : t ∈ Set.Ioo (-(r / 4)) (r / 4)) : |t / a0| < 1 := by
      rw [abs_div, abs_of_pos ha0]
      apply (div_lt_one ha0).mpr
      have ht' := abs_lt.mpr ht
      dsimp [a0]
      linarith
    have hrep : ∀ t ∈ Set.Ioo (-(r / 4)) (r / 4),
        alpha (x, t) = v0 (bJK (t / a0)) := by
      intro t ht
      have htc := jg ht
      have hw : ((x, t), dVY (t / a0) v0) ∈ W := by
        apply heW
        change dist ((x, t), dVY (t / a0) v0)
          ((x0, (0 : ℝ)), ContinuousMap.const _ x0) < e
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_zero]
        refine max_lt (max_lt ?_ ?_) ?_
        · change dist x x0 < e
          have hxd : dist x x0 < r / 2 := hx
          linarith
        · have ht' := abs_lt.mpr ht
          linarith
        · rw [dist_eq_norm]
          exact (y7x (t / a0) v0 x0).trans_lt
            (by simpa only [dist_eq_norm] using hx0.2)
      have hmul : a0 * (t / a0) = t := by field_simp [ha0.ne']
      have abf : dVY (t / a0) v0 = ContinuousMap.const _ x +
          t • dVX (f.comp (dVY (t / a0) v0)) := by
        simpa only [hmul] using y7y f x a0 (t / a0) v0 hv0 htc.le
      have h := congrArg (fun v : C(Set.Icc (-1 : ℝ) 1, E) ↦ v endpoint)
        ((huniq ((x, t), dVY (t / a0) v0) hw).mp abf)
      simpa only [qfO, endpoint, mul_one] using h
    have hd := (y7z f x a0 v0 hv0 (a / a0)
      (abs_lt.mp (jg ha))).scomp a ((hasDerivAt_id a).div_const a0)
    have hd' : Qk (fun t ↦ v0 (bJK (t / a0)))
        (f (alpha (x, a))) a := by
      simpa only [Function.comp_def, id_eq, one_div, smul_smul, inv_mul_cancel₀ ha0.ne',
        one_smul, ← hrep a ha] using hd
    apply hd'.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with t ht
    exact hrep t ht
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
open Filter
namespace PoincareMT.xT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem mj8 {ι : Type*}
    (b : Module.Basis ι ℝ V) (p q : M) (s : ℝ)
    (H : ℝ → (x : M) → Qb (𝓡 n) x)
    (hq : q ∈ (trivializationAt V (Qb (𝓡 n) : M → Type _) p).baseSet)
    (hH : Qf ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n))
      (fun z : ℝ × M ↦ Bundle.TotalSpace.mk' V z.2 (H z.1 z.2)) (s, q)) (i : ι) :
    let e := trivializationAt V (Qb (𝓡 n) : M → Type _) p
    Qf ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ))
      (fun z : ℝ × M ↦ e.localFrameCoeff (𝓡 n) b i z.2 (H z.1 z.2)) (s, q) := by
  let e := trivializationAt V (Qb (𝓡 n) : M → Type _) p
  let B : ℝ × M → TangentBundle (𝓡 n) M :=
    fun z ↦ Bundle.TotalSpace.mk' V z.2 (H z.1 z.2)
  have hB : Qf ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n)
      (fun z ↦ (e (B z)).2) (s, q) :=
    ((e.mdifferentiableAt_totalSpace_iff (𝓡 n) B (e.mem_source.mpr hq)).mp hH).2
  let c : V →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  have hc := c.mdifferentiableAt.comp (s, q) hB
  apply hc.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hq)]
    with z hz
  exact e.localFrameCoeff_eq_coeff (I := 𝓡 n) (b := b) (s := H z.1) hz
set_option backward.isDefEq.respectTransparency false in
theorem y4L {ι : Type*} [Fintype ι]
    (g : RiemannianMetric n M) (b : Module.Basis ι ℝ V) (p q : M) (s : ℝ)
    (H : ℝ → (x : M) → Qb (𝓡 n) x)
    (hq : q ∈ (trivializationAt V (Qb (𝓡 n) : M → Type _) p).baseSet)
    (hH : Qf ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n))
      (fun z : ℝ × M ↦ Bundle.TotalSpace.mk' V z.2 (H z.1 z.2)) (s, q)) :
    let e := trivializationAt V (Qb (𝓡 n) : M → Type _) p
    Qk (fun t ↦ H t q)
      (∑ i, deriv (fun t ↦ e.localFrameCoeff (𝓡 n) b i q (H t q)) s •
        e.localFrame b i q) s := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let e := trivializationAt V (Qb (𝓡 n) : M → Type _) p
  have hc (i : ι) : Qy ℝ
      (fun t ↦ e.localFrameCoeff (𝓡 n) b i q (H t q)) s :=
    ((mj8 b p q s H hq hH i).comp s
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).differentiableAt
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ ↦ (hc i).hasDerivAt.smul_const (e.localFrame b i q))
  convert! hsum using 1
  funext t
  exact e.eq_sum_localFrameCoeff_smul (s := H t) (b := b) hq
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped ContDiff
namespace PoincareMT.xT
variable {E : Type*} [Qd E] [Qs ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def j2Q (R : ℝ × E → ℝ) (z : ℝ × E) : E →L[ℝ] ℝ :=
  (fderiv ℝ R z).comp (ContinuousLinearMap.inr ℝ ℝ E)
noncomputable def mkc (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ G z (1, 0)
noncomputable def j2R (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (u v w : E) : E :=
  let C := a36 G
  fderiv ℝ C z (0, u) v w - fderiv ℝ C z (0, v) u w +
    C z u (C z v w) - C z v (C z u w)
noncomputable def mkd (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (R : ℝ × E → ℝ) (z : ℝ × E) (v w : E) : ℝ :=
  fderiv ℝ (j2Q R) z (0, v) w -
    j2Q R z (a36 G z v w)
noncomputable def j2S (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (u v w : E) : ℝ :=
  let H := mkc G
  let C := a36 G
  fderiv ℝ H z (0, u) v w - H z (C z u v) w - H z v (C z u w)
noncomputable def j2T (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (R : ℝ × E → ℝ) (z : ℝ × E) (a v w : E) : ℝ :=
  G z w w + G z (j2R G z v a v) a +
    2 * z.1 ^ 2 * mkd G R z v v -
    j2S G z v a v + j2S G z a v v / 2
set_option maxHeartbeats 600000 in
theorem y4Y
    {P : Type*} [Qd P] [Qh ℝ P]
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (R : ℝ × E → ℝ)
    (Ω : Set (ℝ × E)) (hΩ : IsOpen Ω) (hG : Qo ℝ ∞ G Ω)
    (hR : Qo ℝ ∞ R Ω)
    (hpos : ∀ z ∈ Ω, ∀ v : E, v ≠ 0 → 0 < G z v v)
    (U : Set P) (z : P → ℝ × E) (a v w : P → E)
    (hz : Qo ℝ ∞ z U) (ha : Qo ℝ ∞ a U)
    (hv : Qo ℝ ∞ v U) (hw : Qo ℝ ∞ w U) (hzΩ : Set.MapsTo z U Ω) :
    Qo ℝ ∞ (fun x ↦ j2T G R (z x) (a x) (v x) (w x)) U := by
  let C := a36 G
  let H := mkc G
  let Q := j2Q R
  have hC : Qo ℝ ∞ C Ω := dCx G Ω hΩ hG hpos
  have hH : Qo ℝ ∞ H Ω :=
    (hG.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hQ : Qo ℝ ∞ Q Ω :=
    (hR.fderiv_of_isOpen hΩ (by simp)).clm_comp contDiffOn_const
  have hDC := (hC.fderiv_of_isOpen hΩ (m := ∞) (by simp)).comp hz hzΩ
  have hDH := (hH.fderiv_of_isOpen hΩ (m := ∞) (by simp)).comp hz hzΩ
  have hDQ := (hQ.fderiv_of_isOpen hΩ (m := ∞) (by simp)).comp hz hzΩ
  have hCz := hC.comp hz hzΩ
  have hHz := hH.comp hz hzΩ
  have hQz := hQ.comp hz hzΩ
  have hGz := hG.comp hz hzΩ
  have kq : Qo ℝ ∞
      (fun x ↦ j2R G (z x) (v x) (a x) (v x)) U := by
    exact (((((hDC.clm_apply (contDiffOn_const.prodMk hv)).clm_apply ha).clm_apply hv).sub
      (((hDC.clm_apply (contDiffOn_const.prodMk ha)).clm_apply hv).clm_apply hv)).add
      ((hCz.clm_apply hv).clm_apply ((hCz.clm_apply ha).clm_apply hv))).sub
      ((hCz.clm_apply ha).clm_apply ((hCz.clm_apply hv).clm_apply hv))
  have agQ : Qo ℝ ∞
      (fun x ↦ mkd G R (z x) (v x) (v x)) U :=
    ((hDQ.clm_apply (contDiffOn_const.prodMk hv)).clm_apply hv).sub
      (hQz.clm_apply ((hCz.clm_apply hv).clm_apply hv))
  have hcov (u v w : P → E) (hu : Qo ℝ ∞ u U)
      (hv : Qo ℝ ∞ v U) (hw : Qo ℝ ∞ w U) :
      Qo ℝ ∞ (fun x ↦ j2S G (z x) (u x) (v x) (w x)) U :=
    ((((hDH.clm_apply (contDiffOn_const.prodMk hu)).clm_apply hv).clm_apply hw).sub
      ((hHz.clm_apply ((hCz.clm_apply hu).clm_apply hv)).clm_apply hw)).sub
      ((hHz.clm_apply hv).clm_apply ((hCz.clm_apply hu).clm_apply hw))
  exact (((((hGz.clm_apply hw).clm_apply hw).add
      ((hGz.clm_apply kq).clm_apply ha)).add
      ((contDiffOn_const.mul (hz.fst.pow 2)).mul agQ)).sub (hcov v a v hv ha hv)).add
      ((hcov a v v ha hv hv).div_const 2)
end PoincareMT.xT
end
section
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution
namespace PoincareMT.abG
variable {E : Type*} [Qd E] [Qs ℝ E]
  [FiniteDimensional ℝ E] [Qq E] [Qv E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
omit [Qs ℝ E] [FiniteDimensional ℝ E] [Qq E] [Qv E] in
theorem qdF {x z x₀ : E} {r : ℝ}
    (hx : x ∈ ball x₀ r) (hz : ‖z‖ ≤ r) : x - z ∈ ball x₀ (2 * r) := by
  rw [mem_ball_iff_norm] at hx ⊢
  calc
    ‖x - z - x₀‖ = ‖(x - x₀) - z‖ := by congr 1; abel
    _ ≤ ‖x - x₀‖ + ‖z‖ := norm_sub_le _ _
    _ < r + r := add_lt_add_of_lt_of_le hx hz
    _ = 2 * r := by ring
theorem y2c (κ : ContDiffBump (0 : E))
    {f : E → ℝ} (hf : Qu f) {x₀ : E} {r : ℝ}
    (hκ : κ.rOut ≤ r) (aUd : ConcaveOn ℝ (ball x₀ (2 * r)) f) :
    ConcaveOn ℝ (ball x₀ r) (κ.normed μ ⋆[lsmul ℝ ℝ, μ] f) := by
  have hex := (κ.hasCompactSupport_normed (μ := μ)).convolutionExists_left
    (μ := μ) (lsmul ℝ ℝ)
    κ.continuous_normed hf.locallyIntegrable
  apply integral_concaveOn_of_integrand_ae (convex_ball _ _) _ (fun x _ ↦ hex x)
  apply Eventually.of_forall
  intro z
  change ConcaveOn ℝ (ball x₀ r) (fun x ↦ κ.normed μ z * f (x - z))
  by_cases hz : κ.normed μ z = 0
  · simp only [hz, zero_mul]
    exact concaveOn_const _ (convex_ball _ _)
  · have hzn : ‖z‖ ≤ r := by
      have hmem : z ∈ Function.support (κ.normed μ) := hz
      rw [κ.support_normed_eq, mem_ball, dist_zero_right] at hmem
      exact hmem.le.trans hκ
    refine ⟨convex_ball _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have hsub : (a • x + b • y) - z = a • (x - z) + b • (y - z) := by
      have hsum : a • z + b • z = z := by rw [← add_smul, hab, one_smul]
      calc
        _ = (a • x + b • y) - (a • z + b • z) := by rw [hsum]
        _ = _ := by simp only [smul_sub]; abel
    dsimp only
    rw [hsub]
    have hc := aUd.2 (qdF hx hzn) (qdF hy hzn) ha hb hab
    simp only [smul_eq_mul] at hc ⊢
    nlinarith [mul_le_mul_of_nonneg_left hc (κ.nonneg_normed (μ := μ) z)]
omit [FiniteDimensional ℝ E] [Qq E] [Qv E] in
theorem y2i {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : Qo ℝ 2 f U) (aUd : ConcaveOn ℝ U f)
    {x : E} (hx : x ∈ U) (v : E) : fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  let A : ℝ →ᵃ[ℝ] E :=
    { toFun := fun t ↦ x + t • v
      linear := (lsmul ℝ ℝ).flip v |>.toLinearMap
      map_vadd' := by intros; simp [add_smul]; abel }
  have hA : Continuous A := by change Continuous (fun t : ℝ ↦ x + t • v); fun_prop
  have h0 : (0 : ℝ) ∈ A ⁻¹' U := by simpa [A] using hx
  have hn : A ⁻¹' U ∈ 𝓝 (0 : ℝ) := (hU.preimage hA).mem_nhds h0
  have hc : ConcaveOn ℝ (A ⁻¹' U) (f ∘ A) := aUd.comp_affineMap A
  have hd : ∀ t ∈ A ⁻¹' U, Qy ℝ (f ∘ A) t := by
    intro t ht
    exact ((hf.contDiffAt (hU.mem_nhds ht)).comp t
      (show ContDiffAt ℝ 2 A t by
        change Ql ℝ 2 (fun s : ℝ ↦ x + s • v) t
        fun_prop)).differentiableAt two_ne_zero
  have h := (hc.antitoneOn_deriv hd).derivWithin_nonpos (x := (0 : ℝ))
  rw [derivWithin_of_mem_nhds hn] at h
  have kJ := j2z (hf.contDiffAt (hU.mem_nhds hx)) v
  change deriv (deriv (fun t : ℝ ↦ f (x + t • v))) 0 ≤ 0 at h
  rwa [kJ] at h
end PoincareMT.abG
end
section
open Filter
open scoped ContDiff Topology
namespace PoincareMT.abG
variable {X Y : Type*} [Qd X] [Qh ℝ X]
  [FiniteDimensional ℝ X] [Qd Y] [Qs ℝ Y]
  [FiniteDimensional ℝ Y]
theorem y3c
    {E : X × ℝ → Y} {A : X × ℝ → ℝ}
    {B : Y × ℝ → Y →L[ℝ] Y →L[ℝ] ℝ} {R : Y × ℝ → ℝ} {z : X × ℝ}
    (hE : Ql ℝ ∞ E z) (hA : Ql ℝ ∞ A z)
    (hB : Ql ℝ ∞ B (E z, z.2)) (hR : Ql ℝ ∞ R (E z, z.2))
    (ht : 0 < z.2) (hi : (B (E z, z.2)).IsInvertible)
    (hsym : ∀ᶠ w in 𝓝 (E z, z.2), ∀ u v : Y, B w u v = B w v u)
    (oD : ∀ᶠ w in 𝓝 z, ∀ h : X,
      fderiv ℝ A w (h, 0) = dGj E B w (fderiv ℝ E w (h, 0)))
    (htime : ∀ᶠ w in 𝓝 z,
      fderiv ℝ A w (0, 1) = dGl B R
        (w.2, E w, fderiv ℝ E w (0, 1)))
    (aqb : Function.Bijective (fun h : X ↦ fderiv ℝ E z (h, 0))) :
    ∀ᶠ t in 𝓝 z.2, Qk (drF E B z.1)
      (fpX B R (drF E B z.1 t)) t := by
  have hP := y2W hE hB ht
  have hH : ContinuousAt (fun w : X × ℝ ↦ (E w, w.2)) z :=
    hE.continuousAt.prodMk continuous_snd.continuousAt
  have hV : Ql ℝ ∞ (fun w : X × ℝ ↦ fderiv ℝ E w (0, 1)) z :=
    (hE.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hC : ContinuousAt
      (fun w : X × ℝ ↦ (w.2, E w, fderiv ℝ E w (0, 1))) z :=
    continuous_snd.continuousAt.prodMk (hE.continuousAt.prodMk hV.continuousAt)
  have hL : Ql ℝ 1 (dGl B R)
      (z.2, E z, fderiv ℝ E z (0, 1)) :=
    qdY (hB.of_le (by simp)) (hR.of_le (by simp)) ht
  have hbij : ∀ᶠ w in 𝓝 z,
      Function.Bijective ((fderiv ℝ E w).comp (ContinuousLinearMap.inl ℝ X ℝ)) :=
    y0A
      (((hE.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const).continuousAt) aqb
  have hinv' : ∀ᶠ w in 𝓝 (E z, z.2), (B w).IsInvertible :=
    hB.continuousAt (ContinuousLinearEquiv.isOpen.mem_nhds hi)
  have hinv : ∀ᶠ w in 𝓝 z, (B (E w, w.2)).IsInvertible := hH hinv'
  have hall : ∀ᶠ w in 𝓝 z, Qk (drF E B w.1)
      (fpX B R (drF E B w.1 w.2)) w.2 := by
    filter_upwards [(hE.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).eventually
        (by norm_num),
      (hA.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).eventually (by norm_num),
      (hP.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
      hC (hL.eventually (by simp)), continuous_snd.continuousAt (eventually_gt_nhds ht),
      hinv, hH hsym, oD.eventually_nhds, htime.eventually_nhds, hbij]
      with w hwE hwA hwP hwL hwt hwi y3d y3e chQ y3f
    change Ql ℝ 1 (dGl B R)
      (w.2, E w, fderiv ℝ E w (0, 1)) at hwL
    exact y2X hwE hwA (hwP.differentiableAt one_ne_zero)
      (hwL.differentiableAt one_ne_zero) hwt hwi y3d y3e chQ y3f.2
  exact (continuousAt_const.prodMk continuousAt_id) hall
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
noncomputable def apY (g : RiemannianMetric n M) (p : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    Qa ℝ (Fin n) ≃ₗᵢ[ℝ] Qb (𝓡 n) p := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qb (𝓡 n) p) = n := by
    change Module.finrank ℝ (Qa ℝ (Fin n)) = n
    simp
  exact ((g.orthonormalBasis p).reindex (finCongr hdim)).repr.symm
set_option backward.isDefEq.respectTransparency false in
theorem meJ (g : RiemannianMetric n M) (p : M)
    (v : Qa ℝ (Fin n)) :
    g.cV p (apY g p v) = ‖v‖ := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hnorm : ‖apY g p v‖ = g.cV p (apY g p v) :=
    norm_eq_sqrt_real_inner _
  exact hnorm.symm.trans ((apY g p).norm_map v)
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M] [T3Space M]
set_option backward.isDefEq.respectTransparency false in
theorem y0F (g : RiemannianMetric n M) {f : M → ℝ}
    (hf :
      letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      letI : Qm (Qa ℝ (Fin n))
          (Qb (𝓡 n) : M → Type _) :=
        ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
      letI : Jc M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
      LocallyLipschitz f) (q : M) :
    ∃ S : Set (Qa ℝ (Fin n)), IsOpen S ∧ extChartAt (𝓡 n) q q ∈ S ∧
      S ⊆ (extChartAt (𝓡 n) q).target ∧
      ∃ K : ℝ≥0, Jf K (f ∘ (extChartAt (𝓡 n) q).symm) S := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qm (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Jc M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  change LocallyLipschitz f at hf
  obtain ⟨K, U, hU, zO⟩ := hf q
  obtain ⟨r, hr, htarget, C, lC⟩ := foV g q
  have hpre : (extChartAt (𝓡 n) q).symm ⁻¹' U ∈ 𝓝 (extChartAt (𝓡 n) q q) := by
    apply (continuousAt_extChartAt_symm (I := 𝓡 n) q).preimage_mem_nhds
    simpa only [extChartAt_to_inv] using hU
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Metric.ball_mem_nhds _ hr) hpre)
  refine ⟨Metric.ball (extChartAt (𝓡 n) q q) s, Metric.isOpen_ball,
    Metric.mem_ball_self hs, fun x hx ↦ htarget (hsub hx).1, K * C, ?_⟩
  exact zO.comp (lC.mono (fun _ hx ↦ (hsub hx).1))
    (fun _ hx ↦ (hsub hx).2)
end PoincareMT.abG
end
section
open scoped ContDiff BigOperators
namespace PoincareMT.abG
variable {E : Type*} [Qd E] [Qs ℝ E]
  [FiniteDimensional ℝ E]
noncomputable local instance afrL :
    Qd (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afrM :
    Qh ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
theorem y3t {ι : Type*} [Fintype ι]
    (b : Jh ι ℝ E) {B : E → E →L[ℝ] E →L[ℝ] ℝ} {ρ f : E → ℝ} {x : E}
    (hB : Ql ℝ 1 B x) (hρ : Qy ℝ ρ x) (hf : Ql ℝ 2 f x)
    (hi : (B x).IsInvertible) (C : E ≃L[ℝ] E)
    (hC : ∀ v w, B x (C v) (C w) = inner ℝ v w)
    {K D I G R P : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hI : 0 ≤ I)
    (hG : 0 ≤ G) (_hR : 0 ≤ R) (hP : 0 ≤ P)
    (hDB : ‖fderiv ℝ B x‖ ≤ D) (hInv : ‖(B x).inverse‖ ≤ I)
    (hdf : ‖fderiv ℝ f x‖ ≤ G) (aLe : 0 ≤ ρ x) (hρR : ρ x ≤ R)
    (hdρ : ‖fderiv ℝ ρ x‖ ≤ P)
    (kJ : ∀ v, fderiv ℝ (fderiv ℝ f) x v v ≤ K * ‖v‖ ^ 2) :
    LinearMap.trace ℝ E (fderiv ℝ (bko B ρ f) x).toLinearMap ≤
      R * (Fintype.card ι : ℝ) * (K + D * I * G) * I + P * I * G := by
  let a := (B x).inverse (fderiv ℝ f x)
  have ha : ‖a‖ ≤ I * G :=
    ((B x).inverse.le_opNorm _).trans (mul_le_mul hInv hdf (norm_nonneg _) hI)
  have hframe (i : ι) : ‖C (b i)‖ ^ 2 ≤ I := by
    have h := y1D (B x) hi C hC (b i)
    simpa only [b.norm_eq_one, one_pow, mul_one] using h.trans
      (mul_le_mul_of_nonneg_right hInv (sq_nonneg ‖b i‖))
  have hterm (i : ι) :
      fderiv ℝ (fderiv ℝ f) x (C (b i)) (C (b i)) -
        fderiv ℝ B x (C (b i)) a (C (b i)) ≤ (K + D * I * G) * I := by
    let v := C (b i)
    have hq : |fderiv ℝ B x v a v| ≤ D * I * G * ‖v‖ ^ 2 := calc
      _ ≤ ‖fderiv ℝ B x v‖ * ‖a‖ * ‖v‖ := (fderiv ℝ B x v).le_opNorm₂ a v
      _ ≤ (D * ‖v‖) * (I * G) * ‖v‖ := by
        gcongr
        exact ((fderiv ℝ B x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hDB (norm_nonneg v))
      _ = D * I * G * ‖v‖ ^ 2 := by ring
    calc
      _ ≤ (K + D * I * G) * ‖v‖ ^ 2 := by
        nlinarith [kJ v, (abs_le.mp hq).1]
      _ ≤ (K + D * I * G) * I :=
        mul_le_mul_of_nonneg_left (hframe i) (by positivity)
  have hsum : (∑ i, (fderiv ℝ (fderiv ℝ f) x (C (b i)) (C (b i)) -
      fderiv ℝ B x (C (b i)) a (C (b i)))) ≤
      (Fintype.card ι : ℝ) * ((K + D * I * G) * I) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hterm i)
  have hlast : fderiv ℝ ρ x a ≤ P * I * G := calc
    _ ≤ |fderiv ℝ ρ x a| := le_abs_self _
    _ ≤ ‖fderiv ℝ ρ x‖ * ‖a‖ := (fderiv ℝ ρ x).le_opNorm a
    _ ≤ P * (I * G) := mul_le_mul hdρ ha (norm_nonneg _) hP
    _ = P * I * G := by ring
  rw [mjX b hB hρ hf hi C hC]
  change ρ x * _ + fderiv ℝ ρ x a ≤ _
  have ad7 := (mul_le_mul_of_nonneg_left hsum aLe).trans
    (mul_le_mul_of_nonneg_right hρR (by positivity))
  nlinarith [ad7]
end PoincareMT.abG
end
section
open Filter
open scoped ContDiff Topology BigOperators
namespace PoincareMT.abG
variable {E : Type*} [Qd E] [Qs ℝ E]
  [FiniteDimensional ℝ E]
theorem y3v {ι : Type*} [Fintype ι]
    (b : Jh ι ℝ E) {B : E → E →L[ℝ] E →L[ℝ] ℝ} {ρ u : E → ℝ}
    {f : ℕ → E → ℝ} {x : E} (hB : Ql ℝ 1 B x) (hρ : Qy ℝ ρ x)
    (hu : Ql ℝ 2 u x) (hf : ∀ j, Ql ℝ 2 (f j) x)
    (hi : (B x).IsInvertible) (C : E ≃L[ℝ] E)
    (hC : ∀ v w, B x (C v) (C w) = inner ℝ v w)
    (fO : Tendsto (fun j ↦ fderiv ℝ (f j) x) atTop (𝓝 (fderiv ℝ u x)))
    (kJ : Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (f j)) x)
      atTop (𝓝 (fderiv ℝ (fderiv ℝ u) x))) :
    Tendsto (fun j ↦ LinearMap.trace ℝ E
      (fderiv ℝ (bko B ρ (f j)) x).toLinearMap) atTop
      (𝓝 (LinearMap.trace ℝ E (fderiv ℝ (bko B ρ u) x).toLinearMap)) := by
  have ha := ((B x).inverse.continuous.tendsto _).comp fO
  have hterm (i : ι) :=
    (((ContinuousLinearMap.apply ℝ ℝ (C (b i))).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (C (b i))).continuous.tendsto _).comp
        kJ)).sub
    (((ContinuousLinearMap.apply ℝ ℝ (C (b i))).continuous.tendsto _).comp
      (((fderiv ℝ B x (C (b i))).continuous.tendsto _).comp ha))
  have hsum := tendsto_finsetSum Finset.univ (fun i _ ↦ hterm i)
  have akj := ((tendsto_const_nhds (x := ρ x)).mul hsum).add
    (((fderiv ℝ ρ x).continuous.tendsto _).comp ha)
  have hseq (j : ℕ) := mjX b hB hρ (hf j) hi C hC
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply] at akj
  simpa only [← mjX b hB hρ hu hi C hC, ← hseq] using akj
end PoincareMT.abG
end
section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace PoincareMT.abG
variable {E : Type*} [Qd E] [Qs ℝ E]
  [FiniteDimensional ℝ E] [Qq E] [Qv E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
omit [FiniteDimensional ℝ E] [Qq E] [Qv E] in
theorem y3x {ι : Type*} [Fintype ι] (b : Jh ι ℝ E)
    {V : E → E} (hV : Qw ℝ 1 V) :
    Qu (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ V x).toLinearMap) := by
  simp_rw [LinearMap.trace_eq_sum_inner _ b]
  exact continuous_finsetSum _ (fun i _ ↦
    continuous_const.inner ((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const))
omit [FiniteDimensional ℝ E] [Qq E] [Qv E] in
theorem mjW (V : E → E) :
    tsupport (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ V x).toLinearMap) ⊆ tsupport V := by
  apply closure_minimal _ (isClosed_tsupport V)
  intro x hx
  by_contra hnot
  apply hx
  simp only [fderiv_of_notMem_tsupport ℝ hnot, ContinuousLinearMap.toLinearMap_zero, map_zero]
theorem y3s {ι : Type*} [Fintype ι]
    (b : Jh ι ℝ E) {U : Set E} (hU : IsOpen U)
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {ρ u ψ : E → ℝ}
    (hB : Qo ℝ 1 B U) (hρ : Qo ℝ 1 ρ U)
    (hi : ∀ x ∈ U, (B x).IsInvertible) (hu : Qi u U)
    (hψ : Qw ℝ 2 ψ) (hc : Qt ψ) (hs : tsupport ψ ⊆ U) :
    Integrable (fun x ↦ LinearMap.trace ℝ E
      (fderiv ℝ (bko B ρ ψ) x).toLinearMap) μ ∧
    Integrable (fun x ↦ u x * LinearMap.trace ℝ E
      (fderiv ℝ (bko B ρ ψ) x).toLinearMap) μ := by
  have hV := qdC hU hB hρ hψ.contDiffOn hi hs
  have hcont := y3x b hV
  have hsup := (mjW (bko B ρ ψ)).trans
    (gMw B ρ ψ)
  refine ⟨hcont.integrable_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _) hsup), ?_⟩
  exact f1P hU hc hs
    (hu.mul hcont.continuousOn) (tsupport_mul_subset_right.trans hsup)
end PoincareMT.abG
end
section
namespace PoincareMT.je
theorem xMu {A B a v : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (ha : 0 < a) (hav : a ≤ v) :
    2 * (Real.sqrt a / (4 * A * B)) ^ 2 / v ≤ 1 / 8 := by
  have hv : 0 < v := ha.trans_le hav
  have hAB : 1 ≤ A * B := by nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
  have hrad : Real.sqrt a / (4 * A * B) ≤ Real.sqrt a / 4 :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg a) (by norm_num) (by nlinarith)
  have gDO : 0 ≤ Real.sqrt a / (4 * A * B) := by positivity
  have aek := (sq_le_sq₀ gDO (by positivity : 0 ≤ Real.sqrt a / 4)).2 hrad
  apply (div_le_iff₀ hv).2
  nlinarith [Real.sq_sqrt ha.le]
theorem xMw {A L v : ℝ}
    (hA : 1 ≤ A) (hL : 0 ≤ L) (hv : 0 ≤ v) (aed : A * L * v ≤ 1 / 64) :
    8 * L * v ≤ 1 / 8 := by
  have h := mul_le_mul_of_nonneg_right hA (mul_nonneg hL hv)
  nlinarith
theorem xMx {d v L r : ℝ}
    (hd : 0 < d) (hv : 0 < v) (hvd : v ≤ d / 2)
    (hscalar : 8 * L * v ≤ 1 / 8) (dCI : 2 * r ^ 2 / v ≤ 1 / 8) :
    (3 * Real.sqrt d + (8 * L * v + 2 * r ^ 2 / v) * Real.sqrt d) /
      (2 * Real.sqrt (d - v / 2)) < 2 := by
  have lX : 0 < d - v / 2 := by linarith
  have hden : 0 < 2 * Real.sqrt (d - v / 2) := by positivity
  have aUe : 3 * Real.sqrt d + (8 * L * v + 2 * r ^ 2 / v) * Real.sqrt d ≤
      (13 / 4 : ℝ) * Real.sqrt d := by
    have h := mul_le_mul_of_nonneg_right (show 8 * L * v + 2 * r ^ 2 / v ≤ 1 / 4 by linarith)
      (Real.sqrt_nonneg d)
    linarith
  have hroot : (13 / 4 : ℝ) * Real.sqrt d < 4 * Real.sqrt (d - v / 2) := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).1
    nlinarith [Real.sq_sqrt hd.le, Real.sq_sqrt lX.le]
  apply (div_lt_iff₀ hden).2
  linarith
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xps
    {ι : Type u} {X : Type v} [Qc X] [Qe E X]
    [Qg (𝓡 3) ∞ X]
    (U : ι → Set E) (hU : ∀ i, IsOpen (U i)) (f : ι → E → X)
    (aQ8 : ∀ i, Topology.IsOpenEmbedding (fun x : U i => f i x))
    (hsmooth : ∀ i, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (f i) (U i)) :
    ∃ c : ι → PartialDiffeomorph (𝓡 3) (𝓡 3) X E ∞,
      ∀ i, ((c i).symm : E → X) = f i ∧
        (c i).source = f i '' U i ∧ (c i).target = U i := by
  choose phi jw hsource htarget using fun i =>
    jTb (hU i) (aQ8 i) (hsmooth i)
  refine ⟨fun i => (phi i).symm, fun i => ?_⟩
  exact ⟨jw i, htarget i, hsource i⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qe (Qa ℝ (Fin n)) M]
  [Qe (Qa ℝ (Fin n)) N]
theorem jTk (V : Opens N) {f : M → V}
    (hf : Jb (𝓡 n) (𝓡 n) ∞ (Subtype.val ∘ f)) :
    Jb (𝓡 n) (𝓡 n) ∞ f := by
  intro x
  have hinc := Poincare.auM (𝓡 n) V (f x)
  have hcomp := (hf x).comp (𝓡 n) V hinc.localInverse_isLocalDiffeomorphAt
  apply hcomp.congr_of_eventuallyEq
  have hfc : Qu f := hf.contMDiff.continuous.subtype_mk (fun x => (f x).property)
  filter_upwards [hfc.continuousAt hinc.localInverse_eventuallyEq_left] with y hy
  exact hy.symm
def bT3 (q : M → N)
    (hq : Jb (𝓡 n) (𝓡 n) ∞ q) (V : Opens N) : Opens M :=
  ⟨q ⁻¹' (V : Set N), V.isOpen.preimage hq.contMDiff.continuous⟩
def bm8 (q : M → N)
    (hq : Jb (𝓡 n) (𝓡 n) ∞ q) (V : Opens N) :
    bT3 q hq V → V :=
  fun x => ⟨q x.val, x.property⟩
theorem fXf (q : M → N)
    (hq : Jb (𝓡 n) (𝓡 n) ∞ q) (V : Opens N) :
    Jb (𝓡 n) (𝓡 n) ∞ (bm8 q hq V) := by
  apply jTk
  intro x
  exact (Poincare.auM (𝓡 n)
    (bT3 q hq V) x).comp (𝓡 n) N (hq x.val)
theorem jTl (q : M → N)
    (hq : Jb (𝓡 n) (𝓡 n) ∞ q) (V : Opens N)
    (x : bT3 q hq V) :
    (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : V → N)
        (bm8 q hq V x)).comp
      (mfderiv (𝓡 n) (𝓡 n) (bm8 q hq V) x) =
    (mfderiv (𝓡 n) (𝓡 n) q x.val).comp
      (mfderiv (𝓡 n) (𝓡 n)
        (Subtype.val : bT3 q hq V → M) x) := by
  rw [← mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
    ((fXf q hq V).mdifferentiable (by simp) x)]
  rw [← mfderiv_comp x (hq.mdifferentiable (by simp) x.val)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) x)]
  rfl
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xrg
    {X : Type u} {Y : Type v} {M : Type w}
    [Qc X] [Qc Y] [Qc M]
    [Qe E X] [Qe E Y] [Qe E M]
    [Qg (𝓡 3) ∞ X] [Qg (𝓡 3) ∞ Y] [Qg (𝓡 3) ∞ M]
    [Nonempty X]
    (j : PartialDiffeomorph (𝓡 3) (𝓡 3) Y M ∞) (hj : j.source = univ)
    {V : Set X} (hV : IsOpen V) (f : X → M)
    (aQ8 : Topology.IsOpenEmbedding (fun x : V => f x))
    (hsmooth : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f V)
    (w7 : MapsTo f V j.target) :
    ∃ phi : PartialDiffeomorph (𝓡 3) (𝓡 3) X Y ∞,
      (phi : X → Y) = j.symm ∘ f ∧ phi.source = V ∧
      (∀ x ∈ V, j (phi x) = f x) ∧
      ∀ p ∈ V, ∀ y0 : Y, f p = j y0 → phi p = y0 := by
  obtain ⟨q, hq, hsource, _htarget⟩ :=
    jTb hV aQ8 hsmooth
  let phi := q.trans j.symm
  have jw : (phi : X → Y) = j.symm ∘ f := by
    change j.symm ∘ (q : X → M) = j.symm ∘ f
    rw [hq]
  have hdomain : phi.source = V := by
    ext x
    change (x ∈ q.source ∧ q x ∈ j.target) ↔ x ∈ V
    rw [hsource, hq]
    exact ⟨And.left, fun hx => ⟨hx, w7 hx⟩⟩
  refine ⟨phi, jw, hdomain, ?_, ?_⟩
  · intro x hx
    rw [jw]
    exact j.right_inv (w7 hx)
  · intro p _hp y0 heq
    rw [jw]
    change j.symm (f p) = y0
    rw [heq]
    exact j.left_inv (hj.symm ▸ mem_univ y0)
end PoincareMT.je
end
section
open Function Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal
namespace PoincareMT.au6.Transport
variable {ι X N E F : Type*} [Finite ι]
  [PseudoMetricSpace X] [PseudoEMetricSpace N]
  [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
  [Qq E] [Qv E]
  [Qd F] [Qh ℝ F] [Jd F]
  {V : ι → Type*} [∀ i, Qd (V i)]
  [∀ i, Qh ℝ (V i)] [∀ i, Jd (V i)]
  {μ : Measure E} [μ.IsAddHaarMeasure]
theorem yvB
    (K : ι → Set X) (hK : ∀ i, Qr (K i))
    (a : X → E) (ha : ∀ i, Qi a (K i))
    {f : E → F} (hf : UniformContinuous f)
    (h : Qn N F) (B : ∀ i, F ≃L[ℝ] V i)
    (W : ∀ i, Set (V i)) (hW : ∀ i, IsOpen (W i))
    (hrange : ∀ i, MapsTo (fun x => B i (f (a x))) (K i) (W i))
    {ρ : X → ℝ} (cKt : ∀ x, ρ x ∈ Icc 0 1)
    {L A δ C : ι → ℝ≥0} (hδ : ∀ i, 0 < δ i)
    (hρ : ∀ i, Jf (A i) ρ (K i))
    (yQ : ∀ i,
      Jf (C i) (fun v => h.symm ((B i).symm v)) (W i))
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hbound : ∀ i, ∀ x ∈ K i, ∀ y ∈ K i, ∀ t ∈ ball (0 : E) R,
      dist (B i (f (a x - t))) (B i (f (a y - t))) ≤ (L i : ℝ) * dist x y) :
    ∃ φ : ContDiffBump (0 : E), φ.rOut < R ∧
      Qw ℝ ∞ (bzT μ φ f) ∧
      (∀ x, dist (bzT μ φ f x) (f x) < ε) ∧
      (∀ i, ∀ x ∈ K i,
        dist (B i (bzT μ φ f (a x))) (B i (f (a x))) < δ i) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
        MapsTo (fun x => B i (aVn (fun y => t * ρ y)
          (fun y => f (a y)) (fun y => bzT μ φ f (a y)) x))
          (K i) (W i)) ∧
      ∀ i, Jf (C i * (L i + A i * δ i))
        (fun x => h.symm (aVn ρ (fun y => f (a y))
          (fun y => bzT μ φ f (a y)) x)) (K i) := by
  obtain ⟨d, hd, aby⟩ :=
    PoincareMT.au6.Topology.eIF K
      (fun i => (B i) ⁻¹' W i) (fun x => f (a x)) hK
      (fun i => (hW i).preimage (B i).continuous)
      (fun i => hf.continuous.comp_continuousOn (ha i)) hrange
  have cQ : ∀ᶠ r : ℝ in 𝓝 0, r < min ε d :=
    eventually_lt_nhds (lt_min hε hd)
  have jg : ∀ᶠ r : ℝ in 𝓝 0,
      ∀ i, ‖(B i).toContinuousLinearMap‖ * r < (δ i : ℝ) := by
    apply eventually_all.mpr
    intro i
    exact (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simpa using (show (0 : ℝ) < δ i from hδ i))
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have aEn : ∀ᶠ r : ℝ in 𝓝[>] 0, r < min ε d := nhdsWithin_le_nhds cQ
  have bvy : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ i, ‖(B i).toContinuousLinearMap‖ * r < (δ i : ℝ) := nhdsWithin_le_nhds jg
  obtain ⟨r, hr, azm, bn5⟩ := (hpos.and (aEn.and bvy)).exists
  obtain ⟨φ, hφ, c8G, mbE⟩ :=
    yvA (μ := μ) hf hr hR
  let H : ℝ → X → F := fun t => aVn (fun y => t * ρ y)
    (fun y => f (a y)) (fun y => bzT μ φ f (a y))
  have yvC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : X) :
      dist (H t x) (f (a x)) < d :=
    (faA (ρ := fun y : X => t * ρ y)
      (f := fun y => f (a y)) (g := fun y => bzT μ φ f (a y))
      (x := x) (show t * ρ x ∈ Icc (0 : ℝ) 1 from
      ⟨mul_nonneg ht.1 (cKt x).1,
        (mul_le_mul ht.2 (cKt x).2 (cKt x).1 zero_le_one).trans_eq (one_mul 1)⟩)
      (mbE (a x)).le).trans_lt
      (azm.trans_le (min_le_right _ _))
  have p2z (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∀ i, MapsTo (H t) (K i) ((B i) ⁻¹' W i) := by
    apply aby (H t)
    intro x
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hd).mpr (yvC t ht x)
  have p2A (i : ι) (x : X) :
      dist (B i (bzT μ φ f (a x))) (B i (f (a x))) < δ i := by
    calc
      dist (B i (bzT μ φ f (a x))) (B i (f (a x)))
          ≤ ‖(B i).toContinuousLinearMap‖ *
              dist (bzT μ φ f (a x)) (f (a x)) :=
        (B i).toContinuousLinearMap.lipschitz.dist_le_mul _ _
      _ ≤ ‖(B i).toContinuousLinearMap‖ * r :=
        mul_le_mul_of_nonneg_left (mbE (a x)).le (norm_nonneg _)
      _ < δ i := bn5 i
  refine ⟨φ, hφ, c8G,
    fun x => (mbE x).trans (azm.trans_le (min_le_left _ _)),
    fun i x _ => p2A i x, p2z, ?_⟩
  intro i
  apply yvD h (B i) φ a
    hf.continuous.locallyIntegrable (fun _ _ => rfl)
    (fun x hx y hy t ht => hbound i x hx y hy t (ht.trans hφ))
    (hρ i) (fun x _ => cKt x) (fun x _ => (p2A i x).le) (yQ i) ?_
  intro x hx
  simpa only [H, aVn, one_mul, mem_preimage] using
    p2z 1 ⟨zero_le_one, le_rfl⟩ i hx
omit [Qh ℝ E] [FiniteDimensional ℝ E] [Qq E] [Qv E] in
theorem yvE
    (e : Qn X E) (K O : ι → Set X)
    (hK : ∀ i, Qr (K i)) (hO : ∀ i, IsOpen (O i))
    (hKO : ∀ i, K i ⊆ O i) (hOe : ∀ i, O i ⊆ e.source) :
    ∃ R : ℝ, 0 < R ∧ ∀ i, ∀ x ∈ K i, ∀ t ∈ ball (0 : E) R,
      e x - t ∈ e.target ∧ e.symm (e x - t) ∈ O i := by
  obtain ⟨R, hR, aby⟩ :=
    PoincareMT.au6.Topology.eIF K
      (fun i => e.target ∩ e.symm ⁻¹' O i) e hK
      (fun i => e.isOpen_inter_preimage_symm (hO i))
      (fun i => e.continuousOn.mono ((hKO i).trans (hOe i)))
      (fun i x hx => ⟨e.map_source (hOe i (hKO i hx)), by
        simpa only [mem_preimage, e.left_inv (hOe i (hKO i hx))] using hKO i hx⟩)
  refine ⟨R, hR, ?_⟩
  intro i x hx t ht
  apply aby (fun y => e y - t) ?_ i hx
  intro y
  rw [edist_dist, dist_eq_norm]
  have heq : e y - t - e y = -t := by abel
  rw [heq, norm_neg]
  exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr
    (by simpa only [mem_ball, dist_zero_right] using ht)
end PoincareMT.au6.Transport
end
section
open scoped Topology unitInterval
universe u v
namespace PoincareMT.au6.Topology
noncomputable section
open Poincare.Topology
structure cKs
    {X : Type u} [Qc X] {n : ℕ} {x y : X}
    (a : GenLoop (Fin n) X x) (b : GenLoop (Fin n) X y)
    extends a.val.Homotopy b.val where
  trace : Path x y
  aBy : ∀ (t : unitInterval) (z : Cube.boundary (Fin n)),
    toHomotopy (t, z.val) = trace t
namespace cKs
variable {X : Type u} [Qc X] {n : ℕ} {x y z : X}
variable {a : GenLoop (Fin n) X x} {b : GenLoop (Fin n) X y}
variable {c : GenLoop (Fin n) X z}
def symm (H : cKs a b) : cKs b a where
  toHomotopy := H.toHomotopy.symm
  trace := H.trace.symm
  aBy _t q := H.aBy _ q
def trans (H : cKs a b) (K : cKs b c) :
    cKs a c where
  toHomotopy := H.toHomotopy.trans K.toHomotopy
  trace := H.trace.trans K.trace
  aBy t q := by
    rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
    split_ifs
    · exact H.aBy _ q
    · exact K.aBy _ q
def yvf {b : GenLoop (Fin n) X x} (H : a.val.HomotopyRel b.val
    (Cube.boundary (Fin n))) : cKs a b where
  toHomotopy := H.toHomotopy
  trace := Path.refl x
  aBy t q := (H.eq_fst t q.property).trans (a.property q.val q.property)
theorem homotopic [SimplyConnectedSpace X] {b : GenLoop (Fin n) X x}
    (H : cKs a b) : GenLoop.Homotopic a b :=
  p2t a b H.toHomotopy H.trace H.aBy
def postcomp {Y : Type v} [Qc Y]
    {a : GenLoop (Fin (n + 1)) X x} {b : GenLoop (Fin (n + 1)) X y}
    (H : cKs a b) (f : C(X, Y)) :
    cKs (bMP n f x a) (bMP n f y b) where
  toHomotopy := (ContinuousMap.Homotopy.refl f).comp H.toHomotopy
  trace := H.trace.map f.continuous
  aBy t q := congrArg f (H.aBy t q)
def gKN {Y : Type v} [Qc Y]
    {f g : C(X, Y)} (H : f.Homotopy g) (x : X)
    (a : GenLoop (Fin (n + 1)) X x) :
    cKs (bMP n f x a) (bMP n g x a) where
  toHomotopy := H.compContinuousMap a.val
  trace :=
    { toFun := fun t => H (t, x)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := H.apply_zero x
      target' := H.apply_one x }
  aBy t q := congrArg (fun w => H (t, w)) (a.property q.val q.property)
theorem yvg (a : GenLoop (Fin n) X x) (p : Path x y) :
    ∃ b : GenLoop (Fin n) X y, Nonempty (cKs a b) := by
  let B : C(unitInterval × Cube.boundary (Fin n), X) :=
    p.toContinuousMap.comp ⟨Prod.fst, continuous_fst⟩
  obtain ⟨F, hF0, hFs⟩ := p2u n a.val B (by
    intro q
    exact p.source.trans (a.property q.val q.property).symm)
  let b : GenLoop (Fin n) X y :=
    ⟨F.comp ⟨fun q => (1, q), continuous_const.prodMk continuous_id⟩, by
      intro q hq
      exact (hFs 1 ⟨q, hq⟩).trans p.target⟩
  refine ⟨b, ⟨{
    toContinuousMap := F
    map_zero_left := hF0
    map_one_left := fun _ => rfl
    trace := p
    aBy := hFs }⟩⟩
end cKs
theorem yvh
    {X : Type u} {Y : Type v} [Qc X] [Qc Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    Function.Bijective (daY n e.toFun x) := by
  obtain ⟨L⟩ := e.left_inv
  obtain ⟨R⟩ := e.right_inv
  constructor
  · intro a b hab
    induction a using Quotient.inductionOn with | h a =>
      induction b using Quotient.inductionOn with | h b =>
        obtain ⟨H⟩ := Quotient.exact hab
        let A := cKs.gKN L x a
        let B := cKs.gKN L x b
        let J := (cKs.yvf H).postcomp e.invFun
        exact Quotient.sound ((A.symm.trans J).trans B).homotopic
  · intro q
    induction q using Quotient.inductionOn with | h q =>
      let p : Path (e.invFun (e.toFun x)) x :=
        { toFun := fun t => L (t, x)
          continuous_toFun := L.continuous.comp (continuous_id.prodMk continuous_const)
          source' := L.apply_zero x
          target' := L.apply_one x }
      obtain ⟨a, ⟨A⟩⟩ := cKs.yvg
        (bMP n e.invFun (e.toFun x) q) p
      let B := cKs.gKN R (e.toFun x) q
      exact ⟨Quotient.mk _ a, Quotient.sound (B.symm.trans (A.postcomp e.toFun)).homotopic.symm⟩
end
end PoincareMT.au6.Topology
end
section
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.adY
variable {X : Type u} {Y : Type v} [Qc X] [Qc Y]
  [Qe (Qa ℝ (Fin 3)) X]
  [Qe (Qa ℝ (Fin 3)) Y]
  [Qg (𝓡 3) ∞ X] [Qg (𝓡 3) ∞ Y]
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "TX" => TangentSpace (𝓡 3) (M := X)
local notation "TY" => TangentSpace (𝓡 3) (M := Y)
noncomputable def aGB (g : RiemannianMetric 3 Y) (f : X → Y) (x : X) :
    TX x →L[ℝ] TX x →L[ℝ] ℝ :=
  ((mfderiv (𝓡 3) (𝓡 3) f x).precomp ℝ).comp
    ((g.inner (f x)).comp (mfderiv (𝓡 3) (𝓡 3) f x))
omit [Qg (𝓡 3) ∞ X] in
theorem bEG (g : RiemannianMetric 3 Y) (f : X → Y)
    (x : X) (v w : TX x) :
    aGB g f x v w =
      g.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) := rfl
omit [Qg (𝓡 3) ∞ X] in
theorem lU5 (g : RiemannianMetric 3 Y) (f : X → Y)
    (x : X) (v : TX x) : 0 ≤ aGB g f x v v :=
  dMy g (f x) _
set_option backward.isDefEq.respectTransparency false in
theorem gm6 (g : RiemannianMetric 3 Y) (f : X → Y)
    {x₀ x : X}
    (hx : x ∈ (trivializationAt E TX x₀).baseSet)
    (hy : f x ∈ (trivializationAt E TY (f x₀)).baseSet) :
    ContinuousLinearMap.inCoordinates E TX (E →L[ℝ] ℝ) (fun z => TX z →L[ℝ] ℝ)
      x₀ x x₀ x (aGB g f x) =
      let A := inTangentCoordinates (𝓡 3) (𝓡 3) id f (mfderiv (𝓡 3) (𝓡 3) f) x₀ x
      let B := ContinuousLinearMap.inCoordinates E TY (E →L[ℝ] ℝ)
        (fun z => TY z →L[ℝ] ℝ) (f x₀) (f x) (f x₀) (f x) (g.inner (f x))
      (A.precomp ℝ).comp (B.comp A) := by
  let ex := trivializationAt E TX x₀
  let ey := trivializationAt E TY (f x₀)
  let A := inTangentCoordinates (𝓡 3) (𝓡 3) id f (mfderiv (𝓡 3) (𝓡 3) f) x₀ x
  have hcancel (v : E) : ey.symm (f x) (A v) =
      mfderiv (𝓡 3) (𝓡 3) f x (ex.symm x v) := by
    change ey.symm (f x) (ey.continuousLinearMapAt ℝ (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x (ex.symmL ℝ x v))) = _
    rw [← ey.symmL_apply (R := ℝ) hy,
      ey.symmL_continuousLinearMapAt (R := ℝ) hy, ex.symmL_apply (R := ℝ) hx]
  ext v w
  change ContinuousLinearMap.inCoordinates E TX (E →L[ℝ] ℝ) (fun z => TX z →L[ℝ] ℝ)
      x₀ x x₀ x (aGB g f x) v w =
    ContinuousLinearMap.inCoordinates E TY (E →L[ℝ] ℝ) (fun z => TY z →L[ℝ] ℝ)
      (f x₀) (f x) (f x₀) (f x) (g.inner (f x)) (A v) (A w)
  rw [inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial X ℝ) hx hx (by simp),
    inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial Y ℝ) hy hy (by simp)]
  dsimp only [ex, ey] at hcancel
  simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_apply, bEG, hcancel]
set_option backward.isDefEq.respectTransparency false in
theorem eIA (g : RiemannianMetric 3 Y)
    {f : X → Y} {x₀ : X} (hf : Qj (𝓡 3) (𝓡 3) ∞ f x₀) :
    Qj (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (aGB g f x)) x₀ := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let A := inTangentCoordinates (𝓡 3) (𝓡 3) id f (mfderiv (𝓡 3) (𝓡 3) f) x₀
  let B := fun y => ContinuousLinearMap.inCoordinates E TY (E →L[ℝ] ℝ)
    (fun z => TY z →L[ℝ] ℝ) (f x₀) y (f x₀) y (g.inner y)
  have hA : ContMDiffAt (𝓡 3) 𝓘(ℝ, E →L[ℝ] E) ∞ A x₀ := hf.mfderiv_const (by simp)
  have hB : Qj (𝓡 3) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B (f x₀) :=
    ((contMDiffAt_hom_bundle _).mp (g.contMDiff (f x₀))).2
  have zF := (hA.clm_precomp (F₃ := ℝ)).clm_comp ((hB.comp x₀ hf).clm_comp hA)
  apply zF.congr_of_eventuallyEq
  have hx := (trivializationAt E TX x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E TX x₀)
  have hy := hf.continuousAt.preimage_mem_nhds
    ((trivializationAt E TY (f x₀)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E TY (f x₀)))
  filter_upwards [hx, hy] with x hx hy
  exact gm6 g f hx hy
set_option backward.isDefEq.respectTransparency false in
noncomputable def bAL (g : RiemannianMetric 3 Y) (f : X → Y)
    (hf : Qz (𝓡 3) (𝓡 3) ∞ f)
    (hD : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    RiemannianMetric 3 X where
  inner := aGB g f
  symm x v w := g.symm (f x) _ _
  pos x v hv := g.pos (f x) _ (by
    intro hz
    apply hv
    apply (hD x).1
    change (mfderiv (𝓡 3) (𝓡 3) f x : E →L[ℝ] E) v =
      (mfderiv (𝓡 3) (𝓡 3) f x : E →L[ℝ] E) 0
    rw [map_zero]
    exact hz)
  isVonNBounded x := by
    let D : E →L[ℝ] E := mfderiv (𝓡 3) (𝓡 3) f x
    let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective D.toLinearMap (hD x)).toContinuousLinearEquiv
    refine ((g.isVonNBounded (f x)).image e.symm.toContinuousLinearMap).subset ?_
    intro v hv
    refine ⟨e v, hv, e.symm_apply_apply v⟩
  contMDiff x := eIA g (hf x)
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace PoincareMT.adY
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem pBH (theta : aZ) (p : E₂) :
    inner ℝ (c2J theta p) (↑(-theta) : E₃) = 0 := by
  let : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  apply Submodule.mem_orthogonal_singleton_iff_inner_left.mp
  exact ((OrthonormalBasis.fromOrthogonalSpanSingleton 2
    (ne_zero_of_mem_unit_sphere (-theta))).repr.symm p).property
theorem xfV (theta : aZ) (p : E₂) :
    ((chartAt E₂ theta).symm p : E₃) =
      (‖p‖ ^ 2 + 4)⁻¹ •
        ((4 : ℝ) • c2J theta p + (‖p‖ ^ 2 - 4) • (↑(-theta) : E₃)) := by
  rw [pBF, stereoInvFunAux_apply,
    (c2J theta).norm_map]
theorem pBI (theta : aZ) (p v : E₂) :
    fderiv ℝ (fun x : E₂ => ((chartAt E₂ theta).symm x : E₃)) p v =
      (‖p‖ ^ 2 + 4)⁻¹ •
          ((4 : ℝ) • c2J theta v +
            (2 * inner ℝ p v) • (↑(-theta) : E₃)) +
        (-(‖p‖ ^ 2 + 4) ^ (-2 : ℤ) * (2 * inner ℝ p v)) •
          ((4 : ℝ) • c2J theta p +
            (‖p‖ ^ 2 - 4) • (↑(-theta) : E₃)) := by
  have hn := (hasStrictFDerivAt_norm_sq p).hasFDerivAt
  have hne : ‖p‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  have hi := (hasFDerivAt_inv hne).comp p (hn.add_const 4)
  have hnum := ((c2J theta).toContinuousLinearMap.hasFDerivAt.const_smul
      (4 : ℝ)).add ((hn.sub_const 4).smul_const (↑(-theta) : E₃))
  have hd := hi.smul hnum
  have heq : (fun x : E₂ => ((chartAt E₂ theta).symm x : E₃)) =
      fun x => (‖x‖ ^ 2 + 4)⁻¹ •
        ((4 : ℝ) • c2J theta x + (‖x‖ ^ 2 - 4) • (↑(-theta) : E₃)) :=
    funext (xfV theta)
  have hv := congrArg (fun L : E₂ →L[ℝ] E₃ => L v) hd.fderiv
  rw [heq]
  convert hv using 1
  all_goals
    first
    | apply congrArg (fun f : E₂ → E₃ => fderiv ℝ f p v)
      funext x
      simp
    | simp [Pi.smul_apply, Pi.add_apply, zpow_neg,
        mul_comm, mul_assoc]
theorem gmv (theta : aZ) (p v w : E₂) :
    inner ℝ
      (fderiv ℝ (fun x : E₂ => ((chartAt E₂ theta).symm x : E₃)) p v)
      (fderiv ℝ (fun x : E₂ => ((chartAt E₂ theta).symm x : E₃)) p w) =
        (16 / (‖p‖ ^ 2 + 4) ^ 2) * inner ℝ v w := by
  have hnormal : inner ℝ (↑(-theta) : E₃) (↑(-theta) : E₃) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (-theta)]
    norm_num
  have horth (a : E₂) : inner ℝ (↑(-theta) : E₃) (c2J theta a) = 0 := by
    rw [real_inner_comm, pBH]
  have hne : ‖p‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  rw [pBI, pBI]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    (c2J theta).inner_map_map, pBH,
    horth, hnormal, real_inner_self_eq_norm_sq]
  rw [real_inner_comm v p, real_inner_comm w p]
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring
theorem gmu (theta : aZ) (p v w : E₂) :
    inner ℝ (E := E₃)
      (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1)
        ((chartAt E₂ theta).symm p) (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ theta).symm p v))
      (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1)
        ((chartAt E₂ theta).symm p) (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ theta).symm p w)) =
      (16 / (‖p‖ ^ 2 + 4) ^ 2) * inner ℝ v w := by
  let : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  have hp : p ∈ (chartAt E₂ theta).target := by
    change p ∈ (stereographic' 2 (-theta)).target
    simp
  have hc := mdifferentiableAt_atlas_symm (I := 𝓡 2) (chart_mem_atlas _ theta) hp
  have hi := (contMDiff_coe_sphere (n := 2) (m := ∞)
    ((chartAt E₂ theta).symm p)).mdifferentiableAt (by simp)
  have hpoint (z : E₂) :
      mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1)
        ((chartAt E₂ theta).symm p) (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ theta).symm p z) =
      fderiv ℝ (fun x : E₂ => ((chartAt E₂ theta).symm x : E₃)) p z := by
    have hcomp := mfderiv_comp p hi hc
    have hval := congrArg (fun L => L z) hcomp
    rw [mfderiv_eq_fderiv] at hval
    exact hval.symm
  rw [hpoint, hpoint]
  exact gmv theta p v w
theorem pBx (theta : aZ) (p : n6) :
    ab6 0 (chartAt E₂ theta) p =
      Matrix.diagonal ![(32 / (‖p.1‖ ^ 2 + 4) ^ 2 : ℝ),
        32 / (‖p.1‖ ^ 2 + 4) ^ 2, 1] := by
  ext i j
  change 2 * (1 - (0 : ℝ)) * inner ℝ (E := E₃)
      (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1)
        ((chartAt E₂ theta).symm p.1)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ theta).symm p.1
          (oK i).1))
      (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1)
        ((chartAt E₂ theta).symm p.1)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ theta).symm p.1
          (oK j).1)) +
      (oK i).2 * (oK j).2 = _
  rw [gmu]
  fin_cases i <;> fin_cases j <;>
    simp [oK, Matrix.diagonal,
      EuclideanSpace.basisFun, EuclideanSpace.inner_single_left] <;> ring
end PoincareMT.adY
end
section
set_option maxSynthPendingDepth 8
open scoped BigOperators
namespace PoincareMT.adY
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "C" => n6
noncomputable def aqK : E₃ ≃L[ℝ] C :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 1)).trans
    ((ContinuousLinearEquiv.refl ℝ E₂).prodCongr
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)))
theorem b1T (i : Fin 3) :
    aqK (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      oK i := by
  apply Prod.ext
  · apply PiLp.ext
    intro j
    fin_cases i <;> fin_cases j <;>
      simp [aqK, EuclideanSpace.finAddEquivProd,
        EuclideanSpace.sumEquivProd, PiLp.sumPiLpEquivProdLpPiLp,
        WithLp.prodContinuousLinearEquiv, WithLp.linearEquiv,
        oK, EuclideanSpace.basisFun_apply,
        EuclideanSpace.single, Pi.single_apply, finSumFinEquiv, Fin.addCases]
  · fin_cases i <;>
      simp [aqK, EuclideanSpace.finAddEquivProd,
        EuclideanSpace.sumEquivProd, PiLp.sumPiLpEquivProdLpPiLp,
        WithLp.prodContinuousLinearEquiv, WithLp.linearEquiv, PiLp.equivOfUnique,
        oK, EuclideanSpace.basisFun_apply,
        EuclideanSpace.single, Pi.single_apply, finSumFinEquiv, Fin.addCases]
theorem jR0 (f : C → ℝ) (c : C) (p v : E₃) :
    fderiv ℝ (fun q => f (aqK q + c)) p v =
      fderiv ℝ f (aqK p + c) (aqK v) := by
  change fderiv ℝ ((fun q => f (q + c)) ∘ aqK) p v = _
  rw [aqK.comp_right_fderiv, fderiv_comp_add_right]
  rfl
theorem xfx (f : C → ℝ) (c : C) (p u v : E₃) :
    fderiv ℝ (fun q => fderiv ℝ
      (fun z => f (aqK z + c)) q u) p v =
      fderiv ℝ (fun q => fderiv ℝ f q (aqK u))
        (aqK p + c) (aqK v) := by
  simp only [jR0]
  exact jR0 (fun q => fderiv ℝ f q (aqK u)) c p v
theorem jR1 {F : Type*} [Qd F] [Qh ℝ F]
    (T : E₃ →L[ℝ] F) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i : Fin 3, ‖T (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ ≤ K) :
    ‖T‖ ≤ 3 * K := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  apply T.opNorm_le_bound (by positivity)
  intro x
  calc
    ‖T x‖ = ‖∑ i : Fin 3, inner ℝ (b i) x • T (b i)‖ := by
      conv_lhs => rw [← b.sum_repr' x]
      simp only [map_sum, map_smul]
    _ ≤ ∑ i : Fin 3, ‖inner ℝ (b i) x • T (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖x‖ * K := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      apply mul_le_mul _ (h i) (norm_nonneg _) (norm_nonneg _)
      simpa only [b.norm_eq_one, one_mul] using norm_inner_le_norm (b i) x
    _ = 3 * K * ‖x‖ := by simp; ring
theorem jOb {F : Type*}
    [Qd F] [Qh ℝ F]
    (T : E₃ →L[ℝ] E₃ →L[ℝ] F) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j : Fin 3,
      ‖T (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ≤ K) :
    ‖T‖ ≤ 9 * K := by
  have hb := jR1 T (by positivity : 0 ≤ 3 * K)
    (fun i => jR1 _ hK (h i))
  nlinarith only [hb]
theorem pBA {F : Type*}
    [Qd F] [Qh ℝ F]
    (T : E₃ →L[ℝ] E₃ →L[ℝ] E₃ →L[ℝ] F) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j k : Fin 3,
      ‖T (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)
        (EuclideanSpace.basisFun (Fin 3) ℝ k)‖ ≤ K) :
    ‖T‖ ≤ 27 * K := by
  have hb := jR1 T (by positivity : 0 ≤ 9 * K)
    (fun i => jOb _ hK (h i))
  nlinarith only [hb]
theorem xfy {F : Type*}
    [Qd F] [Qh ℝ F]
    (T : E₃ →L[ℝ] E₃ →L[ℝ] E₃ →L[ℝ] E₃ →L[ℝ] F) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j k l : Fin 3,
      ‖T (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)
        (EuclideanSpace.basisFun (Fin 3) ℝ k) (EuclideanSpace.basisFun (Fin 3) ℝ l)‖ ≤ K) :
    ‖T‖ ≤ 81 * K := by
  have hb := jR1 T (by positivity : 0 ≤ 27 * K)
    (fun i => pBA _ hK (h i))
  nlinarith only [hb]
end PoincareMT.adY
end
section
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.adY
noncomputable def a3j : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1]
theorem flr (i : Fin 3) :
    1 / 2 ≤ a3j i ∧ a3j i ≤ 1 := by
  fin_cases i <;> norm_num [a3j]
theorem iqL {r : ℕ} (d : Fin 3 → ℝ) (a b : Fin r → Fin 3) :
    (∏ i, Matrix.diagonal d (a i) (b i)) = if a = b then ∏ i, d (a i) else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    simp [Matrix.diagonal]
  · rw [if_neg hab]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.diagonal, hi])
theorem cuO {r : ℕ}
    (theta : aZ) (s : ℝ) (T : (Fin r → Fin 3) → ℝ) :
    akP 0
        (chartAt (Qa ℝ (Fin 2)) theta)
        (chartAt (Qa ℝ (Fin 2)) theta theta, s) T =
      ∑ a, (∏ i, a3j (a i)) * (T a) ^ 2 := by
  classical
  unfold akP
  rw [xfP]
  change (∑ a, ∑ b, (∏ i, Matrix.diagonal a3j (a i) (b i)) * T a * T b) = _
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · rw [iqL, if_pos rfl]
    ring
  · intro b _ hba
    rw [iqL, if_neg (Ne.symm hba), zero_mul, zero_mul]
  · simp
theorem cl6 {r : ℕ}
    (theta : aZ) (s : ℝ) (T : (Fin r → Fin 3) → ℝ) :
    0 ≤ akP 0
      (chartAt (Qa ℝ (Fin 2)) theta)
      (chartAt (Qa ℝ (Fin 2)) theta theta, s) T := by
  rw [cuO]
  exact Finset.sum_nonneg fun a _ => mul_nonneg
    (Finset.prod_nonneg fun i _ => (by linarith [(flr (a i)).1]))
    (sq_nonneg _)
theorem xfQ (a : Fin 2 → Fin 3) :
    (1 / 4 : ℝ) ≤ ∏ i, a3j (a i) := by
  rw [Fin.prod_univ_two]
  have h₀ := (flr (a 0)).1
  have h₁ := (flr (a 1)).1
  nlinarith
theorem xfR
    (theta : aZ) (s : ℝ) (T : (Fin 2 → Fin 3) → ℝ) (a : Fin 2 → Fin 3) :
    (1 / 4 : ℝ) * (T a) ^ 2 ≤ akP 0
      (chartAt (Qa ℝ (Fin 2)) theta)
      (chartAt (Qa ℝ (Fin 2)) theta theta, s) T := by
  rw [cuO]
  apply (mul_le_mul_of_nonneg_right (xfQ a) (sq_nonneg _)).trans
  apply Finset.single_le_sum _ (Finset.mem_univ a)
  intro b _
  exact mul_nonneg
    (Finset.prod_nonneg fun i _ => (by linarith [(flr (b i)).1]))
    (sq_nonneg _)
theorem xfS
    (theta : aZ) (s : ℝ) (T : (Fin 2 → Fin 3) → ℝ) (a : Fin 2 → Fin 3) :
    |T a| ≤ 2 * Real.sqrt (akP 0
      (chartAt (Qa ℝ (Fin 2)) theta)
      (chartAt (Qa ℝ (Fin 2)) theta theta, s) T) := by
  have hn := cl6 theta s T
  have hbound := xfR theta s T a
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt hn]
  nlinarith
theorem xfT (B : abl)
    (order : ℕ) (z : e8) :
    akP 0 (chartAt (Qa ℝ (Fin 2)) z.1)
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
        (abt 0 (chartAt (Qa ℝ (Fin 2)) z.1) B 0
          (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)) ≤
      ah1 0 B order z := by
  unfold ah1
  apply Finset.single_le_sum (f := fun k =>
    akP 0 (chartAt (Qa ℝ (Fin 2)) z.1)
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
      (abt 0 (chartAt (Qa ℝ (Fin 2)) z.1) B k
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)))
  · intro k _
    exact cl6 z.1 z.2 _
  · exact Finset.mem_range.mpr (Nat.zero_lt_succ order)
theorem xfU (B : abl)
    (order : ℕ) (z : e8) (a b : Fin 3) :
    |vh B (chartAt (Qa ℝ (Fin 2)) z.1)
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a b -
      ab6 0 (chartAt (Qa ℝ (Fin 2)) z.1)
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a b| ≤
      2 * Real.sqrt (ah1 0 B order z) := by
  have h := xfS z.1 z.2
    (abt 0 (chartAt (Qa ℝ (Fin 2)) z.1) B 0
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)) ![a, b]
  apply le_trans ?_
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (xfT B order z))
      (by norm_num))
  simpa only [abt, Matrix.cons_val_zero,
    Matrix.cons_val_one] using h
theorem lTV {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {B : abl} (hB : acF epsilon 0 B)
    (z : e8) (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹) (a b : Fin 3) :
    |vh B (chartAt (Qa ℝ (Fin 2)) z.1)
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a b -
      ab6 0 (chartAt (Qa ℝ (Fin 2)) z.1)
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a b| ≤ 2 * epsilon := by
  obtain ⟨bound, hbound, nQ⟩ := hB.2
  have yT := Real.sqrt_le_sqrt ((nQ z hz).trans hbound.le)
  rw [Real.sqrt_sq hepsilon.le] at yT
  exact (xfU B _ z a b).trans
    (mul_le_mul_of_nonneg_left yT (by norm_num))
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Bundle ENNReal
open MeasureTheory
namespace PoincareMT.adY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
noncomputable def dcQ (g : RiemannianMetric n M) (gamma : ℝ → M)
    (t : ℝ) : ℝ :=
  g.cV (gamma t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma t 1)
theorem xjY (g : RiemannianMetric n M) (gamma : ℝ → M) (t : ℝ) :
    0 ≤ dcQ g gamma t := Real.sqrt_nonneg _
theorem pDw (g : RiemannianMetric n M) {gamma : ℝ → M}
    (kN : Qz 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma) :
    Qu (dcQ g gamma) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qm (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  have hunit : Qz 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (fun t : ℝ =>
      (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hv : Qu (fun t : ℝ =>
      (⟨gamma t, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma t 1⟩ : TangentBundle (𝓡 n) M)) :=
    (kN.continuous_tangentMap le_rfl).comp hunit.continuous
  exact (hv.inner_bundle hv).sqrt
theorem iqO (g : RiemannianMetric n M) {gamma : ℝ → M}
    (kN : Qz 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma) {a b : ℝ} (hab : a ≤ b) :
    g.pathELength gamma a b = ENNReal.ofReal (∫ t in a..b, dcQ g gamma t) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.pathELength (𝓡 n) gamma a b = _
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  calc
    _ = ∫⁻ t in Set.Icc a b, ENNReal.ofReal (dcQ g gamma t) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t _
      dsimp only
      erw [← ofReal_norm, norm_eq_sqrt_real_inner]
      rfl
    _ = ENNReal.ofReal (∫ t in Set.Icc a b, dcQ g gamma t) := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal
        (pDw g kN).integrableOn_Icc
        (Filter.Eventually.of_forall (xjY g gamma))
    _ = _ := by
      rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology BigOperators
open Poincare.Analysis.Calculus
namespace PoincareMT.M32
variable {E F G H : Type*}
  [Qd E] [Qh ℝ E]
  [Qd F] [Qh ℝ F]
  [Qd G] [Qh ℝ G]
  [Qd H] [Qh ℝ H]
private theorem xXm
    (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} {x : E}
    (hf : Ql ℝ ∞ f x) (hg : Ql ℝ ∞ g x) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => B (f y) (g y)) x‖ ≤
      ‖B‖ * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j f x‖ * ‖iteratedFDeriv ℝ (m - j) g x‖ := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (m : ℕ∞ω))
    (by exact_mod_cast le_top) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (m : ℕ∞ω))
    (by exact_mod_cast le_top) (by simp)
  obtain ⟨v, hv, hvo, hxv⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear
    (hfs.mono (fun _ hy => (hv hy).1)) (hgt.mono (fun _ hy => (hv hy).2))
    hvo.uniqueDiffOn hxv (le_refl (m : ℕ∞ω))
  simpa only [iteratedFDerivWithin_of_isOpen _ hvo hxv] using h
private theorem pQ7
    (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} {x : E}
    (hf : Ql ℝ ∞ f x) (hg : Ql ℝ ∞ g x) (m : ℕ)
    {A D : ℝ} (hA : 0 ≤ A)
    (aO6 : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (bq4 : ∀ j ≤ m, ‖iteratedFDeriv ℝ j g x‖ ≤ D) :
    ‖iteratedFDeriv ℝ m (fun y => B (f y) (g y)) x‖ ≤
      ‖B‖ * (2 : ℝ) ^ m * A * D := by
  apply (xXm B hf hg m).trans
  calc
    _ ≤ ‖B‖ * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A * D := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (aO6 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (by positivity))
        (bq4 (m - j) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = ‖B‖ * (2 : ℝ) ^ m * A * D := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hsum : (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ)) = 2 ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      rw [hsum]
      ring
private noncomputable def fVS :
    (F →L[ℝ] G →L[ℝ] H) →L[ℝ] (E →L[ℝ] F) →L[ℝ] G →L[ℝ] E →L[ℝ] H :=
  (ContinuousLinearMap.compL ℝ (E →L[ℝ] F) (E →L[ℝ] G →L[ℝ] H)
      (G →L[ℝ] E →L[ℝ] H)
      (ContinuousLinearMap.flipₗᵢ ℝ E G H).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousLinearMap.compL ℝ E F (G →L[ℝ] H))
private theorem lPS (b : F →L[ℝ] G →L[ℝ] H) (A : E →L[ℝ] F) :
    fVS b A = (b.comp A).flip := rfl
private theorem lPT
    {I : Type*} [Qd I] [Qh ℝ I]
    (op₁ : F →L[ℝ] G →L[ℝ] H) (op₂ : H →L[ℝ] G →L[ℝ] I)
    (m : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → F) (d : E → G) (x : E),
      Ql ℝ ∞ f x → Ql ℝ ∞ d x →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j d x‖ ≤ D) →
      ∀ A : ℝ, 0 ≤ A → (∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ A) →
      ‖iteratedFDeriv ℝ m (fun y => op₂ (op₁ (f y) (d y)) (d y)) x‖ ≤ C * A := by
  let C₁ : ℝ := ‖op₁‖ * 2 ^ m * D
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨‖op₂‖ * 2 ^ m * C₁ * D, by positivity, ?_⟩
  intro f d x hf hd cTa A hA aO6
  have fO : Ql ℝ ∞ (fun y => op₁ (f y) (d y)) x :=
    op₁.isBoundedBilinearMap.contDiff.contDiffAt.comp x (hf.prodMk hd)
  have dEz (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (fun y => op₁ (f y) (d y)) x‖ ≤ C₁ * A := by
    have hb := pQ7 op₁ hf hd j hA
      (fun l hl => aO6 l (hl.trans hj)) (fun l hl => cTa l (hl.trans hj))
    calc
      _ ≤ ‖op₁‖ * 2 ^ j * A * D := hb
      _ ≤ ‖op₁‖ * 2 ^ m * A * D := by
        gcongr
        norm_num
      _ = C₁ * A := by dsimp [C₁]; ring
  have hb := pQ7 op₂ fO hd m
    (mul_nonneg hC₁ hA) dEz cTa
  exact hb.trans_eq (by ring)
theorem dEs (m : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → F) (B : F → F →L[ℝ] F →L[ℝ] G) (x : E),
      Ql ℝ ∞ f x → Ql ℝ ∞ B (f x) →
      (∀ j ≤ m + 1, ‖iteratedFDeriv ℝ j f x‖ ≤ D) →
      ∀ A : ℝ, 0 ≤ A →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j B (f x)‖ ≤ A) →
      ‖iteratedFDeriv ℝ m (fun y => (B (f y)).bilinearComp
        (fderiv ℝ f y) (fderiv ℝ f y)) x‖ ≤ C * A := by
  let op₁ := fVS (E := E) (F := F) (G := F) (H := G)
  let op₂ := fVS (E := E) (F := F) (G := E) (H := G)
  have hop (b : F →L[ℝ] F →L[ℝ] G) (A : E →L[ℝ] F) :
      op₂ (op₁ b A) A = b.bilinearComp A A := by
    simp only [op₁, op₂, lPS, ContinuousLinearMap.bilinearComp]
  let C₀ : ℝ := m.factorial * D ^ m
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  obtain ⟨C, hC, hbound⟩ := lPT
    (E := E) (F := F →L[ℝ] F →L[ℝ] G) (G := E →L[ℝ] F)
    (H := F →L[ℝ] E →L[ℝ] G) (I := E →L[ℝ] E →L[ℝ] G) op₁ op₂ m hD0
  refine ⟨C * C₀, mul_nonneg hC hC₀, ?_⟩
  intro f B x hf hB aO6 A hA bfW
  have hc := hB.comp x hf
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have fVT (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (B ∘ f) x‖ ≤ C₀ * A := by
    have hb := cyN hf hB j
      (fun l hl => bfW l (hl.trans hj))
      (fun l hl hlm => (aO6 l (by omega)).trans
        (le_self_pow₀ hD (Nat.ne_of_gt hl)))
    calc
      _ ≤ j.factorial * A * D ^ j := hb
      _ ≤ m.factorial * A * D ^ m := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hA)
          (pow_le_pow_right₀ hD hj) (pow_nonneg hD0 _) (by positivity)
      _ = C₀ * A := by dsimp [C₀]; ring
  have cTa (j : ℕ) (hj : j ≤ m) : ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖ ≤ D := by
    rw [norm_iteratedFDeriv_fderiv]
    exact aO6 (j + 1) (by omega)
  have hb := hbound (B ∘ f) (fderiv ℝ f) x hc hd cTa (C₀ * A)
    (mul_nonneg hC₀ hA) fVT
  simpa only [Function.comp_apply, hop, mul_assoc] using hb
end PoincareMT.M32
end
section
open Filter
open scoped ContDiff Topology BigOperators
open Poincare.Analysis.Calculus
namespace PoincareMT.M32
theorem lNt
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [Qd E] [Qh 𝕜 E]
    [Qd F] [Qh 𝕜 F]
    {f : E → F} {x : E} (hf : Ql 𝕜 ∞ f x) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ j ≤ N,
      ‖iteratedFDeriv 𝕜 j f y‖ ≤ C := by
  let B : Fin (N + 1) → ℝ := fun j => ‖iteratedFDeriv 𝕜 j f x‖ + 1
  have hB (j : Fin (N + 1)) : 0 ≤ B j := by dsimp [B]; positivity
  have hlocal (j : Fin (N + 1)) :
      ∀ᶠ y in 𝓝 x, ‖iteratedFDeriv 𝕜 j f y‖ ≤ B j := by
    have hc := (hf.continuousAt_iteratedFDeriv (k := j)
      (by exact_mod_cast le_top)).norm
    filter_upwards [hc.tendsto.eventually
      (isOpen_Iio.mem_nhds (lt_add_one ‖iteratedFDeriv 𝕜 j f x‖))] with y hy
    exact hy.le
  refine ⟨1 + ∑ j : Fin (N + 1), B j, ?_, ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hB j)
  · have hall : ∀ᶠ y in 𝓝 x, ∀ j : Fin (N + 1),
        ‖iteratedFDeriv 𝕜 j f y‖ ≤ B j := eventually_all.mpr hlocal
    filter_upwards [hall] with y hy j hj
    let l : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (hy l).trans ((Finset.single_le_sum
      (fun i _ => hB i) (Finset.mem_univ l)).trans (le_add_of_nonneg_left zero_le_one))
theorem lNv
    {E F G : Type*}
    [Qd E] [Qh ℝ E]
    [Qd F] [Qh ℝ F]
    [Qd G] [Qh ℝ G]
    (N : ℕ) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : E → F) (g : F → G) (x : E),
      Ql ℝ ∞ f x → Ql ℝ ∞ g (f x) →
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
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T3Space M]
theorem x3i (g : RiemannianMetric n M)
    {A : Set M} (hA : Qr A) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : Set M, Qr K ∧
      ∀ p ∈ A, g.ball p δ ⊆ K := by
  let : Jg M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qm (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jc M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  obtain ⟨K, hK, hAK⟩ := exists_compact_superset hA
  obtain ⟨ε, hε, hεK⟩ :=
    (hA.nhdsSet_basis_uniformity uniformity_basis_edist).mem_iff.mp
      (isOpen_interior.mem_nhdsSet.mpr hAK)
  obtain ⟨δ, _, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  refine ⟨δ, ENNReal.ofReal_pos.mp hδ, K, hK, ?_⟩
  intro p hp q hq
  apply interior_subset (hεK ?_)
  exact mem_iUnion₂_of_mem hp (hq.trans hδε)
theorem x3j (g : RiemannianMetric n M)
    (p : M) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {A B : Set M} (hball : g.ball p r ⊆ A)
    (ad6 : ∀ z ∈ A, g.ball z δ ⊆ B) :
    g.ball p (r + δ) ⊆ B := by
  intro q hq
  by_cases hqr : q ∈ g.ball p r
  · apply ad6 q (hball hqr)
    change g.edist q q < ENNReal.ofReal δ
    simpa only [edist, Manifold.riemannianEDist_self] using ENNReal.ofReal_pos.mpr hδ
  · have hfinite : g.edist p q ≠ ⊤ := ne_top_of_lt ((show
        g.edist p q < ENNReal.ofReal (r + δ) from hq).trans_le le_top)
    have hd : (g.edist p q).toReal < r + δ := ENNReal.toReal_lt_of_lt_ofReal hq
    have hrd : r ≤ (g.edist p q).toReal := by
      have hh : ENNReal.ofReal r ≤ g.edist p q := le_of_not_gt hqr
      exact (ENNReal.ofReal_le_iff_le_toReal hfinite).mp hh
    obtain ⟨a, ha, har⟩ := exists_between
      (max_lt hr (show (g.edist p q).toReal - δ < r by linarith))
    have ha0 : 0 < a := (le_max_left _ _).trans_lt ha
    have o8 : 0 < δ - ((g.edist p q).toReal - a) := by
      have := (le_max_right (0 : ℝ) ((g.edist p q).toReal - δ)).trans_lt ha
      linarith
    obtain ⟨z, hzp, l5n, hzq⟩ := g.g93 p q hfinite
      ha0 (half_pos o8) (har.trans_le hrd)
    have hz : z ∈ g.ball p r := by
      change g.edist p z < ENNReal.ofReal r
      rw [hzp]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr har
    apply ad6 z (hball hz)
    change g.edist z q < ENNReal.ofReal δ
    rw [← ENNReal.ofReal_toReal l5n]
    apply (ENNReal.ofReal_lt_ofReal_iff hδ).mpr
    linarith
theorem x2T (g : RiemannianMetric n M)
    {A : Set M} (hA : Qr A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : M, ∀ r : ℝ, 0 < r → g.ball p r ⊆ A →
      Qr (closure (g.ball p (r + δ))) := by
  obtain ⟨δ, hδ, K, hK, ad6⟩ := g.x3i hA
  refine ⟨δ, hδ, ?_⟩
  intro p r hr hball
  exact hK.of_isClosed_subset isClosed_closure
    (closure_minimal (g.x3j p hr hδ hball ad6) hK.isClosed)
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T3Space M]
theorem l5f
    (g h : RiemannianMetric n M) (p : M) {r R C : ℝ}
    (_hR : 0 < R) (hC : 0 < C) (hrR : C * r ≤ R)
    (hbound : ∀ x, g.edist p x ≤ ENNReal.ofReal R →
      ∀ v : Qb (𝓡 n) x, g.cV x v ≤ C * h.cV x v) :
    h.ball p r ⊆ g.ball p R := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qm (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jc M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  intro q hq
  by_contra hqg
  have hqR : ENNReal.ofReal R ≤ g.edist p q := le_of_not_gt hqg
  obtain ⟨γ, h0, h1, hγ, hlen⟩ :
      ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = q ∧
        Qz 𝓘(ℝ, ℝ) (𝓡 n) 1 γ ∧
        h.pathELength γ 0 1 < ENNReal.ofReal r := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨h.toRiemannianMetric⟩
    obtain ⟨γ, h0, h1, hγ, hlen, _⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hq zero_lt_one
    exact ⟨γ, h0, h1, hγ, hlen⟩
  have hd : Qu (fun s : ℝ => g.edist p (γ s)) :=
    continuous_const.edist hγ.continuous
  have hzero : g.edist p (γ 0) = 0 := by
    rw [h0]
    exact Manifold.riemannianEDist_self
  have hroot : (Icc (0 : ℝ) 1 ∩ {s | g.edist p (γ s) = ENNReal.ofReal R}).Nonempty := by
    obtain ⟨s, hs, heq⟩ := intermediate_value_Icc zero_le_one hd.continuousOn
      (show ENNReal.ofReal R ∈ Icc (g.edist p (γ 0)) (g.edist p (γ 1)) from by
        rw [hzero, h1]
        exact ⟨bot_le, hqR⟩)
    exact ⟨s, hs, heq⟩
  have hcompact : Qr (Icc (0 : ℝ) 1 ∩
      {s | g.edist p (γ s) = ENNReal.ofReal R}) :=
    isCompact_Icc.inter_right (isClosed_eq hd continuous_const)
  obtain ⟨u, hu, g7j⟩ := hcompact.exists_isMinOn hroot continuous_id.continuousOn
  have b8U : ∀ s ∈ Icc (0 : ℝ) u, g.edist p (γ s) ≤ ENNReal.ofReal R := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hsu
    · exact hu.2.le
    · by_contra hbad
      have hRs : ENNReal.ofReal R ≤ g.edist p (γ s) := (lt_of_not_ge hbad).le
      obtain ⟨v, hv, biB⟩ := intermediate_value_Icc hs.1 hd.continuousOn
        (show ENNReal.ofReal R ∈ Icc (g.edist p (γ 0)) (g.edist p (γ s)) from by
          rw [hzero]
          exact ⟨bot_le, hRs⟩)
      have huv := g7j ⟨⟨hv.1, hv.2.trans (hs.2.trans hu.1.2)⟩, biB⟩
      exact not_le_of_gt (hv.2.trans_lt hsu) huv
  have uj := h.dxh g γ 0 u C hC.le
    (fun s hs => hbound (γ s) (b8U s hs))
  have l5g : g.edist p (γ u) ≤ g.pathELength γ 0 u :=
    Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn h0 rfl hu.1.1
  have x2E : h.pathELength γ 0 u ≤ h.pathELength γ 0 1 := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨h.toRiemannianMetric⟩
    exact Manifold.pathELength_mono le_rfl hu.1.2
  have hstrict : ENNReal.ofReal C * h.pathELength γ 0 u <
      ENNReal.ofReal (C * r) := by
    rw [ENNReal.ofReal_mul hC.le]
    exact ENNReal.mul_lt_mul_right (ne_of_gt (ENNReal.ofReal_pos.mpr hC))
      ENNReal.ofReal_ne_top (x2E.trans_lt hlen)
  have eMB := ((l5g.trans uj).trans_lt hstrict).trans_le
    (ENNReal.ofReal_le_ofReal hrR)
  exact (not_lt_of_ge hu.2.ge) eMB
theorem x2F
    (g h : RiemannianMetric n M) (p : M) {r R C : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hrR : C * r ≤ R)
    (hcompact : Qr (closure (g.ball p R)))
    (hbound : ∀ x, g.edist p x ≤ ENNReal.ofReal R →
      ∀ v : Qb (𝓡 n) x, g.cV x v ≤ C * h.cV x v) :
    Qr (closure (h.ball p r)) := by
  exact hcompact.of_isClosed_subset isClosed_closure (closure_mono
    (g.l5f h p hR hC hrR hbound))
end PoincareMT.RiemannianMetric
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
theorem wOl
    {E : Type*} [Qd E] [Qs ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (H : sphere (0 : E) 1 × ℝ → E)
    (hH : Qp ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) 1 H
      (univ ×ˢ Ioo (-1 : ℝ) 1))
    (hinj : ∀ p ∈ univ ×ˢ Ioo (-1 : ℝ) 1,
      Function.Injective (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) H p))
    (heven : ∀ p ∈ univ ×ˢ Ioo (-1 : ℝ) 1, H (-p.1, p.2) = H p)
    (hconnected : IsPreconnected (sphere (0 : E) 1))
    (hdim : Odd (Module.finrank ℝ E)) {a : E} (ha : ‖a‖ = 1) : False := by
  classical
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  let a' : ({0}ᶜ : Set E) := ⟨a, ha0⟩
  let : Nonempty ({0}ᶜ : Set E) := ⟨a'⟩
  have cJI : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  let := cJI.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := cJI.isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓘(ℝ, E)) (n := ∞)
  let c := extChartAt 𝓘(ℝ, E) a'
  let g := eUa ∘ c.symm
  let f := H ∘ g
  let U : Set E := {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 2}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hnonzero (x : E) (hx : x ∈ U) : x ∈ ({0}ᶜ : Set E) := by
    have hpos : 0 < ‖x‖ := lt_trans (by norm_num) hx.1
    exact norm_pos_iff.mp hpos
  have hval (x : E) (hx : x ∈ U) : (c.symm x : E) = x :=
    pwc isOpen_compl_singleton a' x (hnonzero x hx)
  have abH (x : E) (hx : x ∈ U) : -x ∈ U := by
    simpa only [U, mem_ofPred_eq, norm_neg] using hx
  have aa9 (x : E) (hx : x ∈ U) : g x ∈ univ ×ˢ Ioo (-1 : ℝ) 1 := by
    refine ⟨mem_univ _, ?_⟩
    change -1 < ‖(c.symm x : E)‖ - 1 ∧ ‖(c.symm x : E)‖ - 1 < 1
    rw [hval x hx]
    constructor <;> linarith [hx.1, hx.2]
  have hc (x : E) (hx : x ∈ U) :
      Qj 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm x :=
    ise isOpen_compl_singleton a' x (hnonzero x hx)
  have hg (x : E) (hx : x ∈ U) :
      Qj 𝓘(ℝ, E) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ g x :=
    (lPM (n := n) (c.symm x)).comp x (hc x hx)
  have hh (x : E) (hx : x ∈ U) :
      Qj ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) 1 H (g x) :=
    (hH (g x) (aa9 x hx)).contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds (aa9 x hx))
  have hf : Qo ℝ 1 f U := by
    intro x hx
    exact ((hh x hx).comp x ((hg x hx).of_le (by simp))).contDiffAt.contDiffWithinAt
  have hfinj (x : E) (hx : x ∈ U) : Function.Injective (fderiv ℝ f x) := by
    have hcg := mfderiv_comp x
      ((lPM (n := n) (m := ∞) (c.symm x)).mdifferentiableAt
        (by simp))
      ((hc x hx).mdifferentiableAt (by simp))
    have hcf := mfderiv_comp x ((hh x hx).mdifferentiableAt (by simp))
      ((hg x hx).mdifferentiableAt (by simp))
    change Function.Injective (fderiv ℝ (H ∘ g) x)
    rw [← mfderiv_eq_fderiv, hcf]
    apply (hinj (g x) (aa9 x hx)).comp
    change Function.Injective
      (mfderiv 𝓘(ℝ, E) ((𝓡 n).prod 𝓘(ℝ, ℝ))
        (eUa ∘ c.symm) x)
    rw [hcg, fVH isOpen_compl_singleton a' x (hnonzero x hx)]
    exact (wYm (n := n) (c.symm x)).comp
      (Function.injective_id)
  have hK : sphere (0 : E) 1 ⊆ U := by
    intro x hx
    have hxnorm : ‖x‖ = 1 := by simpa using hx
    change 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 2
    rw [hxnorm]
    norm_num
  have haK : a ∈ sphere (0 : E) 1 := by simpa using ha
  have wYn : -a ∈ sphere (0 : E) 1 := by simpa using ha
  have h5Z : (fun x => f (-x)) =ᶠ[𝓝 a] f := by
    filter_upwards [hU.mem_nhds (hK haK)] with x hx
    have ads : g (-x) = (-(g x).1, (g x).2) := by
      apply Prod.ext
      · apply Subtype.ext
        change ‖(c.symm (-x) : E)‖⁻¹ • (c.symm (-x) : E) =
          -(‖(c.symm x : E)‖⁻¹ • (c.symm x : E))
        rw [hval (-x) (abH x hx), hval x hx, norm_neg, smul_neg]
      · change ‖(c.symm (-x) : E)‖ - 1 = ‖(c.symm x : E)‖ - 1
        rw [hval (-x) (abH x hx), hval x hx, norm_neg]
    change H (g (-x)) = H (g x)
    rw [ads]
    exact heven (g x) (aa9 x hx)
  obtain ⟨x, hx, fVR⟩ := wYo
    hU hconnected hK haK wYn hf hdim h5Z
  exact fVR (hfinj x (hK hx))
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped ContDiff Topology BigOperators
namespace Poincare.Analysis.Calculus
variable {E F G H : Type*}
  [Qd E] [Qh ℝ E]
  [Qd F] [Qh ℝ F]
  [Qd G] [Qh ℝ G]
  [Qd H] [Qh ℝ H]
private theorem fGD
    (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} {x : E}
    (hf : Ql ℝ ∞ f x) (hg : Ql ℝ ∞ g x) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => B (f y) (g y)) x‖ ≤
      ‖B‖ * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j f x‖ * ‖iteratedFDeriv ℝ (m - j) g x‖ := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (m : ℕ∞ω))
    (by exact_mod_cast le_top) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (m : ℕ∞ω))
    (by exact_mod_cast le_top) (by simp)
  obtain ⟨v, hv, hvo, hxv⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear
    (hfs.mono (fun _ hy => (hv hy).1)) (hgt.mono (fun _ hy => (hv hy).2))
    hvo.uniqueDiffOn hxv (le_refl (m : ℕ∞ω))
  simpa only [iteratedFDerivWithin_of_isOpen _ hvo hxv] using h
theorem fVJ
    (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} {x : E}
    (hf : Ql ℝ ∞ f x) (hg : Ql ℝ ∞ g x) (m : ℕ)
    {A D : ℝ} (hA : 0 ≤ A)
    (aO6 : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (bq4 : ∀ j ≤ m, ‖iteratedFDeriv ℝ j g x‖ ≤ D) :
    ‖iteratedFDeriv ℝ m (fun y => B (f y) (g y)) x‖ ≤
      ‖B‖ * (2 : ℝ) ^ m * A * D := by
  apply (fGD B hf hg m).trans
  calc
    _ ≤ ‖B‖ * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A * D := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (aO6 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (by positivity))
        (bq4 (m - j) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = ‖B‖ * (2 : ℝ) ^ m * A * D := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hsum : (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ)) = 2 ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      rw [hsum]
      ring
private noncomputable def fVS :
    (F →L[ℝ] G →L[ℝ] H) →L[ℝ] (E →L[ℝ] F) →L[ℝ] G →L[ℝ] E →L[ℝ] H :=
  (ContinuousLinearMap.compL ℝ (E →L[ℝ] F) (E →L[ℝ] G →L[ℝ] H)
      (G →L[ℝ] E →L[ℝ] H)
      (ContinuousLinearMap.flipₗᵢ ℝ E G H).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousLinearMap.compL ℝ E F (G →L[ℝ] H))
private theorem lPS (b : F →L[ℝ] G →L[ℝ] H) (A : E →L[ℝ] F) :
    fVS b A = (b.comp A).flip := rfl
private theorem lPT
    {I : Type*} [Qd I] [Qh ℝ I]
    (op₁ : F →L[ℝ] G →L[ℝ] H) (op₂ : H →L[ℝ] G →L[ℝ] I)
    (m : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → F) (d : E → G) (x : E),
      Ql ℝ ∞ f x → Ql ℝ ∞ d x →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j d x‖ ≤ D) →
      ∀ A : ℝ, 0 ≤ A → (∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ A) →
      ‖iteratedFDeriv ℝ m (fun y => op₂ (op₁ (f y) (d y)) (d y)) x‖ ≤ C * A := by
  let C₁ : ℝ := ‖op₁‖ * 2 ^ m * D
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨‖op₂‖ * 2 ^ m * C₁ * D, by positivity, ?_⟩
  intro f d x hf hd cTa A hA aO6
  have fO : Ql ℝ ∞ (fun y => op₁ (f y) (d y)) x :=
    op₁.isBoundedBilinearMap.contDiff.contDiffAt.comp x (hf.prodMk hd)
  have dEz (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (fun y => op₁ (f y) (d y)) x‖ ≤ C₁ * A := by
    have hb := fVJ op₁ hf hd j hA
      (fun l hl => aO6 l (hl.trans hj)) (fun l hl => cTa l (hl.trans hj))
    calc
      _ ≤ ‖op₁‖ * 2 ^ j * A * D := hb
      _ ≤ ‖op₁‖ * 2 ^ m * A * D := by
        gcongr
        norm_num
      _ = C₁ * A := by dsimp [C₁]; ring
  have hb := fVJ op₂ fO hd m
    (mul_nonneg hC₁ hA) dEz cTa
  exact hb.trans_eq (by ring)
theorem dEs (m : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → F) (B : F → F →L[ℝ] F →L[ℝ] G) (x : E),
      Ql ℝ ∞ f x → Ql ℝ ∞ B (f x) →
      (∀ j ≤ m + 1, ‖iteratedFDeriv ℝ j f x‖ ≤ D) →
      ∀ A : ℝ, 0 ≤ A →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j B (f x)‖ ≤ A) →
      ‖iteratedFDeriv ℝ m (fun y => (B (f y)).bilinearComp
        (fderiv ℝ f y) (fderiv ℝ f y)) x‖ ≤ C * A := by
  let op₁ := fVS (E := E) (F := F) (G := F) (H := G)
  let op₂ := fVS (E := E) (F := F) (G := E) (H := G)
  have hop (b : F →L[ℝ] F →L[ℝ] G) (A : E →L[ℝ] F) :
      op₂ (op₁ b A) A = b.bilinearComp A A := by
    simp only [op₁, op₂, lPS, ContinuousLinearMap.bilinearComp]
  let C₀ : ℝ := m.factorial * D ^ m
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  obtain ⟨C, hC, hbound⟩ := lPT (E := E) op₁ op₂ m hD0
  refine ⟨C * C₀, mul_nonneg hC hC₀, ?_⟩
  intro f B x hf hB aO6 A hA bfW
  have hc := hB.comp x hf
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have fVT (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (B ∘ f) x‖ ≤ C₀ * A := by
    have hb := cyN hf hB j
      (fun l hl => bfW l (hl.trans hj))
      (fun l hl hlm => (aO6 l (by omega)).trans
        (le_self_pow₀ hD (Nat.ne_of_gt hl)))
    calc
      _ ≤ j.factorial * A * D ^ j := hb
      _ ≤ m.factorial * A * D ^ m := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hA)
          (pow_le_pow_right₀ hD hj) (pow_nonneg hD0 _) (by positivity)
      _ = C₀ * A := by dsimp [C₀]; ring
  have cTa (j : ℕ) (hj : j ≤ m) : ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖ ≤ D := by
    rw [norm_iteratedFDeriv_fderiv]
    exact aO6 (j + 1) (by omega)
  have hb := hbound (B ∘ f) (fderiv ℝ f) x hc hd cTa (C₀ * A)
    (mul_nonneg hC₀ hA) fVT
  simpa only [Function.comp_apply, hop, mul_assoc] using hb
end Poincare.Analysis.Calculus
end
section
open Set Metric
open scoped Manifold ContDiff RealInnerProductSpace
variable {E : Type*} [Qd E] [Qs ℝ E]
theorem isM {m : ℕ∞ω} :
    Qw ℝ m (fun z : E × (E × ℝ) =>
      (stereoInvFunAux z.1 z.2.1, z.2.2)) :=
  ((wYQ (E := E)).comp
    (contDiff_fst.prodMk contDiff_snd.fst)).prodMk contDiff_snd.snd
theorem lPU [FiniteDimensional ℝ E]
    (R S : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : E) (z : E × ℝ),
      ‖v‖ ≤ 1 → ‖z.1‖ ≤ R → z.2 ∈ Icc (-S) S →
      ‖iteratedFDeriv ℝ m (fun y : E × ℝ =>
        (stereoInvFunAux v y.1, y.2)) z‖ ≤ C := by
  have hc := ((isM (E := E) (m := ∞)).contDiffOn
    (s := (univ : Set E) ×ˢ (univ : Set (E × ℝ)))).c2C
      isOpen_univ m
  have hcompact := (isCompact_closedBall (0 : E) 1).prod
    ((isCompact_closedBall (0 : E) R).prod (isCompact_Icc (a := -S) (b := S)))
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
    (hc.continuousOn.mono (fun _ _ => ⟨mem_univ _, mem_univ _⟩))
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro v z hv hz hs
  apply (hC (v, z) ?_).trans (le_max_left _ _)
  exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hv,
    by simpa only [mem_closedBall, dist_zero_right] using hz, hs⟩
theorem lNu [FiniteDimensional ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (R S : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : sphere (0 : E) 1,
      ∀ x : Qa ℝ (Fin n) × ℝ,
        ‖x.1‖ ≤ R → x.2 ∈ Icc (-S) S →
        ‖iteratedFDeriv ℝ m (fun y : Qa ℝ (Fin n) × ℝ =>
          (((chartAt (Qa ℝ (Fin n)) q).symm y.1 : E), y.2)) x‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := lPU (E := E) R S m
  refine ⟨C, hC, ?_⟩
  intro q x hx hs
  let v : sphere (0 : E) 1 := -q
  let U : (ℝ ∙ (v : E))ᗮ ≃ₗᵢ[ℝ] Qa ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v)).repr
  let L : Qa ℝ (Fin n) →ₗᵢ[ℝ] E :=
    (ℝ ∙ (v : E))ᗮ.subtypeₗᵢ.comp U.symm.toLinearIsometry
  let A : (Qa ℝ (Fin n) × ℝ) →L[ℝ] (E × ℝ) :=
    L.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ)
  have heq : (fun y : Qa ℝ (Fin n) × ℝ =>
      (((chartAt (Qa ℝ (Fin n)) q).symm y.1 : E), y.2)) =
      (fun y : E × ℝ => (stereoInvFunAux (v : E) y.1, y.2)) ∘ A := by
    funext y
    apply Prod.ext _ rfl
    change ((stereographic' n v).symm y.1 : E) = stereoInvFunAux (v : E) (L y.1)
    simpa [stereoInvFunAux, smul_add, L, U] using stereographic'_symm_apply v y.1
  have hA : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖(L y.1, y.2)‖ ≤ 1 * ‖y‖
    simp only [Prod.norm_def, L.norm_map, one_mul, le_refl]
  have hreg : Qw ℝ ∞ (fun y : E × ℝ =>
      (stereoInvFunAux (v : E) y.1, y.2)) :=
    isM.comp (contDiff_const.prodMk contDiff_id)
  rw [heq]
  apply (A.fVg
    (hreg.contDiffAt.of_le (by exact_mod_cast le_top))).trans
  have hbase := hb (v : E) (A x) (norm_eq_of_mem_sphere v).le
    ((L.norm_map x.1).trans_le hx) hs
  exact (mul_le_mul hbase (pow_le_pow_left₀ (norm_nonneg _) hA m)
    (pow_nonneg (norm_nonneg _) _) hC).trans_eq (by rw [one_pow, mul_one])
end
section
open Set
theorem wWd
    {E : ℕ → ℝ → ℝ} {a b C M : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i, Qi (E (i + 1)) (Icc a b))
    (hd : ∀ i t, t ∈ Ioo a b → Qy ℝ (E (i + 1)) t)
    (oC : ∀ i, E (i + 1) a = 0)
    (hn : ∀ i t, t ∈ Icc a b → 0 ≤ E (i + 1) t)
    (hb : ∀ i t, t ∈ Icc a b → E i t ≤ M)
    (hr : ∀ n t, t ∈ Ioo a b →
      deriv (E (n + 1)) t ≤ C * (E n t + E (n + 1) t + E (n + 2) t)) :
    ∀ j t, t ∈ Icc a b →
      E (j + 1) t ≤ M * (1 / 2 : ℝ) ^ (j + 1) * Real.exp (9 * C * (t - a)) := by
  let A : ℕ → ℝ → ℝ := fun i => if i = 0 then fun _ => M else E i
  have hAc (i) : Qi (A i) (Icc a b) := by
    cases i with
    | zero => exact continuousOn_const
    | succ i => simpa only [A, Nat.succ_ne_zero, if_false] using hc i
  have hAd (i) (t) (ht : t ∈ Ioo a b) : Qy ℝ (A i) t := by
    cases i with
    | zero => exact differentiableAt_const M
    | succ i => simpa only [A, Nat.succ_ne_zero, if_false] using hd i t ht
  have hAn (i) (t) (ht : t ∈ Icc a b) : 0 ≤ A i t := by
    cases i with
    | zero => exact (hn 0 t ht).trans (hb 1 t ht)
    | succ i => simpa only [A, Nat.succ_ne_zero, if_false] using hn i t ht
  have hAb (i) (t) (ht : t ∈ Icc a b) : A i t ≤ M := by
    by_cases hi : i = 0
    · simp only [A, hi, if_pos rfl, le_refl]
    · simpa only [A, if_neg hi] using hb i t ht
  have hAr (n) (t) (ht : t ∈ Ioo a b) :
      deriv (A (n + 1)) t ≤ C * (A n t + A (n + 1) t + A (n + 2) t) := by
    by_cases hn0 : n = 0
    · subst n
      simp only [A, Nat.reduceAdd, Nat.reduceEqDiff, if_false, if_pos rfl]
      exact (hr 0 t ht).trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (hb 0 t ⟨ht.1.le, ht.2.le⟩) le_rfl) le_rfl) hC)
    · simpa only [A, if_neg hn0, Nat.add_eq_zero_iff, Nat.one_ne_zero, Nat.reduceEqDiff,
        and_false, if_false] using hr n t ht
  have wXR (i) : A i a = if i = 0 then M else 0 := by
    cases i with
    | zero => rfl
    | succ i => simpa only [A, Nat.succ_ne_zero, if_false] using oC i
  have h := wXS hC hAc hAd
    wXR hAn hAb
    (fun t _ => by simp [A]) hAr
  intro j t ht
  simpa only [A, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false] using h (j + 1) t ht
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
theorem pt3
    {n m : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qe (Qa ℝ (Fin n)) M]
    [Qe (Qa ℝ (Fin m)) N]
    [Qg (𝓡 n) ∞ M] [Qg (𝓡 m) ∞ N]
    (g : RiemannianMetric n M) (h : RiemannianMetric m N)
    {x : M} {y : N} (v : Qb (𝓡 n) x) (w : Qb (𝓡 m) y)
    {Q : ℝ} (hQ : 0 < Q)
    (hbound : Q * h.inner y w w ≤ 2 * g.inner x v v) :
    h.cV y w ≤ (2 / Real.sqrt Q) * g.cV x v := by
  have hg : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  have hprod : Real.sqrt Q * h.cV y w ≤ 2 * g.cV x v := by
    change Real.sqrt Q * Real.sqrt (h.inner y w w) ≤ 2 * Real.sqrt (g.inner x v v)
    rw [← Real.sqrt_mul hQ.le]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hg]
    nlinarith
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hQ)).mpr (by simpa only [mul_comm] using hprod)
end PoincareMT.RiemannianMetric
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (avC)
end PoincareMT.M04
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (jGN)
end PoincareMT.Proofs.M03
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (o3l)
end PoincareMT.Proofs.M03
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (bvS)
end PoincareMT.Proofs.M03
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (lyy)
end PoincareMT.Proofs.M03
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (lyA)
end PoincareMT.Proofs.M03
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (jGP)
end PoincareMT.Proofs.M03
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (jGR)
end PoincareMT.Proofs.M03
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (ljA)
end PoincareMT.M04
end
section
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem psh
    {u : ℝ} (hu : u < 1) (q : aZ) (s : ℝ) {r : ℕ}
    (T : (Fin r → Fin 3) → ℝ) :
    0 ≤ akP u (chartAt E₂ q) (chartAt E₂ q q, s) T := by
  unfold akP
  rw [ebr hu.ne q s]
  apply wPS
  intro i
  fin_cases i
  · exact inv_nonneg.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.le))
  · exact inv_nonneg.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.le))
  · norm_num
theorem dbl {u : ℝ} (hu : u < 1)
    (B : abl) {m n : ℕ} (hmn : m ≤ n) (z : e8) :
    ah1 u B m z ≤ ah1 u B n z := by
  unfold ah1
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hmn 1))
  intro k _ _
  exact psh hu _ _ _
theorem wPT
    {u : ℝ} (hu : u < 1) (q : aZ) (s : ℝ) {r : ℕ}
    (T S : (Fin r → Fin 3) → ℝ) :
    akP u (chartAt E₂ q) (chartAt E₂ q q, s) T ≤
      2 * akP u (chartAt E₂ q) (chartAt E₂ q q, s) S +
      2 * akP u (chartAt E₂ q) (chartAt E₂ q q, s)
        (fun a => T a - S a) := by
  unfold akP
  rw [ebr hu.ne q s]
  apply wPU
  intro i
  fin_cases i
  · exact inv_nonneg.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.le))
  · exact inv_nonneg.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.le))
  · norm_num
theorem wPL
    {u : ℝ} (hu : u < 1) (B D : abl)
    (order : ℕ) (z : e8) :
    ah1 u B order z ≤
      2 * ah1 u D order z +
      2 * ∑ k ∈ Finset.range (order + 1),
        akP u (chartAt E₂ z.1) (chartAt E₂ z.1 z.1, z.2)
          (fun a =>
            abt u (chartAt E₂ z.1) B k
              (chartAt E₂ z.1 z.1, z.2) a -
            abt u (chartAt E₂ z.1) D k
              (chartAt E₂ z.1 z.1, z.2) a) := by
  unfold ah1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ =>
    wPT hu _ _ _ _
end PoincareMT.nD
namespace PoincareMT
theorem akJ.dT6 {delta epsilon : ℝ}
    (hdelta : 0 < delta) (hde : delta ≤ epsilon) {B : abl}
    (hB : akJ delta B) :
    akJ epsilon B := by
  have hinv : epsilon⁻¹ ≤ delta⁻¹ := inv_anti₀ hdelta hde
  intro q a b
  exact (hB q a b).mono fun p hp =>
    ⟨hp.1, lt_of_le_of_lt (neg_le_neg hinv) hp.2.1, hp.2.2.trans_le hinv⟩
theorem acF.dT6 {delta epsilon u : ℝ}
    (hdelta : 0 < delta) (hde : delta ≤ epsilon) (hu : u < 1)
    {B : abl} (hB : acF delta u B) :
    acF epsilon u B := by
  obtain ⟨hsmooth, b, hb, nQ⟩ := hB
  have hinv : epsilon⁻¹ ≤ delta⁻¹ := inv_anti₀ hdelta hde
  refine ⟨hsmooth.dT6 hdelta hde, b,
    hb.trans_le (pow_le_pow_left₀ hdelta.le hde 2), ?_⟩
  intro z hz
  exact (nD.dbl hu B
    (Nat.floor_mono hinv) z).trans (nQ z
      ⟨lt_of_le_of_lt (neg_le_neg hinv) hz.1, hz.2.trans_le hinv⟩)
theorem aiP.dT6 {delta epsilon : ℝ}
    (hdelta : 0 < delta) (hde : delta ≤ epsilon) {I : Set ℝ}
    (hI : ∀ u ∈ I, u < 1) {B : ℝ → abl}
    (hB : aiP delta I B) :
    aiP epsilon I B := by
  obtain ⟨hsmooth, b, hb, nQ⟩ := hB
  have hinv : epsilon⁻¹ ≤ delta⁻¹ := inv_anti₀ hdelta hde
  refine ⟨fun u hu => (hsmooth u hu).dT6 hdelta hde, b,
    hb.trans_le (pow_le_pow_left₀ hdelta.le hde 2), ?_⟩
  intro u hu z hz
  exact (nD.dbl (hI u hu) (B u)
    (Nat.floor_mono hinv) z).trans (nQ u hu z
      ⟨lt_of_le_of_lt (neg_le_neg hinv) hz.1, hz.2.trans_le hinv⟩)
end PoincareMT
end
section
namespace PoincareMT.rH
variable {E : Type*} [Qd E] [Qs ℝ E]
theorem wGb (u v : E) (a b c d : ℝ) :
    inner ℝ (a • u + b • v) (a • u + b • v) *
      inner ℝ (c • u + d • v) (c • u + d • v) -
        (inner ℝ (a • u + b • v) (c • u + d • v)) ^ 2 =
      (a * d - b * c) ^ 2 * (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2) := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm v u]
  ring
theorem wGc
    (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (u v : E) (a b c d : ℝ) :
    R (a • u + b • v) (c • u + d • v) (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) ^ 2 * R u v u v := by
  have h94 (x y z : E) : R x x y z = 0 := by linarith only [fO x x y z]
  have h8q (x y z : E) : R x y z z = 0 := by linarith only [hlast x y z z]
  have hvu : R v u u v = -R u v u v := fO v u u v
  have huv : R u v v u = -R u v u v := hlast u v v u
  have bW7 : R v u v u = R u v u v := by rw [fO, huv, neg_neg]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, h94, h8q, hvu, huv, bW7]
  ring
theorem wGd
    (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    {u v p q : E} {k : ℝ}
    (jG : k * (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2) < R u v u v)
    (hp : p ∈ Submodule.span ℝ ({u, v} : Set E))
    (hq : q ∈ Submodule.span ℝ ({u, v} : Set E))
    (acN : 0 < inner ℝ p p * inner ℝ q q - (inner ℝ p q) ^ 2) :
    k * (inner ℝ p p * inner ℝ q q - (inner ℝ p q) ^ 2) < R p q p q := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hp
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hq
  rw [wGb] at acN ⊢
  rw [wGc R fO hlast]
  have hdet : 0 < (a * d - b * c) ^ 2 := by
    apply lt_of_le_of_ne (sq_nonneg _)
    intro hz
    rw [← hz, zero_mul] at acN
    exact (lt_irrefl _ acN).elim
  have h := mul_lt_mul_of_pos_left jG hdet
  nlinarith only [h]
end PoincareMT.rH
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
noncomputable def apY (g : RiemannianMetric n M) (p : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    Qa ℝ (Fin n) ≃ₗᵢ[ℝ] Qb (𝓡 n) p := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qb (𝓡 n) p) = n := by
    change Module.finrank ℝ (Qa ℝ (Fin n)) = n
    simp
  exact ((g.orthonormalBasis p).reindex (finCongr hdim)).repr.symm
set_option backward.isDefEq.respectTransparency false in
theorem meJ (g : RiemannianMetric n M) (p : M)
    (v : Qa ℝ (Fin n)) :
    g.cV p (apY g p v) = ‖v‖ := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hnorm : ‖apY g p v‖ = g.cV p (apY g p v) :=
    norm_eq_sqrt_real_inner _
  exact hnorm.symm.trans ((apY g p).norm_map v)
end PoincareMT.ahq.Measure
end
section
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.ahq
theorem p7k :
    LinearIndependent ℝ oK := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  fin_cases i
  · simpa [Fin.sum_univ_three, oK,
      EuclideanSpace.basisFun_apply] using
      congrArg (fun x : n6 => x.1 0) ha
  · simpa [Fin.sum_univ_three, oK,
      EuclideanSpace.basisFun_apply] using
      congrArg (fun x : n6 => x.1 1) ha
  · simpa [Fin.sum_univ_three, oK] using
      congrArg (fun x : n6 => x.2) ha
theorem iol (u : ℝ) (hu : u < 1) (q : aZ)
    (p : n6)
    (hp : p.1 ∈ (chartAt (Qa ℝ (Fin 2)) q).target) :
    (ab6 u (chartAt (Qa ℝ (Fin 2)) q) p).PosDef := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  have hc : c.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨(contMDiffOn_chart (I := 𝓡 2) (n := 1)).mdifferentiableOn one_ne_zero,
      (contMDiffOn_chart_symm (I := 𝓡 2) (n := 1)).mdifferentiableOn one_ne_zero⟩
  have hi : Function.Injective
      (mfderiv (𝓡 2) (𝓡 2) c.symm p.1) := hc.symm.mfderiv_injective hp
  have hs : Function.Injective (mfderiv (𝓡 2) (𝓡 3)
      (fun x : aZ => x.1) (c.symm p.1)) := by
    convert! injective_mvfderiv_subtypeVal_sphere (c.symm p.1)
  let D : Qa ℝ (Fin 2) →L[ℝ] Qa ℝ (Fin 3) :=
    (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) (c.symm p.1)).comp
      (mfderiv (𝓡 2) (𝓡 2) c.symm p.1)
  have hD : Function.Injective D := hs.comp hi
  let s := Real.sqrt (2 * (1 - u))
  have agR : 0 < s := Real.sqrt_pos.2 (by linarith)
  let L : n6 →ₗ[ℝ]
      WithLp 2 (Qa ℝ (Fin 3) × ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Qa ℝ (Fin 3) × ℝ)).symm.toLinearMap.comp
      ((s • D.toLinearMap).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
  have hL : Function.Injective L := by
    intro a b hab
    apply Prod.ext
    · apply hD
      apply (smul_right_inj agR.ne').mp
      exact congrArg (fun x : WithLp 2 (Qa ℝ (Fin 3) × ℝ) =>
        (WithLp.ofLp x).1) hab
    · have h := congrArg (fun x : WithLp 2 (Qa ℝ (Fin 3) × ℝ) =>
        (WithLp.ofLp x).2) hab
      exact h
  have hli := p7k.map' L
    (LinearMap.ker_eq_bot.mpr hL)
  have acN : ab6 u c p =
      Matrix.gram ℝ (fun i => L (oK i)) := by
    ext i j
    simp only [Matrix.gram_apply, WithLp.prod_inner_apply]
    change 2 * (1 - u) * inner ℝ (D (oK i).1)
        (D (oK j).1) +
        (oK i).2 * (oK j).2 =
      inner ℝ (s • D (oK i).1)
        (s • D (oK j).1) +
        inner ℝ (oK i).2 (oK j).2
    rw [real_inner_smul_left, real_inner_smul_right, Real.inner_apply]
    have hs2 : s * s = 2 * (1 - u) := Real.mul_self_sqrt (by linarith)
    simp only [← mul_assoc, hs2]
  rw [acN]
  exact Matrix.posDef_gram_of_linearIndependent hli
theorem yKG (u : ℝ) (hu : u < 1)
    (B : abl) (k : ℕ) (z : e8) :
    akP u (chartAt (Qa ℝ (Fin 2)) z.1)
        ((chartAt (Qa ℝ (Fin 2)) z.1) z.1, z.2)
        (abt u (chartAt (Qa ℝ (Fin 2)) z.1)
          B 0 ((chartAt (Qa ℝ (Fin 2)) z.1) z.1, z.2)) ≤
      ah1 u B k z := by
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let p : n6 := (c z.1, z.2)
  have hp : p.1 ∈ c.target := c.map_source (mem_chart_source _ _)
  have hG : (ab6 u c p).PosDef := iol u hu z.1 p hp
  exact yKH u B k z hG.inv.posSemidef
end PoincareMT.ahq
end
section
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace Poincare.ODE.Jacobi
variable {F : Type*} [Qd F] [Qs ℝ F]
theorem aWV.tul
    {R : ℝ → F →L[ℝ] F} {y v : ℝ → F} {K : ℝ}
    (adR : aWV R 0 1 y v)
    (hR : Qi R (Icc 0 1))
    (hRs : ∀ t, ∀ u w : F, inner ℝ (R t u) w = inner ℝ u (R t w))
    (hRn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : F,
      -K * inner ℝ u u ≤ inner ℝ (R t u) u)
    (hy0 : y 0 = 0)
    (hindex : 0 ≤ aXM R 0 1
      (y - fun t => t • y 1) (v - fun _ => y 1)
      (y - fun t => t • y 1) (v - fun _ => y 1)) :
    inner ℝ (v 1) (y 1) ≤ (1 + K / 3) * inner ℝ (y 1) (y 1) := by
  let z : ℝ → F := fun t => t • y 1
  let w : ℝ → F := fun _ => y 1
  have hzd (t : ℝ) : Qk z (w t) t := by
    simpa only [z, w, id_eq, one_smul] using
      (hasDerivAt_id t).smul_const (y 1)
  have hzc : Qu z := continuous_id.smul continuous_const
  have hwc : Qu w := continuous_const
  have hint (f f' k k' : ℝ → F)
      (hf : Qi f (Icc 0 1)) (hf' : Qi f' (Icc 0 1))
      (hk : Qi k (Icc 0 1)) (hk' : Qi k' (Icc 0 1)) :
      Qx (a0m R f f' k k') volume 0 1 := by
    apply djS <;> rw [uIcc_of_le zero_le_one]
    exacts [hR, hf, hf', hk, hk']
  have hyy := hint y v y v adR.continuousOn_fst adR.continuousOn_snd
    adR.continuousOn_fst adR.continuousOn_snd
  have hyz := hint y v z w adR.continuousOn_fst adR.continuousOn_snd
    hzc.continuousOn hwc.continuousOn
  have hzz := hint z w z w hzc.continuousOn hwc.continuousOn
    hzc.continuousOn hwc.continuousOn
  have hself : aXM R 0 1 y v y v = inner ℝ (v 1) (y 1) := by
    rw [adR.d21 zero_le_one hR adR.djT
      adR.continuousOn_snd, hy0, inner_zero_right, sub_zero]
  have mD : aXM R 0 1 y v z w = inner ℝ (v 1) (y 1) := by
    rw [adR.d21 zero_le_one hR
      (fun t _ => (hzd t).hasDerivWithinAt) hwc.continuousOn]
    simp [z]
  have hexpand := glt hRs hyy hyz hzz (-1)
  have hdiff : y + (-1 : ℝ) • z = y - z := by
    funext t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, neg_smul, one_smul]
    simpa only [Pi.sub_apply] using (sub_eq_add_neg (y t) (z t)).symm
  have hdiff' : v + (-1 : ℝ) • w = v - w := by
    funext t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, neg_smul, one_smul]
    simpa only [Pi.sub_apply] using (sub_eq_add_neg (v t) (w t)).symm
  rw [hdiff, hdiff', hself, mD] at hexpand
  have j4 : aXM R 0 1 z w z w ≤
      (1 + K / 3) * inner ℝ (y 1) (y 1) := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..1,
          inner ℝ (y 1) (y 1) + K * t ^ 2 * inner ℝ (y 1) (y 1) := by
        apply intervalIntegral.integral_mono_on zero_le_one hzz
          (by apply Continuous.intervalIntegrable; fun_prop)
        intro t ht
        have h := hRn t ht (z t)
        simp only [z, real_inner_smul_left, real_inner_smul_right] at h
        simp only [a0m, w, z, real_inner_smul_right]
        nlinarith
      _ = _ := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
          (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
          integral_pow]
        simp
        ring
  change 0 ≤ aXM R 0 1 (y - z) (v - w) (y - z) (v - w) at hindex
  linarith
end Poincare.ODE.Jacobi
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
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem cOn
    {e : Qa ℝ (Fin n) → M} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (he : Qp (𝓡 n) (𝓡 n) ∞ e U)
    {v : Qa ℝ (Fin n)} (hv : v ∈ U)
    (hi : (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible) :
    ∃ B : Qn (Qa ℝ (Fin n)) M,
      v ∈ B.source ∧ B.source ⊆ U ∧ EqOn e B B.source ∧
      Qp (𝓡 n) (𝓡 n) ∞ B B.source ∧
      Qp (𝓡 n) (𝓡 n) ∞ B.symm B.target := by
  let c := extChartAt (𝓡 n) (e v)
  let F : Qa ℝ (Fin n) → Qa ℝ (Fin n) := c ∘ e
  have hev := he.contMDiffAt (hU.mem_nhds hv)
  have hc : e v ∈ c.source := mem_extChartAt_source _
  have hF : Ql ℝ ∞ F v := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (by simpa only [c, extChartAt_source] using hc)).comp v hev)
  have hchain := mfderiv_comp v
    (mdifferentiableAt_extChartAt (by simpa only [c, extChartAt_source] using hc))
    (hev.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hchain
  have hFi : (fderiv ℝ F v).IsInvertible := by
    change (fderiv ℝ ((extChartAt (𝓡 n) (e v)) ∘ e) v).IsInvertible
    rw [hchain]
    exact (isInvertible_mfderiv_extChartAt hc).comp hi
  obtain ⟨A, hA⟩ := hFi
  have iJ : {z | (fderiv ℝ F z).IsInvertible} ∈ 𝓝 v := by
    have h := A.nhds
    change Set.range (fun L : Qa ℝ (Fin n) ≃L[ℝ]
      Qa ℝ (Fin n) => (L : _ →L[ℝ] _)) ∈ 𝓝 A.toContinuousLinearMap at h
    rw [hA] at h
    exact (hF.fderiv_right (m := 0) (by simp)).continuousAt.preimage_mem_nhds h
  have adX : U ∩ e ⁻¹' c.source ∩ {z | (fderiv ℝ F z).IsInvertible} ∈ 𝓝 v :=
    inter_mem (inter_mem (hU.mem_nhds hv)
      (hev.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds hc))) iJ
  obtain ⟨V, hsub, hV, hvV⟩ := mem_nhds_iff.mp adX
  have hVi (z : Qa ℝ (Fin n)) (hz : z ∈ V) :
      (mfderiv (𝓡 n) (𝓡 n) e z).IsInvertible := by
    have hzU := (hsub hz).1.1
    have hzc := (hsub hz).1.2
    change e z ∈ c.source at hzc
    have hzi := (hsub hz).2
    have hcz := isInvertible_mfderiv_extChartAt hzc
    have hd := mfderiv_comp z
      (mdifferentiableAt_extChartAt (by simpa only [c, extChartAt_source] using hzc))
      ((he.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    have heq : (mfderiv (𝓡 n) (𝓡 n) c (e z)).inverse.comp (fderiv ℝ F z) =
        mfderiv (𝓡 n) (𝓡 n) e z := by
      rw [hd, ← ContinuousLinearMap.comp_assoc, hcz.inverse_comp_self,
        ContinuousLinearMap.id_comp]
    exact heq ▸ hcz.inverse.comp hzi
  obtain ⟨B, hvB, heB⟩ := nZa hV
    (he.mono (fun _ hz => (hsub hz).1.1)) hVi ⟨v, hvV⟩
  let Q := B.toOpenPartialHomeomorph.restrOpen V hV
  have hQB : Q.source ⊆ B.source := fun _ hz => hz.1
  have hQU : Q.source ⊆ U := fun _ hz => (hsub hz.2).1.1
  refine ⟨Q, ⟨hvB, hvV⟩, hQU, (fun z hz => heB (hQB hz)), ?_, ?_⟩
  · exact B.contMDiffOn_toFun.mono hQB
  · exact B.contMDiffOn_invFun.mono (fun _ hz => hz.1)
omit [Qg (𝓡 n) ∞ M] in
theorem g74
    (B : Qn (Qa ℝ (Fin n)) M)
    (hB : Qp (𝓡 n) (𝓡 n) ∞ B.symm B.target)
    {x : M} (hx : x ∈ B.target) (hx0 : B.symm x ≠ 0) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => ‖B.symm y‖) x := by
  exact (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_norm ℝ hx0)).comp x
    (hB.contMDiffAt (B.open_target.mem_nhds hx))
theorem kUa [T3Space M] [PreconnectedSpace M]
    (g : RiemannianMetric n M) (p q : M)
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (hbound : ∀ w ∈ Metric.ball 0 R, g.edist q (e w) ≤ ENNReal.ofReal ‖w‖)
    (B : Qn (Qa ℝ (Fin n)) M)
    (hsource : B.source ⊆ Metric.ball 0 R) (heB : EqOn e B B.source)
    {left : ℝ} (hleft : (g.edist p q).toReal = left)
    {y : M} (hy : y ∈ B.target) :
    (g.edist p y).toReal ≤ left + ‖B.symm y‖ := by
  have hb := hbound (B.symm y) (hsource (B.map_target hy))
  rw [heB (B.map_target hy), B.right_inv hy] at hb
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
  have adp := g.toReal_edist_triangle p q y
  rw [hleft] at adp
  linarith
theorem jnp
    {e : Qa ℝ (Fin n) → M} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (he : Qp (𝓡 n) (𝓡 n) ∞ e U)
    {v : Qa ℝ (Fin n)} (hv : v ∈ U) (hv0 : v ≠ 0)
    (hi : (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible) :
    ∃ B : Qn (Qa ℝ (Fin n)) M,
      v ∈ B.source ∧ B.source ⊆ U ∧ EqOn e B B.source ∧
      Qp (𝓡 n) (𝓡 n) ∞ B B.source ∧
      Qp (𝓡 n) (𝓡 n) ∞ B.symm B.target ∧
      (∀ y ∈ B.target, B.symm y ≠ 0) ∧
      Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => ‖B.symm y‖) B.target := by
  obtain ⟨B, hvB, hsub, heB, hB, hBi⟩ := cOn
    (hU.sdiff isClosed_singleton) (he.mono sdiff_subset)
    (show v ∈ U \ {0} from ⟨hv, hv0⟩) hi
  have hne : ∀ y ∈ B.target, B.symm y ≠ 0 :=
    fun y hy => (hsub (B.map_target hy)).2
  exact ⟨B, hvB, hsub.trans sdiff_subset, heB, hB, hBi, hne,
    fun y hy => (g74 B hBi hy (hne y hy)).contMDiffWithinAt⟩
theorem tqQ [T3Space M] [PreconnectedSpace M]
    (g : RiemannianMetric n M) {p x : M}
    {e : Qa ℝ (Fin n) → M}
    (B : Qn (Qa ℝ (Fin n)) M)
    (heB : EqOn e B B.source) {v : Qa ℝ (Fin n)}
    (hv : v ∈ B.source) (hx : e v = x) {left : ℝ}
    (hsplit : left + ‖v‖ = (g.edist p x).toReal) :
    left + ‖B.symm x‖ = (g.edist p x).toReal := by
  have hxB : B v = x := (heB hv).symm.trans hx
  rw [← hxB, B.left_inv hv]
  exact hxB ▸ hsplit
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace Poincare.ODE.Jacobi
variable {F : Type*} [Qd F] [Qs ℝ F]
theorem aWV.txO
    {R : ℝ → F →L[ℝ] F} {y v : ℝ → F}
    (adR : aWV R 0 1 y v)
    (hR : Qi R (Icc 0 1))
    (hRs : ∀ t, ∀ u w : F, inner ℝ (R t u) w = inner ℝ u (R t w))
    (hRn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : F, 0 ≤ inner ℝ (R t u) u)
    (hy0 : y 0 = 0)
    (hindex : 0 ≤ aXM R 0 1
      (y - fun t => t • y 1) (v - fun _ => y 1)
      (y - fun t => t • y 1) (v - fun _ => y 1)) :
    inner ℝ (v 1) (y 1) ≤ inner ℝ (y 1) (y 1) := by
  let z : ℝ → F := fun t => t • y 1
  let w : ℝ → F := fun _ => y 1
  have hzd (t : ℝ) : Qk z (w t) t := by
    simpa only [z, w, id_eq, one_smul] using
      (hasDerivAt_id t).smul_const (y 1)
  have hzc : Qu z := continuous_id.smul continuous_const
  have hwc : Qu w := continuous_const
  have hint (f f' k k' : ℝ → F)
      (hf : Qi f (Icc 0 1)) (hf' : Qi f' (Icc 0 1))
      (hk : Qi k (Icc 0 1)) (hk' : Qi k' (Icc 0 1)) :
      Qx (a0m R f f' k k') volume 0 1 := by
    apply djS <;> rw [uIcc_of_le zero_le_one]
    exacts [hR, hf, hf', hk, hk']
  have hyy := hint y v y v adR.continuousOn_fst adR.continuousOn_snd
    adR.continuousOn_fst adR.continuousOn_snd
  have hyz := hint y v z w adR.continuousOn_fst adR.continuousOn_snd
    hzc.continuousOn hwc.continuousOn
  have hzz := hint z w z w hzc.continuousOn hwc.continuousOn
    hzc.continuousOn hwc.continuousOn
  have hself : aXM R 0 1 y v y v = inner ℝ (v 1) (y 1) := by
    rw [adR.d21 zero_le_one hR adR.djT
      adR.continuousOn_snd, hy0, inner_zero_right, sub_zero]
  have mD : aXM R 0 1 y v z w = inner ℝ (v 1) (y 1) := by
    rw [adR.d21 zero_le_one hR
      (fun t _ => (hzd t).hasDerivWithinAt) hwc.continuousOn]
    simp [z]
  have hexpand := glt hRs hyy hyz hzz (-1)
  have hdiff : y + (-1 : ℝ) • z = y - z := by
    funext t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, neg_smul, one_smul]
    simpa only [Pi.sub_apply] using (sub_eq_add_neg (y t) (z t)).symm
  have hdiff' : v + (-1 : ℝ) • w = v - w := by
    funext t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, neg_smul, one_smul]
    simpa only [Pi.sub_apply] using (sub_eq_add_neg (v t) (w t)).symm
  rw [hdiff, hdiff', hself, mD] at hexpand
  have j4 : aXM R 0 1 z w z w ≤ inner ℝ (y 1) (y 1) := by
    calc
      _ ≤ ∫ _t in (0 : ℝ)..1, inner ℝ (y 1) (y 1) := by
        apply intervalIntegral.integral_mono_on zero_le_one hzz
          (intervalIntegrable_const)
        intro t ht
        exact sub_le_self _ (hRn t ht (z t))
      _ = _ := by simp
  change 0 ≤ aXM R 0 1 (y - z) (v - w) (y - z) (v - w) at hindex
  linarith
end Poincare.ODE.Jacobi
end
end
section
set_option autoImplicit true
open Set
open scoped NNReal
noncomputable section
namespace Poincare.ODE.Jacobi.aWV
variable {F : Type*} [Qd F] [Qh ℝ F]
theorem mono {R : ℝ → F →L[ℝ] F} {a b a' b' : ℝ} {y v : ℝ → F}
    (adR : aWV R a b y v) (ha : a ≤ a') (hb : b' ≤ b) :
    aWV R a' b' y v := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  exact
    { djT := fun t ht =>
        (adR.djT t (hsub ht)).mono hsub
      fFB := fun t ht =>
        (adR.fFB t (hsub ht)).mono hsub }
theorem txb
    {R : ℝ → F →L[ℝ] F} {a b c C : ℝ} {y v : ℝ → F}
    (adR : aWV R a b y v)
    (hc : c ∈ Ioo a b) (hR : ∀ t ∈ Icc a b, ‖R t‖ ≤ C)
    (hyc : y c = 0) (hvc : v c = 0) :
    ∀ t ∈ Icc a b, y t = 0 ∧ v t = 0 := by
  let K : ℝ≥0 := ⟨max 1 C, (zero_le_one.trans (le_max_left _ _))⟩
  have hK : ∀ t ∈ Icc a b, ‖cym R t‖₊ ≤ K := by
    intro t ht
    exact_mod_cast (jnr R t).trans (max_le_max le_rfl (hR t ht))
  have hzero (a' b' : ℝ) :
      Poincare.ODE.Linear.bET (cym R) a' b'
        (fun _ => (0 : F × F)) := by
    intro t _
    simpa only [map_zero] using hasDerivWithinAt_const t (Icc a' b') (0 : F × F)
  have oC : (y c, v c) = (0 : F × F) := by simp [hyc, hvc]
  intro t ht
  have hpair : (y t, v t) = (0 : F × F) := by
    rcases le_total t c with htc | hct
    · exact Poincare.ODE.Linear.bET.jkM
        (fun t ht => hK t ⟨ht.1, ht.2.trans hc.2.le⟩)
        (adR.mono le_rfl hc.2.le).fDd (hzero a c)
        oC ⟨ht.1, htc⟩
    · exact Poincare.ODE.Linear.bET.fDe
        (fun t ht => hK t ⟨hc.1.le.trans ht.1, ht.2⟩)
        (adR.mono hc.1.le le_rfl).fDd (hzero c b)
        oC ⟨hct, ht.2⟩
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
theorem txc
    {R : ℝ → F →L[ℝ] F} {a b c : ℝ} {y v : ℝ → F}
    (adR : aWV R a b y v)
    (hc : c ∈ Ioo a b) (hR : Qi R (Icc a b))
    (hyc : y c = 0) (hne : ∃ t ∈ Icc a b, y t ≠ 0) :
    v c ≠ 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hR.norm
  intro hvc
  have hzero := adR.txb hc
    (fun t ht => hC ⟨t, ht, rfl⟩) hyc hvc
  obtain ⟨t, ht, hyt⟩ := hne
  exact hyt (hzero t ht).1
end Poincare.ODE.Jacobi.aWV
end
end
section
noncomputable section
open Filter
open scoped Topology
namespace PoincareMT.RiemannianMetric
section Normed
variable {E : Type*} [Qd E] [Qh ℝ E] [Jd E]
theorem txp
    {J : ℝ → E →L[ℝ] E} {J' : E →L[ℝ] E} {t : ℝ}
    (hJ : Qk J J' t)
    (hinv : ∀ᶠ s in 𝓝 t, (J s).IsInvertible) :
    Qk (fun s => (J s).inverse)
      (-((J t).inverse.comp (J'.comp (J t).inverse))) t := by
  have hi := Filter.Eventually.self_of_nhds hinv
  have hdiff : Qy ℝ (fun s => (J s).inverse) t :=
    ((hi.contDiffAt_map_inverse (n := 1)).differentiableAt (by norm_num)).comp t
      hJ.differentiableAt
  let Q := deriv (fun s => (J s).inverse) t
  have hprod := hJ.clm_comp hdiff.hasDerivAt
  have heq : (fun s => (J s).comp (J s).inverse) =ᶠ[𝓝 t]
      (fun _ => ContinuousLinearMap.id ℝ E) := by
    filter_upwards [hinv] with s hs
    ext x
    exact hs.self_apply_inverse x
  have hz : J'.comp (J t).inverse + (J t).comp Q = 0 :=
    (hprod.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const t _)
  have hQ : Q = -((J t).inverse.comp (J'.comp (J t).inverse)) := by
    ext x
    have hh := congrArg (fun A : E →L[ℝ] E => (J t).inverse (A x)) hz
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      zero_apply, map_add, map_zero, hi.inverse_apply_self] at hh
    simpa only [neg_apply, ContinuousLinearMap.comp_apply] using
      (eq_neg_of_add_eq_zero_right hh)
  exact hQ ▸ hdiff.hasDerivAt
theorem txq
    {J V : ℝ → E →L[ℝ] E} {K : E →L[ℝ] E} {t : ℝ}
    (hJ : Qk J (V t) t)
    (hV : Qk V (-(K.comp (J t))) t)
    (hinv : ∀ᶠ s in 𝓝 t, (J s).IsInvertible) :
    Qk (fun s => (V s).comp (J s).inverse)
      (-(((V t).comp (J t).inverse).comp ((V t).comp (J t).inverse)) - K) t := by
  have hi := Filter.Eventually.self_of_nhds hinv
  convert hV.clm_comp (txp hJ hinv) using 1
  ext x
  simp only [add_apply, sub_apply,
    neg_apply, ContinuousLinearMap.comp_apply, map_neg,
    hi.self_apply_inverse]
  abel
end Normed
section InnerProduct
variable {E : Type*} [Qd E] [Qs ℝ E]
theorem txr
    {J V : ℝ → E →L[ℝ] E} {K : E →L[ℝ] E} {t : ℝ}
    (hJ : Qk J (V t) t)
    (hV : Qk V (-(K.comp (J t))) t)
    (hK : LinearMap.IsSymmetric K.toLinearMap) (u v : E) :
    Qk (fun s => inner ℝ (J s u) (V s v) - inner ℝ (V s u) (J s v))
      0 t := by
  have hJu : Qk (fun s => J s u) (V t u) t := by
    simpa using hJ.clm_apply (hasDerivAt_const t u)
  have hJv : Qk (fun s => J s v) (V t v) t := by
    simpa using hJ.clm_apply (hasDerivAt_const t v)
  have hVu : Qk (fun s => V s u) (-K (J t u)) t := by
    simpa using hV.clm_apply (hasDerivAt_const t u)
  have hVv : Qk (fun s => V s v) (-K (J t v)) t := by
    simpa using hV.clm_apply (hasDerivAt_const t v)
  have hz : (inner ℝ (J t u) (-K (J t v)) + inner ℝ (V t u) (V t v)) -
      (inner ℝ (V t u) (V t v) + inner ℝ (-K (J t u)) (J t v)) = 0 := by
    have hk : inner ℝ (K (J t u)) (J t v) = inner ℝ (J t u) (K (J t v)) :=
      hK (J t u) (J t v)
    rw [inner_neg_left, inner_neg_right, hk]
    ring
  exact hz ▸ (hJu.inner ℝ hVv).sub (hVu.inner ℝ hJv)
theorem txs
    {J V K : ℝ → E →L[ℝ] E} {b t : ℝ}
    (hJ : ∀ s ∈ Set.Icc 0 b, Qk J (V s) s)
    (hV : ∀ s ∈ Set.Icc 0 b, Qk V (-((K s).comp (J s))) s)
    (hK : ∀ s ∈ Set.Icc 0 b, LinearMap.IsSymmetric (K s).toLinearMap)
    (hzero : J 0 = 0) (ht : t ∈ Set.Icc 0 b) (u v : E) :
    inner ℝ (J t u) (V t v) - inner ℝ (V t u) (J t v) = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (txr (hJ s hs) (hV s hs)
      (hK s hs) u v).hasDerivWithinAt)
    (C := 0) (fun _ _ => by simp) (convex_Icc (0 : ℝ) b) h0 ht
  simpa [hzero] using hh
theorem txu
    [Jd E]
    {J V K : ℝ → E →L[ℝ] E} {b t : ℝ}
    (hJ : ∀ s ∈ Set.Icc 0 b, Qk J (V s) s)
    (hV : ∀ s ∈ Set.Icc 0 b, Qk V (-((K s).comp (J s))) s)
    (hK : ∀ s ∈ Set.Icc 0 b, LinearMap.IsSymmetric (K s).toLinearMap)
    (hzero : J 0 = 0) (ht : t ∈ Set.Icc 0 b) (hinv : (J t).IsInvertible) :
    LinearMap.IsSymmetric ((V t).comp (J t).inverse).toLinearMap := by
  intro x y
  change inner ℝ (V t ((J t).inverse x)) y = inner ℝ x (V t ((J t).inverse y))
  have hw := txs hJ hV hK hzero ht
    ((J t).inverse x) ((J t).inverse y)
  simpa only [hinv.self_apply_inverse] using (sub_eq_zero.mp hw).symm
end InnerProduct
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem oaj
    (g : RiemannianMetric n M) {e : Qa ℝ (Fin n) → M}
    {v : Qa ℝ (Fin n)} (he : Qf (𝓡 n) (𝓡 n) e v) :
    g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v v) =
      g.cV (e ((1 : ℝ) • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t : ℝ => e (t • v)) 1 1) := by
  have w8 : Qk (fun t : ℝ => t • v) v 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
  have he' : Qf (𝓡 n) (𝓡 n) e ((1 : ℝ) • v) := by
    simpa only [one_smul] using he
  have hd := mfderiv_comp (1 : ℝ) he' w8.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at hd
  have hd1 := congrArg (fun A => A (1 : ℝ)) hd
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t : ℝ => e (t • v)) 1 1 =
    mfderiv (𝓡 n) (𝓡 n) e ((1 : ℝ) • v)
      (fderiv ℝ (fun t : ℝ => t • v) 1 1) at hd1
  simp only [TangentSpace] at hd1
  rw [fderiv_eq_smul_deriv, one_smul, w8.deriv, one_smul] at hd1
  unfold cV
  simp only [TangentSpace]
  rw [one_smul, hd1]
omit [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M] in
theorem tut
    [Qe (Qa ℝ (Fin 1)) M] [Qg (𝓡 1) ∞ M]
    (g : RiemannianMetric 1 M)
    {e : Qa ℝ (Fin 1) → M} {v : Qa ℝ (Fin 1)}
    (hv : v ≠ 0)
    (oM : g.cV (e v) (mfderiv (𝓡 1) (𝓡 1) e v v) = ‖v‖) :
    g.zR e v = 1 := by
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  let a := b.repr v 0
  have hva : a • b 0 = v := by
    simpa only [Fin.sum_univ_one] using b.sum_repr v
  have ha : a ≠ 0 := by
    intro ha
    apply hv
    simpa only [ha, zero_smul] using hva.symm
  have hn : ‖v‖ = |a| := by
    rw [← hva, norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs]
  have ht : ∀ (c : ℝ) (w : Qa ℝ (Fin 1)),
      g.cV (e v) (c • w) = |c| * g.cV (e v) w := by
    intro c w
    simp only [cV, map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  have hs : g.cV (e v) (mfderiv (𝓡 1) (𝓡 1) e v (b 0)) = 1 := by
    have hmap : mfderiv (𝓡 1) (𝓡 1) e v v =
        a • mfderiv (𝓡 1) (𝓡 1) e v (b 0) := by
      exact (congrArg (mfderiv (𝓡 1) (𝓡 1) e v) hva.symm).trans
        ((mfderiv (𝓡 1) (𝓡 1) e v).map_smul a (b 0))
    have hh := oM
    rw [hmap, ht, hn] at hh
    exact mul_left_cancel₀ (abs_ne_zero.mpr ha) (by simpa only [mul_one] using hh)
  simpa only [zR, Matrix.det_fin_one, Matrix.of_apply, cV, b]
    using hs
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
noncomputable def c7 (g : RiemannianMetric n M)
    (f : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ := by
  let : Qd (Qb (𝓡 n) (f x)) := by
    unfold TangentSpace
    infer_instance
  let : Qh ℝ (Qb (𝓡 n) (f x)) := by
    unfold TangentSpace
    infer_instance
  let A : Qa ℝ (Fin n) →L[ℝ] Qb (𝓡 n) (f x) :=
    mfderiv (𝓡 n) (𝓡 n) f x
  exact ContinuousLinearMap.bilinearComp
    (E := Qb (𝓡 n) (f x)) (F := Qb (𝓡 n) (f x)) (G := ℝ)
    (E' := Qa ℝ (Fin n)) (F' := Qa ℝ (Fin n))
    (g.inner (f x)) A A
theorem aii (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qj (𝓡 n) (𝓡 n) ∞ f x) :
    Ql ℝ ∞ (g.c7 f) x := by
  apply contMDiffAt_iff_contDiffAt.mp
  apply bkb
  intro v
  apply bkb
  intro w
  exact (g.faQ hf v w).contMDiffAt
theorem aVi (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    (g.c7 f x).IsInvertible := by
  let B := g.c7 f x
  have hinj : Function.Injective B := by
    apply (injective_iff_map_eq_zero B).mpr
    intro v hv
    by_contra hne
    have hAv : mfderiv (𝓡 n) (𝓡 n) f x v ≠ 0 := by
      intro hzero
      exact hne (hf (by simpa using hzero))
    have hpos := g.pos (f x) _ hAv
    have heq := congrArg (fun L : Qa ℝ (Fin n) →L[ℝ] ℝ => L v) hv
    change g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)
      (mfderiv (𝓡 n) (𝓡 n) f x v) = 0 at heq
    exact (ne_of_gt hpos) heq
  have hdim : Module.finrank ℝ (Qa ℝ (Fin n)) =
      Module.finrank ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (Qa ℝ (Fin n))).toLinearEquiv.finrank_eq
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩
theorem apf (g : RiemannianMetric n M) (p : M) :
    Qo ℝ ∞ (g.c7 (extChartAt (𝓡 n) p).symm)
      (extChartAt (𝓡 n) p).target := by
  intro x hx
  exact (g.aii
    ((contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hx))).contDiffWithinAt
theorem aDh (g : RiemannianMetric n M) (p : M)
    {x : Qa ℝ (Fin n)} (hx : x ∈ (extChartAt (𝓡 n) p).target) :
    (g.c7 (extChartAt (𝓡 n) p).symm x).IsInvertible := by
  apply g.aVi
  have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hx
  have hleft : Function.LeftInverse
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) ((extChartAt (𝓡 n) p).symm x))
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm x) := by
    intro v
    have h := congrArg (fun L => L v) hcomp
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    exact h
  exact hleft.injective
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem hF3
    (g : RiemannianMetric n M) (p q : M) {R : ℝ} (hR : 0 < R)
    (hcompact : Qr (closure (g.ball p R))) (hq : q ∈ g.ball p R) :
    ∃ η : ℝ → M, η 0 = p ∧ η 1 = q ∧
      MapsTo η (Icc (0 : ℝ) 1) (g.ball p R) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (η s) (η t) = ENNReal.ofReal |s - t| * g.edist p q := by
  classical
  let : Jg M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qm (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Jc M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  obtain ⟨K, hK, hKR, γ, hγ, uj⟩ :=
    g.toL p q hR hcompact hq
  have hfinite (x y : K) : EDist.edist x y ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (edist_triangle x.1 p y.1)
    apply ENNReal.add_ne_top.mpr
    constructor
    · rw [edist_comm]
      exact ne_top_of_lt ((hKR x.property).trans_le le_top)
    · exact ne_top_of_lt ((hKR y.property).trans_le le_top)
  let : Ja K := EMetricSpace.toMetricSpace hfinite
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hpK : p ∈ K := (hγ 0).1 ▸ (hγ 0).2.2.2 (by norm_num)
  have hqK : q ∈ K := (hγ 0).2.1 ▸ (hγ 0).2.2.2 (by norm_num)
  let pK : K := ⟨p, hpK⟩
  let qK : K := ⟨q, hqK⟩
  let σ (k : ℕ) (t : ℝ) : K :=
    ⟨γ k (projIcc 0 1 zero_le_one t),
      (hγ k).2.2.2 (projIcc 0 1 zero_le_one t).property⟩
  have hσ (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      (σ k t).val = γ k t := by simp [σ, projIcc_of_mem zero_le_one ht]
  have hc (k : ℕ) : Qi (σ k) (Icc (0 : ℝ) 1) := by
    apply Continuous.continuousOn
    apply Continuous.subtype_mk
    exact (hγ k).2.2.1.continuousOn.domRestrict.comp continuous_projIcc
  have h0 (k : ℕ) : σ k 0 = pK := by
    apply Subtype.ext
    exact (hσ k (by norm_num)).trans (hγ k).1
  have h1 (k : ℕ) : σ k 1 = qK := by
    apply Subtype.ext
    exact (hσ k (by norm_num)).trans (hγ k).2.1
  have hbound (k : ℕ) : eVariationOn (σ k) (Icc (0 : ℝ) 1) ≤
      g.pathELength (γ k) 0 1 := by
    apply g.kTH (hγ k).2.2.1
    intro s hs t ht
    change g.edist (σ k s).val (σ k t).val ≤ g.edist (γ k s) (γ k t)
    rw [hσ k hs, hσ k ht]
  obtain ⟨η, hη0, hη1, _, eKo⟩ :=
    Poincare.b9C.n9k
      (K := (univ : Set K)) isCompact_univ hc h0 h1
      (fun _ _ _ => mem_univ _) hbound uj
  refine ⟨fun t => (η t).val, congrArg Subtype.val hη0,
    congrArg Subtype.val hη1, fun t _ => hKR (η t).property, ?_⟩
  · intro s hs t ht
    change EDist.edist (η s) (η t) =
      ENNReal.ofReal |s - t| * EDist.edist pK qK
    rw [edist_dist, eKo s hs t ht,
      ENNReal.ofReal_mul (abs_nonneg _), edist_dist]
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
namespace PoincareMT.RiemannianMetric
universe u v w
variable {E : Type u} [Qd E] [Qh ℝ E]
  {H : Type v} [Qc H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [Qc M] [Qe H M]
  [Qg I ∞ M]
  [Bundle.RiemannianBundle (Qb I : M → Type _)]
  [Qm E (Qb I : M → Type _)]
theorem tox (p : M) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ y in 𝓝 p, ‖((trivializationAt E (Qb I) p).symmL ℝ p) ∘L
      ((trivializationAt E (Qb I) p).continuousLinearMapAt ℝ y)‖ < r := by
  exact eventually_norm_symmL_trivializationAt_self_comp_lt E
    (Qb I) p hr
theorem toz (p : M) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ y in 𝓝 p, ‖((trivializationAt E (Qb I) p).symmL ℝ y) ∘L
      ((trivializationAt E (Qb I) p).continuousLinearMapAt ℝ p)‖ < r := by
  exact eventually_norm_symmL_trivializationAt_comp_self_lt E
    (Qb I) p hr
theorem toE (p : M) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ y in 𝓝 p, ‖((trivializationAt E (Qb I) p).symmL ℝ p) ∘L
      (mfderiv% (extChartAt I p) y)‖ < r := by
  filter_upwards [tox (E := E) (I := I) p hr,
    chart_source_mem_nhds (H := H) p] with y hdist hsource
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt
    (I := I) (E := E) hsource]
  exact hdist
theorem toF (p : M) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ y in 𝓝 p, ‖(mfderiv[range ↑I] (extChartAt I p).symm
      (extChartAt I p y)) ∘L
      ((trivializationAt E (Qb I) p).continuousLinearMapAt ℝ p)‖ < r := by
  filter_upwards [toz (E := E) (I := I) p hr,
    chart_source_mem_nhds (H := H) p] with y hdist hsource
  rw [TangentBundle.symmL_trivializationAt (I := I) (E := E) hsource] at hdist
  convert! hdist using 3 <;> congr
  all_goals exact (extChartAt I p).left_inv (by simpa [extChartAt_source] using hsource)
end PoincareMT.RiemannianMetric
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [T3Space M] [PreconnectedSpace M]
set_option backward.isDefEq.respectTransparency false in
theorem n8n (g : RiemannianMetric n M) (O p : M) :
    ∃ U : Set M, U ∈ 𝓝 p ∧ ∀ ε : ℝ, 0 < ε → ∃ f : M → ℝ,
      (∀ x ∈ U, Qj (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f x) ∧
      (∀ x ∈ U, |f x - (g.edist O x).toReal| ≤ ε) ∧
      (∀ x ∈ U, ∀ v,
        |mvfderiv (𝓡 n) f x v| ≤ (3 / 2 : ℝ) * g.cV x v) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qm (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let e := extChartAt (𝓡 n) p
  let A : Qb (𝓡 n) p ≃L[ℝ] Qa ℝ (Fin n) :=
    (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).continuousLinearEquivAt
      ℝ p (FiberBundle.mem_baseSet_trivializationAt' p)
  let : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    FiniteDimensional.of_injective A.toLinearMap A.injective
  let ψ : M → Qb (𝓡 n) p := A.symm ∘ e
  let Φ : Qb (𝓡 n) p → M := e.symm ∘ A
  have hψ (y : M) (hy : y ∈ e.source) :
      Qj (𝓡 n) (𝓘(ℝ, Qb (𝓡 n) p)) ∞ ψ y := by
    exact A.symm.contDiff.contMDiff.contMDiffAt.comp y
      (contMDiffAt_extChartAt' (by simpa [e] using hy))
  have hΦ (z : Qb (𝓡 n) p) (hz : A z ∈ e.target) :
      Qj (𝓘(ℝ, Qb (𝓡 n) p)) (𝓡 n) ∞ Φ z := by
    have hi : Qj (𝓡 n) (𝓡 n) ∞ e.symm (A z) := by
      simpa only [modelWithCornersSelf_coe, Set.range_id, contMDiffWithinAt_univ] using
        contMDiffWithinAt_extChartAt_symm_range (n := ∞) p hz
    exact hi.comp z A.contDiff.contMDiff.contMDiffAt
  have hleft (y : M) (hy : y ∈ e.source) : Φ (ψ y) = y := by
    simp only [Φ, ψ, Function.comp_apply, A.apply_symm_apply, e.left_inv hy]
  have hright (z : Qb (𝓡 n) p) (hz : A z ∈ e.target) : ψ (Φ z) = z := by
    simp only [Φ, ψ, Function.comp_apply, e.right_inv hz, A.symm_apply_apply]
  have yI : ∀ᶠ y in 𝓝 p,
      ‖A.symm.toContinuousLinearMap ∘L
        mfderiv (𝓡 n) (𝓡 n) e y‖ < (6 / 5 : ℝ) := by
    simpa only [A, Bundle.Trivialization.symm_continuousLinearEquivAt_eq'] using
      toE (I := 𝓡 n) p (by norm_num : (1 : ℝ) < 6 / 5)
  have ano : ∀ᶠ y in 𝓝 p,
      ‖mfderiv (𝓡 n) (𝓡 n) e.symm (e y) ∘L
        A.toContinuousLinearMap‖ < (6 / 5 : ℝ) := by
    simpa only [A, Bundle.Trivialization.coe_continuousLinearEquivAt_eq',
      modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using
      toF (I := 𝓡 n) p
        (by norm_num : (1 : ℝ) < 6 / 5)
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hz₀ : A (ψ p) ∈ e.target := by
    simpa only [ψ, Function.comp_apply, A.apply_symm_apply] using e.map_source hp
  have htarget : e.target ∈ 𝓝 (e p) := by
    simpa only [modelWithCornersSelf_coe, Set.range_id, nhdsWithin_univ] using
      extChartAt_target_mem_nhdsWithin (I := 𝓡 n) p
  have htA : ∀ᶠ z in 𝓝 (ψ p), A z ∈ e.target := by
    apply A.continuous.continuousAt.eventually
    change e.target ∈ 𝓝 (A (ψ p))
    simpa only [ψ, Function.comp_apply, A.apply_symm_apply] using htarget
  have hb := (hΦ _ hz₀).continuousAt.eventually
    (show ∀ᶠ y in 𝓝 (Φ (ψ p)),
      ‖A.symm.toContinuousLinearMap ∘L mfderiv (𝓡 n) (𝓡 n) e y‖ < (6 / 5 : ℝ) ∧
      ‖mfderiv (𝓡 n) (𝓡 n) e.symm (e y) ∘L A.toContinuousLinearMap‖ < (6 / 5 : ℝ)
      from (hleft p hp).symm ▸ yI.and ano)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (htA.and hb)
  have hdΦ (z : Qb (𝓡 n) p) (hz : A z ∈ e.target) :
      mfderiv (𝓘(ℝ, Qb (𝓡 n) p)) (𝓡 n) Φ z =
        mfderiv (𝓡 n) (𝓡 n) e.symm (A z) ∘L A.toContinuousLinearMap := by
    have hi : Qf (𝓡 n) (𝓡 n) e.symm (A z) := by
      simpa only [modelWithCornersSelf_coe, Set.range_id, mdifferentiableWithinAt_univ] using
        mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 n) hz
    rw [show Φ = e.symm ∘ A from rfl, mfderiv_comp z hi A.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, A.fderiv]
  have toG (z : Qb (𝓡 n) p) (hz : z ∈ Metric.ball (ψ p) r) :
      ‖mfderiv (𝓘(ℝ, Qb (𝓡 n) p)) (𝓡 n) Φ z‖ₑ ≤ (6 / 5 : ℝ≥0) := by
    have hh := (hball hz).2.2
    have he : e (Φ z) = A z := e.right_inv (hball hz).1
    rw [he] at hh
    rw [hdΦ z (hball hz).1]
    exact_mod_cast hh.le
  let R : Qb (𝓡 n) p → ℝ := fun z ↦ (g.edist O (Φ z)).toReal
  have hR : Jf (6 / 5 : ℝ≥0) R (Metric.ball (ψ p) r) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z hz w hw
    have hh := Poincare.dNp
      (convex_ball _ _) (fun q hq ↦ (hΦ q (hball hq).1).of_le (by simp))
      toG hz hw
    have hfinite : ((6 / 5 : ℝ≥0) : ℝ≥0∞) * EDist.edist z w ≠ ⊤ := by finiteness
    have hreal := ENNReal.toReal_mono hfinite hh
    have hd : (g.edist (Φ z) (Φ w)).toReal ≤ (6 / 5 : ℝ) * dist z w := by
      simpa only [edist, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_div,
        NNReal.coe_ofNat, edist_dist, ENNReal.toReal_ofReal (dist_nonneg)] using hreal
    exact (g.cYB O (Φ z) (Φ w)).trans hd
  obtain ⟨Rext, toH, bSl⟩ := hR.extend_real
  let U := e.source ∩ ψ ⁻¹' Metric.ball (ψ p) r
  refine ⟨U, ?_, ?_⟩
  · exact inter_mem (by simpa only [e, extChartAt_source] using
        chart_source_mem_nhds (Qa ℝ (Fin n)) p)
      ((hψ p hp).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  intro ε hε
  obtain ⟨u, hu, n9j, toI, hud⟩ := Poincare.toJ toH hε
  refine ⟨u ∘ ψ, ?_, ?_, ?_⟩
  · intro x hx
    exact hu.comp_contMDiffAt (hψ x hx.1)
  · intro x hx
    have hh := toI (ψ x)
    rw [← bSl hx.2] at hh
    simpa only [R, hleft x hx.1, Function.comp_apply, Real.dist_eq] using hh
  · intro x hx v
    let := normedAddCommGroupTangentSpaceVectorSpace (e x)
    let := normedSpaceTangentSpaceVectorSpace (e x)
    let := normedAddCommGroupTangentSpaceVectorSpace (ψ x)
    let := normedSpaceTangentSpaceVectorSpace (ψ x)
    have hdx : Qf (𝓡 n) (𝓡 n) e x :=
      (contMDiffAt_extChartAt' (n := ∞)
        (by simpa only [e, extChartAt_source] using hx.1)).mdifferentiableAt (by simp)
    have hdψ : mfderiv (𝓡 n) (𝓘(ℝ, Qb (𝓡 n) p)) ψ x =
        A.symm.toContinuousLinearMap ∘L mfderiv (𝓡 n) (𝓡 n) e x := by
      rw [show ψ = A.symm ∘ e from rfl,
        mfderiv_comp x A.symm.differentiableAt.mdifferentiableAt hdx,
        mfderiv_eq_fderiv, A.symm.fderiv]
    have dOb := (hball hx.2).2.1
    rw [hleft x hx.1] at dOb
    rw [mvfderiv_comp x (hu.differentiable (by simp) (ψ x)).mdifferentiableAt
      ((hψ x hx.1).mdifferentiableAt (by simp))]
    simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
    change |fderiv ℝ u (ψ x) (mfderiv (𝓡 n) (𝓘(ℝ, Qb (𝓡 n) p)) ψ x v)| ≤ _
    rw [hdψ, ← Real.norm_eq_abs]
    have hv := (A.symm.toContinuousLinearMap ∘L mfderiv (𝓡 n) (𝓡 n) e x).le_opNorm v
    have hn : ‖v‖ = g.cV x v := rfl
    rw [hn] at hv
    have ckJ := hv.trans (mul_le_mul_of_nonneg_right dOb.le (Real.sqrt_nonneg _))
    have toK := (fderiv ℝ u (ψ x)).le_opNorm
      ((A.symm.toContinuousLinearMap ∘L mfderiv (𝓡 n) (𝓡 n) e x) v)
    apply toK.trans
    have eox := mul_le_mul (hud (ψ x)) ckJ (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ (6 / 5 : ℝ≥0))
    have hN : 0 ≤ g.cV x v := Real.sqrt_nonneg _
    norm_num only [NNReal.coe_div, NNReal.coe_ofNat] at eox
    nlinarith
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {m n : ℕ} {M N : Type*}
  [Qc M] [Qc N]
  [Qe (Qa ℝ (Fin m)) M]
  [Qe (Qa ℝ (Fin n)) N]
  [Qg (𝓡 m) ∞ M] [Qg (𝓡 n) ∞ N]
theorem d36
    (g : RiemannianMetric m M) (h : RiemannianMetric n N)
    {F : M → N} (hF : Qz (𝓡 m) (𝓡 n) 1 F)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x v, h.cV (F x) (mfderiv (𝓡 m) (𝓡 n) F x v) ≤
      C * g.cV x v) (x y : M) :
    h.edist (F x) (F y) ≤ ENNReal.ofReal C * g.edist x y := by
  let : RiemannianBundle (Qb (𝓡 m) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (Qb (𝓡 n) : N → Type _) := ⟨h.toRiemannianMetric⟩
  change riemannianEDist (𝓡 n) (F x) (F y) ≤
    ENNReal.ofReal C * riemannianEDist (𝓡 m) x y
  simp only [riemannianEDist, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hC).ne'
    ENNReal.ofReal_ne_top, le_iInf_iff]
  intro γ hγ
  let η : Path (F x) (F y) := γ.map hF.continuous
  have hη : Qz (𝓡∂ 1) (𝓡 n) 1 η := hF.comp hγ
  refine (biInf_le _ hη).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  change ‖mfderiv (𝓡∂ 1) (𝓡 n) (F ∘ γ) t 1‖ₑ ≤ _
  rw [mfderiv_comp t (hF.mdifferentiable one_ne_zero (γ t))
    (hγ.mdifferentiable one_ne_zero t)]
  dsimp only
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal (hbound (γ t) _)
theorem bSm
    (g : RiemannianMetric m M) (h : RiemannianMetric n N)
    {F : M → N} (hF : Qz (𝓡 m) (𝓡 n) 1 F)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x v, h.inner (F x) (mfderiv (𝓡 m) (𝓡 n) F x v)
      (mfderiv (𝓡 m) (𝓡 n) F x v) ≤ C ^ 2 * g.inner x v v) (x y : M) :
    h.edist (F x) (F y) ≤ ENNReal.ofReal C * g.edist x y := by
  apply d36 g h hF hC _ x y
  intro z v
  have hb := Real.sqrt_le_sqrt (hbound z v)
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le] at hb
  exact hb
end PoincareMT.RiemannianMetric
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.RiemannianMetric
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 1)) M] [Qg (𝓡 1) ∞ M]
theorem nXh (g : RiemannianMetric 1 M)
    (e : M ≃ ℝ) (he : Qz (𝓡 1) 𝓘(ℝ, ℝ) 1 e)
    (hi : Qz 𝓘(ℝ, ℝ) (𝓡 1) 1 e.symm)
    (d7 : ∀ x (v w : Qb (𝓡 1) x),
      g.inner x v w = mvfderiv (𝓡 1) e x v * mvfderiv (𝓡 1) e x w)
    (x y : M) : EDist.edist (e x) (e y) = g.edist x y := by
  have hnorm (z : M) (v : Qb (𝓡 1) z) :
      g.cV z v = |mvfderiv (𝓡 1) e z v| := by
    rw [cV, d7, Real.sqrt_mul_self_eq_abs]
  apply le_antisymm
  · simpa using g.dxK he
      (K := 1) (by norm_num)
      (fun z v => by simp [hnorm])
      x y
  · let l : ℝ → ℝ := fun t => e x + t * (e y - e x)
    let γ : ℝ → M := fun t => e.symm (l t)
    have hl : Qz 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 l := by
      apply ContDiff.contMDiff
      dsimp [l]
      fun_prop
    have hγ : Qz 𝓘(ℝ, ℝ) (𝓡 1) 1 γ := hi.comp hl
    have heq : e ∘ γ = l := by
      funext t
      exact e.apply_symm_apply (l t)
    have abx (t : ℝ) :
        mvfderiv (𝓡 1) e (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t 1) = e y - e x := by
      have hc := congrArg (fun L => L 1) (mvfderiv_comp t
        (he.mdifferentiable one_ne_zero (γ t)) (hγ.mdifferentiable one_ne_zero t))
      have hd : Qk l (e y - e x) t := by
        simpa [l] using ((hasDerivAt_id t).mul_const (e y - e x)).const_add (e x)
      have hdl : mvfderiv 𝓘(ℝ, ℝ) l t 1 = e y - e x := by
        rw [mvfderiv, mfderiv_eq_fderiv]
        change fderiv ℝ l t 1 = e y - e x
        exact hd.deriv
      rw [heq] at hc
      exact hc.symm.trans hdl
    have uj : g.pathELength γ 0 1 = EDist.edist (e x) (e y) := by
      rw [aUb]
      simp_rw [hnorm, abx]
      simp [Real.volume_Icc, edist_dist, Real.dist_eq, abs_sub_comm]
    let : Bundle.RiemannianBundle (Qb (𝓡 1) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact (Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn
      (by simp [γ, l]) (by simp [γ, l]) zero_le_one).trans_eq uj
end PoincareMT.RiemannianMetric
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.Homothety
section Bundle
variable
  {EB : Type*} [Qd EB] [Qh ℝ EB]
  {HB : Type*} [Qc HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [Qc B] [Qe HB B]
  {F : Type*} [Qd F] [Qh ℝ F]
  {E : B → Type*} [Qc (Bundle.TotalSpace F E)]
  [∀ b, Qc (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, ContinuousConstSMul ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
noncomputable def ado (g : Bundle.ContMDiffRiemannianMetric IB ∞ F E)
    (Q : ℝ) (hQ : 0 < Q) : Bundle.ContMDiffRiemannianMetric IB ∞ F E where
  inner b := Q • g.inner b
  symm b v w := congrArg (Q * ·) (g.symm b v w)
  pos b v hv := mul_pos hQ (g.pos b v hv)
  isVonNBounded b := by
    let c := Real.sqrt Q
    have hc : c ≠ 0 := (Real.sqrt_pos.2 hQ).ne'
    have hc2 : c * c = Q := Real.mul_self_sqrt hQ.le
    apply Bornology.IsVonNBounded.subset ?_
      ((g.isVonNBounded b).image (c⁻¹ • ContinuousLinearMap.id ℝ (E b)))
    intro v hv
    refine ⟨c • v, ?_, ?_⟩
    · change g.inner b (c • v) (c • v) < 1
      change Q * g.inner b v v < 1 at hv
      simpa only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc, hc2] using hv
    · change c⁻¹ • (c • v) = v
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  contMDiff := g.contMDiff.const_smul_section
theorem bHZ (g : Bundle.ContMDiffRiemannianMetric IB ∞ F E)
    (Q : ℝ) (hQ : 0 < Q) (b : B) (v w : E b) :
    (ado g Q hQ).inner b v w = Q * g.inner b v w := rfl
end Bundle
section Tangent
variable {n : ℕ} {M : Type*} {N : Type*}
  [Qc M] [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
  [Qc N] [Qe (Qa ℝ (Fin n)) N]
  [Qg (𝓡 n) ∞ N]
theorem hm5 (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (x : M) (v : Qb (𝓡 n) x) :
    h.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) =
      Real.sqrt Q * g.cV x v := by
  unfold RiemannianMetric.cV
  rw [hf x v v, Real.sqrt_mul hQ.le]
theorem s58 (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (x : M) (v : Qb (𝓡 n) x) :
    (h.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)) ^ 2 =
      Q * (g.cV x v) ^ 2 := by
  rw [hm5 g h f Q hQ hf x v, mul_pow, Real.sq_sqrt hQ.le]
theorem dkM (g : RiemannianMetric n M)
    (Q : ℝ) (hQ : 0 < Q) (x : M) (v : Qb (𝓡 n) x) :
    RiemannianMetric.cV (ado g Q hQ) x v =
      Real.sqrt Q * g.cV x v := by
  unfold RiemannianMetric.cV
  rw [bHZ, Real.sqrt_mul hQ.le]
end Tangent
end PoincareMT.Homothety
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
theorem dMF (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) (D : aok g γ) :
    als g γ ≤ D.area := by
  unfold als
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro a ⟨E, rfl⟩
    exact E.bKV
  · exact ⟨D, rfl⟩
theorem kJ3 (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) (D : aok g γ) :
    0 ≤ als g γ := by
  unfold als
  refine le_csInf ?_ ?_
  · exact ⟨D.area, D, rfl⟩
  · rintro a ⟨E, rfl⟩
    exact E.bKV
end PoincareMT
end
section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem obL (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M}
    {e : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {s : Set (Qa ℝ (Fin n))} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, Qf (𝓡 n) (𝓡 n) f (e x))
    (he : ∀ x ∈ s, Qy ℝ e x) (hinj : InjOn e s)
    (u : M → ℝ≥0∞) :
    ∫⁻ x in e '' s, ENNReal.ofReal (g.zR f x) * u (f x) =
      ∫⁻ x in s, ENNReal.ofReal (g.zR (f ∘ e) x) * u (f (e x)) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun x hx ↦ (he x hx).hasFDerivAt.hasFDerivWithinAt) hinj]
  apply setLIntegral_congr_fun hs
  intro x hx
  dsimp only
  erw [g.ocs (hf x hx) (he x hx),
    ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
end PoincareMT.RiemannianMetric
end
section
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {m n : ℕ} {M N : Type*}
  [Qc M] [Qe (Qa ℝ (Fin m)) M]
  [Qg (𝓡 m) ∞ M]
  [Qc N] [Qe (Qa ℝ (Fin n)) N]
  [Qg (𝓡 n) ∞ N]
noncomputable def fHi (g : RiemannianMetric n N)
    (e : Qa ℝ (Fin m) → N) (x : Qa ℝ (Fin m)) : ℝ :=
  Real.sqrt (Matrix.of (fun i j : Fin m => g.inner (e x)
    (mfderiv (𝓡 m) (𝓡 n) e x (EuclideanSpace.basisFun (Fin m) ℝ i))
    (mfderiv (𝓡 m) (𝓡 n) e x (EuclideanSpace.basisFun (Fin m) ℝ j)))).det
theorem tyH (g : RiemannianMetric n N)
    {e₁ e₂ : Qa ℝ (Fin m) → N} {x : Qa ℝ (Fin m)}
    (he : e₁ =ᶠ[𝓝 x] e₂) :
    g.fHi e₁ x = g.fHi e₂ x := by
  unfold fHi
  rw [he.eq_of_nhds, he.mfderiv_eq]
theorem tyG (g : RiemannianMetric n N)
    (F : M → N) (hF : Qz (𝓡 m) (𝓡 n) ∞ F)
    (hi : ∀ p, Function.Injective (mfderiv (𝓡 m) (𝓡 n) F p))
    {e : Qa ℝ (Fin m) → M} {x : Qa ℝ (Fin m)}
    (he : Qf (𝓡 m) (𝓡 m) e x) :
    zR (Induced.aOU g F hF hi) e x =
      g.fHi (F ∘ e) x := by
  have hchain := mfderiv_comp x ((hF (e x)).mdifferentiableAt (by simp)) he
  unfold zR fHi
  congr 2
  ext i j
  change g.inner (F (e x))
    (mfderiv (𝓡 m) (𝓡 n) F (e x)
      (mfderiv (𝓡 m) (𝓡 m) e x (EuclideanSpace.basisFun (Fin m) ℝ i)))
    (mfderiv (𝓡 m) (𝓡 n) F (e x)
      (mfderiv (𝓡 m) (𝓡 m) e x (EuclideanSpace.basisFun (Fin m) ℝ j))) = _
  rw [hchain]
  rfl
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem dlk (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hi : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    ∃ A : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
      (∀ v, ‖A v‖ = g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)) ∧
      |A.toContinuousLinearMap.det| = g.zR f x := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) (f x)) :=
    inferInstanceAs (FiniteDimensional ℝ (Qa ℝ (Fin n)))
  let b : Jh (Fin n) ℝ (Qb (𝓡 n) (f x)) :=
    (stdOrthonormalBasis ℝ (Qb (𝓡 n) (f x))).reindex
      (finCongr (by change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n; simp))
  let L : Qa ℝ (Fin n) →ₗ[ℝ] Qa ℝ (Fin n) :=
    b.repr.toLinearMap.comp (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
  have hL : Function.Injective L := b.repr.injective.comp hi
  let A := (LinearEquiv.ofBijective L
    ⟨hL, LinearMap.surjective_of_injective hL⟩).toContinuousLinearEquiv
  have hinner (v w : Qa ℝ (Fin n)) :
      inner ℝ (A v) (A w) =
        g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)
          (mfderiv (𝓡 n) (𝓡 n) f x w) := by
    change inner ℝ (b.repr _) (b.repr _) = _
    rw [b.repr.inner_map_map]
    rfl
  refine ⟨A, ?_, ?_⟩
  · intro v
    rw [norm_eq_sqrt_real_inner, cV, hinner]
  · have hdet := L.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin n) ℝ)
    rw [LinearMap.normDet_eq_abs_det] at hdet
    have heq : (Matrix.gram ℝ (fun i ↦ L (EuclideanSpace.basisFun (Fin n) ℝ i))) =
        Matrix.of (fun i j : Fin n => g.inner (f x)
          (mfderiv (𝓡 n) (𝓡 n) f x (EuclideanSpace.basisFun (Fin n) ℝ i))
          (mfderiv (𝓡 n) (𝓡 n) f x (EuclideanSpace.basisFun (Fin n) ℝ j))) := by
      ext i j
      exact hinner _ _
    rw [heq] at hdet
    unfold zR
    rw [← hdet]
    change |L.det| = Real.sqrt (|L.det| ^ 2)
    rw [Real.sqrt_sq (abs_nonneg _)]
set_option backward.isDefEq.respectTransparency false in
theorem kVr (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qj (𝓡 n) (𝓡 n) ∞ f x)
    (A : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (hA : ∀ v, ‖A v‖ = g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∀ᶠ y in 𝓝 x, ∀ v : Qa ℝ (Fin n),
      (1 - ε) * ‖A v‖ ≤ g.cV (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) ∧
      g.cV (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) ≤ (1 + ε) * ‖A v‖ := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qd (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
  let B : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ := fun y ↦
    (g.inner (f y)).bilinearComp
      ((mfderiv (𝓡 n) (𝓡 n) f y).comp A.symm.toContinuousLinearMap)
      ((mfderiv (𝓡 n) (𝓡 n) f y).comp A.symm.toContinuousLinearMap)
  have hB : ContinuousAt B x := by
    apply continuousAt_clm_apply.mpr
    intro v
    apply continuousAt_clm_apply.mpr
    intro w
    exact (g.faQ hf (A.symm v) (A.symm w)).continuousAt
  have iJ : ∀ᶠ y in 𝓝 x, ‖B y - B x‖ < ε := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hB ε hε)
  filter_upwards [iJ] with y hy
  intro v
  have hself (z : Qa ℝ (Fin n)) :
      B z (A v) (A v) =
        g.cV (f z) (mfderiv (𝓡 n) (𝓡 n) f z v) ^ 2 := by
    change g.inner (f z) (mfderiv (𝓡 n) (𝓡 n) f z (A.symm (A v)))
      (mfderiv (𝓡 n) (𝓡 n) f z (A.symm (A v))) = _
    rw [A.symm_apply_apply]
    unfold cV
    symm
    apply Real.sq_sqrt
    by_cases hz : mfderiv (𝓡 n) (𝓡 n) f z v = 0
    · simp [hz]
    · exact (g.pos (f z) _ hz).le
  have hcenter : B x (A v) (A v) = ‖A v‖ ^ 2 := by
    rw [hself, ← hA]
  have lZ : |g.cV (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) ^ 2 -
      ‖A v‖ ^ 2| ≤ ε * ‖A v‖ ^ 2 := by
    have h := (B y - B x).le_opNorm₂ (A v) (A v)
    simp only [sub_apply, Real.norm_eq_abs, hcenter, hself] at h
    calc
      _ ≤ ‖B y - B x‖ * ‖A v‖ * ‖A v‖ := h
      _ ≤ ε * ‖A v‖ ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hy.le) (sq_nonneg ‖A v‖)]
  have hlo := (abs_le.mp lZ).1
  have hup := (abs_le.mp lZ).2
  have hnonneg : 0 ≤ g.cV (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) :=
    Real.sqrt_nonneg _
  constructor
  · apply (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr hε₁) (norm_nonneg _)) hnonneg).mp
    nlinarith [mul_nonneg (mul_nonneg hε.le (sub_nonneg.mpr hε₁)) (sq_nonneg ‖A v‖)]
  · apply (sq_le_sq₀ hnonneg (mul_nonneg (by linarith) (norm_nonneg _))).mp
    nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg ‖A v‖),
      mul_nonneg hε.le (sq_nonneg ‖A v‖)]
theorem eKt (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qj (𝓡 n) (𝓡 n) ∞ f x)
    (A : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (hA : ∀ v, ‖A v‖ = g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v))
    {K : ℝ≥0} (hK : 1 < K) :
    ∀ᶠ y in 𝓝 x, ∀ v : Qa ℝ (Fin n),
      ‖A v‖ ≤ (K : ℝ) * g.cV (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) ∧
      g.cV (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) ≤ (K : ℝ) * ‖A v‖ := by
  have hK' : 1 < (K : ℝ) := hK
  have hK0 : 0 < (K : ℝ) := lt_trans zero_lt_one hK'
  let ε : ℝ := 1 - (K : ℝ)⁻¹
  have hε : 0 < ε := sub_pos.mpr ((inv_lt_one₀ hK0).mpr hK')
  have hε₁ : ε ≤ 1 := sub_le_self _ (inv_nonneg.mpr hK0.le)
  have hcancel : (K : ℝ) * (1 - ε) = 1 := by
    dsimp [ε]
    rw [sub_sub_cancel, mul_inv_cancel₀ hK0.ne']
  have j4 : 1 + ε ≤ (K : ℝ) := by
    have h := sq_nonneg ((K : ℝ) - 1)
    have hinv : (K : ℝ) * (K : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hK0.ne'
    dsimp [ε]
    nlinarith
  filter_upwards [g.kVr hf A hA hε hε₁] with y hy
  intro v
  constructor
  · have h := mul_le_mul_of_nonneg_left (hy v).1 hK0.le
    simpa only [← mul_assoc, hcancel, one_mul] using h
  · exact (hy v).2.trans (mul_le_mul_of_nonneg_right j4 (norm_nonneg _))
end PoincareMT.RiemannianMetric
end
section
open Set MeasureTheory Manifold Filter
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
namespace Poincare
variable {E : Type*} [Qd E] [Qh ℝ E]
  {F : Type*} [Qd F] [Qh ℝ F]
  {H : Type*} [Qc H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [Qc M] [Qe H M]
  [Bundle.RiemannianBundle (Qb I : M → Type _)]
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
set_option backward.isDefEq.respectTransparency false in
theorem eKT
    {f : M → F} {s : Set M}
    (hf : ∀ z ∈ s, Qj I (𝓘(ℝ, F)) 1 f z)
    {K : ℝ≥0} (hK : ∀ z ∈ s, ‖mfderiv I (𝓘(ℝ, F)) f z‖ₑ ≤ K)
    {γ : ℝ → M} (hγ : Qp (𝓘(ℝ, ℝ)) I 1 γ (Icc 0 1))
    (hγs : MapsTo γ (Icc 0 1) s) :
    edist (f (γ 0)) (f (γ 1)) ≤ (K : ℝ≥0∞) * pathELength I γ 0 1 := by
  let η := f ∘ γ
  have hη : Qp (𝓘(ℝ, ℝ)) (𝓘(ℝ, F)) 1 η (Icc 0 1) :=
    (show ContMDiffOn I (𝓘(ℝ, F)) 1 f s from
      fun z hz ↦ (hf z hz).contMDiffWithinAt).comp hγ hγs
  calc
    edist (f (γ 0)) (f (γ 1)) = ‖η 1 - η 0‖ₑ := by
      rw [edist_comm, edist_eq_enorm_sub]
      rfl
    _ ≤ ∫⁻ t in Icc 0 1, ‖derivWithin η (Icc 0 1) t‖ₑ :=
      enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
        (contMDiffOn_iff_contDiffOn.mp hη) zero_le_one
    _ = ∫⁻ t in Icc 0 1, ‖mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, F)) η (Icc 0 1) t 1‖ₑ := by
      simp_rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
      rfl
    _ ≤ ∫⁻ t in Icc 0 1, (K : ℝ≥0∞) * ‖mfderivWithin (𝓘(ℝ, ℝ)) I γ (Icc 0 1) t 1‖ₑ := by
      apply setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
      have hchain : mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, F)) η (Icc 0 1) t =
          (mfderiv I (𝓘(ℝ, F)) f (γ t)) ∘L
            (mfderivWithin (𝓘(ℝ, ℝ)) I γ (Icc 0 1) t) := by
        apply mfderiv_comp_mfderivWithin
        · exact (hf _ (hγs ht)).mdifferentiableAt one_ne_zero
        · exact hγ.mdifferentiableOn one_ne_zero _ ht
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc zero_lt_one _ ht
      have hF8 : mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, F)) η (Icc 0 1) t 1 =
          (mfderiv I (𝓘(ℝ, F)) f (γ t))
            (mfderivWithin (𝓘(ℝ, ℝ)) I γ (Icc 0 1) t 1) := congr($hchain 1)
      rw [hF8]
      exact (ContinuousLinearMap.le_opENorm _ _).trans
        (by gcongr; exact hK _ (hγs ht))
    _ = (K : ℝ≥0∞) * pathELength I γ 0 1 := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        pathELength_eq_lintegral_mfderivWithin_Icc]
set_option backward.isDefEq.respectTransparency false in
theorem kOJ
    {f : M → F} {p : M} {r K : ℝ≥0} (hK : 0 < K)
    (hf : ∀ z, riemannianEDist I p z < 3 * (r : ℝ≥0∞) →
      Qj I (𝓘(ℝ, F)) 1 f z)
    (hbound : ∀ z, riemannianEDist I p z < 3 * (r : ℝ≥0∞) →
      ‖mfderiv I (𝓘(ℝ, F)) f z‖ₑ ≤ K)
    {x y : M} (hx : riemannianEDist I p x < r) (hy : riemannianEDist I p y < r) :
    edist (f x) (f y) ≤ (K : ℝ≥0∞) * riemannianEDist I x y := by
  have hxy : riemannianEDist I x y < 2 * (r : ℝ≥0∞) := by
    calc
      riemannianEDist I x y ≤ riemannianEDist I x p + riemannianEDist I p y :=
        riemannianEDist_triangle
      _ < (r : ℝ≥0∞) + r := ENNReal.add_lt_add (by rwa [riemannianEDist_comm]) hy
      _ = 2 * (r : ℝ≥0∞) := (two_mul _).symm
  have hdiv : edist (f x) (f y) / (K : ℝ≥0∞) ≤ riemannianEDist I x y := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro b hb
    obtain ⟨γ, hγ0, hγ1, aFm, bxq⟩ :=
      exists_lt_of_riemannianEDist_lt (lt_min hb hxy)
    have bKQ : ∀ t ∈ Icc (0 : ℝ) 1,
        riemannianEDist I p (γ t) < 3 * (r : ℝ≥0∞) := by
      intro t ht
      have hxt : riemannianEDist I x (γ t) < 2 * (r : ℝ≥0∞) :=
        ((riemannianEDist_le_pathELength
          (aFm.mono (Icc_subset_Icc le_rfl ht.2)) hγ0 rfl ht.1).trans
          (pathELength_mono le_rfl ht.2)).trans_lt
          (bxq.trans_le (min_le_right _ _))
      calc
        riemannianEDist I p (γ t) ≤ riemannianEDist I p x + riemannianEDist I x (γ t) :=
          riemannianEDist_triangle
        _ < (r : ℝ≥0∞) + 2 * r := ENNReal.add_lt_add hx hxt
        _ = 3 * (r : ℝ≥0∞) := by ring
    have hdist := eKT hf hbound aFm bKQ
    rw [hγ0, hγ1] at hdist
    apply (ENNReal.div_le_iff (by exact_mod_cast hK.ne') ENNReal.coe_ne_top).mpr
    calc
      edist (f x) (f y) ≤ (K : ℝ≥0∞) * pathELength I γ 0 1 := hdist
      _ ≤ b * K := by
        rw [mul_comm b]
        exact mul_le_mul_right (bxq.le.trans (min_le_left _ _)) _
  simpa only [mul_comm] using (ENNReal.div_le_iff
    (by exact_mod_cast hK.ne') ENNReal.coe_ne_top).mp hdiv
variable [Qg I 1 M] [RegularSpace M]
  [Qm E (Qb I : M → Type _)]
set_option backward.isDefEq.respectTransparency false in
theorem kNA
    {f : M → F} {s : Set M} {p : M} (hs : s ∈ 𝓝 p)
    (hf : ∀ z ∈ s, Qj I (𝓘(ℝ, F)) 1 f z)
    {K : ℝ≥0} (hK : 0 < K)
    (hbound : ∀ z ∈ s, ‖mfderiv I (𝓘(ℝ, F)) f z‖ₑ ≤ K) :
    ∃ v ∈ 𝓝 p, v ⊆ s ∧ ∀ x ∈ v, ∀ y ∈ v,
      edist (f x) (f y) ≤ (K : ℝ≥0∞) * riemannianEDist I x y := by
  obtain ⟨c, hc, hcs⟩ := setOfPred_riemannianEDist_lt_subset_nhds I hs
  let r : ℝ≥0 := c / 3
  have hr : 0 < r := by dsimp [r]; positivity
  have h3r : 3 * (r : ℝ≥0∞) = c := by
    exact_mod_cast (show (3 : ℝ≥0) * (c / 3) = c by
      rw [mul_div_cancel₀ _ (by norm_num)])
  have hball : {z | riemannianEDist I p z < 3 * (r : ℝ≥0∞)} ⊆ s := by
    simpa only [h3r] using hcs
  refine ⟨{z | riemannianEDist I p z < r},
    eventually_riemannianEDist_lt I p (by exact_mod_cast hr), ?_, ?_⟩
  · intro z hz
    apply hball
    change riemannianEDist I p z < (r : ℝ≥0∞) at hz
    exact hz.trans_le (by nth_rw 1 [← one_mul (r : ℝ≥0∞)]; gcongr; norm_num)
  · intro x hx y hy
    exact kOJ hK
      (fun z hz ↦ hf z (hball hz)) (fun z hz ↦ hbound z (hball hz)) hx hy
end Poincare
end
section
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qc M]
  [Qq M] [Qv M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
omit [Qq M] [Qv M] [T3Space M] in
set_option backward.isDefEq.respectTransparency false in
private theorem tx2 (g : RiemannianMetric n M) (p : M) :
    ∃ C : ℝ≥0, ∃ r : ℝ, 0 < r ∧
      Metric.ball (extChartAt (𝓡 n) p p) r ⊆ (extChartAt (𝓡 n) p).target ∧
      ∀ z ∈ Metric.ball (extChartAt (𝓡 n) p p) r,
      ∀ w ∈ Metric.ball (extChartAt (𝓡 n) p p) r,
        g.edist ((extChartAt (𝓡 n) p).symm z) ((extChartAt (𝓡 n) p).symm w) ≤
          (C : ℝ≥0∞) * EDist.edist z w := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qm (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  obtain ⟨C, _, hC⟩ := eventually_enorm_mfderivWithin_symm_extChartAt_lt (𝓡 n) p
  have hbound : ∀ᶠ z in 𝓝 (extChartAt (𝓡 n) p p),
      ‖mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm z‖ₑ < C := by
    simpa only [modelWithCornersSelf_coe, range_id, nhdsWithin_univ,
      mfderivWithin_univ] using hC
  have htarget : (extChartAt (𝓡 n) p).target ∈ 𝓝 (extChartAt (𝓡 n) p p) := by
    simpa only [modelWithCornersSelf_coe, range_id, nhdsWithin_univ] using
      extChartAt_target_mem_nhdsWithin (I := 𝓡 n) p
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem htarget hbound)
  refine ⟨C, r, hr, fun z hz ↦ (hball hz).1, fun z hz w hw ↦ ?_⟩
  apply Poincare.dNp (convex_ball _ _) ?_ ?_ hz hw
  · intro y hy
    simpa only [modelWithCornersSelf_coe, range_id, contMDiffWithinAt_univ] using
      contMDiffWithinAt_extChartAt_symm_range (I := 𝓡 n) (n := 1) p (hball hy).1
  · exact fun y hy ↦ (hball hy).2.le
set_option backward.isDefEq.respectTransparency false in
theorem tx3 (g : RiemannianMetric n M) :
    IsLocallyFiniteMeasure (e6 g) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qm (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Jc M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have : IsLocallyFiniteMeasure (Measure.hausdorffMeasure (n : ℝ) : Measure M) := by
    refine ⟨fun p ↦ ?_⟩
    obtain ⟨C, r, hr, _, hdist⟩ := tx2 g p
    let e := extChartAt (𝓡 n) p
    let B := Metric.ball (e p) r
    let U := e.source ∩ e ⁻¹' B
    have hU : U ∈ 𝓝 p := inter_mem
      (by simpa only [e, extChartAt_source] using
        chart_source_mem_nhds (Qa ℝ (Fin n)) p)
      ((continuousAt_extChartAt p).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
    have hsub : U ⊆ e.symm '' B := by
      intro y hy
      exact ⟨e y, hy.2, e.left_inv hy.1⟩
    have zO : Jf C e.symm B := hdist
    have hB : (Measure.hausdorffMeasure (n : ℝ) :
        Measure (Qa ℝ (Fin n))) B < ⊤ :=
      (measure_mono Metric.ball_subset_closedBall).trans_lt
        (isCompact_closedBall _ _).measure_lt_top
    refine ⟨U, hU, lt_of_le_of_lt (measure_mono hsub) ?_⟩
    apply lt_of_le_of_lt (zO.hausdorffMeasure_image_le (by positivity))
    exact ENNReal.mul_lt_top (by finiteness) hB
  change IsLocallyFiniteMeasure (Measure.euclideanHausdorffMeasure n : Measure M)
  rw [Measure.euclideanHausdorffMeasure_def]
  infer_instance
attribute [instance] tx3
theorem cy3 (g : RiemannianMetric n M)
    {s : Set M} (hs : Qr s) : e6 g s < ⊤ :=
  hs.measure_lt_top
theorem hn6 (g : RiemannianMetric n M)
    {f : M → ℝ} (hf : Qu f) (hcompact : Qt f) :
    Integrable f (e6 g) :=
  hf.integrable_of_hasCompactSupport hcompact
instance tx4 [SecondCountableTopology M]
    (g : RiemannianMetric n M) : SigmaFinite (e6 g) := by
  infer_instance
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Matrix
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
def eKS (g : RiemannianMetric n M) (x : M) : ℝ :=
  Real.sqrt (Matrix.of (fun i j : Fin n => g.inner x
    (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j))).det
def cGX (g h : RiemannianMetric n M) (x : M) : ℝ :=
  g.eKS x / h.eKS x
theorem kVo (g : RiemannianMetric n M) (x : M) :
    0 < g.eKS x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A : Qa ℝ (Fin n) →ₗ[ℝ] Qb (𝓡 n) x := LinearMap.id
  apply Real.sqrt_pos.mpr
  change 0 < (Matrix.gram ℝ (fun i : Fin n => A
    (EuclideanSpace.basisFun (Fin n) ℝ i))).det
  exact (Matrix.posDef_gram_of_linearIndependent
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.map' A
      (LinearMap.ker_eq_bot.mpr (fun _ _ h => h)))).det_pos
theorem tyh (g h : RiemannianMetric n M) (x : M) :
    0 < g.cGX h x :=
  div_pos (g.kVo x) (h.kVo x)
theorem oct
    (g : RiemannianMetric n M) (f : Qa ℝ (Fin n) → M)
    (x : Qa ℝ (Fin n)) :
    g.zR f x =
      |(mfderiv (𝓡 n) (𝓡 n) f x).det| * g.eKS (f x) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let T : Qa ℝ (Fin n) →ₗ[ℝ] Qa ℝ (Fin n) :=
    (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
  let B := (g.inner (f x)).toBilinForm
  have hB : Matrix.of (fun i j : Fin n => g.inner (f x)
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) =
      (LinearMap.BilinForm.toMatrix b) B := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hBT : Matrix.of (fun i j : Fin n => g.inner (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x (EuclideanSpace.basisFun (Fin n) ℝ i))
      (mfderiv (𝓡 n) (𝓡 n) f x (EuclideanSpace.basisFun (Fin n) ℝ j))) =
      (LinearMap.BilinForm.toMatrix b) (B.comp T T) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  unfold zR eKS
  rw [hB, hBT, LinearMap.BilinForm.toMatrix_comp b b,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix]
  change Real.sqrt (T.det * ((LinearMap.BilinForm.toMatrix b) B).det * T.det) = _
  rw [show T.det * ((LinearMap.BilinForm.toMatrix b) B).det * T.det =
      T.det ^ 2 * ((LinearMap.BilinForm.toMatrix b) B).det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl
theorem kVp
    (g h : RiemannianMetric n M) (f : Qa ℝ (Fin n) → M)
    (x : Qa ℝ (Fin n))
    (hi : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    g.cGX h (f x) =
      g.zR f x / h.zR f x := by
  let T : Qa ℝ (Fin n) →ₗ[ℝ] Qa ℝ (Fin n) :=
    (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
  have hdet : T.det ≠ 0 := fun hzero =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero) (LinearMap.ker_eq_bot.mpr hi)
  rw [g.oct,
    h.oct]
  change g.eKS (f x) / h.eKS (f x) =
    (|T.det| * g.eKS (f x)) / (|T.det| * h.eKS (f x))
  field_simp [abs_ne_zero.mpr hdet, (h.kVo (f x)).ne']
end PoincareMT.RiemannianMetric
end
end
section
set_option autoImplicit true
open PoincareMT Bundle
open scoped ContDiff Manifold Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Poincare.Gluing
universe u v w
theorem avO.jjg
    {n : ℕ}
    {A : Type v} {P : A -> Type w}
    [forall i, Qc (P i)]
    [forall i, Qe (Qa ℝ (Fin n)) (P i)]
    [forall i, Qg (𝓡 n) ∞ (P i)]
    (D : avO P)
    [Qe (Qa ℝ (Fin n)) (Quotient D.setoid)]
    [Qg (𝓡 n) ∞ (Quotient D.setoid)]
    (g : forall i, RiemannianMetric n (P i))
    (hq : forall i, Jb (𝓡 n) (𝓡 n) ∞ (D.include i))
    (ht : forall i j, Qp (𝓡 n) (𝓡 n) ∞
      (D.transition i j) (D.transition i j).source)
    (hg : forall i j (p : P i), p ∈ (D.transition i j).source ->
      forall a b : Qb (𝓡 n) p,
        (g i).inner p a b =
          (g j).inner (D.transition i j p)
            (mfderiv (𝓡 n) (𝓡 n) (D.transition i j) p a)
            (mfderiv (𝓡 n) (𝓡 n) (D.transition i j) p b)) :
    ∃! gQ : RiemannianMetric n (Quotient D.setoid),
      forall i (p : P i) (a b : Qb (𝓡 n) p),
        (g i).inner p a b =
          gQ.inner (D.include i p)
            (mfderiv (𝓡 n) (𝓡 n) (D.include i) p a)
            (mfderiv (𝓡 n) (𝓡 n) (D.include i) p b) := by
  apply eoe g D.include hq
  · intro q
    induction q using Quotient.inductionOn with
    | h p => exact ⟨p.1, p.2, rfl⟩
  · intro i j p p' heq a b a' b' ha hb
    obtain ⟨hp, he⟩ := (D.bZv i j p p').mp heq
    change D.transition i j p = p' at he
    subst p'
    have iJ : D.include j ∘ D.transition i j =ᶠ[𝓝 p] D.include i := by
      filter_upwards [(D.transition i j).open_source.mem_nhds hp] with x hx
      exact ((D.bZv i j x _).mpr ⟨hx, rfl⟩).symm
    have hdt := ((ht i j).contMDiffAt ((D.transition i j).open_source.mem_nhds hp)).mdifferentiableAt (by simp)
    have hderiv :
        (mfderiv (𝓡 n) (𝓡 n) (D.include j) (D.transition i j p)).comp
          (mfderiv (𝓡 n) (𝓡 n) (D.transition i j) p) =
        mfderiv (𝓡 n) (𝓡 n) (D.include i) p := by
      rw [← mfderiv_comp p ((hq j).mdifferentiable (by simp) _) hdt]
      exact iJ.mfderiv_eq
    let L : P j -> (Qa ℝ (Fin n)) ≃L[ℝ] (Qa ℝ (Fin n)) :=
      fun x => (hq j).mfderivToContinuousLinearEquiv (by simp) x
    have bgS : mfderiv (𝓡 n) (𝓡 n) (D.transition i j) p a = a' := by
      apply (L (D.transition i j p)).injective
      have hv := congrArg (fun f : (Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)) => f a) hderiv
      exact hv.trans ha
    have hbeq : mfderiv (𝓡 n) (𝓡 n) (D.transition i j) p b = b' := by
      apply (L (D.transition i j p)).injective
      have hv := congrArg (fun f : (Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)) => f b) hderiv
      exact hv.trans hb
    have hm := hg i j p hp a b
    simpa only [bgS, hbeq] using hm
end Poincare.Gluing
end
end
section
open Set
open scoped Manifold ContDiff Bundle
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace PoincareMT.RiemannianMetric
def jjk : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,ℝ) ∞ ℝ
    (Qb 𝓘(ℝ,ℝ) : ℝ → Type _) :=
  { riemannianMetricVectorSpace ℝ with
    contMDiff := (riemannianMetricVectorSpace ℝ).contMDiff.of_le le_top }
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
local instance aeY9 :
    Qe (Qa ℝ (Fin n) × ℝ) (M × ℝ) :=
  prodChartedSpace (Qa ℝ (Fin n)) M ℝ ℝ
def alu (n : ℕ) :
    (Qa ℝ (Fin n) × ℝ) ≃L[ℝ] Qa ℝ (Fin (n+1)) :=
  (ContinuousLinearEquiv.prodComm ℝ _ _).trans (Poincare.EuclideanSpace.eGU n)
@[instance_reducible]
def aAN : Qe (Qa ℝ (Fin (n+1))) (M × ℝ) :=
  Poincare.Manifold.eG0 (M := M × ℝ) (alu n)
theorem aKB :
    let := aAN (n := n) (M := M)
    Qg (𝓡 (n+1)) ∞ (M × ℝ) := by
  let : Qg 𝓘(ℝ,Qa ℝ (Fin n) × ℝ) ∞ (M × ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓡 n) (I' := 𝓘(ℝ,ℝ)) M ℝ
  exact Poincare.Manifold.spu (M := M × ℝ) (alu n)
def bN9 :
    let := aAN (n := n) (M := M)
    (M × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ,ℝ), 𝓡 (n+1)⟯ (M × ℝ) := by
  let : Qg 𝓘(ℝ,Qa ℝ (Fin n) × ℝ) ∞ (M × ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓡 n) (I' := 𝓘(ℝ,ℝ)) M ℝ
  let := aAN (n := n) (M := M)
  simpa only [modelWithCornersSelf_prod] using
    Poincare.Manifold.spv (M := M × ℝ) (alu n)
def c69 (g : PoincareMT.RiemannianMetric n M) :
    let := aAN (n := n) (M := M)
    let := aKB (n := n) (M := M)
    PoincareMT.RiemannianMetric (n+1) (M × ℝ) := by
  let := aAN (n := n) (M := M)
  let := aKB (n := n) (M := M)
  let e := bN9 (n := n) (M := M)
  apply Induced.aOU (product g jjk) e.symm e.symm.contMDiff
  intro x
  have hh := mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) (e.symm x))
    (e.symm.contMDiff.mdifferentiable (by simp) x)
  have hid : (e : M × ℝ → M × ℝ) ∘ e.symm = id := funext e.apply_symm_apply
  rw [hid, mfderiv_id] at hh
  exact Function.LeftInverse.injective (fun v => (congrArg (fun L => L v) hh).symm)
theorem eHa (g : PoincareMT.RiemannianMetric n M) :
    let := aAN (n := n) (M := M)
    let := aKB (n := n) (M := M)
    let e := bN9 (n := n) (M := M)
    ∀ (z : M × ℝ) (v w : Qb ((𝓡 n).prod 𝓘(ℝ,ℝ)) z),
      (c69 g).inner (e z)
        (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z v)
        (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z w) =
      g.inner z.1 v.1 w.1 + v.2 * w.2 := by
  let := aAN (n := n) (M := M)
  let := aKB (n := n) (M := M)
  let e := bN9 (n := n) (M := M)
  dsimp only
  intro z v w
  have hh := mfderiv_comp z (e.symm.contMDiff.mdifferentiable (by simp) (e z))
    (e.contMDiff.mdifferentiable (by simp) z)
  have hid : (e.symm : M × ℝ → M × ℝ) ∘ e = id := funext e.symm_apply_apply
  rw [hid, mfderiv_id] at hh
  change (product g jjk).inner (e.symm (e z))
    (mfderiv (𝓡 (n+1)) ((𝓡 n).prod 𝓘(ℝ,ℝ)) e.symm (e z)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z v))
    (mfderiv (𝓡 (n+1)) ((𝓡 n).prod 𝓘(ℝ,ℝ)) e.symm (e z)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z w)) = _
  have hv := congrArg (fun L => L v) hh
  have hw := congrArg (fun L => L w) hh
  change v = mfderiv (𝓡 (n+1)) ((𝓡 n).prod 𝓘(ℝ,ℝ)) e.symm (e z)
    (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z v) at hv
  change w = mfderiv (𝓡 (n+1)) ((𝓡 n).prod 𝓘(ℝ,ℝ)) e.symm (e z)
    (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z w) at hw
  rw [← hv, ← hw, e.symm_apply_apply, kNY]
  change g.inner z.1 v.1 w.1 + inner ℝ v.2 w.2 = _
  simp only [RCLike.inner_apply, conj_trivial]
  ring
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.q6
variable {V : Type*} [Qd V] [Qh ℂ V]
  [Qh ℝ V] [IsScalarTower ℝ ℂ V] [Jd V]
noncomputable def dMW (A : ℂ → V →L[ℂ] V) (z : ℂ) : V →L[ℂ] V :=
  ∑' j, b4H A j z
theorem jia {A : ℂ → V →L[ℂ] V}
    (hA : Qw ℝ 1 A) (hc : Qt A)
    {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hq1 : q < 1)
    (cQ : 2 * ceF * a ≤ q)
    (hAb : ∀ z, ‖A z‖ ≤ a) (bVU : ∀ z, ‖fderiv ℝ A z‖ ≤ a) (z : ℂ) :
    Summable (fun j => b4H A j z) ∧
      Summable (fun j => fderiv ℝ (b4H A j) z) := by
  have hb := jib hA hc ha hq cQ hAb bVU
  have ow : Summable (fun j : ℕ => q ^ j) := summable_geometric_of_lt_one hq hq1
  constructor
  · exact Summable.of_norm_bounded (f := fun j => b4H A j z)
      ow (fun j => (hb j z).1)
  · apply Summable.of_norm_bounded
      (f := fun j => fderiv ℝ (b4H A j) z) ow
    intro j
    exact (hb j z).2
theorem nVg {A : ℂ → V →L[ℂ] V}
    (hA : Qw ℝ 1 A) (hc : Qt A)
    {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hq1 : q < 1)
    (cQ : 2 * ceF * a ≤ q)
    (hAb : ∀ z, ‖A z‖ ≤ a) (bVU : ∀ z, ‖fderiv ℝ A z‖ ≤ a) (z : ℂ) :
    HasFDerivAt (dMW A)
      (∑' j, fderiv ℝ (b4H A j) z) z := by
  have hb := jib hA hc ha hq cQ hAb bVU
  exact hasFDerivAt_tsum (summable_geometric_of_lt_one hq hq1)
    (fun j w => ((jic hA hc j).differentiable (by simp) w).hasFDerivAt)
    (fun j w => (hb j w).2)
    (jia hA hc ha hq hq1 cQ hAb bVU 0).1 z
theorem sPK {A : ℂ → V →L[ℂ] V}
    (hA : Qw ℝ 1 A) (hc : Qt A)
    {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hq1 : q < 1)
    (cQ : 2 * ceF * a ≤ q)
    (hAb : ∀ z, ‖A z‖ ≤ a) (bVU : ∀ z, ‖fderiv ℝ A z‖ ≤ a) :
    Qw ℝ 1 (dMW A) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨fun z => ∑' j, fderiv ℝ (b4H A j) z, ?_,
    nVg hA hc ha hq hq1 cQ hAb bVU⟩
  apply continuous_tsum
    (fun j => (jic hA hc j).continuous_fderiv (by simp))
    (summable_geometric_of_lt_one hq hq1)
  exact fun j z => (jib hA hc ha hq cQ hAb bVU j z).2
theorem sPL {A : ℂ → V →L[ℂ] V}
    (hA : Qw ℝ 1 A) (hc : Qt A)
    {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hq1 : q < 1)
    (cQ : 2 * ceF * a ≤ q)
    (hAb : ∀ z, ‖A z‖ ≤ a) (bVU : ∀ z, ‖fderiv ℝ A z‖ ≤ a) (z : ℂ) :
    ‖dMW A z - 1‖ ≤ (1 - q)⁻¹ - 1 := by
  have hs := (jia hA hc ha hq hq1 cQ hAb bVU z).1
  have heq : dMW A z - 1 = ∑' j, b4H A (j + 1) z := by
    rw [dMW, hs.tsum_eq_zero_add]
    simp only [b4H, add_sub_cancel_left]
  rw [heq]
  apply tsum_of_norm_bounded
  · convert! (hasSum_nat_add_iff' 1).mpr (hasSum_geometric_of_lt_one hq hq1) using 1
    simp
  · intro j
    exact (jib hA hc ha hq cQ hAb bVU (j + 1) z).1
theorem sPM {A : ℂ → V →L[ℂ] V}
    (hA : Qw ℝ 1 A) (hc : Qt A)
    {a : ℝ} (ha : 0 ≤ a) (cQ : 2 * ceF * a ≤ 1 / 4)
    (hAb : ∀ z, ‖A z‖ ≤ a) (bVU : ∀ z, ‖fderiv ℝ A z‖ ≤ a) (z : ℂ) :
    IsUnit (dMW A z) := by
  have hb := sPL hA hc ha
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    cQ hAb bVU z
  have hlt : ‖1 - dMW A z‖ < 1 := by
    rw [norm_sub_rev]
    norm_num at hb
    linarith
  simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hlt
end PoincareMT.q6
end
section
set_option autoImplicit true
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace PoincareMT.q6
variable {E : Type*} [Qd E] [Qh ℝ E]
  [FiniteDimensional ℝ E]
theorem sP8 {Y : Type*} [Qc Y]
    {K : Set Y} (hK : Qr K) (B : Y → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : Qi B K) (hpos : ∀ y ∈ K, ∀ v ≠ 0, 0 < B y v v) :
    ∃ a > 0, ∀ y ∈ K, ∀ v, a * ‖v‖ ^ 2 ≤ B y v v := by
  have hc : Qi (fun q : Y × E => B q.1 q.2 q.2)
      (K ×ˢ Metric.sphere 0 1) :=
    ((hB.comp continuous_fst.continuousOn (fun _ h => h.1)).clm_apply
      continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  obtain ⟨a, ha, hab⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_forall_le' hc
    (a := 0) (by
      intro q hq
      apply hpos q.1 hq.1 q.2
      intro hq0
      have := hq.2
      simp [hq0] at this)
  refine ⟨a, ha, ?_⟩
  intro y hy v
  by_cases hv : v = 0
  · simp [hv]
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : w ∈ Metric.sphere (0 : E) 1 := by
    simp [w, norm_smul, norm_inv, hnv]
  have hb := hab (y, w) ⟨hy, hw⟩
  have jg : B y w w * ‖v‖ ^ 2 = B y v v := by
    dsimp only [w]
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp
  have := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖v‖)
  simpa only [jg] using this
section Integral
variable {X Y : Type*} [Qq X] {mu : Measure X}
  [UniformSpace Y] [CompactSpace Y] [Qq Y] [Qv Y]
  [Qq E] [Qv E]
local instance : Qq (E →L[ℝ] E →L[ℝ] ℝ) := borel _
local instance : Qv (E →L[ℝ] E →L[ℝ] ℝ) := ⟨rfl⟩
end Integral
end PoincareMT.q6
end
end
section
open Complex MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.q6
variable {V : Type*} [Qd V] [Qh ℝ V]
private theorem nUR {f : ℂ → V}
    (hf : Qw ℝ 1 f) (z : ℂ) :
    Qu (fun p : ℝ × ℝ => fderiv ℝ f (z - circleMap 0 p.1 p.2)) := by
  apply (hf.continuous_fderiv (by simp)).comp
  simp only [circleMap_zero]
  fun_prop
theorem kL6 {f : ℂ → V}
    (hf : Qw ℝ 1 f) (z : ℂ) :
    Qu (fun p : ℝ × ℝ =>
      deriv (fun r : ℝ => f (z - circleMap 0 r p.2)) p.1) := by
  simp_rw [(kL7 (hf.differentiable (by simp)) z _ _).deriv]
  have h := nUR hf z
  apply Continuous.neg
  apply Continuous.clm_apply h
  simp only [circleMap_zero]
  fun_prop
theorem nUS {f : ℂ → V}
    (hf : Qw ℝ 1 f) (z : ℂ) :
    Qu (fun p : ℝ × ℝ =>
      deriv (fun θ : ℝ => f (z - circleMap 0 p.1 θ)) p.2) := by
  simp_rw [(kL8 (hf.differentiable (by simp)) z _ _).deriv]
  apply Continuous.smul (continuous_fst.neg)
  apply Continuous.clm_apply (nUR hf z)
  simp only [circleMap_zero]
  fun_prop
variable [Jd V]
theorem sOw {f : ℂ → V}
    (hf : Qw ℝ 1 f) (z : ℂ) (r : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi,
      deriv (fun t : ℝ => f (z - circleMap 0 r t)) θ) = 0 := by
  have hc := (nUS hf z).comp
    ((continuous_const (y := r)).prodMk continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => (kL8
      (hf.differentiable (by simp)) z r θ).differentiableAt.hasDerivAt)
    (hc.intervalIntegrable _ _)]
  have he : circleMap 0 r (-Real.pi) = circleMap 0 r Real.pi := by
    have h := (periodic_circleMap 0 r) (-Real.pi)
    convert h.symm using 1
    congr 1
    ring
  rw [he, sub_self]
theorem sOx {f : ℂ → V}
    (hf : Qw ℝ 1 f) (z : ℂ) (θ : ℝ) :
    (∫ r in (0 : ℝ)..3,
      deriv (fun s : ℝ => f (z - circleMap 0 s θ)) r) =
      f (z - circleMap 0 3 θ) - f z := by
  have hc := (kL6 hf z).comp
    (continuous_id.prodMk (continuous_const (y := θ)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => (kL7
      (hf.differentiable (by simp)) z r θ).differentiableAt.hasDerivAt)
    (hc.intervalIntegrable _ _)]
  simp only [circleMap_zero_radius, Function.const_apply, sub_zero]
end PoincareMT.q6
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.beW
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
noncomputable def bp2 (g : RiemannianMetric n M)
    (X Y Z : (x : M) → Qb (𝓡 n) x) (x : M) : ℝ :=
  mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) +
  mvfderiv (𝓡 n) (fun y ↦ g.inner y (Z y) (X y)) x (Y x) -
  mvfderiv (𝓡 n) (fun y ↦ g.inner y (X y) (Y y)) x (Z x) +
  g.inner x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x) -
  g.inner x (Y x) (VectorField.mlieBracket (𝓡 n) X Z x) -
  g.inner x (X x) (VectorField.mlieBracket (𝓡 n) Y Z x)
variable (g : RiemannianMetric n M)
  {X X' Y Y' Z Z' : (x : M) → Qb (𝓡 n) x} {x : M}
theorem cGm
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
    Qf (𝓡 n) 𝓘(ℝ, ℝ) (fun y ↦ g.inner y (Y y) (Z y)) x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact hY.inner_bundle hZ
theorem sFd
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x)
    (hZ' : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z') x) :
    bp2 g X Y (Z + Z') x = bp2 g X Y Z x + bp2 g X Y Z' x := by
  simp only [bp2, Pi.add_apply, map_add, add_apply,
    mvfderiv_fun_add (cGm g hY hZ) (cGm g hY hZ'),
    mvfderiv_fun_add (cGm g hZ hX) (cGm g hZ' hX),
    VectorField.mlieBracket_add_right hZ hZ']
  ring
theorem sFe {f : M → ℝ}
    (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
    bp2 g X Y (f • Z) x = f x * bp2 g X Y Z x := by
  simp only [bp2, Pi.smul_apply', map_smul, smul_apply,
    smul_eq_mul, VectorField.mlieBracket_smul_right hf hZ, map_add,
    add_apply,
    mvfderiv_fun_mul hf (cGm g hY hZ),
    mvfderiv_fun_mul hf (cGm g hZ hX)]
  simp only [g.symm x]
  ring
theorem sFf
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
    (hX' : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X') x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
    bp2 g (X + X') Y Z x = bp2 g X Y Z x + bp2 g X' Y Z x := by
  simp only [bp2, Pi.add_apply, map_add, add_apply,
    mvfderiv_fun_add (cGm g hZ hX) (cGm g hZ hX'),
    mvfderiv_fun_add (cGm g hX hY) (cGm g hX' hY),
    VectorField.mlieBracket_add_left hX hX']
  ring
theorem sFg {f : M → ℝ}
    (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
    bp2 g (f • X) Y Z x = f x * bp2 g X Y Z x := by
  simp only [bp2, Pi.smul_apply', map_smul, smul_apply,
    smul_eq_mul, VectorField.mlieBracket_smul_left hf hX, map_add,
    add_apply,
    mvfderiv_fun_mul hf (cGm g hZ hX),
    mvfderiv_fun_mul hf (cGm g hX hY)]
  simp only [g.symm x]
  ring
theorem sFh
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (hY' : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y') x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
    bp2 g X (Y + Y') Z x = bp2 g X Y Z x + bp2 g X Y' Z x := by
  simp only [bp2, Pi.add_apply, map_add, add_apply,
    mvfderiv_fun_add (cGm g hY hZ) (cGm g hY' hZ),
    mvfderiv_fun_add (cGm g hX hY) (cGm g hX hY'),
    VectorField.mlieBracket_add_right hY hY', VectorField.mlieBracket_add_left hY hY']
  ring
theorem sFi {f : M → ℝ}
    (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
    bp2 g X (f • Y) Z x = f x * bp2 g X Y Z x +
      2 * mvfderiv (𝓡 n) f x (X x) * g.inner x (Y x) (Z x) := by
  simp only [bp2, Pi.smul_apply', map_smul, smul_apply,
    smul_eq_mul, VectorField.mlieBracket_smul_left hf hY,
    VectorField.mlieBracket_smul_right hf hY, map_add, add_apply,
    mvfderiv_fun_mul hf (cGm g hY hZ),
    mvfderiv_fun_mul hf (cGm g hX hY)]
  simp only [g.symm x]
  ring
theorem sFj
    (_hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
    (_hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (_hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
    bp2 g X Y Z x - bp2 g Y X Z x =
      2 * g.inner x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x) := by
  have h₁ : (fun y ↦ g.inner y (X y) (Z y)) =
      (fun y ↦ g.inner y (Z y) (X y)) := by
    funext y; exact g.symm y _ _
  have h₂ : (fun y ↦ g.inner y (Y y) (X y)) =
      (fun y ↦ g.inner y (X y) (Y y)) := by
    funext y; exact g.symm y _ _
  have h₃ : (fun y ↦ g.inner y (Z y) (Y y)) =
      (fun y ↦ g.inner y (Y y) (Z y)) := by
    funext y; exact g.symm y _ _
  simp only [bp2]
  rw [h₁, h₂, h₃, VectorField.mlieBracket_swap_apply]
  simp only [map_neg, neg_apply, g.symm x]
  ring
theorem sFk
    (_hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
    (_hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (_hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
    bp2 g X Y Z x + bp2 g X Z Y x =
      2 * mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) := by
  have h₁ : (fun y ↦ g.inner y (Z y) (X y)) =
      (fun y ↦ g.inner y (X y) (Z y)) := by
    funext y; exact g.symm y _ _
  have h₂ : (fun y ↦ g.inner y (X y) (Z y)) =
      (fun y ↦ g.inner y (Z y) (X y)) := by
    funext y; exact g.symm y _ _
  have h₃ : (fun y ↦ g.inner y (X y) (Y y)) =
      (fun y ↦ g.inner y (Y y) (X y)) := by
    funext y; exact g.symm y _ _
  have h₄ : (fun y ↦ g.inner y (Z y) (Y y)) =
      (fun y ↦ g.inner y (Y y) (Z y)) := by
    funext y; exact g.symm y _ _
  have hb₁ : VectorField.mlieBracket (𝓡 n) X Y x =
      -VectorField.mlieBracket (𝓡 n) Y X x :=
    VectorField.mlieBracket_swap_apply
  have hb₂ : VectorField.mlieBracket (𝓡 n) X Z x =
      -VectorField.mlieBracket (𝓡 n) Z X x :=
    VectorField.mlieBracket_swap_apply
  have hb₃ : VectorField.mlieBracket (𝓡 n) Z Y x =
      -VectorField.mlieBracket (𝓡 n) Y Z x :=
    VectorField.mlieBracket_swap_apply
  simp only [bp2]
  rw [h₁, h₂, h₃, h₄, hb₁, hb₂, hb₃]
  simp only [map_neg, neg_apply, g.symm x]
  ring
end PoincareMT.beW
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem glY (D : aO g)
    (X Y Z : (x : M) → Qb (𝓡 n) x) (x : M) :
    D.abO Y X Z x = -D.abO X Y Z x := by
  unfold abO
  rw [VectorField.mlieBracket_swap_apply (V := Y) (W := X), map_neg]
  abel
theorem sES (D : aO g) (x : M)
    (u v w : Qb (𝓡 n) x) :
    D.curvature x v u w = -D.curvature x u v w :=
  D.glY
    (FiberBundle.extend (Qa ℝ (Fin n)) u)
    (FiberBundle.extend (Qa ℝ (Fin n)) v)
    (FiberBundle.extend (Qa ℝ (Fin n)) w) x
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qq M] [Qv M] [T3Space M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
noncomputable def a3R : ℝ≥0∞ :=
  MeasureTheory.volume (Metric.ball (0 : Qa ℝ (Fin 3)) 1)
noncomputable def e9x : ℝ≥0∞ :=
  MeasureTheory.Measure.hausdorffMeasure (3 : ℝ)
    (Metric.ball (0 : Qa ℝ (Fin 3)) 1)
noncomputable def enk : ℝ≥0∞ :=
  a3R / e9x
noncomputable def RiemannianMetric.cOu
    (g : RiemannianMetric 3 M) : @MeasureTheory.Measure M inferInstance :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qm (Qa ℝ (Fin 3))
      (Qb (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : Jc M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  MeasureTheory.Measure.hausdorffMeasure (3 : ℝ)
noncomputable def dj0 (g : RiemannianMetric 3 M) :
    @MeasureTheory.Measure M inferInstance :=
  m7 g
theorem sEK (g : RiemannianMetric 3 M) :
    dj0 g = enk • g.cOu := rfl
def kJm (g : RiemannianMetric 3 M) : Prop :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qm (Qa ℝ (Fin 3))
      (Qb (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : Jc M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  Jd M
structure aPs where
  metric : RiemannianMetric 3 M
  connection : aO metric
  e6 : @MeasureTheory.Measure M inferInstance
  nQZ :
    e6 = dj0 metric
  kJn :
    ∀ x : M, connection.iQ x ≤ 1
  nQ0 :
    ∀ x : M, ∀ r : ℝ, 0 < r → r ≤ 1 →
      (a3R / 2) * ENNReal.ofReal r ^ 3 ≤
        e6 (metric.ball x r)
  sEL : e6 Set.univ < ⊤
  complete : kJm metric
end PoincareMT
end
section
open Bornology Bundle Manifold
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem g78 {F : Type*} [Qd F] [Qh ℝ F]
    [FiniteDimensional ℝ F] (q : F →L[ℝ] F →L[ℝ] ℝ)
    (hpos : ∀ v : F, v ≠ 0 → 0 < q v v) : IsVonNBounded ℝ {v : F | q v v < 1} := by
  rcases subsingleton_or_nontrivial F with hs | hn
  · exact Set.Finite.isVonNBounded (𝕜 := ℝ) (Set.toFinite _)
  have hcompact : Qr (Metric.sphere (0 : F) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : F) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hcont : Qu fun v : F => q v v := q.continuous.clm_apply continuous_id
  obtain ⟨v₀, g79, kJx⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  set c := q v₀ v₀ with hc_def
  have kJy : v₀ ≠ 0 := by
    intro h
    rw [mem_sphere_iff_norm, sub_zero, h, norm_zero] at g79
    norm_num at g79
  have hc : 0 < c := hpos v₀ kJy
  have bVM : ∀ v : F, c * ‖v‖ ^ 2 ≤ q v v := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      set u := ‖v‖⁻¹ • v with hu
      have hmem : u ∈ Metric.sphere (0 : F) 1 := by
        rw [mem_sphere_iff_norm, sub_zero, hu, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnv]
      have hqu : c ≤ q u u := kJx hmem
      have hexp : q v v = ‖v‖ ^ 2 * q u u := by
        rw [hu]
        simp only [map_smul, smul_apply, smul_eq_mul]
        field_simp
      rw [hexp]
      nlinarith [hqu, sq_nonneg ‖v‖]
  apply IsVonNBounded.subset _
    (NormedSpace.isVonNBounded_ball ℝ F (Real.sqrt (1 / c) + 1))
  intro v hv
  simp only [Set.mem_ofPred_eq] at hv
  rw [Metric.mem_ball, dist_zero_right]
  have h1 : c * ‖v‖ ^ 2 < 1 := lt_of_le_of_lt (bVM v) hv
  have h2 : ‖v‖ ^ 2 < 1 / c := by
    rw [lt_div_iff₀ hc]
    linarith [mul_comm c (‖v‖ ^ 2)]
  have h3 : ‖v‖ < Real.sqrt (1 / c) := by
    rw [show ‖v‖ = Real.sqrt (‖v‖ ^ 2) by rw [Real.sqrt_sq (norm_nonneg _)]]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h2
  linarith [Real.sqrt_nonneg (1 / c)]
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
theorem sE9 [T2Space M] (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ s : (y : M) → Qb (𝓡 n) y →L[ℝ]
          Qb (𝓡 n) y →L[ℝ] ℝ,
        Qp (𝓡 n)
          ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ]
            Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
          (fun y => TotalSpace.mk' (Qa ℝ (Fin n) →L[ℝ]
            Qa ℝ (Fin n) →L[ℝ] ℝ) y (s y)) U ∧
        ∀ y ∈ U, (∀ v w, s y v w = s y w v) ∧
          (∀ v, v ≠ 0 → 0 < s y v v) := by
  classical
  let E := Qa ℝ (Fin n)
  let I := 𝓡 n
  let (y : M) : ContinuousAdd (Qb I y →L[ℝ] ℝ) :=
    inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))
  let V : M → Type _ := fun y => Qb I y →L[ℝ] Qb I y →L[ℝ] ℝ
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have kJz (v w : E) : B v w = inner ℝ v w := rfl
  set eT := trivializationAt E (Qb I) x with heT
  have hx : x ∈ eT.baseSet := mem_baseSet_trivializationAt E (Qb I) x
  let s : (y : M) → V y := fun y =>
    if hy : y ∈ eT.baseSet then
      ((eT.continuousLinearEquivAt ℝ y hy).symm.arrowCongr
        ((eT.continuousLinearEquivAt ℝ y hy).symm.arrowCongr
          (ContinuousLinearEquiv.refl ℝ ℝ))) B
    else 0
  have eHU : ∀ (y : M) (hy : y ∈ eT.baseSet) (v w : Qb I y),
      s y v w = B (eT.continuousLinearEquivAt ℝ y hy v)
        (eT.continuousLinearEquivAt ℝ y hy w) := by
    intro y hy v w
    simp only [s, dif_pos hy]
    rfl
  refine ⟨eT.baseSet, eT.open_baseSet, hx, s, ?_, ?_⟩
  · have hbase : (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ) V x).baseSet = eT.baseSet := by
      have sFa : (trivializationAt ℝ (Bundle.Trivial M ℝ) x) =
          Bundle.Trivial.trivialization M ℝ := Bundle.Trivial.eq_trivialization M ℝ _
      simp only [hom_trivializationAt_baseSet, ← heT, sFa,
        Bundle.Trivial.trivialization, Set.inter_univ, Set.inter_self]
    change Qp I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (s y)) eT.baseSet
    rw [← hbase, Bundle.Trivialization.contMDiffOn_section_baseSet_iff]
    refine (contMDiffOn_const (c := B)).congr ?_
    intro y hy
    rw [hbase] at hy
    refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
    have hy₂ : y ∈ (trivializationAt (E →L[ℝ] ℝ)
        (fun z => Qb I z →L[ℝ] ℝ) x).baseSet := by
      rw [hom_trivializationAt_baseSet]
      exact ⟨hy, Set.mem_univ y⟩
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (trivializationAt (E →L[ℝ] ℝ)
        (fun z => TangentSpace I z →L[ℝ] ℝ) x) hy₂]
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, ← heT]
    have htriv : (trivializationAt ℝ (Bundle.Trivial M ℝ) x) =
        Bundle.Trivial.trivialization M ℝ := Bundle.Trivial.eq_trivialization M ℝ _
    simp only [htriv, Bundle.Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.id_apply, eHU y hy,
      ← Trivialization.symm_continuousLinearEquivAt_eq' eT hy,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  · intro y hy
    refine ⟨fun v w => ?_, fun v hv => ?_⟩
    · rw [eHU y hy, eHU y hy, kJz, kJz]
      exact real_inner_comm _ _
    · rw [eHU y hy, kJz]
      exact real_inner_self_pos.2 (fun h => hv
        ((eT.continuousLinearEquivAt ℝ y hy).injective (by rw [h, map_zero])))
theorem sEN [T2Space M] [CompactSpace M] :
    Nonempty (RiemannianMetric n M) := by
  classical
  choose U hU hxU s hs hpos using (sE9 (n := n) (M := M))
  choose f hf hnonneg hcenter hsupport using
    (fun x : M => sFb (n := n) x (U x) (hU x) (hxU x))
  let V : M → Set M := fun x => {y | 0 < f x y}
  have hV : ∀ x, IsOpen (V x) := fun x =>
    isOpen_lt continuous_const (hf x).continuous
  have hcover : Set.univ ⊆ ⋃ x, V x := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y, hcenter y⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV hcover
  let q : (y : M) → Qb (𝓡 n) y →L[ℝ] Qb (𝓡 n) y →L[ℝ] ℝ :=
    fun y => ∑ x ∈ t, f x y • s x y
  have sFc (y : M) (v : Qb (𝓡 n) y) (x : M) :
      0 ≤ f x y * s x y v v := by
    by_cases hfxy : f x y = 0
    · simp [hfxy]
    have hy : y ∈ U x := hsupport x (subset_tsupport _ hfxy)
    by_cases hv : v = 0
    · simp [hv]
    exact mul_nonneg (hnonneg x y) ((hpos x y hy).2 v hv).le
  have hqpos (y : M) (v : Qb (𝓡 n) y) (hv : v ≠ 0) : 0 < q y v v := by
    obtain ⟨x, hxt, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
    have hy : y ∈ U x := hsupport x (subset_tsupport _ (ne_of_gt hxy))
    change 0 < (∑ x ∈ t, f x y • s x y) v v
    simp only [sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_pos' (fun z _ => sFc y v z)
      ⟨x, hxt, mul_pos hxy ((hpos x y hy).2 v hv)⟩
  refine ⟨{
    inner := q
    symm := ?_
    pos := hqpos
    isVonNBounded := fun y => g78
      (F := Qa ℝ (Fin n)) (q y) (hqpos y)
    contMDiff := ?_
  }⟩
  · intro y v w
    simp only [q, sum_apply, smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hfxy : f x y = 0
    · simp [hfxy]
    rw [(hpos x y (hsupport x (subset_tsupport _ hfxy))).1 v w]
  · exact ContMDiff.sum_section (fun x _ =>
      ContMDiffOn.smul_section_of_tsupport (hf x).contMDiffOn
        (hU x) (hsupport x) (hs x))
end PoincareMT
namespace PoincareMT
variable {n : ℕ} {N : Type u} [Qc N]
  [Qe (Qa ℝ (Fin n)) N] [Qg (𝓡 n) ∞ N]
noncomputable def ac3 (g : RiemannianMetric n N) (c : ℝ) (hc : 0 < c) :
    RiemannianMetric n N where
  inner x := c • g.inner x
  symm x v w := by
    simp only [smul_apply, smul_eq_mul]
    rw [g.symm x v w]
  pos x v hv := by
    simp only [smul_apply, smul_eq_mul]
    exact mul_pos hc (g.pos x v hv)
  isVonNBounded x := by
    let L : Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x :=
      (Real.sqrt c)⁻¹ • ContinuousLinearMap.id ℝ (Qb (𝓡 n) x)
    refine ((g.isVonNBounded x).image L).subset ?_
    intro v hv
    refine ⟨Real.sqrt c • v, ?_, ?_⟩
    · change g.inner x (Real.sqrt c • v) (Real.sqrt c • v) < 1
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, Real.mul_self_sqrt hc.le]
      exact hv
    · change (Real.sqrt c)⁻¹ • (Real.sqrt c • v) = v
      rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hc), one_smul]
  contMDiff := g.contMDiff.const_smul_section
theorem a0l (g : RiemannianMetric n N) (c : ℝ) (hc : 0 < c)
    (x : N) (v w : Qb (𝓡 n) x) :
    (ac3 g c hc).inner x v w = c * g.inner x v w := by
  rfl
noncomputable def asA (g : RiemannianMetric n N)
    (D : aO g) (c : ℝ) (hc : 0 < c) :
    aO (ac3 g c hc) := by
  refine {
    connection := D.connection
    smooth := D.smooth
    aTg := D.aTg
    a7t := ?_ }
  have hpair {x : N} {σ τ : (y : N) → Qb (𝓡 n) y}
      (hσ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        (T% σ) x)
      (hτ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        (T% τ) x) :
      Qf (𝓡 n) 𝓘(ℝ, ℝ) (fun y ↦ g.inner y (σ y) (τ y)) x := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact hσ.inner_bundle hτ
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨(ac3 g c hc).toRiemannianMetric⟩
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x X σ τ _hX hσ hτ
  change mvfderiv (𝓡 n) (fun y ↦ c * g.inner y (σ y) (τ y)) x (X x) =
    c * g.inner x (D.connection σ x (X x)) (τ x) +
      c * g.inner x (σ x) (D.connection τ x (X x))
  rw [mvfderiv_fun_mul mdifferentiableAt_const (hpair hσ hτ)]
  have hconst : mvfderiv (𝓡 n) (fun _ : N ↦ c) x = 0 := mvfderiv_const c
  rw [hconst]
  simp only [smul_zero, add_zero]
  change c * (mvfderiv (𝓡 n) (fun y ↦ g.inner y (σ y) (τ y)) x (X x)) = _
  rw [D.cYa X σ τ hσ hτ, mul_add]
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def axg (D : aO g) (f : M → ℝ)
    (X Y : (x : M) → Qb (𝓡 n) x) (x : M) : ℝ :=
  mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) f y (Y y)) x (X x) -
    mvfderiv (𝓡 n) f x (D.connection Y x (X x))
noncomputable def k8 (D : aO g) (f : M → ℝ) (x : M)
    (u v : Qb (𝓡 n) x) : ℝ :=
  D.axg f
    (FiberBundle.extend (Qa ℝ (Fin n)) u)
    (FiberBundle.extend (Qa ℝ (Fin n)) v) x
noncomputable def laplacian (D : aO g) (f : M → ℝ) (x : M) : ℝ :=
  let b := g.orthonormalBasis x
  ∑ i, D.k8 f x (b i) (b i)
noncomputable def z6 (D : aO g) (x : M) : ℝ :=
  let b := g.orthonormalBasis x
  ∑ i, ∑ j, (D.e4 x (b i) (b j)) ^ 2
end PoincareMT.aO
end
section
open Set Metric
namespace Poincare.Riemannian.ayY
variable {M : Type*} [Ja M]
private def kI4 (p x : M) : Set ℝ :=
  {0} ∪ range (fun ray : {ray : ℝ → M // a3Q ray ∧ ray 0 = p} => -aiH ray.val x)
noncomputable def a7u (p x : M) : ℝ := sSup (kI4 p x)
private theorem kI5 (p x : M) : (kI4 p x).Nonempty :=
  ⟨0, Or.inl rfl⟩
private theorem nQn (p x : M) : BddAbove (kI4 p x) := by
  refine ⟨dist x p, ?_⟩
  rintro r (hr | ⟨ray, rfl⟩)
  · simpa only [mem_singleton_iff.mp hr] using (dist_nonneg : 0 ≤ dist x p)
  · have h := nQi ray.property.1 x
    rw [ray.property.2] at h
    linarith
theorem glK (p x : M) : 0 ≤ a7u p x :=
  le_csSup (nQn p x) (Or.inl rfl)
theorem glL {p : M} {ray : ℝ → M}
    (acX : a3Q ray) (aUc : ray 0 = p) (x : M) :
    -aiH ray x ≤ a7u p x :=
  le_csSup (nQn p x) (Or.inr ⟨⟨ray, acX, aUc⟩, rfl⟩)
theorem ceu {p x : M} {r : ℝ} (hr : 0 ≤ r) :
    a7u p x ≤ r ↔ x ∈ aDP p r := by
  constructor
  · intro h ray acX aUc
    have := (glL acX aUc x).trans h
    linarith
  · intro h
    apply csSup_le (kI5 p x)
    rintro v (hv | ⟨ray, rfl⟩)
    · simpa only [mem_singleton_iff.mp hv] using hr
    · have := h ray.val ray.property.1 ray.property.2
      linarith
theorem sC1 (p x : M) : a7u p x ≤ dist x p :=
  (ceu dist_nonneg).mpr
    (e9o p (dist x p) (by simp))
@[simp] theorem kI6 (p : M) : a7u p p = 0 :=
  le_antisymm (by simpa only [dist_self] using sC1 p p)
    (glK p p)
theorem d3c (p : M) : LipschitzWith 1 (a7u p) := by
  apply LipschitzWith.of_le_add
  intro x y
  apply csSup_le (kI5 p x)
  rintro v (hv | ⟨ray, rfl⟩)
  · rw [mem_singleton_iff.mp hv]
    exact add_nonneg (glK p y) dist_nonneg
  · have h := (dxm ray.property.1).le_add_mul y x
    have hb := glL ray.property.1 ray.property.2 y
    simp only [NNReal.coe_one, one_mul, dist_comm y x] at h
    linarith
theorem nQo {p : M} {curve : ℝ → M} {a b : ℝ}
    (aUd : ∀ ray : ℝ → M, a3Q ray → ray 0 = p →
      ConcaveOn ℝ (Icc a b) (aiH ray ∘ curve)) :
    ConvexOn ℝ (Icc a b) (a7u p ∘ curve) := by
  refine ⟨convex_Icc a b, ?_⟩
  intro u hu v hv α β hα hβ hsum
  simp only [Function.comp_apply, smul_eq_mul]
  apply csSup_le (kI5 p (curve (α * u + β * v)))
  rintro r (hr | ⟨ray, rfl⟩)
  · rw [mem_singleton_iff.mp hr]
    exact add_nonneg (mul_nonneg hα (glK p _))
      (mul_nonneg hβ (glK p _))
  · have h := (aUd ray.val ray.property.1 ray.property.2).2 hu hv hα hβ hsum
    have huB := glL ray.property.1 ray.property.2 (curve u)
    have hvB := glL ray.property.1 ray.property.2 (curve v)
    simp only [Function.comp_apply, smul_eq_mul] at h
    nlinarith [mul_le_mul_of_nonneg_left huB hα, mul_le_mul_of_nonneg_left hvB hβ]
end Poincare.Riemannian.ayY
end
section
open Set Filter
open scoped Topology
namespace Poincare.Riemannian.ayY
variable {M : Type*} [Ja M]
theorem sDS
    {o p q : M} {c : ℝ}
    (oW : aDP o c = {p}) (hqp : q ≠ p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℝ, ∃ z : M,
      L ≤ dist z q ∧ δ < dist z p - dist z q := by
  have hp : p ∈ aDP o c := by rw [oW]; exact mem_singleton p
  have hq : q ∉ aDP o c := by simpa only [oW, mem_singleton_iff]
  change ¬ ∀ ray : ℝ → M, a3Q ray → ray 0 = o → -c ≤ aiH ray q at hq
  push Not at hq
  obtain ⟨ray, acX, hbase, hq⟩ := hq
  have o8 : 0 < aiH ray p - aiH ray q := by
    have := hp ray acX hbase
    linarith
  let δ := (aiH ray p - aiH ray q) / 2
  have hδ : 0 < δ := half_pos o8
  refine ⟨δ, hδ, ?_⟩
  intro L
  have hlim := (ckk acX p).sub (ckk acX q)
  have ae3 : ∀ᶠ T : ℝ in atTop,
      δ < aQY ray T p - aQY ray T q :=
    hlim.eventually (eventually_gt_nhds (by dsimp [δ]; linarith))
  obtain ⟨T, sDT, aGz, aeXc⟩ :=
    (ae3.and ((eventually_ge_atTop (0 : ℝ)).and
      (eventually_ge_atTop (L + dist (ray 0) q)))).exists
  refine ⟨ray T, ?_, ?_⟩
  · have hdist : dist (ray 0) (ray T) = T := by
      simpa only [zero_sub, abs_neg, abs_of_nonneg aGz] using acX le_rfl aGz
    have := dist_triangle (ray 0) q (ray T)
    rw [hdist, dist_comm q (ray T)] at this
    linarith
  · dsimp [aQY] at sDT
    linarith
theorem sDU
    {o p q : M} {c : ℝ}
    (oW : aDP o c = {p}) (hqp : q ≠ p) :
    ∃ z : M, 0 < dist z p ^ 2 - dist z q ^ 2 - dist q p ^ 2 := by
  obtain ⟨δ, hδ, acH⟩ := sDS oW hqp
  obtain ⟨z, hz, o8⟩ := acH (dist q p ^ 2 / (2 * δ) + 1)
  have hmul : dist q p ^ 2 < 2 * δ * dist z q := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * δ)).mp (by linarith :
      dist q p ^ 2 / (2 * δ) ≤ dist z q - 1)
    nlinarith
  refine ⟨z, ?_⟩
  have hsum : 2 * dist z q ≤ dist z p + dist z q := by linarith
  have ad7 := mul_le_mul_of_nonneg_left hsum hδ.le
  have hstrict := mul_lt_mul_of_pos_right o8 (by
    have := dist_nonneg (x := z) (y := q)
    linarith : 0 < dist z p + dist z q)
  nlinarith
end Poincare.Riemannian.ayY
end
section
open Set Metric
namespace Poincare.Riemannian.ayY
variable {M : Type*} [Ja M]
theorem sEc {K F : Set M} (hK : Qr K)
    {x : M} (hx : x ∈ K) (ahb : 0 < infDist x F) :
    ∃ R : ℝ, 0 < R ∧ {y ∈ K | R ≤ infDist y F}.Nonempty ∧
      Qr {y ∈ K | R ≤ infDist y F} ∧
      (∀ y ∈ K, infDist y F ≤ R) ∧
      ∀ s : ℝ, R < s → {y ∈ K | s ≤ infDist y F} = ∅ := by
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩
    (continuous_infDist_pt F).continuousOn
  refine ⟨infDist z F, ahb.trans_le (hmax hx), ⟨z, hz, le_rfl⟩, ?_,
    fun y hy => hmax hy, ?_⟩
  · exact hK.inter_right (isClosed_Ici.preimage (continuous_infDist_pt F))
  · intro s hs
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact (not_le_of_gt hs) (hy.2.trans (hmax hy.1))
theorem sEd (acW : glI M)
    {K F : Set M} (hF : F.Nonempty) {R : ℝ} (hR : 0 < R)
    (hmax : ∀ y ∈ K, infDist y F ≤ R) :
    interior {y ∈ K | R ≤ infDist y F} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxS := interior_subset hx
  have fDt : infDist x F = R := le_antisymm (hmax x hxS.1) hxS.2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let δ : ℝ := min ε R / 2
  have hδ : 0 < δ := half_pos (lt_min hε hR)
  have hδε : δ < ε := (half_lt_self (lt_min hε hR)).trans_le (min_le_left ε R)
  have hδR : δ < R := (half_lt_self (lt_min hε hR)).trans_le (min_le_right ε R)
  obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hF).mp
    (show infDist x F < R + δ / 2 by rw [fDt]; linarith)
  have sEe : R ≤ dist x y := fDt ▸ infDist_le_dist_of_mem hy
  obtain ⟨σ, hσ0, hσy, hσ⟩ := acW x y
  have h0 : (0 : ℝ) ∈ Icc 0 (dist x y) := ⟨le_rfl, dist_nonneg⟩
  have hδI : δ ∈ Icc 0 (dist x y) := ⟨hδ.le, hδR.le.trans sEe⟩
  have hyI : dist x y ∈ Icc 0 (dist x y) := ⟨dist_nonneg, le_rfl⟩
  have iJ : dist (σ δ) x = δ := by
    simpa only [hσ0, sub_zero, abs_of_pos hδ] using hσ hδI h0
  have htail : dist (σ δ) y = dist x y - δ := by
    simpa only [hσy, abs_of_nonpos (sub_nonpos.mpr hδI.2), neg_sub] using hσ hδI hyI
  have hzS : σ δ ∈ {y ∈ K | R ≤ infDist y F} :=
    hball (mem_ball.mpr (by rw [iJ]; exact hδε))
  have hzF : infDist (σ δ) F ≤ dist x y - δ :=
    htail ▸ infDist_le_dist_of_mem hy
  linarith [hzS.2]
end Poincare.Riemannian.ayY
end
section
open Set Filter Metric
open scoped Topology
namespace Poincare.Riemannian.ayY
variable {M : Type*} [Ja M]
theorem sEt
    {p x : M} {c δ : ℝ} (hδ : 0 < δ)
    (o8 : ∀ ray : ℝ → M, a3Q ray → ray 0 = p →
      1 - Real.exp c + δ ≤ 1 - Real.exp (-aiH ray x)) :
    ∃ ε : ℝ, 0 < ε ∧ x ∈ aDP p (c - ε) := by
  have hcont : Continuous (fun t : ℝ => 1 - Real.exp (c - t)) := by fun_prop
  have iJ : ∀ᶠ t in 𝓝 (0 : ℝ),
      1 - Real.exp (c - t) < 1 - Real.exp c + δ := by
    exact (hcont.continuousAt (x := 0)).eventually_lt_const
      (by simpa only [sub_zero] using lt_add_of_pos_right (1 - Real.exp c) hδ)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp iJ
  have kF : dist (r / 2) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    linarith
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro ray acX aUc
  have h := (hball kF).trans_le (o8 ray acX aUc)
  have hexp : Real.exp (-aiH ray x) < Real.exp (c - r / 2) := by linarith
  have harg := Real.exp_lt_exp.mp hexp
  linarith
theorem sEs
    {p : M} {curve : ℝ → M} {a b c δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (ha : curve a ∈ aDP p c)
    (hb : curve b ∈ aDP p c)
    (aUd : ∀ ray : ℝ → M, a3Q ray → ray 0 = p →
      ConcaveOn ℝ (Icc a b)
        (fun t => 1 - Real.exp (-aiH ray (curve t)) + δ * t ^ 2)) :
    curve ((a + b) / 2) ∈ interior (aDP p c) := by
  have o8 : 0 < δ * (b - a) ^ 2 / 4 := by positivity
  have hbound : ∀ ray : ℝ → M, a3Q ray → ray 0 = p →
      1 - Real.exp c + δ * (b - a) ^ 2 / 4 ≤
        1 - Real.exp (-aiH ray (curve ((a + b) / 2))) := by
    intro ray acX aUc
    have hca := ha ray acX aUc
    have hcb := hb ray acX aUc
    have sEu : Real.exp (-aiH ray (curve a)) ≤ Real.exp c :=
      Real.exp_le_exp.mpr (by linarith)
    have sEv : Real.exp (-aiH ray (curve b)) ≤ Real.exp c :=
      Real.exp_le_exp.mpr (by linarith)
    have hJ := (aUd ray acX aUc).2
      (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
      (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hJ
    rw [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring] at hJ
    nlinarith only [hJ, sEu, sEv]
  obtain ⟨ε, hε, cQ⟩ := sEt o8 hbound
  exact sCV p (sub_lt_self c hε) cQ
end Poincare.Riemannian.ayY
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
abbrev r6 (n : ℕ) (M : Type u) [Qc M]
    [Qe (Qa ℝ (Fin n)) M] (k : ℕ) :=
  (x : M) → (Fin k → Qb (𝓡 n) x) → ℝ
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
namespace RiemannianMetric
noncomputable def acp (g : RiemannianMetric n M) {k : ℕ}
    (T : r6 n M k) (x : M) : ℝ :=
  let b := g.orthonormalBasis x
  Real.sqrt (∑ a : Fin k → Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
    (T x (fun i ↦ b (a i))) ^ 2)
end RiemannianMetric
namespace aO
variable {g : RiemannianMetric n M}
noncomputable def j7 (D : aO g) {k : ℕ}
    (T : r6 n M k) : r6 n M (k + 1) :=
  fun x v ↦
    mvfderiv (𝓡 n)
      (fun y ↦ T y (fun i ↦
        FiberBundle.extend (Qa ℝ (Fin n)) (v i.succ) y)) x (v 0) -
    ∑ i, T x (Function.update (fun j ↦ v j.succ) i
      (D.connection
        (FiberBundle.extend (Qa ℝ (Fin n)) (v i.succ)) x (v 0)))
noncomputable def aaC (D : aO g) {k : ℕ}
    (T : r6 n M k) :
    (m : ℕ) → r6 n M (k + m)
  | 0 => T
  | m + 1 => D.j7 (D.aaC T m)
noncomputable def agS (D : aO g) {k : ℕ}
    (T : r6 n M k) : r6 n M k :=
  fun x v ↦
    let b := g.orthonormalBasis x
    ∑ i, D.aaC T 2 x (Fin.cons (b i) (Fin.cons (b i) v))
noncomputable def wX (D : aO g) :
    r6 n M 4 :=
  fun x v ↦ D.jW x (v 0) (v 1) (v 2) (v 3)
noncomputable def v9 (D : aO g) :
    r6 n M 2 :=
  fun x v ↦ D.e4 x (v 0) (v 1)
noncomputable def aah (D : aO g) (m : ℕ)
    (x : M) : ℝ :=
  g.acp (D.aaC D.wX m) x
def ahW (D : aO g) : Prop :=
  ∀ (x : M) (v w : Qb (𝓡 n) x), 0 ≤ D.jW x v w v w
def bKS (D : aO g) : Prop :=
  ∀ (x : M) (v : Qb (𝓡 n) x), 0 ≤ D.e4 x v v
end aO
end PoincareMT
end
section
universe u
namespace PoincareMT
def advC : Prop :=
  ∀ (_h75 : ggV.{u}) (_h79 : gNu.{u}),
    Nonempty ntw.{u}
end PoincareMT
end
section
universe u
namespace PoincareMT
structure rXc where
  smooth : ggV.{u}
  topological : gNu.{u}
end PoincareMT
end
