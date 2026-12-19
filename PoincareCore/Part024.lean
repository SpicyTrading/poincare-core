/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Topology.Order
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Homotopy.Affine
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Algebra.Field.Periodic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Topology.Homotopy.Path
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Combinatorics.SimpleGraph.Matching
import PoincareCore.Part019
import PoincareCore.Part017
import PoincareCore.Part018
import PoincareCore.Part021
import PoincareCore.Part020
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ContDiff
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => OpenPartialHomeomorph
local notation:max "Qf" => ContMDiff
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => Diffeomorph
local notation:max "Qi" => ChartedSpace
local notation:max "Qj" => Continuous
local notation:max "Qk" => NormedSpace
local notation:max "Ql" => IsCompact
local notation:max "Qm" => TangentSpace
local notation:max "Qn" => IsManifold
local notation:max "Qo" => HasCompactSupport
local notation:max "Qp" => LinearIndependent
local notation:max "Qq" => ContDiffAt
local notation:max "Qr" => LocallyPathConnectedSpace
local notation:max "Qs" => InnerProductSpace
local notation:max "Qt" => ContinuousOn
local notation:max "Qu" => HasDerivAt
local notation:max "Qv" => IsLocalDiffeomorphAt
local notation:max "Qw" => ContMDiffAt
local notation:max "Qx" => SimpleGraph
local notation:max "Qy" => EuclideanHalfSpace
local notation:max "Qz" => ConnectedSpace
local notation:max "Ja" => ContDiffOn
local notation:max "Jb" => HasFDerivAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
section
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace Poincare.ODE.Jacobi
variable {F : Type*} [Qd F] [Qs ℝ F]
theorem aWV.sEg
    {R : ℝ → F →L[ℝ] F} {y v : ℝ → F}
    (adR : aWV R 0 1 y v)
    (hR : Qt R (Icc 0 1))
    (hRs : ∀ t, ∀ u w : F, inner ℝ (R t u) w = inner ℝ u (R t w))
    (hy0 : y 0 = 0)
    (hindex : 0 ≤ aXM R 0 1
      (y - fun t => t • y 1) (v - fun _ => y 1)
      (y - fun t => t • y 1) (v - fun _ => y 1)) :
    inner ℝ (v 1) (y 1) ≤ inner ℝ (y 1) (y 1) -
      ∫ t in (0 : ℝ)..1, inner ℝ (R t (t • y 1)) (t • y 1) := by
  let z : ℝ → F := fun t => t • y 1
  let w : ℝ → F := fun _ => y 1
  have hzd (t : ℝ) : Qu z (w t) t := by
    simpa only [z, w, id_eq, one_smul] using
      (hasDerivAt_id t).smul_const (y 1)
  have hzc : Qj z := continuous_id.smul continuous_const
  have hwc : Qj w := continuous_const
  have hint (f f' k k' : ℝ → F)
      (hf : Qt f (Icc 0 1)) (hf' : Qt f' (Icc 0 1))
      (hk : Qt k (Icc 0 1)) (hk' : Qt k' (Icc 0 1)) :
      IntervalIntegrable (a0m R f f' k k') volume 0 1 := by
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
  have kq : IntervalIntegrable (fun t => inner ℝ (R t (z t)) (z t)) volume 0 1 :=
    ((hR.clm_apply hzc.continuousOn).inner hzc.continuousOn).intervalIntegrable_of_Icc
      zero_le_one
  have axC : aXM R 0 1 z w z w = inner ℝ (y 1) (y 1) -
      ∫ t in (0 : ℝ)..1, inner ℝ (R t (t • y 1)) (t • y 1) := by
    rw [sEn]
    change (∫ t in (0 : ℝ)..1, inner ℝ (y 1) (y 1) - inner ℝ (R t (z t)) (z t)) = _
    rw [intervalIntegral.integral_sub intervalIntegrable_const kq]
    simp [z]
  change 0 ≤ aXM R 0 1 (y - z) (v - w) (y - z) (v - w) at hindex
  linarith
end Poincare.ODE.Jacobi
end
end
section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
section Contraction
variable {m n : ℕ} {M N : Type*}
  [Qb M] [Qb N]
  [Qi (Qa ℝ (Fin m)) M]
  [Qi (Qa ℝ (Fin n)) N]
  [Qn (𝓡 m) ∞ M] [Qn (𝓡 n) ∞ N]
theorem sWz
    (g : RiemannianMetric m M) (h : RiemannianMetric n N)
    {F : M → N} (hF : Qf (𝓡 m) (𝓡 n) 1 F)
    (hbound : ∀ x v, h.cV (F x) (mfderiv (𝓡 m) (𝓡 n) F x v) ≤
      g.cV x v) (x y : M) : h.edist (F x) (F y) ≤ g.edist x y := by
  let : RiemannianBundle (Qm (𝓡 m) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (Qm (𝓡 n) : N → Type _) := ⟨h.toRiemannianMetric⟩
  change riemannianEDist (𝓡 n) (F x) (F y) ≤ riemannianEDist (𝓡 m) x y
  simp only [riemannianEDist, le_iInf_iff]
  intro γ hγ
  let η : Path (F x) (F y) := γ.map hF.continuous
  have hη : Qf (𝓡∂ 1) (𝓡 n) 1 η := hF.comp hγ
  refine (biInf_le _ hη).trans ?_
  apply lintegral_mono
  intro t
  change ‖mfderiv (𝓡∂ 1) (𝓡 n) (F ∘ γ) t 1‖ₑ ≤ _
  rw [mfderiv_comp t (hF.mdifferentiable one_ne_zero (γ t))
    (hγ.mdifferentiable one_ne_zero t)]
  dsimp only
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hbound (γ t) _)
end Contraction
section Product
variable {n : ℕ} {M N : Type*}
  [Qb M] [Qb N]
  [Qi (Qa ℝ (Fin (n + 1))) M]
  [Qi (Qa ℝ (Fin n)) N]
  [Qn (𝓡 (n + 1)) ∞ M] [Qn (𝓡 n) ∞ N]
  (g : RiemannianMetric (n + 1) M) (h : RiemannianMetric n N)
  (e : (N × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ M)
  (hinner : ∀ (z : N × ℝ) (v w : Qm ((𝓡 n).prod 𝓘(ℝ, ℝ)) z),
    g.inner (e z) (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z v)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z w) =
      h.inner z.1 v.1 w.1 + v.2 * w.2)
include hinner
private theorem nXT (x : M)
    (v w : Qm (𝓡 (n + 1)) x) :
    g.inner x v w =
      h.inner (e.symm x).1
        (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm x v).1
        (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm x w).1 +
      (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm x v).2 *
        (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm x w).2 := by
  have hcomp : e ∘ e.symm = id := by funext x; simp
  have hd := mfderiv_comp x (e.mdifferentiable (by simp) (e.symm x))
    (e.symm.mdifferentiable (by simp) x)
  rw [hcomp, mfderiv_id] at hd
  have hv := congrArg (fun A => A v) hd.symm
  have hw := congrArg (fun A => A w) hd.symm
  change mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e (e.symm x)
    (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm x v) = v at hv
  change mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e (e.symm x)
    (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm x w) = w at hw
  have hh := hinner (e.symm x)
    (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm x v)
    (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm x w)
  rw [hv, hw] at hh
  convert hh using 1
  rw [e.apply_symm_apply]
theorem sWA (x : M)
    (v : Qm (𝓡 (n + 1)) x) :
    h.cV (e.symm x).1
      (mfderiv (𝓡 (n + 1)) (𝓡 n) (fun x => (e.symm x).1) x v) ≤
      g.cV x v := by
  have hd := mfderiv_comp x
    (mdifferentiable_fst (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (e.symm x))
    (e.symm.mdifferentiable (by simp) x)
  change mfderiv (𝓡 (n + 1)) (𝓡 n) (fun x => (e.symm x).1) x = _ at hd
  rw [mfderiv_fst] at hd
  unfold cV
  rw [hd]
  apply Real.sqrt_le_sqrt
  have hh := nXT g h e hinner x v v
  rw [hh]
  change _ ≤ _ + _
  exact le_add_of_nonneg_right (mul_self_nonneg _)
theorem nXU (x y : M) :
    h.edist (e.symm x).1 (e.symm y).1 ≤ g.edist x y := by
  apply sWz g h
    ((contMDiff_fst.comp e.symm.contMDiff).of_le (by simp))
  exact sWA g h e hinner
theorem sWB (x : M)
    (v : Qm (𝓡 (n + 1)) x) :
    |mvfderiv (𝓡 (n + 1)) (fun x => (e.symm x).2) x v| ≤
      g.cV x v := by
  have hd := mfderiv_comp x
    (mdifferentiable_snd (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (e.symm x))
    (e.symm.mdifferentiable (by simp) x)
  change mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (fun x => (e.symm x).2) x = _ at hd
  rw [mfderiv_snd] at hd
  change |(show ℝ from mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ)
    (fun x => (e.symm x).2) x v)| ≤ _
  rw [hd]
  change |(mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm x v).2| ≤ _
  rw [← Real.sqrt_mul_self_eq_abs]
  unfold cV
  apply Real.sqrt_le_sqrt
  rw [nXT g h e hinner x v v]
  apply le_add_of_nonneg_left
  by_cases hv : (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm x v).1 = 0
  · rw [hv]
    simp
  · exact (h.pos _ _ hv).le
theorem sWC (x y : M) :
    EDist.edist (e.symm x).2 (e.symm y).2 ≤ g.edist x y := by
  have he := g.dxK
    (f := fun x => (e.symm x).2)
    ((contMDiff_snd.comp e.symm.contMDiff).of_le (by simp))
    (K := 1) (by simp)
    (by simpa only [NNReal.coe_one, one_mul] using
      sWB g h e hinner) x y
  simpa only [ENNReal.coe_one, one_mul, Function.comp_apply] using he
theorem nXC (y : N) (r : ℝ) (hr : 0 < r) :
    e ⁻¹' g.ball (e (y, 0)) r ⊆ h.ball y r ×ˢ Ioo (-r) r := by
  intro z hz
  change g.edist (e (y, 0)) (e z) < ENNReal.ofReal r at hz
  have hf := (nXU g h e hinner (e (y, 0)) (e z)).trans_lt hz
  have hs := (sWC g h e hinner (e (y, 0)) (e z)).trans_lt hz
  simp only [e.symm_apply_apply] at hf hs
  refine ⟨hf, ?_⟩
  rw [edist_dist] at hs
  have hd : dist (0 : ℝ) z.2 < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hs
  simpa only [Real.dist_eq, zero_sub, abs_neg, abs_lt, mem_Ioo] using hd
end Product
end PoincareMT.RiemannianMetric
end
section
open Poincare.Topology.Plane.anf
open Set
namespace PoincareMT.Topology.Surface
noncomputable section
open Classical
theorem hoM
    (l m : Plane →ᵃ[ℝ] ℝ) (q : Plane) (hlq : l q = 0) (hmq : m q = 0)
    (hind : Qp ℝ (![l.linear, m.linear] : Fin 2 → Module.Dual ℝ Plane)) :
    ∃ c : AffineBasis (Fin 3) ℝ Plane, c 0 = q ∧ c.coord 1 = l ∧ c.coord 2 = m := by
  let B := basisOfLinearIndependentOfCardEqFinrank hind
    (by simp [Subspace.dual_finrank_eq, Plane])
  let v : Fin 2 → Plane := fun i => (Module.evalEquiv ℝ Plane).symm (B.dualBasis i)
  have he (i j : Fin 2) : (![l.linear, m.linear] : Fin 2 → Module.Dual ℝ Plane) i (v j) =
      if i = j then 1 else 0 := by
    have hB : (B : Fin 2 → Module.Dual ℝ Plane) = ![l.linear, m.linear] :=
      coe_basisOfLinearIndependentOfCardEqFinrank _ _
    rw [← hB]
    change B i ((Module.evalEquiv ℝ Plane).symm (B.dualBasis j)) = _
    rw [Module.apply_evalEquiv_symm_apply, B.dualBasis_apply_self]
  have hlv : l.linear (v 0) = 1 := by simpa using he 0 0
  have hlw : l.linear (v 1) = 0 := by simpa using he 0 1
  have hmv : m.linear (v 0) = 0 := by simpa using he 1 0
  have hmw : m.linear (v 1) = 1 := by simpa using he 1 1
  have hvec : AffineIndependent ℝ (![0, v 0, v 1] : Fin 3 → Plane) := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hz i
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hz
    have h1 : w 1 = 0 := by
      have h := congrArg l.linear hz
      simpa [Fin.sum_univ_succ, map_sum, hlv, hlw] using h
    have h2 : w 2 = 0 := by
      have h := congrArg m.linear hz
      simpa [Fin.sum_univ_succ, map_sum, hmv, hmw] using h
    have h0 : w 0 = 0 := by simpa [Fin.sum_univ_succ, h1, h2] using hw
    fin_cases i <;> assumption
  let f : Fin 3 → Plane := fun i => q + (![0, v 0, v 1] : Fin 3 → Plane) i
  have hf : AffineIndependent ℝ f := hvec.vadd
  let c : AffineBasis (Fin 3) ℝ Plane := ⟨f, hf,
    hf.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Plane])⟩
  refine ⟨c, by change q + 0 = q; exact add_zero _, ?_, ?_⟩
  · apply AffineMap.ext_on c.tot
    rintro z ⟨i, rfl⟩
    have hval : l (c i) = l.linear ((![0, v 0, v 1] : Fin 3 → Plane) i) := by
      change l (q + _) = _
      simpa only [vadd_eq_add, hlq, add_zero, add_comm, zero_add] using l.map_vadd q
        ((![0, v 0, v 1] : Fin 3 → Plane) i)
    rw [c.coord_apply, hval]
    fin_cases i <;> simp [hlv, hlw]
  · apply AffineMap.ext_on c.tot
    rintro z ⟨i, rfl⟩
    have hval : m (c i) = m.linear ((![0, v 0, v 1] : Fin 3 → Plane) i) := by
      change m (q + _) = _
      simpa only [vadd_eq_add, hmq, add_zero, add_comm, zero_add] using m.map_vadd q
        ((![0, v 0, v 1] : Fin 3 → Plane) i)
    rw [c.coord_apply, hval]
    fin_cases i <;> simp [hmv, hmw]
end
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Set Filter
namespace PoincareMT.ayA
noncomputable section
variable {I : mO}
def aD4 (T : ayA I) (t : ℝ) : T.Point := by
  classical
  exact if ht : t ∈ I.domain then ⟨t, ht⟩ else
    ⟨I.nontrivial.nonempty.choose, I.nontrivial.nonempty.choose_spec⟩
@[simp] theorem eOO (T : ayA I) (t : T.Point) :
    T.aD4 t = t := by
  simp [aD4, t.property]
theorem cgb (T : ayA I) {t : ℝ} (ht : t ∈ I.domain) :
    (T.aD4 t).val = t := by simp [aD4, ht]
theorem ihV (T : ayA I) :
    Qt T.aD4 I.domain := by
  intro t ht
  apply (Topology.IsInducing.continuousWithinAt_iff
    Topology.IsInducing.subtypeVal).mpr
  exact continuousWithinAt_id.congr (fun s hs => T.cgb hs)
    (T.cgb ht)
private theorem zrc (T : ayA I) (p : T.Point)
    {y : Qa ℝ (Fin 1)} (hy : y ∈ (extChartAt (𝓡∂ 1) p).target) :
    (fderivWithin ℝ (fun z => ((extChartAt (𝓡∂ 1) p).symm z : ℝ))
      (extChartAt (𝓡∂ 1) p).target y).IsInvertible := by
  let c := extChartAt (𝓡∂ 1) p
  have hinc : Qf (𝓡∂ 1) 𝓘(ℝ) ∞ (Subtype.val : T.Point → ℝ) :=
    T.aBh
  have hc := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ 1) hy
  have hu := (uniqueDiffOn_extChartAt_target (I := 𝓡∂ 1) p y hy).uniqueMDiffWithinAt
  have hm : mfderivWithin 𝓘(ℝ, Qa ℝ (Fin 1)) (𝓡∂ 1)
      c.symm c.target y =
      mfderivWithin 𝓘(ℝ, Qa ℝ (Fin 1)) (𝓡∂ 1)
        c.symm (range (𝓡∂ 1)) y :=
    hc.mfderivWithin_mono hu (extChartAt_target_subset_range p)
  rw [← mfderivWithin_eq_fderivWithin]
  change (mfderivWithin 𝓘(ℝ, Qa ℝ (Fin 1)) 𝓘(ℝ)
    ((Subtype.val : T.Point → ℝ) ∘ c.symm) c.target y).IsInvertible
  rw [mfderiv_comp_mfderivWithin y
    (hinc.mdifferentiable (by simp) (c.symm y))
    (hc.mono (extChartAt_target_subset_range p)) hu, hm,
    ← T.dQ3]
  exact ContinuousLinearMap.isInvertible_equiv.comp
    (isInvertible_mfderivWithin_extChartAt_symm hy)
theorem dBt (T : ayA I) :
    Qg 𝓘(ℝ) (𝓡∂ 1) ∞ T.aD4 I.domain := by
  intro t ht
  let p := T.aD4 t
  let c := extChartAt (𝓡∂ 1) p
  let A := I.domain ∩ T.aD4 ⁻¹' c.source
  have hp : T.aD4 t ∈ c.source := mem_extChartAt_source p
  have htA : t ∈ A := ⟨ht, hp⟩
  have hinc : Qf (𝓡∂ 1) 𝓘(ℝ) ∞ (Subtype.val : T.Point → ℝ) :=
    T.aBh
  have hc : Ja ℝ ∞ (fun z => (c.symm z : ℝ)) c.target := by
    exact (hinc.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm p)).contDiffOn
  have hg : Qt (c ∘ T.aD4) A :=
    (continuousOn_extChartAt (I := 𝓡∂ 1) p).comp
      (T.ihV.mono inter_subset_left)
      (fun _ h => h.2)
  have hgs : MapsTo (c ∘ T.aD4) A c.target :=
    fun _ h => c.map_source h.2
  have hfg : ∀ y ∈ A, (c.symm (c (T.aD4 y)) : ℝ) = y := by
    intro y hy
    rw [c.left_inv hy.2, T.cgb hy.1]
  have hi := zrd hc
    (uniqueDiffOn_extChartAt_target p) (fun y hy => zrc T p hy)
    hg hgs hfg
  rw [contMDiffWithinAt_iff_target_of_mem_source (y := p)
    (by simpa only [c, extChartAt_source] using hp)]
  refine ⟨T.ihV t ht, ?_⟩
  apply (hi t htA).contMDiffWithinAt.mono_of_mem_nhdsWithin
  exact inter_mem self_mem_nhdsWithin
    ((T.ihV t ht) ((isOpen_extChartAt_source p).mem_nhds hp))
theorem lkZ (T : ayA I)
    {t : ℝ} (ht : t ∈ I.domain) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 1) T.aD4 I.domain t =
      (T.aWs (T.aD4 t)).symm.toContinuousLinearMap := by
  have hu := gxf I ⟨t, ht⟩
  have hinc : Qf (𝓡∂ 1) 𝓘(ℝ) ∞ (Subtype.val : T.Point → ℝ) :=
    T.aBh
  have hcomp := mfderiv_comp_mfderivWithin t
    (hinc.mdifferentiable (by simp) (T.aD4 t))
    (T.dBt.mdifferentiableOn (by simp) t ht) hu.uniqueMDiffWithinAt
  have hid : mfderivWithin 𝓘(ℝ) 𝓘(ℝ)
      ((Subtype.val : T.Point → ℝ) ∘ T.aD4) I.domain t =
      ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderivWithin_eq_fderivWithin]
    exact ((hasFDerivWithinAt_id t I.domain).congr
      (fun s hs => T.cgb hs) (T.cgb ht)).fderivWithin hu
  rw [hid, ← T.dQ3] at hcomp
  apply ContinuousLinearMap.ext
  intro a
  apply (T.aWs (T.aD4 t)).injective
  change (T.aWs (T.aD4 t))
    (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) T.aD4 I.domain t a) =
    (T.aWs (T.aD4 t)) ((T.aWs (T.aD4 t)).symm a)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L a) hcomp).symm
theorem oNZ (T : ayA I) (t : T.Point) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 1) T.aD4 I.domain t 1 = T.apD t := by
  rw [T.lkZ t.property]
  change (T.aWs (T.aD4 t)).symm 1 = (T.aWs t).symm 1
  rw [T.eOO]
end
end PoincareMT.ayA
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
theorem zpw {n : ℕ} {X : Type*} [Qb X]
    {time : X → ℝ} {I : mO} (F : ald n X time I)
    (U : ∀ p : F.Point, F.Horizontal p) (O : Set F.Point) (hO : IsOpen O)
    (hU : Qg (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : F.Point ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := F.Horizontal) p (U p)) O) (p : F.Point) (hp : p ∈ O) :
    mfderiv (gI n) 𝓘(ℝ) F.rW p
      (VectorField.mlieBracket (gI n)
        (show ∀ q : F.Point, TangentSpace (gI n) q from F.ajt)
        (fun q : F.Point ↦ (U q).val) p) = 0 := by
  let := F.chartedSpace
  let := F.isManifold
  let := F.gNb
  let := F.gNc
  let := F.gNd
  let := F.gNe
  apply zqD F.bdJ F.ajt (fun q ↦ (U q).val)
    O hO p hp (F.b1a p)
    ((F.dR9.comp_contMDiffOn hU).contMDiffAt (hO.mem_nhds hp)) 1 0
  · exact fun q _ ↦ F.ajt_normalized q
  · exact fun q _ ↦ (U q).property
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
theorem zqd (I : mO) (t : I.domain) :
    letI := aAo I
    let D := deQ I t
    letI : Fact (D.left < D.right) := ⟨D.lt⟩
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : I.domain → ℝ) t =
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc D.left D.right → ℝ) (D.toSegment t) := by
  let := aAo I
  let D := deQ I t
  let : Fact (D.left < D.right) := ⟨D.lt⟩
  dsimp only
  rw [((mnU I t).mdifferentiableAt (by simp)).mfderiv,
    ((contMDiff_subtypeVal_Icc (n := ∞) (D.toSegment t)).mdifferentiableAt (by simp)).mfderiv]
  rfl
theorem qlr (I : mO) (t : I.domain) :
    letI := aAo I
    Function.Surjective (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : I.domain → ℝ) t) := by
  let := aAo I
  let D := deQ I t
  let : Fact (D.left < D.right) := ⟨D.lt⟩
  change Function.Surjective
    (show EuclideanSpace ℝ (Fin 1) → ℝ from
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : I.domain → ℝ) t)
  intro r
  refine ⟨r • (1 : Qm (𝓡∂ 1) (D.toSegment t)), ?_⟩
  rw [zqd]
  change mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc D.left D.right → ℝ)
    (D.toSegment t) (r • (1 : Qm (𝓡∂ 1) (D.toSegment t))) = r
  rw [map_smul, mfderiv_subtypeVal_Icc_one (D.toSegment t)]
  exact mul_one r
theorem zqe (I : mO) (t : I.domain) :
    letI := aAo I
    Function.Bijective (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : I.domain → ℝ) t) := by
  let := aAo I
  let f : Qa ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : I.domain → ℝ) t
  change Function.Bijective f
  have hdim : Module.finrank ℝ (Qa ℝ (Fin 1)) = Module.finrank ℝ ℝ := by
    simp
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hdim).mpr
    (qlr I t), qlr I t⟩
noncomputable def j4I (I : mO) :
    letI := aAo I
    ∀ t : I.domain, Qm (𝓡∂ 1) t ≃L[ℝ] ℝ := by
  letI := aAo I
  intro t
  change Qa ℝ (Fin 1) ≃L[ℝ] ℝ
  exact (LinearEquiv.ofBijective
    (show EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ from
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : I.domain → ℝ) t).toLinearMap)
    (zqe I t)).toContinuousLinearEquiv
theorem mnV (I : mO) :
    letI := aAo I
    ∀ t : I.domain, (j4I I t).toContinuousLinearMap =
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : I.domain → ℝ) t := by
  intro t
  rfl
theorem zqf (I : mO) :
    letI := aAo I
    letI : Qn (𝓡∂ 1) ∞ I.domain := f2p I
    Qf (𝓡∂ 1) ((𝓡∂ 1).prod 𝓘(ℝ, Qa ℝ (Fin 1))) ∞
      (fun t : I.domain ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin 1))
        (E := (Qm (𝓡∂ 1) : I.domain → Type _)) t
        ((j4I I t).symm 1)) := by
  let := aAo I
  let : Qn (𝓡∂ 1) ∞ I.domain := f2p I
  have hconst : Qf 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun x : ℝ ↦ Bundle.TotalSpace.mk' ℝ
        (E := (Qm 𝓘(ℝ) : ℝ → Type _)) x (1 : ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hinv : ∀ t : I.domain,
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : I.domain → ℝ) t).IsInvertible :=
    fun t ↦ ⟨j4I I t, mnV I t⟩
  have hpull := hconst.mpullback_vectorField (mnU I) hinv (by simp)
  simp only [VectorField.mpullback, ← mnV,
    ContinuousLinearMap.inverse_equiv] at hpull
  convert! hpull
noncomputable def apO (I : mO) : ayA I where
  chartedSpace := aAo I
  isManifold := f2p I
  aBh := mnU I
  aBy := zqg I
  aWs := j4I I
  dQ3 := mnV I
  qkU := zqf I
end Poincare.l9.Realization
end
section
open scoped ContDiff Topology
universe u
namespace PoincareMT.aNR
noncomputable def dns (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (I : mO) : I.domain ≃ₜ (alD Q hQ a I).domain where
  toFun t := ⟨afw Q a t.val,
    (cmD Q hQ a I t.val).2 t.property⟩
  invFun s := ⟨am6 Q a s.val,
    (a4i Q hQ a I s.val).1 s.property⟩
  left_inv t := Subtype.ext (caW Q hQ a t.val)
  right_inv s := Subtype.ext (cgv Q hQ a s.val)
  continuous_toFun :=
    (continuous_const.mul (continuous_subtype_val.sub continuous_const)).subtype_mk _
  continuous_invFun :=
    (continuous_const.add (continuous_subtype_val.div_const Q)).subtype_mk _
theorem c0Q (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (I J : mO)
    (h : ∃ U : Set ℝ, IsOpen U ∧ J.domain = I.domain ∩ U) :
    ∃ U : Set ℝ, IsOpen U ∧
      (alD Q hQ a J).domain = (alD Q hQ a I).domain ∩ U := by
  rcases h with ⟨U, hU, hJ⟩
  refine ⟨am6 Q a ⁻¹' U,
    hU.preimage (continuous_const.add (continuous_id.div_const Q)), ?_⟩
  ext s
  simp only [Set.mem_inter_iff, Set.mem_preimage, a4i, hJ]
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
noncomputable def moC (b : byX n X time I)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    byX n X (fun p ↦ afw Q a (time p))
      (alD Q hQ a I) where
  interval := alD Q hQ a b.interval
  wA := b.wA
  wA_nonempty := b.wA_nonempty
  c0Q :=
    c0Q Q hQ a I b.interval b.c0Q
  tol9 p := b.tol9 ((dns Q hQ a b.interval).symm p.1, p.2)
  cTR := b.cTR.comp
    (((dns Q hQ a b.interval).symm.prodCongr
      (Homeomorph.refl b.wA)).isOpenEmbedding)
  edC p := by
    rw [b.edC]
    exact cgv Q hQ a p.1.val
  metric p := Q • b.metric (am6 Q a p.1, p.2)
  dDa := by
    apply ContDiffOn.const_smul Q
    apply b.dDa.comp
      ((contDiff_const.add (contDiff_fst.div_const Q)).prodMk contDiff_snd).contDiffOn
    intro p hp
    exact ⟨(a4i Q hQ a b.interval p.1).1 hp.1, hp.2⟩
  iBS t ht x hx v w := by
    change Q * b.metric (am6 Q a t, x) v w =
      Q * b.metric (am6 Q a t, x) w v
    rw [b.iBS _ ((a4i Q hQ a b.interval t).1 ht) x hx]
  gKG t ht x hx v hv :=
    mul_pos hQ (b.gKG _
      ((a4i Q hQ a b.interval t).1 ht) x hx v hv)
noncomputable def qmX {b c : byX n X time I}
    {t : ℝ} {x y : Qa ℝ (Fin n)}
    (θ : eWo b c t x y) (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    eWo (moC b Q hQ a) (moC c Q hQ a)
      (afw Q a t) x y where
  interval := alD Q hQ a θ.interval
  c0Q :=
    c0Q Q hQ a I θ.interval θ.c0Q
  adn_left := Set.image_mono θ.adn_left
  adn_right := Set.image_mono θ.adn_right
  agF := (cmD Q hQ a θ.interval t).2 θ.agF
  a9n := θ.a9n
  ayI := θ.ayI
  cKm := θ.cKm
  source_mem := θ.source_mem
  iBL := θ.iBL
  smooth := θ.smooth
  bru := θ.bru
  iBM s hs z hz := θ.iBM (am6 Q a s)
    ((a4i Q hQ a θ.interval s).1 hs) z hz
  ahN s hs z hz v w := by
    change Q * b.metric (am6 Q a s, z) v w =
      Q * c.metric (am6 Q a s, θ.a9n z)
        (fderiv ℝ θ.a9n z v) (fderiv ℝ θ.a9n z w)
    rw [θ.ahN _ ((a4i Q hQ a θ.interval s).1 hs) z hz]
noncomputable def ztE (A : apE n X)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) : apE n X where
  time p := afw Q a (A.time p)
  interval := alD Q hQ a A.interval
  cf8 := continuous_const.mul (A.cf8.sub continuous_const)
  ct9 := by
    change Set.range (afw Q a ∘ A.time) =
      afw Q a '' A.interval.domain
    rw [Set.range_comp, A.ct9]
  alS := A.alS
  box b := moC (A.box b) Q hQ a
  bIK p := by
    rcases A.bIK p with ⟨b, ⟨t, x⟩, hp⟩
    refine ⟨b, ((dns Q hQ a (A.box b).interval) t, x), ?_⟩
    change (A.box b).tol9
      ((dns Q hQ a (A.box b).interval).symm
        ((dns Q hQ a (A.box b).interval) t), x) = p
    simpa only [Homeomorph.symm_apply_apply] using hp
  transitions b c t hb hc x y he := by
    let hb' := (a4i Q hQ a (A.box b).interval t).1 hb
    let hc' := (a4i Q hQ a (A.box c).interval t).1 hc
    obtain ⟨θ⟩ := A.transitions b c (am6 Q a t) hb' hc' x y he
    simpa only [cgv Q hQ a t] using
      (Nonempty.intro (qmX θ Q hQ a))
noncomputable def cik (A : apE n X)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) : qmi A Q hQ a where
  atlas := ztE A Q hQ a
  asE := rfl
  aPg := rfl
  eX1 := rfl
  qmn _ := rfl
  qmp _ := rfl
  qmq b t x := by
    change (A.box b).tol9
      ((dns Q hQ a (A.box b).interval).symm
        ((dns Q hQ a (A.box b).interval) t), x) = _
    rw [Homeomorph.symm_apply_apply]
  ahN _ _ _ _ _ := rfl
  zsI _ _ _ _ _ θ := ⟨qmX θ Q hQ a, rfl, rfl⟩
end PoincareMT.aNR
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
theorem zsW (S : ald n X time I) (Q a : ℝ) :
    Qf (gI n) 𝓘(ℝ) ∞
      (fun p : S.Point ↦ afw Q a (S.rW p)) := by
  have h : Qc ℝ ∞ (afw Q a) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  exact h.contMDiff.comp S.bdJ
theorem fQC (S : ald n X time I)
    (Q a : ℝ) (p : S.Point) (Z : Qm (gI n) p) :
    (show ℝ from mfderiv (gI n) 𝓘(ℝ)
      (fun q : S.Point ↦ afw Q a (S.rW q)) p Z) =
      Q * (show ℝ from mfderiv (gI n) 𝓘(ℝ) S.rW p Z) := by
  let : Qi (ModelProd (Qy 1) (Qa ℝ (Fin n))) X :=
    S.chartedSpace
  let : Qn (gI n) ∞ X := S.isManifold
  have ht : Qu (afw Q a) Q (S.rW p) := by
    convert! ((hasDerivAt_id (S.rW p)).sub_const a).const_mul Q using 1
    simp
  have h := ht.hasFDerivAt.hasMFDerivAt.comp p
    (S.bdJ.mdifferentiable (by simp) p).hasMFDerivAt
  have hvalue := congrArg (fun L : ahC n →L[ℝ] ℝ ↦ L Z) h.mfderiv
  change (show ℝ from mfderiv (gI n) 𝓘(ℝ)
      (fun q : S.Point ↦ afw Q a (S.rW q)) p Z) =
    (show ℝ from mfderiv (gI n) 𝓘(ℝ) S.rW p Z) * Q at hvalue
  exact hvalue.trans (mul_comm _ _)
theorem zsX (S : ald n X time I)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) (p : S.Point) :
    bUp (n := n) (fun q : S.Point ↦ afw Q a (S.rW q)) p =
      bUp (n := n) S.rW p := by
  ext Z
  change (show ℝ from mfderiv (gI n) 𝓘(ℝ)
      (fun q : S.Point ↦ afw Q a (S.rW q)) p Z) = 0 ↔
    (show ℝ from mfderiv (gI n) 𝓘(ℝ) S.rW p Z) = 0
  rw [fQC]
  simp only [mul_eq_zero, hQ.ne', false_or]
theorem zsY (S : ald n X time I)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    Set.range (fun p : S.Point ↦ afw Q a (S.rW p)) =
      (alD Q hQ a I).domain := by
  change Set.range (afw Q a ∘ S.rW) = afw Q a '' I.domain
  rw [Set.range_comp, show Set.range S.rW = I.domain from S.ct9]
theorem zsZ (S : ald n X time I)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    (gI n).boundary S.Point =
      {p : S.Point | afw Q a (S.rW p) ∈
        frontier (alD Q hQ a I).domain} := by
  let e : ℝ ≃ₜ ℝ := {
    toEquiv := (bLZ Q hQ a).toEquiv
    continuous_toFun := continuous_const.mul (continuous_id.sub continuous_const)
    continuous_invFun := continuous_const.add (continuous_id.div_const Q) }
  have he := e.image_frontier I.domain
  change afw Q a '' frontier I.domain =
    frontier (alD Q hQ a I).domain at he
  rw [S.aBy]
  ext p
  change S.rW p ∈ frontier I.domain ↔
    afw Q a (S.rW p) ∈ frontier (alD Q hQ a I).domain
  rw [← he]
  constructor
  · intro hp
    exact ⟨S.rW p, hp, rfl⟩
  · rintro ⟨t, ht, heq⟩
    exact (bLZ Q hQ a).injective heq ▸ ht
theorem zs0 (S : ald n X time I) (Q : ℝ) :
    Qf (gI n)
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (fun p : S.Point ↦ Bundle.TotalSpace.mk' (ahC n)
        (E := (Qm (gI n) : S.Point → Type _)) p
        ((1 / Q : ℝ) • S.ajt p)) := by
  let : Qi (ModelProd (Qy 1) (Qa ℝ (Fin n))) X :=
    S.chartedSpace
  let : Qn (gI n) ∞ X := S.isManifold
  exact S.b1a.const_smul_section
theorem zs3 (S : ald n X time I)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) (p : S.Point) :
    (show ℝ from mfderiv (gI n) 𝓘(ℝ)
      (fun q : S.Point ↦ afw Q a (S.rW q)) p
      ((1 / Q : ℝ) • S.ajt p)) = 1 := by
  rw [fQC]
  let L : Qm (gI n) p →L[ℝ] ℝ :=
    mfderiv (gI n) 𝓘(ℝ) S.rW p
  have hnorm : L (S.ajt p) = 1 := S.ajt_normalized p
  change Q * L ((1 / Q : ℝ) • S.ajt p) = 1
  rw [map_smul, hnorm]
  simp only [smul_eq_mul, mul_one, one_div, mul_inv_cancel₀ hQ.ne']
theorem qmA (S : ald n X time I)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) (p : S.Point)
    (Z : Qm (gI n) p) :
    Z - (show ℝ from mfderiv (gI n) 𝓘(ℝ)
      (fun q : S.Point ↦ afw Q a (S.rW q)) p Z) •
      ((1 / Q : ℝ) • S.ajt p) = (S.aou p Z).val := by
  have r8 : (S.aou p Z).val = Z -
      (show ℝ from mfderiv (gI n) 𝓘(ℝ) S.rW p Z) • S.ajt p :=
    S.cRj p Z
  rw [fQC, r8, smul_smul]
  have xg : (Q * (show ℝ from mfderiv (gI n) 𝓘(ℝ)
      S.rW p Z)) * (1 / Q) =
      (show ℝ from mfderiv (gI n) 𝓘(ℝ) S.rW p Z) := by
    field_simp [hQ.ne']
  rw [xg]
end PoincareMT.aNR
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aNR
structure cUi (n : ℕ) (X : Type u) [Qb X]
    [Qi (ModelProd (Qy 1) (Qa ℝ (Fin n))) X]
    [Qn (gI n) ∞ X]
    (K : X → Submodule ℝ (ahC n)) where
  topology : Qb
    (Bundle.TotalSpace (Qa ℝ (Fin n)) (fun p ↦ K p))
  fiberBundle : FiberBundle (Qa ℝ (Fin n)) (fun p ↦ K p)
  vectorBundle : VectorBundle ℝ (Qa ℝ (Fin n)) (fun p ↦ K p)
  mol : ContMDiffVectorBundle ∞ (Qa ℝ (Fin n))
    (fun p ↦ K p) (gI n)
  aBh :
    Qf ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (fun v : Bundle.TotalSpace (Qa ℝ (Fin n)) (fun p ↦ K p) ↦
        Bundle.TotalSpace.mk' (ahC n)
          (E := (Qm (gI n) : X → Type _)) v.proj v.2.val)
  projection : ∀ p : X, Qm (gI n) p →L[ℝ] K p
  qmD : ∀ p (v : K p), projection p v.val = v
  a12 :
    Qf ((gI n).prod 𝓘(ℝ, ahC n))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : TangentBundle (gI n) X ↦
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := fun p ↦ K p) v.proj (projection v.proj v.2))
  metric : Bundle.ContMDiffRiemannianMetric (gI n) ∞
    (Qa ℝ (Fin n)) (fun p ↦ K p)
namespace cUi
variable {n : ℕ} {X : Type u} [Qb X]
  [Qi (ModelProd (Qy 1) (Qa ℝ (Fin n))) X]
  [Qn (gI n) ∞ X]
  {K L : X → Submodule ℝ (ahC n)}
noncomputable def transport (D : cUi n X K) (h : K = L) :
    cUi n X L := h ▸ D
noncomputable def fiberEquiv (h : K = L) (p : X) : K p ≃L[ℝ] L p :=
  ContinuousLinearEquiv.ofEq (K p) (L p) (congrFun h p)
omit [Qb X]
  [Qi (ModelProd (Qy 1) (Qa ℝ (Fin n))) X]
  [Qn (gI n) ∞ X] in
theorem ztD (h : K = L) (p : X) (v : K p) :
    (fiberEquiv h p v).val = v.val := rfl
theorem qmE (D : cUi n X K) (h : K = L)
    (p : X) (Z : Qm (gI n) p) :
    (D.transport h).projection p Z = fiberEquiv h p (D.projection p Z) := by
  subst L
  rfl
theorem zs4 (D : cUi n X K) (h : K = L)
    (p : X) (Z : Qm (gI n) p) :
    ((D.transport h).projection p Z).val = (D.projection p Z).val := by
  rw [qmE, ztD]
theorem zs7 (D : cUi n X K) (h : K = L)
    (p : X) (v w : K p) :
    letI := D.topology
    letI := D.fiberBundle
    letI := D.vectorBundle
    letI := (D.transport h).topology
    letI := (D.transport h).fiberBundle
    letI := (D.transport h).vectorBundle
    (D.transport h).metric.inner p (fiberEquiv h p v) (fiberEquiv h p w) =
      D.metric.inner p v w := by
  subst L
  rfl
theorem zs5 (D : cUi n X K) (h : K = L) :
    letI := D.topology
    letI := D.fiberBundle
    letI := (D.transport h).topology
    letI := (D.transport h).fiberBundle
    Qf ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : Bundle.TotalSpace (Qa ℝ (Fin n)) (fun p ↦ K p) ↦
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := fun p ↦ L p) v.proj (fiberEquiv h v.proj v.2)) := by
  subst L
  let := D.topology
  let := D.fiberBundle
  change Qf _ _ ∞ id
  exact contMDiff_id
theorem zs6 (D : cUi n X K) (h : K = L) :
    letI := D.topology
    letI := D.fiberBundle
    letI := (D.transport h).topology
    letI := (D.transport h).fiberBundle
    Qf ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : Bundle.TotalSpace (Qa ℝ (Fin n)) (fun p ↦ L p) ↦
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := fun p ↦ K p) v.proj ((fiberEquiv h v.proj).symm v.2)) := by
  subst L
  let := D.topology
  let := D.fiberBundle
  change Qf _ _ ∞ id
  exact contMDiff_id
end cUi
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
noncomputable def gNq (S : ald n X time I) :
    cUi n S.Point
      (fun p ↦ bUp (n := n) S.rW p) where
  topology := S.gNb
  fiberBundle := S.gNc
  vectorBundle := S.gNd
  mol := S.gNe
  aBh := S.dR9
  projection := S.aou
  qmD := S.bIL
  a12 := S.b5W
  metric := S.metric
end PoincareMT.aNR
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology
namespace PoincareMT.aNR
theorem qms {I J : mO}
    (D : ayA I) (E : ayA J)
    (f : D.Point → E.Point) (hf : Qf (𝓡∂ 1) (𝓡∂ 1) ∞ f)
    (φ : ℝ → ℝ) (hval : ∀ x, (f x : ℝ) = φ (x : ℝ))
    (x : D.Point) (c : ℝ) (hφ : Qu φ c (x : ℝ)) :
    mfderiv (𝓡∂ 1) (𝓡∂ 1) f x (D.apD x) =
      c • E.apD (f x) := by
  let : Qi (Qy 1) D.Point := D.chartedSpace
  let : Qn (𝓡∂ 1) ∞ D.Point := D.isManifold
  let : Qi (Qy 1) E.Point := E.chartedSpace
  let : Qn (𝓡∂ 1) ∞ E.Point := E.isManifold
  apply (E.aWs (f x)).injective
  have o9 := mfderiv_comp x
    (E.aBh.mdifferentiable (by simp) (f x))
    (hf.mdifferentiable (by simp) x)
  have hscalar := hφ.hasFDerivAt.hasMFDerivAt.comp x
    (D.aBh.mdifferentiable (by simp) x).hasMFDerivAt
  have hfun : (Subtype.val : E.Point → ℝ) ∘ f =
      φ ∘ (Subtype.val : D.Point → ℝ) := funext hval
  have hderiv := hscalar.mfderiv
  rw [← hfun, o9, ← E.dQ3,
    ← D.dQ3] at hderiv
  have hvalue := congrArg
    (fun L : Qm (𝓡∂ 1) x →L[ℝ] ℝ ↦ L (D.apD x)) hderiv
  change (E.aWs (f x))
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) f x (D.apD x)) =
    (ContinuousLinearMap.toSpanSingleton ℝ c)
      (D.aWs x (D.apD x)) at hvalue
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ayA.apD, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.toSpanSingleton_apply_one, map_smul, smul_eq_mul, mul_one] using hvalue
noncomputable def f0X
    (I : mO) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (D : ayA I)
    (E : ayA (alD Q hQ a I)) :
    Qh (𝓡∂ 1) (𝓡∂ 1) D.Point E.Point ∞ where
  toFun := mof Q hQ a I
  invFun := j0E Q hQ a I
  left_inv := by
    intro t
    apply Subtype.ext
    exact caW Q hQ a t.val
  right_inv := by
    intro s
    apply Subtype.ext
    exact cgv Q hQ a s.val
  contMDiff_toFun := by
    apply qmr D E
    have lB : Qc ℝ ∞ (afw Q a) :=
      contDiff_const.mul (contDiff_id.sub contDiff_const)
    exact lB.contMDiff.comp D.aBh
  contMDiff_invFun := by
    apply qmr E D
    have lB : Qc ℝ ∞ (am6 Q a) :=
      contDiff_const.add (contDiff_id.div_const Q)
    exact lB.contMDiff.comp E.aBh
theorem zsJ
    (I : mO) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (D : ayA I)
    (E : ayA (alD Q hQ a I)) (t : D.Point) :
    mfderiv (𝓡∂ 1) (𝓡∂ 1) (f0X I Q hQ a D E) t
      (D.apD t) =
      Q • E.apD (f0X I Q hQ a D E t) := by
  apply qms D E _ (Diffeomorph.contMDiff _) (afw Q a)
    (fun _ ↦ rfl)
  convert! ((hasDerivAt_id (t : ℝ)).sub_const a).const_mul Q using 1
  simp
theorem p7s
    (I : mO) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (D : ayA I)
    (E : ayA (alD Q hQ a I)) (s : E.Point) :
    mfderiv (𝓡∂ 1) (𝓡∂ 1) (f0X I Q hQ a D E).symm s
      (E.apD s) =
      (1 / Q : ℝ) • D.apD ((f0X I Q hQ a D E).symm s) := by
  apply qms E D _ (Diffeomorph.contMDiff _) (am6 Q a)
    (fun _ ↦ rfl)
  convert! ((hasDerivAt_id (s : ℝ)).div_const Q).const_add a using 1
noncomputable def bI2 (T : a83)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) : gNo T Q hQ a where
  diffeomorph I := f0X I Q hQ a
    (T.interval I) (T.interval (alD Q hQ a I))
  ew2 _ _ := rfl
  inverse_eq _ _ := rfl
  derivative I := zsJ I Q hQ a
    (T.interval I) (T.interval (alD Q hQ a I))
  ijG I := p7s I Q hQ a
    (T.interval I) (T.interval (alD Q hQ a I))
end PoincareMT.aNR
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO}
structure aFQ (F : ald n X time I) (t : ℝ) where
  chartedSpace : Qi (Qa ℝ (Fin n)) (F.Slice t)
  isManifold : Qn (𝓡 n) ∞ (F.Slice t)
  t3Space : T3Space (F.Slice t)
  abd : SecondCountableTopology (F.Slice t)
  measurableSpace : MeasurableSpace (F.Slice t)
  borelSpace : BorelSpace (F.Slice t)
  aBh : Qf (𝓡 n) (gI n) ∞
    (Subtype.val : F.Slice t → F.Point)
  flD : Topology.IsEmbedding (Subtype.val : F.Slice t → F.Point)
  fNn : ∀ x : F.Slice t,
    Function.Injective
      (mfderiv (𝓡 n) (gI n) (Subtype.val : F.Slice t → F.Point) x)
  aoE : ∀ x : F.Slice t,
    Qm (𝓡 n) x ≃L[ℝ] F.Horizontal x.val
  dQ2 : ∀ x v, (aoE x v).val =
    mfderiv (𝓡 n) (gI n) (Subtype.val : F.Slice t → F.Point) x v
  metric : RiemannianMetric n (F.Slice t)
  ahN : ∀ x v w, metric.inner x v w =
    F.q8.inner x.val (aoE x v) (aoE x w)
namespace aFQ
variable {F : ald n X time I} {t : ℝ}
abbrev Point (_S : aFQ F t) := F.Slice t
instance aaw (S : aFQ F t) :
    Qi (Qa ℝ (Fin n)) S.Point := S.chartedSpace
instance (S : aFQ F t) : Qn (𝓡 n) ∞ S.Point := S.isManifold
instance p9 (S : aFQ F t) : T3Space S.Point := S.t3Space
instance w5 (S : aFQ F t) :
    SecondCountableTopology S.Point := S.abd
instance aaq (S : aFQ F t) : MeasurableSpace S.Point := S.measurableSpace
instance (S : aFQ F t) : BorelSpace S.Point := S.borelSpace
noncomputable abbrev abN (S : aFQ F t) :
    RiemannianMetric n S.Point := S.metric
end aFQ
structure dVv (n : ℕ) (X : Type u) [Qb X]
    (time : X → ℝ) (t : ℝ) where
  carrier : Type u
  topologicalSpace : Qb carrier
  chartedSpace : Qi (Qa ℝ (Fin n)) carrier
  isManifold : Qn (𝓡 n) ∞ carrier
  measurableSpace : MeasurableSpace carrier
  borelSpace : BorelSpace carrier
  metric : RiemannianMetric n carrier
  tol9 : carrier → X
  embedding : Topology.IsEmbedding tol9
  asE : ∀ x, time (tol9 x) = t
  range_eq : Set.range tol9 = {p | time p = t}
attribute [instance] dVv.topologicalSpace
  dVv.chartedSpace dVv.isManifold
  dVv.measurableSpace dVv.borelSpace
structure cCK (A : apE n X) where
  slice : ∀ t, dVv n X A.time t
  bUe : ∀ b t, t ∈ (A.box b).interval.domain →
    (A.box b).wA → (slice t).carrier
  gKD : ∀ b t ht, Qf (𝓡 n) (𝓡 n) ∞ (bUe b t ht)
  iBN : ∀ b t ht x,
    (slice t).tol9 (bUe b t ht x) = (A.box b).tol9 (⟨t, ht⟩, x)
  ahN : ∀ b t ht x v w,
    (slice t).metric.inner (bUe b t ht x)
      (mfderiv (𝓡 n) (𝓡 n) (bUe b t ht) x v)
      (mfderiv (𝓡 n) (𝓡 n) (bUe b t ht) x w) =
      (A.box b).metric (t, x) v w
structure fo5 (F : ald n X time I)
    (t : ℝ) (S : aFQ F t) (L : dVv n X time t) where
  identification : Qh (𝓡 n) (𝓡 n) L.carrier S.Point ∞
  b5T : ∀ x, (identification x).val = L.tol9 x
  iBO : ∀ x v,
    (S.aoE (identification x)
      (mfderiv (𝓡 n) (𝓡 n) identification x v)).val =
      mfderiv (𝓡 n) (gI n)
        (show L.carrier → F.Point from L.tol9) x v
  ahN : ∀ x v w,
    S.abN.inner (identification x)
      (mfderiv (𝓡 n) (𝓡 n) identification x v)
      (mfderiv (𝓡 n) (𝓡 n) identification x w) = L.metric.inner x v w
  measurable : Measurable identification ∧ Measurable identification.symm
end PoincareMT
end
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.dVv.borelSpace PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.aFQ.w5
section
open Set Metric
open scoped Topology unitInterval
universe u v
namespace Poincare.Topology
noncomputable section
open _root_.Topology.RelCWComplex
theorem adGK
    {X : Type u} [Qb X] [T2Space X]
    {Y : Type v} [Qb Y]
    (C D : Set X) [_root_.Topology.RelCWComplex C D] (m : Nat)
    (f : C(↥(skeletonLT C (m + 1)), Y))
    (H : C(unitInterval × ↥(skeletonLT C m), Y))
    (h0 : ∀ x : ↥(skeletonLT C m),
      H (0, x) = f ⟨x.val, skeletonLT_mono (by norm_num) x.property⟩) :
    ∃ F : C(unitInterval × ↥(skeletonLT C (m + 1)), Y),
      (∀ x, F (0, x) = f x) ∧
      (∀ (t : unitInterval) (x : ↥(skeletonLT C m)),
        F (t, ⟨x.val, skeletonLT_mono (by norm_num) x.property⟩) = H (t, x)) := by
  let A := skeletonLT C m
  let B := skeletonLT C (m + 1)
  let c (j : cell C m) : C(closedBall (0 : Fin m → ℝ) 1, ↥B) :=
    ⟨fun z => ⟨map m j z, closedCell_subset_skeletonLT m j ⟨z, z.property, rfl⟩⟩,
      ((continuousOn m j).domRestrict).subtype_mk _⟩
  let a (j : cell C m) : C(sphere (0 : Fin m → ℝ) 1, ↥A) :=
    ⟨fun z => ⟨map m j z, cellFrontier_subset_skeletonLT m j ⟨z, z.property, rfl⟩⟩,
      (((continuousOn m j).mono sphere_subset_closedBall).domRestrict).subtype_mk _⟩
  let Hj (j : cell C m) : C(unitInterval × sphere (0 : Fin m → ℝ) 1, Y) :=
    H.comp ⟨fun p => (p.1, a j p.2), continuous_fst.prodMk ((a j).continuous.comp continuous_snd)⟩
  have hj0 (j : cell C m) (z : sphere (0 : Fin m → ℝ) 1) :
      Hj j (0, z) = (f.comp (c j)) ⟨z.val, sphere_subset_closedBall z.property⟩ := h0 (a j z)
  have aAc (j : cell C m) := p2v (f.comp (c j)) (Hj j) (hj0 j)
  choose G hG0 bCT using aAc
  let old : C(↥A, C(unitInterval, Y)) :=
    ContinuousMap.curry (H.comp (Homeomorph.prodComm ↥A unitInterval : C(_, _)))
  let new (j : cell C m) : C(closedBall (0 : Fin m → ℝ) 1, C(unitInterval, Y)) :=
    ContinuousMap.curry (G j |>.comp
      (Homeomorph.prodComm (closedBall (0 : Fin m → ℝ) 1) unitInterval : C(_, _)))
  have fq (j : cell C m) (z : sphere (0 : Fin m → ℝ) 1) :
      new j ⟨z.val, sphere_subset_closedBall z.property⟩ = old (a j z) := by
    ext t
    exact bCT j t z
  obtain ⟨K, cbP, i8w⟩ := i8v C D m old new fq
  let F : C(unitInterval × ↥B, Y) :=
    K.uncurry.comp (Homeomorph.prodComm unitInterval ↥B : C(_, _))
  refine ⟨F, ?_, ?_⟩
  · intro x
    have hx : x.val ∈ (skeletonLT C m : Set X) ∪ ⋃ j : cell C m, closedCell m j := by
      simpa only [skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ, SetLike.mem_coe]
        using x.property
    rcases hx with hx | hx
    · have he : K x = old ⟨x.val, hx⟩ := cbP ⟨x.val, hx⟩
      exact (DFunLike.congr_fun he 0).trans (h0 ⟨x.val, hx⟩)
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      obtain ⟨z, hz, hzx⟩ := hxj
      have he : K x = new j ⟨z, hz⟩ :=
        (congrArg K (Subtype.ext hzx.symm)).trans (i8w j ⟨z, hz⟩)
      exact (DFunLike.congr_fun he 0).trans
        ((hG0 j ⟨z, hz⟩).trans (congrArg f (Subtype.ext hzx)))
  · intro t x
    exact DFunLike.congr_fun (cbP x) t
end
end Poincare.Topology
end
section
open Set Metric
open scoped Topology unitInterval
universe u v
namespace Poincare.Topology
noncomputable section
open _root_.Topology.RelCWComplex
theorem adGV
    {X : Type u} [Qb X] [T2Space X]
    {Y : Type v} [Qb Y]
    (C D : Set X) [_root_.Topology.RelCWComplex C D] (m : Nat)
    (f g : C(↥(skeletonLT C (m + 1)), Y))
    (H : C(unitInterval × ↥(skeletonLT C m), Y))
    (h0 : ∀ x : ↥(skeletonLT C m),
      H (0, x) = f ⟨x.val, skeletonLT_mono (by norm_num) x.property⟩)
    (h1 : ∀ x : ↥(skeletonLT C m),
      H (1, x) = g ⟨x.val, skeletonLT_mono (by norm_num) x.property⟩)
    (G : cell C m → C(unitInterval × closedBall (0 : Fin m → Real) 1, Y))
    (hG0 : ∀ (j : cell C m) z,
      G j (0, z) = f ⟨map m j z, closedCell_subset_skeletonLT m j ⟨z, z.property, rfl⟩⟩)
    (hG1 : ∀ (j : cell C m) z,
      G j (1, z) = g ⟨map m j z, closedCell_subset_skeletonLT m j ⟨z, z.property, rfl⟩⟩)
    (bCT : ∀ (j : cell C m) (t : unitInterval) (z : sphere (0 : Fin m → Real) 1),
      G j (t, ⟨z.val, sphere_subset_closedBall z.property⟩) =
        H (t, ⟨map m j z, cellFrontier_subset_skeletonLT m j ⟨z, z.property, rfl⟩⟩)) :
    ∃ F : f.Homotopy g, ∀ (t : unitInterval) (x : ↥(skeletonLT C m)),
      F (t, ⟨x.val, skeletonLT_mono (by norm_num) x.property⟩) = H (t, x) := by
  let A := skeletonLT C m
  let B := skeletonLT C (m + 1)
  let old : C(↥A, C(unitInterval, Y)) :=
    ContinuousMap.curry (H.comp (Homeomorph.prodComm ↥A unitInterval : C(_, _)))
  let new (j : cell C m) : C(closedBall (0 : Fin m → Real) 1, C(unitInterval, Y)) :=
    ContinuousMap.curry ((G j).comp
      (Homeomorph.prodComm (closedBall (0 : Fin m → Real) 1) unitInterval : C(_, _)))
  have fq (j : cell C m) (z : sphere (0 : Fin m → Real) 1) :
      new j ⟨z.val, sphere_subset_closedBall z.property⟩ =
        old ⟨map m j z, cellFrontier_subset_skeletonLT m j ⟨z, z.property, rfl⟩⟩ := by
    ext t
    exact bCT j t z
  obtain ⟨K, cbP, i8w⟩ := i8v C D m old new fq
  let F : C(unitInterval × ↥B, Y) :=
    K.uncurry.comp (Homeomorph.prodComm unitInterval ↥B : C(_, _))
  have j6 (t : unitInterval) (q : C(↥B, Y))
      (hold : ∀ x : ↥A, H (t, x) = q ⟨x.val, skeletonLT_mono (by norm_num) x.property⟩)
      (hcell : ∀ (j : cell C m) z,
        G j (t, z) = q ⟨map m j z, closedCell_subset_skeletonLT m j ⟨z, z.property, rfl⟩⟩) :
      ∀ x, F (t, x) = q x := by
    intro x
    have hx : x.val ∈ (A : Set X) ∪ ⋃ j : cell C m, closedCell m j := by
      simpa only [A, skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ, SetLike.mem_coe]
        using x.property
    rcases hx with hx | hx
    · exact (DFunLike.congr_fun (cbP ⟨x.val, hx⟩) t).trans (hold ⟨x.val, hx⟩)
    · obtain ⟨j, z, hz, hzx⟩ := Set.mem_iUnion.mp hx
      have he : K x = new j ⟨z, hz⟩ :=
        (congrArg K (Subtype.ext hzx.symm)).trans (i8w j ⟨z, hz⟩)
      exact (DFunLike.congr_fun he t).trans
        ((hcell j ⟨z, hz⟩).trans (congrArg q (Subtype.ext hzx)))
  refine ⟨{
    toContinuousMap := F
    map_zero_left := j6 0 f h0 hG0
    map_one_left := j6 1 g h1 hG1 }, ?_⟩
  intro t x
  exact DFunLike.congr_fun (cbP x) t
end
end Poincare.Topology
end
section
open Set Metric
open scoped Topology unitInterval
universe u v
namespace Poincare.Topology
noncomputable section
open _root_.Topology.RelCWComplex
theorem r0V
    {X : Type u} [Qb X] [T2Space X]
    {Y : Type v} [Qb Y]
    (C D : Set X) [_root_.Topology.RelCWComplex C D] (n : Nat)
    (hpi : ∀ y : Y, Subsingleton (HomotopyGroup.Pi (n + 1) Y y))
    (f g : C(↥(skeletonLT C ((n + 2 : Nat) : ℕ∞)), Y))
    (H : C(unitInterval × ↥(skeletonLT C ((n + 1 : Nat) : ℕ∞)), Y))
    (h0 : ∀ x : ↥(skeletonLT C ((n + 1 : Nat) : ℕ∞)),
      H (0, x) = f ⟨x.val, skeletonLT_mono (by norm_num) x.property⟩)
    (h1 : ∀ x : ↥(skeletonLT C ((n + 1 : Nat) : ℕ∞)),
      H (1, x) = g ⟨x.val, skeletonLT_mono (by norm_num) x.property⟩) :
    ∃ F : C(unitInterval × ↥(skeletonLT C ((n + 2 : Nat) : ℕ∞)), Y),
      (∀ x, F (0, x) = f x) ∧ (∀ x, F (1, x) = g x) ∧
      (∀ (t : unitInterval) (x : ↥(skeletonLT C ((n + 1 : Nat) : ℕ∞))),
        F (t, ⟨x.val, skeletonLT_mono (by norm_num) x.property⟩) = H (t, x)) := by
  let A := skeletonLT C ((n + 1 : Nat) : ℕ∞)
  let B := skeletonLT C ((n + 2 : Nat) : ℕ∞)
  let c (j : cell C (n + 1)) : C(closedBall (0 : Fin (n + 1) → ℝ) 1, ↥B) :=
    ⟨fun z => ⟨map (n + 1) j z,
      closedCell_subset_skeletonLT (n + 1) j ⟨z, z.property, rfl⟩⟩,
      ((continuousOn (n + 1) j).domRestrict).subtype_mk _⟩
  let a (j : cell C (n + 1)) : C(sphere (0 : Fin (n + 1) → ℝ) 1, ↥A) :=
    ⟨fun z => ⟨map (n + 1) j z,
      cellFrontier_subset_skeletonLT (n + 1) j ⟨z, z.property, rfl⟩⟩,
      (((continuousOn (n + 1) j).mono sphere_subset_closedBall).domRestrict).subtype_mk _⟩
  let Hj (j : cell C (n + 1)) : C(unitInterval × sphere (0 : Fin (n + 1) → ℝ) 1, Y) :=
    H.comp ⟨fun p => (p.1, a j p.2), continuous_fst.prodMk ((a j).continuous.comp continuous_snd)⟩
  have hj0 (j : cell C (n + 1)) (z : sphere (0 : Fin (n + 1) → ℝ) 1) :
      Hj j (0, z) = (f.comp (c j)) ⟨z.val, sphere_subset_closedBall z.property⟩ := h0 (a j z)
  have hj1 (j : cell C (n + 1)) (z : sphere (0 : Fin (n + 1) → ℝ) 1) :
      Hj j (1, z) = (g.comp (c j)) ⟨z.val, sphere_subset_closedBall z.property⟩ := h1 (a j z)
  have aAc (j : cell C (n + 1)) := adHb n hpi
    (f.comp (c j)) (g.comp (c j)) (Hj j) (hj0 j) (hj1 j)
  choose G hG0 hG1 bCT using aAc
  let old : C(↥A, C(unitInterval, Y)) :=
    ContinuousMap.curry (H.comp (Homeomorph.prodComm ↥A unitInterval : C(_, _)))
  let new (j : cell C (n + 1)) : C(closedBall (0 : Fin (n + 1) → ℝ) 1, C(unitInterval, Y)) :=
    ContinuousMap.curry (G j |>.comp
      (Homeomorph.prodComm (closedBall (0 : Fin (n + 1) → ℝ) 1) unitInterval : C(_, _)))
  have fq (j : cell C (n + 1)) (z : sphere (0 : Fin (n + 1) → ℝ) 1) :
      new j ⟨z.val, sphere_subset_closedBall z.property⟩ = old (a j z) := by
    ext t
    exact bCT j t z
  obtain ⟨nwu, adHc, adHd⟩ := i8v C D (n + 1) old new fq
  have heq : (B : Set X) = skeletonLT C ((n + 1 : Nat) + 1) := by
    dsimp only [B]
    have hn : ((n + 2 : Nat) : ℕ∞) = ((n + 1 : Nat) : ℕ∞) + 1 := by
      rw [ENat.natCast_add]
      rfl
    exact congrArg (fun k : ℕ∞ => (skeletonLT C k : Set X)) hn
  let e : ↥B ≃ₜ ↥(skeletonLT C ((n + 1 : Nat) + 1)) := Homeomorph.setCongr heq
  let K : C(↥B, C(unitInterval, Y)) := nwu.comp (e : C(_, _))
  have cbP (x : ↥A) : K ⟨x.val, skeletonLT_mono (by norm_num) x.property⟩ = old x :=
    (congrArg                                        nwu (Subtype.ext rfl)).trans (adHc x)
  have i8w (j : cell C (n + 1)) (z : closedBall (0 : Fin (n + 1) → ℝ) 1) :
      K (c j z) = new j z :=
    (congrArg nwu (Subtype.ext rfl)).trans (adHd j z)
  let F : C(unitInterval × ↥B, Y) :=
    K.uncurry.comp (Homeomorph.prodComm unitInterval ↥B : C(_, _))
  have j6 (t : unitInterval) (q : C(↥B, Y))
      (hold : ∀ x : ↥A, H (t, x) = q ⟨x.val, skeletonLT_mono (by norm_num) x.property⟩)
      (hcell : ∀ (j : cell C (n + 1)) z, G j (t, z) = q (c j z)) :
      ∀ x, F (t, x) = q x := by
    intro x
    have adHe : x.val ∈ skeletonLT C ((n + 1 : Nat) + 1) := by
      have hp := x.property
      change x.val ∈ skeletonLT C ((n + 2 : Nat) : ℕ∞) at hp
      have hn : ((n + 2 : Nat) : ℕ∞) = ((n + 1 : Nat) : ℕ∞) + 1 := by
        rw [ENat.natCast_add]
        rfl
      rw [hn] at hp
      exact hp
    have hx : x.val ∈ (A : Set X) ∪ ⋃ j : cell C (n + 1), closedCell (n + 1) j := by
      simpa only [A, skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ, SetLike.mem_coe]
        using adHe
    rcases hx with hx | hx
    · exact (DFunLike.congr_fun (cbP ⟨x.val, hx⟩) t).trans (hold ⟨x.val, hx⟩)
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      obtain ⟨z, hz, hzx⟩ := hxj
      have he : K x = new j ⟨z, hz⟩ :=
        (congrArg K (Subtype.ext hzx.symm)).trans (i8w j ⟨z, hz⟩)
      exact (DFunLike.congr_fun he t).trans
        ((hcell j ⟨z, hz⟩).trans (congrArg q (Subtype.ext hzx)))
  exact ⟨F, j6 0 f h0 hG0, j6 1 g h1 hG1,
    fun t x => DFunLike.congr_fun (cbP x) t⟩
end
end Poincare.Topology
end
section
set_option autoImplicit true
namespace Poincare.Topology
noncomputable section
open CategoryTheory Filter FundamentalGroupoid Set _root_.Topology Path
variable {X : Type*} [Qb X]
structure bHn (n : ℕ) : Type where
  t : Fin (n + 1) → unitInterval
  mono : Monotone t
  g1U : t 0 = 0
  eFt : t (Fin.last n) = 1
namespace bHn
attribute [simp, grind =] g1U eFt
instance : IsEmpty (bHn 0) where
  false part := by
    have h0 : part.t 0 = 0 := part.g1U
    have h1 : part.t 0 = 1 := part.eFt
    exact zero_ne_one (h0.symm.trans h1)
end bHn
structure cNo (X : Type*) [Qb X] (n : ℕ) : Type _ where
  U : Fin n → Set X
  V : Fin (n + 1) → Set X
  U_open : ∀ i, IsOpen (U i)
  g1S : ∀ i, dvU (U i)
  V_open : ∀ j, IsOpen (V j)
  kyF : ∀ j, IsPathConnected (V j)
  kyH : ∀ i : Fin n, V i.castSucc ⊆ U i
  i7O : ∀ i : Fin n, V i.succ ⊆ U i
structure d1f {X : Type*} [Qb X] {x y : X} {n : ℕ}
    (γ : Path x y) (part : bHn n) (T : cNo X n) : Prop where
  i7P : ∀ i (s : unitInterval),
    (part.t i.castSucc : ℝ) ≤ s ∧ s ≤ (part.t i.succ : ℝ) → γ s ∈ T.U i
  g1R : ∀ j, γ (part.t j) ∈ T.V j
lemma d1f.rXY {X : Type*} [Qb X] {x y : X} {n : ℕ}
    {γ : Path x y} {part : bHn n} {T : cNo X n}
    (hγ : d1f γ part T) (i : Fin n) :
    Set.range (γ.subpath (part.t i.castSucc) (part.t i.succ)) ⊆ T.U i := by
  intro z hz
  obtain ⟨t, rfl⟩ := hz
  have h_mono : (part.t i.castSucc : ℝ) ≤ part.t i.succ :=
    part.mono i.castSucc_lt_succ.le
  simpa [Path.subpath] using
    hγ.i7P i (Set.Icc.convexComb (part.t i.castSucc) (part.t i.succ) t)
      ⟨Set.Icc.le_convexComb h_mono t, Set.Icc.convexComb_le h_mono t⟩
def cNo.toSet {X : Type*} [Qb X] {x y : X} {n : ℕ}
    (part : bHn n) (T : cNo X n) : Set (Path x y) :=
  {γ | d1f γ part T}
@[simp] theorem cNo.mem_toSet_iff {X : Type*} [TopologicalSpace X] {x y : X} {n : ℕ}
    (part : bHn n) (T : cNo X n) (γ : Path x y) :
    γ ∈ T.toSet part ↔ d1f γ part T :=
  Iff.rfl
private theorem _root_.Path.adya {x y : X} (γ : Path x y) (P : Set X → Prop)
    (h : ∀ z ∈ Set.range γ, ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ P U) :
    ∃ (n : ℕ) (part : bHn n),
      ∀ i : Fin n, ∃ U : Set X, IsOpen U ∧ P U ∧
        ∀ s : unitInterval, (part.t i.castSucc : ℝ) ≤ s ∧ s ≤ (part.t i.succ : ℝ) →
          γ s ∈ U := by
  choose U blW adyb hU_P using h
  obtain ⟨t, ht0, ht_mono, ⟨N, hN⟩, adyd⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun z : Set.range γ ↦ (blW z.val z.property).preimage γ.continuous)
      (fun s _ ↦
        Set.mem_iUnion.2
          ⟨⟨γ s, ⟨s, rfl⟩⟩, adyb (γ s) ⟨s, rfl⟩⟩)
  let part : bHn N := {
    t := fun k ↦ t (k : ℕ)
    mono := fun _ _ hij ↦ ht_mono hij
    g1U := by simpa using ht0
    eFt := by simpa using hN N le_rfl
  }
  refine ⟨N, part, fun i ↦ ?_⟩
  obtain ⟨⟨z, hz⟩, adye⟩ := adyd i
  exact ⟨U z hz, blW z hz, hU_P z hz, fun s hs ↦ adye ⟨hs.1, hs.2⟩⟩
private theorem _root_.Path.adyf [Qr X]
    {x y : X} {γ : Path x y} {n : ℕ} {t : Fin (n + 1) → unitInterval} {U : Fin n → Set X}
    (h_mono : Monotone t) (blW : ∀ i, IsOpen (U i))
    (g1V : ∀ i : Fin n, ∀ s : unitInterval,
      (t i.castSucc : ℝ) ≤ s ∧ s ≤ (t i.succ : ℝ) → γ s ∈ U i) (j : Fin (n + 1)) :
    ∃ V : Set X, IsOpen V ∧ IsPathConnected V ∧ γ (t j) ∈ V ∧
      (∀ i : Fin n, j = i.castSucc → V ⊆ U i) ∧
      (∀ i : Fin n, j = i.succ → V ⊆ U i) := by
  let i7T := ⋂ i : Fin n, ⋂ (_ : j = i.castSucc ∨ j = i.succ), U i
  have rXZ : γ (t j) ∈ i7T := by
    simp only [i7T, Set.mem_iInter]
    intro i hi
    exact g1V i (t j) <| by
      cases hi with
      | inl h =>
          constructor <;> apply h_mono <;> simp [h, Fin.le_def]
      | inr h =>
          constructor <;> apply h_mono <;> simp [h, Fin.le_def, Fin.succ]
  refine ⟨pathComponentIn i7T (γ (t j)), ?_, isPathConnected_pathComponentIn rXZ,
    mem_pathComponentIn_self rXZ, ?_, ?_⟩
  · apply IsOpen.pathComponentIn
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro _
    exact blW i
  · intro i hi
    trans i7T
    · exact pathComponentIn_subset
    · exact Set.iInter_subset_of_subset i <| Set.iInter_subset_of_subset (Or.inl hi) <| subset_rfl
  · intro i hi
    trans i7T
    · exact pathComponentIn_subset
    · exact Set.iInter_subset_of_subset i <| Set.iInter_subset_of_subset (Or.inr hi) <| subset_rfl
private theorem _root_.Path.adyg [Qr X]
    {x y : X} {γ : Path x y} {n : ℕ} {t : Fin (n + 1) → unitInterval} {U : Fin n → Set X}
    (h_mono : Monotone t) (blW : ∀ i, IsOpen (U i))
    (g1V : ∀ i : Fin n, ∀ s : unitInterval,
      (t i.castSucc : ℝ) ≤ s ∧ s ≤ (t i.succ : ℝ) → γ s ∈ U i) :
    ∃ V : Fin (n + 1) → Set X,
      (∀ j, IsOpen (V j)) ∧
      (∀ j, IsPathConnected (V j)) ∧
      (∀ j, γ (t j) ∈ V j) ∧
      (∀ i : Fin n, V i.castSucc ⊆ U i) ∧
      (∀ i : Fin n, V i.succ ⊆ U i) := by
  choose V hV_open nt5 nt6 nt7 nt8 using
    Path.adyf h_mono blW g1V
  refine ⟨V, hV_open, nt5, nt6, ?_, ?_⟩
  · intro i
    exact nt7 i.castSucc i rfl
  · intro i
    exact nt8 i.succ i rfl
theorem _root_.Path.rXL [Qr X] {x y : X}
    (γ : Path x y) (e6P : ekZ (Set.range γ)) :
    ∃ (n : ℕ) (part : bHn n) (T : cNo X n), d1f γ part T := by
  obtain ⟨n, part, adyh⟩ := γ.adya
    (fun U ↦ IsPathConnected U ∧ dvU U)
    (fun z hz ↦
      (e6P.at hz).kyL)
  choose U blW adyi g1V using adyh
  obtain ⟨V, hV_open, nt5, nt6, nt7, nt8⟩ :=
    Path.adyg part.mono blW g1V
  let T : cNo X n := {
    U := U
    V := V
    U_open := blW
    g1S := fun i ↦ (adyi i).2
    V_open := hV_open
    kyF := nt5
    kyH := nt7
    i7O := nt8
  }
  refine ⟨n, part, T, ?_⟩
  exact { i7P := g1V, g1R := nt6 }
private theorem adyj {x y : X} {n : ℕ}
    (part : bHn n) (U : Fin n → Set X) (blW : ∀ i, IsOpen (U i)) :
    IsOpen {γ' : Path x y | ∀ i (s : unitInterval),
      (part.t i.castSucc : ℝ) ≤ s ∧ s ≤ (part.t i.succ : ℝ) → γ' s ∈ U i} := by
  have hrw : {γ' : Path x y | ∀ i (s : unitInterval),
        (part.t i.castSucc : ℝ) ≤ s ∧ s ≤ (part.t i.succ : ℝ) → γ' s ∈ U i} =
      ⋂ i : Fin n, {γ' : Path x y | ∀ s : unitInterval,
        (part.t i.castSucc : ℝ) ≤ s ∧ s ≤ (part.t i.succ : ℝ) → γ' s ∈ U i} := by
    ext γ'
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hrw]
  apply isOpen_iInter_of_finite
  intro i
  let K_i : Set unitInterval := Set.Icc (part.t i.castSucc) (part.t i.succ)
  have adyk : Ql K_i := isCompact_Icc
  have h_eq : {γ' : Path x y | ∀ s : unitInterval,
      (part.t i.castSucc : ℝ) ≤ s ∧ s ≤ (part.t i.succ : ℝ) → γ' s ∈ U i} =
    {γ' : Path x y | Set.MapsTo γ' K_i (U i)} := by
    ext γ'
    simp only [Set.mem_ofPred_eq, Set.MapsTo, K_i, Set.mem_Icc]
    refine forall_congr' fun s ↦ ?_
    constructor
    · intro h hs; exact h hs
    · intro h hs; exact h hs
  rw [h_eq]
  have hpre : {γ' : Path x y | Set.MapsTo γ' K_i (U i)} =
      (↑) ⁻¹' {f : C(unitInterval, X) | Set.MapsTo f K_i (U i)} := rfl
  rw [hpre]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo adyk (blW i)).preimage
    continuous_induced_dom
private theorem adyl {x y : X} {n : ℕ}
    (part : bHn n) (V : Fin (n + 1) → Set X) (hV_open : ∀ j, IsOpen (V j)) :
    IsOpen {γ' : Path x y | ∀ j, γ' (part.t j) ∈ V j} := by
  have hrw : {γ' : Path x y | ∀ j, γ' (part.t j) ∈ V j} =
      ⋂ j : Fin (n + 1), {γ' : Path x y | γ' (part.t j) ∈ V j} := by
    ext γ'
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hrw]
  apply isOpen_iInter_of_finite
  intro j
  exact (hV_open j).preimage <|
    (continuous_eval_const (part.t j)).comp continuous_induced_dom
theorem adym {x y : X} {n : ℕ}
    (part : bHn n) (U : Fin n → Set X) (V : Fin (n + 1) → Set X)
    (blW : ∀ i, IsOpen (U i)) (hV_open : ∀ j, IsOpen (V j)) :
    IsOpen {γ' : Path x y |
      (∀ i (s : unitInterval),
        (part.t i.castSucc : ℝ) ≤ s ∧ s ≤ (part.t i.succ : ℝ) → γ' s ∈ U i) ∧
      ∀ j, γ' (part.t j) ∈ V j} := by
  rw [Set.ofPred_and]
  exact (adyj part U blW).inter
    (adyl part V hV_open)
theorem cNo.isOpen {x y : X} {n : ℕ} (part : bHn n) (T : cNo X n) :
    IsOpen (T.toSet (x := x) (y := y) part) := by
  have : T.toSet (x := x) (y := y) part =
      {γ' : Path x y |
        (∀ i (s : unitInterval),
          (part.t i.castSucc : ℝ) ≤ s ∧ s ≤ (part.t i.succ : ℝ) → γ' s ∈ T.U i) ∧
        ∀ j, γ' (part.t j) ∈ T.V j} := by
    ext γ'
    simp only [cNo.mem_toSet_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨h.i7P, h.g1R⟩
    · intro ⟨h1, h2⟩
      exact ⟨h1, h2⟩
  rw [this]
  exact adym part T.U T.V T.U_open T.V_open
theorem _root_.Path.adyn {x y y' : X} {n : ℕ} (γ : Path x y) (γ' : Path x y')
    (part : bHn n) (T : cNo X n)
    (hγ : d1f γ part T) (hγ' : d1f γ' part T) :
    ∃ α : (i : Fin (n + 1)) → Path (γ (part.t i)) (γ' (part.t i)),
      (∀ j, Set.range (α j) ⊆ T.V j) ∧
      (∀ (i : Fin n), Set.range (α i.castSucc) ⊆ T.U i ∧ Set.range (α i.succ) ⊆ T.U i) := by
  have adyo : ∀ j, ∃ α_j : Path (γ (part.t j)) (γ' (part.t j)),
      Set.range α_j ⊆ T.V j := fun j ↦
    let h := (T.kyF j).joinedIn _ (hγ.g1R j) _
      (hγ'.g1R j)
    ⟨h.somePath, Set.range_subset_iff.mpr h.somePath_mem⟩
  choose α nt9 using adyo
  refine ⟨α, nt9, fun i ↦ ?_⟩
  constructor
  · calc Set.range (α i.castSucc) ⊆ T.V i.castSucc := nt9 i.castSucc
      _ ⊆ T.U i := T.kyH i
  · calc Set.range (α i.succ) ⊆ T.V i.succ := nt9 i.succ
      _ ⊆ T.U i := T.i7O i
theorem _root_.Path.adyq {a b c d : X} (U : Set X) (hU : dvU U)
    (γ : Path a b) (γ' : Path c d) (rX0 : Path a c) (rX1 : Path b d)
    (hγ : Set.range γ ⊆ U) (hγ' : Set.range γ' ⊆ U)
    (adyr : Set.range rX0 ⊆ U) (g1W : Set.range rX1 ⊆ U) :
    Path.Homotopic (γ.trans rX1) (rX0.trans γ') := by
  apply hU.apply
  · rw [Path.trans_range]; exact Set.union_subset hγ g1W
  · rw [Path.trans_range]; exact Set.union_subset adyr hγ'
theorem _root_.Path.Homotopic.Quotient.rX2
    {x y : X} (p : Path x y) {n : ℕ} (part : bHn n)
    (h₁ : x = p (part.t 0)) (h₂ : y = p (part.t (Fin.last n))) :
    (Path.Homotopic.Quotient.mk (p.subpath (part.t 0) (part.t (Fin.last n)))).cast h₁ h₂ =
      Path.Homotopic.Quotient.mk p := by
  convert congrArg (fun q ↦ q.cast p.source.symm p.target.symm)
    (Path.Homotopic.Quotient.subpath_zero_one p)
  · simp [part.g1U]
  · simp [part.eFt]
  · simp
theorem _root_.Path.fz1 {x y : X} (p : Path x y)
    {n : ℕ} (part : bHn n) : x = p (part.t 0) := by
  rw [part.g1U, p.source]
theorem _root_.Path.fz2 {x y : X} (p : Path x y)
    {n : ℕ} (part : bHn n) : y = p (part.t (Fin.last n)) := by
  rw [part.eFt, p.target]
private def _root_.Path.e6Q {x y y' : X} {n : ℕ}
    (γ : Path x y) (γ' : Path x y') (part : bHn n)
    (α : (i : Fin (n + 1)) → Path (γ (part.t i)) (γ' (part.t i))) (i : Fin (n + 1)) :
    Path x y' :=
  (((γ.subpath (part.t 0) (part.t i)).trans (α i)).trans
    (γ'.subpath (part.t i) (part.t (Fin.last n)))).cast
    (by rw [part.g1U, γ.source])
    (by rw [part.eFt, γ'.target])
private lemma _root_.Path.adys {x y y' : X} {n : ℕ}
    (γ : Path x y) (γ' : Path x y') (part : bHn n)
    (α : (i : Fin (n + 1)) → Path (γ (part.t i)) (γ' (part.t i))) :
    Path.Homotopic (Path.e6Q γ γ' part α 0)
      (((α 0).cast (Path.fz1 γ part)
                   (Path.fz1 γ' part)).trans γ') := by
  apply Path.Homotopic.Quotient.exact
  dsimp [Path.e6Q]
  rw [Path.Homotopic.Quotient.subpath_self,
      Path.Homotopic.Quotient.rX2 γ' part]
  simp
private lemma _root_.Path.adyt {x y y' : X} {n : ℕ}
    (γ : Path x y) (γ' : Path x y') (part : bHn n)
    (α : (i : Fin (n + 1)) → Path (γ (part.t i)) (γ' (part.t i))) :
    Path.Homotopic (Path.e6Q γ γ' part α (Fin.last n))
      (γ.trans ((α (Fin.last n)).cast
        (Path.fz2 γ part)
        (Path.fz2 γ' part))) := by
  apply Path.Homotopic.Quotient.exact
  dsimp [Path.e6Q]
  rw [Path.Homotopic.Quotient.subpath_self,
      Path.Homotopic.Quotient.rX2 γ part]
  simp
open Path.Homotopic.Quotient in
private lemma _root_.Path.adyu {x y y' : X} {n : ℕ}
    (γ : Path x y) (γ' : Path x y') (part : bHn n)
    (α : (i : Fin (n + 1)) → Path (γ (part.t i)) (γ' (part.t i))) (i : Fin n)
    (adyv : Path.Homotopic ((γ.subpath (part.t i.castSucc) (part.t i.succ)).trans (α i.succ))
        ((α i.castSucc).trans (γ'.subpath (part.t i.castSucc) (part.t i.succ)))) :
    Path.Homotopic (Path.e6Q γ γ' part α i.succ)
      (Path.e6Q γ γ' part α i.castSucc) := by
  apply exact
  simp only [Path.e6Q, mk_trans, mk_cast]
  rw [← Path.Homotopic.Quotient.kyK γ
    (part.t 0) (part.t i.castSucc) (part.t i.succ)]
  rw [← Path.Homotopic.Quotient.kyK γ'
    (part.t i.castSucc) (part.t i.succ) (part.t (Fin.last n))]
  simp only [trans_assoc]
  have h_eq :
      (Path.Homotopic.Quotient.mk (γ.subpath (part.t i.castSucc) (part.t i.succ))).trans
          (Path.Homotopic.Quotient.mk (α i.succ)) =
        (Path.Homotopic.Quotient.mk (α i.castSucc)).trans
          (Path.Homotopic.Quotient.mk (γ'.subpath (part.t i.castSucc) (part.t i.succ))) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.mpr adyv
  rw [← Path.Homotopic.Quotient.trans_assoc
        (Path.Homotopic.Quotient.mk (γ.subpath (part.t i.castSucc) (part.t i.succ))),
      h_eq,
      Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (α i.castSucc))]
theorem _root_.Path.adyw {x y y' : X} {n : ℕ}
    (γ : Path x y) (γ' : Path x y') (part : bHn n)
    (α : (i : Fin (n + 1)) → Path (γ (part.t i)) (γ' (part.t i))) (i7U : ∀ (i : Fin n),
        Path.Homotopic
          ((γ.subpath (part.t i.castSucc) (part.t i.succ)).trans (α i.succ))
          ((α i.castSucc).trans (γ'.subpath (part.t i.castSucc) (part.t i.succ)))) :
    Path.Homotopic
      (γ.trans ((α (Fin.last n)).cast
        (Path.fz2 γ part)
        (Path.fz2 γ' part)))
      (((α 0).cast (Path.fz1 γ part)
                   (Path.fz1 γ' part)).trans γ') := by
  have h_chain : ∀ i : Fin (n + 1),
      Path.Homotopic (Path.e6Q γ γ' part α i)
        (Path.e6Q γ γ' part α 0) := by
    intro i
    induction i using Fin.induction with
    | zero => exact Path.Homotopic.refl _
    | succ i ih =>
      exact (Path.adyu γ γ' part α i (i7U i)).trans ih
  exact (Path.adyt γ γ' part α).symm.trans
    ((h_chain (Fin.last n)).trans (Path.adys γ γ' part α))
theorem _root_.Path.rX3 {x : X} (γ : Path x x)
    (U : Set X) (hU : dvU U) (hγU : Set.range γ ⊆ U) :
    Path.Homotopic γ (Path.refl x) :=
  hU.apply γ (Path.refl x) hγU <| by
    rintro _ ⟨_, rfl⟩
    simpa [γ.source] using hγU ⟨0, rfl⟩
private theorem _root_.Path.adyx
    {x y y' : X} {n : ℕ} (γ : Path x y) (γ' : Path x y') (part : bHn n)
    (α : (i : Fin (n + 1)) → Path (γ (part.t i)) (γ' (part.t i)))
    (U₀ : Set X) (hU₀ : dvU U₀) (nua : Set.range (α 0) ⊆ U₀) :
    let α₀ := (α 0).cast (Path.fz1 γ part)
      (Path.fz1 γ' part)
    Path.Homotopic α₀ (Path.refl x) := by
  intro α₀
  apply Path.rX3 α₀ U₀ hU₀
  simpa only [α₀, Path.cast_coe] using nua
theorem _root_.Path.adyy {x y y' : X} {n : ℕ}
    (γ : Path x y) (γ' : Path x y') (part : bHn n)
    (α : (i : Fin (n + 1)) → Path (γ (part.t i)) (γ' (part.t i))) (i7U : ∀ (i : Fin n),
        Path.Homotopic
          ((γ.subpath (part.t i.castSucc) (part.t i.succ)).trans (α i.succ))
          ((α i.castSucc).trans (γ'.subpath (part.t i.castSucc) (part.t i.succ))))
    (U₀ : Set X) (hU₀ : dvU U₀)
    (nua : Set.range (α 0) ⊆ U₀) :
    Path.Homotopic
      (γ.trans ((α (Fin.last n)).cast
        (Path.fz2 γ part)
        (Path.fz2 γ' part)))
      γ' := by
  have nt0 := adyw γ γ' part α i7U
  let α₀ := (α 0).cast (Path.fz1 γ part)
                       (Path.fz1 γ' part)
  have adyz : Path.Homotopic α₀ (Path.refl x) := by
    simpa [α₀] using
      Path.adyx γ γ' part α
        U₀ hU₀ nua
  exact nt0.trans <| Path.Homotopic.nt4 adyz
theorem _root_.Path.rXK {x y y' : X} {n : ℕ}
    (γ : Path x y) (part : bHn n) (T : cNo X n) (hγ : d1f γ part T)
    (γ' : Path x y') (hγ' : d1f γ' part T) :
    ∃ ρ : Path y y', Set.range ρ ⊆ T.V (Fin.last n) ∧ Path.Homotopic (γ.trans ρ) γ' := by
  cases n with
  | zero => exact isEmptyElim part
  | succ n' =>
    obtain ⟨α, adyA, nuc⟩ := Path.adyn γ γ' part T hγ hγ'
    have i7U : ∀ (i : Fin (n' + 1)),
        Path.Homotopic
          ((γ.subpath (part.t i.castSucc) (part.t i.succ)).trans (α i.succ))
          ((α i.castSucc).trans (γ'.subpath (part.t i.castSucc) (part.t i.succ))) := by
      intro i
      apply adyq (T.U i) (T.g1S i)
      · exact hγ.rXY i
      · exact hγ'.rXY i
      · exact (nuc i).1
      · exact (nuc i).2
    let ρ : Path y y' := (α (Fin.last (n' + 1))).cast
      (Path.fz2 γ part)
      (Path.fz2 γ' part)
    refine ⟨ρ, ?_, ?_⟩
    · simpa only [ρ, Path.cast_coe] using adyA (Fin.last (n' + 1))
    · simpa only [ρ] using
        adyy γ γ' part α i7U
          (T.U ⟨0, Nat.succ_pos n'⟩) (T.g1S ⟨0, Nat.succ_pos n'⟩)
          (nuc ⟨0, Nat.succ_pos n'⟩).1
theorem _root_.Path.adyB {x y : X} {n : ℕ}
    (γ : Path x y) (part : bHn n) (T : cNo X n) (hγ : d1f γ part T)
    (γ' : Path x y) (hγ' : d1f γ' part T) :
    Path.Homotopic γ' γ := by
  cases n with
  | zero => exact isEmptyElim part
  | succ n' =>
    let nud : Fin (n' + 1) := ⟨n', Nat.lt_succ_self n'⟩
    obtain ⟨ρ, hρ_V, hρ⟩ := Path.rXK γ part T hγ γ' hγ'
    have adyD : Path.Homotopic ρ (Path.refl y) := by
      apply Path.rX3 ρ (T.U nud) (T.g1S nud)
      exact hρ_V.trans (T.i7O nud)
    have bqZ : Path.Homotopic (γ.trans ρ) γ :=
      Path.Homotopic.kyJ (γ₀ := γ) adyD
    exact hρ.symm.trans bqZ
theorem _root_.Path.adyE
    [Qr X] {x y : X} (p : Path x y)
    (e6P : ekZ (Set.range p)) :
    ∃ (T : Set (Path x y)), IsOpen T ∧ p ∈ T ∧ T ⊆ {p' | Path.Homotopic p' p} := by
  obtain ⟨n, part, nue, rX4⟩ :=
    p.rXL e6P
  refine ⟨nue.toSet part, ?_, ?_, ?_⟩
  ·
    exact nue.isOpen part
  ·
    exact rX4
  ·
    intro p' hp'
    apply Path.adyB p part nue
    · exact rX4
    · exact hp'
theorem _root_.Path.adyF
    [Qr X] {x y : X} (p : Path x y)
    (e6P : ∀ q : Path x y, Path.Homotopic q p →
      ekZ (Set.range q)) :
    IsOpen {p' : Path x y | Path.Homotopic p' p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  obtain ⟨T, adyG, hqT, adyH⟩ :=
    adyE q (e6P q hq)
  rw [_root_.mem_nhds_iff]
  refine ⟨T, fun p' hp' ↦ (adyH hp').trans hq, adyG, hqT⟩
theorem _root_.Path.Homotopic.Quotient.adyI
    [Qr X] {x y : X}
    (e6P : ∀ p : Path x y, ekZ (Set.range p)) :
    DiscreteTopology (Path.Homotopic.Quotient x y) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro a
  induction a using Quotient.inductionOn with
  | h p =>
    rw [Path.Homotopic.Quotient.adx7]
    convert p.adyF
      (fun q _ ↦ e6P q) using 1
    ext p'
    exact Path.Homotopic.Quotient.eq
instance _root_.Path.Homotopic.Quotient.instDiscreteTopology
    [byC X] [Qr X] {x y : X} :
    DiscreteTopology (Path.Homotopic.Quotient x y) :=
  Path.Homotopic.Quotient.adyI
    fun p ↦ ekZ.i7Q (Set.range p)
end
end Poincare.Topology
end
section
open Set Metric Topology
open scoped unitInterval
namespace Poincare.Topology
theorem r5q
    (n : ℕ) {X : Type*} [Qb X] (x : X)
    (hpi : Subsingleton (HomotopyGroup.Pi (n + 1) X x))
    (f : C(I^(Fin (n + 1)), X))
    (h : C(unitInterval × Cube.boundary (Fin (n + 1)), X))
    (h0 : ∀ z : Cube.boundary (Fin (n + 1)), h (0, z) = f z)
    (h1 : ∀ z : Cube.boundary (Fin (n + 1)), h (1, z) = x) :
    ∃ H : f.Homotopy (ContinuousMap.const _ x),
      ∀ (t : unitInterval) (z : Cube.boundary (Fin (n + 1))),
        H (t, z) = h (t, z) := by
  obtain ⟨F, hF0, hFB⟩ := d7O f h h0
  let r : GenLoop (Fin (n + 1)) X x :=
    ⟨⟨fun z => F (1, z), F.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun z hz => (hFB 1 ⟨z, hz⟩).trans (h1 ⟨z, hz⟩)⟩
  let H : f.Homotopy r.val := {
    toContinuousMap := F
    map_zero_left := hF0
    map_one_left := fun _ => rfl
  }
  obtain ⟨L⟩ : GenLoop.Homotopic r (GenLoop.const : GenLoop (Fin (n + 1)) X x) :=
    Quotient.exact (hpi.elim (⟦r⟧ : HomotopyGroup.Pi (n + 1) X x) ⟦GenLoop.const⟧)
  let G : f.Homotopy (ContinuousMap.const _ x) := H.trans L.toHomotopy
  have hclosed : IsClosed (Cube.boundary (Fin (n + 1))) := by
    simp only [Cube.boundary, ofPred_exists, ofPred_or]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply i) continuous_const)
  let : LocallyCompactSpace (Cube.boundary (Fin (n + 1))) := hclosed.locallyCompactSpace
  let gamma : Path (f.restrict (Cube.boundary (Fin (n + 1))))
      (ContinuousMap.const (Cube.boundary (Fin (n + 1))) x) := {
    toContinuousMap := h.curry
    source' := by
      ext z
      exact h0 z
    target' := by
      ext z
      exact h1 z
  }
  have e3p (t : unitInterval) (z : Cube.boundary (Fin (n + 1))) :
      G (t, z) = (gamma.trans (Path.refl _)) t z := by
    change (H.trans L.toHomotopy) (t, z) = (gamma.trans (Path.refl _)) t z
    rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
    split_ifs
    · exact hFB _ z
    · exact (L.eq_fst _ z.property).trans (GenLoop.boundary r z z.property)
  let P := Path.Homotopy.transRefl gamma
  let K : C(unitInterval × (unitInterval × Cube.boundary (Fin (n + 1))), X) :=
    ⟨fun z => P (z.1, z.2.1) z.2.2,
      (P.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).eval (continuous_snd.comp continuous_snd)⟩
  have hK0 (t : unitInterval) (z : Cube.boundary (Fin (n + 1))) :
      K (0, (t, z)) = G (t, z) :=
    (congrArg (fun a : C(Cube.boundary (Fin (n + 1)), X) => a z)
      (P.apply_zero t)).trans (e3p t z).symm
  have hKL (s : unitInterval) (z : Cube.boundary (Fin (n + 1))) :
      K (s, (0, z)) = f z :=
    congrArg (fun a : C(Cube.boundary (Fin (n + 1)), X) => a z) (P.source s)
  have hKR (s : unitInterval) (z : Cube.boundary (Fin (n + 1))) :
      K (s, (1, z)) = (ContinuousMap.const _ x) z :=
    congrArg (fun a : C(Cube.boundary (Fin (n + 1)), X) => a z) (P.target s)
  obtain ⟨H', hH'⟩ := e7a f
    (ContinuousMap.const _ x) G K hK0 hKL hKR
  refine ⟨H', fun t z => (hH' t z).trans ?_⟩
  exact congrArg (fun a : C(Cube.boundary (Fin (n + 1)), X) => a z) (P.apply_one t)
end Poincare.Topology
end
section
namespace Poincare.Topology
theorem kAx (n : Nat)
    (q : C((Fin (n + 1) -> unitInterval), stdSimplex Real (Fin (n + 2))))
    (hq0 : forall t, q t 0 = ∏ k : Fin (n + 1), (1 - (t k : Real)))
    (hqs : forall t (j : Fin (n + 1)), q t j.succ =
      (t j : Real) * ∏ k : Fin (n + 1), if j < k then 1 - (t k : Real) else 1)
    (s : unitInterval) (t : Fin n -> unitInterval) :
    And (q (Fin.cons s t) 0 = (1 - (s : Real)) * ∏ k : Fin n, (1 - (t k : Real)))
      (And (q (Fin.cons s t) 1 = (s : Real) * ∏ k : Fin n, (1 - (t k : Real)))
        (forall (a : unitInterval) (j : Fin n),
          q (Fin.cons s t) j.succ.succ = q (Fin.cons a t) j.succ.succ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hq0, Fin.prod_univ_succ]
    rfl
  · change q (Fin.cons s t) (0 : Fin (n + 1)).succ = _
    rw [hqs, Fin.prod_univ_succ]
    change (s : Real) * ((if (0 : Fin (n + 1)) < 0 then 1 - (s : Real) else 1) *
      ∏ k : Fin n, if 0 < k.succ then 1 - (t k : Real) else 1) = _
    rw [if_neg (lt_irrefl _), one_mul]
    apply congrArg (fun r : Real => (s : Real) * r)
    apply Finset.prod_congr rfl
    intro k _
    exact if_pos k.succ_pos
  · intro a j
    rw [hqs, hqs, Fin.prod_univ_succ, Fin.prod_univ_succ]
    change (t j : Real) * ((if j.succ < 0 then 1 - (s : Real) else 1) *
      ∏ k : Fin n, if j.succ < k.succ then 1 - (t k : Real) else 1) =
      (t j : Real) * ((if j.succ < 0 then 1 - (a : Real) else 1) *
      ∏ k : Fin n, if j.succ < k.succ then 1 - (t k : Real) else 1)
    rw [if_neg (Fin.not_lt_zero _), if_neg (Fin.not_lt_zero _)]
theorem adS8 (n : Nat)
    (q : C((Fin (n + 1) -> unitInterval), stdSimplex Real (Fin (n + 2))))
    (hq0 : forall t, q t 0 = ∏ k : Fin (n + 1), (1 - (t k : Real)))
    (hqs : forall t (j : Fin (n + 1)), q t j.succ =
      (t j : Real) * ∏ k : Fin (n + 1), if j < k then 1 - (t k : Real) else 1)
    (w : C(stdSimplex Real (Fin (n + 2)), stdSimplex Real (Fin (n + 3))))
    (hw0 : forall z, w z 0 = z 0 - min (z 0) (z 1))
    (hw1 : forall z, w z 1 = 2 * min (z 0) (z 1))
    (hw2 : forall z, w z 2 = z 1 - min (z 0) (z 1))
    (hws : forall z (j : Fin n), w z j.succ.succ.succ = z j.succ.succ)
    (s a : unitInterval) (t : Fin n -> unitInterval)
    (ha : (a : Real) = 2 * (s : Real)) :
    w (q (Fin.cons s t)) =
      stdSimplex.map (2 : Fin (n + 3)).succAbove (q (Fin.cons a t)) := by
  obtain ⟨hs0, hs1, htail⟩ := kAx n q hq0 hqs s t
  obtain ⟨ha0, ha1, _⟩ := kAx n q hq0 hqs a t
  let r : Real := ∏ k : Fin n, (1 - (t k : Real))
  have hr : 0 ≤ r := Finset.prod_nonneg (fun k _ => sub_nonneg.mpr (t k).property.2)
  have hs : (s : Real) ≤ 1 - (s : Real) := by
    apply (le_sub_iff_add_le).mpr
    rw [← two_mul, ← ha]
    exact a.property.2
  have hmin : min (q (Fin.cons s t) 0) (q (Fin.cons s t) 1) = (s : Real) * r := by
    rw [hs0, hs1]
    exact min_eq_right (mul_le_mul_of_nonneg_right hs hr)
  have hf0 : stdSimplex.map (2 : Fin (n + 3)).succAbove (q (Fin.cons a t)) 0 =
      q (Fin.cons a t) 0 := diW (n + 1) 2 (q (Fin.cons a t)) 0
  have hf1 : stdSimplex.map (2 : Fin (n + 3)).succAbove (q (Fin.cons a t)) 1 =
      q (Fin.cons a t) 1 := diW (n + 1) 2 (q (Fin.cons a t)) 1
  have i67 (j : Fin n) :
      stdSimplex.map (2 : Fin (n + 3)).succAbove (q (Fin.cons a t)) j.succ.succ.succ =
        q (Fin.cons a t) j.succ.succ := by
    have hi : (2 : Fin (n + 3)).succAbove j.succ.succ = j.succ.succ.succ := by
      rw [← Fin.succ_one_eq_two]
      apply Fin.succAbove_succ_of_lt
      change (0 : Fin (n + 1)).succ < j.succ.succ
      exact Fin.succ_lt_succ_iff.mpr (Fin.succ_pos _)
    have h := diW (n + 1) 2 (q (Fin.cons a t)) j.succ.succ
    rw [hi] at h
    exact h
  apply Subtype.ext
  funext k
  refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun m => Fin.cases ?_ (fun j => ?_) m) l) k
  · change w (q (Fin.cons s t)) 0 =
      stdSimplex.map (2 : Fin (n + 3)).succAbove (q (Fin.cons a t)) 0
    rw [hw0, hmin, hs0, hf0, ha0, ha]
    change (1 - (s : Real)) * r - (s : Real) * r = (1 - 2 * (s : Real)) * r
    ring
  · change w (q (Fin.cons s t)) 1 =
      stdSimplex.map (2 : Fin (n + 3)).succAbove (q (Fin.cons a t)) 1
    rw [hw1, hmin, hf1, ha1, ha]
    exact (mul_assoc _ _ _).symm
  · change w (q (Fin.cons s t)) 2 =
      stdSimplex.map (2 : Fin (n + 3)).succAbove (q (Fin.cons a t)) 2
    rw [hw2, hmin, hs1, ghL]
    exact sub_self _
  · exact (hws _ j).trans ((htail a j).trans (i67 j).symm)
theorem adS9 (n : Nat)
    (q : C((Fin (n + 1) -> unitInterval), stdSimplex Real (Fin (n + 2))))
    (hq0 : forall t, q t 0 = ∏ k : Fin (n + 1), (1 - (t k : Real)))
    (hqs : forall t (j : Fin (n + 1)), q t j.succ =
      (t j : Real) * ∏ k : Fin (n + 1), if j < k then 1 - (t k : Real) else 1)
    (w : C(stdSimplex Real (Fin (n + 2)), stdSimplex Real (Fin (n + 3))))
    (hw0 : forall z, w z 0 = z 0 - min (z 0) (z 1))
    (hw1 : forall z, w z 1 = 2 * min (z 0) (z 1))
    (hw2 : forall z, w z 2 = z 1 - min (z 0) (z 1))
    (hws : forall z (j : Fin n), w z j.succ.succ.succ = z j.succ.succ)
    (s a : unitInterval) (t : Fin n -> unitInterval)
    (ha : (a : Real) = 2 * (s : Real) - 1) :
    w (q (Fin.cons s t)) =
      stdSimplex.map (0 : Fin (n + 3)).succAbove (q (Fin.cons a t)) := by
  obtain ⟨hs0, hs1, htail⟩ := kAx n q hq0 hqs s t
  obtain ⟨ha0, ha1, _⟩ := kAx n q hq0 hqs a t
  let r : Real := ∏ k : Fin n, (1 - (t k : Real))
  have hr : 0 ≤ r := Finset.prod_nonneg (fun k _ => sub_nonneg.mpr (t k).property.2)
  have hs : 1 - (s : Real) ≤ (s : Real) := by
    apply (sub_le_iff_le_add).mpr
    rw [← two_mul]
    apply sub_nonneg.mp
    rw [← ha]
    exact a.property.1
  have hmin : min (q (Fin.cons s t) 0) (q (Fin.cons s t) 1) = (1 - (s : Real)) * r := by
    rw [hs0, hs1]
    exact min_eq_left (mul_le_mul_of_nonneg_right hs hr)
  have hf1 : stdSimplex.map (0 : Fin (n + 3)).succAbove (q (Fin.cons a t)) 1 =
      q (Fin.cons a t) 0 := diW (n + 1) 0 (q (Fin.cons a t)) 0
  have hf2 : stdSimplex.map (0 : Fin (n + 3)).succAbove (q (Fin.cons a t)) 2 =
      q (Fin.cons a t) 1 := diW (n + 1) 0 (q (Fin.cons a t)) 1
  have i67 (j : Fin n) :
      stdSimplex.map (0 : Fin (n + 3)).succAbove (q (Fin.cons a t)) j.succ.succ.succ =
        q (Fin.cons a t) j.succ.succ :=
    diW (n + 1) 0 (q (Fin.cons a t)) j.succ.succ
  apply Subtype.ext
  funext k
  refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun m => Fin.cases ?_ (fun j => ?_) m) l) k
  · change w (q (Fin.cons s t)) 0 =
      stdSimplex.map (0 : Fin (n + 3)).succAbove (q (Fin.cons a t)) 0
    rw [hw0, hmin, hs0, ghL]
    exact sub_self _
  · change w (q (Fin.cons s t)) 1 =
      stdSimplex.map (0 : Fin (n + 3)).succAbove (q (Fin.cons a t)) 1
    rw [hw1, hmin, hf1, ha0, ha]
    change 2 * ((1 - (s : Real)) * r) = (1 - (2 * (s : Real) - 1)) * r
    ring
  · change w (q (Fin.cons s t)) 2 =
      stdSimplex.map (0 : Fin (n + 3)).succAbove (q (Fin.cons a t)) 2
    rw [hw2, hmin, hs1, hf2, ha1, ha]
    change (s : Real) * r - (1 - (s : Real)) * r = (2 * (s : Real) - 1) * r
    ring
  · exact (hws _ j).trans ((htail a j).trans (i67 j).symm)
end Poincare.Topology
end
section
open CategoryTheory Limits
open scoped Simplicial Topology unitInterval
universe w v u
namespace Poincare.Topology
noncomputable def bzB (X : TopCat.{w}) {n : ℕ} {x : X}
    (p : GenLoop (Fin n) X x) : (TopCat.toSSet.obj X) _⦋n⦌ :=
  let coordinates := Classical.choose (cFz n)
  (X.toSSetObjEquiv _).symm (p.val.comp ⟨coordinates, coordinates.continuous⟩)
theorem cFA (X : TopCat.{w}) {n : ℕ} {x : X}
    (p : GenLoop (Fin (n + 1)) X x) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj X).δ i (bzB X p) =
      aPm X n x := by
  refine (X.toSSetObjEquiv _).injective (ContinuousMap.ext (fun z => ?_))
  rw [TopCat.toSSetObjEquiv_δ_apply]
  simp only [bzB, aPm, Equiv.apply_symm_apply,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply]
  apply GenLoop.boundary p
  apply (Classical.choose_spec (cFz (n + 1)) _).mp
  refine ⟨i, ?_⟩
  change FunOnFinite.linearMap ℝ ℝ i.succAbove (z : Fin (n + 1) → ℝ) i = 0
  simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
theorem fAs (X : TopCat.{w}) (n : ℕ) (x : X) :
    bzB X (GenLoop.const : GenLoop (Fin n) X x) =
      aPm X n x := by
  exact (X.toSSetObjEquiv _).injective (ContinuousMap.ext (fun _ => rfl))
theorem g2O {X Y : TopCat.{w}} (f : X ⟶ Y)
    {n : ℕ} {x : X} (p : GenLoop (Fin n) X x) :
    (TopCat.toSSet.map f).app _ (bzB X p) =
      bzB Y (a2q f.hom rfl p) := by
  exact (Y.toSSetObjEquiv _).injective (ContinuousMap.ext (fun _ => rfl))
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [CategoryWithHomology C]
noncomputable def b34 (R : C) (X : TopCat.{w})
    {n : ℕ} {x : X} (p : GenLoop (Fin (n + 1)) X x) :
    R ⟶ (TopCat.toSSet.obj X).homology R (n + 1) :=
  bRy R X (bzB X p) x
    (cFA X p)
theorem g2P (R : C) (X : TopCat.{w})
    {n : ℕ} {x : X} {p q : GenLoop (Fin (n + 1)) X x}
    (H : GenLoop.Homotopic p q) :
    b34 R X p = b34 R X q := by
  obtain ⟨H⟩ := H
  let e := Classical.choose (cFz (n + 1))
  let eC : C(stdSimplex ℝ (Fin (n + 2)), I^(Fin (n + 1))) := ⟨e, e.continuous⟩
  have hp : p.val.comp eC =
      X.toSSetObjEquiv _ (bzB X p) := by
    simp only [bzB, Equiv.apply_symm_apply, eC, e]
  have hq : q.val.comp eC =
      X.toSSetObjEquiv _ (bzB X q) := by
    simp only [bzB, Equiv.apply_symm_apply, eC, e]
  apply g2Q R X _ _ x
    (cFA X p) (cFA X q)
    ((H.toHomotopy.compContinuousMap eC).cast hp hq)
  intro i time z
  have hb : e (stdSimplex.map i.succAbove z) ∈ Cube.boundary (Fin (n + 1)) := by
    apply (Classical.choose_spec (cFz (n + 1)) _).mp
    refine ⟨i, ?_⟩
    change FunOnFinite.linearMap ℝ ℝ i.succAbove (z : Fin (n + 1) → ℝ) i = 0
    simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
  change H (time, e (stdSimplex.map i.succAbove z)) = x
  exact (H.eq_fst time hb).trans (GenLoop.boundary p _ hb)
noncomputable def bX4 (R : C) (X : TopCat.{w})
    (n : ℕ) (x : X) :
    HomotopyGroup.Pi (n + 1) X x →
      (R ⟶ (TopCat.toSSet.obj X).homology R (n + 1)) :=
  _root_.Quotient.lift (b34 R X)
    (fun _ _ h => g2P R X h)
theorem fAt (R : C) (X : TopCat.{w})
    {n : ℕ} {x : X} (p : GenLoop (Fin (n + 1)) X x) :
    bX4 R X n x ⟦p⟧ =
      b34 R X p := rfl
theorem g2R (R : C) (X : TopCat.{w})
    (n : ℕ) (x : X) :
    bX4 R X n x 1 = 0 := by
  rw [HomotopyGroup.one_def, fAt]
  exact (show bRy R X (bzB X GenLoop.const) x
    (cFA X GenLoop.const) = 0 by
      simp only [fAs, ghM])
theorem f0t (R : C)
    {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) (x : X)
    (a : HomotopyGroup.Pi (n + 1) X x) :
    bX4 R X n x a ≫
      SSet.homologyMap (TopCat.toSSet.map f) R (n + 1) =
        bX4 R Y n (f x)
          (beL (Fin (n + 1)) f.hom rfl a) := by
  refine Quotient.inductionOn a (fun p => ?_)
  simp only [g2K, fAt]
  unfold b34
  simpa only [g2O] using
    g2S R f (bzB X p) x
      (cFA X p)
end Poincare.Topology
end
section
open scoped Manifold ContDiff Bundle Topology unitInterval
universe u
namespace PoincareMT.LoopSpace
variable {M : Type u} [Qb M]
  [Qi lQ M] [Qn (𝓡 3) ∞ M]
theorem adRA (x : M)
    (hpi : Subsingleton (HomotopyGroup.Pi 2 M x))
    (p : GenLoop (Fin 2) M x) :
    GenLoop.Homotopic (Poincare.Topology.a2q eIK rfl p)
      (GenLoop.const : GenLoop (Fin 2) (yW (M := M)) (aky x)) := by
  have hp : GenLoop.Homotopic p (GenLoop.const : GenLoop (Fin 2) M x) :=
    Quotient.exact (hpi.elim (⟦p⟧ : HomotopyGroup.Pi 2 M x) ⟦GenLoop.const⟧)
  exact Poincare.Topology.e66 eIK rfl hp
theorem adRB (x : M)
    (hpi : Subsingleton (HomotopyGroup.Pi 2 M x)) (z : q9)
    (r : GenLoop (Fin 2) (yW (M := M)) (aky x))
    (H : r.val.HomotopicRel
      (eIK.comp ((e9D z).comp r.val)) (Cube.boundary (Fin 2))) :
    Quotient.mk' r =
      (1 : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)) := by
  let p : GenLoop (Fin 2) M x := Poincare.Topology.a2q (e9D z) rfl r
  apply Quotient.sound
  exact H.trans (adRA x hpi p)
theorem sFM
    (source : beX (M := M))
    (hpi : Subsingleton (HomotopyGroup.Pi 2 M source.basepoint)) (z : q9)
    (H : C(I × abk, yW (M := M)))
    (h0 : ∀ c, H (0, c) = source.family c)
    (h1 : ∀ c, H (1, c) = aky (source.family c z))
    (nT : ∀ t c, source.family c = aky source.basepoint →
      H (t, c) = aky source.basepoint) :
    source.cYb = 1 := by
  let cert := source.bCG
  let r : GenLoop (Fin 2) (yW (M := M))
      (aky source.basepoint) :=
    ⟨cert.daX, cert.d7K⟩
  rw [cert.class_eq]
  apply adRB source.basepoint hpi z r
  refine ⟨{
    toFun := fun p => H (p.1, cert.b5U p.2)
    continuous_toFun := H.continuous.comp
      (continuous_fst.prodMk (cert.b5U.continuous.comp continuous_snd))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro y
    exact (h0 _).trans (cert.esE y).symm
  · intro y
    change H (1, cert.b5U y) = aky (cert.daX y z)
    rw [h1, cert.esE]
  · intro t y hy
    change H (t, cert.b5U y) = cert.daX y
    rw [cert.d7K y hy]
    apply nT
    exact (cert.esE y).symm.trans (cert.d7K y hy)
end PoincareMT.LoopSpace
end
section
open Set Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace
universe u
namespace PoincareMT.LoopSpace
theorem fEm : IsOpen b84 :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
theorem g9q (z : q9) : z.val ∈ b84 := by
  change 1 / 2 < ‖z.val‖ ∧ ‖z.val‖ < 2
  rw [z.property]
  norm_num
theorem jih : Qj bdp := by
  change Qj (fun z : q9 => WithLp.toLp 2 ![-z.val 1, z.val 0])
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).neg
  · exact (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
theorem kMr (z : q9) :
    ⟪z.val, bdp z⟫ = 0 := by
  simp [bdp, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
theorem adRW (z : q9) :
    mfderiv (𝓡 2) (𝓡 2) aCW z.val (bdp z) =
      bdp z := by
  simpa +instances only [mfderiv_eq_fderiv] using!
    kMs z.property (kMr z)
variable {M : Type u} [Qb M]
  [Qi lQ M]
theorem dxP {F : aW → M}
    (hF : Qg (𝓡 2) (𝓡 3) 1 F b84) (z : q9) :
    Qw (𝓡 2) (𝓡 3) 1 F z.val :=
  (hF _ (g9q z)).contMDiffAt
    (fEm.mem_nhds (g9q z))
theorem adRX {F : aW → M}
    (hF : Qg (𝓡 2) (𝓡 3) 1 F b84) :
    Qj (fun z : q9 => F z.val) :=
  continuous_iff_continuousAt.mpr fun z =>
    (dxP hF z).continuousAt.comp continuous_subtype_val.continuousAt
variable [Qn (𝓡 3) ∞ M]
theorem adRY {F : aW → M}
    (hF : Qg (𝓡 2) (𝓡 3) 1 F b84) :
    Qj (fun z : q9 =>
      (⟨F z.val, mfderiv (𝓡 2) (𝓡 3) F z.val (bdp z)⟩ :
        TangentBundle (𝓡 3) M)) := by
  have adi : Qj (fun z : q9 =>
      (⟨z.val, bdp z⟩ : TangentBundle (𝓡 2) aW)) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.comp
      (continuous_subtype_val.prodMk jih)
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (c7z
    (dxP hF z)).comp adi.continuousAt
noncomputable def eIL (F : aW → M)
    (hF : Qg (𝓡 2) (𝓡 3) 1 F b84) :
    yW (M := M) where
  toFun z := F z.val
  extension := F
  boundary _ := rfl
  regularity := hF
  continuous := adRX hF
  nyf := adRY hF
theorem gl7 (γ : yW (M := M))
    {z : aW} (hz : z ≠ 0) :
    Qw (𝓡 2) (𝓡 3) 1 (γ.extension ∘ aCW) z := by
  have hnorm := dj2 hz
  have hrad : Qw (𝓡 2) (𝓡 2) 1 aCW z :=
    (faC hz).contMDiffAt.of_le (by simp)
  exact (dxP γ.regularity ⟨aCW z, hnorm⟩).comp z hrad
theorem eIM (γ : yW (M := M)) :
    Qg (𝓡 2) (𝓡 3) 1
      (γ.extension ∘ aCW) b84 := by
  intro z hz
  have hz0 : z ≠ 0 := by
    intro h
    have hpos := hz.1
    norm_num [h] at hpos
  exact (gl7 γ hz0).contMDiffWithinAt
theorem gnc (γ : yW (M := M)) (z : q9) :
    mfderiv (𝓡 2) (𝓡 3) (γ.extension ∘ aCW) z.val
        (bdp z) =
      mfderiv (𝓡 2) (𝓡 3) γ.extension z.val (bdp z) := by
  have hz0 : z.val ≠ 0 := by
    intro h
    simpa [h] using z.property
  have hrad : MDifferentiableAt (𝓡 2) (𝓡 2) aCW z.val :=
    (faC hz0).contMDiffAt.mdifferentiableAt (by simp)
  have hF : MDifferentiableAt (𝓡 2) (𝓡 3) γ.extension
      (aCW z.val) := by
    rw [cYc z.property]
    exact (dxP γ.regularity z).mdifferentiableAt one_ne_zero
  erw [mfderiv_comp_apply _ hF hrad, adRW,
    cYc z.property]
end PoincareMT.LoopSpace
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.LoopSpace
theorem eHW
    {E H M : Type*} [Qd E] [Qk ℝ E]
    [FiniteDimensional ℝ E] [Qb H] (I : ModelWithCorners ℝ E H)
    [Qb M] [Qi H M] [T2Space M]
    [I.Boundaryless] [Qn I ∞ M]
    (hcompact : Ql (univ : Set M)) (k : ℕ) :
    ∃ (C : ℝ × (M × M) → M) (U : Set (M × M)),
      IsOpen U ∧ diagonal M ⊆ U ∧
      (∀ p q, C (0, p, q) = q) ∧
      (∀ v ∈ U, C (1, v) = v.1) ∧
      (∀ t p, C (t, p, p) = p) ∧
      ∀ v ∈ Icc (0 : ℝ) 1 ×ˢ U,
        Qw (𝓘(ℝ, ℝ).prod (I.prod I)) I (k : ℕ∞ω) C v := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  obtain ⟨L, hcover⟩ := adRU I hcompact
  let C := dLb I L
  let V : Set (ℝ × (M × M)) :=
    {v | Qw (𝓘(ℝ, ℝ).prod (I.prod I)) I (k : ℕ∞ω) C v}
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    exact (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hv
  have hIV : Icc (0 : ℝ) 1 ×ˢ diagonal M ⊆ V := by
    rintro ⟨t, p, q⟩ hv
    have hpq : p = q := hv.2
    subst q
    exact (r5u I L t p).of_le (mod_cast le_top)
  obtain ⟨T, U, -, hU, hT, hdiag, hTU⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_diagonal hV hIV
  let W : Set (M × M) := interior {v | C (1, v) = v.1}
  have hW : diagonal M ⊆ W := by
    rintro ⟨p, q⟩ hpq
    have hpq' : p = q := hpq
    subst q
    exact mem_interior_iff_mem_nhds.mpr
      (adRV I L p (hcover p))
  refine ⟨C, U ∩ W, hU.inter isOpen_interior, subset_inter hdiag hW,
    adRT I L, ?_, nyg I L, ?_⟩
  · intro v hv
    have hv' : v ∈ {v | C (1, v) = v.1} := interior_subset hv.2
    exact hv'
  · intro v hv
    exact hTU ⟨hT hv.1, hv.2.1⟩
end PoincareMT.LoopSpace
end
section
open CategoryTheory Simplicial
open scoped Topology
universe u
namespace Poincare.Topology
theorem adTs (n : Nat) (i : Fin (n + 1))
    (z : stdSimplex Real (Fin (n + 1))) (hz : z i = 0) :
    stdSimplex.map i.castSucc.succAbove z = stdSimplex.map i.succ.succAbove z := by
  cases n with
  | zero =>
    have hs := z.property.2
    rw [Fin.sum_univ_one, ← Fin.eq_zero i] at hs
    exact False.elim (zero_ne_one (hz.symm.trans hs))
  | succ n =>
    obtain ⟨t, rfl⟩ := (g2N n i z).mpr hz
    have h := r5G n i.castSucc i.succ
      (Fin.castSucc_lt_succ_iff.mpr le_rfl) t
    rw [Fin.pred_succ, Fin.castPred_castSucc] at h
    exact h
theorem adTt
    {X : Type u} [Qb X] (n : Nat) (i : Fin (n + 1))
    (F : C(stdSimplex Real (Fin (n + 2)), X)) (x : X)
    (hF : forall (j : Fin (n + 2)), Ne j i.castSucc -> Ne j i.succ ->
      forall z : stdSimplex Real (Fin (n + 1)), F (stdSimplex.map j.succAbove z) = x) :
    ContinuousMap.HomotopicRel
      (F.comp (ContinuousMap.mk (stdSimplex.map i.castSucc.succAbove)
        (stdSimplex.continuous_map _)))
      (F.comp (ContinuousMap.mk (stdSimplex.map i.succ.succAbove)
        (stdSimplex.continuous_map _)))
      (Set.ofPred (fun z : stdSimplex Real (Fin (n + 1)) =>
        Exists fun k : Fin (n + 1) => z k = 0)) := by
  let a : C(stdSimplex Real (Fin (n + 1)), stdSimplex Real (Fin (n + 2))) :=
    ⟨stdSimplex.map i.castSucc.succAbove, stdSimplex.continuous_map _⟩
  let b : C(stdSimplex Real (Fin (n + 1)), stdSimplex Real (Fin (n + 2))) :=
    ⟨stdSimplex.map i.succ.succAbove, stdSimplex.continuous_map _⟩
  let A : C(stdSimplex Real (Fin (n + 1)), Fin (n + 2) → Real) :=
    ⟨fun z => (a z).val, continuous_subtype_val.comp a.continuous⟩
  let B : C(stdSimplex Real (Fin (n + 1)), Fin (n + 2) → Real) :=
    ⟨fun z => (b z).val, continuous_subtype_val.comp b.continuous⟩
  let H := ContinuousMap.Homotopy.affine A B
  have hm (p : unitInterval × stdSimplex Real (Fin (n + 1))) :
      H p ∈ stdSimplex Real (Fin (n + 2)) :=
    (convex_stdSimplex Real _).lineMap_mem (a p.2).property (b p.2).property p.1.property
  have hzero (j : Fin (n + 2)) (hj0 : j ≠ i.castSucc) (hj1 : j ≠ i.succ)
      (q : stdSimplex Real (Fin (n + 2))) (hq : q j = 0) : F q = x := by
    obtain ⟨z, rfl⟩ := (g2N n j q).mpr hq
    exact hF j hj0 hj1 z
  refine ⟨{ toFun := fun p => F ⟨H p, hm p⟩
            continuous_toFun := F.continuous.comp (H.continuous.subtype_mk hm)
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro z
    apply congrArg F
    exact Subtype.ext (H.apply_zero z)
  · intro z
    apply congrArg F
    exact Subtype.ext (H.apply_one z)
  · intro t z hz
    obtain ⟨k, hk⟩ := hz
    change F ⟨H (t, z), hm (t, z)⟩ = F (a z)
    by_cases hki : k = i
    · subst k
      have hab : a z = b z := adTs n i z hk
      apply congrArg F
      apply Subtype.ext
      change AffineMap.lineMap (a z).val (b z).val (t : Real) = (a z).val
      rw [← hab, AffineMap.lineMap_same_apply]
    · have hj : i.castSucc.succAbove k = i.succ.succAbove k := by
        rcases lt_or_gt_of_ne hki with hki | hik
        · rw [Fin.succAbove_castSucc_of_lt _ _ hki,
            Fin.succAbove_succ_of_le _ _ hki.le]
        · rw [Fin.succAbove_castSucc_of_le _ _ hik.le,
            Fin.succAbove_succ_of_lt _ _ hik]
      have hj0 : i.castSucc.succAbove k ≠ i.castSucc := Fin.succAbove_ne _ _
      have hj1 : i.castSucc.succAbove k ≠ i.succ := by
        rw [hj]
        exact Fin.succAbove_ne _ _
      have ha : a z (i.castSucc.succAbove k) = 0 :=
        (diW n i.castSucc z k).trans hk
      have hb : b z (i.castSucc.succAbove k) = 0 := by
        rw [hj]
        exact (diW n i.succ z k).trans hk
      have ht : H (t, z) (i.castSucc.succAbove k) = 0 := by
        change AffineMap.lineMap (a z).val (b z).val (t : Real) _ = 0
        rw [AffineMap.lineMap_apply_module]
        change (1 - (t : Real)) * a z _ + (t : Real) * b z _ = 0
        rw [ha, hb, mul_zero, mul_zero, add_zero]
      exact (hzero _ hj0 hj1 ⟨H (t, z), hm (t, z)⟩ ht).trans
        (hzero _ hj0 hj1 (a z) ha).symm
theorem i82 (X : TopCat.{u}) (n : Nat)
    (x : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk 0)))
    (z : stdSimplex Real (Fin (n + 1))) :
    X.toSSetObjEquiv _ (SSet.yonedaEquiv
      (SSet.const (X := SSet.stdSimplex.{u}.obj (SimplexCategory.mk n)) x)) z =
      TopCat.toSSetObj₀Equiv x := by
  change X.toSSetObjEquiv _
    ((TopCat.toSSet.obj X).map ((SimplexCategory.mk n).const _ 0).op x) z = _
  rw [TopCat.toSSetObjEquiv_naturality_apply]
  change X.toSSetObjEquiv _ x _ = X.toSSetObjEquiv _ x default
  exact congrArg (X.toSSetObjEquiv _ x) (Subsingleton.elim _ _)
theorem adSG (X : TopCat.{u}) (n : Nat)
    (x : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk 0)))
    (f g : (TopCat.toSSet.obj X).PtSimplex n x) (i : Fin (n + 1))
    (r : SSet.PtSimplex.RelStruct f g i) :
    ContinuousMap.HomotopicRel
      (X.toSSetObjEquiv _ (SSet.yonedaEquiv f.map))
      (X.toSSetObjEquiv _ (SSet.yonedaEquiv g.map))
      (Set.ofPred (fun z : stdSimplex Real (Fin (n + 1)) =>
        Exists fun k : Fin (n + 1) => z k = 0)) := by
  let F := X.toSSetObjEquiv _ (SSet.yonedaEquiv r.map)
  have hF (j : Fin (n + 2)) (hj0 : j ≠ i.castSucc) (hj1 : j ≠ i.succ)
      (z : stdSimplex Real (Fin (n + 1))) :
      F (stdSimplex.map j.succAbove z) = TopCat.toSSetObj₀Equiv x := by
    have hr : SSet.stdSimplex.δ j ≫ r.map = SSet.const x := by
      by_cases hj : j < i.castSucc
      · exact r.δ_map_of_lt j hj
      · have hij : i.castSucc < j := lt_of_le_of_ne (le_of_not_gt hj) hj0.symm
        have hsj : i.succ ≤ j := Fin.castSucc_lt_iff_succ_le.mp hij
        exact r.δ_map_of_gt j (lt_of_le_of_ne hsj hj1.symm)
    have h := congrArg (fun q : (Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj X =>
      X.toSSetObjEquiv _ (SSet.yonedaEquiv q) z) hr
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, TopCat.toSSetObjEquiv_δ_apply,
      i82] at h
    exact h
  obtain ⟨H⟩ := adTt n i F
    (TopCat.toSSetObj₀Equiv x) hF
  refine ⟨H.cast ?_ ?_⟩
  · ext z
    have h := congrArg (fun q : (Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj X =>
      X.toSSetObjEquiv _ (SSet.yonedaEquiv q) z) r.δ_castSucc_map
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, TopCat.toSSetObjEquiv_δ_apply] at h
    exact h
  · ext z
    have h := congrArg (fun q : (Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj X =>
      X.toSSetObjEquiv _ (SSet.yonedaEquiv q) z) r.δ_succ_map
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, TopCat.toSSetObjEquiv_δ_apply] at h
    exact h
end Poincare.Topology
end
section
namespace PoincareMT.M65
noncomputable def h5f : ContinuousMap abk unitInterval where
  toFun z := ⟨(z.1 0 + 1) / 2, by
    have h := PiLp.norm_apply_le z.1 0
    rw [z.2, Real.norm_eq_abs] at h
    obtain ⟨hl, hu⟩ := abs_le.mp h
    constructor <;> linarith⟩
  continuous_toFun := by fun_prop
noncomputable def k3i : ContinuousMap unitInterval abk where
  toFun u := ⟨!₂[2 * (u : ℝ) - 1, Real.sqrt (1 - (2 * (u : ℝ) - 1) ^ 2), 0], by
    have hnonneg : 0 ≤ 1 - (2 * (u : ℝ) - 1) ^ 2 := by
      nlinarith [u.2.1, u.2.2]
    have yT := Real.sq_sqrt hnonneg
    have hnorm := EuclideanSpace.real_norm_sq_eq
      !₂[2 * (u : ℝ) - 1, Real.sqrt (1 - (2 * (u : ℝ) - 1) ^ 2), 0]
    rw [Fin.sum_univ_three] at hnorm
    change ‖(!₂[2 * (u : ℝ) - 1, Real.sqrt (1 - (2 * (u : ℝ) - 1) ^ 2), 0] :
      lQ)‖ ^ 2 = (2 * (u : ℝ) - 1) ^ 2 +
        Real.sqrt (1 - (2 * (u : ℝ) - 1) ^ 2) ^ 2 + 0 ^ 2 at hnorm
    rw [yT] at hnorm
    nlinarith [norm_nonneg
      (!₂[2 * (u : ℝ) - 1, Real.sqrt (1 - (2 * (u : ℝ) - 1) ^ 2), 0] : lQ)]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop
@[simp] theorem tWd (u : unitInterval) :
    h5f (k3i u) = u := by
  apply Subtype.ext
  change ((2 * (u : ℝ) - 1) + 1) / 2 = u
  ring
end PoincareMT.M65
end
section
noncomputable section
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => PoincareMT.aZ
local notation "SphereModel" => ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)
private instance : Fact (Module.finrank ℝ E3 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
def cDy (f : ℝ → S2 → S2) (x : E3) : E3 :=
  if h : x = 0 then 0 else
    ‖x‖ • (f ‖x‖ ⟨‖x‖⁻¹ • x, by
      simp [norm_smul, norm_ne_zero_iff.mpr h]⟩ : E3)
@[simp] theorem afwk (f : ℝ → S2 → S2) :
    cDy f 0 = 0 := by
  simp [cDy]
@[simp] theorem z17 (f : ℝ → S2 → S2) (x : E3) :
    ‖cDy f x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [cDy, hx, norm_smul]
theorem qCa (f : ℝ → S2 → S2) (p : S2) {r : ℝ}
    (hr : 0 < r) :
    cDy f (r • (p : E3)) = r • (f r p : E3) := by
  have hn : ‖r • (p : E3)‖ = r := by
    simp [norm_smul, abs_of_pos hr]
  have hne : r • (p : E3) ≠ 0 :=
    smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere p)
  simp only [cDy, dif_neg hne, hn]
  congr 2
  apply Subtype.ext
  simp [smul_smul, hr.ne']
theorem qCb (f g : ℝ → S2 → S2)
    (hgf : ∀ r, Function.LeftInverse (g r) (f r)) :
    Function.LeftInverse (cDy g) (cDy f) := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · let p : S2 := ⟨‖x‖⁻¹ • x, by simp [norm_smul, norm_ne_zero_iff.mpr hx]⟩
    have hfx : cDy f x = ‖x‖ • (f ‖x‖ p : E3) := by
      simp [cDy, hx, p]
    rw [hfx, qCa g _ (norm_pos_iff.mpr hx), hgf]
    simp [p, smul_smul, norm_ne_zero_iff.mpr hx]
theorem z18 (f : ℝ → S2 → S2)
    (A : E3 ≃ₗᵢ[ℝ] E3) {x : E3}
    (hf : ∀ p : S2, (f ‖x‖ p : E3) = A p) :
    cDy f x = A x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [cDy, dif_neg hx, hf, map_smul]
    simp [smul_smul, norm_ne_zero_iff.mpr hx]
theorem z19 (f : ℝ → S2 → S2)
    (hf : Qf SphereModel (𝓡 2) ∞ (fun z : ℝ × S2 => f z.1 z.2))
    {x : E3} (hx : x ≠ 0) :
    Qw (𝓡 3) (𝓡 3) ∞ (cDy f) x := by
  let U : Opens E3 := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let p : U → S2 := fun y =>
    ⟨‖(y : E3)‖⁻¹ • (y : E3), by
      simp [norm_smul, norm_ne_zero_iff.mpr y.property]⟩
  have hv : Qf (𝓡 3) (𝓡 3) ∞ (fun y : U => (y : E3)) :=
    contMDiff_subtype_val
  have hn : Qf (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y : U => ‖(y : E3)‖) := by
    intro y
    exact (contDiffAt_norm ℝ y.property).contMDiffAt.comp y hv.contMDiffAt
  have hp : Qf (𝓡 3) (𝓡 2) ∞ p :=
    (hn.inv₀ (fun y => norm_ne_zero_iff.mpr y.property)).smul hv |>.codRestrict_sphere _
  have h : Qf (𝓡 3) (𝓡 3) ∞ (fun y : U => cDy f y) := by
    have heq : (fun y : U => cDy f y) =
        (fun y : U => ‖(y : E3)‖ • (f ‖(y : E3)‖ (p y) : E3)) := by
      funext y
      exact dif_neg y.property
    rw [heq]
    exact hn.smul (contMDiff_coe_sphere.comp (hf.comp (hn.prodMk hp)))
  exact (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))).mp h.contMDiffAt
theorem qCc (f : ℝ → S2 → S2)
    (hf : Qf SphereModel (𝓡 2) ∞ (fun z : ℝ × S2 => f z.1 z.2))
    (A : E3 ≃ₗᵢ[ℝ] E3) {a : ℝ} (ha : 0 < a)
    (hA : ∀ r < a, ∀ p : S2, (f r p : E3) = A p) :
    Qf (𝓡 3) (𝓡 3) ∞ (cDy f) := by
  intro x
  by_cases hx : x = 0
  · subst x
    apply A.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : E3) ha] with y hy
    exact z18 f A (hA ‖y‖ (by simpa using hy))
  · exact z19 f hf hx
def z2a
    (f : ℝ → Qh (𝓡 2) (𝓡 2) S2 S2 ∞)
    (hf : Qf SphereModel (𝓡 2) ∞ (fun z : ℝ × S2 => f z.1 z.2))
    (hi : Qf SphereModel (𝓡 2) ∞ (fun z : ℝ × S2 => (f z.1).symm z.2))
    (A : E3 ≃ₗᵢ[ℝ] E3) {a : ℝ} (ha : 0 < a)
    (hA : ∀ r < a, ∀ p : S2, (f r p : E3) = A p) :
    Qh (𝓡 3) (𝓡 3) E3 E3 ∞ where
  toFun := cDy (fun r => f r)
  invFun := cDy (fun r => (f r).symm)
  left_inv := qCb _ _ (fun r => (f r).left_inv)
  right_inv := qCb _ _ (fun r => (f r).right_inv)
  contMDiff_toFun := qCc _ hf A ha hA
  contMDiff_invFun := qCc (fun r => (f r).symm) hi A.symm ha (by
    intro r hr p
    apply A.injective
    rw [A.apply_symm_apply, ← hA r hr ((f r).symm p)]
    simp)
theorem z2b (e : E3 ≃ E3)
    (he : ∀ x, ‖e x‖ = ‖x‖) (r : ℝ) :
    e '' Metric.closedBall 0 r = Metric.closedBall 0 r := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, he] using hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have hnorm : ‖e.symm y‖ = ‖y‖ := by simpa using (he (e.symm y)).symm
    simpa only [Metric.mem_closedBall, dist_zero_right, hnorm] using hy
theorem qtB
    (d : Qh (𝓡 2) (𝓡 2) S2 S2 ∞)
    (A : E3 ≃ₗᵢ[ℝ] E3)
    (f : ℝ → Qh (𝓡 2) (𝓡 2) S2 S2 ∞)
    (hf : Qf SphereModel (𝓡 2) ∞ (fun z : ℝ × S2 => f z.1 z.2))
    (hzero : ∀ p : S2, (f 0 p : E3) = A p)
    (hone : ∀ p : S2, f 1 p = d p) :
    ∃ F : Qh (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' Metric.closedBall 0 1 = Metric.closedBall 0 1 ∧
      ∀ (p : S2) (r : ℝ), 1 / 2 < r → F (r • (p : E3)) = r • (d p : E3) := by
  let τ : ℝ → ℝ := fun r => Real.smoothTransition (4 * r - 1)
  let g : ℝ → Qh (𝓡 2) (𝓡 2) S2 S2 ∞ := fun r => f (τ r)
  have hτ : Qf 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ τ :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff
  have hg : Qf SphereModel (𝓡 2) ∞ (fun z : ℝ × S2 => g z.1 z.2) :=
    hf.comp ((hτ.comp contMDiff_fst).prodMk contMDiff_snd)
  have hgi : Qf SphereModel (𝓡 2) ∞ (fun z : ℝ × S2 => (g z.1).symm z.2) :=
    eYp g hg
  have hA : ∀ r < (1 / 4 : ℝ), ∀ p : S2, (g r p : E3) = A p := by
    intro r hr p
    have ht : τ r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simpa only [g, ht] using hzero p
  let F := z2a g hg hgi A (by norm_num : (0 : ℝ) < 1 / 4) hA
  refine ⟨F, z2b F.toEquiv (z17 _) 1, ?_⟩
  intro p r hr
  change cDy (fun r => g r) (r • (p : E3)) = _
  rw [qCa _ p (by linarith)]
  have ht : τ r = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp only [g, ht, hone]
end Poincare.Manifold
end
end
section
noncomputable section
open Set TopologicalSpace Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.dfy
local notation "E3" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qi E3 M]
private def iJW {U W : Opens M}
    (D : Qh (𝓡 3) (𝓡 3) U W ∞) (x : M) : M := by
  classical
  exact if hx : x ∈ U then (D ⟨x, hx⟩ : M) else x
private theorem f4w {U W : Opens M}
    (D : Qh (𝓡 3) (𝓡 3) U W ∞) (x : U) :
    iJW D x = (D x : M) := by
  classical
  exact dif_pos x.property
private theorem qB1 {U W : Opens M}
    (D : Qh (𝓡 3) (𝓡 3) U W ∞) :
    IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (iJW D) (U : Set M) := by
  intro x
  let y : U := ⟨x, x.property⟩
  have hcomp : Qv (𝓡 3) (𝓡 3) ∞
      (fun z : U => (D z : M)) y :=
    (D.isLocalDiffeomorph y).comp (𝓡 3) M
      (Poincare.auM (𝓡 3) W (D y))
  have hlocal : Qv (𝓡 3) (𝓡 3) ∞
      ((iJW D) ∘ (Subtype.val : U → M)) y :=
    hcomp.congr_of_eventuallyEq (Eventually.of_forall (f4w D))
  exact (Poincare.auM (𝓡 3) U y).of_comp hlocal
private def j9b (U W : Opens M)
    (D : Qh (𝓡 3) (𝓡 3) U W ∞) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) M M ∞ where
  toFun := iJW D
  invFun := iJW D.symm
  source := U
  target := W
  map_source' := by
    intro x hx
    rw [f4w D (⟨x, hx⟩ : U)]
    exact (D ⟨x, hx⟩).property
  map_target' := by
    intro x hx
    rw [f4w D.symm (⟨x, hx⟩ : W)]
    exact (D.symm ⟨x, hx⟩).property
  left_inv' := by
    intro x hx
    rw [f4w D (⟨x, hx⟩ : U), f4w D.symm (D ⟨x, hx⟩),
      D.symm_apply_apply]
  right_inv' := by
    intro x hx
    rw [f4w D.symm (⟨x, hx⟩ : W), f4w D (D.symm ⟨x, hx⟩),
      D.apply_symm_apply]
  open_source := U.isOpen
  open_target := W.isOpen
  contMDiffOn_toFun := (qB1 D).contMDiffOn
  contMDiffOn_invFun := (qB1 D.symm).contMDiffOn
theorem z1R
    (U W : Opens M) (D : Qh (𝓡 3) (𝓡 3) U W ∞)
    (e : Qe M E3) (hes : e.source = (U : Set M))
    (het : e.target = univ)
    (he : Qg (𝓡 3) (𝓡 3) ∞ e e.source)
    (hei : Qg (𝓡 3) (𝓡 3) ∞ e.symm e.target) :
    ∃ f : Qe M E3,
      f.source = (W : Set M) ∧ f.target = univ ∧
      Qg (𝓡 3) (𝓡 3) ∞ f f.source ∧
      Qg (𝓡 3) (𝓡 3) ∞ f.symm f.target := by
  let d := (j9b U W D).toOpenPartialHomeomorph
  let f := d.symm.trans e
  have hfs : f.source = (W : Set M) := by
    apply inter_eq_left.mpr
    intro x hx
    exact hes.symm.subset (d.map_target hx)
  have hft : f.target = univ := by
    change e.target ∩ e.symm ⁻¹' d.source = univ
    have hsub : e.target ⊆ e.symm ⁻¹' d.source := by
      intro x hx
      exact hes.subset (e.map_target hx)
    rw [inter_eq_left.mpr hsub, het]
  exact ⟨f, hfs, hft,
    he.comp ((j9b U W D).symm.contMDiffOn.mono inter_subset_left)
      inter_subset_right,
    (j9b U W D).contMDiffOn.comp
      (hei.mono inter_subset_left) inter_subset_right⟩
def z1S
    (U W : Opens M) (D : Qh (𝓡 3) (𝓡 3) U W ∞)
    {p : akp} (S : ata M p (U : Set M)) :
    ata M p (W : Set M) := by
  let d := j9b U W D
  have hsource (x : vG) (hx : Quotient.mk' x ≠ p) : S.cover x ∈ d.source :=
    S.image_eq.subset (mem_image_of_mem S.cover hx)
  refine {
    cover := d ∘ S.cover
    image_eq := ?_
    fibers := ?_
    aHq := fun x =>
      (S.aHq x).comp (𝓡 3) M
        (d.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (hsource x x.property)) }
  · rw [image_comp, S.image_eq]
    exact d.toPartialEquiv.image_source_eq_target
  · intro x y hx hy
    change d (S.cover x) = d (S.cover y) ↔ _
    constructor
    · intro h
      exact (S.fibers x y hx hy).mp (d.toPartialEquiv.injOn (hsource x hx) (hsource y hy) h)
    · intro h
      exact congrArg d ((S.fibers x y hx hy).mpr h)
end PoincareMT.dfy
end
end
section
open Set
open scoped Manifold ContDiff
namespace Poincare
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem z1d
    {Y : Type*} [Qb Y]
    [Qi E3 Y] [Qn (𝓡 3) ∞ Y]
    (J : Qh (𝓡 3) (𝓡 3) Y a4O ∞)
    (f : S2 → Y) (F : Qh (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hF : ∀ q : S2, F q = (J (f q) : E3))
    (A B : Set Y) (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hcover : A ∪ B = (range f)ᶜ)
    (alQ : ∀ L : Set Y, Ql L → ¬ A ⊆ L ∧ ¬ B ⊆ L) :
    ∃ G : Qh CylModel (𝓡 3) (S2 × ℝ) Y ∞,
      ∀ q : S2, G (q, 0) = f q := by
  let j : Y → E3 := fun y => J y
  have hj : Qj j := continuous_subtype_val.comp J.continuous
  have hinj : Function.Injective j := fun _ _ h => J.injective (Subtype.ext h)
  have hzero (y : Y) : j y ≠ 0 := (J y).property
  have hsurj {x : E3} (hx : x ≠ 0) : ∃ y, j y = x :=
    ⟨J.symm ⟨x, hx⟩, congrArg Subtype.val (J.apply_symm_apply ⟨x, hx⟩)⟩
  have aaW : F '' Metric.sphere (0 : E3) 1 = range (j ∘ f) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, (hF ⟨q, hq⟩).symm⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q, q.property, hF q⟩
  have kO : (0 : E3) ∉ F '' Metric.sphere 0 1 := by
    rw [aaW]
    rintro ⟨q, hq⟩
    exact hzero (f q) hq
  have asK : j '' A ∪ j '' B = {0}ᶜ \ (F '' Metric.sphere 0 1) := by
    rw [← image_union, hcover, aaW]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hzero y, ?_⟩
      rintro ⟨q, hq⟩
      exact hy ⟨q, hinj hq⟩
    · rintro ⟨hx, hs⟩
      obtain ⟨y, rfl⟩ := hsurj hx
      refine ⟨y, ?_, rfl⟩
      rintro ⟨q, rfl⟩
      exact hs ⟨q, rfl⟩
  have jge : ∀ L : Set E3, Ql L → L ⊆ {0}ᶜ →
      ¬ j '' A ⊆ L ∧ ¬ j '' B ⊆ L := by
    intro L hL bZW
    have hsub : Ql ((Subtype.val : a4O → E3) ⁻¹' L) :=
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hL
        (fun x hx => ⟨⟨x, bZW hx⟩, rfl⟩)
    let K := J.symm '' ((Subtype.val : a4O → E3) ⁻¹' L)
    have hK : Ql K := hsub.image J.symm.continuous
    have hpre {y : Y} (hy : j y ∈ L) : y ∈ K :=
      ⟨J y, hy, J.symm_apply_apply y⟩
    exact ⟨fun h => (alQ K hK).1 (fun y hy => hpre (h ⟨y, hy, rfl⟩)),
      fun h => (alQ K hK).2 (fun y hy => hpre (h ⟨y, hy, rfl⟩))⟩
  obtain ⟨G, hG⟩ := z1e F
    (j '' A) (j '' B) (hA.image j hj.continuousOn) (hB.image j hj.continuousOn)
    kO asK jge
  refine ⟨G.trans J.symm, ?_⟩
  intro q
  change J.symm (G (q, 0)) = f q
  have heq : G (q, 0) = J (f q) := Subtype.ext ((hG q).trans (hF q))
  rw [heq, J.symm_apply_apply]
end Poincare
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare
theorem mtt
    {E : Type*} [Qd E] [Qk ℝ E] [CompleteSpace E]
    {M : Type*} [Qb M] [Qi E M]
    [Qn 𝓘(ℝ, E) ∞ M]
    {f : M → M} {U : Set M} (hU : IsOpen U)
    (hf : Qg 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f U)
    {x : M} (hx : x ∈ U)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x)) :
    Qv 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f x := by
  let c := chartAt E x
  let d := chartAt E (f x)
  let F := writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x f
  have hfx := hf.contMDiffAt (hU.mem_nhds hx)
  have hF : Qq ℝ ∞ F (c x) := by
    simpa [F, c, writtenInExtChartAt, contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp hfx).2
  have hderiv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x = fderiv ℝ F (c x) := by
    rw [mfderiv, if_pos (hfx.mdifferentiableAt (by simp))]
    simp [F, c]
  have bnS : Function.Bijective (fderiv ℝ F (c x)) := by
    rwa [hderiv] at hbij
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ F (c x))
    (LinearMap.ker_eq_bot.mpr bnS.1) (LinearMap.range_eq_top.mpr bnS.2)
  have hdF : Jb F (L : E →L[ℝ] E) (c x) :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  let Q := hF.toOpenPartialHomeomorph F hdF (by simp)
  have hn : ∀ᶠ y in 𝓝 (c x),
      fderiv ℝ F y ∈ range (fun A : E ≃L[ℝ] E => (A : E →L[ℝ] E)) := by
    apply (hF.continuousAt_fderiv (by simp)).preimage_mem_nhds
    exact ContinuousLinearEquiv.isOpen.mem_nhds ⟨L, rfl⟩
  obtain ⟨V, z1o, hV, hxV⟩ := mem_nhds_iff.mp hn
  let H := (c.trans (Q.trans d.symm)).restr
    (U ∩ f ⁻¹' d.source ∩ c ⁻¹' V)
  have hFc (z : M) (hz : z ∈ c.source) : F (c z) = d (f z) := by
    change d (f (c.symm (c z))) = d (f z)
    rw [c.left_inv hz]
  have hxH : x ∈ H.source := by
    rw [OpenPartialHomeomorph.restr_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.trans_source]
    refine ⟨⟨mem_chart_source _ _, ⟨hF.mem_toOpenPartialHomeomorph_source hdF (by simp),
      ?_⟩⟩, ?_⟩
    · change F (c x) ∈ d.target
      rw [hFc x (mem_chart_source _ _)]
      exact d.map_source (mem_chart_source _ _)
    · apply mem_interior_iff_mem_nhds.mpr
      exact inter_mem (inter_mem (hU.mem_nhds hx)
        (hfx.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds (mem_chart_source _ _))))
        ((c.continuousAt (mem_chart_source _ _)).preimage_mem_nhds (hV.mem_nhds hxV))
  have heq : EqOn f H H.source := by
    intro z hz
    change f z = d.symm (F (c z))
    rw [hFc z hz.1.1, d.left_inv (interior_subset hz.2).1.2]
  have hH : Qg 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ H H.source :=
    (hf.mono (fun _ hz => (interior_subset hz.2).1.1)).congr heq.symm
  have hHi : Qg 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ H.symm H.target := by
    intro y hy
    let z := H.symm y
    have hz : z ∈ H.source := H.map_target hy
    have hzc : z ∈ c.source := hz.1.1
    have hzf : f z ∈ d.source := (interior_subset hz.2).1.2
    have hzy : f z = y := (heq hz).trans (H.right_inv hy)
    have hzQ : c z ∈ Q.source := hz.1.2.1
    have qBR : Q.symm (d y) = c z := by
      rw [← hzy, ← hFc z hzc]
      exact Q.left_inv hzQ
    have hdz : d (f z) ∈ Q.target := by
      rw [← hFc z hzc]
      exact Q.map_source hzQ
    have hFz : Qq ℝ ∞ F (c z) := by
      have hh := (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := f x)).contMDiffAt
        (d.open_source.mem_nhds hzf)
      have hg := hf.contMDiffAt (hU.mem_nhds (interior_subset hz.2).1.1)
      have hc := (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := x)).contMDiffAt
        (c.open_target.mem_nhds (c.map_source hzc))
      have hdf : Qw 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (d ∘ f) (c.symm (c z)) := by
        rw [c.left_inv hzc]
        exact hh.comp z hg
      exact (hdf.comp (c z) hc).contDiffAt
    obtain ⟨A, hA⟩ := z1o (interior_subset hz.2).2
    have z1p : Jb F (A : E →L[ℝ] E) (c z) := by
      change (A : E →L[ℝ] E) = fderiv ℝ F (c z) at hA
      rw [hA]
      exact (hFz.differentiableAt (by simp)).hasFDerivAt
    have hQi : Qw 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Q.symm (d y) := by
      have qBS : Q.symm (d (f z)) = c z := by rw [hzy, qBR]
      have h := Q.contDiffAt_symm hdz
        (show HasFDerivAt (Q : E → E) (A : E →L[ℝ] E) (Q.symm (d (f z))) by
          rw [qBS]; exact z1p)
        (show ContDiffAt ℝ ∞ (Q : E → E) (Q.symm (d (f z))) by
          rw [qBS]; exact hFz)
      rw [hzy] at h
      exact h.contMDiffAt
    have hdy : Qw 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ d y :=
      (contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := f x)).contMDiffAt
        (d.open_source.mem_nhds (hzy ▸ hzf))
    have hci : Qw 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm (Q.symm (d y)) := by
      rw [qBR]
      exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := x)).contMDiffAt
        (c.open_target.mem_nhds (c.map_source hzc))
    exact (hci.comp y (hQi.comp y hdy)).contMDiffWithinAt
  let P : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M ∞ := {
    toPartialEquiv := H.toPartialEquiv
    open_source := H.open_source
    open_target := H.open_target
    contMDiffOn_toFun := hH
    contMDiffOn_invFun := hHi }
  exact ⟨P, hxH, heq⟩
end Poincare
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Manifold
namespace Poincare.Manifold.dsF
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
private theorem qBT
    {f : ℝ × ℝ → ℝ} (hf : Qj f) {B T : ℝ}
    (hfix : ∀ p ∈ Icc (0 : ℝ) 1, ∀ y, y ≤ B ∨ T ≤ y → f (p, y) = 0) :
    ∃ M ≥ 0, ∀ p ∈ Icc (0 : ℝ) 1, ∀ y, |f (p, y)| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc B T))
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro p hp y
  by_cases hy : y ∈ Icc B T
  · have hbound : |f (p, y)| ≤ C := by simpa using hC (p, y) ⟨hp, hy⟩
    exact hbound.trans (le_max_left _ _)
  · have hy' : y ≤ B ∨ T ≤ y := by
      simp only [mem_Icc, not_and_or, not_le] at hy
      exact hy.imp le_of_lt le_of_lt
    rw [hfix p hp y hy', abs_zero]
    exact le_max_right _ _
theorem z1q
    (D : ℝ → Qh (𝓡 2) (𝓡 2) E₂ E₂ ∞)
    (hD : Qc ℝ ∞ (fun z : ℝ × E₂ => D z.1 z.2))
    {L A B T : ℝ}
    (aUU : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x : E₂,
      x 0 ≤ L ∨ x 1 ≤ B ∨ T ≤ x 1 → D p x = x)
    (shift ρ κ : ℝ × ℝ → ℝ) (hshift : Qc ℝ ∞ shift) (hκ : Qc ℝ ∞ κ)
    (hκρ : ∀ p ∈ Icc (0 : ℝ) 1, ∀ y, κ (p, ρ (p, y)) = y)
    (izI : ∀ p ∈ Icc (0 : ℝ) 1, ∀ y, 0 < deriv (fun s => κ (p, s)) y)
    (qBU : ∀ p ∈ Icc (0 : ℝ) 1, ∀ y, y ≤ B ∨ T ≤ y → shift (p, y) = 0)
    (qBV : ∀ p ∈ Icc (0 : ℝ) 1, ∀ y, y ≤ B ∨ T ≤ y → ρ (p, y) = y)
    (fda : ∀ y, shift (0, y) = 0) (h1O : ∀ y, shift (1, y) = 0)
    (hρ0 : ∀ y, ρ (0, y) = y) (hρ1 : ∀ y, ρ (1, y) = y)
    (htail : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x : E₂, A ≤ x 0 →
      D p x = !₂[x 0 + shift (p, x 1), ρ (p, x 1)]) :
    ∃ F : ℝ → Qh (𝓡 2) (𝓡 2) E₂ E₂ ∞,
      Qc ℝ ∞ (fun z : ℝ × E₂ => F z.1 z.2) ∧
      (∀ x, F 0 x = D 0 x) ∧ (∀ x, F 1 x = D 1 x) ∧
      ∃ S : Set E₂, Ql S ∧ ∀ p x, x ∉ S → F p x = x := by
  let σ : ℝ → ℝ := fun p => Real.smoothTransition (3 * p - 1)
  have hσ : Qc ℝ ∞ σ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have gPn (p : ℝ) : σ p ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  let Λ : ℝ × ℝ → ℝ := fun z => shift (σ z.1, z.2)
  let K : ℝ × ℝ → ℝ := fun z => κ (σ z.1, z.2)
  have hΛ : Qc ℝ ∞ Λ := hshift.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)
  have hK : Qc ℝ ∞ K := hκ.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)
  have cDa (p y : ℝ) (hy : y ≤ B ∨ T ≤ y) : K (p, y) = y := by
    have := hκρ (σ p) (gPn p) y
    simpa only [K, qBV (σ p) (gPn p) y hy] using this
  have z1r (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (y : ℝ)
      (hy : y ≤ B ∨ T ≤ y) : κ (p, y) - y = 0 := by
    have := hκρ p hp y
    rw [qBV p hp y hy] at this
    exact sub_eq_zero.mpr this
  obtain ⟨M, hM, z1s⟩ := qBT hshift.continuous qBU
  obtain ⟨N, hN, j86⟩ := qBT
    (hκ.continuous.sub continuous_snd) z1r
  have mx5 (p y : ℝ) : |Λ (p, y)| ≤ M := z1s _ (gPn p) y
  have bKL (p y : ℝ) : |K (p, y) - y| ≤ N := j86 _ (gPn p) y
  have hKpos (p y : ℝ) : 0 < deriv (fun s => K (p, s)) y :=
    izI _ (gPn p) y
  have hK0 (y : ℝ) : K (0, y) = y := by
    have := hκρ 0 (by norm_num) y
    simpa only [K, hσ0, hρ0] using this
  have hK1 (y : ℝ) : K (1, y) = y := by
    have := hκρ 1 (by norm_num) y
    simpa only [K, hσ1, hρ1] using this
  have hΛ0 (y : ℝ) : Λ (0, y) = 0 := by simp only [Λ, hσ0, fda]
  have hΛ1 (y : ℝ) : Λ (1, y) = 0 := by simp only [Λ, hσ1, h1O]
  obtain ⟨η, b, hLb, hη, a1o, iJV, mx6, z1u⟩ := z1v L M hM
  let f : (ℝ × ℝ) × ℝ → ℝ :=
    fun z => z.2 + η z.1.2 * (K (z.1.1, z.2) - z.2)
  have hf : Qc ℝ ∞ f := contDiff_snd.add
    ((hη.comp (contDiff_snd.comp contDiff_fst)).mul
      ((hK.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub contDiff_snd))
  have hfderiv (q : ℝ × ℝ) (y : ℝ) :
      deriv (fun s => f (q, s)) y = 1 + η q.2 * (deriv (fun s => K (q.1, s)) y - 1) := by
    have hdK := ((hK.comp ((contDiff_const (c := q.1)).prodMk contDiff_id)).differentiable
      (by simp) y).hasDerivAt
    convert! ((hasDerivAt_id y).add
      ((hdK.sub (hasDerivAt_id y)).const_mul (η q.2))).deriv using 1
  have hfpos (q : ℝ × ℝ) (y : ℝ) : 0 < deriv (fun s => f (q, s)) y := by
    rw [hfderiv]
    obtain ⟨hη0, hη1⟩ := a1o q.2
    rcases hη0.eq_or_lt with hzero | hpos
    · rw [← hzero]
      norm_num
    · have hmul := mul_pos hpos (hKpos q.1 y)
      nlinarith
  have aDS (q : ℝ × ℝ) : ∃ C : ℝ, ∀ y, |f (q, y) - y| ≤ C := by
    refine ⟨N, ?_⟩
    intro y
    have mx7 : |η q.2| ≤ 1 := by simpa [abs_of_nonneg (a1o q.2).1] using (a1o q.2).2
    calc
      |f (q, y) - y| = |η q.2| * |K (q.1, y) - y| := by simp [f, abs_mul]
      _ ≤ 1 * N := mul_le_mul mx7 (bKL q.1 y) (abs_nonneg _) (by norm_num)
      _ = N := one_mul _
  obtain ⟨U, hU, hUeq⟩ := z1w f hf hfpos aDS
  let g : (ℝ × ℝ) × ℝ → ℝ := fun z => z.2 - η z.2 * Λ z.1
  have hg : Qc ℝ ∞ g := contDiff_snd.sub
    ((hη.comp contDiff_snd).mul (hΛ.comp contDiff_fst))
  have gDB (q : ℝ × ℝ) (x : ℝ) :
      deriv (fun s => g (q, s)) x = 1 - deriv η x * Λ q := by
    have hdη := (hη.differentiable (by simp) x).hasDerivAt
    convert! ((hasDerivAt_id x).sub (hdη.mul_const (Λ q))).deriv using 1
  have cRw (q : ℝ × ℝ) (x : ℝ) : 0 < deriv (fun s => g (q, s)) x := by
    rw [gDB]
    have hprod : |deriv η x * Λ q| < 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (mx5 q.1 q.2) (abs_nonneg _)).trans_lt (z1u x)
    have := (abs_lt.mp hprod).2
    linarith
  have aUM (q : ℝ × ℝ) : ∃ C : ℝ, ∀ x, |g (q, x) - x| ≤ C := by
    refine ⟨M, ?_⟩
    intro x
    have mx7 : |η x| ≤ 1 := by simpa [abs_of_nonneg (a1o x).1] using (a1o x).2
    calc
      |g (q, x) - x| = |η x| * |Λ q| := by
        rw [show g (q, x) - x = -(η x * Λ q) by dsimp [g]; ring, abs_neg, abs_mul]
      _ ≤ 1 * M := mul_le_mul mx7 (mx5 q.1 q.2) (abs_nonneg _) (by norm_num)
      _ = M := one_mul _
  obtain ⟨W, hW, aTi⟩ := z1x g hg cRw aUM
  let F (p : ℝ) : Qh (𝓡 2) (𝓡 2) E₂ E₂ ∞ := ((D (σ p)).trans (U p)).trans (W p)
  have hFeq (p : ℝ) (x : E₂) : F p x = W p (U p (D (σ p) x)) := rfl
  have hF : Qc ℝ ∞ (fun z : ℝ × E₂ => F z.1 z.2) :=
    hW.comp (contDiff_fst.prodMk (hU.comp (contDiff_fst.prodMk
      (hD.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)))))
  have hU0 (x : E₂) : U 0 x = x := by
    rw [hUeq]
    ext i
    fin_cases i <;> simp [f, hK0]
  have hU1 (x : E₂) : U 1 x = x := by
    rw [hUeq]
    ext i
    fin_cases i <;> simp [f, hK1]
  have hW0 (x : E₂) : W 0 x = x := by
    rw [aTi]
    ext i
    fin_cases i <;> simp [g, hΛ0]
  have hW1 (x : E₂) : W 1 x = x := by
    rw [aTi]
    ext i
    fin_cases i <;> simp [g, hΛ1]
  refine ⟨F, hF, (fun x => by rw [hFeq, hσ0, hU0, hW0]),
    (fun x => by rw [hFeq, hσ1, hU1, hW1]), ?_⟩
  let C : ℝ := max A (b + M)
  let S : Set E₂ := (fun z : ℝ × ℝ => (!₂[z.1, z.2] : E₂)) '' (Icc L C ×ˢ Icc B T)
  have hmap : Qj (fun z : ℝ × ℝ => (!₂[z.1, z.2] : E₂)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop
  refine ⟨S, (isCompact_Icc.prod isCompact_Icc).image hmap, ?_⟩
  intro p x hx
  have hp := gPn p
  by_cases hxl : x 0 ≤ L
  · have hηx := iJV (x 0) hxl
    rw [hFeq, aUU _ hp x (Or.inl hxl), hUeq, aTi]
    ext i
    fin_cases i <;> simp [f, g, hηx]
  · by_cases hxy : x 1 ≤ B ∨ T ≤ x 1
    · have z1y : Λ (p, x 1) = 0 := qBU _ hp _ hxy
      have hκx := cDa p (x 1) hxy
      rw [hFeq, aUU _ hp x (Or.inr hxy), hUeq, aTi]
      ext i
      fin_cases i <;> simp [f, g, z1y, hκx]
    · have hxC : C ≤ x 0 := by
        by_contra! hxC
        apply hx
        refine ⟨(x 0, x 1), ⟨⟨le_of_not_ge hxl, hxC.le⟩, ?_⟩, ?_⟩
        · simp only [not_or, not_le] at hxy
          exact ⟨hxy.1.le, hxy.2.le⟩
        · ext i
          fin_cases i <;> simp
      have hxA : A ≤ x 0 := (le_max_left _ _).trans hxC
      have hηx : η (x 0 + Λ (p, x 1)) = 1 := by
        apply mx6
        have hCM : b + M ≤ x 0 := (le_max_right _ _).trans hxC
        have afwj := (abs_le.mp (mx5 p (x 1))).1
        linarith
      have hκx : K (p, ρ (σ p, x 1)) = x 1 := hκρ _ hp _
      have z1z : η (x 0 + shift (σ p, x 1)) = 1 := hηx
      rw [hFeq, htail _ hp x hxA, hUeq, aTi]
      ext i
      fin_cases i <;> simp [f, g, hκx, z1z, Λ]
end Poincare.Manifold.dsF
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.dsF
private abbrev E2 := Qa ℝ (Fin 2)
theorem z1F
    {V : E2 → E2} (hV : Qc ℝ ∞ V) (hne : ∀ x, V x ≠ 0)
    {v : E2} (hv : v ≠ 0) {K : Set E2} (hK : Ql K)
    (hfix : ∀ x, x ∉ K → V x = v) :
    ∃ H : ℝ × E2 → E2, Qc ℝ ∞ H ∧
      (∀ t x, H (t, x) ≠ 0) ∧
      (∀ x, H (0, x) = v) ∧ (∀ x, H (1, x) = V x) ∧
      ∃ R > 0, K ⊆ closedBall (0 : E2) R ∧
        ∀ t x, R < ‖x‖ → H (t, x) = v := by
  let e : E2 ≃L[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have hev : e v ≠ 0 := by simpa using hv
  let f : E2 → ℂ := fun x => e (V x) / e v
  have hf : Qc ℝ ∞ f := (e.contDiff.comp hV).div_const _
  have hfne (x : E2) : f x ≠ 0 := div_ne_zero (by simpa using hne x) hev
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_le
  have hU := Poincare.Topology.Plane.Jordan.j88 hR.le
  have hUf (x : E2) (hx : R < ‖x‖) : f x = 1 := by
    have hxK : x ∉ K := fun h => (hKR x h).not_gt hx
    simp [f, hfix x hxK, hev]
  obtain ⟨L, hL, hexp, cvR⟩ :=
    Poincare.Complex.z1G hf hfne
      hU.isPreconnected hU.nonempty hUf
  let H : ℝ × E2 → E2 := fun z => e.symm (Complex.exp (z.1 • L z.2) * e v)
  refine ⟨H, ?_, ?_, ?_, ?_, R, hR, ?_, ?_⟩
  · exact e.symm.contDiff.comp
      (((contDiff_fst.smul (hL.comp contDiff_snd)).cexp).mul contDiff_const)
  · intro t x h
    have h' : Complex.exp (t • L x) * e v = 0 := by
      apply e.symm.injective
      simpa only [H, map_zero] using h
    exact mul_ne_zero (Complex.exp_ne_zero _) hev h'
  · intro x
    simp [H]
  · intro x
    simp [H, hexp, f, div_mul_cancel₀ _ hev]
  · intro x hx
    simpa only [mem_closedBall, dist_zero_right] using hKR x hx
  · intro t x hx
    simp [H, cvR x hx]
theorem z1H
    (g : Qh (𝓡 2) (𝓡 2) E2 E2 ∞)
    {K : Set E2} (hK : Ql K) (hfix : ∀ x, x ∉ K → g x = x)
    {v : E2} (hv : v ≠ 0) :
    ∃ H : ℝ × E2 → E2, Qc ℝ ∞ H ∧
      (∀ t x, H (t, x) ≠ 0) ∧
      (∀ x, H (0, x) = v) ∧
      (∀ x, H (1, x) = fderiv ℝ g (g.symm x) v) ∧
      ∃ R > 0, K ⊆ closedBall (0 : E2) R ∧
        ∀ t x, R < ‖x‖ → H (t, x) = v := by
  have hg : Qc ℝ ∞ g := g.contMDiff.contDiff
  have hgi : Qc ℝ ∞ g.symm := g.symm.contMDiff.contDiff
  apply z1F
    (((hg.fderiv_right (by simp)).comp hgi).clm_apply contDiff_const) _ hv hK
  · intro x hx
    have hix : g.symm x = x := by
      apply g.injective
      change g (g.symm x) = g x
      rw [g.apply_symm_apply, hfix x hx]
    have heq : (g : E2 → E2) =ᶠ[nhds x] id := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hfix y hy
    change fderiv ℝ g (g.symm x) v = v
    rw [hix, heq.fderiv_eq, fderiv_id]
    rfl
  · intro x hx
    have hcomp : (g.symm : E2 → E2) ∘ g = id := funext g.symm_apply_apply
    have hd : (fderiv ℝ g.symm (g (g.symm x))).comp
        (fderiv ℝ g (g.symm x)) = ContinuousLinearMap.id ℝ E2 := by
      rw [← fderiv_comp (g.symm x)
        (hgi.differentiable (by simp)).differentiableAt
        (hg.differentiable (by simp)).differentiableAt, hcomp, fderiv_id]
    have heq := congrArg (fun A : E2 →L[ℝ] E2 => A v) hd
    change fderiv ℝ g (g.symm x) v = 0 at hx
    exact hv (by simpa only [ContinuousLinearMap.comp_apply, hx, map_zero,
      ContinuousLinearMap.id_apply] using heq.symm)
end Poincare.Manifold.dsF
end
end
section
noncomputable section
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bYr
open PoincareMT
local notation "E3" => EuclideanSpace ℝ (Fin 3)
private theorem z2K
    {X Y : Type*} [Qb X] [Qi E3 X]
    [Qb Y] [Qi E3 Y]
    (e : Qe X Y)
    (he : Qg (𝓡 3) (𝓡 3) ∞ e e.source)
    (hei : Qg (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    {x : X} (hx : x ∈ e.source) : Qv (𝓡 3) (𝓡 3) ∞ e x := by
  exact ⟨{
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := he
    contMDiffOn_invFun := hei }, hx, fun _ _ => rfl⟩
private theorem qCn {x : E3} {r : ℝ}
    (hlo : Real.exp (-r) < ‖x‖) (hhi : ‖x‖ < Real.exp r) :
    ∃ (q : aZ) (t : ℝ), |t| < r ∧ x = Real.exp t • (q : E3) := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((Real.exp_pos (-r)).trans hlo)
  let J := Poincare.bBi
  let z := J.symm ⟨x, hx0⟩
  have hz : Real.exp z.2 • (z.1 : E3) = x :=
    congrArg Subtype.val (J.apply_symm_apply ⟨x, hx0⟩)
  have hn : Real.exp z.2 = ‖x‖ := by
    rw [← hz, norm_smul]
    simp [Real.norm_eq_abs, Real.abs_exp]
  exact ⟨z.1, z.2, abs_lt.mpr
    ⟨Real.exp_lt_exp.mp (hn.symm ▸ hlo), Real.exp_lt_exp.mp (hn.symm ▸ hhi)⟩, hz.symm⟩
private theorem z2L
    {X M : Type*} [Qb X] [Qi E3 X]
    [Qb M] [Qi E3 M]
    (Y : Opens M) (f : X → M) (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f)
    (hmem : ∀ x, f x ∈ Y) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x => (⟨f x, hmem x⟩ : Y)) := by
  let k : X → Y := fun x => ⟨f x, hmem x⟩
  have hk : Qj k := hf.contMDiff.continuous.subtype_mk _
  intro x
  have hv := Poincare.auM (𝓡 3) Y (k x)
  have hcomp := (hf x).comp (𝓡 3) Y hv.localInverse_isLocalDiffeomorphAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hk.continuousAt.preimage_mem_nhds
    (hv.localInverse.open_target.mem_nhds hv.localInverse_mem_target)] with z hz
  exact (hv.localInverse_left_inv hz).symm
def a2a (b : Qe E3 vG) :
    Set vG :=
  (b '' Metric.ball 0 1 ∪ Neg.neg '' (b '' Metric.ball 0 1))ᶜ
theorem qB5
    {M : Type u} [Qb M] [Qi E3 M]
    {p : akp} {U : Set M}
    (S : ata M p U)
    (a : vG) (ha : Quotient.mk' a = p)
    (b : Qe E3 vG)
    (hbs : Metric.closedBall 0 1 ⊆ b.source)
    (hb : Qg (𝓡 3) (𝓡 3) ∞ b b.source)
    (hbi : Qg (𝓡 3) (𝓡 3) ∞ b.symm b.target)
    (hb0 : b 0 = a)
    (hBB : Disjoint (b '' Metric.closedBall 0 1)
      (Neg.neg '' (b '' Metric.closedBall 0 1)))
    (v : Qe E3 M)
    (hvs : Metric.closedBall 0 1 ⊆ v.source)
    (hv : Qg (𝓡 3) (𝓡 3) ∞ v v.source)
    (hvi : Qg (𝓡 3) (𝓡 3) ∞ v.symm v.target)
    {r : ℝ} (hr : 0 < r)
    (hmatch : ∀ (q : aZ) (t : ℝ), |t| < r →
      Real.exp t • (q : E3) ∈ b.source ∧
      Real.exp t • (q : E3) ∈ v.source ∧
      S.cover (b (Real.exp t • (q : E3))) = v (Real.exp t • (q : E3)))
    (hdisjoint : Disjoint (v '' Metric.ball 0 1)
      (S.cover '' a2a b))
    (Y : Opens M)
    (hY : (Y : Set M) =
      S.cover '' a2a b ∪ v '' Metric.closedBall 0 1) :
    ∃ P : bMj Y,
      (∀ x ∈ a2a b, (P.cover x : M) = S.cover x) ∧
      (∀ z ∈ Metric.closedBall (0 : E3) 1, (P.cover (b z) : M) = v z) := by
  classical
  let K := a2a b
  let A := b '' Metric.ball 0 1
  let B := b '' Metric.closedBall 0 1
  have hB : IsClosed B := ((isCompact_closedBall (0 : E3) 1).image_of_continuousOn
    (b.continuousOn.mono hbs)).isClosed
  have bS9 (U : Set vG) (x : vG) :
      x ∈ Neg.neg '' U ↔ -x ∈ U := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [neg_neg] using hz
    · intro hx
      exact ⟨-x, hx, neg_neg x⟩
  have hA : IsOpen A :=
    b.isOpen_image_of_subset_source Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hbs)
  have hAB : A ⊆ B := image_mono Metric.ball_subset_closedBall
  have hanti {x : vG} (hx : x ∈ B) : -x ∉ B := by
    intro hn
    exact disjoint_left.mp hBB hx ((bS9 B x).mpr hn)
  have hK (x : vG) : x ∈ K ↔ x ∉ A ∧ -x ∉ A := by
    change ¬(x ∈ A ∪ Neg.neg '' A) ↔ _
    simp only [mem_union, bS9, not_or]
  have eYW {x : vG} (hx : x ∈ K) : -x ∈ K := by
    have h := (hK x).mp hx
    exact (hK (-x)).mpr ⟨h.2, by simpa only [neg_neg] using h.1⟩
  have haA : a ∈ A := hb0 ▸ mem_image_of_mem b (Metric.mem_ball_self (by norm_num))
  have f4y {x : vG} (hx : x ∈ K) : Quotient.mk' x ≠ p := by
    intro hxp
    have hxa : Quotient.mk' x = Quotient.mk' a := hxp.trans ha.symm
    rcases Quotient.exact hxa with h | h
    · exact ((hK x).mp hx).1 (h.symm ▸ haA)
    · exact ((hK x).mp hx).2 (by simpa only [h, neg_neg] using haA)
  let f : vG → M := fun x =>
    if x ∈ B then v (b.symm x) else if -x ∈ B then v (b.symm (-x)) else S.cover x
  have hfB {x : vG} (hx : x ∈ B) : f x = v (b.symm x) := if_pos hx
  have bpa {x : vG} (hx : x ∉ B) (hnx : -x ∉ B) : f x = S.cover x := by
    simp only [f, if_neg hx, if_neg hnx]
  have hfneg (x : vG) : f (-x) = f x := by
    by_cases hx : x ∈ B
    · simp only [f, if_pos hx, if_neg (hanti hx), neg_neg]
    · by_cases hnx : -x ∈ B
      · simp only [f, if_neg hx, if_pos hnx]
      · rw [bpa hx hnx, bpa hnx (by simpa only [neg_neg] using hx)]
        have hxK := (hK x).mpr ⟨fun h => hx (hAB h), fun h => hnx (hAB h)⟩
        have hnK := (hK (-x)).mpr
          ⟨fun h => hnx (hAB h), by simpa only [neg_neg] using fun h => hx (hAB h)⟩
        exact (S.fibers (-x) x (f4y hnK) (f4y hxK)).mpr (Or.inr rfl)
  have dWU (z : E3) (hz : z ∈ Metric.closedBall 0 1) : f (b z) = v z := by
    rw [hfB (mem_image_of_mem b hz), b.left_inv (hbs hz)]
  have hzero (q : aZ) : S.cover (b q) = v q := by
    simpa only [Real.exp_zero, one_smul] using (hmatch q 0 (by simpa using hr)).2.2
  have hfK : EqOn f S.cover K := by
    intro x hx
    have kH {y : vG} (hyK : y ∈ K) (hyB : y ∈ B) : f y = S.cover y := by
      obtain ⟨z, hz, rfl⟩ := hyB
      have bi6 : z ∉ Metric.ball (0 : E3) 1 := by
        intro h
        exact ((hK _).mp hyK).1 ((mem_image_of_mem b h))
      have gPo : z ∈ Metric.sphere (0 : E3) 1 :=
        Metric.closedBall_sdiff_ball.subset ⟨hz, bi6⟩
      exact (dWU z hz).trans (hzero ⟨z, gPo⟩).symm
    by_cases hxB : x ∈ B
    · exact kH hx hxB
    · by_cases j9e : -x ∈ B
      · have qCo : -x ∈ K := eYW hx
        exact (hfneg x).symm.trans ((kH qCo j9e).trans
          ((S.fibers (-x) x (f4y qCo) (f4y hx)).mpr (Or.inr rfl)))
      · exact bpa hxB j9e
  have hfA {x : vG} (hx : x ∈ A) : f x ∈ v '' Metric.ball 0 1 := by
    obtain ⟨z, hz, rfl⟩ := hx
    rw [dWU z (Metric.ball_subset_closedBall hz)]
    exact mem_image_of_mem v hz
  have aap {x y : vG} (hx : x ∈ A) (hy : y ∈ A)
      (hxy : f x = f y) : x = y := by
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    rw [dWU z (Metric.ball_subset_closedBall hz),
      dWU w (Metric.ball_subset_closedBall hw)] at hxy
    exact congrArg b (v.injOn (hvs (Metric.ball_subset_closedBall hz))
      (hvs (Metric.ball_subset_closedBall hw)) hxy)
  have f3k {x y : vG} (hx : x ∈ A) (hxy : f x = f y) :
      x = y ∨ x = -y := by
    by_cases hy : y ∈ A
    · exact Or.inl (aap hx hy hxy)
    · by_cases hny : -y ∈ A
      · exact Or.inr (aap hx hny (hxy.trans (hfneg y).symm))
      · have hyK := (hK y).mpr ⟨hy, hny⟩
        have aMC : f y ∈ S.cover '' K :=
          (hfK hyK).symm ▸ mem_image_of_mem S.cover hyK
        exact False.elim (disjoint_left.mp hdisjoint (hxy ▸ hfA hx) aMC)
  have hfibers (x y : vG) : f x = f y ↔ x = y ∨ x = -y := by
    constructor
    · intro hxy
      by_cases hx : x ∈ A
      · exact f3k hx hxy
      · by_cases hnx : -x ∈ A
        · rcases f3k hnx ((hfneg x).trans hxy) with h | h
          · exact Or.inr (by simpa only [neg_neg] using congrArg Neg.neg h)
          · exact Or.inl (by simpa only [neg_neg] using congrArg Neg.neg h)
        · have hxK := (hK x).mpr ⟨hx, hnx⟩
          by_cases hy : y ∈ A
          · rcases f3k hy hxy.symm with h | h
            · exact Or.inl h.symm
            · exact Or.inr (by simpa only [neg_neg] using (congrArg Neg.neg h).symm)
          · by_cases hny : -y ∈ A
            · rcases f3k hny ((hfneg y).trans hxy.symm) with h | h
              · exact Or.inr h.symm
              · exact Or.inl (by simpa only [neg_neg] using (congrArg Neg.neg h).symm)
            · have hyK := (hK y).mpr ⟨hy, hny⟩
              rw [hfK hxK, hfK hyK] at hxy
              exact (S.fibers x y (f4y hxK) (f4y hyK)).mp hxy
    · rintro (rfl | h)
      · rfl
      · rw [h, hfneg]
  have hmem (x : vG) : f x ∈ Y := by
    change f x ∈ (Y : Set M)
    rw [hY]
    by_cases hx : x ∈ B
    · right
      obtain ⟨z, hz, rfl⟩ := hx
      rw [dWU z hz]
      exact mem_image_of_mem v hz
    · by_cases hnx : -x ∈ B
      · right
        obtain ⟨z, hz, heq⟩ := hnx
        rw [← hfneg x, ← heq, dWU z hz]
        exact mem_image_of_mem v hz
      · left
        have hxK := (hK x).mpr ⟨fun h => hx (hAB h), fun h => hnx (hAB h)⟩
        exact (hfK hxK).symm ▸ mem_image_of_mem S.cover hxK
  have hsurj (y : Y) : ∃ x, f x = y.val := by
    rcases hY.subset y.property with hy | hy
    · obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨x, (hfK hx).trans hxy⟩
    · obtain ⟨z, hz, heq⟩ := hy
      exact ⟨b z, (dWU z hz).trans heq⟩
  have hlocal : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := by
    let e := b.symm.trans v
    have he : Qg (𝓡 3) (𝓡 3) ∞ e e.source :=
      hv.comp (hbi.mono inter_subset_left) inter_subset_right
    have hei : Qg (𝓡 3) (𝓡 3) ∞ e.symm e.target :=
      hb.comp (hvi.mono inter_subset_left) inter_subset_right
    let L := {z : E3 | Real.exp (-r) < ‖z‖ ∧ ‖z‖ < Real.exp r}
    have hLo : IsOpen L :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hLs : L ⊆ b.source := by
      intro z hz
      obtain ⟨q, t, ht, rfl⟩ := qCn hz.1 hz.2
      exact (hmatch q t ht).1
    have ed1 : IsOpen (b '' L) := b.isOpen_image_of_subset_source hLo hLs
    have qCp : IsOpen {y : vG | -y ∉ B} :=
      hB.isOpen_compl.preimage continuous_neg
    have qCq {x : vG} (hx : x ∈ B) :
        Qv (𝓡 3) (𝓡 3) ∞ f x := by
      obtain ⟨z, hz, rfl⟩ := hx
      have hBz : b z ∈ B := mem_image_of_mem b hz
      have hes : b z ∈ e.source := by
        refine ⟨b.map_source (hbs hz), ?_⟩
        change b.symm (b z) ∈ v.source
        rw [b.left_inv (hbs hz)]
        exact hvs hz
      apply (z2K e he hei hes).congr_of_eventuallyEq
      by_cases hzb : z ∈ Metric.ball (0 : E3) 1
      · have hzA : b z ∈ A := mem_image_of_mem b hzb
        filter_upwards [hA.mem_nhds hzA] with y hy
        exact hfB (hAB hy)
      · have gPo : z ∈ Metric.sphere (0 : E3) 1 :=
          Metric.closedBall_sdiff_ball.subset ⟨hz, hzb⟩
        have eYQ : ‖z‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using gPo
        have hzL : z ∈ L := by
          change Real.exp (-r) < ‖z‖ ∧ ‖z‖ < Real.exp r
          rw [eYQ]
          exact ⟨Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr), Real.one_lt_exp_iff.mpr hr⟩
        filter_upwards [ed1.mem_nhds (mem_image_of_mem b hzL),
          qCp.mem_nhds (hanti hBz)] with y hy hyn
        change f y = v (b.symm y)
        by_cases hyB : y ∈ B
        · exact hfB hyB
        · rw [bpa hyB hyn]
          obtain ⟨w, hw, rfl⟩ := hy
          obtain ⟨q, t, ht, rfl⟩ := qCn hw.1 hw.2
          rw [b.left_inv (hmatch q t ht).1]
          exact (hmatch q t ht).2.2
    intro x
    by_cases hx : x ∈ B
    · exact qCq hx
    · by_cases hnx : -x ∈ B
      · let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
        let J : Qh (𝓡 3) (𝓡 3) vG vG ∞ := {
          toEquiv := Equiv.neg vG
          contMDiff_toFun := contMDiff_neg_sphere
          contMDiff_invFun := contMDiff_neg_sphere }
        apply ((J.isLocalDiffeomorph x).comp (𝓡 3) M (qCq hnx)).congr_of_eventuallyEq
        exact Eventually.of_forall fun y => (hfneg y).symm
      · have hxK := (hK x).mpr ⟨fun h => hx (hAB h), fun h => hnx (hAB h)⟩
        apply (S.aHq ⟨x, f4y hxK⟩).congr_of_eventuallyEq
        filter_upwards [hB.isOpen_compl.mem_nhds hx, qCp.mem_nhds hnx] with y hy hny
        exact bpa hy hny
  let P : bMj Y := {
    cover := fun x => ⟨f x, hmem x⟩
    surjective := fun y => by
      obtain ⟨x, hx⟩ := hsurj y
      exact ⟨x, Subtype.ext hx⟩
    fibers := fun x y => by simpa only [Subtype.mk.injEq] using hfibers x y
    aHq := z2L Y f hlocal hmem }
  exact ⟨P, hfK, dWU⟩
end PoincareMT.bYr
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.ata
local notation "E3" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} {N : Type v} [Qb M] [Qi E3 M]
  [Qb N] [Qi E3 N]
  {p : akp} {A : Set M}
def transport (S : ata M p A)
    (e : Qh (𝓡 3) (𝓡 3) M N ∞) :
    ata N p (e '' A) where
  cover := e ∘ S.cover
  image_eq := by rw [image_comp, S.image_eq]
  fibers := fun x y hx hy => e.injective.eq_iff.trans (S.fibers x y hx hy)
  aHq := fun x =>
    (S.aHq x).comp (𝓡 3) N (e.isLocalDiffeomorph (S.cover x))
@[simp] theorem afwm (S : ata M p A)
    (e : Qh (𝓡 3) (𝓡 3) M N ∞) (x : vG) :
    (S.transport e).cover x = e (S.cover x) := rfl
private theorem z2E
    (Y : Opens M) [Nonempty Y] :
    ContMDiffOn (M' := Y) (𝓡 3) (𝓡 3) ∞
      (fun x : M => ((Y.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph :
        Qe Y M).symm x : Y)) (Y : Set M) := by
  let i : Qe Y M := Y.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  intro x hx
  apply (ContMDiffWithinAt.subtypeVal_comp_iff Y i.symm (Y : Set M) x).mp
  apply contMDiffWithinAt_id.congr
  · intro y hy
    exact i.right_inv (by simpa [i] using hy)
  · exact i.right_inv (by simpa [i] using hx)
def qCl (S : ata M p A)
    (Y : Opens M) [Nonempty Y] (hAY : A ⊆ Y) :
    ata Y p (Subtype.val ⁻¹' A) := by
  let i : Qe Y M := Y.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  have hit : i.target = (Y : Set M) := by simp [i]
  have hi : Qg (𝓡 3) (𝓡 3) ∞ i.symm i.target := by
    rw [hit]
    exact z2E Y
  have hmem (x : vG) (hx : Quotient.mk' x ≠ p) : S.cover x ∈ i.target :=
    hit.symm ▸ hAY (S.image_eq.subset (mem_image_of_mem S.cover hx))
  have hval (x : vG) (hx : Quotient.mk' x ≠ p) :
      (i.symm (S.cover x) : M) = S.cover x := i.right_inv (hmem x hx)
  let I : PartialDiffeomorph (𝓡 3) (𝓡 3) M Y ∞ := {
    toPartialEquiv := i.symm.toPartialEquiv
    open_source := i.open_target
    open_target := i.open_source
    contMDiffOn_toFun := hi
    contMDiffOn_invFun := contMDiff_subtype_val.contMDiffOn }
  refine {
    cover := i.symm ∘ S.cover
    image_eq := ?_
    fibers := ?_
    aHq := fun x =>
      (S.aHq x).comp (𝓡 3) Y
        ⟨I, hmem x x.property, fun _ _ => rfl⟩ }
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change (i.symm (S.cover x) : M) ∈ A
      rw [hval x hx]
      exact S.image_eq.subset (mem_image_of_mem S.cover hx)
    · intro hy
      obtain ⟨x, hx, hxy⟩ := S.image_eq.symm.subset hy
      refine ⟨x, hx, Subtype.ext ?_⟩
      exact (hval x hx).trans hxy
  · intro x y hx hy
    change i.symm (S.cover x) = i.symm (S.cover y) ↔ _
    rw [Subtype.ext_iff, hval x hx, hval y hy]
    exact S.fibers x y hx hy
end PoincareMT.ata
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace Filter
open scoped Manifold ContDiff Topology
namespace Poincare
def dsH : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩
private def cDz (δ : ℝ) (s : ℝ) : ℝ :=
  s - (1 - Real.smoothTransition (2 * s / δ - 1)) / s
private theorem qCG {δ : ℝ} (hδ : 0 < δ)
    {s : ℝ} (hs : δ ≤ s) : cDz δ s = s := by
  have harg : 1 ≤ 2 * s / δ - 1 := by
    have : 2 ≤ 2 * s / δ := (le_div_iff₀ hδ).mpr (by linarith)
    linarith
  simp [cDz, Real.smoothTransition.one_of_one_le harg]
private theorem z3v {δ : ℝ} (hδ : 0 < δ)
    {s : ℝ} (hs : s ≤ δ / 2) : cDz δ s = s - s⁻¹ := by
  have harg : 2 * s / δ - 1 ≤ 0 := by
    have : 2 * s / δ ≤ 1 := (div_le_iff₀ hδ).mpr (by linarith)
    linarith
  simp [cDz, Real.smoothTransition.zero_of_nonpos harg]
private theorem j9j (δ : ℝ) :
    Ja ℝ ∞ (cDz δ) (Ioi 0) := by
  apply contDiff_id.contDiffOn.sub
  apply ContDiffOn.div
  · exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const δ).sub contDiff_const))).contDiffOn
  · exact contDiff_id.contDiffOn
  · intro s hs
    exact ne_of_gt hs
private theorem qCH {δ : ℝ} (hδ : 0 < δ)
    {s : ℝ} (hs : 0 < s) :
    ∃ a : ℝ, 0 < a ∧ Qu (cDz δ) a s := by
  let z := 2 * s / δ - 1
  let a := 1 + ((deriv Real.smoothTransition z * (2 / δ)) * s +
    (1 - Real.smoothTransition z)) / s ^ 2
  have hstep := ((Real.smoothTransition.contDiff :
    ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) z).hasDerivAt
  have hd : Qu (fun x : ℝ => Real.smoothTransition (2 * x / δ - 1))
      (deriv Real.smoothTransition z * (2 / δ)) s := by
    convert hstep.comp s ((((hasDerivAt_id s).const_mul 2).div_const δ).sub_const 1)
      using 1 <;> first | rfl | ring
  have hderiv := (hasDerivAt_id s).sub
    (((hasDerivAt_const s (1 : ℝ)).sub hd).div (hasDerivAt_id s) hs.ne')
  refine ⟨a, ?_, ?_⟩
  · have hnonneg := Real.smoothTransition.monotone.deriv_nonneg (x := z)
    have hle := Real.smoothTransition.le_one z
    dsimp [a]
    positivity
  · convert hderiv using 1 <;> first | rfl | (dsimp [a, z]; ring)
private theorem z3w {δ : ℝ} (hδ : 0 < δ) :
    StrictMonoOn (cDz δ) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) (j9j δ).continuousOn
  intro s hs
  have hs' : 0 < s := by simpa only [interior_Ioi, mem_Ioi] using hs
  obtain ⟨a, ha, hd⟩ := qCH hδ hs'
  rwa [hd.deriv]
private theorem z3x {δ : ℝ} (hδ : 0 < δ) :
    SurjOn (cDz δ) (Ioi 0) univ := by
  intro y _
  let a := min (δ / 2) (1 / (|y| + 2))
  let b := max δ (y + 1)
  have hden : 0 < |y| + 2 := by positivity
  have ha : 0 < a := lt_min (by positivity) (one_div_pos.mpr hden)
  have haδ : a ≤ δ / 2 := min_le_left _ _
  have hab : a ≤ b := (haδ.trans (by linarith)).trans (le_max_left _ _)
  have ha1 : a ≤ 1 := (min_le_right _ _).trans
    ((div_le_one hden).mpr (by linarith [abs_nonneg y]))
  have hainv : |y| + 2 ≤ a⁻¹ := by
    apply (le_inv_comm₀ hden ha).mpr
    simpa only [a, one_div] using (min_le_right (δ / 2) (1 / (|y| + 2)))
  have hleft : cDz δ a ≤ y := by
    rw [z3v hδ haδ]
    linarith [neg_abs_le y]
  have hright : y ≤ cDz δ b := by
    rw [qCG hδ (le_max_left _ _)]
    linarith [le_max_right δ (y + 1)]
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc hab
    ((j9j δ).continuousOn.mono (fun s hs => ha.trans_le hs.1))
      ⟨hleft, hright⟩
  exact ⟨s, ha.trans_le hs.1, hsy⟩
theorem z3y {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Qh 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ dsH ∞,
      StrictMono (fun t : ℝ => (F t : ℝ)) ∧
      (∀ t : ℝ, δ ≤ t → (F t : ℝ) = t) ∧
      ∀ s : dsH, F.symm s =
        (s : ℝ) - (1 - Real.smoothTransition (2 * (s : ℝ) / δ - 1)) / (s : ℝ) := by
  let h : ℝ → ℝ := fun t => cDz δ (Real.exp t)
  have dU9 := z3w hδ
  have z3z : StrictMono h := fun s t hst =>
    dU9 (Real.exp_pos s) (Real.exp_pos t) (Real.exp_lt_exp.mpr hst)
  have z3A : Function.Surjective h := by
    intro y
    obtain ⟨s, hs, hsy⟩ := z3x hδ (mem_univ y)
    exact ⟨Real.log s, by simpa only [h, Real.exp_log hs] using hsy⟩
  have hh : Qc ℝ ∞ h := by
    rw [← contDiffOn_univ]
    exact (j9j δ).comp Real.contDiff_exp.contDiffOn
      (fun t _ => Real.exp_pos t)
  let e := Equiv.ofBijective h ⟨z3z.injective, z3A⟩
  have hei : Qf 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ e.symm := by
    intro y
    obtain ⟨t, rfl⟩ := e.surjective y
    obtain ⟨a, ha, hd⟩ := qCH hδ (Real.exp_pos t)
    have hd' : Qu h (a * Real.exp t) t := hd.comp t (Real.hasDerivAt_exp t)
    apply Poincare.Geometry.Manifold.gkx
      hh.contMDiff.contMDiffAt ?_ (Eventually.of_forall e.symm_apply_apply)
    rw [mfderiv_eq_fderiv]
    change Function.Bijective (fun z : ℝ => fderiv ℝ h t z)
    simp only [fderiv_eq_deriv_mul, hd'.deriv]
    have hn : a * Real.exp t ≠ 0 := (mul_pos ha (Real.exp_pos t)).ne'
    refine ⟨fun x y hxy => mul_left_cancel₀ hn hxy, fun y => ⟨y / (a * Real.exp t), ?_⟩⟩
    field_simp
  let f : ℝ → dsH := fun t => ⟨Real.exp (e.symm t), Real.exp_pos _⟩
  let g : dsH → ℝ := fun s => cDz δ s
  have hleft : Function.LeftInverse g f := e.apply_symm_apply
  have hright : Function.RightInverse g f := by
    intro s
    apply Subtype.ext
    change Real.exp (e.symm (cDz δ s)) = (s : ℝ)
    have hs : 0 < (s : ℝ) := s.property
    have hlog : cDz δ s = e (Real.log s) := by
      change cDz δ s = cDz δ (Real.exp (Real.log s))
      rw [Real.exp_log hs]
    rw [hlog, e.symm_apply_apply, Real.exp_log hs]
  have hf : Qf 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff dsH f).mp
    exact Real.contDiff_exp.contMDiff.comp hei
  have hg : Qf 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g := by
    intro s
    exact ((j9j δ).contDiffAt
      (isOpen_Ioi.mem_nhds s.property)).contMDiffAt.comp s contMDiff_subtype_val.contMDiffAt
  let F : Qh 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ dsH ∞ :=
    ⟨⟨f, g, hleft, hright⟩, hf, hg⟩
  refine ⟨F, ?_, ?_, fun _ => rfl⟩
  · intro s t hst
    apply dU9.lt_iff_lt (show 0 < (F s : ℝ) from (F s).property)
      (show 0 < (F t : ℝ) from (F t).property) |>.mp
    exact (show cDz δ (F s) < cDz δ (F t) by
      simpa only [← show ∀ x, F.symm x = cDz δ x from fun _ => rfl,
        F.symm_apply_apply] using hst)
  · intro t ht
    have htpos := hδ.trans_le ht
    have hs : F.symm ⟨t, htpos⟩ = t := qCG hδ ht
    have heq := congrArg F hs
    simpa only [F.apply_symm_apply] using (congrArg Subtype.val heq).symm
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
def eAS : Opens E3 :=
  ⟨{x | 1 < ‖x‖}, isOpen_lt continuous_const continuous_norm⟩
theorem z3B
    (F : Qh 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ dsH ∞) :
    ∃ G : Qh CylModel (𝓡 3) (S2 × ℝ) eAS ∞,
      ∀ p : S2 × ℝ, (G p : E3) = Real.exp (F p.2 : ℝ) • (p.1 : E3) := by
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  let f : S2 × ℝ → eAS := fun p =>
    ⟨Real.exp (F p.2 : ℝ) • (p.1 : E3), by
      change 1 < ‖Real.exp (F p.2 : ℝ) • (p.1 : E3)‖
      simpa [norm_smul, Real.norm_eq_abs, Real.abs_exp] using
        Real.one_lt_exp_iff.mpr (F p.2).property⟩
  have hxpos (x : eAS) : 0 < ‖(x : E3)‖ := lt_trans zero_lt_one x.property
  let g : eAS → S2 × ℝ := fun x =>
    (⟨‖(x : E3)‖⁻¹ • (x : E3), by
      simp [norm_smul, (hxpos x).ne']⟩,
      F.symm ⟨Real.log ‖(x : E3)‖, Real.log_pos x.property⟩)
  have hleft : Function.LeftInverse g f := by
    rintro ⟨q, t⟩
    apply Prod.ext
    · apply Subtype.ext
      simp [g, f, norm_smul, Real.norm_eq_abs, Real.abs_exp, smul_smul]
    · change F.symm ⟨Real.log ‖Real.exp (F t : ℝ) • (q : E3)‖, _⟩ = t
      have hn : ‖Real.exp (F t : ℝ) • (q : E3)‖ = Real.exp (F t : ℝ) := by
        simp [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      have hp : 0 < Real.log ‖Real.exp (F t : ℝ) • (q : E3)‖ := by
        rw [hn, Real.log_exp]
        exact (F t).property
      have heq : (⟨Real.log ‖Real.exp (F t : ℝ) • (q : E3)‖, hp⟩ : dsH) = F t := by
        apply Subtype.ext
        change Real.log ‖Real.exp (F t : ℝ) • (q : E3)‖ = (F t : ℝ)
        rw [hn, Real.log_exp]
      rw [heq, F.symm_apply_apply]
  have hright : Function.RightInverse g f := by
    intro x
    apply Subtype.ext
    change Real.exp (F (F.symm ⟨Real.log ‖(x : E3)‖, _⟩) : ℝ) •
      (‖(x : E3)‖⁻¹ • (x : E3)) = (x : E3)
    rw [F.apply_symm_apply]
    simp [Real.exp_log (hxpos x), smul_smul, (hxpos x).ne']
  have hf : Qf CylModel (𝓡 3) ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff eAS f).mp
    exact (Real.contDiff_exp.contMDiff.comp
      (contMDiff_subtype_val.comp (F.contMDiff.comp contMDiff_snd))).smul
      (contMDiff_coe_sphere.comp contMDiff_fst)
  have hv : Qf (𝓡 3) (𝓡 3) ∞ (fun x : eAS => (x : E3)) :=
    contMDiff_subtype_val
  have hn : Qf (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x : eAS => ‖(x : E3)‖) := by
    intro x
    exact ((contDiffAt_norm ℝ (norm_pos_iff.mp (hxpos x))).contMDiffAt).comp
      x hv.contMDiffAt
  have hlog : Qf (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun x : eAS => Real.log ‖(x : E3)‖) := by
    intro x
    exact (Real.contDiffAt_log.mpr (hxpos x).ne').contMDiffAt.comp x hn.contMDiffAt
  have hg : Qf (𝓡 3) CylModel ∞ g := by
    apply ContMDiff.prodMk
    · apply ContMDiff.codRestrict_sphere
      exact (hn.inv₀ (fun x => (hxpos x).ne')).smul hv
    · apply F.symm.contMDiff.comp
      apply (ContMDiff.subtypeVal_comp_iff dsH _).mp
      exact hlog
  exact ⟨⟨⟨f, g, hleft, hright⟩, hf, hg⟩, fun _ => rfl⟩
theorem z3i {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Qh 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ dsH ∞)
      (D : Qh (𝓡 3) (𝓡 3) a4O eAS ∞),
      StrictMono (fun t : ℝ => (F t : ℝ)) ∧
      (∀ t : ℝ, δ ≤ t → (F t : ℝ) = t) ∧
      (∀ p : S2 × ℝ, (D (bBi p) : E3) =
        Real.exp (F p.2 : ℝ) • (p.1 : E3)) ∧
      ∀ x : a4O, Real.exp δ ≤ ‖(x : E3)‖ → (D x : E3) = x := by
  obtain ⟨F, dAP, arE, _⟩ := z3y hδ
  obtain ⟨G, hG⟩ := z3B F
  let D := bBi.symm.trans G
  have hD (p : S2 × ℝ) : (D (bBi p) : E3) =
      Real.exp (F p.2 : ℝ) • (p.1 : E3) := by
    change (G (bBi.symm
      (bBi p)) : E3) = _
    rw [Diffeomorph.symm_apply_apply, hG]
  refine ⟨F, D, dAP, arE, hD, ?_⟩
  intro x hx
  obtain ⟨p, rfl⟩ := bBi.surjective x
  have ht : δ ≤ p.2 := by
    apply Real.exp_le_exp.mp
    simpa [j85, norm_smul,
      Real.norm_eq_abs, Real.abs_exp] using hx
  change (D (bBi p) : E3) =
    (bBi p : E3)
  rw [hD, arE _ ht, j85]
end Poincare
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric IsManifold
open scoped Manifold ContDiff
namespace PoincareMT.bUE
private abbrev E3 := Qa ℝ (Fin 3)
noncomputable def aK0 (v : vG) :
    Qe vG E3 := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  exact stereographic' 3 v
@[simp] theorem cUG (v : vG) :
    (aK0 v).source = {v}ᶜ := by
  simp [aK0]
@[simp] theorem c36 (v : vG) :
    (aK0 v).target = univ := by
  simp [aK0]
theorem c37 (v : vG) :
    aK0 v ∈ maximalAtlas (𝓡 3) ∞ vG := by
  apply IsManifold.subset_maximalAtlas
  exact ⟨v, rfl⟩
@[simp] theorem gPm (v : vG) :
    aK0 v (-v) = 0 := by
  simp [aK0, stereographic', stereographic_apply_neg]
@[simp] theorem iJT (v : vG) :
    (aK0 v).symm 0 = -v := by
  have hv : -v ∈ (aK0 v).source := by
    rw [cUG]
    simpa only [mem_compl_iff, mem_singleton_iff, ne_comm] using
      ne_neg_of_mem_unit_sphere ℝ v
  simpa only [gPm] using
    (aK0 v).left_inv hv
end PoincareMT.bUE
end
section
open Set Metric
namespace PoincareMT.bUE
local notation "E3" => EuclideanSpace ℝ (Fin 3)
theorem z24
    (b : Qe E3 vG)
    (hs : closedBall 0 1 ⊆ b.source)
    (hdis : Disjoint (b '' closedBall 0 1) (Neg.neg '' (b '' closedBall 0 1))) :
    ∃ R : ℝ, 1 < R ∧ closedBall 0 R ⊆ b.source ∧
      Disjoint (b '' closedBall 0 R) (Neg.neg '' (b '' closedBall 0 R)) := by
  let K := b '' closedBall 0 1
  have hK : Ql K := (isCompact_closedBall 0 1).image_of_continuousOn
    (b.continuousOn.mono hs)
  have eYW : Ql (Neg.neg '' K) := hK.image continuous_neg
  obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact hK eYW hdis
  let W := U ∩ Neg.neg ⁻¹' V
  have hW : IsOpen W := hU.inter (hV.preimage continuous_neg)
  have hKW : K ⊆ W := fun x hx => ⟨hKU hx, hKV (mem_image_of_mem Neg.neg hx)⟩
  have iJ6 : Disjoint W (Neg.neg '' W) := by
    apply disjoint_left.mpr
    rintro x hx ⟨y, hy, rfl⟩
    exact disjoint_left.mp hUV hx.1 hy.2
  have hpre : IsOpen (b.source ∩ b ⁻¹' W) :=
    b.continuousOn.isOpen_inter_preimage b.open_source hW
  have cQ : closedBall (0 : E3) 1 ⊆ b.source ∩ b ⁻¹' W :=
    fun x hx => ⟨hs hx, hKW (mem_image_of_mem b hx)⟩
  obtain ⟨δ, hδ, ddT⟩ := (isCompact_closedBall (0 : E3) 1).exists_cthickening_subset_open
    hpre cQ
  rw [cthickening_closedBall hδ.le zero_le_one] at ddT
  refine ⟨δ + 1, by linarith, ddT.trans inter_subset_left, ?_⟩
  have himage : b '' closedBall 0 (δ + 1) ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact (ddT hx).2
  exact iJ6.mono himage (image_mono himage)
theorem qB9
    (b : Qe E3 vG)
    (hs : closedBall 0 1 ⊆ b.source)
    (hdis : Disjoint (b '' closedBall 0 1) (Neg.neg '' (b '' closedBall 0 1))) :
    ∃ δ : ℝ, 0 < δ ∧ closedBall 0 (Real.exp (2 * δ)) ⊆ b.source ∧
      Disjoint (b '' closedBall 0 (Real.exp (2 * δ)))
        (Neg.neg '' (b '' closedBall 0 (Real.exp (2 * δ)))) := by
  obtain ⟨R, hR, hsR, gPq⟩ := z24 b hs hdis
  let δ := Real.log R / 2
  have hδ : 0 < δ := half_pos (Real.log_pos hR)
  have heq : Real.exp (2 * δ) = R := by
    rw [show 2 * δ = Real.log R by dsimp [δ]; ring]
    exact Real.exp_log (zero_lt_one.trans hR)
  exact ⟨δ, hδ, heq.symm ▸ hsR, heq.symm ▸ gPq⟩
end PoincareMT.bUE
end
section
noncomputable section
open Set Metric
open scoped unitInterval
open Poincare.Topology
universe u
namespace PoincareMT.Topology.a41
variable {E : Type u} [Qd E]
private def d02 (d b : ℝ) : ℝ := max 1 (max d b)⁻¹
private theorem rOq (d b : ℝ) : 1 ≤ d02 d b :=
  le_max_left _ _
private theorem ac5Q {d b : ℝ} (hd : 0 < d) (hb : b ≤ 1) :
    d02 d b * b ≤ 1 := by
  by_cases hb0 : 0 ≤ b
  · rw [d02, max_mul_of_nonneg _ _ hb0, one_mul]
    exact max_le hb ((inv_mul_le_one₀ (hd.trans_le (le_max_left _ _))).mpr
      (le_max_right _ _))
  · have ha := (zero_lt_one.trans_le (rOq d b)).le
    exact (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge hb0)).trans zero_le_one
private theorem ac5R {d b : ℝ} (hd : 0 < d) (hb : b ≤ 1) :
    1 ≤ d02 d b * d ∨ d02 d b * b = 1 := by
  by_cases hdb : b ≤ d
  · left
    have h := mul_le_mul_of_nonneg_right
      (le_max_right 1 (max d b)⁻¹) hd.le
    rw [max_eq_left hdb, inv_mul_cancel₀ hd.ne'] at h
    simpa only [d02, max_eq_left hdb] using h
  · right
    have hbd : d < b := lt_of_not_ge hdb
    have hb0 := hd.trans hbd
    rw [d02, max_eq_right hbd.le,
      max_eq_right ((one_le_inv₀ hb0).mpr hb), inv_mul_cancel₀ hb0.ne']
private theorem ac5S (d : ℝ) : d02 d 1 = 1 := by
  rw [d02, max_eq_left]
  exact (inv_le_one₀ (zero_lt_one.trans_le (le_max_right _ _))).mpr (le_max_right _ _)
def ekA (c R : ℝ) (hR : 0 < R) :
    C(({((0 : E), c)}ᶜ : Set (E × ℝ)), ℝ) := by
  let q : E × ℝ := (0, c)
  have hd (y : ({q}ᶜ : Set (E × ℝ))) : 0 < ‖y.val - q‖ / R :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr y.property)) hR
  refine ⟨fun y => d02 (‖y.val - q‖ / R) (1 - y.val.2 / c), ?_⟩
  unfold d02
  apply continuous_const.max
  apply Continuous.inv₀
  · exact ((continuous_subtype_val.sub continuous_const).norm.div_const R).max
      (continuous_const.sub ((continuous_snd.comp continuous_subtype_val).div_const c))
  · intro y
    exact (hd y |>.trans_le (le_max_left _ _)).ne'
theorem nmN (c R : ℝ) (hR : 0 < R)
    (y : ({((0 : E), c)}ᶜ : Set (E × ℝ))) :
    1 ≤ ekA c R hR y := rOq _ _
variable [Qk ℝ E]
def diC (c R : ℝ) (hR : 0 < R) :
    C(unitInterval × ({((0 : E), c)}ᶜ : Set (E × ℝ)), E × ℝ) :=
  ⟨fun p => (0, c) +
      AffineMap.lineMap (ekA c R hR p.2) 1 (p.1 : ℝ) •
        (p.2.val - (0, c)), by
    have ha : Qj (fun p : unitInterval × ({((0 : E), c)}ᶜ : Set (E × ℝ)) =>
        AffineMap.lineMap (ekA c R hR p.2) 1 (p.1 : ℝ)) := by
      simp only [AffineMap.lineMap_apply_ring]
      fun_prop
    exact continuous_const.add
      (ha.smul ((continuous_subtype_val.comp continuous_snd).sub continuous_const))⟩
omit [Qk ℝ E] in
private theorem kwa (c R : ℝ) (hR : 0 < R)
    (s : unitInterval) (y : ({((0 : E), c)}ᶜ : Set (E × ℝ))) :
    AffineMap.lineMap (ekA c R hR y) 1 (s : ℝ) ∈
      Icc 1 (ekA c R hR y) := by
  exact (convex_Icc _ _).lineMap_mem
    ⟨nmN c R hR y, le_rfl⟩
    ⟨le_rfl, nmN c R hR y⟩ s.property
theorem rOr (c R : ℝ) (hR : 0 < R)
    (s : unitInterval) (y : ({((0 : E), c)}ᶜ : Set (E × ℝ))) :
    diC c R hR (s, y) ≠ (0, c) := by
  have ha := zero_lt_one.trans_le (kwa c R hR s y).1
  intro h
  have hzero : AffineMap.lineMap (ekA c R hR y) 1 (s : ℝ) •
      (y.val - ((0 : E), c)) = 0 := by
    exact add_left_cancel (h.trans (add_zero ((0 : E), c)).symm)
  exact (sub_ne_zero.mpr y.property) ((smul_eq_zero.mp hzero).resolve_left ha.ne')
theorem rOs (c R : ℝ) (hR : 0 < R)
    (y : ({((0 : E), c)}ᶜ : Set (E × ℝ))) :
    diC c R hR (1, y) = y.val := by
  change (0, c) + AffineMap.lineMap (ekA c R hR y) 1 (1 : ℝ) •
    (y.val - (0, c)) = y.val
  rw [AffineMap.lineMap_apply_one, one_smul, add_sub_cancel]
theorem nmO (c R : ℝ) (hR : 0 < R)
    (s : unitInterval) (y : ({((0 : E), c)}ᶜ : Set (E × ℝ))) (hy : y.val.2 = 0) :
    diC c R hR (s, y) = y.val := by
  have hs : ekA c R hR y = 1 := by
    change d02 _ (1 - y.val.2 / c) = 1
    rw [hy, zero_div, sub_zero, ac5S]
  change (0, c) + AffineMap.lineMap (ekA c R hR y) 1 (s : ℝ) •
    (y.val - (0, c)) = y.val
  rw [hs, AffineMap.lineMap_same, AffineMap.const_apply, one_smul, add_sub_cancel]
theorem rOt (c R : ℝ) (hc : c ≠ 0) (hR : 0 < R)
    (s : unitInterval) (y : ({((0 : E), c)}ᶜ : Set (E × ℝ)))
    (hy : 0 ≤ y.val.2 / c) : 0 ≤ (diC c R hR (s, y)).2 / c := by
  let a := AffineMap.lineMap (ekA c R hR y) 1 (s : ℝ)
  let b := 1 - y.val.2 / c
  have hd : 0 < ‖y.val - ((0 : E), c)‖ / R :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr y.property)) hR
  have hbound : a * b ≤ 1 := by
    by_cases hb : 0 ≤ b
    · exact (mul_le_mul_of_nonneg_right
        (kwa c R hR s y).2 hb).trans
          (ac5Q hd (by linarith))
    · exact (mul_nonpos_of_nonneg_of_nonpos
        (zero_le_one.trans (kwa c R hR s y).1)
        (le_of_not_ge hb)).trans zero_le_one
  have he : (diC c R hR (s, y)).2 / c = 1 - a * b := by
    change (c + a * (y.val.2 - c)) / c = 1 - a * b
    dsimp [b]
    field_simp [hc]
    ring
  rw [he]
  linarith
theorem rOu (c R : ℝ) (hc : c ≠ 0) (hR : 0 < R)
    (y : ({((0 : E), c)}ᶜ : Set (E × ℝ))) (hy : 0 ≤ y.val.2 / c) :
    (diC c R hR (0, y)).2 = 0 ∨
      R ≤ ‖diC c R hR (0, y) - (0, c)‖ := by
  let a := ekA c R hR y
  have hd : 0 < ‖y.val - ((0 : E), c)‖ / R :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr y.property)) hR
  rcases ac5R hd (show 1 - y.val.2 / c ≤ 1 by linarith) with hn | hz
  · right
    change R ≤ ‖((0 : E), c) + AffineMap.lineMap a 1 (0 : ℝ) •
      (y.val - (0, c)) - (0, c)‖
    rw [AffineMap.lineMap_apply_zero, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (zero_le_one.trans (nmN c R hR y))]
    change 1 ≤ a * (‖y.val - ((0 : E), c)‖ / R) at hn
    rw [← mul_div_assoc] at hn
    simpa only [one_mul] using (le_div_iff₀ hR).mp hn
  · left
    change c + AffineMap.lineMap a 1 (0 : ℝ) * (y.val.2 - c) = 0
    rw [AffineMap.lineMap_apply_zero]
    have hz' : a * (1 - y.val.2 / c) = 1 := hz
    field_simp [hc] at hz'
    nlinarith
theorem rOv (c R : ℝ) (hR : 0 < R)
    (K : Set (E × ℝ)) (hK : Convex ℝ K) (hq : ((0 : E), c) ∈ K)
    (s : unitInterval) (y : ({((0 : E), c)}ᶜ : Set (E × ℝ))) (hy : y.val ∉ K) :
    diC c R hR (s, y) ∉ K :=
  rOw K hK (0, c) hq y.val hy _
    (kwa c R hR s y).1
end PoincareMT.Topology.a41
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace Filter PoincareMT
open scoped Manifold ContDiff Topology
namespace Poincare
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type*} [Qb M] [Qi E3 M]
private theorem rWv (A : Opens M)
    (F : Qh CylModel (𝓡 3) e8 A ∞) :
    ∃ a : Qe e8 M,
      a.source = univ ∧ a.target = (A : Set M) ∧
      Qg CylModel (𝓡 3) ∞ a a.source ∧
      Qg (𝓡 3) CylModel ∞ a.symm a.target ∧
      ∀ p : e8, a p = (F p : M) := by
  let : Nonempty aZ :=
    (NormedSpace.sphere_nonempty.mpr (zero_le_one : (0 : ℝ) ≤ 1)).coe_sort
  let : Nonempty A := F.toEquiv.symm.nonempty
  let i : Qe A M := A.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  have hi : Qg (𝓡 3) (𝓡 3) ∞ i.symm i.target := by
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff A i.symm i.target x).mp
    apply contMDiffWithinAt_id.congr
    · intro y hy
      exact i.right_inv hy
    · exact i.right_inv hx
  let a := F.toHomeomorph.toOpenPartialHomeomorph.trans i
  have has : a.source = univ := by simp [a, i]
  have hat : a.target = (A : Set M) := by simp [a, i]
  refine ⟨a, has, hat, ?_, ?_, fun _ => rfl⟩
  · exact contMDiff_subtype_val.comp_contMDiffOn
      (F.contMDiff.contMDiffOn.mono inter_subset_left)
  · exact F.symm.contMDiff.comp_contMDiffOn (hi.mono inter_subset_left)
theorem adsR
    (U A B : Opens M) {K : Set M} (hK : IsClosed K) (hKU : K ⊆ U)
    (hAU : (A : Set M) ⊆ U) (hAB : (A : Set M) ⊆ B)
    (abY : (U : Set M) \ K ⊆ A)
    (F : Qh CylModel (𝓡 3) e8 A ∞)
    (G : Qh CylModel (𝓡 3) e8 B ∞)
    (gDe : ∀ p : e8, (F p : M) ∈ K ↔ p.2 ≤ 0)
    (bCT : ∀ p : e8, (G p : M) ∈ K ↔ p.2 ≤ 0)
    (cW : frontier K = range (fun q : aZ => (F (q, 0) : M)))
    {r : ℝ} (hr : 0 < r)
    (hagree : ∀ p : e8, |p.2| < r → (F p : M) = G p) :
    ∃ D : Qh (𝓡 3) (𝓡 3) U (↥(U ⊔ B)) ∞,
      (∀ x : U, (x : M) ∈ K → (D x : M) = x) ∧
      ∀ p : e8, 0 < p.2 →
        ∀ x : U, (x : M) = F p → (D x : M) = G p := by
  obtain ⟨a, has, hat, ha, hai, hav⟩ := rWv A F
  obtain ⟨b, hbs, hbt, hb, hbi, hbv⟩ := rWv B G
  let e := a.symm.trans' b (has.trans hbs.symm)
  have hes : e.source = (A : Set M) := hat
  have het : e.target = (B : Set M) := hbt
  have he : Qg (𝓡 3) (𝓡 3) ∞ e e.source :=
    hb.comp hai (fun x hx => hbs.symm ▸ mem_univ _)
  have hei : Qg (𝓡 3) (𝓡 3) ∞ e.symm e.target :=
    ha.comp hbi (fun x hx => has.symm ▸ mem_univ _)
  have heap (p : e8) : e (a p) = b p := by
    change b (a.symm (a p)) = b p
    rw [a.left_inv (has.symm ▸ mem_univ p)]
  have kH (x : M) (hx : x ∈ e.source) : e x ∈ K ↔ x ∈ K := by
    have hax : a (a.symm x) = x := a.right_inv hx
    rw [← hax, heap, hav, hbv, gDe, bCT]
  let N := a '' {p : e8 | |p.2| < r}
  have hN : IsOpen N := a.isOpen_image_of_subset_source
    (isOpen_lt continuous_snd.abs continuous_const) (by rw [has]; exact subset_univ _)
  have hNs : N ⊆ e.source := by
    rintro x ⟨p, _, rfl⟩
    exact a.map_source (has.symm ▸ mem_univ p)
  have heN : EqOn e id N := by
    rintro x ⟨p, hp, rfl⟩
    rw [heap, hbv, hav]
    exact (hagree p hp).symm
  have hiN : EqOn e.symm id N := by
    intro x hx
    have h := e.left_inv (hNs hx)
    rwa [heN hx] at h
  have hfN : frontier K ⊆ N := by
    rw [cW]
    rintro x ⟨q, rfl⟩
    exact ⟨(q, 0), by simpa using hr, hav _⟩
  obtain ⟨D, hD, _, hDK⟩ := z0X
    U (U ⊔ B) hK hKU (fun x hx => Or.inl (hKU hx)) e
    (fun x hx => hes.symm ▸ abY hx)
    (by
      rintro x ⟨hxU | hxB, hxK⟩
      · exact het.symm ▸ hAB (abY ⟨hxU, hxK⟩)
      · exact het.symm ▸ hxB)
    (hes ▸ hAU) (fun x hx => Or.inr (het ▸ hx)) he hei kH
    (fun x hx => Filter.eventuallyEq_of_mem (hN.mem_nhds (hfN hx)) heN)
    (fun x hx => Filter.eventuallyEq_of_mem (hN.mem_nhds (hfN hx)) hiN)
  refine ⟨D, hDK, ?_⟩
  intro p hp x hx
  have hxK : (x : M) ∉ K := fun h => (not_le_of_gt hp) ((gDe p).mp (hx ▸ h))
  rw [hD x, if_neg hxK, hx, ← hav, heap, hbv]
end Poincare
end
end
section
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qi (Qa ℝ (Fin 3)) M]
  [Qn (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M]
abbrev auS :=
  {x : Qa ℝ (Fin 2) // x ∈ Metric.sphere (0 : Qa ℝ (Fin 2)) 1}
structure ae2 (U : Set M) where
  homeomorph : (aZ × Set.Ioo (0 : ℝ) 1) ≃ₜ U
  coordinate : e8 → M
  aLn : ∀ z : aZ × Set.Ioo (0 : ℝ) 1,
    homeomorph z = coordinate (z.1, (z.2 : ℝ))
  av5 : Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate
    (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)
  inverse : M → e8
  auh : ∀ x ∈ U, inverse x ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1
  tA : Set.LeftInvOn inverse coordinate (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)
  z7 : Set.LeftInvOn coordinate inverse U
  yF : Qg (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ inverse U
def ae2.tail {U : Set M} (T : ae2 U)
    (side : Bool) (a : ℝ) : Set M :=
  T.coordinate '' (Set.univ ×ˢ if side then Set.Ioo a 1 else Set.Ioo 0 a)
def ae2.asu {U : Set M} (T : ae2 U) : Set M :=
  T.coordinate '' (Set.univ ×ˢ ({1 / 2} : Set ℝ))
def at2 (U S₀ S₁ : Set M) : Prop :=
  ∃ H : ℝ × aZ → M,
    Qg (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun z ↦ H (t, z)) ∧
        Set.range (fun z ↦ H (t, z)) ⊆ U) ∧
    Set.range (fun z ↦ H (0, z)) = S₀ ∧ Set.range (fun z ↦ H (1, z)) = S₁
structure dcw where
  carrier : Type u
  bXs : Qb carrier
  fj9 : Qi (Qa ℝ (Fin 3)) carrier
  fka : Qn (𝓡 3) ∞ carrier
  projection : carrier → auS
  cSw : Qj projection
  dGF : Function.Surjective projection
  a12 : Qf (𝓡 3) (𝓡 1) ∞ projection
  dTl : ∀ b : auS, ∃ U : Set auS,
    IsOpen U ∧ b ∈ U ∧
      ∃ f : carrier → aZ × auS,
      ∃ g : aZ × auS → carrier,
        f '' (projection ⁻¹' U) = Set.univ ×ˢ U ∧
        Set.LeftInvOn g f (projection ⁻¹' U) ∧
        Set.LeftInvOn f g (Set.univ ×ˢ U) ∧
        Qg (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ f (projection ⁻¹' U) ∧
        Qg ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ g (Set.univ ×ˢ U) ∧
        ∀ x ∈ projection ⁻¹' U, (f x).2 = projection x
end PoincareMT
end
section
open Poincare.Manifold.kG.Plane
open Set Function
open scoped ContDiff Manifold
namespace PoincareMT.M25.abJ
theorem adly
    (F : ℝ → ((ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)))
    (hF : Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2))
    (hFi : Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (F p.1).symm p.2))
    {K : Set (ℝ × ℝ)} (hK : Ql K)
    (hfix : ∀ z x, x ∉ K → F z x = x)
    (mJ : ∀ z u : ℝ, (F z (u, 0)).2 = 0)
    (rP : ∀ z, z ≤ 0 ∨ 1 ≤ z → ∀ u : ℝ, F z (u, 0) = (u, 0)) :
    ∃ C : ℝ → ((ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)),
      Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => C p.1 p.2) ∧
      Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (C p.1).symm p.2) ∧
      (∀ z u : ℝ, C z (F z (u, 0)) = (u, 0)) ∧
      (∀ z, (∀ u : ℝ, F z (u, 0) = (u, 0)) → ∀ x, C z x = x) ∧
      (∀ z x, (C z x).2 = x.2) ∧
      (∀ z x, (C z x).1 =
        cKZ (fun u => ((F z).symm (u, 0)).1)
          (Real.smoothTransition (2 - x.2 ^ 2)) x.1) ∧
      (∃ Q : Set (ℝ × ℝ), Ql Q ∧
        ∀ z x, x ∉ Q → C z x = x ∧ (C z).symm x = x) ∧
      ∀ z, Qo (fun x => C z x - x) ∧
        Qo (fun x => (C z).symm x - x) := by
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_lt
  let φ : ℝ → ℝ → ℝ := fun z u => (F z (u, 0)).1
  let ψ : ℝ → ℝ → ℝ := fun z u => ((F z).symm (u, 0)).1
  have hφ : Qc ℝ ∞ (fun p : ℝ × ℝ => φ p.1 p.2) :=
    (hF.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).fst
  have hψ : Qc ℝ ∞ (fun p : ℝ × ℝ => ψ p.1 p.2) :=
    (hFi.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).fst
  have gVX (z u : ℝ) : F z (u, 0) = (φ z u, 0) := Prod.ext rfl (mJ z u)
  have htail (z u : ℝ) (hu : u ≤ -R ∨ R ≤ u) :
      φ z u = u ∧ ψ z u = u := by
    have hout : (u, (0 : ℝ)) ∉ K := by
      intro hm
      have hh : |u| < R := by simpa using hbound (u, 0) hm
      rcases hu with hu | hu
      · linarith [(abs_lt.mp hh).1]
      · linarith [(abs_lt.mp hh).2]
    have hh := hfix z (u, 0) hout
    have hhi := congrArg (F z).symm hh
    exact ⟨congrArg Prod.fst hh, congrArg Prod.fst (by
      simpa only [Diffeomorph.symm_apply_apply] using hhi.symm)⟩
  have hleft (z : ℝ) : LeftInverse (ψ z) (φ z) := by
    intro u
    have hh := congrArg Prod.fst ((F z).symm_apply_apply (u, 0))
    rw [gVX] at hh
    exact hh
  have hsurj (z : ℝ) : Surjective (φ z) :=
    f3u
      (hφ.continuous.comp (continuous_const.prodMk continuous_id)) (-R) R
      (fun u hu => (htail z u hu).1)
  have hright (z : ℝ) : LeftInverse (φ z) (ψ z) := by
    intro v
    obtain ⟨u, rfl⟩ := hsurj z v
    rw [hleft z u]
  have mo (z u : ℝ) : 0 < deriv (ψ z) u := by
    have hψz : Qc ℝ ∞ (ψ z) := hψ.comp (contDiff_const.prodMk contDiff_id)
    have hφz : Qc ℝ ∞ (φ z) := hφ.comp (contDiff_const.prodMk contDiff_id)
    have hmono : StrictMono (ψ z) := by
      rcases hψz.continuous.strictMono_of_inj (hright z).injective with hm | ha
      · exact hm
      · have hh := ha (show R < R + 1 by linarith)
        rw [(htail z R (Or.inr le_rfl)).2,
          (htail z (R + 1) (Or.inr (by linarith))).2] at hh
        linarith
    have hne : deriv (ψ z) u ≠ 0 := by
      intro hz
      have hdφ := (hφz.differentiable (by simp) (ψ z u)).hasDerivAt
      have hdψ := (hψz.differentiable (by simp) u).hasDerivAt
      have hh := hdφ.comp u hdψ
      have heq : φ z ∘ ψ z = id := funext (hright z)
      rw [heq, hz, mul_zero] at hh
      have hbad := hh.deriv
      norm_num at hbad
    exact lt_of_le_of_ne hmono.monotone.deriv_nonneg (Ne.symm hne)
  let ρ : ℝ → ℝ := fun y => Real.smoothTransition (2 - y ^ 2)
  have hρ : Qc ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have cKt (y : ℝ) : ρ y ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have eAL (y : ℝ) (hy : y ≤ -2 ∨ 2 ≤ y) : ρ y = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    rcases hy with hy | hy <;> nlinarith [sq_nonneg (y + 2), sq_nonneg (y - 2)]
  have hρ0 : ρ 0 = 1 := by norm_num [ρ, Real.smoothTransition.one_of_one_le]
  let f : (ℝ × ℝ) × ℝ → ℝ := fun p => ψ p.1.1 p.2
  let τ : ℝ × ℝ → ℝ := fun p => ρ p.2
  have hf : Qc ℝ ∞ f :=
    hψ.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hτ : Qc ℝ ∞ τ := hρ.comp contDiff_snd
  have hfpos (p : ℝ × ℝ) (u : ℝ) : 0 < deriv (fun v => f (p, v)) u :=
    mo p.1 u
  have i67 (p : ℝ × ℝ) (u : ℝ) (hu : u ≤ -R ∨ R ≤ u) : f (p, u) = u :=
    (htail p.1 u hu).2
  let J := rUs hf hτ (fun p => cKt p.2) hfpos
    (-R) R i67
  let B : (ℝ × (ℝ × ℝ)) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).trans
        (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm
  let D := (B.toDiffeomorph.trans J).trans B.toDiffeomorph.symm
  have hD (p : ℝ × (ℝ × ℝ)) :
      D p = (p.1, (cKZ (ψ p.1) (ρ p.2.2) p.2.1, p.2.2)) := rfl
  have dZm (z : ℝ) (hz : ∀ u : ℝ, F z (u, 0) = (u, 0)) (u : ℝ) : ψ z u = u := by
    have hh := congrArg (F z).symm (hz u)
    have he : (F z).symm (u, 0) = (u, 0) := by
      simpa only [Diffeomorph.symm_apply_apply] using hh.symm
    exact congrArg Prod.fst he
  have hcompact : Qo (fun p => D p - p) := by
    apply HasCompactSupport.intro
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
        Ql (Icc (0 : ℝ) 1 ×ˢ (Icc (-R) R ×ˢ Icc (-2 : ℝ) 2)))
    intro p hp
    apply sub_eq_zero.mpr
    rw [hD]
    suffices hh : cKZ (ψ p.1) (ρ p.2.2) p.2.1 = p.2.1 by
      rw [hh]
    by_cases hz : p.1 ∈ Icc (0 : ℝ) 1
    · by_cases hu : p.2.1 ∈ Icc (-R) R
      · have hy : p.2.2 ≤ -2 ∨ 2 ≤ p.2.2 := by
          by_contra hn
          push Not at hn
          exact hp ⟨hz, hu, hn.1.le, hn.2.le⟩
        rw [eAL _ hy, zEl]
      · apply j6O
        apply (htail p.1 p.2.1 _).2
        by_contra hn
        push Not at hn
        exact hu ⟨hn.1.le, hn.2.le⟩
    · apply j6O
      apply dZm _ (rP _ _)
      by_contra hn
      push Not at hn
      exact hz ⟨hn.1.le, hn.2.le⟩
  obtain ⟨C, hC, _, hCs, hCi, hQ, hsupport⟩ :=
    j5x D (fun p => by rw [hD]) hcompact
  have oA (z : ℝ) (x : ℝ × ℝ) :
      C z x = (cKZ (ψ z) (ρ x.2) x.1, x.2) := by
    rw [hC, hD]
  refine ⟨C, hCs, hCi, ?_, ?_, ?_, ?_, hQ, hsupport⟩
  · intro z u
    rw [gVX, oA, hρ0, zEm, hleft z u]
  · intro z hz x
    rw [oA, j6O (dZm z hz x.1)]
  · intro z x
    rw [oA]
  · intro z x
    exact congrArg Prod.fst (oA z x)
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set Function
open scoped ContDiff Manifold Topology
namespace PoincareMT.M25.abJ
theorem adlJ (c : ℝ × ℝ → ℝ)
    (hc : Qc ℝ ∞ c) (hcompact : Qo (fun p => c p - 1))
    {m M : ℝ} (hm : 0 < m) (hbound : ∀ p, m ≤ c p ∧ c p ≤ M) :
    ∃ V : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ),
      Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => V p.1 p.2) ∧
      Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (V p.1).symm p.2) ∧
      (∀ z x, (V z x).1 = x.1) ∧
      (∀ z x, |x.2| ≤ 1 → V z x = (x.1, c (z, x.1) * x.2)) ∧
      (∀ z x, c (z, x.1) = 1 → V z x = x) ∧
      ∃ Q : Set (ℝ × ℝ), Ql Q ∧
        ∀ z x, x ∉ Q → V z x = x ∧ (V z).symm x = x := by
  obtain ⟨R, _, J, _, iJ, htail, hunit, η, _, oA⟩ :=
    adkN c hc hm hbound
  let B := (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm
  let D := (B.toDiffeomorph.trans J).trans B.toDiffeomorph.symm
  have hD (p : ℝ × (ℝ × ℝ)) :
      D p = (p.1, (p.2.1, p.2.2 + (c (p.1, p.2.1) - 1) * η p.2.2)) := by
    change B.symm (J ((p.1, p.2.1), p.2.2)) = _
    rw [oA]
    rfl
  have fVe (p : ℝ × (ℝ × ℝ)) (hp : |p.2.2| ≤ 1) :
      D p = (p.1, (p.2.1, c (p.1, p.2.1) * p.2.2)) := by
    change B.symm (J ((p.1, p.2.1), p.2.2)) = _
    rw [iJ _ _ hp]
    rfl
  have bMb (p : ℝ × (ℝ × ℝ)) (hp : R ≤ |p.2.2|) : D p = p := by
    change B.symm (J ((p.1, p.2.1), p.2.2)) = _
    rw [htail _ _ hp]
    rfl
  have jOR (p : ℝ × (ℝ × ℝ)) (hp : c (p.1, p.2.1) = 1) : D p = p := by
    change B.symm (J ((p.1, p.2.1), p.2.2)) = _
    rw [hunit _ hp]
    rfl
  obtain ⟨K, hK, a0F⟩ := exists_compact_iff_hasCompactSupport.mpr hcompact
  have hsupport : Qo (fun p => D p - p) := by
    apply HasCompactSupport.intro
      ((hK.prod isCompact_Icc).image B.symm.continuous :
        Ql (B.symm '' (K ×ˢ Icc (-R) R)))
    intro p hp
    apply sub_eq_zero.mpr
    by_cases hk : (p.1, p.2.1) ∈ K
    · apply bMb
      by_contra hy
      exact hp ⟨((p.1, p.2.1), p.2.2),
        ⟨hk, abs_le.mp (lt_of_not_ge hy).le⟩, rfl⟩
    · exact jOR p (sub_eq_zero.mp (a0F _ hk))
  obtain ⟨V, hV, _, hVs, hVi, hQ, _⟩ :=
    j5x D (fun p => by rw [hD]) hsupport
  refine ⟨V, hVs, hVi, ?_, ?_, ?_, hQ⟩
  · intro z x
    rw [hV, hD]
  · intro z x hx
    rw [hV, fVe (z, x) hx]
  · intro z x hx
    rw [hV, jOR (z, x) hx]
theorem adlK (a : ℝ × ℝ → ℝ)
    (ha : Qc ℝ ∞ a) (hcompact : Qo a) :
    ∃ r : ℝ, 0 < r ∧ ∃ W : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ),
      Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => W p.1 p.2) ∧
      Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (W p.1).symm p.2) ∧
      (∀ z x, (W z x).2 = x.2) ∧
      (∀ z x, |x.2| ≤ r → W z x = (x.1 + a (z, x.1) * x.2, x.2)) ∧
      (∀ z x, a (z, x.1) = 0 → W z x = x) ∧
      ∃ Q : Set (ℝ × ℝ), Ql Q ∧
        ∀ z x, x ∉ Q → W z x = x ∧ (W z).symm x = x := by
  let A : ℝ × ℝ → ℝ := fun p => fderiv ℝ a p (0, 1)
  have hA : Qc ℝ ∞ A :=
    (ha.fderiv_right (by simp) : ContDiff ℝ ∞ (fderiv ℝ a)).clm_apply contDiff_const
  obtain ⟨C, hC⟩ := (hcompact.fderiv_apply ℝ (0, 1)).exists_bound_of_continuous
    hA.continuous
  let B := max C 0 + 1
  have hB : 0 < B := by dsimp [B]; linarith [le_max_right C 0]
  have hAB (p : ℝ × ℝ) : |A p| ≤ B := by
    have hh := hC p
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (by dsimp [B]; linarith [le_max_left C 0])
  let r := 1 / (4 * (B + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have aDn : r * (4 * (B + 1)) = 1 := one_div_mul_cancel (by positivity)
  have cQ : B * (2 * r) < 1 := by nlinarith
  let ζ : ℝ → ℝ := fun y => y * Real.smoothTransition (2 - (y / r) ^ 2)
  have hζ : Qc ℝ ∞ ζ := contDiff_id.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_id.div_const r).pow 2)))
  have adlL (y : ℝ) (hy : |y| ≤ r) : ζ y = y := by
    have hq : |y / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr]
      exact (div_le_iff₀ hr).mpr (by simpa using hy)
    have hh := abs_le.mp hq
    have hone : Real.smoothTransition (2 - (y / r) ^ 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (by linarith : 0 ≤ y / r + 1)])
    simp only [ζ, hone, mul_one]
  have rUv (y : ℝ) (hy : 2 * r ≤ |y|) : ζ y = 0 := by
    have hq : 2 ≤ |y / r| := by
      rw [abs_div, abs_of_pos hr]
      exact (le_div_iff₀ hr).mpr hy
    have hzero : Real.smoothTransition (2 - (y / r) ^ 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by
        nlinarith [sq_abs (y / r), mul_nonneg (sub_nonneg.mpr hq)
          (by positivity : 0 ≤ |y / r| + 2)])
    simp only [ζ, hzero, mul_zero]
  have iVy (y : ℝ) : |ζ y| ≤ 2 * r := by
    by_cases hy : 2 * r ≤ |y|
    · rw [rUv y hy, abs_zero]
      positivity
    · calc
        |ζ y| = |y| * Real.smoothTransition (2 - (y / r) ^ 2) := by
          dsimp only [ζ]
          rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        _ ≤ |y| * 1 := mul_le_mul_of_nonneg_left
          (Real.smoothTransition.le_one _) (abs_nonneg _)
        _ ≤ 2 * r := by simpa using (lt_of_not_ge hy).le
  let f : (ℝ × ℝ) × ℝ → ℝ := fun p => p.2 + a (p.1.1, p.2) * ζ p.1.2
  have hf : Qc ℝ ∞ f := contDiff_snd.add
    ((ha.comp (contDiff_fst.fst.prodMk contDiff_snd)).mul (hζ.comp contDiff_fst.snd))
  have hd (p : ℝ × ℝ) (x : ℝ) : Qu (fun u => f (p, u))
      (1 + A (p.1, x) * ζ p.2) x := by
    have ha' : Qu (fun u => a (p.1, u)) (A (p.1, x)) x :=
      (ha.differentiable (by simp) (p.1, x)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x p.1).prodMk (hasDerivAt_id x))
    exact (hasDerivAt_id x).add (ha'.mul_const (ζ p.2))
  have hpos (p : ℝ × ℝ) (x : ℝ) : 0 < deriv (fun u => f (p, u)) x := by
    rw [(hd p x).deriv]
    have hh : |A (p.1, x) * ζ p.2| < 1 := calc
      _ = |A (p.1, x)| * |ζ p.2| := abs_mul _ _
      _ ≤ B * (2 * r) := mul_le_mul (hAB _) (iVy _) (abs_nonneg _) hB.le
      _ < 1 := cQ
    linarith [(abs_lt.mp hh).1]
  obtain ⟨K, hK, a0F⟩ := exists_compact_iff_hasCompactSupport.mpr hcompact
  obtain ⟨L, _, biT⟩ := hK.isBounded.exists_pos_norm_lt
  have htail (p : ℝ × ℝ) (x : ℝ) (hx : x ≤ -L ∨ L ≤ x) : f (p, x) = x := by
    have hxL : L ≤ |x| := by
      rcases hx with hx | hx
      · linarith [neg_le_abs x]
      · exact hx.trans (le_abs_self x)
    have hnot : (p.1, x) ∉ K := by
      intro hk
      have hh := (norm_snd_le (p.1, x)).trans_lt (biT _ hk)
      rw [Real.norm_eq_abs] at hh
      exact (not_lt_of_ge hxL) hh
    simp only [f, a0F _ hnot, zero_mul, add_zero]
  have hsurj (p : ℝ × ℝ) : Surjective (fun x => f (p, x)) :=
    f3u
      (hf.continuous.comp (continuous_const.prodMk continuous_id)) (-L) L (htail p)
  let J := ez5 hf hpos hsurj
  let U : (ℝ × (ℝ × ℝ)) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).trans
        (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm
  let D := (U.toDiffeomorph.trans J).trans U.toDiffeomorph.symm
  have hD (p : ℝ × (ℝ × ℝ)) :
      D p = (p.1, (p.2.1 + a (p.1, p.2.1) * ζ p.2.2, p.2.2)) := rfl
  let O : (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ) := fun p => (p.1.1, (p.1.2, p.2))
  have hO : Qj O := continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk continuous_snd)
  have hsupport : Qo (fun p => D p - p) := by
    apply HasCompactSupport.intro
      ((hK.prod isCompact_Icc).image hO : Ql (O '' (K ×ˢ Icc (-2 * r) (2 * r))))
    intro p hp
    apply sub_eq_zero.mpr
    rw [hD]
    by_cases hk : (p.1, p.2.1) ∈ K
    · have hy : 2 * r ≤ |p.2.2| := by
        by_contra hn
        have hh := abs_le.mp (lt_of_not_ge hn).le
        exact hp ⟨((p.1, p.2.1), p.2.2), ⟨hk, by simpa using hh⟩, rfl⟩
      simp only [rUv _ hy, mul_zero, add_zero, Prod.mk.eta]
    · simp only [a0F _ hk, zero_mul, add_zero, Prod.mk.eta]
  obtain ⟨W, hW, _, hWs, hWi, hQ, _⟩ :=
    j5x D (fun p => by rw [hD]) hsupport
  refine ⟨r, hr, W, hWs, hWi, ?_, ?_, ?_, hQ⟩
  · intro z x
    rw [hW, hD]
  · intro z x hx
    rw [hW, hD, adlL _ hx]
  · intro z x hx
    simp only [hW, hD, hx, zero_mul, add_zero, Prod.mk.eta]
private theorem rUw (b : ℝ → ℝ) (hb : Qc ℝ ∞ b) (u : ℝ) :
    Jb (fun x : ℝ × ℝ => b x.1 * x.2)
      (b u • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, 0) := by
  have hdb : Jb (fun x : ℝ × ℝ => b x.1)
      (fderiv ℝ (fun x : ℝ × ℝ => b x.1) (u, 0)) (u, 0) :=
    ((hb.comp contDiff_fst).differentiable (by simp) (u, (0 : ℝ))).hasFDerivAt
  simpa only [zero_smul, add_zero] using hdb.fun_mul (hasFDerivAt_snd :
    Jb (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, 0))
theorem adlD (a c : ℝ × ℝ → ℝ)
    (ha : Qc ℝ ∞ a) (hc : Qc ℝ ∞ c) (haK : Qo a)
    (hcK : Qo (fun p => c p - 1)) {m M : ℝ} (hm : 0 < m)
    (hbound : ∀ p, m ≤ c p ∧ c p ≤ M) :
    ∃ D : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ),
      Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => D p.1 p.2) ∧
      Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (D p.1).symm p.2) ∧
      (∀ z u, D z (u, 0) = (u, 0)) ∧
      (∀ z u w, fderiv ℝ (D z) (u, 0) w =
        (w.1 + a (z, u) * w.2, c (z, u) * w.2)) ∧
      (∀ z, (∀ u, a (z, u) = 0 ∧ c (z, u) = 1) → ∀ x, D z x = x) ∧
      ∃ Q : Set (ℝ × ℝ), Ql Q ∧
        ∀ z x, x ∉ Q → D z x = x ∧ (D z).symm x = x := by
  obtain ⟨V, hVs, hVi, _, dkB, hz6, QV, hQV, njS⟩ :=
    adlJ c hc hcK hm hbound
  obtain ⟨r, hr, W, hWs, hWi, _, gkK, aRb, QW, hQW, ggN⟩ :=
    adlK a ha haK
  have df6 (z u : ℝ) : W z (u, 0) = (u, 0) := by
    simpa using gkK z (u, 0) (by simpa using hr.le)
  have nr2 (z u : ℝ) : V z (u, 0) = (u, 0) := by
    simpa using dkB z (u, 0) (by norm_num)
  let D : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) := fun z => (W z).trans (V z)
  have hDs : Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => D p.1 p.2) :=
    hVs.comp (contDiff_fst.prodMk hWs)
  have hDi : Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (D p.1).symm p.2) :=
    hWi.comp (contDiff_fst.prodMk hVi)
  refine ⟨D, hDs, hDi, ?_, ?_, ?_, QV ∪ QW, hQV.union hQW, ?_⟩
  · intro z u
    change V z (W z (u, 0)) = _
    rw [df6, nr2]
  · intro z u w
    let AW := (ContinuousLinearMap.fst ℝ ℝ ℝ + a (z, u) •
      ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    let AV := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (c (z, u) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hWa : (W z : (ℝ × ℝ) → ℝ × ℝ) =ᶠ[𝓝 (u, 0)]
        (fun x => (x.1 + a (z, x.1) * x.2, x.2)) := by
      have hn : ∀ᶠ x : ℝ × ℝ in 𝓝 (u, 0), |x.2| < r :=
        (isOpen_lt continuous_snd.abs continuous_const).mem_nhds (by simpa using hr)
      filter_upwards [hn] with x hx
      exact gkK z x hx.le
    have hVa : (V z : (ℝ × ℝ) → ℝ × ℝ) =ᶠ[𝓝 (u, 0)]
        (fun x => (x.1, c (z, x.1) * x.2)) := by
      have hn : ∀ᶠ x : ℝ × ℝ in 𝓝 (u, 0), |x.2| < 1 :=
        (isOpen_lt continuous_snd.abs continuous_const).mem_nhds (by norm_num)
      filter_upwards [hn] with x hx
      exact dkB z x hx.le
    have hdW : fderiv ℝ (W z) (u, 0) = AW := by
      rw [hWa.fderiv_eq]
      exact ((hasFDerivAt_fst.add (rUw (fun x => a (z, x))
        (ha.comp (contDiff_const.prodMk contDiff_id)) u)).prodMk hasFDerivAt_snd).fderiv
    have hdV : fderiv ℝ (V z) (u, 0) = AV := by
      rw [hVa.fderiv_eq]
      exact (hasFDerivAt_fst.prodMk (rUw (fun x => c (z, x))
        (hc.comp (contDiff_const.prodMk contDiff_id)) u)).fderiv
    change fderiv ℝ ((V z) ∘ (W z)) (u, 0) w = _
    rw [fderiv_comp (u, 0) ((V z).contDiff.differentiable (by simp) _)
      ((W z).contDiff.differentiable (by simp) _), df6, hdW, hdV]
    simp [AW, AV, ContinuousLinearMap.comp_apply, smul_eq_mul]
  · intro z hz x
    change V z (W z x) = x
    rw [aRb z x (hz x.1).1, hz6 z x (hz x.1).2]
  · intro z x hx
    have hf : D z x = x := by
      change V z (W z x) = x
      rw [(ggN z x (fun h => hx (Or.inr h))).1,
        (njS z x (fun h => hx (Or.inl h))).1]
    refine ⟨hf, ?_⟩
    have hh := congrArg (D z).symm hf
    simpa only [(D z).symm_apply_apply] using hh.symm
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set Function
open scoped ContDiff Manifold
namespace PoincareMT.M25.abJ
theorem rUc
    (T : Qe
      ((ℝ × ℝ) × (ℝ × ℝ)) ((ℝ × ℝ) × (ℝ × ℝ)))
    {U K : Set (ℝ × ℝ)} (hK : Ql K) (hKU : K ⊆ U)
    {w A R : ℝ} (hA : 0 < A) (hAw : A < w) (_hR : 0 < R)
    (hsource : T.source = U ×ˢ {q : ℝ × ℝ | |q.2| < w})
    (apA : ∀ p, (T p).1 = p.1)
    (hT : Ja ℝ ∞ T T.source) (hInv : Ja ℝ ∞ T.symm T.target)
    (g : (ℝ × ℝ) × ℝ → ℝ) (hg : Qc ℝ ∞ g)
    (hbound : ∀ p, |g p| < A)
    (hzero : ∀ z u, z ∉ K ∨ R ≤ |u| → g (z, u) = 0) :
    ∃ F : (ℝ × ℝ) → ((ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)),
      Qc ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => F p.1 p.2) ∧
      Qc ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (F p.1).symm p.2) ∧
      (∃ Q : Set (ℝ × ℝ), Ql Q ∧
        ∀ z q, q ∉ Q → F z q = q ∧ (F z).symm q = q) ∧
      (∀ z, Qo (fun q => F z q - q) ∧
        Qo (fun q => (F z).symm q - q)) ∧
      (∀ z, (∀ u, g (z, u) = 0) → ∀ q, F z q = q ∧ (F z).symm q = q) ∧
      ∀ z ∈ U, ∀ u, F z (T (z, (u, 0))).2 = (T (z, (u, g (z, u)))).2 := by
  let r := (w - A) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have oT : A + r < w := by dsimp [r]; linarith
  obtain ⟨β, B, hB, hβ, hβ0, _, mpA, mpB⟩ := qoJ hr
  obtain ⟨n, hn⟩ := exists_nat_gt (B * A)
  have hn0 : (0 : ℝ) < n := (mul_pos hB hA).trans hn
  let d : (ℝ × ℝ) × ℝ → ℝ := fun p => g p / n
  have hd : Qc ℝ ∞ d := hg.div_const _
  have cID (p : (ℝ × ℝ) × ℝ) : |d p| < A / n := by
    rw [show |d p| = |g p| / n by simp only [d, abs_div, abs_of_pos hn0]]
    exact div_lt_div_of_pos_right (hbound p) hn0
  have cQ (p : (ℝ × ℝ) × ℝ) : B * |d p| < 1 := by
    calc
      B * |d p| < B * (A / n) := mul_lt_mul_of_pos_left (cID p) hB
      _ = B * A / n := by ring
      _ < 1 := (div_lt_iff₀ hn0).2 (by simpa only [one_mul] using hn)
  let C : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    K ×ˢ (Icc (-R) R ×ˢ Icc (-A - r) (A + r))
  have hC : Ql C := hK.prod (isCompact_Icc.prod isCompact_Icc)
  have hCs : C ⊆ T.source := by
    intro p hp
    rw [hsource]
    refine ⟨hKU hp.1, ?_⟩
    have hnormal : |p.2.2| ≤ A + r := abs_le.mpr ⟨by linarith [hp.2.2.1], hp.2.2.2⟩
    exact hnormal.trans_lt oT
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := T '' C
  have hS : Ql S := hC.image_of_continuousOn (T.continuousOn.mono hCs)
  have dNr : S ⊆ T.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact T.map_source (hCs hp)
  have rUg (p : (ℝ × ℝ) × (ℝ × ℝ)) (hp : p ∈ T.target) :
      (T.symm p).1 = p.1 := by
    simpa only [apA] using congrArg Prod.fst (T.right_inv hp)
  have hratio (k : ℕ) (hk : k ≤ n) : 0 ≤ (k : ℝ) / n ∧ (k : ℝ) / n ≤ 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg k) hn0.le
    · apply (div_le_iff₀ hn0).2
      simp only [one_mul]
      exact_mod_cast hk
  have hind : ∀ k : ℕ, k ≤ n →
      ∃ Φ : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₘ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)),
        (∀ p, (Φ p).1 = p.1 ∧ (Φ.symm p).1 = p.1) ∧
        (∀ p, p ∉ S → Φ p = p ∧ Φ.symm p = p) ∧
        (∀ z, (∀ u, g (z, u) = 0) → ∀ q, Φ (z, q) = (z, q) ∧
          Φ.symm (z, q) = (z, q)) ∧
        ∀ z ∈ U, ∀ u,
          Φ (T (z, (u, 0))) = T (z, (u, (k : ℝ) / n * g (z, u))) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Diffeomorph.refl 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) _ ∞,
        (fun _ => ⟨rfl, rfl⟩), (fun _ _ => ⟨rfl, rfl⟩),
        (fun _ _ _ => ⟨rfl, rfl⟩), ?_⟩
      intro z _ u
      simp only [Diffeomorph.coe_refl, id_eq, Nat.cast_zero, zero_div, zero_mul]
    | succ k ih =>
      intro hk
      have hkn : k ≤ n := by omega
      obtain ⟨Φ, i63, bJO, eYj, iGW⟩ := ih hkn
      let a : (ℝ × ℝ) × ℝ → ℝ := fun p => (k : ℝ) / n * g p
      have ha : Qc ℝ ∞ a := contDiff_const.mul hg
      have aHQ (p : (ℝ × ℝ) × ℝ) : |a p| ≤ A := by
        simp only [a, abs_mul, abs_of_nonneg (hratio k hkn).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hratio k hkn).2).trans (hbound p).le
      obtain ⟨D, hD, _, bMb, eYf⟩ := qr9
        β hβ hβ0 a d ha hd mpB cQ aHQ mpA
      let e : (((ℝ × ℝ) × ℝ) × ℝ) ≃ₘ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
        (ContinuousLinearEquiv.prodAssoc ℝ (ℝ × ℝ) ℝ ℝ).toDiffeomorph
      let L := e.symm.trans (D.trans e)
      have hL (p : (ℝ × ℝ) × (ℝ × ℝ)) :
          L p = (p.1, (p.2.1, p.2.2 + β (p.2.2 - a (p.1, p.2.1)) *
            d (p.1, p.2.1))) := by
        change e (D ((p.1, p.2.1), p.2.2)) = _
        rw [hD]
        rfl
      have adk1 (p : (ℝ × ℝ) × (ℝ × ℝ)) : (L p).1 = p.1 := by
        rw [hL]
      have cvR (p : (ℝ × ℝ) × (ℝ × ℝ)) (hp : p ∉ C) : L p = p := by
        by_cases hz : p.1 ∈ K
        · by_cases hu : p.2.1 ∈ Icc (-R) R
          · have hy : p.2.2 ∉ Icc (-A - r) (A + r) := fun hy => hp ⟨hz, hu, hy⟩
            have htail : p.2.2 ≤ -A - r ∨ A + r ≤ p.2.2 := by
              by_cases nW : -A - r ≤ p.2.2
              · exact Or.inr (lt_of_not_ge (fun hhi => hy ⟨nW, hhi⟩)).le
              · exact Or.inl (lt_of_not_ge nW).le
            change e (D ((p.1, p.2.1), p.2.2)) = p
            rw [bMb _ _ htail]
            rfl
          · have habs : R ≤ |p.2.1| := by
              by_contra hnR
              exact hu (by rcases abs_lt.mp (lt_of_not_ge hnR) with ⟨hl, hr⟩
                           exact ⟨hl.le, hr.le⟩)
            rw [hL]
            simp only [d, hzero p.1 p.2.1 (Or.inr habs), zero_div, mul_zero,
              add_zero, Prod.mk.eta]
        · rw [hL]
          simp only [d, hzero p.1 p.2.1 (Or.inl hz), zero_div, mul_zero,
            add_zero, Prod.mk.eta]
      have bZW (z : ℝ × ℝ) (hz : ∀ u, g (z, u) = 0) (q : ℝ × ℝ) :
          L (z, q) = (z, q) := by
        rw [hL]
        simp only [d, hz, zero_div, mul_zero, add_zero, Prod.mk.eta]
      obtain ⟨Ψ, hΨ, _, drU, mpv, _, _⟩ :=
        mpw T hT hInv L hC hCs cvR
      have rUh (p : (ℝ × ℝ) × (ℝ × ℝ)) : (Ψ p).1 = p.1 := by
        by_cases hp : p ∈ T.target
        · rw [hΨ p hp, apA, adk1, rUg p hp]
        · rw [drU p (fun h => hp (dNr h))]
      have adk2 (p : (ℝ × ℝ) × (ℝ × ℝ)) :
          (Ψ.symm p).1 = p.1 := by
        simpa only [Ψ.apply_symm_apply] using (rUh (Ψ.symm p)).symm
      have rUi (z : ℝ × ℝ) (hz : ∀ u, g (z, u) = 0) (q : ℝ × ℝ) :
          Ψ (z, q) = (z, q) := by
        by_cases hp : (z, q) ∈ T.target
        · have hpz : (T.symm (z, q)).1 = z := rUg (z, q) hp
          have hLp : L (T.symm (z, q)) = T.symm (z, q) := by
            have heq : T.symm (z, q) = (z, (T.symm (z, q)).2) := Prod.ext hpz rfl
            calc
              L (T.symm (z, q)) = L (z, (T.symm (z, q)).2) := congrArg L heq
              _ = (z, (T.symm (z, q)).2) := bZW z hz _
              _ = T.symm (z, q) := heq.symm
          rw [hΨ _ hp, hLp, T.right_inv hp]
        · exact drU _ (fun h => hp (dNr h))
      have adk3 (z : ℝ × ℝ) (hz : ∀ u, g (z, u) = 0) (q : ℝ × ℝ) :
          Ψ.symm (z, q) = (z, q) := by
        have h := congrArg Ψ.symm (rUi z hz q)
        simpa only [Ψ.symm_apply_apply] using h.symm
      have hstep (z : ℝ × ℝ) (hz : z ∈ U) (u : ℝ) :
          Ψ (T (z, (u, a (z, u)))) = T (z, (u, a (z, u) + d (z, u))) := by
        have hs : (z, (u, a (z, u))) ∈ T.source := by
          rw [hsource]
          exact ⟨hz, (aHQ (z, u)).trans_lt hAw⟩
        rw [hΨ _ (T.map_source hs), T.left_inv hs]
        change T (e (D ((z, u), a (z, u)))) = _
        rw [eYf]
        rfl
      refine ⟨Φ.trans Ψ, ?_, ?_, ?_, ?_⟩
      · intro p
        constructor
        · change (Ψ (Φ p)).1 = p.1
          rw [rUh, (i63 p).1]
        · change (Φ.symm (Ψ.symm p)).1 = p.1
          rw [(i63 _).2, adk2]
      · intro p hp
        change Ψ (Φ p) = p ∧ Φ.symm (Ψ.symm p) = p
        rw [(bJO p hp).1, drU p hp, mpv p hp, (bJO p hp).2]
        exact ⟨rfl, rfl⟩
      · intro z hz q
        change Ψ (Φ (z, q)) = (z, q) ∧ Φ.symm (Ψ.symm (z, q)) = (z, q)
        rw [(eYj z hz q).1, rUi z hz q, adk3 z hz q,
          (eYj z hz q).2]
        exact ⟨rfl, rfl⟩
      · intro z hz u
        have hsum : a (z, u) + d (z, u) = ((k + 1 : ℕ) : ℝ) / n * g (z, u) := by
          simp only [a, d, Nat.cast_add, Nat.cast_one]
          ring
        change Ψ (Φ (T (z, (u, 0)))) = _
        rw [iGW z hz u]
        change Ψ (T (z, (u, a (z, u)))) = _
        rw [hstep z hz u, hsum]
  obtain ⟨Φ, i63, bJO, eYj, iGW⟩ := hind n le_rfl
  let f : (ℝ × ℝ) → (ℝ × ℝ) → ℝ × ℝ := fun z q => (Φ (z, q)).2
  let v : (ℝ × ℝ) → (ℝ × ℝ) → ℝ × ℝ := fun z q => (Φ.symm (z, q)).2
  have yI (z q : ℝ × ℝ) : Φ (z, q) = (z, f z q) :=
    Prod.ext (i63 (z, q)).1 rfl
  have yQ (z q : ℝ × ℝ) : Φ.symm (z, q) = (z, v z q) :=
    Prod.ext (i63 (z, q)).2 rfl
  have hleft (z : ℝ × ℝ) : LeftInverse (v z) (f z) := by
    intro q
    have h := congrArg Prod.snd (Φ.symm_apply_apply (z, q))
    rw [yI] at h
    exact h
  have hright (z : ℝ × ℝ) : LeftInverse (f z) (v z) := by
    intro q
    have h := congrArg Prod.snd (Φ.apply_symm_apply (z, q))
    rw [yQ] at h
    exact h
  let F : (ℝ × ℝ) → ((ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) := fun z =>
    { toEquiv :=
        { toFun := f z
          invFun := v z
          left_inv := hleft z
          right_inv := hright z }
      contMDiff_toFun :=
        (Φ.contDiff.comp (contDiff_const.prodMk contDiff_id)).snd.contMDiff
      contMDiff_invFun :=
        (Φ.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)).snd.contMDiff }
  let Q : Set (ℝ × ℝ) := Prod.snd '' S
  have hQ : Ql Q := hS.image continuous_snd
  have nT (z q : ℝ × ℝ) (hq : q ∉ Q) : F z q = q ∧ (F z).symm q = q := by
    have hp : (z, q) ∉ S := fun h => hq ⟨(z, q), h, rfl⟩
    exact ⟨congrArg Prod.snd (bJO (z, q) hp).1,
      congrArg Prod.snd (bJO (z, q) hp).2⟩
  refine ⟨F, Φ.contDiff.snd, Φ.symm.contDiff.snd, ⟨Q, hQ, nT⟩, ?_, ?_, ?_⟩
  · intro z
    exact ⟨HasCompactSupport.intro hQ (fun q hq => sub_eq_zero.mpr (nT z q hq).1),
      HasCompactSupport.intro hQ (fun q hq => sub_eq_zero.mpr (nT z q hq).2)⟩
  · intro z hz q
    exact ⟨congrArg Prod.snd (eYj z hz q).1, congrArg Prod.snd (eYj z hz q).2⟩
  · intro z hz u
    have hp : (z, (T (z, (u, 0))).2) = T (z, (u, 0)) :=
      Prod.ext (apA (z, (u, 0))).symm rfl
    change (Φ (z, (T (z, (u, 0))).2)).2 = _
    rw [hp]
    simpa only [div_self hn0.ne', one_mul] using congrArg Prod.snd (iGW z hz u)
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set Metric Filter
open scoped Topology ContDiff
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qd E] [Qk ℝ E]
theorem adkI {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : Ql K) {c d : X → ℝ → E} {l u : ℝ}
    (hc : Qt (fun p : X × ℝ => c p.1 p.2) (K ×ˢ Icc (l - 1) (u + 1)))
    (hd : ∀ z ∈ K, ∀ s ∈ Icc (l - 1) (u + 1), Qu (c z) (d z s) s)
    (hcont : Qt (fun p : X × ℝ => d p.1 p.2) (K ×ˢ Icc (l - 1) (u + 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ a0 h : ℝ, 0 < h → h < η → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ∀ ρ : ℝ → ℝ, Differentiable ℝ ρ →
          (∀ s, δ ≤ |s| → ρ s = |s|) →
          (∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) →
          (∀ s, |deriv ρ s| ≤ 1) → ∀ z ∈ K, ∀ t ∈ Icc l u,
            dist (aFU ρ (fun i : ℤ => c z (a0 + h * i)) ((t - a0) / h)) (c z t) < ε ∧
              ‖deriv (fun s => aFU ρ (fun i : ℤ => c z (a0 + h * i))
                ((s - a0) / h)) t - d z t‖ < ε := by
  obtain ⟨rc, hrc, mo7⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hc) (ε / 2) (half_pos hε)
  obtain ⟨rd, hrd, hclosed⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont) (ε / 2) (half_pos hε)
  have hmin : 0 < min (1 / 2 : ℝ) (min rc rd / 2) := by positivity
  obtain ⟨η, hη, hηb⟩ := exists_between hmin
  have cP6 : η < 1 / 2 := hηb.trans_le (min_le_left _ _)
  refine ⟨η, hη, cP6, ?_⟩
  intro a0 h hh hηh δ hδ aqE ρ hρ htail hbound hder z hz t ht
  have hhh : h < 1 / 2 := hηh.trans cP6
  have hrc' : 2 * h < rc := by
    have h := hηb.trans_le (min_le_right _ _)
    linarith [min_le_left rc rd]
  have mo8 : 2 * h < rd := by
    have h := hηb.trans_le (min_le_right _ _)
    linarith [min_le_right rc rd]
  let j : ℤ := ⌊(t - a0) / h + 1 / 2⌋
  let A : ℝ := a0 + h * j
  let P : ℤ → E := fun i => c z (a0 + h * i)
  have cku : (j : ℝ) ≤ (t - a0) / h + 1 / 2 := Int.floor_le _
  have cGq : (t - a0) / h + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have qij : t - h / 2 < A := by
    have h := (div_lt_iff₀ hh).mp (show (t - a0) / h < (j : ℝ) + 1 / 2 by linarith)
    dsimp [A]
    nlinarith
  have zvf : A ≤ t + h / 2 := by
    have h := (le_div_iff₀ hh).mp (show (j : ℝ) - 1 / 2 ≤ (t - a0) / h by linarith)
    dsimp [A]
    nlinarith
  have fCX : t ∈ Icc (l - 1) (u + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have iJ (s : ℝ) (hs : s ∈ Icc (A - h) (A + h)) : |s - t| < 2 * h := by
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have aMf (s : ℝ) (hs : s ∈ Icc (A - h) (A + h)) : s ∈ Icc (l - 1) (u + 1) := by
    rcases abs_lt.mp (iJ s hs) with ⟨hlo, hhi⟩
    constructor <;> linarith [ht.1, ht.2]
  have hpos (s : ℝ) (hs : s ∈ Icc (A - h) (A + h)) : dist (c z s) (c z t) ≤ ε / 2 := by
    apply le_of_lt
    apply mo7 (z, s) ⟨hz, aMf s hs⟩ (z, t) ⟨hz, fCX⟩
    simpa only [dist_prod_same_left, Real.dist_eq] using (iJ s hs).trans hrc'
  have abx (s : ℝ) (hs : s ∈ Icc (A - h) (A + h)) : ‖d z s - d z t‖ ≤ ε / 2 := by
    have h := hclosed (z, s) ⟨hz, aMf s hs⟩ (z, t) ⟨hz, fCX⟩ (by
      simpa only [dist_prod_same_left, Real.dist_eq] using (iJ s hs).trans mo8)
    exact le_of_lt (by simpa only [dist_eq_norm] using h)
  have aeH : a0 + h * ((j - 1 : ℤ) : ℝ) = A - h := by
    simp only [Int.cast_sub, Int.cast_one]
    dsimp [A]
    ring
  have hnext : a0 + h * ((j + 1 : ℤ) : ℝ) = A + h := by
    simp only [Int.cast_add, Int.cast_one]
    dsimp [A]
    ring
  have hm : A ∈ Icc (A - h) (A + h) := ⟨by linarith, by linarith⟩
  have hl : A - h ∈ Icc (A - h) (A + h) := ⟨le_rfl, by linarith⟩
  have hr : A + h ∈ Icc (A - h) (A + h) := ⟨by linarith, le_rfl⟩
  constructor
  · change dist (aIp ρ (P j) (P j - P (j - 1)) (P (j + 1) - P j)
      ((t - a0) / h - j)) (c z t) < ε
    apply lt_of_le_of_lt (qnZ _ _ _ _ hδ aqE
      (by rw [abs_le]; constructor <;> linarith) (hbound ((t - a0) / h - j)) ?_ ?_ ?_)
      (half_lt_self hε)
    · exact hpos A hm
    · simpa only [sub_sub_cancel, P, aeH] using hpos (A - h) hl
    · simpa only [add_sub_cancel, P, hnext] using hpos (A + h) hr
  · have hleft : ∀ s ∈ Icc (A - h) A, s ∈ Icc (A - h) (A + h) :=
      fun s hs => ⟨hs.1, hs.2.trans (by linarith)⟩
    have hright : ∀ s ∈ Icc A (A + h), s ∈ Icc (A - h) (A + h) :=
      fun s hs => ⟨(show A - h ≤ A by linarith).trans hs.1, hs.2⟩
    have hu := iGP (show A - h < A by linarith)
      (fun s hs => (hd z hz s (aMf s (hleft s hs))).hasDerivWithinAt)
      (fun s hs => abx s (hleft s hs))
    have hv := iGP (show A < A + h by linarith)
      (fun s hs => (hd z hz s (aMf s (hright s hs))).hasDerivWithinAt)
      (fun s hs => abx s (hright s hs))
    rw [slope_def_module, show A - (A - h) = h by ring] at hu
    rw [slope_def_module, show A + h - A = h by ring] at hv
    let U := h⁻¹ • (P j - P (j - 1))
    let V := h⁻¹ • (P (j + 1) - P j)
    have hU : ‖U - d z t‖ ≤ ε / 2 := by simpa only [U, P, aeH] using hu
    have hV : ‖V - d z t‖ ≤ ε / 2 := by simpa only [V, P, hnext] using hv
    let α := (1 - deriv ρ ((t - a0) / h - j)) / 2
    let β := (1 + deriv ρ ((t - a0) / h - j)) / 2
    have ha : 0 ≤ α := by dsimp [α]; linarith [(abs_le.mp (hder ((t - a0) / h - j))).2]
    have hb : 0 ≤ β := by dsimp [β]; linarith [(abs_le.mp (hder ((t - a0) / h - j))).1]
    have hlocal : (t - a0) / h ∈ Ioo ((j : ℝ) - 1 + δ) ((j : ℝ) + 1 - δ) := by
      constructor <;> linarith
    have adD := (qnY P hδ aqE htail hbound
      j hlocal (hρ _)).scomp t (((hasDerivAt_id t).sub_const a0).div_const h)
    simp only [Function.comp_def, id_eq, one_div] at adD
    have heq : deriv (fun s => aFU ρ P ((s - a0) / h)) t = α • U + β • V := by
      rw [adD.deriv]
      dsimp [α, β, U, V]
      simp only [smul_add, smul_smul]
      congr 1 <;> congr 1 <;> ring
    change ‖deriv (fun s => aFU ρ P ((s - a0) / h)) t - d z t‖ < ε
    rw [heq]
    have hsub : α • U + β • V - d z t = α • (U - d z t) + β • (V - d z t) := by
      dsimp [α, β]
      module
    rw [hsub]
    calc
      ‖α • (U - d z t) + β • (V - d z t)‖ ≤ ‖α • (U - d z t)‖ + ‖β • (V - d z t)‖ :=
        norm_add_le _ _
      _ = α * ‖U - d z t‖ + β * ‖V - d z t‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ α * (ε / 2) + β * (ε / 2) := add_le_add
        (mul_le_mul_of_nonneg_left hU ha) (mul_le_mul_of_nonneg_left hV hb)
      _ = ε / 2 := by dsimp [α, β]; ring
      _ < ε := half_lt_self hε
end PoincareMT.M25.abJ
end
section
open Set
open scoped NNReal
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qd E] [Qk ℝ E] [CompleteSpace E]
variable (V : ℝ × E → E) {K L : ℝ≥0}
variable (hK : LipschitzWith K (bHm V)) (hL : ∀ p, ‖bHm V p‖ ≤ L)
include hK
omit [Qk ℝ E] [CompleteSpace E] in
theorem adqh (t : ℝ) : LipschitzWith K (fun x => V (t, x)) := by
  simpa only [one_mul, mul_one, Function.comp_def, bHm] using
    LipschitzWith.prod_snd.comp (hK.comp (LipschitzWith.prodMk_left t))
theorem rVS (γ : ℝ → E) {a b s : ℝ} (hs : s ∈ Ioo a b)
    (hγ : ∀ t ∈ Ioo a b, Qu γ (V (t, γ t)) t) :
    EqOn (fun t => cjL V hK hL s t (γ s)) γ (Ioo a b) := by
  apply ODE_solution_unique_of_mem_Ioo
    (v := fun t x => V (t, x)) (s := fun _ => univ)
    (fun t _ => (adqh V hK t).lipschitzOnWith) hs
  · exact fun t _ => ⟨adqi V hK hL s t (γ s), mem_univ _⟩
  · exact fun t ht => ⟨hγ t ht, mem_univ _⟩
  · exact nsW V hK hL s (γ s)
theorem adqj (x : E) (hx : ∀ u, V (u, x) = 0) (s t : ℝ) :
    cjL V hK hL s t x = x := by
  have hs : s ∈ Ioo (min s t - 1) (max s t + 1) :=
    ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
  have ht : t ∈ Ioo (min s t - 1) (max s t + 1) :=
    ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
  exact rVS V hK hL (fun _ => x) hs
    (fun u _ => by rw [hx]; exact hasDerivAt_const u x) ht
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Manifold Topology
namespace PoincareMT.aOB
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem igO
    (f : ℝ → Qh (𝓡 2) (𝓡 2) aZ aZ ∞)
    (hf : Qf CylModel (𝓡 2) ∞
      (fun p : e8 => f p.2 p.1)) :
    ∃ D : Qh CylModel CylModel e8 e8 ∞,
      ∀ p : e8, D p = (f p.2 p.1, p.2) := by
  let F : e8 → e8 := fun p => (f p.2 p.1, p.2)
  let G : e8 → e8 := fun p => ((f p.2).symm p.1, p.2)
  have hF : Qf CylModel CylModel ∞ F := hf.prodMk contMDiff_snd
  have hleft : Function.LeftInverse G F := by
    rintro ⟨q, t⟩
    exact Prod.ext ((f t).symm_apply_apply q) rfl
  have hright : Function.RightInverse G F := by
    rintro ⟨q, t⟩
    exact Prod.ext ((f t).apply_symm_apply q) rfl
  have hd (p : e8) : Function.Bijective (mfderiv CylModel CylModel F p) := by
    let L : (Qa ℝ (Fin 2) × ℝ) →L[ℝ]
        (Qa ℝ (Fin 2) × ℝ) := mfderiv CylModel CylModel F p
    have hi : Function.Injective L := by
      intro v w hvw
      have ajC : L =
          (mfderiv CylModel (𝓡 2)
            (fun z : e8 => f z.2 z.1) p).prod
          (ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ) := by
        dsimp [L, F]
        rw [mfderiv_prodMk (hf.mdifferentiableAt (by simp)) mdifferentiableAt_snd,
          mfderiv_snd]
        rfl
      rw [ajC] at hvw
      have ntl := congrArg Prod.snd hvw
      change v.2 = w.2 at ntl
      have ntm := congrArg Prod.fst hvw
      change mfderiv CylModel (𝓡 2)
          (fun z : e8 => f z.2 z.1) p v =
        mfderiv CylModel (𝓡 2)
          (fun z : e8 => f z.2 z.1) p w at ntm
      rw [mfderiv_prod_eq_add_apply (hf.mdifferentiableAt (by simp)),
        mfderiv_prod_eq_add_apply (hf.mdifferentiableAt (by simp)), ntl] at ntm
      apply Prod.ext _ ntl
      exact ((f p.2).mfderivToContinuousLinearEquiv (by simp) p.1).injective
        (add_right_cancel ntm)
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hi⟩
  let : Qi (Qa ℝ (Fin 2) × ℝ) e8 :=
    prodChartedSpace (Qa ℝ (Fin 2)) aZ ℝ ℝ
  let : Qn 𝓘(ℝ, Qa ℝ (Fin 2) × ℝ) ∞ e8 := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) aZ ℝ
  have hG : Qf CylModel CylModel ∞ G := by
    intro p
    have h : Qw CylModel CylModel ∞ G (F (G p)) := by
      have hf' := hF.contMDiffAt (x := G p)
      have hd' := hd (G p)
      rw [← modelWithCornersSelf_prod] at hf' hd' ⊢
      exact Poincare.Geometry.Manifold.gkx
        hf' hd' (Eventually.of_forall hleft)
    rw [hright p] at h
    exact h
  exact ⟨{ toEquiv := ⟨F, G, hleft, hright⟩
           contMDiff_toFun := hF
           contMDiff_invFun := hG }, fun _ => rfl⟩
end PoincareMT.aOB
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aOB
theorem jEc (F : e8 → e8)
    (hF : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ F)
    (hfst : ∀ p, (F p).1 = p.1) (p : e8)
    (hinj : Function.Injective
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) F p)) :
    deriv (fun t => (F (p.1, t)).2) p.2 ≠ 0 := by
  intro hzero
  have hpair : F = fun z => (z.1, (F z).2) :=
    funext (fun z => Prod.ext (hfst z) rfl)
  have hv : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) F p
      (0, 1) = 0 := by
    have hd := mfderiv_prodMk (x := p) mdifferentiableAt_fst
      ((contMDiff_snd.comp hF).mdifferentiableAt (by simp))
    change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun z => (z.1, (F z).2)) p = _ at hd
    rw [hpair, hd]
    apply Prod.ext
    · change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 2) Prod.fst p (0, 1) = 0
      rw [mfderiv_fst]
      rfl
    · change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
        (fun z => (F z).2) p (0, 1) = 0
      have rWV := mfderiv_prod_eq_add_apply
        (p := p) (v := ((0 : Qa ℝ (Fin 2)), (1 : ℝ)))
        ((contMDiff_snd.comp hF).mdifferentiableAt (by simp))
      change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
        (fun z => (F z).2) p (0, 1) = _ at rWV
      rw [rWV]
      simp only [map_zero, zero_add]
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun t => (F (p.1, t)).2) p.2 (1 : ℝ) = 0
      rw [fderiv_apply_one_eq_deriv, hzero]
  have aom : ((0 : Qa ℝ (Fin 2)), (1 : ℝ)) = (0, (0 : ℝ)) :=
    hinj (hv.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd aom)
theorem aduU (h : e8 → ℝ)
    (hh : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h)
    (p : e8) {a : ℝ} (ha : a ≠ 0)
    (hderiv : Qu (fun t => h (p.1, t)) a p.2) :
    Function.Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ))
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
  have hinj : Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ))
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
theorem izj (h : e8 → ℝ)
    (hh : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h)
    (hbij : ∀ q : aZ, Function.Bijective (fun t => h (q, t)))
    (hderiv : ∀ p : e8, ∃ a : ℝ, a ≠ 0 ∧
      Qu (fun t => h (p.1, t)) a p.2) :
    ∃ D : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        e8 e8 ∞,
      ∀ p, D p = (p.1, h p) := by
  classical
  let F : e8 → e8 := fun p => (p.1, h p)
  have bnS : Function.Bijective F := by
    constructor
    · rintro ⟨q, s⟩ ⟨z, t⟩ heq
      have hq : q = z := congrArg Prod.fst heq
      subst z
      exact Prod.ext rfl ((hbij q).1 (congrArg Prod.snd heq))
    · rintro ⟨q, s⟩
      obtain ⟨t, ht⟩ := (hbij q).2 s
      exact ⟨(q, t), Prod.ext rfl ht⟩
  let e := Equiv.ofBijective F bnS
  have hF : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ F :=
    contMDiff_fst.prodMk hh
  have hi : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm := by
    intro y
    obtain ⟨p, rfl⟩ := e.surjective y
    obtain ⟨a, ha, hd⟩ := hderiv p
    let : Qi (Qa ℝ (Fin 2) × ℝ) e8 :=
      prodChartedSpace _ _ _ _
    let : Qn 𝓘(ℝ, Qa ℝ (Fin 2) × ℝ) ∞ e8 := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) aZ ℝ
    have hf' := hF.contMDiffAt (x := p)
    have hd' := aduU h hh p ha hd
    rw [← modelWithCornersSelf_prod] at hf' hd' ⊢
    exact Poincare.Geometry.Manifold.gkx
      hf' hd' (Filter.Eventually.of_forall e.symm_apply_apply)
  exact ⟨{ e with contMDiff_toFun := hF, contMDiff_invFun := hi }, fun _ => rfl⟩
end PoincareMT.aOB
end
section
noncomputable section
open Set
open scoped Topology
namespace Poincare.Topology.Orientation.ProjectivePlane
open PoincareMT
abbrev cJe := Set.Ioo (-1 : Real) 1
def ntH : aZ ≃ₜ aZ :=
  Homeomorph.neg _
theorem p6M :
    IsLocalHomeomorph (Quotient.mk cSk) := by
  apply mHT cSk
    ntH
  · exact neg_neg
  · exact ne_neg_of_mem_unit_sphere Real
  · intro x y
    rfl
def fYQ : C(aZ × cJe,
    aSh × cJe) :=
  ⟨fun z => (Quotient.mk cSk z.1, z.2),
    (continuous_quotient_mk'.comp continuous_fst).prodMk continuous_snd⟩
theorem rXf : IsLocalHomeomorph fYQ := by
  intro z
  obtain ⟨e, he, hq⟩ := p6M z.1
  refine ⟨e.prod (OpenPartialHomeomorph.refl cJe), ⟨he, trivial⟩, ?_⟩
  funext p
  exact Prod.ext (congrFun hq p.1) rfl
theorem adv5 (x : aZ) (t : cJe) :
    fYQ (-x, t) = fYQ (x, t) := by
  apply Prod.ext
  · exact Quotient.sound (Or.inr rfl)
  · rfl
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory
universe u v w
namespace Poincare.Topology.Orientation.ProjectivePlane
open Poincare.Topology
variable {X Y : Type u} [Qb X] [Qb Y]
  {I : Type v} {J : Type w}
theorem adwA (U : I → Set X) (V : J → Set Y)
    (r : I → J) (f : C(X, Y)) (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) (n : Nat) :
    awu U n ≤ (awu V n).comap
      ((aju.map (TopCat.ofHom f)).f n).hom := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  change (aju.map (TopCat.ofHom f)).f n
    (ako s.val (ULift.up 1)) ∈ awu V n
  have he := congrArg (fun g => g (ULift.up 1)) (ekU s.val f)
  rw [ModuleCat.comp_apply] at he
  rw [he]
  apply Submodule.subset_span
  refine ⟨⟨f.comp s.val, ?_⟩, rfl⟩
  obtain ⟨i, hi⟩ := s.property
  refine ⟨r i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hf i (hi ⟨z, rfl⟩)
def rXk (U : I → Set X) (V : J → Set Y)
    (r : I → J) (f : C(X, Y)) (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) :
    bYM U ⟶ bYM V where
  f n := by
    letI : Module Int (awu U n) := (awu U n).module
    letI : Module Int (awu V n) := (awu V n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (awu V n)
      (((aju.map (TopCat.ofHom f)).f n).hom.domRestrict
        (awu U n))
      (fun c => adwA U V r f hf n c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun g => g c.val)
      ((aju.map (TopCat.ofHom f)).comm i j)
@[reassoc]
theorem rXl (U : I → Set X) (V : J → Set Y)
    (r : I → J) (f : C(X, Y)) (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) :
    rXk U V r f hf ≫ a8l V =
      a8l U ≫ aju.map (TopCat.ofHom f) := by
  ext n c
  rfl
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
def gQy {M : Type u} [Qb M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [Qi (Qa ℝ (Fin 3)) M]
    (P : dsW (M := M)) : Prop :=
  Nonempty (gQx P)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
structure ntv {M : Type u} [Qb M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [Qi (Qa ℝ (Fin 3)) M]
    (P : dsW (M := M))
    (S : gQx P) where
  kyy : @SimplyConnectedSpace S.model S.az6
  az6 :
    Nonempty (@gwZ S.model
      S.az6 S.aEV S.aKT)
end PoincareMT
end
section
open Set Metric
namespace OpenPartialHomeomorph
variable {E M : Type*} [Qd E] [Qk Real E]
  [ProperSpace E]
  [Qb M] [T2Space M] [Qz M] [LocallyConnectedSpace M]
theorem moQ
    (e : Qe E M) (hdim : 1 < Module.rank Real E)
    (hs : closedBall (0 : E) 1 ⊆ e.source) :
    IsConnected (e '' closedBall (0 : E) 1)ᶜ := by
  obtain ⟨d, hd, hds⟩ := (isCompact_closedBall (0 : E) 1).exists_thickening_subset_open
    e.open_source hs
  rw [thickening_closedBall hd zero_le_one] at hds
  let R := d + 1
  have hR : 1 < R := by dsimp [R]; linarith
  let K := e '' closedBall (0 : E) 1
  let U := e '' ball (0 : E) R
  have hKc : Ql K := (isCompact_closedBall 0 1).image_of_continuousOn
    (e.continuousOn.mono hs)
  have hUo : IsOpen U := e.isOpen_image_of_subset_source isOpen_ball hds
  have ads : (fun p : Real × E => p.1 • p.2) ''
      (Ioo 1 R ×ˢ sphere (0 : E) 1) = {x : E | 1 < ‖x‖ ∧ ‖x‖ < R} := by
    ext x
    constructor
    · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
      simpa only [mem_ofPred_eq, mem_Ioo, norm_smul, Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans ht.1), mem_sphere_zero_iff_norm.mp hv,
        mul_one] using ht
    · intro hx
      have hx0 : ‖x‖ ≠ 0 := ne_of_gt (zero_lt_one.trans hx.1)
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, ?_⟩
      · simp [norm_smul, inv_mul_cancel₀ hx0]
      · simp [smul_smul, mul_inv_cancel₀ hx0]
  have aT9 : IsConnected {x : E | 1 < ‖x‖ ∧ ‖x‖ < R} := by
    rw [← ads]
    exact ((isConnected_Ioo hR).prod (isConnected_sphere hdim 0 zero_le_one)).image
      _ (by fun_prop)
  have o9 : Kᶜ ∩ U = e '' {x : E | 1 < ‖x‖ ∧ ‖x‖ < R} := by
    ext y
    constructor
    · rintro ⟨hyK, x, hx, rfl⟩
      refine ⟨x, ⟨?_, by simpa only [mem_ball_zero_iff] using hx⟩, rfl⟩
      by_contra crL
      exact hyK ⟨x, mem_closedBall_zero_iff.mpr (le_of_not_gt crL), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hxR : x ∈ ball (0 : E) R := mem_ball_zero_iff.mpr hx.2
      refine ⟨?_, x, hxR, rfl⟩
      rintro ⟨z, hz, heq⟩
      have hzx : z = x := e.injOn (hs hz) (hds hxR) heq
      exact (not_le_of_gt hx.1) (mem_closedBall_zero_iff.mp (hzx ▸ hz))
  apply Poincare.Topology.eSw
    hKc.isClosed.isOpen_compl hUo
  · rw [o9]
    exact aT9.image e (e.continuousOn.mono (fun x hx => hds (mem_ball_zero_iff.mpr hx.2)))
  · rw [frontier_compl, ← e.bF5 hs (rfl : e '' closedBall 0 1 = K)]
    exact image_mono (sphere_subset_closedBall.trans (closedBall_subset_ball hR))
  · intro h
    have hzero : e 0 ∈ K := ⟨0, mem_closedBall_self zero_le_one, rfl⟩
    have hnot : e 0 ∈ Kᶜ := h.symm ▸ mem_univ (e 0)
    exact hnot hzero
end OpenPartialHomeomorph
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Matrix
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
open Poincare.LinearAlgebra
theorem qnD {G : E3 -> E3} (hG : Qc Real ∞ G) :
    Qc Real ∞ (fun x => eYa (fderiv Real G x) x) := by
  have hA (i j : Fin 3) : Qc Real ∞
      (fun x => LinearMap.toMatrix' (eYb (fderiv Real G x)) i j) := by
    change Qc Real ∞ (fun x =>
      (fderiv Real G x (WithLp.toLp 2 (Pi.single j 1))) i)
    exact (contDiff_apply Real Real i).comp
      ((EuclideanSpace.equiv (Fin 3) Real).contDiff.comp
        ((hG.fderiv_right (by simp)).clm_apply contDiff_const))
  apply (EuclideanSpace.equiv (Fin 3) Real).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  change Qc Real ∞ (fun x =>
    ((LinearMap.toMatrix' (eYb (fderiv Real G x))).adjugate.transpose
      *ᵥ (x : Fin 3 -> Real)) i)
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  apply ContDiff.sum
  intro j _
  apply ContDiff.mul
  · rw [show (fun x => (LinearMap.toMatrix'
        (eYb (fderiv Real G x))).adjugate j i) =
        (fun x => ((LinearMap.toMatrix'
          (eYb (fderiv Real G x))).updateRow i (Pi.single j 1)).det)
      from funext fun _ => Matrix.adjugate_apply _ _ _]
    simp only [Matrix.det_apply']
    apply ContDiff.sum
    intro σ _
    apply ContDiff.mul contDiff_const
    apply contDiff_prod
    intro k _
    by_cases hk : σ k = i
    · simp only [Matrix.updateRow_apply, hk]
      exact contDiff_const
    · simp only [Matrix.updateRow_apply, hk]
      exact hA (σ k) k
  · exact (contDiff_apply Real Real j).comp (EuclideanSpace.equiv (Fin 3) Real).contDiff
theorem zuJ
    (f : S2 -> E3) (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    ∃ F : E3 -> E3, Qc Real ∞ F ∧
      (∀ p : S2, F p = f p) ∧
      ∀ p : S2, Qv (𝓡 3) (𝓡 3) ∞ F p := by
  obtain ⟨G, hG, arT⟩ := qnE f hf.contMDiff
  let N : E3 -> E3 := fun x => eYa (fderiv Real G x) x
  have hN : Qc Real ∞ N := qnD hG
  let F := fqF G N
  have hF : Qc Real ∞ F := zuK hG hN
  have hbij (p : S2) : Function.Bijective (fderiv Real F p) := by
    have hp : ‖(p : E3)‖ = 1 := by simp
    have hinj := qnF (fderiv Real G p) p
      (by simp)
      (moY hf hG arT p)
    have heq : (fderiv Real F p : E3 -> E3) =
        fun v => fderiv Real G p (v - inner Real (p : E3) v • (p : E3)) +
          inner Real (p : E3) v • N p :=
      funext (qnG hG hN hp)
    have hi : Function.Injective (fderiv Real F p) := heq.symm ▸ hinj
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let U : Set E3 := {x | IsUnit (fderiv Real F x)}
  have hU : IsOpen U := Units.isOpen.preimage (hF.fderiv_right (m := ∞) (by simp)).continuous
  have hlocal : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ F U :=
    Poincare.emz hU
      hF.contMDiff.contMDiffOn (fun x hx => by
        rw [mfderiv_eq_fderiv]
        exact (ContinuousLinearMap.isUnit_iff_bijective (f := fderiv Real F x)).mp hx)
  refine ⟨F, hF, fun p => (zuL G N (by simp)).trans (arT p), ?_⟩
  intro p
  exact hlocal ⟨p, ContinuousLinearMap.isUnit_iff_bijective.mpr (hbij p)⟩
theorem zuM
    (f : S2 -> E3) (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    ∃ e : Qe E3 E3,
      sphere 0 1 ⊆ e.source ∧ range f ⊆ e.target ∧
      Qg (𝓡 3) (𝓡 3) ∞ e e.source ∧
      Qg (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      ∀ p : S2, e p = f p := by
  obtain ⟨F, _, arT, hlocal⟩ := zuJ f hf
  have hinj : InjOn F (sphere 0 1) := by
    intro x hx y hy hxy
    have h : f ⟨x, hx⟩ = f ⟨y, hy⟩ :=
      (arT ⟨x, hx⟩).symm.trans (hxy.trans (arT ⟨y, hy⟩))
    exact congrArg Subtype.val (hf.isEmbedding.injective h)
  obtain ⟨e, hs, ht, heq, he, hei⟩ :=
    Poincare.c0q
      (isCompact_sphere 0 1) hinj (fun x hx => hlocal ⟨x, hx⟩)
  refine ⟨e, hs, ?_, he, hei, fun p => (heq (hs p.property)).trans (arT p)⟩
  rintro y ⟨p, rfl⟩
  apply ht
  exact ⟨p, p.property, arT p⟩
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E1 := Qa Real (Fin 1)
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
theorem msS
    (γ : S1 -> E2) (hγ : _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ)
    (A : Qh (𝓡 2) (𝓡 2) E2 E2 ∞)
    (fq : A '' sphere (0 : E2) 1 = range γ) :
    ∃ q : Qh (𝓡 1) (𝓡 1) S1 S1 ∞,
      ∀ p : S1, A (q p : E2) = γ p := by
  have hmem (p : S1) : A.symm (γ p) ∈ sphere (0 : E2) 1 := by
    obtain ⟨x, hx, hxp⟩ := fq.symm ▸ mem_range_self p
    rw [← hxp, A.symm_apply_apply]
    exact hx
  let Q : S1 -> S1 := fun p => ⟨A.symm (γ p), hmem p⟩
  have hQ (p : S1) : A (Q p : E2) = γ p := A.apply_symm_apply (γ p)
  have hQs : Qf (𝓡 1) (𝓡 1) ∞ Q :=
    (A.symm.contMDiff.comp hγ.contMDiff).codRestrict_sphere hmem
  have zGH : Bijective Q := by
    constructor
    · intro p q hpq
      apply hγ.isEmbedding.injective
      rw [← hQ p, ← hQ q, hpq]
    · intro p
      obtain ⟨q, hq⟩ := fq ▸ mem_image_of_mem A p.property
      refine ⟨q, ?_⟩
      apply Subtype.ext
      change A.symm (γ q) = (p : E2)
      rw [hq, A.symm_apply_apply]
  let B : S1 -> E2 := fun p => A p
  have hB : Qf (𝓡 1) (𝓡 2) ∞ B := A.contMDiff.comp contMDiff_coe_sphere
  have xg : γ = B ∘ Q := funext fun p => (hQ p).symm
  have zGI (p : S1) : Bijective (mfderiv (𝓡 1) (𝓡 1) Q p) := by
    have cQW : Injective (mfderiv (𝓡 1) (𝓡 2) γ p) :=
      (hγ.isImmersion.isImmersionAt p).drR (by simp)
    have hchain := mfderiv_comp p ((hB (Q p)).mdifferentiableAt (by simp))
      ((hQs p).mdifferentiableAt (by simp))
    rw [← xg] at hchain
    have hinj : Injective (mfderiv (𝓡 1) (𝓡 1) Q p) := by
      intro u v huv
      apply cQW
      rw [hchain]
      exact congrArg (mfderiv (𝓡 1) (𝓡 2) B (Q p)) huv
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := E1) (V₂ := E1)
      (f := (mfderiv (𝓡 1) (𝓡 1) Q p).toLinearMap) rfl).mp hinj⟩
  let hlocal := Poincare.cd8 hQs zGI
  let q := hlocal.diffeomorphOfBijective zGH
  exact ⟨q, hQ⟩
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.dfe
theorem zI8
    {P : Type*} (B : Set (Real × P)) (Q : Set P)
    (coo : ∀ t q, |t| ≤ 1 / 4 → ((t, q) ∈ B ↔ q ∈ Q))
    (hsym : ∀ t q, (t, q) ∈ B ↔ (-t, q) ∈ B)
    {a b u w : Real} (hab : a ≤ b) (hu : 0 < u) (hw : 0 < w)
    (H : Real -> Real) (hH : Qj H) (hmono : Monotone H)
    (nW : ∀ t, t ≤ -(1 / 4) -> H t = a + u * t)
    (tW : ∀ t, 1 / 4 ≤ t -> H t = b + w * t) :
    (fun z : Real × P => (H z.1, z.2)) '' B =
      ((fun z : Real × P => (a - u * z.1, z.2)) '' {z | z ∈ B ∧ 0 ≤ z.1}) ∪
        (Icc a b ×ˢ Q) ∪
      ((fun z : Real × P => (b + w * z.1, z.2)) '' {z | z ∈ B ∧ 0 ≤ z.1}) := by
  have hl : H (-(1 / 4)) = a - u / 4 := by
    rw [nW _ le_rfl]
    ring
  have hr : H (1 / 4) = b + w / 4 := by
    rw [tW _ le_rfl]
    ring
  have agO (q : P) (hq : q ∈ Q) (y : Real)
      (hy : y ∈ Icc (a - u / 4) (b + w / 4)) :
      (y, q) ∈ (fun z : Real × P => (H z.1, z.2)) '' B := by
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc
      (show (-(1 / 4) : Real) ≤ 1 / 4 by norm_num)
      hH.continuousOn
      (show y ∈ Icc (H (-(1 / 4))) (H (1 / 4)) by rwa [hl, hr])
    exact ⟨(t, q), (coo t q (abs_le.mpr ht)).mpr hq, Prod.ext hty rfl⟩
  apply Subset.antisymm
  · rintro z ⟨⟨t, q⟩, htB, rfl⟩
    by_cases gGG : t ≤ -(1 / 4)
    · refine Or.inl (Or.inl ⟨(-t, q), ⟨(hsym t q).mp htB, by dsimp; linarith⟩, ?_⟩)
      refine Prod.ext ?_ rfl
      dsimp only
      rw [nW t gGG]
      ring
    by_cases zQ5 : 1 / 4 ≤ t
    · refine Or.inr ⟨(t, q), ⟨htB, by dsimp; linarith⟩, ?_⟩
      exact Prod.ext (tW t zQ5).symm rfl
    have ht : |t| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hq : q ∈ Q := (coo t q ht).mp htB
    have cN2 : a - u / 4 ≤ H t := by
      rw [← hl]
      exact hmono (abs_le.mp ht).1
    have cN3 : H t ≤ b + w / 4 := by
      rw [← hr]
      exact hmono (abs_le.mp ht).2
    by_cases hya : H t ≤ a
    · let z := (a - H t) / u
      have hz0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr hya) hu.le
      have hz1 : z ≤ 1 / 4 := (div_le_iff₀ hu).mpr (by linarith)
      refine Or.inl (Or.inl ⟨(z, q),
        ⟨(coo z q (abs_le.mpr ⟨by linarith, hz1⟩)).mpr hq, hz0⟩, ?_⟩)
      refine Prod.ext ?_ rfl
      change a - u * ((a - H t) / u) = H t
      field_simp
      ring
    by_cases hyb : b ≤ H t
    · let z := (H t - b) / w
      have hz0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr hyb) hw.le
      have hz1 : z ≤ 1 / 4 := (div_le_iff₀ hw).mpr (by linarith)
      refine Or.inr ⟨(z, q),
        ⟨(coo z q (abs_le.mpr ⟨by linarith, hz1⟩)).mpr hq, hz0⟩, ?_⟩
      refine Prod.ext ?_ rfl
      change b + w * ((H t - b) / w) = H t
      field_simp
      ring
    exact Or.inl (Or.inr ⟨⟨le_of_lt (lt_of_not_ge hya), le_of_lt (lt_of_not_ge hyb)⟩, hq⟩)
  · intro z hz
    rcases hz with (hz | hz) | hz
    · rcases hz with ⟨⟨t, q⟩, ⟨htB, ht0⟩, rfl⟩
      by_cases ht : 1 / 4 ≤ t
      · refine ⟨(-t, q), (hsym t q).mp htB, ?_⟩
        refine Prod.ext ?_ rfl
        dsimp only
        rw [nW (-t) (by linarith)]
        ring
      · have hq : q ∈ Q := (coo t q (abs_le.mpr ⟨by dsimp at ht0; linarith,
          le_of_lt (lt_of_not_ge ht)⟩)).mp htB
        exact agO q hq (a - u * t) ⟨by nlinarith, by nlinarith⟩
    · exact agO z.2 hz.2 z.1 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    · rcases hz with ⟨⟨t, q⟩, ⟨htB, ht0⟩, rfl⟩
      by_cases ht : 1 / 4 ≤ t
      · refine ⟨(t, q), htB, ?_⟩
        exact Prod.ext (tW t ht) rfl
      · have hq : q ∈ Q := (coo t q (abs_le.mpr ⟨by dsimp at ht0; linarith,
          le_of_lt (lt_of_not_ge ht)⟩)).mp htB
        exact agO q hq (b + w * t) ⟨by nlinarith, by nlinarith⟩
end Poincare.Manifold.kG.dfe
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.dfe
private def ckY (t : Real) : Real := t * Real.smoothTransition (4 * t)
private theorem j8j : Qc Real ∞ ckY :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
private theorem mvY {t : Real} (ht : t ≤ 0) : ckY t = 0 := by
  rw [ckY, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
private theorem qyl {t : Real} (ht : 1 / 4 ≤ t) : ckY t = t := by
  rw [ckY, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
private theorem qym (t : Real) : 0 ≤ deriv ckY t := by
  by_cases ht : t < 0
  · have heq : ckY =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds ht] with x hx
      exact mvY hx.le
    rw [heq.deriv_eq, deriv_const]
  let k : Real -> Real := fun t => Real.smoothTransition (4 * t)
  have hk : Qc Real ∞ k :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hkm : Monotone k := fun x y hxy => Real.smoothTransition.monotone (by linarith)
  have hd := (hasDerivAt_id t).mul (hk.differentiable (by simp) t).hasDerivAt
  change Qu ckY _ t at hd
  rw [hd.deriv]
  exact add_nonneg (mul_nonneg zero_le_one (Real.smoothTransition.nonneg _))
    (mul_nonneg (le_of_not_gt ht) hkm.deriv_nonneg)
def dff (a b u w t : Real) : Real :=
  min u w * t + a + (b - a) * Real.smoothTransition (2 * t + 1 / 2) -
    (u - min u w) * ckY (-t) + (w - min u w) * ckY t
theorem j7d (a b u w : Real) :
    Qc Real ∞ (dff a b u w) := by
  exact ((((contDiff_const.mul contDiff_id).add contDiff_const).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const)))).sub
    (contDiff_const.mul (j8j.comp contDiff_id.neg))).add
    (contDiff_const.mul j8j)
theorem mtC (a b u w t : Real) (ht : t ≤ -(1 / 4)) :
    dff a b u w t = a + u * t := by
  rw [dff, Real.smoothTransition.zero_of_nonpos (by linarith),
    qyl (by linarith : 1 / 4 ≤ -t), mvY (by linarith : t ≤ 0)]
  ring
theorem mtD (a b u w t : Real) (ht : 1 / 4 ≤ t) :
    dff a b u w t = b + w * t := by
  rw [dff, Real.smoothTransition.one_of_one_le (by linarith),
    mvY (by linarith : -t ≤ 0), qyl ht]
  ring
theorem qyn {a b u w : Real} (hab : a ≤ b)
    (hu : 0 < u) (hw : 0 < w) (t : Real) :
    0 < deriv (dff a b u w) t := by
  let k : Real -> Real := fun t => Real.smoothTransition (2 * t + 1 / 2)
  have hk : Qc Real ∞ k := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hkm : Monotone k := fun x y hxy => Real.smoothTransition.monotone (by linarith)
  have hneg : Qu (fun t => ckY (-t)) (-deriv ckY (-t)) t := by
    simpa only [Function.comp_def, id_eq, mul_neg_one] using
      (j8j.differentiable (by simp) (-t)).hasDerivAt.comp t (hasDerivAt_id t).neg
  have hd := (((((hasDerivAt_id t).const_mul (min u w)).add_const a).add
    ((hk.differentiable (by simp) t).hasDerivAt.const_mul (b - a))).sub
    (hneg.const_mul (u - min u w))).add
    ((j8j.differentiable (by simp) t).hasDerivAt.const_mul (w - min u w))
  have hd' : Qu (dff a b u w)
      (min u w + (b - a) * deriv k t + (u - min u w) * deriv ckY (-t) +
        (w - min u w) * deriv ckY t) t := by
    convert! hd using 1
    simp only [mul_one, mul_neg, sub_neg_eq_add]
  rw [hd'.deriv]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (lt_min hu hw)
        (mul_nonneg (sub_nonneg.mpr hab) hkm.deriv_nonneg))
      (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (qym _)))
    (mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) (qym _))
theorem qt8 {a b u w : Real} (hab : a ≤ b)
    (hu : 0 < u) (hw : 0 < w) : StrictMono (dff a b u w) :=
  strictMono_of_deriv_pos (qyn hab hu hw)
theorem zQ0 {a b u w : Real} (hu : 0 < u) (hw : 0 < w) :
    Surjective (dff a b u w) := by
  intro y
  let l := min (-(1 / 4) : Real) ((y - a) / u)
  let r := max (1 / 4 : Real) ((y - b) / w)
  have hl : dff a b u w l ≤ y := by
    rw [mtC a b u w l (min_le_left _ _)]
    have h := (le_div_iff₀ hu).mp (min_le_right (-(1 / 4) : Real) ((y - a) / u))
    dsimp only [l]
    nlinarith
  have hr : y ≤ dff a b u w r := by
    rw [mtD a b u w r (le_max_left _ _)]
    have h := (div_le_iff₀ hw).mp (le_max_right (1 / 4 : Real) ((y - b) / w))
    dsimp only [r]
    nlinarith
  exact intermediate_value_univ l r (j7d a b u w).continuous ⟨hl, hr⟩
def mtB {a b u w : Real} (hab : a ≤ b) (hu : 0 < u) (hw : 0 < w) :
    Real ≃ₘ[Real] Real := by
  let H := dff a b u w
  let D := Plane.ez5
    ((j7d a b u w).comp (contDiff_snd :
      Qc Real ∞ (Prod.snd : Real × Real -> Real)))
    (fun _ t => qyn hab hu hw t)
    (fun _ => zQ0 hu hw)
  let K : Real -> Real := fun y => (D.symm (0, y)).2
  exact {
    toFun := H
    invFun := K
    left_inv := fun x => congrArg Prod.snd (D.symm_apply_apply (0, x))
    right_inv := fun y => congrArg Prod.snd (D.apply_symm_apply (0, y))
    contMDiff_toFun := (j7d a b u w).contMDiff
    contMDiff_invFun := (D.symm.contDiff.snd.comp
      (f := fun y : Real => (0, y)) (contDiff_const.prodMk contDiff_id)).contMDiff }
@[simp] theorem afvK {a b u w : Real}
    (hab : a ≤ b) (hu : 0 < u) (hw : 0 < w) (t : Real) :
    mtB hab hu hw t = dff a b u w t := rfl
end Poincare.Manifold.kG.dfe
end
end
section
noncomputable section
open Set
namespace Poincare.Manifold.kG
private theorem zJB {u : Real} (hu : 0 ≤ u) :
    bnh u ≤ 1 := by
  by_cases kF : u ≤ 1 / 2
  · have hm := j7f.monotoneOn ⟨hu, kF⟩
      (show (1 / 2 : Real) ∈ Icc (0 : Real) (1 / 2) by norm_num) kF
    simpa only [cK4 le_rfl] using hm
  · rw [cK4 (le_of_not_ge kF)]
theorem zJC {t : Real} (ht : t ∈ Icc (-1 : Real) 0) :
    cUx t * t ∈ Icc (-2 : Real) 0 ∧
      cUx t ^ 2 * (1 - t ^ 2) =
        bnh (cUx t * t + 2) := by
  by_cases hl : t < -4 / 5
  · have ht' : t ∈ Ioo (-21 / 20 : Real) (-3 / 4) := ⟨by linarith [ht.1], by linarith⟩
    have ht0 : t ≠ 0 := by linarith
    have hz : 0 ≤ (1 - t ^ 2) / t ^ 2 := div_nonneg (by nlinarith [ht.1, ht.2]) (sq_nonneg t)
    have hz1 : (1 - t ^ 2) / t ^ 2 < 1 := by
      apply (div_lt_iff₀ (sq_pos_of_ne_zero ht0)).mpr
      nlinarith
    have hu0 := zJt hz hz1
    have hu1 := (frk (show
      (1 - t ^ 2) / t ^ 2 ∈ Ioo (-1 / 9 : Real) 1 from ⟨by linarith, hz1⟩)).1.2
    rw [cUx, if_pos hl, zJz ht0]
    constructor
    · constructor <;> linarith
    · simpa only [sub_add_cancel] using quz ht'
  · have hrad : 0 < 1 - t ^ 2 := by nlinarith [ht.2]
    have hroot := Real.sq_sqrt hrad.le
    have l9O := Real.sqrt_pos.mpr hrad
    have afu6 : 3 / 5 ≤ Real.sqrt (1 - t ^ 2) := by
      nlinarith [ht.2]
    have hinv : (Real.sqrt (1 - t ^ 2))⁻¹ ≤ 5 / 3 := by
      rw [← one_div, div_le_iff₀ l9O]
      linarith
    have jG : -4 / 3 ≤ (Real.sqrt (1 - t ^ 2))⁻¹ * t := by
      have hm := mul_le_mul_of_nonpos_right hinv ht.2
      linarith
    have j4 : (Real.sqrt (1 - t ^ 2))⁻¹ * t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr l9O.le) ht.2
    rw [cUx, if_neg hl]
    refine ⟨⟨by linarith, j4⟩, ?_⟩
    rw [cK4 (by linarith)]
    rw [inv_pow, hroot, inv_mul_cancel₀ hrad.ne']
theorem zJD {t u l : Real}
    (ht : t ∈ Icc (-1 : Real) 0) (hu : u ∈ Icc (0 : Real) 2) (hl : 0 < l)
    (ju : l * t = u - 2)
    (aAx : l ^ 2 * (1 - t ^ 2) = bnh u) :
    cUx t = l := by
  have hsq : l ^ 2 * t ^ 2 = (u - 2) ^ 2 := by rw [← mul_pow, ju]
  have hratio (ht0 : t ≠ 0) (hu2 : u ≠ 2) :
      bQw u = (1 - t ^ 2) / t ^ 2 := by
    unfold bQw
    rw [← aAx, show (2 - u) ^ 2 = l ^ 2 * t ^ 2 by nlinarith [hsq]]
    field_simp
  by_cases civ : t < -4 / 5
  · have hu1 : u < 1 := by
      by_contra hn
      rw [cK4 (by linarith)] at aAx
      have eJz : (u - 2) ^ 2 ≤ 1 := by nlinarith [hu.2]
      have ht2 : 16 / 25 < t ^ 2 := by nlinarith
      have hm := mul_pos (sq_pos_of_pos hl) (sub_pos.mpr ht2)
      nlinarith [sq_nonneg l]
    have ht0 : t ≠ 0 := by linarith
    have hz0 : 0 ≤ (1 - t ^ 2) / t ^ 2 :=
      div_nonneg (by nlinarith [ht.1, ht.2]) (sq_nonneg _)
    have hz1 : (1 - t ^ 2) / t ^ 2 < 1 := by
      apply (div_lt_iff₀ (sq_pos_of_ne_zero ht0)).mpr
      nlinarith
    have hInv := quw
      (show (1 - t ^ 2) / t ^ 2 ∈ Ioo (-1 / 9 : Real) 1 from ⟨by linarith, hz1⟩)
      ⟨by linarith [hu.1], hu1⟩ (hratio ht0 (by linarith))
    rw [cUx, if_pos civ, ee7, hInv]
    apply (div_eq_iff (neg_ne_zero.mpr ht0)).mpr
    linarith
  · have eUz : 1 / 2 ≤ u := by
      by_contra hn
      have hu1 : u < 1 / 2 := lt_of_not_ge hn
      have hR := zJB hu.1
      have ht2 : t ^ 2 ≤ 16 / 25 := by nlinarith [ht.2]
      have hm := mul_nonneg (sq_nonneg l) (sub_nonneg.mpr ht2)
      have eJz : 9 / 4 < (u - 2) ^ 2 := by nlinarith
      nlinarith
    rw [cK4 eUz] at aAx
    have hrad : 0 < 1 - t ^ 2 := by nlinarith [sq_nonneg l]
    have hroot := Real.sq_sqrt hrad.le
    have he : l * Real.sqrt (1 - t ^ 2) = 1 := by
      have hm := mul_pos hl (Real.sqrt_pos.mpr hrad)
      nlinarith [sq_nonneg (l * Real.sqrt (1 - t ^ 2) - 1)]
    rw [cUx, if_neg civ, ← one_div]
    exact ((eq_div_iff (Real.sqrt_pos.mpr hrad).ne').mpr he).symm
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.eZb
theorem zQ6 {a : Real} (ha : 0 < a) (ha1 : a < 1) :
    ∃ φ : Real ≃ₘ[Real] Real, StrictMono φ ∧
      (∀ t, t ≤ (1+a)/2 → φ t = t-a) ∧
      (∀ t, 1 ≤ t → φ t = t) := by
  let d := 1-a
  let m := (3+a)/4
  have hd : 0 < d := sub_pos.mpr ha1
  have hab : m-a ≤ m := by linarith
  let A : Real ≃ₘ[Real] Real := {
    toEquiv := {
      toFun := fun t => (t-m)/d
      invFun := fun t => d*t+m
      left_inv := by intro t; field_simp; ring
      right_inv := by intro t; field_simp; ring }
    contMDiff_toFun := ((contDiff_id.sub contDiff_const).div_const d).contMDiff
    contMDiff_invFun := ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff }
  let D := qyr hab hd
  let φ := A.trans D
  have hφ (t : Real) : φ t = dsq (m-a) m d ((t-m)/d) := rfl
  refine ⟨φ, ?_, ?_, ?_⟩
  · apply (zQ1 hab hd).comp
    intro x y hxy
    change (x-m)/d < (y-m)/d
    exact (div_lt_div_iff_of_pos_right hd).mpr (sub_lt_sub_right hxy m)
  · intro t ht
    rw [hφ, qyo]
    · field_simp
      ring
    · apply (div_le_iff₀ hd).mpr
      dsimp [m, d]
      linarith
  · intro t ht
    rw [hφ, qyp]
    · field_simp
      ring
    · apply (le_div_iff₀ hd).mpr
      dsimp [m, d]
      linarith
end Poincare.Manifold.kG.eZb
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
def rE : Set E3 := {p | polynomial p = 1 ∧ p 2 ∈ Icc (-9/8) (1/2)}
theorem zJQ :
    shear '' sphere (0 : E3) 1 =
      rE ∪ (b2M 1 '' closedBall (0 : E2) (Real.sqrt (1/8))) ∪
        (b2M (-1) '' closedBall (0 : E2) (Real.sqrt (1/8))) ∪
        (bYk '' closedBall (0 : E2) (Real.sqrt (3/4))) := by
  rw [f27, quJ (by norm_num : (1 : Real)^2 = 1),
    quJ (by norm_num : (-1 : Real)^2 = 1), qrt]
  ext p
  constructor
  · intro hp
    by_cases hl : p 2 ≤ -9/8
    · by_cases hx : 0 ≤ p 0
      · exact Or.inl (Or.inl (Or.inr ⟨hp, hl, by simpa using hx⟩))
      · exact Or.inl (Or.inr ⟨hp, hl, by dsimp; linarith⟩)
    · by_cases hu : 1/2 ≤ p 2
      · exact Or.inr ⟨hp, hu⟩
      · exact Or.inl (Or.inl (Or.inl ⟨hp, le_of_lt (lt_of_not_ge hl),
          le_of_lt (lt_of_not_ge hu)⟩))
  · rintro (((hp | hp) | hp) | hp) <;> exact hp.1
end Poincare.Manifold.kG.Saddle
end
end
section
noncomputable section
open Set Metric
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E2 := Qa Real (Fin 2)
def deZ : Set E2 := {q | polynomial (3 / 10) (vector (q 0) (q 1) 1) = 1}
def a68 (q : E2) : Real := 1 - (q 0)^2 - (q 1)^2 - (3 / 10) * q 0
def bM4 (σ z : Real) : E2 :=
  bUA z • EuclideanSpace.single 0 1 +
    (σ * Real.sqrt (bjH z)) • EuclideanSpace.single 1 1
@[simp] theorem iIQ (σ z : Real) : bM4 σ z 0 = bUA z := by
  simp [bM4]
@[simp] theorem quX (σ z : Real) :
    bM4 σ z 1 = σ * Real.sqrt (bjH z) := by
  simp [bM4]
theorem fro (σ : Real) : Qj (bM4 σ) := by
  unfold bM4 bjH bUA
  fun_prop
theorem qu3 {z : Real} (hz : bjH z = 0)
    (σ τ : Real) : bM4 σ z = bM4 τ z := by
  simp [bM4, hz]
theorem qu4 {σ z : Real} (hσ : σ^2 = 1) (hz : 0 ≤ bjH z) :
    ‖bM4 σ z‖^2 = 1 - z^2 := by
  rw [bBd, iIQ, quX, mul_pow, hσ, one_mul,
    Real.sq_sqrt hz]
  dsimp [bjH]
  ring
theorem gOD {σ z : Real} (hσ : σ^2 = 1)
    (hz : 0 ≤ bjH z) : a68 (bM4 σ z) = z := by
  have hn := qu4 hσ hz
  rw [bBd] at hn
  dsimp [a68]
  simp only [iIQ] at *
  dsimp [bUA] at *
  nlinarith
theorem frm (q : E2) :
    q ∈ deZ ↔ ‖q‖^2 + (a68 q)^2 = 1 := by
  change (q 0)^2 + (q 1)^2 + (1 - ((q 0)^2 + (q 1)^2 + (3 / 10) * q 0))^2 = 1 ↔ _
  have he : 1 - ((q 0)^2 + (q 1)^2 + (3 / 10) * q 0) = a68 q := by
    dsimp [a68]
    ring
  rw [he, bBd]
theorem j7m {σ z : Real} (hσ : σ^2 = 1)
    (hz : 0 ≤ bjH z) : bM4 σ z ∈ deZ := by
  rw [frm, qu4 hσ hz, gOD hσ hz]
  ring
theorem qu5 {q : E2} (hq : q ∈ deZ) :
    q 0 = bUA (a68 q) ∧
      (q 1)^2 = bjH (a68 q) := by
  have he := (frm q).mp hq
  rw [bBd] at he
  have hsource : a68 q = 1 - (q 0)^2 - (q 1)^2 - (3 / 10) * q 0 := rfl
  have hx : q 0 = bUA (a68 q) := by
    dsimp [bUA]
    nlinarith
  refine ⟨hx, ?_⟩
  dsimp [bjH]
  rw [← hx]
  nlinarith
theorem mtY {q : E2} (hq : q ∈ deZ) :
    q = bM4 1 (a68 q) ∨ q = bM4 (-1) (a68 q) := by
  obtain ⟨hx, hy⟩ := qu5 hq
  have hs : Real.sqrt (bjH (a68 q)) = |q 1| := by
    rw [← hy, Real.sqrt_sq_eq_abs]
  by_cases hpos : 0 ≤ q 1
  · left
    ext i
    fin_cases i
    · change q 0 = bM4 1 (a68 q) 0
      rw [iIQ]
      exact hx
    · simp [hs, abs_of_nonneg hpos]
  · right
    ext i
    fin_cases i
    · change q 0 = bM4 (-1) (a68 q) 0
      rw [iIQ]
      exact hx
    · simp [hs, abs_of_neg (lt_of_not_ge hpos)]
def dr4 : Set E2 :=
  bM4 1 '' Icc bUB (3 / 5) ∪ bM4 (-1) '' Icc bUB (3 / 5)
def ezE : Set E2 :=
  bM4 1 '' Icc bt6 1 ∪ bM4 (-1) '' Icc bt6 1
theorem fqT : deZ = dr4 ∪ ezE := by
  apply Subset.antisymm
  · intro q hq
    have hrad : 0 ≤ bjH (a68 q) := by
      rw [← (qu5 hq).2]
      exact sq_nonneg _
    rcases (ee8 _).mp hrad with ho | hi
    · left
      rcases mtY hq with he | he
      · exact Or.inl ⟨a68 q, ho, he.symm⟩
      · exact Or.inr ⟨a68 q, ho, he.symm⟩
    · right
      rcases mtY hq with he | he
      · exact Or.inl ⟨a68 q, hi, he.symm⟩
      · exact Or.inr ⟨a68 q, hi, he.symm⟩
  · rintro q ((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩))
    · exact j7m (by norm_num) ((ee8 z).mpr (Or.inl hz))
    · exact j7m (by norm_num) ((ee8 z).mpr (Or.inl hz))
    · exact j7m (by norm_num) ((ee8 z).mpr (Or.inr hz))
    · exact j7m (by norm_num) ((ee8 z).mpr (Or.inr hz))
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Reverse
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
theorem zTZ
    (G : E2 → E3) (hG : Qc Real ∞ G)
    (hGi : InjOn G (closedBall (0 : E2) 1))
    (djs : ∀ x ∈ closedBall (0 : E2) 1, Injective (fderiv Real G x))
    (hmem : ∀ x ∈ closedBall (0 : E2) 1, G x ∈ sphere (0 : E3) 1)
    (p0 : S2) :
    ∃ m : E2 → S2,
      (∀ x ∈ closedBall (0 : E2) 1, (m x : E3) = G x) ∧
      InjOn m (closedBall 0 1) ∧
      ∀ x ∈ closedBall (0 : E2) 1,
        Qv (𝓡 2) (𝓡 2) ∞ m x := by
  let m : E2 → S2 := Plane.aNj p0 ∘ G
  let N : E2 → E3 := fun x => m x
  let U : Set E2 := G ⁻¹' ({0} : Set E3)ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage hG.continuous
  have b5u : closedBall (0 : E2) 1 ⊆ U := by
    intro x hx
    exact ne_zero_of_mem_unit_sphere ⟨G x, hmem x hx⟩
  have hm : Qg (𝓡 2) (𝓡 2) ∞ m U :=
    (Plane.eeD (n := 2) (m := ∞) p0).comp
      hG.contMDiff.contMDiffOn (fun _ hx => hx)
  have hN : Ja Real ∞ N U :=
    (contMDiff_coe_sphere.comp_contMDiffOn hm).contDiffOn
  have heq : EqOn N G (closedBall (0 : E2) 1) := by
    intro x hx
    exact congrArg Subtype.val
      (Plane.cDd p0 ⟨G x, hmem x hx⟩)
  have hUD : UniqueDiffOn Real (closedBall (0 : E2) 1) :=
    uniqueDiffOn_convex (convex_closedBall (0 : E2) 1) (by
      rw [interior_closedBall (0 : E2) (by norm_num : (1 : Real) ≠ 0)]
      exact ⟨0, mem_ball_self (by norm_num)⟩)
  have hder (x : E2) (hx : x ∈ closedBall (0 : E2) 1) :
      fderiv Real N x = fderiv Real G x := by
    rw [← fderivWithin_eq_fderiv (hUD x hx)
      ((hN.contDiffAt (hU.mem_nhds (b5u hx))).differentiableAt (by simp)),
      ← fderivWithin_eq_fderiv (hUD x hx) (hG.differentiable (by simp) x)]
    exact fderivWithin_congr' heq hx
  let V : Set E2 := U ∩ {x | Injective (fderiv Real N x)}
  have hV : IsOpen V :=
    (hN.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage
      hU ContinuousLinearMap.isOpen_injective
  have bXd : closedBall (0 : E2) 1 ⊆ V := by
    intro x hx
    refine ⟨b5u hx, ?_⟩
    change Injective (fderiv Real N x)
    rw [hder x hx]
    exact djs x hx
  have hbij (x : E2) (hx : x ∈ V) : Bijective (mfderiv (𝓡 2) (𝓡 2) m x) := by
    have hmx := hm.contMDiffAt (hU.mem_nhds hx.1)
    have hchain := mfderiv_comp x
      ((contMDiff_coe_sphere (n := 2) (m := ∞) (m x)).mdifferentiableAt (by simp))
      (hmx.mdifferentiableAt (by simp))
    have hinj : Injective (mfderiv (𝓡 2) (𝓡 2) m x) := by
      intro u w huw
      apply hx.2
      have dAi : fderiv Real N x =
          (mfderiv (𝓡 2) (𝓡 3) (fun p : S2 => (p : E3)) (m x)).comp
            (mfderiv (𝓡 2) (𝓡 2) m x) := by
        rw [← mfderiv_eq_fderiv]
        exact hchain
      rw [dAi]
      exact congrArg (mfderiv (𝓡 2) (𝓡 3) (fun p : S2 => (p : E3)) (m x)) huw
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := E2) (V₂ := E2)
      (f := (mfderiv (𝓡 2) (𝓡 2) m x).toLinearMap) rfl).mp hinj⟩
  have hlocal := Poincare.emz
    hV (hm.mono inter_subset_left) hbij
  refine ⟨m, heq, ?_, fun x hx => hlocal ⟨x, bXd hx⟩⟩
  intro x hx y hy hxy
  apply hGi hx hy
  rw [← heq hx, ← heq hy]
  exact congrArg Subtype.val hxy
end Poincare.Manifold.kG.Reverse
end
end
section
noncomputable section
open Set Metric
namespace Poincare.Manifold.kG.akl
private abbrev E2 := Qa Real (Fin 2)
def bJT (x : E2) : Real := max |x 0| |x 1|
def de7 (r : Real) (x : E2) : E2 := (r / bJT x) ^ 2 • x
theorem zEd : Qj bJT :=
  (EuclideanSpace.proj 0).continuous.abs.max (EuclideanSpace.proj 1).continuous.abs
theorem zEe (a : Real) (x : E2) :
    bJT (a • x) = |a| * bJT x := by
  simp only [bJT, PiLp.smul_apply, smul_eq_mul, abs_mul]
  exact (mul_max_of_nonneg _ _ (abs_nonneg a)).symm
theorem qr1 {r : Real} (hr : 0 < r) {x : E2}
    (hx : 0 < bJT x) : bJT (de7 r x) = r ^ 2 / bJT x := by
  rw [de7, zEe, abs_of_nonneg (sq_nonneg _)]
  field_simp
theorem qr2 {r : Real} (hr : 0 < r) {x : E2}
    (hx : 0 < bJT x) : de7 r (de7 r x) = x := by
  have hg := qr1 hr hx
  change (r / bJT (de7 r x)) ^ 2 •
    ((r / bJT x) ^ 2 • x) = x
  rw [hg, smul_smul]
  have jg : (r / (r ^ 2 / bJT x)) ^ 2 * (r / bJT x) ^ 2 = 1 := by
    field_simp
  rw [jg, one_smul]
theorem zEf {r : Real} (hr : 0 < r) :
    InjOn (de7 r) {x | 0 < bJT x} := by
  intro x hx y hy hxy
  have hh := congrArg (de7 r) hxy
  simpa only [qr2 hr hx, qr2 hr hy] using hh
theorem qr3 {r : Real} (hr : 0 < r) :
    Qt (de7 r) {x | r ≤ bJT x} := by
  apply (((continuousOn_const.div zEd.continuousOn
    (fun x hx => ne_of_gt (hr.trans_le hx))).pow 2).smul continuousOn_id)
theorem j6M {r : Real} (hr : 0 < r) {x : E2}
    (hx : bJT x = r) : de7 r x = x := by
  simp [de7, hx, ne_of_gt hr]
theorem qr4 {r : Real} (hr : 0 < r) {x : E2}
    (hx : r ≤ bJT x) :
    |de7 r x 0| ≤ r ∧ |de7 r x 1| ≤ r := by
  have hm : 0 < bJT x := hr.trans_le hx
  have hbound : bJT (de7 r x) ≤ r := by
    rw [qr1 hr hm, div_le_iff₀ hm]
    nlinarith
  exact ⟨(le_max_left _ _).trans hbound, (le_max_right _ _).trans hbound⟩
end Poincare.Manifold.kG.akl
end
end
section
open Set Metric Function
open scoped ContDiff Manifold
namespace Poincare.Manifold.kG.Plane
theorem fqN (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ → ℝ, Qc ℝ ∞ τ ∧
      (∀ z, 0 ≤ τ z ∧ τ z ≤ 1) ∧
      (∀ z ∈ Icc a b, τ z = 1) ∧
      ∀ z, z ≤ a - ε ∨ b + ε ≤ z → τ z = 0 := by
  let τ : ℝ → ℝ := fun z => Real.smoothTransition ((z - a + ε) / ε) *
    Real.smoothTransition ((b + ε - z) / ε)
  have hτ : Qc ℝ ∞ τ :=
    (Real.smoothTransition.contDiff.comp
      (((contDiff_id.sub contDiff_const).add contDiff_const).div_const ε)).mul
        (Real.smoothTransition.contDiff.comp
          ((contDiff_const.sub contDiff_id).div_const ε))
  refine ⟨τ, hτ, ?_, ?_, ?_⟩
  · intro z
    dsimp only [τ]
    constructor
    · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    · nlinarith [Real.smoothTransition.nonneg ((z - a + ε) / ε),
        Real.smoothTransition.nonneg ((b + ε - z) / ε),
        Real.smoothTransition.le_one ((z - a + ε) / ε),
        Real.smoothTransition.le_one ((b + ε - z) / ε)]
  · intro z hz
    have hl : 1 ≤ (z - a + ε) / ε := (le_div_iff₀ hε).2 (by linarith [hz.1])
    have hr : 1 ≤ (b + ε - z) / ε := (le_div_iff₀ hε).2 (by linarith [hz.2])
    simp only [τ, Real.smoothTransition.one_of_one_le hl,
      Real.smoothTransition.one_of_one_le hr, mul_one]
  · intro z hz
    rcases hz with hz | hz
    · have h : (z - a + ε) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      simp only [τ, Real.smoothTransition.zero_of_nonpos h, zero_mul]
    · have h : (b + ε - z) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      simp only [τ, Real.smoothTransition.zero_of_nonpos h, mul_zero]
theorem mpu
    {E : Type*} [Qd E] [ProperSpace E] (l u w : ℝ) :
    Ql (Icc l u ×ˢ {x : E | |‖x‖ - 1| ≤ w}) := by
  have hs : IsClosed {x : E | |‖x‖ - 1| ≤ w} :=
    isClosed_le (continuous_norm.sub continuous_const).abs continuous_const
  have hsub : {x : E | |‖x‖ - 1| ≤ w} ⊆ closedBall 0 (1 + w) := by
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    change |‖x‖ - 1| ≤ w at hx
    linarith [le_abs_self (‖x‖ - 1)]
  exact isCompact_Icc.prod ((isCompact_closedBall 0 (1 + w)).of_isClosed_subset hs hsub)
theorem zwj
    {E : Type*} [Qd E] [Qs ℝ E] [FiniteDimensional ℝ E]
    (β : ℝ → ℝ) (hβ : Qc ℝ ∞ β) (hβ0 : β 0 = 1)
    (a d : ℝ × E → ℝ) (ha : Qc ℝ ∞ a) (hd : Qc ℝ ∞ d)
    {A B r l u : ℝ} (hderiv : ∀ x, |deriv β x| ≤ B)
    (cQ : ∀ v, B * |d v| < 1) (hcenter : ∀ v, |a v| ≤ A)
    (hsupport : ∀ x, r ≤ |x| → β x = 0) (hr : 0 < r) (oT : A + r < 1)
    (htime : ∀ v : ℝ × E, v.1 ∉ Icc l u → d v = 0) :
    ∃ R : (ℝ × E) ≃ₘ[ℝ] (ℝ × E),
      (∀ p, R p = cDm
        (fun v : (ℝ × E) × ℝ => v.2 + β (v.2 - a v.1) * d v.1) p) ∧
      (∀ p, (R p).1 = p.1 ∧ (R.symm p).1 = p.1) ∧
      (∀ p, p.1 ∉ Icc l u ∨ A + r ≤ |‖p.2‖ - 1| → R p = p) ∧
      (∀ z : ℝ, ∀ q : E, ‖q‖ = 1 →
        R (z, (1 + a (z, q)) • q) = (z, (1 + a (z, q) + d (z, q)) • q)) ∧
      Qo (fun p => R p - p) ∧
      Qo (fun p => R.symm p - p) := by
  obtain ⟨D, hD, hmono, htail, qsd⟩ :=
    qr9 β hβ hβ0 a d ha hd hderiv cQ hcenter hsupport
  have u7 (p : (ℝ × E) × ℝ) : (D p).1 = p.1 := by rw [hD]
  have hfix (p : (ℝ × E) × ℝ) (hp : A + r ≤ |p.2|) : D p = p := by
    apply htail
    by_cases hs : 0 ≤ p.2
    · exact Or.inr (by simpa only [abs_of_nonneg hs] using hp)
    · left
      rw [abs_of_neg (lt_of_not_ge hs)] at hp
      linarith
  obtain ⟨R, hR, _, bfi, er9⟩ :=
    zEt D u7 oT hmono hfix
  let F : (ℝ × E) × ℝ → ℝ := fun v => v.2 + β (v.2 - a v.1) * d v.1
  have hF : (fun v => (D v).2) = F := funext (fun v => congrArg Prod.snd (hD v))
  have fQY (p : ℝ × E) : R p = cDm F p := by rw [hR, hF]
  have nT (p : ℝ × E)
      (hp : p.1 ∉ Icc l u ∨ A + r ≤ |‖p.2‖ - 1|) : R p = p := by
    rcases hp with hp | hp
    · rw [fQY]
      apply mr9
      simp only [F, htime (p.1, NormedSpace.normalize p.2) hp, mul_zero, add_zero]
    · exact bfi p hp
  have r7 (z : ℝ) (q : E) (hq : ‖q‖ = 1) :
      R (z, (1 + a (z, q)) • q) = (z, (1 + a (z, q) + d (z, q)) • q) := by
    have anc : -1 < a (z, q) := by linarith [(abs_le.mp (hcenter (z, q))).1]
    rw [fQY, msa F z q hq anc]
    simp only [F, sub_self, hβ0, one_mul, add_assoc]
  let K : Set (ℝ × E) := Icc l u ×ˢ {x : E | |‖x‖ - 1| ≤ A + r}
  have hK : Ql K := mpu l u (A + r)
  have cDa (p : ℝ × E) (hp : p ∉ K) : R p = p := by
    apply nT
    by_cases hz : p.1 ∈ Icc l u
    · right
      have hn : ¬ |‖p.2‖ - 1| ≤ A + r := fun h => hp ⟨hz, h⟩
      exact (lt_of_not_ge hn).le
    · exact Or.inl hz
  refine ⟨R, fQY, er9, nT, r7, ?_, ?_⟩
  · exact HasCompactSupport.intro hK (fun p hp => sub_eq_zero.mpr (cDa p hp))
  · apply HasCompactSupport.intro hK
    intro p hp
    apply sub_eq_zero.mpr
    have h := congrArg R.symm (cDa p hp)
    simpa only [R.symm_apply_apply] using h.symm
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
section Pointwise
variable {E : Type*} [Qd E] [Qk ℝ E] {F : Type*}
noncomputable def dV9 (T : ℝ) (e : ℂ ≃ₗᵢ[ℝ] E)
    (γ : ℝ → F) (q : sphere (0 : E) 1) : F :=
  γ ((T / (2 * Real.pi)) * ccB e (0, (q : E)))
theorem f2L {T : ℝ} (hT : 0 < T)
    (e : ℂ ≃ₗᵢ[ℝ] E) {γ : ℝ → F} (hγ : Periodic γ T) (s : ℝ) :
    dV9 T e γ (aSl e s) =
      γ ((T / (2 * Real.pi)) * s) := by
  let α := ccB e (0, (aSl e s : E))
  have heq : Circle.exp α = Circle.exp s := by
    apply Subtype.ext
    apply e.injective
    exact congrArg Subtype.val
      (j6N e 0 (aSl e s))
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp heq
  have hτ : 2 * Real.pi ≠ 0 := by positivity
  have jg : (T / (2 * Real.pi)) * α =
      (T / (2 * Real.pi)) * s + (m : ℝ) * T := by
    rw [hm]
    field_simp
  change γ ((T / (2 * Real.pi)) * α) = _
  rw [jg]
  exact hγ.int_mul m _
theorem qr7 {T : ℝ} (hT : 0 < T)
    (e : ℂ ≃ₗᵢ[ℝ] E) {γ : ℝ → F} (hγ : Periodic γ T)
    (a : ℝ) (q : sphere (0 : E) 1) :
    dV9 T e γ q =
      γ ((T / (2 * Real.pi)) * ccB e (a, (q : E))) := by
  have h := f2L hT e hγ
    (ccB e (a, (q : E)))
  rwa [j6N] at h
theorem qoQ {T : ℝ} (hT : 0 < T)
    (e : ℂ ≃ₗᵢ[ℝ] E) {γ : ℝ → F} (hγ : Periodic γ T)
    (hinj : InjOn γ (Ico 0 T)) : Injective (dV9 T e γ) := by
  have hτ : 0 < 2 * Real.pi := by positivity
  have hc : 0 < T / (2 * Real.pi) := div_pos hT hτ
  have hrep (q : sphere (0 : E) 1) :
      ∃ s ∈ Ico (0 : ℝ) (2 * Real.pi), aSl e s = q := by
    obtain ⟨u, hu⟩ := fqJ e q
    let m : ℤ := ⌊u / (2 * Real.pi)⌋
    have hlo : (m : ℝ) * (2 * Real.pi) ≤ u :=
      (le_div_iff₀ hτ).mp (Int.floor_le _)
    have hhi : u < ((m : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ hτ).mp (Int.lt_floor_add_one _)
    refine ⟨u - m * (2 * Real.pi), ⟨by linarith, by nlinarith⟩, ?_⟩
    exact ((iGO e).sub_int_mul_eq m).trans hu
  have abK {s : ℝ} (hs : s ∈ Ico (0 : ℝ) (2 * Real.pi)) :
      (T / (2 * Real.pi)) * s ∈ Ico (0 : ℝ) T := by
    refine ⟨mul_nonneg hc.le hs.1, ?_⟩
    calc
      (T / (2 * Real.pi)) * s < (T / (2 * Real.pi)) * (2 * Real.pi) :=
        mul_lt_mul_of_pos_left hs.2 hc
      _ = T := div_mul_cancel₀ _ hτ.ne'
  intro q r heq
  obtain ⟨s, hs, hsq⟩ := hrep q
  obtain ⟨t, ht, htr⟩ := hrep r
  rw [← hsq, ← htr, f2L hT e hγ,
    f2L hT e hγ] at heq
  have hst : s = t := mul_left_cancel₀ hc.ne' (hinj (abK hs) (abK ht) heq)
  exact hsq.symm.trans ((congrArg (aSl e) hst).trans htr)
theorem zwI {T : ℝ} (hT : 0 < T)
    (e : ℂ ≃ₗᵢ[ℝ] E) {γ : ℝ → F} (hγ : Periodic γ T) :
    range (dV9 T e γ) = range γ := by
  apply Subset.antisymm
  · rintro y ⟨q, rfl⟩
    exact ⟨_, rfl⟩
  · rintro y ⟨t, rfl⟩
    refine ⟨aSl e (((2 * Real.pi) / T) * t), ?_⟩
    rw [f2L hT e hγ]
    congr 1
    field_simp
end Pointwise
section Smooth
variable {E : Type*} [Qd E] [Qs ℝ E]
  [Fact (Module.finrank ℝ E = 2)]
theorem qr8 (e : ℂ ≃ₗᵢ[ℝ] E)
    (a : ℝ) (q : sphere (0 : E) 1)
    (hq : e.symm (q : E) * (Circle.exp (-a) : ℂ) ∈ Complex.slitPlane) :
    Qw (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun q' : sphere (0 : E) 1 => ccB e (a, (q' : E))) q := by
  have h := (mpc e (k := ∞)).contDiffAt
    ((j5n e).mem_nhds (x := (a, (q : E))) hq)
  exact h.contMDiffAt.comp q
    (contMDiffAt_const.prodMk_space
      (contMDiff_coe_sphere (E := E) (n := 1) (m := ∞)).contMDiffAt)
variable {F : Type*} [Qd F] [Qk ℝ F]
theorem j5m {V : Type*} [Qd V]
    [Qk ℝ V] {T : ℝ} (hT : 0 < T) (e : ℂ ≃ₗᵢ[ℝ] E)
    (γ : V → ℝ → F) (hγ : Qc ℝ ∞ (fun x : V × ℝ => γ x.1 x.2))
    (hper : ∀ z, Periodic (γ z) T) :
    Qf (𝓘(ℝ, V).prod (𝓡 1)) 𝓘(ℝ, F) ∞
      (fun x : V × sphere (0 : E) 1 => dV9 T e (γ x.1) x.2) := by
  intro x
  obtain ⟨a, ha⟩ := fqJ e x.2
  have hdomain := mr6 e a a
    (by simp only [sub_self, mem_Ioo]; exact ⟨neg_neg_of_pos Real.pi_pos, Real.pi_pos⟩)
  rw [ha] at hdomain
  have hA := qr8 e a x.2 hdomain
  have hc : Qc ℝ ∞ (fun t : ℝ => (T / (2 * Real.pi)) * t) :=
    contDiff_const.mul contDiff_id
  have ajQ := hc.contMDiff.contMDiffAt.comp x.2 hA
  have hpair : Qw (𝓘(ℝ, V).prod (𝓡 1)) 𝓘(ℝ, V × ℝ) ∞
      (fun y : V × sphere (0 : E) 1 =>
        (y.1, (T / (2 * Real.pi)) * ccB e (a, (y.2 : E)))) x :=
    contMDiffAt_fst.prodMk_space (ajQ.comp x contMDiffAt_snd)
  apply (hγ.contMDiff.contMDiffAt.comp x hpair).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun y => qr7 hT e (hper y.1) a y.2)
theorem qoR {T : ℝ} (hT : 0 < T)
    (e : ℂ ≃ₗᵢ[ℝ] E) {γ : ℝ → F} (hper : Periodic γ T)
    (hγ : Qc ℝ ∞ γ) (hder : ∀ t, deriv γ t ≠ 0)
    (q : sphere (0 : E) 1) :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, F) (dV9 T e γ) q) := by
  obtain ⟨a, ha⟩ := fqJ e q
  have hdomain := mr6 e a a
    (by simp only [sub_self, mem_Ioo]; exact ⟨neg_neg_of_pos Real.pi_pos, Real.pi_pos⟩)
  rw [ha] at hdomain
  let A : sphere (0 : E) 1 → ℝ := fun p =>
    (T / (2 * Real.pi)) * ccB e (a, (p : E))
  let B : ℝ → sphere (0 : E) 1 := fun t => aSl e (((2 * Real.pi) / T) * t)
  have hc : Qc ℝ ∞ (fun t : ℝ => (T / (2 * Real.pi)) * t) :=
    contDiff_const.mul contDiff_id
  have hA : Qw (𝓡 1) 𝓘(ℝ, ℝ) ∞ A q :=
    hc.contMDiff.contMDiffAt.comp q
      (qr8 e a q hdomain)
  have hB : Qf 𝓘(ℝ, ℝ) (𝓡 1) ∞ B :=
    (j5u e).comp
      ((contDiff_const.mul contDiff_id).contMDiff)
  have hleft : B ∘ A = id := by
    funext p
    change aSl e
      (((2 * Real.pi) / T) * ((T / (2 * Real.pi)) *
        ccB e (a, (p : E)))) = p
    have hcancel : ((2 * Real.pi) / T) * ((T / (2 * Real.pi)) *
        ccB e (a, (p : E))) = ccB e (a, (p : E)) := by
      field_simp
    rw [hcancel]
    exact j6N e a p
  have hchain := mfderiv_comp q (hB.contMDiffAt.mdifferentiableAt (by simp))
    (hA.mdifferentiableAt (by simp))
  rw [hleft, mfderiv_id] at hchain
  have hAi : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) A q) := by
    intro v w hv
    have hh := congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) B (A q)) hv
    change ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) B (A q)).comp
      (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) A q)) v =
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) B (A q)).comp
        (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) A q)) w at hh
    rw [← hchain] at hh
    exact hh
  have hγi : Injective (fderiv ℝ γ (A q)) := by
    intro v w hv
    simp only [fderiv_eq_smul_deriv] at hv
    exact (smul_left_injective ℝ (hder (A q))) hv
  have heq : dV9 T e γ = γ ∘ A :=
    funext (fun p => qr7 hT e hper a p)
  rw [heq, mfderiv_comp q (hγ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    (hA.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact hγi.comp hAi
end Smooth
end Poincare.Manifold.kG.Plane
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.cDe
private abbrev E1 := Qa Real (Fin 1)
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
theorem qqr
    (A R : Qh (𝓡 2) (𝓡 2) E2 E2 ∞)
    {w a : Real} (hw : 0 < w) (ha : 0 < a) (haw : a < w)
    (u6 : ∀ s ∈ Ioo (-w) w,
      R (WithLp.toLp 2 ![s, 0]) ∈ A '' sphere (0 : E2) 1) :
    ∃ r : Real, 1 < r ∧ a * r < w ∧ ∃ f : E1 → S1,
      InjOn f (closedBall 0 r) ∧
      (∀ x ∈ closedBall (0 : E1) r,
        Qv (𝓡 1) (𝓡 1) ∞ f x) ∧
      ∀ x ∈ closedBall (0 : E1) r,
        A (f x) = R (WithLp.toLp 2 ![a * x 0, 0]) := by
  classical
  have hratio : 1 < w / a := (lt_div_iff₀ ha).mpr (by simpa using haw)
  obtain ⟨r, hr, hrw⟩ := exists_between hratio
  have har : a * r < w := by
    have := (lt_div_iff₀ ha).mp hrw
    simpa only [mul_comm] using this
  let L : E1 → E2 := fun x => WithLp.toLp 2 ![a * x 0, 0]
  have hL : Qc Real ∞ L := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 1)).contDiff
    · exact contDiff_const
  let U : Opens E1 := ⟨(fun x : E1 => a * x 0) ⁻¹' Ioo (-w) w,
    isOpen_Ioo.preimage (continuous_const.mul
      (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 1)).continuous)⟩
  have hmem (x : E1) (hx : x ∈ U) : A.symm (R (L x)) ∈ sphere (0 : E2) 1 := by
    obtain ⟨y, hy, hye⟩ := u6 (a * x 0) hx
    rw [← hye, A.symm_apply_apply]
    exact hy
  have hzero : (0 : E1) ∈ U := by
    change a * (0 : E1) 0 ∈ Ioo (-w) w
    simp only [PiLp.zero_apply, mul_zero, mem_Ioo]
    exact ⟨neg_neg_of_pos hw, hw⟩
  let p : S1 := ⟨A.symm (R (L 0)), hmem 0 hzero⟩
  let f : E1 → S1 := fun x => if hx : x ∈ U then ⟨A.symm (R (L x)), hmem x hx⟩ else p
  have aeh (x : E1) (hx : x ∈ U) : (f x : E2) = A.symm (R (L x)) := by
    simp only [f, dif_pos hx]
  have hfV : Qf (𝓡 1) (𝓡 1) ∞ (fun x : U => f (x : E1)) := by
    have h := (A.symm.contMDiff.comp (R.contMDiff.comp
      (hL.contMDiff.comp contMDiff_subtype_val))).codRestrict_sphere (n := 1)
        (fun x : U => hmem x x.property)
    convert! h using 1
    funext x
    exact Subtype.ext (aeh x x.property)
  have hfs : Qg (𝓡 1) (𝓡 1) ∞ f U := by
    intro x hx
    exact (contMDiffAt_subtype_iff.mp (hfV ⟨x, hx⟩)).contMDiffWithinAt
  let C : E2 → E1 := fun y => WithLp.toLp 2 ![y 0 / a]
  have hC : Qc Real ∞ C := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.div_const a
  let T : S1 → E1 := fun q => C (R.symm (A q))
  have hT : Qf (𝓡 1) (𝓡 1) ∞ T :=
    hC.contMDiff.comp (R.symm.contMDiff.comp (A.contMDiff.comp contMDiff_coe_sphere))
  have hleft (x : E1) (hx : x ∈ U) : T (f x) = x := by
    dsimp [T]
    rw [aeh x hx, A.apply_symm_apply, R.symm_apply_apply]
    ext i
    fin_cases i
    change a * x 0 / a = x 0
    field_simp
  have hbij (x : E1) (hx : x ∈ U) : Bijective (mfderiv (𝓡 1) (𝓡 1) f x) := by
    have hfx := hfs.contMDiffAt (U.isOpen.mem_nhds hx)
    have heq : T ∘ f =ᶠ[𝓝 x] id := by
      filter_upwards [U.isOpen.mem_nhds hx] with y hy
      exact hleft y hy
    have hchain := mfderiv_comp x ((hT (f x)).mdifferentiableAt (by simp))
      (hfx.mdifferentiableAt (by simp))
    have aap := heq.mfderiv_eq (I := 𝓡 1) (I' := 𝓡 1)
    rw [hchain, mfderiv_id] at aap
    have hinj : Injective (mfderiv (𝓡 1) (𝓡 1) f x) := by
      intro u v huv
      have hh := congrArg (mfderiv (𝓡 1) (𝓡 1) T (f x)) huv
      have hu := congrArg (fun D => D u) aap
      have hv := congrArg (fun D => D v) aap
      exact hu.symm.trans (hh.trans hv)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := E1) (V₂ := E1) (f := (mfderiv (𝓡 1) (𝓡 1) f x).toLinearMap) rfl).mp hinj⟩
  have hsub : closedBall (0 : E1) r ⊆ U := by
    intro x hx
    have hnorm : ‖x‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hx
    have bVx : |x 0| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have jU : |x 0| ≤ r := bVx.trans hnorm
    have hbound : |a * x 0| < w := by
      rw [abs_mul, abs_of_pos ha]
      exact (mul_le_mul_of_nonneg_left jU ha.le).trans_lt har
    exact abs_lt.mp hbound
  refine ⟨r, hr, har, f, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [← hleft x (hsub hx), ← hleft y (hsub hy), hxy]
  · intro x hx
    exact Poincare.emz
      U.isOpen hfs hbij ⟨x, hsub hx⟩
  · intro x hx
    rw [aeh x (hsub hx), A.apply_symm_apply]
end Poincare.Manifold.kG.akl.cDe
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Nested
private abbrev E1 := Qa Real (Fin 1)
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
theorem qpM
    (A R : Qh (𝓡 2) (𝓡 2) E2 E2 ∞) (c : Real)
    {a w : Real} (ha : 0 < a) (haw : a < w)
    (u6 : ∀ s ∈ Ioo (-w) w,
      R (WithLp.toLp 2 ![s, c]) ∈ A '' sphere (0 : E2) 1) :
    ∃ e : Qe E1 S1,
      closedBall (0 : E1) a ⊆ e.source ∧
      Qg (𝓡 1) (𝓡 1) ∞ e e.source ∧
      Qg (𝓡 1) (𝓡 1) ∞ e.symm e.target ∧
      ∀ x ∈ closedBall (0 : E1) a,
        A (e x) = R (WithLp.toLp 2 ![x 0, c]) := by
  let G : E1 → E2 := fun x => A.symm (R (WithLp.toLp 2 ![x 0, c]))
  let H : E2 → E1 := fun y => WithLp.toLp 2 ![(R.symm (A y)) 0]
  have hG : Qc Real ∞ G := by
    apply A.symm.contMDiff.contDiff.comp
    apply R.contMDiff.contDiff.comp
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 1)).contDiff
    · exact contDiff_const
  have hH : Qc Real ∞ H := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.comp
      (R.symm.contMDiff.contDiff.comp A.contMDiff.contDiff)
  have hHG : H ∘ G = id := by
    funext x
    ext i
    fin_cases i
    simp [H, G]
  have hGi : Injective G := by
    intro x y hxy
    have h := congrArg H hxy
    exact (congrFun hHG x).symm.trans (h.trans (congrFun hHG y))
  have djs (x : E1) : Injective (fderiv Real G x) := by
    have hc := fderiv_comp x (hH.differentiable (by simp) (G x))
      (hG.differentiable (by simp) x)
    rw [hHG, fderiv_id] at hc
    intro u v huv
    have hh := congrArg (fderiv Real H (G x)) huv
    change ((fderiv Real H (G x)).comp (fderiv Real G x)) u =
      ((fderiv Real H (G x)).comp (fderiv Real G x)) v at hh
    simpa only [← hc, ContinuousLinearMap.id_apply] using hh
  have hmem (x : E1) (hx : x ∈ closedBall (0 : E1) a) :
      G x ∈ sphere (0 : E2) 1 := by
    have hnorm : ‖x‖ ≤ a := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hx0 : |x 0| ≤ a := (PiLp.norm_apply_le x 0).trans hnorm
    have he := u6 (x 0) ⟨by linarith [(abs_le.mp hx0).1],
      by linarith [(abs_le.mp hx0).2]⟩
    rcases he with ⟨y, hy, he⟩
    change A.symm (R (WithLp.toLp 2 ![x 0, c])) ∈ _
    rw [← he, A.symm_apply_apply]
    exact hy
  let p0 : S1 := ⟨G 0, hmem 0 (mem_closedBall_self ha.le)⟩
  let m : E1 → S1 := Plane.aNj p0 ∘ G
  let N : E1 → E2 := fun x => m x
  let U : Set E1 := G ⁻¹' ({0} : Set E2)ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage hG.continuous
  have b5u : closedBall (0 : E1) a ⊆ U := by
    intro x hx
    exact ne_zero_of_mem_unit_sphere ⟨G x, hmem x hx⟩
  have hm : Qg (𝓡 1) (𝓡 1) ∞ m U :=
    (Plane.eeD (n := 1) (m := ∞) p0).comp
      hG.contMDiff.contMDiffOn (fun _ hx => hx)
  have hN : Ja Real ∞ N U :=
    (contMDiff_coe_sphere.comp_contMDiffOn hm).contDiffOn
  have heq : EqOn N G (closedBall (0 : E1) a) := by
    intro x hx
    exact congrArg Subtype.val
      (Plane.cDd p0 ⟨G x, hmem x hx⟩)
  have hUD : UniqueDiffOn Real (closedBall (0 : E1) a) :=
    uniqueDiffOn_convex (convex_closedBall (0 : E1) a) (by
      rw [interior_closedBall (0 : E1) ha.ne']
      exact ⟨0, mem_ball_self ha⟩)
  have hder (x : E1) (hx : x ∈ closedBall (0 : E1) a) :
      fderiv Real N x = fderiv Real G x := by
    rw [← fderivWithin_eq_fderiv (hUD x hx)
      ((hN.contDiffAt (hU.mem_nhds (b5u hx))).differentiableAt (by simp)),
      ← fderivWithin_eq_fderiv (hUD x hx) (hG.differentiable (by simp) x)]
    exact fderivWithin_congr' heq hx
  let V : Set E1 := U ∩ {x | Injective (fderiv Real N x)}
  have hV : IsOpen V :=
    (hN.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage
      hU ContinuousLinearMap.isOpen_injective
  have bXd : closedBall (0 : E1) a ⊆ V := by
    intro x hx
    refine ⟨b5u hx, ?_⟩
    change Injective (fderiv Real N x)
    rw [hder x hx]
    exact djs x
  have hbij (x : E1) (hx : x ∈ V) : Bijective (mfderiv (𝓡 1) (𝓡 1) m x) := by
    have hmx := hm.contMDiffAt (hU.mem_nhds hx.1)
    have hchain := mfderiv_comp x
      ((contMDiff_coe_sphere (n := 1) (m := ∞) (m x)).mdifferentiableAt (by simp))
      (hmx.mdifferentiableAt (by simp))
    have hinj : Injective (mfderiv (𝓡 1) (𝓡 1) m x) := by
      intro u v huv
      apply hx.2
      have dAi : fderiv Real N x =
          (mfderiv (𝓡 1) (𝓡 2) (fun p : S1 => (p : E2)) (m x)).comp
            (mfderiv (𝓡 1) (𝓡 1) m x) := by
        rw [← mfderiv_eq_fderiv]
        exact hchain
      rw [dAi]
      exact congrArg (mfderiv (𝓡 1) (𝓡 2) (fun p : S1 => (p : E2)) (m x)) huv
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := E1) (V₂ := E1)
      (f := (mfderiv (𝓡 1) (𝓡 1) m x).toLinearMap) rfl).mp hinj⟩
  have hlocal := Poincare.emz
    hV (hm.mono inter_subset_left) hbij
  have hmi : InjOn m (closedBall (0 : E1) a) := by
    intro x hx y hy hxy
    apply hGi
    rw [← heq hx, ← heq hy]
    exact congrArg Subtype.val hxy
  obtain ⟨e, he, _, hem, hes, hei⟩ :=
    Poincare.c0q (isCompact_closedBall 0 a)
      hmi (fun x hx => hlocal ⟨x, bXd hx⟩)
  refine ⟨e, he, hes, hei, ?_⟩
  intro x hx
  rw [hem (he hx)]
  change A (N x) = _
  rw [heq hx]
  exact A.apply_symm_apply _
end Poincare.Manifold.kG.akl.Nested
end
end
section
noncomputable section
open Set Metric Function
namespace Poincare.Manifold.kG.akl.Terminal
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
variable {I J X : Type*} [Finite I] [Finite J] [Qb X] [T2Space X]
theorem zA1
    (C : I → S1 → X) (D : J → S1 → X)
    (hC : ∀ i, Qj (C i)) (hD : ∀ j, Qj (D j))
    (bgc : Pairwise (fun i j => Disjoint (range (C i)) (range (C j))))
    (bbj : Pairwise (fun i j => Disjoint (range (D i)) (range (D j))))
    (hunion : (⋃ i, range (C i)) = ⋃ j, range (D j))
    {i : I} {j : J} {x : X} (hxC : x ∈ range (C i)) (hxD : x ∈ range (D j)) :
    range (C i) = range (D j) := by
  let : Qz S1 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by simp [← Module.finrank_eq_rank, E2]) (0 : E2) zero_le_one)
  have hCi := Poincare.Topology.eeQ
    (fun k => range (C k)) (fun k => (isCompact_range (hC k)).isClosed)
    (fun k => isPreconnected_range (hC k)) bgc rfl hxC
  have hDj := Poincare.Topology.eeQ
    (fun k => range (D k)) (fun k => (isCompact_range (hD k)).isClosed)
    (fun k => isPreconnected_range (hD k)) bbj hunion.symm hxD
  exact hCi.symm.trans hDj
theorem zA2
    (C : I → S1 → X) (D : J → S1 → X)
    (hC : ∀ i, Qj (C i)) (hD : ∀ j, Qj (D j))
    (bgc : Pairwise (fun i j => Disjoint (range (C i)) (range (C j))))
    (bbj : Pairwise (fun i j => Disjoint (range (D i)) (range (D j))))
    (hunion : (⋃ i, range (C i)) = ⋃ j, range (D j)) :
    ∃ E : I ≃ J, ∀ i, range (C i) = range (D (E i)) := by
  classical
  let q : S1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hm (i : I) : ∃ j, C i q ∈ range (D j) :=
    mem_iUnion.mp (hunion.subset (mem_iUnion_of_mem i (mem_range_self q)))
  choose j hj using hm
  have heq (i : I) : range (C i) = range (D (j i)) :=
    zA1 C D hC hD bgc bbj hunion
      (mem_range_self q) (hj i)
  have hji : Injective j := by
    intro i k hik
    have hEq : range (C i) = range (C k) := by rw [heq i, heq k, hik]
    by_contra hne
    exact disjoint_left.mp (bgc hne)
      (mem_range_self q) (hEq.subset (mem_range_self q))
  have hjs : Surjective j := by
    intro k
    obtain ⟨i, hi⟩ := mem_iUnion.mp
      (hunion.superset (mem_iUnion_of_mem k (mem_range_self q)))
    refine ⟨i, ?_⟩
    by_contra hne
    exact disjoint_left.mp (bbj hne) ((heq i).subset hi) (mem_range_self q)
  exact ⟨Equiv.ofBijective j ⟨hji, hjs⟩, heq⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := Metric.sphere (0 : E3) 1
theorem mrx
    {h : S2 → Real} (hh : Qf (𝓡 2) 𝓘(Real, Real) ∞ h)
    {q : S2} (l7 : mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0)
    {b : Real} (hqb : h q = b) {U : Set S2} (hU : IsOpen U) (hqU : q ∈ U) :
    (∃ x ∈ U, h x < b) ∧ (∃ y ∈ U, b < h y) := by
  constructor
  · by_contra hnone
    have hmin : IsLocalMin h q := by
      filter_upwards [hU.mem_nhds hqU] with x hx
      rw [hqb]
      exact le_of_not_gt (fun hxb => hnone ⟨x, hx, hxb⟩)
    exact l7 (Poincare.Geometry.Manifold.b8N hh hmin)
  · by_contra hnone
    have hmax : IsLocalMax h q := by
      filter_upwards [hU.mem_nhds hqU] with y hy
      rw [hqb]
      exact le_of_not_gt (fun hby => hnone ⟨y, hy, hby⟩)
    apply l7
    have hn := Poincare.Geometry.Manifold.b8N hh.neg hmax.neg
    change mfderiv (𝓡 2) 𝓘(Real, Real) (-h) q = 0 at hn
    rw [mfderiv_neg] at hn
    exact neg_eq_zero.mp hn
theorem zBK
    {h : S2 → Real} (hh : Qf (𝓡 2) 𝓘(Real, Real) ∞ h)
    {q : S2} (l7 : mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0)
    {b : Real} (hqb : h q = b) {U : Set S2} (hU : IsOpen U) (hqU : q ∈ U)
    (l : S2 → Real) (hl : Qj l) (hlq : l q < 0) :
    (∃ x ∈ U, h x < b ∧ l x < 0) ∧ (∃ y ∈ U, b < h y ∧ l y < 0) := by
  obtain ⟨⟨x, hx, hxb⟩, ⟨y, hy, hby⟩⟩ := mrx
    hh l7 hqb (hU.inter (isOpen_lt hl continuous_const)) ⟨hqU, hlq⟩
  exact ⟨⟨x, hx.1, hxb, hx.2⟩, ⟨y, hy.1, hby, hy.2⟩⟩
theorem zBL
    {h : S2 → Real} (hh : Qf (𝓡 2) 𝓘(Real, Real) ∞ h)
    {q : S2} (l7 : mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0)
    {b : Real} (hqb : h q = b) {U : Set S2} (hU : IsOpen U) (hqU : q ∈ U)
    (l : S2 → Real) (hl : Qj l) (hlq : 0 < l q) :
    (∃ x ∈ U, h x < b ∧ 0 < l x) ∧ (∃ y ∈ U, b < h y ∧ 0 < l y) := by
  obtain ⟨⟨x, hx, hxb⟩, ⟨y, hy, hby⟩⟩ := mrx
    hh l7 hqb (hU.inter (isOpen_lt continuous_const hl)) ⟨hqU, hlq⟩
  exact ⟨⟨x, hx.1, hxb, hx.2⟩, ⟨y, hy.1, hby, hy.2⟩⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set
namespace Poincare.Manifold.kG.Plane
variable {n : ℕ}
def atr (a b : Fin n) : ℕ := (b - a).val
theorem cK1 (a b : Fin n) : atr a b < n := (b - a).isLt
theorem cUs (a b : Fin n) :
    (finRotate n)^[atr a b] a = b := by
  let : NeZero n := a.neZero
  calc
    _ = a + (b - a) := by
      simpa only [atr, finCycle_apply] using
        (congrFun (finCycle_eq_finRotate_iterate (k := b - a)) a).symm
    _ = b := by abel
theorem j6Q (a : Fin n) (t : ℕ) (ht : t < n) :
    atr a ((finRotate n)^[t] a) = t := by
  let : NeZero n := a.neZero
  have alH : (finRotate n)^[t] a = a + (⟨t, ht⟩ : Fin n) := by
    simpa only [finCycle_apply] using
      (congrFun (finCycle_eq_finRotate_iterate (k := (⟨t, ht⟩ : Fin n))) a).symm
  simp only [atr, alH, add_sub_cancel_left]
theorem gOm (a : Fin n) : atr a a = 0 := by
  let : NeZero n := a.neZero
  simp [atr]
theorem iIj (a b : Fin n) (hab : b ≠ a) :
    atr a b + atr b a = n := by
  let : NeZero n := a.neZero
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab
  have hneg : a - b = -(b - a) := by abel
  change (b - a).val + (a - b).val = n
  rw [hneg, Fin.val_neg, if_neg hne]
  have := (b - a).isLt
  omega
theorem j6R (a b i : Fin n) :
    atr b i = if atr a i < atr a b then
      n + atr a i - atr a b else
      atr a i - atr a b := by
  let : NeZero n := a.neZero
  have hsub : i - b = (i - a) - (b - a) := by abel
  unfold atr
  rw [hsub]
  split_ifs with h
  · exact Fin.coe_sub_iff_lt.mpr h
  · exact Fin.sub_val_of_le (not_lt.mp h)
theorem qss (a b : Fin n) (hab : b ≠ a)
    (hs : b ≠ finRotate n a) (hp : b ≠ (finRotate n).symm a) :
    2 ≤ atr a b ∧ atr a b + 1 < n := by
  have htwo (c d : Fin n) (hne : d ≠ c) (hnext : d ≠ finRotate n c) :
      2 ≤ atr c d := by
    by_contra h
    have cQ : atr c d = 0 ∨ atr c d = 1 := by omega
    have hreach := cUs c d
    rcases cQ with cQ | cQ
    · rw [cQ] at hreach
      exact hne hreach.symm
    · rw [cQ] at hreach
      exact hnext hreach.symm
  have yI := htwo a b hab hs
  have ano := htwo b a hab.symm (by
    intro h
    apply hp
    simpa only [Equiv.symm_apply_apply] using (congrArg (finRotate n).symm h).symm)
  have hsum := iIj a b hab
  exact ⟨yI, by omega⟩
theorem j6S (a : Fin n) (m : ℕ) (hm : m < n) (i : Fin n) :
    i ∈ range (aN4 a m) ↔ atr a i ≤ m := by
  constructor
  · rintro ⟨j, rfl⟩
    change atr a ((finRotate n)^[j.val] a) ≤ m
    rw [j6Q a j.val (by omega)]
    omega
  · intro hi
    exact ⟨⟨atr a i, by omega⟩, cUs a i⟩
theorem fre (a : Fin n) (m : ℕ) (hm : m < n) (i : Fin n) :
    i ∈ range (fun j : Fin m => aN4 a m j.castSucc) ↔ atr a i < m := by
  constructor
  · rintro ⟨j, rfl⟩
    change atr a ((finRotate n)^[j.val] a) < m
    rw [j6Q a j.val (j.isLt.trans hm)]
    exact j.isLt
  · intro hi
    exact ⟨⟨atr a i, hi⟩, cUs a i⟩
theorem msm (a b : Fin n) (hab : b ≠ a) :
    Disjoint
      (range (fun i : Fin (atr a b) =>
        aN4 a (atr a b) i.castSucc))
      (range (fun i : Fin (atr b a) =>
        aN4 b (atr b a) i.castSucc)) ∧
    range (fun i : Fin (atr a b) =>
      aN4 a (atr a b) i.castSucc) ∪
    range (fun i : Fin (atr b a) =>
      aN4 b (atr b a) i.castSucc) = univ := by
  have hsum := iIj a b hab
  have fO := fre a _ (cK1 a b)
  have kJ := fre b _ (cK1 b a)
  refine ⟨Set.disjoint_left.mpr ?_, subset_antisymm (subset_univ _) ?_⟩
  · intro i hi hj
    have hti := (fO i).mp hi
    have hui := (kJ i).mp hj
    have apo := j6R a b i
    rw [if_pos hti] at apo
    omega
  · intro i _
    by_cases hi : atr a i < atr a b
    · exact Or.inl ((fO i).mpr hi)
    · apply Or.inr
      apply (kJ i).mpr
      have apo := j6R a b i
      rw [if_neg hi] at apo
      have := cK1 a i
      omega
theorem qst (a b : Fin n) (hab : b ≠ a) :
    range (aN4 a (atr a b)) ∩
      range (aN4 b (atr b a)) = {a, b} := by
  have hsum := iIj a b hab
  have fO := j6S a _ (cK1 a b)
  have kJ := j6S b _ (cK1 b a)
  apply subset_antisymm
  · intro i hi
    have ht := (fO i).mp hi.1
    have hu := (kJ i).mp hi.2
    have apo := j6R a b i
    have hreach := cUs a i
    by_cases hlt : atr a i < atr a b
    · rw [if_pos hlt] at apo
      have hzero : atr a i = 0 := by omega
      rw [hzero] at hreach
      exact Or.inl hreach.symm
    · have heq : atr a i = atr a b := by omega
      rw [heq] at hreach
      exact Or.inr (hreach.symm.trans (cUs a b))
  · intro i hi
    rcases hi with hi | hi
    · change i = a at hi
      subst i
      exact ⟨(fO a).mpr (by rw [gOm]; omega),
        (kJ a).mpr le_rfl⟩
    · change i = b at hi
      subst i
      exact ⟨(fO b).mpr le_rfl,
        (kJ b).mpr (by rw [gOm]; omega)⟩
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Function
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qd E] [Qk ℝ E] {n : ℕ}
def ezs (γ : ℝ → E) (s : Fin (n + 1) → ℝ) : Polygon E n :=
  ⟨fun i => γ (s i.castSucc)⟩
theorem qnW (γ : ℝ → E) (s : Fin (n + 1) → ℝ)
    (aM0 : γ (s (Fin.last n)) = γ (s 0)) (i : Fin n) :
    (ezs γ s).edgePath ℝ i =
      AffineMap.lineMap (γ (s i.castSucc)) (γ (s i.succ)) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hnext : γ (s (finRotate (m + 1) i).castSucc) = γ (s i.succ) := by
      by_cases hi : i = Fin.last m
      · subst i
        rw [finRotate_last]
        exact aM0.symm
      · have hidx : (finRotate (m + 1) i).castSucc = i.succ := by
          apply Fin.ext
          exact coe_finRotate_of_ne_last hi
        rw [hidx]
    change AffineMap.lineMap (γ (s i.castSucc)) (γ (s (finRotate (m + 1) i).castSucc)) = _
    rw [hnext]
theorem zve (e : ℂ ≃ₗᵢ[ℝ] E)
    (γ : ℝ → E) (P : E → sphere (0 : E) 1) (hn : 3 ≤ n)
    (s : Fin (n + 1) → ℝ) (hs : StrictMono s)
    (hs0 : s 0 = 0) (hsN : s (Fin.last n) = 2 * Real.pi)
    (aM0 : γ (2 * Real.pi) = γ 0) (g : Fin n → ℝ → ℝ)
    (hmono : ∀ i, StrictMonoOn (g i) (Icc (0 : ℝ) 1))
    (himage : ∀ i, g i '' Icc (0 : ℝ) 1 = Icc (s i.castSucc) (s i.succ))
    (r8 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      P ((ezs γ s).edgePath ℝ i t) = aSl e (g i t)) :
    amq (ezs γ s) ∧
      BijOn P ((ezs γ s).boundary ℝ) univ := by
  let p := ezs γ s
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have aIG : ∀ k, s k ∈ Icc 0 (2 * Real.pi) := by
    intro k
    constructor
    · rw [← hs0]
      exact hs.monotone (Fin.zero_le k)
    · rw [← hsN]
      exact hs.monotone (Fin.le_last k)
  have hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      g i t ∈ Icc (s i.castSucc) (s i.succ) := by
    intro i t ht
    rw [← himage i]
    exact mem_image_of_mem (g i) ht
  have rP : ∀ i, g i 0 = s i.castSucc ∧ g i 1 = s i.succ := by
    intro i
    have hab : s i.castSucc ≤ s i.succ := hs.monotone (by
      change i.val ≤ i.val + 1
      omega)
    have hl : s i.castSucc ∈ g i '' Icc (0 : ℝ) 1 := by
      rw [himage i]
      exact ⟨le_rfl, hab⟩
    have hr : s i.succ ∈ g i '' Icc (0 : ℝ) 1 := by
      rw [himage i]
      exact ⟨hab, le_rfl⟩
    obtain ⟨t, ht, hgt⟩ := hl
    obtain ⟨u, hu, hgu⟩ := hr
    constructor
    · exact le_antisymm (hgt ▸ (hmono i).monotoneOn h0 ht ht.1) (hmem i 0 h0).1
    · exact le_antisymm (hmem i 1 h1).2 (hgu ▸ (hmono i).monotoneOn hu h1 hu.2)
  have u6 : ∀ i, p.edgePath ℝ i =
      AffineMap.lineMap (γ (s i.castSucc)) (γ (s i.succ)) := by
    apply qnW γ s
    simpa only [hsN, hs0] using aM0
  have j6 : ∀ i t, t ∈ Icc (0 : ℝ) 1 →
      (g i t = s i.castSucc ∨ g i t = s i.succ) →
      (t = 0 ∨ t = 1) ∧ p.edgePath ℝ i t = γ (g i t) := by
    intro i t ht he
    rcases he with he | he
    · have ht0 : t = 0 := (hmono i).injOn ht h0 (he.trans (rP i).1.symm)
      subst t
      refine ⟨Or.inl rfl, ?_⟩
      rw [u6, AffineMap.lineMap_apply_zero, (rP i).1]
    · have ht1 : t = 1 := (hmono i).injOn ht h1 (he.trans (rP i).2.symm)
      subst t
      refine ⟨Or.inr rfl, ?_⟩
      rw [u6, AffineMap.lineMap_apply_one, (rP i).2]
  have kL : ∀ i t, t ∈ Icc (0 : ℝ) 1 → g i t ∈ Icc 0 (2 * Real.pi) := by
    intro i t ht
    exact ⟨(aIG i.castSucc).1.trans (hmem i t ht).1,
      (hmem i t ht).2.trans (aIG i.succ).2⟩
  have ceR : ∀ i t, t ∈ Icc (0 : ℝ) 1 → g i t = 0 →
      (t = 0 ∨ t = 1) ∧ p.edgePath ℝ i t = γ (g i t) := by
    intro i t ht he
    apply j6 i t ht
    exact Or.inl (by linarith [(aIG i.castSucc).1, (hmem i t ht).1])
  have ivf : ∀ i t, t ∈ Icc (0 : ℝ) 1 → g i t = 2 * Real.pi →
      (t = 0 ∨ t = 1) ∧ p.edgePath ℝ i t = γ (g i t) := by
    intro i t ht he
    apply j6 i t ht
    exact Or.inr (by linarith [(aIG i.succ).2, (hmem i t ht).2])
  have alR : ∀ i t, t ∈ Icc (0 : ℝ) 1 → ∀ j u, u ∈ Icc (0 : ℝ) 1 →
      P (p.edgePath ℝ i t) = P (p.edgePath ℝ j u) →
      (i = j ∧ t = u) ∨ ((t = 0 ∨ t = 1) ∧ (u = 0 ∨ u = 1) ∧
        p.edgePath ℝ i t = p.edgePath ℝ j u) := by
    intro i t ht j u hu hp
    have heq := (r8 i t ht).symm.trans (hp.trans (r8 j u hu))
    rcases zEC e (kL i t ht)
      (kL j u hu) heq with he | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · by_cases hij : i = j
      · subst j
        exact Or.inl ⟨rfl, (hmono i).injOn ht hu he⟩
      · have hj : g i t ∈ Icc (s j.castSucc) (s j.succ) := he ▸ hmem j u hu
        obtain ⟨iIf, gOl⟩ := qsf hs hij
          (hmem i t ht) hj
        obtain ⟨htend, hxi⟩ := j6 i t ht iIf
        obtain ⟨f3v, hyj⟩ := j6 j u hu (by simpa only [he] using gOl)
        exact Or.inr ⟨htend, f3v, hxi.trans ((congrArg γ he).trans hyj.symm)⟩
    · obtain ⟨htend, hxi⟩ := ceR i t ht ha
      obtain ⟨f3v, hyj⟩ := ivf j u hu hb
      refine Or.inr ⟨htend, f3v, ?_⟩
      calc
        p.edgePath ℝ i t = γ (g i t) := hxi
        _ = γ 0 := congrArg γ ha
        _ = γ (2 * Real.pi) := aM0.symm
        _ = γ (g j u) := (congrArg γ hb).symm
        _ = p.edgePath ℝ j u := hyj.symm
    · obtain ⟨htend, hxi⟩ := ivf i t ht ha
      obtain ⟨f3v, hyj⟩ := ceR j u hu hb
      refine Or.inr ⟨htend, f3v, ?_⟩
      calc
        p.edgePath ℝ i t = γ (g i t) := hxi
        _ = γ (2 * Real.pi) := congrArg γ ha
        _ = γ 0 := aM0
        _ = γ (g j u) := (congrArg γ hb).symm
        _ = p.edgePath ℝ j u := hyj.symm
  have qsm : ∀ i, P (p i) = aSl e (s i.castSucc) := by
    intro i
    simpa only [Polygon.edgePath, AffineMap.lineMap_apply_zero, (rP i).1]
      using r8 i 0 h0
  have qsn : ∀ i : Fin n, s i.castSucc ∈ Ico 0 (2 * Real.pi) := by
    intro i
    refine ⟨(aIG i.castSucc).1, ?_⟩
    rw [← hsN]
    exact hs (show i.castSucc < Fin.last n from i.isLt)
  have aeu : Injective p := by
    intro i j hij
    have hQ := (qsm i).symm.trans ((congrArg P hij).trans (qsm j))
    have u7 := j5v e (a := 0) (b := 2 * Real.pi)
      (by simp) (qsn i) (qsn j) hQ
    exact Fin.ext (congrArg (fun k : Fin (n + 1) => k.val) (hs.injective u7))
  constructor
  · refine ⟨hn, aeu, ?_⟩
    intro i j hij x hx
    obtain ⟨t, ht, hxt⟩ := hx.1
    obtain ⟨u, hu, hxu⟩ := hx.2
    have heq := hxt.trans hxu.symm
    rcases alR i t ht j u hu (congrArg P heq) with ⟨hij', _⟩ | ⟨hte, hue, _⟩
    · exact (hij hij').elim
    · constructor
      · rcases hte with ht0 | ht1
        · exact Or.inl (by simpa only [ht0, Polygon.edgePath,
            AffineMap.lineMap_apply_zero] using hxt.symm)
        · exact Or.inr (by simpa only [mem_singleton_iff, ht1, Polygon.edgePath,
            AffineMap.lineMap_apply_one] using hxt.symm)
      · rcases hue with hu0 | hu1
        · exact Or.inl (by simpa only [hu0, Polygon.edgePath,
            AffineMap.lineMap_apply_zero] using hxu.symm)
        · exact Or.inr (by simpa only [mem_singleton_iff, hu1, Polygon.edgePath,
            AffineMap.lineMap_apply_one] using hxu.symm)
  · refine ⟨fun _ _ => mem_univ _, ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨i, hi⟩ := (cK0 p x).mp hx
      obtain ⟨j, hj⟩ := (cK0 p y).mp hy
      obtain ⟨t, ht, rfl⟩ := hi
      obtain ⟨u, hu, rfl⟩ := hj
      rcases alR i t ht j u hu hxy with ⟨rfl, rfl⟩ | ⟨_, _, heq⟩
      · rfl
      · exact heq
    · intro q _
      have hq : q ∈ range (aSl e) :=
        fqJ e q
      rw [← (iGO e).image_Icc (by positivity) 0] at hq
      obtain ⟨a, ha, haq⟩ : q ∈ aSl e '' Icc 0 (2 * Real.pi) :=
        by simpa only [zero_add] using hq
      obtain ⟨i, hi⟩ := msd (by omega : 0 < n) s
        (by simpa only [hs0, hsN] using ha)
      have aM5 : a ∈ g i '' Icc (0 : ℝ) 1 := by rwa [himage i]
      obtain ⟨t, ht, hgt⟩ := aM5
      refine ⟨p.edgePath ℝ i t, bGN p i ⟨t, ht, rfl⟩, ?_⟩
      exact (r8 i t ht).trans ((congrArg (aSl e) hgt).trans haq)
end Poincare.Manifold.kG.Plane
end
section
open Set Filter
open scoped Topology
namespace Poincare.Manifold.kG.Plane
theorem zFo
    {E : Type*} [Qd E] [Qk ℝ E]
    (X H : E →ₗ[ℝ] ℝ) (hX : Qj X) (hH : Qj H)
    (aae : Function.Injective (fun x => (X x, H x)))
    {a b q : E} (hab : H a ≠ H b) (hq : q ∉ segment ℝ a b)
    (ha : H a ≠ H q) (hb : H b ≠ H q) :
    ∀ᶠ z in 𝓝 q, cvU X H a b z = cvU X H a b q := by
  filter_upwards [qsD X H hX hH aae hab hq,
    msy hH.continuousAt ha,
    msy hH.continuousAt hb] with z hz hza hzb
  rw [hz, hza, hzb]
  exact (zFr X H a b q).symm
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem zFp (X H : E →ₗ[ℝ] ℝ)
    {a b q v : E} (hq : q ∈ segment ℝ a b)
    (sW : ee2 (H a) (H b) (H q)) (hvX : X v = 1) (hvH : H v = 0)
    {t : ℝ} (ht : 0 < t) : cvU X H a b (q - t • v) = 1 := by
  have oW : H (q - t • v) = H q := by
    simp only [map_sub, map_smul, hvH, smul_zero, sub_zero]
  have hm : bYg H a b (H (q - t • v)) = q := by
    rw [oW]
    exact f2O H (zFy sW) hq
  apply if_pos
  refine ⟨by rwa [oW], ?_⟩
  rw [hm, map_sub, map_smul, hvX, smul_eq_mul, mul_one]
  linarith
theorem zFq (X H : E →ₗ[ℝ] ℝ)
    {a b q v : E} (hab : H a ≠ H b) (hq : q ∈ segment ℝ a b)
    (hvX : X v = 1) (hvH : H v = 0) {t : ℝ} (ht : 0 ≤ t) :
    cvU X H a b (q + t • v) = 0 := by
  have oW : H (q + t • v) = H q := by
    simp only [map_add, map_smul, hvH, smul_zero, add_zero]
  have hm : bYg H a b (H (q + t • v)) = q := by
    rw [oW]
    exact f2O H hab hq
  apply msx X H
  rw [hm, map_add, map_smul, hvX, smul_eq_mul, mul_one]
  linarith
theorem zFx (H : E →ₗ[ℝ] ℝ)
    {a b : E} (hab : H a ≠ H b) {s : Set ℝ} (hs : s.Finite) :
    ∃ q ∈ segment ℝ a b, min (H a) (H b) < H q ∧ H q < max (H a) (H b) ∧ H q ∉ s := by
  have ldB : min (H a) (H b) < max (H a) (H b) := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · simpa only [min_eq_left hlt.le, max_eq_right hlt.le] using hlt
    · simpa only [min_eq_right hgt.le, max_eq_left hgt.le] using hgt
  obtain ⟨y, hy, hys⟩ := (Ioo_infinite ldB).exists_notMem_finite hs
  refine ⟨bYg H a b y,
    (j5z H hab y).mpr ⟨hy.1.le, hy.2.le⟩, ?_⟩
  simpa only [mse H hab y] using And.intro hy.1 (And.intro hy.2 hys)
end Poincare.Manifold.kG.Plane
end
section
open Set Filter
open scoped Topology BigOperators
namespace Poincare.Manifold.kG.Plane
theorem zFs
    {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (p : Polygon E n) (X H : E →ₗ[ℝ] ℝ)
    (he : ∀ j, H (p j) ≠ H (p (finRotate n j))) (i : Fin n) {q : E}
    (hq : H q = H (p i)) :
    ez9 X H (p ((finRotate n).symm i))
      (p (finRotate n ((finRotate n).symm i))) q =
        ez9 X H (p i) (p (finRotate n i)) q := by
  have hi : H (p ((finRotate n).symm i)) ≠ H (p i) := by
    simpa only [Equiv.apply_symm_apply] using he ((finRotate n).symm i)
  simp only [ez9, Equiv.apply_symm_apply, hq,
    qsl, zEN H hi]
theorem qsE {I : Type*} [Fintype I]
    (e : I ≃ I) (w : I → ZMod 2) (h : I → ℝ) (y : ℝ) :
    ∑ i, w i * (bJU (h i) y + bJU (h (e i)) y) =
      ∑ i, (w i + w (e.symm i)) * bJU (h i) y := by
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  simpa only [Equiv.symm_apply_apply] using
    Equiv.sum_comp e (fun i => w (e.symm i) * bJU (h i) y)
variable {E : Type*} [Qd E] [Qk ℝ E] {n : ℕ}
theorem zFt (p : Polygon E n) (X H : E →ₗ[ℝ] ℝ)
    (hX : Qj X) (hH : Qj H)
    (aae : Function.Injective (fun x => (X x, H x)))
    (he : ∀ i, H (p i) ≠ H (p (finRotate n i))) {q : E}
    (hq : q ∉ p.boundary ℝ) :
    ∀ᶠ z in 𝓝 q, dsh p X H z = dsh p X H q := by
  let w : Fin n → ZMod 2 := fun i => ez9 X H (p i) (p (finRotate n i)) q
  have alO : ∀ᶠ z in 𝓝 q, ∀ i, cvU X H (p i) (p (finRotate n i)) z =
      w i * (bJU (H (p i)) (H z) + bJU (H (p (finRotate n i))) (H z)) := by
    apply eventually_all.mpr
    intro i
    apply qsD X H hX hH aae (he i)
    intro hmem
    apply hq
    apply bGN p i
    rwa [aRu]
  have aeu : ∀ᶠ z in 𝓝 q, ∀ i,
      (w i + w ((finRotate n).symm i)) * bJU (H (p i)) (H z) =
        (w i + w ((finRotate n).symm i)) * bJU (H (p i)) (H q) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : H (p i) = H q
    · have hw : w ((finRotate n).symm i) = w i :=
        zFs p X H he i hi.symm
      exact Eventually.of_forall fun z => by
        rw [hw, CharTwo.add_self_eq_zero]
        simp only [zero_mul]
    · filter_upwards [msy hH.continuousAt hi] with z hz
      rw [hz]
  filter_upwards [alO, aeu] with z hz hv
  calc
    dsh p X H z =
        ∑ i, w i * (bJU (H (p i)) (H z) +
          bJU (H (p (finRotate n i))) (H z)) :=
      Finset.sum_congr rfl fun i _ => hz i
    _ = ∑ i, (w i + w ((finRotate n).symm i)) * bJU (H (p i)) (H z) :=
      qsE (finRotate n) w (fun i => H (p i)) (H z)
    _ = ∑ i, (w i + w ((finRotate n).symm i)) * bJU (H (p i)) (H q) :=
      Finset.sum_congr rfl fun i _ => hv i
    _ = ∑ i, w i * (bJU (H (p i)) (H q) +
        bJU (H (p (finRotate n i))) (H q)) :=
      (qsE (finRotate n) w (fun i => H (p i)) (H q)).symm
    _ = dsh p X H q :=
      Finset.sum_congr rfl fun i _ => (alO.self_of_nhds i).symm
theorem zFu (p : Polygon E n) (X H : E →ₗ[ℝ] ℝ)
    (hX : Qj X) (hH : Qj H)
    (aae : Function.Injective (fun x => (X x, H x)))
    (he : ∀ i, H (p i) ≠ H (p (finRotate n i))) :
    IsLocallyConstant (fun q : {q : E // q ∉ p.boundary ℝ} =>
      dsh p X H q) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro q
  exact continuous_subtype_val.continuousAt.eventually
    (zFt p X H hX hH aae he q.property)
theorem zFv (p : Polygon E n) (X H : E →ₗ[ℝ] ℝ)
    (hX : Qj X) (hH : Qj H)
    (aae : Function.Injective (fun x => (X x, H x)))
    (he : ∀ i, H (p i) ≠ H (p (finRotate n i)))
    {s : Set E} (hs : IsPreconnected s) (kO : s ⊆ (p.boundary ℝ)ᶜ)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    dsh p X H x = dsh p X H y := by
  let := isPreconnected_iff_preconnectedSpace.mp hs
  have hloc : IsLocallyConstant (fun z : s => dsh p X H z) :=
    (zFu p X H hX hH aae he).comp_continuous
      (continuous_subtype_val.subtype_mk (fun z : s => kO z.property))
  exact hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩
end Poincare.Manifold.kG.Plane
end
section
open Set
open scoped ContDiff
namespace Poincare.Manifold.kG.Plane
section Module
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
noncomputable def de9 (q a b : E) (t : ℝ) : E :=
  AffineMap.lineMap q (midpoint ℝ a b) t
theorem zEV (q a b : E) : de9 q a b 0 = q := by
  simp [de9]
theorem zEX (q a b : E) :
    de9 q a b 1 = midpoint ℝ a b := by
  simp [de9]
theorem j6U (q a b : E) {t : ℝ} (ht : t ∈ Icc 0 1) :
    de9 q a b t ∈ convexHull ℝ {q, a, b} := by
  have hq : q ∈ convexHull ℝ ({q, a, b} : Set E) := subset_convexHull ℝ _ (by simp)
  have hm : midpoint ℝ a b ∈ convexHull ℝ ({q, a, b} : Set E) :=
    segment_subset_convexHull (by simp) (by simp) (midpoint_mem_segment a b)
  exact (convex_convexHull ℝ _).lineMap_mem hq hm ht
theorem qsu {q a b : E} (ha : a ≠ q) (hb : b ≠ q)
    (hinter : segment ℝ q a ∩ segment ℝ q b ⊆ {q})
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    de9 q a b t ≠ a ∧ de9 q a b t ≠ b ∧
      segment ℝ (de9 q a b t) a ∩
        segment ℝ (de9 q a b t) b = {de9 q a b t} := by
  obtain ⟨X, hXa, hXb⟩ := j5f
    (gND ha hb hinter)
  have haq : X a < X q := by simpa only [map_sub, sub_neg] using hXa
  have hqb : X q < X b := by simpa only [map_sub, sub_pos] using hXb
  have hmid : X (midpoint ℝ a b) = (X a + X b) / 2 := by
    simp only [midpoint_eq_smul_add, map_smul, map_add, smul_eq_mul, invOf_eq_inv]
    ring
  have hm : X (midpoint ℝ a b) ∈ Ioo (X a) (X b) := by
    rw [hmid]
    constructor <;> linarith
  let v := de9 q a b t
  have hv : X v ∈ Ioo (X a) (X b) := by
    have h := (convex_Ioo (X a) (X b)).lineMap_mem ⟨haq, hqb⟩ hm ht
    change X.toAffineMap (AffineMap.lineMap q (midpoint ℝ a b) t) ∈ Ioo (X a) (X b)
    rw [X.toAffineMap.apply_lineMap]
    exact h
  refine ⟨fun h => hv.1.ne (congrArg X h).symm,
    fun h => hv.2.ne (congrArg X h), ?_⟩
  change segment ℝ v a ∩ segment ℝ v b = {v}
  apply subset_antisymm
  · intro z hz
    have hza : X z ∈ X.toAffineMap '' segment ℝ v a := ⟨z, hz.1, rfl⟩
    have hzb : X z ∈ X.toAffineMap '' segment ℝ v b := ⟨z, hz.2, rfl⟩
    rw [image_segment] at hza hzb
    change X z ∈ segment ℝ (X v) (X a) at hza
    change X z ∈ segment ℝ (X v) (X b) at hzb
    rw [segment_symm ℝ (X v) (X a), segment_eq_Icc hv.1.le] at hza
    rw [segment_eq_Icc hv.2.le] at hzb
    have hzv : X z = X v := le_antisymm hza.2 hzb.1
    change z = v
    calc
      z = bYg X v a (X z) :=
        (f2O X hv.1.ne' hz.1).symm
      _ = bYg X v a (X v) := congrArg (bYg X v a) hzv
      _ = v := qsl X v a
  · intro z hz
    rw [mem_singleton_iff] at hz
    subst z
    exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
end Module
theorem zEY {W E : Type*}
    [Qd W] [Qk ℝ W]
    [Qd E] [Qk ℝ E]
    {s : ℕ∞ω} {q a b : W → E} {tau : W → ℝ}
    (hq : Qc ℝ s q) (ha : Qc ℝ s a) (hb : Qc ℝ s b)
    (kB : Qc ℝ s tau) :
    Qc ℝ s (fun z => de9 (q z) (a z) (b z) (tau z)) := by
  simp only [de9, AffineMap.lineMap_apply_module, midpoint_eq_smul_add]
  exact ((contDiff_const.sub kB).smul hq).add
    (kB.smul (contDiff_const.smul (ha.add hb)))
end Poincare.Manifold.kG.Plane
end
section
namespace Poincare.Manifold.kG.Plane
theorem zE4 {ι A B : Type*} [Finite ι] [Nonempty ι]
    [LinearOrder A] [LinearOrder B] (f : ι → A × B) :
    ∃ i, (∀ j, (f i).1 ≤ (f j).1) ∧
      ∀ j, (f j).1 = (f i).1 → (f i).2 ≤ (f j).2 := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨a, _, ha⟩ :=
    Finset.exists_min_image Finset.univ (fun j => (f j).1) Finset.univ_nonempty
  let s := Finset.univ.filter fun j => (f j).1 = (f a).1
  have hs : s.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun j => (f j).2) hs
  have hi1 : (f i).1 = (f a).1 := (Finset.mem_filter.mp hi).2
  refine ⟨i, ?_, ?_⟩
  · intro j
    rw [hi1]
    exact ha j (Finset.mem_univ j)
  · intro j hj
    exact hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.trans hi1⟩)
theorem zE5 {E : Type*}
    [Qd E] [Qk ℝ E] (e : E ≃L[ℝ] (ℝ × ℝ)) {u v : E}
    (hnot : ¬ SameRay ℝ u v) (hu1 : 0 ≤ (e u).1) (hv1 : 0 ≤ (e v).1)
    (hu2 : (e u).1 = 0 → 0 ≤ (e u).2) (hv2 : (e v).1 = 0 → 0 ≤ (e v).2) :
    Qp ℝ ![u, v] := by
  have hu : u ≠ 0 := by rintro rfl; exact hnot (SameRay.zero_left v)
  have hv : v ≠ 0 := by rintro rfl; exact hnot (SameRay.zero_right u)
  by_contra hli
  have hs : SameRay ℝ u (-v) :=
    (sameRay_or_sameRay_neg_iff_not_linearIndependent.mpr hli).resolve_left hnot
  obtain ⟨r, hr, hru⟩ := hs.exists_pos_left hu (neg_ne_zero.mpr hv)
  have he : r • e u = -e v := by simpa only [map_smul, map_neg] using congrArg e hru
  have hfst : r * (e u).1 = -(e v).1 := congrArg Prod.fst he
  have hsnd : r * (e u).2 = -(e v).2 := congrArg Prod.snd he
  have huf : (e u).1 = 0 := by nlinarith
  have hvf : (e v).1 = 0 := by nlinarith
  have hus : (e u).2 = 0 := by
    have := hu2 huf
    have := hv2 hvf
    nlinarith
  apply hu
  apply e.injective
  rw [map_zero]
  exact Prod.ext huf hus
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qd E] [Qk ℝ E]
  [FiniteDimensional ℝ E]
theorem qsj (hdim : Module.finrank ℝ E = 2)
    {q a b : E} (ha : a ≠ q) (hb : b ≠ q)
    (hinter : segment ℝ q a ∩ segment ℝ q b ⊆ {q}) :
    ∃ h : E ≃ₜ (ℝ × ℝ), ∃ g : ℝ → ℝ, Qj g ∧
      ∃ U : Set E, IsOpen U ∧ q ∈ U ∧ ∀ z ∈ U,
        z ∈ segment ℝ q a ∪ segment ℝ q b ↔ (h z).2 = g (h z).1 := by
  obtain ⟨e, heu, hev⟩ := qsk hdim
    (gND ha hb hinter)
  let f := (ContinuousAffineEquiv.vaddConst ℝ q).symm.trans e.toContinuousAffineEquiv
  have hfq : f q = 0 := by change e (q - q) = 0; simp
  have himage (c : E) : f '' segment ℝ q c = segment ℝ 0 (f c) := by
    have hi := image_segment ℝ f.toAffineEquiv.toAffineMap q c
    change f '' segment ℝ q c = segment ℝ (f q) (f c) at hi
    simpa only [hfq] using hi
  have hmem (c z : E) : z ∈ segment ℝ q c ↔ f z ∈ segment ℝ 0 (f c) := by
    rw [← himage]
    constructor
    · exact mem_image_of_mem f
    · rintro ⟨w, hw, hew⟩
      exact f.injective hew ▸ hw
  obtain ⟨V, hV, h0V, r7⟩ := zwG heu hev
  refine ⟨f.toHomeomorph, coc (f a) (f b), qoM _ _,
    f ⁻¹' V, hV.preimage f.continuous, ?_, ?_⟩
  · change f q ∈ V
    rw [hfq]
    exact h0V
  · intro z hz
    change z ∈ segment ℝ q a ∪ segment ℝ q b ↔
      (f z).2 = coc (f a) (f b) (f z).1
    rw [mem_union, hmem a z, hmem b z, ← mem_union]
    exact r7 (f z) hz
theorem zED (hdim : Module.finrank ℝ E = 2)
    {C : Set E} (hloc : ∀ q ∈ C, ∃ a b : E, a ≠ q ∧ b ≠ q ∧
      segment ℝ q a ∩ segment ℝ q b ⊆ {q} ∧
      ∃ U : Set E, IsOpen U ∧ q ∈ U ∧ ∀ z ∈ U,
        z ∈ C ↔ z ∈ segment ℝ q a ∪ segment ℝ q b) : ezu C := by
  apply zwh
  intro q hq
  obtain ⟨a, b, ha, hb, hinter, U, hU, hqU, hUC⟩ := hloc q hq
  obtain ⟨e, g, hg, V, hV, hqV, r7⟩ :=
    qsj hdim ha hb hinter
  refine ⟨e, g, hg, U ∩ V, hU.inter hV, ⟨hqU, hqV⟩, ?_⟩
  intro z hz
  exact (hUC z hz.1).trans (r7 z hz.2)
end Poincare.Manifold.kG.Plane
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace Poincare.Manifold.kG.Plane
noncomputable def bQt (N : ℕ) (j : ℤ) : ℝ :=
  (j : ℝ) - ((j / (N : ℤ) : ℤ) + ((j + 1) / (N : ℤ) : ℤ) : ℝ) / 2
theorem j5o {N : ℕ} (hN : 0 < N) (j : ℤ) :
    bQt N (j + N) = bQt N j + (N : ℝ) - 1 := by
  have hn : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hq (k : ℤ) : (k + N) / (N : ℤ) = k / (N : ℤ) + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hn]
  simp only [bQt, show j + (N : ℤ) + 1 = (j + 1) + N by omega,
    hq, Int.cast_add, Int.cast_natCast, Int.cast_one]
  ring
theorem mpd {N : ℕ} (hN : 2 ≤ N) (j : ℤ) :
    1 / 2 ≤ bQt N (j + 1) - bQt N j ∧
      bQt N (j + 1) - bQt N j ≤ 1 := by
  have hn : (0 : ℤ) < N := by omega
  have hlo : j / (N : ℤ) ≤ (j + 2) / (N : ℤ) := Int.ediv_le_ediv hn (by omega)
  have hhi : (j + 2) / (N : ℤ) ≤ j / (N : ℤ) + 1 := by
    calc
      (j + 2) / (N : ℤ) ≤ (j + N) / (N : ℤ) := Int.ediv_le_ediv hn (by omega)
      _ = j / (N : ℤ) + 1 := by
        rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hn.ne']
  have hlo' : ((j / (N : ℤ) : ℤ) : ℝ) ≤ ((j + 2) / (N : ℤ) : ℤ) :=
    by exact_mod_cast hlo
  have bZX : (((j + 2) / (N : ℤ) : ℤ) : ℝ) ≤ (j / (N : ℤ) : ℤ) + 1 :=
    by exact_mod_cast hhi
  simp only [bQt, show j + 1 + 1 = j + 2 by omega,
    Int.cast_add, Int.cast_one]
  constructor <;> linarith
theorem zvV (ρ : ℝ → ℝ) (P : ℤ → ℝ) (N : ℤ) (T : ℝ)
    (hP : ∀ j, P (j + N) = P j + T) (t : ℝ) :
    aFU ρ P (t + N) = aFU ρ P t + T := by
  have hfloor : ⌊t + (N : ℝ) + 1 / 2⌋ = ⌊t + 1 / 2⌋ + N := by
    rw [show t + (N : ℝ) + 1 / 2 = (t + 1 / 2) + N by ring,
      Int.floor_add_intCast]
  simp only [aFU, hfloor, Int.cast_add]
  rw [show ⌊t + 1 / 2⌋ + N - 1 = (⌊t + 1 / 2⌋ - 1) + N by omega,
    show ⌊t + 1 / 2⌋ + N + 1 = (⌊t + 1 / 2⌋ + 1) + N by omega]
  rw [show t + (N : ℝ) - (↑⌊t + 1 / 2⌋ + N) = t - ↑⌊t + 1 / 2⌋ by ring]
  simp only [hP, aIp, smul_eq_mul]
  ring
theorem zvW {ρ : ℝ → ℝ} (P : ℤ → ℝ) {δ a b : ℝ}
    (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ)
    (hρ : Differentiable ℝ ρ) (hder : ∀ s, |deriv ρ s| ≤ 1)
    (hP : ∀ j, P (j + 1) - P j ∈ Icc a b) (t : ℝ) :
    deriv (aFU ρ P) t ∈ Icc a b := by
  let i : ℤ := ⌊t + 1 / 2⌋
  have c3J : (i : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have f2I : t + 1 / 2 < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have ht : t ∈ Ioo ((i : ℝ) - 1 + δ) ((i : ℝ) + 1 - δ) := by
    constructor <;> linarith
  have hlocal : aFU ρ P =ᶠ[𝓝 t]
      fun s => aIp ρ (P i) (P i - P (i - 1)) (P (i + 1) - P i) (s - i) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact cKN P hδ aqE htail hbound i hs
  have hd := (ezr (P i) (P i - P (i - 1))
    (P (i + 1) - P i) (hρ (t - i))).scomp t ((hasDerivAt_id t).sub_const (i : ℝ))
  simp only [Function.comp_def, one_smul, id_eq] at hd
  rw [(hd.congr_of_eventuallyEq hlocal).deriv]
  have hleft : P i - P (i - 1) ∈ Icc a b := by
    simpa only [sub_add_cancel] using hP (i - 1)
  have hright := hP i
  have hl : 0 ≤ (1 - deriv ρ (t - i)) / 2 := by
    linarith [(abs_le.mp (hder (t - i))).2]
  have hr : 0 ≤ (1 + deriv ρ (t - i)) / 2 := by
    linarith [(abs_le.mp (hder (t - i))).1]
  simp only [smul_eq_mul, mem_Icc]
  constructor
  · nlinarith [mul_nonneg hl (sub_nonneg.mpr hleft.1),
      mul_nonneg hr (sub_nonneg.mpr hright.1)]
  · nlinarith [mul_nonneg hl (sub_nonneg.mpr hleft.2),
      mul_nonneg hr (sub_nonneg.mpr hright.2)]
noncomputable def aQK (ρ : ℝ → ℝ) (N : ℕ) : ℝ → ℝ :=
  aFU ρ (bQt N)
theorem qoi (ρ : ℝ → ℝ) {N : ℕ} (hN : 0 < N) (t : ℝ) :
    aQK ρ N (t + N) = aQK ρ N t + (N : ℝ) - 1 := by
  simpa only [aQK, Int.cast_natCast, add_sub_assoc] using
    zvV ρ (bQt N) (N : ℤ) ((N : ℝ) - 1)
      (fun j => by simpa only [add_sub_assoc] using j5o hN j) t
theorem j5p {ρ : ℝ → ℝ} {δ : ℝ} (N : ℕ)
    (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) (hρ : Qc ℝ ∞ ρ) :
    Qc ℝ ∞ (aQK ρ N) := by
  have hP (j : ℤ) : Qc ℝ ∞ (fun _ : ℝ => bQt N j) := contDiff_const
  have hc : Qc ℝ ∞ (fun x : ℝ × ℝ => aFU ρ (bQt N) x.2) :=
    gNE (E := ℝ) (V := ℝ) (P := fun _ => bQt N)
      hδ aqE htail hbound hρ hP
  have hcomp := hc.comp (show ContDiff ℝ ∞ (fun t : ℝ => ((0 : ℝ), t)) from
    contDiff_const.prodMk contDiff_id)
  convert hcomp using 1
  rfl
theorem qou {ρ : ℝ → ℝ} {δ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ)
    (hρ : Differentiable ℝ ρ) (hder : ∀ s, |deriv ρ s| ≤ 1) (t : ℝ) :
    deriv (aQK ρ N) t ∈ Icc (1 / 2) 1 :=
  zvW (bQt N) hδ aqE htail hbound hρ hder
    (mpd hN) t
theorem zvX {f : ℝ → ℝ} {T U : ℝ} (hT : 0 < T) (hU : 0 < U)
    (hf : Qj f) (hper : ∀ t, f (t + T) = f t + U) : Surjective f := by
  have hs : Surjective (fun t => (T / U) * f t) :=
    qov hT (continuous_const.mul hf) (fun t => by
      rw [hper]
      field_simp)
  intro y
  obtain ⟨x, hx⟩ := hs ((T / U) * y)
  exact ⟨x, mul_left_cancel₀ (div_ne_zero hT.ne' hU.ne') hx⟩
theorem qoj {ρ : ℝ → ℝ} {δ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) (hρ : Qc ℝ ∞ ρ) :
    Surjective (aQK ρ N) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  exact zvX (by linarith : (0 : ℝ) < N)
    (by linarith : 0 < (N : ℝ) - 1)
    (j5p N hδ aqE htail hbound hρ).continuous
    (fun t => by simpa only [add_sub_assoc] using
      qoi         (N := N) ρ (by omega) t)
noncomputable def zvY {ρ : ℝ → ℝ} {δ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ)
    (hρ : Qc ℝ ∞ ρ) (hder : ∀ s, |deriv ρ s| ≤ 1) : ℝ ≃ₘ[ℝ] ℝ := by
  have hs := j5p N hδ aqE htail hbound hρ
  have hp (t : ℝ) : 0 < deriv (aQK ρ N) t := by
    linarith [(qou hN hδ aqE htail hbound
      (hρ.differentiable (by simp)) hder t).1]
  let e : ℝ ≃ₜ ℝ :=
    (StrictMono.orderIsoOfSurjective (aQK ρ N)
      (strictMono_of_deriv_pos hp)
      (qoj hN hδ aqE htail hbound hρ)).toHomeomorph
  refine { toEquiv := e.toEquiv, contMDiff_toFun := hs.contMDiff, contMDiff_invFun := ?_ }
  exact (e.contDiff_symm_deriv (fun t => (hp t).ne')
    (fun t => (hs.differentiable (by simp) t).hasDerivAt) hs).contMDiff
@[simp] theorem afuo {ρ : ℝ → ℝ} {δ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ)
    (hρ : Qc ℝ ∞ ρ) (hder : ∀ s, |deriv ρ s| ≤ 1) (t : ℝ) :
    zvY hN hδ aqE htail hbound hρ hder t =
      aQK ρ N t := rfl
theorem dGJ {N : ℕ} {j : ℤ} (hj : 0 ≤ j) (hjN : j + 1 < N) :
    bQt N j = j := by
  have hn : (0 : ℤ) < N := by omega
  have hq (k : ℤ) (hk : 0 ≤ k) (hkN : k < N) : k / (N : ℤ) = 0 := by
    have hlo : 0 ≤ k / (N : ℤ) := by
      simpa using Int.ediv_le_ediv hn hk
    have hhi : k / (N : ℤ) < 1 := (Int.ediv_lt_iff_lt_mul hn).mpr (by simpa using hkN)
    omega
  simp only [bQt, hq j hj (by omega), hq (j + 1) (by omega) hjN,
    Int.cast_zero, add_zero, zero_div, sub_zero]
theorem iGT {N : ℕ} (hN : 2 ≤ N) :
    bQt N (N - 1) = (N : ℝ) - 3 / 2 := by
  have hn : (0 : ℤ) < N := by omega
  have hq : ((N : ℤ) - 1) / N = 0 := by
    have hlo : 0 ≤ ((N : ℤ) - 1) / N := by
      simpa using Int.ediv_le_ediv hn (show 0 ≤ (N : ℤ) - 1 by omega)
    have hhi : ((N : ℤ) - 1) / N < 1 :=
      (Int.ediv_lt_iff_lt_mul hn).mpr (by omega)
    omega
  simp only [bQt, hq, sub_add_cancel, Int.ediv_self hn.ne',
    Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_zero, zero_add]
  ring
theorem zvZ {N : ℕ} (hN : 2 ≤ N) :
    bQt N (-1) = -1 / 2 := by
  have h := j5o (show 0 < N by omega) (-1)
  rw [show (-1 : ℤ) + N = N - 1 by omega, iGT hN] at h
  linarith
theorem zvL {ρ : ℝ → ℝ} {δ : ℝ} {N : ℕ}
    (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ)
    {i : ℤ} (hi : 1 ≤ i) (hiN : i + 2 < N) {t : ℝ}
    (ht : t ∈ Ioo ((i : ℝ) - 1 + δ) ((i : ℝ) + 1 - δ)) :
    aQK ρ N t = t := by
  rw [aQK, cKN _ hδ aqE htail hbound i ht,
    dGJ (by omega) (by omega),
    dGJ (by omega) (by omega),
    dGJ (by omega) (by omega)]
  simp only [aIp, Int.cast_sub, Int.cast_one, Int.cast_add, smul_eq_mul]
  ring
theorem zvN {ρ : ℝ → ℝ} {δ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) {t : ℝ}
    (ht : t ∈ Ioo (-1 + δ) (1 - δ)) :
    aQK ρ N t = (3 * t + ρ t) / 4 := by
  have ht' : t ∈ Ioo ((0 : ℤ) - 1 + δ) ((0 : ℤ) + 1 - δ) := by simpa using ht
  rw [aQK, cKN _ hδ aqE htail hbound 0 ht']
  norm_num only [sub_zero, zero_sub, zero_add] at *
  rw [dGJ (by omega) (by omega),
    zvZ (by omega), dGJ (by omega) (by omega)]
  simp only [aIp, Int.cast_zero, Int.cast_one, sub_zero, smul_eq_mul]
  ring
theorem zvT {ρ : ℝ → ℝ} {δ : ℝ} {N : ℕ} (hN : 4 ≤ N)
    (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) {t : ℝ}
    (ht : t ∈ Ioo ((N : ℝ) - 3 + δ) ((N : ℝ) - 1 - δ)) :
    aQK ρ N t = (N : ℝ) - 2 +
      (3 * (t - ((N : ℝ) - 2)) - ρ (t - ((N : ℝ) - 2))) / 4 := by
  have ht' : t ∈ Ioo (((N : ℤ) - 2 : ℤ) - 1 + δ)
      (((N : ℤ) - 2 : ℤ) + 1 - δ) := by
    push_cast
    constructor <;> linarith [ht.1, ht.2]
  rw [aQK, cKN _ hδ aqE htail hbound ((N : ℤ) - 2) ht']
  rw [show (N : ℤ) - 2 + 1 = N - 1 by omega, iGT (by omega),
    dGJ (by omega) (by omega),
    dGJ (by omega) (by omega)]
  simp only [aIp, Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat,
    smul_eq_mul]
  ring
theorem zvP {ρ : ℝ → ℝ} {δ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) {t : ℝ}
    (ht : t ∈ Ioo ((N : ℝ) - 2 + δ) ((N : ℝ) - δ)) :
    aQK ρ N t = (t + (N : ℝ) - 2) / 2 := by
  have ht' : t ∈ Ioo (((N : ℤ) - 1 : ℤ) - 1 + δ)
      (((N : ℤ) - 1 : ℤ) + 1 - δ) := by
    push_cast
    constructor <;> linarith [ht.1, ht.2]
  have hzero : bQt N 0 = 0 := by
    simpa only [Int.cast_zero] using
      dGJ (N := N) (j := 0) (by omega) (by omega)
  have mpf : bQt N N = (N : ℝ) - 1 := by
    simpa only [zero_add, hzero] using j5o (show 0 < N by omega) 0
  rw [aQK, cKN _ hδ aqE htail hbound ((N : ℤ) - 1) ht']
  rw [sub_add_cancel, mpf, iGT (by omega),
    dGJ (by omega) (by omega)]
  simp only [aIp, Int.cast_sub, Int.cast_natCast, Int.cast_one, smul_eq_mul]
  ring
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
theorem qsU
    {E : Type*} [Qd E] [Qk ℝ E] [FiniteDimensional ℝ E]
    (A : ℝ × E → E) (p : ℝ × E) (hA : Qq ℝ ∞ A p)
    (hi : Injective (fderiv ℝ (fun x => A (p.1, x)) p.2)) :
    ∃ e : Qe (ℝ × E) (ℝ × E), p ∈ e.source ∧
      (∀ y : ℝ × E, e y = (y.1, A y)) ∧ Qq ℝ ∞ e.symm (p.1, A p) := by
  let T : ℝ × E → ℝ × E := fun y => (y.1, A y)
  let L := fderiv ℝ A p
  let D := fderiv ℝ (fun x => A (p.1, x)) p.2
  have hbij : Bijective D.toLinearMap := ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let d : E ≃L[ℝ] E := (LinearEquiv.ofBijective D.toLinearMap hbij).toContinuousLinearEquiv
  have hAD : HasFDerivAt A L p := (hA.differentiableAt (by simp)).hasFDerivAt
  have hsp : L.comp (ContinuousLinearMap.inr ℝ ℝ E) = (d : E →L[ℝ] E) := by
    have zFU : Jb A L (p.1, p.2) := hAD
    have hinner : Jb (fun x : E => (p.1, x))
        (ContinuousLinearMap.inr ℝ ℝ E) p.2 := hasFDerivAt_prodMk_right p.1 p.2
    have h := zFU.comp p.2 hinner
    exact h.fderiv.symm
  let B : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).skewProd d (L.comp (ContinuousLinearMap.inl ℝ ℝ E))
  have hB : (B : ℝ × E →L[ℝ] ℝ × E) = (ContinuousLinearMap.fst ℝ ℝ E).prod L := by
    apply ContinuousLinearMap.ext
    intro y
    apply Prod.ext
    · rfl
    · change d y.2 + L (y.1, 0) = L y
      have hd : d y.2 = L (0, y.2) :=
        (congrArg (fun f : E →L[ℝ] E => f y.2) hsp).symm
      rw [hd, ← map_add]
      simp
  have hTD : Jb T (B : ℝ × E →L[ℝ] ℝ × E) p := by
    rw [hB]
    exact hasFDerivAt_fst.prodMk hAD
  have hT : Qq ℝ ∞ T p := contDiffAt_fst.prodMk hA
  let e := hT.toOpenPartialHomeomorph T hTD (by simp)
  exact ⟨e, hT.mem_toOpenPartialHomeomorph_source hTD (by simp), fun _ => rfl,
    hT.to_localInverse hTD (by simp)⟩
variable {E : Type*} [Qd E] [Qs ℝ E]
variable [Fact (Module.finrank ℝ E = 2)]
variable (o : Orientation ℝ E (Fin 2)) (q0 : sphere (0 : E) 1)
variable (c : ℝ → sphere (0 : E) 1 → E)
variable (hc : Qf (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞
  (fun p : ℝ × sphere (0 : E) 1 => c p.1 p.2))
include hc
theorem zFV {p : ℝ × E} (hx : p.2 ≠ 0)
    (hv : cDo o (a14 q0 c)
      (p.1, (aNj q0 p.2 : E)) ≠ 0) :
    Qq ℝ ∞ (bGF o q0 c) p := by
  have hC : Qq ℝ ∞ (a14 q0 c) p :=
    (fqO q0 c hc).contDiffAt
    ((isOpen_univ.prod isClosed_singleton.isOpen_compl).mem_nhds ⟨mem_univ _, hx⟩)
  have hP : Qq ℝ ∞ (fun x : E => (aNj q0 x : E)) p.2 :=
    iIe q0 hx
  have hR : Qq ℝ ∞
      (fun y : ℝ × E => (y.1, (aNj q0 y.2 : E))) p :=
    contDiffAt_fst.prodMk (hP.comp p contDiffAt_snd)
  have hCR : Qq ℝ ∞ (a14 q0 c)
      (p.1, (aNj q0 p.2 : E)) :=
    (fqO q0 c hc).contDiffAt
    ((isOpen_univ.prod isClosed_singleton.isOpen_compl).mem_nhds
      ⟨mem_univ _, ne_zero_of_mem_unit_sphere (aNj q0 p.2)⟩)
  have hN := msK o hCR hv
  have hNR : Qq ℝ ∞ (fun y : ℝ × E =>
      bMY o (a14 q0 c)
        (y.1, (aNj q0 y.2 : E))) p :=
    ContDiffAt.comp (g := bMY o (a14 q0 c))
      (f := fun y : ℝ × E => (y.1, (aNj q0 y.2 : E))) p hN hR
  exact hC.add ((((contDiffAt_norm ℝ hx).comp p contDiffAt_snd).sub
    contDiffAt_const).smul hNR)
theorem zFW :
    ∃ U : Set (ℝ × E), IsOpen U ∧
      (∀ z : ℝ, ∀ q : sphere (0 : E) 1,
        cDo o (a14 q0 c) (z, (q : E)) ≠ 0 →
          (z, (q : E)) ∈ U) ∧
      (∀ p ∈ U, p.2 ≠ 0 ∧ Qq ℝ ∞ (bGF o q0 c) p ∧
        Injective (fderiv ℝ (fun x => bGF o q0 c (p.1, x)) p.2)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [show Module.finrank ℝ E = 2 from Fact.out]
    norm_num)
  let H : Set (ℝ × E) := univ ×ˢ ({0} : Set E)ᶜ
  let W : ℝ × E → E := fun p => cDo o (a14 q0 c)
    (p.1, (aNj q0 p.2 : E))
  have hH : IsOpen H := isOpen_univ.prod isClosed_singleton.isOpen_compl
  have hW : Qt W H := by
    intro p hp
    have hP : Qq ℝ ∞ (fun x : E => (aNj q0 x : E)) p.2 :=
      iIe q0 hp.2
    have hR : Qq ℝ ∞
        (fun y : ℝ × E => (y.1, (aNj q0 y.2 : E))) p :=
      contDiffAt_fst.prodMk (hP.comp p contDiffAt_snd)
    have hCR : Qq ℝ ∞ (a14 q0 c)
        (p.1, (aNj q0 p.2 : E)) :=
      (fqO q0 c hc).contDiffAt
      (hH.mem_nhds ⟨mem_univ _, ne_zero_of_mem_unit_sphere (aNj q0 p.2)⟩)
    have hV := qsV o hCR
    have hWR : Qq ℝ ∞ W p :=
      ContDiffAt.comp (g := cDo o (a14 q0 c))
        (f := fun y : ℝ × E => (y.1, (aNj q0 y.2 : E))) p hV hR
    exact hWR.continuousAt.continuousWithinAt
  let B := H ∩ W ⁻¹' ({0} : Set E)ᶜ
  have hB : IsOpen B := hW.isOpen_inter_preimage hH isClosed_singleton.isOpen_compl
  let A := bGF o q0 c
  have hA : ∀ p ∈ B, Qq ℝ ∞ A p := fun p hp =>
    zFV o q0 c hc hp.1.2 hp.2
  let D : ℝ × E → E →L[ℝ] E := fun p => fderiv ℝ (fun x => A (p.1, x)) p.2
  have hD : Qt D B := by
    intro p hp
    have hcomp : Qq ℝ ∞ (fun y : (ℝ × E) × E => A (y.1.1, y.2)) (p, p.2) :=
      (hA p hp).comp (p, p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hd : Qq ℝ ∞ D p :=
      ContDiffAt.fderiv (f := fun y : ℝ × E => fun x : E => A (y.1, x))
        (g := (Prod.snd : ℝ × E → E)) hcomp contDiffAt_snd (by simp)
    exact hd.continuousAt.continuousWithinAt
  let U := B ∩ D ⁻¹' {L : E →L[ℝ] E | Injective L}
  refine ⟨U, hD.isOpen_inter_preimage hB ContinuousLinearMap.isOpen_injective, ?_, ?_⟩
  · intro z q hv
    refine ⟨⟨⟨mem_univ _, ne_zero_of_mem_unit_sphere q⟩, ?_⟩,
      (qsW o q0 c hc z q hv).1⟩
    simpa only [W, mem_preimage, mem_compl_iff, mem_singleton_iff,
      cDd] using hv
  · intro p hp
    exact ⟨hp.1.1.2, hA p hp.1, hp.2⟩
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
section Normed
variable {E : Type*} [Qd E]
noncomputable def bUw [Qk ℝ E] (q0 : sphere (0 : E) 1)
    (e : Qe (ℝ × E) (ℝ × E)) (y : ℝ × E) : sphere (0 : E) 1 :=
  aNj q0 (e.symm y).2
noncomputable def coa (e : Qe (ℝ × E) (ℝ × E))
    (y : ℝ × E) : ℝ := ‖(e.symm y).2‖ - 1
variable [Qk ℝ E]
theorem zF7 (q0 : sphere (0 : E) 1)
    (e : Qe (ℝ × E) (ℝ × E)) (z : ℝ) (q : sphere (0 : E) 1)
    {r : ℝ} (hr : -1 < r) (hp : (z, (1 + r) • (q : E)) ∈ e.source) :
    bUw q0 e (e (z, (1 + r) • (q : E))) = q ∧
      coa e (e (z, (1 + r) • (q : E))) = r := by
  have hpos : 0 < 1 + r := by linarith
  simp only [bUw, coa, e.left_inv hp]
  constructor
  · exact (gOi q0 hpos (q : E)).trans
      (cDd q0 q)
  · simp [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, norm_eq_of_mem_sphere q]
theorem zF8 (q0 : sphere (0 : E) 1)
    (e : Qe (ℝ × E) (ℝ × E)) (y : ℝ × E)
    (hy : (e.symm y).2 ≠ 0) :
    (1 + coa e y) • (bUw q0 e y : E) = (e.symm y).2 := by
  change (1 + (‖(e.symm y).2‖ - 1)) • (aNj q0 (e.symm y).2 : E) = _
  rw [eeY q0 hy, smul_smul,
    show 1 + (‖(e.symm y).2‖ - 1) = ‖(e.symm y).2‖ by ring,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
end Normed
section InnerProduct
variable {E : Type*} [Qd E] [Qs ℝ E]
theorem qnU (e : Qe (ℝ × E) (ℝ × E))
    {k : ℕ∞ω} (hInv : Ja ℝ k e.symm e.target)
    (hx : ∀ y ∈ e.target, (e.symm y).2 ≠ 0) :
    Ja ℝ k (coa e) e.target := by
  intro y hy
  have h := (hInv.contDiffAt (e.open_target.mem_nhds hy)).snd
  exact (((contDiffAt_norm ℝ (hx y hy)).comp y h).sub contDiffAt_const).contDiffWithinAt
variable [Fact (Module.finrank ℝ E = 2)]
variable (o : Orientation ℝ E (Fin 2)) (q0 : sphere (0 : E) 1)
variable (c : ℝ → sphere (0 : E) 1 → E)
variable (e : Qe (ℝ × E) (ℝ × E))
variable {l u w : ℝ} (hw : w < 1)
variable (hs : e.source = Ioo l u ×ˢ {x : E | |‖x‖ - 1| < w})
variable (he : ∀ p : ℝ × E, e p = (p.1, bGF o q0 c p))
include hw hs he
theorem mo2 {y : ℝ × E} (hy : y ∈ e.target) :
    (e.symm y).2 ≠ 0 ∧ y.1 ∈ Ioo l u ∧ |coa e y| < w ∧
      e.symm y = (y.1, (1 + coa e y) • (bUw q0 e y : E)) ∧
      y.2 = c y.1 (bUw q0 e y) + coa e y •
        bMY o (a14 q0 c)
          (y.1, (bUw q0 e y : E)) := by
  have hp : e.symm y ∈ Ioo l u ×ˢ {x : E | |‖x‖ - 1| < w} :=
    hs ▸ e.map_target hy
  have hr : |‖(e.symm y).2‖ - 1| < w := hp.2
  have hnorm : 0 < ‖(e.symm y).2‖ := by linarith [(abs_lt.mp hr).1]
  have hx0 : (e.symm y).2 ≠ 0 := norm_pos_iff.mp hnorm
  have himage : ((e.symm y).1, bGF o q0 c (e.symm y)) = y :=
    (he _).symm.trans (e.right_inv hy)
  have htime : (e.symm y).1 = y.1 := by
    simpa only using congrArg (fun p : ℝ × E => p.1) himage
  have hpair : e.symm y =
      (y.1, (1 + coa e y) • (bUw q0 e y : E)) :=
    Prod.ext htime (zF8 q0 e y hx0).symm
  refine ⟨hx0, htime ▸ hp.1, hr, hpair, ?_⟩
  have ju : -1 < coa e y := by
    change -1 < ‖(e.symm y).2‖ - 1
    linarith
  calc
    y.2 = bGF o q0 c (e.symm y) := (congrArg Prod.snd himage).symm
    _ = _ := by
      rw [hpair]
      exact mpy o q0 c y.1 (bUw q0 e y) ju
theorem zu2 (z : ℝ) (hz : z ∈ Ioo l u)
    (q : sphere (0 : E) 1) {r : ℝ} (hr : |r| < w) :
    let y := (z, c z q + r • bMY o (a14 q0 c) (z, (q : E)))
    y ∈ e.target ∧ bUw q0 e y = q ∧ coa e y = r := by
  have hr1 : -1 < r := by linarith [(abs_lt.mp hr).1]
  have hpos : 0 < 1 + r := by linarith
  have hp : (z, (1 + r) • (q : E)) ∈ e.source := by
    rw [hs]
    refine ⟨hz, ?_⟩
    change |‖(1 + r) • (q : E)‖ - 1| < w
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, norm_eq_of_mem_sphere q] using hr
  have himage : e (z, (1 + r) • (q : E)) =
      (z, c z q + r • bMY o (a14 q0 c) (z, (q : E))) := by
    rw [he, mpy o q0 c z q hr1]
  dsimp only
  rw [← himage]
  exact ⟨e.map_source hp, zF7 q0 e z q hr1 hp⟩
end InnerProduct
end Poincare.Manifold.kG.Plane
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.bYl
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
theorem ms0
    {k : E2 -> E2} (hk : Qc Real ∞ k)
    (hfix : ∀ p : S1, k p = p)
    (hinj : ∀ p : S1, Injective (fderiv Real k p))
    (lU : ∀ p : S1, ∀ᶠ t in 𝓝[<] (0 : Real), ‖k ((1 + t) • (p : E2))‖ < 1)
    (p : S1) : 0 < inner Real (p : E2) (fderiv Real k p p) := by
  have aak : Qu (fun t : Real => k ((1 + t) • (p : E2)))
      (fderiv Real k p p) 0 := by
    have hd := ((hasDerivAt_const (0 : Real) (1 : Real)).add (hasDerivAt_id 0)).smul_const (p : E2)
    have hk0 : Jb k (fderiv Real k p) ((1 + (0 : Real)) • (p : E2)) := by
      simpa using (hk.differentiable (by simp) p).hasFDerivAt
    have hc := hk0.comp_hasDerivAt 0
      (show HasDerivAt (fun t : Real => (1 + t) • (p : E2)) (p : E2) 0 by simpa using hd)
    convert! hc using 1
  have hlim := aak.norm_sq.tendsto_slope_zero_left
  have hnonneg : 0 ≤ 2 * inner Real (p : E2) (fderiv Real k p p) := by
    simp only [zero_add, add_zero, one_smul, hfix p, norm_eq_of_mem_sphere p, one_pow] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [lU p, self_mem_nhdsWithin] with t ht aOw
    change 0 ≤ t⁻¹ * (‖k ((1 + t) • (p : E2))‖ ^ 2 - 1)
    apply mul_nonneg_of_nonpos_of_nonpos
    · exact inv_nonpos.mpr (le_of_lt aOw)
    · nlinarith [norm_nonneg (k ((1 + t) • (p : E2)))]
  have hne : inner Real (p : E2) (fderiv Real k p p) ≠ 0 := by
    intro hz
    have aks := msT hk hfix p
      (fderiv Real k p p) hz
    have heq : fderiv Real k p p = (p : E2) := (hinj p) aks
    rw [heq] at hz
    simp at hz
  exact lt_of_le_of_ne (by linarith) hne.symm
end Poincare.Manifold.kG.bYl
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Pointwise
namespace Poincare.Manifold.kG.bBe
private abbrev E2 := Qa Real (Fin 2)
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
theorem gOs
    {R : Real} (hR : 0 < R) (e : Qe E2 S2)
    (hsource : closedBall 0 R ⊆ e.source)
    (he : Qg (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qg (𝓡 2) (𝓡 2) ∞ e.symm e.target) :
    ∃ d : Qe E2 S2,
      closedBall 0 1 ⊆ d.source ∧
      Qg (𝓡 2) (𝓡 2) ∞ d d.source ∧
      Qg (𝓡 2) (𝓡 2) ∞ d.symm d.target ∧
      d '' closedBall 0 1 = e '' closedBall 0 R ∧
      d '' ball 0 1 = e '' ball 0 R ∧
      d '' sphere (0 : E2) 1 = e '' sphere (0 : E2) R := by
  let L : E2 ≃L[Real] E2 :=
    (LinearEquiv.smulOfNeZero Real E2 R hR.ne').toContinuousLinearEquiv
  have cok : L '' closedBall (0 : E2) 1 = closedBall 0 R := by
    change (fun x : E2 => R • x) '' closedBall 0 1 = _
    rw [image_smul, _root_.smul_closedBall' hR.ne', smul_zero, Real.norm_eq_abs,
      abs_of_pos hR, mul_one]
  have frg : L '' ball (0 : E2) 1 = ball 0 R := by
    change (fun x : E2 => R • x) '' ball 0 1 = _
    rw [image_smul, _root_.smul_ball hR.ne', smul_zero, Real.norm_eq_abs,
      abs_of_pos hR, mul_one]
  have zHI : L '' sphere (0 : E2) 1 = sphere 0 R := by
    change (fun x : E2 => R • x) '' sphere 0 1 = _
    rw [image_smul, _root_.smul_sphere' hR.ne', smul_zero, Real.norm_eq_abs,
      abs_of_pos hR, mul_one]
  let d := L.toHomeomorph.toOpenPartialHomeomorph.trans e
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨mem_univ _, hsource (cok ▸ mem_image_of_mem L hx)⟩
  · exact he.comp L.contDiff.contMDiff.contMDiffOn (fun _ hx => hx.2)
  · exact L.symm.contDiff.contMDiff.comp_contMDiffOn (hei.mono (fun _ hx => hx.1))
  · change (e ∘ L) '' closedBall 0 1 = _
    rw [image_comp, cok]
  · change (e ∘ L) '' ball 0 1 = _
    rw [image_comp, frg]
  · change (e ∘ L) '' sphere 0 1 = _
    rw [image_comp, zHI]
theorem cnm {R : Real} (hR : 0 < R)
    (e : Qe E2 S2) (hs : closedBall 0 R ⊆ e.source) :
    closure (e '' ball 0 R) = e '' closedBall 0 R := by
  have hK : Ql (e '' closedBall 0 R) :=
    (isCompact_closedBall 0 R).image_of_continuousOn (e.continuousOn.mono hs)
  apply Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall) hK.isClosed)
  have hcont : Qt e (closure (ball (0 : E2) R)) := by
    rw [closure_ball _ hR.ne']
    exact e.continuousOn.mono hs
  simpa only [closure_ball _ hR.ne'] using hcont.image_closure
theorem dcV {R : Real} (hR : 0 < R)
    (e : Qe E2 S2) (hs : closedBall 0 R ⊆ e.source)
    (he : Qg (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qg (𝓡 2) (𝓡 2) ∞ e.symm e.target) :
    frontier (e '' ball 0 R) = e '' sphere (0 : E2) R := by
  obtain ⟨d, hds, _, _, dWt, dWu, lo1⟩ :=
    gOs hR e hs he hei
  have hopen := d.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hds)
  have hclosed : IsClosed (d '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn (d.continuousOn.mono hds)).isClosed
  rw [← dWu, hopen.frontier_eq, cnm zero_lt_one d hds,
    d.cbD hds rfl, ← hclosed.frontier_eq,
    ← d.bF5 hds rfl, lo1]
end Poincare.Manifold.kG.bBe
end
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "D" => closedBall (0 : V2) 1
theorem abDn
    {X : Type*} [Qb X] {R C F : Set X}
    (hFU : F ⊆ R \ C)
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C)
    (gamma : C(Q, F)) :
    ∃ f : C(D, (R \ C : Set X)),
      ∀ x : Q, (f ⟨x, sphere_subset_closedBall x.property⟩ : X) = (gamma x : X) := by
  let rim : C(Q, (R \ C : Set X)) := (ContinuousMap.inclusion hFU).comp gamma
  have ate : (dO.acZ.map rim.continuous).Homotopic
      (Path.refl (rim dO.ajf)) :=
    m1N hloops
      (rim dO.ajf) (dO.acZ.map rim.continuous)
      (fun t => (gamma (dO.acZ t)).property)
  have aag : rim.Nullhomotopic := dO.dYg rim ate
  obtain ⟨f, hf⟩ := aag.egF rim
  exact ⟨f, fun x => congrArg (Subtype.val : (R \ C : Set X) → X) (hf x)⟩
end PoincareMT.aY
end
section
open Set unitInterval
namespace ContinuousMap.Homotopy
theorem iQ8 {X : Type*} [Qb X]
    {f : C(X, X)} (H : (ContinuousMap.id X).Homotopy f)
    (hf : IsConnected (range f)) : Qz X := by
  obtain ⟨a, ha⟩ := hf.nonempty
  apply connectedSpace_iff_connectedComponent.mpr
  refine ⟨a, eq_univ_of_forall fun x => ?_⟩
  have hfa : f x ∈ connectedComponent a :=
    hf.subset_connectedComponent ha (mem_range_self x)
  have hxf : x ∈ connectedComponent (f x) :=
    pathComponent_subset_component (f x) ⟨(H.evalAt x).symm⟩
  rw [connectedComponent_eq hfa]
  exact hxf
end ContinuousMap.Homotopy
namespace IsCoveringMap
variable {X E : Type*} [Qb X] [Qb E]
theorem abqA
    {N A : Set X} (hAN : A ⊆ N)
    {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r A)
    (hr : ∀ x, r x ∈ A)
    {s : C(N, N)}
    (K : (ContinuousMap.id N).HomotopyRel s (Subtype.val ⁻¹' A))
    (hs : ∀ n, (s n : X) ∈ A)
    {p : E → N} (hp : IsCoveringMap p) [Qz E] :
    Qz (cpC.Total p (fun x => (⟨r x, hAN (hr x)⟩ : N))) := by
  let f : C(X, N) := ⟨fun x => ⟨r x, hAN (hr x)⟩, r.continuous.subtype_mk _⟩
  let Q := cpC.Total p f
  let q : Q → X := cpC.proj p f
  have hq : IsCoveringMap q := cpC.isCoveringMap hp f.continuous
  have a2N (a : X) (ha : a ∈ A) : r a = a := by
    rw [← H.toHomotopy.apply_one a]
    exact H.eq_fst 1 ha
  let B : Set E := p ⁻¹' (Subtype.val ⁻¹' A)
  have hB : IsConnected B := hp.rcC K hs
  let : Qz B := isConnected_iff_connectedSpace.mp hB
  let j : B → Q := fun e =>
    ⟨((p e : X), e), Subtype.ext (a2N (p e) e.2)⟩
  have hj : Qj j :=
    ((continuous_subtype_val.comp (hp.continuous.comp continuous_subtype_val)).prodMk
      continuous_subtype_val).subtype_mk _
  have dui : range j = q ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨e, rfl⟩
      exact e.2
    · intro hz
      have hpz : (p z.1.2 : X) = z.1.1 :=
        (congrArg Subtype.val z.2).symm.trans (a2N z.1.1 hz)
      have heB : z.1.2 ∈ B := by
        change (p z.1.2 : X) ∈ A
        rw [hpz]
        exact hz
      refine ⟨⟨z.1.2, heB⟩, ?_⟩
      apply Subtype.ext
      exact Prod.ext hpz rfl
  have hqA : IsConnected (q ⁻¹' A) := dui ▸ isConnected_range hj
  obtain ⟨g, L, _, hg⟩ := hq.rcD H hr
  exact L.toHomotopy.iQ8 (hg.symm ▸ hqA)
theorem mP5
    {N A : Set X} (hAN : A ⊆ N)
    {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r A)
    (hr : ∀ x, r x ∈ A)
    {s : C(N, N)}
    (K : (ContinuousMap.id N).HomotopyRel s (Subtype.val ⁻¹' A))
    (hs : ∀ n, (s n : X) ∈ A)
    {p : E → N} (hp : IsCoveringMap p) [Qz E]
    (hcard : ∀ n : N, (p ⁻¹' {n}).ncard = 2) :
    let f : X → N := fun x => ⟨r x, hAN (hr x)⟩
    IsCoveringMap (cpC.proj p f) ∧
      Qz (cpC.Total p f) ∧
      ∀ x : X, (cpC.proj p f ⁻¹' {x}).ncard = 2 := by
  dsimp only
  refine ⟨cpC.isCoveringMap hp (r.continuous.subtype_mk _),
    hp.abqA hAN H hr K hs, ?_⟩
  intro x
  rw [cpC.iRa]
  exact hcard _
end IsCoveringMap
end
section
open Set Topology
namespace Geometry
variable {X Y E α T : Type*} [Qb X] [Qb Y]
  [Qb E]
theorem aa2R
    (H G : X ≃ₜ X) {U : Set X} (heq : EqOn H G U)
    (hfix : EqOn G id Uᶜ) {x : X} (hx : H x ∈ U) : H x = G x := by
  have hi : EqOn G.symm id Uᶜ := by
    intro y hy
    apply G.injective
    rw [G.apply_symm_apply]
    exact (hfix hy).symm
  have hy := gTK G.symm hi hx
  have he : H (G.symm (H x)) = H x := (heq hy).trans (G.apply_symm_apply _)
  exact heq (H.injective he ▸ hy)
end Geometry
end
section
namespace PoincareMT.aY.dO
variable {X : Type*} [Qb X] {b x y : X}
theorem q35
    (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b x) (q : Path b y) (a : Path x y) (c : Path y x) :
    awt q q (c.trans a) ∈ J ↔ awt p p (a.trans c) ∈ J := by
  rw [aV0 q p q, aV0 p q p]
  exact Subgroup.Normal.mem_comm_iff ‹J.Normal›
end PoincareMT.aY.dO
namespace Path
open PoincareMT.aY.dO
variable {X : Type*} [Qb X] {b x y : X}
theorem gUx (p : Path b x) {a c : Path x x}
    (h : a.Homotopic c) : p.auX a = p.auX c := by
  exact inv_injective (fu5 p p h)
theorem aa9j
    (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b x) (q : Path b y) (a : Path x y) (c : Path y x) :
    q.auX (c.trans a) ∈ J ↔ p.auX (a.trans c) ∈ J := by
  simpa only [q1S, J.inv_mem_iff] using q35 J p q a c
end Path
namespace PoincareMT.aY.dO
variable {X : Type*} [Qb X] {b x y : X}
variable {z0 z1 a0 a1 c0 c1 l0 l1 r0 r1 : X}
theorem aa9k
    (p : Path b z0) (q : Path b z1)
    (ra0 : Path z0 a0) (rc0 : Path z0 c0) (rl0 : Path z0 l0) (rr0 : Path z0 r0)
    (ra1 : Path z1 a1) (rc1 : Path z1 c1) (rl1 : Path z1 l1) (rr1 : Path z1 r1)
    (U0 : Path a0 c0) (L0 : Path l0 a0) (R0 : Path r0 c0)
    (U1 : Path a1 c1) (L1 : Path l1 a1) (R1 : Path r1 c1)
    (hU0 : U0.Homotopic (ra0.symm.trans rc0))
    (hL0 : L0.Homotopic (rl0.symm.trans ra0))
    (hR0 : R0.Homotopic (rr0.symm.trans rc0))
    (hU1 : U1.Homotopic (ra1.symm.trans rc1))
    (hL1 : L1.Homotopic (rl1.symm.trans ra1))
    (hR1 : R1.Homotopic (rr1.symm.trans rc1))
    (a : Path a0 a1) (β : Path r1 l1) (c : Path c1 c0) (d : Path l0 r0) :
    let A := awt (p.trans ra0) (q.trans ra1) a
    let B := awt (q.trans rr1) (q.trans rl1) β
    let C := awt (q.trans rc1) (p.trans rc0) c
    let D := awt (p.trans rl0) (p.trans rr0) d
    awt (p.trans rc0) (p.trans rc0)
        (((U0.symm.trans a).trans U1).trans c) = A * C ∧
      awt (p.trans rc0) (p.trans rc0)
        (((((((R0.symm.trans d.symm).trans L0).trans a).trans L1.symm).trans
          β.symm).trans R1).trans c) = D⁻¹ * A * B⁻¹ * C := by
  dsimp only
  have hu0 := bEd p ra0 rc0 U0 hU0
  have hl0 := bEd p rl0 ra0 L0 hL0
  have hr0 := bEd p rr0 rc0 R0 hR0
  have hu1 := bEd q ra1 rc1 U1 hU1
  have hl1 := bEd q rl1 ra1 L1 hL1
  have hr1 := bEd q rr1 rc1 R1 hR1
  constructor
  · rw [aV0 (p.trans rc0) (q.trans rc1) (p.trans rc0),
      aV0 (p.trans rc0) (q.trans ra1) (q.trans rc1),
      aV0 (p.trans rc0) (p.trans ra0) (q.trans ra1),
      dg4, hu0, hu1, inv_one, one_mul, mul_one]
  · rw [aV0 (p.trans rc0) (q.trans rc1) (p.trans rc0),
      aV0 (p.trans rc0) (q.trans rr1) (q.trans rc1),
      aV0 (p.trans rc0) (q.trans rl1) (q.trans rr1),
      aV0 (p.trans rc0) (q.trans ra1) (q.trans rl1),
      aV0 (p.trans rc0) (p.trans ra0) (q.trans ra1),
      aV0 (p.trans rc0) (p.trans rl0) (p.trans ra0),
      aV0 (p.trans rc0) (p.trans rr0) (p.trans rl0)]
    simp only [dg4, hl0, hr0, hl1, hr1, inv_one, one_mul, mul_one]
theorem aa9l
    (p : Path b z0) (q : Path b z1)
    (ra0 : Path z0 a0) (rc0 : Path z0 c0) (rl0 : Path z0 l0) (rr0 : Path z0 r0)
    (ra1 : Path z1 a1) (rc1 : Path z1 c1) (rl1 : Path z1 l1) (rr1 : Path z1 r1)
    (U0 : Path a0 c0) (L0 : Path l0 a0) (R0 : Path r0 c0)
    (U1 : Path a1 c1) (L1 : Path l1 a1) (R1 : Path r1 c1)
    (hU0 : U0.Homotopic (ra0.symm.trans rc0))
    (hL0 : L0.Homotopic (rl0.symm.trans ra0))
    (hR0 : R0.Homotopic (rr0.symm.trans rc0))
    (hU1 : U1.Homotopic (ra1.symm.trans rc1))
    (hL1 : L1.Homotopic (rl1.symm.trans ra1))
    (hR1 : R1.Homotopic (rr1.symm.trans rc1))
    (a : Path a1 a0) (β : Path r0 l1) (c : Path c1 c0) (d : Path l0 r1) :
    let A := awt (q.trans ra1) (p.trans ra0) a
    let B := awt (p.trans rr0) (q.trans rl1) β
    let C := awt (q.trans rc1) (p.trans rc0) c
    let D := awt (p.trans rl0) (q.trans rr1) d
    awt (p.trans rc0) (p.trans rc0)
        (((c.symm.trans U1.symm).trans a).trans U0) = C⁻¹ * A ∧
      awt (p.trans rc0) (p.trans rc0)
        (((((((R0.symm.trans β).trans L1).trans a).trans L0.symm).trans
          d).trans R1).trans c) = B * A * D * C := by
  dsimp only
  have hu0 := bEd p ra0 rc0 U0 hU0
  have hl0 := bEd p rl0 ra0 L0 hL0
  have hr0 := bEd p rr0 rc0 R0 hR0
  have hu1 := bEd q ra1 rc1 U1 hU1
  have hl1 := bEd q rl1 ra1 L1 hL1
  have hr1 := bEd q rr1 rc1 R1 hR1
  constructor
  · rw [aV0 (p.trans rc0) (p.trans ra0) (p.trans rc0),
      aV0 (p.trans rc0) (q.trans ra1) (p.trans ra0),
      aV0 (p.trans rc0) (q.trans rc1) (q.trans ra1)]
    simp only [dg4, hu0, hu1, inv_one, mul_one]
  · rw [aV0 (p.trans rc0) (q.trans rc1) (p.trans rc0),
      aV0 (p.trans rc0) (q.trans rr1) (q.trans rc1),
      aV0 (p.trans rc0) (p.trans rl0) (q.trans rr1),
      aV0 (p.trans rc0) (p.trans ra0) (p.trans rl0),
      aV0 (p.trans rc0) (q.trans ra1) (p.trans ra0),
      aV0 (p.trans rc0) (q.trans rl1) (q.trans ra1),
      aV0 (p.trans rc0) (p.trans rr0) (q.trans rl1)]
    simp only [dg4, hl0, hr0, hl1, hr1, inv_one, one_mul, mul_one]
end PoincareMT.aY.dO
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M02.Topology
export Poincare.Topology (mxM qBo j8W)
end PoincareMT.Proofs.M02.Topology
end
section
open Set
open scoped ContDiff
namespace ContinuousLinearMap
variable {E F : Type*} [Qd E] [Qk ℝ E]
  [Qd F] [Qk ℝ F]
def cXg (J : F →L[ℝ] E) (Q0 Q : E →L[ℝ] F) : E →L[ℝ] F :=
  Q + (ContinuousLinearMap.id ℝ F - Q.comp J).comp Q0
theorem niE (J : F →L[ℝ] E) (Q0 : E →L[ℝ] F)
    (h0 : Function.RightInverse J Q0) (Q : E →L[ℝ] F) :
    Function.RightInverse J (cXg J Q0 Q) := by
  intro x
  change Q (J x) + (Q0 (J x) - Q (J (Q0 (J x)))) = x
  rw [h0 x]
  abel
theorem gZU (J : F →L[ℝ] E) (Q0 Q : E →L[ℝ] F)
    (hQ : Function.RightInverse J Q) : cXg J Q0 Q = Q := by
  ext x
  change Q x + (Q0 x - Q (J (Q0 x))) = Q x
  rw [hQ (Q0 x), sub_self, add_zero]
theorem niD (J : F →L[ℝ] E) (Q0 : E →L[ℝ] F) (n : ℕ∞ω) :
    Qc ℝ n (cXg J Q0) :=
  contDiff_id.add ((contDiff_const.sub (contDiff_id.clm_comp contDiff_const)).clm_comp
    contDiff_const)
end ContinuousLinearMap
namespace ContinuousLinearMap
variable {E F : Type*} [Qd E] [Qs ℝ E]
  [FiniteDimensional ℝ E] [Qd F] [Qs ℝ F]
  [FiniteDimensional ℝ F]
theorem niA (J : F →L[ℝ] E) (Q0 : E →L[ℝ] F)
    (h0 : Function.RightInverse J Q0) (S : Set E) :
    IsOpen {Q : E →L[ℝ] F | (cXg J Q0 Q).ker.aHD S} := by
  let g : (E →L[ℝ] F) → {Q : E →L[ℝ] F // Function.Surjective Q} := fun Q =>
    ⟨cXg J Q0 Q, (niE J Q0 h0 Q).surjective⟩
  have hg : Qj g := (niD J Q0 0).continuous.subtype_mk _
  have hc : Qj (fun Q : E →L[ℝ] F =>
      (⟨(cXg J Q0 Q).ker⟩ : Geometry.aLx E)) := by
    rw [Geometry.aLx.niC]
    change Qj (fun Q => (g Q).val.ker.starProjection)
    exact acNs.comp hg
  exact (Geometry.aLx.niz S).preimage hc
end ContinuousLinearMap
end
section
open Set Metric
theorem IsCompact.gUs {E : Type*}
    [Qd E] [Qk ℝ E] {s : Set E}
    (hs : Ql s) (hcv : Convex ℝ s) (hne : (interior s).Nonempty) :
    ∃ (h : s ≃ₜ closedBall (0 : E) 1) (hb : frontier s ≃ₜ sphere (0 : E) 1),
      ∀ x : frontier s, h ⟨x, hs.isClosed.frontier_subset x.property⟩ =
        ⟨hb x, sphere_subset_closedBall (hb x).property⟩ := by
  obtain ⟨e, _, he, cW⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcv hne hs.isBounded
  rw [hs.isClosed.closure_eq] at he
  let h := (e.image s).trans (Homeomorph.setCongr he)
  let hb := (e.image (frontier s)).trans (Homeomorph.setCongr cW)
  refine ⟨h, hb, ?_⟩
  intro x
  apply Subtype.ext
  rfl
end
section
open Set
namespace AffineSubspace
variable {E : Type*} [Qd E] [Qk ℝ E]
noncomputable def f6K (A : AffineSubspace ℝ E) (p : A) :
    A.direction →ᵃⁱ[ℝ] E := by
  let : Nonempty A := ⟨p⟩
  exact A.subtypeₐᵢ.comp (AffineIsometryEquiv.vaddConst ℝ p).toAffineIsometry
theorem ac0m (A : AffineSubspace ℝ E) (p : A) (x : A.direction) :
    A.f6K p x = (x : E) + (p : E) := rfl
theorem qQC (A : AffineSubspace ℝ E) (p : A) :
    range (A.f6K p) = (A : Set E) := by
  let : Nonempty A := ⟨p⟩
  change range (Subtype.val ∘ (AffineIsometryEquiv.vaddConst ℝ p)) = _
  rw [range_comp, (AffineIsometryEquiv.vaddConst ℝ p).surjective.range_eq]
  simp
variable [FiniteDimensional ℝ E]
theorem acHC {S : Set E} (hS : Ql S)
    (hc : Convex ℝ S) (p : affineSpan ℝ S) :
    let a := (affineSpan ℝ S).f6K p
    Ql (a ⁻¹' S) ∧ Convex ℝ (a ⁻¹' S) ∧ (interior (a ⁻¹' S)).Nonempty ∧
      a '' (a ⁻¹' S) = S ∧ a '' frontier (a ⁻¹' S) = intrinsicFrontier ℝ S := by
  let A := affineSpan ℝ S
  let : Nonempty A := ⟨p⟩
  let e := AffineIsometryEquiv.vaddConst ℝ p
  let a := A.f6K p
  have hrange : S ⊆ range a := by
    rw [qQC]
    exact subset_affineSpan ℝ S
  have hne : S.Nonempty := by
    by_contra h
    have he : S = ∅ := not_nonempty_iff_eq_empty.mp h
    have hp : (p : E) ∈ (⊥ : AffineSubspace ℝ E) := by
      simpa only [he, span_empty] using p.property
    exact notMem_bot ℝ E (p : E) hp
  refine ⟨a.isometry.isEmbedding.isInducing.isCompact_preimage' hS hrange,
    hc.affine_preimage a.toAffineMap, ?_, image_preimage_eq_of_subset hrange, ?_⟩
  · obtain ⟨_, q, hq, rfl⟩ := Set.Nonempty.intrinsicInterior hc hne
    change (interior (e.toHomeomorph ⁻¹' (Subtype.val ⁻¹' S : Set A))).Nonempty
    rw [← e.toHomeomorph.preimage_interior]
    refine ⟨e.symm q, ?_⟩
    change e (e.symm q) ∈ interior (Subtype.val ⁻¹' S : Set A)
    rwa [e.apply_symm_apply]
  · change (Subtype.val ∘ e.toHomeomorph) ''
        frontier (e.toHomeomorph ⁻¹' (Subtype.val ⁻¹' S : Set A)) =
      Subtype.val '' frontier (Subtype.val ⁻¹' S : Set A)
    rw [← e.toHomeomorph.preimage_frontier]
    calc
      (Subtype.val ∘ e.toHomeomorph) ''
          (e.toHomeomorph ⁻¹' frontier (Subtype.val ⁻¹' S : Set A)) =
        Subtype.val '' (e.toHomeomorph ''
          (e.toHomeomorph ⁻¹' frontier (Subtype.val ⁻¹' S : Set A))) := by
            rw [image_image]
            rfl
      _ = _ := by rw [e.toHomeomorph.surjective.image_preimage]
end AffineSubspace
end
section
open Set
namespace ContinuousMap
variable {E B Y : Type*} [Qd E] [Qk ℝ E] [ProperSpace E]
  [Qb B] [LocallyCompactSpace B] [Qb Y] [ContractibleSpace Y]
theorem acMl {C : Set E}
    (hC : IsClosed C) (hc : Convex ℝ C) (hi : (interior C).Nonempty)
    (hb : Bornology.IsBounded C) (f : C(frontier C × B, Y)) :
    ∃ g : C(C × B, Y), ∀ x : frontier C, ∀ b : B,
      g (⟨x, hC.frontier_subset x.property⟩, b) = f (x, b) := by
  let : ContractibleSpace C(B, Y) := acIm B Y
  obtain ⟨g, hg⟩ := ac1s hC hc hi hb f.curry
  refine ⟨g.uncurry, ?_⟩
  intro x b
  exact congrArg (fun k : C(B, Y) => k b) (hg x)
end ContinuousMap
end
section
open Set
namespace IsCoveringMap
theorem ac5D
    {A E X : Type*} [Qb A] [Qb E] [Qb X]
    [CompactSpace A] [Nonempty A] [T2Space E] [Qz E]
    {p : E → X} (hp : IsCoveringMap p)
    (hcard : ∀ x : X, (p ⁻¹' {x}).ncard = 2)
    (f : C(A, X)) (g : C(A, E)) (hg : ∀ a, p (g a) = f a)
    {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r (range f))
    (hr : ∀ x, r x ∈ range f) :
    ∃ T : E ≃ₜ E, (∀ e, p (T e) = p e) ∧
      (∀ e, T (T e) = e) ∧ (∀ e, T e ≠ e) ∧
      p ⁻¹' range f = range g ∪ T '' range g ∧
      ∃ a b : A, g a = T (g b) ∧ g a ≠ g b ∧ f a = f b := by
  classical
  obtain ⟨T, hTp, hTT, bqc⟩ := hp.ac5E hcard
  have aiS (e : E) : p ⁻¹' {p e} = {e, T e} := by
    have hsub : ({e, T e} : Set E) ⊆ p ⁻¹' {p e} := by
      intro y hy
      rcases mem_insert_iff.mp hy with hye | hyT
      · exact congrArg p hye
      · exact (congrArg p (mem_singleton_iff.mp hyT)).trans (hTp e)
    have hfinite : (p ⁻¹' {p e}).Finite := finite_of_ncard_pos (by rw [hcard]; norm_num)
    have hle : (p ⁻¹' {p e}).ncard ≤ ({e, T e} : Set E).ncard := by
      rw [hcard, ncard_pair (bqc e).symm]
    exact (eq_of_subset_of_ncard_le hsub hle hfinite).symm
  have kL : p ⁻¹' range f = range g ∪ T '' range g := by
    ext e
    constructor
    · rintro ⟨a, ha⟩
      have he : e ∈ p ⁻¹' {p (g a)} := ha.symm.trans (hg a).symm
      rw [aiS] at he
      rcases mem_insert_iff.mp he with he | he
      · exact Or.inl ⟨a, he.symm⟩
      · exact Or.inr ⟨g a, mem_range_self a, (mem_singleton_iff.mp he).symm⟩
    · rintro (⟨a, rfl⟩ | ⟨y, ⟨a, rfl⟩, rfl⟩)
      · exact ⟨a, (hg a).symm⟩
      · exact ⟨a, ((hTp (g a)).trans (hg a)).symm⟩
  have hconn := hp.rcC H hr
  have hclosed : IsClosed (range g) := (isCompact_range g.continuous).isClosed
  have nbg : IsClosed (T '' range g) :=
    ((isCompact_range g.continuous).image T.continuous).isClosed
  obtain ⟨a0⟩ := ‹Nonempty A›
  have hleft : (p ⁻¹' range f ∩ range g).Nonempty :=
    ⟨g a0, ⟨a0, (hg a0).symm⟩, mem_range_self a0⟩
  have hright : (p ⁻¹' range f ∩ T '' range g).Nonempty :=
    ⟨T (g a0), ⟨a0, ((hTp (g a0)).trans (hg a0)).symm⟩,
      ⟨g a0, mem_range_self a0, rfl⟩⟩
  obtain ⟨e, _, ⟨a, hae⟩, y, ⟨b, hby⟩, hye⟩ :=
    isPreconnected_closed_iff.mp hconn.isPreconnected (range g) (T '' range g)
      hclosed nbg kL.subset hleft hright
  have hab : g a = T (g b) := hae.trans (hye.symm.trans (congrArg T hby).symm)
  have hne : g a ≠ g b := fun heq => bqc (g b) (hab.symm.trans heq)
  have r8 : f a = f b := (hg a).symm.trans
    ((congrArg p hab).trans ((hTp (g b)).trans (hg b)))
  exact ⟨T, hTp, hTT, bqc, kL, a, b, hab, hne, r8⟩
end IsCoveringMap
end
section
open Set Filter bbn
open scoped Topology BigOperators
namespace Polygon
variable {n : ℕ}
private theorem ac4t {a b q : ℝ × ℝ}
    (hab : a.1 ≠ b.1) (hq : q ∉ segment ℝ a b) :
    ∀ᶠ y in 𝓝 q.2, (q.1, y) ∉ segment ℝ a b := by
  by_cases hx : q.1 ∈ uIcc a.1 b.1
  · have hy : q.2 ≠ height a b q.1 := fun h => hq ((ccR hab).mpr ⟨hx, h⟩)
    filter_upwards [eventually_ne_nhds hy] with y hy
    simpa only [ccR hab, hx, true_and] using hy
  · exact Eventually.of_forall fun y => by simp only [ccR hab, hx, false_and,
      not_false_eq_true]
private theorem ac4u {a b q : ℝ × ℝ}
    (hab : a.1 ≠ b.1) (hq : q ∉ segment ℝ a b) :
    ∀ᶠ y in 𝓝 q.2, b8l a b (q.1, y) = b8l a b q := by
  have hc : Qj (fun y : ℝ => (q.1, y)) := continuous_const.prodMk continuous_id
  filter_upwards [hc.continuousAt.eventually (rNV hab hq)]
    with y hy
  simpa only [b8l, b8k] using hy
theorem rKs (P : Polygon (ℝ × ℝ) n)
    (hP : P.cjG) {q : ℝ × ℝ} {i : Fin n}
    (hqi : q ∈ P.edgeSet ℝ i)
    (abZ : ∀ j, j ≠ i → q ∉ P.edgeSet ℝ j) :
    ∀ᶠ y in 𝓝 q.2,
      P.aV3 (q.1, y) = P.aV3 q +
        (b8k (P i).1 q - b8k (P (finRotate n i)).1 q) *
          (if y < q.2 then 1 else 0) := by
  classical
  have ju : q.2 = height (P i) (P (finRotate n i)) q.1 :=
    ((ccR (hP i)).mp (by
      simpa only [edgeSet, affineSegment_eq_segment] using hqi)).2
  have hzero : b8l (P i) (P (finRotate n i)) q = 0 := by
    simp only [b8l, ekw, ← ju, lt_self_iff_false,
      if_false, mul_zero]
  have hrest (j : Fin n) (hj : j ∈ Finset.univ.erase i) : ∀ᶠ y in 𝓝 q.2,
      b8l (P j) (P (finRotate n j)) (q.1, y) =
        b8l (P j) (P (finRotate n j)) q := by
    apply ac4u (hP j)
    simpa only [edgeSet, affineSegment_eq_segment] using
      abZ j (Finset.ne_of_mem_erase hj)
  filter_upwards [(Finset.univ.erase i).eventually_all.mpr hrest] with y hy
  have hsum : (∑ j ∈ Finset.univ.erase i,
      b8l (P j) (P (finRotate n j)) (q.1, y)) =
      ∑ j ∈ Finset.univ.erase i, b8l (P j) (P (finRotate n j)) q :=
    Finset.sum_congr rfl fun j hj => hy j hj
  unfold aV3
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => b8l (P j) (P (finRotate n j)) q)
      (Finset.mem_univ i), hsum, hzero, add_zero]
  simp only [b8l, ekw, ← ju, b8k]
theorem acUZ (P : Polygon (ℝ × ℝ) n)
    (hP : P.cjG) {q : ℝ × ℝ} {i : Fin n}
    (hqi : q ∈ P.edgeSet ℝ i) (l7 : ∀ j, q.1 ≠ (P j).1)
    (abZ : ∀ j, j ≠ i → q ∉ P.edgeSet ℝ j) :
    ∃ a ∈ (P.boundary ℝ)ᶜ, ∃ b ∈ (P.boundary ℝ)ᶜ,
      P.aV3 a ≠ P.aV3 b := by
  classical
  have ahG := (ccR (hP i)).mp (show
      q ∈ segment ℝ (P i) (P (finRotate n i)) by
    simpa only [edgeSet, affineSegment_eq_segment] using hqi)
  let d := b8k (P i).1 q - b8k (P (finRotate n i)).1 q
  have hd : d ≠ 0 := by
    rcases mem_uIcc.mp ahG.1 with h | h
    · have hb : q.1 < (P (finRotate n i)).1 := lt_of_le_of_ne h.2 (l7 _)
      norm_num only [d, b8k, if_pos h.1, if_neg (not_le_of_gt hb)]
    · have ha : q.1 < (P i).1 := lt_of_le_of_ne h.2 (l7 _)
      norm_num only [d, b8k, if_pos h.1, if_neg (not_le_of_gt ha)]
  have kO (j : Fin n) : ∀ᶠ y in 𝓝 q.2, j ≠ i → (q.1, y) ∉ P.edgeSet ℝ j := by
    by_cases hji : j = i
    · exact Eventually.of_forall fun _ => fun h => (h hji).elim
    · have hj := ac4t (hP j) (show
          q ∉ segment ℝ (P j) (P (finRotate n j)) by
        simpa only [edgeSet, affineSegment_eq_segment] using abZ j hji)
      filter_upwards [hj] with y hy
      simpa only [edgeSet, affineSegment_eq_segment] using fun _ : j ≠ i => hy
  have iJ := (P.rKs hP hqi abZ).and
    (Filter.eventually_all.mpr kO)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp iJ
  have nW : q.2 - ε / 2 ∈ Metric.ball q.2 ε := by
    rw [Metric.mem_ball, Real.dist_eq,
      show q.2 - ε / 2 - q.2 = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have tW : q.2 + ε / 2 ∈ Metric.ball q.2 ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have g0J : q.2 - ε / 2 < q.2 := sub_lt_self _ (half_pos hε)
  have rNW : q.2 < q.2 + ε / 2 := lt_add_of_pos_right _ (half_pos hε)
  have hcomp (y : ℝ) (hy : y ≠ q.2)
      (dmP : ∀ j, j ≠ i → (q.1, y) ∉ P.edgeSet ℝ j) :
      (q.1, y) ∈ (P.boundary ℝ)ᶜ := by
    intro hm
    obtain ⟨j, hj⟩ := mem_iUnion.mp hm
    by_cases hji : j = i
    · subst j
      have hj' := (ccR (hP i)).mp (show
          (q.1, y) ∈ segment ℝ (P i) (P (finRotate n i)) by
        simpa only [edgeSet, affineSegment_eq_segment] using hj)
      exact hy (hj'.2.trans ahG.2.symm)
    · exact dmP j hji hj
  refine ⟨_, hcomp _ g0J.ne (hball nW).2,
    _, hcomp _ rNW.ne' (hball tW).2, ?_⟩
  have hl := (hball nW).1
  have hh := (hball tW).1
  simp only [if_pos g0J, mul_one] at hl
  simp only [if_neg (not_lt_of_ge rNW.le), mul_zero, add_zero] at hh
  rw [hl, hh]
  change P.aV3 q + d ≠ P.aV3 q
  omega
end Polygon
end
section
open Set
namespace Module.Basis
variable {ι E F : Type*}
  [Qd E] [Qk ℝ E]
  [Qd F] [Qk ℝ F]
def gfa (b : Basis ι ℝ E) (s t : Set ι) : Set E :=
  {x | (∀ i ∉ t, 0 ≤ b.repr x i) ∧ ∀ i ∉ s, b.repr x i ≤ 0}
theorem acLU [Finite ι] (b : Basis ι ℝ E) (s t : Set ι) :
    IsClosed (b.gfa s t) := by
  classical
  let := Fintype.ofFinite ι
  have hc : ∀ i, Qj (fun x : E => b.repr x i) :=
    fun i => (continuous_apply i).comp b.equivFunL.continuous
  change IsClosed {x : E | (∀ i ∉ t, 0 ≤ b.repr x i) ∧ ∀ i ∉ s, b.repr x i ≤ 0}
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter (fun i => isClosed_iInter (fun _ : i ∉ t =>
    isClosed_le (continuous_const (y := (0 : ℝ))) (hc i)))).inter
    (isClosed_iInter (fun i => isClosed_iInter (fun _ : i ∉ s =>
      isClosed_le (hc i) (continuous_const (y := (0 : ℝ))))))
theorem acLV (b : Basis ι ℝ E) {s t : Set ι} {x : E}
    (hx : x ∈ b.gfa s t) {r : ℝ} (hr : 0 ≤ r) : r • x ∈ b.gfa s t := by
  constructor
  · intro i hi
    simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using mul_nonneg hr (hx.1 i hi)
  · intro i hi
    simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using
      mul_nonpos_of_nonneg_of_nonpos hr (hx.2 i hi)
theorem njf [Finite ι] (b : Basis ι ℝ E) (s t : Set ι) (z : E) :
    z ∈ b.gfa s t ↔ ∃ x ∈ b.eEY s,
      ∃ y ∈ b.eEY t, z = x - y := by
  classical
  let := Fintype.ofFinite ι
  constructor
  · intro hz
    let x := b.equivFunL.symm (fun i => max (b.repr z i) 0)
    let y := b.equivFunL.symm (fun i => max (-b.repr z i) 0)
    have hx : ∀ i, b.repr x i = max (b.repr z i) 0 :=
      fun i => congrFun (b.equivFunL.apply_symm_apply _) i
    have hy : ∀ i, b.repr y i = max (-b.repr z i) 0 :=
      fun i => congrFun (b.equivFunL.apply_symm_apply _) i
    refine ⟨x, ⟨fun i => ?_, fun i hi => ?_⟩,
      y, ⟨fun i => ?_, fun i hi => ?_⟩, ?_⟩
    · rw [hx]
      exact le_max_right _ _
    · rw [hx, max_eq_right (hz.2 i hi)]
    · rw [hy]
      exact le_max_right _ _
    · rw [hy, max_eq_right (neg_nonpos.mpr (hz.1 i hi))]
    · apply b.repr.injective
      ext i
      simp only [map_sub, Finsupp.sub_apply, hx, hy, max_zero_sub_eq_self]
  · rintro ⟨x, hx, y, hy, rfl⟩
    constructor
    · intro i hi
      simpa only [map_sub, Finsupp.sub_apply, hy.2 i hi, sub_zero] using hx.1 i
    · intro i hi
      simpa only [map_sub, Finsupp.sub_apply, hx.2 i hi, zero_sub] using neg_nonpos.mpr (hy.1 i)
theorem nje [Finite ι] (b : Basis ι ℝ E) {s t : Set ι}
    (Q : E →L[ℝ] F)
    (hQ : InjOn Q (convexHull ℝ (insert 0 (b '' s)) ∪ convexHull ℝ (insert 0 (b '' t))))
    {z : E} (hz : z ∈ b.gfa s t) (hQz : Q z = 0) : z = 0 := by
  obtain ⟨x, hx, y, hy, rfl⟩ := (b.njf s t z).mp hz
  obtain ⟨r, hr, u, hu, hru⟩ := b.rHI hx
  obtain ⟨q, hq, v, hv, hqv⟩ := b.rHI hy
  have hsum : 0 < r + q := add_pos hr hq
  let u' : E := (r / (r + q)) • u
  let v' : E := (q / (r + q)) • v
  have hu' : u' ∈ convexHull ℝ (insert 0 (b '' s)) :=
    (convex_convexHull ℝ _).smul_mem_of_zero_mem
      (subset_convexHull ℝ _ (mem_insert _ _)) hu
      ⟨div_nonneg hr.le hsum.le, (div_le_one hsum).mpr (by linarith)⟩
  have hv' : v' ∈ convexHull ℝ (insert 0 (b '' t)) :=
    (convex_convexHull ℝ _).smul_mem_of_zero_mem
      (subset_convexHull ℝ _ (mem_insert _ _)) hv
      ⟨div_nonneg hq.le hsum.le, (div_le_one hsum).mpr (by linarith)⟩
  have grG : (r + q) • u' = x := by
    dsimp only [u']
    rw [smul_smul, mul_div_cancel₀ _ hsum.ne', hru]
  have ekh : (r + q) • v' = y := by
    dsimp only [v']
    rw [smul_smul, mul_div_cancel₀ _ hsum.ne', hqv]
  have he : (r + q) • Q u' = (r + q) • Q v' := by
    rw [← map_smul, ← map_smul, grG, ekh]
    exact sub_eq_zero.mp (by simpa only [map_sub] using hQz)
  have he' : Q u' = Q v' := by
    have h := congrArg (fun w : F => (r + q)⁻¹ • w) he
    simpa only [inv_smul_smul₀ hsum.ne'] using h
  have huv := hQ (Or.inl hu') (Or.inr hv') he'
  have hxy : x = y := grG.symm.trans ((congrArg (fun w : E => (r + q) • w) huv).trans ekh)
  exact sub_eq_zero.mpr hxy
end Module.Basis
end
section
open Set NormedSpace
variable {E : Type*} [Qd E] [Qk ℝ E]
theorem LinearIndependent.kuc {s : Set E}
    (hs : Qp ℝ ((↑) : s → E)) (r : E → ℝ)
    (hr : ∀ x ∈ s, r x ≠ 0) :
    Qp ℝ ((↑) : ((fun x => r x • x) '' s) → E) := by
  have h := hs.units_smul (fun x : s => Units.mk0 (r x) (hr x x.property))
  have hi : Qp ℝ (fun x : s => r x • (x : E)) := h
  change LinearIndepOn ℝ id ((fun x => r x • x) '' s)
  rw [Set.image_eq_range]
  exact hi.linearIndepOn_id
namespace Geometry.SimplicialComplex
variable {K : SimplicialComplex ℝ E}
theorem ala {s : Finset E} (hs : s ∈ K.faces) :
    (s : Set E) ⊆ K.vertices := by
  rw [vertices_eq]
  exact subset_biUnion_of_mem hs
private theorem rGF
    (hlin : ∀ s ∈ K.faces, Qp ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) {z w : E}
    (hz : z ∈ convexHull ℝ ((fun x => r x • x) '' (s : Set E)))
    (hw : w ∈ convexHull ℝ ((fun x => r x • x) '' (t : Set E)))
    (hzw : NormedSpace.normalize z = NormedSpace.normalize w) :
    z = w ∧ z ∈ convexHull ℝ ((fun x => r x • x) '' ((s : Set E) ∩ t)) := by
  have hrs : ∀ x ∈ (s : Set E), 0 < r x := fun x hx => hr x (ala hs hx)
  have hrt : ∀ x ∈ (t : Set E), 0 < r x := fun x hx => hr x (ala ht hx)
  have h98 := i3L (hlin s hs).b8f r hrs
  have eqJ := i3L (hlin t ht).b8f r hrt
  obtain ⟨x, hxs, hxz⟩ := h98.subset ⟨z, hz, rfl⟩
  obtain ⟨y, hyt, hyw⟩ := eqJ.subset ⟨w, hw, rfl⟩
  have hxy := hinj (convexHull_subset_space hs hxs) (convexHull_subset_space ht hyt)
    (hxz.trans (hzw.trans hyw.symm))
  have c9Z : x ∈ convexHull ℝ ((s : Set E) ∩ t) :=
    K.inter_subset_convexHull hs ht ⟨hxs, hxy ▸ hyt⟩
  have hzero : (0 : E) ∉ convexHull ℝ ((s : Set E) ∩ t) :=
    fun h => (hlin s hs).b8f (convexHull_mono inter_subset_left h)
  have hinter := i3L hzero r (fun x hx => hrs x hx.1)
  obtain ⟨p, hp, hpx⟩ := hinter.symm.subset ⟨x, c9Z, rfl⟩
  have hps : p ∈ convexHull ℝ ((fun x => r x • x) '' (s : Set E)) :=
    convexHull_mono (image_mono inter_subset_left) hp
  have hpt : p ∈ convexHull ℝ ((fun x => r x • x) '' (t : Set E)) :=
    convexHull_mono (image_mono inter_subset_right) hp
  have lgN := (hlin s hs).kuc r (fun x hx => (hrs x hx).ne')
  have acKd := (hlin t ht).kuc r (fun x hx => (hrt x hx).ne')
  have hpz := lgN.iZr hps hz (hpx.trans hxz)
  have hpw := acKd.iZr hpt hw (hpx.trans (hxz.trans hzw))
  exact ⟨hpz.symm.trans hpw, hpz ▸ hp⟩
variable [DecidableEq E]
def cxv (K : SimplicialComplex ℝ E)
    (hlin : ∀ s ∈ K.faces, Qp ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x) : SimplicialComplex ℝ E where
  toPreAbstractSimplicialComplex := K.toPreAbstractSimplicialComplex.map (fun x => r x • x)
  indep := by
    rintro _ ⟨s, hs, rfl⟩
    have h := (hlin s hs).kuc r
      (fun x hx => (hr x (ala hs hx)).ne')
    rw [← Finset.coe_image] at h
    exact h.affineIndependent
  inter_subset_convexHull := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ z ⟨hz, hzt⟩
    simp only [Finset.coe_image] at hz hzt ⊢
    exact convexHull_mono (Set.image_inter_subset _ _ _)
      (rGF hlin hinj r hr hs ht hz hzt rfl).2
theorem acKe (K : SimplicialComplex ℝ E)
    (hlin : ∀ s ∈ K.faces, Qp ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x) :
    (K.cxv hlin hinj r hr).faces =
      (fun s : Finset E => s.image (fun x => r x • x)) '' K.faces := rfl
theorem rFC
    (hlin : ∀ s ∈ K.faces, Qp ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x)
    {s : Finset E} (hs : s ∈ (K.cxv hlin hinj r hr).faces) :
    Qp ℝ ((↑) : s → E) := by
  obtain ⟨t, ht, rfl⟩ := hs
  have h := (hlin t ht).kuc r
    (fun x hx => (hr x (ala ht hx)).ne')
  rwa [← Finset.coe_image] at h
theorem rFD
    (hlin : ∀ s ∈ K.faces, Qp ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x) :
    InjOn (NormedSpace.normalize : E → E) (K.cxv hlin hinj r hr).space := by
  intro z hz w hw hzw
  obtain ⟨_, ⟨s, hs, rfl⟩, hzs⟩ := mem_space_iff.mp hz
  obtain ⟨_, ⟨t, ht, rfl⟩, hwt⟩ := mem_space_iff.mp hw
  simp only [Finset.coe_image] at hzs hwt
  exact (rGF hlin hinj r hr hs ht hzs hwt hzw).1
theorem ge1
    (hlin : ∀ s ∈ K.faces, Qp ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x) :
    NormedSpace.normalize '' (K.cxv hlin hinj r hr).space =
      NormedSpace.normalize '' K.space := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, hzs⟩ := mem_space_iff.mp hz
    rw [Finset.coe_image] at hzs
    have h := i3L (hlin s hs).b8f r
      (fun x hx => hr x (ala hs hx))
    obtain ⟨x, hx, he⟩ := h.subset ⟨z, hzs, rfl⟩
    exact ⟨x, convexHull_subset_space hs hx, he⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    have h := i3L (hlin s hs).b8f r
      (fun x hx => hr x (ala hs hx))
    obtain ⟨z, hz, he⟩ := h.symm.subset ⟨x, hxs, rfl⟩
    refine ⟨z, convexHull_subset_space (K := K.cxv hlin hinj r hr)
      (show s.image (fun x => r x • x) ∈ _ from ⟨s, hs, rfl⟩) ?_, he⟩
    simpa only [Finset.coe_image] using hz
end Geometry.SimplicialComplex
end
section
open Set
namespace SimpleGraph
variable {V E : Type*} [AddCommGroup E] [Module ℝ E]
theorem ac3T (G : Qx V) (p : V → E)
    (S : Set (Qx V)) (hcycles : ∀ H ∈ S, H.IsCycles)
    (hcover : ∀ v w, G.Adj v w ↔ ∃ H ∈ S, H.Adj v w)
    (hdisj : S.Pairwise (fun H J => Disjoint (H.akK p) (J.akK p))) :
    G.IsCycles := by
  classical
  intro v hv
  obtain ⟨w, hvw⟩ := hv
  obtain ⟨H, hH, kv2⟩ := (hcover v w).mp hvw
  have ccA : G.neighborSet v = H.neighborSet v := by
    ext u
    constructor
    · intro hvu
      obtain ⟨J, hJ, rNR⟩ := (hcover v u).mp hvu
      have hJH : J = H := by
        by_contra hne
        have hpJ : p v ∈ J.akK p :=
          ⟨v, u, rNR, left_mem_segment ℝ (p v) (p u)⟩
        have hpH : p v ∈ H.akK p :=
          ⟨v, w, kv2, left_mem_segment ℝ (p v) (p w)⟩
        exact Set.disjoint_left.mp (hdisj hJ hH hne) hpJ hpH
      exact hJH ▸ rNR
    · intro hvu
      exact (hcover v u).mpr ⟨H, hH, hvu⟩
  rw [ccA]
  exact hcycles H hH ⟨w, kv2⟩
theorem IsCycles.abPI {G : Qx V}
    (hG : G.IsCycles) (v : V) :
    (G.neighborSet v).ncard = 0 ∨ (G.neighborSet v).ncard = 2 := by
  by_cases hv : (G.neighborSet v).Nonempty
  · exact Or.inr (hG hv)
  · exact Or.inl (by rw [Set.not_nonempty_iff_eq_empty.mp hv, Set.ncard_empty])
end SimpleGraph
end
section
open Set
namespace SimpleGraph
variable {V : Type*} [Finite V]
theorem ac30 (G : Qx V)
    (heven : ∀ v, Even (G.neighborSet v).ncard) :
    ∃ S : Finset (Qx V),
      (∀ H ∈ S, H.IsCycles ∧ H ≠ ⊥ ∧ H ≤ G) ∧
      (S : Set (Qx V)).Pairwise Disjoint ∧
      (∀ v w, G.Adj v w ↔ ∃ H ∈ S, H.Adj v w) := by
  classical
  let := Fintype.ofFinite V
  generalize hn : G.edgeFinset.card = n
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases hG : G = ⊥
    · subst G
      exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨v, p, hp⟩ := G.ac4e hG heven
    let H := p.toSubgraph.spanningCoe
    have hH : H.IsCycles := hp.isCycles_spanningCoe_toSubgraph
    have hHG : H ≤ G := p.toSubgraph.spanningCoe_le
    have frP : H ≠ ⊥ := by
      have htwo : (H.neighborSet v).ncard = 2 :=
        hp.ncard_neighborSet_toSubgraph_eq_two p.start_mem_support
      intro hbot
      rw [hbot, neighborSet_bot, Set.ncard_empty] at htwo
      omega
    have hlt : G \ H < G := by
      refine lt_of_le_of_ne sdiff_le ?_
      intro heq
      obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp frP
      have hres : (G \ H).Adj a b := heq.symm ▸ hHG hab
      exact hres.2 hab
    have hcount : (G \ H).edgeFinset.card < n := by
      rw [← hn]
      exact Finset.card_lt_card (edgeFinset_strict_mono hlt)
    obtain ⟨S, hS, hdisj, hcover⟩ := ih (G \ H).edgeFinset.card hcount
      (G \ H) (G.ac4f H hHG heven hH)
      (by simp only [edgeFinset_card, ← Nat.card_eq_fintype_card])
    have hHd (J : Qx V) (hJ : J ∈ S) : Disjoint H J := by
      apply SimpleGraph.disjoint_left.mpr
      intro a b hab b5V
      exact ((hS J hJ).2.2 b5V).2 hab
    refine ⟨insert H S, ?_, ?_, ?_⟩
    · intro J hJ
      rcases Finset.mem_insert.mp hJ with rfl | hJ
      · exact ⟨hH, frP, hHG⟩
      · exact ⟨(hS J hJ).1, (hS J hJ).2.1, (hS J hJ).2.2.trans sdiff_le⟩
    · intro J hJ L hL hne
      rcases Finset.mem_insert.mp hJ with rfl | hJ <;>
        rcases Finset.mem_insert.mp hL with rfl | hL
      · exact (hne rfl).elim
      · exact hHd L hL
      · exact (hHd J hJ).symm
      · exact hdisj hJ hL hne
    · intro a b
      constructor
      · intro hab
        by_cases rNU : H.Adj a b
        · exact ⟨H, Finset.mem_insert_self _ _, rNU⟩
        · obtain ⟨J, hJ, b5V⟩ := (hcover a b).mp ⟨hab, rNU⟩
          exact ⟨J, Finset.mem_insert_of_mem hJ, b5V⟩
      · rintro ⟨J, hJ, b5V⟩
        rcases Finset.mem_insert.mp hJ with rfl | hJ
        · exact hHG b5V
        · exact ((hS J hJ).2.2 b5V).1
theorem IsCycles.ac32 {G H J : Qx V} (q : V)
    (hdegree : ∀ v, v ≠ q → (G.neighborSet v).ncard = 2)
    (hHG : H ≤ G) (hJG : J ≤ G) (hH : H.IsCycles)
    (hdisj : Disjoint H J) : H.support ∩ J.support ⊆ {q} := by
  intro v hv
  by_contra hvq
  have hne : v ≠ q := hvq
  obtain ⟨a, ha⟩ := H.mem_support.mp hv.1
  obtain ⟨b, hb⟩ := J.mem_support.mp hv.2
  have hsub : H.neighborSet v ⊆ G.neighborSet v := fun _ hw => hHG hw
  have heq : H.neighborSet v = G.neighborSet v :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hdegree v hne, hH ⟨a, ha⟩])
  have hbH : H.Adj v b := by
    change b ∈ H.neighborSet v
    rw [heq]
    exact hJG hb
  exact SimpleGraph.disjoint_left.mp hdisj v b hbH hb
end SimpleGraph
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def cXi (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) : Set (Finset E) :=
  {e | e ∈ K.faces ∧ A.aJR e}
theorem rma (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (hK : K.faces.Finite) : (K.cXi A).Finite :=
  hK.subset (fun _ he => he.1)
noncomputable def dJT (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) (q : E) : Option (K.cXi A) → E
  | none => q
  | some e => A.bum e.val e.property.2
def du9 [DecidableEq E]
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) (q : E) :
    Qx (Option (K.cXi A)) where
  Adj a b := match a, b with
    | none, none => False
    | none, some e => insert q e.val ∈ K.faces ∧ (insert q e.val).card = 3
    | some e, none => insert q e.val ∈ K.faces ∧ (insert q e.val).card = 3
    | some e, some f => e ≠ f ∧ ∃ t ∈ K.faces, t.card = 3 ∧ e.val ⊆ t ∧ f.val ⊆ t
  symm := ⟨by
    intro a b h
    cases a with
    | none => cases b <;> exact h
    | some e =>
      cases b with
      | none => exact h
      | some f =>
        obtain ⟨hne, t, ht, hc, he, hf⟩ := h
        exact ⟨hne.symm, t, ht, hc, hf, he⟩⟩
  loopless := ⟨by
    intro a h
    cases a with
    | none => exact h
    | some e => exact h.1 rfl⟩
theorem abPF (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hq : q ∈ K.vertices) :
    Function.Injective (K.dJT A q) := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some f =>
      exact False.elim (K.i4D A f.property.1 f.property.2 hq hab.symm)
  | some e =>
    cases b with
    | none =>
      exact False.elim (K.i4D A e.property.1 e.property.2 hq hab)
    | some f =>
      exact congrArg some (K.ac4n A hab)
end Geometry.SimplicialComplex
end
section
open Set
namespace SimpleGraph
variable {V E : Type*} [Finite V] [AddCommGroup E] [Module ℝ E]
theorem f7p (G : Qx V) (p : V → E)
    (hconn : G.Connected) (hdegree : ∀ v, (G.neighborSet v).ncard = 2)
    (hinj : Function.Injective p)
    (hinter : ∀ ⦃v w a b⦄, G.Adj v w → G.Adj a b →
      segment ℝ (p v) (p w) ∩ segment ℝ (p a) (p b) ⊆
        convexHull ℝ (({p v, p w} : Set E) ∩ {p a, p b})) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = G.akK p := by
  obtain ⟨n, e, he⟩ := G.mX1 hconn hdegree
  let P : Polygon E (n + 3) := ⟨fun i => p (e i)⟩
  have hadj (i : Fin (n + 3)) : G.Adj (e i) (e (i + 1)) :=
    (he _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨n, P, hinj.comp e.injective, ?_, (G.ac34 p e he).symm⟩
  intro i j
  simpa only [Polygon.edgeSet, Polygon.aq4, Finset.coe_pair,
    affineSegment_eq_segment, finRotate_apply] using
    (hinter (hadj i) (hadj j))
theorem f6X (G : Qx V) (p : V → E)
    (hdegree : ∀ v, (G.neighborSet v).ncard = 2) (hinj : Function.Injective p)
    (hinter : ∀ ⦃v w a b⦄, G.Adj v w → G.Adj a b →
      segment ℝ (p v) (p w) ∩ segment ℝ (p a) (p b) ⊆
        convexHull ℝ (({p v, p w} : Set E) ∩ {p a, p b})) :
    ∃ (n : G.ConnectedComponent → ℕ) (P : ∀ C, Polygon E (n C + 3)),
      (∀ C, Function.Injective (P C) ∧ (P C).vH ∧
        (P C).boundary ℝ = C.toSimpleGraph.akK (fun v => p v.val)) ∧
      G.akK p = ⋃ C, (P C).boundary ℝ ∧
      Pairwise (fun C D => Disjoint ((P C).boundary ℝ) ((P D).boundary ℝ)) := by
  have hex (C : G.ConnectedComponent) :=
    C.toSimpleGraph.f7p (fun v => p v.val)
      C.connected_toSimpleGraph
      (fun v => (C.co0 G v).trans (hdegree v.val))
      (hinj.comp Subtype.val_injective) (fun {_ _ _ _} hvw hab => hinter hvw hab)
  choose n P amM nmC hbound using hex
  refine ⟨n, P, fun C => ⟨amM C, nmC C, hbound C⟩, ?_, ?_⟩
  · simp only [hbound, G.f7o p]
  · simpa only [hbound] using G.e04 p hinj hinter
end SimpleGraph
end
section
open Set
namespace SimpleGraph
variable {V E : Type*} [AddCommGroup E] [Module ℝ E]
theorem ac3W {G H : Qx V} (hGH : G ≤ H) (p : V → E) :
    G.akK p ⊆ H.akK p := by
  rintro x ⟨v, w, hvw, hx⟩
  exact ⟨v, w, hGH hvw, hx⟩
theorem ac3X (G H J : Qx V)
    (hHG : H ≤ G) (hJG : J ≤ G) (p : V → E) (q : V)
    (hinj : Function.Injective p)
    (hinter : ∀ ⦃v w a b⦄, G.Adj v w → G.Adj a b →
      segment ℝ (p v) (p w) ∩ segment ℝ (p a) (p b) ⊆
        convexHull ℝ (({p v, p w} : Set E) ∩ {p a, p b}))
    (hsupport : H.support ∩ J.support ⊆ {q}) :
    H.akK p ∩ J.akK p ⊆ {p q} := by
  rintro x ⟨⟨v, w, hvw, hx⟩, ⟨a, b, hab, hy⟩⟩
  have hleft : ({p v, p w} : Set E) ⊆ p '' H.support := by
    rintro y (rfl | rfl)
    · exact mem_image_of_mem _ hvw.mem_support_left
    · exact mem_image_of_mem _ hvw.mem_support_right
  have hright : ({p a, p b} : Set E) ⊆ p '' J.support := by
    rintro y (rfl | rfl)
    · exact mem_image_of_mem _ hab.mem_support_left
    · exact mem_image_of_mem _ hab.mem_support_right
  have agh : ({p v, p w} : Set E) ∩ {p a, p b} ⊆ {p q} := by
    have hsub := inter_subset_inter hleft hright
    rw [← image_inter hinj] at hsub
    simpa only [image_singleton] using hsub.trans (image_mono hsupport)
  have h := convexHull_mono agh (hinter (hHG hvw) (hJG hab) ⟨hx, hy⟩)
  simpa only [convexHull_singleton] using h
end SimpleGraph
end
section
open Set
open scoped ContDiff NNReal
namespace ContinuousAffineMap
variable {E F : Type*} [Qd E] [Qk ℝ E]
  [Qd F] [Qk ℝ F]
theorem acHq (a : F →ᴬ[ℝ] E) (Q : F → E →L[ℝ] F)
    (x0 : F) (h0 : Function.RightInverse a.contLinear (Q x0))
    (z : F × (Q x0).ker) :
    (Q x0).projKerOfRightInverse a.contLinear h0 (a.b3U Q x0 z - a 0) = z.2 := by
  have ha : a z.1 - a 0 = a.contLinear z.1 := by
    simpa using (a.contLinear_map_vsub z.1 0).symm
  have he : a.b3U Q x0 z - a 0 =
      (a.b3U Q x0 z - a z.1) + a.contLinear z.1 := by
    rw [← ha]
    abel
  rw [he, map_add, a.rFe Q x0 h0,
    ContinuousLinearMap.projKerOfRightInverse_comp_inv, add_zero]
theorem rFf (a : F →ᴬ[ℝ] E) (Q : F → E →L[ℝ] F)
    (x0 : F) (h0 : Function.RightInverse a.contLinear (Q x0))
    (z : F × (Q x0).ker) :
    Q x0 (a.b3U Q x0 z - a 0) = z.1 - Q z.1 z.2 := by
  have ha : a z.1 - a 0 = a.contLinear z.1 := by
    simpa using (a.contLinear_map_vsub z.1 0).symm
  have he : a.b3U Q x0 z - a 0 =
      (a z.1 - a 0) + (z.2 : E) - a.contLinear (Q z.1 z.2) := by
    unfold b3U
    abel
  have hz : Q x0 (z.2 : E) = 0 := z.2.property
  rw [he, map_sub, map_add, ha, h0, h0, hz, add_zero]
theorem acHr (a : F →ᴬ[ℝ] E) (Q : F → E →L[ℝ] F)
    (x0 : F) (h0 : Function.RightInverse a.contLinear (Q x0))
    {C : Set F} {K : ℝ≥0} (hQ : LipschitzOnWith K Q C) :
    InjOn (a.b3U Q x0) (C ×ˢ {z : (Q x0).ker | (K : ℝ) * ‖z‖ < 1}) := by
  intro u hu v hv he
  have hz : u.2 = v.2 := by
    have h := congrArg (fun w => (Q x0).projKerOfRightInverse a.contLinear h0 (w - a 0)) he
    simpa only [a.acHq Q x0 h0] using h
  have hc := congrArg (fun w => Q x0 (w - a 0)) he
  rw [a.rFf Q x0 h0,
    a.rFf Q x0 h0, ← hz] at hc
  have hd : u.1 - v.1 = (Q u.1 - Q v.1) (u.2 : E) := by
    change u.1 - v.1 = Q u.1 (u.2 : E) - Q v.1 (u.2 : E)
    calc
      u.1 - v.1 = (Q u.1 (u.2 : E) + (u.1 - Q u.1 (u.2 : E))) - v.1 := by abel
      _ = (Q u.1 (u.2 : E) + (v.1 - Q v.1 (u.2 : E))) - v.1 := by rw [hc]
      _ = _ := by abel
  have hbound : ‖Q u.1 - Q v.1‖ ≤ (K : ℝ) * ‖u.1 - v.1‖ := by
    simpa only [dist_eq_norm] using hQ.dist_le_mul u.1 hu.1 v.1 hv.1
  have hop := (Q u.1 - Q v.1).le_opNorm (u.2 : E)
  have hmul := mul_le_mul_of_nonneg_right hbound (norm_nonneg (u.2 : E))
  have cQ : (K : ℝ) * ‖(u.2 : E)‖ < 1 := hu.2
  have cbq : ‖u.1 - v.1‖ = 0 := by
    rw [← hd] at hop
    nlinarith [norm_nonneg (u.1 - v.1)]
  exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp cbq)) hz
theorem acHs (a : F →ᴬ[ℝ] E) (Q : F → E →L[ℝ] F)
    (x0 : F) (h0 : Function.RightInverse a.contLinear (Q x0))
    {C : Set F} {K : ℝ≥0} (hQ : LipschitzOnWith K Q C) :
    ∃ ε : ℝ, 0 < ε ∧ InjOn (a.b3U Q x0)
      (C ×ˢ Metric.ball (0 : (Q x0).ker) ε) := by
  let ε : ℝ := ((K : ℝ) + 1)⁻¹
  have hden : 0 < (K : ℝ) + 1 := by positivity
  have hKε : (K : ℝ) * ε < 1 := by
    change (K : ℝ) * ((K : ℝ) + 1)⁻¹ < 1
    rw [← div_eq_mul_inv, div_lt_iff₀ hden]
    linarith
  refine ⟨ε, inv_pos.mpr hden, (a.acHr Q x0 h0 hQ).mono ?_⟩
  rintro ⟨x, z⟩ ⟨hx, hz⟩
  refine ⟨hx, lt_of_le_of_lt ?_ hKε⟩
  exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le K.coe_nonneg
theorem acHt (a : F →ᴬ[ℝ] E)
    (Q : F → E →L[ℝ] F) (x0 : F)
    (h0 : Function.RightInverse a.contLinear (Q x0)) {C : Set F}
    (hC : Ql C) (hc : Convex ℝ C) (hQ : Ja ℝ 1 Q C) :
    ∃ ε : ℝ, 0 < ε ∧ InjOn (a.b3U Q x0)
      (C ×ˢ Metric.ball (0 : (Q x0).ker) ε) := by
  obtain ⟨K, hK⟩ := hQ.exists_lipschitzOnWith one_ne_zero hc hC
  exact a.acHs Q x0 h0 hK
end ContinuousAffineMap
end
section
open Set Filter
open scoped Topology ContDiff
namespace Geometry.aLx
variable {E : Type*} [Qd E] [Qs ℝ E]
  [FiniteDimensional ℝ E]
structure a9G (P : E → aLx E) (U : Set E) : Prop where
  gZV : Ja ℝ ∞ (fun x => (P x).subspace.starProjection) U
  eventually_eq : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, y - x ∈ (P x).subspace → P y = P x
theorem a9G.const (P : aLx E) (U : Set E) :
    a9G (fun _ => P) U :=
  ⟨contDiffOn_const, fun _ _ => Eventually.of_forall (fun _ _ => rfl)⟩
theorem a9G.mono {P : E → aLx E} {U V : Set E}
    (hP : a9G P U) (hVU : V ⊆ U) : a9G P V :=
  ⟨hP.gZV.mono hVU, fun x hx => hP.eventually_eq x (hVU hx)⟩
theorem a9G.continuousOn {P : E → aLx E} {U : Set E}
    (hP : a9G P U) : Qt P U := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact niC.mpr hP.gZV.continuousOn.domRestrict
theorem a9G.congr {P Q : E → aLx E} {U : Set E}
    (hP : a9G P U) (hU : IsOpen U) (hQP : EqOn Q P U) :
    a9G Q U := by
  refine ⟨hP.gZV.congr (fun x hx =>
    congrArg (fun R : aLx E => R.subspace.starProjection) (hQP hx)), ?_⟩
  intro x hx
  filter_upwards [hU.mem_nhds hx, hP.eventually_eq x hx] with y hy hconst hxy
  rw [hQP hy, hQP hx]
  apply hconst
  simpa only [hQP hx] using hxy
theorem a9G.union {P : E → aLx E} {U V : Set E}
    (hPU : a9G P U) (hPV : a9G P V)
    (hU : IsOpen U) (hV : IsOpen V) : a9G P (U ∪ V) := by
  refine ⟨hPU.gZV.union_of_isOpen hPV.gZV hU hV, ?_⟩
  rintro x (hx | hx)
  · exact hPU.eventually_eq x hx
  · exact hPV.eventually_eq x hx
theorem a9G.acH3 {F : Type*} [Qd F]
    [Qs ℝ F] [FiniteDimensional ℝ F]
    {Q : E → E →L[ℝ] F} {U : Set E} (hQ : Ja ℝ ∞ Q U)
    (hsurj : ∀ x ∈ U, Function.Surjective (Q x))
    (aSm : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, y - x ∈ (Q x).ker → Q y = Q x) :
    a9G (fun x => ⟨(Q x).ker⟩) U := by
  refine ⟨hQ.ker_starProjection hsurj, ?_⟩
  intro x hx
  filter_upwards [aSm x hx] with y hy hxy
  exact congrArg (fun R : E →L[ℝ] F => (⟨R.ker⟩ : aLx E)) (hy hxy)
end Geometry.aLx
end
section
open Set
open scoped NNReal
namespace ContinuousLinearMap
variable {E F : Type*} [Qd E] [Qs ℝ E]
  [FiniteDimensional ℝ E] [Qd F] [Qk ℝ F]
theorem acH2 (Q : E →L[ℝ] F)
    (J : F →L[ℝ] E) (hJ : Function.RightInverse J Q) {S : Set E}
    (adx : Q.ker.aHD S) :
    ∃ K : ℝ≥0, ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ K * ‖Q x - Q y‖ := by
  obtain ⟨c, hc, hb⟩ := adx
  let K : ℝ≥0 := ⟨‖J‖ / c, div_nonneg (norm_nonneg J) hc.le⟩
  refine ⟨K, fun x hx y hy => ?_⟩
  let v := x - y
  have hv : v - J (Q v) ∈ Q.ker := by
    change Q (v - J (Q v)) = 0
    rw [map_sub, hJ, sub_self]
  have hzero : Q.kerᗮ.starProjection (v - J (Q v)) = 0 :=
    Q.kerᗮ.starProjection_apply_eq_zero_iff.mpr (by simpa using hv)
  have r8 : Q.kerᗮ.starProjection v = Q.kerᗮ.starProjection (J (Q v)) :=
    sub_eq_zero.mp (by simpa only [map_sub] using hzero)
  have hbound : c * ‖v‖ ≤ ‖J‖ * ‖Q v‖ := by
    calc
      c * ‖v‖ ≤ ‖v - Q.ker.starProjection v‖ := hb x hx y hy
      _ = ‖Q.kerᗮ.starProjection v‖ := by rw [Q.ker.starProjection_orthogonal_val]
      _ = ‖Q.kerᗮ.starProjection (J (Q v))‖ := congrArg norm r8
      _ ≤ ‖J (Q v)‖ := Q.kerᗮ.norm_starProjection_apply_le _
      _ ≤ ‖J‖ * ‖Q v‖ := J.le_opNorm _
  change ‖v‖ ≤ (‖J‖ / c) * ‖Q x - Q y‖
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).mpr
  simpa only [v, map_sub, mul_comm c ‖x - y‖] using hbound
end ContinuousLinearMap
end
section
open Set
namespace Homeomorph
variable {E : Type*} [Qb E]
theorem acKb
    {s d b B T : Set E} (H : E ≃ₜ E) (A r : E → ℝ)
    {t : ℝ} (ht : 0 < t)
    (ju : ∀ x ∈ d, A (H x) = t * r x)
    (hrange : ∀ x ∈ d, r x ≤ 2)
    (hmax : ∀ x ∈ d, r x = 2 → x ∈ b)
    (jG : ∀ x ∈ d, 0 < r x → x ∈ closure (d ∩ {y | r y < r x}))
    (j4 : ∀ x ∈ d, r x < 2 → x ∈ closure (d ∩ {y | r x < r y}))
    {lower upper : E → ℝ}
    (D : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)} ≃ₜ T)
    (hDA : ∀ p, A (D p) = (p : E × ℝ).2)
    (hT : T ⊆ H '' (s ∪ d))
    (lW : ∀ x ∈ b, 0 < r x →
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)},
        (D p : E) = H x ∧ (p : E × ℝ).2 < upper (p : E × ℝ).1) :
    ∀ x ∈ H '' d, 0 < A x →
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y}) := by
  rintro _ ⟨x, hxd, rfl⟩ hxA
  have hrpos : 0 < r x := by
    have h := hxA
    rw [ju x hxd] at h
    exact (mul_pos_iff_of_pos_left ht).mp h
  refine ⟨?_, ?_⟩
  · apply H.continuous.continuousWithinAt.mem_closure (jG x hxd hrpos)
    intro y hy
    refine ⟨⟨y, Or.inr hy.1, rfl⟩, ?_⟩
    change A (H y) < A (H x)
    rw [ju y hy.1, ju x hxd]
    exact mul_lt_mul_of_pos_left hy.2 ht
  · by_cases hrlt : r x < 2
    · apply H.continuous.continuousWithinAt.mem_closure (j4 x hxd hrlt)
      intro y hy
      refine ⟨⟨y, Or.inr hy.1, rfl⟩, ?_⟩
      change A (H x) < A (H y)
      rw [ju x hxd, ju y hy.1]
      exact mul_lt_mul_of_pos_left hy.2 ht
    · have hreq : r x = 2 := le_antisymm (hrange x hxd) (le_of_not_gt hrlt)
      obtain ⟨p, hp, jw⟩ := lW x (hmax x hxd hreq) hrpos
      have h := closure_mono (inter_subset_inter_left _ hT)
        ((D.rJz A hDA p).2 jw)
      rwa [hp] at h
end Homeomorph
end
section
open Set
namespace Polygon
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] {n : ℕ}
theorem aWK (P : Polygon E n) (i : Fin n) : P i ∈ P.boundary ℝ := by
  apply mem_iUnion.mpr
  refine ⟨i, ?_⟩
  rw [edgeSet, affineSegment_eq_segment]
  exact left_mem_segment ℝ _ _
theorem acVi (P : Polygon E n)
    (hP : P.vH) (f : E →ᵃ[ℝ] F) (hf : InjOn f (P.boundary ℝ)) :
    (P.aUZ f).vH := by
  intro i j
  rw [P.i4K, P.i4K,
    P.kvx, P.kvx]
  rintro y ⟨⟨x, hxi, rfl⟩, z, hzj, hzx⟩
  have bcz : z = x := hf (mem_iUnion.mpr ⟨j, hzj⟩) (mem_iUnion.mpr ⟨i, hxi⟩) hzx
  subst z
  apply convexHull_mono (image_inter_subset f _ _)
  rw [← f.image_convexHull]
  exact ⟨x, hP i j ⟨hxi, hzj⟩, rfl⟩
theorem cLE (P : Polygon E n) (hP : P.vH)
    (hinj : Function.Injective P) (r : E →ᵃ[ℝ] F) (a : F →ᵃ[ℝ] E)
    (hleft : LeftInvOn a r (P.boundary ℝ)) :
    Function.Injective (P.aUZ r) ∧ (P.aUZ r).vH ∧
      a '' (P.aUZ r).boundary ℝ = P.boundary ℝ := by
  refine ⟨?_, P.acVi hP r hleft.injOn, ?_⟩
  · intro i j hij
    exact hinj (hleft.injOn (P.aWK i) (P.aWK j) hij)
  · rw [P.bYD, image_image]
    exact image_congr hleft |>.trans (image_id _)
end Polygon
end
