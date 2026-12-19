/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors.
Copyright 2026 The DifferentialGeometry contributors
Copyright 2026 Scott Armstrong and Julia Kempe -/
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Connected.Clopen
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Topology.Covering.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Geometry.Convex.Cone.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import PoincareCore.Part001
import PoincareCore.Part009
import PoincareCore.Part002
import PoincareCore.Part003
import PoincareCore.Part006
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => ContinuousOn
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => MeasurableSpace
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => InnerProductSpace
local notation:max "Qg" => EuclideanSpace
local notation:max "Qh" => ContDiff
local notation:max "Qi" => Continuous
local notation:max "Qj" => ContDiffOn
local notation:max "Qk" => CompleteSpace
local notation:max "Ql" => IsCompactOperator
local notation:max "Qm" => BorelSpace
local notation:max "Qn" => IsCompact
local notation:max "Qo" => HasCompactSupport
local notation:max "Qp" => IntervalIntegrable
local notation:max "Qq" => HasDerivAt
local notation:max "Qr" => HasDerivWithinAt
local notation:max "Qs" => LipschitzOnWith
local notation:max "Qt" => ContDiffAt
local notation:max "Qu" => HasFDerivAt
local notation:max "Qv" => BoundedContinuousFunction
local notation:max "Qw" => MeasurableSet
local notation:max "Qx" => ContDiffBump
local notation:max "Qy" => ProperSpace
local notation:max "Qz" => HilbertBasis
local notation:max "Ja" => ConcaveOn
local notation:max "Jb" => LipschitzWith
local notation:max "Jc" => DenseRange
local notation:max "Jd" => DifferentiableAt
local notation:max "Je" => AbsolutelyContinuousOnInterval
local notation:max "Jf" => IsSimplyConnected
local notation:max "Jg" => OpenPartialHomeomorph
local notation:max "Jh" => FundamentalGroup
local notation:max "Ji" => HomotopyGroup
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
open Set
open scoped unitInterval
namespace Homeomorph
variable {X Y : Type*} [Qc X] [Qc Y]
def gPr (f : X → Y) (g : Y → X) (s : Set X) (t : Set Y)
    (hf : Qb f s) (hg : Qb g t)
    (hfst : MapsTo f s t) (hgts : MapsTo g t s)
    (hgf : LeftInvOn g f s) (hfg : LeftInvOn f g t) : s ≃ₜ t where
  toFun x := ⟨f x, hfst x.2⟩
  invFun y := ⟨g y, hgts y.2⟩
  left_inv x := Subtype.ext (hgf x.2)
  right_inv y := Subtype.ext (hfg y.2)
  continuous_toFun := hf.domRestrict.subtype_mk _
  continuous_invFun := hg.domRestrict.subtype_mk _
noncomputable def bjn (e : X ≃ₜ Y) (b : X) :
    Jh X b ≃* Jh Y (e b) :=
  MulEquiv.ofBijective (FundamentalGroup.map (e : C(X, Y)) b) (by
    constructor
    · intro p q hpq
      induction p using Path.Homotopic.Quotient.ind with
      | mk p =>
        induction q using Path.Homotopic.Quotient.ind with
        | mk q =>
          have h := (Path.Homotopic.Quotient.eq.mp hpq).map (e.symm : C(Y, X))
          have h' := h.pathCast (e.symm_apply_apply b).symm (e.symm_apply_apply b).symm
          apply Path.Homotopic.Quotient.eq.mpr
          convert h' using 1 <;> apply Path.ext <;> funext t <;> exact (e.symm_apply_apply _).symm
    · intro q
      induction q using Path.Homotopic.Quotient.ind with
      | mk q =>
        let p := (q.map e.symm.continuous).cast
          (e.symm_apply_apply b).symm (e.symm_apply_apply b).symm
        refine ⟨Path.Homotopic.Quotient.mk p, ?_⟩
        change Path.Homotopic.Quotient.mk (p.map e.continuous) = Path.Homotopic.Quotient.mk q
        congr 1
        ext t
        exact e.apply_symm_apply (q t))
end Homeomorph
theorem gCz (X Y : Type*)
    [Qc X] [Qc Y]
    [SimplyConnectedSpace X] [ContractibleSpace Y] : SimplyConnectedSpace (X × Y) := by
  let e := (ContinuousMap.HomotopyEquiv.refl X).prodCongr (ContractibleSpace.hequiv Y Unit).some
  exact (e.trans (Homeomorph.prodUnique X Unit).toHomotopyEquiv).simplyConnectedSpace
namespace IsClopen
variable {X T : Type*} [Qc X] [Qc T]
theorem map_mem [PreconnectedSpace T] {U : Set X} (hU : IsClopen U)
    {f : T → X} (hf : Qi f) (t : T) (ht : f t ∈ U) (s : T) : f s ∈ U := by
  exact (isPreconnected_range hf).subset_isClopen hU ⟨f t, ⟨t, rfl⟩, ht⟩ ⟨s, rfl⟩
noncomputable def bjn {U : Set X} (hU : IsClopen U) (b : U) :
    Jh U b ≃* Jh X b.1 :=
  MulEquiv.ofBijective (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ b) (by
    constructor
    · intro p q hpq
      induction p using Path.Homotopic.Quotient.ind with
      | mk p =>
        induction q using Path.Homotopic.Quotient.ind with
        | mk q =>
          obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.mp hpq
          have hH : ∀ z, H z ∈ U :=
            hU.map_mem H.continuous (0, 0) (by simp)
          apply Path.Homotopic.Quotient.eq.mpr
          exact ⟨{
            toFun := fun z => ⟨H z, hH z⟩
            continuous_toFun := H.continuous.subtype_mk hH
            map_zero_left := fun t => Subtype.ext (H.map_zero_left t)
            map_one_left := fun t => Subtype.ext (H.map_one_left t)
            prop' := fun t s hs => Subtype.ext (H.prop' t s hs) }⟩
    · intro q
      induction q using Path.Homotopic.Quotient.ind with
      | mk q =>
        have hq : ∀ t, q t ∈ U := hU.map_mem q.continuous 0 (by simp)
        let p : Path b b := ⟨⟨fun t => ⟨q t, hq t⟩, q.continuous.subtype_mk hq⟩,
          Subtype.ext q.source, Subtype.ext q.target⟩
        exact ⟨Path.Homotopic.Quotient.mk p, rfl⟩)
end IsClopen
end
section
open Set
open scoped unitInterval
namespace ContinuousMap
variable {X : Type*} [Qc X]
def cNT (p : C(unitInterval, X)) (a b : unitInterval) : C(unitInterval, X) :=
  p.comp (Path.aeVI a b).toContinuousMap
@[simp] theorem afLl (p : C(unitInterval, X)) (a b t : unitInterval) :
    p.cNT a b t = p (Icc.convexComb a b t) := rfl
@[simp] theorem aeVW (p : C(unitInterval, X)) :
    p.cNT 0 1 = p := by
  ext t
  simp
@[simp] theorem afLm (p : C(unitInterval, X)) (a : unitInterval) :
    p.cNT a a = .const _ (p a) := by
  ext t
  simp
def bNJ (H : C(unitInterval × unitInterval, X)) (t : unitInterval) :
    C(unitInterval, X) := H.comp ⟨fun s => (s, t), by fun_prop⟩
def bNK (H : C(unitInterval × unitInterval, X)) (s : unitInterval) :
    C(unitInterval, X) := H.comp ⟨fun t => (s, t), by fun_prop⟩
@[simp] theorem afLn (H : C(unitInterval × unitInterval, X))
    (s t : unitInterval) : H.bNJ t s = H (s, t) := rfl
@[simp] theorem afLo (H : C(unitInterval × unitInterval, X))
    (s t : unitInterval) : H.bNK s t = H (s, t) := rfl
def g5L (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) : C(unitInterval × unitInterval, X) :=
  H.comp ⟨fun z => (Icc.convexComb a b z.1, Icc.convexComb c d z.2),
    ((Icc.continuous_convexComb a b).comp continuous_fst).prodMk
      ((Icc.continuous_convexComb c d).comp continuous_snd)⟩
@[simp] theorem afLp (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) (z : unitInterval × unitInterval) :
    H.g5L a b c d z =
      H (Icc.convexComb a b z.1, Icc.convexComb c d z.2) := rfl
@[simp] theorem afLq (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) :
    (H.g5L a b c d).bNJ 0 =
      (H.bNJ c).cNT a b := by
  ext t
  simp
@[simp] theorem afLr (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) :
    (H.g5L a b c d).bNJ 1 =
      (H.bNJ d).cNT a b := by
  ext t
  simp
@[simp] theorem afLs (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) :
    (H.g5L a b c d).bNK 0 =
      (H.bNK a).cNT c d := by
  ext t
  simp
@[simp] theorem afLt (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) :
    (H.g5L a b c d).bNK 1 =
      (H.bNK b).cNT c d := by
  ext t
  simp
end ContinuousMap
structure buB {X ι : Type*} [Qc X]
    (U : ι → Set X) (G : Type*) [Monoid G] where
  value : C(unitInterval, X) → G
  map_const : ∀ x, value (.const _ x) = 1
  square : ∀ (H : C(unitInterval × unitInterval, X)) (i : ι),
    (∀ z, H z ∈ U i) →
      value (H.bNJ 0) * value (H.bNK 1) =
        value (H.bNK 0) * value (H.bNJ 1)
namespace buB
variable {X ι G : Type*} [Qc X] {U : ι → Set X} [Monoid G]
private theorem aeVX {a b x y : unitInterval}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (t : unitInterval) :
    Icc.convexComb x y t ∈ Icc a b := by
  rcases le_total x y with h | h
  · exact ⟨hx.1.trans (Icc.le_convexComb h t), (Icc.convexComb_le h t).trans hy.2⟩
  · rw [← Icc.convexComb_symm y x]
    exact ⟨hy.1.trans (Icc.le_convexComb h _), (Icc.convexComb_le h _).trans hx.2⟩
theorem snj (L : buB U G) (p : C(unitInterval, X))
    {a b c : unitInterval} (hab : a ≤ b) (hbc : b ≤ c) (i : ι)
    (hp : MapsTo p (Icc a c) (U i)) :
    L.value (p.cNT a b) * L.value (p.cNT b c) =
      L.value (p.cNT a c) := by
  let H : C(unitInterval × unitInterval, X) :=
    p.comp ⟨fun z => Icc.convexComb (Icc.convexComb a b z.1)
      (Icc.convexComb a c z.1) z.2,
      Icc.continuous_convexComb_prod.comp
        (((Icc.continuous_convexComb a b).comp continuous_fst).prodMk
          (((Icc.continuous_convexComb a c).comp continuous_fst).prodMk continuous_snd))⟩
  have h := L.square H i (fun z => hp (aeVX
    ⟨Icc.le_convexComb hab z.1, (Icc.convexComb_le hab z.1).trans hbc⟩
    ⟨Icc.le_convexComb (hab.trans hbc) z.1, Icc.convexComb_le (hab.trans hbc) z.1⟩ z.2))
  have acR : H.bNJ 0 = p.cNT a b := by ext t; simp [H]
  have hright : H.bNK 1 = p.cNT b c := by ext t; simp [H]
  have hleft : H.bNK 0 = .const _ (p a) := by ext t; simp [H]
  have htop : H.bNJ 1 = p.cNT a c := by ext t; simp [H]
  simpa only [acR, hright, hleft, htop, L.map_const, one_mul] using h
end buB
end
section
open CategoryTheory
universe u
namespace Poincare.Topology
noncomputable section
def bN3 {S T : ShortComplex (ModuleCat.{u} Int)} (f : S ⟶ T)
    (z : LinearMap.ker S.g.hom) : LinearMap.ker T.g.hom :=
  ⟨f.τ₂ z.val, by
    have h := congrArg (fun k => k z.val) f.comm₂₃
    change T.g (f.τ₂ z.val) = f.τ₃ (S.g z.val) at h
    rw [show S.g z.val = 0 from z.property, map_zero] at h
    exact h⟩
theorem nK3 (S : ShortComplex (ModuleCat.{u} Int))
    (z : LinearMap.ker S.g.hom) :
    a8x S z = S.homologyπ (S.moduleCatCyclesIso.inv z) :=
  (congrArg (fun f => f z) S.moduleCatCyclesIso_inv_π).symm
theorem aeVy {S T : ShortComplex (ModuleCat.{u} Int)}
    (f : S ⟶ T) (z : LinearMap.ker S.g.hom) :
    ShortComplex.homologyMap f (a8x S z) =
      a8x T (bN3 f z) := by
  have hz : T.moduleCatCyclesIso.hom
      (ShortComplex.cyclesMap f (S.moduleCatCyclesIso.inv z)) =
      bN3 f z := by
    apply Subtype.ext
    have hi := congrArg (fun k => k (S.moduleCatCyclesIso.inv z))
      (ShortComplex.cyclesMap_i f)
    change T.iCycles (ShortComplex.cyclesMap f (S.moduleCatCyclesIso.inv z)) =
      f.τ₂ (S.iCycles (S.moduleCatCyclesIso.inv z)) at hi
    have hs := congrArg (fun k => k z) S.moduleCatCyclesIso_inv_iCycles
    have ht := congrArg (fun k => k (ShortComplex.cyclesMap f (S.moduleCatCyclesIso.inv z)))
      T.moduleCatCyclesIso_hom_i
    exact ht.trans (hi.trans (congrArg f.τ₂ hs))
  rw [nK3, nK3]
  have h := congrArg (fun k => k (S.moduleCatCyclesIso.inv z))
    (ShortComplex.homologyπ_naturality f)
  change ShortComplex.homologyMap f (S.homologyπ (S.moduleCatCyclesIso.inv z)) =
    T.homologyπ (ShortComplex.cyclesMap f (S.moduleCatCyclesIso.inv z)) at h
  rw [← hz]
  simpa only [Iso.hom_inv_id_apply] using h
end
end Poincare.Topology
end
section
open scoped Topology unitInterval
noncomputable section
namespace GenLoop
variable {N P X : Type*} [Qc X] (x : X)
  [DecidableEq N] [DecidableEq P]
theorem aePB (i : N)
    (f g : GenLoop N (GenLoop P X x) const) :
    genLoopGenLoopEquiv x (transAt i f g) =
      transAt (Sum.inl i) (genLoopGenLoopEquiv x f) (genLoopGenLoopEquiv x g) := by
  ext y
  have hl (s : I) : Function.update y (Sum.inl i) s ∘ Sum.inl =
      Function.update (y ∘ Sum.inl) i s := by
    funext j
    by_cases h : j = i <;> simp [h]
  have hr (s : I) : Function.update y (Sum.inl i) s ∘ Sum.inr = y ∘ Sum.inr := by
    funext j
    simp
  change (transAt i f g) (y ∘ Sum.inl) (y ∘ Sum.inr) = _
  simp only [transAt, coe_copy, Function.comp_apply]
  split_ifs
  · exact congrArg₂ (fun a b => f a b) (hl _).symm
      (hr (Set.projIcc 0 1 zero_le_one (2 * y (Sum.inl i)))).symm
  · exact congrArg₂ (fun a b => g a b) (hl _).symm
      (hr (Set.projIcc 0 1 zero_le_one (2 * y (Sum.inl i) - 1))).symm
theorem aePC (e : N ≃ P) (i : N) (f g : GenLoop N X x) :
    congr x e (transAt i f g) = transAt (e i) (congr x e f) (congr x e g) := by
  ext y
  have hu (s : I) : Function.update y (e i) s ∘ e =
      Function.update (y ∘ e) i s := by
    funext j
    simp [Function.update_apply, e.injective.eq_iff]
  change (transAt i f g) (y ∘ e) =
    (transAt (e i) (congr x e f) (congr x e g)) y
  simp only [transAt, coe_copy, Function.comp_apply]
  split_ifs
  · change f _ = f _
    exact congrArg f (hu _).symm
  · change g _ = g _
    exact congrArg g (hu _).symm
end GenLoop
namespace HomotopyGroup
variable {N P X : Type*} [Qc X] (x : X)
  [DecidableEq N] [DecidableEq P] [Nonempty N]
def nIU :
    Ji N (GenLoop P X x) GenLoop.const ≃*
      Ji (N ⊕ P) X x where
  toEquiv := kEq (GenLoop.genLoopGenLoopEquiv x)
  map_mul' a b := Quotient.inductionOn₂ a b fun f g => by
    let i : N := Classical.choice inferInstance
    exact (congrArg (kEq (GenLoop.genLoopGenLoopEquiv x))
      (HomotopyGroup.mul_spec (i := i) (p := f) (q := g))).trans
      ((congrArg (fun z => (⟦z⟧ : Ji (N ⊕ P) X x))
        (GenLoop.aePB x i g f)).trans
        (HomotopyGroup.mul_spec (i := Sum.inl i)).symm)
def reindex [Nonempty P] (e : N ≃ P) :
    Ji N X x ≃* Ji P X x where
  toEquiv := kEq (GenLoop.congr x e)
  map_mul' a b := Quotient.inductionOn₂ a b fun f g => by
    let i : N := Classical.choice inferInstance
    exact (congrArg (kEq (GenLoop.congr x e))
      (HomotopyGroup.mul_spec (i := i) (p := f) (q := g))).trans
      ((congrArg (fun z => (⟦z⟧ : Ji P X x))
        (GenLoop.aePC x e i g f)).trans
        (HomotopyGroup.mul_spec (i := e i)).symm)
omit [DecidableEq N] in
theorem aeOM
    (a b : Jh (GenLoop N X x) GenLoop.const) : a * b = b * a := by
  classical
  let : Nontrivial (Fin 1 ⊕ N) :=
    ⟨⟨Sum.inl 0, Sum.inr (Classical.choice inferInstance), Sum.inl_ne_inr⟩⟩
  let e := (pi1MulEquivFundamentalGroup
    (X := GenLoop N X x) (x := GenLoop.const)).symm.trans
      (nIU (N := Fin 1) (P := N) x)
  apply e.injective
  simpa only [map_mul] using mul_comm (e a) (e b)
end HomotopyGroup
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex Module
open scoped BigOperators
universe u v
namespace ChainComplex
variable {K : Type u} [CommRing K] {C : ChainComplex (ModuleCat.{v} K) ℕ}
def fBI (f : C ⟶ C) (N : ℕ) : K :=
  ∑ i ∈ Finset.range (N + 1), (-1 : K) ^ i * LinearMap.trace K (C.X i) (f.f i).hom
theorem aePG
    (f : C ⟶ C) (N : ℕ) (ι : ℕ → Type*) [∀ i, Finite (ι i)]
    (b : ∀ i, Basis (ι i) K (C.X i))
    (hdiag : ∀ i ≤ N, ∀ j, (b i).repr ((f.f i).hom (b i j)) j = 0) :
    fBI f N = 0 := by
  classical
  let iF (i : ℕ) : Fintype (ι i) := Fintype.ofFinite (ι i)
  apply Finset.sum_eq_zero
  intro i hi
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [LinearMap.trace_eq_matrix_trace K (b i)]
  have htrace : Matrix.trace (LinearMap.toMatrix (b i) (b i) (f.f i).hom) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact (LinearMap.toMatrix_apply (b i) (b i) (f.f i).hom j j).trans (hdiag i hiN j)
  rw [htrace, mul_zero]
end ChainComplex
end
end
section
noncomputable section
open scoped unitInterval
universe u v
namespace PoincareMT.Proofs.M59
variable {E : Type u} {X : Type v} [Qc E] [Qc X]
  (p : C(E, X)) (hp : IsCoveringMap p) (H : C(I × X, X))
  (hzero : ∀ x, H (0, x) = x) (x₀ : X) (hone : ∀ x, H (1, x) = x₀)
def g5d : C(E, p ⁻¹' {x₀}) :=
  nJh p hp H hzero {x₀} hone
def gj2 : C(I × (X × p ⁻¹' {x₀}), E) := by
  refine hp.liftHomotopy
    ⟨fun q => H (unitInterval.symm q.1, q.2.1),
      H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))⟩
    ⟨fun q => q.2.val, continuous_subtype_val.comp continuous_snd⟩ ?_
  intro q
  change H (unitInterval.symm 0, q.1) = p q.2.val
  rw [unitInterval.symm_zero, hone]
  exact q.2.property.symm
theorem skv (t : I) (q : X × p ⁻¹' {x₀}) :
    p (gj2 p hp H x₀ hone (t, q)) =
      H (unitInterval.symm t, q.1) :=
  congrFun (hp.liftHomotopy_lifts _ _ _) (t, q)
theorem aeQN (q : X × p ⁻¹' {x₀}) :
    gj2 p hp H x₀ hone (0, q) = q.2.val :=
  hp.liftHomotopy_zero _ _ _ q
def jcS : C(X × p ⁻¹' {x₀}, E) :=
  ⟨fun q => gj2 p hp H x₀ hone (1, q),
    (gj2 p hp H x₀ hone).continuous.comp
      (continuous_const.prodMk continuous_id)⟩
include hzero in
theorem nJp (q : X × p ⁻¹' {x₀}) :
    p (jcS p hp H x₀ hone q) = q.1 := by
  change p (gj2 p hp H x₀ hone (1, q)) = _
  rw [skv, unitInterval.symm_one, hzero]
theorem skw (q : X × p ⁻¹' {x₀}) :
    g5d p hp H hzero x₀ hone
      (jcS p hp H x₀ hone q) = q.2 := by
  apply Subtype.ext
  have h := hp.eq_of_comp_eq
    ((dwK p hp H hzero).continuous.comp
      (continuous_id.prodMk continuous_const))
    ((gj2 p hp H x₀ hone).continuous.comp
      (unitInterval.continuous_symm.prodMk continuous_const))
    (show (fun t => p (dwK p hp H hzero
        (t, jcS p hp H x₀ hone q))) =
      (fun t => p (gj2 p hp H x₀ hone
        (unitInterval.symm t, q))) from by
      funext t
      rw [jcO,
        nJp p hp H hzero x₀ hone q,
        skv, unitInterval.symm_symm])
    0 (by
      dsimp only [Function.comp_apply, id_eq]
      rw [kEt, unitInterval.symm_zero]
      rfl)
  have h₁ := congrFun h 1
  dsimp only [Function.comp_apply, id_eq] at h₁
  rw [unitInterval.symm_one, aeQN] at h₁
  exact h₁
theorem aeQO {e e' : E}
    (he : p e = p e')
    (hr : g5d p hp H hzero x₀ hone e =
      g5d p hp H hzero x₀ hone e') : e = e' := by
  have h := hp.eq_of_comp_eq
    ((dwK p hp H hzero).continuous.comp
      (continuous_id.prodMk continuous_const))
    ((dwK p hp H hzero).continuous.comp
      (continuous_id.prodMk continuous_const))
    (show (fun t => p (dwK p hp H hzero (t, e))) =
      (fun t => p (dwK p hp H hzero (t, e'))) from by
      funext t
      rw [jcO, jcO, he])
    1 (congrArg Subtype.val hr)
  simpa only [Function.comp_apply, id_eq, kEt] using congrFun h 0
def aePV : E ≃ₜ X × p ⁻¹' {x₀} where
  toFun e := (p e, g5d p hp H hzero x₀ hone e)
  invFun := jcS p hp H x₀ hone
  left_inv _e := aeQO p hp H hzero x₀ hone
    (nJp p hp H hzero x₀ hone _)
    (skw p hp H hzero x₀ hone _)
  right_inv q := Prod.ext (nJp p hp H hzero x₀ hone q)
    (skw p hp H hzero x₀ hone q)
  continuous_toFun := p.continuous.prodMk
    (g5d p hp H hzero x₀ hone).continuous
  continuous_invFun := (jcS p hp H x₀ hone).continuous
end PoincareMT.Proofs.M59
end
end
section
open scoped Topology unitInterval
namespace GenLoop
variable {N P S X : Type*} [Qc S] [LocallyCompactSpace S]
  [Qc X] {x : X}
def transpose (F : GenLoop N C(S, X) (ContinuousMap.const S x)) : C(S, GenLoop N X x) where
  toFun z := ⟨⟨fun v => F v z, (continuous_eval_const z).comp F.val.continuous⟩,
    fun v hv => congrArg (fun f : C(S, X) => f z) (GenLoop.boundary F v hv)⟩
  continuous_toFun := (ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Qi (fun v : S × (N → I) => F v.2 v.1)
    fun_prop)).subtype_mk _
def nI7 (F : C(S, GenLoop N X x)) : GenLoop N C(S, X) (ContinuousMap.const S x) :=
  ⟨⟨fun v => ⟨fun z => F z v, by fun_prop⟩,
      ContinuousMap.continuous_of_continuous_uncurry _ (by
        change Qi (fun v : (N → I) × S => F v.2 v.1)
        fun_prop)⟩,
    fun v hv => by ext z; exact GenLoop.boundary (F z) v hv⟩
theorem aePD (F : GenLoop N C(S, X) (ContinuousMap.const S x)) :
    nI7 (transpose F) = F := by ext v z; rfl
theorem sj6
    {F G : GenLoop N C(S, X) (ContinuousMap.const S x)} (h : Homotopic F G) :
    (transpose F).Homotopic (transpose G) := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun q => ⟨⟨fun v => H (q.1, v) q.2, by fun_prop⟩,
      fun v hv => (congrArg (fun f : C(S, X) => f q.2) (H.eq_fst q.1 hv)).trans
        (congrArg (fun f : C(S, X) => f q.2) (GenLoop.boundary F v hv))⟩
    continuous_toFun :=
      (ContinuousMap.continuous_of_continuous_uncurry _ (by
        change Qi (fun v : (I × S) × (N → I) => H (v.1.1, v.2) v.1.2)
        fun_prop)).subtype_mk _
    map_zero_left := by intro z; ext v; exact congrArg (fun f : C(S, X) => f z) (H.apply_zero v)
    map_one_left := by intro z; ext v; exact congrArg (fun f : C(S, X) => f z) (H.apply_one v) }⟩
omit [LocallyCompactSpace S] in
theorem aePE {F G : C(S, GenLoop N X x)} (h : F.Homotopic G) :
    Homotopic (nI7 F) (nI7 G) := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun q => ⟨fun z => H (q.1, z) q.2, by fun_prop⟩
    continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Qi (fun v : (I × (N → I)) × S => H (v.1.1, v.2) v.1.2)
      fun_prop)
    map_zero_left := by
      intro v; ext z
      exact congrArg (fun g : GenLoop N X x => g v) (H.apply_zero z)
    map_one_left := by
      intro v; ext z
      exact congrArg (fun g : GenLoop N X x => g v) (H.apply_one z)
    prop' := by
      intro t v hv
      ext z
      exact (GenLoop.boundary (H (t, z)) v hv).trans (GenLoop.boundary (F z) v hv).symm }⟩
theorem aeOR
    {F G : GenLoop N C(S, X) (ContinuousMap.const S x)} :
    Homotopic F G ↔ (transpose F).Homotopic (transpose G) := by
  refine ⟨sj6, fun h => ?_⟩
  simpa only [aePD] using aePE h
def fBT (F : GenLoop N (GenLoop P X x) const) : GenLoop P (GenLoop N X x) const :=
  (genLoopGenLoopEquiv x).symm (congr x (Equiv.sumComm N P) (genLoopGenLoopEquiv x F))
theorem sj7 (F : GenLoop N (GenLoop P X x) const) :
    fBT (fBT F) = F := by ext v w; rfl
theorem aePF : Qi (fBT (N := N) (P := P) (x := x)) :=
  (genLoopGenLoopEquiv x).symm.continuous.comp
    ((congr x (Equiv.sumComm N P)).continuous.comp (genLoopGenLoopEquiv x).continuous)
theorem aeON {F G : GenLoop N (GenLoop P X x) const} (h : Homotopic F G) :
    Homotopic (fBT F) (fBT G) := by
  obtain ⟨p⟩ := jcM.mp h
  exact jcM.mpr ⟨p.map aePF⟩
end GenLoop
end
section
open Set TopologicalSpace Function Bundle
open scoped Topology
universe u
class b8G (X : Type u) [Qc X] : Prop where
  e75 : ∀ (x : X) (U : Set X), x ∈ U → IsOpen U →
    ∃ V : Set X, IsOpen V ∧ Jf V ∧ x ∈ V ∧ V ⊆ U
namespace aBw
variable {X : Type u} [Qc X]
def sj0 (x₀ : X) : Set (Set (aBw x₀)) :=
  {S | ∃ (U : Set X) (a : aBw x₀),
    IsOpen U ∧ Jf U ∧ a.endpoint ∈ U ∧ S = sheet U a}
instance (x₀ : X) : Qc (aBw x₀) :=
  TopologicalSpace.generateFrom (sj0 x₀)
theorem nuj {x₀ : X} {U : Set X} (hU : IsOpen U)
    (hsc : Jf U) (a : aBw x₀) (ha : a.endpoint ∈ U) :
    IsOpen (sheet U a) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨U, a, hU, hsc, ha, rfl⟩
variable [b8G X]
theorem isTopologicalBasis (x₀ : X) : IsTopologicalBasis (sj0 x₀) where
  exists_subset_inter := by
    rintro _ ⟨U, a, hU, kEo, ha, rfl⟩ _ ⟨V, b, hV, nIZ, hb, rfl⟩ c hc
    obtain ⟨W, hW, hscW, hcW, e6z⟩ :=
      b8G.e75 c.endpoint (U ∩ V)
        ⟨g49 hc.1, g49 hc.2⟩ (hU.inter hV)
    refine ⟨sheet W c, ⟨W, c, hW, hscW, hcW, rfl⟩, gjY c hcW, ?_⟩
    intro d hd
    constructor
    · rw [← g5a hc.1]
      exact sj1 (e6z.trans inter_subset_left) c hd
    · rw [← g5a hc.2]
      exact sj1 (e6z.trans inter_subset_right) c hd
  sUnion_eq := by
    apply Set.eq_univ_of_forall
    intro a
    obtain ⟨U, hU, hsc, ha, _⟩ :=
      b8G.e75 a.endpoint univ
        (mem_univ _) isOpen_univ
    exact Set.mem_sUnion.mpr ⟨sheet U a, ⟨U, a, hU, hsc, ha, rfl⟩, gjY a ha⟩
  eq_generateFrom := rfl
theorem i7I (x₀ : X) : Qi (endpoint : aBw x₀ → X) := by
  apply continuous_def.mpr
  intro U hU
  apply (isTopologicalBasis x₀).isOpen_iff.mpr
  intro a ha
  obtain ⟨V, hV, hsc, hav, hVU⟩ :=
    b8G.e75 a.endpoint U ha hU
  exact ⟨sheet V a, ⟨V, a, hV, hsc, hav, rfl⟩, gjY a hav,
    fun _ hb => hVU (g49 hb)⟩
theorem kyE (x₀ : X) : IsOpenMap (endpoint : aBw x₀ → X) := by
  apply (isTopologicalBasis x₀).isOpenMap_iff.mpr
  rintro _ ⟨U, a, hU, hsc, ha, rfl⟩
  simpa only [aeOy hsc.isPathConnected a ha] using hU
omit [b8G X] in
theorem aeOz {x₀ x : X} {U : Set X} (hsc : Jf U)
    (hx : x ∈ U) : Pairwise (Disjoint on
      (fun a : Path.Homotopic.Quotient x₀ x => sheet U ⟨x, a⟩)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro c hca hcb
  have he : sheet U (⟨x, a⟩ : aBw x₀) = sheet U ⟨x, b⟩ :=
    (g5a hca).symm.trans (g5a hcb)
  have ha : (⟨x, a⟩ : aBw x₀) ∈ sheet U ⟨x, b⟩ :=
    he ▸ gjY ⟨x, a⟩ hx
  have h := sj2 hsc (⟨x, b⟩ : aBw x₀)
    ha (gjY _ hx) rfl
  exact hab (eq_of_heq (aBw.mk.inj h).2)
omit [b8G X] in
theorem aeOA {x₀ x : X} {U : Set X} (hsc : Jf U)
    (hx : x ∈ U) :
    endpoint ⁻¹' U ⊆ ⋃ a : Path.Homotopic.Quotient x₀ x, sheet U ⟨x, a⟩ := by
  intro b hb
  obtain ⟨p, hp⟩ := hsc.isPathConnected.joinedIn b.endpoint hb x hx
  let a : Path.Homotopic.Quotient x₀ x := b.cjV.trans (.mk p)
  have ha : (⟨x, a⟩ : aBw x₀) ∈ sheet U b := ⟨p, hp, rfl⟩
  exact mem_iUnion.mpr ⟨a, sj3 ha⟩
theorem kEb [PathConnectedSpace X] (x₀ : X) :
    IsCoveringMap (endpoint : aBw x₀ → X) := by
  classical
  intro x
  obtain ⟨U, hU, hsc, hx, _⟩ :=
    b8G.e75 x univ (mem_univ _) isOpen_univ
  let I := Path.Homotopic.Quotient x₀ x
  let : Qc I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  let : Nonempty I := ⟨.mk (PathConnectedSpace.somePath x₀ x)⟩
  let : Nonempty (X → aBw x₀) := ⟨fun _ => basepoint x₀⟩
  let T : Trivialization I (endpoint : aBw x₀ → X) :=
    hU.trivializationDiscrete (fun a : I => sheet U ⟨x, a⟩) U
      (fun a W hWU => by
        constructor
        · intro hW
          exact (hW.preimage (i7I x₀)).inter (nuj hU hsc _ hx)
        · intro hW
          have he : endpoint '' (endpoint ⁻¹' W ∩ sheet U (⟨x, a⟩ : aBw x₀)) = W := by
            apply Set.Subset.antisymm
            · rintro _ ⟨b, hb, rfl⟩
              exact hb.1
            · intro y hy
              obtain ⟨b, hb, hby⟩ := nI0 hsc.isPathConnected
                (⟨x, a⟩ : aBw x₀) hx (hWU hy)
              exact ⟨b, ⟨by change b.endpoint ∈ W; rwa [hby], hb⟩, hby⟩
          exact he ▸ kyE x₀ _ hW)
      (fun a => sj2 hsc ⟨x, a⟩)
      (fun a => nI0 hsc.isPathConnected ⟨x, a⟩ hx)
      (aeOz hsc hx) (aeOA hsc hx)
  exact (IsEvenlyCovered.of_trivialization (t := T) hx).to_isEvenlyCovered_preimage
end aBw
end
section
noncomputable section
open CategoryTheory Limits
open scoped Simplicial BigOperators
universe u
namespace Poincare.Topology
abbrev anC (n : Nat) := stdSimplex Real (Fin (n + 1))
def bN2 (n : Nat) (i : Fin (n + 2)) :
    C(anC n, anC (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩
variable {X Y : Type u} [Qc X] [Qc Y]
def ako {n : Nat} (s : C(anC n, X)) :
    akY.{u} ⟶ (zY X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)
def aCU (X : Type u) [Qc X] (n : Nat) :
    (zY X).X n ≃ₗ[Int]
      (C(anC n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan akY n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))
theorem b7J {n : Nat}
    (s : C(anC n, X)) (a : ULift.{u} Int) :
    aCU X n (ako s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan akY n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan akY n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (ako s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (ako s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]
theorem dLM {n : Nat}
    (s : C(anC (n + 1), X)) :
    ako s ≫ (zY X).d (n + 1) n =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        ako (s.comp (bN2 n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change S.ιChainComplex (E'.symm s) ≫ (S.chainComplex akY).d (n + 1) n =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (bN2 n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := akY) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (bN2 n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl
theorem ekU {n : Nat}
    (s : C(anC n, X)) (f : C(X, Y)) :
    ako s ≫
      (aju.map (TopCat.ofHom f)).f n =
        ako (f.comp s) := by
  change (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ≫
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) akY).f n =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl
theorem cd0 (A : Set X) (n : Nat)
    (c : (zY X).X n) :
    c ∈ LinearMap.range ((ahU A).f n).hom ↔
      ∀ s ∈ (aCU X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(anC n, A) → C(anC n, X) := fun s => v.comp s
  let i := (ahU A).f n
  let EA := aCU A n
  let EX := aCU X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(anC n, X) => k z) h
  have hgen (s : C(anC n, A)) :
      ako s ≫ i = ako (f s) :=
    ekU s v
  have jU : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = ako s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (b7J s a).symm
    have hg : i (ako s a) = ako (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, b7J, Finsupp.mapDomain_single]
  have happ (a : (zY A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun jU (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have bFy (s : C(anC n, X)) :
      s ∈ Set.range f ↔ Set.range s ⊆ A := by
    constructor
    · rintro ⟨t, rfl⟩ y ⟨z, rfl⟩
      exact (t z).property
    · intro hs
      refine ⟨⟨fun z => ⟨s z, hs ⟨z, rfl⟩⟩, s.continuous.subtype_mk _⟩, ?_⟩
      ext z
      rfl
  have hrange : c ∈ LinearMap.range i.hom ↔ EX c ∈ Set.range (Finsupp.mapDomain f) := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨EA a, (happ a).symm⟩
    · rintro ⟨a, ha⟩
      refine ⟨EA.symm a, EX.injective ?_⟩
      rw [happ, EA.apply_symm_apply, ha]
  change c ∈ LinearMap.range i.hom ↔ ∀ s ∈ (EX c).support, Set.range s ⊆ A
  rw [hrange, Finsupp.mem_range_mapDomain_iff f hf]
  constructor
  · intro h s hs
    apply (bFy s).mp
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hs) (h s hn)
  · intro h s hs
    by_contra hn
    exact hs ((bFy s).mpr (h s (Finsupp.mem_support_iff.mpr hn)))
theorem cFP (n : Nat)
    (c : (zY X).X n) :
    c = ∑ s ∈ (aCU X n c).support,
      ako s (aCU X n c s) := by
  apply (aCU X n).injective
  simp only [map_sum]
  calc
    aCU X n c =
        ∑ s ∈ (aCU X n c).support,
          Finsupp.single s (aCU X n c s) :=
      (Finsupp.sum_single (aCU X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (b7J s _).symm
end Poincare.Topology
end
end
section
noncomputable section
open scoped BigOperators
universe u v
namespace Poincare.Topology
def a2r {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    bKG V k →ₗ[Int] bKG V k :=
  Nat.rec (motive := fun k => bKG V k →ₗ[Int] bKG V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (bZq k (b k v)
          (S (aRF V k (Finsupp.single v 1)))))) k
def bRH {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    bKG V k →ₗ[Int] bKG V (k + 1) :=
  Nat.rec (motive := fun k =>
      bKG V k →ₗ[Int] bKG V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (bZq (k + 1) (b k v)
          (Finsupp.single v 1 -
            a2r b (k + 1) (Finsupp.single v 1) -
            T (aRF V k (Finsupp.single v 1)))))) k
variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)
theorem slv :
    a2r b 0 = LinearMap.id := rfl
theorem gj8 (k : Nat)
    (v : Fin (k + 1) → V) :
    a2r b (k + 1) (Finsupp.single v 1) =
      bZq k (b k v)
        (a2r b k
          (aRF V k (Finsupp.single v 1))) := by
  simp [a2r, Finsupp.lsum_single, LinearMap.smulRight_apply]
theorem nJU : bRH b 0 = 0 := rfl
theorem jc5 (k : Nat)
    (v : Fin (k + 1) → V) :
    bRH b (k + 1) (Finsupp.single v 1) =
      bZq (k + 1) (b k v)
        (Finsupp.single v 1 -
          a2r b (k + 1) (Finsupp.single v 1) -
          bRH b k
            (aRF V k (Finsupp.single v 1))) := by
  simp [bRH, Finsupp.lsum_single, LinearMap.smulRight_apply]
theorem slw
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    a2r b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change a2r b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [gj8, slv]
  change bZq 0 (b 0 v)
    (aRF V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [emj, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, fB0, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : Int))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl
theorem aeSI
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    bRH b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change bRH b 1 (Finsupp.single v 1) = 0
  rw [jc5, slw b hb,
    nJU]
  simp
theorem nJV (k : Nat)
    (c : bKG V (k + 1)) :
    aRF V k (a2r b (k + 1) c) =
      a2r b k (aRF V k c) := by
  induction k with
  | zero =>
      have h : (aRF V 0).comp (a2r b 1) =
          (a2r b 0).comp (aRF V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change aRF V 0
          (a2r b 1 (Finsupp.single v 1)) =
            a2r b 0
              (aRF V 0 (Finsupp.single v 1))
        rw [gj8, sll]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (aRF V (k + 1)).comp
          (a2r b (k + 2)) =
          (a2r b (k + 1)).comp
            (aRF V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change aRF V (k + 1)
          (a2r b (k + 2) (Finsupp.single v 1)) =
            a2r b (k + 1)
              (aRF V (k + 1) (Finsupp.single v 1))
        rw [gj8, g5m,
          ih, slm, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
theorem aeSJ (k : Nat)
    (c : bKG V (k + 1)) :
    aRF V (k + 1) (bRH b (k + 1) c) +
      bRH b k (aRF V k c) =
        c - a2r b (k + 1) c := by
  induction k with
  | zero =>
      have h : (aRF V 1).comp (bRH b 1) +
          (bRH b 0).comp (aRF V 0) =
          LinearMap.id - a2r b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change aRF V 1
            (bRH b 1 (Finsupp.single v 1)) +
          bRH b 0 (aRF V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - a2r b 1 (Finsupp.single v 1)
        rw [jc5, nJU]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : aRF V 0
            (Finsupp.single v 1 - a2r b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, nJV, slv]
          exact sub_self _
        rw [g5m, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (aRF V (k + 2)).comp
          (bRH b (k + 2)) +
          (bRH b (k + 1)).comp (aRF V (k + 1)) =
          LinearMap.id - a2r b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change aRF V (k + 2)
            (bRH b (k + 2) (Finsupp.single v 1)) +
          bRH b (k + 1)
            (aRF V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - a2r b (k + 2) (Finsupp.single v 1)
        have ht := ih (aRF V (k + 1) (Finsupp.single v 1))
        rw [slm, map_zero, add_zero] at ht
        have hz : aRF V (k + 1)
            (Finsupp.single v 1 - a2r b (k + 2) (Finsupp.single v 1) -
              bRH b (k + 1)
                (aRF V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, nJV, ht, sub_self]
        rw [jc5, g5m,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c
theorem nJW {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : bKG V k) :
    bHt k f (a2r b k c) =
      a2r bW k (bHt k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (bHt (k + 1) f).comp (a2r b (k + 1)) =
          (a2r bW (k + 1)).comp (bHt (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change bHt (k + 1) f
            (a2r b (k + 1) (Finsupp.single v 1)) =
          a2r bW (k + 1)
            (bHt (k + 1) f (Finsupp.single v 1))
        rw [gj8, slo, ih,
          sln, emk,
          gj8, hb]
      exact LinearMap.congr_fun h c
theorem aeSK {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : bKG V k) :
    bHt (k + 1) f (bRH b k c) =
      bRH bW k (bHt k f c) := by
  induction k with
  | zero => simp only [nJU, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (bHt (k + 2) f).comp (bRH b (k + 1)) =
          (bRH bW (k + 1)).comp (bHt (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change bHt (k + 2) f
            (bRH b (k + 1) (Finsupp.single v 1)) =
          bRH bW (k + 1)
            (bHt (k + 1) f (Finsupp.single v 1))
        rw [jc5, slo,
          (bHt (k + 1) f).map_sub,
          (bHt (k + 1) f).map_sub,
          emk, nJW b bW f hb,
          ih, sln, emk,
          jc5, hb]
      exact LinearMap.congr_fun h c
theorem aeSy (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : bKG V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (a2r b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have q7 (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (aRF V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [emj] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • bZq k (b k v)
        (a2r b k
          (aRF V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have slx := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (a2r b k
          (aRF V k (Finsupp.single v 1)))).support at slx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support slx)
      have htA : Set.range t ⊆ A :=
        ih _ (q7 v (hc v hvc)) t ht
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hA k v (hc v hvc)
      · exact htA ⟨i, rfl⟩
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory
universe u
namespace Poincare.Topology
theorem aeTo
    {CI2 CP2 CU2 CI3 CP3 : ModuleCat.{u} Int}
    {HI1 HP1 HU1 HI0 HP0 : ModuleCat.{u} Int}
    (d2h : CI2 ⟶ CP2) (dwN : CP2 ⟶ CU2) (dwO : CU2 ⟶ CI3)
    (cFS : CI3 ⟶ CP3)
    (e8e : HI1 ⟶ HP1) (d2k : HP1 ⟶ HU1) (dLQ : HU1 ⟶ HI0)
    (djm : HI0 ⟶ HP0)
    (d2I : CI2 ⟶ HI1) (cXR : CP2 ⟶ HP1) (cNR : CU2 ⟶ HU1)
    (d3I : CI3 ⟶ HI0) (b8I : CP3 ⟶ HP0)
    (hC0 : ∀ a : CI2, dwN (d2h a) = 0)
    (hH1 : ∀ y : HU1, djm (dLQ y) = 0)
    (nKp : ∀ a : CI2, cXR (d2h a) = e8e (d2I a))
    (kEV : ∀ v : CP2, cNR (dwN v) = d2k (cXR v))
    (kEW : ∀ x : CU2, dLQ (cNR x) = -d3I (dwO x))
    (jdm : ∀ z : CI3, b8I (cFS z) = djm (d3I z))
    (jdn : ∀ x : CU2, dwO x = 0 → ∃ y, dwN y = x)
    (nKq : ∀ z : CI3, cFS z = 0 → ∃ x, dwO x = z)
    (nKr : ∀ y : HU1, dLQ y = 0 → ∃ w, d2k w = y)
    (jdo : ∀ w : HP1, d2k w = 0 → ∃ z, e8e z = w)
    (e8d : Function.Surjective d2I)
    (aeTp : Function.Surjective cXR)
    (aeTq : Function.Injective cXR)
    (jdb : Function.Surjective d3I)
    (aeTr : Function.Injective d3I)
    (nKs : Function.Injective b8I) :
    IsIso cNR := by
  have hsurj : Function.Surjective cNR := by
    intro y
    obtain ⟨z, hz⟩ := jdb (-dLQ y)
    have hz0 : cFS z = 0 := by
      apply nKs
      rw [jdm z, hz, map_neg, hH1, map_zero]
      simp
    obtain ⟨x, hx⟩ := nKq z hz0
    have niB : dLQ (y - cNR x) = 0 := by
      rw [map_sub, kEW x, hx, hz, sub_eq_add_neg]
      simp
    obtain ⟨w, hw⟩ := nKr (y - cNR x) niB
    obtain ⟨v, hv⟩ := aeTp w
    have aBr : cNR (dwN v) = d2k w := by
      rw [kEV v, hv]
    refine ⟨dwN v + x, ?_⟩
    rw [map_add, aBr, hw]
    abel
  have hinj : Function.Injective cNR := by
    intro x y hxy
    apply sub_eq_zero.mp
    have hx0 : cNR (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hc0 : dwO (x - y) = 0 := by
      apply aeTr
      have hs'' : 0 = -d3I (dwO (x - y)) := by simpa [hx0] using kEW (x - y)
      have hzero : d3I (dwO (x - y)) = 0 := neg_eq_zero.mp hs''.symm
      simpa using hzero
    obtain ⟨v, hv⟩ := jdn (x - y) hc0
    have hp0 : d2k (cXR v) = 0 := by
      rw [← kEV v, hv, hx0]
    obtain ⟨z, hz⟩ := jdo (cXR v) hp0
    obtain ⟨a, ha⟩ := e8d z
    have hpa : cXR (d2h a) = cXR v := by
      rw [nKp a, ha, hz]
    have hva : d2h a = v := aeTq hpa
    have hzero : x - y = 0 := by
      calc
        x - y = dwN v := hv.symm
        _ = dwN (d2h a) := by rw [hva]
        _ = 0 := hC0 a
    exact hzero
  exact (ConcreteCategory.isIso_iff_bijective cNR).mpr ⟨hinj, hsurj⟩
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits
universe u
namespace Poincare.Topology
theorem aeTf
    {CI3 CP3 CU3 CI4 : ModuleCat.{u} Int}
    {HI0 HP0 HU0 : ModuleCat.{u} Int}
    (cFS : CI3 ⟶ CP3) (e8f : CP3 ⟶ CU3) (kET : CU3 ⟶ CI4)
    (djm : HI0 ⟶ HP0) (fB6 : HP0 ⟶ HU0)
    (d3I : CI3 ⟶ HI0) (b8I : CP3 ⟶ HP0) (fB5 : CU3 ⟶ HU0)
    (hC0 : ∀ a : CI3, e8f (cFS a) = 0)
    (jdm : ∀ a : CI3, b8I (cFS a) = djm (d3I a))
    (smu : ∀ v : CP3, fB5 (e8f v) = fB6 (b8I v))
    (jdn : ∀ x : CU3, kET x = 0 → ∃ y, e8f y = x)
    (jdo : ∀ w : HP0, fB6 w = 0 → ∃ z, djm z = w)
    (aeT3 : Function.Surjective d3I)
    (aeT4 : Function.Surjective b8I)
    (nKs : Function.Injective b8I)
    (aeT5 : Function.Surjective fB6)
    (hC4 : IsZero CI4) :
    IsIso fB5 := by
  have hsurj : Function.Surjective fB5 := by
    intro y
    obtain ⟨v, hv⟩ := aeT5 y
    obtain ⟨c, hc⟩ := aeT4 v
    exact ⟨e8f c, (smu c).trans
      ((congrArg fB6 hc).trans hv)⟩
  have hinj : Function.Injective fB5 := by
    intro x y hxy
    apply sub_eq_zero.mp
    have hx0 : fB5 (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hc0 : kET (x - y) = 0 :=
      (ModuleCat.isZero_iff_subsingleton.mp hC4).elim _ _
    obtain ⟨v, hv⟩ := jdn (x - y) hc0
    have hp0 : fB6 (b8I v) = 0 := by
      rw [← smu v, hv, hx0]
    obtain ⟨z, hz⟩ := jdo (b8I v) hp0
    obtain ⟨a, ha⟩ := aeT3 z
    have hpa : b8I (cFS a) = b8I v := by
      rw [jdm a, ha, hz]
    have hva : cFS a = v := nKs hpa
    calc
      x - y = e8f v := hv.symm
      _ = e8f (cFS a) := by rw [hva]
      _ = 0 := hC0 a
  exact (ConcreteCategory.isIso_iff_bijective fB5).mpr ⟨hinj, hsurj⟩
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits
universe u
namespace Poincare.Topology
theorem aeUc
    {CUI CUV CU1 CV1 CU2 CV2 : ModuleCat.{u} Int}
    {HU HV HUI HUV HU2 HV2 : ModuleCat.{u} Int}
    (g5B : CUV ⟶ CUI) (g5C : CUI ⟶ (CU2 ⊞ CV2))
    (kE3 : (CU1 ⊞ CV1) ⟶ CUV)
    (aOs : HUV ⟶ HUI) (car : HUI ⟶ (HU ⊞ HV))
    (cti : (HU2 ⊞ HV2) ⟶ HUV)
    (d1U : CU1 ⟶ HU2) (d1V : CV1 ⟶ HV2)
    (d2U : CU2 ⟶ HU) (d2V : CV2 ⟶ HV)
    (d2I : CUI ⟶ HUI) (g5D : CUV ⟶ HUV)
    (hδd : g5D ≫ aOs = g5B ≫ d2I)
    (hdd : d2I ≫ car = g5C ≫ biprod.map d2U d2V)
    (hds : kE3 ≫ g5D = biprod.map d1U d1V ≫ cti)
    (aeUd : aOs ≫ car = 0)
    (nKD : ∀ z : CUI, g5C z = 0 → ∃ x : CUV, g5B x = z)
    (nKE : ∀ y : HUV, aOs y = 0 → ∃ w, cti.hom w = y)
    (nKF : Function.Injective (biprod.map d2U d2V))
    (e8d : Function.Surjective d2I)
    (hDU : Function.Surjective d1U) (hDV : Function.Surjective d1V) :
    Function.Surjective g5D := by
  let : Epi d1U := (ModuleCat.epi_iff_surjective d1U).mpr hDU
  let : Epi d1V := (ModuleCat.epi_iff_surjective d1V).mpr hDV
  exact aeUe kE3 g5B g5C cti aOs car
    (biprod.map d1U d1V) g5D d2I (biprod.map d2U d2V)
    hds hδd.symm hdd.symm aeUd nKD nKE
    ((ModuleCat.epi_iff_surjective _).mp inferInstance) e8d nKF
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory
open scoped ContinuousMap
universe u
namespace Poincare.Topology
def cjH
    {X Y : Type u} [Qc X] [Qc Y]
    (h : X ≃ₕ Y) (n : Nat) : ayQ X n ≅ ayQ Y n where
  hom := HomologicalComplex.homologyMap
    (aju.map (TopCat.ofHom h.toFun)) n
  inv := HomologicalComplex.homologyMap
    (aju.map (TopCat.ofHom h.invFun)) n
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy (TopCat.ofHom h.toFun ≫ TopCat.ofHom h.invFun)
        (𝟙 (TopCat.of X)) := Classical.choice h.left_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor akY n
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy (TopCat.ofHom h.invFun ≫ TopCat.ofHom h.toFun)
        (𝟙 (TopCat.of Y)) := Classical.choice h.right_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor akY n
end Poincare.Topology
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
universe w v u
namespace Poincare.Topology
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
theorem ghU (R : C) {X Y : SSet.{w}}
    {f g : X ⟶ Y} (H : SimplicialObject.Homotopy f g)
    {n : ℕ} (s : X _⦋n⦌) :
    X.ιChainComplex s ≫ (H.sSetChainComplexMap R).hom n (n + 1) =
      -∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • Y.ιChainComplex (H.h i s) := by
  change X.ιChainComplex s ≫ SimplicialObject.Homotopy.ToChainHomotopy.hom
    (H.whiskerRight (sigmaConst.obj R)) n (n + 1) = _
  rw [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq]
  simp only [Preadditive.comp_neg, Preadditive.comp_sum, Preadditive.comp_zsmul]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  change Sigma.ι (fun _ : X _⦋n⦌ => R) s ≫ (sigmaConst.obj R).map (H.h i) = _
  simp [sigmaConst, Sigma.map', SSet.ιChainComplex]
theorem fAu (R : C) {X Y : SSet.{w}}
    {f g p q : X ⟶ Y} (H : SimplicialObject.Homotopy f g)
    (K : SimplicialObject.Homotopy p q) {n : ℕ} (s : X _⦋n + 1⦌)
    (n8 : ∀ (i : Fin (n + 2)) (j : Fin (n + 1)),
      H.h j (X.δ i s) = K.h j (X.δ i s)) :
    (X.ιChainComplex s ≫ (H.sSetChainComplexMap R).hom (n + 1) (n + 2) -
      X.ιChainComplex s ≫ (K.sSetChainComplexMap R).hom (n + 1) (n + 2)) ≫
        (Y.chainComplex R).d (n + 2) (n + 1) =
      (Y.ιChainComplex (f.app _ s) - Y.ιChainComplex (g.app _ s)) -
        (Y.ιChainComplex (p.app _ s) - Y.ιChainComplex (q.app _ s)) := by
  have kH :
      X.ιChainComplex s ≫ (X.chainComplex R).d (n + 1) n ≫
          (H.sSetChainComplexMap R).hom n (n + 1) =
        X.ιChainComplex s ≫ (X.chainComplex R).d (n + 1) n ≫
          (K.sSetChainComplexMap R).hom n (n + 1) := by
    simp only [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp,
      Preadditive.zsmul_comp, ghU, n8]
  have hH := congrArg (fun a => X.ιChainComplex s ≫ a)
    ((H.sSetChainComplexMap R).comm (n + 1))
  have hK := congrArg (fun a => X.ιChainComplex s ≫ a)
    ((K.sSetChainComplexMap R).comm (n + 1))
  rw [dNext_eq (i' := n) _ (by simp), prevD_eq (j' := n + 2) _ (by simp)] at hH hK
  simp only [Preadditive.comp_add, SSet.ι_chainComplexMap_f] at hH hK
  simp only [Preadditive.sub_comp, Category.assoc, hH, hK, kH]
  abel
theorem fAv {X Y : TopCat.{w}}
    {f g p q : X ⟶ Y} (H : TopCat.Homotopy f g) (K : TopCat.Homotopy p q)
    {n : ℕ} (s : (TopCat.toSSet.obj X) _⦋n⦌)
    (hagree : ∀ (t : unitInterval) (z : stdSimplex ℝ (Fin (n + 1))),
      H (t, X.toSSetObjEquiv _ s z) = K (t, X.toSSetObjEquiv _ s z))
    (i : Fin (n + 1)) :
    H.toSSet.toSimplicialObjectHomotopy.h i s =
      K.toSSet.toSimplicialObjectHomotopy.h i s := by
  let bUX : (TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj TopCat.I) _⦋n + 1⦌ :=
    ⟨(TopCat.toSSet.obj X).σ i s,
      SSet.stdSimplex.toSSetObjI.app _ (SSet.stdSimplex.objMk₁ i.succ.castSucc)⟩
  let fB2 := (Functor.LaxMonoidal.μ TopCat.toSSet X TopCat.I).app _ bUX
  have aAx : (TopCat.toSSet.map (fst X TopCat.I)).app _ fB2 =
      (TopCat.toSSet.obj X).σ i s :=
    congrArg (fun k => k.app _ bUX)
      (Functor.Monoidal.μ_fst (F := TopCat.toSSet) X TopCat.I)
  change (TopCat.toSSet.map H.h).app _ fB2 =
    (TopCat.toSSet.map K.h).app _ fB2
  refine (Y.toSSetObjEquiv _).injective (ContinuousMap.ext (fun z => ?_))
  have oD := congrArg (fun c => X.toSSetObjEquiv _ c z) aAx
  change ((X ⊗ TopCat.I).toSSetObjEquiv _ fB2 z).1 =
    X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).σ i s) z at oD
  rw [TopCat.toSSetObjEquiv_σ_apply] at oD
  change H (TopCat.I.homeomorph ((X ⊗ TopCat.I).toSSetObjEquiv _ fB2 z).2,
      ((X ⊗ TopCat.I).toSSetObjEquiv _ fB2 z).1) =
    K (TopCat.I.homeomorph ((X ⊗ TopCat.I).toSSetObjEquiv _ fB2 z).2,
      ((X ⊗ TopCat.I).toSSetObjEquiv _ fB2 z).1)
  rw [oD]
  exact hagree _ _
theorem g47 (R : C) {X Y : TopCat.{w}}
    {f g : X ⟶ Y} (H : TopCat.Homotopy f g) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n + 1⦌) (y : Y)
    (n8 : ∀ (i : Fin (n + 2)) (t : unitInterval)
      (z : stdSimplex ℝ (Fin (n + 1))),
      H (t, X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i s) z) = y) :
    ∃ b : R ⟶ ((TopCat.toSSet.obj Y).chainComplex R).X (n + 2),
      (TopCat.toSSet.obj Y).ιChainComplex ((TopCat.toSSet.map f).app _ s) -
        (TopCat.toSSet.obj Y).ιChainComplex ((TopCat.toSSet.map g).app _ s) =
          b ≫ ((TopCat.toSSet.obj Y).chainComplex R).d (n + 2) (n + 1) := by
  let K : TopCat.Homotopy (TopCat.const (X := X) y) (TopCat.const (X := X) y) :=
    TopCat.Homotopy.refl _
  have aiE (i : Fin (n + 2)) (j : Fin (n + 1)) :
      H.toSSet.toSimplicialObjectHomotopy.h j ((TopCat.toSSet.obj X).δ i s) =
        K.toSSet.toSimplicialObjectHomotopy.h j ((TopCat.toSSet.obj X).δ i s) := by
    apply fAv
    intro time z
    exact n8 i time z
  refine ⟨(TopCat.toSSet.obj X).ιChainComplex s ≫
      (H.toSSet.toSimplicialObjectHomotopy.sSetChainComplexMap R).hom (n + 1) (n + 2) -
    (TopCat.toSSet.obj X).ιChainComplex s ≫
      (K.toSSet.toSimplicialObjectHomotopy.sSetChainComplexMap R).hom (n + 1) (n + 2), ?_⟩
  simpa only [sub_self, sub_zero] using
    (fAu R H.toSSet.toSimplicialObjectHomotopy
      K.toSSet.toSimplicialObjectHomotopy s aiE).symm
end Poincare.Topology
end
section
open Set MeasureTheory ContinuousLinearMap
open scoped Convolution ContDiff NNReal
namespace Poincare
private noncomputable def eF4 (δ : ℝ) (hδ : 0 < δ) : Qx (0 : ℝ) :=
  ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
noncomputable def bsJ (δ : ℝ) (hδ : 0 < δ) : ℝ → ℝ :=
  (eF4 δ hδ).normed volume ⋆[lsmul ℝ ℝ, volume] (fun t : ℝ => |t|)
private theorem kBH : Jb 1 (fun t : ℝ => |t|) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y
theorem gqg (δ : ℝ) (hδ : 0 < δ) :
    Qh ℝ ∞ (bsJ δ hδ) :=
  (eF4 δ hδ).hasCompactSupport_normed.contDiff_convolution_left _
    (eF4 δ hδ).contDiff_normed kBH.continuous.locallyIntegrable
theorem ad5M (δ : ℝ) (hδ : 0 < δ) :
    Jb 1 (bsJ δ hδ) :=
  f1Q volume kBH (eF4 δ hδ)
private theorem sae (φ : Qx (0 : ℝ)) :
    ∫ t : ℝ, φ.normed volume t * t = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ => φ.normed volume t * t) volume
  simp only [φ.normed_neg, mul_neg, integral_neg] at h
  linarith
private theorem saf (φ : Qx (0 : ℝ)) :
    Integrable (fun t : ℝ => φ.normed volume t * t) :=
  ((φ.contDiff_normed (n := 0)).continuous.mul continuous_id).integrable_of_hasCompactSupport
    φ.hasCompactSupport_normed.mul_right
private theorem ad5N (φ : Qx (0 : ℝ)) (x : ℝ) :
    Integrable (fun t : ℝ => φ.normed volume t * |x - t|) := by
  exact φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
    (lsmul ℝ ℝ) (φ.contDiff_normed (n := 0)).continuous.locallyIntegrable
    kBH.continuous x
theorem saa (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    bsJ δ hδ (-x) = bsJ δ hδ x := by
  let φ := eF4 δ hδ
  change (∫ t : ℝ, φ.normed volume t * |-x - t|) =
    ∫ t : ℝ, φ.normed volume t * |x - t|
  rw [← integral_neg_eq_self (fun t : ℝ => φ.normed volume t * |-x - t|) volume]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    dsimp only
    rw [φ.normed_neg]
    congr 1
    rw [show -x - -t = -(x - t) by ring, abs_neg]
theorem ad5E (δ : ℝ) (hδ : 0 < δ) {x : ℝ}
    (hx : δ ≤ |x|) : bsJ δ hδ x = |x| := by
  have hpos (x : ℝ) (hx : δ ≤ x) : bsJ δ hδ x = x := by
    let φ := eF4 δ hδ
    change (∫ t : ℝ, φ.normed volume t * |x - t|) = x
    have heq : (fun t : ℝ => φ.normed volume t * |x - t|) =
        fun t : ℝ => φ.normed volume t * x - φ.normed volume t * t := by
      funext t
      by_cases ht : φ.normed volume t = 0
      · simp [ht]
      · have ht' : |t| < δ := by
          have hmem : t ∈ Function.support (φ.normed volume) := ht
          rw [φ.support_normed_eq] at hmem
          simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, φ, eF4] using hmem
        rw [abs_of_nonneg (by linarith [le_abs_self t])]
        ring
    rw [heq, integral_sub (φ.integrable_normed.mul_const _) (saf φ),
      integral_mul_const, φ.integral_normed, sae, one_mul, sub_zero]
  rcases le_total 0 x with hx0 | hx0
  · simpa only [abs_of_nonneg hx0] using hpos x (by simpa [abs_of_nonneg hx0] using hx)
  · rw [← saa δ hδ x, hpos (-x) (by simpa [abs_of_nonpos hx0] using hx),
      abs_of_nonpos hx0]
theorem ad5C (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    |x| ≤ bsJ δ hδ x := by
  let φ := eF4 δ hδ
  have heq : (∫ t : ℝ, φ.normed volume t * (x - t)) = x := by
    simp_rw [mul_sub]
    rw [integral_sub (φ.integrable_normed.mul_const _) (saf φ),
      integral_mul_const, φ.integral_normed, sae, one_mul, sub_zero]
  calc
    |x| = |∫ t : ℝ, φ.normed volume t * (x - t)| := congrArg abs heq.symm
    _ ≤
        ∫ t : ℝ, |φ.normed volume t * (x - t)| := abs_integral_le_integral_abs
    _ = bsJ δ hδ x := by
      simp only [abs_mul, abs_of_nonneg (φ.nonneg_normed _)]
      rfl
theorem ad5D (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    bsJ δ hδ x ≤ |x| + δ := by
  have h := kBG volume kBH
    (eF4 δ hδ) x
  change abs (bsJ δ hδ x - abs x) ≤ (1 : ℝ) * δ at h
  linarith [le_abs_self (bsJ δ hδ x - |x|)]
theorem ad5O (δ : ℝ) (hδ : 0 < δ) :
    ConvexOn ℝ univ (bsJ δ hδ) := by
  let φ := eF4 δ hδ
  change ConvexOn ℝ univ (fun x => ∫ t : ℝ, φ.normed volume t * |x - t|)
  apply integral_convexOn_of_integrand_ae convex_univ
  · apply Filter.Eventually.of_forall
    intro t
    have hc : ConvexOn ℝ (univ : Set ℝ) (fun x => |x - t|) := by
      simpa only [Real.norm_eq_abs, preimage_univ, Function.comp_def, sub_eq_add_neg] using
        (convexOn_norm (E := ℝ) convex_univ).translate_left (-t)
    simpa only [smul_eq_mul] using hc.smul (φ.nonneg_normed t)
  · exact fun x _ => ad5N φ x
theorem n9I (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    |deriv (bsJ δ hδ) x| ≤ 1 := by
  simpa only [Real.norm_eq_abs, NNReal.coe_one] using
    norm_deriv_le_of_lipschitz (x₀ := x) (ad5M δ hδ)
theorem tpJ (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    0 ≤ deriv (deriv (bsJ δ hδ)) x := by
  have hm := (ad5O δ hδ).monotoneOn_deriv
    (fun x _ => (gqg δ hδ).differentiable (by simp) x)
  exact (show Monotone (deriv (bsJ δ hδ)) from fun x y hxy =>
    hm (mem_univ x) (mem_univ y) hxy).deriv_nonneg
end Poincare
end
section
open Set ContinuousLinearMap MeasureTheory
open scoped Convolution NNReal ContDiff
namespace Poincare
variable {E : Type*} [Qa E] [Qf ℝ E]
theorem ad5y {f : E → ℝ} {C : ℝ} {s T : Set E}
    (hf : Ja ℝ T (fun x => f x - C * ‖x‖ ^ 2 / 2))
    (hs : Convex ℝ s) (t : E) (hsub : ∀ x ∈ s, x - t ∈ T) :
    Ja ℝ s (fun x => f (x - t) - C * ‖x‖ ^ 2 / 2) := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hf.2 (hsub x hx) (hsub y hy) ha hb hab
  have ht : a • (x - t) + b • (y - t) = (a • x + b • y) - t := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [ht] at h
  simp only [norm_sub_sq_real, inner_add_left, real_inner_smul_left,
    smul_eq_mul] at h ⊢
  have hb' : b = 1 - a := by linarith
  rw [hb'] at h ⊢
  nlinarith [h]
variable [FiniteDimensional ℝ E] [Qd E] [Qm E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
theorem r98
    {f : E → ℝ} {C : ℝ} {s T : Set E} (hs : Convex ℝ s)
    (hf : Qi f)
    (aUd : Ja ℝ T (fun x => f x - C * ‖x‖ ^ 2 / 2))
    (φ : Qx (0 : E))
    (hsub : ∀ t ∈ Metric.ball (0 : E) φ.rOut, ∀ x ∈ s, x - t ∈ T) :
    Ja ℝ s
      (fun x => (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x - C * ‖x‖ ^ 2 / 2) := by
  have hi : ConvolutionExists (φ.normed μ) f (lsmul ℝ ℝ) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) (φ.contDiff_normed (n := 0)).continuous.locallyIntegrable hf
  simp only [ConvolutionExists, ConvolutionExistsAt, lsmul_apply, smul_eq_mul] at hi
  have hc : Ja ℝ s
      (fun x => ∫ t, φ.normed μ t * (f (x - t) - C * ‖x‖ ^ 2 / 2) ∂μ) := by
    apply integral_concaveOn_of_integrand_ae hs
    · exact Filter.Eventually.of_forall fun t => by
        by_cases ht : t ∈ Metric.ball (0 : E) φ.rOut
        · simpa only [smul_eq_mul] using
            (ad5y aUd hs t (hsub t ht)).smul
              (φ.nonneg_normed t)
        · have hz : φ.normed μ t = 0 := by
            by_contra hn
            apply ht
            rw [← φ.support_normed_eq (μ := μ)]
            exact hn
          simpa only [hz, zero_mul] using concaveOn_const (0 : ℝ) hs
    · intro x _
      simp_rw [mul_sub]
      exact (hi x).sub (φ.integrable_normed.mul_const _)
  convert hc using 1
  ext x
  simp only [convolution_def, lsmul_apply, smul_eq_mul, mul_sub]
  rw [integral_sub (hi x) (φ.integrable_normed.mul_const _),
    integral_mul_const, φ.integral_normed, one_mul]
end Poincare
namespace Poincare
theorem ad5z
    {E : Type*} [Qa E] [Qf ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {K : ℝ≥0} {C : ℝ}
    (hf : Jb K f) {x₀ : E} {r R : ℝ} (hrR : r < R)
    (aUd : Ja ℝ (Metric.ball x₀ R) (fun x => f x - C * ‖x‖ ^ 2 / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E → ℝ, Qh ℝ ∞ u ∧ Jb K u ∧
      (∀ x, dist (u x) (f x) ≤ ε) ∧
      ∀ x ∈ Metric.ball x₀ r, ∀ v : E,
        fderiv ℝ (fderiv ℝ u) x v v ≤ C * ‖v‖ ^ 2 := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let ρ : ℝ := min (R - r) (ε / (K + 1))
  have hρ : 0 < ρ := lt_min (sub_pos.mpr hrR) (div_pos hε (by positivity))
  let φ : Qx (0 : E) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let u := φ.normed μ ⋆[lsmul ℝ ℝ, μ] f
  have hu : Qh ℝ ∞ u := φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed hf.continuous.locallyIntegrable
  refine ⟨u, hu, f1Q μ hf φ, ?_, ?_⟩
  · intro x
    apply (kBG μ hf φ x).trans
    change (K : ℝ) * ρ ≤ ε
    have cQ : ρ ≤ ε / (K + 1) := min_le_right _ _
    have hbound := (le_div_iff₀ (show 0 < (K : ℝ) + 1 by positivity)).mp cQ
    nlinarith [K.coe_nonneg]
  · have hc : Ja ℝ (Metric.ball x₀ r) (fun x => u x - C * ‖x‖ ^ 2 / 2) := by
      apply r98 μ (convex_ball x₀ r)
        hf.continuous aUd φ
      intro t ht x hx
      have ht' : ‖t‖ < ρ := by simpa only [Metric.mem_ball, dist_zero_right] using ht
      have hx' : ‖x - x₀‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
      have cQ : ρ ≤ R - r := min_le_left _ _
      rw [Metric.mem_ball, dist_eq_norm]
      have heq : x - t - x₀ = (x - x₀) - t := by abel
      rw [heq]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    intro x hx v
    exact Analysis.r99
      Metric.isOpen_ball hu.contDiffOn hc hx v
theorem n9M
    {E : Type*} [Qa E] [Qf ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {K : ℝ≥0} {C : ℝ}
    {x₀ : E} {r R : ℝ} (hrR : r < R)
    (hf : Qs K f (Metric.ball x₀ R))
    (aUd : Ja ℝ (Metric.ball x₀ R) (fun x => f x - C * ‖x‖ ^ 2 / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E → ℝ, Qh ℝ ∞ u ∧ Jb K u ∧
      (∀ x ∈ Metric.ball x₀ R, dist (u x) (f x) ≤ ε) ∧
      ∀ x ∈ Metric.ball x₀ r, ∀ v : E,
        fderiv ℝ (fderiv ℝ u) x v v ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨F, hF, heq⟩ := hf.extend_real
  have hc : Ja ℝ (Metric.ball x₀ R)
      (fun x => F x - C * ‖x‖ ^ 2 / 2) :=
    aUd.congr (fun x hx => congrArg (fun z => z - C * ‖x‖ ^ 2 / 2) (heq hx))
  obtain ⟨u, hu, hLu, zL, aze⟩ :=
    ad5z hF hrR hc hε
  exact ⟨u, hu, hLu, fun x hx => by simpa only [heq hx] using zL x, aze⟩
end Poincare
end
section
noncomputable section
open Set Metric
open scoped ContDiff
namespace Poincare.Analysis
theorem zGo
    {E F : Type*} [Qa E] [Qe Real E]
    [FiniteDimensional Real E] [Qa F] [Qe Real F]
    {K U : Set E} (hK : Qn K) (hU : IsOpen U) (hKU : K ⊆ U)
    (f : E -> F) (hf : Qj Real ∞ f U) :
    ∃ g : E -> F, Qh Real ∞ g ∧ Qo g ∧ EqOn g f K := by
  obtain ⟨G, V, hG, _, hKV, _, heq⟩ :=
    do3 hK hU hKU f hf
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 0 (0 : E)
  let χ : Qx (0 : E) := ⟨r, r + 1, hr, lt_add_one r⟩
  refine ⟨fun x => χ x • G x, χ.contDiff.smul hG, χ.hasCompactSupport.smul_right, ?_⟩
  intro x hx
  change χ x • G x = f x
  rw [χ.one_of_mem_closedBall (ball_subset_closedBall (hKr hx)), one_smul, heq (hKV hx)]
end Poincare.Analysis
end
end
section
open Set Metric Filter
open scoped ContDiff Topology
namespace Poincare.Analysis
variable {E : Type*} [Qa E] [Qe ℝ E]
theorem adOw {f : ℝ → E} {U : Set ℝ}
    (hU : IsOpen U) (hf : Qj ℝ ∞ f U) {a b : ℝ}
    (hab : a ≤ b) (hI : Icc a b ⊆ U) :
    ∃ (g : ℝ → E) (l r : ℝ), Qh ℝ ∞ g ∧
      l < a ∧ b < r ∧ Ioo l r ⊆ U ∧ EqOn g f (Ioo l r) := by
  obtain ⟨l₀, l', hl, hleft⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hU.mem_nhds (hI (left_mem_Icc.mpr hab)))
  obtain ⟨r', r₀, hr, hright⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hU.mem_nhds (hI (right_mem_Icc.mpr hab)))
  have aMf : Ioo l₀ r₀ ⊆ U := by
    intro x hx
    by_cases hxa : x < a
    · exact hleft ⟨hx.1, hxa.trans hl.2⟩
    by_cases hbx : b < x
    · exact hright ⟨hr.1.trans hbx, hx.2⟩
    exact hI ⟨le_of_not_gt hxa, le_of_not_gt hbx⟩
  let η := min (a - l₀) (r₀ - b) / 4
  have hη : 0 < η := div_pos (lt_min (sub_pos.mpr hl.1) (sub_pos.mpr hr.2)) (by norm_num)
  have hηl : 4 * η ≤ a - l₀ := by dsimp [η]; linarith [min_le_left (a - l₀) (r₀ - b)]
  have hηr : 4 * η ≤ r₀ - b := by dsimp [η]; linarith [min_le_right (a - l₀) (r₀ - b)]
  let c := (a + b) / 2
  let χ : Qx c := {
    rIn := (b - a) / 2 + η
    rOut := (b - a) / 2 + 2 * η
    rIn_pos := by linarith
    rIn_lt_rOut := by linarith }
  have hsupport : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    intro x hx
    have hd : |x - c| ≤ (b - a) / 2 + 2 * η := by
      simpa only [mem_closedBall, Real.dist_eq] using hx
    obtain ⟨hxl, hxr⟩ := abs_le.mp hd
    apply aMf
    dsimp [c] at hxl hxr
    constructor <;> linarith
  refine ⟨fun x => χ x • f x, a - η, b + η, ?_, by linarith, by linarith, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact χ.contDiffAt.smul ((hf x hx).contDiffAt (hU.mem_nhds hx))
    · have hn : x ∉ tsupport χ := fun hx' => hx (hsupport hx')
      apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
      simp [hy]
  · intro x hx
    apply aMf
    constructor <;> linarith [hx.1, hx.2]
  · intro x hx
    dsimp only
    rw [χ.one_of_mem_closedBall, one_smul]
    rw [mem_closedBall, Real.dist_eq]
    change |x - c| ≤ (b - a) / 2 + η
    rw [abs_le]
    dsimp [c]
    constructor <;> linarith [hx.1, hx.2]
end Poincare.Analysis
end
section
noncomputable section
open Set Metric
namespace Poincare.Analysis.Calculus.Morse
theorem zVi
    {A B : Set Real} (hA : A.Finite) (hB : IsClosed B) (c : Real) (hc : c ∉ B) :
    ∃ R : Real, 0 < R ∧ (∀ k ∈ A, k ≠ c -> R < |k - c|) ∧
      ∀ k ∈ B, R < |k - c| := by
  have hclosed : IsClosed ((A \ {c}) ∪ B) := hA.sdiff.isClosed.union hB
  have hout : c ∈ ((A \ {c}) ∪ B)ᶜ := by simp [hc]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl c hout
  have acH (k : Real) (hk : k ∈ (A \ {c}) ∪ B) : ε / 2 < |k - c| := by
    have hd : ε ≤ dist k c := by
      by_contra! hlt
      exact (hball hlt) hk
    rw [Real.dist_eq] at hd
    linarith
  exact ⟨ε / 2, by positivity, fun k hk hkc => acH k (Or.inl ⟨hk, hkc⟩),
    fun k hk => acH k (Or.inr hk)⟩
end Poincare.Analysis.Calculus.Morse
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus.Morse
universe u
variable {E V : Type u} [Qa E] [Qe ℝ E]
  [Qa V] [Qe ℝ V] [Qk V]
def dLH (f : E → V) (x : E) : E →L[ℝ] E →L[ℝ] V :=
  ∫ t in (0 : ℝ)..1, (1 - t) • fderiv ℝ (fderiv ℝ f) (t • x)
omit [Qk V] in
theorem aeLP [FiniteDimensional ℝ E]
    {f : E → V} (hf : Qh ℝ ∞ f) :
    Qh ℝ ∞ (dLH f) := by
  have : IsBoundedSMul ℝ (E →L[ℝ] E →L[ℝ] V) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] V)
  unfold dLH
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hH : Qh ℝ ∞ (fderiv ℝ (fderiv ℝ f)) :=
    hD.fderiv_right (by simp)
  apply Poincare.Analysis.gna
    (F := fun q : E × ℝ => (1 - q.2) • fderiv ℝ (fderiv ℝ f) (q.2 • q.1))
  exact (contDiff_const.sub contDiff_snd).smul
    (hH.comp (contDiff_snd.smul contDiff_fst))
@[simp]
theorem aeLO (f : E → V) :
    dLH f 0 = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) 0 := by
  simp only [dLH, smul_zero]
  rw [intervalIntegral.integral_smul_const (fun t : ℝ => 1 - t)
    (fderiv ℝ (fderiv ℝ f) 0)]
  congr 1
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => t)
    intervalIntegrable_const
    (continuous_id.intervalIntegrable 0 1)]
  norm_num
omit [Qk V] in
theorem nIG {f : E → V} (hf : Qh ℝ ∞ f) (x v w : E) :
    dLH f x v w =
      ∫ t in (0 : ℝ)..1, (1 - t) • fderiv ℝ (fderiv ℝ f) (t • x) v w := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hH : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := hD.fderiv_right (by simp)
  have hc : Qi
      (fun t : ℝ => (1 - t) • fderiv ℝ (fderiv ℝ f) (t • x)) :=
    (continuous_const.sub continuous_id).smul
      (hH.continuous.comp (continuous_id.smul continuous_const))
  rw [dLH,
    ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 1),
    ContinuousLinearMap.intervalIntegral_apply
      ((hc.clm_apply continuous_const).intervalIntegrable 0 1)]
  rfl
omit [Qk V] in
theorem sjg {f : E → V}
    (hf : Qh ℝ ∞ f) (x v w : E) :
    dLH f x v w = dLH f x w v := by
  rw [nIG hf, nIG hf]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [(hf.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)).eq v w]
theorem aeLV {f : E → V}
    (hf : Qh ℝ ∞ f) (x : E) :
    f x - f 0 = fderiv ℝ f 0 x + dLH f x x x := by
  have hDf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hHf : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := hDf.fderiv_right (by simp)
  let D : ℝ → V := fun t => fderiv ℝ f (t • x) x
  let H : ℝ → V := fun t => fderiv ℝ (fderiv ℝ f) (t • x) x x
  have hD (t : ℝ) : Qq D (H t) t := by
    have hd := ((hDf.differentiable (by simp))
      (t • x)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)
    simpa [D, H] using hd.clm_apply (hasDerivAt_const t x)
  have hd (t : ℝ) : Qq
      (fun s => f (s • x) + (1 - s) • D s) ((1 - t) • H t) t := by
    have hdf := ((hf.differentiable (by simp))
      (t • x)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)
    convert hdf.add (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).smul (hD t))
      using 1
    · rfl
    · simp [D]
  have hc : Qi (fun t : ℝ => (1 - t) • H t) := by
    exact (continuous_const.sub continuous_id).smul
      (((hHf.continuous.comp (continuous_id.smul continuous_const)).clm_apply
        continuous_const).clm_apply continuous_const)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable 0 1)
  have hB : dLH f x x x = ∫ t in (0 : ℝ)..1, (1 - t) • H t :=
    nIG hf x x x
  rw [hB, heq]
  simp [D]
  abel
theorem aeLQ {f : E → V}
    (hf : Qh ℝ ∞ f) (aqb : fderiv ℝ f 0 = 0) (x : E) :
    f x = f 0 + dLH f x x x := by
  have h := aeLV hf x
  rw [aqb, zero_apply, zero_add] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
section RealValued
end RealValued
end Poincare.Analysis.Calculus.Morse
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped ContDiff Topology Interval
namespace Poincare.Analysis
variable {E : Type} [Qa E] [Qe ℝ E] [FiniteDimensional ℝ E]
def dMT (α : E → E →L[ℝ] ℝ) (a x : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, α (a + t • (x - a)) (x - a)
theorem aeK5 {α : E → E →L[ℝ] ℝ}
    (hα : Qh ℝ ∞ α) (a : E) : Qh ℝ ∞ (dMT α a) := by
  unfold dMT
  apply gna
    (F := fun p : E × ℝ => α (a + p.2 • (p.1 - a)) (p.1 - a))
  exact (hα.comp (contDiff_const.add
    (contDiff_snd.smul (contDiff_fst.sub contDiff_const)))).clm_apply
      (contDiff_fst.sub contDiff_const)
theorem jhP {α : E → E →L[ℝ] ℝ}
    (hα : Qh ℝ ∞ α) (a x : E)
    (hclosed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : E,
      fderiv ℝ α (a + t • (x - a)) u v =
        fderiv ℝ α (a + t • (x - a)) v u) :
    Qu (dMT α a) (α x) x := by
  let F : E × ℝ → ℝ := fun p => α (a + p.2 • (p.1 - a)) (p.1 - a)
  have hF : Qh ℝ ∞ F :=
    (hα.comp (contDiff_const.add
      (contDiff_snd.smul (contDiff_fst.sub contDiff_const)))).clm_apply
        (contDiff_fst.sub contDiff_const)
  let L : ℝ → E →L[ℝ] ℝ := fun t =>
    α (a + t • (x - a)) + t • (fderiv ℝ α (a + t • (x - a))).flip (x - a)
  have hL : Qi L := by
    have hd : Qi (fderiv ℝ α) :=
      (hα.fderiv_right (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).continuous
    have aCw : Qi (fun A : E →L[ℝ] E →L[ℝ] ℝ => A.flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous
    exact (hα.continuous.comp (continuous_const.add
      (continuous_id.smul continuous_const))).add
      (continuous_id.smul ((aCw.comp (hd.comp (continuous_const.add
        (continuous_id.smul continuous_const)))).clm_apply continuous_const))
  have hpartial (t : ℝ) :
      (fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) = L t := by
    have hinner : Qu (fun y : E => a + t • (y - a))
        (t • ContinuousLinearMap.id ℝ E) x := by
      simpa using (((hasFDerivAt_id x).sub_const a).const_smul t).const_add a
    have hv := (((hα.differentiable (by simp)) _).hasFDerivAt.comp x hinner).clm_apply
      ((hasFDerivAt_id x).sub_const a)
    have hp : Qu (fun y : E => F (y, t))
        ((fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
      have hDF : Qu F (fderiv ℝ F (x, t)) (x, t) :=
        ((hF.differentiable (by simp)) (x, t)).hasFDerivAt
      exact hDF.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
    have he := hp.unique hv
    rw [he]
    ext v
    simp [L]
  have hd := g9j hF 0 1 x
  change Qu (dMT α a)
    (∫ t in (0 : ℝ)..1, (fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x at hd
  simp_rw [hpartial] at hd
  convert hd using 1
  ext v
  rw [ContinuousLinearMap.intervalIntegral_apply (hL.intervalIntegrable 0 1)]
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Qq (fun s : ℝ => s * α (a + s • (x - a)) v) (L t v) t := by
    have hi : Qq (fun s : ℝ => a + s • (x - a)) (x - a) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - a)).const_add a
    have hαt := (((hα.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hi).clm_apply
      (hasDerivAt_const t v)
    convert! (hasDerivAt_id t).mul hαt using 1
    simp only [L, add_apply, smul_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul, one_mul, map_zero, add_zero, id_eq,
      Function.comp_apply]
    rw [hclosed t ht v (x - a)]
  have aJ9 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hderiv t (by simpa using ht))
    ((hL.clm_apply continuous_const).intervalIntegrable 0 1)
  simpa using aJ9.symm
theorem sU1 {α : E → E →L[ℝ] ℝ}
    {U : Set E} (hU : IsOpen U) (hα : Qj ℝ ∞ α U)
    (hclosed : ∀ x ∈ U, ∀ u v : E, fderiv ℝ α x u v = fderiv ℝ α x v u)
    {a : E} (ha : a ∈ U) (c : ℝ) :
    ∃ (r : ℝ) (f : E → ℝ), 0 < r ∧ Metric.ball a r ⊆ U ∧
      Qh ℝ ∞ f ∧ f a = c ∧
      ∀ x ∈ Metric.ball a r, Qu f (α x) x := by
  obtain ⟨β, V, hβ, hV, haV, hVU, heq⟩ :=
    do3 isCompact_singleton hU
      (singleton_subset_iff.mpr ha) α hα
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp
    (hV.mem_nhds (haV (mem_singleton a)))
  have hsymm (x : E) (hx : x ∈ Metric.ball a r) (u v : E) :
      fderiv ℝ β x u v = fderiv ℝ β x v u := by
    rw [(heq.eventuallyEq_of_mem (hV.mem_nhds (hrV hx))).fderiv_eq]
    exact hclosed x (hVU (hrV hx)) u v
  refine ⟨r, fun x => dMT β a x + c, hr, hrV.trans hVU,
    (aeK5 hβ a).add contDiff_const, ?_, ?_⟩
  · simp [dMT]
  · intro x hx
    have hderiv := jhP hβ a x (fun t ht u v =>
      hsymm (a + t • (x - a))
        ((convex_ball a r).add_smul_sub_mem (Metric.mem_ball_self hr) hx ht) u v)
    simpa [heq (hrV hx)] using hderiv.add_const c
end Poincare.Analysis
end
end
section
set_option autoImplicit true
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis
theorem aeL9
    {E : Type*} [Qa E] [Qe ℝ E]
    [FiniteDimensional ℝ E] {V s : Set E} {f : E → ℝ} {n : ℕ}
    (hV : IsOpen V) (hf : Qj ℝ ∞ f V) (hs : s ⊆ V)
    (hdim : Module.finrank ℝ E ≤ n)
    (hflat : ∀ x ∈ s, ∀ k, 1 ≤ k → k ≤ n → iteratedFDeriv ℝ k f x = 0) :
    volume (f '' s) = 0 := by
  let r : NNReal := ⟨(n + 1 : ℕ), by positivity⟩
  have hr : 0 < r := by
    change (0 : ℝ) < ((n + 1 : ℕ) : ℝ)
    positivity
  have aru : ∀ x ∈ s, ∃ C : NNReal, ∃ t ∈ nhdsWithin x s,
      HolderOnWith C r f t := by
    intro x hx
    let C : ℝ := ‖iteratedFDeriv ℝ (n + 1) f x‖ + 1
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hD : ContinuousAt (iteratedFDeriv ℝ (n + 1) f) x :=
      ((hf x (hs hx)).contDiffAt (hV.mem_nhds (hs hx))).continuousAt_iteratedFDeriv
        (by exact_mod_cast (le_top : (n + 1 : ℕ∞) ≤ ⊤))
    have hbound : ∀ᶠ y in 𝓝 x, ‖iteratedFDeriv ℝ (n + 1) f y‖ < C :=
      hD.norm.eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (hV.mem_nhds (hs hx)) hbound)
    refine ⟨⟨C / (Nat.factorial n : ℝ), by positivity⟩,
      Metric.ball x ε ∩ s, ?_, ?_⟩
    · exact inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε))
        self_mem_nhdsWithin
    · apply aeL8 (convex_ball x ε) hC inter_subset_left
      · intro z hz
        exact ((hf z (hball hz).1).contDiffAt
          (hV.mem_nhds (hball hz).1)).of_le
            (by exact_mod_cast (le_top : (n + 1 : ℕ∞) ≤ ⊤))
      · intro z hz k hk hkn
        exact hflat z hz.2 k hk hkn
      · intro z hz
        exact (hball hz).2.le
  have hsource : dimH s ≤ (Module.finrank ℝ E : ENNReal) := by
    rw [← Real.dimH_univ_eq_finrank E]
    exact dimH_mono (subset_univ s)
  have hquot : (Module.finrank ℝ E : ENNReal) / r < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    change (Module.finrank ℝ E : ENNReal) < (n + 1 : ℕ)
    exact_mod_cast Nat.lt_succ_of_le hdim
  have himage : dimH (f '' s) < 1 :=
    ((dimH_image_le_of_locally_holder_on hr aru).trans
      (ENNReal.div_le_div_right hsource r)).trans_lt hquot
  have aeMa :
      Measure.hausdorffMeasure (Module.finrank ℝ ℝ : ℝ) (f '' s) = 0 := by
    simpa using hausdorffMeasure_of_dimH_lt himage
  rw [Measure.isAddLeftInvariant_eq_smul volume
    (Measure.hausdorffMeasure (Module.finrank ℝ ℝ : ℝ))]
  rw [Measure.smul_apply, aeMa]
  simp
end Poincare.Analysis
end
section
set_option autoImplicit true
open Set Function
open scoped ContDiff
namespace Poincare.Analysis
theorem aeLY
    {E : Type*} [Qa E] [Qe ℝ E]
    {V : Set E} {f : E → ℝ} {a : E} {k : ℕ}
    (hV : IsOpen V) (hf : Qj ℝ ∞ f V) (ha : a ∈ V)
    (hzero : iteratedFDeriv ℝ k f a = 0)
    (hne : iteratedFDeriv ℝ (k + 1) f a ≠ 0) :
    ∃ g : E → ℝ, Qj ℝ ∞ g V ∧ g a = 0 ∧
      Surjective (fderiv ℝ g a) ∧
      ∀ x : E, iteratedFDeriv ℝ k f x = 0 → g x = 0 := by
  have hex : ∃ v : Fin (k + 1) → E, iteratedFDeriv ℝ (k + 1) f a v ≠ 0 := by
    by_contra! h
    apply hne
    ext v
    simpa using h v
  obtain ⟨v, hv⟩ := hex
  let g : E → ℝ := fun x => iteratedFDeriv ℝ k f x (Fin.tail v)
  have hD : ∀ x ∈ V, Qt ℝ ∞ (iteratedFDeriv ℝ k f) x := by
    intro x hx
    exact ((hf x hx).contDiffAt (hV.mem_nhds hx)).iteratedFDeriv_right
      (by exact_mod_cast (le_top : (⊤ : ℕ∞) + k ≤ ⊤))
  have hg : Qj ℝ ∞ g V := by
    intro x hx
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ
      (Fin.tail v)).contDiff.contDiffAt.comp x (hD x hx)).contDiffWithinAt
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · simp [g, hzero]
  · apply LinearMap.surjective (f := (fderiv ℝ g a).toLinearMap)
    intro hz
    apply hv
    have hd := (hD a ha).differentiableAt (by simp)
    rw [hd.iteratedFDeriv_succ_apply_left']
    change (fderiv ℝ g a).toLinearMap (v 0) = 0
    rw [hz]
    rfl
  · intro x hx
    simp [g, hx]
end Poincare.Analysis
end
section
set_option autoImplicit true
open Set Function
open scoped Topology ContDiff
namespace Poincare.Analysis
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem aeLZ {V : Set E} (hV : IsOpen V)
    {f g : E → ℝ} (hf : Qj ℝ ∞ f V) (hg : Qj ℝ ∞ g V)
    {a : E} (ha : a ∈ V) (hga : g a = 0)
    (hreg : Surjective (fderiv ℝ g a)) :
    let F := (fderiv ℝ g a).ker
    ∃ (W : Set E) (U : Set F) (p : F → E) (q : E → F),
      IsOpen W ∧ a ∈ W ∧ W ⊆ V ∧ IsOpen U ∧ (0 : F) ∈ U ∧
      Qj ℝ ∞ p U ∧ Qj ℝ ∞ q W ∧ p 0 = a ∧
      BijOn p U (W ∩ {x | g x = 0}) ∧
      (∀ u ∈ U, q (p u) = u) ∧
      (∀ x ∈ W, g x = 0 → p (q x) = x) ∧
      Qj ℝ ∞ (f ∘ p) U ∧
      ∀ u ∈ U, fderiv ℝ f (p u) = 0 → fderiv ℝ (f ∘ p) u = 0 := by
  dsimp only
  obtain ⟨e, hea, heV, qTo, he, hei, c63, dLY⟩ :=
    kFi hV hg ha hreg
  let F := (fderiv ℝ g a).ker
  let U : Set F := (fun u => ((0 : ℝ), u)) ⁻¹' e.target
  let p : F → E := fun u => e.symm (0, u)
  let q : E → F := fun x => (e x).2
  have hU : IsOpen U := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have hpoint : e a = (0, 0) := by simpa [hga] using qTo
  have h0 : (0 : F) ∈ U := by
    change (0, (0 : F)) ∈ e.target
    rw [← hpoint]
    exact e.map_source hea
  have hp : Qj ℝ ∞ p U :=
    hei.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun u hu => hu)
  have hq : Qj ℝ ∞ q e.source := contDiff_snd.comp_contDiffOn he
  have hps : MapsTo p U (e.source ∩ {x | g x = 0}) := by
    intro u hu
    refine ⟨e.map_target hu, ?_⟩
    change g (e.symm (0, u)) = 0
    rw [← c63 _ (e.map_target hu)]
    exact congrArg Prod.fst (e.right_inv hu)
  have hqp : ∀ u ∈ U, q (p u) = u := by
    intro u hu
    exact congrArg Prod.snd (e.right_inv hu)
  have as4 : ∀ x ∈ e.source, g x = 0 → (0, (e x).2) = e x := by
    intro x hx hgx
    ext
    · exact (c63 x hx).trans hgx |>.symm
    · rfl
  have hpq : ∀ x ∈ e.source, g x = 0 → p (q x) = x := by
    intro x hx hgx
    change e.symm (0, (e x).2) = x
    rw [as4 x hx hgx, e.left_inv hx]
  have hb : BijOn p U (e.source ∩ {x | g x = 0}) := by
    refine ⟨hps, ?_, ?_⟩
    · intro u hu v hv huv
      rw [← hqp u hu, ← hqp v hv, huv]
    · intro x hx
      refine ⟨q x, ?_, hpq x hx.1 hx.2⟩
      change (0, (e x).2) ∈ e.target
      rw [as4 x hx.1 hx.2]
      exact e.map_source hx.1
  have hpV : MapsTo p U V := fun u hu => heV (hps hu).1
  refine ⟨e.source, U, p, q, e.open_source, hea, heV, hU, h0, hp, hq,
    ?_, hb, hqp, hpq, hf.comp hp hpV, ?_⟩
  · change e.symm (0, 0) = a
    rw [← hpoint, e.left_inv hea]
  · intro u hu aqb
    have hfu := ((hf (p u) (hpV hu)).contDiffAt
      (hV.mem_nhds (hpV hu))).differentiableAt (by simp)
    have hpu := ((hp u hu).contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)
    rw [fderiv_comp u hfu hpu, aqb, ContinuousLinearMap.zero_comp]
end Poincare.Analysis
end
section
open Filter Set
open Metric
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
theorem piZ
    {X Y : Type*}
    [Qa X] [Qe ℝ X]
    [Qa Y] [Qe ℝ Y]
    {s : Set X} {f : ℕ → X → Y} {g : X → Y}
    {f' : ℕ → X → X →L[ℝ] Y} {g' : X → X →L[ℝ] Y}
    (hs : IsOpen s)
    (hf' : TendstoLocallyUniformlyOn f' g' atTop s)
    (hf : ∀ n x, x ∈ s → Qu (f n) (f' n x) x)
    (hfg : ∀ x, x ∈ s → Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    ∀ x, x ∈ s → Qu g (g' x) x := by
  intro x hx
  exact hasFDerivAt_of_tendstoLocallyUniformlyOn
    (l := atTop) (f := f) (g := g) (f' := f') (g' := g') hs hf' hf hfg hx
variable {d : ℕ} {E : Type*}
  [Qa E] [Qe ℝ E]
def ax4 (Ω : Set (Qg ℝ (Fin d)))
    (f : ℕ → Qg ℝ (Fin d) → E) : Prop :=
  ∀ K : Set (Qg ℝ (Fin d)), Qn K → K ⊆ Ω →
    ∀ m : ℕ, ∃ B : ℝ, ∀ᶠ j : ℕ in atTop,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f j) x‖ ≤ B
theorem isI
    {Ω : Set (Qg ℝ (Fin d))}
    (hΩ : IsOpen Ω) (f : ℕ → Qg ℝ (Fin d) → E)
    (hf : ∀ j, Qj ℝ ∞ (f j) Ω)
    (hbound : ax4 Ω f)
    {K : Set (Qg ℝ (Fin d))} (hK : Qn K) (hKΩ : K ⊆ Ω)
    (m : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, x ∈ K →
      ‖iteratedFDeriv ℝ m (f j) x‖ ≤ B := by
  classical
  have hc (j : ℕ) : Qb (iteratedFDeriv ℝ m (f j)) K := by
    intro x hx
    exact ((hf j x (hKΩ hx)).contDiffAt (hΩ.mem_nhds (hKΩ hx))).continuousAt_iteratedFDeriv
      (by exact_mod_cast (show (m : ℕ∞) ≤ ⊤ from le_top)) |>.continuousWithinAt
  choose b hb using fun j => hK.exists_bound_of_continuousOn (hc j)
  obtain ⟨B, hB⟩ := hbound K hK hKΩ m
  obtain ⟨N, hN⟩ := eventually_atTop.1 hB
  let C := ∑ j ∈ Finset.range N, max (b j) 0
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => le_max_right _ _
  refine ⟨max B 0 + C, add_nonneg (le_max_right _ _) hC, ?_⟩
  intro j x hx
  by_cases hj : N ≤ j
  · exact (hN j hj x hx).trans ((le_max_left _ _).trans (le_add_of_nonneg_right hC))
  · have hbj : max (b j) 0 ≤ C :=
      Finset.single_le_sum (fun i _ => le_max_right (b i) 0)
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hj))
    exact (hb j x hx).trans ((le_max_left _ _).trans
      (hbj.trans (le_add_of_nonneg_left (le_max_right _ _))))
private theorem siY
    {Ω : Set (Qg ℝ (Fin d))}
    (hΩ : IsOpen Ω) (f : ℕ → Qg ℝ (Fin d) → E)
    (hf : ∀ j, Qj ℝ ∞ (f j) Ω)
    (hbound : ax4 Ω f) (m : ℕ) :
    Equicontinuous (fun j (x : Ω) => iteratedFDeriv ℝ m (f j) x) := by
  intro x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x x.property
  obtain ⟨C, hC, bpU⟩ := isI hΩ f hf hbound
    (isCompact_closedBall (x : Qg ℝ (Fin d)) (r / 2))
    ((closedBall_subset_ball (half_lt_self hr)).trans hball) (m + 1)
  have zO (j : ℕ) (y : Qg ℝ (Fin d)) (hy : y ∈ closedBall (x : Qg ℝ (Fin d)) (r / 2)) :
      ‖iteratedFDeriv ℝ m (f j) (x : Qg ℝ (Fin d)) -
        iteratedFDeriv ℝ m (f j) y‖ ≤ C * ‖(x : Qg ℝ (Fin d)) - y‖ := by
    apply (convex_closedBall (x : EuclideanSpace ℝ (Fin d)) (r / 2)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun z hz => ?_) (fun z hz => ?_) hy (mem_closedBall_self (le_of_lt (half_pos hr)))
    · exact ((hf j z (hball ((closedBall_subset_ball (half_lt_self hr)) hz))).contDiffAt
        (hΩ.mem_nhds (hball ((closedBall_subset_ball (half_lt_self hr)) hz)))).differentiableAt_iteratedFDeriv
        (ENat.natCast_lt_of_coe_top_le_withTop (N := (∞ : ℕ∞ω)) le_rfl m)
    · rw [norm_fderiv_iteratedFDeriv]
      exact bpU j z hz
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  refine ⟨min (r / 2) (ε / (C + 1)), lt_min (half_pos hr) (div_pos hε (by linarith)), ?_⟩
  intro y hy j
  have hyr : (y : Qg ℝ (Fin d)) ∈ closedBall (x : Qg ℝ (Fin d)) (r / 2) :=
    (lt_of_lt_of_le hy (min_le_left _ _)).le
  have hys : dist y x < ε / (C + 1) := lt_of_lt_of_le hy (min_le_right _ _)
  calc
    dist (iteratedFDeriv ℝ m (f j) (x : Qg ℝ (Fin d)))
        (iteratedFDeriv ℝ m (f j) (y : Qg ℝ (Fin d)))
        ≤ C * dist y x := by simpa only [dist_eq_norm, Subtype.dist_eq, norm_sub_rev] using zO j y hyr
    _ ≤ (C + 1) * dist y x := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < ε := by simpa only [mul_comm] using (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hys
private theorem aeKW
    [FiniteDimensional ℝ E]
    {Ω : Set (Qg ℝ (Fin d))}
    (hΩ : IsOpen Ω) (f : ℕ → Qg ℝ (Fin d) → E)
    (hf : ∀ j, Qj ℝ ∞ (f j) Ω)
    (hbound : ax4 Ω f) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ g : (m : ℕ) → Qg ℝ (Fin d) → Qg ℝ (Fin d) [×m]→L[ℝ] E,
        ∀ m, TendstoLocallyUniformlyOn
          (fun j => iteratedFDeriv ℝ m (f (σ j))) (g m) atTop Ω := by
  classical
  let X := Qg ℝ (Fin d)
  let J := fun m : ℕ => X [×m]→L[ℝ] E
  let : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  have : ∀ m, FiniteDimensional ℝ (J m) := by
    intro m
    induction m with
    | zero => exact (continuousMultilinearCurryFin0 ℝ X E).symm.toLinearEquiv.finiteDimensional
    | succ m ih => exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => X) E).symm.toLinearEquiv.finiteDimensional
  let u : ∀ m, ℕ → C(Ω, J m) := fun m j =>
    ⟨fun x => iteratedFDeriv ℝ m (f j) x,
      (siY hΩ f hf hbound m).continuous j⟩
  have hc (m : ℕ) : Qn (closure (range (u m))) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun v : C(Ω, J m) => (v : Ω → J m))
      (𝔖 := {K | Qn K}) (fun _ h => h)
      (show Topology.IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact :
        C(Ω, J m) → UniformOnFun Ω (J m) {K | Qn K}) from
        ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, by
          rw [ContinuousMap.range_toUniformOnFunIsCompact]
          exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith⟩)
    · intro K hK
      have heq : Equicontinuous (fun v : range (u m) => (v.val : Ω → J m)) := by
        intro x V hV
        filter_upwards [siY hΩ f hf hbound m x V hV] with y hy v
        obtain ⟨j, hj⟩ := v.property
        simpa only [← hj, u, ContinuousMap.coe_mk] using hy j
      exact heq.equicontinuousOn K
    · intro K hK x hx
      obtain ⟨B, hB, lHH⟩ := isI hΩ f hf hbound
        (isCompact_singleton (x := (x : X))) (singleton_subset_iff.mpr x.property) m
      refine ⟨closedBall (0 : J m) B, isCompact_closedBall _ _, ?_⟩
      rintro v ⟨j, rfl⟩
      simpa only [mem_closedBall, dist_zero_right, u, ContinuousMap.coe_mk] using
        lHH j x (mem_singleton _)
  have : SigmaCompactSpace Ω := inferInstance
  have : ∀ m, FirstCountableTopology C(Ω, J m) := fun m => by
    have : Filter.IsCountablyGenerated (uniformity C(Ω, J m)) := inferInstance
    exact UniformSpace.firstCountableTopology C(Ω, J m)
  obtain ⟨a, ha, σ, hσ, hlim⟩ :=
    Poincare.lHI u
      (fun m => closure (range (u m))) hc
      (fun m => Eventually.of_forall fun j => subset_closure (mem_range_self j))
  let g : ∀ m, X → J m := fun m x => if hx : x ∈ Ω then a m ⟨x, hx⟩ else 0
  refine ⟨σ, hσ, g, fun m => ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  have hg : g m ∘ Subtype.val = (a m : Ω → J m) := by
    funext x
    simp only [g, Function.comp_apply, dif_pos x.property]
  rw [hg]
  simpa only [u, Function.comp_apply, ContinuousMap.coe_mk] using
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp (hlim m))
private theorem aeKX
    {X Y : Type*}
    [Qa X] [Qe ℝ X]
    [Qa Y] [Qe ℝ Y]
    {Ω : Set X} (hΩ : IsOpen Ω) (f : ℕ → X → Y)
    (hf : ∀ j, Qj ℝ ∞ (f j) Ω)
    (g : (m : ℕ) → X → X [×m]→L[ℝ] Y)
    (hg : ∀ m, TendstoLocallyUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ m (f j)) (g m) atTop Ω) :
    ∃ F : X → Y, Qj ℝ ∞ F Ω ∧
      ∀ m, EqOn (iteratedFDeriv ℝ m F) (g m) Ω := by
  have hderiv (m : ℕ) (x : X) (hx : x ∈ Ω) :
      Qu (g m)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ X) Y
          (g (m + 1) x)) x := by
    apply piZ
      (f := fun j ↦ iteratedFDeriv ℝ m (f j))
      (g := g m) (g' := fun y ↦ continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) ↦ X) Y (g (m + 1) y)) hΩ
      ((continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) ↦ X) Y).isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn
          (hg (m + 1)))
    · intro j y hy
      have hd := ((hf j y hy).contDiffAt (hΩ.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (ENat.natCast_lt_of_coe_top_le_withTop (N := (∞ : ℕ∞ω)) le_rfl m)
      simpa only [fderiv_iteratedFDeriv, Function.comp_apply] using hd.hasFDerivAt
    · exact fun y hy ↦ (hg m).tendsto_at hy
    · exact hx
  let F : X → Y := fun x ↦ continuousMultilinearCurryFin0 ℝ X Y (g 0 x)
  have heq (m : ℕ) : EqOn (iteratedFDeriv ℝ m F) (g m) Ω := by
    induction m with
    | zero =>
      intro x hx
      simp [iteratedFDeriv_zero_eq_comp, F]
    | succ m ih =>
      intro x hx
      have hlocal : iteratedFDeriv ℝ m F =ᶠ[𝓝 x] g m :=
        Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) ih
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      rw [hlocal.fderiv_eq, (hderiv m x hx).fderiv]
      exact LinearIsometryEquiv.symm_apply_apply _ _
  have hdiff (m : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ m F Ω) Ω := by
    apply (show DifferentiableOn ℝ (g m) Ω from
      fun x hx ↦ (hderiv m x hx).differentiableAt.differentiableWithinAt).congr
    intro x hx
    exact (iteratedFDerivWithin_of_isOpen m hΩ hx).trans (heq m hx)
  refine ⟨F, ?_, heq⟩
  exact contDiffOn_of_continuousOn_differentiableOn
    (fun m _ ↦ (hdiff m).continuousOn) (fun m _ ↦ hdiff m)
structure siZ
    (Ω : Set (Qg ℝ (Fin d)))
    (f : ℕ → Qg ℝ (Fin d) → E) where
  subsequence : ℕ → ℕ
  ahP : StrictMono subsequence
  limit : Qg ℝ (Fin d) → E
  jQj : Qj ℝ ∞ limit Ω
  fl5 :
    ∀ (m : ℕ) (K : Set (Qg ℝ (Fin d))), Qn K → K ⊆ Ω →
      TendstoUniformlyOn
        (fun j x ↦ iteratedFDeriv ℝ m (f (subsequence j)) x)
        (iteratedFDeriv ℝ m limit) atTop K
theorem gF3
    [FiniteDimensional ℝ E]
    {Ω : Set (Qg ℝ (Fin d))}
    (hΩ : IsOpen Ω)
    (f : ℕ → Qg ℝ (Fin d) → E)
    (hf : ∀ j, Qj ℝ ∞ (f j) Ω)
    (hbound : ax4 Ω f) :
    Nonempty (siZ Ω f) := by
  obtain ⟨σ, hσ, g, hg⟩ := aeKW hΩ f hf hbound
  obtain ⟨F, hF, heq⟩ := aeKX hΩ
    (fun j => f (σ j)) (fun j => hf (σ j)) g hg
  refine ⟨⟨σ, hσ, F, hF, fun m K hK hKΩ => ?_⟩⟩
  have hconv := (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp (hg m) K hKΩ hK
  exact hconv.congr_right (fun x hx => (heq m (hKΩ hx)).symm)
end Poincare.Analysis.Calculus
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace Poincare.Analysis
section Normed
variable {E : Type*} [Qa E] [Qe ℝ E]
theorem aes7 {u : E → ℝ} {x y : E} {t : ℝ}
    (hu : Qt ℝ 2 u (AffineMap.lineMap x y t)) :
    deriv (deriv (u ∘ AffineMap.lineMap x y)) t =
      fderiv ℝ (fderiv ℝ u) (AffineMap.lineMap x y t) (y - x) (y - x) := by
  let L : ℝ → E := AffineMap.lineMap x y
  have hL (s : ℝ) : Qq L (y - x) s := AffineMap.hasDerivAt_lineMap
  have fO : deriv (u ∘ L) =ᶠ[𝓝 t] fun s => fderiv ℝ u (L s) (y - x) := by
    filter_upwards [(hL t).continuousAt.eventually (hu.eventually (by norm_num))] with s hs
    exact (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hL s) |>.deriv
  have hdu : Jd ℝ (fderiv ℝ u) (L t) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have kJ := (hdu.hasFDerivAt.comp_hasDerivAt t (hL t)).clm_apply
    (hasDerivAt_const t (y - x))
  rw [fO.deriv_eq]
  simpa using kJ.deriv
theorem aes8 {s : Set E} {f : E → ℝ}
    (hs : Convex ℝ s) (hf : Qb f s)
    (hsupport : ∀ x ∈ s, ∃ u : E → ℝ, Qt ℝ 2 u x ∧ u x = f x ∧
      (∀ᶠ y in 𝓝 x, f y ≤ u y) ∧
      ∀ v : E, fderiv ℝ (fderiv ℝ u) x v v ≤ 0) :
    Ja ℝ s f := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  let L : ℝ → E := AffineMap.lineMap x y
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hmem : MapsTo L (Icc 0 1) s := fun t ht => hs.lineMap_mem hx hy ht
  have hc : Ja ℝ (Icc (0 : ℝ) 1) (f ∘ L) := by
    apply seT
      (hf.comp hL.continuousOn hmem)
    intro t ht ε hε
    obtain ⟨u, hu, ayF, j4, kJ⟩ :=
      hsupport (L t) (hmem ⟨ht.1.le, ht.2.le⟩)
    refine ⟨u ∘ L, hu.comp t (by
      change Qt ℝ 2 (fun z : ℝ => z • (y - x) + x) t
      fun_prop), ayF,
      (hL.continuousAt.eventually j4), ?_⟩
    rw [aes7 hu]
    exact (kJ (y - x)).trans hε.le
  have h := hc.2 (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) ha hb hab
  have bgS : 1 - b = a := by linarith
  have heq : b • (y - x) + x = a • x + b • y := by
    rw [← bgS, sub_smul, one_smul, smul_sub]
    abel
  simpa [L, Function.comp_def, AffineMap.lineMap_apply, heq] using h
end Normed
variable {E : Type*} [Qa E] [Qf ℝ E]
theorem kTR
    {s : Set E} {f : E → ℝ} {C : ℝ}
    (hs : Convex ℝ s) (hf : Qb f s)
    (hsupport : ∀ x ∈ s, ∃ u : E → ℝ, Qt ℝ 2 u x ∧ u x = f x ∧
      (∀ᶠ y in 𝓝 x, f y ≤ u y) ∧
      ∀ v : E, fderiv ℝ (fderiv ℝ u) x v v ≤ C * ‖v‖ ^ 2) :
    Ja ℝ s (fun x => f x - C * ‖x‖ ^ 2 / 2) := by
  let q : E → ℝ := fun x => C * ‖x‖ ^ 2 / 2
  have hqc : Qh ℝ 2 q := by
    exact (contDiff_const.mul (contDiff_norm_sq ℝ)).div_const 2
  have hqd (x : E) : Qu q (C • innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fun_const_smul (C / 2)
    have hcoef : (C / 2) • (2 • innerSL ℝ x) = C • innerSL ℝ x := by
      ext v
      simp
      ring
    rw [hcoef] at h
    simpa only [q, smul_eq_mul, div_mul_eq_mul_div] using h
  have grI : fderiv ℝ q = fun x => C • innerSL ℝ x :=
    funext fun x => (hqd x).fderiv
  have grJ (x v : E) : fderiv ℝ (fderiv ℝ q) x v v = C * ‖v‖ ^ 2 := by
    rw [grI, ((innerSL ℝ).hasFDerivAt.fun_const_smul C).fderiv]
    change C * inner ℝ v v = C * ‖v‖ ^ 2
    rw [real_inner_self_eq_norm_sq]
  apply aes8 hs (hf.sub hqc.continuous.continuousOn)
  intro x hx
  obtain ⟨u, hu, ayF, j4, hbound⟩ := hsupport x hx
  refine ⟨fun y => u y - q y, hu.sub hqc.contDiffAt, by simp [ayF],
    j4.mono (fun y hy => sub_le_sub_right hy (q y)), ?_⟩
  intro v
  have fO : fderiv ℝ (fun y => u y - q y) =ᶠ[𝓝 x]
      fun y => fderiv ℝ u y - fderiv ℝ q y := by
    filter_upwards [hu.eventually (by norm_num)] with y hy
    exact fderiv_sub (hy.differentiableAt (by norm_num))
      (hqc.differentiable (by norm_num) y)
  rw [fO.fderiv_eq, fderiv_fun_sub
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (((hqc.contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  simp only [sub_apply, grJ]
  exact sub_nonpos.mpr (hbound v)
end Poincare.Analysis
end
end
section
set_option autoImplicit true
open Set Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Topology Convolution ContDiff NNReal
noncomputable section
namespace Poincare.Analysis.Convolution
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qd E] [Qm E]
def aqB (ρ : E → ℝ) (r : ℝ) (x : E) : ℝ :=
  (r ^ Module.finrank ℝ E)⁻¹ * ρ (r⁻¹ • x)
theorem fAN
    (mu : Measure E) [mu.IsAddHaarMeasure] (ρ : E → ℝ)
    {r : ℝ} (hr : 0 < r) :
    (∫ x, aqB ρ r x ∂mu) = ∫ x, ρ x ∂mu := by
  simp only [aqB, integral_const_mul]
  rw [integral_comp_inv_smul_of_nonneg mu ρ hr.le, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
omit [FiniteDimensional ℝ E] [Qd E] [Qm E] in
theorem aesX
    {ρ : E → ℝ} (hρ : Differentiable ℝ ρ) (r : ℝ) (x v : E) :
    fderiv ℝ (aqB ρ r) x v =
      (r ^ (Module.finrank ℝ E + 1))⁻¹ * fderiv ℝ ρ (r⁻¹ • x) v := by
  have hd := ((hρ (r⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul r⁻¹)).const_mul ((r ^ Module.finrank ℝ E)⁻¹)
  dsimp only [Function.comp_def] at hd
  change fderiv ℝ (fun y => (r ^ Module.finrank ℝ E)⁻¹ * ρ (r⁻¹ • y)) x v = _
  rw [hd.fderiv]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, pow_succ, mul_inv_rev]
  ring
theorem aesY
    (mu : Measure E) [mu.IsAddHaarMeasure] (κ : E → ℝ)
    {r : ℝ} (hr : 0 < r) :
    (∫ y, ‖y‖ * |(r ^ (Module.finrank ℝ E + 1))⁻¹ * κ (r⁻¹ • y)| ∂mu) =
      ∫ y, ‖y‖ * |κ y| ∂mu := by
  have hpoint (y : E) :
      ‖y‖ * |(r ^ (Module.finrank ℝ E + 1))⁻¹ * κ (r⁻¹ • y)| =
        (r ^ Module.finrank ℝ E)⁻¹ * (‖r⁻¹ • y‖ * |κ (r⁻¹ • y)|) := by
    simp only [abs_mul, abs_inv, abs_pow, abs_of_pos hr, norm_smul,
      Real.norm_eq_abs, pow_succ, mul_inv_rev]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul,
    integral_comp_inv_smul_of_nonneg mu (fun y => ‖y‖ * |κ y|) hr.le,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
theorem r9J
    (mu : Measure E) [mu.IsAddHaarMeasure]
    {ρ : E → ℝ} (hρ : Differentiable ℝ ρ) {r : ℝ} (hr : 0 < r) (v : E) :
    (∫ y, ‖y‖ * |fderiv ℝ (aqB ρ r) y v| ∂mu) =
      ∫ y, ‖y‖ * |fderiv ℝ ρ y v| ∂mu := by
  simp_rw [aesX hρ]
  exact aesY mu (fun y => fderiv ℝ ρ y v) hr
theorem aesZ
    (mu : Measure E) [mu.IsAddHaarMeasure]
    {q f ρ : E → ℝ} {L : ℝ≥0} (hq : Jb L q)
    (hf : Qi f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (hρ : Qh ℝ 1 ρ) (hρc : Qo ρ)
    {r : ℝ} (hr : 0 < r) (v x : E) :
    |q x * ((fun y => fderiv ℝ (aqB ρ r) y v) ⋆[lsmul ℝ ℝ, mu] f) x -
      ((fun y => fderiv ℝ (aqB ρ r) y v) ⋆[lsmul ℝ ℝ, mu]
        (fun y => q y * f y)) x| ≤
      (L : ℝ) * B * ∫ y, ‖y‖ * |fderiv ℝ ρ y v| ∂mu := by
  have jg : Qh ℝ 1 (aqB ρ r) :=
    contDiff_const.mul (hρ.comp (contDiff_id.const_smul r⁻¹))
  have hcompact : Qo (aqB ρ r) :=
    (hρc.comp_homeomorph (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))).mul_left
  have hbound := aes0 mu hq hf hB
    ((jg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hcompact.fderiv_apply ℝ v) x
  rw [r9J mu (hρ.differentiable one_ne_zero) hr v]
    at hbound
  exact hbound
end Poincare.Analysis.Convolution
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology NNReal ENNReal
namespace Poincare.Analysis.Elliptic
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qd E] [Qm E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
theorem jZ1
    {U : Set E} (hU : IsOpen U) {u : E → ℝ} {L : ℝ≥0}
    (hu : Qs L u U) (w : E) :
    MemLp (fun x => fderiv ℝ u x w) ∞ (μ.restrict U) := by
  obtain ⟨v, hv, heq⟩ := hu.extend_real
  refine (memLp_congr_ae ?_).mp (hv.memLp_lineDeriv (μ := μ.restrict U) w)
  filter_upwards [ae_restrict_mem hU.measurableSet,
    ae_restrict_of_ae (hv.ae_differentiableAt (μ := μ))] with x hx hdx
  have iJ : u =ᶠ[𝓝 x] v := heq.eventuallyEq_of_mem (hU.mem_nhds hx)
  rw [hdx.lineDeriv_eq_fderiv, iJ.fderiv_eq]
theorem sdA
    {U : Set E} (hU : IsOpen U) {u φ : E → ℝ} {L : ℝ≥0}
    (hu : Qs L u U) (hφ : Qh ℝ ∞ φ)
    (hφc : Qo φ) (hφU : tsupport φ ⊆ U) (w : E) :
    (∫ x in U, u x * fderiv ℝ φ x w ∂μ) =
      -(∫ x in U, fderiv ℝ u x w * φ x ∂μ) := by
  have h := crZ.nz1 μ hU hu hφ hφc hφU w
  have hleft : (∫ x in U, u x * fderiv ℝ φ x w ∂μ) =
      ∫ x, u x * fderiv ℝ φ x w ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport
        (fun h => hx (hφU (tsupport_fderiv_apply_subset ℝ w h))), mul_zero])
  have hright : (∫ x in U, fderiv ℝ u x w * φ x ∂μ) =
      ∫ x, fderiv ℝ u x w * φ x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h)), mul_zero])
  rw [hleft, hright]
  exact h.2.2
theorem aem6
    {U : Set E} (hU : IsOpen U) [IsFiniteMeasure (μ.restrict U)]
    {u : ℕ → E → ℝ} {v F : E → ℝ} {L : ℝ≥0} {C : ℝ}
    (hu : ∀ᶠ k in atTop, Qs L (u k) U)
    (hv : Qs L v U)
    (hub : ∀ᶠ k in atTop, ∀ x ∈ U, ‖u k x‖ ≤ C)
    (hlim : ∀ x ∈ U, Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    (w : E) (hF : IntegrableOn F U μ)
    (a6o : ∀ᵐ x ∂μ.restrict U,
      Tendsto (fun k => fderiv ℝ (u k) x w) atTop (𝓝 (F x))) :
    (fun x => fderiv ℝ v x w) =ᵐ[μ.restrict U] F := by
  have hdv := jZ1 (μ := μ) hU hv w
  have sdB : IntegrableOn (fun x => fderiv ℝ v x w) U μ := hdv.integrable le_top
  have hzero := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hF.sub sdB).locallyIntegrableOn) (fun φ hφ hφc hφU => by
      change (∫ x, φ x • (F x - fderiv ℝ v x w) ∂μ) = 0
      have hφi : IntegrableOn φ U μ :=
        (hφ.continuous.integrable_of_hasCompactSupport (μ := μ) hφc).integrableOn
      have hφd : Qh ℝ ∞ (fun x => fderiv ℝ φ x w) :=
        (hφ.fderiv_right (by simp)).clm_apply contDiff_const
      have hφdi : IntegrableOn (fun x => fderiv ℝ φ x w) U μ :=
        (hφd.continuous.integrable_of_hasCompactSupport
          (μ := μ) (hφc.fderiv_apply ℝ w)).integrableOn
      have hut : Tendsto (fun k => ∫ x in U, u k x * fderiv ℝ φ x w ∂μ) atTop
          (𝓝 (∫ x in U, v x * fderiv ℝ φ x w ∂μ)) := by
        apply tendsto_integral_filter_of_dominated_convergence
          (fun x => C * ‖fderiv ℝ φ x w‖)
        · exact hu.mono fun k hk =>
            (hk.continuousOn.aestronglyMeasurable hU.measurableSet).mul
              hφd.continuous.aestronglyMeasurable
        · filter_upwards [hub] with k hk
          filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hk x hx) (norm_nonneg _)
        · exact hφdi.norm.const_mul C
        · filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
          exact (hlim x hx).mul_const _
      have hdt : Tendsto (fun k => ∫ x in U, fderiv ℝ (u k) x w * φ x ∂μ) atTop
          (𝓝 (∫ x in U, F x * φ x ∂μ)) := by
        apply tendsto_integral_filter_of_dominated_convergence
          (fun x => (L : ℝ) * ‖w‖ * ‖φ x‖)
        · exact hu.mono fun k hk =>
            (jZ1 (μ := μ) hU hk w).aestronglyMeasurable.mul
              hφ.continuous.aestronglyMeasurable
        · filter_upwards [hu] with k hk
          filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact ((fderiv ℝ (u k) x).le_opNorm w).trans
            (mul_le_mul_of_nonneg_right
              (norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds hx) hk) (norm_nonneg _))
        · exact hφi.norm.const_mul ((L : ℝ) * ‖w‖)
        · exact a6o.mono fun x hx => hx.mul_const _
      have hid : (∫ x in U, v x * fderiv ℝ φ x w ∂μ) = -(∫ x in U, F x * φ x ∂μ) := by
        apply tendsto_nhds_unique hut
        apply hdt.neg.congr'
        filter_upwards [hu] with k hk
        exact (sdA hU hk hφ hφc hφU w).symm
      have afHU := sdA
        (μ := μ) hU hv hφ hφc hφU w
      have hpair : (∫ x in U, F x * φ x ∂μ) = ∫ x in U, fderiv ℝ v x w * φ x ∂μ := by
        linarith
      obtain ⟨D, hD⟩ := hφc.exists_bound_of_continuous hφ.continuous
      have hFφ : IntegrableOn (fun x => F x * φ x) U μ :=
        hF.mul_bdd hφ.continuous.aestronglyMeasurable (Eventually.of_forall hD)
      have hdφ : IntegrableOn (fun x => fderiv ℝ v x w * φ x) U μ :=
        sdB.mul_bdd hφ.continuous.aestronglyMeasurable (Eventually.of_forall hD)
      have heq : (∫ x in U, φ x • (F x - fderiv ℝ v x w) ∂μ) =
          ∫ x, φ x • (F x - fderiv ℝ v x w) ∂μ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h)), zero_smul])
      rw [← heq]
      simp_rw [smul_eq_mul, mul_sub, mul_comm (φ _)]
      rw [integral_sub hFφ hdφ, hpair, sub_self])
  filter_upwards [ae_restrict_of_ae hzero, ae_restrict_mem hU.measurableSet] with x hx hxU
  exact (sub_eq_zero.mp (hx hxU)).symm
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory
open scoped ENNReal
open Poincare.Analysis.Sobolev
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem d1Y {g : E → ℝ} (hg : Qi g)
    {K : Set E} (hK : Qn K) : MemLp g 2 (volume.restrict K) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  obtain ⟨C, hC⟩ := hK.bddAbove_image hg.continuousOn.norm
  apply MemLp.of_bound hg.aestronglyMeasurable.restrict C
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact hC (mem_image_of_mem _ hx)
theorem kCN
    {V W : Set E} {u f q : E → ℝ} (hu : MemLp u 2 (volume.restrict V))
    (hf : MemLp f 2 (volume.restrict V)) (hq : MemLp q 2 (volume.restrict W))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : (∫ x in W, q x ^ 2) ≤
      C * ((∫ x in V, u x ^ 2) + ∫ x in V, f x ^ 2)) :
    eLpNorm q 2 (volume.restrict W) ≤ ENNReal.ofReal (Real.sqrt C) *
      (eLpNorm u 2 (volume.restrict V) + eLpNorm f 2 (volume.restrict V)) := by
  have hn : (eLpNorm q 2 (volume.restrict W)).toReal ≤ Real.sqrt C *
      ((eLpNorm u 2 (volume.restrict V)).toReal +
        (eLpNorm f 2 (volume.restrict V)).toReal) := by
    apply (sq_le_sq₀ ENNReal.toReal_nonneg
      (mul_nonneg (Real.sqrt_nonneg C) (add_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg))).mp
    rw [cYk hq, mul_pow, Real.sq_sqrt hC]
    apply hbound.trans
    apply mul_le_mul_of_nonneg_left _ hC
    rw [← cYk hu, ← cYk hf]
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm u 2 (volume.restrict V)),
      ENNReal.toReal_nonneg (a := eLpNorm f 2 (volume.restrict V))]
  have h := ENNReal.ofReal_le_ofReal hn
  rwa [ENNReal.ofReal_toReal hq.eLpNorm_ne_top,
    ENNReal.ofReal_mul (Real.sqrt_nonneg C),
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hu.eLpNorm_ne_top, ENNReal.ofReal_toReal hf.eLpNorm_ne_top] at h
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Topology
open scoped ENNReal ContDiff
namespace Poincare.Analysis.Elliptic
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem aesO {u : E → ℝ} {s t : Set E}
    (hs : MemLp u 2 (volume.restrict s)) (ht : MemLp u 2 (volume.restrict t)) :
    MemLp u 2 (volume.restrict (s ∪ t)) := by
  apply (memLp_two_iff_integrable_sq
    (aestronglyMeasurable_union_iff.mpr ⟨hs.1, ht.1⟩)).mpr
  exact IntegrableOn.union hs.integrable_sq ht.integrable_sq
theorem aesP {ι : Type*} {u : E → ℝ}
    (s : Finset ι) (V : ι → Set E) (h : ∀ i ∈ s, MemLp u 2 (volume.restrict (V i))) :
    MemLp u 2 (volume.restrict (⋃ i ∈ s, V i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact aesO (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem aesQ {O : Set E} {u : E → ℝ}
    (hu : ∀ x ∈ O, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧
      MemLp u 2 (volume.restrict V)) :
    ∀ K, Qn K → K ⊆ O → MemLp u 2 (volume.restrict K) := by
  classical
  intro K hK hKO
  choose V hV hxV hVO huV using fun x : K => hu x (hKO x.property)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV (fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  exact (aesP s V (fun x _ => huV x)).mono_measure
    (Measure.restrict_mono hs le_rfl)
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal
namespace Poincare.Analysis.Sobolev.Weak
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private lemma scO
    {R : ℝ} {F : E → ℝ} (hF : IntegrableOn F (Metric.ball (0 : E) R) volume) :
    Integrable
      (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
        (Metric.ball (0 : E) R).indicator F (p.2.1 • (p.1 : E)))
      ((volume : Measure E).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  set σ := (volume : Measure E).toSphere
  set ρ := Measure.volumeIoiPow (Module.finrank ℝ E - 1)
  set G := (Metric.ball (0 : E) R).indicator F
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd E).measurableEmbedding
  rw [← hmp.integrable_comp_emb hemb]
  have hcomp : ((fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
      G (p.2.1 • (p.1 : E))) ∘ homeomorphUnitSphereProd E) = G ∘ Subtype.val := by
    funext ⟨z, hz⟩
    simp only [Function.comp_apply, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe]
    change G (‖z‖ • (‖z‖⁻¹ • z)) = G z
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp hz)),
      one_smul]
  rw [hcomp, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
  have aeit : Integrable G volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hF
  exact aeit.integrableOn
theorem scP
    {R : ℝ} (_hR : 0 < R) {F : E → ℝ}
    (hF : IntegrableOn F (Metric.ball (0 : E) R) volume) :
    ∫ z in Metric.ball (0 : E) R, F z ∂volume =
    ∫ ω in Set.univ,
      (∫ r in Set.Ioo (0 : ℝ) R, r ^ (d - 1 : ℕ) • F (r • (ω : E)))
      ∂(volume : Measure E).toSphere := by
  let _ := _hR
  set G : E → ℝ := (Metric.ball (0 : E) R).indicator F
  have scQ : ∫ z in Metric.ball (0 : E) R, F z ∂volume = ∫ z, G z ∂volume := by
    simp [G, integral_indicator measurableSet_ball]
  have aeiu : ∫ z, G z ∂volume =
      ∫ z : ({(0 : E)}ᶜ : Set E), G z ∂((volume : Measure E).comap (↑)) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl,
      restrict_compl_singleton]
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd E).measurableEmbedding
  have aeiv :
      ∫ z : ({(0 : E)}ᶜ : Set E), G z ∂((volume : Measure E).comap (↑)) =
      ∫ p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ),
        G (p.2.1 • (p.1 : E))
        ∂(volume : Measure E).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
    convert hmp.integral_comp hemb (fun p => G (p.2.1 • (p.1 : E))) using 1
    congr 1
    ext ⟨z, hz⟩
    simp only [homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe] at hz ⊢
    congr 1
    have hne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  have aeiw : ∀ (ω : Metric.sphere (0 : E) 1) (r : Set.Ioi (0 : ℝ)),
      G (r.1 • (ω : E)) = if r.1 < R then F (r.1 • (ω : E)) else 0 := by
    intro ⟨ω, hω⟩ ⟨r, hr⟩
    simp only [G, Set.indicator, Metric.mem_ball, dist_zero_right]
    have elN : ‖ω‖ = 1 := by simpa using hω
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr), elN, mul_one]
  rw [scQ, aeiu, aeiv]
  set σ := (volume : Measure E).toSphere
  set n := Module.finrank ℝ E - 1
  set ρ := Measure.volumeIoiPow n
  have nDu : Integrable (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
      G (p.2.1 • (p.1 : E))) (σ.prod ρ) :=
    scO hF
  have lGF :
      ∫ p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ),
        G (p.2.1 • (p.1 : E)) ∂σ.prod ρ =
      ∫ ω : Metric.sphere (0 : E) 1,
        (∫ r : Set.Ioi (0 : ℝ), G (r.1 • (ω : E)) ∂ρ) ∂σ :=
    integral_prod
      (f := fun (p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) =>
        G (p.2.1 • (p.1 : E)))
      nDu
  rw [lGF]
  rw [setIntegral_univ]
  congr 1
  ext ω
  simp only [ρ, Measure.volumeIoiPow]
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_subtype_coe.pow_const _).ennreal_ofReal)
    (by filter_upwards with ⟨r, hr⟩; exact ENNReal.ofReal_lt_top)]
  have h5b : ∫ r : Set.Ioi (0 : ℝ),
      (ENNReal.ofReal (r.1 ^ n)).toReal • G (r.1 • (ω : E))
      ∂(Measure.comap Subtype.val volume) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ n • G (r • (ω : E)) ∂volume := by
    have : (fun (r : Set.Ioi (0 : ℝ)) =>
        (ENNReal.ofReal (r.1 ^ n)).toReal • G (r.1 • (ω : E))) =
        (fun (r : Set.Ioi (0 : ℝ)) => r.1 ^ n • G (r.1 • (ω : E))) := by
      ext ⟨r, hr⟩
      rw [ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    rw [this]
    exact integral_subtype_comap (α := ℝ) measurableSet_Ioi
      (fun r => r ^ n • G (r • (ω : E)))
  rw [h5b]
  have hfin : n = d - 1 := by simp [n]
  rw [show (∫ r in Set.Ioo (0 : ℝ) R, r ^ (d - 1 : ℕ) • F (r • (ω : E))) =
    ∫ r in Set.Ioi (0 : ℝ),
      (Set.Ioo (0 : ℝ) R).indicator (fun r => r ^ (d - 1 : ℕ) • F (r • (ω : E))) r from by
    rw [setIntegral_indicator measurableSet_Ioo,
      show Set.Ioi (0 : ℝ) ∩ Set.Ioo 0 R = Set.Ioo 0 R from
        Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  rw [hfin]
  have hr_pos : 0 < r := hr
  simp only [Set.indicator, Set.mem_Ioo, hr_pos, true_and, smul_eq_mul]
  rw [aeiw ω ⟨r, hr⟩]
  by_cases hlt : r < R
  · simp [hlt]
  · simp [hlt, mul_zero]
theorem aeix
    {R : ℝ} (hR : 0 < R) {f : E → ℝ}
    (hf : IntegrableOn (fun z => f z * ‖z‖ ^ (1 - (d : ℝ))) (Metric.ball (0 : E) R) volume) :
    ∫ ω in Set.univ,
      (∫ s in Set.Ioo (0 : ℝ) R, f (s • (ω : E)))
      ∂(volume : Measure E).toSphere =
    ∫ z in Metric.ball (0 : E) R, f z * ‖z‖ ^ (1 - (d : ℝ)) ∂volume := by
  set g : E → ℝ := fun z => f z * ‖z‖ ^ (1 - (d : ℝ))
  have aA8 := scP hR hf
  rw [aA8]
  congr 1
  ext ω
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r ⟨hr_pos, hr_lt⟩
  simp only [g, smul_eq_mul]
  have elN : ‖(ω : E)‖ = 1 := by
    have hm := ω.2
    simp only [Metric.mem_sphere, dist_zero_right] at hm
    exact hm
  rw [norm_smul, Real.norm_of_nonneg hr_pos.le, elN, mul_one]
  have nDw : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have nDx : (r : ℝ) ^ (d - 1 : ℕ) * r ^ (1 - (d : ℝ)) = 1 := by
    rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub nDw, ← Real.rpow_add hr_pos]
    norm_num
  have : r ^ (d - 1 : ℕ) * (f (r • (ω : E)) * r ^ (1 - (d : ℝ))) = f (r • (ω : E)) := by
    rw [mul_comm (f _) _, ← mul_assoc, nDx, one_mul]
  linarith
omit [NeZero d] in
theorem aeiy
    {u : E → ℝ} (hu : Qh ℝ (⊤ : ℕ∞) u) (x y : E) :
    ‖u x - u y‖ ≤ ∫ t in (0 : ℝ)..‖x - y‖,
      ‖fderiv ℝ u (x + t • (‖x - y‖⁻¹ • (y - x)))‖ := by
  by_cases hxy : x = y
  · simp [hxy]
  set ω : E := ‖x - y‖⁻¹ • (y - x)
  set γ : ℝ → E := fun t => x + t • ω
  have hγ : ∀ t, Qq γ ω t := by
    intro t
    have : Qq (fun t => t • ω) ω t := by
      simpa using (hasDerivAt_id t).smul_const ω
    exact this.const_add x
  have huγ : ∀ t, Qq (u ∘ γ) ((fderiv ℝ u (γ t)) ω) t := by
    intro t
    exact (hu.differentiable (by norm_cast)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (hγ t)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ ‖x - y‖ = y := by
    simp only [γ, ω, smul_smul]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)), one_smul]
    abel
  have dLs : Qi (fderiv ℝ u) := by
    have h1 : ContDiff ℝ 1 u := hu.of_le (by norm_cast)
    exact h1.continuous_fderiv (by norm_num)
  have d1S : Continuous γ := by fun_prop
  have aeiz : Qi (fun t => (fderiv ℝ u (γ t)) ω) :=
    (dLs.comp d1S).clm_apply continuous_const
  have e0S : Qp (fun t => (fderiv ℝ u (γ t)) ω) volume 0 ‖x - y‖ :=
    aeiz.intervalIntegrable _ _
  have gRv : Qp (fun t => ‖fderiv ℝ u (γ t)‖) volume 0 ‖x - y‖ :=
    (continuous_norm.comp (dLs.comp d1S)).intervalIntegrable _ _
  have d4X : u y - u x = ∫ t in (0 : ℝ)..‖x - y‖, (fderiv ℝ u (γ t)) ω := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => huγ t) e0S
    simp only [Function.comp_apply, hγ0, hγ1] at this
    linarith
  have elN : ‖ω‖ = 1 := by
    change ‖‖x - y‖⁻¹ • (y - x)‖ = 1
    rw [norm_smul, norm_inv, norm_norm, norm_sub_rev y x,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))]
  rw [norm_sub_rev]
  calc ‖u y - u x‖ = ‖∫ t in (0 : ℝ)..‖x - y‖, (fderiv ℝ u (γ t)) ω‖ := by rw [d4X]
    _ ≤ ∫ t in (0 : ℝ)..‖x - y‖, ‖(fderiv ℝ u (γ t)) ω‖ :=
        intervalIntegral.norm_integral_le_integral_norm (norm_nonneg _)
    _ ≤ ∫ t in (0 : ℝ)..‖x - y‖, ‖fderiv ℝ u (γ t)‖ := by
        apply intervalIntegral.integral_mono_on (norm_nonneg _) e0S.norm gRv
        intro t ht
        calc ‖(fderiv ℝ u (γ t)) ω‖ ≤ ‖fderiv ℝ u (γ t)‖ * ‖ω‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ u (γ t)‖ := by rw [elN, mul_one]
theorem aeiA
    {R : ℝ} (hR : 0 < R) {x : E} (hx : x ∈ Metric.ball (0 : E) R)
    {f : E → ℝ} (hf : IntegrableOn (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ)))
      (Metric.ball (0 : E) R) volume) :
    ∫ ω in Set.univ,
      (∫ s in Set.Ioo (0 : ℝ) (2 * R),
        (Metric.ball (0 : E) R).indicator (fun y => f y) (x + s • (ω : E)))
      ∂(volume : Measure E).toSphere =
    ∫ y in Metric.ball (0 : E) R, f y * ‖y - x‖ ^ (1 - (d : ℝ)) ∂volume := by
  set B := Metric.ball (0 : E) R
  set g : E → ℝ := fun z => B.indicator (fun y => f y) (x + z)
  have aA8 := aeix (show (0 : ℝ) < 2 * R by linarith)
    (f := g) (hf := by
      have heq : (fun z => g z * ‖z‖ ^ (1 - (d : ℝ))) =ᵐ[volume.restrict (Metric.ball 0 (2*R))]
          (fun z => B.indicator (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ))) (x + z)) := by
        filter_upwards with z
        simp only [g, Set.indicator]
        split_ifs with h
        · congr 1
          congr 1
          show ‖z‖ = ‖(x + z) - x‖
          abel_nf
        · simp
      rw [IntegrableOn, integrable_congr heq]
      apply Integrable.integrableOn
      set F := B.indicator (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ)))
      have hF_int : Integrable F volume := (integrable_indicator_iff measurableSet_ball).mpr hf
      rw [show (fun z => F (x + z)) = F ∘ (· + x) from by ext z; rw [add_comm]; rfl]
      exact (measurePreserving_add_right volume x).integrable_comp_of_integrable hF_int)
  have hRHS : ∫ z in Metric.ball (0 : E) (2 * R), g z * ‖z‖ ^ (1 - (d : ℝ)) ∂volume =
      ∫ y in B, f y * ‖y - x‖ ^ (1 - (d : ℝ)) ∂volume := by
    have hx_norm : ‖x‖ < R := by rwa [Metric.mem_ball, dist_zero_right] at hx
    have jaY : ∀ z, g z * ‖z‖ ^ (1 - (d : ℝ)) =
        B.indicator (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ))) (x + z) := by
      intro z
      simp only [g, Set.indicator]
      split_ifs with h
      · congr 1
        show ‖z‖ ^ (1 - (d : ℝ)) = ‖x + z - x‖ ^ (1 - (d : ℝ))
        congr 1
        abel_nf
      · ring
    conv_lhs =>
      arg 2
      ext z
      rw [jaY]
    set h : E → ℝ := B.indicator (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ)))
    calc ∫ z in Metric.ball (0 : E) (2 * R), h (x + z) ∂volume
        = ∫ z, h (x + z) ∂volume := by
          rw [← integral_indicator measurableSet_ball]
          apply integral_congr_ae
          filter_upwards with z
          simp only [Set.indicator]
          split_ifs with hz
          · rfl
          · simp only [h, Set.indicator]
            split_ifs with hb
            · exfalso
              apply hz
              simp only [B, Metric.mem_ball, dist_zero_right] at hb ⊢
              calc ‖z‖ ≤ ‖x + z‖ + ‖x‖ := by
                    calc ‖z‖ = ‖(x + z) + (-x)‖ := by abel_nf
                      _ ≤ ‖x + z‖ + ‖-x‖ := norm_add_le _ _
                      _ = ‖x + z‖ + ‖x‖ := by rw [norm_neg]
                _ < R + R := add_lt_add hb hx_norm
                _ = 2 * R := by ring
            · rfl
      _ = ∫ y, h y ∂volume := by
          rw [show (fun z => h (x + z)) = (fun z => h (z + x)) from by ext z; rw [add_comm]]
          exact integral_add_right_eq_self _ x
      _ = ∫ y in B, f y * ‖y - x‖ ^ (1 - (d : ℝ)) ∂volume := by
          exact integral_indicator measurableSet_ball
  calc ∫ ω in Set.univ,
        (∫ s in Set.Ioo (0 : ℝ) (2 * R), B.indicator (fun y => f y) (x + s • (ω : E)))
        ∂(volume : Measure E).toSphere
      = ∫ ω in Set.univ,
        (∫ s in Set.Ioo (0 : ℝ) (2 * R), g (s • (ω : E)))
        ∂(volume : Measure E).toSphere := by rfl
    _ = ∫ z in Metric.ball (0 : E) (2 * R), g z * ‖z‖ ^ (1 - (d : ℝ)) ∂volume :=
        aA8
    _ = ∫ y in B, f y * ‖y - x‖ ^ (1 - (d : ℝ)) ∂volume := hRHS
omit [NeZero d] in
private lemma aeiB
    {R : ℝ} {x : E} {ω : Metric.sphere (0 : E) 1} {s t : ℝ}
    (hx : x ∈ Metric.ball (0 : E) R)
    (c6E : x + s • (ω : E) ∈ Metric.ball (0 : E) R)
    (hs : 0 < s) (ht : t ∈ Set.Icc (0 : ℝ) s) :
    x + t • (ω : E) ∈ Metric.ball (0 : E) R := by
  have hts : t / s ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg ht.1 hs.le
    · have hts' : t ≤ (1 : ℝ) * s := by simpa using ht.2
      exact (div_le_iff₀ hs).2 hts'
  have hconv := (convex_ball (0 : E) R).add_smul_sub_mem hx c6E hts
  have cra : x + t • (ω : E) = x + (t / s) • ((x + s • (ω : E)) - x) := by
    calc
      x + t • (ω : E) = x + (((t / s) * s) • (ω : E)) := by
          congr 2
          rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
      _ = x + (t / s) • (s • (ω : E)) := by rw [smul_smul]
      _ = x + (t / s) • ((x + s • (ω : E)) - x) := by congr 2; abel_nf
  rw [cra]
  exact hconv
omit [NeZero d] in
private lemma aeiC
    {R : ℝ} (_hR : 0 < R) {u : E → ℝ} (hu : Qh ℝ (⊤ : ℕ∞) u)
    (x : E) (ω : Metric.sphere (0 : E) 1) :
    IntegrableOn
      (fun t : ℝ =>
        (Metric.ball (0 : E) R).indicator (fun y => ‖fderiv ℝ u y‖)
          (x + t • (ω : E)))
      (Set.Ioo (0 : ℝ) (2 * R)) volume := by
  set g : ℝ → ℝ := fun t => ‖fderiv ℝ u (x + t • (ω : E))‖
  set S : Set ℝ := {t : ℝ | ‖x + t • (ω : E)‖ < R}
  have hg_cont : Qi g := by
    have dLs : Qi (fderiv ℝ u) := by
      have h1 : ContDiff ℝ 1 u := hu.of_le (by norm_cast)
      exact h1.continuous_fderiv (by norm_num)
    have aeiD : Qi (fun t : ℝ => x + t • (ω : E)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact continuous_norm.comp (dLs.comp aeiD)
  have aeiE : IntegrableOn g (Set.Icc (0 : ℝ) (2 * R)) volume :=
    (hg_cont.continuousOn.integrableOn_compact
      (isCompact_Icc : Qn (Set.Icc (0 : ℝ) (2 * R))))
  have hS_meas : Qw S := by
    have hcont : Qi fun t : ℝ => ‖x + t • (ω : E)‖ :=
      continuous_norm.comp (continuous_const.add (continuous_id.smul continuous_const))
    exact (measurableSet_Iio).preimage hcont.measurable
  have aeiF : IntegrableOn (S.indicator g) (Set.Icc (0 : ℝ) (2 * R)) volume :=
    aeiE.indicator hS_meas
  have hsubset : Set.Ioo (0 : ℝ) (2 * R) ⊆ Set.Icc (0 : ℝ) (2 * R) := by
    intro t ht
    exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  refine (aeiF.mono_set hsubset).congr_fun ?_ measurableSet_Ioo
  intro t ht
  by_cases hmem : ‖x + t • (ω : E)‖ < R
  · simp [g, S, hmem, Metric.mem_ball, dist_zero_right]
  · simp [g, S, hmem, Metric.mem_ball, dist_zero_right]
omit [NeZero d] in
private theorem aeiG
    {R : ℝ} (_hR : 0 < R) {F : E → ℝ}
    (hF : IntegrableOn F (Metric.ball (0 : E) R) volume) :
    Integrable
      (fun ω : Metric.sphere (0 : E) 1 =>
        ∫ r in Set.Ioo (0 : ℝ) R, r ^ (d - 1 : ℕ) • F (r • (ω : E)) ∂volume)
      ((volume : Measure E).toSphere) := by
  set G : E → ℝ := (Metric.ball (0 : E) R).indicator F
  set σ := (volume : Measure E).toSphere
  set n := Module.finrank ℝ E - 1
  set ρ := Measure.volumeIoiPow n
  have nDu : Integrable (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
      G (p.2.1 • (p.1 : E))) (σ.prod ρ) :=
    scO hF
  have hOuter : Integrable
      (fun ω : Metric.sphere (0 : E) 1 =>
        ∫ r : Set.Ioi (0 : ℝ), G (r.1 • (ω : E)) ∂ρ) σ := by
    simpa [σ, ρ] using nDu.integral_prod_left
  refine hOuter.congr ?_
  filter_upwards with ω
  simp only [ρ, Measure.volumeIoiPow]
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_subtype_coe.pow_const _).ennreal_ofReal)
    (by filter_upwards with ⟨r, hr⟩; exact ENNReal.ofReal_lt_top)]
  have h5b : ∫ r : Set.Ioi (0 : ℝ),
      (ENNReal.ofReal (r.1 ^ n)).toReal • G (r.1 • (ω : E))
      ∂(Measure.comap Subtype.val volume) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ n • G (r • (ω : E)) ∂volume := by
    have : (fun (r : Set.Ioi (0 : ℝ)) =>
        (ENNReal.ofReal (r.1 ^ n)).toReal • G (r.1 • (ω : E))) =
        (fun (r : Set.Ioi (0 : ℝ)) => r.1 ^ n • G (r.1 • (ω : E))) := by
      ext ⟨r, hr⟩
      rw [ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    rw [this]
    exact integral_subtype_comap (α := ℝ) measurableSet_Ioi
      (fun r => r ^ n • G (r • (ω : E)))
  rw [h5b]
  have hfin : n = d - 1 := by simp [n]
  rw [show (∫ r in Set.Ioo (0 : ℝ) R, r ^ (d - 1 : ℕ) • F (r • (ω : E))) =
    ∫ r in Set.Ioi (0 : ℝ),
      (Set.Ioo (0 : ℝ) R).indicator (fun r => r ^ (d - 1 : ℕ) • F (r • (ω : E))) r from by
    rw [setIntegral_indicator measurableSet_Ioo,
      show Set.Ioi (0 : ℝ) ∩ Set.Ioo 0 R = Set.Ioo 0 R from
        Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  rw [hfin]
  have hr_pos : 0 < r := hr
  have elN : ‖(ω : E)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using ω.2
  simp only [G, Set.indicator, Metric.mem_ball, dist_zero_right, Set.mem_Ioo, hr_pos, true_and,
    smul_eq_mul]
  rw [norm_smul, Real.norm_of_nonneg hr_pos.le, elN, mul_one]
  by_cases hlt : r < R
  · simp [hlt]
  · simp [hlt]
private theorem aeiH
    {R : ℝ} (hR : 0 < R) {f : E → ℝ}
    (hf : IntegrableOn (fun z => f z * ‖z‖ ^ (1 - (d : ℝ))) (Metric.ball (0 : E) R) volume) :
    Integrable
      (fun ω : Metric.sphere (0 : E) 1 =>
        ∫ s in Set.Ioo (0 : ℝ) R, f (s • (ω : E)) ∂volume)
      ((volume : Measure E).toSphere) := by
  have hbase := aeiG
    (d := d) (R := R) hR
    (F := fun z => f z * ‖z‖ ^ (1 - (d : ℝ))) hf
  refine hbase.congr ?_
  filter_upwards with ω
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hr_pos : 0 < r := hr.1
  have elN : ‖(ω : E)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using ω.2
  simp only [smul_eq_mul]
  rw [norm_smul, Real.norm_of_nonneg hr_pos.le, elN, mul_one]
  have nDw : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have nDx : (r : ℝ) ^ (d - 1 : ℕ) * r ^ (1 - (d : ℝ)) = 1 := by
    rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub nDw, ← Real.rpow_add hr_pos]
    norm_num
  rw [mul_comm (f (r • (ω : E))) _, ← mul_assoc, nDx, one_mul]
private theorem aeiI
    {R : ℝ} (hR : 0 < R) {x : E} (_hx : x ∈ Metric.ball (0 : E) R)
    {f : E → ℝ} (hf : IntegrableOn (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ)))
      (Metric.ball (0 : E) R) volume) :
    Integrable
      (fun ω : Metric.sphere (0 : E) 1 =>
        ∫ s in Set.Ioo (0 : ℝ) (2 * R),
          (Metric.ball (0 : E) R).indicator (fun y => f y) (x + s • (ω : E)) ∂volume)
      ((volume : Measure E).toSphere) := by
  set B := Metric.ball (0 : E) R
  set g : E → ℝ := fun z => B.indicator (fun y => f y) (x + z)
  have hg_int :
      IntegrableOn (fun z => g z * ‖z‖ ^ (1 - (d : ℝ)))
        (Metric.ball (0 : E) (2 * R)) volume := by
    have heq : (fun z => g z * ‖z‖ ^ (1 - (d : ℝ))) =ᵐ[volume.restrict (Metric.ball 0 (2 * R))]
        (fun z => B.indicator (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ))) (x + z)) := by
      filter_upwards with z
      simp only [g, Set.indicator]
      split_ifs with h
      · congr 1
        congr 1
        show ‖z‖ = ‖(x + z) - x‖
        abel_nf
      · simp
    rw [IntegrableOn, integrable_congr heq]
    apply Integrable.integrableOn
    set F := B.indicator (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ)))
    have hF_int : Integrable F volume := (integrable_indicator_iff measurableSet_ball).mpr hf
    rw [show (fun z => F (x + z)) = F ∘ (· + x) from by ext z; rw [add_comm]; rfl]
    exact (measurePreserving_add_right volume x).integrable_comp_of_integrable hF_int
  simpa [g, B] using aeiH
    (d := d) (R := 2 * R) (hR := by linarith) (f := g) hg_int
private theorem aeiJ
    {R : ℝ} (hR : 0 < R) {x : E} (hx : x ∈ Metric.ball (0 : E) R)
    {f : E → ℝ} (hf : IntegrableOn f (Metric.ball (0 : E) R) volume) :
    ∫ ω in Set.univ,
      (∫ s in Set.Ioo (0 : ℝ) (2 * R),
        s ^ (d - 1 : ℕ) •
          (Metric.ball (0 : E) R).indicator (fun y => f y) (x + s • (ω : E)) ∂volume)
      ∂(volume : Measure E).toSphere =
    ∫ y in Metric.ball (0 : E) R, f y ∂volume := by
  set B := Metric.ball (0 : E) R
  set g : E → ℝ := fun z => B.indicator (fun y => f y) (x + z)
  have hg_int : IntegrableOn g (Metric.ball (0 : E) (2 * R)) volume := by
    have hF_int : Integrable (B.indicator f) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr hf
    have hcomp : Integrable (fun z => B.indicator f (x + z)) volume := by
      rw [show (fun z => B.indicator f (x + z)) = (B.indicator f) ∘ (· + x) from by
        ext z
        rw [add_comm]
        rfl]
      exact (measurePreserving_add_right volume x).integrable_comp_of_integrable hF_int
    exact hcomp.integrableOn
  have hrad := scP (d := d) (R := 2 * R)
    (show (0 : ℝ) < 2 * R by linarith) (F := g) hg_int
  have hRHS : ∫ z in Metric.ball (0 : E) (2 * R), g z ∂volume =
      ∫ y in B, f y ∂volume := by
    have hx_norm : ‖x‖ < R := by rwa [Metric.mem_ball, dist_zero_right] at hx
    set h : E → ℝ := B.indicator f
    calc ∫ z in Metric.ball (0 : E) (2 * R), h (x + z) ∂volume
        = ∫ z, h (x + z) ∂volume := by
          rw [← integral_indicator measurableSet_ball]
          apply integral_congr_ae
          filter_upwards with z
          simp only [Set.indicator]
          split_ifs with hz
          · rfl
          · simp only [h, Set.indicator]
            split_ifs with hb
            · exfalso
              apply hz
              simp only [B, Metric.mem_ball, dist_zero_right] at hb ⊢
              calc ‖z‖ ≤ ‖x + z‖ + ‖x‖ := by
                    calc ‖z‖ = ‖(x + z) + (-x)‖ := by abel_nf
                      _ ≤ ‖x + z‖ + ‖-x‖ := norm_add_le _ _
                      _ = ‖x + z‖ + ‖x‖ := by rw [norm_neg]
                _ < R + R := add_lt_add hb hx_norm
                _ = 2 * R := by ring
            · rfl
      _ = ∫ y, h y ∂volume := by
          rw [show (fun z => h (x + z)) = (fun z => h (z + x)) from by ext z; rw [add_comm]]
          exact integral_add_right_eq_self _ x
      _ = ∫ y in B, f y ∂volume := by
          exact integral_indicator measurableSet_ball
  calc ∫ ω in Set.univ,
        (∫ s in Set.Ioo (0 : ℝ) (2 * R),
          s ^ (d - 1 : ℕ) • B.indicator (fun y => f y) (x + s • (ω : E)) ∂volume)
        ∂(volume : Measure E).toSphere
      = ∫ ω in Set.univ,
        (∫ s in Set.Ioo (0 : ℝ) (2 * R), s ^ (d - 1 : ℕ) • g (s • (ω : E)) ∂volume)
        ∂(volume : Measure E).toSphere := by rfl
    _ = ∫ z in Metric.ball (0 : E) (2 * R), g z ∂volume := hrad.symm
    _ = ∫ y in B, f y ∂volume := hRHS
theorem aeiK
    {R : ℝ} (_hR : 0 < R) :
    IntegrableOn (fun x : E => ‖x‖ ^ (1 - (d : ℝ)))
      (Metric.ball (0 : E) R) volume := by
  let _ := _hR
  let g : ℝ → ℝ := fun r => if r < R then r ^ (1 - (d : ℝ)) else 0
  have hag : (fun x : E => ‖x‖ ^ (1 - (d : ℝ))) =ᵐ[volume.restrict (Metric.ball (0 : E) R)]
      (g ∘ (‖·‖)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simp only [Function.comp_apply, g, Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [if_pos hx]
  rw [IntegrableOn, integrable_congr hag]
  suffices h : Integrable (fun x : E => g ‖x‖) volume from h.integrableOn
  have h1d : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ E - 1) • g y) (Set.Ioi 0) := by
    have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
    set h_ind : ℝ → ℝ := (Set.Ioo (0 : ℝ) R).indicator (fun _ => (1 : ℝ))
    have heq : Set.EqOn (fun y : ℝ => y ^ (Module.finrank ℝ E - 1) • g y)
        h_ind (Set.Ioi 0) := by
      intro r hr
      simp only [Set.mem_Ioi] at hr
      simp only [g, smul_eq_mul, h_ind, Set.indicator, Set.mem_Ioo]
      split_ifs with h1 h2
      · rw [hfin, ← Real.rpow_natCast r (d - 1),
          Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)),
          ← Real.rpow_add hr]
        norm_num
      · next h2 => exact absurd ⟨hr, h1⟩ h2
      · next h1 h2 => exact absurd h2.2 h1
      · simp [mul_zero]
    have nDe : IntegrableOn h_ind (Set.Ioi 0) := by
      apply Integrable.integrableOn
      exact integrable_indicator_iff measurableSet_Ioo |>.mpr
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    exact nDe.congr_fun heq.symm measurableSet_Ioi
  exact (MeasureTheory.integrable_fun_norm_addHaar (μ := volume) (f := g)).mpr h1d
theorem aehu
    {R : ℝ} (hR : 0 < R)
    {u : E → ℝ} (hu : Qh ℝ (⊤ : ℕ∞) u) (x : E) (hx : x ∈ Metric.ball (0 : E) R) :
    ‖u x - ⨍ y in Metric.ball (0 : E) R, u y ∂volume‖ ≤
    (2 : ℝ) ^ d / ((d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal) *
      ∫ y in Metric.ball (0 : E) R,
        ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := by
  set B := Metric.ball (0 : E) R
  set scR := ⨍ y in B, u y ∂volume
  have h1 : ‖u x - scR‖ ≤ ⨍ y in B, ‖u x - u y‖ ∂volume := by
    have hB_ne : volume B ≠ 0 := by
      simp only [ne_eq, B]
      exact (measure_ball_pos volume 0 hR).ne'
    have kCy : volume B ≠ ⊤ := measure_ball_lt_top.ne
    have hu_int : IntegrableOn u B volume :=
      (hu.continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        Metric.ball_subset_closedBall
    set μ := volume.restrict B
    have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact kCy.lt_top⟩
    have : NeZero μ := ⟨by rwa [ne_eq, Measure.restrict_eq_zero]⟩
    have nDi : u x - scR = ⨍ y, (u x - u y) ∂μ := by
      change u x - ⨍ y, u y ∂μ = ⨍ y, (u x - u y) ∂μ
      rw [average_eq, average_eq,
        integral_sub (integrable_const (u x)) hu_int.integrable,
        integral_const, smul_sub]
      have hne : (μ.real Set.univ) ≠ 0 := by
        rw [measureReal_def, Measure.restrict_apply_univ]
        exact ENNReal.toReal_ne_zero.mpr ⟨hB_ne, kCy⟩
      rw [inv_smul_smul₀ hne]
    rw [nDi]
    change ‖⨍ y, (u x - u y) ∂μ‖ ≤ ⨍ y, ‖u x - u y‖ ∂μ
    simp only [average_eq]
    calc ‖(μ.real Set.univ)⁻¹ • ∫ y, (u x - u y) ∂μ‖
        ≤ ‖(μ.real Set.univ)⁻¹‖ * ‖∫ y, (u x - u y) ∂μ‖ := norm_smul_le _ _
      _ ≤ ‖(μ.real Set.univ)⁻¹‖ * ∫ y, ‖u x - u y‖ ∂μ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
      _ = (μ.real Set.univ)⁻¹ • ∫ y, ‖u x - u y‖ ∂μ := by
          rw [Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg), smul_eq_mul]
  set nDy := (2 : ℝ) ^ d / ((d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal)
  suffices h2 : ⨍ y in B, ‖u x - u y‖ ∂volume ≤
      nDy * ∫ y in B, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume from
    le_trans h1 h2
  have hB_ne : volume B ≠ 0 := by
    simp only [ne_eq, B]; exact (measure_ball_pos volume 0 hR).ne'
  have kCy : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hvol_pos : (0 : ℝ) < (volume B).toReal :=
    ENNReal.toReal_pos hB_ne kCy
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have afHF : (0 : ℝ) < (volume (Metric.ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set g3R := (volume B).toReal
  have aeiL : IntegrableOn (fun y : E => ‖u x - u y‖) B volume := by
    have hcont : Qi (fun y : E => ‖u x - u y‖) :=
      continuous_norm.comp (continuous_const.sub hu.continuous)
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      Metric.ball_subset_closedBall
  have dLs : Qi (fderiv ℝ u) := by
    have h1u : ContDiff ℝ 1 u := hu.of_le (by norm_cast)
    exact h1u.continuous_fderiv (by norm_num)
  have aeiM : Qi (fun y : E => ‖fderiv ℝ u y‖) :=
    continuous_norm.comp dLs
  obtain ⟨C0, hC0⟩ :=
    IsCompact.exists_bound_of_continuousOn (isCompact_closedBall (0 : E) R) aeiM.continuousOn
  set M : ℝ := max C0 0
  have ely : 0 ≤ M := le_max_right _ _
  have aeiN : ∀ y ∈ B, ‖fderiv ℝ u y‖ ≤ M := by
    intro y hy
    have hy' : y ∈ Metric.closedBall (0 : E) R := Metric.ball_subset_closedBall hy
    have hbound := hC0 y hy'
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hbound
    exact hbound.trans (le_max_left _ _)
  have hBsub : B ⊆ Metric.ball x (2 * R) := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    have aeiO : dist x 0 < R := Metric.mem_ball.mp hx
    calc dist y x ≤ dist y 0 + dist 0 x := dist_triangle y 0 x
      _ < R + R := by rw [dist_comm] at aeiO; linarith [Metric.mem_ball.mp hy]
      _ = 2 * R := by ring
  have aeiP : IntegrableOn (fun y : E => ‖y - x‖ ^ (1 - (d : ℝ)))
      (Metric.ball x (2 * R)) volume := by
    have hmp := measurePreserving_add_right (volume : Measure E) x
    have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
    have hpre : (· + x) ⁻¹' Metric.ball x (2 * R) = Metric.ball (0 : E) (2 * R) := by
      ext z
      simp [Metric.mem_ball]
    rw [← hmp.integrableOn_comp_preimage hemb, hpre]
    have h2R : (0 : ℝ) < 2 * R := by linarith
    exact (aeiK (d := d) h2R).congr
      (ae_of_all _ (fun z => by
        change ‖z‖ ^ (1 - (d : ℝ)) = ‖(z + x) - x‖ ^ (1 - (d : ℝ))
        abel_nf))
  have hk : IntegrableOn (fun y : E => ‖y - x‖ ^ (1 - (d : ℝ))) B volume :=
    aeiP.mono_set hBsub
  have hfG : IntegrableOn (fun y : E => ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (d : ℝ))) B volume := by
    rw [IntegrableOn] at hk ⊢
    have arJ : Integrable (fun y : E => M * ‖y - x‖ ^ (1 - (d : ℝ))) (volume.restrict B) :=
      hk.const_mul M
    apply Integrable.mono' arJ
    · have hmeas :
          Measurable (fun y : E => ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (d : ℝ))) := by
          measurability
      exact hmeas.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hk_nonneg : 0 ≤ ‖y - x‖ ^ (1 - (d : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
      have aeiQ : 0 ≤ ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (d : ℝ)) :=
        mul_nonneg (norm_nonneg _) hk_nonneg
      have aeiR : 0 ≤ M * ‖y - x‖ ^ (1 - (d : ℝ)) :=
        mul_nonneg ely hk_nonneg
      simpa [Real.norm_of_nonneg aeiQ, Real.norm_of_nonneg aeiR] using
        (mul_le_mul_of_nonneg_right (aeiN y hy) hk_nonneg)
  have aeiS := aeiI
    (d := d) (R := R) hR (x := x) hx (f := fun y => ‖fderiv ℝ u y‖) hfG
  have aeiT :
      ∫ y in B, ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (d : ℝ)) ∂volume =
      ∫ y in B, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := by
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    simp [norm_sub_rev]
  have aeiU :
      ∫ ω in Set.univ,
        (∫ s in Set.Ioo (0 : ℝ) (2 * R),
          s ^ (d - 1 : ℕ) • B.indicator (fun y => ‖u x - u y‖) (x + s • (ω : E)) ∂volume)
        ∂(volume : Measure E).toSphere
      = ∫ y in B, ‖u x - u y‖ ∂volume := by
    simpa [B] using aeiJ
      (d := d) (R := R) hR (x := x) hx (f := fun y => ‖u x - u y‖) aeiL
  have dB5 :
      ∀ ω : Metric.sphere (0 : E) 1,
        ∫ s in Set.Ioo (0 : ℝ) (2 * R),
          s ^ (d - 1 : ℕ) • B.indicator (fun y => ‖u x - u y‖) (x + s • (ω : E)) ∂volume
        ≤ ((2 * R) ^ d / ↑d) *
          ∫ s in Set.Ioo (0 : ℝ) (2 * R),
            B.indicator (fun y => ‖fderiv ℝ u y‖) (x + s • (ω : E)) ∂volume := by
    intro ω
    set Cω := ∫ s in Set.Ioo (0 : ℝ) (2 * R),
      B.indicator (fun y => ‖fderiv ℝ u y‖) (x + s • (ω : E)) ∂volume
    have aeiV : 0 ≤ Cω := by
      apply integral_nonneg
      intro s
      by_cases c6E : x + s • (ω : E) ∈ B <;> simp [B, c6E]
    have giS :
        IntegrableOn (fun s : ℝ => Cω * s ^ (d - 1 : ℕ))
          (Set.Ioo (0 : ℝ) (2 * R)) volume := by
      have hcont : Qi (fun s : ℝ => Cω * s ^ (d - 1 : ℕ)) :=
        continuous_const.mul (continuous_id.pow _)
      have hsubset : Set.Ioo (0 : ℝ) (2 * R) ⊆ Set.Icc (0 : ℝ) (2 * R) := by
        intro s hs
        exact ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      exact (hcont.continuousOn.integrableOn_compact
        (isCompact_Icc : Qn (Set.Icc (0 : ℝ) (2 * R)))).mono_set hsubset
    have aeiW :
        0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (2 * R))]
          (fun s : ℝ => s ^ (d - 1 : ℕ) • B.indicator (fun y => ‖u x - u y‖)
            (x + s • (ω : E))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      by_cases c6E : x + s • (ω : E) ∈ B
      · simpa [B, c6E, smul_eq_mul] using
          mul_nonneg (pow_nonneg hs.1.le _) (norm_nonneg (u x - u (x + s • (ω : E))))
      · simp [B, c6E, smul_eq_mul]
    have aeiX :
        ∫ s in Set.Ioo (0 : ℝ) (2 * R),
          s ^ (d - 1 : ℕ) • B.indicator (fun y => ‖u x - u y‖) (x + s • (ω : E)) ∂volume
        ≤ ∫ s in Set.Ioo (0 : ℝ) (2 * R), Cω * s ^ (d - 1 : ℕ) ∂volume := by
      apply integral_mono_of_nonneg aeiW giS.integrable
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have dwb : 0 < s := hs.1
      by_cases c6E : x + s • (ω : E) ∈ B
      · have elN : ‖(ω : E)‖ = 1 := by
          simpa only [Metric.mem_sphere, dist_zero_right] using ω.2
        have hnorm : ‖x - (x + s • (ω : E))‖ = s := by
          calc
            ‖x - (x + s • (ω : E))‖ = ‖-(s • (ω : E))‖ := by congr 1; abel_nf
            _ = ‖s • (ω : E)‖ := norm_neg _
            _ = s := by rw [norm_smul, Real.norm_of_nonneg dwb.le, elN, mul_one]
        have hdir : s⁻¹ • ((x + s • (ω : E)) - x) = (ω : E) := by
          calc
            s⁻¹ • ((x + s • (ω : E)) - x) = s⁻¹ • (s • (ω : E)) := by congr 2; abel_nf
            _ = (s⁻¹ * s) • (ω : E) := by rw [smul_smul]
            _ = (ω : E) := by rw [inv_mul_cancel₀ dwb.ne', one_smul]
        have kgG := aeiy
          (d := d) (u := u) hu x (x + s • (ω : E))
        have acW :
            ‖u x - u (x + s • (ω : E))‖ ≤
            ∫ t in (0 : ℝ)..s, ‖fderiv ℝ u (x + t • (ω : E))‖ := by
          calc
            ‖u x - u (x + s • (ω : E))‖
                ≤ ∫ t in (0 : ℝ)..‖x - (x + s • (ω : E))‖,
                    ‖fderiv ℝ u (x + t • (‖x - (x + s • (ω : E))‖⁻¹ • ((x + s • (ω : E)) - x)))‖ :=
                      kgG
            _ = ∫ t in (0 : ℝ)..s, ‖fderiv ℝ u (x + t • (ω : E))‖ := by
                  rw [hnorm]
                  congr with t
                  simp [smul_smul, dwb.ne']
        have aeiY :
            ∫ t in (0 : ℝ)..s, ‖fderiv ℝ u (x + t • (ω : E))‖ =
            ∫ t in (0 : ℝ)..s,
              B.indicator (fun y => ‖fderiv ℝ u y‖) (x + t • (ω : E)) ∂volume := by
          rw [intervalIntegral.integral_of_le dwb.le, intervalIntegral.integral_of_le dwb.le]
          apply setIntegral_congr_fun measurableSet_Ioc
          intro t ht
          have lii : t ∈ Set.Icc (0 : ℝ) s := ⟨le_of_lt ht.1, ht.2⟩
          have hmem := aeiB (d := d) hx c6E dwb lii
          simp [B, hmem]
        have aeiZ : Set.Ioo (0 : ℝ) s ⊆ Set.Ioo (0 : ℝ) (2 * R) := by
          intro t ht
          exact ⟨ht.1, lt_of_lt_of_le ht.2 hs.2.le⟩
        have hmono :
            ∫ t in (0 : ℝ)..s,
              B.indicator (fun y => ‖fderiv ℝ u y‖) (x + t • (ω : E)) ∂volume
            ≤ Cω := by
          rw [intervalIntegral.integral_of_le dwb.le, integral_Ioc_eq_integral_Ioo]
          apply setIntegral_mono_set
            (aeiC (d := d) hR hu x ω)
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            by_cases aei0 : x + t • (ω : E) ∈ B <;> simp [B, aei0]
          · exact aeiZ.eventuallyLE
        have hk_nonneg : 0 ≤ s ^ (d - 1 : ℕ) := pow_nonneg dwb.le _
        have k5G : ‖u x - u (x + s • (ω : E))‖ ≤ Cω := by
          exact acW.trans (by rw [aeiY]; exact hmono)
        have hmul : ‖u x - u (x + s • (ω : E))‖ * s ^ (d - 1 : ℕ) ≤ Cω * s ^ (d - 1 : ℕ) :=
          mul_le_mul_of_nonneg_right k5G hk_nonneg
        simpa [B, c6E, smul_eq_mul, mul_comm] using hmul
      · have : 0 ≤ Cω * s ^ (d - 1 : ℕ) := mul_nonneg aeiV (pow_nonneg dwb.le _)
        simpa [B, c6E, smul_eq_mul] using this
    have aei1 :
        ∫ s in Set.Ioo (0 : ℝ) (2 * R), s ^ (d - 1 : ℕ) ∂volume =
          (2 * R) ^ d / ↑d := by
      have h2R : (0 : ℝ) < 2 * R := by linarith
      calc
        ∫ s in Set.Ioo (0 : ℝ) (2 * R), s ^ (d - 1 : ℕ) ∂volume
            = ∫ s in Set.Ioc (0 : ℝ) (2 * R), s ^ (d - 1 : ℕ) ∂volume := by
                rw [integral_Ioc_eq_integral_Ioo]
        _ = ∫ s in (0 : ℝ)..(2 * R), s ^ (d - 1 : ℕ) := by
              rw [← intervalIntegral.integral_of_le h2R.le]
        _ = ((2 * R) ^ d - 0 ^ d) / ↑d := by
              rw [integral_pow (a := (0 : ℝ)) (b := 2 * R) (n := d - 1)]
              simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)),
                Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))]
        _ = (2 * R) ^ d / ↑d := by
              simp [NeZero.ne d]
    calc
      ∫ s in Set.Ioo (0 : ℝ) (2 * R),
          s ^ (d - 1 : ℕ) • B.indicator (fun y => ‖u x - u y‖) (x + s • (ω : E)) ∂volume
          ≤ ∫ s in Set.Ioo (0 : ℝ) (2 * R), Cω * s ^ (d - 1 : ℕ) ∂volume := aeiX
      _ = Cω * ((2 * R) ^ d / ↑d) := by
            rw [integral_const_mul, aei1]
      _ = ((2 * R) ^ d / ↑d) * Cω := by ring
  have aei2 :
      0 ≤ᵐ[(volume : Measure E).toSphere]
        (fun ω : Metric.sphere (0 : E) 1 =>
          ∫ s in Set.Ioo (0 : ℝ) (2 * R),
            s ^ (d - 1 : ℕ) • B.indicator (fun y => ‖u x - u y‖) (x + s • (ω : E)) ∂volume) := by
    filter_upwards with ω
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_nonneg
    intro s
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) (2 * R)
    · by_cases c6E : x + s • (ω : E) ∈ B
      · simpa [hs, B, c6E, smul_eq_mul] using
          mul_nonneg (pow_nonneg hs.1.le _) (norm_nonneg (u x - u (x + s • (ω : E))))
      · simp [hs, B, c6E, smul_eq_mul]
    · simp [hs]
  have aei3 :
      ∫ ω in Set.univ,
        (∫ s in Set.Ioo (0 : ℝ) (2 * R),
          s ^ (d - 1 : ℕ) • B.indicator (fun y => ‖u x - u y‖) (x + s • (ω : E)) ∂volume)
        ∂(volume : Measure E).toSphere
      ≤
      ∫ ω in Set.univ,
        (((2 * R) ^ d / ↑d) *
          ∫ s in Set.Ioo (0 : ℝ) (2 * R),
            B.indicator (fun y => ‖fderiv ℝ u y‖) (x + s • (ω : E)) ∂volume)
        ∂(volume : Measure E).toSphere := by
    simpa [setIntegral_univ] using integral_mono_of_nonneg aei2
      (aeiS.const_mul ((2 * R) ^ d / ↑d))
      (ae_of_all _ dB5)
  have aei4 :
      ∫ ω in Set.univ,
        (∫ s in Set.Ioo (0 : ℝ) (2 * R),
          B.indicator (fun y => ‖fderiv ℝ u y‖) (x + s • (ω : E)) ∂volume)
        ∂(volume : Measure E).toSphere
      = ∫ y in B, ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (d : ℝ)) ∂volume := by
    simpa [B] using aeiA
      (d := d) (R := R) hR (x := x) hx (f := fun y => ‖fderiv ℝ u y‖) hfG
  have aei5 : ∫ y in B, ‖u x - u y‖ ∂volume ≤
      ((2 * R) ^ d / ↑d) *
        ∫ y in B, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := by
    calc
      ∫ y in B, ‖u x - u y‖ ∂volume
          = ∫ ω in Set.univ,
              (∫ s in Set.Ioo (0 : ℝ) (2 * R),
                s ^ (d - 1 : ℕ) • B.indicator (fun y => ‖u x - u y‖) (x + s • (ω : E)) ∂volume)
              ∂(volume : Measure E).toSphere := by
                symm
                exact aeiU
      _ ≤ ∫ ω in Set.univ,
            (((2 * R) ^ d / ↑d) *
              ∫ s in Set.Ioo (0 : ℝ) (2 * R),
                B.indicator (fun y => ‖fderiv ℝ u y‖) (x + s • (ω : E)) ∂volume)
            ∂(volume : Measure E).toSphere := aei3
      _ = ((2 * R) ^ d / ↑d) *
            ∫ ω in Set.univ,
              (∫ s in Set.Ioo (0 : ℝ) (2 * R),
                B.indicator (fun y => ‖fderiv ℝ u y‖) (x + s • (ω : E)) ∂volume)
              ∂(volume : Measure E).toSphere := by
                rw [integral_const_mul]
      _ = ((2 * R) ^ d / ↑d) *
            ∫ y in B, ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (d : ℝ)) ∂volume := by
                rw [aei4]
      _ = ((2 * R) ^ d / ↑d) *
            ∫ y in B, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := by
                rw [aeiT]
  have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have aei6 : g3R = (volume (Metric.ball (0 : E) 1)).toReal * R ^ d := by
    simp only [g3R, B]
    rw [MeasureTheory.Measure.addHaar_ball_of_pos _ _ hR]
    rw [ENNReal.toReal_mul, hfin, ENNReal.toReal_ofReal (pow_nonneg hR.le d)]
    ring
  have aei7 : ⨍ y in B, ‖u x - u y‖ ∂volume =
      g3R⁻¹ * ∫ y in B, ‖u x - u y‖ ∂volume := by
    change _ = (volume B).toReal⁻¹ * _
    rw [average_eq, smul_eq_mul, measureReal_restrict_apply_univ, measureReal_def]
  rw [aei7]
  calc g3R⁻¹ * ∫ y in B, ‖u x - u y‖ ∂volume
      ≤ g3R⁻¹ * (((2 * R) ^ d / ↑d) *
          ∫ y in B, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hvol_pos.le)
        exact aei5
    _ = (g3R⁻¹ * ((2 * R) ^ d / ↑d)) *
          ∫ y in B, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := by ring
    _ = nDy * ∫ y in B, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := by
        congr 1
        simp only [nDy, aei6, mul_pow]
        field_simp
end Poincare.Analysis.Sobolev.Weak
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Filter Topology Function
open scoped Pointwise
namespace Poincare.Analysis.Sobolev.Weak
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
def aaK (i : Fin d) (g f : E → ℝ) (Ω : Set E) : Prop :=
  ∀ φ : E → ℝ,
    Qh ℝ (⊤ : ℕ∞) φ →
    Qo φ →
    tsupport φ ⊆ Ω →
    ∫ x in Ω, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      -∫ x in Ω, g x * φ x
def aekf (G : E → E) (f : E → ℝ) (Ω : Set E) : Prop :=
  ∀ i : Fin d, aaK i (fun x => G x i) f Ω
omit [NeZero d] in
theorem aaK.ae_eq {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin d} {g₁ g₂ f : E → ℝ}
    (h1 : aaK i g₁ f Ω) (h2 : aaK i g₂ f Ω)
    (hg₁ : LocallyIntegrable g₁ (volume.restrict Ω))
    (hg₂ : LocallyIntegrable g₂ (volume.restrict Ω)) :
    g₁ =ᵐ[volume.restrict Ω] g₂ := by
  suffices h : ∀ᵐ x ∂(volume.restrict Ω), (g₁ - g₂) x = 0 by
    filter_upwards [h] with x hx
    simp only [sub_eq_zero, Pi.sub_apply] at hx
    exact hx
  rw [ae_restrict_iff' hΩ.measurableSet]
  apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hΩ
  · exact locallyIntegrableOn_of_locallyIntegrable_restrict (hg₁.sub hg₂)
  · intro φ hφ aBu nD2
    have eq1 := h1 φ hφ aBu nD2
    have eq2 := h2 φ hφ aBu nD2
    have h_eq : ∫ x in Ω, g₁ x * φ x = ∫ x in Ω, g₂ x * φ x := by
      linarith
    have h_zero : ∀ x, x ∉ Ω → φ x • (g₁ - g₂) x = 0 := by
      intro x hx
      have hφx : φ x = 0 := by
        by_contra h
        exact hx (nD2 (subset_tsupport _ h))
      simp [hφx]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_zero]
    simp_rw [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub]
    · simp_rw [mul_comm (φ _)]
      linarith
    · have : Integrable (fun x => φ x • g₁ x) (volume.restrict Ω) :=
        hg₁.integrable_smul_left_of_hasCompactSupport hφ.continuous aBu
      simpa [smul_eq_mul] using this
    · have : Integrable (fun x => φ x • g₂ x) (volume.restrict Ω) :=
        hg₂.integrable_smul_left_of_hasCompactSupport hφ.continuous aBu
      simpa [smul_eq_mul] using this
omit [NeZero d] in
theorem aaK.of_contDiff {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin d} {f : E → ℝ} (hf : Qh ℝ 1 f) :
    aaK i (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) f Ω := by
  let _ := hΩ
  intro φ hφ aBu buH
  let v := EuclideanSpace.single i (1 : ℝ)
  have aekg : tsupport (fun x => (fderiv ℝ φ x) v) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ v).trans buH
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have c6B : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hf_cont : Qi f := hf_diff.continuous
  have hφ_cont : Qi φ := c6B.continuous
  have aekh : Qi (fun x => (fderiv ℝ φ x) v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have aeki : Qi (fun x => (fderiv ℝ f x) v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have aekj : Qo (fun x => (fderiv ℝ φ x) v) :=
    aBu.fderiv_apply (𝕜 := ℝ) v
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((aeki.mul hφ_cont).integrable_of_hasCompactSupport aBu.mul_left)
      ((hf_cont.mul aekh).integrable_of_hasCompactSupport aekj.mul_left)
      ((hf_cont.mul hφ_cont).integrable_of_hasCompactSupport aBu.mul_left)
      (fun x _ => hf_diff x) (fun x _ => c6B x)
  · intro x hx
    have : x ∉ tsupport φ := fun h => hx (buH h)
    simp only [mul_eq_zero]
    right
    by_contra hf'
    exact this (subset_tsupport φ (mem_support.mpr hf'))
  · intro x hx
    have : x ∉ tsupport (fun x => (fderiv ℝ φ x) v) := fun h => hx (aekg h)
    simp only [mul_eq_zero]
    right
    by_contra hf'
    exact this (subset_tsupport _ (mem_support.mpr hf'))
omit [NeZero d] in
theorem aaK.bVZ {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin d} {g f η : E → ℝ}
    (hf : aaK i g f Ω)
    (hη : Qh ℝ (⊤ : ℕ∞) η)
    (hf_int : LocallyIntegrable f (volume.restrict Ω))
    (hg_int : LocallyIntegrable g (volume.restrict Ω)) :
    aaK i
      (fun x => η x * g x + (fderiv ℝ η x) (EuclideanSpace.single i 1) * f x)
      (fun x => η x * f x) Ω := by
  let _ := hΩ
  intro φ aBv aBu buH
  have aekk : Qh ℝ (⊤ : ℕ∞) (fun x => η x * φ x) := hη.mul aBv
  have sc2 : Qo (fun x => η x * φ x) := aBu.mul_left
  have aekl : tsupport (fun x => η x * φ x) ⊆ Ω :=
    (tsupport_smul_subset_right η φ).trans buH
  have jax : Differentiable ℝ η := hη.differentiable (by simp)
  have c6B : Differentiable ℝ φ := aBv.differentiable (by simp)
  let ei : E := EuclideanSpace.single i (1 : ℝ)
  have aekm : ∀ x : E, (fderiv ℝ (fun y => η y * φ y) x) ei =
      η x * (fderiv ℝ φ x) ei + φ x * (fderiv ℝ η x) ei := by
    intro x
    rw [fderiv_fun_mul jax.differentiableAt c6B.differentiableAt]
    simp [add_apply, smul_apply, smul_eq_mul]
  have key :
      ∫ x in Ω, f x * (η x * (fderiv ℝ φ x) ei + φ x * (fderiv ℝ η x) ei) =
        -∫ x in Ω, g x * (η x * φ x) := by
    simpa [aekm, ei] using hf (fun x => η x * φ x) aekk sc2 aekl
  have aekn : Qi (fun x => (fderiv ℝ η x) ei) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have aeko : Qi (fun x => (fderiv ℝ φ x) ei) :=
    (aBv.continuous_fderiv (by simp)).clm_apply continuous_const
  have aekp : Qo (fun x => (fderiv ℝ φ x) ei) :=
    aBu.fderiv_apply (𝕜 := ℝ) ei
  have sc3 :
      Integrable (fun x => f x * (φ x * (fderiv ℝ η x) ei)) (volume.restrict Ω) := by
    have h := hf_int.integrable_smul_right_of_hasCompactSupport
      (aBv.continuous.mul aekn) aBu.smul_right
    simpa [smul_eq_mul] using h
  have aekq :
      Integrable (fun x => f x * (η x * (fderiv ℝ φ x) ei)) (volume.restrict Ω) := by
    have h := hf_int.integrable_smul_right_of_hasCompactSupport
      (hη.continuous.mul aeko) aekp.mul_left
    simpa [smul_eq_mul] using h
  have aekr : Integrable (fun x => g x * (η x * φ x)) (volume.restrict Ω) := by
    have h := hg_int.integrable_smul_right_of_hasCompactSupport
      (hη.continuous.mul aBv.continuous) sc2
    simpa [smul_eq_mul] using h
  have key2 :
      ∫ x in Ω, f x * (η x * (fderiv ℝ φ x) ei) + f x * (φ x * (fderiv ℝ η x) ei) =
        -∫ x in Ω, g x * (η x * φ x) := by
    simp_rw [← mul_add] at key ⊢
    exact key
  rw [integral_add aekq sc3] at key2
  change ∫ x in Ω, η x * f x * (fderiv ℝ φ x) ei =
    -∫ x in Ω, (η x * g x + (fderiv ℝ η x) ei * f x) * φ x
  have aeks :
      (fun x => (η x * g x + (fderiv ℝ η x) ei * f x) * φ x) =
        (fun x => g x * (η x * φ x) + f x * (φ x * (fderiv ℝ η x) ei)) := by
    ext x
    ring
  simp_rw [aeks]
  rw [integral_add aekr sc3, neg_add]
  have aekt :
      (fun x => η x * f x * (fderiv ℝ φ x) ei) =
        (fun x => f x * (η x * (fderiv ℝ φ x) ei)) := by
    ext x
    ring
  simp_rw [aekt]
  linarith
omit [NeZero d] in
theorem aaK.restrict {Ω Ω' : Set E}
    (hΩ' : IsOpen Ω') (h_sub : Ω' ⊆ Ω)
    {i : Fin d} {g f : E → ℝ}
    (hf : aaK i g f Ω) :
    aaK i g f Ω' := by
  let _ := hΩ'
  intro φ aBv bNZ aBu
  have aeku : tsupport φ ⊆ Ω := aBu.trans h_sub
  have key := hf φ aBv bNZ aeku
  have h1 : ∀ x, x ∉ Ω' → f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    have nBZ : x ∉ tsupport φ := fun h => hx (aBu h)
    have hφ_eq : φ =ᶠ[𝓝 x] 0 :=
      (isClosed_tsupport (f := φ)).isOpen_compl.eventually_mem nBZ |>.mono
        (fun y hy => image_eq_zero_of_notMem_tsupport hy)
    rw [Filter.EventuallyEq.fderiv_eq hφ_eq]
    simp
  have h2 : ∀ x, x ∉ Ω' → g x * φ x = 0 := by
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport (fun h => hx (aBu h))]
  have h3 : ∀ x, x ∉ Ω → f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 :=
    fun x hx => h1 x (fun h => hx (h_sub h))
  have h4 : ∀ x, x ∉ Ω → g x * φ x = 0 :=
    fun x hx => h2 x (fun h => hx (h_sub h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
    setIntegral_eq_integral_of_forall_compl_eq_zero h2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h3,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h4,
    key]
omit [NeZero d] in
private lemma sc4
    {μ : Measure E} {f : E → ℝ} {g : ℕ → E → ℝ} {p q : ℝ}
    (hpq : p⁻¹ + q⁻¹ = 1) (hp : 1 < p) (hq : 1 < q)
    (hf : MemLp f (ENNReal.ofReal q) μ)
    (hg : ∀ n, MemLp (g n) (ENNReal.ofReal p) μ)
    (hlim : Tendsto (fun n => eLpNorm (g n) (ENNReal.ofReal p) μ) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x, f x * g n x ∂μ) atTop (nhds 0) := by
  have ja4 : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, hpq⟩
  let C : ℝ := MeasureTheory.lpNorm f (ENNReal.ofReal q) μ
  have hlim' : Tendsto (fun n => MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ) atTop
    (nhds 0) := by
    have aekv :
        Tendsto (fun n => (eLpNorm (g n) (ENNReal.ofReal p) μ).toReal) atTop (nhds 0) :=
      (ENNReal.tendsto_toReal_zero_iff (fun n => (hg n).eLpNorm_ne_top)).2 hlim
    have hEq :
        (fun n => (eLpNorm (g n) (ENNReal.ofReal p) μ).toReal) =
          (fun n => MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ) := by
      funext n
      simpa using
        (MeasureTheory.toReal_eLpNorm
          (μ := μ) (p := ENNReal.ofReal p) (f := g n) (hg n).aestronglyMeasurable)
    simpa [hEq] using aekv
  have hbound :
      ∀ n, |∫ x, f x * g n x ∂μ| ≤ C * MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ := by
    intro n
    have h_int :
        |∫ x, f x * g n x ∂μ| ≤ ∫ x, ‖f x‖ * ‖g n x‖ ∂μ := by
      calc
        |∫ x, f x * g n x ∂μ| = ‖∫ x, f x * g n x ∂μ‖ := by rw [Real.norm_eq_abs]
        _ ≤ ∫ x, ‖f x * g n x‖ ∂μ := by
          simpa using norm_integral_le_integral_norm (μ := μ) (f := fun x => f x * g n x)
        _ = ∫ x, ‖f x‖ * ‖g n x‖ ∂μ := by simp_rw [norm_mul]
    have ja5 :=
      MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
        (μ := μ) (f := f) (g := g n) (p := q) (q := p) ja4.symm hf (hg n)
    have hp0 : ENNReal.ofReal p ≠ 0 := by
      intro hp0'
      have : p ≤ 0 := by simpa [ENNReal.ofReal_eq_zero] using hp0'
      linarith
    have hq0 : ENNReal.ofReal q ≠ 0 := by
      intro dmQ
      have : q ≤ 0 := by simpa [ENNReal.ofReal_eq_zero] using dmQ
      linarith
    have aekw :
        MeasureTheory.lpNorm f (ENNReal.ofReal q) μ =
          (∫ x, ‖f x‖ ^ q ∂μ) ^ q⁻¹ := by
      simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using
        (MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
          (μ := μ) (p := ENNReal.ofReal q) (f := f) hq0 (by simp) hf.aestronglyMeasurable)
    have aekx :
        MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ =
          (∫ x, ‖g n x‖ ^ p ∂μ) ^ p⁻¹ := by
      simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using
        (MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
          (μ := μ) (p := ENNReal.ofReal p) (f := g n) hp0 (by simp) (hg n).aestronglyMeasurable)
    calc
      |∫ x, f x * g n x ∂μ| ≤ ∫ x, ‖f x‖ * ‖g n x‖ ∂μ := h_int
      _ ≤ C * MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ := by
        simpa [C, aekw, aekx, mul_comm, mul_left_comm, mul_assoc] using ja5
  have ecS :
      Tendsto (fun n => C * MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ) atTop (nhds 0) := by
    simpa using Tendsto.const_mul C hlim'
  have h_abs :
      Tendsto (fun n => |∫ x, f x * g n x ∂μ|) atTop (nhds 0) :=
    squeeze_zero (fun n => abs_nonneg _) hbound ecS
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h_abs
omit [NeZero d] in
theorem aaK.nD3
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {i : Fin d} {f g : E → ℝ} {ψ : ℕ → E → ℝ} {gψ : ℕ → E → ℝ}
    (d1N : MemLp f (ENNReal.ofReal p) (volume.restrict Ω))
    (hg_memLp : MemLp g (ENNReal.ofReal p) (volume.restrict Ω))
    (aeky : ∀ n, aaK i (gψ n) (ψ n) Ω)
    (sc5 : ∀ n, MemLp (fun x => ψ n x - f x) (ENNReal.ofReal p) (volume.restrict Ω))
    (aekz :
      Tendsto (fun n => eLpNorm (fun x => ψ n x - f x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0))
    (sc6 : ∀ n, MemLp (fun x => gψ n x - g x) (ENNReal.ofReal p) (volume.restrict Ω))
    (aekA :
      Tendsto (fun n => eLpNorm (fun x => gψ n x - g x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0)) :
    aaK i g f Ω := by
  let _ := hΩ
  intro φ hφ aBu buH
  let μ : Measure E := volume.restrict Ω
  let dφ : E → ℝ := fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)
  let q : ℝ := Real.conjExponent p
  have ja4 : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hpq : p⁻¹ + q⁻¹ = 1 := (Real.holderConjugate_iff.mp ja4).2
  have hq : 1 < q := (Real.holderConjugate_iff.mp ja4.symm).1
  let : (ENNReal.ofReal p).HolderTriple (ENNReal.ofReal q) 1 :=
    ENNReal.HolderConjugate.of_toReal <| by
      simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p),
        ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using ja4
  have nD4 : MemLp dφ (ENNReal.ofReal q) μ := by
    have hcont : Qi dφ := by
      simpa [dφ] using
        ((hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
          continuous_const)
    have bxj : Qo dφ := by
      simpa [dφ] using aBu.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
    exact (hcont.memLp_of_hasCompactSupport bxj).restrict _
  have elR : MemLp φ (ENNReal.ofReal q) μ :=
    (hφ.continuous.memLp_of_hasCompactSupport aBu).restrict _
  have aekB :
      Tendsto (fun n => ∫ x, dφ x * (ψ n x - f x) ∂μ) atTop (nhds 0) :=
    sc4 hpq hp hq nD4 sc5 aekz
  have aekC :
      Tendsto (fun n => ∫ x, φ x * (gψ n x - g x) ∂μ) atTop (nhds 0) :=
    sc4 hpq hp hq elR sc6 aekA
  have aekD :
      Tendsto (fun n => ∫ x in Ω, ψ n x * dφ x)
        atTop (nhds (∫ x in Ω, f x * dφ x)) := by
    have h_eq :
        (fun n => ∫ x in Ω, ψ n x * dφ x) =
          fun n => (∫ x in Ω, f x * dφ x) + ∫ x, dφ x * (ψ n x - f x) ∂μ := by
      funext n
      have hfi : Integrable (fun x => f x * dφ x) μ := by
        exact (nD4.integrable_mul d1N).congr <|
          Filter.Eventually.of_forall fun x => by simp [mul_comm]
      have hdi : Integrable (fun x => dφ x * (ψ n x - f x)) μ :=
        nD4.integrable_mul (sc5 n)
      calc
        ∫ x in Ω, ψ n x * dφ x
            = ∫ x, (f x * dφ x) + dφ x * (ψ n x - f x) ∂μ := by
                congr with x
                ring
        _ = (∫ x, f x * dφ x ∂μ) + ∫ x, dφ x * (ψ n x - f x) ∂μ :=
              integral_add hfi hdi
    rw [h_eq]
    simpa [μ] using Tendsto.const_add _ aekB
  have aekE :
      Tendsto (fun n => -∫ x in Ω, gψ n x * φ x)
        atTop (nhds (-∫ x in Ω, g x * φ x)) := by
    have h_eq :
        (fun n => -∫ x in Ω, gψ n x * φ x) =
          fun n => -(∫ x in Ω, g x * φ x) - ∫ x, φ x * (gψ n x - g x) ∂μ := by
      funext n
      have hgi : Integrable (fun x => g x * φ x) μ := by
        exact (elR.integrable_mul hg_memLp).congr <|
          Filter.Eventually.of_forall fun x => by simp [mul_comm]
      have hdi : Integrable (fun x => φ x * (gψ n x - g x)) μ :=
        elR.integrable_mul (sc6 n)
      have : ∫ x, gψ n x * φ x ∂μ =
          (∫ x, g x * φ x ∂μ) + ∫ x, φ x * (gψ n x - g x) ∂μ := by
        calc
          ∫ x, gψ n x * φ x ∂μ
              = ∫ x, (g x * φ x) + φ x * (gψ n x - g x) ∂μ := by
                  congr with x
                  ring
          _ = (∫ x, g x * φ x ∂μ) + ∫ x, φ x * (gψ n x - g x) ∂μ :=
                integral_add hgi hdi
      linarith
    have kBN :
        Tendsto
          (fun n => -(∫ x, g x * φ x ∂μ) - ∫ x, φ x * (gψ n x - g x) ∂μ)
          atTop (nhds (-(∫ x, g x * φ x ∂μ) - 0)) :=
      Tendsto.const_sub _ aekC
    simpa [μ, h_eq] using kBN
  have aekF :
      ∀ n,
        ∫ x in Ω, ψ n x * dφ x = -∫ x in Ω, gψ n x * φ x := by
    intro n
    exact aeky n φ hφ aBu buH
  have aekG :
      Tendsto (fun n => ∫ x in Ω, ψ n x * dφ x)
        atTop (nhds (-∫ x in Ω, g x * φ x)) := by
    simpa [aekF] using aekE
  exact tendsto_nhds_unique aekD aekG
end Poincare.Analysis.Sobolev.Weak
end
end
section
open MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
namespace Poincare.Analysis.bkf
noncomputable def jcA (t x : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-x ^ 2 / (4 * t))
theorem aeMe {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    jcA t x = gaussianPDFReal 0 ⟨2 * t, by positivity⟩ x := by
  change (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-x ^ 2 / (4 * t)) =
    (Real.sqrt (2 * Real.pi * (2 * t)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (2 * t)))
  congr 3 <;> ring
theorem aeMf {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Qq (jcA t) (-x / (2 * t) * jcA t x) x := by
  have h := (((hasDerivAt_id x).pow 2).neg.div_const (4 * t)).exp.const_mul
    (Real.sqrt (4 * Real.pi * t))⁻¹
  convert! h using 1
  simp only [jcA, id_eq, Nat.cast_ofNat, mul_one, Pi.neg_apply,
    Pi.pow_apply]
  field_simp
  ring
end Poincare.Analysis.bkf
end
section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace Poincare.Analysis
variable {X : Type*} [Qd X] {μ : Measure X} {d : X → ℝ}
theorem aeMp
    (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x)
    {n : ℕ} {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hvol : ∀ m : ℕ, μ {x | d x < (m : ℝ) + 1} ≤
      ENNReal.ofReal (C * ((m : ℝ) + 1) ^ n)) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-a * (d x) ^ 2)) ∂μ ≤
      ENNReal.ofReal (C * edM n a) := by
  let f : ℕ → X → ℝ≥0∞ := fun m => {x | d x < (m : ℝ) + 1}.indicator
    (fun _ => ENNReal.ofReal (Real.exp (-a * (m : ℝ) ^ 2)))
  have hmeas (m : ℕ) : Measurable (f m) :=
    measurable_const.indicator (measurableSet_lt hd measurable_const)
  have hbound (x : X) : ENNReal.ofReal (Real.exp (-a * (d x) ^ 2)) ≤ ∑' m, f m x := by
    apply le_trans _ (ENNReal.le_tsum (⌊d x⌋₊))
    dsimp only [f]
    rw [indicator_of_mem (s := {y | d y < (⌊d x⌋₊ : ℝ) + 1})
      (Nat.lt_floor_add_one (d x))]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left
      (sq_le_sq₀ (by positivity) (hd0 x) |>.mpr (Nat.floor_le (hd0 x))) (by linarith)
  calc
    (∫⁻ x, ENNReal.ofReal (Real.exp (-a * (d x) ^ 2)) ∂μ) ≤ ∫⁻ x, ∑' m, f m x ∂μ :=
      lintegral_mono hbound
    _ = ∑' m, ∫⁻ x, f m x ∂μ := lintegral_tsum (fun m => (hmeas m).aemeasurable)
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (Real.exp (-a * (m : ℝ) ^ 2)) *
        ENNReal.ofReal (C * ((m : ℝ) + 1) ^ n) := by
      apply ENNReal.tsum_le_tsum
      intro m
      rw [lintegral_indicator (measurableSet_lt hd measurable_const)]
      simp only [lintegral_const, Measure.restrict_apply_univ]
      gcongr
      exact hvol m
    _ = ENNReal.ofReal (C * edM n a) := by
      simp_rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)]
      · congr 1
        rw [edM, ← tsum_mul_left]
        apply tsum_congr
        intro m
        ring
      · convert! (aeMq n ha).mul_left C using 1
        ext m
        ring
theorem p4x
    (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x)
    {n : ℕ} {a C R : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hvol : ∀ m : ℕ, μ {x | d x < (m : ℝ) + 1} ≤
      ENNReal.ofReal (C * ((m : ℝ) + 1) ^ n)) :
    ∫⁻ x in {x | R ≤ d x}, ENNReal.ofReal (Real.exp (-a * (d x) ^ 2)) ∂μ ≤
      ENNReal.ofReal (Real.exp (-a / 2 * R ^ 2) * (C * edM n (a / 2))) := by
  rw [← lintegral_indicator (measurableSet_le measurable_const hd)]
  calc
    (∫⁻ x, {x | R ≤ d x}.indicator
        (fun x => ENNReal.ofReal (Real.exp (-a * (d x) ^ 2))) x ∂μ) ≤
        ∫⁻ x, ENNReal.ofReal (Real.exp (-a / 2 * R ^ 2)) *
          ENNReal.ofReal (Real.exp (-(a / 2) * (d x) ^ 2)) ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      by_cases hx : R ≤ d x
      · rw [indicator_of_mem (s := {x | R ≤ d x}) hx,
          ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hs : R ^ 2 ≤ (d x) ^ 2 := (sq_le_sq₀ hR (hd0 x)).mpr hx
        nlinarith
      · rw [indicator_of_notMem (s := {x | R ≤ d x}) hx]
        exact zero_le
    _ = ENNReal.ofReal (Real.exp (-a / 2 * R ^ 2)) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (-(a / 2) * (d x) ^ 2)) ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (-a / 2 * R ^ 2)) *
        ENNReal.ofReal (C * edM n (a / 2)) := by
      gcongr
      exact aeMp hd hd0
        (by linarith : 0 < a / 2) hC hvol
    _ = _ := (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
end Poincare.Analysis
end
section
open Set MeasureTheory
open scoped intervalIntegral
namespace Poincare.ODE
theorem suJ
    {A A' : ℝ → ℝ} {a m b K V : ℝ}
    (ham : a < m) (hmb : m ≤ b)
    (hcont : Qb A (Icc a b))
    (hnonneg : ∀ x ∈ Icc a b, 0 ≤ A x)
    (hderiv : ∀ x ∈ Ioo a b, Qq A (A' x) x)
    (hbound : ∀ x ∈ Ioo a b, A' x ≤ K * A x)
    (al5 : (∫ x in a..b, A x) ≤ V) :
    ∀ t ∈ Icc m b,
      A t ≤ V / (m - a) * Real.exp (max K 0 * (b - a)) := by
  have aexz : Qb A (Icc a m) :=
    hcont.mono (Icc_subset_Icc le_rfl hmb)
  obtain ⟨s, hs, aJx⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
    (a := a) (b := m) (f := A) (g := fun _ => (1 : ℝ)) (μ := volume)
    (by simpa only [uIcc_of_le ham.le] using aexz)
    intervalIntegrable_const (fun _ _ => zero_le_one)
  have g38 : s ∈ Icc a m := by simpa only [uIcc_of_le ham.le] using hs
  have aexA : s ∈ Icc a b := ⟨g38.1, g38.2.trans hmb⟩
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at aJx
  have cQ : (∫ x in a..m, A x) ≤ V := by
    refine (intervalIntegral.integral_mono_interval le_rfl ham.le hmb ?_
      (hcont.intervalIntegrable_of_Icc (ham.le.trans hmb))).trans al5
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hnonneg x ⟨hx.1.le, hx.2⟩
  have kSn : A s ≤ V / (m - a) := by
    apply (le_div_iff₀ (sub_pos.mpr ham)).2
    exact aJx.symm.trans_le cQ
  intro t ht
  have hst : s ≤ t := g38.2.trans ht.1
  have hsub {x : ℝ} (hx : x ∈ Ioo s t) : x ∈ Ioo a b :=
    ⟨g38.1.trans_lt hx.1, hx.2.trans_le ht.2⟩
  have acM : A t ≤ A s * Real.exp (K * (t - s)) := by
    have h := jim hst
      (f := fun x => -A x) (f' := fun x => -A' x) (q := fun _ => -K)
      (hcont.neg.mono (Icc_subset_Icc g38.1 ht.2))
      continuousOn_const intervalIntegrable_const
      (fun x hx => (hderiv x (hsub hx)).neg)
      (by
        intro x hx
        nlinarith only [hbound x (hsub hx)])
    have cya : -(∫ _ in s..t, -K) = K * (t - s) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [cya, neg_mul, neg_le_neg_iff] at h
    exact h
  have cya : K * (t - s) ≤ max K 0 * (b - a) := by
    calc
      K * (t - s) ≤ max K 0 * (t - s) :=
        mul_le_mul_of_nonneg_right (le_max_left K 0) (sub_nonneg.mpr hst)
      _ ≤ max K 0 * (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.2, g38.1]) (le_max_right K 0)
  calc
    A t ≤ A s * Real.exp (K * (t - s)) := acM
    _ ≤ A s * Real.exp (max K 0 * (b - a)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr cya) (hnonneg s aexA)
    _ ≤ V / (m - a) * Real.exp (max K 0 * (b - a)) :=
      mul_le_mul_of_nonneg_right kSn (Real.exp_pos _).le
end Poincare.ODE
end
section
open Set intervalIntegral
open scoped Topology Interval
noncomputable section
namespace Poincare.ODE.Jacobi
variable {E : Type*} [Qa E] [Qe ℝ E]
def cym (R : ℝ → E →L[ℝ] E) (t : ℝ) : (E × E) →L[ℝ] E × E :=
  (ContinuousLinearMap.snd ℝ E E).prod (-((R t).comp (ContinuousLinearMap.fst ℝ E E)))
@[simp] theorem aeKH (R : ℝ → E →L[ℝ] E) (t : ℝ) (p : E × E) :
    cym R t p = (p.2, -(R t) p.1) := rfl
theorem jnr (R : ℝ → E →L[ℝ] E) (t : ℝ) :
    ‖cym R t‖ ≤ max 1 ‖R t‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (le_trans zero_le_one (le_max_left _ _)) fun p => ?_
  have hp : ‖cym R t p‖ = max ‖p.2‖ ‖(R t) p.1‖ := by
    simp [Prod.norm_def]
  rw [hp]
  refine max_le ?_ ?_
  · calc
      ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
      _ = 1 * ‖p‖ := (one_mul _).symm
      _ ≤ max 1 ‖R t‖ * ‖p‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · calc
      ‖(R t) p.1‖ ≤ ‖R t‖ * ‖p.1‖ := (R t).le_opNorm _
      _ ≤ ‖R t‖ * ‖p‖ := mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _)
      _ ≤ max 1 ‖R t‖ * ‖p‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
structure aWV (R : ℝ → E →L[ℝ] E) (a b : ℝ) (y v : ℝ → E) : Prop where
  djT : ∀ t ∈ Icc a b,
    Qr y (v t) (Icc a b) t
  fFB : ∀ t ∈ Icc a b,
    Qr v (-(R t) (y t)) (Icc a b) t
namespace aWV
variable {R : ℝ → E →L[ℝ] E} {a b : ℝ} {y v : ℝ → E}
theorem continuousOn_fst (h : aWV R a b y v) : Qb y (Icc a b) :=
  fun t ht => (h.djT t ht).continuousWithinAt
theorem continuousOn_snd (h : aWV R a b y v) : Qb v (Icc a b) :=
  fun t ht => (h.fFB t ht).continuousWithinAt
theorem fDd (h : aWV R a b y v) :
    Poincare.ODE.Linear.bET (cym R) a b (fun t => (y t, v t)) := by
  intro t ht
  simpa using (h.djT t ht).prodMk (h.fFB t ht)
theorem aeKP {C : ℝ} (h : aWV R a b y v)
    (hC : ∀ t ∈ Icc a b, ‖R t‖ ≤ C) :
    ∀ t ∈ Icc a b,
      max ‖y t‖ ‖v t‖ ≤ max ‖y a‖ ‖v a‖ * Real.exp (max 1 C * (t - a)) := by
  intro t ht
  set f : ℝ → E × E := fun s => (y s, v s)
  have hcont : Qb f (Icc a b) := h.fDd.continuousOn
  have hderiv : ∀ x ∈ Ico a b,
      Qr f (cym R x (f x)) (Ici x) x := fun x hx =>
    (h.fDd x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Poincare.ODE.Linear.kDg hx)
  have hbound : ∀ x ∈ Ico a b,
      ‖cym R x (f x)‖ ≤ max 1 C * ‖f x‖ + 0 := by
    intro x hx
    rw [add_zero]
    exact ((cym R x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((jnr R x).trans
        (max_le_max le_rfl (hC x (Ico_subset_Icc_self hx)))) (norm_nonneg _))
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv
    (le_refl ‖f a‖) hbound t ht
  rw [gronwallBound_ε0] at hg
  simpa [f, Prod.norm_def] using hg
end aWV
variable [Qk E]
theorem nIy {a b : ℝ} {f f' : ℝ → E}
    (hf : ∀ t ∈ Icc a b, Qr f (f' t) (Icc a b) t)
    (hf' : Qb f' (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    f t - f a = ∫ s in a..t, f' s := by
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hcont : Qb f (Icc a t) :=
    fun s hs => ((hf s (hsub hs)).continuousWithinAt).mono hsub
  have hderiv : ∀ x ∈ Ioo a t, Qr f (f' x) (Ioi x) x := by
    intro x hx
    have hx' : x ∈ Ico a b := ⟨hx.1.le, lt_of_lt_of_le hx.2 ht.2⟩
    exact ((hf x (Ico_subset_Icc_self hx')).mono_of_mem_nhdsWithin
      (Poincare.ODE.Linear.kDg hx')).mono Ioi_subset_Ici_self
  have hint : Qp f' MeasureTheory.volume a t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hf'.mono hsub
  exact (integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont hderiv hint).symm
namespace aWV
variable {R : ℝ → E →L[ℝ] E} {b C : ℝ} {y v : ℝ → E}
omit [Qk E] in
theorem norm_snd_le (h : aWV R 0 b y v)
    (hC : ∀ t ∈ Icc 0 b, ‖R t‖ ≤ C) (hy0 : y 0 = 0) :
    ∀ t ∈ Icc 0 b, ‖v t‖ ≤ ‖v 0‖ * Real.exp (max 1 C * b) := by
  intro t ht
  have hK0 : (0 : ℝ) ≤ max 1 C := le_trans zero_le_one (le_max_left _ _)
  have h1 := h.aeKP hC t ht
  rw [hy0] at h1
  rw [show max ‖(0 : E)‖ ‖v 0‖ = ‖v 0‖ by simp, sub_zero] at h1
  calc
    ‖v t‖ ≤ max ‖y t‖ ‖v t‖ := le_max_right _ _
    _ ≤ ‖v 0‖ * Real.exp (max 1 C * t) := by simpa using h1
    _ ≤ ‖v 0‖ * Real.exp (max 1 C * b) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left ht.2 hK0
theorem norm_fst_le (h : aWV R 0 b y v)
    (hC : ∀ t ∈ Icc 0 b, ‖R t‖ ≤ C) (hy0 : y 0 = 0) :
    ∀ t ∈ Icc 0 b, ‖y t‖ ≤ (‖v 0‖ * Real.exp (max 1 C * b)) * t := by
  intro t ht
  have key := nIy h.djT
    h.continuousOn_snd ht
  rw [hy0, sub_zero] at key
  rw [key]
  have hbound : ∀ x ∈ Ι (0 : ℝ) t,
      ‖v x‖ ≤ ‖v 0‖ * Real.exp (max 1 C * b) := by
    intro x hx
    rw [uIoc_of_le ht.1] at hx
    exact h.norm_snd_le hC hy0 x ⟨hx.1.le, hx.2.trans ht.2⟩
  have hi := norm_integral_le_of_norm_le_const hbound
  rwa [sub_zero, abs_of_nonneg ht.1] at hi
theorem aeKQ (h : aWV R 0 b y v)
    (hR : Qb R (Icc 0 b)) (hC : ∀ t ∈ Icc 0 b, ‖R t‖ ≤ C)
    (hy0 : y 0 = 0) :
    ∀ t ∈ Icc 0 b, ‖v t - v 0‖ ≤
      C * (‖v 0‖ * Real.exp (max 1 C * b)) * t ^ 2 / 2 := by
  intro t ht
  have hC0 : (0 : ℝ) ≤ C := (norm_nonneg (R 0)).trans (hC 0 ⟨le_rfl, ht.1.trans ht.2⟩)
  set M : ℝ := ‖v 0‖ * Real.exp (max 1 C * b)
  have hRy : Qb (fun s => -(R s) (y s)) (Icc 0 b) :=
    (hR.clm_apply h.continuousOn_fst).neg
  have key := nIy h.fFB hRy ht
  rw [key]
  have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc le_rfl ht.2
  have hi1 : Qp (fun s => ‖-(R s) (y s)‖)
      MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact (hRy.mono hsub).norm
  have hi2 : Qp (fun s => C * M * s) MeasureTheory.volume 0 t :=
    intervalIntegrable_id.const_mul _
  calc
    ‖∫ s in (0 : ℝ)..t, -(R s) (y s)‖ ≤
        ∫ s in (0 : ℝ)..t, ‖-(R s) (y s)‖ := norm_integral_le_integral_norm ht.1
    _ ≤ ∫ s in (0 : ℝ)..t, C * M * s := by
      apply integral_mono_on ht.1 hi1 hi2
      intro s hs
      have hs' := hsub hs
      rw [norm_neg]
      calc
        ‖(R s) (y s)‖ ≤ ‖R s‖ * ‖y s‖ := (R s).le_opNorm _
        _ ≤ C * (M * s) := mul_le_mul (hC s hs') (h.norm_fst_le hC hy0 s hs')
            (norm_nonneg _) hC0
        _ = C * M * s := by ring
    _ = C * M * t ^ 2 / 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
theorem aeKO (h : aWV R 0 b y v)
    (hR : Qb R (Icc 0 b)) (hC : ∀ t ∈ Icc 0 b, ‖R t‖ ≤ C)
    (hy0 : y 0 = 0) :
    ∀ t ∈ Icc 0 b, ‖y t - t • v 0‖ ≤
      C * (‖v 0‖ * Real.exp (max 1 C * b)) * t ^ 3 / 6 := by
  intro t ht
  set M : ℝ := ‖v 0‖ * Real.exp (max 1 C * b)
  have hz : ∀ s ∈ Icc (0 : ℝ) b,
      Qr (fun τ => y τ - τ • v 0) (v s - v 0) (Icc 0 b) s := by
    intro s hs
    have hsm : Qr (fun τ : ℝ => τ • v 0) (v 0) (Icc 0 b) s := by
      simpa using ((hasDerivAt_id s).smul_const (v 0)).hasDerivWithinAt
    exact (h.djT s hs).sub hsm
  have hcont : Qb (fun s => v s - v 0) (Icc 0 b) :=
    h.continuousOn_snd.sub continuousOn_const
  have key := nIy hz hcont ht
  rw [hy0] at key
  simp only [zero_smul, sub_zero] at key
  rw [key]
  have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc le_rfl ht.2
  have hi1 : Qp (fun s => ‖v s - v 0‖)
      MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact (hcont.mono hsub).norm
  have hi2 : Qp (fun s => C * M * s ^ 2 / 2)
      MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    exact Continuous.continuousOn (by fun_prop)
  calc
    ‖∫ s in (0 : ℝ)..t, (v s - v 0)‖ ≤
        ∫ s in (0 : ℝ)..t, ‖v s - v 0‖ := norm_integral_le_integral_norm ht.1
    _ ≤ ∫ s in (0 : ℝ)..t, C * M * s ^ 2 / 2 := by
      apply integral_mono_on ht.1 hi1 hi2
      intro s hs
      exact h.aeKQ hR hC hy0 s (hsub hs)
    _ = C * M * t ^ 3 / 6 := by
      simp_rw [show ∀ s : ℝ, C * M * s ^ 2 / 2 = (C * M / 2) * s ^ 2 by intro s; ring]
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      ring
end aWV
end Poincare.ODE.Jacobi
end
end
section
set_option autoImplicit true
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Poincare.ODE.Linear
open Poincare.ODE.Parameter
universe u
variable {P F : Type u} [Qa P] [Qe ℝ P]
  [Qa F] [Qe ℝ F]
local instance : Qa (F →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qe ℝ (F →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
local instance : Qa (P →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qe ℝ (P →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
def augment (A : F →L[ℝ] F) (B : P →L[ℝ] F →L[ℝ] F) :
    (F × (P →L[ℝ] F)) →L[ℝ] (F × (P →L[ℝ] F)) :=
  (A.comp (ContinuousLinearMap.fst ℝ F (P →L[ℝ] F))).prod
    (((ContinuousLinearMap.compL ℝ P F F A).comp (ContinuousLinearMap.snd ℝ F (P →L[ℝ] F))) +
      B.flip.comp (ContinuousLinearMap.fst ℝ F (P →L[ℝ] F)))
@[simp] theorem nF0 (A : F →L[ℝ] F)
    (B : P →L[ℝ] F →L[ℝ] F) (z : F × (P →L[ℝ] F)) :
    augment A B z = (A z.1, A.comp z.2 + B.flip z.1) := rfl
theorem sf1 (A : F →L[ℝ] F) (B : P →L[ℝ] F →L[ℝ] F) :
    ‖augment A B‖ ≤ ‖A‖ + ‖B‖ := by
  refine (augment A B).opNorm_le_bound (add_nonneg (norm_nonneg A) (norm_nonneg B)) ?_
  intro z
  rw [nF0, Prod.norm_def]
  apply max_le
  · exact (A.le_opNorm z.1).trans
      (mul_le_mul (le_add_of_nonneg_right (norm_nonneg B)) (norm_fst_le z)
        (norm_nonneg z.1) (add_nonneg (norm_nonneg A) (norm_nonneg B)))
  · calc
      ‖A.comp z.2 + B.flip z.1‖ ≤ ‖A.comp z.2‖ + ‖B.flip z.1‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖z.2‖ + ‖B‖ * ‖z.1‖ := by
        apply add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
        simpa using B.flip.le_opNorm z.1
      _ ≤ ‖A‖ * ‖z‖ + ‖B‖ * ‖z‖ := add_le_add
        (mul_le_mul_of_nonneg_left (norm_snd_le z) (norm_nonneg A))
        (mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg B))
      _ = (‖A‖ + ‖B‖) * ‖z‖ := by ring
def kDj :
    ((F →L[ℝ] F) × (P →L[ℝ] F →L[ℝ] F)) →L[ℝ]
      ((F × (P →L[ℝ] F)) →L[ℝ] (F × (P →L[ℝ] F))) := by
  let L : ((F →L[ℝ] F) × (P →L[ℝ] F →L[ℝ] F)) →ₗ[ℝ]
      ((F × (P →L[ℝ] F)) →L[ℝ] (F × (P →L[ℝ] F))) :=
    { toFun := fun z => augment z.1 z.2
      map_add' := by
        intro z w
        ext v q <;> simp only [add_apply, Prod.fst_add, Prod.snd_add,
          nF0, ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.flip_apply] <;> abel
      map_smul' := by intro c z; ext v q <;> simp [nF0] }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) L 2 ?_
  intro z
  exact (sf1 z.1 z.2).trans (by
    calc ‖z.1‖ + ‖z.2‖ ≤ ‖z‖ + ‖z‖ := add_le_add (norm_fst_le z) (norm_snd_le z)
      _ = 2 * ‖z‖ := by ring)
theorem aex9 : ‖(kDj :
    ((F →L[ℝ] F) × (P →L[ℝ] F →L[ℝ] F)) →L[ℝ]
      ((F × (P →L[ℝ] F)) →L[ℝ] (F × (P →L[ℝ] F))))‖ ≤ 2 := by
  refine (kDj (P := P) (F := F)).opNorm_le_bound (by norm_num) ?_
  intro z
  exact (sf1 z.1 z.2).trans (by
    have hfst := norm_fst_le z
    have hsnd := norm_snd_le z
    linarith)
theorem sf2
    {f : ℝ × P → F} {W : Set (ℝ × P)} (hW : IsOpen W)
    (hf : Qj ℝ ∞ f W) {t : ℝ} {p : P} (hz : (t, p) ∈ W) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun q => bRB f (t, q)) p‖ =
      ‖iteratedFDeriv ℝ (k + 1) (fun q => f (t, q)) p‖ := by
  have heq : (fun q => bRB f (t, q)) =ᶠ[𝓝 p]
      fderiv ℝ (fun q => f (t, q)) := by
    have hn : ∀ᶠ q in 𝓝 p, (t, q) ∈ W :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hW.mem_nhds hz)
    filter_upwards [hn] with q hq
    exact sfU
      (((hf _ hq).contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp))
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds, norm_iteratedFDeriv_fderiv]
theorem aeya
    {A : ℝ × P → F →L[ℝ] F} {W : Set (ℝ × P)} (hW : IsOpen W)
    (hA : Qj ℝ ∞ A W) {t : ℝ} {p : P} (hz : (t, p) ∈ W) (k : ℕ) :
    ‖iteratedFDeriv ℝ k
      (fun q => augment (A (t, q)) (bRB A (t, q))) p‖ ≤
      2 * max ‖iteratedFDeriv ℝ k (fun q => A (t, q)) p‖
        ‖iteratedFDeriv ℝ (k + 1) (fun q => A (t, q)) p‖ := by
  have hAp : Qt ℝ ∞ (fun q => A (t, q)) p :=
    ((hA _ hz).contDiffAt (hW.mem_nhds hz)).comp p
      (contDiffAt_const.prodMk contDiffAt_id)
  have sf3 : Qt ℝ ∞ (fun q => bRB A (t, q)) p :=
    (((jbI hW hA) _ hz).contDiffAt (hW.mem_nhds hz)).comp p
      (contDiffAt_const.prodMk contDiffAt_id)
  have hk : (k : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  let L := kDj (P := P) (F := F)
  have h := L.norm_iteratedFDeriv_comp_left (hAp.prodMk sf3) hk
  have hb := mul_le_mul_of_nonneg_right (aex9 (P := P) (F := F))
    (norm_nonneg (iteratedFDeriv ℝ k
      (fun q => (A (t, q), bRB A (t, q))) p))
  have heq : ‖iteratedFDeriv ℝ k (fun q => (A (t, q), bRB A (t, q))) p‖ =
      max ‖iteratedFDeriv ℝ k (fun q => A (t, q)) p‖
        ‖iteratedFDeriv ℝ (k + 1) (fun q => A (t, q)) p‖ := by
    rw [iteratedFDeriv_prodMk hAp sf3 hk, ContinuousMultilinearMap.opNorm_prod,
      sf2 hW hA hz k]
  exact h.trans (hb.trans_eq (congrArg (fun x : ℝ => 2 * x) heq))
private theorem dGk {y : ℝ × P → F} {t : ℝ} {p : P}
    (hy : Jd ℝ y (t, p)) :
    Qq (fun s => y (s, p)) (ckF y (t, p)) t := by
  convert (hy.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t p)).hasDerivAt using 1 <;> rfl
theorem aeyb
    {A : ℝ × P → F →L[ℝ] F} {y : ℝ × P → F} {W : Set (ℝ × P)}
    (hW : IsOpen W) (hA : Qj ℝ ∞ A W) (hy : Qj ℝ ∞ y W)
    (azn : ∀ z ∈ W, ckF y z = A z (y z)) {z : ℝ × P} (hz : z ∈ W) :
    ckF (fun w => (y w, bRB y w)) z =
      augment (A z) (bRB A z) (y z, bRB y z) := by
  have hyz := (hy z hz).contDiffAt (hW.mem_nhds hz)
  have hAz := (hA z hz).contDiffAt (hW.mem_nhds hz)
  have hdp : Qq (fun t => bRB y (t, z.2))
      ((A z).comp (bRB y z) + (bRB A z).flip (y z)) z.1 := by
    have h := aexC hW
      (hy.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hz
      (hAz.differentiableAt (by simp)) (differentiableAt_const (c := (0 : F)))
      (fun w hw => by simpa using azn w hw)
    simpa [bRB] using h
  have ht := (dGk (hyz.differentiableAt (by simp))).congr_deriv (azn z hz)
  have hboth := ht.prodMk hdp
  have fPD := ((jbI hW hy) z hz).contDiffAt (hW.mem_nhds hz)
  rw [os3 ((hyz.prodMk fPD).differentiableAt (by simp))]
  exact hboth.deriv
theorem os4 [Qk F]
    (n : ℕ) {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    {U : Set P} (hU : IsOpen U) {W : Set (ℝ × P)} (hW : IsOpen W)
    (hUW : Icc a b ×ˢ U ⊆ W)
    {A : ℝ × P → F →L[ℝ] F} {y : ℝ × P → F} {y₀ : F}
    (hA : Qj ℝ ∞ A W) (hy : Qj ℝ ∞ y W)
    (azn : ∀ z ∈ W, ckF y z = A z (y z))
    (oC : ∀ p ∈ U, y (a, p) = y₀)
    (hbound : ∀ j ≤ n, ∀ t ∈ Icc a b, ∀ p ∈ U,
      ‖iteratedFDeriv ℝ j (fun q => A (t, q)) p‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc a b) {p : P} (hp : p ∈ U) :
    ‖iteratedFDeriv ℝ n (fun q => y (t, q)) p‖ ≤
      ‖y₀‖ * Real.exp ((2 : ℝ) ^ n * C * (t - a)) := by
  induction n generalizing F C with
  | zero =>
    have hd (s : ℝ) (hs : s ∈ Icc a b) :
        Qq (fun u => y (u, p)) (A (s, p) (y (s, p))) s :=
      (dGk (((hy _ (hUW ⟨hs, hp⟩)).contDiffAt
        (hW.mem_nhds (hUW ⟨hs, hp⟩))).differentiableAt (by simp))).congr_deriv
          (azn _ (hUW ⟨hs, hp⟩))
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (show ‖y (a, p)‖ ≤ ‖y₀‖ by rw [oC p hp])
      (K := C) (ε := 0) (fun s hs => by
        simpa only [add_zero] using ((A (s, p)).le_opNorm (y (s, p))).trans
          (mul_le_mul_of_nonneg_right
            (by simpa only [norm_iteratedFDeriv_zero] using
              hbound 0 le_rfl s (Ico_subset_Icc_self hs) p hp) (norm_nonneg _))) t ht
    simpa only [norm_iteratedFDeriv_zero, pow_zero, one_mul, gronwallBound_ε0] using h
  | succ n ih =>
    let Y : ℝ × P → F × (P →L[ℝ] F) := fun z => (y z, bRB y z)
    let Q : ℝ × P → (F × (P →L[ℝ] F)) →L[ℝ] (F × (P →L[ℝ] F)) :=
      fun z => augment (A z) (bRB A z)
    have hY : Qj ℝ ∞ Y W := hy.prodMk (jbI hW hy)
    have hQ : Qj ℝ ∞ Q W :=
      (kDj (P := P) (F := F)).contDiff.comp_contDiffOn
        (hA.prodMk (jbI hW hA))
    have hQY : ∀ z ∈ W, ckF Y z = Q z (Y z) :=
      fun z hz => aeyb hW hA hy azn hz
    have aeyd : ∀ q ∈ U, Y (a, q) = (y₀, 0) := by
      intro q hq
      have hz : (a, q) ∈ W := hUW ⟨⟨le_rfl, hab⟩, hq⟩
      have heq : (fun v => y (a, v)) =ᶠ[𝓝 q] fun _ => y₀ := by
        filter_upwards [hU.mem_nhds hq] with v hv
        exact oC v hv
      have hD : bRB y (a, q) = 0 := by
        rw [sfU
          (((hy _ hz).contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)),
          heq.fderiv_eq]
        exact (hasFDerivAt_const y₀ q).fderiv
      exact Prod.ext (oC q hq) hD
    have bsX : ∀ j ≤ n, ∀ s ∈ Icc a b, ∀ q ∈ U,
        ‖iteratedFDeriv ℝ j (fun v => Q (s, v)) q‖ ≤ 2 * C := by
      intro j hj s hs q hq
      exact (aeya hW hA (hUW ⟨hs, hq⟩) j).trans
        (mul_le_mul_of_nonneg_left
          (max_le (hbound j (hj.trans (Nat.le_succ n)) s hs q hq)
            (hbound (j + 1) (Nat.add_le_add_right hj 1) s hs q hq)) (by norm_num))
    have h := ih (F := F × (P →L[ℝ] F)) (mul_nonneg (by norm_num) hC)
      hQ hY hQY aeyd bsX
    have hz : (t, p) ∈ W := hUW ⟨ht, hp⟩
    have hyp : Qt ℝ ∞ (fun q => y (t, q)) p :=
      ((hy _ hz).contDiffAt (hW.mem_nhds hz)).comp p
        (contDiffAt_const.prodMk contDiffAt_id)
    have hdyp : Qt ℝ ∞ (fun q => bRB y (t, q)) p :=
      (((jbI hW hy) _ hz).contDiffAt (hW.mem_nhds hz)).comp p
        (contDiffAt_const.prodMk contDiffAt_id)
    change ‖iteratedFDeriv ℝ n (fun q => (y (t, q), bRB y (t, q))) p‖ ≤ _ at h
    rw [iteratedFDeriv_prodMk hyp hdyp (ENat.natCast_le_of_coe_top_le_withTop le_rfl n),
      ContinuousMultilinearMap.opNorm_prod,
      sf2 hW hy hz n] at h
    have hfinal := (le_max_right _ _).trans h
    simpa [Prod.norm_def, pow_succ, mul_assoc] using hfinal
end Poincare.ODE.Linear
end
end
section
set_option autoImplicit true
noncomputable section
open Set Function Filter Metric Asymptotics
open scoped Topology NNReal
namespace Poincare.ODE.aOT
variable {E : Type*} [Qa E] [Qe ℝ E] [Qk E]
structure bZm (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (r : ℝ≥0) (tmin tmax : ℝ)
    (Φ : E × ℝ → E) : Prop where
  kDr : tmin ≤ t₀
  nGq : t₀ ≤ tmax
  eGY : ∀ x ∈ closedBall x₀ r, Φ ⟨x, t₀⟩ = x
  hasDerivWithinAt : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc tmin tmax,
    Qr (fun s => Φ ⟨x, s⟩) (f t (Φ ⟨x, t⟩)) (Icc tmin tmax) t
  continuousOn : Qb Φ (closedBall x₀ r ×ˢ Icc tmin tmax)
  kDs : ∃ L' : ℝ≥0, ∀ t ∈ Icc tmin tmax,
    Qs L' (fun x : E => Φ ⟨x, t⟩) (closedBall x₀ r)
namespace bZm
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
omit [Qk E] in
lemma nGr (h : bZm f t₀ x₀ r tmin tmax Φ)
    (x : E) (hx : x ∈ closedBall x₀ r) :
    Qb (fun t : ℝ => Φ ⟨x, t⟩) (Icc tmin tmax) :=
  fun t ht => (h.hasDerivWithinAt x hx t ht).continuousWithinAt
end bZm
omit [Qk E] in
lemma aeAA
    (f : ℝ → E → E) (hf : Qj ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (t₀ : ℝ) (x₀ : E) :
    ∃ (ε : ℝ) (hε : 0 < ε) (a r L K : ℝ≥0) (_ : 0 < r),
      IsPicardLindelof f (tmin := t₀ - ε) (tmax := t₀ + ε)
        ⟨t₀, by simp [le_of_lt hε]⟩ x₀ a r L K := by
  have aeAB : Qt ℝ 1 (uncurry f) (t₀, x₀) :=
    hf.contDiffAt (IsOpen.mem_nhds isOpen_univ (mem_univ _))
  obtain ⟨K₀, jbS, aeAC, hl⟩ := aeAB.exists_lipschitzOnWith
  obtain ⟨ρ, giT, sgx⟩ := Metric.mem_nhds_iff.mp aeAC
  set Lf := K₀ * ρ + ‖uncurry f (t₀, x₀)‖ + 1 with afJa
  have aeAD : 0 < Lf := by positivity
  have sgy : 0 ≤ Lf := le_of_lt aeAD
  set a₀ : ℝ := ρ / 4 with jbT
  have gjh : 0 < a₀ := by positivity
  have gji : 0 ≤ a₀ := le_of_lt gjh
  have afJb : a₀ ≤ ρ / 2 := by
    rw [jbT]; linarith
  have nGs :
      ∀ (p : ℝ × E), dist p (t₀, x₀) ≤ ρ / 2 → p ∈ jbS := by
    intro p hp
    apply sgx
    rw [Metric.mem_ball]
    linarith
  have aeAE : ∀ (p : ℝ × E), dist p (t₀, x₀) ≤ ρ / 2 → ‖uncurry f p‖ ≤ Lf := by
    intro p hp
    have aeAF : p ∈ jbS := nGs p hp
    have h_base : (t₀, x₀) ∈ jbS := sgx (mem_ball_self giT)
    calc ‖uncurry f p‖
        ≤ ‖uncurry f p - uncurry f (t₀, x₀)‖ + ‖uncurry f (t₀, x₀)‖ := norm_le_norm_sub_add _ _
      _ ≤ K₀ * dist p (t₀, x₀) + ‖uncurry f (t₀, x₀)‖ := by
          gcongr
          rw [dist_eq_norm]
          exact hl.norm_sub_le aeAF h_base
      _ ≤ K₀ * ρ + ‖uncurry f (t₀, x₀)‖ := by gcongr; linarith
      _ ≤ Lf := le_add_of_nonneg_right zero_le_one
  have nGt :
      ∀ (t : ℝ) (x : E), t ∈ Icc (t₀ - a₀) (t₀ + a₀) → dist x x₀ ≤ a₀ →
        dist ((t, x) : ℝ × E) (t₀, x₀) ≤ ρ / 2 := by
    intro t x ht hx
    rw [Prod.dist_eq]
    have htd : dist t t₀ ≤ a₀ := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmx : max (dist t t₀) (dist x x₀) ≤ a₀ := max_le htd hx
    linarith
  let aN : ℝ≥0 := ⟨a₀, gji⟩
  let rN : ℝ≥0 := ⟨a₀ / 2, by positivity⟩
  let LN : ℝ≥0 := ⟨Lf, sgy⟩
  have hb' : ∀ t ∈ Icc (t₀ - a₀) (t₀ + a₀), ∀ x ∈ closedBall x₀ aN, ‖f t x‖ ≤ Lf := by
    intro t ht x hx
    have hx' : dist x x₀ ≤ a₀ := by
      have : dist x x₀ ≤ (aN : ℝ) := mem_closedBall.mp hx
      change dist x x₀ ≤ a₀ at this
      exact this
    have h_dist : dist ((t, x) : ℝ × E) (t₀, x₀) ≤ ρ / 2 := nGt t x ht hx'
    exact aeAE (t, x) h_dist
  have zO : ∀ t ∈ Icc (t₀ - a₀) (t₀ + a₀),
      Qs K₀ (f t) (closedBall x₀ aN) := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro x hx y hy
    have hxd : dist x x₀ ≤ a₀ := by
      have : dist x x₀ ≤ (aN : ℝ) := mem_closedBall.mp hx
      change dist x x₀ ≤ a₀ at this
      exact this
    have hyd : dist y x₀ ≤ a₀ := by
      have : dist y x₀ ≤ (aN : ℝ) := mem_closedBall.mp hy
      change dist y x₀ ≤ a₀ at this
      exact this
    have aeAG : dist ((t, x) : ℝ × E) (t₀, x₀) ≤ ρ / 2 := nGt t x ht hxd
    have aeAH : dist ((t, y) : ℝ × E) (t₀, x₀) ≤ ρ / 2 := nGt t y ht hyd
    have aeAI : ((t, x) : ℝ × E) ∈ jbS := nGs _ aeAG
    have aeAJ : ((t, y) : ℝ × E) ∈ jbS := nGs _ aeAH
    have hdist : dist ((t, x) : ℝ × E) (t, y) = dist x y := by
      rw [Prod.dist_eq]; simp [dist_self]
    have bOo : dist (uncurry f (t, x)) (uncurry f (t, y)) ≤ K₀ * dist ((t, x) : ℝ × E) (t, y) :=
      hl.dist_le_mul _ aeAI _ aeAJ
    rw [hdist] at bOo
    change dist (uncurry f (t, x)) (uncurry f (t, y)) ≤ K₀ * dist x y
    exact bOo
  have aeAK : ∀ x ∈ closedBall x₀ aN,
      Qb (fun t => f t x) (Icc (t₀ - a₀) (t₀ + a₀)) := by
    intro x hx
    have hxd : dist x x₀ ≤ a₀ := by
      have : dist x x₀ ≤ (aN : ℝ) := mem_closedBall.mp hx
      change dist x x₀ ≤ a₀ at this
      exact this
    have h_cont : Qb (uncurry f) (Set.univ : Set (ℝ × E)) := hf.continuousOn
    have hcomp : Qb (fun t : ℝ => (t, x)) (Icc (t₀ - a₀) (t₀ + a₀)) :=
      continuousOn_id.prodMk continuousOn_const
    have hmaps : MapsTo (fun t : ℝ => (t, x)) (Icc (t₀ - a₀) (t₀ + a₀))
        (Set.univ : Set (ℝ × E)) := fun _ _ => mem_univ _
    exact h_cont.comp hcomp hmaps
  set ε := min a₀ (a₀ / (2 * (Lf + 1))) with afJc
  have hε_pos : 0 < ε := by
    apply lt_min gjh
    apply div_pos gjh
    have : (0 : ℝ) < Lf + 1 := by linarith
    linarith
  have sgz : ε ≤ a₀ := min_le_left _ _
  have aeAL : ε ≤ a₀ / (2 * (Lf + 1)) := min_le_right _ _
  have aeAM : Lf * ε ≤ a₀ / 2 := by
    have h1 : Lf * ε ≤ Lf * (a₀ / (2 * (Lf + 1))) :=
      mul_le_mul_of_nonneg_left aeAL sgy
    have h2 : Lf * (a₀ / (2 * (Lf + 1))) = (Lf / (Lf + 1)) * (a₀ / 2) := by
      field_simp
    have h3 : Lf / (Lf + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have h4 : (Lf / (Lf + 1)) * (a₀ / 2) ≤ 1 * (a₀ / 2) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    linarith
  have nGu : Icc (t₀ - ε) (t₀ + ε) ⊆ Icc (t₀ - a₀) (t₀ + a₀) := by
    intro t ht
    refine ⟨by linarith [ht.1, sgz], by linarith [ht.2, sgz]⟩
  refine ⟨ε, hε_pos, aN, rN, LN, K₀, ?_, ?_⟩
  · change (0 : ℝ) < a₀ / 2
    positivity
  refine
  { lipschitzOnWith := ?_,
    continuousOn := ?_,
    norm_le := ?_,
    mul_max_le := ?_ }
  · intro t ht
    exact zO t (nGu ht)
  · intro x hx
    exact (aeAK x hx).mono nGu
  · intro t ht x hx
    exact hb' t (nGu ht) x hx
  · change (LN : ℝ) * max ((t₀ + ε) - t₀) (t₀ - (t₀ - ε)) ≤ (aN : ℝ) - (rN : ℝ)
    have hmax : max ((t₀ + ε) - t₀) (t₀ - (t₀ - ε)) = ε := by
      have h1 : (t₀ + ε) - t₀ = ε := by ring
      have h2 : t₀ - (t₀ - ε) = ε := by ring
      rw [h1, h2, max_self]
    have aeAN : (aN : ℝ) - (rN : ℝ) = a₀ / 2 := by
      change a₀ - a₀ / 2 = a₀ / 2; ring
    rw [hmax, aeAN]
    change Lf * ε ≤ a₀ / 2
    exact aeAM
theorem aeAO
    (f : ℝ → E → E) (hf : Qj ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (t₀ : ℝ) (x₀ : E) :
    ∃ (r : ℝ≥0) (ε : ℝ) (_ : 0 < r) (_ : 0 < ε) (Φ : E × ℝ → E),
      bZm f t₀ x₀ r (t₀ - ε) (t₀ + ε) Φ := by
  obtain ⟨ε, hε, a, r, _, _, hr, hpl⟩ := aeAA f hf t₀ x₀
  obtain ⟨Φlip, hΦ₁, L', sgA⟩ :=
    hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  set Φ : E × ℝ → E := uncurry Φlip with afJd
  have jbU : Qb Φ (closedBall x₀ r ×ˢ Icc (t₀ - ε) (t₀ + ε)) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ L' _ sgA
    exact fun x hx => HasDerivWithinAt.continuousOn (hΦ₁ x hx).2
  refine ⟨r, ε, hr, hε, Φ, ?_⟩
  refine
  { kDr := by linarith,
    nGq := by linarith,
    eGY := fun x hx => (hΦ₁ x hx).1,
    hasDerivWithinAt := fun x hx t ht => (hΦ₁ x hx).2 t ht,
    continuousOn := jbU,
    kDs := ⟨L', sgA⟩ }
namespace bZm
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
omit [Qk E] in
lemma fBl
    (an1 : bZm f t₀ x₀ r tmin tmax Φ)
    (hf : Qj ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (x : E) (hx : x ∈ closedBall x₀ r) :
    Qb (fun t => fderiv ℝ (f t) (Φ ⟨x, t⟩)) (Icc tmin tmax) := by
  have hpartial : Qb (fun p : ℝ × E => fderiv ℝ (f p.1) p.2)
      (Set.univ : Set (ℝ × E)) := by
    have h := kDt (f := f)
      (s := (Set.univ : Set ℝ)) (u := (Set.univ : Set E))
      (by rwa [Set.univ_prod_univ]) isOpen_univ isOpen_univ
    rwa [Set.univ_prod_univ] at h
  have amZ : Qb (fun t : ℝ => (t, Φ ⟨x, t⟩)) (Icc tmin tmax) :=
    continuousOn_id.prodMk (an1.nGr x hx)
  have hmaps : MapsTo (fun t : ℝ => (t, Φ ⟨x, t⟩)) (Icc tmin tmax) Set.univ :=
    fun _ _ => mem_univ _
  exact hpartial.comp amZ hmaps
end bZm
end Poincare.ODE.aOT
end
end
section
noncomputable section
open Set Metric
open scoped ContDiff
namespace Poincare.ODE.Plane
private abbrev E2 := Qg ℝ (Fin 2)
theorem sf8
    {V : E2 → E2} (hV : Qh ℝ ∞ V) (hne : ∀ x, V x ≠ 0)
    {K : Set E2} (hK : Qn K) :
    ∃ W : E2 → E2, Qh ℝ ∞ W ∧ (∀ x, W x ≠ 0) ∧ EqOn W V K ∧
      ∃ (S : Set E2) (v : E2), Qn S ∧ ∀ x, x ∉ S → W x = v := by
  let e : E2 ≃L[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let f : E2 → ℂ := fun x => e (V x)
  have hf : Qh ℝ ∞ f := e.contDiff.comp hV
  have hfne (x : E2) : f x ≠ 0 := by simpa [f] using hne x
  obtain ⟨L, hL, _, hexp⟩ := Poincare.Complex.nF2 hf hfne
    0 (Complex.log (f 0)) (Complex.exp_log (hfne 0))
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_le
  let χ : Qx (0 : E2) := ⟨R, R + 1, hR, by linarith⟩
  let W : E2 → E2 := fun x => e.symm (Complex.exp (χ x • L x))
  refine ⟨W, e.symm.contDiff.comp ((χ.contDiff.smul hL).cexp), ?_, ?_,
    closedBall 0 (R + 1), e.symm 1, isCompact_closedBall _ _, ?_⟩
  · intro x hx
    have : Complex.exp (χ x • L x) = 0 :=
      e.symm.injective (hx.trans (map_zero e.symm).symm)
    exact Complex.exp_ne_zero _ this
  · intro x hx
    have hχ : χ x = 1 := χ.one_of_mem_closedBall
      (by simpa only [mem_closedBall, dist_zero_right] using hKR x hx)
    simp [W, hχ, hexp, f]
  · intro x hx
    have hχ : χ x = 0 := χ.zero_of_le_dist (le_of_lt (lt_of_not_ge hx))
    simp [W, hχ]
end Poincare.ODE.Plane
end
end
section
noncomputable section
open Set UniformSpace Metric Topology
namespace Poincare.Analysis.Dirichlet
variable {V H : Type*} [SeminormedAddCommGroup V] [Qf ℝ V]
  [Qa H] [Qf ℝ H] [Qk H]
theorem tnk (j : V →L[ℝ] H)
    (hj : Ql j) : Ql (completionMap j) := by
  obtain ⟨K, hK, hsub⟩ := hj.image_closedBall_subset_compact (f := j.toLinearMap) 1
  refine (isCompactOperator_iff_image_ball_subset_compact
    (completionMap j).toLinearMap zero_lt_one).mpr ⟨K, hK, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hclosed : IsClosed {v : Completion V | ‖v‖ < 1 → completionMap j v ∈ K} := by
    have heq : {v : Completion V | ‖v‖ < 1 → completionMap j v ∈ K} =
        {v | 1 ≤ ‖v‖} ∪ (completionMap j) ⁻¹' K := by
      ext v
      simp only [mem_ofPred_eq, mem_union, mem_preimage, imp_iff_not_or, not_lt]
    rw [heq]
    exact ((isClosed_le continuous_const continuous_norm).union
        (hK.isClosed.preimage (completionMap j).continuous))
  have hall : ∀ v : Completion V, ‖v‖ < 1 → completionMap j v ∈ K := by
    intro v
    induction v using Completion.induction_on with
    | hp => exact hclosed
    | ih v =>
      intro hv
      rw [completionMap_coe]
      exact hsub ⟨v, by simpa using hv.le, rfl⟩
  exact hall u (by simpa using hu)
end Poincare.Analysis.Dirichlet
end
end
section
open Set
open scoped Topology
namespace Poincare.acI.Dirichlet
private lemma nyx {f : ℝ → ℝ} {f' a b t : ℝ}
    (ht : t ∈ Ioc a b) (hmax : IsMaxOn f (Icc a b) t)
    (hd : Qr f f' (Icc a b) t) : 0 ≤ f' := by
  have hcone : a - t ∈ posTangentConeAt (Icc a b) t :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a b).segment_subset ⟨ht.1.le, ht.2⟩ ⟨le_rfl, ht.1.le.trans ht.2⟩)
  have h := hmax.localize.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt hcone
  change (a - t) * f' ≤ 0 at h
  nlinarith [ht.1]
theorem dyL
    {A : Type*} [Qc A] [CompactSpace A] {s : Set A}
    {F F' : A → ℝ → ℝ} {K a b : ℝ}
    (hF : Qb (Function.uncurry F) (univ ×ˢ Icc a b))
    (hderiv : ∀ q ∈ s, ∀ t ∈ Ioc a b,
      Qr (F q) (F' q t) (Icc a b) t)
    (hmax : ∀ q ∈ s, ∀ t ∈ Ioc a b, 0 < F q t →
      (∀ p, F p t ≤ F q t) → F' q t ≤ K * F q t)
    (fq : ∀ q ∉ s, ∀ t ∈ Icc a b, F q t ≤ 0)
    (oC : ∀ q, F q a ≤ 0) :
    ∀ q t, t ∈ Icc a b → F q t ≤ 0 := by
  intro q t ht
  by_contra atw
  have hpos : 0 < F q t := lt_of_not_ge atw
  let G : A × ℝ → ℝ := fun p => Real.exp (-(K + 1) * (p.2 - a)) * F p.1 p.2
  have hG : Qb G (univ ×ˢ Icc a b) :=
    (show Continuous (fun p : A × ℝ => Real.exp (-(K + 1) * (p.2 - a))) by
      fun_prop).continuousOn.mul hF
  obtain ⟨⟨p, r⟩, hr, hpr⟩ :=
    (isCompact_univ.prod isCompact_Icc).exists_isMaxOn ⟨(q, t), trivial, ht⟩ hG
  have ad5k : G (q, t) ≤ G (p, r) := hpr ⟨trivial, ht⟩
  have hGr : 0 < G (p, r) :=
    (mul_pos (Real.exp_pos _) hpos).trans_le ad5k
  have hFr : 0 < F p r := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hGr
  have hps : p ∈ s := by
    by_contra hp
    exact (not_lt_of_ge (fq p hp r hr.2)) hFr
  have har : a < r := lt_of_le_of_ne hr.2.1 (by
    intro heq
    subst r
    exact (not_lt_of_ge (oC p)) hFr)
  have hr' : r ∈ Ioc a b := ⟨har, hr.2.2⟩
  have oD : ∀ z, F z r ≤ F p r := by
    intro z
    have h := hpr (a := (z, r)) ⟨trivial, hr.2⟩
    change G (z, r) ≤ G (p, r) at h
    exact (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp h
  have htime : IsMaxOn (fun z => G (p, z)) (Icc a b) r :=
    fun z hz => hpr (a := (p, z)) ⟨trivial, hz⟩
  have hexp : Qq (fun z : ℝ => Real.exp (-(K + 1) * (z - a)))
      (Real.exp (-(K + 1) * (r - a)) * (-(K + 1))) r := by
    simpa [id_eq] using (((hasDerivAt_id r).sub_const a).const_mul (-(K + 1))).exp
  have hge := nyx hr' htime
    (hexp.hasDerivWithinAt.mul (hderiv p hps r hr'))
  have hle := hmax p hps r hr' hFr oD
  have adTX := Real.exp_pos (-(K + 1) * (r - a))
  nlinarith
end Poincare.acI.Dirichlet
end
section
noncomputable section
namespace Poincare.Analysis.Dirichlet.Spectral
open Filter
open scoped _root_.Topology _root_.InnerProductSpace NNReal
variable {ι H : Type*} [Qa H] [Qf ℝ H]
theorem r95 (k : ℕ) {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    a ^ k * Real.exp (-a * t) ≤ (k.factorial : ℝ) / t ^ k := by
  have h := Real.pow_div_factorial_le_exp (a * t) (mul_nonneg ha ht.le) k
  have hfac : (0 : ℝ) < k.factorial := by positivity
  rw [div_le_iff₀ hfac] at h
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(a * t))).le
  rw [mul_assoc, mul_comm (k.factorial : ℝ), ← mul_assoc,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h'
  apply (le_div_iff₀ (pow_pos ht k)).mpr
  calc
    a ^ k * Real.exp (-a * t) * t ^ k = (a * t) ^ k * Real.exp (-(a * t)) := by
      rw [mul_pow, neg_mul]; ring
    _ ≤ (k.factorial : ℝ) := h'
private theorem kBF (lam : ι → ℝ≥0) (k : ℕ) {t : ℝ} (ht : 0 < t)
    (i : ι) (r : ℝ) :
    ‖((lam i : ℝ) ^ k * Real.exp (-(lam i : ℝ) * t)) * r‖ ≤
      ((k.factorial : ℝ) / t ^ k) * ‖r‖ := by
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (r95 k ht (lam i).coe_nonneg) (norm_nonneg _)
private def r96 (lam : ι → ℝ≥0) (k : ℕ) (t : ℝ) (ht : 0 < t) :
    lp (fun _ : ι => ℝ) 2 →L[ℝ] lp (fun _ : ι => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => (lam i : ℝ) ^ k * Real.exp (-(lam i : ℝ) * t) * x i,
        (x.property.norm.const_mul ((k.factorial : ℝ) / t ^ k)).mono
          (fun i => kBF lam k ht i _)⟩
      map_add' := by
        intro x y; ext i
        change _ * (x i + y i) = _ * x i + _ * y i
        ring
      map_smul' := by
        intro r x; ext i
        change _ * (r * x i) = r * (_ * x i)
        ring }
    ((k.factorial : ℝ) / t ^ k) (fun x => by
      have hb : 0 ≤ (k.factorial : ℝ) / t ^ k := by positivity
      have hn := lp.norm_mono (p := 2) (by norm_num)
        (x := (⟨_, (x.property.norm.const_mul ((k.factorial : ℝ) / t ^ k)).mono
          (fun i => kBF lam k ht i _)⟩ : lp (fun _ : ι => ℝ) 2))
        (y := ((k.factorial : ℝ) / t ^ k) • x) (fun i => by
          simpa [norm_smul, Real.norm_of_nonneg hb] using kBF lam k ht i (x i))
      simpa [norm_smul, Real.norm_of_nonneg hb] using hn)
def b42 (b : Qz ι ℝ H) (lam : ι → ℝ≥0) (k : ℕ) (t : ℝ) : H →L[ℝ] H :=
  if ht : 0 < t then
    b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((r96 lam k t ht).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)
  else 0
theorem fbZ (b : Qz ι ℝ H) (lam : ι → ℝ≥0) (k : ℕ)
    {t : ℝ} (ht : 0 < t) (u : H) (i : ι) :
    b.repr (b42 b lam k t u) i =
      (lam i : ℝ) ^ k * Real.exp (-(lam i : ℝ) * t) * b.repr u i := by
  simp only [b42, dif_pos ht]
  change b.repr (b.repr.symm (r96 lam k t ht (b.repr u))) i = _
  rw [b.repr.apply_symm_apply]
  rfl
private theorem r97 (b : Qz ι ℝ H) (u v : H) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖b.repr v i‖ ≤ C * ‖b.repr u i‖) : ‖v‖ ≤ C * ‖u‖ := by
  have hn := lp.norm_mono (p := 2) (by norm_num)
    (x := b.repr v) (y := C • b.repr u) (fun i => by
      simpa [norm_smul, Real.norm_of_nonneg hC] using h i)
  simpa [norm_smul, Real.norm_of_nonneg hC] using hn
theorem n8V (b : Qz ι ℝ H) (lam : ι → ℝ≥0) (k : ℕ)
    {t : ℝ} (ht : 0 < t) : ‖b42 b lam k t‖ ≤ (k.factorial : ℝ) / t ^ k := by
  apply (b42 b lam k t).opNorm_le_bound (by positivity)
  intro u
  apply r97 b u _ (by positivity)
  intro i
  rw [fbZ b lam k ht]
  exact kBF lam k ht i _
theorem n8U (b : Qz ι ℝ H) (lam : ι → ℝ≥0)
    {t : ℝ} (ht : 0 < t) : b42 b lam 0 t = aKK b lam t.toNNReal := by
  ext u
  apply b.repr.injective
  ext i
  simp [fbZ b lam 0 ht, eKb, Real.coe_toNNReal _ ht.le]
private theorem ad5t (s : ℝ) :
    |Real.exp s - 1 - s| ≤ s ^ 2 * Real.exp |s| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (s : ℂ) 2
  have heq : Complex.exp (s : ℂ) - (1 + (s : ℂ)) =
      ((Real.exp s - 1 - s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]
    push_cast
    ring
  have hsum : ∑ m ∈ Finset.range 2, (s : ℂ) ^ m / (m.factorial : ℂ) = 1 + (s : ℂ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, heq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs] at h
  exact h
private theorem ad5u (k : ℕ) {t h a : ℝ}
    (ht : 0 < t) (hh : |h| ≤ t / 2) (ha : 0 ≤ a) :
    |a ^ k * (Real.exp (-a * (t + h)) - Real.exp (-a * t) +
        a * h * Real.exp (-a * t))| ≤
      ((k + 2).factorial : ℝ) / (t / 2) ^ (k + 2) * h ^ 2 := by
  have hf : Real.exp (-a * (t + h)) - Real.exp (-a * t) +
      a * h * Real.exp (-a * t) =
      Real.exp (-a * t) * (Real.exp (-a * h) - 1 - (-a * h)) := by
    rw [mul_add, Real.exp_add]
    ring
  have cYf := ad5t (-a * h)
  rw [abs_mul, abs_neg, abs_of_nonneg ha, mul_pow, neg_sq] at cYf
  have htime : t / 2 ≤ t - |h| := by linarith
  have hexp : Real.exp (-a * (t - |h|)) ≤ Real.exp (-a * (t / 2)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left htime (neg_nonpos.mpr ha)
  calc
    |a ^ k * (Real.exp (-a * (t + h)) - Real.exp (-a * t) +
        a * h * Real.exp (-a * t))| =
        a ^ k * Real.exp (-a * t) * |Real.exp (-a * h) - 1 - (-a * h)| := by
      rw [hf, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ha k),
        abs_of_pos (Real.exp_pos _)]
      ring
    _ ≤ a ^ k * Real.exp (-a * t) * (a ^ 2 * h ^ 2 * Real.exp (a * |h|)) :=
      mul_le_mul_of_nonneg_left cYf (by positivity)
    _ = a ^ (k + 2) * Real.exp (-a * (t - |h|)) * h ^ 2 := by
      rw [show -a * (t - |h|) = -a * t + a * |h| by ring, Real.exp_add, pow_add]
      ring
    _ ≤ a ^ (k + 2) * Real.exp (-a * (t / 2)) * h ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (pow_nonneg ha _)) (sq_nonneg h)
    _ ≤ ((k + 2).factorial : ℝ) / (t / 2) ^ (k + 2) * h ^ 2 :=
      mul_le_mul_of_nonneg_right (r95 (k + 2) (by linarith) ha) (sq_nonneg h)
theorem ad5v (b : Qz ι ℝ H) (lam : ι → ℝ≥0)
    (k : ℕ) {t h : ℝ} (ht : 0 < t) (hh : |h| ≤ t / 2) :
    ‖b42 b lam k (t + h) - b42 b lam k t +
        h • b42 b lam (k + 1) t‖ ≤
      ((k + 2).factorial : ℝ) / (t / 2) ^ (k + 2) * h ^ 2 := by
  have hth : 0 < t + h := by
    have := (abs_le.mp hh).1
    linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply r97 b u _ (by positivity)
  intro i
  change ‖b.repr (b42 b lam k (t + h) u - b42 b lam k t u +
    h • b42 b lam (k + 1) t u) i‖ ≤ _
  simp only [map_add, map_sub, map_smul, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    fbZ b lam k hth, fbZ b lam k ht,
    fbZ b lam (k + 1) ht]
  have heq : (lam i : ℝ) ^ k * Real.exp (-(lam i : ℝ) * (t + h)) * b.repr u i -
        (lam i : ℝ) ^ k * Real.exp (-(lam i : ℝ) * t) * b.repr u i +
        h * ((lam i : ℝ) ^ (k + 1) * Real.exp (-(lam i : ℝ) * t) * b.repr u i) =
      ((lam i : ℝ) ^ k * (Real.exp (-(lam i : ℝ) * (t + h)) -
        Real.exp (-(lam i : ℝ) * t) +
        (lam i : ℝ) * h * Real.exp (-(lam i : ℝ) * t))) * b.repr u i := by
    rw [pow_succ]
    ring
  rw [heq, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (ad5u k ht hh (lam i).coe_nonneg)
    (norm_nonneg _)
theorem jmN (b : Qz ι ℝ H) (lam : ι → ℝ≥0) (k : ℕ)
    {t : ℝ} (ht : 0 < t) :
    Qq (fun s : ℝ => b42 b lam k s) (-b42 b lam (k + 1) t) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let C : ℝ := ((k + 2).factorial : ℝ) / (t / 2) ^ (k + 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC1 : 0 < C + 1 := by positivity
  have hδ : 0 < min (t / 2) (ε / (C + 1)) :=
    lt_min (by linarith) (div_pos hε hC1)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_min_iff] at hh
  have hbound := ad5v b lam k ht hh.1.le
  rw [smul_neg, sub_neg_eq_add]
  apply le_trans hbound
  change C * h ^ 2 ≤ ε * ‖h‖
  rw [Real.norm_eq_abs, ← sq_abs, pow_two, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg h)
  have cQ : |h| * (C + 1) < ε := (lt_div_iff₀ hC1).mp hh.2
  nlinarith [abs_nonneg h]
theorem ad5w (b : Qz ι ℝ H) (lam : ι → ℝ≥0)
    {t : ℝ} (ht : 0 < t) :
    Qq (fun s : ℝ => aKK b lam s.toNNReal) (-b42 b lam 1 t) t := by
  apply (jmN b lam 0 ht).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (n8U b lam hs).symm
theorem tmY (b : Qz ι ℝ H) (lam : ι → ℝ≥0)
    {t : ℝ} (ht : 0 < t) (u : H) :
    Qq (fun s : ℝ => aKK b lam s.toNNReal u) (-b42 b lam 1 t u) t := by
  exact (ad5w b lam ht).clm_apply (hasDerivAt_const t u) |>.congr_deriv (by simp)
end Poincare.Analysis.Dirichlet.Spectral
end
end
section
open Set
namespace Poincare.acI
theorem wzG
    {X : Type*} [Qc X]
    {F F' : X → ℝ → ℝ} {a b : ℝ} {K : Set X} (hK : Qn K)
    (hF : Qb (Function.uncurry F) (univ ×ˢ Icc a b))
    (hderiv : ∀ q t, t ∈ Ioc a b →
      Qr (F q) (F' q t) (Icc a b) t)
    (kS : ∀ q t, t ∈ Ioc a b → F q t = 0 →
      (∀ p, 0 ≤ F p t) → 0 < F' q t)
    (oC : ∀ q, 0 < F q a)
    (abY : ∀ q ∉ K, ∀ t ∈ Icc a b, 0 < F q t) :
    ∀ q t, t ∈ Icc a b → 0 < F q t := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have htime (q : X) : Qb (F q) (Icc a b) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨trivial, hs⟩)
  have hroot (q : X) {t : ℝ} (ht : t ∈ Icc a b) (hqt : F q t ≤ 0) :
      ∃ s ∈ Icc a t, F q s = 0 :=
    intermediate_value_Icc' ht.1
      ((htime q).mono (Icc_subset_Icc_right ht.2)) ⟨hqt, (oC q).le⟩
  have kqk (q : X) {t : ℝ} (ht : t ∈ Icc a b) (hz : F q t = 0) :
      q ∈ K := by
    by_contra hq
    have hp := abY q hq t ht
    linarith
  let Z : Set (K × Icc a b) := {z | F z.1 z.2 = 0}
  have hcont : Qi (fun z : K × Icc a b => F z.1 z.2) :=
    hF.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨trivial, z.2.property⟩)
  have hZ : Qn Z := (isClosed_eq hcont continuous_const).isCompact
  intro q t ht
  by_contra hpos
  obtain ⟨r, hr, hqr⟩ := hroot q ht (le_of_not_gt hpos)
  have hr' : r ∈ Icc a b := ⟨hr.1, hr.2.trans ht.2⟩
  have hne : Z.Nonempty := ⟨(⟨q, kqk q hr' hqr⟩, ⟨r, hr'⟩), hqr⟩
  obtain ⟨z, hz, hmin⟩ := hZ.exists_isMinOn hne
    (continuous_subtype_val.comp continuous_snd).continuousOn
  have haz : a < (z.2 : ℝ) := lt_of_le_of_ne z.2.property.1 (by
    intro heq
    have hp := oC z.1
    change F z.1 z.2 = 0 at hz
    rw [← heq] at hz
    linarith)
  have hnonneg (p : X) {s : ℝ} (hs : s ∈ Icc a (z.2 : ℝ)) :
      0 ≤ F p s := by
    by_contra hp
    have hneg : F p s < 0 := lt_of_not_ge hp
    have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans z.2.property.2⟩
    obtain ⟨r, hr, hpr⟩ := hroot p hs' hneg.le
    have hrs : r < s := lt_of_le_of_ne hr.2 (by
      intro heq
      rw [heq] at hpr
      linarith)
    have hr' : r ∈ Icc a b := ⟨hr.1, hr.2.trans hs'.2⟩
    have hm := hmin (a := (⟨p, kqk p hr' hpr⟩, ⟨r, hr'⟩)) hpr
    exact (not_lt_of_ge hm) (hrs.trans_le hs.2)
  have hzt : (z.2 : ℝ) ∈ Ioc a b := ⟨haz, z.2.property.2⟩
  have hder := (hderiv z.1 z.2 hzt).mono
    (Icc_subset_Icc_right z.2.property.2)
  have adTY : IsMinOn (F z.1) (Icc a (z.2 : ℝ)) z.2 := by
    intro s hs
    change F z.1 z.2 ≤ F z.1 s
    rw [show F z.1 z.2 = 0 from hz]
    exact hnonneg z.1 hs
  have hcone : a - (z.2 : ℝ) ∈ posTangentConeAt (Icc a (z.2 : ℝ)) z.2 :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a (z.2 : ℝ)).segment_subset ⟨haz.le, le_rfl⟩ ⟨le_rfl, haz.le⟩)
  have hd := adTY.localize.hasFDerivWithinAt_nonneg hder.hasFDerivWithinAt hcone
  change 0 ≤ (a - (z.2 : ℝ)) * F' z.1 z.2 at hd
  have hp := kS z.1 z.2 hzt hz
    (fun p => hnonneg p ⟨haz.le, le_rfl⟩)
  nlinarith
end Poincare.acI
end
section
noncomputable section
set_option maxSynthPendingDepth 3
open scoped ContDiff RealInnerProductSpace BigOperators
namespace Poincare.acI.Interior
variable {E F : Type*} [Qa E] [Qe ℝ E]
  [Qa F] [Qe ℝ F]
theorem adVf {χ : E → ℝ} {f : E → F}
    (hχ : Qh ℝ ∞ χ) (hf : Qh ℝ ∞ f) (x v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => χ y • f y)) x v w =
      χ x • fderiv ℝ (fderiv ℝ f) x v w +
      fderiv ℝ χ x v • fderiv ℝ f x w +
      fderiv ℝ χ x w • fderiv ℝ f x v +
      fderiv ℝ (fderiv ℝ χ) x v w • f x := by
  have hχd := hχ.differentiable (by simp)
  have hfd := hf.differentiable (by simp)
  have hdχ := (hχ.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).differentiable (by simp)
  have hdf := (hf.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).differentiable (by simp)
  have h₁ := (hχd x).hasFDerivAt.smul (hdf x).hasFDerivAt
  have h₂ := (ContinuousLinearMap.smulRightL ℝ E F).hasFDerivAt_of_bilinear
    (hdχ x).hasFDerivAt (hfd x).hasFDerivAt
  have heq : fderiv ℝ (fun y => χ y • f y) =
      fun y => χ y • fderiv ℝ f y + (fderiv ℝ χ y).smulRight (f y) := by
    funext y
    exact fderiv_fun_smul (hχd y) (hfd y)
  rw [heq]
  have hsum := h₁.add h₂
  have r6E := hsum.fderiv
  change fderiv ℝ (fun y => χ y • fderiv ℝ f y + (fderiv ℝ χ y).smulRight (f y)) x = _ at r6E
  rw [r6E]
  simp [ContinuousLinearMap.precompR, add_assoc]
theorem r6k {χ : E → ℝ} {f : E → F}
    (hχ : Qh ℝ ∞ χ) (hf : Qh ℝ ∞ f) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fun y => χ y • f y)) x -
      χ x • fderiv ℝ (fderiv ℝ f) x‖ ≤
      2 * ‖fderiv ℝ χ x‖ * ‖fderiv ℝ f x‖ +
        ‖fderiv ℝ (fderiv ℝ χ) x‖ * ‖f x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  simp only [_root_.sub_apply, _root_.smul_apply,
    adVf hχ hf]
  have heq : χ x • fderiv ℝ (fderiv ℝ f) x v w +
      fderiv ℝ χ x v • fderiv ℝ f x w +
      fderiv ℝ χ x w • fderiv ℝ f x v +
      fderiv ℝ (fderiv ℝ χ) x v w • f x - χ x • fderiv ℝ (fderiv ℝ f) x v w =
      fderiv ℝ χ x v • fderiv ℝ f x w + fderiv ℝ χ x w • fderiv ℝ f x v +
      fderiv ℝ (fderiv ℝ χ) x v w • f x := by abel
  rw [heq]
  calc
    _ ≤ ‖fderiv ℝ χ x v • fderiv ℝ f x w‖ + ‖fderiv ℝ χ x w • fderiv ℝ f x v‖ +
        ‖fderiv ℝ (fderiv ℝ χ) x v w • f x‖ := norm_add₃_le
    _ ≤ (‖fderiv ℝ χ x‖ * ‖v‖) * (‖fderiv ℝ f x‖ * ‖w‖) +
        (‖fderiv ℝ χ x‖ * ‖w‖) * (‖fderiv ℝ f x‖ * ‖v‖) +
        ((‖fderiv ℝ (fderiv ℝ χ) x‖ * ‖v‖) * ‖w‖) * ‖f x‖ := by
      simp only [norm_smul]
      gcongr <;> first | exact ContinuousLinearMap.le_opNorm _ _ |
        exact ContinuousLinearMap.le_opNorm₂ _ _ _
    _ = _ := by ring
theorem adUl {χ : E × ℝ → ℝ} {f : E × ℝ → F}
    (hχ : Qh ℝ ∞ χ) (hf : Qh ℝ ∞ f) (p : E × ℝ) :
    azY (fun q => χ q • f q) p =
      χ p • azY f p + azY χ p • f p := by
  have h := (c8d (hχ.differentiable (by simp)) p.1 p.2).smul
    (c8d (hf.differentiable (by simp)) p.1 p.2)
  exact (c8d ((hχ.smul hf).differentiable (by simp)) p.1 p.2).unique h
section Principal
end Principal
end Poincare.acI.Interior
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace
namespace Poincare.acI.Interior.Kernel
section adV8
variable {V F : Type*}
  [Qa V] [Qf ℝ V] [FiniteDimensional ℝ V]
  [Qd V] [Qm V]
  [Qa F] [Qe ℝ F] [Qk F]
def e7g (η : V → ℝ) (u : Qv V F) (x : V) : F :=
  ∫ y, η y • u (x - y)
omit [Qk F] in
theorem r62 {η : V → ℝ} (hη : Integrable η)
    (u : Qv V F) (x : V) :
    ‖e7g η u x‖ ≤ (∫ y, ‖η y‖) * ‖u‖ := by
  unfold e7g
  calc
    ‖∫ y, η y • u (x - y)‖
        ≤ ∫ y, ‖η y‖ * ‖u‖ :=
      norm_integral_le_of_norm_le (hη.norm.mul_const ‖u‖)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm (x - y))
            (norm_nonneg _))
    _ = (∫ y, ‖η y‖) * ‖u‖ := by rw [integral_mul_const]
end adV8
section adV9
variable {V F : Type*}
  [Qa V] [Qf ℝ V] [FiniteDimensional ℝ V]
  [Qd V] [Qm V]
  [Nontrivial V]
  [Qa F] [Qe ℝ F] [Qk F]
def eln (t : ℝ) (u : Qv V F) (x : V) : F :=
  e7g (eFK t) u x
def b4R (t : ℝ) (v : V) (u : Qv V F) (x : V) : F :=
  e7g (cqp t v) u x
def n0O (t : ℝ) (v w : V) (u : Qv V F) (x : V) : F :=
  e7g (aYF t v w) u x
omit [Qk F] in
theorem kPv {t : ℝ} (ht : 0 < t) (v : V)
    (u : Qv V F) (x : V) :
    ‖b4R t v u x‖ ≤
      (‖v‖ * (afG t)⁻¹ * b0a V) * ‖u‖ := by
  refine (r62 (i9a ht v) u x).trans ?_
  exact mul_le_mul_of_nonneg_right (adVR ht v) (norm_nonneg _)
omit [Qk F] in
theorem s2S {t : ℝ} (ht : 0 < t) (v w : V)
    (u : Qv V F) (x : V) :
    ‖n0O t v w u x‖ ≤
      (‖v‖ * ‖w‖ * t⁻¹ * bEP V) * ‖u‖ := by
  refine (r62 (i9b ht v w) u x).trans ?_
  exact mul_le_mul_of_nonneg_right (r6R ht v w) (norm_nonneg _)
end adV9
end Poincare.acI.Interior.Kernel
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Real
open scoped ENNReal RealInnerProductSpace NNReal
namespace Poincare.acI.Interior.Kernel
section adWr
variable {V : Type*}
  [Qa V] [Qf ℝ V] [FiniteDimensional ℝ V]
  [Qd V] [Qm V]
  [Nontrivial V]
theorem adWs {t : ℝ} (ht : 0 < t) (v w : V) :
    ∫ x : V, aYF t v w x = 0 := by
  have hder : ∀ x : V,
      fderiv ℝ (cqp t v) x w = aYF t v w x := by
    intro x
    rw [(nyQ v x).fderiv, nyP]
  have aqU :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure V))
      (f := fun _ : V => (1 : ℝ)) (g := cqp t v) (v := w)
      (by
        have hzero :
            (fun x : V => (fderiv ℝ (fun _ : V => (1 : ℝ)) x) w *
              cqp t v x) = 0 := by
          funext x
          rw [fderiv_const_apply, zero_apply, zero_mul]
          rfl
        rw [hzero]
        exact integrable_zero V ℝ (volume : Measure V))
      (by simpa only [one_mul, hder] using i9b ht v w)
      (by simpa only [one_mul] using i9a ht v)
      (fun x _ => differentiableAt_const (𝕜 := ℝ) (x := x) (1 : ℝ))
      (fun x _ => (nyQ v x).differentiableAt)
  simpa only [one_mul, hder, fderiv_const_apply, zero_apply,
    zero_mul, integral_zero, neg_zero] using aqU
end adWr
section adWt
variable {V : Type*}
  [Qa V] [Qf ℝ V] [FiniteDimensional ℝ V]
  [Qd V] [Qm V]
  [Nontrivial V]
def fAF (x : V) : ℝ :=
  Real.sqrt ‖x‖ * bsd x
omit [FiniteDimensional ℝ V] [Qd V] [Qm V] [Nontrivial V] in
theorem r69 (x : V) : 0 ≤ fAF x := by
  unfold fAF
  exact mul_nonneg (Real.sqrt_nonneg _) (g24 x)
private theorem adWu :
    Integrable (fun x : V => ‖x‖ * bsd x) := by
  have h3 := (cYM (V := V) 3
    (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹)).const_mul
      ((4 : ℝ)⁻¹ * (aQ3 V)⁻¹)
  have h1 := (cYM (V := V) 1
    (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹)).const_mul
      ((2 : ℝ)⁻¹ * (aQ3 V)⁻¹)
  have heq : (fun x : V => ‖x‖ * bsd x) = fun x : V =>
      ((4 : ℝ)⁻¹ * (aQ3 V)⁻¹) *
          (‖x‖ ^ 3 * Real.exp (-(4 : ℝ)⁻¹ * ‖x‖ ^ 2)) +
        ((2 : ℝ)⁻¹ * (aQ3 V)⁻¹) *
          (‖x‖ ^ 1 * Real.exp (-(4 : ℝ)⁻¹ * ‖x‖ ^ 2)) := by
    funext x
    unfold bsd auo
    ring
  rw [heq]
  exact h3.add h1
theorem adWv : Integrable (fAF : V → ℝ) := by
  have arJ : Integrable (fun x : V => (1 + ‖x‖) * bsd x) := by
    have h := (nyN (V := V)).add (adWu (V := V))
    have heq : (fun x : V => (1 + ‖x‖) * bsd x) =
        fun x : V => bsd x + ‖x‖ * bsd x := by
      funext x
      ring
    rw [heq]
    exact h
  refine arJ.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold fAF bsd auo aQ3
    fun_prop
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (r69 x)]
  have yT : Real.sqrt ‖x‖ ≤ 1 + ‖x‖ := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [norm_nonneg x]
  exact mul_le_mul_of_nonneg_right yT (g24 x)
def dNv (V : Type*) [Qa V] [Qf ℝ V]
    [FiniteDimensional ℝ V] [Qd V] [Qm V] : ℝ :=
  ∫ x : V, fAF x
omit [Nontrivial V] in
theorem kPy : 0 ≤ dNv V :=
  integral_nonneg r69
def eFO (t : ℝ) (x : V) : ℝ :=
  ((afG t) ^ Module.finrank ℝ V)⁻¹ * t⁻¹ *
    Real.sqrt (afG t) * fAF ((afG t)⁻¹ • x)
omit [Qd V] [Qm V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem adWw {t : ℝ} (ht : 0 < t) (x : V) :
    eFO t x = Real.sqrt ‖x‖ * bRz t x := by
  have hr : 0 < afG t := a1q ht
  have hx : x = afG t • ((afG t)⁻¹ • x) := by
    simp [hr.ne']
  have yT : Real.sqrt ‖x‖ =
      Real.sqrt (afG t) * Real.sqrt ‖(afG t)⁻¹ • x‖ := by
    calc
      Real.sqrt ‖x‖ = Real.sqrt ‖afG t • ((afG t)⁻¹ • x)‖ :=
        congrArg (fun z : V => Real.sqrt ‖z‖) hx
      _ = Real.sqrt (afG t * ‖(afG t)⁻¹ • x‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      _ = Real.sqrt (afG t) * Real.sqrt ‖(afG t)⁻¹ • x‖ :=
        Real.sqrt_mul hr.le _
  unfold eFO bRz fAF
  have aek : afG t ^ 2 = t := by
    simpa [afG] using Real.sq_sqrt ht.le
  have jg : t⁻¹ = (afG t)⁻¹ * (afG t)⁻¹ := by
    field_simp [hr.ne', ht.ne']
    nlinarith [aek]
  rw [yT, jg]
  ring
theorem r7a {t : ℝ} (ht : 0 < t) :
    Integrable (eFO t : V → ℝ) := by
  unfold eFO
  exact (adWv (V := V)).comp_smul
    (inv_ne_zero (a1q ht).ne') |>.const_mul _
omit [Nontrivial V] in
theorem adWx {t : ℝ} (ht : 0 < t) :
    ∫ x : V, eFO t x =
      t⁻¹ * Real.sqrt (afG t) * dNv V := by
  have hr : 0 < afG t := a1q ht
  unfold eFO dNv
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V) fAF hr.le]
  simp only [smul_eq_mul]
  field_simp [hr.ne']
def crv (t : ℝ) : ℝ :=
  t ^ (-(3 : ℝ) / 4)
theorem adWy {t : ℝ} (ht : 0 < t) :
    t⁻¹ * Real.sqrt (afG t) = crv t := by
  unfold crv afG
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg_one,
    ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
  congr 1
  ring
end adWt
section adWz
variable {V F : Type*}
  [Qa V] [Qf ℝ V] [FiniteDimensional ℝ V]
  [Qd V] [Qm V]
  [Nontrivial V]
  [Qa F] [Qe ℝ F] [Qk F]
def kAN (t : ℝ) (v w : V) (f : V → F) (x : V) : F :=
  ∫ y : V, aYF t v w y • (f (x - y) - f x)
def bK9 (t : ℝ) (v w : V) (f : V → F) (x : V) : F :=
  ∫ y : V, aYF t v w y • f (x - y)
omit [Nontrivial V] [Qk F] in
theorem adV5 (t : ℝ) (v w : V) (f : V → F) (x : V) :
    bK9 t v w f x = bK9 t w v f x := by
  unfold bK9
  apply integral_congr_ae
  filter_upwards with y
  rw [adVO]
omit [Qf ℝ V] [FiniteDimensional ℝ V] [Qd V]
  [Qm V] [Nontrivial V] [Qe ℝ F] [Qk F] in
private theorem adWA {K : ℝ≥0} {f : V → F}
    (hf : HolderWith K (1 / 2 : ℝ≥0) f) (x y : V) :
    ‖f (x - y) - f x‖ ≤ (K : ℝ) * Real.sqrt ‖y‖ := by
  have hxy : dist (x - y) x = ‖y‖ := by
    rw [dist_eq_norm]
    have : (x - y) - x = -y := by abel
    rw [this, norm_neg]
  have h := hf.dist_le (x - y) x
  rw [dist_eq_norm, hxy] at h
  simpa [Real.sqrt_eq_rpow] using h
omit [FiniteDimensional ℝ V] [Qd V] [Qm V] [Nontrivial V] [Qk F] in
private theorem r7b {t : ℝ} (ht : 0 < t) {K : ℝ≥0}
    {f : V → F} (hf : HolderWith K (1 / 2 : ℝ≥0) f)
    (v w x y : V) :
    ‖aYF t v w y • (f (x - y) - f x)‖ ≤
      (‖v‖ * ‖w‖ * (K : ℝ)) * eFO t y := by
  calc
    ‖aYF t v w y • (f (x - y) - f x)‖
        = ‖aYF t v w y‖ * ‖f (x - y) - f x‖ := by
          rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖aYF t v w y‖ * ((K : ℝ) * Real.sqrt ‖y‖) :=
      mul_le_mul_of_nonneg_left (adWA hf x y) (norm_nonneg _)
    _ ≤ (‖v‖ * ‖w‖ * bRz t y) *
        ((K : ℝ) * Real.sqrt ‖y‖) := by
      gcongr
      exact g26 ht v w y
    _ = (‖v‖ * ‖w‖ * (K : ℝ)) * eFO t y := by
      rw [adWw ht]
      ring
omit [Qk F] in
theorem adWB {t : ℝ} (ht : 0 < t) {K : ℝ≥0}
    {f : V → F} (hf : HolderWith K (1 / 2 : ℝ≥0) f)
    (v w x : V) :
    Integrable (fun y : V => aYF t v w y • (f (x - y) - f x)) := by
  have hfcont : Continuous f := hf.continuous (by norm_num)
  have arJ : Integrable
      (fun y : V => (‖v‖ * ‖w‖ * (K : ℝ)) * eFO t y) :=
    (r7a (V := V) ht).const_mul _
  refine arJ.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold aYF cO4 auo aQ3 afG
    fun_prop
  · filter_upwards with y
    exact r7b ht hf v w x y
theorem kPs {t : ℝ} (ht : 0 < t) {K : ℝ≥0}
    {f : V → F} (hf : HolderWith K (1 / 2 : ℝ≥0) f)
    (v w x : V) :
    bK9 t v w f x = kAN t v w f x := by
  have hcancel := adWB ht hf v w x
  have hconst := (i9b ht v w).smul_const (f x)
  unfold bK9 kAN
  calc
    (∫ y : V, aYF t v w y • f (x - y)) =
        ∫ y : V, aYF t v w y • (f (x - y) - f x) +
          aYF t v w y • f x := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [smul_sub, sub_add_cancel]
    _ = (∫ y : V, aYF t v w y • (f (x - y) - f x)) +
          ∫ y : V, aYF t v w y • f x := integral_add hcancel hconst
    _ = ∫ y : V, aYF t v w y • (f (x - y) - f x) := by
      rw [integral_smul_const, adWs ht, zero_smul, add_zero]
omit [Qk F] in
theorem kPt {t : ℝ} (ht : 0 < t) {K : ℝ≥0}
    {f : V → F} (hf : HolderWith K (1 / 2 : ℝ≥0) f)
    (v w x : V) :
    ‖kAN t v w f x‖ ≤
      ‖v‖ * ‖w‖ * (K : ℝ) * crv t * dNv V := by
  unfold kAN
  calc
    ‖∫ y : V, aYF t v w y • (f (x - y) - f x)‖
        ≤ ∫ y : V, (‖v‖ * ‖w‖ * (K : ℝ)) * eFO t y :=
      norm_integral_le_of_norm_le
        ((r7a (V := V) ht).const_mul _)
        (Filter.Eventually.of_forall fun y => r7b ht hf v w x y)
    _ = (‖v‖ * ‖w‖ * (K : ℝ)) *
        (t⁻¹ * Real.sqrt (afG t) * dNv V) := by
      rw [integral_const_mul, adWx ht]
    _ = ‖v‖ * ‖w‖ * (K : ℝ) * crv t * dNv V := by
      rw [adWy ht]
      ring
end adWz
end Poincare.acI.Interior.Kernel
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace
namespace Poincare.acI.Interior.Kernel
section adVu
variable {V : Type*}
  [Qa V] [Qf ℝ V] [FiniteDimensional ℝ V]
  [Qd V] [Qm V]
  [Nontrivial V]
def fbb (u v w x : V) : ℝ :=
  (-(8 : ℝ)⁻¹ * ⟪x, u⟫ * ⟪x, v⟫ * ⟪x, w⟫ +
      (4 : ℝ)⁻¹ *
        (⟪u, v⟫ * ⟪x, w⟫ + ⟪u, w⟫ * ⟪x, v⟫ +
          ⟪v, w⟫ * ⟪x, u⟫)) *
    auo x
def eJv (v w x : V) : V →L[ℝ] ℝ :=
  (-(8 : ℝ)⁻¹ * ⟪x, v⟫ * ⟪x, w⟫ * auo x) • innerSL ℝ x +
    ((4 : ℝ)⁻¹ * ⟪x, w⟫ * auo x) • innerSL ℝ v +
      ((4 : ℝ)⁻¹ * ⟪x, v⟫ * auo x) • innerSL ℝ w +
        ((4 : ℝ)⁻¹ * ⟪v, w⟫ * auo x) • innerSL ℝ x
omit [FiniteDimensional ℝ V] [Qd V] [Qm V] [Nontrivial V] in
@[simp] theorem afFt (v w x u : V) :
    eJv v w x u = fbb u v w x := by
  simp only [eJv, add_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul]
  unfold fbb
  rw [real_inner_comm v u, real_inner_comm w u]
  ring
omit [FiniteDimensional ℝ V] [Qd V] [Qm V] [Nontrivial V] in
theorem adVv (v w x : V) :
    Qu (cO4 v w) (eJv v w x) x := by
  have hv : Qu (fun y : V => ⟪y, v⟫) (innerSL ℝ v) x := by
    simpa [real_inner_comm] using (innerSL ℝ v).hasFDerivAt
  have hw : Qu (fun y : V => ⟪y, w⟫) (innerSL ℝ w) x := by
    simpa [real_inner_comm] using (innerSL ℝ w).hasFDerivAt
  have hp := ((hv.mul hw).const_mul (4 : ℝ)⁻¹).sub_const
    ((2 : ℝ)⁻¹ * ⟪v, w⟫)
  have h := hp.mul (ghX x)
  have hfun :
      (fun y : V =>
        ((4 : ℝ)⁻¹ * (⟪y, v⟫ * ⟪y, w⟫) - (2 : ℝ)⁻¹ * ⟪v, w⟫) * auo y) =
        cO4 v w := by
    funext y
    simp only [cO4]
    ring
  have hderiv :
      ((4 : ℝ)⁻¹ * (⟪x, v⟫ * ⟪x, w⟫) - (2 : ℝ)⁻¹ * ⟪v, w⟫) • cXA x +
          auo x • (4 : ℝ)⁻¹ •
            (⟪x, v⟫ • innerSL ℝ w + ⟪x, w⟫ • innerSL ℝ v) =
        eJv v w x := by
    ext u
    simp only [cXA, eJv, add_apply,
      smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    ring
  rw [← hfun]
  exact h.congr_fderiv hderiv
def cyP (x : V) : ℝ :=
  ((8 : ℝ)⁻¹ * ‖x‖ ^ 3 + (3 / 4 : ℝ) * ‖x‖) * auo x
omit [FiniteDimensional ℝ V] [Qd V] [Qm V] [Nontrivial V] in
theorem n0G (x : V) : 0 ≤ cyP x := by
  unfold cyP
  exact mul_nonneg
    (add_nonneg
      (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg x) _))
      (mul_nonneg (by positivity) (norm_nonneg x)))
    (cxF x)
omit [FiniteDimensional ℝ V] [Qd V] [Qm V] [Nontrivial V] in
theorem adVw (u v w x : V) :
    ‖fbb u v w x‖ ≤ ‖u‖ * ‖v‖ * ‖w‖ * cyP x := by
  let A : ℝ := -(8 : ℝ)⁻¹ * ⟪x, u⟫ * ⟪x, v⟫ * ⟪x, w⟫
  let B : ℝ := (4 : ℝ)⁻¹ *
    (⟪u, v⟫ * ⟪x, w⟫ + ⟪u, w⟫ * ⟪x, v⟫ +
      ⟪v, w⟫ * ⟪x, u⟫)
  have hA : |A| ≤
      (8 : ℝ)⁻¹ * (‖x‖ * ‖u‖) * (‖x‖ * ‖v‖) * (‖x‖ * ‖w‖) := by
    dsimp [A]
    rw [abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (8 : ℝ)⁻¹)]
    gcongr
    · exact abs_real_inner_le_norm x u
    · exact abs_real_inner_le_norm x v
    · exact abs_real_inner_le_norm x w
  have huv : |⟪u, v⟫ * ⟪x, w⟫| ≤
      (‖u‖ * ‖v‖) * (‖x‖ * ‖w‖) := by
    rw [abs_mul]
    exact mul_le_mul (abs_real_inner_le_norm u v)
      (abs_real_inner_le_norm x w) (abs_nonneg _)
      (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  have huw : |⟪u, w⟫ * ⟪x, v⟫| ≤
      (‖u‖ * ‖w‖) * (‖x‖ * ‖v‖) := by
    rw [abs_mul]
    exact mul_le_mul (abs_real_inner_le_norm u w)
      (abs_real_inner_le_norm x v) (abs_nonneg _)
      (mul_nonneg (norm_nonneg u) (norm_nonneg w))
  have hvw : |⟪v, w⟫ * ⟪x, u⟫| ≤
      (‖v‖ * ‖w‖) * (‖x‖ * ‖u‖) := by
    rw [abs_mul]
    exact mul_le_mul (abs_real_inner_le_norm v w)
      (abs_real_inner_le_norm x u) (abs_nonneg _)
      (mul_nonneg (norm_nonneg v) (norm_nonneg w))
  have hB : |B| ≤ (3 / 4 : ℝ) * ‖x‖ * (‖u‖ * ‖v‖ * ‖w‖) := by
    dsimp [B]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
    calc
      (4 : ℝ)⁻¹ *
          |⟪u, v⟫ * ⟪x, w⟫ + ⟪u, w⟫ * ⟪x, v⟫ +
            ⟪v, w⟫ * ⟪x, u⟫| ≤
          (4 : ℝ)⁻¹ *
            (|⟪u, v⟫ * ⟪x, w⟫| + |⟪u, w⟫ * ⟪x, v⟫| +
              |⟪v, w⟫ * ⟪x, u⟫|) := by
        gcongr
        exact (abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) (le_refl _))
      _ ≤ (4 : ℝ)⁻¹ *
            ((‖u‖ * ‖v‖) * (‖x‖ * ‖w‖) +
              (‖u‖ * ‖w‖) * (‖x‖ * ‖v‖) +
                (‖v‖ * ‖w‖) * (‖x‖ * ‖u‖)) := by
        gcongr
      _ = (3 / 4 : ℝ) * ‖x‖ * (‖u‖ * ‖v‖ * ‖w‖) := by ring
  unfold fbb cyP
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cxF x)]
  calc
    |A + B| * auo x ≤ (|A| + |B|) * auo x := by
      exact mul_le_mul_of_nonneg_right (abs_add_le A B) (cxF x)
    _ ≤ ((8 : ℝ)⁻¹ * (‖x‖ * ‖u‖) * (‖x‖ * ‖v‖) *
          (‖x‖ * ‖w‖) +
          (3 / 4 : ℝ) * ‖x‖ * (‖u‖ * ‖v‖ * ‖w‖)) *
          auo x := by
      exact mul_le_mul_of_nonneg_right (add_le_add hA hB) (cxF x)
    _ = ‖u‖ * ‖v‖ * ‖w‖ *
        (((8 : ℝ)⁻¹ * ‖x‖ ^ 3 + (3 / 4 : ℝ) * ‖x‖) *
          auo x) := by ring
theorem n0H : Integrable (cyP : V → ℝ) := by
  have h3 := (cYM (V := V) 3
    (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹)).const_mul
      ((8 : ℝ)⁻¹ * (aQ3 V)⁻¹)
  have h1 := (cYM (V := V) 1
    (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹)).const_mul
      ((3 / 4 : ℝ) * (aQ3 V)⁻¹)
  have heq : cyP = fun x : V =>
      ((8 : ℝ)⁻¹ * (aQ3 V)⁻¹) *
          (‖x‖ ^ 3 * Real.exp (-(4 : ℝ)⁻¹ * ‖x‖ ^ 2)) +
        ((3 / 4 : ℝ) * (aQ3 V)⁻¹) *
          (‖x‖ ^ 1 * Real.exp (-(4 : ℝ)⁻¹ * ‖x‖ ^ 2)) := by
    funext x
    unfold cyP auo
    ring
  rw [heq]
  exact h3.add h1
def goA (t : ℝ) (x : V) : ℝ :=
  ((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ *
      (afG t)⁻¹ * (afG t)⁻¹ *
    cyP ((afG t)⁻¹ • x)
def bZ9 (t : ℝ) (u v w x : V) : ℝ :=
  ((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ *
      (afG t)⁻¹ * (afG t)⁻¹ *
    fbb u v w ((afG t)⁻¹ • x)
def d4d (t : ℝ) (v w x : V) : V →L[ℝ] ℝ :=
  (((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ *
      (afG t)⁻¹ * (afG t)⁻¹) •
    eJv v w ((afG t)⁻¹ • x)
omit [FiniteDimensional ℝ V] [Qd V] [Qm V] [Nontrivial V] in
@[simp] theorem s2w (t : ℝ) (v w x u : V) :
    d4d t v w x u = bZ9 t u v w x := by
  simp [d4d, bZ9]
omit [FiniteDimensional ℝ V] [Qd V] [Qm V] [Nontrivial V] in
theorem s2y {t : ℝ} (v w x : V) :
    Qu (aYF t v w) (d4d t v w x) x := by
  let S : V →L[ℝ] V := (afG t)⁻¹ • ContinuousLinearMap.id ℝ V
  have hS : Qu (fun y : V => (afG t)⁻¹ • y) S x := by
    exact S.hasFDerivAt.congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun y => by simp [S]
  have h := ((adVv v w ((afG t)⁻¹ • x)).comp x hS).const_mul
    (((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ *
      (afG t)⁻¹)
  have hderiv :
      (((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ *
          (afG t)⁻¹) •
          (eJv v w ((afG t)⁻¹ • x) ∘L S) =
        d4d t v w x := by
    ext u
    simp [d4d, S, eJv]
    ring
  exact h.congr_fderiv hderiv
omit [Qd V] [Qm V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem n0J {t : ℝ} (ht : 0 < t) (u v w x : V) :
    ‖bZ9 t u v w x‖ ≤ ‖u‖ * ‖v‖ * ‖w‖ * goA t x := by
  unfold bZ9 goA
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul]
  simp only [abs_inv, abs_pow, abs_of_nonneg (a1q ht).le]
  have cW : 0 ≤
      ((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ *
        (afG t)⁻¹ * (afG t)⁻¹ := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (inv_nonneg.mpr (pow_nonneg (a1q ht).le _))
          (inv_nonneg.mpr (a1q ht).le))
        (inv_nonneg.mpr (a1q ht).le))
      (inv_nonneg.mpr (a1q ht).le)
  calc
    ((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ *
          (afG t)⁻¹ * (afG t)⁻¹ *
        ‖fbb u v w ((afG t)⁻¹ • x)‖ ≤
      ((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ *
          (afG t)⁻¹ * (afG t)⁻¹ *
        (‖u‖ * ‖v‖ * ‖w‖ * cyP ((afG t)⁻¹ • x)) := by
      exact mul_le_mul_of_nonneg_left (adVw u v w _) cW
    _ = ‖u‖ * ‖v‖ * ‖w‖ *
        (((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ *
          (afG t)⁻¹ * (afG t)⁻¹ *
            cyP ((afG t)⁻¹ • x)) := by ring
theorem s2K {t : ℝ} (ht : 0 < t) :
    Integrable (goA t : V → ℝ) := by
  unfold goA
  exact (n0H (V := V)).comp_smul
    (inv_ne_zero (a1q ht).ne') |>.const_mul _
end adVu
section adVx
end adVx
end Poincare.acI.Interior.Kernel
end
end
section
open Filter Set
open scoped ContDiff Topology
namespace Poincare.acI.Interior
variable {E F : Type*} [Qa E] [Qe ℝ E]
  [Qa F] [Qe ℝ F]
theorem msP {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : Qj ℝ ∞ f U)
    {χ : E → ℝ} (hχ : Qh ℝ ∞ χ) (hsupp : tsupport χ ⊆ U) :
    Qh ℝ ∞ (fun x => χ x • f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.smul ((hf x (hsupp hx)).contDiffAt (hU.mem_nhds (hsupp hx)))
  · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hx)] with y hy
    simp only [hy, Pi.zero_apply, zero_smul]
omit [Qe ℝ E] in
theorem r6m {χ : E → ℝ} (hχ : Qo χ)
    (f : E → F) : Qo (fun x => χ x • f x) :=
  hχ.smul_right
omit [Qe ℝ E] in
theorem r6n {χ : E → ℝ} {x : E}
    (hχ : χ =ᶠ[𝓝 x] fun _ => 1) (f : E → F) :
    (fun y => χ y • f y) =ᶠ[𝓝 x] f := by
  filter_upwards [hχ] with y hy
  simp only [hy, one_smul]
theorem adUr {χ : E → ℝ} {x : E}
    (hχ : χ =ᶠ[𝓝 x] fun _ => 1) (f : E → F) :
    fderiv ℝ (fderiv ℝ (fun y => χ y • f y)) x = fderiv ℝ (fderiv ℝ f) x :=
  ((r6n hχ f).fderiv).fderiv_eq
end Poincare.acI.Interior
end
section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.acI.Interior
def e7d (k : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ (k + 1)
def eFI (k : ℕ) : ℝ := 1 / 2 + (1 / 2 : ℝ) ^ (k + 2)
def cNt (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 4)
theorem r6g (k : ℕ) : 0 < cNt k := by
  exact pow_pos (by norm_num) _
theorem r6h (k : ℕ) : cNt k ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)
theorem adUv (k : ℕ) : cNt (k + 1) = cNt k / 2 := by
  unfold cNt
  rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]
  ring
theorem adUf (k : ℕ) : 1 / cNt k ^ 2 = 256 * (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num [cNt]
  | succ k ih =>
    rw [adUv, div_pow, div_div_eq_mul_div]
    calc
      _ = 4 * (1 / cNt k ^ 2) := by ring
      _ = 4 * (256 * 4 ^ k) := by rw [ih]
      _ = _ := by rw [pow_succ]; ring
theorem adUw (k : ℕ) : 0 ≤ e7d k := by
  have h : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact sub_nonneg.mpr h
theorem adUx (k : ℕ) : e7d k < 1 := by
  have h : 0 < (1 / 2 : ℝ) ^ (k + 1) := pow_pos (by norm_num) _
  dsimp [e7d]
  linarith
theorem adUy (k : ℕ) : 1 / 2 ≤ eFI k := by
  have h : 0 ≤ (1 / 2 : ℝ) ^ (k + 2) := pow_nonneg (by norm_num) _
  dsimp [eFI]
  linarith
theorem adUz (k : ℕ) : eFI k ≤ 1 := by
  have h : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  dsimp [eFI]
  rw [pow_add]
  norm_num
  linarith
theorem adUA (k : ℕ) :
    e7d k + 2 * cNt k ≤ e7d (k + 1) := by
  have h : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) _
  simp only [e7d, cNt, pow_add, pow_one]
  norm_num
  linarith
theorem adUB (k : ℕ) :
    eFI (k + 1) ≤ eFI k - cNt k ^ 2 := by
  have hr := r6g k
  have hr1 := r6h k
  have o8 : eFI k - eFI (k + 1) = 2 * cNt k := by
    simp only [eFI, cNt, pow_add, pow_one]
    norm_num
    ring
  nlinarith
variable {E : Type*} [Qa E]
def dv8 (k : ℕ) : Set (E × ℝ) :=
  Metric.closedBall 0 (e7d k) ×ˢ Icc (eFI k) 1
def dLd : Set (E × ℝ) :=
  Metric.closedBall 0 1 ×ˢ Icc (1 / 2 : ℝ) 1
theorem nyD (k : ℕ) : (0, (1 : ℝ)) ∈ dv8 (E := E) k := by
  exact ⟨by simpa using adUw k, adUz k, le_rfl⟩
theorem adUC (k : ℕ) : (dv8 (E := E) k).Nonempty :=
  ⟨_, nyD k⟩
theorem kAD (k : ℕ) :
    dv8 (E := E) k ⊆ dLd := by
  intro p hp
  exact ⟨hp.1.trans (adUx k).le,
    (adUy k).trans hp.2.1, hp.2.2⟩
theorem adUa (k : ℕ) {x y : E} {t s : ℝ}
    (hp : (x, t) ∈ dv8 k)
    (hy : y ∈ Metric.closedBall x (2 * cNt k))
    (hs : s ∈ Icc (t - cNt k ^ 2) t) :
    (y, s) ∈ dv8 (k + 1) := by
  refine ⟨?_, ?_, hs.2.trans hp.2.2⟩
  · calc
      dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
      _ ≤ 2 * cNt k + e7d k := add_le_add hy hp.1
      _ ≤ e7d (k + 1) := by
        simpa only [add_comm] using adUA k
  · have h := adUB k
    linarith [hp.2.1, hs.1]
theorem adUD [Qy E] (k : ℕ) :
    Qn (dv8 (E := E) k) :=
  (isCompact_closedBall _ _).prod isCompact_Icc
theorem adUE [Qy E] :
    Qn (dLd (E := E)) :=
  (isCompact_closedBall _ _).prod isCompact_Icc
variable {F : Type*} [Qa F]
def eFH (g : E × ℝ → F) (k : ℕ) : ℝ :=
  sSup ((fun p => ‖g p‖) '' dv8 k)
theorem adUF [Qy E] {g : E × ℝ → F}
    (hg : Qb g dLd) (k : ℕ) :
    BddAbove ((fun p => ‖g p‖) '' dv8 k) :=
  (adUD k).bddAbove_image
    (hg.mono (kAD k)).norm
theorem kAE [Qy E] {g : E × ℝ → F}
    (hg : Qb g dLd) {k : ℕ} {p : E × ℝ}
    (hp : p ∈ dv8 k) : ‖g p‖ ≤ eFH g k :=
  le_csSup (adUF hg k) (mem_image_of_mem _ hp)
theorem adT9 [Qy E] {g : E × ℝ → F}
    (hg : Qb g dLd) (k : ℕ) : 0 ≤ eFH g k :=
  (norm_nonneg _).trans (kAE hg (nyD k))
theorem r6o {g : E × ℝ → F} {k : ℕ} {M : ℝ}
    (hM : ∀ p ∈ dv8 k, ‖g p‖ ≤ M) : eFH g k ≤ M := by
  apply csSup_le ((adUC k).image _)
  rintro _ ⟨p, hp, rfl⟩
  exact hM p hp
theorem adUG [Qy E] {g : E × ℝ → F}
    (hg : Qb g dLd) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k, eFH g k ≤ M := by
  obtain ⟨M, hM⟩ := adUE.bddAbove_image hg.norm
  refine ⟨max 0 M, le_max_left _ _, fun k => r6o fun p hp => ?_⟩
  exact (hM (mem_image_of_mem _ (kAD k hp))).trans
    (le_max_right _ _)
theorem adUH [Qy E]
    {g : E × ℝ → F} (hg : Qb g dLd) {A θ : ℝ}
    (hA : 0 ≤ A) (hθ : 0 ≤ θ) (cQ : θ * 4 < 1)
    (hstep : ∀ k, ∀ p ∈ dv8 k,
      ‖g p‖ ≤ A * (4 : ℝ) ^ k + θ * eFH g (k + 1)) :
    eFH g 0 ≤ A / (1 - θ * 4) := by
  obtain ⟨M, _, hM⟩ := adUG hg
  simpa using adUI hA (by norm_num : (1 : ℝ) ≤ 4)
    hθ cQ hM (fun k => r6o (hstep k)) 0
section fDu
variable [Qe ℝ E] [Qe ℝ F] [Qy E]
theorem adUg
    {f : E × ℝ → F} (hf : Qh ℝ ∞ f) {A θ : ℝ}
    (hA : 0 ≤ A) (hθ : 0 ≤ θ) (cQ : θ * 4 < 1)
    (hstep : ∀ k, ∀ p ∈ dv8 k,
      ‖ajI (ajI f) p‖ ≤
        A * (4 : ℝ) ^ k + θ * eFH (ajI (ajI f)) (k + 1))
    (v w : E) :
    ‖fderiv ℝ (fun y => fderiv ℝ (fun z => f (z, 1)) y) 0 v w‖ ≤
      A / (1 - θ * 4) * ‖v‖ * ‖w‖ := by
  have hc : Qb (ajI (ajI f)) dLd :=
    (a5i (a5i hf)).continuous.continuousOn
  have hsup := adUH hc hA hθ cQ hstep
  rw [cY3 hf]
  calc
    _ ≤ ‖ajI (ajI f) (0, 1)‖ * ‖v‖ * ‖w‖ :=
      ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ eFH (ajI (ajI f)) 0 * ‖v‖ * ‖w‖ := by
      gcongr
      exact kAE hc (nyD 0)
    _ ≤ _ := by gcongr
end fDu
end Poincare.acI.Interior
end
end
section
set_option maxSynthPendingDepth 3
open scoped ContDiff
namespace Poincare.acI.Interior
variable {E F : Type*} [Qa E] [Qe ℝ E]
  [Qa F] [Qe ℝ F]
def e7c (c : ℝ) (f : E × ℝ → F) (p : E × ℝ) : F :=
  f (p.1, p.2 + c)
theorem nyA (c : ℝ) {f : E × ℝ → F}
    (hf : Qh ℝ ∞ f) : Qh ℝ ∞ (e7c c f) :=
  hf.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
theorem adUe (c : ℝ) {f : E × ℝ → F}
    (hf : Qh ℝ ∞ f) (p : E × ℝ) :
    azY (e7c c f) p = azY f (p.1, p.2 + c) := by
  have h := (c8d (hf.differentiable (by simp)) p.1 (p.2 + c)).scomp p.2
    ((hasDerivAt_id p.2).add_const c)
  have h' := c8d ((nyA c hf).differentiable (by simp))
    p.1 p.2
  exact h'.unique (by simpa [e7c, Function.comp_def] using h)
theorem nyB (c : ℝ) {f : E × ℝ → F}
    (hf : Qh ℝ ∞ f) (p : E × ℝ) :
    ajI (e7c c f) p = ajI f (p.1, p.2 + c) := by
  rw [← b4S (nyA c hf) p.1 p.2,
    ← b4S hf p.1 (p.2 + c)]
  rfl
theorem r6i (c : ℝ)
    {f : E × ℝ → F} (hf : Qh ℝ ∞ f) (p : E × ℝ) :
    ajI (ajI (e7c c f)) p =
      ajI (ajI f) (p.1, p.2 + c) := by
  have h : ajI (e7c c f) = e7c c (ajI f) :=
    funext (nyB c hf)
  rw [h, nyB c (a5i hf)]
theorem adUd (c : ℝ) (f : E × ℝ → F) (x : E) (t : ℝ) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => e7c c f (z, t)) y) x =
      fderiv ℝ (fun y => fderiv ℝ (fun z => f (z, t + c)) y) x := rfl
end Poincare.acI.Interior
end
section
open Set
namespace Poincare.acI
lemma jmQ
    {X : Type*} [Qc X]
    {F F' : X → ℝ → ℝ} {c a b : ℝ} {K : Set X} (hK : Qn K)
    (hF : Qb (Function.uncurry F) (univ ×ˢ Icc a b))
    (hderiv : ∀ q t, t ∈ Ioc a b →
      Qr (F q) (F' q t) (Icc a b) t)
    (hmax : ∀ q t, t ∈ Ioc a b → 0 < F q t →
      (∀ p, F p t ≤ F q t) → F' q t ≤ c * F q t)
    (oC : ∀ q, F q a ≤ 0)
    (abY : ∀ q ∉ K, ∀ t ∈ Icc a b, F q t ≤ 0) :
    ∀ q t, t ∈ Icc a b → F q t ≤ 0 := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have bZF : Qb
      (fun p : K × ℝ => F p.1 p.2) (univ ×ˢ Icc a b) := by
    apply hF.comp
      (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn)
    exact fun p hp => ⟨trivial, hp.2⟩
  have acM := dyL
    (F := fun (q : K) t => F q t) (F' := fun (q : K) t => F' q t) bZF
    (fun q t ht => hderiv q t ht) (K := c) (fun q t ht hpos hsp => ?_)
    (fun q => oC q)
  · intro q t ht
    by_cases hq : q ∈ K
    · exact acM ⟨q, hq⟩ t ht
    · exact abY q hq t ht
  · apply hmax q t ht hpos
    intro p
    by_cases hp : p ∈ K
    · exact hsp ⟨p, hp⟩
    · exact (abY p hp t ⟨ht.1.le, ht.2⟩).trans hpos.le
lemma wnc
    {X I : Type*} [Qc X]
    {h : X → ℝ} (kZ : ∀ r, Qn {x | h x ≤ r})
    {u φ : X → I → ℝ} {B ε : ℝ} (hε : 0 < ε)
    (hu : ∀ x t, u x t ≤ B) (hφ : ∀ x t, ε * h x ≤ φ x t) :
    ∃ K : Set X, Qn K ∧ ∀ x ∉ K, ∀ t, u x t - φ x t ≤ 0 := by
  refine ⟨{x | h x ≤ B / ε}, kZ _, ?_⟩
  intro x hx t
  have hh : B / ε < h x := lt_of_not_ge hx
  have hh' : B < ε * h x := by
    simpa only [mul_comm] using (div_lt_iff₀ hε).mp hh
  linarith [hu x t, hφ x t]
end Poincare.acI
end
section
noncomputable section
open scoped ContDiff Matrix.Norms.Elementwise
namespace PoincareMT.anS
variable {n : ℕ}
structure boS where
  value : Matrix (Fin n) (Fin n) ℝ
  first : Fin n → Matrix (Fin n) (Fin n) ℝ
  second : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ
def pRB {V : Type*} [Qa V] [Qe ℝ V]
    (e : Fin n → V) (G : V → Matrix (Fin n) (Fin n) ℝ) (y : V) :
    boS (n := n) :=
  { value := G y
    first := fun a i j => fderiv ℝ (fun z => G z i j) y (e a)
    second := fun a b i j =>
      fderiv ℝ (fun z => fderiv ℝ (fun w => G w i j) z (e b)) y (e a) }
def jIM (G : Matrix (Fin n) (Fin n) ℝ)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : ℝ :=
  ∑ a, ∑ b, G⁻¹ a b * H a b i j
def cgX (q : boS (n := n)) : boS (n := n) :=
  { value := q.value, first := q.first, second := 0 }
def bI8 (q : boS (n := n)) (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, q.value⁻¹ k l *
    (q.first i l j + q.first j l i - q.first l i j)
def doY (q : boS (n := n)) (a k l : Fin n) : ℝ :=
  -∑ u, ∑ v, q.value⁻¹ k u * q.first a u v * q.value⁻¹ v l
def cBl (q : boS (n := n))
    (a k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l,
    (doY q a k l *
        (q.first i l j + q.first j l i - q.first l i j) +
      q.value⁻¹ k l *
        (q.second a i l j + q.second a j l i - q.second a l i j))
def euS (q : boS (n := n))
    (i j k l : Fin n) : ℝ :=
  cBl q i l j k - cBl q j l i k +
    ∑ m, (bI8 q m j k * bI8 q l i m -
      bI8 q m i k * bI8 q l j m)
def doZ (q : boS (n := n)) (i j : Fin n) : ℝ :=
  ∑ k, euS q k i j k
def cSg (background q : boS (n := n)) (k : Fin n) : ℝ :=
  ∑ a, ∑ b, q.value⁻¹ a b *
    (bI8 q k a b - bI8 background k a b)
def dcc (background q : boS (n := n))
    (a k : Fin n) : ℝ :=
  ∑ u, ∑ v,
      (doY q a u v *
        (bI8 q k u v - bI8 background k u v) +
      q.value⁻¹ u v *
        (cBl q a k u v - cBl background a k u v))
def gB3 (background q : boS (n := n)) (i j : Fin n) : ℝ :=
  ∑ k,
    (cSg background q k * q.first k i j +
      q.value k j * dcc background q i k +
      q.value i k * dcc background q j k)
def bXp (background q : boS (n := n))
    (i j : Fin n) : ℝ :=
  -2 * doZ q i j + gB3 background q i j
def c6y (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (a i j k : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, A k l *
    (H a i l j + H a j l i - H a l i j)
def kBb (G : Matrix (Fin n) (Fin n) ℝ)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : ℝ :=
  -2 * ∑ k, (c6y G⁻¹ H k i j k -
      c6y G⁻¹ H i k j k) +
    ∑ k, (G k j * (∑ a, ∑ b, G⁻¹ a b *
        c6y G⁻¹ H i a b k) +
      G i k * (∑ a, ∑ b, G⁻¹ a b *
        c6y G⁻¹ H j a b k))
private theorem nzK
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (F : Fin n → Fin n → ℝ) :
    (∑ k, ∑ l, A k l * F l k) = ∑ k, ∑ l, A k l * F k l := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [hA.apply]
private theorem ad0v
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (a j : Fin n) :
    (∑ k, c6y A H a k j k) =
      (1 / 2 : ℝ) * ∑ k, ∑ l, A k l * H a j k l := by
  have hswap := nzK A hA (fun k l => H a k l j)
  have htrace := nzK A hA (fun k l => H a j k l)
  calc
    _ = (1 / 2 : ℝ) * ((∑ k, ∑ l, A k l * H a k l j) +
        (∑ k, ∑ l, A k l * H a j l k) -
        (∑ k, ∑ l, A k l * H a l k j)) := by
      simp only [c6y, Finset.mul_sum, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = _ := by rw [hswap, htrace]; ring
private theorem ad0w
    (G : Matrix (Fin n) (Fin n) ℝ) (hdet : G.det ≠ 0)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (a i j r : Fin n) :
    (∑ k, G r k * c6y G⁻¹ H a i j k) =
      (1 / 2 : ℝ) * (H a i r j + H a j r i - H a r i j) := by
  have hid (l : Fin n) : (∑ k, G r k * G⁻¹ k l) =
      if r = l then 1 else 0 := by
    change (G * G⁻¹) r l = _
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
    simp [Matrix.one_apply]
  calc
    _ = (1 / 2 : ℝ) * ∑ l, (∑ k, G r k * G⁻¹ k l) *
        (H a i l j + H a j l i - H a l i j) := by
      simp only [c6y, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by simp [hid]
private theorem r8B
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.IsSymm)
    (hdet : G.det ≠ 0)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ a b i j, H a b i j = H a b j i) (a r : Fin n) :
    (∑ k, G r k * (∑ i, ∑ j, G⁻¹ i j *
      c6y G⁻¹ H a i j k)) =
      ∑ i, ∑ j, G⁻¹ i j *
        (H a i j r - (1 / 2 : ℝ) * H a r i j) := by
  have hswap := nzK G⁻¹ hG.inv
    (fun i j => H a i j r)
  calc
    _ = ∑ i, ∑ j, G⁻¹ i j *
        (∑ k, G r k * c6y G⁻¹ H a i j k) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = (1 / 2 : ℝ) * ((∑ i, ∑ j, G⁻¹ i j * H a i j r) +
        (∑ i, ∑ j, G⁻¹ i j * H a j i r) -
        (∑ i, ∑ j, G⁻¹ i j * H a r i j)) := by
      simp_rw [ad0w G hdet H, hH a _ r _]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [hswap]
      have xg : (∑ i, ∑ j, G⁻¹ i j * ((1 / 2 : ℝ) * H a r i j)) =
          (1 / 2 : ℝ) * ∑ i, ∑ j, G⁻¹ i j * H a r i j := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [xg]
      ring
theorem ad0x
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.IsSymm)
    (hdet : G.det ≠ 0)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hHm : ∀ a b i j, H a b i j = H a b j i)
    (hHd : ∀ a b i j, H a b i j = H b a i j) (i j : Fin n) :
    kBb G H i j =
      ∑ a, ∑ b, G⁻¹ a b * H a b i j := by
  have d7 (k : Fin n) : G k j = G j k := hG.apply j k
  unfold kBb
  simp_rw [d7]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ad0v G⁻¹ hG.inv,
    r8B G hG hdet H hHm,
    r8B G hG hdet H hHm]
  simp only [c6y, Finset.mul_sum, mul_sub,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hHd a i, hHd a j, hHd j i]
  ring
@[simp] theorem r8C
    (q : boS (n := n)) (k i j : Fin n) :
    bI8 (cgX q) k i j = bI8 q k i j := rfl
@[simp] theorem ad0y
    (q : boS (n := n)) (a i j : Fin n) :
    doY (cgX q) a i j = doY q a i j := rfl
@[simp] theorem ad0z
    (background q : boS (n := n)) (k : Fin n) :
    cSg background (cgX q) k =
      cSg background q k := rfl
theorem nzL
    (q : boS (n := n)) (a k i j : Fin n) :
    cBl q a k i j =
      c6y q.value⁻¹ q.second a i j k +
        cBl (cgX q) a k i j := by
  simp only [cBl, c6y, cgX,
    doY, Pi.zero_apply, Matrix.zero_apply, add_zero, sub_zero,
    mul_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring
private theorem ad0A
    (q : boS (n := n)) (i j : Fin n) :
    doZ q i j =
      (∑ k, (c6y q.value⁻¹ q.second k i j k -
        c6y q.value⁻¹ q.second i k j k)) +
        doZ (cgX q) i j := by
  unfold doZ euS
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [r8C]
  rw [nzL q k k i j,
    nzL q i k k j]
  ring
private theorem ad0B
    (background q : boS (n := n)) (a k : Fin n) :
    dcc background q a k =
      (∑ i, ∑ j, q.value⁻¹ i j *
        c6y q.value⁻¹ q.second a i j k) +
        dcc background (cgX q) a k := by
  unfold dcc
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ad0y, r8C]
  rw [nzL q a k i j]
  change _ = _ + (doY q a i j *
    (bI8 q k i j - bI8 background k i j) +
      q.value⁻¹ i j *
        (cBl (cgX q) a k i j -
          cBl background a k i j))
  ring
theorem lBG
    (background q : boS (n := n)) (i j : Fin n) :
    bXp background q i j =
      kBb q.value q.second i j +
        bXp background (cgX q) i j := by
  unfold bXp kBb gB3
  rw [ad0A q]
  simp only [ad0B background q,
    ad0z]
  change -2 * (_ + doZ (cgX q) i j) +
      (∑ k, (cSg background q k * q.first k i j +
        q.value k j * (_ + dcc background (cgX q) i k) +
        q.value i k * (_ + dcc background (cgX q) j k))) = _
  simp only [mul_add, Finset.sum_add_distrib]
  dsimp only [cgX]
  ring
theorem v5l
    (background q : boS (n := n))
    (hG : q.value.IsSymm) (hdet : q.value.det ≠ 0)
    (hHm : ∀ a b i j, q.second a b i j = q.second a b j i)
    (hHd : ∀ a b i j, q.second a b i j = q.second b a i j)
    (i j : Fin n) :
    bXp background q i j =
      (∑ a, ∑ b, q.value⁻¹ a b * q.second a b i j) +
        bXp background (cgX q) i j := by
  rw [lBG,
    ad0x q.value hG hdet q.second hHm hHd]
theorem v5E
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) :
    ContinuousAt (fun A : Matrix (Fin n) (Fin n) ℝ => A⁻¹) G := by
  apply continuousAt_matrix_inv G
  have ad0C : G.det ≠ 0 := (G.isUnit_iff_isUnit_det.mp hG.isUnit).ne_zero
  have hi : ContinuousAt Inv.inv G.det := NormedField.continuousAt_inv.mpr ad0C
  simpa only [Ring.inverse_eq_inv'] using hi
end PoincareMT.anS
end
end
section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
universe u
namespace PoincareMT.aUD
variable {n : ℕ} {M : Type u} [Qc M] [Qd M] [Qm M]
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
theorem ad1g (e : Jg M ModelE) (φ : C(M, ℝ))
    {A : Set ModelE} (hA : Qw A) (hAt : A ⊆ e.target) {c : ℝ≥0∞}
    (hbound : ∀ y ∈ A, c ≤ ENNReal.ofReal (φ (e.symm y))) :
    c • volume.restrict A ≤ eFW e φ := by
  classical
  calc
    c • volume.restrict A =
        (volume.restrict e.target).withDensity (A.indicator (fun _ => c)) := by
      rw [withDensity_indicator hA, Measure.restrict_restrict_of_subset hAt, withDensity_const]
    _ ≤ eFW e φ := by
      apply withDensity_mono
      apply Filter.Eventually.of_forall
      intro y
      by_cases hy : y ∈ A
      · simpa only [Set.indicator_of_mem hy] using hbound y hy
      · simp only [Set.indicator_of_notMem hy, zero_le]
theorem ad02 (e : Jg M ModelE) (φ : C(M, ℝ))
    {A : Set ModelE} (hA : Qw A) (hAt : A ⊆ e.target) {c : ℝ≥0∞}
    (hbound : ∀ y ∈ A, c ≤ ENNReal.ofReal (φ (e.symm y))) :
    c • (volume.restrict A).map e.symm ≤ bEp e φ := by
  have h := Measure.map_mono_of_aemeasurable
    (ad1g e φ hA hAt hbound) (kBd e φ)
  simpa only [Measure.map_smul, bEp] using h
end PoincareMT.aUD
end
end
section
open MeasureTheory Set
open scoped Manifold ContDiff ENNReal
noncomputable section
universe u
namespace PoincareMT.aUD
variable {n : ℕ} {M : Type u} [Qc M]
  [ChartedSpace (Qg ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
structure a6P where
  centers : Finset M
  partition : SmoothPartitionOfUnity centers (𝓡 n) M Set.univ
  support_subset : ∀ i : centers, tsupport (partition i) ⊆ (chartAt ModelE i.val).source
namespace a6P
variable (d : a6P (n := n) (M := M))
def chart (i : d.centers) : Jg M ModelE := chartAt ModelE i.val
def weight (i : d.centers) : C(M, ℝ) :=
  ⟨d.partition i, (d.partition i).contMDiff.continuous⟩
theorem b1L (i : d.centers) : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (d.weight i) :=
  (d.partition i).contMDiff
theorem cR6 (i : d.centers) : tsupport (d.weight i) ⊆ (d.chart i).source :=
  d.support_subset i
theorem weight_nonneg (i : d.centers) (x : M) : 0 ≤ d.weight i x :=
  d.partition.nonneg i x
theorem i9t (i : d.centers) (x : M) : d.weight i x ≤ 1 :=
  d.partition.le_one i x
theorem weight_sum (x : M) : (∑ i : d.centers, d.weight i x) = 1 := by
  simpa only [weight, ContinuousMap.coe_mk, finsum_eq_sum_of_fintype] using
    d.partition.sum_eq_one (Set.mem_univ x)
theorem nzJ (x : M) : ∃ i : d.centers, 0 < d.weight i x :=
  d.partition.exists_pos_of_mem (Set.mem_univ x)
variable [Qd M] [Qm M]
def measure : Measure M :=
  Measure.sum (fun i : d.centers => bEp (d.chart i) (d.weight i))
@[simp] theorem measure_eq : d.measure =
    Measure.sum (fun i : d.centers => bEp (chartAt ModelE i.val) (d.weight i)) := rfl
instance afFU : d.measure.IsOpenPosMeasure :=
  ad05 d.chart d.weight d.cR6 d.nzJ
variable [CompactSpace M]
theorem bI7 (i : d.centers) : Qn (tsupport (d.weight i)) :=
  (isClosed_tsupport (d.weight i)).isCompact
instance afFV : IsFiniteMeasure d.measure :=
  ad06 d.chart d.weight d.bI7
    d.cR6 d.i9t
end a6P
variable [T2Space M] [CompactSpace M]
theorem ad07 : Nonempty (a6P (n := n) (M := M)) := by
  classical
  let U : M → Set M := fun x => (chartAt ModelE x).source
  have hcover : Set.univ ⊆ ⋃ x : M, U x := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, mem_chart_source ModelE x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun x => (chartAt ModelE x).open_source) hcover
  have eHc : Set.univ ⊆ ⋃ i : s, (chartAt ModelE i.val).source := by
    intro x hx
    have hxs := hs hx
    simp only [Set.mem_iUnion] at hxs
    obtain ⟨y, hys, hxy⟩ := hxs
    exact Set.mem_iUnion.mpr ⟨⟨y, hys⟩, hxy⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n)
    isClosed_univ (fun i : s => (chartAt ModelE i.val).source)
    (fun i => (chartAt ModelE i.val).open_source) eHc
  exact ⟨⟨s, ρ, hρ⟩⟩
end PoincareMT.aUD
end
end
section
open MeasureTheory Filter LineDeriv
open scoped Topology ENNReal SchwartzMap LineDeriv
noncomputable section
namespace PoincareMT.bIl
variable {n : ℕ}
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
theorem adXr (a φ f : 𝓢(ModelE, ℝ)) (v : ModelE) :
    inner ℝ (φ.toLp 2 volume)
        ((SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) a (∂_{v} f)).toLp 2 volume) =
      -inner ℝ
        ((∂_{v} (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) a φ)).toLp 2 volume)
        (f.toLp 2 volume) := by
  rw [i9j, i9j]
  calc
    _ = ∫ x, SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) a φ x * ∂_{v} f x := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change φ x * (a x * ∂_{v} f x) = (a x * φ x) * ∂_{v} f x
      ring
    _ = _ := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) a φ) f v
variable {iota : Type*} [Fintype iota]
def cNv (a : iota → 𝓢(ModelE, ℝ)) (v : iota → ModelE) :
    𝓢(ModelE, ℝ) →L[ℝ] 𝓢(ModelE, ℝ) :=
  ∑ i, (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) (a i)).comp
    (lineDerivOpCLM ℝ 𝓢(ModelE, ℝ) (v i))
def i9k (a : iota → 𝓢(ModelE, ℝ)) (v : iota → ModelE) :
    𝓢(ModelE, ℝ) →L[ℝ] 𝓢(ModelE, ℝ) :=
  -∑ i, (lineDerivOpCLM ℝ 𝓢(ModelE, ℝ) (v i)).comp
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) (a i))
theorem adXs (a : iota → 𝓢(ModelE, ℝ)) (v : iota → ModelE)
    (φ f : 𝓢(ModelE, ℝ)) :
    inner ℝ (φ.toLp 2 volume) ((cNv a v f).toLp 2 volume) =
      inner ℝ ((i9k a v φ).toLp 2 volume) (f.toLp 2 volume) := by
  change inner ℝ (SchwartzMap.toLpCLM ℝ ℝ 2 volume φ)
      (SchwartzMap.toLpCLM ℝ ℝ 2 volume (cNv a v f)) =
    inner ℝ (SchwartzMap.toLpCLM ℝ ℝ 2 volume (i9k a v φ))
      (SchwartzMap.toLpCLM ℝ ℝ 2 volume f)
  simp only [cNv, i9k,
    sum_apply, neg_apply,
    ContinuousLinearMap.comp_apply, map_sum, map_neg, inner_sum, inner_neg_left,
    sum_inner, SchwartzMap.toLpCLM_apply, LineDeriv.lineDerivOpCLM_apply]
  simp_rw [adXr]
  simp only [Finset.sum_neg_distrib]
theorem adWW (a : iota → 𝓢(ModelE, ℝ)) (v : iota → ModelE)
    (f : ℕ → 𝓢(ModelE, ℝ)) (w : Lp ℝ 2 (volume : Measure ModelE))
    (hf : Tendsto (fun j => (f j).toLp 2 volume) atTop (𝓝 0))
    (hAf : Tendsto (fun j => (cNv a v (f j)).toLp 2 volume)
      atTop (𝓝 w)) : w = 0 := by
  have hdense : Jc (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure ModelE)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  apply hdense.eq_zero_of_inner_right ℝ
  intro φ
  change inner ℝ (φ.toLp 2 volume) w = 0
  have hleft : Tendsto (fun j => inner ℝ (φ.toLp 2 volume)
      ((cNv a v (f j)).toLp 2 volume))
      atTop (𝓝 (inner ℝ (φ.toLp 2 volume) w)) :=
    tendsto_const_nhds.inner hAf
  have hright : Tendsto (fun j => inner ℝ ((i9k a v φ).toLp 2 volume)
      ((f j).toLp 2 volume))
      atTop (𝓝 (inner ℝ ((i9k a v φ).toLp 2 volume)
        (0 : Lp ℝ 2 volume))) :=
    tendsto_const_nhds.inner hf
  have bN6 := hright.congr' (Eventually.of_forall (fun j =>
    (adXs a v φ (f j)).symm))
  simpa only [inner_zero_right] using tendsto_nhds_unique hleft bN6
end PoincareMT.bIl
end
end
section
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory FourierTransform
open scoped Topology BoundedContinuousFunction ContDiff
namespace PoincareMT.gtD
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
def eFQ (j : ℕ) (s : ℝ) (x : E) : ℝ := ‖x‖ ^ j * cFB s x
theorem r7y (j : ℕ) (s : ℝ) :
    Qi (eFQ (n := n) j s) :=
  (continuous_norm.pow j).mul (ny7 s)
theorem adXt (j : ℕ) (s : ℝ) (x : E) :
    eFQ j s x ^ 2 ≤ (1 + ‖x‖ ^ 2) ^ (-(s - j)) := by
  have hb : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  calc
    eFQ j s x ^ 2 = (‖x‖ ^ 2) ^ j * (1 + ‖x‖ ^ 2) ^ (-s) := by
      unfold eFQ cFB
      rw [mul_pow, pow_right_comm,
        ← Real.rpow_mul_natCast hb.le]
      congr 2
      ring
    _ ≤ (1 + ‖x‖ ^ 2) ^ j * (1 + ‖x‖ ^ 2) ^ (-s) := by
      gcongr
      linarith
    _ = (1 + ‖x‖ ^ 2) ^ (-(s - j)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hb]
      congr 1
      ring
theorem nzd (j : ℕ) {s : ℝ} (hs : (n : ℝ) < 2 * (s - j)) :
    MemLp (eFQ (n := n) j s) 2 volume := by
  apply (memLp_two_iff_integrable_sq (μ := (volume : Measure E))
    (r7y j s).aestronglyMeasurable).mpr
  have npD : Integrable (fun x : E => (1 + ‖x‖ ^ 2) ^ (-(2 * (s - j)) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by simpa using hs)
  have hint : Integrable (fun x : E => (1 + ‖x‖ ^ 2) ^ (-(s - j))) volume := by
    apply npD.congr
    filter_upwards with x
    congr 1
    ring
  apply hint.mono' ((r7y j s).pow 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact adXt j s x
theorem adXu (j : ℕ) {s : ℝ}
    (hs : (n : ℝ) < 2 * (s - j)) (u : cmM n) :
    Integrable (fun x : E => ‖x‖ ^ j * ‖(cFB s x : ℂ) * u x‖) volume := by
  have hm : MemLp (fun x : E => eFQ j s x * ‖u x‖) 1 volume :=
    (Lp.memLp u).norm.mul' (nzd j hs)
  apply (memLp_one_iff_integrable.mp hm).congr
  filter_upwards with x
  simp only [eFQ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (ny6 s x)]
  ring
def fd5 (j : ℕ) {s : ℝ} (hs : (n : ℝ) < 2 * (s - j)) : cmM n :=
  (nzd j hs).ofReal.toLp (fun x => (eFQ j s x : ℂ))
theorem adXv (j : ℕ) {s : ℝ} (hs : (n : ℝ) < 2 * (s - j)) :
    fd5 j hs =ᵐ[volume] (fun x : E => (eFQ j s x : ℂ)) :=
  (nzd j hs).ofReal.coeFn_toLp
theorem adXw (j : ℕ) {s : ℝ}
    (hs : (n : ℝ) < 2 * (s - j)) (u : cmM n) :
    (∫ x : E, ‖x‖ ^ j * ‖(cFB s x : ℂ) * u x‖) ≤
      ‖fd5 j hs‖ * ‖u‖ := by
  calc
    _ = ∫ x : E, ‖g3a (fd5 j hs) u x‖ := by
      apply integral_congr_ae
      filter_upwards [r7u (fd5 j hs) u, adXv j hs] with x hx hw
      rw [hx, hw]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (ny6 s x)]
      unfold eFQ
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) j)
        (ny6 s x).le)]
      ring
    _ = ‖g3a (fd5 j hs) u‖ := (L1.norm_eq_integral_norm _).symm
    _ ≤ _ := adXn _ _
theorem adXx (k : ℕ) {f : E → ℂ}
    (hf : ∀ j : ℕ, j ≤ k → Integrable (fun x : E => ‖x‖ ^ j * ‖f x‖))
    (hm : AEStronglyMeasurable f) :
    iteratedFDeriv ℝ k (𝓕⁻ f) =
      𝓕⁻ (fun x => VectorFourier.fourierPowSMulRight (-innerSL ℝ) f x k) := by
  apply VectorFourier.iteratedFDeriv_fourierIntegral (-innerSL ℝ) (N := (k : ℕ∞))
  · intro j hj
    exact hf j (by exact_mod_cast hj)
  · exact hm
  · exact le_rfl
theorem adXy (k : ℕ) {f : E → ℂ}
    (hf : ∀ j : ℕ, j ≤ k → Integrable (fun x : E => ‖x‖ ^ j * ‖f x‖))
    (hm : AEStronglyMeasurable f) (x : E) :
    ‖iteratedFDeriv ℝ k (𝓕⁻ f) x‖ ≤
      (2 * Real.pi * ‖(-innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖) ^ k *
        ∫ y : E, ‖y‖ ^ k * ‖f y‖ := by
  rw [adXx k hf hm]
  have hi := VectorFourier.integrable_fourierPowSMulRight (-innerSL ℝ) (hf k le_rfl) hm
  calc
    _ ≤ ∫ y : E, ‖VectorFourier.fourierPowSMulRight (-innerSL ℝ) f y k‖ := by
      rw [Real.fourierInv_eq]
      apply (norm_integral_le_integral_norm _).trans_eq
      apply integral_congr_ae
      filter_upwards with y
      exact Circle.norm_smul _ _
    _ ≤ ∫ y : E,
        (2 * Real.pi * ‖(-innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖) ^ k *
          (‖y‖ ^ k * ‖f y‖) := by
      apply integral_mono hi.norm ((hf k le_rfl).const_mul _)
      intro y
      simpa only [mul_assoc] using
        VectorFourier.norm_fourierPowSMulRight_le (-innerSL ℝ) f y k
    _ = _ := integral_const_mul _ _
theorem adXg (k : ℕ) {s : ℝ}
    (hs : (n : ℝ) < 2 * s) (hsk : (n : ℝ) < 2 * (s - k))
    (u : cmM n) (x : E) :
    ‖iteratedFDeriv ℝ k (fAH hs u : E → ℂ) x‖ ≤
      ((2 * Real.pi * ‖(-innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖) ^ k *
        ‖fd5 k hsk‖) * ‖u‖ := by
  have heq : (fAH hs u : E → ℂ) =
      𝓕⁻ (fun y : E => (cFB s y : ℂ) * u y) := by
    funext y
    exact adXp hs u y
  rw [heq]
  have hf (j : ℕ) (hj : j ≤ k) : Integrable
      (fun y : E => ‖y‖ ^ j * ‖(cFB s y : ℂ) * u y‖) := by
    have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
    exact adXu j (by linarith) u
  have hm : AEStronglyMeasurable (fun y : E => (cFB s y : ℂ) * u y) :=
    (Complex.continuous_ofReal.comp (ny7 s)).aestronglyMeasurable.mul
      (Lp.stronglyMeasurable u).aestronglyMeasurable
  exact (adXy k hf hm x).trans
    ((mul_le_mul_of_nonneg_left (adXw k hsk u) (by positivity)).trans_eq
      (mul_assoc _ _ _).symm)
end PoincareMT.gtD
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace PoincareMT.amv
variable {iota : Type*}
def csi (a : iota → ℝ) : ENNReal :=
  ∑' i, ENNReal.ofReal (a i ^ 2)
theorem jp2 (x : State iota) :
    csi x = ENNReal.ofReal (‖x‖ ^ 2) := by
  have hs : Summable (fun i => x i ^ 2) := by
    simpa using (lp.memℓp x).summable
      (by norm_num : 0 < (2 : ENNReal).toReal)
  rw [g3i]
  simpa only [csi, sq_abs] using
    (ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg (x i)) hs).symm
theorem adZw {a : iota → ℝ}
    (ha : csi a ≠ ∞) : Memℓp a 2 := by
  have hs := ENNReal.summable_toReal ha
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofNat,
    Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs
def csh (a : iota → ℝ) : State iota := by
  classical
  exact if ha : Memℓp a 2 then ⟨a, ha⟩ else 0
@[simp] theorem eLx {a : iota → ℝ} (ha : Memℓp a 2)
    (i : iota) : csh a i = a i := by
  simp only [csh, dif_pos ha]
theorem adZx {a : iota → ℝ} (ha : Memℓp a 2) :
    ENNReal.ofReal (‖csh a‖ ^ 2) = csi a := by
  rw [← jp2]
  congr 1
  funext i
  exact eLx ha i
variable {α : Type*} [Qd α] {μ : Measure α}
theorem adZy [Countable iota] {a : α → iota → ℝ}
    (ha : ∀ i, AEStronglyMeasurable (fun t => a t i) μ) :
    AEMeasurable (fun t => csi (a t)) μ := by
  exact AEMeasurable.tsum (fun i => ((ha i).aemeasurable.pow_const 2).ennreal_ofReal)
theorem g3j [Countable iota]
    {a : α → iota → ℝ}
    (ha : ∀ i, AEStronglyMeasurable (fun t => a t i) μ)
    (zQ : (∫⁻ t, csi (a t) ∂μ) < ∞) :
    ∀ᵐ t ∂μ, Memℓp (a t) 2 := by
  filter_upwards [ae_lt_top' (adZy ha) zQ.ne] with t ht
  exact adZw ht.ne
theorem kZy [Countable iota]
    {a : α → iota → ℝ}
    (ha : ∀ i, AEStronglyMeasurable (fun t => a t i) μ)
    (hmem : ∀ᵐ t ∂μ, Memℓp (a t) 2) :
    AEStronglyMeasurable (fun t => csh (a t)) μ := by
  classical
  let r77 : Finset iota → α → State iota :=
    fun s t => ∑ i ∈ s, lp.single 2 i (a t i)
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset iota))
    (f := r77)
  · intro s
    apply Finset.aestronglyMeasurable_fun_sum
    intro i hi
    exact (lp.singleContinuousLinearMap ℝ (fun _ : iota => ℝ) 2 i).continuous.comp_aestronglyMeasurable
      (ha i)
  · filter_upwards [hmem] with t ht
    have h := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ∞)
      (csh (a t))
    simpa only [HasSum, SummationFilter.unconditional, r77,
      eLx ht] using h
theorem r78 [Countable iota]
    {a : α → iota → ℝ} (hmem : ∀ᵐ t ∂μ, Memℓp (a t) 2) :
    (∫⁻ t, ENNReal.ofReal (‖csh (a t)‖ ^ 2) ∂μ) =
      ∫⁻ t, csi (a t) ∂μ := by
  apply lintegral_congr_ae
  filter_upwards [hmem] with t ht
  exact adZx ht
theorem jp3 [Countable iota] {a : α → iota → ℝ}
    (ha : ∀ i, AEStronglyMeasurable (fun t => a t i) μ)
    (zQ : (∫⁻ t, csi (a t) ∂μ) < ∞) :
    MemLp (fun t => csh (a t)) 2 μ := by
  have hm := g3j ha zQ
  have hsm := kZy ha hm
  apply (memLp_two_iff_integrable_sq_norm hsm).mpr
  refine ⟨hsm.norm.pow 2, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall (fun t => sq_nonneg ‖csh (a t)‖))).mpr
  rwa [r78 hm]
theorem kZb [Countable iota]
    {a : α → iota → ℝ}
    (ha : ∀ i, AEStronglyMeasurable (fun t => a t i) μ)
    (zQ : (∫⁻ t, csi (a t) ∂μ) < ∞) :
    (∫ t, ‖csh (a t)‖ ^ 2 ∂μ) =
      (∫⁻ t, csi (a t) ∂μ).toReal := by
  have hm := g3j ha zQ
  have hsm := kZy ha hm
  have hi := (memLp_two_iff_integrable_sq_norm hsm).mp
    (jp3 ha zQ)
  have he := ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun t => sq_nonneg ‖csh (a t)‖))
  rw [r78 hm] at he
  have hn : 0 ≤ ∫ t, ‖csh (a t)‖ ^ 2 ∂μ :=
    integral_nonneg (fun t => sq_nonneg _)
  simpa only [ENNReal.toReal_ofReal hn] using congrArg ENNReal.toReal he
end PoincareMT.amv
end
end
section
set_option maxHeartbeats 1000000
noncomputable section
open TopologicalSpace
namespace PoincareMT.c1P
variable {V H : Type*}
  [Qa V] [Qf ℝ V] [Qk V]
  [Qa H] [Qf ℝ H] [Qk H]
abbrev kBf := {mu : ℝ // mu ≠ 0}
def di2 (J : V →L[ℝ] H) (mu : kBf) : Submodule ℝ H :=
  Module.End.eigenspace (operator J).toLinearMap mu.val
abbrev a5g (J : V →L[ℝ] H) :=
  (mu : kBf) × Fin (Module.finrank ℝ (di2 J mu))
def eFZ (J : V →L[ℝ] H) (hc : Ql J)
    (mu : kBf) :
    OrthonormalBasis (Fin (Module.finrank ℝ (di2 J mu))) ℝ (di2 J mu) := by
  letI : FiniteDimensional ℝ (di2 J mu) :=
    ad1G J hc mu.val mu.property
  exact stdOrthonormalBasis ℝ (di2 J mu)
def eigenvector (J : V →L[ℝ] H) (hc : Ql J) (i : a5g J) : H :=
  eFZ J hc i.1 i.2
theorem r8R (J : V →L[ℝ] H) (hc : Ql J) (i : a5g J) :
    eigenvector J hc i ∈ di2 J i.1 := (eFZ J hc i.1 i.2).property
theorem kBg (J : V →L[ℝ] H) (hc : Ql J)
    (i : a5g J) : operator J (eigenvector J hc i) = i.1.val • eigenvector J hc i :=
  Module.End.mem_eigenspace_iff.mp (r8R J hc i)
theorem i9B (J : V →L[ℝ] H) (hc : Ql J) :
    Orthonormal ℝ (eigenvector J hc) := by
  have acg : OrthogonalFamily ℝ (fun mu : kBf => di2 J mu)
      (fun mu => (di2 J mu).subtypeₗᵢ) :=
    (r8S J).orthogonalFamily_eigenspaces.comp Subtype.coe_injective
  exact acg.orthonormal_sigma_orthonormal (fun mu => (eFZ J hc mu).orthonormal)
theorem r8T (J : V →L[ℝ] H) (hc : Ql J)
    (i : a5g J) : eigenvector J hc i ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [(i9B J hc).norm_eq_one]
  exact one_ne_zero
theorem ad1H (J : V →L[ℝ] H) (hc : Ql J) :
    Submodule.span ℝ (Set.range (eigenvector J hc)) = ⨆ mu, di2 J mu := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (le_iSup (di2 J) i.1) (r8R J hc i)
  · refine iSup_le (fun mu => ?_)
    intro x hx
    let y : di2 J mu := ⟨x, hx⟩
    have hsum : (∑ j, (eFZ J hc mu).repr y j •
        eigenvector J hc ⟨mu, j⟩) = x := by
      have h := congrArg (fun z : di2 J mu => (z : H))
        ((eFZ J hc mu).sum_repr y)
      simpa only [Submodule.coe_sum, Submodule.coe_smul, eigenvector, y] using h
    rw [← hsum]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨mu, j⟩, rfl⟩))
theorem ad1I (J : V →L[ℝ] H) (hd : Jc J) :
    (⨆ mu, di2 J mu) =
      ⨆ mu : ℝ, Module.End.eigenspace (operator J).toLinearMap mu := by
  apply le_antisymm
  · exact iSup_le (fun mu => le_iSup _ mu.val)
  · refine iSup_le (fun mu => ?_)
    by_cases hmu : mu = 0
    · subst mu
      intro x hx
      have heq : operator J x = 0 := by
        simpa using Module.End.mem_eigenspace_iff.mp hx
      have hx0 : x = 0 := ad1J J hd (by simpa using heq)
      simpa only [hx0] using (Submodule.zero_mem (⨆ mu, di2 J mu))
    · exact le_iSup (di2 J) ⟨mu, hmu⟩
theorem ad1K (J : V →L[ℝ] H) (hc : Ql J)
    (hd : Jc J) : (Submodule.span ℝ (Set.range (eigenvector J hc)))ᗮ = ⊥ := by
  rw [ad1H, ad1I J hd]
  exact ad1L J hc
def aWc (J : V →L[ℝ] H) (hc : Ql J) (hd : Jc J) :
    Qz (a5g J) ℝ H :=
  HilbertBasis.mkOfOrthogonalEqBot (i9B J hc) (ad1K J hc hd)
@[simp] theorem nzU (J : V →L[ℝ] H) (hc : IsCompactOperator J)
    (hd : Jc J) (i : a5g J) : aWc J hc hd i = eigenvector J hc i := by
  simp only [aWc, HilbertBasis.coe_mkOfOrthogonalEqBot]
theorem nzR (J : V →L[ℝ] H) (hc : Ql J) (hd : Jc J)
    (f : H) (i : a5g J) :
    (aWc J hc hd).repr (operator J f) i =
      i.1.val * (aWc J hc hd).repr f i := by
  simp only [HilbertBasis.repr_apply_apply, nzU]
  rw [kBh, ← r8U, kBg]
  simp only [real_inner_smul_left]
theorem g3o (J : V →L[ℝ] H) (hc : Ql J)
    (hd : Jc J) (i : a5g J) : 0 < i.1.val :=
  r8V J hd (r8T J hc i) (kBg J hc i)
theorem r8W (J : V →L[ℝ] H) (hc : Ql J)
    (hd : Jc J) (hnorm : ‖J‖ ≤ 1) (i : a5g J) : i.1.val ≤ 1 :=
  ad1M J hd hnorm (r8T J hc i) (kBg J hc i)
def d1F (J : V →L[ℝ] H) (hc : Ql J)
    (hd : Jc J) (hnorm : ‖J‖ ≤ 1) (i : a5g J) : NNReal :=
  parameter i.1.val (g3o J hc hd i) (r8W J hc hd hnorm i)
@[simp] theorem nzS (J : V →L[ℝ] H) (hc : IsCompactOperator J)
    (hd : Jc J) (hnorm : ‖J‖ ≤ 1) (i : a5g J) :
    (d1F J hc hd hnorm i : ℝ) = i.1.val⁻¹ - 1 := rfl
theorem ad1N {iota : Type*} [SeparableSpace H]
    {e : iota → H} (he : Orthonormal ℝ e) : Countable iota := by
  classical
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense H
  haveI : Countable D := hD.to_subtype
  have hex (i : iota) : ∃ d : D, dist (d : H) (e i) < (1 / 3 : ℝ) := by
    obtain ⟨d, hdD, hball⟩ := hd.exists_mem_open Metric.isOpen_ball
      (Metric.nonempty_ball.mpr (by norm_num : (0 : ℝ) < 1 / 3))
    exact ⟨⟨d, hdD⟩, hball⟩
  choose pick hp using hex
  apply Function.Injective.countable (f := pick)
  intro i j hij
  by_contra hne
  have hs : dist (e i) (e j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, he.norm_eq_one i, he.norm_eq_one j, he.inner_eq_zero hne]
    norm_num
  have hleft : dist (e i) (pick i : H) < (1 / 3 : ℝ) := by
    simpa only [dist_comm] using hp i
  have hright : dist (pick i : H) (e j) < (1 / 3 : ℝ) := by
    rw [hij]
    exact hp j
  have hdist : dist (e i) (e j) < 1 := by
    linarith [dist_triangle (e i) (pick i : H) (e j)]
  have hslt : dist (e i) (e j) ^ 2 < (1 : ℝ) ^ 2 :=
    (sq_lt_sq₀ dist_nonneg zero_le_one).mpr hdist
  linarith
theorem r8X [SeparableSpace H] (J : V →L[ℝ] H)
    (hc : Ql J) : Countable (a5g J) :=
  ad1N (i9B J hc)
end PoincareMT.c1P
end
end
section
open Set Filter
open scoped InnerProductSpace Topology
namespace Poincare.acI
variable {E F : Type*} [Qa E] [Qf ℝ E]
  [Qa F] [Qf ℝ F]
lemma r6c (e : E ≃ₗᵢ[ℝ] F) (p n v : E) :
    ⟪e n, e v - e p⟫_ℝ = ⟪n, v - p⟫_ℝ := by
  rw [← e.map_sub, e.inner_map_map]
lemma jZM (e : E ≃ₗᵢ[ℝ] F) (p n : E) (v : F) :
    ⟪e n, v - e p⟫_ℝ = ⟪n, e.symm v - p⟫_ℝ := by
  simpa only [e.apply_symm_apply] using r6c e p n (e.symm v)
lemma iB7 (e : E ≃ₗᵢ[ℝ] F) {K : Set E} {q : E × E}
    (hq : q ∈ bV7 K) :
    (e q.1, e q.2) ∈ bV7 (e '' K) := by
  refine ⟨mem_image_of_mem e hq.1, ?_, ?_⟩
  · simpa only [e.norm_map] using hq.2.1
  · rintro _ ⟨z, hz, rfl⟩
    simpa only [r6c] using hq.2.2 z hz
lemma adTM (e : E ≃ₗᵢ[ℝ] F) {K : Set E} {q : E × E} :
    (e q.1, e q.2) ∈ bV7 (e '' K) ↔ q ∈ bV7 K := by
  refine ⟨fun hq => ?_, iB7 e⟩
  have h := iB7 e.symm hq
  have hK : e.symm '' (e '' K) = K := by
    ext z
    simp
  simpa only [e.symm_apply_apply, hK] using h
lemma adTK (e : E ≃ₗᵢ[ℝ] F) {K : Set E} {q : E × E} {R : ℝ} :
    (e q.1, e q.2) ∈ elm (e '' K) R ↔
      q ∈ elm K R := by
  change ((e q.1, e q.2) ∈ bV7 (e '' K) ∧ ‖e q.1‖ ≤ R) ↔
    (q ∈ bV7 K ∧ ‖q.1‖ ≤ R)
  rw [adTM, e.norm_map]
lemma adTN (e : E ≃ₗᵢ[ℝ] F) {K : Set E} {L : Set F}
    (hmap : e '' K = L) (v : E) :
    Metric.infDist (e v) L = Metric.infDist v K := by
  rw [← hmap]
  exact Metric.infDist_image e.isometry
lemma mcc (e : E ≃ₗᵢ[ℝ] F) {K : Set E} {L : Set F}
    (hmap : e '' K = L) (v : F) :
    Metric.infDist v L = Metric.infDist (e.symm v) K := by
  simpa only [e.apply_symm_apply] using adTN e hmap (e.symm v)
lemma tAd [FiniteDimensional ℝ E]
    {K : Set E} (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (e : E ≃ₗᵢ[ℝ] F) {L : Set F} (hmap : e '' K = L)
    {q : E × E} (hq : q ∈ bV7 K) (v : F) :
    ⟪e q.2, v - e q.1⟫_ℝ ≤ Metric.infDist v L := by
  rw [jZM, mcc e hmap]
  exact r59 hne hclosed hconv hq (e.symm v)
end Poincare.acI
end
section
set_option autoImplicit true
open MeasureTheory Set
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ}
def ajA (i : Fin n) : l9 n :=
  (EuclideanSpace.single i 1, 0)
def wW (i : Fin n) (u : l9 n → ℝ) (z : l9 n) : ℝ :=
  fderiv ℝ u z (ajA i)
def ait (u : l9 n → ℝ) (z : l9 n) : ℝ :=
  fderiv ℝ u z (0, 1)
structure Coefficients (n : ℕ) where
  principal : Fin n → Fin n → l9 n → ℝ
  drift : Fin n → l9 n → ℝ
  zeroth : l9 n → ℝ
def Coefficients.bv3 (C : Coefficients n) (U : Set (l9 n)) : Prop :=
  (∀ i j, Qj ℝ ∞ (C.principal i j) U) ∧
  (∀ i, Qj ℝ ∞ (C.drift i) U) ∧ Qj ℝ ∞ C.zeroth U
def Coefficients.elq (C : Coefficients n)
    (U : Set (l9 n)) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ z ∈ U, ∀ ξ : Euclid n,
    κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, C.principal i j z * ξ i * ξ j
def Coefficients.operator (C : Coefficients n) (u : l9 n → ℝ)
    (z : l9 n) : ℝ :=
  ait u z - (∑ i, ∑ j, C.principal i j z * wW i (wW j u) z) +
    (∑ i, C.drift i z * wW i u z) + C.zeroth z * u z
def Coefficients.adjoint (C : Coefficients n) (φ : l9 n → ℝ)
    (z : l9 n) : ℝ :=
  -ait φ z - (∑ i, ∑ j,
    wW j (wW i (fun y => C.principal i j y * φ y)) z) -
    (∑ i, wW i (fun y => C.drift i y * φ y) z) + C.zeroth z * φ z
def cg6 (C : Coefficients n) (u : l9 n → ℝ)
    (U : Set (l9 n)) : Prop :=
  LocallyIntegrableOn u U volume ∧
    ∀ φ : l9 n → ℝ, Qh ℝ ∞ φ → Qo φ → tsupport φ ⊆ U →
      (∫ z, u z * C.adjoint φ z) = 0
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal
namespace Poincare.Analysis.Sobolev
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
def d1x : Qx (0 : E) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
def aKO : E → ℝ := d1x.normed (volume : Measure E)
def bxz {ε : ℝ} (hε : 0 < ε) : Qx (0 : E) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith
def azq {ε : ℝ} (hε : 0 < ε) : E → ℝ :=
  (bxz (d := d) hε).normed (volume : Measure E)
omit [NeZero d] in
theorem crc {ε : ℝ} (hε : 0 < ε) :
    Qh ℝ (⊤ : ℕ∞) (azq (d := d) hε) :=
  (bxz (d := d) hε).contDiff_normed
omit [NeZero d] in
theorem eIj {ε : ℝ} (hε : 0 < ε) :
    Qi (azq (d := d) hε) :=
  (bxz (d := d) hε).continuous_normed
omit [NeZero d] in
theorem gmP {ε : ℝ} (hε : 0 < ε) (x : E) :
    0 ≤ azq (d := d) hε x :=
  (bxz (d := d) hε).nonneg_normed x
omit [NeZero d] in
theorem jvf {ε : ℝ} (hε : 0 < ε) :
    ∫ x, azq (d := d) hε x ∂(volume : Measure E) = 1 :=
  (bxz (d := d) hε).integral_normed
omit [NeZero d] in
theorem aesa {ε : ℝ} (hε : 0 < ε) :
    Integrable (azq (d := d) hε) (volume : Measure E) :=
  (bxz (d := d) hε).integrable_normed
omit [NeZero d] in
theorem bOg {ε : ℝ} (hε : 0 < ε) :
    Qo (azq (d := d) hε) :=
  (bxz (d := d) hε).hasCompactSupport_normed
omit [NeZero d] in
theorem kLE {ε : ℝ} (hε : 0 < ε) :
    Function.support (azq (d := d) hε) = Metric.ball (0 : E) ε := by
  unfold azq
  simpa [bxz] using
    (bxz (d := d) hε).support_normed_eq (μ := volume)
omit [NeZero d] in
theorem sLY {ε : ℝ} (hε : 0 < ε) :
    tsupport (azq (d := d) hε) = Metric.closedBall (0 : E) ε := by
  unfold azq
  simpa [bxz] using
    (bxz (d := d) hε).tsupport_normed_eq (μ := volume)
omit [NeZero d] in
theorem kB4
    {ε : ℝ} (hε : 0 < ε) :
    Function.support (azq (d := d) hε) ⊆ Metric.closedBall (0 : E) ε := by
  rw [kLE]
  exact Metric.ball_subset_closedBall
end Poincare.Analysis.Sobolev
end
end
section
set_option autoImplicit true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Poincare.Analysis.Sobolev.bgM
theorem nVZ
    {X E : Type*} [Qd X] [Qa E]
    {mu : Measure X} {s : Set X} (hs : Qw s)
    [IsFiniteMeasure (mu.restrict s)] {f : ℕ → X → E} {v : X → E}
    (hf : ∀ n, MemLp (f n) 2 (mu.restrict s))
    (hv : MemLp v 2 (mu.restrict s)) (hlim : TendstoUniformlyOn f v atTop s) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hv.toLp v)) := by
  let a : ℝ := (measureUnivNNReal (mu.restrict s) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹
  have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  rw [Metric.tendsto_atTop]
  intro eps oQ
  have hd : 0 < eps / (a + 1) := div_pos oQ (by linarith)
  have he := (Metric.tendstoUniformlyOn_iff.mp hlim) (eps / (a + 1)) hd
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hb : ∀ᵐ x ∂mu.restrict s,
      ‖((hf n).toLp (f n) - hv.toLp v) x‖ ≤ eps / (a + 1) := by
    filter_upwards [ae_restrict_mem hs, Lp.coeFn_sub ((hf n).toLp (f n)) (hv.toLp v),
      (hf n).coeFn_toLp, hv.coeFn_toLp] with x hx hsub hfn hvx
    rw [hsub, Pi.sub_apply, hfn, hvx]
    simpa only [dist_eq_norm, norm_sub_rev] using (hN n hn x hx).le
  calc
    _ ≤ a * (eps / (a + 1)) := Lp.norm_le_of_ae_bound hd.le hb
    _ < eps := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < a + 1)]
      nlinarith
theorem jis
    {F : Type*} [Qa F] [Qf ℝ F]
    {f : ℕ → F} {u v : F} (hs : Tendsto f atTop (𝓝 v))
    (hw : aLL f u) : u = v := by
  apply ext_inner_left ℝ
  intro z
  exact tendsto_nhds_unique (hw (innerSL ℝ z))
    ((innerSL ℝ z).continuous.tendsto v |>.comp hs)
end Poincare.Analysis.Sobolev.bgM
end
end
section
noncomputable section
open Filter Topology
namespace Poincare.Alexandrov
theorem nPv {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (nW : |a - b| ≤ c) (tW : c ≤ a + b) :
    Real.cos (aLG a c b) =
      (Real.sinh a * Real.cosh b - Real.cosh a * Real.sinh b *
        Real.cos (aLG a b c)) / Real.sinh c := by
  have bRW : |a - c| ≤ b := abs_le.mpr ⟨by linarith, by
    have h := le_abs_self (a - b)
    linarith⟩
  have b8Y : b ≤ a + c := by
    have h := neg_le_abs (a - b)
    linarith
  rw [g7m ha hc hb.le bRW b8Y,
    g7m ha hb hc.le nW tW]
  have hsa := (Real.sinh_pos_iff.mpr ha).ne'
  have hsb := (Real.sinh_pos_iff.mpr hb).ne'
  have hsc := (Real.sinh_pos_iff.mpr hc).ne'
  field_simp
  linear_combination (Real.cosh b) * (Real.cosh_sq_sub_sinh_sq a)
theorem sAg {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (jfz : α < Real.pi / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a c : ℝ, 0 < a → a < ε →
      |a - b| ≤ c → c ≤ a + b → aLG a b c ≤ α →
      Real.pi - 2 * α < aLG a c b := by
  let F : ℝ × ℝ → ℝ := fun v =>
    (Real.sinh v.1 * Real.cosh b - Real.cosh v.1 * Real.sinh b * Real.cos α) /
      Real.sinh v.2
  have hF : ContinuousAt F (0, b) := by
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact (Real.sinh_pos_iff.mpr hb).ne'
  have avB : F (0, b) = -Real.cos α := by
    dsimp [F]
    simp only [Real.sinh_zero, Real.cosh_zero, zero_mul, one_mul, zero_sub]
    field_simp
  have hcos : Real.cos (2 * α) < Real.cos α :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hα.le (by linarith) (by linarith)
  have o8 : F (0, b) < Real.cos (Real.pi - 2 * α) := by
    rw [avB, Real.cos_pi_sub]
    linarith
  have hev : ∀ᶠ v in 𝓝 (0, b), F v < Real.cos (Real.pi - 2 * α) :=
    hF.eventually_lt continuousAt_const o8
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min r (b / 2), lt_min hr (by positivity), ?_⟩
  intro a c ha har nW tW hangle
  have glu : a < r := har.trans_le (min_le_left _ _)
  have hab : a < b / 2 := har.trans_le (min_le_right _ _)
  have hcb : |c - b| ≤ a := abs_le.mpr ⟨by
    have h := neg_le_abs (a - b)
    linarith, by linarith⟩
  have hc : 0 < c := by
    have h := neg_le_abs (a - b)
    linarith
  have dMp : F (a, c) < Real.cos (Real.pi - 2 * α) := by
    apply hball
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ha]
    exact max_lt glu (hcb.trans_lt glu)
  have kH6 : Real.cos α ≤ Real.cos (aLG a b c) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (g7l a b c)
      (by linarith [Real.pi_pos]) hangle
  have j4 : Real.cos (aLG a c b) ≤ F (a, c) := by
    rw [nPv ha hb hc nW tW]
    apply div_le_div_of_nonneg_right _ (Real.sinh_pos_iff.mpr hc).le
    have hmul := mul_le_mul_of_nonneg_left kH6
      (mul_nonneg (Real.cosh_pos a).le (Real.sinh_pos_iff.mpr hb).le)
    dsimp [F]
    linarith only [hmul]
  have hstrict := j4.trans_lt dMp
  by_contra! hle
  have ano := Real.cos_le_cos_of_nonneg_of_le_pi
    (g7l a c b) (by linarith : Real.pi - 2 * α ≤ Real.pi) hle
  exact (not_lt_of_ge ano) hstrict
end Poincare.Alexandrov
end
end
section
open Filter Topology
namespace Poincare.Alexandrov
private theorem kH8
    {ι : Type*} {l : Filter ι} {t a : ι → ℝ} {a₀ : ℝ}
    (ht : Tendsto t l (𝓝 0)) (htne : ∀ᶠ j in l, t j ≠ 0)
    (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun j => Real.sinh (t j * a j) / t j) l (𝓝 a₀) := by
  have hprod : Tendsto (fun j => t j * a j) l (𝓝 0) := by
    simpa only [zero_mul] using ht.mul ha
  have heq := (Real.isEquivalent_sinh.comp_tendsto hprod).div
    (Asymptotics.IsEquivalent.refl (u := t) (l := l))
  apply heq.symm.tendsto_nhds
  apply ha.congr'
  filter_upwards [htne] with j hj
  simp only [Pi.div_apply, Function.comp_apply, id_eq, mul_div_cancel_left₀ _ hj]
private theorem sAW (x : ℝ) :
    Real.cosh x - 1 = 2 * Real.sinh (x / 2) ^ 2 := by
  have aEM := Real.cosh_two_mul (x / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at aEM
  nlinarith only [aEM, Real.cosh_sq_sub_sinh_sq (x / 2)]
private theorem kH9
    {ι : Type*} {l : Filter ι} {t a : ι → ℝ} {a₀ : ℝ}
    (ht : Tendsto t l (𝓝 0)) (htne : ∀ᶠ j in l, t j ≠ 0)
    (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun j => (Real.cosh (t j * a j) - 1) / t j ^ 2) l
      (𝓝 (a₀ ^ 2 / 2)) := by
  have h := (kH8 ht htne (ha.div_const 2)).pow 2
  have htwo := h.const_mul 2
  convert htwo using 1
  · ext j
    rw [sAW]
    rw [show t j * a j / 2 = t j * (a j / 2) by ring]
    ring
  · congr 1
    ring
theorem nPk
    {ι : Type*} {l : Filter ι} {t a b d : ι → ℝ} {a₀ b₀ d₀ : ℝ}
    (ht : Tendsto t l (𝓝 0)) (htne : ∀ᶠ j in l, t j ≠ 0)
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hd : Tendsto d l (𝓝 d₀)) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    Tendsto (fun j => aLG (t j * a j) (t j * b j) (t j * d j)) l
      (𝓝 (Real.arccos ((a₀ ^ 2 + b₀ ^ 2 - d₀ ^ 2) / (2 * a₀ * b₀)))) := by
  have sAX := kH8 ht htne ha
  have sAY := kH8 ht htne hb
  have hca := kH9 ht htne ha
  have hcb := kH9 ht htne hb
  have hcd := kH9 ht htne hd
  have sAZ : Tendsto (fun j => Real.cosh (t j * b j)) l (𝓝 1) := by
    simpa only [zero_mul, Real.cosh_zero, Function.comp_def] using
      Real.continuous_cosh.continuousAt.tendsto.comp (ht.mul hb)
  have hquot := (((hca.mul sAZ).add hcb).sub hcd).div (sAX.mul sAY)
    (mul_ne_zero ha₀.ne' hb₀.ne')
  have hratio : Tendsto (fun j =>
      (Real.cosh (t j * a j) * Real.cosh (t j * b j) - Real.cosh (t j * d j)) /
        (Real.sinh (t j * a j) * Real.sinh (t j * b j))) l
      (𝓝 ((a₀ ^ 2 + b₀ ^ 2 - d₀ ^ 2) / (2 * a₀ * b₀))) := by
    have heq : (fun j =>
        (((Real.cosh (t j * a j) - 1) / t j ^ 2) * Real.cosh (t j * b j) +
          (Real.cosh (t j * b j) - 1) / t j ^ 2 -
          (Real.cosh (t j * d j) - 1) / t j ^ 2) /
            ((Real.sinh (t j * a j) / t j) * (Real.sinh (t j * b j) / t j))) =ᶠ[l]
        (fun j =>
          (Real.cosh (t j * a j) * Real.cosh (t j * b j) - Real.cosh (t j * d j)) /
            (Real.sinh (t j * a j) * Real.sinh (t j * b j))) := by
      filter_upwards [htne] with j hj
      field_simp
      ring
    convert hquot.congr' heq using 1
    congr 1
    ring
  exact Real.continuous_arccos.continuousAt.tendsto.comp hratio
theorem sA0
    {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t : ℝ => aLG (t * a) (t * b) (t * d)) (𝓝[>] 0)
      (𝓝 (Real.arccos ((a ^ 2 + b ^ 2 - d ^ 2) / (2 * a * b)))) := by
  apply nPk
    (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds ha hb
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ne_of_gt ht
theorem sAa
    {θ θ' : ℝ} (hθ : 0 < θ) (kIa : θ < θ') (sA1 : θ' < Real.pi) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R d : ℝ, 0 < R → R < R₀ →
      0 ≤ d → d ≤ 2 * R →
      θ' ≤ Real.arccos ((2 * R ^ 2 - d ^ 2) / (2 * R ^ 2)) →
      θ < aLG R R d := by
  let D := Real.sqrt (2 - 2 * Real.cos θ')
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have d22 : D ^ 2 = 2 - 2 * Real.cos θ' :=
    Real.sq_sqrt (by linarith [Real.cos_le_one θ'])
  have lX : Real.arccos ((1 ^ 2 + 1 ^ 2 - D ^ 2) / (2 * 1 * 1)) = θ' := by
    rw [d22]
    convert Real.arccos_cos (hθ.trans kIa).le sA1.le using 1
    congr 1
    ring
  have abE := sA0 (d := D) zero_lt_one zero_lt_one
  rw [lX] at abE
  simp only [mul_one] at abE
  obtain ⟨R₀, hR₀, cQ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (abE.eventually_const_lt kIa)
  refine ⟨R₀, hR₀, ?_⟩
  intro R d hR d2T hd hdR hangle
  have hden : 0 < 2 * R ^ 2 := by positivity
  have sA2 : -1 ≤ (2 * R ^ 2 - d ^ 2) / (2 * R ^ 2) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith only [hd, hdR, hR]
  have sA3 : (2 * R ^ 2 - d ^ 2) / (2 * R ^ 2) ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [sq_nonneg d]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (hθ.trans kIa).le
    (Real.arccos_le_pi _) hangle
  rw [Real.cos_arccos sA2 sA3] at hcos
  have sA4 := (div_le_iff₀ hden).mp hcos
  have ahd : R * D ≤ d := by
    have abK := congrArg (fun x : ℝ => R ^ 2 * x) d22
    nlinarith only [sA4, abK, hd, mul_nonneg hR.le hD]
  have jfD : Real.cosh (R * D) ≤ Real.cosh d := by
    apply Real.cosh_le_cosh.mpr
    simpa only [abs_of_nonneg (mul_nonneg hR.le hD), abs_of_nonneg hd] using ahd
  have hmono : aLG R R (R * D) ≤ aLG R R d := by
    unfold aLG
    apply Real.arccos_le_arccos
    exact div_le_div_of_nonneg_right (sub_le_sub_left jfD _)
      (mul_nonneg (Real.sinh_pos_iff.mpr hR).le (Real.sinh_pos_iff.mpr hR).le)
  exact (cQ ⟨hR, d2T⟩).trans_le hmono
end Poincare.Alexandrov
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace Poincare.Alexandrov
theorem szV
    {f L : ℝ → ℝ} {a b : ℝ}
    (hf : Qb f (Icc a b)) (hL : Qh ℝ 2 L)
    (azn : ∀ t ∈ Ioo a b, deriv (deriv L) t = L t)
    (ha : L a ≤ f a) (hb : L b ≤ f b)
    (hsupport : ∀ t ∈ Ioo a b, ∀ ε : ℝ, 0 < ε →
      ∃ u : ℝ → ℝ, Qt ℝ 2 u t ∧ u t = f t ∧
        (∀ᶠ s in 𝓝 t, f s ≤ u s) ∧ deriv (deriv u) t ≤ f t + ε) :
    ∀ t ∈ Icc a b, L t ≤ f t := by
  intro t ht
  by_contra hnot
  let F : ℝ → ℝ := fun s => f s - L s
  have hFc : Qb F (Icc a b) := hf.sub hL.continuous.continuousOn
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t, ht⟩ hFc
  have hFx : F x < 0 := (hmin ht).trans_lt (sub_neg.mpr (lt_of_not_ge hnot))
  have hax : a < x := lt_of_le_of_ne hx.1 (by
    intro h
    have hFa : 0 ≤ F a := sub_nonneg.mpr ha
    rw [← h] at hFx
    exact (not_lt_of_ge hFa) hFx)
  have hxb : x < b := lt_of_le_of_ne hx.2 (by
    intro h
    have hFb : 0 ≤ F b := sub_nonneg.mpr hb
    rw [h] at hFx
    exact (not_lt_of_ge hFb) hFx)
  obtain ⟨u, hu, ayF, j4, kJ⟩ :=
    hsupport x ⟨hax, hxb⟩ (-F x / 2) (by linarith)
  have g7j : IsLocalMin (fun s => u s - L s) x := by
    filter_upwards [hmin.isLocalMin (Icc_mem_nhds hax hxb), j4] with s hs hsu
    change f x - L x ≤ f s - L s at hs
    rw [ayF]
    linarith
  have hnonneg := Poincare.Analysis.nPg
    (hu.sub hL.contDiffAt) g7j
  have fO : deriv (fun s => u s - L s) =ᶠ[𝓝 x]
      (fun s => deriv u s - deriv L s) := by
    filter_upwards [hu.eventually (by norm_num)] with s hs
    exact deriv_fun_sub (hs.differentiableAt (by norm_num))
      (hL.differentiable (by norm_num) s)
  have hud : Jd ℝ (deriv u) x :=
    (hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hLd : Jd ℝ (deriv L) x :=
    (hL.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fO.deriv_eq, deriv_fun_sub hud hLd, azn x ⟨hax, hxb⟩] at hnonneg
  dsimp [F] at kJ hFx
  linarith
private theorem nPh (A B t : ℝ) :
    Qq (fun s => A * Real.cosh s + B * Real.sinh s)
      (A * Real.sinh t + B * Real.cosh t) t :=
  ((Real.hasDerivAt_cosh t).const_mul A).add
    ((Real.hasDerivAt_sinh t).const_mul B)
private theorem szW (A B t : ℝ) :
    deriv (deriv (fun s => A * Real.cosh s + B * Real.sinh s)) t =
      A * Real.cosh t + B * Real.sinh t := by
  have fO : deriv (fun s => A * Real.cosh s + B * Real.sinh s) =
      (fun s => A * Real.sinh s + B * Real.cosh s) := by
    funext s
    exact (nPh A B s).deriv
  rw [fO]
  exact (((Real.hasDerivAt_sinh t).const_mul A).add
    ((Real.hasDerivAt_cosh t).const_mul B)).deriv
theorem szX
    {f u : ℝ → ℝ} {b v₀ : ℝ} (hb : 0 < b)
    (hf : Qb f (Icc 0 b))
    (ayF : u 0 = f 0) (j4 : ∀ᶠ s in 𝓝 0, f s ≤ u s)
    (hu : Qq u v₀ 0)
    (hsupport : ∀ t ∈ Ioo 0 b, ∀ ε : ℝ, 0 < ε →
      ∃ v : ℝ → ℝ, Qt ℝ 2 v t ∧ v t = f t ∧
        (∀ᶠ s in 𝓝 t, f s ≤ v s) ∧ deriv (deriv v) t ≤ f t + ε) :
    f b ≤ f 0 * Real.cosh b + v₀ * Real.sinh b := by
  let B : ℝ := (f b - f 0 * Real.cosh b) / Real.sinh b
  let L : ℝ → ℝ := fun t => f 0 * Real.cosh t + B * Real.sinh t
  have dMj : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hL0 : L 0 = f 0 := by simp [L]
  have hLb : L b = f b := by
    dsimp [L, B]
    rw [div_mul_cancel₀ _ dMj.ne']
    ring
  have g7k : ∀ t ∈ Icc 0 b, L t ≤ f t :=
    szV hf (by dsimp [L]; fun_prop)
      (fun t _ => szW (f 0) B t)
      hL0.le hLb.le hsupport
  have hLd : Qq L B 0 := by
    simpa [L] using nPh (f 0) B 0
  have fC5 : B ≤ v₀ := by
    apply le_of_tendsto_of_tendsto
      (hLd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))
      (hu.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds,
      j4.filter_mono nhdsWithin_le_nhds] with t ht htb htu
    have htpos : 0 < t := ht
    simp only [slope_def_field, hL0, ayF]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right ((g7k t ⟨htpos.le, htb.le⟩).trans htu) _)
      (sub_nonneg.mpr htpos.le)
  have h := (div_le_iff₀ dMj).mp fC5
  linarith
end Poincare.Alexandrov
end
end
section
namespace Poincare.Alexandrov
def bdk (X : Type*) [MetricSpace X] (α : ℝ) (N : ℕ) : Prop :=
  ∀ (k : ℕ) (p : X) (q : Fin k → X),
    (∀ i, q i ≠ p) →
    (∀ i j, i ≠ j →
      α < aLG (dist p (q i)) (dist p (q j)) (dist (q i) (q j))) →
    k ≤ N
theorem bdk.kH0
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] {α : ℝ} {N : ℕ}
    (hY : bdk Y α N) {f : X → Y} (hf : Isometry f) :
    bdk X α N := by
  intro k p q hq hangle
  apply hY k (f p) (f ∘ q)
  · intro i
    exact hf.injective.ne (hq i)
  · intro i j hij
    simpa only [Function.comp_apply, hf.dist_eq] using hangle i j hij
end Poincare.Alexandrov
end
section
noncomputable section
open InnerProductGeometry
namespace Poincare.Alexandrov
variable {V : Type*} [Qa V] [Qf ℝ V]
theorem szS (u v w : V) :
    angle u v + angle u w + angle v w ≤ 2 * Real.pi := by
  have h := angle_le_angle_add_angle u (-v) w
  rw [angle_neg_right, angle_neg_left] at h
  linarith
theorem nPe {r s t : ℝ} (hr : 0 < r) (hs : 0 < s)
    {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : Real.cosh t ≤ Real.cosh r * Real.cosh s -
      Real.sinh r * Real.sinh s * inner ℝ u v) :
    aLG r s t ≤ angle u v := by
  unfold aLG angle
  rw [hu, hv, mul_one, div_one]
  apply Real.arccos_le_arccos
  apply (le_div_iff₀ (mul_pos (Real.sinh_pos_iff.mpr hr)
    (Real.sinh_pos_iff.mpr hs))).mpr
  nlinarith
end Poincare.Alexandrov
end
end
section
open scoped BigOperators InnerProductSpace
namespace Poincare.Geometry.avP.aIX
theorem szf
    {E : Type*} [Qa E] [Qf ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hn : Module.finrank ℝ E = m + 1)
    (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) (β : ℝ)
    (j4 : ∀ i, hA.eigenvalues hn i ≤ β) (hβ : 0 ≤ β)
    (u v : E) (hu : ⟪u, u⟫_ℝ = 1) (hv : ⟪v, v⟫_ℝ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) :
    -(bRO (A.trace ℝ E) + (m : ℝ) * β) * β ≤
      ⟪A u, u⟫_ℝ * ⟪A v, v⟫_ℝ - ⟪A u, v⟫_ℝ ^ 2 := by
  let b := hA.eigenvectorBasis hn
  have hinner (x y : E) :
      ⟪x, y⟫_ℝ = ∑ i, b.repr x i * b.repr y i := by
    have heq := b.repr.inner_map_map x y
    rw [PiLp.inner_apply] at heq
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using heq.symm
  have bdo (x y : E) :
      ⟪A x, y⟫_ℝ = ∑ i, hA.eigenvalues hn i * b.repr x i * b.repr y i := by
    rw [hinner]
    simp only [b, hA.eigenvectorBasis_apply_self_apply, RCLike.ofReal_real_eq_id, id_eq]
  have hsq (x : E) :
      ⟪A x, x⟫_ℝ = ∑ i, hA.eigenvalues hn i * (b.repr x i) ^ 2 := by
    rw [bdo]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsq, hsq, bdo]
  apply sy8
    (hA.eigenvalues hn) (fun i => b.repr u i) (fun i => b.repr v i)
    (A.trace ℝ E) β (hA.trace_eq_sum_eigenvalues hn) j4 hβ
  · simpa only [hinner, pow_two] using hu
  · simpa only [hinner, pow_two] using hv
  · simpa only [hinner] using huv
end Poincare.Geometry.avP.aIX
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
namespace Poincare.apI
lemma sqD
    {A : ℝ → ℝ} {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b) (hα : 0 ≤ α)
    (hc : Qb A (Icc a b))
    (hd : DifferentiableOn ℝ A (Ioo a b))
    (hi : Qp (deriv A) volume a b)
    (hA : ∀ t ∈ Icc a b, 0 ≤ A t) :
    -(∫ t in a..b, deriv A t * (α / t)) ≤ A a * (α / a) := by
  have hu : Qb (fun t : ℝ => α / t) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.div continuousOn_id (fun t ht => (ha.trans_le ht.1).ne')
  have hu' : Qb (fun t : ℝ => -α / t ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero _ (ha.trans_le ht.1).ne')
  have hc' : ContinuousOn A (uIcc a b) := by rwa [uIcc_of_le hab]
  have aqU := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu hc'
    (fun t ht => by
      have ht' : t ∈ Ioo a b := by simpa only [min_eq_left hab, max_eq_right hab] using ht
      convert (hasDerivAt_const t α).div (hasDerivAt_id t) (ha.trans ht'.1).ne' using 1 <;>
        first | rfl | simp)
    (fun t ht => by
      have ht' : t ∈ Ioo a b := by simpa only [min_eq_left hab, max_eq_right hab] using ht
      exact (hd t ht').differentiableAt (isOpen_Ioo.mem_nhds ht') |>.hasDerivAt)
    hu'.intervalIntegrable hi
  have hneg : (∫ t in a..b, (-α / t ^ 2) * A t) ≤ 0 := by
    have h := intervalIntegral.integral_nonneg (μ := volume) hab
      (f := fun t => -((-α / t ^ 2) * A t))
      (fun t ht => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (sq_nonneg t)) (hA t ht)))
    simpa only [intervalIntegral.integral_neg, neg_nonneg] using h
  have hb := mul_nonneg (div_nonneg hα (ha.trans_le hab).le) (hA b ⟨hab, le_rfl⟩)
  simp_rw [mul_comm (α / _) (deriv A _)] at aqU
  nlinarith
end Poincare.apI
end
section
open Set Filter MeasureTheory
open scoped BigOperators
namespace Poincare.apI
theorem fCG
    {X ι : Type*} [Qd X] {μ : Measure X}
    {U : Set X} (hU : Qw U) (S : Finset ι) (B : ι → Set X)
    (hB : ∀ q ∈ S, Qw (B q))
    {h : X → ℝ} (hhn : ∀ x, 0 ≤ h x)
    (hUi : IntegrableOn h U μ) (hBi : ∀ q ∈ S, IntegrableOn h (B q) μ)
    (hcover : U ⊆ ⋃ q ∈ S, B q) :
    (∫ x in U, h x ∂μ) ≤ ∑ q ∈ S, ∫ x in B q, h x ∂μ := by
  classical
  have hind (q) (hq : q ∈ S) : Integrable ((B q).indicator h) μ :=
    (integrable_indicator_iff (hB q hq)).mpr (hBi q hq)
  have hpoint (x : X) : U.indicator h x ≤ ∑ q ∈ S, (B q).indicator h x := by
    by_cases hx : x ∈ U
    · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (hcover hx)
      rw [indicator_of_mem hx]
      calc
        h x = (B q).indicator h x := (indicator_of_mem hxq h).symm
        _ ≤ _ := Finset.single_le_sum
          (fun y _ => indicator_nonneg (fun z _ => hhn z) x) hq
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg fun q _ => indicator_nonneg (fun z _ => hhn z) x
  have h := integral_mono ((integrable_indicator_iff hU).mpr hUi)
    (integrable_finsetSum S hind) hpoint
  rw [integral_indicator hU, integral_finsetSum S hind] at h
  refine h.trans_eq (Finset.sum_congr rfl ?_)
  intro q hq
  exact integral_indicator (hB q hq)
theorem ssV
    {X ι : Type*} [Qd X] [Fintype ι] {μ : Measure X}
    {U : Set X} (hU : Qw U) (V : ι → Set X)
    (hV : ∀ i, Qw (V i)) {h : X → ℝ} (hhn : ∀ x, 0 ≤ h x)
    (hUi : IntegrableOn h U μ) (hVi : ∀ i, IntegrableOn h (V i) μ) :
    (∫ x in U, h x ∂μ) ≤ (∫ x in U \ ⋃ i, V i, h x ∂μ) +
      ∑ i, ∫ x in V i, h x ∂μ := by
  classical
  let B : Option ι → Set X := Option.elim' (U \ ⋃ i, V i) V
  have hB (i : Option ι) : Qw (B i) := by
    cases i with
    | none => exact hU.diff (MeasurableSet.iUnion hV)
    | some i => exact hV i
  have hiB (i : Option ι) : IntegrableOn h (B i) μ := by
    cases i with
    | none => exact hUi.mono_set sdiff_subset
    | some i => exact hVi i
  have hcover : U ⊆ ⋃ i ∈ (Finset.univ : Finset (Option ι)), B i := by
    intro x hx
    by_cases hv : x ∈ ⋃ i, V i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hv
      exact mem_iUnion₂.mpr ⟨some i, Finset.mem_univ _, hi⟩
    · exact mem_iUnion₂.mpr ⟨none, Finset.mem_univ _, hx, hv⟩
  simpa [B, Fintype.sum_option, add_comm] using fCG
    hU Finset.univ B (fun i _ => hB i) hhn hUi (fun i _ => hiB i) hcover
theorem nMW
    {X : ℕ → Type*} [∀ j, Qd (X j)] {ι : Type*} [Fintype ι]
    (μ : ∀ j, Measure (X j)) (U : ∀ j, Set (X j)) (V : ∀ j, ι → Set (X j))
    (h : ∀ j, X j → ℝ) (hU : ∀ j, Qw (U j))
    (hV : ∀ j i, Qw (V j i)) (hhn : ∀ j x, 0 ≤ h j x)
    (hUi : ∀ j, IntegrableOn (h j) (U j) (μ j))
    (hVi : ∀ j i, IntegrableOn (h j) (V j i) (μ j))
    (C : ℝ) (abY : ∀ j, (∫ x in U j \ ⋃ i, V j i, h j x ∂μ j) ≤ C)
    (abo : ∀ B : ℝ, ∃ j, B < ∫ x in U j, h j x ∂μ j) :
    ∃ i : ι, ∃ phi : ℕ → ℕ, StrictMono phi ∧
      Tendsto (fun j => ∫ x in V (phi j) i, h (phi j) x ∂μ (phi j)) atTop atTop := by
  classical
  have ssW : ∃ i : ι, ∀ B : ℝ, ∃ j, B < ∫ x in V j i, h j x ∂μ j := by
    by_contra hb
    push Not at hb
    choose b hb using hb
    obtain ⟨j, hj⟩ := abo (C + ∑ i, b i)
    have hcover := ssV (hU j) (V j) (hV j)
      (hhn j) (hUi j) (hVi j)
    exact (not_le_of_gt hj) (hcover.trans (add_le_add (abY j)
      (Finset.sum_le_sum (fun i _ => hb i j))))
  obtain ⟨i, hi⟩ := ssW
  obtain ⟨phi, jw, hvalue⟩ := nMQ
    (fun j => ∫ x in V j i, h j x ∂μ j) (fun j => (j : ℝ)) hi
  exact ⟨i, phi, jw, tendsto_atTop_mono (fun j => (hvalue j).le)
    tendsto_natCast_atTop_atTop⟩
end Poincare.apI
end
section
open scoped InnerProductSpace BigOperators
namespace Poincare.apI
variable {ι : Type*} [Fintype ι]
theorem nN4
    (A : ι → ι → ℝ) {a δ : ℝ} (hδ : 0 ≤ δ)
    (hdiag : ∀ i, a ≤ A i i)
    (mD : ∀ i j, i ≠ j → |A i j| ≤ δ) (i : ι) :
    a - (Fintype.card ι : ℝ) * δ ≤ ∑ j, A i j := by
  classical
  have hterm (j : ι) : (if i = j then a else 0) - δ ≤ A i j := by
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      linarith [hdiag i]
    · simp only [if_neg hij, zero_sub]
      exact (abs_le.mp (mD i j hij)).1
  simpa [Finset.sum_sub_distrib] using
    (Finset.sum_le_sum (s := Finset.univ) fun j _ => hterm j)
theorem swe
    (A : ι → ι → ℝ) (c : ι → ℝ)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hrow : ∀ i, 0 < ∑ j, A i j)
    (hpair : ∀ i, ∑ j, A i j * c j ≤ 0) : ∀ i, c i ≤ 0 := by
  classical
  intro i
  by_contra! hi
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ c
    ⟨i, Finset.mem_univ i⟩
  have hpos : 0 < c i₀ := hi.trans_le (hmax i (Finset.mem_univ i))
  have acM : (∑ j, A i₀ j) * c i₀ ≤ ∑ j, A i₀ j * c j := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i₀ = j
    · subst j
      exact le_rfl
    · exact mul_le_mul_of_nonpos_left (hmax j (Finset.mem_univ j)) (hoff i₀ j hij)
  have mo := mul_pos (hrow i₀) hpos
  linarith [hpair i₀]
theorem kHg
    (A : ι → ι → ℝ) (c : ι → ℝ) {a δ : ℝ} (hδ : 0 ≤ δ)
    (hdiag : ∀ i, a ≤ A i i)
    (mD : ∀ i j, i ≠ j → |A i j| ≤ δ)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hpos : 0 < a - (Fintype.card ι : ℝ) * δ)
    (hpair : ∀ i, ∑ j, A i j * c j ≤ 0) : ∀ i, c i ≤ 0 := by
  apply swe A c hoff
  · intro i
    exact hpos.trans_le (nN4 A hδ hdiag mD i)
  · exact hpair
theorem swg
    (A : ι → ι → ℝ) (c : ι → ℝ) {a δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hdiag : ∀ i, a ≤ A i i)
    (mD : ∀ i j, i ≠ j → |A i j| ≤ δ)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hpos : 0 < a - (Fintype.card ι : ℝ) * δ)
    (hpair : ∀ i, |∑ j, A i j * c j| ≤ ε) :
    ∀ i, |c i| ≤ ε / (a - (Fintype.card ι : ℝ) * δ) := by
  classical
  let B := ε / (a - (Fintype.card ι : ℝ) * δ)
  have hB : 0 ≤ B := div_nonneg hε hpos.le
  have avZ (i : ι) : ε ≤ ∑ j, A i j * B := by
    rw [← Finset.sum_mul]
    calc
      ε = (a - (Fintype.card ι : ℝ) * δ) * B := by
        dsimp [B]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (nN4 A hδ hdiag mD i) hB
  have hu : ∀ i, c i - B ≤ 0 := by
    apply kHg A (fun i => c i - B)
      hδ hdiag mD hoff hpos
    intro i
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith [(abs_le.mp (hpair i)).2, avZ i]
  have hl : ∀ i, -c i - B ≤ 0 := by
    apply kHg A (fun i => -c i - B)
      hδ hdiag mD hoff hpos
    intro i
    simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    linarith [(abs_le.mp (hpair i)).1, avZ i]
  intro i
  change |c i| ≤ B
  exact abs_le.mpr ⟨by linarith [hl i], by linarith [hu i]⟩
theorem swh
    (A : ι → ι → ℝ) (c : ι → ℝ) {a δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hdiag : ∀ i, a ≤ A i i)
    (mD : ∀ i j, i ≠ j → |A i j| ≤ δ)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hpos : 0 < a - (Fintype.card ι : ℝ) * δ)
    (hpair : ∀ i, |∑ j, A i j * c j| ≤ ε) :
    (∑ i, |c i|) ≤ (Fintype.card ι : ℝ) * ε /
      (a - (Fintype.card ι : ℝ) * δ) := by
  have hbound := swg A c
    hδ hε hdiag mD hoff hpos hpair
  calc
    _ ≤ ∑ _i : ι, ε / (a - (Fintype.card ι : ℝ) * δ) :=
      Finset.sum_le_sum fun i _ => hbound i
    _ = _ := by simp [mul_div_assoc]
end Poincare.apI
end
section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace BigOperators
namespace Poincare.apI
variable {E ι : Type*} [Qa E] [Qf ℝ E] [Fintype ι]
theorem sxP
    (v : ι → E) (c : ι → ℝ) {a δ : ℝ} (hδ : 0 ≤ δ)
    (hdiag : ∀ i, a ≤ ‖v i‖ ^ 2)
    (mD : ∀ i j, i ≠ j → |⟪v i, v j⟫_ℝ| ≤ δ) :
    (a - (Fintype.card ι : ℝ) * δ) * (∑ i, c i ^ 2) ≤
      ‖∑ i, c i • v i‖ ^ 2 := by
  classical
  have hp (i j : ι) :
      (if i = j then a * c i ^ 2 else 0) - δ * |c i| * |c j| ≤
        c i * c j * ⟪v i, v j⟫_ℝ := by
    by_cases hij : i = j
    · subst j
      simp only [ite_true, real_inner_self_eq_norm_sq]
      have h := mul_le_mul_of_nonneg_left (hdiag i) (sq_nonneg (c i))
      nlinarith [mul_nonneg hδ (sq_nonneg |c i|)]
    · rw [if_neg hij, zero_sub]
      have h := mul_le_mul_of_nonneg_left (mD i j hij)
        (mul_nonneg (abs_nonneg (c i)) (abs_nonneg (c j)))
      have he : |c i * c j * ⟪v i, v j⟫_ℝ| ≤ δ * |c i| * |c j| := by
        simpa only [abs_mul, mul_comm, mul_left_comm, mul_assoc] using h
      exact (abs_le.mp he).1
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hp i j
  have hexp : ‖∑ i, c i • v i‖ ^ 2 =
      ∑ i, ∑ j, c i * c j * ⟪v i, v j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsum : a * (∑ i, c i ^ 2) - δ * (∑ i, |c i|) ^ 2 ≤
      ‖∑ i, c i • v i‖ ^ 2 := by
    rw [hexp]
    convert hs using 1 <;> first
      | rfl
      | simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum, sq, mul_assoc]
    congr 1
    exact Finset.sum_comm
  have hCS : (∑ i, |c i|) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ i, c i ^ 2 := by
    simpa only [Finset.card_univ, sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |c i|))
  have zL := mul_le_mul_of_nonneg_left hCS hδ
  nlinarith
theorem sxQ
    [FiniteDimensional ℝ E]
    (v : ι → E) (z : E) {a δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hdiag : ∀ i, a ≤ ‖v i‖ ^ 2)
    (mD : ∀ i j, i ≠ j → |⟪v i, v j⟫_ℝ| ≤ δ)
    (hpos : 0 < a - (Fintype.card ι : ℝ) * δ)
    (hz : ∀ i, |⟪z, v i⟫_ℝ| ≤ ε) :
    ‖(Submodule.span ℝ (Set.range v)).starProjection z‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * ε ^ 2 / (a - (Fintype.card ι : ℝ) * δ) := by
  classical
  let V := Submodule.span ℝ (Set.range v)
  let p := V.starProjection z
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (V.starProjection_apply_mem z)
  have acN := sxP v c hδ hdiag mD
  rw [hc] at acN
  change (a - (Fintype.card ι : ℝ) * δ) * (∑ i, c i ^ 2) ≤ ‖p‖ ^ 2 at acN
  have hpair : ⟪z, p⟫_ℝ = ‖p‖ ^ 2 := by
    have h := V.starProjection_inner_eq_zero z p (V.starProjection_apply_mem z)
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at h
    exact sub_eq_zero.mp h
  have heq : ‖p‖ ^ 2 = ∑ i, c i * ⟪z, v i⟫_ℝ := by
    rw [← hpair, show p = ∑ i, c i • v i from hc.symm]
    simp only [inner_sum, real_inner_smul_right]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun i => ⟪z, v i⟫_ℝ)
  have hb : (∑ i, ⟪z, v i⟫_ℝ ^ 2) ≤ (Fintype.card ι : ℝ) * ε ^ 2 := by
    calc
      _ ≤ ∑ _i : ι, ε ^ 2 := Finset.sum_le_sum fun i _ => by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hε).mpr (hz i)
      _ = _ := by simp
  have hS : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ (Fintype.card ι : ℝ) * ε ^ 2 := by positivity
  have hbound : (‖p‖ ^ 2) ^ 2 ≤ (∑ i, c i ^ 2) *
      ((Fintype.card ι : ℝ) * ε ^ 2) := by
    rw [heq]
    exact hCS.trans (mul_le_mul_of_nonneg_left hb hS)
  have aWT := mul_le_mul_of_nonneg_left hbound hpos.le
  have e81 := mul_le_mul_of_nonneg_right acN hB
  apply (le_div_iff₀ hpos).mpr
  change ‖p‖ ^ 2 * _ ≤ _
  by_cases hp : ‖p‖ ^ 2 = 0
  · rw [hp, zero_mul]
    exact hB
  · have hp' : 0 < ‖p‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hp)
    nlinarith
theorem sw0
    [FiniteDimensional ℝ E]
    (v w : ι → E) (z z' : E) {δ : ℝ} (hδ : 0 ≤ δ)
    (cQ : δ ≤ 1 / (8 * ((Fintype.card ι : ℝ) + 1)))
    (hw : ∀ i, ‖w i‖ ≤ 1)
    (atY : ∀ i, ⟪v i, w i⟫_ℝ ≤ -1 + 2 * δ)
    (mD : ∀ i j, i ≠ j → |⟪v i, v j⟫_ℝ| ≤ δ)
    (hz' : ‖z'‖ ≤ 1) (sxR : ⟪z, z'⟫_ℝ ≤ -1 + 2 * δ)
    (sxS : ∀ i, |⟪z, v i⟫_ℝ| ≤ δ) :
    1 / 2 ≤ ‖(Submodule.span ℝ (Set.range v))ᗮ.starProjection z‖ := by
  have hk : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have ad7 : 0 ≤ (Fintype.card ι : ℝ) * δ := mul_nonneg hk hδ
  have hmul := (le_div_iff₀
    (by positivity : (0 : ℝ) < 8 * ((Fintype.card ι : ℝ) + 1))).mp cQ
  have aqC : δ ≤ 1 / 8 := by nlinarith
  have hkδ : (Fintype.card ι : ℝ) * δ ≤ 1 / 8 := by nlinarith
  have nW : 0 ≤ 1 - 2 * δ := by linarith
  have hdiag (i : ι) : (1 - 2 * δ) ^ 2 ≤ ‖v i‖ ^ 2 :=
    (sq_le_sq₀ nW (norm_nonneg _)).mpr
      (e8S (v i) (w i) (hw i) (atY i))
  have hden : 1 / 4 ≤ (1 - 2 * δ) ^ 2 - (Fintype.card ι : ℝ) * δ := by
    nlinarith [sq_nonneg δ]
  have hnum : (Fintype.card ι : ℝ) * δ ^ 2 ≤ 1 / 64 := by
    have h := mul_le_mul hkδ aqC hδ (by norm_num : (0 : ℝ) ≤ 1 / 8)
    nlinarith
  have hp := sxQ v z hδ hδ hdiag mD
    (by linarith : 0 < (1 - 2 * δ) ^ 2 - (Fintype.card ι : ℝ) * δ) sxS
  have r8 : ‖(Submodule.span ℝ (Set.range v)).starProjection z‖ ^ 2 ≤ 1 / 16 := by
    apply hp.trans
    apply (div_le_iff₀ (by linarith :
      0 < (1 - 2 * δ) ^ 2 - (Fintype.card ι : ℝ) * δ)).mpr
    linarith
  have hz := e8S z z' hz' sxR
  have bZG := (sq_le_sq₀ nW (norm_nonneg z)).mpr hz
  have aeWM := (Submodule.span ℝ (Set.range v)).norm_sq_eq_add_norm_sq_starProjection z
  have ht := norm_nonneg ((Submodule.span ℝ (Set.range v))ᗮ.starProjection z)
  nlinarith [sq_nonneg δ]
end Poincare.apI
end
section
set_option autoImplicit true
open scoped BigOperators
namespace Poincare.Geometry.avP.Operator
variable {I : Type*} [Fintype I] [DecidableEq I]
private def dMh (a b i j : I) : ℝ :=
  (if i = a then if j = b then 1 else 0 else 0) -
    (if i = b then if j = a then 1 else 0 else 0)
omit [Fintype I] in
private theorem jfp (a b i j : I) :
    dMh a b i j = -dMh a b j i := by
  simp only [dMh]
  split_ifs <;> simp_all
private theorem nOW (a b : I) (f : I → I → ℝ) :
    (∑ i, ∑ j, dMh a b i j * f i j) = f a b - f b a := by
  simp [dMh, sub_mul, ite_mul, Finset.sum_sub_distrib]
private theorem nOX (a b : I) :
    (∑ i, ∑ j, (dMh a b i j) ^ 2) ≤ 2 := by
  have h := nOW a b (dMh a b)
  simp only [← pow_two] at h
  rw [h]
  simp only [dMh]
  split_ifs <;> norm_num
private theorem nOY
    (R : I → I → I → I → ℝ)
    (fO : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (a b c d : I) :
    (∑ i, ∑ j, ∑ k, ∑ l,
      dMh a b i j * dMh c d k l * R i j k l) =
      4 * R a b c d := by
  simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [nOW]
  rw [hlast a b d c, fO b a c d, fO b a d c, hlast a b d c]
  ring
theorem szg
    (R : I → I → I → I → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (fO : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (hpair : ∀ i j k l, R i j k l = R k l i j)
    (yZ : ∀ A : I → I → ℝ, (∀ i j, A i j = -A j i) →
      |∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * R i j k l| ≤
        K * ∑ i, ∑ j, (A i j) ^ 2)
    (a b c d : I) : |R a b c d| ≤ K := by
  let A := dMh a b
  let B := dMh c d
  have aeB := yZ (fun i j ↦ A i j + B i j) (by
    intro i j
    dsimp [A, B]
    rw [jfp a b i j, jfp c d i j]
    ring)
  have aec := yZ (fun i j ↦ A i j - B i j) (by
    intro i j
    dsimp [A, B]
    rw [jfp a b i j, jfp c d i j]
    ring)
  have aA8 :
      (∑ i, ∑ j, ∑ k, ∑ l, (A i j + B i j) * (A k l + B k l) * R i j k l) -
      (∑ i, ∑ j, ∑ k, ∑ l, (A i j - B i j) * (A k l - B k l) * R i j k l) =
      16 * R a b c d := by
    simp only [add_mul, mul_add, sub_mul, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hab := nOY R fO hlast a b c d
    have hba := nOY R fO hlast c d a b
    change (∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * R i j k l) = _ at hab
    change (∑ i, ∑ j, ∑ k, ∑ l, B i j * A k l * R i j k l) = _ at hba
    rw [hpair c d a b] at hba
    linarith
  have hnorm :
      (∑ i, ∑ j, (A i j + B i j) ^ 2) +
      (∑ i, ∑ j, (A i j - B i j) ^ 2) ≤ 8 := by
    have heq :
        (∑ i, ∑ j, (A i j + B i j) ^ 2) +
        (∑ i, ∑ j, (A i j - B i j) ^ 2) =
        2 * (∑ i, ∑ j, (A i j) ^ 2) +
        2 * (∑ i, ∑ j, (B i j) ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq]
    linarith [nOX a b, nOX c d]
  have hp := (abs_le.mp aeB)
  have hm := (abs_le.mp aec)
  have aeWS := mul_le_mul_of_nonneg_left hnorm hK
  apply abs_le.mpr
  constructor <;> nlinarith
end Poincare.Geometry.avP.Operator
end
section
set_option autoImplicit true
open scoped BigOperators
namespace Poincare.Geometry.avP.Operator
theorem szC
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (fO : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (hpair : ∀ i j k l, R i j k l = R k l i j) (i j : Fin 3) :
    2 * ((∑ a, ∑ b, R (aFG i) a (aFH i) b *
        R (aFG j) a (aFH j) b) -
      (∑ a, ∑ b, R (aFG i) a (aFH i) b *
        R (aFH j) a (aFG j) b) -
      (∑ a, ∑ b, R (aFG i) a (aFH j) b *
        R (aFH i) a (aFG j) b) +
      (∑ a, ∑ b, R (aFG i) a (aFG j) b *
        R (aFH i) a (aFH j) b)) =
      aMV (bxm R) i j := by
  have hd1 (i k l) : R i i k l = 0 := by linarith [fO i i k l]
  have hd2 (i j k) : R i j k k = 0 := by linarith [hlast i j k k]
  have szD (k l) : R 1 0 k l = -R 0 1 k l := fO _ _ _ _
  have szE (k l) : R 2 0 k l = -R 0 2 k l := fO _ _ _ _
  have szF (k l) : R 2 1 k l = -R 1 2 k l := fO _ _ _ _
  have szG (i j) : R i j 1 0 = -R i j 0 1 := hlast _ _ _ _
  have szH (i j) : R i j 2 0 = -R i j 0 2 := hlast _ _ _ _
  have szI (i j) : R i j 2 1 = -R i j 1 2 := hlast _ _ _ _
  fin_cases i <;> fin_cases j <;>
    simp [aMV, bxm, Matrix.adjugate_apply,
      Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_succ,
      aFG, aFH, hd1, hd2, szD, szE, szF, szG, szH, szI,
      hpair 0 2 0 1, hpair 1 2 0 1, hpair 1 2 0 2] <;> ring
end Poincare.Geometry.avP.Operator
end
section
set_option autoImplicit true
open scoped BigOperators Matrix
namespace Poincare.Geometry.avP.Operator
theorem nPb
    (f : Fin 3 → Fin 3 → ℝ) (bgF : ∀ i j, f i j = -f j i)
    (u v : Fin 3 → ℝ) :
    (∑ i, ∑ j, f i j * u i * v j) =
      ∑ a, f (aFG a) (aFH a) * crossProduct u v a := by
  have hdiag (i) : f i i = 0 := by linarith [bgF i i]
  simp [Fin.sum_univ_succ, aFG, aFH, hdiag, cross_apply]
  rw [bgF 1 0, bgF 0 2, bgF 2 1]
  ring
theorem nO0
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (fO : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (u v w z : Fin 3 → ℝ) :
    (∑ i, ∑ j, (∑ k, ∑ l, R i j k l * w k * z l) * u i * v j) =
      dotProduct (crossProduct u v)
        ((bxm R).mulVec (crossProduct w z)) := by
  simp_rw [nPb _ (hlast _ _) w z]
  have g7g (a) := nPb
    (fun i j => R i j (aFG a) (aFH a))
    (fun i j => fO i j _ _) u v
  calc
    (∑ i, ∑ j, (∑ a, R i j (aFG a) (aFH a) *
        crossProduct w z a) * u i * v j) =
        ∑ a, (∑ i, ∑ j, R i j (aFG a) (aFH a) * u i * v j) *
          crossProduct w z a := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      ring
    _ = dotProduct (crossProduct u v)
        ((bxm R).mulVec (crossProduct w z)) := by
      simp_rw [g7g]
      simp only [dotProduct, Matrix.mulVec, bxm,
        Fin.sum_univ_succ, Fin.sum_univ_zero]
      ring
theorem nO3
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (fO : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (u v : Fin 3 → ℝ) :
    (∑ i, ∑ j, (∑ k, ∑ l, R i j k l * u k * v l) * u i * v j) =
      dotProduct (crossProduct u v)
        ((bxm R).mulVec (crossProduct u v)) :=
  nO0 R fO hlast u v u v
private lemma emU {n : ℕ} (f : (Fin (n+1) → Fin 3) → ℝ) :
    ∑ r, f r = ∑ i, ∑ r, f (Fin.cons i r) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).sum_comp f,
    Fintype.sum_prod_type]
  rfl
theorem nOZ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (b : Fin 3 → E) (u v w z : Fin 3 → ℝ) :
    A ![∑ i, u i • b i, ∑ i, v i • b i, ∑ i, w i • b i, ∑ i, z i • b i] =
      ∑ i, ∑ j, (∑ k, ∑ l, A ![b i,b j,b k,b l] * w k * z l) * u i * v j := by
  let c : Fin 4 → Fin 3 → ℝ := ![u, v, w, z]
  have heq : ![∑ i, u i • b i, ∑ i, v i • b i, ∑ i, w i • b i, ∑ i, z i • b i] =
      (fun a : Fin 4 => ∑ i, c a i • b i) := by
    funext a
    fin_cases a <;> rfl
  rw [heq, A.map_sum]
  simp_rw [A.map_smul_univ, smul_eq_mul]
  simp only [emU, Fintype.sum_unique, Fin.prod_univ_succ, Fin.prod_univ_zero,
    c, Fin.cons_zero, Fin.cons_succ, mul_one, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring_nf
  congr 2
  funext a
  fin_cases a <;> rfl
theorem nO2 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (b : Fin 3 → E) (u v : Fin 3 → ℝ) :
    A ![∑ i, u i • b i, ∑ i, v i • b i, ∑ i, u i • b i, ∑ i, v i • b i] =
      ∑ i, ∑ j, (∑ k, ∑ l, A ![b i,b j,b k,b l] * u k * v l) * u i * v j :=
  nOZ A b u v u v
end Poincare.Geometry.avP.Operator
end
section
noncomputable section
set_option warningAsError true
open Filter
open scoped Topology ContDiff
namespace PoincareMT
variable {P E F : Type*}
  [Qa P] [Qe ℝ P]
  [Qa E] [Qe ℝ E]
  [Qa F] [Qe ℝ F]
theorem oCs {f : P → E} {H : E → F} {x : P}
    (hf : Qt ℝ 2 f x) (hH : Qt ℝ 2 H (f x)) (b : Fin 2 → P) :
    (∑ i, fderiv ℝ (fderiv ℝ (H ∘ f)) x (b i) (b i)) =
      (∑ i, fderiv ℝ (fderiv ℝ H) (f x) (fderiv ℝ f x (b i))
        (fderiv ℝ f x (b i))) +
      fderiv ℝ H (f x) (∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i)) := by
  simp_rw [q6.dj9 hH hf]
  rw [Finset.sum_add_distrib, map_sum]
theorem ueO {f : P → E} {u : P → F} {A : F → E}
    {x : P} (hu : Jd ℝ u x) (hA : Jd ℝ A (u x))
    (heq : f =ᶠ[𝓝 x] A ∘ u) {L : ℝ} (hL : ‖fderiv ℝ A (u x)‖ ≤ L) (v : P) :
    ‖fderiv ℝ f x v‖ ≤ L * ‖fderiv ℝ u x v‖ := by
  rw [heq.fderiv_eq, fderiv_comp x hA hu, ContinuousLinearMap.comp_apply]
  exact ((fderiv ℝ A (u x)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
theorem ueN {f : P → E} {H : E → F} {x : P}
    (hf : Qt ℝ 2 f x) (hH : Qt ℝ 2 H (f x)) (b : Fin 2 → P)
    {C D1 D2 L : ℝ} (hC : 0 ≤ C) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) (hL : 0 ≤ L)
    (fO : ‖fderiv ℝ H (f x)‖ ≤ D1)
    (kJ : ‖fderiv ℝ (fderiv ℝ H) (f x)‖ ≤ D2)
    (hgrowth : ‖∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i)‖ ≤
      C * ∑ i, ‖fderiv ℝ f x (b i)‖ ^ 2)
    (wL : ∀ i, ‖fderiv ℝ f x (b i)‖ ≤ L * ‖fderiv ℝ (H ∘ f) x (b i)‖) :
    ‖∑ i, fderiv ℝ (fderiv ℝ (H ∘ f)) x (b i) (b i)‖ ≤
      ((D2 + D1 * C) * L ^ 2) * ∑ i, ‖fderiv ℝ (H ∘ f) x (b i)‖ ^ 2 := by
  have afR (i : Fin 2) :
      ‖fderiv ℝ (fderiv ℝ H) (f x) (fderiv ℝ f x (b i)) (fderiv ℝ f x (b i))‖ ≤
        D2 * ‖fderiv ℝ f x (b i)‖ ^ 2 := by
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ H) (f x)‖ *
          ‖fderiv ℝ f x (b i)‖ * ‖fderiv ℝ f x (b i)‖ :=
        (fderiv ℝ (fderiv ℝ H) (f x)).le_opNorm₂ _ _
      _ ≤ D2 * ‖fderiv ℝ f x (b i)‖ * ‖fderiv ℝ f x (b i)‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right kJ (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have zQ : (∑ i, ‖fderiv ℝ f x (b i)‖ ^ 2) ≤
      L ^ 2 * ∑ i, ‖fderiv ℝ (H ∘ f) x (b i)‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mpr (wL i)
  rw [oCs hf hH b]
  calc
    _ ≤ (∑ i, ‖fderiv ℝ (fderiv ℝ H) (f x)
          (fderiv ℝ f x (b i)) (fderiv ℝ f x (b i))‖) +
        ‖fderiv ℝ H (f x) (∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    _ ≤ D2 * (∑ i, ‖fderiv ℝ f x (b i)‖ ^ 2) +
        D1 * (C * ∑ i, ‖fderiv ℝ f x (b i)‖ ^ 2) := by
      apply add_le_add
      · simpa only [Finset.mul_sum] using Finset.sum_le_sum (fun i _ => afR i)
      · exact ((fderiv ℝ H (f x)).le_opNorm _).trans
          (mul_le_mul fO hgrowth (norm_nonneg _) hD1)
    _ = (D2 + D1 * C) * ∑ i, ‖fderiv ℝ f x (b i)‖ ^ 2 := by ring
    _ ≤ (D2 + D1 * C) * (L ^ 2 * ∑ i, ‖fderiv ℝ (H ∘ f) x (b i)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left zQ (add_nonneg hD2 (mul_nonneg hD1 hC))
    _ = _ := by ring
end PoincareMT
end
end
section
open Set
namespace PoincareMT
theorem uAd
    {X : Type*} [Qc X] {q : ℝ → X} (hq : Qi q)
    {U : Set X} (hU : IsOpen U) {R eta : ℝ} (hR : 0 < R) (jh : 0 < eta)
    (c99 : ∀ t ∈ Ioo (0 : ℝ) eta, q t ∈ U) :
    ∃ b : ℝ, 0 < b ∧ b ≤ R ∧
      (∀ t ∈ Ioo (0 : ℝ) b, q t ∈ U) ∧
      q b ∈ closure U ∧ (b = R ∨ q b ∈ frontier U) := by
  let d := min (eta / 2) (R / 2)
  have hd : 0 < d := lt_min (half_pos jh) (half_pos hR)
  have h8J : d < eta := (min_le_left _ _).trans_lt (half_lt_self jh)
  have hdR : d < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hdU : q d ∈ U := c99 d ⟨hd, h8J⟩
  by_cases eNm : ∃ s ∈ Icc d R, q s ∉ U
  · obtain ⟨b, hb, bLM, aeP, hclosed⟩ :=
      k6.jwG hq.continuousOn hU hdU eNm
    have hprefix (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) b) : q t ∈ U := by
      by_cases htd : t < d
      · exact c99 t ⟨ht.1, htd.trans h8J⟩
      · exact aeP ⟨le_of_not_gt htd, ht.2⟩
    have fKm : q b ∈ closure U := hclosed ⟨hb.1.le, le_rfl⟩
    refine ⟨b, hd.trans hb.1, hb.2, hprefix, fKm, ?_⟩
    by_cases hbR : b = R
    · exact Or.inl hbR
    · right
      rw [frontier, hU.interior_eq]
      exact ⟨fKm, bLM⟩
  · refine ⟨R, hR, le_rfl, ?_, ?_, Or.inl rfl⟩
    · intro t ht
      by_cases htd : t < d
      · exact c99 t ⟨ht.1, htd.trans h8J⟩
      · by_contra htU
        exact eNm ⟨t, ⟨le_of_not_gt htd, ht.2.le⟩, htU⟩
    · apply subset_closure
      by_contra hRU
      exact eNm ⟨R, ⟨hdR.le, le_rfl⟩, hRU⟩
end PoincareMT
end
section
open Set Metric
theorem uzQ
    {E : Type*} [Qa E] [Qf ℝ E] [Qy E]
    (C : ConvexCone ℝ E) (hC : IsClosed (C : Set E)) (hzero : (0 : E) ∈ C)
    (h8I : C.Salient) :
    ∃ d : ℝ, 0 ≤ d ∧ d < 2 ∧
      ∀ r : ℝ, 0 < r → ∀ v ∈ C, ∀ w ∈ C,
        ‖v‖ ≤ r → ‖w‖ ≤ r → ‖w - v‖ ≤ r * d := by
  let S : Set E := (C : Set E) ∩ closedBall 0 1
  have hS : Qn S := (isCompact_closedBall (0 : E) 1).inter_left hC
  have hne : S.Nonempty := ⟨0, hzero, by simp⟩
  have hnorm (v : E) (hv : v ∈ S) : ‖v‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using hv.2
  obtain ⟨d, hd, hd2, hbound⟩ := oCG
    hS hS hne hne hnorm hnorm (by
      intro v hv w hw dPT _ heq
      apply h8I v hv.1 (by intro h; simp only [h, norm_zero] at dPT; norm_num at dPT)
      exact heq ▸ hw.1)
  refine ⟨d, hd, hd2, ?_⟩
  intro r hr v hv w hw hvr hwr
  have abK (z : E) (hz : z ∈ C) (hzr : ‖z‖ ≤ r) : r⁻¹ • z ∈ S := by
    refine ⟨C.smul_mem (inv_pos.mpr hr) hz, ?_⟩
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul]
    exact (div_le_iff₀ hr).mpr (by simpa only [one_mul] using hzr)
  have hh := mul_le_mul_of_nonneg_left
    (hbound _ (abK v hv hvr) _ (abK w hw hwr)) hr.le
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at hh
  exact hh
theorem uzR
    {E : Type*} [Qa E] [Qf ℝ E] [Qy E]
    (C : ConvexCone ℝ E) (hC : IsClosed (C : Set E)) (hzero : (0 : E) ∈ C)
    {w : E} (hw : ‖w‖ ≤ 1) (a7r : -w ∉ C) :
    ∃ d : ℝ, 0 ≤ d ∧ d < 2 ∧
      ∀ r : ℝ, 0 < r → ∀ v ∈ C, ‖v‖ ≤ r → ‖r • w - v‖ ≤ r * d := by
  let S : Set E := (C : Set E) ∩ closedBall 0 1
  have hS : Qn S := (isCompact_closedBall (0 : E) 1).inter_left hC
  obtain ⟨d, hd, hd2, hbound⟩ := oCG
    hS (isCompact_singleton (x := w)) ⟨0, hzero, by simp⟩ (singleton_nonempty w)
    (fun v hv => by simpa only [mem_closedBall, dist_zero_right] using hv.2)
    (fun z hz => by simpa only [mem_singleton_iff.mp hz] using hw) (by
      intro v hv z hz _ _ heq
      have hvw : v = -w := by
        rw [mem_singleton_iff.mp hz] at heq
        simpa using congrArg Neg.neg heq.symm
      exact a7r (hvw ▸ hv.1))
  refine ⟨d, hd, hd2, ?_⟩
  intro r hr v hv hvr
  have abK : r⁻¹ • v ∈ S := by
    refine ⟨C.smul_mem (inv_pos.mpr hr) hv, ?_⟩
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul]
    exact (div_le_iff₀ hr).mpr (by simpa only [one_mul] using hvr)
  have hh := mul_le_mul_of_nonneg_left (hbound _ abK w (mem_singleton w)) hr.le
  have heq : r • (w - r⁻¹ • v) = r • w - v := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  calc
    ‖r • w - v‖ = r * ‖w - r⁻¹ • v‖ := by
      rw [← heq, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    _ ≤ r * d := hh
end
section
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
theorem urq {m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u d : ℝ → Qg ℝ (Fin m)) (b0 b1 : Qg ℝ (Fin m))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) T)))
    (hv : ∀ a : Fin m, ∃ v : ℝ → ℝ,
      (v =ᵐ[volume.restrict (Icc (0 : ℝ) T)] fun s => u s a) ∧
      v 0 = b0 a ∧ v T = b1 a ∧
      ∀ s ∈ Icc (0 : ℝ) T, v s - v 0 = ∫ t in (0 : ℝ)..s, d t a) :
    ∃ W : ℝ → Qg ℝ (Fin m),
      Je W 0 T ∧
      (W =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u) ∧
      W 0 = b0 ∧ W T = b1 ∧
      ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
        W t - W s = ∫ y in s..t, d y := by
  classical
  choose v hva hv0 hvT h7T using hv
  have hi : Qp d volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hd.integrable (by norm_num))
  let W := fun s => b0 + ∫ t in (0 : ℝ)..s, d t
  have hconst : Je
      (fun _ : ℝ => b0) 0 T :=
    (contDiff_const : Qh ℝ 1 (fun _ : ℝ => b0)).contDiffOn.absolutelyContinuousOnInterval
  have hW : Je W 0 T :=
    hconst.add (uAF hi left_mem_uIcc)
  have jU (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (a : Fin m) : W s a = v a s := by
    let P := EuclideanSpace.proj (𝕜 := ℝ) a
    have his : Qp d volume 0 s :=
      hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hs))
    have hpi := P.intervalIntegral_comp_comm his
    change (∫ t in (0 : ℝ)..s, d t a) = (∫ t in (0 : ℝ)..s, d t) a at hpi
    have h := h7T a s hs
    rw [hv0 a, hpi] at h
    change b0 a + (∫ t in (0 : ℝ)..s, d t) a = v a s
    linarith
  refine ⟨W, hW, ?_, by simp [W], ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hva, ae_restrict_mem measurableSet_Icc] with s hs hsI
    exact PiLp.ext (fun a => (jU s hsI a).trans (hs a))
  · exact PiLp.ext (fun a => (jU T ⟨hT, le_rfl⟩ a).trans (hvT a))
  · intro s hs t ht
    have his := hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hs))
    have hit := hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht))
    dsimp only [W]
    rw [add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left hit his]
end PoincareMT
end
end
section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
theorem ovd
    {X E : Type*} [Qd X] [Qa E] [Qe ℝ E]
    [Qk E] {mu : Measure X} {q : X → ℝ} {a b : ℝ}
    (hq : Measurable q) (hI : ∀ᵐ x ∂mu, q x ∈ Ioo a b)
    {F : X → E} (hF : Integrable F mu) {f : ℝ → ℝ}
    (hf : Qh ℝ ∞ f) (ha : f a = 0) (hb : f b = 0) :
    Tendsto (fun j => ∫ x, daa a b f j (q x) • F x ∂mu) atTop
      (𝓝 (∫ x, f (q x) • F x ∂mu)) ∧
    Tendsto (fun j => ∫ x, deriv (daa a b f j) (q x) • F x ∂mu) atTop
      (𝓝 (∫ x, deriv f (q x) • F x ∂mu)) := by
  obtain ⟨C, -, hC⟩ := uzU hf ha hb
  constructor
  · apply tendsto_integral_of_dominated_convergence (fun x => C * ‖F x‖)
    · intro j
      exact (((k7G hf j).continuous.measurable.comp hq
        ).aestronglyMeasurable).smul hF.aestronglyMeasurable
    · exact hF.norm.const_mul C
    · intro j
      filter_upwards [hI] with x hx
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC j (q x) (Ioo_subset_Icc_self hx)).1 (norm_nonneg _)
    · filter_upwards [hI] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [oCM hf hx] with j hj
      rw [hj.1]
  · apply tendsto_integral_of_dominated_convergence (fun x => C * ‖F x‖)
    · intro j
      have hc := (k7G (a := a) (b := b) hf j).continuous_deriv (by simp)
      exact (hc.measurable.comp hq).aestronglyMeasurable.smul hF.aestronglyMeasurable
    · exact hF.norm.const_mul C
    · intro j
      filter_upwards [hI] with x hx
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC j (q x) (Ioo_subset_Icc_self hx)).2 (norm_nonneg _)
    · filter_upwards [hI] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [oCM hf hx] with j hj
      rw [hj.2]
end PoincareMT
end
end
section
noncomputable section
set_option warningAsError true
open Set
namespace PoincareMT
private theorem lbw
    {X : Type*} [Qc X] {K : Set X} {f : ℝ → X} {S : Set ℝ}
    (hc : Qb f S) (hS : IsPreconnected S)
    (kO : ∀ t ∈ S, f t ∉ frontier K) {a : ℝ} (ha : a ∈ S) (hfa : f a ∈ K) :
    MapsTo f S K := by
  have cW : Disjoint (f '' S) (frontier K) := by
    rw [disjoint_left]
    rintro z ⟨t, ht, rfl⟩ hz
    exact kO t ht hz
  have hstart : f a ∈ interior K := by
    by_contra h
    exact kO a ha ⟨subset_closure hfa, h⟩
  intro t ht
  exact interior_subset (Poincare.Topology.beV
    (hS.image f hc) cW ⟨f a, ⟨a, ha, rfl⟩, hstart⟩ ⟨t, ht, rfl⟩)
theorem uAe
    {X : Type*} [Qc X] {K : Set X} (hK : IsClosed K)
    {f : ℝ → X} (hc : Qb f (Icc 0 1)) (h0 : f 0 ∈ K) (h1 : f 1 ∈ K) :
    MapsTo f (Icc 0 1) K ∨
      ∃ a b : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ a ≤ b ∧
        f a ∈ frontier K ∧ f b ∈ frontier K ∧
        MapsTo f (Icc 0 a) K ∧ MapsTo f (Icc b 1) K := by
  let S := Icc (0 : ℝ) 1 ∩ f ⁻¹' frontier K
  by_cases hS : S.Nonempty
  · have hcompact : Qn S := isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_frontier) inter_subset_left
    obtain ⟨a, ha, asM⟩ := hcompact.exists_isLeast hS
    obtain ⟨b, hb, dmL⟩ := hcompact.exists_isGreatest hS
    refine Or.inr ⟨a, b, ha.1, hb.1, asM hb, ha.2, hb.2, ?_, ?_⟩
    · intro t ht
      rcases ht.2.eq_or_lt with rfl | hta
      · exact hK.frontier_subset ha.2
      · have hsub : Ico (0 : ℝ) a ⊆ Icc 0 1 :=
          fun s hs => ⟨hs.1, hs.2.le.trans ha.1.2⟩
        apply lbw (hc.mono hsub) isPreconnected_Ico
          (a := 0) (fun s hs hf => ?_) ⟨le_rfl, lt_of_le_of_lt ht.1 hta⟩ h0 ⟨ht.1, hta⟩
        exact (not_le_of_gt hs.2) (asM ⟨hsub hs, hf⟩)
    · intro t ht
      rcases ht.1.eq_or_lt with rfl | hbt
      · exact hK.frontier_subset hb.2
      · have hsub : Ioc b (1 : ℝ) ⊆ Icc 0 1 :=
          fun s hs => ⟨hb.1.1.trans hs.1.le, hs.2⟩
        apply lbw (hc.mono hsub) isPreconnected_Ioc
          (a := 1) (fun s hs hf => ?_) ⟨lt_of_lt_of_le hbt ht.2, le_rfl⟩ h1 ⟨hbt, ht.2⟩
        exact (not_le_of_gt hs.1) (dmL ⟨hsub hs, hf⟩)
  · left
    apply lbw hc isPreconnected_Icc (a := 0) _ (by simp) h0
    intro t ht hf
    exact hS ⟨t, ht, hf⟩
end PoincareMT
end
end
section
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology ContDiff NNReal
namespace PoincareMT
variable {A E : Type*} [Qa A] [Qe ℝ A]
  [Qa E] [Qf ℝ E]
theorem uAj
    {k : WithTop ℕ∞} (hk : k ≠ 0) {phi : A → ℝ} {f : ℝ → E}
    {S : Set A} {x : A} (hx : x ∈ S)
    (jw : ContinuousWithinAt phi S x) (hf : Qt ℝ k f (phi x))
    (hder : deriv f (phi x) ≠ 0) (hcomp : ContDiffWithinAt ℝ k (f ∘ phi) S x) :
    ContDiffWithinAt ℝ k phi S x := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ (deriv f (phi x))
  let g : ℝ → ℝ := fun y => ell (f y)
  have hg : Qt ℝ k g (phi x) := ell.contDiff.contDiffAt.comp (phi x) hf
  have hd : Qq g (ell (deriv f (phi x))) (phi x) :=
    ell.hasFDerivAt.comp_hasDerivAt (phi x) ((hf.differentiableAt hk).hasDerivAt)
  have hne : ell (deriv f (phi x)) ≠ 0 := inner_self_ne_zero.mpr hder
  have hge := hd.hasFDerivAt_equiv hne
  have hscalar : ContDiffWithinAt ℝ k (fun z => g (phi z)) S x :=
    ell.contDiff.contDiffAt.comp_contDiffWithinAt x hcomp
  have hleft : ∀ᶠ y in 𝓝 (phi x), hg.localInverse hge hk (g y) = y :=
    (hg.hasStrictFDerivAt' hge hk).eventually_left_inverse
  have heq : (fun z => hg.localInverse hge hk (g (phi z))) =ᶠ[𝓝[S] x] phi :=
    jw.eventually hleft
  have l7 := (hg.to_localInverse hge hk).comp_contDiffWithinAt x hscalar
  exact l7.congr_of_eventuallyEq_of_mem heq.symm hx
theorem ueu
    {phi : ℝ → ℝ} {f : ℝ → E} {a b : ℝ}
    (jw : Qb phi (Icc a b)) (hf : Qh ℝ 1 f)
    (hder : ∀ t, deriv f t ≠ 0) (hcomp : Qj ℝ 1 (f ∘ phi) (Icc a b)) :
    ∃ K : ℝ≥0, Qs K phi (Icc a b) := by
  have hC1 : Qj ℝ 1 phi (Icc a b) := fun x hx =>
    uAj one_ne_zero hx (jw x hx)
      hf.contDiffAt (hder (phi x)) (hcomp x hx)
  exact hC1.exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
end PoincareMT
end
end
section
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
variable {d : ℕ} {E : Type*} [Qa E] [Qe ℝ E]
local notation "X" => EuclideanSpace ℝ (Fin d)
theorem uo4
    {O K : Set X} (hO : IsOpen O) (hK : IsClosed K)
    {u : X → E} (hs : Qj ℝ 1 u O)
    (hu : MemLp u 2 (volume.restrict O))
    (hD : ∀ i : Fin d, MemLp (fun x => fderiv ℝ u x (EuclideanSpace.single i 1))
      2 (volume.restrict O))
    {h : ℕ → X} {a : X} (hh : Tendsto h atTop (𝓝 a))
    (hbase : ∀ᵐ x ∂volume.restrict K, x + a ∈ O)
    (hshift : ∀ j, MapsTo (fun x => x + h j) K O) :
    ∃ f : ℕ → X → E, (∀ j, Qh ℝ 1 (f j)) ∧
      (∀ j x, x ∈ K → f j =ᶠ[𝓝 x] fun y => u (y + h j)) ∧
      Tendsto (fun j => eLpNorm (fun x => f j x - u (x + a))
        2 (volume.restrict K)) atTop (𝓝 0) ∧
      ∀ i : Fin d, Tendsto (fun j => eLpNorm (fun x =>
        fderiv ℝ (f j) x (EuclideanSpace.single i 1) -
          fderiv ℝ u (x + a) (EuclideanSpace.single i 1))
            2 (volume.restrict K)) atTop (𝓝 0) := by
  have hex (j : ℕ) : ∃ f : X → E, Qh ℝ 1 f ∧
      ∀ x ∈ K, f =ᶠ[𝓝 x] fun y => u (y + h j) := by
    apply lbo hK
      (hO.preimage (continuous_id.add continuous_const)) (hshift j)
    exact hs.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hx => hx)
  choose f hf hmatch using hex
  refine ⟨f, hf, hmatch, ?_, ?_⟩
  · have hlim := oCQ hO.measurableSet hK.measurableSet
      hu hh hbase hshift
    apply hlim.congr
    intro j
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [(hmatch j x hx).self_of_nhds]
  · intro i
    have hlim := oCQ hO.measurableSet hK.measurableSet
      (hD i) hh hbase hshift
    apply hlim.congr
    intro j
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [(hmatch j x hx).fderiv_eq, fderiv_comp_add_right]
end PoincareMT
end
end
section
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
namespace PoincareMT
theorem uuI {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 (2 * Real.pi)))
    (hc : ∀ j : ℤ, (∫ x in Icc 0 (2 * Real.pi), Real.cos (j * x) * f x) = 0)
    (hs : ∀ j : ℤ, (∫ x in Icc 0 (2 * Real.pi), Real.sin (j * x) * f x) = 0) :
    f =ᵐ[volume.restrict (Icc 0 (2 * Real.pi))] (fun _ => 0) := by
  have hi : IntegrableOn (fun x => (f x : ℂ)) (Icc 0 (2 * Real.pi)) :=
    Complex.ofRealCLM.integrable_comp hf
  have hchar (j : ℤ) (x : ℝ) :
      fourier j (x : AddCircle (2 * Real.pi)) =
        (Real.cos (j * x) : ℂ) + (Real.sin (j * x) : ℂ) * Complex.I := by
    rw [fourier_coe_apply]
    have he : (2 * (Real.pi : ℂ) * Complex.I * j * x / (2 * Real.pi)) =
        ((j * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, he, Complex.exp_ofReal_mul_I]
  have hzero := uAx (by positivity : (0 : ℝ) < 2 * Real.pi) hi (by
    intro j
    have hci : IntegrableOn (fun x => Real.cos (j * x) * f x) (Icc 0 (2 * Real.pi)) :=
      hf.bdd_mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (j * x))
    have hsi : IntegrableOn (fun x => Real.sin (j * x) * f x) (Icc 0 (2 * Real.pi)) :=
      hf.bdd_mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (j * x))
    have uAy : IntegrableOn (fun x => ((Real.cos (j * x) * f x : ℝ) : ℂ))
        (Icc 0 (2 * Real.pi)) := Complex.ofRealCLM.integrable_comp hci
    have uAz : IntegrableOn (fun x => ((Real.sin (j * x) * f x : ℝ) : ℂ))
        (Icc 0 (2 * Real.pi)) := Complex.ofRealCLM.integrable_comp hsi
    calc
      _ = ∫ x in Icc 0 (2 * Real.pi),
          ((Real.cos (j * x) * f x : ℝ) : ℂ) +
            ((Real.sin (j * x) * f x : ℝ) : ℂ) * Complex.I := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change fourier j (x : AddCircle (2 * Real.pi)) * (f x : ℂ) = _
          rw [hchar]
          push_cast
          ring
      _ = 0 := by
        rw [integral_add uAy (uAz.mul_const Complex.I),
          integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, hc, hs]
        simp)
  filter_upwards [hzero] with x hx
  exact Complex.ofReal_eq_zero.mp hx
end PoincareMT
end
end
section
open Set Metric Filter
open scoped Topology
namespace PoincareMT
theorem uAO
    {E X : Type*} [Qa E] [Qe ℝ E] [Qy E]
    [Qc X] [T2Space X]
    {e : E → X} {R B : ℝ} (he : Qb e (closedBall 0 R))
    {P : Set X} (hP : IsClosed P) {theta : E} (lX : ‖theta‖ = 1) (hBR : B ≤ R)
    (hlocal : ∀ s ∈ Icc 0 B, ∃ W ∈ 𝓝 (s • theta), InjOn e W)
    (hex : ∃ s ∈ Icc 0 B, ∃ v : E,
      (‖v‖ ≤ R ∧ ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ P) ∧
        e v = e (s • theta) ∧ v ≠ s • theta) :
    ∃ s ∈ Icc 0 B, ∃ v : E,
      (‖v‖ ≤ R ∧ ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ P) ∧
        e v = e (s • theta) ∧ v ≠ s • theta ∧
      ∀ u ∈ Icc 0 B, ∀ w : E,
        (‖w‖ ≤ R ∧ ∀ t ∈ Icc (0 : ℝ) 1, e (t • w) ∈ P) →
          e w = e (u • theta) → w ≠ u • theta → s ≤ u := by
  let C : Set E := {v | ‖v‖ ≤ R ∧ ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ P}
  have hC : Qn C := oCU he hP
  have heC : Qb e C := he.mono (fun v hv => by
    simpa only [mem_closedBall, dist_zero_right] using hv.1)
  have hc : Qb (fun s : ℝ => e (s • theta)) (Icc 0 B) := by
    apply he.comp (continuous_id.smul continuous_const).continuousOn
    intro s hs
    change s • theta ∈ closedBall 0 R
    simpa only [mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hs.1, lX, mul_one] using hs.2.trans hBR
  have hcompact := uAI isCompact_Icc hC heC hc
    (continuous_id.smul continuous_const).continuousOn (fun _ _ => rfl) hlocal
  have hnonempty : {p : ℝ × E | p.1 ∈ Icc 0 B ∧ p.2 ∈ C ∧
      e p.2 = e (p.1 • theta) ∧ p.2 ≠ p.1 • theta}.Nonempty := by
    obtain ⟨s, hs, v, hv, heq, hne⟩ := hex
    exact ⟨(s, v), hs, hv, heq, hne⟩
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hnonempty continuous_fst.continuousOn
  refine ⟨p.1, hp.1, p.2, hp.2.1, hp.2.2.1, hp.2.2.2, ?_⟩
  intro u hu w hw heq hne
  exact hmin (show (u, w) ∈ {p : ℝ × E | p.1 ∈ Icc 0 B ∧ p.2 ∈ C ∧
    e p.2 = e (p.1 • theta) ∧ p.2 ≠ p.1 • theta} from ⟨hu, hw, heq, hne⟩)
theorem uAP
    {E X : Type*} [Qa E] [Qe ℝ E]
    (e : E → X) {R B s : ℝ} {P : Set X} {theta v : E}
    (hs : s ∈ Icc 0 B) (hv : ‖v‖ ≤ R)
    (abP : ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ P)
    (he : e v = e (s • theta)) (hne : v ≠ s • theta)
    (hi : InjOn (fun t : ℝ => e (t • v)) (Icc (0 : ℝ) 1))
    (hj : InjOn (fun t : ℝ => e (t • theta)) (Icc (0 : ℝ) B))
    (hmin : ∀ u ∈ Icc 0 B, ∀ w : E,
      (‖w‖ ≤ R ∧ ∀ t ∈ Icc (0 : ℝ) 1, e (t • w) ∈ P) →
        e w = e (u • theta) → w ≠ u • theta → s ≤ u) :
    0 < s ∧ v ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc 0 s,
      e (t • v) = e (u • theta) → (t = 0 ∧ u = 0) ∨ (t = 1 ∧ u = s) := by
  have agR : 0 < s := by
    by_contra hn
    have hz : s = 0 := le_antisymm (le_of_not_gt hn) hs.1
    have h01 := hi ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
      (by simpa only [hz, zero_smul, one_smul] using he)
    exact one_ne_zero h01
  have aZy : v ≠ 0 := by
    intro hz
    have h0s := hj (show (0 : ℝ) ∈ Icc 0 B from ⟨le_rfl, hs.1.trans hs.2⟩) hs
      (by simpa only [hz, zero_smul] using he)
    exact agR.ne' h0s.symm
  refine ⟨agR, aZy, ?_⟩
  intro t ht u hu nZ
  have huB : u ∈ Icc 0 B := ⟨hu.1, hu.2.trans hs.2⟩
  rcases hu.1.eq_or_lt with hu0 | hupos
  · have eG1 : u = 0 := hu0.symm
    have ht0 := hi ht ⟨le_rfl, zero_le_one⟩
      (by simpa only [eG1, zero_smul] using nZ)
    exact Or.inl ⟨ht0, eG1⟩
  have htpos : 0 < t := by
    by_contra hn
    have ht0 : t = 0 := le_antisymm (le_of_not_gt hn) ht.1
    have h0u := hj (show (0 : ℝ) ∈ Icc 0 B from ⟨le_rfl, hs.1.trans hs.2⟩) huB
      (by simpa only [ht0, zero_smul] using nZ)
    exact hupos.ne' h0u.symm
  have hprefix : ‖t • v‖ ≤ R ∧
      ∀ a ∈ Icc (0 : ℝ) 1, e (a • t • v) ∈ P := by
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans (by simpa using hv)
    · intro a ha
      rw [smul_smul]
      exact abP (a * t) ⟨mul_nonneg ha.1 ht.1, mul_le_one₀ ha.2 ht.1 ht.2⟩
  have hsu := hmin u huB (t • v) hprefix nZ
    (uAu e hs htpos hupos hi hj he hne)
  have hus : u = s := le_antisymm hu.2 hsu
  have ht1 := hi ht ⟨zero_le_one, le_rfl⟩ (by
    simpa only [one_smul] using nZ.trans (by simpa only [hus] using he.symm))
  exact Or.inr ⟨ht1, hus⟩
end PoincareMT
end
section
set_option warningAsError true
noncomputable section
open Set
namespace PoincareMT
theorem uqi
    {P D a b : ℝ} (hP : 0 < P) (ha : 0 < a) (hab : a < b) (hb : b < P)
    (H : ℝ ≃o ℝ) (hH : ∀ x, H (x + P) = H x + D)
    (sigma : ℝ → ℝ) (hc : Qi sigma) (hm : Monotone sigma)
    (hp : ∀ x, sigma (x + P) = sigma x + P) :
    ∃ tau : ℝ → ℝ, Qi tau ∧ Monotone tau ∧
      (∀ x, tau (x + P) = tau x + P) ∧ tau 0 = sigma 0 ∧
      (∀ x ∈ Icc a b, H (tau x) =
        AffineMap.lineMap (H (sigma a)) (H (sigma b)) ((x - a) / (b - a))) ∧
      EqOn tau sigma (Icc 0 P \ Icc a b) := by
  classical
  let f := H ∘ sigma
  let g := fun x => AffineMap.lineMap (f a) (f b) ((x - a) / (b - a))
  have hfc : Qi f := H.continuous.comp hc
  have hfm : Monotone f := H.monotone.comp hm
  have hgc : Qi g := by
    dsimp only [g, AffineMap.lineMap_apply_module]
    fun_prop
  have hgm : Monotone g := (AffineMap.lineMap_mono (hfm hab.le)).comp
    (fun _ _ hxy => div_le_div_of_nonneg_right (sub_le_sub_right hxy a) (sub_pos.mpr hab).le)
  have hga : g a = f a := by simp [g]
  have hgb : g b = f b := by simp [g, (sub_pos.mpr hab).ne']
  let v := (Icc a b).piecewise g f
  obtain ⟨hvc, hvm⟩ := uAb hab.le hfc hgc hfm hgm hga hgb
  have h0 : v 0 = f 0 := piecewise_eq_of_notMem _ _ _ (by
    intro h
    exact (not_le_of_gt ha) h.1)
  have dkb : v P = f P := piecewise_eq_of_notMem _ _ _ (by
    intro h
    exact (not_le_of_gt hb) h.2)
  have lbv : v P = v 0 + D := by
    rw [h0, dkb]
    dsimp only [f, Function.comp_def]
    have hs := hp 0
    simp only [zero_add] at hs
    rw [hs, hH]
  obtain ⟨F, hFc, hFm, hFp, hFeq⟩ := uAc hP v
    hvc.continuousOn (hvm.monotoneOn _) lbv
  let tau := H.symm ∘ F
  have hHt (x : ℝ) : H (tau x) = F x := H.apply_symm_apply _
  have htp (x : ℝ) : tau (x + P) = tau x + P := by
    apply H.injective
    rw [hHt, hH, hHt, hFp]
  have ht0 : tau 0 = sigma 0 := by
    apply H.injective
    rw [hHt, hFeq ⟨le_rfl, hP.le⟩, h0]
    rfl
  refine ⟨tau, H.symm.continuous.comp hFc, H.symm.monotone.comp hFm, htp, ht0, ?_, ?_⟩
  · intro x hx
    rw [hHt, hFeq ⟨ha.le.trans hx.1, hx.2.trans hb.le⟩]
    exact piecewise_eq_of_mem _ _ _ hx
  · intro x hx
    apply H.injective
    rw [hHt, hFeq hx.1]
    exact piecewise_eq_of_notMem _ _ _ hx.2
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace PoincareMT
theorem uAk
    {E X : Type*} [Qa E] [Qe ℝ E]
    [Qc X] [T2Space X] (F : Jg E X)
    {v theta : E} {R s : ℝ} (hs : 0 < s) (hR : ‖v‖ ≤ R)
    (ahG : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ F.source)
    {beta : ℝ → X} (hb : Qb beta (Icc 0 s)) (hi : InjOn beta (Icc 0 s))
    (hbase : beta 0 = F 0) (j6 : beta s = F v)
    {U : Set X}
    (cW : frontier U = (fun t : ℝ => F (t • v)) '' Icc 0 1 ∪ beta '' Icc 0 s)
    {phi : E → ℝ × ℝ} {J : E →L[ℝ] ℝ × ℝ}
    (jw : Qu phi J 0) (hzero : phi 0 = 0)
    (aij : ∀ᶠ z in 𝓝 (0 : E),
      0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2 → F z ∈ closure U)
    (hv1 : 0 < (J v).1) (hv2 : (J v).2 = 0)
    (ht1 : (J theta).1 = 0) (ht2 : 0 < (J theta).2)
    (alQ : ∀ᶠ a in 𝓝[>] (1 : ℝ), F (a • v) ∉ closure U)
    (tO : ∀ᶠ b in 𝓝[<] s, ‖F.symm (beta b)‖ < ‖v‖) :
    ∃ b ∈ Ioo 0 s, ∃ z ∈ F.source,
      ‖z‖ ≤ R ∧ (∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ F.source ∧ F (t • z) ∈ closure U) ∧
        F z = beta b ∧ z ≠ b • theta := by
  have aZy : v ≠ 0 := by
    intro hv
    simp only [hv, map_zero, Prod.fst_zero, lt_self_iff_false] at hv1
  have hvs : v ∈ F.source := by simpa only [one_smul] using ahG 1 ⟨zero_le_one, le_rfl⟩
  have hlocal := uAh F hvs hs.le hb hi j6.symm tO
  obtain ⟨O, hO, hOS, uAl, hnorm⟩ :=
    uAi F.open_source aZy hR ahG hlocal
  obtain ⟨A0, hA0, C, hC, ajU⟩ := uAm hO uAl
  have hvC : v ∈ C := mem_of_mem_nhds hC
  have cQ : ∀ᶠ a in 𝓝[>] (1 : ℝ), a ∈ Ioo 1 A0 := Ioo_mem_nhdsGT hA0
  obtain ⟨A, hAI, uAn⟩ := (cQ.and alQ).exists
  have hA : 0 < A := zero_lt_one.trans hAI.1
  have oCR : A • v ∈ F.source := hOS (ajU v hvC A ⟨hA.le, hAI.2.le⟩)
  have hcont : ContinuousAt (fun w : E => F (A • w)) v :=
    ((F.continuousOn (A • v) oCR).continuousAt (F.open_source.mem_nhds oCR)).comp
      (continuous_const.smul continuous_id).continuousAt
  have hC' : ∀ᶠ w in 𝓝 v, w ∈ C := hC
  have iJ : ∀ᶠ w in 𝓝 v, w ∈ C ∧ F (A • w) ∉ closure U :=
    hC'.and (hcont.eventually (isClosed_closure.isOpen_compl.mem_nhds uAn))
  have cYs : Tendsto (fun eps : ℝ => v + eps • theta) (𝓝 0) (𝓝 v) := by
    have hc : Continuous (fun eps : ℝ => v + eps • theta) := by fun_prop
    simpa only [zero_smul, add_zero] using hc.tendsto (0 : ℝ)
  have bpW : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      v + eps • theta ∈ C ∧ F (A • (v + eps • theta)) ∉ closure U :=
    (cYs.eventually iJ).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ eps in 𝓝[>] (0 : ℝ), 0 < eps := self_mem_nhdsWithin
  obtain ⟨eps, oQ, hwC, b5C⟩ := (hpos.and bpW).exists
  have aYS : 0 < eps := oQ
  let w := v + eps • theta
  have hw1 : (J w).1 = (J v).1 := by simp [w, ht1]
  have hw2 : (J w).2 = eps * (J theta).2 := by simp [w, hv2]
  have ar3 : 0 < (J w).1 ∧ 0 < (J w).2 := by
    rw [hw1, hw2]
    exact ⟨hv1, mul_pos aYS ht2⟩
  have hwO (t : ℝ) (ht : t ∈ Icc 0 A) : t • w ∈ O :=
    ajU w hwC t ⟨ht.1, ht.2.trans hAI.2.le⟩
  have abf : Qb (fun t : ℝ => F (t • w)) (Icc 0 A) :=
    F.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
      (fun t ht => hOS (hwO t ht))
  have hstart : F ((0 : ℝ) • w) ∈ closure U := by
    apply frontier_subset_closure
    rw [cW]
    exact Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  obtain ⟨a, ha, uAo, abP⟩ := uzS hA abf isClosed_closure
    hstart (uAp jw hzero aij ar3) b5C
  have has : a • w ∈ F.source := hOS (hwO a ⟨ha.1.le, ha.2.le⟩)
  have kO (t : ℝ) (ht : t ∈ Icc 0 1) : F (a • w) ≠ F (t • v) := by
    intro heq
    have uAq := F.injOn has (ahG t ht) heq
    have jU := congrArg (fun z : E => (J z).2) uAq
    have hpos : 0 < a * (J w).2 := mul_pos ha.1 ar3.2
    simp only [map_smul, Prod.smul_snd, smul_eq_mul, hv2, mul_zero] at jU
    exact hpos.ne' jU
  have kS : F (a • w) ∈ frontier U := frontier_closure_subset uAo
  rw [cW] at kS
  rcases kS with ⟨t, ht, heq⟩ | ⟨b, hbI, heq⟩
  · exact False.elim (kO t ht heq.symm)
  have hb0 : 0 < b := lt_of_le_of_ne hbI.1 (by
    intro heq0
    have h := heq0 ▸ heq
    rw [hbase] at h
    exact kO 0 ⟨le_rfl, zero_le_one⟩ (by simpa only [zero_smul] using h.symm))
  have hbs : b < s := lt_of_le_of_ne hbI.2 (by
    intro heqs
    have h := heqs ▸ heq
    rw [j6] at h
    exact kO 1 ⟨zero_le_one, le_rfl⟩ (by simpa only [one_smul] using h.symm))
  refine ⟨b, ⟨hb0, hbs⟩, a • w, has,
    hnorm (a • w) (hwO a ⟨ha.1.le, ha.2.le⟩) b hbI heq.symm, ?_, heq.symm, ?_⟩
  · intro t ht
    have hta : t * a ∈ Icc 0 a :=
      ⟨mul_nonneg ht.1 ha.1.le, by nlinarith only [ht.2, ha.1]⟩
    rw [smul_smul]
    exact ⟨hOS (hwO (t * a) ⟨hta.1, hta.2.trans ha.2.le⟩), abP hta⟩
  · intro heqv
    have jU := congrArg (fun z : E => (J z).1) heqv
    have hpos : 0 < a * (J w).1 := mul_pos ha.1 ar3.1
    simp only [map_smul, Prod.smul_fst, smul_eq_mul, ht1, mul_zero] at jU
    exact hpos.ne' jU
end PoincareMT
end
section
noncomputable section
open Set
namespace PoincareMT
theorem uoC
    {E : ℝ → ℝ} {R q K beta : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hK : 0 ≤ K) (aam : 0 < beta) (ae06 : beta ≤ -Real.log q)
    (hmono : MonotoneOn E (Ioc (0 : ℝ) R))
    (hpos : ∀ r ∈ Ioc (0 : ℝ) R, 0 ≤ E r)
    (hbase : E R ≤ K * (4 * R) ^ beta)
    (hstep : ∀ r ∈ Ioc (0 : ℝ) R, E (r * Real.exp (-1)) ≤ q * E r)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) R) :
    E r ≤ (K * (4 : ℝ) ^ beta / Real.exp (-beta)) * r ^ beta := by
  let q' := Real.exp (-beta)
  have hq' : 0 < q' := Real.exp_pos _
  have uoD : q' < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos aam)
  have hqq' : q ≤ q' := by
    rw [← Real.exp_log hq]
    apply Real.exp_le_exp.mpr
    linarith
  have eM7 (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) R) : E (s * Real.exp (-1)) ≤ q' * E s :=
    (hstep s hs).trans (mul_le_mul_of_nonneg_right hqq' (hpos s hs))
  have hpow := oyk hR hq' uoD
    (mul_nonneg hK (Real.rpow_nonneg (by positivity) _)) hmono hbase eM7 hr
  have hexp : -Real.log q' = beta := by simp [q']
  rw [hexp] at hpow
  refine hpow.trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hR.le]
  have uoE : R ^ beta ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  change K * ((4 : ℝ) ^ beta * R ^ beta) / (q' * R ^ beta) * r ^ beta = _
  field_simp
  simp [q']
  ring
end PoincareMT
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
open Poincare.Analysis.Sobolev.bgM
theorem fKc
    {H : Type*} [Qa H] [Qf ℝ H]
    [Qk H] [TopologicalSpace.SeparableSpace H]
    (u : ℕ → H) {R : ℝ} (hR : ∀ j, ‖u j‖ ≤ R) :
    ∃ (v : H) (k : ℕ → ℕ), StrictMono k ∧ aLL (fun j => u (k j)) v := by
  let a (j : ℕ) : WeakDual ℝ H := StrongDual.toWeakDual ((InnerProductSpace.toDual ℝ H) (u j))
  have ha (j : ℕ) : a j ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R := by
    change dist ((InnerProductSpace.toDual ℝ H) (u j)) 0 ≤ R
    simpa only [dist_zero_right, LinearIsometryEquiv.norm_map] using hR j
  obtain ⟨L, -, k, hk, hlim⟩ := (WeakDual.isSeqCompact_closedBall ℝ H 0 R) ha
  let v : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual L)
  refine ⟨v, k, hk, ?_⟩
  intro A
  let z := (InnerProductSpace.toDual ℝ H).symm A
  have hz := tendsto_iff_forall_eval_tendsto_topDualPairing.mp hlim z
  change Tendsto (fun j => ((InnerProductSpace.toDual ℝ H) (u (k j))) z)
    atTop (𝓝 ((WeakDual.toStrongDual L) z)) at hz
  have heq (x : H) : (InnerProductSpace.toDual ℝ H) x z = A x := by
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hv : (WeakDual.toStrongDual L) z = A v := by
    rw [← (InnerProductSpace.toDual ℝ H).apply_symm_apply (WeakDual.toStrongDual L)]
    exact heq v
  simpa only [heq, hv] using hz
end PoincareMT
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
variable {X E : Type*} [Qd X] {mu : Measure X}
  [Qa E] [Qf ℝ E] [Qk E]
omit [Qk E] in
private theorem ufC {f : X → E} (hf : MemLp f 2 mu) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂mu := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [hx, real_inner_self_eq_norm_sq]
theorem ufA
    (B : ℕ → X → E →L[ℝ] E →L[ℝ] ℝ) (B0 : X → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ j, AEStronglyMeasurable (B j) mu) (hB0 : AEStronglyMeasurable B0 mu)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ j, ∀ᵐ x ∂mu, ‖B j x‖ ≤ K)
    (hlim : ∀ᵐ x ∂mu, Tendsto (fun j => B j x) atTop (𝓝 (B0 x)))
    (v : Lp E 2 mu) :
    let w := fun j x => (InnerProductSpace.toDual ℝ E).symm (B j x (v x))
    let w0 := fun x => (InnerProductSpace.toDual ℝ E).symm (B0 x (v x))
    ∃ (hw : ∀ j, MemLp (w j) 2 mu) (hw0 : MemLp w0 2 mu),
      Tendsto (fun j => (hw j).toLp (w j)) atTop (𝓝 (hw0.toLp w0)) := by
  let R := (InnerProductSpace.toDual ℝ E).symm
  let w := fun j x => R (B j x (v x))
  let w0 := fun x => R (B0 x (v x))
  have aYE : ∀ᵐ x ∂mu, ‖B0 x‖ ≤ K := by
    filter_upwards [hlim, ae_all_iff.mpr hbound] with x hx hb
    have hn : Tendsto (fun j => ‖B j x‖) atTop (𝓝 ‖B0 x‖) := by
      simpa only [Function.comp_def] using (continuous_norm.tendsto (B0 x)).comp hx
    exact le_of_tendsto hn (Eventually.of_forall hb)
  have bdo : Qi (fun q : (E →L[ℝ] E →L[ℝ] ℝ) × E => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hwm (j : ℕ) : AEStronglyMeasurable (w j) mu :=
    R.continuous.comp_aestronglyMeasurable
      (bdo.comp_aestronglyMeasurable ((hB j).prodMk (Lp.aestronglyMeasurable v)))
  have ouX : AEStronglyMeasurable w0 mu :=
    R.continuous.comp_aestronglyMeasurable
      (bdo.comp_aestronglyMeasurable (hB0.prodMk (Lp.aestronglyMeasurable v)))
  have hwb (j : ℕ) : ∀ᵐ x ∂mu, ‖w j x‖ ≤ K * ‖v x‖ := by
    filter_upwards [hbound j] with x hx
    exact (R.norm_map _).le.trans ((B j x).le_opNorm (v x) |>.trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  have ouY : ∀ᵐ x ∂mu, ‖w0 x‖ ≤ K * ‖v x‖ := by
    filter_upwards [aYE] with x hx
    exact (R.norm_map _).le.trans ((B0 x).le_opNorm (v x) |>.trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  have hw (j : ℕ) : MemLp (w j) 2 mu := (Lp.memLp v).of_le_mul (hwm j) (hwb j)
  have hw0 : MemLp w0 2 mu := (Lp.memLp v).of_le_mul ouX ouY
  have hint : Integrable (fun x => 4 * K ^ 2 * ‖v x‖ ^ 2) mu :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
      |>.const_mul _
  have hdom (j : ℕ) : ∀ᵐ x ∂mu,
      ‖‖w j x - w0 x‖ ^ 2‖ ≤ 4 * K ^ 2 * ‖v x‖ ^ 2 := by
    filter_upwards [hwb j, ouY] with x hx hx0
    have hn : ‖w j x - w0 x‖ ≤ 2 * K * ‖v x‖ :=
      (norm_sub_le _ _).trans (by linarith)
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * K * ‖v x‖)).mpr hn
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hpoint : ∀ᵐ x ∂mu, Tendsto (fun j => ‖w j x - w0 x‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hlim] with x hx
    have hh : Tendsto (fun j => w j x) atTop (𝓝 (w0 x)) :=
      R.continuous.tendsto _ |>.comp
        ((bdo.tendsto (B0 x, v x)).comp (hx.prodMk_nhds tendsto_const_nhds))
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      ((hh.sub_const                               (w0 x)).norm.pow 2)
  have juA := tendsto_integral_of_dominated_convergence
    (fun x => 4 * K ^ 2 * ‖v x‖ ^ 2)
    (fun j => ((hwm j).sub ouX).norm.pow 2) hint hdom hpoint
  simp only [integral_zero] at juA
  have heq (j : ℕ) : ‖(hw j).toLp (w j) - hw0.toLp w0‖ ^ 2 =
      ∫ x, ‖w j x - w0 x‖ ^ 2 ∂mu := by
    rw [← MemLp.toLp_sub, ufC]
    rfl
  have hsq : Tendsto (fun j => ‖(hw j).toLp (w j) - hw0.toLp w0‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := juA.congr' (Eventually.of_forall fun j => (heq j).symm)
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] at hn
  exact ⟨hw, hw0, tendsto_iff_norm_sub_tendsto_zero.mpr hn⟩
end PoincareMT
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
open Poincare.Analysis.Sobolev.bgM
theorem oxH
    {X E : Type*} [Qd X] [Qa E] {mu : Measure X}
    {S K : Set X} (hSK : S ⊆ K) (f : ℕ → X → E) (u : X → E)
    (hi : ∀ j, IntegrableOn (fun x => ‖f j x - u x‖ ^ 2) K mu)
    (hlim : Tendsto (fun j => ∫ x in K, ‖f j x - u x‖ ^ 2 ∂mu) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x in S, ‖f j x - u x‖ ^ 2 ∂mu) atTop (𝓝 0) := by
  apply squeeze_zero (fun j => integral_nonneg (fun x => sq_nonneg _)) ?_ hlim
  intro j
  exact setIntegral_mono_set (hi j) (Eventually.of_forall (fun x => sq_nonneg _))
    (Eventually.of_forall hSK)
theorem oxI
    {X E : Type*} [Qd X] [Qa E]
    [Qf ℝ E] [Qk E] {mu : Measure X}
    (f : ℕ → X → E) (u : X → E) (hf : ∀ j, MemLp (f j) 2 mu) (hu : MemLp u 2 mu)
    (hlim : Tendsto (fun j => ∫ x, ‖f j x - u x‖ ^ 2 ∂mu) atTop (𝓝 0))
    (phi : X → ℝ) (hp : MemLp phi 2 mu) :
    Tendsto (fun j => ∫ x, phi x • f j x ∂mu) atTop (𝓝 (∫ x, phi x • u x ∂mu)) := by
  have hn (j : ℕ) : ‖(hf j).toLp (f j) - hu.toLp u‖ ^ 2 = ∫ x, ‖f j x - u x‖ ^ 2 ∂mu := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hf j).toLp (f j)) (hu.toLp u),
      (hf j).coeFn_toLp, hu.coeFn_toLp] with x hx hfx hux
    simp only [hx, Pi.sub_apply, hfx, hux]
  have hL : Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 (hu.toLp u)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hs : Tendsto (fun j => ‖(hf j).toLp (f j) - hu.toLp u‖ ^ 2) atTop (𝓝 0) := by
      simpa only [hn] using hlim
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hs.sqrt
  have hl := ((bqv phi hp).continuous.tendsto (hu.toLp u)).comp hL
  simpa only [Function.comp_def, dPN] using hl
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace PoincareMT.agK
local notation "Cover" => ℝ × ℝ
theorem ujV
    {Y : Type*} [PseudoEMetricSpace Y] (f : Cover → Y) {L : ℝ≥0}
    (hL : Qs L f {z | z.1 ∈ Icc (0 : ℝ) 1})
    (p8 : ∀ x s : ℝ, f (x + 1, s) = f (x, s)) : LocallyLipschitz f := by
  classical
  let S : Set Cover := {z | z.1 ∈ Icc (-1 : ℝ) 1}
  have hshift : Jb 1 (fun z : Cover => z + (1, 0)) :=
    LipschitzWith.of_dist_le_mul (fun _ _ => by simp [dist_eq_norm])
  have hleft : Qs L f (S ∩ {z | z.1 ≤ 0}) := by
    have hmaps : MapsTo (fun z : Cover => z + (1, 0))
        (S ∩ {z | z.1 ≤ 0}) {z | z.1 ∈ Icc (0 : ℝ) 1} := by
      intro z hz
      change 0 ≤ z.1 + 1 ∧ z.1 + 1 ≤ 1
      have hz' : -1 ≤ z.1 ∧ z.1 ≤ 1 := hz.1
      have hz0 : z.1 ≤ 0 := hz.2
      constructor <;> linarith
    have h := hL.comp hshift.lipschitzOnWith hmaps
    have heq (z : Cover) : f (z + (1, 0)) = f z := by
      change f (z.1 + 1, z.2 + 0) = f z
      simpa only [add_zero, Prod.eta] using p8 z.1 z.2
    intro z hz w hw
    simpa only [Function.comp_apply, heq, mul_one] using h hz hw
  have hright : Qs L f (S ∩ {z | 0 ≤ z.1}) :=
    hL.mono (fun _ hz => ⟨hz.2, hz.1.2⟩)
  have jgg : Convex ℝ S :=
    (convex_Icc (-1 : ℝ) 1).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  have hS : Qs L f S := by
    simpa only [piecewise_same, max_self] using
      q6.g8q jgg Prod.fst continuous_fst.continuousOn
        0 hleft hright (fun _ _ _ => rfl)
  have ukL (z : Cover) (k : ℤ) : f (z - ((k : ℝ), 0)) = f z := by
    have h : Function.Periodic (fun t : ℝ => f (t, z.2)) 1 := fun t => p8 t z.2
    change f (z.1 - (k : ℝ), z.2 - 0) = f z
    simpa only [sub_zero, mul_one, Prod.eta] using
      h.sub_int_mul_eq (x := z.1) k
  intro x
  let k : ℤ := ⌊x.1⌋
  let T : Cover → Cover := fun z => z - ((k : ℝ), 0)
  let V : Set Cover := {z | z.1 - (k : ℝ) ∈ Ioo (-1 : ℝ) 1}
  have hV : IsOpen V := isOpen_Ioo.preimage (continuous_fst.sub continuous_const)
  have hxV : x ∈ V := by
    have hlo := Int.fract_nonneg x.1
    have hhi := Int.fract_lt_one x.1
    change -1 < x.1 - (k : ℝ) ∧ x.1 - (k : ℝ) < 1
    dsimp only [Int.fract] at hlo hhi
    exact ⟨by dsimp only [k]; linarith, hhi⟩
  have hT : Jb 1 T :=
    LipschitzWith.of_dist_le_mul (fun _ _ => by simp [T, dist_eq_norm])
  have hmaps : MapsTo T V S := fun _ hz => ⟨hz.1.le, hz.2.le⟩
  have h := hS.comp hT.lipschitzOnWith hmaps
  refine ⟨L, V, hV.mem_nhds hxV, ?_⟩
  intro z hz w hw
  simpa only [Function.comp_apply, T, ukL, mul_one] using h hz hw
end PoincareMT.agK
end
end
section
namespace PoincareMT
open PoincareMT.Surface.Combinatorial.Incidence
private lemma oGp {V E : Type*} [Fintype V] [Finite E]
    (A : Matrix E V (ZMod 2)) :
    A.rank + Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = Fintype.card V := by
  classical
  let _ := Fintype.ofFinite E
  have hrank : A.rank = Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) := by
    have h := Matrix.rank_eq_finrank_range_toLin A (Pi.basisFun (ZMod 2) E)
      (Pi.basisFun (ZMod 2) V)
    rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply'] at h
    exact h
  calc
    A.rank + Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) =
        Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) +
          Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) := by rw [hrank]
    _ = Module.finrank (ZMod 2) (V → ZMod 2) := by
      exact LinearMap.finrank_range_add_finrank_ker
        (K := ZMod 2) (V := V → ZMod 2) (V₂ := E → ZMod 2) A.mulVecLin
    _ = Fintype.card V := by simp
private lemma oGq
    {V E : Type*} [Fintype V] [Finite E] [Nonempty V]
    (ends : E → V × V) :
    (a4f ends).rank + 1 ≤ Fintype.card V := by
  classical
  let _ := Fintype.ofFinite E
  let dQs : V → ZMod 2 := fun _ => 1
  have hone : dQs ≠ 0 := by
    intro h
    have hh := congrFun h (Classical.choice (inferInstance : Nonempty V))
    simp [dQs] at hh
  have hspan : (ZMod 2) ∙ dQs ≤ LinearMap.ker (a4f ends).mulVecLin := by
    apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    apply LinearMap.mem_ker.mpr
    funext e
    change (a4f ends).mulVec dQs e = 0
    simpa only [iah, dQs] using
      CharTwo.add_self_eq_zero (1 : ZMod 2)
  have hdim : 1 ≤ Module.finrank (ZMod 2)
      (LinearMap.ker (a4f ends).mulVecLin) := by
    calc
      1 = Module.finrank (ZMod 2) ((ZMod 2) ∙ dQs) :=
        (finrank_span_singleton hone).symm
      _ ≤ _ := Submodule.finrank_mono hspan
  have hrank := oGp (a4f ends)
  omega
theorem uJO
    {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [Nonempty V]
    (ends : E → V × V)
    (ffp : E → (Sum F Unit) × (Sum F Unit))
    (aAc : LinearMap.ker (a4f ends).transpose.mulVecLin ≤
      LinearMap.range (a4f ffp).mulVecLin) :
    (1 : ℤ) ≤ (Fintype.card V : ℤ) - Fintype.card E + Fintype.card F := by
  classical
  let A := a4f ends
  let B := a4f ffp
  have hA : A.rank + 1 ≤ Fintype.card V := oGq ends
  have hB : B.rank + 1 ≤ Fintype.card (Sum F Unit) :=
    oGq ffp
  have erQ : Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin) = B.rank := by
    have h := Matrix.rank_eq_finrank_range_toLin B (Pi.basisFun (ZMod 2) E)
      (Pi.basisFun (ZMod 2) (Sum F Unit))
    rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply'] at h
    exact h.symm
  have hker : Module.finrank (ZMod 2) (LinearMap.ker A.transpose.mulVecLin) ≤ B.rank := by
    rw [← erQ]
    exact Submodule.finrank_mono aAc
  have hrank := oGp A.transpose
  rw [Matrix.rank_transpose] at hrank
  have hsum : Fintype.card (Sum F Unit) = Fintype.card F + 1 := by simp
  have hcard : Fintype.card E + 1 ≤ Fintype.card V + Fintype.card F := by omega
  have hcard' : (Fintype.card E : ℤ) + 1 ≤ Fintype.card V + Fintype.card F := by
    exact_mod_cast hcard
  omega
end PoincareMT
end
section
open Set
open PoincareMT.Surface.Combinatorial.Incidence
namespace PoincareMT
private lemma oF4
    {X I : Type*} [Qc X] [Finite I]
    (A : I → Set X) (hclosed : ∀ i, IsClosed (A i)) (P : I → Prop)
    {S : Set X} (hsub : S ⊆ ⋃ i, ⋃ (_ : P i), A i) {p : X}
    (hp : p ∈ closure S) : ∃ i, p ∈ A i ∧ P i := by
  have hc : IsClosed (⋃ i, ⋃ (_ : P i), A i) :=
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => hclosed i
  obtain ⟨i, hi⟩ := mem_iUnion.mp (closure_minimal hsub hc hp)
  obtain ⟨hPi, cQV⟩ := mem_iUnion.mp hi
  exact ⟨i, cQV, hPi⟩
theorem uJE
    {X I : Type*} [Qc X] [Finite I]
    (A : I → Set X) (hclosed : ∀ i, IsClosed (A i))
    (l7 : ∀ i, closure (interior (A i)) = A i)
    (hconnected : ∀ i, IsPreconnected (interior (A i)))
    (hcover : (⋃ i, A i) = univ)
    {K U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hdisjoint : Disjoint U V)
    (asY : U ∪ V = Kᶜ) (a6F : frontier U = K) (a80 : frontier V = K)
    (kO : ∀ i, Disjoint (interior (A i)) K) :
    ∃ color : I → Bool, ∀ (i j : I) (p : X),
      (∀ k, p ∈ A k ↔ k = i ∨ k = j) →
      (color i ≠ color j ↔ p ∈ K) := by
  classical
  let P (i : I) : Prop := interior (A i) ⊆ U
  have kH (i : I) : P i ∨ interior (A i) ⊆ V := by
    apply (hconnected i).subset_or_subset hU hV hdisjoint
    rw [asY]
    exact disjoint_left.mp (kO i)
  have fLF (i : I) (hi : ¬ P i) : interior (A i) ⊆ V := (kH i).resolve_left hi
  have hAU (i : I) (hi : P i) : A i ⊆ closure U := by
    rw [← l7 i]
    exact closure_mono hi
  have hAV (i : I) (hi : ¬ P i) : A i ⊆ closure V := by
    rw [← l7 i]
    exact closure_mono (fLF i hi)
  have daB (i : I) {p : X} (hp : p ∈ U) (hpi : p ∈ A i) : P i := by
    by_contra hi
    exact disjoint_left.mp (hdisjoint.closure_right hU) hp (hAV i hi hpi)
  have gvV (i : I) {p : X} (hp : p ∈ V) (hpi : p ∈ A i) : ¬ P i := by
    intro hi
    exact disjoint_left.mp (hdisjoint.closure_left hV) (hAU i hi hpi) hp
  have hUsub : U ⊆ ⋃ i, ⋃ (_ : P i), A i := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ p)
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨daB i hp hi, hi⟩⟩
  have asj : V ⊆ ⋃ i, ⋃ (_ : ¬ P i), A i := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ p)
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨gvV i hp hi, hi⟩⟩
  let color (i : I) : Bool := if P i then true else false
  refine ⟨color, ?_⟩
  intro i j p hinc
  have hpi : p ∈ A i := (hinc i).mpr (Or.inl rfl)
  have hpj : p ∈ A j := (hinc j).mpr (Or.inr rfl)
  constructor
  · intro hne
    by_contra hp
    have ffo : p ∈ U ∪ V := asY.symm ▸ hp
    rcases ffo with hpU | hpV
    · exact hne (by simp only [color, if_pos (daB i hpU hpi),
        if_pos (daB j hpU hpj)])
    · exact hne (by simp only [color, if_neg (gvV i hpV hpi),
        if_neg (gvV j hpV hpj)])
  · intro hp
    obtain ⟨k, hpk, hk⟩ := oF4 A hclosed P
      hUsub (frontier_subset_closure (a6F.symm ▸ hp))
    obtain ⟨l, hpl, hl⟩ := oF4 A hclosed
      (fun a => ¬ P a) asj (frontier_subset_closure (a80.symm ▸ hp))
    have ae1s : color k = true := by simp only [color, if_pos hk]
    have ae1t : color l = false := by simp only [color, if_neg hl]
    intro heq
    rcases (hinc k).mp hpk with hki | hkj <;>
      rcases (hinc l).mp hpl with hli | hlj <;>
      simp_all only [Bool.true_eq_false]
theorem uJD
    {X I E : Type*} [Qc X] [Fintype I]
    (A : I → Set X) (hclosed : ∀ i, IsClosed (A i))
    (l7 : ∀ i, closure (interior (A i)) = A i)
    (hconnected : ∀ i, IsPreconnected (interior (A i)))
    (hcover : (⋃ i, A i) = univ)
    {K U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hdisjoint : Disjoint U V)
    (asY : U ∪ V = Kᶜ) (a6F : frontier U = K) (a80 : frontier V = K)
    (kO : ∀ i, Disjoint (interior (A i)) K)
    (adjacent : E → I × I) (midpoint : E → X)
    (hinc : ∀ e i, midpoint e ∈ A i ↔ i = (adjacent e).1 ∨ i = (adjacent e).2)
    (x : E → ZMod 2) (aeG : ∀ e, midpoint e ∈ K ↔ x e ≠ 0) :
    x ∈ LinearMap.range (a4f adjacent).mulVecLin := by
  classical
  obtain ⟨color, dmY⟩ := uJE A hclosed
    l7 hconnected hcover hU hV hdisjoint asY a6F a80 kO
  refine ⟨fun i => if color i then 1 else 0, ?_⟩
  funext e
  change (a4f adjacent).mulVec (fun i => if color i then 1 else 0) e = x e
  rw [iah]
  have hdiff := (dmY (adjacent e).1 (adjacent e).2 (midpoint e) (hinc e)).trans
    (aeG e)
  have iai : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  cases hi : color (adjacent e).1 <;> cases hj : color (adjacent e).2 <;>
    rcases iai (x e) with hx | hx <;>
    simp_all [CharTwo.add_self_eq_zero]
end PoincareMT
end
section
open MeasureTheory Set
open scoped intervalIntegral BigOperators
namespace PoincareMT.M65
theorem t6a {ι : Type*} {indices : Finset ι}
    {left right : ι → ℝ} {energy : ℝ → ℝ} {a b C B : ℝ}
    (hab : a ≤ b) (hnonneg : ∀ t, 0 ≤ energy t)
    (cN8 : Qp energy volume a b)
    (hbound : (∫ t in a..b, energy t) ≤ C) (hB : 0 < B)
    (horder : ∀ i ∈ indices, left i ≤ right i)
    (abC : ∀ i ∈ indices, Ioo (left i) (right i) ⊆ Icc a b)
    (hbad : ∀ i ∈ indices, ∀ t ∈ Ioo (left i) (right i), B < energy t)
    (hdisjoint : (indices : Set ι).PairwiseDisjoint (fun i => Ioo (left i) (right i))) :
    (∑ i ∈ indices, (right i - left i)) ≤ C / B := by
  have hfinite : volume {t | t ∈ Icc a b ∧ B < energy t} ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono fun _ ht => ht.1)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hsubset : (⋃ i ∈ indices, Ioo (left i) (right i)) ⊆
      {t | t ∈ Icc a b ∧ B < energy t} := by
    intro t ht
    obtain ⟨i, hi, ht⟩ := mem_iUnion₂.mp ht
    exact ⟨abC i hi ht, hbad i hi t ht⟩
  calc
    _ = ∑ i ∈ indices, volume.real (Ioo (left i) (right i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (Real.volume_real_Ioo_of_le (horder i hi)).symm
    _ = volume.real (⋃ i ∈ indices, Ioo (left i) (right i)) := by
      exact (measureReal_biUnion_finset hdisjoint (fun _ _ => measurableSet_Ioo)
        (fun _ _ => by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).symm
    _ ≤ volume.real {t | t ∈ Icc a b ∧ B < energy t} :=
      measureReal_mono hsubset hfinite
    _ ≤ C / B := oq4 hab hnonneg cN8 hbound hB
end PoincareMT.M65
end
section
open MeasureTheory Set
open scoped intervalIntegral
namespace PoincareMT.M65
theorem t59 {energy : ℝ → ℝ} {a b s t C B : ℝ}
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hnonneg : ∀ r, 0 ≤ energy r)
    (cN8 : Qp energy volume a b)
    (hbound : (∫ r in a..b, energy r) ≤ C) (hB : 0 < B)
    (ko : C / B < t - s) : ∃ r ∈ Ioo s t, energy r ≤ B := by
  by_contra hnone
  have hsubset : Ioo s t ⊆ {r | r ∈ Icc a b ∧ B < energy r} := by
    intro r hr
    refine ⟨⟨has.trans hr.1.le, hr.2.le.trans htb⟩, ?_⟩
    by_contra hbad
    exact hnone ⟨r, hr, le_of_not_gt hbad⟩
  have hfinite : volume {r | r ∈ Icc a b ∧ B < energy r} ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono fun _ hr => hr.1)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have aE4 := (measureReal_mono hsubset hfinite).trans
    (oq4 (has.trans (hst.le.trans htb))
      hnonneg cN8 hbound hB)
  rw [Real.volume_real_Ioo_of_le hst.le] at aE4
  exact (not_lt_of_ge aE4) ko
end PoincareMT.M65
end
section
open Set MeasureTheory
namespace MeasureTheory
variable {X E : Type*} [Qd X] {mu : Measure X}
  [Qa E] [Qf ℝ E]
theorem ooO {f : X → E} (hf : MemLp f 2 mu) (S : Set X) :
    LpToLpRestrictCLM X E ℝ mu 2 S (hf.toLp f) = (hf.restrict S).toLp f := by
  apply Lp.ext
  have hae : (hf.toLp f : X → E) =ᵐ[mu.restrict S] f :=
    ae_restrict_of_ae hf.coeFn_toLp
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ S (hf.toLp f), hae,
    (hf.restrict S).coeFn_toLp] with x h1 h2 h3
  exact h1.trans (h2.trans h3.symm)
end MeasureTheory
end
