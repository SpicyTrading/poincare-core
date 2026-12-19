/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright 2026 The DifferentialGeometry contributors -/
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.ExtendFrom
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Order.IsLUB
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Abel
import PoincareCore.Part017
import PoincareCore.Part019
import PoincareCore.Part021
import PoincareCore.Part018
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => HasCompactSupport
local notation:max "Qc" => ContinuousOn
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => ContDiff
local notation:max "Qf" => BoundedContinuousFunction
local notation:max "Qg" => ContDiffOn
local notation:max "Qh" => TopologicalSpace
local notation:max "Qi" => Continuous
local notation:max "Qj" => AddCircle
local notation:max "Qk" => NormedSpace
local notation:max "Ql" => CompleteSpace
local notation:max "Qm" => HasDerivAt
local notation:max "Qn" => IsCompact
local notation:max "Qo" => OpenPartialHomeomorph
local notation:max "Qp" => InnerProductSpace
local notation:max "Qq" => MeasurableSpace
local notation:max "Qr" => ChartedSpace
local notation:max "Qs" => LipschitzWith
local notation:max "Qt" => DifferentiableAt
local notation:max "Qu" => HasDerivWithinAt
local notation:max "Qv" => MeasurableSet
local notation:max "Qw" => IsManifold
local notation:max "Qx" => LipschitzOnWith
local notation:max "Qy" => TendstoUniformlyOn
local notation:max "Qz" => MetricSpace
local notation:max "Ja" => ContDiffAt
local notation:max "Jb" => IntervalIntegrable
local notation:max "Jc" => BorelSpace
local notation:max "Jd" => ContMDiff
local notation:max "Je" => TangentSpace
local notation:max "Jf" => Differentiable
local notation:max "Jg" => BoundedVariationOn
local notation:max "Jh" => HasFDerivAt
local notation:max "Ji" => ZerothHomotopy
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
section
open Set
open scoped unitInterval
namespace buB
variable {X ι G : Type*} [Qh X] {U : ι → Set X} [Monoid G]
noncomputable def global (L : buB U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i) :
    buB (fun _ : Unit => (univ : Set X)) G where
  value := L.extend hU hcover
  map_const := L.extend_const hU hcover
  square H _ _ := L.aeVU hU hcover H
variable (L : buB (fun _ : Unit => (univ : Set X)) G)
theorem ruE {x y : X} {p q : Path x y} (hpq : p.Homotopic q) :
    L.value p.toContinuousMap = L.value q.toContinuousMap := by
  obtain ⟨H⟩ := hpq
  let S : C(unitInterval × unitInterval, X) :=
    ⟨fun z => H (z.2, z.1), H.continuous.comp continuous_swap⟩
  have hb : S.bNJ 0 = p.toContinuousMap := by ext t; simp [S]
  have ht : S.bNJ 1 = q.toContinuousMap := by ext t; simp [S]
  have hl : S.bNK 0 = .const _ x := by ext t; simp [S]
  have hr : S.bNK 1 = .const _ y := by ext t; simp [S]
  have h := L.square S () (fun _ => mem_univ _)
  simpa only [hb, ht, hl, hr, L.map_const, mul_one, one_mul] using h
theorem aeVV {x y z : X} (p : Path x y) (q : Path y z) :
    L.value (p.trans q).toContinuousMap =
      L.value p.toContinuousMap * L.value q.toContinuousMap := by
  let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hleft : (p.trans q).toContinuousMap.cNT 0 half = p.toContinuousMap := by
    ext t
    change (p.trans q) (Icc.convexComb 0 half t) = p t
    calc
      _ = (p.trans q).extend (Icc.convexComb 0 half t) :=
        ((p.trans q).extend_extends' _).symm
      _ = p.extend (2 * (Icc.convexComb 0 half t : ℝ)) :=
        p.extend_trans_of_le_half q (by
          change (1 - (t : ℝ)) * 0 + (t : ℝ) * (1 / 2) ≤ 1 / 2
          linarith [t.2.2])
      _ = p.extend t := by congr 1; simp [Icc.coe_convexComb, half]; ring
      _ = p t := p.extend_extends' t
  have hright : (p.trans q).toContinuousMap.cNT half 1 = q.toContinuousMap := by
    ext t
    change (p.trans q) (Icc.convexComb half 1 t) = q t
    calc
      _ = (p.trans q).extend (Icc.convexComb half 1 t) :=
        ((p.trans q).extend_extends' _).symm
      _ = q.extend (2 * (Icc.convexComb half 1 t : ℝ) - 1) :=
        p.extend_trans_of_half_le q (by
          change 1 / 2 ≤ (1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * 1
          linarith [t.2.1])
      _ = q.extend t := by congr 1; simp [Icc.coe_convexComb, half]; ring
      _ = q t := q.extend_extends' t
  have h := L.snj (p.trans q).toContinuousMap
    (a := 0) (b := half) (c := 1)
    (by change (0 : ℝ) ≤ 1 / 2; norm_num)
    (by change (1 / 2 : ℝ) ≤ 1; norm_num) () (fun _ _ => mem_univ _)
  simpa only [hleft, hright, ContinuousMap.aeVW] using h.symm
noncomputable def toMonoidHom
    (L : buB (fun _ : Unit => (univ : Set X)) Gᵐᵒᵖ) (x : X) :
    FundamentalGroup X x →* G where
  toFun := Quotient.lift (fun p : Path x x => MulOpposite.unop (L.value p.toContinuousMap))
    (fun _ _ h => congrArg MulOpposite.unop (L.ruE h))
  map_one' := by
    change MulOpposite.unop (L.value (.const _ x)) = 1
    rw [L.map_const]
    rfl
  map_mul' := by
    intro p q
    induction p using Path.Homotopic.Quotient.ind with
    | mk p =>
      induction q using Path.Homotopic.Quotient.ind with
      | mk q =>
        change MulOpposite.unop (L.value (q.trans p).toContinuousMap) =
          MulOpposite.unop (L.value p.toContinuousMap) *
            MulOpposite.unop (L.value q.toContinuousMap)
        rw [L.aeVV]
        rfl
@[simp] theorem toMonoidHom_mk
    (L : buB (fun _ : Unit => (univ : Set X)) Gᵐᵒᵖ) (x : X)
    (p : Path x x) :
    L.toMonoidHom x (Path.Homotopic.Quotient.mk p) =
      MulOpposite.unop (L.value p.toContinuousMap) := rfl
end buB
end
section
noncomputable section
open CategoryTheory HomologicalComplex
universe u v
namespace Poincare.Topology
variable {ι : Type v} {c : ComplexShape ι}
theorem jdp
    (C : HomologicalComplex (ModuleCat.{u} Int) c)
    (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k)
    (z : LinearMap.ker (C.sc' i j k).g.hom) :
    aHe C i j k hi hk z =
      C.homologyπ j (C.cyclesMk z.val k hk z.property) := by
  subst i k
  simp only [aHe, homologyIsoSc'_eq_refl, Iso.refl_inv]
  rw [nK3]
  apply congrArg (C.homologyπ j)
  apply (ModuleCat.mono_iff_injective (C.iCycles j)).mp inferInstance
  have h := congrArg (fun f => f z) (C.sc j).moduleCatCyclesIso_inv_iCycles
  exact h.trans (C.i_cyclesMk z.val _ rfl z.property).symm
theorem slH
    (S : ShortComplex (HomologicalComplex (ModuleCat.{u} Int) c))
    (hS : S.ShortExact) (a i j k : ι) (hi : c.prev i = a)
    (hij : c.Rel i j) (hk : c.next j = k)
    (z : S.X₃.X i) (hz : S.X₃.d i j z = 0)
    (b : S.X₂.X i) (hb : S.g.f i b = z)
    (v : S.X₁.X j) (hv : S.X₁.d j k v = 0)
    (fq : S.f.f j v = S.X₂.d i j b) :
    hS.δ i j hij
        (aHe S.X₃ a i j hi (c.next_eq' hij) ⟨z, hz⟩) =
      aHe S.X₁ i j k (c.prev_eq' hij) hk ⟨v, hv⟩ := by
  rw [jdp, jdp]
  exact hS.δ_apply i j hij z hz b hb v fq k hk
end Poincare.Topology
end
end
section
open Set TopologicalSpace
open scoped unitInterval
universe u
namespace aBw
variable {X : Type u} [Qh X] {x y x₀ : X}
private instance : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
@[ext] theorem ext {a b : aBw x₀} (h : a.endpoint = b.endpoint)
    (hc : HEq a.cjV b.cjV) : a = b := by
  cases a
  cases b
  cases h
  cases eq_of_heq hc
  rfl
def gjZ (h : x = y) : aBw x ≃ₜ aBw y := by
  subst y
  exact Homeomorph.refl _
@[simp] theorem aeO6 (h : x = y) (a : aBw x) :
    (gjZ h a).endpoint = a.endpoint := by
  subst y
  rfl
@[simp] theorem aeO7 (h : x = y) :
    gjZ h (basepoint x) = basepoint y := by
  subst y
  rfl
theorem aeO8 (h : x = y) {z : X} (p : Path x z) :
    gjZ h ⟨z, .mk p⟩ = ⟨z, .mk (p.cast h.symm rfl)⟩ := by
  subst y
  rfl
private theorem aeO9 :
    (e76 (0 : I)).symm 0 = basepoint 0 := by
  apply (e76 (0 : I)).injective
  simp [basepoint]
private theorem aePa :
    (e76 (0 : I)).symm 1 = ⟨1, .mk Path.id⟩ := by
  apply (e76 (0 : I)).injective
  simp
noncomputable def e77 (p : Path x y) :
    Path (basepoint x) (⟨y, .mk p⟩ : aBw x) where
  toFun t := gjZ p.source
    (map p.toContinuousMap ((e76 (0 : I)).symm t))
  continuous_toFun := (gjZ p.source).continuous.comp
    ((continuous_map p.toContinuousMap).comp (e76 (0 : I)).symm.continuous)
  source' := by
    rw [aeO9, aePb]
    exact aeO7 p.source
  target' := by
    rw [aePa]
    change gjZ p.source
      ⟨p 1, .mk (Path.id.map p.continuous)⟩ = ⟨y, .mk p⟩
    rw [aeO8]
    exact ext p.target (Path.Homotopic.hpath_hext (fun _ => rfl))
@[simp] theorem aePc (p : Path x y) (t : I) :
    (e77 p t).endpoint = p t := by
  change (gjZ p.source
    (map p.toContinuousMap ((e76 (0 : I)).symm t))).endpoint = p t
  rw [aeO6]
  change p ((e76 (0 : I)).symm t).endpoint = p t
  rw [← aePd, Homeomorph.apply_symm_apply]
noncomputable def append (a : aBw x₀) (b : aBw a.endpoint) :
    aBw x₀ :=
  ⟨b.endpoint, a.cjV.trans b.cjV⟩
@[simp] theorem aePe (a : aBw x₀) : append a (basepoint a.endpoint) = a := by
  cases a
  simp [append, basepoint]
theorem aePf (a : aBw x₀) {U : Set X}
    {b c : aBw a.endpoint} (hc : c ∈ sheet U b) :
    append a c ∈ sheet U (append a b) := by
  obtain ⟨p, hp, he⟩ := hc
  refine ⟨p, hp, ?_⟩
  change a.cjV.trans c.cjV = (a.cjV.trans b.cjV).trans (.mk p)
  simp [he]
theorem continuous_append [b8G X] (a : aBw x₀) :
    Qi (append a) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨U, b, hU, kEo, hb, rfl⟩
  apply (isTopologicalBasis a.endpoint).isOpen_iff.mpr
  intro c hc
  have hcU : c.endpoint ∈ U := by
    exact g49 (a := b) (b := append a c) hc
  refine ⟨sheet U c, ⟨U, c, hU, kEo, hcU, rfl⟩, gjY c hcU, ?_⟩
  intro d hd
  change append a d ∈ sheet U b
  rw [← g5a (show append a c ∈ sheet U b from hc)]
  exact aePf a hd
instance pathConnectedSpace (x₀ : X) : PathConnectedSpace (aBw x₀) where
  nonempty := ⟨basepoint x₀⟩
  joined a b := by
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective a.cjV
    obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective b.cjV
    have ha : (⟨a.endpoint, .mk p⟩ : aBw x₀) = a := ext rfl (heq_of_eq hp)
    have hb : (⟨b.endpoint, .mk q⟩ : aBw x₀) = b := ext rfl (heq_of_eq hq)
    exact ⟨((e77 p).symm.trans (e77 q)).cast ha.symm hb.symm⟩
end aBw
end
section
open CategoryTheory Limits
open scoped Simplicial
universe w v u
namespace Poincare.Topology
noncomputable def frI (M : ModuleCat.{w} ℤ) :
    (ModuleCat.of ℤ (ULift.{w} ℤ) ⟶ M) ≃+ M :=
  ModuleCat.homAddEquiv.trans
    ((LinearEquiv.congrLeft M ℕ (ULift.moduleEquiv : ULift.{w} ℤ ≃ₗ[ℤ] ℤ)).toAddEquiv.trans
      (LinearMap.ringLmapEquivSelf ℤ ℕ M).toAddEquiv)
theorem adS1 (X : SSet.{w}) (n : ℕ)
    (z : ModuleCat.of ℤ (ULift.{w} ℤ) ⟶
      (X.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).X n) :
    ∃ a : (X _⦋n⦌) →₀ ℤ, z = ∑ s ∈ a.support, a s • X.ιChainComplex s := by
  classical
  let R := ModuleCat.of ℤ (ULift.{w} ℤ)
  let e : (X.chainComplex R).X n ≅
      ModuleCat.of ℤ ((X _⦋n⦌) →₀ ULift.{w} ℤ) :=
    (X.isColimitChainComplexXCofan R n).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{w} ℤ) (X _⦋n⦌))
  have hι (s : X _⦋n⦌) : X.ιChainComplex (R := R) s ≫ e.hom =
      ModuleCat.ofHom (Finsupp.lsingle s (R := ℤ) (M := ULift.{w} ℤ)) :=
    (X.isColimitChainComplexXCofan R n).comp_coconePointUniqueUpToIso_hom
      (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{w} ℤ) (X _⦋n⦌)) ⟨s⟩
  let a0 : (X _⦋n⦌) →₀ ULift.{w} ℤ := frI _ (z ≫ e.hom)
  let a : (X _⦋n⦌) →₀ ℤ := a0.mapRange ULift.down rfl
  refine ⟨a, ?_⟩
  apply (cancel_mono e.hom).mp
  apply (frI _).injective
  change a0 = frI _ ((∑ s ∈ a.support, a s • X.ιChainComplex s) ≫ e.hom)
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, hι, map_sum, map_zsmul]
  change a0 = a.sum (fun s b => b • Finsupp.single s (ULift.up (1 : ℤ)))
  rw [show a.sum (fun s b => b • Finsupp.single s (ULift.up (1 : ℤ))) =
      a0.sum (fun s b => b.down • Finsupp.single s (ULift.up (1 : ℤ))) from
    Finsupp.sum_mapRange_index (fun _ => zero_smul _ _)]
  calc
    a0 = a0.sum Finsupp.single := (Finsupp.sum_single a0).symm
    _ = _ := by
      apply Finsupp.sum_congr
      intro s hs
      rw [Finsupp.smul_single]
      congr 1
      apply ULift.ext
      simp
theorem adSZ (X : SSet.{w}) (n : ℕ)
    (h : ModuleCat.of ℤ (ULift.{w} ℤ) ⟶
      X.homology (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1)) :
    ∃ z : ModuleCat.of ℤ (ULift.{w} ℤ) ⟶
        (X.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).X (n + 1),
      ∃ hz : z ≫ (X.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).d (n + 1) n = 0,
        (X.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).liftCycles z n (by simp) hz ≫
          (X.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).homologyπ (n + 1) = h := by
  let R := ModuleCat.of ℤ (ULift.{w} ℤ)
  let K := X.chainComplex R
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ (n + 1))).mp inferInstance
    (h (ULift.up 1))
  let u : R ⟶ K.cycles (n + 1) :=
    (frI (K.cycles (n + 1))).symm y
  let z := u ≫ K.iCycles (n + 1)
  have hz : z ≫ K.d (n + 1) n = 0 := by
    simp only [z, Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
  refine ⟨z, hz, ?_⟩
  have hlift : K.liftCycles z n (by simp) hz = u := by
    apply (cancel_mono (K.iCycles (n + 1))).mp
    rw [HomologicalComplex.liftCycles_i]
  rw [hlift]
  apply (frI _).injective
  change K.homologyπ (n + 1) (u (ULift.up 1)) = h (ULift.up 1)
  have hu : u (ULift.up 1) = y :=
    (frI (K.cycles (n + 1))).apply_symm_apply y
  rw [hu]
  exact hy
theorem adTq
    {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    [CategoryWithHomology C] (R : C) (X Y : TopCat.{w}) (n : ℕ) (y : Y) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const X y)))
      R (n + 1) = 0 := by
  let P : TopCat.{w} := TopCat.of (PUnit.{w + 1})
  let f : X ⟶ P := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let g : P ⟶ Y := TopCat.ofHom (ContinuousMap.const P y)
  have hfg : f ≫ g = TopCat.ofHom (ContinuousMap.const X y) := rfl
  rw [← hfg, Functor.map_comp, SSet.homologyMap_comp]
  have hzero : IsZero ((TopCat.toSSet.obj P).homology R (n + 1)) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      C (n + 1) R P (Nat.succ_ne_zero n)
  rw [hzero.eq_of_tgt (SSet.homologyMap (TopCat.toSSet.map f) R (n + 1)) 0, zero_comp]
end Poincare.Topology
end
section
noncomputable section
open CategoryTheory
open scoped BigOperators
universe u v
namespace Poincare.Topology
variable {X Y : Type u} [Qh X] [Qh Y] {I : Type v}
def bgy (d n : Nat) (s : C(anC d, X)) :
    bKG (anC d) (n + 1) →ₗ[Int]
      (zY X).X n :=
  letI : MulAction Int ((zY X).X n) :=
    ((zY X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (zY X).X n) Int
    (fun v : Fin (n + 1) → anC d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (zY X).X n)
        (ako (s.comp (a6f v)) (ULift.up 1)))
theorem eGI (d n : Nat)
    (s : C(anC d, X))
    (v : Fin (n + 1) → anC d) (a : Int) :
    bgy d n s (Finsupp.single v a) =
      a • ako (s.comp (a6f v)) (ULift.up 1) := by
  simp only [bgy, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((zY X).X n).isModule a _
theorem sly (d n : Nat)
    (s : C(anC d, X))
    (c : bKG (anC d) (n + 2)) :
    (zY X).d (n + 1) n (bgy d (n + 1) s c) =
      bgy d n s
        (aRF (anC d) (n + 1) c) := by
  have h : ((zY X).d (n + 1) n).hom.comp
        (bgy d (n + 1) s) =
      (bgy d n s).comp
        (aRF (anC d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (zY X).d (n + 1) n
        (bgy d (n + 1) s (Finsupp.single v 1)) =
      bgy d n s
        (aRF (anC d) (n + 1) (Finsupp.single v 1))
    rw [eGI, one_smul,
      emj, map_sum]
    simp only [map_zsmul, eGI, one_smul]
    let ev : (akY.{u} ⟶ (zY X).X n) →+
        (zY X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (dLM (s.comp (a6f v)))
    rw [map_sum] at hg
    change (zY X).d (n + 1) n
      (ako (s.comp (a6f v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (zY X).X n => ((-1 : Int) ^ i.val) • x)
    change ako
        (s.comp ((a6f v).comp (bN2 n i)))
          (ULift.up 1) =
      ako (s.comp (a6f (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [nJQ]
  exact LinearMap.congr_fun h c
theorem nJX {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → anC e) (s : C(anC e, X))
    (c : bKG (anC d) (n + 1)) :
    bgy d n (s.comp (a6f v)) c =
      bgy e n s
        (bHt (n + 1) (a6f v) c) := by
  have h : bgy d n (s.comp (a6f v)) =
      (bgy e n s).comp
        (bHt (n + 1) (a6f v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change bgy d n (s.comp (a6f v))
        (Finsupp.single w a) =
      bgy e n s
        (bHt (n + 1) (a6f v) (Finsupp.single w a))
    rw [emk, eGI,
      eGI]
    apply congrArg (fun x : (zY X).X n => a • x)
    change ako
        (s.comp ((a6f v).comp (a6f w)))
          (ULift.up 1) =
      ako
        (s.comp (a6f ((a6f v) ∘ w))) (ULift.up 1)
    rw [aeSu]
    rfl
  exact LinearMap.congr_fun h c
theorem slA (U : I → Set X) (d n : Nat)
    (s : C(anC d, X)) (hs : d2a U s)
    (c : bKG (anC d) (n + 1)) :
    bgy d n s c ∈ awu U n := by
  classical
  have hgen (v : Fin (n + 1) → anC d) (a : Int) :
      bgy d n s (Finsupp.single v a) ∈
        awu U n := by
    rw [eGI]
    apply (awu U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (a6f v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨a6f v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change bgy d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ awu U n
  rw [map_sum]
  apply Submodule.sum_mem
  intro v _
  exact hgen v (c v)
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u
namespace Poincare.Topology
variable {C D E : ChainComplex (ModuleCat.{u} Int) Nat}
@[simp]
theorem kEA (C : ChainComplex (ModuleCat.{u} Int) Nat) :
    ao1 (𝟙 C) = 𝟙 (bbE C) := by
  ext n phi
  change 𝟙 (C.X n) ≫ (show C.X n ⟶ akY from phi) = phi
  exact Category.id_comp _
@[simp]
theorem buJ (f : C ⟶ D) (g : D ⟶ E) :
    ao1 (f ≫ g) = ao1 g ≫ ao1 f := by
  ext n phi
  change (f.f n ≫ g.f n) ≫ (show E.X n ⟶ akY from phi) =
    f.f n ≫ (g.f n ≫ phi)
  exact Category.assoc _ _ _
@[simp]
theorem aeQ9 : ao1 (0 : C ⟶ D) = 0 := by
  ext n phi
  change (0 : C.X n ⟶ D.X n) ≫ (show D.X n ⟶ akY from phi) = 0
  exact zero_comp
@[simp]
theorem aeRa (f g : C ⟶ D) :
    ao1 (f + g) = ao1 f + ao1 g := by
  ext n phi
  change (f.f n + g.f n) ≫ (show D.X n ⟶ akY from phi) =
    f.f n ≫ phi + g.f n ≫ phi
  exact Preadditive.add_comp _ _ _ (f.f n) (g.f n)
    (show D.X n ⟶ akY from phi)
@[simp]
theorem aeRb (f : C ⟶ D) :
    ao1 (-f) = -ao1 f := by
  ext n phi
  change (-f.f n) ≫ (show D.X n ⟶ akY from phi) = -(f.f n ≫ phi)
  exact Preadditive.neg_comp (f.f n) (show D.X n ⟶ akY from phi)
def gj4 (C D : ChainComplex (ModuleCat.{u} Int) Nat) :
    bbE (C ⊞ D) ≅ bbE C ⊞ bbE D where
  hom := biprod.lift (ao1 biprod.inl) (ao1 biprod.inr)
  inv := biprod.desc (ao1 biprod.fst) (ao1 biprod.snd)
  hom_inv_id := by
    rw [biprod.lift_desc, ← buJ, ← buJ,
      ← aeRa, biprod.total, kEA]
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp [← buJ]
      · simp [← buJ]
    · apply biprod.hom_ext
      · simp [← buJ]
      · simp [← buJ]
@[reassoc (attr := simp)]
theorem aeRc (C D : ChainComplex (ModuleCat.{u} Int) Nat) :
    (gj4 C D).hom ≫ biprod.fst =
      ao1 (biprod.inl : C ⟶ C ⊞ D) := biprod.lift_fst _ _
@[reassoc (attr := simp)]
theorem aeRd (C D : ChainComplex (ModuleCat.{u} Int) Nat) :
    (gj4 C D).hom ≫ biprod.snd =
      ao1 (biprod.inr : D ⟶ C ⊞ D) := biprod.lift_snd _ _
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory
universe u
namespace Poincare.Topology
def cFT (p q : Nat) :
    C(anC q, anC (p + q)) :=
  ⟨stdSimplex.map (Fin.castLE (Nat.le_add_left (q + 1) p)),
    stdSimplex.continuous_map (Fin.castLE (Nat.le_add_left (q + 1) p))⟩
def dwR (p q : Nat) :
    C(anC p, anC (p + q)) :=
  let b : Fin (p + 1) -> Fin (p + q + 1) := fun i =>
    Fin.cast (congrArg Nat.succ (Nat.add_comm q p)) (Fin.natAdd q i)
  ⟨stdSimplex.map b, stdSimplex.continuous_map b⟩
variable {X : Type u} [Qh X]
def aMR (p q : Nat) :
    (zY X).X (p + q) →ₗ[Int]
      ((aWQ X).X q →ₗ[Int] (zY X).X p) := by
  let E (s : C(anC (p + q), X)) :
      (aWQ X).X q →ₗ[Int] (zY X).X p := by
    change ((zY X).X q ⟶ akY.{u}) →ₗ[Int]
      (zY X).X p
    let ev : ((zY X).X q ⟶ akY.{u}) →ₗ[Int]
        ULift.{u} Int :=
      (LinearMap.applyₗ (R := Int)
        (ako (s.comp (cFT p q)) (ULift.up 1))).comp
          (ModuleCat.homLinearEquiv (S := Int)).toLinearMap
    let c := (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.comp ev
    let v := ako (s.comp (dwR p q)) (ULift.up 1)
    exact
      { toFun := fun phi => c phi • v
        map_add' := by
          intro phi psi
          rw [c.map_add]
          exact add_zsmul v (c phi) (c psi)
        map_smul' := by
          intro a phi
          rw [c.map_smul]
          calc
            (a • c phi) • v = a • (c phi • v) := by
              simpa only [zsmul_eq_mul, Int.cast_id] using (mul_smul a (c phi) v)
            _ = _ := (Int.cast_smul_eq_zsmul Int a (c phi • v)).symm }
  exact (Finsupp.lsum Int (fun s : C(anC (p + q), X) =>
    (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight (E s))).comp
      (aCU X (p + q)).toLinearMap
theorem gkk (p q : Nat)
    (s : C(anC (p + q), X)) (phi : (aWQ X).X q) :
    aMR p q (ako s (ULift.up 1)) phi =
      ((show (zY X).X q ⟶ akY.{u} from phi)
        (ako (s.comp (cFT p q)) (ULift.up 1))).down •
          ako (s.comp (dwR p q)) (ULift.up 1) := by
  change (zY X).X q ⟶ akY.{u} at phi
  unfold aMR
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [b7J, Finsupp.lsum_single]
  simp
  rfl
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory
open scoped BigOperators
universe u v
namespace Poincare.Topology
variable {X Y : Type u} [Qh X] [Qh Y]
  {I : Type v}
theorem nJR (f : C(X, Y)) (n : Nat)
    (c : (zY X).X n) :
    aCU Y n ((aju.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (aCU X n c) := by
  let EX := aCU X n
  let EY := aCU Y n
  let q := (aju.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = ako s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (b7J s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (ako s a) = ako (f.comp s) a :=
      congrArg (fun k => k a) (ekU s f)
    rw [hq, b7J, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec
theorem sml (U : I → Set X) {n : Nat}
    (s : C(anC n, X)) (hs : d2a U s)
    (a : ULift.{u} Int) : ako s a ∈ awu U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (awu U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
theorem sm0 (U : I → Set X) (n : Nat)
    (c : (zY X).X n)
    (hc : ∀ s ∈ (aCU X n c).support, d2a U s) :
    c ∈ awu U n := by
  rw [cFP n c]
  apply Submodule.sum_mem
  intro s hs
  exact sml U s (hc s hs) _
theorem aeVo (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : awu U n = ⊤ := by
  apply top_unique
  intro c _
  apply sm0 U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩
theorem smZ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (a8l U) := by
  have hdeg (n : Nat) : IsIso ((a8l U).f n) := by
    let : Mono ((a8l U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((a8l U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [aeVo U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _
theorem nJ0 (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((ahU A).f n).hom ≤ awu U n := by
  rintro _ ⟨c, rfl⟩
  apply sm0
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have jU := nJR v n c
  change aCU X n ((ahU A).f n c) = _ at jU
  rw [jU] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property
theorem g5q (A : Set X) {n : Nat}
    (s : C(anC n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    ako s a ∈ LinearMap.range ((ahU A).f n).hom := by
  classical
  apply (cd0 A n _).mpr
  rw [b7J]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs
theorem slF (A B : Set X) (n : Nat) :
    LinearMap.range ((ahU A).f n).hom ⊓
        LinearMap.range ((ahU B).f n).hom =
      LinearMap.range ((ahU (A ∩ B)).f n).hom := by
  ext c
  simp only [Submodule.mem_inf, cd0]
  constructor
  · rintro ⟨hA, hB⟩ s hs x hx
    exact ⟨hA s hs hx, hB s hs hx⟩
  · intro h
    exact ⟨fun s hs x hx => (h s hs hx).1, fun s hs x hx => (h s hs hx).2⟩
theorem slE (A B : Set X) (n : Nat)
    (c : (zY B).X n) :
    (ahU B).f n c ∈ LinearMap.range ((ahU A).f n).hom ↔
      c ∈ LinearMap.range
        ((ahU ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(anC n, B) → C(anC n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(anC n, X) => q z) h
  rw [cd0, cd0]
  have jU := nJR v n c
  change aCU X n ((ahU B).f n c) =
    Finsupp.mapDomain g (aCU B n c) at jU
  rw [jU]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (aCU B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (aCU B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩
theorem kEQ (A B : Set X) (n : Nat) :
    awu (fun b : Bool => if b then A else B) n =
      LinearMap.range ((ahU A).f n).hom ⊔
        LinearMap.range ((ahU B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (g5q B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (g5q A s.val hb _)
  · apply sup_le
    · exact nJ0 _ A true (fun _ h => h) n
    · exact nJ0 _ B false (fun _ h => h) n
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits
universe u
namespace Poincare.Topology
private def g5H :
    ModuleCat.of Int (Bool → ULift.{u} Int) ⟶ akY :=
  ModuleCat.ofHom
    ((LinearMap.proj false : (Bool → ULift.{u} Int) →ₗ[Int] ULift.{u} Int) +
      LinearMap.proj true)
private def aeUM : kernel g5H.{u} ≅ akY := by
  let e : LinearMap.ker g5H.{u}.hom ≃ₗ[Int] ULift.{u} Int :=
    { toFun := fun z => z.val false
      invFun := fun a => ⟨fun b => if b then -a else a, by
        change a + -a = 0
        exact add_neg_cancel a⟩
      left_inv := by
        intro z
        apply Subtype.ext
        funext b
        cases b
        · rfl
        · have hz : z.val false + z.val true = 0 := z.property
          have ht : z.val true = -z.val false := by
            simpa using congrArg (fun a => a - z.val false) hz
          exact ht.symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ModuleCat.kernelIsoKer g5H ≪≫ e.toModuleIso
def aeUN
    (X : Type u) [Qh X] (e : Ji X ≃ Bool) :
    kernel (bjZ X) ≅ akY := by
  classical
  let Q : Ji X → ModuleCat.{u} Int := fun _ => akY
  let eS : (∐ Q) ≅ ModuleCat.of Int (Ji X →₀ ULift.{u} Int) :=
    colimit.isoColimitCocone
      ⟨_, ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (Ji X)⟩
  let eF : ModuleCat.of Int (Ji X →₀ ULift.{u} Int) ≅
      ModuleCat.of Int (Bool → ULift.{u} Int) :=
    ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e).trans
      (Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)).toModuleIso
  let eH := (TopCat.of X).singularHomology₀Iso akY
  let E := eH ≪≫ eS ≪≫ eF
  have hsum : eS.hom ≫ eF.hom ≫ g5H = _root_.CategoryTheory.Limits.Sigma.desc (fun _ => 𝟙 akY) := by
    apply Sigma.hom_ext
    intro i
    have hi : Sigma.ι Q i ≫ eS.hom =
        ModuleCat.ofHom (Finsupp.lsingle i (R := Int) (M := ULift.{u} Int)) :=
      colimit.isoColimitCocone_ι_hom _ _
    rw [← Category.assoc, hi, Sigma.ι_desc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change ((Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)
        ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e) (Finsupp.single i a))) false +
      ((Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)
        ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e) (Finsupp.single i a))) true = a
    rw [Finsupp.domLCongr_single, Finsupp.linearEquivFunOnFinite_single]
    cases e i <;> simp
  have hE : bjZ X ≫ (Iso.refl akY).hom =
      E.hom ≫ g5H := by
    rw [Iso.refl_hom, Category.comp_id]
    change bjZ X = (eH.hom ≫ eS.hom ≫ eF.hom) ≫ g5H
    rw [Category.assoc, Category.assoc, hsum]
    exact ((TopCat.of X).singularHomology₀Iso_sigma_desc_id akY).symm
  exact kernel.mapIso _ _ E (Iso.refl _) hE ≪≫ aeUM
private def aeUO
    (X : Type u) [Qh X] [TotallyDisconnectedSpace X] :
    Ji X ≃ X where
  toFun := ZerothHomotopy.lift id (by
    intro x y p
    have h := TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1
    simpa using h)
  invFun := ZerothHomotopy.mk
  left_inv := by
    intro q
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q
    rfl
  right_inv := fun _ => rfl
private def aeUP : Metric.sphere (0 : Real) 1 ≃ Bool where
  toFun x := if x.val = 1 then true else false
  invFun b := ⟨if b then 1 else -1, by cases b <;> simp⟩
  left_inv x := by
    have hxnorm : |x.val| = 1 := by
      have hx : dist x.val (0 : Real) = 1 := x.property
      rw [Real.dist_eq, sub_zero] at hx
      exact hx
    have hx : x.val = 1 ∨ x.val = -1 := abs_eq_abs.mp (by simpa using hxnorm)
    apply Subtype.ext
    rcases hx with hx | hx <;> norm_num [hx]
  right_inv b := by cases b <;> norm_num
private def smO :
    Metric.sphere (0 : Qa Real (Fin 1)) 1 ≃ Bool := by
  let e := (OrthonormalBasis.singleton (Fin 1) Real).repr.symm
  let eS : Metric.sphere (0 : Qa Real (Fin 1)) 1 ≃ Metric.sphere (0 : Real) 1 :=
    e.toEquiv.subtypeEquiv (fun x => by
      simp only [Metric.mem_sphere, dist_zero_right]
      change (‖x‖ = 1) ↔ ‖e x‖ = 1
      rw [e.norm_map]
      rfl)
  exact eS.trans aeUP
def aeUQ :
    kernel (bjZ
      (Metric.sphere (0 : Qa Real (Fin 1)) 1)) ≅ akY := by
  let S := Metric.sphere (0 : Qa Real (Fin 1)) 1
  let : Finite S := Finite.of_equiv Bool smO.symm
  exact aeUN S
    ((aeUO S).trans smO)
end Poincare.Topology
end
end
section
open Set Filter ContinuousLinearMap MeasureTheory
open scoped Convolution NNReal ContDiff Topology
namespace Poincare
theorem ad5J
    {E : Type*} [Qd E] [Qp ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} {f : E → ℝ} {K : ℝ≥0} {C : ℝ}
    {x₀ : E} {r R : ℝ} (hrR : r < R)
    (hf : Qx K f (Metric.ball x₀ R))
    (aUd : ConcaveOn ℝ (Metric.ball x₀ R) (fun x => f x - C * ‖x‖ ^ 2 / 2))
    (v : ι → E → E) (lo hi : ι → E → ℝ)
    (hinc : ∀ i x, x ∈ Metric.ball x₀ r → ∀ y ∈ Metric.ball x₀ R,
      ∀ t : ℝ, 0 ≤ t → y + t • v i x ∈ Metric.ball x₀ R →
        t * lo i x ≤ f (y + t • v i x) - f y ∧
          f (y + t • v i x) - f y ≤ t * hi i x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E → ℝ, Qe ℝ ∞ u ∧ Qs K u ∧
      (∀ x ∈ Metric.ball x₀ R, dist (u x) (f x) ≤ ε) ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ w : E,
        fderiv ℝ (fderiv ℝ u) x w w ≤ C * ‖w‖ ^ 2) ∧
      ∀ i x, x ∈ Metric.ball x₀ r →
        lo i x ≤ fderiv ℝ u x (v i x) ∧ fderiv ℝ u x (v i x) ≤ hi i x := by
  borelize E
  let μ : Measure E := Measure.addHaar
  obtain ⟨F, hF, heq⟩ := hf.extend_real
  have hcF : ConcaveOn ℝ (Metric.ball x₀ R)
      (fun x => F x - C * ‖x‖ ^ 2 / 2) :=
    aUd.congr (fun x hx => congrArg (fun z => z - C * ‖x‖ ^ 2 / 2) (heq hx))
  let ρ : ℝ := min ((R - r) / 2) (ε / (K + 1))
  have hρ : 0 < ρ := lt_min (half_pos (sub_pos.mpr hrR))
    (div_pos hε (by positivity))
  have hρR : ρ ≤ (R - r) / 2 := min_le_left _ _
  let φ : ContDiffBump (0 : E) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let u := φ.normed μ ⋆[lsmul ℝ ℝ, μ] F
  have hu : Qe ℝ ∞ u := φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed hF.continuous.locallyIntegrable
  have iJ : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x ρ,
      dist y x₀ < r + ρ := by
    intro x hx y hy
    exact (dist_triangle y x x₀).trans_lt (by
      have := Metric.mem_ball.mp hx
      have := Metric.mem_ball.mp hy
      linarith)
  have nAK : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x ρ,
      y ∈ Metric.ball x₀ R := by
    intro x hx y hy
    exact (iJ x hx y hy).trans_le (by linarith)
  refine ⟨u, hu, f1Q μ hF φ, ?_, ?_, ?_⟩
  · intro x hx
    rw [heq hx]
    apply (kBG μ hF φ x).trans
    change (K : ℝ) * ρ ≤ ε
    have cQ : ρ ≤ ε / (K + 1) := min_le_right _ _
    have hbound := (le_div_iff₀ (show 0 < (K : ℝ) + 1 by positivity)).mp cQ
    nlinarith [K.coe_nonneg]
  · have hc : ConcaveOn ℝ (Metric.ball x₀ r) (fun x => u x - C * ‖x‖ ^ 2 / 2) := by
      apply r98 μ (convex_ball x₀ r)
        hF.continuous hcF φ
      intro z hz x hx
      apply nAK x hx
      simpa only [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left,
        norm_neg, sub_zero] using hz
    intro x hx w
    exact Analysis.r99
      Metric.isOpen_ball hu.contDiffOn hc hx w
  · intro i x hx
    let T : ℝ := (R - r) / (2 * (‖v i x‖ + 1))
    have hT : 0 < T := div_pos (sub_pos.mpr hrR) (by positivity)
    have hstep : ∀ t ∈ Ioo (0 : ℝ) T, ∀ y ∈ Metric.ball x ρ,
        ∀ w : E, ‖w‖ = ‖v i x‖ → y + t • w ∈ Metric.ball x₀ R := by
      intro t ht y hy w hw
      have htprod : t * (2 * (‖v i x‖ + 1)) < R - r :=
        (lt_div_iff₀ (by positivity)).mp ht.2
      have hn : ‖t • w‖ = t * ‖v i x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hw]
      have hdist : dist (y + t • w) x₀ ≤ dist y x₀ + ‖t • w‖ := by
        simpa only [dist_eq_norm, add_sub_right_comm] using
          norm_add_le (y - x₀) (t • w)
      have afGi := iJ x hx y hy
      rw [Metric.mem_ball]
      rw [hn] at hdist
      nlinarith [norm_nonneg (v i x)]
    have j4 : fderiv ℝ u x (v i x) ≤ hi i x := by
      apply sad μ hF.continuous φ hT
      intro t ht y hy
      have hyR := nAK x hx y hy
      have hzR := hstep t ht y hy (v i x) rfl
      simpa only [heq hyR, heq hzR] using (hinc i x hx y hyR t ht.1.le hzR).2
    have jG : fderiv ℝ u x (-v i x) ≤ -lo i x := by
      apply sad μ hF.continuous φ hT
      intro t ht y hy
      have hyR := nAK x hx y hy
      have hzR := hstep t ht y hy (-v i x) (norm_neg _)
      have hz : y + t • (-v i x) + t • v i x = y := by
        simp only [smul_neg]
        abel
      have hb := (hinc i x hx (y + t • (-v i x)) hzR t ht.1.le
        (by simpa only [hz] using hyR)).1
      rw [hz] at hb
      rw [← heq hyR, ← heq hzR]
      nlinarith
    rw [map_neg] at jG
    exact ⟨by linarith, j4⟩
theorem ad5K
    {E : Type*} [Qd E] [Qp ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} {f : E → ℝ} {K : ℝ≥0} {C : ℝ}
    {x₀ : E} {r R : ℝ} (hrR : r < R)
    (hf : Qx K f (Metric.ball x₀ R))
    (aUd : ConcaveOn ℝ (Metric.ball x₀ R) (fun x => f x - C * ‖x‖ ^ 2 / 2))
    (v : ι → E → E) (lo hi : ι → E → ℝ)
    (hsupport : ∀ i x, x ∈ Metric.ball x₀ r → ∀ y ∈ Metric.ball x₀ R,
      ∃ g : E → ℝ, Qt ℝ g y ∧ g y = f y ∧
        (∀ᶠ z in 𝓝 y, f z ≤ g z) ∧
        lo i x ≤ fderiv ℝ g y (v i x) ∧ fderiv ℝ g y (v i x) ≤ hi i x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E → ℝ, Qe ℝ ∞ u ∧ Qs K u ∧
      (∀ x ∈ Metric.ball x₀ R, dist (u x) (f x) ≤ ε) ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ w : E,
        fderiv ℝ (fderiv ℝ u) x w w ≤ C * ‖w‖ ^ 2) ∧
      ∀ i x, x ∈ Metric.ball x₀ r →
        lo i x ≤ fderiv ℝ u x (v i x) ∧ fderiv ℝ u x (v i x) ≤ hi i x := by
  apply ad5J hrR hf aUd
    v lo hi ?_ hε
  intro i x hx y hy t ht hz
  exact Analysis.ad5L
    (convex_ball x₀ R) hf.continuousOn (hsupport i x hx) hy ht hz
theorem tqy
    {E : Type*} [Qd E] [Qp ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} {f : E → ℝ} {K : ℝ≥0} {C L η : ℝ}
    {x₀ : E} {r R : ℝ} (hrR : r < R)
    (hf : Qx K f (Metric.ball x₀ R))
    (aUd : ConcaveOn ℝ (Metric.ball x₀ R) (fun x => f x - C * ‖x‖ ^ 2 / 2))
    (v : ι → E → E) (B : ι → ℝ) (hL : 0 ≤ L)
    (be4 : ∀ i x, x ∈ Metric.ball x₀ r → ∀ y ∈ Metric.ball x₀ R,
      ‖v i x - v i y‖ ≤ η)
    (hsupport : ∀ i y, y ∈ Metric.ball x₀ R →
      ∃ g : E → ℝ, Qt ℝ g y ∧ g y = f y ∧
        (∀ᶠ z in 𝓝 y, f z ≤ g z) ∧ ‖fderiv ℝ g y‖ ≤ L ∧
        |fderiv ℝ g y (v i y)| ≤ B i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E → ℝ, Qe ℝ ∞ u ∧ Qs K u ∧
      (∀ x ∈ Metric.ball x₀ R, dist (u x) (f x) ≤ ε) ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ w : E,
        fderiv ℝ (fderiv ℝ u) x w w ≤ C * ‖w‖ ^ 2) ∧
      ∀ i x, x ∈ Metric.ball x₀ r →
        |fderiv ℝ u x (v i x)| ≤ B i + L * η := by
  have nT : ∀ i x, x ∈ Metric.ball x₀ r → ∀ y ∈ Metric.ball x₀ R,
      ∃ g : E → ℝ, Qt ℝ g y ∧ g y = f y ∧
        (∀ᶠ z in 𝓝 y, f z ≤ g z) ∧
        -(B i + L * η) ≤ fderiv ℝ g y (v i x) ∧
          fderiv ℝ g y (v i x) ≤ B i + L * η := by
    intro i x hx y hy
    obtain ⟨g, hg, heq, arJ, hnorm, hbound⟩ := hsupport i y hy
    refine ⟨g, hg, heq, arJ, ?_⟩
    apply abs_le.mp
    calc
      |fderiv ℝ g y (v i x)| =
          |fderiv ℝ g y (v i y) + fderiv ℝ g y (v i x - v i y)| := by
        congr 1
        rw [map_sub]
        ring
      _ ≤ |fderiv ℝ g y (v i y)| + |fderiv ℝ g y (v i x - v i y)| := abs_add_le _ _
      _ ≤ B i + L * η := add_le_add hbound (by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ g y).le_opNorm _).trans
          (mul_le_mul hnorm (be4 i x hx y hy) (norm_nonneg _) hL))
  obtain ⟨u, hu, zO, zL, aze, hdir⟩ :=
    ad5K hrR hf aUd v
      (fun i _ => -(B i + L * η)) (fun i _ => B i + L * η) nT hε
  exact ⟨u, hu, zO, zL, aze, fun i x hx => abs_le.mpr (hdir i x hx)⟩
end Poincare
end
section
open Set
open scoped ContDiff
namespace Poincare
noncomputable def bH7 (δ : ℝ) (hδ : 0 < δ) :
    (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ
  | 0, f => f 0
  | n + 1, f => bH8 δ hδ (f 0) (bH7 δ hδ n (Fin.tail f))
theorem jnh (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (f : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : bH7 δ hδ n f ≤ f i := by
  induction n with
  | zero => simp only [bH7, Fin.fin_one_eq_zero i, le_refl]
  | succ n ih =>
    have h := ad5B δ hδ (f 0) (bH7 δ hδ n (Fin.tail f))
    refine Fin.cases (h.trans (min_le_left _ _)) (fun i => ?_) i
    exact h.trans ((min_le_right _ _).trans (ih (Fin.tail f) i))
theorem n9W (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (f : Fin (n + 1) → ℝ) {c : ℝ} (hc : ∀ i, c ≤ f i) :
    c - n * δ / 2 ≤ bH7 δ hδ n f := by
  induction n with
  | zero => simpa only [bH7, Nat.cast_zero, zero_mul, zero_div, sub_zero] using hc 0
  | succ n ih =>
    have htail := ih (Fin.tail f) (fun i => hc i.succ)
    have hhead : c - n * δ / 2 ≤ f 0 := by
      have hn : 0 ≤ (n : ℝ) * δ / 2 := by positivity
      linarith [hc 0]
    have hm := le_min hhead htail
    have hs := nAJ δ hδ (f 0)
      (bH7 δ hδ n (Fin.tail f))
    change c - (n + 1 : ℕ) * δ / 2 ≤ _
    push_cast
    change c - ((n : ℝ) + 1) * δ / 2 ≤
      bH8 δ hδ (f 0) (bH7 δ hδ n (Fin.tail f))
    linarith
end Poincare
end
section
noncomputable section
open Set
open scoped ContDiff
namespace Poincare.Analysis.Calculus.Morse
private abbrev E2 := Qa Real (Fin 2)
theorem qvi
    {u w : E2 → Real} {U : Set E2} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hu : Qg Real ∞ u U) (hw : Qg Real ∞ w U)
    (hu0 : u 0 ≠ 0) (hw0 : w 0 ≠ 0) :
    ∃ e : Qo E2 E2,
      0 ∈ e.source ∧ e 0 = 0 ∧ MapsTo e e.source U ∧
      Qg Real ∞ e e.source ∧ Qg Real ∞ e.symm e.target ∧
      ∀ x ∈ e.source, u (e x) * e x 0 = x 0 ∧ w (e x) * e x 1 = x 1 := by
  let C : E2 ≃L[Real] Real × Real :=
    (EuclideanSpace.equiv (Fin 2) Real).trans
      (LinearEquiv.finTwoArrow Real Real).toContinuousLinearEquiv
  have hC (x : E2) : C x = (x 0, x 1) := rfl
  have hC0 (x : Real × Real) : C.symm x 0 = x.1 := rfl
  have hC1 (x : Real × Real) : C.symm x 1 = x.2 := rfl
  let V := C.symm ⁻¹' U
  have hV : IsOpen V := hU.preimage C.symm.continuous
  have h0V : (0 : Real × Real) ∈ V := by simpa [V] using h0
  have huV : Qg Real ∞ (u ∘ C.symm) V :=
    hu.comp C.symm.contDiff.contDiffOn (fun _ hx => hx)
  have hwV : Qg Real ∞ (w ∘ C.symm) V :=
    hw.comp C.symm.contDiff.contDiffOn (fun _ hx => hx)
  obtain ⟨Q, hQ0, hQzero, hQV, muo, hQ, hQi⟩ :=
    mup hV h0V huV (contDiffOn_const (c := (0 : Real))) hwV
      (by simpa using hu0) (by simpa using hw0)
  have h0t : (0 : Real × Real) ∈ Q.target := hQzero ▸ Q.map_source hQ0
  have iIT : Q.symm 0 = 0 := by
    calc
      Q.symm 0 = Q.symm (Q 0) := by rw [hQzero]
      _ = 0 := Q.left_inv hQ0
  let e := (C.toHomeomorph.toOpenPartialHomeomorph.trans Q.symm).trans
    C.symm.toHomeomorph.toOpenPartialHomeomorph
  have he (x : E2) : e x = C.symm (Q.symm (C x)) := rfl
  have hei (x : E2) : e.symm x = C.symm (Q (C x)) := rfl
  have hes : ∀ x ∈ e.source, C x ∈ Q.target := fun _ hx => hx.1.2
  have het : ∀ x ∈ e.target, C x ∈ Q.source := fun _ hx => hx.2.1
  refine ⟨e, ⟨⟨mem_univ _, by simpa using h0t⟩, mem_univ _⟩,
    by simp [he, iIT], (fun x hx => hQV (Q.map_target (hes x hx))), ?_, ?_, ?_⟩
  · exact C.symm.contDiff.contDiffOn.comp
      (hQi.comp C.contDiff.contDiffOn (fun x hx => hes x hx)) (fun _ _ => mem_univ _)
  · exact C.symm.contDiff.contDiffOn.comp
      (hQ.comp C.contDiff.contDiffOn (fun x hx => het x hx)) (fun _ _ => mem_univ _)
  · intro x hx
    have h := Q.right_inv (hes x hx)
    rw [muo] at h
    constructor
    · simpa [hC, he, hC0, eAk] using congrArg Prod.fst h
    · simpa [hC, he, hC1, eAk] using congrArg Prod.snd h
end Poincare.Analysis.Calculus.Morse
end
end
section
set_option autoImplicit true
noncomputable section
open Set Module
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus.Morse
private theorem aeLN
    {E : Type} [Qd E] [Qk ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : E)
    (hsymm : B u v = B v u) (x y : ℝ) :
    B (x • u + y • v) (x • u + y • v) =
      B u u * x ^ 2 + 2 * B u v * x * y + B v v * y ^ 2 := by
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [← hsymm]
  ring
theorem zIi
    {f : Qa ℝ (Fin 2) → ℝ} (hf : Qe ℝ ∞ f)
    (aqb : fderiv ℝ f 0 = 0)
    (hH : Function.Bijective (fderiv ℝ (fderiv ℝ f) 0)) :
    ∃ (e : Qo (Qa ℝ (Fin 2))
        (Qa ℝ (Fin 2))) (σ : Fin 2 → ℝ),
      (∀ i, σ i = -1 ∨ σ i = 1) ∧
      (0 : Qa ℝ (Fin 2)) ∈ e.source ∧ e 0 = 0 ∧
      Qg ℝ ∞ e e.source ∧ Qg ℝ ∞ e.symm e.target ∧
      ∀ x ∈ e.source, f (e x) = f 0 + ∑ i : Fin 2, σ i * x i ^ 2 := by
  let B := dLH f
  let L := (B 0).toBilinForm
  have hsymm : LinearMap.IsSymm L := ⟨fun v w => sjg hf 0 v w⟩
  have hsep : L.SeparatingLeft := by
    intro x hx
    apply hH.1
    ext y
    have hxy := hx y
    change dLH f 0 x y = 0 at hxy
    rw [aeLO] at hxy
    simp only [smul_apply, smul_eq_mul] at hxy
    simp only [map_zero, zero_apply]
    linarith
  obtain ⟨v, hv⟩ : ∃ v : Basis (Fin 2) ℝ (Qa ℝ (Fin 2)),
      L.IsOrthoᵢ v := by
    have h := LinearMap.BilinForm.exists_orthogonal_basis hsymm
    have hfin : finrank ℝ (Qa ℝ (Fin 2)) = 2 := by
      simp
    rw [hfin] at h
    exact h
  have kqv := hv.not_isOrtho_basis_self_of_separatingLeft hsep
  let A : (ℝ × ℝ) ≃L[ℝ] Qa ℝ (Fin 2) :=
    ((LinearEquiv.finTwoArrow ℝ ℝ).symm.trans v.equivFun.symm).toContinuousLinearEquiv
  have hA (x : ℝ × ℝ) : A x = x.1 • v 0 + x.2 • v 1 := by
    simp [A, Basis.equivFun_symm_apply, Fin.sum_univ_two, LinearEquiv.finTwoArrow,
      finTwoArrowEquiv]
  let a : ℝ × ℝ → ℝ := fun x => B (A x) (v 0) (v 0)
  let b : ℝ × ℝ → ℝ := fun x => B (A x) (v 0) (v 1)
  let c : ℝ × ℝ → ℝ := fun x => B (A x) (v 1) (v 1)
  have hB : Qe ℝ ∞ (fun x => B (A x)) :=
    (aeLP hf).comp A.contDiff
  have ha : Qe ℝ ∞ a := (hB.clm_apply contDiff_const).clm_apply contDiff_const
  have hb : Qe ℝ ∞ b := (hB.clm_apply contDiff_const).clm_apply contDiff_const
  have hc : Qe ℝ ∞ c := (hB.clm_apply contDiff_const).clm_apply contDiff_const
  have ha0 : a 0 ≠ 0 := by simpa [a, L] using kqv 0
  have hb0 : b 0 = 0 := by simpa [b, L] using hv (by decide : (0 : Fin 2) ≠ 1)
  have hc0 : c 0 ≠ 0 := by simpa [c, L] using kqv 1
  have hd0 : c 0 - b 0 ^ 2 / a 0 ≠ 0 := by simpa [hb0] using hc0
  have hfA (x : ℝ × ℝ) : f (A x) = f 0 +
      (a x * x.1 ^ 2 + 2 * b x * x.1 * x.2 + c x * x.2 ^ 2) := by
    rw [aeLQ hf aqb (A x)]
    congr 1
    change B (A x) (A x) (A x) = _
    conv_lhs => arg 2; rw [hA]
    conv_lhs => arg 1; arg 2; rw [hA]
    exact aeLN (B (A x)) (v 0) (v 1)
      (sjg hf (A x) (v 0) (v 1)) x.1 x.2
  obtain ⟨e, s, t, hs, ht, he0, as4, he, hei, zF⟩ :=
    aeLR ha hb hc ha0 hd0
  let C : Qa ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans
      (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv
  have hC (x : Qa ℝ (Fin 2)) : C x = (x 0, x 1) := rfl
  let q := (C.toHomeomorph.toOpenPartialHomeomorph.trans e).trans
    A.toHomeomorph.toOpenPartialHomeomorph
  have hq (x : Qa ℝ (Fin 2)) : q x = A (e (C x)) := rfl
  have hqs : ∀ x ∈ q.source, C x ∈ e.source := fun x hx => hx.1.2
  refine ⟨q, ![s, t], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hs, ht]
  · exact ⟨⟨mem_univ _, by simpa using he0⟩, mem_univ _⟩
  · simp [hq, as4]
  · exact A.contDiff.contDiffOn.comp
      (he.comp C.contDiff.contDiffOn (fun x hx => hqs x hx)) (fun _ _ => mem_univ _)
  · exact C.symm.contDiff.contDiffOn.comp
      (hei.comp A.symm.contDiff.contDiffOn (fun x hx => hx.2.1)) (fun _ _ => mem_univ _)
  · intro x hx
    rw [hq, hfA, zF (C x) (hqs x hx)]
    simp [Fin.sum_univ_two, hC]
end Poincare.Analysis.Calculus.Morse
end
end
section
set_option autoImplicit true
open MeasureTheory Set Function
open scoped ContDiff Topology
universe u
namespace Poincare.Analysis
theorem sqC
    {E : Type u} [Qd E] [Qk ℝ E]
    [FiniteDimensional ℝ E] {V : Set E} (hV : IsOpen V)
    {f : E → ℝ} (hf : Qg ℝ ∞ f V) :
    volume (f '' {x | x ∈ V ∧ fderiv ℝ f x = 0}) = 0 := by
  classical
  have aeLW {E : Type u} [Qh E] [SecondCountableTopology E]
      (f : E → ℝ) (s : Set E)
      (h : ∀ x ∈ s, ∃ t ∈ nhdsWithin x s, volume (f '' t) = 0) :
      volume (f '' s) = 0 := by
    apply (IsLindelof.of_coe (s := s)).induction_on
      (p := fun t => volume (f '' t) = 0)
    · intro s t hst ht
      exact measure_mono_null (image_mono hst) ht
    · intro S hS hzero
      rw [image_sUnion, measure_sUnion_null_iff (hS.image _)]
      rintro _ ⟨s, hs, rfl⟩
      exact hzero s hs
    · exact h
  induction hm : Module.finrank ℝ E using Nat.strong_induction_on generalizing E with
  | h m ih =>
    let C : ℕ → Set E := fun k =>
      {x | x ∈ V ∧ fderiv ℝ f x = 0 ∧
        ∀ j, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0}
    have aeLX (k : ℕ) (hk : 1 ≤ k) : volume (f '' (C k \ C (k + 1))) = 0 := by
      apply aeLW f
      intro a ha
      have haV : a ∈ V := ha.1.1
      have hka : iteratedFDeriv ℝ k f a = 0 := ha.1.2.2 k hk le_rfl
      have hnext : iteratedFDeriv ℝ (k + 1) f a ≠ 0 := by
        intro hz
        apply ha.2
        refine ⟨haV, ha.1.2.1, ?_⟩
        intro j hj hjk
        by_cases he : j = k + 1
        · subst j
          exact hz
        · exact ha.1.2.2 j hj (by omega)
      obtain ⟨g, hg, hga, hreg, aLD⟩ :=
        aeLY hV hf haV hka hnext
      obtain ⟨W, U, p, q, hW, haW, hWV, hU, h0U, hp, hq, hp0,
        hbij, hqp, hpq, hfp, aFj⟩ :=
        aeLZ hV hf hg haV hga hreg
      let F := (fderiv ℝ g a).ker
      have dEB : (fderiv ℝ g a).toLinearMap ≠ 0 := by
        intro hz
        obtain ⟨v, hv⟩ := hreg 1
        change (fderiv ℝ g a).toLinearMap v = 1 at hv
        simp [hz] at hv
      have hdim : Module.finrank ℝ F < m := by
        have hd := Module.Dual.finrank_ker_add_one_of_ne_zero dEB
        change Module.finrank ℝ F + 1 = Module.finrank ℝ E at hd
        omega
      have bZF : volume ((f ∘ p) ''
          {u | u ∈ U ∧ fderiv ℝ (f ∘ p) u = 0}) = 0 :=
        ih (Module.finrank ℝ F) hdim hU hfp rfl
      refine ⟨W ∩ (C k \ C (k + 1)),
        Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds haW)) self_mem_nhdsWithin, ?_⟩
      apply measure_mono_null _ bZF
      rintro _ ⟨x, ⟨hxW, hxC, aPb⟩, rfl⟩
      have hgx : g x = 0 := aLD x (hxC.2.2 k hk le_rfl)
      obtain ⟨u, hu, hpu⟩ := hbij.surjOn ⟨hxW, hgx⟩
      refine ⟨u, ⟨hu, aFj u hu ?_⟩, ?_⟩
      · simpa [hpu] using hxC.2.1
      · exact congrArg f hpu
    have hbase : volume (f '' C (m + 1)) = 0 := by
      have hsubset : C (m + 1) ⊆ {x | x ∈ V ∧ ∀ k, 1 ≤ k → k ≤ m + 1 →
          iteratedFDeriv ℝ k f x = 0} := by
        intro x hx
        exact ⟨hx.1, hx.2.2⟩
      exact measure_mono_null (image_mono hsubset)
        (aeL0 hV hf (n := m + 1) (by omega))
    have descending (j : ℕ) (hj : j ≤ m) : volume (f '' C (m + 1 - j)) = 0 := by
      induction j with
      | zero => simpa using hbase
      | succ j hind =>
        have hk : 1 ≤ m + 1 - (j + 1) := by omega
        have aeH := hind (by omega)
        apply measure_mono_null (image_mono (s := C (m + 1 - (j + 1)))
          (t := (C (m + 1 - (j + 1)) \ C (m + 1 - j)) ∪ C (m + 1 - j))
          (fun x hx => by
            by_cases hn : x ∈ C (m + 1 - j)
            · exact Or.inr hn
            · exact Or.inl ⟨hx, hn⟩))
        rw [image_union]
        apply measure_union_null _ aeH
        have he : m + 1 - j = (m + 1 - (j + 1)) + 1 := by omega
        rw [he]
        exact aeLX _ hk
    have hC1 : C 1 = {x | x ∈ V ∧ fderiv ℝ f x = 0} := by
      ext x
      constructor
      · exact fun hx => ⟨hx.1, hx.2.1⟩
      · intro hx
        refine ⟨hx.1, hx.2, ?_⟩
        intro j hj hj1
        have afKW : j = 1 := by omega
        subst j
        ext v
        simp [iteratedFDeriv_one_apply, hx.2]
    simpa [hC1] using descending m le_rfl
end Poincare.Analysis
end
section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
private theorem ckD
    {E F : Type*} [Qd E] [Qk ℝ E]
    [Qd F] [Qk ℝ F] [LocallyCompactSpace E]
    {U : Set E} (hU : IsOpen U) {fseq : ℕ → E → F} {f : E → F}
    (nQ : ∀ K, Qn K → K ⊆ U →
      Qy (fun k => iteratedFDeriv ℝ 0 (fseq k))
        (iteratedFDeriv ℝ 0 f) atTop K) :
    TendstoLocallyUniformlyOn fseq f atTop U := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
  intro K hKU hK
  simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
    (ContinuousMultilinearMap.uniformContinuous_eval_const (0 : Fin 0 → E)).comp_tendstoUniformlyOn
      (nQ K hK hKU)
theorem gp3
    {d : ℕ} {E : Type*} [Qd E] [Qk ℝ E]
    [FiniteDimensional ℝ E]
    {Ω : Set (Qa ℝ (Fin d))}
    {f : ℕ → Qa ℝ (Fin d) → E}
    {F : Qa ℝ (Fin d) → E}
    (hpoint : ∀ x ∈ Ω, Tendsto (fun k => f k x) atTop (𝓝 (F x)))
    (hlocal : ∀ x ∈ Ω, ∃ V : Set (Qa ℝ (Fin d)),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ∀ᶠ k in atTop, Qg ℝ ∞ (f k) V)
    (hbound : ax4 Ω f) :
    Qg ℝ ∞ F Ω := by
  intro x hx
  obtain ⟨V, hV, hxV, hVΩ, bhe⟩ := hlocal x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp bhe
  obtain ⟨S⟩ := gF3 hV (fun k => f (k + N))
    (fun k => hN (k + N) (Nat.le_add_left N k)) (by
      intro K hK hKV m
      obtain ⟨B, hB⟩ := hbound K hK (hKV.trans hVΩ) m
      exact ⟨B, (tendsto_add_atTop_nat N).eventually hB⟩)
  have hzero := ckD hV
    (fun K hK hKV => S.fl5 0 K hK hKV)
  have heq : EqOn F S.limit V := by
    intro y hy
    exact tendsto_nhds_unique
      ((hpoint y (hVΩ hy)).comp
        ((tendsto_add_atTop_nat N).comp S.ahP.tendsto_atTop))
      (hzero.tendsto_at hy)
  exact (((S.jQj.congr heq) x hxV).contDiffAt
    (hV.mem_nhds hxV)).contDiffWithinAt
theorem qko
    {d : ℕ} {E : Type*} [Qd E] [Qk ℝ E]
    [FiniteDimensional ℝ E]
    {Ω : Set (Qa ℝ (Fin d))}
    {f : ℕ → Qa ℝ (Fin d) → E}
    {F : Qa ℝ (Fin d) → E}
    (hpoint : ∀ x ∈ Ω, Tendsto (fun k => f k x) atTop (𝓝 (F x)))
    (hlocal : ∀ x ∈ Ω, ∃ V : Set (Qa ℝ (Fin d)),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ∀ᶠ k in atTop, Qg ℝ ∞ (f k) V)
    (hbound : ax4 Ω f)
    (m : ℕ) {x : Qa ℝ (Fin d)} (hx : x ∈ Ω) :
    Tendsto (fun k => iteratedFDeriv ℝ m (f k) x) atTop
      (𝓝 (iteratedFDeriv ℝ m F x)) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨V, hV, hxV, hVΩ, bhe⟩ := hlocal x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hns.eventually bhe)
  have htail := hns.comp (tendsto_add_atTop_nat N)
  obtain ⟨S⟩ := gF3 hV (fun k => f (ns (k + N)))
    (fun k => hN (k + N) (Nat.le_add_left N k)) (by
      intro K hK hKV l
      obtain ⟨B, hB⟩ := hbound K hK (hKV.trans hVΩ) l
      exact ⟨B, htail.eventually hB⟩)
  have hzero := ckD hV
    (fun K hK hKV => S.fl5 0 K hK hKV)
  have heq : EqOn S.limit F V := by
    intro y hy
    exact tendsto_nhds_unique (hzero.tendsto_at hy)
      ((hpoint y (hVΩ hy)).comp (htail.comp S.ahP.tendsto_atTop))
  have iJ : S.limit =ᶠ[𝓝 x] F := by
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact heq hy
  refine ⟨fun k => S.subsequence k + N, ?_⟩
  have nQ := (S.fl5 m {x} (isCompact_singleton)
    (singleton_subset_iff.mpr hxV)).tendsto_at (mem_singleton x)
  exact (iJ.iteratedFDeriv ℝ m).self_of_nhds ▸ nQ
theorem fTP
    {d : ℕ} {E : Type*} [Qd E] [Qk ℝ E]
    [FiniteDimensional ℝ E]
    {Ω : Set (Qa ℝ (Fin d))} (hΩ : IsOpen Ω)
    {f : ℕ → Qa ℝ (Fin d) → E}
    {F : Qa ℝ (Fin d) → E}
    (hpoint : ∀ x ∈ Ω, Tendsto (fun k => f k x) atTop (𝓝 (F x)))
    (hsmooth : ∀ᶠ k in atTop, Qg ℝ ∞ (f k) Ω)
    (hbound : ax4 Ω f)
    (m : ℕ) {K : Set (Qa ℝ (Fin d))} (hK : Qn K) (hKΩ : K ⊆ Ω) :
    Qy (fun k => iteratedFDeriv ℝ m (f k)) (iteratedFDeriv ℝ m F) atTop K := by
  let fs := fun k => UniformFun.ofFun (fun x : K => iteratedFDeriv ℝ m (f k) x)
  let Fs := UniformFun.ofFun (fun x : K => iteratedFDeriv ℝ m F x)
  have ht : Tendsto fs atTop (𝓝 Fs) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hns.eventually hsmooth)
    have htail := hns.comp (tendsto_add_atTop_nat N)
    obtain ⟨S⟩ := gF3 hΩ (fun k => f (ns (k + N)))
      (fun k => hN (k + N) (Nat.le_add_left N k)) (by
        intro A hA hAΩ l
        obtain ⟨B, hB⟩ := hbound A hA hAΩ l
        exact ⟨B, htail.eventually hB⟩)
    have hzero := ckD hΩ
      (fun A hA hAΩ => S.fl5 0 A hA hAΩ)
    have heq : EqOn S.limit F Ω := by
      intro x hx
      exact tendsto_nhds_unique (hzero.tendsto_at hx)
        ((hpoint x hx).comp (htail.comp S.ahP.tendsto_atTop))
    have cZt : EqOn (iteratedFDeriv ℝ m S.limit) (iteratedFDeriv ℝ m F) K := by
      intro x hx
      have iJ : S.limit =ᶠ[𝓝 x] F := by
        filter_upwards [hΩ.mem_nhds (hKΩ hx)] with y hy
        exact heq hy
      exact (iJ.iteratedFDeriv ℝ m).self_of_nhds
    refine ⟨fun k => S.subsequence k + N, UniformFun.tendsto_iff_tendstoUniformly.mpr ?_⟩
    exact tendstoUniformlyOn_iff_restrict.mp
      ((S.fl5 m K hK hKΩ).congr_right cZt)
  exact tendstoUniformlyOn_iff_restrict.mpr (UniformFun.tendsto_iff_tendstoUniformly.mp ht)
theorem gK8
    {d : ℕ} {E : Type*} [Qd E] [Qk ℝ E]
    [FiniteDimensional ℝ E]
    {Ω : Set (Qa ℝ (Fin d))}
    {f : ℕ → Qa ℝ (Fin d) → E}
    {F : Qa ℝ (Fin d) → E}
    (hpoint : ∀ x ∈ Ω, Tendsto (fun k => f k x) atTop (𝓝 (F x)))
    (hlocal : ∀ x ∈ Ω, ∃ V : Set (Qa ℝ (Fin d)),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ∀ᶠ k in atTop, Qg ℝ ∞ (f k) V)
    (hbound : ax4 Ω f) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun k => iteratedFDeriv ℝ m (f k))
      (iteratedFDeriv ℝ m F) atTop Ω := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro x hx
  obtain ⟨V, hV, hxV, hVΩ, bhe⟩ := hlocal x hx
  obtain ⟨K, ⟨hKn, hK⟩, hKV⟩ := (compact_basis_nhds x).mem_iff.mp (hV.mem_nhds hxV)
  refine ⟨K, nhdsWithin_le_nhds hKn, ?_⟩
  exact fTP hV
    (fun y hy => hpoint y (hVΩ hy)) bhe
    (fun A hA hAV l => hbound A hA (hAV.trans hVΩ) l) m hK hKV
theorem qkp
    {d : ℕ} {Ω : Set (Qa ℝ (Fin d))}
    {f : ℕ → Qa ℝ (Fin d) → Qa ℝ (Fin d)}
    (hpoint : ∀ x ∈ Ω, Tendsto (fun k => f k x) atTop (𝓝 x))
    (hlocal : ∀ x ∈ Ω, ∃ V : Set (Qa ℝ (Fin d)),
      IsOpen V ∧ x ∈ V ∧ ∀ᶠ k in atTop, Qg ℝ ∞ (f k) V)
    (hbound : ax4 Ω f)
    {χ : Qa ℝ (Fin d) → ℝ} (hχ : Qe ℝ ∞ χ)
    (hχc : Qb χ) (hχΩ : tsupport χ ⊆ Ω)
    (m : ℕ) {K : Set (Qa ℝ (Fin d))} (hK : Qn K) :
    Qy (fun k => iteratedFDeriv ℝ m
      (fun x => x + χ x • (f k x - x))) (iteratedFDeriv ℝ m id) atTop K := by
  have hs : ∀ᶠ k in atTop, Qe ℝ ∞ (fun x => x + χ x • (f k x - x)) :=
    (gjA hχc.isCompact hχΩ hlocal).mono
      (fun _ hk => nIC hχ hk)
  apply fTP isOpen_univ
    (fun x _ => ?_) (hs.mono fun _ hk => hk.contDiffOn)
    (hbound.aeLt hlocal hχ hχΩ) m hK (subset_univ K)
  by_cases hx : x ∈ tsupport χ
  · simpa only [sub_self, smul_zero, add_zero, id_eq] using
      (((hpoint x (hχΩ hx)).sub_const x).const_smul (χ x)).const_add x
  · have hz : χ x = 0 := Function.notMem_support.mp (fun h => hx (subset_tsupport χ h))
    simpa only [hz, zero_smul, add_zero, id_eq] using
      (tendsto_const_nhds (x := x) (f := (atTop : Filter ℕ)))
theorem mnu
    {d : ℕ} {U V : Set (Qa ℝ (Fin d))} (hU : IsOpen U) (hV : IsOpen V)
    {f g : ℕ → Qa ℝ (Fin d) → Qa ℝ (Fin d)}
    {F G : Qa ℝ (Fin d) → Qa ℝ (Fin d)}
    (hF : Qg ℝ ∞ F U) (hG : Qg ℝ ∞ G V) (hGU : MapsTo G V U)
    (bmT : ∀ x ∈ U, ∃ W : Set (Qa ℝ (Fin d)), IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (f k) W)
    (bMm : ∀ x ∈ V, ∃ W : Set (Qa ℝ (Fin d)), IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (g k) W)
    (aO6 : ∀ m K, Qn K → K ⊆ U → Qy
      (fun k => iteratedFDeriv ℝ m (f k)) (iteratedFDeriv ℝ m F) atTop K)
    (bq4 : ∀ m K, Qn K → K ⊆ V → Qy
      (fun k => iteratedFDeriv ℝ m (g k)) (iteratedFDeriv ℝ m G) atTop K)
    (m : ℕ) {K : Set (Qa ℝ (Fin d))} (hK : Qn K) (hKV : K ⊆ V) :
    Qy (fun k => iteratedFDeriv ℝ m (f k ∘ g k))
      (iteratedFDeriv ℝ m (F ∘ G)) atTop K := by
  have dL2 := ckD hU (aO6 0)
  have eMG := ckD hV (bq4 0)
  have hgc (C : Set (Qa ℝ (Fin d))) (hC : Qn C) (hCV : C ⊆ V) :
      Qy g G atTop C :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hC).mp (eMG.mono hCV)
  have hbound := (eaI hU hF aO6).comp hU
    (eaI hV hG bq4) hG.continuousOn hGU
    hgc bmT bMm
  have hpoint (x : Qa ℝ (Fin d)) (hx : x ∈ V) :
      Tendsto (fun k => (f k ∘ g k) x) atTop (𝓝 ((F ∘ G) x)) :=
    dL2.tendsto_comp (hF.continuousOn _ (hGU hx)) (hGU hx)
      (tendsto_nhdsWithin_iff.mpr ⟨eMG.tendsto_at hx,
        (eMG.tendsto_at hx).eventually (hU.mem_nhds (hGU hx))⟩)
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    ((gK8 hpoint
      (qkK hU hV hG.continuousOn hGU hgc bmT bMm)
      hbound m).mono hKV)
end Poincare.Analysis.Calculus
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise
namespace Poincare.Analysis.Sobolev
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
noncomputable def oI (i : Fin d) (h : ℝ) (v : E → ℝ) : E → ℝ :=
  fun x =>
    if h = 0 then 0 else
      (v (x + h • EuclideanSpace.single i 1) - v x) / h
noncomputable def translate (i : Fin d) (h : ℝ) (v : E → ℝ) : E → ℝ :=
  fun x => v (x + h • EuclideanSpace.single i 1)
omit [NeZero d] in
@[simp] lemma afIg (i : Fin d) (v : E → ℝ) :
    translate i 0 v = v := by
  ext x
  simp [translate]
omit [NeZero d] in
@[simp] lemma dkv (i : Fin d) (v : E → ℝ) :
    oI i 0 v = 0 := by
  ext x
  simp [oI]
omit [NeZero d] in
lemma a3Y (i : Fin d) {h : ℝ} (hh : h ≠ 0) (v : E → ℝ)
    (x : E) :
    oI i h v x =
      (v (x + h • EuclideanSpace.single i 1) - v x) / h := by
  simp [oI, hh]
omit [NeZero d] in
lemma kNw (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (v : E → ℝ) :
    oI i h v = fun x => (translate i h v x - v x) / h := by
  ext x
  simp [oI, translate, hh]
omit [NeZero d] in
@[simp] lemma translate_add (i : Fin d) (h : ℝ) (v w : E → ℝ) :
    translate i h (v + w) = translate i h v + translate i h w := by
  ext x
  simp [translate, Pi.add_apply]
omit [NeZero d] in
@[simp] lemma afIh (i : Fin d) (h : ℝ) (v w : E → ℝ) :
    translate i h (v - w) = translate i h v - translate i h w := by
  ext x
  simp [translate, Pi.sub_apply]
omit [NeZero d] in
@[simp] lemma afIi (i : Fin d) (h c : ℝ) (v : E → ℝ) :
    translate i h (c • v) = c • translate i h v := by
  ext x
  simp [translate, Pi.smul_apply]
omit [NeZero d] in
@[simp] lemma afIj (i : Fin d) (h : ℝ) (v : E → ℝ) :
    translate i h (-v) = -translate i h v := by
  ext x
  simp [translate, Pi.neg_apply]
omit [NeZero d] in
@[simp] lemma translate_zero (i : Fin d) (h : ℝ) :
    translate i h (0 : E → ℝ) = 0 := by
  ext x
  simp [translate]
omit [NeZero d] in
@[simp] lemma afIk (i : Fin d) (h : ℝ) (v w : E → ℝ) :
    oI i h (v + w) = oI i h v + oI i h w := by
  ext x
  by_cases hh : h = 0
  · simp [oI, hh]
  · simp only [oI, hh, ↓reduceIte, Pi.add_apply]
    ring
omit [NeZero d] in
@[simp] lemma afIl (i : Fin d) (h c : ℝ) (v : E → ℝ) :
    oI i h (c • v) = c • oI i h v := by
  ext x
  by_cases hh : h = 0
  · simp [oI, hh]
  · simp only [oI, hh, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    ring
omit [NeZero d] in
@[simp] lemma aerF (i : Fin d) (h : ℝ) (v w : E → ℝ) :
    oI i h (v - w) = oI i h v - oI i h w := by
  ext x
  by_cases hh : h = 0
  · simp [oI, hh]
  · simp only [oI, hh, ↓reduceIte, Pi.sub_apply]
    ring
omit [NeZero d] in
@[simp] lemma afIm (i : Fin d) (h : ℝ) :
    oI i h (0 : E → ℝ) = 0 := by
  ext x
  by_cases hh : h = 0
  · simp [oI, hh]
  · simp [oI, hh]
omit [NeZero d] in
@[simp] lemma afIn (i : Fin d) (h : ℝ) (v : E → ℝ) :
    oI i h (-v) = -oI i h v := by
  ext x
  by_cases hh : h = 0
  · simp [oI, hh]
  · simp only [oI, hh, ↓reduceIte, Pi.neg_apply]
    ring
omit [NeZero d] in
lemma sbm (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : Qi v) : Qi (translate i h v) := by
  have hadd : Qi (fun x : E => x + h • EuclideanSpace.single i 1) :=
    continuous_id.add continuous_const
  exact hv.comp hadd
omit [NeZero d] in
lemma faI (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : Qi v) : Qi (oI i h v) := by
  by_cases hh : h = 0
  · subst hh
    rw [dkv]
    exact continuous_const
  · have hT : Qi (fun x : E => v (x + h • EuclideanSpace.single i 1)) :=
      sbm (d := d) i h hv
    have hd : Qi
        (fun x : E => (v (x + h • EuclideanSpace.single i 1) - v x) / h) :=
      (hT.sub hv).div_const h
    have heq : oI i h v =
        fun x => (v (x + h • EuclideanSpace.single i 1) - v x) / h := by
      ext x; simp [oI, hh]
    rw [heq]; exact hd
omit [NeZero d] in
lemma elw
    (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : AEStronglyMeasurable v volume) :
    AEStronglyMeasurable (oI i h v) volume := by
  by_cases hh : h = 0
  · subst hh
    rw [dkv]
    exact aestronglyMeasurable_const
  · have hMP : MeasurePreserving
        (fun x : E => x + h • EuclideanSpace.single i 1) volume volume :=
      measurePreserving_add_right volume _
    have hT : AEStronglyMeasurable
        (fun x : E => v (x + h • EuclideanSpace.single i 1)) volume :=
      hv.comp_measurePreserving hMP
    have hd : AEStronglyMeasurable
        (fun x : E => (v (x + h • EuclideanSpace.single i 1) - v x) / h)
        volume := by
      have hSub : AEStronglyMeasurable
          (fun x : E => v (x + h • EuclideanSpace.single i 1) - v x) volume :=
        hT.sub hv
      have aerG :
          (fun x : E =>
              (v (x + h • EuclideanSpace.single i 1) - v x) / h) =
            (fun x : E =>
              (v (x + h • EuclideanSpace.single i 1) - v x) * h⁻¹) := by
        funext x; rw [div_eq_mul_inv]
      rw [aerG]
      exact hSub.mul_const h⁻¹
    have heq : oI i h v =
        fun x => (v (x + h • EuclideanSpace.single i 1) - v x) / h := by
      ext x; simp [oI, hh]
    rw [heq]; exact hd
omit [NeZero d] in
lemma sey
    {v : E → ℝ} (hv : Qe ℝ 1 v) (i : Fin d) (x : E) :
    Tendsto (fun h : ℝ => oI i h v x) (𝓝[≠] 0)
      (𝓝 ((fderiv ℝ v x) (EuclideanSpace.single i 1))) := by
  have hdiff : Jf ℝ v := hv.differentiable_one
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  have aerH :
      Qm (fun t : ℝ => x + t • e) e 0 := by
    have aerI : Qm (fun s : ℝ => s • e) e 0 := by
      simpa using (hasDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const e
    simpa using aerI.const_add x
  have nFb : Jh v (fderiv ℝ v x) x :=
    (hdiff x).hasFDerivAt
  have hComp :
      Qm (fun t : ℝ => v (x + t • e))
        ((fderiv ℝ v x) e) 0 := by
    have : x + (0 : ℝ) • e = x := by simp
    have aerJ : Jh v (fderiv ℝ v x) (x + (0 : ℝ) • e) := by
      rw [this]; exact nFb
    exact aerJ.comp_hasDerivAt 0 aerH
  have hpre :
      Tendsto (fun t : ℝ =>
        t⁻¹ • ((fun s : ℝ => v (x + s • e)) (0 + t) -
          (fun s : ℝ => v (x + s • e)) 0))
        (𝓝[≠] 0)
        (𝓝 ((fderiv ℝ v x) e)) :=
    hComp.tendsto_slope_zero
  have aerK :
      ∀ᶠ t : ℝ in 𝓝[≠] 0,
        t⁻¹ • ((fun s : ℝ => v (x + s • e)) (0 + t) -
              (fun s : ℝ => v (x + s • e)) 0) =
          oI i t v x := by
    refine eventually_nhdsWithin_iff.mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro t ht
    have ht0 : t ≠ 0 := ht
    change t⁻¹ • (v (x + (0 + t) • e) - v (x + (0 : ℝ) • e)) = oI i t v x
    have h0 : x + (0 : ℝ) • e = x := by simp
    have h1 : (0 : ℝ) + t = t := by ring
    simp only [h0, h1, smul_eq_mul, oI, ht0, ↓reduceIte, e]
    rw [div_eq_inv_mul]
  exact hpre.congr' aerK
omit [NeZero d] in
private lemma aerL (i : Fin d) (h : ℝ) :
    MeasurePreserving
      (fun x : E => x + h • EuclideanSpace.single i 1) volume volume :=
  measurePreserving_add_right volume _
omit [NeZero d] in
lemma d3X
    {p : ℝ≥0∞} (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : MemLp v p volume) :
    MemLp (translate i h v) p volume := by
  have hMP := aerL (d := d) i h
  have cXE : AEStronglyMeasurable (translate i h v) volume :=
    hv.aestronglyMeasurable.comp_measurePreserving hMP
  refine ⟨cXE, ?_⟩
  unfold translate
  have h_eq :
      eLpNorm (fun x : E => v (x + h • EuclideanSpace.single i 1)) p volume =
        eLpNorm v p volume :=
    eLpNorm_comp_measurePreserving hv.aestronglyMeasurable hMP
  rw [h_eq]; exact hv.eLpNorm_lt_top
omit [NeZero d] in
private lemma aerM : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := by
  constructor
  rw [show (1 : ℝ≥0∞)⁻¹ = 1 from inv_one]
  rw [ENNReal.inv_two_add_inv_two]
omit [NeZero d] in
lemma nFc
    {f g : E → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => f x * g x) volume := by
  have := aerM
  have h := MemLp.integrable_mul (μ := (volume : Measure E))
    (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) hf hg
  exact h.congr (Filter.Eventually.of_forall fun _ => rfl)
omit [NeZero d] in
theorem nBM
    (i : Fin d) {h : ℝ} (hh : h ≠ 0) {f g : E → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, oI i h f x * g x ∂(volume : Measure E) =
      -∫ x, f x * oI i (-h) g x ∂(volume : Measure E) := by
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  have hnh : (-h) ≠ 0 := neg_ne_zero.mpr hh
  have hfg_int : Integrable (fun x => f x * g x) volume :=
    nFc (d := d) hf hg
  have aerN : MemLp (translate i h f) 2 volume :=
    d3X (d := d) (p := 2) i h hf
  have aerO : MemLp (translate i (-h) g) 2 volume :=
    d3X (d := d) (p := 2) i (-h) hg
  have aerP :
      Integrable (fun x => translate i h f x * g x) volume :=
    nFc (d := d) aerN hg
  have aerQ :
      Integrable (fun x => f x * translate i (-h) g x) volume :=
    nFc (d := d) hf aerO
  have aerR : ∀ x : E,
      oI i h f x * g x =
        (translate i h f x * g x - f x * g x) / h := by
    intro x
    rw [a3Y (d := d) i hh f x]
    change (f (x + h • e) - f x) / h * g x =
      (translate i h f x * g x - f x * g x) / h
    change (f (x + h • e) - f x) / h * g x =
      (f (x + h • e) * g x - f x * g x) / h
    rw [div_mul_eq_mul_div, sub_mul]
  have aerS : ∀ x : E,
      f x * oI i (-h) g x =
        (f x * translate i (-h) g x - f x * g x) / (-h) := by
    intro x
    rw [a3Y (d := d) i hnh g x]
    change f x * ((g (x + (-h) • e) - g x) / (-h)) =
      (f x * translate i (-h) g x - f x * g x) / (-h)
    change f x * ((g (x + (-h) • e) - g x) / (-h)) =
      (f x * g (x + (-h) • e) - f x * g x) / (-h)
    rw [mul_div_assoc', mul_sub]
  have aerT :
      ∫ x, oI i h f x * g x ∂(volume : Measure E) =
        ((∫ x, translate i h f x * g x ∂(volume : Measure E)) -
            ∫ x, f x * g x ∂(volume : Measure E)) / h := by
    have jav : (fun x => oI i h f x * g x) =
        (fun x => (translate i h f x * g x - f x * g x) / h) := by
      ext x; exact aerR x
    rw [jav, integral_div, integral_sub aerP hfg_int]
  have aerU :
      ∫ x, f x * oI i (-h) g x ∂(volume : Measure E) =
        ((∫ x, f x * translate i (-h) g x ∂(volume : Measure E)) -
            ∫ x, f x * g x ∂(volume : Measure E)) / (-h) := by
    have jav : (fun x => f x * oI i (-h) g x) =
        (fun x => (f x * translate i (-h) g x - f x * g x) / (-h)) := by
      ext x; exact aerS x
    rw [jav, integral_div, integral_sub aerQ hfg_int]
  have h_subst :
      ∫ x, f (x + h • e) * g x ∂(volume : Measure E) =
        ∫ x, f x * g (x + (-h) • e) ∂(volume : Measure E) := by
    have hint :=
      integral_add_right_eq_self
        (μ := (volume : Measure E))
        (f := fun x : E => f (x + h • e) * g x)
        ((-h) • e)
    have jbp : ∀ x : E,
        f ((x + (-h) • e) + h • e) * g (x + (-h) • e) =
          f x * g (x + (-h) • e) := by
      intro x
      have hsmul : (-h) • e + h • e = (0 : E) := by
        rw [← add_smul]; simp
      have k8M : (x + (-h) • e) + h • e = x := by
        rw [add_assoc, hsmul, add_zero]
      rw [k8M]
    rw [show (∫ x, f (x + h • e) * g x ∂(volume : Measure E)) =
        ∫ x, f ((x + (-h) • e) + h • e) * g (x + (-h) • e)
          ∂(volume : Measure E) from hint.symm]
    refine integral_congr_ae ?_
    filter_upwards with x using jbp x
  have aerV :
      ∫ x, translate i h f x * g x ∂(volume : Measure E) =
        ∫ x, f x * translate i (-h) g x ∂(volume : Measure E) := by
    have h1 :
        ∫ x, translate i h f x * g x ∂(volume : Measure E) =
          ∫ x, f (x + h • e) * g x ∂(volume : Measure E) := by
      refine integral_congr_ae ?_
      filter_upwards with x
      change f (x + h • EuclideanSpace.single i 1) * g x = f (x + h • e) * g x
      rfl
    have h2 :
        ∫ x, f x * translate i (-h) g x ∂(volume : Measure E) =
          ∫ x, f x * g (x + (-h) • e) ∂(volume : Measure E) := by
      refine integral_congr_ae ?_
      filter_upwards with x
      change f x * g (x + (-h) • EuclideanSpace.single i 1) =
        f x * g (x + (-h) • e)
      rfl
    rw [h1, h2, h_subst]
  rw [aerT, aerU, aerV]
  rw [div_neg, neg_neg]
omit [NeZero d] in
lemma saI
    {v : E → ℝ} (hv : Qe ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (x : E) :
    oI i h v x =
      ∫ s in Set.Ioc (0 : ℝ) 1,
        (fderiv ℝ v (x + (s * h) • EuclideanSpace.single i 1))
          (EuclideanSpace.single i 1) := by
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  have hdiff : Jf ℝ v := hv.differentiable_one
  set γ : ℝ → E := fun s => x + (s * h) • e with nFd
  have nFe : ∀ s, Qm γ (h • e) s := by
    intro s
    have aerW : Qm (fun t : ℝ => t * h) (1 * h) s :=
      (hasDerivAt_id s).mul_const h
    have h_mul : Qm (fun t : ℝ => t * h) h s := by
      simpa using aerW
    have hsmul : Qm (fun t : ℝ => (t * h) • e) (h • e) s := by
      simpa using h_mul.smul_const e
    simpa [γ] using hsmul.const_add x
  have aerX : ∀ s, Qm (v ∘ γ)
      ((fderiv ℝ v (γ s)) (h • e)) s := by
    intro s
    have nFb : Jh v (fderiv ℝ v (γ s)) (γ s) :=
      (hdiff (γ s)).hasFDerivAt
    have h_comp : Qm (fun t : ℝ => v (γ t))
        ((fderiv ℝ v (γ s)) (h • e)) s :=
      nFb.comp_hasDerivAt s (nFe s)
    exact h_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have aerY : ∀ s,
      Qm (v ∘ γ) (h * (fderiv ℝ v (γ s)) e) s := by
    intro s
    have hcd := aerX s
    have hfact : (fderiv ℝ v (γ s)) (h • e) = h * (fderiv ℝ v (γ s)) e := by
      rw [(fderiv ℝ v (γ s)).map_smul, smul_eq_mul]
    rw [hfact] at hcd
    exact hcd
  have giu : Qi (fun y : E => fderiv ℝ v y) :=
    hv.continuous_fderiv one_ne_zero
  have d1S : Qi γ :=
    continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
  have nAW : Qi (fun s : ℝ => (fderiv ℝ v (γ s)) e) :=
    (giu.comp d1S).clm_apply continuous_const
  have aerZ :
      Jb (fun s : ℝ => h * (fderiv ℝ v (γ s)) e)
        (volume : Measure ℝ) 0 1 := by
    refine (Continuous.continuousOn ?_).intervalIntegrable
    exact continuous_const.mul nAW
  have avp :
      ∫ s in (0 : ℝ)..1, h * (fderiv ℝ v (γ s)) e =
        (v ∘ γ) 1 - (v ∘ γ) 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := v ∘ γ) (f' := fun s => h * (fderiv ℝ v (γ s)) e)
      (a := 0) (b := 1) (fun s _ => aerY s) aerZ
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = x + h • e := by
    simp [γ, one_mul]
  have hIoc :
      ∫ s in (0 : ℝ)..1, h * (fderiv ℝ v (γ s)) e =
        ∫ s in Set.Ioc (0 : ℝ) 1, h * (fderiv ℝ v (γ s)) e :=
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)
  have aer0 :
      ∫ s in Set.Ioc (0 : ℝ) 1, h * (fderiv ℝ v (γ s)) e =
        h * ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e := by
    rw [integral_const_mul]
  have aer1 :
      h * ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e =
        v (x + h • e) - v x := by
    rw [← aer0, ← hIoc, avp, Function.comp, Function.comp, hγ0, hγ1]
  have hdiv : ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e =
        (v (x + h • e) - v x) / h := by
    have h1 :
        (h * ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e) / h =
          (v (x + h • e) - v x) / h := by
      rw [aer1]
    have h2 :
        (h * ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e) / h =
          ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e := by
      rw [mul_comm, mul_div_assoc, div_self hh, mul_one]
    rw [← h2, h1]
  have aer2 :
      oI i h v x =
        ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e := by
    rw [a3Y (d := d) i hh v x]
    rw [hdiv]
  rw [aer2]
omit [NeZero d] in
lemma aeo4
    {v : E → ℝ} (hv : Qe ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (x : E) :
    (oI i h v x) ^ 2 ≤
      ∫ s in Set.Ioc (0 : ℝ) 1,
        ((fderiv ℝ v (x + (s * h) • EuclideanSpace.single i 1))
          (EuclideanSpace.single i 1)) ^ 2 := by
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  set γ : ℝ → E := fun s => x + (s * h) • e with nFd
  set f : ℝ → ℝ := fun s => (fderiv ℝ v (γ s)) e with aed5
  have aer3 :
      IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ]
    simp [Real.volume_Ioc]
  have giu : Qi (fun y : E => fderiv ℝ v y) :=
    hv.continuous_fderiv one_ne_zero
  have d1S : Qi γ :=
    continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
  have hf_cont : Qi f := by
    change Qi (fun s => (fderiv ℝ v (γ s)) e)
    exact (giu.comp d1S).clm_apply continuous_const
  have hf_int :
      Integrable f ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) :=
    hf_cont.integrableOn_Ioc (a := 0) (b := 1)
  have aer4 :
      Integrable (fun s => f s ^ 2)
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hcont : Qi (fun s : ℝ => f s ^ 2) := hf_cont.pow 2
    exact hcont.integrableOn_Ioc (a := 0) (b := 1)
  have avp : oI i h v x = ∫ s in Set.Ioc (0 : ℝ) 1, f s :=
    saI (d := d) hv i hh x
  have aer5 : ConvexOn ℝ Set.univ (fun t : ℝ => t ^ 2) := by
    refine Even.convexOn_pow (n := 2) ?_
    exact ⟨1, by ring⟩
  have nFf : Qc (fun t : ℝ => t ^ 2) Set.univ :=
    (continuous_pow 2).continuousOn
  have hfs :
      ∀ᵐ s : ℝ ∂((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)),
        f s ∈ (Set.univ : Set ℝ) := by
    filter_upwards with s using mem_univ _
  have ja9 :
      (∫ s in Set.Ioc (0 : ℝ) 1, f s) ^ 2 ≤
        ∫ s in Set.Ioc (0 : ℝ) 1, (f s) ^ 2 :=
    aer5.map_integral_le nFf isClosed_univ hfs hf_int aer4
  rw [avp]
  exact ja9
end Poincare.Analysis.Sobolev
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
  RealInnerProductSpace
namespace Poincare.Analysis.Sobolev.dMN
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
def aI1 {ε : ℝ} (hε : 0 < ε) (u : E → ℝ) : E → ℝ :=
  Poincare.Analysis.Sobolev.azq (d := d) hε ⋆[
    ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u
omit [NeZero d] in
theorem fER {ε : ℝ} (hε : 0 < ε) {u : E → ℝ}
    (a8w : LocallyIntegrable u (volume : Measure E)) :
    Qe ℝ (⊤ : ℕ∞) (aI1 (d := d) hε u) := by
  unfold aI1
  exact HasCompactSupport.contDiff_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (Poincare.Analysis.Sobolev.bOg hε)
    (Poincare.Analysis.Sobolev.crc hε)
    a8w
omit [NeZero d] in
theorem kCO {ε : ℝ} (hε : 0 < ε) {u : E → ℝ}
    (a8w : LocallyIntegrable u (volume : Measure E)) :
    Qi (aI1 (d := d) hε u) :=
  (fER (d := d) hε a8w).continuous
omit [NeZero d] in
lemma kCE {ε : ℝ} (hε : 0 < ε) (u : E → ℝ) (x : E) :
    aI1 (d := d) hε u x =
      ∫ t,
        Poincare.Analysis.Sobolev.azq (d := d) hε t * u (x - t)
        ∂(volume : Measure E) := by
  simp [aI1, MeasureTheory.convolution_def,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul]
omit [NeZero d] in
theorem aeok {ι : Type*} {l : Filter ι}
    {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (dwr : Tendsto ε l (𝓝 0))
    {u : E → ℝ} (a8w : LocallyIntegrable u (volume : Measure E)) :
    ∀ᵐ x₀ ∂(volume : Measure E),
      Tendsto (fun i => aI1 (d := d) (hε i) u x₀) l (𝓝 (u x₀)) := by
  have sdR : ∀ i,
      (Poincare.Analysis.Sobolev.bxz (d := d) (hε i)).rOut
        = ε i := by
    intro i
    show (Poincare.Analysis.Sobolev.bxz (d := d) (hε i)).rOut
        = ε i
    rfl
  have aeol : ∀ i,
      (Poincare.Analysis.Sobolev.bxz (d := d) (hε i)).rIn
        = ε i / 2 := by
    intro i
    show (Poincare.Analysis.Sobolev.bxz (d := d) (hε i)).rIn
        = ε i / 2
    rfl
  have aeom :
      Tendsto
        (fun i =>
          (Poincare.Analysis.Sobolev.bxz (d := d) (hε i)).rOut)
        l (𝓝 0) := by
    have kCP : (fun i => (Poincare.Analysis.Sobolev.bxz
        (d := d) (hε i)).rOut) = ε := by
      funext i; exact sdR i
    rw [kCP]
    exact dwr
  have aeon :
      ∀ᶠ i in l,
        (Poincare.Analysis.Sobolev.bxz (d := d) (hε i)).rOut
          ≤ 2 *
            (Poincare.Analysis.Sobolev.bxz (d := d)
              (hε i)).rIn := by
    refine Filter.Eventually.of_forall fun i => ?_
    rw [sdR, aeol]
    have : ε i = 2 * (ε i / 2) := by ring
    linarith
  have h_ae :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := (volume : Measure E)) aeom aeon a8w
  filter_upwards [h_ae] with x₀ hx₀
  have h_eq : ∀ i,
      ((Poincare.Analysis.Sobolev.bxz (d := d)
          (hε i)).normed (volume : Measure E) ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) x₀
        = aI1 (d := d) (hε i) u x₀ := by
    intro i
    show ((Poincare.Analysis.Sobolev.bxz (d := d)
          (hε i)).normed (volume : Measure E) ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) x₀
        = aI1 (d := d) (hε i) u x₀
    rfl
  refine hx₀.congr ?_
  intro i; exact h_eq i
end Poincare.Analysis.Sobolev.dMN
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Function Topology
open scoped ENNReal ContDiff
namespace Poincare.Analysis.Elliptic
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem enO
    {O : Set E} {u χ : E → ℝ}
    (hu : ∀ K, Qn K → K ⊆ O → MemLp u 2 (volume.restrict K))
    (hχ : Qi χ) (hχc : Qb χ) (hχO : tsupport χ ⊆ O) :
    MemLp (fun x => χ x * u x) 2 volume := by
  have hlocal := sag hχ.continuousOn hu hχc hχO
  have heq : (tsupport χ).indicator (fun x => χ x * u x) = fun x => χ x * u x := by
    ext x
    by_cases hx : x ∈ tsupport χ
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  rw [← heq]
  exact (memLp_indicator_iff_restrict (isClosed_tsupport χ).measurableSet).mpr hlocal
theorem g8X
    {O : Set E} {u g χ : E → ℝ} (i : Fin n)
    (hu : ∀ K, Qn K → K ⊆ O → MemLp u 2 (volume.restrict K))
    (hg : ∀ K, Qn K → K ⊆ O → MemLp g 2 (volume.restrict K))
    (hχ : Qe ℝ ∞ χ) (hχc : Qb χ) (hχO : tsupport χ ⊆ O) :
    MemLp (fun x => χ x * g x +
      (fderiv ℝ χ x) (EuclideanSpace.single i 1) * u x) 2 volume := by
  apply (enO hg hχ.continuous hχc hχO).add
  apply enO hu
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hχc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1))
  exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hχO
theorem g8Y
    {O : Set E} {u g χ : E → ℝ} (i : Fin n)
    (hu : ∀ K, Qn K → K ⊆ O → MemLp u 2 (volume.restrict K))
    (hg : ∀ K, Qn K → K ⊆ O → MemLp g 2 (volume.restrict K))
    (aaj : Sobolev.Weak.aaK i g u O)
    (hχ : Qe ℝ ∞ χ) (hχc : Qb χ) (hχO : tsupport χ ⊆ O) :
    Sobolev.Weak.aaK i
      (fun x => χ x * g x + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * u x)
      (fun x => χ x * u x) Set.univ := by
  intro φ hφ hφc _
  let e : E := EuclideanSpace.single i 1
  have hχd : Qi (fun x => (fderiv ℝ χ x) e) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχdc : Qb (fun x => (fderiv ℝ χ x) e) := hχc.fderiv_apply (𝕜 := ℝ) e
  have sah : tsupport (fun x => (fderiv ℝ χ x) e) ⊆ O :=
    (tsupport_fderiv_apply_subset ℝ e).trans hχO
  have hχu := enO hu hχ.continuous hχc hχO
  have hχg := enO hg hχ.continuous hχc hχO
  have hdχu := enO hu hχd hχdc sah
  have hφd : Qi (fun x => (fderiv ℝ φ x) e) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφdc : Qb (fun x => (fderiv ℝ φ x) e) := hφc.fderiv_apply (𝕜 := ℝ) e
  have e0S : Integrable (fun x => (χ x * u x) * (fderiv ℝ φ x) e) := by
    simpa only [smul_eq_mul] using
      hχu.locallyIntegrable (by norm_num) |>.integrable_smul_right_of_hasCompactSupport hφd hφdc
  have gRv : Integrable (fun x => ((fderiv ℝ χ x) e * u x) * φ x) := by
    simpa only [smul_eq_mul] using
      hdχu.locallyIntegrable (by norm_num) |>.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have ad5U : Integrable (fun x => (χ x * g x) * φ x) := by
    simpa only [smul_eq_mul] using
      hχg.locallyIntegrable (by norm_num) |>.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have hχφO : tsupport (fun x => χ x * φ x) ⊆ O :=
    (tsupport_smul_subset_left χ φ).trans hχO
  have hkey := aaj (fun x => χ x * φ x) (hχ.mul hφ) hχc.mul_right hχφO
  have hprod : ∀ x, (fderiv ℝ (fun y => χ y * φ y) x) e =
      χ x * (fderiv ℝ φ x) e + φ x * (fderiv ℝ χ x) e := by
    intro x
    rw [fderiv_fun_mul (hχ.differentiable (by simp)).differentiableAt
      (hφ.differentiable (by simp)).differentiableAt]
    simp [smul_eq_mul]
  have hz : ∀ x ∉ O, χ x = 0 ∧ (fderiv ℝ χ x) e = 0 := by
    intro x hx
    exact ⟨image_eq_zero_of_notMem_tsupport (fun h => hx (hχO h)),
      image_eq_zero_of_notMem_tsupport (f := fun y => (fderiv ℝ χ y) e)
        (fun h => hx (sah h))⟩
  change (∫ x in O, u x * (fderiv ℝ (fun y => χ y * φ y) x) e) = _ at hkey
  simp_rw [hprod] at hkey
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by simp [(hz x hx).1, (hz x hx).2]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by simp [(hz x hx).1])] at hkey
  have hleft : (fun x => u x * (χ x * (fderiv ℝ φ x) e + φ x * (fderiv ℝ χ x) e)) =
      fun x => (χ x * u x) * (fderiv ℝ φ x) e + ((fderiv ℝ χ x) e * u x) * φ x := by
    ext x; ring
  have hright : (fun x => g x * (χ x * φ x)) = fun x => (χ x * g x) * φ x := by
    ext x; ring
  rw [hleft, hright, integral_add e0S gRv] at hkey
  simp only [Measure.restrict_univ]
  change (∫ x, (χ x * u x) * (fderiv ℝ φ x) e) =
    -(∫ x, (χ x * g x + (fderiv ℝ χ x) e * u x) * φ x)
  simp_rw [add_mul]
  rw [integral_add ad5U gRv]
  linarith
theorem kLP
    {V : Set E} (hV : IsOpen V) {χ u : E → ℝ} {p : Fin n → E → ℝ}
    (hχ : ∀ x ∈ V, χ x = 1) :
    Set.EqOn (fun x => χ x * u x) u V ∧
      ∀ i, Set.EqOn (fun x => χ x * p i x +
        (fderiv ℝ χ x) (EuclideanSpace.single i 1) * u x) (p i) V := by
  refine ⟨fun x hx => by simp [hχ x hx], fun i x hx => ?_⟩
  have heq : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    Filter.mem_of_superset (hV.mem_nhds hx) (fun y hy => hχ y hy)
  dsimp only
  rw [Filter.EventuallyEq.fderiv_eq heq]
  simp [hχ x hx]
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal Convolution Pointwise
namespace Poincare.Analysis.Sobolev.Weak
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private lemma goU
    {K Ω : Set E}
    (hK : Qn K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ η : E → ℝ,
      Qe ℝ (⊤ : ℕ∞) η ∧
      Qb η ∧
      Set.range η ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ K, η x = 1) ∧
      tsupport η ⊆ Ω := by
  obtain ⟨δ, hδ_pos, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  rcases exists_contMDiff_support_eq_eq_one_iff
      (I := modelWithCornersSelf ℝ E) (s := Metric.thickening δ K) (t := K)
      isOpen_thickening hK.isClosed (self_subset_thickening hδ_pos K) with
    ⟨η, bBH, blX, dLi, e7o⟩
  refine ⟨η, contMDiff_iff_contDiff.mp bBH, ?_, blX, ?_, ?_⟩
  · apply HasCompactSupport.intro' (K := Metric.cthickening δ K)
    · exact hK.cthickening (r := δ)
    · simpa using (isClosed_cthickening : IsClosed (Metric.cthickening δ K))
    · intro x hx
      have hxt : x ∉ tsupport η := by
        intro hxt
        have eF9 : x ∈ closure (Metric.thickening δ K) := by
          rw [tsupport, dLi] at hxt
          exact hxt
        exact hx ((Metric.closure_thickening_subset_cthickening δ K) eF9)
      exact image_eq_zero_of_notMem_tsupport hxt
  · intro x hx
    exact (e7o x).1 hx
  · rw [tsupport, dLi]
    exact Metric.closure_thickening_subset_cthickening δ K |>.trans hδΩ
private lemma aekH
    {Ω : Set E} {p : ℝ≥0∞} {u : E → ℝ}
    (hw : aLN p u Ω)
    (φ : ℕ → E → ℝ)
    (aBv : ∀ n, Qe ℝ (⊤ : ℕ∞) (φ n))
    (bNZ : ∀ n, Qb (φ n))
    (buH : ∀ n, tsupport (φ n) ⊆ Ω)
    (e7D :
      Tendsto (fun n => eLpNorm (fun x => φ n x - u x) p (volume.restrict Ω))
        atTop (nhds 0))
    (e7E :
      ∀ i : Fin d, Tendsto (fun n => eLpNorm
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.ak8 x i)
        p (volume.restrict Ω)) atTop (nhds 0)) :
    aLR p u Ω := by
  let _ := (inferInstance : NeZero d)
  exact ⟨hw.aDZ, hw, φ, aBv, bNZ, buH, e7D, e7E⟩
omit [NeZero d] in
theorem di6
    {Ω : Set E} {f : E → ℝ}
    (hsub : tsupport f ⊆ Ω) {x : E} (hx : x ∉ Ω) :
    f x = 0 := by
  by_cases hfx : f x = 0
  · exact hfx
  · exfalso
    exact hx (hsub (subset_tsupport f (mem_support.mpr hfx)))
theorem sc7
    {Ω : Set E} {f : E → ℝ}
    (hf : Qe ℝ (⊤ : ℕ∞) f)
    (hsub : tsupport f ⊆ Ω) {x : E} (hx : x ∉ Ω) (i : Fin d) :
    (fderiv ℝ f x) (EuclideanSpace.single i 1) = 0 := by
  let _ := (inferInstance : NeZero d)
  let _ := hf
  apply di6
    (Ω := Ω)
    (f := fun y => (fderiv ℝ f y) (EuclideanSpace.single i 1))
  · exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ))).trans hsub
  · exact hx
noncomputable def eIX
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {v : E → ℝ}
    (hv : aLR (ENNReal.ofReal p) v Ω)
    (hw : aLN (ENNReal.ofReal p) v Ω) :
    aLN (ENNReal.ofReal p) (Ω.indicator v) Set.univ := by
  classical
  have cxJ : Qv Ω := hΩ.measurableSet
  let hw₀ : aLN (ENNReal.ofReal p) v Ω := Classical.choose hv.2
  let sc8 := Classical.choose_spec hv.2
  let φ : ℕ → E → ℝ := Classical.choose sc8
  have ja6 := Classical.choose_spec sc8
  have aBv : ∀ n, Qe ℝ (⊤ : ℕ∞) (φ n) := ja6.1
  have bNZ : ∀ n, Qb (φ n) := ja6.2.1
  have buH : ∀ n, tsupport (φ n) ⊆ Ω := ja6.2.2.1
  have e7D :
      Tendsto
        (fun n => eLpNorm (fun x => φ n x - v x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0) := ja6.2.2.2.1
  have e7E :
      ∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw₀.ak8 x i)
              (ENNReal.ofReal p) (volume.restrict Ω))
          atTop (nhds 0) := ja6.2.2.2.2
  let G : E → E := fun x =>
    WithLp.toLp 2 fun i => Ω.indicator (fun y => hw.ak8 y i) x
  refine
    { memLp := ?_
      ak8 := G
      aJC := ?_
      aWg := ?_ }
  · simpa using
      (MeasureTheory.memLp_indicator_iff_restrict
        (μ := volume) (s := Ω) (f := v) (p := ENNReal.ofReal p) cxJ).2 hw.memLp
  · intro i
    simpa [G, PiLp.toLp_apply] using
      (MeasureTheory.memLp_indicator_iff_restrict
        (μ := volume) (s := Ω) (f := fun y => hw.ak8 y i) (p := ENNReal.ofReal p) cxJ).2
        (hw.aJC i)
  · intro i
    have hp_le : 1 ≤ p := le_of_lt hp
    have aekI :
        (fun x => hw₀.ak8 x i) =ᵐ[volume.restrict Ω] (fun x => hw.ak8 x i) := by
      exact aaK.ae_eq hΩ (hw₀.aWg i) (hw.aWg i)
        ((hw₀.aJC i).locallyIntegrable (by
          simpa using (ENNReal.ofReal_le_ofReal hp_le : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)))
        ((hw.aJC i).locallyIntegrable (by
          simpa using (ENNReal.ofReal_le_ofReal hp_le : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)))
    refine aaK.nD3
      (d := d) (Ω := Set.univ) (p := p) (hΩ := isOpen_univ) (hp := hp)
      (i := i) (f := Ω.indicator v) (g := fun x => G x i)
      (ψ := φ)
      (gψ := fun n x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Measure.restrict_univ]
      simpa using
        (MeasureTheory.memLp_indicator_iff_restrict
          (μ := volume) (s := Ω) (f := v) (p := ENNReal.ofReal p) cxJ).2 hw.memLp
    · rw [Measure.restrict_univ]
      simpa [G, PiLp.toLp_apply] using
        (MeasureTheory.memLp_indicator_iff_restrict
          (μ := volume) (s := Ω) (f := fun y => hw.ak8 y i) (p := ENNReal.ofReal p) cxJ).2
          (hw.aJC i)
    · intro n
      simpa using
        aaK.of_contDiff (Ω := Set.univ) (i := i) (f := φ n)
          isOpen_univ ((aBv n).of_le (by norm_cast))
    · intro n
      have elR :
          MemLp (φ n) (ENNReal.ofReal p) (volume.restrict Ω) :=
        ((aBv n).continuous.memLp_of_hasCompactSupport (bNZ n)).restrict Ω
      have hEq :
          (fun x => φ n x - Ω.indicator v x) =
            Ω.indicator (fun x => φ n x - v x) := by
        ext x
        by_cases hx : x ∈ Ω
        · simp [hx]
        · have hφx : φ n x = 0 := di6 (Ω := Ω) (buH n) hx
          simp [hx, hφx]
      rw [Measure.restrict_univ, hEq,
        MeasureTheory.memLp_indicator_iff_restrict (μ := volume) (s := Ω)
          (p := ENNReal.ofReal p) cxJ]
      exact elR.sub hw.memLp
    · have hEq :
          (fun n => eLpNorm (fun x => φ n x - Ω.indicator v x) (ENNReal.ofReal p) volume) =
            fun n => eLpNorm (fun x => φ n x - v x) (ENNReal.ofReal p) (volume.restrict Ω) := by
        funext n
        have hFn :
            (fun x => φ n x - Ω.indicator v x) =
              Ω.indicator (fun x => φ n x - v x) := by
          ext x
          by_cases hx : x ∈ Ω
          · simp [hx]
          · have hφx : φ n x = 0 := di6 (Ω := Ω) (buH n) hx
            simp [hx, hφx]
        rw [hFn, MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
          (μ := volume) (s := Ω) (p := ENNReal.ofReal p) cxJ]
      rw [Measure.restrict_univ, hEq]
      simpa using e7D
    · intro n
      let ei : E := EuclideanSpace.single i (1 : ℝ)
      have aekJ :
          Qe ℝ (⊤ : ℕ∞) (fun x => (fderiv ℝ (φ n) x) ei) :=
        (aBv n).fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)
          |>.clm_apply contDiff_const
      have aekK :
          MemLp (fun x => (fderiv ℝ (φ n) x) ei) (ENNReal.ofReal p) (volume.restrict Ω) :=
        (aekJ.continuous.memLp_of_hasCompactSupport
          ((bNZ n).fderiv_apply (𝕜 := ℝ) _)).restrict Ω
      have hEq :
          (fun x => (fderiv ℝ (φ n) x) ei - G x i) =
            Ω.indicator (fun x => (fderiv ℝ (φ n) x) ei - hw.ak8 x i) := by
        ext x
        by_cases hx : x ∈ Ω
        · simp [G, hx]
        · have hdx :
              (fderiv ℝ (φ n) x) ei = 0 := by
            simpa [ei] using
              sc7 (Ω := Ω) (hf := aBv n)
                (hsub := buH n) hx i
          simp [G, hx, hdx]
      rw [Measure.restrict_univ, hEq,
        MeasureTheory.memLp_indicator_iff_restrict (μ := volume) (s := Ω)
          (p := ENNReal.ofReal p) cxJ]
      exact aekK.sub (hw.aJC i)
    · have hEq :
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - G x i)
              (ENNReal.ofReal p) volume) =
            fun n =>
              eLpNorm
                (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.ak8 x i)
                (ENNReal.ofReal p) (volume.restrict Ω) := by
        funext n
        have hFn :
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - G x i) =
              Ω.indicator
                (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.ak8 x i) := by
          ext x
          by_cases hx : x ∈ Ω
          · simp [G, hx]
          · have hdx :
                (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) = 0 := by
              exact sc7 (Ω := Ω) (hf := aBv n)
                (hsub := buH n) hx i
            simp [G, hx, hdx]
        rw [hFn, MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
          (μ := volume) (s := Ω) (p := ENNReal.ofReal p) cxJ]
      rw [Measure.restrict_univ, hEq]
      have aekL :
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.ak8 x i)
              (ENNReal.ofReal p) (volume.restrict Ω)) =
            (fun n =>
              eLpNorm
                (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw₀.ak8 x i)
                (ENNReal.ofReal p) (volume.restrict Ω)) := by
        funext n
        have aekM :
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.ak8 x i)
              =ᵐ[volume.restrict Ω]
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw₀.ak8 x i) := by
          filter_upwards [aekI] with x hx
          simp [hx]
        exact eLpNorm_congr_ae aekM
      rw [aekL]
      simpa using e7E i
omit [NeZero d] in
private lemma aekN
    {κ u : E → ℝ} {r : ℝ}
    (hκ : Function.support κ ⊆ Metric.closedBall (0 : E) r)
    (hu : Qb u) :
    tsupport (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
      ⊆ Metric.cthickening r (tsupport u) := by
  let _ := hu
  have hsupport :
      Function.support (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
        ⊆ Function.support κ + Function.support u :=
    support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
  have hsum :
      Function.support κ + Function.support u ⊆ Metric.cthickening r (tsupport u) := by
    intro x hx
    rcases Set.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    have aekO : a ∈ Metric.closedBall (0 : E) r := hκ ha
    have aekP : b ∈ tsupport u := subset_tsupport u hb
    refine Metric.mem_cthickening_of_dist_le (x := a + b) (y := b) (δ := r)
      (tsupport u) aekP ?_
    simpa [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      using aekO
  simpa [tsupport] using
    closure_minimal (hsupport.trans hsum) isClosed_cthickening
omit [NeZero d] in
private lemma kCC
    (φ : ContDiffBump (0 : E)) {u : E → ℝ}
    (hu : Qb u) :
    tsupport ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
      ⊆ Metric.cthickening φ.rOut (tsupport u) :=
  aekN
    (r := φ.rOut)
    (fun x hx => (Metric.mem_ball.1 ((by simpa [φ.support_normed_eq] using hx))).le)
    hu
private noncomputable def aE0 (n : ℕ) : ContDiffBump (0 : E) where
  rIn := (((n : ℝ) + 1)⁻¹) / 2
  rOut := ((n : ℝ) + 1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hr_pos : 0 < (((n : ℝ) + 1)⁻¹ : ℝ) := by positivity
    nlinarith
omit [NeZero d] in
private lemma sc9 :
    Tendsto (fun n => (aE0 (d := d) n).rOut) atTop (nhds 0) := by
  have h :
      Tendsto (fun n : ℕ => (((n : ℝ) + 1) : ℝ)⁻¹) atTop (nhds (0 : ℝ)) :=
    by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [aE0] using h
omit [NeZero d] in
private theorem aekQ
    (φ : ContDiffBump (0 : E))
    {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
      (ENNReal.ofReal p) volume ≤
    eLpNorm f (ENNReal.ofReal p) volume := by
  let ψ : E → ℝ := φ.normed volume
  let ρ : E → ℝ≥0∞ := fun y => ENNReal.ofReal (ψ y)
  let ν : Measure E := volume.withDensity ρ
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hp_pos)
  have kCD : (ENNReal.ofReal p).toReal = p := by
    simp [hp_pos.le]
  have dLt : Measurable ρ := by
    exact φ.continuous_normed.measurable.ennreal_ofReal
  have dLu : ∀ᵐ y ∂volume, ρ y < ∞ := by
    filter_upwards with y
    simp [ρ]
  have afHM : ∀ᵐ y ∂volume, ρ y ≠ ∞ := by
    filter_upwards [dLu] with y hy
    exact hy.ne
  have sda : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [show ν = volume.withDensity ρ by rfl, withDensity_apply _ MeasurableSet.univ]
    rw [Measure.restrict_univ]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      φ.integrable_normed (Filter.Eventually.of_forall φ.nonneg_normed)]
    simpa [ρ, ψ] using φ.integral_normed (μ := volume)
  have g3V : LocallyIntegrable f volume := by
    exact hf.locallyIntegrable
      (by simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p))
  have ja7 : Integrable (fun x => ‖f x‖ ^ p) volume := by
    simpa [kCD] using hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have giU : Integrable ψ volume := by
    simpa [ψ] using φ.integrable_normed
  have hψ_cont : Qi ψ := by
    simpa [ψ] using φ.continuous_normed
  have cXH : Qb ψ := by
    simpa [ψ] using φ.hasCompactSupport_normed (μ := volume)
  have ja8 :
      Qi (((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) : E → ℝ) := by
    exact cXH.continuous_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) hψ_cont g3V
  have dB5 :
      ∀ x : E,
        ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ^ p ≤
          (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) x := by
    intro x
    have nD5 :
        ConvolutionExistsAt ψ f x (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      exact (cXH.convolutionExists_left (L := ContinuousLinearMap.lsmul ℝ ℝ) hψ_cont g3V) x
    have nD6 :
        ConvolutionExistsAt ψ (fun y => ‖f y‖ ^ p) x (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      exact (cXH.convolutionExists_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) hψ_cont ja7.locallyIntegrable) x
    have nD7 :
        ((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x) = ∫ y, f (x - y) ∂ν := by
      rw [show ν = volume.withDensity ρ by rfl]
      rw [integral_withDensity_eq_integral_toReal_smul dLt dLu]
      rw [MeasureTheory.convolution_def]
      refine integral_congr_ae ?_
      filter_upwards with y
      simp [ρ, ψ, ContinuousLinearMap.lsmul_apply, smul_eq_mul, φ.nonneg_normed y, mul_comm]
    have aekR :
        Integrable (fun y => (ρ y).toReal * ‖f (x - y)‖) volume := by
      refine nD5.integrable.norm.congr ?_
      filter_upwards with y
      simp [ρ, ψ, ContinuousLinearMap.lsmul_apply, smul_eq_mul, φ.nonneg_normed y]
    have ja2 :
        Integrable (fun y => ‖f (x - y)‖) ν := by
      exact (MeasureTheory.integrable_withDensity_iff_integrable_smul' dLt dLu).2 <| by
        simpa [ρ, ψ, φ.nonneg_normed] using aekR
    have aekS :
        Integrable (fun y => (ρ y).toReal * ‖f (x - y)‖ ^ p) volume := by
      refine nD6.integrable.congr ?_
      filter_upwards with y
      simp [ρ, ψ, ContinuousLinearMap.lsmul_apply, smul_eq_mul, φ.nonneg_normed y, mul_comm]
    have aekT :
        Integrable (fun y => ‖f (x - y)‖ ^ p) ν := by
      exact (MeasureTheory.integrable_withDensity_iff_integrable_smul' dLt dLu).2 <| by
        simpa [ρ, ψ, φ.nonneg_normed] using aekS
    have aekU : ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ≤ ∫ y, ‖f (x - y)‖ ∂ν := by
      rw [nD7]
      exact MeasureTheory.norm_integral_le_integral_norm _
    have ja9 :
        (∫ y, ‖f (x - y)‖ ∂ν) ^ p ≤ ∫ y, ‖f (x - y)‖ ^ p ∂ν := by
      have hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => t ^ p) := convexOn_rpow hp
      have hcont : Qc (fun t : ℝ => t ^ p) (Set.Ici (0 : ℝ)) := by
        exact continuousOn_id.rpow_const (by
          intro t ht
          exact Or.inr hp_pos.le)
      have hmem : ∀ᵐ y ∂ν, ‖f (x - y)‖ ∈ Set.Ici (0 : ℝ) := by
        filter_upwards with y
        exact norm_nonneg _
      exact hconv.map_integral_le hcont isClosed_Ici hmem ja2 aekT
    calc
      ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ^ p
          ≤ (∫ y, ‖f (x - y)‖ ∂ν) ^ p := by
            exact Real.rpow_le_rpow (norm_nonneg _) aekU hp_pos.le
      _ ≤ ∫ y, ‖f (x - y)‖ ^ p ∂ν := ja9
      _ = ∫ y, ψ y * ‖f (x - y)‖ ^ p ∂volume := by
            rw [show ν = volume.withDensity ρ by rfl]
            rw [integral_withDensity_eq_integral_toReal_smul dLt dLu]
            refine integral_congr_ae ?_
            filter_upwards with y
            simp [ρ, ψ, φ.nonneg_normed y, mul_comm]
      _ = (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) x := by
            simp [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, mul_comm]
  have sdb :
      Integrable (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) volume := by
    exact giU.integrable_convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) ja7
  have giS :
      Integrable (fun x =>
        ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ^ p) volume := by
    refine Integrable.mono' sdb ?_ ?_
    · exact (ja8.norm.rpow_const (by intro x; exact Or.inr hp_pos.le)).aestronglyMeasurable
    · filter_upwards with x
      have hnonneg : 0 ≤ |((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)| ^ p := by
        positivity
      simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using dB5 x
  have eF7 :
      ∫ x, ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ^ p ∂volume ≤
        ∫ x, (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) x ∂volume := by
    refine integral_mono_ae giS sdb ?_
    filter_upwards with x
    exact dB5 x
  have nD8 :
      ∫ x, (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) x ∂volume =
        ∫ x, ‖f x‖ ^ p ∂volume := by
    calc
      ∫ x, (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) x ∂volume
          = (∫ x, ψ x ∂volume) * (∫ x, ‖f x‖ ^ p ∂volume) := by
              simpa [ContinuousLinearMap.lsmul_apply, mul_comm, mul_left_comm, mul_assoc] using
                (MeasureTheory.integral_convolution
                  (L := ContinuousLinearMap.lsmul ℝ ℝ)
                  (μ := volume) (ν := volume) giU ja7)
      _ = ∫ x, ‖f x‖ ^ p ∂volume := by
            simp [ψ, φ.integral_normed (μ := volume)]
  have nD9 :
      MemLp ((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) : E → ℝ)
        (ENNReal.ofReal p) volume := by
    exact (MeasureTheory.integrable_norm_rpow_iff
      ja8.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top).1 <| by
        simpa [kCD] using giS
  calc
    eLpNorm ((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) : E → ℝ)
        (ENNReal.ofReal p) volume
      = ENNReal.ofReal ((∫ x, ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ^ p ∂volume) ^
        p⁻¹) := by
          simpa [kCD] using
            nD9.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((∫ x, ‖f x‖ ^ p ∂volume) ^ p⁻¹) := by
          apply ENNReal.ofReal_le_ofReal
          refine Real.rpow_le_rpow ?_ (eF7.trans_eq nD8) ?_
          · exact integral_nonneg fun _ => by positivity
          · exact inv_nonneg.mpr hp_pos.le
    _ = eLpNorm f (ENNReal.ofReal p) volume := by
          symm
          simpa [kCD] using hf.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top
omit [NeZero d] in
private theorem aekV
    (φ : ContDiffBump (0 : E)) {f g : E → ℝ}
    (g3V : LocallyIntegrable f volume) (di7 : LocallyIntegrable g volume) :
    (fun x =>
      ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
        ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) =
    (fun x =>
      ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => f y - g y) x) := by
  ext x
  have nD5 := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed g3V
  have aekW := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed di7
  have hf_int :
      Integrable (fun t => φ.normed volume t * f (x - t)) volume := by
    exact (nD5 x).congr <| Eventually.of_forall fun t => by
      simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hg_int :
      Integrable (fun t => φ.normed volume t * g (x - t)) volume := by
    exact (aekW x).congr <| Eventually.of_forall fun t => by
      simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub hf_int hg_int]
  congr 1
  ext t
  ring
omit [NeZero d] in
private theorem aekX
    (φ : ContDiffBump (0 : E))
    {p : ℝ} (hp : 1 ≤ p) {f g : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal p) volume) :
    eLpNorm
      (fun x =>
        ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
          ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
      (ENNReal.ofReal p) volume ≤
      eLpNorm (fun x => f x - g x) (ENNReal.ofReal p) volume := by
  rw [aekV (d := d) φ
    (hf.locallyIntegrable (by
      simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)))
    (hg.locallyIntegrable (by
      simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)))]
  exact aekQ (d := d) φ hp (hf.sub hg)
omit [NeZero d] in
private theorem aekY
    {p : ℝ} (hp : 1 ≤ p) {g : E → ℝ}
    (hg_cont : Qi g) (giV : Qb g) :
    Tendsto
      (fun n =>
        eLpNorm
          (fun x =>
            ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x
              -
              g x)
          (ENNReal.ofReal p) volume)
      atTop (nhds 0) := by
  let _ := hp
  let S : Set E := Metric.cthickening 1 (tsupport g)
  let T : Set E := Metric.cthickening (1 + 1) (tsupport g)
  have sdc : Qn S := giV.isCompact.cthickening (r := 1)
  have aekZ : Qn T := giV.isCompact.cthickening (r := 1 + 1)
  have hS_meas : Qv S := sdc.measurableSet
  have hS_finite : volume S < ∞ := sdc.measure_lt_top
  have aek0 : S ⊆ T := by
    simpa [S, T] using (cthickening_mono (show (1 : ℝ) ≤ 1 + 1 by norm_num) (tsupport g))
  have aek1 : Function.support g ⊆ S := by
    intro x hx
    exact Metric.mem_cthickening_of_dist_le (x := x) (y := x) (δ := 1)
      (tsupport g) (subset_tsupport g hx) (by simp)
  have huc : UniformContinuousOn g T := aekZ.uniformContinuousOn_of_continuous
    hg_cont.continuousOn
  refine ENNReal.tendsto_nhds_zero.2 ?_
  intro ε hε
  by_cases hε_top : ε = ∞
  · filter_upwards with n
    simp [hε_top]
  let εr : ℝ := ε.toReal
  have nEa : 0 < εr := ENNReal.toReal_pos hε.ne' hε_top
  let M : ℝ≥0∞ := volume S ^ ((1 : ℝ) / (ENNReal.ofReal p).toReal)
  have hM_top : M ≠ ∞ := by
    simp [M, hS_finite.ne]
  let C : ℝ := M.toReal + 1
  have hC_pos : 0 < C := by
    have ely : 0 ≤ M.toReal := ENNReal.toReal_nonneg
    dsimp [C]
    linarith
  let ε0 : ℝ := εr / C
  have nEb : 0 < ε0 := by
    dsimp [ε0]
    positivity
  rcases Metric.uniformContinuousOn_iff.mp huc ε0 nEb with ⟨δ0, aek2, hδ0⟩
  let δ : ℝ := min δ0 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min aek2 zero_lt_one
  have cQ :
      ∀ᶠ n in atTop, (aE0 (d := d) n).rOut < δ := by
    exact (tendsto_order.1 sc9).2 _ hδ_pos
  filter_upwards [cQ] with n hn
  have nEc : (aE0 (d := d) n).rOut ≤ 1 := by
    exact le_trans hn.le (min_le_right _ _)
  have aek3 :
      Function.support
          (((aE0 (d := d) n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
        ⊆ S := by
    intro x hx
    have hts :
        tsupport
            (((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g))
          ⊆ S := by
      refine (kCC (d := d) (aE0 (d := d) n)
        giV).trans ?_
      simpa [S] using cthickening_mono nEc (tsupport g)
    exact hts (subset_tsupport _ hx)
  have hdist :
      ∀ x : E,
        dist
            (((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
              x)
            (g x) ≤ ε0 := by
    intro x
    by_cases hx : x ∈ S
    · have hxT : x ∈ T := aek0 hx
      refine (aE0 (d := d) n).dist_normed_convolution_le hg_cont.aestronglyMeasurable ?_
      intro y hy
      have hyT : y ∈ T := by
        have hyS :
            y ∈ Metric.cthickening 1 S := by
          refine Metric.mem_cthickening_of_dist_le (x := y) (y := x) (δ := 1) S hx ?_
          exact le_trans hy.le nEc
        have iQJ : y ∈ Metric.cthickening 1 (Metric.cthickening 1 (tsupport g)) := by
          simpa [S] using hyS
        have aek4 : y ∈ Metric.cthickening (1 + 1) (tsupport g) := by
          simpa [S, cthickening_cthickening (show (0 : ℝ) ≤ 1 by positivity)
            (show (0 : ℝ) ≤ 1 by positivity) (tsupport g)] using iQJ
        simpa [T] using aek4
      exact (hδ0 y hyT x hxT (lt_of_lt_of_le hy (le_trans hn.le (min_le_left _ _)))).le
    · have aek5 :
          (((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
            = 0 := by
        exact di6
          (Ω := S)
          ((kCC (d := d) (aE0 (d := d) n)
            giV).trans
            (by simpa [S] using cthickening_mono nEc (tsupport g)))
          hx
      have hgx : g x = 0 := di6 (Ω := S)
        (show tsupport g ⊆ S by
          intro y hy
          exact Metric.mem_cthickening_of_dist_le (x := y) (y := y) (δ := 1)
            (tsupport g) hy (by simp))
        hx
      simp [aek5, hgx, nEb.le]
  have hbound :
      eLpNorm
        (fun x =>
          ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
            g x)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ε0 * M := by
    refine eLpNorm_sub_le_of_dist_bdd
      (μ := volume) (p := ENNReal.ofReal p) (s := S) (hp := by simp) hS_meas nEb.le hdist ?_ ?_
    · intro x hx
      exact aek3 hx
    · exact aek1
  have hfinal :
      ENNReal.ofReal ε0 * M < ε := by
    have hM_eq : M = ENNReal.ofReal (M.toReal) := by
      exact (ENNReal.ofReal_toReal hM_top).symm
    have aek6 : ε0 * M.toReal < εr := by
      dsimp [ε0, C]
      have aek7 : M.toReal / (M.toReal + 1) < 1 := by
        have ely : 0 ≤ M.toReal := ENNReal.toReal_nonneg
        have aek8 : 0 < M.toReal + 1 := by linarith
        have aek9 : M.toReal < M.toReal + 1 := by linarith
        exact (div_lt_one aek8).2 aek9
      have aela : εr * (M.toReal / (M.toReal + 1)) < εr := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          (mul_lt_mul_of_pos_left aek7 nEa)
      have aJ9 :
          εr / (M.toReal + 1) * M.toReal = εr * (M.toReal / (M.toReal + 1)) := by
        field_simp [show M.toReal + 1 ≠ 0 by linarith]
      simpa [aJ9] using aela
    have aelb :
        ENNReal.ofReal ε0 * M < ENNReal.ofReal εr := by
      rw [hM_eq, ← ENNReal.ofReal_mul (show 0 ≤ ε0 by positivity),
        ENNReal.ofReal_lt_ofReal_iff nEa]
      exact aek6
    simpa [εr, hε_top] using aelb
  exact hbound.trans hfinal.le
omit [NeZero d] in
private theorem sdd
    {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    Tendsto
      (fun n =>
        eLpNorm
          (fun x =>
            ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x
              -
              f x)
          (ENNReal.ofReal p) volume)
      atTop (nhds 0) := by
  refine ENNReal.tendsto_nhds_zero.2 ?_
  intro ε hε
  by_cases hε_top : ε = ∞
  · filter_upwards with n
    simp [hε_top]
  let εr : ℝ := ε.toReal
  have nEa : 0 < εr := ENNReal.toReal_pos hε.ne' hε_top
  have sde : 0 < εr / 3 := by positivity
  obtain ⟨g, giV, buL, hfg⟩ :=
    hf.exist_eLpNorm_sub_le (by simp) (by
      simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p))
      sde
  have hg_memLp : MemLp g (ENNReal.ofReal p) volume :=
    buL.continuous.memLp_of_hasCompactSupport giV
  have hmid :
      Tendsto
        (fun n =>
          eLpNorm
            (fun x =>
              ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x -
                g x)
            (ENNReal.ofReal p) volume)
        atTop (nhds 0) :=
    aekY (d := d) hp buL.continuous giV
  have aelc :
      ∀ n,
        eLpNorm
          (fun x =>
            ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x
              -
              ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x)
          (ENNReal.ofReal p) volume ≤
          eLpNorm (fun x => f x - g x) (ENNReal.ofReal p) volume := by
    intro n
    exact aekX (d := d) (aE0 (d := d) n) hp hf hg_memLp
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hmid (ENNReal.ofReal (εr / 3))
      (ENNReal.ofReal_pos.mpr sde)] with n hn
  have d1X : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  have arH :
      Qi
        (fun x =>
          ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (fun y => f y - g y)) x) := by
    exact (aE0 (d := d) n).hasCompactSupport_normed.continuous_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (aE0 (d := d) n).continuous_normed ((hf.sub hg_memLp).locallyIntegrable d1X)
  have sdg :
      Qi
        (fun x =>
          ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
            x) := by
    exact (aE0 (d := d) n).hasCompactSupport_normed.continuous_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (aE0 (d := d) n).continuous_normed (hg_memLp.locallyIntegrable d1X)
  have hF_cont :
      Qi
        (fun x =>
          ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
            x) := by
    exact (aE0 (d := d) n).hasCompactSupport_normed.continuous_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (aE0 (d := d) n).continuous_normed (hf.locallyIntegrable d1X)
  have afHN :
      AEStronglyMeasurable
        (fun x =>
          ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (fun y => f y - g y)) x)
        volume := arH.aestronglyMeasurable
  have sdh :
      AEStronglyMeasurable
        (fun x =>
          ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
        volume := hF_cont.aestronglyMeasurable.sub sdg.aestronglyMeasurable
  have sdi :
      AEStronglyMeasurable
        (fun x =>
          ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
            g x)
        volume := sdg.aestronglyMeasurable.sub hg_memLp.aestronglyMeasurable
  have aeld :
      AEStronglyMeasurable (fun x => g x - f x) volume :=
    hg_memLp.aestronglyMeasurable.sub hf.aestronglyMeasurable
  have htri :
      eLpNorm
        (fun x =>
          ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            f x)
        (ENNReal.ofReal p) volume ≤
      eLpNorm
        (fun x =>
          ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
        (ENNReal.ofReal p) volume +
      eLpNorm
        (fun x =>
          ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
            g x)
        (ENNReal.ofReal p) volume +
      eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
    have hdecomp :
        (fun x =>
          ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            f x) =
        (fun x =>
          ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
              +
        (fun x =>
          ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
            g x) +
        (fun x => g x - f x) := by
      ext x
      simp [sub_eq_add_neg, add_assoc, add_comm]
      ring
    rw [hdecomp]
    calc
      eLpNorm
          ((fun x =>
            ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x
              -
              ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x) +
            (fun x =>
              ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x -
                g x) +
            (fun x => g x - f x))
          (ENNReal.ofReal p) volume
          ≤
        eLpNorm
            ((fun x =>
              ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
                x -
                ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                  g) x) +
            (fun x =>
              ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x -
                g x))
            (ENNReal.ofReal p) volume +
          eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
            exact eLpNorm_add_le (sdh.add sdi) aeld d1X
      _ ≤
        eLpNorm
          (fun x =>
            ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x
              -
              ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x)
          (ENNReal.ofReal p) volume +
        eLpNorm
          (fun x =>
            ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x
              -
              g x)
          (ENNReal.ofReal p) volume +
        eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
          gcongr
          exact eLpNorm_add_le sdh sdi d1X
  have o9 :
      eLpNorm
          (fun x =>
            ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x
              -
              ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x)
          (ENNReal.ofReal p) volume +
        eLpNorm
          (fun x =>
            ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x
              -
              g x)
          (ENNReal.ofReal p) volume +
        eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume ≤
      (ENNReal.ofReal (εr / 3) + ENNReal.ofReal (εr / 3)) + ENNReal.ofReal (εr / 3) := by
    have hfg' : eLpNorm (fun x => f x - g x) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal
      (εr / 3) := by
      rw [show (fun x => f x - g x) = f - g by rfl]
      exact hfg
    have hgf' : eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal
      (εr / 3) := by
      have hEq :
          eLpNorm (fun x => f x - g x) (ENNReal.ofReal p) volume =
            eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
        rw [show (fun x => f x - g x) = f - g by rfl,
          show (fun x => g x - f x) = g - f by rfl]
        exact eLpNorm_sub_comm f g (ENNReal.ofReal p) volume
      rw [← hEq]
      exact hfg'
    have afHO :
        eLpNorm
            (fun x =>
              ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
                x -
                ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                  g) x)
            (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (εr / 3) := (aelc n).trans hfg'
    calc
      eLpNorm
          (fun x =>
            ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x
              -
              ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x)
          (ENNReal.ofReal p) volume +
        eLpNorm
          (fun x =>
            ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x
              -
              g x)
          (ENNReal.ofReal p) volume +
        eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume
          ≤
        ENNReal.ofReal (εr / 3) +
          eLpNorm
            (fun x =>
              ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
                x -
                g x)
            (ENNReal.ofReal p) volume +
          eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
            gcongr
      _ ≤ ENNReal.ofReal (εr / 3) + ENNReal.ofReal (εr / 3) +
            eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
            gcongr
      _ ≤ ENNReal.ofReal (εr / 3) + ENNReal.ofReal (εr / 3) +
            ENNReal.ofReal (εr / 3) := by
            gcongr
      _ = (ENNReal.ofReal (εr / 3) + ENNReal.ofReal (εr / 3)) +
            ENNReal.ofReal (εr / 3) := by ac_rfl
  calc
    eLpNorm
      (fun x =>
        ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
          f x)
      (ENNReal.ofReal p) volume
        ≤
      eLpNorm
        (fun x =>
          ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
        (ENNReal.ofReal p) volume +
      eLpNorm
        (fun x =>
          ((aE0 (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
            g x)
        (ENNReal.ofReal p) volume +
      eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := htri
    _ ≤ (ENNReal.ofReal (εr / 3) + ENNReal.ofReal (εr / 3)) + ENNReal.ofReal (εr / 3) := o9
    _ ≤ ε := by
        have hsum : (εr / 3 + εr / 3) + εr / 3 = εr := by ring
        rw [← ENNReal.ofReal_add (by positivity : 0 ≤ εr / 3) (by positivity : 0 ≤ εr / 3),
          ← ENNReal.ofReal_add (by positivity : 0 ≤ εr / 3 + εr / 3) (by positivity : 0 ≤ εr / 3)]
        simp [hsum, εr, hε_top]
omit [NeZero d] in
private theorem kB6
    {u g φ : E → ℝ} {i : Fin d}
    (aaj : aaK i g u Set.univ)
    (aBv : Qe ℝ (⊤ : ℕ∞) φ)
    (bNZ : Qb φ) :
    ∀ x,
      ((fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
        (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  intro x
  let T : Homeomorph E E := (Homeomorph.neg E).trans (Homeomorph.addLeft x)
  let ψ : E → ℝ := φ ∘ T
  have bsg : Qe ℝ (⊤ : ℕ∞) ψ := by
    change Qe ℝ (⊤ : ℕ∞) (φ ∘ (T : E → E))
    rw [show (T : E → E) = fun t => x + -t by
      funext t
      rfl]
    exact aBv.comp (contDiff_const.add contDiff_id.neg)
  have c6D : Qb ψ := by
    simpa [ψ, T, Function.comp] using bNZ.comp_homeomorph T
  have key := aaj ψ bsg c6D (by simp)
  have hderiv :
      ∀ t,
        (fderiv ℝ ψ t) (EuclideanSpace.single i 1) =
          - (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) := by
    intro t
    have hfd :
        Jh ψ
          (((fderiv ℝ φ (x + -t)).comp ((0 : E →L[ℝ] E) - 1)) : E →L[ℝ] ℝ) t := by
      change Jh (φ ∘ (T : E → E)) _ t
      rw [show (T : E → E) = fun z => x + -z by
        funext z
        rfl]
      have hcomp := (aBv.differentiable
          (show (((⊤ : ℕ∞) : WithTop ℕ∞)) ≠ 0 by simp) (x + -t)).hasFDerivAt.comp t
        ((hasFDerivAt_const x t).add (hasFDerivAt_id t).neg)
      exact hcomp.congr_fderiv (by
        ext z
        simp)
    calc
      (fderiv ℝ ψ t) (EuclideanSpace.single i 1)
        = (((fderiv ℝ φ (x + -t)).comp ((0 : E →L[ℝ] E) - 1))
            (EuclideanSpace.single i 1)) := by
              rw [hfd.fderiv]
      _ = (fderiv ℝ φ (x + -t))
            (((0 : E →L[ℝ] E) - 1) (EuclideanSpace.single i 1)) := by
              rfl
      _ = (fderiv ℝ φ (x + -t)) (- EuclideanSpace.single i 1) := by
            simp
      _ = - (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) := by
            simp
  have hkey :
      ∫ t, g t * ψ t ∂volume =
        ∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
    have aecc :
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume =
          -∫ t, g t * ψ t ∂volume := by
      simpa [Measure.restrict_univ] using key
    have aecd :
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume =
          -∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
      calc
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume
          = ∫ t, -(u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1)) ∂volume := by
              refine integral_congr_ae ?_
              filter_upwards with t
              rw [hderiv t]
              ring
        _ = -∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
              rw [integral_neg]
    linarith
  calc
      ((fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x
      = ∫ t, u t * (fderiv ℝ φ (x - t)) (EuclideanSpace.single i 1) ∂volume := by
          simpa [smul_eq_mul, mul_comm] using
            (MeasureTheory.convolution_lsmul_swap
              (f := fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) (g := u) (x := x)
              (μ := volume))
    _ = ∫ t, g t * ψ t ∂volume := hkey.symm
    _ = (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
          simpa [ψ, T, Function.comp, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
            smul_eq_mul, mul_comm] using
            (MeasureTheory.convolution_lsmul_swap (f := φ) (g := g) (x := x) (μ := volume)).symm
theorem jvm
    {p : ℝ} (hp : 1 < p)
    {u : E → ℝ}
    (hw : aLN (ENNReal.ofReal p) u Set.univ)
    (cxI : Qb u) :
    ∃ φ : ℕ → E → ℝ,
      (∀ n, Qe ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, Qb (φ n)) ∧
      (∀ n,
        tsupport (φ n) ⊆
          Metric.cthickening (aE0 (d := d) n).rOut (tsupport u)) ∧
      Tendsto
        (fun n => eLpNorm (fun x => φ n x - u x) (ENNReal.ofReal p) volume)
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.ak8 x i)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0)) := by
  let _ := (inferInstance : NeZero d)
  have hp_le : 1 ≤ p := le_of_lt hp
  have d1X : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal hp_le : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  have elQ : MemLp u (ENNReal.ofReal p) volume := by
    simpa [Measure.restrict_univ] using hw.memLp
  let φ : ℕ → E → ℝ := fun n =>
    ((aE0 (d := d) n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (aE0 (d := d) n).hasCompactSupport_normed.contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      ((aE0 (d := d) n).contDiff_normed)
      (elQ.locallyIntegrable d1X)
  · intro n
    apply HasCompactSupport.intro'
      (K := Metric.cthickening (aE0 (d := d) n).rOut (tsupport u))
      (cxI.isCompact.cthickening (r := (aE0 (d := d) n).rOut))
      (cxI.isCompact.cthickening (r := (aE0 (d := d) n).rOut)).isClosed
    intro x hx
    exact di6
      (Ω := Metric.cthickening (aE0 (d := d) n).rOut (tsupport u))
      (kCC
        (d := d) (aE0 (d := d) n) cxI)
      hx
  · intro n
    exact kCC
      (d := d) (aE0 (d := d) n) cxI
  · simpa [φ] using
      sdd (d := d) hp_le elQ
  · intro i
    have aele : MemLp (fun y => hw.ak8 y i) (ENNReal.ofReal p) volume := by
      simpa [Measure.restrict_univ] using hw.aJC i
    have hEq :
        (fun n =>
          eLpNorm
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.ak8 x i)
            (ENNReal.ofReal p) volume) =
          fun n =>
            eLpNorm
              (fun x =>
                ((aE0 (d := d) n).normed volume
                  ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => hw.ak8 y i)) x -
                  hw.ak8 x i)
              (ENNReal.ofReal p) volume := by
      funext n
      refine eLpNorm_congr_ae ?_
      filter_upwards with x
      let bump : E → ℝ := (aE0 (d := d) n).normed volume
      let cXL : E → E →L[ℝ] ℝ := fderiv ℝ bump
      let ei : E := EuclideanSpace.single i 1
      have sdj : Qe ℝ 1 bump := by
        simpa [bump] using
          ((aE0 (d := d) n).contDiff_normed : Qe ℝ 1
            ((aE0 (d := d) n).normed volume))
      have hfd :=
        (aE0 (d := d) n).hasCompactSupport_normed.hasFDerivAt_convolution_left
          (L := ContinuousLinearMap.lsmul ℝ ℝ)
          sdj
          (elQ.locallyIntegrable d1X) x
      have aelf : Qi cXL := by
        simpa [cXL, bump] using sdj.continuous_fderiv one_ne_zero
      have aelg : Qb cXL := by
        simpa [cXL, bump] using
          ((aE0 (d := d) n).hasCompactSupport_normed.fderiv (𝕜 := ℝ))
      have eoj :
          (fderiv ℝ (φ n) x) ei =
            (((cXL ⋆[
                ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ), volume] u) x)
                ei) := by
        simpa [φ, bump, cXL, ei] using
          congrArg (fun A : E →L[ℝ] ℝ => A ei) hfd.fderiv
      have aelh :
          (((cXL ⋆[
              ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ), volume] u) x) ei) =
            (((fun y => (fderiv ℝ bump y) ei)
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x) := by
        calc
          (((cXL ⋆[
              ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ), volume] u) x) ei)
              =
            ((u ⋆[
              ContinuousLinearMap.precompR E (ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] cXL) x)
                ei := by
                simpa [ContinuousLinearMap.precompL, cXL] using
                  congrArg (fun F => F x ei)
                    (MeasureTheory.convolution_flip
                      (L := ContinuousLinearMap.precompR E (ContinuousLinearMap.lsmul ℝ ℝ).flip)
                      (μ := volume) (f := u) (g := cXL))
          _ = (u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (fun y => cXL y ei)) x := by
                simpa [cXL, bump] using
                  (MeasureTheory.convolution_precompR_apply
                    (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
                    (μ := volume) (f := u) (g := cXL)
                    (hf := elQ.locallyIntegrable d1X)
                    (hcg := aelg) (hg := aelf) (x₀ := x) (x := ei))
          _ = (((fun y => cXL y ei) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x) := by
                simpa [smul_eq_mul, mul_comm] using
                  congrArg (fun F => F x)
                    ((MeasureTheory.convolution_flip
                      (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
                      (μ := volume) (f := u) (g := fun y => cXL y ei)).symm)
      calc
        (fderiv ℝ (φ n) x) ei - hw.ak8 x i
          = (((cXL ⋆[
                ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ), volume] u) x)
                ei) - hw.ak8 x i := by
                  rw [eoj]
        _ = (((fun y =>
              (fderiv ℝ bump y) ei)
                ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x) - hw.ak8 x i := by
                  rw [aelh]
        _ = ((bump)
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => hw.ak8 y i)) x -
                hw.ak8 x i := by
                  simpa [ei] using
                    congrArg (fun z => z - hw.ak8 x i)
                      (kB6
                        (d := d) (i := i) (u := u) (g := fun y => hw.ak8 y i)
                        (φ := bump)
                        (hw.aWg i)
                        (by
                          simpa [bump] using
                            ((aE0 (d := d) n).contDiff_normed :
                              Qe ℝ (⊤ : ℕ∞) ((aE0 (d := d) n).normed volume)))
                        ((aE0 (d := d) n).hasCompactSupport_normed) x)
    exact hEq ▸ sdd (d := d) hp_le aele
omit [NeZero d] in
private lemma aeli
    {K : Set E} {δ : ℝ} (hδ : 0 < δ)
    {η : E → ℝ}
    (gir : ∀ x ∈ Metric.cthickening δ K, η x = 1)
    {x : E} (hx : x ∈ K) (i : Fin d) :
    (fderiv ℝ η x) (EuclideanSpace.single i 1) = 0 := by
  have nBV : η =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x (by linarith : 0 < δ / 2)) ?_
    intro y hy
    rw [Metric.mem_ball] at hy
    have nBW : y ∈ Metric.closedBall x (δ / 2) := by
      rw [Metric.mem_closedBall]
      exact le_of_lt hy
    have nBX : y ∈ Metric.cthickening (δ / 2) K :=
      Metric.closedBall_subset_cthickening hx (δ / 2) nBW
    have nBY : y ∈ Metric.cthickening δ K :=
      Metric.cthickening_mono (by linarith : δ / 2 ≤ δ) K nBX
    exact gir y nBY
  rw [Filter.EventuallyEq.fderiv_eq nBV]
  simp
omit [NeZero d] in
private theorem aelj
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u η : E → ℝ} (hw : aLN p u Ω)
    (hη : Qe ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (cFH : ∀ x, |η x| ≤ C₀)
    (elS : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (i : Fin d) :
    tsupport
        (fun x =>
          (aLN.dmD
            (d := d) (p := p) hp hΩ hw hη hC₀ hC₁ cFH elS).ak8 x i) ⊆
      tsupport η := by
  have fO :
      tsupport (fun x => η x * hw.ak8 x i) ⊆ tsupport η :=
    tsupport_mul_subset_left
  have kJ :
      tsupport (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) ⊆ tsupport η :=
    (tsupport_mul_subset_left :
      tsupport (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) ⊆
        tsupport (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1))).trans <|
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans subset_rfl
  simpa [aLN.dmD, PiLp.toLp_apply, smul_eq_mul] using
    (tsupport_add
      (fun x => η x * hw.ak8 x i)
      (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x)).trans
      (union_subset fO kJ)
theorem aelk
    {Ω K : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {u : E → ℝ}
    (hw : aLN (ENNReal.ofReal p) u Ω)
    (hK_compact : Qn K) (hKΩ : K ⊆ Ω)
    (hu_sub : tsupport u ⊆ K)
    (gDv : ∀ i : Fin d, tsupport (fun x => hw.ak8 x i) ⊆ K) :
    ∃ φ : ℕ → E → ℝ,
      (∀ n, Qe ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, Qb (φ n)) ∧
      (∀ n, tsupport (φ n) ⊆ Ω) ∧
      Tendsto
        (fun n => eLpNorm (fun x => φ n x - u x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.ak8 x i)
              (ENNReal.ofReal p) (volume.restrict Ω))
          atTop (nhds 0)) := by
  have hp_le : 1 ≤ p := le_of_lt hp
  have aell : Qb u := by
    apply HasCompactSupport.intro' (K := K) hK_compact hK_compact.isClosed
    intro x hx
    exact di6 (Ω := K) hu_sub hx
  obtain ⟨δ, hδ_pos, hδΩ⟩ := hK_compact.exists_cthickening_subset_open hΩ hKΩ
  let K' : Set E := Metric.cthickening δ K
  have jba : Qn K' := hK_compact.cthickening (r := δ)
  have aelm : K' ⊆ Ω := hδΩ
  obtain ⟨χ, dwo, eGg, _hχ_range, dLn, nB1⟩ :=
    goU (d := d) jba hΩ aelm
  have aeln : MemLp u (ENNReal.ofReal p) volume := by
    have aelo : Ω.indicator u = u := by
      ext x
      by_cases hx : x ∈ Ω
      · simp [hx]
      · simp [hx, di6 (Ω := Ω) (hu_sub.trans hKΩ) hx]
    rw [← aelo]
    exact (MeasureTheory.memLp_indicator_iff_restrict
      (μ := volume) (s := Ω) (f := u) (p := ENNReal.ofReal p) hΩ.measurableSet).2 hw.memLp
  have aelp :
      ∀ i : Fin d, MemLp (fun x => hw.ak8 x i) (ENNReal.ofReal p) volume := by
    intro i
    have aelq : Ω.indicator (fun x => hw.ak8 x i) = fun x => hw.ak8 x i := by
      ext x
      by_cases hx : x ∈ Ω
      · simp [hx]
      · simp [hx, di6 (Ω := Ω) (gDv i |>.trans hKΩ) hx]
    rw [← aelq]
    exact (MeasureTheory.memLp_indicator_iff_restrict
      (μ := volume) (s := Ω) (f := fun x => hw.ak8 x i) (p := ENNReal.ofReal p)
      hΩ.measurableSet).2 (hw.aJC i)
  let aelr : aLN (ENNReal.ofReal p) u Set.univ := by
    refine
      { memLp := by simpa [Measure.restrict_univ] using aeln
        ak8 := hw.ak8
        aJC := by
          intro i
          simpa [Measure.restrict_univ] using aelp i
        aWg := ?_ }
    · intro i φ aBv bNZ _hφ_sub
      let ψ : E → ℝ := fun x => χ x * φ x
      have bsg : Qe ℝ (⊤ : ℕ∞) ψ := dwo.mul aBv
      have c6D : Qb ψ := by
        rw [show ψ = χ * φ by rfl]
        exact eGg.mul_right
      have nEd : tsupport ψ ⊆ Ω := (tsupport_smul_subset_left χ φ).trans nB1
      have key := hw.aWg i ψ bsg c6D nEd
      let ei : E := EuclideanSpace.single i 1
      have aels :
          ∀ x ∈ K, (fderiv ℝ χ x) ei = 0 := by
        intro x hx
        exact aeli
          (d := d) hδ_pos dLn hx i
      have aelu :
          ∀ x,
            u x * (fderiv ℝ ψ x) ei =
              u x * (fderiv ℝ φ x) ei := by
        intro x
        by_cases hx : x ∈ K
        · have hχx : χ x = 1 := dLn x (Metric.self_subset_cthickening K hx)
          have hdχx : (fderiv ℝ χ x) ei = 0 := aels x hx
          have jaz : Differentiable ℝ χ := dwo.differentiable (by simp)
          have c6B : Differentiable ℝ φ := aBv.differentiable (by simp)
          rw [fderiv_fun_mul jaz.differentiableAt c6B.differentiableAt]
          simp [ei, add_apply, smul_apply,
            smul_eq_mul, hχx, hdχx]
        · have hux : u x = 0 := di6 (Ω := K) hu_sub hx
          simp [hux]
      have aelw :
          ∀ x,
            hw.ak8 x i * ψ x =
              hw.ak8 x i * φ x := by
        intro x
        by_cases hx : x ∈ K
        · have hχx : χ x = 1 := dLn x (Metric.self_subset_cthickening K hx)
          simp [ψ, hχx]
        · have hgx : hw.ak8 x i = 0 :=
            di6 (Ω := K) (gDv i) hx
          simp [ψ, hgx]
      have aelx : tsupport (fun x => (fderiv ℝ ψ x) ei) ⊆ Ω :=
        (tsupport_fderiv_apply_subset ℝ ei).trans nEd
      have aely : ∀ x, x ∉ Ω → u x * (fderiv ℝ ψ x) ei = 0 := by
        intro x hx
        have aelz : (fderiv ℝ ψ x) ei = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun y => (fderiv ℝ ψ y) ei) (fun h => hx (aelx h))
        simp [aelz]
      have aelA : ∀ x, x ∉ Ω → hw.ak8 x i * ψ x = 0 := by
        intro x hx
        have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (nEd h))
        simp [hψx]
      have sdk :
          ∫ x, u x * (fderiv ℝ ψ x) ei ∂volume =
            -∫ x, hw.ak8 x i * ψ x ∂volume := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero aely,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero aelA]
        simpa [Measure.restrict_univ] using key
      have aelB :
          ∫ x, u x * (fderiv ℝ ψ x) ei ∂volume =
            ∫ x, u x * (fderiv ℝ φ x) ei ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards with x
        exact aelu x
      have aelC :
          ∫ x, hw.ak8 x i * ψ x ∂volume =
            ∫ x, hw.ak8 x i * φ x ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards with x
        exact aelw x
      rw [aelB, aelC] at sdk
      simpa [Measure.restrict_univ] using sdk
  rcases jvm (d := d) hp aelr aell with
    ⟨φ, aBv, bNZ, aelD, e7D, e7E⟩
  have aelE :
      ∀ᶠ n in atTop, (aE0 (d := d) n).rOut < δ := by
    exact (tendsto_order.1 (sc9 (d := d))).2 _ hδ_pos
  have cQ :
      ∀ᶠ n in atTop, (aE0 (d := d) n).rOut ≤ δ := by
    exact aelE.mono fun _ hn => hn.le
  rcases Filter.eventually_atTop.1 cQ with ⟨N, hN⟩
  let ψ : ℕ → E → ℝ := fun n => φ (n + N)
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact aBv (n + N)
  · intro n
    exact bNZ (n + N)
  · intro n
    have hle : (aE0 (d := d) (n + N)).rOut ≤ δ := hN (n + N) (Nat.le_add_left _ _)
    exact (aelD (n + N)).trans <|
      (Metric.cthickening_subset_of_subset (aE0 (d := d) (n + N)).rOut hu_sub).trans <|
        (Metric.cthickening_mono hle K).trans hδΩ
  · have aelF :
        Tendsto
          (fun n => eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) volume)
          atTop (nhds 0) := by
      change Tendsto
        ((fun n => eLpNorm (fun x => φ n x - u x) (ENNReal.ofReal p) volume) ∘
          fun n => n + N) atTop (nhds 0)
      exact e7D.comp (tendsto_add_atTop_nat N)
    have aelG :
        ∀ n,
          (0 : ℝ≥0∞) ≤ eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) (volume.restrict Ω) :=
      fun _ => bot_le
    have aelH :
        ∀ n,
          eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) (volume.restrict Ω) ≤
            eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) volume :=
      fun n =>
        eLpNorm_mono_measure (f := fun x => ψ n x - u x) Measure.restrict_le_self
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds aelF aelG aelH
  · intro i
    have aelI :
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.ak8 x i)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0) := by
      change Tendsto
        ((fun n => eLpNorm
          (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.ak8 x i)
          (ENNReal.ofReal p) volume) ∘ fun n => n + N) atTop (nhds 0)
      exact (e7E i).comp (tendsto_add_atTop_nat N)
    have aelJ :
        ∀ n,
          (0 : ℝ≥0∞) ≤
            eLpNorm
              (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.ak8 x i)
              (ENNReal.ofReal p) (volume.restrict Ω) :=
      fun _ => bot_le
    have aelK :
        ∀ n,
          eLpNorm
              (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.ak8 x i)
              (ENNReal.ofReal p) (volume.restrict Ω) ≤
            eLpNorm
              (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.ak8 x i)
              (ENNReal.ofReal p) volume :=
      fun n =>
        eLpNorm_mono_measure
          (f := fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.ak8 x i)
          Measure.restrict_le_self
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds aelI aelJ aelK
theorem ji5
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hu : awB (ENNReal.ofReal p) u Ω)
    (cxI : Qb u)
    (hu_sub : tsupport u ⊆ Ω) :
    aLR (ENNReal.ofReal p) u Ω := by
  have d1X : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal (le_of_lt hp) : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  rcases hu with ⟨elQ, aelL⟩
  choose g hg_memLp cXG using aelL
  let G : E → E := fun x => WithLp.toLp 2 fun i => g i x
  let hw : aLN (ENNReal.ofReal p) u Ω :=
    { memLp := elQ
      ak8 := G
      aJC := hg_memLp
      aWg := cXG }
  obtain ⟨δ, hδ_pos, hδΩ⟩ := cxI.isCompact.exists_cthickening_subset_open hΩ hu_sub
  let K : Set E := Metric.cthickening δ (tsupport u)
  have hK_compact : Qn K := cxI.isCompact.cthickening (r := δ)
  have hKΩ : K ⊆ Ω := hδΩ
  obtain ⟨η, bBH, beN, blX, gir, hη_sub⟩ :=
    goU (d := d) hK_compact hΩ hKΩ
  have cFH : ∀ x, |η x| ≤ 1 := by
    intro x
    rcases blX ⟨x, rfl⟩ with ⟨hx0, hx1⟩
    rw [abs_of_nonneg hx0]
    exact hx1
  have aelM : Qb (fderiv ℝ η) := beN.fderiv (𝕜 := ℝ)
  obtain ⟨Cη, hCη⟩ := aelM.isCompact.exists_bound_of_continuousOn
    ((bBH.continuous_fderiv (by simp)).continuousOn)
  let C₁ : ℝ := max Cη 0
  have sdl : 0 ≤ C₁ := le_max_right _ _
  have elS : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁ := by
    intro x
    by_cases hx : x ∈ tsupport (fderiv ℝ η)
    · exact (hCη x hx).trans (le_max_left _ _)
    · have hzero : fderiv ℝ η x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [C₁, hzero]
  let v : E → ℝ := fun x => η x * u x
  let nEe :=
    aLN.dmD
      (d := d) (p := ENNReal.ofReal p) d1X hΩ hw bBH
      zero_le_one sdl cFH elS
  have aelN : v = u := by
    funext x
    by_cases hx : x ∈ tsupport u
    · have hηx : η x = 1 := gir x (Metric.self_subset_cthickening (tsupport u) hx)
      simp [v, hηx]
    · have hux : u x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [v, hux]
  have aelO : tsupport v ⊆ tsupport η := tsupport_smul_subset_left η u
  have gDv :
      ∀ i : Fin d, tsupport (fun x => nEe.ak8 x i) ⊆ tsupport η := by
    intro i
    exact aelj
      (d := d) (p := ENNReal.ofReal p) d1X hΩ hw bBH zero_le_one sdl cFH
      elS i
  rcases aelk
      (d := d) (Ω := Ω) (K := tsupport η) hΩ hp nEe
      beN.isCompact hη_sub aelO gDv with
    ⟨φ, aBv, bNZ, buH, e7D, e7E⟩
  simpa [v, aelN] using
    aekH nEe φ aBv bNZ buH e7D e7E
end Poincare.Analysis.Sobolev.Weak
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Poincare.Analysis.Sobolev.Weak
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem b0L
    {u : E → ℝ} {O : Set E} {C : ℝ≥0}
    (hO : IsOpen O) (hu : Qx C u O) (w : E) :
    MemLp (fun x => fderiv ℝ u x w) ∞ (volume.restrict O) := by
  obtain ⟨v, hv, heq⟩ := hu.extend_real
  refine (memLp_congr_ae ?_).mp (hv.memLp_lineDeriv (μ := volume.restrict O) w)
  filter_upwards [ae_restrict_mem hO.measurableSet,
    ae_restrict_of_ae (hv.ae_differentiableAt (μ := volume))] with x hx hdx
  have iJ : u =ᶠ[𝓝 x] v := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact heq hy
  rw [hdx.lineDeriv_eq_fderiv, iJ.fderiv_eq]
end Poincare.Analysis.Sobolev.Weak
end
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ContDiff
namespace Poincare.Analysis.bkf
theorem aeMb {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qs L f) (m : ℝ) (v : ℝ≥0) : Integrable f (gaussianReal m v) := by
  have hi : Integrable (fun z : ℝ ↦ |z|) (gaussianReal m v) := by
    simpa only [id_eq, Real.norm_eq_abs] using
      (memLp_id_gaussianReal (μ := m) (v := v) 1).integrable (by norm_num) |>.norm
  apply ((integrable_const |f 0|).add (hi.const_mul (L : ℝ))).mono'
    hf.continuous.aestronglyMeasurable
  filter_upwards [] with z
  have h := hf.dist_le_mul z 0
  simp only [Real.dist_eq, sub_zero] at h
  have htri := abs_add_le (f 0) (f z - f 0)
  simp only [add_sub_cancel] at htri
  exact htri.trans (add_le_add_right h _)
theorem nIH {f : ℝ → ℝ}
    (hf : Qi f) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    aYH f t x = ∫ z, f (x + z) ∂gaussianReal 0 ⟨2 * t, by positivity⟩ := by
  have hmap : (gaussianReal 0 1).map (fun z ↦ Real.sqrt (2 * t) * z) =
      gaussianReal 0 ⟨2 * t, by positivity⟩ := by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    apply Subtype.ext
    exact Real.sq_sqrt (by positivity)
  have hc : Continuous (fun z ↦ f (x + z)) := hf.comp (by fun_prop)
  rw [← hmap, integral_map (by fun_prop) hc.aestronglyMeasurable]
  rfl
theorem nII {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qs L f) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : ℝ) :
    aYH (aYH f t) s x = aYH f (s + t) x := by
  let vs : ℝ≥0 := ⟨2 * s, by positivity⟩
  let vt : ℝ≥0 := ⟨2 * t, by positivity⟩
  have hfc : Qs L (fun z ↦ f (x + z)) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [Real.dist_eq, add_sub_add_left_eq_sub] using hf.dist_le_mul (x + z) (x + w)
  have hi : Integrable (fun z ↦ f (x + z)) ((gaussianReal 0 vs) ∗ (gaussianReal 0 vt)) := by
    rw [gaussianReal_conv_gaussianReal]
    exact aeMb hfc _ _
  calc
    aYH (aYH f t) s x =
        ∫ z, aYH f t (x + z) ∂gaussianReal 0 vs :=
      nIH (g4u hf t).continuous hs x
    _ = ∫ z, ∫ w, f (x + (z + w)) ∂gaussianReal 0 vt ∂gaussianReal 0 vs := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [nIH hf.continuous ht]
      simp only [add_assoc, vt]
    _ = ∫ z, f (x + z) ∂((gaussianReal 0 vs) ∗ (gaussianReal 0 vt)) := (integral_conv hi).symm
    _ = aYH f (s + t) x := by
      rw [gaussianReal_conv_gaussianReal, zero_add,
        nIH hf.continuous (add_nonneg hs ht)]
      congr 2
      apply Subtype.ext
      change 2 * s + 2 * t = 2 * (s + t)
      ring
theorem kSy {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qs L f) (hdf : Jf ℝ f)
    {t : ℝ} (ht : 0 < t) : Qe ℝ ∞ (aYH f t) := by
  have hn (n : ℕ) : ∀ {L : ℝ≥0} {f : ℝ → ℝ}, Qs L f →
      Jf ℝ f → ∀ {t : ℝ}, 0 < t → Qe ℝ n (aYH f t) := by
    intro L f hf hdf t ht
    induction n generalizing L f t with
    | zero => exact contDiff_zero.mpr (g4u hf t).continuous
    | succ n ih =>
      have hh : 0 < t / 2 := by positivity
      have hd : Jf ℝ (aYH f (t / 2)) :=
        fun x ↦ (g4v hf hdf _ x).differentiableAt
      have hdd : Jf ℝ (deriv (aYH f (t / 2))) :=
        fun x ↦ (jcz hf hdf hh x).differentiableAt
      have heq : deriv (aYH f t) =
          aYH (deriv (aYH f (t / 2))) (t / 2) := by
        have hsplit : aYH f t =
            aYH (aYH f (t / 2)) (t / 2) := by
          funext x
          rw [nII hf hh.le hh.le, add_halves]
        rw [hsplit]
        funext x
        exact (g4v (g4u hf _) hd _ x).deriv
      rw [Nat.cast_add, Nat.cast_one]
      apply contDiff_succ_iff_deriv.mpr
      refine ⟨fun x ↦ (g4v hf hdf t x).differentiableAt, ?_, ?_⟩
      · simp
      · rw [heq]
        exact ih (sjk hf hdf hh) hdd hh
  exact contDiff_infty.mpr fun n ↦ hn n hf hdf ht
theorem aeMc (k : ℕ)
    {L : ℝ≥0} {f : ℝ → ℝ} (hf : Qs L f) (hdf : Jf ℝ f)
    {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ≥0, Qs C (deriv^[k] (aYH f t)) := by
  induction k generalizing L f t with
  | zero => exact ⟨L, g4u hf t⟩
  | succ k ih =>
    have hh : 0 < t / 2 := by positivity
    have hd : Jf ℝ (aYH f (t / 2)) :=
      fun x ↦ (g4v hf hdf _ x).differentiableAt
    have hdd : Jf ℝ (deriv (aYH f (t / 2))) :=
      fun x ↦ (jcz hf hdf hh x).differentiableAt
    have heq : deriv (aYH f t) =
        aYH (deriv (aYH f (t / 2))) (t / 2) := by
      have hsplit : aYH f t =
          aYH (aYH f (t / 2)) (t / 2) := by
        funext x
        rw [nII hf hh.le hh.le, add_halves]
      rw [hsplit]
      funext x
      exact (g4v (g4u hf _) hd _ x).deriv
    rw [Function.iterate_succ_apply, heq]
    exact ih (sjk hf hdf hh) hdd hh
end Poincare.Analysis.bkf
end
section
noncomputable section
open Set
namespace Poincare.ODE.Jacobi
def a5b (K : ℝ) : ℝ :=
  (2 + max K 0 * Real.exp (max K 0 + 1))⁻¹
theorem eKy (K : ℝ) : 0 < a5b K := by
  unfold a5b
  positivity
theorem siW (K : ℝ) : a5b K ≤ 1 / 2 := by
  unfold a5b
  rw [inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_add_of_nonneg_right (mul_nonneg (le_max_right K 0) (Real.exp_pos _).le)
theorem tsc {K c : ℝ} (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hcr : c ≤ a5b K) : K * c ^ 2 ≤ 1 := by
  have hr : 0 ≤ a5b K := (eKy K).le
  have hc1 : c ≤ 1 := hcr.trans ((siW K).trans (by norm_num))
  have e5m : c ^ 2 ≤ a5b K := le_trans (by nlinarith) hcr
  have hden : 0 < 2 + K * Real.exp (K + 1) := by positivity
  have hmul : a5b K * (2 + K * Real.exp (K + 1)) = 1 := by
    simp only [a5b, max_eq_left hK]
    exact inv_mul_cancel₀ hden.ne'
  have hexp : K ≤ K * Real.exp (K + 1) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr (by linarith)) hK
  have hKr : K * a5b K ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hexp hr]
  exact (mul_le_mul_of_nonneg_left e5m hK).trans hKr
theorem oaM {K c t : ℝ} (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hcr : c ≤ a5b K) (ht : t ∈ Icc (0 : ℝ) 1) :
    (K * c ^ 2) * Real.exp (max 1 (K * c ^ 2)) * t ^ 2 ≤ 3 := by
  have hr : a5b K ≤ 1 := (siW K).trans (by norm_num)
  have hc1 : c ≤ 1 := hcr.trans hr
  have e5m : c ^ 2 ≤ c := by nlinarith
  have hmax : max 1 (K * c ^ 2) ≤ K + 1 := by
    apply max_le
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left (e5m.trans hc1) hK]
  have hexp : Real.exp (max 1 (K * c ^ 2)) ≤ Real.exp (K + 1) :=
    Real.exp_le_exp.mpr hmax
  have aSD : K * a5b K * Real.exp (K + 1) ≤ 1 := by
    have hden : 0 < 2 + K * Real.exp (K + 1) := by positivity
    have hmul : a5b K * (2 + K * Real.exp (K + 1)) = 1 := by
      simp only [a5b, max_eq_left hK]
      exact inv_mul_cancel₀ hden.ne'
    nlinarith [eKy K]
  have hct : K * c ^ 2 * Real.exp (max 1 (K * c ^ 2)) ≤ 1 := by
    calc
      K * c ^ 2 * Real.exp (max 1 (K * c ^ 2)) ≤
          K * c ^ 2 * Real.exp (K + 1) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hK (sq_nonneg c))
      _ ≤ K * a5b K * Real.exp (K + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (e5m.trans hcr) hK) (Real.exp_pos _).le
      _ ≤ 1 := aSD
  have liA : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hnonneg : 0 ≤ K * c ^ 2 * Real.exp (max 1 (K * c ^ 2)) := by positivity
  exact (mul_le_of_le_one_right hnonneg liA).trans (hct.trans (by norm_num))
end Poincare.ODE.Jacobi
end
end
section
set_option autoImplicit true
open Set
open scoped ContDiff
noncomputable section
namespace Poincare.ODE.Jacobi
universe u
variable {P F : Type u} [Qd P] [Qk ℝ P]
  [Qd F] [Qk ℝ F] [Ql F]
local instance : Qd (F →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qk ℝ (F →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
theorem sYM
    (n : ℕ) {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    {U : Set P} (hU : IsOpen U) {W : Set (ℝ × P)} (hW : IsOpen W)
    (hUW : Icc a b ×ˢ U ⊆ W)
    {R J V : ℝ × P → F →L[ℝ] F}
    (hR : Qg ℝ ∞ R W) (hJ : Qg ℝ ∞ J W)
    (hV : Qg ℝ ∞ V W)
    (aeKR : ∀ z ∈ W, Poincare.ODE.Parameter.ckF J z = V z)
    (aeKS : ∀ z ∈ W, Poincare.ODE.Parameter.ckF V z = -(R z).comp (J z))
    (aeKT : ∀ p ∈ U, J (a, p) = 0)
    (aeKU : ∀ p ∈ U, V (a, p) = ContinuousLinearMap.id ℝ F)
    (hbound : ∀ j ≤ n, ∀ t ∈ Icc a b, ∀ p ∈ U,
      ‖iteratedFDeriv ℝ j (fun q => R (t, q)) p‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc a b) {p : P} (hp : p ∈ U) :
    ‖iteratedFDeriv ℝ n (fun q => (J (t, q), V (t, q))) p‖ ≤
      Real.exp ((2 : ℝ) ^ n * max 1 C * (t - a)) := by
  let L := ContinuousLinearMap.compL ℝ F F F
  have hLR : Qg ℝ ∞ (fun z => L (R z)) W := L.contDiff.comp_contDiffOn hR
  have biT : ∀ j ≤ n, ∀ s ∈ Icc a b, ∀ q ∈ U,
      ‖iteratedFDeriv ℝ j (fun x => L (R (s, x))) q‖ ≤ C := by
    intro j hj s hs q hq
    have hRq : Ja ℝ ∞ (fun x => R (s, x)) q :=
      ((hR _ (hUW ⟨hs, hq⟩)).contDiffAt (hW.mem_nhds (hUW ⟨hs, hq⟩))).comp q
        (contDiffAt_const.prodMk contDiffAt_id)
    have h := L.norm_iteratedFDeriv_comp_left hRq
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
    have hb := mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compL_le ℝ F F F)
      (norm_nonneg (iteratedFDeriv ℝ j (fun x => R (s, x)) q))
    rw [one_mul] at hb
    exact (h.trans hb).trans (hbound j hj s hs q hq)
  have h := aeKJ n hab hC hU hW hUW hLR hJ hV aeKR
    aeKS aeKT aeKU biT ht hp
  refine h.trans ?_
  have oC : max ‖(0 : F →L[ℝ] F)‖ ‖ContinuousLinearMap.id ℝ F‖ ≤ 1 :=
    max_le (by simp) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := F))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right oC
    (Real.exp_nonneg ((2 : ℝ) ^ n * max 1 C * (t - a)))
end Poincare.ODE.Jacobi
end
end
section
set_option autoImplicit true
noncomputable section
open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal Uniformity
namespace Poincare.ODE.aOT
variable {E : Type*} [Qd E] [Qk ℝ E] [Ql E]
section aeIq
lemma nHL {K ε x : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    gronwallBound 0 K ε x ≤ ε * x * exp (K * x) := by
  have hKne : K ≠ 0 := ne_of_gt hK
  have kCs : gronwallBound 0 K ε x = ε / K * (exp (K * x) - 1) := by
    rw [gronwallBound_of_K_ne_0 hKne]
    change 0 * exp (K * x) + ε / K * (exp (K * x) - 1) = ε / K * (exp (K * x) - 1)
    ring
  rw [kCs]
  set y := K * x with hy_def
  have sik : 0 ≤ y := mul_nonneg (le_of_lt hK) hx
  have aeIr : exp y - 1 ≤ y * exp y := by
    rcases eq_or_lt_of_le sik with aeIs | nDg
    · rw [← aeIs]; simp
    · have h_int : ∫ s in (0 : ℝ)..y, exp s = exp y - 1 := by
        rw [integral_exp, exp_zero]
      have nH5 : ∫ s in (0 : ℝ)..y, exp s ≤ ∫ _ in (0 : ℝ)..y, exp y := by
        apply intervalIntegral.integral_mono_on sik
        · exact Continuous.intervalIntegrable Real.continuous_exp 0 y
        · exact intervalIntegrable_const
        · intro s hs; exact Real.exp_le_exp.mpr hs.2
      rw [intervalIntegral.integral_const, sub_zero] at nH5
      have hsmul : (y : ℝ) • (exp y : ℝ) = y * exp y := rfl
      rw [hsmul] at nH5
      linarith [h_int, nH5]
  have aeIt : 0 ≤ ε / K := div_nonneg hε (le_of_lt hK)
  have h_step : ε / K * (exp y - 1) ≤ ε / K * (y * exp y) :=
    mul_le_mul_of_nonneg_left aeIr aeIt
  have g3Q : ε / K * (y * exp y) = ε * x * exp y := by
    rw [hy_def]; field_simp
  linarith
end aeIq
section aeIu
variable {f : ℝ → E → E}
omit [Ql E] in
lemma aeIv
    (t : ℝ) (x v : E) {S : Set E} (hS : Convex ℝ S)
    (hf_diff : ∀ z ∈ S, Qt ℝ (f t) z)
    (hx : x ∈ S) (hxv : x + v ∈ S)
    {C : ℝ}
    (hC : ∀ z ∈ S, ‖fderiv ℝ (f t) z - fderiv ℝ (f t) x‖ ≤ C) :
    ‖f t (x + v) - f t x - (fderiv ℝ (f t) x) v‖ ≤ C * ‖v‖ := by
  have dnk :
      ‖f t (x + v) - f t x - (fderiv ℝ (f t) x) ((x + v) - x)‖ ≤ C * ‖(x + v) - x‖ := by
    refine hS.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := f t) (f' := fun z => fderiv ℝ (f t) z) (φ := fderiv ℝ (f t) x) ?_ ?_ hx hxv
    · intro z hz
      exact ((hf_diff z hz).hasFDerivAt).hasFDerivWithinAt
    · intro z hz
      exact hC z hz
  simpa using dnk
end aeIu
section aeIw
variable {f : ℝ → E → E}
omit [Ql E] in
lemma sil
    (bl0 : Qg ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {a b : ℝ} (α : ℝ → E) (hα : Qc α (Icc a b))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ Icc a b, ∀ z : E, ‖z - α τ‖ < δ →
      ‖fderiv ℝ (f τ) z - fderiv ℝ (f τ) (α τ)‖ < ε := by
  set nH6 : Set (ℝ × E) := (fun τ : ℝ => (τ, α τ)) '' Icc a b with afKx
  have aeIx : Qn nH6 := by
    apply IsCompact.image_of_continuousOn isCompact_Icc
    exact continuousOn_id.prodMk hα
  set F : ℝ × E → (E →L[ℝ] E) := fun p => fderiv ℝ (f p.1) p.2 with ad6H
  have hF_cont : Qi F := by
    have h := kDt (f := f)
      (s := (Set.univ : Set ℝ)) (u := (Set.univ : Set E))
      (by rwa [Set.univ_prod_univ]) isOpen_univ isOpen_univ
    rw [Set.univ_prod_univ] at h
    exact continuousOn_univ.mp h
  have aeIy : ∀ p ∈ nH6, ContinuousAt F p :=
    fun p _ => hF_cont.continuousAt
  have nHU : { x : (E →L[ℝ] E) × (E →L[ℝ] E) | dist x.1 x.2 < ε } ∈ 𝓤 (E →L[ℝ] E) :=
    Metric.dist_mem_uniformity hε
  have h := aeIx.uniformContinuousAt_of_continuousAt F aeIy nHU
  rcases Metric.mem_uniformity_dist.mp h with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, ?_⟩
  intro τ hτ z hz
  set p₁ : ℝ × E := (τ, α τ)
  set p₂ : ℝ × E := (τ, z)
  have aeIz : p₁ ∈ nH6 := ⟨τ, hτ, rfl⟩
  have h_dist : dist p₁ p₂ < δ := by
    rw [Prod.dist_eq]
    have h1 : dist τ τ = 0 := dist_self _
    rw [h1]
    have h2 : max 0 (dist (α τ) z) = dist (α τ) z := by
      apply max_eq_right
      exact dist_nonneg
    rw [h2]
    rw [dist_comm, dist_eq_norm]
    exact hz
  have nH7 := hδ h_dist aeIz
  change dist (F p₁) (F p₂) < ε at nH7
  rw [dist_eq_norm] at nH7
  change ‖fderiv ℝ (f τ) z - fderiv ℝ (f τ) (α τ)‖ < ε
  have h_neg :
      fderiv ℝ (f τ) z - fderiv ℝ (f τ) (α τ)
        = -(fderiv ℝ (f τ) (α τ) - fderiv ℝ (f τ) z) := by abel
  rw [h_neg, norm_neg]
  exact nH7
end aeIw
section jcq
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
theorem aeHC
    (hΦ : bZm f t₀ x₀ r tmin tmax Φ)
    (bl0 : Qg ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    (aEJ : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (Φ ⟨x₀, τ⟩)‖ ≤ M)
    (hr : 0 < r)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    Jh (fun x => Φ ⟨x, t⟩)
      (cFM (f := f) (α := fun s => Φ ⟨x₀, s⟩) (t₀ := t₀)
        hT hM hMT
        ((hΦ.fBl bl0 x₀
          (Metric.mem_closedBall_self (le_of_lt (by exact_mod_cast hr)))).mono hsub)
        aEJ ht) x₀ := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have fBy : x₀ ∈ closedBall x₀ r := Metric.mem_closedBall_self (le_of_lt hr')
  set arH :=
    (hΦ.fBl bl0 x₀ fBy).mono hsub with aeHz
  set A : ℝ → E →L[ℝ] E := fun s => fderiv ℝ (f s) (Φ ⟨x₀, s⟩) with giy
  set g4q := cNI (f := f) (α := fun s => Φ ⟨x₀, s⟩) (t₀ := t₀)
    hT hM hMT arH aEJ with afKy
  set dwD := cFM (f := f) (α := fun s => Φ ⟨x₀, s⟩) (t₀ := t₀)
    hT hM hMT arH aEJ ht with aeHA
  obtain ⟨L, aeIA⟩ := hΦ.kDs
  have e7G : (0 : ℝ) ≤ L := L.coe_nonneg
  have aeIB : ∀ s ∈ Icc tmin tmax, ∀ x ∈ closedBall x₀ r,
      ‖Φ ⟨x, s⟩ - Φ ⟨x₀, s⟩‖ ≤ L * ‖x - x₀‖ := by
    intro s hs x hx
    have := (aeIA s hs).dist_le_mul x hx x₀ fBy
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this
  have nH8 : Qc (fun s : ℝ => Φ ⟨x₀, s⟩) (Icc (t₀ - T) (t₀ + T)) :=
    (hΦ.nGr x₀ fBy).mono hsub
  obtain ⟨δ_K, afKz, hδ_K⟩ :=
    sil bl0
      (α := fun s => Φ ⟨x₀, s⟩) nH8 1 one_pos
  set cNK : ℝ := δ_K / 2 with afKA
  have sip : 0 < cNK := by positivity
  have aeID : cNK < δ_K := by linarith
  have aeIE : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ∀ z : E, ‖z - Φ ⟨x₀, τ⟩‖ ≤ cNK →
      ‖fderiv ℝ (f τ) z‖ ≤ M + 1 := by
    intro τ hτ z hz
    have h_diff := hδ_K τ hτ z (lt_of_le_of_lt hz aeID)
    have aeIF := norm_add_le (fderiv ℝ (f τ) z - fderiv ℝ (f τ) (Φ ⟨x₀, τ⟩))
      (fderiv ℝ (f τ) (Φ ⟨x₀, τ⟩))
    simp at aeIF
    linarith [aEJ τ hτ, h_diff]
  set bRC : ℝ := M + 1 with afKB
  have nH9 : 0 < bRC := by have : (0 : ℝ) ≤ M := hM; linarith
  have eGt : 0 ≤ bRC := le_of_lt nH9
  have siq : ∀ τ : ℝ, ∀ z : E, Qt ℝ (f τ) z := by
    intro τ z
    have aeIG : Qt ℝ (uncurry f) (τ, z) :=
      (bl0.contDiffAt (IsOpen.mem_nhds isOpen_univ (mem_univ _))).differentiableAt one_ne_zero
    have hg : Qt ℝ (fun y : E => (τ, y)) z :=
      (differentiableAt_const τ).prodMk differentiableAt_id
    have hcomp : Qt ℝ ((uncurry f) ∘ (fun y : E => (τ, y))) z :=
      aeIG.comp z hg
    exact hcomp
  have sir : ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      Qx ⟨bRC, eGt⟩ (f τ)
        (closedBall (Φ ⟨x₀, τ⟩) cNK) := by
    intro τ hτ
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun z _ => siq τ z) ?_
      (convex_closedBall _ _)
    intro z hz
    have kCn : ‖z - Φ ⟨x₀, τ⟩‖ ≤ cNK := by
      have := Metric.mem_closedBall.mp hz
      rw [dist_eq_norm] at this; exact this
    change ‖fderiv ℝ (f τ) z‖₊ ≤ (⟨bRC, eGt⟩ : NNReal)
    exact NNReal.coe_le_coe.mp (aeIE τ hτ z kCn)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set CE := exp (M * T) with afKC
  have aeIH : 0 < CE := exp_pos _
  have g4r : 0 ≤ CE := le_of_lt aeIH
  set c6O : ℝ := T * exp (bRC * T) with sis
  have aeII : 0 < c6O := by
    have : 0 < exp (bRC * T) := exp_pos _
    have cqv : 0 < T := hT
    positivity
  set kDT : ℝ := c6O * CE + 1 with aeIJ
  have aeIK : 0 < kDT := by
    have : 0 ≤ c6O * CE := mul_nonneg (le_of_lt aeII) g4r
    linarith
  set b8F : ℝ := c / kDT with aeIL
  have g4s : 0 < b8F := div_pos hc aeIK
  have aeIM : b8F * c6O * CE < c := by
    have h1 : b8F * kDT = c := by
      rw [aeIL]; field_simp
    have h2 : b8F * c6O * CE = b8F * (c6O * CE) := by ring
    have h3 : b8F * (c6O * CE) < b8F * kDT := by
      apply mul_lt_mul_of_pos_left _ g4s
      rw [aeIJ]; linarith
    linarith
  obtain ⟨nIa, aeIN, aeIO⟩ :=
    sil bl0
      (α := fun s => Φ ⟨x₀, s⟩) nH8 b8F g4s
  set nIb : ℝ := L + 1 with aeIP
  have sit : 0 < nIb := by linarith
  set kDU : ℝ := CE + 1 with aeIQ
  have kDV : 0 < kDU := by linarith
  set eGq : ℝ :=
    min (min (r : ℝ) (cNK / nIb))
        (min (cNK / kDU) (nIa / kDU)) with sgu
  have jbQ : 0 < eGq := by
    refine lt_min (lt_min hr' ?_) (lt_min ?_ ?_)
    · exact div_pos sip sit
    · exact div_pos sip kDV
    · exact div_pos aeIN kDV
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨Metric.ball (0 : E) eGq, Metric.ball_mem_nhds _ jbQ, fun h hh => ?_⟩
  rw [mem_ball_zero_iff] at hh
  have jcs : 0 ≤ ‖h‖ := norm_nonneg _
  have aeIR : ‖h‖ < (r : ℝ) :=
    lt_of_lt_of_le (lt_of_lt_of_le hh (min_le_left _ _)) (min_le_left _ _)
  have aeIS : ‖h‖ ≤ (r : ℝ) := le_of_lt aeIR
  have jct : x₀ + h ∈ closedBall x₀ r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact aeIS
  have nIc : ∀ {coef target scale : ℝ}, 0 ≤ coef → coef ≤ scale → 0 < scale →
      ‖h‖ < target / scale → coef * ‖h‖ < target := by
    intros coef target scale afKD aeIT dlq hbd
    have h1 : coef * ‖h‖ ≤ scale * ‖h‖ := mul_le_mul_of_nonneg_right aeIT jcs
    have h2 : scale * ‖h‖ < scale * (target / scale) := mul_lt_mul_of_pos_left hbd dlq
    have h3 : scale * (target / scale) = target := by
      field_simp
    linarith
  have aeIU : L ≤ nIb := by rw [aeIP]; linarith
  have siu : CE ≤ kDU := by rw [aeIQ]; linarith
  have aeIV : L * ‖h‖ < cNK :=
    nIc e7G aeIU sit
      (lt_of_lt_of_le (lt_of_lt_of_le hh (min_le_left _ _)) (min_le_right _ _))
  have aeIW : L * ‖h‖ ≤ cNK := le_of_lt aeIV
  have aeIX : CE * ‖h‖ < cNK :=
    nIc g4r siu kDV
      (lt_of_lt_of_le (lt_of_lt_of_le hh (min_le_right _ _)) (min_le_left _ _))
  have aeIY : CE * ‖h‖ ≤ cNK := le_of_lt aeIX
  have aeIZ : CE * ‖h‖ < nIa :=
    nIc g4r siu kDV
      (lt_of_lt_of_le (lt_of_lt_of_le hh (min_le_right _ _)) (min_le_right _ _))
  set y_h : ℝ → E := g4q h with afKE
  have nIe :
      bZn f (fun s => Φ ⟨x₀, s⟩) h t₀ y_h (Icc (t₀ - T) (t₀ + T)) :=
    e7P hT hM hMT arH aEJ h
  have aeI0 : y_h t₀ = h := nIe.1
  have kDW : ∀ s ∈ Icc (t₀ - T) (t₀ + T), ‖y_h s‖ ≤ CE * ‖h‖ := by
    intro s hs
    exact nHT hT hM hMT arH aEJ h hs
  have aeI1 : Qc y_h (Icc (t₀ - T) (t₀ + T)) := nIe.continuousOn
  set α_h : ℝ → E := fun s => Φ ⟨x₀ + h, s⟩ with afKF
  set β_h : ℝ → E := fun s => Φ ⟨x₀, s⟩ + y_h s with afKG
  have siv : α_h t₀ = x₀ + h := hΦ.eGY (x₀ + h) jct
  have siw : β_h t₀ = x₀ + h := by
    change Φ ⟨x₀, t₀⟩ + y_h t₀ = x₀ + h
    rw [hΦ.eGY x₀ fBy, aeI0]
  have aeI2 : ∀ s ∈ Icc tmin tmax,
      Qu α_h (f s (α_h s)) (Icc tmin tmax) s :=
    fun s hs => hΦ.hasDerivWithinAt (x₀ + h) jct s hs
  have nIg : Qc α_h (Icc tmin tmax) :=
    hΦ.nGr (x₀ + h) jct
  have afKH : Qc α_h (Icc (t₀ - T) (t₀ + T)) := nIg.mono hsub
  have aeI3 : ∀ s ∈ Icc tmin tmax,
      Qu (fun s => Φ ⟨x₀, s⟩) (f s (Φ ⟨x₀, s⟩)) (Icc tmin tmax) s :=
    fun s hs => hΦ.hasDerivWithinAt x₀ fBy s hs
  have aeI4 : ∀ s ∈ Icc (t₀ - T) (t₀ + T),
      ‖α_h s - Φ ⟨x₀, s⟩‖ ≤ L * ‖h‖ := by
    intro s hs
    have hs' : s ∈ Icc tmin tmax := hsub hs
    have h1 : ‖α_h s - Φ ⟨x₀, s⟩‖ ≤ L * ‖(x₀ + h) - x₀‖ :=
      aeIB s hs' (x₀ + h) jct
    have h2 : (x₀ + h) - x₀ = h := by abel
    rw [h2] at h1; exact h1
  have siy : ∀ s ∈ Icc (t₀ - T) (t₀ + T),
      α_h s ∈ closedBall (Φ ⟨x₀, s⟩) cNK := by
    intro s hs
    rw [mem_closedBall, dist_eq_norm]
    exact le_trans (aeI4 s hs) aeIW
  have siz : ∀ s ∈ Icc (t₀ - T) (t₀ + T),
      β_h s ∈ closedBall (Φ ⟨x₀, s⟩) cNK := by
    intro s hs
    rw [mem_closedBall, dist_eq_norm]
    change ‖Φ ⟨x₀, s⟩ + y_h s - Φ ⟨x₀, s⟩‖ ≤ cNK
    have heq : Φ ⟨x₀, s⟩ + y_h s - Φ ⟨x₀, s⟩ = y_h s := by abel
    rw [heq]; exact le_trans (kDW s hs) aeIY
  have siA : ∀ s ∈ Icc (t₀ - T) (t₀ + T),
      Qu β_h (f s (Φ ⟨x₀, s⟩) + A s (y_h s))
        (Icc (t₀ - T) (t₀ + T)) s := by
    intro s hs
    have hs' : s ∈ Icc tmin tmax := hsub hs
    have h1 := (aeI3 s hs').mono hsub
    have h2 := nIe.2 s hs
    exact h1.add h2
  have siB : Qc β_h (Icc (t₀ - T) (t₀ + T)) := by
    apply ContinuousOn.add (nH8) aeI1
  have siC : ∀ s ∈ Icc (t₀ - T) (t₀ + T),
      ‖f s (Φ ⟨x₀, s⟩) + A s (y_h s) - f s (β_h s)‖ ≤ b8F * ‖y_h s‖ := by
    intro s hs
    set kDX : ℝ := CE * ‖h‖ with aeI5
    have aeI6 : 0 ≤ kDX := mul_nonneg g4r jcs
    set jcu : Set E := closedBall (Φ ⟨x₀, s⟩) kDX with aeI7
    have aeI8 : Convex ℝ jcu := convex_closedBall _ _
    have hf_diff : ∀ z ∈ jcu, Qt ℝ (f s) z := fun z _ => siq s z
    have aeI9 : Φ ⟨x₀, s⟩ ∈ jcu := Metric.mem_closedBall_self aeI6
    have aeJa : Φ ⟨x₀, s⟩ + y_h s ∈ jcu := by
      rw [aeI7, mem_closedBall, dist_eq_norm]
      change ‖Φ ⟨x₀, s⟩ + y_h s - Φ ⟨x₀, s⟩‖ ≤ kDX
      have heq : Φ ⟨x₀, s⟩ + y_h s - Φ ⟨x₀, s⟩ = y_h s := by abel
      rw [heq, aeI5]; exact kDW s hs
    have hC : ∀ z ∈ jcu, ‖fderiv ℝ (f s) z - fderiv ℝ (f s) (Φ ⟨x₀, s⟩)‖ ≤ b8F := by
      intro z hz
      have kCn : ‖z - Φ ⟨x₀, s⟩‖ ≤ kDX := by
        have := Metric.mem_closedBall.mp hz
        rw [dist_eq_norm] at this; exact this
      have aeJb : ‖z - Φ ⟨x₀, s⟩‖ < nIa :=
        lt_of_le_of_lt kCn aeIZ
      exact le_of_lt (aeIO s hs z aeJb)
    have aeJc : ‖f s (Φ ⟨x₀, s⟩ + y_h s) - f s (Φ ⟨x₀, s⟩)
        - (fderiv ℝ (f s) (Φ ⟨x₀, s⟩)) (y_h s)‖ ≤ b8F * ‖y_h s‖ :=
      aeIv s (Φ ⟨x₀, s⟩) (y_h s) aeI8 hf_diff aeI9 aeJa hC
    have h_eq : f s (Φ ⟨x₀, s⟩) + A s (y_h s) - f s (β_h s)
        = -(f s (Φ ⟨x₀, s⟩ + y_h s) - f s (Φ ⟨x₀, s⟩) - (fderiv ℝ (f s) (Φ ⟨x₀, s⟩)) (y_h s)) := by
      change f s (Φ ⟨x₀, s⟩) + (fderiv ℝ (f s) (Φ ⟨x₀, s⟩)) (y_h s)
        - f s (Φ ⟨x₀, s⟩ + y_h s)
          = -(f s (Φ ⟨x₀, s⟩ + y_h s) - f s (Φ ⟨x₀, s⟩) - (fderiv ℝ (f s) (Φ ⟨x₀, s⟩)) (y_h s))
      abel
    rw [h_eq, norm_neg]
    exact aeJc
  set kDY : ℝ → Set E := fun τ => closedBall (Φ ⟨x₀, τ⟩) cNK with afKI
  have aeJd : ∀ τ ∈ Icc t₀ (t₀ + T),
      ‖α_h τ - β_h τ‖ ≤ c6O * (b8F * CE * ‖h‖) := by
    intro τ hτ
    have djd : Icc t₀ (t₀ + T) ⊆ Icc (t₀ - T) (t₀ + T) := Icc_subset_Icc_left (by linarith)
    have siD : Icc t₀ (t₀ + T) ⊆ Icc tmin tmax := djd.trans hsub
    have jbK : ∀ τ ∈ Ico t₀ (t₀ + T),
        Qx ⟨bRC, eGt⟩ (f τ) (kDY τ) := fun τ hτ =>
      sir τ (djd ⟨hτ.1, le_of_lt hτ.2⟩)
    have aeJe : Qc α_h (Icc t₀ (t₀ + T)) := nIg.mono siD
    have aeJf : Qc β_h (Icc t₀ (t₀ + T)) := siB.mono djd
    have aeJg : t₀ + T ≤ tmax := by
      have : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax := hsub
      have h_in : (t₀ + T) ∈ Icc (t₀ - T) (t₀ + T) :=
        Set.right_mem_Icc.mpr (by linarith)
      exact (this h_in).2
    have aeJh : ∀ τ ∈ Ico t₀ (t₀ + T),
        Qu α_h (f τ (α_h τ)) (Ici τ) τ := by
      intro τ hτR
      have siE : τ ∈ Icc tmin tmax := siD ⟨hτR.1, le_of_lt hτR.2⟩
      have g4o : τ ∈ Ico tmin tmax :=
        ⟨siE.1, lt_of_lt_of_le hτR.2 aeJg⟩
      exact gja (aeI2 τ siE) g4o
    have aeJi : ∀ τ ∈ Ico t₀ (t₀ + T),
        Qu β_h (f τ (Φ ⟨x₀, τ⟩) + A τ (y_h τ)) (Ici τ) τ := by
      intro τ hτR
      have jcv : τ ∈ Icc (t₀ - T) (t₀ + T) := djd ⟨hτR.1, le_of_lt hτR.2⟩
      have aeJj : τ ∈ Ico (t₀ - T) (t₀ + T) := ⟨jcv.1, hτR.2⟩
      exact gja (siA τ jcv) aeJj
    have hf_bound : ∀ τ ∈ Ico t₀ (t₀ + T), dist (f τ (α_h τ)) (f τ (α_h τ)) ≤ 0 := by
      intro _ _; rw [dist_self]
    have hfs : ∀ τ ∈ Ico t₀ (t₀ + T), α_h τ ∈ kDY τ := by
      intro τ hτR
      exact siy τ (djd ⟨hτR.1, le_of_lt hτR.2⟩)
    set εg : ℝ := b8F * CE * ‖h‖ with nIh
    have gjx : 0 ≤ εg := by
      have : 0 ≤ b8F * CE := mul_nonneg (le_of_lt g4s) g4r
      exact mul_nonneg this jcs
    have hg_bound : ∀ τ ∈ Ico t₀ (t₀ + T),
        dist (f τ (Φ ⟨x₀, τ⟩) + A τ (y_h τ)) (f τ (β_h τ)) ≤ εg := by
      intro τ hτR
      have jcv : τ ∈ Icc (t₀ - T) (t₀ + T) := djd ⟨hτR.1, le_of_lt hτR.2⟩
      have h_res := siC τ jcv
      have nIi := kDW τ jcv
      have d1M : b8F * ‖y_h τ‖ ≤ εg := by
        rw [nIh, mul_assoc]
        exact mul_le_mul_of_nonneg_left nIi (le_of_lt g4s)
      rw [dist_eq_norm]
      exact le_trans h_res d1M
    have hgs : ∀ τ ∈ Ico t₀ (t₀ + T), β_h τ ∈ kDY τ := by
      intro τ hτR
      exact siz τ (djd ⟨hτR.1, le_of_lt hτR.2⟩)
    have nIj : dist (α_h t₀) (β_h t₀) ≤ 0 := by
      rw [siv, siw, dist_self]
    have hG := dist_le_of_approx_trajectories_ODE_of_mem
      (v := f) (s := kDY) (K := ⟨bRC, eGt⟩)
      (f := α_h) (g := β_h) (f' := fun τ => f τ (α_h τ))
      (g' := fun τ => f τ (Φ ⟨x₀, τ⟩) + A τ (y_h τ))
      (εf := 0) (εg := εg) (δ := 0)
      jbK aeJe aeJh hf_bound hfs
      aeJf aeJi hg_bound hgs nIj τ hτ
    rw [dist_eq_norm] at hG
    have nIk : (0 : ℝ) + εg = εg := zero_add _
    rw [nIk] at hG
    have aeJk : 0 ≤ τ - t₀ := by linarith [hτ.1]
    have siF : τ - t₀ ≤ T := by linarith [hτ.2]
    have nIl :=
      nHL (K := bRC) (ε := εg) (x := τ - t₀)
        nH9 gjx aeJk
    have h_mono : εg * (τ - t₀) * exp (bRC * (τ - t₀)) ≤ εg * T * exp (bRC * T) := by
      have h1 : εg * (τ - t₀) ≤ εg * T := mul_le_mul_of_nonneg_left siF gjx
      have h2 : exp (bRC * (τ - t₀)) ≤ exp (bRC * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left siF eGt)
      exact mul_le_mul h1 h2 (le_of_lt (exp_pos _)) (mul_nonneg gjx (le_of_lt hT))
    have jcw : gronwallBound 0 bRC εg (τ - t₀) ≤ εg * T * exp (bRC * T) :=
      le_trans nIl h_mono
    have nIm : εg * T * exp (bRC * T) = c6O * εg := by
      rw [sis]; ring
    rw [nIm] at jcw
    exact le_trans hG jcw
  have aeJl : ∀ τ ∈ Icc (t₀ - T) t₀,
      ‖α_h τ - β_h τ‖ ≤ c6O * (b8F * CE * ‖h‖) := by
    intro τ hτ
    let ψ : ℝ → ℝ := fun s => 2 * t₀ - s
    set αR : ℝ → E := α_h ∘ ψ with afKJ
    set βR : ℝ → E := β_h ∘ ψ with afKK
    set vR : ℝ → E → E := fun τ x => -f (2 * t₀ - τ) x with afKL
    set sR : ℝ → Set E := fun τ => closedBall (Φ ⟨x₀, 2 * t₀ - τ⟩) cNK with afKM
    have afKN : Icc t₀ (t₀ + T) ⊆ Icc (t₀ - T) (t₀ + T) := Icc_subset_Icc_left (by linarith)
    have fBz : ∀ s ∈ Icc t₀ (t₀ + T), 2 * t₀ - s ∈ Icc (t₀ - T) (t₀ + T) := by
      intro s hs
      refine ⟨by linarith [hs.2], by linarith [hs.1, hT.le]⟩
    have siG : ∀ s, Qm ψ (-1 : ℝ) s := fun s => by
      have h1 : Qm (fun s => 2 * t₀ - s) (-1 : ℝ) s := by
        have z8 := (hasDerivAt_const s (2 * t₀)).sub (hasDerivAt_id s)
        have hfun : ((fun _ : ℝ => 2 * t₀) - id) = fun r : ℝ => 2 * t₀ - r := by
          funext r
          rfl
        rw [hfun] at z8
        simpa only [zero_sub] using z8
      exact h1
    have aeJm : Qs 1 (Neg.neg : E → E) := LipschitzWith.id.neg
    have aeJn : ∀ τ' ∈ Ico t₀ (t₀ + T),
        Qx ⟨bRC, eGt⟩ (vR τ') (sR τ') := by
      intro τ' cFN
      have gjz : 2 * t₀ - τ' ∈ Icc (t₀ - T) (t₀ + T) :=
        fBz τ' ⟨cFN.1, le_of_lt cFN.2⟩
      have h_lip := sir (2 * t₀ - τ') gjz
      have h_eq : vR τ' = (Neg.neg : E → E) ∘ f (2 * t₀ - τ') := rfl
      rw [h_eq]
      have h_coe : (⟨bRC, eGt⟩ : ℝ≥0) = 1 * ⟨bRC, eGt⟩ := by
        rw [one_mul]
      rw [h_coe]
      exact aeJm.comp_lipschitzOnWith h_lip
    have hψ_cont : Qi ψ := by
      have h_id : Qi (id : ℝ → ℝ) := continuous_id
      have h_const : Qi (fun _ : ℝ => 2 * t₀) := continuous_const
      have : Qi (fun s : ℝ => 2 * t₀ - s) := h_const.sub h_id
      exact this
    have siH : Qc ψ (Icc t₀ (t₀ + T)) := hψ_cont.continuousOn
    have aeJo : MapsTo ψ (Icc t₀ (t₀ + T)) (Icc tmin tmax) := by
      intro s hs
      exact hsub (fBz s hs)
    have aeJp : Qc αR (Icc t₀ (t₀ + T)) := nIg.comp siH aeJo
    have aeJq : MapsTo ψ (Icc t₀ (t₀ + T)) (Icc (t₀ - T) (t₀ + T)) :=
      fBz
    have aeJr : Qc βR (Icc t₀ (t₀ + T)) := siB.comp siH aeJq
    have aeJs : ∀ τ' ∈ Ico t₀ (t₀ + T),
        Qu αR (vR τ' (αR τ')) (Ici τ') τ' := by
      intro τ' cFN
      have siI : 2 * t₀ - τ' ∈ Icc tmin tmax :=
        hsub (fBz τ' ⟨cFN.1, le_of_lt cFN.2⟩)
      have aeJt : 2 * t₀ - τ' ∈ Ioc tmin tmax := by
        refine ⟨?_, siI.2⟩
        have afKO : 2 * t₀ - τ' > t₀ - T := by linarith [cFN.2]
        have kDr : tmin ≤ t₀ - T :=
          (hsub (Set.left_mem_Icc.mpr (by linarith : t₀ - T ≤ t₀ + T))).1
        linarith
      have h_d := hΦ.hasDerivWithinAt (x₀ + h) jct (2 * t₀ - τ') siI
      have nIo :
          Qu α_h (f (2 * t₀ - τ') (α_h (2 * t₀ - τ'))) (Iic (2 * t₀ - τ'))
            (2 * t₀ - τ') :=
        jcl h_d aeJt
      have nIp : Qu ψ (-1 : ℝ) (Ici τ') τ' :=
        (siG τ').hasDerivWithinAt
      have nIq : MapsTo ψ (Ici τ') (Iic (2 * t₀ - τ')) := by
        intro s hs
        have hs_ge : τ' ≤ s := hs
        change 2 * t₀ - s ≤ 2 * t₀ - τ'
        linarith
      have h_comp := HasDerivWithinAt.scomp (g₁ := α_h) (h := ψ)
        τ' nIo nIp nIq
      have g3Q : (-1 : ℝ) • f (2 * t₀ - τ') (α_h (2 * t₀ - τ'))
          = vR τ' (αR τ') := by
        change (-1 : ℝ) • f (2 * t₀ - τ') (α_h (2 * t₀ - τ'))
          = -f (2 * t₀ - τ') (α_h (2 * t₀ - τ'))
        rw [neg_one_smul]
      rw [g3Q] at h_comp
      exact h_comp
    have aeJu : ∀ τ' ∈ Ico t₀ (t₀ + T),
        Qu βR (-(f (2 * t₀ - τ') (Φ ⟨x₀, 2 * t₀ - τ'⟩) + A (2 * t₀ - τ')
          (y_h (2 * t₀ - τ'))))
          (Ici τ') τ' := by
      intro τ' cFN
      have gjz : 2 * t₀ - τ' ∈ Icc (t₀ - T) (t₀ + T) :=
        fBz τ' ⟨cFN.1, le_of_lt cFN.2⟩
      have aeJv : 2 * t₀ - τ' ∈ Ioc (t₀ - T) (t₀ + T) := by
        refine ⟨?_, gjz.2⟩
        linarith [cFN.2]
      have h_d := siA (2 * t₀ - τ') gjz
      have nIo :
          Qu β_h (f (2 * t₀ - τ') (Φ ⟨x₀, 2 * t₀ - τ'⟩) + A (2 * t₀ - τ')
            (y_h (2 * t₀ - τ')))
            (Iic (2 * t₀ - τ')) (2 * t₀ - τ') :=
        jcl h_d aeJv
      have nIp : Qu ψ (-1 : ℝ) (Ici τ') τ' :=
        (siG τ').hasDerivWithinAt
      have nIq : MapsTo ψ (Ici τ') (Iic (2 * t₀ - τ')) := by
        intro s hs
        have hs_ge : τ' ≤ s := hs
        change 2 * t₀ - s ≤ 2 * t₀ - τ'
        linarith
      have h_comp := HasDerivWithinAt.scomp (g₁ := β_h) (h := ψ)
        τ' nIo nIp nIq
      have g3Q :
          (-1 : ℝ) • (f (2 * t₀ - τ') (Φ ⟨x₀, 2 * t₀ - τ'⟩)
              + A (2 * t₀ - τ') (y_h (2 * t₀ - τ')))
            = -(f (2 * t₀ - τ') (Φ ⟨x₀, 2 * t₀ - τ'⟩)
              + A (2 * t₀ - τ') (y_h (2 * t₀ - τ'))) := by
        rw [neg_one_smul]
      rw [g3Q] at h_comp
      exact h_comp
    have hf_bound : ∀ τ' ∈ Ico t₀ (t₀ + T), dist (vR τ' (αR τ')) (vR τ' (αR τ')) ≤ 0 := by
      intro _ _; rw [dist_self]
    have hfs : ∀ τ' ∈ Ico t₀ (t₀ + T), αR τ' ∈ sR τ' := by
      intro τ' cFN
      change α_h (2 * t₀ - τ') ∈ closedBall (Φ ⟨x₀, 2 * t₀ - τ'⟩) cNK
      exact siy (2 * t₀ - τ') (fBz τ' ⟨cFN.1, le_of_lt cFN.2⟩)
    set εg : ℝ := b8F * CE * ‖h‖ with nIh
    have gjx : 0 ≤ εg := by
      have : 0 ≤ b8F * CE := mul_nonneg (le_of_lt g4s) g4r
      exact mul_nonneg this jcs
    have hg_bound : ∀ τ' ∈ Ico t₀ (t₀ + T),
        dist (-(f (2 * t₀ - τ') (Φ ⟨x₀, 2 * t₀ - τ'⟩) + A (2 * t₀ - τ') (y_h (2 * t₀ - τ'))))
            (vR τ' (βR τ')) ≤ εg := by
      intro τ' cFN
      have gjz : 2 * t₀ - τ' ∈ Icc (t₀ - T) (t₀ + T) :=
        fBz τ' ⟨cFN.1, le_of_lt cFN.2⟩
      have h_res := siC (2 * t₀ - τ') gjz
      have nIi := kDW (2 * t₀ - τ') gjz
      have d1M : b8F * ‖y_h (2 * t₀ - τ')‖ ≤ εg := by
        rw [nIh, mul_assoc]
        exact mul_le_mul_of_nonneg_left nIi (le_of_lt g4s)
      change dist _ (-f (2 * t₀ - τ') (β_h (2 * t₀ - τ'))) ≤ εg
      rw [dist_eq_norm]
      have cXI :
          -(f (2 * t₀ - τ') (Φ ⟨x₀, 2 * t₀ - τ'⟩) + A (2 * t₀ - τ') (y_h (2 * t₀ - τ')))
            - (-f (2 * t₀ - τ') (β_h (2 * t₀ - τ')))
            = -(f (2 * t₀ - τ') (Φ ⟨x₀, 2 * t₀ - τ'⟩) + A (2 * t₀ - τ') (y_h (2 * t₀ - τ'))
                - f (2 * t₀ - τ') (β_h (2 * t₀ - τ'))) := by abel
      rw [cXI, norm_neg]
      exact le_trans h_res d1M
    have hgs : ∀ τ' ∈ Ico t₀ (t₀ + T), βR τ' ∈ sR τ' := by
      intro τ' cFN
      change β_h (2 * t₀ - τ') ∈ closedBall (Φ ⟨x₀, 2 * t₀ - τ'⟩) cNK
      exact siz (2 * t₀ - τ') (fBz τ' ⟨cFN.1, le_of_lt cFN.2⟩)
    have nIj : dist (αR t₀) (βR t₀) ≤ 0 := by
      change dist (α_h (2 * t₀ - t₀)) (β_h (2 * t₀ - t₀)) ≤ 0
      have kCp : 2 * t₀ - t₀ = t₀ := by ring
      rw [kCp, siv, siw, dist_self]
    set c6P : ℝ := 2 * t₀ - τ with g4t
    have aeJw : c6P ∈ Icc t₀ (t₀ + T) := by
      refine ⟨?_, ?_⟩
      · rw [g4t]; linarith [hτ.2]
      · rw [g4t]; linarith [hτ.1]
    have hG := dist_le_of_approx_trajectories_ODE_of_mem
      (v := vR) (s := sR) (K := ⟨bRC, eGt⟩)
      (f := αR) (g := βR) (f' := fun τ' => vR τ' (αR τ'))
      (g' := fun τ' => -(f (2 * t₀ - τ') (Φ ⟨x₀, 2 * t₀ - τ'⟩)
        + A (2 * t₀ - τ') (y_h (2 * t₀ - τ'))))
      (εf := 0) (εg := εg) (δ := 0)
      aeJn aeJp aeJs hf_bound hfs
      aeJr aeJu hg_bound hgs nIj c6P aeJw
    rw [dist_eq_norm] at hG
    have nIk : (0 : ℝ) + εg = εg := zero_add _
    rw [nIk] at hG
    have aeJx : αR c6P = α_h τ := by
      change α_h (2 * t₀ - c6P) = α_h τ
      have : 2 * t₀ - c6P = τ := by rw [g4t]; ring
      rw [this]
    have aeJy : βR c6P = β_h τ := by
      change β_h (2 * t₀ - c6P) = β_h τ
      have : 2 * t₀ - c6P = τ := by rw [g4t]; ring
      rw [this]
    rw [aeJx, aeJy] at hG
    have aeJz : 0 ≤ c6P - t₀ := by rw [g4t]; linarith [hτ.2]
    have siJ : c6P - t₀ ≤ T := by rw [g4t]; linarith [hτ.1]
    have nIl :=
      nHL (K := bRC) (ε := εg) (x := c6P - t₀)
        nH9 gjx aeJz
    have h_mono : εg * (c6P - t₀) * exp (bRC * (c6P - t₀)) ≤ εg * T * exp (bRC * T) := by
      have h1 : εg * (c6P - t₀) ≤ εg * T := mul_le_mul_of_nonneg_left siJ gjx
      have h2 : exp (bRC * (c6P - t₀)) ≤ exp (bRC * T) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left siJ eGt
      exact mul_le_mul h1 h2 (le_of_lt (exp_pos _)) (mul_nonneg gjx (le_of_lt hT))
    have jcw : gronwallBound 0 bRC εg (c6P - t₀) ≤ εg * T * exp (bRC * T) :=
      le_trans nIl h_mono
    have nIm : εg * T * exp (bRC * T) = c6O * εg := by
      rw [sis]; ring
    rw [nIm] at jcw
    exact le_trans hG jcw
  have aeJA : ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖α_h τ - β_h τ‖ ≤ c6O * (b8F * CE * ‖h‖) := by
    intro τ hτ
    rcases le_or_gt τ t₀ with hle | hgt
    · exact aeJl τ ⟨hτ.1, hle⟩
    · exact aeJd τ ⟨le_of_lt hgt, hτ.2⟩
  have siK : ‖α_h t - β_h t‖ ≤ c6O * (b8F * CE * ‖h‖) := aeJA t ht
  have cFG : α_h t - β_h t = Φ ⟨x₀ + h, t⟩ - Φ ⟨x₀, t⟩ - dwD h := by
    change Φ ⟨x₀ + h, t⟩ - (Φ ⟨x₀, t⟩ + y_h t) = _
    have : dwD h = g4q h t := rfl
    rw [this]; abel
  rw [cFG] at siK
  have aeJB : c6O * (b8F * CE * ‖h‖) ≤ c * ‖h‖ := by
    have h1 : c6O * (b8F * CE * ‖h‖) = (b8F * c6O * CE) * ‖h‖ := by ring
    rw [h1]
    apply mul_le_mul_of_nonneg_right (le_of_lt aeIM) jcs
  exact le_trans siK aeJB
end jcq
end Poincare.ODE.aOT
end
end
section
noncomputable section
set_option maxSynthPendingDepth 3
open Filter Set
open scoped ContDiff Topology
namespace Poincare.acI.Interior
variable {E : Type*} [Qd E] [Qk ℝ E]
  [HasContDiffBump E]
def cqo (center : E) (r T : ℝ) (p : E × ℝ) : ℝ :=
  ceU (be7 (E := E)) center r p.1 * bl9 T p.2
theorem kAF (center : E) (r T : ℝ) :
    Qe ℝ ∞ (cqo center r T) :=
  ((gow be7.contDiff center r).comp contDiff_fst).mul
    ((goE T).comp contDiff_snd)
theorem r6p (center : E) (r T : ℝ) (p : E × ℝ) :
    cqo center r T p ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hx, hx'⟩ := gox center r p.1
  obtain ⟨ht, ht'⟩ := eJx T p.2
  exact ⟨mul_nonneg hx ht, (mul_le_mul hx' ht' ht (by norm_num)).trans (by norm_num)⟩
theorem adUJ (center x : E) (r : ℝ) {T : ℝ} (hT : 0 < T) :
    cqo center r T (x, 0) = 0 := by
  simp [cqo, n04 hT]
theorem adUK (center : E) {r T : ℝ}
    (hr : 0 < r) (hT : 0 < T) :
    cqo center r T =ᶠ[𝓝 (center, T)] fun _ => 1 := by
  have hx := (jkv hr center
    (x := center) (by simpa using half_pos hr)).comp_tendsto
    (continuous_fst.tendsto (center, T))
  have ht := (kPB hT (s := T) (by linarith) le_rfl).comp_tendsto
    (continuous_snd.tendsto (center, T))
  filter_upwards [hx, ht] with p hp hq
  dsimp only [Function.comp_def] at hp hq
  simp [cqo, hp, hq]
theorem r6q (center : E) {r T : ℝ}
    (hr : 0 < r) (hT : 0 < T) :
    tsupport (cqo center r T) ⊆
      Metric.closedBall center r ×ˢ Metric.closedBall T T := by
  apply closure_minimal _ (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
  intro p hp
  have hs : ceU (be7 (E := E)) center r p.1 ≠ 0 := by
    intro hz
    exact hp (by simp [cqo, hz])
  have ht : bl9 T p.2 ≠ 0 := by
    intro hz
    exact hp (by simp [cqo, hz])
  exact ⟨hjg hr center (subset_closure hs),
    hjg hT T (subset_closure ht)⟩
theorem adUL [FiniteDimensional ℝ E] (center : E) {r T : ℝ}
    (hr : 0 < r) (hT : 0 < T) : Qb (cqo center r T) :=
  ((isCompact_closedBall center r).prod (isCompact_closedBall T T)).of_isClosed_subset
    (isClosed_tsupport _) (r6q center hr hT)
theorem r6r (center x : E) (r T s : ℝ) :
    ajI (cqo center r T) (x, s) =
      bl9 T s • fderiv ℝ (ceU (be7 (E := E)) center r) x := by
  rw [← b4S (kAF center r T)]
  have heq : (fun y => cqo center r T (y, s)) =
      fun y => bl9 T s • ceU (be7 (E := E)) center r y := by
    funext y
    simp [cqo, mul_comm]
  rw [heq]
  exact fderiv_const_smul
    (((gow be7.contDiff center r).differentiable (by simp)) x)
    (bl9 T s)
theorem adUM (center x : E) (r T s : ℝ) :
    ajI (ajI (cqo center r T)) (x, s) =
      bl9 T s •
        fderiv ℝ (fderiv ℝ (ceU (be7 (E := E)) center r)) x := by
  rw [← b4S (a5i (kAF center r T))]
  simp only [r6r]
  exact fderiv_const_smul
    ((((gow be7.contDiff center r).fderiv_right
      (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).differentiable (by simp)) x) (bl9 T s)
theorem r6s (center x : E) (r T s : ℝ) :
    azY (cqo center r T) (x, s) =
      ceU (be7 (E := E)) center r x * deriv (bl9 T) s := by
  have h := c8d ((kAF center r T).differentiable (by simp)) x s
  have hd := (((goE T).differentiable (by simp)) s).hasDerivAt.const_mul
    (ceU (be7 (E := E)) center r x)
  exact h.unique hd
theorem adUN {C r : ℝ} (hr : 0 < r)
    (hb : ∀ x : E, ‖fderiv ℝ (be7 (E := E) : E → ℝ) x‖ ≤ C)
    (center x : E) (T s : ℝ) :
    ‖ajI (cqo center r T) (x, s)‖ ≤ C / r := by
  rw [r6r, norm_smul,
    Real.norm_of_nonneg (eJx T s).1]
  calc
    _ ≤ 1 * (C / r) := mul_le_mul (eJx T s).2
      (jj6 be7.contDiff hr hb center x)
      (norm_nonneg _) (by norm_num)
    _ = _ := one_mul _
theorem adUO {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r)
    (hb : ∀ x : E, ‖fderiv ℝ (fderiv ℝ (be7 (E := E) : E → ℝ)) x‖ ≤ C)
    (center x : E) (T s : ℝ) :
    ‖ajI (ajI (cqo center r T)) (x, s)‖ ≤ C / r ^ 2 := by
  rw [adUM, norm_smul,
    Real.norm_of_nonneg (eJx T s).1]
  calc
    _ ≤ 1 * (C / r ^ 2) := mul_le_mul (eJx T s).2
      (n1x be7.contDiff hC hr hb center x)
      (norm_nonneg _) (by norm_num)
    _ = _ := one_mul _
theorem adUP {C T : ℝ} (hT : 0 < T)
    (hb : ∀ s : ℝ, ‖fderiv ℝ (be7 (E := ℝ) : ℝ → ℝ) s‖ ≤ C)
    (center x : E) (r s : ℝ) :
    ‖azY (cqo center r T) (x, s)‖ ≤ C / T := by
  rw [r6s, norm_mul,
    Real.norm_of_nonneg (gox center r x).1]
  calc
    _ ≤ 1 * (C / T) := mul_le_mul (gox center r x).2
      (adT5 hT hb s) (norm_nonneg _) (by norm_num)
    _ = _ := one_mul _
theorem adUQ (center x : E) (r : ℝ) {T s : ℝ}
    (hT : 0 < T) (hs : T / 2 < s) (hsT : s ≤ T) :
    azY (cqo center r T) (x, s) = 0 := by
  rw [r6s, adT4 hT hs hsT, mul_zero]
end Poincare.acI.Interior
end
end
section
set_option autoImplicit true
noncomputable section
set_option maxSynthPendingDepth 3
open MeasureTheory Real Matrix
open scoped RealInnerProductSpace InnerProductSpace TensorProduct
namespace Poincare.acI.Interior.Kernel
private abbrev Euc (n : Type*) := Qa ℝ n
section Pullback
variable {V F : Type*}
  [Qd V] [Qk ℝ V]
  [Qd F] [Qk ℝ F]
def nyI (L : V ≃L[ℝ] V) (u : Qf V F) :
    Qf V F where
  toFun := fun x => u (L x)
  continuous_toFun := u.continuous.comp L.continuous
  map_bounded' := by
    obtain ⟨C, hC⟩ := u.bounded
    exact ⟨C, fun x y => hC (L x) (L y)⟩
omit [Qk ℝ F] in
@[simp]
theorem afFm (L : V ≃L[ℝ] V)
    (u : Qf V F) (x : V) :
    nyI L u x = u (L x) := rfl
def fAA (L : V ≃L[ℝ] V) :
    (V →L[ℝ] F) →L[ℝ] V →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ V V F).flip
    (L : V →L[ℝ] V)
@[simp]
theorem afFn (L : V ≃L[ℝ] V) (D : V →L[ℝ] F) (v : V) :
    fAA L D v = D (L v) := by
  simp [fAA, ContinuousLinearMap.compL_apply]
def i88 (L : V ≃L[ℝ] V) :
    (V →L[ℝ] V →L[ℝ] F) →L[ℝ] V →L[ℝ] V →L[ℝ] F :=
  let P := fAA (F := F) L
  ((ContinuousLinearMap.compL ℝ V (V →L[ℝ] F) (V →L[ℝ] F)) P).comp
    ((ContinuousLinearMap.compL ℝ V V (V →L[ℝ] F)).flip
      (L : V →L[ℝ] V))
@[simp]
theorem r6w (L : V ≃L[ℝ] V)
    (B : V →L[ℝ] V →L[ℝ] F) (v w : V) :
    i88 L B v w = B (L v) (L w) := by
  simp [i88, fAA, ContinuousLinearMap.compL_apply]
def nyJ (L : V ≃L[ℝ] V)
    (du : Qf V (V →L[ℝ] F)) :
    Qf V (V →L[ℝ] F) :=
  (fAA (F := F) L).compLeftContinuousBounded V (nyI L du)
def nyK (L : V ≃L[ℝ] V)
    (d2u : Qf V (V →L[ℝ] V →L[ℝ] F)) :
    Qf V (V →L[ℝ] V →L[ℝ] F) := by
  let P : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] V →L[ℝ] V →L[ℝ] F :=
    i88 (V := V) (F := F) L
  refine
    { toFun := fun x => P (d2u (L x))
      continuous_toFun := P.continuous.comp (d2u.continuous.comp L.continuous)
      map_bounded' := ?_ }
  obtain ⟨C, hC⟩ := d2u.bounded
  refine ⟨‖P‖ * C, fun x y => (P.dist_le_opNorm _ _).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hC (L x) (L y)) (norm_nonneg P)
@[simp]
theorem afFo (L : V ≃L[ℝ] V)
    (du : Qf V (V →L[ℝ] F)) (x v : V) :
    nyJ L du x v = du (L x) (L v) := by
  simp [nyJ]
@[simp]
theorem afFp (L : V ≃L[ℝ] V)
    (d2u : Qf V (V →L[ℝ] V →L[ℝ] F))
    (x v w : V) :
    nyK L d2u x v w = d2u (L x) (L v) (L w) := by
  simp [nyK]
end Pullback
section adVr
variable {V F : Type*}
  [Qd V] [Qp ℝ V] [FiniteDimensional ℝ V]
  [Qd F] [Qk ℝ F]
theorem n1D {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ V) (B : V →L[ℝ] V →L[ℝ] F) :
    cGD B = ∑ i, B (e i) (e i) := by
  let T : V ⊗[ℝ] V →ₗ[ℝ] F := TensorProduct.lift B.toLinearMap₁₂
  have h := congrArg T
    (InnerProductSpace.canonicalCovariantTensor_eq_sum V e)
  simp only [T, InnerProductSpace.canonicalCovariantTensor, map_sum,
    TensorProduct.lift.tmul, ContinuousLinearMap.toLinearMap₁₂_apply] at h
  rw [r6I]
  exact h
variable {n : Type*} [Fintype n] [DecidableEq n]
def kAG (L : Euc n ≃L[ℝ] Euc n)
    (B : Euc n →L[ℝ] Euc n →L[ℝ] F) : F :=
  ∑ i : n, B (L (EuclideanSpace.basisFun n ℝ i))
    (L (EuclideanSpace.basisFun n ℝ i))
def a0t (A : Matrix n n ℝ)
    (B : Euc n →L[ℝ] Euc n →L[ℝ] F) : F :=
  ∑ i : n, ∑ j : n,
    A i j • B (EuclideanSpace.basisFun n ℝ i)
      (EuclideanSpace.basisFun n ℝ j)
omit [DecidableEq n] in
private theorem adVs (L : Euc n ≃L[ℝ] Euc n)
    (hL : IsSelfAdjoint (L : Euc n →L[ℝ] Euc n))
    (B : Euc n →L[ℝ] Euc n →L[ℝ] F) :
    kAG L B =
      ∑ i : n, ∑ j : n,
        (⟪EuclideanSpace.basisFun n ℝ i,
          L (L (EuclideanSpace.basisFun n ℝ j))⟫_ℝ) •
            B (EuclideanSpace.basisFun n ℝ i)
              (EuclideanSpace.basisFun n ℝ j) := by
  let e := EuclideanSpace.basisFun n ℝ
  have hdiag : ∀ k : n,
      B (L (e k)) (L (e k)) =
        ∑ i : n, ∑ j : n,
          (⟪e i, L (e k)⟫_ℝ * ⟪e j, L (e k)⟫_ℝ) • B (e i) (e j) := by
    intro k
    have hk := e.sum_repr' (L (e k))
    calc
      B (L (e k)) (L (e k)) =
          B (∑ i : n, ⟪e i, L (e k)⟫_ℝ • e i)
            (∑ j : n, ⟪e j, L (e k)⟫_ℝ • e j) :=
        (congrArg (fun z => B z z) hk).symm
      _ = ∑ i : n, ∑ j : n,
          (⟪e i, L (e k)⟫_ℝ * ⟪e j, L (e k)⟫_ℝ) • B (e i) (e j) := by
        simp only [map_sum, map_smul, _root_.sum_apply,
          _root_.smul_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [mul_comm]
  have hcoef : ∀ i j : n,
      (∑ k : n, ⟪e i, L (e k)⟫_ℝ * ⟪e j, L (e k)⟫_ℝ) =
        ⟪e i, L (L (e j))⟫_ℝ := by
    intro i j
    calc
      (∑ k : n, ⟪e i, L (e k)⟫_ℝ * ⟪e j, L (e k)⟫_ℝ) =
          ∑ k : n, ⟪L (e i), e k⟫_ℝ * ⟪e k, L (e j)⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro k hk
        have hleft :
            ⟪e i, L (e k)⟫_ℝ = ⟪L (e i), e k⟫_ℝ := by
          change ⟪e i, (L : Euc n →L[ℝ] Euc n) (e k)⟫_ℝ =
            ⟪(L : Euc n →L[ℝ] Euc n) (e i), e k⟫_ℝ
          exact (hL.isSymmetric (e i) (e k)).symm
        have hright :
            ⟪e j, L (e k)⟫_ℝ = ⟪e k, L (e j)⟫_ℝ := by
          calc
            ⟪e j, L (e k)⟫_ℝ = ⟪L (e k), e j⟫_ℝ :=
              real_inner_comm _ _
            _ = ⟪e k, L (e j)⟫_ℝ := by
              change ⟪(L : Euc n →L[ℝ] Euc n) (e k), e j⟫_ℝ =
                ⟪e k, (L : Euc n →L[ℝ] Euc n) (e j)⟫_ℝ
              exact hL.isSymmetric (e k) (e j)
        rw [hleft, hright]
      _ = ⟪L (e i), L (e j)⟫_ℝ := e.sum_inner_mul_inner _ _
      _ = ⟪e i, L (L (e j))⟫_ℝ := hL.isSymmetric _ _
  unfold kAG
  rw [Finset.sum_congr rfl (fun k _ => hdiag k)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_smul, hcoef]
theorem adUY (A : Matrix n n ℝ) (hA : A.PosDef)
    (B : Euc n →L[ℝ] Euc n →L[ℝ] F) :
    kAG (bHo A hA) B = a0t A B := by
  rw [adVs (bHo A hA) (r6J A hA)]
  unfold a0t
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [nyH]
  have hentry :
      (⟪EuclideanSpace.basisFun n ℝ i,
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A
          (EuclideanSpace.basisFun n ℝ j)⟫_ℝ) = A i j := by
    rw [Matrix.inner_toEuclideanCLM]
    simp [EuclideanSpace.basisFun_apply, dotProduct, Matrix.mulVec]
  rw [hentry]
end adVr
section adVt
variable {n F : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Qd F] [Qk ℝ F] [Ql F]
def r6K (A : Matrix n n ℝ) (hA : A.PosDef) (t : ℝ)
    (a : Qf ℝ ℝ)
    (u : Qf (Euc n) F) (x : Euc n) : F :=
  let L := bHo A hA
  i89 t a (nyI L u) (L.symm x)
def r6L (A : Matrix n n ℝ) (hA : A.PosDef) (t : ℝ)
    (a : Qf ℝ ℝ)
    (du : Qf (Euc n) (Euc n →L[ℝ] F))
    (x : Euc n) : Euc n →L[ℝ] F :=
  let L := bHo A hA
  (i89 t a (nyJ L du) (L.symm x)).comp
    (L.symm : Euc n →L[ℝ] Euc n)
def r6M (A : Matrix n n ℝ) (hA : A.PosDef) (t : ℝ)
    (a : Qf ℝ ℝ)
    (d2u : Qf (Euc n)
      (Euc n →L[ℝ] Euc n →L[ℝ] F))
    (x : Euc n) : Euc n →L[ℝ] Euc n →L[ℝ] F :=
  let L := bHo A hA
  i88 (F := F) L.symm
    (i89 t a (nyK L d2u) (L.symm x))
omit [Nonempty n]
  [Ql F] in
@[simp]
theorem afFq (A : Matrix n n ℝ) (hA : A.PosDef)
    (a : Qf ℝ ℝ)
    (u : Qf (Euc n) F) (x : Euc n) :
    r6K A hA 0 a u x = 0 := by
  simp [r6K]
omit [Nonempty n]
  [Ql F] in
@[simp]
theorem afFr (A : Matrix n n ℝ) (hA : A.PosDef)
    (a : Qf ℝ ℝ)
    (du : Qf (Euc n) (Euc n →L[ℝ] F))
    (x : Euc n) : r6L A hA 0 a du x = 0 := by
  ext v
  simp [r6L]
omit [Nonempty n]
  [Ql F] in
@[simp]
theorem afFs (A : Matrix n n ℝ) (hA : A.PosDef)
    (a : Qf ℝ ℝ)
    (d2u : Qf (Euc n)
      (Euc n →L[ℝ] Euc n →L[ℝ] F))
    (x : Euc n) : r6M A hA 0 a d2u x = 0 := by
  ext v w
  simp [r6M]
end adVt
end Poincare.acI.Interior.Kernel
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace
namespace Poincare.acI.Interior.Kernel
variable {V : Type*}
  [Qd V] [Qp Real V] [FiniteDimensional Real V]
  [Qq V] [Jc V] [Nontrivial V]
def g28 (alpha : NNReal) (x : V) : Real :=
  ‖x‖ ^ (alpha : Real) * bsd x
omit [FiniteDimensional ℝ V] [Qq V] [Jc V] [Nontrivial V] in
theorem r68 (alpha : NNReal) (x : V) :
    0 ≤ g28 alpha x :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (g24 x)
theorem adWl {alpha : NNReal} (aal : alpha ≤ 1) :
    Integrable (g28 alpha : V → Real) := by
  have arJ : Integrable (fun x : V => (1 + ‖x‖) * bsd x) := by
    have fO : Integrable (fun x : V => ‖x‖ * bsd x) := by
      have h3 := (cYM (V := V) 3
        (by positivity : (0 : Real) < (4 : Real)⁻¹)).const_mul
          ((4 : Real)⁻¹ * (aQ3 V)⁻¹)
      have h1 := (cYM (V := V) 1
        (by positivity : (0 : Real) < (4 : Real)⁻¹)).const_mul
          ((2 : Real)⁻¹ * (aQ3 V)⁻¹)
      have heq : (fun x : V => ‖x‖ * bsd x) = fun x : V =>
          ((4 : Real)⁻¹ * (aQ3 V)⁻¹) *
              (‖x‖ ^ 3 * Real.exp (-(4 : Real)⁻¹ * ‖x‖ ^ 2)) +
            ((2 : Real)⁻¹ * (aQ3 V)⁻¹) *
              (‖x‖ ^ 1 * Real.exp (-(4 : Real)⁻¹ * ‖x‖ ^ 2)) := by
        funext x
        unfold bsd auo
        ring
      rw [heq]
      exact h3.add h1
    have h := (nyN (V := V)).add fO
    have heq : (fun x : V => (1 + ‖x‖) * bsd x) =
        fun x : V => bsd x + ‖x‖ * bsd x := by
      funext x
      ring
    rw [heq]
    exact h
  refine arJ.mono' ?_ ?_
  · have hpow : Qi (fun x : V => ‖x‖ ^ (alpha : Real)) :=
      continuous_norm.rpow_const (fun _ => Or.inr alpha.coe_nonneg)
    have glR : Qi (bsd : V → Real) := by
      unfold bsd auo aQ3
      fun_prop
    exact (hpow.mul glR).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (r68 alpha x)]
  have ckh : ‖x‖ ^ (alpha : Real) ≤ 1 + ‖x‖ := by
    by_cases hx : ‖x‖ ≤ 1
    · exact (Real.rpow_le_one (norm_nonneg x) hx alpha.coe_nonneg).trans
        (le_add_of_nonneg_right (norm_nonneg x))
    · have hx' : 1 ≤ ‖x‖ := le_of_not_ge hx
      exact (Real.rpow_le_self_of_one_le hx' (by exact_mod_cast aal)).trans
        (le_add_of_nonneg_left zero_le_one)
  exact mul_le_mul_of_nonneg_right ckh (g24 x)
def dLe (alpha : NNReal) : Real :=
  ∫ x : V, g28 alpha x
omit [Nontrivial V] in
theorem adU5 (alpha : NNReal) : 0 ≤ dLe (V := V) alpha :=
  integral_nonneg (r68 alpha)
def dwa (alpha : NNReal) (t : Real) (x : V) : Real :=
  ((afG t) ^ Module.finrank Real V)⁻¹ * t⁻¹ *
    (afG t) ^ (alpha : Real) *
      g28 alpha ((afG t)⁻¹ • x)
omit [Qq V] [Jc V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem r6T (alpha : NNReal) {t : Real} (ht : 0 < t) (x : V) :
    dwa alpha t x = ‖x‖ ^ (alpha : Real) * bRz t x := by
  have hr : 0 < afG t := a1q ht
  have hx : x = afG t • ((afG t)⁻¹ • x) := by
    simp [hr.ne']
  have ckh : ‖x‖ ^ (alpha : Real) =
      (afG t) ^ (alpha : Real) *
        ‖(afG t)⁻¹ • x‖ ^ (alpha : Real) := by
    calc
      ‖x‖ ^ (alpha : Real) =
          ‖afG t • ((afG t)⁻¹ • x)‖ ^ (alpha : Real) :=
        congrArg (fun z : V => ‖z‖ ^ (alpha : Real)) hx
      _ = (afG t * ‖(afG t)⁻¹ • x‖) ^ (alpha : Real) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      _ = (afG t) ^ (alpha : Real) *
          ‖(afG t)⁻¹ • x‖ ^ (alpha : Real) :=
        Real.mul_rpow hr.le (norm_nonneg _)
  have aek : afG t ^ 2 = t := by
    simpa [afG] using Real.sq_sqrt ht.le
  have jg : t⁻¹ = (afG t)⁻¹ * (afG t)⁻¹ := by
    field_simp [hr.ne', ht.ne']
    nlinarith [aek]
  unfold dwa bRz g28
  rw [ckh, jg]
  ring
theorem r6U {alpha : NNReal} (aal : alpha ≤ 1)
    {t : Real} (ht : 0 < t) :
    Integrable (dwa (V := V) alpha t) := by
  unfold dwa
  exact (adWl (V := V) aal).comp_smul
    (inv_ne_zero (a1q ht).ne') |>.const_mul _
omit [Nontrivial V] in
theorem r6V (alpha : NNReal) {t : Real} (ht : 0 < t) :
    ∫ x : V, dwa alpha t x =
      t⁻¹ * (afG t) ^ (alpha : Real) * dLe (V := V) alpha := by
  have hr : 0 < afG t := a1q ht
  unfold dwa dLe
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg
      (volume : Measure V) (g28 alpha) hr.le]
  simp only [smul_eq_mul]
  field_simp [hr.ne']
def d1w (alpha : NNReal) (t : Real) : Real :=
  t ^ ((alpha : Real) / 2 - 1)
omit [Qq V] [Jc V] [Nontrivial V] in
theorem r6W (alpha : NNReal) {t : Real} (ht : 0 < t) :
    t⁻¹ * (afG t) ^ (alpha : Real) = d1w alpha t := by
  unfold d1w afG
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one,
    ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
  congr 1
  ring
omit [FiniteDimensional ℝ V] [Qq V] [Jc V] [Nontrivial V] in
theorem r6S (alpha : NNReal) {t : Real} (ht : 0 < t)
    (v w x : V) :
    ‖aYF t v w x‖ * ‖x‖ ^ (alpha : Real) ≤
      ‖v‖ * ‖w‖ * dwa alpha t x := by
  rw [r6T alpha ht]
  calc
    ‖aYF t v w x‖ * ‖x‖ ^ (alpha : Real) ≤
        (‖v‖ * ‖w‖ * bRz t x) * ‖x‖ ^ (alpha : Real) :=
      mul_le_mul_of_nonneg_right (g26 ht v w x)
        (Real.rpow_nonneg (norm_nonneg x) _)
    _ = ‖v‖ * ‖w‖ * (‖x‖ ^ (alpha : Real) * bRz t x) := by
      ring
section Cancellation
end Cancellation
theorem adWm {alpha : NNReal} (aal : 0 < alpha)
    {t : Real} :
    Jb (fun s : Real => d1w alpha (t - s)) volume 0 t := by
  have hpow : Jb
      (fun u : Real => u ^ ((alpha : Real) / 2 - 1)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by
      have : 0 < (alpha : Real) := by exact_mod_cast aal
      linarith)
  have href := hpow.symm.comp_sub_left t
  simpa only [d1w, sub_self, sub_zero] using href
theorem adWn {alpha : NNReal} (aal : 0 < alpha)
    {t : Real} :
    ∫ s : Real in 0..t, d1w alpha (t - s) =
      (2 / (alpha : Real)) * t ^ ((alpha : Real) / 2) := by
  unfold d1w
  rw [intervalIntegral.integral_comp_sub_left
    (fun u : Real => u ^ ((alpha : Real) / 2 - 1)) t]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by
    have : 0 < (alpha : Real) := by exact_mod_cast aal
    linarith))]
  have afFB : (alpha : Real) ≠ 0 := by exact_mod_cast aal.ne'
  have hexp : (alpha : Real) / 2 - 1 + 1 = (alpha : Real) / 2 := by ring
  rw [hexp, Real.zero_rpow (by positivity)]
  field_simp
  ring
section i9e
end i9e
end Poincare.acI.Interior.Kernel
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Real Set
open scoped NNReal RealInnerProductSpace
namespace Poincare.acI.Interior.Kernel
section adWo
variable {V F : Type*}
  [Qd V] [Qp ℝ V] [FiniteDimensional ℝ V]
  [Qq V] [Jc V]
  [Nontrivial V]
  [Qd F] [Qk ℝ F] [Ql F]
def bu9 (t : ℝ) (f : ℝ → Qf V F) (x : V) : F :=
  ∫ s : ℝ in 0..t, eln (t - s) (f s) x
end adWo
section adWp
variable {V F : Type*}
  [Qd V] [Qp ℝ V] [FiniteDimensional ℝ V]
  [Qq V] [Jc V]
  [Nontrivial V]
  [Qd F] [Qk ℝ F] [Ql F]
def ny1 (v : V) (K : ℝ≥0) : ℝ :=
  ‖v‖ * (K : ℝ) * b0a V
def ny2 (v : V) (K : ℝ≥0) (t s : ℝ) : ℝ :=
  ny1 v K * dyf (t - s)
omit [Nontrivial V] in
theorem adWq {t : ℝ} (v : V) (K : ℝ≥0) :
    Jb (ny2 v K t) volume 0 t := by
  exact (adV3).const_mul (ny1 v K)
def hkX (t : ℝ) (v : V)
    (f : ℝ → Qf V F) (x : V) : F :=
  ∫ s : ℝ in 0..t, b4R (t - s) v (f s) x
omit [Ql F] in
theorem n0S {t : ℝ} (ht : 0 < t) {K : ℝ≥0}
    (f : ℝ → Qf V F)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖f s‖ ≤ K)
    (v x : V)
    (hmeas : AEStronglyMeasurable
      (fun s : ℝ => b4R (t - s) v (f s) x)
      (volume.restrict (Set.uIoc (0 : ℝ) t))) :
    Jb
      (fun s : ℝ => b4R (t - s) v (f s) x) volume 0 t := by
  apply (adWq v K).mono_fun' hmeas
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
    simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (s := Set.uIoc (0 : ℝ) t) hne] with s hs hst
  rw [Set.uIoc_of_le ht.le] at hs
  have gAQ : s < t := lt_of_le_of_ne hs.2 hst
  have hpos : 0 < t - s := sub_pos.mpr gAQ
  have hcoef : 0 ≤ ‖v‖ * (afG (t - s))⁻¹ * b0a V := by
    exact mul_nonneg
      (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (a1q hpos).le))
      (hj9 (V := V))
  calc
    ‖b4R (t - s) v (f s) x‖ ≤
        (‖v‖ * (afG (t - s))⁻¹ * b0a V) * ‖f s‖ :=
      kPv hpos v (f s) x
    _ ≤ (‖v‖ * (afG (t - s))⁻¹ * b0a V) * (K : ℝ) :=
      mul_le_mul_of_nonneg_left (hf s ⟨hs.1.le, hs.2⟩) hcoef
    _ = ny2 v K t s := by
      rw [← n0R hpos]
      unfold ny2 ny1
      ring
end adWp
end Poincare.acI.Interior.Kernel
end
end
section
open MeasureTheory Set
open scoped Manifold ContDiff ENNReal
noncomputable section
universe u
namespace PoincareMT.aUD
variable {n : ℕ} {M : Type u} [Qh M]
  [Qr (Qa ℝ (Fin n)) M] [Qw (𝓡 n) ∞ M]
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
namespace a6P
variable (d : a6P (n := n) (M := M))
def d9N (i : d.centers) (k : ℕ) : Set M :=
  (d.chart i).source ∩ {x | 1 / (k + 1 : ℝ) < d.weight i x}
theorem jIt (i : d.centers) (k : ℕ) :
    IsOpen (d.d9N i k) :=
  (d.chart i).open_source.inter (isOpen_lt continuous_const (d.weight i).continuous)
theorem ad0s (i : d.centers) (k : ℕ) {x : M}
    (hx : x ∈ d.d9N i k) :
    d.chart i x ∈ eFT (d.chart i) (d.weight i) k := by
  refine ⟨(d.chart i).map_source hx.1, ?_⟩
  change 1 / (k + 1 : ℝ) < d.weight i ((d.chart i).symm (d.chart i x))
  rw [(d.chart i).left_inv hx.1]
  exact hx.2
theorem ad0t :
    Set.univ ⊆ ⋃ ik : d.centers × ℕ, d.d9N ik.1 ik.2 := by
  intro x _
  obtain ⟨i, hi⟩ := d.nzJ x
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hi
  apply Set.mem_iUnion.mpr
  refine ⟨(i, k), ?_, hk⟩
  exact d.cR6 i (subset_tsupport (d.weight i) hi.ne')
end a6P
structure aXl (d : a6P (n := n) (M := M)) where
  patches : Finset (d.centers × ℕ)
  partition : SmoothPartitionOfUnity patches (𝓡 n) M Set.univ
  support_subset : ∀ a : patches,
    tsupport (partition a) ⊆ d.d9N a.val.1 a.val.2
namespace aXl
variable {d : a6P (n := n) (M := M)} (L : aXl d)
def chart (a : L.patches) : Qo M ModelE := d.chart a.val.1
def weight (a : L.patches) : C(M, ℝ) :=
  ⟨L.partition a, (L.partition a).contMDiff.continuous⟩
def region (a : L.patches) : Set ModelE :=
  eFT (L.chart a) (d.weight a.val.1) a.val.2
def aOp (a : L.patches) : ℝ := 1 / (a.val.2 + 1 : ℝ)
def gBs (a : L.patches) : Set ModelE := L.chart a '' tsupport (L.weight a)
theorem b1L (a : L.patches) : Jd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (L.weight a) :=
  (L.partition a).contMDiff
theorem weight_nonneg (a : L.patches) (x : M) : 0 ≤ L.weight a x :=
  L.partition.nonneg a x
theorem i9t (a : L.patches) (x : M) : L.weight a x ≤ 1 :=
  L.partition.le_one a x
theorem weight_sum (x : M) : (∑ a : L.patches, L.weight a x) = 1 := by
  simpa only [weight, ContinuousMap.coe_mk, finsum_eq_sum_of_fintype] using
    L.partition.sum_eq_one (Set.mem_univ x)
theorem bvT (a : L.patches) :
    tsupport (L.weight a) ⊆ (L.chart a).source :=
  (L.support_subset a).trans Set.inter_subset_left
theorem aKS (a : L.patches) : IsOpen (L.region a) :=
  (L.chart a).isOpen_inter_preimage_symm
    (isOpen_lt continuous_const (d.weight a.val.1).continuous)
theorem db3 (a : L.patches) : L.region a ⊆ (L.chart a).target :=
  Set.inter_subset_left
theorem doQ (a : L.patches) : 0 < L.aOp a :=
  div_pos zero_lt_one (Nat.cast_add_one_pos a.val.2)
theorem ilc (a : L.patches) : L.gBs a ⊆ L.region a := by
  rintro _ ⟨x, hx, rfl⟩
  exact d.ad0s a.val.1 a.val.2 (L.support_subset a hx)
variable [Qq M] [Jc M]
theorem d9F (a : L.patches) :
    ENNReal.ofReal (L.aOp a) • (volume.restrict (L.region a)).map (L.chart a).symm ≤
      d.measure :=
  (r7Y (L.chart a) (d.weight a.val.1) a.val.2).trans
    (Measure.le_sum (fun i : d.centers => bEp (d.chart i) (d.weight i)) a.val.1)
variable [CompactSpace M]
theorem o5N (a : L.patches) : Qn (L.gBs a) :=
  (isClosed_tsupport (L.weight a)).isCompact.image_of_continuousOn
    ((L.chart a).continuousOn.mono (L.bvT a))
end aXl
variable [T2Space M] [CompactSpace M]
theorem o8I (d : a6P (n := n) (M := M)) :
    Nonempty (aXl d) := by
  classical
  let U : d.centers × ℕ → Set M := fun ik => d.d9N ik.1 ik.2
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun ik => d.jIt ik.1 ik.2) d.ad0t
  have hcover : Set.univ ⊆ ⋃ a : s, U a.val := by
    intro x hx
    have hxs := hs hx
    simp only [Set.mem_iUnion] at hxs
    obtain ⟨ik, hiks, hxU⟩ := hxs
    exact Set.mem_iUnion.mpr ⟨⟨ik, hiks⟩, hxU⟩
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ
    (fun a : s => U a.val)
    (fun a => d.jIt a.val.1 a.val.2) hcover
  exact ⟨⟨s, ψ, hψ⟩⟩
end PoincareMT.aUD
end
end
section
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace PoincareMT.anS
variable {n : ℕ}
private theorem r8D :
    Qe ℝ 1 (fun A : Matrix (Fin n) (Fin n) ℝ => A.det) := by
  have h : Qe ℝ 1 (fun A : Matrix (Fin n) (Fin n) ℝ =>
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i, A (σ i) i) := by
    fun_prop
  convert h using 1
  funext A
  exact Matrix.det_apply' A
private theorem ad0D :
    Qe ℝ 1 (fun A : Matrix (Fin n) (Fin n) ℝ => A.adjugate) := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  change Qe ℝ 1
    (fun x : Matrix (Fin n) (Fin n) ℝ => Matrix.adjugate x i j)
  have hrow : Qe ℝ 1 (fun A : Matrix (Fin n) (Fin n) ℝ =>
      A.updateRow j (Pi.single i 1)) := by
    apply contDiff_pi.2
    intro r
    apply contDiff_pi.2
    intro c
    by_cases hr : r = j
    · subst r
      simp [Matrix.updateRow_apply]
      fun_prop
    · simp [Matrix.updateRow_apply, hr]
      fun_prop
  have hc := (r8D (n := n)).comp hrow
  convert hc using 1 <;> funext A <;>
    simp only [Function.comp_apply, Matrix.adjugate_apply]
theorem adY1
    (G : Matrix (Fin n) (Fin n) ℝ) (hdet : G.det ≠ 0) :
    Ja ℝ 1 (fun A : Matrix (Fin n) (Fin n) ℝ => A⁻¹) G := by
  have hd : Ja ℝ 1
      (fun A : Matrix (Fin n) (Fin n) ℝ => A.det) G :=
    (r8D (n := n)).contDiffAt
  have hi := hd.inv hdet
  have ha : Ja ℝ 1
      (fun A : Matrix (Fin n) (Fin n) ℝ => A.adjugate) G :=
    (ad0D (n := n)).contDiffAt
  have hs : Ja ℝ 1 (fun A : Matrix (Fin n) (Fin n) ℝ =>
      A.det⁻¹ • A.adjugate) G := hi.smul ha
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv'] using hs
end PoincareMT.anS
end
end
section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
universe u
namespace PoincareMT.aUD
section Euclidean
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem ad0F :
    Qe ℝ ∞ (fun A : Fin n → Fin n → ℝ => Matrix.det A) := by
  classical
  have am5 : Qe ℝ ∞ (fun A : Fin n → Fin n → ℝ =>
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i) := by
    fun_prop
  simpa only [Matrix.det_apply'] using am5
theorem ad0G : Qe ℝ ∞ (fun L : E →L[ℝ] E => L.det) := by
  classical
  let b := PiLp.basisFun 2 ℝ (Fin n)
  have a7E : Qe ℝ ∞
      (fun L : E →L[ℝ] E => fun i j : Fin n => L (b j) i) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    have hv : Qe ℝ ∞ (fun L : E →L[ℝ] E => L (b j)) :=
      contDiff_id.clm_apply contDiff_const
    exact (contDiff_piLp 2).mp hv i
  have heq : (fun L : E →L[ℝ] E => L.det) =
      (fun L : E →L[ℝ] E => Matrix.det (fun i j : Fin n => L (b j) i)) := by
    funext L
    change LinearMap.det L.toLinearMap = Matrix.det (fun i j : Fin n => L (b j) i)
    rw [← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    simp only [LinearMap.toMatrix_apply, b, PiLp.basisFun_repr]
    rfl
  rw [heq]
  exact ad0F.comp a7E
theorem ad0H (e : Qo E E)
    (he : Qg ℝ ∞ e e.source) (hi : Qg ℝ ∞ e.symm e.target)
    {z : E} (hz : z ∈ e.source) : (fderiv ℝ e z).IsInvertible := by
  have hf : Qt ℝ e z :=
    (he.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hg : Qt ℝ e.symm (e z) :=
    (hi.contDiffAt (e.open_target.mem_nhds (e.map_source hz))).differentiableAt (by simp)
  have hleft : e.symm ∘ e =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_source.mem_nhds hz] with y hy
    exact e.left_inv hy
  have hright : e ∘ e.symm =ᶠ[𝓝 (e z)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hz)] with y hy
    exact e.right_inv hy
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := fderiv ℝ e.symm (e z))
  · have hf' : Qt ℝ e (e.symm (e z)) := by
      simpa only [e.left_inv hz] using hf
    have h := hright.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp (e z) hf' hg, e.left_inv hz, fderiv_id] at h
    exact h
  · have h := hleft.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z hg hf, fderiv_id] at h
    exact h
theorem r8E {L : E →L[ℝ] E} (hL : L.IsInvertible) : L.det ≠ 0 := by
  obtain ⟨e, he⟩ := hL
  rw [← he]
  exact e.toLinearEquiv.isUnit_det'.ne_zero
end Euclidean
variable {n : ℕ} {M : Type u} [Qh M]
  [Qr (Qa ℝ (Fin n)) M] [Qw (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
def b8x (p q : M) : Qo E E :=
  (chartAt E p).symm.trans (chartAt E q)
@[simp] theorem afFR (p q : M) (z : E) :
    b8x p q z = chartAt E q ((chartAt E p).symm z) := rfl
@[simp] theorem afFS (p q : M) :
    (b8x (n := n) p q).source = di1 (n := n) p q := rfl
@[simp] theorem afFT (p q : M) :
    (b8x (n := n) p q).target = di1 (n := n) q p := rfl
theorem kBc (p q : M) :
    Qg ℝ ∞ (b8x (n := n) p q) (b8x (n := n) p q).source := by
  have he : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chartAt E q) (chartAt E q).source :=
    contMDiffOn_chart (I := 𝓡 n) (x := q)
  have hi : ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞ (chartAt E p).symm (chartAt E p).target :=
    contMDiffOn_chart_symm (I := 𝓡 n) (x := p)
  exact (he.comp (hi.mono inter_subset_left) (fun _ hz => hz.2)).contDiffOn
theorem ad0I (p q : M) :
    Qg ℝ ∞ (b8x (n := n) p q).symm (b8x (n := n) p q).target :=
  kBc q p
theorem r8F (p q : M) {z : E}
    (hz : z ∈ di1 p q) : (fderiv ℝ (b8x p q) z).IsInvertible :=
  ad0H (b8x p q)
    (kBc p q) (ad0I p q) hz
def eFV (p q : M) (z : E) : ℝ :=
  |(fderiv ℝ (b8x p q) z).det|
theorem ad0J (p q : M) (z : E) :
    0 ≤ eFV p q z := abs_nonneg _
theorem ad0K (p q : M) {z : E}
    (hz : z ∈ di1 p q) : 0 < eFV p q z :=
  abs_pos.mpr (r8E (r8F p q hz))
theorem ad0L (p q : M) :
    Qg ℝ ∞ (eFV (n := n) p q) (di1 (n := n) p q) := by
  have hd : Qg ℝ ∞ (fun z : E => (fderiv ℝ (b8x p q) z).det)
      (di1 (n := n) p q) :=
    ad0G.comp_contDiffOn ((kBc p q).fderiv_of_isOpen
      (b8x p q).open_source (by simp))
  exact hd.abs (fun z hz =>
    r8E (r8F p q hz))
end PoincareMT.aUD
end
end
section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
universe u v
namespace PoincareMT.fjf
open aUD bg2 bIl
variable {n : ℕ} {M : Type u} [Qh M] [Qq M] [Jc M]
local notation "E" => EuclideanSpace ℝ (Fin n)
def cuu (e : Qo M E) : M → E := e.source.indicator e
theorem dSP (e : Qo M E) :
    Measurable (cuu e) := by
  classical
  change Measurable (e.source.piecewise e (fun _ => 0))
  exact e.continuousOn.measurable_piecewise continuous_const.continuousOn e.open_source.measurableSet
theorem fRZ (e : Qo M E) {x : M} (hx : x ∈ e.source) :
    cuu e x = e x := indicator_of_mem hx _
theorem ad09 (e : Qo M E)
    {K : Set M} (hK : Qv K) (hKs : K ⊆ e.source) :
    (db4 e K).map (cuu e) = volume.restrict (e '' K) := by
  unfold db4
  rw [AEMeasurable.map_map_of_aemeasurable (dSP e).aemeasurable
    (nzP e hK hKs)]
  calc
    _ = (volume.restrict (e '' K)).map id := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem (ild e hK hKs)] with y hy
      obtain ⟨x, hxK, rfl⟩ := hy
      change cuu e (e.symm (e x)) = e x
      rw [e.left_inv (hKs hxK), fRZ e (hKs hxK)]
    _ = _ := Measure.map_id
theorem jI4 (e : Qo M E)
    {K : Set M} (hK : Qv K) (hKs : K ⊆ e.source)
    {μ : Measure M} {C : ℝ≥0∞} (hdom : μ.restrict K ≤ C • db4 e K) :
    (μ.restrict K).map (cuu e) ≤ C • (volume : Measure E) := by
  have hm := Measure.map_mono_of_aemeasurable hdom (dSP e).aemeasurable
  rw [Measure.map_smul, ad09 e hK hKs] at hm
  exact hm.trans (smul_le_smul_left C Measure.restrict_le_self)
variable {V : Type v} [Qd V] [Qk ℝ V]
def ilZ (e : Qo M E)
    {K : Set M} (hK : Qv K) (hKs : K ⊆ e.source)
    {μ : Measure M} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hdom : μ.restrict K ≤ C • db4 e K) :
    Lp V 2 (volume : Measure E) →L[ℝ] Lp V 2 μ :=
  (dyN hK).toContinuousLinearMap.comp
    (b98 (cuu e) (dSP e).aemeasurable hC
      (jI4 e hK hKs hdom))
theorem v0j (e : Qo M E)
    {K : Set M} (hK : Qv K) (hKs : K ⊆ e.source)
    {μ : Measure M} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hdom : μ.restrict K ≤ C • db4 e K)
    (F : Lp V 2 (volume : Measure E)) :
    ilZ e hK hKs hC hdom F =ᵐ[μ] K.indicator (fun x => F (e x)) := by
  have hp := c9E (cuu e)
    (dSP e).aemeasurable hC
    (jI4 e hK hKs hdom) F
  apply (js3 hK _).trans
  apply ((ae_eq_restrict_iff_indicator_ae_eq hK).mp hp).trans
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ K
  · simp only [indicator_of_mem hx, Function.comp_apply, fRZ e (hKs hx)]
  · simp only [indicator_of_notMem hx]
theorem jIk (e : Qo M E)
    {K : Set M} (hK : Qv K) (hKs : K ⊆ e.source)
    {μ : Measure M} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hdom : μ.restrict K ≤ C • db4 e K)
    {f : E → V} (hf : MemLp f 2 volume) :
    ilZ e hK hKs hC hdom (hf.toLp f) =ᵐ[μ] K.indicator (fun x => f (e x)) := by
  have hp := r8J (cuu e)
    (dSP e).aemeasurable hC
    (jI4 e hK hKs hdom) hf
  apply (js3 hK _).trans
  apply ((ae_eq_restrict_iff_indicator_ae_eq hK).mp hp).trans
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ K
  · simp only [indicator_of_mem hx, Function.comp_apply, fRZ e (hKs hx)]
  · simp only [indicator_of_notMem hx]
end PoincareMT.fjf
end
end
section
open MeasureTheory Set Filter LineDeriv
open scoped Topology ENNReal SchwartzMap LineDeriv ContDiff
noncomputable section
namespace PoincareMT.bIl
variable {n : ℕ}
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
theorem r7m {U : Set ModelE} (hU : IsOpen U) {w : ModelE → ℝ}
    (hzero : ∀ (η : 𝓢(ModelE, ℝ)), Qb η → tsupport η ⊆ U →
      (fun x => η x * w x) =ᵐ[volume] 0) : w =ᵐ[volume.restrict U] 0 := by
  classical
  have hex (x : U) : ∃ η : 𝓢(ModelE, ℝ),
      Qb η ∧ tsupport η ⊆ U ∧ η x = 1 := by
    obtain ⟨f, hfU, hfc, hfs, _, hfx⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds x.property)
    exact ⟨hfc.toSchwartzMap hfs, hfc, hfU, hfx⟩
  choose η hcompact hsub hvalue using hex
  have hcover : (⋃ x : U, Function.support (η x)) = U := by
    apply Set.Subset.antisymm
    · apply Set.iUnion_subset
      intro x
      exact (subset_tsupport (η x)).trans (hsub x)
    · intro x hx
      apply Set.mem_iUnion.mpr
      refine ⟨⟨x, hx⟩, ?_⟩
      change η ⟨x, hx⟩ x ≠ 0
      rw [hvalue]
      exact one_ne_zero
  obtain ⟨s, hsc, eKX⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : U => Function.support (η x)) (fun x => (η x).continuous.isOpen_support)
  have agh : ∀ᵐ y ∂(volume : Measure ModelE), ∀ x ∈ s, η x y * w y = 0 := by
    apply (ae_ball_iff hsc).mpr
    intro x _
    exact hzero (η x) (hcompact x) (hsub x)
  apply (ae_restrict_iff' hU.measurableSet).mpr
  filter_upwards [agh] with y hy
  intro hyU
  have caS : y ∈ ⋃ x ∈ s, Function.support (η x) := by
    rw [eKX, hcover]
    exact hyU
  simp only [Set.mem_iUnion] at caS
  obtain ⟨x, hxs, hyη⟩ := caS
  exact (mul_eq_zero.mp (hy x hxs)).resolve_left hyη
variable {iota : Type*} [Fintype iota]
theorem adWQ
    (a : iota → 𝓢(ModelE, ℝ)) (v : iota → ModelE)
    (η : 𝓢(ModelE, ℝ)) (hη : Qb η) {U : Set ModelE}
    (hU : IsOpen U) (hηU : tsupport η ⊆ U) (f : ModelE → ℝ)
    (hf : Qg ℝ ∞ f U) (hfLp : MemLp f 2 (volume.restrict U))
    (dLf : MemLp (fun x => ∑ i, a i x * fderiv ℝ f x (v i)) 2 (volume.restrict U)) :
    (cNv a v (cbw η hη hU hηU f hf)).toLp 2 volume =
      dwe η hU.measurableSet (dLf.toLp (fun x => ∑ i, a i x * fderiv ℝ f x (v i))) +
        dwe (cNv a v η) hU.measurableSet (hfLp.toLp f) := by
  apply Lp.ext
  have adWR : tsupport (cNv a v η) ⊆ U :=
    (adWS a v η).trans hηU
  filter_upwards [
    (cNv a v (cbw η hη hU hηU f hf)).coeFn_toLp 2 volume,
    ny4 η hU.measurableSet hηU dLf,
    ny4 (cNv a v η) hU.measurableSet adWR hfLp,
    Lp.coeFn_add
      (dwe η hU.measurableSet (dLf.toLp (fun x => ∑ i, a i x * fderiv ℝ f x (v i))))
      (dwe (cNv a v η) hU.measurableSet (hfLp.toLp f))]
    with x adD hmain hcomm hadd
  rw [adD, hadd, Pi.add_apply, hmain, hcomm,
    adWT a v η hη hU hηU f hf]
  ring
theorem adWU
    (a : iota → 𝓢(ModelE, ℝ)) (v : iota → ModelE) {U : Set ModelE}
    (hU : IsOpen U) (f : ℕ → ModelE → ℝ)
    (hf : ∀ j, Qg ℝ ∞ (f j) U)
    (hfLp : ∀ j, MemLp (f j) 2 (volume.restrict U))
    (dLf : ∀ j, MemLp (fun x => ∑ i, a i x * fderiv ℝ (f j) x (v i))
      2 (volume.restrict U))
    (w : Lp ℝ 2 (volume.restrict U))
    (b5s : Tendsto (fun j => (hfLp j).toLp (f j)) atTop (𝓝 0))
    (i9g : Tendsto (fun j => (dLf j).toLp
      (fun x => ∑ i, a i x * fderiv ℝ (f j) x (v i))) atTop (𝓝 w))
    (η : 𝓢(ModelE, ℝ)) (hη : Qb η) (hηU : tsupport η ⊆ U) :
    dwe η hU.measurableSet w = 0 := by
  let g : ℕ → 𝓢(ModelE, ℝ) := fun j => cbw η hη hU hηU (f j) (hf j)
  have d6i : Tendsto (fun j => (g j).toLp 2 volume) atTop (𝓝 0) :=
    (r7n η hU.measurableSet b5s).congr'
      (Eventually.of_forall (fun j =>
        adWV η hη hU hηU (hf j) (hfLp j)))
  have hmain := ((dwe η hU.measurableSet).continuous.tendsto w).comp i9g
  have hcomm := r7n (cNv a v η) hU.measurableSet b5s
  have hderiv : Tendsto (fun j => (cNv a v (g j)).toLp 2 volume)
      atTop (𝓝 (dwe η hU.measurableSet w)) := by
    have hsum := (hmain.add hcomm).congr' (Eventually.of_forall (fun j =>
      (adWQ a v η hη hU hηU (f j) (hf j) (hfLp j) (dLf j)).symm))
    simpa only [add_zero] using hsum
  exact adWW a v g _ d6i hderiv
theorem adWX
    (a : iota → 𝓢(ModelE, ℝ)) (v : iota → ModelE) {U : Set ModelE}
    (hU : IsOpen U) (f : ℕ → ModelE → ℝ)
    (hf : ∀ j, Qg ℝ ∞ (f j) U)
    (hfLp : ∀ j, MemLp (f j) 2 (volume.restrict U))
    (dLf : ∀ j, MemLp (fun x => ∑ i, a i x * fderiv ℝ (f j) x (v i))
      2 (volume.restrict U))
    (w : Lp ℝ 2 (volume.restrict U))
    (b5s : Tendsto (fun j => (hfLp j).toLp (f j)) atTop (𝓝 0))
    (i9g : Tendsto (fun j => (dLf j).toLp
      (fun x => ∑ i, a i x * fderiv ℝ (f j) x (v i))) atTop (𝓝 w)) : w = 0 := by
  apply Lp.ext
  apply (r7m hU ?_).trans (Lp.coeFn_zero ℝ 2 (volume.restrict U)).symm
  intro η hη hηU
  have hlim := adWU a v hU f hf hfLp dLf w
    b5s i9g η hη hηU
  have hcoe := i9h η hU.measurableSet hηU w
  rw [hlim] at hcoe
  exact hcoe.symm.trans (Lp.coeFn_zero ℝ 2 (volume : Measure ModelE))
end PoincareMT.bIl
end
end
section
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter LineDeriv
open scoped Topology SchwartzMap LineDeriv ContDiff
noncomputable section
namespace PoincareMT.bIl
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem i9i (η : 𝓢(E, ℝ)) (hη : Qb η)
    {U : Set E} (hU : IsOpen U) (hηU : tsupport η ⊆ U)
    {f : E → ℝ} (hf : Qg ℝ ∞ f U) : Integrable (fun x => f x * η x) volume := by
  apply ((cbw η hη hU hηU f hf).integrable (μ := volume)).congr
  exact Eventually.of_forall (fun x => by rw [lAO, mul_comm])
theorem r7o (η : 𝓢(E, ℝ)) (hη : Qb η) (v : E) :
    Qb (∂_{v} η : 𝓢(E, ℝ)) :=
  hη.of_isClosed_subset (isClosed_tsupport _) (SchwartzMap.tsupport_lineDerivOp_subset v η)
theorem adW3 (η : 𝓢(E, ℝ)) (hη : Qb η)
    {U : Set E} (hU : IsOpen U) (hηU : tsupport η ⊆ U)
    {f : E → ℝ} (hf : Qg ℝ ∞ f U) (v : E) :
    (∫ x, f x * fderiv ℝ η x v) = -(∫ x, fderiv ℝ f x v * η x) := by
  have hdf : Qg ℝ ∞ (fun x => fderiv ℝ f x v) U :=
    (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hf'g : Integrable (fun x => fderiv ℝ f x v * η x) volume :=
    i9i η hη hU hηU hdf
  have hfg' : Integrable (fun x => f x * fderiv ℝ η x v) volume :=
    i9i (∂_{v} η) (r7o η hη v)
      hU ((SchwartzMap.tsupport_lineDerivOp_subset v η).trans hηU) hf
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg'
    (i9i η hη hU hηU hf)
    (fun x hx => (hf.contDiffAt (hU.mem_nhds (hηU hx))).differentiableAt (by simp))
    (fun _ _ => η.differentiableAt)
end PoincareMT.bIl
end
end
section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000
open MeasureTheory
open scoped Manifold ContDiff Bundle Topology
noncomputable section
universe u v
namespace PoincareMT.aw8
variable {n : ℕ} {M : Type u} [Qh M]
  [Qr (Qa ℝ (Fin n)) M] [Qw (𝓡 n) ∞ M]
theorem cmL (h : alv (n := n) (M := M))
    (V W : akQ (n := n) (M := M)) :
    Jd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => h x (V x) (W x)) := by
  have hb : Jd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun x : M => (⟨x, h x (V x) (W x)⟩ :
        Bundle.TotalSpace ℝ (fun _ : M => ℝ))) :=
    h.contMDiff.clm_bundle_apply₂ V.contMDiff W.contMDiff
  intro x
  have hx := (Bundle.contMDiffAt_totalSpace.mp (hb x)).2
  change ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => h y (V y) (W y)) x at hx
  exact hx
theorem bPK {f : M → ℝ} (hf : Jd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (V : akQ (n := n) (M := M)) :
    Jd (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x (V x)) := by
  have ht := hf.contMDiff_tangentMap (m := ∞) (by simp)
  have hcomp := ht.comp V.contMDiff
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp hcomp
variable {iota : Type v} [Fintype iota]
abbrev bZk (iota : Type v) [Fintype iota] :=
  Qa ℝ (iota × iota × iota)
def cSd (F : iota → akQ (n := n) (M := M)) :
    alv (n := n) (M := M) →ₗ[ℝ] C(M, bZk iota) where
  toFun h :=
    { toFun := fun x => WithLp.toLp 2 (fun ijk : iota × iota × iota =>
        mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
          (fun y => h y (F ijk.2.1 y) (F ijk.2.2 y)) x (F ijk.1 x))
      continuous_toFun := (PiLp.continuous_toLp 2 (fun _ : iota × iota × iota => ℝ)).comp
        (continuous_pi (fun ijk : iota × iota × iota =>
          (bPK (cmL h (F ijk.2.1) (F ijk.2.2))
            (F ijk.1)).continuous)) }
  map_add' h k := by
    ext x ijk
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
        ((fun y => h y (F ijk.2.1 y) (F ijk.2.2 y)) +
          (fun y => k y (F ijk.2.1 y) (F ijk.2.2 y))) x (F ijk.1 x) = _
    rw [mfderiv_add
      ((cmL h (F ijk.2.1) (F ijk.2.2)).mdifferentiable (by simp) x)
      ((cmL k (F ijk.2.1) (F ijk.2.2)).mdifferentiable (by simp) x)]
    rfl
  map_smul' c h := by
    ext x ijk
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
        (c • (fun y => h y (F ijk.2.1 y) (F ijk.2.2 y))) x (F ijk.1 x) = _
    rw [(((cmL h (F ijk.2.1) (F ijk.2.2)).mdifferentiable
      (by simp) x).hasMFDerivAt.const_smul c).mfderiv]
    rfl
@[simp] theorem ad2o (F : iota → akQ (n := n) (M := M))
    (h : alv (n := n) (M := M)) (x : M) (i j k : iota) :
    cSd F h x (i, j, k) =
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => h y (F j y) (F k y)) x (F i x) := rfl
variable [CompactSpace M] [Qq M] [Jc M]
  (F : iota → akQ (n := n) (M := M)) (μ : Measure M) [IsFiniteMeasure μ]
def b8y : alv (n := n) (M := M) →ₗ[ℝ] Lp (bZk iota) 2 μ :=
  (ContinuousMap.toLp 2 μ ℝ).toLinearMap.comp (cSd F)
theorem fAK (h : alv (n := n) (M := M)) :
    b8y F μ h =ᵐ[μ] cSd F h :=
  ContinuousMap.coeFn_toLp μ (cSd F h)
abbrev b8A :=
  WithLp 2 (bjm F μ × Lp (bZk iota) 2 μ)
def cqq : alv (n := n) (M := M) →ₗ[ℝ] b8A F μ :=
  (WithLp.linearEquiv 2 ℝ
    (bjm F μ × Lp (bZk iota) 2 μ)).symm.toLinearMap.comp
      ((a9c F μ).prod (b8y F μ))
def bsf : Submodule ℝ (b8A F μ) :=
  (cqq F μ).range.topologicalClosure
instance afF7 : Ql (bsf F μ) :=
  inferInstanceAs (Ql (cqq F μ).range.topologicalClosure)
def bkY : alv (n := n) (M := M) →ₗ[ℝ] bsf F μ :=
  (cqq F μ).codRestrict (bsf F μ) (fun h =>
    (cqq F μ).range.le_topologicalClosure (LinearMap.mem_range_self _ h))
def b8z : bsf F μ →L[ℝ] bjm F μ :=
  (WithLp.fstL 2 ℝ (bjm F μ) (Lp (bZk iota) 2 μ)).comp
    (bsf F μ).subtypeL
@[simp] theorem nzk (h : alv (n := n) (M := M)) :
    b8z F μ (bkY F μ h) = a9c F μ h := rfl
theorem ad2i (x : bsf F μ) : ‖b8z F μ x‖ ≤ ‖x‖ :=
  WithLp.norm_fst_le (bjm F μ) (x : b8A F μ)
theorem ad2p : DenseRange (b8z F μ) := by
  apply (nzh F μ).mono
  rintro _ ⟨h, rfl⟩
  exact ⟨bkY F μ h, rfl⟩
theorem fRE : DenseRange (bkY F μ) := by
  apply Topology.IsInducing.subtypeVal.dense_iff.mpr
  intro x
  have hincl : ((cqq F μ).range : Set (b8A F μ)) ⊆
      Subtype.val '' Set.range (bkY F μ) := by
    rintro _ ⟨h, rfl⟩
    exact ⟨bkY F μ h, ⟨h, rfl⟩, rfl⟩
  exact closure_mono hincl x.property
theorem ad2q (h : alv (n := n) (M := M)) :
    ‖cqq F μ h‖ ^ 2 = ‖bjl F μ h‖ ^ 2 + ‖b8y F μ h‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 (cqq F μ h)
end PoincareMT.aw8
end
end
section
set_option autoImplicit true
open MeasureTheory Set
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ}
local instance : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
theorem kBr
    {f g : l9 n → ℝ} (hf : Qe ℝ ∞ f) (hfc : Qb f)
    (hg : Qe ℝ ∞ g) (hgc : Qb g) (w : l9 n) :
    (∫ z, fderiv ℝ f z w * g z) = -(∫ z, f z * fderiv ℝ g z w) := by
  have hprod : Qe ℝ ∞ (fun z => f z * g z) := hf.mul hg
  have ad3L : Qb (fun z => f z * g z) := by
    change Qb (f * g)
    exact hfc.mul_right
  have hz := ad3y hprod ad3L w
  have hdf : ∀ z, fderiv ℝ (fun y => f y * g y) z w =
      fderiv ℝ f z w * g z + f z * fderiv ℝ g z w := by
    intro z
    change (fderiv ℝ (f * g) z) w = _
    have hmul := (hf.differentiable (by simp) z).hasFDerivAt.mul
      (hg.differentiable (by simp) z).hasFDerivAt
    rw [hmul.fderiv]
    simp [smul_eq_mul]
    ring
  rw [show (fun z => fderiv ℝ (fun y => f y * g y) z w) =
      (fun z => fderiv ℝ f z w * g z + f z * fderiv ℝ g z w) by funext z; exact hdf z] at hz
  have hleft : Integrable (fun z => fderiv ℝ f z w * g z) volume := by
    apply (((hf.fderiv_right (m := ∞) (n := ∞) (by simp)).clm_apply contDiff_const).continuous.mul hg.continuous).integrable_of_hasCompactSupport
    simpa only [Pi.mul_apply] using (hfc.fderiv_apply ℝ w).mul_right (f' := g)
  have hright : Integrable (fun z => f z * fderiv ℝ g z w) volume := by
    apply (hf.continuous.mul ((hg.fderiv_right (m := ∞) (n := ∞) (by simp)).clm_apply contDiff_const).continuous).integrable_of_hasCompactSupport
    simpa only [Pi.mul_apply] using (hgc.fderiv_apply ℝ w).mul_left (f := f)
  rw [integral_add hleft hright] at hz
  linarith [hz]
def akD (i j : Fin n) (v : l9 n → ℝ) : l9 n → ℝ :=
  wW i (wW j v)
def a43 (A : Fin n → Fin n → ℝ) (v : l9 n → ℝ)
    (z : l9 n) : ℝ :=
  ∑ i, ∑ j, A i j * akD i j v z
theorem r9t (v : l9 n → ℝ) (hv : Qe ℝ ∞ v)
    (i j : Fin n) (z : l9 n) :
    wW i (wW j v) z = wW j (wW i v) z := by
  have h := PoincareMT.ah8.d3N (Γ := fun _ => 0)
    (u := v) (p := z) (hv.contDiffAt.of_le (show (2 : ℕ∞ω) ≤ ∞ by norm_cast))
    (fun X Y => by simp) (ajA i) (ajA j)
  change fderiv ℝ (fun y => fderiv ℝ v y (ajA j)) z
      (ajA i) =
    fderiv ℝ (fun y => fderiv ℝ v y (ajA i)) z
      (ajA j)
  simpa [PoincareMT.ah8.aco] using h
theorem fAM
    {v : l9 n → ℝ} (i j : Fin n) (hvc : Qb v) :
    Qb (akD i j v) := by
  exact hvc.fderiv_apply ℝ (ajA j) |>.fderiv_apply ℝ (ajA i)
theorem dwh {v : l9 n → ℝ} (hv : Qe ℝ ∞ v)
    (i j : Fin n) : Qe ℝ ∞ (akD i j v) := by
  have h₁ : Qe ℝ ∞ (fun z => fderiv ℝ v z (ajA j)) :=
    (hv.fderiv_right (m := ∞) (n := ∞) (by simp)).clm_apply contDiff_const
  have h₂ : Qe ℝ ∞ (fun z => fderiv ℝ (fun y => fderiv ℝ v y
      (ajA j)) z (ajA i)) :=
    (h₁.fderiv_right (m := ∞) (n := ∞) (by simp)).clm_apply contDiff_const
  exact h₂
theorem elr
    {v : l9 n → ℝ} (i : Fin n) (hvc : Qb v) :
    Qb (wW i v) :=
  hvc.fderiv_apply ℝ (ajA i)
theorem aVa {v : l9 n → ℝ} (hv : Qe ℝ ∞ v)
    (i : Fin n) : Qe ℝ ∞ (wW i v) := by
  exact (hv.fderiv_right (m := ∞) (n := ∞) (by simp)).clm_apply contDiff_const
theorem gik (v : l9 n → ℝ) (hv : Qe ℝ ∞ v)
    (w₁ w₂ : l9 n) (z : l9 n) :
    fderiv ℝ (fun y => fderiv ℝ v y w₂) z w₁ =
      fderiv ℝ (fun y => fderiv ℝ v y w₁) z w₂ := by
  have h := PoincareMT.ah8.d3N (Γ := fun _ => 0)
    (u := v) (p := z) (hv.contDiffAt.of_le (show (2 : ℕ∞ω) ≤ ∞ by norm_cast))
    (fun X Y => by simp) w₁ w₂
  change fderiv ℝ (fun y => fderiv ℝ v y w₂) z w₁ =
      fderiv ℝ (fun y => fderiv ℝ v y w₁) z w₂
  simpa [PoincareMT.ah8.aco] using h
theorem r9p
    {v : l9 n → ℝ} (hv : Qe ℝ ∞ v)
    (hvc : Qb v) (i j k : Fin n) :
    (∫ z, akD i j v z * akD k k v z) =
      ∫ z, akD i k v z * akD j k v z := by
  let f : l9 n → ℝ := akD i j v
  let g : l9 n → ℝ := wW k v
  have hf : Qe ℝ ∞ f := dwh hv i j
  have hg : Qe ℝ ∞ g := aVa hv k
  have hfc : Qb f := fAM i j hvc
  have hgc : Qb g := elr k hvc
  have h₁ := kBr hf hfc hg hgc (ajA k)
  have h₂ := kBr
    (dwh hv i k) (fAM i k hvc)
    hg hgc (ajA j)
  have hcomm : ∀ z, wW k (akD i j v) z =
      wW j (akD i k v) z := by
    intro z
    change fderiv ℝ (fun y => fderiv ℝ (fun x => fderiv ℝ v x
      (ajA j)) y (ajA i)) z (ajA k) =
      fderiv ℝ (fun y => fderiv ℝ (fun x => fderiv ℝ v x
        (ajA k)) y (ajA i)) z (ajA j)
    have hki := gik (wW j v) (aVa hv j)
      (ajA k) (ajA i) z
    change fderiv ℝ (fun y => fderiv ℝ (fun x => fderiv ℝ v x
      (ajA j)) y (ajA i)) z (ajA k) =
      fderiv ℝ (fun y => fderiv ℝ (fun x => fderiv ℝ v x
        (ajA j)) y (ajA k)) z (ajA i) at hki
    have hkj : (fun y => fderiv ℝ (fun x => fderiv ℝ v x
        (ajA j)) y (ajA k)) =
        (fun y => fderiv ℝ (fun x => fderiv ℝ v x
          (ajA k)) y (ajA j)) := by
      funext y
      exact gik v hv
        (ajA k) (ajA j) y
    have hij := gik (wW k v) (aVa hv k)
      (ajA i) (ajA j) z
    rw [hkj] at hki
    exact hki.trans hij
  have h₁' : (∫ z, wW k (akD i j v) z * wW k v z) =
      -(∫ z, akD i j v z * akD k k v z) := by
    exact h₁
  have h₂' : (∫ z, wW j (akD i k v) z * wW k v z) =
      -(∫ z, akD i k v z * akD j k v z) := by
    exact h₂
  rw [show (fun z => wW k (akD i j v) z * wW k v z) =
      (fun z => wW j (akD i k v) z * wW k v z) by
        funext z; rw [hcomm z]] at h₁'
  linarith [h₁', h₂']
theorem kBs
    {v : l9 n → ℝ} (hvc : Qb v) :
    Qb (ait v) :=
  hvc.fderiv_apply ℝ (0, 1)
theorem dwj {v : l9 n → ℝ} (hv : Qe ℝ ∞ v) :
    Qe ℝ ∞ (ait v) := by
  exact (hv.fderiv_right (m := ∞) (n := ∞) (by simp)).clm_apply contDiff_const
theorem nz3
    {A : Fin n → Fin n → ℝ} {v : l9 n → ℝ}
    (hvc : Qb v) :
    Qb (a43 A v) := by
  classical
  have hterm (i : Fin n) (j : Fin n) :
      Qb (fun z => A i j * akD i j v z) :=
    (fAM i j hvc).mul_left
  have hinner (i : Fin n) :
      Qb (fun z => ∑ j, A i j * akD i j v z) := by
    have hsum : ∀ s : Finset (Fin n),
        Qb (fun z => s.sum (fun j => A i j * akD i j v z)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact HasCompactSupport.zero
      | @insert j s hjs ih =>
        simp only [Finset.sum_insert hjs]
        exact (hterm i j).add ih
    simpa using hsum Finset.univ
  have hsum : ∀ s : Finset (Fin n),
      Qb (fun z => s.sum (fun i => ∑ j, A i j * akD i j v z)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact HasCompactSupport.zero
    | @insert i s his ih =>
      simp only [Finset.sum_insert his]
      exact (hinner i).add ih
  change Qb (fun z => ∑ i, ∑ j, A i j * akD i j v z)
  exact hsum Finset.univ
theorem g3u
    {A : Fin n → Fin n → ℝ} {v : l9 n → ℝ}
    (hv : Qe ℝ ∞ v) :
    Qe ℝ ∞ (a43 A v) := by
  have hterm (i : Fin n) (j : Fin n) :
      Qe ℝ ∞ (fun z => A i j * akD i j v z) := by
    exact contDiff_const.mul (dwh hv i j)
  have hinner (i : Fin n) :
      Qe ℝ ∞ (fun z => ∑ j, A i j * akD i j v z) :=
    ContDiff.sum (fun j _ => hterm i j)
  change Qe ℝ ∞ (fun z => ∑ i, ∑ j, A i j * akD i j v z)
  exact ContDiff.sum (fun i _ => hinner i)
theorem nAb
    {v : l9 n → ℝ} (hv : Qe ℝ ∞ v)
    (hvc : Qb v) :
    Integrable (fun z => (ait v z) ^ 2) volume := by
  have hcont := (dwj hv).continuous.mul (dwj hv).continuous
  have hsupp : Qb (ait v * ait v) :=
    (kBs hvc).mul_left
  have hI := hcont.integrable_of_hasCompactSupport (μ := volume) hsupp
  convert hI using 1
  ext z
  simp only [pow_two, Pi.mul_apply]
theorem nz5
    {A : Fin n → Fin n → ℝ} {v : l9 n → ℝ}
    (hv : Qe ℝ ∞ v) (hvc : Qb v) :
    Integrable (fun z => (a43 A v z) ^ 2) volume := by
  have hcont := (g3u (A := A) hv).continuous.mul
    (g3u (A := A) hv).continuous
  have hsupp : Qb (a43 A v * a43 A v) :=
    (nz3 hvc).mul_left
  have hI := hcont.integrable_of_hasCompactSupport (μ := volume) hsupp
  convert hI using 1
  ext z
  simp only [pow_two, Pi.mul_apply]
theorem ad3G
    {A : Fin n → Fin n → ℝ} {v : l9 n → ℝ}
    (hv : Qe ℝ ∞ v) (hvc : Qb v) :
    Integrable (fun z => ait v z * a43 A v z) volume := by
  have hcont := (dwj hv).continuous.mul
    (g3u (A := A) hv).continuous
  have hsupp : Qb ((ait v) * (a43 A v)) := by
    exact (kBs hvc).mul_right
  exact hcont.integrable_of_hasCompactSupport (μ := volume) hsupp
theorem ad3j
    {v : l9 n → ℝ} (hv : Qe ℝ ∞ v)
    (hvc : Qb v) (i j : Fin n) :
    Integrable (fun z => ait v z * akD i j v z) volume := by
  apply ((hv.fderiv_right (m := ∞) (n := ∞) (by simp)).clm_apply contDiff_const).continuous.mul
    (dwh hv i j).continuous |>.integrable_of_hasCompactSupport
  have hsc : Qb (akD i j v) :=
    fAM i j hvc
  exact hsc.mul_left
theorem i9K
    {v : l9 n → ℝ} (hv : Qe ℝ ∞ v)
    (hvc : Qb v) (i j : Fin n) :
    Integrable (fun z => (akD i j v z) ^ 2) volume := by
  have hcont := (dwh hv i j).continuous.mul
    (dwh hv i j).continuous
  have hsupp : Qb (akD i j v * akD i j v) :=
    (fAM i j hvc).mul_left
  have hI := hcont.integrable_of_hasCompactSupport (μ := volume) hsupp
  convert hI using 1
  ext z
  simp only [pow_two, Pi.mul_apply]
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
theorem r9P
    {n : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {C : Coefficients n} (hC : C.bv3 U)
    {u : l9 n → ℝ} (hu : LocallyIntegrableOn u U volume)
    {g : Fin n → l9 n → ℝ}
    (hg : ∀ i, LocallyIntegrableOn (g i) U volume)
    (aaj : ∀ i (ψ : l9 n → ℝ), Qe ℝ ∞ ψ →
      Qb ψ → tsupport ψ ⊆ U →
      (∫ y in U, ψ y * g i y) = -(∫ y in U, wW i ψ y * u y))
    {φ : l9 n → ℝ} (hφ : Qe ℝ ∞ φ)
    (hφc : Qb φ) (hφU : tsupport φ ⊆ U) :
    (∫ y in U, -u y * ait φ y +
      (∑ i, ∑ j, g j y * wW i (fun x => C.principal i j x * φ x) y) +
      (∑ i, g i y * (C.drift i y * φ y)) + u y * (C.zeroth y * φ y)) =
      ∫ y, u y * C.adjoint φ y := by
  have smooth {f : l9 n → ℝ} (hf : Qg ℝ ∞ f U)
      (hs : tsupport f ⊆ U) : Qe ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport f
    · exact (hf y (hs hy)).contDiffAt (hU.mem_nhds (hs hy))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hy)
  have kBz {f : l9 n → ℝ} (hf : Qe ℝ ∞ f)
      (v : l9 n) : Qe ℝ ∞ (fun y => fderiv ℝ f y v) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have cNx {v ψ : l9 n → ℝ} (hv : LocallyIntegrableOn v U volume)
      (hψ : Qe ℝ ∞ ψ) (hψc : Qb ψ) (hψU : tsupport ψ ⊆ U) :
      Integrable (fun y => v y * ψ y) := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right v ψ).trans (subset_tsupport ψ))).mp
    exact (hv.integrableOn_compact_subset hψU hψc).mul_continuousOn
      hψ.continuous.continuousOn hψc
  have restrict {v ψ : l9 n → ℝ} (hψU : tsupport ψ ⊆ U) :
      (∫ y in U, v y * ψ y) = ∫ y, v y * ψ y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hψU h)), mul_zero]
  have weak (i : Fin n) {ψ : l9 n → ℝ} (hψ : Qe ℝ ∞ ψ)
      (hψc : Qb ψ) (hψU : tsupport ψ ⊆ U) :
      (∫ y, g i y * ψ y) = -(∫ y, u y * wW i ψ y) := by
    have hh := aaj i ψ hψ hψc hψU
    simp only [mul_comm] at hh
    rw [restrict hψU, restrict (ψ := wW i ψ)
      ((tsupport_fderiv_apply_subset ℝ (ajA i)).trans hψU)] at hh
    exact hh
  let A := fun i j y => C.principal i j y * φ y
  let B := fun i y => C.drift i y * φ y
  let Z := fun y => C.zeroth y * φ y
  have hAU (i j) : tsupport (A i j) ⊆ U := tsupport_mul_subset_right.trans hφU
  have hBU (i) : tsupport (B i) ⊆ U := tsupport_mul_subset_right.trans hφU
  have hZU : tsupport Z ⊆ U := tsupport_mul_subset_right.trans hφU
  have hA (i j) : Qe ℝ ∞ (A i j) :=
    smooth ((hC.1 i j).mul hφ.contDiffOn) (hAU i j)
  have hB (i) : Qe ℝ ∞ (B i) :=
    smooth ((hC.2.1 i).mul hφ.contDiffOn) (hBU i)
  have hZ : Qe ℝ ∞ Z := smooth (hC.2.2.mul hφ.contDiffOn) hZU
  have hAc (i j) : Qb (A i j) := hφc.mul_left
  have hBc (i) : Qb (B i) := hφc.mul_left
  have hZc : Qb Z := hφc.mul_left
  have hAD (i j) : Qe ℝ ∞ (wW i (A i j)) :=
    kBz (hA i j) _
  have nAt (i j) : Qb (wW i (A i j)) :=
    (hAc i j).fderiv_apply ℝ _
  have kBA (i j) : tsupport (wW i (A i j)) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ _).trans (hAU i j)
  have hT : Integrable (fun y => u y * ait φ y) :=
    cNx hu (kBz hφ (0, 1)) (hφc.fderiv_apply ℝ (0, 1))
    ((tsupport_fderiv_apply_subset ℝ (0, 1)).trans hφU)
  have hLa (i j) : Integrable (fun y =>
      u y * wW j (wW i (A i j)) y) :=
    cNx hu (kBz (hAD i j) (ajA j))
    ((nAt i j).fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans (kBA i j))
  have hLb (i) : Integrable (fun y => u y * wW i (B i) y) :=
    cNx hu (kBz (hB i) (ajA i))
    ((hBc i).fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans (hBU i))
  have hRa (i j) := cNx (hg j) (hAD i j) (nAt i j) (kBA i j)
  have hRb (i) := cNx (hg i) (hB i) (hBc i) (hBU i)
  have hzero := cNx hu hZ hZc hZU
  have cjS {ι : Type} [Fintype ι] (f : ι → l9 n → ℝ)
      (hf : ∀ i, Integrable (f i)) : Integrable (fun y => ∑ i, f i y) :=
    integrable_finsetSum _ (fun i _ => hf i)
  have gih := cjS (ι := Fin n) _ (fun i => cjS (ι := Fin n) _ (hLa i))
  have i9G := cjS (ι := Fin n) _ hLb
  have gii := cjS (ι := Fin n) _ (fun i => cjS (ι := Fin n) _ (hRa i))
  have i9H := cjS (ι := Fin n) _ hRb
  have ha (i j) := weak j (hAD i j) (nAt i j) (kBA i j)
  have hb (i) := weak i (hB i) (hBc i) (hBU i)
  have heq : (∫ y, -u y * ait φ y +
      (∑ i, ∑ j, g j y * wW i (A i j) y) +
      (∑ i, g i y * B i y) + u y * Z y) = ∫ y, u y * C.adjoint φ y := by
    calc
      _ = -(∫ y, u y * ait φ y) +
          (∑ i, ∑ j, ∫ y, g j y * wW i (A i j) y) +
          (∑ i, ∫ y, g i y * B i y) + ∫ y, u y * Z y := by
        simp only [neg_mul]
        have h1 := integral_add ((hT.neg.add gii).add i9H) hzero
        have h2 := integral_add (hT.neg.add gii) i9H
        have h3 := integral_add hT.neg gii
        simp only [Pi.add_apply, Pi.neg_apply] at h1 h2 h3
        rw [h1, h2, h3, integral_neg,
          integral_finsetSum _ (fun i _ => cjS _ (hRa i)),
          integral_finsetSum _ (fun i _ => hRb i)]
        simp_rw [integral_finsetSum _ (fun j _ => hRa _ j)]
      _ = -(∫ y, u y * ait φ y) -
          (∑ i, ∑ j, ∫ y, u y * wW j (wW i (A i j)) y) -
          (∑ i, ∫ y, u y * wW i (B i) y) + ∫ y, u y * Z y := by
        simp only [ha, hb, Finset.sum_neg_distrib, sub_eq_add_neg]
      _ = ∫ y, -(u y * ait φ y) -
          (∑ i, ∑ j, u y * wW j (wW i (A i j)) y) -
          (∑ i, u y * wW i (B i) y) + u y * Z y := by
        have h1 := integral_add ((hT.neg.sub gih).sub i9G) hzero
        have h2 := integral_sub (hT.neg.sub gih) i9G
        have h3 := integral_sub hT.neg gih
        simp only [Pi.sub_apply, Pi.neg_apply] at h1 h2 h3
        rw [h1, h2, h3, integral_neg,
          integral_finsetSum _ (fun i _ => cjS _ (hLa i)),
          integral_finsetSum _ (fun i _ => hLb i)]
        simp_rw [integral_finsetSum _ (fun j _ => hLa _ j)]
      _ = _ := by
        congr 1
        funext y
        simp only [Coefficients.adjoint, A, B, Z, mul_add, mul_sub, mul_neg,
          Finset.mul_sum]
  have arT : (∫ y in U, -u y * ait φ y +
      (∑ i, ∑ j, g j y * wW i (A i j) y) +
      (∑ i, g i y * B i y) + u y * Z y) = ∫ y, -u y * ait φ y +
      (∑ i, ∑ j, g j y * wW i (A i j) y) +
      (∑ i, g i y * B i y) + u y * Z y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hz {ψ : l9 n → ℝ} (hψU : tsupport ψ ⊆ U) : ψ y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy (hψU h))
    have ht : ait φ y = 0 :=
      hz ((tsupport_fderiv_apply_subset ℝ (0, 1)).trans hφU)
    simp only [ht, hz (kBA _ _), hz (hBU _), hz hZU, mul_zero,
      Finset.sum_const_zero, add_zero]
  exact arT.trans heq
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open MeasureTheory Set
open scoped ContDiff Topology NNReal Convolution
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ} {U V : Set (l9 n)}
local instance : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
def asz (η u : l9 n → ℝ) (z : l9 n) : ℝ :=
  ∫ y, η (z - y) * u y
theorem gij (η u : l9 n → ℝ) :
    asz η u = η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := by
  funext z
  rw [convolution_lsmul_swap]
  rfl
def a44 (η : l9 n → ℝ) (z : l9 n) : l9 n → ℝ :=
  fun y => η (z - y)
@[simp] theorem afGc (η u : l9 n → ℝ)
    (z : l9 n) :
    asz η u z = ∫ y, η (z - y) * u y := rfl
theorem cg6.restrict (hV : IsOpen V) (hVU : V ⊆ U)
    {C : Coefficients n} {u : l9 n → ℝ}
    (hu : cg6 C u U) : cg6 C u V := by
  refine ⟨?_, ?_⟩
  · exact hu.1.mono_set hVU
  · intro φ hφ hφc hφV
    exact hu.2 φ hφ hφc (hφV.trans hVU)
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Poincare.Analysis.Sobolev.Weak
private theorem sfF
    {X : Type*} [Qq X] {μ : Measure X}
    {a b : ℕ → X → ℝ} {u : X → ℝ} {ε : ℕ → ℝ≥0∞}
    (ha : ∀ n, MemLp (a n) 2 μ) (hb : ∀ n, MemLp (b n) 2 μ)
    (hu : MemLp u 2 μ)
    (zL : ∀ n, eLpNorm (fun x => a n x - b n x) 2 μ ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0))
    (hlim : Tendsto (fun n => eLpNorm (fun x => b n x - u x) 2 μ)
      atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => a n x - u x) 2 μ) atTop (𝓝 0) := by
  have hbound (n : ℕ) : eLpNorm (fun x => a n x - u x) 2 μ ≤
      ε n + eLpNorm (fun x => b n x - u x) 2 μ := by
    calc
      _ = eLpNorm (fun x => (a n x - b n x) + (b n x - u x)) 2 μ := by
        congr 1
        funext x
        ring
      _ ≤ eLpNorm (fun x => a n x - b n x) 2 μ +
          eLpNorm (fun x => b n x - u x) 2 μ :=
        eLpNorm_add_le ((ha n).sub (hb n)).aestronglyMeasurable
          ((hb n).sub hu).aestronglyMeasurable (by norm_num)
      _ ≤ _ := add_le_add (zL n) le_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hε.add hlim) (fun _ => bot_le) hbound
theorem aLR.ozS
    {d : ℕ} {O : Set (Qa ℝ (Fin d))} (hO : IsOpen O)
    {kC7 : ℕ → Qa ℝ (Fin d) → ℝ}
    {u : Qa ℝ (Fin d) → ℝ}
    (hseq : ∀ n, aLR 2 (kC7 n) O)
    (cNE : ∀ n, aLN 2 (kC7 n) O)
    (w : aLN 2 u O)
    (hv : Tendsto
      (fun n => eLpNorm (fun x => kC7 n x - u x) 2 (volume.restrict O))
      atTop (𝓝 0))
    (hg : ∀ i, Tendsto
      (fun n => eLpNorm (fun x => (cNE n).ak8 x i - w.ak8 x i)
        2 (volume.restrict O)) atTop (𝓝 0)) :
    aLR 2 u O := by
  classical
  let ε : ℕ → ℝ≥0∞ := fun n => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hεpos (n : ℕ) : 0 < ε n := by
    simp [ε]
  have bEN : Tendsto ε atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have happ (n : ℕ) : ∃ φ : Qa ℝ (Fin d) → ℝ,
      Qe ℝ (⊤ : ℕ∞) φ ∧ Qb φ ∧ tsupport φ ⊆ O ∧
      eLpNorm (fun x => φ x - kC7 n x) 2 (volume.restrict O) ≤ ε n ∧
      ∀ i, eLpNorm
        (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) - (cNE n).ak8 x i)
        2 (volume.restrict O) ≤ ε n := by
    rcases hseq n with ⟨_, wn, φ, hφ, hc, hs, hvn, hgn⟩
    have hgn' (i : Fin d) : Tendsto
        (fun j => eLpNorm
          (fun x => fderiv ℝ (φ j) x (EuclideanSpace.single i 1) -
            (cNE n).ak8 x i) 2 (volume.restrict O)) atTop (𝓝 0) := by
      have heq := aaK.ae_eq hO (wn.aWg i)
        ((cNE n).aWg i)
        ((wn.aJC i).locallyIntegrable (by norm_num))
        (((cNE n).aJC i).locallyIntegrable (by norm_num))
      apply (hgn i).congr'
      exact Eventually.of_forall fun j => eLpNorm_congr_ae
        (heq.mono fun x hx => congrArg
          (fun a : ℝ => fderiv ℝ (φ j) x (EuclideanSpace.single i 1) - a) hx)
    have hall : ∀ᶠ j in atTop, ∀ i : Fin d,
        eLpNorm
          (fun x => fderiv ℝ (φ j) x (EuclideanSpace.single i 1) -
            (cNE n).ak8 x i) 2 (volume.restrict O) ≤ ε n :=
      eventually_all.mpr fun i => (ENNReal.tendsto_nhds_zero.mp (hgn' i)) _ (hεpos n)
    obtain ⟨j, hvj, hgj⟩ :=
      ((ENNReal.tendsto_nhds_zero.mp hvn _ (hεpos n)).and hall).exists
    exact ⟨φ j, hφ j, hc j, hs j, hvj, hgj⟩
  choose φ hφ hc hs cbM aewI using happ
  have eXq (n : ℕ) : MemLp (φ n) 2 (volume.restrict O) :=
    ((hφ n).continuous.memLp_of_hasCompactSupport (hc n)).restrict O
  refine ⟨w.aDZ, w, φ, hφ, hc, hs, ?_, ?_⟩
  · exact sfF eXq (fun n => (cNE n).memLp)
      w.memLp cbM bEN hv
  · intro i
    have hdmem (n : ℕ) : MemLp
        (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1))
        2 (volume.restrict O) := by
      have a6j : Qi
          (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)) :=
        ((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const
      exact (a6j.memLp_of_hasCompactSupport
        ((hc n).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ)))).restrict O
    exact sfF hdmem
      (fun n => (cNE n).aJC i) (w.aJC i)
      (fun n => aewI n i) bEN (hg i)
end Poincare.Analysis.Sobolev.Weak
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BoundedContinuousFunction
namespace Poincare.Analysis.Sobolev
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private lemma aetR
    {K : Set E} {C : ℝ}
    {f : ℕ → E → ℝ}
    (hf_bdd : ∀ n, ∀ x, |f n x| ≤ C)
    (n : ℕ) (x : K) :
    f n (x : E) ∈ Set.Icc (-C) C := by
  have hbd := hf_bdd n (x : E)
  rcases abs_le.mp hbd with ⟨hL, hR⟩
  exact ⟨hL, hR⟩
omit [NeZero d] in
theorem aetS
    {K : Set E} (hK_compact : Qn K)
    {f : ℕ → E → ℝ}
    (hf_cont : ∀ n, Qi (f n))
    {C : ℝ} (hC_pos : 0 < C) (hf_bdd : ∀ n, ∀ x, |f n x| ≤ C)
    {L : ℝ} (jby : 0 ≤ L)
    (hf_lip : ∀ n, Qs ⟨L, jby⟩ (f n)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (g33 : E → ℝ),
        Qi g33 ∧
        Qy (fun k => f (φ k)) g33 Filter.atTop K := by
  classical
  have _hC_le : (0 : ℝ) ≤ C := hC_pos.le
  by_cases seZ : K = ∅
  · subst seZ
    refine ⟨id, strictMono_id, fun _ => 0, continuous_const, ?_⟩
    exact tendstoUniformlyOn_empty
  · have hK_nonempty : K.Nonempty := Set.nonempty_iff_ne_empty.mpr seZ
    have afIB : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
    have afIC : Nonempty K := hK_nonempty.to_subtype
    let elX : ℕ → (K →ᵇ ℝ) :=
      fun n => BoundedContinuousFunction.mkOfCompact
        ⟨fun x : K => f n (x : E), (hf_cont n).comp continuous_subtype_val⟩
    have aetT : ∀ (g : K →ᵇ ℝ) (x : K),
        g ∈ Set.range elX → g x ∈ Set.Icc (-C) C := by
      rintro g x ⟨n, rfl⟩
      simpa [elX] using aetR hf_bdd n x
    have aetU : Qn (Set.Icc (-C) C : Set ℝ) := isCompact_Icc
    have aetV : ∀ n, Qs (NNReal.mk L jby) ((f n) ∘ ((↑) : K → E)) := by
      intro n
      have aetW : Qs 1 ((↑) : K → E) := LipschitzWith.subtype_val K
      have hcomp : Qs (NNReal.mk L jby * 1)
          ((f n) ∘ ((↑) : K → E)) :=
        (hf_lip n).comp aetW
      rw [mul_one] at hcomp
      exact hcomp
    have aetX : Equicontinuous ((↑) : (Set.range elX) → K → ℝ) := by
      refine Metric.equicontinuous_of_continuity_modulus
        (fun s => L * s) ?_ _ ?_
      · have : Tendsto (fun s : ℝ => L * s) (𝓝 0) (𝓝 (L * 0)) :=
          tendsto_const_nhds.mul tendsto_id
        simpa using this
      · rintro x y ⟨g, hg⟩
        rcases hg with ⟨n, rfl⟩
        have aetY := aetV n
        have : dist (f n (x : E)) (f n (y : E)) ≤ L * dist (x : E) (y : E) := by
          have := aetY.dist_le_mul x y
          exact this
        simpa [elX, BoundedContinuousFunction.mkOfCompact_apply,
          Subtype.dist_eq] using this
    have aetZ :
        Qn (closure (Set.range elX : Set (K →ᵇ ℝ))) :=
      BoundedContinuousFunction.arzela_ascoli (Set.Icc (-C) C) aetU
        (Set.range elX) (fun g x hg => aetT g x hg) aetX
    have nEZ : ∀ n, elX n ∈ closure (Set.range elX) := fun n =>
      subset_closure (Set.mem_range_self n)
    rcases aetZ.tendsto_subseq nEZ with
      ⟨nFs, _, φ, aet0, h_tendsto⟩
    set g : K → ℝ := nFs.toFun with hg_def
    have hg_cont : Qi g := nFs.continuous
    have kCZ :
        TendstoUniformly (fun k => fun x : K => f (φ k) x) g atTop := by
      have hTU :
          TendstoUniformly (fun k => fun x : K => (elX (φ k)) x)
            (fun x : K => nFs x) atTop :=
        BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h_tendsto
      have hcoe : (fun k => fun x : K => (elX (φ k)) x) =
          (fun k => fun x : K => f (φ k) (x : E)) := by
        funext k x
        simp [elX]
      rw [hcoe] at hTU
      exact hTU
    have aet1 : Qs (NNReal.mk L jby) g := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have aet2 : Tendsto (fun k => f (φ k) (x : E)) atTop (𝓝 (g x)) :=
        kCZ.tendsto_at x
      have aet3 : Tendsto (fun k => f (φ k) (y : E)) atTop (𝓝 (g y)) :=
        kCZ.tendsto_at y
      have aet4 :
          Tendsto (fun k => dist (f (φ k) (x : E)) (f (φ k) (y : E))) atTop
            (𝓝 (dist (g x) (g y))) :=
        aet2.dist aet3
      have di4 : ∀ k,
          dist (f (φ k) (x : E)) (f (φ k) (y : E)) ≤ L * dist (x : E) (y : E) := by
        intro k
        have hL_n := hf_lip (φ k)
        have := hL_n.dist_le_mul (x : E) (y : E)
        exact this
      have h_le : dist (g x) (g y) ≤ L * dist (x : E) (y : E) :=
        le_of_tendsto_of_tendsto' aet4 tendsto_const_nhds (fun k => di4 k)
      have aet6 : dist (x : E) (y : E) = dist x y := rfl
      change dist (g x) (g y) ≤ L * dist x y
      rw [← aet6]
      exact h_le
    set eGn : E → ℝ := fun x => if hxK : x ∈ K then g ⟨x, hxK⟩ else 0
      with afID
    have aet7 : Qx (NNReal.mk L jby) eGn K := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      have h_dist :=
        aet1.dist_le_mul (⟨x, hx⟩ : K) (⟨y, hy⟩ : K)
      have aet8 : eGn x = g ⟨x, hx⟩ := by simp [eGn, hx]
      have aet9 : eGn y = g ⟨y, hy⟩ := by simp [eGn, hy]
      have aeua : dist (⟨x, hx⟩ : K) (⟨y, hy⟩ : K) = dist x y := rfl
      have h_real : dist (eGn x) (eGn y) ≤ L * dist x y := by
        rw [aet8, aet9, ← aeua]
        exact h_dist
      exact h_real
    rcases aet7.extend_real with ⟨g33, aeub, aeuc⟩
    refine ⟨φ, aet0, g33, aeub.continuous, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [Metric.tendstoUniformly_iff] at kCZ
    have h_ev := kCZ ε hε
    filter_upwards [h_ev] with k hk x hx
    have aeud : g33 x = g ⟨x, hx⟩ := by
      have h1 : eGn x = g ⟨x, hx⟩ := by simp [eGn, hx]
      have h2 : g33 x = eGn x := by
        symm
        exact aeuc hx
      rw [h2, h1]
    rw [aeud]
    have aeue := hk ⟨x, hx⟩
    simpa using aeue
end Poincare.Analysis.Sobolev
end
end
section
noncomputable section
open Filter Topology
namespace Poincare.Alexandrov
def bsn (X : Type*) [Qz X] : Prop :=
  ∀ q : Fin 4 → X, Function.Injective q →
    aLG (dist (q 0) (q 1)) (dist (q 0) (q 2)) (dist (q 1) (q 2)) +
      aLG (dist (q 0) (q 1)) (dist (q 0) (q 3)) (dist (q 1) (q 3)) +
      aLG (dist (q 0) (q 2)) (dist (q 0) (q 3)) (dist (q 2) (q 3)) ≤
      2 * Real.pi
theorem bsn.kH0 {X Y : Type*} [Qz X] [Qz Y]
    (hY : bsn Y) {f : X → Y} (hf : Isometry f) :
    bsn X := by
  intro q hq
  simpa only [Function.comp_apply, hf.dist_eq] using hY (f ∘ q) (hf.injective.comp hq)
theorem szQ
    {X : ℕ → Type*} [∀ j, Qz (X j)]
    {Y : Type*} [Qz Y] {q : Fin 4 → Y} {f : ∀ j, Fin 4 → X j}
    (hX : ∀ j, bsn (X j)) (hq : Function.Injective q)
    (hf : ∀ a b, Tendsto (fun j => dist (f j a) (f j b)) atTop (𝓝 (dist (q a) (q b)))) :
    aLG (dist (q 0) (q 1)) (dist (q 0) (q 2)) (dist (q 1) (q 2)) +
      aLG (dist (q 0) (q 1)) (dist (q 0) (q 3)) (dist (q 1) (q 3)) +
      aLG (dist (q 0) (q 2)) (dist (q 0) (q 3)) (dist (q 2) (q 3)) ≤
      2 * Real.pi := by
  have h01 : 0 < dist (q 0) (q 1) := dist_pos.mpr (hq.ne (by decide))
  have h02 : 0 < dist (q 0) (q 2) := dist_pos.mpr (hq.ne (by decide))
  have h03 : 0 < dist (q 0) (q 3) := dist_pos.mpr (hq.ne (by decide))
  apply le_of_tendsto (((g7i (hf 0 1) (hf 0 2) (hf 1 2) h01 h02).add
    (g7i (hf 0 1) (hf 0 3) (hf 1 3) h01 h03)).add
    (g7i (hf 0 2) (hf 0 3) (hf 2 3) h02 h03))
  filter_upwards [szR hq hf] with j hj
  exact hX j (f j) hj
end Poincare.Alexandrov
end
end
section
noncomputable section
open Set Filter Topology
open Poincare.GromovHausdorff
namespace Poincare.Alexandrov
theorem sAc
    {X : ℕ → aIy} {Y : aIy}
    {α : ℝ} {N : ℕ}
    (hX : ∀ j, bdk (X j).carrier α N)
    (h : cOf X Y) : bdk Y.carrier α N := by
  obtain ⟨f, hf⟩ := nPf h
  intro k p q hq hangle
  have hnonzero (i : Fin k) : ∀ᶠ j in atTop, f j (q i) ≠ f j p := by
    have hpos : 0 < dist (q i) p := dist_pos.mpr (hq i)
    filter_upwards [(hf (q i) p).eventually_const_lt hpos] with j hj heq
    simp only [heq, dist_self, lt_self_iff_false] at hj
  have eHA (i l : Fin k) : ∀ᶠ j in atTop, i ≠ l →
      α < aLG (dist (f j p) (f j (q i)))
        (dist (f j p) (f j (q l))) (dist (f j (q i)) (f j (q l))) := by
    by_cases hil : i = l
    · exact Eventually.of_forall (fun _ hne => (hne hil).elim)
    · have hpos (a : Fin k) : 0 < dist p (q a) := dist_pos.mpr (hq a).symm
      have ht := g7i (hf p (q i)) (hf p (q l))
        (hf (q i) (q l)) (hpos i) (hpos l)
      filter_upwards [ht.eventually_const_lt (hangle i l hil)] with j hj _
      exact hj
  obtain ⟨j, hj, hsep⟩ := ((Filter.eventually_all.mpr hnonzero).and
    (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (eHA i))).exists
  exact hX j k (f j p) (fun i => f j (q i)) hj hsep
theorem sz8
    {X : ℕ → axe} {Y : axe}
    {α : ℝ} {N : ℕ}
    (hX : ∀ j, bdk (X j).carrier α N)
    (h : aVe X Y) : bdk Y.carrier α N := by
  intro k p q hq hangle
  let r : ℝ := 1 + dist p Y.base + ∑ i : Fin k, dist (q i) Y.base
  have hsum : 0 ≤ ∑ i : Fin k, dist (q i) Y.base :=
    Finset.sum_nonneg (fun _ _ => dist_nonneg)
  have hr : 0 < r := by dsimp [r]; linarith [dist_nonneg (x := p) (y := Y.base)]
  have hpr : p ∈ Metric.ball Y.base r := by
    rw [Metric.mem_ball]
    dsimp [r]
    linarith
  have hqr (i : Fin k) : q i ∈ Metric.ball Y.base r := by
    rw [Metric.mem_ball]
    have hi := Finset.single_le_sum (fun (l : Fin k) _ =>
      show 0 ≤ dist (q l) Y.base from dist_nonneg) (Finset.mem_univ i)
    dsimp [r]
    linarith [dist_nonneg (x := p) (y := Y.base)]
  obtain ⟨δ, _, hpos, hconv⟩ := h r hr
  have ahJ (j : ℕ) :
      bdk (asB (X j) (r + δ j) (hpos j)).carrier α N :=
    (hX j).kH0 (f := Subtype.val) (Isometry.of_dist_eq (fun _ _ => rfl))
  have abE := sAc ahJ hconv
  let p' : (asB Y r hr).carrier := ⟨p, hpr⟩
  let q' : Fin k → (asB Y r hr).carrier := fun i => ⟨q i, hqr i⟩
  have hq' (i : Fin k) : q' i ≠ p' := fun heq => hq i (congrArg Subtype.val heq)
  exact abE k p' q' hq' hangle
end Poincare.Alexandrov
end
end
section
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace Poincare.ODE.Jacobi
variable {F : Type*} [Qd F] [Qp ℝ F]
theorem aWV.sAG
    {R : ℝ → F →L[ℝ] F} {y v : ℝ → F} {C : ℝ}
    (hC : 0 < C) (adR : aWV R 0 1 y v)
    (hR : Qc R (Icc 0 1))
    (hRs : ∀ t, ∀ u w : F, inner ℝ (R t u) w = inner ℝ u (R t w))
    (hRn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : F,
      -(C ^ 2) * inner ℝ u u ≤ inner ℝ (R t u) u)
    (hy0 : y 0 = 0)
    (hindex : 0 ≤ aXM R 0 1
      (y - fun t => (Real.sinh (C * t) / Real.sinh C) • y 1)
      (v - fun t => (C * Real.cosh (C * t) / Real.sinh C) • y 1)
      (y - fun t => (Real.sinh (C * t) / Real.sinh C) • y 1)
      (v - fun t => (C * Real.cosh (C * t) / Real.sinh C) • y 1)) :
    inner ℝ (v 1) (y 1) ≤
      (C * Real.cosh C / Real.sinh C) * inner ℝ (y 1) (y 1) := by
  let z : ℝ → F := fun t => (Real.sinh (C * t) / Real.sinh C) • y 1
  let w : ℝ → F := fun t => (C * Real.cosh (C * t) / Real.sinh C) • y 1
  let S : ℝ → F →L[ℝ] F := fun _ => -(C ^ 2) • ContinuousLinearMap.id ℝ F
  have dMj : Real.sinh C ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hC)
  have hz0 : z 0 = 0 := by simp [z]
  have hz1 : z 1 = y 1 := by simp [z, dMj]
  have hzd (t : ℝ) : Qm z (w t) t := by
    convert (((hasDerivAt_id t).const_mul C).sinh.div_const (Real.sinh C)).smul_const
      (y 1) using 1 <;> simp [z, w, mul_comm]
  have hwd (t : ℝ) : Qm w (-(S t) (z t)) t := by
    convert ((((hasDerivAt_id t).const_mul C).cosh.const_mul C).div_const
      (Real.sinh C)).smul_const (y 1) using 1
    · rfl
    · simp only [z, S, neg_apply, smul_apply,
        ContinuousLinearMap.id_apply, neg_smul, neg_neg, smul_smul, id_eq]
      congr 1
      ring
  have hzc : Continuous z := by dsimp [z]; fun_prop
  have hwc : Continuous w := by dsimp [w]; fun_prop
  have oq : aWV S 0 1 z w :=
    ⟨fun t _ => (hzd t).hasDerivWithinAt, fun t _ => (hwd t).hasDerivWithinAt⟩
  have hint (f f' k k' : ℝ → F)
      (hf : Qc f (Icc 0 1)) (hf' : Qc f' (Icc 0 1))
      (hk : Qc k (Icc 0 1)) (hk' : Qc k' (Icc 0 1)) :
      Jb (a0m R f f' k k') volume 0 1 := by
    apply djS <;> rw [uIcc_of_le zero_le_one]
    exacts [hR, hf, hf', hk, hk']
  have hyy := hint y v y v adR.continuousOn_fst adR.continuousOn_snd
    adR.continuousOn_fst adR.continuousOn_snd
  have hyz := hint y v z w adR.continuousOn_fst adR.continuousOn_snd
    hzc.continuousOn hwc.continuousOn
  have hzz := hint z w z w hzc.continuousOn hwc.continuousOn
    hzc.continuousOn hwc.continuousOn
  have hss : Jb (a0m S z w z w) volume 0 1 :=
    djS continuousOn_const hzc.continuousOn hwc.continuousOn
      hzc.continuousOn hwc.continuousOn
  have hself : aXM R 0 1 y v y v = inner ℝ (v 1) (y 1) := by
    rw [adR.d21 zero_le_one hR adR.djT
      adR.continuousOn_snd, hy0, inner_zero_right, sub_zero]
  have mD : aXM R 0 1 y v z w = inner ℝ (v 1) (y 1) := by
    rw [adR.d21 zero_le_one hR
      (fun t _ => (hzd t).hasDerivWithinAt) hwc.continuousOn,
      hz0, hz1, inner_zero_right, sub_zero]
  have sAH : aXM S 0 1 z w z w =
      (C * Real.cosh C / Real.sinh C) * inner ℝ (y 1) (y 1) := by
    rw [oq.d21 zero_le_one continuousOn_const
      oq.djT hwc.continuousOn,
      hz0, hz1, inner_zero_right, sub_zero]
    simp [w, real_inner_smul_left]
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
      (C * Real.cosh C / Real.sinh C) * inner ℝ (y 1) (y 1) := by
    rw [← sAH]
    apply intervalIntegral.integral_mono_on zero_le_one hzz hss
    intro t ht
    have h := hRn t ht (z t)
    simp only [a0m, S, smul_apply,
      ContinuousLinearMap.id_apply, real_inner_smul_left]
    linarith
  change 0 ≤ aXM R 0 1 (y - z) (v - w) (y - z) (v - w) at hindex
  linarith
end Poincare.ODE.Jacobi
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped BigOperators
namespace Poincare.apI
theorem stK
    {A B r₀ q : ℝ} {L : ℕ} (hB : 0 < B) (hr₀ : 0 < r₀)
    (hq : 0 < q) (hq1 : q ≤ 1) (o8 : B * q ^ L < A)
    (F : Finset ℕ) (d : ℝ) :
    (F.filter (fun j => A * (r₀ * q ^ j) ≤ d ∧ d ≤ B * (r₀ * q ^ j))).card ≤ L := by
  classical
  let S := F.filter (fun j => A * (r₀ * q ^ j) ≤ d ∧ d ≤ B * (r₀ * q ^ j))
  change S.card ≤ L
  by_cases hS : S.Nonempty
  · let j₀ := S.min' hS
    have hj₀ : j₀ ∈ S := Finset.min'_mem S hS
    have nW := (Finset.mem_filter.mp hj₀).2.1
    have hrj : 0 < r₀ * q ^ j₀ := mul_pos hr₀ (pow_pos hq _)
    have hsub : S ⊆ Finset.Ico j₀ (j₀ + L) := by
      intro j hj
      refine Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hj, ?_⟩
      by_contra hnot
      have hpow := pow_le_pow_of_le_one hq.le hq1 (le_of_not_gt hnot)
      have jeL := (Finset.mem_filter.mp hj).2.2
      have j4 : B * (r₀ * q ^ j) < A * (r₀ * q ^ j₀) := by
        calc
          _ ≤ B * (r₀ * q ^ (j₀ + L)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hr₀.le) hB.le
          _ = (B * q ^ L) * (r₀ * q ^ j₀) := by rw [pow_add]; ring
          _ < _ := mul_lt_mul_of_pos_right o8 hrj
      exact (not_lt_of_ge nW) (jeL.trans_lt j4)
    exact (Finset.card_le_card hsub).trans_eq (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le L
theorem stL
    {X : Type*} [Qz X] [Qq X] [Jc X]
    {μ : Measure X} (p : X) {W : Set X} {K : X → ℝ}
    (hW : Qv W) (hKi : IntegrableOn K W μ) (hKn : ∀ x, 0 ≤ K x)
    {A B r₀ q : ℝ} {L : ℕ} (hB : 0 < B) (hr₀ : 0 < r₀)
    (hq : 0 < q) (hq1 : q ≤ 1) (o8 : B * q ^ L < A)
    (F : Finset ℕ)
    (hsub : ∀ j ∈ F,
      {x | A * (r₀ * q ^ j) ≤ dist p x ∧ dist p x ≤ B * (r₀ * q ^ j)} ⊆ W) :
    (∑ j ∈ F, ∫ x in {x | A * (r₀ * q ^ j) ≤ dist p x ∧
        dist p x ≤ B * (r₀ * q ^ j)}, K x ∂μ) ≤
      (L : ℝ) * ∫ x in W, K x ∂μ := by
  classical
  let U := fun j : ℕ => {x | A * (r₀ * q ^ j) ≤ dist p x ∧
    dist p x ≤ B * (r₀ * q ^ j)}
  have hUm (j : ℕ) : Qv (U j) :=
    ((isClosed_le continuous_const (continuous_const.dist continuous_id)).inter
      (isClosed_le (continuous_const.dist continuous_id) continuous_const)).measurableSet
  have hUi (j : ℕ) (hj : j ∈ F) : Integrable ((U j).indicator K) μ :=
    (integrable_indicator_iff (hUm j)).mpr (hKi.mono_set (hsub j hj))
  have hWi : Integrable (W.indicator K) μ :=
    (integrable_indicator_iff hW).mpr hKi
  have hpoint (x : X) : (∑ j ∈ F, (U j).indicator K x) ≤
      (L : ℝ) * W.indicator K x := by
    by_cases hx : x ∈ W
    · rw [indicator_of_mem hx]
      have he : (∑ j ∈ F, (U j).indicator K x) =
          ((F.filter (fun j => x ∈ U j)).card : ℝ) * K x := by
        simp only [Set.indicator, ← Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul]
        congr 1
        congr 1
        congr 1
        ext j
        simp only [Finset.mem_filter]
      rw [he]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (stK hB hr₀ hq hq1 o8 F
          (dist p x))) (hKn x)
    · rw [indicator_of_notMem hx]
      have hz (j : ℕ) (hj : j ∈ F) : (U j).indicator K x = 0 :=
        indicator_of_notMem (fun hxj => hx (hsub j hj hxj)) K
      simp only [Finset.sum_congr rfl hz, Finset.sum_const_zero, mul_zero, le_refl]
  have hi := integral_mono (integrable_finsetSum F hUi) (hWi.const_mul (L : ℝ)) hpoint
  rw [integral_finsetSum F hUi, integral_const_mul, integral_indicator hW] at hi
  change (∑ j ∈ F, ∫ x in U j, K x ∂μ) ≤ _
  calc
    _ = ∑ j ∈ F, ∫ x, (U j).indicator K x ∂μ :=
      Finset.sum_congr rfl (fun j _ => (integral_indicator (hUm j)).symm)
    _ ≤ _ := hi
theorem stH :
    ∃ L : ℕ, 0 < L ∧ 3 * (227 / 228 : ℝ) ^ L < 1 / 2 := by
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 6 by norm_num)
    (show (227 / 228 : ℝ) < 1 by norm_num)
  refine ⟨L, ?_, ?_⟩
  · by_contra h
    have hzero : L = 0 := by omega
    norm_num [hzero] at hL
  · linarith
theorem stN
    {X : Type*} [Qz X] [Qq X] [Jc X]
    {μ : Measure X} {E : Set X} (hE : Qn E) (p : X)
    {W : Set X} {K : X → ℝ} (hW : Qv W)
    (hKi : IntegrableOn K W μ) (hKn : ∀ x, 0 ≤ K x)
    {A B A' B' r₀ q C D : ℝ} {m L : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hB' : 0 < B') (hr₀ : 0 < r₀)
    (hq : 0 < q) (hq1 : q < 1) (o8 : A < B * q)
    (adq : B' * q ^ L < A') (hC : 0 ≤ C) (hD : 0 ≤ D) (hm : 1 ≤ m)
    {h : X → ℝ} (hhn : ∀ x, 0 ≤ h x) (hEi : IntegrableOn h E μ)
    (hsub : E ⊆ {x | 0 < dist p x ∧ dist p x < B * r₀})
    (hi : ∀ j : ℕ, IntegrableOn h
      {x | A * (r₀ * q ^ j) < dist p x ∧ dist p x < B * (r₀ * q ^ j)} μ)
    (yJ : ∀ j : ℕ,
      {x | A' * (r₀ * q ^ j) ≤ dist p x ∧ dist p x ≤ B' * (r₀ * q ^ j)} ⊆ W)
    (hbound : ∀ j : ℕ,
      (∫ x in {x | A * (r₀ * q ^ j) < dist p x ∧ dist p x < B * (r₀ * q ^ j)},
        h x ∂μ) ≤ C * (r₀ * q ^ j) ^ m +
          D * ∫ x in {x | A' * (r₀ * q ^ j) ≤ dist p x ∧
            dist p x ≤ B' * (r₀ * q ^ j)}, K x ∂μ) :
    (∫ x in E, h x ∂μ) ≤ C * r₀ ^ m / (1 - q ^ m) +
      D * (L : ℝ) * ∫ x in W, K x ∂μ := by
  classical
  obtain ⟨F, hcover⟩ := nMX
    hE p hA hB hr₀ hq hq1 o8 hsub
  let U := fun j : ℕ =>
    {x | A * (r₀ * q ^ j) < dist p x ∧ dist p x < B * (r₀ * q ^ j)}
  let V := fun j : ℕ =>
    {x | A' * (r₀ * q ^ j) ≤ dist p x ∧ dist p x ≤ B' * (r₀ * q ^ j)}
  have hUm (j : ℕ) : Qv (U j) :=
    ((isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
      (isOpen_lt (continuous_const.dist continuous_id) continuous_const)).measurableSet
  have kGH := fCG hE.isClosed.measurableSet F U
    (fun j _ => hUm j) hhn hEi (fun j _ => hi j) hcover
  have hpow : |q ^ m| < 1 := by
    rw [abs_of_nonneg (pow_nonneg hq.le _)]
    exact pow_lt_one₀ hq.le hq1 (by omega)
  have hsum := (summable_geometric_of_abs_lt_one hpow).sum_le_tsum F
    (fun j _ => pow_nonneg (pow_nonneg hq.le m) j)
  rw [tsum_geometric_of_abs_lt_one hpow] at hsum
  have ad5 : (∑ j ∈ F, C * (r₀ * q ^ j) ^ m) ≤ C * r₀ ^ m / (1 - q ^ m) := by
    calc
      _ = C * r₀ ^ m * ∑ j ∈ F, (q ^ m) ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_pow, ← pow_mul, Nat.mul_comm j m, pow_mul]
        ring
      _ ≤ C * r₀ ^ m * (1 - q ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hC (pow_nonneg hr₀.le _))
      _ = _ := by rw [div_eq_mul_inv]
  have zL := stL p hW hKi hKn hB' hr₀ hq hq1.le
    adq F (fun j _ => yJ j)
  calc
    _ ≤ ∑ j ∈ F, ∫ x in U j, h x ∂μ := kGH
    _ ≤ ∑ j ∈ F, (C * (r₀ * q ^ j) ^ m + D * ∫ x in V j, K x ∂μ) :=
      Finset.sum_le_sum (fun j _ => hbound j)
    _ = (∑ j ∈ F, C * (r₀ * q ^ j) ^ m) + D * ∑ j ∈ F, ∫ x in V j, K x ∂μ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ C * r₀ ^ m / (1 - q ^ m) + D * ((L : ℝ) * ∫ x in W, K x ∂μ) :=
      add_le_add ad5 (mul_le_mul_of_nonneg_left zL hD)
    _ = _ := by ring
theorem ssZ
    {X : Type*} [Qz X] [Qq X] [Jc X]
    {μ : Measure X} {E : Set X} (hE : Qn E) (p : X)
    {W : Set X} {K : X → ℝ} (hW : Qv W)
    (hKi : IntegrableOn K W μ) (hKn : ∀ x, 0 ≤ K x)
    {A B A' B' r₀ q C D s : ℝ} {m L : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hB' : 0 < B') (hr₀ : 0 < r₀)
    (hq : 0 < q) (hq1 : q < 1) (o8 : A < B * q)
    (adq : B' * q ^ L < A') (hC : 0 ≤ C) (hD : 0 ≤ D) (hm : 1 ≤ m)
    (hs : 0 ≤ s) {h : X → ℝ} (hhn : ∀ x, 0 ≤ h x)
    (hEi : IntegrableOn h E μ)
    (hsub : E ⊆ {x | B * s < dist p x ∧ dist p x < B * r₀})
    (hi : ∀ j : ℕ, IntegrableOn h
      {x | A * (r₀ * q ^ j) < dist p x ∧ dist p x < B * (r₀ * q ^ j)} μ)
    (yJ : ∀ j : ℕ,
      {x | A' * (r₀ * q ^ j) ≤ dist p x ∧ dist p x ≤ B' * (r₀ * q ^ j)} ⊆ W)
    (hbound : ∀ j : ℕ, s ≤ r₀ * q ^ j →
      (∫ x in {x | A * (r₀ * q ^ j) < dist p x ∧ dist p x < B * (r₀ * q ^ j)},
        h x ∂μ) ≤ C * (r₀ * q ^ j) ^ m +
          D * ∫ x in {x | A' * (r₀ * q ^ j) ≤ dist p x ∧
            dist p x ≤ B' * (r₀ * q ^ j)}, K x ∂μ) :
    (∫ x in E, h x ∂μ) ≤ C * r₀ ^ m / (1 - q ^ m) +
      D * (L : ℝ) * ∫ x in W, K x ∂μ := by
  classical
  have hEm : Qv E := hE.isClosed.measurableSet
  have hIi : Integrable (E.indicator h) μ := (integrable_indicator_iff hEm).mpr hEi
  have kGI (x : X) : 0 ≤ E.indicator h x := indicator_nonneg (fun y _ => hhn y) x
  have djC (j : ℕ) :
      (∫ x in {x | A * (r₀ * q ^ j) < dist p x ∧ dist p x < B * (r₀ * q ^ j)},
        E.indicator h x ∂μ) ≤ C * (r₀ * q ^ j) ^ m +
          D * ∫ x in {x | A' * (r₀ * q ^ j) ≤ dist p x ∧
            dist p x ≤ B' * (r₀ * q ^ j)}, K x ∂μ := by
    by_cases hj : s ≤ r₀ * q ^ j
    · apply (integral_mono hIi.integrableOn (hi j) ?_).trans (hbound j hj)
      intro x
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        exact hhn x
    · have hzero : ∀ x ∈ {x | A * (r₀ * q ^ j) < dist p x ∧
          dist p x < B * (r₀ * q ^ j)}, E.indicator h x = 0 := by
        intro x hx
        apply indicator_of_notMem
        intro hxE
        have hlo := (hsub hxE).1
        have hhi := hx.2
        have hmul := mul_lt_mul_of_pos_left (lt_of_not_ge hj) hB
        linarith
      have hUm : Qv {x | A * (r₀ * q ^ j) < dist p x ∧
          dist p x < B * (r₀ * q ^ j)} :=
        ((isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
          (isOpen_lt (continuous_const.dist continuous_id) continuous_const)).measurableSet
      rw [setIntegral_congr_fun hUm hzero, integral_zero]
      exact add_nonneg
        (mul_nonneg hC (pow_nonneg (mul_nonneg hr₀.le (pow_nonneg hq.le _)) _))
        (mul_nonneg hD (integral_nonneg hKn))
  have aq1 := stN hE p hW hKi hKn
    hA hB hB' hr₀ hq hq1 o8 adq hC hD hm kGI hIi.integrableOn
    (fun x hx => ⟨(mul_nonneg hB.le hs).trans_lt (hsub hx).1, (hsub hx).2⟩)
    (fun _ => hIi.integrableOn) yJ djC
  rw [setIntegral_indicator hEm] at aq1
  simpa only [inter_self] using aq1
end Poincare.apI
end
end
section
set_option autoImplicit true
open Set
namespace Poincare.Alexandrov
noncomputable def dxa {X : Type*} [Qz X]
    (θ : ℝ) (K : Set X) : ℕ :=
  sInf (cX4 θ '' K)
theorem jeG
    {X : Type*} [Qz X] {θ : ℝ} {K : Set X} {N : ℕ}
    (hK : K.Nonempty) (azd : bdk X θ N) :
    (∃ p ∈ K, cX4 θ p = dxa θ K) ∧
      (∀ p ∈ K, dxa θ K ≤ cX4 θ p) ∧
      dxa θ K ≤ N := by
  have cka := Nat.sInf_mem (hK.image (cX4 θ))
  obtain ⟨p,hp,heq⟩ := cka
  refine ⟨⟨p,hp,heq⟩, ?_, ?_⟩
  · intro q hq
    exact Nat.sInf_le (Set.mem_image_of_mem _ hq)
  · change sInf (cX4 θ '' K) ≤ N
    rw [← heq]
    exact (gkT azd p).2.1
theorem ss8
    {X Y : Type*} [Qz X] [Qz Y] {θ : ℝ}
    {K : Set X} {L : Set Y} {p : X} {NX NY : ℕ}
    (hp : p ∈ K) (hL : L.Nonempty)
    (nNj : bdk X θ NX)
    (dL4 : bdk Y θ NY)
    (hgrowth : ∀ k : ℕ, bEv θ p k →
      ∀ y ∈ L, bEv θ y (k+1)) :
    dxa θ K < dxa θ L := by
  have hK : K.Nonempty := ⟨p,hp⟩
  have hold := (gkT nNj p).1.mono
    ((jeG hK nNj).2.1 p hp)
  obtain ⟨y,hy,hrank⟩ := (jeG hL dL4).1
  have hs := hgrowth _ hold y hy
  have hb := (gkT dL4 y).2.2 _ |>.mp hs
  omega
end Poincare.Alexandrov
end
section
set_option autoImplicit true
open scoped BigOperators
namespace Poincare.Geometry.avP.Operator
variable {I : Type*} [Fintype I] [DecidableEq I]
noncomputable def fC3 (v : I → ℝ) (a i j : I) : ℝ :=
  (v i * (if j = a then 1 else 0) -
    (if i = a then 1 else 0) * v j) / 2
theorem kHY
    (Rm : I → I → I → I → ℝ) (Ric : I → I → ℝ)
    (fO : ∀ i j k l, Rm i j k l = -Rm j i k l)
    (hlast : ∀ i j k l, Rm i j k l = -Rm i j l k)
    (m5 : ∀ k l, ∑ i, Rm k i l i = Ric k l)
    (v : I → ℝ)
    (yZ : ∀ A : I → I → ℝ, (∀ i j, A i j = -A j i) →
      0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, Rm i j k l * A i j * A k l) :
    0 ≤ ∑ i, ∑ k, Ric i k * v i * v k := by
  classical
  have hA (a : I) :
      ∀ i j, fC3 v a i j = -fC3 v a j i := by
    intro i j
    simp only [fC3]
    split_ifs <;> ring
  have hnonneg (a : I) :
      0 ≤ ∑ i, ∑ j, ∑ k, ∑ l,
        Rm i j k l * fC3 v a i j * fC3 v a k l := by
    exact yZ (fC3 v a) (hA a)
  have htrace := Finset.sum_nonneg (s := Finset.univ)
    (fun a _ => hnonneg a)
  have ate :=
    Poincare.bY.ad8.szy
      Rm Ric fO hlast m5 v
  rw [← ate]
  simpa [fC3] using htrace
theorem szz
    (Rm : I → I → I → I → ℝ) (Ric : I → I → ℝ)
    (fO : ∀ i j k l, Rm i j k l = -Rm j i k l)
    (hlast : ∀ i j k l, Rm i j k l = -Rm i j l k)
    (m5 : ∀ k l, ∑ i, Rm k i l i = Ric k l)
    (v : I → ℝ)
    (yZ : ∀ A : I → I → ℝ, (∀ i j, A i j = -A j i) →
      0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, Rm i j k l * A i j * A k l) :
    0 ≤ ∑ i, ∑ k, Ric i k * v i * v k ∧
      (∑ i, ∑ k, Ric i k * v i * v k) ≤
        (∑ i, Ric i i) * ∑ i, (v i) ^ 2 := by
  have hnonneg := kHY Rm Ric fO hlast m5 v yZ
  have afR : ∀ w : I → ℝ, 0 ≤ ∑ i, ∑ k, Ric i k * w i * w k := by
    intro w
    exact kHY Rm Ric fO hlast m5 w yZ
  exact ⟨hnonneg,
    Poincare.LinearAlgebra.jft Ric afR v⟩
end Poincare.Geometry.avP.Operator
namespace PoincareMT
open scoped Manifold ContDiff Bundle BigOperators
universe u
variable {n : ℕ} {M : Type u} [Qh M]
  [Qr (Qa ℝ (Fin n)) M]
  [Qw (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
namespace aO
def dMi (d : ℕ) (A : Fin d → Fin d → ℝ) : Prop :=
  ∀ i j, A i j = -A j i
noncomputable def bVG (D : aO g)
    (x : M) (A : Fin (Module.finrank ℝ (Je (𝓡 n) x)) →
      Fin (Module.finrank ℝ (Je (𝓡 n) x)) → ℝ) : ℝ :=
  let b := g.orthonormalBasis x
  ∑ i, ∑ j, ∑ k, ∑ l,
    A i j * A k l * D.jW x (b i) (b j) (b k) (b l)
def aaO (D : aO g) (x : M) : Prop :=
  ∀ A, dMi (Module.finrank ℝ (Je (𝓡 n) x)) A →
    0 ≤ D.bVG x A
def bEA (D : aO g)
    (K : ℝ) (x : M) : Prop :=
  ∀ A, dMi (Module.finrank ℝ (Je (𝓡 n) x)) A →
    |D.bVG x A| ≤
      K * ∑ i, ∑ j, (A i j) ^ 2
end aO
end PoincareMT
end
section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric Complex
open scoped Topology ContDiff
namespace PoincareMT.h8h
variable {N : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin N)
private theorem h6b (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  exact Complex.cpow_nat_inv_pow z (by norm_num : (2 : ℕ) ≠ 0)
private theorem k41 {R : ℝ} (hR : 0 < R)
    {x : aW} (hx : x ∈ closedBall 0 (R / 2) ∩ {z | 0 ≤ z 1}) :
    x ∈ closure (ball (0 : aW) R ∩ {z | 0 < z 1}) := by
  apply Metric.mem_closure_iff.mpr
  intro e he
  let t := min (e / 2) (R / 4)
  have ht : 0 < t := lt_min (half_pos he) (by positivity)
  let v := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 1
  have htv : ‖t • v‖ = t := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hv, mul_one]
  refine ⟨x + t • v, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff]
    calc
      ‖x + t • v‖ ≤ ‖x‖ + ‖t • v‖ := norm_add_le _ _
      _ = ‖x‖ + t := by rw [htv]
      _ < R := by
        have hh := mem_closedBall_zero_iff.mp hx.1
        have hh' : t ≤ R / 4 := min_le_right _ _
        linarith
  · change 0 < x 1 + t * v 1
    have hv1 : v 1 = 1 := by simp [v, EuclideanSpace.single]
    rw [hv1, mul_one]
    have a7N : 0 ≤ x 1 := hx.2
    linarith
  · rw [dist_eq_norm, show x - (x + t • v) = -(t • v) by abel, norm_neg, htv]
    exact (min_le_left _ _).trans_lt (half_lt_self he)
private theorem k42 {A : Set aW} (hA : IsPreconnected A)
    {v q : aW → ℂ} (hv : Qc v A) (hq : Qc q A)
    (hne : ∀ z ∈ A, q z ≠ 0) (hsq : ∀ z ∈ A, v z ^ 2 = q z ^ 2) :
    (EqOn v q A) ∨ EqOn v (fun z => -q z) A := by
  have hcont : Qc (fun z => (v z / q z).re) A :=
    continuous_re.comp_continuousOn (hv.div hq hne)
  have ae5 (z : aW) (hz : z ∈ A) :
      v z / q z = 1 ∨ v z / q z = -1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq z hz) with h | h
    · left; rw [h, div_self (hne z hz)]
    · right; rw [h, neg_div, div_self (hne z hz)]
  have hreal (z : aW) (hz : z ∈ A) : (v z / q z).re ≠ 0 := by
    rcases ae5 z hz with h | h <;> simp [h]
  rcases hA.mapsTo_Ioi_or_Iio hcont hreal with h | h
  · left
    intro z hz
    rcases ae5 z hz with he | he
    · exact (div_eq_one_iff_eq (hne z hz)).mp he
    · have hh := h hz
      simp only [mem_Ioi, he, neg_re, one_re] at hh
      linarith
  · right
    intro z hz
    rcases ae5 z hz with he | he
    · have hh := h hz
      simp only [mem_Iio, he, one_re] at hh
      linarith
    · have hh := (div_eq_iff (hne z hz)).mp he
      simpa only [neg_one_mul] using hh
private theorem k43 {R : ℝ} (hR : 0 < R)
    {v d : aW → ℂ}
    (hv : Qc v (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (hd : Qc d (closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}))
    (hsq : ∀ z ∈ ball (0 : aW) R ∩ {z | 0 < z 1}, v z ^ 2 = d z)
    {x : aW} (hx : x ∈ closedBall 0 (R / 2) ∩ {z | 0 ≤ z 1}) :
    ∃ c : ℂ, Tendsto v (𝓝[ball (0 : aW) R ∩ {z | 0 < z 1}] x) (𝓝 c) := by
  let U := ball (0 : aW) R ∩ {z | 0 < z 1}
  let S := closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}
  have hUS : U ⊆ S := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z 1 from hz.2).le⟩
  have hxS : x ∈ S := ⟨closedBall_subset_closedBall (by linarith) hx.1, hx.2⟩
  have hdx : Tendsto d (𝓝[U] x) (𝓝 (d x)) := (hd x hxS).mono_left (nhdsWithin_mono _ hUS)
  by_cases hd0 : d x = 0
  · refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    have hnorm : Tendsto (fun z => Real.sqrt ‖d z‖) (𝓝[U] x) (𝓝 0) := by
      simpa only [hd0, norm_zero, Real.sqrt_zero] using hdx.norm.sqrt
    apply hnorm.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have heq : ‖v z‖ ^ 2 = ‖d z‖ := by rw [← norm_pow, hsq z hz]
    rw [← heq, Real.sqrt_sq (norm_nonneg _)]
  · let q := fun z => Complex.sqrt (d x) * Complex.sqrt (d z / d x)
    have hquot : ContinuousWithinAt (fun z => (d z / d x).re) S x :=
      continuous_re.continuousAt.comp_continuousWithinAt ((hd x hxS).div_const _)
    have iJ : ∀ᶠ z in 𝓝[S] x, 0 < (d z / d x).re :=
      hquot (isOpen_Ioi.mem_nhds (by simp [hd0]))
    obtain ⟨r, hr, hcap⟩ := Metric.mem_nhdsWithin_iff.mp iJ
    let A := ball x r ∩ U
    have hA : IsPreconnected A := by
      exact ((convex_ball x r).inter ((convex_ball (0 : aW) R).inter
        (convex_halfSpace_gt (show IsLinearMap ℝ (fun z : aW => z 1) from
          ⟨fun _ _ => rfl, fun _ _ => rfl⟩) 0))).isPreconnected
    have hq : Qc q A := by
      apply continuousOn_const.mul
      apply Complex.continuousOn_sqrt.comp ((hd.mono (fun z hz => hUS hz.2)).div_const _)
      intro z hz
      exact Or.inl (hcap ⟨hz.1, hUS hz.2⟩)
    have hq2 (z : aW) : q z ^ 2 = d z := by
      dsimp only [q]
      rw [mul_pow, h6b, h6b, mul_div_cancel₀ _ hd0]
    have a7I (z : aW) (hz : z ∈ A) : q z ≠ 0 := by
      intro hzero
      have bV4 : d z = 0 := by simpa only [hzero, zero_pow two_ne_zero] using (hq2 z).symm
      have hh : 0 < (d z / d x).re := hcap ⟨hz.1, hUS hz.2⟩
      simp only [bV4, zero_div, zero_re, lt_self_iff_false] at hh
    have fJL : Tendsto q (𝓝[U] x) (𝓝 (q x)) := by
      apply tendsto_const_nhds.mul
      apply (Complex.continuousAt_sqrt (z := d x / d x) (by simp [hd0])).tendsto.comp
      exact hdx.div_const _
    rcases k42 hA (hv.mono inter_subset_right) hq a7I
        (fun z hz => (hsq z hz.2).trans (hq2 z).symm) with heq | heq
    · refine ⟨q x, fJL.congr' ?_⟩
      filter_upwards [inter_mem_nhdsWithin U (ball_mem_nhds x hr)] with z hz
      exact (heq ⟨hz.2, hz.1⟩).symm
    · refine ⟨-q x, fJL.neg.congr' ?_⟩
      filter_upwards [inter_mem_nhdsWithin U (ball_mem_nhds x hr)] with z hz
      exact (heq ⟨hz.2, hz.1⟩).symm
private theorem k44 {R : ℝ} (hR : 0 < R)
    {v d : aW → ℂ}
    (hv : Qc v (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (hd : Qc d (closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}))
    (hsq : ∀ z ∈ ball (0 : aW) R ∩ {z | 0 < z 1}, v z ^ 2 = d z) :
    ∃ V : aW → ℂ,
      Qc V (closedBall 0 (R / 2) ∩ {z | 0 ≤ z 1}) ∧
      EqOn V v (ball 0 (R / 2) ∩ {z | 0 < z 1}) := by
  let U := ball (0 : aW) R ∩ {z | 0 < z 1}
  refine ⟨extendFrom U v, continuousOn_extendFrom
    (fun x hx => k41 hR hx)
    (fun x hx => k43 hR hv hd hsq hx), ?_⟩
  intro x hx
  exact extendFrom_extends hv x ⟨ball_subset_ball (by linarith) hx.1, hx.2⟩
private theorem k45
    (G : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ v w, G v w = G w v) (e p q : E) (x y : ℝ)
    (ha : G e e ≠ 0)
    (hdiag : G (p + x • e) (p + x • e) = G (q + y • e) (q + y • e))
    (aIE : G (p + x • e) (q + y • e) = 0) :
    let a : ℂ := G e e
    let b : ℂ := (G e p : ℂ) - I * (G e q : ℂ)
    let c : ℂ := (G p p : ℂ) - (G q q : ℂ) - 2 * I * (G p q : ℂ)
    ((x : ℂ) - I * (y : ℂ) + b / a) ^ 2 = (b / a) ^ 2 - c / a := by
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at hdiag aIE
  rw [hsymm p e, hsymm q e] at hdiag
  rw [hsymm p e] at aIE
  let a : ℂ := G e e
  let b : ℂ := (G e p : ℂ) - I * (G e q : ℂ)
  let c : ℂ := (G p p : ℂ) - (G q q : ℂ) - 2 * I * (G p q : ℂ)
  let w : ℂ := (x : ℂ) - I * (y : ℂ)
  have am5 : a * w ^ 2 + 2 * b * w + c = 0 := by
    apply Complex.ext <;> norm_num [a, b, c, w, pow_two, mul_re, mul_im] <;> nlinarith
  have haC : a ≠ 0 := by
    change (G e e : ℂ) ≠ 0
    exact_mod_cast ha
  change (w + b / a) ^ 2 = (b / a) ^ 2 - c / a
  field_simp
  linear_combination a * am5
theorem k46 {R : ℝ} (hR : 0 < R)
    (X : aW → E)
    (hX : Qg ℝ 1 X (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (G : aW → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : Qc G (closedBall 0 R ∩ {z | 0 ≤ z 1}))
    (hsymm : ∀ z ∈ closedBall 0 R ∩ {z | 0 ≤ z 1}, ∀ v w, G z v w = G z w v)
    (hpos : ∀ z ∈ closedBall 0 R ∩ {z | 0 ≤ z 1}, ∀ v : E,
      v ≠ 0 → 0 < G z v v)
    (hdiag : ∀ z ∈ ball 0 R ∩ {z | 0 < z 1},
      G z (fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) =
        G z (fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 1))
          (fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 1)))
    (aIE : ∀ z ∈ ball 0 R ∩ {z | 0 < z 1},
      G z (fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) = 0)
    (j : Fin N) (T : aW → Fin N → ℂ)
    (hT : Qc T (closedBall 0 R ∩ {z | 0 ≤ z 1}))
    (hTeq : ∀ z ∈ ball 0 R ∩ {z | 0 < z 1}, ∀ a : Fin N, a ≠ j →
      T z a = ((fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) a : ℂ) -
        I * ((fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) a : ℂ)) :
    ∃ D : aW → aW →L[ℝ] E,
      Qc D (closedBall 0 (R / 2) ∩ {z | 0 ≤ z 1}) ∧
      EqOn D (fderiv ℝ X) (ball 0 (R / 2) ∩ {z | 0 < z 1}) := by
  classical
  let U := ball (0 : aW) R ∩ {z | 0 < z 1}
  let S := closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}
  let K := closedBall (0 : aW) (R / 2) ∩ {z | 0 ≤ z 1}
  let V := ball (0 : aW) (R / 2) ∩ {z | 0 < z 1}
  have hUS : U ⊆ S := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z 1 from hz.2).le⟩
  have hKS : K ⊆ S := fun z hz =>
    ⟨closedBall_subset_closedBall (by linarith) hz.1, hz.2⟩
  have hVU : V ⊆ U := fun z hz => ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  have hU : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
  let e := EuclideanSpace.basisFun (Fin N) ℝ j
  have he : e ≠ 0 := by
    intro hz
    have hh : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin N) ℝ).norm_eq_one j
    simp only [hz, norm_zero, zero_ne_one] at hh
  let v := fun z => fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let w := fun z => fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  let p := fun z => (WithLp.toLp 2 fun a : Fin N => if a = j then 0 else (T z a).re : E)
  let q := fun z => (WithLp.toLp 2 fun a : Fin N => if a = j then 0 else -(T z a).im : E)
  have hTc (a : Fin N) : Qc (fun z => T z a) S :=
    (continuous_apply a).comp_continuousOn hT
  have hp : Qc p S := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro a
    by_cases haj : a = j
    · simp only [haj, ite_true]; exact continuousOn_const
    · simp only [haj, ite_false]
      exact continuous_re.comp_continuousOn (hTc a)
  have hq : Qc q S := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro a
    by_cases haj : a = j
    · simp only [haj, ite_true]; exact continuousOn_const
    · simp only [haj, ite_false]
      exact (continuous_im.comp_continuousOn (hTc a)).neg
  have hv : Qc v U :=
    (hX.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hw : Qc w U :=
    (hX.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hvp (z : aW) (hz : z ∈ U) : v z = p z + v z j • e := by
    ext a
    by_cases haj : a = j
    · subst a; simp [p, e, EuclideanSpace.single]
    · have hh : (T z a).re = v z a := by
        simpa [v] using congrArg Complex.re (hTeq z hz a haj)
      simp [p, e, EuclideanSpace.single, haj, hh]
  have hwq (z : aW) (hz : z ∈ U) : w z = q z + w z j • e := by
    ext a
    by_cases haj : a = j
    · subst a; simp [q, e, EuclideanSpace.single]
    · have hh : -(T z a).im = w z a := by
        simpa [w] using congrArg (fun c : ℂ => -c.im) (hTeq z hz a haj)
      simp [q, e, EuclideanSpace.single, haj, hh]
  let a := fun z => (G z e e : ℂ)
  let b := fun z => (G z e (p z) : ℂ) - I * (G z e (q z) : ℂ)
  let c := fun z => (G z (p z) (p z) : ℂ) - (G z (q z) (q z) : ℂ) -
    2 * I * (G z (p z) (q z) : ℂ)
  have ha : Qc a S := continuous_ofReal.comp_continuousOn
    ((hG.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hane (z : aW) (hz : z ∈ S) : a z ≠ 0 := by
    change (G z e e : ℂ) ≠ 0
    exact_mod_cast (ne_of_gt (hpos z hz e he))
  have hb : Qc b S :=
    (continuous_ofReal.comp_continuousOn ((hG.clm_apply continuousOn_const).clm_apply hp)).sub
      (continuousOn_const.mul
        (continuous_ofReal.comp_continuousOn ((hG.clm_apply continuousOn_const).clm_apply hq)))
  have hc : Qc c S :=
    ((continuous_ofReal.comp_continuousOn ((hG.clm_apply hp).clm_apply hp)).sub
      (continuous_ofReal.comp_continuousOn ((hG.clm_apply hq).clm_apply hq))).sub
        (continuousOn_const.mul
          (continuous_ofReal.comp_continuousOn ((hG.clm_apply hp).clm_apply hq)))
  let shift := fun z => b z / a z
  let disc := fun z => shift z ^ 2 - c z / a z
  let root := fun z => (v z j : ℂ) - I * (w z j : ℂ) + shift z
  have hshift : Qc shift S := hb.div ha hane
  have hdisc : Qc disc S := (hshift.pow 2).sub (hc.div ha hane)
  have hroot : Qc root U :=
    ((continuous_ofReal.comp_continuousOn
      ((EuclideanSpace.proj j).continuous.comp_continuousOn hv)).sub
      (continuousOn_const.mul (continuous_ofReal.comp_continuousOn
        ((EuclideanSpace.proj j).continuous.comp_continuousOn hw)))).add (hshift.mono hUS)
  have hsq (z : aW) (hz : z ∈ U) : root z ^ 2 = disc z := by
    have haz : G z e e ≠ 0 := ne_of_gt (hpos z (hUS hz) e he)
    apply k45 (G z) (hsymm z (hUS hz)) e (p z) (q z) (v z j) (w z j) haz
    · rw [← hvp z hz, ← hwq z hz]
      exact hdiag z hz
    · rw [← hvp z hz, ← hwq z hz]
      exact aIE z hz
  obtain ⟨k47, hbar, k48⟩ := k44 hR hroot hdisc hsq
  let W := fun z a => if a = j then k47 z - shift z else T z a
  have hW : Qc W K := continuousOn_pi.mpr fun a => by
    by_cases haj : a = j
    · simp only [W, haj, ite_true]
      exact hbar.sub (hshift.mono hKS)
    · simp only [W, haj, ite_false]
      exact (hTc a).mono hKS
  have aTi (z : aW) (hz : z ∈ V) (a : Fin N) :
      W z a = (v z a : ℂ) - I * (w z a : ℂ) := by
    by_cases haj : a = j
    · subst a
      simp only [W, ite_true, k48 hz, root, add_sub_cancel_right]
    · exact (if_neg haj).trans (hTeq z (hVU hz) a haj)
  let eMp := fun z => (WithLp.toLp 2 fun a : Fin N => (W z a).re : E)
  let eMq := fun z => (WithLp.toLp 2 fun a : Fin N => -(W z a).im : E)
  have k49 : Qc eMp K :=
    (PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun a => continuous_re.comp_continuousOn
        ((continuous_apply a).comp_continuousOn hW))
  have k5a : Qc eMq K :=
    (PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun a => (continuous_im.comp_continuousOn
        ((continuous_apply a).comp_continuousOn hW)).neg)
  let D := fun z =>
    ContinuousLinearMap.smulRightL ℝ aW E (EuclideanSpace.proj 0) (eMp z) +
      ContinuousLinearMap.smulRightL ℝ aW E (EuclideanSpace.proj 1) (eMq z)
  refine ⟨D, ?_, ?_⟩
  · exact ((ContinuousLinearMap.smulRightL ℝ aW E
      (EuclideanSpace.proj 0)).continuous.comp_continuousOn k49).add
        ((ContinuousLinearMap.smulRightL ℝ aW E
          (EuclideanSpace.proj 1)).continuous.comp_continuousOn k5a)
  · intro z hz
    have cYi : eMp z = v z := by
      ext a
      change (W z a).re = v z a
      rw [aTi z hz a]
      simp
    have gtt : eMq z = w z := by
      ext a
      change -(W z a).im = w z a
      rw [aTi z hz a]
      simp
    ext y a
    have hy : y = y 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        y 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext i
      fin_cases i <;> simp [EuclideanSpace.single]
    change (y 0 • eMp z + y 1 • eMq z) a = (fderiv ℝ X z y) a
    rw [cYi, gtt]
    conv_rhs => rw [hy]
    simp only [map_add, map_smul]
    rfl
end PoincareMT.h8h
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT.M64
open Poincare.Analysis.Sobolev.bgM
local notation "E" => EuclideanSpace ℝ (Fin 2)
def jvC (u v : E) : ℝ := u 0 * v 1 - u 1 * v 0
end PoincareMT.M64
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
open Poincare.Analysis.Sobolev.bgM
private theorem ufD
    {H : Type*} [Qd H] [Qp ℝ H] [Ql H]
    {u : ℕ → H} {v : H} (hu : aLL u v) : ∃ A : ℝ, ∀ j, ‖u j‖ ≤ A := by
  let D := InnerProductSpace.toDual ℝ H
  obtain ⟨A, hA⟩ := banach_steinhaus (g := fun j => D (u j)) (fun w => by
    have hh := hu (D w)
    obtain ⟨C, hC⟩ := hh.cauchySeq.isBounded_range.exists_norm_le
    refine ⟨C, fun j => ?_⟩
    simpa only [D, InnerProductSpace.toDual_apply_apply, real_inner_comm] using
      hC _ (mem_range_self j))
  refine ⟨A, fun j => ?_⟩
  simpa only [D.norm_map] using hA j
variable {X E : Type*} [Qq X] {mu : Measure X}
  [Qd E] [Qp ℝ E] [Ql E]
  [FiniteDimensional ℝ E]
theorem ouZ
    (R : ℕ → X → E →L[ℝ] E) (R0 : X → E →L[ℝ] E)
    (hR : ∀ j, AEStronglyMeasurable (R j) mu)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ j, ∀ᵐ x ∂mu, ‖R j x‖ ≤ K)
    (hlim : ∀ᵐ x ∂mu, Tendsto (fun j => R j x) atTop (𝓝 (R0 x)))
    {u : ℕ → Lp E 2 mu} {v : Lp E 2 mu} (hu : aLL u v)
    (hzero : ∀ j, ∀ᵐ x ∂mu, R j x (u j x) = 0) :
    ∀ᵐ x ∂mu, R0 x (v x) = 0 := by
  obtain ⟨A, hA⟩ := ufD hu
  let Q := fun T : E →L[ℝ] E => (innerSL ℝ).bilinearComp T T
  have hQ : Qi Q := by
    apply continuous_clm_apply.mpr
    intro w
    apply continuous_clm_apply.mpr
    intro z
    exact (continuous_id.clm_apply continuous_const).inner
      (continuous_id.clm_apply continuous_const)
  have bsX (T : E →L[ℝ] E) (hT : ‖T‖ ≤ K) : ‖Q T‖ ≤ K ^ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound₂ _ (sq_nonneg K)
    intro w z
    change ‖inner ℝ (T w) (T z)‖ ≤ K ^ 2 * ‖w‖ * ‖z‖
    have hw : ‖T w‖ ≤ K * ‖w‖ :=
      (T.le_opNorm w).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    have hz : ‖T z‖ ≤ K * ‖z‖ :=
      (T.le_opNorm z).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul hw hz (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).trans_eq (by ring))
  have hR0 : AEStronglyMeasurable R0 mu := aestronglyMeasurable_of_tendsto_ae atTop hR hlim
  have h6S : ∀ᵐ x ∂mu, ‖R0 x‖ ≤ K := by
    filter_upwards [hlim, ae_all_iff.mpr hbound] with x hx hb
    exact le_of_tendsto hx.norm (Eventually.of_forall hb)
  have dAl : ∀ᵐ x ∂mu, Tendsto (fun j => Q (R j x)) atTop (𝓝 (Q (R0 x))) := by
    filter_upwards [hlim] with x hx
    exact (hQ.tendsto _).comp hx
  have zQ := ouW
    (fun j x => Q (R j x)) (fun x => Q (R0 x))
    (fun j => hQ.comp_aestronglyMeasurable (hR j)) (hQ.comp_aestronglyMeasurable hR0)
    (sq_nonneg K) (fun j => (hbound j).mono fun x hx => bsX _ hx) dAl
    (fun j => Eventually.of_forall fun x w => real_inner_self_nonneg)
    (fun j => Eventually.of_forall fun x w z => real_inner_comm _ _) hu hA
  have ufE (j : ℕ) : (∫ x, Q (R j x) (u j x) (u j x) ∂mu) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hzero j] with x hx
    change inner ℝ (R j x (u j x)) (R j x (u j x)) = 0
    rw [hx, inner_zero_left]
  simp only [ufE, liminf_const] at zQ
  have hmeas : AEStronglyMeasurable (fun x => R0 x (v x)) mu := by
    have hc : Qi (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hc.comp_aestronglyMeasurable (hR0.prodMk (Lp.aestronglyMeasurable v))
  have ufF : ∀ᵐ x ∂mu, ‖R0 x (v x)‖ ≤ K * ‖v x‖ := by
    filter_upwards [h6S] with x hx
    exact (R0 x).le_opNorm (v x) |>.trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hlp : MemLp (fun x => R0 x (v x)) 2 mu := (Lp.memLp v).of_le_mul hmeas ufF
  have hint : Integrable (fun x => ‖R0 x (v x)‖ ^ 2) mu :=
    (memLp_two_iff_integrable_sq_norm hmeas).mp hlp
  have heq : (∫ x, ‖R0 x (v x)‖ ^ 2 ∂mu) = 0 := by
    apply le_antisymm _ (integral_nonneg fun x => sq_nonneg _)
    simpa only [Q, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq] using zQ
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).mp heq
  filter_upwards [hz] with x hx
  simpa only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] using hx
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Topology ENNReal NNReal
namespace PoincareMT
theorem uMw
    {X : Type*} [Qz X] {K : Set X} (hK : Qn K)
    {z y : X} {σ : ℝ → X}
    (hc : Qc σ (Icc 0 1)) (h0 : σ 0 = z) (h1 : σ 1 = y)
    (abP : MapsTo σ (Icc 0 1) K)
    (hv : Jg σ (Icc 0 1)) :
    ∃ γ : ℝ → X, γ 0 = z ∧ γ 1 = y ∧ MapsTo γ (Icc 0 1) K ∧
      Qx (eVariationOn γ (Icc 0 1)).toNNReal γ (Icc 0 1) ∧
      Jg γ (Icc 0 1) ∧
      ∀ τ : ℝ → X, Qc τ (Icc 0 1) → τ 0 = z → τ 1 = y →
        MapsTo τ (Icc 0 1) K →
        eVariationOn γ (Icc 0 1) ≤ eVariationOn τ (Icc 0 1) := by
  classical
  let S : Set ℝ≥0∞ := {l | ∃ τ : ℝ → X,
    Qc τ (Icc 0 1) ∧ τ 0 = z ∧ τ 1 = y ∧
      MapsTo τ (Icc 0 1) K ∧ Jg τ (Icc 0 1) ∧
        eVariationOn τ (Icc 0 1) = l}
  have hS : S.Nonempty := ⟨_, σ, hc, h0, h1, abP, hv, rfl⟩
  have jpS : BddBelow S := ⟨0, fun _ _ => bot_le⟩
  obtain ⟨l, uMx, uMy, hlS⟩ := exists_seq_tendsto_sInf hS jpS
  choose τ hτc hτ0 hτ1 dQr hτv fL7 using hlS
  have oHj (n : ℕ) : l n ≠ ⊤ := by
    rw [← fL7 n]
    exact hτv n
  choose η hη0 hη1 ffs fLk using
    (fun n => Poincare.b9C.lgi (hτc n) (hτv n))
  have jxe (n : ℕ) : MapsTo (η n) (Icc 0 1) K := by
    intro t ht
    obtain ⟨s, hs, heq⟩ := (ffs n).subset (mem_image_of_mem (η n) ht)
    exact heq ▸ dQr n hs
  have uMz (n : ℕ) : Qx (l 0).toNNReal (η n) (Icc 0 1) := by
    apply (fLk n).weaken
    rw [fL7 n]
    exact ENNReal.toNNReal_mono (oHj 0) (uMx (Nat.zero_le n))
  obtain ⟨φ, γ, hφ, hconv, eNZ, hγ0, hγ1, gvW⟩ :=
    Poincare.b9C.oHk hK uMz
      (fun n => (hη0 n).trans (hτ0 n))
      (fun n => (hη1 n).trans (hτ1 n)) jxe
  have aRK : eVariationOn γ (Icc 0 1) ≤ sInf S :=
    Poincare.b9C.oHl hconv
      (fun n => (Poincare.b9C.jxC
        (fLk (φ n))).trans (by
          rw [fL7 (φ n)]
          exact ENNReal.coe_toNNReal_le_self))
      (uMy.comp hφ.tendsto_atTop)
  have hγv : Jg γ (Icc 0 1) :=
    ne_top_of_le_ne_top (oHj 0) (aRK.trans
      (sInf_le ⟨τ 0, hτc 0, hτ0 0, hτ1 0, dQr 0, hτv 0, fL7 0⟩))
  have hmin (τ' : ℝ → X) (hc' : Qc τ' (Icc 0 1))
      (h0' : τ' 0 = z) (h1' : τ' 1 = y) (fL8 : MapsTo τ' (Icc 0 1) K) :
      eVariationOn γ (Icc 0 1) ≤ eVariationOn τ' (Icc 0 1) := by
    by_cases hv' : Jg τ' (Icc 0 1)
    · exact aRK.trans (sInf_le ⟨τ', hc', h0', h1', fL8, hv', rfl⟩)
    · have htop : eVariationOn τ' (Icc 0 1) = ⊤ := by
        simpa only [BoundedVariationOn, not_not] using hv'
      rw [htop]
      exact le_top
  obtain ⟨ν, hν0, hν1, uMA, lgj⟩ :=
    Poincare.b9C.lgi eNZ.continuousOn hγv
  have oHm : MapsTo ν (Icc 0 1) K := by
    intro t ht
    obtain ⟨s, hs, heq⟩ := uMA.subset (mem_image_of_mem ν ht)
    exact heq ▸ gvW hs
  have lgk : eVariationOn ν (Icc 0 1) = eVariationOn γ (Icc 0 1) := by
    apply le_antisymm
    · exact (Poincare.b9C.jxC lgj).trans
        ENNReal.coe_toNNReal_le_self
    · exact hmin ν lgj.continuousOn (hν0.trans hγ0) (hν1.trans hγ1) oHm
  refine ⟨ν, hν0.trans hγ0, hν1.trans hγ1, oHm, ?_, ?_, ?_⟩
  · rw [lgk]
    exact lgj
  · change eVariationOn ν (Icc 0 1) ≠ ⊤
    rw [lgk]
    exact hγv
  · intro τ' hc' h0' h1' fL8
    rw [lgk]
    exact hmin τ' hc' h0' h1' fL8
theorem uE8
    {X : Type*} [Qz X] {K : Set X} (hK : Qn K)
    {z y : X} {σ : ℝ → X}
    (hc : Qc σ (Icc 0 1)) (h0 : σ 0 = z) (h1 : σ 1 = y)
    (abP : MapsTo σ (Icc 0 1) K)
    (hv : Jg σ (Icc 0 1)) :
    ∃ (η : ℝ → X) (L : ℝ), 0 ≤ L ∧ η 0 = z ∧ η L = y ∧
      MapsTo η (Icc 0 L) K ∧ HasUnitSpeedOn η (Icc 0 L) ∧
      Qx 1 η (Icc 0 L) ∧
      eVariationOn η (Icc 0 L) = ENNReal.ofReal L ∧
      (∀ τ : ℝ → X, Qc τ (Icc 0 1) → τ 0 = z → τ 1 = y →
        MapsTo τ (Icc 0 1) K → ENNReal.ofReal L ≤ eVariationOn τ (Icc 0 1)) := by
  obtain ⟨γ, hγ0, hγ1, gvW, eNZ, hγv, bgH⟩ :=
    uMw hK hc h0 h1 abP hv
  obtain ⟨η, hη0, hη1, ffs, fLj, fLk⟩ :=
    Poincare.b9C.lgl (by norm_num : (0 : ℝ) ≤ 1)
      eNZ.continuousOn hγv
  let L := (eVariationOn γ (Icc 0 1)).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hunit : eVariationOn η (Icc 0 L) = ENNReal.ofReal L := by
    have h := fLj (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl, hL⟩)
      (show L ∈ Icc 0 L from ⟨hL, le_rfl⟩)
    simpa only [L, inter_self, NNReal.coe_one, one_mul, sub_zero] using h
  refine ⟨η, L, hL, hη0.trans hγ0, hη1.trans hγ1, ?_, fLj, fLk, hunit, ?_⟩
  · intro t ht
    obtain ⟨s, hs, heq⟩ := ffs.subset (mem_image_of_mem η ht)
    exact heq ▸ gvW hs
  · intro τ hc' h0' h1' fL8
    rw [show ENNReal.ofReal L = eVariationOn γ (Icc 0 1) from
      ENNReal.ofReal_toReal hγv]
    exact bgH τ hc' h0' h1' fL8
end PoincareMT
end
end
section
set_option warningAsError true
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.M64.aES
variable {W : Type*} [Qd W] [Qk ℝ W]
local notation "S" => Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)
noncomputable def laP (f : ℝ × ℝ → W) (p : ℝ × ℝ) : W × W × W :=
  (f p, deriv (fun x => f (x, p.2)) p.1,
    deriv (deriv (fun x => f (x, p.2))) p.1)
theorem uw2 {f : ℝ × ℝ → W} {k : ℕ∞ω}
    (hf : Qg ℝ k f S) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Qe ℝ k (fun x => f (x, s)) :=
  hf.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, hs⟩)
theorem uw3 {f : ℝ × ℝ → W}
    (hf : Qg ℝ 2 f S) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    deriv (fun y => f (y, s)) x = fderivWithin ℝ f S (x, s) (1, 0) ∧
      deriv (deriv (fun y => f (y, s))) x =
        fderivWithin ℝ (fun p => fderivWithin ℝ f S p (1, 0)) S (x, s) (1, 0) := by
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hV : Qg ℝ 1 (fun p => fderivWithin ℝ f S p (1, 0)) S :=
    (hf.fderivWithin hS (by norm_num)).clm_apply contDiffOn_const
  have w8 (y : ℝ) : Qm (fun z : ℝ => (z, s)) (1, 0) y :=
    (hasDerivAt_id y).prodMk (hasDerivAt_const y s)
  have fO (y : ℝ) : deriv (fun z => f (z, s)) y =
      fderivWithin ℝ f S (y, s) (1, 0) := by
    have hd := (hf.differentiableOn (by norm_num) (y, s) ⟨mem_univ _, hs⟩).hasFDerivWithinAt
    exact (hd.comp_hasDerivAt y (w8 y)
      (show ∀ᶠ z : ℝ in 𝓝 y, (z, s) ∈ S from
        Eventually.of_forall (fun _ => ⟨mem_univ _, hs⟩))).deriv
  refine ⟨fO x, ?_⟩
  rw [show deriv (fun y => f (y, s)) =
    (fun y => fderivWithin ℝ f S (y, s) (1, 0)) from funext fO]
  have hd := (hV.differentiableOn (by norm_num) (x, s) ⟨mem_univ _, hs⟩).hasFDerivWithinAt
  exact (hd.comp_hasDerivAt x (w8 x)
    (show ∀ᶠ z : ℝ in 𝓝 x, (z, s) ∈ S from
      Eventually.of_forall (fun _ => ⟨mem_univ _, hs⟩))).deriv
theorem uw4 {f : ℝ × ℝ → W}
    (hf : Qg ℝ 2 f S) : Qc (laP f) S := by
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hV : Qg ℝ 1 (fun p => fderivWithin ℝ f S p (1, 0)) S :=
    (hf.fderivWithin hS (by norm_num)).clm_apply contDiffOn_const
  have hW := (hV.continuousOn_fderivWithin hS (by norm_num)).clm_apply
    (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
  apply (hf.continuousOn.prodMk (hV.continuousOn.prodMk hW)).congr
  intro p hp
  rcases p with ⟨x, s⟩
  obtain ⟨h1, h2⟩ := uw3 hf hp.2 x
  exact Prod.ext rfl (Prod.ext h1 h2)
end PoincareMT.M64.aES
end
section
open Set
open scoped BigOperators
namespace PoincareMT.M65
noncomputable def cfL (a b step : ℝ) (n i : ℕ) : ℝ :=
  if i ≤ n + 2 then a + (i : ℝ) * step else b
theorem orU (a b step : ℝ) (n : ℕ) :
    cfL a b step n 0 = a ∧ cfL a b step n (n + 3) = b := by
  simp [cfL]
theorem t7F {a b step : ℝ} {n : ℕ} (hstep : 0 ≤ step)
    (j6 : a + ((n : ℝ) + 2) * step ≤ b) (i : ℕ) :
    cfL a b step n i ∈ Icc a b := by
  have hab : a ≤ b := by
    have hnonneg : 0 ≤ ((n : ℝ) + 2) * step := mul_nonneg (by positivity) hstep
    linarith
  by_cases hi : i ≤ n + 2
  · have hcast : (i : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hi
    have j4 := mul_le_mul_of_nonneg_right hcast hstep
    have jG := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hstep
    simp only [cfL, if_pos hi, mem_Icc]
    constructor <;> linarith
  · simpa only [cfL, if_neg hi, mem_Icc] using And.intro hab le_rfl
theorem t7G {a b step : ℝ} {n : ℕ} (hstep : 0 ≤ step)
    (j6 : a + ((n : ℝ) + 2) * step ≤ b) {i : ℕ} (hi : i < n + 3) :
    cfL a b step n i ≤ cfL a b step n (i + 1) := by
  by_cases cQ : i < n + 2
  · have his : i ≤ n + 2 := cQ.le
    have hit : i + 1 ≤ n + 2 := Nat.succ_le_of_lt cQ
    simp only [cfL, if_pos his, if_pos hit, Nat.cast_add, Nat.cast_one]
    linarith
  · have heq : i = n + 2 := by omega
    subst i
    simpa [cfL] using j6
theorem t7H (n : ℕ) (good : Finset ℕ) (step : ℝ) :
    (∑ i ∈ Finset.range (n + 2),
      if i ∈ good.image (fun j => j + 2) then 0 else step) =
        2 * step + ((Finset.range n \ good).card : ℝ) * step := by
  classical
  have hzero : 0 ∉ good.image (fun j => j + 2) := by simp
  have hone : 1 ∉ good.image (fun j => j + 2) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro j _
    omega
  have hshift (i : ℕ) : 2 + i ∈ good.image (fun j => j + 2) ↔ i ∈ good := by
    simp [Nat.add_comm]
  have hfilter : (Finset.range n).filter (fun i => i ∉ good) = Finset.range n \ good := by
    ext i
    simp
  have hsum : (∑ i ∈ Finset.range n, if i ∈ good then 0 else step) =
      ((Finset.range n \ good).card : ℝ) * step := by
    calc
      _ = ∑ i ∈ (Finset.range n).filter (fun i => i ∉ good), step := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ good <;> simp [hi]
      _ = _ := by rw [hfilter]; simp
  rw [show n + 2 = 2 + n by omega, Finset.sum_range_add]
  simp only [hshift, Finset.sum_range_succ, Finset.sum_range_zero,
    hzero, hone, if_false, zero_add]
  rw [hsum]
  ring
theorem t7I (a b step : ℝ) (n : ℕ) (good : Finset ℕ)
    (adX : good ⊆ Finset.range n) :
    (∑ i ∈ Finset.range (n + 3), if i ∈ good.image (fun j => j + 2) then 0
      else cfL a b step n (i + 1) - cfL a b step n i) =
        2 * step + ((Finset.range n \ good).card : ℝ) * step +
          (b - (a + ((n : ℝ) + 2) * step)) := by
  have hlast : n + 2 ∉ good.image (fun j => j + 2) := by
    intro hi
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hi
    have hjn := Finset.mem_range.mp (adX hj)
    omega
  have hcell {i : ℕ} (hi : i ∈ Finset.range (n + 2)) :
      cfL a b step n (i + 1) - cfL a b step n i = step := by
    have his : i ≤ n + 2 := (Finset.mem_range.mp hi).le
    have hit : i + 1 ≤ n + 2 := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    simp only [cfL, if_pos his, if_pos hit, Nat.cast_add, Nat.cast_one]
    ring
  rw [show n + 3 = (n + 2) + 1 by omega, Finset.sum_range_succ]
  have hsum : (∑ i ∈ Finset.range (n + 2), if i ∈ good.image (fun j => j + 2) then 0
      else cfL a b step n (i + 1) - cfL a b step n i) =
        ∑ i ∈ Finset.range (n + 2), if i ∈ good.image (fun j => j + 2) then 0 else step :=
    Finset.sum_congr rfl (fun i hi => by rw [hcell hi])
  rw [hsum, t7H]
  simp [hlast, cfL]
end PoincareMT.M65
end
section
noncomputable section
open MeasureTheory FourierTransform Filter
open scoped Topology SchwartzMap ContDiff ComplexConjugate LineDeriv
namespace Complex
private def clu (h : 𝓢(ℂ, ℂ)) (ξ : ℂ) : ℂ :=
  (conj ξ / ξ) * (𝓕 h : 𝓢(ℂ, ℂ)) ξ
private theorem k5A (h : 𝓢(ℂ, ℂ)) :
    Measurable (clu h) := by
  unfold clu
  fun_prop
private theorem orb (h : 𝓢(ℂ, ℂ)) (ξ : ℂ) :
    ‖clu h ξ‖ ≤ ‖(𝓕 h : 𝓢(ℂ, ℂ)) ξ‖ := by
  rw [clu, norm_mul, norm_div, norm_conj]
  by_cases hξ : ξ = 0
  · simp [hξ]
  · simp [norm_ne_zero_iff.mpr hξ]
private theorem k5B (h : 𝓢(ℂ, ℂ)) (n : ℕ) :
    Integrable (fun ξ => ‖ξ‖ ^ n * ‖clu h ξ‖) := by
  have hm : AEStronglyMeasurable
      (fun ξ => ‖ξ‖ ^ n * ‖clu h ξ‖) volume := by
    exact ((measurable_id.norm.pow_const n).mul
      (k5A h).norm).aestronglyMeasurable
  apply ((𝓕 h).integrable_pow_mul volume n).mono' hm
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (orb h ξ)
    (pow_nonneg (norm_nonneg _) _)
private theorem t6h (h : 𝓢(ℂ, ℂ)) :
    Integrable (clu h) := by
  apply ((𝓕 h).integrable (μ := (volume : Measure ℂ))).norm.mono'
    (k5A h).aestronglyMeasurable
  exact Eventually.of_forall (orb h)
def c9R (h : 𝓢(ℂ, ℂ)) : ℂ → ℂ := 𝓕⁻ (clu h)
theorem k5C (h : 𝓢(ℂ, ℂ)) :
    Qe ℝ ∞ (c9R h) := by
  have hf : Qe ℝ ∞ (𝓕 (clu h)) :=
    Real.contDiff_fourier fun n _ => k5B h n
  change Qe ℝ ∞ (fun z => 𝓕⁻ (clu h) z)
  simpa only [Real.fourierInv_eq_fourier_neg, Function.comp_def] using hf.comp contDiff_neg
theorem k5D (h : 𝓢(ℂ, ℂ)) :
    c9R h =ᵐ[volume] bkn (h.toLp 2 volume) :=
  (orc h).symm
private theorem t6i (h : 𝓢(ℂ, ℂ)) :
    Integrable (VectorFourier.fourierSMulRight
      (-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) (clu h)) := by
  have hf' : Integrable (fun ξ => ‖ξ‖ * ‖clu h ξ‖) := by
    simpa using k5B h 1
  apply (hf'.const_mul (2 * Real.pi * ‖-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)‖)).mono'
    (k5A h).aestronglyMeasurable.fourierSMulRight
  filter_upwards with ξ
  simpa only [mul_assoc] using VectorFourier.norm_fourierSMulRight_le
    (-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) (clu h) ξ
private theorem t6j (h : 𝓢(ℂ, ℂ)) (v ξ : ℂ) :
    VectorFourier.fourierSMulRight
      (-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) (clu h) ξ v =
      clu (∂_{v} h) ξ := by
  have hv : (fun η : ℂ => inner ℝ η v).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  have hSL : (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) ξ v = inner ℝ ξ v := rfl
  rw [clu, SchwartzMap.fourier_lineDerivOp_eq]
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hv,
    VectorFourier.fourierSMulRight_apply, neg_apply, real_smul, smul_eq_mul,
    clu, hSL]
  push_cast
  ring
theorem t6k (h : 𝓢(ℂ, ℂ)) (z v : ℂ) :
    fderiv ℝ (c9R h) z v = c9R (∂_{v} h) z := by
  have hf' : Integrable (fun ξ => ‖ξ‖ * ‖clu h ξ‖) := by
    simpa using k5B h 1
  have hD : Jh (c9R h)
      (𝓕⁻ (VectorFourier.fourierSMulRight
        (-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) (clu h)) z) z :=
    VectorFourier.hasFDerivAt_fourierIntegral
      (-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) (t6h h) hf' z
  rw [hD.fderiv, Real.fourierInv_eq_fourier_neg,
    Real.fourier_continuousLinearMap_apply (t6i h)]
  change 𝓕 (fun ξ => VectorFourier.fourierSMulRight
      (-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) (clu h) ξ v) (-z) = _
  simp_rw [t6j]
  exact (Real.fourierInv_eq_fourier_neg (clu (∂_{v} h)) z).symm
def cZM (μ : 𝓢(ℂ, ℂ)) (hμ : Qb (μ : ℂ → ℂ))
    (h : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  (hμ.mul_right (f' := c9R h)).toSchwartzMap
    ((μ.smooth ⊤).mul (k5C h))
theorem k5E (μ : 𝓢(ℂ, ℂ)) (hμ : Qb (μ : ℂ → ℂ))
    (h : 𝓢(ℂ, ℂ)) (z : ℂ) :
    cZM μ hμ h z = μ z * c9R h z := rfl
theorem k5F (μ : 𝓢(ℂ, ℂ))
    (hμ : Qb (μ : ℂ → ℂ)) {k : ℝ} (hbound : ∀ z, ‖μ z‖ ≤ k)
    (h : 𝓢(ℂ, ℂ)) :
    ‖(cZM μ hμ h).toLp 2 volume‖ ≤ k * ‖h.toLp 2 volume‖ := by
  have hk : 0 ≤ k := (norm_nonneg (μ 0)).trans (hbound 0)
  calc
    _ ≤ k * ‖bkn (h.toLp 2 volume)‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(cZM μ hμ h).coeFn_toLp 2 volume,
        k5D h] with z hz hBz
      rw [hz, k5E, norm_mul, hBz]
      exact mul_le_mul_of_nonneg_right (hbound z) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (orf _) hk
private theorem t6l (μ : 𝓢(ℂ, ℂ))
    (hμ : Qb (μ : ℂ → ℂ)) (v : ℂ) :
    Qb ((∂_{v} μ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) := by
  exact hμ.fderiv_apply (𝕜 := ℝ) v
theorem t6m (μ : 𝓢(ℂ, ℂ))
    (hμ : Qb (μ : ℂ → ℂ)) (h : 𝓢(ℂ, ℂ)) (v : ℂ) :
    ∂_{v} (cZM μ hμ h) =
      cZM μ hμ (∂_{v} h) +
        cZM (∂_{v} μ) (t6l μ hμ v) h := by
  ext z
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (fun y => μ y * c9R h y) z v = _
  rw [fderiv_fun_mul μ.differentiableAt
    ((k5C h).differentiable (by norm_num)).differentiableAt]
  simp only [add_apply, smul_apply, smul_eq_mul, t6k,
    k5E, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  ring
end Complex
end
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qh M]
  [Qr lQ M] [Qw (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {gamma eta : yW (M := M)}
def jst (e : q9 ≃ₜ q9)
    (he : ∀ z, eta z = gamma (e z)) (D : aok g gamma) :
    aok g eta where
  map := D.map
  b4t := D.b4t
  beY := D.beY
  reparameterization := {
    map := fun z => e.symm (D.reparameterization.map z)
    inverse := fun z => D.reparameterization.inverse (e z)
    tA := fun z => by
      change D.reparameterization.inverse (e (e.symm (D.reparameterization.map z))) = z
      rw [e.apply_symm_apply, D.reparameterization.tA]
    z7 := fun z => by
      change e.symm (D.reparameterization.map (D.reparameterization.inverse (e z))) = z
      rw [D.reparameterization.z7, e.symm_apply_apply]
    continuous_map := e.symm.continuous.comp D.reparameterization.continuous_map
    bp3 := D.reparameterization.bp3.comp e.continuous }
  aBy z := by rw [he, e.apply_symm_apply]; exact D.aBy z
  axD := D.axD
  aLK := D.aLK
  bZR := D.bZR
  a2y := D.a2y
  bKV := D.bKV
theorem tVN (e : q9 ≃ₜ q9)
    (he : ∀ z, eta z = gamma (e z)) :
    Nonempty (aok g eta) ↔ Nonempty (aok g gamma) := by
  constructor
  · rintro ⟨D⟩
    exact ⟨jst e.symm (fun z => by rw [he, e.apply_symm_apply]) D⟩
  · rintro ⟨D⟩
    exact ⟨jst e he D⟩
theorem tVO (e : q9 ≃ₜ q9)
    (he : ∀ z, eta z = gamma (e z)) :
    Set.range (fun D : aok g eta => D.area) =
      Set.range (fun D : aok g gamma => D.area) := by
  ext area
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨jst e.symm (fun z => by rw [he, e.apply_symm_apply]) D, rfl⟩
  · rintro ⟨D, rfl⟩
    exact ⟨jst e he D, rfl⟩
theorem tVP (e : q9 ≃ₜ q9)
    (he : ∀ z, eta z = gamma (e z)) : als g eta = als g gamma := by
  unfold als
  rw [tVO e he]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Metric Complex
open scoped Topology ContDiff intervalIntegral
namespace PoincareMT.amO
variable {E : Type*} [Qd E] [Qk ℂ E]
theorem jsp {ψ : ℂ → E} (hψ : Qe ℝ 1 ψ)
    {v : ℝ → ℂ} (hv : Qi v) :
    Qi (fun p : ℝ × ℝ => fderiv ℝ ψ (circleMap 0 p.1 p.2) (v p.2)) := by
  have hc : Qi (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
    unfold circleMap
    fun_prop
  exact ((hψ.continuous_fderiv one_ne_zero).comp hc).clm_apply (hv.comp continuous_snd)
theorem tVn [Ql E] {ψ : ℂ → E}
    (hψ : Qe ℝ 1 ψ) (R θ : ℝ) :
    (∫ r in (0 : ℝ)..R, fderiv ℝ ψ (circleMap 0 r θ) (circleMap 0 1 θ)) =
      ψ (circleMap 0 R θ) - ψ 0 := by
  have hc (r : ℝ) : Qm (fun s : ℝ => circleMap 0 s θ) (circleMap 0 1 θ) r := by
    simpa only [circleMap, zero_add, ofReal_one, one_mul, ofRealCLM_apply] using
      (ofRealCLM.hasDerivAt (x := r)).mul_const (Complex.exp (θ * I))
  have hd (r : ℝ) : Qm (fun s : ℝ => ψ (circleMap 0 s θ))
      (fderiv ℝ ψ (circleMap 0 r θ) (circleMap 0 1 θ)) r :=
    ((hψ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r (hc r))
  have hi : Jb
      (fun r : ℝ => fderiv ℝ ψ (circleMap 0 r θ) (circleMap 0 1 θ)) volume 0 R :=
    ((jsp hψ (v := fun _ => circleMap 0 1 θ) continuous_const).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable 0 R
  simpa only [circleMap_zero_radius, Function.const_apply] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi
theorem tVo [Ql E] {ψ : ℂ → E}
    (hψ : Qe ℝ 1 ψ) {r : ℝ} (hr : 0 < r) :
    (∫ θ in (-Real.pi)..Real.pi,
      I • fderiv ℝ ψ (circleMap 0 r θ) (I * circleMap 0 1 θ)) = 0 := by
  let Y := fun θ : ℝ => I • fderiv ℝ ψ (circleMap 0 r θ) (I * circleMap 0 1 θ)
  have hY : Qi Y :=
    ((jsp hψ
      ((continuous_circleMap 0 1).const_mul I)).comp
        (continuous_const.prodMk continuous_id)).const_smul I
  have hd (θ : ℝ) : Qm (fun t : ℝ => I • ψ (circleMap 0 r t)) (r • Y θ) θ := by
    have h := ((hψ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_circleMap 0 r θ)).const_smul I
    change Qm (fun t : ℝ => I • ψ (circleMap 0 r t))
      (I • fderiv ℝ ψ (circleMap 0 r θ) (circleMap 0 r θ * I)) θ at h
    have he : circleMap 0 r θ * I = r • (I * circleMap 0 1 θ) := by
      simp only [circleMap, zero_add, ofReal_one, one_mul, real_smul]
      ring
    rw [he, map_smul, smul_comm] at h
    exact h
  have heq : circleMap 0 r Real.pi = circleMap 0 r (-Real.pi) := by simp [circleMap]
  have hzero : (∫ θ in (-Real.pi)..Real.pi, r • Y θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      ((continuous_const.smul hY).intervalIntegrable _ _), heq, sub_self]
  rw [intervalIntegral.integral_smul] at hzero
  exact (smul_eq_zero.mp hzero).resolve_left hr.ne'
end PoincareMT.amO
end
section
open Set MeasureTheory Metric
open scoped Topology
namespace PoincareMT.amO
variable {E : Type*} [Qd E] [Qk ℂ E]
theorem ep6 {h : ℂ → E} {R B : ℝ}
    (hh : AEStronglyMeasurable h volume)
    (hsupport : Function.support h ⊆ closedBall (0 : ℂ) R)
    (hbound : ∀ w, ‖h w‖ ≤ B) (z : ℂ) :
    Integrable (fun w : ℂ => (z - w)⁻¹ • h w) := by
  have hk := (dPi z).integrableOn_isCompact
    (isCompact_closedBall (0 : ℂ) R)
  have hm : AEStronglyMeasurable (fun w : ℂ => (z - w)⁻¹ • h w) volume :=
    ((measurable_const.sub measurable_id).inv.aestronglyMeasurable).smul hh
  have hi : IntegrableOn (fun w : ℂ => (z - w)⁻¹ • h w) (closedBall (0 : ℂ) R) := by
    apply (hk.norm.mul_const B).mono' hm.restrict
    filter_upwards with w
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hbound w) (norm_nonneg _)
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hi
  intro w hw
  apply hsupport
  by_contra hzero
  have czH : h w = 0 := Function.notMem_support.mp hzero
  exact hw (by simp only [czH, smul_zero])
theorem omV [Ql E] {h : ℂ → E} {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hh : AEStronglyMeasurable h volume)
    (hsupport : Function.support h ⊆ closedBall (0 : ℂ) R)
    (hbound : ∀ w, ‖h w‖ ≤ B) (z : ℂ) :
    ‖av2 h z‖ ≤ 8 * R * B := by
  have hzero (w : ℂ) (hw : w ∉ closedBall (0 : ℂ) R) : h w = 0 :=
    Function.notMem_support.mp (fun h => hw (hsupport h))
  have heq : (∫ w : ℂ, (z - w)⁻¹ • h w) =
      ∫ w in closedBall (0 : ℂ) R, (z - w)⁻¹ • h w :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun w hw => by rw [hzero w hw, smul_zero])).symm
  have hk : IntegrableOn (fun w : ℂ => ‖z - w‖⁻¹) (closedBall (0 : ℂ) R) := by
    simpa only [norm_inv, IntegrableOn] using
      ((dPi z).integrableOn_isCompact
        (isCompact_closedBall (0 : ℂ) R)).norm
  have hint : ‖∫ w in closedBall (0 : ℂ) R, (z - w)⁻¹ • h w‖ ≤
      (8 * Real.pi * R) * B := by
    calc
      _ ≤ ∫ w in closedBall (0 : ℂ) R, ‖(z - w)⁻¹ • h w‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ w in closedBall (0 : ℂ) R, ‖z - w‖⁻¹ * B := by
        apply integral_mono_ae
          (ep6 hh hsupport hbound z).integrableOn.norm
          (hk.mul_const B)
        filter_upwards with w
        rw [norm_smul, norm_inv]
        exact mul_le_mul_of_nonneg_left (hbound w) (inv_nonneg.mpr (norm_nonneg _))
      _ = (∫ w in closedBall (0 : ℂ) R, ‖z - w‖⁻¹) * B := integral_mul_const B _
      _ ≤ _ := mul_le_mul_of_nonneg_right (jr8 hR z) hB
  rw [av2, heq, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    _ ≤ Real.pi⁻¹ * ((8 * Real.pi * R) * B) :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.pi_pos.le)
    _ = 8 * R * B := by field_simp
theorem tVl {h k : ℂ → E} {R B C : ℝ}
    (hh : AEStronglyMeasurable h volume) (hk : AEStronglyMeasurable k volume)
    (hs : Function.support h ⊆ closedBall (0 : ℂ) R)
    (ks : Function.support k ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ w, ‖h w‖ ≤ B) (kb : ∀ w, ‖k w‖ ≤ C) (z : ℂ) :
    av2 (h - k) z = av2 h z - av2 k z := by
  simp only [av2, Pi.sub_apply, smul_sub]
  rw [integral_sub (ep6 hh hs hb z)
    (ep6 hk ks kb z), smul_sub]
end PoincareMT.amO
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric Complex
open scoped Topology ContDiff
namespace PoincareMT.avb
private theorem h6b (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  exact Complex.cpow_nat_inv_pow z (by norm_num : (2 : ℕ) ≠ 0)
private theorem k41 {R : ℝ} (hR : 0 < R)
    {x : aW} (hx : x ∈ closedBall 0 (R / 2) ∩ {z | 0 ≤ z 1}) :
    x ∈ closure (ball (0 : aW) R ∩ {z | 0 < z 1}) := by
  apply Metric.mem_closure_iff.mpr
  intro e he
  let t := min (e / 2) (R / 4)
  have ht : 0 < t := lt_min (half_pos he) (by positivity)
  let v := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 1
  have htv : ‖t • v‖ = t := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hv, mul_one]
  refine ⟨x + t • v, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff]
    calc
      ‖x + t • v‖ ≤ ‖x‖ + ‖t • v‖ := norm_add_le _ _
      _ = ‖x‖ + t := by rw [htv]
      _ < R := by
        have hh := mem_closedBall_zero_iff.mp hx.1
        have hh' : t ≤ R / 4 := min_le_right _ _
        linarith
  · change 0 < x 1 + t * v 1
    have hv1 : v 1 = 1 := by simp [v, EuclideanSpace.single]
    rw [hv1, mul_one]
    have a7N : 0 ≤ x 1 := hx.2
    linarith
  · rw [dist_eq_norm, show x - (x + t • v) = -(t • v) by abel, norm_neg, htv]
    exact (min_le_left _ _).trans_lt (half_lt_self he)
private theorem k42 {A : Set aW} (hA : IsPreconnected A)
    {v q : aW → ℂ} (hv : Qc v A) (hq : Qc q A)
    (hne : ∀ z ∈ A, q z ≠ 0) (hsq : ∀ z ∈ A, v z ^ 2 = q z ^ 2) :
    (EqOn v q A) ∨ EqOn v (fun z => -q z) A := by
  have hcont : Qc (fun z => (v z / q z).re) A :=
    continuous_re.comp_continuousOn (hv.div hq hne)
  have ae5 (z : aW) (hz : z ∈ A) :
      v z / q z = 1 ∨ v z / q z = -1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq z hz) with h | h
    · left; rw [h, div_self (hne z hz)]
    · right; rw [h, neg_div, div_self (hne z hz)]
  have hreal (z : aW) (hz : z ∈ A) : (v z / q z).re ≠ 0 := by
    rcases ae5 z hz with h | h <;> simp [h]
  rcases hA.mapsTo_Ioi_or_Iio hcont hreal with h | h
  · left
    intro z hz
    rcases ae5 z hz with he | he
    · exact (div_eq_one_iff_eq (hne z hz)).mp he
    · have hh := h hz
      simp only [mem_Ioi, he, neg_re, one_re] at hh
      linarith
  · right
    intro z hz
    rcases ae5 z hz with he | he
    · have hh := h hz
      simp only [mem_Iio, he, one_re] at hh
      linarith
    · have hh := (div_eq_iff (hne z hz)).mp he
      simpa only [neg_one_mul] using hh
private theorem k43 {R : ℝ} (hR : 0 < R)
    {v d : aW → ℂ}
    (hv : Qc v (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (hd : Qc d (closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}))
    (hsq : ∀ z ∈ ball (0 : aW) R ∩ {z | 0 < z 1}, v z ^ 2 = d z)
    {x : aW} (hx : x ∈ closedBall 0 (R / 2) ∩ {z | 0 ≤ z 1}) :
    ∃ c : ℂ, Tendsto v (𝓝[ball (0 : aW) R ∩ {z | 0 < z 1}] x) (𝓝 c) := by
  let U := ball (0 : aW) R ∩ {z | 0 < z 1}
  let S := closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}
  have hUS : U ⊆ S := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z 1 from hz.2).le⟩
  have hxS : x ∈ S := ⟨closedBall_subset_closedBall (by linarith) hx.1, hx.2⟩
  have hdx : Tendsto d (𝓝[U] x) (𝓝 (d x)) := (hd x hxS).mono_left (nhdsWithin_mono _ hUS)
  by_cases hd0 : d x = 0
  · refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    have hnorm : Tendsto (fun z => Real.sqrt ‖d z‖) (𝓝[U] x) (𝓝 0) := by
      simpa only [hd0, norm_zero, Real.sqrt_zero] using hdx.norm.sqrt
    apply hnorm.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have heq : ‖v z‖ ^ 2 = ‖d z‖ := by rw [← norm_pow, hsq z hz]
    rw [← heq, Real.sqrt_sq (norm_nonneg _)]
  · let q := fun z => Complex.sqrt (d x) * Complex.sqrt (d z / d x)
    have hquot : ContinuousWithinAt (fun z => (d z / d x).re) S x :=
      continuous_re.continuousAt.comp_continuousWithinAt ((hd x hxS).div_const _)
    have iJ : ∀ᶠ z in 𝓝[S] x, 0 < (d z / d x).re :=
      hquot (isOpen_Ioi.mem_nhds (by simp [hd0]))
    obtain ⟨r, hr, hcap⟩ := Metric.mem_nhdsWithin_iff.mp iJ
    let A := ball x r ∩ U
    have hA : IsPreconnected A := by
      exact ((convex_ball x r).inter ((convex_ball (0 : aW) R).inter
        (convex_halfSpace_gt (show IsLinearMap ℝ (fun z : aW => z 1) from
          ⟨fun _ _ => rfl, fun _ _ => rfl⟩) 0))).isPreconnected
    have hq : Qc q A := by
      apply continuousOn_const.mul
      apply Complex.continuousOn_sqrt.comp ((hd.mono (fun z hz => hUS hz.2)).div_const _)
      intro z hz
      exact Or.inl (hcap ⟨hz.1, hUS hz.2⟩)
    have hq2 (z : aW) : q z ^ 2 = d z := by
      dsimp only [q]
      rw [mul_pow, h6b, h6b, mul_div_cancel₀ _ hd0]
    have a7I (z : aW) (hz : z ∈ A) : q z ≠ 0 := by
      intro hzero
      have bV4 : d z = 0 := by simpa only [hzero, zero_pow two_ne_zero] using (hq2 z).symm
      have hh : 0 < (d z / d x).re := hcap ⟨hz.1, hUS hz.2⟩
      simp only [bV4, zero_div, zero_re, lt_self_iff_false] at hh
    have fJL : Tendsto q (𝓝[U] x) (𝓝 (q x)) := by
      apply tendsto_const_nhds.mul
      apply (Complex.continuousAt_sqrt (z := d x / d x) (by simp [hd0])).tendsto.comp
      exact hdx.div_const _
    rcases k42 hA (hv.mono inter_subset_right) hq a7I
        (fun z hz => (hsq z hz.2).trans (hq2 z).symm) with heq | heq
    · refine ⟨q x, fJL.congr' ?_⟩
      filter_upwards [inter_mem_nhdsWithin U (ball_mem_nhds x hr)] with z hz
      exact (heq ⟨hz.2, hz.1⟩).symm
    · refine ⟨-q x, fJL.neg.congr' ?_⟩
      filter_upwards [inter_mem_nhdsWithin U (ball_mem_nhds x hr)] with z hz
      exact (heq ⟨hz.2, hz.1⟩).symm
private theorem k44 {R : ℝ} (hR : 0 < R)
    {v d : aW → ℂ}
    (hv : Qc v (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (hd : Qc d (closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}))
    (hsq : ∀ z ∈ ball (0 : aW) R ∩ {z | 0 < z 1}, v z ^ 2 = d z) :
    ∃ V : aW → ℂ,
      Qc V (closedBall 0 (R / 2) ∩ {z | 0 ≤ z 1}) ∧
      EqOn V v (ball 0 (R / 2) ∩ {z | 0 < z 1}) := by
  let U := ball (0 : aW) R ∩ {z | 0 < z 1}
  refine ⟨extendFrom U v, continuousOn_extendFrom
    (fun x hx => k41 hR hx)
    (fun x hx => k43 hR hv hd hsq hx), ?_⟩
  intro x hx
  exact extendFrom_extends hv x ⟨ball_subset_ball (by linarith) hx.1, hx.2⟩
private theorem k45
    (G : lQ →L[ℝ] lQ →L[ℝ] ℝ)
    (hsymm : ∀ v w, G v w = G w v) (e p q : lQ) (x y : ℝ)
    (ha : G e e ≠ 0)
    (hdiag : G (p + x • e) (p + x • e) = G (q + y • e) (q + y • e))
    (aIE : G (p + x • e) (q + y • e) = 0) :
    let a : ℂ := G e e
    let b : ℂ := (G e p : ℂ) - I * (G e q : ℂ)
    let c : ℂ := (G p p : ℂ) - (G q q : ℂ) - 2 * I * (G p q : ℂ)
    ((x : ℂ) - I * (y : ℂ) + b / a) ^ 2 = (b / a) ^ 2 - c / a := by
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at hdiag aIE
  rw [hsymm p e, hsymm q e] at hdiag
  rw [hsymm p e] at aIE
  let a : ℂ := G e e
  let b : ℂ := (G e p : ℂ) - I * (G e q : ℂ)
  let c : ℂ := (G p p : ℂ) - (G q q : ℂ) - 2 * I * (G p q : ℂ)
  let w : ℂ := (x : ℂ) - I * (y : ℂ)
  have am5 : a * w ^ 2 + 2 * b * w + c = 0 := by
    apply Complex.ext <;> norm_num [a, b, c, w, pow_two, mul_re, mul_im] <;> nlinarith
  have haC : a ≠ 0 := by
    change (G e e : ℂ) ≠ 0
    exact_mod_cast ha
  change (w + b / a) ^ 2 = (b / a) ^ 2 - c / a
  field_simp
  linear_combination a * am5
theorem k46 {R : ℝ} (hR : 0 < R)
    (X : aW → lQ)
    (hX : Qg ℝ 1 X (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (G : aW → lQ →L[ℝ] lQ →L[ℝ] ℝ)
    (hG : Qc G (closedBall 0 R ∩ {z | 0 ≤ z 1}))
    (hsymm : ∀ z ∈ closedBall 0 R ∩ {z | 0 ≤ z 1}, ∀ v w, G z v w = G z w v)
    (hpos : ∀ z ∈ closedBall 0 R ∩ {z | 0 ≤ z 1}, ∀ v : lQ,
      v ≠ 0 → 0 < G z v v)
    (hdiag : ∀ z ∈ ball 0 R ∩ {z | 0 < z 1},
      G z (fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) =
        G z (fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 1))
          (fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 1)))
    (aIE : ∀ z ∈ ball 0 R ∩ {z | 0 < z 1},
      G z (fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) = 0)
    (j : Fin 3) (T : aW → Fin 3 → ℂ)
    (hT : Qc T (closedBall 0 R ∩ {z | 0 ≤ z 1}))
    (hTeq : ∀ z ∈ ball 0 R ∩ {z | 0 < z 1}, ∀ a : Fin 3, a ≠ j →
      T z a = ((fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) a : ℂ) -
        I * ((fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) a : ℂ)) :
    ∃ D : aW → aW →L[ℝ] lQ,
      Qc D (closedBall 0 (R / 2) ∩ {z | 0 ≤ z 1}) ∧
      EqOn D (fderiv ℝ X) (ball 0 (R / 2) ∩ {z | 0 < z 1}) := by
  classical
  let U := ball (0 : aW) R ∩ {z | 0 < z 1}
  let S := closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}
  let K := closedBall (0 : aW) (R / 2) ∩ {z | 0 ≤ z 1}
  let V := ball (0 : aW) (R / 2) ∩ {z | 0 < z 1}
  have hUS : U ⊆ S := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z 1 from hz.2).le⟩
  have hKS : K ⊆ S := fun z hz =>
    ⟨closedBall_subset_closedBall (by linarith) hz.1, hz.2⟩
  have hVU : V ⊆ U := fun z hz => ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  have hU : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
  let e := EuclideanSpace.basisFun (Fin 3) ℝ j
  have he : e ≠ 0 := by
    intro hz
    have hh : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one j
    simp only [hz, norm_zero, zero_ne_one] at hh
  let v := fun z => fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let w := fun z => fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  let p := fun z => (WithLp.toLp 2 fun a : Fin 3 => if a = j then 0 else (T z a).re : lQ)
  let q := fun z => (WithLp.toLp 2 fun a : Fin 3 => if a = j then 0 else -(T z a).im : lQ)
  have hTc (a : Fin 3) : Qc (fun z => T z a) S :=
    (continuous_apply a).comp_continuousOn hT
  have hp : Qc p S := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro a
    by_cases haj : a = j
    · simp only [haj, ite_true]; exact continuousOn_const
    · simp only [haj, ite_false]
      exact continuous_re.comp_continuousOn (hTc a)
  have hq : Qc q S := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro a
    by_cases haj : a = j
    · simp only [haj, ite_true]; exact continuousOn_const
    · simp only [haj, ite_false]
      exact (continuous_im.comp_continuousOn (hTc a)).neg
  have hv : Qc v U :=
    (hX.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hw : Qc w U :=
    (hX.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hvp (z : aW) (hz : z ∈ U) : v z = p z + v z j • e := by
    ext a
    by_cases haj : a = j
    · subst a; simp [p, e, EuclideanSpace.single]
    · have hh : (T z a).re = v z a := by
        simpa [v] using congrArg Complex.re (hTeq z hz a haj)
      simp [p, e, EuclideanSpace.single, haj, hh]
  have hwq (z : aW) (hz : z ∈ U) : w z = q z + w z j • e := by
    ext a
    by_cases haj : a = j
    · subst a; simp [q, e, EuclideanSpace.single]
    · have hh : -(T z a).im = w z a := by
        simpa [w] using congrArg (fun c : ℂ => -c.im) (hTeq z hz a haj)
      simp [q, e, EuclideanSpace.single, haj, hh]
  let a := fun z => (G z e e : ℂ)
  let b := fun z => (G z e (p z) : ℂ) - I * (G z e (q z) : ℂ)
  let c := fun z => (G z (p z) (p z) : ℂ) - (G z (q z) (q z) : ℂ) -
    2 * I * (G z (p z) (q z) : ℂ)
  have ha : Qc a S := continuous_ofReal.comp_continuousOn
    ((hG.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hane (z : aW) (hz : z ∈ S) : a z ≠ 0 := by
    change (G z e e : ℂ) ≠ 0
    exact_mod_cast (ne_of_gt (hpos z hz e he))
  have hb : Qc b S :=
    (continuous_ofReal.comp_continuousOn ((hG.clm_apply continuousOn_const).clm_apply hp)).sub
      (continuousOn_const.mul
        (continuous_ofReal.comp_continuousOn ((hG.clm_apply continuousOn_const).clm_apply hq)))
  have hc : Qc c S :=
    ((continuous_ofReal.comp_continuousOn ((hG.clm_apply hp).clm_apply hp)).sub
      (continuous_ofReal.comp_continuousOn ((hG.clm_apply hq).clm_apply hq))).sub
        (continuousOn_const.mul
          (continuous_ofReal.comp_continuousOn ((hG.clm_apply hp).clm_apply hq)))
  let shift := fun z => b z / a z
  let disc := fun z => shift z ^ 2 - c z / a z
  let root := fun z => (v z j : ℂ) - I * (w z j : ℂ) + shift z
  have hshift : Qc shift S := hb.div ha hane
  have hdisc : Qc disc S := (hshift.pow 2).sub (hc.div ha hane)
  have hroot : Qc root U :=
    ((continuous_ofReal.comp_continuousOn
      ((EuclideanSpace.proj j).continuous.comp_continuousOn hv)).sub
      (continuousOn_const.mul (continuous_ofReal.comp_continuousOn
        ((EuclideanSpace.proj j).continuous.comp_continuousOn hw)))).add (hshift.mono hUS)
  have hsq (z : aW) (hz : z ∈ U) : root z ^ 2 = disc z := by
    have haz : G z e e ≠ 0 := ne_of_gt (hpos z (hUS hz) e he)
    apply k45 (G z) (hsymm z (hUS hz)) e (p z) (q z) (v z j) (w z j) haz
    · rw [← hvp z hz, ← hwq z hz]
      exact hdiag z hz
    · rw [← hvp z hz, ← hwq z hz]
      exact aIE z hz
  obtain ⟨k47, hbar, k48⟩ := k44 hR hroot hdisc hsq
  let W := fun z a => if a = j then k47 z - shift z else T z a
  have hW : Qc W K := continuousOn_pi.mpr fun a => by
    by_cases haj : a = j
    · simp only [W, haj, ite_true]
      exact hbar.sub (hshift.mono hKS)
    · simp only [W, haj, ite_false]
      exact (hTc a).mono hKS
  have aTi (z : aW) (hz : z ∈ V) (a : Fin 3) :
      W z a = (v z a : ℂ) - I * (w z a : ℂ) := by
    by_cases haj : a = j
    · subst a
      simp only [W, ite_true, k48 hz, root, add_sub_cancel_right]
    · exact (if_neg haj).trans (hTeq z (hVU hz) a haj)
  let eMp := fun z => (WithLp.toLp 2 fun a : Fin 3 => (W z a).re : lQ)
  let eMq := fun z => (WithLp.toLp 2 fun a : Fin 3 => -(W z a).im : lQ)
  have k49 : Qc eMp K :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun a => continuous_re.comp_continuousOn
        ((continuous_apply a).comp_continuousOn hW))
  have k5a : Qc eMq K :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun a => (continuous_im.comp_continuousOn
        ((continuous_apply a).comp_continuousOn hW)).neg)
  let D := fun z =>
    ContinuousLinearMap.smulRightL ℝ aW lQ (EuclideanSpace.proj 0) (eMp z) +
      ContinuousLinearMap.smulRightL ℝ aW lQ (EuclideanSpace.proj 1) (eMq z)
  refine ⟨D, ?_, ?_⟩
  · exact ((ContinuousLinearMap.smulRightL ℝ aW lQ
      (EuclideanSpace.proj 0)).continuous.comp_continuousOn k49).add
        ((ContinuousLinearMap.smulRightL ℝ aW lQ
          (EuclideanSpace.proj 1)).continuous.comp_continuousOn k5a)
  · intro z hz
    have cYi : eMp z = v z := by
      ext a
      change (W z a).re = v z a
      rw [aTi z hz a]
      simp
    have gtt : eMq z = w z := by
      ext a
      change -(W z a).im = w z a
      rw [aTi z hz a]
      simp
    ext y a
    have hy : y = y 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        y 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext i
      fin_cases i <;> simp [EuclideanSpace.single]
    change (y 0 • eMp z + y 1 • eMq z) a = (fderiv ℝ X z y) a
    rw [cYi, gtt]
    conv_rhs => rw [hy]
    simp only [map_add, map_smul]
    rfl
end PoincareMT.avb
end
end
section
namespace PoincareMT
private theorem opY (v : lQ) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
theorem t3d
    (G : lQ →L[ℝ] lQ →L[ℝ] ℝ)
    (hsymm : ∀ v w, G v w = G w v) {lower upper : ℝ}
    (jG : 0 < lower) (j4 : 0 ≤ upper)
    (hlo : ∀ z : lQ, lower * ‖z‖ ^ 2 ≤ G z z)
    (hhi : ∀ z : lQ, G z z ≤ upper * ‖z‖ ^ 2)
    (j : Fin 3) (v w : lQ) (hdiag : G v v = G w w) (aIE : G v w = 0) :
    ‖v‖ ^ 2 + ‖w‖ ^ 2 ≤ (2 * upper / lower) *
      ∑ i : Fin 3, if i = j then 0 else v i ^ 2 + w i ^ 2 := by
  classical
  let A := v j ^ 2 + w j ^ 2
  let T := ∑ i : Fin 3, if i = j then 0 else v i ^ 2 + w i ^ 2
  have hA : 0 ≤ A := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdecomp : ‖v‖ ^ 2 + ‖w‖ ^ 2 = A + T := by
    dsimp only [A, T]
    rw [opY, opY]
    fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
  have xg : G v v ≤ upper * T := by
    by_cases hzero : A = 0
    · have hv : ‖v‖ ^ 2 ≤ T := by rw [hzero, zero_add] at hdecomp; nlinarith [sq_nonneg ‖w‖]
      exact (hhi v).trans (mul_le_mul_of_nonneg_left hv j4)
    · have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm hzero)
      let q : lQ := w j • v - v j • w
      have hrev : G w v = 0 := (hsymm w v).trans aIE
      have hq : G q q = A * G v v := by
        dsimp only [q, A]
        simp only [map_sub, map_smul, sub_apply, smul_apply,
          smul_eq_mul, ← hdiag, aIE, hrev]
        ring
      have hqi (i : Fin 3) : q i ^ 2 ≤ A * (if i = j then 0 else v i ^ 2 + w i ^ 2) := by
        change (w j * v i - v j * w i) ^ 2 ≤ _
        by_cases hij : i = j
        · subst i
          simp [mul_comm]
        · rw [if_neg hij]
          dsimp only [A]
          nlinarith [sq_nonneg (v j * v i + w j * w i)]
      have bHB : ‖q‖ ^ 2 ≤ A * T := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc
          _ ≤ ∑ i : Fin 3, A * (if i = j then 0 else v i ^ 2 + w i ^ 2) :=
            Finset.sum_le_sum (fun i _ => hqi i)
          _ = A * T := (Finset.mul_sum _ _ _).symm
      have hh : A * G v v ≤ A * (upper * T) := by
        calc
          _ = G q q := hq.symm
          _ ≤ upper * ‖q‖ ^ 2 := hhi q
          _ ≤ upper * (A * T) := mul_le_mul_of_nonneg_left bHB j4
          _ = _ := by ring
      nlinarith
  have hsum := add_le_add (hlo v) (hlo w)
  rw [← hdiag] at hsum
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ jG).mpr
  change (‖v‖ ^ 2 + ‖w‖ ^ 2) * lower ≤ 2 * upper * T
  nlinarith
end PoincareMT
end
section
open scoped InnerProductSpace Manifold ContDiff
namespace PoincareMT.aqW
variable {S T E : Type*}
  [Qd S] [Qp ℝ S] [Ql S]
  [Qd T] [Qp ℝ T] [Ql T]
  [Qd E] [Qp ℝ E] [Ql E]
theorem tXx [FiniteDimensional ℝ S] [FiniteDimensional ℝ T]
    (A : T →L[ℝ] E) (hA : Function.Injective A) (J : S ≃L[ℝ] T) (v : E) :
    bFp (A.comp (J : S →L[ℝ] T)) v = J.symm (bFp A v) := by
  have hAJ : Function.Injective (A.comp (J : S →L[ℝ] T)) := hA.comp J.injective
  change ((A.comp (J : S →L[ℝ] T)).adjoint.comp
    (A.comp (J : S →L[ℝ] T))).inverse
      ((A.comp (J : S →L[ℝ] T)).adjoint v) = _
  apply (jsN _ hAJ).inverse_apply_eq.mpr
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg (fun w => (J : S →L[ℝ] T).adjoint w)
    ((jsN A hA).self_apply_inverse (A.adjoint v)).symm
noncomputable def jsO (A : S →L[ℝ] E) (G : S →L[ℝ] S →L[ℝ] ℝ) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp G (bFp A) (bFp A) +
    (ContinuousLinearMap.bilinearComp (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
      (ContinuousLinearMap.id ℝ E - A.comp (bFp A))
      (ContinuousLinearMap.id ℝ E - A.comp (bFp A)) : E →L[ℝ] E →L[ℝ] ℝ)
theorem tXy [FiniteDimensional ℝ S] [FiniteDimensional ℝ T]
    (A : T →L[ℝ] E) (hA : Function.Injective A) (J : S ≃L[ℝ] T) :
    eMc A = jsO (A.comp (J : S →L[ℝ] T))
      (ContinuousLinearMap.bilinearComp (innerSL ℝ) (J : S →L[ℝ] T) (J : S →L[ℝ] T)) := by
  have hL (v : E) : J (bFp (A.comp (J : S →L[ℝ] T)) v) =
      bFp A v := by
    rw [tXx A hA J, J.apply_symm_apply]
  ext v w
  change ⟪bFp A v, bFp A w⟫_ℝ +
      ⟪v - A (bFp A v), w - A (bFp A w)⟫_ℝ =
    ⟪J (bFp (A.comp (J : S →L[ℝ] T)) v),
      J (bFp (A.comp (J : S →L[ℝ] T)) w)⟫_ℝ +
      ⟪v - A (J (bFp (A.comp (J : S →L[ℝ] T)) v)),
        w - A (J (bFp (A.comp (J : S →L[ℝ] T)) w))⟫_ℝ
  rw [hL, hL]
theorem tXz [FiniteDimensional ℝ S]
    {d : ℕ} {A : Qa ℝ (Fin d) → S →L[ℝ] E}
    {x : Qa ℝ (Fin d)} (hA : Ja ℝ ∞ A x)
    (hinj : Function.Injective (A x)) :
    Ja ℝ ∞ (fun y => bFp (A y)) x := by
  have hadj : Ja ℝ ∞ (fun y => (A y).adjoint) x :=
    (ContinuousLinearMap.adjoint : (S →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] S)).contDiff.contDiffAt.comp x hA
  have acN := hadj.clm_comp hA
  exact ((jsN (A x) hinj).contDiffAt_map_inverse.comp x acN).clm_comp hadj
theorem tXA [FiniteDimensional ℝ S] [FiniteDimensional ℝ E]
    {d : ℕ} {A : Qa ℝ (Fin d) → S →L[ℝ] E}
    {G : Qa ℝ (Fin d) → S →L[ℝ] S →L[ℝ] ℝ}
    {x : Qa ℝ (Fin d)} (hA : Ja ℝ ∞ A x)
    (hG : Ja ℝ ∞ G x) (hinj : Function.Injective (A x)) :
    Ja ℝ ∞ (fun y => jsO (A y) (G y)) x := by
  have hL := tXz hA hinj
  have hLv (v : E) := hL.clm_apply (contDiffAt_const (c := v))
  have hR (v : E) := (contDiffAt_const (c := v)).sub (hA.clm_apply (hLv v))
  apply contMDiffAt_iff_contDiffAt.mp
  apply bkb
  intro v
  apply bkb
  intro w
  exact (((hG.clm_apply (hLv v)).clm_apply (hLv w)).add
    ((hR v).inner ℝ (hR w))).contMDiffAt
end PoincareMT.aqW
end
section
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT.aqW
theorem tXf {T E : Type*}
    [Qd T] [Qp ℝ T] [FiniteDimensional ℝ T]
    [Qd E] [Qp ℝ E] [Ql E]
    {j : T → E} {a : T} (hj : Ja ℝ ∞ j a)
    (hinj : Function.Injective (fderiv ℝ j a)) :
    ∃ (L : E →L[ℝ] T) (k : T → T), k 0 = a ∧ Ja ℝ ∞ k 0 ∧
      ∀ᶠ y in 𝓝 a, k (L (j y - j a)) = y := by
  let : Ql T := FiniteDimensional.complete ℝ T
  let A := fderiv ℝ j a
  let L := bFp A
  let F (y : T) := L (j y - j a)
  have hF : Ja ℝ ∞ F a :=
    L.contDiff.contDiffAt.comp a (hj.sub contDiffAt_const)
  have hD : Jh F (ContinuousLinearEquiv.refl ℝ T : T →L[ℝ] T) a := by
    have hd := L.hasFDerivAt.comp a
      ((hj.differentiableAt (by simp)).hasFDerivAt.sub_const (j a))
    convert! hd using 1
    ext v
    exact (on1 A hinj v).symm
  have hzero : F a = 0 := by simp [F]
  let k := hF.localInverse hD (by simp)
  refine ⟨L, k, ?_, ?_, ?_⟩
  · simpa only [hzero] using hF.localInverse_apply_image hD (by simp)
  · simpa only [hzero] using hF.to_localInverse hD (by simp)
  · exact (hF.hasStrictFDerivAt' hD (by simp)).eventually_left_inverse
end PoincareMT.aqW
universe u
namespace PoincareMT
variable {M : Type u} [Qh M]
  [Qr (Qa ℝ (Fin 3)) M] [Qw (𝓡 3) ∞ M] {N : ℕ}
theorem jsK (e : M → Qa ℝ (Fin N))
    (he : Jd (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p)) (p : M) :
    ∃ (L : Qa ℝ (Fin N) →L[ℝ] Qa ℝ (Fin 3))
      (P : Qa ℝ (Fin 3) → M),
      P 0 = p ∧ ContMDiffAt (𝓡 3) (𝓡 3) ∞ P 0 ∧
        ∀ᶠ q in 𝓝 p, P (L (e q - e p)) = q := by
  let c := extChartAt (𝓡 3) p
  let a := c p
  have ha : a ∈ c.target := c.map_source (mem_extChartAt_source p)
  have hpa : c.symm a = p := c.left_inv (mem_extChartAt_source p)
  have aad : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm a :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) p).mem_nhds ha)
  have hj : Ja ℝ ∞ (e ∘ c.symm) a :=
    contMDiffAt_iff_contDiffAt.mp (he.contMDiffAt.comp a aad)
  have hA : Function.Injective (fderiv ℝ (e ∘ c.symm) a) := by
    have hleft := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm ha
    have hright := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt ha
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hleft hright
    have hbij := (ContinuousLinearMap.IsInvertible.of_inverse hright hleft).bijective
    rw [← mfderiv_eq_fderiv, mfderiv_comp a (he.contMDiffAt.mdifferentiableAt (by simp))
      (aad.mdifferentiableAt (by simp))]
    exact (hinj _).comp hbij.injective
  obtain ⟨L, k, hk, fdM, gs5⟩ := aqW.tXf hj hA
  refine ⟨L, c.symm ∘ k, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, hk, hpa]
  · have tXg : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm (k 0) := hk ▸ aad
    exact tXg.comp 0 fdM.contMDiffAt
  · have hc : Tendsto c (𝓝 p) (𝓝 a) :=
      (contMDiffAt_extChartAt (n := ∞)).continuousAt
    filter_upwards [hc.eventually gs5,
      (isOpen_extChartAt_source (I := 𝓡 3) p).mem_nhds (mem_extChartAt_source p)]
      with q hq hsource
    have bZr : c.symm (c q) = q := c.left_inv hsource
    simp only [Function.comp_apply, bZr, hpa] at hq
    change c.symm (k (L (e q - e p))) = q
    rw [hq, bZr]
end PoincareMT
end
section
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff
namespace PoincareMT.aKP
variable {E X ι : Type*} [Qd E] [Qk ℝ E]
  [FiniteDimensional ℝ E] [Qq E] [Jc E]
  [Qh X] [T2Space X]
set_option maxHeartbeats 600000 in
theorem t8J (mu : Measure E) [IsAddHaarMeasure mu]
    (K : Set X) (hK : Qn K) (parameter : X → E)
    (apA : Qc parameter K)
    (U : ι → Set E) (W : ι → Set X) (projection : ι → E → E)
    (coordinate : ι → X → E) (reconstruct : ι → E → X)
    (hU : ∀ i, IsOpen (U i)) (hW : ∀ i, IsOpen (W i))
    (aAx : ∀ i, Qg ℝ 1 (projection i) (U i))
    (apV : ∀ i, Qc (coordinate i) (W i))
    (hcover : K ⊆ ⋃ i, W i)
    (lC : ∀ i x, x ∈ K → x ∈ W i →
      coordinate i x ∈ U i ∧ projection i (coordinate i x) = parameter x ∧
        reconstruct i (coordinate i x) = x) :
    ∃ Bad : Set E, mu Bad = 0 ∧ ∀ p ∉ Bad, {x ∈ K | parameter x = p}.Finite := by
  classical
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover W hW hcover
  let Bad := ⋃ i ∈ I, projection i '' {v ∈ U i | (fderiv ℝ (projection i) v).det = 0}
  have cQm : mu Bad = 0 := by
    apply (measure_biUnion_null_iff I.countable_toSet).mpr
    intro i _
    exact (t8q mu (projection i) (U i) (hU i)
      (aAx i)).1
  refine ⟨Bad, cQm, ?_⟩
  intro p hp
  have hclosed : IsClosed {x ∈ K | parameter x = p} :=
    hK.isClosed.isClosed_eq apA continuousOn_const
  apply (hK.of_isClosed_subset hclosed (fun _ hx => hx.1)).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hI hx.1)
  obtain ⟨hxu, hxp, hxr⟩ := lC i x hx.1 hxi
  have hdet : (fderiv ℝ (projection i) (coordinate i x)).det ≠ 0 := by
    intro hzero
    apply hp
    exact mem_iUnion₂.mpr ⟨i, hi, coordinate i x, ⟨hxu, hzero⟩, hxp.trans hx.2⟩
  obtain ⟨e, hxe, he⟩ := or7 (projection i) (coordinate i x)
    ((aAx i).contDiffAt ((hU i).mem_nhds hxu)) hdet
  let V := W i ∩ coordinate i ⁻¹' e.source
  have hV : IsOpen V := (apV i).isOpen_inter_preimage (hW i) e.open_source
  refine ⟨V, hV, subset_antisymm ?_ (singleton_subset_iff.mpr ⟨⟨hxi, hxe⟩, hx⟩)⟩
  intro y hy
  obtain ⟨_hyu, hyp, hyr⟩ := lC i y hy.2.1 hy.1.1
  have heq : coordinate i y = coordinate i x := by
    apply e.injOn hy.1.2 hxe
    rw [he]
    exact (hyp.trans hy.2.2).trans (hxp.trans hx.2).symm
  exact mem_singleton_iff.mpr (hyr.symm.trans ((congrArg (reconstruct i) heq).trans hxr))
end PoincareMT.aKP
end
end
section
open AddCircle MeasureTheory
open scoped ENNReal
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
theorem hY6 (f f1 : C(Qj L, ℂ))
    (hf : ∀ x : ℝ, Qm (fun y : ℝ => f (y : Qj L)) (f1 (x : Qj L)) x)
    (n : ℤ) :
    fourierCoeff f1 n = Complex.I * ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) *
      fourierCoeff f n := by
  have hcoeff (g : C(Qj L, ℂ)) :
      fourierCoeffOn (Fact.out : 0 < L) (fun x : ℝ => g (x : Qj L)) n =
        fourierCoeff g n := by
    rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral g n 0]
    simp only [fourier_coe_apply, sub_zero, zero_add]
  have hb : f (L : Qj L) = f (0 : Qj L) := by
    rw [AddCircle.coe_period]
  have h := k0v (Fact.out : 0 < L) hf
    (f1.continuous.comp (AddCircle.continuous_mk' L)) hb n
  simpa only [hcoeff, sub_zero] using h
theorem ojo (f f1 : C(Qj L, ℂ))
    (hf : ∀ x : ℝ, Qm (fun y : ℝ => f (y : Qj L)) (f1 (x : Qj L)) x) :
    HasSum (fun n : ℤ => ‖(Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ) *
      fourierCoeff f n‖ ^ 2)
      ((∫ x : Qj L, ‖f x‖ ^ 2 ∂haarAddCircle) +
        ∫ x : Qj L, ‖f1 x‖ ^ 2 ∂haarAddCircle) := by
  have hs (g : C(Qj L, ℂ)) : HasSum (fun n : ℤ => ‖fourierCoeff g n‖ ^ 2)
      (∫ x : Qj L, ‖g x‖ ^ 2 ∂haarAddCircle) := by
    have hae := ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℂ) g
    have hi : (∫ x : Qj L, ‖ContinuousMap.toLp 2 haarAddCircle ℂ g x‖ ^ 2 ∂haarAddCircle) =
        ∫ x : Qj L, ‖g x‖ ^ 2 ∂haarAddCircle := by
      apply integral_congr_ae
      filter_upwards [hae] with x hx
      rw [hx]
    simpa only [fourierCoeff_congr_ae hae, hi] using
      hasSum_sq_fourierCoeff (ContinuousMap.toLp 2 haarAddCircle ℂ g)
  have hterm (n : ℤ) :
      ‖(Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ) * fourierCoeff f n‖ ^ 2 =
        ‖fourierCoeff f n‖ ^ 2 + ‖fourierCoeff f1 n‖ ^ 2 := by
    rw [hY6 f f1 hf]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, sq_abs,
      Real.sq_sqrt (by positivity : 0 ≤ 1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)]
    ring
  simpa only [hterm] using (hs f).add (hs f1)
noncomputable def bxS (f f1 : C(Qj L, ℂ))
    (hf : ∀ x : ℝ, Qm (fun y : ℝ => f (y : Qj L)) (f1 (x : Qj L)) x) :
    lp (fun _ : ℤ => ℂ) 2 :=
  ⟨fun n => (Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ) * fourierCoeff f n, by
    change Memℓp (fun n : ℤ =>
      (Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ) * fourierCoeff f n) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simpa using (ojo f f1 hf).summable⟩
theorem gsc (f f1 : C(Qj L, ℂ))
    (hf : ∀ x : ℝ, Qm (fun y : ℝ => f (y : Qj L)) (f1 (x : Qj L)) x) :
    ‖bxS f f1 hf‖ ^ 2 =
      (∫ x : Qj L, ‖f x‖ ^ 2 ∂haarAddCircle) +
        ∫ x : Qj L, ‖f1 x‖ ^ 2 ∂haarAddCircle := by
  have hs : HasSum (fun n : ℤ => ‖bxS f f1 hf n‖ ^ 2)
      (‖bxS f f1 hf‖ ^ 2) := by
    simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal)
      (bxS f f1 hf)
  exact hs.unique (ojo f f1 hf)
theorem dO2 (f f1 : C(Qj L, ℂ))
    (hf : ∀ x : ℝ, Qm (fun y : ℝ => f (y : Qj L)) (f1 (x : Qj L)) x) :
    aAw (L := L) 0 0 (by omega) (bxS f f1 hf) = f := by
  apply oid
  intro n
  have hr : (Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by positivity :
      0 < 1 + (2 * Real.pi * (n : ℝ) / L) ^ 2))
  change aXX L 0 0 n *
    ((Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ) * fourierCoeff f n) = _
  simp only [aXX, pow_zero, zero_add, pow_one, one_div]
  rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
end PoincareMT.u9
end
section
namespace PoincareMT.u9
variable {L : ℝ}
theorem ojq {j : ℕ} (hj : j ≤ 1) (n : ℤ) :
    ‖aXX L 0 j n‖ ≤ 1 := by
  let ω : ℝ := 2 * Real.pi * (n : ℝ) / L
  let ρ : ℝ := Real.sqrt (1 + ω ^ 2)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have gsh : ρ ^ 2 = 1 + ω ^ 2 := Real.sq_sqrt (by positivity)
  have hρ1 : 1 ≤ ρ := by nlinarith [sq_nonneg ω]
  have aLe : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ1
  have hω : |ω| ≤ ρ := by nlinarith [sq_abs ω, abs_nonneg ω]
  have hpow : |ω| ^ j ≤ ρ := by
    have h := (pow_le_pow_left₀ (abs_nonneg ω) hω j).trans
      (pow_le_pow_right₀ hρ1 hj)
    simpa only [pow_one] using h
  change ‖(Complex.I * (ω : ℂ)) ^ j / (ρ : ℂ) ^ (0 + 1)‖ ≤ 1
  simp only [zero_add, pow_one, norm_div, norm_pow, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
  exact (div_le_one aLe).mpr hpow
noncomputable def czt (j : ℕ) (hj : j ≤ 1) :
    lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2 :=
  lp.mapCLM 2 (fun n : ℤ => ContinuousLinearMap.mul ℂ ℂ
    (aXX L 0 j n)) zero_le_one (fun n => by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z
      change ‖aXX L 0 j n * z‖ ≤ 1 * ‖z‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ojq hj n) (norm_nonneg z))
variable [Fact (0 < L)]
theorem jp9 (j : ℕ) (hj : j ≤ 1)
    (u : lp (fun _ : ℤ => ℂ) 2) :
    ‖czt (L := L) j hj u‖ ≤ ‖u‖ ∧
      aAw (L := L) 0 0 (by omega)
        (czt (L := L) j hj u) =
      aAw (L := L) 1 j hj u := by
  constructor
  · apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    intro n
    change ‖aXX L 0 j n * u n‖ ≤ ‖u n‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ojq hj n)
  · have hc (n : ℤ) : aXX L 0 0 n *
        czt (L := L) j hj u n =
        aXX L 1 j n * u n := by
      change aXX L 0 0 n *
        (aXX L 0 j n * u n) = _
      simp only [aXX, pow_zero, zero_add, pow_one, div_eq_mul_inv]
      ring
    have hs := dlU (L := L)
      ⟨aXX L 0 0, (dzk (by omega)).2⟩
      (czt (L := L) j hj u)
    change HasSum (fun n : ℤ => (aXX L 0 0 n *
      czt (L := L) j hj u n) • fourier n)
      (aAw (L := L) 0 0 (by omega)
        (czt (L := L) j hj u)) at hs
    simp_rw [hc] at hs
    exact hs.unique (dlU (L := L)
      ⟨aXX L 1 j, (dzk hj).2⟩ u)
end PoincareMT.u9
end
section
open AddCircle Filter
open scoped Topology ENNReal
namespace PoincareMT.u9
variable {L : ℝ}
noncomputable def bIi (a : ℝ) :
    lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2 :=
  lp.mapCLM 2 (fun n : ℤ => ContinuousLinearMap.mul ℂ ℂ
    (fourier n (-(a : Qj L)))) zero_le_one (fun n => by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z
      change ‖fourier n (-(a : Qj L)) * z‖ ≤ 1 * ‖z‖
      rw [norm_mul, fourier_apply, Circle.norm_coe])
theorem kYp (a : ℝ) (u : lp (fun _ : ℤ => ℂ) 2) :
    (∀ n : ℤ, bIi (L := L) a u n =
      fourier n (-(a : Qj L)) * u n) ∧
      ‖bIi (L := L) a u‖ = ‖u‖ := by
  have hn (n : ℤ) : ‖bIi (L := L) a u n‖ = ‖u n‖ := by
    change ‖fourier n (-(a : Qj L)) * u n‖ = ‖u n‖
    rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
  refine ⟨fun _ => rfl, le_antisymm ?_ ?_⟩
  · exact lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0) (fun n => (hn n).le)
  · exact lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0) (fun n => (hn n).symm.le)
theorem tIm :
    bIi (L := L) 0 = ContinuousLinearMap.id ℂ _ ∧
      ∀ a b : ℝ, bIi (L := L) (a + b) =
        (bIi (L := L) a).comp
          (bIi (L := L) b) := by
  constructor
  · ext u n
    change fourier n (-(0 : Qj L)) * u n = u n
    rw [neg_zero, fourier_eval_zero, one_mul]
  · intro a b
    ext u n
    change fourier n (-((a + b : ℝ) : Qj L)) * u n =
      fourier n (-(a : Qj L)) * (fourier n (-(b : Qj L)) * u n)
    simp_rw [AddCircle.coe_add, neg_add, fourier_apply, zsmul_add,
      toCircle_add, Circle.coe_mul]
    ring
theorem tGV :
    Qi (fun p : ℝ × lp (fun _ : ℤ => ℂ) 2 =>
      bIi (L := L) p.1 p.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1
  · intro a
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm, ← map_sub, (kYp a (u - v)).2,
      NNReal.coe_one, one_mul, dist_eq_norm]
  · intro u
    apply continuous_iff_continuousAt.mpr
    intro a0
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hu : Summable (fun n : ℤ => ‖u n‖ ^ 2) := by
      simpa using (lp.memℓp u).summable (by norm_num : 0 < (2 : ENNReal).toReal)
    have hp (a : ℝ) (n : ℤ) : ‖fourier n (-(a : Qj L))‖ = 1 := by
      rw [fourier_apply, Circle.norm_coe]
    have hconv : Tendsto (fun a : ℝ => ∑' n : ℤ,
        ‖(fourier n (-(a : Qj L)) - fourier n (-(a0 : Qj L))) * u n‖ ^ 2)
        (𝓝 a0) (𝓝 (∑' _n : ℤ, (0 : ℝ))) := by
      apply tendsto_tsum_of_dominated_convergence (hu.mul_left 4)
      · intro n
        have hc : Qi (fun a : ℝ =>
            ‖(fourier n (-(a : Qj L)) - fourier n (-(a0 : Qj L))) * u n‖ ^ 2) :=
          ((((fourier n).continuous.comp (AddCircle.continuous_mk' L).neg).sub
            continuous_const).mul continuous_const).norm.pow 2
        simpa using hc.continuousAt.tendsto (x := a0)
      · apply Eventually.of_forall
        intro a n
        have hd : ‖fourier n (-(a : Qj L)) -
            fourier n (-(a0 : Qj L))‖ ≤ 2 := by
          simpa only [hp, one_add_one_eq_two] using
            norm_sub_le (fourier n (-(a : AddCircle L)))
              (fourier n (-(a0 : Qj L)))
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        calc
          _ ≤ 2 ^ 2 * ‖u n‖ ^ 2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hd 2) (sq_nonneg _)
          _ = 4 * ‖u n‖ ^ 2 := by norm_num
    have hnorm (a : ℝ) :
        ‖bIi (L := L) a u - bIi (L := L) a0 u‖ ^ 2 =
          ∑' n : ℤ, ‖(fourier n (-(a : Qj L)) -
            fourier n (-(a0 : Qj L))) * u n‖ ^ 2 := by
      calc
        _ = ∑' n : ℤ, ‖(bIi (L := L) a u -
            bIi (L := L) a0 u) n‖ ^ 2 := by
          simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal)
            (bIi (L := L) a u - bIi (L := L) a0 u)
        _ = _ := by
          congr 1
          funext n
          change ‖fourier n (-(a : Qj L)) * u n -
            fourier n (-(a0 : Qj L)) * u n‖ ^ 2 = _
          rw [sub_mul]
    simp only [tsum_zero] at hconv
    have yT := Real.continuous_sqrt.continuousAt.tendsto.comp hconv
    simpa only [Function.comp_def, ← hnorm, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_zero] using yT
variable [Fact (0 < L)]
theorem tMY
    (w u : lp (fun _ : ℤ => ℂ) 2) (a : ℝ) :
    b9U (L := L) w (bIi (L := L) a u) =
      aAv a (b9U w u) := by
  let A := (aAv (L := L) (E := ℂ) a).toContinuousLinearEquiv.toContinuousLinearMap
  have hs := A.hasSum (dlU (L := L) w u)
  have hterm (n : ℤ) : A ((w n * u n) • fourier n) =
      (w n * bIi (L := L) a u n) • fourier n := by
    ext x
    change (w n * u n) * fourier n (x - (a : Qj L)) =
      (w n * (fourier n (-(a : Qj L)) * u n)) * fourier n x
    simp_rw [sub_eq_add_neg, fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]
    ring
  simp_rw [hterm] at hs
  exact (dlU w (bIi (L := L) a u)).unique hs
theorem fIc (k j : ℕ) (hj : j ≤ k)
    (u : lp (fun _ : ℤ => ℂ) 2) (a : ℝ) :
    aAw (L := L) k j hj (bIi (L := L) a u) =
      aAv a (aAw (L := L) k j hj u) :=
  tMY
    ⟨aXX L k j, (dzk hj).2⟩ u a
end PoincareMT.u9
end
section
open Filter Set
open scoped ContDiff Topology RealInnerProductSpace
namespace PoincareMT.u9
variable {E : Type*} [Qd E] [Qp ℝ E] [Ql E]
theorem oiH {r : ℝ → E} (hr : Qe ℝ ∞ r)
    {m M B rho eps : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hB : 0 ≤ B) (jD : 0 < rho) (oQ : 0 < eps)
    (jG : ∀ s, m ≤ ‖deriv r s‖) (j4 : ∀ s, ‖deriv r s‖ ≤ M)
    (kJ : ∀ s, ‖deriv (deriv r) s‖ ≤ B)
    (cQ : 2 * B * (eps + M * rho) ≤ m ^ 2)
    (aby : 4 * eps * M ≤ m ^ 2 * rho)
    {c : ℝ → E} (hc : Qe ℝ 2 c) {eta : ℝ} (jh : 0 ≤ eta)
    (adx : 2 * M * (eta + B * rho) ≤ m ^ 2)
    (lZ : ∀ x, ‖c x - r x‖ < eps)
    (fO : ∀ x, ‖deriv c x - deriv r x‖ ≤ eta) (x : ℝ) :
    let f : ℝ → ℝ := fun s => bFd r rho eps (s, c s)
    let y := f x
    Qm f (⟪deriv c x, deriv r y⟫ /
      (‖deriv r y‖ ^ 2 - ⟪c x - r y, deriv (deriv r) y⟫)) x ∧ 0 < deriv f x := by
  let pi := bFd r rho eps
  let f : ℝ → ℝ := fun s => pi (s, c s)
  let y := f x
  let D := ‖deriv r y‖ ^ 2 - ⟪c x - r y, deriv (deriv r) y⟫
  obtain ⟨hpi, hpid⟩ := gr3 hr hm hM hB jD oQ
    jG j4 kJ cQ aby (x, c x) (lZ x)
  have hpair : Qm (fun s => (s, c s)) (1, deriv c x) x :=
    (hasDerivAt_id x).prodMk (hc.differentiable (by norm_num) x).hasDerivAt
  have hdf : Qm f (⟪deriv c x, deriv r y⟫ / D) x := by
    have hd := (hpi.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x hpair
    rw [hpid (1, deriv c x)] at hd
    exact hd
  have hy := (kZ3 hr hm hM hB jD oQ
    jG j4 kJ cQ aby).1 (x, c x) (lZ x)
  have ko : y ∈ Icc (x - rho) (x + rho) := by
    have habs : |y - x| < rho := hy.1
    exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
  have hD : 0 < D := lt_of_lt_of_le (by positivity)
    (h0w hr hm hM hB jD oQ jG j4
      kJ cQ (lZ x) ko)
  have zO : ‖deriv r y - deriv r x‖ ≤ B * |y - x| := by
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun s _ => ((contDiff_infty_iff_deriv.mp hr).2.differentiable (by simp) s))
        (fun s _ => kJ s) (mem_univ x) (mem_univ y)
  have hdist : ‖deriv c x - deriv r y‖ ≤ eta + B * rho := calc
    _ ≤ ‖deriv c x - deriv r x‖ + ‖deriv r x - deriv r y‖ := by
      simpa only [dist_eq_norm] using dist_triangle (deriv c x) (deriv r x) (deriv r y)
    _ = ‖deriv c x - deriv r x‖ + ‖deriv r y - deriv r x‖ := by
      rw [norm_sub_rev (deriv r x) (deriv r y)]
    _ ≤ eta + B * rho := add_le_add (fO x)
      (zO.trans (mul_le_mul_of_nonneg_left (show |y - x| ≤ rho from hy.1.le) hB))
  have hinner : |⟪deriv c x - deriv r y, deriv r y⟫| ≤ (eta + B * rho) * M :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hdist (j4 y) (norm_nonneg _) (by positivity))
  have aek : m ^ 2 ≤ ‖deriv r y‖ ^ 2 := by
    nlinarith [jG y, norm_nonneg (deriv r y)]
  have hnum : 0 < ⟪deriv c x, deriv r y⟫ := by
    have hlo := (abs_le.mp hinner).1
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hlo
    nlinarith [sq_pos_of_pos hm]
  exact ⟨hdf, hdf.deriv.symm ▸ div_pos hnum hD⟩
theorem tKS {r : ℝ → E} (hr : Qe ℝ ∞ r)
    {m M B rho eps : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hB : 0 ≤ B) (jD : 0 < rho) (oQ : 0 < eps)
    (jG : ∀ s, m ≤ ‖deriv r s‖) (j4 : ∀ s, ‖deriv r s‖ ≤ M)
    (kJ : ∀ s, ‖deriv (deriv r) s‖ ≤ B)
    (cQ : 2 * B * (eps + M * rho) ≤ m ^ 2)
    (aby : 4 * eps * M ≤ m ^ 2 * rho)
    {c : ℝ → E} (hc : Qe ℝ 2 c) {eta : ℝ} (jh : 0 ≤ eta)
    (adx : 2 * M * (eta + B * rho) ≤ m ^ 2)
    (lZ : ∀ x, ‖c x - r x‖ < eps)
    (fO : ∀ x, ‖deriv c x - deriv r x‖ ≤ eta)
    {P : ℝ} (hP : 0 < P) (b5d : Function.Periodic r P)
    (h08 : Function.Periodic c P) :
    ∃ phi : ℝ ≃o ℝ,
      (∀ x, phi x = bFd r rho eps (x, c x)) ∧
      Qe ℝ 2 (phi : ℝ → ℝ) ∧ Qe ℝ 2 (phi.symm : ℝ → ℝ) ∧
      (∀ x, |phi x - x| < rho) ∧ (∀ x, 0 < deriv phi x) ∧
      (∀ y, Qm phi.symm ((deriv phi (phi.symm y))⁻¹) y ∧
        0 < deriv phi.symm y) ∧
      (∀ x, phi (x + P) = phi x + P) ∧
      (∀ y, phi.symm (y + P) = phi.symm y + P) ∧
      let U : ℝ → E := fun y => c (phi.symm y) - r y
      Qe ℝ 2 U ∧ Function.Periodic U P ∧
      (∀ y, ⟪U y, deriv r y⟫ = 0) ∧ ∀ x, c x = r (phi x) + U (phi x) := by
  let f : ℝ → ℝ := fun x => bFd r rho eps (x, c x)
  have hspec := kZ3 hr hm hM hB jD oQ
    jG j4 kJ cQ aby
  have ko (x : ℝ) : |f x - x| < rho := (hspec.1 (x, c x) (lZ x)).1
  have hf : Qe ℝ 2 f := contDiff_iff_contDiffAt.mpr fun x => by
    have hpi := (gr3 hr hm hM hB jD oQ
      jG j4 kJ cQ aby (x, c x) (lZ x)).1
    exact (hpi.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp x
      (contDiffAt_id.prodMk hc.contDiffAt)
  have hd (x : ℝ) : Qm f (deriv f x) x :=
    (hf.differentiable (by norm_num) x).hasDerivAt
  have hpos (x : ℝ) : 0 < deriv f x :=
    (oiH hr hm hM hB jD oQ jG j4 kJ cQ
      aby hc jh adx lZ fO x).2
  have hmono : StrictMono f := strictMono_of_hasDerivAt_pos hd hpos
  have hsurj : Function.Surjective f := by
    intro z
    have hl := (abs_lt.mp (ko (z - rho - 1))).2
    have hu := (abs_lt.mp (ko (z + rho + 1))).1
    obtain ⟨x, _hx, heq⟩ := intermediate_value_Icc
      (show z - rho - 1 ≤ z + rho + 1 by linarith) hf.continuous.continuousOn
      (show z ∈ Icc (f (z - rho - 1)) (f (z + rho + 1)) from
        ⟨by linarith, by linarith⟩)
    exact ⟨x, heq⟩
  let phi : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective f hmono hsurj
  have jqE : Qe ℝ 2 (phi.symm : ℝ → ℝ) :=
    phi.toHomeomorph.contDiff_symm_deriv (fun x => (hpos x).ne') hd hf
  have hinv (y : ℝ) : Qm phi.symm ((deriv phi (phi.symm y))⁻¹) y :=
    (hd (phi.symm y)).of_local_left_inverse phi.symm.toHomeomorph.continuous.continuousAt
      (hpos _).ne' (Eventually.of_forall phi.apply_symm_apply)
  have hshift (x : ℝ) : phi (x + P) = phi x + P := by
    change bFd r rho eps (x + P, c (x + P)) =
      bFd r rho eps (x, c x) + P
    rw [h08 x]
    exact hspec.2.2 P hP b5d x (c x)
  have oiI (y : ℝ) : phi.symm (y + P) = phi.symm y + P := by
    apply phi.injective
    rw [phi.apply_symm_apply, hshift, phi.apply_symm_apply]
  refine ⟨phi, fun _ => rfl, hf, jqE, ko, hpos, ?_, hshift, oiI, ?_⟩
  · intro y
    exact ⟨hinv y, (hinv y).deriv.symm ▸ inv_pos.mpr (hpos (phi.symm y))⟩
  · refine ⟨(hc.comp jqE).sub
      (hr.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)), ?_, ?_, ?_⟩
    · intro y
      simp only [oiI, h08 (phi.symm y), b5d y]
    · intro y
      have hroot := (hspec.1 (phi.symm y, c (phi.symm y)) (lZ (phi.symm y))).2
      change ⟪c (phi.symm y) - r (phi (phi.symm y)), deriv r (phi (phi.symm y))⟫ = 0 at hroot
      simpa only [phi.apply_symm_apply] using hroot
    · intro x
      change c x = r (phi x) + (c (phi.symm (phi x)) - r (phi x))
      rw [phi.symm_apply_apply]
      abel
end PoincareMT.u9
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold
theorem sp3
    {n : Nat} {M : Type*} [Qh M]
    [Qr (Qa Real (Fin n)) M] [Qw (𝓡 n) ∞ M]
    {h : M -> Real} (hh : Jd (𝓡 n) 𝓘(Real, Real) ∞ h)
    {K : Set M} {p q : M} (hmin : IsMinOn h K p) (hmax : IsMaxOn h K q)
    (hreg : ∀ x ∈ K, mfderiv (𝓡 n) 𝓘(Real, Real) h x ≠ 0) :
    ∀ x ∈ interior K, h p < h x ∧ h x < h q := by
  intro x hx
  have hxK := interior_subset hx
  have hnhds := mem_interior_iff_mem_nhds.mp hx
  constructor
  · apply lt_of_le_of_ne (hmin hxK)
    intro heq
    have kGb : IsMinOn h K x := by intro y hy; rw [← heq]; exact hmin hy
    exact hreg x hxK (b8N hh (kGb.isLocalMin hnhds))
  · apply lt_of_le_of_ne (hmax hxK)
    intro heq
    have kGc : IsMaxOn h K x := by intro y hy; rw [heq]; exact hmax hy
    have hn := b8N hh.neg (kGc.isLocalMax hnhds).neg
    change mfderiv (𝓡 n) 𝓘(Real, Real) (-h) x = 0 at hn
    exact hreg x hxK (by simpa only [mfderiv_neg, neg_eq_zero] using hn)
theorem sp4
    {n : Nat} {M : Type*} [Qh M]
    [Qr (Qa Real (Fin n)) M] [Qw (𝓡 n) ∞ M]
    {h : M -> Real} (hh : Jd (𝓡 n) 𝓘(Real, Real) ∞ h)
    {K : Set M} (hK : Qn K) (hne : K.Nonempty)
    (hreg : ∀ p ∈ K, mfderiv (𝓡 n) 𝓘(Real, Real) h p ≠ 0) :
    ∃ p ∈ frontier K, ∃ q ∈ frontier K, IsMinOn h K p ∧ IsMaxOn h K q := by
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hh.continuous.continuousOn
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hne hh.continuous.continuousOn
  refine ⟨p, ⟨subset_closure hp, ?_⟩, q, ⟨subset_closure hq, ?_⟩, hmin, hmax⟩
  · intro hpi
    exact hreg p hp (b8N hh
      (hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hpi)))
  · intro hqi
    have hn := b8N hh.neg
      (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hqi)).neg
    change mfderiv (𝓡 n) 𝓘(Real, Real) (-h) q = 0 at hn
    exact hreg q hq (by simpa only [mfderiv_neg, neg_eq_zero] using hn)
theorem sp5
    {n : Nat} {M : Type*} [Qh M]
    [Qr (Qa Real (Fin n)) M] [Qw (𝓡 n) ∞ M]
    [CompactSpace M] [Nontrivial M]
    {h : M -> Real} (hh : Jd (𝓡 n) 𝓘(Real, Real) ∞ h) :
    ∃ p q : M, p ≠ q ∧ mfderiv (𝓡 n) 𝓘(Real, Real) h p = 0 ∧
      mfderiv (𝓡 n) 𝓘(Real, Real) h q = 0 := by
  obtain ⟨p, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hh.continuous.continuousOn
  obtain ⟨q, _, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hh.continuous.continuousOn
  have hp := b8N hh (hmin.isLocalMin univ_mem)
  have hq : mfderiv (𝓡 n) 𝓘(Real, Real) h q = 0 := by
    have hneg := b8N hh.neg (hmax.isLocalMax univ_mem).neg
    change mfderiv (𝓡 n) 𝓘(Real, Real) (-h) q = 0 at hneg
    simpa only [mfderiv_neg, neg_eq_zero] using hneg
  by_cases hpq : p = q
  · have hconstant : h = fun _ => h p := by
      funext x
      exact (hpq ▸ hmax (mem_univ x)).antisymm (hmin (mem_univ x))
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    refine ⟨x, y, hxy, ?_, ?_⟩ <;> rw [hconstant] <;> exact mfderiv_const
  · exact ⟨p, q, hpq, hp, hq⟩
end Poincare.Geometry.Manifold
end
end
section
set_option autoImplicit true
noncomputable section
open scoped ContDiff Manifold
namespace Poincare.Geometry.Manifold
def g59
    {n : ℕ} {S : Type*} [Qh S] [T2Space S]
    [Qr (Qa ℝ (Fin (n + 2))) S]
    [CompactSpace S] [ConnectedSpace S]
    (f : S → Metric.sphere (0 : Qa ℝ (Fin ((n + 2) + 1))) 1)
    (hf : IsLocalDiffeomorph (𝓡 (n + 2)) (𝓡 (n + 2)) ∞ f) :
    Diffeomorph (𝓡 (n + 2)) (𝓡 (n + 2)) S
      (Metric.sphere (0 : Qa ℝ (Fin ((n + 2) + 1))) 1) ∞ := by
  let : SimplyConnectedSpace
      (Metric.sphere (0 : Qa ℝ (Fin ((n + 2) + 1))) 1) :=
    Poincare.Topology.eG2 (by omega)
  let : LocallyPathConnectedSpace
      (Metric.sphere (0 : Qa ℝ (Fin ((n + 2) + 1))) 1) :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin (n + 2))) _
  exact hf.diffeomorphOfBijective
    (Poincare.Topology.d2q
      (isLocalHomeomorph_iff_isCoveringMap.mp hf.isLocalHomeomorph))
end Poincare.Geometry.Manifold
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold
theorem nL7
    {E F : Type*}
    [Qd E] [Qk Real E] [Ql E]
    [Qd F] [Qk Real F] [Ql F]
    {M N : Type*} [Qh M] [Qh N]
    [Qr E M] [Qr F N]
    [CompactSpace M] [Nonempty M] [ConnectedSpace N] [T2Space N]
    {f : M -> N} (hf : Jd 𝓘(Real, E) 𝓘(Real, F) ∞ f)
    (hbij : ∀ x, Function.Bijective (mfderiv 𝓘(Real, E) 𝓘(Real, F) f x)) :
    Function.Surjective f := by
  have hopen : IsOpenMap f := IsOpenMap.of_nhds_le fun x =>
    (fCp (hf x) (hbij x)).ge
  have hclopen : IsClopen (range f) :=
    ⟨(isCompact_range hf.continuous).isClosed, hopen.isOpen_range⟩
  exact range_eq_univ.mp (hclopen.eq_univ (range_nonempty f))
end Poincare.Geometry.Manifold
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold.aEk
variable {m k : ℕ} {E : Type*} [Qd E] [Qk ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = m + k)]
  {M : Type*} [Qh M] [Qr E M] [Qw 𝓘(ℝ, E) ∞ M]
  {f : M → Fin k → ℝ}
  (hf : Jd 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ f) (c : Fin k → ℝ)
  (hreg : ∀ x : M, f x = c → Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x))
def djx (z : (f ⁻¹' {c} : Set M)) :
    Qo (f ⁻¹' {c} : Set M) (Qa ℝ (Fin m)) :=
  bZs f c (c65 (m := m) hf z (hreg z z.2))
    (fun _ hy => sqq hf z (hreg z z.2) hy) z
theorem nMm (z : (f ⁻¹' {c} : Set M)) :
    z ∈ (djx (m := m) hf c hreg z).source :=
  kGf hf z (hreg z z.2)
@[simp] theorem nMq (z w : (f ⁻¹' {c} : Set M)) :
    djx (m := m) hf c hreg z w =
      (c65 (m := m) hf z (hreg z z.2) w).2 := rfl
theorem jeg (z : (f ⁻¹' {c} : Set M))
    {y : Qa ℝ (Fin m)} (hy : y ∈ (djx (m := m) hf c hreg z).target) :
    ((djx (m := m) hf c hreg z).symm y : M) =
      (c65 (m := m) hf z (hreg z z.2)).symm (c, y) :=
  sqr f c _ _ z hy
@[reducible] def d2s :
    Qr (Qa ℝ (Fin m)) (f ⁻¹' {c} : Set M) where
  atlas := ⋃ z : (f ⁻¹' {c} : Set M), {djx (m := m) hf c hreg z}
  chartAt := djx (m := m) hf c hreg
  mem_chart_source := nMm hf c hreg
  chart_mem_atlas z := mem_iUnion.mpr ⟨z, rfl⟩
theorem sqs (z w : (f ⁻¹' {c} : Set M)) :
    Qg ℝ ∞
      ((djx (m := m) hf c hreg z).symm.trans (djx (m := m) hf c hreg w))
      ((djx (m := m) hf c hreg z).symm.trans (djx (m := m) hf c hreg w)).source := by
  intro y hy
  let e := c65 (m := m) hf z (hreg z z.2)
  let e' := c65 (m := m) hf w (hreg w w.2)
  have hyT : (c, y) ∈ e.target := hy.1
  have hyS : e.symm (c, y) ∈ e'.source := by
    have h := hy.2
    change ((djx (m := m) hf c hreg z).symm y : M) ∈ e'.source at h
    rwa [jeg hf c hreg z hy.1] at h
  have hpair : ContMDiffAt (𝓡 m)
      𝓘(ℝ, (Fin k → ℝ) × Qa ℝ (Fin m)) ∞ (fun v => (c, v)) y :=
    (contDiff_const.prodMk contDiff_id).contDiffAt.contMDiffAt
  have hinv := (nMn hf z (hreg z z.2)).contMDiffAt
    (e.open_target.mem_nhds hyT)
  have yI := (kGe hf w (hreg w w.2)).contMDiffAt
    (e'.open_source.mem_nhds hyS)
  have hcomp : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (fun v => (e' (e.symm (c, v))).2) y :=
    contDiff_snd.contDiffAt.contMDiffAt.comp y (yI.comp y (hinv.comp y hpair))
  refine (contMDiffAt_iff_contDiffAt.mp hcomp).contDiffWithinAt.congr ?_ ?_
  · intro v hv
    rw [OpenPartialHomeomorph.trans_apply, nMq,
      jeg hf c hreg z hv.1]
  · rw [OpenPartialHomeomorph.trans_apply, nMq,
      jeg hf c hreg z hy.1]
theorem nMp :
    let := d2s (m := m) hf c hreg
    Qw (𝓡 m) ∞ (f ⁻¹' {c} : Set M) := by
  let := d2s (m := m) hf c hreg
  refine isManifold_of_contDiffOn (𝓡 m) ∞ (f ⁻¹' {c} : Set M) ?_
  intro e e' he he'
  obtain ⟨z, hz⟩ := mem_iUnion.mp he
  obtain ⟨w, hw⟩ := mem_iUnion.mp he'
  rw [mem_singleton_iff] at hz hw
  subst e e'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.inter_univ, Set.preimage_id, Function.comp_def, id_eq]
  exact sqs hf c hreg z w
end Poincare.Geometry.Manifold.aEk
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff
namespace Poincare.Geometry.Manifold.ahV
theorem kFo
    {n : Nat} {M : Type*} [Qh M]
    [Qr (Qa Real (Fin (n + 1))) M]
    [Qw (𝓡 (n + 1)) ∞ M]
    {f : M -> Real} (hf : Jd (𝓡 (n + 1)) 𝓘(Real, Real) ∞ f)
    (c : Real) (hc : Qn (f ⁻¹' {c}))
    (hreg : ∀ x, f x = c -> mfderiv (𝓡 (n + 1)) 𝓘(Real, Real) f x ≠ 0) :
    Finite (ConnectedComponents (f ⁻¹' {c} : Set M)) := by
  let : Fact (Module.finrank Real (Qa Real (Fin (n + 1))) = n + 1) :=
    ⟨by simp⟩
  let := cj0 hf n c hreg
  let : CompactSpace (f ⁻¹' {c} : Set M) := isCompact_iff_compactSpace.mp hc
  let : LocallyConnectedSpace (f ⁻¹' {c} : Set M) :=
    ChartedSpace.locallyConnectedSpace (Qa Real (Fin n)) _
  infer_instance
end Poincare.Geometry.Manifold.ahV
end
end
section
set_option autoImplicit true
open Set Function TopologicalSpace
open scoped Manifold Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Poincare.Geometry.Manifold.ahV
variable {E : Type*} [Qd E] [Qk ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [Qh H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [Qh M]
  [Qr H M] [Qw I ∞ M] [I.Boundaryless]
abbrev akZ (f : M → ℝ) (U : Opens M) (c : ℝ) :=
  ((fun y : U => f (y : M)) ⁻¹' {c} : Set U)
def aai (f : M → ℝ) (U : Opens M) (c : ℝ)
    (z : akZ f U c) : M := ((z : U) : M)
theorem emw (f : M → ℝ) (U : Opens M) (c : ℝ) :
    range (aai f U c) = (U : Set M) ∩ f ⁻¹' {c} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z : U).2, z.2⟩
  · rintro ⟨hxU, hxc⟩
    exact ⟨⟨⟨x, hxU⟩, hxc⟩, rfl⟩
theorem bHy (f : M → ℝ) (U : Opens M) (c : ℝ) :
    Topology.IsEmbedding (aai f U c) :=
  Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
variable {f : M → ℝ} (hf : Jd I 𝓘(ℝ, ℝ) ∞ f) (U : Opens M)
  (hreg : ∀ x ∈ U, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
  (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (c : ℝ)
include hf hreg in
theorem fCa (x : U) :
    mfderiv I 𝓘(ℝ, ℝ) (fun y : U => f (y : M)) x ≠ 0 := by
  rw [djr U f ((hf (x : M)).mdifferentiableAt (by simp))]
  exact hreg (x : M) x.2
@[reducible] def ahu :
    Qr (Qa ℝ (Fin n)) (akZ f U c) :=
  cj0 (hf.comp contMDiff_subtype_val) n c
    (fun x _ => fCa hf U hreg x)
theorem alx :
    letI := ahu hf U hreg n c
    Qw (𝓡 n) ∞ (akZ f U c) :=
  sn6 (hf.comp contMDiff_subtype_val) n c
    (fun x _ => fCa hf U hreg x)
theorem aTb :
    letI := ahu hf U hreg n c
    Jd (𝓡 n) I ∞ (aai f U c) := by
  letI := ahu hf U hreg n c
  exact contMDiff_subtype_val.comp
    (kFe (hf.comp contMDiff_subtype_val) n c
      (fun x _ => fCa hf U hreg x))
theorem nLu (z : akZ f U c) :
    letI := ahu hf U hreg n c
    mfderiv (𝓡 n) I (aai f U c) z =
      mfderiv (𝓡 n) I ((↑) : akZ f U c → U) z := by
  letI := ahu hf U hreg n c
  have hv : Jd (𝓡 n) I ∞ ((↑) : akZ f U c → U) :=
    kFe (hf.comp contMDiff_subtype_val) n c
      (fun x _ => fCa hf U hreg x)
  have hval : MDifferentiableAt (𝓡 n) I
      ((↑) : akZ f U c → U) z :=
    (hv z).mdifferentiableAt (by simp)
  have h := mfderiv_comp z
    (gks U (z : U)).mdifferentiableAt hval
  change mfderiv (𝓡 n) I ((fun y : U => (y : M)) ∘
    ((↑) : akZ f U c → U)) z = _
  rw [h, a6g]
  ext v
  rfl
theorem eGW (z : akZ f U c) :
    letI := ahu hf U hreg n c
    Injective (mfderiv (𝓡 n) I (aai f U c) z) := by
  letI := ahu hf U hreg n c
  rw [nLu hf U hreg n c]
  exact sn8 (hf.comp contMDiff_subtype_val) n c
    (fun x _ => fCa hf U hreg x) z
theorem e8w (z : akZ f U c) :
    letI := ahu hf U hreg n c
    (mfderiv (𝓡 n) I (aai f U c) z :
      Qa ℝ (Fin n) →L[ℝ] E).range =
      (mfderiv I 𝓘(ℝ, ℝ) f (aai f U c z) : E →L[ℝ] ℝ).ker := by
  letI := ahu hf U hreg n c
  have hr := soa (hf.comp contMDiff_subtype_val) n c
    (fun x _ => fCa hf U hreg x) z
  unfold cNV dLV at hr
  have hk := congrArg (fun A : E →L[ℝ] ℝ => A.ker)
    (djr U f ((hf ((z : U) : M)).mdifferentiableAt (by simp)))
  exact (congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] E => A.range)
    (nLu hf U hreg n c z)).trans (hr.trans hk)
end Poincare.Geometry.Manifold.ahV
end
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
def RiemannianMetric.ahF {n : ℕ} {M : Type u}
    [Qh M] [Qr (Qa ℝ (Fin n)) M]
    [Qw (𝓡 n) ∞ M]
    (g : ℝ → RiemannianMetric n M) (J : Set ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n))
    ((𝓡 n).prod 𝓘(ℝ,
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
    (fun p : ℝ × M ↦ Bundle.TotalSpace.mk'
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      (E := fun x : M ↦ Je (𝓡 n) x →L[ℝ] Je (𝓡 n) x →L[ℝ] ℝ)
      p.2 ((g p.1).inner p.2)) (J ×ˢ Set.univ)
structure bY (n : ℕ) (M : Type u) [Qh M]
    [Qr (Qa ℝ (Fin n)) M] [Qw (𝓡 n) ∞ M]
    (J : Set ℝ) where
  metric : ℝ → RiemannianMetric n M
  connection (t : ℝ) : aO (metric t)
  interval : J.OrdConnected
  nontrivial : J.Nontrivial
  smooth : RiemannianMetric.ahF metric J
  equation (t : ℝ) (ht : t ∈ J) (x : M) (u v : Je (𝓡 n) x) :
    Qu (fun s ↦ (metric s).inner x u v)
      (-2 * (connection t).e4 x u v) J t
end PoincareMT
end
section
open Set Filter
open scoped Topology ContDiff BigOperators
namespace PoincareMT.M30
theorem p8g
    {X Y : Type*} [Qd X] [Qk ℝ X]
    [FiniteDimensional ℝ X] [Qd Y] [Qk ℝ Y]
    [FiniteDimensional ℝ Y]
    {Ω : Set X} (hclosed : IsClosed Ω) (hconvex : Convex ℝ Ω)
    (hne : (interior Ω).Nonempty) (f : ℕ → X → Y)
    (hf : ∀ᶠ k : ℕ in atTop, Qg ℝ ∞ (f k) Ω)
    (hbound : ∀ K : Set X, Qn K → K ⊆ Ω → ∀ m : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop, ∀ x ∈ K,
        ‖iteratedFDerivWithin ℝ m (f k) Ω x‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ F : X → Y, Qg ℝ ∞ F Ω ∧
      ∀ m K, Qn K → K ⊆ Ω → Qy
        (fun k => iteratedFDerivWithin ℝ m (f (σ k)) Ω)
        (iteratedFDerivWithin ℝ m F Ω) atTop K := by
  classical
  have hunique := uniqueDiffOn_convex hconvex hne
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  let f' := fun k => f (max k N)
  have hf' (k : ℕ) : Qg ℝ ∞ (f' k) Ω := hN _ (le_max_right k N)
  have heq : ∀ᶠ k : ℕ in atTop, f' k = f k :=
    (eventually_ge_atTop N).mono fun k hk => congrArg f (max_eq_left hk)
  have aWT (K : Set X) (hK : Qn K) (hKΩ : K ⊆ Ω) (m : ℕ) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ k x, x ∈ K → ‖iteratedFDerivWithin ℝ m (f' k) Ω x‖ ≤ B := by
    obtain ⟨B, hB, ae3⟩ := hbound K hK hKΩ m
    obtain ⟨M, hM⟩ := eventually_atTop.mp ae3
    have hfinite (k : Fin M) : ∃ C : ℝ, ∀ x ∈ K,
        ‖iteratedFDerivWithin ℝ m (f' k) Ω x‖ ≤ C :=
      hK.exists_bound_of_continuousOn
        (((hf' k).continuousOn_iteratedFDerivWithin
          (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)) hunique).mono hKΩ)
    choose C hC using hfinite
    let D := ∑ k : Fin M, max (C k) 0
    have hD : 0 ≤ D := Finset.sum_nonneg fun k _ => le_max_right (C k) 0
    refine ⟨max B D, le_max_of_le_left hB, ?_⟩
    intro k x hx
    by_cases hk : M ≤ k
    · exact (hM (max k N) (hk.trans (le_max_left k N)) x hx).trans (le_max_left B D)
    · have hkM : k < M := lt_of_not_ge hk
      have hCD : C ⟨k, hkM⟩ ≤ D :=
        (le_max_left (C ⟨k, hkM⟩) 0).trans
          (Finset.single_le_sum (fun i _ => le_max_right (C i) 0)
            (Finset.mem_univ (⟨k, hkM⟩ : Fin M)))
      exact (hC ⟨k, hkM⟩ x hx).trans (hCD.trans (le_max_right B D))
  obtain ⟨σ, hσ, F, hF, qO⟩ :=
    Poincare.air.lHJ
      hclosed hconvex hne f' hf' aWT
  refine ⟨σ, hσ, F, hF, ?_⟩
  intro m K hK hKΩ
  exact (qO m K hK hKΩ).congr
    ((hσ.tendsto_atTop.eventually heq).mono fun k hk x _ => by rw [hk])
end PoincareMT.M30
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qh M]
  [Qr (Qa ℝ (Fin n)) M] [Qw (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem bLa (D : aO g)
    (X Y Z : (x : M) → Je (𝓡 n) x) (x : M) :
    D.abO Y X Z x = -D.abO X Y Z x := by
  unfold aO.abO
  rw [VectorField.mlieBracket_swap_apply (V := Y) (W := X), map_neg]
  abel
theorem gwv (D : aO g) (x : M)
    (u v w : Je (𝓡 n) x) :
    D.curvature x v u w = -D.curvature x u v w :=
  bLa D
    (FiberBundle.extend (Qa ℝ (Fin n)) u)
    (FiberBundle.extend (Qa ℝ (Fin n)) v)
    (FiberBundle.extend (Qa ℝ (Fin n)) w) x
theorem fdg (D : aO g) (x : M)
    (u w : Je (𝓡 n) x) : D.curvature x u u w = 0 := by
  simp [aO.curvature, aO.abO]
theorem awa (D : aO g) (x : M)
    (u v w z : Je (𝓡 n) x) :
    D.jW x v u w z = -D.jW x u v w z := by
  unfold aO.jW
  rw [gwv D]
  simp only [map_neg, neg_apply]
end PoincareMT.aaH
end
