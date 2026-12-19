/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright 2026 The DifferentialGeometry contributors
Copyright 2026 Scott Armstrong and Julia Kempe -/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fin.SuccPred
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import PoincareCore.Part011
import PoincareCore.Part013
import PoincareCore.Part016
import PoincareCore.Part012
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => BoundedContinuousFunction
local notation:max "Qd" => CompleteSpace
local notation:max "Qe" => ContDiffOn
local notation:max "Qf" => HasCompactSupport
local notation:max "Qg" => TopologicalSpace
local notation:max "Qh" => ContDiff
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => NormedSpace
local notation:max "Qk" => MeasurableSpace
local notation:max "Ql" => OpenPartialHomeomorph
local notation:max "Qm" => Continuous
local notation:max "Qn" => HasDerivAt
local notation:max "Qo" => HasFDerivAt
local notation:max "Qp" => TangentSpace
local notation:max "Qq" => LipschitzWith
local notation:max "Qr" => MeasurableSet
local notation:max "Qs" => InnerProductSpace
local notation:max "Qt" => IsCompact
local notation:max "Qu" => BorelSpace
local notation:max "Qv" => HasDerivWithinAt
local notation:max "Qw" => IntervalIntegrable
local notation:max "Qx" => MetricSpace
local notation:max "Qy" => AddCircle
local notation:max "Qz" => OrthonormalBasis
local notation:max "Ja" => ChainComplex
local notation:max "Jb" => SimplyConnectedSpace
local notation:max "Jc" => ContDiffAt
local notation:max "Jd" => StrictMono
local notation:max "Je" => DifferentiableAt
local notation:max "Jf" => Differentiable
local notation:max "Jg" => TendstoUniformlyOn
local notation:max "Jh" => FundamentalGroup
local notation:max "Ji" => LipschitzOnWith
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
open Set
open scoped unitInterval
namespace ContinuousMap
variable {X : Type*} [Qg X]
def toPath (p : C(unitInterval, X)) : Path (p 0) (p 1) where
  toContinuousMap := p
  source' := rfl
  target' := rfl
end ContinuousMap
namespace Path.Homotopic.Quotient
variable {X : Type*} [Qg X] (b : X)
    (tails : ∀ x : X, Joined b x → Path.Homotopic.Quotient b x)
noncomputable def dh8 {x y : X} (p : Path.Homotopic.Quotient x y) :
    (Jh X b)ᵐᵒᵖ := by
  classical
  exact if hx : Joined b x then
    MulOpposite.op ((tails x hx).trans (p.trans (tails y (hx.trans ⟨p.out⟩)).symm))
  else 1
theorem dKn {x y : X} (p : Path.Homotopic.Quotient x y)
    (hx : Joined b x) (hy : Joined b y) :
    dh8 b tails p =
      MulOpposite.op ((tails x hx).trans (p.trans (tails y hy).symm)) := by
  simp only [dh8, dif_pos hx]
theorem gYC {x y : X} (p : Path.Homotopic.Quotient x y)
    (hx : ¬ Joined b x) : dh8 b tails p = 1 := by
  simp only [dh8, dif_neg hx]
@[simp] theorem aeVR {x y x' y' : X}
    (p : Path.Homotopic.Quotient x y) (hx : x' = x) (hy : y' = y) :
    dh8 b tails (p.cast hx hy) = dh8 b tails p := by
  subst x'
  subst y'
  rw [cast_rfl_rfl]
@[simp] theorem rux (x : X) :
    dh8 b tails (refl x) = 1 := by
  classical
  by_cases hx : Joined b x
  · rw [dKn b tails _ hx hx]
    simp only [refl_trans, trans_symm]
    rfl
  · exact gYC b tails _ hx
private theorem aeVS {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) : p.symm.trans (p.trans q) = q := by
  rw [← trans_assoc, symm_trans, refl_trans]
theorem nb8 {x y z : X}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    dh8 b tails (p.trans q) = dh8 b tails p * dh8 b tails q := by
  classical
  by_cases hx : Joined b x
  · have hy : Joined b y := hx.trans ⟨p.out⟩
    have hz : Joined b z := hy.trans ⟨q.out⟩
    rw [dKn b tails _ hx hz,
      dKn b tails _ hx hy,
      dKn b tails _ hy hz]
    apply MulOpposite.unop_injective
    change (tails x hx).trans ((p.trans q).trans (tails z hz).symm) =
      ((tails x hx).trans (p.trans (tails y hy).symm)).trans
        ((tails y hy).trans (q.trans (tails z hz).symm))
    simp only [trans_assoc, aeVS]
  · have hy : ¬ Joined b y := fun hy => hx (hy.trans ⟨p.out.symm⟩)
    rw [gYC b tails _ hx,
      gYC b tails _ hx,
      gYC b tails _ hy, one_mul]
end Path.Homotopic.Quotient
namespace ContinuousMap
variable {X : Type*} [Qg X]
set_option backward.isDefEq.respectTransparency false in
theorem aeVT (H : C(unitInterval × unitInterval, X)) :
    ((H.bNJ 0).toPath.trans (H.bNK 1).toPath).Homotopic
      ((H.bNK 0).toPath.trans (H.bNJ 1).toPath) := by
  let : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let bottom : Path ((0, 0) : unitInterval × unitInterval) (1, 0) :=
    Path.id.prod (Path.refl 0)
  let right : Path ((1, 0) : unitInterval × unitInterval) (1, 1) :=
    (Path.refl 1).prod Path.id
  let left : Path ((0, 0) : unitInterval × unitInterval) (0, 1) :=
    (Path.refl 0).prod Path.id
  let top : Path ((0, 1) : unitInterval × unitInterval) (1, 1) :=
    Path.id.prod (Path.refl 1)
  have hb : bottom.map H.continuous = (H.bNJ 0).toPath := by ext t; rfl
  have hr : right.map H.continuous = (H.bNK 1).toPath := by ext t; rfl
  have hl : left.map H.continuous = (H.bNK 0).toPath := by ext t; rfl
  have ht : top.map H.continuous = (H.bNJ 1).toPath := by ext t; rfl
  obtain ⟨K⟩ := SimplyConnectedSpace.paths_homotopic (bottom.trans right) (left.trans top)
  have h : ((bottom.trans right).map H.continuous).Homotopic
      ((left.trans top).map H.continuous) := ⟨K.map H⟩
  simpa only [Path.map_trans, hb, hr, hl, ht] using h
end ContinuousMap
namespace Path.Homotopic.Quotient
variable {X : Type*} [Qg X] (b : X)
    (tails : ∀ x : X, Joined b x → Path.Homotopic.Quotient b x)
noncomputable def cp8 (p : C(unitInterval, X)) :
    (Jh X b)ᵐᵒᵖ := dh8 b tails (mk p.toPath)
@[simp] theorem nb9 {x y : X} (p : Path x y) :
    cp8 b tails p.toContinuousMap = dh8 b tails (mk p) := by
  have hp : p.toContinuousMap.toPath = p.cast p.source p.target := by ext t; rfl
  rw [cp8, hp, mk_cast, aeVR]
@[simp] theorem nb6 (x : X) :
    cp8 b tails (.const _ x) = 1 :=
  rux b tails x
set_option backward.isDefEq.respectTransparency false in
theorem nb7 (H : C(unitInterval × unitInterval, X)) :
    cp8 b tails (H.bNJ 0) *
        cp8 b tails (H.bNK 1) =
      cp8 b tails (H.bNK 0) *
        cp8 b tails (H.bNJ 1) := by
  unfold cp8
  rw [← nb8, ← nb8, ← mk_trans, ← mk_trans,
    eq.mpr H.aeVT]
end Path.Homotopic.Quotient
end
section
open Set unitInterval
namespace buB
variable {X ι G : Type*} [Qg X] {U : ι → Set X} [Monoid G]
def cNU (U : ι → Set X) (p : C(unitInterval, X)) (n : ℕ) : Prop :=
  ∀ k < 2 ^ n, ∃ i, MapsTo p (Icc (a1e n k) (a1e n (k + 1))) (U i)
theorem cNU.succ {p : C(unitInterval, X)} {n : ℕ} (h : cNU U p n) :
    cNU U p (n + 1) := by
  intro k hk
  have hk' : k / 2 < 2 ^ n := by
    rw [pow_succ] at hk
    omega
  obtain ⟨i, hi⟩ := h (k / 2) hk'
  exact ⟨i, hi.mono_left (aeVH n k)⟩
theorem cNU.mono {p : C(unitInterval, X)} {n m : ℕ}
    (h : cNU U p n) (hnm : n ≤ m) : cNU U p m := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ih.succ
noncomputable def e8u (L : buB U G) (p : C(unitInterval, X)) (n : ℕ) : G :=
  ((List.range (2 ^ n)).map (fun k =>
    L.value (p.cNT (a1e n k) (a1e n (k + 1))))).prod
theorem aeVY (L : buB U G) (p : C(unitInterval, X))
    {n : ℕ} (h : cNU U p n) : L.e8u p (n + 1) = L.e8u p n := by
  unfold e8u
  rw [show 2 ^ (n + 1) = 2 * 2 ^ n by omega, List.aeVB]
  congr 1
  apply List.map_congr_left
  intro k hk
  obtain ⟨i, hi⟩ := h k (List.mem_range.mp hk)
  have hleft : a1e n k ≤ a1e (n + 1) (2 * k + 1) := by
    rw [← jdC n k]
    exact d2l _ (by omega)
  have hright : a1e (n + 1) (2 * k + 1) ≤ a1e n (k + 1) := by
    rw [← jdC n (k + 1)]
    exact d2l _ (by omega)
  simpa only [jdC, show 2 * k + 1 + 1 = 2 * (k + 1) by omega] using
    L.snj                                               p hleft hright i hi
theorem snk (L : buB U G) (p : C(unitInterval, X))
    {n m : ℕ} (h : cNU U p n) (hnm : n ≤ m) :
    L.e8u p m = L.e8u p n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih => exact (L.aeVY p (h.mono hnm)).trans ih
theorem nLa (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (p : C(unitInterval, X)) : ∃ n, cNU U p n := by
  apply aeVF (fun i => p ⁻¹' U i)
    (fun i => (hU i).preimage p.continuous)
  intro t _
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ (p t)))
  exact mem_iUnion.mpr ⟨i, hi⟩
noncomputable def extend (L : buB U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (p : C(unitInterval, X)) : G :=
  L.e8u p (Classical.choose (nLa hU hcover p))
theorem jdG (L : buB U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (p : C(unitInterval, X)) {n : ℕ} (h : cNU U p n) :
    L.extend hU hcover p = L.e8u p n := by
  let m := Classical.choose (nLa hU hcover p)
  have hm : cNU U p m := Classical.choose_spec (nLa hU hcover p)
  exact (L.snk p hm (le_max_left m n)).symm.trans
    (L.snk p h (le_max_right m n))
theorem fyw (L : buB U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (p : C(unitInterval, X)) (i : ι) (hp : ∀ t, p t ∈ U i) :
    L.extend hU hcover p = L.value p := by
  have h : cNU U p 0 := fun _ _ => ⟨i, fun t _ => hp t⟩
  rw [L.jdG hU hcover p h]
  have hlast : a1e 0 1 = 1 := aeVE 0
  simp [e8u, hlast]
theorem extend_const (L : buB U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i) (x : X) :
    L.extend hU hcover (.const _ x) = 1 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ x))
  rw [L.fyw hU hcover (.const _ x) i (fun _ => hi), L.map_const]
private theorem snl
    (H : C(unitInterval × unitInterval, X)) (n : ℕ)
    (fJW : ∀ k < 2 ^ n, ∀ l < 2 ^ n, ∃ i,
      MapsTo H (Icc (a1e n k) (a1e n (k + 1)) ×ˢ
        Icc (a1e n l) (a1e n (l + 1))) (U i))
    (j : ℕ) (hj : j ≤ 2 ^ n) :
    cNU U (H.bNJ (a1e n j)) n := by
  have hpos : 0 < 2 ^ n := by positivity
  let l := min j (2 ^ n - 1)
  have hl : l < 2 ^ n := by dsimp [l]; omega
  have hlj : l ≤ j := min_le_left _ _
  have hjl : j ≤ l + 1 := by dsimp [l]; omega
  intro k hk
  obtain ⟨i, hi⟩ := fJW k hk l hl
  exact ⟨i, fun t ht => hi ⟨ht, d2l n hlj, d2l n hjl⟩⟩
private theorem snm
    (H : C(unitInterval × unitInterval, X)) (n : ℕ)
    (fJW : ∀ k < 2 ^ n, ∀ l < 2 ^ n, ∃ i,
      MapsTo H (Icc (a1e n k) (a1e n (k + 1)) ×ˢ
        Icc (a1e n l) (a1e n (l + 1))) (U i))
    (j : ℕ) (hj : j ≤ 2 ^ n) :
    cNU U (H.bNK (a1e n j)) n := by
  have hpos : 0 < 2 ^ n := by positivity
  let k := min j (2 ^ n - 1)
  have hk : k < 2 ^ n := by dsimp [k]; omega
  have hkj : k ≤ j := min_le_left _ _
  have hjk : j ≤ k + 1 := by dsimp [k]; omega
  intro l hl
  obtain ⟨i, hi⟩ := fJW k hk l hl
  exact ⟨i, fun t ht => hi ⟨⟨d2l n hkj, d2l n hjk⟩, ht⟩⟩
theorem aeVU (L : buB U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (H : C(unitInterval × unitInterval, X)) :
    L.extend hU hcover (H.bNJ 0) * L.extend hU hcover (H.bNK 1) =
      L.extend hU hcover (H.bNK 0) * L.extend hU hcover (H.bNJ 1) := by
  obtain ⟨n, hn⟩ := aeVG (fun i => H ⁻¹' U i)
    (fun i => (hU i).preimage H.continuous) (by
      intro t _
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ (H t)))
      exact mem_iUnion.mpr ⟨i, hi⟩)
  let h := fun k l => L.value ((H.bNJ (a1e n l)).cNT
    (a1e n k) (a1e n (k + 1)))
  let v := fun k l => L.value ((H.bNK (a1e n k)).cNT
    (a1e n l) (a1e n (l + 1)))
  have hc : ∀ k < 2 ^ n, ∀ l < 2 ^ n,
      h k l * v (k + 1) l = v k l * h k (l + 1) := by
    intro k hk l hl
    obtain ⟨i, hi⟩ := hn k hk l hl
    have hs := L.square (H.g5L (a1e n k) (a1e n (k + 1))
      (a1e n l) (a1e n (l + 1))) i (fun z => hi
        ⟨⟨Icc.le_convexComb (d2l n (Nat.le_succ k)) z.1,
          Icc.convexComb_le (d2l n (Nat.le_succ k)) z.1⟩,
         ⟨Icc.le_convexComb (d2l n (Nat.le_succ l)) z.2,
          Icc.convexComb_le (d2l n (Nat.le_succ l)) z.2⟩⟩)
    simpa [h, v] using hs
  have hb : cNU U (H.bNJ 0) n := by
    simpa using snl (U := U) H n hn 0 (Nat.zero_le _)
  have ht : cNU U (H.bNJ 1) n := by
    simpa using snl (U := U) H n hn (2 ^ n) le_rfl
  have hl : cNU U (H.bNK 0) n := by
    simpa using snm (U := U) H n hn 0 (Nat.zero_le _)
  have hr : cNU U (H.bNK 1) n := by
    simpa using snm (U := U) H n hn (2 ^ n) le_rfl
  rw [L.jdG hU hcover _ hb, L.jdG hU hcover _ hr,
    L.jdG hU hcover _ hl, L.jdG hU hcover _ ht]
  simpa [e8u, h, v] using List.aeVD h v (2 ^ n) (2 ^ n) hc
end buB
end
section
noncomputable section
open CategoryTheory HomologicalComplex
universe u v
namespace Poincare.Topology
variable {ι : Type v} {c : ComplexShape ι}
def aHe
    (C : HomologicalComplex (ModuleCat.{u} Int) c)
    (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k)
    (z : LinearMap.ker (C.sc' i j k).g.hom) : C.homology j :=
  (C.homologyIsoSc' i j k hi hk).inv (a8x (C.sc' i j k) z)
theorem cNP
    (C : HomologicalComplex (ModuleCat.{u} Int) c)
    (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k) :
    Function.Surjective (aHe C i j k hi hk) := by
  intro a
  obtain ⟨z, hz⟩ := aeVu (C.sc' i j k)
    ((C.homologyIsoSc' i j k hi hk).hom a)
  refine ⟨z, ?_⟩
  exact (congrArg (C.homologyIsoSc' i j k hi hk).inv.hom hz).trans
    ((C.homologyIsoSc' i j k hi hk).hom_inv_id_apply a)
theorem b4b
    {C D : HomologicalComplex (ModuleCat.{u} Int) c} (f : C ⟶ D)
    (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k)
    (z : LinearMap.ker (C.sc' i j k).g.hom) :
    homologyMap f j (aHe C i j k hi hk z) =
      aHe D i j k hi hk
        (bN3 ((shortComplexFunctor' (ModuleCat.{u} Int) c i j k).map f) z) := by
  have hn := (homologyFunctorIso' (ModuleCat.{u} Int) c i j k hi hk).inv.naturality f
  change ShortComplex.homologyMap
      ((shortComplexFunctor' (ModuleCat.{u} Int) c i j k).map f) ≫
      (D.homologyIsoSc' i j k hi hk).inv =
    (C.homologyIsoSc' i j k hi hk).inv ≫ homologyMap f j at hn
  have he := congrArg (fun g => g.hom (a8x (C.sc' i j k) z)) hn
  have hm := aeVy
    ((shortComplexFunctor' (ModuleCat.{u} Int) c i j k).map f) z
  exact he.symm.trans (congrArg (D.homologyIsoSc' i j k hi hk).inv.hom hm)
end Poincare.Topology
end
end
section
open scoped Topology unitInterval
namespace Path
variable {X : Type*} [Qg X] {x : X}
theorem aePu (p q : Path x x)
    (H : p.toContinuousMap.Homotopy q.toContinuousMap)
    (htrace : ∀ t, H (t, 0) = H (t, 1)) :
    ∃ r : Path x x, (p.trans r).Homotopic (r.trans q) := by
  let r : Path x x := (H.evalAt 0).cast p.source.symm q.source.symm
  obtain ⟨K⟩ := Path.Homotopic.map_trans_evalAt H Path.id
  refine ⟨r, ⟨(K.pathCast p.source.symm q.target.symm).cast ?_ ?_⟩⟩
  · ext t
    simp only [Path.cast_coe, Path.trans_apply]
    split_ifs
    · rfl
    · exact (htrace _).symm
  · ext t
    simp only [Path.cast_coe, Path.trans_apply]
    split_ifs <;> rfl
theorem aeOV
    (hcomm : ∀ a b : Jh X x, a * b = b * a)
    (p q : Path x x) (H : p.toContinuousMap.Homotopy q.toContinuousMap)
    (htrace : ∀ t, H (t, 0) = H (t, 1)) : p.Homotopic q := by
  obtain ⟨r, h⟩ := aePu p q H htrace
  let P : Jh X x := Homotopic.Quotient.mk p
  let Q : Jh X x := Homotopic.Quotient.mk q
  let R : Jh X x := Homotopic.Quotient.mk r
  have he : R * P = Q * R := by
    change Homotopic.Quotient.mk (p.trans r) = Homotopic.Quotient.mk (r.trans q)
    exact Quotient.sound h
  rw [hcomm Q R] at he
  have hPQ : P = Q := mul_left_cancel he
  exact Quotient.exact hPQ
end Path
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
open scoped BigOperators
universe u v
namespace ChainComplex
variable {K : Type u} [CommRing K] [IsDomain K] [IsPrincipalIdealRing K]
  {C : Ja (ModuleCat.{v} K) ℕ}
omit [IsDomain K] in
theorem kEv [∀ i, Module.Finite K (C.X i)] (i : ℕ) :
    Module.Finite K (C.cycles i) :=
  Module.Finite.of_injective (C.iCycles i).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
theorem nJo [∀ i, Module.Free K (C.X i)]
    [∀ i, Module.Finite K (C.X i)] (i : ℕ) : Module.Free K (C.cycles i) := by
  let e := (C.sc i).moduleCatCyclesIso.toLinearEquiv
  let : Module.Free K (C.sc i).moduleCatLeftHomologyData.K :=
    inferInstanceAs (Module.Free K (LinearMap.ker (C.dFrom i).hom))
  exact Module.Free.of_equiv e.symm
omit [IsDomain K] in
theorem kd5 [∀ i, Module.Finite K (C.X i)] (i : ℕ) :
    Module.Finite K (C.homology i) := by
  let := kEv (C := C) i
  exact Module.Finite.of_surjective (C.homologyπ i).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
theorem aeQH
    [∀ i, Module.Free K (C.X i)] [∀ i, Module.Finite K (C.X i)]
    [∀ i, Module.Free K (C.homology i)] (f : C ⟶ C) (i : ℕ) :
    LinearMap.trace K (C.X (i + 1)) (f.f (i + 1)).hom -
        LinearMap.trace K (C.cycles i) (cyclesMap f i).hom =
      LinearMap.trace K (C.cycles (i + 1)) (cyclesMap f (i + 1)).hom -
        LinearMap.trace K (C.homology i) (homologyMap f i).hom := by
  let sks (j : ℕ) := nJo (C := C) j
  let skt (j : ℕ) := kEv (C := C) j
  let aeQI (j : ℕ) := kd5 (C := C) j
  have hzero : C.iCycles (i + 1) ≫ C.toCycles (i + 1) i = 0 := by
    rw [← cancel_mono (C.iCycles i), Category.assoc, toCycles_i,
      iCycles_d, zero_comp]
  let S := ShortComplex.mk (C.iCycles (i + 1)) (C.toCycles (i + 1) i) hzero
  let S' := ShortComplex.mk (C.iCycles (i + 1)) (C.d (i + 1) i)
    (C.iCycles_d (i + 1) i)
  let φ : S ⟶ S' := {
    τ₁ := 𝟙 _
    τ₂ := 𝟙 _
    τ₃ := C.iCycles i
    comm₁₂ := by simp [S, S']
    comm₂₃ := by simp [S, S'] }
  have hS : S.Exact := by
    rw [ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ]
    exact S'.exact_of_f_is_kernel (C.cyclesIsKernel (i + 1) i (by simp))
  let T := ShortComplex.mk (C.toCycles (i + 1) i) (C.homologyπ i)
    (C.toCycles_comp_homologyπ (i + 1) i)
  have hT : T.Exact :=
    T.exact_of_g_is_cokernel (C.homologyIsCokernel (i + 1) i (by simp))
  apply LinearMap.aeQJ (C.iCycles (i + 1)).hom
    (C.toCycles (i + 1) i).hom (C.homologyπ i).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp hT)
    (cyclesMap f (i + 1)).hom (f.f (i + 1)).hom (cyclesMap f i).hom
    (homologyMap f i).hom
  · exact congrArg ModuleCat.Hom.hom (cyclesMap_i f (i + 1)).symm
  · apply ModuleCat.hom_ext_iff.mp
    change C.toCycles (i + 1) i ≫ cyclesMap f i = f.f (i + 1) ≫ C.toCycles (i + 1) i
    apply (cancel_mono (C.iCycles i)).mp
    simp only [Category.assoc, toCycles_i, cyclesMap_i, toCycles_i_assoc]
    exact (f.comm (i + 1) i).symm
  · exact congrArg ModuleCat.Hom.hom (homologyπ_naturality f i)
theorem aeQK
    [∀ i, Module.Free K (C.X i)] [∀ i, Module.Finite K (C.X i)]
    [∀ i, Module.Free K (C.homology i)] (f : C ⟶ C) (N : ℕ) :
    fBI f N =
      (∑ i ∈ Finset.range N, (-1 : K) ^ i *
        LinearMap.trace K (C.homology i) (homologyMap f i).hom) +
      (-1 : K) ^ N * LinearMap.trace K (C.cycles N) (cyclesMap f N).hom := by
  let sks (j : ℕ) := nJo (C := C) j
  let skt (j : ℕ) := kEv (C := C) j
  induction N with
  | zero =>
      simp only [fBI, zero_add, Finset.sum_range_one,
        pow_zero, one_mul, Finset.range_zero, Finset.sum_empty]
      exact (ModuleCat.kEn (asIso (C.iCycles 0))
        (cyclesMap f 0) (f.f 0) (cyclesMap_i f 0)).symm
  | succ N ih =>
      have h := aeQH f N
      simp only [fBI, Finset.sum_range_succ] at ih ⊢
      rw [pow_succ]
      linear_combination ih + (-1 : K) ^ (N + 1) * h
theorem aeOe
    [∀ i, Module.Free K (C.X i)] [∀ i, Module.Finite K (C.X i)]
    [∀ i, Module.Free K (C.homology i)] (f : C ⟶ C) (N : ℕ)
    (htop : C.d (N + 1) N = 0) :
    fBI f N = ∑ i ∈ Finset.range (N + 1), (-1 : K) ^ i *
      LinearMap.trace K (C.homology i) (homologyMap f i).hom := by
  let sks (j : ℕ) := nJo (C := C) j
  let skt (j : ℕ) := kEv (C := C) j
  let aeQI (j : ℕ) := kd5 (C := C) j
  rw [aeQK, Finset.sum_range_succ]
  congr 2
  exact ModuleCat.kEn (C.isoHomologyπ (N + 1) N (by simp) htop)
    (cyclesMap f N) (homologyMap f N) (homologyπ_naturality f N).symm
end ChainComplex
end
end
section
open Set TopologicalSpace
universe u v
namespace aBw
variable {X : Type u} {Y : Type v} [Qg X] [Qg Y]
  {x₀ : X}
def map (f : C(X, Y)) (a : aBw x₀) : aBw (f x₀) :=
  ⟨f a.endpoint, a.cjV.map f⟩
@[simp] theorem aePb (f : C(X, Y)) : map f (basepoint x₀) = basepoint (f x₀) := rfl
theorem aePy (f : C(X, Y)) {U : Set X} {V : Set Y}
    (hUV : U ⊆ f ⁻¹' V) {a b : aBw x₀} (hb : b ∈ sheet U a) :
    map f b ∈ sheet V (map f a) := by
  obtain ⟨p, hp, he⟩ := hb
  refine ⟨p.map f.continuous, fun t => hUV (hp t), ?_⟩
  change b.cjV.map f = (a.cjV.map f).trans (.mk (p.map f.continuous))
  rw [he, Path.Homotopic.Quotient.map_trans]
  rfl
theorem continuous_map [b8G X] (f : C(X, Y)) :
    Qm (map (x₀ := x₀) f) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨V, b, hV, nIZ, hb, rfl⟩
  apply (isTopologicalBasis x₀).isOpen_iff.mpr
  intro a ha
  have hfa : map f a ∈ sheet V b := ha
  obtain ⟨U, hU, kEo, haU, hUV⟩ :=
    b8G.e75 a.endpoint (f ⁻¹' V)
      (by change f a.endpoint ∈ V; exact g49 hfa)
      (hV.preimage f.continuous)
  refine ⟨sheet U a, ⟨U, a, hU, kEo, haU, rfl⟩, gjY a haU, ?_⟩
  intro c hc
  change map f c ∈ sheet V b
  rw [← g5a ha]
  exact aePy f hUV hc
theorem aePz [PathConnectedSpace X] (x₀ : X) :
    Function.Surjective (endpoint : aBw x₀ → X) :=
  fun x => ⟨⟨x, .mk (PathConnectedSpace.somePath x₀ x)⟩, rfl⟩
theorem aePA [Jb X] (x₀ : X) :
    Function.Injective (endpoint : aBw x₀ → X) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  change x = y at h
  subst y
  exact congrArg (fun k => aBw.mk x k) (Subsingleton.elim a b)
noncomputable def e76 [b8G X] [Jb X]
    (x₀ : X) : aBw x₀ ≃ₜ X :=
  Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective endpoint ⟨aePA x₀, aePz x₀⟩)
    (i7I x₀) (kyE x₀)
@[simp] theorem aePd [b8G X] [SimplyConnectedSpace X]
    (x₀ : X) (a : aBw x₀) : e76 x₀ a = a.endpoint := rfl
end aBw
end
section
open Set Metric
open scoped unitInterval Topology
universe u v
namespace b8G
instance afK1 {E : Type u} [Qb E] [Qj ℝ E] :
    b8G E where
  e75 x U hx hU := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
    have : ContractibleSpace (ball x r) :=
      (convex_ball x r).contractibleSpace ⟨x, mem_ball_self hr⟩
    exact ⟨ball x r, isOpen_ball, (inferInstance : Jb (ball x r)),
      mem_ball_self hr, hsub⟩
theorem of_convex {E : Type u} [Qb E] [Qj ℝ E]
    {s : Set E} (hs : Convex ℝ s) : b8G s where
  e75 x U hx hU := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
    have : ContractibleSpace ↥(ball (x : E) r ∩ s) :=
      ((convex_ball (x : E) r).inter hs).contractibleSpace ⟨x, mem_ball_self hr, x.2⟩
    have him : IsSimplyConnected (Subtype.val '' ball x r : Set E) := by
      rw [Subtype.image_ball]
      exact (inferInstance : Jb ↥(ball (x : E) r ∩ s))
    have hsc := Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mp him
    exact ⟨ball x r, isOpen_ball, hsc, mem_ball_self hr, hsub⟩
instance unitInterval : b8G I :=
  of_convex (convex_Icc (0 : ℝ) 1)
theorem aePj
    {X : Type u} {Y : Type v} [Qg X] [Qg Y]
    [b8G Y] (e : Ql X Y)
    {x : X} (hx : x ∈ e.source) {U : Set X} (hxU : x ∈ U) (hU : IsOpen U) :
    ∃ W : Set X, IsOpen W ∧ IsSimplyConnected W ∧ x ∈ W ∧ W ⊆ U := by
  obtain ⟨V, hV, nIZ, hxV, hsub⟩ := e75 (e x)
    (e.target ∩ e.symm ⁻¹' U)
    ⟨e.map_source hx, by change e.symm (e x) ∈ U; simpa only [e.left_inv hx]⟩
    (e.isOpen_inter_preimage_symm hU)
  have htarget : V ⊆ e.target := hsub.trans inter_subset_left
  have he : e '' (e.source ∩ e ⁻¹' V) = V := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact hy.2
    · intro y hy
      exact ⟨e.symm y, ⟨e.map_target (htarget hy),
        by change e (e.symm y) ∈ V; simpa only [e.right_inv (htarget hy)]⟩,
        e.right_inv (htarget hy)⟩
  have : Jb V := nIZ
  have hsc : IsSimplyConnected (e.source ∩ e ⁻¹' V) :=
    (e.homeomorphOfImageSubsetSource inter_subset_left he).toHomotopyEquiv.simplyConnectedSpace
  refine ⟨e.source ∩ e ⁻¹' V, e.isOpen_inter_preimage hV, hsc, ⟨hx, hxV⟩, ?_⟩
  intro y hy
  have h := (hsub hy.2).2
  change e.symm (e y) ∈ U at h
  simpa only [e.left_inv hy.1] using h
end b8G
theorem ChartedSpace.sjF
    (H : Type u) [Qg H] [b8G H]
    (M : Type v) [Qg M] [ChartedSpace H M] : b8G M where
  e75 x _U hx hU :=
    b8G.aePj (chartAt H x)
      (mem_chart_source H x) hx hU
end
section
noncomputable section
open scoped BigOperators
namespace Poincare.Topology
def bxf (n : Nat) : Fin (n + 1) → anC n :=
  fun i => stdSimplex.vertex (S := Real) i
def a3G (d n : Nat)
    (v : Fin (n + 1) → anC d) : anC d := by
  refine ⟨((n + 1 : Real)⁻¹) • ∑ i, (v i).val, ?_⟩
  rw [Finset.smul_sum]
  apply (convex_stdSimplex Real (Fin (d + 1))).sum_mem
  · intro i _
    positivity
  · have hn : (n + 1 : Real) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ hn
  · intro i _
    exact (v i).property
def a6f {d n : Nat}
    (v : Fin (n + 1) → anC d) :
    C(anC n, anC d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _
theorem kEK (d n : Nat)
    (v : Fin (n + 1) → anC d) :
    (a3G d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl
theorem slp (d : Nat) (v : Fin 1 → anC d) :
    a3G d 0 v = v 0 := by
  apply Subtype.ext
  simp [kEK]
theorem kEL {d n : Nat}
    (v : Fin (n + 1) → anC d) (x : anC n) :
    (a6f v x).val = ∑ i, x.val i • (v i).val := rfl
theorem kEM {d n : Nat}
    (v : Fin (n + 1) → anC d) (i : Fin (n + 1)) :
    a6f v (bxf n i) = v i := by
  apply Subtype.ext
  funext j
  simp [a6f, bxf, stdSimplex.vertex,
    Pi.single_apply]
theorem jc3 (n : Nat) :
    a6f (bxf n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [a6f, bxf, stdSimplex.vertex,
    Pi.single_apply]
theorem aeSu {d n k : Nat}
    (v : Fin (n + 1) → anC d)
    (w : Fin (k + 1) → anC n) :
    (a6f v).comp (a6f w) =
      a6f (fun i => a6f v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, kEL]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem nJP {d n k : Nat}
    (v : Fin (n + 1) → anC d)
    (w : Fin (k + 1) → anC n) :
    a6f v (a3G n k w) =
      a3G d k (fun i => a6f v (w i)) := by
  apply Subtype.ext
  simp only [kEL, kEK]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem nJQ {d n : Nat}
    (v : Fin (n + 2) → anC d) (i : Fin (n + 2)) :
    (a6f v).comp (bN2 n i) =
      a6f (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, kEL]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ k : Fin (n + 2),
      FunOnFinite.linearMap Real Real i.succAbove x.val k * (v k).val j) =
    ∑ k : Fin (n + 1), x.val k * (v (i.succAbove k)).val j
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul,
    Finset.sum_filter, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp
theorem aeSv {d n : Nat}
    (v : Fin (n + 1) → anC d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : anC d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (a3G d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have aJx (j : Fin (n + 1)) :
      (a3G d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [kEK]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have agu (j : Fin (n + 1)) :
      dist (a3G d n v).val (v j).val ≤
        (n : Real) / (n + 1) * D := by
    have hsum : ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤ (n : Real) * D := by
      rw [Fin.sum_univ_succAbove (fun i => (v i).val - (v j).val) j]
      simp only [sub_self, zero_add]
      calc
        ‖∑ i : Fin n, ((v (j.succAbove i)).val - (v j).val)‖ ≤
            ∑ i : Fin n, ‖(v (j.succAbove i)).val - (v j).val‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum (fun i _ => by
          simpa only [Subtype.dist_eq, dist_eq_norm] using hv (j.succAbove i) j)
        _ = (n : Real) * D := by simp
    rw [dist_eq_norm, aJx, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (n + 1 : Real)⁻¹ * ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤
          (n + 1 : Real)⁻¹ * ((n : Real) * D) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (n : Real) / (n + 1) * D := by rw [div_eq_mul_inv]; ring
  have hball : convexHull Real (Set.range (fun i => (v i).val)) ⊆
      Metric.closedBall (a3G d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using agu j
  change dist (a3G d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz
theorem aeSw {d n : Nat}
    (v : Fin (n + 1) → anC d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : anC n) : dist (a6f v x)
      (a6f v y) ≤ D := by
  have _ := hD
  have hmem (z : anC n) :
      (a6f v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [kEL]
    apply (convex_convexHull Real _).sum_mem
    · intro i _
      exact z.property.1 i
    · exact z.property.2
    · intro i _
      exact subset_convexHull Real _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ :=
    convexHull_exists_dist_ge2 (hmem x) (hmem y)
  exact h.trans (hv i j)
theorem aeSx {d n : Nat}
    (v : Fin (n + 1) → anC d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → anC d)
    (hw : w ∈ (a2r (a3G d)
      (n + 1) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ (n : Real) / (n + 1) * D := by
  classical
  induction n generalizing D with
  | zero =>
      intro i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst i
      subst j
      simp
  | succ n ih =>
      rw [gj8] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → anC d =>
          Fin.cons (α := fun _ : Fin (n + 2) => anC d)
            (a3G d (n + 1) v) t)
        (a2r (a3G d) (n + 1)
          (aRF (anC d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [emj, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have slq := Finsupp.support_smul hta
      have n8 (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD n8 t slq
      let A : Set (anC d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → anC d)
          (hu : Set.range u ⊆ A) : a3G d m u ∈ A := by
        change (a3G d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [kEK, Finset.smul_sum]
        apply (convex_convexHull Real _).sum_mem
        · intro i _
          positivity
        · have hm : (m + 1 : Real) ≠ 0 := by positivity
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          exact mul_inv_cancel₀ hm
        · intro i _
          exact hu ⟨i, rfl⟩
      have hunit : ∀ u ∈ (Finsupp.single (v ∘ a.succAbove) (1 : Int)).support,
          Set.range u ⊆ A := by
        intro u hu
        have he : u = v ∘ a.succAbove := ((Finsupp.mem_support_single _ _ _).mp hu).1
        subst u
        rintro _ ⟨j, rfl⟩
        exact subset_convexHull Real _ ⟨a.succAbove j, rfl⟩
      have htA : Set.range t ⊆ A :=
        aeSy (a3G d)
          A hA (n + 1) _ hunit t slq
      have hcenter (j : Fin (n + 1)) :
          dist (a3G d (n + 1) v) (t j) ≤
            ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) * D :=
        aeSv v D hD hv (t j) (htA ⟨j, rfl⟩)
      have xg : (n : Real) / (n + 1) ≤
          ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      have hR : 0 ≤ ((n + 1 : Nat) : Real) /
          (((n + 1 : Nat) : Real) + 1) * D := by positivity
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [dist_self] using hR
        · exact hcenter j
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [Fin.cons_succ, Fin.cons_zero, dist_comm] using hcenter i
        · exact (htail i j).trans (mul_le_mul_of_nonneg_right xg hD)
theorem aeSz {d n : Nat}
    (r : Nat) (v : Fin (n + 1) → anC d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → anC d)
    (hw : w ∈ (((a2r (a3G d)
      (n + 1)) ^ r) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ ((n : Real) / (n + 1)) ^ r * D := by
  classical
  induction r generalizing w with
  | zero =>
      simp only [pow_zero, Module.End.one_apply, Finsupp.mem_support_single] at hw
      obtain ⟨rfl, _⟩ := hw
      simpa only [pow_zero, one_mul] using hv
  | succ r ih =>
      rw [pow_succ', Module.End.mul_apply] at hw
      let c := ((a2r (a3G d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • bZq n
        (a3G d n u)
        (a2r (a3G d) n
          (aRF (anC d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (a2r (a3G d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [gj8]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := aeSx u
        (((n : Real) / (n + 1)) ^ r * D) (by positivity) huD w hwu'
      simpa only [pow_succ', mul_assoc] using hbound
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory
open scoped BigOperators
universe u v
namespace Poincare.Topology
variable {X : Type u} [Qg X] {I : Type v}
def d2a (U : I → Set X) {n : Nat}
    (s : C(anC n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i
def awu (U : I → Set X) (n : Nat) :
    Submodule Int ((zY X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(anC n, X) //
    d2a U s} => ako s.val (ULift.up 1)))
def bYM (U : I → Set X) :
    Ja (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : awu U i) :
      (zY X).d i j c.val ∈ awu U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : awu U (j + 1) ≤
          (awu U j).comap ((zY X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (zY X).d (j + 1) j
          (ako s.val (ULift.up 1)) ∈ awu U j
        let ev : (akY.{u} ⟶ (zY X).X j) →+
            (zY X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (dLM s.val)
        rw [map_sum] at he
        change (zY X).d (j + 1) j
          (ako s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (awu U j).toAddSubgroup.zsmul_mem
        change ako (s.val.comp (bN2 j k))
          (ULift.up 1) ∈ awu U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (bN2 j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨bN2 j k z, rfl⟩
      exact hle c.property
    · rw [(zY X).shape i j hij]
      exact (awu U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (awu U n) := (awu U n).module
    ModuleCat.of Int (awu U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (awu U i) := (awu U i).module
    letI : Module Int (awu U j) := (awu U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (awu U j)
      (((zY X).d i j).hom.domRestrict (awu U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (zY X).d i j c.val = 0
    rw [(zY X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (zY X).d j k ((zY X).d i j c.val) = 0
    exact congrArg (fun f : (zY X).X i ⟶ (zY X).X k =>
      f c.val) ((zY X).d_comp_d i j k)
def a8l (U : I → Set X) :
    bYM U ⟶ zY X where
  f n := by
    letI : Module Int (awu U n) := (awu U n).module
    exact ModuleCat.ofHom (awu U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl
theorem e6L (U : I → Set X) :
    Mono (a8l U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  exact Subtype.ext h
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits
open scoped BigOperators Simplicial
universe u
namespace Poincare.Topology
def bbE (C : Ja (ModuleCat.{u} Int) Nat) :
    CochainComplex (ModuleCat.{u} Int) Nat :=
  C.linearYonedaObj Int akY.{u}
def ao1 {C D : Ja (ModuleCat.{u} Int) Nat}
    (f : C ⟶ D) : bbE D ⟶ bbE C :=
  let F := ((linearYoneda Int (ModuleCat.{u} Int)).obj akY).rightOp
  (HomologicalComplex.unopFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat)).map
    ((F.mapHomologicalComplex (ComplexShape.down Nat)).map f).op
def skG {C D : Ja (ModuleCat.{u} Int) Nat}
    {f g : C ⟶ D} (H : Homotopy f g) :
    Homotopy (ao1 f) (ao1 g) :=
  let F := ((linearYoneda Int (ModuleCat.{u} Int)).obj akY).rightOp
  (F.mapHomotopy H).unop
def aeQ6 {C D : Ja (ModuleCat.{u} Int) Nat}
    (e : HomotopyEquiv C D) :
    HomotopyEquiv (bbE D) (bbE C) where
  hom := ao1 e.hom
  inv := ao1 e.inv
  homotopyHomInvId := by
    simpa [ao1, bbE, ChainComplex.linearYonedaObj,
      HomologicalComplex.unopFunctor] using! skG e.homotopyInvHomId
  homotopyInvHomId := by
    simpa [ao1, bbE, ChainComplex.linearYonedaObj,
      HomologicalComplex.unopFunctor] using! skG e.homotopyHomInvId
def skH
    (S : ShortComplex (Ja (ModuleCat.{u} Int) Nat)) : Prop :=
  forall n : Nat,
    Exists fun r : S.X₂.X n ⟶ S.X₁.X n =>
    Exists fun s : S.X₃.X n ⟶ S.X₂.X n =>
      S.f.f n ≫ r = 𝟙 _ ∧ s ≫ S.g.f n = 𝟙 _ ∧
        r ≫ S.f.f n + S.g.f n ≫ s = 𝟙 _
def fBX
    (S : ShortComplex (Ja (ModuleCat.{u} Int) Nat)) :
    ShortComplex (CochainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.mk (ao1 S.g) (ao1 S.f) (by
    ext n phi
    change S.X₃.X n ⟶ akY at phi
    change S.f.f n ≫ S.g.f n ≫ phi = 0
    rw [← Category.assoc]
    have h := congrArg (fun f => f.f n) S.zero
    change S.f.f n ≫ S.g.f n = 0 at h
    rw [h, zero_comp])
theorem aeQ7
    (S : ShortComplex (Ja (ModuleCat.{u} Int) Nat))
    (hS : skH S) : (fBX S).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  obtain ⟨r, s, hfr, hsg, hid⟩ := hS n
  let T := (fBX S).map
    (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.up Nat) n)
  let e : T.Splitting :=
    { r := ModuleCat.ofHom (Linear.leftComp Int akY s)
      s := ModuleCat.ofHom (Linear.leftComp Int akY r)
      f_r := by
        ext phi
        change S.X₃.X n ⟶ akY at phi
        change s ≫ S.g.f n ≫ phi = phi
        rw [← Category.assoc, hsg, Category.id_comp]
      s_g := by
        ext phi
        change S.X₁.X n ⟶ akY at phi
        change S.f.f n ≫ r ≫ phi = phi
        rw [← Category.assoc, hfr, Category.id_comp]
      id := by
        ext phi
        change S.X₂.X n ⟶ akY at phi
        change S.g.f n ≫ s ≫ phi + r ≫ S.f.f n ≫ phi = phi
        rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
          add_comm, hid, Category.id_comp] }
  exact e.shortExact
abbrev aWQ (X : Type u) [Qg X] :
    CochainComplex (ModuleCat.{u} Int) Nat :=
  bbE (zY X)
abbrev jcT (X : Type u) [Qg X] (q : Nat) :
    ModuleCat.{u} Int :=
  (aWQ X).homology q
variable {X : Type u} [Qg X]
abbrev azc (A : Set X) :
    CochainComplex (ModuleCat.{u} Int) Nat :=
  bbE (ahz A)
abbrev emh (A : Set X) (q : Nat) : ModuleCat.{u} Int :=
  (azc A).homology q
abbrev aRE (K : Set X) (q : Nat) : ModuleCat.{u} Int :=
  emh Kᶜ q
def arR {K L : Set X} (hKL : K ⊆ L) (q : Nat) :
    aRE K q ⟶ aRE L q :=
  HomologicalComplex.homologyMap
    (ao1 (aqg (ContinuousMap.id X)
      (show Set.MapsTo (ContinuousMap.id X) Lᶜ Kᶜ from
        fun _ hx h => hx (hKL h)))) q
def e78
    (C : Ja (ModuleCat.{u} Int) Nat) (n : Nat) :
    C.homology n →ₗ[Int]
      ((bbE C).homology n →ₗ[Int] ULift.{u} Int) := by
  let S := C.sc n
  let T := (bbE C).sc n
  let Z := S.moduleCatLeftHomologyData.K
  let W := T.moduleCatLeftHomologyData.K
  let B : Submodule Int Z := LinearMap.range S.moduleCatToCycles
  let D : Submodule Int W := LinearMap.range T.moduleCatToCycles
  letI : Module Int (Z ⧸ B) := Submodule.Quotient.module B
  letI : Module Int (W ⧸ D) := Submodule.Quotient.module D
  let E : Z →ₗ[Int] (W →ₗ[Int] ULift.{u} Int) :=
    { toFun := fun z =>
        { toFun := fun phi => (show C.X n ⟶ akY from phi.val) z.val
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := by
        intro z w
        apply LinearMap.ext
        intro phi
        exact (show C.X n ⟶ akY from phi.val).hom.map_add
          (show C.X n from z.val) (show C.X n from w.val)
      map_smul' := by
        intro a z
        apply LinearMap.ext
        intro phi
        exact (show C.X n ⟶ akY from phi.val).hom.map_smul
          a (show C.X n from z.val) }
  have hD (z : Z) : D ≤ LinearMap.ker (E z) := by
    rintro _ ⟨psi, rfl⟩
    change (show C.X ((ComplexShape.up Nat).prev n) ⟶ akY from psi)
      (C.d n ((ComplexShape.up Nat).prev n) z.val) = 0
    have hz : C.d n ((ComplexShape.up Nat).prev n) z.val = 0 := z.property
    rw [hz, map_zero]
  let ED : Z →ₗ[Int] (W ⧸ D →ₗ[Int] ULift.{u} Int) :=
    { toFun := fun z => D.liftQ (E z) (hD z)
      map_add' := by
        intro z w
        apply D.linearMap_qext
        apply LinearMap.ext
        intro phi
        exact congrArg (fun f : W →ₗ[Int] ULift.{u} Int => f phi) (E.map_add z w)
      map_smul' := by
        intro a z
        apply D.linearMap_qext
        apply LinearMap.ext
        intro phi
        exact congrArg (fun f : W →ₗ[Int] ULift.{u} Int => f phi) (E.map_smul a z) }
  have hB : B ≤ LinearMap.ker ED := by
    rintro _ ⟨c, rfl⟩
    apply D.linearMap_qext
    apply LinearMap.ext
    intro phi
    change (show C.X n ⟶ akY from phi.val)
      (C.d ((ComplexShape.down Nat).prev n) n c) = 0
    have hp : C.d ((ComplexShape.down Nat).prev n) n ≫
        (show C.X n ⟶ akY from phi.val) = 0 := phi.property
    exact congrArg (fun f => f c) hp
  let EQ : Z ⧸ B →ₗ[Int] (W ⧸ D →ₗ[Int] ULift.{u} Int) := B.liftQ ED hB
  exact (EQ.compl₂ T.moduleCatHomologyIso.toLinearEquiv.toLinearMap).comp
    S.moduleCatHomologyIso.toLinearEquiv.toLinearMap
theorem aeQ8
    (X : Type u) [Qg X] [Jb X] :
    IsZero (jcT X 1) := by
  classical
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro phi jw
  let Y := TopCat.toSSet.obj (TopCat.of X)
  let C := zY X
  let ph : C.X 1 ⟶ akY := phi
  have aeH : (ComplexShape.up Nat).prev 1 = 0 :=
    (ComplexShape.up Nat).prev_eq' (show (ComplexShape.up Nat).Rel 0 1 from rfl)
  have hnext : (ComplexShape.up Nat).next 1 = 2 :=
    (ComplexShape.up Nat).next_eq' (show (ComplexShape.up Nat).Rel 1 2 from rfl)
  change (aWQ X).d 1 ((ComplexShape.up Nat).next 1) phi = 0 at jw
  rw [hnext] at jw
  have hclosed : C.d 2 1 ≫ ph = 0 := jw
  let f : Y.obj (Opposite.op (SimplexCategory.mk 1)) -> ULift.{u} Int :=
    fun s => ph (Y.ιChainComplex (R := akY.{u}) s (ULift.up 1))
  have hf (s : Y.obj (Opposite.op (SimplexCategory.mk 2))) :
      (∑ j : Fin 3, ((-1 : Int) ^ j.val) • f (Y.δ j s)) = 0 := by
    let ev : (akY.{u} ⟶ (Y.chainComplex akY).X 1) →+
        ULift.{u} Int :=
      { toFun := fun p => ph.hom (p.hom (ULift.up 1))
        map_zero' := ph.hom.map_zero
        map_add' := fun p q => ph.hom.map_add _ _ }
    have h := congrArg ev (SSet.ιChainComplex_d Y akY s)
    have hz : ev (Y.ιChainComplex s ≫ (Y.chainComplex akY).d 2 1) = 0 := by
      exact congrArg (fun p : C.X 2 ⟶ akY =>
        p (Y.ιChainComplex (R := akY.{u}) s (ULift.up 1))) hclosed
    rw [hz, map_sum] at h
    simpa only [map_zsmul, ev, f] using! h.symm
  obtain ⟨g, hg⟩ := qQ8 (TopCat.of X) f hf
  let G : C(anC 0, X) -> ULift.{u} Int := fun s =>
    g (((TopCat.of X).toSSetObjEquiv (Opposite.op (SimplexCategory.mk 0))).symm s)
  let psi : C.X 0 ⟶ akY := ModuleCat.ofHom
    ((Finsupp.lsum Int (fun s : C(anC 0, X) =>
      (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight (G s))).comp
        (aCU X 0).toLinearMap)
  have aad (s : C(anC 0, X)) :
      psi (ako s (ULift.up 1)) = G s := by
    change (Finsupp.lsum Int (fun t : C(anC 0, X) =>
      (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight (G t)))
        (aCU X 0 (ako s (ULift.up 1))) = G s
    rw [b7J]
    simp
  have hgen (s : Y.obj (Opposite.op (SimplexCategory.mk 0))) :
      psi (Y.ιChainComplex (R := akY.{u}) s (ULift.up 1)) = g s := by
    simpa [Y, G, ako] using!
      aad ((TopCat.of X).toSSetObjEquiv _ s)
  have u6 (s : C(anC 1, X)) :
      (C.d 1 0 ≫ psi) (ako s (ULift.up 1)) =
        ph (ako s (ULift.up 1)) := by
    let t := ((TopCat.of X).toSSetObjEquiv (Opposite.op (SimplexCategory.mk 1))).symm s
    have hs := hg t
    change f t = g (Y.δ 0 t) - g (Y.δ 1 t) at hs
    let ev : (akY.{u} ⟶ (Y.chainComplex akY).X 0) →+
        ULift.{u} Int :=
      { toFun := fun p => psi.hom (p.hom (ULift.up 1))
        map_zero' := psi.hom.map_zero
        map_add' := fun p q => psi.hom.map_add _ _ }
    have hev (r : Y.obj (Opposite.op (SimplexCategory.mk 0))) :
        ev (Y.ιChainComplex r) = g r := hgen r
    change ev (Y.ιChainComplex t ≫ (Y.chainComplex akY).d 1 0) = f t
    rw [SSet.ιChainComplex_d, map_sum]
    simpa [map_zsmul, Fin.sum_univ_succ, hev, sub_eq_add_neg] using hs.symm
  have aj7 : C.d 1 0 ≫ psi = ph := by
    apply ConcreteCategory.hom_ext
    intro c
    rw [cFP 1 c]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro s _
    let a := aCU X 1 c s
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change (C.d 1 0 ≫ psi) (ako s a) =
      ph (ako s a)
    rw [ha]
    change (C.d 1 0 ≫ psi).hom
      ((ako s).hom (a.down • (ULift.up 1 : ULift.{u} Int))) =
        ph.hom ((ako s).hom
          (a.down • (ULift.up 1 : ULift.{u} Int)))
    rw [(ako s).hom.map_smul, (C.d 1 0 ≫ psi).hom.map_smul,
      ph.hom.map_smul]
    rw [u6]
  change Exists fun p : (aWQ X).X ((ComplexShape.up Nat).prev 1) =>
    (aWQ X).d ((ComplexShape.up Nat).prev 1) 1 p = phi
  rw [aeH]
  exact ⟨psi, aj7⟩
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits
open scoped Simplicial
universe u
namespace Poincare.Topology
variable {X Y : Type u} [Qg X] [Qg Y]
def bjZ (X : Type u) [Qg X] :
    ayQ X 0 ⟶ akY :=
  (TopCat.of X).singularHomology₀ε akY
def eGy (x : X) : akY ⟶ ayQ X 0 :=
  (zY X).liftCycles
    (ako (ContinuousMap.const (anC 0) x))
    0 (by simp) (by simp) ≫ (zY X).homologyπ 0
theorem fBP (x : X) :
    eGy x ≫ bjZ X = 𝟙 _ := by
  exact (TopCat.toSSet.obj (TopCat.of X)).liftCycles_ιChainComplex_homologyπ_homology₀ε
    akY _
theorem g4G {M : ModuleCat.{u} Int}
    (f g : ayQ X 0 ⟶ M)
    (h : ∀ x : X, eGy x ≫ f = eGy x ≫ g) : f = g := by
  let K := zY X
  let e := K.iCyclesIso 0 0 (by simp) (by simp)
  apply (cancel_epi (K.homologyπ 0)).mp
  apply (cancel_epi e.inv).mp
  apply SSet.chainComplex_hom_ext
  intro z
  obtain ⟨s, rfl⟩ := ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌)).symm.surjective z
  have hs : s = ContinuousMap.const (anC 0) (s default) := by
    ext t
    exact congrArg s (Subsingleton.elim t default)
  have hl : ako s ≫ e.inv =
      K.liftCycles (ako s) 0 (by simp) (by simp) := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.iCyclesIso_inv_hom_id,
      Category.comp_id, HomologicalComplex.liftCycles_i]
  change ako s ≫ e.inv ≫ K.homologyπ 0 ≫ f =
    ako s ≫ e.inv ≫ K.homologyπ 0 ≫ g
  rw [← Category.assoc (ako s), hl,
    ← Category.assoc (ako s), hl, hs]
  exact h (s default)
theorem g4Q (f : C(X, Y)) (x : X) :
    eGy x ≫ HomologicalComplex.homologyMap
        (aju.map (TopCat.ofHom f)) 0 = eGy (f x) := by
  let F := aju.map (TopCat.ofHom f)
  let sx := ako (ContinuousMap.const (anC 0) x)
  let sy := ako (ContinuousMap.const (anC 0) (f x))
  have hs : sx ≫ F.f 0 = sy := by
    exact ekU (ContinuousMap.const (anC 0) x) f
  have hl : (zY Y).liftCycles (sx ≫ F.f 0) 0 (by simp)
      (by rw [Category.assoc, F.comm, ← Category.assoc]; simp) =
        (zY Y).liftCycles sy 0 (by simp) (by simp) := by
    apply (cancel_mono ((zY Y).iCycles 0)).mp
    rw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, hs]
  change ((zY X).liftCycles sx 0 (by simp) (by simp) ≫
      (zY X).homologyπ 0) ≫ HomologicalComplex.homologyMap F 0 =
    (zY Y).liftCycles sy 0 (by simp) (by simp) ≫
      (zY Y).homologyπ 0
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap, hl]
theorem eGv (f : C(X, Y)) :
    HomologicalComplex.homologyMap (aju.map (TopCat.ofHom f)) 0 ≫
      bjZ Y = bjZ X := by
  apply g4G
  intro x
  rw [← Category.assoc, g4Q,
    fBP, fBP]
theorem dLJ (X : Type u) [Qg X]
    [PathConnectedSpace X] : IsIso (bjZ X) := by
  change IsIso ((TopCat.of X).singularHomology₀ε akY)
  infer_instance
def gjF (f : C(X, Y)) [PathConnectedSpace Y] :
    kernel (HomologicalComplex.homologyMap (aju.map (TopCat.ofHom f)) 0) ≅
      kernel (bjZ X) := by
  let := dLJ Y
  exact (kernelCompMono _ (bjZ Y)).symm ≪≫
    kernelIsoOfEq (eGv f)
end Poincare.Topology
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
universe w v u
namespace Poincare.Topology
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [CategoryWithHomology C]
noncomputable def dwJ (R : C) (X : SSet.{w})
    {n : ℕ} (s t : X _⦋n + 1⦌)
    (n8 : ∀ i : Fin (n + 2), X.δ i s = X.δ i t) :
    R ⟶ X.homology R (n + 1) :=
  (X.chainComplex R).liftCycles (X.ιChainComplex s - X.ιChainComplex t) n (by simp)
    (i84 R X s t n8) ≫
      (X.chainComplex R).homologyπ (n + 1)
theorem g46 (R : C)
    {X Y : SSet.{w}} (f : X ⟶ Y) {n : ℕ} (s t : X _⦋n + 1⦌)
    (n8 : ∀ i : Fin (n + 2), X.δ i s = X.δ i t) :
    dwJ R X s t n8 ≫
      SSet.homologyMap f R (n + 1) =
        dwJ R Y (f.app _ s) (f.app _ t)
          (fun i => by rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, n8]) := by
  unfold dwJ SSet.homologyMap
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap]
  simp only [Preadditive.sub_comp, SSet.ι_chainComplexMap_f]
theorem gjX (R : C)
    (X : SSet.{w}) {n : ℕ} (s t s' t' : X _⦋n + 1⦌)
    (n8 : ∀ i : Fin (n + 2), X.δ i s = X.δ i t)
    (cEy : ∀ i : Fin (n + 2), X.δ i s' = X.δ i t')
    (b : R ⟶ (X.chainComplex R).X (n + 2))
    (hb : (X.ιChainComplex s - X.ιChainComplex t) -
      (X.ιChainComplex s' - X.ιChainComplex t') =
        b ≫ (X.chainComplex R).d (n + 2) (n + 1)) :
    dwJ R X s t n8 =
      dwJ R X s' t' cEy := by
  let z := (X.chainComplex R).liftCycles (X.ιChainComplex s - X.ιChainComplex t) n
    (by simp) (i84 R X s t n8)
  let z' := (X.chainComplex R).liftCycles (X.ιChainComplex s' - X.ιChainComplex t') n
    (by simp) (i84 R X s' t' cEy)
  have hlift : z - z' = b ≫ (X.chainComplex R).toCycles (n + 2) (n + 1) := by
    apply (cancel_mono ((X.chainComplex R).iCycles (n + 1))).mp
    simpa only [z, z', Preadditive.sub_comp, HomologicalComplex.liftCycles_i,
      Category.assoc, HomologicalComplex.toCycles_i] using hb
  change z ≫ _ = z' ≫ _
  apply sub_eq_zero.mp
  rw [← Preadditive.sub_comp, hlift, Category.assoc,
    HomologicalComplex.toCycles_comp_homologyπ, comp_zero]
noncomputable def bRy (R : C) (X : TopCat.{w})
    {n : ℕ} (s : (TopCat.toSSet.obj X) _⦋n + 1⦌) (x : X)
    (n8 : ∀ i : Fin (n + 2),
      (TopCat.toSSet.obj X).δ i s = aPm X n x) :
    R ⟶ (TopCat.toSSet.obj X).homology R (n + 1) :=
  dwJ R (TopCat.toSSet.obj X) s
    (aPm X (n + 1) x)
    (fun i => (n8 i).trans (g2T X x i).symm)
theorem g48 (R : C) {X Y : TopCat.{w}}
    {f g : X ⟶ Y} (H : TopCat.Homotopy f g) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n + 1⦌) (y : Y)
    (hf : ∀ i : Fin (n + 2),
      (TopCat.toSSet.obj Y).δ i ((TopCat.toSSet.map f).app _ s) =
        aPm Y n y)
    (hg : ∀ i : Fin (n + 2),
      (TopCat.toSSet.obj Y).δ i ((TopCat.toSSet.map g).app _ s) =
        aPm Y n y)
    (n8 : ∀ (i : Fin (n + 2)) (t : unitInterval)
      (z : stdSimplex ℝ (Fin (n + 1))),
      H (t, X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i s) z) = y) :
    bRy R Y ((TopCat.toSSet.map f).app _ s) y hf =
      bRy R Y ((TopCat.toSSet.map g).app _ s) y hg := by
  obtain ⟨b, hb⟩ := g47 R H s y n8
  unfold bRy
  apply gjX R _ _ _ _ _ _ _ b
  rw [← hb]
  abel
theorem g2S (R : C) {X Y : TopCat.{w}}
    (f : X ⟶ Y) {n : ℕ} (s : (TopCat.toSSet.obj X) _⦋n + 1⦌) (x : X)
    (n8 : ∀ i : Fin (n + 2),
      (TopCat.toSSet.obj X).δ i s = aPm X n x) :
    bRy R X s x n8 ≫
      SSet.homologyMap (TopCat.toSSet.map f) R (n + 1) =
        bRy R Y ((TopCat.toSSet.map f).app _ s) (f x)
          (fun i => by
            rw [← SSet.δ_naturality_apply, n8, slB]) := by
  unfold bRy
  simpa only [slB] using
    g46 R (TopCat.toSSet.map f)
      s (aPm X (n + 1) x)
      (fun i => (n8 i).trans (g2T X x i).symm)
theorem ghM (R : C) (X : TopCat.{w})
    {n : ℕ} (x : X) :
    bRy R X (aPm X (n + 1) x) x
      (g2T X x) = 0 := by
  have hlift : ((TopCat.toSSet.obj X).chainComplex R).liftCycles
      (0 : R ⟶ ((TopCat.toSSet.obj X).chainComplex R).X (n + 1)) n
      (by simp) (by simp) = 0 := by
    apply (cancel_mono (((TopCat.toSSet.obj X).chainComplex R).iCycles (n + 1))).mp
    simp only [HomologicalComplex.liftCycles_i, zero_comp]
  simp only [bRy, dwJ,
    sub_self, hlift, zero_comp]
theorem g2Q (R : C) (X : TopCat.{w})
    {n : ℕ} (s t : (TopCat.toSSet.obj X) _⦋n + 1⦌) (x : X)
    (hs : ∀ i : Fin (n + 2),
      (TopCat.toSSet.obj X).δ i s = aPm X n x)
    (ht : ∀ i : Fin (n + 2),
      (TopCat.toSSet.obj X).δ i t = aPm X n x)
    (H : ContinuousMap.Homotopy (X.toSSetObjEquiv _ s) (X.toSSetObjEquiv _ t))
    (fq : ∀ (i : Fin (n + 2)) (time : unitInterval)
      (z : stdSimplex ℝ (Fin (n + 1))), H (time, stdSimplex.map i.succAbove z) = x) :
    bRy R X s x hs = bRy R X t x ht := by
  let D : TopCat.{w} := SimplexCategory.toTop.obj ⦋n + 1⦌
  let nJY : (TopCat.toSSet.obj D) _⦋n + 1⦌ := ⟨𝟙 D⟩
  let aeSN : TopCat.Homotopy (s.down : D ⟶ X) (t.down : D ⟶ X) :=
    H.compContinuousMap ⟨Homeomorph.ulift, Homeomorph.ulift.continuous⟩
  have hleft : (TopCat.toSSet.map s.down).app _ nJY = s :=
    ULift.ext _ _ (Category.id_comp s.down)
  have hright : (TopCat.toSSet.map t.down).app _ nJY = t :=
    ULift.ext _ _ (Category.id_comp t.down)
  have alR := g48 R aeSN
    nJY x (fun i => by rw [hleft]; exact hs i)
    (fun i => by rw [hright]; exact ht i) (fun i time z => fq i time z)
  simpa only [hleft, hright] using alR
end Poincare.Topology
end
section
open Set Filter ContinuousLinearMap MeasureTheory
open scoped Convolution NNReal ContDiff Topology
namespace Poincare
variable {E : Type*} [Qb E] [Qj ℝ E]
  [FiniteDimensional ℝ E] [Qk E] [Qu E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
theorem ad5I {f : E → ℝ} (hf : Qm f)
    (φ : ContDiffBump (0 : E)) {x v : E} {t c : ℝ}
    (hbound : ∀ y ∈ Metric.ball x φ.rOut, f (y + t • v) - f y ≤ c) :
    (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) (x + t • v) -
      (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x ≤ c := by
  have hi : ConvolutionExists (φ.normed μ) f (lsmul ℝ ℝ) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) (φ.contDiff_normed (n := 0)).continuous.locallyIntegrable hf
  simp only [ConvolutionExists, ConvolutionExistsAt, lsmul_apply, smul_eq_mul] at hi
  simp only [convolution_def, lsmul_apply, smul_eq_mul]
  rw [← integral_sub (hi _) (hi _)]
  calc
    _ ≤ ∫ z, φ.normed μ z * c ∂μ := by
      apply integral_mono ((hi _).sub (hi _)) (φ.integrable_normed.mul_const _)
      intro z
      dsimp only [Pi.sub_apply]
      rw [← mul_sub]
      by_cases hz : z ∈ Metric.ball (0 : E) φ.rOut
      · apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed z)
        have hy : x - z ∈ Metric.ball x φ.rOut := by
          simpa only [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left,
            norm_neg, sub_zero] using hz
        have heq : x + t • v - z = (x - z) + t • v := by abel
        simpa only [heq] using hbound (x - z) hy
      · have hzero : φ.normed μ z = 0 := by
          by_contra hn
          apply hz
          rw [← φ.support_normed_eq (μ := μ)]
          exact hn
        simp only [hzero, zero_mul, le_refl]
    _ = c := by rw [integral_mul_const, φ.integral_normed, one_mul]
theorem sad
    {f : E → ℝ} (hf : Qm f) (φ : ContDiffBump (0 : E))
    {x v : E} {c r : ℝ} (hr : 0 < r)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) r, ∀ y ∈ Metric.ball x φ.rOut,
      f (y + t • v) - f y ≤ t * c) :
    fderiv ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x v ≤ c := by
  let u := φ.normed μ ⋆[lsmul ℝ ℝ, μ] f
  have hu : Qh ℝ ∞ u :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _
      φ.contDiff_normed hf.locallyIntegrable
  have w8 : Qn (fun t : ℝ => x + t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hderiv : Qn (fun t : ℝ => u (x + t • v)) (fderiv ℝ u x v) 0 := by
    simpa only [Function.comp_def] using
      (hu.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 w8
        (by simp only [zero_smul, add_zero])
  apply le_of_tendsto hderiv.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with t ht htr
  have ht0 : 0 < t := ht
  have hinc := ad5I μ hf φ (hbound t ⟨ht0, htr⟩)
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  exact (inv_mul_le_iff₀ ht0).mpr hinc
end Poincare
namespace Poincare
end Poincare
end
section
open Set
open scoped ContDiff
namespace Poincare
noncomputable def bH8 (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) : ℝ :=
  (x + y - bsJ δ hδ (x - y)) / 2
theorem ad5A (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    bH8 δ hδ x y = bH8 δ hδ y x := by
  unfold bH8
  rw [show y - x = -(x - y) by ring, saa]
  ring
private theorem nAI (x y : ℝ) : min x y = (x + y - |x - y|) / 2 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
theorem ad5B (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    bH8 δ hδ x y ≤ min x y := by
  rw [nAI]
  unfold bH8
  linarith [ad5C δ hδ (x - y)]
theorem nAJ (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    min x y - δ / 2 ≤ bH8 δ hδ x y := by
  rw [nAI]
  unfold bH8
  linarith [ad5D δ hδ (x - y)]
theorem sac (δ : ℝ) (hδ : 0 < δ) {x y : ℝ}
    (hxy : δ ≤ |x - y|) : bH8 δ hδ x y = min x y := by
  rw [bH8, ad5E δ hδ hxy, nAI]
theorem ad5F (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    Qn (fun t => bH8 δ hδ t y)
      ((1 - deriv (bsJ δ hδ) (x - y)) / 2) x := by
  have ha := ((gqg δ hδ).differentiable (by simp) (x - y)).hasDerivAt
  simpa +instances only [bH8, Function.comp_def, Pi.sub_apply, id_eq, mul_one] using
    (((hasDerivAt_id x).add_const y).sub
      (ha.comp x ((hasDerivAt_id x).sub_const y))).div_const 2
theorem ad5G (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    Qn (bH8 δ hδ x)
      ((1 + deriv (bsJ δ hδ) (x - y)) / 2) y := by
  have ha := ((gqg δ hδ).differentiable (by simp) (x - y)).hasDerivAt
  change Qn (fun t => (x + t - bsJ δ hδ (x - t)) / 2) _ y
  simpa +instances only [bH8, Function.comp_def, Pi.sub_apply, id_eq,
    mul_neg, mul_one, sub_neg_eq_add] using
    (((hasDerivAt_id y).const_add x).sub
      (ha.comp y ((hasDerivAt_id y).const_sub x))).div_const 2
end Poincare
end
section
set_option autoImplicit true
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus.Morse
def eAk (u v w : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (u x * (x.1 + v x * x.2), w x * x.2)
def jcy (u v w : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (u • (ContinuousLinearMap.fst ℝ ℝ ℝ + v • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (w • ContinuousLinearMap.snd ℝ ℝ ℝ)
@[simp]
theorem sjh (u v w : ℝ) (x : ℝ × ℝ) :
    jcy u v w x = (u * (x.1 + v * x.2), w * x.2) := rfl
theorem aeLS {u v w : ℝ × ℝ → ℝ}
    (hu : Je ℝ u 0) (hv : Je ℝ v 0)
    (hw : Je ℝ w 0) :
    Qo (eAk u v w)
      (jcy (u 0) (v 0) (w 0)) 0 := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
  convert! (hu.hasFDerivAt.mul (hx.add (hv.hasFDerivAt.mul hy))).prodMk
    (hw.hasFDerivAt.mul hy) using 1
  ext <;> simp [jcy]
theorem sji {u v w : ℝ} (hu : u ≠ 0) (hw : w ≠ 0) :
    Function.Bijective (jcy u v w) := by
  constructor
  · intro x y h
    have kJ := congrArg Prod.snd h
    have fO := congrArg Prod.fst h
    simp only [sjh] at fO kJ
    have hxy : x.2 = y.2 := (mul_left_cancel₀ hw kJ)
    apply Prod.ext
    · rw [hxy] at fO
      exact add_right_cancel (mul_left_cancel₀ hu fO)
    · exact hxy
  · intro y
    refine ⟨(y.1 / u - v * (y.2 / w), y.2 / w), ?_⟩
    ext <;> simp only [sjh]
    · field_simp
      ring
    · exact mul_div_cancel₀ _ hw
theorem mup {u v w : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (h0 : (0 : ℝ × ℝ) ∈ U)
    (hu : Qe ℝ ∞ u U) (hv : Qe ℝ ∞ v U)
    (hw : Qe ℝ ∞ w U) (hu0 : u 0 ≠ 0) (hw0 : w 0 ≠ 0) :
    ∃ e : Ql (ℝ × ℝ) (ℝ × ℝ),
      (0 : ℝ × ℝ) ∈ e.source ∧ e 0 = 0 ∧ e.source ⊆ U ∧
      (e : (ℝ × ℝ) → ℝ × ℝ) = eAk u v w ∧
      Qe ℝ ∞ e e.source ∧ Qe ℝ ∞ e.symm e.target := by
  let g := eAk u v w
  have hg : Qe ℝ ∞ g U :=
    (hu.mul (contDiff_fst.contDiffOn.add (hv.mul contDiff_snd.contDiffOn))).prodMk
      (hw.mul contDiff_snd.contDiffOn)
  have hg0 : Jc ℝ ∞ g 0 := hg.contDiffAt (hU.mem_nhds h0)
  let A := ContinuousLinearEquiv.ofBijective
    (jcy (u 0) (v 0) (w 0))
    (LinearMap.ker_eq_bot.mpr (sji hu0 hw0).1)
    (LinearMap.range_eq_top.mpr (sji hu0 hw0).2)
  have hd : Qo g (A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) 0 := by
    convert! aeLS
      ((hu.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp))
      ((hv.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp))
      ((hw.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp)) using 1
  let Q := hg0.toOpenPartialHomeomorph g hd (by simp)
  let N : Set (ℝ × ℝ) := U ∩ (fderiv ℝ g) ⁻¹'
    range ((↑) : ((ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ × ℝ)
  have hN : IsOpen N :=
    (hg.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen
  have h0N : (0 : ℝ × ℝ) ∈ N := ⟨h0, A, hd.fderiv.symm⟩
  let e := Q.restrOpen N hN
  have hes : e.source ⊆ U := fun _ hx => hx.2.1
  refine ⟨e, ⟨hg0.mem_toOpenPartialHomeomorph_source hd (by simp), h0N⟩,
    ?_, hes, rfl, hg.mono hes, ?_⟩
  · change eAk u v w 0 = 0
    simp [eAk]
  · intro y hy
    have hx := e.map_target hy
    obtain ⟨C, hC⟩ := hx.2.2
    have ghf := hg.contDiffAt (hU.mem_nhds (hes hx))
    apply (e.contDiffAt_symm hy (f₀' := C) ?_ ghf).contDiffWithinAt
    rw [hC]
    exact (ghf.differentiableAt (by simp)).hasFDerivAt
theorem aeLT {a b c x y : ℝ} (ha : a ≠ 0) :
    a * x ^ 2 + 2 * b * x * y + c * y ^ 2 =
      a * (x + b / a * y) ^ 2 + (c - b ^ 2 / a) * y ^ 2 := by
  field_simp
  ring
theorem aeLU {a b c x y s t : ℝ}
    (hs : s ^ 2 = 1) (ht : t ^ 2 = 1)
    (ha : 0 < s * a) (hc : 0 < t * (c - b ^ 2 / a)) :
    a * x ^ 2 + 2 * b * x * y + c * y ^ 2 =
      s * (Real.sqrt (s * a) * (x + b / a * y)) ^ 2 +
      t * (Real.sqrt (t * (c - b ^ 2 / a)) * y) ^ 2 := by
  have hane : a ≠ 0 := by intro h; simp [h] at ha
  rw [aeLT hane]
  rw [mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le]
  calc
    _ = s ^ 2 * a * (x + b / a * y) ^ 2 + t ^ 2 * (c - b ^ 2 / a) * y ^ 2 := by
      rw [hs, ht]
      ring
    _ = _ := by ring
private theorem sjj {a : ℝ} (ha : a ≠ 0) :
    ∃ s : ℝ, (s = -1 ∨ s = 1) ∧ s ^ 2 = 1 ∧ 0 < s * a := by
  rcases lt_or_gt_of_ne ha with h | h
  · exact ⟨-1, Or.inl rfl, by norm_num, by nlinarith⟩
  · exact ⟨1, Or.inr rfl, by norm_num, by simpa⟩
theorem aeLR
    {a b c : ℝ × ℝ → ℝ} (ha : Qh ℝ ∞ a)
    (hb : Qh ℝ ∞ b) (hc : Qh ℝ ∞ c)
    (ha0 : a 0 ≠ 0) (hd0 : c 0 - b 0 ^ 2 / a 0 ≠ 0) :
    ∃ (e : Ql (ℝ × ℝ) (ℝ × ℝ)) (s t : ℝ),
      (s = -1 ∨ s = 1) ∧ (t = -1 ∨ t = 1) ∧
      (0 : ℝ × ℝ) ∈ e.source ∧ e 0 = 0 ∧
      Qe ℝ ∞ e e.source ∧ Qe ℝ ∞ e.symm e.target ∧
      ∀ x ∈ e.source,
        a (e x) * (e x).1 ^ 2 + 2 * b (e x) * (e x).1 * (e x).2 +
          c (e x) * (e x).2 ^ 2 = s * x.1 ^ 2 + t * x.2 ^ 2 := by
  obtain ⟨s, hs, hs2, hsa⟩ := sjj ha0
  obtain ⟨t, ht, ht2, htd⟩ := sjj hd0
  let d : ℝ × ℝ → ℝ := fun x => c x - b x ^ 2 / a x
  let W : Set (ℝ × ℝ) := (fun x => s * a x) ⁻¹' Ioi 0
  have hW : IsOpen W := isOpen_Ioi.preimage (continuous_const.mul ha.continuous)
  have han : ∀ x ∈ W, a x ≠ 0 := by
    intro x hx hax
    change 0 < s * a x at hx
    simp [hax] at hx
  have hd : Qe ℝ ∞ d W :=
    hc.contDiffOn.sub ((hb.contDiffOn.pow 2).div ha.contDiffOn han)
  let U : Set (ℝ × ℝ) := W ∩ (fun x => t * d x) ⁻¹' Ioi 0
  have hU : IsOpen U :=
    (continuousOn_const.mul hd.continuousOn).isOpen_inter_preimage hW isOpen_Ioi
  have h0 : (0 : ℝ × ℝ) ∈ U := ⟨hsa, htd⟩
  let u : ℝ × ℝ → ℝ := fun x => Real.sqrt (s * a x)
  let v : ℝ × ℝ → ℝ := fun x => b x / a x
  let w : ℝ × ℝ → ℝ := fun x => Real.sqrt (t * d x)
  have hu : Qe ℝ ∞ u U :=
    (contDiffOn_const.mul ha.contDiffOn).sqrt (fun x hx => ne_of_gt hx.1)
  have hv : Qe ℝ ∞ v U :=
    hb.contDiffOn.div ha.contDiffOn (fun x hx => han x hx.1)
  have hw : Qe ℝ ∞ w U :=
    (contDiffOn_const.mul (hd.mono inter_subset_left)).sqrt
      (fun x hx => ne_of_gt hx.2)
  obtain ⟨e, he0, as4, heU, fBq, he, hei⟩ :=
    mup hU h0 hu hv hw
      (ne_of_gt (Real.sqrt_pos.mpr hsa)) (ne_of_gt (Real.sqrt_pos.mpr htd))
  have cXo : (0 : ℝ × ℝ) ∈ e.target := as4 ▸ e.map_source he0
  refine ⟨e.symm, s, t, hs, ht, cXo, ?_, hei, he, ?_⟩
  · calc
      e.symm 0 = e.symm (e 0) := congrArg e.symm as4.symm
      _ = 0 := e.left_inv he0
  · intro x hx
    have hux := heU (e.map_target hx)
    have heq := aeLU (x := (e.symm x).1)
      (y := (e.symm x).2) hs2 ht2 hux.1 hux.2
    have hxy : eAk u v w (e.symm x) = x := by
      rw [← fBq]
      exact e.right_inv hx
    have hx1 := congrArg Prod.fst hxy
    have hx2 := congrArg Prod.snd hxy
    change u (e.symm x) * ((e.symm x).1 + v (e.symm x) * (e.symm x).2) = x.1 at hx1
    change w (e.symm x) * (e.symm x).2 = x.2 at hx2
    simpa only [← hx1, ← hx2] using heq
end Poincare.Analysis.Calculus.Morse
end
end
section
set_option autoImplicit true
open MeasureTheory Set
open scoped ContDiff
namespace Poincare.Analysis
theorem aeL0
    {E : Type*} [Qb E] [Qj ℝ E]
    [FiniteDimensional ℝ E] {V : Set E} (hV : IsOpen V)
    {f : E → ℝ} (hf : Qe ℝ ∞ f V) {n : ℕ}
    (hn : Module.finrank ℝ E < n + 1) :
    volume (f '' {x | x ∈ V ∧ ∀ k, 1 ≤ k → k ≤ n →
      iteratedFDeriv ℝ k f x = 0}) = 0 := by
  exact aeL9 hV hf (fun x hx => hx.1)
    (Nat.lt_succ_iff.mp hn) (fun x hx => hx.2)
end Poincare.Analysis
end
section
open Filter Set
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
private theorem aeLs
    (s : ℕ → ℕ → ℕ) (hs : ∀ i, Jd (s i))
    (hstep : ∀ i n, ∃ k, n ≤ k ∧ s (i + 1) n = s i k) :
    ∃ σ : ℕ → ℕ, Jd σ ∧
      ∀ i N, ∀ᶠ j : ℕ in atTop, ∃ k, N ≤ k ∧ σ j = s i k := by
  have hrows (i j : ℕ) (hij : i ≤ j) (n : ℕ) :
      ∃ k, n ≤ k ∧ s j n = s i k := by
    induction j, hij using Nat.le_induction generalizing n with
    | base => exact ⟨n, le_rfl, rfl⟩
    | succ j hij ih =>
      obtain ⟨k, hnk, hk⟩ := hstep j n
      obtain ⟨l, hkl, hl⟩ := ih k
      exact ⟨l, hnk.trans hkl, hk.trans hl⟩
  let σ : ℕ → ℕ := fun j => s (j + 1) j
  have hσ : Jd σ := by
    apply strictMono_nat_of_lt_succ
    intro j
    obtain ⟨k, hjk, hk⟩ := hstep (j + 1) (j + 1)
    change s (j + 1) j < s (j + 1 + 1) (j + 1)
    rw [hk]
    exact hs (j + 1) ((Nat.lt_succ_self j).trans_le hjk)
  refine ⟨σ, hσ, fun i N => ?_⟩
  filter_upwards [eventually_ge_atTop (max i N)] with j hj
  have hij : i ≤ j + 1 :=
    ((le_max_left i N).trans hj).trans (Nat.le_succ j)
  obtain ⟨k, hjk, hk⟩ := hrows i (j + 1) hij j
  exact ⟨k, ((le_max_right i N).trans hj).trans hjk, hk⟩
theorem llP
    {d : ℕ → ℕ} {E : ℕ → Type*}
    [∀ i, Qb (E i)] [∀ i, Qj ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    {Ω : (i : ℕ) → Set (Qa ℝ (Fin (d i)))}
    (hΩ : ∀ i, IsOpen (Ω i))
    (f : (i : ℕ) → ℕ → Qa ℝ (Fin (d i)) → E i)
    (hf : ∀ i j, Qe ℝ ∞ (f i j) (Ω i))
    (hbound : ∀ i, ax4 (Ω i) (f i)) :
    ∃ σ : ℕ → ℕ, Jd σ ∧
      ∃ F : (i : ℕ) → Qa ℝ (Fin (d i)) → E i,
        (∀ i, Qe ℝ ∞ (F i) (Ω i)) ∧
        ∀ (i m : ℕ) (K : Set (Qa ℝ (Fin (d i)))),
          Qt K → K ⊆ Ω i →
            Jg
              (fun j x ↦ iteratedFDeriv ℝ m (f i (σ j)) x)
              (iteratedFDeriv ℝ m (F i)) atTop K := by
  classical
  let step (i : ℕ) (σ : {σ : ℕ → ℕ // Jd σ}) :
      siZ (Ω i) (fun j => f i (σ.val j)) :=
    Classical.choice (gF3 (hΩ i)
      (fun j => f i (σ.val j)) (fun j => hf i (σ.val j)) (by
        intro K hK hKΩ m
        obtain ⟨B, hB⟩ := hbound i K hK hKΩ m
        exact ⟨B, σ.property.tendsto_atTop.eventually hB⟩))
  let row : ℕ → {σ : ℕ → ℕ // Jd σ} := fun i =>
    Nat.rec ⟨id, strictMono_id⟩
      (fun i σ => ⟨σ.val ∘ (step i σ).subsequence,
        σ.property.comp (step i σ).ahP⟩) i
  have sjb (i n : ℕ) :
      (row (i + 1)).val n =
        (row i).val ((step i (row i)).subsequence n) := rfl
  obtain ⟨σ, hσ, htail⟩ := aeLs
    (fun i => (row i).val) (fun i => (row i).property) (fun i n =>
      ⟨(step i (row i)).subsequence n,
        (step i (row i)).ahP.id_le n, sjb i n⟩)
  refine ⟨σ, hσ, fun i => (step i (row i)).limit,
    fun i => (step i (row i)).jQj, ?_⟩
  intro i m K hK hKΩ V hV
  have hlim := (step i (row i)).fl5 m K hK hKΩ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim V hV)
  filter_upwards [htail (i + 1) N] with j hj
  obtain ⟨k, hNk, hjk⟩ := hj
  simpa only [hjk, sjb] using hN k hNk
end Poincare.Analysis.Calculus
end
section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
theorem evL
    {X Y : Type*} [Qg X] [Qx Y] [LocallyCompactSpace Y]
    {K : Set X} (hK : Qt K) {U : Set Y} (hU : IsOpen U)
    {g : X → Y} (hg : Qi g K) (hgU : MapsTo g K U)
    {aa1 : ℕ → X → Y} (hconv : Jg aa1 g atTop K) :
    ∃ T : Set Y, Qt T ∧ T ⊆ U ∧ ∀ᶠ k in atTop, MapsTo (aa1 k) K T := by
  obtain ⟨T, hT, _, hgT, hTU⟩ := exists_compact_closed_between
    (hK.image_of_continuousOn hg) hU (image_subset_iff.mpr hgU)
  obtain ⟨ε, hε, hεT⟩ := (hK.image_of_continuousOn hg).exists_thickening_subset_open
    isOpen_interior hgT
  refine ⟨T, hT, hTU, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv ε hε] with k hk x hx
  apply interior_subset (hεT (Metric.mem_thickening_iff.mpr ?_))
  exact ⟨g x, mem_image_of_mem g hx, by simpa only [dist_comm] using hk x hx⟩
variable {E F G : Type*}
  [Qb E] [Qj ℝ E]
  [Qb F] [Qj ℝ F]
  [Qb G] [Qj ℝ G]
theorem cyN
    {f : E → F} {g : F → G} {x : E}
    (hf : Jc ℝ ∞ f x) (hg : Jc ℝ ∞ g (f x))
    (m : ℕ) {A B : ℝ}
    (hA : ∀ l, l ≤ m → ‖iteratedFDeriv ℝ l g (f x)‖ ≤ A)
    (hB : ∀ l, 1 ≤ l → l ≤ m → ‖iteratedFDeriv ℝ l f x‖ ≤ B ^ l) :
    ‖iteratedFDeriv ℝ m (g ∘ f) x‖ ≤ m.factorial * A * B ^ m := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (m : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (m : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨s', hs's, kfK, hxs'⟩ := mem_nhds_iff.mp hs
  obtain ⟨t', ht't, gSR, hft'⟩ := mem_nhds_iff.mp ht
  obtain ⟨v, hv, hvo, hxv⟩ := mem_nhds_iff.mp
    (inter_mem (kfK.mem_nhds hxs') (hf.continuousAt.preimage_mem_nhds (gSR.mem_nhds hft')))
  have hmap : MapsTo f v t' := fun _ hx => (hv hx).2
  have hb := norm_iteratedFDerivWithin_comp_le (hgt.mono ht't)
    (hfs.mono (fun _ hy => hs's (hv hy).1)) (le_refl (m : ℕ∞ω))
    gSR.uniqueDiffOn hvo.uniqueDiffOn hmap hxv
    (C := A) (D := B) (fun l hl => ?_) (fun l hl hlm => ?_)
  · simpa only [iteratedFDerivWithin_of_isOpen _ hvo hxv] using hb
  · simpa only [iteratedFDerivWithin_of_isOpen _ gSR hft'] using hA l hl
  · simpa only [iteratedFDerivWithin_of_isOpen _ hvo hxv] using hB l hl hlm
theorem dDl
    {f : E → ℝ} {g : E → F} {x : E}
    (hf : Jc ℝ ∞ f x) (hg : Jc ℝ ∞ g x) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => f y • g y) x‖ ≤
      ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
        ‖iteratedFDeriv ℝ l f x‖ * ‖iteratedFDeriv ℝ (m - l) g x‖ := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (m : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (m : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨v, hv, hvo, hxv⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have h := norm_iteratedFDerivWithin_smul_le
    (hfs.mono (fun _ hy => (hv hy).1)) (hgt.mono (fun _ hy => (hv hy).2))
    hvo.uniqueDiffOn hxv (le_refl (m : ℕ∞ω))
  simpa only [iteratedFDerivWithin_of_isOpen _ hvo hxv] using h
variable {d : ℕ} {Ω : Set (Qa ℝ (Fin d))}
theorem sjc
    (hΩ : IsOpen Ω) {f : Qa ℝ (Fin d) → F}
    (hf : Qe ℝ ∞ f Ω) :
    ax4 Ω (fun _ : ℕ => f) := by
  intro K hK hKΩ m
  have hc : Qi (iteratedFDeriv ℝ m f) K := fun x hx =>
    ((hf.contDiffAt (hΩ.mem_nhds (hKΩ hx))).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨B, Eventually.of_forall (fun _ => hB)⟩
theorem ax4.bp8
    {f : ℕ → Qa ℝ (Fin d) → F}
    (hf : ax4 Ω f)
    {K : Set (Qa ℝ (Fin d))} (hK : Qt K) (hKΩ : K ⊆ Ω) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop, ∀ l, l ≤ m → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ l (f k) x‖ ≤ B := by
  classical
  choose C hC using fun l : Fin (m + 1) => hf K hK hKΩ l
  let B := ∑ l, max (C l) 0
  refine ⟨B, Finset.sum_nonneg (fun l _ => le_max_right _ _), ?_⟩
  filter_upwards [eventually_all.mpr hC] with k hk l hl x hx
  let j : Fin (m + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
  exact (hk j x hx).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun q _ => le_max_right (C q) 0) (Finset.mem_univ j)))
theorem ax4.aeLt
    {f : ℕ → Qa ℝ (Fin d) → Qa ℝ (Fin d)}
    (hf : ax4 Ω f)
    (hlocal : ∀ x ∈ Ω, ∃ W : Set (Qa ℝ (Fin d)), IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qe ℝ ∞ (f k) W)
    {χ : Qa ℝ (Fin d) → ℝ} (hχ : Qh ℝ ∞ χ)
    (hχΩ : tsupport χ ⊆ Ω) :
    ax4 univ (fun k x => x + χ x • (f k x - x)) := by
  intro K hK _ m
  let S := K ∩ tsupport χ
  have hS : Qt S := hK.inter_right isClosed_closure
  have hSΩ : S ⊆ Ω := fun _ hx => hχΩ hx.2
  obtain ⟨A, hA0, hA⟩ := hf.bp8 hS hSΩ m
  obtain ⟨B, hB0, hB⟩ :=
    (sjc isOpen_univ
      (contDiff_id.contDiffOn (𝕜 := ℝ) (E := Qa ℝ (Fin d)) (n := ∞))).bp8
      hK (subset_univ K) m
  obtain ⟨C, hC0, hC⟩ :=
    (sjc isOpen_univ hχ.contDiffOn).bp8
      hS (subset_univ S) m
  let Q := ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) * C * (A + B)
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun l _ => by positivity)
  refine ⟨B + Q, ?_⟩
  filter_upwards [hA, hB, hC,
    gjA hS hSΩ hlocal]
    with k hkA hkB hkC hks x hx
  by_cases hxs : x ∈ tsupport χ
  · have hxS : x ∈ S := ⟨hx, hxs⟩
    have hdiff := hks x hxS
    have hsub (l : ℕ) (hl : l ≤ m) :
        ‖iteratedFDeriv ℝ l (fun y => f k y - y) x‖ ≤ A + B := by
      change ‖iteratedFDeriv ℝ l (f k - id) x‖ ≤ A + B
      rw [iteratedFDeriv_sub_apply (hdiff.of_le (by exact_mod_cast le_top))
        (contDiffAt_id : ContDiffAt ℝ (l : ℕ∞ω) id x)]
      exact (norm_sub_le _ _).trans (add_le_add (hkA l hl x hxS) (hkB l hl x hx))
    have hsmul := dDl hχ.contDiffAt
      (hdiff.sub contDiffAt_id) m
    have aeLu : ‖iteratedFDeriv ℝ m (fun y => χ y • (f k y - y)) x‖ ≤ Q := by
      refine hsmul.trans (Finset.sum_le_sum fun l hl => ?_)
      have hlm := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hkC l hlm x hxS) (by positivity))
        (hsub (m - l) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    change ‖iteratedFDeriv ℝ m (id + (fun y => χ y • (f k y - y))) x‖ ≤ B + Q
    rw [iteratedFDeriv_add_apply (i := m) (f := id) (g := fun y => χ y • (f k y - y)) contDiffAt_id
      ((hχ.contDiffAt.smul (hdiff.sub contDiffAt_id)).of_le (by exact_mod_cast le_top))]
    exact (norm_add_le _ _).trans (add_le_add (hkB m le_rfl x hx) aeLu)
  · have heq : (fun y => y + χ y • (f k y - y)) =ᶠ[𝓝 x] id := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxs] with y hy
      simp only [Pi.zero_apply] at hy
      simp [hy]
    rw [(heq.iteratedFDeriv ℝ m).self_of_nhds]
    exact (hkB m le_rfl x hx).trans (le_add_of_nonneg_right hQ)
theorem ax4.comp
    {V : Set (Qa ℝ (Fin d))} (hΩ : IsOpen Ω)
    {f g : ℕ → Qa ℝ (Fin d) → Qa ℝ (Fin d)}
    {G : Qa ℝ (Fin d) → Qa ℝ (Fin d)}
    (hf : ax4 Ω f)
    (hg : ax4 V g)
    (hG : Qi G V) (hGΩ : MapsTo G V Ω)
    (hconv : ∀ K, Qt K → K ⊆ V → Jg g G atTop K)
    (bmT : ∀ x ∈ Ω, ∃ W : Set (Qa ℝ (Fin d)), IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qe ℝ ∞ (f k) W)
    (bMm : ∀ x ∈ V, ∃ W : Set (Qa ℝ (Fin d)), IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qe ℝ ∞ (g k) W) :
    ax4 V (fun k => f k ∘ g k) := by
  intro K hK hKV m
  obtain ⟨T, hT, hTΩ, hmap⟩ := evL hK hΩ
    (hG.mono hKV) (hGΩ.mono_left hKV) (hconv K hK hKV)
  obtain ⟨A, _, hA⟩ := hf.bp8 hT hTΩ m
  obtain ⟨B, _, hB⟩ := hg.bp8 hK hKV m
  refine ⟨m.factorial * A * (max B 1) ^ m, ?_⟩
  filter_upwards [hmap, hA, hB,
    gjA hT hTΩ bmT,
    gjA hK hKV bMm]
    with k a29 hkA hkB hkf hkg x hx
  apply cyN (hkg x hx) (hkf _ (a29 hx)) m
    (fun l hl => hkA l hl _ (a29 hx))
  intro l hl hlm
  exact (hkB l hlm x hx).trans ((le_max_left _ _).trans
    (le_self_pow₀ (le_max_right B 1) (Nat.ne_of_gt hl)))
theorem qkK
    {V : Set (Qa ℝ (Fin d))} (hΩ : IsOpen Ω) (hV : IsOpen V)
    {f g : ℕ → Qa ℝ (Fin d) → Qa ℝ (Fin d)}
    {G : Qa ℝ (Fin d) → Qa ℝ (Fin d)}
    (hG : Qi G V) (hGΩ : MapsTo G V Ω)
    (hconv : ∀ K, Qt K → K ⊆ V → Jg g G atTop K)
    (bmT : ∀ x ∈ Ω, ∃ W : Set (Qa ℝ (Fin d)), IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qe ℝ ∞ (f k) W)
    (bMm : ∀ x ∈ V, ∃ W : Set (Qa ℝ (Fin d)), IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qe ℝ ∞ (g k) W) :
    ∀ x ∈ V, ∃ W : Set (Qa ℝ (Fin d)), IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      ∀ᶠ k in atTop, Qe ℝ ∞ (f k ∘ g k) W := by
  intro x hx
  obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_between isCompact_singleton hV
    (singleton_subset_iff.mpr hx)
  obtain ⟨T, hT, hTΩ, hmap⟩ := evL hK hΩ
    (hG.mono hKV) (hGΩ.mono_left hKV) (hconv K hK hKV)
  refine ⟨interior K, isOpen_interior, hxK (mem_singleton x), interior_subset.trans hKV, ?_⟩
  filter_upwards [hmap,
    gjA hT hTΩ bmT,
    gjA hK hKV bMm]
    with k a29 hkf hkg y hy
  exact ((hkf _ (a29 (interior_subset hy))).comp y
    (hkg y (interior_subset hy))).contDiffWithinAt
theorem eaI
    (hΩ : IsOpen Ω) {f : ℕ → Qa ℝ (Fin d) → F}
    {F₀ : Qa ℝ (Fin d) → F} (hF : Qe ℝ ∞ F₀ Ω)
    (nQ : ∀ m K, Qt K → K ⊆ Ω → Jg
      (fun k => iteratedFDeriv ℝ m (f k)) (iteratedFDeriv ℝ m F₀) atTop K) :
    ax4 Ω f := by
  intro K hK hKΩ m
  have hc : Qi (iteratedFDeriv ℝ m F₀) K := fun x hx =>
    ((hF.contDiffAt (hΩ.mem_nhds (hKΩ hx))).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨1 + B, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (nQ m K hK hKΩ) 1 zero_lt_one]
    with k hk x hx
  have hn : ‖iteratedFDeriv ℝ m (f k) x - iteratedFDeriv ℝ m F₀ x‖ ≤ 1 := by
    simpa only [dist_eq_norm, norm_sub_rev] using (hk x hx).le
  calc
    _ = ‖iteratedFDeriv ℝ m (f k) x - iteratedFDeriv ℝ m F₀ x +
        iteratedFDeriv ℝ m F₀ x‖ := by rw [sub_add_cancel]
    _ ≤ ‖iteratedFDeriv ℝ m (f k) x - iteratedFDeriv ℝ m F₀ x‖ +
        ‖iteratedFDeriv ℝ m F₀ x‖ := norm_add_le _ _
    _ ≤ 1 + B := add_le_add hn (hB x hx)
end Poincare.Analysis.Calculus
end
section
set_option autoImplicit true
open Set MeasureTheory ContinuousLinearMap
open scoped Topology Convolution ContDiff NNReal
noncomputable section
namespace Poincare.Analysis.Convolution
section NormedGroup
variable {E : Type*} [Qb E] [Qk E] [Qu E]
theorem r9q
    (mu : Measure E) [mu.IsAddHaarMeasure]
    {κ f : E → ℝ} (hκ : Qm κ) (hκc : Qf κ)
    (hf : Qm f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) (x : E) :
    |(κ ⋆[lsmul ℝ ℝ, mu] f) x| ≤ B * ∫ y, |κ y| ∂mu := by
  have hint : Integrable (fun y => κ y * f (x - y)) mu :=
    (hκ.mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hκc.mul_right
  have arJ : Integrable (fun y => B * |κ y|) mu :=
    (hκ.abs.const_mul B).integrable_of_hasCompactSupport hκc.abs.mul_left
  simp only [convolution_def, lsmul_apply, smul_eq_mul]
  calc
    |∫ y, κ y * f (x - y) ∂mu| ≤ ∫ y, |κ y * f (x - y)| ∂mu := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (f := fun y => κ y * f (x - y)) (μ := mu))
    _ ≤ ∫ y, B * |κ y| ∂mu := by
      apply integral_mono_ae hint.norm arJ
      filter_upwards [] with y
      simpa [abs_mul, mul_comm] using mul_le_mul_of_nonneg_left (hB (x - y)) (abs_nonneg (κ y))
    _ = B * ∫ y, |κ y| ∂mu := integral_const_mul _ _
end NormedGroup
variable {E : Type*} [Qb E] [Qj ℝ E]
  [FiniteDimensional ℝ E] [Qk E] [Qu E]
theorem aes1
    (mu : Measure E) [mu.IsAddHaarMeasure]
    {q f ρ : E → ℝ} {L : ℝ≥0} (hq : Qq L q)
    (cfr : Qh ℝ 1 q) (hf : Qm f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (hρ : Qh ℝ 1 ρ) (hρc : Qf ρ)
    {r : ℝ} (hr : 0 < r) (v x : E) :
    |q x * ((fun y => fderiv ℝ (aqB ρ r) y v) ⋆[lsmul ℝ ℝ, mu] f) x -
      ((fun y => fderiv ℝ (aqB ρ r) y v) ⋆[lsmul ℝ ℝ, mu]
        (fun y => q y * f y)) x +
      (aqB ρ r ⋆[lsmul ℝ ℝ, mu] (fun y => fderiv ℝ q y v * f y)) x| ≤
      (L : ℝ) * B * ((∫ y, ‖y‖ * |fderiv ℝ ρ y v| ∂mu) +
        ‖v‖ * ∫ y, |ρ y| ∂mu) := by
  have jg : Qh ℝ 1 (aqB ρ r) :=
    contDiff_const.mul (hρ.comp (contDiff_id.const_smul r⁻¹))
  have hcompact : Qf (aqB ρ r) :=
    (hρc.comp_homeomorph (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))).mul_left
  have cG7 (y : E) : |fderiv ℝ q y v| ≤ (L : ℝ) * ‖v‖ := by
    simpa only [Real.norm_eq_abs] using ((fderiv ℝ q y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hq) (norm_nonneg v))
  have hprod (y : E) : |fderiv ℝ q y v * f y| ≤ (L : ℝ) * ‖v‖ * B := by
    rw [abs_mul]
    exact mul_le_mul (cG7 y) (hB y) (abs_nonneg _) (mul_nonneg L.coe_nonneg (norm_nonneg v))
  have dUj := r9q mu jg.continuous hcompact
    (((cfr.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hf) hprod x
  have habs : (fun y => |aqB ρ r y|) = aqB (fun y => |ρ y|) r := by
    funext y
    simp only [aqB, abs_mul, abs_inv, abs_pow, abs_of_pos hr]
  rw [habs, fAN mu _ hr] at dUj
  calc
    _ ≤ |q x * ((fun y => fderiv ℝ (aqB ρ r) y v) ⋆[lsmul ℝ ℝ, mu] f) x -
        ((fun y => fderiv ℝ (aqB ρ r) y v) ⋆[lsmul ℝ ℝ, mu]
          (fun y => q y * f y)) x| +
        |(aqB ρ r ⋆[lsmul ℝ ℝ, mu] (fun y => fderiv ℝ q y v * f y)) x| :=
      abs_add_le _ _
    _ ≤ (L : ℝ) * B * (∫ y, ‖y‖ * |fderiv ℝ ρ y v| ∂mu) +
        ((L : ℝ) * ‖v‖ * B) * ∫ y, |ρ y| ∂mu :=
      add_le_add (aesZ mu hq hf hB hρ hρc hr v x)
        dUj
    _ = _ := by ring
theorem ad3b
    (mu : Measure E) [mu.IsAddHaarMeasure] [mu.IsNegInvariant]
    {q f ρ : E → ℝ} {L : ℝ≥0} (hq : Qq L q)
    (cfr : Qh ℝ 1 q) (hf : Qm f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (hρ : Qh ℝ 1 ρ) (hρc : Qf ρ)
    {r : ℝ} (hr : 0 < r) (v x : E) :
    |q x * fderiv ℝ (aqB ρ r ⋆[lsmul ℝ ℝ, mu] f) x v -
      ((fun y => fderiv ℝ (aqB ρ r) y v) ⋆[lsmul ℝ ℝ, mu]
        (fun y => q y * f y)) x +
      (aqB ρ r ⋆[lsmul ℝ ℝ, mu] (fun y => fderiv ℝ q y v * f y)) x| ≤
      (L : ℝ) * B * ((∫ y, ‖y‖ * |fderiv ℝ ρ y v| ∂mu) +
        ‖v‖ * ∫ y, |ρ y| ∂mu) := by
  have jg : Qh ℝ 1 (aqB ρ r) :=
    contDiff_const.mul (hρ.comp (contDiff_id.const_smul r⁻¹))
  have hcompact : Qf (aqB ρ r) :=
    (hρc.comp_homeomorph (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))).mul_left
  rw [nAa mu hf jg hcompact]
  exact aes1 mu hq cfr hf hB hρ hρc hr v x
end Poincare.Analysis.Convolution
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology NNReal ENNReal
namespace Poincare.Analysis.Elliptic
variable {E : Type*} [Qb E] [Qj ℝ E]
  [FiniteDimensional ℝ E] [Qk E] [Qu E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
theorem yAS
    {U : Set E} (hU : IsOpen U) [IsFiniteMeasure (μ.restrict U)]
    {u : ℕ → E → ℝ} {v F : E → ℝ} {L : ℝ≥0} {C : ℝ}
    (hu : ∀ᶠ k in atTop, Ji L (u k) U)
    (hv : Ji L v U)
    (hub : ∀ᶠ k in atTop, ∀ x ∈ U, ‖u k x‖ ≤ C)
    (hlim : ∀ x ∈ U, Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    (w : E)
    (a6o : ∀ᵐ x ∂μ.restrict U,
      Tendsto (fun k => fderiv ℝ (u k) x w) atTop (𝓝 (F x))) :
    (fun x => fderiv ℝ v x w) =ᵐ[μ.restrict U] F := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hu
  have hm (k : ℕ) : AEStronglyMeasurable
      (fun x => fderiv ℝ (u (k + N)) x w) (μ.restrict U) :=
    (jZ1 (μ := μ) hU
      (hN _ (Nat.le_add_left N k)) w).aestronglyMeasurable
  have hFm : AEStronglyMeasurable F (μ.restrict U) :=
    aestronglyMeasurable_of_tendsto_ae atTop hm
      (a6o.mono fun x hx => hx.comp (tendsto_add_atTop_nat N))
  have hFb : ∀ᵐ x ∂μ.restrict U, ‖F x‖ ≤ (L : ℝ) * ‖w‖ := by
    filter_upwards [a6o, ae_restrict_mem hU.measurableSet] with x hx hxU
    apply le_of_tendsto hx.norm
    filter_upwards [hu] with k hk
    exact ((fderiv ℝ (u k) x).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right
        (norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds hxU) hk) (norm_nonneg _))
  exact aem6 hU hu hv hub hlim w
    ((memLp_top_of_bound hFm _ hFb).integrable le_top) a6o
end Poincare.Analysis.Elliptic
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
namespace Poincare.Analysis.Sobolev.Weak
variable {n : ℕ}
theorem gup
    {f : Qa ℝ (Fin n) → ℝ} {C : ℝ≥0} (hf : Qq C f)
    {O : Set (Qa ℝ (Fin n))} (i : Fin n) :
    aaK i
      (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1)) f O := by
  intro φ hφ hc hs
  let v : Qa ℝ (Fin n) := EuclideanSpace.single i 1
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by simp)
  have hp := hf.integral_lineDeriv_mul_eq (μ := volume) hL hc v
  have w8 (x : Qa ℝ (Fin n)) :
      lineDeriv ℝ φ x v = fderiv ℝ φ x v :=
    (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv
  simp_rw [lineDeriv_neg, w8, neg_mul, integral_neg] at hp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have hcomm : (∫ x, f x * fderiv ℝ φ x v) =
        ∫ x, fderiv ℝ φ x v * f x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => mul_comm _ _
    change (∫ x, f x * fderiv ℝ φ x v) =
      -(∫ x, lineDeriv ℝ f x v * φ x)
    rw [hcomm]
    linarith
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)), mul_zero]
  · intro x hx
    have hz : fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 :=
      image_eq_zero_of_notMem_tsupport
        (f := fun y => fderiv ℝ φ y (EuclideanSpace.single i 1))
        (fun ht => hx (hs (tsupport_fderiv_apply_subset ℝ _ ht)))
    rw [hz, mul_zero]
theorem tyg
    {f : Qa ℝ (Fin n) → ℝ}
    {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O)
    {C : ℝ≥0} (hf : Ji C f O) :
    (∀ K, Qt K → K ⊆ O → MemLp f 2 (volume.restrict K)) ∧
    ∃ p : Fin n → Qa ℝ (Fin n) → ℝ,
      (∀ i K, Qt K → K ⊆ O → MemLp (p i) 2 (volume.restrict K)) ∧
      ∀ i, aaK i (p i) f O := by
  obtain ⟨F, hF, heq⟩ := hf.extend_real
  constructor
  · intro K hK hKO
    let : IsFiniteMeasure (volume.restrict K) := ⟨by
      simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
    obtain ⟨B, hB⟩ := hK.bddAbove_image (hf.continuousOn.mono hKO).norm
    have htop : MemLp f ∞ (volume.restrict K) := by
      apply memLp_top_of_bound
        ((hf.continuousOn.mono hKO).aestronglyMeasurable hK.measurableSet) B
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hB (mem_image_of_mem _ hx)
    exact htop.mono_exponent le_top
  · refine ⟨fun i x => lineDeriv ℝ F x (EuclideanSpace.single i 1), ?_, ?_⟩
    · intro i K hK _
      let : IsFiniteMeasure (volume.restrict K) := ⟨by
        simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
      exact (hF.memLp_lineDeriv (μ := volume.restrict K)
        (EuclideanSpace.single i 1)).mono_exponent le_top
    · intro i φ hφ hc hs
      rw [setIntegral_congr_fun hO.measurableSet
        (fun x hx => congrArg (fun z => z * fderiv ℝ φ x (EuclideanSpace.single i 1))
          (heq hx))]
      exact gup hF i φ hφ hc hs
end Poincare.Analysis.Sobolev.Weak
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Poincare.Analysis.Sobolev.Weak
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
def awB (p : ℝ≥0∞) (f : E → ℝ) (Ω : Set E)
    (μ : Measure E := volume) : Prop :=
  MemLp f p (μ.restrict Ω) ∧
  ∀ i : Fin d, ∃ g : E → ℝ,
    MemLp g p (μ.restrict Ω) ∧ aaK i g f Ω
structure aLN (p : ℝ≥0∞) (f : E → ℝ) (Ω : Set E)
    (μ : Measure E := volume) where
  memLp : MemLp f p (μ.restrict Ω)
  ak8 : E → E
  aJC : ∀ i : Fin d,
    MemLp (fun x => ak8 x i) p (μ.restrict Ω)
  aWg : aekf ak8 f Ω
abbrev afHP (f : E → ℝ) (Ω : Set E) (μ : Measure E := volume) :=
  awB 2 f Ω μ
def aLR (p : ℝ≥0∞) (f : E → ℝ) (Ω : Set E)
    (μ : Measure E := volume) : Prop :=
  awB p f Ω μ ∧
  ∃ (hw : aLN p f Ω μ) (φ : ℕ → E → ℝ),
    (∀ n, Qh ℝ (⊤ : ℕ∞) (φ n)) ∧
    (∀ n, Qf (φ n)) ∧
    (∀ n, tsupport (φ n) ⊆ Ω) ∧
    Tendsto (fun n => eLpNorm (fun x => φ n x - f x) p (μ.restrict Ω))
      atTop (nhds 0) ∧
    ∀ i : Fin d,
      Tendsto (fun n => eLpNorm
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.ak8 x i)
        p (μ.restrict Ω))
        atTop (nhds 0)
noncomputable def awB.h8E
    {p : ℝ≥0∞} {Ω : Set E} {f : E → ℝ} {μ : Measure E}
    (hf : awB p f Ω μ) :
    aLN p f Ω μ := by
  rcases hf with ⟨d1N, aelQ⟩
  choose g hg_memLp cXG using aelQ
  let G : E → E := fun x => WithLp.toLp 2 fun i => g i x
  exact
    { memLp := d1N
      ak8 := G
      aJC := hg_memLp
      aWg := cXG }
omit [NeZero d] in
theorem aLN.aDZ
    {p : ℝ≥0∞} {Ω : Set E} {f : E → ℝ} {μ : Measure E}
    (hw : aLN p f Ω μ) :
    awB p f Ω μ := by
  refine ⟨hw.memLp, ?_⟩
  intro i
  exact ⟨fun x => hw.ak8 x i, hw.aJC i, hw.aWg i⟩
noncomputable def aLN.add
    {Ω : Set E} {u v : E → ℝ}
    (hu : aLN 2 u Ω)
    (hv : aLN 2 v Ω) :
    aLN 2 (fun x => u x + v x) Ω where
  memLp := hu.memLp.add hv.memLp
  ak8 := fun x => hu.ak8 x + hv.ak8 x
  aJC := by
    intro i
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun _ => rfl)
      ((hu.aJC i).add (hv.aJC i))
  aWg := by
    intro i φ hφ aBu buH
    let ei : E := EuclideanSpace.single i (1 : ℝ)
    have hu_eq := hu.aWg i φ hφ aBu buH
    have hv_eq := hv.aWg i φ hφ aBu buH
    have b8C : Qm (fun x => (fderiv ℝ φ x) ei) :=
      (hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
        continuous_const
    have c6G : Qf (fun x => (fderiv ℝ φ x) ei) :=
      aBu.fderiv_apply (𝕜 := ℝ) ei
    have hu_int : Integrable (fun x => u x * (fderiv ℝ φ x) ei) (volume.restrict Ω) := by
      have a8w : LocallyIntegrable u (volume.restrict Ω) :=
        hu.memLp.locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        a8w.integrable_smul_right_of_hasCompactSupport b8C c6G
    have hv_int : Integrable (fun x => v x * (fderiv ℝ φ x) ei) (volume.restrict Ω) := by
      have fBc : LocallyIntegrable v (volume.restrict Ω) :=
        hv.memLp.locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        fBc.integrable_smul_right_of_hasCompactSupport b8C c6G
    have g3W : Integrable (fun x => hu.ak8 x i * φ x) (volume.restrict Ω) := by
      have giW : LocallyIntegrable (fun x => hu.ak8 x i) (volume.restrict Ω) :=
        (hu.aJC i).locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        giW.integrable_smul_right_of_hasCompactSupport hφ.continuous aBu
    have jbb : Integrable (fun x => hv.ak8 x i * φ x) (volume.restrict Ω) := by
      have jbc : LocallyIntegrable (fun x => hv.ak8 x i) (volume.restrict Ω) :=
        (hv.aJC i).locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        jbc.integrable_smul_right_of_hasCompactSupport hφ.continuous aBu
    have hfun :
        (fun x => (u x + v x) * (fderiv ℝ φ x) ei) =
          (fun x => u x * (fderiv ℝ φ x) ei + v x * (fderiv ℝ φ x) ei) := by
      ext x
      ring
    have oR :
        (fun x => (hu.ak8 x i + hv.ak8 x i) * φ x) =
          (fun x => hu.ak8 x i * φ x + hv.ak8 x i * φ x) := by
      ext x
      ring
    calc
      ∫ x in Ω, (u x + v x) * (fderiv ℝ φ x) ei
          = (-∫ x in Ω, hu.ak8 x i * φ x) + (-∫ x in Ω, hv.ak8 x i * φ x) := by
            rw [hfun, integral_add hu_int hv_int, hu_eq, hv_eq]
      _ = -((∫ x in Ω, hu.ak8 x i * φ x) + (∫ x in Ω, hv.ak8 x i * φ x)) := by
            ring
      _ = -∫ x in Ω, (hu.ak8 x i * φ x + hv.ak8 x i * φ x) := by
            rw [integral_add g3W jbb]
      _ = -∫ x in Ω, ((fun x => hu.ak8 x + hv.ak8 x) x i * φ x) := by
            congr 2
            ext x
            simpa [Pi.add_apply] using (congrFun oR x).symm
noncomputable def aLN.restrict
    {p : ℝ≥0∞} {Ω Ω' : Set E} {f : E → ℝ}
    (hΩ' : IsOpen Ω')
    (hsub : Ω' ⊆ Ω)
    (hw : aLN p f Ω) :
    aLN p f Ω' where
  memLp := hw.memLp.mono_measure (Measure.restrict_mono_set volume hsub)
  ak8 := hw.ak8
  aJC := by
    intro i
    exact (hw.aJC i).mono_measure (Measure.restrict_mono_set volume hsub)
  aWg := by
    intro i
    exact aaK.restrict hΩ' hsub (hw.aWg i)
noncomputable def aLN.smul
    {Ω : Set E} {u : E → ℝ}
    (hu : aLN 2 u Ω) (c : ℝ) :
    aLN 2 (fun x => c * u x) Ω where
  memLp := hu.memLp.const_mul c
  ak8 := fun x => c • hu.ak8 x
  aJC := by
    intro i
    simpa [Pi.smul_apply, smul_eq_mul] using (hu.aJC i).const_mul c
  aWg := by
    intro i φ hφ aBu buH
    let ei : E := EuclideanSpace.single i (1 : ℝ)
    have hu_eq := hu.aWg i φ hφ aBu buH
    have b8C : Qm (fun x => (fderiv ℝ φ x) ei) :=
      (hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
        continuous_const
    have c6G : Qf (fun x => (fderiv ℝ φ x) ei) :=
      aBu.fderiv_apply (𝕜 := ℝ) ei
    have hu_int : Integrable (fun x => u x * (fderiv ℝ φ x) ei) (volume.restrict Ω) := by
      have a8w : LocallyIntegrable u (volume.restrict Ω) :=
        hu.memLp.locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        a8w.integrable_smul_right_of_hasCompactSupport b8C c6G
    have g3W : Integrable (fun x => hu.ak8 x i * φ x) (volume.restrict Ω) := by
      have giW : LocallyIntegrable (fun x => hu.ak8 x i) (volume.restrict Ω) :=
        (hu.aJC i).locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        giW.integrable_smul_right_of_hasCompactSupport hφ.continuous aBu
    calc
      ∫ x in Ω, (c * u x) * (fderiv ℝ φ x) ei
          = ∫ x in Ω, c * (u x * (fderiv ℝ φ x) ei) := by
              congr with x
              ring
      _ = c * ∫ x in Ω, u x * (fderiv ℝ φ x) ei := by
            rw [integral_const_mul]
      _ = c * (-∫ x in Ω, hu.ak8 x i * φ x) := by rw [hu_eq]
      _ = -(c * ∫ x in Ω, hu.ak8 x i * φ x) := by ring
      _ = -∫ x in Ω, c * (hu.ak8 x i * φ x) := by
            rw [integral_const_mul]
      _ = -∫ x in Ω, (c * hu.ak8 x i) * φ x := by
            congr 2
            ext x
            ring
      _ = -∫ x in Ω, ((fun x => c • hu.ak8 x) x i * φ x) := by
            simp [smul_eq_mul]
noncomputable def aLN.dmD
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u η : E → ℝ} (hw : aLN p u Ω)
    (hη : Qh ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (cFH : ∀ x, |η x| ≤ C₀)
    (elS : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁) :
    aLN p (fun x => η x * u x) Ω where
  memLp := by
    let _ := hC₀
    let _ := hC₁
    refine MemLp.of_le_mul (g := u) (c := C₀) hw.memLp ?_ ?_
    · exact hη.continuous.aestronglyMeasurable.mul hw.memLp.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        calc
          ‖η x * u x‖ = |η x| * ‖u x‖ := by
            rw [norm_mul, Real.norm_eq_abs]
          _ ≤ C₀ * ‖u x‖ := by
            gcongr
            exact cFH x
  ak8 := fun x =>
    η x • hw.ak8 x +
      (show E from WithLp.toLp 2 fun i => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x)
  aJC := by
    intro i
    have fO : MemLp (fun x => η x * hw.ak8 x i) p (volume.restrict Ω) := by
      refine MemLp.of_le_mul (g := fun x => hw.ak8 x i) (c := C₀)
        (hw.aJC i) ?_ ?_
      · exact hη.continuous.aestronglyMeasurable.mul
          (hw.aJC i).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun x => by
          calc
            ‖η x * hw.ak8 x i‖ = |η x| * ‖hw.ak8 x i‖ := by
              rw [norm_mul, Real.norm_eq_abs]
            _ ≤ C₀ * ‖hw.ak8 x i‖ := by
              gcongr
              exact cFH x
    have b8C : Qm (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1)) :=
      (hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const
    have kJ :
        MemLp (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) p
          (volume.restrict Ω) := by
      refine MemLp.of_le_mul (g := u) (c := C₁) hw.memLp ?_ ?_
      · exact b8C.aestronglyMeasurable.mul hw.memLp.aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun x => by
          calc
            ‖(fderiv ℝ η x) (EuclideanSpace.single i 1) * u x‖
                = ‖(fderiv ℝ η x) (EuclideanSpace.single i 1)‖ * ‖u x‖ := by
                    rw [norm_mul]
            _ ≤ ‖fderiv ℝ η x‖ * ‖u x‖ := by
                  gcongr
                  simpa using (ContinuousLinearMap.le_opNorm (fderiv ℝ η x)
                    (EuclideanSpace.single i (1 : ℝ)))
            _ ≤ C₁ * ‖u x‖ := by
                  gcongr
                  exact elS x
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun _ => rfl) (fO.add kJ)
  aWg := by
    intro i
    simpa using aaK.bVZ hΩ
      (hf := hw.aWg i) hη
      (hw.memLp.locallyIntegrable hp)
      ((hw.aJC i).locallyIntegrable hp)
theorem aLR.add
    {Ω : Set E} {u v : E → ℝ}
    (hu : aLR 2 u Ω) (hv : aLR 2 v Ω) :
    aLR 2 (fun x => u x + v x) Ω := by
  let _ := (inferInstance : NeZero d)
  rcases hu with ⟨_, hwu, φu, kCF, nEg, aelR, aelS, aelT⟩
  rcases hv with ⟨_, hwv, φv, kCG, nEh, aelU, aelV, aelW⟩
  refine ⟨(hwu.add hwv).aDZ, hwu.add hwv, fun n x => φu n x + φv n x, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (kCF n).add (kCG n)
  · intro n
    exact (nEg n).add (nEh n)
  · intro n
    exact (tsupport_add (φu n) (φv n)).trans <| union_subset (aelR n) (aelU n)
  · have j4 :
        ∀ n,
          eLpNorm (fun x => (φu n x + φv n x) - (u x + v x)) 2 (volume.restrict Ω) ≤
            eLpNorm (fun x => φu n x - u x) 2 (volume.restrict Ω) +
              eLpNorm (fun x => φv n x - v x) 2 (volume.restrict Ω) := by
      intro n
      have aelX : MemLp (φu n) 2 (volume.restrict Ω) :=
        ((kCF n).continuous.memLp_of_hasCompactSupport (nEg n)).restrict Ω
      have aelY : MemLp (φv n) 2 (volume.restrict Ω) :=
        ((kCG n).continuous.memLp_of_hasCompactSupport (nEh n)).restrict Ω
      have nEi : MemLp (fun x => φu n x - u x) 2 (volume.restrict Ω) :=
        aelX.sub hwu.memLp
      have nEj : MemLp (fun x => φv n x - v x) 2 (volume.restrict Ω) :=
        aelY.sub hwv.memLp
      have hEq :
          (fun x => (φu n x + φv n x) - (u x + v x)) =
            (fun x => (φu n x - u x) + (φv n x - v x)) := by
        ext x
        ring
      rw [hEq]
      exact eLpNorm_add_le nEi.aestronglyMeasurable nEj.aestronglyMeasurable (by norm_num)
    have hsum :
        Tendsto
          (fun n =>
            eLpNorm (fun x => φu n x - u x) 2 (volume.restrict Ω) +
              eLpNorm (fun x => φv n x - v x) 2 (volume.restrict Ω))
          atTop (nhds (0 + 0)) :=
      aelS.add aelV
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le)
      j4
    simpa using hsum
  · intro i
    have j4 :
        ∀ n,
          eLpNorm
              (fun x =>
                (fderiv ℝ (fun y => φu n y + φv n y) x) (EuclideanSpace.single i 1) -
                  (hwu.add hwv).ak8 x i)
              2 (volume.restrict Ω) ≤
            eLpNorm
                (fun x => (fderiv ℝ (φu n) x) (EuclideanSpace.single i 1) - hwu.ak8 x i)
                2 (volume.restrict Ω) +
              eLpNorm
                (fun x => (fderiv ℝ (φv n) x) (EuclideanSpace.single i 1) - hwv.ak8 x i)
                2 (volume.restrict Ω) := by
      intro n
      let ei : E := EuclideanSpace.single i (1 : ℝ)
      have aelZ : Qh ℝ (⊤ : ℕ∞)
          (fun x => (fderiv ℝ (φu n) x) ei) :=
        ((kCF n).fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
      have ael0 : Qh ℝ (⊤ : ℕ∞)
          (fun x => (fderiv ℝ (φv n) x) ei) :=
        ((kCG n).fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
      have ael1 : MemLp (fun x => (fderiv ℝ (φu n) x) ei) 2 (volume.restrict Ω) :=
        (aelZ.continuous.memLp_of_hasCompactSupport
          ((nEg n).fderiv_apply (𝕜 := ℝ) ei)).restrict Ω
      have ael2 : MemLp (fun x => (fderiv ℝ (φv n) x) ei) 2 (volume.restrict Ω) :=
        (ael0.continuous.memLp_of_hasCompactSupport
          ((nEh n).fderiv_apply (𝕜 := ℝ) ei)).restrict Ω
      have nEi :
          MemLp (fun x => (fderiv ℝ (φu n) x) ei - hwu.ak8 x i) 2 (volume.restrict Ω) :=
        ael1.sub (hwu.aJC i)
      have nEj :
          MemLp (fun x => (fderiv ℝ (φv n) x) ei - hwv.ak8 x i) 2 (volume.restrict Ω) :=
        ael2.sub (hwv.aJC i)
      have hEq :
          (fun x =>
            (fderiv ℝ (fun y => φu n y + φv n y) x) ei - (hwu.add hwv).ak8 x i) =
            (fun x =>
              ((fderiv ℝ (φu n) x) ei - hwu.ak8 x i) +
                ((fderiv ℝ (φv n) x) ei - hwv.ak8 x i)) := by
        ext x
        have hfd :
            fderiv ℝ (fun y => φu n y + φv n y) x =
              fderiv ℝ (φu n) x + fderiv ℝ (φv n) x := by
          have nDj : Je ℝ (φu n) x :=
            ((kCF n).contDiffAt).differentiableAt (by norm_num)
          have ael3 : Je ℝ (φv n) x :=
            ((kCG n).contDiffAt).differentiableAt (by norm_num)
          exact fderiv_add nDj ael3
        simp [ei, aLN.add, hfd]
        ring
      rw [hEq]
      exact eLpNorm_add_le nEi.aestronglyMeasurable nEj.aestronglyMeasurable (by norm_num)
    have hsum :
        Tendsto
          (fun n =>
            eLpNorm
                (fun x => (fderiv ℝ (φu n) x) (EuclideanSpace.single i 1) - hwu.ak8 x i)
                2 (volume.restrict Ω) +
              eLpNorm
                (fun x => (fderiv ℝ (φv n) x) (EuclideanSpace.single i 1) - hwv.ak8 x i)
                2 (volume.restrict Ω))
          atTop (nhds (0 + 0)) :=
      (aelT i).add (aelW i)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le)
      j4
    simpa using hsum
theorem aLR.smul
    {Ω : Set E} {u : E → ℝ} (c : ℝ)
    (hu : aLR 2 u Ω) :
    aLR 2 (fun x => c * u x) Ω := by
  let _ := (inferInstance : NeZero d)
  rcases hu with ⟨_, hwu, φ, aBv, bNZ, buH, e7D, e7E⟩
  refine ⟨(hwu.smul c).aDZ, hwu.smul c, fun n x => c * φ n x, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    simpa [smul_eq_mul] using (contDiff_const.mul (aBv n))
  · intro n
    have hsupp := (bNZ n).smul_left (f := fun _ : E => c)
    have heq : (fun _ : E => c) • φ n = fun x => c * φ n x := by
      funext x
      rfl
    rw [heq] at hsupp
    exact hsupp
  · intro n
    simpa [Pi.smul_apply, smul_eq_mul] using
      (tsupport_smul_subset_right (fun _ : E => c) (φ n)).trans (buH n)
  · have abK :
        Tendsto
          (fun n =>
            ‖c‖ₑ * eLpNorm (fun x => φ n x - u x) 2 (volume.restrict Ω))
          atTop (nhds (‖c‖ₑ * 0)) :=
      ENNReal.Tendsto.const_mul e7D (Or.inr ENNReal.coe_ne_top)
    have hEq :
        (fun n => eLpNorm (fun x => c * φ n x - c * u x) 2 (volume.restrict Ω)) =
          (fun n => ‖c‖ₑ * eLpNorm (fun x => φ n x - u x) 2 (volume.restrict Ω)) := by
      funext n
      have hfun :
          (fun x => c * φ n x - c * u x) = c • (fun x => φ n x - u x) := by
        ext x
        simp [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hfun, eLpNorm_const_smul]
    rw [hEq]
    simpa using abK
  · intro i
    have abK :
        Tendsto
          (fun n =>
            ‖c‖ₑ *
              eLpNorm
                (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwu.ak8 x i)
                2 (volume.restrict Ω))
          atTop (nhds (‖c‖ₑ * 0)) :=
      ENNReal.Tendsto.const_mul (e7E i) (Or.inr ENNReal.coe_ne_top)
    have hEq :
        (fun n =>
          eLpNorm
            (fun x =>
              (fderiv ℝ (fun y => c * φ n y) x) (EuclideanSpace.single i 1) -
                (hwu.smul c).ak8 x i)
            2 (volume.restrict Ω)) =
          (fun n =>
            ‖c‖ₑ *
              eLpNorm
                (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwu.ak8 x i)
                2 (volume.restrict Ω)) := by
      funext n
      have hfun :
          (fun x =>
            (fderiv ℝ (fun y => c * φ n y) x) (EuclideanSpace.single i 1) -
              (hwu.smul c).ak8 x i) =
            c • (fun x =>
              (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwu.ak8 x i) := by
        ext x
        have hfd : fderiv ℝ (fun y => c * φ n y) x = c • fderiv ℝ (φ n) x := by
          rw [show (fun y => c * φ n y) = c • φ n by
            funext y
            simp [smul_eq_mul]]
          exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := φ n) c) x
        simp [aLN.smul, Pi.smul_apply, smul_eq_mul, hfd]
        ring
      rw [hfun, eLpNorm_const_smul]
    rw [hEq]
    simpa using abK
theorem aLR.sub
    {Ω : Set E} {u v : E → ℝ}
    (hu : aLR 2 u Ω) (hv : aLR 2 v Ω) :
    aLR 2 (fun x => u x - v x) Ω := by
  simpa [sub_eq_add_neg, Pi.smul_apply, smul_eq_mul] using hu.add (hv.smul (-1))
end Poincare.Analysis.Sobolev.Weak
end
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
namespace Poincare.Analysis.bkf
theorem nIJ {f : ℝ → ℝ} :
    Integrable f (gaussianReal 0 1) ↔
      Integrable (fun z ↦ gaussianPDFReal 0 1 z * f z) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  simp
theorem sjm {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qq L f) :
    Integrable (fun z ↦ z * f z) (gaussianReal 0 1) := by
  have hsq : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow (by norm_num)
  apply ((gjB.mul_const |f 0|).add
    (hsq.const_mul (L : ℝ))).mono' (continuous_id.mul hf.continuous).aestronglyMeasurable
  filter_upwards [] with z
  have h := hf.dist_le_mul z 0
  simp only [Real.dist_eq, sub_zero] at h
  have htri := abs_add_le (f 0) (f z - f 0)
  simp only [add_sub_cancel] at htri
  simp only [Pi.add_apply, Real.norm_eq_abs, Pi.mul_apply, id_eq, abs_mul]
  calc
    |z| * |f z| ≤ |z| * (|f 0| + (L : ℝ) * |z|) :=
      mul_le_mul_of_nonneg_left (htri.trans (add_le_add_right h _)) (abs_nonneg z)
    _ = |z| * |f 0| + (L : ℝ) * z ^ 2 := by
      rw [mul_add, mul_left_comm |z| (L : ℝ), ← sq, sq_abs]
theorem aeMg {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qq L f) :
    Integrable (deriv f) (gaussianReal 0 1) := by
  exact (integrable_const (L : ℝ)).mono' (measurable_deriv f).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ norm_deriv_le_of_lipschitz hf)
theorem aeMh {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qq L f) (hdf : Jf ℝ f) :
    (∫ z, deriv f z ∂gaussianReal 0 1) =
      ∫ z, z * f z ∂gaussianReal 0 1 := by
  have hk : jcA (1 / 2) = gaussianPDFReal 0 1 := by
    funext z
    rw [aeMe (by norm_num : 0 ≤ (1 : ℝ) / 2)]
    congr 1
    apply Subtype.ext
    norm_num
  have hK (z : ℝ) : Qn (gaussianPDFReal 0 1)
      (-z * gaussianPDFReal 0 1 z) z := by
    have h := aeMf (by norm_num : 0 < (1 : ℝ) / 2) z
    norm_num [hk] at h ⊢
    exact h
  have hi : Integrable (fun z ↦ gaussianPDFReal 0 1 z * f z) := by
    apply nIJ.mp
    simpa using
      fBB hf (1 / 2) 0
  have hiz := nIJ.mp
    (sjm hf)
  have hid := nIJ.mp
    (aeMg hf)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := gaussianPDFReal 0 1) (v := f)
    (u' := fun z ↦ -z * gaussianPDFReal 0 1 z) (v' := deriv f)
    (fun z _ ↦ hK z) (fun z _ ↦ (hdf z).hasDerivAt) hid ?_ hi
  · simp_rw [integral_gaussianReal_eq_integral_smul (v := (1 : ℝ≥0)) one_ne_zero,
      smul_eq_mul]
    rw [h]
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  · convert! hiz.neg using 1
    ext z
    simp only [Pi.neg_apply, Pi.mul_apply]
    ring
theorem sjn {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qq L f) (t x : ℝ) :
    Qq (L * Real.nnabs (Real.sqrt (2 * t)))
      (fun z ↦ f (x + Real.sqrt (2 * t) * z)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have h := hf.dist_le_mul (x + Real.sqrt (2 * t) * z)
    (x + Real.sqrt (2 * t) * w)
  simpa only [NNReal.coe_mul, Real.coe_nnabs, Real.dist_eq,
    add_sub_add_left_eq_sub, ← mul_sub, abs_mul, mul_assoc] using h
theorem aeMi {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qq L f) (hdf : Jf ℝ f)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    aYH (deriv f) t x =
      ∫ z, (z / Real.sqrt (2 * t)) * f (x + Real.sqrt (2 * t) * z)
        ∂gaussianReal 0 1 := by
  have ha : Real.sqrt (2 * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hd (z : ℝ) : Qn (fun w ↦ f (x + Real.sqrt (2 * t) * w))
      (deriv f (x + Real.sqrt (2 * t) * z) * Real.sqrt (2 * t)) z := by
    simpa only [Function.comp_def, id_eq, mul_one] using!
      (hdf _).hasDerivAt.comp z (((hasDerivAt_id z).const_mul _).const_add x)
  have h := aeMh (sjn hf t x)
    (fun z ↦ (hd z).differentiableAt)
  simp_rw [(hd _).deriv] at h
  rw [integral_mul_const] at h
  apply (eq_div_iff ha).mpr at h
  unfold aYH
  rw [h, ← integral_div]
  apply integral_congr_ae
  filter_upwards [] with z
  ring
theorem jcz {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qq L f) (hdf : Jf ℝ f)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Qn (deriv (aYH f t))
      (∫ z, (z / Real.sqrt (2 * t)) * deriv f (x + Real.sqrt (2 * t) * z)
        ∂gaussianReal 0 1) x := by
  have heq : deriv (aYH f t) = fun a ↦
      ∫ z, (z / Real.sqrt (2 * t)) * f (a + Real.sqrt (2 * t) * z)
        ∂gaussianReal 0 1 := by
    funext a
    rw [(g4v hf hdf t a).deriv,
      aeMi hf hdf ht]
  rw [heq]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := gaussianReal 0 1) (s := Set.univ)
    (bound := fun z : ℝ ↦ (|z| / Real.sqrt (2 * t)) * (L : ℝ))
    (F := fun a z : ℝ ↦ (z / Real.sqrt (2 * t)) * f (a + Real.sqrt (2 * t) * z))
    (F' := fun a z : ℝ ↦ (z / Real.sqrt (2 * t)) * deriv f (a + Real.sqrt (2 * t) * z))
    (x₀ := x) univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · exact h.2
  · exact Eventually.of_forall fun a ↦
      ((continuous_id.div_const _).mul (hf.continuous.comp (by fun_prop))).aestronglyMeasurable
  · convert! (sjm
      (sjn hf t x)).div_const (Real.sqrt (2 * t)) using 1
    ext z
    ring
  · exact ((measurable_id.div_const _).mul
      ((measurable_deriv f).comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [] with z
    intro a _
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hf) (by positivity)
  · exact (gjB.div_const _).mul_const _
  · filter_upwards [] with z
    intro a _
    have hd := (hdf _).hasDerivAt.comp a
      ((hasDerivAt_id a).add_const (Real.sqrt (2 * t) * z))
    simpa only [Function.comp_def, id_eq, mul_one] using!
      hd.const_mul (z / Real.sqrt (2 * t))
theorem aeMj {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qq L f) (hdf : Jf ℝ f)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Qn (fun s ↦ aYH f s x)
      (∫ z, deriv f (x + Real.sqrt (2 * t) * z) *
        (z / Real.sqrt (2 * t)) ∂gaussianReal 0 1) t := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := gaussianReal 0 1) (s := Set.Ioi (t / 2))
    (bound := fun z : ℝ ↦ (L : ℝ) * (|z| / Real.sqrt t))
    (F := fun s z : ℝ ↦ f (x + Real.sqrt (2 * s) * z))
    (F' := fun s z : ℝ ↦ deriv f (x + Real.sqrt (2 * s) * z) *
      (z / Real.sqrt (2 * s)))
    (x₀ := t) (Ioi_mem_nhds (by linarith)) ?_
    (fBB hf t x) ?_ ?_ ?_ ?_
  · exact h.2
  · exact Eventually.of_forall fun s ↦
      (fBB hf s x).aestronglyMeasurable
  · exact (((measurable_deriv f).comp (by fun_prop)).mul
      (by fun_prop)).aestronglyMeasurable
  · filter_upwards [] with z
    intro s hs
    have hs0 : 0 < s := by change t / 2 < s at hs; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul
    · exact norm_deriv_le_of_lipschitz hf
    · apply div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr ht)
      apply Real.sqrt_le_sqrt
      change t / 2 < s at hs
      linarith
    · positivity
    · positivity
  · exact (gjB.div_const _).const_mul _
  · filter_upwards [] with z
    intro s hs
    have hs0 : 0 < s := by change t / 2 < s at hs; linarith
    have hd := (((hasDerivAt_id s).const_mul 2).sqrt
      (by positivity : 2 * s ≠ 0)).mul_const z
    have hc := (hdf (x + Real.sqrt (2 * s) * z)).hasDerivAt.comp s
      (hd.const_add x)
    convert! hc using 1
    simp only [id_eq, mul_one]
    field_simp
theorem tia {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qq L f) (hdf : Jf ℝ f)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Qn (fun s ↦ aYH f s x)
      (deriv (deriv (aYH f t)) x) t := by
  rw [(jcz hf hdf ht x).deriv]
  convert! aeMj hf hdf ht x using 1
  apply integral_congr_ae
  filter_upwards [] with z
  ring
theorem aeMk {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qq L f) (hdf : Jf ℝ f)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |deriv (deriv (aYH f t)) x| ≤ (L : ℝ) / Real.sqrt (2 * t) := by
  rw [(jcz hf hdf ht x).deriv]
  have hb : ∀ᵐ z ∂gaussianReal 0 1,
      ‖(z / Real.sqrt (2 * t)) * deriv f (x + Real.sqrt (2 * t) * z)‖ ≤
        ((L : ℝ) / Real.sqrt (2 * t)) * |z| := by
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (|z| / Real.sqrt (2 * t)) * (L : ℝ) :=
        mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hf) (by positivity)
      _ = _ := by ring
  have h := norm_integral_le_of_norm_le
    (gjB.const_mul ((L : ℝ) / Real.sqrt (2 * t))) hb
  rw [integral_const_mul] at h
  exact h.trans (by
    simpa using mul_le_mul_of_nonneg_left sjl
      (by positivity : 0 ≤ (L : ℝ) / Real.sqrt (2 * t)))
theorem sjk {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qq L f) (hdf : Jf ℝ f)
    {t : ℝ} (ht : 0 < t) :
    Qq (L / Real.nnabs (Real.sqrt (2 * t))) (deriv (aYH f t)) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun x ↦ (jcz hf hdf ht x).differentiableAt)
  intro x
  apply NNReal.coe_le_coe.mp
  simpa only [coe_nnnorm, Real.norm_eq_abs, NNReal.coe_div, Real.coe_nnabs,
    abs_of_nonneg (Real.sqrt_nonneg _)] using aeMk hf hdf ht x
end Poincare.Analysis.bkf
end
section
namespace Poincare.ODE.Jacobi
open Set
theorem aeKN
    {E : Type*} [Qb E] [Qj ℝ E]
    {J v : E} {C B t : ℝ}
    (awd : ‖J - t • v‖ ≤ C * ‖v‖ * B * t ^ 3 / 6)
    (ht : 0 ≤ t) (cQ : C * B * t ^ 2 ≤ 3) :
    t * ‖v‖ / 2 ≤ ‖J‖ := by
  have htri : ‖t • v‖ ≤ ‖J‖ + ‖J - t • v‖ := by
    calc
      ‖t • v‖ = ‖J - (J - t • v)‖ := by congr 1; abel
      _ ≤ ‖J‖ + ‖J - t • v‖ := norm_sub_le _ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at htri
  have hnonneg : 0 ≤ ‖v‖ := norm_nonneg v
  have hmul := mul_le_mul_of_nonneg_right cQ hnonneg
  nlinarith [awd, htri, hmul]
theorem n1S
    {E : Type*} [Qb E] [Qj ℝ E] [Qd E]
    {R : ℝ → E →L[ℝ] E} {y v : ℝ → E} {b C : ℝ}
    (h : aWV R 0 b y v) (hR : Qi R (Icc 0 b))
    (hC : ∀ s ∈ Icc 0 b, ‖R s‖ ≤ C) (hy0 : y 0 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    ‖y t - t • v 0‖ ≤ C * ‖v 0‖ * Real.exp (max 1 C * b) * t ^ 3 / 6 := by
  simpa [mul_assoc] using h.aeKO hR hC hy0 t ht
theorem s46
    {E : Type*} [Qb E] [Qj ℝ E] [Qd E]
    {R : ℝ → E →L[ℝ] E} {y v : ℝ → E} {b C : ℝ}
    (h : aWV R 0 b y v) (hR : Qi R (Icc 0 b))
    (hC : ∀ s ∈ Icc 0 b, ‖R s‖ ≤ C) (hy0 : y 0 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 b)
    (cQ : C * Real.exp (max 1 C * b) * t ^ 2 ≤ 3) :
    t * ‖v 0‖ / 2 ≤ ‖y t‖ := by
  exact aeKN (n1S h hR hC hy0 ht)
    ht.1 cQ
end Poincare.ODE.Jacobi
end
section
set_option autoImplicit true
open Set
open scoped ContDiff
noncomputable section
namespace Poincare.ODE.Jacobi
universe u
variable {P F : Type u} [Qb P] [Qj ℝ P]
  [Qb F] [Qj ℝ F]
local instance : Qb (F →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qj ℝ (F →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
def fBA : (F →L[ℝ] F) →L[ℝ] ((F × F) →L[ℝ] (F × F)) := by
  let L : (F →L[ℝ] F) →ₗ[ℝ] ((F × F) →L[ℝ] (F × F)) :=
    { toFun := fun R => (0 : (F × F) →L[ℝ] F).prod
        (-(R.comp (ContinuousLinearMap.fst ℝ F F)))
      map_add' := by intros; ext z <;> simp [add_comm]
      map_smul' := by intros; ext z <;> simp }
  refine LinearMap.mkContinuous L 1 ?_
  intro R
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R) ?_
  intro z
  change ‖(0, -(R z.1))‖ ≤ _
  simp only [Prod.norm_def, norm_zero, norm_neg, max_eq_right (norm_nonneg _)]
  exact (R.le_opNorm z.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg R))
@[simp] theorem aeKF (R : F →L[ℝ] F) (z : F × F) :
    fBA R z = (0, -R z.1) := rfl
theorem aeKG : ‖fBA (F := F)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro R
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R) ?_
  intro z
  rw [aeKF, Prod.norm_def, norm_zero, norm_neg,
    max_eq_right (norm_nonneg _)]
  exact (R.le_opNorm z.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg R))
theorem siV [Qd F] (R : ℝ → F →L[ℝ] F) (t : ℝ) :
    cym R t = cym (fun _ => (0 : F →L[ℝ] F)) 0 + fBA (R t) := by
  ext z <;> simp [aeKH]
theorem aeKI [Qd F]
    {R : P → F →L[ℝ] F} {p : P} (hR : Jc ℝ ∞ R p) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun q => cym (fun _ => R q) 0) p‖ ≤
      max 1 ‖iteratedFDeriv ℝ k R p‖ := by
  by_cases hk : k = 0
  · subst k
    simp only [norm_iteratedFDeriv_zero]
    exact jnr (fun _ => R p) 0
  have hkn : (k : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  have heq : (fun q => cym (fun _ => R q) 0) =
      (fun _ => cym (fun _ => (0 : F →L[ℝ] F)) 0) + (fBA (F := F) ∘ R) := by
    funext q; exact siV (fun _ => R q) 0
  rw [heq, iteratedFDeriv_add_apply (contDiffAt_const.of_le hkn)
    (((fBA (F := F)).contDiff.contDiffAt.comp p hR).of_le hkn)]
  simp only [iteratedFDeriv_const_of_ne hk, Pi.zero_apply, zero_add]
  have h := (fBA (F := F)).norm_iteratedFDeriv_comp_left hR hkn
  have hb := mul_le_mul_of_nonneg_right (aeKG (F := F))
    (norm_nonneg (iteratedFDeriv ℝ k R p))
  rw [one_mul] at hb
  exact (h.trans hb).trans (le_max_right _ _)
theorem aeKJ [Qd F]
    (n : ℕ) {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    {U : Set P} (hU : IsOpen U) {W : Set (ℝ × P)} (hW : IsOpen W)
    (hUW : Icc a b ×ˢ U ⊆ W)
    {R : ℝ × P → F →L[ℝ] F} {y v : ℝ × P → F} {y₀ v₀ : F}
    (hR : Qe ℝ ∞ R W) (hy : Qe ℝ ∞ y W)
    (hv : Qe ℝ ∞ v W)
    (aeKK : ∀ z ∈ W, Poincare.ODE.Parameter.ckF y z = v z)
    (aeKL : ∀ z ∈ W, Poincare.ODE.Parameter.ckF v z = -(R z) (y z))
    (aeKM : ∀ p ∈ U, y (a, p) = y₀) (bE7 : ∀ p ∈ U, v (a, p) = v₀)
    (hbound : ∀ j ≤ n, ∀ t ∈ Icc a b, ∀ p ∈ U,
      ‖iteratedFDeriv ℝ j (fun q => R (t, q)) p‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc a b) {p : P} (hp : p ∈ U) :
    ‖iteratedFDeriv ℝ n (fun q => (y (t, q), v (t, q))) p‖ ≤
      max ‖y₀‖ ‖v₀‖ * Real.exp ((2 : ℝ) ^ n * max 1 C * (t - a)) := by
  let A : ℝ × P → (F × F) →L[ℝ] (F × F) :=
    fun z => cym (fun _ => R z) 0
  have hA : Qe ℝ ∞ A W := by
    have heq : A = (fun _ => cym (fun _ => (0 : F →L[ℝ] F)) 0) +
        (fBA (F := F) ∘ R) := by
      funext z; exact siV (fun _ => R z) 0
    rw [heq]
    exact contDiffOn_const.add ((fBA (F := F)).contDiff.comp_contDiffOn hR)
  have azn : ∀ z ∈ W, Poincare.ODE.Parameter.ckF (fun w => (y w, v w)) z = A z (y z, v z) := by
    intro z hz
    have hyd := ((hy z hz).contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
    have hvd := ((hv z hz).contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
    change (fderiv ℝ (fun w => (y w, v w)) z) (1, 0) = _
    rw [(hyd.hasFDerivAt.prodMk hvd.hasFDerivAt).fderiv]
    change (Poincare.ODE.Parameter.ckF y z,
      Poincare.ODE.Parameter.ckF v z) = _
    rw [aeKK z hz, aeKL z hz]
    rfl
  have aUl : ∀ j ≤ n, ∀ s ∈ Icc a b, ∀ q ∈ U,
      ‖iteratedFDeriv ℝ j (fun x => A (s, x)) q‖ ≤ max 1 C := by
    intro j hj s hs q hq
    have hRq : Jc ℝ ∞ (fun x => R (s, x)) q :=
      ((hR _ (hUW ⟨hs, hq⟩)).contDiffAt (hW.mem_nhds (hUW ⟨hs, hq⟩))).comp q
        (contDiffAt_const.prodMk contDiffAt_id)
    exact (aeKI hRq j).trans
      (max_le_max le_rfl (hbound j hj s hs q hq))
  simpa only [Prod.norm_def] using Poincare.ODE.Linear.os4
    (y₀ := (y₀, v₀)) n hab (le_trans hC (le_max_right 1 C)) hU hW hUW hA
    (hy.prodMk hv) azn (fun q hq => Prod.ext (aeKM q hq) (bE7 q hq)) aUl ht hp
end Poincare.ODE.Jacobi
end
end
section
set_option autoImplicit true
noncomputable section
open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal
namespace Poincare.ODE.aOT
variable {E : Type*} [Qb E] [Qj ℝ E] [Qd E]
section aeHj
variable {y : ℝ → E} {y' : E} {a b τ : ℝ}
omit [Qd E] in
lemma gja
    (h : Qv y y' (Icc a b) τ) (hτ : τ ∈ Ico a b) :
    Qv y y' (Ici τ) τ := by
  apply h.mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Ioo (a - 1) b, Ioo_mem_nhds (by linarith [hτ.1]) hτ.2, ?_⟩
  intro s hs
  refine ⟨hτ.1.trans hs.2, le_of_lt hs.1.2⟩
omit [Qd E] in
lemma jcl
    (h : Qv y y' (Icc a b) τ) (hτ : τ ∈ Ioc a b) :
    Qv y y' (Iic τ) τ := by
  apply h.mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Ioo a (b + 1), Ioo_mem_nhds hτ.1 (by linarith [hτ.2]), ?_⟩
  intro s hs
  refine ⟨le_of_lt hs.1.1, hs.2.trans hτ.2⟩
end aeHj
section aeHk
variable {f : ℝ → E → E} {α : ℝ → E} {t₀ : ℝ}
theorem sia
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (arH : Qi (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (aEJ : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    (δ : E) :
    ∃ y : ℝ → E, bZn f α δ t₀ y (Icc (t₀ - T) (t₀ + T)) := by
  set A : ℝ → E →L[ℝ] E := fun t => fderiv ℝ (f t) (α t) with giy
  set v : ℝ → E → E := fun t y => (A t) y with eFu
  set r₀ : ℝ := ‖δ‖ with aeEh
  have fBo : 0 ≤ r₀ := norm_nonneg _
  have nGY : 0 < 1 - M * T := by linarith
  set a₀ : ℝ := (r₀ + 1) / (1 - M * T) with jbT
  have gjh : 0 < a₀ := div_pos (by linarith [fBo]) nGY
  have gji : 0 ≤ a₀ := le_of_lt gjh
  have nGZ : M * a₀ * T ≤ a₀ - r₀ := by
    have hkey : a₀ * (1 - M * T) = r₀ + 1 := by
      rw [jbT]; field_simp
    have h1 : a₀ - M * a₀ * T = r₀ + 1 := by
      have : a₀ - M * a₀ * T = a₀ * (1 - M * T) := by ring
      rw [this, hkey]
    linarith
  let tmin : ℝ := t₀ - T
  let tmax : ℝ := t₀ + T
  have nG0 : tmin ≤ t₀ := by change t₀ - T ≤ t₀; linarith
  have nG1 : t₀ ≤ tmax := by change t₀ ≤ t₀ + T; linarith
  let nG2 : Icc tmin tmax := ⟨t₀, ⟨nG0, nG1⟩⟩
  let aN : ℝ≥0 := ⟨a₀, gji⟩
  let rN : ℝ≥0 := ⟨r₀, fBo⟩
  let LN : ℝ≥0 := ⟨M * a₀, mul_nonneg hM gji⟩
  let KN : ℝ≥0 := ⟨M, hM⟩
  have hpl : IsPicardLindelof v nG2 (0 : E) aN rN LN KN := by
    refine
    { lipschitzOnWith := ?_,
      continuousOn := ?_,
      norm_le := ?_,
      mul_max_le := ?_ }
    · intro t ht
      have nG3 : ‖A t‖ ≤ M := aEJ t ht
      have hlip : Qq KN (A t) := (A t).lipschitzWith_of_opNorm_le nG3
      exact hlip.lipschitzOnWith (s := closedBall (0 : E) aN)
    · intro y _
      have bdo : Qm (fun B : E →L[ℝ] E => B y) :=
        (ContinuousLinearMap.apply ℝ E y).continuous
      exact bdo.comp_continuousOn arH
    · intro t ht y hy
      have nG4 : ‖A t‖ ≤ M := aEJ t ht
      have hy_norm : ‖y‖ ≤ a₀ := by
        have hy' : ‖y‖ ≤ (aN : ℝ) := by
          simpa [mem_closedBall_zero_iff] using hy
        change ‖y‖ ≤ (aN : ℝ)
        exact hy'
      change ‖v t y‖ ≤ (LN : ℝ)
      calc ‖v t y‖ = ‖(A t) y‖ := rfl
        _ ≤ ‖A t‖ * ‖y‖ := (A t).le_opNorm y
        _ ≤ M * a₀ := mul_le_mul nG4 hy_norm (norm_nonneg _) hM
    · change (LN : ℝ) * max (tmax - t₀) (t₀ - tmin) ≤ (aN : ℝ) - (rN : ℝ)
      have nG5 : max (tmax - t₀) (t₀ - tmin) = T := by
        have h1 : tmax - t₀ = T := by change (t₀ + T) - t₀ = T; ring
        have h2 : t₀ - tmin = T := by change t₀ - (t₀ - T) = T; ring
        rw [h1, h2]; exact max_self _
      rw [nG5]
      change M * a₀ * T ≤ a₀ - r₀
      exact nGZ
  have aeHl : δ ∈ closedBall (0 : E) rN := by
    rw [mem_closedBall_zero_iff]; change ‖δ‖ ≤ r₀; rfl
  obtain ⟨y, aeHm, aeHn⟩ :=
    hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt aeHl
  exact ⟨y, aeHm, fun τ hτ => aeHn τ hτ⟩
end aeHk
section aeHo
variable {f : ℝ → E → E} {α : ℝ → E} {t₀ : ℝ}
omit [Qd E] in
theorem bZn.nHK
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {δ : E} {y : ℝ → E}
    (hy : bZn f α δ t₀ y (Icc (t₀ - T) (t₀ + T)))
    (aEJ : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M) :
    ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖y t‖ ≤ ‖δ‖ * exp (M * T) := by
  intro t ht
  set A : ℝ → E →L[ℝ] E := fun t => fderiv ℝ (f t) (α t) with giy
  rcases le_or_gt t₀ t with eCm | bLf
  · have djd : Icc t₀ (t₀ + T) ⊆ Icc (t₀ - T) (t₀ + T) := Icc_subset_Icc_left (by linarith)
    have aeHp : Qi y (Icc t₀ (t₀ + T)) := hy.continuousOn.mono djd
    have aeHq : ∀ τ ∈ Ico t₀ (t₀ + T),
        Qv y ((A τ) (y τ)) (Ici τ) τ := by
      intro τ hτ
      have dLD : τ ∈ Icc (t₀ - T) (t₀ + T) := djd ⟨hτ.1, le_of_lt hτ.2⟩
      have hd := hy.2 τ dLD
      have g4o : τ ∈ Ico (t₀ - T) (t₀ + T) := ⟨dLD.1, hτ.2⟩
      exact gja hd g4o
    have hbound : ∀ τ ∈ Ico t₀ (t₀ + T), ‖(A τ) (y τ)‖ ≤ M * ‖y τ‖ + 0 := by
      intro τ hτ
      have dLD : τ ∈ Icc (t₀ - T) (t₀ + T) := djd ⟨hτ.1, le_of_lt hτ.2⟩
      calc ‖(A τ) (y τ)‖ ≤ ‖A τ‖ * ‖y τ‖ := (A τ).le_opNorm _
        _ ≤ M * ‖y τ‖ := by have := aEJ τ dLD; gcongr
        _ = M * ‖y τ‖ + 0 := by ring
    have oC : ‖y t₀‖ ≤ ‖δ‖ := by rw [hy.1]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := y) (f' := fun τ => (A τ) (y τ))
      (δ := ‖δ‖) (K := M) (ε := 0)
      aeHp aeHq oC hbound
    have aeHr : t ∈ Icc t₀ (t₀ + T) := ⟨eCm, ht.2⟩
    have kDM := hgr t aeHr
    rw [gronwallBound_ε0] at kDM
    have nHZ : exp (M * (t - t₀)) ≤ exp (M * T) := by
      apply exp_le_exp.mpr
      have : t - t₀ ≤ T := by linarith [ht.2]
      nlinarith [hM, this]
    calc ‖y t‖ ≤ ‖δ‖ * exp (M * (t - t₀)) := kDM
      _ ≤ ‖δ‖ * exp (M * T) := by
        apply mul_le_mul_of_nonneg_left nHZ (norm_nonneg _)
  · have jck : Icc (t₀ - T) t₀ ⊆ Icc (t₀ - T) (t₀ + T) := Icc_subset_Icc_right (by linarith)
    have aeHs : Qi y (Icc (t₀ - T) t₀) := hy.continuousOn.mono jck
    have aeHt : ∀ τ ∈ Ioc (t₀ - T) t₀,
        Qv y ((A τ) (y τ)) (Iic τ) τ := by
      intro τ hτ
      have dLD : τ ∈ Icc (t₀ - T) (t₀ + T) := jck ⟨le_of_lt hτ.1, hτ.2⟩
      have hd := hy.2 τ dLD
      have kDN : τ ∈ Ioc (t₀ - T) (t₀ + T) := ⟨hτ.1, by linarith [hτ.2]⟩
      exact jcl hd kDN
    let φ : ℝ → ℝ := fun s => 2 * t₀ - s
    let z : ℝ → E := y ∘ φ
    have hφ_cont : Qm φ := by
      change Continuous (fun s : ℝ => 2 * t₀ - s); fun_prop
    have nHO : Qi z (Icc t₀ (t₀ + T)) := by
      apply aeHs.comp hφ_cont.continuousOn
      intro s hs
      have h1 : t₀ ≤ s := hs.1
      have h2 : s ≤ t₀ + T := hs.2
      refine ⟨?_, ?_⟩
      · change t₀ - T ≤ 2 * t₀ - s; linarith
      · change 2 * t₀ - s ≤ t₀; linarith
    have nHP : ∀ τ ∈ Ico t₀ (t₀ + T),
        Qv z (-(A (2 * t₀ - τ)) (y (2 * t₀ - τ))) (Ici τ) τ := by
      intro τ hτ
      have aeHu : 2 * t₀ - τ ∈ Ioc (t₀ - T) t₀ :=
        ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have aeHv := aeHt (2 * t₀ - τ) aeHu
      have hφ : Qv φ (-1 : ℝ) (Ici τ) τ := by
        have h1 : Qn φ (-1 : ℝ) τ := by
          have h2 : Qn (fun s : ℝ => 2 * t₀ - s) (-1 : ℝ) τ := by
            exact (hasDerivAt_id' τ).const_sub (2 * t₀)
          exact h2
        exact h1.hasDerivWithinAt
      have hmaps : MapsTo φ (Ici τ) (Iic (2 * t₀ - τ)) := by
        intro s hs
        have hs_le : τ ≤ s := hs
        change 2 * t₀ - s ≤ 2 * t₀ - τ
        linarith
      have hcomp := HasDerivWithinAt.scomp (g₁ := y)
        (h := φ) τ aeHv hφ hmaps
      change Qv z _ (Ici τ) τ
      convert hcomp using 1
      module
    have hbound : ∀ τ ∈ Ico t₀ (t₀ + T),
        ‖-(A (2 * t₀ - τ)) (y (2 * t₀ - τ))‖ ≤ M * ‖z τ‖ + 0 := by
      intro τ hτ
      have bmt : 2 * t₀ - τ ∈ Icc (t₀ - T) (t₀ + T) := by
        refine ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      rw [norm_neg]
      change ‖(A (2 * t₀ - τ)) (y (2 * t₀ - τ))‖ ≤ M * ‖z τ‖ + 0
      calc ‖(A (2 * t₀ - τ)) (y (2 * t₀ - τ))‖
          ≤ ‖A (2 * t₀ - τ)‖ * ‖y (2 * t₀ - τ)‖ := (A (2 * t₀ - τ)).le_opNorm _
        _ ≤ M * ‖z τ‖ := by
            have := aEJ (2 * t₀ - τ) bmt
            change _ * _ ≤ M * ‖y (2 * t₀ - τ)‖
            gcongr
        _ = M * ‖z τ‖ + 0 := by ring
    have aeHw : ‖z t₀‖ ≤ ‖δ‖ := by
      change ‖y (2 * t₀ - t₀)‖ ≤ ‖δ‖
      have h0 : 2 * t₀ - t₀ = t₀ := by ring
      rw [h0, hy.1]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := z) (f' := fun τ => -(A (2 * t₀ - τ)) (y (2 * t₀ - τ)))
      (δ := ‖δ‖) (K := M) (ε := 0)
      nHO nHP aeHw hbound
    set τ' := 2 * t₀ - t with afKm
    have nHQ : τ' ∈ Icc t₀ (t₀ + T) := ⟨by linarith [bLf.le], by linarith [ht.1]⟩
    have g4p := hgr τ' nHQ
    rw [gronwallBound_ε0] at g4p
    have nHZ : exp (M * (τ' - t₀)) ≤ exp (M * T) := by
      apply exp_le_exp.mpr
      have : τ' - t₀ ≤ T := by change 2 * t₀ - t - t₀ ≤ T; linarith [ht.1]
      nlinarith [hM, this]
    have lFs : z τ' = y t := by
      change y (2 * t₀ - τ') = y t
      have : 2 * t₀ - τ' = t := by change 2 * t₀ - (2 * t₀ - t) = t; ring
      rw [this]
    rw [lFs] at g4p
    calc ‖y t‖ ≤ ‖δ‖ * exp (M * (τ' - t₀)) := g4p
      _ ≤ ‖δ‖ * exp (M * T) := by
        apply mul_le_mul_of_nonneg_left nHZ (norm_nonneg _)
end aeHo
section LinearMap
variable {f : ℝ → E → E} {α : ℝ → E} {t₀ : ℝ}
omit [Qd E] in
theorem bZn.aeHx
    {T : ℝ} (hT : 0 < T)
    (arH : Qi (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    {δ : E} {y₁ y₂ : ℝ → E}
    (h₁ : bZn f α δ t₀ y₁ (Icc (t₀ - T) (t₀ + T)))
    (h₂ : bZn f α δ t₀ y₂ (Icc (t₀ - T) (t₀ + T))) :
    EqOn y₁ y₂ (Icc (t₀ - T) (t₀ + T)) := by
  intro t ht
  have djW := h₁.linear_combination (c₁ := 1) (c₂ := -1) h₂
  have hdiff : bZn f α (0 : E) t₀ (fun s => y₁ s - y₂ s)
      (Icc (t₀ - T) (t₀ + T)) := by
    have jbp : (1 : ℝ) • δ + (-1 : ℝ) • δ = (0 : E) := by simp
    have jaY : (fun s => (1 : ℝ) • y₁ s + (-1 : ℝ) • y₂ s) = fun s => y₁ s - y₂ s := by
      funext s
      rw [one_smul]
      module
    rw [jbp, jaY] at djW
    exact djW
  obtain ⟨M, aRD, nG8⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (α τ)‖ ≤ M := by
    have jb3 : Qi (fun τ => ‖fderiv ℝ (f τ) (α τ)‖)
        (Icc (t₀ - T) (t₀ + T)) :=
      continuous_norm.comp_continuousOn arH
    have bxj : Qt (Icc (t₀ - T) (t₀ + T)) := isCompact_Icc
    have hne : (Icc (t₀ - T) (t₀ + T)).Nonempty := ⟨t₀, ⟨by linarith, by linarith⟩⟩
    rcases bxj.exists_isMaxOn hne jb3 with ⟨τ₁, _, nG7⟩
    exact ⟨‖fderiv ℝ (f τ₁) (α τ₁)‖, norm_nonneg _, fun τ hτ => nG7 hτ⟩
  have hbd := bZn.nHK (le_of_lt hT) aRD hdiff nG8 t ht
  rw [norm_zero, zero_mul] at hbd
  have hzero : y₁ t - y₂ t = 0 := norm_le_zero_iff.mp hbd
  exact sub_eq_zero.mp hzero
def cNI
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (arH : Qi (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (aEJ : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M) :
    E → ℝ → E :=
  fun δ => (sia hT hM hMT arH aEJ δ).choose
lemma e7P
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (arH : Qi (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (aEJ : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M) (δ : E) :
    bZn f α δ t₀
      (cNI hT hM hMT arH aEJ δ)
      (Icc (t₀ - T) (t₀ + T)) :=
  (sia hT hM hMT arH aEJ δ).choose_spec
lemma nH0
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (arH : Qi (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (aEJ : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    (c₁ c₂ : ℝ) (δ₁ δ₂ : E) {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    cNI hT hM hMT arH aEJ (c₁ • δ₁ + c₂ • δ₂) t
      = c₁ • cNI hT hM hMT arH aEJ δ₁ t
        + c₂ • cNI hT hM hMT arH aEJ δ₂ t := by
  set g4q := cNI hT hM hMT arH aEJ with afKn
  set y₁ := g4q δ₁ with hy₁
  set y₂ := g4q δ₂ with hy₂
  set y₁₂ := g4q (c₁ • δ₁ + c₂ • δ₂) with hy₁₂
  have h₁ : bZn f α δ₁ t₀ y₁ (Icc (t₀ - T) (t₀ + T)) :=
    e7P hT hM hMT arH aEJ δ₁
  have h₂ : bZn f α δ₂ t₀ y₂ (Icc (t₀ - T) (t₀ + T)) :=
    e7P hT hM hMT arH aEJ δ₂
  have aeHy : bZn f α (c₁ • δ₁ + c₂ • δ₂) t₀
      (fun s => c₁ • y₁ s + c₂ • y₂ s) (Icc (t₀ - T) (t₀ + T)) :=
    h₁.linear_combination (c₁ := c₁) (c₂ := c₂) h₂
  have h₁₂ : bZn f α (c₁ • δ₁ + c₂ • δ₂) t₀ y₁₂
      (Icc (t₀ - T) (t₀ + T)) :=
    e7P hT hM hMT arH aEJ (c₁ • δ₁ + c₂ • δ₂)
  exact (bZn.aeHx hT arH h₁₂ aeHy) ht
lemma nHT
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (arH : Qi (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (aEJ : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    (δ : E) {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    ‖cNI hT hM hMT arH aEJ δ t‖ ≤ exp (M * T) * ‖δ‖ := by
  have adR := e7P hT hM hMT arH aEJ δ
  have hbd := bZn.nHK
    (le_of_lt hT) hM adR aEJ t ht
  rw [mul_comm (‖δ‖) (exp (M * T))] at hbd
  exact hbd
def cFM
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (arH : Qi (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (aEJ : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    E →L[ℝ] E := by
  let L : E →ₗ[ℝ] E :=
  { toFun := fun δ => cNI hT hM hMT arH aEJ δ t,
    map_add' := fun δ₁ δ₂ => by
      have h := nH0 hT hM hMT arH aEJ 1 1 δ₁ δ₂ ht
      simpa using h,
    map_smul' := fun c δ => by
      have h0 :
          cNI hT hM hMT arH aEJ ((0 : ℝ) • δ + (0 : ℝ) • δ) t
            = (0 : ℝ) • cNI hT hM hMT arH aEJ δ t
              + (0 : ℝ) • cNI hT hM hMT arH aEJ δ t :=
        nH0 hT hM hMT arH aEJ 0 0 δ δ ht
      have h := nH0 hT hM hMT arH aEJ c 0 δ δ ht
      have cXF : c • δ + (0 : ℝ) • δ = c • δ := by simp
      have dLm : c • cNI hT hM hMT arH aEJ δ t
            + (0 : ℝ) • cNI hT hM hMT arH aEJ δ t
          = c • cNI hT hM hMT arH aEJ δ t := by simp
      rw [cXF] at h
      rw [dLm] at h
      exact h }
  refine L.mkContinuous (exp (M * T)) (fun δ => ?_)
  exact nHT hT hM hMT arH aEJ δ ht
@[simp]
lemma jco
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (arH : Qi (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (aEJ : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) (δ : E) :
    cFM hT hM hMT arH aEJ ht δ
      = cNI hT hM hMT arH aEJ δ t := rfl
end LinearMap
end Poincare.ODE.aOT
end
end
section
noncomputable section
namespace Poincare.Analysis.Dirichlet.Spectral
open Set
open scoped _root_.Topology _root_.InnerProductSpace NNReal
variable {ι H : Type*} [Qb H] [Qs ℝ H]
  [Qd H]
private def dwk (b : HilbertBasis ι ℝ H) (lam : ι → ℝ≥0) (t : ℝ) :
    FormalMultilinearSeries ℝ ℝ (H →L[ℝ] H) :=
  fun k => ContinuousMultilinearMap.mkPiRing ℝ (Fin k)
    (((-1 : ℝ) ^ k / (k.factorial : ℝ)) • b42 b lam k t)
private theorem nAG (b : HilbertBasis ι ℝ H) (lam : ι → ℝ≥0)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ≤ (dwk b lam t).radius := by
  let r : NNReal := ⟨t, ht.le⟩
  have hr : (r : ENNReal) ≤ (dwk b lam t).radius := by
    apply FormalMultilinearSeries.le_radius_of_bound _ 1
    intro k
    have hf : (0 : ℝ) < k.factorial := by positivity
    have hp : 0 < t ^ k := pow_pos ht k
    simp only [dwk, ContinuousMultilinearMap.norm_mkPiRing, norm_smul,
      norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_of_nonneg hf.le,
      NNReal.coe_mk]
    calc
      (1 / (k.factorial : ℝ) * ‖b42 b lam k t‖) * t ^ k ≤
          (1 / (k.factorial : ℝ) * ((k.factorial : ℝ) / t ^ k)) * t ^ k := by
        gcongr
        exact n8V b lam k ht
      _ = 1 := by field_simp
  calc
    ENNReal.ofReal t = (r : ENNReal) := by
      rw [ENNReal.coe_nnreal_eq]
      rfl
    _ ≤ (dwk b lam t).radius := hr
private theorem ad5j (b : HilbertBasis ι ℝ H) (lam : ι → ℝ≥0)
    {t h : ℝ} (ht : 0 < t) (hh : ‖h‖ < t) :
    (dwk b lam t).sum h = b42 b lam 0 (t + h) := by
  have hth : 0 < t + h := by
    have hh' : -t < h := by
      have fQ5 : |h| < t := by simpa [Real.norm_eq_abs] using hh
      exact (abs_lt.mp fQ5).1
    linarith
  have hmem : h ∈ Metric.eball 0 (dwk b lam t).radius := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    calc
      ENNReal.ofReal ‖h‖ < ENNReal.ofReal t :=
        (ENNReal.ofReal_lt_ofReal_iff ht).mpr hh
      _ = ENNReal.ofNNReal (⟨t, ht.le⟩ : NNReal) := by
        symm
        exact ENNReal.coe_nnreal_eq _
      _ ≤ (dwk b lam t).radius := by
        have hr := nAG b lam ht
        exact (ENNReal.coe_nnreal_eq (⟨t, ht.le⟩ : NNReal)).symm ▸ hr
  have hs := (dwk b lam t).hasSum hmem
  ext u
  apply b.repr.injective
  ext i
  let L : (H →L[ℝ] H) →L[ℝ] ℝ :=
    (innerSL ℝ (b i)).comp ((ContinuousLinearMap.apply ℝ H) u)
  have jU := L.hasSum hs
  have hexp := (NormedSpace.expSeries_div_hasSum_exp (-(lam i : ℝ) * h)).mul_right
    (Real.exp (-(lam i : ℝ) * t) * b.repr u i)
  rw [← Real.exp_eq_exp_ℝ] at hexp
  have bFe : (fun k => L ((dwk b lam t k) (fun _ => h))) =
      (fun k => (-(lam i : ℝ) * h) ^ k / (k.factorial : ℝ) *
        (Real.exp (-(lam i : ℝ) * t) * b.repr u i)) := by
    funext k
    simp only [dwk, ContinuousMultilinearMap.mkPiRing_apply,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_smul,
      smul_eq_mul]
    change h ^ k * ((-1 : ℝ) ^ k / (k.factorial : ℝ) *
      inner ℝ (b i) (b42 b lam k t u)) = _
    rw [← b.repr_apply_apply, fbZ b lam k ht]
    rw [show -(lam i : ℝ) * h = (-1 : ℝ) * (lam i : ℝ) * h by ring,
      mul_pow, mul_pow]
    ring
  rw [bFe] at jU
  have heq := jU.unique hexp
  change inner ℝ (b i) ((dwk b lam t).sum h u) = _ at heq
  rw [← b.repr_apply_apply] at heq
  rw [heq, fbZ b lam 0 hth, pow_zero, one_mul]
  rw [show -(lam i : ℝ) * (t + h) = -(lam i : ℝ) * h + -(lam i : ℝ) * t by ring,
    Real.exp_add]
  ring
theorem tmx (b : HilbertBasis ι ℝ H)
    (lam : ι → ℝ≥0) :
    AnalyticOnNhd ℝ (fun t : ℝ => b42 b lam 0 t) (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  have hp : HasFPowerSeriesOnBall (fun s => b42 b lam 0 s)
      (dwk b lam t) t (ENNReal.ofReal t) := by
    refine ⟨by simpa using nAG b lam ht', ENNReal.ofReal_pos.mpr ht', ?_⟩
    intro h hh
    have hh' : ‖h‖ < t := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right] at hh
      exact (ENNReal.ofReal_lt_ofReal_iff ht').mp (by simpa using hh)
    rw [← ad5j b lam ht hh']
    exact (dwk b lam t).hasSum
      (show h ∈ Metric.eball 0 (dwk b lam t).radius from by
        rw [Metric.mem_eball, edist_dist, dist_zero_right]
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ht').mpr hh')
          (nAG b lam ht'))
  exact hp.analyticAt
theorem tmv (b : HilbertBasis ι ℝ H) (lam : ι → ℝ≥0) (t : ℝ≥0) :
    Function.Injective (aKK b lam t) := by
  intro u v huv
  apply b.repr.injective
  ext i
  have hi := congrArg (fun z => b.repr z i) huv
  rw [eKb, eKb] at hi
  exact (mul_left_cancel₀ (ne_of_gt (gIH lam t i)) hi)
end Poincare.Analysis.Dirichlet.Spectral
end
end
section
noncomputable section
open Filter
open scoped Topology InnerProductSpace NNReal
namespace Poincare.Analysis.Dirichlet.fGK
variable {H : Type*} [Qb H] [Qs ℝ H] [Qd H]
theorem ad5l (T : H →L[ℝ] H) (hT : IsCompactOperator T)
    (hself : IsSelfAdjoint T) {ε : ℝ} (hε : 0 < ε) :
    Set.Finite {i : dlg T | ε ≤ |i.1.1|} := by
  classical
  by_contra enX
  rw [Set.not_finite] at enX
  let f : ℕ ↪ {i : dlg T | ε ≤ |i.1.1|} := enX.natEmbedding
  let b := gin T hT
  have hb : Orthonormal ℝ b := r93 T hT hself
  have dnI (i : dlg T) : T (b i) = i.1.1 • b i :=
    Module.End.mem_eigenspace_iff.mp (nAF T hT i)
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact (1 : ℝ)
  have hmem (n : ℕ) : T (b (f n)) ∈ K :=
    hTK ⟨b (f n), by simp [Metric.mem_closedBall, dist_zero_right, hb.1], rfl⟩
  obtain ⟨y, hy, ψ, hψ, hlim⟩ := hK.tendsto_subseq hmem
  have dM2 := hlim.cauchySeq
  rw [Metric.cauchySeq_iff'] at dM2
  obtain ⟨N, hN⟩ := dM2 ε hε
  have lZ := hN (N + 1) (Nat.le_succ N)
  have hne : (f (ψ (N + 1)) : dlg T) ≠ f (ψ N) := by
    intro heq
    exact (Nat.ne_of_gt (hψ (Nat.lt_succ_self N)))
      (f.injective (Subtype.ext heq))
  have hinner :
      ⟪T (b (f (ψ (N + 1)))) - T (b (f (ψ N))), b (f (ψ (N + 1)))⟫_ℝ =
        (f (ψ (N + 1))).1.1.1 := by
    rw [inner_sub_left, dnI, dnI, real_inner_smul_left, real_inner_smul_left,
      hb.inner_eq_zero hne.symm, mul_zero, sub_zero,
      real_inner_self_eq_norm_sq, hb.1, one_pow, mul_one]
  have acH : ε ≤ ‖T (b (f (ψ (N + 1)))) - T (b (f (ψ N)))‖ := by
    calc
      ε ≤ |(f (ψ (N + 1))).1.1.1| := (f (ψ (N + 1))).property
      _ = |⟪T (b (f (ψ (N + 1)))) - T (b (f (ψ N))), b (f (ψ (N + 1)))⟫_ℝ| :=
        congrArg abs hinner.symm
      _ ≤ ‖T (b (f (ψ (N + 1)))) - T (b (f (ψ N)))‖ * ‖b (f (ψ (N + 1)))‖ :=
        abs_real_inner_le_norm _ _
      _ = ‖T (b (f (ψ (N + 1)))) - T (b (f (ψ N)))‖ := by rw [hb.1, mul_one]
  rw [dist_eq_norm] at lZ
  exact (not_lt_of_ge acH) lZ
theorem ad5m (T : H →L[ℝ] H) (hT : IsCompactOperator T)
    (hself : IsSelfAdjoint T) {ε : ℝ} (hε : 0 < ε) :
    Set.Finite {i : dlg T | ε ≤ i.1.1} :=
  (ad5l T hT hself hε).subset
    (fun i hi => (show ε ≤ i.1.1 from hi).trans (le_abs_self _))
omit [Qd H] in
theorem ad5n (T : H →L[ℝ] H)
    (mo : ∀ u : H, 0 ≤ ⟪T u, u⟫_ℝ) (μ : fAR T) : 0 < μ.1 := by
  have hnonneg : 0 ≤ μ.1 := eigenvalue_nonneg_of_nonneg μ.2.2 (fun u => by
    change 0 ≤ ⟪u, T u⟫_ℝ
    rw [real_inner_comm]
    exact mo u)
  exact lt_of_le_of_ne hnonneg (Ne.symm μ.2.1)
theorem ad5o (T : H →L[ℝ] H) (hT : IsCompactOperator T)
    (hself : IsSelfAdjoint T) (hpos : ∀ i : dlg T, 0 < i.1.1)
    {R : ℝ} (hR : 0 ≤ R) :
    Set.Finite {i : dlg T | (1 - i.1.1) / i.1.1 ≤ R} := by
  apply (ad5m T hT hself (ε := 1 / (R + 1)) (by positivity)).subset
  intro i hi
  have hmul := (div_le_iff₀ (hpos i)).mp hi
  apply (div_le_iff₀ (by positivity : 0 < R + 1)).mpr
  nlinarith
theorem tmU (T : H →L[ℝ] H) (hT : IsCompactOperator T)
    (hself : IsSelfAdjoint T) (mo : ∀ u : H, 0 ≤ ⟪T u, u⟫_ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    Set.Finite {i : dlg T | (1 - i.1.1) / i.1.1 ≤ R} :=
  ad5o T hT hself (fun i => ad5n T mo i.1) hR
end Poincare.Analysis.Dirichlet.fGK
namespace Poincare.Analysis.Dirichlet.Spectral
end Poincare.Analysis.Dirichlet.Spectral
end
end
section
noncomputable section
set_option maxSynthPendingDepth 3
open Filter Set
open scoped ContDiff Topology
namespace Poincare.acI.Interior
variable {E : Type*} [Qb E] [Qj ℝ E]
def ceU (χ : E → ℝ) (center : E) (r : ℝ) (x : E) : ℝ :=
  χ (r⁻¹ • (x - center))
theorem gow {χ : E → ℝ} (hχ : Qh ℝ ∞ χ)
    (center : E) (r : ℝ) : Qh ℝ ∞ (ceU χ center r) := by
  exact hχ.comp ((contDiff_id.sub contDiff_const).const_smul _)
theorem r6e {χ : E → ℝ} (hχ : Qh ℝ ∞ χ)
    (center : E) (r : ℝ) (x : E) :
    fderiv ℝ (ceU χ center r) x =
      r⁻¹ • fderiv ℝ χ (r⁻¹ • (x - center)) := by
  have h := ((hχ.differentiable (by simp)) _).hasFDerivAt.comp x
    (((hasFDerivAt_id x).sub_const center).const_smul r⁻¹)
  change Qo (ceU χ center r) _ x at h
  rw [h.fderiv]
  ext v
  simp
theorem adT3 {χ : E → ℝ} (hχ : Qh ℝ ∞ χ)
    (center : E) (r : ℝ) (x v w : E) :
    fderiv ℝ (fderiv ℝ (ceU χ center r)) x v w =
      r⁻¹ * r⁻¹ * fderiv ℝ (fderiv ℝ χ) (r⁻¹ • (x - center)) v w := by
  have hdχ := (hχ.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).differentiable (by simp)
  have h := ((hdχ _).hasFDerivAt.comp x
    (((hasFDerivAt_id x).sub_const center).const_smul r⁻¹)).const_smul r⁻¹
  have heq : fderiv ℝ (ceU χ center r) =
      fun y => r⁻¹ • fderiv ℝ χ (r⁻¹ • (y - center)) :=
    funext (r6e hχ center r)
  change Qo (fun y => r⁻¹ • fderiv ℝ χ (r⁻¹ • (y - center))) _ x at h
  rw [heq, h.fderiv]
  simp [mul_assoc]
theorem jj6 {χ : E → ℝ} (hχ : Qh ℝ ∞ χ)
    {C r : ℝ} (hr : 0 < r) (hb : ∀ x, ‖fderiv ℝ χ x‖ ≤ C)
    (center x : E) : ‖fderiv ℝ (ceU χ center r) x‖ ≤ C / r := by
  rw [r6e hχ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  simpa only [div_eq_mul_inv, mul_comm] using
    mul_le_mul_of_nonneg_left (hb (r⁻¹ • (x - center))) (inv_nonneg.mpr hr.le)
theorem n1x {χ : E → ℝ} (hχ : Qh ℝ ∞ χ)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hb : ∀ x, ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ C)
    (center x : E) : ‖fderiv ℝ (fderiv ℝ (ceU χ center r)) x‖ ≤ C / r ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [adT3 hχ, norm_mul, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  calc
    _ ≤ (r⁻¹ * r⁻¹) * ((‖fderiv ℝ (fderiv ℝ χ) (r⁻¹ • (x - center))‖ * ‖v‖) * ‖w‖) := by
      gcongr
      exact ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ (r⁻¹ * r⁻¹) * ((C * ‖v‖) * ‖w‖) := by gcongr; exact hb _
    _ = _ := by simp [div_eq_mul_inv, pow_two]; ring
section FiniteDimension
variable [FiniteDimensional ℝ E] [HasContDiffBump E]
def be7 : ContDiffBump (0 : E) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
theorem jj5 :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ x : E, ‖fderiv ℝ (be7 (E := E) : E → ℝ) x‖ ≤ C₁) ∧
      (∀ x : E, ‖fderiv ℝ (fderiv ℝ (be7 (E := E) : E → ℝ)) x‖ ≤ C₂) := by
  have hχ : Qh ℝ ∞ (be7 (E := E) : E → ℝ) := be7.contDiff
  have hc : Qf (be7 (E := E) : E → ℝ) := be7.hasCompactSupport
  obtain ⟨C₁, h₁⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hχ.continuous_fderiv (by simp))
  obtain ⟨C₂, h₂⟩ := ((hc.fderiv ℝ).fderiv ℝ).exists_bound_of_continuous
    ((hχ.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).continuous_fderiv (by simp))
  exact ⟨max 0 C₁, max 0 C₂, le_max_left _ _, le_max_left _ _,
    fun x => (h₁ x).trans (le_max_right _ _), fun x => (h₂ x).trans (le_max_right _ _)⟩
omit [FiniteDimensional ℝ E] in
theorem gox (center : E) (r : ℝ) (x : E) :
    ceU (be7 (E := E)) center r x ∈ Icc (0 : ℝ) 1 :=
  ⟨be7.nonneg, be7.le_one⟩
omit [FiniteDimensional ℝ E] in
theorem r6f {r : ℝ} (hr : 0 < r) (center x : E)
    (hx : r ≤ ‖x - center‖) : ceU (be7 (E := E)) center r x = 0 := by
  apply be7.zero_of_le_dist
  change 1 ≤ dist (r⁻¹ • (x - center)) 0
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  simpa only [div_eq_inv_mul] using (one_le_div hr).mpr hx
omit [FiniteDimensional ℝ E] in
theorem jkv {r : ℝ} (hr : 0 < r)
    (center : E) {x : E} (hx : ‖x - center‖ < r / 2) :
    ceU (be7 (E := E)) center r =ᶠ[𝓝 x] fun _ => 1 := by
  have hmem : r⁻¹ • (x - center) ∈ Metric.ball (0 : E) (be7 (E := E)).rIn := by
    change dist (r⁻¹ • (x - center)) 0 < (1 / 2 : ℝ)
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    rw [← div_eq_inv_mul, div_lt_iff₀ hr]
    linarith
  exact be7.eventuallyEq_one_of_mem_ball hmem |>.comp_tendsto
    (((continuous_id.sub continuous_const).const_smul r⁻¹).tendsto x)
omit [FiniteDimensional ℝ E] in
theorem hjg {r : ℝ} (hr : 0 < r) (center : E) :
    tsupport (ceU (be7 (E := E)) center r) ⊆
      Metric.closedBall center r := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact le_of_lt (lt_of_not_ge fun h => hx (r6f hr center x h))
theorem kPd {r : ℝ} (hr : 0 < r) (center : E) :
    Qf (ceU (be7 (E := E)) center r) :=
  (isCompact_closedBall center r).of_isClosed_subset (isClosed_tsupport _)
    (hjg hr center)
end FiniteDimension
def bl9 (T s : ℝ) : ℝ :=
  ceU (be7 (E := ℝ)) T T s
theorem goE (T : ℝ) : Qh ℝ ∞ (bl9 T) :=
  gow be7.contDiff T T
theorem eJx (T s : ℝ) : bl9 T s ∈ Icc (0 : ℝ) 1 :=
  gox T T s
theorem n04 {T : ℝ} (hT : 0 < T) : bl9 T 0 = 0 := by
  apply r6f hT
  simp [Real.norm_eq_abs, abs_of_pos hT]
theorem kPB {T s : ℝ} (hT : 0 < T)
    (hs : T / 2 < s) (hsT : s ≤ T) : bl9 T =ᶠ[𝓝 s] fun _ => 1 := by
  apply jkv hT
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hsT)]
  linarith
theorem adT4 {T s : ℝ} (hT : 0 < T)
    (hs : T / 2 < s) (hsT : s ≤ T) : deriv (bl9 T) s = 0 := by
  rw [(kPB hT hs hsT).deriv_eq, deriv_const]
theorem adT5 {C T : ℝ} (hT : 0 < T)
    (hC : ∀ x : ℝ, ‖fderiv ℝ (be7 (E := ℝ) : ℝ → ℝ) x‖ ≤ C)
    (s : ℝ) : ‖deriv (bl9 T) s‖ ≤ C / T := by
  rw [norm_deriv_eq_norm_fderiv]
  exact jj6 be7.contDiff hT hC T s
end Poincare.acI.Interior
end
end
section
set_option autoImplicit true
noncomputable section
set_option maxSynthPendingDepth 3
open Asymptotics Filter MeasureTheory Real Set
open scoped Interval NNReal RealInnerProductSpace Topology
namespace Poincare.acI.Interior.Kernel
section adWa
variable {V F : Type*}
  [Qb V] [Qs ℝ V] [FiniteDimensional ℝ V]
  [Qb F] [Qj ℝ F]
def cGD : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] F :=
  ∑ i : Fin (Module.finrank ℝ V),
    (ContinuousLinearMap.apply ℝ F ((stdOrthonormalBasis ℝ V) i)).comp
      (ContinuousLinearMap.apply ℝ (V →L[ℝ] F)
        ((stdOrthonormalBasis ℝ V) i))
@[simp]
theorem r6I (A : V →L[ℝ] V →L[ℝ] F) :
    cGD A =
      ∑ i : Fin (Module.finrank ℝ V),
        A ((stdOrthonormalBasis ℝ V) i)
          ((stdOrthonormalBasis ℝ V) i) := by
  simp [cGD]
theorem adWb
    (A B : V →L[ℝ] V →L[ℝ] F) :
    dist (cGD A) (cGD B) ≤
      Module.finrank ℝ V * dist A B := by
  rw [dist_eq_norm, ← map_sub]
  simp only [r6I]
  calc
    ‖∑ i : Fin (Module.finrank ℝ V),
        (A - B) ((stdOrthonormalBasis ℝ V) i)
          ((stdOrthonormalBasis ℝ V) i)‖ ≤
        ∑ i : Fin (Module.finrank ℝ V),
          ‖(A - B) ((stdOrthonormalBasis ℝ V) i)
            ((stdOrthonormalBasis ℝ V) i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ V), ‖A - B‖ := by
      gcongr with i
      calc
        ‖(A - B) ((stdOrthonormalBasis ℝ V) i)
            ((stdOrthonormalBasis ℝ V) i)‖ ≤
            ‖(A - B) ((stdOrthonormalBasis ℝ V) i)‖ *
              ‖(stdOrthonormalBasis ℝ V) i‖ :=
          ((A - B) ((stdOrthonormalBasis ℝ V) i)).le_opNorm _
        _ ≤ (‖A - B‖ * ‖(stdOrthonormalBasis ℝ V) i‖) *
              ‖(stdOrthonormalBasis ℝ V) i‖ := by
          gcongr
          exact (A - B).le_opNorm _
        _ = ‖A - B‖ := by simp
    _ = Module.finrank ℝ V * dist A B := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      congr 1
      exact (dist_eq_norm A B).symm
def c6w (d2u : Qc V (V →L[ℝ] V →L[ℝ] F)) :
    Qc V F :=
  ⟨⟨fun x => cGD (V := V) (F := F) (d2u x),
      (cGD (V := V) (F := F)).continuous.comp d2u.continuous⟩, by
    obtain ⟨C, hC⟩ := d2u.bounded
    refine ⟨Module.finrank ℝ V * C, fun x y => ?_⟩
    exact (adWb (d2u x) (d2u y)).trans
      (mul_le_mul_of_nonneg_left (hC x y) (Nat.cast_nonneg _))⟩
@[simp]
theorem adWc
    (d2u : Qc V (V →L[ℝ] V →L[ℝ] F)) (x : V) :
    c6w d2u x =
      ∑ i : Fin (Module.finrank ℝ V),
        d2u x ((stdOrthonormalBasis ℝ V) i)
          ((stdOrthonormalBasis ℝ V) i) := by
  simp [c6w]
end adWa
section adWd
variable {V F : Type*}
  [Qb V] [Qs ℝ V] [FiniteDimensional ℝ V]
  [Qk V] [Qu V]
  [Nontrivial V]
  [Qb F] [Qj ℝ F] [Qd F]
def aGC (t : ℝ) (u : Qc V F) (x : V) : F :=
  ∫ z : V, auo z • u (x - afG t • z)
omit [Nontrivial V]
  [Qd F] in
theorem ghW {t : ℝ} (ht : 0 < t)
    (u : Qc V F) (x : V) :
    eln t u x = aGC t u x := by
  let r := afG t
  have hr : 0 < r := by
    simpa only [r] using a1q ht
  let f : V → F := fun z => auo z • u (x - r • z)
  have jg :=
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V) f hr.le
  have bvy :
      (∫ y : V, auo (r⁻¹ • y) • u (x - y)) =
        r ^ Module.finrank ℝ V •
          ∫ z : V, auo z • u (x - r • z) := by
    simpa only [f, smul_smul, mul_inv_cancel₀ hr.ne', one_smul] using jg
  unfold eln e7g eFK aGC
  change
    (∫ y : V,
      ((r ^ Module.finrank ℝ V)⁻¹ * auo (r⁻¹ • y)) • u (x - y)) = _
  calc
    (∫ y : V,
        ((r ^ Module.finrank ℝ V)⁻¹ * auo (r⁻¹ • y)) • u (x - y)) =
        (r ^ Module.finrank ℝ V)⁻¹ •
          ∫ y : V, auo (r⁻¹ • y) • u (x - y) := by
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards with y
      rw [mul_smul]
    _ = (r ^ Module.finrank ℝ V)⁻¹ •
          (r ^ Module.finrank ℝ V •
            ∫ z : V, auo z • u (x - r • z)) := by
      rw [bvy]
    _ = ∫ z : V, auo z • u (x - r • z) := by
      rw [inv_smul_smul₀ (pow_ne_zero _ hr.ne')]
omit [Qd F] in
theorem r6G (u : Qc V F) (x : V) :
    Qm (fun t : ℝ => aGC t u x) := by
  unfold aGC
  apply continuous_of_dominated
    (bound := fun z : V => ‖u‖ * auo z)
  · intro t
    apply Continuous.aestronglyMeasurable
    unfold auo
    fun_prop
  · intro t
    apply Filter.Eventually.of_forall
    intro z
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cxF z)]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (cxF z)
  · exact (eFJ (V := V)).const_mul ‖u‖
  · apply Filter.Eventually.of_forall
    intro z
    unfold afG
    fun_prop
omit [Nontrivial V] in
@[simp]
theorem adVq (u : Qc V F) (x : V) :
    aGC 0 u x = u x := by
  unfold aGC afG
  simp only [Real.sqrt_zero, zero_smul, sub_zero]
  rw [integral_smul_const, r6N, one_smul]
omit [Qd F] in
theorem nyF (t : ℝ) (u : Qc V F) (x : V) :
    ‖aGC t u x‖ ≤ ‖u‖ := by
  unfold aGC
  calc
    ‖∫ z : V, auo z • u (x - afG t • z)‖ ≤
        ∫ z : V, ‖u‖ * auo z := by
      apply norm_integral_le_of_norm_le
        ((eFJ (V := V)).const_mul ‖u‖)
      filter_upwards with z
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (cxF z)]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left
        (u.norm_coe_le_norm (x - afG t • z)) (cxF z)
    _ = ‖u‖ := by
      rw [integral_const_mul, r6N, mul_one]
omit [Nontrivial V]
  [Qd F] in
private theorem g27 {K : V → ℝ} (hK : Integrable K)
    (u : Qc V F) {p : V → V} (hp : Qm p) :
    Integrable (fun z : V => K z • u (p z)) := by
  refine (hK.norm.mul_const ‖u‖).mono' ?_ ?_
  · exact hK.aestronglyMeasurable.smul
      ((u.continuous.comp hp).aestronglyMeasurable)
  · filter_upwards with z
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm (p z)) (norm_nonneg _)
theorem s3q {G : Type*}
    [Qb G] [Qj ℝ G] [Qd G]
    (L : F →L[ℝ] G) (t : ℝ) (u : Qc V F) (x : V) :
    L (aGC t u x) =
      aGC t (L.compLeftContinuousBounded V u) x := by
  have hint : Integrable
      (fun z : V => auo z • u (x - afG t • z)) :=
    g27 (eFJ (V := V)) u (by fun_prop)
  unfold aGC
  rw [← L.integral_comp_comm hint]
  apply integral_congr_ae
  filter_upwards with z
  simp
omit [Qd F] in
theorem nyG (t : ℝ)
    (u : Qc V F)
    (du : Qc V (V →L[ℝ] F))
    (hu : ∀ x : V, Qo (u : V → F) (du x) x) (x : V) :
    Qo (fun y : V => aGC t u y) (aGC t du x) x := by
  let F₀ : V → V → F := fun y z =>
    auo z • u (y - afG t • z)
  let F₁ : V → V → (V →L[ℝ] F) := fun y z =>
    auo z • du (y - afG t • z)
  let bound : V → ℝ := fun z => ‖du‖ * auo z
  have hs : (Set.univ : Set V) ∈ 𝓝 x := Filter.univ_mem
  have hmeas : ∀ᶠ y in 𝓝 x,
      AEStronglyMeasurable (F₀ y) (volume : Measure V) := by
    apply Filter.Eventually.of_forall
    intro y
    apply Continuous.aestronglyMeasurable
    dsimp only [F₀]
    unfold auo
    fun_prop
  have hint : Integrable (F₀ x) := by
    dsimp only [F₀]
    exact g27 (eFJ (V := V)) u (by fun_prop)
  have nyY : AEStronglyMeasurable (F₁ x) (volume : Measure V) := by
    apply Continuous.aestronglyMeasurable
    dsimp only [F₁]
    unfold auo
    fun_prop
  have hbound : ∀ᵐ z ∂(volume : Measure V), ∀ y ∈ Set.univ,
      ‖F₁ y z‖ ≤ bound z := by
    apply Filter.Eventually.of_forall
    intro z y hy
    dsimp only [F₁, bound]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (cxF z)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left
      (du.norm_coe_le_norm (y - afG t • z)) (cxF z)
  have nyZ : Integrable bound := by
    dsimp only [bound]
    exact (eFJ (V := V)).const_mul ‖du‖
  have hdiff : ∀ᵐ z ∂(volume : Measure V), ∀ y ∈ Set.univ,
      Qo (F₀ · z) (F₁ y z) y := by
    apply Filter.Eventually.of_forall
    intro z y hy
    have harg : Qo (fun q : V => q - afG t • z)
        (ContinuousLinearMap.id ℝ V) y :=
      (hasFDerivAt_id y).sub_const (afG t • z)
    have hcomp := (hu (y - afG t • z)).comp y harg
    dsimp only [F₀, F₁]
    exact hcomp.const_smul (auo z)
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F₀) (F' := F₁) (bound := bound) hs hmeas hint nyY
      hbound nyZ hdiff
  simpa only [F₀, F₁, aGC] using key
private theorem adWe :
    Integrable (fun z : V => ‖z‖ * auo z) := by
  have h := (cYM (V := V) 1
    (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹)).const_mul (aQ3 V)⁻¹
  have heq : (fun z : V => ‖z‖ * auo z) = fun z : V =>
      (aQ3 V)⁻¹ *
        (‖z‖ ^ 1 * Real.exp (-(4 : ℝ)⁻¹ * ‖z‖ ^ 2)) := by
    funext z
    unfold auo
    ring
  rw [heq]
  exact h
private def eFN (t : ℝ)
    (du : Qc V (V →L[ℝ] F)) (x z : V) : F :=
  auo z •
    du (x - afG t • z) ((-(2 * afG t)⁻¹) • z)
omit [Qd F] in
theorem adWf {t : ℝ} (ht : 0 < t)
    (u : Qc V F)
    (du : Qc V (V →L[ℝ] F))
    (hu : ∀ x : V, Qo (u : V → F) (du x) x) (x : V) :
    Qn (fun s : ℝ => aGC s u x)
      (∫ z : V, eFN t du x z) t := by
  let s₀ : ℝ := t / 2
  have hs₀ : 0 < s₀ := by
    dsimp only [s₀]
    linarith
  let r₀ : ℝ := afG s₀
  have hr₀ : 0 < r₀ := by
    simpa only [r₀] using a1q hs₀
  let F₀ : ℝ → V → F := fun s z =>
    auo z • u (x - afG s • z)
  let F₁ : ℝ → V → F := fun s z => eFN s du x z
  let bound : V → ℝ := fun z =>
    ((2 * r₀)⁻¹ * ‖du‖) * (‖z‖ * auo z)
  have hs : Set.Ioi s₀ ∈ 𝓝 t := Ioi_mem_nhds (by
    dsimp only [s₀]
    linarith)
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F₀ s) := by
    apply Filter.Eventually.of_forall
    intro s
    apply Continuous.aestronglyMeasurable
    dsimp only [F₀]
    unfold auo
    fun_prop
  have hint : Integrable (F₀ t) := by
    apply g27 (eFJ (V := V)) u
    fun_prop
  have nyY : AEStronglyMeasurable (F₁ t) := by
    apply Continuous.aestronglyMeasurable
    dsimp only [F₁, eFN]
    unfold auo
    fun_prop
  have nyZ : Integrable bound := by
    dsimp only [bound]
    exact (adWe (V := V)).const_mul _
  have hcoef : ∀ s ∈ Set.Ioi s₀,
      ‖(-(2 * afG s)⁻¹ : ℝ)‖ ≤ (2 * r₀)⁻¹ := by
    intro s hs_mem
    have dwb : 0 < s := hs₀.trans hs_mem
    have hrs : r₀ ≤ afG s := by
      dsimp only [r₀, afG]
      exact Real.sqrt_le_sqrt hs_mem.le
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (mul_pos (by norm_num)
      (a1q dwb)))]
    exact (inv_le_inv₀ (mul_pos (by norm_num) (a1q dwb))
      (mul_pos (by norm_num) hr₀)).2 (mul_le_mul_of_nonneg_left hrs (by norm_num))
  have hbound : ∀ᵐ z ∂(volume : Measure V), ∀ s ∈ Set.Ioi s₀,
      ‖F₁ s z‖ ≤ bound z := by
    apply Filter.Eventually.of_forall
    intro z s hs_mem
    have hc := hcoef s hs_mem
    dsimp only [F₁, eFN, bound]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cxF z)]
    calc
      auo z *
          ‖du (x - afG s • z) ((-(2 * afG s)⁻¹) • z)‖ ≤
          auo z *
            (‖du (x - afG s • z)‖ * ‖(-(2 * afG s)⁻¹ : ℝ) • z‖) := by
        exact mul_le_mul_of_nonneg_left
          ((du (x - afG s • z)).le_opNorm _) (cxF z)
      _ ≤ auo z * (‖du‖ * ((2 * r₀)⁻¹ * ‖z‖)) := by
        rw [norm_smul]
        apply mul_le_mul_of_nonneg_left _ (cxF z)
        calc
          ‖du (x - afG s • z)‖ *
                (‖(-(2 * afG s)⁻¹ : ℝ)‖ * ‖z‖) ≤
              ‖du‖ * (‖(-(2 * afG s)⁻¹ : ℝ)‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_right
              (du.norm_coe_le_norm (x - afG s • z))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ ≤ ‖du‖ * ((2 * r₀)⁻¹ * ‖z‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
              (norm_nonneg du)
      _ = ((2 * r₀)⁻¹ * ‖du‖) * (‖z‖ * auo z) := by ring
  have hdiff : ∀ᵐ z ∂(volume : Measure V), ∀ s ∈ Set.Ioi s₀,
      Qn (F₀ · z) (F₁ s z) s := by
    apply Filter.Eventually.of_forall
    intro z s hs_mem
    have dwb : 0 < s := hs₀.trans hs_mem
    have jg : Qn afG (1 / (2 * afG s)) s := by
      exact (Real.hasDerivAt_sqrt dwb.ne').congr_of_eventuallyEq <|
        Filter.Eventually.of_forall fun q => by rfl
    have harg : Qn (fun q : ℝ => x - afG q • z)
        ((-(2 * afG s)⁻¹) • z) s := by
      refine ((hasDerivAt_const s x).sub (jg.smul_const z)).congr_deriv ?_
      simp only [zero_sub, one_div, neg_smul]
    have hcomp := (hu (x - afG s • z)).comp_hasDerivAt s harg
    dsimp only [F₀, F₁, eFN]
    exact hcomp.const_smul (auo z)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F₀) (F' := F₁) (bound := bound) hs hmeas hint nyY
      hbound nyZ hdiff
  simpa only [F₀, F₁, aGC] using key.2
private def ny0
    (du : Qc V (V →L[ℝ] F)) (v : V) :
    Qc V F :=
  (ContinuousLinearMap.apply ℝ F v).compLeftContinuousBounded V du
private def r63
    (d2u : Qc V (V →L[ℝ] V →L[ℝ] F))
    (v w : V) : Qc V F :=
  ((ContinuousLinearMap.apply ℝ F w).comp
    (ContinuousLinearMap.apply ℝ (V →L[ℝ] F) v)).compLeftContinuousBounded V d2u
omit [FiniteDimensional ℝ V]
  [Qk V]
  [Qu V]
  [Nontrivial V]
  [Qd F] in
@[simp] private theorem r65
    (du : Qc V (V →L[ℝ] F)) (v x : V) :
    ny0 du v x = du x v := rfl
omit [FiniteDimensional ℝ V]
  [Qk V]
  [Qu V]
  [Nontrivial V]
  [Qd F] in
@[simp] private theorem adWg
    (d2u : Qc V (V →L[ℝ] V →L[ℝ] F))
    (v w x : V) : r63 d2u v w x = d2u x v w := rfl
private theorem adWh (v : V) :
    Integrable (b8w v : V → ℝ) := by
  refine (i9a (V := V) (t := (1 : ℝ)) (by norm_num) v).congr ?_
  filter_upwards with x
  simp [cqp, afG]
omit [Qd F] in
theorem adWi {t : ℝ} (ht : 0 < t)
    (du : Qc V (V →L[ℝ] F))
    (d2u : Qc V (V →L[ℝ] V →L[ℝ] F))
    (hdu : ∀ x : V, Qo (du : V → V →L[ℝ] F) (d2u x) x)
    (x : V) :
    (∫ z : V, eFN t du x z) = aGC t (c6w d2u) x := by
  let r := afG t
  have hr : 0 < r := by
    simpa only [r] using a1q ht
  let b := stdOrthonormalBasis ℝ V
  let p : V → V := fun z => x - r • z
  have hp : Qm p := by
    dsimp only [p]
    fun_prop
  have harg : ∀ z : V,
      Qo p (-r • ContinuousLinearMap.id ℝ V) z := by
    intro z
    dsimp only [p]
    refine (((hasFDerivAt_const x z).sub
      ((r • ContinuousLinearMap.id ℝ V).hasFDerivAt)).congr_fderiv (by simp)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y => by rfl
  have cCG : ∀ (i : Fin (Module.finrank ℝ V)) (z : V),
      fderiv ℝ (fun y : V => du (p y) (b i)) z (b i) =
        (-r) • d2u (p z) (b i) (b i) := by
    intro i z
    let ev : (V →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (b i)
    have hcomp := (hdu (p z)).comp z (harg z)
    have heval := ev.hasFDerivAt.comp z hcomp
    have hfd : fderiv ℝ (fun y : V => du (p y) (b i)) z =
        ev.comp ((d2u (p z)).comp (-r • ContinuousLinearMap.id ℝ V)) := by
      exact (heval.congr_of_eventuallyEq <|
        Filter.Eventually.of_forall fun y => by rfl).fderiv
    rw [hfd]
    simp [ev]
  have myx : ∀ (i : Fin (Module.finrank ℝ V)) (z : V),
      Je ℝ (fun y : V => du (p y) (b i)) z := by
    intro i z
    let ev : (V →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (b i)
    exact (ev.hasFDerivAt.comp z ((hdu (p z)).comp z (harg z))).differentiableAt
  have r66 : ∀ i : Fin (Module.finrank ℝ V),
      Integrable (fun z : V => b8w (b i) z • du (p z) (b i)) := by
    intro i
    simpa only [r65] using
      g27 (adWh (V := V) (b i)) (ny0 du (b i)) hp
  have r67 : ∀ i : Fin (Module.finrank ℝ V),
      Integrable (fun z : V => auo z • d2u (p z) (b i) (b i)) := by
    intro i
    simpa only [adWg] using
      g27 (eFJ (V := V)) (r63 d2u (b i) (b i)) hp
  have adWj : ∀ i : Fin (Module.finrank ℝ V),
      Integrable (fun z : V => auo z • du (p z) (b i)) := by
    intro i
    simpa only [r65] using
      g27 (eFJ (V := V)) (ny0 du (b i)) hp
  have aqU : ∀ i : Fin (Module.finrank ℝ V),
      (∫ z : V, b8w (b i) z • du (p z) (b i)) =
        r • ∫ z : V, auo z • d2u (p z) (b i) (b i) := by
    intro i
    have hleft : Integrable (fun z : V =>
        fderiv ℝ (auo : V → ℝ) z (b i) • du (p z) (b i)) := by
      simpa only [(ghX _).fderiv, nyM] using r66 i
    have hright : Integrable (fun z : V =>
        auo z • fderiv ℝ (fun y : V => du (p y) (b i)) z (b i)) := by
      have hi : Integrable
          (fun z : V => auo z • d2u (p z) (b i) (b i)) := r67 i
      have z8 := hi.smul (-r)
      refine z8.congr (Filter.Eventually.of_forall fun z => ?_)
      change (-r) • (auo z • d2u (p z) (b i) (b i)) =
        auo z • fderiv ℝ (fun y : V => du (p y) (b i)) z (b i)
      rw [cCG i z]
      simp only [smul_smul]
      congr 1
      ring
    have hzero : Integrable (fun z : V => auo z • du (p z) (b i)) :=
      adWj i
    have b96 := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (f := auo) (g := fun z : V => du (p z) (b i)) (v := b i)
      hleft hright hzero
      (fun z _ => (ghX z).differentiableAt)
      (fun z _ => myx i z)
    simp_rw [(ghX _).fderiv, nyM, cCG i] at b96
    have xg :
        (∫ z : V, auo z • ((-r) • d2u (p z) (b i) (b i))) =
          (-r) • ∫ z : V, auo z • d2u (p z) (b i) (b i) := by
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards with z
      simp only [smul_smul]
      congr 1
      ring
    calc
      (∫ z : V, b8w (b i) z • du (p z) (b i)) =
          -(∫ z : V, auo z • ((-r) • d2u (p z) (b i) (b i))) := by
        rw [b96]
        simp
      _ = -((-r) • ∫ z : V, auo z • d2u (p z) (b i) (b i)) := by
        rw [xg]
      _ = r • ∫ z : V, auo z • d2u (p z) (b i) (b i) := by
        simp
  have hdir : ∀ i : Fin (Module.finrank ℝ V),
      (∫ z : V, r⁻¹ • (b8w (b i) z • du (p z) (b i))) =
        ∫ z : V, auo z • d2u (p z) (b i) (b i) := by
    intro i
    rw [integral_smul, aqU i, inv_smul_smul₀ hr.ne']
  have hpoint : ∀ z : V, eFN t du x z =
      ∑ i : Fin (Module.finrank ℝ V),
        r⁻¹ • (b8w (b i) z • du (p z) (b i)) := by
    intro z
    have hz := b.sum_repr' z
    unfold eFN
    change auo z • du (p z) ((-(2 * r)⁻¹) • z) = _
    conv_lhs => rw [← hz]
    simp only [map_smul, map_sum, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro i hi
    unfold b8w
    rw [real_inner_comm z (b i)]
    rw [hz]
    congr 1
    field_simp [hr.ne']
  have adWk : ∀ i : Fin (Module.finrank ℝ V),
      Integrable (fun z : V => r⁻¹ • (b8w (b i) z • du (p z) (b i))) :=
    fun i => by
      have hi : Integrable
          (fun z : V => b8w (b i) z • du (p z) (b i)) := r66 i
      exact hi.smul r⁻¹
  unfold aGC
  change (∫ z : V, eFN t du x z) =
    ∫ z : V, auo z • c6w d2u (p z)
  calc
    (∫ z : V, eFN t du x z) =
        ∫ z : V, ∑ i : Fin (Module.finrank ℝ V),
          r⁻¹ • (b8w (b i) z • du (p z) (b i)) := by
      apply integral_congr_ae
      filter_upwards with z
      exact hpoint z
    _ = ∑ i : Fin (Module.finrank ℝ V),
          ∫ z : V, r⁻¹ • (b8w (b i) z • du (p z) (b i)) := by
      rw [MeasureTheory.integral_finsetSum _ (fun i _ => adWk i)]
    _ = ∑ i : Fin (Module.finrank ℝ V),
          ∫ z : V, auo z • d2u (p z) (b i) (b i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hdir i
    _ = ∫ z : V, ∑ i : Fin (Module.finrank ℝ V),
          auo z • d2u (p z) (b i) (b i) := by
      rw [MeasureTheory.integral_finsetSum _ (fun i _ => r67 i)]
    _ = ∫ z : V, auo z • c6w d2u (p z) := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [adWc, b, Finset.smul_sum]
omit [Qd F] in
theorem adVm {t : ℝ} (ht : 0 < t)
    (u : Qc V F)
    (du : Qc V (V →L[ℝ] F))
    (d2u : Qc V (V →L[ℝ] V →L[ℝ] F))
    (hu : ∀ x : V, Qo (u : V → F) (du x) x)
    (hdu : ∀ x : V, Qo (du : V → V →L[ℝ] F) (d2u x) x)
    (x : V) :
    Qn (fun s : ℝ => eln s u x) (eln t (c6w d2u) x) t := by
  have abK := adWf ht u du hu x
  rw [adWi ht du d2u hdu x, ← ghW ht] at abK
  apply abK.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact ghW hs u x
section i9e
def i89 (t : ℝ) (a : Qc ℝ ℝ)
    (u : Qc V F) (x : V) : F :=
  ∫ r in (0 : ℝ)..t, a (t - r) • aGC r u x
omit [Nontrivial V]
  [Qd F] in
@[simp]
theorem afFA (a : Qc ℝ ℝ)
    (u : Qc V F) (x : V) :
    i89 0 a u x = 0 := by
  simp [i89]
end i9e
end adWd
end Poincare.acI.Interior.Kernel
end
end
section
set_option autoImplicit true
noncomputable section
open Matrix Real
open scoped MatrixOrder RealInnerProductSpace
namespace Poincare.acI.Interior.Kernel
section adV6
variable {n : Type*} [Fintype n] [DecidableEq n]
private abbrev eFM (A : Matrix n n ℝ) :
    Qa ℝ n →L[ℝ] Qa ℝ n :=
  Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A
def bHo (A : Matrix n n ℝ) (hA : A.PosDef) :
    Qa ℝ n ≃L[ℝ] Qa ℝ n :=
  let S := CFC.sqrt A
  let hS : S.PosDef := hA.isStrictlyPositive.sqrt.posDef
  let L := eFM S
  have hunit : IsUnit S :=
    (Matrix.isUnit_iff_isUnit_det S).mpr
      (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hinj : Function.Injective L := by
    intro x y hxy
    apply WithLp.ofLp_injective
    apply Matrix.mulVec_injective_of_isUnit hunit
    simpa only [L, eFM, Matrix.ofLp_toEuclideanCLM] using
      congrArg WithLp.ofLp hxy
  ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr
      (L.toLinearMap.surjective_of_injective hinj))
@[simp]
theorem r60 (A : Matrix n n ℝ) (hA : A.PosDef)
    (x : Qa ℝ n) :
    bHo A hA x =
      eFM (CFC.sqrt A) x := by
  rfl
theorem nyH (A : Matrix n n ℝ) (hA : A.PosDef)
    (x : Qa ℝ n) :
    bHo A hA (bHo A hA x) =
      eFM A x := by
  simp only [r60]
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
theorem r6J (A : Matrix n n ℝ) (hA : A.PosDef) :
    IsSelfAdjoint
      (bHo A hA : Qa ℝ n →L[ℝ] Qa ℝ n) := by
  have heq :
      (bHo A hA : Qa ℝ n →L[ℝ] Qa ℝ n) =
        eFM (CFC.sqrt A) := by
    apply ContinuousLinearMap.ext
    intro x
    exact r60 A hA x
  rw [heq]
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  rw [show
    (eFM (CFC.sqrt A) :
      EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) =
        Matrix.toEuclideanLin (CFC.sqrt A) from
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (CFC.sqrt A)]
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (CFC.sqrt_nonneg A).isSelfAdjoint.isHermitian
theorem r61 (A : Matrix n n ℝ) (hA : A.PosDef)
    (x : Qa ℝ n) :
    ‖bHo A hA x‖ ^ 2 =
      inner ℝ x (eFM A x) := by
  calc
    ‖bHo A hA x‖ ^ 2 =
        inner ℝ (bHo A hA x) (bHo A hA x) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ x (bHo A hA (bHo A hA x)) :=
      (r6J A hA).isSymmetric x (bHo A hA x)
    _ = inner ℝ x (eFM A x) := by
      rw [nyH]
theorem r6A (A : Matrix n n ℝ) (hA : A.PosDef)
    {nyX : ℝ} (hMax : 0 ≤ nyX)
    (j4 : ∀ x : Qa ℝ n,
      inner ℝ x (eFM A x) ≤ nyX * ‖x‖ ^ 2)
    (x : Qa ℝ n) :
    ‖bHo A hA x‖ ≤ √nyX * ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) (norm_nonneg _)),
    r61, mul_pow, Real.sq_sqrt hMax]
  exact j4 x
theorem adU6 (A : Matrix n n ℝ) (hA : A.PosDef)
    {kAM : ℝ} (hMin : 0 < kAM)
    (jG : ∀ x : Qa ℝ n,
      kAM * ‖x‖ ^ 2 ≤ inner ℝ x (eFM A x))
    (y : Qa ℝ n) :
    ‖(bHo A hA).symm y‖ ≤ (√kAM)⁻¹ * ‖y‖ := by
  have hsq := jG ((bHo A hA).symm y)
  rw [← r61 A hA,
    ContinuousLinearEquiv.apply_symm_apply] at hsq
  rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 hMin)]
  have yT :
      √kAM * ‖(bHo A hA).symm y‖ ≤ ‖y‖ := by
    rw [← sq_le_sq₀
      (mul_nonneg (sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _),
      mul_pow, Real.sq_sqrt hMin.le]
    exact hsq
  simpa [mul_comm] using yT
end adV6
end Poincare.acI.Interior.Kernel
end
end
section
set_option autoImplicit true
noncomputable section
set_option maxSynthPendingDepth 3
open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace Topology
namespace Poincare.acI.Interior.Kernel
variable {V F : Type*}
  [Qb V] [Qs Real V] [FiniteDimensional Real V]
  [Qk V] [Qu V] [Nontrivial V]
  [Qb F] [Qj Real F] [Qd F]
def eFL (t : Real) (x : V) (f : F) :
    V →L[Real] (V →L[Real] F) :=
  ((ContinuousLinearMap.smulRightL Real V F).flip f).comp
    (ghY t x)
omit [Qk V] [Qu V] [Nontrivial V] [Qd F] in
@[simp] theorem adVV (t : Real) (x w v : V) (f : F) :
    eFL t x f w v = aYF t v w x • f := by
  simp [eFL]
omit [Qk V] [Qu V] [Nontrivial V] [Qd F] in
theorem adVW (t : Real) (x : V) (f : F) :
    Qo (fun y : V => (cjQ t y).smulRight f)
      (eFL t x f) x := by
  have h := ((ContinuousLinearMap.smulRightL Real V F).flip f).hasFDerivAt.comp
    x (adVQ t x)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
omit [Qk V] [Qu V] [Nontrivial V] [Qd F] in
theorem adVX {t : Real} (ht : 0 < t) (x : V) (f : F) :
    ‖eFL t x f‖ ≤ bRz t x * ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (eFL t x f)
    (mul_nonneg (g25 ht x) (norm_nonneg f))
  intro w
  apply ContinuousLinearMap.opNorm_le_bound (eFL t x f w)
    (mul_nonneg
      (mul_nonneg (g25 ht x) (norm_nonneg f))
      (norm_nonneg w))
  intro v
  rw [adVV, norm_smul]
  calc
    ‖aYF t v w x‖ * ‖f‖ ≤
        (‖v‖ * ‖w‖ * bRz t x) * ‖f‖ :=
      mul_le_mul_of_nonneg_right (g26 ht v w x) (norm_nonneg f)
    _ = bRz t x * ‖f‖ * ‖w‖ * ‖v‖ := by ring
private def i9c (t : Real) (x y : V) : Real :=
  ((afG t) ^ Module.finrank Real V)⁻¹ * (afG t)⁻¹ *
    (aQ3 V)⁻¹ * Real.exp (1 / 4 : Real) *
      ((1 + ‖(afG t)⁻¹ • (x - y)‖) *
        Real.exp (-(1 / 8 : Real) * ‖(afG t)⁻¹ • (x - y)‖ ^ 2))
private theorem adVY {t : Real} (ht : 0 < t) (x : V) :
    Integrable (i9c (V := V) t x) := by
  let g : V → Real := fun z =>
    (1 + ‖z‖) * Real.exp (-(1 / 8 : Real) * ‖z‖ ^ 2)
  have h0 := cYM (V := V) 0
    (by norm_num : (0 : Real) < (1 / 8 : Real))
  have h1 := cYM (V := V) 1
    (by norm_num : (0 : Real) < (1 / 8 : Real))
  have hg : Integrable g := by
    have heq : g = fun z : V =>
        ‖z‖ ^ 0 * Real.exp (-(1 / 8 : Real) * ‖z‖ ^ 2) +
          ‖z‖ ^ 1 * Real.exp (-(1 / 8 : Real) * ‖z‖ ^ 2) := by
      funext z
      simp only [g, pow_zero, one_mul, pow_one]
      ring
    rw [heq]
    exact h0.add h1
  have hs := (hg.comp_smul (inv_ne_zero (a1q ht).ne')).comp_sub_left x
  exact (hs.const_mul
    (((afG t) ^ Module.finrank Real V)⁻¹ * (afG t)⁻¹ *
      (aQ3 V)⁻¹ * Real.exp (1 / 4 : Real))).congr
        (Filter.Eventually.of_forall fun _ => rfl)
omit [Qk V] [Qu V] [Nontrivial V] [Qd F] in
omit [FiniteDimensional ℝ V] in
private theorem adVZ {t : Real} (ht : 0 < t)
    (x₀ y : V) {x : V} (hx : x ∈ Metric.ball x₀ (afG t)) :
    cXB t (x - y) ≤ i9c (V := V) t x₀ y := by
  let r : Real := (afG t)⁻¹
  let a : V := r • (x₀ - y)
  let b : V := r • (x - x₀)
  let z : V := r • (x - y)
  have hr : 0 < r := inv_pos.mpr (a1q ht)
  have hz : z = a + b := by
    unfold z a b
    rw [← smul_add]
    congr 1
    abel
  have hb : ‖b‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    change (afG t)⁻¹ * ‖x - x₀‖ < 1
    rw [inv_mul_lt_one₀ (a1q ht)]
    simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
  have nyT : ‖z‖ ≤ ‖a‖ + 1 := by
    rw [hz]
    calc
      ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      _ ≤ ‖a‖ + 1 := by gcongr
  have idT : ‖a‖ ≤ ‖z‖ + 1 := by
    have ha : a = z - b := by rw [hz]; abel
    rw [ha]
    calc
      ‖z - b‖ ≤ ‖z‖ + ‖b‖ := norm_sub_le z b
      _ ≤ ‖z‖ + 1 := by gcongr
  have adV0 : ‖a‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 := by
    have hsq : ‖a‖ ^ 2 ≤ (‖z‖ + 1) ^ 2 := by
      exact sq_le_sq₀ (norm_nonneg a) (by positivity) |>.2 idT
    nlinarith [sq_nonneg (‖z‖ - 1)]
  have nyU : -(1 / 4 : Real) * ‖z‖ ^ 2 ≤
      1 / 4 - (1 / 8 : Real) * ‖a‖ ^ 2 := by
    nlinarith
  have hexp : Real.exp (-(1 / 4 : Real) * ‖z‖ ^ 2) ≤
      Real.exp (1 / 4 : Real) * Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2) := by
    calc
      Real.exp (-(1 / 4 : Real) * ‖z‖ ^ 2) ≤
          Real.exp (1 / 4 - (1 / 8 : Real) * ‖a‖ ^ 2) :=
        Real.exp_le_exp.mpr nyU
      _ = Real.exp (1 / 4 : Real) *
          Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hbase : diY z ≤
      (aQ3 V)⁻¹ * Real.exp (1 / 4 : Real) *
        ((1 + ‖a‖) * Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2)) := by
    have al5 : 0 ≤ (aQ3 V)⁻¹ :=
      inv_nonneg.mpr (kAJ (V := V)).le
    have nyV : 0 ≤ Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2) :=
      (Real.exp_pos _).le
    have hleft : 0 ≤ (2 : Real)⁻¹ * (‖a‖ + 1) :=
      mul_nonneg (by positivity) (add_nonneg (norm_nonneg a) zero_le_one)
    let Q : Real := (aQ3 V)⁻¹ * (‖a‖ + 1) *
      (Real.exp (1 / 4 : Real) *
        Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2))
    have hQ : 0 ≤ Q := by
      unfold Q
      positivity
    unfold diY auo
    calc
      (2 : Real)⁻¹ * ‖z‖ *
          ((aQ3 V)⁻¹ * Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2)) ≤
        (2 : Real)⁻¹ * (‖a‖ + 1) *
          ((aQ3 V)⁻¹ * Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left nyT (by positivity))
          (mul_nonneg al5 nyV)
      _ ≤ (2 : Real)⁻¹ * (‖a‖ + 1) *
          ((aQ3 V)⁻¹ *
            (Real.exp (1 / 4 : Real) *
              Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2))) := by
        have eHj : Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2) ≤
            Real.exp (1 / 4 : Real) *
              Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2) := by
          simpa only [one_div] using hexp
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left eHj al5) hleft
      _ = (2 : Real)⁻¹ * Q := by unfold Q; ring
      _ ≤ 1 * Q := mul_le_mul_of_nonneg_right (by norm_num) hQ
      _ = (aQ3 V)⁻¹ * Real.exp (1 / 4 : Real) *
          ((1 + ‖a‖) * Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2)) := by
        unfold Q
        ring
  have cW : 0 ≤
      ((afG t) ^ Module.finrank Real V)⁻¹ * (afG t)⁻¹ :=
    mul_nonneg
      (inv_nonneg.mpr (pow_nonneg (a1q ht).le _))
      (inv_nonneg.mpr (a1q ht).le)
  unfold cXB i9c
  change _ * diY z ≤ _
  change _ ≤ _ * ((1 + ‖a‖) * _)
  simpa only [a, mul_assoc] using mul_le_mul_of_nonneg_left hbase cW
private def ghZ (t : Real) (x y : V) : Real :=
  ((afG t) ^ Module.finrank Real V)⁻¹ * (afG t)⁻¹ *
    (afG t)⁻¹ * (aQ3 V)⁻¹ * Real.exp (1 / 4 : Real) *
      ((1 + ‖(afG t)⁻¹ • (x - y)‖ ^ 2) *
        Real.exp (-(1 / 8 : Real) * ‖(afG t)⁻¹ • (x - y)‖ ^ 2))
private theorem r6X {t : Real} (ht : 0 < t) (x : V) :
    Integrable (ghZ (V := V) t x) := by
  let g : V → Real := fun z =>
    (1 + ‖z‖ ^ 2) * Real.exp (-(1 / 8 : Real) * ‖z‖ ^ 2)
  have h0 := cYM (V := V) 0
    (by norm_num : (0 : Real) < (1 / 8 : Real))
  have h2 := cYM (V := V) 2
    (by norm_num : (0 : Real) < (1 / 8 : Real))
  have hg : Integrable g := by
    have heq : g = fun z : V =>
        ‖z‖ ^ 0 * Real.exp (-(1 / 8 : Real) * ‖z‖ ^ 2) +
          ‖z‖ ^ 2 * Real.exp (-(1 / 8 : Real) * ‖z‖ ^ 2) := by
      funext z
      simp only [g, pow_zero, one_mul]
      ring
    rw [heq]
    exact h0.add h2
  have hs := (hg.comp_smul (inv_ne_zero (a1q ht).ne')).comp_sub_left x
  exact (hs.const_mul
    (((afG t) ^ Module.finrank Real V)⁻¹ * (afG t)⁻¹ *
      (afG t)⁻¹ * (aQ3 V)⁻¹ * Real.exp (1 / 4 : Real))).congr
        (Filter.Eventually.of_forall fun _ => rfl)
omit [Qk V] [Qu V] [Nontrivial V] [Qd F] in
omit [FiniteDimensional ℝ V] in
private theorem r6Y {t : Real} (ht : 0 < t)
    (x₀ y : V) {x : V} (hx : x ∈ Metric.ball x₀ (afG t)) :
    bRz t (x - y) ≤ ghZ (V := V) t x₀ y := by
  let r : Real := (afG t)⁻¹
  let a : V := r • (x₀ - y)
  let b : V := r • (x - x₀)
  let z : V := r • (x - y)
  have hr : 0 < r := inv_pos.mpr (a1q ht)
  have hz : z = a + b := by
    unfold z a b
    rw [← smul_add]
    congr 1
    abel
  have hb : ‖b‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    change (afG t)⁻¹ * ‖x - x₀‖ < 1
    rw [inv_mul_lt_one₀ (a1q ht)]
    simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
  have nyT : ‖z‖ ≤ ‖a‖ + 1 := by
    rw [hz]
    calc
      ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      _ ≤ ‖a‖ + 1 := by gcongr
  have idT : ‖a‖ ≤ ‖z‖ + 1 := by
    have ha : a = z - b := by rw [hz]; abel
    rw [ha]
    calc
      ‖z - b‖ ≤ ‖z‖ + ‖b‖ := norm_sub_le z b
      _ ≤ ‖z‖ + 1 := by gcongr
  have afFz : ‖z‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 := by
    have hsq : ‖z‖ ^ 2 ≤ (‖a‖ + 1) ^ 2 :=
      sq_le_sq₀ (norm_nonneg z) (by positivity) |>.2 nyT
    nlinarith [sq_nonneg (‖a‖ - 1)]
  have adV0 : ‖a‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 := by
    have hsq : ‖a‖ ^ 2 ≤ (‖z‖ + 1) ^ 2 :=
      sq_le_sq₀ (norm_nonneg a) (by positivity) |>.2 idT
    nlinarith [sq_nonneg (‖z‖ - 1)]
  have am5 : (1 / 4 : Real) * ‖z‖ ^ 2 + 1 / 2 ≤ 1 + ‖a‖ ^ 2 := by
    nlinarith
  have nyU : -(1 / 4 : Real) * ‖z‖ ^ 2 ≤
      1 / 4 - (1 / 8 : Real) * ‖a‖ ^ 2 := by
    nlinarith
  have hexp : Real.exp (-(1 / 4 : Real) * ‖z‖ ^ 2) ≤
      Real.exp (1 / 4 : Real) * Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2) := by
    calc
      Real.exp (-(1 / 4 : Real) * ‖z‖ ^ 2) ≤
          Real.exp (1 / 4 - (1 / 8 : Real) * ‖a‖ ^ 2) :=
        Real.exp_le_exp.mpr nyU
      _ = Real.exp (1 / 4 : Real) *
          Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hbase : bsd z ≤
      (aQ3 V)⁻¹ * Real.exp (1 / 4 : Real) *
        ((1 + ‖a‖ ^ 2) * Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2)) := by
    have al5 : 0 ≤ (aQ3 V)⁻¹ :=
      inv_nonneg.mpr (kAJ (V := V)).le
    have nyV : 0 ≤ Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2) :=
      (Real.exp_pos _).le
    have adV1 : 0 ≤ 1 + ‖a‖ ^ 2 := by positivity
    unfold bsd auo
    calc
      ((4 : Real)⁻¹ * ‖z‖ ^ 2 + (2 : Real)⁻¹) *
          ((aQ3 V)⁻¹ * Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2)) ≤
        (1 + ‖a‖ ^ 2) *
          ((aQ3 V)⁻¹ * Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2)) := by
        exact mul_le_mul_of_nonneg_right
          (by simpa only [one_div] using am5)
          (mul_nonneg al5 nyV)
      _ ≤ (1 + ‖a‖ ^ 2) *
          ((aQ3 V)⁻¹ *
            (Real.exp (1 / 4 : Real) *
              Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2))) := by
        have eHj : Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2) ≤
            Real.exp (1 / 4 : Real) *
              Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2) := by
          simpa only [one_div] using hexp
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left eHj al5) adV1
      _ = (aQ3 V)⁻¹ * Real.exp (1 / 4 : Real) *
          ((1 + ‖a‖ ^ 2) * Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2)) := by
        ring
  have cW : 0 ≤
      ((afG t) ^ Module.finrank Real V)⁻¹ * (afG t)⁻¹ *
        (afG t)⁻¹ := by
    exact mul_nonneg
      (mul_nonneg
        (inv_nonneg.mpr (pow_nonneg (a1q ht).le _))
        (inv_nonneg.mpr (a1q ht).le))
      (inv_nonneg.mpr (a1q ht).le)
  unfold bRz ghZ
  change _ * bsd z ≤ _
  change _ ≤ _ * ((1 + ‖a‖ ^ 2) * _)
  simpa only [a, mul_assoc] using mul_le_mul_of_nonneg_left hbase cW
def fAD (t : Real) (u : Qc V F) (x : V) :
    V →L[Real] F :=
  ∫ y : V, (cjQ t (x - y)).smulRight (u y)
omit [Qd F] in
theorem adVc {t : Real} (ht : 0 < t)
    (u : Qc V F) (x : V) :
    Qo (fun z : V => eln t u z) (fAD t u x) x := by
  let G : V → V → F := fun z y => eFK t (z - y) • u y
  let DG : V → V → V →L[Real] F := fun z y =>
    (cjQ t (z - y)).smulRight (u y)
  let bound : V → Real := fun y => ‖u‖ * i9c (V := V) t x y
  have hs : Metric.ball x (afG t) ∈ 𝓝 x :=
    Metric.ball_mem_nhds x (a1q ht)
  have en3 : ∀ᶠ z in 𝓝 x,
      AEStronglyMeasurable (G z) (volume : Measure V) := by
    apply Filter.Eventually.of_forall
    intro z
    apply Continuous.aestronglyMeasurable
    unfold G eFK auo aQ3 afG
    fun_prop
  have bOM : Integrable (G x) := by
    refine (((adVC (V := V) ht).norm.comp_sub_left x).mul_const ‖u‖).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold G eFK auo aQ3 afG
      fun_prop
    filter_upwards with y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm y)
      (norm_nonneg (eFK t (x - y)))
  have i9d : AEStronglyMeasurable (DG x) (volume : Measure V) := by
    apply Continuous.aestronglyMeasurable
    unfold DG cjQ cXA auo aQ3 afG
    fun_prop
  have hbound : ∀ᵐ y ∂(volume : Measure V), ∀ z ∈ Metric.ball x (afG t),
      ‖DG z y‖ ≤ bound y := by
    apply Filter.Eventually.of_forall
    intro y z hz
    calc
      ‖DG z y‖ ≤ ‖cjQ t (z - y)‖ * ‖u y‖ := by
        unfold DG
        rw [ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ cXB t (z - y) * ‖u‖ := by
        exact mul_le_mul (nyS ht (z - y))
          (u.norm_coe_le_norm y) (norm_nonneg _) (kAK ht _)
      _ ≤ ‖u‖ * i9c (V := V) t x y := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (adVZ ht x y hz) (norm_nonneg u)
      _ = bound y := rfl
  have fEw : Integrable bound :=
    (adVY (V := V) ht x).const_mul ‖u‖
  have hdiff : ∀ᵐ y ∂(volume : Measure V), ∀ z ∈ Metric.ball x (afG t),
      Qo (G · y) (DG z y) z := by
    apply Filter.Eventually.of_forall
    intro y z hz
    have hsub : Qo (fun q : V => q - y)
        (ContinuousLinearMap.id Real V) z :=
      (hasFDerivAt_id z).sub_const y
    unfold G DG
    simpa using ((adVP (z - y)).comp z hsub).smul_const (u y)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := G) (F' := DG) (bound := bound) hs en3 bOM i9d
      hbound fEw hdiff
  have hfun : (fun z : V => ∫ y : V, G z y) = fun z : V => eln t u z := by
    funext z
    unfold G eln e7g
    rw [← MeasureTheory.convolution_lsmul_swap]
    rfl
  rw [hfun] at h
  simpa only [DG, fAD] using h
def kAH (t : Real) (u : Qc V F) (x : V) :
    V →L[Real] (V →L[Real] F) :=
  ∫ y : V, eFL t (x - y) (u y)
omit [Qd F] in
theorem r6D {t : Real} (ht : 0 < t)
    (u : Qc V F) (x : V) :
    Qo (fAD t u) (kAH t u x) x := by
  let G : V → V → V →L[Real] F := fun z y =>
    (cjQ t (z - y)).smulRight (u y)
  let DG : V → V → V →L[Real] (V →L[Real] F) := fun z y =>
    eFL t (z - y) (u y)
  let bound : V → Real := fun y => ‖u‖ * ghZ (V := V) t x y
  let : SecondCountableTopologyEither V (V →L[Real] (V →L[Real] F)) :=
    secondCountableTopologyEither_of_left V _
  have hs : Metric.ball x (afG t) ∈ 𝓝 x :=
    Metric.ball_mem_nhds x (a1q ht)
  have en3 : ∀ᶠ z in 𝓝 x,
      AEStronglyMeasurable (G z) (volume : Measure V) := by
    apply Filter.Eventually.of_forall
    intro z
    apply Continuous.aestronglyMeasurable
    unfold G cjQ cXA auo aQ3 afG
    fun_prop
  have bOM : Integrable (G x) := by
    refine (((kAL (V := V) ht).comp_sub_left x).const_mul ‖u‖).mono'
      ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold G cjQ cXA auo aQ3 afG
      fun_prop
    filter_upwards with y
    calc
      ‖G x y‖ = ‖cjQ t (x - y)‖ * ‖u y‖ := by
        unfold G
        rw [ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ cXB t (x - y) * ‖u‖ :=
        mul_le_mul (nyS ht (x - y))
          (u.norm_coe_le_norm y) (norm_nonneg _) (kAK ht _)
      _ = ‖u‖ * cXB t (x - y) := by ring
  have i9d : AEStronglyMeasurable (DG x) (volume : Measure V) := by
    apply Continuous.aestronglyMeasurable
    unfold DG eFL ghY fAE
      auo aQ3 afG
    fun_prop
  have hbound : ∀ᵐ y ∂(volume : Measure V), ∀ z ∈ Metric.ball x (afG t),
      ‖DG z y‖ ≤ bound y := by
    apply Filter.Eventually.of_forall
    intro y z hz
    calc
      ‖DG z y‖ ≤ bRz t (z - y) * ‖u y‖ := by
        unfold DG
        exact adVX ht (z - y) (u y)
      _ ≤ bRz t (z - y) * ‖u‖ := by
        exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm y)
          (g25 ht _)
      _ ≤ ‖u‖ * ghZ (V := V) t x y := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (r6Y ht x y hz) (norm_nonneg u)
      _ = bound y := rfl
  have fEw : Integrable bound :=
    (r6X (V := V) ht x).const_mul ‖u‖
  have hdiff : ∀ᵐ y ∂(volume : Measure V), ∀ z ∈ Metric.ball x (afG t),
      Qo (G · y) (DG z y) z := by
    apply Filter.Eventually.of_forall
    intro y z hz
    have hsub : Qo (fun q : V => q - y)
        (ContinuousLinearMap.id Real V) z :=
      (hasFDerivAt_id z).sub_const y
    change Qo (fun q : V => (cjQ t (q - y)).smulRight (u y))
      (eFL t (z - y) (u y)) z
    have hcomp := (adVW t (z - y) (u y)).comp z hsub
    exact (hcomp.congr_fderiv (by ext; simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := G) (F' := DG) (bound := bound) hs en3 bOM i9d
      hbound fEw hdiff
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
omit [Qd F] in
theorem kPx {t : Real} (ht : 0 < t)
    (u : Qc V F) (x v : V) :
    fAD t u x v = b4R t v u x := by
  have hInt : Integrable
      (fun y : V => (cjQ t (x - y)).smulRight (u y)) := by
    refine (((kAL (V := V) ht).comp_sub_left x).const_mul ‖u‖).mono'
      ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold cjQ cXA auo aQ3 afG
      fun_prop
    filter_upwards with y
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc
      ‖cjQ t (x - y)‖ * ‖u y‖ ≤
          cXB t (x - y) * ‖u‖ :=
        mul_le_mul (nyS ht (x - y))
          (u.norm_coe_le_norm y) (norm_nonneg _) (kAK ht _)
      _ = ‖u‖ * cXB t (x - y) := by ring
  unfold fAD b4R e7g
  rw [ContinuousLinearMap.integral_apply hInt v]
  simp only [ContinuousLinearMap.smulRight_apply, r6P]
  change (∫ y : V, cqp t v (x - y) • u y) =
    ∫ y : V, cqp t v y • u (x - y)
  rw [← MeasureTheory.convolution_lsmul_swap]
  rfl
def hj8 (t : Real) (v : V)
    (u : Qc V F) (x : V) : V →L[Real] F :=
  ∫ y : V, (dv9 t v (x - y)).smulRight (u y)
omit [Qd F] in
@[simp] theorem n0N {t : Real} (ht : 0 < t) (v : V)
    (u : Qc V F) (x w : V) :
    hj8 t v u x w = bK9 t v w u x := by
  have hInt : Integrable
      (fun y : V => (dv9 t v (x - y)).smulRight (u y)) := by
    refine ((((nyO (V := V) ht).comp_sub_left x).const_mul ‖v‖).const_mul
      ‖u‖).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold dv9 e7f auo aQ3 afG
      fun_prop
    filter_upwards with y
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc
      ‖dv9 t v (x - y)‖ * ‖u y‖ ≤
          (‖v‖ * bRz t (x - y)) * ‖u‖ :=
        mul_le_mul (r6Q ht v (x - y))
          (u.norm_coe_le_norm y) (norm_nonneg _)
          (mul_nonneg (norm_nonneg v) (g25 ht _))
      _ = ‖u‖ * (‖v‖ * bRz t (x - y)) := by ring
  unfold hj8 bK9
  rw [ContinuousLinearMap.integral_apply hInt w]
  simp only [ContinuousLinearMap.smulRight_apply, nyP]
  change (∫ y : V, aYF t v w (x - y) • u y) =
    ∫ y : V, aYF t v w y • u (x - y)
  rw [← MeasureTheory.convolution_lsmul_swap]
  rfl
omit [Qd F] in
theorem n0P {t : Real} (ht : 0 < t) (v : V)
    (u : Qc V F) (x : V) :
    Qo (b4R t v u) (hj8 t v u x) x := by
  let G : V → V → F := fun z y => cqp t v (z - y) • u y
  let DG : V → V → V →L[Real] F := fun z y =>
    (dv9 t v (z - y)).smulRight (u y)
  let bound : V → Real := fun y =>
    ‖v‖ * ‖u‖ * ghZ (V := V) t x y
  have hs : Metric.ball x (afG t) ∈ 𝓝 x :=
    Metric.ball_mem_nhds x (a1q ht)
  have en3 : ∀ᶠ z in 𝓝 x,
      AEStronglyMeasurable (G z) (volume : Measure V) := by
    apply Filter.Eventually.of_forall
    intro z
    apply Continuous.aestronglyMeasurable
    unfold G cqp b8w auo aQ3 afG
    fun_prop
  have bOM : Integrable (G x) := by
    refine (((i9a (V := V) ht v).norm.comp_sub_left x).mul_const ‖u‖).mono'
      ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold G cqp b8w auo aQ3 afG
      fun_prop
    filter_upwards with y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm y)
      (norm_nonneg (cqp t v (x - y)))
  have i9d : AEStronglyMeasurable (DG x) (volume : Measure V) := by
    apply Continuous.aestronglyMeasurable
    unfold DG dv9 e7f auo aQ3 afG
    fun_prop
  have hbound : ∀ᵐ y ∂(volume : Measure V), ∀ z ∈ Metric.ball x (afG t),
      ‖DG z y‖ ≤ bound y := by
    apply Filter.Eventually.of_forall
    intro y z hz
    calc
      ‖DG z y‖ = ‖dv9 t v (z - y)‖ * ‖u y‖ := by
        unfold DG
        rw [ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ (‖v‖ * bRz t (z - y)) * ‖u‖ :=
        mul_le_mul (r6Q ht v (z - y))
          (u.norm_coe_le_norm y) (norm_nonneg _)
          (mul_nonneg (norm_nonneg v) (g25 ht _))
      _ = ‖v‖ * ‖u‖ * bRz t (z - y) := by ring
      _ ≤ ‖v‖ * ‖u‖ * ghZ (V := V) t x y :=
        mul_le_mul_of_nonneg_left (r6Y ht x y hz)
          (mul_nonneg (norm_nonneg v) (norm_nonneg u))
      _ = bound y := rfl
  have fEw : Integrable bound :=
    (r6X (V := V) ht x).const_mul (‖v‖ * ‖u‖)
  have hdiff : ∀ᵐ y ∂(volume : Measure V), ∀ z ∈ Metric.ball x (afG t),
      Qo (G · y) (DG z y) z := by
    apply Filter.Eventually.of_forall
    intro y z hz
    have hsub : Qo (fun q : V => q - y)
        (ContinuousLinearMap.id Real V) z :=
      (hasFDerivAt_id z).sub_const y
    unfold G DG
    simpa using ((nyQ v (z - y)).comp z hsub).smul_const (u y)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := G) (F' := DG) (bound := bound) hs en3 bOM i9d
      hbound fEw hdiff
  have hfun : (fun z : V => ∫ y : V, G z y) = b4R t v u := by
    funext z
    unfold G b4R e7g
    rw [← MeasureTheory.convolution_lsmul_swap]
    rfl
  rw [hfun] at h
  simpa only [DG, hj8] using h
omit [Qd F] in
theorem n0W {t : Real} (ht : 0 < t)
    (u : Qc V F) (x w v : V) :
    kAH t u x w v = bK9 t v w u x := by
  let L : (V →L[Real] F) →L[Real] F :=
    (ContinuousLinearMap.apply Real F) v
  have heval := L.hasFDerivAt.comp x (r6D ht u x)
  have hfun : (fun z : V => L (fAD t u z)) = b4R t v u := by
    funext z
    exact kPx ht u z v
  have doK : Qo (b4R t v u)
      (L.comp (kAH t u x)) x := by
    rw [← hfun]
    exact heval.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have z8 := n0P ht v u x
  have hmaps := doK.unique z8
  have bdo := congrArg (fun A : V →L[Real] F => A w) hmaps
  simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    n0N ht] using bdo
end Poincare.acI.Interior.Kernel
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace
namespace Poincare.acI.Interior.Kernel
section adV2
def dyf (t : ℝ) : ℝ :=
  t ^ (-(1 : ℝ) / 2)
theorem n0R {t : ℝ} (ht : 0 < t) :
    dyf t = (afG t)⁻¹ := by
  unfold dyf afG
  rw [Real.sqrt_eq_rpow]
  convert Real.rpow_neg ht.le (1 / 2 : ℝ) using 1
  ring_nf
theorem adV3 {t : ℝ} :
    Qw (fun s : ℝ => dyf (t - s)) volume 0 t := by
  have hpow : Qw (fun u : ℝ => u ^ (-(1 : ℝ) / 2)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have href := hpow.symm.comp_sub_left t
  simpa only [dyf, sub_self, sub_zero] using href
theorem n0T {t : ℝ} :
    Qw (fun s : ℝ => crv (t - s)) volume 0 t := by
  have hpow : Qw (fun u : ℝ => u ^ (-(3 : ℝ) / 4)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have href := hpow.symm.comp_sub_left t
  simpa only [crv, sub_self, sub_zero] using href
theorem s2W {t : ℝ} :
    ∫ s : ℝ in 0..t, crv (t - s) =
      4 * t ^ (1 / 4 : ℝ) := by
  unfold crv
  rw [intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => u ^ (-(3 : ℝ) / 4)) t]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by norm_num))]
  have hexp : -(3 : ℝ) / 4 + 1 = 1 / 4 := by ring
  rw [hexp, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)]
  ring
end adV2
section i9e
variable {V F : Type*}
  [Qb V] [Qs ℝ V] [FiniteDimensional ℝ V]
  [Qk V] [Qu V]
  [Nontrivial V]
  [Qb F] [Qj ℝ F] [Qd F]
def nyW (v w : V) (K : ℝ≥0) : ℝ :=
  ‖v‖ * ‖w‖ * (K : ℝ) * dNv V
def r6Z (v w : V) (K : ℝ≥0) (t s : ℝ) : ℝ :=
  nyW v w K * crv (t - s)
omit [Nontrivial V] in
theorem adV4 {t : ℝ} (v w : V) (K : ℝ≥0) :
    Qw (r6Z v w K t) volume 0 t := by
  exact (n0T).const_mul (nyW v w K)
def eJw (t : ℝ) (v w : V) (f : ℝ → V → F) (x : V) : F :=
  ∫ s : ℝ in 0..t, bK9 (t - s) v w (f s) x
omit [Nontrivial V] [Qd F] in
theorem adVd (t : ℝ) (v w : V) (f : ℝ → V → F) (x : V) :
    eJw t v w f x = eJw t w v f x := by
  unfold eJw
  apply intervalIntegral.integral_congr
  intro s _
  exact adV5 (t - s) v w (f s) x
theorem n0U {t : ℝ} (ht : 0 < t) {K : ℝ≥0}
    (f : ℝ → V → F)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HolderWith K (1 / 2 : ℝ≥0) (f s))
    (v w x : V)
    (hmeas : AEStronglyMeasurable
      (fun s : ℝ => bK9 (t - s) v w (f s) x)
      (volume.restrict (Set.uIoc (0 : ℝ) t))) :
    Qw
      (fun s : ℝ => bK9 (t - s) v w (f s) x) volume 0 t := by
  apply (adV4 v w K).mono_fun' hmeas
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
    simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (s := Set.uIoc (0 : ℝ) t) hne] with s hs hst
  rw [Set.uIoc_of_le ht.le] at hs
  have gAQ : s < t := lt_of_le_of_ne hs.2 hst
  rw [kPs (sub_pos.mpr gAQ) (hf s ⟨hs.1.le, hs.2⟩) v w x]
  refine (kPt (sub_pos.mpr gAQ)
    (hf s ⟨hs.1.le, hs.2⟩) v w x).trans_eq ?_
  unfold r6Z nyW
  ring
end i9e
end Poincare.acI.Interior.Kernel
end
end
section
set_option maxSynthPendingDepth 3
open Filter Set
open scoped ContDiff Topology
namespace Poincare.acI.Interior
variable {E F : Type*} [Qb E] [Qj ℝ E]
  [Qb F] [Qj ℝ F]
theorem iIu [FiniteDimensional ℝ E]
    {K U : Set E} (hK : Qt K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, Qh ℝ ∞ χ ∧ Qf χ ∧ tsupport χ ⊆ U ∧
      ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨W, hWo, hKW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨V, hVo, hKV, hVU⟩ := hK.exists_isOpen_closure_subset
    ((hU.inter hWo).mem_nhdsSet.mpr (subset_inter hKU hKW))
  have hVc : Qt (closure V) := hWc.of_isClosed_subset isClosed_closure
    (fun x hx => subset_closure (hVU hx).2)
  obtain ⟨O, hOo, hKO, hOV⟩ := hK.exists_isOpen_closure_subset
    (hVo.mem_nhdsSet.mpr hKV)
  obtain ⟨u, nyE, hu, adU7⟩ := hVo.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨v, r6B, hv, lgP⟩ :=
    isClosed_closure.isOpen_compl.exists_contDiff_support_eq (n := ⊤) (s := (closure O)ᶜ)
  have hu0 (x : E) : 0 ≤ u x := (adU7 (mem_range_self x)).1
  have hv0 (x : E) : 0 ≤ v x := (lgP (mem_range_self x)).1
  have hpos (x : E) : 0 < u x + v x := by
    by_cases hx : x ∈ V
    · have hx' : u x ≠ 0 := by rwa [← Function.mem_support, nyE]
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hu0 x) hx'.symm) (hv0 x)
    · have hx' : v x ≠ 0 := by
        rw [← Function.mem_support, r6B]
        exact fun h => hx (hOV h)
      exact add_pos_of_nonneg_of_pos (hu0 x) (lt_of_le_of_ne (hv0 x) hx'.symm)
  let χ : E → ℝ := fun x => u x / (u x + v x)
  have hsupp : tsupport χ ⊆ closure V := by
    apply closure_mono
    intro x hx
    by_contra hxV
    have huX : u x = 0 := by
      have : x ∉ Function.support u := by rwa [nyE]
      exact Function.notMem_support.mp this
    exact hx (by simp [χ, huX])
  refine ⟨χ, hu.div (hu.add hv) (fun x => (hpos x).ne'),
    hVc.of_isClosed_subset isClosed_closure hsupp,
    hsupp.trans (fun x hx => (hVU hx).1), ?_⟩
  intro x hx
  filter_upwards [hOo.mem_nhds (hKO hx)] with y hy
  have hvY : v y = 0 := by
    apply Function.notMem_support.mp
    rw [r6B]
    exact not_not.mpr (subset_closure hy)
  have huY : u y ≠ 0 := by
    rw [← Function.mem_support, nyE]
    exact hOV (subset_closure hy)
  simp [χ, hvY, huY]
theorem cYK [FiniteDimensional ℝ E]
    {K U : Set E} (hK : Qt K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : E → F} (hf : Qe ℝ ∞ f U) :
    ∃ g : E → F, Qh ℝ ∞ g ∧ Qf g ∧
      ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨χ, hχ, hχc, hχU, hχK⟩ := iIu hK hU hKU
  exact ⟨fun x => χ x • f x, msP hU hf hχ hχU,
    r6m hχc f, fun x hx => r6n (hχK x hx) f⟩
theorem r6C
    {f g : E × ℝ → F} {p : E × ℝ} (h : f =ᶠ[𝓝 p] g) :
    ajI f =ᶠ[𝓝 p] ajI g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with q hq
  exact congrArg (fun L : E × ℝ →L[ℝ] F => L.comp (ContinuousLinearMap.inl ℝ E ℝ)) hq
theorem adVa {f g : E × ℝ → F} {p : E × ℝ}
    (h : f =ᶠ[𝓝 p] g) : ajI f p = ajI g p :=
  (r6C h).eq_of_nhds
theorem tjm
    {f g : E × ℝ → F} {p : E × ℝ} (h : f =ᶠ[𝓝 p] g) :
    ajI (ajI f) p = ajI (ajI g) p :=
  adVa (r6C h)
end Poincare.acI.Interior
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped InnerProductSpace Topology NNReal BigOperators Classical
namespace Poincare.acI
variable {B : Type*} [Qg B] [CompactSpace B] [T2Space B]
  {V : B → Type*} [∀ x, Qb (V x)] [∀ x, Qs ℝ (V x)]
  [∀ x, FiniteDimensional ℝ (V x)]
theorem p3s
    {K : ∀ x, Set (V x)} (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x))
    (O : B → Set B) (hO : ∀ p, IsOpen (O p)) (hpO : ∀ p, p ∈ O p)
    (e : ∀ p x, x ∈ O p → V p ≃ₗᵢ[ℝ] V x)
    (heK : ∀ p x hx, e p x hx '' K p = K x)
    {U L : ∀ x, ℝ → V x} {ψ : ∀ x, ℝ → V x → V x} {a b : ℝ}
    (hU : ∀ p, Qi (fun z : B × ℝ =>
      if hx : z.1 ∈ O p then (e p z.1 hx).symm (U z.1 z.2) else 0)
      (O p ×ˢ Icc a b))
    (aoC : ∀ x t, t ∈ Ioc a b →
      Qv (U x) (L x t + ψ x t (U x t)) (Icc a b) t)
    (hlip : ∀ R : ℝ, ∃ D : ℝ≥0, ∀ x t, t ∈ Ioc a b →
      Ji D (ψ x t) (Metric.closedBall 0 R))
    (as2 : ∀ x t, t ∈ Ioc a b → ∀ q ∈ bV7 (K x),
      ⟪q.2, ψ x t q.1⟫_ℝ ≤ 0)
    (kS : ∀ x t, t ∈ Ioc a b → ∀ q ∈ bV7 (K x),
      0 < Metric.infDist (U x t) (K x) →
      ⟪q.2, U x t - q.1⟫_ℝ = Metric.infDist (U x t) (K x) →
      (∀ y, Metric.infDist (U y t) (K y) ≤ Metric.infDist (U x t) (K x)) →
      ⟪q.2, L x t⟫_ℝ ≤ 0)
    (oC : ∀ x, U x a ∈ K x) :
    ∀ x t, t ∈ Icc a b → U x t ∈ K x := by
  classical
  let UP (p : B) (z : B × ℝ) : V p :=
    if hx : z.1 ∈ O p then (e p z.1 hx).symm (U z.1 z.2) else 0
  have hUP (p x : B) (hx : x ∈ O p) (t : ℝ) :
      UP p (x, t) = (e p x hx).symm (U x t) := dif_pos hx
  choose C d77 aBf a1D using fun p =>
    local_compact_nhds ((hO p).mem_nhds (hpO p))
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover C (fun p _ => d77 p)
  have hcover (x : B) : ∃ p : s, x ∈ C p.1 := by
    obtain ⟨p, hp, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨⟨p, hp⟩, hx⟩
  have hbound (p : s) : ∃ N : ℝ, ∀ z ∈ C p.1 ×ˢ Icc a b, ‖UP p.1 z‖ ≤ N :=
    ((a1D p.1).prod isCompact_Icc).exists_bound_of_continuousOn
      ((hU p.1).mono (fun _ hz => ⟨aBf p.1 hz.1, hz.2⟩))
  choose Np hNp using hbound
  let N : ℝ := ∑ p : s, |Np p|
  have hN (x : B) (t : ℝ) (ht : t ∈ Icc a b) : ‖U x t‖ ≤ N := by
    obtain ⟨p, hx⟩ := hcover x
    have hn := hNp p (x, t) ⟨hx, ht⟩
    rw [hUP p.1 x (aBf p.1 hx) t, (e p.1 x (aBf p.1 hx)).symm.norm_map] at hn
    exact hn.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun q : s => |Np q|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ p)))
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice hne
  let A : ℝ := ∑ p : s, ‖w p.1‖
  have axB (x : B) : ∃ z ∈ K x, ‖z‖ ≤ A := by
    obtain ⟨p, hx⟩ := hcover x
    refine ⟨e p.1 x (aBf p.1 hx) (w p.1), ?_, ?_⟩
    · rw [← heK p.1 x (aBf p.1 hx)]
      exact mem_image_of_mem _ (hw p.1)
    · rw [(e p.1 x (aBf p.1 hx)).norm_map]
      exact Finset.single_le_sum (f := fun q : s => ‖w q.1‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ p)
  choose z hz bXe using axB
  let R : ℝ := 2 * N + A
  let P (p : s) := C p.1 × elm (K p.1) R
  let (p : s) : CompactSpace (C p.1) := isCompact_iff_compactSpace.mp (a1D p.1)
  let (p : s) : CompactSpace (elm (K p.1) R) :=
    isCompact_iff_compactSpace.mp (adTI _ R (hclosed p.1))
  let S := Σ p : s, P p
  let base (q : S) : B := q.2.1.1
  let iso (q : S) : V q.1.1 ≃ₗᵢ[ℝ] V (base q) :=
    e q.1.1 (base q) (aBf q.1.1 q.2.1.2)
  let pair (q : S) : V (base q) × V (base q) :=
    (iso q q.2.2.1.1, iso q q.2.2.1.2)
  have hpair (q : S) : pair q ∈ bV7 (K (base q)) := by
    rw [← heK q.1.1 (base q) (aBf q.1.1 q.2.1.2)]
    exact iB7 (iso q) q.2.2.2.1
  let f (q : S) (t : ℝ) : ℝ := ⟪(pair q).2, U (base q) t - (pair q).1⟫_ℝ
  let f' (q : S) (t : ℝ) : ℝ :=
    ⟪(pair q).2, L (base q) t + ψ (base q) t (U (base q) t)⟫_ℝ
  have adTJ (q : S) (t : ℝ) : f q t =
      ⟪q.2.2.1.2, UP q.1.1 (base q, t) - q.2.2.1.1⟫_ℝ := by
    rw [hUP q.1.1 (base q) (aBf q.1.1 q.2.1.2)]
    exact jZM (iso q) _ _ _
  have hf_cont : Qm (fun q : S × Icc a b => f q.1 q.2) := by
    have hp : Qm (fun q : Σ p : s, P p × Icc a b => f ⟨q.1, q.2.1⟩ q.2.2) := by
      apply continuous_sigma
      intro p
      have hc : Qm (fun q : P p × Icc a b => UP p.1 (q.1.1.1, q.2)) :=
        (hU p.1).comp_continuous
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_subtype_val.comp continuous_snd))
          (fun q => ⟨aBf p.1 q.1.1.2, q.2.2⟩)
      have hn : Qm (fun q : P p × Icc a b => q.1.2.1.2) :=
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).snd
      have hv : Qm (fun q : P p × Icc a b => q.1.2.1.1) :=
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).fst
      convert hn.inner (hc.sub hv) using 1
      ext q
      exact adTJ ⟨p, q.1⟩ q.2
    exact hp.comp Homeomorph.sigmaProdDistrib.continuous
  have hf : Qi (Function.uncurry f) (univ ×ˢ Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf_cont.comp
      ((continuous_subtype_val.fst).prodMk
        (continuous_subtype_val.snd.subtype_mk (fun q => q.2.2)))
  have hderiv (q : S) (t : ℝ) (ht : t ∈ Ioc a b) :
      Qv (f q) (f' q t) (Icc a b) t := by
    simpa [f, f'] using (hasDerivWithinAt_const t (Icc a b) (pair q).2).inner ℝ
      ((aoC (base q) t ht).sub_const (pair q).1)
  have d64 (x : B) (r : V x × V x) (hr : r ∈ elm (K x) R) :
      ∃ q : S, ∀ t, f q t = ⟪r.2, U x t - r.1⟫_ℝ := by
    obtain ⟨p, hx⟩ := hcover x
    let ex := e p.1 x (aBf p.1 hx)
    have hmap : ex.symm '' K x = K p.1 := by
      rw [← heK p.1 x (aBf p.1 hx)]
      exact Set.ext fun v => by simp [ex]
    have hr' : (ex.symm r.1, ex.symm r.2) ∈ elm (K p.1) R := by
      rw [← hmap]
      exact (adTK ex.symm).mpr hr
    refine ⟨⟨p, ⟨x, hx⟩, ⟨(ex.symm r.1, ex.symm r.2), hr'⟩⟩, ?_⟩
    intro t
    simp only [f, pair, iso, base, ex, LinearIsometryEquiv.apply_symm_apply]
  have aaD (q : S) (t : ℝ) (ht : t ∈ Icc a b) (hpos : 0 < f q t)
      (hmax : ∀ p, f p t ≤ f q t) :
      f q t = Metric.infDist (U (base q) t) (K (base q)) ∧
        ∀ y, Metric.infDist (U y t) (K y) ≤
          Metric.infDist (U (base q) t) (K (base q)) := by
    have hle := r59 (hne (base q)) (hclosed (base q))
      (hconv (base q)) (hpair q) (U (base q) t)
    have hdist (y : B) : Metric.infDist (U y t) (K y) ≤ f q t := by
      by_cases hy : U y t ∈ K y
      · simpa only [Metric.infDist_zero_of_mem hy] using hpos.le
      · obtain ⟨r, hr, heq⟩ := r6a (hne y) (hclosed y)
          (hconv y) (hz y) (hN y t ht) hy
        have hr' : r ∈ elm (K y) R :=
          ⟨hr.1, hr.2.trans (add_le_add (le_refl (2 * N)) (bXe y))⟩
        obtain ⟨p, hp⟩ := d64 y r hr'
        rw [← heq, ← hp t]
        exact hmax p
    exact ⟨le_antisymm hle (hdist (base q)), fun y => (hdist y).trans hle⟩
  obtain ⟨D, hD⟩ := hlip (max N R)
  have hmax (q : S) (t : ℝ) (ht : t ∈ Ioc a b) (hpos : 0 < f q t)
      (hmax : ∀ p, f p t ≤ f q t) : f' q t ≤ D * f q t := by
    have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    obtain ⟨ha, hs⟩ := aaD q t ht' hpos hmax
    have hd := kS (base q) t ht (pair q) (hpair q) (ha ▸ hpos) ha hs
    have hr := adTL (hne (base q)) (hclosed (base q))
      (hconv (base q)) (hpair q) ha (hD (base q) t ht)
      (show U (base q) t ∈ Metric.closedBall 0 (max N R) by
        simpa only [Metric.mem_closedBall, dist_zero_right] using
          (hN (base q) t ht').trans (le_max_left _ _))
      (show dv7 (K (base q)) (hne (base q)) (hclosed (base q)) (hconv (base q))
          (U (base q) t) ∈ Metric.closedBall 0 (max N R) by
        have hp := r6b (hne (base q)) (hclosed (base q)) (hconv (base q))
          (hz (base q)) (hN (base q) t ht')
        have hp' : _ ≤ R := hp.trans (add_le_add (le_refl (2 * N)) (bXe (base q)))
        simpa only [Metric.mem_closedBall, dist_zero_right] using
          hp'.trans (le_max_right _ _))
      (as2 (base q) t ht)
    dsimp only [f']
    rw [inner_add_right, ha]
    linarith
  have atw := dyL hf hderiv hmax
    (fun q => (hpair q).2.2 (U (base q) a) (oC (base q)))
  intro x t ht
  by_contra hnot
  obtain ⟨r, hr, heq⟩ := r6a (hne x) (hclosed x) (hconv x)
    (hz x) (hN x t ht) hnot
  have hr' : r ∈ elm (K x) R :=
    ⟨hr.1, hr.2.trans (add_le_add (le_refl (2 * N)) (bXe x))⟩
  obtain ⟨q, hq⟩ := d64 x r hr'
  have h := atw q t ht
  rw [hq t, heq] at h
  exact (not_lt_of_ge h) (((hclosed x).notMem_iff_infDist_pos (hne x)).mp hnot)
end Poincare.acI
end
section
noncomputable section
open scoped BigOperators
namespace PoincareMT.anS
variable {n : ℕ}
abbrev aSg :=
  Matrix (Fin n) (Fin n) ℝ ×
    (Fin n → Matrix (Fin n) (Fin n) ℝ) ×
    (Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
def bXq (p : aSg (n := n)) : boS (n := n) :=
  { value := p.1
    first := p.2.1
    second := p.2.2 }
def d9R (background : boS (n := n))
    (p : aSg (n := n)) (i j : Fin n) : ℝ :=
  bXp background (bXq p) i j
end PoincareMT.anS
end
end
section
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
universe u v w
namespace PoincareMT.bg2
section Pullback
variable {X : Type u} {Y : Type v} {E : Type w}
  [Qk X] [Qk Y]
  [Qb E] [Qj ℝ E]
  {ν : Measure X} (b : X → Y) (hb : AEMeasurable b ν)
def eFX (f : Lp E 2 (ν.map b)) : Lp E 2 ν :=
  ((Lp.memLp f).comp_of_map hb).toLp (f ∘ b)
theorem g3n (f : Lp E 2 (ν.map b)) :
    eFX b hb f =ᵐ[ν] f ∘ b :=
  MemLp.coeFn_toLp _
def h5I : Lp E 2 (ν.map b) →ₗᵢ[ℝ] Lp E 2 ν where
  toFun := eFX b hb
  map_add' f g := by
    apply Lp.ext
    filter_upwards [g3n b hb (f + g),
      g3n b hb f, g3n b hb g,
      Lp.coeFn_add (eFX b hb f) (eFX b hb g),
      ae_of_ae_map hb (Lp.coeFn_add f g)] with x hsum hf hg hadd hmap
    change eFX b hb (f + g) x =
      (eFX b hb f + eFX b hb g) x
    rw [hsum, hadd, Pi.add_apply, hf, hg]
    exact hmap
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [g3n b hb (a • f),
      g3n b hb f,
      Lp.coeFn_smul a (eFX b hb f),
      ae_of_ae_map hb (Lp.coeFn_smul a f)] with x hsmul hf ha hmap
    change eFX b hb (a • f) x = (a • eFX b hb f) x
    rw [hsmul, ha, Pi.smul_apply, hf]
    exact hmap
  norm_map' f := by
    change ‖((Lp.memLp f).comp_of_map hb).toLp (f ∘ b)‖ = ‖f‖
    rw [Lp.norm_toLp, ← eLpNorm_map_measure (Lp.memLp f).aestronglyMeasurable hb,
      Lp.norm_def]
theorem opb (f : Lp E 2 (ν.map b)) :
    h5I b hb f =ᵐ[ν] f ∘ b :=
  g3n b hb f
variable {μ : Measure Y} {C : ℝ≥0∞} (hC : C ≠ ∞) (hdom : ν.map b ≤ C • μ)
def b98 : Lp E 2 μ →L[ℝ] Lp E 2 ν :=
  (h5I b hb).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul hC hdom)
theorem c9E (f : Lp E 2 μ) :
    b98 b hb hC hdom f =ᵐ[ν] f ∘ b := by
  apply (opb b hb (Lp.LpToLpOfMeasureLeSMul hC hdom f)).trans
  exact ae_of_ae_map hb (Lp.coeFn_LpToLpOfMeasureLeSMul hC hdom f)
theorem r8J {f : Y → E} (hf : MemLp f 2 μ) :
    b98 b hb hC hdom (hf.toLp f) =ᵐ[ν] f ∘ b := by
  apply (c9E b hb hC hdom (hf.toLp f)).trans
  exact ae_of_ae_map hb (ae_mono hdom (Measure.ae_smul_measure hf.coeFn_toLp C))
theorem k4x (f : Lp E 2 μ) :
    ‖b98 b hb hC hdom f‖ ≤ C.toReal ^ (1 / (2 : ℝ≥0∞)).toReal * ‖f‖ := by
  change ‖h5I b hb (Lp.LpToLpOfMeasureLeSMul hC hdom f)‖ ≤ _
  rw [(h5I b hb).norm_map]
  exact ((Lp.LpToLpOfMeasureLeSMul hC hdom).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := E) (p := 2) hC hdom) (norm_nonneg _))
theorem vUK :
    ‖(b98 b hb hC hdom : Lp E 2 μ →L[ℝ] Lp E 2 ν)‖ ≤
      C.toReal ^ (1 / (2 : ℝ≥0∞)).toReal := by
  apply (b98 (E := E) b hb hC hdom).opNorm_le_bound
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  intro f
  exact k4x b hb hC hdom f
end Pullback
section e3N
variable {n : ℕ} {M : Type u} [Qg M] [Qk M] [Qu M]
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
theorem k33 {ν μ : Measure M} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (ad08 : c ≠ ∞) (h : c • ν ≤ μ) : ν ≤ c⁻¹ • μ := by
  have abK := smul_le_smul_left c⁻¹ h
  simpa only [smul_smul, ENNReal.inv_mul_cancel hc0 ad08, one_smul] using abK
variable {E : Type w} [Qb E] [Qj ℝ E]
def dCV (e : Ql M ModelE) {A : Set ModelE}
    (hA : Qr A) (hAt : A ⊆ e.target) {μ : Measure M} {c : ℝ}
    (hc : 0 < c)
    (hdom : ENNReal.ofReal c • (volume.restrict A).map e.symm ≤ μ) :
    Lp E 2 μ →L[ℝ] Lp E 2 (volume.restrict A) :=
  b98 e.symm ((e.symm.continuousOn.mono hAt).aemeasurable hA)
    (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hc)))
    (k33 (ne_of_gt (ENNReal.ofReal_pos.mpr hc)) ENNReal.ofReal_ne_top hdom)
theorem r7Z (e : Ql M ModelE) {A : Set ModelE}
    (hA : Qr A) (hAt : A ⊆ e.target) {μ : Measure M} {c : ℝ}
    (hc : 0 < c)
    (hdom : ENNReal.ofReal c • (volume.restrict A).map e.symm ≤ μ) (f : Lp E 2 μ) :
    dCV e hA hAt hc hdom f =ᵐ[volume.restrict A] f ∘ e.symm :=
  c9E _ _ _ _ f
theorem gBe (e : Ql M ModelE) {A : Set ModelE}
    (hA : Qr A) (hAt : A ⊆ e.target) {μ : Measure M} {c : ℝ}
    (hc : 0 < c)
    (hdom : ENNReal.ofReal c • (volume.restrict A).map e.symm ≤ μ)
    {f : M → E} (hf : MemLp f 2 μ) :
    dCV e hA hAt hc hdom (hf.toLp f) =ᵐ[volume.restrict A] f ∘ e.symm :=
  r8J _ _ _ _ hf
end e3N
end PoincareMT.bg2
end
end
section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
universe u v
namespace PoincareMT.aUD
variable {n : ℕ} {M : Type u} [Qg M] [Qk M] [Qu M]
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
def eFT (e : Ql M ModelE) (φ : C(M, ℝ)) (k : ℕ) :
    Set ModelE := e.target ∩ e.symm ⁻¹' {x | 1 / (k + 1 : ℝ) < φ x}
theorem nzr (e : Ql M ModelE) (φ : C(M, ℝ)) (k : ℕ) :
    IsOpen (eFT e φ k) :=
  e.isOpen_inter_preimage_symm (isOpen_lt continuous_const φ.continuous)
theorem r7X (e : Ql M ModelE)
    (φ : C(M, ℝ)) (k : ℕ) : eFT e φ k ⊆ e.target :=
  Set.inter_subset_left
theorem r7Y (e : Ql M ModelE) (φ : C(M, ℝ)) (k : ℕ) :
    ENNReal.ofReal (1 / (k + 1 : ℝ)) •
        (volume.restrict (eFT e φ k)).map e.symm ≤
      bEp e φ :=
  ad02 e φ (nzr e φ k).measurableSet
    (r7X e φ k)
    (fun _ hy => ENNReal.ofReal_le_ofReal hy.2.le)
theorem ad03
    (e : Ql M ModelE) (φ : C(M, ℝ)) {f : ModelE → ℝ}
    (hzero : ∀ k : ℕ, f =ᵐ[volume.restrict (eFT e φ k)] 0) :
    f =ᵐ[eFW e φ] 0 := by
  have agh : ∀ᵐ y ∂(volume : Measure ModelE),
      ∀ k : ℕ, y ∈ eFT e φ k → f y = 0 := by
    apply ae_all_iff.mpr
    intro k
    exact (ae_restrict_iff' (nzr e φ k).measurableSet).mp (hzero k)
  have hdensity : AEMeasurable (fun y => ENNReal.ofReal (φ (e.symm y)))
      (volume.restrict e.target) :=
    ((φ.continuous.comp_continuousOn e.symm.continuousOn).aemeasurable
      e.open_target.measurableSet).ennreal_ofReal
  apply (ae_withDensity_iff' hdensity).mpr
  filter_upwards [ae_restrict_of_ae agh, ae_restrict_mem e.open_target.measurableSet]
    with y hy hyt
  intro hnonzero
  have hpos : 0 < φ (e.symm y) :=
    ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hnonzero)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  exact hy k ⟨hyt, hk⟩
theorem ad04
    (e : Ql M ModelE) (φ : C(M, ℝ)) {f : M → ℝ}
    (hf : Measurable f)
    (hzero : ∀ k : ℕ, f ∘ e.symm =ᵐ[volume.restrict (eFT e φ k)] 0) :
    f =ᵐ[bEp e φ] 0 := by
  apply (ae_map_iff (kBd e φ)
    (measurableSet_eq_fun hf measurable_const)).mpr
  exact ad03 e φ hzero
variable {iota : Type v} [Finite iota]
theorem adZb
    (e : iota → Ql M ModelE) (φ : iota → C(M, ℝ))
    {f : M → ℝ} (hf : Measurable f)
    (hzero : ∀ (i : iota) (k : ℕ),
      f ∘ (e i).symm =ᵐ[volume.restrict (eFT (e i) (φ i) k)] 0) :
    f =ᵐ[Measure.sum (fun i => bEp (e i) (φ i))] 0 := by
  apply Measure.ae_sum_iff.mpr
  intro i
  exact ad04 (e i) (φ i) hf (hzero i)
end PoincareMT.aUD
end
end
section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace PoincareMT.aUD
variable {n : ℕ} {M : Type u} [Qg M] [Qk M] [Qu M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem ild (e : Ql M E)
    {S : Set M} (hS : Qr S) (hSs : S ⊆ e.source) :
    Qr (e '' S) := by
  have hi : Measurable (fun y : e.target => e.symm (y : E)) :=
    (continuousOn_iff_continuous_domRestrict.mp e.symm.continuousOn).measurable
  have heq : e '' S =
      Subtype.val '' ((fun y : e.target => e.symm (y : E)) ⁻¹' S) := by
    rw [e.image_eq_target_inter_inv_preimage hSs]
    ext y
    constructor
    · intro hy
      exact ⟨⟨y, hy.1⟩, hy.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image.mpr
    (hS.preimage hi)
def db4 (e : Ql M E) (K : Set M) : Measure M :=
  (volume.restrict (e '' K)).map e.symm
theorem nzP (e : Ql M E)
    {K : Set M} (hK : Qr K) (hKs : K ⊆ e.source) :
    AEMeasurable e.symm (volume.restrict (e '' K)) :=
  (e.symm.continuousOn.mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hKs hx))).aemeasurable (ild e hK hKs)
theorem lz4 (e : Ql M E)
    {K : Set M} (hK : Qr K) (hKs : K ⊆ e.source)
    {S : Set M} (hS : Qr S) :
    db4 e K S = volume (e '' (S ∩ K)) := by
  rw [db4, Measure.map_apply_of_aemeasurable
    (nzP e hK hKs) hS,
    Measure.restrict_apply' (ild e hK hKs)]
  congr 1
  ext y
  constructor
  · rintro ⟨hyS, x, hxK, rfl⟩
    change e.symm (e x) ∈ S at hyS
    rw [e.left_inv (hKs hxK)] at hyS
    exact ⟨x, ⟨hyS, hxK⟩, rfl⟩
  · rintro ⟨x, ⟨hxS, hxK⟩, rfl⟩
    refine ⟨?_, ⟨x, hxK, rfl⟩⟩
    change e.symm (e x) ∈ S
    rwa [e.left_inv (hKs hxK)]
variable [T2Space M]
theorem ad1h
    (e : Ql M E) (φ : C(M, ℝ))
    (hcompact : Qt (tsupport φ)) (hsupport : tsupport φ ⊆ e.source)
    (hbound : ∀ x, φ x ≤ 1) :
    bEp e φ ≤ db4 e (tsupport φ) :=
  Measure.map_mono_of_aemeasurable
    (r8K e φ hcompact hsupport hbound)
    (nzP e (isClosed_tsupport φ).measurableSet hsupport)
variable [ChartedSpace (Qa ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
def di1 (p q : M) : Set E :=
  (chartAt E p).target ∩ (chartAt E p).symm ⁻¹' (chartAt E q).source
theorem ad1i (p q : M) : IsOpen (di1 (n := n) p q) :=
  (chartAt E p).isOpen_inter_preimage_symm (chartAt E q).open_source
theorem ad1j (p q : M) :
    Qe ℝ 1 ((chartAt E q) ∘ (chartAt E p).symm) (di1 p q) := by
  have he : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chartAt E q) (chartAt E q).source :=
    contMDiffOn_chart (I := 𝓡 n) (x := q)
  have hi : ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞ (chartAt E p).symm (chartAt E p).target :=
    contMDiffOn_chart_symm (I := 𝓡 n) (x := p)
  exact (he.comp (hi.mono inter_subset_left) (fun _ hz => hz.2)).contDiffOn.of_le (by simp)
theorem ad1k (p q : M) (φ : C(M, ℝ))
    (hcompact : Qt (tsupport φ))
    (hsupport : tsupport φ ⊆ (chartAt E q).source) (hbound : ∀ x, φ x ≤ 1)
    {K : Set M} (hK : Qt K) (hKs : K ⊆ (chartAt E p).source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ S : Set M, Qr S → S ⊆ K →
      bEp (chartAt E q) φ S ≤ ENNReal.ofReal B * volume (chartAt E p '' S) := by
  let e := chartAt E p
  let f := chartAt E q
  let C : Set E := e '' (K ∩ tsupport φ)
  have hC : Qt C :=
    (hK.inter_right (isClosed_tsupport φ)).image_of_continuousOn
      (e.continuousOn.mono (fun _ hx => hKs hx.1))
  have hCU : C ⊆ di1 p q := by
    rintro _ ⟨x, ⟨hxK, hxφ⟩, rfl⟩
    refine ⟨e.map_source (hKs hxK), ?_⟩
    change e.symm (e x) ∈ f.source
    rw [e.left_inv (hKs hxK)]
    exact hsupport hxφ
  obtain ⟨B, hB0, hB⟩ := r7p.adW4
    (ad1i p q) (ad1j p q) hC hCU
  refine ⟨B, hB0, ?_⟩
  intro S hS hSK
  have hSL : Qr (S ∩ tsupport φ) := hS.inter (isClosed_tsupport φ).measurableSet
  have nzQ : S ∩ tsupport φ ⊆ e.source := fun _ hx => hKs (hSK hx.1)
  have himage : Qr (e '' (S ∩ tsupport φ)) :=
    ild e hSL nzQ
  have hsub : e '' (S ∩ tsupport φ) ⊆ C :=
    image_mono (fun _ hx => ⟨hSK hx.1, hx.2⟩)
  have aNA : (f ∘ e.symm) '' (e '' (S ∩ tsupport φ)) = f '' (S ∩ tsupport φ) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      change f (e.symm (e x)) ∈ f '' (S ∩ tsupport φ)
      rw [e.left_inv (nzQ hx)]
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e x, ⟨x, hx, rfl⟩, ?_⟩
      change f (e.symm (e x)) = f x
      rw [e.left_inv (nzQ hx)]
  calc
    bEp f φ S ≤ db4 f (tsupport φ) S :=
      ad1h f φ hcompact hsupport hbound S
    _ = volume (f '' (S ∩ tsupport φ)) :=
      lz4 f (isClosed_tsupport φ).measurableSet hsupport hS
    _ = volume ((f ∘ e.symm) '' (e '' (S ∩ tsupport φ))) := congrArg volume aNA.symm
    _ ≤ ENNReal.ofReal B * volume (e '' (S ∩ tsupport φ)) := hB _ himage hsub
    _ ≤ ENNReal.ofReal B * volume (e '' S) := by
      have hvol : volume (e '' (S ∩ tsupport φ)) ≤ volume (e '' S) :=
        measure_mono (image_mono inter_subset_left)
      exact mul_le_mul_right hvol (ENNReal.ofReal B)
namespace a6P
variable [CompactSpace M] (d : a6P (n := n) (M := M))
theorem fRr (p : M) {K : Set M}
    (hK : Qt K) (hKs : K ⊆ (chartAt E p).source) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      d.measure.restrict K ≤ C • db4 (chartAt E p) K := by
  classical
  choose B hB0 hB using (fun i : d.centers =>
    ad1k p i.val (d.weight i) (d.bI7 i)
      (d.cR6 i) (d.i9t i) hK hKs)
  let C : ℝ≥0∞ := ∑ i : d.centers, ENNReal.ofReal (B i)
  refine ⟨C, by simp [C], Measure.le_iff.mpr ?_⟩
  intro S hS
  rw [Measure.restrict_apply hS, Measure.smul_apply, smul_eq_mul,
    lz4 (chartAt E p) hK.measurableSet hKs hS]
  change (Measure.sum (fun i : d.centers => bEp (d.chart i) (d.weight i)))
    (S ∩ K) ≤ _
  rw [Measure.sum_apply _ (hS.inter hK.measurableSet)]
  calc
    _ ≤ ∑' i : d.centers, ENNReal.ofReal (B i) * volume (chartAt E p '' (S ∩ K)) :=
      ENNReal.tsum_le_tsum (fun i => hB i (S ∩ K) (hS.inter hK.measurableSet) inter_subset_right)
    _ = _ := by rw [tsum_fintype, ← Finset.sum_mul]
end a6P
end PoincareMT.aUD
end
end
section
open MeasureTheory Set Filter LineDeriv
open scoped Topology ENNReal SchwartzMap LineDeriv ContDiff
noncomputable section
namespace PoincareMT.bIl
section adXq
variable {X E : Type*} [Qk X]
  [Qb E] [Qj ℝ E] {μ : Measure X}
  {U : Set X} (hU : Qr U)
def eFP (f : Lp E 2 (μ.restrict U)) : Lp E 2 μ :=
  ((memLp_indicator_iff_restrict hU).mpr (Lp.memLp f)).toLp (U.indicator f)
theorem g3b (f : Lp E 2 (μ.restrict U)) :
    eFP hU f =ᵐ[μ] U.indicator f := MemLp.coeFn_toLp _
def dyN : Lp E 2 (μ.restrict U) →ₗᵢ[ℝ] Lp E 2 μ where
  toFun := eFP hU
  map_add' f g := by
    apply Lp.ext
    have hmap := (ae_eq_restrict_iff_indicator_ae_eq hU).mp (Lp.coeFn_add f g)
    filter_upwards [g3b hU (f + g), g3b hU f,
      g3b hU g, Lp.coeFn_add (eFP hU f) (eFP hU g),
      hmap] with x hsum hf hg hadd cIF
    change eFP hU (f + g) x =
      (eFP hU f + eFP hU g) x
    rw [hsum, hadd, Pi.add_apply, hf, hg]
    by_cases hx : x ∈ U
    · simpa [hx] using cIF
    · simp [hx]
  map_smul' a f := by
    apply Lp.ext
    have hmap := (ae_eq_restrict_iff_indicator_ae_eq hU).mp (Lp.coeFn_smul a f)
    filter_upwards [g3b hU (a • f), g3b hU f,
      Lp.coeFn_smul a (eFP hU f), hmap] with x hsmul hf ha cIF
    change eFP hU (a • f) x = (a • eFP hU f) x
    rw [hsmul, ha, Pi.smul_apply, hf]
    by_cases hx : x ∈ U
    · simpa [hx] using cIF
    · simp [hx]
  norm_map' f := by
    change ‖((memLp_indicator_iff_restrict hU).mpr (Lp.memLp f)).toLp
      (U.indicator f)‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hU, Lp.norm_def]
theorem js3 (f : Lp E 2 (μ.restrict U)) :
    dyN hU f =ᵐ[μ] U.indicator f := g3b hU f
end adXq
variable {n : ℕ}
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
theorem g3c (η : 𝓢(ModelE, ℝ)) {U : Set ModelE}
    (hU : IsOpen U) (hηU : tsupport η ⊆ U) {f : ModelE → ℝ}
    (hf : Qe ℝ ∞ f U) : Qh ℝ ∞ (fun x => η x * f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport η
  · exact (η.contDiffAt ⊤).mul (hf.contDiffAt (hU.mem_nhds (hηU hx)))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [hy, Pi.zero_apply, zero_mul]
def cbw (η : 𝓢(ModelE, ℝ)) (hη : Qf η) {U : Set ModelE}
    (hU : IsOpen U) (hηU : tsupport η ⊆ U) (f : ModelE → ℝ)
    (hf : Qe ℝ ∞ f U) : 𝓢(ModelE, ℝ) :=
  (hη.mul_right (f' := f)).toSchwartzMap (g3c η hU hηU hf)
@[simp] theorem lAO (η : 𝓢(ModelE, ℝ)) (hη : HasCompactSupport η)
    {U : Set ModelE} (hU : IsOpen U) (hηU : tsupport η ⊆ U) (f : ModelE → ℝ)
    (hf : Qe ℝ ∞ f U) (x : ModelE) :
    cbw η hη hU hηU f hf x = η x * f x := rfl
theorem ny9 (η : 𝓢(ModelE, ℝ)) {U : Set ModelE}
    (hU : IsOpen U) (hηU : tsupport η ⊆ U) {f : ModelE → ℝ}
    (hf : Qe ℝ ∞ f U) (x v : ModelE) :
    fderiv ℝ (fun y => η y * f y) x v =
      η x * fderiv ℝ f x v + f x * fderiv ℝ η x v := by
  by_cases hx : x ∈ tsupport η
  · rw [fderiv_fun_mul η.differentiableAt
      ((hf.contDiffAt (hU.mem_nhds (hηU hx))).differentiableAt (by simp))]
    rfl
  · have hzero : (η : ModelE → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hx
    have hprod : (fun y => η y * f y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hzero] with y hy
      simp only [hy, Pi.zero_apply, zero_mul]
    rw [hprod.fderiv_eq, hzero.fderiv_eq, hzero.eq_of_nhds]
    simp
theorem nzc {iota : Type*} [Fintype iota]
    (a : iota → 𝓢(ModelE, ℝ)) (v : iota → ModelE) (f : 𝓢(ModelE, ℝ)) (x : ModelE) :
    cNv a v f x = ∑ i, a i x * fderiv ℝ f x (v i) := by
  simp only [cNv, sum_apply, ContinuousLinearMap.comp_apply,
    SchwartzMap.pairing_apply_apply,
    LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    ContinuousLinearMap.mul_apply']
theorem adWS {iota : Type*} [Fintype iota]
    (a : iota → 𝓢(ModelE, ℝ)) (v : iota → ModelE) (f : 𝓢(ModelE, ℝ)) :
    tsupport (cNv a v f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hxf
  apply hx
  rw [nzc, fderiv_of_notMem_tsupport ℝ hxf]
  simp
theorem adWT {iota : Type*} [Fintype iota]
    (a : iota → 𝓢(ModelE, ℝ)) (v : iota → ModelE)
    (η : 𝓢(ModelE, ℝ)) (hη : Qf η) {U : Set ModelE}
    (hU : IsOpen U) (hηU : tsupport η ⊆ U) (f : ModelE → ℝ)
    (hf : Qe ℝ ∞ f U) (x : ModelE) :
    cNv a v (cbw η hη hU hηU f hf) x =
      η x * (∑ i, a i x * fderiv ℝ f x (v i)) +
        f x * cNv a v η x := by
  rw [nzc, nzc]
  change (∑ i, a i x * fderiv ℝ (fun y => η y * f y) x (v i)) = _
  simp_rw [ny9 η hU hηU hf]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
def axn (η : 𝓢(ModelE, ℝ)) : Lp ℝ 2 (volume : Measure ModelE) →L[ℝ]
    Lp ℝ 2 (volume : Measure ModelE) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL volume ⊤ 2 2 (η.toLp ⊤ volume)
theorem bqu (η : 𝓢(ModelE, ℝ)) (f : Lp ℝ 2 (volume : Measure ModelE)) :
    axn η f =ᵐ[volume] fun x => η x * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (η.toLp ⊤ volume) f,
    η.coeFn_toLp ⊤ volume] with x hmul hη
  change (ContinuousLinearMap.mul ℝ ℝ).holder 2 (η.toLp ⊤ volume) f x = _
  rw [hmul, hη]
  rfl
def dwe (η : 𝓢(ModelE, ℝ)) {U : Set ModelE} (hU : Qr U) :
    Lp ℝ 2 (volume.restrict U) →L[ℝ] Lp ℝ 2 (volume : Measure ModelE) :=
  (axn η).comp (dyN hU).toContinuousLinearMap
theorem i9h (η : 𝓢(ModelE, ℝ)) {U : Set ModelE} (hU : Qr U)
    (hηU : tsupport η ⊆ U) (f : Lp ℝ 2 (volume.restrict U)) :
    dwe η hU f =ᵐ[volume] fun x => η x * f x := by
  filter_upwards [bqu η (dyN hU f), js3 hU f]
    with x hmul hzero
  change axn η (dyN hU f) x = _
  rw [hmul, hzero]
  by_cases hx : x ∈ U
  · simp [hx]
  · have cGc : η x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hηU h))
    simp [cGc]
theorem ny4 (η : 𝓢(ModelE, ℝ)) {U : Set ModelE} (hU : Qr U)
    (hηU : tsupport η ⊆ U) {f : ModelE → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    dwe η hU (hf.toLp f) =ᵐ[volume] fun x => η x * f x := by
  filter_upwards [i9h η hU hηU (hf.toLp f),
    (ae_restrict_iff' hU).mp hf.coeFn_toLp] with x j8 aeh
  rw [j8]
  by_cases hx : x ∈ U
  · rw [aeh hx]
  · have cGc : η x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hηU h))
    simp [cGc]
theorem adWV (η : 𝓢(ModelE, ℝ)) (hη : Qf η)
    {U : Set ModelE} (hU : IsOpen U) (hηU : tsupport η ⊆ U) {f : ModelE → ℝ}
    (hf : Qe ℝ ∞ f U) (hfLp : MemLp f 2 (volume.restrict U)) :
    dwe η hU.measurableSet (hfLp.toLp f) =
      (cbw η hη hU hηU f hf).toLp 2 volume := by
  apply Lp.ext
  exact (ny4 η hU.measurableSet hηU hfLp).trans
    ((cbw η hη hU hηU f hf).coeFn_toLp 2 volume).symm
theorem r7n (η : 𝓢(ModelE, ℝ)) {U : Set ModelE} (hU : Qr U)
    {f : ℕ → Lp ℝ 2 (volume.restrict U)} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun j => dwe η hU (f j)) atTop (𝓝 0) := by
  simpa only [map_zero, Function.comp_def] using ((dwe η hU).continuous.tendsto 0).comp hf
end PoincareMT.bIl
end
end
section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory FourierTransform
open scoped Topology SchwartzMap Laplacian LineDeriv BoundedContinuousFunction
namespace PoincareMT.k5H
open gtD
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
def d1y (s : ℝ) (x : E) : ℂ := ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ)
theorem adW5 (s : ℝ) :
    (d1y (n := n) s).HasTemperateGrowth := by
  unfold d1y
  fun_prop
def b9U (s : ℝ) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  (SchwartzMap.smulLeftCLM ℂ (d1y s)).comp (fourierCLM ℂ 𝓢(E, ℂ))
@[simp] theorem r7q (s : ℝ) (f : 𝓢(E, ℂ)) (x : E) :
    b9U s f x = d1y s x * 𝓕 f x :=
  SchwartzMap.smulLeftCLM_apply_apply (adW5 s) (𝓕 f) x
def cmN (s : ℝ) : 𝓢(E, ℂ) →L[ℂ] cmM n :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).comp (b9U s)
theorem adW6 (s : ℝ) (f : 𝓢(E, ℂ)) :
    cmN s f =ᵐ[volume] (fun x => d1y s x * 𝓕 f x) := by
  filter_upwards [(b9U s f).coeFn_toLp 2] with x hx
  exact hx.trans (r7q s f x)
theorem adW7 (s : ℝ) (x : E) :
    (cFB s x : ℂ) * d1y s x = 1 := by
  unfold cFB d1y
  rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2)]
  simp only [show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
theorem r7r {s : ℝ} (hs : (n : ℝ) < 2 * s)
    (f : 𝓢(E, ℂ)) :
    (fAH hs (cmN s f) : E → ℂ) = f := by
  apply adW8 hs (cmN s f)
    f.continuous f.integrable
  · simpa only [SchwartzMap.fourier_coe] using (𝓕 f).integrable
  · filter_upwards [adW6 s f] with x hx
    simp only [hx, ← mul_assoc, adW7 s x, one_mul,
      SchwartzMap.fourier_coe]
@[simp] theorem o6C (f : 𝓢(E, ℂ)) : b9U 0 f = 𝓕 f := by
  ext x
  simp [d1y]
theorem adW9 (f : 𝓢(E, ℂ)) :
    ‖cmN 0 f‖ = ‖f.toLp 2‖ := by
  simp only [cmN, ContinuousLinearMap.comp_apply, SchwartzMap.toLpCLM_apply,
    o6C, SchwartzMap.norm_fourier_toL2_eq]
def cQl : ℝ := ((2 * Real.pi) ^ 2)⁻¹
theorem jtR : 0 ≤ cQl := by
  unfold cQl
  positivity
theorem adXa :
    (cQl : ℂ) * ((-((2 * Real.pi) ^ 2) : ℝ) : ℂ) = -1 := by
  have hp : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
  have hreal : cQl * (-((2 * Real.pi) ^ 2)) = -(1 : ℝ) := by
    rw [cQl, mul_neg, inv_mul_cancel₀ hp]
  simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one] using
    congrArg Complex.ofReal hreal
theorem adXb (s : ℝ) (x : E) :
    d1y (s + 2) x = d1y s x * ((1 + ‖x‖ ^ 2 : ℝ) : ℂ) := by
  unfold d1y
  rw [show (s + 2) / 2 = s / 2 + 1 by ring,
    Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2), Real.rpow_one, Complex.ofReal_mul]
theorem adXc (f : 𝓢(E, ℂ)) (x : E) :
    𝓕 (Δ f) x = ((-((2 * Real.pi) ^ 2) : ℝ) : ℂ) *
      ((‖x‖ ^ 2 : ℝ) : ℂ) * 𝓕 f x := by
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, fourier_smul]
  simp only [SchwartzMap.smul_apply, SchwartzMap.fourierMultiplierCLM_apply,
    fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop : (fun y : E => ‖y‖ ^ 2).HasTemperateGrowth),
    Complex.real_smul, smul_eq_mul, mul_assoc]
theorem adXd (s : ℝ) (f : 𝓢(E, ℂ)) :
    b9U (s + 2) f =
      b9U s f - (cQl : ℂ) • b9U s (Δ f) := by
  ext x
  simp only [r7q, SchwartzMap.sub_apply, SchwartzMap.smul_apply,
    smul_eq_mul, adXb, adXc]
  have hcancel := adXa
  have hexpand : ((1 + ‖x‖ ^ 2 : ℝ) : ℂ) = 1 + ((‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hexpand]
  linear_combination (d1y s x * ((‖x‖ ^ 2 : ℝ) : ℂ) * 𝓕 f x) * hcancel
def dz8 (i : Fin n) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  ∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single i (1 : ℝ)} f)
theorem adXe (f : 𝓢(E, ℂ)) :
    (∑ i : Fin n, dz8 i f) = Δ f := by
  simpa only [dz8, EuclideanSpace.basisFun_apply] using
    (SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ) f).symm
theorem o6D (s : ℝ) (f : 𝓢(E, ℂ)) :
    cmN (s + 2) f = cmN s f -
      (cQl : ℂ) • ∑ i : Fin n, cmN s (dz8 i f) := by
  have h := congrArg (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (adXd s f)
  change cmN (s + 2) f =
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume)
      (b9U s f - (cQl : ℂ) • b9U s (Δ f)) at h
  rw [map_sub, map_smul] at h
  change cmN (s + 2) f = cmN s f -
    (cQl : ℂ) • cmN s (Δ f) at h
  rw [← adXe, map_sum] at h
  exact h
def dz9 : ℕ → 𝓢(E, ℂ) → ℝ
  | 0, f => ‖f.toLp 2‖
  | m + 1, f => dz9 m f +
      cQl * ∑ i : Fin n, dz9 m (dz8 i f)
theorem adXf (m : ℕ) (f : 𝓢(E, ℂ)) :
    ‖cmN (2 * (m : ℝ)) f‖ ≤ dz9 m f := by
  induction m generalizing f with
  | zero => simpa only [Nat.cast_zero, mul_zero, dz9] using
      (adW9 f).le
  | succ m ih =>
      rw [Nat.cast_add_one, mul_add, mul_one, o6D]
      calc
        _ ≤ ‖cmN (2 * (m : ℝ)) f‖ +
            ‖(cQl : ℂ) •
              ∑ i : Fin n, cmN (2 * (m : ℝ)) (dz8 i f)‖ :=
          norm_sub_le _ _
        _ = ‖cmN (2 * (m : ℝ)) f‖ + cQl *
            ‖∑ i : Fin n, cmN (2 * (m : ℝ)) (dz8 i f)‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg jtR]
        _ ≤ dz9 m f + cQl *
            ∑ i : Fin n, dz9 m (dz8 i f) := by
          apply add_le_add (ih f)
          apply mul_le_mul_of_nonneg_left _ jtR
          exact (norm_sum_le Finset.univ _).trans
            (Finset.sum_le_sum (fun i _ => ih (dz8 i f)))
        _ = _ := rfl
theorem t6K (m k : ℕ)
    (hm : (n : ℝ) < 2 * (2 * (m : ℝ) - k)) (f : 𝓢(E, ℂ)) (x : E) :
    ‖iteratedFDeriv ℝ k (f : E → ℂ) x‖ ≤
      ((2 * Real.pi * ‖(-innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖) ^ k *
        ‖fd5 k hm‖) * dz9 m f := by
  have hs : (n : ℝ) < 2 * (2 * (m : ℝ)) := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hbound := adXg k hs hm
    (cmN (2 * (m : ℝ)) f) x
  rw [r7r hs f] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left (adXf m f)
    (by positivity))
theorem vW7 {s : ℝ} (hs : (n : ℝ) < 2 * s)
    (f : 𝓢(E, ℝ)) :
    (jIn hs
      (cmN s (SchwartzMap.postcompCLM Complex.ofRealCLM f)) : E → ℝ) = f := by
  funext x
  have h := congrArg Complex.re
    (congrFun (r7r hs
      (SchwartzMap.postcompCLM Complex.ofRealCLM f)) x)
  simpa only [adXh, SchwartzMap.postcompCLM_apply,
    Complex.ofRealCLM_apply, Complex.ofReal_re] using h
end PoincareMT.k5H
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
variable {n : ℕ} {M : Type u} [Qg M]
  [ChartedSpace (Qa ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
local notation "FiberBilin" =>
  fun x : M => Qp (𝓡 n) x →L[ℝ] Qp (𝓡 n) x →L[ℝ] ℝ
abbrev alv :=
  ContMDiffSection (𝓡 n) (ModelE →L[ℝ] ModelE →L[ℝ] ℝ) ∞ FiberBilin
abbrev akQ :=
  ContMDiffSection (𝓡 n) ModelE ∞ (Qp (𝓡 n) : M → Type _)
def cIX (g : RiemannianMetric n M) : alv (n := n) (M := M) :=
  ⟨g.inner, g.contMDiff⟩
@[simp] theorem v48 (g : RiemannianMetric n M) (x : M)
    (v w : Qp (𝓡 n) x) : cIX g x v w = g.inner x v w := rfl
theorem nzo (h : alv (n := n) (M := M))
    (V W : akQ (n := n) (M := M)) :
    Qm (fun x => h x (V x) (W x)) := by
  have hb : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun x : M => (⟨x, h x (V x) (W x)⟩ :
        Bundle.TotalSpace ℝ (fun _ : M => ℝ))) :=
    h.contMDiff.clm_bundle_apply₂ V.contMDiff W.contMDiff
  have hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => h x (V x) (W x)) := by
    intro x
    have hx := (Bundle.contMDiffAt_totalSpace.mp (hb x)).2
    change ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => h y (V y) (W y)) x at hx
    exact hx
  exact hs.continuous
variable {iota : Type v} [Fintype iota]
abbrev Coefficients (iota : Type v) [Fintype iota] := Qa ℝ (iota × iota)
def probes (F : iota → akQ (n := n) (M := M)) :
    alv (n := n) (M := M) →ₗ[ℝ] C(M, Coefficients iota) where
  toFun h :=
    { toFun := fun x => WithLp.toLp 2 (fun ij : iota × iota => h x (F ij.1 x) (F ij.2 x))
      continuous_toFun := (PiLp.continuous_toLp 2 (fun _ : iota × iota => ℝ)).comp
        (continuous_pi (fun ij : iota × iota =>
          nzo h (F ij.1) (F ij.2))) }
  map_add' h k := by
    ext x ij
    rfl
  map_smul' c h := by
    ext x ij
    rfl
@[simp] theorem ad1T (F : iota → akQ (n := n) (M := M))
    (h : alv (n := n) (M := M)) (x : M) (i j : iota) :
    probes F h x (i, j) = h x (F i x) (F j x) := rfl
variable [CompactSpace M] [Qk M] [Qu M]
  (F : iota → akQ (n := n) (M := M)) (μ : Measure M) [IsFiniteMeasure μ]
def bjl : alv (n := n) (M := M) →ₗ[ℝ] Lp (Coefficients iota) 2 μ :=
  (ContinuousMap.toLp 2 μ ℝ).toLinearMap.comp (probes F)
theorem dSS (h : alv (n := n) (M := M)) :
    bjl F μ h =ᵐ[μ] probes F h :=
  ContinuousMap.coeFn_toLp μ (probes F h)
def bjm : Submodule ℝ (Lp (Coefficients iota) 2 μ) :=
  (bjl F μ).range.topologicalClosure
instance afFX : Qd (bjm F μ) :=
  inferInstanceAs (Qd (bjl F μ).range.topologicalClosure)
def a9c : alv (n := n) (M := M) →ₗ[ℝ] bjm F μ :=
  (bjl F μ).codRestrict (bjm F μ) (fun h =>
    (bjl F μ).range.le_topologicalClosure (LinearMap.mem_range_self _ h))
@[simp] theorem afFY (h : alv (n := n) (M := M)) :
    (a9c F μ h : Lp (Coefficients iota) 2 μ) = bjl F μ h := rfl
theorem nzh : DenseRange (a9c F μ) := by
  apply Topology.IsInducing.subtypeVal.dense_iff.mpr
  intro x
  have hincl : ((bjl F μ).range : Set (Lp (Coefficients iota) 2 μ)) ⊆
      Subtype.val '' Set.range (a9c F μ) := by
    rintro _ ⟨h, rfl⟩
    exact ⟨a9c F μ h, ⟨h, rfl⟩, rfl⟩
  exact closure_mono hincl x.property
end PoincareMT.aw8
end
end
section
set_option autoImplicit true
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ} {U : Set (l9 n)}
local instance : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
private theorem gig (hU : IsOpen U) {f : l9 n → ℝ}
    (hf : Qe ℝ ∞ f U) (v : l9 n) :
    Qe ℝ ∞ (fun z => fderiv ℝ f z v) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
private theorem kBn (hU : IsOpen U) {f : l9 n → ℝ}
    (hf : Qe ℝ ∞ f U) (hs : tsupport f ⊆ U) : Qh ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport f
  · exact (hf z (hs hz)).contDiffAt (hU.mem_nhds (hs hz))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hz)
private theorem buY {f g : l9 n → ℝ}
    (hf : Qi f U) (hg : Qi g U)
    (hgc : Qf g) (hgU : tsupport g ⊆ U) :
    Integrable (fun z => f z * g z) := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right f g).trans (subset_tsupport g))).mp
  exact ((hf.mul hg).mono hgU).integrableOn_compact hgc
private theorem kBo (hU : IsOpen U)
    {f g : l9 n → ℝ} (hf : Qe ℝ ∞ f U)
    (hg : Qh ℝ ∞ g) (hgc : Qf g) (hgU : tsupport g ⊆ U)
    (v : l9 n) :
    (∫ z, f z * fderiv ℝ g z v) = -∫ z, fderiv ℝ f z v * g z := by
  have hgd := gig hU hg.contDiffOn v
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact buY (gig hU hf v).continuousOn
      hg.continuous.continuousOn hgc hgU
  · exact buY hf.continuousOn hgd.continuousOn
      (hgc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hgU)
  · exact buY hf.continuousOn hg.continuous.continuousOn hgc hgU
  · intro z hz
    exact ((hf z (hgU hz)).contDiffAt (hU.mem_nhds (hgU hz))).differentiableAt
      (by simp)
  · intro z _
    exact hg.differentiable (by simp) z
private theorem ad2J (hU : IsOpen U)
    {f g : l9 n → ℝ} (hf : Qe ℝ ∞ f U)
    (hg : Qh ℝ ∞ g) (hgc : Qf g) (hgU : tsupport g ⊆ U)
    (v w : l9 n) :
    (∫ z, f z * fderiv ℝ (fun y => fderiv ℝ g y v) z w) =
      ∫ z, fderiv ℝ (fun y => fderiv ℝ f y w) z v * g z := by
  have hgd : Qh ℝ ∞ (fun z => fderiv ℝ g z v) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  rw [kBo hU hf hgd (hgc.fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset ℝ v).trans hgU) w]
  rw [kBo hU (gig hU hf w) hg hgc hgU v]
  simp
theorem r9j {n : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    (C : Coefficients n) (hC : C.bv3 U)
    {u φ : l9 n → ℝ} (hu : Qe ℝ ∞ u U)
    (hφ : Qh ℝ ∞ φ) (hφc : Qf φ) (hφU : tsupport φ ⊆ U) :
    (∫ z, u z * C.adjoint φ z) = ∫ z, φ z * C.operator u z := by
  let A := fun i j z => C.principal i j z * φ z
  let B := fun i z => C.drift i z * φ z
  have hAU (i j) : tsupport (A i j) ⊆ U := tsupport_mul_subset_right.trans hφU
  have hBU (i) : tsupport (B i) ⊆ U := tsupport_mul_subset_right.trans hφU
  have hA (i j) : Qh ℝ ∞ (A i j) :=
    kBn hU ((hC.1 i j).mul hφ.contDiffOn) (hAU i j)
  have hB (i) : Qh ℝ ∞ (B i) :=
    kBn hU ((hC.2.1 i).mul hφ.contDiffOn) (hBU i)
  have hAc (i j) : Qf (A i j) := hφc.mul_left
  have hBc (i) : Qf (B i) := hφc.mul_left
  have hsd {f : l9 n → ℝ} (hf : Qe ℝ ∞ f U) (i : Fin n) :
      Qe ℝ ∞ (wW i f) U := gig hU hf _
  have htd {f : l9 n → ℝ} (hf : Qe ℝ ∞ f U) :
      Qe ℝ ∞ (ait f) U := gig hU hf _
  have hLt : Integrable (fun z => u z * ait φ z) :=
    buY hu.continuousOn (htd hφ.contDiffOn).continuousOn
      (hφc.fderiv_apply ℝ (0, 1)) ((tsupport_fderiv_apply_subset ℝ (0, 1)).trans hφU)
  have hLa (i j) : Integrable (fun z =>
      u z * wW j (wW i (A i j)) z) :=
    buY hu.continuousOn
      (hsd (hsd (hA i j).contDiffOn i) j).continuousOn
      (((hAc i j).fderiv_apply ℝ (ajA i)).fderiv_apply ℝ (ajA j))
      ((tsupport_fderiv_apply_subset ℝ (ajA j)).trans
        ((tsupport_fderiv_apply_subset ℝ (ajA i)).trans (hAU i j)))
  have hLb (i) : Integrable (fun z => u z * wW i (B i) z) :=
    buY hu.continuousOn (hsd (hB i).contDiffOn i).continuousOn
      ((hBc i).fderiv_apply ℝ (ajA i))
      ((tsupport_fderiv_apply_subset ℝ (ajA i)).trans (hBU i))
  have hRt : Integrable (fun z => ait u z * φ z) :=
    buY (htd hu).continuousOn hφ.continuous.continuousOn hφc hφU
  have hRa (i j) : Integrable (fun z =>
      wW i (wW j u) z * A i j z) :=
    buY (hsd (hsd hu j) i).continuousOn
      (hA i j).continuous.continuousOn (hAc i j) (hAU i j)
  have hRb (i) : Integrable (fun z => wW i u z * B i z) :=
    buY (hsd hu i).continuousOn (hB i).continuous.continuousOn
      (hBc i) (hBU i)
  have hc : Integrable (fun z => (C.zeroth z * u z) * φ z) :=
    buY (hC.2.2.mul hu).continuousOn hφ.continuous.continuousOn hφc hφU
  have cjS {ι : Type} [Fintype ι] (f : ι → l9 n → ℝ)
      (hf : ∀ i, Integrable (f i)) : Integrable (fun z => ∑ i, f i z) :=
    integrable_finsetSum _ (fun i _ => hf i)
  have gih := cjS (ι := Fin n) _ (fun i => cjS (ι := Fin n) _ (hLa i))
  have i9G := cjS (ι := Fin n) _ hLb
  have gii := cjS (ι := Fin n) _ (fun i => cjS (ι := Fin n) _ (hRa i))
  have i9H := cjS (ι := Fin n) _ hRb
  have ht : (∫ z, u z * ait φ z) = -∫ z, ait u z * φ z :=
    kBo hU hu hφ hφc hφU (0, 1)
  have ha (i j) : (∫ z, u z * wW j (wW i (A i j)) z) =
      ∫ z, wW i (wW j u) z * A i j z :=
    ad2J hU hu (hA i j) (hAc i j) (hAU i j)
      (ajA i) (ajA j)
  have hb (i) : (∫ z, u z * wW i (B i) z) =
      -∫ z, wW i u z * B i z :=
    kBo hU hu (hB i) (hBc i) (hBU i) (ajA i)
  change (∫ z, u z * C.adjoint φ z) = ∫ z, φ z * C.operator u z
  calc
    (∫ z, u z * C.adjoint φ z) =
        ∫ z, -(u z * ait φ z) -
          (∑ i, ∑ j, u z * wW j (wW i (A i j)) z) -
          (∑ i, u z * wW i (B i) z) + (C.zeroth z * u z) * φ z := by
      congr 1
      funext z
      simp only [Coefficients.adjoint, A, B, mul_add, mul_sub, mul_neg, Finset.mul_sum]
      ring
    _ = -(∫ z, u z * ait φ z) -
          (∑ i, ∑ j, ∫ z, u z * wW j (wW i (A i j)) z) -
          (∑ i, ∫ z, u z * wW i (B i) z) + ∫ z, (C.zeroth z * u z) * φ z := by
      have h1 := integral_add ((hLt.neg.sub gih).sub i9G) hc
      have h2 := integral_sub (hLt.neg.sub gih) i9G
      have h3 := integral_sub hLt.neg gih
      simp only [Pi.sub_apply, Pi.neg_apply] at h1 h2 h3
      rw [h1, h2, h3, integral_neg]
      rw [integral_finsetSum _ (fun i _ => cjS _ (hLa i)),
        integral_finsetSum _ (fun i _ => hLb i)]
      simp_rw [integral_finsetSum _ (fun j _ => hLa _ j)]
    _ = (∫ z, ait u z * φ z) -
          (∑ i, ∑ j, ∫ z, wW i (wW j u) z * A i j z) +
          (∑ i, ∫ z, wW i u z * B i z) + ∫ z, (C.zeroth z * u z) * φ z := by
      simp only [ht, ha, hb, Finset.sum_neg_distrib]
      ring
    _ = ∫ z, ait u z * φ z -
          (∑ i, ∑ j, wW i (wW j u) z * A i j z) +
          (∑ i, wW i u z * B i z) + (C.zeroth z * u z) * φ z := by
      have h1 := integral_add ((hRt.sub gii).add i9H) hc
      have h2 := integral_add (hRt.sub gii) i9H
      have h3 := integral_sub hRt gii
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
      rw [h1, h2, h3]
      rw [integral_finsetSum _ (fun i _ => cjS _ (hRa i)),
        integral_finsetSum _ (fun i _ => hRb i)]
      simp_rw [integral_finsetSum _ (fun j _ => hRa _ j)]
    _ = ∫ z, φ z * C.operator u z := by
      congr 1
      funext z
      simp only [Coefficients.operator, A, B, mul_add, mul_sub, Finset.mul_sum]
      simp only [mul_comm, mul_left_comm]
theorem wl4 {n : ℕ} {U : Set (l9 n)}
    (hU : IsOpen U) (C : Coefficients n) (hC : C.bv3 U)
    {u : l9 n → ℝ} (hu : Qe ℝ ∞ u U) :
    cg6 C u U ↔ ∀ z ∈ U, C.operator u z = 0 := by
  have hsd {f : l9 n → ℝ} (hf : Qe ℝ ∞ f U) (i : Fin n) :
      Qe ℝ ∞ (wW i f) U := gig hU hf _
  have ht : Qe ℝ ∞ (ait u) U := gig hU hu _
  have ha : Qe ℝ ∞
      (fun z => ∑ i, ∑ j, C.principal i j z * wW i (wW j u) z) U := by
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    exact (hC.1 i j).mul (hsd (hsd hu j) i)
  have hb : Qe ℝ ∞ (fun z => ∑ i, C.drift i z * wW i u z) U := by
    apply ContDiffOn.sum
    intro i _
    exact (hC.2.1 i).mul (hsd hu i)
  have hp : Qi (C.operator u) U :=
    (((ht.sub ha).add hb).add (hC.2.2.mul hu)).continuousOn
  constructor
  · intro hw
    have hae : ∀ᵐ z ∂volume, z ∈ U → C.operator u z = 0 := by
      apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hp.locallyIntegrableOn hU.measurableSet)
      intro φ hφ hφc hφU
      simpa only [smul_eq_mul] using
        (r9j hU C hC hu hφ hφc hφU).symm.trans
          (hw.2 φ hφ hφc hφU)
    exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hU.measurableSet).2 hae)
      hU hp continuousOn_const
  · intro hz
    refine ⟨hu.continuousOn.locallyIntegrableOn hU.measurableSet, ?_⟩
    intro φ hφ hφc hφU
    rw [r9j hU C hC hu hφ hφc hφU]
    apply integral_eq_zero_of_ae
    filter_upwards [] with z
    by_cases hzu : z ∈ U
    · simp only [hz z hzu, mul_zero, Pi.zero_apply]
    · simp only [image_eq_zero_of_notMem_tsupport (fun hs => hzu (hφU hs)),
        zero_mul, Pi.zero_apply]
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology NNReal
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ} {U : Set (l9 n)}
local instance : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
private theorem ad2Q (hU : IsOpen U) {f : l9 n → ℝ}
    (hf : Qe ℝ ∞ f U) (hs : tsupport f ⊆ U) : Qh ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport f
  · exact (hf z (hs hz)).contDiffAt (hU.mem_nhds (hs hz))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hz)
theorem wlV
    (hU : IsOpen U) {u w : l9 n → ℝ} {Cu Cw : ℝ≥0}
    (hu : Ji Cu u U) (hw : Ji Cw w U)
    {A : Fin n → Fin n → l9 n → ℝ}
    (hA : ∀ i j, Qe ℝ ∞ (A i j) U)
    {φ : l9 n → ℝ} (hφ : Qh ℝ ∞ φ)
    (hφc : Qf φ) (hφU : tsupport φ ⊆ U) :
    let Q := fun i z => ∑ j, A i j z * wW j φ z
    Integrable (fun z => ait w z * φ z + ∑ i, wW i u z * Q i z) ∧
    Integrable (fun z => w z * ait φ z + u z * ∑ i, wW i (Q i) z) ∧
    (∫ z, ait w z * φ z + ∑ i, wW i u z * Q i z) =
      -(∫ z, w z * ait φ z + u z * ∑ i, wW i (Q i) z) := by
  classical
  let Q := fun i z => ∑ j, A i j z * wW j φ z
  have hd (j) : Qh ℝ ∞ (wW j φ) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hQs (i) : tsupport (Q i) ⊆ tsupport φ := by
    apply closure_minimal ?_ (isClosed_tsupport φ)
    intro z hz
    by_contra hzφ
    have hzj (j) : wW j φ z = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun h => hzφ (tsupport_fderiv_apply_subset ℝ (ajA j) h))
    exact hz (by simp only [Q, hzj, mul_zero, Finset.sum_const_zero])
  have hQc (i) : Qf (Q i) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) (hQs i)
  have hQ (i) : Qh ℝ ∞ (Q i) := by
    apply ad2Q hU ?_ ((hQs i).trans hφU)
    exact ContDiffOn.sum (fun j _ => (hA i j).mul (hd j).contDiffOn)
  have ht := crZ.nz1 volume hU hw hφ hφc hφU (0, 1)
  have hs := crZ.kVt volume hU hu ajA Q
    hQ hQc (fun i => (hQs i).trans hφU)
  refine ⟨ht.1.add hs.1, ht.2.1.add hs.2.1, ?_⟩
  change (∫ z, fderiv ℝ w z (0, 1) * φ z +
      ∑ i, fderiv ℝ u z (ajA i) * Q i z) =
    -(∫ z, w z * fderiv ℝ φ z (0, 1) +
      u z * ∑ i, fderiv ℝ (Q i) z (ajA i))
  rw [integral_add ht.1 hs.1, integral_add ht.2.1 hs.2.1]
  linarith [ht.2.2, hs.2.2]
end Poincare.Analysis.acI.aq7.Canonical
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
private theorem ad3w {q : l9 n → ℝ}
    (hq : Qh ℝ ∞ q) (hqc : Qf q) : Integrable q := by
  apply (integrableOn_iff_integrable_of_support_subset
    (subset_tsupport q)).mp
  exact hq.continuous.continuousOn.integrableOn_compact hqc.isCompact
private theorem ad3x
    {q : l9 n → ℝ} (hq : Qh ℝ ∞ q) (hqc : Qf q)
    (w : l9 n) :
    Integrable (fun z => fderiv ℝ q z w) := by
  have hq' : Qh ℝ ∞ (fun z => fderiv ℝ q z w) :=
    (hq.fderiv_right (by simp)).clm_apply contDiff_const
  have j7w : Qf (fun z => fderiv ℝ q z w) :=
    hqc.fderiv_apply ℝ w
  apply (integrableOn_iff_integrable_of_support_subset
    (subset_tsupport _)).mp
  exact hq'.continuous.continuousOn.integrableOn_compact j7w.isCompact
theorem ad3y
    {q : l9 n → ℝ} (hq : Qh ℝ ∞ q) (hqc : Qf q)
    (w : l9 n) :
    (∫ z, fderiv ℝ q z w) = 0 := by
  have hqI : Integrable q := ad3w hq hqc
  have hq'I : Integrable (fun z => fderiv ℝ q z w) :=
    ad3x hq hqc w
  have hzero : (fun z => fderiv ℝ (fun _ : l9 n => (1 : ℝ)) z w * q z) =
      (0 : l9 n → ℝ) := by
    funext z
    simp [fderiv_const]
  have k4n : Integrable
      (fun z => fderiv ℝ (fun _ : l9 n => (1 : ℝ)) z w * q z) := by
    have hz : Integrable (fun _ : l9 n => (0 : ℝ)) := by
      exact integrable_zero (l9 n) ℝ (volume : Measure (l9 n))
    rw [hzero]
    exact hz
  have ad3A : Integrable
      (fun z => (1 : ℝ) * fderiv ℝ q z w) := by simpa using hq'I
  have hres := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (l9 n)))
    (f := fun _ : l9 n => (1 : ℝ)) (g := q) (v := w)
    k4n ad3A (by simpa using hqI)
    (fun _ _ => differentiableAt_const (c := (1 : ℝ)))
    (fun z _ => hq.differentiable (by simp) z)
  rw [hzero] at hres
  have hzint : integral (volume : Measure (l9 n)) (0 : l9 n → ℝ) = 0 :=
    MeasureTheory.integral_zero (l9 n) ℝ
  rw [hzint, neg_zero] at hres
  simpa only [one_mul] using hres
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Poincare.Analysis.Sobolev.bgM
open Poincare.Analysis.Sobolev.bgM
section ad3p
variable {F : Type*} [Qb F] [Qs ℝ F] [Qd F]
private theorem ad3q {u : ℕ → F} {v : F} :
    aLL u v ↔ ∀ z : F,
      Tendsto (fun n => inner ℝ (u n) z) atTop (𝓝 (inner ℝ v z)) := by
  constructor
  · intro hu z
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using
      hu ((InnerProductSpace.toDual ℝ F) z)
  · intro hu A
    let z := (InnerProductSpace.toDual ℝ F).symm A
    simpa only [← InnerProductSpace.toDual_symm_apply, real_inner_comm] using hu z
private theorem r9v (u : ℕ → F) (hu : Bornology.IsBounded (range u)) :
    ∃ v : F, ∃ k : ℕ → ℕ, Jd k ∧ aLL (fun n => u (k n)) v := by
  let S : Submodule ℝ F := (Submodule.span ℝ (range u)).topologicalClosure
  have huS (n : ℕ) : u n ∈ S :=
    subset_closure (Submodule.subset_span ⟨n, rfl⟩)
  let uS : ℕ → S := fun n => ⟨u n, huS n⟩
  letI : IsClosed (S : Set F) := Submodule.isClosed_topologicalClosure _
  letI : Qd S := IsClosed.completeSpace_coe
  have hsep : TopologicalSpace.IsSeparable (S : Set F) := by
    rw [show (S : Set F) = closure (Submodule.span ℝ (range u) : Set F) from
      Submodule.topologicalClosure_coe _]
    exact (Set.countable_range u).isSeparable.span.closure
  letI : TopologicalSpace.SeparableSpace S := hsep.separableSpace
  have hb : Bornology.IsBounded (range uS) := by
    rw [Metric.isBounded_range_iff] at hu ⊢
    obtain ⟨B, hB⟩ := hu
    exact ⟨B, fun i j => hB i j⟩
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : S)).mp hb
  let a : ℕ → WeakDual ℝ S := fun n =>
    StrongDual.toWeakDual ((InnerProductSpace.toDual ℝ S) (uS n))
  have ha : ∀ n, a n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 B := by
    intro n
    change dist ((InnerProductSpace.toDual ℝ S) (uS n)) 0 ≤ B
    simpa only [LinearIsometryEquiv.norm_map, Metric.mem_closedBall, dist_zero_right]
      using hB ⟨n, rfl⟩
  obtain ⟨L, -, k, hk, hlim⟩ := (WeakDual.isSeqCompact_closedBall ℝ S 0 B) ha
  let v : S := (InnerProductSpace.toDual ℝ S).symm (WeakDual.toStrongDual L)
  have hv (z : S) : Tendsto (fun n => inner ℝ (uS (k n)) z) atTop
      (𝓝 (inner ℝ v z)) := by
    have hz := tendsto_iff_forall_eval_tendsto_topDualPairing.mp hlim z
    change Tendsto (fun n => ((InnerProductSpace.toDual ℝ S) (uS (k n))) z)
      atTop (𝓝 ((WeakDual.toStrongDual L) z)) at hz
    simpa only [InnerProductSpace.toDual_apply_apply, v,
      InnerProductSpace.toDual_symm_apply] using hz
  refine ⟨v, k, hk, fun A => ?_⟩
  have hw := ad3q.mpr hv (A.comp S.subtypeL)
  simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, uS] using hw
end ad3p
variable {D : Type*} [Qb D] [Qj ℝ D]
  [FiniteDimensional ℝ D] [MeasureSpace D] [Qu D]
  [Measure.IsAddHaarMeasure (volume : Measure D)]
theorem ad3r {s : Set D} (hs : IsOpen s) {u : D → ℝ}
    (hu : Qe ℝ 1 u s) {phi : D → ℝ} (jw : Qh ℝ ∞ phi)
    (hc : Qf phi) (hsub : tsupport phi ⊆ s) (v : D) :
    (∫ x in s, phi x • fderiv ℝ u x v) = -(∫ x in s, fderiv ℝ phi x v • u x) := by
  have hdu : Qi (fun x => fderiv ℝ u x v) s :=
    (hu.continuousOn_fderiv_of_isOpen hs le_rfl).clm_apply continuousOn_const
  have c7M : Qm (fun x => fderiv ℝ phi x v) :=
    (jw.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hleft : Integrable (fun x => phi x • fderiv ℝ u x v) := by
    exact (jw.continuous.continuousOn.smul hdu).continuous_of_tsupport_subset hs
      ((tsupport_smul_subset_left phi _).trans hsub) |>.integrable_of_hasCompactSupport hc.smul_right
  have hright : Integrable (fun x => fderiv ℝ phi x v • u x) := by
    exact (c7M.continuousOn.smul hu.continuousOn).continuous_of_tsupport_subset hs
      ((tsupport_smul_subset_left _ u).trans ((tsupport_fderiv_apply_subset ℝ v).trans hsub))
      |>.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).smul_right
  have hprod : Integrable (fun x => phi x • u x) := by
    exact (jw.continuous.continuousOn.smul hu.continuousOn).continuous_of_tsupport_subset hs
      ((tsupport_smul_subset_left phi u).trans hsub) |>.integrable_of_hasCompactSupport hc.smul_right
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hsub ht)), zero_smul])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport
      (fun ht => hx (hsub (tsupport_fderiv_apply_subset ℝ v ht))), zero_smul])]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    hright hleft hprod
    (fun x _ => jw.differentiable (by norm_num) x)
    (fun x hx => (hu.contDiffAt (hs.mem_nhds (hsub hx))).differentiableAt (by norm_num))
theorem ad3s {s : Set D} (hs : IsOpen s)
    (f : ℕ → D → ℝ) (hf : ∀ n, Qe ℝ 1 (f n) s) (v : D)
    (hU : ∀ n, MemLp (f n) 2 (volume.restrict s))
    (hV : ∀ n, MemLp (fun x => fderiv ℝ (f n) x v) 2 (volume.restrict s))
    {u V : Lp ℝ 2 (volume.restrict s)}
    (hu : aLL (fun n => (hU n).toLp (f n)) u)
    (hv : aLL (fun n => (hV n).toLp (fun x => fderiv ℝ (f n) x v)) V)
    {phi : D → ℝ} (jw : Qh ℝ ∞ phi) (hc : Qf phi)
    (hsub : tsupport phi ⊆ s) :
    (∫ x in s, phi x • V x) = -(∫ x in s, fderiv ℝ phi x v • u x) := by
  have cYv : MemLp phi 2 (volume.restrict s) :=
    jw.continuous.memLp_of_hasCompactSupport hc
  have fKO : MemLp (fun x => fderiv ℝ phi x v) 2 (volume.restrict s) :=
    ((jw.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have hh := h7e hu hv
    (bqv phi cYv) (bqv (fun x => fderiv ℝ phi x v) fKO)
    (fun n => by
      rw [dPN, dPN]
      simpa only [smul_eq_mul] using
        ad3r hs (hf n) jw hc hsub v)
  simpa only [dmu] using hh
theorem r9w {s : Set D} (hs : IsOpen s)
    (f : ℕ → D → ℝ) (hf : ∀ n, Qe ℝ 1 (f n) s)
    {ι : Type*} [Fintype ι] (b : ι → D)
    (hU : ∀ n, MemLp (f n) 2 (volume.restrict s))
    (hV : ∀ n i, MemLp (fun x => fderiv ℝ (f n) x (b i)) 2 (volume.restrict s))
    {A B : ℝ} (hA : ∀ n, ‖(hU n).toLp (f n)‖ ≤ A)
    (hB : ∀ n, (∑ i, ‖(hV n i).toLp (fun x => fderiv ℝ (f n) x (b i))‖ ^ 2) ≤ B) :
    ∃ u : Lp ℝ 2 (volume.restrict s), ∃ V : ι → Lp ℝ 2 (volume.restrict s),
      ∃ k : ℕ → ℕ, Jd k ∧
        aLL (fun n => (hU (k n)).toLp (f (k n))) u ∧
        (∀ i, aLL
          (fun n => (hV (k n) i).toLp (fun x => fderiv ℝ (f (k n)) x (b i))) (V i)) ∧
        (∀ i (phi : D → ℝ), Qh ℝ ∞ phi → Qf phi → tsupport phi ⊆ s →
          (∫ x in s, phi x • V i x) = -(∫ x in s, fderiv ℝ phi x (b i) • u x)) ∧
        (∑ i, ‖V i‖ ^ 2) ≤ liminf
          (fun n => ∑ i, ‖(hV (k n) i).toLp (fun x => fderiv ℝ (f (k n)) x (b i))‖ ^ 2) atTop ∧
        (∑ i, ‖V i‖ ^ 2) ≤ B := by
  let U := fun n => (hU n).toLp (f n)
  have hUb : Bornology.IsBounded (range U) :=
    (Metric.isBounded_iff_subset_closedBall (0 : Lp ℝ 2 (volume.restrict s))).mpr
      ⟨A, by rintro _ ⟨n, rfl⟩; simpa only [Metric.mem_closedBall, dist_zero_right] using hA n⟩
  obtain ⟨u, k0, hk0, hu⟩ := r9v U hUb
  let W : ℕ → PiLp 2 (fun _ : ι => Lp ℝ 2 (volume.restrict s)) := fun n =>
    WithLp.toLp 2 (fun i => (hV (k0 n) i).toLp
      (fun x => fderiv ℝ (f (k0 n)) x (b i)))
  have fvn : ∀ n, ‖W n‖ ^ 2 ≤ B := by
    intro n
    rw [PiLp.norm_sq_eq_of_L2]
    exact hB (k0 n)
  have hWb : Bornology.IsBounded (range W) :=
    (Metric.isBounded_iff_subset_closedBall
      (0 : PiLp 2 (fun _ : ι => Lp ℝ 2 (volume.restrict s)))).mpr
      ⟨Real.sqrt B, by
        rintro _ ⟨n, rfl⟩
        simpa only [Metric.mem_closedBall, dist_zero_right] using
          Real.le_sqrt_of_sq_le (fvn n)⟩
  obtain ⟨V, k1, hk1, hv⟩ := r9v W hWb
  have hu' : aLL (fun n => U (k0 (k1 n))) u :=
    fun L => (hu L).comp hk1.tendsto_atTop
  have hv' (i : ι) : aLL
      (fun n => (hV (k0 (k1 n)) i).toLp
        (fun x => fderiv ℝ (f (k0 (k1 n))) x (b i))) (V i) := by
    intro L
    exact hv (L.comp (PiLp.proj 2 (fun _ : ι => Lp ℝ 2 (volume.restrict s)) i))
  have hls := r9x hv (fun n => fvn (k1 n))
  simp only [PiLp.norm_sq_eq_of_L2] at hls
  refine ⟨u, fun i => V i, k0 ∘ k1, hk0.comp hk1, hu', hv', ?_, hls, ?_⟩
  · intro i phi jw hc hsub
    exact ad3s hs
      (fun n => f (k0 (k1 n))) (fun n => hf _) (b i)
      (fun n => hU _) (fun n => hV _ i) hu' (hv' i) jw hc hsub
  · apply hls.trans
    apply liminf_le_of_le (isBoundedUnder_of_eventually_ge
      (Eventually.of_forall (fun n => Finset.sum_nonneg (fun i _ => sq_nonneg _))))
    intro a ha
    obtain ⟨n, hn⟩ := ha.exists
    exact hn.trans (hB (k0 (k1 n)))
variable {n : ℕ}
local instance : Measure.IsAddHaarMeasure (volume : Measure (l9 n)) := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
theorem ad3t
    {s : Set (l9 n)} (hs : IsOpen s) [IsFiniteMeasure (volume.restrict s)]
    {f : l9 n → ℝ} (hf : MemLp f 2 (volume.restrict s))
    (u : ℕ → l9 n → ℝ) (hu : ∀ m, Qe ℝ 1 (u m) s)
    {ι : Type*} [Fintype ι] (b : ι → l9 n)
    (hU : ∀ m, MemLp (u m) 2 (volume.restrict s))
    (hV : ∀ m i, MemLp
      (fun z => fderiv ℝ (u m) z (b i)) 2 (volume.restrict s))
    (hlim : Jg u f atTop s)
    {B : ℝ} (hB : ∀ m, (∑ i, ‖(hV m i).toLp
      (fun z => fderiv ℝ (u m) z (b i))‖ ^ 2) ≤ B) :
    ∃ V : ι → Lp ℝ 2 (volume.restrict s), ∃ k : ℕ → ℕ, Jd k ∧
      (∀ i, aLL
        (fun m => (hV (k m) i).toLp
          (fun z => fderiv ℝ (u (k m)) z (b i))) (V i)) ∧
      (∀ i (phi : l9 n → ℝ), Qh ℝ ∞ phi → Qf phi →
        tsupport phi ⊆ s →
        (∫ z in s, phi z • V i z) =
          -(∫ z in s, fderiv ℝ phi z (b i) • f z)) ∧
      (∑ i, ‖V i‖ ^ 2) ≤ B := by
  have awx := nVZ hs.measurableSet hU hf hlim
  obtain ⟨A, hA⟩ :=
    (Metric.isBounded_range_of_tendsto _ awx).exists_norm_le
  obtain ⟨u₀, V, k, hk, hu₀, hVv, hdist, _, zQ⟩ :=
    r9w hs u hu b hU hV
      (fun m => hA _ (mem_range_self m)) hB
  have nAc : u₀ = hf.toLp f :=
    jis (awx.comp hk.tendsto_atTop) hu₀
  refine ⟨V, k, hk, hVv, ?_, zQ⟩
  intro i phi jw hc hsub
  rw [hdist i phi jw hc hsub, nAc]
  congr 1
  exact integral_congr_ae (hf.coeFn_toLp.mono fun z hz =>
    congrArg (fun y => fderiv ℝ phi z (b i) • y) hz)
end Poincare.Analysis.acI.aq7.Interior
end
end
section
set_option autoImplicit true
open Set Metric
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ}
private theorem ad2R (C : Coefficients n)
    {K : Set (l9 n)} (hK : Qt K)
    (hC : ∀ i j, Qi (C.principal i j) K)
    (hpos : ∀ z ∈ K, ∀ ξ : Euclid n, ξ ≠ 0 →
      0 < ∑ i, ∑ j, C.principal i j z * ξ i * ξ j) :
    C.elq K := by
  let Q : l9 n × Euclid n → ℝ :=
    fun z => ∑ i, ∑ j, C.principal i j z.1 * z.2 i * z.2 j
  let S := sphere (0 : Euclid n) 1
  have hKS : Qt (K ×ˢ S) := hK.prod (isCompact_sphere 0 1)
  have hQ : Qi Q (K ×ˢ S) := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    have hc : Qi (fun z : l9 n × Euclid n => C.principal i j z.1)
        (K ×ˢ S) :=
      (hC i j).comp continuous_fst.continuousOn (fun _ hz => hz.1)
    exact (hc.mul (by fun_prop)).mul (by fun_prop)
  obtain ⟨κ, hκ, hmin⟩ := hKS.exists_forall_le' hQ (a := 0) (by
    intro z hz
    apply hpos z.1 hz.1 z.2
    have hn : ‖z.2‖ = 1 := mem_sphere_zero_iff_norm.mp hz.2
    intro heq
    simp [heq] at hn)
  refine ⟨κ, hκ, ?_⟩
  intro z hz ξ
  by_cases hξ : ξ = 0
  · simp [hξ]
  · let η := ‖ξ‖⁻¹ • ξ
    have hη : η ∈ S := mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hξ)
    have jg : ‖ξ‖ • η = ξ := by
      dsimp [η]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), one_smul]
    have hhom (c : ℝ) (v : Euclid n) : Q (z, c • v) = c ^ 2 * Q (z, v) := by
      simp only [Q, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hbound := mul_le_mul_of_nonneg_left (hmin (z, η) ⟨hz, hη⟩) (sq_nonneg ‖ξ‖)
    rw [← hhom, jg] at hbound
    simpa only [Q, mul_comm] using hbound
theorem ad2O {n : ℕ} {U : Set (l9 n)}
    (hU : IsOpen U) (C : Coefficients n) (hC : C.bv3 U)
    (hpos : ∀ z ∈ U, ∀ ξ : Euclid n, ξ ≠ 0 →
      0 < ∑ i, ∑ j, C.principal i j z * ξ i * ξ j)
    {z : l9 n} (hz : z ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall z r ⊆ U ∧
      C.elq (Metric.closedBall z r) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  have hclosed : closedBall z (r / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  refine ⟨r / 2, half_pos hr, hclosed, ?_⟩
  exact ad2R C (isCompact_closedBall z (r / 2))
    (fun i j => (hC.1 i j).continuousOn.mono hclosed)
    (fun y hy => hpos y (hclosed hy))
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise
namespace Poincare.Analysis.Sobolev
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
lemma seX
    {η : E → ℝ} (bKA : Qm η) (beN : Qf η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖η y‖ ≤ C := by
  rcases bKA.bounded_above_of_compact_support beN with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
  exact (hC y).trans (le_max_left _ _)
omit [NeZero d] in
lemma sew
    {η : E → ℝ} (eGb : Qh ℝ 1 η) (beN : Qf η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, ‖η x - η y‖ ≤ L * ‖x - y‖ := by
  have dLs : Continuous (fderiv ℝ η) := eGb.continuous_fderiv (by simp)
  have aetL : Qf (fderiv ℝ η) := beN.fderiv ℝ
  rcases dLs.bounded_above_of_compact_support aetL with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, fun x y => ?_⟩
  have aq1 : ∀ z, ‖fderiv ℝ η z‖ ≤ max C 0 := fun z =>
    (hC z).trans (le_max_left _ _)
  have aetM : ∀ z, ‖fderiv ℝ η z‖₊ ≤
      NNReal.mk (max C 0) (le_max_right _ _) := by
    intro z
    change ‖fderiv ℝ η z‖ ≤ max C 0
    exact aq1 z
  have zO : Qq (NNReal.mk (max C 0) (le_max_right _ _)) η :=
    lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (eGb.differentiable (by norm_cast)) aetM
  have hdist : dist (η x) (η y) ≤ max C 0 * dist x y := by
    have := zO.dist_le_mul x y
    change dist (η x) (η y) ≤ max C 0 * dist x y at this
    exact this
  rw [show ‖η x - η y‖ = dist (η x) (η y) from (Real.dist_eq _ _).symm,
    show ‖x - y‖ = dist x y from (dist_eq_norm _ _).symm]
  exact hdist
omit [NeZero d] in
private lemma seY (z : E) :
    MeasurePreserving (fun t : E => z - t) volume volume := by
  have h_neg : MeasurePreserving (fun t : E => -t) volume volume :=
    Measure.measurePreserving_neg volume
  have nFi : MeasurePreserving (fun t : E => z + t) volume volume :=
    measurePreserving_add_left volume z
  have heq : (fun t : E => z - t) = (fun t : E => z + (-t)) := by
    funext t; rw [sub_eq_add_neg]
  rw [heq]
  exact nFi.comp h_neg
omit [NeZero d] in
theorem aetN
    {f η : E → ℝ}
    (hf_int : Integrable f volume)
    (nFo : AEStronglyMeasurable η volume)
    {M : ℝ} (nFp : ∀ y, ‖η y‖ ≤ M) (x : E) :
    ‖(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x‖ ≤
      M * ∫ t, ‖f t‖ ∂volume := by
  classical
  have nFq :
      AEStronglyMeasurable (fun t : E => η (x - t)) volume :=
    nFo.comp_measurePreserving (seY (d := d) x)
  have hpt : ∀ t : E, ‖f t • η (x - t)‖ ≤ M * ‖f t‖ := by
    intro t
    rw [norm_smul, mul_comm M ‖f t‖]
    exact mul_le_mul_of_nonneg_left (nFp _) (norm_nonneg _)
  have fBe :
      Integrable (fun t : E => f t • η (x - t)) volume := by
    refine Integrable.mono' (g := fun t => M * ‖f t‖) ?_ ?_ ?_
    · exact hf_int.norm.const_mul M
    · exact hf_int.aestronglyMeasurable.smul nFq
    · filter_upwards with t
      exact hpt t
  have kCY :
      (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x =
        ∫ t, f t • η (x - t) ∂volume := by
    simp [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply]
  rw [kCY]
  refine (norm_integral_le_integral_norm _).trans ?_
  have nFr :
      ∫ t, ‖f t • η (x - t)‖ ∂volume ≤
        ∫ t, M * ‖f t‖ ∂volume := by
    refine integral_mono_ae fBe.norm
      (hf_int.norm.const_mul M) ?_
    filter_upwards with t using hpt t
  refine nFr.trans ?_
  rw [integral_const_mul]
omit [NeZero d] in
theorem aetO
    {f η : E → ℝ}
    (hf_int : Integrable f volume)
    (bKA : Qm η) (beN : Qf η)
    {L : ℝ}
    (aetP : ∀ x y, ‖η x - η y‖ ≤ L * ‖x - y‖) (x y : E) :
    ‖(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x -
      (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) y‖ ≤
      L * (∫ t, ‖f t‖ ∂volume) * ‖x - y‖ := by
  classical
  rcases seX (d := d)
      bKA beN with ⟨M, aRD, nFp⟩
  have nFo : AEStronglyMeasurable η volume := bKA.aestronglyMeasurable
  have nFq : ∀ z : E,
      AEStronglyMeasurable (fun t : E => η (z - t)) volume := fun z =>
    nFo.comp_measurePreserving (seY (d := d) z)
  have fBe : ∀ z : E,
      Integrable (fun t : E => f t • η (z - t)) volume := by
    intro z
    refine Integrable.mono' (g := fun t => M * ‖f t‖) ?_ ?_ ?_
    · exact hf_int.norm.const_mul M
    · exact hf_int.aestronglyMeasurable.smul (nFq z)
    · filter_upwards with t
      have : ‖f t • η (z - t)‖ ≤ M * ‖f t‖ := by
        rw [norm_smul, mul_comm M ‖f t‖]
        exact mul_le_mul_of_nonneg_left (nFp _) (norm_nonneg _)
      exact this
  have kCY : ∀ z : E,
      (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) z =
        ∫ t, f t • η (z - t) ∂volume := by
    intro z
    simp [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply]
  rw [kCY x, kCY y, ← integral_sub (fBe x) (fBe y)]
  have hpt : ∀ t : E,
      ‖f t • η (x - t) - f t • η (y - t)‖ ≤ L * ‖x - y‖ * ‖f t‖ := by
    intro t
    rw [show f t • η (x - t) - f t • η (y - t) =
      f t • (η (x - t) - η (y - t)) from by rw [smul_sub]]
    rw [norm_smul]
    have h1 : ‖η (x - t) - η (y - t)‖ ≤ L * ‖(x - t) - (y - t)‖ :=
      aetP (x - t) (y - t)
    have hxy : (x - t) - (y - t) = x - y := by abel
    rw [hxy] at h1
    calc
      ‖f t‖ * ‖η (x - t) - η (y - t)‖ ≤ ‖f t‖ * (L * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = L * ‖x - y‖ * ‖f t‖ := by ring
  have aetQ :
      Integrable (fun t : E =>
        f t • η (x - t) - f t • η (y - t)) volume :=
    (fBe x).sub (fBe y)
  refine (norm_integral_le_integral_norm _).trans ?_
  have nFr :
      ∫ t, ‖f t • η (x - t) - f t • η (y - t)‖ ∂volume ≤
        ∫ t, L * ‖x - y‖ * ‖f t‖ ∂volume := by
    refine integral_mono_ae aetQ.norm
      (hf_int.norm.const_mul (L * ‖x - y‖)) ?_
    filter_upwards with t using hpt t
  refine nFr.trans ?_
  rw [integral_const_mul]
  rw [mul_assoc L ‖x - y‖ _, mul_comm ‖x - y‖ _, ← mul_assoc]
end Poincare.Analysis.Sobolev
end
end
section
noncomputable section
open Set Filter Topology
open Poincare.GromovHausdorff
namespace Poincare.Alexandrov
theorem nPf
    {X : ℕ → aIy} {Y : aIy}
    (h : cOf X Y) :
    ∃ f : ∀ j, Y.carrier → (X j).carrier,
      ∀ x y, Tendsto (fun j => dist (f j x) (f j y)) atTop (𝓝 (dist x y)) := by
  classical
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  choose R hR using fun j => gln (X j) Y (hε j)
  choose f hf using fun j y =>
    e87 (R j) (hR j) y
  refine ⟨f, fun x y => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hδ : Tendsto (fun j => cOg (X j) Y + ε j) atTop (𝓝 0) := by
    simpa only [add_zero] using h.2.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
    (show Tendsto (fun j => 2 * (cOg (X j) Y + ε j)) atTop (𝓝 0) by
      simpa using hδ.const_mul 2)
  rw [← (R j).bgE.dist_eq, ← (R j).beU.dist_eq]
  exact (dist_dist_dist_le _ _ _ _).trans (by linarith [hf j x, hf j y])
theorem szR
    {ι : Type*} [Finite ι] {X : ℕ → Type*} [∀ j, Qx (X j)]
    {Y : Type*} [Qx Y] {q : ι → Y} {f : ∀ j, ι → X j}
    (hq : Function.Injective q)
    (hf : ∀ a b, Tendsto (fun j => dist (f j a) (f j b)) atTop (𝓝 (dist (q a) (q b)))) :
    ∀ᶠ j in atTop, Function.Injective (f j) := by
  have hpair (a b : ι) : ∀ᶠ j in atTop, f j a = f j b → a = b := by
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall (fun _ _ => hab)
    · have hpos : 0 < dist (q a) (q b) := dist_pos.mpr (hq.ne hab)
      filter_upwards [(hf a b).eventually_const_lt hpos] with j hj heq
      simp [heq] at hj
  simpa only [Function.Injective, Filter.eventually_all] using
    (Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr (hpair a))
end Poincare.Alexandrov
end
end
section
open Set
namespace Poincare.Alexandrov
def bEv {X : Type*} [Qx X]
    (θ : ℝ) (p : X) (k : ℕ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ R : ℝ, 0 < R ∧ R < ρ ∧
    ∃ q : Fin k → X, (∀ i, dist p (q i) = R) ∧
      ∀ i l : Fin k, i ≠ l →
        θ < aLG (dist p (q i)) (dist p (q l)) (dist (q i) (q l))
noncomputable def cX4 {X : Type*} [Qx X]
    (θ : ℝ) (p : X) : ℕ := sSup {k | bEv θ p k}
noncomputable def cF0 (X : Type*) [Qx X]
    (θ : ℝ) : ℕ := sInf (Set.range (cX4 (X := X) θ))
theorem sAm {X : Type*} [Qx X] (θ : ℝ) (p : X) :
    bEv θ p 0 := by
  intro ρ hρ
  refine ⟨ρ / 2, half_pos hρ, half_lt_self hρ, Fin.elim0, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
theorem bEv.mono {X : Type*} [Qx X]
    {θ : ℝ} {p : X} {k l : ℕ} (hk : bEv θ p k) (hlk : l ≤ k) :
    bEv θ p l := by
  intro ρ hρ
  obtain ⟨R, hR, hRρ, q, hq, hangle⟩ := hk ρ hρ
  refine ⟨R, hR, hRρ, q ∘ Fin.castLE hlk, fun i => hq _, ?_⟩
  intro i j hij
  exact hangle _ _ (fun heq => hij (Fin.castLE_injective hlk heq))
theorem bEv.nPn
    {X : Type*} [Qx X] {θ : ℝ} {N k : ℕ} {p : X}
    (hk : bEv θ p k)
    (azd : bdk X θ N) : k ≤ N := by
  obtain ⟨R, hR, _, q, hq, hangle⟩ := hk 1 zero_lt_one
  apply azd k p q ?_ hangle
  intro i heq
  have hz := hq i
  rw [heq, dist_self] at hz
  exact (ne_of_gt hR) hz.symm
theorem gkT
    {X : Type*} [Qx X] {θ : ℝ} {N : ℕ}
    (azd : bdk X θ N) (p : X) :
    bEv θ p (cX4 θ p) ∧
      cX4 θ p ≤ N ∧
      ∀ k : ℕ, bEv θ p k ↔ k ≤ cX4 θ p := by
  have hnonempty : {k | bEv θ p k}.Nonempty :=
    ⟨0, sAm θ p⟩
  have hbounded : BddAbove {k | bEv θ p k} :=
    ⟨N, fun _ hk => hk.nPn azd⟩
  have cka : bEv θ p (cX4 θ p) :=
    Nat.sSup_mem hnonempty hbounded
  refine ⟨cka, cka.nPn azd, ?_⟩
  intro k
  exact ⟨fun hk => le_csSup hbounded hk, fun hk => cka.mono hk⟩
theorem jeD
    {X : Type*} [Qx X] [Nonempty X] {θ : ℝ} {N : ℕ}
    (azd : bdk X θ N) :
    (∃ p : X, cX4 θ p = cF0 X θ) ∧
      (∀ p : X, cF0 X θ ≤ cX4 θ p) ∧
      cF0 X θ ≤ N := by
  have cka : ∃ p : X, cX4 θ p = cF0 X θ :=
    Nat.sInf_mem (Set.range_nonempty (cX4 (X := X) θ))
  have hle (p : X) : cF0 X θ ≤ cX4 θ p :=
    Nat.sInf_le (Set.mem_range_self p)
  obtain ⟨p, hp⟩ := cka
  refine ⟨⟨p, hp⟩, hle, ?_⟩
  rw [← hp]
  exact (gkT azd p).2.1
end Poincare.Alexandrov
end
section
open Set MeasureTheory
namespace Poincare.apI
lemma sqT
    {A : ℝ → ℝ} {t α : ℝ} {m : ℕ} (ht : 0 < t)
    (hm : 2 ≤ m) (hA : A t ≤ α * t ^ m) :
    A t * (α / t) ^ 2 ≤ α ^ 3 * t ^ (m - 2) := by
  calc
    A t * (α / t) ^ 2 ≤ (α * t ^ m) * (α / t) ^ 2 :=
      mul_le_mul_of_nonneg_right hA (sq_nonneg _)
    _ = α ^ 3 * t ^ (m - 2) := by
      have heq : m = (m - 2) + 2 := by omega
      conv_lhs => rw [heq, pow_add]
      field_simp
lemma sqU
    {A : ℝ → ℝ} {a b α : ℝ} {m : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hm : 2 ≤ m) (hα : 0 ≤ α)
    (hc : Qi A (Icc a b))
    (hA : ∀ t ∈ Icc a b, A t ≤ α * t ^ m) :
    (∫ t in a..b, A t * (α / t) ^ 2) ≤ α ^ 3 * b ^ (m - 2) * (b - a) := by
  have hi : Qw (fun t => A t * (α / t) ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hc.mul ((continuousOn_const.div continuousOn_id
      (fun t ht => (ha.trans_le ht.1).ne')).pow 2)
  have h := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
    (fun t ht => (sqT (ha.trans_le ht.1) hm (hA t ht)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.trans_le ht.1).le ht.2 _)
        (pow_nonneg hα 3)))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)] using h
lemma nMx
    {A : ℝ → ℝ} {t α : ℝ} {m : ℕ} (ht : 0 < t)
    (hm : 1 ≤ m) (hα : 0 ≤ α) (hA : A t ≤ α * t ^ m) :
    A t * (α / t) ≤ α ^ 2 * t ^ (m - 1) := by
  calc
    A t * (α / t) ≤ (α * t ^ m) * (α / t) :=
      mul_le_mul_of_nonneg_right hA (div_nonneg hα ht.le)
    _ = α ^ 2 * t ^ (m - 1) := by
      have heq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [heq, pow_add, pow_one]
      field_simp
lemma sqV
    {A : ℝ → ℝ} {a b α : ℝ} {m : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hm : 1 ≤ m) (hα : 0 ≤ α)
    (hc : Qi A (Icc a b))
    (hd : DifferentiableOn ℝ A (Ioo a b))
    (hi : Qw (deriv A) volume a b)
    (hA : ∀ t ∈ Icc a b, 0 ≤ A t) (hleft : A a ≤ α * a ^ m) :
    -(∫ t in a..b, deriv A t * (α / t)) ≤ α ^ 2 * b ^ (m - 1) := by
  calc
    -(∫ t in a..b, deriv A t * (α / t)) ≤ A a * (α / a) :=
      sqD ha hab hα hc hd hi hA
    _ ≤ α ^ 2 * a ^ (m - 1) := nMx ha hm hα hleft
    _ ≤ α ^ 2 * b ^ (m - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab _) (sq_nonneg α)
lemma sqW
    {A : ℝ → ℝ} {a b α : ℝ} {m : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hm : 2 ≤ m) (hα : 0 ≤ α)
    (hc : Qi A (Icc a b))
    (hd : DifferentiableOn ℝ A (Ioo a b))
    (hi : Qw (deriv A) volume a b)
    (hA : ∀ t ∈ Icc a b, 0 ≤ A t ∧ A t ≤ α * t ^ m) :
    m * (1 + α) * (∫ t in a..b, A t * (α / t) ^ 2) -
      (∫ t in a..b, deriv A t * (α / t)) ≤
        (m * (1 + α) * α ^ 3 + α ^ 2) * b ^ (m - 1) := by
  have aeW := sqU ha hab hm hα hc
    (fun t ht => (hA t ht).2)
  have hderiv := sqV ha hab (by omega : 1 ≤ m)
    hα hc hd hi (fun t ht => (hA t ht).1) (hA a ⟨le_rfl, hab⟩).2
  have jg : b ^ (m - 2) * (b - a) ≤ b ^ (m - 1) := by
    have heq : m - 1 = (m - 2) + 1 := by omega
    rw [heq, pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (ha.trans_le hab).le _)
  have fCv : (∫ t in a..b, A t * (α / t) ^ 2) ≤ α ^ 3 * b ^ (m - 1) :=
    aeW.trans (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left jg (pow_nonneg hα 3))
  have hcoef : 0 ≤ (m : ℝ) * (1 + α) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left fCv hcoef
  nlinarith only [hmul, hderiv]
lemma sqX
    {A : ℝ → ℝ} {b α T S : ℝ} {m : ℕ}
    (hb : 0 < b) (hm : 1 ≤ m)
    (hc : Qi A (Icc b (3 * b / 2)))
    (hd : DifferentiableOn ℝ A (Ioo b (3 * b / 2)))
    (hleft : A b ≤ α * b ^ m) (hright : 0 ≤ A (3 * b / 2))
    (hS : ∀ t ∈ Ioo b (3 * b / 2), S ≤ T - deriv A t) :
    S ≤ T + 2 * α * b ^ (m - 1) := by
  obtain ⟨t, ht, hderiv⟩ := Poincare.Analysis.sqY
    hb hm hc hd hleft hright
  linarith [hS t ht]
end Poincare.apI
end
section
open Set MeasureTheory
open scoped BigOperators
namespace Poincare.apI
theorem ssw
    {A B r₀ q d : ℝ} (hA : 0 < A) (hB : 0 < B) (hr₀ : 0 < r₀)
    (hq : 0 < q) (hq1 : q < 1) (o8 : A < B * q)
    (hd : 0 < d) (hdB : d < B * r₀) :
    ∃ j : ℕ, A * (r₀ * q ^ j) < d ∧ d < B * (r₀ * q ^ j) := by
  by_cases abo : A * r₀ < d
  · exact ⟨0, by simpa only [pow_zero, mul_one] using abo,
      by simpa only [pow_zero, mul_one] using hdB⟩
  have hratio : A / B < q := (div_lt_iff₀ hB).mpr (by linarith only [o8])
  have ssx : d / (B * r₀) < d / (A * r₀) * q := by
    calc
      d / (B * r₀) = d / (A * r₀) * (A / B) := by field_simp
      _ < _ := mul_lt_mul_of_pos_left hratio (div_pos hd (mul_pos hA hr₀))
  obtain ⟨j, hj, hj'⟩ := exists_pow_btwn_of_lt_mul ssx
    (div_pos hd (mul_pos hA hr₀))
    ((div_le_one (mul_pos hA hr₀)).mpr (le_of_not_gt abo)) hq hq1
  have hlo := (lt_div_iff₀ (mul_pos hA hr₀)).mp hj'
  have hhi := (div_lt_iff₀ (mul_pos hB hr₀)).mp hj
  exact ⟨j, by nlinarith only [hlo], by nlinarith only [hhi]⟩
theorem nMX
    {X : Type*} [Qx X] {K : Set X} (hK : Qt K) (p : X)
    {A B r₀ q : ℝ} (hA : 0 < A) (hB : 0 < B) (hr₀ : 0 < r₀)
    (hq : 0 < q) (hq1 : q < 1) (o8 : A < B * q)
    (hsub : K ⊆ {x | 0 < dist p x ∧ dist p x < B * r₀}) :
    ∃ F : Finset ℕ, K ⊆ ⋃ j ∈ F,
      {x | A * (r₀ * q ^ j) < dist p x ∧ dist p x < B * (r₀ * q ^ j)} := by
  apply hK.elim_finite_subcover
    (fun j => {x | A * (r₀ * q ^ j) < dist p x ∧ dist p x < B * (r₀ * q ^ j)})
  · intro j
    exact (isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
      (isOpen_lt (continuous_const.dist continuous_id) continuous_const)
  · intro x hx
    obtain ⟨j, hj⟩ := ssw hA hB hr₀ hq hq1 o8
      (hsub hx).1 (hsub hx).2
    exact mem_iUnion.mpr ⟨j, hj⟩
theorem ssy
    {X : Type*} [Qx X] [Qk X] [Qu X]
    {μ : Measure X} {K : Set X} (hK : Qt K) (p : X)
    {A B r₀ q C : ℝ} {m : ℕ} (hA : 0 < A) (hB : 0 < B) (hr₀ : 0 < r₀)
    (hq : 0 < q) (hq1 : q < 1) (o8 : A < B * q) (hC : 0 ≤ C) (hm : 1 ≤ m)
    {h : X → ℝ} (hhn : ∀ x, 0 ≤ h x) (hKi : IntegrableOn h K μ)
    (hsub : K ⊆ {x | 0 < dist p x ∧ dist p x < B * r₀})
    (hi : ∀ j : ℕ, IntegrableOn h
      {x | A * (r₀ * q ^ j) < dist p x ∧ dist p x < B * (r₀ * q ^ j)} μ)
    (hbound : ∀ j : ℕ,
      (∫ x in {x | A * (r₀ * q ^ j) < dist p x ∧ dist p x < B * (r₀ * q ^ j)},
        h x ∂μ) ≤ C * (r₀ * q ^ j) ^ m) :
    (∫ x in K, h x ∂μ) ≤ C * r₀ ^ m / (1 - q ^ m) := by
  classical
  obtain ⟨F, hcover⟩ := nMX
    hK p hA hB hr₀ hq hq1 o8 hsub
  let U := fun j : ℕ =>
    {x | A * (r₀ * q ^ j) < dist p x ∧ dist p x < B * (r₀ * q ^ j)}
  have hU (j : ℕ) : Qr (U j) :=
    ((isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
      (isOpen_lt (continuous_const.dist continuous_id) continuous_const)).measurableSet
  have kGH := fCG hK.isClosed.measurableSet F U
    (fun j _ => hU j) hhn hKi (fun j _ => hi j) hcover
  have hpow : |q ^ m| < 1 := by
    rw [abs_of_nonneg (pow_nonneg hq.le _)]
    exact pow_lt_one₀ hq.le hq1 (by omega)
  have hsum := (summable_geometric_of_abs_lt_one hpow).sum_le_tsum F
    (fun j _ => pow_nonneg (pow_nonneg hq.le m) j)
  rw [tsum_geometric_of_abs_lt_one hpow] at hsum
  calc
    (∫ x in K, h x ∂μ) ≤ ∑ j ∈ F, ∫ x in U j, h x ∂μ := kGH
    _ ≤ ∑ j ∈ F, C * (r₀ * q ^ j) ^ m := Finset.sum_le_sum (fun j _ => hbound j)
    _ = C * r₀ ^ m * ∑ j ∈ F, (q ^ m) ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow, ← pow_mul, Nat.mul_comm j m, pow_mul]
      ring
    _ ≤ C * r₀ ^ m * (1 - q ^ m)⁻¹ :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hC (pow_nonneg hr₀.le _))
    _ = C * r₀ ^ m / (1 - q ^ m) := by rw [div_eq_mul_inv]
theorem ssz
    {X : Type*} [Qx X] [Qk X] [Qu X]
    {μ : Measure X} {K : Set X} (hK : Qt K) (p : X)
    {A B r₀ q C s : ℝ} {m : ℕ} (hA : 0 < A) (hB : 0 < B) (hr₀ : 0 < r₀)
    (hq : 0 < q) (hq1 : q < 1) (o8 : A < B * q) (hC : 0 ≤ C) (hm : 1 ≤ m)
    (hs : 0 ≤ s) {h : X → ℝ} (hhn : ∀ x, 0 ≤ h x) (hKi : IntegrableOn h K μ)
    (hsub : K ⊆ {x | B * s < dist p x ∧ dist p x < B * r₀})
    (hi : ∀ j : ℕ, IntegrableOn h
      {x | A * (r₀ * q ^ j) < dist p x ∧ dist p x < B * (r₀ * q ^ j)} μ)
    (hbound : ∀ j : ℕ, s ≤ r₀ * q ^ j →
      (∫ x in {x | A * (r₀ * q ^ j) < dist p x ∧ dist p x < B * (r₀ * q ^ j)},
        h x ∂μ) ≤ C * (r₀ * q ^ j) ^ m) :
    (∫ x in K, h x ∂μ) ≤ C * r₀ ^ m / (1 - q ^ m) := by
  classical
  have hKm : Qr K := hK.isClosed.measurableSet
  have hIi : Integrable (K.indicator h) μ := (integrable_indicator_iff hKm).mpr hKi
  have kGI (x : X) : 0 ≤ K.indicator h x := indicator_nonneg (fun y _ => hhn y) x
  have djC (j : ℕ) :
      (∫ x in {x | A * (r₀ * q ^ j) < dist p x ∧ dist p x < B * (r₀ * q ^ j)},
        K.indicator h x ∂μ) ≤ C * (r₀ * q ^ j) ^ m := by
    by_cases hj : s ≤ r₀ * q ^ j
    · apply (integral_mono hIi.integrableOn (hi j) ?_).trans (hbound j hj)
      intro x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        exact hhn x
    · have hzero : ∀ x ∈ {x | A * (r₀ * q ^ j) < dist p x ∧
          dist p x < B * (r₀ * q ^ j)}, K.indicator h x = 0 := by
        intro x hx
        apply indicator_of_notMem
        intro hxK
        have hlo := (hsub hxK).1
        have hhi := hx.2
        have hmul := mul_lt_mul_of_pos_left (lt_of_not_ge hj) hB
        linarith
      have hUm : Qr {x | A * (r₀ * q ^ j) < dist p x ∧
          dist p x < B * (r₀ * q ^ j)} :=
        ((isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
          (isOpen_lt (continuous_const.dist continuous_id) continuous_const)).measurableSet
      rw [setIntegral_congr_fun hUm hzero, integral_zero]
      exact mul_nonneg hC (pow_nonneg (mul_nonneg hr₀.le (pow_nonneg hq.le _)) _)
  have aq1 := ssy hK p hA hB hr₀ hq hq1 o8
    hC hm kGI hIi.integrableOn
    (fun x hx => ⟨(mul_nonneg hB.le hs).trans_lt (hsub hx).1, (hsub hx).2⟩)
    (fun _ => hIi.integrableOn) djC
  rw [setIntegral_indicator hKm] at aq1
  simpa only [inter_self] using aq1
end Poincare.apI
end
section
open Set Filter MeasureTheory
namespace Poincare.apI
theorem sst
    {X : ℕ → Type*} [∀ j, Qk (X j)] {ι : Type*} [Fintype ι]
    (μ : ∀ j, Measure (X j)) (U : ∀ j, Set (X j)) (V : ∀ j, ι → Set (X j))
    (h : ∀ j, X j → ℝ) (hU : ∀ j, Qr (U j))
    (hV : ∀ j i, Qr (V j i)) (hhn : ∀ j x, 0 ≤ h j x)
    (hUi : ∀ j, IntegrableOn (h j) (U j) (μ j))
    (hVi : ∀ j i, IntegrableOn (h j) (V j i) (μ j))
    (d : ℕ → ℝ) (hd : ∀ j, 0 < d j)
    (w : ℕ → ι → ℝ) (hw : ∀ j i, 0 < w j i) (hwd : ∀ j i, w j i ≤ d j)
    (C : ℝ) (abY : ∀ j, (∫ x in U j \ ⋃ i, V j i, h j x ∂μ j) ≤ C * d j)
    (abo : ∀ B : ℝ, ∃ j, B < (∫ x in U j, h j x ∂μ j) / d j) :
    ∃ i : ι, ∃ phi : ℕ → ℕ, Jd phi ∧
      Tendsto (fun j => (∫ x in V (phi j) i, h (phi j) x ∂μ (phi j)) /
        w (phi j) i) atTop atTop := by
  obtain ⟨i, phi, jw, hdiv⟩ := nMW
    μ U V (fun j x => h j x / d j) hU hV
    (fun j x => div_nonneg (hhn j x) (hd j).le)
    (fun j => (hUi j).div_const (d j))
    (fun j i => (hVi j i).div_const (d j)) C
    (by
      intro j
      rw [integral_div]
      exact (div_le_iff₀ (hd j)).mpr (abY j))
    (by simpa only [integral_div] using abo)
  simp only [integral_div] at hdiv
  refine ⟨i, phi, jw, tendsto_atTop_mono (fun j => ?_) hdiv⟩
  exact div_le_div_of_nonneg_left (integral_nonneg (fun x => hhn (phi j) x))
    (hw (phi j) i) (hwd (phi j) i)
end Poincare.apI
end
section
set_option autoImplicit true
open Set MeasureTheory
open scoped BigOperators
namespace Poincare.apI
theorem nNt
    {X ι : Type*} [Qk X] {μ : Measure X}
    {E W : Set X} (hE : Qr E) (S : Finset ι)
    (U V : ι → Set X) (hU : ∀ i ∈ S, Qr (U i))
    {R K : X → ℝ} (hR : ∀ x, 0 ≤ R x) (hK : ∀ x, 0 ≤ K x)
    (hRi : IntegrableOn R E μ)
    (hUi : ∀ i ∈ S, IntegrableOn R (U i) μ)
    (hKi : IntegrableOn K W μ)
    (hcover : E ⊆ ⋃ i ∈ S, U i)
    (hVW : ∀ i ∈ S, V i ⊆ W)
    {B a : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i ∈ S, (∫ x in U i, R x ∂μ) ≤
      B * (a + ∫ x in V i, K x ∂μ)) :
    (∫ x in E, R x ∂μ) ≤ (S.card : ℝ) * B *
      (a + ∫ x in W, K x ∂μ) := by
  classical
  calc
    _ ≤ ∑ i ∈ S, ∫ x in U i, R x ∂μ :=
      fCG hE S U hU hR hRi hUi hcover
    _ ≤ ∑ _i ∈ S, B * (a + ∫ x in W, K x ∂μ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (hbound i hi).trans
      apply mul_le_mul_of_nonneg_left _ hB
      apply add_le_add_right
      exact setIntegral_mono_set hKi (Filter.Eventually.of_forall hK)
        (Filter.Eventually.of_forall (hVW i hi))
    _ = _ := by simp [nsmul_eq_mul]; ring
end Poincare.apI
end
section
set_option autoImplicit true
open scoped BigOperators Matrix
namespace Poincare.Geometry.avP.Operator
variable {E : Type*} [Qb E] [Qs ℝ E]
private theorem jfq (b : Qz (Fin 3) ℝ E) (u v : E) :
    dotProduct (b.repr u) (b.repr v) = inner ℝ u v := by
  rw [← b.repr.inner_map_map u v, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm]
theorem szh (b : Qz (Fin 3) ℝ E) (u v w z : E) :
    inner ℝ (WithLp.toLp 2 (crossProduct (b.repr u) (b.repr v)) :
        Qa ℝ (Fin 3))
      (WithLp.toLp 2 (crossProduct (b.repr w) (b.repr z))) =
      inner ℝ u w * inner ℝ v z - inner ℝ u z * inner ℝ v w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  exact (cross_dot_cross _ _ _ _).trans (by simp only [jfq])
theorem szi (b : Qz (Fin 3) ℝ E)
    (a : Qa ℝ (Fin 3)) (ha : ‖a‖ = 1) :
    ∃ u v : E, inner ℝ u u = 1 ∧ inner ℝ v v = 1 ∧ inner ℝ u v = 0 ∧
      (WithLp.toLp 2 (crossProduct (b.repr u) (b.repr v)) :
        Qa ℝ (Fin 3)) = a := by
  obtain ⟨u, v, hu, hv, huv, mD⟩ :=
    Poincare.LinearAlgebra.kHW a ha
  refine ⟨b.repr.symm u, b.repr.symm v, ?_, ?_, ?_, ?_⟩
  · rw [b.repr.symm.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact hu
  · rw [b.repr.symm.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact hv
  · rw [b.repr.symm.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm]
    exact huv
  · rw [b.repr.apply_symm_apply, b.repr.apply_symm_apply]
    exact congrArg (WithLp.toLp 2) mD
theorem szj
    (A : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (b : Qz (Fin 3) ℝ E)
    (fO : ∀ u v w z, A ![u, v, w, z] = -A ![v, u, w, z])
    (hlast : ∀ u v w z, A ![u, v, w, z] = -A ![u, v, z, w]) (u v w z : E) :
    A ![u, v, w, z] =
      inner ℝ (WithLp.toLp 2 (crossProduct (b.repr u) (b.repr v)))
        (bBQ (fun i j k l => A ![b i, b j, b k, b l])
          (WithLp.toLp 2 (crossProduct (b.repr w) (b.repr z)))) := by
  have hexp := nOZ A b (b.repr u) (b.repr v)
    (b.repr w) (b.repr z)
  rw [b.sum_repr u, b.sum_repr v, b.sum_repr w, b.sum_repr z] at hexp
  rw [hexp]
  have aae := nO0
    (fun i j k l => A ![b i, b j, b k, b l])
    (fun i j k l => fO (b i) (b j) (b k) (b l))
    (fun i j k l => hlast (b i) (b j) (b k) (b l))
    (b.repr u) (b.repr v) (b.repr w) (b.repr z)
  rw [aae]
  simp only [bBQ, Matrix.toLpLin_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact dotProduct_comm _ _
theorem nO1
    (A : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (b : Qz (Fin 3) ℝ E)
    (fO : ∀ u v w z, A ![u, v, w, z] = -A ![v, u, w, z])
    (hlast : ∀ u v w z, A ![u, v, w, z] = -A ![u, v, z, w]) (u v : E) :
    A ![u, v, u, v] =
      inner ℝ (WithLp.toLp 2 (crossProduct (b.repr u) (b.repr v)))
        (bBQ (fun i j k l => A ![b i, b j, b k, b l])
          (WithLp.toLp 2 (crossProduct (b.repr u) (b.repr v)))) := by
  have hexp := nO2 A b (b.repr u) (b.repr v)
  rw [b.sum_repr u, b.sum_repr v] at hexp
  rw [hexp, jfr]
  exact nO3
    (fun i j k l => A ![b i, b j, b k, b l])
    (fun i j k l => fO (b i) (b j) (b k) (b l))
    (fun i j k l => hlast (b i) (b j) (b k) (b l)) (b.repr u) (b.repr v)
theorem nO4
    (A : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (b : Qz (Fin 3) ℝ E)
    (fO : ∀ u v w z, A ![u, v, w, z] = -A ![v, u, w, z])
    (hlast : ∀ u v w z, A ![u, v, w, z] = -A ![u, v, z, w])
    (hpair : ∀ u v w z, A ![u, v, w, z] = A ![w, z, u, v]) :
    sInf {q : ℝ | ∃ u v : E,
        inner ℝ u u = 1 ∧ inner ℝ v v = 1 ∧ inner ℝ u v = 0 ∧
          q = A ![u, v, u, v]} =
      (eHy (fun i j k l => A ![b i, b j, b k, b l])
        (fun i j k l => hpair (b i) (b j) (b k) (b l))).eigenvalues
          (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) 2 := by
  let R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun i j k l => A ![b i, b j, b k, b l]
  have e86 : ∀ i j k l, R i j k l = R k l i j :=
    fun i j k l => hpair (b i) (b j) (b k) (b l)
  let T := bBQ R
  have hT : T.IsSymmetric := eHy R e86
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  let e := hT.eigenvalues hn
  let S : Set ℝ := {q | ∃ u v : E,
    inner ℝ u u = 1 ∧ inner ℝ v v = 1 ∧ inner ℝ u v = 0 ∧
      q = A ![u, v, u, v]}
  have adH (u v : E) : A ![u, v, u, v] =
      inner ℝ (WithLp.toLp 2 (crossProduct (b.repr u) (b.repr v)))
        (T (WithLp.toLp 2 (crossProduct (b.repr u) (b.repr v)))) :=
    nO1 A b fO hlast u v
  have jG : ∀ q ∈ S, e 2 ≤ q := by
    rintro q ⟨u, v, hu, hv, huv, rfl⟩
    rw [adH]
    apply Poincare.nO5 hT hn
    exact Poincare.LinearAlgebra.szk
      ((jfq b u u).trans hu) ((jfq b v v).trans hv)
      ((jfq b u v).trans huv)
  have cek : e 2 ∈ S := by
    obtain ⟨w, hw, hvalue⟩ := Poincare.nO6 hT hn
    obtain ⟨u, v, hu, hv, huv, mD⟩ :=
      Poincare.LinearAlgebra.kHW w hw
    have bn2 : (WithLp.toLp 2 (crossProduct u v) : Qa ℝ (Fin 3)) = w := by
      exact congrArg (WithLp.toLp 2) mD
    refine ⟨b.repr.symm u, b.repr.symm v, ?_, ?_, ?_, ?_⟩
    · rw [b.repr.symm.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      exact hu
    · rw [b.repr.symm.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      exact hv
    · rw [b.repr.symm.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct_comm]
      exact huv
    · rw [adH, b.repr.apply_symm_apply, b.repr.apply_symm_apply, bn2]
      exact hvalue.symm
  have hnonempty : S.Nonempty := ⟨e 2, cek⟩
  have hbounded : BddBelow S := ⟨e 2, jG⟩
  exact le_antisymm (csInf_le hbounded cek) (le_csInf hnonempty jG)
theorem szm
    (A : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (b : Qz (Fin 3) ℝ E)
    (fO : ∀ u v w z, A ![u, v, w, z] = -A ![v, u, w, z])
    (hlast : ∀ u v w z, A ![u, v, w, z] = -A ![u, v, z, w])
    (hpair : ∀ u v w z, A ![u, v, w, z] = A ![w, z, u, v]) :
    let T := bBQ (fun i j k l => A ![b i, b j, b k, b l])
    ∃ k : Fin 3 → ℝ,
    ∃ e : Qz (Fin 3) ℝ (Qa ℝ (Fin 3)),
      Antitone k ∧ (∀ i, T (e i) = k i • e i) ∧
      sInf {q : ℝ | ∃ u v : E,
        inner ℝ u u = 1 ∧ inner ℝ v v = 1 ∧ inner ℝ u v = 0 ∧
          q = A ![u, v, u, v]} = k 2 ∧
      (∑ i, ∑ j, A ![b i, b j, b i, b j]) = 2 * (k 0 + k 1 + k 2) ∧
      (∑ i, ∑ j, ∑ k, ∑ l, A ![b i, b j, b k, b l] ^ 2) =
        4 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) := by
  let R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun i j k l => A ![b i, b j, b k, b l]
  have c7p : ∀ i j k l, R i j k l = -R j i k l :=
    fun i j k l => fO (b i) (b j) (b k) (b l)
  have nO7 : ∀ i j k l, R i j k l = -R i j l k :=
    fun i j k l => hlast (b i) (b j) (b k) (b l)
  have e86 : ∀ i j k l, R i j k l = R k l i j :=
    fun i j k l => hpair (b i) (b j) (b k) (b l)
  let T := bBQ R
  have hT : T.IsSymmetric := eHy R e86
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  let e := hT.eigenvalues hn
  have hinf := nO4 A b fO hlast hpair
  refine ⟨e, hT.eigenvectorBasis hn, hT.eigenvalues_antitone hn,
    hT.apply_eigenvectorBasis hn, hinf, ?_, ?_⟩
  · change (∑ i, ∑ j, R i j i j) = _
    rw [nO8 R c7p nO7]
    change 2 * LinearMap.trace ℝ (Qa ℝ (Fin 3)) T = _
    rw [hT.trace_eq_sum_eigenvalues hn]
    simp [e, Fin.sum_univ_succ]
    ring
  · change (∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2) = _
    rw [szn R c7p nO7 e86
      (hT.eigenvectorBasis hn)]
    change 4 * (∑ i, ‖T (hT.eigenvectorBasis hn i)‖ ^ 2) = _
    rw [Poincare.szo hT hn]
    simp [e, Fin.sum_univ_succ]
    ring
end Poincare.Geometry.avP.Operator
end
section
open Set Filter
open scoped Topology
theorem uz2
    {E : Type*} [Qb E] [Qs ℝ E] [ProperSpace E]
    (C : ConvexCone ℝ E) (hC : IsClosed (C : Set E)) (hzero : (0 : E) ∈ C)
    {x y : ℝ → E} {w : E}
    (abE : Tendsto (fun r => r⁻¹ • y r) (𝓝[>] 0) (𝓝 w))
    (z4 : ∀ theta : ℝ, 1 < theta → ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ r : ℝ, 0 < r → r < epsilon →
        x r ∈ C ∧ y r ∈ C ∧ ‖x r‖ ≤ theta * r ∧ ‖y r‖ ≤ theta * r ∧
          2 * r ≤ theta * ‖y r - x r‖) : w ∈ C ∧ -w ∈ C := by
  have hw : ‖w‖ ≤ 1 := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro theta lX
    obtain ⟨epsilon, hepsilon, hbound⟩ := z4 theta lX
    apply le_of_tendsto abE.norm
    filter_upwards [Ioo_mem_nhdsGT hepsilon] with r hr
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr.1), ← div_eq_inv_mul]
    exact (div_le_iff₀ hr.1).mpr (hbound r hr.1 hr.2).2.2.2.1
  have hwC : w ∈ C := by
    obtain ⟨epsilon, hepsilon, hbound⟩ := z4 2 (by norm_num)
    apply hC.mem_of_tendsto abE
    filter_upwards [Ioo_mem_nhdsGT hepsilon] with r hr
    exact C.smul_mem (inv_pos.mpr hr.1) (hbound r hr.1 hr.2).2.1
  refine ⟨hwC, ?_⟩
  by_contra a7r
  obtain ⟨d, _, hd2, ahd⟩ :=
    uzR C hC hzero hw a7r
  have lbq : ∀ᶠ theta : ℝ in 𝓝[>] 1, theta * (theta * d + theta - 1) < 2 := by
    have hf : ContinuousAt (fun theta : ℝ => theta * (theta * d + theta - 1)) 1 := by
      fun_prop
    exact (hf.eventually (gt_mem_nhds (by simpa using hd2))).filter_mono nhdsWithin_le_nhds
  obtain ⟨theta, uz3, lX⟩ := (lbq.and self_mem_nhdsWithin).exists
  have htpos : 0 < theta := zero_lt_one.trans lX
  obtain ⟨epsilon, hepsilon, hbound⟩ := z4 theta lX
  have hlim := ((abE.sub_const (theta • w)).norm.const_add (theta * d)).const_mul theta
  have htwo : 2 ≤ theta * (theta * d + ‖w - theta • w‖) := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hepsilon] with r hr
    obtain ⟨hx, _, hxn, _, jG⟩ := hbound r hr.1 hr.2
    have hdist := ahd (theta * r) (mul_pos htpos hr.1) (x r) hx hxn
    have gvb : r • (r⁻¹ • y r - theta • w) = y r - (theta * r) • w := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.1.ne', one_smul, smul_smul, mul_comm r theta]
    have hnorm : ‖y r - (theta * r) • w‖ = r * ‖r⁻¹ • y r - theta • w‖ := by
      rw [← gvb, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    have adp : ‖y r - x r‖ ≤
        (theta * r) * d + r * ‖r⁻¹ • y r - theta • w‖ := by
      calc
        ‖y r - x r‖ ≤ ‖y r - (theta * r) • w‖ + ‖(theta * r) • w - x r‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (theta * r) * d + r * ‖r⁻¹ • y r - theta • w‖ := by
          rw [hnorm]
          linarith
    have hh := jG.trans (mul_le_mul_of_nonneg_left adp htpos.le)
    have halg : theta * ((theta * r) * d + r * ‖r⁻¹ • y r - theta • w‖) =
        (theta * (theta * d + ‖r⁻¹ • y r - theta • w‖)) * r := by ring
    rw [halg] at hh
    exact (mul_le_mul_iff_left₀ hr.1).mp hh
  have zL : ‖w - theta • w‖ ≤ theta - 1 := by
    rw [show w - theta • w = (1 - theta) • w by module, norm_smul, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr lX)]
    nlinarith [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr lX.le)]
  have hfinal : theta * (theta * d + ‖w - theta • w‖) < 2 := calc
    theta * (theta * d + ‖w - theta • w‖) ≤ theta * (theta * d + theta - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) htpos.le
    _ < 2 := uz3
  exact (not_lt_of_ge htwo) hfinal
end
section
noncomputable section
open Set MeasureTheory
open scoped Topology
namespace PoincareMT
theorem uAA
    {P X : Type*} [Qg P] [Qg X]
    {u : P × ℝ → X} (hu : Qm u) {U : Set X} (hU : IsOpen U)
    (a b : ℝ) : IsClosed {s : P | ∃ t ∈ Icc a b, u (s, t) ∉ U} := by
  let T := Icc a b
  let : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  have hmap : Qm (fun p : P × T => u (p.1, p.2.val)) :=
    hu.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hC : IsClosed {p : P × T | u (p.1, p.2.val) ∉ U} :=
    hU.isClosed_compl.preimage hmap
  have aAx := isClosedMap_fst_of_compactSpace _ hC
  convert aAx using 1
  ext s
  constructor
  · rintro ⟨t, ht, hout⟩
    exact ⟨(s, ⟨t, ht⟩), hout, rfl⟩
  · rintro ⟨⟨s, t⟩, hout, rfl⟩
    exact ⟨t.val, t.property, hout⟩
theorem uAB
    {P X : Type*} [Qg P] [Qk P]
    [OpensMeasurableSpace P] [Qg X]
    {u : P × ℝ → X} (hu : Qm u) {U : Set X} (hU : IsOpen U)
    {height : P → ℝ} {R : ℝ}
    (ju : ∀ s : P, 0 < height s ∧ height s ≤ R ∧
      (∀ t ∈ Ioo (0 : ℝ) (height s), u (s, t) ∈ U) ∧
      u (s, height s) ∈ closure U ∧
      (height s = R ∨ u (s, height s) ∈ frontier U)) :
    Measurable height := by
  apply measurable_of_Iic
  intro r
  by_cases hRr : R ≤ r
  · have heq : height ⁻¹' Iic r = univ := by
      ext s
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (ju s).2.1.trans hRr
    rw [heq]
    exact MeasurableSet.univ
  · have hrR : r < R := lt_of_not_ge hRr
    have heq : height ⁻¹' Iic r = ⋃ n : ℕ,
        {s : P | ∃ t ∈ Icc (1 / (n + 1 : ℝ)) r, u (s, t) ∉ U} := by
      ext s
      constructor
      · intro hs
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ju s).1
        refine mem_iUnion.mpr ⟨n, height s, ⟨hn.le, hs⟩, ?_⟩
        rcases (ju s).2.2.2.2 with hcap | cW
        · exact False.elim ((not_lt_of_ge hs) (hcap ▸ hrR))
        · rw [frontier, hU.interior_eq] at cW
          exact cW.2
      · intro hs
        obtain ⟨n, t, ht, hout⟩ := mem_iUnion.mp hs
        by_contra hn
        have hrt : r < height s := lt_of_not_ge hn
        have hpos : 0 < t :=
          lt_of_lt_of_le (by positivity : 0 < 1 / (n + 1 : ℝ)) ht.1
        have lU := (ju s).2.2.1 t ⟨hpos, ht.2.trans_lt hrt⟩
        exact hout lU
    rw [heq]
    exact MeasurableSet.iUnion (fun n =>
      (uAA hu hU (1 / (n + 1 : ℝ)) r).measurableSet)
theorem uAC
    {P X : Type*} [Qg P] [Qk P]
    [OpensMeasurableSpace P] [Qg X]
    {u : P × ℝ → X} (hu : Qm u) {U : Set X} (hU : IsOpen U)
    {R : ℝ} (hR : 0 < R)
    (c99 : ∀ s : P, ∃ eta : ℝ, 0 < eta ∧
      ∀ t ∈ Ioo (0 : ℝ) eta, u (s, t) ∈ U) :
    ∃ height : P → ℝ, Measurable height ∧ ∀ s : P,
      0 < height s ∧ height s ≤ R ∧
      (∀ t ∈ Ioo (0 : ℝ) (height s), u (s, t) ∈ U) ∧
      u (s, height s) ∈ closure U ∧
      (height s = R ∨ u (s, height s) ∈ frontier U) := by
  have hexists (s : P) : ∃ b : ℝ, 0 < b ∧ b ≤ R ∧
      (∀ t ∈ Ioo (0 : ℝ) b, u (s, t) ∈ U) ∧
      u (s, b) ∈ closure U ∧ (b = R ∨ u (s, b) ∈ frontier U) := by
    obtain ⟨eta, jh, hs⟩ := c99 s
    exact uAd
      (hu.comp (continuous_const.prodMk continuous_id)) hU hR jh hs
  choose height ju using hexists
  refine ⟨height, uAB hu hU ju, ju⟩
end PoincareMT
end
end
section
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT
variable {E F : Type*} [Qb E] [Qj ℝ E]
  [Qb F] [Qj ℝ F]
def fei (J : E → F) (Q : E → F →L[ℝ] F →L[ℝ] ℝ)
    (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (Q y).bilinearComp (fderiv ℝ J y) (fderiv ℝ J y)
theorem ueV
    {J : E → F} {Q : E → F →L[ℝ] F →L[ℝ] ℝ} {U K : Set E}
    (hU : IsOpen U) (hJ : Qe ℝ 1 J U) (hKU : K ⊆ U)
    (hQ : Qi Q K) : Qi (fei J Q) K := by
  have hD : Qi (fderiv ℝ J) K :=
    (hJ.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU
  have hleft := hQ.clm_comp hD
  have aCw := (ContinuousLinearMap.flipₗᵢ ℝ E F ℝ).continuous.comp_continuousOn hleft
  exact (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp_continuousOn
    (aCw.clm_comp hD)
theorem ueU
    {J : E → F} {H : F → E} {Q : E → F →L[ℝ] F →L[ℝ] ℝ} {U K : Set E}
    (hU : IsOpen U) (hJ : Qe ℝ 1 J U) (hH : Qh ℝ 1 H)
    (hKU : K ⊆ U) (hinv : EqOn (H ∘ J) id U)
    {C D L B : ℝ} (hC : 0 ≤ C) (hD : 0 < D) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hDH : ∀ y ∈ K, ‖fderiv ℝ H (J y)‖ ≤ D)
    (hDJ : ∀ y ∈ K, ‖fderiv ℝ J y‖ ≤ L)
    (hQB : ∀ y ∈ K, ‖Q y‖ ≤ B)
    (hsymm : ∀ y ∈ K, ∀ v w, Q y v w = Q y w v)
    (hpos : ∀ y ∈ K, ∀ v, 0 ≤ Q y v v)
    (atg : ∀ y ∈ K, ∀ v,
      ‖fderiv ℝ J y v‖ ^ 2 ≤ C * Q y (fderiv ℝ J y v) (fderiv ℝ J y v)) :
    0 < 1 / (D ^ 2 * (C + 1)) ∧ 0 ≤ B * L ^ 2 ∧
      ∀ y ∈ K,
        (∀ v w, fei J Q y v w =
          fei J Q y w v) ∧
        (∀ v, (1 / (D ^ 2 * (C + 1))) * ‖v‖ ^ 2 ≤
          fei J Q y v v) ∧
        ∀ v, fei J Q y v v ≤ B * L ^ 2 * ‖v‖ ^ 2 := by
  have hden : 0 < D ^ 2 * (C + 1) := by positivity
  refine ⟨one_div_pos.mpr hden, mul_nonneg hB (sq_nonneg L), fun y hy => ⟨?_, ?_, ?_⟩⟩
  · intro v w
    exact hsymm y hy _ _
  · intro v
    have heq : (H ∘ J) =ᶠ[𝓝 y] id := hinv.eventuallyEq_of_mem (hU.mem_nhds (hKU hy))
    have hJy : Je ℝ J y :=
      (hJ.contDiffAt (hU.mem_nhds (hKU hy))).differentiableAt one_ne_zero
    have hd := congrArg (fun A : E →L[ℝ] E => A v)
      (fderiv_comp y (hH.differentiable one_ne_zero _) hJy)
    rw [heq.fderiv_eq, fderiv_id] at hd
    have hnorm : ‖v‖ ≤ D * ‖fderiv ℝ J y v‖ := by
      calc
        _ = ‖fderiv ℝ H (J y) (fderiv ℝ J y v)‖ := congrArg norm hd
        _ ≤ _ := ((fderiv ℝ H (J y)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hDH y hy) (norm_nonneg _))
    have hs : ‖v‖ ^ 2 ≤ D ^ 2 * ‖fderiv ℝ J y v‖ ^ 2 := by
      simpa only [mul_pow] using
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD.le (norm_nonneg _))).mpr hnorm
    have hbound : ‖v‖ ^ 2 ≤ D ^ 2 * (C + 1) *
        Q y (fderiv ℝ J y v) (fderiv ℝ J y v) := by
      calc
        _ ≤ D ^ 2 * (C * Q y (fderiv ℝ J y v) (fderiv ℝ J y v)) :=
          hs.trans (mul_le_mul_of_nonneg_left (atg y hy v) (sq_nonneg D))
        _ ≤ _ := by nlinarith [hpos y hy (fderiv ℝ J y v), sq_nonneg D]
    change (1 / (D ^ 2 * (C + 1))) * ‖v‖ ^ 2 ≤
      Q y (fderiv ℝ J y v) (fderiv ℝ J y v)
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ hden).mpr (by simpa only [mul_comm] using hbound)
  · intro v
    have hnorm : ‖fderiv ℝ J y v‖ ≤ L * ‖v‖ :=
      ((fderiv ℝ J y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hDJ y hy) (norm_nonneg v))
    have hs : ‖fderiv ℝ J y v‖ ^ 2 ≤ L ^ 2 * ‖v‖ ^ 2 := by
      simpa only [mul_pow] using
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mpr hnorm
    change Q y (fderiv ℝ J y v) (fderiv ℝ J y v) ≤ _
    calc
      _ ≤ |Q y (fderiv ℝ J y v) (fderiv ℝ J y v)| := le_abs_self _
      _ ≤ ‖Q y‖ * ‖fderiv ℝ J y v‖ * ‖fderiv ℝ J y v‖ :=
        (Q y).le_opNorm₂ _ _
      _ ≤ B * ‖fderiv ℝ J y v‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right (hQB y hy) (sq_nonneg ‖fderiv ℝ J y v‖)]
      _ ≤ B * (L ^ 2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hs hB
      _ = _ := by ring
end PoincareMT
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
open Poincare.Analysis.Sobolev.bgM
private theorem ufx
    {H : Type*} [Qb H] [Qs ℝ H] [Qd H]
    {u w : ℕ → H} {v z : H} (hu : aLL u v) (hw : Tendsto w atTop (𝓝 z))
    {A : ℝ} (hA : ∀ j, ‖u j‖ ≤ A) :
    Tendsto (fun j => inner ℝ (w j) (u j)) atTop (𝓝 (inner ℝ z v)) := by
  have hzero : Tendsto (fun j => inner ℝ (w j - z) (u j)) atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero_norm (fun j => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hA j) (norm_nonneg _)))
    simpa only [sub_self, norm_zero, zero_mul] using ((hw.sub_const z).norm.mul_const A)
  have nT := hu ((InnerProductSpace.toDual ℝ H) z)
  simp only [InnerProductSpace.toDual_apply_apply] at nT
  have hh := hzero.add nT
  simpa only [inner_sub_left, sub_add_cancel, zero_add] using hh
variable {X E : Type*} [Qk X] {mu : Measure X}
  [Qb E] [Qs ℝ E] [Qd E]
omit [Qd E] in
private theorem ufy (u : Lp E 2 mu) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂mu := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
omit [Qd E] in
private theorem ufz
    (B : X → E →L[ℝ] E →L[ℝ] ℝ) (hB : AEStronglyMeasurable B mu)
    {K : ℝ} (hb : ∀ᵐ x ∂mu, ‖B x‖ ≤ K) (u : Lp E 2 mu) :
    Integrable (fun x => B x (u x) (u x)) mu := by
  have hc : Qm (fun q : (E →L[ℝ] E →L[ℝ] ℝ) × E => q.1 q.2 q.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  have hm := hc.comp_aestronglyMeasurable (hB.prodMk (Lp.aestronglyMeasurable u))
  have hi : Integrable (fun x => K * ‖u x‖ ^ 2) mu :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
      |>.const_mul K
  apply hi.mono' hm
  filter_upwards [hb] with x hx
  have hh := (B x).le_opNorm₂ (u x) (u x)
  have hs := mul_le_mul_of_nonneg_right hx (sq_nonneg ‖u x‖)
  nlinarith
theorem ouW
    (B : ℕ → X → E →L[ℝ] E →L[ℝ] ℝ) (B0 : X → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ j, AEStronglyMeasurable (B j) mu) (hB0 : AEStronglyMeasurable B0 mu)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ j, ∀ᵐ x ∂mu, ‖B j x‖ ≤ K)
    (hlim : ∀ᵐ x ∂mu, Tendsto (fun j => B j x) atTop (𝓝 (B0 x)))
    (hpos : ∀ j, ∀ᵐ x ∂mu, ∀ v, 0 ≤ B j x v v)
    (hsymm : ∀ j, ∀ᵐ x ∂mu, ∀ v w, B j x v w = B j x w v)
    {u : ℕ → Lp E 2 mu} {v : Lp E 2 mu} (hu : aLL u v)
    {A : ℝ} (hA : ∀ j, ‖u j‖ ≤ A) :
    (∫ x, B0 x (v x) (v x) ∂mu) ≤
      liminf (fun j => ∫ x, B j x (u j x) (u j x) ∂mu) atTop := by
  let R := (InnerProductSpace.toDual ℝ E).symm
  let w := fun j x => R (B j x (v x))
  let w0 := fun x => R (B0 x (v x))
  obtain ⟨hw, hw0, awx⟩ := ufA B B0 hB hB0 hK hbound hlim v
  let W := fun j => (hw j).toLp (w j)
  let W0 := hw0.toLp w0
  have aIE : Tendsto (fun j => inner ℝ (W j) (u j)) atTop (𝓝 (inner ℝ W0 v)) :=
    ufx hu awx hA
  have nT : Tendsto (fun j => inner ℝ (W j) v) atTop (𝓝 (inner ℝ W0 v)) :=
    awx.inner tendsto_const_nhds
  have hq0 : inner ℝ W0 v = ∫ x, B0 x (v x) (v x) ∂mu := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw0.coeFn_toLp] with x hx
    change W0 x = w0 x at hx
    rw [hx]
    exact InnerProductSpace.toDual_symm_apply
  have hsupport : Tendsto (fun j => 2 * inner ℝ (W j) (u j) - inner ℝ (W j) v) atTop
      (𝓝 (∫ x, B0 x (v x) (v x) ∂mu)) := by
    have hh := (aIE.const_mul 2).sub nT
    simpa only [two_mul, add_sub_cancel_right, hq0] using hh
  have hqi (j : ℕ) : Integrable (fun x => B j x (u j x) (u j x)) mu :=
    ufz (B j) (hB j) (hbound j) (u j)
  have ufB (j : ℕ) : 2 * inner ℝ (W j) (u j) - inner ℝ (W j) v ≤
      ∫ x, B j x (u j x) (u j x) ∂mu := by
    rw [L2.inner_def, L2.inner_def, ← integral_const_mul,
      ← integral_sub ((L2.integrable_inner (W j) (u j)).const_mul 2)
        (L2.integrable_inner (W j) v)]
    apply integral_mono_ae
      (((L2.integrable_inner (W j) (u j)).const_mul 2).sub (L2.integrable_inner (W j) v))
      (hqi j)
    filter_upwards [(hw j).coeFn_toLp, hpos j, hsymm j] with x hx hp hs
    change W j x = w j x at hx
    simp only [Pi.sub_apply, hx]
    change 2 * inner ℝ (R (B j x (v x))) (u j x) -
      inner ℝ (R (B j x (v x))) (v x) ≤ B j x (u j x) (u j x)
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    have hh := hp (u j x - v x)
    simp only [map_sub, sub_apply] at hh
    rw [hs (u j x) (v x)] at hh
    linarith
  have hA0 : 0 ≤ A := (norm_nonneg (u 0)).trans (hA 0)
  have j4 (j : ℕ) : (∫ x, B j x (u j x) (u j x) ∂mu) ≤ K * A ^ 2 := by
    have d4A := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u j))).mp
      (Lp.memLp (u j))
    calc
      _ ≤ ∫ x, K * ‖u j x‖ ^ 2 ∂mu := by
        apply integral_mono_ae (hqi j) (d4A.const_mul K)
        filter_upwards [hbound j] with x hx
        exact (le_abs_self _).trans (by
          have hnorm := (B j x).le_opNorm₂ (u j x) (u j x)
          have hs := mul_le_mul_of_nonneg_right hx (sq_nonneg ‖u j x‖)
          rw [Real.norm_eq_abs] at hnorm
          nlinarith)
      _ = K * ‖u j‖ ^ 2 := by rw [integral_const_mul, ← ufy]
      _ ≤ K * A ^ 2 := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) hA0).mpr (hA j)) hK
  rw [← hsupport.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall ufB) hsupport.isBoundedUnder_ge
    ((isBoundedUnder_of_eventually_le (Eventually.of_forall j4)).isCoboundedUnder_ge)
end PoincareMT
end
end
section
noncomputable section
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Convolution ContDiff Topology NNReal
namespace PoincareMT.agK
open Poincare.Analysis.Sobolev
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {E : Type*} [Qb E] [Qj ℝ E] [Qd E]
omit [Qd E] in
theorem uiE {u : Plane → E} {L : ℝ≥0}
    (hu : Qq L u) (phi : ContDiffBump (0 : Plane)) :
    Qq L (phi.normed volume ⋆[lsmul ℝ ℝ, volume] u) := by
  have hi : ConvolutionExists (phi.normed volume) u (lsmul ℝ ℝ) volume :=
    phi.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) phi.continuous_normed.locallyIntegrable hu.continuous
  have hint (x : Plane) : Integrable (fun t => phi.normed volume t • u (x - t)) volume :=
    (hi x).integrable
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm, convolution_def, lsmul_apply]
  rw [← integral_sub (hint x) (hint y)]
  calc
    _ ≤ ∫ t, ‖phi.normed volume t • u (x - t) - phi.normed volume t • u (y - t)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t, phi.normed volume t * ((L : ℝ) * ‖x - y‖) := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun _ => norm_nonneg _
      · exact phi.integrable_normed.mul_const _
      · apply Eventually.of_forall
        intro t
        dsimp only
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (phi.nonneg_normed t)]
        apply mul_le_mul_of_nonneg_left _ (phi.nonneg_normed t)
        simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using
          hu.dist_le_mul (x - t) (y - t)
    _ = (L : ℝ) * ‖x - y‖ := by
      rw [integral_mul_const, phi.integral_normed, one_mul]
theorem juU {u : Plane → E} {L : ℝ≥0}
    (hu : Qq L u) {r : ℝ} (hr : 0 < r) (x : Plane) :
    dist ((azq hr ⋆[lsmul ℝ ℝ, volume] u) x) (u x) ≤ (L : ℝ) * r := by
  apply dist_convolution_le (mul_nonneg L.coe_nonneg hr.le)
    (by rw [kLE]) (gmP hr)
    (jvf hr) hu.continuous.aestronglyMeasurable
  intro y hy
  exact (hu.dist_le_mul y x).trans
    (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le L.coe_nonneg)
omit [Qd E] in
theorem k7X {u : Plane → E} {L : ℝ≥0}
    (hu : Qq L u) {r : ℝ} (hr : 0 < r) :
    Qh ℝ ∞ (azq hr ⋆[lsmul ℝ ℝ, volume] u) :=
  (bOg hr).contDiff_convolution_left (lsmul ℝ ℝ)
    (crc hr) hu.continuous.locallyIntegrable
theorem uiI {u : Plane → E} {L : ℝ≥0}
    (hu : Qq L u) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (hz : Tendsto r atTop (𝓝 0)) :
    TendstoUniformly (fun j => azq (hr j) ⋆[lsmul ℝ ℝ, volume] u) u atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro eps oQ
  have hbound : Tendsto (fun j => (L : ℝ) * r j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hz.const_mul (L : ℝ)
  filter_upwards [hbound.eventually (gt_mem_nhds oQ)] with j hj x
  exact (dist_comm _ _).trans_lt ((juU hu (hr j) x).trans_lt hj)
end PoincareMT.agK
end
end
section
set_option warningAsError true
open Set
open scoped ContDiff
namespace PoincareMT.M64.aES
theorem h8v
    {W : Type*} [Qb W] [Qj ℝ W]
    {O : Set (W × W × W)} (hO : IsOpen O) {f : W × W × W → ℝ}
    (hf : Qi f O) {period : ℝ} (p8 : 0 < period)
    {c : ℝ → W} (hc : Qh ℝ 2 c) (hp : Function.Periodic c period)
    (nQ : ∀ x, (c x, deriv c x, deriv (deriv c) x) ∈ O)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ r : ℝ → W,
      (∀ x, ‖r x - c x‖ < delta ∧ ‖deriv r x - deriv c x‖ < delta ∧
        ‖deriv (deriv r) x - deriv (deriv c) x‖ < delta) →
      ∀ x, |f (r x, deriv r x, deriv (deriv r) x) -
        f (c x, deriv c x, deriv (deriv c) x)| < epsilon := by
  have hc1 : Qh ℝ 1 (deriv c) := hc.deriv' (n := 1)
  have hp1 := hp.a2J (hc.differentiable (by norm_num))
  have hp2 := hp1.a2J (hc1.differentiable (by norm_num))
  let jet := fun x => (c x, deriv c x, deriv (deriv c) x)
  have h8u : Function.Periodic jet period := by
    intro x
    dsimp only [jet]
    rw [hp x, hp1 x, hp2 x]
  have epQ : Qm jet :=
    hc.continuous.prodMk (hc1.continuous.prodMk hc1.continuous_deriv_one)
  have hcompact : Qt (range jet) :=
    h8u.compact_of_continuous p8.ne' epQ
  have hlocal : ∀ z ∈ range jet, ContinuousAt f z := by
    rintro _ ⟨x, rfl⟩
    exact hf.continuousAt (hO.mem_nhds (nQ x))
  obtain ⟨delta, hdelta, iJ⟩ := Metric.mem_uniformity_dist.mp
    (hcompact.uniformContinuousAt_of_continuousAt f hlocal
      (Metric.dist_mem_uniformity hepsilon))
  refine ⟨delta, hdelta, ?_⟩
  intro r hr x
  have hdist : dist (jet x) (r x, deriv r x, deriv (deriv r) x) < delta := by
    rw [dist_eq_norm]
    change max ‖c x - r x‖
      (max ‖deriv c x - deriv r x‖ ‖deriv (deriv c) x - deriv (deriv r) x‖) < delta
    rw [norm_sub_rev (c x) (r x), norm_sub_rev (deriv c x) (deriv r x),
      norm_sub_rev (deriv (deriv c) x) (deriv (deriv r) x)]
    exact max_lt (hr x).1 (max_lt (hr x).2.1 (hr x).2.2)
  have h := iJ hdist (mem_range_self x)
  change dist (f (jet x)) (f (r x, deriv r x, deriv (deriv r) x)) < epsilon at h
  simpa only [Real.dist_eq, jet, abs_sub_comm] using h
end PoincareMT.M64.aES
end
section
open MeasureTheory Set
open scoped intervalIntegral BigOperators
namespace PoincareMT.M65
theorem t7E {energy : ℝ → ℝ} {a b C B h : ℝ} (n : ℕ)
    (hab : a ≤ b) (hh : 0 < h) (j6 : a + (n : ℝ) * h ≤ b)
    (hnonneg : ∀ t, 0 ≤ energy t)
    (cN8 : Qw energy volume a b)
    (hbound : (∫ t in a..b, energy t) ≤ C) (hB : 0 < B) :
    ∃ good : Finset ℕ, good ⊆ Finset.range n ∧
      (∀ i ∈ good, ∃ s ∈ Ioo (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h),
        energy s ≤ B) ∧
      ((Finset.range n \ good).card : ℝ) * h ≤ C / B := by
  classical
  let good := (Finset.range n).filter (fun i : ℕ =>
    ∃ s ∈ Ioo (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h), energy s ≤ B)
  let bad := Finset.range n \ good
  have orT {i : ℕ} (hi : i ∈ bad) : i < n :=
    Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
  have hbad (i : ℕ) (hi : i ∈ bad)
      (t : ℝ) (ht : t ∈ Ioo (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h)) :
      B < energy t := by
    by_contra hnot
    have adX : i ∈ good :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (orT hi),
        t, ht, le_of_not_gt hnot⟩
    exact (Finset.mem_sdiff.mp hi).2 adX
  have hdisjoint : (bad : Set ℕ).PairwiseDisjoint
      (fun i => Ioo (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h)) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro t hti htj
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hcast : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
      have hmul := mul_le_mul_of_nonneg_right hcast hh.le
      linarith [hti.2, htj.1]
    · have hcast : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hji
      have hmul := mul_le_mul_of_nonneg_right hcast hh.le
      linarith [htj.2, hti.1]
  have hsum := t6a (indices := bad)
    (left := fun i => a + (i : ℝ) * h) (right := fun i => a + ((i : ℝ) + 1) * h)
    hab hnonneg cN8 hbound hB (fun _ _ => by linarith) (by
      intro i hi t ht
      have hcast : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (orT hi)
      have hmul := mul_le_mul_of_nonneg_right hcast hh.le
      have ae0M := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hh.le
      constructor <;> linarith [ht.1, ht.2]) hbad hdisjoint
  have uj (i : ℕ) : a + ((i : ℝ) + 1) * h - (a + (i : ℝ) * h) = h := by ring
  simp only [uj, Finset.sum_const, nsmul_eq_mul] at hsum
  refine ⟨good, Finset.filter_subset _ _, ?_, hsum⟩
  intro i hi
  exact (Finset.mem_filter.mp hi).2
end PoincareMT.M65
end
section
noncomputable section
open MeasureTheory FourierTransform Filter
open scoped Topology SchwartzMap ContDiff ComplexConjugate
namespace MeasureTheory.Lp
variable {E : Type*} [Qb E] [Qs ℝ E]
  [FiniteDimensional ℝ E] [Qk E] [Qu E]
theorem t7y (u : Lp ℂ 2 (volume : Measure E))
    (hu : Integrable (u : E → ℂ)) :
    (𝓕⁻ u : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] 𝓕⁻ (u : E → ℂ) := by
  have hc : Qm (𝓕⁻ (u : E → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by change Continuous (fun p : E × E => -inner ℝ p.1 p.2); fun_prop) hu
  apply ae_eq_of_integral_contDiff_smul_eq (μ := (volume : Measure E))
    ((Lp.memLp (𝓕⁻ u)).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hs
  have hs' : Qf (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  let G : 𝓢(E, ℂ) := hs'.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have htd := congrArg (fun T : 𝓢'(E, ℂ) => T G)
    (fourierInv_toTemperedDistribution_eq u)
  simp only [TemperedDistribution.fourierInv_apply, toTemperedDistribution_apply] at htd
  have aCw : (-innerₗ E).flip = -innerₗ E := by
    ext x y
    change -inner ℝ y x = -inner ℝ x y
    rw [real_inner_comm]
  have hF := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := -innerₗ E) (f := (G : E → ℂ)) (g := (u : E → ℂ))
    (μ := (volume : Measure E)) (ν := (volume : Measure E))
    Real.continuous_fourierChar
    (by change Continuous (fun p : E × E => -inner ℝ p.1 p.2); fun_prop) G.integrable hu
  rw [aCw] at hF
  have hinv : ((𝓕⁻ G : 𝓢(E, ℂ)) : E → ℂ) = 𝓕⁻ (G : E → ℂ) :=
    SchwartzMap.fourierInv_coe G
  simp only [hinv] at htd
  convert! htd.symm.trans hF using 1
end MeasureTheory.Lp
namespace Complex
theorem orc (h : 𝓢(ℂ, ℂ)) :
    bkn (h.toLp 2 volume) =ᵐ[volume]
      𝓕⁻ (fun ξ => (conj ξ / ξ) * (𝓕 h : 𝓢(ℂ, ℂ)) ξ) := by
  let u := 𝓕 (bkn (h.toLp 2 volume))
  have hu : u =ᵐ[volume] fun ξ => (conj ξ / ξ) * (𝓕 h : 𝓢(ℂ, ℂ)) ξ := by
    have hB := t66 (h.toLp 2 volume)
    rw [SchwartzMap.toLp_fourier_eq] at hB
    filter_upwards [hB, (𝓕 h).coeFn_toLp 2 volume] with ξ hξ hFξ
    exact hξ.trans (congrArg (fun v => (conj ξ / ξ) * v) hFξ)
  have hm : Integrable (fun ξ => (conj ξ / ξ) * (𝓕 h : 𝓢(ℂ, ℂ)) ξ) := by
    have hmeas : Measurable (fun ξ => (conj ξ / ξ) * (𝓕 h : 𝓢(ℂ, ℂ)) ξ) := by
      fun_prop
    apply ((𝓕 h).integrable (μ := (volume : Measure ℂ))).norm.mono'
      hmeas.aestronglyMeasurable
    filter_upwards with ξ
    rw [norm_mul, norm_div, norm_conj]
    by_cases hξ : ξ = 0
    · simp [hξ]
    · simp [norm_ne_zero_iff.mpr hξ]
  have huint : Integrable (u : ℂ → ℂ) := hm.congr hu.symm
  have hinv := Lp.t7y u huint
  have t7A : (𝓕⁻ u : Lp ℂ 2 (volume : Measure ℂ)) = bkn (h.toLp 2 volume) :=
    fourierInv_fourier_eq _
  rw [t7A] at hinv
  exact hinv.trans (Eventually.of_forall (Real.fourierInv_congr_ae hu))
theorem tVv (h : 𝓢(ℂ, ℂ)) :
    (fun z => (fderiv ℝ (bLw h) z 1 -
      I * fderiv ℝ (bLw h) z I) / 2) =ᵐ[volume]
        bkn (h.toLp 2 volume) := by
  filter_upwards [orc h] with z hz
  exact (orz h z).trans hz.symm
end Complex
end
end
section
open scoped ContDiff
namespace Complex
theorem ooV {p q r : ℂ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ φ ψ : ℂ → ℂ,
      (∀ z, ‖z‖ ≤ 1 → ‖φ z‖ ≤ 1) ∧
      (∀ z, ‖z‖ ≤ 1 → ‖ψ z‖ ≤ 1) ∧
      (∀ z, ‖z‖ = 1 → ‖φ z‖ = 1) ∧
      (∀ z, ‖z‖ = 1 → ‖ψ z‖ = 1) ∧
      (∀ z, ‖z‖ ≤ 1 → ψ (φ z) = z) ∧
      (∀ z, ‖z‖ ≤ 1 → φ (ψ z) = z) ∧
      (∀ z, ‖z‖ ≤ 1 → Jc ℂ ∞ φ z) ∧
      (∀ z, ‖z‖ ≤ 1 → Jc ℂ ∞ ψ z) ∧
      φ p = 1 ∧ φ q = -1 ∧ (φ r = I ∨ φ r = -I) := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  have hnorm (z : ℂ) : ‖z / p‖ = ‖z‖ := by rw [norm_div, hp, div_one]
  have hq1 : q / p ≠ 1 := by
    intro h
    exact hpq ((div_eq_one_iff_eq hp0).mp h).symm
  have hr1 : r / p ≠ 1 := by
    intro h
    exact hpr ((div_eq_one_iff_eq hp0).mp h).symm
  have hqr' : q / p ≠ r / p := by
    intro h
    exact hqr ((div_left_inj' hp0).mp h)
  obtain ⟨b, c, hc, fO, kJ, apq⟩ := t6e
    ((hnorm q).trans hq) ((hnorm r).trans hr) hq1 hr1 hqr'
  let φ := fun z => csD b c (z / p)
  let ψ := fun z => p * csD (-b / c) (1 / c) z
  have hc' := one_div_pos.mpr hc
  have jg (z : ℂ) : ‖p * z‖ = ‖z‖ := by rw [norm_mul, hp, one_mul]
  have wL (z : ℂ) (hz : ‖z‖ ≤ 1) :
      csD b c (csD (-b / c) (1 / c) z) = z := by
    have h := oq7 (-b / c) hc' hz
    have hb : -(-b / c) / (1 / c) = b := by field_simp
    simpa only [hb, one_div_one_div] using h
  refine ⟨φ, ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, kJ, apq⟩
  · intro z hz
    exact k5y b hc ((hnorm z).trans_le hz)
  · intro z hz
    dsimp only [ψ]
    rw [jg]
    exact k5y (-b / c) hc' hz
  · intro z hz
    exact oq6 b hc ((hnorm z).trans hz)
  · intro z hz
    dsimp only [ψ]
    rw [jg]
    exact oq6 (-b / c) hc' hz
  · intro z hz
    dsimp only [ψ, φ]
    rw [oq7 b hc ((hnorm z).trans_le hz), mul_div_cancel₀ _ hp0]
  · intro z hz
    dsimp only [φ, ψ]
    rw [mul_div_cancel_left₀ _ hp0, wL z hz]
  · intro z hz
    dsimp only [φ]
    exact (oq8 b hc ((hnorm z).trans_le hz)).comp z
      (show ContDiffAt ℂ ∞ (fun w => w / p) z from by fun_prop)
  · intro z hz
    exact contDiffAt_const.mul (oq8 (-b / c) hc' hz)
  · dsimp only [φ]
    rw [div_self hp0, fO]
end Complex
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qg M]
  [ChartedSpace (Qa ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
theorem tV2 (g h : RiemannianMetric n M)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x (v : Qp (𝓡 n) x), h.cV x v ≤ C * g.cV x v)
    (x y : M) : h.edist x y ≤ ENNReal.ofReal C * g.edist x y := by
  let : Bundle.RiemannianBundle (Qp (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdiv : h.edist x y / ENNReal.ofReal C ≤ g.edist x y := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro R hR
    obtain ⟨gamma, h0, h1, kN, uj⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt hR
    have acM := RiemannianMetric.dxh
      g h gamma 0 1 C hC.le (fun r _ => hbound (gamma r))
    have hdist : h.edist x y ≤ h.pathELength gamma 0 1 := by
      let : Bundle.RiemannianBundle (Qp (𝓡 n) : M → Type _) :=
        ⟨h.toRiemannianMetric⟩
      exact Manifold.riemannianEDist_le_pathELength kN h0 h1 zero_le_one
    apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hC))
      ENNReal.ofReal_ne_top).mpr
    exact (hdist.trans acM).trans
      ((mul_le_mul_right uj.le _).trans_eq (mul_comm _ _))
  simpa only [mul_comm] using (ENNReal.div_le_iff
    (ne_of_gt (ENNReal.ofReal_pos.mpr hC)) ENNReal.ofReal_ne_top).mp hdiv
end PoincareMT
end
section
open Set MeasureTheory Metric
open scoped Topology
namespace PoincareMT.amO
theorem jr8 {R : ℝ} (hR : 0 < R) (z : ℂ) :
    (∫ w in closedBall (0 : ℂ) R, ‖z - w‖⁻¹) ≤ 8 * Real.pi * R := by
  have hi (x : ℂ) (r : ℝ) :
      IntegrableOn (fun w : ℂ => ‖z - w‖⁻¹) (closedBall x r) := by
    simpa only [norm_inv, IntegrableOn] using
      ((dPi z).integrableOn_isCompact
        (isCompact_closedBall x r)).norm
  by_cases hz : ‖z‖ ≤ 2 * R
  · have hsub : closedBall (0 : ℂ) R ⊆ ball z (4 * R) := by
      intro w hw
      have hdist := dist_triangle w (0 : ℂ) z
      have hwR := mem_closedBall.mp hw
      simp only [dist_zero_right, dist_zero_left] at hdist hwR
      exact mem_ball.mpr (by linarith)
    calc
      _ ≤ ∫ w in ball z (4 * R), ‖z - w‖⁻¹ :=
        setIntegral_mono_set ((hi z (4 * R)).mono_set ball_subset_closedBall)
          (ae_of_all _ (fun _ => inv_nonneg.mpr (norm_nonneg _)))
          (ae_of_all _ (fun _ hw => hsub hw))
      _ = 2 * Real.pi * (4 * R) := k2K z (by positivity)
      _ = _ := by ring
  · have hvol : volume.real (closedBall (0 : ℂ) R) = Real.pi * R ^ 2 := by
      simp [Measure.real, hR.le, mul_comm]
    calc
      _ ≤ ∫ _w : ℂ in closedBall (0 : ℂ) R, R⁻¹ := by
        apply integral_mono_ae (hi 0 R)
          (integrableOn_const (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne)
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
        have hwR : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp hw
        have hnorm := norm_sub_norm_le z w
        have jG : R ≤ ‖z - w‖ := by linarith
        simpa only [one_div] using one_div_le_one_div_of_le hR jG
      _ = Real.pi * R := by
        rw [setIntegral_const, smul_eq_mul, hvol]
        field_simp
      _ ≤ _ := by nlinarith [Real.pi_pos]
variable {E : Type*} [Qb E] [Qj ℂ E]
theorem om4 [Qd E] {h : ℂ → E} {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hh : Qm h)
    (hsupport : Function.support h ⊆ closedBall (0 : ℂ) R)
    (hbound : ∀ w ∈ closedBall (0 : ℂ) R, ‖h w‖ ≤ B) (z : ℂ) :
    ‖av2 h z‖ ≤ 8 * R * B := by
  have hs : Qf h :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure
      (closure_minimal hsupport isClosed_closedBall)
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
        apply integral_mono_ae (ona hh hs z).integrableOn.norm
          (hk.mul_const B)
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
        rw [norm_smul, norm_inv]
        exact mul_le_mul_of_nonneg_left (hbound w hw) (inv_nonneg.mpr (norm_nonneg _))
      _ = (∫ w in closedBall (0 : ℂ) R, ‖z - w‖⁻¹) * B := integral_mul_const B _
      _ ≤ _ := mul_le_mul_of_nonneg_right (jr8 hR z) hB
  rw [av2, heq, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    _ ≤ Real.pi⁻¹ * ((8 * Real.pi * R) * B) :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.pi_pos.le)
    _ = 8 * R * B := by field_simp
end PoincareMT.amO
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Metric Complex
open scoped Topology ContDiff ComplexConjugate
namespace PoincareMT.amO
variable {E : Type*} [Qb E] [Qj ℂ E]
def bfo : (ℂ →L[ℝ] E) →L[ℝ] E :=
  (2 : ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ E 1 +
    I • ContinuousLinearMap.apply ℝ E I)
def ahO (ψ : ℂ → E) (z : ℂ) : E := bfo (fderiv ℝ ψ z)
theorem eL5 {ψ : ℂ → E} (hψ : Qh ℝ 1 ψ) : Qm (ahO ψ) :=
  bfo.continuous.comp (hψ.continuous_fderiv one_ne_zero)
theorem fdA (D : ℂ →L[ℝ] E) (z : ℂ) :
    D z = (z.re : ℂ) • D 1 + (z.im : ℂ) • D I := by
  have hz : z = z.re • (1 : ℂ) + z.im • I := by
    simp only [real_smul, mul_one, re_add_im]
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
theorem tVh (D : ℂ →L[ℝ] E) {e : ℂ} (he : ‖e‖ = 1) :
    e⁻¹ • (D 1 + I • D I) = D e + I • D (I * e) := by
  have hconj : conj e = (e.re : ℂ) - (e.im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [Complex.inv_eq_conj he, hconj, fdA D e,
    fdA D (I * e)]
  simp only [I_mul_re, I_mul_im, ofReal_neg]
  simp only [smul_add, smul_smul, sub_mul, mul_assoc, I_mul_I, mul_neg_one, sub_neg_eq_add]
  module
theorem tVi (D : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    r • ((circleMap 0 r θ)⁻¹ • bfo D) =
      (2 : ℂ)⁻¹ • (D (circleMap 0 1 θ) + I • D (I * circleMap 0 1 θ)) := by
  have he : ‖circleMap 0 1 θ‖ = 1 := by simp
  have hc : circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by simp [circleMap]
  rw [hc, mul_inv, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  have hscalar : (r : ℂ) * ((r : ℂ)⁻¹ * (circleMap 0 1 θ)⁻¹) =
      (circleMap 0 1 θ)⁻¹ := by
    rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr hr.ne'), one_mul]
  rw [hscalar]
  simp only [bfo, smul_apply, add_apply, ContinuousLinearMap.apply_apply]
  rw [smul_comm, tVh D he]
end PoincareMT.amO
end
end
section
open Set MeasureTheory Metric
open scoped Topology
namespace PoincareMT.amO
theorem tUP {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    Integrable (fun w : ℂ => (z - w)⁻¹ - bxY δ (z - w)) ∧
      (∫ w : ℂ, ‖(z - w)⁻¹ - bxY δ (z - w)‖) ≤
        4 * Real.pi * δ := by
  let b (w : ℂ) := (ball z δ).indicator (fun w => 2 * ‖z - w‖⁻¹) w
  have hb : Integrable b := by
    apply (integrable_indicator_iff measurableSet_ball).mpr
    have hk := IntegrableOn.mono_set
      ((dPi z).integrableOn_isCompact
        (isCompact_closedBall z δ)).norm ball_subset_closedBall
    simpa only [norm_inv, IntegrableOn] using hk.const_mul 2
  have hm : AEStronglyMeasurable
      (fun w : ℂ => (z - w)⁻¹ - bxY δ (z - w)) volume :=
    ((measurable_const.sub measurable_id).inv.aestronglyMeasurable).sub
      (((gsV hδ).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
  have hbound (w : ℂ) : ‖(z - w)⁻¹ - bxY δ (z - w)‖ ≤ b w := by
    have hh := omQ hδ (z - w)
    have heq : z - w ∈ ball (0 : ℂ) δ ↔ w ∈ ball z δ := by
      simp only [mem_ball, dist_eq_norm, sub_zero, norm_sub_rev]
    by_cases hw : w ∈ ball z δ
    · simpa only [b, indicator_of_mem hw, indicator_of_mem (heq.mpr hw)] using hh
    · have hw' : z - w ∉ ball (0 : ℂ) δ := fun h => hw (heq.mp h)
      simpa only [b, indicator_of_notMem hw, indicator_of_notMem hw'] using hh
  have hi := hb.mono' hm (ae_of_all _ hbound)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ w, b w := integral_mono_ae hi.norm hb (ae_of_all _ hbound)
    _ = 2 * (2 * Real.pi * δ) := by
      rw [integral_indicator measurableSet_ball, integral_const_mul,
        k2K z hδ.le]
    _ = _ := by ring
end PoincareMT.amO
end
section
open scoped InnerProductSpace Manifold ContDiff Bundle
universe u
namespace PoincareMT.aqW
variable {T E : Type*} [Qb T] [Qs ℝ T]
  [Qd T] [Qb E] [Qs ℝ E] [Qd E]
noncomputable def bFp (A : T →L[ℝ] E) : E →L[ℝ] T :=
  (A.adjoint.comp A).inverse.comp A.adjoint
theorem jsN [FiniteDimensional ℝ T] (A : T →L[ℝ] E)
    (hA : Function.Injective A) : (A.adjoint.comp A).IsInvertible := by
  have hi : Function.Injective (A.adjoint.comp A) :=
    A.adjoint_comp_self_injective_iff.mpr hA
  have hs : Function.Surjective (A.adjoint.comp A) :=
    LinearMap.injective_iff_surjective.mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective (A.adjoint.comp A)
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs), rfl⟩
theorem on1 [FiniteDimensional ℝ T] (A : T →L[ℝ] E)
    (hA : Function.Injective A) (v : T) : bFp A (A v) = v := by
  exact (jsN A hA).inverse_apply_self v
noncomputable def eMc (A : T →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp (innerSL ℝ) (bFp A) (bFp A) +
    ContinuousLinearMap.bilinearComp (innerSL ℝ)
      (ContinuousLinearMap.id ℝ E - A.comp (bFp A))
      (ContinuousLinearMap.id ℝ E - A.comp (bFp A))
theorem k3Y (A : T →L[ℝ] E) (v w : E) :
    eMc A v w =
      ⟪bFp A v, bFp A w⟫_ℝ +
        ⟪v - A (bFp A v), w - A (bFp A w)⟫_ℝ := by
  rfl
theorem ooq (A : T →L[ℝ] E) (v w : E) :
    eMc A v w = eMc A w v := by
  simp only [k3Y, real_inner_comm]
theorem tYk (A : T →L[ℝ] E) (v : E) :
    eMc A v v = ‖bFp A v‖ ^ 2 +
      ‖v - A (bFp A v)‖ ^ 2 := by
  simp only [k3Y, real_inner_self_eq_norm_sq]
theorem tYl (A : T →L[ℝ] E) {v : E} (hv : v ≠ 0) :
    0 < eMc A v v := by
  rw [tYk]
  by_cases hL : bFp A v = 0
  · simpa only [hL, norm_zero, zero_pow (by decide : 2 ≠ 0), map_zero, sub_zero,
      zero_add] using sq_pos_of_pos (norm_pos_iff.mpr hv)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hL)) (sq_nonneg _)
theorem tYm [FiniteDimensional ℝ T] (A : T →L[ℝ] E)
    (hA : Function.Injective A) (v w : T) : eMc A (A v) (A w) = ⟪v,w⟫_ℝ := by
  simp only [k3Y, on1 A hA,
    sub_self, inner_zero_left, add_zero]
end PoincareMT.aqW
namespace PoincareMT
variable {M : Type u} [Qg M]
  [ChartedSpace (Qa ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}
noncomputable def ae0B (g : RiemannianMetric 3 M)
    (e : M → Qa ℝ (Fin N)) (p : M) :
    Qa ℝ (Fin N) →L[ℝ] Qp (𝓡 3) p := by
  letI : Bundle.RiemannianBundle (Qp (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (Qp (𝓡 3) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin 3))
      (Qp (𝓡 3) : M → Type _) p
  have : Qd (Qp (𝓡 3) p) := FiniteDimensional.complete ℝ _
  exact aqW.bFp (mfderiv (𝓡 3) (𝓡 N) e p)
noncomputable def aTv (g : RiemannianMetric 3 M)
    (e : M → Qa ℝ (Fin N)) (p : M) :
    Qa ℝ (Fin N) →L[ℝ] Qa ℝ (Fin N) →L[ℝ] ℝ := by
  letI : Bundle.RiemannianBundle (Qp (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (Qp (𝓡 3) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin 3))
      (Qp (𝓡 3) : M → Type _) p
  have : Qd (Qp (𝓡 3) p) := FiniteDimensional.complete ℝ _
  exact aqW.eMc (mfderiv (𝓡 3) (𝓡 N) e p)
theorem on7 (g : RiemannianMetric 3 M)
    (e : M → Qa ℝ (Fin N)) (p : M) {v : Qa ℝ (Fin N)}
    (hv : v ≠ 0) : 0 < aTv g e p v v := by
  let : Bundle.RiemannianBundle (Qp (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (Qp (𝓡 3) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin 3))
      (Qp (𝓡 3) : M → Type _) p
  have : Qd (Qp (𝓡 3) p) := FiniteDimensional.complete ℝ _
  exact aqW.tYl (E := Qa ℝ (Fin N))
    (mfderiv (𝓡 3) (𝓡 N) e p) hv
theorem jsA (g : RiemannianMetric 3 M)
    (e : M → Qa ℝ (Fin N)) (p : M)
    (he : Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p)) (v w : Qp (𝓡 3) p) :
    aTv g e p (mfderiv (𝓡 3) (𝓡 N) e p v)
      (mfderiv (𝓡 3) (𝓡 N) e p w) = g.inner p v w := by
  let : Bundle.RiemannianBundle (Qp (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (Qp (𝓡 3) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin 3))
      (Qp (𝓡 3) : M → Type _) p
  have : Qd (Qp (𝓡 3) p) := FiniteDimensional.complete ℝ _
  exact aqW.tYm (E := Qa ℝ (Fin N))
    (mfderiv (𝓡 3) (𝓡 N) e p) he v w
end PoincareMT
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.aKP
variable {E P : Type*} [Qb E] [Qj ℝ E] [Qd E]
  [Qb P] [Qj ℝ P] [Qd P]
set_option maxHeartbeats 600000 in
theorem t8G (Q : ((E × P) × E) → E) (w : (E × P) × E)
    (hQ : Jc ℝ 1 Q w) (hw : Q w = 0)
    (aPN : Function.Bijective (fun u : E => fderiv ℝ Q w ((u, 0), 0))) :
    ∃ (U : Set (E × P)) (W : Set ((E × P) × E)) (phi : (E × P) → ((E × P) × E)),
      IsOpen U ∧ IsOpen W ∧ w ∈ W ∧ Qe ℝ 1 phi U ∧
      (∀ v ∈ U, Q (phi v) = 0 ∧ ((phi v).2, (phi v).1.2) = v) ∧
      (∀ z ∈ W, Q z = 0 → (z.2, z.1.2) ∈ U ∧ phi (z.2, z.1.2) = z) := by
  obtain ⟨e, hwe, he, hinv⟩ := ost Q w hQ aPN
  obtain ⟨O, hO, heO⟩ := hinv.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVO, hV, hwV⟩ := mem_nhds_iff.mp hO
  let oF : E × P → E × (P × E) := fun v => (0, v.2, v.1)
  let sigma : ((E × P) × E) → E × P := fun z => (z.2, z.1.2)
  have alb : Qh ℝ 1 oF :=
    contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst)
  have oO : Qm sigma := continuous_snd.prodMk continuous_fst.snd
  let U := oF ⁻¹' (e.target ∩ V)
  let W := e.source ∩ sigma ⁻¹' U
  let phi : E × P → ((E × P) × E) := fun v => e.symm (oF v)
  have hU : IsOpen U := (e.open_target.inter hV).preimage alb.continuous
  have hW : IsOpen W := e.open_source.inter (hU.preimage oO)
  have hbase : oF (sigma w) = e w := by
    rw [he, hw]
  have hwW : w ∈ W := by
    refine ⟨hwe, ?_⟩
    change oF (sigma w) ∈ e.target ∩ V
    rw [hbase]
    exact ⟨e.map_source hwe, hwV⟩
  have jw : Qe ℝ 1 phi U :=
    heO.comp alb.contDiffOn (fun _ hv => hVO hv.2)
  refine ⟨U, W, phi, hU, hW, hwW, jw, ?_, ?_⟩
  · intro v hv
    have osu : e (phi v) = oF v := e.right_inv hv.1
    have fO := congrArg Prod.fst osu
    have htail := congrArg (fun z : E × (P × E) => (z.2.2, z.2.1)) osu
    rw [he] at fO htail
    exact ⟨fO, htail⟩
  · intro z hz hQz
    refine ⟨hz.2, ?_⟩
    have hzero : oF (sigma z) = e z := by
      rw [he, hQz]
    change e.symm (oF (sigma z)) = z
    rw [hzero]
    exact e.left_inv hz.1
end PoincareMT.aKP
end
end
section
open Filter Set
open scoped ContDiff Manifold Topology
variable {E : Type*} [Qb E] [Qj ℝ E]
  {H : Type*} [Qg H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [Qg M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ell : ℝ} {p : ℝ → M} {phi : ℝ → ℝ}
theorem tLm (hell : 0 < ell)
    (alpha : ℤ → ℝ → M)
    (aal : ∀ (j : ℤ) (s : ℝ), s ∈ Icc 0 ell → ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (alpha j) s)
    (bId : ∀ (j : ℤ) (s : ℝ), s ∈ Icc 0 ell → p ((j : ℝ) * ell + s) = alpha j s)
    (jw : Qh ℝ ∞ phi) (hmono : Jd phi)
    (hfix : ∀ j : ℤ, phi ((j : ℝ) * ell) = (j : ℝ) * ell)
    (hflat : ∀ (j : ℤ) (i : ℕ), 0 < i → iteratedDeriv i phi ((j : ℝ) * ell) = 0)
    (j : ℤ) : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (p ∘ phi) ((j : ℝ) * ell) := by
  let c : ℝ := (j : ℝ) * ell
  let left : ℝ := ((j - 1 : ℤ) : ℝ) * ell
  let f : ℝ → M := fun u => alpha (j - 1) (u - left)
  let g : ℝ → M := fun u => alpha j (u - c)
  have hleft : c - left = ell := by dsimp [c, left]; push_cast; ring
  have jqO : phi c = c := hfix j
  have hf : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ f c :=
    (aal (j - 1) ell ⟨hell.le, le_rfl⟩).comp_of_eq
      (contDiffAt_id.sub contDiffAt_const).contMDiffAt hleft
  have hg : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ g c :=
    (aal j 0 ⟨le_rfl, hell.le⟩).comp_of_eq
      (contDiffAt_id.sub contDiffAt_const).contMDiffAt (sub_self c)
  have hmatch : f c = g c := by
    have hl := bId (j - 1) ell ⟨hell.le, le_rfl⟩
    have hr := bId j 0 ⟨le_rfl, hell.le⟩
    change p (left + ell) = alpha (j - 1) ell at hl
    change p (c + 0) = alpha j 0 at hr
    rw [show left + ell = c by linarith] at hl
    simpa only [f, g, hleft, sub_self] using hl.symm.trans (by simpa only [add_zero] using hr)
  have hsmooth := tK3 I hf hg hmatch jw.contDiffAt
    jqO (hflat j)
  apply hsmooth.congr_of_eventuallyEq
  have biR : Ioo left (c + ell) ∈ 𝓝 (phi c) := by
    rw [jqO]
    exact Ioo_mem_nhds (by linarith) (by linarith)
  have iJ : ∀ᶠ y in 𝓝 c, phi y ∈ Ioo left (c + ell) := jw.continuous.continuousAt biR
  filter_upwards [iJ] with y hy
  change p (phi y) = (Iic c).piecewise (f ∘ phi) (g ∘ phi) y
  by_cases hle : y ≤ c
  · simp only [piecewise, mem_Iic, if_pos hle, Function.comp_apply, f]
    have j4 : phi y ≤ c := (hmono.monotone hle).trans_eq jqO
    have hs : phi y - left ∈ Icc 0 ell := by
      constructor <;> linarith [hy.1]
    have ha := bId (j - 1) (phi y - left) hs
    change p (left + (phi y - left)) = _ at ha
    simpa only [← add_sub_assoc, add_sub_cancel_left] using ha
  · simp only [piecewise, mem_Iic, if_neg hle, Function.comp_apply, g]
    have jG : c < phi y := jqO.symm.trans_lt (hmono (lt_of_not_ge hle))
    have hs : phi y - c ∈ Icc 0 ell := by
      constructor <;> linarith [hy.2]
    have ha := bId j (phi y - c) hs
    change p (c + (phi y - c)) = _ at ha
    simpa only [← add_sub_assoc, add_sub_cancel_left] using ha
theorem tCh (hell : 0 < ell)
    (alpha : ℤ → ℝ → M)
    (aal : ∀ (j : ℤ) (s : ℝ), s ∈ Icc 0 ell → ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (alpha j) s)
    (bId : ∀ (j : ℤ) (s : ℝ), s ∈ Icc 0 ell → p ((j : ℝ) * ell + s) = alpha j s)
    (jw : Qh ℝ ∞ phi) (hmono : Jd phi)
    (hfix : ∀ j : ℤ, phi ((j : ℝ) * ell) = (j : ℝ) * ell)
    (hflat : ∀ (j : ℤ) (i : ℕ), 0 < i → iteratedDeriv i phi ((j : ℝ) * ell) = 0) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (p ∘ phi) := by
  intro x
  let j : ℤ := ⌊x / ell⌋
  have nW : (j : ℝ) * ell ≤ x := (le_div_iff₀ hell).mp (Int.floor_le (x / ell))
  have apz : x < (j : ℝ) * ell + ell := by
    have h := (div_lt_iff₀ hell).mp (Int.lt_floor_add_one (x / ell))
    change x < ((j : ℝ) + 1) * ell at h
    nlinarith
  rcases eq_or_lt_of_le nW with heq | hlt
  · rw [← heq]
    exact tLm I hell alpha aal bId
      jw hmono hfix hflat j
  · have hstart : (j : ℝ) * ell < phi x := (hfix j).symm.trans_lt (hmono hlt)
    have j6 : (j : ℝ) * ell + ell = ((j + 1 : ℤ) : ℝ) * ell := by push_cast; ring
    have ax8 : phi x < (j : ℝ) * ell + ell := by
      have h := hmono apz
      rw [j6, hfix (j + 1), ← j6] at h
      exact h
    have hs : phi x - (j : ℝ) * ell ∈ Icc 0 ell := by constructor <;> linarith
    have hsmooth := (aal j _ hs).comp x
      (jw.contDiffAt.sub contDiffAt_const).contMDiffAt
    apply hsmooth.congr_of_eventuallyEq
    have iJ : ∀ᶠ y in 𝓝 x, phi y ∈ Ioo ((j : ℝ) * ell) ((j : ℝ) * ell + ell) :=
      jw.continuous.continuousAt (Ioo_mem_nhds hstart ax8)
    filter_upwards [iJ] with y hy
    change p (phi y) = alpha j (phi y - (j : ℝ) * ell)
    have hys : phi y - (j : ℝ) * ell ∈ Icc 0 ell := by constructor <;> linarith [hy.1, hy.2]
    simpa only [← add_sub_assoc, add_sub_cancel_left] using
      bId j (phi y - (j : ℝ) * ell) hys
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology
theorem tFX
    {E : Type*} [Qb E] [Qj ℝ E] [Qd E]
    {a b : ℝ} {q : ℝ → ℝ → E} {U : Set (ℝ × (E × (E × E)))}
    (hU : IsOpen U) {Φ : (ℝ × (E × (E × E))) → E}
    (hΦ : Qe ℝ ∞ Φ U)
    (oD : ∀ t ∈ Ioo a b, Qh ℝ ∞ (q t))
    (qO : ∀ k : ℕ, Qi
      (fun z : ℝ × ℝ => iteratedDeriv k (q z.1) z.2) (Ioo a b ×ˢ univ))
    (anG : ∀ t ∈ Ioo a b, ∀ x,
      (t, (q t x, (deriv (q t) x, iteratedDeriv 2 (q t) x))) ∈ U)
    (htime : ∀ t ∈ Ioo a b, ∀ x, Qn (fun r => q r x)
      (Φ (t, (q t x, (deriv (q t) x, iteratedDeriv 2 (q t) x)))) t) :
    Qe ℝ ∞ (Function.uncurry q) (Ioo a b ×ˢ univ) := by
  let S : Set (ℝ × ℝ) := Ioo a b ×ˢ univ
  let Q (k : ℕ) (t x : ℝ) := iteratedDeriv k (q t) x
  let P (t x : ℝ) := (t, (q t x, (deriv (q t) x, iteratedDeriv 2 (q t) x)))
  let R (t x : ℝ) := Φ (P t x)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hQs (k : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) : Qh ℝ ∞ (Q k t) := by
    induction k with
    | zero => simpa only [Q, iteratedDeriv_zero] using oD t ht
    | succ k ih =>
      change Qh ℝ ∞ (iteratedDeriv (k + 1) (q t))
      rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.mp ih).2
  have hQd (k : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      Qn (Q k t) (Q (k + 1) t x) x := by
    dsimp only [Q]
    rw [iteratedDeriv_succ]
    exact ((oD t ht).differentiable_iteratedDeriv k
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k) x).hasDerivAt
  have hPs (t : ℝ) (ht : t ∈ Ioo a b) : Qh ℝ ∞ (P t) := by
    have fO : Qh ℝ ∞ (deriv (q t)) := by
      simpa only [Q, iteratedDeriv_one] using hQs 1 t ht
    exact contDiff_const.prodMk ((oD t ht).prodMk (fO.prodMk (hQs 2 t ht)))
  have hRs (t : ℝ) (ht : t ∈ Ioo a b) : Qh ℝ ∞ (R t) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (hΦ.contDiffAt (hU.mem_nhds (anG t ht x))).comp x (hPs t ht).contDiffAt
  have b0y (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) : iteratedDeriv j (P t) =
      fun x => (iteratedDeriv j (fun _ : ℝ => t) x,
        (Q j t x, (Q (j + 1) t x, Q (j + 2) t x))) := by
    induction j with
    | zero =>
      funext x
      simp only [iteratedDeriv_zero, P, Q, zero_add, iteratedDeriv_one]
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      have hc : Qh ℝ ∞ (fun _ : ℝ => t) := contDiff_const
      have hd := (hc.differentiable_iteratedDeriv j
        (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j) x).hasDerivAt
      have hp := hd.prodMk ((hQd j t ht x).prodMk
        ((hQd (j + 1) t ht x).prodMk (hQd (j + 2) t ht x)))
      simpa only [iteratedDeriv_succ, Nat.add_assoc] using hp.deriv
  have h09 (m : ℕ∞) (hQ : ∀ j : ℕ, Qe ℝ m
      (fun z : ℝ × ℝ => Q j z.1 z.2) S) (k : ℕ) :
      Qe ℝ m (fun z : ℝ × ℝ => iteratedDeriv k (R z.1) z.2) S := by
    have h1g (j : ℕ) : Qe ℝ m
        (fun z : ℝ × ℝ => iteratedDeriv j (P z.1) z.2) S := by
      have hconst : Qe ℝ m
          (fun z : ℝ × ℝ => iteratedDeriv j (fun _ : ℝ => z.1) z.2) S := by
        by_cases hj : j = 0
        · simpa only [iteratedDeriv_const, hj, if_true] using
            (contDiffOn_fst : Qe ℝ m (Prod.fst : ℝ × ℝ → ℝ) S)
        · simpa only [iteratedDeriv_const, hj, if_false] using
            (contDiffOn_const : Qe ℝ m (fun _ : ℝ × ℝ => (0 : ℝ)) S)
      apply (hconst.prodMk ((hQ j).prodMk ((hQ (j + 1)).prodMk (hQ (j + 2))))).congr
      intro z hz
      exact congrFun (b0y j z.1 hz.1) z.2
    exact oiN hU (m := ⊤) (by simp) hΦ
      (fun z hz => (hPs z.1 hz.1).contDiffAt) (fun z hz => anG z.1 hz.1 z.2) h1g
  have hRc (k : ℕ) : Qi
      (fun z : ℝ × ℝ => iteratedDeriv k (R z.1) z.2) S :=
    (h09 0 (fun j => contDiffOn_zero.mpr (qO j)) k).continuousOn
  have hqc : Qi (Function.uncurry q) S := by
    simpa only [iteratedDeriv_zero, Function.uncurry_def, S] using qO 0
  have aFu : Qi (Function.uncurry R) S := by
    simpa only [iteratedDeriv_zero, Function.uncurry_def] using hRc 0
  have hQt (k : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      Qn (fun r => Q k r x) (iteratedDeriv k (R t) x) t := by
    let c := (a + t) / 2
    let d := (t + b) / 2
    have hct : c < t := by dsimp only [c]; linarith [ht.1]
    have htd : t < d := by dsimp only [d]; linarith [ht.2]
    have hcd : c ≤ d := hct.le.trans htd.le
    have hsub : Icc c d ⊆ Ioo a b := by
      intro r hr
      dsimp only [c, d] at hr
      constructor <;> linarith [ht.1, ht.2, hr.1, hr.2]
    have hp : ∀ s ∈ Icc c d, ∀ y,
        q s y = q c y + ∫ r in c..s, R r y := by
      intro s hs y
      have hm : MapsTo (fun r : ℝ => (r, y)) (Icc c s) S :=
        fun r hr => ⟨hsub ⟨hr.1, hr.2.trans hs.2⟩, mem_univ _⟩
      have kZI : Qi (fun r => q r y) (Icc c s) :=
        hqc.comp (continuous_id.prodMk continuous_const).continuousOn hm
      have hZG : Qi (fun r => R r y) (Icc c s) :=
        aFu.comp (continuous_id.prodMk continuous_const).continuousOn hm
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 kZI
        (fun r hr => htime r (hsub ⟨hr.1.le, hr.2.le.trans hs.2⟩) y)
        (ContinuousOn.intervalIntegrable_of_Icc hs.1 hZG)
      rw [hi]
      abel
    have anz := oiO hcd
      (fun r hr => oD r (hsub hr)) (fun r hr => hRs r (hsub hr))
      (fun j => (hRc j).mono (prod_mono hsub Subset.rfl)) hp
    exact (anz k).2 t ⟨hct, htd⟩ x
  let D (k : ℕ) (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] E :=
    (ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv k (R z.1) z.2)).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ (Q (k + 1) z.1 z.2))
  have hdiff (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ S) :
      Qo (fun w : ℝ × ℝ => Q k w.1 w.2) (D k z) z := by
    have hmem : ∀ᶠ w in 𝓝 z, w ∈ S := hS.mem_nhds hz
    have he₁ : ∀ᶠ w in 𝓝 z, Qo (fun t => Q k t w.2)
        (ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv k (R w.1) w.2)) w.1 :=
      hmem.mono fun w hw => (hQt k w.1 hw.1 w.2).hasFDerivAt
    have he₂ : ∀ᶠ w in 𝓝 z, Qo (Q k w.1)
        (ContinuousLinearMap.toSpanSingleton ℝ (Q (k + 1) w.1 w.2)) w.2 :=
      hmem.mono fun w hw => (hQd k w.1 hw.1 w.2).hasFDerivAt
    have hc₁ := (ContinuousLinearMap.toSpanSingletonLIE ℝ E).continuous.comp_continuousOn
      (hRc k)
    have hc₂ := (ContinuousLinearMap.toSpanSingletonLIE ℝ E).continuous.comp_continuousOn
      (qO (k + 1))
    exact (hasStrictFDerivAt_uncurry_coprod (f := Q k)
      (f₁ := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv k (R t) x))
      (f₂ := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (Q (k + 1) t x)) he₁ he₂
      (hc₁.continuousAt (hS.mem_nhds hz)) (hc₂.continuousAt (hS.mem_nhds hz))).hasFDerivAt
  have hall : ∀ m : ℕ, ∀ k : ℕ,
      Qe ℝ m (fun z : ℝ × ℝ => Q k z.1 z.2) S := by
    intro m
    induction m with
    | zero => exact fun k => contDiffOn_zero.mpr (qO k)
    | succ m ih =>
      intro k
      have hD : Qe ℝ m (D k) S := by
        apply contDiffOn_clm_apply.mpr
        intro v
        change Qe ℝ m (fun z : ℝ × ℝ =>
          v.1 • iteratedDeriv k (R z.1) z.2 + v.2 • Q (k + 1) z.1 z.2) S
        exact ((h09 m ih k).const_smul v.1).add ((ih (k + 1)).const_smul v.2)
      have hs := (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS.uniqueDiffOn).mpr
        ⟨by simp, D k, hD, fun z hz => (hdiff k z hz).hasFDerivWithinAt⟩
      simpa only [Nat.cast_add, Nat.cast_one] using hs
  apply contDiffOn_infty.mpr
  intro m
  simpa only [Q, iteratedDeriv_zero, Function.uncurry_def, S] using hall m 0
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.u9
theorem tJF
    {E : Type*} [Qb E] [Qj ℝ E]
    {L : ℝ} (hL : 0 < L) {c : ℝ → E} (hc : Qh ℝ 2 c)
    (hp : Function.Periodic c L) {eps : ℝ} (oQ : 0 < eps) :
    ∃ δ > 0, ∀ r : ℝ → E, Qh ℝ 2 r → Function.Periodic r L →
      ∀ ψ : ℝ → ℝ, Qh ℝ 2 ψ → (∀ x, ψ (x + L) = ψ x + L) →
      (∀ x, ‖r x - c x‖ < δ ∧ ‖deriv r x - deriv c x‖ < δ ∧
        ‖deriv (deriv r) x - deriv (deriv c) x‖ < δ) →
      (∀ x, |ψ x - x| < δ ∧ |deriv ψ x - 1| < δ ∧
        |deriv (deriv ψ) x| < δ) →
      Qh ℝ 2 (fun x => r (ψ x)) ∧ Function.Periodic (fun x => r (ψ x)) L ∧
      ∀ x, ‖r (ψ x) - c x‖ < eps ∧
        ‖deriv (fun y => r (ψ y)) x - deriv c x‖ < eps ∧
        ‖deriv (deriv (fun y => r (ψ y))) x - deriv (deriv c) x‖ < eps := by
  let : Fact (0 < L) := ⟨hL⟩
  have hc1 : Qh ℝ 1 (deriv c) := hc.deriv' (n := 1)
  have hp1 := hp.a2J (hc.differentiable (by norm_num))
  have hp2 := hp1.a2J (hc1.differentiable (by norm_num))
  let J := fun x => (c x, deriv c x, deriv (deriv c) x)
  have k0u : Function.Periodic J L := by
    intro x
    dsimp only [J]
    rw [hp x, hp1 x, hp2 x]
  let f : C(Qy L, E × E × E) := ⟨k0u.lift,
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)).continuous_iff.mpr
      (hc.continuous.prodMk (hc1.continuous.prodMk hc1.continuous_deriv_one))⟩
  have hf (x : ℝ) : f (x : Qy L) = J x := rfl
  let C := 1 + ‖f‖
  have hC : 1 ≤ C := by dsimp [C]; linarith [norm_nonneg f]
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have ojb (x : ℝ) : ‖deriv c x‖ ≤ C := by
    have h := (norm_fst_le (f (x : AddCircle L)).2).trans
      ((norm_snd_le _).trans (f.norm_coe_le_norm (x : AddCircle L)))
    exact h.trans (by dsimp [C]; linarith)
  have tMg (x : ℝ) : ‖deriv (deriv c) x‖ ≤ C := by
    have h := (norm_snd_le (f (x : AddCircle L)).2).trans
      ((norm_snd_le _).trans (f.norm_coe_le_norm (x : AddCircle L)))
    exact h.trans (by dsimp [C]; linarith)
  let η := eps / (16 * (C + 1))
  have hden : 0 < 16 * (C + 1) := by positivity
  have hη : 0 < η := div_pos oQ hden
  have b8W : η * (16 * (C + 1)) = eps := div_mul_cancel₀ _ hden.ne'
  have hnorm : Qm (fun s : ℝ => ‖aAv s f - f‖) :=
    ((epR.comp
      (continuous_id.prodMk continuous_const)).sub continuous_const).norm
  have hzero : ‖aAv 0 f - f‖ < η := by
    have aap : aAv 0 f = f := by
      apply ContinuousMap.ext
      intro x
      change f (x - (0 : Qy L)) = f x
      rw [sub_zero]
    simpa only [aap, sub_self, norm_zero] using hη
  obtain ⟨ρ, hρ, iJ⟩ := Metric.mem_nhds_iff.mp
    (hnorm.continuousAt.eventually (isOpen_Iio.mem_nhds hzero))
  have hmod (s : ℝ) (hs : |s| < ρ) (x : ℝ) : ‖J (x - s) - J x‖ < η := by
    have hn : ‖aAv s f - f‖ < η :=
      iJ (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs)
    have h := ((aAv s f - f).norm_coe_le_norm
      (x : Qy L)).trans_lt hn
    change ‖f ((x : Qy L) - (s : Qy L)) - f (x : Qy L)‖ < η at h
    simpa only [← AddCircle.coe_sub, hf] using h
  let δ := min (1 / 2) (min η (ρ / 2))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min hη (half_pos hρ))
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδη : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hδρ : δ < ρ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
  refine ⟨δ, hδ, ?_⟩
  intro r hr hrp ψ hψ hψp happ agN
  have hr1 : Qh ℝ 1 (deriv r) := hr.deriv' (n := 1)
  have hψ1 : Qh ℝ 1 (deriv ψ) := hψ.deriv' (n := 1)
  have hqd (x : ℝ) : Qn (fun y => r (ψ y))
      (deriv ψ x • deriv r (ψ x)) x :=
    (hr.differentiable (by norm_num) (ψ x)).hasDerivAt.scomp x
      (hψ.differentiable (by norm_num) x).hasDerivAt
  have tMh : deriv (fun y => r (ψ y)) = fun x => deriv ψ x • deriv r (ψ x) :=
    funext fun x => (hqd x).deriv
  have jqW (x : ℝ) : deriv (deriv (fun y => r (ψ y))) x =
      (deriv ψ x) ^ 2 • deriv (deriv r) (ψ x) +
        deriv (deriv ψ) x • deriv r (ψ x) := by
    rw [tMh]
    have hd := ((hψ1.differentiable (by norm_num) x).hasDerivAt).smul
      ((hr1.differentiable (by norm_num) (ψ x)).hasDerivAt.scomp x
        (hψ.differentiable (by norm_num) x).hasDerivAt)
    change Qn (fun y => deriv ψ y • deriv r (ψ y))
      (deriv ψ x • (deriv ψ x • deriv (deriv r) (ψ x)) +
        deriv (deriv ψ) x • deriv r (ψ x)) x at hd
    simpa only [← mul_smul, ← pow_two] using hd.deriv
  refine ⟨hr.comp hψ, ?_, ?_⟩
  · intro x
    change r (ψ (x + L)) = r (ψ x)
    rw [hψp x, hrp (ψ x)]
  intro x
  have hshift := hmod (x - ψ x)
    (by simpa only [abs_sub_comm] using (agN x).1.trans hδρ) x
  rw [sub_sub_cancel] at hshift
  have fda : ‖c (ψ x) - c x‖ < η := (norm_fst_le _).trans_lt hshift
  have h1O : ‖deriv c (ψ x) - deriv c x‖ < η :=
    ((norm_fst_le _).trans (norm_snd_le _)).trans_lt hshift
  have tMi : ‖deriv (deriv c) (ψ x) - deriv (deriv c) x‖ < η :=
    ((norm_snd_le _).trans (norm_snd_le _)).trans_lt hshift
  have kMR : ‖r (ψ x) - c x‖ < 2 * η := by
    have h := (norm_sub_le_norm_sub_add_norm_sub (r (ψ x)) (c (ψ x)) (c x)).trans_lt
      (add_lt_add ((happ (ψ x)).1.trans_le hδη) fda)
    linarith only [h]
  have ojc : ‖deriv r (ψ x) - deriv c x‖ < 2 * η := by
    have h := (norm_sub_le_norm_sub_add_norm_sub (deriv r (ψ x)) (deriv c (ψ x))
      (deriv c x)).trans_lt (add_lt_add ((happ (ψ x)).2.1.trans_le hδη) h1O)
    linarith only [h]
  have tMj : ‖deriv (deriv r) (ψ x) - deriv (deriv c) x‖ < 2 * η := by
    have h := (norm_sub_le_norm_sub_add_norm_sub (deriv (deriv r) (ψ x))
      (deriv (deriv c) (ψ x)) (deriv (deriv c) x)).trans_lt
        (add_lt_add ((happ (ψ x)).2.2.trans_le hδη) tMi)
    linarith only [h]
  let a := deriv ψ x
  let b := deriv (deriv ψ) x
  have ha1 : |a - 1| ≤ δ := (agN x).2.1.le
  have ha : |a| ≤ 2 := by
    rcases abs_le.mp ha1 with ⟨hl, hu⟩
    exact abs_le.mpr ⟨by linarith only [hl, hδ1], by linarith only [hu, hδ1]⟩
  have ha2 : |a ^ 2| ≤ 4 := by rw [abs_pow]; nlinarith only [ha, abs_nonneg a]
  have hasq : |a ^ 2 - 1| ≤ 3 * δ := by
    rw [show a ^ 2 - 1 = (a - 1) * (a + 1) by ring, abs_mul]
    have hap : |a + 1| ≤ 3 := by
      have h := abs_add_le a 1
      norm_num at h
      linarith only [ha, h]
    have h := mul_le_mul ha1 hap (abs_nonneg _) hδ.le
    simpa only [mul_comm] using h
  have hb : |b| ≤ δ := (agN x).2.2.le
  have hCη := mul_le_mul_of_nonneg_right hC hη.le
  have bfj : 2 * η < eps := by nlinarith only [b8W, hCη, hη]
  have cHe : (4 + C) * η < eps := by nlinarith only [b8W, hCη, hη]
  have tMk : (10 + 4 * C) * η < eps := by nlinarith only [b8W, hCη, hη]
  refine ⟨kMR.trans bfj, ?_, ?_⟩
  · rw [(hqd x).deriv]
    have heq : a • deriv r (ψ x) - deriv c x =
        a • (deriv r (ψ x) - deriv c x) + (a - 1) • deriv c x := by module
    change ‖a • deriv r (ψ x) - deriv c x‖ < eps
    rw [heq]
    apply lt_of_le_of_lt (norm_add_le _ _)
    have ht1 : ‖a • (deriv r (ψ x) - deriv c x)‖ ≤ 4 * η := by
      rw [norm_smul, Real.norm_eq_abs]
      have h := mul_le_mul ha ojc.le (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith only [h]
    have ht2 : ‖(a - 1) • deriv c x‖ ≤ C * η := by
      rw [norm_smul, Real.norm_eq_abs]
      have h := mul_le_mul (ha1.trans hδη) (ojb x) (norm_nonneg _) hη.le
      simpa only [mul_comm] using h
    exact (add_le_add ht1 ht2).trans_lt (by nlinarith only [cHe])
  · rw [jqW x]
    have heq : a ^ 2 • deriv (deriv r) (ψ x) + b • deriv r (ψ x) -
        deriv (deriv c) x =
        a ^ 2 • (deriv (deriv r) (ψ x) - deriv (deriv c) x) +
        (a ^ 2 - 1) • deriv (deriv c) x +
        b • (deriv r (ψ x) - deriv c x) + b • deriv c x := by module
    change ‖a ^ 2 • deriv (deriv r) (ψ x) + b • deriv r (ψ x) -
      deriv (deriv c) x‖ < eps
    rw [heq]
    have ht1 : ‖a ^ 2 • (deriv (deriv r) (ψ x) - deriv (deriv c) x)‖ ≤ 8 * η := by
      rw [norm_smul, Real.norm_eq_abs]
      have h := mul_le_mul ha2 tMj.le (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
      nlinarith only [h]
    have ht2 : ‖(a ^ 2 - 1) • deriv (deriv c) x‖ ≤ 3 * C * η := by
      rw [norm_smul, Real.norm_eq_abs]
      have h := mul_le_mul (hasq.trans (mul_le_mul_of_nonneg_left hδη (by norm_num)))
        (tMg x) (norm_nonneg _) (show 0 ≤ 3 * η by positivity)
      nlinarith only [h]
    have ht3 : ‖b • (deriv r (ψ x) - deriv c x)‖ ≤ 2 * η := by
      rw [norm_smul, Real.norm_eq_abs]
      have h := mul_le_mul (hb.trans hδ1) ojc.le (norm_nonneg _) zero_le_one
      simpa only [one_mul] using h
    have ht4 : ‖b • deriv c x‖ ≤ C * η := by
      rw [norm_smul, Real.norm_eq_abs]
      have h := mul_le_mul (hb.trans hδη) (ojb x) (norm_nonneg _) hη.le
      simpa only [mul_comm] using h
    have hsum := (norm_add_le
      (a ^ 2 • (deriv (deriv r) (ψ x) - deriv (deriv c) x) +
        (a ^ 2 - 1) • deriv (deriv c) x + b • (deriv r (ψ x) - deriv c x))
      (b • deriv c x)).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    exact hsum.trans_lt (by nlinarith only [ht1, ht2, ht3, ht4, tMk])
end PoincareMT.u9
end
section
open AddCircle
open scoped ENNReal
namespace PoincareMT.u9
noncomputable def aXX (L : ℝ) (k j : ℕ) (n : ℤ) : ℂ :=
  (Complex.I * (2 * Real.pi * (n : ℝ) / L : ℝ)) ^ j /
    (Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ) ^ (k + 1)
variable {L : ℝ} [Fact (0 < L)]
theorem dzk {k j : ℕ} (hj : j ≤ k) :
    (∀ n : ℤ, ‖aXX L k j n‖ ≤
      1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)) ∧
    Memℓp (aXX L k j) 2 := by
  have hb (n : ℤ) : ‖aXX L k j n‖ ≤
      1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) := by
    let ω : ℝ := 2 * Real.pi * (n : ℝ) / L
    let ρ : ℝ := Real.sqrt (1 + ω ^ 2)
    have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
    have gsh : ρ ^ 2 = 1 + ω ^ 2 := Real.sq_sqrt (by positivity)
    have hρ1 : 1 ≤ ρ := by nlinarith [sq_nonneg ω]
    have aLe : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ1
    have hω : |ω| ≤ ρ := by nlinarith [sq_abs ω, abs_nonneg ω]
    have hpow : |ω| ^ j ≤ ρ ^ k :=
      (pow_le_pow_left₀ (abs_nonneg ω) hω j).trans (pow_le_pow_right₀ hρ1 hj)
    change ‖(Complex.I * (ω : ℂ)) ^ j / (ρ : ℂ) ^ (k + 1)‖ ≤ 1 / ρ
    simp only [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
    calc
      |ω| ^ j / ρ ^ (k + 1) ≤ ρ ^ k / ρ ^ (k + 1) :=
        div_le_div_of_nonneg_right hpow (by positivity)
      _ = 1 / ρ := by rw [pow_succ]; field_simp
  exact ⟨hb, (csf (Fact.out : 0 < L)).mono hb⟩
noncomputable def aAw (k j : ℕ) (hj : j ≤ k) :
    lp (fun _ : ℤ => ℂ) 2 →L[ℂ] C(Qy L, ℂ) :=
  b9U ⟨aXX L k j, (dzk hj).2⟩
theorem hYl (k j : ℕ) (hj : j ≤ k)
    (u : lp (fun _ : ℤ => ℂ) 2) :
    ‖aAw (L := L) k j hj u‖ ≤
      ‖(⟨(fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)),
        csf (Fact.out : 0 < L)⟩ : lp (fun _ : ℤ => ℝ) 2)‖ * ‖u‖ := by
  refine (tMA _ u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
  apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
  intro n
  exact ((dzk hj).1 n).trans (Real.le_norm_self _)
theorem tGR {k j : ℕ} (hj : j < k)
    (u : lp (fun _ : ℤ => ℂ) 2) (x : ℝ) :
    Qn (fun y : ℝ => aAw (L := L) k j hj.le u (y : Qy L))
      (aAw (L := L) k (j + 1) hj u (x : Qy L)) x := by
  have hs (i : ℕ) (hi : i ≤ k) (y : ℝ) :
      HasSum (fun n : ℤ => aXX L k i n * u n *
        fourier n (y : Qy L))
        (aAw (L := L) k i hi u (y : Qy L)) := by
    simpa only [aAw, ContinuousMap.evalCLM_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
      using (ContinuousMap.evalCLM ℂ (y : AddCircle L)).hasSum
        (dlU
          ⟨aXX L k i, (dzk hi).2⟩ u)
  have hm := (dzk (L := L) hj).2.holder 1 (lp.memℓp u)
    (fun _ : ℤ => ContinuousLinearMap.mul ℂ ℂ)
    (fun _ => ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  have hsum : Summable (fun n : ℤ => ‖aXX L k (j + 1) n * u n‖) := by
    simpa using hm.summable
  have hd (n : ℤ) (y : ℝ) :
      Qn (fun z : ℝ => aXX L k j n * u n *
        fourier n (z : Qy L))
        (aXX L k (j + 1) n * u n * fourier n (y : Qy L)) y := by
    convert (hasDerivAt_fourier L n y).const_mul (aXX L k j n * u n)
      using 1 <;> first | rfl | (simp only [aXX, pow_succ,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_intCast]; ring)
  have hbound (n : ℤ) (y : ℝ) :
      ‖aXX L k (j + 1) n * u n * fourier n (y : Qy L)‖ ≤
        ‖aXX L k (j + 1) n * u n‖ := by
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  have d5G := hasDerivAt_tsum hsum hd hbound (hs j hj.le 0).summable x
  have heq : (fun y : ℝ => ∑' n : ℤ,
      aXX L k j n * u n * fourier n (y : Qy L)) =
      (fun y : ℝ => aAw (L := L) k j hj.le u (y : Qy L)) :=
    funext fun y => (hs j hj.le y).tsum_eq
  rw [heq, (hs (j + 1) hj x).tsum_eq] at d5G
  exact d5G
end PoincareMT.u9
end
section
open Set
open scoped ContDiff Topology NNReal
theorem tLh {L H : ℝ}
    (hL : 0 < L) (hH : 0 < H) (X : ℝ → ℝ → ℝ)
    (hX : Qh ℝ 1 (Function.uncurry X))
    (hper : ∀ t, Function.Periodic (X t) L) :
    ∃ ψ : ℝ → ℝ → ℝ, (∀ x, ψ 0 x = x) ∧
      ∀ t ∈ Icc 0 H, ∀ x,
        Qv (fun s => ψ s x) (X t (ψ t x)) (Icc 0 H) t := by
  classical
  let D : ℝ × ℝ → ℝ := fun z => fderiv ℝ (Function.uncurry X) z (0, 1)
  have hD : Qm D :=
    (hX.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hderiv (t x : ℝ) : Qn (X t) (D (t, x)) x := by
    have hd := (hX.differentiable (by norm_num) (t, x)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
    exact hd
  have tLi (t : ℝ) : Function.Periodic (fun x => D (t, x)) L := by
    have hd : Jf ℝ (X t) := fun x => (hderiv t x).differentiableAt
    simpa only [funext (fun x => (hderiv t x).deriv)] using
      (hper t).a2J hd
  have hcompact : Qt (Icc (0 : ℝ) H ×ˢ Icc (0 : ℝ) L) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C0, hC0⟩ := hcompact.exists_bound_of_continuousOn hX.continuous.continuousOn
  obtain ⟨K0, hK0⟩ := hcompact.exists_bound_of_continuousOn hD.continuousOn
  let C : ℝ≥0 := ⟨max C0 0, le_max_right _ _⟩
  let K : ℝ≥0 := ⟨max K0 0, le_max_right _ _⟩
  have dO0 (f : ℝ → ℝ) (hf : Function.Periodic f L) (x : ℝ) :
      f x = f (toIcoMod hL 0 x) := by
    calc
      f x = f (toIcoMod hL 0 x + toIcoDiv hL 0 x • L) :=
        congrArg f (toIcoMod_add_toIcoDiv_zsmul hL 0 x).symm
      _ = f (toIcoMod hL 0 x) := hf.zsmul (toIcoDiv hL 0 x) (toIcoMod hL 0 x)
  have hbound (t : ℝ) (ht : t ∈ Icc 0 H) (x : ℝ) : ‖X t x‖ ≤ C := by
    rw [dO0 (X t) (hper t) x]
    exact (hC0 (t, toIcoMod hL 0 x)
      ⟨ht, (toIcoMod_mem_Ico' hL x).1, (toIcoMod_mem_Ico' hL x).2.le⟩).trans
        (le_max_left C0 0)
  have bfd (t : ℝ) (ht : t ∈ Icc 0 H) (x : ℝ) : ‖D (t, x)‖ ≤ K := by
    rw [dO0 (fun y => D (t, y)) (tLi t) x]
    exact (hK0 (t, toIcoMod hL 0 x)
      ⟨ht, (toIcoMod_mem_Ico' hL x).1, (toIcoMod_mem_Ico' hL x).2.le⟩).trans
        (le_max_left K0 0)
  have zO (t : ℝ) (ht : t ∈ Icc 0 H) : Qq K (X t) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hderiv t x).differentiableAt)
    intro x
    rw [(hderiv t x).deriv]
    exact_mod_cast bfd t ht x
  let R : ℝ≥0 := ⟨C * H + 1, by positivity⟩
  have hex (x : ℝ) : ∃ α : ℝ → ℝ, α 0 = x ∧
      ∀ t ∈ Icc 0 H, Qv α (X t (α t)) (Icc 0 H) t := by
    have jqL : IsPicardLindelof X ⟨0, ⟨le_rfl, hH.le⟩⟩ x R 0 C K := by
      refine ⟨fun t ht => (zO t ht).lipschitzOnWith, ?_,
        fun t ht y _ => hbound t ht y, ?_⟩
      · intro y _
        exact (hX.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      · change (C : ℝ) * max (H - 0) (0 - 0) ≤ (C * H + 1 : ℝ) - 0
        rw [sub_zero, sub_self, max_eq_left hH.le, sub_zero]
        linarith
    exact jqL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α hα0 hα using hex
  exact ⟨fun t x => α x t, hα0, fun t ht x => hα x t ht⟩
end
section
open Filter Set
open scoped ContDiff Topology RealInnerProductSpace
namespace PoincareMT.u9
variable {E : Type*} [Qb E] [Qs ℝ E]
noncomputable def bFd (r : ℝ → E) (rho eps : ℝ)
    (p : ℝ × E) : ℝ := by
  classical
  exact if h : ‖p.2 - r p.1‖ < eps ∧
      ∃ y, |y - p.1| < rho ∧ cfx r (p.2, y) = 0
  then Classical.choose h.2 else p.1
theorem kZ3 {r : ℝ → E} (hr : Qh ℝ ∞ r)
    {m M B rho eps : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hB : 0 ≤ B) (jD : 0 < rho) (oQ : 0 < eps)
    (jG : ∀ s, m ≤ ‖deriv r s‖) (j4 : ∀ s, ‖deriv r s‖ ≤ M)
    (kJ : ∀ s, ‖deriv (deriv r) s‖ ≤ B)
    (cQ : 2 * B * (eps + M * rho) ≤ m ^ 2)
    (aby : 4 * eps * M ≤ m ^ 2 * rho) :
    (∀ p : ℝ × E, ‖p.2 - r p.1‖ < eps →
      |bFd r rho eps p - p.1| < rho ∧
        cfx r (p.2, bFd r rho eps p) = 0) ∧
    (∀ x, bFd r rho eps (x, r x) = x) ∧
    (∀ P : ℝ, 0 < P → Function.Periodic r P → ∀ x z,
      bFd r rho eps (x + P, z) =
        bFd r rho eps (x, z) + P) := by
  classical
  have hroot (p : ℝ × E) (hp : ‖p.2 - r p.1‖ < eps) :
      |bFd r rho eps p - p.1| < rho ∧
        cfx r (p.2, bFd r rho eps p) = 0 := by
    have hunique := jqv hr hm hM hB jD oQ
      jG j4 kJ cQ aby hp
    have hex := hunique.exists
    rw [bFd, dif_pos ⟨hp, hex⟩]
    exact Classical.choose_spec hex
  refine ⟨hroot, ?_, ?_⟩
  · intro x
    have hp : ‖r x - r x‖ < eps := by simpa using oQ
    have hunique := jqv hr hm hM hB jD oQ
      jG j4 kJ cQ aby hp
    exact hunique.unique (hroot (x, r x) hp)
      ⟨by simpa using jD, by simp [cfx]⟩
  · intro P _hP p8 x z
    have tKN (y : ℝ) : deriv r (y + P) = deriv r y := by
      have hshift := ((hr.differentiable (by simp) (y + P)).hasDerivAt).comp_add_const y P
      have cZy : Qn r (deriv r (y + P)) y := by
        exact hshift.congr_of_eventuallyEq (Eventually.of_forall fun s => (p8 s).symm)
      exact cZy.unique (hr.differentiable (by simp) y).hasDerivAt
    have aVp (y : ℝ) :
        cfx r (z, y + P) = cfx r (z, y) := by
      simp only [cfx, p8 y, tKN]
    by_cases hp : ‖z - r x‖ < eps
    · have b5g : ‖z - r (x + P)‖ < eps := by simpa only [p8 x] using hp
      have hunique := jqv hr hm hM hB jD oQ
        jG j4 kJ cQ aby b5g
      apply hunique.unique (hroot (x + P, z) b5g)
      refine ⟨?_, ?_⟩
      · simpa only [add_sub_add_right_eq_sub] using (hroot (x, z) hp).1
      · rw [aVp]
        exact (hroot (x, z) hp).2
    · have b5g : ¬‖z - r (x + P)‖ < eps := by simpa only [p8 x] using hp
      simp only [bFd, hp, b5g, false_and, dite_false]
theorem gr3 [Qd E]
    {r : ℝ → E} (hr : Qh ℝ ∞ r) {m M B rho eps : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hB : 0 ≤ B) (jD : 0 < rho) (oQ : 0 < eps)
    (jG : ∀ s, m ≤ ‖deriv r s‖) (j4 : ∀ s, ‖deriv r s‖ ≤ M)
    (kJ : ∀ s, ‖deriv (deriv r) s‖ ≤ B)
    (cQ : 2 * B * (eps + M * rho) ≤ m ^ 2)
    (aby : 4 * eps * M ≤ m ^ 2 * rho)
    (p : ℝ × E) (hp : ‖p.2 - r p.1‖ < eps) :
    Jc ℝ ∞ (bFd r rho eps) p ∧
    ∀ v : ℝ × E, fderiv ℝ (bFd r rho eps) p v =
      ⟪v.2, deriv r (bFd r rho eps p)⟫ /
        (‖deriv r (bFd r rho eps p)‖ ^ 2 -
          ⟪p.2 - r (bFd r rho eps p),
            deriv (deriv r) (bFd r rho eps p)⟫) := by
  let pi := bFd r rho eps
  let y := pi p
  let D := ‖deriv r y‖ ^ 2 - ⟪p.2 - r y, deriv (deriv r) y⟫
  have hspec := (kZ3 hr hm hM hB jD oQ
    jG j4 kJ cQ aby).1
  have hy := hspec p hp
  have ko : y ∈ Icc (p.1 - rho) (p.1 + rho) := by
    have habs := abs_lt.mp hy.1
    exact ⟨by dsimp [y, pi]; linarith [habs.1], by dsimp [y, pi]; linarith [habs.2]⟩
  have dOZ : m ^ 2 / 2 ≤ D := h0w hr hm hM hB
    jD oQ jG j4 kJ cQ hp ko
  have hD : 0 < D := lt_of_lt_of_le (by positivity) dOZ
  have hH := (oiw hr).contDiffAt (x := (p.2, y))
  have hc : -D ≠ 0 := neg_ne_zero.mpr hD.ne'
  have hinv : ((fderiv ℝ (cfx r) (p.2, y)).comp
      (ContinuousLinearMap.inr ℝ E ℝ)).IsInvertible := by
    rw [tKb hr]
    have hscalar : -‖deriv r y‖ ^ 2 + ⟪p.2 - r y, deriv (deriv r) y⟫ = -D := by
      dsimp [D]
      ring
    rw [hscalar]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := (-D)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · apply ContinuousLinearMap.ext
      intro s
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hc, one_smul]
    · apply ContinuousLinearMap.ext
      intro s
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
  let q := hH.implicitFunction (by simp) hinv
  have jqD : q p.2 = y := hH.implicitFunction_apply_self (by simp) hinv
  have c8b : ContDiffAt ℝ ∞ q p.2 := hH.contDiffAt_implicitFunction (by simp) hinv
  have hH0 : cfx r (p.2, y) = 0 := hy.2
  have ajO : ∀ᶠ z in 𝓝 p.2, cfx r (z, q z) = 0 := by
    simpa only [hH0] using hH.eventually_apply_implicitFunction (by simp) hinv
  have hdom : ∀ᶠ p' : ℝ × E in 𝓝 p, ‖p'.2 - r p'.1‖ < eps :=
    (continuousAt_snd.sub (hr.continuous.continuousAt.comp continuousAt_fst)).norm.eventually_lt
      continuousAt_const hp
  have dzr : ∀ᶠ p' : ℝ × E in 𝓝 p, |q p'.2 - p'.1| < rho :=
    ((c8b.continuousAt.comp continuousAt_snd).sub continuousAt_fst).abs.eventually_lt
      continuousAt_const (by change |q p.2 - p.1| < rho; rw [jqD]; exact hy.1)
  have hagree : pi =ᶠ[𝓝 p] fun p' => q p'.2 := by
    filter_upwards [hdom, dzr, continuousAt_snd.eventually ajO] with p' hp' hw hz
    exact (jqv hr hm hM hB jD oQ jG j4
      kJ cQ aby hp').unique (hspec p' hp') ⟨hw, hz⟩
  have h07 : Jc ℝ ∞ pi p :=
    (c8b.comp p contDiffAt_snd).congr_of_eventuallyEq hagree
  refine ⟨h07, ?_⟩
  intro v
  let l : ℝ → ℝ × E := fun s => p + s • v
  let d := fderiv ℝ pi p v
  have hl : Qn l v 0 := by
    simpa only [l, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have oiG : Qn (fun s => pi (l s)) d 0 := by
    have hf := (h07.differentiableAt (by simp)).hasFDerivAt
    have hf' : Qo pi (fderiv ℝ pi p) (l 0) := by
      simpa only [l, zero_smul, add_zero] using hf
    exact hf'.comp_hasDerivAt 0 hl
  have tKO : Qn (fun s => (l s).2) v.2 0 := by
    change Qn (fun s => p.2 + s • v.2) v.2 0
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add p.2
  have hr₁ := (contDiff_infty_iff_deriv.mp hr).1
  have hr₂ := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hr).2).1
  have tKP : Qn (fun s => r (pi (l s))) (d • deriv r y) 0 := by
    have hf : Qn r (deriv r y) (pi (l 0)) := by
      simpa only [l, zero_smul, add_zero] using (hr₁ y).hasDerivAt
    exact hf.scomp (𝕜 := ℝ) 0 oiG
  have tKQ : Qn (fun s => deriv r (pi (l s))) (d • deriv (deriv r) y) 0 := by
    have hf : Qn (deriv r) (deriv (deriv r) y) (pi (l 0)) := by
      simpa only [l, zero_smul, add_zero] using (hr₂ y).hasDerivAt
    exact hf.scomp (𝕜 := ℝ) 0 oiG
  have hres : Qn (fun s => cfx r ((l s).2, pi (l s)))
      (⟪v.2 - d • deriv r y, deriv r y⟫ +
        ⟪p.2 - r y, d • deriv (deriv r) y⟫) 0 := by
    simpa only [cfx, Pi.sub_apply, l, zero_smul, add_zero, add_comm] using
      (tKO.sub tKP).inner ℝ tKQ
  have tKR : ∀ᶠ s in 𝓝 (0 : ℝ), ‖(l s).2 - r (l s).1‖ < eps := by
    have hlim : Tendsto l (𝓝 0) (𝓝 p) := by
      have hcenter : l 0 = p := by simp only [l, zero_smul, add_zero]
      exact hcenter ▸ hl.continuousAt.tendsto
    exact hlim.eventually hdom
  have hzero : (fun s => cfx r ((l s).2, pi (l s))) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ) := by
    filter_upwards [tKR] with s hs
    exact (hspec (l s) hs).2
  have heq := hres.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  have cOt : ⟪v.2 - d • deriv r y, deriv r y⟫ +
      ⟪p.2 - r y, d • deriv (deriv r) y⟫ = ⟪v.2, deriv r y⟫ - d * D := by
    dsimp [D]
    simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  change d = ⟪v.2, deriv r y⟫ / D
  apply (eq_div_iff hD.ne').2
  rw [cOt] at heq
  linarith
end PoincareMT.u9
end
section
noncomputable section
open Set
open scoped Manifold ContDiff
namespace Poincare.Geometry.Euclidean
variable {E : Type*} [Qb E] [Qs Real E]
  [FiniteDimensional Real E] {v : E}
def arS (hv : ‖v‖ = 1) :
    Diffeomorph 𝓘(Real, E) 𝓘(Real, E) E E ∞ :=
  agE hv 0 (-1) (by norm_num)
    (Diffeomorph.refl 𝓘(Real, (Real ∙ v)ᗮ) (Real ∙ v)ᗮ ∞)
@[simp] theorem aWU (hv : ‖v‖ = 1) (x : E) :
    inner Real v (arS hv x) = -inner Real v x := by
  exact (bKP hv 0 (-1) (by norm_num) _ x).trans (by ring)
@[simp] theorem jfx (hv : ‖v‖ = 1) (x : E) :
    (Real ∙ v)ᗮ.orthogonalProjectionOnto (arS hv x) =
      (Real ∙ v)ᗮ.orthogonalProjectionOnto x := by
  exact dxg hv 0 (-1) (by norm_num) _ x
@[simp] theorem cF9 (hv : ‖v‖ = 1) (x : E) :
    arS hv (arS hv x) = x := by
  apply (aDg hv).symm.injective
  apply Prod.ext
  · change inner Real v (arS hv (arS hv x)) = inner Real v x
    simp
  · change (Real ∙ v)ᗮ.orthogonalProjectionOnto (arS hv (arS hv x)) =
      (Real ∙ v)ᗮ.orthogonalProjectionOnto x
    simp
@[simp] theorem emV (hv : ‖v‖ = 1)
    (t : Real) (x : (Real ∙ v)ᗮ) :
    arS hv (t • v + (x : E)) = (-t) • v + (x : E) := by
  rw [arS, bgG]
  simp [inner_add_right, inner_smul_right, hv,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self v)]
@[simp] theorem szP (hv : ‖v‖ = 1)
    (c s : Real) (hs : s ≠ 0)
    (A : Diffeomorph 𝓘(Real, (Real ∙ v)ᗮ) 𝓘(Real, (Real ∙ v)ᗮ)
      (Real ∙ v)ᗮ (Real ∙ v)ᗮ ∞) (x : E) :
    arS hv (agE hv c s hs A x) =
      agE hv (-c) (-s) (neg_ne_zero.mpr hs) A x := by
  rw [bgG, emV,
    bgG]
  congr 2
  ring
theorem fC4 (hv : ‖v‖ = 1)
    (c s : Real) (hs : s ≠ 0)
    (A : Diffeomorph 𝓘(Real, (Real ∙ v)ᗮ) 𝓘(Real, (Real ∙ v)ᗮ)
      (Real ∙ v)ᗮ (Real ∙ v)ᗮ ∞) (S : Set E) :
    arS hv '' (agE hv c s hs A '' S) =
      agE hv (-c) (-s) (neg_ne_zero.mpr hs) A '' S := by
  rw [image_image]
  apply image_congr
  intro x _
  exact szP hv c s hs A x
end Poincare.Geometry.Euclidean
end
end
section
namespace PoincareMT
instance cSk : Setoid aZ where
  r x y := x = y ∨ x = -y
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x; exact Or.inl rfl
    · intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h]; simp)
    · intro x y z hxy hyz
      rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
      · exact Or.inl (hxy.trans hyz)
      · exact Or.inr (by simpa [hxy] using hyz)
      · exact Or.inr (by simpa [hyz] using hxy)
      · exact Or.inl (by rw [hxy, hyz]; simp)
abbrev aSh := Quotient cSk
end PoincareMT
end
section
set_option autoImplicit true
namespace PoincareMT.M10
export PoincareMT.abG (isl)
end PoincareMT.M10
end
