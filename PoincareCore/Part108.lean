/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.EquivFin
import PoincareCore.Part105
import PoincareCore.Part106
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => NormedAddCommGroup
local notation:max "Qg" => IsManifold
local notation:max "Qh" => LocallyCompactSpace
local notation:max "Qi" => MeasurableSpace
local notation:max "Qj" => OpenPartialHomeomorph
local notation:max "Qk" => HasDerivAt
local notation:max "Ql" => ContMDiff
local notation:max "Qm" => IsCompact
local notation:max "Qn" => NormedSpace
local notation:max "Qo" => ContDiffOn
local notation:max "Qp" => BorelSpace
local notation:max "Qq" => ContDiff
local notation:max "Qr" => ContinuousOn
local notation:max "Qs" => HasDerivWithinAt
local notation:max "Qt" => HasCompactSupport
local notation:max "Qu" => ContDiffAt
local notation:max "Qv" => DifferentiableAt
local notation:max "Qw" => MeasurableSet
local notation:max "Qx" => SimplyConnectedSpace
local notation:max "Qy" => PreconnectedSpace
local notation:max "Qz" => Continuous
local notation:max "Ja" => ConnectedSpace
local notation:max "Jb" => IsContinuousRiemannianBundle
local notation:max "Jc" => MDifferentiableAt
local notation:max "Jd" => LipschitzOnWith
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {X : Type u} [Qb X] [T2Space X]
theorem aeR5
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (A : Compacts U) (B : Compacts V) (S : Compacts ↥(U ∩ V)) :
    ∃ (A' : Compacts U) (B' : Compacts V), A ≤ A' ∧ B ≤ B' ∧
      (bKF U V hU) '' (S : Set ↥(U ∩ V)) ⊆
        (c6U U V hU hV A' B' : Set ↥(U ∪ V)) := by
  refine ⟨A ⊔ S.map (bZp U V hU)
    (bZp U V hU).continuous,
    B ⊔ S.map (bRG U V hV)
      (bRG U V hV).continuous,
    le_sup_left, le_sup_left, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  constructor
  · exact ⟨bZp U V hU x,
      Or.inr ⟨x, hx, rfl⟩, rfl⟩
  · exact ⟨bRG U V hV x,
      Or.inr ⟨x, hx, rfl⟩, Subtype.ext rfl⟩
set_option backward.isDefEq.respectTransparency false in
theorem aeR0
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (A : Compacts U) (B : Compacts V) (q : Nat)
    (a : aRE
      (bim U V hU hV A B : Set ↥(U ∪ V)) q)
    (ha : cd1 U V hU hV A B q a = 0) :
    ∃ (A' : Compacts U) (B' : Compacts V) (hA : A ≤ A') (hB : B ≤ B'),
      bN5
        (A'.map (aMQ U V hU)
          (aMQ U V hU).continuous : Set ↥(U ∪ V))
        (B'.map (aMb U V hV)
          (aMb U V hV).continuous : Set ↥(U ∪ V))
        (Compacts.isCompact _).isClosed (Compacts.isCompact _).isClosed q
        (arR
          (g5j U V hU hV hA hB) q a) = 0 := by
  let K := A.map (aMQ U V hU)
    (aMQ U V hU).continuous
  let L := B.map (aMb U V hV)
    (aMb U V hV).continuous
  let d := bN5 (K : Set ↥(U ∪ V)) (L : Set ↥(U ∪ V))
    K.isCompact.isClosed L.isCompact.isClosed q
  change cNQ
    (bKF U V hU)
    (cXP U V hU hV)
    (c6U U V hU hV A B)
    (eGH U V hU hV A B) (q + 1)
    (d a) = 0 at ha
  obtain ⟨S, hRS, hzero⟩ :=
    (aeR6 _ _ _ _ _ _).mp ha
  obtain ⟨A', B', hA, hB, hS⟩ :=
    aeR5 U V hU hV A B S
  refine ⟨A', B', hA, hB, ?_⟩
  let K' := A'.map (aMQ U V hU)
    (aMQ U V hU).continuous
  let L' := B'.map (aMb U V hV)
    (aMb U V hV).continuous
  have hK : (K : Set ↥(U ∪ V)) ⊆ K' := image_mono hA
  have hL : (L : Set ↥(U ∪ V)) ⊆ L' := image_mono hB
  have hn := congrArg (fun k => k.hom a)
    (skT hK hL
      K.isCompact.isClosed L.isCompact.isClosed K'.isCompact.isClosed L'.isCompact.isClosed q)
  have hz : arR
      (inter_subset_inter hK hL) (q + 1) (d a) = 0 := by
    have he := congrArg (fun k => k.hom (d a))
      (c6T hRS hS (q + 1))
    have h0 := congrArg (arR hS (q + 1)).hom hzero
    exact he.symm.trans (h0.trans (map_zero _))
  exact hn.symm.trans hz
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {Y : Type u} [Qb Y] [T2Space Y] [RegularSpace Y]
  [Qh Y]
theorem slV
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    [Qh ↥(U ∩ V)] [Qh U]
    [Qh V]
    (hDY : ∀ L : Set Y, Qm L → aTK L 3)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (alY : ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
      ∃ c : aiG B 3, ∀ z : Y, ∀ hz : z ∈ B,
        ahH (singleton_subset_iff.mpr hz) 3 c = ade z) :
    a7q
        (an8 (U ∩ V) hDY (hU.inter hV))
        (akm (hU.inter hV) ade)
        (an9 (hU.inter hV) ade alY) ≫
      cdV U V 1 =
    cjW U V hU hV 2 ≫
      biprod.map
        (a7q
          (an8 U hDY hU)
          (akm hU ade)
          (an9 hU ade alY))
        (a7q
          (an8 V hDY hV)
          (akm hV ade)
          (an9 hV ade alY)) := by
  apply biprod.hom_ext
  · have hn := fB4
        (an8 (U ∩ V) hDY (hU.inter hV))
        (an8 U hDY hU)
        (akm (hU.inter hV) ade)
        (akm hU ade)
        (an9 (hU.inter hV) ade alY)
        (an9 hU ade alY)
        (bZp U V hU)
        (dwL U V hU hV)
        (slT U V hU hV hDY ade alY)
    have hchain :
        homologyMap (aju.map
          (TopCat.ofHom (bZp U V hU))) 1 =
          homologyMap (aCF
            (Set.inter_subset_left : U ∩ V ⊆ U)) 1 := by
      rfl
    rw [hchain] at hn
    simpa [cdV,
      cjW, Category.assoc] using hn
  · have hn := fB4
          (an8 (U ∩ V) hDY (hU.inter hV))
          (an8 V hDY hV)
          (akm (hU.inter hV) ade)
          (akm hV ade)
          (an9 (hU.inter hV) ade alY)
          (an9 hV ade alY)
          (bRG U V hV)
          (djk U V hU hV)
          (slU U V hU hV hDY ade alY)
    have hchain :
        homologyMap (aju.map
          (TopCat.ofHom (bRG U V hV))) 1 =
          homologyMap (aCF
            (Set.inter_subset_right : U ∩ V ⊆ V)) 1 := by
      rfl
    rw [hchain] at hn
    have dPn := congrArg Neg.neg hn
    simpa [cdV,
      cjW, Category.assoc,
      Preadditive.neg_comp, Preadditive.comp_neg] using dPn
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {Y : Type u} [Qb Y] [T2Space Y] [RegularSpace Y]
  [Qh Y]
theorem aeS4
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    [Qh U] [Qh V]
    [Qh ↥(U ∪ V)]
    (hDY : ∀ L : Set Y, Qm L → aTK L 3)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (alY : ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
      ∃ c : aiG B 3, ∀ z : Y, ∀ hz : z ∈ B,
        ahH (singleton_subset_iff.mpr hz) 3 c = ade z) :
    b4c U V hU hV 1 ≫
        bJW
          (an8 (U ∪ V) hDY (hU.union hV))
          (akm (hU.union hV) ade)
          (an9 (hU.union hV) ade alY) =
      biprod.map
        (bJW
          (an8 U hDY hU)
          (akm hU ade)
          (an9 hU ade alY))
        (bJW
          (an8 V hDY hV)
          (akm hV ade)
          (an9 hV ade alY)) ≫
      b39 U V 2 := by
  apply biprod.hom_ext'
  · have hn := kES
        (an8 U hDY hU)
        (an8 (U ∪ V) hDY (hU.union hV))
        (akm hU ade)
        (akm (hU.union hV) ade)
        (an9 hU ade alY)
        (an9 (hU.union hV) ade alY)
        (aMQ U V hU)
        (djl U V hU hV)
        (nJ9 U V hU hV hDY ade alY)
    have hchain :
        homologyMap (aju.map
          (TopCat.ofHom (aMQ U V hU))) 2 =
          homologyMap (aCF
            (Set.subset_union_left : U ⊆ U ∪ V)) 2 := by
      rfl
    rw [hchain] at hn
    simpa [b4c, b39,
      Category.assoc] using hn.symm
  · have hn := kES
        (an8 V hDY hV)
        (an8 (U ∪ V) hDY (hU.union hV))
        (akm hV ade)
        (akm (hU.union hV) ade)
        (an9 hV ade alY)
        (an9 (hU.union hV) ade alY)
        (aMb U V hV)
        (dwM U V hU hV)
        (nKa U V hU hV hDY ade alY)
    have hchain :
        homologyMap (aju.map
          (TopCat.ofHom (aMb U V hV))) 2 =
          homologyMap (aCF
            (Set.subset_union_right : V ⊆ U ∪ V)) 2 := by
      rfl
    rw [hchain] at hn
    simpa [b4c, b39,
      Category.assoc] using hn.symm
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {Y : Type u} [Qb Y] [T2Space Y] [RegularSpace Y]
  [Qh Y]
theorem slS
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    [Qh ↥(U ∩ V)] [Qh U]
    [Qh V]
    (hDY : ∀ L : Set Y, Qm L → aTK L 3)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (alY : ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
      ∃ c : aiG B 3, ∀ z : Y, ∀ hz : z ∈ B,
        ahH (singleton_subset_iff.mpr hz) 3 c = ade z) :
    beP
        (an8 (U ∩ V) hDY (hU.inter hV))
        (akm (hU.inter hV) ade)
        (an9 (hU.inter hV) ade alY) ≫
      cdV U V 0 =
    cjW U V hU hV 3 ≫
      biprod.map
        (beP
          (an8 U hDY hU)
          (akm hU ade)
          (an9 hU ade alY))
        (beP
          (an8 V hDY hV)
          (akm hV ade)
          (an9 hV ade alY)) := by
  apply biprod.hom_ext
  · have hn := fB3
        (an8 (U ∩ V) hDY (hU.inter hV))
        (an8 U hDY hU)
        (akm (hU.inter hV) ade)
        (akm hU ade)
        (an9 (hU.inter hV) ade alY)
        (an9 hU ade alY)
        (bZp U V hU)
        (dwL U V hU hV)
        (slT U V hU hV hDY ade alY)
    have hchain :
        homologyMap (aju.map
          (TopCat.ofHom (bZp U V hU))) 0 =
          homologyMap (aCF
            (Set.inter_subset_left : U ∩ V ⊆ U)) 0 := by
      rfl
    rw [hchain] at hn
    simpa [cdV,
      cjW, Category.assoc] using hn
  · have hn := fB3
        (an8 (U ∩ V) hDY (hU.inter hV))
        (an8 V hDY hV)
        (akm (hU.inter hV) ade)
        (akm hV ade)
        (an9 (hU.inter hV) ade alY)
        (an9 hV ade alY)
        (bRG U V hV)
        (djk U V hU hV)
        (slU U V hU hV hDY ade alY)
    have hchain :
        homologyMap (aju.map
          (TopCat.ofHom (bRG U V hV))) 0 =
          homologyMap (aCF
            (Set.inter_subset_right : U ∩ V ⊆ V)) 0 := by
      rfl
    rw [hchain] at hn
    have dPn := congrArg Neg.neg hn
    simpa [cdV,
      cjW, Category.assoc,
      Preadditive.neg_comp, Preadditive.comp_neg] using dPn
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {Y : Type u} [Qb Y] [T2Space Y] [RegularSpace Y]
  [Qh Y]
theorem aeS3
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    [Qh U] [Qh V]
    [Qh ↥(U ∪ V)]
    (hDY : ∀ L : Set Y, Qm L → aTK L 3)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (alY : ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
      ∃ c : aiG B 3, ∀ z : Y, ∀ hz : z ∈ B,
        ahH (singleton_subset_iff.mpr hz) 3 c = ade z) :
    b4c U V hU hV 3 ≫
        beP
          (an8 (U ∪ V) hDY (hU.union hV))
          (akm (hU.union hV) ade)
          (an9 (hU.union hV) ade alY) =
      biprod.map
        (beP
          (an8 U hDY hU)
          (akm hU ade)
          (an9 hU ade alY))
        (beP
          (an8 V hDY hV)
          (akm hV ade)
          (an9 hV ade alY)) ≫
      b39 U V 0 := by
  apply biprod.hom_ext'
  · have hn := fB3
        (an8 U hDY hU)
        (an8 (U ∪ V) hDY (hU.union hV))
        (akm hU ade)
        (akm (hU.union hV) ade)
        (an9 hU ade alY)
        (an9 (hU.union hV) ade alY)
        (aMQ U V hU)
        (djl U V hU hV)
        (nJ9 U V hU hV hDY ade alY)
    have hchain :
        homologyMap (aju.map
          (TopCat.ofHom (aMQ U V hU))) 0 =
          homologyMap (aCF
            (Set.subset_union_left : U ⊆ U ∪ V)) 0 := by
      rfl
    rw [hchain] at hn
    simpa [b4c, b39,
      Category.assoc] using hn.symm
  · have hn := fB3
        (an8 V hDY hV)
        (an8 (U ∪ V) hDY (hU.union hV))
        (akm hV ade)
        (akm (hU.union hV) ade)
        (an9 hV ade alY)
        (an9 (hU.union hV) ade alY)
        (aMb U V hV)
        (dwM U V hU hV)
        (nKa U V hU hV hDY ade alY)
    have hchain :
        homologyMap (aju.map
          (TopCat.ofHom (aMb U V hV))) 0 =
          homologyMap (aCF
            (Set.subset_union_right : V ⊆ U ∪ V)) 0 := by
      rfl
    rw [hchain] at hn
    simpa [b4c, b39,
      Category.assoc] using hn.symm
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {Y : Type u} [Qb Y] [T2Space Y] [RegularSpace Y]
  [Qh Y]
theorem aeTa
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    [Qh U] [Qh V]
    [Qh ↥(U ∪ V)]
    (hDY : ∀ L : Set Y, Qm L → aTK L 3)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (alY : ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
      ∃ c : aiG B 3, ∀ z : Y, ∀ hz : z ∈ B,
        ahH (singleton_subset_iff.mpr hz) 3 c = ade z) :
    b4c U V hU hV 2 ≫
        a7q
          (an8 (U ∪ V) hDY (hU.union hV))
          (akm (hU.union hV) ade)
          (an9 (hU.union hV) ade alY) =
      biprod.map
        (a7q
          (an8 U hDY hU)
          (akm hU ade)
          (an9 hU ade alY))
        (a7q
          (an8 V hDY hV)
          (akm hV ade)
          (an9 hV ade alY)) ≫
      b39 U V 1 := by
  apply biprod.hom_ext'
  · have hn := fB4
        (an8 U hDY hU)
        (an8 (U ∪ V) hDY (hU.union hV))
        (akm hU ade)
        (akm (hU.union hV) ade)
        (an9 hU ade alY)
        (an9 (hU.union hV) ade alY)
        (aMQ U V hU)
        (djl U V hU hV)
        (nJ9 U V hU hV hDY ade alY)
    have hchain :
        homologyMap (aju.map
          (TopCat.ofHom (aMQ U V hU))) 1 =
          homologyMap (aCF
            (Set.subset_union_left : U ⊆ U ∪ V)) 1 := by
      rfl
    rw [hchain] at hn
    simpa [b4c, b39,
      Category.assoc] using hn.symm
  · have hn := fB4
        (an8 V hDY hV)
        (an8 (U ∪ V) hDY (hU.union hV))
        (akm hV ade)
        (akm (hU.union hV) ade)
        (an9 hV ade alY)
        (an9 (hU.union hV) ade alY)
        (aMb U V hV)
        (dwM U V hU hV)
        (nKa U V hU hV hDY ade alY)
    have hchain :
        homologyMap (aju.map
          (TopCat.ofHom (aMb U V hV))) 1 =
          homologyMap (aCF
            (Set.subset_union_right : V ⊆ U ∪ V)) 1 := by
      rfl
    rw [hchain] at hn
    simpa [b4c, b39,
      Category.assoc] using hn.symm
end Poincare.Topology
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Poincare.Analysis.Elliptic
variable {X : Type*} [Qi X] {μ : Measure X}
theorem p4j
    {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ᶠ k in atTop, Integrable (f k) μ) (hg : Integrable g μ)
    (hfg : Tendsto (fun k => ∫ x, |f k x - g x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, f k x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hfg
  filter_upwards [hf] with k hk
  rw [← integral_sub hk hg]
  exact norm_integral_le_integral_norm _
theorem yA8
    {f : ℕ → X → ℝ} {g φ : X → ℝ} {C : ℝ}
    (hf : ∀ᶠ k in atTop, Integrable (f k) μ) (hg : Integrable g μ)
    (hφ : AEStronglyMeasurable φ μ) (hφb : ∀ᵐ x ∂μ, |φ x| ≤ C)
    (hfg : Tendsto (fun k => ∫ x, |f k x - g x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, φ x * f k x ∂μ) atTop (𝓝 (∫ x, φ x * g x ∂μ)) := by
  apply p4j
    (hf.mono fun _ hk => hk.bdd_mul hφ hφb) (hg.bdd_mul hφ hφb)
  exact kCH
    (Eventually.of_forall fun _ => hφ) hφ
    (Eventually.of_forall fun _ => hφb) hφb
    (Eventually.of_forall fun _ => tendsto_const_nhds) hf hg hfg
end Poincare.Analysis.Elliptic
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace Poincare.Analysis.Elliptic
theorem kCI
    {X ι : Type*} [Qi X] {μ : Measure X}
    (s : Finset ι) {f : ℕ → ι → X → ℝ}
    (hf : ∀ i ∈ s, ∀ᶠ k in atTop, Integrable (f k i) μ)
    (hlim : ∀ i ∈ s, Tendsto (fun k => ∫ x, |f k i x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, |∑ i ∈ s, f k i x| ∂μ) atTop (𝓝 0) := by
  have hb : ∀ᶠ k in atTop,
      (∫ x, |∑ i ∈ s, f k i x| ∂μ) ≤ ∑ i ∈ s, ∫ x, |f k i x| ∂μ := by
    filter_upwards [s.eventually_all.mpr hf] with k hk
    calc
      _ ≤ ∫ x, ∑ i ∈ s, |f k i x| ∂μ :=
        integral_mono (integrable_finsetSum s hk).norm
          (integrable_finsetSum s (fun i hi => (hk i hi).norm))
          (fun x => Finset.abs_sum_le_sum_abs _ _)
      _ = _ := integral_finsetSum s (fun i hi => (hk i hi).norm)
  apply squeeze_zero' (Eventually.of_forall fun k => integral_nonneg fun x => abs_nonneg _) hb
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum s hlim
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem yBc
    {O : Set E} (hO : IsOpen O) [IsFiniteMeasure (volume.restrict O)]
    {u : E → ℝ} {L : ℝ≥0} (hu : Jd L u O)
    {A : E → Fin d → Fin d → ℝ}
    (hA : ∀ i j, MemLp (fun x => A x i j) ∞ (volume.restrict O)) :
    IntegrableOn (fun x => ∑ i, ∑ j, A x i j *
      fderiv ℝ u x (EuclideanSpace.single j 1) *
      fderiv ℝ u x (EuclideanSpace.single i 1)) O := by
  have hd (i : Fin d) : MemLp (fun x => fderiv ℝ u x (EuclideanSpace.single i 1))
      2 (volume.restrict O) :=
    (Poincare.Analysis.Sobolev.Weak.b0L hO hu _).mono_exponent le_top
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  simpa only [Pi.mul_def, mul_assoc] using
    ((hd j).integrable_mul (hd i)).mul_of_top_right (hA i j)
theorem aenl
    {O U : Set E} (hO : IsOpen O) (hU : IsOpen U) (hUO : U ⊆ O)
    [IsFiniteMeasure (volume.restrict U)]
    {u : ℕ → E → ℝ} {v : E → ℝ} {L : ℝ≥0}
    (hu : ∀ᶠ k in atTop, Jd L (u k) O)
    (hv : Jd L v O) (i j : Fin d)
    (hi : Tendsto (fun k => ∫ x in U,
      (fderiv ℝ (u k) x (EuclideanSpace.single i 1) -
        fderiv ℝ v x (EuclideanSpace.single i 1)) ^ 2) atTop (𝓝 0))
    (hj : Tendsto (fun k => ∫ x in U,
      (fderiv ℝ (u k) x (EuclideanSpace.single j 1) -
        fderiv ℝ v x (EuclideanSpace.single j 1)) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in U,
      |fderiv ℝ (u k) x (EuclideanSpace.single i 1) *
          fderiv ℝ (u k) x (EuclideanSpace.single j 1) -
        fderiv ℝ v x (EuclideanSpace.single i 1) *
          fderiv ℝ v x (EuclideanSpace.single j 1)|) atTop (𝓝 0) := by
  have hum (a : Fin d) : ∀ᶠ k in atTop,
      MemLp (fun x => fderiv ℝ (u k) x (EuclideanSpace.single a 1))
        2 (volume.restrict U) := hu.mono fun k hk =>
    (Poincare.Analysis.Sobolev.Weak.b0L
      hU (hk.mono hUO) _).mono_exponent le_top
  have hvm (a : Fin d) :
      MemLp (fun x => fderiv ℝ v x (EuclideanSpace.single a 1))
        2 (volume.restrict U) :=
    (Poincare.Analysis.Sobolev.Weak.b0L
      hU (hv.mono hUO) _).mono_exponent le_top
  apply aenb
    (hum i) (hum j) (hvm i) (hvm j) (L := (L : ℝ)) ?_ ?_ hi hj
  · filter_upwards [hu] with k hk
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact fpp hO hk (hUO hx) j
  · filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact fpp hO hv (hUO hx) i
theorem yBn
    {O U : Set E} (hO : IsOpen O) (hU : IsOpen U) (hUO : U ⊆ O)
    [IsFiniteMeasure (volume.restrict U)]
    {u : ℕ → E → ℝ} {v : E → ℝ} {L : ℝ≥0}
    (hu : ∀ᶠ k in atTop, Jd L (u k) O)
    (hv : Jd L v O)
    {A : ℕ → E → Fin d → Fin d → ℝ} {B : E → Fin d → Fin d → ℝ} {C : ℝ}
    (hA : ∀ᶠ k in atTop, ∀ i j, AEStronglyMeasurable (fun x => A k x i j)
      (volume.restrict U))
    (hB : ∀ i j, AEStronglyMeasurable (fun x => B x i j) (volume.restrict U))
    (hAb : ∀ᶠ k in atTop, ∀ i j, ∀ᵐ x ∂volume.restrict U, |A k x i j| ≤ C)
    (hBb : ∀ i j, ∀ᵐ x ∂volume.restrict U, |B x i j| ≤ C)
    (a0q : ∀ i j, ∀ᵐ x ∂volume.restrict U,
      Tendsto (fun k => A k x i j) atTop (𝓝 (B x i j)))
    (hlim : ∀ i, Tendsto (fun k => ∫ x in U,
      (fderiv ℝ (u k) x (EuclideanSpace.single i 1) -
        fderiv ℝ v x (EuclideanSpace.single i 1)) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in U,
      |(∑ i, ∑ j, A k x i j * fderiv ℝ (u k) x (EuclideanSpace.single j 1) *
          fderiv ℝ (u k) x (EuclideanSpace.single i 1)) -
        ∑ i, ∑ j, B x i j * fderiv ℝ v x (EuclideanSpace.single j 1) *
          fderiv ℝ v x (EuclideanSpace.single i 1)|) atTop (𝓝 0) := by
  let D (k : ℕ) (i j : Fin d) (x : E) :=
    A k x i j * fderiv ℝ (u k) x (EuclideanSpace.single j 1) *
        fderiv ℝ (u k) x (EuclideanSpace.single i 1) -
      B x i j * fderiv ℝ v x (EuclideanSpace.single j 1) *
        fderiv ℝ v x (EuclideanSpace.single i 1)
  have hum (a : Fin d) : ∀ᶠ k in atTop,
      MemLp (fun x => fderiv ℝ (u k) x (EuclideanSpace.single a 1))
        2 (volume.restrict U) := hu.mono fun k hk =>
    (Poincare.Analysis.Sobolev.Weak.b0L
      hU (hk.mono hUO) _).mono_exponent le_top
  have hvm (a : Fin d) :
      MemLp (fun x => fderiv ℝ v x (EuclideanSpace.single a 1))
        2 (volume.restrict U) :=
    (Poincare.Analysis.Sobolev.Weak.b0L
      hU (hv.mono hUO) _).mono_exponent le_top
  have hDi (i j : Fin d) : ∀ᶠ k in atTop, Integrable (D k i j) (volume.restrict U) := by
    filter_upwards [hum i, hum j, hA, hAb] with k hki hkj hkA hkb
    simpa only [D, mul_assoc, Pi.mul_def, Pi.sub_def] using
      ((hkj.integrable_mul hki).bdd_mul (hkA i j)
        (by simpa only [Real.norm_eq_abs] using hkb i j)).sub
      ((hvm j |>.integrable_mul (hvm i)).bdd_mul (hB i j)
        (by simpa only [Real.norm_eq_abs] using hBb i j))
  have hDl (i j : Fin d) :
      Tendsto (fun k => ∫ x in U, |D k i j x|) atTop (𝓝 0) := by
    have hp := aenl
      hO hU hUO hu hv j i (hlim j) (hlim i)
    have hpI := (hum j).and (hum i) |>.mono fun k hk => hk.1.integrable_mul hk.2
    simpa only [D, mul_assoc, Pi.mul_apply] using
      kCH
        (hA.mono fun k hk => hk i j) (hB i j)
        (hAb.mono fun k hk => hk i j) (hBb i j) (a0q i j)
        hpI ((hvm j).integrable_mul (hvm i)) hp
  have hi (i : Fin d) : ∀ᶠ k in atTop,
      Integrable (fun x => ∑ j, D k i j x) (volume.restrict U) := by
    filter_upwards [eventually_all.mpr (fun j => hDi i j)] with k hk
    exact integrable_finsetSum _ (fun j _ => hk j)
  have hl (i : Fin d) := kCI Finset.univ
    (fun j _ => hDi i j) (fun j _ => hDl i j)
  have h := kCI Finset.univ (fun i _ => hi i) (fun i _ => hl i)
  simpa only [D, Finset.sum_sub_distrib] using h
end Poincare.Analysis.Elliptic
end
end
section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.ODE.Flow
variable {E : Type*} [Qf E] [Qn ℝ E]
  [FiniteDimensional ℝ E]
private theorem sf0
    {F : E → E} (hF : Qq ℝ ∞ F) {Φ : E × ℝ → E}
    (oC : ∀ x, Φ (x, 0) = x)
    (an1 : ∀ x t, Qk (fun s => Φ (x, s)) (F (Φ (x, t))) t)
    (x : E) {t : ℝ} (ht : 0 ≤ t) : Qu ℝ ∞ Φ (x, t) := by
  obtain ⟨V, ε, Ψ, hV, hxV, hε, hΨ, hiΨ, hdΨ⟩ :=
    aOT.aex5
      isOpen_univ hF.contDiffOn isOpen_univ convex_univ
      (γ := fun s => Φ (x, s)) (fun s _ => ⟨mem_univ _, an1 x s⟩)
      ht (subset_univ _)
  rw [oC x] at hxV
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (t + ε) := ⟨by linarith, by linarith⟩
  have heq : EqOn Φ Ψ (V ×ˢ Ioo (-ε) (t + ε)) := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    exact dsG isOpen_univ hF.contDiffOn isOpen_Ioo
      (convex_Ioo _ _).isPreconnected
      (fun r _ => ⟨mem_univ _, an1 y r⟩) (hdΨ y hy)
      h0 ((oC y).trans (hiΨ y hy).symm) hs
  have hmem : V ×ˢ Ioo (-ε) (t + ε) ∈ 𝓝 (x, t) :=
    (hV.prod isOpen_Ioo).mem_nhds ⟨hxV, by constructor <;> linarith⟩
  exact (hΨ.contDiffAt hmem).congr_of_eventuallyEq
    (Filter.Eventually.mono hmem fun _ hz => heq hz)
theorem aex6
    {F : E → E} (hF : Qq ℝ ∞ F) {Φ : E × ℝ → E}
    (oC : ∀ x, Φ (x, 0) = x)
    (an1 : ∀ x t, Qk (fun s => Φ (x, s)) (F (Φ (x, t))) t) :
    Qq ℝ ∞ Φ := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨x, t⟩
  by_cases ht : 0 ≤ t
  · exact sf0 hF oC an1 x ht
  · let Ψ : E × ℝ → E := fun z => Φ (z.1, -z.2)
    have hiΨ (y : E) : Ψ (y, 0) = y := by simp only [Ψ, neg_zero, oC]
    have hdΨ (y : E) (s : ℝ) :
        Qk (fun r => Ψ (y, r)) ((-F) (Ψ (y, s))) s := by
      simpa only [Ψ, Function.comp_def, neg_smul, one_smul, Pi.neg_apply] using
        (an1 y (-s)).scomp s (hasDerivAt_neg s)
    have hs := sf0 hF.neg hiΨ hdΨ x
      (neg_nonneg.mpr (le_of_not_ge ht))
    have hr : Qq ℝ ∞ (fun z : E × ℝ => (z.1, -z.2)) :=
      contDiff_fst.prodMk contDiff_snd.neg
    simpa only [Ψ, Function.comp_def, neg_neg] using hs.comp (x, t) hr.contDiffAt
theorem z3H
    {P : Type*} [Qf P] [Qn ℝ P]
    [FiniteDimensional ℝ P]
    {H : P × E → E} (hH : Qq ℝ ∞ H)
    {K : Set E} (hK : Qm K) {v : E}
    (hfix : ∀ p x, x ∉ K → H (p, x) = v) :
    ∃ Φ : P → ℝ → E → E,
      Qq ℝ ∞ (fun z : P × (ℝ × E) => Φ z.1 z.2.1 z.2.2) ∧
      (∀ p x, Φ p 0 x = x) ∧
      (∀ p x t, Qk (fun s => Φ p s x) (H (p, Φ p t x)) t) ∧
      (∀ p s t x, Φ p (s + t) x = Φ p s (Φ p t x)) ∧
      ∀ p t, Function.LeftInverse (Φ p (-t)) (Φ p t) ∧
        Function.RightInverse (Φ p (-t)) (Φ p t) := by
  classical
  have hHp (p : P) : Qq ℝ ∞ (fun x => H (p, x)) :=
    hH.comp (contDiff_const.prodMk contDiff_id)
  have hex (p : P) (x : E) : ∃ γ : ℝ → E,
      γ 0 = x ∧ ∀ t, Qk γ (H (p, γ t)) t :=
    nFZ (hHp p) hK (hfix p) x
  choose γ aex7 aex8 using hex
  let Φ : P → ℝ → E → E := fun p t x => γ p x t
  have hiΦ (p : P) (x : E) : Φ p 0 x = x := aex7 p x
  have hdΦ (p : P) (x : E) (t : ℝ) :
      Qk (fun s => Φ p s x) (H (p, Φ p t x)) t := aex8 p x t
  let F : P × E → P × E := fun z => (0, H z)
  let Ψ : (P × E) × ℝ → P × E := fun z => (z.1.1, Φ z.1.1 z.2 z.1.2)
  have hF : Qq ℝ ∞ F := contDiff_const.prodMk hH
  have hiΨ (z : P × E) : Ψ (z, 0) = z := by
    exact Prod.ext rfl (hiΦ z.1 z.2)
  have hdΨ (z : P × E) (t : ℝ) :
      Qk (fun s => Ψ (z, s)) (F (Ψ (z, t))) t :=
    (hasDerivAt_const t z.1).prodMk (hdΦ z.1 z.2 t)
  have hΨ : Qq ℝ ∞ Ψ := aex6 hF hiΨ hdΨ
  have hsΦ : Qq ℝ ∞ (fun z : P × (ℝ × E) => Φ z.1 z.2.1 z.2.2) := by
    exact (contDiff_snd.comp hΨ).comp
      ((contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).prodMk
        (contDiff_fst.comp contDiff_snd))
  have hcomp (p : P) (s t : ℝ) (x : E) :
      Φ p (s + t) x = Φ p s (Φ p t x) := by
    have d6O (r : ℝ) : Qk (fun u => Φ p (u + t) x)
        (H (p, Φ p (r + t) x)) r := by
      simpa only [Function.comp_def, one_smul, id_eq] using
        (hdΦ p x (r + t)).scomp r ((hasDerivAt_id r).add_const t)
    exact dsG isOpen_univ (hHp p).contDiffOn isOpen_univ
      (convex_univ (𝕜 := ℝ)).isPreconnected
      (fun r _ => ⟨mem_univ _, d6O r⟩)
      (fun r _ => ⟨mem_univ _, hdΦ p (Φ p t x) r⟩)
      (mem_univ 0) (by simp only [zero_add, hiΦ]) (mem_univ s)
  refine ⟨Φ, hsΦ, hiΦ, hdΦ, hcomp, ?_⟩
  intro p t
  constructor
  · intro x
    rw [← hcomp, neg_add_cancel, hiΦ]
  · intro x
    rw [← hcomp, add_neg_cancel, hiΦ]
end Poincare.ODE.Flow
end
end
section
set_option autoImplicit true
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology
namespace Poincare.ODE.Plane
private theorem sf6
    {E : Type*} [Qf E] [Qn ℝ E] [CompleteSpace E]
    {V : E → E} (hV : Qq ℝ ∞ V) {γ : ℝ → E}
    (hγ : ∀ t, Qk γ (V (γ t)) t) : Qq ℝ ∞ γ := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hc : Qo ℝ ∞ γ (Icc (t - 1) (t + 1)) :=
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤)
      (f := fun _ x => V x) (u := univ)
      (hV.comp contDiff_snd).contDiffOn
      (fun s _ => (hγ s).hasDerivWithinAt) (mapsTo_univ _ _)
  exact hc.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
private theorem nF1
    {E : Type*} [Qf E] [Qn ℝ E]
    {V : E → E} (hV : Qq ℝ ∞ V) {γ : ℝ → E}
    (hγ : ∀ t, Qk γ (V (γ t)) t) {a b : ℝ}
    (hab : γ a = γ b) : Function.Periodic γ (b - a) := by
  have hs : ∀ t ∈ (univ : Set ℝ),
      γ (t + (b - a)) ∈ (univ : Set E) ∧
        Qk (fun s => γ (s + (b - a))) (V (γ (t + (b - a)))) t := by
    intro t _
    refine ⟨mem_univ _, ?_⟩
    simpa only [Function.comp_def, one_smul, id_eq] using
      (hγ (t + (b - a))).scomp t ((hasDerivAt_id t).add_const (b - a))
  have heq := Poincare.ODE.dsG isOpen_univ hV.contDiffOn
    isOpen_univ isPreconnected_univ hs (fun t _ => ⟨mem_univ _, hγ t⟩)
    (a := a) (mem_univ a) (by
      rw [show a + (b - a) = b by ring]
      exact hab.symm)
  exact fun t => heq (mem_univ t)
private theorem aeyh
    {E : Type*} [Qf E] [Qn ℝ E] [CompleteSpace E]
    {V : E → E} (hV : Qq ℝ ∞ V) {γ : ℝ → E}
    (hγ : ∀ t, Qk γ (V (γ t)) t) (hne : V (γ 0) ≠ 0)
    {q : ℝ} (hq : 0 < q) (hper : Function.Periodic γ q) :
    ∃ P > 0, Function.Periodic γ P ∧
      ∀ s u, 0 < u → u < P → γ (s + u) ≠ γ s := by
  have aFm := sf6 hV hγ
  have hsl : Qz (fun t => dslope γ 0 t) :=
    (Poincare.Analysis.kze aFm).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hsl0 : dslope γ 0 0 ≠ 0 := by
    simpa only [dslope_same, (hγ 0).deriv] using hne
  obtain ⟨δ, hδ, bxD⟩ := Metric.mem_nhds_iff.mp
    (hsl.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hsl0))
  have hsep : ∀ u, 0 < u → u < δ → γ u ≠ γ 0 := by
    intro u hu huδ heq
    have hn := bxD (show u ∈ ball (0 : ℝ) δ by simpa [Real.dist_eq, abs_of_pos hu] using huδ)
    apply hn
    change dslope γ 0 u = 0
    rw [dslope_of_ne γ (ne_of_gt hu), slope, heq, vsub_self, smul_zero]
  have fW0 : γ q = γ 0 := by simpa only [zero_add] using hper 0
  have hδq : δ ≤ q := le_of_not_gt (fun h => hsep q hq h fW0)
  let S : Set ℝ := Ici δ ∩ {t | γ t = γ 0}
  have aNE : IsClosed S :=
    isClosed_Ici.inter (isClosed_eq aFm.continuous continuous_const)
  have hSne : S.Nonempty := ⟨q, hδq, fW0⟩
  have bqa : BddBelow S := ⟨δ, fun _ ht => ht.1⟩
  let P := sInf S
  have baD : P ∈ S := aNE.csInf_mem hSne bqa
  have hP : 0 < P := hδ.trans_le baD.1
  have fIv : Function.Periodic γ P := by
    simpa only [sub_zero] using nF1 hV hγ baD.2.symm
  refine ⟨P, hP, fIv, ?_⟩
  intro s u hu huP heq
  have aeyj : Function.Periodic γ u := by
    simpa only [add_sub_cancel_left] using nF1 hV hγ heq.symm
  have sf7 : γ u = γ 0 := by simpa only [zero_add] using aeyj 0
  have hδu : δ ≤ u := le_of_not_gt (fun h => hsep u hu h sf7)
  exact (not_le_of_gt huP) (csInf_le bqa (show u ∈ S from ⟨hδu, sf7⟩))
theorem aeyl
    {V : Qa ℝ (Fin 2) → Qa ℝ (Fin 2)}
    (hV : Qq ℝ ∞ V) (hne : ∀ x, V x ≠ 0)
    {γ : ℝ → Qa ℝ (Fin 2)}
    (hγ : ∀ t, Qk γ (V (γ t)) t) : Function.Injective γ := by
  have hno : ∀ a b : ℝ, a < b → γ a ≠ γ b := by
    intro a b hab heq
    obtain ⟨P, hP, hper, hsep⟩ := aeyh hV hγ (hne (γ 0))
      (sub_pos.mpr hab) (nF1 hV hγ heq)
    let e : Qa ℝ (Fin 2) ≃L[ℝ] ℂ :=
      Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
    let f : Qa ℝ (Fin 2) → ℂ := fun x => e (V x)
    have hf : Qq ℝ ∞ f := e.contDiff.comp hV
    have hfne : ∀ x, f x ≠ 0 := fun x h => hne x (e.injective (h.trans (map_zero e).symm))
    obtain ⟨L, hL, _, hlift⟩ := Poincare.Complex.nF2 hf hfne
      0 (Complex.log (f 0)) (Complex.exp_log (hfne 0))
    have aFm := sf6 hV hγ
    apply Poincare.Topology.Plane.adD1
      (γ := fun t => e (γ t)) (e.contDiff.comp aFm) hP
      (fun t => congrArg e (hper t))
      (fun s u hu huP he => hsep s u hu huP (e.injective he))
      (L := fun t => L (γ t)) (hL.continuous.comp aFm.continuous)
      (fun t => congrArg L (hper t))
    intro t
    rw [hlift]
    exact (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hγ t)).deriv.symm
  intro a b heq
  rcases lt_trichotomy a b with hab | hab | hab
  · exact False.elim (hno a b hab heq)
  · exact hab
  · exact False.elim (hno b a hab heq.symm)
theorem aeym
    {V : Qa ℝ (Fin 2) → Qa ℝ (Fin 2)}
    (hV : Qq ℝ ∞ V) (hne : ∀ x, V x ≠ 0)
    {γ : ℝ → Qa ℝ (Fin 2)} {a b : ℝ}
    (hγ : ∀ t ∈ Icc a b, Qk γ (V (γ t)) t) :
    InjOn γ (Icc a b) := by
  have hc : Qr γ (Icc a b) :=
    fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  obtain ⟨W, hW, bxy, hWV, S, v, hS, hfix⟩ :=
    sf8 hV hne
      (isCompact_Icc.image_of_continuousOn hc)
  obtain ⟨β, hβ0, hβ⟩ :=
    nFZ hW hS hfix (γ a)
  have iaL := aeyl hW bxy hβ
  have heq : EqOn γ (fun t => β (t - a)) (Icc a b) := by
    apply jbJ (hW.of_le (by simp))
    · intro t ht
      rw [hWV ⟨t, ht, rfl⟩]
      exact hγ t ht
    · intro t _
      simpa only [Function.comp_def, one_smul, id_eq] using
        (hβ (t - a)).scomp t ((hasDerivAt_id t).sub_const a)
    · simpa using hβ0.symm
  intro s hs t ht hst
  have h := iaL ((heq hs).symm.trans (hst.trans (heq ht)))
  exact sub_left_injective h
end Poincare.ODE.Plane
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology
noncomputable def PoincareMT.RiemannianMetric.emF
    {m k : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qi M] [Qp M]
    [Qe (Qa ℝ (Fin (m+k))) M] [Qg (𝓡 (m+k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m+k) M)
    {f : M → Fin k → ℝ} (hf : Ql (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ f)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, Function.Surjective
      (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) f x))
    (v : Fin k → ℝ) (K : afj f U v → ℝ) (p : M) (r R : ℝ) : ℝ :=
  letI : Fact (Module.finrank ℝ (Qa ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  letI := ajb (m := m) hf U hreg v
  letI := akU (m := m) hf U hreg v
  let kGZ := PoincareMT.RiemannianMetric.aoz hf U hreg v g
  (∫ x in {x | abe f U v x ∈ g.ball p r},
    max 0 (kGZ.abj.aF x) ∂kGZ.e6) /
      (1 + ∫ x in {x | abe f U v x ∈ g.ball p R}, K x ∂kGZ.e6)
theorem PoincareMT.RiemannianMetric.sud
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qi M] [Qp M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M) {a : ℝ} (ha : 0 < a)
    {X Y : Type*} (e : X ≃ Y) (iX : X → M) (iY : Y → M)
    (hinc : ∀ x, iY (e x) = iX x) (p : M) (r : ℝ) :
    e '' (iX ⁻¹' g.ball p r) =
      iY ⁻¹' (PoincareMT.ac3 g a ha).ball p (Real.sqrt a * r) := by
  rw [PoincareMT.d2v,
    mul_div_cancel_left₀ r (Real.sqrt_pos.mpr ha).ne']
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change iY (e x) ∈ g.ball p r
    rw [hinc]
    exact hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change iX (e.symm y) ∈ g.ball p r
    rw [← hinc, e.apply_symm_apply]
    exact hy
theorem PoincareMT.RiemannianMetric.stS
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m+k))) M]
    [IsManifold (𝓡 (m+k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m+k) M)
    {f : M → Fin k → ℝ} (hf : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ f)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, Function.Surjective
      (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) f x))
    (v : Fin k → ℝ) (hm : 2 ≤ m) {a : ℝ} (ha : 1 ≤ a) :
    let F := fun x => Real.sqrt a • f x
    let w := Real.sqrt a • v
    ∃ hF : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ F,
      ∃ bsm : ∀ x ∈ U, Function.Surjective
        (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) F x),
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
          ⟨finrank_euclideanSpace_fin⟩
        letI := ajb (m := m) hf U hreg v
        letI := akU (m := m) hf U hreg v
        letI := ajb (m := m) hF U bsm w
        letI := akU (m := m) hF U bsm w
        let a9L := PoincareMT.RiemannianMetric.aoz hf U hreg v g
        let bOa := PoincareMT.RiemannianMetric.aoz hF U bsm w
          (PoincareMT.ac3 g a (zero_lt_one.trans_le ha))
        ∃ e : afj f U v ≃ₘ⟮𝓡 m,𝓡 m⟯ afj F U w,
          (∀ x, abe F U w (e x) = abe f U v x) ∧
          (∀ (x : afj f U v) (z z' : TangentSpace (𝓡 m) x),
            bOa.inner (e x) (mfderiv (𝓡 m) (𝓡 m) e x z)
              (mfderiv (𝓡 m) (𝓡 m) e x z') = a * a9L.inner x z z') ∧
          (∀ x y, PoincareMT.RiemannianMetric.edist bOa (e x) (e y) =
            ENNReal.ofReal (Real.sqrt a) * a9L.edist x y) ∧
          (PoincareMT.mC g → f ⁻¹' {v} ⊆ U →
            PoincareMT.mC a9L ∧ PoincareMT.mC bOa) ∧
          (∀ (p : M) (r : ℝ),
            e '' {x | abe f U v x ∈ g.ball p r} =
              {y | abe F U w y ∈
                (PoincareMT.ac3 g a (zero_lt_one.trans_le ha)).ball p
                  (Real.sqrt a * r)}) ∧
          ∀ (K : afj f U v → ℝ), (∀ x, 0 ≤ K x) →
            ∀ (p : M) (r R : ℝ),
              ((∫ x in {x | abe f U v x ∈ g.ball p r},
                  max 0 (a9L.abj.aF x) ∂a9L.e6) /
                (1 + ∫ x in {x | abe f U v x ∈ g.ball p R},
                  K x ∂a9L.e6)) ≤
              ((∫ y in {y | abe F U w y ∈
                  (PoincareMT.ac3 g a (zero_lt_one.trans_le ha)).ball p
                    (Real.sqrt a * r)},
                  max 0 (bOa.abj.aF y) ∂bOa.e6) /
                (1 + ∫ y in {y | abe F U w y ∈
                    (PoincareMT.ac3 g a (zero_lt_one.trans_le ha)).ball p
                      (Real.sqrt a * R)},
                  a⁻¹ * K (e.symm y) ∂bOa.e6)) := by
  let F := fun x => Real.sqrt a • f x
  let w := Real.sqrt a • v
  obtain ⟨hF, bsm, z4⟩ :=
    g.ssr hf U hreg v hm ha
  refine ⟨hF, bsm, ?_⟩
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hf U hreg v
  let := akU (m := m) hf U hreg v
  let := ajb (m := m) hF U bsm w
  let := akU (m := m) hF U bsm w
  let a9L := PoincareMT.RiemannianMetric.aoz hf U hreg v g
  let bOa := PoincareMT.RiemannianMetric.aoz hF U bsm w
    (PoincareMT.ac3 g a (zero_lt_one.trans_le ha))
  obtain ⟨e, hinc, d7, hdist, hcomplete, hratio⟩ := z4
  have himage (p : M) (r : ℝ) :
      e '' {x | abe f U v x ∈ g.ball p r} =
        {y | abe F U w y ∈
          (PoincareMT.ac3 g a (zero_lt_one.trans_le ha)).ball p
            (Real.sqrt a * r)} :=
    g.sud (zero_lt_one.trans_le ha) e.toEquiv
      (abe f U v) (abe F U w) hinc p r
  refine ⟨e, hinc, d7, hdist, hcomplete, himage, ?_⟩
  intro K hK p r R
  rw [← himage p r, ← himage p R]
  exact hratio K hK _ _
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma jej (D : aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (hreg : 0 < g.inner x (D.gradient f x) (D.gradient f x)) :
    let q := g.inner x (D.gradient f x) (D.gradient f x)
    let u := (Real.sqrt q)⁻¹ • D.gradient f x
    let P := fun v : TangentSpace (𝓡 n) x => v - (g.inner x u v) • u
    (∑ i, D.k8 f x (P (g.orthonormalBasis x i))
      (P (g.orthonormalBasis x i)) / Real.sqrt q) =
        (D.laplacian f x - D.k8 f x u u) / Real.sqrt q := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A := D.connection (D.gradient f) x
  have hA (v w : TangentSpace (𝓡 n) x) : inner ℝ (A v) w = inner ℝ v (A w) := by
    change g.inner x (A v) w = g.inner x v (A w)
    rw [g.symm x v]
    exact (D.aHf (hf x) v w).symm.trans
      ((D.dL0 hf x v w).trans (D.aHf (hf x) w v))
  let q := g.inner x (D.gradient f x) (D.gradient f x)
  let u := (Real.sqrt q)⁻¹ • D.gradient f x
  have hu : inner ℝ u u = 1 := by
    change g.inner x u u = 1
    simp only [u, map_smul, smul_apply, smul_eq_mul]
    change (Real.sqrt q)⁻¹ * ((Real.sqrt q)⁻¹ * q) = 1
    have hs : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hreg.le
    have hr : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hreg).ne'
    field_simp
    exact hs.symm
  have h := Poincare.LinearAlgebra.kGk
    (g.orthonormalBasis x) A hA u hu
  have hinner (v w : TangentSpace (𝓡 n) x) : inner ℝ v w = g.inner x v w := rfl
  simp only [hinner, A] at h
  dsimp only
  rw [← Finset.sum_div]
  congr 1
  simp_rw [D.aHf (hf x)]
  rw [D.g6h (hf x)]
  exact h
variable [Qi M] [Qp M] [T3Space M]
theorem sqM (D : aO g)
    {f : M → ℝ} {η : ℝ → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport (η ∘ f))
    (hreg : ∀ x ∈ tsupport (η ∘ f), 0 < g.inner x (D.gradient f x) (D.gradient f x)) :
    let q := fun x => g.inner x (D.gradient f x) (D.gradient f x)
    let u := fun x => (Real.sqrt (q x))⁻¹ • D.gradient f x
    let P := fun (x : M) (v : TangentSpace (𝓡 n) x) => v - (g.inner x (u x) v) • u x
    let B := fun (x : M) (v w : TangentSpace (𝓡 n) x) =>
      D.k8 f x (P x v) (P x w) / Real.sqrt (q x)
    let H := fun x => ∑ i, B x (g.orthonormalBasis x i) (g.orthonormalBasis x i)
    let G := fun x => (H x) ^ 2 -
      ∑ i, ∑ j, (B x (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2
    (∫ x, η (f x) * (G x - D.e4 x (u x) (u x)) ∂g.e6) =
      ∫ x, -(deriv η (f x)) * H x * Real.sqrt (q x) ∂g.e6 := by
  dsimp only
  have hi := D.sqN (hη.contMDiff.comp hf) hf hc hreg
  dsimp only [Function.comp_apply] at hi
  rw [hi]
  apply integral_congr_ae
  filter_upwards [] with x
  have hchain := D.cx0 ((hf x).mdifferentiableAt (by simp))
    (hη.differentiable (by simp) (f x))
  by_cases hx : x ∈ tsupport (η ∘ f)
  · rw [jej D hf x (hreg x hx), hchain]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [g.symm x (D.gradient f x), D.aha,
      D.emE (hf x)]
    simp_rw [D.aHf (hf x)]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hs := Real.sq_sqrt (hreg x hx).le
    have hr := (Real.sqrt_pos.2 (hreg x hx)).ne'
    field_simp [(hreg x hx).ne']
    rw [hs]
    ring
  · rw [D.bVB hx]
    simp only [map_zero, zero_apply, zero_div, mul_zero, sub_zero]
    by_cases hq : g.inner x (D.gradient f x) (D.gradient f x) = 0
    · simp [hq]
    · have hz := congrArg (fun v => g.inner x v (D.gradient f x)) hchain
      rw [D.bVB hx] at hz
      simp only [map_zero, zero_apply, map_smul, smul_apply, smul_eq_mul] at hz
      have hηz : deriv η (f x) = 0 := (mul_eq_zero.mp hz.symm).resolve_right hq
      simp [hηz]
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory UniformSpace
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.agK
open aO.Dirichlet
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ul9 {Ω : Set Plane} {R : ℝ}
    (hR : 0 < R) (hΩ : Ω ⊆ Metric.ball 0 R) :
    ∃ P : ℝ, 0 ≤ P ∧ ckw D Ω P := by
  obtain ⟨P, hP0, hP⟩ := atf.nZL g D hR
  refine ⟨P, hP0, fun f => ?_⟩
  let f' : aep D (Metric.ball 0 R) :=
    ⟨f.1, f.smooth, f.hasCompactSupport, f.support_subset.trans hΩ⟩
  have h := hP f'
  rw [← real_inner_self_eq_norm_sq, d3v] at h ⊢
  exact h
def d6u (q : Plane → ℝ)
    (hq : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ q) (hqc : Qt q) :
    Lp ℝ 2 g.e6 :=
  ((D.bir hq).memLp_of_hasCompactSupport
    (D.cGg hqc)).toLp (D.laplacian q)
def cQv (Ω : Set Plane) (q : Plane → ℝ)
    (hq : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ q) (hqc : Qt q) :
    aeI D Ω →L[ℝ] ℝ :=
  (innerSL ℝ (d6u D q hq hqc)).comp (toL2 D Ω)
theorem ow2 (Ω : Set Plane) (q : Plane → ℝ)
    (hq : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ q) (hqc : Qt q)
    (f : aep D Ω) :
    cQv D Ω q hq hqc (f : aeI D Ω) =
      ∫ x, f x * D.laplacian q x ∂g.e6 := by
  change ⟪d6u D q hq hqc, toL2 D Ω f⟫_ℝ = _
  rw [toL2_coe, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [((D.bir hq).memLp_of_hasCompactSupport
    (D.cGg hqc)).coeFn_toLp, f.memLp.coeFn_toLp]
      with x hx hfx
  change inner ℝ ((d6u D q hq hqc) x) ((aEN D Ω f) x) = _
  rw [show (d6u D q hq hqc) x = D.laplacian q x from hx,
    show (aEN D Ω f) x = f x from hfx]
  simp
theorem k8r (Ω : Set Plane) (q : Plane → ℝ)
    (hq : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ q) (hqc : Qt q)
    (f : aep D Ω) :
    cQv D Ω q hq hqc (f : aeI D Ω) =
      -(∫ x, g.inner x (D.gradient f x) (D.gradient q x) ∂g.e6) := by
  rw [ow2]
  exact D.dkE f.smooth hq f.hasCompactSupport
def eMX (Ω : Set Plane) (q : Plane → ℝ)
    (hq : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ q) (hqc : Qt q)
    (v : aeI D Ω) : ℝ :=
  aIA D Ω v v - 2 * cQv D Ω q hq hqc v
theorem uma {Ω : Set Plane} {R : ℝ}
    (hR : 0 < R) (hΩ : Ω ⊆ Metric.ball 0 R) (q : Plane → ℝ)
    (hq : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ q) (hqc : Qt q) :
    ∃ w : aeI D Ω,
      (∀ f : aep D Ω, aIA D Ω w f +
        (∫ x, g.inner x (D.gradient f x) (D.gradient q x) ∂g.e6) = 0) ∧
      (∀ v : aeI D Ω,
        eMX D Ω q hq hqc (w + v) -
          eMX D Ω q hq hqc w = aIA D Ω v v) ∧
      ∀ v : aeI D Ω,
        eMX D Ω q hq hqc w ≤ eMX D Ω q hq hqc v := by
  obtain ⟨P, hP0, hP⟩ := ul9 D hR hΩ
  let ell := cQv D Ω q hq hqc
  let w := fD4 D Ω hP0 hP ell
  have heq (v : aeI D Ω) : aIA D Ω w v = ell v :=
    jhB hP0 hP ell v
  have hdiff (v : aeI D Ω) :
      eMX D Ω q hq hqc (w + v) -
        eMX D Ω q hq hqc w = aIA D Ω v v := by
    simp only [eMX, map_add, add_apply]
    rw [nZ2 v w]
    simp only [heq]
    change _ - 2 * (ell w + ell v) - (_ - 2 * ell w) = _
    ring
  refine ⟨w, ?_, hdiff, ?_⟩
  · intro f
    rw [heq]
    change cQv D Ω q hq hqc f + _ = 0
    rw [k8r, neg_add_cancel]
  · intro v
    have h := hdiff (v - w)
    rw [add_sub_cancel] at h
    exact sub_nonneg.mp (h.symm ▸ nZ1 (v - w))
def aaP : Set Plane := {x | 1 < ‖x‖ ∧ ‖x‖ < 2}
private def eMY : ContDiffBump (0 : Plane) :=
  ⟨2, 3, by norm_num, by norm_num⟩
private def eMZ : ContDiffBump (0 : Plane) :=
  ⟨1, 3 / 2, by norm_num, by norm_num⟩
def bcb (x : Plane) : ℝ :=
  eMY x - eMZ x
theorem bqx :
    Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ bcb := by
  apply contMDiff_iff_contDiff.mpr
  exact eMY.contDiff.sub eMZ.contDiff
theorem bs5 : Qt bcb :=
  eMY.hasCompactSupport.sub eMZ.hasCompactSupport
theorem owz {x : Plane} (hx : ‖x‖ = 1) :
    bcb x = 0 := by
  have ho : eMY x = 1 := eMY.one_of_mem_closedBall (by
    simp [eMY, hx])
  have hi : eMZ x = 1 := eMZ.one_of_mem_closedBall (by
    simp [eMZ, hx])
  simp [bcb, ho, hi]
theorem owA {x : Plane} (hx : ‖x‖ = 2) :
    bcb x = 1 := by
  have ho : eMY x = 1 := eMY.one_of_mem_closedBall (by
    simp [eMY, hx])
  have hi : eMZ x = 0 := eMZ.zero_of_le_dist (by
    norm_num [eMZ, hx])
  simp [bcb, ho, hi]
theorem ul5 :
    ∃ w : aeI D aaP,
      (∀ f : aep D aaP,
        aIA D aaP w f +
          (∫ x, g.inner x (D.gradient f x) (D.gradient bcb x)
            ∂g.e6) = 0) ∧
      ∀ v : aeI D aaP,
        eMX D aaP bcb
          bqx bs5 w ≤
        eMX D aaP bcb
          bqx bs5 v := by
  have hΩ : aaP ⊆ Metric.ball (0 : Plane) 2 := by
    intro x hx
    simpa only [Metric.mem_ball, dist_zero_right] using hx.2
  obtain ⟨w, hw, -, hmin⟩ := uma D
    (by norm_num : (0 : ℝ) < 2) hΩ bcb
      bqx bs5
  exact ⟨w, hw, hmin⟩
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff
namespace PoincareMT.amO
theorem tR2
    {n : ℕ} [Nonempty (Fin n)]
    {A : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)} {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hA : AEStronglyMeasurable A volume)
    (hs : Function.support A ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖A z‖ ≤ B) (cQ : 8 * R * B < 1 / 2)
    (cfF : ContDiffOn ℝ 1 A (ball (0 : ℂ) R ∩ {z | z.im ≠ 0}))
    {u : ℂ → Fin n → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    {L : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)} {r : ℝ} (hr : 0 < r)
    (hL : ContDiffOn ℝ 1 L (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hunit : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}, IsUnit (L z)) :
    let q := fun z => Ring.inverse (L z) (aAT A z (u z))
    ∃ d : ℝ, 0 < d ∧ d < min r R ∧
      ContinuousOn q (closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}) ∧
      ContDiffOn ℝ 1 q (ball (0 : ℂ) d ∩ {z | 0 < z.im}) ∧
      (∀ z ∈ closedBall (0 : ℂ) d ∩ {w | 0 ≤ w.im}, q z ≠ 0) ∧
      MemLp (fun z => fderiv ℝ q z 1)
        2 (volume.restrict (ball (0 : ℂ) d ∩ {z | 0 < z.im})) ∧
      MemLp (fun z => fderiv ℝ q z I)
        2 (volume.restrict (ball (0 : ℂ) d ∩ {z | 0 < z.im})) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ z ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im},
        ∀ w ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im},
          ‖q z - q w‖ ≤ C * Real.sqrt ‖z - w‖ := by
  let E := Fin n → ℂ
  let Q := fun z => aAT A z (u z)
  let q := fun z => Ring.inverse (L z) (Q z)
  obtain ⟨d0, hd0, ol0, hQc, bb6, hQ1, hQI⟩ :=
    tR3 hR hB hA hs hb cQ cfF hu hu0
  obtain ⟨s, hs0, hsa⟩ := Metric.mem_nhds_iff.mp hu.eventually_analyticAt
  let d := min (min d0 r) s / 2
  have hd : 0 < d := half_pos (lt_min (lt_min hd0 hr) hs0)
  have dzM : d < d0 := (half_lt_self (lt_min (lt_min hd0 hr) hs0)).trans_le
    ((min_le_left _ _).trans (min_le_left _ _))
  have hdr : d < r := (half_lt_self (lt_min (lt_min hd0 hr) hs0)).trans_le
    ((min_le_left _ _).trans (min_le_right _ _))
  have hds : d < s := (half_lt_self (lt_min (lt_min hd0 hr) hs0)).trans_le
    (min_le_right _ _)
  let K := closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}
  let U := ball (0 : ℂ) d ∩ {z | 0 < z.im}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) d).inter_right
    (isClosed_le continuous_const continuous_im)
  have hKU := (atB.bsY hd).2.2.1
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hUK : U ⊆ K := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  have hKr : K ⊆ closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im} :=
    inter_subset_inter (closedBall_subset_closedBall hdr.le) Subset.rfl
  have hKd0 : K ⊆ closedBall (0 : ℂ) d0 :=
    inter_subset_left.trans (closedBall_subset_closedBall dzM.le)
  have hLU : ContDiffOn ℝ 1 L U := hL.mono (hUK.trans hKr)
  have huC : ContDiffOn ℝ 1 u (ball (0 : ℂ) s) := fun z hz =>
    (((hsa hz).contDiffAt : ContDiffAt ℂ 1 u z).restrict_scalars ℝ).contDiffWithinAt
  have hUs : U ⊆ ball (0 : ℂ) s := inter_subset_left.trans (ball_subset_ball hds.le)
  have hUA : U ⊆ ball (0 : ℂ) R ∩ {z | z.im ≠ 0} := fun z hz =>
    ⟨ball_subset_ball (dzM.trans ol0).le hz.1, hz.2.ne'⟩
  have hAU : IsOpen (ball (0 : ℂ) R ∩ {z : ℂ | z.im ≠ 0}) :=
    isOpen_ball.inter (isOpen_ne_fun continuous_im continuous_const)
  have jsa := (h4g
    hR hB hA hs hb cQ hAU cfF).1.mono hUA
  let S := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hQU : ContDiffOn ℝ 1 Q U :=
    (S.contDiff.comp_contDiffOn jsa).clm_apply (huC.mono hUs)
  have hQK : ContinuousOn Q K := hQc.mono hKd0
  have tR4 : ContinuousOn (fun z => Ring.inverse (L z)) K := by
    intro z hz
    obtain ⟨a, ha⟩ := hunit z (hKr hz)
    have hInv : ContDiffAt ℝ 1 Ring.inverse (L z) := by
      simpa only [ha] using contDiffAt_ringInverse ℝ (n := 1) a
    exact hInv.continuousAt.comp_continuousWithinAt ((hL.continuousOn.mono hKr) z hz)
  have tR5 : ContDiffOn ℝ 1 (fun z => Ring.inverse (L z)) U := by
    intro z hz
    obtain ⟨a, ha⟩ := hunit z (hKr (hUK hz))
    have hInv : ContDiffAt ℝ 1 Ring.inverse (L z) := by
      simpa only [ha] using contDiffAt_ringInverse ℝ (n := 1) a
    exact (hInv.comp z (hLU.contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
  have hqC : ContinuousOn q K := tR4.clm_apply hQK
  have hqU : ContDiffOn ℝ 1 q U :=
    (S.contDiff.comp_contDiffOn tR5).clm_apply hQU
  have a7I (z : ℂ) (hz : z ∈ K) : q z ≠ 0 := by
    intro hzero
    apply bb6 z (hKd0 hz)
    have he := congrArg (fun w => L z w) hzero
    change (L z * Ring.inverse (L z)) (Q z) = L z 0 at he
    rw [Ring.mul_inverse_cancel _ (hunit z (hKr hz))] at he
    simpa using he
  have hmem (v : ℂ) (hv : v = 1 ∨ v = I) :
      MemLp (fun z => fderiv ℝ q z v) 2 (volume.restrict U) := by
    have z8 : MemLp (fun z => fderiv ℝ Q z v) 2 (volume.restrict (K ∩ U)) := by
      have hsub : K ∩ U ⊆ closedBall (0 : ℂ) d0 ∩ {z | z.im ≠ 0} :=
        fun z hz => ⟨hKd0 hz.1, (show 0 < z.im from hz.2.2).ne'⟩
      have dPl : MemLp (fun z => fderiv ℝ Q z v) 2
          (volume.restrict (closedBall (0 : ℂ) d0 ∩ {z | z.im ≠ 0})) :=
        hv.elim (fun h => h ▸ hQ1) (fun h => h ▸ hQI)
      exact dPl.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hh := tR6 hK hKU hU hUK (hL.mono hKr)
      (fun z hz => hunit z (hKr hz)) hQK hQU v z8
    simpa only [inter_eq_right.mpr hUK] using hh
  refine ⟨d, hd, lt_min hdr (dzM.trans ol0), hqC, hqU, a7I,
    hmem 1 (Or.inl rfl), hmem I (Or.inr rfl), ?_⟩
  exact tRU hR hB hA hs hb cQ hd
    (huC.mono (inter_subset_left.trans (closedBall_subset_ball hds)))
    (hL.mono hKr) (fun z hz => hunit z (hKr hz))
end PoincareMT.amO
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Complex Metric
open scoped Topology ContDiff
namespace PoincareMT.atB
open amO
theorem h4p
    {E : Type*} [Qf E] [Qn ℝ E]
    {H : ℂ → E} {r t : ℝ}
    (hH : Qo ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (ht : ‖(t : ℂ)‖ < r) :
    Qk (fun s : ℝ => H (s : ℂ))
      (fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) (t : ℂ) 1) t := by
  have hmem : (t : ℂ) ∈ closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im} :=
    ⟨mem_closedBall_zero_iff.mpr ht.le, by simp⟩
  have hdiff := (hH.differentiableOn one_ne_zero (t : ℂ) hmem).hasFDerivWithinAt
  have ae3 : ∀ᶠ s : ℝ in 𝓝 t,
      (s : ℂ) ∈ closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im} := by
    filter_upwards [(continuous_ofReal.norm.continuousAt).eventually (gt_mem_nhds ht)]
      with s hs
    exact ⟨mem_closedBall_zero_iff.mpr hs.le, by simp⟩
  simpa only [Function.comp_def, ofRealCLM_apply, ofReal_one] using
    hdiff.comp_hasDerivAt t ofRealCLM.hasDerivAt ae3
theorem olq
    {g : RiemannianMetric 3 lQ} {H : ℂ → lQ} {r t : ℝ}
    {c : ℝ → lQ} {I J : Set ℝ} {U : Set lQ}
    {sigma : lQ → ℝ} {V : lQ → lQ} (j : Fin 3)
    (hI : IsOpen I) (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ c I)
    (oO : ContDiffOn ℝ ∞ sigma U)
    (hH : ContDiffOn ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hHU : MapsTo H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) U)
    (u7 : ∀ q ∈ U, sigma q ∈ I)
    (hinv : ∀ s ∈ J, sigma (c s) = s)
    (hV : ∀ q ∈ U, V q = deriv c (sigma q))
    (hj : ∀ q ∈ U, V q j ≠ 0)
    (afn : ∀ s : ℝ, ‖(s : ℂ)‖ ≤ r → H (s : ℂ) ∈ c '' J)
    (ht : ‖(t : ℂ)‖ < r)
    (hdiag :
      let T := fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) (t : ℂ)
      g.inner (H (t : ℂ)) (T 1) (T 1) =
        g.inner (H (t : ℂ)) (T Complex.I) (T Complex.I))
    (aIE :
      let T := fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) (t : ℂ)
      g.inner (H (t : ℂ)) (T 1) (T Complex.I) = 0) :
    c9s j
        (b92 H (fun q => bOS (cQe (g.inner q) (V q) j))
          r (t : ℂ)) =
      b92 H (fun q => bOS (cQe (g.inner q) (V q) j))
        r (t : ℂ) := by
  have hmem : (t : ℂ) ∈ closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im} :=
    ⟨mem_closedBall_zero_iff.mpr ht.le, by simp⟩
  have jrU := hHU hmem
  have hd := h4p hH ht
  have ha : ∀ᶠ s : ℝ in 𝓝 t, H (s : ℂ) ∈ c '' J := by
    filter_upwards [(continuous_ofReal.norm.continuousAt).eventually (gt_mem_nhds ht)]
      with s hs
    exact afn s hs.le
  obtain ⟨a, ha⟩ := tQK hI hU hc oO hd.differentiableAt
    jrU (u7 _ jrU) hinv (hV _ jrU) ha
  have hcol : ∃ a : ℝ,
      fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) (t : ℂ) 1 =
        a • V (H (t : ℂ)) := ⟨a, hd.deriv.symm.trans ha⟩
  exact tQJ (g.inner (H (t : ℂ))) (V (H (t : ℂ)))
    _ _ j (hj _ jrU) (g.pos (H (t : ℂ))) hcol hdiag aIE
end PoincareMT.atB
end
end
section
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
universe u
namespace PoincareMT.u9
theorem od8
    {E : Type u} [Qf E] [Qn ℝ E]
    [FiniteDimensional ℝ E]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    {U : Set E} (hU : IsOpen U) (hB : Qo ℝ ∞ B U)
    (hinv : ∀ y ∈ U, (B y).IsInvertible)
    (hsymm : ∀ y ∈ U, ∀ v w, B y v w = B y w v)
    {x : E} (hx : x ∈ U) :
    ∃ e : Qj (E × E) (E × E),
      (x, 0) ∈ e.source ∧ e (x, 0) = (x, x) ∧
      e.source ⊆ U ×ˢ univ ∧ e.target ⊆ U ×ˢ U ∧
      Qo ℝ ∞ e e.source ∧
      Qo ℝ ∞ e.symm e.target ∧
      (∀ z ∈ e.source, (e z).1 = z.1) ∧
      ∃ Gamma : (E × E) × ℝ → E × E,
        Qo ℝ ∞ Gamma (e.source ×ˢ Ioo (-2 : ℝ) 2) ∧
        ∀ z ∈ e.source,
          Gamma (z, 0) = z ∧ (Gamma (z, 1)).1 = (e z).2 ∧
          ∀ t ∈ Ioo (-2 : ℝ) 2,
            (Gamma (z, t)).1 ∈ U ∧
            Qk (fun s => Gamma (z, s))
              (aMY B (Gamma (z, t))) t := by
  obtain ⟨epsilon, r, hepsilon, hr, bCl, Gamma, ahj, hspec, hzero, j6⟩ :=
    tC6 hU hB hinv hsymm hx
  let D := ball x epsilon ×ˢ ball (0 : E) r
  have hD : IsOpen D := isOpen_ball.prod isOpen_ball
  have hX : (x, (0 : E)) ∈ D := ⟨mem_ball_self hepsilon, mem_ball_self hr⟩
  let A : E × E → E × E := fun z => (z.1, (Gamma (z, 1)).1)
  have htime : ContDiff ℝ ∞ (fun z : E × E => (z, (1 : ℝ))) := by fun_prop
  have hA : Qo ℝ ∞ A D :=
    contDiffOn_fst.prodMk
      ((ahj.comp htime.contDiffOn (fun _ hz => ⟨hz, by norm_num⟩)).fst)
  have hAt : Qu ℝ ∞ A (x, 0) := hA.contDiffAt (hD.mem_nhds hX)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hder : HasFDerivAt A (fderiv ℝ A (x, 0)) (x, 0) :=
    (hAt.differentiableAt hn).hasFDerivAt
  let S : (E × E) ≃L[ℝ] (E × E) :=
    { toFun := fun z => (z.1, z.1 + z.2)
      invFun := fun z => (z.1, z.2 - z.1)
      left_inv := by intro z; ext <;> simp
      right_inv := by intro z; ext <;> simp
      map_add' := by intro z w; ext <;> simp [add_add_add_comm]
      map_smul' := by intro c z; ext <;> simp [smul_add]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hleft : (fderiv ℝ A (x, 0)).comp (ContinuousLinearMap.inl ℝ E E) =
      (S : (E × E) →L[ℝ] E × E).comp (ContinuousLinearMap.inl ℝ E E) := by
    have hcomp := hder.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : E))
    have hpos : HasFDerivAt (fun y : E => A (y, 0))
        ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) x := by
      apply ((hasFDerivAt_id x).prodMk (hasFDerivAt_id x)).congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hepsilon)] with y hy
      dsimp only [A]
      rw [hzero y hy 1 (by norm_num)]
      rfl
    refine (hcomp.unique hpos).trans ?_
    ext y <;> simp [S]
  have hright : (fderiv ℝ A (x, 0)).comp (ContinuousLinearMap.inr ℝ E E) =
      (S : (E × E) →L[ℝ] E × E).comp (ContinuousLinearMap.inr ℝ E E) := by
    have hcomp := hder.comp (0 : E) (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (0 : E))
    have abx : HasFDerivAt (fun v : E => A (x, v))
        ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) 0 := by
      exact (hasFDerivAt_const x (0 : E)).prodMk (j6 x (mem_ball_self hepsilon))
    refine (hcomp.unique abx).trans ?_
    ext v <;> simp [S]
  have hFS : fderiv ℝ A (x, 0) = (S : (E × E) →L[ℝ] E × E) :=
    ContinuousLinearMap.prod_ext hleft hright
  have oex : HasFDerivAt A (S : (E × E) →L[ℝ] E × E) (x, 0) := by
    rw [← hFS]
    exact hder
  have hfd : ContinuousAt (fderiv ℝ A) (x, 0) :=
    (hAt.fderiv_right (m := 0) (by simp)).continuousAt
  have bEO : {z : E × E | ∃ L : (E × E) ≃L[ℝ] (E × E),
      (L : (E × E) →L[ℝ] E × E) = fderiv ℝ A z} ∈ 𝓝 (x, 0) := by
    have h := S.nhds
    change Set.range (fun L : (E × E) ≃L[ℝ] (E × E) =>
      (L : (E × E) →L[ℝ] E × E)) ∈ 𝓝 (S : (E × E) →L[ℝ] E × E) at h
    rw [← hFS] at h
    exact hfd.preimage_mem_nhds h
  obtain ⟨delta, hdelta, hsub⟩ :=
    Metric.mem_nhds_iff.mp (inter_mem (hD.mem_nhds hX) bEO)
  let H := hAt.toOpenPartialHomeomorph A (f' := S) oex hn
  let e := H.restrOpen (ball (x, (0 : E)) delta) isOpen_ball
  have hsource : e.source ⊆ D := fun z hz => (hsub hz.2).1
  have heq : (e : E × E → E × E) = A := rfl
  have heX : (x, (0 : E)) ∈ e.source :=
    ⟨hAt.mem_toOpenPartialHomeomorph_source oex hn, mem_ball_self hdelta⟩
  have as4 : e (x, 0) = (x, x) := by
    change (x, (Gamma ((x, 0), 1)).1) = (x, x)
    rw [hzero x (mem_ball_self hepsilon) 1 (by norm_num)]
  have fEl : e.source ⊆ U ×ˢ univ :=
    fun z hz => ⟨bCl (hsource hz).1, mem_univ z.2⟩
  have tC7 : e.target ⊆ U ×ˢ U := by
    intro q hq
    have hz := hsource (e.map_target hq)
    have hAz : A (e.symm q) ∈ U ×ˢ U :=
      ⟨bCl hz.1, (hspec _ hz.1 _ hz.2).2 1 (by norm_num) |>.1⟩
    have hqeq : A (e.symm q) = q := e.right_inv hq
    exact hqeq ▸ hAz
  have dkA : Qo ℝ ∞ e e.source := hA.mono hsource
  have eJd : Qo ℝ ∞ e.symm e.target := by
    intro q hq
    have hqs := e.map_target hq
    obtain ⟨L, hL⟩ := (hsub hqs.2).2
    have hsmooth : Qu ℝ ∞ e (e.symm q) :=
      hA.contDiffAt (hD.mem_nhds (hsource hqs))
    have hdiff : HasFDerivAt e (L : (E × E) →L[ℝ] E × E) (e.symm q) := by
      rw [hL]
      exact (hsmooth.differentiableAt hn).hasFDerivAt
    exact (e.contDiffAt_symm hq hdiff hsmooth).contDiffWithinAt
  refine ⟨e, heX, as4, fEl, tC7, dkA, eJd,
    (fun _ _ => rfl), Gamma, ahj.mono (Set.prod_mono hsource Subset.rfl), ?_⟩
  intro z hz
  have h := hspec z.1 (hsource hz).1 z.2 (hsource hz).2
  refine ⟨h.1, ?_, h.2⟩
  rw [heq]
end PoincareMT.u9
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
variable {M : Type} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qi M] [Qp M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Ja M]
theorem yFk
    (P : auG) (K : oz 3 M)
    (p x : M) {r ν : ℝ} (hr : 0 < r) (hν : 0 ≤ ν)
    (hx : x ∈ (K.flow.metric 0).ball p r)
    (z9 : ENNReal.ofReal (ν * r ^ 3) ≤
      m7 (K.flow.metric 0) ((K.flow.metric 0).ball p r)) :
    ∃ G : oz 3 M, ∃ q : M, ∃ L : ℝ,
      G.kappa = K.kappa ∧ 0 < L ∧
      L = r * Real.sqrt ((K.flow.connection 0).aF x) / 2 ∧
      (G.flow.connection 0).aF q = 1 ∧
      (∀ t : ℝ, t ≤ 0 → ∀ y ∈ (G.flow.metric 0).ball q L,
        |(G.flow.connection t).iQ y| ≤ 4) ∧
      ∀ a : ℝ, 0 < a → a ≤ L →
        ENNReal.ofReal ((ν / 27) * a ^ 3) ≤
          m7 (G.flow.metric 0) ((G.flow.metric 0).ball q a) := by
  obtain ⟨q, s, _, hs, hsr, _, jg, hbound, hvol⟩ :=
    yFg P K p x hr hν hx z9
  let Q := (K.flow.connection 0).aF q
  have hQ : 0 < Q := P.ahx M K 0 le_rfl q
  have yT : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  obtain ⟨R⟩ := P.ev3 M bDx K.flow Q hQ 0
  let G := K.ch9 hQ (le_refl 0) R
  let L := Real.sqrt Q * s
  have hL : 0 < L := mul_pos yT hs
  have hball : (K.flow.metric 0).ball q s = (G.flow.metric 0).ball q L := by
    simpa only [zero_div, add_zero, Diffeomorph.coe_refl, id_eq, image_id'] using
      (K.mcu hQ (le_refl 0) R 0).ceW q s
  refine ⟨G, q, L, rfl, hL, ?_, ?_, ?_, ?_⟩
  · exact (mul_comm _ _).trans jg
  · rw [K.jZO]
    rw [show (0 : ℝ) + 0 / Q = 0 by simp]
    exact div_self hQ.ne'
  · intro t ht y hy
    change |((K.ch9 hQ (le_refl 0) R).flow.connection t).iQ y| ≤ 4
    rw [K.p3F, abs_div, abs_of_pos hQ]
    apply (div_le_iff₀ hQ).mpr
    rw [show (0 : ℝ) + t / Q = t / Q by simp]
    exact hbound (t / Q) (div_nonpos_of_nonpos_of_nonneg ht hQ.le) y (hball.symm ▸ hy)
  · intro a ha haL
    have ha' : 0 < a / Real.sqrt Q := div_pos ha yT
    have has : a / Real.sqrt Q ≤ s := (div_le_iff₀ yT).mpr (by
      simpa only [L, mul_comm] using haL)
    have hv := hvol (a / Real.sqrt Q) ha' (by linarith)
    have abK := (K.p3G
      hQ (le_refl 0) R q (a / Real.sqrt Q) (ν / 27)).mpr hv
    simpa only [mul_div_cancel₀ a yT.ne'] using abK
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle Filter
open PoincareMT.bY PoincareMT.bY.Frame
open Poincare.Geometry.avP.Operator Poincare.aPh
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.bfX
private theorem yzq
    {E : Type*} [Qf E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (e : Module.Basis ι ℝ E) {k : ℕ}
    {T : ℝ → aei E k} {D : aei E k} {t : ℝ}
    (h : ∀ v : Fin k → ι,
      Qk (fun s => T s (fun i => e (v i))) (D (fun i => e (v i))) t) :
    Qk T D t := by
  let C : aei E k →ₗ[ℝ] ((Fin k → ι) → ℝ) :=
    { toFun := fun S v => S (fun i => e (v i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hC : Function.Injective C := by
    intro S R heq
    apply aei.toMultilinear.injective
    apply Module.Basis.ext_multilinear (fun _ => e)
    intro v
    exact congrFun heq v
  obtain ⟨L, hL⟩ := C.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hC)
  have hLC (S : aei E k) : L (C S) = S :=
    congrArg (fun f : aei E k →ₗ[ℝ] aei E k => f S) hL
  have hd : Qk (fun s => C (T s)) (C D) t := hasDerivAt_pi.mpr h
  have hd' := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  change Qk (fun s => L (C (T s))) (L (C D)) t at hd'
  simpa only [hLC] using hd'
variable {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {a b : ℝ}
local instance (x : M) : FiniteDimensional ℝ (Qc (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
private theorem p3w
    (F : bY 3 M (Ico a b)) (hab : a < b)
    {t : ℝ} (ht : t ∈ Ico a b) (x : M)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (he : ∀ i j, (F.metric a).inner x (e i) (e j) = if i = j then 1 else 0) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    ∃ q : OrthonormalBasis (Fin 3) ℝ (TangentSpace (𝓡 3) x),
      ∀ i, q i = anK F t x (e i) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let c := e.map (dDA F t x).toLinearEquiv
  have hc : Orthonormal ℝ c := by
    rw [orthonormal_iff_ite]
    intro i j
    change (F.metric t).inner x (anK F t x (e i))
      (anK F t x (e j)) = _
    rw [fky F hab ht, he]
  exact ⟨c.toOrthonormalBasis hc, fun i => by
    rw [Module.Basis.coe_toOrthonormalBasis]
    rfl⟩
private theorem yzr
    [T2Space M] (F : bY 3 M (Ico a b))
    (aDO : ∀ s, (F.connection s).adt)
    (hab : a < b) {t : ℝ} (ht : t ∈ Ico a b) (x : M)
    (e : Module.Basis (Fin 3) ℝ (Qc (𝓡 3) x))
    (he : ∀ i j, (F.metric a).inner x (e i) (e j) = if i = j then 1 else 0)
    (i j : Fin 3) :
    (F.connection t).bed x
      ![anK F t x (e i), anK F t x (e j)] =
      (F.connection t).jW x
        (anK F t x (e (aFG i)))
        (anK F t x (e (aFH i)))
        (anK F t x (e (aFG j)))
        (anK F t x (e (aFH j))) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  obtain ⟨q, hq⟩ := p3w F hab ht x e he
  have h := (F.connection t).fW1
    (aDO t) x q i j
  simpa only [aO.cJR, bxm, hq] using h
private theorem mcj
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {g : RiemannianMetric 3 M} (x : M)
    (e : E ≃ₗ[ℝ] TangentSpace (𝓡 3) x)
    (he : ∀ v w, g.inner x (e v) (e w) = inner ℝ v w)
    (T : aei (TangentSpace (𝓡 3) x) 2) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    byZ (aei.toMultilinear.symm
      ((aei.toMultilinear T).compLinearMap (fun _ => e.toLinearMap))) =
      aei.toMultilinear.symm
        ((aei.toMultilinear (byZ T)).compLinearMap
          (fun _ => e.toLinearMap)) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact iB9 (e.isometryOfInner he).symm T
private theorem yzs [T2Space M]
    (F : bY 3 M (Ico a b))
    (aDO : ∀ s, (F.connection s).adt)
    (ay2 : ∀ t ∈ Ico a b, ∀ x : M,
      ∀ u v w z : TangentSpace (𝓡 3) x,
      HasDerivWithinAt (fun s => (F.connection s).jW x u v w z)
        ((F.connection t).agS (F.connection t).wX x ![u, v, w, z] +
          (F.connection t).aMV x u v w z) (Ico a b) t)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : M)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (he : ∀ i j, (F.metric a).inner x (e i) (e j) = if i = j then 1 else 0)
    (i j : Fin 3) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    HasDerivAt
      (fun s => (F.connection s).bed x
        ![anK F s x (e i), anK F s x (e j)])
      ((F.connection t).agS (F.connection t).bed x
        ![anK F t x (e i), anK F t x (e j)] +
        byZ ((F.connection t).a4s (aDO t) x)
          ![anK F t x (e i), anK F t x (e j)]) t := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  obtain ⟨q, hq⟩ := p3w F (ht.1.trans ht.2)
    ⟨ht.1.le, ht.2⟩ x e he
  have hL := (F.connection t).p3x
    (aDO t) x q i j
  have hR := (F.connection t).p3y
    (aDO t) x q i j
  simp only [hq] at hL hR
  rw [hR, hL]
  apply (yzt F aDO ay2 ht x
    (e (aFG i)) (e (aFH i)) (e (aFG j))
    (e (aFH j))).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact yzr F aDO (ht.1.trans ht.2) ⟨hs.1.le, hs.2⟩ x e he i j
def dFV (F : bY 3 M (Ico a b))
    (aDO : ∀ s, (F.connection s).adt) (t : ℝ) (x : M) :
    aei (Qc (𝓡 3) x) 2 :=
  aei.toMultilinear.symm
    ((aei.toMultilinear ((F.connection t).a4s (aDO t) x)).compLinearMap
      (fun _ => (anK F t x).toLinearMap))
@[simp] theorem mb9 (F : bY 3 M (Ico a b))
    (aDO : ∀ s, (F.connection s).adt)
    (t : ℝ) (x : M) (v : Fin 2 → Qc (𝓡 3) x) :
    dFV F aDO t x v =
      (F.connection t).bed x (fun i => anK F t x (v i)) :=
  (F.connection t).cJR (aDO t) x _
def iB8 (F : bY 3 M (Ico a b))
    (aDO : ∀ s, (F.connection s).adt) (t : ℝ) (x : M) :
    aei (Qc (𝓡 3) x) 2 :=
  aei.toMultilinear.symm
    ((aei.toMultilinear ((F.connection t).dOl
      ((F.connection t).eWC (aDO t)) x)).compLinearMap
      (fun _ => (anK F t x).toLinearMap))
@[simp] theorem p3l
    (F : bY 3 M (Ico a b))
    (aDO : ∀ s, (F.connection s).adt)
    (t : ℝ) (x : M) (v : Fin 2 → Qc (𝓡 3) x) :
    iB8 F aDO t x v =
      (F.connection t).agS (F.connection t).bed x
        (fun i => anK F t x (v i)) :=
  (F.connection t).hN9 _ x _
theorem yzn [T2Space M]
    (F : bY 3 M (Ico a b))
    (aDO : ∀ s, (F.connection s).adt)
    (ay2 : ∀ t ∈ Ico a b, ∀ x : M,
      ∀ u v w z : TangentSpace (𝓡 3) x,
      HasDerivWithinAt (fun s => (F.connection s).jW x u v w z)
        ((F.connection t).agS (F.connection t).wX x ![u, v, w, z] +
          (F.connection t).aMV x u v w z) (Ico a b) t)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    HasDerivAt (fun s => dFV F aDO s x)
      (iB8 F aDO t x +
        byZ (dFV F aDO t x)) t := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  have hn : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    simp
  let e := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) x)).reindex (finCongr hn)
  have he (i j : Fin 3) : (F.metric a).inner x (e i) (e j) =
      if i = j then 1 else 0 := e.inner_eq_ite i j
  apply yzq e.toBasis
  intro v
  have aWX : (fun i => e.toBasis (v i)) = ![e (v 0), e (v 1)] := by
    ext i
    fin_cases i <;> rfl
  simp only [aWX, aei.add_apply, p3l]
  have xO := yzs F aDO ay2 ht x e.toBasis he
    (v 0) (v 1)
  have aQ9 := mcj x (dDA F t x).toLinearEquiv
    (fky F (ht.1.trans ht.2) ⟨ht.1.le, ht.2⟩ x)
    ((F.connection t).a4s (aDO t) x)
  change byZ (dFV F aDO t x) = _ at aQ9
  rw [aQ9]
  simp only [LinearEquiv.apply_symm_apply, MultilinearMap.compLinearMap_apply]
  convert xO using 1
  · funext s
    exact mb9 F aDO s x _
  · congr 2 <;> ext i <;> fin_cases i <;> rfl
end PoincareMT.bfX
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Poincare.Gluing Poincare.Analysis.Calculus
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.M30
theorem yL6
    {ι : Type u} {n : ℕ}
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type v} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    {W : Set ℝ} (hW : IsOpen W) (cKv : Set.OrdConnected W)
    (bxy : W.Nontrivial)
    {J : ℕ → Set ℝ} (aeN : ∀ k, bY n (M k) (J k))
    (htime : ∀ a b : ℝ, Icc a b ⊆ W →
      ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (i : ι) (e : ∀ k, Piece U i → M k)
    (he : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k))
    (g : ℝ → Poincare.Gluing.a7w U hU i)
    (hg : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
        (I := 𝓡 n) (n := ∞)
      RiemannianMetric.ahF g W)
    (B : ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hcoeff : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
        (I := 𝓡 n) (n := ∞)
      ∀ t ∈ W, ∀ (x : Piece U i) v w, (g t).inner x v w = B (t, x) v w)
    (nQ : ∀ m K, IsCompact K → K ⊆ W ×ˢ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
          ((aeN k).metric p.1).c7
            (adN.aeT U hU (e k)) p.2))
      (iteratedFDeriv ℝ m B) atTop K) :
    letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 n) (n := ∞)
    ∃ F : bY n (Piece U i) W, F.metric = g := by
  classical
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  have hlocal : ∀ t ∈ W, ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
      ∃ F : bY n (Piece U i) V, F.metric = g := by
    intro t ht
    obtain ⟨a, b, _, f01, eyQ⟩ :=
      exists_Icc_mem_subset_of_mem_nhds (hW.mem_nhds ht)
    have htab : t ∈ Ioo a b := Icc_mem_nhds_iff.mp f01
    have hwin : Ioo a b ⊆ W := Ioo_subset_Icc_self.trans eyQ
    have hne : (Ioo a b).Nontrivial := by
      refine ⟨t, htab, (t + b) / 2, ⟨?_, ?_⟩, ?_⟩ <;> rcases htab with ⟨ha, hb⟩ <;>
        linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htime a b eyQ)
    let mfO (k : ℕ) : bY n (M (k + N)) (Ioo a b) :=
      Poincare.Geometry.bY.ad8.asr (aeN (k + N))
        (fun _ hs ↦ hN (k + N) (by omega) (Ioo_subset_Icc_self hs))
        ordConnected_Ioo hne
    refine ⟨Ioo a b, isOpen_Ioo, htab, ?_⟩
    apply adN.ivl U hU isOpen_Ioo mfO i
      (fun k ↦ e (k + N)) (fun k ↦ he (k + N)) g
      (hg.mono (prod_mono hwin (Subset.refl _))) B
      (fun s hs ↦ hcoeff s (hwin hs))
    intro m K hK hKU
    have hconv := nQ m K hK (hKU.trans (prod_mono hwin (Subset.refl _)))
    intro V hV
    exact (tendsto_add_atTop_nat N).eventually (hconv V hV)
  obtain ⟨t0, ht0⟩ := bxy.nonempty
  let time : ℝ → ℝ := fun t ↦ if t ∈ W then t else t0
  have yMP (t : ℝ) : time t ∈ W := by
    dsimp [time]
    split_ifs with ht
    · exact ht
    · exact ht0
  choose V hV htV G hG using fun t ↦ hlocal (time t) (yMP t)
  let g' : ℝ → RiemannianMetric n (Piece U i) := fun t ↦ (G t).metric t
  have hgg : g' = g := by
    funext t
    exact congrFun (hG t) t
  refine ⟨{
    metric := g'
    connection := fun t ↦ (G t).connection t
    interval := cKv
    nontrivial := bxy
    smooth := by simpa only [hgg] using hg
    equation := ?_ }, hgg⟩
  intro t ht x v w
  have hmem : t ∈ V t := by
    simpa only [time, if_pos ht] using htV t
  have hd := ((G t).equation t hmem x v w).hasDerivAt ((hV t).mem_nhds hmem)
  apply HasDerivAt.hasDerivWithinAt
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall fun s ↦ by
    change ((G s).metric s).inner x v w = ((G t).metric s).inner x v w
    rw [hG s, hG t]
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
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
private theorem wen
    (hconv : aqw G e) (p : G.limit.carrier.carrier)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ V ∈ 𝓝 p, ∀ᶠ k in atTop, ∀ x ∈ V, ∀ v : Qc (𝓡 3) x,
      |dDo (e k) 0 x v v -
          (G.limit.flow.flow.metric 0).inner x v v| ≤
        epsilon * (G.limit.flow.flow.metric 0).inner x v v := by
  let E := Qa ℝ (Fin 3)
  let : Qf (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let c := extChartAt (𝓡 3) p
  let g := G.limit.flow.flow.metric 0
  have hpc : p ∈ c.source := mem_extChartAt_source p
  obtain ⟨K, c79, hKt, hK⟩ := local_compact_nhds
    ((isOpen_extChartAt_target (I := 𝓡 3) p).mem_nhds (c.map_source hpc))
  have hcont : Qr (g.c7 c.symm) K := by
    intro z hz
    exact (g.aii
      ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 3) p).mem_nhds (hKt hz)))).continuousAt.continuousWithinAt
  have hpos : ∀ z ∈ K, ∀ w : E, w ≠ 0 → 0 < g.c7 c.symm z w w := by
    intro z hz w hw
    apply g.pos
    have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
      (I := 𝓡 3) (hKt hz)
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hcomp
    intro hzero
    have h := congrArg (fun L ↦ L w) hcomp
    change mfderiv (𝓡 3) (𝓡 3) c (c.symm z)
      (mfderiv (𝓡 3) (𝓡 3) c.symm z w) = w at h
    erw [hzero, map_zero] at h
    exact hw h.symm
  obtain ⟨a, ha, jG⟩ := b4G hK hcont hpos
  have hcoeff := Metric.tendstoUniformlyOn_iff.mp
    (hconv.pep p hK hKt)
    (epsilon * a) (mul_pos hepsilon ha)
  let V := c.source ∩ c ⁻¹' K
  have hV : V ∈ 𝓝 p := inter_mem
    ((isOpen_extChartAt_source (I := 𝓡 3) p).mem_nhds hpc)
    ((continuousAt_extChartAt (I := 𝓡 3) p).preimage_mem_nhds c79)
  refine ⟨V, hV, ?_⟩
  filter_upwards [hcoeff] with k hk x hx v
  let w := mfderiv (𝓡 3) (𝓡 3) c x v
  have hnorm : ‖(e k).dTr p (c x) -
      g.c7 c.symm (c x)‖ ≤ epsilon * a := by
    simpa only [dist_eq_norm, norm_sub_rev] using (hk (c x) hx.2).le
  have hbound : |(e k).dTr p (c x) w w -
      g.c7 c.symm (c x) w w| ≤
        epsilon * g.c7 c.symm (c x) w w := by
    calc
      _ ≤ ‖(e k).dTr p (c x) -
          g.c7 c.symm (c x)‖ * ‖w‖ * ‖w‖ := by
        simpa only [sub_apply, Real.norm_eq_abs] using
          ((e k).dTr p (c x) -
            g.c7 c.symm (c x)).le_opNorm₂ w w
      _ ≤ epsilon * (a * ‖w‖ ^ 2) := by
        simpa only [pow_two, mul_assoc] using
          mul_le_mul_of_nonneg_right hnorm (mul_nonneg (norm_nonneg w) (norm_nonneg w))
      _ ≤ _ := mul_le_mul_of_nonneg_left (jG (c x) hx.2 w) hepsilon.le
  have hderiv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓡 3) hx.1
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hderiv
  have hv : mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w = v :=
    congrArg (fun L ↦ L v) hderiv
  have hcx : c.symm (c x) = x := c.left_inv hx.1
  change |dDo (e k) 0 (c.symm (c x))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w)
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w) -
    g.inner (c.symm (c x))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w)
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w)| ≤
    epsilon * g.inner (c.symm (c x))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w)
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w) at hbound
  erw [hv, hcx] at hbound
  exact hbound
theorem weo
    (hconv : aqw G e)
    {K : Set G.limit.carrier.carrier} (hK : Qm K)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v : Qc (𝓡 3) x,
      |dDo (e k) 0 x v v -
          (G.limit.flow.flow.metric 0).inner x v v| ≤
        epsilon * (G.limit.flow.flow.metric 0).inner x v v := by
  classical
  choose V hV hbound using fun p ↦ hconv.wen p hepsilon
  obtain ⟨s, _, hs⟩ := hK.elim_nhds_subcover V (fun x _ ↦ hV x)
  filter_upwards [s.eventually_all.mpr (fun x _ ↦ hbound x)] with k hk x hx v
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs hx)
  exact hk p hp x hxp v
theorem ino
    (hconv : aqw G e)
    {K : Set G.limit.carrier.carrier} (hK : Qm K)
    {C : ℝ} (hC : 1 < C) :
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v : Qc (𝓡 3) x,
      Real.sqrt (dDo (e k) 0 x v v) ≤
        C * (G.limit.flow.flow.metric 0).cV x v ∧
      (G.limit.flow.flow.metric 0).cV x v ≤
        C * Real.sqrt (dDo (e k) 0 x v v) := by
  have hCpos : 0 < C := zero_lt_one.trans hC
  have j4 : 0 < C ^ 2 - 1 := by nlinarith
  have jG : 0 < 1 - C⁻¹ ^ 2 := by
    have hi := inv_pos.mpr hCpos
    have hi1 := (inv_lt_one₀ hCpos).mpr hC
    nlinarith
  let epsilon := min (C ^ 2 - 1) (1 - C⁻¹ ^ 2)
  filter_upwards [hconv.weo hK
    (lt_min j4 jG)] with k hk x hx v
  let a := (G.limit.flow.flow.metric 0).inner x v v
  let b := dDo (e k) 0 x v v
  have ha : 0 ≤ a := by
    by_cases hv : v = 0
    · simp [a, hv]
    · exact ((G.limit.flow.flow.metric 0).pos x v hv).le
  have hh := abs_le.mp (hk x hx v)
  change -(epsilon * a) ≤ b - a ∧ b - a ≤ epsilon * a at hh
  have he1 : epsilon ≤ C ^ 2 - 1 := min_le_left _ _
  have he2 : epsilon ≤ 1 - C⁻¹ ^ 2 := min_le_right _ _
  have hab : b ≤ C ^ 2 * a := by
    have hm := mul_le_mul_of_nonneg_right he1 ha
    nlinarith [hh.2]
  have hba : a ≤ C ^ 2 * b := by
    have hh' : C⁻¹ ^ 2 * a ≤ b := by
      have hm := mul_le_mul_of_nonneg_right he2 ha
      nlinarith [hh.1]
    have hm := mul_le_mul_of_nonneg_left hh' (sq_nonneg C)
    have hi : C ^ 2 * C⁻¹ ^ 2 = 1 := by field_simp
    simpa only [← mul_assoc, hi, one_mul] using hm
  change Real.sqrt b ≤ C * Real.sqrt a ∧ Real.sqrt a ≤ C * Real.sqrt b
  constructor
  · rw [← Real.sqrt_sq hCpos.le, ← Real.sqrt_mul (sq_nonneg C)]
    exact Real.sqrt_le_sqrt hab
  · rw [← Real.sqrt_sq hCpos.le, ← Real.sqrt_mul (sq_nonneg C)]
    exact Real.sqrt_le_sqrt hba
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
theorem RiemannianMetric.pet
    {M N : Type*} [Qb M] [Qb N]
    [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    [Qe (Qa ℝ (Fin 3)) N] [Qg (𝓡 3) ∞ N]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qd (𝓡 3) (𝓡 3) 1 f U)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ z ∈ U, ∀ v : Qc (𝓡 3) z,
      h.cV (f z) (mfderiv (𝓡 3) (𝓡 3) f z v) ≤ C * g.cV z v) :
    aog h (f '' U) ≤ ENNReal.ofReal C * aog g U := by
  apply sSup_le
  rintro _ ⟨⟨x, y⟩, rfl⟩
  obtain ⟨a, ha, hax⟩ := x.property
  obtain ⟨b, hb, hby⟩ := y.property
  change adk h (f '' U) x y ≤ _
  rw [← hax, ← hby]
  apply (g.imN h hU hf
    (fun _ hz => mem_image_of_mem f hz) hC hbound a b).trans
  have hdiam : adk g U a b ≤ aog g U :=
    le_sSup ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  exact mul_le_mul_right hdiam _
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem wel
    (hconv : aqw G e)
    (A : nJ (G.limit.flow.flow.metric 0)) :
    ∀ᶠ k in atTop,
      aog ((S.term (G.subsequence k)).flow.flow.metric 0)
          ((fun x => ((e k).toFun (0, x)).2) '' A.carrier) ≤
        ENNReal.ofReal 2 * aog (G.limit.flow.flow.metric 0) A.carrier := by
  have hcompact := A.djY (G.limit.flow.complete 0 le_rfl)
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  filter_upwards [hconv.peu hcompact,
    eventually_ge_atTop j] with k hk hkj
  let f := fun x => ((e k).toFun (0, x)).2
  have hsub : A.carrier ⊆ G.exhaustion k :=
    fun _ hx => hmono hkj (hj (subset_closure hx))
  apply (G.limit.flow.flow.metric 0).pet
    ((S.term (G.subsequence k)).flow.flow.metric 0) A.rO
    (fun x hx => ((e k).eSy (G.ae9 k) (mem_Iic.mpr le_rfl)
      (hsub hx)).contMDiffWithinAt.of_le (by simp)) (by norm_num : (0 : ℝ) < 2)
  intro x hx v
  have hb := hk x (subset_closure hx) v
  have hnonneg : 0 ≤ (G.limit.flow.flow.metric 0).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((G.limit.flow.flow.metric 0).pos x v hv).le
  have hb' : ((S.term (G.subsequence k)).flow.flow.metric 0).inner (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤
        2 ^ 2 * (G.limit.flow.flow.metric 0).inner x v v := by
    change ((S.term (G.subsequence k)).flow.flow.metric 0).inner (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤
        2 * (G.limit.flow.flow.metric 0).inner x v v at hb
    linarith
  have h := Real.sqrt_le_sqrt hb'
  rw [Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
  exact h
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
private noncomputable def bhA : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 :=
  fun x => ⟨x.val / 2, by constructor <;> linarith [x.property.1, x.property.2]⟩
private theorem lEW : Topology.IsOpenEmbedding bhA := by
  apply isOpen_Ioo.isOpenEmbedding_subtypeVal.of_comp bhA
  convert
    (Homeomorph.mulRight₀ (2 : ℝ)⁻¹ (by norm_num)).isOpenEmbedding.comp
      (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal using 1
  ext x
  simp [bhA, div_eq_mul_inv]
private theorem wdu
    {M : Type*} [Qb M]
    (f : aSh × Ioo (-1 : ℝ) 1 → M)
    (hf : Topology.IsOpenEmbedding f) :
    ∃ (g : aSh × Ioo (-1 : ℝ) 1 → M) (C : Set M),
      Topology.IsOpenEmbedding g ∧ Qm C ∧ range g ⊆ C := by
  let i : Icc (-1 / 2 : ℝ) (1 / 2) → Ioo (-1 : ℝ) 1 :=
    fun x => ⟨x.val, by constructor <;> linarith [x.property.1, x.property.2]⟩
  let F : aSh × Icc (-1 / 2 : ℝ) (1 / 2) → M :=
    fun p => f (p.1, i p.2)
  have hF : Qz F := hf.continuous.comp
    (continuous_fst.prodMk (continuous_snd.subtype_val.subtype_mk _))
  refine ⟨f ∘ Prod.map id bhA, range F,
    hf.comp (Topology.IsOpenEmbedding.id.prodMap lEW),
    isCompact_range hF, ?_⟩
  rintro _ ⟨⟨p, s⟩, rfl⟩
  refine ⟨(p, ⟨s.val / 2, ?_⟩), rfl⟩
  constructor <;> linarith [s.property.1, s.property.2]
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace bdZ
theorem eSk
    {kappa : ℝ} {S : ami kappa}
    {G : aFe S} (T : bdZ G)
    (hsource : ∀ k, aRm (S.term k).flow) :
    aRm G.limit.flow := by
  rintro ⟨f, hf⟩
  obtain ⟨g, C, hg, hC, hrange⟩ := wdu f hf
  obtain ⟨j, hj⟩ := G.aoZ hC
  obtain ⟨e, _, _, _⟩ := T.dTg
  let E := (e j).baT (mem_Iic.mpr le_rfl) (G.ae9 j)
  have hgs (p : aSh × Ioo (-1 : ℝ) 1) : g p ∈ E.source :=
    hj (hrange (mem_range_self p))
  let g' : aSh × Ioo (-1 : ℝ) 1 → E.source := fun p => ⟨g p, hgs p⟩
  have hg' : Topology.IsOpenEmbedding g' :=
    E.open_source.isOpenEmbedding_subtypeVal.of_comp g' hg
  apply hsource (G.subsequence j)
  exact ⟨E ∘ g, E.isOpenEmbedding_restrict.comp hg'⟩
end bdZ
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Poincare.Gluing Poincare.Analysis.Calculus
open scoped Manifold ContDiff Topology
namespace PoincareMT.adN
variable {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
theorem zl0
    {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    {T : ℝ} {J : ℕ → Set ℝ} (aeN : ∀ k, bY n (M k) (J k))
    (htime : ∀ a b : ℝ, b < T → ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (i : ι) (e : ∀ k, Piece U i → M k)
    (he : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k))
    (g : ℝ → a7w U hU i)
    (hg : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      RiemannianMetric.ahF g (Iio T))
    (B : ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hcoeff : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      ∀ t ∈ Iio T, ∀ (x : Piece U i) v w, (g t).inner x v w = B (t, x) v w)
    (nQ : ∀ m K, IsCompact K → K ⊆ Iio T ×ˢ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        ((aeN k).metric p.1).c7 (aeT U hU (e k)) p.2))
      (iteratedFDeriv ℝ m B) atTop K) :
    letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∃ F : bY n (Piece U i) (Iio T), F.metric = g := by
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  apply bY.zlT g hg
  intro t ht
  let a := t - 1
  let b := (t + T) / 2
  have ha : a < t := by dsimp [a]; linarith
  have htb : t < b := by dsimp [b]; linarith
  have hb : b < T := by dsimp [b]; linarith
  have hwin : Ioo a b ⊆ Iio T := fun s hs ↦ hs.2.trans hb
  have hne : (Ioo a b).Nontrivial := by
    refine ⟨t, ⟨ha, htb⟩, (t + b) / 2, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htime a b hb)
  let mfO (k : ℕ) : bY n (M (k + N)) (Ioo a b) :=
    Poincare.Geometry.bY.ad8.asr (aeN (k + N))
      (fun _ hs ↦ hN (k + N) (by omega) (Ioo_subset_Icc_self hs))
      ordConnected_Ioo hne
  refine ⟨Ioo a b, isOpen_Ioo, ⟨ha, htb⟩, ?_⟩
  apply ivl U hU isOpen_Ioo mfO i
    (fun k ↦ e (k + N)) (fun k ↦ he (k + N)) g
    (hg.mono (prod_mono hwin (Subset.refl _))) B
    (fun s hs ↦ hcoeff s (hwin hs))
  intro m K hK hKU
  have hconv := nQ m K hK (hKU.trans (prod_mono hwin (Subset.refl _)))
  intro V hV
  exact (tendsto_add_atTop_nat N).eventually (hconv V hV)
end PoincareMT.adN
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
theorem znm
    {ι : Type*} [Nonempty ι] {n : ℕ}
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i)) (hO : buN U hU O)
    {J : Set ℝ} (g : ℝ → ∀ i, a7w U hU i)
    (lV : ∀ t, bK7 U hU O (g t))
    (F : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
      ∀ i, bY n (Piece U i) J)
    (hF : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
      ∀ i, (F i).metric = fun t => g t i)
    (t₀ : ℝ)
    (D₀ : letI := atE U hU O
      letI := aQU U hU O hO
      aO (bof U hU O hO (g t₀) (lV t₀))) :
    letI := atE U hU O
    letI := aQU U hU O hO
    ∃ FQ : bY n (Quotient O.setoid) J,
      FQ.metric = fun t => bof U hU O hO (g t) (lV t) := by
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let := atE U hU O
  let := aQU U hU O hO
  have hg : ∀ i, RiemannianMetric.ahF (fun t => g t i) J := by
    intro i
    rw [← hF i]
    exact (F i).smooth
  apply bY.gHA F
    (fun t => bof U hU O hO (g t) (lV t))
    (qkq U hU O hO (fun i t => g t i) hg lV)
    t₀ D₀ O.include (cxX U hU O hO)
  · intro y
    have hy : y ∈ ⋃ i, Set.range (O.include i) := by rw [O.jTp]; trivial
    simpa only [mem_iUnion, mem_range] using hy
  · intro t _ i x a b
    rw [hF i]
    exact faR U hU O hO (g t) (lV t) i x a b
theorem mfw
    {ι : Type*} [Nonempty ι] {n : ℕ}
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i)) (hO : buN U hU O)
    {J : Set ℝ} (g : ℝ → ∀ i, a7w U hU i)
    (lV : ∀ t, bK7 U hU O (g t))
    (F : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
      ∀ i, bY n (Piece U i) J)
    (hF : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
      ∀ i, (F i).metric = fun t => g t i) :
    letI := atE U hU O
    letI := aQU U hU O hO
    ∃ FQ : bY n (Quotient O.setoid) J,
      FQ.metric = fun t => bof U hU O hO (g t) (lV t) := by
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let := atE U hU O
  let := aQU U hU O hO
  have hq := cxX U hU O hO
  have hcover : ∀ y, ∃ i x, O.include i x = y := by
    intro y
    have hy : y ∈ ⋃ i, Set.range (O.include i) := by rw [O.jTp]; trivial
    simpa only [mem_iUnion, mem_range] using hy
  let D₀ := (bof U hU O hO (g 0) (lV 0)).eJE
    (g 0) (fun i => RiemannianMetric.jkE (U i) (hU i) (g 0 i))
    O.include (fun i => (hq i).contMDiff)
    (fun i x => ⟨(hq i x).mfderivToContinuousLinearEquiv (by simp), rfl⟩)
    (faR U hU O hO (g 0) (lV 0)) hcover
  exact znm U hU O hO
    g lV F hF 0 D₀
end PoincareMT.adN
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure jzR
    (ag7 : aVC.{u})
    {aoN : aLi.{u}}
    (ari : a1z ag7 aoN)
    {M : Type u} [Qb M]
    [Qe lQ M] [Qg (𝓡 3) ∞ M]
    {a b T : ℝ}
    (eOB : bY 3 M (Set.Icc a b))
    (ff6 : Set.Icc (0 : ℝ) T → ℝ)
    (events : Set ℝ) where
  ordered : a < b
  inside : 0 ≤ a ∧ b ≤ T
  u0N : Disjoint events (Set.Ioc a b)
  input : bLt M a b
  oMh : input.flow = eOB
  eOC : eOA input
  predecessors : ljY ag7 ari input eOC
  conclusion : oMi ag7 ari input eOC predecessors
  interval : Set.Icc a b → Set.Icc (0 : ℝ) T
  ff7 : ∀ s, (interval s).1 = s.1
  ff8 : ∀ s,
    ff6 (interval s) = bhh input s
structure boD
    {g₀ : k5}
    (D : ayb.{u} g₀)
    (W : aFb D.flow)
    {T : ℝ} (P : aMw D.flow T W)
    (K : aO9 D)
    (C : aRf D K)
    (H : aUv D W P K C)
    (B : aGH)
    (A : baw D W P K C H B)
    (q : aGf)
    (ag7 : aVC.{u})
    {aoN : aLi.{u}}
    (ari : a1z ag7 aoN) where
  fNa : 0 ≤ T
  slice : ∀ s : Set.Icc (0 : ℝ) T,
    b05 q (P.component s)
  oMj : ∀ s,
    (slice s).a8A = D.flow.metric s.1
  icF : ∀ {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T),
    Disjoint D.flow.lG (Set.Ioc a b) →
      bY 3
        (P.component ⟨a, ⟨ha, hab.le.trans hb⟩⟩).carrier.carrier
        (Set.Icc a b)
  u0O : ∀ {a b : ℝ}
      (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
      (hJ : Disjoint D.flow.lG (Set.Ioc a b))
      (s : Set.Icc a b) (x v w),
    ((icF ha hab hb hJ).metric s.1).inner x v w =
      ((D.flow.am3 a b hab
        (fun _u hu => P.afN
          ⟨ha.trans hu.1, hu.2.trans hb⟩) hJ).flow.metric s.1).inner
        ((P.component ⟨a, ⟨ha, hab.le.trans hb⟩⟩).inclusion x)
        (mfderiv (𝓡 3) (𝓡 3)
          (P.component ⟨a, ⟨ha, hab.le.trans hb⟩⟩).inclusion x v)
        (mfderiv (𝓡 3) (𝓡 3)
          (P.component ⟨a, ⟨ha, hab.le.trans hb⟩⟩).inclusion x w)
  oMk : ∀ {a b : ℝ}
      (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
      (hJ : Disjoint D.flow.lG (Set.Ioc a b))
      (s : Set.Icc a b) (x),
    ((icF ha hab hb hJ).connection s.1).aF x =
      ((D.flow.am3 a b hab
        (fun _u hu => P.afN
          ⟨ha.trans hu.1, hu.2.trans hb⟩) hJ).flow.connection s.1).aF
        ((P.component ⟨a, ⟨ha, hab.le.trans hb⟩⟩).inclusion x)
  width : Set.Icc (0 : ℝ) T → ℝ
  jzP : ∀ s,
    width s = bdN q (slice s).metric
      (P.component s).basepoint (slice s).alpha
  d7I : Set.Icc (0 : ℝ) T → ℝ
  oMl : ∀ s,
    d7I s = sInf (Set.range (fun x : (P.component s).carrier.carrier =>
      (slice s).connection.aF x))
  clO : ∀ s,
    -6 / (1 + 4 * s.1) ≤ d7I s
  esz : jzS
    (↑P.lG : Set ℝ) 0 T
  icG : ∀ {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T),
    ∀ hJ : Disjoint D.flow.lG (Set.Ioc a b),
    Nonempty (jzR (M :=
          (P.component ⟨a, ⟨ha, hab.le.trans hb⟩⟩).carrier.carrier)
        ag7 ari (eOB := icF ha hab hb hJ) width
        D.flow.lG (a := a) (b := b) (T := T))
  dQW : ∀ (S : Set.Icc (0 : ℝ) T)
      (hS : S.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice S.1).carrier),
      ∀ hdelta : D.flow.parameters.delta S.1 <
        bST D.flow.aj5,
      ∀ hh : D.flow.parameters.h S.1 <
        bSU D.flow.aj5,
      ∀ (eta : ℝ) (jh : 0 < eta),
        gw1 B A q S hS hpost hdelta hh eta jh
structure cAt
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    {q : aGf}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
    (X : boD D W P K C H B A q ag7 ari) where
  gwX : ∀ s, 0 ≤ X.width s
  icH : ∀ s : Set.Icc (0 : ℝ) T,
    s.1 < T → ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ t : Set.Icc (0 : ℝ) T, s.1 < t.1 → t.1 < s.1 + delta →
        (X.width t - X.width s) / (t.1 - s.1) ≤
          -2 * Real.pi - X.d7I s / 2 * X.width s + epsilon
  u0P : ∀ s : Set.Icc (0 : ℝ) T,
    s.1 ∉ (↑P.lG : Set ℝ) →
      ContinuousAt X.width s
  oMm : ∀ s : Set.Icc (0 : ℝ) T,
    s.1 ∈ (↑P.lG : Set ℝ) → ∀ epsilon : ℝ, 0 < epsilon →
      ∃ delta : ℝ, 0 < delta ∧
        ∀ t : Set.Icc (0 : ℝ) T,
          s.1 - delta < t.1 → t.1 < s.1 → X.width s ≤ X.width t + epsilon
  u0Q : ∀ s : Set.Icc (0 : ℝ) T,
    s.1 ∈ (↑P.lG : Set ℝ) → ∀ epsilon : ℝ, 0 < epsilon →
      ∃ delta : ℝ, 0 < delta ∧
        ∀ t : Set.Icc (0 : ℝ) T,
          s.1 ≤ t.1 → t.1 < s.1 + delta → |X.width t - X.width s| < epsilon
structure oMn
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    {q : aGf}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
    (X : boD D W P K C H B A q ag7 ari) : Prop where
  bhi : ∀ {a b : ℝ}
      (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
      (hJ : Disjoint D.flow.lG (Set.Ioc a b)),
      bIH B
        (P.component ⟨a, ⟨ha, hab.le.trans hb⟩⟩).basepoint
        (P.component ⟨b, ⟨ha.trans hab.le, hb⟩⟩).basepoint
        (bAt
          (P.bhi
            ⟨a, ⟨ha, hab.le.trans hb⟩⟩
            ⟨b, ⟨ha.trans hab.le, hb⟩⟩ hab hJ))
        (X.slice ⟨a, ⟨ha, hab.le.trans hb⟩⟩).alpha
        (X.slice ⟨b, ⟨ha.trans hab.le, hb⟩⟩).alpha
  dQW : ∀ (S : Set.Icc (0 : ℝ) T)
      (hS : S.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice S.1).carrier),
      ∀ hdelta : D.flow.parameters.delta S.1 <
        bST D.flow.aj5,
      ∀ hh : D.flow.parameters.h S.1 <
        bSU D.flow.aj5,
      ∀ (eta : ℝ) (jh : 0 < eta),
      ∀ s : Set.Icc (0 : ℝ) T,
        ∀ iJ : S.1 - (X.dQW S hS hpost hdelta hh eta jh).delta < s.1,
        ∀ aeP : s.1 < S.1,
        ∀ aw7 : (D.flow.event S.1 hS).kQ < s.1,
        ∀ hJ : Disjoint D.flow.lG
          (Set.Ioc (D.flow.event S.1 hS).kQ s.1),
        let E := (X.dQW S hS hpost hdelta hh eta jh).transport
          s iJ aeP aw7 hJ
        And (HEq E.pre.alpha (X.slice s).alpha)
          (And (HEq E.post.alpha (X.slice S).alpha)
            (bfF.map
              (B.transport 2) E.jzT.loop
              (aBg (n := 2) E.loop.map
                (E.loop.caT (rfl :
                  E.f (P.component s).basepoint =
                    E.f (P.component s).basepoint)) E.pre.alpha) =
                E.post.alpha))
structure jzO
    {g₀ : k5} {D : ayb.{u} g₀}
    {W : aFb D.flow} {T : ℝ}
    {P : aMw D.flow T W}
    {K : aO9 D} {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    (S : aPQ.{u})
    {ag7 : aVC.{u}} {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
    (initial : bWU S (P.component (a7T P)) (D.flow.metric 0))
    (X : boD D W P K C H B A S.quotient ag7 ari) : Prop where
  estimate : cAt X
  oMo : oMn X
  aPW_eq : (X.slice (a7T P)).metric = initial.metric
  oMg : (X.slice (a7T P)).alpha = initial.alpha
  b5T : ∀ s,
    (X.slice s).cH2 =
      (S.core (P.component s).compact (P.component s).connected
        (P.component s).basepoint (X.slice s).aRI).boE
def ffZ : Prop :=
  ∀ {g₀ : k5}
    (D : ayb.{u} g₀)
    (W : aFb D.flow)
    {T : ℝ} (P : aMw D.flow T W)
    (_hcomparison : dBo D.flow (Set.Icc 0 T))
    (_hscalar : esu D.flow (Set.Icc 0 T))
    (K : aO9 D)
    (C : aRf D K)
    (H : aUv D W P K C)
    (B : aGH)
    (A : baw D W P K C H B)
    (S : aPQ.{u})
    (initial : bWU S (P.component (a7T P)) (D.flow.metric 0))
    (ag7 : b5R.{u} S.quotient)
    {aoN : aLi.{u}}
    (ari : a1z ag7.toaVC aoN)
    (aPI : bR3.{u})
    (_hM66 : daU ag7.toaVC aPI ari),
    Nonempty {X : boD D W P K C H B A S.quotient
        ag7.toaVC ari //
      jzO S initial X}
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle Topology ENNReal intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
theorem u0y
    (ag7 : aVC.{u})
    (aPI : bR3.{u})
    {aoN : aLi.{u}}
    (ari : a1z ag7 aoN)
    {a b : ℝ} (P : bLt M a b) (C : eOA P)
    (t : Set.Icc a b) (_ht : t.1 < b)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ s : Set.Icc a b, t.1 < s.1 → s.1 < t.1 + delta →
        (bhh P s - bhh P t) / (s.1 - t.1) ≤
          -2 * Real.pi -
            aSJ P.flow t.1 / 2 * bhh P t + epsilon := by
  have hr : Qr (aSJ P.flow) (Set.Icc a b) :=
    continuousOn_iff_continuous_domRestrict.mpr C.jzL
  obtain ⟨delta, hdelta, aDT⟩ := u0A
    (w := bhh P t) t.2.2
    (hr.mono (Set.Icc_subset_Icc t.2.1 le_rfl)) hepsilon
  refine ⟨delta, hdelta, ?_⟩
  intro s hts jzM
  have hcomp := u0s ag7 aPI ari P C t s hts
  change bhh P s ≤ gwY
    (aSJ P.flow) t.1 (bhh P t) s.1 at hcomp
  exact (div_le_div_of_nonneg_right (sub_le_sub_right hcomp _) (sub_pos.mpr hts).le).trans
    (aDT s.1 ⟨hts.le, s.2.2⟩ hts jzM)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
theorem u27
    {g₀ : k5} {D : ayb.{u} g₀}
    {W : aFb D.flow} {T : ℝ}
    {P : aMw D.flow T W}
    {K : aO9 D} {C : aRf D K}
    (H : aUv D W P K C)
    (S : Set.Icc (0 : ℝ) T) (hS : S.1 ∈ D.flow.lG)
    (hpost : Nonempty (D.flow.slice S.1).carrier)
    (s : Set.Icc (0 : ℝ) T)
    (hs : (D.flow.event S.1 hS).kQ < s.1) (hsS : s.1 < S.1)
    (hJ : Disjoint D.flow.lG (Set.Ioc (D.flow.event S.1 hS).kQ s.1))
    {q : aGf} (pre : b05 q (P.component s))
    (aEL : pre.a8A = D.flow.metric s.1)
    (x v w) :
    ((H.aEw S hS hpost).cAu s.1).inner
      (esI H S hS hpost s hs hJ x)
      (mfderiv (𝓡 3) (𝓡 3) (esI H S hS hpost s hs hJ) x v)
      (mfderiv (𝓡 3) (𝓡 3) (esI H S hS hpost s hs hJ) x w) =
      pre.metric.inner x v w := by
  let I := H.aEw S hS hpost
  let E := D.flow.event S.1 hS
  let t : Set.Ico E.kQ S.1 := ⟨s.1, hs.le, hsS⟩
  let e := esI H S hS hpost s hs hJ
  have hmap : ((E.abr t) ∘ I.parent.inclusion) ∘ e =
      (P.component s).inclusion := by
    funext y
    exact u2Y H S hS hpost s hs hsS hJ y
  have hd (u : Qc (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) (E.abr t) (I.parent.inclusion (e x))
        (mfderiv (𝓡 3) (𝓡 3) I.parent.inclusion (e x)
          (mfderiv (𝓡 3) (𝓡 3) e x u)) =
        mfderiv (𝓡 3) (𝓡 3) (P.component s).inclusion x u := by
    have hh := congrArg (fun f => mfderiv (𝓡 3) (𝓡 3) f x u) hmap
    rw [mfderiv_comp x
      (((E.abr t).contMDiff.comp I.parent.aBh).mdifferentiable
        (by simp) (e x)) (e.contMDiff.mdifferentiable (by simp) x),
      mfderiv_comp (e x) ((E.abr t).contMDiff.mdifferentiable (by simp) _)
        (I.parent.aBh.mdifferentiable (by simp) _)] at hh
    exact hh
  change (I.cAu s.1).inner (e x)
    (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) = _
  rw [← I.jAk t]
  rw [← E.bhk t]
  change (D.flow.metric s.1).inner
    (E.abr t (I.parent.inclusion (e x)))
    (mfderiv (𝓡 3) (𝓡 3) (E.abr t) (I.parent.inclusion (e x))
      (mfderiv (𝓡 3) (𝓡 3) I.parent.inclusion (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)))
    (mfderiv (𝓡 3) (𝓡 3) (E.abr t) (I.parent.inclusion (e x))
      (mfderiv (𝓡 3) (𝓡 3) I.parent.inclusion (e x) (mfderiv (𝓡 3) (𝓡 3) e x w))) = _
  rw [hd v, hd w]
  have hpoint := congrFun hmap x
  change E.abr t (I.parent.inclusion (e x)) = (P.component s).inclusion x at hpoint
  rw [hpoint, ← aEL]
  exact pre.amg x v w
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
noncomputable def icP {q : aGf}
    {U : l5.{u}} {C C' : aAY U}
    (h : C' = C) (slice : b05 q C) : b05 q C' :=
  h.symm ▸ slice
theorem u2O {q : aGf}
    {U : l5.{u}} {C C' : aAY U}
    (h : C' = C) (slice : b05 q C) :
    HEq (icP h slice).alpha slice.alpha := by
  subst C'
  rfl
theorem u2P {q : aGf}
    {U : l5.{u}} {C C' : aAY U}
    (h : C' = C) (slice : b05 q C) :
    (icP h slice).a8A = slice.a8A := by
  subst C'
  rfl
theorem u2Q {q : aGf}
    {U : l5.{u}} {C C' : aAY U}
    (h : C' = C) (slice : b05 q C) :
    bdN q (icP h slice).metric C'.basepoint
        (icP h slice).alpha =
      bdN q slice.metric C.basepoint slice.alpha := by
  subst C'
  rfl
variable {g₀ : k5} {D : ayb.{u} g₀}
  {W : aFb D.flow} {T : ℝ}
  {P : aMw D.flow T W}
  {K : aO9 D} {C : aRf D K}
  (H : aUv D W P K C)
  (S : Set.Icc (0 : ℝ) T) (hS : S.1 ∈ D.flow.lG)
  (hpost : Nonempty (D.flow.slice S.1).carrier)
  {q : aGf} (slice : b05 q (P.component S))
noncomputable def eOF : b05 q (H.aEw S hS hpost).child :=
  icP (eq_of_heq (H.lkg S hS hpost)) slice
theorem oMY :
    HEq (eOF H S hS hpost slice).alpha slice.alpha :=
  u2O _ _
theorem u2R :
    (eOF H S hS hpost slice).a8A = slice.a8A :=
  u2P _ _
theorem u2a :
    bdN q (eOF H S hS hpost slice).metric
        (H.aEw S hS hpost).child.basepoint
        (eOF H S hS hpost slice).alpha =
      bdN q slice.metric (P.component S).basepoint slice.alpha :=
  u2Q _ _
theorem u2S
    (aEL : slice.a8A = D.flow.metric S.1) :
    (eOF H S hS hpost slice).metric =
      (H.aEw S hS hpost).bSW := by
  let post := eOF H S hS hpost slice
  have ha : post.a8A = D.flow.metric S.1 :=
    (u2R H S hS hpost slice).trans aEL
  have hi : post.metric.inner = (H.aEw S hS hpost).bSW.inner := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [← post.amg, ha]
    exact (H.aEw S hS hpost).jAf x v w
  generalize post.metric = g at hi ⊢
  generalize (H.aEw S hS hpost).bSW = g' at hi ⊢
  cases g
  cases g'
  cases hi
  rfl
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
noncomputable def jAl
    (S : aPQ.{u})
    {A : l5.{u}} (C : aAY A)
    (g : RiemannianMetric 3 A.carrier)
    (initial : bWU S C g) : b05 S.quotient C :=
  fNh S C g initial.metric initial.metric.abj
    initial.amg initial.aRI initial.alpha initial.nonzero
noncomputable def jAm
    (S : aPQ.{u})
    {A : l5.{u}} (C : aAY A)
    (g : RiemannianMetric 3 A.carrier)
    (hpi : Subsingleton (HomotopyGroup.Pi 2 C.carrier.carrier C.basepoint))
    (alpha : HomotopyGroup.Pi 2 (yW (M := C.carrier.carrier))
      (aky C.basepoint))
    (hnonzero : (S.core C.compact C.connected C.basepoint hpi).boE
      alpha ≠ 1) : b05 S.quotient C :=
  let gC := g.atF C.inclusion
    (lj7 C)
  fNh S C g gC gC.abj (fun _ _ _ => rfl)
    hpi alpha hnonzero
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology intervalIntegral
universe u
namespace PoincareMT
structure u5e : Prop where
  compact : oN8.{u}
structure oN6 (n : ℕ) : Prop where
  generalized : fM2.{u} n
  compact : u5e.{u}
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T3Space M] [Ja M] [SecondCountableTopology M]
  [Qi M] [Qp M] {I : mO}
theorem oOy
    (j5 : aaM.{u} n)
    (F : bY n M I.domain)
    (P : asF F.metric I)
    (T aUx : ℝ) (hT : T ∈ I.domain) :
    Nonempty (ctB (a4j F P) M I
      P.product.amx (dRa F P) F T aUx) := by
  classical
  let G := a4j F P
  let Q (a b : ℝ) (x y : G.Point) (p : zH G T a b x y) :=
    (oOx j5 F P hT p).choose
  have hQ (a b : ℝ) (x y : G.Point) (p : zH G T a b x y) :
      (Q a b x y p).curve = fun s => (p.curve s).2 :=
    (oOx j5 F P hT p).choose_spec
  refine ⟨{
    ahN := fun _ _ => rfl
    point_map := fun q => q.2
    cIc := ?_
    ido := (lkX F P).continuous.continuousOn
    bqN := fun a b x y p _ => Q a b x y p
    esP := ?_
    dRb := ?_
    fgp := ?_
    gxr := ?_
    idp := fun _ _ q => u59 j5 F P q
    eOW := ?_
  }⟩
  · intro t x
    exact congrArg Prod.snd (P.product.bIM (t, x))
  · intro a b x y p _
    rw [hQ]
    exact congrArg Prod.snd p.aTy
  · intro a b x y p _
    rw [hQ]
    exact congrArg Prod.snd p.aQy
  · intro a b x y p _ s _
    rw [hQ]
  · intro a b x y p _ s hs
    rw [P.product.bIM, hQ]
    apply Prod.ext
    · exact Subtype.ext (p.ay6 s hs).symm
    · rfl
  · intro _ _ _ _ _ _ p s _
    rw [cIe F P]
    exact mem_univ (p.curve s)
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem idk
    (H : bmH G)
    {T tau : ℝ} {x y : G.Point}
    (E : acB G T x)
    (p : zH G T 0 tau x y) (hp : ajV p) :
    Nonempty (alT G T tau x E) := by
  obtain ⟨E0, hE0⟩ := H.fNE.idl T 0 tau x y p hp
  obtain ⟨R, ER, hER⟩ := H.fNE.idm T 0 tau x y p E0 hE0
  have hzero : R.curve 0 = x := by
    have hz : (0 : ℝ) ∈ nU 0 tau := by
      simp only [nU, Real.sqrt_zero, mem_Icc, le_refl,
        Real.sqrt_nonneg, and_self]
    simpa only [zero_pow (by norm_num : 2 ≠ 0), p.aTy] using R.agrees 0 hz
  let A : G.Horizontal x := hzero ▸ R.zP 0
  let Z : G.Horizontal x := (1 / 2 : ℝ) • A
  have u56 : Nonempty (aIj G T tau x y Z) := by
    refine ⟨{
      path := p
      adZ := R
      extension := ER
      euler := hER
      bSZ := ⟨hzero, ?_⟩
    }⟩
    change A = (2 : ℝ) • ((1 / 2 : ℝ) • A)
    simp only [smul_smul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  have hroot : 0 < Real.sqrt tau := Real.sqrt_pos.mpr p.ad4
  have cIb : (Z, Real.sqrt tau) ∈ E.domain := by
    apply (E.dnr Z (Real.sqrt tau) hroot).mpr
    refine ⟨y, ?_⟩
    simpa only [Real.sq_sqrt p.ad4.le] using u56
  exact H.exponential.stable T tau x E.a0H p.ad4 E ⟨Z, cIb⟩
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {E H : Type*} [Qf E] [Qn ℝ E] [Qb H]
  (IM : ModelWithCorners ℝ E H) {N : Type v} [Qb N] [Qe H N]
theorem o0t (b : G.jN.index)
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b) {S : Set N} {c : N → ℝ}
    (hc : Qd IM (𝓘(ℝ, ℝ)) ∞ c S)
    (htime : MapsTo c S (G.jN.interval b).domain)
    {q : N → Qa ℝ (Fin n)} (hq : Qd IM (𝓡 n) ∞ q S)
    (hmap : MapsTo q S (extChartAt (𝓡 n) x₀).target) :
    ∃ β : N → (G.oZ.interval (G.jN.interval b)).Point ×
        G.jN.wA b,
      Qd IM (gI n) ∞ β S ∧
      (∀ z ∈ S, (β z).1.val = c z) ∧ ∀ z ∈ S, (β z).2.val = q z := by
  classical
  let t : N → (G.oZ.interval (G.jN.interval b)).Point := fun z =>
    if hz : c z ∈ (G.jN.interval b).domain then ⟨c z, hz⟩ else t₀
  have lB (z : N) (hz : z ∈ S) : (t z).val = c z := by
    simp only [t, dif_pos (htime hz)]
  have ht : Qd IM (𝓡∂ 1) ∞ t S :=
    eQR IM (G.oZ.interval (G.jN.interval b))
      (hc.congr lB)
  let p := fun z => (extChartAt (𝓡 n) x₀).symm (q z)
  have hp : Qd IM (𝓡 n) ∞ p S :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x₀).comp hq hmap
  refine ⟨fun z => (t z, p z), ht.prodMk hp, lB, ?_⟩
  intro z hz
  have hval : extChartAt (𝓡 n) x₀ (p z) = (p z).val := by rw [extChartAt_coe]; rfl
  rw [← hval]
  exact (extChartAt (𝓡 n) x₀).right_inv (hmap hz)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped MeasureTheory Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point} {E : acB G T x}
theorem fiJ (H : alT G T τ x E)
    {W : Set (G.Horizontal x)} (hW : W ⊆ H.carrier) (hm : Qw W) :
    Qw (H.ahe '' W) := by
  let e := FiberBundle.homeomorphAt (Qa ℝ (Fin n)) G.Horizontal x
  let : PolishSpace (G.Horizontal x) := e.isClosedEmbedding.polishSpace
  exact hm.image_of_continuousOn_injOn (H.dQ8.mono hW)
    ((ijr H).mono hW)
theorem lx3 (H : alT G T τ x E)
    (A : bFL G T τ x E H)
    {W : Set (G.Horizontal x)} (hW : W ⊆ H.carrier) (hm : Qw W) :
    bvK A W =
      ∫ q in H.ahe '' W,
        Real.rpow τ (-(n : ℝ) / 2) *
          Real.exp (-aQx G T 0 τ x q.val)
          ∂m7 (G.slices (T - τ)).abN := by
  apply MeasureTheory.setIntegral_congr_fun (fiJ H hW hm)
  intro q hq
  exact A.gxo q ((Set.image_mono hW) hq)
theorem gAI (H : alT G T τ x E)
    (A : bFL G T τ x E H) :
    bvK A H.carrier =
      eQu G T x τ H :=
  lx3 H A Set.Subset.rfl H.rO.measurableSet
theorem vLe (H : alT G T τ x E)
    (A : bFL G T τ x E H) :
    Set.InjOn H.ahe H.carrier ∧
      ∀ W₁ W₂ : Set (G.Horizontal x),
        W₁ ⊆ H.carrier → W₂ ⊆ H.carrier →
        Qw W₁ → Qw W₂ → Disjoint W₁ W₂ →
          Qw (H.ahe '' W₁) ∧
          Qw (H.ahe '' W₂) ∧
          Qw (H.ahe '' (W₁ ∪ W₂)) ∧
          Disjoint (H.ahe '' W₁) (H.ahe '' W₂) ∧
          bvK A (W₁ ∪ W₂) =
            bvK A W₁ +
              bvK A W₂ := by
  have hinj := ijr H
  refine ⟨hinj, ?_⟩
  intro W₁ W₂ hW₁ hW₂ hm₁ hm₂ hd
  have o2D := fiJ H hW₁ hm₁
  have lx4 := fiJ H hW₂ hm₂
  have hid := hd.image hinj hW₁ hW₂
  refine ⟨o2D, lx4, ?_, hid, ?_⟩
  · rw [Set.image_union]
    exact o2D.union lx4
  · unfold bvK
    rw [Set.image_union]
    exact MeasureTheory.setIntegral_union hid lx4
      (A.fgn.mono_set (Set.image_mono hW₁))
      (A.fgn.mono_set (Set.image_mono hW₂))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point} {E : acB G T x}
theorem jGm (H : alT G T τ x E) :
    Nonempty (cmE G T τ x E H) := by
  classical
  let : T2Space (G.Horizontal x) :=
    FiberBundle.t2Space (Qa ℝ (Fin n)) G.Horizontal x
  obtain ⟨b, hb⟩ := fh7 G x
  let c (Z : G.Horizontal x) (_hZ : Z ∈ H.carrier) :=
    Classical.choose (ijJ
      (G.slices (T - τ)).abN (H.ahe Z))
  have hc (Z : G.Horizontal x) (hZ : Z ∈ H.carrier) (i j : Fin n) :
      (G.slices (T - τ)).abN.inner (H.ahe Z)
        (c Z hZ i) (c Z hZ j) = if i = j then 1 else 0 :=
    Classical.choose_spec (ijJ
      (G.slices (T - τ)).abN (H.ahe Z)) i j
  let C := b.bTr
  let e := dSi H b
  let ρ := M10.asc (G.slices (T - τ)).abN e
  let J : G.Horizontal x → ℝ := fun Z => ρ (C.symm Z)
  have hJ (Z : G.Horizontal x) (hZ : Z ∈ H.carrier) :
      J Z = eQ3 G b c Z hZ := by
    have hpre : b.bTr (C.symm Z) ∈ H.carrier := by
      simpa only [C, ContinuousLinearEquiv.apply_symm_apply] using hZ
    have h := lxr H b c (C.symm Z) hpre
    simpa only [J, ρ, C, e, ContinuousLinearEquiv.apply_symm_apply] using h
  have he : Qd (𝓡 n) (𝓡 n) 1 e e.source :=
    (lxs H b).of_le (by simp)
  have hei : Qd (𝓡 n) (𝓡 n) 1 e.symm e.target :=
    (o1t H b).of_le (by simp)
  have hρ : Qr ρ e.source := by
    intro z hz
    exact (M10.dbU (G.slices (T - τ)).abN
      (he.contMDiffAt (e.open_source.mem_nhds hz))).continuousWithinAt
  refine ⟨{
    btp := eum G b
    bcm := b
    c1w := c
    fNA := hb
    o1u := hc
    idh := rfl
    fNy := H.rO.measurableSet
    o1v := H.dQ8.domRestrict.measurable
    idd := e.open_target.measurableSet
    jacobian := J
    gAB := hJ
    o1w := fun Z hZ => (hJ Z hZ).trans
      (o1x b c hc Z hZ)
    lxt := fun Z => M10.d9h _ _ _
    idf := ?_ }⟩
  intro φ hφ
  let f : G.Horizontal x → ℝ := fun Z => φ (H.ahe Z) * J Z
  have hfcomp : f ∘ C = fun z => ρ z * φ (e z) := by
    funext z
    change φ (H.ahe (C z)) * ρ (C.symm (C z)) =
      ρ z * φ (H.ahe (C z))
    rw [ContinuousLinearEquiv.symm_apply_apply, mul_comm]
  have hsource := b.lxu f H.carrier
  have fQH := b.lxv f H.carrier
  rw [hfcomp] at hsource fQH
  have ijK : MeasureTheory.AEStronglyMeasurable φ
      ((m7 (G.slices (T - τ)).abN).restrict e.target) :=
    hφ.aestronglyMeasurable
  have htarget := M10.jGf
    (G.slices (T - τ)).abN e he hei hρ ijK
  have ijL := M10.jGg
    (G.slices (T - τ)).abN e he hei hρ ijK
  exact ⟨hsource.trans htarget.symm, fQH.trans ijL.symm⟩
theorem vwz (G : wN n X time I) :
    oXt G :=
  fun _ _ _ _ H => jGm H
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace PoincareMT.k6
variable {K : mO} (J : ayA K)
noncomputable def jGw (t₀ : J.Point) (T s : ℝ) : J.Point :=
  by
    classical
    exact if h : T - s ∈ K.domain then ⟨T - s, h⟩ else t₀
theorem o19 (t₀ : J.Point) (T : ℝ) {s : ℝ}
    (hs : T - s ∈ K.domain) : (jGw J t₀ T s).val = T - s := by
  simp only [jGw, dif_pos hs]
theorem vJV (t₀ : J.Point) :
    jGw J t₀ t₀.val 0 = t₀ := by
  apply Subtype.ext
  simpa only [sub_zero] using o19 J t₀ t₀.val
    (show t₀.val - 0 ∈ K.domain by simpa only [sub_zero] using t₀.property)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {C : Type u} [Qb C]
  [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
  [T3Space C] [Ja C] [SecondCountableTopology C]
  [Qi C] [Qp C] {K : mO}
  {e : auf G.e9 (G.oZ.interval K) C}
  {g : aPa e} {F : bY n C K.domain} {T iE : ℝ}
  (D : ctB G C K e g F T iE)
include D
theorem fQL {q : G.Point}
    (hq : q ∈ range e.tol9) (t : (G.oZ.interval K).Point)
    (ht : G.e9.rW q = t.val) :
    e.tol9 (t, D.point_map q) = q := by
  rcases hq with ⟨⟨s, c⟩, rfl⟩
  have hst : s = t := Subtype.ext ((e.asE (s, c)).symm.trans ht)
  rw [D.cIc, hst]
theorem o2b {q r : G.Point}
    (hq : q ∈ range e.tol9) (hr : r ∈ range e.tol9)
    (ht : G.e9.rW q = G.e9.rW r)
    (hpoint : D.point_map q = D.point_map r) : q = r := by
  rcases hr with ⟨⟨t, c⟩, rfl⟩
  have hq' := fQL D hq t (ht.trans (e.asE (t, c)))
  rw [hpoint, D.cIc] at hq'
  exact hq'.symm
theorem vKo {τ₁ τ₂ : ℝ} {x y : G.Point}
    (hx : x ∈ range e.tol9) (hy : y ∈ range e.tol9)
    (htx : G.e9.rW x = T - τ₁)
    (hty : G.e9.rW y = T - τ₂)
    (q : adA F T τ₁ τ₂)
    (hq₁ : q.curve τ₁ = D.point_map x) (hq₂ : q.curve τ₂ = D.point_map y) :
    ∃ p : zH G T τ₁ τ₂ x y, ∀ s (hs : s ∈ Icc τ₁ τ₂),
      e.tol9 (⟨T - s, q.agF s hs⟩, q.curve s) = p.curve s := by
  have hstart : e.tol9
      (⟨T - τ₁, q.agF τ₁ ⟨le_rfl, q.ordered.le⟩⟩, q.curve τ₁) = x := by
    rw [hq₁]
    exact fQL D hx _ htx
  have j6 : e.tol9
      (⟨T - τ₂, q.agF τ₂ ⟨q.ordered.le, le_rfl⟩⟩, q.curve τ₂) = y := by
    rw [hq₂]
    exact fQL D hy _ hty
  cases hstart
  cases j6
  exact D.idp τ₁ τ₂ q
theorem lxP {τ₁ τ₂ : ℝ} {x y : G.Point}
    (hx : x ∈ range e.tol9) (hy : y ∈ range e.tol9)
    (htx : G.e9.rW x = T - τ₁)
    (hty : G.e9.rW y = T - τ₂)
    (q : adA F T τ₁ τ₂)
    (hq₁ : q.curve τ₁ = D.point_map x) (hq₂ : q.curve τ₂ = D.point_map y) :
    ∃ p : zH G T τ₁ τ₂ x y,
      ∃ hc : ∀ s ∈ Icc τ₁ τ₂, p.curve s ∈ range e.tol9,
        EqOn (D.bqN τ₁ τ₂ x y p hc).curve q.curve (Icc τ₁ τ₂) := by
  obtain ⟨p, hp⟩ := vKo D hx hy htx hty q hq₁ hq₂
  have hc : ∀ s ∈ Icc τ₁ τ₂, p.curve s ∈ range e.tol9 :=
    fun s hs => ⟨(⟨T - s, q.agF s hs⟩, q.curve s), hp s hs⟩
  refine ⟨p, hc, ?_⟩
  intro s hs
  rw [← D.fgp τ₁ τ₂ x y p hc s hs, ← hp s hs,
    D.cIc]
theorem vKp {τ₁ τ₂ : ℝ} {x y : G.Point}
    (hmax : τ₂ ≤ iE) (hx : x ∈ range e.tol9) :
    c0P G T τ₁ τ₂ x y =
      {a | ∃ p : zH G T τ₁ τ₂ x y,
        (∀ s ∈ Icc τ₁ τ₂, p.curve s ∈ range e.tol9) ∧
        ag5 G p = a} := by
  ext a
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, D.eOW τ₁ τ₂ x y hmax hx p, hp⟩
  · rintro ⟨p, _, hp⟩
    exact ⟨p, hp⟩
theorem vKi {τ₁ τ₂ : ℝ} {x y : G.Point}
    (hmax : τ₂ ≤ iE) (hx : x ∈ range e.tol9) :
    aMx G T τ₁ τ₂ x y =
      sInf {a | ∃ p : zH G T τ₁ τ₂ x y,
        (∀ s ∈ Icc τ₁ τ₂, p.curve s ∈ range e.tol9) ∧
        ag5 G p = a} := by
  unfold aMx
  rw [vKp D hmax hx]
theorem lxQ {τ : ℝ} {x : G.Point}
    {E : acB G T x} (H : alT G T τ x E)
    (hmax : τ ≤ iE) (hx : x ∈ range e.tol9) :
    (fun q => q.val) '' (H.ahe '' H.carrier) ⊆ range e.tol9 := by
  rintro q ⟨r, ⟨Z, hZ, rfl⟩, rfl⟩
  obtain ⟨p, _, _, _⟩ := H.c0L Z hZ
  have hp := D.eOW 0 τ x (H.av4 Z) hmax hx p τ
    ⟨H.ai5.le, le_rfl⟩
  rw [p.aQy] at hp
  simpa only [H.bPn Z hZ] using hp
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO}
theorem vwv (G : wN n X time I) :
    oXp G := by
  intro T τ₁ τ₂ x y h
  obtain ⟨a, ha⟩ := h.1
  exact ⟨aMx G T τ₁ τ₂ x y, rfl, a, ha, csInf_le h.2 ha⟩
theorem vww (G : wN n X time I) :
    oXq G := by
  intro T τ x E H Z hZ
  obtain ⟨p, aak, hp, _⟩ := H.c0L Z hZ
  exact ⟨p, aak, hp, dol p hp⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vxw {f : G.Point → ℝ}
    {q : G.Point} (hf : ContMDiffAt (gI n) 𝓘(ℝ) 1 f q)
    {N : Set G.Point} (hN : N ∈ 𝓝 q) :
    ∃ U : Set G.Point, IsOpen U ∧ q ∈ U ∧ U ⊆ N ∧
      oXN G f q U := by
  let e := extChartAt (gI n) q
  have hc : ContDiffWithinAt ℝ 1 (fun z => f (e.symm z)) (range (gI n)) (e q) := by
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_def,
      PartialEquiv.refl_coe, id_eq] using (contMDiffAt_iff.mp hf).2
  obtain ⟨K, V, hV, zO⟩ := hc.exists_lipschitzOnWith (gI n).convex_range
  obtain ⟨B, hB, hqB, hBsub⟩ := mem_nhdsWithin.mp hV
  have hpre : e ⁻¹' B ∈ 𝓝 q :=
    (continuousAt_extChartAt q).preimage_mem_nhds (hB.mem_nhds hqB)
  obtain ⟨U, hUsub, hU, hqU⟩ := mem_nhds_iff.mp
    (inter_mem hN (inter_mem (extChartAt_source_mem_nhds (I := gI n) q) hpre))
  refine ⟨U, hU, hqU, fun z hz => (hUsub hz).1,
    hU, hqU, fun z hz => (hUsub hz).2.1, K, K.coe_nonneg, ?_⟩
  intro z hz w hw
  have hzV : e z ∈ V := hBsub ⟨(hUsub hz).2.2, ⟨(chartAt _ q) z, rfl⟩⟩
  have hwV : e w ∈ V := hBsub ⟨(hUsub hw).2.2, ⟨(chartAt _ q) w, rfl⟩⟩
  have h := zO.dist_le_mul (e z) hzV (e w) hwV
  simpa only [e.left_inv (hUsub hz).2.1, e.left_inv (hUsub hw).2.1,
    dist_eq_norm, Real.norm_eq_abs] using h
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
namespace PoincareMT.k6
theorem vx7 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.rpow (a / b) (3 / 2 : ℝ) = (a * Real.sqrt a) / (b * Real.sqrt b) := by
  rw [Real.rpow_eq_pow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add (div_pos ha hb), Real.rpow_one, ← Real.sqrt_eq_rpow,
    Real.sqrt_div ha.le]
  ring
theorem vx8 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (L E S C K d g : ℝ)
    (hK : K = L / 2 - ((Real.sqrt b) ^ 3 * S + Real.sqrt b * E / 4) +
      a * Real.sqrt a * C)
    (hd : d = S / 2 - E / (8 * (Real.sqrt b) ^ 2) - L / (4 * (Real.sqrt b) ^ 3))
    (hg : g = E / (4 * (Real.sqrt b) ^ 2)) :
    d = S - (L / (2 * Real.sqrt b)) / b + K / (2 * b * Real.sqrt b) -
        (Real.rpow (a / b) (3 / 2 : ℝ) * C) / 2 ∧
    g = (L / (2 * Real.sqrt b)) / b - K / (b * Real.sqrt b) - S +
        Real.rpow (a / b) (3 / 2 : ℝ) * C := by
  rw [vx7 ha hb, hK, hd, hg]
  have hsq := Real.sq_sqrt hb.le
  have hpos := Real.sqrt_pos.mpr hb
  generalize hroot : Real.sqrt b = r at *
  rw [← hsq]
  constructor <;> field_simp [hpos.ne'] <;> ring
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
  (S : ald n X time I)
  (D : ∀ t, aFQ S t)
  (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
theorem lxi (p : S.Point) :
    M13.dCB S D Q hQ a (S.rW p)
      (aOx D p) =
        aOx (M13.bMf S D Q hQ a) p := by
  apply Subtype.ext
  exact M13.gAw S D Q hQ a _ _
theorem o1i (p : S.Point) (v : S.Horizontal p) :
    mfderiv (𝓡 n) (𝓡 n)
      (M13.dCB S D Q hQ a (S.rW p))
      (aOx D p)
      (((D (S.rW p)).aoE (aOx D p)).symm v) =
      (((M13.bMf S D Q hQ a
        ((M13.aLp S Q hQ a).rW p))).aoE
        (aOx (M13.bMf S D Q hQ a) p)).symm
          (M13.aB1 S Q hQ a p v) := by
  apply ((M13.bMf S D Q hQ a
    ((M13.aLp S Q hQ a).rW p)).aoE
      (aOx (M13.bMf S D Q hQ a) p)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply Subtype.ext
  have h := M13.ijy S D Q hQ a (S.rW p)
    (aOx D p)
    (((D (S.rW p)).aoE (aOx D p)).symm v)
  rw [lxi] at h
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h
theorem o1j (acC : avd.{u} n)
    (t : ℝ) :
    aI5 (D t).abN
      (M13.bMf S D Q hQ a (afw Q a t)).abN
      (M13.dCB S D Q hQ a t) Q :=
  acC.bkE (D t).Point
    (M13.bMf S D Q hQ a (afw Q a t)).Point
    (D t).abN
    (M13.bMf S D Q hQ a (afw Q a t)).abN
    (M13.dCB S D Q hQ a t) Q hQ
    (M13.gAv S D Q hQ a t)
variable (L : arj S D)
  (L' : arj (M13.aLp S Q hQ a)
    (M13.bMf S D Q hQ a))
theorem o1k
    (acC : avd.{u} n)
    (p : S.Point) (v w : S.Horizontal p) :
    arB L' p (M13.aB1 S Q hQ a p v)
      (M13.aB1 S Q hQ a p w) = arB L p v w := by
  let x := aOx D p
  let j := (D (S.rW p)).aoE x
  have h := (o1j S D Q hQ a acC (S.rW p)).b86
    (L.at1 (S.rW p))
    (L'.at1 (afw Q a (S.rW p))) x (j.symm v) (j.symm w)
  dsimp only [x, j] at h
  erw [lxi, o1i S D Q hQ a p v,
    o1i S D Q hQ a p w] at h
  exact h
theorem vH3
    (acC : avd.{u} n) (p : S.Point) :
    afA L' p = Q⁻¹ * afA L p := by
  have h := (o1j S D Q hQ a acC (S.rW p)).scalar_eq
    (L.at1 (S.rW p))
    (L'.at1 (afw Q a (S.rW p))) (aOx D p)
  rw [lxi] at h
  change afA L' p = afA L p / Q at h
  rw [h, div_eq_mul_inv, mul_comm]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vAI (b : G.jN.index)
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b) (T : ℝ) {C : Set ℝ}
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ (G.jN.interval b).domain)
    {q : ℝ → Qa ℝ (Fin n)} (hq : Qo ℝ ∞ q C)
    (hmap : MapsTo q C (extChartAt (𝓡 n) x₀).target) :
    ∃ β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
        G.jN.wA b,
      Qd (𝓘(ℝ, ℝ)) (gI n) ∞ β C ∧
      (∀ s ∈ C, (β s).1.val = T - s ^ 2) ∧ ∀ s ∈ C, (β s).2.val = q s := by
  classical
  let t : ℝ → (G.oZ.interval (G.jN.interval b)).Point := fun s =>
    if hs : T - s ^ 2 ∈ (G.jN.interval b).domain then ⟨T - s ^ 2, hs⟩ else t₀
  have lB (s : ℝ) (hs : s ∈ C) : (t s).val = T - s ^ 2 := by
    simp only [t, dif_pos (htime s hs)]
  have ht : Qd (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞ t C := by
    apply eQR (𝓘(ℝ, ℝ))
      (G.oZ.interval (G.jN.interval b))
    exact ((contDiff_const.sub (contDiff_id.pow 2)).contMDiff.contMDiffOn).congr lB
  let z := fun s => (extChartAt (𝓡 n) x₀).symm (q s)
  have hz : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ z C :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x₀).comp hq.contMDiffOn hmap
  refine ⟨fun s => (t s, z s), ht.prodMk hz, lB, ?_⟩
  intro s hs
  have hval : extChartAt (𝓡 n) x₀ (z s) = (z s).val := by rw [extChartAt_coe]; rfl
  rw [← hval]
  exact (extChartAt (𝓡 n) x₀).right_inv (hmap hs)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b)
theorem c1u {U : Set G.Point}
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {t : ℝ} (ht : t ∈ Icc τ₁ τ₂) (hsrc : p.curve t ∈ U) :
    (lift (p.curve t)).1.val = T - t :=
  ((G.jN.cylinder b).asE (lift (p.curve t))).symm.trans
    ((congrArg G.e9.rW (hright _ hsrc)).trans (p.ay6 t ht))
theorem iiX {U : Set G.Point}
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {J : Set ℝ} (hJ : J ⊆ Icc τ₁ τ₂) (hsrc : ∀ t ∈ J, p.curve t ∈ U) :
    Qd (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞ (fun t => (lift (p.curve t)).1) J := by
  apply eQR (𝓘(ℝ, ℝ))
    (G.oZ.interval (G.jN.interval b))
  have hc : Qd (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ (fun t : ℝ => T - t) J :=
    (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn
  exact hc.congr (fun t ht => c1u p b lift hright (hJ ht) (hsrc t ht))
theorem vCs {U : Set G.Point}
    (hlift : Qd (gI n) (gI n) ∞ lift U)
    {J : Set ℝ} (hJ : J ⊆ Ioo τ₁ τ₂) (hsrc : ∀ t ∈ J, p.curve t ∈ U) :
    Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 (fun t => (lift (p.curve t)).2) J := by
  have hL := (hlift.of_le (by simp)).comp (p.a2Y.mono hJ) hsrc
  exact fun t ht => (hL t ht).snd
theorem vCt {U : Set G.Point}
    (hlift : Qd (gI n) (gI n) ∞ lift U)
    {J : Set ℝ} (hJ : J ⊆ Ioo τ₁ τ₂) (hsrc : ∀ t ∈ J, p.curve t ∈ U) :
    Qo ℝ 1 (fun t => (lift (p.curve t)).2.val) J := by
  have hv : Ql (𝓡 n) (𝓡 n) ∞
      (Subtype.val : G.jN.wA b → Qa ℝ (Fin n)) := contMDiff_subtype_val
  exact ((hv.of_le (by simp)).comp_contMDiffOn
    (vCs p b lift hlift hJ hsrc)).contDiffOn
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace Poincare.bY.ad8
open PoincareMT
section Array
variable {I : Type*} [Fintype I] [DecidableEq I]
lemma wzM
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ) (α ψ : ℝ)
    (hU : ∀ a b, U a b = -U b a)
    (hQ : (Matrix.fromBlocks
      (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2 +
        ψ * aNX ac.1 ac.2 bd.1 bd.2)
      (fun (ac : I × I) d => P ac.1 ac.2 d)
      (fun c (bd : I × I) => P bd.1 bd.2 c)
      (fun a b => M a b + α * (if a = b then 1 else 0))).PosSemidef)
    (aag : (∑ a, ∑ b, M a b * W a * W b) +
      2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) +
      (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * U a b * U c d) +
      α * (∑ a, (W a) ^ 2) + ψ * (∑ a, ∑ b, (U a b) ^ 2) = 0) :
    (∑ a, ∑ b, M a b * W a * W b) +
      (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) = -α * ∑ a, (W a) ^ 2 := by
  have hM : (∑ a, ∑ b, (M a b + α * (if a = b then 1 else 0)) * W a * W b) =
      (∑ a, ∑ b, M a b * W a * W b) + α * (∑ a, (W a) ^ 2) := by
    simp only [add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.mul_sum, mul_assoc, pow_two]
  have hR : (∑ a, ∑ b, ∑ c, ∑ d,
      (R a b c d + ψ * aNX a b c d) * U a b * U c d) =
      (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * U a b * U c d) +
        ψ * (∑ a, ∑ b, (U a b) ^ 2) := by
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    congr 1
    exact congrArg (fun z : ℝ => ψ * z)
      (by simpa only [mul_assoc] using ipw U hU)
  have d7D :
      (∑ a, ∑ b, (M a b + α * (if a = b then 1 else 0)) * W a * W b) +
      2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) +
      (∑ a, ∑ b, ∑ c, ∑ d,
        (R a b c d + ψ * aNX a b c d) * U a b * U c d) = 0 := by
    rw [hM, hR]
    linarith only [aag]
  have hz := wyG
    (fun a b c d => R a b c d + ψ * aNX a b c d) P
    (fun a b => M a b + α * (if a = b then 1 else 0)) U W hQ d7D
  rw [hM] at hz
  linarith only [hz]
end Array
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ}
noncomputable def fT0
    (F : bY n M J) (T₀ t : ℝ) (x : M)
    (U : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) →
      Fin (Module.finrank ℝ (Qc (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) → ℝ) : ℝ :=
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  let Ric := fun a c => D.e4 x (b a) (b c)
  let k := (2 * (t - T₀))⁻¹
  let V := fun e a c =>
    ((Ric e a + k * (if e = a then 1 else 0)) * W c -
      W a * (Ric e c + k * (if e = c then 1 else 0))) / 2
  (∑ a, ∑ c, F.aIL (fun s y z =>
    aLs (F.connection s) (s - T₀) y (z 0) (z 1)) t x ![b a, b c] * W a * W c) +
    2 * (∑ a, ∑ c, ∑ d,
      F.aIL (fun s y z => akR (F.connection s) y
        (z 0) (z 1) (z 2)) t x ![b a, b c, b d] * U a c * W d) +
    (∑ a, ∑ c, ∑ d, ∑ e,
      F.aIL (fun s => (F.connection s).wX)
        t x ![b a, b c, b d, b e] * U a c * U d e) -
    4 * (∑ e, ∑ a, ∑ c, ∑ d,
      D.j7 (fun y z => akR D y (z 0) (z 1) (z 2))
        x ![b e, b a, b c, b d] * V e a c * W d) -
    4 * (∑ e, ∑ a, ∑ c, ∑ d, ∑ f,
      D.j7 D.wX x ![b e, b a, b c, b d, b f] *
        V e a c * U d f) -
    2 * (∑ e, ∑ a, ∑ c, ∑ d, ∑ f,
      D.jW x (b a) (b c) (b d) (b f) * V e a c * V e d f)
lemma wzN
    (hC : ai0.{u}) (F : bY n M J)
    (T₀ : ℝ) {t : ℝ} (ht : t ∈ interior J) (hτ : t - T₀ ≠ 0) (x : M)
    (U : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    let R := fun a c d e => D.jW x (b a) (b c) (b d) (b e)
    let P := fun a c d => akR D x (b a) (b c) (b d)
    let Q := fun a c => aLs D (t - T₀) x (b a) (b c)
    fT0 F T₀ t x U W + 4 * (2 * (t - T₀))⁻¹ *
      ((∑ a, ∑ c, Q a c * W a * W c) +
        (∑ a, ∑ c, ∑ d, P a c d * U a c * W d)) =
      fkR R P Q U W := by
  have hm := wzO hC F T₀ ht hτ x W
  have hp := wzP hC F ht ((2 * (t - T₀))⁻¹) x U W
  dsimp only [fT0, fkR] at hm hp ⊢
  simp_rw [F.oJH hC ht]
  simp only [aO.aua, mul_assoc, ← Finset.mul_sum] at hm hp ⊢
  linarith only [hm, hp]
lemma wzQ
    (hC : ai0.{u}) (F : bY n M J)
    (T₀ : ℝ) {t : ℝ} (ht : t ∈ interior J) (hτ : t - T₀ ≠ 0) (x : M)
    (U : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (α ψ KR KP KM : ℝ) (hα : 0 ≤ α) (hψ : 0 ≤ ψ) (bbH : ψ ≤ 1)
    (hKR : 0 ≤ KR) (hKP : 0 ≤ KP) (hKM : 0 ≤ KM)
    (hU : ∀ a c, U a c = -U c a) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    let R := fun a c d e => D.jW x (b a) (b c) (b d) (b e)
    let P := fun a c d => akR D x (b a) (b c) (b d)
    let Q := fun a c => aLs D (t - T₀) x (b a) (b c)
    (∀ a c d e, |R a c d e| ≤ KR) →
    (∀ a c d, |P a c d| ≤ KP) → (∀ a c, |Q a c| ≤ KM) →
    (Matrix.fromBlocks
      (fun ac df : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) ×
          Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) =>
        R ac.1 ac.2 df.1 df.2 + ψ * aNX ac.1 ac.2 df.1 df.2)
      (fun ac d => P ac.1 ac.2 d) (fun a cd => P cd.1 cd.2 a)
      (fun a c => Q a c + α * (if a = c then 1 else 0))).PosSemidef →
    (∑ a, ∑ c, Q a c * W a * W c) +
      2 * (∑ a, ∑ c, ∑ d, P a c d * U a c * W d) +
      (∑ a, ∑ c, ∑ d, ∑ e, R a c d e * U a c * U d e) +
      α * (∑ a, (W a) ^ 2) + ψ * (∑ a, ∑ c, (U a c) ^ 2) = 0 →
    -(2 * (n : ℝ) ^ 3 * (KR + 1) * α * (∑ a, (W a) ^ 2) +
      (2 * (n : ℝ) ^ 3 * KM + 6 * (n : ℝ) ^ 4 * KP ^ 2) * ψ * (∑ a, (W a) ^ 2) +
      (6 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 4 * (2 * KR + 1)) * ψ *
        (∑ a, ∑ c, (U a c) ^ 2)) +
      4 * (2 * (t - T₀))⁻¹ * α * (∑ a, (W a) ^ 2) ≤
        fT0 F T₀ t x U W := by
  dsimp only
  intro hR hPb hM hQ aag
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  let R := fun a c d e => D.jW x (b a) (b c) (b d) (b e)
  let P := fun a c d => akR D x (b a) (b c) (b d)
  let Q := fun a c => aLs D (t - T₀) x (b a) (b c)
  have hD := hC.acO n M (F.metric t) D
  have fO (a c d e) : R a c d e = -R c a d e := by
    dsimp only [R]
    rw [(hD.2.2.2.1 x _ _ _ _).2.1, (hD.2.2.2.1 x _ _ _ _).1,
      (hD.2.2.2.1 x _ _ _ _).2.1]
  have hlast (a c d e) : R a c d e = -R a c e d := (hD.2.2.2.1 x _ _ _ _).1
  have hpair (a c d e) : R a c d e = R d e a c := (hD.2.2.2.1 x _ _ _ _).2.1
  have cuj (a c d e) : R a c d e + R c d a e + R d a c e = 0 :=
    (hD.2.2.2.1 x _ _ _ _).2.2.1
  have hP (a c d) : P a c d = -P c a d := fkO D x _ _ _
  have hr := wza R P Q U W
    α ψ KR KP KM hα hψ bbH hKR hKP hKM hR hPb hM
    fO hlast hpair cuj hP hU hQ
  have hz := wzM R P Q U W α ψ hU hQ aag
  have he := wzN hC F T₀ ht hτ x U W
  have hz' := congrArg (fun z : ℝ => 4 * (2 * (t - T₀))⁻¹ * z) hz
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n := by
    unfold TangentSpace
    simp
  simp only [Fintype.card_fin, hdim] at hr
  change fT0 F T₀ t x U W + 4 * (2 * (t - T₀))⁻¹ *
    ((∑ a, ∑ c, Q a c * W a * W c) +
      (∑ a, ∑ c, ∑ d, P a c d * U a c * W d)) =
      fkR R P Q U W at he
  linarith only [hr, he, hz']
lemma wzR
    {g : RiemannianMetric n M} (D : aO g) (hD : D.adt)
    {τ : ℝ} (hτ : 0 < τ) (x : M) (a b : Qc (𝓡 n) x) :
    |aLs D τ x a b| ≤
      (2 * (n : ℝ) ^ 2 * D.aah 2 x +
        3 * (n : ℝ) ^ 3 * (D.aah 0 x) ^ 2 +
        n * D.aah 0 x / (2 * τ)) *
          g.cV x a * g.cV x b := by
  have hm := plS D hD τ x a b
  have hr := D.fkP hD x a b
  have hrd := div_le_div_of_nonneg_right hr (show 0 ≤ 2 * τ by positivity)
  have he := abs_add_le (aLs D τ x a b - D.e4 x a b / (2 * τ))
    (D.e4 x a b / (2 * τ))
  simp only [sub_add_cancel, abs_div, abs_of_pos (show 0 < 2 * τ by positivity)] at he
  calc
    _ ≤ _ := he.trans (add_le_add hm hrd)
    _ = _ := by ring
lemma wyR
    (hC : ai0.{u}) (F : bY n M J)
    (T₀ : ℝ) {t : ℝ} (ht : t ∈ interior J) (hτ : 0 < t - T₀) (x : M)
    (U : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (α ψ : ℝ) (hα : 0 ≤ α) (hψ : 0 ≤ ψ) (bbH : ψ ≤ 1)
    (hU : ∀ a c, U a c = -U c a) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    let R := fun a c d e => D.jW x (b a) (b c) (b d) (b e)
    let P := fun a c d => akR D x (b a) (b c) (b d)
    let Q := fun a c => aLs D (t - T₀) x (b a) (b c)
    let KR := D.aah 0 x
    let KP := 2 * n * D.aah 1 x
    let KM := 2 * (n : ℝ) ^ 2 * D.aah 2 x +
      3 * (n : ℝ) ^ 3 * (D.aah 0 x) ^ 2 +
      n * D.aah 0 x / (2 * (t - T₀))
    (Matrix.fromBlocks
      (fun ac df : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) ×
          Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) =>
        R ac.1 ac.2 df.1 df.2 + ψ * aNX ac.1 ac.2 df.1 df.2)
      (fun ac d => P ac.1 ac.2 d) (fun a cd => P cd.1 cd.2 a)
      (fun a c => Q a c + α * (if a = c then 1 else 0))).PosSemidef →
    (∑ a, ∑ c, Q a c * W a * W c) +
      2 * (∑ a, ∑ c, ∑ d, P a c d * U a c * W d) +
      (∑ a, ∑ c, ∑ d, ∑ e, R a c d e * U a c * U d e) +
      α * (∑ a, (W a) ^ 2) + ψ * (∑ a, ∑ c, (U a c) ^ 2) = 0 →
    -(2 * (n : ℝ) ^ 3 * (KR + 1) * α * (∑ a, (W a) ^ 2) +
      (2 * (n : ℝ) ^ 3 * KM + 6 * (n : ℝ) ^ 4 * KP ^ 2) * ψ * (∑ a, (W a) ^ 2) +
      (6 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 4 * (2 * KR + 1)) * ψ *
        (∑ a, ∑ c, (U a c) ^ 2)) +
      4 * (2 * (t - T₀))⁻¹ * α * (∑ a, (W a) ^ 2) ≤
        fT0 F T₀ t x U W := by
  dsimp only
  intro hQ aag
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  have hD := hC.acO n M (F.metric t) D
  have hn (j : ℕ) : 0 ≤ D.aah j x := Real.sqrt_nonneg _
  have hn₁ := hn 1
  have hn₂ := hn 2
  have hn₀ := hn 0
  have hb (i : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))) :
      (F.metric t).cV x (b i) = 1 := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    change Real.sqrt (inner ℝ (b i) (b i)) = 1
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one]
    norm_num
  apply wzQ hC F T₀ ht (ne_of_gt hτ) x U W
    α ψ (D.aah 0 x) (2 * n * D.aah 1 x)
    (2 * (n : ℝ) ^ 2 * D.aah 2 x +
      3 * (n : ℝ) ^ 3 * (D.aah 0 x) ^ 2 +
      n * D.aah 0 x / (2 * (t - T₀)))
    hα hψ bbH (hn 0) (by positivity) (by positivity) hU
  · intro a c d e
    simpa only [hb, mul_one] using
      D.lJi hD x (b a) (b c) (b d) (b e)
  · intro a c d
    simpa only [hb, mul_one] using plR D hD x (b a) (b c) (b d)
  · intro a c
    simpa only [hb, mul_one] using wzR D hD hτ x (b a) (b c)
  · exact hQ
  · exact aag
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
lemma plZ
    (hC : ai0.{u}) {J : Set ℝ} (F : bY n M J)
    (T₀ : ℝ) {t : ℝ} (ht : t ∈ interior J) (hτ : t - T₀ ≠ 0)
    (x : M) (a c : Qc (𝓡 n) x) :
    Qv ℝ (fun s => aLs (F.connection s) (s - T₀) x a c) t := by
  let X := fun i : Fin 2 => FiberBundle.extend (Qa ℝ (Fin n)) (![a, c] i)
  have hX (i : Fin 2) : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (X i)) x :=
    FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (![a, c] i)
  have h := phM hC F T₀ ht hτ hX
  have hp : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun s : ℝ => (s, x)) t := contMDiffAt_id.prodMk contMDiffAt_const
  have hd := ((h.comp t hp).contDiffAt.differentiableAt (by simp))
  simpa only [Function.comp_def, X, FiberBundle.extend_apply_self, Matrix.cons_val_zero,
    Matrix.cons_val_one] using hd
end Poincare.bY.ad8
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set
universe u v
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem vQ3 {g : RiemannianMetric n M}
    (D : aO g) (x : M) (u v : Qc (𝓡 n) x) :
    ∃ A : Qc (𝓡 n) x →ₗ[ℝ] Qc (𝓡 n) x,
      (∀ w, A w = D.curvature x w u v) ∧
        D.e4 x u v = LinearMap.trace ℝ (Qc (𝓡 n) x) A := by
  classical
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨V, hV, hv⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) v
  obtain ⟨S, hS, hSopen, hxS⟩ := mem_nhds_iff.mp hV
  have hT := dNC D hSopen
    (FiberBundle.extend (Qa ℝ (Fin n)) u)
    (FiberBundle.extend (Qa ℝ (Fin n)) v) (hv.mono hS) hxS
  let A : Qc (𝓡 n) x →ₗ[ℝ] Qc (𝓡 n) x :=
    (TensorialAt.mkHom
      (fun X : (y : M) → Qc (𝓡 n) y => D.abO X
        (FiberBundle.extend (Qa ℝ (Fin n)) u)
        (FiberBundle.extend (Qa ℝ (Fin n)) v) x) x hT).toLinearMap
  have hA (w : Qc (𝓡 n) x) : A w = D.curvature x w u v := rfl
  refine ⟨A, hA, ?_⟩
  let b := g.orthonormalBasis x
  rw [LinearMap.trace_eq_sum_inner A b]
  change (∑ i, g.inner x (D.curvature x u (b i) (b i)) v) =
    ∑ i, g.inner x (b i) (A (b i))
  obtain ⟨U, hU, hu⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) u
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨B, hB, hb⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) (b i)
  obtain ⟨T, bfc, b9L, hxT⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem hU (Filter.inter_mem hB hV))
  have bgF := gA5 D b9L
    (FiberBundle.extend (Qa ℝ (Fin n)) u)
    (FiberBundle.extend (Qa ℝ (Fin n)) (b i))
    (FiberBundle.extend (Qa ℝ (Fin n)) (b i))
    (FiberBundle.extend (Qa ℝ (Fin n)) v)
    (hu.mono fun _ hy => (bfc hy).1)
    (hb.mono fun _ hy => (bfc hy).2.1)
    (hb.mono fun _ hy => (bfc hy).2.1)
    (hv.mono fun _ hy => (bfc hy).2.2) hxT
  simp only [FiberBundle.extend_apply_self] at bgF
  change g.inner x (D.curvature x u (b i) (b i)) v =
    -g.inner x (b i) (D.curvature x u (b i) v) at bgF
  rw [bgF, hA]
  have hswap : D.curvature x u (b i) v = -D.curvature x (b i) u v := by
    delta aO.curvature
    exact bLa D _ _ _ x
  rw [hswap, map_neg, neg_neg]
theorem cPb {g : RiemannianMetric n M}
    (D : aO g) (x : M) (u v : Qc (𝓡 n) x)
    {ι : Type v} [Fintype ι] (b : Module.Basis ι ℝ (Qc (𝓡 n) x)) :
    D.e4 x u v = ∑ i, b.repr (D.curvature x (b i) u v) i := by
  classical
  obtain ⟨A, hA, m5⟩ := vQ3 D x u v
  rw [m5, LinearMap.trace_eq_matrix_trace ℝ b A]
  change (∑ i, LinearMap.toMatrix b b A i i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply, hA]
end PoincareMT.bY.Local
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology
open Poincare.aPh
open PoincareMT.aei
universe u
namespace PoincareMT.aei
private theorem yVk
    {E : Type*} [Qf E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (e : Module.Basis ι ℝ E) {k : ℕ}
    {T : ℝ → aei E k} {D : aei E k} {t : ℝ}
    (h : ∀ v : Fin k → ι,
      Qk (fun s => T s (fun i => e (v i))) (D (fun i => e (v i))) t) :
    Qk T D t := by
  let C : aei E k →ₗ[ℝ] ((Fin k → ι) → ℝ) :=
    { toFun := fun S v => S (fun i => e (v i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hC : Function.Injective C := by
    intro S R heq
    apply toMultilinear.injective
    apply Module.Basis.ext_multilinear (fun _ => e)
    intro v
    exact congrFun heq v
  obtain ⟨L, hL⟩ := C.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hC)
  have hLC (S : aei E k) : L (C S) = S :=
    congrArg (fun f : aei E k →ₗ[ℝ] aei E k => f S) hL
  have hd : Qk (fun s => C (T s)) (C D) t := hasDerivAt_pi.mpr h
  have hd' := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  change Qk (fun s => L (C (T s))) (L (C D)) t at hd'
  simpa only [hLC] using hd'
end PoincareMT.aei
namespace PoincareMT.bY.Frame
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {a b : ℝ}
local instance (x : M) : FiniteDimensional ℝ (Qc (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
def gL3 (F : bY 3 M (Ico a b))
    (hC : kD.{u}) (t : ℝ) (x : M) :
    aei (Qc (𝓡 3) x) 2 :=
  aei.toMultilinear.symm
    ((aei.toMultilinear ((F.connection t).dOl
      ((F.connection t).eWC
        (hC.acO 3 M (F.metric t) (F.connection t))) x)).compLinearMap
      (fun _ => (anK F t x).toLinearMap))
@[simp] theorem qaZ
    (F : bY 3 M (Ico a b)) (hC : kD.{u})
    (t : ℝ) (x : M) (v : Fin 2 → Qc (𝓡 3) x) :
    gL3 F hC t x v =
      (F.connection t).agS (F.connection t).bed x
        (fun i => anK F t x (v i)) :=
  (F.connection t).hN9 _ x _
private theorem mcj
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {g : RiemannianMetric 3 M} (x : M)
    (e : E ≃ₗ[ℝ] TangentSpace (𝓡 3) x)
    (he : ∀ v w, g.inner x (e v) (e w) = inner ℝ v w)
    (T : aei (TangentSpace (𝓡 3) x) 2) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    byZ (aei.toMultilinear.symm
      ((aei.toMultilinear T).compLinearMap (fun _ => e.toLinearMap))) =
      aei.toMultilinear.symm
        ((aei.toMultilinear (byZ T)).compLinearMap
          (fun _ => e.toLinearMap)) := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact iB9 (e.isometryOfInner he).symm T
private theorem yVl (c : ℝ)
    {E : Type*} [Qf E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : aei E 2) :
    byZ (c • T) = c ^ 2 • byZ T := by
  obtain ⟨A, rfl⟩ := (a7F (E := E)).surjective T
  have hsmul : c • bOI A.toLinearMap = bOI (c • A.toLinearMap) := by
    apply aei.ext
    intro v
    simp [bOI, LinearMap.smul_apply, inner_smul_right]
  rw [fHj, hsmul,
    iDW, iDW,
    yUH]
  apply aei.ext
  intro v
  simp [bOI, LinearMap.smul_apply, inner_smul_right]
theorem yVm [T2Space M]
    (F : bY 3 M (Ico a b)) (hC : kD.{u})
    {t : ℝ} (ht : t ∈ Ioo a b) (x : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    HasDerivAt (fun s => cCT F hC s x)
      (gL3 F hC t x +
        byZ (cCT F hC t x)) t := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  have hn : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    simp
  let e := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) x)).reindex (finCongr hn)
  apply aei.yVk e.toBasis
  intro v
  have he (i j : Fin 3) : (F.metric a).inner x (e i) (e j) =
      if i = j then 1 else 0 := e.inner_eq_ite i j
  have hd := yVd hC F ht x e.toBasis he
    (v 0) (v 1)
  have hr := mcj x (dDA F t x).toLinearEquiv
    (fky F (ht.1.trans ht.2) ⟨ht.1.le, ht.2⟩ x)
    ((F.connection t).a4s
      (hC.acO 3 M (F.metric t) (F.connection t)) x)
  have aWX : (fun i => e (v i)) = ![e (v 0), e (v 1)] := by
    ext i
    fin_cases i <;> rfl
  rw [j1C F ⟨ht.1.le, ht.2⟩
    ((F.connection t).eWC
      (hC.acO 3 M (F.metric t) (F.connection t)))] at hd
  change byZ (cCT F hC t x) = _ at hr
  simp only [OrthonormalBasis.coe_toBasis, aWX, aei.add_apply, hr,
    qaZ]
  convert hd using 1
  · funext s
    exact mhv F hC s x _
  · congr 1
theorem yVj [T2Space M]
    (F : bY 3 M (Ico a b)) (hC : kD.{u})
    (ha : 0 ≤ a) {t : ℝ} (ht : t ∈ Ioo a b) (x : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    HasDerivAt (fun s => (1 + s) • cCT F hC s x)
      ((1 + t) • gL3 F hC t x +
        dVM t ((1 + t) • cCT F hC t x)) t := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  have hne : 1 + t ≠ 0 := ne_of_gt (by linarith [ht.1])
  have hd := ((hasDerivAt_id t).const_add 1).smul
    (yVm F hC ht x)
  convert hd using 1 <;> try rfl
  simp only [dVM, yVl, smul_add, smul_smul, one_smul, id_eq]
  rw [inv_mul_cancel₀ hne, one_smul,
    show (1 + t)⁻¹ * (1 + t) ^ 2 = 1 + t by field_simp]
  abel
end PoincareMT.bY.Frame
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PoincareMT.acL
theorem yYh {E : Type*} [Qf E] [Qn ℝ E]
    (f : ℝ → E → E) {z w : ℝ → E} {a b : ℝ} (hab : a < b)
    (hf : Qu ℝ 1 (Function.uncurry f) (a, z a))
    (hz : ∀ t ∈ Icc a b, Qs z (f t (z t)) (Icc a b) t)
    (hw : ∀ t ∈ Icc a b, Qs w (f t (w t)) (Icc a b) t)
    (heq : z a = w a) :
    ∃ d : ℝ, a < d ∧ d < b ∧ EqOn z w (Icc a d) := by
  obtain ⟨K, S, hS, zO⟩ := hf.exists_lipschitzOnWith
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hzc : Qr z (Icc a b) := HasDerivWithinAt.continuousOn hz
  have hwc : Qr w (Icc a b) := HasDerivWithinAt.continuousOn hw
  have hzS : ∀ᶠ t in 𝓝[Icc a b] a, (t, z t) ∈ S :=
    (continuousWithinAt_id.prodMk (hzc a ha)) hS
  have hwS : ∀ᶠ t in 𝓝[Icc a b] a, (t, w t) ∈ S := by
    apply (continuousWithinAt_id.prodMk (hwc a ha))
    simpa only [heq, id_eq] using hS
  obtain ⟨U, hU, haU, hUS⟩ := mem_nhdsWithin.mp (hzS.and hwS)
  obtain ⟨l, r, ⟨hla, har⟩, hUr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds haU)
  obtain ⟨d, had, hdm⟩ := exists_between (lt_min hab har)
  have hdb := hdm.trans_le (min_le_left b r)
  have hsub : Icc a d ⊆ Icc a b := Icc_subset_Icc_right hdb.le
  have hmem (t : ℝ) (ht : t ∈ Icc a d) : (t, z t) ∈ S ∧ (t, w t) ∈ S :=
    hUS ⟨hUr ⟨hla.trans_le ht.1, ht.2.trans_lt (hdm.trans_le (min_le_right b r))⟩, hsub ht⟩
  refine ⟨d, had, hdb, ?_⟩
  apply ODE_solution_unique_of_mem_Icc_right (K := K) (v := f)
    (s := fun t ↦ {y | (t, y) ∈ S}) ?_ (hzc.mono hsub) ?_
    (fun t ht ↦ (hmem t (Ico_subset_Icc_self ht)).1) (hwc.mono hsub) ?_
    (fun t ht ↦ (hmem t (Ico_subset_Icc_self ht)).2) heq
  · intro t _ht
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy y' hy'
    simpa only [Function.uncurry_apply_pair, Prod.dist_eq, dist_self,
      max_eq_right dist_nonneg] using zO.dist_le_mul (x := (t, y)) (y := (t, y')) hy hy'
  · intro t ht
    exact (hz t (hsub (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2.trans hdb⟩)
  · intro t ht
    exact (hw t (hsub (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2.trans hdb⟩)
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
local instance afpD : Qf (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afpE : Qn ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afpF :
    Qf (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afpG :
    Qn ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem iD2 {C U : Set ℝ} (hU : IsOpen U)
    (hCU : C ⊆ U) (hC : UniqueDiffOn ℝ C) (α : ℝ → M)
    (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U) {s : ℝ} (hs : s ∈ C) :
    acy (n := n) α C s = acy (n := n) α U s := by
  unfold acy
  rw [mfderivWithin_eq_mfderiv (hC s hs).uniqueMDiffWithinAt
    (((hα s (hCU hs)).contMDiffAt (hU.mem_nhds (hCU hs))).mdifferentiableAt (by simp)),
    mfderivWithin_of_mem_nhds (hU.mem_nhds (hCU hs))]
def iD3 {C U : Set ℝ} (hU : IsOpen U)
    (hCU : C ⊆ U) (hC : UniqueDiffOn ℝ C) (x : M) (α : ℝ → M)
    (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (hsrc : MapsTo α U (chartAt (Qa ℝ (Fin n)) x).source) :
    agB C α (acy (n := n) α C) where
  extension := (cKy hU x α hα hsrc).extension
  domain := (cKy hU x α hα hsrc).domain
  acq := (cKy hU x α hα hsrc).acq
  arY s hs := (cKy hU x α hα hsrc).arY s (hCU hs)
  smooth := (cKy hU x α hα hsrc).smooth
  agrees s hs := ((cKy hU x α hα hsrc).agrees s (hCU hs)).trans
    (iD2 hU hCU hC α hα hs).symm
theorem yWl {J C U : Set ℝ} (F : bY n M J)
    (time : ℝ → ℝ) (hU : IsOpen U) (hCU : C ⊆ U) (hC : UniqueDiffOn ℝ C)
    (x : M) (α : ℝ → M) (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (hsrc : MapsTo α U (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) :
    ajM F time α (acy (n := n) α C) C
      (iD3 hU hCU hC x α hα hsrc) s =
      oX x (deriv (deriv ((extChartAt (𝓡 n) x) ∘ α)) s) (α s) +
        (F.connection (time s)).connection
          (oX x (deriv ((extChartAt (𝓡 n) x) ∘ α) s)) (α s)
          (oX x (deriv ((extChartAt (𝓡 n) x) ∘ α) s) (α s)) := by
  have h := qbj F time hU x α hα hsrc (hCU hs)
  unfold ajM iD3
  rw [iD2 hU hCU hC α hα hs]
  exact h
set_option maxHeartbeats 1000000 in
theorem yWm {J C U : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ)
    (hU : IsOpen U) (hCU : C ⊆ U) (hC : UniqueDiffOn ℝ C)
    (x : M) (α : ℝ → M) (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (hsrc : MapsTo α U (chartAt (Qa ℝ (Fin n)) x).source)
    (htime : ∀ r ∈ C, T - r ^ 2 ∈ J) {s : ℝ} (hs : s ∈ C)
    (boN : Qs (fun r ↦ aPc
        (ac9 F T x (r, extChartAt (𝓡 n) x (α r)))
        (deriv ((extChartAt (𝓡 n) x) ∘ α) r))
      (aQC
        (auF C (extChartAt (𝓡 n) x).target (ac9 F T x)
          (s, extChartAt (𝓡 n) x (α s)))
        (auF C (extChartAt (𝓡 n) x).target (ay9 F T x)
          (s, extChartAt (𝓡 n) x (α s)))
        (deriv ((extChartAt (𝓡 n) x) ∘ α) s)) C s) :
    aTN F T α C
      (iD3 hU hCU hC x α hα hsrc) s := by
  let u := (extChartAt (𝓡 n) x) ∘ α
  let q := deriv u
  let E := iD3 hU hCU hC x α hα hsrc
  have hu : Qo ℝ ∞ u U := dGe x α hα hsrc
  have hq : ContDiffOn ℝ ∞ q U := hu.deriv_of_isOpen hU (by simp)
  have hud := ((hu s (hCU hs)).contDiffAt (hU.mem_nhds (hCU hs))).differentiableAt (by simp)
  have hqd := ((hq s (hCU hs)).contDiffAt (hU.mem_nhds (hCU hs))).differentiableAt (by simp)
  have htarget : MapsTo u C (extChartAt (𝓡 n) x).target := by
    intro r hr
    apply (extChartAt (𝓡 n) x).map_source
    simpa only [extChartAt_source] using hsrc (hCU hr)
  intro W
  let z := (trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x).continuousLinearMapAt
    ℝ (α s) W
  have hW : oX x z (α s) = W :=
    Bundle.Trivialization.symmL_continuousLinearMapAt
      (trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x) (hsrc (hCU hs)) W
  have hpair : Qs (fun r ↦ ac9 F T x (r, u r) (q r) z)
      (auF C (extChartAt (𝓡 n) x).target (ac9 F T x)
          (s, u s) z (q s) (q s) / 2 +
        auF C (extChartAt (𝓡 n) x).target (ay9 F T x)
          (s, u s) z) C s := by
    simpa only [u, q, Function.comp_def, innerSL_apply_apply,
      dbM, dbN]
      using ((innerSL ℝ z).hasFDerivAt.comp_hasDerivWithinAt s boN)
  have d7 := yWg F T htime (hsrc (hCU hs)) hs
    (hC s hs) hud.hasDerivAt hqd.hasDerivAt (rfl : u s = extChartAt (𝓡 n) x (α s)) htarget z
  have hscalar := (d7.derivWithin (hC s hs)).symm.trans (hpair.derivWithin (hC s hs))
  have abx : acy (n := n) α C s = oX x (q s) (α s) :=
    (E.agrees s hs).symm.trans
      (iDZ hU x α hα hsrc s (hsrc (hCU hs)))
  have aQh := jFG F jo T htime (hsrc (hCU hs)) hs z
  rw [← hW]
  unfold aUN
  rw [yWl F (fun r ↦ T - r ^ 2) hU hCU hC x α hα hsrc hs,
    abx, map_add, add_apply, ← a5H F T (hsrc (hCU hs)) s,
    lwB F T htime (hsrc (hCU hs)) hs]
  unfold cJL
  rw [← aQh]
  dsimp only [u, q, Function.comp_apply] at hscalar ⊢
  linarith
set_option maxHeartbeats 800000 in
theorem yWn {J C U : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (hU : IsOpen U) (hCU : C ⊆ U) (hC : UniqueDiffOn ℝ C)
    (u v aGI : ℝ → Qa ℝ (Fin n))
    (hv : Qo ℝ ∞ v U) (hvu : EqOn v u C)
    (htarget : MapsTo u C (extChartAt (𝓡 n) x).target)
    (zW : ∀ s ∈ C, Qs (fun r ↦ (u r, aGI r))
      (aSd F T x C s (u s, aGI s)) C s) :
    ∀ s ∈ C, Qs
      (fun r ↦ aPc (ac9 F T x (r, v r)) (deriv v r))
      (aQC
        (auF C (extChartAt (𝓡 n) x).target (ac9 F T x) (s, v s))
        (auF C (extChartAt (𝓡 n) x).target (ay9 F T x) (s, v s))
        (deriv v s)) C s := by
  have hderiv (s : ℝ) (hs : s ∈ C) :
      deriv v s = Ring.inverse (aGl F T x (s, u s)) (aGI s) := by
    have hud : Qs u
        (Ring.inverse (aGl F T x (s, u s)) (aGI s)) C s := (zW s hs).fst
    have hvd : Qs v (deriv v s) C s :=
      (((hv s (hCU hs)).contDiffAt (hU.mem_nhds (hCU hs))).differentiableAt
      (by simp)).hasDerivAt.hasDerivWithinAt
    exact (hvd.derivWithin (hC s hs)).symm.trans
      ((hud.congr_of_mem hvu hs).derivWithin (hC s hs))
  have boN : EqOn
      (fun r ↦ aPc (ac9 F T x (r, v r)) (deriv v r)) aGI C := by
    intro s hs
    change aGl F T x (s, v s) (deriv v s) = aGI s
    rw [hvu hs, hderiv s hs]
    exact congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) ↦ A (aGI s))
      (Ring.mul_inverse_cancel _ (dbL F T x (htarget hs)))
  intro s hs
  have hPd : Qs aGI
      (aQC
        (auF C (extChartAt (𝓡 n) x).target (ac9 F T x) (s, u s))
        (auF C (extChartAt (𝓡 n) x).target (ay9 F T x) (s, u s))
        (Ring.inverse (aGl F T x (s, u s)) (aGI s))) C s := (zW s hs).snd
  rw [← hderiv s hs, ← hvu hs] at hPd
  exact hPd.congr_of_mem boN hs
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
noncomputable def j1N {I U : Set ℝ}
    (hI : IsOpen I) (hU : IsOpen U) (hsub : U ⊆ I) (α : ℝ → M)
    (E : agB I α (acy (n := n) α I)) :
    agB U α (acy (n := n) α U) where
  extension := E.extension
  domain := E.domain
  acq := E.acq
  arY s hs := E.arY s (hsub hs)
  smooth := E.smooth
  agrees s hs := by
    rw [E.agrees s (hsub hs)]
    unfold acy
    rw [mfderivWithin_of_mem_nhds (hI.mem_nhds (hsub hs)),
      mfderivWithin_of_mem_nhds (hU.mem_nhds hs)]
theorem qbx {J I U : Set ℝ}
    (F : bY n M J) (T : ℝ) (hI : IsOpen I) (hU : IsOpen U)
    (hsub : U ⊆ I) (α : ℝ → M)
    (E : agB I α (acy (n := n) α I))
    {s : ℝ} (hs : s ∈ U) (W : Qc (𝓡 n) (α s)) :
    aUN F T α U (j1N hI hU hsub α E) s W =
      aUN F T α I E s W := by
  unfold aUN ajM
    j1N acy
  rw [mfderivWithin_of_mem_nhds (hI.mem_nhds (hsub hs)),
    mfderivWithin_of_mem_nhds (hU.mem_nhds hs)]
variable [Ja M] [T3Space M]
theorem yWo {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ a b : ℝ} (jo : kD.{u})
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (hτ₂ : τ₂ ≤ iE) (p : adA F T τ₁ τ₂)
    (hab : a < b) (hAa : Real.sqrt τ₁ ≤ a) (hbB : b ≤ Real.sqrt τ₂)
    (x : M) (hsrc : MapsTo (aB2 p.curve) (Icc a b)
      (chartAt (Qa ℝ (Fin n)) x).source) :
    Qr ((extChartAt (𝓡 n) x) ∘ aB2 p.curve) (Icc a b) ∧
    (∀ s ∈ Ioo a b, Qk
      ((extChartAt (𝓡 n) x) ∘ aB2 p.curve)
      (deriv ((extChartAt (𝓡 n) x) ∘ aB2 p.curve) s) s) ∧
    MemLp (deriv ((extChartAt (𝓡 n) x) ∘ aB2 p.curve))
      2 (volume.restrict (Icc a b)) := by
  let α := aB2 p.curve
  have hsub : Icc a b ⊆ Icc (Real.sqrt τ₁) (Real.sqrt τ₂) := Icc_subset_Icc hAa hbB
  have cgJ : Ioo a b ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂) := Ioo_subset_Ioo hAa hbB
  have hα : Qr α (Icc a b) := (cug p).mono hsub
  have qby : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 α (Ioo a b) :=
    (j1H p).mono cgJ
  have aG9 : MapsTo α (Icc a b) (extChartAt (𝓡 n) x).source := by
    simpa only [extChartAt_source] using hsrc
  refine ⟨(continuousOn_extChartAt (I := 𝓡 n) x).comp hα aG9, ?_, ?_⟩
  · intro s hs
    have hm := ((qby s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt
      one_ne_zero
    have hd := (mdifferentiableAt_extChartAt (hsrc (Ioo_subset_Icc_self hs))).comp s hm
    exact hd.differentiableAt.hasDerivAt
  · obtain ⟨K, hK, hbound⟩ := acn.2
    have aqO := (mhI jo ko hK hbound p hτ₂).1
    have zQ := (f1j p (F.metric T) aqO).1
    have hlocal : IntervalIntegrable (apu (F.metric T) α) volume a b := by
      apply zQ.mono_set
      simpa only [uIcc_of_le hab.le, uIcc_of_le (Real.sqrt_le_sqrt p.ordered.le)] using hsub
    obtain ⟨c, hc, atg⟩ := iD4 (F.metric T) x
      (isCompact_Icc.image_of_continuousOn hα)
      (by rintro y ⟨s, hs, rfl⟩; exact hsrc hs)
    obtain ⟨hLp, _⟩ := atg hab.le α qby
      (fun s hs ↦ mem_image_of_mem α hs) hlocal le_rfl
    exact hLp
set_option maxHeartbeats 1000000 in
theorem yWp {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ a b : ℝ} (jo : kD.{u})
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (hτ₂ : τ₂ ≤ iE) (p : adA F T τ₁ τ₂)
    (hp : ccp F T τ₁ τ₂ p)
    (hab : a < b) (hAa : Real.sqrt τ₁ ≤ a) (hbB : b ≤ Real.sqrt τ₂)
    (x : M) (hsrc : MapsTo (aB2 p.curve) (Icc a b)
      (chartAt (Qa ℝ (Fin n)) x).source) :
    ∃ aGI : ℝ → Qa ℝ (Fin n),
      Qo ℝ ∞ (fun s ↦
        (extChartAt (𝓡 n) x (aB2 p.curve s), aGI s)) (Icc a b) ∧
      EqOn aGI (fun s ↦ aGl F T x
        (s, extChartAt (𝓡 n) x (aB2 p.curve s))
        (deriv ((extChartAt (𝓡 n) x) ∘ aB2 p.curve) s)) (Ioo a b) ∧
      ∀ s ∈ Icc a b, Qs (fun r ↦
        (extChartAt (𝓡 n) x (aB2 p.curve r), aGI r))
        (aSd F T x (Icc a b) s
          (extChartAt (𝓡 n) x (aB2 p.curve s), aGI s)) (Icc a b) s := by
  let α := aB2 p.curve
  let e := extChartAt (𝓡 n) x
  let u := e ∘ α
  have hsub : Icc a b ⊆ Icc (Real.sqrt τ₁) (Real.sqrt τ₂) := Icc_subset_Icc hAa hbB
  have cgJ : Ioo a b ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂) := Ioo_subset_Ioo hAa hbB
  obtain ⟨hu, hud, hd⟩ := yWo jo ko acn hτ₂ p
    hab hAa hbB x hsrc
  have aG9 : MapsTo α (Icc a b) e.source := by
    simpa only [e, extChartAt_source] using hsrc
  have htarget : MapsTo u (Icc a b) e.target := fun s hs ↦ e.map_source (aG9 hs)
  have htime (s : ℝ) (hs : s ∈ Icc a b) : T - s ^ 2 ∈ J := by
    apply p.agF
    have ahv := hsub hs
    have bz1 := (Real.sqrt_nonneg τ₁).trans ahv.1
    constructor
    · simpa only [Real.sq_sqrt p.nonnegative] using
        (sq_le_sq₀ (Real.sqrt_nonneg τ₁) bz1).mpr ahv.1
    · simpa only [Real.sq_sqrt (p.nonnegative.trans p.ordered.le)] using
        (sq_le_sq₀ bz1 (Real.sqrt_nonneg τ₂)).mpr ahv.2
  obtain ⟨E, hE⟩ := yWq jo p hp
  let E' := j1N isOpen_Ioo isOpen_Ioo cgJ α E
  have hE' (s : ℝ) (hs : s ∈ Ioo a b) : aTN F T α (Ioo a b) E' s := by
    intro W
    rw [qbx F T isOpen_Ioo
      isOpen_Ioo cgJ α E hs W]
    exact hE s (cgJ hs) W
  apply qbp F jo T x hab u (deriv u) hu hud hd htarget htime
  intro s hs
  have boN := qbz F jo T isOpen_Ioo x α
    ((j1H p).mono cgJ) (hsrc.mono_left Ioo_subset_Icc_self) E' hs
    (eyZ ko p.nonnegative p.ordered hτ₂ (cgJ hs))
    (hE' s hs)
  rw [c1s (isOpen_extChartAt_target (I := 𝓡 n) x)
      _ (Icc_mem_nhds hs.1 hs.2) (htarget (Ioo_subset_Icc_self hs)),
    c1s (isOpen_extChartAt_target (I := 𝓡 n) x)
      _ (Icc_mem_nhds hs.1 hs.2) (htarget (Ioo_subset_Icc_self hs))]
  exact boN
set_option maxHeartbeats 1000000 in
theorem qbq {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ s₀ : ℝ} (jo : kD.{u})
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (hτ₂ : τ₂ ≤ iE) (p : adA F T τ₁ τ₂)
    (hp : ccp F T τ₁ τ₂ p)
    (hs₀ : s₀ ∈ abF τ₁ τ₂) :
    ∃ (a b : ℝ) (x : M) (aGI : ℝ → Qa ℝ (Fin n)),
      a < b ∧ Real.sqrt τ₁ ≤ a ∧ b ≤ Real.sqrt τ₂ ∧ s₀ ∈ Icc a b ∧
      Icc a b ∈ 𝓝[abF τ₁ τ₂] s₀ ∧
      MapsTo (aB2 p.curve) (Icc a b)
        (chartAt (Qa ℝ (Fin n)) x).source ∧
      Qo ℝ ∞ (fun s ↦
        (extChartAt (𝓡 n) x (aB2 p.curve s), aGI s)) (Icc a b) ∧
      EqOn aGI (fun s ↦ aGl F T x
        (s, extChartAt (𝓡 n) x (aB2 p.curve s))
        (deriv ((extChartAt (𝓡 n) x) ∘ aB2 p.curve) s)) (Ioo a b) ∧
      ∀ s ∈ Icc a b, Qs (fun r ↦
        (extChartAt (𝓡 n) x (aB2 p.curve r), aGI r))
        (aSd F T x (Icc a b) s
          (extChartAt (𝓡 n) x (aB2 p.curve s), aGI s)) (Icc a b) s := by
  let A := Real.sqrt τ₁
  let B := Real.sqrt τ₂
  let α := aB2 p.curve
  let x := α s₀
  have hAB : A < B := Real.sqrt_lt_sqrt p.nonnegative p.ordered
  obtain ⟨γ, hγ, hγα⟩ := qbr p
  have iJ : γ ⁻¹' (chartAt (Qa ℝ (Fin n)) x).source ∈ 𝓝 s₀ := by
    apply hγ.continuousAt.preimage_mem_nhds
    apply (chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds
    rw [hγα hs₀]
    exact mem_chart_source _ _
  obtain ⟨l, r, ⟨hls, hsr⟩, lC⟩ := mem_nhds_iff_exists_Ioo_subset.mp iJ
  let l' := (l + s₀) / 2
  let r' := (s₀ + r) / 2
  let a := max A l'
  let b := min B r'
  have hll : l < l' := by dsimp only [l']; linarith
  have cRU : l' < s₀ := by dsimp only [l']; linarith
  have hsr' : s₀ < r' := by dsimp only [r']; linarith
  have hrr : r' < r := by dsimp only [r']; linarith
  have hAa : A ≤ a := le_max_left _ _
  have hbB : b ≤ B := min_le_left _ _
  have hab : a < b := by
    apply max_lt
    · exact lt_min hAB (lt_of_le_of_lt hs₀.1 hsr')
    · exact lt_min (lt_of_lt_of_le cRU hs₀.2) (cRU.trans hsr')
  have hsab : s₀ ∈ Icc a b :=
    ⟨max_le hs₀.1 cRU.le, le_min hs₀.2 hsr'.le⟩
  have hnhds : Icc a b ∈ 𝓝[abF τ₁ τ₂] s₀ := by
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨Ioo l' r', Ioo_mem_nhds cRU hsr', ?_⟩
    intro s hs
    exact ⟨max_le hs.2.1 hs.1.1.le, le_min hs.2.2 hs.1.2.le⟩
  have hsrc : MapsTo α (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source := by
    intro s hs
    have h := lC ⟨hll.trans_le ((le_max_right _ _).trans hs.1),
      (hs.2.trans (min_le_right _ _)).trans_lt hrr⟩
    change γ s ∈ (chartAt (Qa ℝ (Fin n)) x).source at h
    rwa [hγα ⟨hAa.trans hs.1, hs.2.trans hbB⟩] at h
  obtain ⟨aGI, hsm, hag, hd⟩ := yWp jo ko acn hτ₂ p hp
    hab hAa hbB x hsrc
  exact ⟨a, b, x, aGI, hab, hAa, hbB, hsab, hnhds, hsrc, hsm, hag, hd⟩
theorem jGs {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (jo : kD.{u})
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (hτ₂ : τ₂ ≤ iE) (p : adA F T τ₁ τ₂)
    (hp : ccp F T τ₁ τ₂ p) :
    Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (aB2 p.curve)
      (abF τ₁ τ₂) := by
  intro s hs
  obtain ⟨a, b, x, aGI, _, _, _, hsab, hnhds, hsrc, hsm, _, _⟩ :=
    qbq jo ko acn hτ₂ p hp hs
  let e := extChartAt (𝓡 n) x
  let α := aB2 p.curve
  have aG9 : MapsTo α (Icc a b) e.source := by
    simpa only [e, extChartAt_source] using hsrc
  have htarget : MapsTo (e ∘ α) (Icc a b) e.target :=
    fun r hr ↦ e.map_source (aG9 hr)
  have hcomp := (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).comp
    hsm.fst.contMDiffOn htarget
  have hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α (Icc a b) :=
    hcomp.congr (fun r hr ↦ (e.left_inv (aG9 hr)).symm)
  exact (hα s hsab).mono_of_mem_nhdsWithin hnhds
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
def dGh {C : Set ℝ} {α β : ℝ → M}
    {Y : ∀ s, Qc (𝓡 n) (α s)} {Z : ∀ s, Qc (𝓡 n) (β s)}
    (aak : EqOn α β C) (aaL : ∀ s ∈ C, Y s = Z s)
    (E : agB C α Y) :
    agB C β Z where
  extension := E.extension
  domain := E.domain
  acq := E.acq
  arY s hs := by
    rw [← aak hs]
    exact E.arY s hs
  smooth := E.smooth
  agrees s hs := by
    rw [← aak hs, E.agrees s hs]
    exact aaL s hs
theorem gMl {J C : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) {α β : ℝ → M}
    {Y : ∀ s, Qc (𝓡 n) (α s)} {Z : ∀ s, Qc (𝓡 n) (β s)}
    (aak : EqOn α β C) (aaL : ∀ s ∈ C, Y s = Z s)
    (E : agB C α Y) {s : ℝ} (hs : s ∈ C) :
    ajM F time α Y C E s =
      ajM F time β Z C (dGh aak aaL E) s := by
  simp only [ajM, dGh]
  rw [aak hs, drx aak hs]
theorem f1u {J C : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) {α β : ℝ → M}
    {Y : ∀ s, Qc (𝓡 n) (α s)} {Z : ∀ s, Qc (𝓡 n) (β s)}
    (aak : EqOn α β C) (aaL : ∀ s ∈ C, Y s = Z s)
    (E₁ : agB C α Y)
    (E₂ : agB C β Z) {s : ℝ} (hs : s ∈ C)
    (hC : UniqueDiffWithinAt ℝ C s)
    (hβ : Jc (𝓘(ℝ, ℝ)) (𝓡 n) β s) :
    ajM F time α Y C E₁ s =
      ajM F time β Z C E₂ s := by
  rw [gMl F time aak aaL E₁ hs]
  exact dp5 F time
    (dGh aak aaL E₁) E₂ hs hC hβ
theorem iEq {J C : Set ℝ}
    (F : bY n M J) (T : ℝ) {α β : ℝ → M}
    (aak : EqOn α β C)
    (E₁ : agB C α (acy (n := n) α C))
    (E₂ : agB C β (acy (n := n) β C))
    {s : ℝ} (hs : s ∈ C) (hC : UniqueDiffWithinAt ℝ C s)
    (hβ : Jc (𝓘(ℝ, ℝ)) (𝓡 n) β s)
    (W : Qc (𝓡 n) (α s)) :
    aUN F T α C E₁ s W = aUN F T β C E₂ s W := by
  have hpb := f1u F (fun r ↦ T - r ^ 2) aak
    (fun r hr ↦ drx aak hr) E₁ E₂ hs hC hβ
  unfold aUN cJL
  rw [hpb, aak hs, drx aak hs]
def eec {C U : Set ℝ} (hU : IsOpen U) (hCU : C ⊆ U)
    (x : M) (α : ℝ → M) (c : ℝ → Qa ℝ (Fin n))
    (hc : Qo ℝ ∞ c U)
    (hsrc : MapsTo α C (chartAt (Qa ℝ (Fin n)) x).source)
    (Y : ∀ s, Qc (𝓡 n) (α s))
    (hY : ∀ s ∈ C, oX x (c s) (α s) = Y s) :
    agB C α Y := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x
  apply gL9 e c hU hCU hsrc hc.contMDiffOn
  intro s hs
  rw [← e.symmL_apply (R := ℝ) (hsrc hs)]
  exact hY s hs
theorem iEx {C U : Set ℝ} (hU : IsOpen U) (hCU : C ⊆ U)
    (x : M) (α : ℝ → M) (c : ℝ → Qa ℝ (Fin n))
    (hc : Qo ℝ ∞ c U)
    (hsrc : MapsTo α C (chartAt (Qa ℝ (Fin n)) x).source)
    (Y : ∀ s, Qc (𝓡 n) (α s))
    (hY : ∀ s ∈ C, oX x (c s) (α s) = Y s)
    (s : ℝ) {y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    (eec hU hCU x α c hc hsrc Y hY).extension s y =
      oX x (c s) y :=
  (Bundle.Trivialization.symmL_apply (R := ℝ)
    (trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x) hy _).symm
theorem miG {C U : Set ℝ} (hU : IsOpen U) (hCU : C ⊆ U)
    (x : M) (α : ℝ → M) (c : ℝ → Qa ℝ (Fin n))
    (hc : Qo ℝ ∞ c U)
    (hsrc : MapsTo α C (chartAt (Qa ℝ (Fin n)) x).source)
    (Y : ∀ s, Qc (𝓡 n) (α s))
    (hY : ∀ s ∈ C, oX x (c s) (α s) = Y s)
    {s : ℝ} (hs : s ∈ U) {y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    deriv (fun r ↦ (eec hU hCU x α c hc hsrc Y hY).extension r y) s =
      oX x (deriv c s) y := by
  let : Qf (Qc (𝓡 n) y) :=
    inferInstanceAs (Qf (Qa ℝ (Fin n)))
  let : Qn ℝ (Qc (𝓡 n) y) :=
    inferInstanceAs (Qn ℝ (Qa ℝ (Fin n)))
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x
  have hd := ((hc s hs).contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)
  have heq : (fun r ↦ (eec hU hCU x α c hc hsrc Y hY).extension r y) =
      fun r ↦ e.symmL ℝ y (c r) :=
    funext (fun r ↦ iEx hU hCU x α c hc hsrc Y hY r hy)
  rw [heq]
  exact ((e.symmL ℝ y).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt).deriv
set_option maxHeartbeats 1000000 in
theorem iEg {J C U : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) (hU : IsOpen U) (hCU : C ⊆ U)
    (x : M) (α : ℝ → M) (c : ℝ → Qa ℝ (Fin n))
    (hc : Qo ℝ ∞ c U)
    (hsrc : MapsTo α C (chartAt (Qa ℝ (Fin n)) x).source)
    (Y : ∀ s, Qc (𝓡 n) (α s))
    (hY : ∀ s ∈ C, oX x (c s) (α s) = Y s)
    (E : agB C α Y) {s : ℝ} (hs : s ∈ C)
    (hC : UniqueDiffWithinAt ℝ C s)
    (hα : Jc (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    ajM F time α Y C E s =
      oX x (deriv c s) (α s) +
        (F.connection (time s)).connection (oX x (c s)) (α s)
          (oX x (deriv ((extChartAt (𝓡 n) x) ∘ α) s) (α s)) := by
  let E₀ := eec hU hCU x α c hc hsrc Y hY
  rw [dp5 F time E E₀ hs hC hα]
  have heq : E₀.extension s =ᶠ[𝓝 (α s)] oX x (c s) := by
    filter_upwards [(chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds (hsrc hs)]
      with y hy
    exact iEx hU hCU x α c hc hsrc Y hY s hy
  have hE := (deA E₀ (E₀.arY s hs)).mdifferentiableAt
    (by simp)
  have hframe := ((aXO x (c s) (α s) (hsrc hs)).contMDiffAt
    ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds (hsrc hs))).mdifferentiableAt
      (by simp)
  have hcov := (F.connection (time s)).connection.isCovariantDerivativeOn.congr_of_eventuallyEq
    hE hframe univ_mem heq
  have abx : acy (n := n) α C s =
      oX x (deriv ((extChartAt (𝓡 n) x) ∘ α) s) (α s) := by
    unfold acy oX
    rw [mfderivWithin_eq_mfderiv hC.uniqueMDiffWithinAt hα,
      dGf (hsrc hs) hα]
    exact (Bundle.Trivialization.symmL_continuousLinearMapAt
      (trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x) (hsrc hs) _).symm
  unfold ajM
  rw [miG hU hCU x α c hc hsrc Y hY (hCU hs) (hsrc hs), hcov, abx]
end PoincareMT.acL
end
end
section
set_option autoImplicit true
namespace PoincareMT.acL
export PoincareMT.aaE.Variation.Geometry
  (aue apJ b48 b5a iDR bcu a71 miv mhc qbY miw)
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
local instance yWE : Qf (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance yWF : Qn ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance yWG :
    Qf (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance yWH :
    Qn ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem deD {α : ℝ → M} {x : M} {s : ℝ}
    (hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hα : Jc (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    oX x (deriv ((extChartAt (𝓡 n) x) ∘ α) s) (α s) =
      jV (n := n) α s := by
  unfold oX
  rw [dGf hx hα]
  exact Bundle.Trivialization.symmL_continuousLinearMapAt
    (trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x) hx _
set_option maxHeartbeats 1000000 in
theorem mh7 {J I : Set ℝ}
    (F : bY n M J) (T : ℝ) (hI : IsOpen I) {α : ℝ → M}
    (E : agB I α (acy (n := n) α I))
    {x : M} {s : ℝ} (hs : s ∈ I)
    (hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hα : Jc (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    (ht : T - s ^ 2 ∈ interior J)
    {w : ℝ → Qa ℝ (Fin n)} {k : Qa ℝ (Fin n)}
    (hw : Qk w k s) :
    Qk (fun r ↦ (F.metric (T - r ^ 2)).inner (α r)
        (E.extension r (α r)) (oX x (w r) (α r)))
      ((F.metric (T - s ^ 2)).inner (α s)
          (ajM F (fun r ↦ T - r ^ 2) α
            (acy (n := n) α I) I E s) (oX x (w s) (α s)) +
        4 * s * (F.connection (T - s ^ 2)).e4 (α s)
          (acy (n := n) α I s) (oX x (w s) (α s)) +
        aAB (ac9 F T x) (s, extChartAt (𝓡 n) x (α s))
          (w s) (deriv ((extChartAt (𝓡 n) x) ∘ α) s)
            (deriv ((extChartAt (𝓡 n) x) ∘ α) s) / 2 +
        ac9 F T x (s, extChartAt (𝓡 n) x (α s))
          (deriv ((extChartAt (𝓡 n) x) ∘ α) s) k) s := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x
  let c := fun r ↦ e.continuousLinearMapAt ℝ (α r) (E.extension r (α r))
  let G := fun r ↦ ac9 F T x (r, extChartAt (𝓡 n) x (α r))
  let P := fun r ↦ G r (c r)
  have hud : Qv ℝ ((extChartAt (𝓡 n) x) ∘ α) s :=
    ((((contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) hx).mdifferentiableAt
      (by simp)).comp s hα)).differentiableAt
  have hdom : (s, extChartAt (𝓡 n) x (α s)) ∈ aVU F T x := by
    refine ⟨ht, (extChartAt (𝓡 n) x).map_source ?_⟩
    simpa only [extChartAt_source] using hx
  have cth := (((bhO F T x) _ hdom).contDiffAt
    ((aTO F T x).mem_nhds hdom)).differentiableAt (by simp)
  have hG : Qv ℝ G s :=
    cth.comp (f := fun r : ℝ ↦ (r, extChartAt (𝓡 n) x (α r))) s
      (differentiableAt_id.prodMk hud)
  have hc : Qv ℝ c s := by
    have jU := (iD5 E hx
      (E.arY s hs)).mdifferentiableAt (by simp)
    exact (jU.comp (f := fun r : ℝ ↦ (r, α r)) s
      (mdifferentiableAt_id.prodMk hα)).differentiableAt
  have hP : Qv ℝ P s := hG.clm_apply hc
  have iJ : ∀ᶠ r in 𝓝 s, α r ∈ (chartAt (Qa ℝ (Fin n)) x).source :=
    hα.continuousAt.preimage_mem_nhds
      ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hx)
  have hpair (r : ℝ) (hr : α r ∈ (chartAt (Qa ℝ (Fin n)) x).source)
      (z : Qa ℝ (Fin n)) : P r z =
      (F.metric (T - r ^ 2)).inner (α r) (E.extension r (α r)) (oX x z (α r)) := by
    dsimp only [P, G]
    rw [a5H F T hr]
    exact congrArg (fun v : Qc (𝓡 n) (α r) ↦
      (F.metric (T - r ^ 2)).inner (α r) v (oX x z (α r)))
        (e.symmL_continuousLinearMapAt hr _)
  have nT := iD6 F T hI E hs hx hα ht (w s)
  have mh8 := nT.congr_of_eventuallyEq
    (show (fun r ↦ P r (w s)) =ᶠ[𝓝 s] _ from iJ.mono (fun r hr ↦ hpair r hr (w s)))
  have h := mh6 hP hw mh8
  have hcs : c s = deriv ((extChartAt (𝓡 n) x) ∘ α) s := by
    dsimp only [c]
    rw [E.agrees s hs]
    simp only [acy, mfderivWithin_of_mem_nhds (hI.mem_nhds hs)]
    exact (dGf hx hα).symm
  have hPk : P s k = ac9 F T x (s, extChartAt (𝓡 n) x (α s))
      (deriv ((extChartAt (𝓡 n) x) ∘ α) s) k := by
    dsimp only [P, G]
    rw [hcs]
  rw [hPk] at h
  exact h.congr_of_eventuallyEq
    (iJ.mono (fun r hr ↦ (hpair r hr (w r)).symm))
end PoincareMT.acL
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T3Space M] [Ja M] [Qi M] [Qp M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
omit [Qi M] [Qp M] in
theorem mj2
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {A : Set (M × ℝ)} (hA : IsOpen A) {τ : ℝ} (hτ : 0 < τ) (aaJ : τ < iE) :
    Integrable (cT8 G A τ) := by
  apply (f1T hL akk G hmax hT ko
    acn hτ aaJ).mono'
      (y32 G hA hτ aaJ).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (mj1 G A hτ x)]
  exact y33 G A hτ x
theorem y37
    (hL : an6 F T iE) (akk : aKl F T iE)
    (ko : Icc (T - iE) T ⊆ J) (G : alj F T iE p)
    {A : Set (M × ℝ)} (hA : IsOpen A) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    (∫⁻ q in {q | (q, τ) ∈ A}, ENNReal.ofReal (cbp F T p τ q)
      ∂m7 (F.metric (T - τ))) =
      ∫⁻ x, ENNReal.ofReal (cT8 G A τ x) := by
  classical
  let B : Set M := {q | (q, τ) ∈ A}
  have hB : Qw B :=
    (hA.preimage (continuous_id.prodMk continuous_const)).measurableSet
  have hf : Measurable (B.indicator (fun q ↦ ENNReal.ofReal (cbp F T p τ q))) :=
    ((ENNReal.continuous_ofReal.comp
      (mj3 hL akk hτ hmax)).measurable).indicator hB
  rw [← lintegral_indicator hB,
    qek hL akk ko G hτ hmax hf.aemeasurable,
    ← lintegral_indicator (aym G τ).open_source.measurableSet]
  apply lintegral_congr
  intro x
  by_cases hs : x ∈ (aym G τ).source
  · have hreg : (apY (F.metric T) p x, τ) ∈
        G.toapa.ahS := by
      simpa only [dGi, mem_ofPred_eq] using hs
    by_cases hax : (aym G τ x, τ) ∈ A
    · have ht : x ∈ eel G A τ := ⟨hs, hax⟩
      have hb : aym G τ x ∈ B := hax
      simp only [cT8, indicator_of_mem hs, indicator_of_mem ht,
        indicator_of_mem hb]
      rw [qel hL G x hreg,
        ENNReal.ofReal_mul gMA]
      exact mul_comm _ _
    · have ht : x ∉ eel G A τ := fun h ↦ hax h.2
      have hb : aym G τ x ∉ B := hax
      simp only [cT8, indicator_of_mem hs, indicator_of_notMem ht,
        indicator_of_notMem hb, mul_zero, ENNReal.ofReal_zero]
  · have ht : x ∉ eel G A τ := fun h ↦ hs h.1
    simp only [cT8, indicator_of_notMem hs, indicator_of_notMem ht,
      ENNReal.ofReal_zero]
theorem qem
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {A : Set (M × ℝ)} (hA : IsOpen A) {τ : ℝ} (hτ : 0 < τ) (aaJ : τ < iE) :
    gzz F T p τ {q | (q, τ) ∈ A} =
      ∫ x, cT8 G A τ x := by
  have htarget := (j2t hL akk G hmax hT ko
    acn hτ aaJ).restrict (s := {q | (q, τ) ∈ A})
  have hsource := mj2 hL akk G hmax hT ko
    acn hA hτ aaJ
  calc
    _ = ENNReal.toReal (∫⁻ q in {q | (q, τ) ∈ A},
        ENNReal.ofReal (cbp F T p τ q)
          ∂m7 (F.metric (T - τ))) :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ ↦ gMA))
        htarget.aestronglyMeasurable
    _ = ENNReal.toReal (∫⁻ x, ENNReal.ofReal (cT8 G A τ x)) :=
      congrArg ENNReal.toReal
        (y37 hL akk ko G hA
          hτ aaJ)
    _ = _ := (integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (mj1 G A hτ)) hsource.aestronglyMeasurable).symm
theorem yZ1
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {A : Set (M × ℝ)} (hA : j2s F T iE p A) :
    AntitoneOn (fun τ ↦ gzz F T p τ {q | (q, τ) ∈ A}) (Ioo 0 iE) := by
  intro a ha b hb hab
  dsimp only
  rw [qem hL akk G hmax hT ko
      acn hA.1 hb.1 hb.2,
    qem hL akk G hmax hT ko
      acn hA.1 ha.1 ha.2]
  exact integral_mono
    (mj2 hL akk G hmax hT ko
      acn hA.1 hb.1 hb.2)
    (mj2 hL akk G hmax hT ko
      acn hA.1 ha.1 ha.2)
    (fun x ↦ y35 ko hL akk G hA x ha hb hab)
end PoincareMT.abG
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T3Space M] [Ja M] [Qi M] [Qp M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem qcZ
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {τ : ℝ} (hτ : 0 < τ) (aaJ : τ < iE) :
    bjB F T p τ ≤ bFY n := by
  rw [iFd hL akk G hmax hT ko
    acn hτ aaJ, ← ijw n]
  exact integral_mono
    (f1T hL akk G hmax hT ko acn hτ aaJ)
    (gAu n)
    (j2I hL akk G hmax hT ko acn τ)
theorem qc0
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T)) :
    AntitoneOn (bjB F T p) (Ioo 0 iE) := by
  intro a ha b hb hab
  rw [iFd hL akk G hmax hT ko
      acn hb.1 hb.2,
    iFd hL akk G hmax hT ko
      acn ha.1 ha.2]
  exact integral_mono
    (f1T hL akk G hmax hT ko acn hb.1 hb.2)
    (f1T hL akk G hmax hT ko acn ha.1 ha.2)
    (fun x ↦ y3X ko hL akk G x ha hb hab)
theorem yZ0
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T)) :
    Tendsto (bjB F T p) (𝓝[>] (0 : ℝ)) (𝓝 (bFY n)) := by
  have cQ : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 iE := Ioo_mem_nhdsGT hmax
  have hmeas : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (bUr G τ) volume := by
    filter_upwards [cQ] with τ hτ
    exact (qeh G hτ.1 hτ.2).aestronglyMeasurable
  have hbound : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᵐ x : Qa ℝ (Fin n),
      ‖bUr G τ x‖ ≤ (2 : ℝ) ^ n * Real.exp (-‖x‖ ^ 2) := by
    filter_upwards [cQ] with τ hτ
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (gMz G hτ.1 x)]
    exact j2I hL akk G hmax hT ko
      acn τ x
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (fun x : Qa ℝ (Fin n) ↦ (2 : ℝ) ^ n * Real.exp (-‖x‖ ^ 2))
    hmeas hbound (gAu n)
    (ae_of_all _ (y3Y G hmax hT ko acn))
  rw [ijw] at hlim
  apply hlim.congr'
  filter_upwards [cQ] with τ hτ
  exact (iFd hL akk G hmax hT ko
    acn hτ.1 hτ.2).symm
end PoincareMT.abG
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T3Space M] [Ja M] [Qi M] [Qp M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem yZZ
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {τ : ℝ} (hτ : 0 < τ) (aaJ : τ < iE) :
    0 < bjB F T p τ := by
  have hi := j2t hL akk G hmax hT ko
    acn hτ aaJ
  have hs : Function.support (cbp F T p τ) = univ := by
    ext q
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (qej hτ).ne'
  apply (integral_pos_iff_support_of_nonneg (fun _ ↦ gMA) hi).mpr
  rw [hs]
  exact y36 _ p
end PoincareMT.abG
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.aKp
private theorem xm3 {R G H K : ℝ}
    (hR : 0 < R) (hH : 0 ≤ H) (hK : K ≤ Real.sqrt H * G) :
    -2 * H / R + 4 * K / R ^ 2 - 2 * G ^ 2 / R ^ 3 ≤ 0 := by
  have aek := sq_nonneg (Real.sqrt H * R - G)
  simp only [sub_sq, mul_pow, Real.sq_sqrt hH] at aek
  have hKR := mul_le_mul_of_nonneg_right hK hR.le
  have lP : -2 * H * R ^ 2 + 4 * K * R - 2 * G ^ 2 ≤ 0 := by
    nlinarith only [aek, hKR]
  apply nonpos_of_mul_nonpos_left (b := R ^ 3) ?_ (pow_pos hR 3)
  have hid : (-2 * H / R + 4 * K / R ^ 2 - 2 * G ^ 2 / R ^ 3) * R ^ 3 =
      -2 * H * R ^ 2 + 4 * K * R - 2 * G ^ 2 := by
    field_simp [hR.ne']
  rw [hid]
  exact lP
private theorem xm4 {R G S H K V Lr Lg Lq W dq : ℝ}
    (hR : 0 < R) (hH : 0 ≤ H) (hK : K ≤ Real.sqrt H * G)
    (awQ : 2 * K = G / R * G + R * W)
    (oD : Lg = G / R * Lr + R * Lq + 2 * W)
    (htime : dq * R + G / R * (Lr + 2 * S) = Lg - 2 * H + 4 * V) :
    dq ≤ Lq + 4 / R * V - 2 * S * G / R ^ 2 := by
  have awd := xm3 hR hH hK
  have hid : dq - (Lq + 4 / R * V - 2 * S * G / R ^ 2) =
      -2 * H / R + 4 * K / R ^ 2 - 2 * G ^ 2 / R ^ 3 := by
    field_simp [hR.ne'] at htime oD awQ ⊢
    linear_combination R * htime + R * oD - 2 * awQ
  linarith only [hid, awd]
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem xm5
    (hC : kD.{u}) {J : Set ℝ} (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J)
    (hR : ∀ y, 0 < (F.connection t).aF y) (x : M) :
    deriv (fun s => (F.metric s).inner x
        ((F.connection s).gradient (F.connection s).aF x)
        ((F.connection s).gradient (F.connection s).aF x) /
          (F.connection s).aF x) t ≤
      (F.connection t).laplacian (fun y => (F.metric t).inner y
        ((F.connection t).gradient (F.connection t).aF y)
        ((F.connection t).gradient (F.connection t).aF y) /
          (F.connection t).aF y) x +
        4 / (F.connection t).aF x * (F.metric t).inner x
          ((F.connection t).gradient (F.connection t).aF x)
          ((F.connection t).gradient (F.connection t).z6 x) -
        2 * (F.connection t).z6 x * (F.metric t).inner x
          ((F.connection t).gradient (F.connection t).aF x)
          ((F.connection t).gradient (F.connection t).aF x) /
            (F.connection t).aF x ^ 2 := by
  let D := F.connection t
  let R := D.aF
  let S := D.z6
  let G := fun y => (F.metric t).inner y (D.gradient R y) (D.gradient R y)
  let q := fun y => G y / R y
  let H := ∑ i, ∑ j, (D.k8 R x
    ((F.metric t).orthonormalBasis x i) ((F.metric t).orthonormalBasis x j)) ^ 2
  let K := D.k8 R x (D.gradient R x) (D.gradient R x)
  let V := (F.metric t).inner x (D.gradient R x) (D.gradient S x)
  let W := (F.metric t).inner x (D.gradient q x) (D.gradient R x)
  let dq := deriv (fun s => (F.metric s).inner x
    ((F.connection s).gradient (F.connection s).aF x)
    ((F.connection s).gradient (F.connection s).aF x) /
      (F.connection s).aF x) t
  have hD := hC.acO n M (F.metric t) D
  have hRs := hD.atH
  have hGs := lVS D hRs
  have hqs : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ q :=
    hGs.div₀ hRs (fun y => (hR y).ne')
  have hprod : (fun y => q y * R y) = G := by
    funext y
    exact div_mul_cancel₀ _ (hR y).ne'
  have awQ : 2 * K = G x / R x * G x + R x * W := by
    have hg := D.biq ((hqs x).mdifferentiableAt (by simp))
      ((hRs x).mdifferentiableAt (by simp))
    change D.gradient (fun y => q y * R y) x =
      q x • D.gradient R x + R x • D.gradient q x at hg
    rw [hprod] at hg
    have hinner := congrArg (fun v => (F.metric t).inner x v (D.gradient R x)) hg
    rw [xm6 D hRs x] at hinner
    simpa only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] using hinner
  have oD : D.laplacian G x = G x / R x * D.laplacian R x +
      R x * D.laplacian q x + 2 * W := by
    have h := D.eH4 hqs hRs x
    change D.laplacian (fun y => q y * R y) x = _ at h
    rw [hprod] at h
    exact h
  have hdR := (hC.ay4 n M J F t (interior_subset ht) x).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  have hdG := lVT hC F ht x
  have hdq := hdG.div hdR (hR x).ne'
  have hRx : 0 < R x := hR x
  have htime : dq * R x + G x / R x * (D.laplacian R x + 2 * S x) =
      D.laplacian G x - 2 * H + 4 * V := by
    have h := hdq.deriv
    change dq = ((D.laplacian G x - 2 * H + 4 * V) * R x -
      G x * (D.laplacian R x + 2 * S x)) / R x ^ 2 at h
    rw [h]
    field_simp [hRx.ne']
    ring
  have hH : 0 ≤ H :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK : K ≤ Real.sqrt H * G x :=
    (le_abs_self K).trans (D.nSw (hRs x) (D.gradient R x))
  exact xm4 (hR x) hH hK awQ oD htime
end PoincareMT.aKp
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
theorem xoX
    {M A : Type*} [Qb M] [Qb A]
    [Qe (Qa ℝ (Fin 3)) M]
    [Qe (Qa ℝ (Fin 2)) A]
    [Qg (𝓡 3) ∞ M] [Qg (𝓡 2) ∞ A]
    (V : (x : M) → Qc (𝓡 3) x) (dQ : ℝ → M → M)
    (hzero : ∀ x, dQ 0 x = x)
    (aaV : Ql (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun tx : ℝ × M => dQ tx.1 tx.2))
    (aak : ∀ x, IsMIntegralCurve (fun t => dQ t x) V)
    (hadd : ∀ s t x, dQ (s + t) x = dQ s (dQ t x))
    (F : A → M) (hF : Ql (𝓡 2) (𝓡 3) ∞ F)
    (a95 : ∀ z,
      Function.Injective (mfderiv (𝓡 2) (𝓡 3) F z) ∧
      V (F z) ∉ range (mfderiv (𝓡 2) (𝓡 3) F z)) :
    IsOpen {x | ∃ t : ℝ, ∃ k ∈ range F, dQ t k = x} := by
  let : Qe (ℝ × Qa ℝ (Fin 2)) (ℝ × A) :=
    prodChartedSpace ℝ ℝ (Qa ℝ (Fin 2)) A
  let S : Set M := {x | ∃ t : ℝ, ∃ k ∈ range F, dQ t k = x}
  let Q : ℝ × A → M := fun tz => dQ tz.1 (F tz.2)
  have hQ : Ql (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ Q :=
    aaV.comp (contMDiff_fst.prodMk (hF.comp contMDiff_snd))
  have agO (z : A) : S ∈ 𝓝 (F z) := by
    have hbij := xpx V dQ hzero aaV aak F hF z
      (a95 z).1 (a95 z).2
    have hmap : map Q (𝓝 (0, z)) = 𝓝 (Q (0, z)) := by
      apply Poincare.Geometry.Manifold.fCp
        (E := ℝ × Qa ℝ (Fin 2)) (F := Qa ℝ (Fin 3))
      · rw [modelWithCornersSelf_prod]
        exact hQ (0, z)
      · rw [modelWithCornersSelf_prod]
        exact hbij
    have hmem : S ∈ map Q (𝓝 (0, z)) := by
      change Q ⁻¹' S ∈ 𝓝 (0, z)
      apply Filter.mem_of_superset Filter.univ_mem
      rintro ⟨t, y⟩ _
      exact ⟨t, F y, mem_range_self y, rfl⟩
    rw [hmap] at hmem
    simpa only [Q, hzero] using hmem
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨t, k, ⟨z, rfl⟩, rfl⟩
  have hinv : dQ (-t) (dQ t (F z)) = F z := by
    rw [← hadd, neg_add_cancel, hzero]
  have hc : ContinuousAt (dQ (-t)) (dQ t (F z)) :=
    (aaV.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
  have hpre : dQ (-t) ⁻¹' S ∈ 𝓝 (dQ t (F z)) :=
    hc.preimage_mem_nhds (by rw [hinv]; exact agO z)
  apply Filter.mem_of_superset hpre
  rintro y ⟨s, k, hk, heq⟩
  refine ⟨t + s, k, hk, ?_⟩
  rw [hadd, heq, ← hadd, add_neg_cancel, hzero]
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Poincare.Gluing
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
theorem xrQ
    {ι : Type*} {n : ℕ}
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    {a : ℝ} (ha : a < 0) (aeN : ∀ k, bY n (M k) (Icc a 0))
    (i : ι) (e : ∀ k, Piece U i → M k)
    (he : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k))
    (g : ℝ → a7w U hU i)
    (hg : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      RiemannianMetric.ahF g (Icc a 0))
    (B : ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hcoeff : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      ∀ t ∈ Icc a 0, ∀ (x : Piece U i) v w, (g t).inner x v w = B (t, x) v w)
    (nQ : ∀ m K, IsCompact K → K ⊆ Ioo a 0 ×ˢ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        ((aeN k).metric p.1).c7
          (adN.aeT U hU (e k)) p.2))
      (iteratedFDeriv ℝ m B) atTop K) :
    letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∃ F : bY n (Piece U i) (Icc a 0), F.metric = g := by
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  have hnontrivial : (Ioo a 0).Nontrivial := by
    obtain ⟨x, hax, hx⟩ := exists_between ha
    obtain ⟨y, hxy, hy⟩ := exists_between hx
    exact ⟨x, ⟨hax, hx⟩, y, ⟨hax.trans hxy, hy⟩, hxy.ne⟩
  let dEV : ∀ k, bY n (M k) (Ioo a 0) := fun k => {
    metric := (aeN k).metric
    connection := (aeN k).connection
    interval := ordConnected_Ioo
    nontrivial := hnontrivial
    smooth := (aeN k).smooth.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
    equation := fun t ht x v w =>
      ((aeN k).equation t (Ioo_subset_Icc_self ht) x v w).mono Ioo_subset_Icc_self }
  obtain ⟨lWD, d7⟩ := adN.ivl U hU
    isOpen_Ioo dEV i e he g
    (hg.mono (prod_mono Ioo_subset_Icc_self subset_rfl)) B
    (fun t ht => hcoeff t (Ioo_subset_Icc_self ht)) nQ
  subst g
  apply xrH lWD.metric lWD.connection hg
    ordConnected_Icc
    (show (Icc a 0).Nontrivial from
      ⟨a, ⟨le_rfl, ha.le⟩, 0, ⟨ha.le, le_rfl⟩, ha.ne⟩)
  intro t ht x v w
  have ht' : t ∈ Ioo a 0 := by simpa only [interior_Icc] using ht
  exact (lWD.equation t ht' x v w).hasDerivAt (isOpen_Ioo.mem_nhds ht')
end PoincareMT.je
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.au6.Transport
variable {g₀ : k5} {D : ayb.{u} g₀}
  {T : ℝ} {hT : T ∈ D.flow.lG}
  [Nonempty (D.flow.slice T).carrier]
  {I : d7N D T hT}
noncomputable def ywL
    (P : bLV.{u})
    (Q : fo6 I.todVw)
    (hsmooth : ∀ eta : ℝ, 0 < eta → ∃ d : ℝ, 0 < d ∧
      ∀ t : ℝ, T - d < t → t < T →
        ∃ f : C(I.parent.carrier.carrier, I.child.carrier.carrier),
          Ql (𝓡 3) (𝓡 3) ∞ f ∧
          f I.parent.basepoint = Q.da0 ∧
          ContinuousMap.Homotopic f Q.map ∧
          ∀ x y, I.bSW.edist (f x) (f y) ≤
            ENNReal.ofReal (1 + eta) * (I.cAu t).edist x y) :
    gw9 I where
  comparison := Q
  mbf := mbQ Q
  degree_one := p2J Q
  lkk := p2K Q P
  lkl := by
    let : Qx I.parent.carrier.carrier := I.gxa
    let : Qx I.child.carrier.carrier := I.fNj
    exact au6.Topology.ywK Q.map Q.based
      (p2K Q P)
  oM9 := by
    let : Qx I.child.carrier.carrier := I.fNj
    intro eta jh
    obtain ⟨d, hd, happ⟩ := hsmooth eta jh
    refine ⟨d, hd, ?_⟩
    intro t ht htT
    obtain ⟨f, hf, hbase, hhom, hbound⟩ := happ t ht htT
    exact ⟨f, hf,
      ⟨hbase, au6.Topology.ywJ f Q.map hbase Q.based hhom⟩,
      hhom, hbound, ywM Q hhom⟩
end PoincareMT.au6.Transport
end
section
set_option backward.isDefEq.respectTransparency false
open Set
universe u
namespace PoincareMT.bPT
variable (F : kW.{u}) {a : ℝ} (ha : a ∈ F.vO)
    [IsEmpty (F.slice a).carrier]
theorem cH5 (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (slice F a T).carrier] (p q : ℝ) (hpq : p < q)
    (hJ : Icc p q ⊆ Ici 0) (hfree : Disjoint F.lG (Ioc p q))
    (s t : ℝ) (hs : s ∈ Icc p q) (ht : t ∈ Icc p q)
    (hs' : s ∈ Ico (event F ha T hT).kQ T)
    (ht' : t ∈ Ico (event F ha T hT).kQ T)
    (x : (slice F a (event F ha T hT).kQ).carrier) :
    (bAT F ha p q hpq hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
      ((event F ha T hT).abr ⟨s, hs'⟩ x) =
        (event F ha T hT).abr ⟨t, ht'⟩ x := by
  let : Nonempty (F.slice T).carrier := by
    simpa only [slice, bo2 F ha T hT T le_rfl] using
      (inferInstance : Nonempty (slice F a T).carrier)
  let E := F.event T hT
  let c := aIO.identify F.slice (fun z => min z a) E.kQ
    (bo2 F ha T hT E.kQ E.ag9.le)
  let y := c.symm x
  have hy : HEq x y := (aIO.lJR F.slice
    (fun z => min z a) E.kQ
    (bo2 F ha T hT E.kQ E.ag9.le) x).symm
  have hqa := ipJ F ha p q hpq hJ hfree hs
    ((event F ha T hT).abr ⟨s, hs'⟩ x)
  have aFd : Icc p q ⊆ F.vO := fun z hz =>
    F.aJc.out F.zero_mem ha ⟨hJ hz, hz.2.trans hqa⟩
  have hleft := ipI F ha p q hpq hJ hfree hqa aFd
    ⟨s, hs⟩ ⟨t, ht⟩ (pm2 F ha T hT ⟨s, hs'⟩ hy)
  have agG := F.cH5 T hT p q hpq aFd hfree
    s t hs ht hs' ht' y
  have hright := pm2 F ha T hT ⟨t, ht'⟩ hy
  exact eq_of_heq ((hleft.trans (heq_of_eq agG)).trans hright.symm)
theorem eTd (T : ℝ) (hT : T ∈ F.lG)
    [IsEmpty (slice F a T).carrier] (p q : ℝ) (hpq : p < q)
    (hJ : Icc p q ⊆ Ici 0) (hfree : Disjoint F.lG (Ioc p q))
    (s t : ℝ) (hs : s ∈ Icc p q) (ht : t ∈ Icc p q)
    (hs' : s ∈ Ico (bTM F ha T hT).kQ T)
    (ht' : t ∈ Ico (bTM F ha T hT).kQ T)
    (x : (slice F a (bTM F ha T hT).kQ).carrier) :
    (bAT F ha p q hpq hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
      ((bTM F ha T hT).abr ⟨s, hs'⟩ x) =
        (bTM F ha T hT).abr ⟨t, ht'⟩ x := by
  let : IsEmpty (F.slice T).carrier := by
    simpa only [slice, bo2 F ha T hT T le_rfl] using
      (inferInstance : IsEmpty (slice F a T).carrier)
  let E := F.aPe T hT
  let c := aIO.identify F.slice (fun z => min z a) E.kQ
    (bo2 F ha T hT E.kQ E.ag9.le)
  let y := c.symm x
  have hy : HEq x y := (aIO.lJR F.slice
    (fun z => min z a) E.kQ
    (bo2 F ha T hT E.kQ E.ag9.le) x).symm
  have hqa := ipJ F ha p q hpq hJ hfree hs
    ((bTM F ha T hT).abr ⟨s, hs'⟩ x)
  have aFd : Icc p q ⊆ F.vO := fun z hz =>
    F.aJc.out F.zero_mem ha ⟨hJ hz, hz.2.trans hqa⟩
  have hleft := ipI F ha p q hpq hJ hfree hqa aFd
    ⟨s, hs⟩ ⟨t, ht⟩ (pm3 F ha T hT ⟨s, hs'⟩ hy)
  have agG := F.eTd T hT p q hpq aFd hfree
    s t hs ht hs' ht' y
  have hright := pm3 F ha T hT ⟨t, ht'⟩ hy
  exact eq_of_heq ((hleft.trans (heq_of_eq agG)).trans hright.symm)
end PoincareMT.bPT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bPT
variable (F : kW.{u}) {a : ℝ} (ha : a ∈ F.vO)
    [IsEmpty (F.slice a).carrier] (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] [Nonempty (slice F a T).carrier]
theorem pm5 (t : Ico (F.event T hT).kQ T)
    (ht : t.1 ∈ F.vO) (x : (F.slice (F.event T hT).kQ).carrier) :
    ((event F ha T hT).abr t).symm
      (identify F ha t.1 ht ((F.event T hT).abr t x)) =
        aIO.identify F.slice (fun s => min s a) (F.event T hT).kQ
          (bo2 F ha T hT _ (F.event T hT).ag9.le) x := by
  rw [fUb F ha t.1 ht (t.2.2.le.trans (F.eTm ha hT))]
  change (((F.event T hT).bF9 (fun s => min s a)
    (bo2 F ha T hT)).abr t).symm _ = _
  have h := (F.event T hT).fUa
    (fun s => min s a) (bo2 F ha T hT) t x
  exact (congrArg (((F.event T hT).bF9 (fun s => min s a)
    (bo2 F ha T hT)).abr t).symm h.symm).trans
      (Diffeomorph.symm_apply_apply _ _)
theorem wB9 :
    identify F ha T (F.aiI hT) '' (F.event T hT).at5 =
      (event F ha T hT).at5 := by
  rw [fUb F ha T (F.aiI hT) (F.eTm ha hT)]
  exact (F.event T hT).wB0
    (fun s => min s a) (bo2 F ha T hT)
theorem wCa (t : Ico (F.event T hT).kQ T)
    (ht : t.1 ∈ F.vO) :
    (fun x => ((event F ha T hT).abr t).symm
      (identify F ha t.1 ht ((F.event T hT).abr t x))) ''
        (F.event T hT).acu = (event F ha T hT).acu := by
  have heq : (fun x => ((event F ha T hT).abr t).symm
      (identify F ha t.1 ht ((F.event T hT).abr t x))) =
        aIO.identify F.slice (fun s => min s a) (F.event T hT).kQ
          (bo2 F ha T hT _ (F.event T hT).ag9.le) :=
    funext (pm5 F ha T hT t ht)
  rw [heq]
  exact (F.event T hT).lJU
    (fun s => min s a) (bo2 F ha T hT)
theorem wCb (t : Ico (F.event T hT).kQ T)
    (ht : t.1 ∈ F.vO) (x : (F.slice (F.event T hT).kQ).carrier) :
    identify F ha T (F.aiI hT) ((F.event T hT).abT.map x) =
      (event F ha T hT).abT.map
        (((event F ha T hT).abr t).symm
          (identify F ha t.1 ht ((F.event T hT).abr t x))) := by
  rw [pm5 F ha T hT t ht x,
    fUb F ha T (F.aiI hT) (F.eTm ha hT)]
  exact ((F.event T hT).wB3
    (fun s => min s a) (bo2 F ha T hT) x).symm
end PoincareMT.bPT
end
section
universe u
namespace PoincareMT
namespace auj
variable (S : afB.{u})
    (N : aKm S)
    (C : a0R S N)
noncomputable def r (j : ℕ) : ℝ := rAt S N C j j (Nat.le_succ j)
noncomputable def kappa (j : ℕ) : ℝ := gEe S N C j j (Nat.le_succ j)
noncomputable def delta (j : ℕ) : ℝ := eTi S N C j j (Nat.le_succ j)
theorem jM5 (n j : ℕ) (hj : j ≤ n + 1) :
    r S N C j = rAt S N C n j hj := by
  by_cases hjn : j ≤ n
  · exact (wBu S N C j j n (Nat.le_succ j) hjn).symm
  · have heq : j = n + 1 := by omega
    subst j
    exact pmP S N C n (n + 1) le_rfl
theorem jM6 (n j : ℕ) (hj : j ≤ n + 1) :
    kappa S N C j = gEe S N C n j hj := by
  by_cases hjn : j ≤ n
  · exact (wBv S N C j j n (Nat.le_succ j) hjn).symm
  · have heq : j = n + 1 := by omega
    subst j
    exact pmQ S N C n (n + 1) le_rfl
theorem lJG (n j : ℕ) (hj : j ≤ n) :
    delta S N C j = eTi S N C n j (by omega) :=
  (wBw                                 S N C j j n le_rfl hj).symm
theorem wBx (n j : ℕ) (hj : j ≤ n + 1) :
    delta S N C j ≤ eTi S N C n j hj := by
  by_cases hjn : j ≤ n
  · exact (lJG S N C n j hjn).le
  · have heq : j = n + 1 := by omega
    subst j
    exact wBy S N C n (n + 1) le_rfl
theorem r_pos (j : ℕ) : 0 < r S N C j := (aFf S N C j).r_pos _
theorem aqS (j : ℕ) : 0 < kappa S N C j := (aFf S N C j).aqS _
theorem avI (j : ℕ) : 0 < delta S N C j := (aFf S N C j).cna _
theorem che : Antitone (r S N C) := by
  intro j k hjk
  rw [jM5 S N C k j (by omega), jM5 S N C k k (by omega)]
  exact (aFf S N C k).che hjk
theorem c2n : Antitone (kappa S N C) := by
  intro j k hjk
  rw [jM6 S N C k j (by omega), jM6 S N C k k (by omega)]
  exact (aFf S N C k).c2n hjk
theorem fT2 : Antitone (delta S N C) := by
  intro j k hjk
  rw [lJG S N C k j hjk, lJG S N C k k le_rfl]
  exact (aFf S N C k).dpB hjk
@[simp] theorem r_zero : r S N C 0 = S.setup.epsilon := rfl
@[simp] theorem wBz : kappa S N C 0 = S.dcI := rfl
@[simp] theorem pmR : delta S N C 0 = S.bd7 := rfl
theorem wBA (j : ℕ) : delta S N C j ≤ S.bd7 :=
  (fT2 S N C (Nat.zero_le j)).trans_eq (pmR S N C)
theorem wBB (n : ℕ) : r S N C (n + 2) = (canonical S N C n).nO := by
  rw [jM5 S N C (n + 1) (n + 2) le_rfl]
  change ((aFf S N C n).bJk (cnb S N C n)
    (canonical S N C n)).r _ = _
  convert afC.lJH (aFf S N C n)
    (cnb S N C n) (canonical S N C n) using 1
  congr 1
  apply Fin.ext
  simp only [Fin.val_last, bv6]
theorem wBC (n : ℕ) :
    kappa S N C (n + 2) = (cnb S N C n).bv7 := by
  rw [jM6 S N C (n + 1) (n + 2) le_rfl]
  change ((aFf S N C n).bJk (cnb S N C n)
    (canonical S N C n)).kappa _ = _
  convert afC.lJI (aFf S N C n)
    (cnb S N C n) (canonical S N C n) using 1
  congr 1
  apply Fin.ext
  simp only [Fin.val_last, bv6]
theorem pmS (n : ℕ) :
    delta S N C (n + 1) = (canonical S N C n).bo1 := by
  change ((aFf S N C n).bJk (cnb S N C n)
    (canonical S N C n)).Delta _ = _
  convert afC.pmT (aFf S N C n)
    (cnb S N C n) (canonical S N C n) using 1
  congr 1
  apply Fin.ext
  simp only [Fin.val_castSucc, Fin.val_last, bv6]
theorem wBD (n : ℕ) :
    delta S N C (n + 2) ≤ (canonical S N C n).bo1 := by
  exact (fT2 S N C (Nat.le_succ (n + 1))).trans_eq (pmS S N C n)
theorem wBE (j : ℕ) :
    S.setup.selector.h (delta S N C (j + 1) * r S N C (j + 1))
        (delta S N C (j + 1)) ≤
      S.setup.selector.h (delta S N C j * r S N C j) (delta S N C j) := by
  have hd := fT2 S N C (Nat.le_succ j)
  have hr := che S N C (Nat.le_succ j)
  have hprod := mul_le_mul hd hr (r_pos S N C (j + 1)).le (avI S N C j).le
  exact (S.setup.selector.fT4 _
    (mul_nonneg (avI S N C (j + 1)).le (r_pos S N C (j + 1)).le)
    (avI S N C (j + 1)).le (avI S N C j).le hd).trans
    (S.setup.selector.fT5 _ (avI S N C j).le
      (mul_nonneg (avI S N C (j + 1)).le (r_pos S N C (j + 1)).le)
      (mul_nonneg (avI S N C j).le (r_pos S N C j).le) hprod)
noncomputable def schedule : byd S.constants where
  setup := S.setup
  epoch := auk
  wBF := fun _ => rfl
  r := r S N C
  kappa := kappa S N C
  Delta := delta S N C
  r_pos := r_pos S N C
  aqS := aqS S N C
  cna := avI S N C
  che := che S N C
  c2n := c2n S N C
  dpB := fT2 S N C
  r_zero := r_zero S N C
  bd5 := fun j =>
    (che S N C (Nat.zero_le j)).trans_eq (r_zero S N C)
  wBz_seed := ⟨S.dcI, S.aiz.lJJ, wBz S N C⟩
  wBH := ⟨S.aiz.beta, S.aiz.eTj,
    S.apM.agW.bf0.gEf,
    S.apM.agW.bf0.bDf,
    S.aiz.beta_pos, S.aiz.c2q, S.aiz.ipF,
    S.apM.agW.bf0.jM7,
    S.apM.agW.bf0.cJv,
    (pmR S N C).trans S.aiz.pmR_eq⟩
  lJK := fun j => (wBA S N C j).trans S.pmU
  wBI := fun j => c2n S N C (Nat.le_succ j)
  wBJ := wBE S N C
theorem gEg (n : ℕ) (j : Fin ((aFf S N C n).i + 1)) :
    (schedule S N C).r j.val = (aFf S N C n).r j ∧
    (schedule S N C).kappa j.val = (aFf S N C n).kappa j ∧
    (schedule S N C).Delta j.val ≤ (aFf S N C n).Delta j := by
  have hj : j.val ≤ n + 1 := by
    have := j.isLt
    have := bv6 S N C n
    omega
  exact ⟨jM5 S N C n j.val hj, jM6 S N C n j.val hj,
    wBx S N C n j.val hj⟩
theorem wBK (n : ℕ) :
    aOG (aFf S N C n) =
      auk (n + 1) ∪ auk (n + 2) := by
  have hmono : Monotone wO := by
    intro i j hij
    exact div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij) (by norm_num)
  simp only [aOG, bv6, auk,
    Nat.add_sub_cancel, Nat.add_one_ne_zero, if_false]
  exact (Set.Ico_union_Ico_eq_Ico (hmono (Nat.le_succ n))
    (hmono (Nat.le_succ (n + 1)))).symm
theorem wBL (control : ℝ → ℝ)
    (adh : ∀ j : ℕ, ∀ t ∈ auk j,
      control t ≤ (schedule S N C).Delta j)
    (n : ℕ) (t : ℝ) (ht : t ∈ aOG (aFf S N C n)) :
    control t ≤ (canonical S N C n).bo1 := by
  rw [wBK] at ht
  rcases ht with hleft | hright
  · exact (adh (n + 1) t hleft).trans_eq (pmS S N C n)
  · exact (adh (n + 2) t hright).trans (wBD S N C n)
end auj
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure alX : Prop where
  m04 : kD.{u}
  ordinary : b1b.{u} 3
  m11 : dQ5.{u} 3
  m12 : aaM.{u} 3
  m13 : avd.{u} 3
  m14 : cAx.{u} 3
  m15 : fM2.{u} 3
  lVk : ∀ (S : aew.{u}) (T₀ : ℝ≥0∞),
    ddw S T₀ →
    Nonempty (ab9 S (acV T₀))
  dpz : ∀ (F : kW.{u}) (W : al9 F),
    Nonempty (apc W)
structure dQU : Prop where
  xxX : cnA.{u} →
    lW9.{u}
  pIw : ecb.{u} →
    ∀ C : ℝ, 1 ≤ C → Nonempty (aG5.{u} C)
  jSU : jSX.{u}
  induction : ∀ S : afB.{u},
      ∀ N : aKm.{u} S,
      Nonempty (a0R S N)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure aBn : Prop where
  m04 : kD.{u}
  m11 : dQ5.{u} 3
  m12 : aaM.{u} 3
  m13 : avd.{u} 3
  m14 : cAx.{u} 3
  m15 : fM2.{u} 3
  dpz : ∀ (F : kW.{u}) (W : al9 F),
    Nonempty (apc W)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T tau : ℝ} {x y : G.Point}
theorem yne (LG : bmH G)
    (p : zH G T 0 tau x y) (hp : ajV p) :
    ∃ Z : G.Horizontal x, ∃ Q : aIj G T tau x y Z,
      Q.path = p := by
  obtain ⟨E0, hE0⟩ := LG.fNE.idl T 0 tau x y p hp
  obtain ⟨R, ER, hER⟩ :=
    LG.fNE.idm T 0 tau x y p E0 hE0
  have hzero : R.curve 0 = x := by
    have hz : (0 : ℝ) ∈ nU 0 tau := by
      simp only [nU, Real.sqrt_zero, mem_Icc, le_refl,
        Real.sqrt_nonneg, and_self]
    simpa only [zero_pow (by norm_num : 2 ≠ 0), p.aTy] using R.agrees 0 hz
  let A : G.Horizontal x := hzero ▸ R.zP 0
  let Z : G.Horizontal x := (1 / 2 : ℝ) • A
  refine ⟨Z, {
    path := p
    adZ := R
    extension := ER
    euler := hER
    bSZ := ⟨hzero, ?_⟩
  }, rfl⟩
  change A = (2 : ℝ) • ((1 / 2 : ℝ) • A)
  simp only [smul_smul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_smul]
private theorem lt3 {b : ℝ} {Z : G.Horizontal x}
    (h : tau = b) (Q : aIj G T tau x y Z) :
    (h ▸ Q : aIj G T b x y Z).path.curve = Q.path.curve := by
  cases h
  rfl
theorem ynf
    (E : acB G T x)
    {Z : G.Horizontal x} (Q : aIj G T tau x y Z) :
    (Z, Real.sqrt tau) ∈ E.domain ∧
      EqOn Q.path.curve (fun s => E.gamma Z (Real.sqrt s)) (Icc 0 tau) ∧
      E.gamma Z (Real.sqrt tau) = y := by
  let Q' : aIj G T ((Real.sqrt tau) ^ 2) x y Z :=
    (Real.sq_sqrt Q.path.ad4.le).symm ▸ Q
  have yng : Q'.path.curve = Q.path.curve :=
    lt3 (Real.sq_sqrt Q.path.ad4.le).symm Q
  have cIb : (Z, Real.sqrt tau) ∈ E.domain :=
    (E.dnr Z (Real.sqrt tau) (Real.sqrt_pos.mpr Q.path.ad4)).mpr
      ⟨y, ⟨Q'⟩⟩
  have htrace : EqOn Q.path.curve (fun s => E.gamma Z (Real.sqrt s)) (Icc 0 tau) := by
    simpa only [yng, Real.sq_sqrt Q.path.ad4.le] using
      E.gzA Z (Real.sqrt tau) (Real.sqrt_pos.mpr Q.path.ad4) y Q'
  exact ⟨cIb, htrace,
    (htrace ⟨Q.path.ad4.le, le_rfl⟩).symm.trans Q.path.aQy⟩
theorem gKe (LG : bmH G)
    (E : acB G T x)
    (p : zH G T 0 tau x y) (hp : ajV p) :
    ∃ Z : G.Horizontal x, (Z, Real.sqrt tau) ∈ E.domain ∧
      EqOn p.curve (fun s => E.gamma Z (Real.sqrt s)) (Icc 0 tau) ∧
      E.gamma Z (Real.sqrt tau) = y := by
  obtain ⟨Z, Q, hQ⟩ := yne LG p hp
  obtain ⟨cIb, htrace, j6⟩ := ynf E Q
  rw [hQ] at htrace
  exact ⟨Z, cIb, htrace, j6⟩
theorem gKm (E : acB G T x) (s : ℝ) :
    IsOpen {Z | (Z, s) ∈ E.domain} := by
  rw [isOpen_iff_mem_nhds]
  intro Z hZ
  obtain ⟨U, hU, hZU, hsub⟩ := E.d8W (Z, s) hZ
  have hcont : Qz (fun W : G.Horizontal x => (W, s)) :=
    continuous_id.prodMk continuous_const
  apply mem_of_superset ((hU.preimage hcont).mem_nhds hZU)
  intro W hW
  exact hsub ⟨hW, (E.cII hZ).1, (E.cII hZ).2⟩
noncomputable def aL4 (E : acB G T x)
    (tau : ℝ) (kB : 0 ≤ tau) (q0 : (G.slices (T - tau)).Point)
    (Z : G.Horizontal x) : (G.slices (T - tau)).Point := by
  classical
  exact if hZ : (Z, Real.sqrt tau) ∈ E.domain then
    ⟨E.gamma Z (Real.sqrt tau), by simpa only [Real.sq_sqrt kB] using E.clock Z _ hZ⟩
  else q0
theorem c3l (E : acB G T x)
    (kB : 0 ≤ tau) (q0 : (G.slices (T - tau)).Point)
    {Z : G.Horizontal x} (hZ : (Z, Real.sqrt tau) ∈ E.domain) :
    (aL4 E tau kB q0 Z).val = E.gamma Z (Real.sqrt tau) := by
  simp only [aL4, dif_pos hZ]
theorem eyp (E : acB G T x)
    (kB : 0 ≤ tau) (q0 : (G.slices (T - tau)).Point)
    {Z : G.Horizontal x} (hZ : (Z, Real.sqrt tau) ∈ E.domain) :
    letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨G.e9.q8.toRiemannianMetric⟩
    ContMDiffAt (𝓘(ℝ, G.Horizontal x)) (𝓡 n) ∞
      (aL4 E tau kB q0) Z := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  have kN : ContMDiffOn (𝓘(ℝ, G.Horizontal x)) (gI n) ∞
      (fun W => E.gamma W (Real.sqrt tau)) {W | (W, Real.sqrt tau) ∈ E.domain} :=
    E.dCi.comp
      (contMDiff_id.prodMk (contMDiff_const (c := Real.sqrt tau))).contMDiffOn
      (fun _ hW => hW)
  apply k6.jGc
  apply ((kN Z hZ).contMDiffAt ((gKm E _).mem_nhds hZ)).congr_of_eventuallyEq
  filter_upwards [(gKm E (Real.sqrt tau)).mem_nhds hZ] with W hW
  exact c3l E kB q0 hW
theorem pZZ (E : acB G T x)
    (kB : 0 ≤ tau) (q0 : (G.slices (T - tau)).Point)
    {Z : G.Horizontal x} (hZ : (Z, Real.sqrt tau) ∈ E.domain) (W : G.Horizontal x) :
    letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨G.e9.q8.toRiemannianMetric⟩
    ((G.slices (T - tau)).aoE (aL4 E tau kB q0 Z)
      (mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓡 n)
        (aL4 E tau kB q0) Z W)).val =
      (E.differential Z (Real.sqrt tau) hZ W).val := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  let f := aL4 E tau kB q0
  have hf := (eyp E kB q0 hZ).mdifferentiableAt (by simp)
  have hi := (G.slices (T - tau)).aBh.mdifferentiableAt
    (x := f Z) (by simp)
  have hchain := mfderiv_comp_apply Z hi hf W
  have heq : ((Subtype.val : (G.slices (T - tau)).Point → G.Point) ∘ f) =ᶠ[𝓝 Z]
      (fun A => E.gamma A (Real.sqrt tau)) := by
    filter_upwards [(gKm E (Real.sqrt tau)).mem_nhds hZ] with A hA
    exact c3l E kB q0 hA
  have hd := congrArg (fun L : G.Horizontal x →L[ℝ] ahC n => L W)
    (heq.mfderiv_eq (I := 𝓘(ℝ, G.Horizontal x)) (I' := gI n))
  rw [(G.slices (T - tau)).dQ2]
  exact hchain.symm.trans
    (hd.trans (E.d8Y Z (Real.sqrt tau) hZ W).symm)
private theorem lwZ {a b : G.Point} (h : a = b)
    (A : G.Horizontal x →L[ℝ] G.Horizontal a)
    (B : G.Horizontal x →L[ℝ] G.Horizontal b)
    (hval : ∀ W, (A W).val = (B W).val) : Function.Bijective A ↔ Function.Bijective B := by
  cases h
  have heq : A = B := ContinuousLinearMap.ext (fun W => Subtype.ext (hval W))
  rw [heq]
theorem jYK
    (E : acB G T x) (kB : 0 ≤ tau)
    (q0 : (G.slices (T - tau)).Point)
    {Z : G.Horizontal x} (hZ : (Z, Real.sqrt tau) ∈ E.domain) :
    letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨G.e9.q8.toRiemannianMetric⟩
    Function.Bijective (mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓡 n)
      (aL4 E tau kB q0) Z) ↔
        Function.Bijective (E.differential Z (Real.sqrt tau) hZ) := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  let f := aL4 E tau kB q0
  let A : G.Horizontal x →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓡 n) f Z
  let L := (G.slices (T - tau)).aoE (f Z)
  have hcomp := lwZ (c3l E kB q0 hZ)
    (L.toContinuousLinearMap.comp A) (E.differential Z (Real.sqrt tau) hZ)
    (fun W => pZZ E kB q0 hZ W)
  exact (Function.Bijective.of_comp_iff' L.bijective A).symm.trans hcomp
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem yrg
    (L31 : eVw.{u})
    (L32 : fnM.{u})
    (A : aKf.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ anJ * l8 ≤ A.l8 ∧
      (∀ {M : Type u} [Qb M]
        [Qe (Qa ℝ (Fin 3)) M]
        [Qg (𝓡 3) ∞ M] [Qi M] [Qp M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        {F : uO.{u}} {T : ℝ},
        ∀ H : zX F T M,
          H.epsilon ≤ l8 → Nonempty (bjx H)) ∧
      (∀ epsilon C a1Z : ℝ,
        0 < epsilon → epsilon ≤ l8 → 0 < C → 0 < a1Z →
        Nonempty (c2Z.{u} epsilon C a1Z)) := by
  obtain ⟨e31, yri, hA, limit⟩ := L31.limit A
  obtain ⟨e32, yrj, _, selector⟩ := L32.pOL
  refine ⟨min e31 e32, lt_min yri yrj, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (min_le_left e31 e32)
      cf6.le).trans hA
  · intro M _ _ _ _ _ _ _ _ F T H he
    exact limit H (he.trans (min_le_left e31 e32))
  · intro epsilon C a1Z he he0 hC dUL
    apply selector epsilon C a1Z he
      (he0.trans (min_le_right e31 e32)) hC dUL A
    exact (mul_le_mul_of_nonneg_left
      (he0.trans (min_le_left e31 e32)) cf6.le).trans hA
end PoincareMT
end
section
open scoped Manifold ContDiff Topology
namespace PoincareMT.adY
noncomputable def blg (g₀ : k5)
    (z : amy) : cZ :=
  ddl g₀ (cCf g₀ z.1, z.2)
noncomputable def bcG (g₀ : k5)
    (x : cZ) : amy :=
  (ewP g₀ (dUy x), acJ g₀ ‖x‖)
theorem lUo (g₀ : k5) :
    Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (blg g₀) :=
  (lUt g₀).comp
    (((iuC g₀).comp contMDiff_fst).prodMk contMDiff_snd)
theorem gGV (g₀ : k5) :
    Qd (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (bcG g₀) ({0}ᶜ : Set cZ) := by
  have hT : Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : amy => (ewP g₀ z.1, z.2)) :=
    ((xhn g₀).comp contMDiff_fst).prodMk contMDiff_snd
  exact hT.comp_contMDiffOn (xho g₀)
theorem lUv (g₀ : k5)
    (z : amy) (hz : 0 < z.2) : blg g₀ z ≠ 0 :=
  pCs g₀ _ hz
theorem pCt (g₀ : k5)
    (z : amy) (hz : 0 < z.2) :
    bcG g₀ (blg g₀ z) = z := by
  apply Prod.ext
  · change ewP g₀ (dUy (blg g₀ z)) = z.1
    rw [blg,
      pCu g₀ (cCf g₀ z.1, z.2) hz]
    exact xhp g₀ z.1
  · exact pCq g₀ _ hz.le
theorem pCv (g₀ : k5)
    (x : cZ) (hx : x ≠ 0) :
    blg g₀ (bcG g₀ x) = x := by
  change ddl g₀ (cCf g₀
    (ewP g₀ (dUy x)), acJ g₀ ‖x‖) = x
  rw [xhq g₀ (dUy x)]
  exact xhr g₀ x hx
noncomputable def bf4 (g₀ : k5)
    (A : ℝ) (z : amy) : cZ :=
  eUF g₀ A (cCf g₀ z.1, z.2)
theorem xhs (g₀ : k5) (A : ℝ) :
    Qz (bf4 g₀ A) :=
  (xhj g₀ A).comp
    (((iuC g₀).continuous.comp continuous_fst).prodMk
      continuous_snd)
theorem fWK (g₀ : k5) (A : ℝ) :
    Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (bf4 g₀ A) {z | z.2 < A} :=
  (xhl g₀ A).comp
    ((((iuC g₀).comp contMDiff_fst).prodMk
      contMDiff_snd).contMDiffOn) (fun _ hz => hz)
theorem xht (g₀ : k5) (A : ℝ)
    (z : amy) (hz : A ≤ z.2) : bf4 g₀ A z = 0 :=
  xhk g₀ A _ hz
theorem pCw (g₀ : k5) (A : ℝ)
    (z : amy) :
    acJ g₀ ‖bf4 g₀ A z‖ = max (A - z.2) 0 :=
  xhm g₀ A _
end PoincareMT.adY
end
section
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M32
theorem xRV
    {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
    [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    (A : eKF M) :
    ¬ ∃ f : aSh × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding f := by
  rintro ⟨f, hf⟩
  let X := aSh × Poincare.Topology.Orientation.ProjectivePlane.cJe
  let : Nonempty X := Nonempty.map
    Poincare.Topology.Orientation.ProjectivePlane.fYQ inferInstance
  let : T2Space X := hf.isEmbedding.t2Space
  let : SecondCountableTopology X := hf.isEmbedding.secondCountableTopology
  let P := Poincare.Topology.Orientation.ProjectivePlane.pO6 f hf
    (Poincare.Topology.pO7 M A)
  let : Qe (Qa ℝ (Fin 3)) X := P.charts
  let : Qh X :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin 3)) X
  obtain ⟨O⟩ :=
    Poincare.Topology.Orientation.ProjectivePlane.jVG P
  exact Poincare.Topology.Orientation.ProjectivePlane.lDF O
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T}
theorem xRW (horn : apt E epsilon) :
    Nonempty ((aZ × Ioo (0 : ℝ) 1) ≃ₜ
      ↥(horn.carrier \ horn.aa4)) := by
  let inc : Ioo (0 : ℝ) 1 → Ico (0 : ℝ) 1 := Set.inclusion Ioo_subset_Ico_self
  let f : aZ × Ioo (0 : ℝ) 1 → (E.extended.slice T).carrier :=
    fun z => horn.coordinate (z.1, inc z.2)
  have hf : IsEmbedding f :=
    IsEmbedding.subtypeVal.comp (horn.coordinate.isEmbedding.comp
      (IsEmbedding.id.prodMap (IsEmbedding.inclusion Ioo_subset_Ico_self)))
  have hrange : range f = horn.carrier \ horn.aa4 := by
    rw [l2X]
    ext x
    constructor
    · rintro ⟨⟨q, t⟩, rfl⟩
      refine ⟨(q, (t : ℝ)), ⟨mem_univ _, t.property⟩, ?_⟩
      exact (horn.aLn (q, inc t)).symm
    · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      exact ⟨(q, ⟨t, ht⟩), horn.aLn _⟩
  exact ⟨hf.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩
theorem xRX (horn : apt E epsilon) :
    Qx ↥(horn.carrier \ horn.aa4) := by
  let : Qx aZ :=
    Poincare.Topology.eG2 (by norm_num)
  let : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num⟩
  let e := (ContinuousMap.HomotopyEquiv.refl aZ).prodCongr
    (ContractibleSpace.hequiv (Ioo (0 : ℝ) 1) Unit).some
  let : Qx (aZ × Ioo (0 : ℝ) 1) :=
    (e.trans (Homeomorph.prodUnique aZ Unit).toHomotopyEquiv).simplyConnectedSpace
  obtain ⟨h⟩ := xRW horn
  exact h.symm.toHomotopyEquiv.simplyConnectedSpace
theorem xRY (horn : apt E epsilon) :
    ¬ ∃ f : aSh × Ioo (-1 : ℝ) 1 → (E.extended.slice T).carrier,
      IsOpenEmbedding f ∧ range f ⊆ horn.carrier := by
  let U : Opens (E.extended.slice T).carrier :=
    ⟨horn.carrier \ horn.aa4, l2Y horn⟩
  let : Qx U := xRX horn
  obtain ⟨A⟩ := Poincare.Topology.lCt (M := U)
  rintro ⟨f, hf, o7⟩
  have hinterior : range f ⊆ interior horn.carrier :=
    interior_maximal o7 hf.isOpen_range
  have hU (z : aSh × Ioo (-1 : ℝ) 1) : f z ∈ U := by
    refine ⟨o7 (mem_range_self z), ?_⟩
    intro fq
    exact pO8 horn fq
      (hinterior (mem_range_self z))
  let fU : aSh × Ioo (-1 : ℝ) 1 → U := fun z => ⟨f z, hU z⟩
  have hfU : IsOpenEmbedding fU :=
    IsOpenEmbedding.of_comp fU U.isOpen.isOpenEmbedding_subtypeVal hf
  exact xRV A ⟨fU, hfU⟩
end PoincareMT.M32
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
open M04
theorem wRq
    {J : Set ℝ} {a b : ℝ} (hab : a < b)
    (F : bY 3 (Qa ℝ (Fin 3)) J) (hJ : Icc a b ⊆ J)
    {K : Set (Qa ℝ (Fin 3))} (hK : Qm K)
    (B V : ℝ → Qa ℝ (Fin 3) → ℝ)
    (hB : Qr (Function.uncurry B) (Icc a b ×ˢ K))
    (hsmooth : ∀ t ∈ Icc a b, Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ (B t))
    (hderiv : ∀ t ∈ Icc a b, ∀ x ∈ K,
      Qs (fun s => B s x) (V t x) (Icc a b) t)
    (aoC : ∀ t ∈ Ioc a b, ∀ x ∈ interior K,
      V t x ≤ (F.connection t).laplacian (B t) x)
    (fq : ∀ t ∈ Icc a b, ∀ x ∈ K \ interior K, B t x ≤ 0)
    (hnonneg : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (oC : ∀ x ∈ K, ∀ p ∈ a7S 3,
      B a x ≤ (F.connection a).jW x p.1 p.2 p.1 p.2 /
        aj1 (F.metric a) x p.1 p.2) :
    ∀ t ∈ Icc a b, ∀ x ∈ K, ∀ p ∈ a7S 3,
      B t x ≤ (F.connection t).jW x p.1 p.2 p.1 p.2 /
        aj1 (F.metric t) x p.1 p.2 := by
  let E := Qa ℝ (Fin 3)
  let S := K ×ˢ a7S 3
  let q := fun t (z : E × (E × E)) =>
    (F.connection t).jW z.1 z.2.1 z.2.2 z.2.1 z.2.2 /
      aj1 (F.metric t) z.1 z.2.1 z.2.2
  let w := fun t (z : E × (E × E)) => q t z - B t z.1
  let velocity := fun t (z : E × (E × E)) =>
    gFH (F.connection t) z.1 z.2.1 z.2.2 - V t z.1
  have acN (t : ℝ) (z : E × (E × E)) (hz : z ∈ S) :
      0 < aj1 (F.metric t) z.1 z.2.1 z.2.2 :=
    cAr _ _ _ _ (gFj hz.2)
  have hq0 (t : ℝ) (ht : t ∈ Icc a b) (z : E × (E × E)) (hz : z ∈ S) :
      0 ≤ q t z := div_nonneg (hnonneg t ht z.1 z.2.1 z.2.2) (acN t z hz).le
  have hw : Qr (Function.uncurry w) (Icc a b ×ˢ S) := by
    apply ((lN3 F).mono
      (prod_mono hJ (prod_mono (subset_univ K) (Subset.refl _)))).sub
    exact hB.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      (fun z hz => ⟨hz.1, hz.2.1⟩)
  have hd : ∀ t ∈ Icc a b, ∀ z ∈ S,
      Qs (fun s => w s z) (velocity t z) (Icc a b) t := by
    intro t ht z hz
    exact ((ptw F t (hJ ht) z.1 z.2.1 z.2.2
      (acN t z hz)).mono hJ).sub (hderiv t ht z.1 hz.1)
  have hm : ∀ t ∈ Ioc a b, ∀ z ∈ S,
      (∀ y ∈ S, w t z ≤ w t y) → w t z < 0 → -(0 : ℝ) * w t z ≤ velocity t z := by
    intro t ht z hz hmin hneg
    have htJ : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    have aga : z.1 ∈ interior K := by
      by_contra hn
      have aq1 := fq t htJ z.1 ⟨hz.1, hn⟩
      have hnon := hq0 t htJ z hz
      dsimp only [w] at hneg
      linarith
    let f := fun y : E => w t z + B t y
    have hf : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := contMDiff_const.add (hsmooth t htJ)
    have jPz : ∀ y ∈ interior K, ∀ u v : Qc (𝓡 3) y,
        f y * aj1 (F.metric t) y u v ≤
          (F.connection t).jW y u v u v := by
      intro y hy u v
      apply gwP (F.connection t) y (f y)
      intro p hp
      have h := hmin (y, p) ⟨interior_subset hy, hp⟩
      change w t z ≤ q t (y, p) - B t y at h
      change w t z + B t y ≤ q t (y, p)
      linarith
    have hfx : f z.1 = q t z := by dsimp only [f, w]; ring
    have aag : (F.connection t).jW z.1 z.2.1 z.2.2 z.2.1 z.2.2 =
        f z.1 * aj1 (F.metric t) z.1 z.2.1 z.2.2 := by
      rw [hfx]
      exact (div_mul_cancel₀ _ (acN t z hz).ne').symm
    have hv := ptx (F.connection t) hf isOpen_interior
      aga jPz z.2.1 z.2.2 (acN t z hz) aag
    have htrace := wRi (F.connection t) z.1 (f z.1)
      (jPz z.1 aga)
    rw [hfx] at htrace hv
    have a2z : 0 ≤ q t z * ((F.connection t).aF z.1 - 2 * q t z) :=
      mul_nonneg (hq0 t htJ z hz) (by linarith [hq0 t htJ z hz])
    have lN4 : (F.connection t).laplacian f z.1 =
        (F.connection t).laplacian (B t) z.1 := by
      dsimp only [f]
      rw [(F.connection t).laplacian_add contMDiff_const (hsmooth t htJ),
        M10.flT, zero_add]
    rw [lN4] at hv
    have afcA := aoC t ht z.1 aga
    dsimp only [velocity]
    linarith
  have hi (z : E × (E × E)) (hz : z ∈ S) : 0 ≤ w a z :=
    sub_nonneg.mpr (oC z.1 hz.1 z.2 hz.2)
  have akj := gFI
    (hK.prod (d7C 3)) (K := 0) hab w velocity hw hd hm hi
  exact fun t ht x hx p hp => sub_nonneg.mp (akj t ht (x, p) ⟨hx, hp⟩)
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {I : mO} {g : ℝ → RiemannianMetric n M}
noncomputable def aY6 (R : asF g I)
    (asq : a0G R.aIM) :
    wN n (I.domain × M) (fun p => p.1.val) I where
  e9 := R.product.e9
  slices := R.product.slices
  oZ := R.product.oZ
  jN := R.cover
  wC := R.aIM
  d7S := asq
noncomputable def bld (R : aYX g I) :
    R.e9.Point → M := fun z => (R.aLW.symm z).2
theorem fWa (R : aYX g I)
    (z : R.e9.Point) : bld R z = z.2 := by
  have h := R.aLW.apply_symm_apply z
  rw [R.c0K] at h
  exact congrArg Prod.snd h
theorem jQH (R : aYX g I)
    (t : (R.oZ.interval I).Point) (x : M) :
    bld R (R.amx.tol9 (t, x)) = x := by
  rw [fWa, R.bIM]
theorem fV9 (R : aYX g I) :
    Ql (gI n) (𝓡 n) ∞ (bld R) :=
  contMDiff_snd.comp R.aLW.symm.contMDiff
theorem cIe (R : aYX g I) :
    range R.amx.tol9 = univ := by
  apply eq_univ_of_forall
  intro z
  exact ⟨z, R.bIM z⟩
set_option backward.isDefEq.respectTransparency false in
theorem w1P (R : aYX g I)
    (t : (R.oZ.interval I).Point) (x : M) :
    mfderiv (gI n) (𝓡 n) (bld R)
      (R.amx.tol9 (t, x))
      (R.e9.ajt (R.amx.tol9 (t, x))) = 0 := by
  let e := R.amx
  let line := fun s : (R.oZ.interval I).Point => e.tol9 (s, x)
  have w8 : Ql (𝓡∂ 1) (gI n) ∞ line :=
    e.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hfun : bld R ∘ line = fun _ => x :=
    funext (fun s => jQH R s x)
  have hd := mfderiv_comp t
    (fV9 R |>.mdifferentiableAt (by simp))
    (w8.mdifferentiableAt (by simp))
  rw [hfun, mfderiv_const] at hd
  have hv := congrArg (fun L : Qa ℝ (Fin 1) →L[ℝ]
    Qa ℝ (Fin n) => L ((R.oZ.interval I).apD t)) hd
  change 0 = mfderiv (gI n) (𝓡 n) (bld R)
    (e.tol9 (t, x))
    (mfderiv (𝓡∂ 1) (gI n) line t
      ((R.oZ.interval I).apD t)) at hv
  rw [e.bqJ t x] at hv
  exact hv.symm
set_option backward.isDefEq.respectTransparency false in
theorem pxj (R : aYX g I)
    (t : (R.oZ.interval I).Point) (x : M) (v : Qc (𝓡 n) x) :
    mfderiv (gI n) (𝓡 n) (bld R)
      (R.amx.tol9 (t, x))
      (R.aGg.abS t x v).val = v := by
  let e := R.amx
  let slice := fun y : M => e.tol9 (t, y)
  have sO : Ql (𝓡 n) (gI n) ∞ slice :=
    e.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hfun : bld R ∘ slice = id :=
    funext (fun y => jQH R t y)
  have hd := mfderiv_comp x
    (fV9 R |>.mdifferentiableAt (by simp))
    (sO.mdifferentiableAt (by simp))
  rw [hfun, mfderiv_id] at hd
  have hv := congrArg (fun L : Qa ℝ (Fin n) →L[ℝ]
    Qa ℝ (Fin n) => L v) hd
  rw [R.aGg.abS_eq]
  exact hv.symm
set_option backward.isDefEq.respectTransparency false in
theorem w1k (R : aYX g I)
    (z : R.e9.Point) :
    mfderiv (gI n) (𝓡 n) (bld R) z
      (R.e9.ajt z) = 0 := by
  have h := w1P R z.1 z.2
  rw [R.bIM] at h
  exact h
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ} (e : ahQ g)
theorem ewz {a b c d : ℝ} (hac : c ≤ a) (hbd : b ≤ d) :
    bo5 e a b ⊆ bo5 e c d := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, ⟨mem_univ _, hac.trans hz.2.1, hz.2.2.trans hbd⟩, rfl⟩
theorem gFX {x : cZ}
    (hx : x ∈ bo5 e (17 / 5) (23 / 5)) : aSU e x = 1 := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hl : (17 / 5 : ℝ) ≤ z.2 := hz.2.1
  have hu : z.2 ≤ (23 / 5 : ℝ) := hz.2.2
  apply wYY e
  rw [fVM e (by linarith)]
  constructor <;> linarith
theorem wZl :
    tsupport (aSU e) ⊆
      (bo5 e (31 / 10) (18 / 5) ∪ bo5 e (17 / 5) (23 / 5)) ∪
        bo5 e (22 / 5) (49 / 10) := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := wYZ e hx
  have hl : (31 / 10 : ℝ) ≤ z.2 := hz.2.1
  have hu : z.2 ≤ (49 / 10 : ℝ) := hz.2.2
  by_cases nW : z.2 ≤ 18 / 5
  · exact Or.inl (Or.inl ⟨z, ⟨mem_univ _, hl, nW⟩, rfl⟩)
  · by_cases hmid : z.2 ≤ 23 / 5
    · exact Or.inl (Or.inr ⟨z, ⟨mem_univ _, by linarith, hmid⟩, rfl⟩)
    · exact Or.inr ⟨z, ⟨mem_univ _, by linarith, hu⟩, rfl⟩
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ} (e : ahQ g)
theorem wY5 (p : aoG e)
    (r : ℝ) (hr : -3 < r) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∀ x : aoG e, x ∈ dp8 e r →
      (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) x).IsInvertible := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  intro x hx
  rw [gFY e p r hr x hx]
  exact fU6 e hr x.property
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
structure byI : Prop where
  dpJ :
    ∀ (n : ℕ) (M : Type) [Qb M]
      [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
      [T2Space M] [SecondCountableTopology M] [CompactSpace M],
      a6O n M
  curvature : kD.{0}
  dEa :
    ∀ {T' T : ℝ} (H : axa 3 T' T),
      Nonempty (b17 H)
  eTv : b1b.{0} 3
  dno :
    ∀ (M : Type) [Qb M]
      [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
      [T2Space M] [SecondCountableTopology M] [Nonempty M]
      (I : mO) (F : bY 3 M I.domain),
      ∃ R : asF F.metric I,
        a0G R.aIM
  ev3 :
    ∀ (M : Type) [Qb M]
      [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
      [T2Space M] [SecondCountableTopology M]
      (I : mO) (F : bY 3 M I.domain)
      (Q : ℝ) (hQ : 0 < Q) (a : ℝ),
      Nonempty (bIN F Q hQ a)
  bkE :
    ∀ (M N : Type) [Qb M]
      [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
      [Qb N]
      [Qe (Qa ℝ (Fin 3)) N] [Qg (𝓡 3) ∞ N]
      [T3Space M] [Qi M] [Qp M]
      [T3Space N] [Qi N] [Qp N]
      (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
      (f : Diffeomorph (𝓡 3) (𝓡 3) M N ∞) (Q : ℝ), 0 < Q →
      ame g h f Q → aI5 g h f Q
  exponential :
    ∀ (X : Type) [Qb X] (time : X → ℝ)
      (I : mO) (G : wN 3 X time I),
      Nonempty (gzv G)
  d7W :
    ∀ (X : Type) [Qb X] (time : X → ℝ)
      (I : mO) (G : wN 3 X time I)
      (O : b1b.{0} 3),
      fh0 G O
  cnb_generalized : fNu.{0} 3
  iqf :
    ∀ {M : Type} [Qb M]
      [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
      [Qi M] [Qp M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [Ja M]
      (K : oz 3 M), gED K
  lKH : c1V.{0}
  iqg : ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
    eTw.{0} l8
structure esx : Prop where
  aPW : Nonempty k5
  existence : ∀ g₀ : k5,
    Nonempty (agj g₀)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped ENNReal BigOperators
universe u
namespace PoincareMT.ahq
theorem yJG
    (c d B : ℝ) (V₀ : ℝ≥0∞) (hMin : ℝ)
    (hc : 0 < c) (hd : 0 < d) (hV₀ : V₀ ≠ ⊤) (eTt : 0 < hMin) :
    ∃ N : ℕ, ∀ (F : kW.{u}) (b : ℝ),
      b ∈ F.vO → b ≤ B →
      (∀ t ∈ Icc 0 b, aUJ (F.connection t) t) →
      m7 (F.metric 0) univ ≤ V₀ →
      (∀ T ∈ F.lG ∩ Icc 0 b,
        F.parameters.delta T ≤ d ∧ hMin ≤ F.parameters.h T) →
      (∀ (T : ℝ) (hT : T ∈ F.lG), T ∈ Icc 0 b →
        ∀ [Nonempty (F.slice T).carrier],
          m7 (F.metric T) univ +
              ((F.event T hT).w6 : ℝ≥0∞) *
                ENNReal.ofReal (c * (F.parameters.h T ^ 3 / F.parameters.delta T)) ≤
            m7 (F.event T hT).ani univ) →
      ∀ S : Finset ℝ, (S : Set ℝ) ⊆ F.lG ∩ Icc 0 b →
        ∑ T ∈ S, cTW F T ≤ N := by
  let sigma := c * (hMin ^ 3 / d)
  have oO : 0 < sigma := mul_pos hc (div_pos (pow_pos eTt 3) hd)
  let w := Real.exp (-(6 * B)) * sigma
  have hw : 0 < w := mul_pos (Real.exp_pos _) oO
  obtain ⟨N, hN⟩ := exists_nat_ge (V₀.toReal / w)
  refine ⟨N, ?_⟩
  intro F b hb hbB aLl hvol jg bqZ S hS
  have jG (T : ℝ) (hT : T ∈ F.lG ∩ Icc 0 b) :
      sigma ≤ c * (F.parameters.h T ^ 3 / F.parameters.delta T) := by
    have hdelta := F.parameters.avI T hT.2.1
    have hh := (jg T hT).2
    have hp : hMin ^ 3 ≤ F.parameters.h T ^ 3 := pow_le_pow_left₀ eTt.le hh 3
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact div_le_div₀ (pow_nonneg (eTt.le.trans hh) 3) hp hdelta (jg T hT).1
  let loss := fun T => (cTW F T : ℝ≥0∞) * ENNReal.ofReal sigma
  have hsum := yJH F hb aLl loss (by
    intro T _hT bSz
    let := bSz
    simp only [loss, p6Y, Nat.cast_zero, zero_mul]) (by
    intro T hT hTI hNonempty
    let := hNonempty
    dsimp [loss]
    rw [p6Z F T hT]
    exact (add_le_add le_rfl
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (jG T ⟨hT, hTI⟩)))).trans
        (bqZ T hT hTI)) S hS
  have hbound : ((∑ T ∈ S, cTW F T : ℕ) : ℝ≥0∞) * ENNReal.ofReal w ≤ V₀ := by
    calc
      _ = ∑ T ∈ S, (cTW F T : ℝ≥0∞) * ENNReal.ofReal w := by
        rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ ∑ T ∈ S, ENNReal.ofReal (Real.exp (-(6 * T))) * loss T := by
        apply Finset.sum_le_sum
        intro T hTS
        have hTB := (hS hTS).2.2.trans hbB
        have hexp : Real.exp (-(6 * B)) ≤ Real.exp (-(6 * T)) :=
          Real.exp_le_exp.mpr (by linarith)
        calc
          _ = ENNReal.ofReal (Real.exp (-(6 * B))) * loss T := by
            rw [show w = Real.exp (-(6 * B)) * sigma from rfl,
              ENNReal.ofReal_mul (Real.exp_pos _).le]
            dsimp [loss]
            ac_rfl
          _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hexp) le_rfl
      _ ≤ V₀ := hsum.trans hvol
  have hreal := ENNReal.toReal_mono hV₀ hbound
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hw.le] at hreal
  exact_mod_cast (((le_div_iff₀ hw).mpr hreal).trans hN)
end PoincareMT.ahq
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.abq
variable {E : Type*} [Qf E] [Qn ℝ E]
theorem fEV
    {q : ℝ × E → E} {u : E → E} {t : ℝ} {v : E}
    (hq : Qu ℝ ∞ q (t, v))
    (hu : ∀ᶠ y in 𝓝 v, Qk (fun s => q (s, y)) (u y) t) (w : E) :
    Qk (fun s => fderiv ℝ (fun y => q (s, y)) v w)
      (fderiv ℝ u v w) t := by
  have hd := (hq.fderiv_right (m := 1)
    (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
  have hn : ∀ᶠ p in 𝓝 (t, v), Qv ℝ q p :=
    ((hq.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).eventually
      (by decide)).mono fun p hp => hp.differentiableAt one_ne_zero
  have hs := hd.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t v))
  have hl := hs.clm_apply (hasDerivAt_const t (0, w))
  simp only [ContinuousLinearMap.map_zero, add_zero] at hl
  have he : (fun s => fderiv ℝ (fun y => q (s, y)) v w) =ᶠ[𝓝 t]
      (fun s => fderiv ℝ q (s, v) (0, w)) := by
    have ht : Tendsto (fun s : ℝ => (s, v)) (𝓝 t) (𝓝 (t, v)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [ht.eventually hn] with s hs
    have h := hs.hasFDerivAt.comp v
      ((hasFDerivAt_const (c := s) v).prodMk (hasFDerivAt_id v))
    simpa [Function.comp_def] using congrArg (fun A : E →L[ℝ] E => A w) h.fderiv
  have oD := hd.hasFDerivAt.comp v
    ((hasFDerivAt_const (c := t) v).prodMk (hasFDerivAt_id v))
  have hr := oD.clm_apply (hasFDerivAt_const (c := (1, (0 : E))) v)
  have he' : u =ᶠ[𝓝 v] (fun y => fderiv ℝ q (t, y) (1, 0)) := by
    have hv : Tendsto (fun y : E => (t, y)) (𝓝 v) (𝓝 (t, v)) :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hv.eventually hn, hu] with y hy huy
    have h := hy.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    exact huy.unique h
  have hr' := congrArg (fun A : E →L[ℝ] E => A w)
    (hr.congr_of_eventuallyEq he').fderiv
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply,
    ContinuousLinearMap.map_zero, zero_add,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply] at hr'
  have hsym := hq.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
    (1, 0) (0, w)
  apply (hl.congr_of_eventuallyEq he).congr_deriv
  simpa only [Function.comp_def] using hsym.trans hr'.symm
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.abq
variable {E : Type*} [Qf E] [Qn ℝ E]
private def nZf
    (A : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  let flipL := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toLinearIsometry.toContinuousLinearMap
  (2⁻¹ : ℝ) • (A + (flipL.comp A).flip - flipL.comp A.flip)
def aaZ (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (B x).inverse).comp
    (nZf (fderiv ℝ B x))
@[simp] theorem cem
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x u v : E) :
    aaZ B x u v = ajp B x u v := rfl
theorem aOg [CompleteSpace E]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hB : Qu ℝ ∞ B x) (hinv : (B x).IsInvertible) :
    Qu ℝ ∞ (aaZ B) x := by
  have hi : Qu ℝ ∞ (fun y => (B y).inverse) x :=
    hinv.contDiffAt_map_inverse.comp x hB
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ B) x := hB.fderiv_right (by simp)
  have hf : Qq ℝ ∞ (fun A : E →L[ℝ] E →L[ℝ] ℝ => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).contDiff
  have hf' : Qq ℝ ∞ (fun A : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).contDiff
  unfold aaZ nZf
  fun_prop
private theorem dya
    {F : Type*} [Qf F] [Qn ℝ F]
    {A : E → E →L[ℝ] E →L[ℝ] F} {x : E}
    (hA : Qv ℝ A x) (a u v : E) :
    fderiv ℝ (fun y => A y u v) x a = fderiv ℝ A x a u v := by
  have h := (hA.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).clm_apply
    (hasFDerivAt_const v x)
  rw [h.fderiv]
  simp
theorem cqW
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hB : Qv ℝ B x)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ u v, B y u v = B y v u) (u v : E) :
    aaZ B x u v = aaZ B x v u := by
  have hD (a b c : E) : fderiv ℝ B x a b c = fderiv ℝ B x a c b := by
    rw [← dya hB, ← dya hB]
    have heq : (fun y => B y b c) =ᶠ[𝓝 x] (fun y => B y c b) :=
      hsymm.mono fun y hy => hy b c
    exact congrArg (fun L : E →L[ℝ] ℝ => L a)
      heq.fderiv_eq
  change (B x).inverse (asL (fderiv ℝ B x) u v) =
    (B x).inverse (asL (fderiv ℝ B x) v u)
  congr 1
  ext w
  simp only [asL, smul_apply,
    add_apply, sub_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hD v w u, hD w u v, hD u v w]
  ring
theorem dxM
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hA : Qv ℝ (aaZ B) x) (u v w : E) :
    be2 B x u v w =
      ah8.aWd (aaZ B) x u v w := by
  have happ (a b c : E) :
      fderiv ℝ (fun y => ajp B y b c) x a =
        fderiv ℝ (aaZ B) x a b c :=
    dya hA a b c
  simp only [be2, ah8.aWd,
    cem, happ]
  abel
end PoincareMT.abq
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.abq
variable {E : Type*} [Qf E] [Qn ℝ E]
theorem crq.sZC
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {S I : Set ℝ}
    (hS : IsOpen S) (hI : IsOpen I) (Γ : crq B S I)
    (A : E → E →L[ℝ] E →L[ℝ] E)
    (hA : ∀ p ∈ S ×ˢ I, Qu ℝ ∞ A (Γ.phase p).1)
    (hsymm : ∀ p ∈ S ×ˢ I, ∀ a b, A (Γ.phase p).1 a b = A (Γ.phase p).1 b a)
    (heq : ∀ x a b, A x a b = ajp B x a b) :
    ∀ t ∈ I,
      dkC B (fun τ => (Γ.phase (0, τ)).1)
        (dkC B
          (fun τ => (Γ.phase (0, τ)).1) (aTj Γ) ·) t +
        ah8.aWd A (Γ.phase (0, t)).1
          (aTj Γ t) (Γ.phase (0, t)).2 (Γ.phase (0, t)).2 = 0 := by
  let u : ℝ × ℝ → E := fun p => (Γ.phase p).1
  let V : ℝ × ℝ → E := fun p => (Γ.phase p).2
  let ds : ℝ × ℝ := (1, 0)
  let dt : ℝ × ℝ := (0, 1)
  let T : ℝ × ℝ → E := fun p => fderiv ℝ u p dt
  let J : ℝ × ℝ → E := fun p => fderiv ℝ u p ds
  let c : ℝ → ℝ × ℝ := fun t => (0, t)
  have hu {p} (hp : p ∈ S ×ˢ I) : Qu ℝ ∞ u p :=
    (Γ.smooth.contDiffAt ((hS.prod hI).mem_nhds hp)).fst
  have hV {p} (hp : p ∈ S ×ˢ I) : Qu ℝ ∞ V p :=
    (Γ.smooth.contDiffAt ((hS.prod hI).mem_nhds hp)).snd
  have hJ {p} (hp : p ∈ S ×ˢ I) : Qu ℝ ∞ J p :=
    ((hu hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hc (t : ℝ) : Qk c dt t :=
    (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)
  have hT {p} (hp : p ∈ S ×ˢ I) : T p = V p := by
    have aak : Qk (fun t => (p.1, t)) dt p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h := ((hu hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2 aak
    exact h.unique (Γ.geodesic p.1 hp.1 p.2 hp.2).fst
  have beR {p} (hp : p ∈ S ×ˢ I) :
      ah8.aco A u T dt p = 0 := by
    have hev : T =ᶠ[𝓝 p] V := by
      filter_upwards [(hS.prod hI).mem_nhds hp] with q hq
      exact hT hq
    rw [ah8.b4D A u hev dt]
    have aak : Qk (fun t => (p.1, t)) dt p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h := ((hV hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2 aak
    have he := h.unique (Γ.geodesic p.1 hp.1 p.2 hp.2).snd
    change fderiv ℝ V p dt = -ajp B (u p) (V p) (V p) at he
    change fderiv ℝ V p dt + A (u p) (T p) (V p) = 0
    rw [he, hT hp, heq, neg_add_cancel]
  have nZh {t} (ht : t ∈ I) : J (c t) = aTj Γ t := by
    have aak : Qk (fun s => (s, t)) ds 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t)
    have hd := ((hu ⟨Γ.aKG, ht⟩).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 aak
    symm
    simpa only [aTj, fderiv_eq_smul_deriv, one_smul, u, c, J,
      Function.comp_def] using hd.deriv
  intro t ht
  have hp : c t ∈ S ×ˢ I := ⟨Γ.aKG, ht⟩
  have hu3 : Qu ℝ 3 u (c t) := by
    exact (hu hp).of_le
      (WithTop.coe_le_coe.2 (show (3 : ℕ∞) ≤ (⊤ : ℕ∞) by exact le_top))
  have hcomm := ah8.nYY
    (u := u) (Γ := A) (p := c t)
    hu3
    ((hA (c t) hp).differentiableAt (by simp))
    (show ∀ᶠ p in 𝓝 (c t), ∀ a b, A (u p) a b = A (u p) b a from
      Filter.Eventually.mono ((hS.prod hI).mem_nhds hp) fun p hp => hsymm p hp)
    (show ∀ᶠ p in 𝓝 (c t), ah8.aco A u T dt p = 0 from
      Filter.Eventually.mono ((hS.prod hI).mem_nhds hp) fun _ hp => beR hp)
    (ds := ds) (dt := dt)
  let W := ah8.aco A u J dt
  have hW {p} (hp : p ∈ S ×ˢ I) : Qu ℝ ∞ W p :=
    ah8.dxL (u := u) (V := J)
      (hA p hp) (hu hp) (hJ hp) dt
  have arT {r} (hr : r ∈ I) : W (c r) =
      dkC B (fun τ => (Γ.phase (0, τ)).1)
        (aTj Γ) r := by
    have hpr : c r ∈ S ×ˢ I := ⟨Γ.aKG, hr⟩
    have h := ah8.hhP A
      ((hu hpr).differentiableAt (by simp)) ((hJ hpr).differentiableAt (by simp)) (hc r)
    have ae3 : J ∘ c =ᶠ[𝓝 r] aTj Γ :=
      Filter.Eventually.mono (hI.mem_nhds hr) fun s hs => nZh hs
    rw [ah8.b4D A (u ∘ c) ae3 1] at h
    change ah8.aco A u J dt (c r) =
      dkC B (fun τ => (Γ.phase (0, τ)).1)
        (aTj Γ) r
    simpa only [ah8.aco, dkC,
      W, u, c, Function.comp_def, heq] using h.symm
  have o9 := ah8.hhP A
    ((hu hp).differentiableAt (by simp)) ((hW hp).differentiableAt (by simp)) (hc t)
  have sZD : W ∘ c =ᶠ[𝓝 t]
      (dkC B (fun τ => (Γ.phase (0, τ)).1) (aTj Γ) ·) :=
    Filter.Eventually.mono (hI.mem_nhds ht) fun s hs => arT hs
  rw [ah8.b4D A (u ∘ c) sZD 1] at o9
  have hout : ah8.aco A u W dt (c t) =
      dkC B (fun τ => (Γ.phase (0, τ)).1)
        (dkC B
          (fun τ => (Γ.phase (0, τ)).1) (aTj Γ) ·) t := by
    change ah8.aco A u W dt (c t) =
      dkC B (fun τ => (Γ.phase (0, τ)).1)
        (dkC B
          (fun τ => (Γ.phase (0, τ)).1) (aTj Γ) ·) t
    simpa only [ah8.aco, dkC,
      W, u, c, Function.comp_def, heq] using o9.symm
  change ah8.aco A u W dt (c t) +
    ah8.aWd A (u (c t)) (J (c t)) (T (c t)) (T (c t)) = 0 at hcomm
  rw [hout, nZh ht, hT hp] at hcomm
  exact hcomm
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.atf
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
lemma jjW (D : aO g)
    (f : Qa ℝ (Fin n) → ℝ) (x : Qa ℝ (Fin n))
    {B : ℝ} (hB : 0 ≤ B)
    (j4 : ∀ v : Qa ℝ (Fin n), g.inner x v v ≤ B * ‖v‖ ^ 2) :
    ‖fderiv ℝ f x‖ ^ 2 ≤ B * g.inner x (D.gradient f x) (D.gradient f x) := by
  have hgn : 0 ≤ g.cV x (D.gradient f x) := Real.sqrt_nonneg _
  have hn (v : Qa ℝ (Fin n)) :
      g.cV x v ≤ Real.sqrt B * ‖v‖ := by
    have h := Real.sqrt_le_sqrt (j4 v)
    simpa only [RiemannianMetric.cV, Real.sqrt_mul hB,
      Real.sqrt_sq (norm_nonneg v)] using h
  have hop : ‖fderiv ℝ f x‖ ≤ g.cV x (D.gradient f x) * Real.sqrt B := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hgn (Real.sqrt_nonneg B))
    intro v
    have h := D.b4x f x v
    have heq : mvfderiv (𝓡 n) f x v = fderiv ℝ f x v := by
      simp [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
      rfl
    rw [heq] at h
    rw [Real.norm_eq_abs]
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left (hn v) hgn])
  have hpos : 0 ≤ g.inner x (D.gradient f x) (D.gradient f x) := by
    by_cases hz : D.gradient f x = 0
    · simp [hz]
    · exact (g.pos x _ hz).le
  have hs := (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg hgn (Real.sqrt_nonneg B))).mpr hop
  simpa only [mul_pow, RiemannianMetric.cV, Real.sq_sqrt hpos,
    Real.sq_sqrt hB, mul_comm] using hs
open aO.Dirichlet
lemma kOT (D : aO g)
    (f : Qa ℝ (Fin n) → ℝ) (x : Qa ℝ (Fin n))
    {a : ℝ} (ha : 0 < a)
    (jG : ∀ v : Qa ℝ (Fin n), a * ‖v‖ ^ 2 ≤ g.inner x v v) :
    g.inner x (D.gradient f x) (D.gradient f x) ≤ ‖fderiv ℝ f x‖ ^ 2 / a := by
  let z : Qa ℝ (Fin n) := D.gradient f x
  have ays : g.inner x z z = fderiv ℝ f x z := by
    rw [show g.inner x z z = mvfderiv (𝓡 n) f x z from D.aha f x z]
    simp [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
    rfl
  have hbound : g.inner x z z ≤ ‖fderiv ℝ f x‖ * ‖z‖ := by
    rw [ays]
    exact (le_abs_self _).trans ((fderiv ℝ f x).le_opNorm z)
  have hzn : ‖z‖ ≤ ‖fderiv ℝ f x‖ / a := by
    by_cases hz : z = 0
    · simp only [hz, norm_zero]
      positivity
    · have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
      apply (le_div_iff₀ ha).mpr
      have h := (jG z).trans hbound
      nlinarith
  calc
    _ ≤ ‖fderiv ℝ f x‖ * ‖z‖ := hbound
    _ ≤ ‖fderiv ℝ f x‖ * (‖fderiv ℝ f x‖ / a) :=
      mul_le_mul_of_nonneg_left hzn (norm_nonneg _)
    _ = _ := by ring
theorem nZS (D : aO g)
    {R a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hell : ∀ x ∈ Metric.ball 0 R, ∀ v : Qa ℝ (Fin n),
      a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
        g.jd x v v ≤ b * ‖v‖ ^ 2)
    {q : Qa ℝ (Fin n) → ℝ} (hq : Qq ℝ ∞ q)
    (hqc : Qt q) (hqs : tsupport q ⊆ Metric.ball 0 R) :
    (∫ x, ‖fderiv ℝ q x‖ ^ 2) ≤ (b / Real.sqrt (a ^ n)) *
      ∫ x, g.inner x (D.gradient q x) (D.gradient q x) ∂g.e6 := by
  let E := Qa ℝ (Fin n)
  let e := OpenPartialHomeomorph.refl E
  let ρ := g.zR id
  let G : E → ℝ := fun x => g.inner x (D.gradient q x) (D.gradient q x)
  have hc : 0 < Real.sqrt (a ^ n) := Real.sqrt_pos.mpr (pow_pos ha n)
  have hρ (x : E) : Qu ℝ ∞ ρ x ∧ 0 < ρ x :=
    g.aFq contMDiffAt_id (by simpa using Function.injective_id)
  have hG : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ G := D.bBL
    (contMDiff_iff_contDiff.mpr hq) (contMDiff_iff_contDiff.mpr hq)
  have hGn (x : E) : 0 ≤ G x := by
    by_cases hz : D.gradient q x = 0
    · simp [G, hz]
    · exact (g.pos x _ hz).le
  have hGc : Qt G := D.cXZ hqc q
  have hGi : Integrable (fun x => G x * ρ x) volume :=
    (hG.continuous.mul (continuous_iff_continuousAt.mpr fun x =>
      (hρ x).1.continuousAt)).integrable_of_hasCompactSupport hGc.mul_right
  have hpull : azX e G = G := by
    funext x
    simp [azX, e]
    rfl
  have hint : (∫ x, G x ∂g.e6) = ∫ x, G x * ρ x := by
    simpa only [hpull, show (e : E → E) = id from rfl] using
      fFm (g := g) e contMDiffOn_id contMDiffOn_id
        hG.continuous (by simp [e])
  have hpoint (x : E) : Real.sqrt (a ^ n) * ‖fderiv ℝ q x‖ ^ 2 ≤ b * (G x * ρ x) := by
    by_cases hx : x ∈ Metric.ball 0 R
    · have hder := jjW D q x hb (fun v => (hell x hx v).2)
      have hl := (g.fDX x ha (hell x hx)).1
      change Real.sqrt (a ^ n) ≤ ρ x at hl
      change ‖fderiv ℝ q x‖ ^ 2 ≤ b * G x at hder
      nlinarith [mul_le_mul_of_nonneg_left hder hc.le,
        mul_le_mul_of_nonneg_left hl (mul_nonneg hb (hGn x))]
    · have hz : fderiv ℝ q x = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht => hx (hqs (tsupport_fderiv_subset ℝ ht)))
      rw [hz, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg hb (mul_nonneg (hGn x) (hρ x).2.le)
  have h := integral_mono_of_nonneg
    (Eventually.of_forall fun x => mul_nonneg hc.le (sq_nonneg _))
    (hGi.const_mul b) (Eventually.of_forall hpoint)
  rw [integral_const_mul, integral_const_mul, ← hint] at h
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using h)
lemma sZ9 [NeZero n] (D : aO g)
    {R B c d : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hc : 0 < c) (hd : 0 ≤ d)
    (j4 : ∀ x ∈ Metric.ball 0 R, ∀ v : Qa ℝ (Fin n),
      g.inner x v v ≤ B * ‖v‖ ^ 2)
    (hdensity : ∀ x ∈ Metric.ball 0 R,
      c ≤ g.zR id x ∧ g.zR id x ≤ d)
    (f : aep D (Metric.ball 0 R)) :
    ‖aEN D (Metric.ball 0 R) f‖ ^ 2 ≤ (d * (2 * R) ^ 2 * B / c) *
      ∫ x, g.inner x (D.gradient f x) (D.gradient f x) ∂g.e6 := by
  let E := Qa ℝ (Fin n)
  let e := OpenPartialHomeomorph.refl E
  let ρ := g.zR id
  have heq : (e : E → E) = id := rfl
  have hρ (x : E) : Qu ℝ ∞ ρ x ∧ 0 < ρ x :=
    g.aFq contMDiffAt_id (by simpa using Function.injective_id)
  have hρc : Qz ρ := continuous_iff_continuousAt.mpr (fun x => (hρ x).1.continuousAt)
  have hpull (f : E → ℝ) : azX e f = f := by
    funext x
    simp [azX, e]
    rfl
  have hint (f : E → ℝ) (hf : Qz f) :
      (∫ x, f x ∂g.e6) = ∫ x, f x * ρ x := by
    simpa only [hpull, heq] using fFm (g := g) e
      contMDiffOn_id contMDiffOn_id hf (by simp [e])
  have hf : Qq ℝ ∞ (f : E → ℝ) := contMDiff_iff_contDiff.mp f.smooth
  let G : E → ℝ := fun x => g.inner x (D.gradient f x) (D.gradient f x)
  have hG : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ G := D.bBL f.smooth f.smooth
  have hGc : Qt G := D.cXZ f.hasCompactSupport f
  have hGn (x : E) : 0 ≤ G x := by
    by_cases hz : D.gradient f x = 0
    · simp [G, hz]
    · exact (g.pos x _ hz).le
  have hGi : Integrable (fun x => G x * ρ x) volume :=
    (hG.continuous.mul hρc).integrable_of_hasCompactSupport hGc.mul_right
  have hfi : Integrable (fun x => f x ^ 2) volume :=
    (hf.continuous.pow 2).integrable_of_hasCompactSupport
      (by simpa only [pow_two] using
        (f.hasCompactSupport.mul_right : Qt (fun x => f x * f x)))
  have hpoint (x : E) : c * ‖fderiv ℝ (f : E → ℝ) x‖ ^ 2 ≤ B * (G x * ρ x) := by
    by_cases hx : x ∈ Metric.ball 0 R
    · have hder := jjW D f x hB (j4 x hx)
      have hl := (hdensity x hx).1
      change c ≤ ρ x at hl
      change ‖fderiv ℝ (f : E → ℝ) x‖ ^ 2 ≤ B * G x at hder
      nlinarith [mul_le_mul_of_nonneg_left hder hc.le,
        mul_le_mul_of_nonneg_left hl (mul_nonneg hB (hGn x))]
    · have hz : fderiv ℝ (f : E → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport
          (fun ht => hx (f.support_subset (tsupport_fderiv_subset ℝ ht)))
      rw [hz, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg hB (mul_nonneg (hGn x) (hρ x).2.le)
  have oR := integral_mono_of_nonneg
    (Eventually.of_forall fun x => mul_nonneg hc.le (sq_nonneg _))
    (hGi.const_mul B) (Eventually.of_forall hpoint)
  rw [integral_const_mul, integral_const_mul, ← hint G hG.continuous] at oR
  have ckC : (∫ x, ‖fderiv ℝ (f : E → ℝ) x‖ ^ 2) ≤
      B / c * ∫ x, G x ∂g.e6 := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using oR)
  have hvol : (∫ x, f x ^ 2 ∂g.e6) ≤ d * ∫ x, f x ^ 2 := by
    rw [hint (fun x => f x ^ 2) (by fun_prop)]
    have ckH (x : E) : f x ^ 2 * ρ x ≤ d * f x ^ 2 := by
      by_cases hx : x ∈ Metric.ball 0 R
      · have hu := (hdensity x hx).2
        change ρ x ≤ d at hu
        nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (f x))]
      · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (f.support_subset ht))
        simp [hz]
    simpa only [integral_const_mul] using integral_mono_of_nonneg
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hρ x).2.le)
      (hfi.const_mul d) (Eventually.of_forall ckH)
  have hp := nZK hR hf f.hasCompactSupport
    ((subset_tsupport (f : E → ℝ)).trans f.support_subset)
  calc
    ‖aEN D (Metric.ball 0 R) f‖ ^ 2 = ∫ x, f x ^ 2 ∂g.e6 := by
      rw [← real_inner_self_eq_norm_sq, d3v]
      simp only [pow_two]
    _ ≤ d * ∫ x, f x ^ 2 := hvol
    _ ≤ d * ((2 * R) ^ 2 * ∫ x, ‖fderiv ℝ (f : E → ℝ) x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hp hd
    _ ≤ d * ((2 * R) ^ 2 * (B / c * ∫ x, G x ∂g.e6)) := by
      gcongr
    _ = _ := by dsimp [G]; ring
theorem nT3 [NeZero n] (D : aO g)
    {R a b : ℝ} (hR : 0 < R) (ha : 0 < a) (hb : 0 ≤ b)
    (hell : ∀ x ∈ Metric.ball 0 R, ∀ v : Qa ℝ (Fin n),
      a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
        g.jd x v v ≤ b * ‖v‖ ^ 2) :
    ckw D (Metric.ball 0 R)
      (Real.sqrt (b ^ n) * (2 * R) ^ 2 * b / Real.sqrt (a ^ n)) := by
  intro f
  exact sZ9 D hR hb (Real.sqrt_pos.mpr (pow_pos ha n))
    (Real.sqrt_nonneg _) (fun x hx v => (hell x hx v).2)
    (fun x hx => g.fDX x ha (hell x hx)) f
end PoincareMT.atf
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set MeasureTheory UniformSpace
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qi M] [Qp M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
def jj2 (D : aO g) (Ω : Set M) :
    Lp ℝ 2 g.e6 →L[ℝ] (aeI D Ω →L[ℝ] ℝ) :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ _) (toL2 D Ω)
@[simp] theorem s1g (f : Lp ℝ 2 g.e6) (v : aeI D Ω) :
    jj2 D Ω f v = ⟪f, toL2 D Ω v⟫_ℝ := rfl
def c8a (D : aO g) (Ω : Set M) {P : ℝ}
    (hP0 : 0 ≤ P) (hP : ckw D Ω P) :
    Lp ℝ 2 g.e6 →L[ℝ] aeI D Ω :=
  (fD4 D Ω hP0 hP).comp (jj2 D Ω)
theorem nZ4 {P : ℝ} (hP0 : 0 ≤ P) (hP : ckw D Ω P)
    (f : Lp ℝ 2 g.e6) (v : aeI D Ω) :
    aIA D Ω (c8a D Ω hP0 hP f) v = ⟪f, toL2 D Ω v⟫_ℝ :=
  jhB hP0 hP (jj2 D Ω f) v
theorem kO0 (F : Lp ℝ 2 g.e6) (f : aep D Ω) :
    ⟪F, f.bSc⟫_ℝ = ∫ x, F x * D.laplacian f x ∂g.e6 := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.s1h] with x hx
  change inner ℝ (F x) (f.bSc x) = F x * D.laplacian f x
  rw [show f.bSc x = D.laplacian f x from hx]
  simp [mul_comm]
theorem nZ6 {Ω' : Set M}
    (q : aep D Ω') (f : aep D Ω) :
    ⟪aEN D Ω' q, f.bSc⟫_ℝ =
      ∫ x, q x * D.laplacian f x ∂g.e6 := by
  rw [kO0]
  apply integral_congr_ae
  filter_upwards [q.memLp.coeFn_toLp] with x hx
  rw [show (aEN D Ω' q) x = q x from hx]
theorem kO6 [Qy M]
    (w : aeI D Ω) (f : aep D Ω) :
    aIA D Ω w (f : aeI D Ω) = -⟪toL2 D Ω w, f.bSc⟫_ℝ := by
  rw [gou, s1i, toL2_coe,
    aep.bSc, inner_sub_right]
  ring
theorem s1j [Qy M] {P : ℝ}
    (hP0 : 0 ≤ P) (hP : ckw D Ω P)
    (F : Lp ℝ 2 g.e6) (f : aep D Ω) :
    ⟪toL2 D Ω (c8a D Ω hP0 hP F), f.bSc⟫_ℝ =
      -⟪F, aEN D Ω f⟫_ℝ := by
  have h := nZ4 hP0 hP F (f : aeI D Ω)
  rw [kO6, toL2_coe] at h
  linarith
def gos (q : Lp ℝ 2 g.e6) (w : aeI D Ω) : Prop :=
  ∀ f : aep D Ω, ⟪q + toL2 D Ω w, f.bSc⟫_ℝ = 0
theorem nZ7 [Qy M] {Ω' : Set M}
    (q : aep D Ω') (f : aep D Ω) :
    ⟪q.bSc, aEN D Ω f⟫_ℝ =
      ⟪aEN D Ω' q, f.bSc⟫_ℝ := by
  rw [real_inner_comm, nZ6, nZ6]
  exact D.s1k f.smooth q.smooth f.hasCompactSupport q.hasCompactSupport
theorem jjX [Qy M] {P : ℝ}
    (hP0 : 0 ≤ P) (hP : ckw D Ω P) {Ω' : Set M}
    (q : aep D Ω') :
    gos (aEN D Ω' q)
      (c8a D Ω hP0 hP q.bSc) := by
  intro f
  rw [inner_add_left, s1j, nZ7]
  ring
theorem s0g [Qy M] {P : ℝ}
    (hP0 : 0 ≤ P) (hP : ckw D Ω P) {Ω' : Set M}
    (q : aep D Ω') :
    ∃! w : aeI D Ω, gos (aEN D Ω' q) w := by
  refine ⟨c8a D Ω hP0 hP q.bSc,
    jjX hP0 hP q, ?_⟩
  intro w hw
  apply s1b hP0 hP (jj2 D Ω q.bSc) w
  intro f
  have h := hw f
  rw [inner_add_left] at h
  rw [kO6, s1g, toL2_coe,
    nZ7]
  linarith
theorem s1l {Ω' : Set M}
    (q : aep D Ω') (w : aeI D Ω) (f : aep D Ω) :
    ⟪aEN D Ω' q + toL2 D Ω w, f.bSc⟫_ℝ =
      ∫ x, (q x + (toL2 D Ω w) x) * D.laplacian f x ∂g.e6 := by
  rw [kO0]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (aEN D Ω' q) (toL2 D Ω w),
    q.memLp.coeFn_toLp] with x hadd hq
  rw [hadd, Pi.add_apply, show (aEN D Ω' q) x = q x from hq]
theorem nZT {Ω' : Set M}
    (q : aep D Ω') (w : aeI D Ω) :
    gos (aEN D Ω' q) w ↔
      ∀ f : aep D Ω,
        (∫ x, (q x + (toL2 D Ω w) x) * D.laplacian f x ∂g.e6) = 0 := by
  unfold gos
  simp only [s1l]
end PoincareMT.aO.Dirichlet
namespace PoincareMT.atf
open aO.Dirichlet
end PoincareMT.atf
end
end
section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
theorem nYl
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p : M) :
    let E := EuclideanSpace ℝ (Fin n)
    let c := extChartAt (𝓡 n) p
    let B := g.c7 c.symm
    ∃ e : OpenPartialHomeomorph E M,
      (0 : E) ∈ e.source ∧ e 0 = p ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      HasFDerivAt (fun v => c (e v)) (ContinuousLinearMap.id ℝ E) 0 ∧
      ∃ Γ : E × ℝ → E × E,
        ContDiffOn ℝ ∞ Γ (e.source ×ˢ Ioo (-2 : ℝ) 2) ∧
        ∀ v ∈ e.source,
          Γ (v, 0) = (c p, v) ∧ c.symm (Γ (v, 1)).1 = e v ∧
          g.edist p (e v) ≤ ENNReal.ofReal (Real.sqrt (B (c p) v v)) ∧
          ∀ t ∈ Ioo (-2 : ℝ) 2,
            (Γ (v, t)).1 ∈ c.target ∧
            HasDerivAt (fun s => Γ (v, s)) (aMY B (Γ (v, t))) t ∧
            B (Γ (v, t)).1 (Γ (v, t)).2 (Γ (v, t)).2 = B (c p) v v := by
  let E := EuclideanSpace ℝ (Fin n)
  let c := extChartAt (𝓡 n) p
  let B := g.c7 c.symm
  have hU : IsOpen c.target := isOpen_extChartAt_target (I := 𝓡 n) p
  have hB : ContDiffOn ℝ ∞ B c.target := g.apf p
  obtain ⟨f, hzero, hfzero, htarget, hf, hfinv, hfd, Γ, hΓ, aak⟩ :=
    abq.sXx hU hB
      (fun y hy => g.aDh p hy)
      (fun y _ u v => g.symm _ _ _) (mem_extChartAt_target p)
  let e : OpenPartialHomeomorph E M := f.trans (chartAt E p).symm
  have hsource : e.source = f.source := by
    ext v
    constructor
    · exact fun hv => hv.1
    · intro hv
      refine ⟨hv, ?_⟩
      simpa [c, extChartAt_target] using htarget (f.map_source hv)
  have gn4 : ∀ v, e v = c.symm (f v) := fun _ => rfl
  have as4 : e 0 = p := by
    rw [gn4, hfzero]
    exact c.left_inv (mem_extChartAt_source p)
  have dkA : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source := by
    change ContMDiffOn (𝓡 n) (𝓡 n) ∞ (c.symm ∘ f) e.source
    rw [hsource]
    exact (contMDiffOn_extChartAt_symm p).comp
      (contMDiffOn_iff_contDiffOn.mpr hf) (fun v hv => htarget (f.map_source hv))
  have eJd : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target := by
    change ContMDiffOn (𝓡 n) (𝓡 n) ∞ (f.symm ∘ c) e.target
    apply (contMDiffOn_iff_contDiffOn.mpr hfinv).comp
      ((contMDiffOn_extChartAt (I := 𝓡 n) (x := p)).mono (fun y hy => hy.1))
    exact fun y hy => hy.2
  have jU : (fun v => c (e v)) =ᶠ[𝓝 0] f := by
    filter_upwards [f.open_source.mem_nhds hzero] with v hv
    exact c.right_inv (htarget (f.map_source hv))
  refine ⟨e, hsource.symm ▸ hzero, as4, dkA, eJd,
    hfd.congr_of_eventuallyEq jU, Γ, hsource.symm ▸ hΓ, ?_⟩
  intro v hv
  have hvf : v ∈ f.source := hsource ▸ hv
  have hcv := aak v hvf
  have zQ : ∀ t ∈ Ioo (-2 : ℝ) 2,
      B (Γ (v, t)).1 (Γ (v, t)).2 (Γ (v, t)).2 = B (c p) v v := by
    have hd : ∀ s ∈ Ioo (-2 : ℝ) 2,
        HasDerivAt (fun r => B (Γ (v, r)).1 (Γ (v, r)).2 (Γ (v, r)).2) 0 s := by
      intro s hs
      have hsU := (hcv.2.2 s hs).1
      exact gn1
        ((hB _ hsU).contDiffAt (hU.mem_nhds hsU) |>.differentiableAt (by simp))
        (g.aDh p hsU) (fun u w => g.symm _ _ _)
        (hcv.2.2 s hs).2.fst (hcv.2.2 s hs).2.snd
    intro t ht
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero
      (convex_Ioo (-2 : ℝ) 2).isPreconnected
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) ht (by norm_num : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2)
    simpa only [hcv.1] using hconst
  refine ⟨hcv.1, by rw [hcv.2.1, gn4], ?_,
    fun t ht => ⟨(hcv.2.2 t ht).1, (hcv.2.2 t ht).2, zQ t ht⟩⟩
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-2 : ℝ) 2 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hq : ContDiffOn ℝ 1 (fun t => (Γ (v, t)).1) (Icc (0 : ℝ) 1) :=
    (hΓ.fst.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun t ht => ⟨hvf, hI ht⟩)).of_le (by simp)
  have hdist := g.sXy p (a := 0) (b := 1) (by norm_num)
    (fun t ht => (hcv.2.2 t (hI ht)).1) hq
    (fun t ht => (hcv.2.2 t (hI ht)).2.fst) (fun t ht => zQ t (hI ht))
  have hcp : (extChartAt (𝓡 n) p).symm ((extChartAt (𝓡 n) p) p) = p :=
    (extChartAt (𝓡 n) p).left_inv (mem_extChartAt_source p)
  simpa only [hcv.1, hcv.2.1, gn4, hcp,
    sub_zero, ENNReal.ofReal_one, mul_one] using hdist
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace Topology Bundle
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qi M] [Qp M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
omit [Qi M] [Qp M] [T3Space M] in
theorem kKQ
    (e : Qj (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (f : aep D Ω) {x : Qa ℝ (Fin n)} (hx : x ∈ e.source)
    (v : Qa ℝ (Fin n)) :
    fderiv ℝ (fun y => f (e y)) x v =
      g.inner (e x) (D.gradient f (e x)) (mfderiv (𝓡 n) (𝓡 n) e x v) := by
  rw [D.aha]
  have h := mvfderiv_comp x ((f.smooth (e x)).mdifferentiableAt (by simp))
    ((he.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
  have h' := congrArg (fun L => L v) h
  simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace,
    ContinuousLinearMap.comp_apply] at h'
  convert! h' using 1
omit [Qi M] [Qp M] [T3Space M] in
theorem sIM
    (e : Qj (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (f : aep D Ω) {x : Qa ℝ (Fin n)} (hx : x ∈ e.source)
    (v : Qa ℝ (Fin n)) :
    (fderiv ℝ (fun y => f (e y)) x v) ^ 2 ≤
      g.inner (e x) (D.gradient f (e x)) (D.gradient f (e x)) *
        (g.c7 e x v v) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [kKQ e he f hx v, pow_two]
  exact real_inner_mul_inner_self_le (D.gradient f (e x)) (mfderiv (𝓡 n) (𝓡 n) e x v)
omit [Qi M] [Qp M] [T3Space M] in
theorem sIN
    (e : Qj (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qm K) (hKs : K ⊆ e.source)
    (v : Qa ℝ (Fin n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : aep D Ω), ∀ x ∈ K,
      (fderiv ℝ (fun y => f (e y)) x v) ^ 2 ≤
        C * (g.inner (e x) (D.gradient f (e x)) (D.gradient f (e x)) *
          g.zR e x) := by
  obtain hKe | hKne := K.eq_empty_or_nonempty
  · exact ⟨1, zero_lt_one, by simp [hKe]⟩
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ (x) (hx : x ∈ K) := g.aFq
    (he.contMDiffAt (e.open_source.mem_nhds (hKs hx))) (hD.mfderiv_injective (hKs hx))
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hKne
    (fun y hy => (hρ y hy).1.continuousAt.continuousWithinAt)
  have hcoeff : Qr (fun y => g.c7 e y v v) K :=
    fun y hy => ((g.aii
      (he.contMDiffAt (e.open_source.mem_nhds (hKs hy)))).clm_apply
        contDiffAt_const |>.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcoeff
  let c := g.zR e a
  have hc : 0 < c := (hρ a ha).2
  let b := max B 1
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨b / c, div_pos hb hc, ?_⟩
  intro f x hx
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hE : 0 ≤ g.inner (e x) (D.gradient f (e x)) (D.gradient f (e x)) := by
    exact real_inner_self_nonneg (x := D.gradient f (e x))
  have hcoef : g.c7 e x v v ≤ b := by
    calc
      _ ≤ ‖g.c7 e x v v‖ := le_abs_self _
      _ ≤ b := (hB x hx).trans (le_max_left _ _)
  have hbc : b ≤ (b / c) * g.zR e x := by
    calc
      b = (b / c) * c := (div_mul_cancel₀ b hc.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmin hx) (div_pos hb hc).le
  calc
    _ ≤ _ := sIM e he f (hKs hx) v
    _ ≤ g.inner (e x) (D.gradient f (e x)) (D.gradient f (e x)) * b :=
      mul_le_mul_of_nonneg_left hcoef hE
    _ ≤ g.inner (e x) (D.gradient f (e x)) (D.gradient f (e x)) *
        ((b / c) * g.zR e x) :=
      mul_le_mul_of_nonneg_left hbc hE
    _ = _ := by ring
theorem g8C
    (e : Qj (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qm K) (hKs : K ⊆ e.source)
    {F : M → ℝ} (hF : Measurable F) :
    (∫ y in e '' K, F y ∂g.e6) =
      ∫ x in K, F (e x) * g.zR e x := by
  have hKe := hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have hKt : e '' K ⊆ e.target := by rintro y ⟨x, hx, rfl⟩; exact e.map_source (hKs hx)
  have h := g.kKU e he hei
    (hF.indicator hKe.measurableSet)
  rw [setIntegral_indicator hKe.measurableSet, inter_eq_right.mpr hKt] at h
  rw [h]
  calc
    _ = ∫ x in e.source, K.indicator (fun y => F (e y) * g.zR e y) x := by
      apply setIntegral_congr_fun e.open_source.measurableSet
      intro x hx
      dsimp only
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK, indicator_of_mem (mem_image_of_mem e hxK)]
      · have hxnot : e x ∉ e '' K := by
          rintro ⟨y, hy, heq⟩
          have hxy := e.injOn (hKs hy) hx heq
          exact hxK (hxy ▸ hy)
        rw [indicator_of_notMem hxK, indicator_of_notMem hxnot, zero_mul]
    _ = _ := by rw [setIntegral_indicator hK.measurableSet, inter_eq_right.mpr hKs]
theorem sIB
    (e : Qj (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qm K) (hKs : K ⊆ e.source)
    (v : Qa ℝ (Fin n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : aep D Ω,
      (∫ x in K, (fderiv ℝ (fun y => f (e y)) x v) ^ 2) ≤ C * ‖f‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := sIN (D := D) (Ω := Ω)
    e he hei hK hKs v
  refine ⟨C, hC, ?_⟩
  intro f
  let E : M → ℝ := fun y => g.inner y (D.gradient f y) (D.gradient f y)
  have hE : Qz E := D.bsj f.smooth f.smooth
  have hEi : Integrable E g.e6 := f.e9W f
  have hEn : ∀ y, 0 ≤ E y := by
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    intro y
    exact real_inner_self_nonneg (x := D.gradient f y)
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ : Qr (g.zR e) K := by
    intro x hx
    exact (g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds (hKs hx)))
      (hD.mfderiv_injective (hKs hx))).1.continuousAt.continuousWithinAt
  have hF : Qo ℝ ∞ (fun y => f (e y)) e.source :=
    (f.smooth.comp_contMDiffOn he).contDiffOn
  have hd : Qr (fun x => (fderiv ℝ (fun y => f (e y)) x v) ^ 2) K :=
    ((hF.continuousOn_fderiv_of_isOpen e.open_source (by simp)).clm_apply
      continuousOn_const).pow 2 |>.mono hKs
  have hEc : Qr (fun x => E (e x) * g.zR e x) K :=
    (hE.comp_continuousOn (e.continuousOn.mono hKs)).mul hρ
  calc
    _ ≤ ∫ x in K, C * (E (e x) * g.zR e x) :=
      setIntegral_mono_on (hd.integrableOn_compact hK)
        ((continuousOn_const.mul hEc).integrableOn_compact hK) hK.measurableSet
        (fun x hx => hbound f x hx)
    _ = C * ∫ y in e '' K, E y ∂g.e6 := by
      rw [integral_const_mul, g8C e he hei hK hKs hE.measurable]
    _ ≤ C * ∫ y, E y ∂g.e6 :=
      mul_le_mul_of_nonneg_left (setIntegral_le_integral hEi (Eventually.of_forall hEn)) hC.le
    _ ≤ C * ‖f‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      rw [f.norm_sq]
      exact le_add_of_nonneg_left (integral_nonneg fun y => mul_self_nonneg (f y))
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology
namespace PoincareMT.RiemannianMetric
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qi M] [Qp M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem nSI (g : RiemannianMetric n M)
    (e : Qj (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (Qa ℝ (Fin n))} (hO : Qw O) (hOs : O ⊆ e.source) :
    (g.e6.restrict (e '' O)).map e.symm =
      (volume.withDensity (fun x => ENNReal.ofReal (g.zR e x))).restrict O := by
  have h := congrArg (fun μ : Measure (Qa ℝ (Fin n)) => μ.restrict O)
    (g.dxu e he hei)
  have hm : AEMeasurable e.symm (g.e6.restrict e.target) :=
    e.symm.continuousOn.aemeasurable e.open_target.measurableSet
  rw [Measure.restrict_map_of_aemeasurable hm hO,
    Measure.restrict_restrict' e.open_target.measurableSet,
    inter_comm (e.symm ⁻¹' O) e.target,
    ← e.image_eq_target_inter_inv_preimage hOs,
    Measure.restrict_restrict_of_subset hOs] at h
  exact h
theorem kKJ (g : RiemannianMetric n M)
    (e : Qj (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O) (hOs : O ⊆ e.source)
    {U : Qa ℝ (Fin n) → ℝ} {v : M → ℝ}
    (hUv : U =ᵐ[volume.restrict O] fun x => v (e x)) :
    (fun y => U (e.symm y)) =ᵐ[g.e6.restrict (e '' O)] v := by
  have hOt : e '' O ⊆ e.target := by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hOs hx)
  have nSJ := e.isOpen_image_of_subset_source hO hOs
  have hac : (g.e6.restrict (e '' O)).map e.symm ≪ volume.restrict O := by
    rw [g.nSI e he hei hO.measurableSet hOs]
    exact (withDensity_absolutelyContinuous volume _).restrict O
  have h := ae_of_ae_map
    ((e.symm.continuousOn.mono hOt).aemeasurable nSJ.measurableSet)
    (hac.ae_eq hUv)
  filter_upwards [h, ae_restrict_mem nSJ.measurableSet] with y hy hyO
  simpa only [e.right_inv (hOt hyO)] using hy
theorem kKK (g : RiemannianMetric n M)
    (e : Qj (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O) (hOs : O ⊆ e.source)
    (v : Lp ℝ 2 g.e6) {U : Qa ℝ (Fin n) → ℝ}
    (hU : Qo ℝ ∞ U O)
    (hUv : U =ᵐ[volume.restrict O] fun x => v (e x)) :
    ∃ F : M → ℝ, Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ F (e '' O) ∧
      F =ᵐ[g.e6.restrict (e '' O)] (v : M → ℝ) := by
  have hOt : e '' O ⊆ e.target := by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hOs hx)
  refine ⟨fun y => U (e.symm y), ?_, g.kKJ e he hei hO hOs hUv⟩
  apply hU.contMDiffOn.comp (hei.mono hOt)
  rintro y ⟨x, hx, rfl⟩
  simpa only [mem_preimage, e.left_inv (hOs hx)] using hx
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology
namespace PoincareMT.RiemannianMetric
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qi M] [Qp M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem sIL (g : RiemannianMetric n M)
    (e : Qj (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target) :
    ((volume.withDensity (fun x => ENNReal.ofReal (g.zR e x))).restrict
      e.source).map e = g.e6.restrict e.target := by
  have hmap := g.dxu e he hei
  have hm : AEMeasurable e ((g.e6.restrict e.target).map e.symm) := by
    rw [hmap]
    exact e.continuousOn.aemeasurable e.open_source.measurableSet
  rw [← hmap, AEMeasurable.map_map_of_aemeasurable hm
    (e.symm.continuousOn.aemeasurable e.open_target.measurableSet)]
  calc
    _ = (g.e6.restrict e.target).map id := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
      exact e.right_inv hy
    _ = _ := Measure.map_id
theorem nSQ (g : RiemannianMetric n M)
    (e : Qj (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qm K) (hKs : K ⊆ e.source) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ (volume.restrict K).map e ≤ c • g.e6 := by
  obtain ⟨a, ha, hρ⟩ := aO.Dirichlet.kKT
    (g := g) e he hei hK hKs
  let c := ENNReal.ofReal a
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hct : c ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  let ν := (volume.withDensity (fun x => ENNReal.ofReal
    (g.zR e x))).restrict e.source
  have aE4 : c • volume.restrict K ≤ ν := by
    calc
      _ = (volume.restrict K).withDensity (fun _ => c) := (withDensity_const c).symm
      _ ≤ (volume.restrict K).withDensity
          (fun y => ENNReal.ofReal (g.zR e y)) := by
        apply withDensity_mono
        filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
        exact ENNReal.ofReal_le_ofReal (hρ y hy)
      _ = (volume.withDensity
          (fun y => ENNReal.ofReal (g.zR e y))).restrict K :=
        (restrict_withDensity hK.measurableSet _).symm
      _ ≤ _ := Measure.restrict_mono hKs le_rfl
  have hbound := smul_le_smul_left c⁻¹ aE4
  rw [smul_smul, ENNReal.inv_mul_cancel hc hct, one_smul] at hbound
  refine ⟨c⁻¹, ENNReal.inv_ne_top.mpr hc, ?_⟩
  have hm : AEMeasurable e (c⁻¹ • ν) := by
    apply AEMeasurable.smul_measure
    exact e.continuousOn.aemeasurable e.open_source.measurableSet
  calc
    _ ≤ (c⁻¹ • ν).map e := Measure.map_mono_of_aemeasurable hbound hm
    _ = c⁻¹ • g.e6.restrict e.target := by
      rw [Measure.map_smul, g.sIL e he hei]
    _ ≤ _ := smul_le_smul_left c⁻¹ Measure.restrict_le_self
theorem nSR (g : RiemannianMetric n M)
    (e : Qj (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qm K) (hKs : K ⊆ e.source) :
    ∃ T : Lp ℝ 2 g.e6 →L[ℝ] Lp ℝ 2 (volume.restrict K),
      ∀ v : Lp ℝ 2 g.e6,
        (T v : Qa ℝ (Fin n) → ℝ) =ᵐ[volume.restrict K] fun x => v (e x) := by
  obtain ⟨c, hc, hbound⟩ := g.nSQ e he hei hK hKs
  have hm : AEMeasurable e (volume.restrict K) :=
    (e.continuousOn.mono hKs).aemeasurable hK.measurableSet
  let R : Lp ℝ 2 g.e6 →L[ℝ] Lp ℝ 2 ((volume.restrict K).map e) :=
    Lp.LpToLpOfMeasureLeSMul hc hbound
  have hp : MeasurePreserving (hm.mk e) (volume.restrict K) ((volume.restrict K).map e) :=
    ⟨hm.measurable_mk, Measure.map_congr hm.ae_eq_mk.symm⟩
  let P := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (hm.mk e) hp).toContinuousLinearMap
  refine ⟨P.comp R, fun v => ?_⟩
  have hR : (R v : M → ℝ) =ᵐ[(volume.restrict K).map e] v :=
    Lp.coeFn_LpToLpOfMeasureLeSMul hc hbound v
  have hP : (P (R v) : Qa ℝ (Fin n) → ℝ) =ᵐ[volume.restrict K]
      fun x => (R v) (hm.mk e x) := Lp.coeFn_compMeasurePreserving (R v) hp
  filter_upwards [hP, hp.quasiMeasurePreserving.ae_eq hR, hm.ae_eq_mk] with x hx hxR hxe
  change (P (R v)) x = v (e x)
  dsimp only [Function.comp_apply] at hxR
  rw [hx, hxR, ← hxe]
def g8E (g : RiemannianMetric n M)
    (e : Qj (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qm K) (hKs : K ⊆ e.source) :
    Lp ℝ 2 g.e6 →L[ℝ] Lp ℝ 2 (volume.restrict K) :=
  (g.nSR e he hei hK hKs).choose
theorem nSS (g : RiemannianMetric n M)
    (e : Qj (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qm K) (hKs : K ⊆ e.source)
    (v : Lp ℝ 2 g.e6) :
    (g.g8E e he hei hK hKs v : Qa ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict K] fun x => v (e x) :=
  (g.nSR e he hei hK hKs).choose_spec v
theorem e9T (g : RiemannianMetric n M)
    (e : Qj (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qm K) (hKs : K ⊆ e.source)
    {f h : M → ℝ} (hfh : f =ᵐ[g.e6] h) :
    (fun x => f (e x)) =ᵐ[volume.restrict K] fun x => h (e x) := by
  obtain ⟨c, -, hbound⟩ := g.nSQ e he hei hK hKs
  have hac : (volume.restrict K).map e ≪ g.e6 :=
    Measure.absolutelyContinuous_of_le_smul hbound
  exact ae_of_ae_map ((e.continuousOn.mono hKs).aemeasurable hK.measurableSet)
    (hac.ae_eq hfh)
def kKN (g : RiemannianMetric n M)
    (e : Qj (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K S : Set (Qa ℝ (Fin n))} (hK : Qm K)
    (hKs : K ⊆ e.source) (hSK : S ⊆ K) :
    Lp ℝ 2 g.e6 →L[ℝ] Lp ℝ 2 (volume.restrict S) :=
  (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using Measure.restrict_mono hSK (le_refl volume))).comp
      (g.g8E e he hei hK hKs)
theorem kKP (g : RiemannianMetric n M)
    (e : Qj (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K S : Set (Qa ℝ (Fin n))} (hK : Qm K)
    (hKs : K ⊆ e.source) (hSK : S ⊆ K) (v : Lp ℝ 2 g.e6) :
    (g.kKN e he hei hK hKs hSK v : Qa ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict S] fun x => v (e x) := by
  have arT : volume.restrict S ≤ volume.restrict K := Measure.restrict_mono hSK le_rfl
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using arT) (g.g8E e he hei hK hKs v)).trans
      ((g.nSS e he hei hK hKs v).filter_mono (ae_mono arT))
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set MeasureTheory Filter TopologicalSpace
open scoped Manifold ContDiff InnerProductSpace Topology Bundle ENNReal
namespace PoincareMT.aO.Dirichlet
universe u
set_option backward.isDefEq.respectTransparency false in
private theorem sIQ
    {X : Type u} [EMetricSpace X] [Qi X] [Qp X]
    {d : ℝ} {s : Set X} (hs : Measure.hausdorffMeasure d s < ⊤) :
    IsSeparable s := by
  classical
  suffices h : ∀ ε > 0, ∃ c : Set X, c.Countable ∧
      s ⊆ ⋃ x ∈ c, Metric.closedEBall x ε by
    obtain ⟨c, -, hc, hsc⟩ := EMetric.subset_countable_closure_of_almost_dense_set s h
    exact ⟨c, hc, hsc⟩
  intro ε hε
  have hcover : (⨅ (t : ℕ → Set X) (_ : s ⊆ ⋃ n, t n)
      (_ : ∀ n, Metric.ediam (t n) ≤ ε),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ d) < ⊤ := by
    apply lt_of_le_of_lt ?_ hs
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup₂_of_le ε hε le_rfl
  obtain ⟨t, ht⟩ := iInf_lt_iff.mp hcover
  obtain ⟨hst, ht⟩ := iInf_lt_iff.mp ht
  obtain ⟨htε, -⟩ := iInf_lt_iff.mp ht
  let ι := {n : ℕ // (t n).Nonempty}
  let c : ι → X := fun i => i.2.choose
  refine ⟨range c, countable_range c, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hst hx)
  let j : ι := ⟨i, ⟨x, hi⟩⟩
  exact mem_iUnion₂.mpr ⟨c j, mem_range_self j,
    (Metric.edist_le_ediam_of_mem hi j.2.choose_spec).trans (htε i)⟩
variable {n : ℕ} {M : Type u} [Qb M]
  [Qi M] [Qp M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
private theorem sIR
    {s : Set M} (hs : g.e6 s < ⊤) : IsSeparable s := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Jb (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  apply sIQ (d := n)
  change Measure.euclideanHausdorffMeasure n s < ⊤ at hs
  rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply] at hs
  rcases ENNReal.mul_lt_top_iff.mp hs with h | h | h
  · exact h.2
  · exact (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n
      (ENNReal.coe_eq_zero.mp h)).elim
  · simp [h]
private theorem sIS (f : Lp ℝ 2 g.e6) :
    IsSeparable (Function.support (f : M → ℝ)) := by
  have hsep (k : ℕ) : IsSeparable {x : M | 1 / (k + 1 : ℝ) ≤ f x ^ 2} :=
    sIR
      ((Lp.memLp f).integrable_sq.measure_ge_lt_top (by positivity))
  apply (IsSeparable.iUnion hsep).mono
  intro x hx
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sq_pos_of_ne_zero hx)
  exact mem_iUnion.mpr ⟨k, hk.le⟩
theorem fDO (hΩ : IsOpen Ω)
    (f : Lp ℝ 2 g.e6)
    (hlocal : ∀ x ∈ Ω, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧
      ∃ F : M → ℝ, Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ F V ∧
        F =ᵐ[g.e6.restrict V] (f : M → ℝ)) :
    ∃ U : M → ℝ, Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ U Ω ∧
      U =ᵐ[g.e6.restrict Ω] (f : M → ℝ) := by
  classical
  let : g.e6.IsOpenPosMeasure := b9a
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Jb (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  choose V hVo hxV hVΩ F hFs bBY using fun x : Ω => hlocal x x.2
  have lV (i j : Ω) : EqOn (F i) (F j) (V i ∩ V j) := by
    apply Measure.eqOn_open_of_ae_eq (μ := g.e6)
      (Filter.EventuallyEq.trans
        (ae_restrict_of_ae_restrict_of_subset inter_subset_left (bBY i))
        (Filter.EventuallyEq.symm
          (ae_restrict_of_ae_restrict_of_subset inter_subset_right (bBY j))))
      ((hVo i).inter (hVo j))
      ((hFs i).continuousOn.mono inter_subset_left)
      ((hFs j).continuousOn.mono inter_subset_right)
  let U : M → ℝ := fun x => if hx : x ∈ Ω then F ⟨x, hx⟩ x else 0
  have hUF (i : Ω) : EqOn U (F i) (V i) := by
    intro x hx
    have hxΩ := hVΩ i hx
    simpa only [U, dif_pos hxΩ] using
      lV ⟨x, hxΩ⟩ i ⟨hxV ⟨x, hxΩ⟩, hx⟩
  have hUs : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ U Ω := by
    intro x hx
    let i : Ω := ⟨x, hx⟩
    have heq : U =ᶠ[𝓝 x] F i :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨V i, (hVo i).mem_nhds (hxV i), hUF i⟩
    exact ((hFs i).contMDiffAt ((hVo i).mem_nhds (hxV i))).congr_of_eventuallyEq
      heq |>.contMDiffWithinAt
  have bKY (i : Ω) : U =ᵐ[g.e6.restrict (V i)] (f : M → ℝ) :=
    Filter.EventuallyEq.trans
      ((ae_restrict_iff' (hVo i).measurableSet).mpr (ae_of_all _ (hUF i))) (bBY i)
  have hzero (x : M) (hx : x ∈ Ω) (hs : x ∉ closure (Function.support (f : M → ℝ))) :
      U x = 0 := by
    let i : Ω := ⟨x, hx⟩
    let W := V i ∩ (closure (Function.support (f : M → ℝ)))ᶜ
    have hWo : IsOpen W := (hVo i).inter isClosed_closure.isOpen_compl
    have hWΩ : W ⊆ Ω := inter_subset_left.trans (hVΩ i)
    have dxv : U =ᵐ[g.e6.restrict W] (0 : M → ℝ) := by
      apply Filter.EventuallyEq.trans
        (ae_restrict_of_ae_restrict_of_subset inter_subset_left (bKY i))
      apply (ae_restrict_iff' hWo.measurableSet).mpr
      exact ae_of_all _ fun y hy =>
        Function.notMem_support.mp (fun h => hy.2 (subset_closure h))
    exact Measure.eqOn_open_of_ae_eq (μ := g.e6) dxv hWo
      (hUs.continuousOn.mono hWΩ)
      continuousOn_const ⟨hxV i, hs⟩
  let S := closure (Function.support (f : M → ℝ)) ∩ Ω
  have sIT : IsSeparable S := (sIS f).closure.mono inter_subset_left
  let : SecondCountableTopology S := sIT.secondCountableTopology
  have hSL : IsLindelof S := IsLindelof.of_coe
  obtain ⟨J, hJc, hJS⟩ := hSL.elim_countable_subcover V hVo (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx.2⟩, hxV ⟨x, hx.2⟩⟩)
  have : Countable J := hJc.to_subtype
  have hall : ∀ᵐ x ∂g.e6, ∀ j : J, x ∈ V j.1 → U x = f x :=
    ae_all_iff.mpr fun j => ae_imp_of_ae_restrict (bKY j.1)
  refine ⟨U, hUs, (ae_restrict_iff' hΩ.measurableSet).mpr ?_⟩
  filter_upwards [hall] with x hx hxΩ
  by_cases hxS : x ∈ closure (Function.support (f : M → ℝ))
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hJS ⟨hxS, hxΩ⟩)
    exact hx ⟨i, hi⟩ hxi
  · rw [hzero x hxΩ hxS, Function.notMem_support.mp (fun h => hxS (subset_closure h))]
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem sB8
    (g : RiemannianMetric n M)
    {X : (x : M) → Qc (𝓡 n) x}
    (hX : Ql (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X))
    {K : Set M} (hK : Qm K) :
    ∃ (b : M → ℝ) (C : ℝ),
      Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ b ∧
      (∀ x, 0 < b x) ∧ (∀ x ∈ K, b =ᶠ[𝓝 x] 1) ∧
      0 ≤ C ∧ ∀ x, g.cV x (b x • X x) ≤ C := by
  obtain ⟨χ, hχ, b8R, _, bn7, awy⟩ :=
    PoincareMT.fCo (n := n) hK isOpen_univ (subset_univ K)
  let s := g.dMt X
  have hs : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ s := g.kIA hX
  have agR (x : M) : 0 < s x := g.g7H X x
  have hsle (x : M) : s x ≤ 1 := by
    have hinner : 0 ≤ g.inner x (X x) (X x) := by
      by_cases hx : X x = 0
      · simp [hx]
      · exact (g.pos x (X x) hx).le
    exact (inv_le_one₀ (by linarith : 0 < 1 + g.inner x (X x) (X x))).mpr
      (by linarith)
  let b : M → ℝ := fun x => χ x + (1 - χ x) * s x
  have hb : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ b :=
    hχ.add ((contMDiff_const.sub hχ).mul hs)
  have hbpos (x : M) : 0 < b x := by
    dsimp only [b]
    rcases (bn7 x).2.eq_or_lt with h | h
    · simp only [h, sub_self, zero_mul, add_zero, zero_lt_one]
    · exact add_pos_of_nonneg_of_pos (bn7 x).1
        (mul_pos (sub_pos.mpr h) (agR x))
  have g7I (x : M) : b x ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hsle x) (sub_nonneg.mpr (bn7 x).2)
    dsimp only [b]
    nlinarith only [h]
  have hnorm : Qz (fun x => g.cV x (X x)) := by
    have hi : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun x => g.inner x (X x) (X x)) := by
      intro x
      have h := ((g.contMDiff x).clm_bundle_apply (hX x)).clm_bundle_apply (hX x)
      simpa using (contMDiffAt_totalSpace.mp h).2
    exact hi.continuous.sqrt
  obtain ⟨A, hA⟩ := b8R.bddAbove_image hnorm.continuousOn
  refine ⟨b, max 1 A, hb, hbpos, ?_, (zero_le_one.trans (le_max_left _ _)), ?_⟩
  · intro x hx
    filter_upwards [awy x hx] with y hy
    simp only [b, hy, Pi.one_apply, sub_self, zero_mul, add_zero]
  · intro x
    by_cases hx : x ∈ tsupport χ
    · have jfZ : g.cV x (X x) ≤ A := hA ⟨x, hx, rfl⟩
      let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      change ‖X x‖ ≤ A at jfZ
      change ‖b x • X x‖ ≤ max 1 A
      rw [norm_smul, Real.norm_of_nonneg (hbpos x).le]
      calc
        b x * ‖X x‖ ≤ 1 * ‖X x‖ := mul_le_mul_of_nonneg_right (g7I x) (norm_nonneg _)
        _ ≤ max 1 A := by simpa only [one_mul] using jfZ.trans (le_max_right _ _)
    · have hzero := image_eq_zero_of_notMem_tsupport hx
      have hbx : b x = s x := by simp only [b, hzero, sub_zero, one_mul, zero_add]
      rw [hbx]
      exact (g.kIB X x).trans (le_max_left _ _)
theorem sB9
    (g : RiemannianMetric n M) (hc : mC g)
    {X : (x : M) → Qc (𝓡 n) x}
    (hX : Ql (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X))
    {K : Set M} (hK : Qm K) :
    ∃ (b : M → ℝ) (C : ℝ) (Φ : ℝ → M → M),
      Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ b ∧
      (∀ x, 0 < b x) ∧ (∀ x ∈ K, b =ᶠ[𝓝 x] 1) ∧
      0 ≤ C ∧ (∀ x, g.cV x (b x • X x) ≤ C) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x) (fun y => b y • X y)) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      Ql (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ) := by
  obtain ⟨b, C, hb, hbpos, cX8, hC, hbound⟩ :=
    g.sB8 hX hK
  obtain ⟨Φ, hi, aak, hadd, hΦ⟩ := g.kIC hc
    (fun x => (hb x).smul_section (hX x)) hC hbound
  exact ⟨b, C, Φ, hb, hbpos, cX8, hC, hbound, hi, aak, hadd, hΦ⟩
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter UniformSpace
open scoped Manifold ContDiff Bundle Topology BigOperators
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
namespace PoincareMT.aO.Dirichlet
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
private theorem tmb (g : RiemannianMetric n M)
    (hΩ : IsOpen Ω) (hc : Qm (closure Ω)) : IsSigmaCompact Ω := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Jb (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Qh M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Qh Ω := hΩ.locallyCompactSpace
  let : SecondCountableTopology Ω :=
    (hc.isSeparable.mono subset_closure).secondCountableTopology
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
private theorem tmd (D : aO g)
    (hΩ : IsOpen Ω) {K : Set M} (hK : Qm K) (hKΩ : K ⊆ Ω) :
    ∃ φ : aep D Ω, (∀ x : M, φ x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ K, φ x = 1 := by
  classical
  have hlocal (x : K) :
      ∃ b : SmoothBumpFunction (𝓡 n) (x : M), tsupport (b : M → ℝ) ⊆ Ω := by
    obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (x : M)).mem_iff.mp
      (hΩ.mem_nhds (hKΩ x.property))
    exact ⟨b, hb⟩
  choose b hb using hlocal
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover'
    (fun x hx => {y : M | b ⟨x, hx⟩ y = 1})
    (fun x hx => (b ⟨x, hx⟩).eventuallyEq_one)
  let φ : M → ℝ := fun x => 1 - ∏ i ∈ s, (1 - b i x)
  have c8G : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ :=
    contMDiff_const.sub (ContMDiff.prod fun i _ => contMDiff_const.sub (b i).contMDiff)
  have hcompact : Qm (⋃ i ∈ s, tsupport (b i : M → ℝ)) :=
    s.isCompact_biUnion (fun i _ => (b i).hasCompactSupport)
  have hsupport : tsupport φ ⊆ ⋃ i ∈ s, tsupport (b i : M → ℝ) := by
    apply closure_minimal _ hcompact.isClosed
    intro x hx
    by_contra hnot
    have hz (i : K) (hi : i ∈ s) : b i x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hnot (mem_iUnion₂.mpr ⟨i, hi, h⟩))
    have hprod : (∏ i ∈ s, (1 - b i x)) = 1 :=
      Finset.prod_eq_one (fun i hi => by rw [hz i hi]; simp)
    exact hx (by simp only [φ, hprod, sub_self])
  have tme : tsupport φ ⊆ Ω := hsupport.trans (by
    intro x hx
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.mp hx
    exact hb i hi)
  refine ⟨⟨φ, c8G, hcompact.of_isClosed_subset isClosed_closure hsupport, tme⟩,
    ?_, ?_⟩
  · intro x
    have hnonneg : 0 ≤ ∏ i ∈ s, (1 - b i x) :=
      Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (b i).le_one)
    have hone : (∏ i ∈ s, (1 - b i x)) ≤ 1 :=
      Finset.prod_le_one (fun i _ => sub_nonneg.mpr (b i).le_one)
        (fun i _ => by linarith [(b i).nonneg (x := x)])
    change 1 - (∏ i ∈ s, (1 - b i x)) ∈ Icc (0 : ℝ) 1
    exact ⟨sub_nonneg.mpr hone, by linarith⟩
  · intro x hx
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (hs hx)
    have hz : (∏ i ∈ s, (1 - b i x)) = 0 :=
      Finset.prod_eq_zero hi (sub_eq_zero.mpr hix.symm)
    change 1 - (∏ i ∈ s, (1 - b i x)) = 1
    rw [hz, sub_zero]
theorem tmf (D : aO g)
    (hΩ : IsOpen Ω) (hc : Qm (closure Ω)) :
    ∃ φ : ℕ → aep D Ω,
      (∀ j : ℕ, ∀ x : M, φ j x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ Ω, Tendsto (fun j : ℕ => φ j x) atTop (𝓝 (1 : ℝ)) := by
  let : SigmaCompactSpace Ω :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (tmb g hΩ hc)
  let K : ℕ → Set M := fun j => Subtype.val '' compactCovering Ω j
  have hK (j : ℕ) : Qm (K j) :=
    (isCompact_compactCovering Ω j).image continuous_subtype_val
  have hKΩ (j : ℕ) : K j ⊆ Ω := by
    rintro x ⟨y, -, rfl⟩
    exact y.property
  choose φ hφ hD4 using fun j => tmd D hΩ (hK j) (hKΩ j)
  refine ⟨φ, hφ, ?_⟩
  intro x hx
  obtain ⟨j, hj⟩ := exists_mem_compactCovering (⟨x, hx⟩ : Ω)
  have heq : (fun k : ℕ => φ k x) =ᶠ[atTop] (fun _ => (1 : ℝ)) := by
    filter_upwards [eventually_ge_atTop j] with k hk
    exact hD4 k x ⟨⟨x, hx⟩, compactCovering_subset Ω hk hj, rfl⟩
  exact tendsto_const_nhds.congr' heq.symm
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qi M] [Qp M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
theorem tni (D : aO g) (Ω : Set M)
    (hc : Qm (closure Ω)) : IsCompactOperator (d4M D Ω) := by
  classical
  obtain ⟨s, ρ, hρc, hρs⟩ := n80 (n := n) hc
  let L (i : s) : aep D Ω →L[ℝ] Lp ℝ 2 g.e6 :=
    (d4M D Ω).comp (hD9 D Ω (ρ i) (ρ i).contMDiff (hρc i))
  have hL (i : s) : IsCompactOperator (L i) :=
    tnj
      (chartAt (Qa ℝ (Fin n)) (i : M)).symm
      contMDiffOn_chart_symm contMDiffOn_chart (ρ i) (ρ i).contMDiff (hρc i) (hρs i)
  have hsum : ∑ i, L i = d4M D Ω := by
    apply ContinuousLinearMap.ext
    intro f
    simpa only [sum_apply, L, ContinuousLinearMap.comp_apply, d4M,
      LinearMap.mkContinuous_apply,
      tng] using tnh ρ subset_closure f
  have hcompact : IsCompactOperator (⇑(∑ i, L i)) :=
    (compactOperator (RingHom.id ℝ) (aep D Ω) (Lp ℝ 2 g.e6)).sum_mem
      (fun i _ => hL i)
  rwa [hsum] at hcompact
theorem tm2
    (D : aO g) (Ω : Set M) (_hn : 0 < n) (_hΩ : IsOpen Ω)
    (hc : Qm (closure Ω)) : IsCompactOperator (toL2 D Ω) := by
  exact Poincare.Analysis.Dirichlet.tnk
    (d4M D Ω) (tni D Ω hc)
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory UniformSpace
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qi M] [Qp M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
theorem n8D (u : aeI D Ω) : ‖toDomainL2 D Ω u‖ ≤ ‖u‖ :=
  (norm_Lp_toLp_restrict_le Ω (toL2 D Ω u)).trans (nZ3 u)
theorem enV (hΩ : Qw Ω) (u v : aeI D Ω) :
    ⟪toDomainL2 D Ω u, toDomainL2 D Ω v⟫_ℝ = ⟪toL2 D Ω u, toL2 D Ω v⟫_ℝ := by
  simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    ← map_sub, kSA hΩ]
def ceE (D : aO g) (Ω : Set M) :
    Lp ℝ 2 (g.e6.restrict Ω) →L[ℝ] aeI D Ω :=
  (toDomainL2 D Ω).adjoint
theorem gm4 (f : Lp ℝ 2 (g.e6.restrict Ω))
    (u : aeI D Ω) :
    ⟪ceE D Ω f, u⟫_ℝ = ⟪f, toDomainL2 D Ω u⟫_ℝ :=
  (toDomainL2 D Ω).adjoint_inner_left u f
theorem tlO (hΩ : Qw Ω)
    (f : Lp ℝ 2 g.e6) (u : aeI D Ω) :
    ⟪LpToLpRestrictCLM M ℝ ℝ g.e6 2 Ω f, toDomainL2 D Ω u⟫_ℝ =
      ⟪f, toL2 D Ω u⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x in Ω, inner ℝ (f x) (toL2 D Ω u x) ∂g.e6 := by
      apply integral_congr_ae
      filter_upwards [LpToLpRestrictCLM_coeFn ℝ Ω f, toDomainL2_ae u] with x hx hy
      rw [hx, hy]
    _ = _ := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [toL2_ae_zero_outside hΩ u] with x hx
      intro hxΩ
      rw [hx hxΩ, inner_zero_right]
theorem tlZ : ‖ceE D Ω‖ ≤ 1 := by
  change ‖(toDomainL2 D Ω).adjoint‖ ≤ 1
  rw [LinearIsometryEquiv.norm_map]
  exact (toDomainL2 D Ω).opNorm_le_bound zero_le_one
    (fun u => by simpa using n8D u)
theorem n8E (hΩ : IsOpen Ω) (hcompact : Qm (closure Ω)) :
    Function.Injective (ceE D Ω) := by
  suffices hzero : ∀ f, ceE D Ω f = 0 → f = 0 from
    fun f h heq => sub_eq_zero.mp (hzero (f - h) (by simpa using sub_eq_zero.mpr heq))
  intro f hf
  apply tl0 (D := D) hΩ hcompact
  intro φ
  rw [← gm4, hf, inner_zero_left]
def buZ (D : aO g) (Ω : Set M) :
    Lp ℝ 2 (g.e6.restrict Ω) →L[ℝ] Lp ℝ 2 (g.e6.restrict Ω) :=
  (toDomainL2 D Ω).comp (ceE D Ω)
theorem n8F (f h : Lp ℝ 2 (g.e6.restrict Ω)) :
    ⟪buZ D Ω f, h⟫_ℝ =
      ⟪ceE D Ω f, ceE D Ω h⟫_ℝ :=
  ((toDomainL2 D Ω).adjoint_inner_right (ceE D Ω f) h).symm
theorem kS9 : IsSelfAdjoint (buZ D Ω) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp [buZ, ceE, ContinuousLinearMap.adjoint_comp]
theorem tl3 (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    ‖buZ D Ω f‖ ≤ ‖f‖ := by
  exact (n8D _).trans
    ((ceE D Ω).le_of_opNorm_le tlZ f |>.trans_eq (one_mul _))
theorem tl4 (hΩ : IsOpen Ω) (hcompact : Qm (closure Ω))
    {f : Lp ℝ 2 (g.e6.restrict Ω)} (hf : f ≠ 0) :
    0 < ⟪buZ D Ω f, f⟫_ℝ := by
  rw [n8F, real_inner_self_pos]
  intro hzero
  exact hf ((n8E hΩ hcompact)
    (hzero.trans (map_zero _).symm))
theorem tl5 (hΩ : IsOpen Ω) (hcompact : Qm (closure Ω)) :
    Function.Injective (buZ D Ω) :=
  (toDomainL2 D Ω).self_comp_adjoint_injective_iff.mpr
    (n8E hΩ hcompact)
end PoincareMT.aO.Dirichlet
end
end
section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
theorem tht
    {n : ℕ} {M : Type*} [Qb M]
    [Qi M] [Qp M] [T3Space M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qg (𝓡 n) ∞ M] [Qy M]
    {g : RiemannianMetric n M} (D : aO g)
    (hcomplete : mC g) (O : M)
    {F : ℝ × M → ℝ}
    (hF : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    (hFc : Qr F (Ici 0 ×ˢ univ))
    (alz : ∀ t, 0 < t → ∀ x, Qk (fun s ↦ F (s, x))
      (D.laplacian (fun y ↦ F (t, y)) x) t)
    {A b V c a : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V) (ha : 0 < a)
    (hbound : ∀ t ∈ Icc 0 b, ∀ x, |F (t, x)| ≤ (g.edist O x).toReal + A)
    (hvol : ∀ R : ℝ, 1 ≤ R →
      (g.e6 {x | (g.edist O x).toReal ≤ R}).toReal ≤ V * Real.exp (c * R)) :
    Integrable (fun p : ℝ × M ↦ Real.exp (-a * (g.edist O p.2).toReal ^ 2) *
      g.inner p.2 (D.gradient (fun y ↦ F (p.1, y)) p.2)
        (D.gradient (fun y ↦ F (p.1, y)) p.2))
      ((volume.restrict (Ioc 0 b)).prod g.e6) := by
  refine Poincare.Analysis.bkf.thu
    ((g.aSv O).comp continuous_snd).measurable
    (D.n7x hF alz measurableSet_Ioc
      (fun _ ht ↦ ht.1) volume) (fun _ ↦ ENNReal.toReal_nonneg) ?_ ha
    (fun j ↦ D.thv hcomplete O hF hFc alz hb
      (by linarith [Nat.cast_nonneg j (α := ℝ)] : 1 ≤ (j : ℝ) + 1))
    (C := (5 + A) ^ 2 * (1 + 4 * b * bOC ^ 2) * V)
    (c := 2 + 5 * c) ?_
  · intro p
    by_cases hv : D.gradient (fun y ↦ F (p.1, y)) p.2 = 0
    · simp [hv]
    · exact (g.pos p.2 _ hv).le
  · intro j
    have hR : 1 ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg j (α := ℝ)]
    have hlocal := D.thw hcomplete O hF hFc alz
      hA hb hR hbound
    refine hlocal.trans ?_
    calc
      _ ≤ (5 * ((j : ℝ) + 1) + A) ^ 2 *
          (1 + 4 * b * (bOC / ((j : ℝ) + 1)) ^ 2) *
          (V * Real.exp (c * (5 * ((j : ℝ) + 1)))) := by
        exact mul_le_mul_of_nonneg_left (hvol _ (by linarith)) (by positivity)
      _ = (5 * ((j : ℝ) + 1) + A) ^ 2 *
          (1 + 4 * b * (bOC / ((j : ℝ) + 1)) ^ 2) * V *
          Real.exp (c * (5 * ((j : ℝ) + 1))) := by ring
      _ ≤ _ := Poincare.Analysis.bkf.thx
        hR hA hb.le gpV.le hV
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
open Poincare.Analysis.bkf
variable {n : ℕ} {M : Type*} [Qb M]
  [Qi M] [Qp M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [Qy M]
  {g : RiemannianMetric n M}
theorem thg (D : aO g)
    (hcomplete : mC g) (O : M) {u : ℝ × M → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (tO : b ≤ 1 / (32 * a))
    (hu : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ u (Ioo 0 b ×ˢ univ))
    (huc : Qr u (Icc 0 b ×ˢ univ))
    (hsub : ∀ t ∈ Ioo 0 b, ∀ x,
      deriv (fun s ↦ u (s, x)) t ≤ D.laplacian (fun y ↦ u (t, y)) x)
    (hzero : ∀ x, u (0, x) ≤ 0)
    (hi : Integrable (fun p : ℝ × M ↦ Real.exp (-a * (g.edist O p.2).toReal ^ 2) *
      max (u p) 0 ^ 2) ((volume.restrict (Ioc 0 b)).prod g.e6)) :
    ∀ x, u (b, x) ≤ 0 := by
  obtain ⟨ρ, hρ, thh, thj⟩ := D.thk O
  let ξ : ℝ × M → ℝ := fun p ↦ -(ρ p.2 ^ 2) / (16 * (2 * b - p.1))
  let v : ℝ × M → ℝ := fun p ↦ dk9 (u p)
  have hvc : Qr v (Icc 0 b ×ˢ univ) :=
    kSl.continuous.comp_continuousOn huc
  have hξc : Qr ξ (Icc 0 b ×ˢ univ) :=
    thl hρ hb le_rfl
  have hξ : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ ξ (Ioo 0 b ×ˢ univ) := by
    apply (n7v hρ b).mono
    intro p hp
    refine ⟨?_, mem_univ _⟩
    change p.1 < 2 * b
    have := hp.1.2
    linarith
  have hv : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 b ×ˢ univ) :=
    kSl.contMDiff.comp_contMDiffOn hu
  have hvi : Integrable (fun p : ℝ × M ↦ Real.exp (ξ p) * v p ^ 2)
      ((volume.restrict (Ioc 0 b)).prod g.e6) := by
    apply hi.mono' ?_ ?_
    · have hm := ((Real.continuous_exp.comp_continuousOn hξc).mul (hvc.pow 2)).aemeasurable
        (μ := volume.prod g.e6) (measurableSet_Icc.prod MeasurableSet.univ)
      have hm' := hm.mono_set (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
      rw [← Measure.prod_restrict, Measure.restrict_univ] at hm'
      exact hm'.aestronglyMeasurable
    · have ht : ∀ᵐ p : ℝ × M ∂(volume.restrict (Ioc 0 b)).prod g.e6,
          p.1 ∈ Ioc 0 b :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [ht] with p hp
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp (ξ p) * v p ^ 2)]
      apply mul_le_mul
      · exact thn ENNReal.toReal_nonneg (thh p.2)
          hb ha tO hp.1.le hp.2
      · apply (sq_le_sq₀ (n7w _) (le_max_right _ _)).mpr
        exact tho _
      · exact sq_nonneg _
      · exact (Real.exp_pos _).le
  have hz := D.thp hcomplete O hb.le isOpen_Ioo Subset.rfl
    hv hξ hvc hξc (fun _ _ _ ↦ n7w _) ?_ ?_ ?_ hvi
  · have hvb : Qz (fun x ↦ v (b, x)) :=
      hvc.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x ↦ ⟨⟨hb.le, le_rfl⟩, mem_univ x⟩)
    have he := Measure.eq_of_ae_eq hz hvb continuous_const
    intro x
    exact (thq _).mp (congrFun he x)
  · intro t ht x
    have hgu (y : M) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ u (t, y) :=
      hu.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩)
    exact D.thr x
      (fun y ↦ (hgu y).comp y (contMDiffAt_const.prodMk contMDiffAt_id))
      (((hgu x).comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt
        (by simp)) (hsub t ht x)
  · intro t ht x
    exact D.ths hρ thj (by
      have := ht.2
      linarith) x
  · intro x
    exact jmx (hzero x)
theorem tg2 (D : aO g)
    (hcomplete : mC g) (O : M) {u : ℝ × M → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (tO : b ≤ 1 / (32 * a))
    (hu : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ u (Ioo 0 b ×ˢ univ))
    (huc : Qr u (Icc 0 b ×ˢ univ))
    (hsub : ∀ t ∈ Ioo 0 b, ∀ x,
      deriv (fun s ↦ u (s, x)) t ≤ D.laplacian (fun y ↦ u (t, y)) x)
    (hzero : ∀ x, u (0, x) ≤ 0)
    (hi : Integrable (fun p : ℝ × M ↦ Real.exp (-a * (g.edist O p.2).toReal ^ 2) *
      max (u p) 0 ^ 2) ((volume.restrict (Ioc 0 b)).prod g.e6)) :
    ∀ t ∈ Icc 0 b, ∀ x, u (t, x) ≤ 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with he | ht0
  · simpa [← he] using hzero
  · apply D.thg hcomplete O ha ht0 (ht.2.trans tO)
      (hu.mono (Set.prod_mono (Ioo_subset_Ioo le_rfl ht.2) Subset.rfl))
      (huc.mono (Set.prod_mono (Icc_subset_Icc le_rfl ht.2) Subset.rfl))
      (fun s hs ↦ hsub s ⟨hs.1, hs.2.trans_le ht.2⟩) hzero
    exact hi.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl) le_rfl)
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace Poincare.acI.Interior
open Analysis.Elliptic.aXR
variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)
omit [NeZero n] in
theorem tjk
    (A : E → E →L[ℝ] E) {u : E → ℝ} {x : E} (hu : Qu ℝ ∞ u x) :
    a3V (fun z => a8R (A z)) (fun _ _ => 0) u x =
      Kernel.a0t (a8R (A x)) (fderiv ℝ (fderiv ℝ u) x) := by
  have hd : Qv ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  simp only [a3V, zero_mul, Finset.sum_const_zero, add_zero,
    Kernel.a0t, smul_eq_mul, Analysis.Elliptic.Iteration.aeK,
    EuclideanSpace.basisFun_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change a8R (A x) i j *
      (fderiv ℝ (fun z => fderiv ℝ u z (EuclideanSpace.single j 1)) x)
        (EuclideanSpace.single i 1) = _
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp
theorem tjl
    {f : E × ℝ → ℝ} {U : Set (E × ℝ)} (hU : IsOpen U)
    (hf : Qo ℝ ∞ f U) {x : E} {t : ℝ} (hp : (x, t) ∈ U) :
    fderiv ℝ (fderiv ℝ (fun z => f (z, t))) x =
      ajI (ajI f) (x, t) := by
  obtain ⟨v, hv, _, hvf⟩ := cYK
    (isCompact_singleton (x := (x, t))) hU (singleton_subset_iff.mpr hp) hf
  have heq := hvf (x, t) (by simp)
  rw [← jmF heq,
    cY3 hv]
  exact (fbW (fbW heq)).eq_of_nhds
theorem tjj
    {A : E → E →L[ℝ] E} {f : E × ℝ → ℝ}
    {O : Set E} {J : Set ℝ} (hO : IsOpen O) (hJ : IsOpen J)
    (hf : Qo ℝ ∞ f (O ×ˢ J))
    (alz : ∀ x ∈ O, ∀ t ∈ J,
      azY f (x, t) = Kernel.a0t (a8R (A x))
        (ajI (ajI f) (x, t)))
    (j l : ℕ) {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ O) :
    ((a3V (fun z => a8R (A z)) (fun _ _ => 0))^[l]
      (fun z => ((azY^[j]) f) (z, t))) x =
      ((azY^[j + l]) f) (x, t) := by
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    have heq : ((a3V (fun z => a8R (A z)) (fun _ _ => 0))^[l]
        (fun z => ((azY^[j]) f) (z, t))) =ᶠ[𝓝 x]
        (fun z => ((azY^[j + l]) f) (z, t)) := by
      filter_upwards [hO.mem_nhds hx] with z hz
      exact ih hz
    rw [g8T _ _ heq]
    have hiter := n75 hO hJ hf alz (j + l)
    have sO : Qo ℝ ∞ (fun z => ((azY^[j + l]) f) (z, t)) O :=
      hiter.1.comp (contDiffOn_id.prodMk contDiffOn_const) (fun z hz => ⟨hz, ht⟩)
    rw [tjk A (sO.contDiffAt (hO.mem_nhds hx)),
      tjl (hO.prod hJ) hiter.1 ⟨hx, ht⟩,
      ← hiter.2 x hx t ht]
    simp only [Nat.add_succ, Function.iterate_succ_apply']
theorem tji
    {O V K : Set E} (hO : IsOpen O) (hV : IsOpen V)
    (hVc : Qm (closure V)) (hVO : closure V ⊆ O)
    (hK : Qm K) (hKV : K ⊆ V)
    (a : E → Matrix (Fin n) (Fin n) ℝ) (b : Fin n → E → ℝ)
    (ha : ∀ i j, Qo ℝ ∞ (fun x => a x i j) O)
    (hpos : ∀ x ∈ O, (a x).PosDef)
    (hb : ∀ i, Qo ℝ ∞ (b i) O) (m : ℕ) :
    ∃ q : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ), 0 ≤ B →
      ∀ {u : E → ℝ}, Qo ℝ ∞ u O →
      (∀ j ≤ q, ∀ x ∈ V, |((a3V a b)^[j] u) x| ≤ B) →
      ∀ x ∈ K, ‖iteratedFDeriv ℝ m u x‖ ≤ C * B := by
  obtain ⟨q, C, hC, nQ⟩ := jhu
    hO hV hVc hVO hK hKV a b ha hpos hb m
  have d4G : volume V ≠ ⊤ := (lt_of_le_of_lt (measure_mono subset_closure)
    hVc.measure_lt_top).ne
  let W : ℝ := ((volume V) ^ ((2 : ℝ≥0∞).toReal)⁻¹).toReal
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  refine ⟨q, C * ((q + 1 : ℕ) : ℝ) * (W + 1), by positivity, ?_⟩
  intro B hB u hu hp x hx
  have hl2 (j : ℕ) (hj : j ≤ q) :
      (eLpNorm ((a3V a b)^[j] u) 2 (volume.restrict V)).toReal ≤ W * B := by
    have hbound : ∀ᵐ z ∂volume.restrict V,
        ‖((a3V a b)^[j] u) z‖ ≤ B := by
      filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
      exact hp j hj z hz
    have he := eLpNorm_le_of_ae_bound (p := 2) hbound
    rw [Measure.restrict_apply_univ] at he
    have hfinite : (volume V) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal B ≠ ⊤ := by
      apply ENNReal.mul_ne_top _ ENNReal.ofReal_ne_top
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity) d4G
    have he' := ENNReal.toReal_mono hfinite he
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, W] using he'
  apply (nQ hu x hx).trans
  calc
    C * ∑ j ∈ Finset.range (q + 1),
        (eLpNorm ((a3V a b)^[j] u) 2 (volume.restrict V)).toReal ≤
        C * ∑ _j ∈ Finset.range (q + 1), W * B := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact Finset.sum_le_sum (fun j hj => hl2 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ = C * ((q + 1 : ℕ) : ℝ) * W * B := by simp [Finset.sum_const, mul_assoc]
    _ ≤ C * ((q + 1 : ℕ) : ℝ) * (W + 1) * B := by gcongr; linarith
end Poincare.acI.Interior
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type u} [Qb M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sU2 (D : aO g)
    {f : M → ℝ} (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {x : M}
    (atI : ∀ r : ℝ, 0 < r → ∃ y : M,
      g.edist x y = ENNReal.ofReal r ∧ f y = f x + r) :
    1 ≤ g.cV x (D.gradient f x) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Jb (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  by_contra h
  obtain ⟨C, ckB, hC1⟩ := exists_between (lt_of_not_ge h)
  have hC0 : 0 < C := (Real.sqrt_nonneg _).trans_lt ckB
  let K : ℝ≥0 := ⟨C, hC0.le⟩
  let s : Set M := {z | g.cV z (D.gradient f z) < C}
  have hcont : Qz (fun z => g.cV z (D.gradient f z)) :=
    g.cqP hf
  have hs : s ∈ 𝓝 x := (isOpen_lt hcont continuous_const).mem_nhds ckB
  have hbound (z : M) (hz : z ∈ s) :
      ‖mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f z‖ₑ ≤ K := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    apply ContinuousLinearMap.opNorm_le_bound _ hC0.le
    intro v
    change ‖mvfderiv (𝓡 n) f z v‖ ≤ C * g.cV z v
    rw [Real.norm_eq_abs]
    exact (D.b4x f z v).trans
      (mul_le_mul_of_nonneg_right hz.le (Real.sqrt_nonneg _))
  obtain ⟨V, hV, _, zO⟩ :=
    Poincare.kNA
      (I := 𝓡 n) hs (fun z _ => (hf z).of_le (by simp))
      (show 0 < K from hC0) hbound
  obtain ⟨r, hr, hrV⟩ := setOfPred_riemannianEDist_lt_subset_nhds (𝓡 n) hV
  have hr0 : 0 < (r : ℝ) / 2 := by exact div_pos hr (by norm_num)
  obtain ⟨y, hxy, hfy⟩ := atI ((r : ℝ) / 2) hr0
  have hyV : y ∈ V := by
    apply hrV
    change g.edist x y < (r : ℝ≥0∞)
    rw [hxy, ← ENNReal.ofReal_coe_nnreal]
    apply (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hr)).mpr
    linarith
  have hdist := zO x (mem_of_mem_nhds hV) y hyV
  change EDist.edist (f x) (f y) ≤ (K : ℝ≥0∞) * g.edist x y at hdist
  rw [hxy] at hdist
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hdist
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal hr0.le, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq, hfy] at hreal
  have habs : |f x - (f x + (r : ℝ) / 2)| = (r : ℝ) / 2 := by
    rw [sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg, abs_of_pos hr0]
  rw [habs] at hreal
  change (r : ℝ) / 2 ≤ C * ((r : ℝ) / 2) at hreal
  nlinarith
theorem nXe
    (D : aO g) {f : M → ℝ}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (zO : ∀ x y, |f x - f y| ≤ (g.edist x y).toReal) {x : M}
    (atI : ∀ r : ℝ, 0 < r → ∃ y : M,
      g.edist x y = ENNReal.ofReal r ∧ f y = f x + r) :
    g.inner x (D.gradient f x) (D.gradient f x) = 1 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hnorm := D.g8v (C := 1)
    (by norm_num) (by simpa only [one_mul] using zO)
    ((hf x).mdifferentiableAt (by simp))
  have heq := le_antisymm hnorm (D.sU2 hf atI)
  change ‖D.gradient f x‖ = 1 at heq
  change inner ℝ (D.gradient f x) (D.gradient f x) = 1
  rw [real_inner_self_eq_norm_sq, heq, one_pow]
end PoincareMT.aO
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qb X] [T2Space X] [SecondCountableTopology X]
theorem qlp (A : apE n X) (b : A.alS)
    (t : (apO (A.box b).interval).Point) (x : (A.box b).wA)
    (v : Qa ℝ (Fin n)) :
    cce (ezj A b) t x v =
      bQq A b ((A.box b).tol9 (t, x))
        ((arN (A.box b)).map_source (Set.mem_univ (t, x))) v := by
  apply Subtype.ext
  rw [zpG, iGm, f2o]
  rfl
theorem qkW (A : apE n X) (b : A.alS)
    (t : (apO (A.box b).interval).Point) (x : (A.box b).wA)
    (v w : Qa ℝ (Fin n)) :
    ((mnL (ezj A b)).metric t.val).inner x v w =
      (A.box b).metric (t.val, x) v w := by
  change drh (ezj A b)
    (gNf (A.box b).interval t.val) x v w = _
  rw [j4z]
  change dGy A ((A.box b).tol9 (t, x))
    (cce (ezj A b) t x v)
    (cce (ezj A b) t x w) = _
  rw [qlp, qlp]
  rw [iGo A b ((A.box b).tol9 (t, x))
    ((arN (A.box b)).map_source (Set.mem_univ (t, x)))]
  rw [fqo, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, f2o]
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T2Space M] [SecondCountableTopology M] [Nonempty M]
theorem zqR (g : ℝ → RiemannianMetric n M)
    (I : mO) (hg : RiemannianMetric.ahF g I.domain)
    (b : M) (q : (apO I).Point × byu (n := n) b) :
    mfderiv (gI n) (gI n) (drN g I hg)
        (q.1, aQI b q.2) ((apO I).apD q.1, 0) =
      (bYd (bDF g I hg)).ajt
        (drN g I hg (q.1, aQI b q.2)) := by
  let D := drN g I hg
  let j : (apO I).Point × byu (n := n) b →
      (apO I).Point × M := Prod.map id (aQI b)
  have hj : Ql (gI n) (gI n) ∞ j :=
    contMDiff_fst.prodMk ((eym b).comp contMDiff_snd)
  have hd : mfderiv (gI n) (gI n) j q
      ((apO I).apD q.1, 0) =
      ((apO I).apD q.1, 0) := by
    rw [mfderiv_prodMap mdifferentiableAt_id
      ((eym b q.2).mdifferentiableAt (by simp)), mfderiv_id]
    apply Prod.ext
    · rfl
    · change mfderiv (𝓡 n) (𝓡 n) (aQI b) q.2 0 = 0
      exact map_zero _
  have h := mfderiv_comp_apply q ((D.contMDiff (j q)).mdifferentiableAt (by simp))
    ((hj q).mdifferentiableAt (by simp)) ((apO I).apD q.1, 0)
  rw [hd] at h
  exact h.symm.trans (j4H (bDF g I hg) b q).symm
theorem qlF (g : ℝ → RiemannianMetric n M)
    (I : mO) (hg : RiemannianMetric.ahF g I.domain)
    (p : (apO I).Point × M) :
    mfderiv (gI n) (gI n) (drN g I hg) p
        ((apO I).apD p.1, 0) =
      (bYd (bDF g I hg)).ajt
        (drN g I hg p) := by
  let x : byu (n := n) p.2 :=
    ⟨chartAt (Qa ℝ (Fin n)) p.2 p.2, mem_chart_target _ p.2⟩
  have hx : aQI p.2 x = p.2 :=
    (chartAt (Qa ℝ (Fin n)) p.2).left_inv (mem_chart_source _ p.2)
  have h := zqR g I hg p.2 (p.1, x)
  rw [hx] at h
  exact h
noncomputable def eX0 (g : ℝ → RiemannianMetric n M)
    (I : mO) (hg : RiemannianMetric.ahF g I.domain) :
    auf (bYd (bDF g I hg))
      (apO I) M where
  adn := Subset.rfl
  tol9 := drN g I hg
  embedding := (drN g I hg).toHomeomorph.isEmbedding
  asE := fun _ ↦ rfl
  bAu := fun x ↦ (drN g I hg).contMDiff.comp
    (contMDiff_id.prodMk contMDiff_const)
  bqJ := by
    intro t x
    have h := mfderiv_comp_apply t
      (((drN g I hg).contMDiff (t, x)).mdifferentiableAt (by simp))
      ((contMDiff_id.prodMk contMDiff_const : Ql (𝓡∂ 1) (gI n) ∞
        (fun s : (apO I).Point ↦ (s, x))) t |>.mdifferentiableAt (by simp))
      ((apO I).apD t)
    simp only [id_eq] at h
    rw [mfderiv_prod_left] at h
    exact h.trans (qlF g I hg (t, x))
  smooth := (drN g I hg).contMDiff
  b09 := fun p ↦
    ((drN g I hg).mfderivToContinuousLinearEquiv (by simp) p).injective
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qb X] [T2Space X] [SecondCountableTopology X]
noncomputable def eXX (A : apE n X) (t : ℝ) :
    aFQ (bYd A) t where
  chartedSpace := bhP A t
  isManifold := f2q A t
  t3Space := by
    let : T3Space X := qkZ A
    infer_instance
  abd := @TopologicalSpace.Subtype.secondCountableTopology X _ {p | A.time p = t}
    ‹SecondCountableTopology X›
  measurableSpace := borel _
  borelSpace := by
    change @BorelSpace (bes A.time t) _ (borel (bes A.time t))
    exact @BorelSpace.mk (bes A.time t) _ (borel _) rfl
  aBh := fqs A t
  flD := Topology.IsEmbedding.subtypeVal
  fNn := zqU A t
  aoE := c3F A t
  dQ2 := gNn A t
  metric := zqW A t
  ahN := fun _ _ _ ↦ rfl
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qb X] [T2Space X] [SecondCountableTopology X]
theorem zqr (A : apE n X) (K : mO)
    (γ η : bwn (bYd A) (apO K))
    (s : (apO K).Point) (hs : γ.curve s = η.curve s)
    (t : (apO K).Point) : γ.curve t = η.curve t := by
  let := aAo K
  let := aHZ A
  let E : Set (apO K).Point := {r | γ.curve r = η.curve r}
  have hclosed : IsClosed E := isClosed_eq γ.smooth.continuous η.smooth.continuous
  have hopen : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    obtain ⟨b, hb⟩ := bUv A (γ.curve r)
    let e := arN (A.box b)
    have hη : η.curve r ∈ e.target := hr ▸ hb
    let U : Set (apO K).Point := γ.curve ⁻¹' e.target ∩ η.curve ⁻¹' e.target
    have hU : U ∈ 𝓝 r := ((e.open_target.preimage γ.smooth.continuous).inter
      (e.open_target.preimage η.smooth.continuous)).mem_nhds ⟨hb, hη⟩
    obtain ⟨J, hJ, hrJ, hJn, hJU⟩ := zqn K r hU
    let γ' := j4J dV5 K J hJ γ
    let η' := j4J dV5 K J hJ η
    have hγ' (q : (apO J).Point) : γ'.curve q ∈ e.target := (hJU q).1
    have hη' (q : (apO J).Point) : η'.curve q ∈ e.target := (hJU q).2
    apply Filter.mem_of_superset hJn
    intro q hq
    have hγq : γ.curve q ∈ e.target := hγ' ⟨q.val, hq⟩
    have hηq : η.curve q ∈ e.target := hη' ⟨q.val, hq⟩
    have oD : (e.symm (γ.curve q)).2 = (e.symm (η.curve q)).2 := by
      calc
        _ = (e.symm (γ.curve r)).2 :=
          qlm A J γ' b hγ' ⟨q.val, hq⟩ ⟨r.val, hrJ⟩
        _ = (e.symm (η.curve r)).2 := congrArg (fun p ↦ (e.symm p).2) hr
        _ = (e.symm (η.curve q)).2 :=
          qlm A J η' b hη' ⟨r.val, hrJ⟩ ⟨q.val, hq⟩
    apply e.symm.injOn hγq hηq
    apply Prod.ext _ oD
    apply Subtype.ext
    calc
      _ = A.time (γ.curve q) := eXZ (A.box b) hγq
      _ = q.val := γ.asE q
      _ = A.time (η.curve q) := (η.asE q).symm
      _ = _ := (eXZ (A.box b) hηq).symm
  let : Qy (apO K).Point :=
    isPreconnected_iff_preconnectedSpace.mp (gKH K).isPreconnected
  have hE : E = univ := (show IsClopen E from ⟨hclosed, hopen⟩).eq_univ ⟨s, hs⟩
  have ht : t ∈ E := hE.symm ▸ mem_univ t
  exact ht
theorem qlb (A : apE n X) (K L : mO)
    (γ : bwn (bYd A) (apO K))
    (η : bwn (bYd A) (apO L))
    (s : ℝ) (hsK : s ∈ K.domain) (hsL : s ∈ L.domain)
    (hs : γ.curve ⟨s, hsK⟩ = η.curve ⟨s, hsL⟩)
    (t : ℝ) (htK : t ∈ K.domain) (htL : t ∈ L.domain) :
    γ.curve ⟨t, htK⟩ = η.curve ⟨t, htL⟩ := by
  by_cases hn : (K.domain ∩ L.domain).Nontrivial
  · let J : mO := ⟨K.domain ∩ L.domain, K.ordConnected.inter L.ordConnected, hn⟩
    exact zqr A J
      (j4J dV5 K J inter_subset_left γ)
      (j4J dV5 L J inter_subset_right η)
      ⟨s, hsK, hsL⟩ hs ⟨t, htK, htL⟩
  · have hts : t = s := (Set.not_nontrivial_iff.mp hn) ⟨htK, htL⟩ ⟨hsK, hsL⟩
    subst t
    exact hs
theorem zpO (A : apE n X)
    {C : Type*} [Qb C] (K L : mO)
    (e : a7V (bYd A) (apO K) C)
    (f : a7V (bYd A) (apO L) C)
    (s : ℝ) (hsK : s ∈ K.domain) (hsL : s ∈ L.domain) (source : C → X)
    (he : e.cvJ ⟨s, hsK⟩ source) (hf : f.cvJ ⟨s, hsL⟩ source)
    (t : ℝ) (htK : t ∈ K.domain) (htL : t ∈ L.domain) (x : C) :
    e.tol9 (⟨t, htK⟩, x) = f.tol9 (⟨t, htL⟩, x) :=
  qlb A K L (ma6 e x) (ma6 f x)
    s hsK hsL ((he x).trans (hf x).symm) t htK htL
end Poincare.l9.Realization
end
section
open Set
open scoped ContDiff BigOperators
namespace PoincareMT.M25.abJ
theorem admt
    {E : Type*} [Qf E] [Qn ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {n : ℕ}
    (A B : E) (X : E →ₗ[ℝ] ℝ) (hAB : X A < X B)
    {ε : ℝ} (hε : 0 < ε) (_hε' : ε < 1 / 4)
    {N : ℕ} (hN : 0 < N) (c : Fin N → Fin (n + 1))
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < min (1 / (32 * (N : ℝ))) (ε / 8))
    (lV : ∀ i j : Fin N, i.val + 1 = j.val →
      (c i).castSucc.succ = (c j).castSucc.succ ∨
      ((c j).castSucc.succ ≠ (c i).castSucc.succ ∧
        (c j).castSucc.succ ≠ (finRotate (n + 3)).symm (c i).castSucc.succ ∧
        (c j).castSucc.succ ≠ finRotate (n + 3) (c i).castSucc.succ))
    (H : ℝ → Polygon E (n + 3))
    (cFw : ∀ v, Qq ℝ ∞ (fun t => H t v))
    (cNi : ∀ t, aq8 (H t) ∧ H t 0 = A ∧
      H t (Fin.last (n + 2)) = B ∧ ∀ v, v ≠ 0 → v ≠ Fin.last (n + 2) →
        X A < X (H t v) ∧ X (H t v) < X B)
    (hflat : ∀ t, t ∈ Ioo (-ε) ε ∪ Ioo (1 - ε) (1 + ε) →
      ∀ v, H t v ∈ segment ℝ A B)
    (aQu : ∀ i : Fin N,
      ∀ t ∈ Ioo ((i.val : ℝ) / N - ρ) (((i.val : ℝ) + 1) / N + ρ),
        H t (c i).castSucc.succ ∈ segment ℝ
          (H t ((finRotate (n + 3)).symm (c i).castSucc.succ))
          (H t (finRotate (n + 3) (c i).castSucc.succ))) :
    ∃ η : ℝ, 0 < η ∧ η < ρ / 8 ∧ ∃ J : ℝ × ℝ → Polygon E (n + 3),
      (∀ v, Qq ℝ ∞ (fun z => J z v)) ∧
      (∀ s t, aq8 (J (s, t)) ∧ J (s, t) 0 = A ∧
        J (s, t) (Fin.last (n + 2)) = B ∧
        ∀ v, v ≠ 0 → v ≠ Fin.last (n + 2) →
          X A < X (J (s, t) v) ∧ X (J (s, t) v) < X B) ∧
      (∀ s t, s ≤ 0 → J (s, t) = H t) ∧
      (∀ s t, 1 ≤ s → J (s, t) = J (1, t)) ∧
      (∀ s t, t ≤ ε / 4 ∨ 1 - ε / 4 ≤ t → J (s, t) = H t) ∧
      (∀ s t, ∀ i : Fin N,
        t ∈ Ioo ((i.val : ℝ) / N - ρ) (((i.val : ℝ) + 1) / N + ρ) →
          J (s, t) (c i).castSucc.succ ∈ segment ℝ
            (J (s, t) ((finRotate (n + 3)).symm (c i).castSucc.succ))
            (J (s, t) (finRotate (n + 3) (c i).castSucc.succ))) ∧
      ∀ j : Fin (N + 1), ∀ t, |t - (j.val : ℝ) / N| < η →
        ∀ v, J (1, t) v ∈ segment ℝ A B := by
  classical
  let Good (q : Polygon E (n + 3)) : Prop := aq8 q ∧ q 0 = A ∧
    q (Fin.last (n + 2)) = B ∧ ∀ v, v ≠ 0 → v ≠ Fin.last (n + 2) →
      X A < X (q v) ∧ X (q v) < X B
  let Flat (q : Polygon E (n + 3)) : Prop := ∀ v, q v ∈ segment ℝ A B
  let i7d (q : Polygon E (n + 3)) (i : Fin N) : Prop :=
    q (c i).castSucc.succ ∈ segment ℝ (q ((finRotate (n + 3)).symm (c i).castSucc.succ))
      (q (finRotate (n + 3) (c i).castSucc.succ))
  let W (i : Fin N) := Ioo ((i.val : ℝ) / N - ρ) (((i.val : ℝ) + 1) / N + ρ)
  let τ (j : Fin (N + 1)) : ℝ := j.val / N
  let δ : ℝ := ρ / 8
  let h : ℝ := 1 / N
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := one_div_pos.mpr hNR
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hρε : ρ < ε / 8 := hρ'.trans_le (min_le_right _ _)
  have hρh : ρ < h / 32 := by
    have heq : (1 : ℝ) / (32 * N) = h / 32 := by dsimp [h]; ring
    rw [← heq]
    exact hρ'.trans_le (min_le_left _ _)
  have hstep (a b : ℕ) (hab : a + 1 ≤ b) : (a : ℝ) / N + h ≤ b / N := by
    have hv : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have hd := div_le_div_of_nonneg_right hv hNR.le
    simpa only [add_div] using hd
  have hτ (j : Fin (N + 1)) : 0 ≤ τ j ∧ τ j ≤ 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hNR.le, (div_le_one hNR).mpr ?_⟩
    exact_mod_cast Nat.le_of_lt_succ j.isLt
  have aDB (i j : Fin (N + 1)) (hij : i ≠ j) :
      τ i + h ≤ τ j ∨ τ j + h ≤ τ i := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => hij (Fin.ext he)) with he | he
    · exact Or.inl (hstep i.val j.val he)
    · exact Or.inr (hstep j.val i.val he)
  have acH (i j : Fin (N + 1)) (hij : i ≠ j) (t : ℝ)
      (ht : |t - τ j| < δ) : δ ≤ |t - τ i| := by
    have ht' := abs_lt.mp ht
    rcases aDB i j hij with hs | hs
    · have ha := le_abs_self (t - τ i)
      dsimp [δ] at *
      linarith [ht'.1]
    · have ha := neg_le_abs (t - τ i)
      dsimp [δ] at *
      linarith [ht'.2]
  have agz (j : Fin (N + 1)) : ∃ e : ℝ, 0 < e ∧ e ≤ δ ∧
      ∃ D : ℝ × ℝ → Polygon E (n + 3),
        (∀ v, Qq ℝ ∞ (fun z => D z v)) ∧ (∀ s t, Good (D (s, t))) ∧
        (∀ s t, s ≤ 0 → D (s, t) = H t) ∧
        (∀ s t, 1 ≤ s → D (s, t) = D (1, t)) ∧
        (∀ s t, δ ≤ |t - τ j| → D (s, t) = H t) ∧
        (∀ s t, t ≤ ε / 4 ∨ 1 - ε / 4 ≤ t → D (s, t) = H t) ∧
        (∀ s t i, t ∈ W i → i7d (D (s, t)) i) ∧
        ∀ t, |t - τ j| < e → Flat (D (1, t)) := by
    by_cases hj : ε / 2 ≤ τ j ∧ τ j ≤ 1 - ε / 2
    · have hj0 : 0 < j.val := by
        by_contra he
        have heq : j.val = 0 := by omega
        have hz : τ j = 0 := by simp [τ, heq]
        linarith [hj.1]
      have hjN : j.val < N := by
        by_contra he
        have heq : j.val = N := by omega
        have hz : τ j = 1 := by simp [τ, heq, ne_of_gt hNR]
        linarith [hj.2]
      let l : Fin N := ⟨j.val - 1, by omega⟩
      let r : Fin N := ⟨j.val, hjN⟩
      have hl : (l.val : ℝ) + 1 = j.val := by
        exact_mod_cast (show l.val + 1 = j.val by dsimp [l]; omega)
      have hr : (r.val : ℝ) = j.val := rfl
      obtain ⟨e, he, heδ, D, hDs, hDg, hD0, hD1, aUU, eAp, rUI⟩ :=
        admu hdim A B X hAB H
          cFw cNi (c l) (c r) (lV l r (by dsimp [l, r]; omega))
          (τ j) (show 0 < ρ / 2 by positivity) hδ (by
            intro t ht
            have ht' := abs_le.mp ht
            constructor
            · apply aQu l
              have hb : ((l.val : ℝ) + 1) / N = τ j := by rw [hl]
              have ha : (l.val : ℝ) / N = τ j - h := by
                dsimp [τ, h]
                rw [← hl]
                ring
              exact ⟨by rw [ha]; linarith [ht'.1], by rw [hb]; linarith [ht'.2]⟩
            · apply aQu r
              have ha : (r.val : ℝ) / N = τ j := rfl
              have hb : ((r.val : ℝ) + 1) / N = τ j + h := by dsimp [τ, h, r]; ring
              exact ⟨by rw [ha]; linarith [ht'.1], by rw [hb]; linarith [ht'.2]⟩)
      refine ⟨e, he, heδ.le, D, hDs, hDg, hD0, hD1, aUU, ?_, ?_, eAp⟩
      · intro s t ht
        apply aUU s t
        rcases ht with ht | ht
        · have ha := neg_le_abs (t - τ j)
          dsimp [δ]
          linarith [hj.1]
        · have ha := le_abs_self (t - τ j)
          dsimp [δ]
          linarith [hj.2]
      · intro s t i ht
        by_cases hil : i = l
        · subst i; exact (rUI s t).1 (aQu l t ht)
        · by_cases hir : i = r
          · subst i; exact (rUI s t).2 (aQu r t ht)
          · rw [aUU s t (by
              have hi : i.val + 1 < j.val ∨ j.val < i.val := by
                have hil' : i.val ≠ j.val - 1 := fun hh => hil (Fin.ext hh)
                have hir' : i.val ≠ j.val := fun hh => hir (Fin.ext hh)
                omega
              rcases hi with hi | hi
              · have hs := hstep (i.val + 1) j.val hi
                have ha := neg_le_abs (t - τ j)
                simp only [Nat.cast_add, Nat.cast_one] at hs
                dsimp [W] at ht
                dsimp [δ, τ] at *
                linarith [ht.2]
              · have hs := hstep j.val i.val hi
                have ha := le_abs_self (t - τ j)
                dsimp [W] at ht
                dsimp [δ, τ] at *
                linarith [ht.1])]
            exact aQu i t ht
    · refine ⟨min δ (ε / 8), lt_min hδ (by positivity), min_le_left _ _,
        fun z => H z.2, fun v => (cFw v).comp contDiff_snd,
        fun _ t => cNi t, fun _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ t i ht => aQu i t ht, ?_⟩
      intro t ht
      apply hflat t
      have ht' := abs_lt.mp (ht.trans_le (min_le_right _ _))
      have hτj := hτ j
      by_cases hj0 : τ j < ε / 2
      · exact Or.inl ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      · have hj1 : 1 - ε / 2 < τ j := by
          by_contra he
          exact hj ⟨le_of_not_gt hj0, le_of_not_gt he⟩
        exact Or.inr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  choose e he heδ D hDs hDg hD0 hD1 aUU bMb admv eAp using agz
  let S : Finset ℝ := insert δ (Finset.univ.image e)
  have hS : S.Nonempty := ⟨δ, Finset.mem_insert_self _ _⟩
  have aAO (x : ℝ) (hx : x ∈ S) : 0 < x := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hδ
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact he j
  let η : ℝ := S.min' hS / 2
  have hmin : 0 < S.min' hS := aAO _ (Finset.min'_mem _ _)
  have hη : 0 < η := half_pos hmin
  have hηδ : η < δ := (half_lt_self hmin).trans_le
    (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
  have hηe (j : Fin (N + 1)) : η < e j := (half_lt_self hmin).trans_le
    (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨j, Finset.mem_univ _, rfl⟩)))
  let J : ℝ × ℝ → Polygon E (n + 3) := fun z =>
    ⟨fun v => H z.2 v + ∑ j : Fin (N + 1), (D j z v - H z.2 v)⟩
  have gnA (s t : ℝ) (j : Fin (N + 1)) (ht : |t - τ j| < δ) :
      J (s, t) = D j (s, t) := by
    apply congrArg Polygon.mk
    funext v
    change H t v + ∑ k : Fin (N + 1), (D k (s, t) v - H t v) = _
    rw [Finset.sum_eq_single j]
    · abel
    · intro k _ hkj
      rw [aUU k s t (acH k j hkj t ht), sub_self]
    · simp
  have admw (s t : ℝ) (ht : ∀ j, δ ≤ |t - τ j|) : J (s, t) = H t := by
    apply congrArg Polygon.mk
    funext v
    change H t v + ∑ j : Fin (N + 1), (D j (s, t) v - H t v) = _
    have hz : ∑ j : Fin (N + 1), (D j (s, t) v - H t v) = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [aUU j s t (ht j), sub_self])
    rw [hz, add_zero]
  have kx3 (s t : ℝ) : J (s, t) = H t ∨ ∃ j, J (s, t) = D j (s, t) := by
    by_cases ht : ∃ j, |t - τ j| < δ
    · obtain ⟨j, hj⟩ := ht
      exact Or.inr ⟨j, gnA s t j hj⟩
    · exact Or.inl (admw s t (fun j => le_of_not_gt (fun hj => ht ⟨j, hj⟩)))
  refine ⟨η, hη, hηδ, J, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact ((cFw v).comp contDiff_snd).add (ContDiff.sum (fun j _ =>
      (hDs j v).sub ((cFw v).comp contDiff_snd)))
  · intro s t
    rcases kx3 s t with hh | ⟨j, hh⟩
    · rw [hh]; exact cNi t
    · rw [hh]; exact hDg j s t
  · intro s t hs
    rcases kx3 s t with hh | ⟨j, hh⟩
    · exact hh
    · exact hh.trans (hD0 j s t hs)
  · intro s t hs
    apply congrArg Polygon.mk
    funext v
    change H t v + ∑ j : Fin (N + 1), (D j (s, t) v - H t v) =
      H t v + ∑ j : Fin (N + 1), (D j (1, t) v - H t v)
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hD1 j s t hs]
  · intro s t ht
    rcases kx3 s t with hh | ⟨j, hh⟩
    · exact hh
    · exact hh.trans (bMb j s t ht)
  · intro s t i ht
    rcases kx3 s t with hh | ⟨j, hh⟩
    · rw [hh]; exact aQu i t ht
    · rw [hh]; exact admv j s t i ht
  · intro j t ht
    have eyi := ht.trans (hηe j)
    rw [gnA 1 t j (eyi.trans_le (heδ j))]
    exact eAp j t eyi
end PoincareMT.M25.abJ
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private theorem zGg
    {n : Nat} (W : Real × Qa Real (Fin n) -> Qa Real (Fin n))
    (hW : Qq Real ∞ W) {K : Set (Qa Real (Fin n))}
    (hK : Qm K) (hzero : ∀ t x, x ∉ K -> W (t, x) = 0) :
    ∃ Φ : Real -> Real -> Diffeomorph (𝓡 n) (𝓡 n)
        (Qa Real (Fin n)) (Qa Real (Fin n)) ∞,
      (∀ s x, Φ s s x = x) ∧
      (∀ s, Qq Real ∞ (fun z : Real × Qa Real (Fin n) => Φ s z.1 z.2)) ∧
      (∀ s x t, Qk (fun r => Φ s r x) (W (t, Φ s t x)) t) ∧
      (∀ s t x, x ∉ K -> Φ s t x = x) := by
  let X : Real -> (x : Qa Real (Fin n)) -> Qc (𝓡 n) x :=
    fun t x => W (t, x)
  have hX : Ql (𝓘(Real, Real).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : Real × Qa Real (Fin n) =>
        (⟨z.2, X z.1 z.2⟩ : TangentBundle (𝓡 n) (Qa Real (Fin n)))) := by
    intro z
    apply Bundle.contMDiffWithinAt_totalSpace.2
    refine ⟨contMDiffWithinAt_snd, ?_⟩
    have hw := hW.contDiffWithinAt (s := univ) (x := z)
    have hw' := hw.contMDiffWithinAt
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    convert hw' using 1 <;> first | rfl | simp [X]
  obtain ⟨E, hi, hs, ho, _, hinv⟩ :=
    Poincare.Manifold.soA
      isOpen_univ convex_univ hX.contMDiffOn
      (fun _ _ _ _ => ⟨K, hK, fun t _ x hx => hzero t x hx⟩)
  have hsmooth (s : Real) : Qq Real ∞
      (fun z : Real × Qa Real (Fin n) => E s z.1 z.2) := by
    simpa only [univ_prod_univ, contDiffOn_univ] using hs s (mem_univ s)
  let Φ (s t : Real) : Diffeomorph (𝓡 n) (𝓡 n)
      (Qa Real (Fin n)) (Qa Real (Fin n)) ∞ := {
    toEquiv := {
      toFun := E s t
      invFun := E t s
      left_inv := (hinv s (mem_univ _) t (mem_univ _)).1
      right_inv := (hinv s (mem_univ _) t (mem_univ _)).2 }
    contMDiff_toFun := ((hsmooth s).comp (contDiff_const.prodMk contDiff_id)).contMDiff
    contMDiff_invFun := ((hsmooth t).comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  refine ⟨Φ, fun s x => hi s (mem_univ _) x, hsmooth,
    fun s x t => ho s (mem_univ _) x t (mem_univ _), ?_⟩
  intro s t x hx
  have heq := Poincare.Manifold.fCi isOpen_univ
    (convex_univ (𝕜 := Real)).isPreconnected (hX.of_le (by simp)).contMDiffOn
    (γ := fun r => E s r x) (η := fun _ => x)
    (fun r _ => (ho s (mem_univ _) x r (mem_univ _)).hasFDerivAt.hasMFDerivAt)
    (fun r _ => by
      change HasMFDerivAt _ _ (fun _ : Real => x) r
        ((1 : Real →L[Real] Real).smulRight (W (r, x)))
      rw [hzero r x hx]
      simpa using hasMFDerivAt_const (I := 𝓘(Real, Real)) (I' := 𝓡 n) x r)
    (mem_univ s) (hi s (mem_univ _) x)
  exact heq (mem_univ t)
theorem dr6
    {E : Type*} [Qf E] [Qn Real E]
    [FiniteDimensional Real E] (W : Real × E -> E)
    (hW : Qq Real ∞ W) {K : Set E} (hK : Qm K)
    (hzero : ∀ t x, x ∉ K -> W (t, x) = 0) :
    ∃ Φ : Real -> Real -> Diffeomorph 𝓘(Real, E) 𝓘(Real, E) E E ∞,
      (∀ s x, Φ s s x = x) ∧
      (∀ s, Qq Real ∞ (fun z : Real × E => Φ s z.1 z.2)) ∧
      (∀ s x t, Qk (fun r => Φ s r x) (W (t, Φ s t x)) t) ∧
      (∀ s t x, x ∉ K -> Φ s t x = x) := by
  let n := Module.finrank Real E
  let e : E ≃L[Real] Qa Real (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let V : Real × Qa Real (Fin n) -> Qa Real (Fin n) :=
    fun z => e (W (z.1, e.symm z.2))
  have hV : Qq Real ∞ V :=
    e.contDiff.comp (hW.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)))
  have aNU (t : Real) (x : Qa Real (Fin n)) (hx : x ∉ e '' K) :
      V (t, x) = 0 := by
    have hpre : e.symm x ∉ K := fun h => hx ⟨e.symm x, h, e.apply_symm_apply x⟩
    simp only [V, hzero t (e.symm x) hpre, map_zero]
  obtain ⟨Ψ, hi, hs, ho, hfix⟩ :=
    zGg V hV (hK.image e.continuous) aNU
  let Φ (s t : Real) : Diffeomorph 𝓘(Real, E) 𝓘(Real, E) E E ∞ := {
    toEquiv := e.toEquiv.trans ((Ψ s t).toEquiv.trans e.symm.toEquiv)
    contMDiff_toFun := e.symm.contDiff.contMDiff.comp
      ((Ψ s t).contMDiff.comp e.contDiff.contMDiff)
    contMDiff_invFun := e.symm.contDiff.contMDiff.comp
      ((Ψ s t).symm.contMDiff.comp e.contDiff.contMDiff) }
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro s x
    change e.symm (Ψ s s (e x)) = x
    rw [hi, e.symm_apply_apply]
  · intro s
    exact e.symm.contDiff.comp
      ((hs s).comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)))
  · intro s x t
    change Qk (fun r => e.symm (Ψ s r (e x)))
      (W (t, e.symm (Ψ s t (e x)))) t
    have h := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (ho s (e x) t)
    convert! h using 1
    simp [V]
  · intro s t x hx
    change e.symm (Ψ s t (e x)) = x
    rw [hfix s t (e x) (by simpa only [e.injective.mem_set_image] using hx),
      e.symm_apply_apply]
end Poincare.Manifold.kG
end
end
section
open Set
namespace Geometry.SimplicialComplex
theorem abyz
    {E : Type*} [Qf E] [Qn ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hconn : IsConnected K.space)
    {a b : E} (ha : a ∈ K.space) (hb : b ∈ K.space) (hab : a ≠ b) :
    ∃ (T : Set E) (H : Icc (0 : ℝ) 1 ≃ₜ T),
      c8 ℝ T {a, b} ∧ T ⊆ K.space ∧ H.f8 ∧
      (H ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E) = a ∧
      (H ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E) = b := by
  classical
  obtain ⟨L, hL, hLK, hmarks⟩ := K.abyD hK {a, b}
    (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · rcases Finset.mem_singleton.mp hx with rfl
        exact hb)
  have haL : a ∈ L.vertices := hmarks a (Finset.mem_insert_self a {b})
  have hbL : b ∈ L.vertices := hmarks b
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have abyE : IsConnected L.space := by rwa [hLK.aaN]
  obtain ⟨w, hw⟩ := (L.bns hL abyE).exists_isPath
    ⟨a, haL⟩ ⟨b, hbL⟩
  have hlen : 0 < w.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp
    (SimpleGraph.Walk.not_nil_of_ne (fun h => hab (congrArg Subtype.val h)))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, w.length = n + 1 := ⟨w.length - 1, by omega⟩
  let p : Fin (n + 2) → E := fun i => (w.getVert i.val : E)
  have bMK : Function.Injective p := by
    intro i j hij
    apply Fin.ext
    apply hw.getVert_injOn (by change i.val ≤ w.length; omega)
      (by change j.val ≤ w.length; omega)
    exact Subtype.ext hij
  have u6 (i : Fin (n + 1)) : {p i.castSucc, p i.succ} ∈ L.faces := by
    have h := (w.adj_getVert_succ (i := i.val) (by omega)).2
    change ({w.getVert i.val, w.getVert (i.val + 1)} : Finset L.vertices).map
      (Function.Embedding.subtype _) ∈ L.faces at h
    simpa only [p, Fin.val_castSucc, Fin.val_succ, Finset.map_insert,
      Finset.map_singleton, Function.Embedding.coe_subtype] using h
  have hinter (i j : Fin (n + 1)) :
      segment ℝ (p i.castSucc) (p i.succ) ∩ segment ℝ (p j.castSucc) (p j.succ) ⊆
        convexHull ℝ (({p i.castSucc, p i.succ} : Set E) ∩ {p j.castSucc, p j.succ}) := by
    simpa only [Finset.coe_pair, convexHull_pair] using
      L.inter_subset_convexHull (u6 i) (u6 j)
  have hp0 : p 0 = a := by
    change (w.getVert 0 : E) = a
    rw [w.getVert_zero]
  have hp1 : p (Fin.last (n + 1)) = b := by
    change (w.getVert (n + 1) : E) = b
    rw [← hn, w.getVert_length]
  let T : Set E := ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ)
  have hpair : c8 ℝ T {a, b} := by
    simpa only [hp0, hp1] using ftg p bMK hinter
  have hTK : T ⊆ K.space := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    apply hLK.aaN.subset
    apply L.convexHull_subset_space (u6 i)
    simpa only [Finset.coe_pair, convexHull_pair] using hi
  obtain ⟨H, hH, hH0, hH1⟩ := hpair.aDH hab
  exact ⟨T, H, hpair, hTK, hH, hH0, hH1⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
theorem rbm
    {E : Type*} [Qf E] [Qn ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (b : Icc (0 : ℝ) 1 ≃ₜ K.space)
    (hzero : (b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E) ∈ K.vertices)
    (hone : (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E) ∈ K.vertices) :
    ∃ (n : ℕ) (p : Fin (n + 2) → E),
      Function.Injective p ∧
      p 0 = b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ∧
      p (Fin.last (n + 1)) = b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ ∧
      (∀ i : Fin (n + 1), {p i.castSucc, p i.succ} ∈ K.faces) ∧
      K.space = ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ) ∧
      K.vertices = range p := by
  classical
  let a : E := b ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let c : E := b ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have hac : a ≠ c := by
    intro h
    exact zero_ne_one (congrArg Subtype.val (b.injective (Subtype.ext h)))
  have hrange : range (fun t : Icc (0 : ℝ) 1 => (b t : E)) = K.space := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (b t).property
    · intro hx
      obtain ⟨t, ht⟩ := b.surjective ⟨x, hx⟩
      exact ⟨t, congrArg Subtype.val ht⟩
  have hconn : IsConnected K.space := by
    rw [← hrange]
    exact isConnected_range (continuous_subtype_val.comp b.continuous)
  obtain ⟨w, hw⟩ := (K.bns hK hconn).exists_isPath
    ⟨a, hzero⟩ ⟨c, hone⟩
  have hlen : 0 < w.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp
    (SimpleGraph.Walk.not_nil_of_ne
      (fun h => hac (congrArg (fun z : K.vertices => (z : E)) h)))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, w.length = n + 1 := ⟨w.length - 1, by omega⟩
  let p : Fin (n + 2) → E := fun i => (w.getVert i.val : E)
  have bMK : Function.Injective p := by
    intro i j hij
    apply Fin.ext
    apply hw.getVert_injOn (by change i.val ≤ w.length; omega)
      (by change j.val ≤ w.length; omega)
    exact Subtype.ext hij
  have u6 (i : Fin (n + 1)) : {p i.castSucc, p i.succ} ∈ K.faces := by
    have h := (w.adj_getVert_succ (i := i.val) (by omega)).2
    change ({w.getVert i.val, w.getVert (i.val + 1)} : Finset K.vertices).map
      (Function.Embedding.subtype _) ∈ K.faces at h
    simpa only [p, Fin.val_castSucc, Fin.val_succ, Finset.map_insert,
      Finset.map_singleton, Function.Embedding.coe_subtype] using h
  have hinter (i j : Fin (n + 1)) :
      segment ℝ (p i.castSucc) (p i.succ) ∩ segment ℝ (p j.castSucc) (p j.succ) ⊆
        convexHull ℝ (({p i.castSucc, p i.succ} : Set E) ∩ {p j.castSucc, p j.succ}) := by
    simpa only [Finset.coe_pair, convexHull_pair] using
      K.inter_subset_convexHull (u6 i) (u6 j)
  have hp0 : p 0 = a := by
    change (w.getVert 0 : E) = a
    rw [w.getVert_zero]
  have hp1 : p (Fin.last (n + 1)) = c := by
    change (w.getVert (n + 1) : E) = c
    rw [← hn, w.getVert_length]
  let T : Set E := ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ)
  have hpair : c8 ℝ T {a, c} := by
    simpa only [hp0, hp1] using ftg p bMK hinter
  have hTK : T ⊆ K.space := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact K.convexHull_subset_space (u6 i)
      (by simpa only [Finset.coe_pair, convexHull_pair] using hi)
  obtain ⟨H, _, hH0, hH1⟩ := hpair.aDH hac
  let f : Icc (0 : ℝ) 1 → K.space := fun t => ⟨H t, hTK (H t).property⟩
  have hf : Qz f :=
    (continuous_subtype_val.comp H.continuous).subtype_mk _
  have hfsurj : Function.Surjective f := b.abyC hf
    (Subtype.ext hH0) (Subtype.ext hH1)
  have hcover : K.space = T := by
    apply Subset.antisymm _ hTK
    intro x hx
    obtain ⟨t, ht⟩ := hfsurj ⟨x, hx⟩
    have htx : (H t : E) = x := congrArg Subtype.val ht
    exact htx ▸ (H t).property
  refine ⟨n, p, bMK, hp0, hp1, u6, hcover, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.subset (K.vertices_subset_space hx))
    have hxi : x ∈ ({p i.castSucc, p i.succ} : Finset E) :=
      (K.vertex_mem_convexHull_iff hx (u6 i)).mp
        (by simpa only [Finset.coe_pair, convexHull_pair] using hi)
    rcases Finset.mem_insert.mp hxi with h | h
    · exact ⟨i.castSucc, h.symm⟩
    · exact ⟨i.succ, (Finset.mem_singleton.mp h).symm⟩
  · rintro ⟨i, rfl⟩
    exact (w.getVert i.val).property
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
theorem aes.abv4
    {X E ι : Type*} [Qb X]
    [Qf E] [Qn ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qj X V3} {S T : Set X} {y : X}
    (B : aes e S T y true)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p : E → X} (hp : e5 e p K.space) (hpi : InjOn p K.space)
    (hps : MapsTo p K.space B.chart.source)
    (hpc : MapsTo (B.chart ∘ p) K.space B.coordinates.source)
    (hpS : MapsTo p K.space S) :
    ∃ (δ : ℝ) (F : E × ℝ → X), 0 < δ ∧ δ ≤ 1 / 2 ∧
      e5 e F (K.space ×ˢ I) ∧ InjOn F (K.space ×ˢ I) ∧
      MapsTo F (K.space ×ˢ I) B.chart.source ∧
      MapsTo (B.chart ∘ F) (K.space ×ˢ I) B.coordinates.source ∧
      (∀ x ∈ K.space, F (x, 0) = p x) ∧
      (∀ z ∈ K.space ×ˢ I,
        B.coordinates (B.chart (F z)) = ((B.coordinates (B.chart (p z.1))).1, δ * z.2)) ∧
      (∀ z ∈ K.space ×ˢ I, F z ∈ S ↔ z.2 = 0) ∧
      ∀ z ∈ K.space ×ˢ I, F z ∈ T ↔ p z.1 ∈ T := by
  let q : E → C3 := B.coordinates ∘ B.chart ∘ p
  have hq : fF q K.space :=
    B.bwO.afH
      (hp.gVk B.chart B.compatible K hK subset_rfl hps) hpc
  have cfz : MapsTo q K.space B.coordinates.target :=
    fun x hx => B.coordinates.map_source (hpc hx)
  have fO (x : E) (hx : x ∈ K.space) : (q x).2 = 0 ∧ 0 ≤ (q x).1.2 := by
    have h := (B.bnu (B.chart (p x)) (hpc hx)).mp
      ((B.chart.left_inv (hps hx)).symm ▸ hpS hx)
    exact ⟨h.1, h.2 rfl⟩
  have hqi : InjOn q K.space := by
    intro x hx z hz heq
    exact hpi hx hz (B.chart.injOn (hps hx) (hps hz)
      (B.coordinates.injOn (hpc hx) (hpc hz) heq))
  let c : K.space × I → C3 := fun z => ((q z.1).1, (z.2 : ℝ))
  have hc : Qz c :=
    (continuous_fst.comp (hq.continuousOn.domRestrict.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  have hc0 (x : K.space) : c (x, ⟨0, by norm_num⟩) ∈ B.coordinates.target := by
    have heq : c (x, ⟨0, by norm_num⟩) = q x := Prod.ext rfl (fO x x.property).1.symm
    exact heq.symm ▸ cfz x.property
  obtain ⟨δ, hδ, aqC, aG1⟩ :=
    hc.ciJ B.coordinates.open_target hc0
  let g : E × ℝ → C3 := fun z => ((q z.1).1, δ * z.2)
  have aQG : MapsTo g (K.space ×ˢ I) B.coordinates.target := by
    intro z hz
    have habs : |δ * z.2| ≤ δ := by
      rw [abs_mul, abs_of_pos hδ]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr hz.2) hδ.le).trans_eq (mul_one δ)
    have hI : δ * z.2 ∈ I := by
      obtain ⟨hl, hu⟩ := abs_le.mp habs
      exact ⟨by linarith, by linarith⟩
    exact aG1 ⟨z.1, hz.1⟩ ⟨δ * z.2, hI⟩ habs
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJI, _⟩, _⟩, _⟩ :=
    aa2 (show (-1 : ℝ) < 1 by norm_num)
  let scale : ℝ →ᴬ[ℝ] ℝ := δ • ContinuousAffineMap.id ℝ ℝ
  have jg : fF scale I := ⟨J, hJ, hJI, J.wY scale⟩
  have hg : fF g (K.space ×ˢ I) :=
    (hq.postcomp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap).prodMap jg
  have hgi : InjOn g (K.space ×ˢ I) := by
    intro z hz w hw heq
    have daj := congrArg Prod.fst heq
    have abv5 := congrArg Prod.snd heq
    exact Prod.ext (hqi hz.1 hw.1 (Prod.ext daj
      ((fO z.1 hz.1).1.trans (fO w.1 hw.1).1.symm)))
      (mul_left_cancel₀ hδ.ne' abv5)
  let F : E × ℝ → X := B.chart.symm ∘ B.coordinates.symm ∘ g
  have hsource (z) (hz : z ∈ K.space ×ˢ I) :
      B.coordinates.symm (g z) ∈ B.coordinates.source := B.coordinates.map_target (aQG hz)
  have lC (z) (hz : z ∈ K.space ×ˢ I) :
      B.chart (F z) = B.coordinates.symm (g z) :=
    B.chart.right_inv (B.ayI (hsource z hz))
  have aae (z) (hz : z ∈ K.space ×ˢ I) :
      B.coordinates (B.chart (F z)) = g z := by
    rw [lC z hz, B.coordinates.right_inv (aQG hz)]
  have hF : e5 e F (K.space ×ˢ I) := by
    have hinv := B.bQR.afH hg aQG
    obtain ⟨L, hL, hLs, hLa⟩ := hinv
    rw [← hLs]
    exact iOw e hcover B.chart (fun i => by
      simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm] using (jz V3).symm (B.compatible i))
      L hL ⟨L, hL, rfl, hLa⟩ (fun z hz => B.ayI (hsource z (hLs.subset hz)))
  refine ⟨δ, F, hδ, aqC, hF, ?_, ?_, ?_, ?_, aae, ?_, ?_⟩
  · exact B.chart.symm.injOn.comp (B.coordinates.symm.injOn.comp hgi aQG)
      (fun z hz => B.ayI (hsource z hz))
  · exact fun z hz => B.chart.map_target (B.ayI (hsource z hz))
  · intro z hz
    rw [Function.comp_apply, lC z hz]
    exact hsource z hz
  · intro x hx
    have hg0 : g (x, 0) = q x := Prod.ext rfl (by simpa [g] using (fO x hx).1.symm)
    change B.chart.symm (B.coordinates.symm (g (x, 0))) = p x
    rw [hg0]
    exact (congrArg B.chart.symm (B.coordinates.left_inv (hpc hx))).trans
      (B.chart.left_inv (hps hx))
  · intro z hz
    have h := B.bnu (B.coordinates.symm (g z)) (hsource z hz)
    rw [B.coordinates.right_inv (aQG hz)] at h
    change F z ∈ S ↔ _ at h
    simpa only [g, mul_eq_zero, hδ.ne', false_or, true_implies,
      (fO z.1 hz.1).2, and_true] using h
  · intro z hz
    have h := B.bpz (B.coordinates.symm (g z)) (hsource z hz)
    rw [B.coordinates.right_inv (aQG hz)] at h
    have h0 := B.bpz (B.chart (p z.1)) (hpc hz.1)
    rw [B.chart.left_inv (hps hz.1)] at h0
    exact h.trans h0.symm
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qf E] [Qn ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
omit [FiniteDimensional ℝ E] in
theorem abwA
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ N.vertices) → s ∈ N.faces)
    {p : E} (hp : p ∈ N.vertices) (f : E → C3)
    (hf : (K.jZ p).n9 f)
    (hfi : InjOn f (K.jZ p).space)
    (hint : f p ∈ interior (f '' (K.jZ p).space))
    (adi : ∀ x ∈ (K.jZ p).space,
      x ∈ N.space ↔ 0 ≤ (f x).1.1 ∧ (f x).2 = 0) :
    ∃ (a : E → P2) (U : Set P2),
      (N.jZ p).n9 a ∧ InjOn a (N.jZ p).space ∧
      IsOpen U ∧ a p ∈ U ∧
      a '' (N.jZ p).space ⊆ {z | 0 ≤ z.1} ∧
      U ∩ {z | 0 ≤ z.1} ⊆ a '' (N.jZ p).space ∧
      ∀ x, a x = (f x).1 := by
  let pi : C3 →ᴬ[ℝ] P2 := (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap
  let a : E → P2 := pi ∘ f
  let j : P2 → C3 := fun z => (z, 0)
  let U : Set P2 := j ⁻¹' interior (f '' (K.jZ p).space)
  have hj : Qz j := continuous_id.prodMk continuous_const
  have ab8 := K.f6a N hK hNK kL hp
  have mG0 : N.jZ p ≤ K.jZ p :=
    fun _ hs => ⟨hNK hs.1, hNK hs.2⟩
  have adH {x : E} (hx : x ∈ (N.jZ p).space) : j (a x) = f x := by
    have hz := ((adi x (ab8.subset hx).1).mp (ab8.subset hx).2).2
    exact Prod.ext rfl hz.symm
  have aJo : p ∈ (N.jZ p).space := by
    apply (N.jZ p).vertices_subset_space
    have a7e : {p} ∈ N.faces := hp
    exact ⟨a7e, by simpa using a7e⟩
  have hfN : (N.jZ p).n9 f := fun s hs => hf s (mG0 hs)
  refine ⟨a, U, hfN.postcomp pi, ?_,
    isOpen_interior.preimage hj, ?_, ?_, ?_, fun _ => rfl⟩
  · intro x hx y hy he
    exact hfi (ab8.subset hx).1 (ab8.subset hy).1
      ((adH hx).symm.trans ((congrArg j he).trans (adH hy)))
  · change j (a p) ∈ interior (f '' (K.jZ p).space)
    rwa [adH aJo]
  · rintro z ⟨x, hx, rfl⟩
    exact ((adi x (ab8.subset hx).1).mp (ab8.subset hx).2).1
  · rintro z ⟨hzU, hzpos⟩
    obtain ⟨x, hx, hfx⟩ := interior_subset hzU
    have hxN : x ∈ N.space := (adi x hx).mpr (by
      rw [hfx]
      exact ⟨hzpos, rfl⟩)
    refine ⟨x, ab8.symm.subset ⟨hx, hxN⟩, ?_⟩
    exact congrArg Prod.fst hfx
theorem abwx
    (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    {p : E} (hps : p ∈ s) (a : E → P2)
    (ha : (K.jZ p).n9 a) (hai : InjOn a (K.jZ p).space) :
    s.card ≤ 3 := by
  have hsS : s ∈ (K.jZ p).faces :=
    ⟨hs, by simpa [Finset.insert_eq_of_mem hps] using hs⟩
  simpa using ha.cwR hai hsS
theorem abwy
    (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    {p : E} (hps : p ∈ s) (a : E → P2)
    (ha : (K.jZ p).n9 a) (hai : InjOn a (K.jZ p).space)
    (hzero : ∀ x ∈ (K.jZ p).space, (a x).1 = 0) : s.card ≤ 2 := by
  let pi : P2 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have hb : (K.jZ p).n9 (pi ∘ a) := ha.postcomp pi
  have hbi : InjOn (pi ∘ a) (K.jZ p).space := by
    intro x hx y hy hxy
    exact hai hx hy (Prod.ext ((hzero x hx).trans (hzero y hy).symm) hxy)
  have hsS : s ∈ (K.jZ p).faces :=
    ⟨hs, by simpa [Finset.insert_eq_of_mem hps] using hs⟩
  simpa using hb.cwR hbi hsS
theorem abwF {S U : Set P2}
    (hU : IsOpen U) (hUS : U ∩ {z | 0 ≤ z.1} ⊆ S)
    {x : P2} (hxU : x ∈ U) (hx : 0 ≤ x.1) : x ∈ closure (interior S) := by
  have an3 : x ∈ closure ({z : P2 | 0 < z.1}) := by
    rw [show {z : P2 | 0 < z.1} = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) by ext z; simp]
    rw [closure_prod_eq, closure_Ioi, closure_univ]
    exact ⟨hx, mem_univ _⟩
  apply closure_mono (s := U ∩ {z : P2 | 0 < z.1}) ?_ (hU.inter_closure ⟨hxU, an3⟩)
  exact interior_maximal (fun z hz => hUS ⟨hz.1, (show 0 < z.1 from hz.2).le⟩)
    (hU.inter (isOpen_lt continuous_const continuous_fst))
theorem abwG
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite)
    {s : Finset P2} (hs : s ∈ K.faces) {U : Set P2} (hU : IsOpen U)
    (kF : K.space ⊆ {z | 0 ≤ z.1})
    (hUS : U ∩ {z | 0 ≤ z.1} ⊆ K.space)
    (nZ : (convexHull ℝ (s : Set P2) ∩ U).Nonempty) :
    ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3 := by
  obtain ⟨x, hxs, hxU⟩ :=
    (convex_convexHull ℝ (s : Set P2)).cwx hU nZ
  have clC := kF (K.convexHull_subset_space hs (intrinsicInterior_subset hxs))
  obtain ⟨t, ht, htc, hxt⟩ := K.ftb hK
    (abwF hU hUS hxU clC)
  refine ⟨t, ht, K.aIr hs ht hxs hxt, ?_⟩
  simpa using htc
theorem abwH
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces) {p : E} (hps : p ∈ s)
    (a : E → P2) (ha : (K.jZ p).n9 a)
    (hai : InjOn a (K.jZ p).space)
    {U : Set P2} (hU : IsOpen U) (hpU : a p ∈ U)
    (kF : a '' (K.jZ p).space ⊆ {z | 0 ≤ z.1})
    (hUS : U ∩ {z | 0 ≤ z.1} ⊆ a '' (K.jZ p).space) :
    ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3 := by
  classical
  let S := K.jZ p
  have hsS : s ∈ S.faces := ⟨hs, by simpa [Finset.insert_eq_of_mem hps] using hs⟩
  let J := ha.afc hai
  have hJ := ha.apx hai (bnr hK p)
  have hsJ : s.image a ∈ J.faces :=
    (ha.aNm hai (S.subset_space hsS)).mpr hsS
  have hJs : J.space = a '' S.space := ha.akX hai
  obtain ⟨t, ht, hst, htc⟩ := J.abwG hJ hsJ hU
    (hJs.symm ▸ kF) (hJs.symm ▸ hUS)
    ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), hpU⟩
  rw [ha.aq0 hai] at ht
  obtain ⟨t, ht, rfl⟩ := ht
  refine ⟨t, ht.1, ?_, ?_⟩
  · intro x hxs
    obtain ⟨y, hyt, hyx⟩ := Finset.mem_image.mp (hst (Finset.mem_image.mpr ⟨x, hxs, rfl⟩))
    exact hai (S.subset_space ht hyt) (S.subset_space hsS hxs) hyx ▸ hyt
  · exact (Finset.card_image_iff.mpr (hai.mono (S.subset_space ht))).symm.trans htc
theorem abwC
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    {p : E} (hps : p ∈ s) (a : E → P2)
    (ha : (K.jZ p).n9 a) (hai : InjOn a (K.jZ p).space)
    {U : Set P2} (hU : IsOpen U) (hpU : a p ∈ U)
    (kF : a '' (K.jZ p).space ⊆ {z | 0 ≤ z.1})
    (hUS : U ∩ {z | 0 ≤ z.1} ⊆ a '' (K.jZ p).space)
    (hzero : ∀ x ∈ s, (a x).1 = 0) :
    (K.aaQ s).vertices.ncard = 1 := by
  classical
  let S := K.jZ p
  have hsS : s ∈ S.faces := ⟨hs, by simpa [Finset.insert_eq_of_mem hps] using hs⟩
  obtain ⟨t, ht, hst, htc⟩ := K.abwH hK hs hps
    a ha hai hU hpU kF hUS
  have htS : t ∈ S.faces := ⟨ht, by simpa [Finset.insert_eq_of_mem (hst hps)] using ht⟩
  let J := ha.afc hai
  have hsJ : s.image a ∈ J.faces :=
    (ha.aNm hai (S.subset_space hsS)).mpr hsS
  have htJ : t.image a ∈ J.faces :=
    (ha.aNm hai (S.subset_space htS)).mpr htS
  have dH3 : (s.image a).card = Module.finrank ℝ P2 := by
    rw [Finset.card_image_iff.mpr (hai.mono (S.subset_space hsS)), hs2]
    simp
  have mHb : (t.image a).card = Module.finrank ℝ P2 + 1 := by
    rw [Finset.card_image_iff.mpr (hai.mono (S.subset_space htS)), htc]
    simp
  let ell : P2 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  have f6D : J.space ⊆ {z | 0 ≤ ell z} := by
    rw [ha.akX hai]
    exact kF
  have bCu : ∀ x ∈ convexHull ℝ (s.image a : Set P2), ell x = 0 := by
    have hv : EqOn ell.toAffineMap (AffineMap.const ℝ P2 0) (s.image a : Set P2) := by
      intro z hz
      obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.mp hz
      exact hzero x hxs
    exact fun x hx => AffineMap.eqOn_affineSpan hv (convexHull_subset_affineSpan _ hx)
  have hc := J.kdy hsJ dH3 htJ
    (Finset.image_subset_image hst) mHb ell (1, 0) rfl f6D bCu
  rw [ha.bYK hai hsS] at hc
  have ace : S.aaQ s = K.aaQ s := by
    rw [show S = K.ags {p} from (K.bUL p).symm]
    exact K.coZ (Finset.singleton_subset_iff.mpr hps)
  rwa [ace] at hc
theorem abwE
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    {p : E} (hps : p ∈ s) (a : E → P2)
    (ha : (K.jZ p).n9 a) (hai : InjOn a (K.jZ p).space)
    {U : Set P2} (hU : IsOpen U) (hpU : a p ∈ U)
    (hUS : U ∩ {z | 0 ≤ z.1} ⊆ a '' (K.jZ p).space)
    (hppos : 0 < (a p).1) :
    (K.aaQ s).vertices.ncard = 2 := by
  classical
  let S := K.jZ p
  have hsS : s ∈ S.faces := ⟨hs, by simpa [Finset.insert_eq_of_mem hps] using hs⟩
  let J := ha.afc hai
  have hJ := ha.apx hai (bnr hK p)
  have hsJ : s.image a ∈ J.faces :=
    (ha.aNm hai (S.subset_space hsS)).mpr hsS
  have dH3 : (s.image a).card = Module.finrank ℝ P2 := by
    rw [Finset.card_image_iff.mpr (hai.mono (S.subset_space hsS)), hs2]
    simp
  have aMk : a p ∈ interior J.space := by
    rw [ha.akX hai]
    exact interior_maximal (fun z hz => hUS ⟨hz.1, (show 0 < z.1 from hz.2).le⟩)
      (hU.inter (isOpen_lt continuous_const continuous_fst)) ⟨hpU, hppos⟩
  have hc := J.coY hJ hsJ dH3
    ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), aMk⟩
  rw [ha.bYK hai hsS] at hc
  have ace : S.aaQ s = K.aaQ s := by
    rw [show S = K.ags {p} from (K.bUL p).symm]
    exact K.coZ (Finset.singleton_subset_iff.mpr hps)
  rwa [ace] at hc
end Geometry.SimplicialComplex
end
section
open Set PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
theorem klW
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
    ∃ P : SimpleGraph J.vertices, P ≤ J.lJ.pZ ∧ P.IsTree ∧
      ∃ D : SimpleGraph (Triangle A),
        D ≤ ayq A P ∧ D.IsTree ∧
        ∃ L : Finset (Edge A),
          (∀ e, e ∈ L ↔ ∃ s : (ayq A P).edgeSet,
            (br2 A P
              (K.f8B C k9) s).val = e ∧
              s.val ∉ D.edgeSet) ∧
          (∀ e ∈ L, ¬bEb A P e) ∧
          Nat.card J.vertices + Nat.card (Triangle A) + L.card = Nat.card (Edge A) + 2 := by
  classical
  let J := K.abX C
  let : Fintype J.vertices :=
    (J.asy (hK.subset (K.aqj C))).fintype
  have gbd : ∀ p ∈ K.vertices,
      (K.aaQ {p}).lJ.pZ.Preconnected := by
    intro p hp
    exact ((K.aaQ {p}).bns
      (SimplicialComplex.cwM hK _) (abz p hp)).preconnected
  exact J.lJ.rdH
    (K.gTN C)
    (K.f8B C k9)
    (K.khA C hpure gbd)
end Geometry.SimplicialComplex
end
section
open Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abt9
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R K : Set X}
    (hR : j3 e R) (beF : IsConnected R)
    (j6 : bKn R)
    (hK : IsCompact K) (a89 : IsConnected K) (hKR : K ⊆ R) :
    ∃ (L : Set X) (x : R), (x : X) ∉ K ∧
      IsCompact L ∧ IsConnected L ∧ K ⊆ L ∧ L ⊆ R ∧
      let U := connectedComponentIn ((Subtype.val : R → X) ⁻¹' K)ᶜ x
      IsOpen U ∧ IsConnected U ∧
        (Subtype.val : R → X) ⁻¹' L = Uᶜ ∧
        frontier ((Subtype.val : R → X) ⁻¹' L) ⊆
          frontier ((Subtype.val : R → X) ⁻¹' K) ∧
        ∀ P : Set X, (Subtype.val : R → X) ⁻¹' P ⊆
            interior ((Subtype.val : R → X) ⁻¹' K) →
          (Subtype.val : R → X) ⁻¹' P ⊆
            interior ((Subtype.val : R → X) ⁻¹' L) := by
  let : ConnectedSpace R := isConnected_iff_connectedSpace.mp beF
  let : LocallyPathConnectedSpace R := hR.locallyPathConnectedSpace
  let k : Set R := (Subtype.val : R → X) ⁻¹' K
  have hrange : K ⊆ range (Subtype.val : R → X) := by
    simpa only [Subtype.range_coe] using hKR
  have hk : IsCompact k :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK hrange
  have himage : (Subtype.val : R → X) '' k = K :=
    image_preimage_eq_of_subset hrange
  have abua : IsConnected k := by
    refine ⟨?_, Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
    · obtain ⟨a, ha⟩ := a89.nonempty
      exact ⟨⟨a, hKR ha⟩, ha⟩
    · rw [himage]
      exact a89.isPreconnected
  obtain ⟨x, hx, hopen, hconn, hkU, czN, abub, cW, _, _⟩ :=
    j6.abt0 hk abua
  let U := connectedComponentIn kᶜ x
  let L : Set X := (Subtype.val : R → X) '' Uᶜ
  have hpre : (Subtype.val : R → X) ⁻¹' L = Uᶜ := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      have heq : z = y := Subtype.ext hzy
      simpa only [heq] using hz
    · intro hy
      exact ⟨y, hy, rfl⟩
  refine ⟨L, x, hx, czN.image continuous_subtype_val,
    abub.image _ continuous_subtype_val.continuousOn, ?_, ?_,
    hopen, hconn, hpre, ?_, ?_⟩
  · intro y hy
    exact ⟨⟨y, hKR hy⟩, hkU hy, rfl⟩
  · rintro y ⟨z, _, rfl⟩
    exact z.property
  · rw [hpre, frontier_compl]
    exact cW
  · intro P hP
    rw [hpre]
    exact hP.trans (interior_mono hkU)
end PoincareMT.aY
end
section
namespace PreAbstractSimplicialComplex.afK
open Classical
variable {V : Type*} [Fintype V] (A : PreAbstractSimplicialComplex V)
  (P : SimpleGraph V)
  (k9 : ∀ e : Edge A, (azV A e).card = 2)
noncomputable def dJI {u v : Triangle A}
    (w : (ayq A P).Walk u v) : Edge A → ZMod 2 :=
  match w with
  | .nil => 0
  | .cons h p =>
    Pi.single (br2 A P k9 ⟨s(_, _), h⟩).val 1 +
      dJI p
theorem abA1 {u v : Triangle A}
    (h : (ayq A P).Adj u v) :
    ak5 A
        (Pi.single (br2 A P k9 ⟨s(u, v), h⟩).val 1) =
      Pi.single u 1 + Pi.single v 1 := by
  classical
  ext t
  rw [q7R]
  have hmem :
      (br2 A P k9 ⟨s(u, v), h⟩).val.val ⊆ t.val ↔
        t = u ∨ t = v := by
    have hc := mW8 A P k9 ⟨s(u, v), h⟩
    have hm := congrArg (fun s : Finset (Triangle A) => t ∈ s) hc
    simpa only [azV, Finset.mem_filter, Finset.mem_univ, true_and,
      Sym2.mem_toFinset, Sym2.mem_iff] using Iff.of_eq hm
  simp only [hmem]
  by_cases hu : t = u <;> by_cases hv : t = v
  · exact (h.ne (hu.symm.trans hv)).elim
  · simp [hu, h.ne]
  · simp [hv, h.ne.symm]
  · simp [hu, hv]
theorem abA2 {u v : Triangle A}
    (w : (ayq A P).Walk u v) :
    ak5 A (dJI A P k9 w) =
      Pi.single u 1 + Pi.single v 1 := by
  induction w with
  | nil => ext t; simp [dJI, CharTwo.add_self_eq_zero]
  | @cons u v w h p ih =>
    rw [dJI, map_add, abA1, ih]
    ext t
    simp only [Pi.add_apply]
    calc
      _ = Pi.single u 1 t +
          ((Pi.single v 1 t + Pi.single v 1 t) + Pi.single w 1 t) := by abel_nf
      _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]
theorem abAY {u : Triangle A}
    (w : (ayq A P).Walk u u) :
    ak5 A (dJI A P k9 w) = 0 := by
  rw [abA2]
  ext t
  exact CharTwo.add_self_eq_zero _
theorem abA0 {u v : Triangle A}
    (w : (ayq A P).Walk u v) (e : Edge A)
    (he : bEb A P e) : dJI A P k9 w e = 0 := by
  classical
  induction w with
  | nil => rfl
  | @cons u v w h p ih =>
    have hne : (br2 A P k9 ⟨s(u, v), h⟩).val ≠ e := by
      intro hEq
      exact (br2 A P k9 ⟨s(u, v), h⟩).property
        (hEq.symm ▸ he)
    simp [dJI, Ne.symm hne, ih]
theorem abA3 {u v : Triangle A}
    (w : (ayq A P).Walk u v)
    (s : (ayq A P).edgeSet) :
    dJI A P k9 w
      (br2 A P k9 s).val =
        (w.edges.count s.val : ZMod 2) := by
  classical
  induction w with
  | nil => simp [dJI]
  | @cons u v w h p ih =>
    have heq :
        (br2 A P k9 ⟨s(u, v), h⟩).val =
          (br2 A P k9 s).val ↔ s(u, v) = s.val := by
      constructor
      · intro he
        exact congrArg Subtype.val
          ((br2 A P k9).injective (Subtype.ext he))
      · intro he
        exact congrArg (fun r => (br2 A P k9 r).val)
          (Subtype.ext he)
    by_cases hs : s(u, v) = s.val
    · have hl := heq.mpr hs
      simp [dJI, ih, SimpleGraph.Walk.edges_cons, hs, add_comm]
    · have hl := mt heq.mp hs
      simp [dJI, Ne.symm hl, ih, SimpleGraph.Walk.edges_cons, hs]
theorem abAZ {u v : Triangle A}
    (w : (ayq A P).Walk u v) (hw : w.IsTrail)
    (s : (ayq A P).edgeSet) (hs : s.val ∈ w.edges) :
    dJI A P k9 w
      (br2 A P k9 s).val = 1 := by
  rw [abA3, hw.count_edges_eq_one hs]
  rfl
end PreAbstractSimplicialComplex.afK
end
section
open scoped BigOperators
open PreAbstractSimplicialComplex.afK
namespace AbstractSimplicialComplex
def aqM {V : Type*} [DecidableEq V] (number : V → ℕ)
    (s e : Finset V) : ZMod 2 :=
  ∑ v ∈ s \ e, ((s.filter (fun w => number w < number v)).card : ZMod 2)
end AbstractSimplicialComplex
end
section
open Set
namespace PoincareMT.aY.dO
theorem abpK
    {E : Type*} [Qb E] {S A M C B0 B1 K : Set E}
    (hA : IsClosed A) (hM : IsClosed M) (hC : IsClosed C)
    (hAM : Disjoint A M) (hMC : Disjoint M C) (hAC : Disjoint A C)
    (hcover : ((A ∪ M) ∪ C) ∪ (B0 ∪ B1) = S)
    (hK : IsConnected K) (hKS : K ⊆ S) (hKB : Disjoint K (B0 ∪ B1)) :
    (K ⊆ A ∧ Disjoint K M ∧ Disjoint K C) ∨
      (K ⊆ M ∧ Disjoint K A ∧ Disjoint K C) ∨
      (K ⊆ C ∧ Disjoint K A ∧ Disjoint K M) := by
  have hsub : K ⊆ (A ∪ M) ∪ C := by
    intro x hx
    rcases hcover.symm.subset (hKS hx) with h | h
    · exact h
    · exact (Set.disjoint_left.mp hKB hx h).elim
  have iRZ : Disjoint A (M ∪ C) := disjoint_union_right.mpr ⟨hAM, hAC⟩
  have hMAC : Disjoint M (A ∪ C) := disjoint_union_right.mpr ⟨hAM.symm, hMC⟩
  have hCAM : Disjoint C (A ∪ M) := disjoint_union_right.mpr ⟨hAC.symm, hMC.symm⟩
  obtain ⟨x, hx⟩ := hK.nonempty
  rcases hsub hx with (hxA | hxM) | hxC
  · have hKA := gUY hA (hM.union hC) iRZ
      hK.isPreconnected (by simpa only [union_assoc] using hsub) ⟨x, hx, hxA⟩
    exact Or.inl ⟨hKA, hAM.mono_left hKA, hAC.mono_left hKA⟩
  · have hKM := gUY hM (hA.union hC) hMAC
      hK.isPreconnected (by simpa only [union_left_comm, union_assoc] using hsub) ⟨x, hx, hxM⟩
    exact Or.inr (Or.inl ⟨hKM, hAM.symm.mono_left hKM, hMC.mono_left hKM⟩)
  · have hKC := gUY hC (hA.union hM) hCAM
      hK.isPreconnected (by simpa only [union_comm C] using hsub) ⟨x, hx, hxC⟩
    exact Or.inr (Or.inr ⟨hKC, hAC.symm.mono_left hKC, hMC.symm.mono_left hKC⟩)
end PoincareMT.aY.dO
end
