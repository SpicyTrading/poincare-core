/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Sphere
import PoincareCore.Part119
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ContDiffOn
local notation:max "Qe" => ContMDiffOn
local notation:max "Qf" => ContDiffAt
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => ChartedSpace
local notation:max "Qi" => DifferentiableAt
local notation:max "Qj" => IsManifold
local notation:max "Qk" => HasDerivAt
local notation:max "Ql" => ContMDiffAt
local notation:max "Qm" => ContDiff
local notation:max "Qn" => NormedSpace
local notation:max "Qo" => IsCompact
local notation:max "Qp" => MeasurableSpace
local notation:max "Qq" => ContMDiff
local notation:max "Qr" => OpenPartialHomeomorph
local notation:max "Qs" => HasCompactSupport
local notation:max "Qt" => LocallyCompactSpace
local notation:max "Qu" => ContinuousOn
local notation:max "Qv" => BorelSpace
local notation:max "Qw" => TendstoUniformlyOn
local notation:max "Qx" => MDifferentiableAt
local notation:max "Qy" => UniqueDiffOn
local notation:max "Qz" => LinearIndependent
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {Y : Type u} [Qc Y] [T2Space Y] [RegularSpace Y]
  [Qt Y]
theorem aeS7
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (hDY : ∀ L : Set Y, Qo L → aTK L 3)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (alY : ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
      ∃ c : aiG B 3, ∀ z : Y, ∀ hz : z ∈ B,
        ahH (singleton_subset_iff.mpr hz) 3 c = ade z)
    [Qt ↥(U ∩ V)] [Qt ↥(U ∪ V)] :
    bJW
        (an8 (U ∪ V) hDY (hU.union hV))
        (akm (hU.union hV) ade)
        (an9 (hU.union hV) ade alY) ≫
      cNL U V hU hV 1 =
    cFQ U V hU hV 1 ≫
      a7q
        (an8 (U ∩ V) hDY (hU.inter hV))
        (akm (hU.inter hV) ade)
        (an9 (hU.inter hV) ade alY) := by
  apply eGF 1
  intro P
  obtain ⟨AB, hP⟩ := g5k U V hU hV P
  let A := AB.1
  let B := AB.2
  let gka : (P : Set ↥(U ∪ V)) ⊆
      (bim U V hU hV A B : Set ↥(U ∪ V)) :=
    hP
  rw [← Category.assoc, slW]
  rw [← Category.assoc,
    gj6 U V hU hV 1 P A B hP]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro phi
  simp only [ModuleCat.comp_apply]
  let K0 : Compacts (↥(U ∪ V)) :=
    A.map (aMQ U V hU)
      (aMQ U V hU).continuous
  let L0 : Compacts (↥(U ∪ V)) :=
    B.map (aMb U V hV)
      (aMb U V hV).continuous
  have hP' : P ≤ K0 ⊔ L0 := by
    simpa [K0, L0, bim] using hP
  let dLP : (P : Set ↥(U ∪ V)) ⊆ (K0 ∪ L0 : Set ↥(U ∪ V)) := hP'
  have hK0 : IsClosed (K0 : Set ↥(U ∪ V)) := K0.isCompact.isClosed
  have hL0 : IsClosed (L0 : Set ↥(U ∪ V)) := L0.isCompact.isClosed
  have eXK : (K0 : Set ↥(U ∪ V)) ⊆ bKC U V := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact a.property
  have gkb : (L0 : Set ↥(U ∪ V)) ⊆ bKD U V := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := hx
    exact b.property
  have cLb := slY
    dLP
    (aBO
      (an8 (U ∪ V) hDY (hU.union hV))
      (akm (hU.union hV) ade)
      (bim U V hU hV A B)
      (an9 (hU.union hV) ade alY)) phi
  have arT :
      ahH dLP 3
          (aBO
            (an8 (U ∪ V) hDY (hU.union hV))
            (akm (hU.union hV) ade)
            (bim U V hU hV A B)
            (an9 (hU.union hV) ade alY)) =
        aBO
          (an8 (U ∪ V) hDY (hU.union hV))
          (akm (hU.union hV) ade) P
          (an9 (hU.union hV) ade alY) := by
    have h := fBZ
      (an8 (U ∪ V) hDY (hU.union hV))
      (akm (hU.union hV) ade)
      (an9 (hU.union hV) ade alY) hP'
    simpa [bim, K0, L0] using h
  rw [arT] at cLb
  have nT := aeTd
    (X := ↥(U ∪ V))
    (bKC U V) (K0 : Set ↥(U ∪ V))
    (bKD U V) (L0 : Set ↥(U ∪ V))
    (djh U V hU)
    (dji U V hV)
    hK0 hL0 eXK gkb (eme U V)
    (aBO
      (an8 (U ∪ V) hDY (hU.union hV))
      (akm (hU.union hV) ade)
      (bim U V hU hV A B)
      (an9 (hU.union hV) ade alY))
    ((arR dLP 1).hom phi)
  have cTx := congrArg
    (bRE
      (cqA U V) 1).hom nT
  change (cNL U V hU hV 1).hom
      (djn (P : Set ↥(U ∪ V))ᶜ
        (aBO
          (an8 (U ∪ V) hDY (hU.union hV))
          (akm (hU.union hV) ade) P
        (an9 (hU.union hV) ade alY)) phi) = _
  rw [cLb.symm]
  rw [cd1]
  change _ =
    (a7q
      (an8 (U ∩ V) hDY (hU.inter hV))
      (akm (hU.inter hV) ade)
      (an9 (hU.inter hV) ade alY)).hom
      ((cNQ
        (bKF U V hU)
        (cXP U V hU hV)
        (c6U U V hU hV A B)
        (eGH U V hU hV A B) 2).hom
        ((bN5
          (A.map (aMQ U V hU)
            (aMQ U V hU).continuous : Set ↥(U ∪ V))
          (B.map (aMb U V hV)
            (aMb U V hV).continuous : Set ↥(U ∪ V))
          (Compacts.isCompact _).isClosed (Compacts.isCompact _).isClosed 1).hom
    ((arR gka 1).hom phi)))
  have hcap := aeSl
    (an8 (U ∩ V) hDY (hU.inter hV))
    (akm (hU.inter hV) ade)
    (an9 (hU.inter hV) ade alY)
    (bKF U V hU)
    (cXP U V hU hV)
    (c6U U V hU hV A B)
    (eGH U V hU hV A B)
    ((bN5
      (A.map (aMQ U V hU)
        (aMQ U V hU).continuous : Set ↥(U ∪ V))
      (B.map (aMb U V hV)
        (aMb U V hV).continuous : Set ↥(U ∪ V))
      (Compacts.isCompact _).isClosed (Compacts.isCompact _).isClosed 1).hom
      ((arR gka 1).hom phi))
  let eI := bRE
    (cqA U V) 1
  let zI :=
    (c6W ((K0 : Set ↥(U ∪ V)) ∩ (L0 : Set ↥(U ∪ V)))
      (bKC U V ∩ bKD U V)
      (hK0.inter hL0) (IsOpen.inter (djh U V hU)
        (dji U V hV))
      (inter_subset_inter eXK gkb) 3).inv
      (ahH
        (inter_subset_left.trans subset_union_left :
          (K0 : Set ↥(U ∪ V)) ∩ (L0 : Set ↥(U ∪ V)) ⊆
            (K0 : Set ↥(U ∪ V)) ∪ (L0 : Set ↥(U ∪ V))) 3
        (aBO
          (an8 (U ∪ V) hDY (hU.union hV))
          (akm (hU.union hV) ade)
          (bim U V hU hV A B)
          (an9 (hU.union hV) ade alY)))
  have nJ3 : gka = dLP := by
    apply Subsingleton.elim
  let t := bKF U V hU
  let ht := cXP U V hU hV
  let R := c6U U V hU hV A B
  let I := djg U V
  let eC : C(I, ↥(U ∩ V)) := cqA U V
  let cI := homologyMap
    (ao1
      (bpP
        ((K0 : Set ↥(U ∪ V)) ∩ (L0 : Set ↥(U ∪ V)))
        (djg U V))) 2
    ((bN5 (K0 : Set ↥(U ∪ V)) (L0 : Set ↥(U ∪ V))
      hK0 hL0 1).hom ((arR dLP 1).hom phi))
  let emm := cqC
    ((Subtype.val : (djg U V) → ↥(U ∪ V)) ⁻¹'
      (K0 ∩ L0 : Set ↥(U ∪ V))ᶜ) zI cI
  let jc9 : Set I := (Subtype.val : I → ↥(U ∪ V)) ⁻¹'
    ((K0 : Set ↥(U ∪ V)) ∩ (L0 : Set ↥(U ∪ V)))ᶜ
  let gkc : Set (↥(U ∩ V)) := t ⁻¹' (R : Set ↥(U ∪ V))ᶜ
  have cXQ : Set.MapsTo eC jc9 gkc := by
    intro x hx
    change t (eC x) ∉ (R : Set ↥(U ∪ V))
    intro hRx
    apply hx
    change (x : ↥(U ∪ V)) ∈ (R : Set ↥(U ∪ V))
    have cRE : (t (eC x) : ↥(U ∪ V)) = (x : ↥(U ∪ V)) := by
      rfl
    rw [← cRE]
    exact hRx
  have hchain :
      aqg eC cXQ ≫ cxP t (R : Set ↥(U ∪ V)) =
        bpP (R : Set ↥(U ∪ V)) I := by
    change aqg eC cXQ ≫
      aqg t (show Set.MapsTo t gkc (R : Set ↥(U ∪ V))ᶜ from fun _ hx => hx) = _
    rw [diD]
    rw [bpP]
    congr 1
  have ays := congrArg (fun g => homologyMap (ao1 g) 2) hchain
  rw [buJ, homologyMap_comp] at ays
  let c0 := (bN5 (K0 : Set ↥(U ∪ V))
      (L0 : Set ↥(U ∪ V)) hK0 hL0 1).hom
      ((arR dLP 1).hom phi)
  let cCH := homologyMap
    (ao1 (cxP t (R : Set ↥(U ∪ V)))) 2 c0
  have hmap := slX eC cXQ zI cCH
  let gkd := homologyMap
    (ao1 (bpP (R : Set ↥(U ∪ V)) I)) 2 c0
  have nJ4 : homologyMap (ao1 (aqg eC cXQ)) 2 cCH = gkd := by
    have h := congrArg (fun g => g c0) ays
    change (homologyMap (ao1 (aqg eC cXQ)) 2)
        ((homologyMap (ao1 (cxP t (R : Set ↥(U ∪ V)))) 2) c0) =
      (homologyMap (ao1 (bpP (R : Set ↥(U ∪ V)) I)) 2) c0 at h
    simpa [cCH, gkd] using h
  have nJ5 : gkd = cI := by
    rfl
  have hcI : homologyMap (ao1 (aqg eC cXQ)) 2 cCH = cI :=
    nJ4.trans nJ5
  have drS : (R : Set ↥(U ∪ V)) ⊆ Set.range t := by
    change (c6U U V hU hV A B : Set ↥(U ∪ V)) ⊆
      Set.range (bKF U V hU)
    exact eGH U V hU hV A B
  have aAg (K : Compacts ↥(U ∩ V)) :
      homologyMap (aFZ t ht.injective (K : Set ↥(U ∩ V))) 3
        (aBO
          (an8 (U ∩ V) hDY (hU.inter hV))
          (akm (hU.inter hV) ade) K
          (an9 (hU.inter hV) ade alY)) =
      aBO
        (an8 (U ∪ V) hDY (hU.union hV))
        (akm (hU.union hV) ade)
        (K.map t t.continuous)
        (an9 (hU.union hV) ade alY) := by
    simpa [t, ht] using
      (slR U V hU hV
        hDY ade alY K)
  have nJ6 := sk9
    (an8 (U ∩ V) hDY (hU.inter hV))
    (an8 (U ∪ V) hDY (hU.union hV))
    (akm (hU.inter hV) ade)
    (akm (hU.union hV) ade)
    (an9 (hU.inter hV) ade alY)
    (an9 (hU.union hV) ade alY)
    t ht aAg R drS
  let : IsIso (homologyMap (cxP t (R : Set ↥(U ∪ V))) 3) :=
    sk7 t ht R drS 3
  have nJ7 :
      homologyMap (aP0
        (show (R : Set ↥(U ∪ V)) ⊆
          (bim U V hU hV A B : Set ↥(U ∪ V)) from
          inter_subset_left.trans subset_union_left)) 3
        (aBO
          (an8 (U ∪ V) hDY (hU.union hV))
          (akm (hU.union hV) ade)
          (bim U V hU hV A B)
          (an9 (hU.union hV) ade alY)) =
      aBO
        (an8 (U ∪ V) hDY (hU.union hV))
        (akm (hU.union hV) ade) R
        (an9 (hU.union hV) ade alY) := by
    exact fBZ _ _ _
      (show R ≤ bim U V hU hV A B from
        inter_subset_left.trans subset_union_left)
  have hopen :
      homologyMap (bpP (R : Set ↥(U ∪ V)) I) 3 zI =
        aBO
          (an8 (U ∪ V) hDY (hU.union hV))
          (akm (hU.union hV) ade) R
          (an9 (hU.union hV) ade alY) := by
    have he := (c6W
      ((K0 : Set ↥(U ∪ V)) ∩ (L0 : Set ↥(U ∪ V)))
      (bKC U V ∩ bKD U V)
      (hK0.inter hL0)
      (IsOpen.inter (djh U V hU)
        (dji U V hV))
      (inter_subset_inter eXK gkb) 3).inv_hom_id_apply
      (ahH
        (show (K0 : Set ↥(U ∪ V)) ∩ (L0 : Set ↥(U ∪ V)) ⊆
          (K0 : Set ↥(U ∪ V)) ∪ (L0 : Set ↥(U ∪ V)) from
          inter_subset_left.trans subset_union_left) 3
        (aBO
          (an8 (U ∪ V) hDY (hU.union hV))
          (akm (hU.union hV) ade)
          (bim U V hU hV A B)
          (an9 (hU.union hV) ade alY)))
    have hhe := he.trans nJ7
    change homologyMap (bpP (R : Set ↥(U ∪ V)) I) 3 zI = _ at hhe
    exact hhe
  have bLH :
      homologyMap (aqg eC cXQ) 3 zI =
        aBO
          (an8 (U ∩ V) hDY (hU.inter hV))
          (akm (hU.inter hV) ade)
          (b4d t ht R drS)
          (an9 (hU.inter hV) ade alY) := by
    apply (ModuleCat.mono_iff_injective
      (homologyMap (cxP t (R : Set ↥(U ∪ V))) 3)).mp inferInstance
    rw [← ConcreteCategory.comp_apply, ← homologyMap_comp, hchain]
    exact hopen.trans nJ6.symm
  have nJ8 : emm = cqC jc9 zI
      (homologyMap (ao1 (aqg eC cXQ)) 2 cCH) := by
    rw [hcI]
  calc
    _ = eI.hom emm := by
      change (ConcreteCategory.hom eI.hom)
          ((cNk
            (bKC U V) (bKD U V)
            (djh U V hU)
            (dji U V hV)
            (eme U V) 1).hom _ ) =
        (ConcreteCategory.hom eI.hom) emm
      simpa [emm, R, I, cI, zI, eI, ConcreteCategory.comp_apply,
        ModuleCat.comp_apply] using cTx
    _ = _ := by
      rw [nJ3] at hcap
      rw [hcap]
      change homologyMap (aju.map (TopCat.ofHom eC)) 1 emm = _
      rw [nJ8]
      change _ = cqC gkc
        (aBO
          (an8 (U ∩ V) hDY (hU.inter hV))
          (akm (hU.inter hV) ade)
          (b4d t ht R drS)
          (an9 (hU.inter hV) ade alY)) cCH
      have hmap' := hmap
      rw [bLH] at hmap'
      exact hmap'
end Poincare.Topology
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {Y : Type u} [Qc Y] [T2Space Y] [RegularSpace Y]
  [Qt Y]
theorem aeS1
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (hDY : ∀ L : Set Y, Qo L → aTK L 3)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (alY : ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
      ∃ c : aiG B 3, ∀ z : Y, ∀ hz : z ∈ B,
        ahH (singleton_subset_iff.mpr hz) 3 c = ade z)
    [Qt ↥(U ∩ V)] [Qt ↥(U ∪ V)] :
    a7q
        (an8 (U ∪ V) hDY (hU.union hV))
        (akm (hU.union hV) ade)
        (an9 (hU.union hV) ade alY) ≫
      cNL U V hU hV 0 =
    -(cFQ U V hU hV 2 ≫
      beP
        (an8 (U ∩ V) hDY (hU.inter hV))
        (akm (hU.inter hV) ade)
        (an9 (hU.inter hV) ade alY)) := by
  apply eGF 2
  intro P
  obtain ⟨AB, hP⟩ := g5k U V hU hV P
  let A := AB.1
  let B := AB.2
  let gka : (P : Set ↥(U ∪ V)) ⊆
      (bim U V hU hV A B : Set ↥(U ∪ V)) :=
    hP
  rw [← Category.assoc, nJM]
  rw [Preadditive.comp_neg, ← Category.assoc,
    gj6 U V hU hV 2 P A B hP]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro phi
  simp only [ConcreteCategory.comp_apply]
  let K0 : Compacts (↥(U ∪ V)) :=
    A.map (aMQ U V hU)
      (aMQ U V hU).continuous
  let L0 : Compacts (↥(U ∪ V)) :=
    B.map (aMb U V hV)
      (aMb U V hV).continuous
  have hP' : P ≤ K0 ⊔ L0 := by
    simpa [K0, L0, bim] using hP
  let dLP : (P : Set ↥(U ∪ V)) ⊆ (K0 ∪ L0 : Set ↥(U ∪ V)) := hP'
  have hK0 : IsClosed (K0 : Set ↥(U ∪ V)) := K0.isCompact.isClosed
  have hL0 : IsClosed (L0 : Set ↥(U ∪ V)) := L0.isCompact.isClosed
  have eXK : (K0 : Set ↥(U ∪ V)) ⊆ bKC U V := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact a.property
  have gkb : (L0 : Set ↥(U ∪ V)) ⊆ bKD U V := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := hx
    exact b.property
  have cLb := slP
    dLP
    (aBO
      (an8 (U ∪ V) hDY (hU.union hV))
      (akm (hU.union hV) ade)
      (bim U V hU hV A B)
      (an9 (hU.union hV) ade alY)) phi
  have arT :
      ahH dLP 3
          (aBO
            (an8 (U ∪ V) hDY (hU.union hV))
            (akm (hU.union hV) ade)
            (bim U V hU hV A B)
            (an9 (hU.union hV) ade alY)) =
        aBO
          (an8 (U ∪ V) hDY (hU.union hV))
          (akm (hU.union hV) ade) P
          (an9 (hU.union hV) ade alY) := by
    have h := fBZ
      (an8 (U ∪ V) hDY (hU.union hV))
      (akm (hU.union hV) ade)
      (an9 (hU.union hV) ade alY) hP'
    simpa [bim, K0, L0] using h
  rw [arT] at cLb
  have nT := aeS2
    (X := ↥(U ∪ V))
    (bKC U V) (K0 : Set ↥(U ∪ V))
    (bKD U V) (L0 : Set ↥(U ∪ V))
    (djh U V hU)
    (dji U V hV)
    hK0 hL0 eXK gkb (eme U V)
    (aBO
      (an8 (U ∪ V) hDY (hU.union hV))
      (akm (hU.union hV) ade)
      (bim U V hU hV A B)
      (an9 (hU.union hV) ade alY))
    ((arR dLP 2).hom phi)
  have cTx := congrArg
    (bRE
      (cqA U V) 0).hom nT
  change (cNL U V hU hV 0).hom
      (cqC (P : Set ↥(U ∪ V))ᶜ
        (aBO
          (an8 (U ∪ V) hDY (hU.union hV))
          (akm (hU.union hV) ade) P
        (an9 (hU.union hV) ade alY)) phi) = _
  rw [cLb.symm]
  rw [cd1]
  change _ =
    -((beP
      (an8 (U ∩ V) hDY (hU.inter hV))
      (akm (hU.inter hV) ade)
      (an9 (hU.inter hV) ade alY)).hom
      ((cNQ
        (bKF U V hU)
        (cXP U V hU hV)
        (c6U U V hU hV A B)
        (eGH U V hU hV A B) 3).hom
        ((bN5
          (A.map (aMQ U V hU)
            (aMQ U V hU).continuous : Set ↥(U ∪ V))
          (B.map (aMb U V hV)
            (aMb U V hV).continuous : Set ↥(U ∪ V))
          (Compacts.isCompact _).isClosed (Compacts.isCompact _).isClosed 2).hom
    ((arR gka 2).hom phi))))
  have hcap := aeSm
    (an8 (U ∩ V) hDY (hU.inter hV))
    (akm (hU.inter hV) ade)
    (an9 (hU.inter hV) ade alY)
    (bKF U V hU)
    (cXP U V hU hV)
    (c6U U V hU hV A B)
    (eGH U V hU hV A B)
    ((bN5
      (A.map (aMQ U V hU)
        (aMQ U V hU).continuous : Set ↥(U ∪ V))
      (B.map (aMb U V hV)
        (aMb U V hV).continuous : Set ↥(U ∪ V))
      (Compacts.isCompact _).isClosed (Compacts.isCompact _).isClosed 2).hom
      ((arR gka 2).hom phi))
  let eI := bRE
    (cqA U V) 0
  let zI :=
    (c6W ((K0 : Set ↥(U ∪ V)) ∩ (L0 : Set ↥(U ∪ V)))
      (bKC U V ∩ bKD U V)
      (hK0.inter hL0) (IsOpen.inter (djh U V hU)
        (dji U V hV))
      (inter_subset_inter eXK gkb) 3).inv
      (ahH
        (inter_subset_left.trans subset_union_left :
          (K0 : Set ↥(U ∪ V)) ∩ (L0 : Set ↥(U ∪ V)) ⊆
            (K0 : Set ↥(U ∪ V)) ∪ (L0 : Set ↥(U ∪ V))) 3
        (aBO
          (an8 (U ∪ V) hDY (hU.union hV))
          (akm (hU.union hV) ade)
          (bim U V hU hV A B)
          (an9 (hU.union hV) ade alY)))
  have nJ3 : gka = dLP := by
    apply Subsingleton.elim
  let t := bKF U V hU
  let ht := cXP U V hU hV
  let R := c6U U V hU hV A B
  let I := djg U V
  let eC : C(I, ↥(U ∩ V)) := cqA U V
  let cI := homologyMap
    (ao1
      (bpP
        ((K0 : Set ↥(U ∪ V)) ∩ (L0 : Set ↥(U ∪ V)))
        (djg U V))) 3
    ((bN5 (K0 : Set ↥(U ∪ V)) (L0 : Set ↥(U ∪ V))
      hK0 hL0 2).hom ((arR dLP 2).hom phi))
  let emm := cxQ
    ((Subtype.val : (djg U V) → ↥(U ∪ V)) ⁻¹'
      (K0 ∩ L0 : Set ↥(U ∪ V))ᶜ) zI cI
  let jc9 : Set I := (Subtype.val : I → ↥(U ∪ V)) ⁻¹'
    ((K0 : Set ↥(U ∪ V)) ∩ (L0 : Set ↥(U ∪ V)))ᶜ
  let gkc : Set (↥(U ∩ V)) := t ⁻¹' (R : Set ↥(U ∪ V))ᶜ
  have cXQ : Set.MapsTo eC jc9 gkc := by
    intro x hx
    change t (eC x) ∉ (R : Set ↥(U ∪ V))
    intro hRx
    apply hx
    change (x : ↥(U ∪ V)) ∈ (R : Set ↥(U ∪ V))
    have cRE : (t (eC x) : ↥(U ∪ V)) = (x : ↥(U ∪ V)) := by
      rfl
    rw [← cRE]
    exact hRx
  have hchain :
      aqg eC cXQ ≫ cxP t (R : Set ↥(U ∪ V)) =
        bpP (R : Set ↥(U ∪ V)) I := by
    change aqg eC cXQ ≫
      aqg t (show Set.MapsTo t gkc (R : Set ↥(U ∪ V))ᶜ from fun _ hx => hx) = _
    rw [diD]
    rw [bpP]
    congr 1
  have ays := congrArg (fun g => homologyMap (ao1 g) 3) hchain
  rw [buJ, homologyMap_comp] at ays
  let c0 := (bN5 (K0 : Set ↥(U ∪ V))
      (L0 : Set ↥(U ∪ V)) hK0 hL0 2).hom
      ((arR dLP 2).hom phi)
  let cCH := homologyMap
    (ao1 (cxP t (R : Set ↥(U ∪ V)))) 3 c0
  have hmap := slQ eC cXQ zI cCH
  let gkd := homologyMap
    (ao1 (bpP (R : Set ↥(U ∪ V)) I)) 3 c0
  have nJ4 : homologyMap (ao1 (aqg eC cXQ)) 3 cCH = gkd := by
    have h := congrArg (fun g => g c0) ays
    change (homologyMap (ao1 (aqg eC cXQ)) 3)
        ((homologyMap (ao1 (cxP t (R : Set ↥(U ∪ V)))) 3) c0) =
      (homologyMap (ao1 (bpP (R : Set ↥(U ∪ V)) I)) 3) c0 at h
    simpa [cCH, gkd] using h
  have nJ5 : gkd = cI := by
    rfl
  have hcI : homologyMap (ao1 (aqg eC cXQ)) 3 cCH = cI :=
    nJ4.trans nJ5
  have drS : (R : Set ↥(U ∪ V)) ⊆ Set.range t := by
    change (c6U U V hU hV A B : Set ↥(U ∪ V)) ⊆
      Set.range (bKF U V hU)
    exact eGH U V hU hV A B
  have aAg (K : Compacts ↥(U ∩ V)) :
      homologyMap (aFZ t ht.injective (K : Set ↥(U ∩ V))) 3
        (aBO
          (an8 (U ∩ V) hDY (hU.inter hV))
          (akm (hU.inter hV) ade) K
          (an9 (hU.inter hV) ade alY)) =
      aBO
        (an8 (U ∪ V) hDY (hU.union hV))
        (akm (hU.union hV) ade)
        (K.map t t.continuous)
        (an9 (hU.union hV) ade alY) := by
    simpa [t, ht] using
      (slR U V hU hV
        hDY ade alY K)
  have nJ6 := sk9
    (an8 (U ∩ V) hDY (hU.inter hV))
    (an8 (U ∪ V) hDY (hU.union hV))
    (akm (hU.inter hV) ade)
    (akm (hU.union hV) ade)
    (an9 (hU.inter hV) ade alY)
    (an9 (hU.union hV) ade alY)
    t ht aAg R drS
  let : IsIso (homologyMap (cxP t (R : Set ↥(U ∪ V))) 3) :=
    sk7 t ht R drS 3
  have nJ7 :
      homologyMap (aP0
        (show (R : Set ↥(U ∪ V)) ⊆
          (bim U V hU hV A B : Set ↥(U ∪ V)) from
          inter_subset_left.trans subset_union_left)) 3
        (aBO
          (an8 (U ∪ V) hDY (hU.union hV))
          (akm (hU.union hV) ade)
          (bim U V hU hV A B)
          (an9 (hU.union hV) ade alY)) =
      aBO
        (an8 (U ∪ V) hDY (hU.union hV))
        (akm (hU.union hV) ade) R
        (an9 (hU.union hV) ade alY) := by
    exact fBZ _ _ _
      (show R ≤ bim U V hU hV A B from
        inter_subset_left.trans subset_union_left)
  have hopen :
      homologyMap (bpP (R : Set ↥(U ∪ V)) I) 3 zI =
        aBO
          (an8 (U ∪ V) hDY (hU.union hV))
          (akm (hU.union hV) ade) R
          (an9 (hU.union hV) ade alY) := by
    have he := (c6W
      ((K0 : Set ↥(U ∪ V)) ∩ (L0 : Set ↥(U ∪ V)))
      (bKC U V ∩ bKD U V)
      (hK0.inter hL0)
      (IsOpen.inter (djh U V hU)
        (dji U V hV))
      (inter_subset_inter eXK gkb) 3).inv_hom_id_apply
      (ahH
        (show (K0 : Set ↥(U ∪ V)) ∩ (L0 : Set ↥(U ∪ V)) ⊆
          (K0 : Set ↥(U ∪ V)) ∪ (L0 : Set ↥(U ∪ V)) from
          inter_subset_left.trans subset_union_left) 3
        (aBO
          (an8 (U ∪ V) hDY (hU.union hV))
          (akm (hU.union hV) ade)
          (bim U V hU hV A B)
          (an9 (hU.union hV) ade alY)))
    have hhe := he.trans nJ7
    change homologyMap (bpP (R : Set ↥(U ∪ V)) I) 3 zI = _ at hhe
    exact hhe
  have bLH :
      homologyMap (aqg eC cXQ) 3 zI =
        aBO
          (an8 (U ∩ V) hDY (hU.inter hV))
          (akm (hU.inter hV) ade)
          (b4d t ht R drS)
          (an9 (hU.inter hV) ade alY) := by
    apply (ModuleCat.mono_iff_injective
      (homologyMap (cxP t (R : Set ↥(U ∪ V))) 3)).mp inferInstance
    rw [← ConcreteCategory.comp_apply, ← homologyMap_comp, hchain]
    exact hopen.trans nJ6.symm
  have nJ8 : emm = cxQ jc9 zI
      (homologyMap (ao1 (aqg eC cXQ)) 3 cCH) := by
    rw [hcI]
  calc
    _ = -eI.hom emm := by
      change (ConcreteCategory.hom eI.hom)
          ((cNk
            (bKC U V) (bKD U V)
            (djh U V hU)
            (dji U V hV)
            (eme U V) 0).hom _ ) =
        -(ConcreteCategory.hom eI.hom) emm
      simpa [emm, R, I, cI, zI, eI, ConcreteCategory.comp_apply,
        ModuleCat.comp_apply, map_neg] using cTx
    _ = _ := by
      rw [nJ3] at hcap
      rw [hcap]
      apply congrArg Neg.neg
      change homologyMap (aju.map (TopCat.ofHom eC)) 0 emm = _
      rw [nJ8]
      change _ = cxQ gkc
        (aBO
          (an8 (U ∩ V) hDY (hU.inter hV))
          (akm (hU.inter hV) ade)
          (b4d t ht R drS)
          (an9 (hU.inter hV) ade alY)) cCH
      have hmap' := hmap
      rw [bLH] at hmap'
      exact hmap'
end Poincare.Topology
end
end
section
set_option maxHeartbeats 1600000
open scoped Manifold ContDiff Bundle BigOperators Topology
noncomputable section
universe u
namespace PoincareMT.anS
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem adY5 (p : M) {x : M}
    (hx : x ∈ (chartAt E p).source) :
    mfderiv 𝓘(ℝ, E) (𝓡 n) (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p x) =
      (mfderiv (𝓡 n) 𝓘(ℝ, E) (extChartAt (𝓡 n) p) x).inverse := by
  have hs : x ∈ (extChartAt (𝓡 n) p).source := by
    simpa only [extChartAt_source] using hx
  have hleft := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hs
  have hright := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hs
  have yQ := (ContinuousLinearMap.inverse_eq hleft hright).symm
  change (mfderivWithin 𝓘(ℝ, E) (𝓡 n) (extChartAt (𝓡 n) p).symm
      (Set.range (𝓡 n)) (extChartAt (𝓡 n) p x) : E →L[ℝ] E) =
      (mfderiv (𝓡 n) 𝓘(ℝ, E) (extChartAt (𝓡 n) p) x : E →L[ℝ] E).inverse at yQ
  change (mfderiv 𝓘(ℝ, E) (𝓡 n) (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p x) : E →L[ℝ] E) =
      (mfderiv (𝓡 n) 𝓘(ℝ, E) (extChartAt (𝓡 n) p) x : E →L[ℝ] E).inverse
  simpa using yQ
theorem nzq (p : M) (f : M → ℝ) {x : M}
    (hx : x ∈ (chartAt E p).source)
    (hf : Qx (𝓡 n) 𝓘(ℝ, ℝ) f x) (a : Fin n) :
    mvfderiv (𝓡 n) f x (oX p a x) =
      fderiv ℝ (fun z => f ((extChartAt (𝓡 n) p).symm z))
        (extChartAt (𝓡 n) p x) ((PiLp.basisFun 2 ℝ (Fin n)) a) := by
  have hs : x ∈ (extChartAt (𝓡 n) p).source := by
    simpa only [extChartAt_source] using hx
  have ht := (extChartAt (𝓡 n) p).map_source hs
  have wL : (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p x) = x :=
    (extChartAt (𝓡 n) p).left_inv hs
  have hi : Qx 𝓘(ℝ, E) (𝓡 n) (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p x) := by
    apply mdifferentiableWithinAt_univ.mp
    simpa using mdifferentiableWithinAt_extChartAt_symm ht
  have hcomp := mvfderiv_comp_apply_of_eq (extChartAt (𝓡 n) p x) hf hi wL
    ((PiLp.basisFun 2 ℝ (Fin n)) a)
  calc
    _ = mvfderiv (𝓡 n) f x
        ((mfderiv 𝓘(ℝ, E) (𝓡 n) (extChartAt (𝓡 n) p).symm
          (extChartAt (𝓡 n) p x)) ((PiLp.basisFun 2 ℝ (Fin n)) a)) := by
      rw [adY5 p hx]
      rfl
    _ = mvfderiv 𝓘(ℝ, E) (f ∘ (extChartAt (𝓡 n) p).symm)
        (extChartAt (𝓡 n) p x) ((PiLp.basisFun 2 ℝ (Fin n)) a) := hcomp.symm
    _ = _ := by
      simp [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace, Function.comp_def] <;>
        rfl
def bTv (g : RiemannianMetric n M) (p : M) (z : E) :
    Matrix (Fin n) (Fin n) ℝ :=
  (aq6 g (oX p) ((extChartAt (𝓡 n) p).symm z)).value
theorem o8i
    (g : RiemannianMetric n M) (p : M) {x : M}
    (hx : x ∈ (chartAt E p).source) :
    (aq6 g (oX p) x).value =
      bTv g p (extChartAt (𝓡 n) p x) := by
  have hs : x ∈ (extChartAt (𝓡 n) p).source := by
    simpa only [extChartAt_source] using hx
  simp only [bTv, (extChartAt (𝓡 n) p).left_inv hs]
theorem o73
    (g : RiemannianMetric n M) (p : M) {x : M}
    (hx : x ∈ (chartAt E p).source) (a i j : Fin n) :
    (aq6 g (oX p) x).first a i j =
      fderiv ℝ (fun z => bTv g p z i j)
        (extChartAt (𝓡 n) p x) ((PiLp.basisFun 2 ℝ (Fin n)) a) := by
  have hF (k : Fin n) := (aXO p k).contMDiffAt
    ((chartAt E p).open_source.mem_nhds hx)
  have hvalue := gBV g (oX p) hF
  have hentry := contMDiffAt_pi_space.mp (contMDiffAt_pi_space.mp hvalue i) j
  exact nzq p
    (fun y => g.inner y (oX p i y) (oX p j y)) hx
    (hentry.mdifferentiableAt (by simp)) a
theorem v0T
    (g : RiemannianMetric n M) (p : M) {x : M}
    (hx : x ∈ (chartAt E p).source) (a b i j : Fin n) :
    (aq6 g (oX p) x).second a b i j =
      fderiv ℝ (fun z => fderiv ℝ (fun w => bTv g p w i j) z
        ((PiLp.basisFun 2 ℝ (Fin n)) b))
        (extChartAt (𝓡 n) p x) ((PiLp.basisFun 2 ℝ (Fin n)) a) := by
  have hs : x ∈ (extChartAt (𝓡 n) p).source := by
    simpa only [extChartAt_source] using hx
  have ht := (extChartAt (𝓡 n) p).map_source hs
  have hF (k : Fin n) := (aXO p k).contMDiffAt
    ((chartAt E p).open_source.mem_nhds hx)
  have fO := jIZ g (oX p) hF b i j
  have o9 := nzq p
    (fun y => (aq6 g (oX p) y).first b i j) hx
    (fO.mdifferentiableAt (by simp)) a
  have htarget : (extChartAt (𝓡 n) p).target ∈ 𝓝 (extChartAt (𝓡 n) p x) := by
    simpa using extChartAt_target_mem_nhdsWithin_of_mem ht
  have ae3 :
      (fun z => (aq6 g (oX p)
        ((extChartAt (𝓡 n) p).symm z)).first b i j) =ᶠ[𝓝 (extChartAt (𝓡 n) p x)]
      (fun z => fderiv ℝ (fun w => bTv g p w i j) z
        ((PiLp.basisFun 2 ℝ (Fin n)) b)) := by
    filter_upwards [htarget] with z hz
    have hy : (extChartAt (𝓡 n) p).symm z ∈ (chartAt E p).source := by
      simpa only [extChartAt_source] using (extChartAt (𝓡 n) p).map_target hz
    have h := o73 g p hy b i j
    simpa only [(extChartAt (𝓡 n) p).right_inv hz] using h
  calc
    _ = fderiv ℝ (fun z => (aq6 g (oX p)
        ((extChartAt (𝓡 n) p).symm z)).first b i j)
        (extChartAt (𝓡 n) p x) ((PiLp.basisFun 2 ℝ (Fin n)) a) := o9
    _ = _ := congrArg (fun L : E →L[ℝ] ℝ => L ((PiLp.basisFun 2 ℝ (Fin n)) a))
      ae3.fderiv_eq
end PoincareMT.anS
end
end
section
set_option maxHeartbeats 2400000
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
noncomputable section
universe u
namespace PoincareMT.fjv
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
def bxd (g : RiemannianMetric n M)
    (F : Fin n → (x : M) → Qb (𝓡 n) x) (i : Fin n) (x : M) :
    Qb (𝓡 n) x :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  InnerProductSpace.gramSchmidt ℝ (fun j => F j x) i
def gh4 (g : RiemannianMetric n M)
    (F : Fin n → (x : M) → Qb (𝓡 n) x) (i : Fin n) (x : M) :
    Qb (𝓡 n) x :=
  (Real.sqrt (g.inner x (bxd g F i x) (bxd g F i x)))⁻¹ •
    bxd g F i x
theorem r7O (g : RiemannianMetric n M)
    (F : Fin n → (x : M) → Qb (𝓡 n) x) (x : M)
    (hF : Qz ℝ (fun j => F j x)) (i : Fin n) :
    bxd g F i x ≠ 0 := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact InnerProductSpace.gramSchmidt_ne_zero i hF
theorem adYD (g : RiemannianMetric n M)
    (F : Fin n → (x : M) → Qb (𝓡 n) x) (i : Fin n) (x : M) :
    bxd g F i x = F i x -
      ∑ j ∈ Finset.Iio i,
        (g.inner x (bxd g F j x) (F i x) /
          g.inner x (bxd g F j x) (bxd g F j x)) •
            bxd g F j x := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply eq_sub_iff_add_eq.mpr
  have h := InnerProductSpace.gramSchmidt_def'' ℝ (fun j => F j x) i
  change bxd g F i x +
    (∑ j ∈ Finset.Iio i,
      (inner ℝ (bxd g F j x) (F i x) /
        inner ℝ (bxd g F j x) (bxd g F j x)) •
          bxd g F j x) = F i x
  simpa only [bxd, real_inner_self_eq_norm_sq,
    RCLike.ofReal_real_eq_id, id_eq] using h.symm
theorem nzn {s : Set M} {f : M → ℝ}
    (hf : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ f s) (hzero : ∀ x ∈ s, f x ≠ 0) :
    Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => (f x)⁻¹) s := by
  intro x hx
  exact ((contDiffAt_inv ℝ (hzero x hx)).contMDiffAt).comp_contMDiffWithinAt x (hf x hx)
theorem r7M {s : Set M} {f : M → ℝ}
    (hf : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ f s) (hzero : ∀ x ∈ s, f x ≠ 0) :
    Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => Real.sqrt (f x)) s := by
  intro x hx
  exact (Real.contDiffAt_sqrt (hzero x hx)).contMDiffAt.comp_contMDiffWithinAt x (hf x hx)
theorem adYE (g : RiemannianMetric n M)
    (F : Fin n → (x : M) → Qb (𝓡 n) x) {U : Set M}
    (hF : ∀ i, Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (F i)) U)
    (hlin : ∀ x ∈ U, Qz ℝ (fun i => F i x)) (i : Fin n) :
    Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (bxd g F i)) U := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  induction i using Fin.strong_induction_on with
  | h i ih =>
      have hterm (j : Fin n) (hj : j ∈ Finset.Iio i) :
          Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
            (T% (fun x =>
              (g.inner x (bxd g F j x) (F i x) /
                g.inner x (bxd g F j x) (bxd g F j x)) •
                  bxd g F j x)) U := by
        have hs := ih j (Finset.mem_Iio.mp hj)
        have hden : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞
            (fun x => g.inner x (bxd g F j x) (bxd g F j x)) U :=
          hs.inner_bundle hs
        have hnonzero : ∀ x ∈ U,
            g.inner x (bxd g F j x) (bxd g F j x) ≠ 0 :=
          fun x hx => ne_of_gt (g.pos x _ (r7O g F x (hlin x hx) j))
        have hnum : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞
            (fun x => g.inner x (bxd g F j x) (F i x)) U :=
          hs.inner_bundle (hF i)
        have hcoef : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞
            (fun x => g.inner x (bxd g F j x) (F i x) /
              g.inner x (bxd g F j x) (bxd g F j x)) U := by
          simpa only [Pi.smul_apply, smul_eq_mul, Pi.mul_def, div_eq_mul_inv] using
            hnum.smul (nzn hden hnonzero)
        exact hcoef.smul_section hs
      have hsum := ContMDiffOn.sum_section hterm
      have hrec := (hF i).sub_section hsum
      convert hrec using 1
      funext x
      exact congrArg (fun v : Qb (𝓡 n) x => (⟨x, v⟩ : TangentBundle (𝓡 n) M))
        (adYD g F i x)
theorem adYF (g : RiemannianMetric n M)
    (F : Fin n → (x : M) → Qb (𝓡 n) x) {U : Set M}
    (hF : ∀ i, Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (F i)) U)
    (hlin : ∀ x ∈ U, Qz ℝ (fun i => F i x)) (i : Fin n) :
    Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (gh4 g F i)) U := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hGS := adYE g F hF hlin i
  have hsq : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => g.inner x (bxd g F i x) (bxd g F i x)) U :=
    hGS.inner_bundle hGS
  have hpos : ∀ x ∈ U,
      0 < g.inner x (bxd g F i x) (bxd g F i x) :=
    fun x hx => g.pos x _ (r7O g F x (hlin x hx) i)
  exact (nzn
    (r7M hsq (fun x hx => ne_of_gt (hpos x hx)))
    (fun x hx => ne_of_gt (Real.sqrt_pos.mpr (hpos x hx)))).smul_section hGS
theorem adYG (g : RiemannianMetric n M)
    (F : Fin n → (x : M) → TangentSpace (𝓡 n) x) (i : Fin n) (x : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    gh4 g F i x =
      InnerProductSpace.gramSchmidtNormed ℝ (fun j => F j x) i := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change (Real.sqrt (inner ℝ (bxd g F i x) (bxd g F i x)))⁻¹ •
      bxd g F i x = _
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rfl
theorem adYH (g : RiemannianMetric n M)
    (F : Fin n → (x : M) → Qb (𝓡 n) x) (x : M)
    (hlin : Qz ℝ (fun i => F i x))
    (hspan : Submodule.span ℝ (range (fun i => F i x)) = ⊤)
    (v : Qb (𝓡 n) x) :
    (∑ i, g.inner x (gh4 g F i x) v • gh4 g F i x) = v := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have horth := InnerProductSpace.gramSchmidtNormed_orthonormal hlin
  have hsp : Submodule.span ℝ (range (InnerProductSpace.gramSchmidtNormed ℝ (fun i => F i x))) = ⊤ := by
    rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt, hspan]
  let b := OrthonormalBasis.mk horth hsp.ge
  have hb := b.sum_repr' v
  change (∑ i, inner ℝ (gh4 g F i x) v • gh4 g F i x) = v
  simpa only [b, OrthonormalBasis.coe_mk,
    adYG] using hb
def g3g (g : RiemannianMetric n M) (p : M) (i : Fin n) :
    (x : M) → Qb (𝓡 n) x :=
  gh4 g (anS.oX p) i
theorem adYx (g : RiemannianMetric n M) (p : M) (i : Fin n) :
    Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (g3g g p i))
      (chartAt E p).source := by
  apply adYF g (anS.oX p)
    (anS.aXO p)
  intro x hx
  convert (anS.boQ p x hx).linearIndependent using 1
  funext j
  exact anS.bMh p x hx j
theorem adYz (g : RiemannianMetric n M) (p : M)
    (x : M) (hx : x ∈ (chartAt E p).source) (v : Qb (𝓡 n) x) :
    (∑ i, g.inner x (g3g g p i x) v • g3g g p i x) = v := by
  have hlin : Qz ℝ (fun i => anS.oX (n := n) p i x) := by
    convert (anS.boQ p x hx).linearIndependent using 1
    funext j
    exact anS.bMh p x hx j
  have hspan : Submodule.span ℝ (range (fun i => anS.oX (n := n) p i x)) = ⊤ := by
    rw [show (fun i => anS.oX (n := n) p i x) =
      (fun i => anS.boQ p x hx i) from
        funext (anS.bMh p x hx)]
    exact (anS.boQ p x hx).span_eq
  exact adYH g (anS.oX p) x hlin hspan v
end PoincareMT.fjv
end
end
section
noncomputable section
set_option warningAsError true
open Filter
open scoped Topology
namespace PoincareMT.M64
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem uv1
    {g : RiemannianMetric n E} (D : aO g)
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {q : E}
    (hB : g.jd =ᶠ[𝓝 q] B) :
    ak2.ajw D q = abq.aaZ B q := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change D.connection (fun _ : E => v) q u = _
  rw [D.bbL, hB.self_of_nhds, hB.fderiv_eq]
  rfl
end PoincareMT.M64
end
end
section
noncomputable section
set_option warningAsError true
open Set Complex
open scoped ContDiff
namespace PoincareMT.M64
open amO
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
def d6H (j : Fin n) : (Fin n → ℂ) ≃ₗᵢ[ℝ] (Fin n → ℂ) := by
  let e (k : Fin n) : ℂ ≃ₗᵢ[ℝ] ℂ :=
    if k = j then conjLIE else conjLIE.trans (LinearIsometryEquiv.neg ℝ)
  exact {
    toLinearEquiv := LinearEquiv.piCongrRight fun k => (e k).toLinearEquiv
    norm_map' := fun v => by
      simp only [Pi.norm_def, LinearEquiv.piCongrRight_apply,
        LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.nnnorm_map] }
theorem laI (j : Fin n) (v : Fin n → ℂ) (k : Fin n) :
    d6H j v k = if k = j then star (v k) else -star (v k) := by
  simp only [d6H, LinearIsometryEquiv.coe_mk,
    LinearEquiv.piCongrRight_apply]
  split_ifs <;> rfl
theorem uvF (j : Fin n) (c : ℂ) (v : Fin n → ℂ) :
    d6H j (c • v) = star c • d6H j v := by
  ext k
  simp only [laI, Pi.smul_apply, smul_eq_mul, star_mul]
  split_ifs <;> ring
theorem uvG (j : Fin n) :
    Function.Involutive (d6H j) := by
  intro v
  ext k
  simp only [laI]
  split_ifs <;> simp
theorem uvR
    (G : E →L[ℝ] E →L[ℝ] ℝ) (V X Y : E) (j : Fin n) (hV : V j ≠ 0)
    (hpos : ∀ W : E, W ≠ 0 → 0 < G W W) (hX : ∃ a : ℝ, X = a • V)
    (hdiag : G X X = G Y Y) (aIE : G X Y = 0) :
    cZ2 G V j Y j = 0 ∧ ∀ k, k ≠ j → cZ2 G V j X k = 0 := by
  obtain ⟨a, rfl⟩ := hX
  constructor
  · rw [jv7, if_pos rfl]
    by_cases ha : a = 0
    · have hYY : G Y Y = 0 := by
        simpa only [ha, zero_smul, map_zero, zero_apply] using hdiag.symm
      have hY : Y = 0 := by
        by_contra hn
        exact (hpos Y hn).ne' hYY
      rw [hY, map_zero]
    · have hh : a * G V Y = 0 := by
        simpa only [map_smul, smul_apply, smul_eq_mul] using aIE
      exact (mul_eq_zero.mp hh).resolve_left ha
  · intro k hk
    rw [jv7, if_neg hk]
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
theorem uvS (j : Fin n) (X Y : E)
    (hY : Y j = 0) (hX : ∀ k, k ≠ j → X k = 0) :
    d6H j (aTt X - I • aTt Y) =
      aTt X - I • aTt Y := by
  ext k
  rw [laI]
  change (if k = j then star ((X k : ℂ) - I * (Y k : ℂ)) else
    -star ((X k : ℂ) - I * (Y k : ℂ))) = (X k : ℂ) - I * (Y k : ℂ)
  by_cases hk : k = j
  · subst k
    simp [hY]
  · simp [hk, hX k hk]
theorem uvH
    (G : E →L[ℝ] E →L[ℝ] ℝ) (V X Y : E) (j : Fin n) (hV : V j ≠ 0)
    (hpos : ∀ W : E, W ≠ 0 → 0 < G W W) (hX : ∃ a : ℝ, X = a • V)
    (hdiag : G X X = G Y Y) (aIE : G X Y = 0) :
    d6H j (bOS (cZ2 G V j)
      (aTt X - I • aTt Y)) =
      bOS (cZ2 G V j)
        (aTt X - I • aTt Y) := by
  obtain ⟨hY, hX⟩ := uvR G V X Y j hV hpos hX hdiag aIE
  simpa only [map_sub, map_smul, h4o] using
    uvS j (cZ2 G V j X) (cZ2 G V j Y) hY hX
end PoincareMT.M64
end
end
section
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.M64
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem jrZ {c : ℝ → E} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hs : s ∈ I) (hc : Qd ℝ ∞ c I)
    (hder : deriv c s ≠ 0) :
    ∃ (j : Fin n) (U : Set E) (J : Set ℝ) (sigma : E → ℝ) (V : E → E),
      IsOpen U ∧ IsOpen J ∧ c s ∈ U ∧ s ∈ J ∧ J ⊆ I ∧ MapsTo c J U ∧
      Qd ℝ ∞ sigma U ∧ Qd ℝ ∞ V U ∧
      (∀ t ∈ J, sigma (c t) = t) ∧
      (∀ q ∈ U, sigma q ∈ J ∧ V q = deriv c (sigma q) ∧ V q j ≠ 0) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, deriv c s j ≠ 0 := by
    by_contra h
    push Not at h
    apply hder
    ext j
    exact h j
  let pr : E →L[ℝ] ℝ := EuclideanSpace.proj j
  let h : ℝ → ℝ := fun t => c t j
  have hhc : Qd ℝ ∞ h I := pr.contDiff.comp_contDiffOn hc
  have hcd (t : ℝ) (ht : t ∈ I) : Qi ℝ c t :=
    ((hc t ht).contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)
  have hd (t : ℝ) (ht : t ∈ I) : deriv h t = deriv c t j :=
    (pr.hasFDerivAt.comp_hasDerivAt t (hcd t ht).hasDerivAt).deriv
  obtain ⟨e, he, hse, hsub, hne, hinv⟩ :=
    atB.k2t hI hs hhc (by rwa [hd s hs])
  let U : Set E := pr ⁻¹' e.target
  let sigma : E → ℝ := fun q => e.symm (pr q)
  let V : E → E := fun q => deriv c (sigma q)
  have hU : IsOpen U := e.open_target.preimage pr.continuous
  have hsig : Qd ℝ ∞ sigma U :=
    hinv.comp pr.contDiff.contDiffOn (fun _ hq => hq)
  have dPg (q : E) (hq : q ∈ U) : sigma q ∈ e.source := e.map_target hq
  have hmap : MapsTo c e.source U := by
    intro t ht
    change pr (c t) ∈ e.target
    simpa only [he, h, pr, EuclideanSpace.proj, PiLp.proj_apply] using e.map_source ht
  refine ⟨j, U, e.source, sigma, V, hU, e.open_source, hmap hse, hse, hsub, hmap,
    hsig, ?_, ?_, ?_⟩
  · exact (hc.deriv_of_isOpen hI (by simp)).comp hsig
      (fun q hq => hsub (dPg q hq))
  · intro t ht
    change e.symm (h t) = t
    rw [← he]
    exact e.left_inv ht
  · intro q hq
    refine ⟨dPg q hq, rfl, ?_⟩
    have hn := hne _ (dPg q hq)
    rwa [hd _ (hsub (dPg q hq))] at hn
end PoincareMT.M64
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology NNReal
open Poincare.Analysis.acI.aq7
namespace PoincareMT.bY.aAD
variable {n : ℕ} {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
  (e : Qr (Qa ℝ (Fin n)) M)
  (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
  (hei : Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target)
include he hei
theorem yCp
    {C : Set (l9 n)} (hC : Qo C) (hconv : Convex ℝ C)
    (hCD : C ⊆ domain J e) (hCpos : ∀ z ∈ C, 0 < z.2)
    {u : l9 n → ℝ} {L : ℝ≥0} (hu : LipschitzOnWith L u C) :
    ∃ Cu Cw : ℝ≥0,
      LipschitzOnWith Cu (fun z : l9 n =>
        z.2 ^ (-(n : ℝ) / 2) * Real.exp (-u z)) C ∧
      LipschitzOnWith Cw (fun z : l9 n => density F e z *
        (z.2 ^ (-(n : ℝ) / 2) * Real.exp (-u z))) C := by
  have hp : Qd ℝ ∞ (fun z : l9 n => z.2 ^ (-(n : ℝ) / 2)) C :=
    contDiffOn_snd.rpow_const_of_ne (fun z hz => (hCpos z hz).ne')
  obtain ⟨Cu, hCu⟩ := Poincare.Analysis.p4P hC hconv hp hu
  obtain ⟨Cw, hCw⟩ := Poincare.Analysis.p4P hC hconv
    (((dlh F e he hei).mono hCD).mul hp) hu
  exact ⟨Cu, Cw, hCu, by simpa only [mul_assoc] using hCw⟩
end PoincareMT.bY.aAD
end
end
section
set_option maxSynthPendingDepth 12
namespace PoincareMT.abq
variable {E : Type*} [Qg E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem pgC
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x v : E}
    (ell : E →L[ℝ] ℝ) {a d r ε : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (hr : 0 < r) (hε : 0 ≤ ε)
    (hell : ∀ w, (a * r ^ 2) * ‖w‖ ^ 2 ≤ B x w w)
    (nQ : ‖fderiv ℝ B x‖ ≤ d * r ^ 2 * ε)
    (hunit : B x v v = 1) :
    |ell (aaZ B x v v)| ≤
      (3 * ‖ell‖ * d / (2 * a ^ 2)) * ε / r ^ 2 := by
  have har : 0 < a * r ^ 2 := mul_pos ha (sq_pos_of_pos hr)
  have hΓ := wki har hell nQ
  have hv : ‖v‖ ^ 2 ≤ 1 / (a * r ^ 2) := by
    apply (le_div_iff₀ har).mpr
    simpa only [hunit, mul_comm] using hell v
  calc
    |ell (aaZ B x v v)| ≤
        ‖ell‖ * ‖aaZ B x v v‖ := ell.le_opNorm _
    _ ≤ ‖ell‖ * (‖aaZ B x‖ * ‖v‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((aaZ B x).le_opNorm₂ _ _) (norm_nonneg _)
    _ = ‖ell‖ * ‖aaZ B x‖ * ‖v‖ ^ 2 := by ring
    _ ≤ ‖ell‖ * ((3 / (2 * (a * r ^ 2))) * (d * r ^ 2 * ε)) *
        (1 / (a * r ^ 2)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hΓ (norm_nonneg _)
      · exact hv
      · exact sq_nonneg _
      · positivity
    _ = (3 * ‖ell‖ * d / (2 * a ^ 2)) * ε / r ^ 2 := by
      field_simp
end PoincareMT.abq
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem pgB
    (D : aO g)
    (B : Qr (Qa ℝ (Fin 3)) M)
    (hB : Qe (𝓡 3) (𝓡 3) ∞ B B.source)
    (hBi : Qe (𝓡 3) (𝓡 3) ∞ B.symm B.target)
    {p : Qa ℝ (Fin 3)} (hp : p ∈ B.source)
    {f : M → ℝ} {ell : Qa ℝ (Fin 3) →L[ℝ] ℝ}
    (hf : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (B p))
    (hcomp : (fun x : Qa ℝ (Fin 3) => f (B x)) =ᶠ[𝓝 p]
      (fun x : Qa ℝ (Fin 3) => ell x))
    (v w : Qa ℝ (Fin 3)) :
    D.k8 f (B p) (mfderiv (𝓡 3) (𝓡 3) B p v)
        (mfderiv (𝓡 3) (𝓡 3) B p w) =
      -ell (abq.aaZ
        (g.c7 B) p v w) := by
  rw [D.hw6 B hB hBi hp hf v w]
  have hcomp' : fderiv ℝ (fun x : Qa ℝ (Fin 3) => f (B x)) p = ell := by
    rw [hcomp.fderiv_eq]
    exact ell.hasFDerivAt.fderiv
  have ic3 : fderiv ℝ (fderiv ℝ (fun x : Qa ℝ (Fin 3) => f (B x))) p =
      0 := by
    have hdd :
        fderiv ℝ (fderiv ℝ (fun x : Qa ℝ (Fin 3) => f (B x))) p =
          fderiv ℝ (fderiv ℝ (fun x : Qa ℝ (Fin 3) => ell x)) p :=
      hcomp.fderiv.fderiv_eq
    rw [hdd]
    have hlin : fderiv ℝ (fderiv ℝ (fun x : Qa ℝ (Fin 3) => ell x)) p = 0 := by
      change fderiv ℝ (fderiv ℝ ell) p = 0
      have hfun : (fderiv ℝ (ell : Qa ℝ (Fin 3) → ℝ)) =
          (fun _ : Qa ℝ (Fin 3) => ell) := by
        funext x
        exact ContinuousLinearMap.fderiv ell
      rw [hfun]
      exact (hasFDerivAt_const (𝕜 := ℝ) (c := ell) p).fderiv
    exact hlin
  change (fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => f (B x))) p) v w -
      (fderiv ℝ (fun x : Qa ℝ (Fin 3) => f (B x)) p)
        (abq.aaZ (g.c7 B) p v w) = _
  rw [hcomp', ic3]
  simp only [fderiv_const, zero_apply, zero_sub]
end PoincareMT.d9
end
end
section
set_option maxHeartbeats 800000
open Set Filter
open scoped ContDiff Topology Manifold Bundle
namespace PoincareMT.aaI
variable {V E : Type*} [Qg V] [Qn ℝ V]
  [Qg E] [Qn ℝ E]
private theorem jLJ {f : ℝ × V → E} {t : ℝ} {x : V}
    (hf : Qi ℝ f (t, x)) :
    fderiv ℝ (fun y => f (t, y)) x =
      (fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ V) := by
  exact (hf.hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv
theorem qkf {f : ℝ × V → E} {J : Set ℝ} {U : Set V}
    (hf : Qd ℝ ∞ f (J ×ˢ U)) (hJ : IsOpen J) (hU : IsOpen U) :
    Qd ℝ ∞ (fun z : ℝ × V => fderiv ℝ (fun x => f (z.1, x)) z.2)
      (J ×ˢ U) := by
  have hd := (hf.fderiv_of_isOpen (hJ.prod hU) (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ V))
  apply hd.congr
  intro z hz
  exact jLJ ((hf.contDiffAt ((hJ.prod hU).mem_nhds hz)).differentiableAt
    (by simp))
theorem qke {f : ℝ × V → E} {J : Set ℝ} {U : Set V}
    (hf : Qd ℝ ∞ f (J ×ˢ U)) (hJ : IsOpen J) (hU : IsOpen U) :
    Qd ℝ ∞ (fun z : ℝ × V => deriv (fun t => f (t, z.2)) z.1)
      (J ×ˢ U) := by
  have hd := (hf.fderiv_of_isOpen (hJ.prod hU) (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : V))))
  apply hd.congr
  intro z hz
  exact (((hf.contDiffAt ((hJ.prod hU).mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
theorem zmt {f : ℝ × V → E} {k : V → E}
    {J : Set ℝ} {U : Set V} (hf : Qd ℝ ∞ f (J ×ˢ U))
    (hJ : IsOpen J) (hU : IsOpen U) {t : ℝ} (ht : t ∈ J)
    (hk : ∀ x ∈ U, Qk (fun s => f (s, x)) (k x) t)
    {y : V} (hy : y ∈ U) :
    Qk (fun s => fderiv ℝ (fun x => f (s, x)) y) (fderiv ℝ k y) t := by
  have hsmooth : Qf ℝ 2 f (t, y) :=
    (contDiffOn_infty.mp hf 2).contDiffAt ((hJ.prod hU).mem_nhds ⟨ht, hy⟩)
  have hD := ((hsmooth.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have zmu : Qk (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : V)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have hd := (hD.comp_hasDerivAt t zmu).clm_comp
    (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ V))
  have heq : (fun s => fderiv ℝ (fun x => f (s, x)) y) =ᶠ[𝓝 t]
      (fun s => (fderiv ℝ f (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ V)) := by
    filter_upwards [hJ.mem_nhds ht] with s hs
    exact jLJ
      ((hf.contDiffAt ((hJ.prod hU).mem_nhds ⟨hs, hy⟩)).differentiableAt (by simp))
  have fPv : k =ᶠ[𝓝 y] (fun x => fderiv ℝ f (t, x) (1, 0)) := by
    filter_upwards [hU.mem_nhds hy] with x hx
    have hfx : Qi ℝ f (t, x) :=
      (hf.contDiffAt ((hJ.prod hU).mem_nhds ⟨ht, hx⟩)).differentiableAt (by simp)
    exact (hk x hx).unique (hfx.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)))
  have oD := hD.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
  have hK := oD.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : V)) y)
  dsimp only [Function.comp_def] at hK
  apply (hd.congr_of_eventuallyEq heq).congr_deriv
  rw [fPv.fderiv_eq, hK.fderiv]
  ext v
  simpa using (hsmooth.isSymmSndFDerivAt (by norm_num)).eq
    ((1 : ℝ), (0 : V)) ((0 : ℝ), v)
theorem cl0 {f : ℝ × V → E} {J : Set ℝ} {U : Set V}
    (hf : Qd ℝ ∞ f (J ×ˢ U)) (hJ : IsOpen J) (hU : IsOpen U) (m : ℕ) :
    Qd ℝ ∞ (fun z : ℝ × V => iteratedFDeriv ℝ m (fun x => f (z.1, x)) z.2)
      (J ×ˢ U) := by
  induction m with
  | zero =>
      let e := (continuousMultilinearCurryFin0 ℝ V E).symm.toContinuousLinearEquiv
      exact e.toContinuousLinearMap.contDiff.comp_contDiffOn hf
  | succ m ih =>
      let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => V) E).symm
      convert! e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
        (qkf ih hJ hU) using 1
theorem jNY {f : ℝ × V → E} {k : V → E}
    {J : Set ℝ} {U : Set V} (hf : Qd ℝ ∞ f (J ×ˢ U))
    (hJ : IsOpen J) (hU : IsOpen U) {t : ℝ} (ht : t ∈ J)
    (hk : ∀ x ∈ U, Qk (fun s => f (s, x)) (k x) t)
    (m : ℕ) {y : V} (hy : y ∈ U) :
    Qk (fun s => iteratedFDeriv ℝ m (fun x => f (s, x)) y)
      (iteratedFDeriv ℝ m k y) t := by
  induction m generalizing y with
  | zero =>
      let e := (continuousMultilinearCurryFin0 ℝ V E).symm.toContinuousLinearEquiv
      exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hk y hy)
  | succ m ih =>
      have hd := zmt (cl0 hf hJ hU m)
        hJ hU ht (fun x hx => ih hx) hy
      let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => V) E).symm
      convert! e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
        using 1
end PoincareMT.aaI
namespace PoincareMT.bY
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.aF4
theorem p5r
    {n : ℕ} {U V K T : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (hV : IsOpen V) (hK : Qo K) (hT : Qo T)
    (hKU : K ⊆ U) (hTV : T ⊆ V)
    {A B : ℕ → Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ}
    {f : ℕ → Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hA : ∀ k, Qd ℝ ∞ (A k) U) (hB : ∀ k, Qd ℝ ∞ (B k) V)
    (aUl : ax4 U A)
    (a34 : ax4 V B)
    (hAsymm : ∀ k x, x ∈ U → ∀ v w, A k x v w = A k x w v)
    (a8J : ∀ k x, x ∈ V → ∀ v w, B k x v w = B k x w v)
    (bK8 : ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop,
      ∀ x ∈ K, ∀ v, a * ‖v‖ ^ 2 ≤ A k x v v)
    (bp7 : ∃ b : ℝ, 0 < b ∧ ∀ᶠ k in atTop,
      ∀ x ∈ T, ∀ v, b * ‖v‖ ^ 2 ≤ B k x v v)
    (hf : ∀ᶠ k in atTop, Qd ℝ ∞ (f k) (interior K))
    (hmap : ∀ᶠ k in atTop, MapsTo (f k) (interior K) (interior T))
    (d7 : ∀ᶠ k in atTop, ∀ x ∈ interior K, ∀ v w,
      B k (f k x) (fderiv ℝ (f k) x v) (fderiv ℝ (f k) x w) = A k x v w) :
    ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x ∈ interior K,
      ‖iteratedFDeriv ℝ m (f k) x‖ ≤ C := by
  obtain ⟨a, ha, bK8⟩ := bK8
  obtain ⟨b, hb, bp7⟩ := bp7
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (bK8.and (bp7.and (hf.and (hmap.and d7))))
  have htail (k : ℕ) := hN (k + N) (Nat.le_add_left N k)
  have hbound := jfY
    isOpen_interior isOpen_interior (hT.isBounded.subset interior_subset)
    (A := fun k => A (k + N)) (B := fun k => B (k + N)) (f := fun k => f (k + N))
    (fun k => (hA (k + N)).mono (interior_subset.trans hKU))
    (fun k => (hB (k + N)).mono (interior_subset.trans hTV))
    (fun k => (htail k).2.2.1)
    (fun k x hx => hAsymm (k + N) x (hKU (interior_subset hx)))
    (fun k x hx => a8J (k + N) x (hTV (interior_subset hx)))
    (lt_min ha hb)
    (fun k x hx v => (mul_le_mul_of_nonneg_right (min_le_left a b) (sq_nonneg ‖v‖)).trans
      ((htail k).1 x (interior_subset hx) v))
    (fun k x hx v => (mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg ‖v‖)).trans
      ((htail k).2.1 x (interior_subset hx) v))
    (fun m => ?_) (fun k => (htail k).2.2.2.1) (fun k => (htail k).2.2.2.2)
  · intro m
    obtain ⟨C, hC⟩ := hbound m
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop N] with k hk x hx
    simpa only [Nat.sub_add_cancel hk] using hC (k - N) x hx
  · obtain ⟨CA, _, hCA⟩ := isI hU A hA aUl hK hKU m
    obtain ⟨CB, _, hCB⟩ := isI hV B hB a34 hT hTV m
    exact ⟨max CA CB,
      fun k x hx => (hCA (k + N) x (interior_subset hx)).trans (le_max_left _ _),
      fun k x hx => (hCB (k + N) x (interior_subset hx)).trans (le_max_right _ _)⟩
end PoincareMT.aF4
namespace PoincareMT.adN
set_option maxHeartbeats 800000
variable {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type*} [∀ k, MetricSpace (M k)]
    [∀ k, Qh (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qj (𝓡 n) ∞ (M k)]
    {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
      (𝓝 (D i j (x, y))))
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, Qh (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
include hD he hc jG hopen hconn hsmooth in
theorem ePb
    (g : ∀ k, RiemannianMetric n (M k))
    (qO : ∀ i, ax4 (U i)
      (fun k => (g k).c7 (aeT U hU (e k i))))
    (aBS : ∀ i K, Qo K → K ⊆ U i →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤
          (g k).c7 (aeT U hU (e k i)) x v v)
    (i j : ι) :
    ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x))) := by
  let : ∀ i, Qh (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, Qj (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, Qt (Piece U i) := fun i => (hU i).locallyCompactSpace
  intro C hC mnv m
  have hΩ := (hU i).isOpenEmbedding_subtypeVal.isOpenMap _
    (iGb hD L he c hc jG hopen hconn i j)
  obtain ⟨K, hK, hCK, hKΩ⟩ := exists_compact_between hC hΩ mnv
  have f2n : K ⊆ U i := by
    rintro x hx
    obtain ⟨y, _, rfl⟩ := hKΩ hx
    exact y.property
  have hKi : Qo ((Subtype.val : Piece U i → Qa ℝ (Fin n)) ⁻¹' K) :=
    (hU i).isOpenEmbedding_subtypeVal.isEmbedding.isInducing.isCompact_preimage' hK
      (fun x hx => ⟨⟨x, f2n hx⟩, rfl⟩)
  have znd : (Subtype.val : Piece U i → Qa ℝ (Fin n)) ⁻¹' K ⊆
      overlap (fun i j => D i j) i j := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hKΩ hx
    have : y = x := Subtype.ext heq
    simpa only [this] using hy
  obtain ⟨S, hS, hrep⟩ := zne
    hD L he c hc jG hopen hconn hKi znd
  obtain ⟨T, hT, hST, hTU⟩ := exists_compact_between
    (hS.image continuous_subtype_val) (hU j) (by rintro _ ⟨x, _, rfl⟩; exact x.property)
  have hs (l : ι) (k : ℕ) : Qd ℝ ∞
      ((g k).c7 (aeT U hU (e k l))) (U l) := by
    intro x hx
    exact ((g k).aii
      ((caY U hU (hsmooth k l).contMDiff).contMDiffAt
        ((hU l).mem_nhds hx))).contDiffWithinAt
  have hf : ∀ᶠ k in atTop, Qd ℝ ∞
      (azr U hU (fun x => Function.invFun (e k j) (e k i x)))
      (interior K) := by
    filter_upwards [hrep] with k hk
    have hp := (caY U hU (hsmooth k i).contMDiff).mono
      (interior_subset.trans f2n)
    have hi := gD2 (hsmooth k j) (hopen k j).injective
    have hval := contMDiff_isOpenEmbedding (I := 𝓡 n) (n := ∞)
      (hU j).isOpenEmbedding_subtypeVal
    apply (hval.comp_contMDiffOn (hi.comp hp ?_)).contDiffOn
    intro x hx
    let x' : Piece U i := ⟨x, f2n (interior_subset hx)⟩
    have hx' : x' ∈ (Subtype.val : Piece U i → Qa ℝ (Fin n)) ⁻¹' K := by
      change x ∈ K
      exact interior_subset hx
    have mnw :
        (hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm x = x' := by
      exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv Subtype.val
        (hU i).isOpenEmbedding_subtypeVal (x := x')
    have hmem := image_subset_range _ _ (hk x' hx').1
    simpa [azr, aeT, x', mnw] using hmem
  have hmap : ∀ᶠ k in atTop, MapsTo
      (azr U hU (fun x => Function.invFun (e k j) (e k i x)))
      (interior K) (interior T) := by
    filter_upwards [hrep] with k hk x hx
    let x' : Piece U i := ⟨x, f2n (interior_subset hx)⟩
    have hx' : x' ∈ (Subtype.val : Piece U i → Qa ℝ (Fin n)) ⁻¹' K := by
      change x ∈ K
      exact interior_subset hx
    have mnw :
        (hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm x = x' := by
      exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv Subtype.val
        (hU i).isOpenEmbedding_subtypeVal (x := x')
    have hmem := hST (mem_image_of_mem Subtype.val (hk x' hx').2)
    simpa [azr, x', mnw] using hmem
  have d7 : ∀ᶠ k in atTop, ∀ x ∈ interior K, ∀ v w,
      (g k).c7 (aeT U hU (e k j))
          (azr U hU (fun x => Function.invFun (e k j) (e k i x)) x)
          (fderiv ℝ (azr U hU
            (fun x => Function.invFun (e k j) (e k i x))) x v)
          (fderiv ℝ (azr U hU
            (fun x => Function.invFun (e k j) (e k i x))) x w) =
        (g k).c7 (aeT U hU (e k i)) x v w := by
    filter_upwards [hrep] with k hk x hx v w
    let x' : Piece U i := ⟨x, f2n (interior_subset hx)⟩
    have hx' : x' ∈ (Subtype.val : Piece U i → Qa ℝ (Fin n)) ⁻¹' K := by
      change x ∈ K
      exact interior_subset hx
    simpa [azr, aeT, x', hx'] using
      (qkr U hU (g k) (hsmooth k i).contMDiff
      (hsmooth k j) (hopen k j).injective (hopen k j).isOpen_range x'
      (image_subset_range _ _ (hk x' hx').1) v w)
  obtain ⟨B, hB⟩ := aF4.p5r
    (hU i) (hU j) hK hT f2n hTU (hs i) (hs j) (qO i) (qO j)
    (fun k _ _ _ _ => (g k).symm _ _ _) (fun k _ _ _ _ => (g k).symm _ _ _)
    (aBS i K hK f2n) (aBS j T hT hTU) hf hmap d7 m
  exact ⟨B, hB.mono fun k hk x hx => hk x (hCK hx)⟩
end PoincareMT.adN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure ljL
    {g₀ : k5}
    (D : ayb.{u} g₀)
    (W : aFb D.flow)
    {T : ℝ} (P : aMw D.flow T W)
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    {q : aGf}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
    {X : boD D W P K C H B A q ag7 ari}
    (L : dQ1 P B X)
    (I : cRd X L)
    (HX : cAt X)
    (C69 : icp L I HX) where
  B : Set.Icc I.T₁ I.T₂
  oL2 :
    bLW (cRd.profile L I HX) B.1 < 0
  uZV : Nonempty (D.flow.slice B.1).carrier
structure u3W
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
    {X : boD D W P K C H B A q ag7 ari}
    {L : dQ1 P B X}
    {I : cRd X L}
    {HX : cAt X}
    {C69 : icp L I HX}
    (J : ljL D W P L I HX C69) where
  contradiction : False
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
universe u
namespace PoincareMT
theorem u1z : icn.{u} := by
  intro g₀ D W T P mK hscalar K C H B A S initial ag7 aoN ari
    aPI bAs bhg d7F
  dsimp
  let selected := ljM W P mK hscalar K C H B A S initial
    ag7 ari aPI bAs bhg
  let X := selected.1
  let HX := selected.2.estimate
  intro L I
  let P := cRd.profile L I HX
  let profile := Classical.choice (d7F X HX P)
  refine ⟨⟨⟨profile, ?_, ?_⟩, rfl⟩⟩
  · rw [X.jzP]
    exact (I.oMQ.jzZ
      (X.slice (bWX.start P)).family
      (X.slice (bWX.start P)).cQd
      (X.slice (bWX.start P)).represents)
  · intro s
    rw [L.oMP]
    exact (X.slice s).jzU
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  [T3Space M] [Qp M] [Qv M]
  [ConnectedSpace M] [SecondCountableTopology M] {I : mO}
theorem oOA
    (j5 : aaM.{u} n)
    (F : bY n M I.domain)
    (P : asF F.metric I)
    {T tau aUx l0 V : ℝ}
    (capture : ctB (a4j F P) M I
      P.product.amx (dRa F P) F T aUx)
    (out : eOR (a4j F P) M I
      P.product.amx (dRa F P) F T aUx capture)
    (kB : tau < aUx) (htime : T - tau ∈ I.domain)
    {x : (a4j F P).Point}
    (hbase : (a4j F P).e9.rW x = T)
    {E : acB (a4j F P) T x}
    (H : alT (a4j F P) T tau x E)
    (U : Set M) (hU : IsOpen U)
    (uj : ∀ q ∈ U, aat F T (capture.point_map x) q tau ≤ l0)
    (z9 : ENNReal.ofReal V ≤ m7 (F.metric (T - tau)) U) :
    ∃ W : Set ((a4j F P).Horizontal x),
      IsOpen W ∧ W ⊆ H.carrier ∧
      (∀ Z ∈ W, E.bmG Z (Real.sqrt tau) ≤ l0) ∧
      ENNReal.ofReal V ≤
        m7 ((a4j F P).slices (T - tau)).abN
          (H.ahe '' W) := by
  let G := a4j F P
  let f : (G.slices (T - tau)).Point → M := fun q => capture.point_map q.val
  let A : Set (G.slices (T - tau)).Point := f ⁻¹' U
  let W : Set (G.Horizontal x) := H.carrier ∩ H.ahe ⁻¹' A
  have hpoint : Continuous capture.point_map := by
    apply continuousOn_univ.mp
    simpa only [cIe F P] using capture.ido
  have hf : Continuous f := hpoint.comp continuous_subtype_val
  have hA : IsOpen A := hU.preimage hf
  have hsurj : Function.Surjective f := by
    intro q
    refine ⟨P.product.ag2 ⟨T - tau, htime⟩ q, ?_⟩
    change capture.point_map (P.product.ag2 ⟨T - tau, htime⟩ q).val = q
    rw [P.product.b1d]
    have h := capture.cIc ⟨T - tau, htime⟩ q
    rwa [P.product.bIM] at h
  have aZD : (fun q => q.val) '' A ⊆ range P.product.amx.tol9 := by
    rw [cIe F P]
    exact subset_univ _
  have aE4 := out.lk1 tau H.ai5 kB A
    hA.measurableSet aZD
  rw [image_image] at aE4
  change m7 (G.slices (T - tau)).abN A =
    m7 (F.metric (T - tau)) (f '' A) at aE4
  have gvJ : f '' A = U := image_preimage_eq U hsurj
  rw [gvJ] at aE4
  have aLX : x ∈ range P.product.amx.tol9 := by
    rw [cIe F P]
    exact mem_univ _
  have aag : m7 (G.slices (T - tau)).abN
      (H.ahe '' H.carrier)ᶜ = 0 := by
    have h := out.idc tau x E H kB aLX
    simp only [cIe F P, mem_univ, ofPred_true] at h
    convert! h using 2
    ext q
    simp only [mem_compl_iff, mem_sdiff, mem_univ, true_and]
  have himage : H.ahe '' W = A \ (H.ahe '' H.carrier)ᶜ := by
    ext q
    constructor
    · rintro ⟨Z, ⟨hZ, hZA⟩, rfl⟩
      exact ⟨hZA, by simpa only [mem_compl_iff, not_not] using
        (show         H.ahe Z ∈ H.ahe '' H.carrier from ⟨Z, hZ, rfl⟩)⟩
    · rintro ⟨hqA, hq⟩
      have bkF : q ∈ H.ahe '' H.carrier := by
        simpa only [mem_compl_iff, not_not] using hq
      obtain ⟨Z, hZ, rfl⟩ := bkF
      exact ⟨Z, ⟨hZ, hqA⟩, rfl⟩
  refine ⟨W, H.dQ8.isOpen_inter_preimage H.rO hA,
    inter_subset_left, ?_, ?_⟩
  · intro Z hZ
    rw [u58 j5 F P H hZ.1]
    have bqO : H.av4 Z ∈ range P.product.amx.tol9 := by
      rw [cIe F P]
      exact mem_univ _
    rw [out.gxn tau x (H.av4 Z) H.ai5 kB.le
      hbase (H.bhl Z hZ.1) aLX bqO]
    apply uj
    have hzA : capture.point_map (H.ahe Z).val ∈ U := hZ.2
    rwa [H.bPn Z hZ.1] at hzA
  · rw [himage, measure_sdiff_null aag, aE4]
    exact z9
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X]
  {time : X → ℝ} {I : mO}
  (j5 : aaM.{u} n)
  (acC : avd.{u} n)
  (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
private theorem vIg (p : G.Point)
    (v : (atR j5 acC G Q hQ a).Horizontal p) :
    ((M13.aB1 G.e9 Q hQ a p).symm v).val = v.val := by
  have h := M13.ijz G.e9 Q hQ a p
    ((M13.aB1 G.e9 Q hQ a p).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm
private theorem vIh (p : G.Point)
    (v w : (atR j5 acC G Q hQ a).Horizontal p) :
    G.e9.q8.inner p
      ((M13.aB1 G.e9 Q hQ a p).symm v)
      ((M13.aB1 G.e9 Q hQ a p).symm w) =
      Q⁻¹ * (atR j5 acC G Q hQ a).e9.q8.inner p v w := by
  have h := M13.dCC G.e9 Q hQ a p
    ((M13.aB1 G.e9 Q hQ a p).symm v)
    ((M13.aB1 G.e9 Q hQ a p).symm w)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h
  erw [h]
  field_simp
theorem vIi
    (γ : ℝ → (atR j5 acC G Q hQ a).Point)
    (v : ∀ t, (atR j5 acC G Q hQ a).Horizontal (γ t)) (t : ℝ) :
    aD5 G (fun s => γ (Q * s))
      (fun s => Q • (M13.aB1 G.e9 Q hQ a
        (γ (Q * s))).symm (v (Q * s))) t =
      Real.sqrt Q * aD5 (atR j5 acC G Q hQ a) γ v (Q * t) := by
  unfold aD5
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [vIh j5 acC G Q hQ a,
    jGk, Real.sqrt_mul hQ.le]
  field_simp [hQ.ne']
  ring_nf
  rw [Real.sq_sqrt hQ.le]
  ring
noncomputable def doG
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    (p : zH (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ₁) (Q * τ₂) x y) :
    zH G T τ₁ τ₂ x y := by
  have hmap : MapsTo (fun s : ℝ => Q * s) (Icc τ₁ τ₂) (Icc (Q * τ₁) (Q * τ₂)) := by
    intro s hs
    exact ⟨mul_le_mul_of_nonneg_left hs.1 hQ.le, mul_le_mul_of_nonneg_left hs.2 hQ.le⟩
  have fQG : MapsTo (fun s : ℝ => Q * s) (Ioo τ₁ τ₂) (Ioo (Q * τ₁) (Q * τ₂)) := by
    intro s hs
    exact ⟨mul_lt_mul_of_pos_left hs.1 hQ, mul_lt_mul_of_pos_left hs.2 hQ⟩
  have hc : Qq 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => Q * s) :=
    (contDiff_const.mul contDiff_id).contMDiff
  refine {
    akW := (mul_nonneg_iff_of_pos_left hQ).mp p.akW
    ad4 := (mul_lt_mul_iff_right₀ hQ).mp p.ad4
    a0H := ?_
    bhl := ?_
    curve := fun s => p.curve (Q * s)
    aTy := p.aTy
    aQy := p.aQy
    ay6 := ?_
    bqM := p.bqM.comp hc.continuous.continuousOn hmap
    a2Y := p.a2Y.comp (hc.of_le (by simp)).contMDiffOn fQG
    zP := fun s => Q •
      (M13.aB1 G.e9 Q hQ a (p.curve (Q * s))).symm
        (p.zP (Q * s))
    a5B := ?_
    a7U := ?_ }
  · have h := p.a0H
    change afw Q a (G.e9.rW x) = afw Q a T - Q * τ₁ at h
    unfold afw at h
    nlinarith
  · have h := p.bhl
    change afw Q a (G.e9.rW y) = afw Q a T - Q * τ₂ at h
    unfold afw at h
    nlinarith
  · intro s hs
    have h := p.ay6 _ (hmap hs)
    change afw Q a (G.e9.rW (p.curve (Q * s))) =
      afw Q a T - Q * s at h
    unfold afw at h
    nlinarith
  · intro s hs
    have hp := (p.a2Y.contMDiffAt (isOpen_Ioo.mem_nhds (fQG hs))).mdifferentiableAt
      (by simp)
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => Q * r) s
        (ContinuousLinearMap.toSpanSingleton ℝ Q) := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id s).const_mul Q).hasFDerivAt.hasMFDerivAt
    change mfderiv 𝓘(ℝ, ℝ) (gI n) (p.curve ∘ (fun r => Q * r)) s 1 = _
    rw [mfderiv_comp s hp hd.mdifferentiableAt, hd.mfderiv]
    erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one]
    change mfderiv 𝓘(ℝ, ℝ) (gI n) p.curve (Q * s) Q = _
    have abK : mfderiv 𝓘(ℝ, ℝ) (gI n) p.curve (Q * s) Q =
        Q • mfderiv 𝓘(ℝ, ℝ) (gI n) p.curve (Q * s) (1 : ℝ) := by
      simpa only [smul_eq_mul, mul_one] using
        (mfderiv 𝓘(ℝ, ℝ) (gI n) p.curve (Q * s)).map_smul Q (1 : ℝ)
    rw [abK, p.a5B _ (fQG hs)]
    change Q • (-((1 / Q : ℝ) • G.e9.ajt (p.curve (Q * s))) +
      (p.zP (Q * s)).val) = -G.e9.ajt (p.curve (Q * s)) +
      Q • ((M13.aB1 G.e9 Q hQ a
        (p.curve (Q * s))).symm (p.zP (Q * s))).val
    rw [vIg]
    simp only [smul_add, smul_neg, smul_smul, one_div, mul_inv_cancel₀ hQ.ne', one_smul]
  · have h := (p.a7U.comp_mul_left (c := Q)).const_mul (Real.sqrt Q)
    have heq : aD5 G (fun s => p.curve (Q * s))
        (fun s => Q • (M13.aB1 G.e9 Q hQ a
          (p.curve (Q * s))).symm (p.zP (Q * s))) =
        (fun s => Real.sqrt Q * aD5
          (atR j5 acC G Q hQ a) p.curve p.zP (Q * s)) :=
      funext (vIi j5 acC G Q hQ a p.curve p.zP)
    rw [heq]
    simpa only [mul_div_cancel_left₀ _ hQ.ne'] using h
private theorem vIj {G : wN n X time I}
    {T τ₁ τ₂ : ℝ} {x y : G.Point} {p q : zH G T τ₁ τ₂ x y}
    (hc : p.curve = q.curve)
    (hv : ∀ s, (p.zP s).val = (q.zP s).val) : p = q := by
  cases p
  cases q
  cases hc
  congr 1
  funext s
  exact Subtype.ext (hv s)
theorem fQE
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    (p : zH (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ₁) (Q * τ₂) x y) :
    bTs j5 acC G Q hQ a (doG j5 acC G Q hQ a p) = p := by
  apply vIj
  · funext s
    change p.curve (Q * (s / Q)) = p.curve s
    rw [mul_div_cancel₀ _ hQ.ne']
  · intro s
    change ((Q⁻¹ : ℝ) • M13.aB1 G.e9 Q hQ a
      (p.curve (Q * (s / Q))) (Q •
        (M13.aB1 G.e9 Q hQ a
          (p.curve (Q * (s / Q)))).symm
            (p.zP (Q * (s / Q))))).val = _
    rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
      inv_mul_cancel₀ hQ.ne', one_smul, mul_div_cancel₀ _ hQ.ne']
theorem ijF
    {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y) :
    ajV (bTs j5 acC G Q hQ a p) ↔ ajV p := by
  constructor
  · intro h q
    have hq := h (bTs j5 acC G Q hQ a q)
    rw [fiF, fiF] at hq
    exact (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hQ)).mp hq
  · intro h q
    have hq := h (doG j5 acC G Q hQ a q)
    have heq := fQE j5 acC G Q hQ a q
    rw [← heq, fiF, fiF]
    exact mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg Q)
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set Filter
universe u
namespace PoincareMT.bY.Local
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vTP
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {T C a : ℝ} (hT : 0 < T) (F : bY n M (Ico 0 T))
    (hRm : ∀ t ∈ Ico 0 T, ∀ x : M,
      (F.connection t).iQ x ≤ C)
    (ha : 0 < a) (haT : a < T) (x0 : M)
    {Q : Set M} (hQ : IsCompact Q)
    (ik3 : Q ⊆ (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n)) x0).baseSet) :
    let V := EuclideanSpace ℝ (Fin n)
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := fun (s : ℝ) (x : M) => ContinuousLinearMap.inCoordinates V
      (TangentSpace (𝓡 n)) (V →L[ℝ] ℝ)
      (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ) x0 x x0 x ((F.metric s).inner x)
    let H := fun (s : ℝ) (x : M) (i j : Fin n) =>
      (ContinuousLinearMap.inverse (G s x) (EuclideanSpace.proj j)) i
    let L := fun (k : ℕ) (s : ℝ) (α : Fin (k + 4) → Fin n) (x : M) =>
      (F.metric s).inner x
        (arL (F.connection s) k
          (fun j : Fin (k + 3) => E (α j.castSucc)) x)
        (E (α (Fin.last (k + 3))) x)
    (∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ico a T, ∀ x ∈ Q,
      ∀ i j : Fin n, |H s x i j| ≤ B) ∧
    (∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ico a T, ∀ x ∈ Q,
      ∀ α : Fin (k + 4) → Fin n, |L k s α x| ≤ B) := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let V := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let G := fun (s : ℝ) (x : M) => ContinuousLinearMap.inCoordinates V
    (TangentSpace (𝓡 n)) (V →L[ℝ] ℝ)
    (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ) x0 x x0 x ((F.metric s).inner x)
  let H := fun (s : ℝ) (x : M) (i j : Fin n) =>
    (ContinuousLinearMap.inverse (G s x) (EuclideanSpace.proj j)) i
  let K := fun k s => arL (F.connection s) k
  let L := fun k s (α : Fin (k + 4) → Fin n) x =>
    (F.metric s).inner x (K k s (fun j : Fin (k + 3) => E (α j.castSucc)) x)
      (E (α (Fin.last (k + 3))) x)
  change (∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ico a T, ∀ x ∈ Q, ∀ i j, |H s x i j| ≤ B) ∧
    (∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ico a T, ∀ x ∈ Q, ∀ α, |L k s α x| ≤ B)
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hold {s : ℝ} (hs : s ∈ Ico a T) : s ∈ Ico 0 T :=
    ⟨ha.le.trans hs.1, hs.2⟩
  have hE (i : Fin n) : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞
      (T% (E i)) e.baseSet := e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb i
  have bXk {x : M} (hx : x ∈ e.baseSet) (i : Fin n) :
      E i x = e.symmL ℝ x (cb i) := by
    dsimp only [E]
    rw [e.localFrame_apply_of_mem_baseSet cb hx]
    simp only [Trivialization.basisAt, Module.Basis.map_apply,
      Trivialization.linearEquivAt_symm_apply]
    exact (Trivialization.symmL_apply (R := ℝ) e hx (cb i)).symm
  have aQ4 (s : ℝ) {x : M} (hx : x ∈ e.baseSet) (v w : V) :
      G s x v w = (F.metric s).inner x (e.symmL ℝ x v) (e.symmL ℝ x w) := by
    dsimp only [G]
    rw [inCoordinates_apply_eq₂
      (F₁ := V) (F₂ := V) (F₃ := ℝ)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun _ : M => ℝ) hx hx (by simp)]
    rw [← Trivialization.symmL_apply (R := ℝ) e hx v,
      ← Trivialization.symmL_apply (R := ℝ) e hx w]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
  obtain ⟨c0, C0, hc0, hC0, gBl⟩ := vSP
    (F.smooth.mono (Set.prod_mono (singleton_subset_iff.mpr h0) subset_rfl))
    (isCompact_singleton : IsCompact ({0} : Set ℝ)) x0 hQ ik3
  let lam := 2 * (n : ℝ) * max C 0
  let d := Real.exp (-(lam * T)) * c0
  let D := Real.exp (lam * T) * C0
  have hd : 0 < d := mul_pos (Real.exp_pos _) hc0
  have hD : 0 < D := mul_pos (Real.exp_pos _) hC0
  let W := Real.sqrt D
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have mK := (o46 hT F hRm).1
  have hframe {s : ℝ} (hs : s ∈ Ico 0 T) {x : M} (hx : x ∈ Q) (v : V) :
      d * ‖v‖ ^ 2 ≤ (F.metric s).inner x (e.symmL ℝ x v) (e.symmL ℝ x v) ∧
      (F.metric s).inner x (e.symmL ℝ x v) (e.symmL ℝ x v) ≤ D * ‖v‖ ^ 2 := by
    have hzero := gBl 0 (mem_singleton 0) x hx v
    have o5o := mK s hs x (e.symmL ℝ x v)
    constructor
    · calc
        _ = Real.exp (-(lam * T)) * (c0 * ‖v‖ ^ 2) := by dsimp only [d]; ring
        _ ≤ Real.exp (-(lam * T)) * (F.metric 0).inner x
            (e.symmL ℝ x v) (e.symmL ℝ x v) :=
          mul_le_mul_of_nonneg_left hzero.1 (Real.exp_pos _).le
        _ ≤ _ := o5o.1
    · calc
        _ ≤ Real.exp (lam * T) * (F.metric 0).inner x
            (e.symmL ℝ x v) (e.symmL ℝ x v) := o5o.2
        _ ≤ Real.exp (lam * T) * (C0 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hzero.2 (Real.exp_pos _).le
        _ = D * ‖v‖ ^ 2 := by dsimp only [D]; ring
  have o5p {s : ℝ} (hs : s ∈ Ico 0 T) {x : M} (hx : x ∈ Q) (i : Fin n) :
      (F.metric s).cV x (E i x) ≤ W := by
    have hh := (hframe hs hx (cb i)).2
    have hcb : ‖cb i‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i
    rw [hcb, one_pow, mul_one] at hh
    rw [bXk (ik3 hx), RiemannianMetric.cV]
    exact Real.sqrt_le_sqrt hh
  constructor
  · refine ⟨d⁻¹, inv_nonneg.mpr hd.le, ?_⟩
    intro s hs x hx i j
    have hpos : (G s x).IsInvertible := by
      apply d7Y
      intro v hv
      rw [aQ4 s (ik3 hx)]
      exact (mul_pos hd (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
        (hframe (hold hs) hx v).1
    let v := ContinuousLinearMap.inverse (G s x) (EuclideanSpace.proj j)
    have hinv : G s x v = EuclideanSpace.proj j := hpos.self_apply_inverse _
    have hdiag : G s x v v = v j := by rw [hinv]; rfl
    have hnorm : d * ‖v‖ ^ 2 ≤ ‖v‖ := by
      have hh := (hframe (hold hs) hx v).1
      rw [← aQ4 s (ik3 hx), hdiag] at hh
      exact hh.trans ((le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j))
    have hv : ‖v‖ ≤ d⁻¹ := by
      by_cases hz : ‖v‖ = 0
      · rw [hz]
        exact inv_nonneg.mpr hd.le
      · have alA := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hz)
        have hmul : (d * ‖v‖) * ‖v‖ ≤ 1 * ‖v‖ := by nlinarith only [hnorm]
        have hdv : d * ‖v‖ ≤ 1 := (mul_le_mul_iff_left₀ alA).mp hmul
        rw [inv_eq_one_div]
        exact (le_div_iff₀ hd).mpr (by nlinarith only [hdv])
    exact (show |v i| ≤ ‖v‖ from by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i).trans hv
  · intro k
    obtain ⟨A, hA, aUl⟩ := vOs hT F hRm ha haT k
    refine ⟨A * W ^ (k + 4), mul_nonneg hA (pow_nonneg hW _), ?_⟩
    intro s hs x hx α
    have hb := o4p
      (F.connection s) k e.open_baseSet (fun j => E (α j.castSucc))
      (fun j => hE (α j.castSucc)) (ik3 hx) (E (α (Fin.last (k + 3))) x)
    have hp : (∏ j : Fin (k + 3), (F.metric s).cV x (E (α j.castSucc) x)) ≤
        W ^ (k + 3) := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        RiemannianMetric.cV] using
        (Finset.prod_le_prod
          (fun j (_ : j ∈ (Finset.univ : Finset (Fin (k + 3)))) => Real.sqrt_nonneg _)
          (fun j (_ : j ∈ (Finset.univ : Finset (Fin (k + 3)))) =>
            o5p (hold hs) hx (α j.castSucc)))
    have hAp := aUl s hs x
    have hp0 : 0 ≤ ∏ j : Fin (k + 3), (F.metric s).cV x (E (α j.castSucc) x) :=
      Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)
    calc
      |L k s α x| ≤ _ := hb
      _ ≤ A * W ^ (k + 3) * W :=
        mul_le_mul (mul_le_mul hAp hp hp0 hA)
          (o5p (hold hs) hx (α (Fin.last (k + 3))))
          (Real.sqrt_nonneg _) (mul_nonneg hA (pow_nonneg hW _))
      _ = A * W ^ (k + 4) := by rw [pow_succ W (k + 3)]; ring
end PoincareMT.bY.Local
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set Filter
namespace PoincareMT.bY.Local
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
theorem gBk
    {n : ℕ} {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {f g : Qa ℝ (Fin n) → ℝ}
    (hf : Qd ℝ ∞ f U) (hg : Qd ℝ ∞ g U)
    {x : Qa ℝ (Fin n)} (hx : x ∈ U) (q : ℕ)
    {A B : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hfb : ∀ p ≤ q, ‖iteratedFDeriv ℝ p f x‖ ≤ A)
    (hgb : ∀ p ≤ q, ‖iteratedFDeriv ℝ p g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ q (fun z => f z * g z) x‖ ≤ (2 : ℝ) ^ q * A * B := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hx
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl q)
  simp_rw [iteratedFDerivWithin_of_isOpen _ hU hx] at h
  calc
    _ ≤ ∑ i ∈ Finset.range (q + 1),
        (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
          ‖iteratedFDeriv ℝ (q - i) g x‖ := h
    _ ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left
          (hfb i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (Nat.cast_nonneg _)
      · exact hgb (q - i) (Nat.sub_le _ _)
      · exact norm_nonneg _
      · exact mul_nonneg (Nat.cast_nonneg _) hA
    _ = (2 : ℝ) ^ q * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hc : (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ)) = (2 : ℝ) ^ q := by
        exact_mod_cast Nat.sum_range_choose q
      rw [hc]
theorem o5q
    {n : ℕ} {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {f : Qa ℝ (Fin n) → ℝ}
    {b : Fin n → Qa ℝ (Fin n) → ℝ}
    (_hf : Qd ℝ ∞ f U)
    (hb : ∀ i, Qd ℝ ∞ (b i) U)
    (hderiv : ∀ y ∈ U, ∀ i : Fin n,
      fderiv ℝ f y (EuclideanSpace.single i 1) = b i y)
    {x : Qa ℝ (Fin n)} (hx : x ∈ U) (q : ℕ)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i : Fin n, ‖iteratedFDeriv ℝ q (b i) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ (q + 1) f x‖ ≤ (n : ℝ) * B := by
  classical
  let V := Qa ℝ (Fin n)
  let S := fun i : Fin n => (ContinuousLinearMap.id ℝ ℝ).smulRight
    (EuclideanSpace.proj i : V →L[ℝ] ℝ)
  have r8 (i : Fin n) : ‖(EuclideanSpace.proj i : V →L[ℝ] ℝ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖v i‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using PiLp.norm_apply_le v i
  have hS (i : Fin n) : ‖S i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro r
    change ‖r • (EuclideanSpace.proj i : V →L[ℝ] ℝ)‖ ≤ 1 * ‖r‖
    rw [norm_smul, one_mul]
    exact (mul_le_mul_of_nonneg_left (r8 i) (norm_nonneg r)).trans_eq (mul_one _)
  have heq : fderiv ℝ f =ᶠ[𝓝 x] fun y => ∑ i : Fin n, S i (b i y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    apply ContinuousLinearMap.ext
    intro v
    have hv : (∑ i : Fin n, v i • EuclideanSpace.single i 1) = v := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
    calc
      fderiv ℝ f y v = fderiv ℝ f y (∑ i : Fin n, v i • EuclideanSpace.single i 1) :=
        congrArg (fderiv ℝ f y) hv.symm
      _ = ∑ i : Fin n, v i * b i y := by simp only [map_sum, map_smul, hderiv y hy,
        smul_eq_mul]
      _ = (∑ i : Fin n, S i (b i y)) v := by
        simp only [sum_apply, S, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul, mul_comm]
        rfl
  rw [← norm_iteratedFDeriv_fderiv, (heq.iteratedFDeriv ℝ q).eq_of_nhds]
  have hsmooth (i : Fin n) : Qf ℝ ∞ (fun y => S i (b i y)) x :=
    (S i).contDiff.contDiffAt.comp x ((hb i).contDiffAt (hU.mem_nhds hx))
  rw [iteratedFDeriv_fun_sum_apply (fun i _ =>
    (hsmooth i).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl q))]
  calc
    _ ≤ ∑ i : Fin n, ‖iteratedFDeriv ℝ q (fun y => S i (b i y)) x‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, B := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ‖S i‖ * ‖iteratedFDeriv ℝ q (b i) x‖ :=
          (S i).norm_iteratedFDeriv_comp_left
            ((hb i).contDiffAt (hU.mem_nhds hx))
            (ENat.natCast_le_of_coe_top_le_withTop le_rfl q)
        _ ≤ ‖S i‖ * B := mul_le_mul_of_nonneg_left (hbound i) (norm_nonneg (S i))
        _ ≤ 1 * B := mul_le_mul_of_nonneg_right (hS i) hB
        _ = B := one_mul B
    _ = (n : ℝ) * B := by simp
theorem o5j
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {T C a : ℝ} (hT : 0 < T) (F : bY n M (Ico 0 T))
    (hRm : ∀ s ∈ Ico 0 T, ∀ x : M,
      (F.connection s).iQ x ≤ C)
    (ha : 0 < a) (haT : a < T) (x0 : M)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (aHh : K ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x0).target)
    (m : ℕ) :
    let V := EuclideanSpace ℝ (Fin n)
    let c := chartAt V x0
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame cb
    let theta := e.localFrameCoeff (𝓡 n) cb
    let Gamma := fun (s : ℝ) (i j l : Fin n) (z : V) =>
      theta l (c.symm z)
        ((F.connection s).connection (E j) (c.symm z) (E i (c.symm z)))
    let G := fun (s : ℝ) (x : M) => ContinuousLinearMap.inCoordinates V
      (TangentSpace (𝓡 n)) (V →L[ℝ] ℝ)
      (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
      x0 x x0 x ((F.metric s).inner x)
    let H := fun (s : ℝ) (i j : Fin n) (z : V) =>
      (G s (c.symm z)).inverse (EuclideanSpace.proj j) i
    let L := fun (r : ℕ) (s : ℝ) (alpha : Fin (r + 4) → Fin n) (z : V) =>
      (F.metric s).inner (c.symm z)
        (arL (F.connection s) r
          (fun j : Fin (r + 3) => E (alpha j.castSucc)) (c.symm z))
        (E (alpha (Fin.last (r + 3))) (c.symm z))
    (∃ A : ℝ, 0 ≤ A ∧
      ∀ q < m, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ i j l : Fin n,
        ‖iteratedFDeriv ℝ q (Gamma s i j l) z‖ ≤ A) →
    (∃ B : ℝ, 0 ≤ B ∧
      ∀ q ≤ m, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ i j : Fin n,
        ‖iteratedFDeriv ℝ q (H s i j) z‖ ≤ B) ∧
    (∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ q ≤ m, ∀ s ∈ Ico a T, ∀ z ∈ K,
        ∀ alpha : Fin (r + 4) → Fin n,
          ‖iteratedFDeriv ℝ q (L r s alpha) z‖ ≤ B) := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let V := EuclideanSpace ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let theta := e.localFrameCoeff (𝓡 n) cb
  let Gamma := fun (s : ℝ) (i j l : Fin n) (z : V) =>
    theta l (c.symm z)
      ((F.connection s).connection (E j) (c.symm z) (E i (c.symm z)))
  let G := fun (s : ℝ) (x : M) => ContinuousLinearMap.inCoordinates V
    (TangentSpace (𝓡 n)) (V →L[ℝ] ℝ)
    (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
    x0 x x0 x ((F.metric s).inner x)
  let H := fun (s : ℝ) (i j : Fin n) (z : V) =>
    (G s (c.symm z)).inverse (EuclideanSpace.proj j) i
  let L := fun (r : ℕ) (s : ℝ) (alpha : Fin (r + 4) → Fin n) (z : V) =>
    (F.metric s).inner (c.symm z)
      (arL (F.connection s) r
        (fun j : Fin (r + 3) => E (alpha j.castSucc)) (c.symm z))
      (E (alpha (Fin.last (r + 3))) (c.symm z))
  change (∃ A : ℝ, 0 ≤ A ∧
      ∀ q < m, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ i j l : Fin n,
        ‖iteratedFDeriv ℝ q (Gamma s i j l) z‖ ≤ A) →
    (∃ B : ℝ, 0 ≤ B ∧
      ∀ q ≤ m, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ i j : Fin n,
        ‖iteratedFDeriv ℝ q (H s i j) z‖ ≤ B) ∧
    (∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ q ≤ m, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ alpha : Fin (r + 4) → Fin n,
        ‖iteratedFDeriv ℝ q (L r s alpha) z‖ ≤ B)
  rintro ⟨A, hA, aUl⟩
  have hbase {z : V} (hz : z ∈ c.target) : c.symm z ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
  let Q := c.symm '' K
  have hQ : IsCompact Q := hK.image_of_continuousOn (c.continuousOn_symm.mono aHh)
  have dSB : Q ⊆ e.baseSet := by
    rintro y ⟨z, hz, rfl⟩
    exact hbase (aHh hz)
  have hE (i : Fin n) : ContMDiffOn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (E i)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb i
  have lC (f : M → ℝ)
      (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f e.baseSet) :
      ContDiffOn ℝ ∞ (fun z => f (c.symm z)) c.target :=
    (hf.comp (contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0))
      (fun z hz => hbase hz)).contDiffOn
  have acg (s : ℝ) : RiemannianMetric.ahF
      (fun _ : ℝ => F.metric s) Set.univ :=
    ((F.metric s).contMDiff.comp contMDiff_snd).contMDiffOn
  have dSA (s : ℝ) (i j l : Fin n) :
      ContDiffOn ℝ ∞ (Gamma s i j l) c.target := by
    apply lC (fun y => theta l y ((F.connection s).connection (E j) y (E i y)))
    exact contMDiffOn_localFrameCoeff cb e.open_baseSet subset_rfl
      ((F.connection s).baN e.open_baseSet
        (E i) (E j) (hE i) (hE j)) l
  have cmK (s : ℝ) (i j : Fin n) :
      ContDiffOn ℝ ∞ (H s i j) c.target := by
    have hInv : ContMDiffOn (𝓡 n) 𝓘(ℝ, (V →L[ℝ] ℝ) →L[ℝ] V) ∞
        (fun y => (G s y).inverse) e.baseSet :=
      (bI5 (acg s) x0).2.2.comp
        (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
          (fun y : M => ((0 : ℝ), y)) e.baseSet from
          contMDiffOn_const.prodMk contMDiffOn_id)
        (fun y hy => ⟨Set.mem_univ (0 : ℝ), hy⟩)
    apply lC (fun y => (EuclideanSpace.proj i : V →L[ℝ] ℝ)
      ((G s y).inverse (EuclideanSpace.proj j)))
    exact (EuclideanSpace.proj i : V →L[ℝ] ℝ).contMDiff.comp_contMDiffOn
      (hInv.clm_apply (contMDiffOn_const (c := EuclideanSpace.proj j)))
  have db0 (r : ℕ) (s : ℝ) (alpha : Fin (r + 4) → Fin n) :
      ContDiffOn ℝ ∞ (L r s alpha) c.target := by
    apply lC (fun y => (F.metric s).inner y
      (arL (F.connection s) r
        (fun j : Fin (r + 3) => E (alpha j.castSucc)) y)
      (E (alpha (Fin.last (r + 3))) y))
    exact (contMDiffOn_family_metric_pair (acg s)
      (arL (F.connection s) r
        (fun j : Fin (r + 3) => E (alpha j.castSucc)))
      (E (alpha (Fin.last (r + 3))))
      (cBg (F.connection s)
        e.open_baseSet r _ (fun j => hE (alpha j.castSucc)))
      (hE (alpha (Fin.last (r + 3))))).comp
      (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M => ((0 : ℝ), y)) e.baseSet from
        contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y hy => ⟨Set.mem_univ (0 : ℝ), hy⟩)
  have dzu (s : ℝ) (z : V) (hz : z ∈ c.target) (i j k : Fin n) :
      fderiv ℝ (H s j k) z (EuclideanSpace.single i 1) =
        -(∑ p : Fin n, (Gamma s i p j z * H s p k z +
          Gamma s i p k z * H s j p z)) :=
    ikF (F.connection s) x0 z hz i j k
  have d5S (r : ℕ) (s : ℝ) (z : V) (hz : z ∈ c.target)
      (i : Fin n) (alpha : Fin (r + 4) → Fin n) :
      fderiv ℝ (L r s alpha) z (EuclideanSpace.single i 1) =
        L (r + 1) s (Fin.cons i alpha) z +
          ∑ j : Fin (r + 4), ∑ p : Fin n,
            Gamma s i (alpha j) p z * L r s (Function.update alpha j p) z :=
    vOY
      (F.connection s) x0 r z hz i alpha
  have hsum {N : ℕ} (f : Fin N → V → ℝ)
      (hf : ∀ i, ContDiffOn ℝ ∞ (f i) c.target)
      (z : V) (hz : z ∈ c.target) (q : ℕ) (B : ℝ)
      (hb : ∀ i, ‖iteratedFDeriv ℝ q (f i) z‖ ≤ B) :
      ‖iteratedFDeriv ℝ q (fun y => ∑ i, f i y) z‖ ≤ (N : ℝ) * B := by
    rw [iteratedFDeriv_fun_sum_apply
      (fun i _ => ((hf i).contDiffAt (c.open_target.mem_nhds hz)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl q))]
    calc
      _ ≤ ∑ i : Fin N, ‖iteratedFDeriv ℝ q (f i) z‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, B := Finset.sum_le_sum (fun i _ => hb i)
      _ = (N : ℝ) * B := by simp
  have hadd (f g : V → ℝ) (hf : ContDiffOn ℝ ∞ f c.target)
      (hg : ContDiffOn ℝ ∞ g c.target) (z : V) (hz : z ∈ c.target) (q : ℕ) :
      ‖iteratedFDeriv ℝ q (fun y => f y + g y) z‖ ≤
        ‖iteratedFDeriv ℝ q f z‖ + ‖iteratedFDeriv ℝ q g z‖ := by
    rw [fun_iteratedFDeriv_add_apply
      ((hf.contDiffAt (c.open_target.mem_nhds hz)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl q))
      ((hg.contDiffAt (c.open_target.mem_nhds hz)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl q))]
    exact norm_add_le _ _
  obtain ⟨⟨BH0, vTQ, hH0⟩, hL0⟩ :=
    vTP hT F hRm ha haT x0 hQ dSB
  have jeV (s : ℝ) (hs : s ∈ Ico a T) (z : V) (hz : z ∈ K) (i j : Fin n) :
      ‖iteratedFDeriv ℝ 0 (H s i j) z‖ ≤ BH0 := by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact hH0 s hs (c.symm z) (mem_image_of_mem _ hz) i j
  have hL0' (r : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ alpha : Fin (r + 4) → Fin n,
        ‖iteratedFDeriv ℝ 0 (L r s alpha) z‖ ≤ B := by
    obtain ⟨B, hB, hb⟩ := hL0 r
    refine ⟨B, hB, ?_⟩
    intro s hs z hz alpha
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact hb s hs (c.symm z) (mem_image_of_mem _ hz) alpha
  have hind : ∀ q ≤ m,
      (∃ B : ℝ, 0 ≤ B ∧
        ∀ p ≤ q, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ i j : Fin n,
          ‖iteratedFDeriv ℝ p (H s i j) z‖ ≤ B) ∧
      (∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧
        ∀ p ≤ q, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ alpha : Fin (r + 4) → Fin n,
          ‖iteratedFDeriv ℝ p (L r s alpha) z‖ ≤ B) := by
    intro q
    induction q with
    | zero =>
      intro _
      constructor
      · refine ⟨BH0, vTQ, ?_⟩
        intro p hp s hs z hz i j
        have hp0 : p = 0 := Nat.eq_zero_of_le_zero hp
        subst p
        exact jeV s hs z hz i j
      · intro r
        obtain ⟨B, hB, hb⟩ := hL0' r
        refine ⟨B, hB, ?_⟩
        intro p hp s hs z hz alpha
        have hp0 : p = 0 := Nat.eq_zero_of_le_zero hp
        subst p
        exact hb s hs z hz alpha
    | succ q ih =>
      intro hqm
      obtain ⟨⟨BH, hBH, bpX⟩, biT⟩ := ih (Nat.le_succ q |>.trans hqm)
      have hq : q < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self q) hqm
      have lzT (s : ℝ) (hs : s ∈ Ico a T) (z : V) (hz : z ∈ K)
          (i j l : Fin n) (p : ℕ) (hp : p ≤ q) :
          ‖iteratedFDeriv ℝ p (Gamma s i j l) z‖ ≤ A :=
        aUl p (hp.trans_lt hq) s hs z hz i j l
      constructor
      · let P := (2 : ℝ) ^ q * A * BH
        let C1 := (n : ℝ) * (P + P)
        have hP : 0 ≤ P := by dsimp only [P]; positivity
        have hC1 : 0 ≤ C1 := mul_nonneg (Nat.cast_nonneg _) (add_nonneg hP hP)
        refine ⟨max BH ((n : ℝ) * C1), hBH.trans (le_max_left _ _), ?_⟩
        intro p hp s hs z hz j k
        by_cases hpq : p ≤ q
        · exact (bpX p hpq s hs z hz j k).trans (le_max_left _ _)
        have jHS : p = q + 1 := by omega
        subst p
        let b := fun (i : Fin n) (y : V) =>
          -(∑ l : Fin n, (Gamma s i l j y * H s l k y +
            Gamma s i l k y * H s j l y))
        have gBi (i : Fin n) : ContDiffOn ℝ ∞ (b i) c.target :=
          (ContDiffOn.sum (fun l _ =>
            ((dSA s i l j).mul (cmK s l k)).add
              ((dSA s i l k).mul (cmK s j l)))).neg
        have ik2 (i : Fin n) : ‖iteratedFDeriv ℝ q (b i) z‖ ≤ C1 := by
          change ‖iteratedFDeriv ℝ q (-(fun y : V =>
            ∑ l : Fin n, (Gamma s i l j y * H s l k y +
              Gamma s i l k y * H s j l y))) z‖ ≤ C1
          rw [iteratedFDeriv_neg_apply (𝕜 := ℝ) (i := q) (x := z), norm_neg]
          apply hsum _ (fun l =>
            ((dSA s i l j).mul (cmK s l k)).add
              ((dSA s i l k).mul (cmK s j l))) z (aHh hz) q (P + P)
          intro l
          apply (hadd _ _ ((dSA s i l j).mul (cmK s l k))
            ((dSA s i l k).mul (cmK s j l)) z (aHh hz) q).trans
          apply add_le_add
          · exact gBk c.open_target
              (dSA s i l j) (cmK s l k) (aHh hz) q hA hBH
              (lzT s hs z hz i l j) (fun p hp => bpX p hp s hs z hz l k)
          · exact gBk c.open_target
              (dSA s i l k) (cmK s j l) (aHh hz) q hA hBH
              (lzT s hs z hz i l k) (fun p hp => bpX p hp s hs z hz j l)
        exact (o5q c.open_target
          (cmK s j k) gBi (fun y hy i => dzu s y hy i j k)
          (aHh hz) q hC1 ik2).trans (le_max_right _ _)
      · intro r
        obtain ⟨BL, hBL, o5s⟩ := biT r
        obtain ⟨BN, hBN, vTR⟩ := biT (r + 1)
        let P := (2 : ℝ) ^ q * A * BL
        let C1 := BN + (r + 4 : ℕ) * ((n : ℝ) * P)
        have hP : 0 ≤ P := by dsimp only [P]; positivity
        have hC1 : 0 ≤ C1 := by dsimp only [C1]; positivity
        refine ⟨max BL ((n : ℝ) * C1), hBL.trans (le_max_left _ _), ?_⟩
        intro p hp s hs z hz alpha
        by_cases hpq : p ≤ q
        · exact (o5s p hpq s hs z hz alpha).trans (le_max_left _ _)
        have jHS : p = q + 1 := by omega
        subst p
        let d := fun (i : Fin n) (j : Fin (r + 4)) (l : Fin n) (y : V) =>
          Gamma s i (alpha j) l y * L r s (Function.update alpha j l) y
        let b := fun (i : Fin n) (y : V) =>
          L (r + 1) s (Fin.cons i alpha) y + ∑ j : Fin (r + 4), ∑ l : Fin n, d i j l y
        have dOS (i : Fin n) (j : Fin (r + 4)) (l : Fin n) :
            ContDiffOn ℝ ∞ (d i j l) c.target :=
          (dSA s i (alpha j) l).mul (db0 r s (Function.update alpha j l))
        have gBi (i : Fin n) : ContDiffOn ℝ ∞ (b i) c.target :=
          (db0 (r + 1) s (Fin.cons i alpha)).add
            (ContDiffOn.sum (fun j _ => ContDiffOn.sum (fun l _ => dOS i j l)))
        have ik2 (i : Fin n) : ‖iteratedFDeriv ℝ q (b i) z‖ ≤ C1 := by
          apply (hadd _ _ (db0 (r + 1) s (Fin.cons i alpha))
            (ContDiffOn.sum (fun j _ => ContDiffOn.sum (fun l _ => dOS i j l)))
            z (aHh hz) q).trans
          apply add_le_add (vTR q le_rfl s hs z hz (Fin.cons i alpha))
          apply hsum _ (fun j => ContDiffOn.sum (fun l _ => dOS i j l))
            z (aHh hz) q ((n : ℝ) * P)
          intro j
          apply hsum _ (dOS i j) z (aHh hz) q P
          intro l
          exact gBk c.open_target
            (dSA s i (alpha j) l) (db0 r s (Function.update alpha j l))
            (aHh hz) q hA hBL (lzT s hs z hz i (alpha j) l)
            (fun p hp => o5s p hp s hs z hz (Function.update alpha j l))
        exact (o5q c.open_target
          (db0 r s alpha) gBi (fun y hy i => d5S r s y hy i alpha)
          (aHh hz) q hC1 ik2).trans (le_max_right _ _)
  exact hind m le_rfl
end PoincareMT.bY.Local
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold MeasureTheory Set
universe u
namespace PoincareMT.bY.Local
theorem vNT
    {n : ℕ} {I X : Type*} [Fintype I] [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {a : X → EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    (hac : ∀ i j, ContinuousOn
      (fun p : X × EuclideanSpace ℝ (Fin n) => a p.1 p.2 i j) (K ×ˢ V))
    (ha : ∀ t ∈ K, ∀ i j, ContDiffOn ℝ 1 (fun x => a t x i j) V)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφV : tsupport φ ⊆ V) {lambda CU CR : ℝ}
    (aaY : 0 < lambda) (hCU : 0 ≤ CU) (hCR : 0 ≤ CR)
    (eRe : ∀ t ∈ K, ∀ x ∈ tsupport φ, ∀ z : Fin n → ℝ,
      lambda * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, a t x i j * z i * z j) :
    letI : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
    letI : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K,
      ∀ f : I → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, ContDiffOn ℝ 2 (f i) V) →
      ∀ U : I → EuclideanSpace ℝ (Fin n) → Fin n → ℝ,
      (∀ i j, ContDiffOn ℝ 1 (fun x => U i x j) V) →
      ∀ W v : I → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, ContinuousOn (W i) V) → (∀ i, ContinuousOn (v i) V) →
      ∀ rho : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn rho V →
      (∀ x ∈ tsupport φ, 0 ≤ rho x) →
      (∀ x ∈ tsupport φ, (∑ i, f i x ^ 2) ≤ rho x) →
      (∀ x ∈ tsupport φ, (∑ i, ∑ j, (U i x j) ^ 2) ≤ CU * rho x) →
      (∀ x ∈ tsupport φ, (∑ i, 2 * f i x * W i x) ≤
        lambda / 4 * (∑ i, ∑ j,
          (fderiv ℝ (f i) x (EuclideanSpace.single j 1)) ^ 2) + CR * rho x) →
      (∀ i, ∀ x ∈ V, v i x =
        (∑ j, fderiv ℝ
          (fun y => ∑ k, a t y j k * fderiv ℝ (f i) y (EuclideanSpace.single k 1))
          x (EuclideanSpace.single j 1)) +
        (∑ j, fderiv ℝ (fun y => U i y j) x (EuclideanSpace.single j 1)) + W i x) →
      (∑ i, ∫ x, 2 * φ x ^ 2 * f i x * v i x) ≤
        C * (∫ x in tsupport φ, rho x) - lambda / 4 *
          (∑ i, ∫ x, φ x ^ 2 * ∑ j,
            (fderiv ℝ (f i) x (EuclideanSpace.single j 1)) ^ 2) := by
  let : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
  let : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
  classical
  obtain ⟨CE, hCE, hell⟩ := vND
    hK hV hac ha hφ hφc hφV aaY eRe
  obtain ⟨CD, hCD, hdiv⟩ := lyC hV hφ hφc hφV
  obtain ⟨b, hb⟩ := hφc.exists_bound_of_continuousOn (hφ.continuous.pow 2).continuousOn
  let B := max b 0
  have hB : 0 ≤ B := le_max_right _ _
  have a34 (x) (hx : x ∈ tsupport φ) : φ x ^ 2 ≤ B :=
    (le_abs_self _).trans ((hb x hx).trans (le_max_left _ _))
  let cU := 1 + 1 / lambda
  have hcU : 0 ≤ cU := by dsimp [cU]; positivity
  let C := 2 * (CE + CD) + (2 * cU * CU + CR) * B
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro t ht f hf U hU W v hW hv rho jD cOX hfs hUs hWs heq
  let e (j : Fin n) := EuclideanSpace.single j (1 : ℝ)
  let q (i : I) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :=
    ∑ k, a t x j k * fderiv ℝ (f i) x (e k)
  let El (i : I) (x : EuclideanSpace ℝ (Fin n)) :=
    φ x ^ 2 * f i x * ∑ j, fderiv ℝ (fun y => q i y j) x (e j)
  let Di (i : I) (x : EuclideanSpace ℝ (Fin n)) :=
    φ x ^ 2 * f i x * ∑ j, fderiv ℝ (fun y => U i y j) x (e j)
  let Re (i : I) (x : EuclideanSpace ℝ (Fin n)) :=
    φ x ^ 2 * (2 * f i x * W i x)
  let Gr (i : I) (x : EuclideanSpace ℝ (Fin n)) :=
    φ x ^ 2 * ∑ j, (fderiv ℝ (f i) x (e j)) ^ 2
  let Fl (i : I) (x : EuclideanSpace ℝ (Fin n)) := φ x ^ 2 * ∑ j, (U i x j) ^ 2
  let Z (x : EuclideanSpace ℝ (Fin n)) := φ x ^ 2 * rho x
  have amm (Q : EuclideanSpace ℝ (Fin n) → ℝ) (hQ : ContinuousOn Q V)
      (hzero : ∀ x ∉ tsupport φ, Q x = 0) : Integrable Q := by
    have hQc : HasCompactSupport Q := by
      apply hφc.mono'
      intro x hx
      by_contra hxφ
      exact hx (hzero x hxφ)
    have dSs : Continuous Q := by
      apply continuous_iff_continuousAt.mpr
      intro x
      by_cases hx : x ∈ V
      · exact hQ.continuousAt (hV.mem_nhds hx)
      · apply continuousAt_const.congr_of_eventuallyEq
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds
          (show x ∉ tsupport φ from fun h => hx (hφV h))] with y hy
        exact hzero y hy
    exact dSs.integrable_of_hasCompactSupport hQc
  have hpartial (i : I) (j : Fin n) : ContDiffOn ℝ 1
      (fun x => fderiv ℝ (f i) x (e j)) V :=
    ((hf i).fderiv_of_isOpen hV (by norm_num)).clm_apply contDiffOn_const
  have hq (i : I) (j : Fin n) : ContDiffOn ℝ 1 (fun x => q i x j) V :=
    ContDiffOn.sum (fun k _ => (ha t ht j k).mul (hpartial i k))
  have hEl (i : I) : Integrable (El i) := amm _
    (((hφ.continuous.continuousOn.pow 2).mul (hf i).continuousOn).mul
      (continuousOn_finsetSum _ (fun j _ =>
        ((hq i j).continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const)))
    (fun x hx => by simp [El, image_eq_zero_of_notMem_tsupport hx])
  have hDi (i : I) : Integrable (Di i) := amm _
    (((hφ.continuous.continuousOn.pow 2).mul (hf i).continuousOn).mul
      (continuousOn_finsetSum _ (fun j _ =>
        ((hU i j).continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const)))
    (fun x hx => by simp [Di, image_eq_zero_of_notMem_tsupport hx])
  have hRe (i : I) : Integrable (Re i) := amm _
    ((hφ.continuous.continuousOn.pow 2).mul
      ((continuousOn_const.mul (hf i).continuousOn).mul (hW i)))
    (fun x hx => by simp [Re, image_eq_zero_of_notMem_tsupport hx])
  have hGr (i : I) : Integrable (Gr i) := amm _
    ((hφ.continuous.continuousOn.pow 2).mul
      (continuousOn_finsetSum _ (fun j _ => (hpartial i j).continuousOn.pow 2)))
    (fun x hx => by simp [Gr, image_eq_zero_of_notMem_tsupport hx])
  have hFl (i : I) : Integrable (Fl i) := amm _
    ((hφ.continuous.continuousOn.pow 2).mul
      (continuousOn_finsetSum _ (fun j _ => (hU i j).continuousOn.pow 2)))
    (fun x hx => by simp [Fl, image_eq_zero_of_notMem_tsupport hx])
  have hZ : Integrable Z := amm _
    ((hφ.continuous.continuousOn.pow 2).mul jD)
    (fun x hx => by simp [Z, image_eq_zero_of_notMem_tsupport hx])
  have d49 : IntegrableOn rho (tsupport φ) :=
    ContinuousOn.integrableOn_compact hφc (jD.mono hφV)
  have hfi (i : I) : IntegrableOn (fun x => f i x ^ 2) (tsupport φ) :=
    ContinuousOn.integrableOn_compact hφc (((hf i).continuousOn.pow 2).mono hφV)
  let G := ∑ i, ∫ x, Gr i x
  let H := ∑ i, ∫ x in tsupport φ, f i x ^ 2
  let Rho := ∫ x in tsupport φ, rho x
  have hH : H ≤ Rho := by
    dsimp only [H, Rho]
    rw [← integral_finsetSum _ (fun i _ => hfi i)]
    exact setIntegral_mono_on (integrable_finsetSum _ (fun i _ => hfi i))
      d49 (isClosed_tsupport φ).measurableSet hfs
  have fLr : (∫ x, Z x) ≤ B * Rho := by
    have hi := d49.integrable_indicator (isClosed_tsupport φ).measurableSet
    have hpoint (x) : Z x ≤ B * (tsupport φ).indicator rho x := by
      by_cases hx : x ∈ tsupport φ
      · rw [indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_right (a34 x hx) (cOX x hx)
      · simp [Z, indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
    have h := integral_mono hZ (hi.const_mul B) hpoint
    simpa only [integral_const_mul, integral_indicator (isClosed_tsupport φ).measurableSet,
      Rho] using h
  have fEI : (∑ i, ∫ x, Fl i x) ≤ CU * ∫ x, Z x := by
    have hpoint (x) : (∑ i, Fl i x) ≤ CU * Z x := by
      by_cases hx : x ∈ tsupport φ
      · have h := mul_le_mul_of_nonneg_left (hUs x hx) (sq_nonneg (φ x))
        simpa only [Fl, Z, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using h
      · simp [Fl, Z, image_eq_zero_of_notMem_tsupport hx]
    have h := integral_mono (integrable_finsetSum _ (fun i _ => hFl i))
      (hZ.const_mul CU) hpoint
    simpa only [integral_finsetSum _ (fun i _ => hFl i), integral_const_mul] using h
  have eOk : (∑ i, ∫ x, Re i x) ≤ lambda / 4 * G + CR * ∫ x, Z x := by
    have hpoint (x) : (∑ i, Re i x) ≤ lambda / 4 * (∑ i, Gr i x) + CR * Z x := by
      by_cases hx : x ∈ tsupport φ
      · have h := mul_le_mul_of_nonneg_left (hWs x hx) (sq_nonneg (φ x))
        simpa only [Re, Gr, Z, e, mul_add, Finset.mul_sum,
          mul_assoc, mul_left_comm, mul_comm] using h
      · simp [Re, Gr, Z, image_eq_zero_of_notMem_tsupport hx]
    have h := integral_mono (integrable_finsetSum _ (fun i _ => hRe i))
      (((integrable_finsetSum _ (fun i _ => hGr i)).const_mul _).add
        (hZ.const_mul CR)) hpoint
    simpa only [Pi.add_apply, integral_finsetSum _ (fun i _ => hRe i), integral_add
      ((integrable_finsetSum _ (fun i _ => hGr i)).const_mul (lambda / 4))
      (hZ.const_mul CR), integral_const_mul,
      integral_finsetSum _ (fun i _ => hGr i), G] using h
  have lyO : (∑ i, ∫ x, El i x) ≤ -(lambda / 2) * G + CE * H := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hell t ht (f i) (hf i))
    simpa only [El, q, Gr, e, G, H, Finset.sum_add_distrib, Finset.mul_sum] using h
  have lyP : (∑ i, ∫ x, Di i x) ≤ lambda / 4 * G + CD * H +
      cU * (∑ i, ∫ x, Fl i x) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      hdiv (lambda / 4) (by positivity) (f i) ((hf i).of_le (by norm_num))
        (U i) (hU i))
    have aCV : 4 * (lambda / 4) = lambda := by ring
    simpa only [aCV, Di, Gr, Fl, e, G, H, cU,
      Finset.sum_add_distrib, Finset.mul_sum] using h
  have ikj : (∑ i, ∫ x, 2 * φ x ^ 2 * f i x * v i x) =
      2 * (∑ i, ∫ x, El i x) + 2 * (∑ i, ∫ x, Di i x) +
        (∑ i, ∫ x, Re i x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hsum : Integrable (fun x => 2 * El i x + 2 * Di i x) :=
      ((hEl i).const_mul 2).add ((hDi i).const_mul 2)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hEl i).const_mul 2) ((hDi i).const_mul 2),
      ← integral_add hsum (hRe i)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · rw [heq i x (hφV hx)]
      dsimp only [El, Di, Re, q, e]
      ring
    · simp [El, Di, Re, image_eq_zero_of_notMem_tsupport hx]
  rw [ikj]
  change _ ≤ C * Rho - lambda / 4 * G
  have hHF := mul_le_mul_of_nonneg_left hH
    (show 0 ≤ 2 * (CE + CD) by positivity)
  have hUF := mul_le_mul_of_nonneg_left fEI (show 0 ≤ 2 * cU by positivity)
  have hZF := mul_le_mul_of_nonneg_left fLr
    (show 0 ≤ 2 * cU * CU + CR by positivity)
  dsimp only [C]
  nlinarith only [lyO, lyP, eOk, hHF, hUF, hZF]
theorem vOL
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x0 : M) :
    let V := EuclideanSpace ℝ (Fin n)
    let c := chartAt V x0
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame b
    let theta := e.localFrameCoeff (𝓡 n) b
    let D := F.connection t
    let N := fun (P Q : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      D.connection Q y (P y)
    let R := fun (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      D.abO A B C y
    let K := fun (P A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      N P (R A B C) y - R (N P A) B C y -
        R A (N P B) C y - R A B (N P C) y
    let G := fun y : M =>
      ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
        (V →L[ℝ] ℝ) (fun z => TangentSpace (𝓡 n) z →L[ℝ] ℝ)
        x0 y x0 y ((F.metric t).inner y)
    let a := fun (y : M) (i d : Fin n) =>
      (ContinuousLinearMap.inverse (G y) (EuclideanSpace.proj d)) i
    let W := fun (i : Fin n) (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      ∑ d, a y i d • K (E d) A B C y
    let Gamma := fun (y : M) (i j l : Fin n) => theta l y (N (E i) (E j) y)
    let v := fun (z : V) (i l j k m : Fin n) =>
      theta l (c.symm z) (W i (E j) (E k) (E m) (c.symm z))
    ∀ z ∈ c.target, ∀ l j k m : Fin n,
      let x := c.symm z
      let u := E j x
      let v0 := E k x
      let w := E m x
      let Rp := D.curvature x
      let L := fun r s : TangentSpace (𝓡 n) x =>
        Rp (Rp u v0 r) s w - (2 : ℝ) • Rp v0 r (Rp s u w) +
          (2 : ℝ) • Rp r u (Rp v0 s w) + D.e4 x (Rp u v0 w) r • s -
          D.e4 x u r • Rp s v0 w - D.e4 x v0 r • Rp u s w -
          D.e4 x w r • Rp u v0 s
      HasDerivAt (fun s => theta l x ((F.connection s).curvature x u v0 w))
        ((∑ i, (fderiv ℝ (fun y => v y i l j k m) z (EuclideanSpace.single i 1) +
          ∑ p, (Gamma x i p i * v z p l j k m +
            Gamma x i p l * v z i p j k m - Gamma x i j p * v z i l p k m -
            Gamma x i k p * v z i l j p m - Gamma x i m p * v z i l j k p))) +
          theta l x (∑ i : Fin n, ∑ d : Fin n, a x i d • L (E i x) (E d x))) t := by
  classical
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  dsimp only
  let V := EuclideanSpace ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame b
  let theta := e.localFrameCoeff (𝓡 n) b
  let D := F.connection t
  let N := fun (P Q : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    D.connection Q y (P y)
  let R := fun (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    D.abO A B C y
  let K := fun (P A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    N P (R A B C) y - R (N P A) B C y -
      R A (N P B) C y - R A B (N P C) y
  let H := fun (P Q A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    N P (K Q A B C) y - K (N P Q) A B C y -
      K Q (N P A) B C y - K Q A (N P B) C y - K Q A B (N P C) y
  let G := fun y : M =>
    ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
      (V →L[ℝ] ℝ) (fun z => TangentSpace (𝓡 n) z →L[ℝ] ℝ)
      x0 y x0 y ((F.metric t).inner y)
  let a := fun (y : M) (i d : Fin n) =>
    (ContinuousLinearMap.inverse (G y) (EuclideanSpace.proj d)) i
  let W := fun (i : Fin n) (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    ∑ d, a y i d • K (E d) A B C y
  let Gamma := fun (y : M) (i j l : Fin n) => theta l y (N (E i) (E j) y)
  let Div := fun (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    ∑ i, (N (E i) (W i A B C) y - W i (N (E i) A) B C y -
      W i A (N (E i) B) C y - W i A B (N (E i) C) y +
      ∑ p, Gamma y i p i • W p A B C y)
  let v := fun (z : V) (i l j k m : Fin n) =>
    theta l (c.symm z) (W i (E j) (E k) (E m) (c.symm z))
  intro z hz l j k m
  let x := c.symm z
  have hx : x ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
  have hE (i : Fin n) : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞
      (T% (E i)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b i
  let bn := (F.metric t).orthonormalBasis x
  let ext := fun u : TangentSpace (𝓡 n) x => FiberBundle.extend V u
  let u := E j x
  let v0 := E k x
  let w := E m x
  let Rp := D.curvature x
  let P := fun u : TangentSpace (𝓡 n) x => ∑ r, D.e4 x u (bn r) • bn r
  let Q := (∑ r, (Rp (Rp u v0 (bn r)) (bn r) w -
      (2 : ℝ) • Rp v0 (bn r) (Rp (bn r) u w) +
      (2 : ℝ) • Rp (bn r) u (Rp v0 (bn r) w))) +
    P (Rp u v0 w) - Rp (P u) v0 w - Rp u (P v0) w - Rp u v0 (P w)
  let L := fun r s : TangentSpace (𝓡 n) x =>
    Rp (Rp u v0 r) s w - (2 : ℝ) • Rp v0 r (Rp s u w) +
      (2 : ℝ) • Rp r u (Rp v0 s w) + D.e4 x (Rp u v0 w) r • s -
      D.e4 x u r • Rp s v0 w - D.e4 x v0 r • Rp u s w -
      D.e4 x w r • Rp u v0 s
  have htrace : (∑ r, H (ext (bn r)) (ext (bn r)) (ext u) (ext v0) (ext w) x) =
      ∑ i, ∑ d, a x i d • H (E i) (E d) (E j) (E k) (E m) x :=
    vOM D x0 hx (E j) (E k) (E m) (hE j) (hE k) (hE m)
  have hdiv : (∑ i, ∑ d, a x i d • H (E i) (E d) (E j) (E k) (E m) x) =
      Div (E j) (E k) (E m) x :=
    vON D x0 z hz
      (E j) (E k) (E m) (hE j) (hE k) (hE m)
  have jU : theta l x (Div (E j) (E k) (E m) x) =
      ∑ i, (fderiv ℝ (fun y => v y i l j k m) z (EuclideanSpace.single i 1) +
        ∑ p, (Gamma x i p i * v z p l j k m +
          Gamma x i p l * v z i p j k m - Gamma x i j p * v z i l p k m -
          Gamma x i k p * v z i l j p m - Gamma x i m p * v z i l j k p)) :=
    vOO D x0 z hz l j k m
  have hQ : Q = ∑ i : Fin n, ∑ d : Fin n, a x i d • L (E i x) (E d x) :=
    vOP D x0 x hx u v0 w
  have htime := o3F F ht x u v0 w
  let : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ V (TangentSpace (𝓡 n)) x
  have hs := (theta l x).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t htime
  change HasDerivAt (fun s => theta l x ((F.connection s).curvature x u v0 w))
    (theta l x ((∑ r, H (ext (bn r)) (ext (bn r)) (ext u) (ext v0) (ext w) x) + Q)) t at hs
  rw [htrace, hdiv, map_add, jU, hQ] at hs
  exact hs
theorem vNS
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J) {K : Set ℝ}
    (hK : IsCompact K) (hKJ : K ⊆ J) (x0 : M)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsCompact Q)
    (ikg : Q ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x0).target) :
    let V := EuclideanSpace ℝ (Fin n)
    let c := chartAt V x0
    let G := fun (t : ℝ) (z : V) =>
      ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
        (V →L[ℝ] ℝ) (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
        x0 (c.symm z) x0 (c.symm z) ((F.metric t).inner (c.symm z))
    let a := fun (t : ℝ) (z : V) (i j : Fin n) =>
      ((G t z).inverse (EuclideanSpace.proj j)) i
    ∃ lambda : ℝ, 0 < lambda ∧ ∀ t ∈ K, ∀ z ∈ Q, ∀ v : Fin n → ℝ,
      lambda * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, a t z i j * v i * v j := by
  classical
  let V := EuclideanSpace ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let G := fun (p : ℝ × V) =>
    ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
      (V →L[ℝ] ℝ) (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
      x0 (c.symm p.2) x0 (c.symm p.2) ((F.metric p.1).inner (c.symm p.2))
  have hbase (z : V) (hz : z ∈ Q) : c.symm z ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target (ikg hz)
  have hGc : ContinuousOn G (K ×ˢ Q) :=
    (bI5 F.smooth x0).2.1.continuousOn.comp
      (continuousOn_fst.prodMk ((c.continuousOn_symm.mono ikg).comp
        continuousOn_snd (fun p hp => hp.2)))
      (fun p hp => ⟨hKJ hp.1, hbase p.2 hp.2⟩)
  have d7 (p : ℝ × V) (hp : p ∈ K ×ˢ Q) (v w : V) :
      G p v w = (F.metric p.1).inner (c.symm p.2)
        (e.symmL ℝ (c.symm p.2) v) (e.symmL ℝ (c.symm p.2) w) := by
    dsimp only [G]
    rw [inCoordinates_apply_eq₂
      (F₁ := V) (F₂ := V) (F₃ := ℝ)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun _ : M => ℝ) (hbase p.2 hp.2) (hbase p.2 hp.2) (by simp)]
    rw [← Trivialization.symmL_apply (R := ℝ) e (hbase p.2 hp.2) v,
      ← Trivialization.symmL_apply (R := ℝ) e (hbase p.2 hp.2) w]
    simp only [Trivial.fiberBundle_trivializationAt',
      Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq]
  have hpos (p : ℝ × V) (hp : p ∈ K ×ˢ Q) (v : V) (hv : v ≠ 0) :
      0 < G p v v := by
    rw [d7 p hp]
    apply (F.metric p.1).pos
    intro hzero
    have h := congrArg (e.continuousLinearMapAt ℝ (c.symm p.2)) hzero
    rw [Trivialization.continuousLinearMapAt_symmL e (hbase p.2 hp.2), map_zero] at h
    exact hv h
  obtain ⟨lambda, C, aaY, hC, hbound⟩ :=
    vOQ (hK.prod hQ) hGc hpos
  refine ⟨lambda, aaY, ?_⟩
  intro t ht z hz v
  let l : V →L[ℝ] ℝ := ∑ i : Fin n, v i • EuclideanSpace.proj i
  have hl : l = innerSL ℝ (WithLp.toLp 2 v) := by
    ext w
    simp only [l, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, EuclideanSpace.coe_proj, innerSL_apply_apply]
    change (∑ i, v i * w i) = inner ℝ (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)) w
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply, WithLp.ofLp_toLp]
  have hnorm : ‖l‖ ^ 2 = ∑ i, v i ^ 2 := by
    rw [hl, innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq]
  have heval : l ((G (t, z)).inverse l) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((G (t, z)).inverse (EuclideanSpace.proj j)) i * v i * v j := by
    have vOR (w : V) : l w = ∑ i, v i * (EuclideanSpace.proj i) w := by
      simp only [l, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul]
    rw [vOR]
    simp only [l, map_sum, map_smul, smul_eq_mul, Finset.mul_sum,
      EuclideanSpace.coe_proj]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h := ((hbound (t, z) ⟨ht, hz⟩).2.2 l).1
  rw [hnorm, heval] at h
  exact h
theorem vOB
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {J J' : Set ℝ} (F : bY n M J) (F' : bY n M J')
    {t : ℝ} (ht : t ∈ interior J) (ht' : t ∈ interior J') (x0 : M) :
    let V := EuclideanSpace ℝ (Fin n)
    let c := chartAt V x0
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame b
    let theta := e.localFrameCoeff (𝓡 n) b
    let N := fun {g : RiemannianMetric n M} (D : aO g)
        (P Q : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      D.connection Q y (P y)
    let R := fun {g : RiemannianMetric n M} (D : aO g)
        (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      D.abO A B C y
    let K := fun {g : RiemannianMetric n M} (D : aO g)
        (P A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      N D P (R D A B C) y - R D (N D P A) B C y -
        R D A (N D P B) C y - R D A B (N D P C) y
    let G := fun (g : RiemannianMetric n M) (z : V) =>
      ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
        (V →L[ℝ] ℝ) (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
        x0 (c.symm z) x0 (c.symm z) (g.inner (c.symm z))
    let a := fun (g : RiemannianMetric n M) (z : V) (i d : Fin n) =>
      ((G g z).inverse (EuclideanSpace.proj d)) i
    let Gamma := fun {g : RiemannianMetric n M} (D : aO g)
        (z : V) (i j l : Fin n) =>
      theta l (c.symm z) (N D (E i) (E j) (c.symm z))
    let rho := fun {g : RiemannianMetric n M} (D : aO g)
        (z : V) (l j k m : Fin n) =>
      theta l (c.symm z) (R D (E j) (E k) (E m) (c.symm z))
    let v := fun {g : RiemannianMetric n M} (D : aO g)
        (z : V) (i l j k m : Fin n) =>
      theta l (c.symm z) (∑ d, a g z i d •
        K D (E d) (E j) (E k) (E m) (c.symm z))
    let sigma := fun (s : ℝ) (z : V) (l j k m : Fin n) =>
      rho (F.connection s) z l j k m - rho (F'.connection s) z l j k m
    let P := fun (z : V) (i l j k m : Fin n) =>
      ∑ d, a (F.metric t) z i d * fderiv ℝ
        (fun y => sigma t y l j k m) z (EuclideanSpace.single d 1)
    let U := fun (z : V) (i l j k m : Fin n) =>
      v (F.connection t) z i l j k m - v (F'.connection t) z i l j k m - P z i l j k m
    let action := fun (B : Fin n → Fin n → Fin n → ℝ)
        (w : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) (l j k m : Fin n) =>
      ∑ i, ∑ p, (B i p i * w p l j k m + B i p l * w i p j k m -
        B i j p * w i l p k m - B i k p * w i l j p m - B i m p * w i l j k p)
    let Q := fun {g : RiemannianMetric n M} (D : aO g)
        (z : V) (l j k m : Fin n) =>
      let x := c.symm z
      let T := D.curvature x
      let u := E j x
      let v0 := E k x
      let w := E m x
      theta l x (∑ i : Fin n, ∑ d : Fin n, a g z i d •
        (T (T u v0 (E i x)) (E d x) w - (2 : ℝ) • T v0 (E i x) (T (E d x) u w) +
          (2 : ℝ) • T (E i x) u (T v0 (E d x) w) +
          D.e4 x (T u v0 w) (E i x) • E d x -
          D.e4 x u (E i x) • T (E d x) v0 w -
          D.e4 x v0 (E i x) • T u (E d x) w -
          D.e4 x w (E i x) • T u v0 (E d x)))
    let W := fun (z : V) (l j k m : Fin n) =>
      action (Gamma (F.connection t) z)
        (fun i l j k m => P z i l j k m + U z i l j k m) l j k m +
      action (fun i j l => Gamma (F.connection t) z i j l -
        Gamma (F'.connection t) z i j l) (v (F'.connection t) z) l j k m +
      Q (F.connection t) z l j k m - Q (F'.connection t) z l j k m
    ∀ z ∈ c.target, ∀ l j k m : Fin n,
      HasDerivAt (fun s => sigma s z l j k m)
        ((∑ i, fderiv ℝ (fun y => P y i l j k m) z (EuclideanSpace.single i 1)) +
          (∑ i, fderiv ℝ (fun y => U y i l j k m) z (EuclideanSpace.single i 1)) +
          W z l j k m) t := by
  classical
  dsimp only
  let V := EuclideanSpace ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame b
  let theta := e.localFrameCoeff (𝓡 n) b
  let N := fun {g : RiemannianMetric n M} (D : aO g)
      (P Q : (y : M) → TangentSpace (𝓡 n) y) (y : M) => D.connection Q y (P y)
  let R := fun {g : RiemannianMetric n M} (D : aO g)
      (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) => D.abO A B C y
  let K := fun {g : RiemannianMetric n M} (D : aO g)
      (P A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    N D P (R D A B C) y - R D (N D P A) B C y -
      R D A (N D P B) C y - R D A B (N D P C) y
  let G := fun (g : RiemannianMetric n M) (z : V) =>
    ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
      (V →L[ℝ] ℝ) (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
      x0 (c.symm z) x0 (c.symm z) (g.inner (c.symm z))
  let a := fun (g : RiemannianMetric n M) (z : V) (i d : Fin n) =>
    ((G g z).inverse (EuclideanSpace.proj d)) i
  let Gamma := fun {g : RiemannianMetric n M} (D : aO g)
      (z : V) (i j l : Fin n) => theta l (c.symm z) (N D (E i) (E j) (c.symm z))
  let rho := fun {g : RiemannianMetric n M} (D : aO g)
      (z : V) (l j k m : Fin n) => theta l (c.symm z) (R D (E j) (E k) (E m) (c.symm z))
  let v := fun {g : RiemannianMetric n M} (D : aO g)
      (z : V) (i l j k m : Fin n) => theta l (c.symm z)
        (∑ d, a g z i d • K D (E d) (E j) (E k) (E m) (c.symm z))
  let sigma := fun (s : ℝ) (z : V) (l j k m : Fin n) =>
    rho (F.connection s) z l j k m - rho (F'.connection s) z l j k m
  let P := fun (z : V) (i l j k m : Fin n) =>
    ∑ d, a (F.metric t) z i d * fderiv ℝ
      (fun y => sigma t y l j k m) z (EuclideanSpace.single d 1)
  let U := fun (z : V) (i l j k m : Fin n) =>
    v (F.connection t) z i l j k m - v (F'.connection t) z i l j k m - P z i l j k m
  let action := fun (B : Fin n → Fin n → Fin n → ℝ)
      (w : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) (l j k m : Fin n) =>
    ∑ i, ∑ p, (B i p i * w p l j k m + B i p l * w i p j k m -
      B i j p * w i l p k m - B i k p * w i l j p m - B i m p * w i l j k p)
  let Q := fun {g : RiemannianMetric n M} (D : aO g)
      (z : V) (l j k m : Fin n) =>
    let x := c.symm z
    let T := D.curvature x
    let u := E j x
    let v0 := E k x
    let w := E m x
    theta l x (∑ i : Fin n, ∑ d : Fin n, a g z i d •
      (T (T u v0 (E i x)) (E d x) w - (2 : ℝ) • T v0 (E i x) (T (E d x) u w) +
        (2 : ℝ) • T (E i x) u (T v0 (E d x) w) +
        D.e4 x (T u v0 w) (E i x) • E d x - D.e4 x u (E i x) • T (E d x) v0 w -
        D.e4 x v0 (E i x) • T u (E d x) w - D.e4 x w (E i x) • T u v0 (E d x)))
  have hbase (z : V) (hz : z ∈ c.target) : c.symm z ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
  let Smooth := fun Y : (y : M) → TangentSpace (𝓡 n) y =>
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% Y) e.baseSet
  have hE (i : Fin n) : Smooth (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b i
  have hN {g : RiemannianMetric n M} (D : aO g)
      (A B : (y : M) → TangentSpace (𝓡 n) y) (hA : Smooth A) (hB : Smooth B) :
      Smooth (N D A B) := D.baN e.open_baseSet A B hA hB
  letI : IsManifold (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  letI : IsManifold (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (2 : ℕ∞ω))))
  have hR {g : RiemannianMetric n M} (D : aO g)
      (A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hA : Smooth A) (hB : Smooth B) (hC : Smooth C) : Smooth (R D A B C) := by
    have hbr : Smooth (VectorField.mlieBracket (𝓡 n) A B) := by
      intro y hy
      exact ((hA.contMDiffAt (e.open_baseSet.mem_nhds hy)).mlieBracket_vectorField
        (hB.contMDiffAt (e.open_baseSet.mem_nhds hy)) (m := ⊤) (n := ⊤)
        (by simp)).contMDiffWithinAt
    exact ((hN D A _ hA (hN D B C hB hC)).sub_section
      (hN D B _ hB (hN D A C hA hC))).sub_section (hN D _ C hbr hC)
  have hK {g : RiemannianMetric n M} (D : aO g)
      (d j k m : Fin n) : Smooth (K D (E d) (E j) (E k) (E m)) :=
    (((hN D _ _ (hE d) (hR D _ _ _ (hE j) (hE k) (hE m))).sub_section
      (hR D _ _ _ (hN D _ _ (hE d) (hE j)) (hE k) (hE m))).sub_section
      (hR D _ _ _ (hE j) (hN D _ _ (hE d) (hE k)) (hE m))).sub_section
      (hR D _ _ _ (hE j) (hE k) (hN D _ _ (hE d) (hE m)))
  have hscalar (f : M → ℝ) (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f e.baseSet) :
      ContDiffOn ℝ ∞ (fun z => f (c.symm z)) c.target :=
    (hf.comp (contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0)) hbase).contDiffOn
  have hcoef (Y : (y : M) → TangentSpace (𝓡 n) y) (hY : Smooth Y) (l : Fin n) :
      ContDiffOn ℝ ∞ (fun z => theta l (c.symm z) (Y (c.symm z))) c.target :=
    hscalar _ (contMDiffOn_localFrameCoeff b e.open_baseSet subset_rfl hY l)
  have ha (g : RiemannianMetric n M) (i d : Fin n) :
      ContDiffOn ℝ ∞ (fun z => a g z i d) c.target := by
    have hf : RiemannianMetric.ahF (fun _ : ℝ => g) univ :=
      (g.contMDiff.comp contMDiff_snd).contMDiffOn
    have hi := (bI5 hf x0).2.2
    have hs := hi.comp
      (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M => ((0 : ℝ), y)) e.baseSet from
        contMDiffOn_const.prodMk contMDiffOn_id) (fun y hy => ⟨mem_univ (0 : ℝ), hy⟩)
    exact hscalar _ ((contMDiffOn_const (c := EuclideanSpace.proj i)).clm_apply
      (hs.clm_apply (contMDiffOn_const (c := EuclideanSpace.proj d))))
  have hv {g : RiemannianMetric n M} (D : aO g) (i l j k m : Fin n) :
      ContDiffOn ℝ ∞ (fun z => v D z i l j k m) c.target := by
    have hs := ContDiffOn.sum (s := Finset.univ) (fun d _ =>
      (ha g i d).mul (hcoef _ (hK D d j k m) l))
    simpa only [v, map_sum, map_smul, smul_eq_mul] using hs
  have hr {g : RiemannianMetric n M} (D : aO g) (l j k m : Fin n) :
      ContDiffOn ℝ ∞ (fun z => rho D z l j k m) c.target :=
    hcoef _ (hR D _ _ _ (hE j) (hE k) (hE m)) l
  have hP (i l j k m : Fin n) : ContDiffOn ℝ ∞ (fun z => P z i l j k m) c.target := by
    apply ContDiffOn.sum
    intro d _
    exact (ha _ i d).mul
      ((((hr (F.connection t) l j k m).sub (hr (F'.connection t) l j k m)).fderiv_of_isOpen
        c.open_target (by simp)).clm_apply contDiffOn_const)
  intro z hz l j k m
  have htime {I : Set ℝ} (FF : bY n M I) (htF : t ∈ interior I) :
      HasDerivAt (fun s => rho (FF.connection s) z l j k m)
        ((∑ i, fderiv ℝ (fun y => v (FF.connection t) y i l j k m) z
          (EuclideanSpace.single i 1)) +
          action (Gamma (FF.connection t) z) (v (FF.connection t) z) l j k m +
          Q (FF.connection t) z l j k m) t := by
    have hs := vOL FF htF x0 z hz l j k m
    have hf (s : ℝ) : rho (FF.connection s) z l j k m =
        theta l (c.symm z) ((FF.connection s).curvature (c.symm z)
          (E j (c.symm z)) (E k (c.symm z)) (E m (c.symm z))) := by
      exact congrArg (theta l (c.symm z))
        (bSd (FF.connection s) e.open_baseSet
          (E j) (E k) (E m) (hE j) (hE k) (hE m) (hbase z hz)).symm
    have hs' := hs.congr_of_eventuallyEq (Filter.Eventually.of_forall hf)
    simpa only [action, Finset.sum_add_distrib, Q, v, Gamma, a, G, K, N, R,
      theta, E, b, e, c, V] using hs'
  have hdiv (i : Fin n) :
      fderiv ℝ (fun y => v (F.connection t) y i l j k m) z (EuclideanSpace.single i 1) -
        fderiv ℝ (fun y => v (F'.connection t) y i l j k m) z (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y => P y i l j k m) z (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y => U y i l j k m) z (EuclideanSpace.single i 1) := by
    have hv0 := ((hv (F.connection t) i l j k m).contDiffAt
      (c.open_target.mem_nhds hz)).differentiableAt (by simp)
    have hv1 := ((hv (F'.connection t) i l j k m).contDiffAt
      (c.open_target.mem_nhds hz)).differentiableAt (by simp)
    have hp := ((hP i l j k m).contDiffAt
      (c.open_target.mem_nhds hz)).differentiableAt (by simp)
    dsimp only [U]
    have huv : fderiv ℝ
        (fun y => v (F.connection t) y i l j k m -
          v (F'.connection t) y i l j k m) z =
        fderiv ℝ (fun y => v (F.connection t) y i l j k m) z -
          fderiv ℝ (fun y => v (F'.connection t) y i l j k m) z :=
      fderiv_fun_sub hv0 hv1
    have hup : fderiv ℝ
        (fun y => (v (F.connection t) y i l j k m -
          v (F'.connection t) y i l j k m) - P y i l j k m) z =
        fderiv ℝ (fun y => v (F.connection t) y i l j k m -
          v (F'.connection t) y i l j k m) z -
          fderiv ℝ (fun y => P y i l j k m) z :=
      fderiv_fun_sub (hv0.sub hv1) hp
    rw [hup, huv]
    simp only [sub_apply]
    ring
  have afT :
      action (Gamma (F.connection t) z) (v (F.connection t) z) l j k m -
        action (Gamma (F'.connection t) z) (v (F'.connection t) z) l j k m =
      action (Gamma (F.connection t) z)
        (fun i l j k m => P z i l j k m + U z i l j k m) l j k m +
      action (fun i j l => Gamma (F.connection t) z i j l -
        Gamma (F'.connection t) z i j l) (v (F'.connection t) z) l j k m := by
    dsimp only [action]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [U]
    ring
  have hs := (htime F ht).sub (htime F' ht')
  have hds : (∑ i, fderiv ℝ (fun y => v (F.connection t) y i l j k m) z
          (EuclideanSpace.single i 1)) -
        (∑ i, fderiv ℝ (fun y => v (F'.connection t) y i l j k m) z
          (EuclideanSpace.single i 1)) =
        (∑ i, fderiv ℝ (fun y => P y i l j k m) z (EuclideanSpace.single i 1)) +
          (∑ i, fderiv ℝ (fun y => U y i l j k m) z (EuclideanSpace.single i 1)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hdiv i)
  change HasDerivAt (fun s => sigma s z l j k m)
    ((∑ i, fderiv ℝ (fun y => P y i l j k m) z (EuclideanSpace.single i 1)) +
      (∑ i, fderiv ℝ (fun y => U y i l j k m) z (EuclideanSpace.single i 1)) +
      (action (Gamma (F.connection t) z)
        (fun i l j k m => P z i l j k m + U z i l j k m) l j k m +
       action (fun i j l => Gamma (F.connection t) z i j l -
         Gamma (F'.connection t) z i j l) (v (F'.connection t) z) l j k m +
       Q (F.connection t) z l j k m - Q (F'.connection t) z l j k m)) t
  have heq :
      (∑ i, fderiv ℝ (fun y => P y i l j k m) z (EuclideanSpace.single i 1)) +
        (∑ i, fderiv ℝ (fun y => U y i l j k m) z (EuclideanSpace.single i 1)) +
        (action (Gamma (F.connection t) z)
          (fun i l j k m => P z i l j k m + U z i l j k m) l j k m +
         action (fun i j l => Gamma (F.connection t) z i j l -
           Gamma (F'.connection t) z i j l) (v (F'.connection t) z) l j k m +
         Q (F.connection t) z l j k m - Q (F'.connection t) z l j k m) =
      ((∑ i, fderiv ℝ (fun y => v (F.connection t) y i l j k m) z
          (EuclideanSpace.single i 1)) +
        action (Gamma (F.connection t) z) (v (F.connection t) z) l j k m +
        Q (F.connection t) z l j k m) -
      ((∑ i, fderiv ℝ (fun y => v (F'.connection t) y i l j k m) z
          (EuclideanSpace.single i 1)) +
        action (Gamma (F'.connection t) z) (v (F'.connection t) z) l j k m +
        Q (F'.connection t) z l j k m) := by linarith only [afT, hds]
  rw [heq]
  exact hs
section lyI
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 800000
private def ikk {n : ℕ}
    (theta : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (Fin n → Fin n → Fin n → Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun T := ∑ l, ∑ j, ∑ k, ∑ m, theta l j k m * T l j k m
  map_add' T U := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro m _
    ring
theorem vOE {n d : ℕ} :
    let V := EuclideanSpace ℝ (Fin n)
    letI : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
    letI : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
    letI : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := inferInstance
    letI : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
    let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
    ∀ (qS : FS ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (T : FS) (alpha : Fin d),
      let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
      let B := fun l j k m : Fin n => (EuclideanSpace.proj j).smulRight
        ((EuclideanSpace.proj k).smulRight ((EuclideanSpace.proj m).smulRight (e l)))
      (∑ l, ∑ j, ∑ k, ∑ m, qS (B l j k m) alpha * (T (e j) (e k) (e m)) l) = qS T alpha := by
  let V := EuclideanSpace ℝ (Fin n)
  let : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
  let : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
  classical
  dsimp only
  intro qS T alpha
  let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  let B : Fin n → Fin n → Fin n → Fin n → FS := fun l j k m =>
    (EuclideanSpace.proj j).smulRight
      ((EuclideanSpace.proj k).smulRight ((EuclideanSpace.proj m).smulRight (e l)))
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have g8Z (l j k m : Fin n) (u v w : V) :
      B l j k m u v w = u j • v k • w m • e l := rfl
  have bqm : T = ∑ l, ∑ j, ∑ k, ∑ m, (T (e j) (e k) (e m)) l • B l j k m := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro j0
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro k0
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro m0
    ext l0
    change (EuclideanSpace.proj l0) (T (b j0) (b k0) (b m0)) = (EuclideanSpace.proj l0)
      ((∑ l, ∑ j, ∑ k, ∑ m, (T (e j) (e k) (e m)) l • B l j k m)
        (b j0) (b k0) (b m0))
    simp only [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      sum_apply, smul_apply, map_sum, map_smul, g8Z, smul_eq_mul]
    simp [e, EuclideanSpace.coe_proj, EuclideanSpace.single, PiLp.single_apply,
      mul_ite, ite_mul]
  have hq := congrArg (fun U : FS => (EuclideanSpace.proj alpha) (qS U)) bqm
  simp only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.coe_proj] at hq
  simpa only [B, e, mul_comm] using hq.symm
theorem vOG {n d : ℕ}
    (theta : Fin n → Fin n → Fin n → Fin n → ℝ)
    (basis : Fin d → Fin n → Fin n → Fin n → Fin n → ℝ)
    (alpha : Fin d)
    (hbasis : ∀ beta, ikk theta (basis beta) =
      if beta = alpha then 1 else 0)
    (a : Fin n → ℝ) (df : Fin d → Fin n → ℝ) :
    (∑ l, ∑ j, ∑ k, ∑ m, theta l j k m *
      (∑ i, a i * ∑ beta, basis beta l j k m * df beta i)) =
      ∑ i, a i * df alpha i := by
  classical
  let L := ikk theta
  have hsum :
      (fun l j k m => ∑ i, a i * ∑ beta, basis beta l j k m * df beta i) =
      ∑ i, a i • ∑ beta, df beta i • basis beta := by
    funext l j k m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [mul_comm]
  change L (fun l j k m => ∑ i, a i * ∑ beta, basis beta l j k m * df beta i) = _
  rw [hsum, map_sum]
  simp only [map_smul, map_sum, smul_eq_mul]
  change (∑ i, a i * ∑ beta, df beta i * ikk theta (basis beta)) = _
  simp only [hbasis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem vOS {n : ℕ}
    (theta : Fin n → Fin n → Fin n → Fin n → ℝ)
    (f : Fin n → Fin n → Fin n → Fin n → Qa ℝ (Fin n) → ℝ)
    (x v : Qa ℝ (Fin n))
    (hf : ∀ l j k m, Qi ℝ (f l j k m) x) :
    fderiv ℝ (fun y => ∑ l, ∑ j, ∑ k, ∑ m, theta l j k m * f l j k m y) x v =
      ∑ l, ∑ j, ∑ k, ∑ m, theta l j k m * fderiv ℝ (f l j k m) x v := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
        HasFDerivAt.fun_sum (u := Finset.univ) (fun m _ =>
          (hf l j k m).hasFDerivAt.const_mul (theta l j k m)))))
  have heq := congrArg (fun L => L v) h.fderiv
  simpa only [sum_apply, smul_apply, smul_eq_mul] using heq
theorem o3E {n : ℕ}
    (theta : Fin n → Fin n → Fin n → Fin n → ℝ)
    (f : Fin n → Fin n → Fin n → Fin n → Fin n → Qa ℝ (Fin n) → ℝ)
    (x : Qa ℝ (Fin n))
    (hf : ∀ i l j k m, Qi ℝ (f i l j k m) x) :
    (∑ l, ∑ j, ∑ k, ∑ m, theta l j k m *
      ∑ i, fderiv ℝ (f i l j k m) x (EuclideanSpace.single i 1)) =
    ∑ i, fderiv ℝ (fun y => ∑ l, ∑ j, ∑ k, ∑ m, theta l j k m * f i l j k m y)
      x (EuclideanSpace.single i 1) := by
  classical
  let L := ikk theta
  let T := fun i l j k m => fderiv ℝ (f i l j k m) x (EuclideanSpace.single i 1)
  calc
    _ = L (∑ i, T i) := by
      simp only [L, ikk, LinearMap.coe_mk, AddHom.coe_mk,
        Finset.sum_apply, T]
    _ = ∑ i, L (T i) := map_sum L _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact (vOS theta (f i) x
        (EuclideanSpace.single i 1) (hf i)).symm
end lyI
end PoincareMT.bY.Local
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.ip1
alias yVp := PoincareMT.lhg
end PoincareMT.ip1
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
set_option maxHeartbeats 1000000 in
theorem yYn [ConnectedSpace M] [T3Space M]
    {J : Set ℝ} {F : bY n M J} {T iE τ₁ τ₂ : ℝ}
    (jo : kD.{u}) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (hτ₁ : 0 < τ₁) (aj4 : τ₁ < τ₂) (hmax : τ₂ ≤ iE)
    (q q' : adA F T 0 τ₂)
    (hq : ccp F T 0 τ₂ q)
    (hq' : ccp F T 0 τ₂ q')
    (htail : EqOn q.curve q'.curve (Icc τ₁ τ₂)) :
    EqOn q.curve q'.curve (Icc 0 τ₂) := by
  obtain ⟨R⟩ := gL5 jo ko acn hmax q hq
  obtain ⟨R'⟩ := gL5 jo ko acn hmax q' hq'
  let α := aB2 q.curve
  let β := aB2 q'.curve
  have hα : bf7 F T α (Ioo 0 (Real.sqrt τ₂)) := by
    simpa only [Real.sqrt_zero] using qco jo ko hmax q R
  have hβ : bf7 F T β (Ioo 0 (Real.sqrt τ₂)) := by
    simpa only [Real.sqrt_zero] using qco jo ko hmax q' R'
  obtain ⟨s, hleft, hright⟩ := exists_between (Real.sqrt_lt_sqrt hτ₁.le aj4)
  have hs : s ∈ Ioo 0 (Real.sqrt τ₂) :=
    ⟨(Real.sqrt_nonneg τ₁).trans_lt hleft, hright⟩
  have aqD : α =ᶠ[𝓝 s] β := by
    filter_upwards [Ioo_mem_nhds hleft hright] with r hr
    exact htail (Ioo_subset_Icc_self (b2E hτ₁.le hr).2)
  have htime (r : ℝ) (hr : r ∈ Ioo 0 (Real.sqrt τ₂)) : T - r ^ 2 ∈ J := by
    apply interior_subset
    exact eyZ ko q.nonnegative q.ordered hmax
      (by simpa only [Real.sqrt_zero] using hr)
  have hopen : EqOn α β (Ioo 0 (Real.sqrt τ₂)) :=
    qcv F jo T isOpen_Ioo isPreconnected_Ioo htime hα hβ hs aqD
  have hαc : Qu α (Icc 0 (Real.sqrt τ₂)) := by
    simpa only [abF, Real.sqrt_zero] using cug q
  have hβc : Qu β (Icc 0 (Real.sqrt τ₂)) := by
    simpa only [abF, Real.sqrt_zero] using cug q'
  have hclosure : Icc 0 (Real.sqrt τ₂) ⊆ closure (Ioo 0 (Real.sqrt τ₂)) := by
    rw [closure_Ioo (Real.sqrt_pos.mpr q.ordered).ne]
  have hclosed := hopen.of_subset_closure hαc hβc Ioo_subset_Icc_self hclosure
  intro τ hτ
  have h := hclosed ⟨Real.sqrt_nonneg τ, Real.sqrt_le_sqrt hτ.2⟩
  simpa only [α, β, aB2, Real.sq_sqrt hτ.1] using h
end PoincareMT.acL
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
local instance afp1 : Qg (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afp2 : Qn ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afp3 :
    Qg (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afp4 :
    Qn ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afp5 :
    Qg (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance afp6 :
    Qn ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
theorem gAg {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (x : M) (hC : Qy ℝ C)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) {s : ℝ} (hs : s ∈ C)
    {q : Qa ℝ (Fin n)} (hq : q ∈ (extChartAt (𝓡 n) x).target) :
    aYK C (extChartAt (𝓡 n) x).target (ac9 F T x) (s, q) =
      (4 * s) • cvG jo (F.connection (T - s ^ 2)) x q := by
  let e := extChartAt (𝓡 n) x
  have hy : e.symm q ∈ (chartAt (Qa ℝ (Fin n)) x).source := by
    simpa only [e, extChartAt_source] using e.map_target hq
  ext v w
  have hG := dzp (ac9 F T x)
    (btE F T x htime) hs hq
  have hpair := (hG.clm_apply (hasDerivWithinAt_const s C v)).clm_apply
    (hasDerivWithinAt_const s C w)
  have aoC := qbt F T htime hy hs v w
  have heq : extChartAt (𝓡 n) x (e.symm q) = q := e.right_inv hq
  rw [heq] at aoC
  have h := (hpair.derivWithin (hC s hs)).symm.trans (aoC.derivWithin (hC s hs))
  simpa only [map_zero, add_zero, smul_apply, smul_eq_mul, miC] using h
theorem yXk {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (x : M) (hC : Qy ℝ C)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) {s : ℝ} (hs : s ∈ C)
    {q : Qa ℝ (Fin n)} (hq : q ∈ (extChartAt (𝓡 n) x).target)
    (hcl : (s, q) ∈ closure (interior (C ×ˢ (extChartAt (𝓡 n) x).target)))
    (v : Qa ℝ (Fin n)) :
    aYK C (extChartAt (𝓡 n) x).target
        (auF C (extChartAt (𝓡 n) x).target (ac9 F T x)) (s, q) v =
      (4 * s) • fderiv ℝ (cvG jo (F.connection (T - s ^ 2)) x) q v := by
  let U := (extChartAt (𝓡 n) x).target
  let G := ac9 F T x
  let H := aYK C U G
  have hU : IsOpen U := isOpen_extChartAt_target (I := 𝓡 n) x
  have hG := btE F T x htime
  have hH := dOY hC hU G hG
  rw [jFT hC hU G hG ⟨hs, hq⟩ hcl v]
  have hd := bdT hU H hH hs hq
  have hR := (((miD jo (F.connection (T - s ^ 2)) x) q hq).contDiffAt
    (hU.mem_nhds hq)).differentiableAt (by simp)
  have abK := hR.hasFDerivAt.const_smul (4 * s)
  have ibZ : HasFDerivAt (fun r ↦ H (s, r))
      ((4 * s) • fderiv ℝ (cvG jo (F.connection (T - s ^ 2)) x) q) q := by
    apply abK.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hq] with r hr
    exact gAg F jo T x hC htime hs hr
  have heq := hd.unique ibZ
  exact congrArg (fun A : Qa ℝ (Fin n) →L[ℝ]
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ ↦ A v) heq
set_option maxHeartbeats 4000000 in
theorem yXl {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (x : M) (hC : Qy ℝ C)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) {s : ℝ} (hs : s ∈ C)
    {q : Qa ℝ (Fin n)} (hq : q ∈ (extChartAt (𝓡 n) x).target)
    (hcl : (s, q) ∈ closure (interior (C ×ˢ (extChartAt (𝓡 n) x).target)))
    (v w z : Qa ℝ (Fin n)) :
    ac9 F T x (s, q)
        (aYK C (extChartAt (𝓡 n) x).target
          (fun r ↦ aVN F T x C r v w) (s, q)) z =
      2 * s * (fderiv ℝ (cvG jo (F.connection (T - s ^ 2)) x) q v w z +
        fderiv ℝ (cvG jo (F.connection (T - s ^ 2)) x) q w v z -
        fderiv ℝ (cvG jo (F.connection (T - s ^ 2)) x) q z v w -
        2 * cvG jo (F.connection (T - s ^ 2)) x q
          (aVN F T x C (s, q) v w) z) := by
  let U := (extChartAt (𝓡 n) x).target
  let G := ac9 F T x
  let DG := auF C U G
  let Γ := fun r ↦ aVN F T x C r v w
  let B := cvG jo (F.connection (T - s ^ 2)) x
  have hU : IsOpen U := isOpen_extChartAt_target (I := 𝓡 n) x
  have hG := btE F T x htime
  have hDG := btF hC hU G hG
  have hΓ : Qd ℝ ∞ Γ (C ×ˢ U) := by
    let k : ℝ × Qa ℝ (Fin n) →
        (ℝ × Qa ℝ (Fin n)) ×
          (Qa ℝ (Fin n) × Qa ℝ (Fin n)) := fun r ↦ (r, (v, w))
    have hk : Qm ℝ ∞ k := contDiff_id.prodMk contDiff_const
    have hm : MapsTo k (C ×ˢ U) ((C ×ˢ U) ×ˢ univ) :=
      fun r hr ↦ ⟨hr, mem_univ (v, w)⟩
    have h := ContDiffOn.comp (gMh F T x hC htime)
      hk.contDiffOn hm
    change ContDiffOn ℝ ∞ Γ (C ×ˢ U) at h
    exact h
  have hdG := dzp G hG hs hq
  have hdΓ := dzp Γ hΓ hs hq
  have hp := (hdG.clm_apply hdΓ).clm_apply (hasDerivWithinAt_const s C z)
  have miE (a b c : Qa ℝ (Fin n)) :
      HasDerivWithinAt (fun r ↦ DG (r, q) a b c)
        (4 * s * fderiv ℝ B q a b c) C s := by
    have h := (((dzp DG hDG hs hq).clm_apply
      (hasDerivWithinAt_const s C a)).clm_apply
        (hasDerivWithinAt_const s C b)).clm_apply (hasDerivWithinAt_const s C c)
    have heq := congrArg (fun A : Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ ↦ A b c)
      (yXk F jo T x hC htime hs hq hcl a)
    simp only [smul_apply, smul_eq_mul] at heq
    have h' : HasDerivWithinAt (fun r ↦ DG (r, q) a b c)
        (aYK C U DG (s, q) a b c) C s := by
      simpa only [map_zero, add_zero] using h
    rwa [heq] at h'
  have aUT := ((miE v w z).add (miE w v z) |>.sub (miE z v w)).div_const 2
  have hp' : HasDerivWithinAt
      (fun r ↦ (DG (r, q) v w z + DG (r, q) w v z - DG (r, q) z v w) / 2)
      (G (s, q) (aYK C U Γ (s, q)) z +
        aYK C U G (s, q) (Γ (s, q)) z) C s := by
    have hp₀ : HasDerivWithinAt (fun r ↦ G (r, q) (Γ (r, q)) z)
        (G (s, q) (aYK C U Γ (s, q)) z +
          aYK C U G (s, q) (Γ (s, q)) z) C s := by
      simpa only [map_zero, add_zero, zero_add, add_apply, add_comm] using hp
    apply hp₀.congr_of_mem _ hs
    intro r hr
    exact (jFt F T x C hq v w z).trans
      (jFu _ v w z) |>.symm
  have heq := (hp'.derivWithin (hC s hs)).symm.trans (aUT.derivWithin (hC s hs))
  have htG := gAg F jo T x hC htime hs hq
  change aYK C U G (s, q) = (4 * s) • B q at htG
  rw [htG] at heq
  simp only [smul_apply, smul_eq_mul] at heq
  change G (s, q) (aYK C U Γ (s, q)) z = _
  dsimp only [B, Γ, G] at heq ⊢
  linarith
theorem j12 (jo : kD.{u})
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    (q v w : Qa ℝ (Fin n)) :
    cvG jo D x q v w = cvG jo D x q w v :=
  ((jo.acO n M g D).2.2.2.1 _ _ _ 0 0).2.2.2
theorem yXm (jo : kD.{u})
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    {q : Qa ℝ (Fin n)} (hq : q ∈ (extChartAt (𝓡 n) x).target)
    (v w z : Qa ℝ (Fin n)) :
    fderiv ℝ (cvG jo D x) q v w z =
      fderiv ℝ (cvG jo D x) q v z w := by
  let B := cvG jo D x
  have hB : Qi ℝ B q :=
    (((miD jo D x) q hq).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds hq)).differentiableAt (by simp)
  have hwz := (hB.hasFDerivAt.clm_apply (hasFDerivAt_const w q)).clm_apply
    (hasFDerivAt_const z q)
  have hzw := (hB.hasFDerivAt.clm_apply (hasFDerivAt_const z q)).clm_apply
    (hasFDerivAt_const w q)
  have hsym : (fun r ↦ B r w z) = fun r ↦ B r z w :=
    funext (fun r ↦ j12 jo D x r w z)
  rw [hsym] at hwz
  have h := congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] ℝ ↦ A v) (hwz.unique hzw)
  simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.zero_apply, map_zero, zero_add, add_zero] using h
theorem j1R {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (v w z : Qa ℝ (Fin n)) :
    aOD (F.connection (T - s ^ 2)) y
        (oX x v y) (oX x w y) (oX x z y) =
      aOD (F.connection (T - s ^ 2)) y
        (oX x v y) (oX x z y) (oX x w y) := by
  have hq : extChartAt (𝓡 n) x y ∈ (extChartAt (𝓡 n) x).target :=
    (extChartAt (𝓡 n) x).map_source (by simpa only [extChartAt_source] using hy)
  rw [iEw F jo T htime hy hs,
    iEw F jo T htime hy hs,
    yXm jo _ _ hq v w z,
    j12 jo _ _ _ _ z,
    j12 jo _ _ _ w _]
  ring
set_option maxHeartbeats 1000000 in
theorem qbV {J C : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T : ℝ) (hC : Qy ℝ C) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C)
    (hcl : (s, extChartAt (𝓡 n) x y) ∈
      closure (interior (C ×ˢ (extChartAt (𝓡 n) x).target)))
    (v w z : Qa ℝ (Fin n)) :
    ac9 F T x (s, extChartAt (𝓡 n) x y)
        (aYK C (extChartAt (𝓡 n) x).target
          (fun r ↦ aVN F T x C r v w) (s, extChartAt (𝓡 n) x y)) z =
      2 * s * cuc (F.connection (T - s ^ 2)) y
        (oX x v y) (oX x w y) (oX x z y) := by
  have hq : extChartAt (𝓡 n) x y ∈ (extChartAt (𝓡 n) x).target :=
    (extChartAt (𝓡 n) x).map_source (by simpa only [extChartAt_source] using hy)
  rw [yXl F jo T x hC htime hs hq hcl,
    cuc,
    iEw F jo T htime hy hs,
    iEw F jo T htime hy hs,
    iEw F jo T htime hy hs]
  rw [fQq F T htime hy hs w v,
    fQq F T htime hy hs z v,
    fQq F T htime hy hs z w,
    j12 jo _ _ _
      (aVN F T x C (s, extChartAt (𝓡 n) x y) v z) w]
  ring
end PoincareMT.acL
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
def qbJ {C : Set ℝ} {α : ℝ → M}
    {Y Z : ∀ s, Qb (𝓡 n) (α s)}
    (EY : agB C α Y)
    (EZ : agB C α Z) (c : ℝ) :
    agB C α (fun s ↦ Y s + c • Z s) where
  extension r x := EY.extension r x + c • EZ.extension r x
  domain := EY.domain ∩ EZ.domain
  acq := EY.acq.inter EZ.acq
  arY s hs := ⟨EY.arY s hs, EZ.arY s hs⟩
  smooth z hz := by
    let A : Fin 2 → ℝ → (x : M) → Qb (𝓡 n) x :=
      ![EY.extension, fun r x ↦ c • EZ.extension r x]
    have hY := (EY.smooth z hz.1).contMDiffAt (EY.acq.mem_nhds hz.1)
    have hZ := fpS EZ (f := id) hz.2
      contDiffAt_id (contDiffAt_const (c := c))
    have hA : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        Ql ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
          (fun w : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
            w.2 (A i w.1 w.2)) z := by
      intro i hi
      fin_cases i
      · exact hY
      · exact hZ
    have h := iEs (Finset.univ : Finset (Fin 2)) A hA
    simpa only [A, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      h.contMDiffWithinAt
  agrees s hs := by rw [EY.agrees s hs, EZ.agrees s hs]
theorem yWR {J C : Set ℝ} (F : bY n M J)
    (time : ℝ → ℝ) {α : ℝ → M} {Y Z : ∀ r, Qb (𝓡 n) (α r)}
    (EY : agB C α Y)
    (EZ : agB C α Z) (c : ℝ)
    {s : ℝ} (hs : s ∈ C) :
    ajM F time α (fun r ↦ Y r + c • Z r) C
        (qbJ EY EZ c) s =
      ajM F time α Y C EY s +
        c • ajM F time α Z C EZ s := by
  let : Qg (Qb (𝓡 n) (α s)) :=
    inferInstanceAs (Qg (Qa ℝ (Fin n)))
  let : Qn ℝ (Qb (𝓡 n) (α s)) :=
    inferInstanceAs (Qn ℝ (Qa ℝ (Fin n)))
  have hdy := (dVR EY (EY.arY s hs)).hasDerivAt
  have hdz := (dVR EZ (EZ.arY s hs)).hasDerivAt
  have hd := (hdy.add (hdz.const_smul c)).deriv
  have hY := (deA EY (EY.arY s hs)).mdifferentiableAt
    (by simp)
  have hZ := (deA EZ (EZ.arY s hs)).mdifferentiableAt
    (by simp)
  have hadd := (F.connection (time s)).connection.isCovariantDerivativeOn.add hY
    ((mdifferentiableAt_const (c := c)).smul_section hZ)
  have hsmul := (F.connection (time s)).connection.isCovariantDerivativeOn.smul_const c hZ
  change (F.connection (time s)).connection (EY.extension s + c • EZ.extension s) (α s) =
    (F.connection (time s)).connection (EY.extension s) (α s) +
      (F.connection (time s)).connection (c • EZ.extension s) (α s) at hadd
  change deriv (fun r ↦ EY.extension r (α s) + c • EZ.extension r (α s)) s =
    deriv (fun r ↦ EY.extension r (α s)) s + c • deriv (fun r ↦ EZ.extension r (α s)) s at hd
  rw [hsmul] at hadd
  change deriv (fun r ↦ EY.extension r (α s) + c • EZ.extension r (α s)) s +
    (F.connection (time s)).connection (EY.extension s + c • EZ.extension s) (α s)
      (acy (n := n) α C s) = _
  rw [hd, hadd]
  simp only [ajM, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_add]
  abel
end PoincareMT.acL
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
def dVT {C : Set ℝ} {α : ℝ → M}
    {Y : ∀ s, Qb (𝓡 n) (α s)}
    (E : agB C α Y) (x : M) (r : ℝ) :
    Qa ℝ (Fin n) :=
  (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x).continuousLinearMapAt
    ℝ (α r) (E.extension r (α r))
theorem miK {C U : Set ℝ}
    (hU : IsOpen U) (hCU : C ⊆ U)
    (α : ℝ → M) (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (Y : ∀ s, Qb (𝓡 n) (α s))
    (E : agB C α Y) {s : ℝ} (hs : s ∈ C)
    {x : M} (hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    ∃ N : Set ℝ, IsOpen N ∧ s ∈ N ∧ N ⊆ U ∧
      MapsTo α N (chartAt (Qa ℝ (Fin n)) x).source ∧
      Qd ℝ ∞ (dVT E x) N ∧
      ∀ r ∈ C ∩ N, oX x (dVT E x r) (α r) = Y r := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  let U₁ := U ∩ (fun r : ℝ ↦ (r, α r)) ⁻¹' E.domain
  let N := U₁ ∩ α ⁻¹' (chartAt (Qa ℝ (Fin n)) x).source
  have hU₁ : IsOpen U₁ := (continuousOn_id.prodMk hα.continuousOn).isOpen_inter_preimage
    hU E.acq
  have hN : IsOpen N := (hα.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    hU₁ (chartAt (Qa ℝ (Fin n)) x).open_source
  refine ⟨N, hN, ⟨⟨hCU hs, E.arY s hs⟩, hx⟩,
    inter_subset_left.trans inter_subset_left, fun _ hr ↦ hr.2, ?_, ?_⟩
  · intro r hr
    have jU := (iD5 E hr.2 hr.1.2).comp r
      (contMDiffAt_id.prodMk ((hα r hr.1.1).contMDiffAt (hU.mem_nhds hr.1.1)))
    exact jU.contDiffAt.contDiffWithinAt
  · intro r hr
    exact (e.symmL_continuousLinearMapAt hr.2.2 _).trans (E.agrees r hr.1)
theorem miL {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {a b : ℝ} (hab : a < b)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    {N : Set ℝ} (hN : IsOpen N) (x : M)
    (α : ℝ → M) (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α N)
    (Y : ∀ s, Qb (𝓡 n) (α s))
    (E : agB (Icc a b) α Y)
    (hsrc : MapsTo α N (chartAt (Qa ℝ (Fin n)) x).source)
    (hc : Qd ℝ ∞ (dVT E x) N)
    (hrep : ∀ r ∈ Icc a b ∩ N,
      oX x (dVT E x r) (α r) = Y r)
    {s : ℝ} (hs : s ∈ Icc a b ∩ N) :
    ajM F (fun r ↦ T - r ^ 2) α Y (Icc a b) E s =
      oX x (deriv (dVT E x) s +
        aVN F T x (Icc a b) (s, extChartAt (𝓡 n) x (α s))
          (deriv ((extChartAt (𝓡 n) x) ∘ α) s)
          (dVT E x s)) (α s) := by
  have hαs := ((hα s hs.2).contMDiffAt (hN.mem_nhds hs.2)).mdifferentiableAt (by simp)
  rw [eXf F (fun t ↦ T - t ^ 2)
    hN x α (dVT E x) hc (fun t ht ↦ hsrc ht.2)
    Y hrep E hs.1 hs.2 (uniqueDiffOn_Icc hab s hs.1) hαs,
    doz F T htime (hsrc hs.2) hs.1]
  exact ((trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x).symmL
    ℝ (α s)).map_add _ _ |>.symm
set_option maxHeartbeats 1200000 in
theorem yXr {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {a b : ℝ} (hab : a < b)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    {N : Set ℝ} (hN : IsOpen N) (x : M)
    (α : ℝ → M) (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α N)
    (Y : ∀ s, Qb (𝓡 n) (α s))
    (E : agB (Icc a b) α Y)
    (hsrc : MapsTo α N (chartAt (Qa ℝ (Fin n)) x).source)
    (hc : Qd ℝ ∞ (dVT E x) N)
    (hrep : ∀ r ∈ Icc a b ∩ N,
      oX x (dVT E x r) (α r) = Y r) :
    Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s)
        (ajM F (fun r ↦ T - r ^ 2) α Y (Icc a b) E s))
      (Icc a b ∩ N) := by
  let C := Icc a b
  have hC : Qy ℝ C := uniqueDiffOn_Icc hab
  let c := dVT E x
  let q := (extChartAt (𝓡 n) x) ∘ α
  let v := deriv q
  let d := fun r : ℝ ↦ deriv c r + aVN F T x C
    (r, extChartAt (𝓡 n) x (α r)) (v r) (c r)
  have hq : Qd ℝ ∞ q N := dGe x α hα hsrc
  have hv : ContDiffOn ℝ ∞ v N := hq.deriv_of_isOpen hN (by simp)
  have hdc : ContDiffOn ℝ ∞ (deriv c) N := hc.deriv_of_isOpen hN (by simp)
  have hpoint : Qd ℝ ∞ (fun r : ℝ ↦
      ((r, extChartAt (𝓡 n) x (α r)), (v r, c r))) (C ∩ N) :=
    (contDiffOn_id.prodMk (hq.mono inter_subset_right)).prodMk
      ((hv.mono inter_subset_right).prodMk (hc.mono inter_subset_right))
  have hmap : MapsTo (fun r : ℝ ↦
      ((r, extChartAt (𝓡 n) x (α r)), (v r, c r))) (C ∩ N)
      ((C ×ˢ (extChartAt (𝓡 n) x).target) ×ˢ univ) := by
    intro r hr
    refine ⟨⟨hr.1, ?_⟩, mem_univ _⟩
    exact (extChartAt (𝓡 n) x).map_source
      (by simpa only [extChartAt_source] using hsrc hr.2)
  have hΓ : Qd ℝ ∞ (fun r : ℝ ↦ aVN F T x C
      (r, extChartAt (𝓡 n) x (α r)) (v r) (c r)) (C ∩ N) :=
    (gMh F T x hC htime).comp
      (f := fun r : ℝ ↦ ((r, extChartAt (𝓡 n) x (α r)), (v r, c r))) hpoint hmap
  have hd : Qd ℝ ∞ d (C ∩ N) := (hdc.mono inter_subset_right).add hΓ
  have hαN : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α (C ∩ N) :=
    hα.mono inter_subset_right
  have aaL : Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun r ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α r)
        (oX x (d r) (α r))) (C ∩ N) :=
    iEp x α d hαN hd (fun r hr ↦ hsrc hr.2)
  apply aaL.congr
  intro r hr
  apply congrArg (fun w : Qb (𝓡 n) (α r) ↦
    Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α r) w)
  exact miL F T hab htime hN x α hα Y E
    hsrc hc hrep hr
theorem j15 {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {a b : ℝ} (hab : a < b)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    {U : Set ℝ} (hU : IsOpen U) (hCU : Icc a b ⊆ U)
    (α : ℝ → M) (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (Y : ∀ s, Qb (𝓡 n) (α s))
    (E : agB (Icc a b) α Y) :
    Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s)
        (ajM F (fun r ↦ T - r ^ 2) α Y (Icc a b) E s))
      (Icc a b) := by
  intro s hs
  let x := α s
  obtain ⟨N, hN, hsN, hNU, hsrc, hc, hrep⟩ :=
    miK hU hCU α hα Y E hs
      (show α s ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source from mem_chart_source _ _)
  have adD := yXr F T hab htime hN x α
    (hα.mono hNU) Y E hsrc hc hrep
  exact (contMDiffWithinAt_inter (hN.mem_nhds hsN)).mp (adD s ⟨hs, hsN⟩)
theorem qb4 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) {s : ℝ} (hs : s ∈ abF τ₁ τ₂) :
    atq V s = aTj V (s ^ 2) := by
  have iJ : V.wJ s =ᶠ[𝓝 (0 : ℝ)] V.family (s ^ 2) :=
    Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩)
      (fun v hv ↦ V.azL s hs v hv)
  simp only [atq, aTj, f1y, jV,
    iJ.mfderiv_eq]
  rfl
def gMm {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V) :
    bJJ (ed4 V) (aTj V) := by
  let R := ed4 V
  let DY := ajM F (fun r ↦ T - r ^ 2) V.ac1
    (atq V) (abF τ₁ τ₂) D.aD9
  have hDY := j15 F T
    (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
    (fun s hs ↦ p.agF (s ^ 2) (deC p hs))
    R.acq R.adn R.curve R.smooth (atq V) D.aD9
  let E := Classical.choice (iEj
    (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
    R.acq R.adn R.curve R.smooth DY hDY)
  refine {
    field := atq V
    agrees := ?_
    extension := D.aD9
    bCX := E }
  intro s hs
  rw [f1y]
  exact qb4 V hs
def qb5 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V)
    (R : bGh p) : bGh p where
  path := ed4 V
  aNZ := D.aNZ
  equation s hs W := qbM V D R hs W
end PoincareMT.acL
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T τ₁ τ₂ : ℝ}
  {p : adA F T τ₁ τ₂}
def drC (V : aqx F T τ₁ τ₂ p) (x : M)
    (η : ℝ → Qa ℝ (Fin n)) (c : ℝ) (z : ℝ × ℝ) :
    Qa ℝ (Fin n) :=
  aDu V x z + (z.2 * c) • η z.1
def iEi (V : aqx F T τ₁ τ₂ p) (x : M)
    (η : ℝ → Qa ℝ (Fin n)) (c : ℝ) : Set (ℝ × ℝ) :=
  (bUq V x ∩ drC V x η c ⁻¹' (extChartAt (𝓡 n) x).target) ∪
    (V.awH ∩ Prod.fst ⁻¹' (tsupport η)ᶜ)
def dVS (V : aqx F T τ₁ τ₂ p) (x : M)
    (η : ℝ → Qa ℝ (Fin n)) (c : ℝ) (z : ℝ × ℝ) : M := by
  classical
  exact if z.1 ∈ tsupport η then
    (extChartAt (𝓡 n) x).symm (drC V x η c z)
  else V.wJ z.1 z.2
theorem j1V (V : aqx F T τ₁ τ₂ p) (x : M)
    (η : ℝ → Qa ℝ (Fin n)) (hη : Qm ℝ ∞ η) (c : ℝ) :
    Qd ℝ ∞ (drC V x η c) (bUq V x) :=
  (cCX V x).add
    (((contDiff_snd.mul contDiff_const).smul (hη.comp contDiff_fst)).contDiffOn)
theorem yWL (V : aqx F T τ₁ τ₂ p) (x : M)
    (η : ℝ → Qa ℝ (Fin n)) (hη : Qm ℝ ∞ η) (c : ℝ) :
    IsOpen (iEi V x η c) :=
  ((j1V V x η hη c).continuousOn.isOpen_inter_preimage
    (cn5 V x) (isOpen_extChartAt_target (I := 𝓡 n) x)).union
    (V.aKW.inter ((isClosed_tsupport η).isOpen_compl.preimage continuous_fst))
theorem iEh (V : aqx F T τ₁ τ₂ p) (x : M)
    (η : ℝ → Qa ℝ (Fin n)) (c : ℝ) {z : ℝ × ℝ}
    (hz : z.1 ∉ tsupport η) :
    dVS V x η c z = V.wJ z.1 z.2 := by
  simp only [dVS, if_neg hz]
theorem j1W (V : aqx F T τ₁ τ₂ p) (x : M)
    (η : ℝ → Qa ℝ (Fin n)) (c : ℝ) {z : ℝ × ℝ}
    (hz : V.wJ z.1 z.2 ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    dVS V x η c z =
      (extChartAt (𝓡 n) x).symm (drC V x η c z) := by
  classical
  by_cases hs : z.1 ∈ tsupport η
  · simp only [dVS, if_pos hs]
  · rw [iEh V x η c hs]
    have cGc : η z.1 = 0 := image_eq_zero_of_notMem_tsupport hs
    simp only [drC, cGc, smul_zero, add_zero, aDu]
    exact ((extChartAt (𝓡 n) x).left_inv
      (by simpa only [extChartAt_source] using hz)).symm
theorem yWM (V : aqx F T τ₁ τ₂ p) (x : M)
    (η : ℝ → Qa ℝ (Fin n)) (hη : Qm ℝ ∞ η) (c : ℝ) :
    Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞
      (dVS V x η c) (iEi V x η c) := by
  let U := bUq V x ∩
    drC V x η c ⁻¹' (extChartAt (𝓡 n) x).target
  let W := V.awH ∩ Prod.fst ⁻¹' (tsupport η)ᶜ
  have hU : IsOpen U := (j1V V x η hη c).continuousOn.isOpen_inter_preimage
    (cn5 V x) (isOpen_extChartAt_target (I := 𝓡 n) x)
  have hW : IsOpen W := V.aKW.inter
    ((isClosed_tsupport η).isOpen_compl.preimage continuous_fst)
  have hshift : Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞
      (drC V x η c) U := by
    have h := ((j1V V x η hη c).mono
      (show U ⊆ bUq V x from inter_subset_left)).contMDiffOn
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  have lC := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) x).comp
    hshift (fun z hz ↦ hz.2)
  have hleft : Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞
      (dVS V x η c) U := by
    apply lC.congr
    intro z hz
    exact j1W V x η c hz.1.2
  have hright : Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞
      (dVS V x η c) W := by
    apply (V.azM.mono inter_subset_left).congr
    intro z hz
    exact iEh V x η c hz.2
  exact hleft.union_of_isOpen hright hU hW
theorem yWN (V : aqx F T τ₁ τ₂ p) (x : M)
    (η : ℝ → Qa ℝ (Fin n)) (c : ℝ)
    (hsrc : ∀ s ∈ abF τ₁ τ₂, s ∈ tsupport η →
      V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    abF τ₁ τ₂ ×ˢ {(0 : ℝ)} ⊆ iEi V x η c := by
  rintro ⟨s, v⟩ ⟨hs, hv⟩
  obtain rfl := mem_singleton_iff.mp hv
  have hdom : (s, (0 : ℝ)) ∈ V.awH :=
    V.aA2 ⟨hs, neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  by_cases hsupport : s ∈ tsupport η
  · left
    refine ⟨⟨hdom, hsrc s hs hsupport⟩, ?_⟩
    simp only [mem_preimage, drC, zero_mul, zero_smul, add_zero, aDu]
    exact (extChartAt (𝓡 n) x).map_source
      (by simpa only [extChartAt_source, aqx.ac1] using hsrc s hs hsupport)
  · exact Or.inr ⟨hdom, hsupport⟩
theorem mif (V : aqx F T τ₁ τ₂ p) (x : M)
    (η : ℝ → Qa ℝ (Fin n)) (c : ℝ)
    (hsrc : ∀ s ∈ abF τ₁ τ₂, s ∈ tsupport η →
      V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ abF τ₁ τ₂) :
    dVS V x η c (s, 0) = V.ac1 s := by
  by_cases hsupport : s ∈ tsupport η
  · rw [j1W V x η c (z := (s, 0)) (hsrc s hs hsupport)]
    simp only [drC, zero_mul, zero_smul, add_zero, aDu]
    exact (extChartAt (𝓡 n) x).left_inv
      (by simpa only [extChartAt_source, aqx.ac1] using hsrc s hs hsupport)
  · exact iEh V x η c hsupport
theorem qbH (V : aqx F T τ₁ τ₂ p) (x : M)
    (η : ℝ → Qa ℝ (Fin n)) (c : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ iEi V x η c) (hzero : η z.1 = 0) :
    dVS V x η c z = V.wJ z.1 z.2 := by
  rcases hz with hz | hz
  · rw [j1W V x η c hz.1.2]
    simp only [drC, hzero, smul_zero, add_zero, aDu]
    exact (extChartAt (𝓡 n) x).left_inv
      (by simpa only [extChartAt_source] using
        (show V.wJ z.1 z.2 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source from
          hz.1.2))
  · exact iEh V x η c hz.2
theorem yWO (jo : kD.{u})
    (V : dey F T τ₁ τ₂ p) (x : M)
    (η : ℝ → Qa ℝ (Fin n)) (hη : Qm ℝ ∞ η) (c : ℝ)
    (hsrc : ∀ s ∈ abF τ₁ τ₂, s ∈ tsupport η →
      V.toaqx.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hleft : η (Real.sqrt τ₁) = 0) (hright : η (Real.sqrt τ₂) = 0) :
    ∃ W : dey F T τ₁ τ₂ p,
      W.radius ≤ V.radius ∧
      (∀ s v, W.wJ s v = dVS V.toaqx x η c (s, v)) ∧
      EqOn W.toaqx.ac1 V.toaqx.ac1
        (abF τ₁ τ₂) := by
  let H := dVS V.toaqx x η c
  let Ω := iEi V.toaqx x η c
  have hΩ := yWL V.toaqx x η hη c
  have hH := yWM V.toaqx x η hη c
  obtain ⟨r, hr, hrV, hCr⟩ := gzP isCompact_Icc hΩ
    (yWN V.toaqx x η c hsrc) V.radius_pos
  have hzero (s : ℝ) (hs : s ∈ abF τ₁ τ₂) :
      H (s, 0) = p.curve (s ^ 2) :=
    (mif V.toaqx x η c hsrc hs).trans
      ((V.azL s hs 0 ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩).trans
        (V.at_zero (s ^ 2)))
  have apA (v : ℝ) (hv : v ∈ Ioo (-r) r) : v ∈ V.toaqx.afZ :=
    ⟨(neg_le_neg hrV).trans_lt hv.1, hv.2.trans_le hrV⟩
  have hL (v : ℝ) (hv : v ∈ Ioo (-r) r) : H (Real.sqrt τ₁, v) = p.curve τ₁ := by
    rw [show H (Real.sqrt τ₁, v) = V.wJ (Real.sqrt τ₁) v from
      qbH V.toaqx x η c
        (hCr ⟨⟨le_rfl, Real.sqrt_le_sqrt p.ordered.le⟩, hv⟩) hleft]
    exact j1I V.tob2D (apA v hv)
  have hR (v : ℝ) (hv : v ∈ Ioo (-r) r) : H (Real.sqrt τ₂, v) = p.curve τ₂ := by
    rw [show H (Real.sqrt τ₂, v) = V.wJ (Real.sqrt τ₂) v from
      qbH V.toaqx x η c
        (hCr ⟨⟨Real.sqrt_le_sqrt p.ordered.le, le_rfl⟩, hv⟩) hright]
    exact mhK V (apA v hv)
  let W := yWP jo p H Ω hΩ r hr hCr hH hzero hL hR
  exact ⟨W, hrV, fun _ _ ↦ rfl, fun s hs ↦
    mif V.toaqx x η c hsrc hs⟩
end PoincareMT.acL
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
def b6f {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V) (s : ℝ) :
    Qb (𝓡 n) (V.ac1 s) := by
  classical
  exact if hs : s ∈ abF τ₁ τ₂ then
    cCU V D s hs else 0
theorem c1q {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V)
    {s : ℝ} (hs : s ∈ abF τ₁ τ₂) :
    b6f V D s = cCU V D s hs := by
  simp only [b6f, dif_pos hs]
set_option maxHeartbeats 2000000 in
theorem mik {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V) :
    Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (V.ac1 s) (b6f V D s))
      (abF τ₁ τ₂) := by
  let C := abF τ₁ τ₂
  have hC : Qy ℝ C := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have htime (r : ℝ) (hr : r ∈ C) : T - r ^ 2 ∈ J := by
    apply p.agF
    have hr0 : 0 ≤ r := (Real.sqrt_nonneg τ₁).trans hr.1
    constructor
    · nlinarith [Real.sq_sqrt p.nonnegative, Real.sqrt_nonneg τ₁, hr.1]
    · nlinarith [Real.sq_sqrt (p.nonnegative.trans p.ordered.le), Real.sqrt_nonneg τ₂, hr.2]
  intro s hs
  let x := V.ac1 s
  let Ω := bUq V x
  let N := (fun r : ℝ ↦ (r, (0 : ℝ))) ⁻¹' Ω
  let q := aDu V x
  let y := fun r : ℝ ↦ apJ q (r, 0)
  let z := fun r : ℝ ↦ apJ (apJ q) (r, 0) +
    aVN F T x C (r, q (r, 0)) (y r) (y r)
  have hΩ : IsOpen Ω := cn5 V x
  have hN : IsOpen N := hΩ.preimage (continuous_id.prodMk continuous_const)
  have hsN : s ∈ N := ⟨V.aA2 ⟨hs, hzero⟩, mem_chart_source _ _⟩
  have hq : Qd ℝ ∞ q Ω := cCX V x
  have hqU := b5a hΩ q hq
  have mil := b5a hΩ _ hqU
  have sO : MapsTo (fun r : ℝ ↦ (r, (0 : ℝ))) N Ω := fun r hr ↦ hr
  have hqN : Qd ℝ ∞ (fun r : ℝ ↦ q (r, 0)) N :=
    hq.comp (contDiffOn_id.prodMk contDiffOn_const) sO
  have hy : Qd ℝ ∞ y N :=
    hqU.comp (contDiffOn_id.prodMk contDiffOn_const) sO
  have hz₀ : Qd ℝ ∞ (fun r : ℝ ↦ apJ (apJ q) (r, 0)) N :=
    mil.comp (contDiffOn_id.prodMk contDiffOn_const) sO
  have hsrc : MapsTo V.ac1 (C ∩ N)
      (chartAt (Qa ℝ (Fin n)) x).source := fun r hr ↦ hr.2.2
  have hmap : MapsTo (fun r : ℝ ↦ ((r, q (r, 0)), (y r, y r))) (C ∩ N)
      ((C ×ˢ (extChartAt (𝓡 n) x).target) ×ˢ univ) := by
    intro r hr
    refine ⟨⟨hr.1, ?_⟩, mem_univ _⟩
    exact (extChartAt (𝓡 n) x).map_source (by
      simpa only [extChartAt_source, aqx.ac1] using hsrc hr)
  have hk : Qd ℝ ∞
      (fun r : ℝ ↦ ((r, q (r, 0)), (y r, y r))) (C ∩ N) :=
    (contDiffOn_id.prodMk (hqN.mono inter_subset_right)).prodMk
      ((hy.mono inter_subset_right).prodMk (hy.mono inter_subset_right))
  have hΓ := (gMh F T x hC htime).comp hk hmap
  have hz : Qd ℝ ∞ z (C ∩ N) := (hz₀.mono inter_subset_right).add hΓ
  have hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ V.ac1 (C ∩ N) :=
    V.azM.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun r hr ↦ hr.2.1)
  have aaL := iEp x V.ac1 z hα hz hsrc
  have adD : Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun r ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (V.ac1 r) (b6f V D r)) (C ∩ N) := by
    apply aaL.congr
    intro r hr
    congr 1
    rw [c1q V D hr.1]
    exact f1r V D hr.1 (hsrc hr)
  exact (contMDiffWithinAt_inter (hN.mem_nhds hsN)).mp (adD s ⟨hs, hsN⟩)
def bC0 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V) (s : ℝ) : ℝ :=
  (F.metric (T - s ^ 2)).inner (V.ac1 s)
    (acy (n := n) V.ac1 (abF τ₁ τ₂) s)
    (b6f V D s)
set_option maxHeartbeats 1000000 in
theorem gzS {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V) :
    Qd ℝ ∞ (bC0 V D) (abF τ₁ τ₂) := by
  let C := abF τ₁ τ₂
  let U := (fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' V.awH
  have hU : IsOpen U := V.aKW.preimage (continuous_id.prodMk continuous_const)
  have hCU : C ⊆ U := fun s hs ↦
    V.aA2 ⟨hs, neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have hC : Qy ℝ C := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  have hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ V.ac1 U :=
    V.azM.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun s hs ↦ hs)
  have hA : Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (V.ac1 s)
        (acy (n := n) V.ac1 C s)) C := by
    apply ((drB hU V.ac1 hα (1 : ℝ)).mono hCU).congr
    intro s hs
    apply congrArg (fun w : Qb (𝓡 n) (V.ac1 s) ↦
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (V.ac1 s) w)
    unfold acy
    rw [mfderivWithin_eq_mfderiv (hC.uniqueMDiffOn s hs)
      (((hα s (hCU hs)).contMDiffAt (hU.mem_nhds (hCU hs))).mdifferentiableAt (by simp))]
  have ht : Qe (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ (fun s : ℝ ↦ T - s ^ 2) C :=
    (contDiff_const.sub (contDiff_id.pow 2)).contMDiff.contMDiffOn
  have hmem : MapsTo (fun s : ℝ ↦ T - s ^ 2) C J := by
    intro s hs
    apply p.agF
    have hs0 : 0 ≤ s := (Real.sqrt_nonneg τ₁).trans hs.1
    constructor
    · nlinarith [Real.sq_sqrt p.nonnegative, Real.sqrt_nonneg τ₁, hs.1]
    · nlinarith [Real.sq_sqrt (p.nonnegative.trans p.ordered.le), Real.sqrt_nonneg τ₂, hs.2]
  exact (drA F (fun s : ℝ ↦ T - s ^ 2) V.ac1
    (acy (n := n) V.ac1 C) (b6f V D)
    ht (hα.mono hCU) hA (mik V D) hmem).contDiffOn
theorem iiC {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V) :
    cKx V D =
      bC0 V D (Real.sqrt τ₂) -
        bC0 V D (Real.sqrt τ₁) := by
  have hleft : Real.sqrt τ₁ ∈ abF τ₁ τ₂ :=
    ⟨le_rfl, Real.sqrt_le_sqrt p.ordered.le⟩
  have hright : Real.sqrt τ₂ ∈ abF τ₁ τ₂ :=
    ⟨Real.sqrt_le_sqrt p.ordered.le, le_rfl⟩
  simp only [cKx, bC0,
    c1q V D hleft, c1q V D hright]
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  [ConnectedSpace M] [T3Space M] [Qp M] [Qv M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem y4u
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {b : ℝ} (hb : 0 < b) (hbmax : b < iE)
    (heq : bjB F T p b = bFY n)
    (x v : Qa ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) (hτb : τ < b) :
    axQ (F.metric (T - τ)) (aym G τ) x v v =
      4 * τ * inner ℝ v v := by
  let f := fun s ↦ axQ (F.metric (T - s)) (aym G s) x v v
  have hd (s : ℝ) (hs : s ∈ Ioo 0 b) : Qk f (f s / s) s := by
    have heqs := gMB hL akk G hmax hT ko
      acn hb hbmax hs.1 hs.2.le heq
    have hsource := (j2w hL akk G hmax hT
      ko acn hs.1 (hs.2.trans hbmax) heqs).1
    have hreg : (apY (F.metric T) p x, s) ∈
        G.toapa.ahS := by
      have hx : x ∈ (aym G s).source := hsource.symm ▸ mem_univ x
      simpa only [dGi, mem_ofPred_eq] using hx
    let V := G.toapa.aGm (apY (F.metric T) p x) s
      (apY (F.metric T) p v)
    have d7 : (F.metric (T - s)).inner
        (G.gamma (apY (F.metric T) p x) s) V V = f s := by
      change (F.metric (T - s)).inner (G.gamma (apY (F.metric T) p x) s) V V =
        (F.metric (T - s)).inner (aym G s x)
          (mfderiv (𝓡 n) (𝓡 n) (aym G s) x v)
          (mfderiv (𝓡 n) (𝓡 n) (aym G s) x v)
      rw [ey4 G hs.1 (hs.2.trans hbmax),
        drE]
    have bb3 := y4v hL akk G hmax hT
      ko acn hb hbmax heq x hs.1 hs.2 V V
    rw [d7] at bb3
    apply (y2B ko hL G x v hreg).congr_deriv
    calc
      _ = 2 * (f s / (2 * s)) := by linarith only [bb3]
      _ = f s / s := by ring
  have h := y4q hb hd
    (y2R G hmax hT ko x v v) ⟨hτ, hτb⟩
  dsimp only [f] at h
  calc
    _ = (4 * inner ℝ v v) * τ := h
    _ = _ := by ring
set_option backward.isDefEq.respectTransparency false in
theorem mj4
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {b : ℝ} (hb : 0 < b) (hbmax : b < iE)
    (heq : bjB F T p b = bFY n)
    (x u v : Qa ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) (hτb : τ < b) :
    axQ (F.metric (T - τ)) (aym G τ) x u v =
      4 * τ * inner ℝ u v := by
  let B := axQ (F.metric (T - τ)) (aym G τ) x
  have hdiag := fun v ↦ y4u hL akk G hmax hT ko
    acn hb hbmax heq x v hτ hτb
  have hu : B u u = 4 * τ * inner ℝ u u := hdiag u
  have hv : B v v = 4 * τ * inner ℝ v v := hdiag v
  have huv : B (u + v) (u + v) = 4 * τ * inner ℝ (u + v) (u + v) := hdiag (u + v)
  have hsymm : B v u = B u v := (F.metric (T - τ)).symm _ _ _
  simp only [map_add, _root_.add_apply, inner_add_left, inner_add_right, hsymm] at huv
  rw [real_inner_comm u v] at huv
  change B u v = _
  nlinarith only [hu, hv, huv]
end PoincareMT.abG
end
section
noncomputable section
open Set Filter
open Poincare.Geometry.Riemannian.Convexity
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem zgc
    (D : aO g) {f : M → ℝ} {x : M}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (l7 : g.inner x (D.gradient f x) (D.gradient f x) ≠ 0)
    (v : Qb (𝓡 n) x) (hv : mvfderiv (𝓡 n) f x v = 0) :
    g.inner x (D.connection (D.aBx f) x v) v =
      D.k8 f x v v / g.inner x (D.gradient f x) (D.gradient f x) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have oR := (D.aH7 hf).mdifferentiableAt (by simp)
  have hpair : Qx (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y ↦ g.inner y (D.gradient f y) (D.gradient f y)) x :=
    oR.inner_bundle oR
  have hinv : Qx (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y ↦ (g.inner y (D.gradient f y) (D.gradient f y))⁻¹) x :=
    (differentiableAt_inv l7).mdifferentiableAt.comp x hpair
  unfold aBx
  rw [nSj D hf hinv v hv]
  ring
end PoincareMT.aO
namespace PoincareMT.aO
end PoincareMT.aO
end
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
def dV2 (q : ℝ) : ℝ :=
  Real.smoothTransition (2 * q - 1) * q + (1 - Real.smoothTransition (2 * q - 1))
theorem mmQ {q : ℝ} (hq : 1 ≤ q) :
    dV2 q = q := by
  simp only [dV2,
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * q - 1),
    one_mul, sub_self, add_zero]
theorem mmR (q : ℝ) :
    q ≤ dV2 q := by
  by_cases hq : 1 ≤ q
  · rw [mmQ hq]
  · have hθ := Real.smoothTransition.le_one (2 * q - 1)
    dsimp [dV2]
    nlinarith
theorem j32 (q : ℝ) :
    (1 / 2 : ℝ) ≤ dV2 q := by
  by_cases hq : q ≤ 1 / 2
  · simp only [dV2,
      Real.smoothTransition.zero_of_nonpos (by linarith : 2 * q - 1 ≤ 0),
      zero_mul, sub_zero, zero_add]
    norm_num
  · exact (le_of_not_ge hq).trans (mmR q)
theorem zgr : Qm ℝ ∞ dV2 := by
  exact ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_id).add
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)))
variable {n : ℕ} {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
def cih (D : aO g) (f : M → ℝ) (x : M) :
    Qb (𝓡 n) x :=
  (dV2
    (g.inner x (D.gradient f x) (D.gradient f x)))⁻¹ • D.gradient f x
theorem zgg (D : aO g) (f : M → ℝ) (x : M)
    (hx : 1 ≤ g.inner x (D.gradient f x) (D.gradient f x)) :
    D.cih f x = D.aBx f x := by
  simp only [cih, aBx,
    mmQ hx]
theorem mmO (D : aO g) {f : M → ℝ}
    (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qq (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (D.cih f)) := by
  intro x
  have hq := (g.bBL hf hf) x
  have hd := zgr.contDiffAt.contMDiffAt.comp x hq
  have hpos : 0 < dV2
      (g.inner x (D.gradient f x) (D.gradient f x)) :=
    lt_of_lt_of_le (by norm_num) (j32 _)
  exact ((contDiffAt_inv ℝ hpos.ne').contMDiffAt.comp x hd).smul_section
    (D.aH7 (hf x))
theorem zgs (D : aO g) (f : M → ℝ) (x : M) :
    g.cV x (D.cih f x) ≤ 3 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let q := g.inner x (D.gradient f x) (D.gradient f x)
  let d := dV2 q
  have hq : 0 ≤ q := by
    change 0 ≤ inner ℝ (D.gradient f x) (D.gradient f x)
    exact real_inner_self_nonneg
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) (j32 q)
  have hs : Real.sqrt q ≤ q + 1 :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith [sq_nonneg q]⟩
  have hnum : Real.sqrt q ≤ 3 * d := by
    have h1 := mmR q
    have h2 := j32 q
    dsimp only [d]
    linarith
  change ‖d⁻¹ • D.gradient f x‖ ≤ 3
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  have hn : ‖D.gradient f x‖ = Real.sqrt q := by
    change _ = Real.sqrt (inner ℝ (D.gradient f x) (D.gradient f x))
    exact norm_eq_sqrt_real_inner (D.gradient f x)
  rw [hn, ← div_eq_inv_mul]
  exact (div_le_iff₀ hd).mpr hnum
theorem zer [T3Space M]
    (D : aO g) (hc : mC g) {f : M → ℝ}
    (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ Φ : ℝ → M → M,
      (∀ x, Φ 0 x = x) ∧
      (∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x) (D.cih f)) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      Qq (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ) :=
  g.zgt hc (D.cih f)
    (D.mmO hf) (by norm_num : (0 : ℝ) ≤ 3)
    (D.zgs f)
end PoincareMT.aO
end
end
section
set_option maxSynthPendingDepth 8
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.je
open RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g}
  {V : (x : M) → Qb (𝓡 n) x}
private theorem xp3
    {gamma : ℝ → M} (kN : IsMIntegralCurve gamma V) (p : M) (t : ℝ)
    (hp : gamma t ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    Qk (fun u => extChartAt (𝓡 n) p (gamma u))
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (gamma t) (V (gamma t))) t := by
  have hc := ((contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) hp).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h := hc.comp t (kN t)
  rw [hasDerivAt_iff_hasFDerivAt, ← hasMFDerivAt_iff_hasFDerivAt]
  apply h.congr_mfderiv
  ext
  exact (congrArg (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (gamma t))
    (one_smul ℝ (V (gamma t)))).trans (one_smul ℝ _).symm
private theorem xp4
    (g : RiemannianMetric n M) (a : M) {y : M}
    (hy : y ∈ (extChartAt (𝓡 n) a).source) (v w : Qb (𝓡 n) y) :
    g.c7 (extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a y)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) y v)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) y w) = g.inner y v w := by
  have hid := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 n) hy
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hid
  have dkx := congrArg (fun L => L v) hid
  have dky := congrArg (fun L => L w) hid
  simp only [ContinuousLinearMap.comp_apply] at dkx dky
  change g.inner ((extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a y))
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a y)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) y v))
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a y)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) y w)) = _
  rw [dkx, dky]
  exact congrArg (fun z => g.inner z v w) ((extChartAt (𝓡 n) a).left_inv hy)
private theorem eI0
    {F : M → M} {x : M} (hF : ContMDiffAt (𝓡 n) (𝓡 n) ∞ F x)
    (a : M) (ha : F x ∈ (extChartAt (𝓡 n) a).source)
    (v w : TangentSpace (𝓡 n) x) :
    let c := extChartAt (𝓡 n) a
    let d := extChartAt (𝓡 n) x
    g.c7 c.symm (c (F x))
      (fderiv ℝ (c ∘ F ∘ d.symm) (d x) v)
      (fderiv ℝ (c ∘ F ∘ d.symm) (d x) w) =
        g.inner (F x) (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w) := by
  let c := extChartAt (𝓡 n) a
  let d := extChartAt (𝓡 n) x
  have hc : MDifferentiableAt (𝓡 n) (𝓡 n) c (F x) :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using ha)
  have hd : MDifferentiableAt (𝓡 n) (𝓡 n) d.symm (d x) :=
    ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt
        (extChartAt_target_mem_nhds x)).mdifferentiableAt (by simp)
  have d31 : mfderiv (𝓡 n) (𝓡 n) d.symm (d x) = ContinuousLinearMap.id ℝ _ := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      (mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x))
  have hFd : MDifferentiableAt (𝓡 n) (𝓡 n) F (d.symm (d x)) := by
    simpa only [d, extChartAt_to_inv] using hF.mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt (𝓡 n) (𝓡 n) c (F (d.symm (d x))) := by
    simpa only [d, extChartAt_to_inv] using hc
  have hderiv := mfderiv_comp (d x) hcd (hFd.comp (d x) hd)
  rw [mfderiv_comp (d x) hFd hd, d31, ContinuousLinearMap.comp_id] at hderiv
  rw [mfderiv_eq_fderiv] at hderiv
  change fderiv ℝ (c ∘ F ∘ d.symm) (d x) =
    (mfderiv (𝓡 n) (𝓡 n) c (F (d.symm (d x)))).comp
      (mfderiv (𝓡 n) (𝓡 n) F (d.symm (d x))) at hderiv
  rw [show d.symm (d x) = x from extChartAt_to_inv x] at hderiv
  dsimp only
  rw [hderiv]
  exact xp4 g a ha _ _
theorem xp5
    {dQ : ℝ → M → M}
    (hV : Qq (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    (aum : ∀ y v, D.connection V y v = 0)
    (hs : Qq (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun z : ℝ × M => dQ z.1 z.2))
    (aaV : ∀ x, IsMIntegralCurve (fun t => dQ t x) V)
    (x : M) (v w : Qb (𝓡 n) x) (t : ℝ) :
    Qk (fun s => g.inner (dQ s x)
      (mfderiv (𝓡 n) (𝓡 n) (dQ s) x v) (mfderiv (𝓡 n) (𝓡 n) (dQ s) x w)) 0 t := by
  let c := extChartAt (𝓡 n) (dQ t x)
  let d := extChartAt (𝓡 n) x
  let q : ℝ × Qa ℝ (Fin n) → Qa ℝ (Fin n) :=
    fun z => c (dQ z.1 (d.symm z.2))
  let G := mpullback (𝓡 n) (𝓡 n) c.symm V
  let B := g.c7 c.symm
  have hdx : d.symm (d x) = x := extChartAt_to_inv x
  have hqt : q (t, d x) = c (dQ t x) := by simp only [q, hdx]
  have hct : q (t, d x) ∈ c.target := by rw [hqt]; exact mem_extChartAt_target _
  have hd : Ql (𝓡 n) (𝓡 n) ∞ d.symm (d x) :=
    (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt (extChartAt_target_mem_nhds x)
  have acg : Ql 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) ∞
      (fun z : ℝ × Qa ℝ (Fin n) => dQ z.1 (d.symm z.2)) (t, d x) := by
    have hp : Ql 𝓘(ℝ, ℝ × Qa ℝ (Fin n))
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun z : ℝ × Qa ℝ (Fin n) => (z.1, d.symm z.2)) (t, d x) :=
      (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst).prodMk
        (hd.comp (t, d x) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd))
    exact (hs _).comp (t, d x) hp
  have hc : Ql (𝓡 n) (𝓡 n) ∞ c (dQ t (d.symm (d x))) := by
    rw [hdx]
    exact contMDiffAt_extChartAt' (mem_chart_source _ _)
  have hq : Qf ℝ ∞ q (t, d x) :=
    contMDiffAt_iff_contDiffAt.mp (hc.comp (t, d x) acg)
  have hG : Qi ℝ G (q (t, d x)) :=
    (xpY hV (dQ t x) hct).differentiableAt (by simp)
  have hB : Qi ℝ B (q (t, d x)) :=
    ((g.apf (dQ t x)).contDiffAt
      (extChartAt_target_mem_nhds' hct)).differentiableAt (by simp)
  have hF (s : ℝ) : Qq (𝓡 n) (𝓡 n) ∞ (dQ s) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have hout : ∀ᶠ y in 𝓝 (d x), dQ t (d.symm y) ∈ c.source :=
    ((hF t _).comp (d x) hd).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡 n) (dQ t x)).mem_nhds
        (by simpa only [Function.comp_apply, hdx] using mem_extChartAt_source (I := 𝓡 n) (dQ t x)))
  have htime : ∀ᶠ y in 𝓝 (d x),
      Qk (fun s => q (s, y)) (G (q (t, y))) t := by
    filter_upwards [hout] with y hy
    have hh := xp3 (aaV (d.symm y)) (dQ t x) t
      (by simpa only [c, extChartAt_source] using hy)
    have aaL := xpZ (V := V) (dQ t x) (c.map_source hy)
    change G (c (dQ t (d.symm y))) =
      mfderiv (𝓡 n) (𝓡 n) c (c.symm (c (dQ t (d.symm y))))
        (V (c.symm (c (dQ t (d.symm y))))) at aaL
    rw [c.left_inv hy] at aaL
    change HasDerivAt (fun s => c (dQ s (d.symm y))) (G (c (dQ t (d.symm y)))) t
    rw [aaL]
    exact hh
  have hpair := nXE hq hG hB htime
    (xp0 hV aum (dQ t x) hct) v w
  apply hpair.congr_of_eventuallyEq
  have ht : ContinuousAt (fun s => dQ s x) t :=
    (hs.comp (contMDiff_id.prodMk contMDiff_const)).continuous.continuousAt
  filter_upwards [ht.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓡 n) (dQ t x)).mem_nhds
      (mem_extChartAt_source _))] with s hsx
  simpa +instances only [q, B, c, d, Function.comp_def, extChartAt_to_inv] using
    (eI0 (g := g) (hF s x) (dQ t x) hsx v w).symm
theorem xp6
    {dQ : ℝ → M → M}
    (hV : Qq (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    (aum : ∀ y v, D.connection V y v = 0)
    (hs : Qq (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun z : ℝ × M => dQ z.1 z.2))
    (aaV : ∀ x, IsMIntegralCurve (fun t => dQ t x) V)
    (h0 : ∀ x, dQ 0 x = x) (t : ℝ) (x : M) (v w : Qb (𝓡 n) x) :
    g.inner (dQ t x) (mfderiv (𝓡 n) (𝓡 n) (dQ t) x v)
      (mfderiv (𝓡 n) (𝓡 n) (dQ t) x w) = g.inner x v w := by
  have hd := xp5 hV aum hs aaV x v w
  have heq := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have hfun : dQ 0 = id := funext h0
  have hid : mfderiv (𝓡 n) (𝓡 n) (dQ 0) x = ContinuousLinearMap.id ℝ _ := by
    rw [hfun]
    exact mfderiv_id
  rw [hid, h0] at heq
  exact heq
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure ljR : Prop where
  bye :
    esw.{u} →
    esx →
    eOw →
    eOx.{u} →
    fM1.{u} →
    fM2.{u} 3 →
    gwV.{u} →
    fM3.{u} →
    ff2.{u} →
    dQU.{u} →
    ff3.{u} →
    btn.{u} →
    fM6.{u} →
    d7H.{u} →
    jzD.{u} →
      ∀ eyb : ℝ, 0 < eyb →
      ∃ K : agd,
        ∃ schedule : byd K,
          2 * schedule.setup.epsilon ≤ eyb ∧
          (∀ (delta : ℝ → ℝ),
            AntitoneOn delta (Set.Ici 0) →
            (∀ t, 0 ≤ t → 0 < delta t) →
            (∀ j t, t ∈ auk j → 0 ≤ t →
              delta t ≤ schedule.Delta j) →
            ∀ (F : kW.{u}) (T : ℝ),
              dpE schedule delta F T →
                Nonempty (fT8 schedule F)) ∧
          (∀ {M : Type u} [Qc M] [Qp M]
            [Qv M] [Qh (Qa ℝ (Fin 3)) M]
            [Qj (𝓡 3) ∞ M] [T2Space M] [T3Space M]
            [SecondCountableTopology M] [CompactSpace M] [Nonempty M],
            ∀ (N : aPs (M := M)),
              dnf (M := M) →
              ∀ (delta : ℝ → ℝ),
                AntitoneOn delta (Set.Ici 0) →
                (∀ t, 0 ≤ t → 0 < delta t) →
                (∀ j t, t ∈ auk j → 0 ≤ t →
                  delta t ≤ schedule.Delta j) →
                ∃ G : b5S N,
                  G.schedule.flow.aj5 = K ∧
                  HEq G.schedule.schedule schedule ∧
                  G.schedule.cH1 = delta)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aDq.l9
open Poincare.l9.Realization
variable (F : uO.{u})
noncomputable def ytp (b c : dFQ F) (t : ℝ)
    (hb : t ∈ (F.box b.1).interval) (hc : t ∈ (F.box c.1).interval)
    (x : byu b.2) (y : byu c.2)
    (hxy : bMO F b t hb x = bMO F c t hc y) :
    eWo (gKB F b) (gKB F c) t x.val y.val where
  interval := ytq F b.1 c.1 t hb hc
  c0Q := by
    obtain ⟨U, hU, hUb⟩ := (F.box b.1).bi9
    obtain ⟨V, hV, hVc⟩ := (F.box c.1).bi9
    refine ⟨U ∩ V, hU.inter hV, ?_⟩
    change (F.box b.1).interval ∩ (F.box c.1).interval = F.interval ∩ (U ∩ V)
    rw [hUb, hVc]
    exact (inter_inter_distrib_left F.interval U V).symm
  adn_left := inter_subset_left
  adn_right := inter_subset_right
  agF := ⟨hb, hc⟩
  a9n := c3q F b c t hb hc
  ayI := fun _ hx => hx.1.1
  cKm := fun _ hy => hy.1.1
  source_mem := by
    refine ⟨⟨x.property, mem_univ _⟩, ?_⟩
    change bMO F b t hb x ∈ (bMO F c t hc).target
    rw [hxy]
    exact (bMO F c t hc).map_source ⟨y.property, mem_univ _⟩
  iBL := by
    change (bMO F c t hc).symm (bMO F b t hb x) = y.val
    rw [hxy]
    exact (bMO F c t hc).left_inv ⟨y.property, mem_univ _⟩
  smooth := ma3 F b c t hb hc
  bru := ytr F b c t hb hc
  iBM := by
    intro s hs z hz
    exact congrArg (fun a : (F.slice s).carrier => (⟨s, a⟩ : F.point))
      (ma4 F b c t hb hc s hs.1 hs.2 z hz)
  ahN := fun s hs z hz v w =>
    yts F b c t hb hc s hs.1 hs.2 z hz v w
noncomputable def bT8 : apE 3 F.point where
  time := Sigma.fst
  interval := dBz F
  cf8 := F.cf8
  ct9 := by
    ext t
    constructor
    · rintro ⟨p, rfl⟩
      exact (F.aXf p.1).mp ⟨p.2⟩
    · intro ht
      obtain ⟨x⟩ := (F.aXf t).mpr ht
      exact ⟨⟨t, x⟩, rfl⟩
  alS := dFQ F
  box := gKB F
  bIK := by
    rintro ⟨t, x⟩
    obtain ⟨b, ht, y, hy⟩ := F.bIK t x
    refine ⟨⟨b, y⟩, (⟨t, ht⟩, ⟨chartAt (Qa ℝ (Fin 3)) y y,
      mem_chart_target _ y⟩), ?_⟩
    change (⟨t, (F.box b).forward t ht
      ((chartAt (Qa ℝ (Fin 3)) y).symm
        (chartAt (Qa ℝ (Fin 3)) y y))⟩ : F.point) = ⟨t, x⟩
    rw [(chartAt (EuclideanSpace ℝ (Fin 3)) y).left_inv (mem_chart_source _ y), hy]
  transitions := by
    intro b c t hb hc x y hxy
    refine ⟨ytp F b c t hb hc x y ?_⟩
    exact eq_of_heq (Sigma.mk.inj_iff.mp hxy).2
def edy (t : ℝ) : dVv 3 F.point Sigma.fst t where
  carrier := (F.slice t).carrier
  topologicalSpace := (F.slice t).topologicalSpace
  chartedSpace := (F.slice t).chartedSpace
  isManifold := (F.slice t).isManifold
  measurableSpace := (F.slice t).measurableSpace
  borelSpace := (F.slice t).borelSpace
  metric := F.metric t
  tol9 x := ⟨t, x⟩
  embedding := F.dBs t
  asE _ := rfl
  range_eq := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · rcases p with ⟨s, x⟩
      intro h
      change s = t at h
      subst s
      exact ⟨x, rfl⟩
noncomputable def ytt : cCK (bT8 F) where
  slice := edy F
  bUe b t ht x := (F.box b.1).forward t ht (aQI b.2 x)
  gKD b t ht := ((F.box b.1).aa6 t ht).comp
    (eym b.2)
  iBN _ _ _ _ := rfl
  ahN := by
    intro b t ht x v w
    have lC := (eym b.2 x).mdifferentiableAt (by simp)
    have hf := ((F.box b.1).aa6 t ht (aQI b.2 x)).mdifferentiableAt
      (by simp)
    change (F.metric t).inner ((F.box b.1).forward t ht (aQI b.2 x))
      (mfderiv (𝓡 3) (𝓡 3) ((F.box b.1).forward t ht ∘ aQI b.2) x v)
      (mfderiv (𝓡 3) (𝓡 3) ((F.box b.1).forward t ht ∘ aQI b.2) x w) = _
    rw [mfderiv_comp_apply x hf lC v, mfderiv_comp_apply x hf lC w,
      (F.box b.1).amg t ht (aQI b.2 x),
      gKE, gKE]
    rfl
theorem l2T (_h : dQ5.{u} 3) :
    Nonempty (bDt (bT8 F)) := by
  let : T2Space F.point := F.dni
  let : SecondCountableTopology F.point := F.gxd
  exact ⟨Poincare.l9.Realization.ma5 (bT8 F)⟩
theorem l2U (R : bDt (bT8 F))
    (t : ℝ) :
    Nonempty (fo5 R.e9 t (R.slices t) (edy F t)) :=
  R.jZc (ytt F) t
end PoincareMT.aDq.l9
end
section
open Filter
open scoped ContDiff Topology
namespace PoincareMT.M45
open aF4
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem yqF
    {ι : Type*} {l : Filter ι} {x : ι → E} {f : ι → E → E}
    {A B : ι → E → cYI E}
    (hf : ∀ i, Qf ℝ ∞ (f i) (x i))
    (hA : ∀ i, Qf ℝ ∞ (A i) (x i))
    (hB : ∀ i, Qf ℝ ∞ (B i) (f i (x i)))
    (hAj : ∀ m, blq m A x l)
    (hBj : ∀ m, blq m B (fun i => f i (x i)) l)
    (hzero : l.IsBoundedUnder (· ≤ ·) (fun i => ‖f i (x i)‖))
    (fO : l.IsBoundedUnder (· ≤ ·) (fun i => ‖fderiv ℝ (f i) (x i)‖))
    (hEq : ∀ i, fderiv ℝ (fderiv ℝ (f i)) =ᶠ[𝓝 (x i)]
      fun y => eop (A i y, (B i (f i y), fderiv ℝ (f i) y))) :
    ∀ m, blq m f x l := by
  let D := fun i => fderiv ℝ (f i)
  have hD : ∀ i, Qf ℝ ∞ (D i) (x i) :=
    fun i => (hf i).fderiv_right (by simp)
  have hBf : ∀ i, Qf ℝ ∞ (fun y => B i (f i y)) (x i) :=
    fun i => (hB i).comp (x i) (hf i)
  have hDj : ∀ m, blq m D x l := by
    intro m
    induction m with
    | zero => exact blq.zero fO
    | succ m ih =>
        have hfj : blq m f x l :=
          (blq.c71 hzero ih).b4F (Nat.le_succ m)
        have fE1 : blq m (fun i y => B i (f i y)) x l :=
          hfj.comp (hBj m) hf hB
        have anc := (hAj m).prodMk (fE1.prodMk ih hBf hD) hA
          (fun i => (hBf i).prodMk (hD i))
        have hs : ∀ i, Qf ℝ ∞
            (fun y => (A i y, (B i (f i y), D i y))) (x i) :=
          fun i => (hA i).prodMk ((hBf i).prodMk (hD i))
        have hH := anc.jYW hs kOI
        apply blq.c71 fO
        exact hH.congr (fun i => (hEq i).symm)
  intro m
  exact (blq.c71 hzero (hDj m)).b4F (Nat.le_succ m)
end PoincareMT.M45
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.adY
variable {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
noncomputable def chH (g₀ : k5) (N : d9 g) :
    azR.{u} g₀ (apN g₀ N.epsilon) → ℝ :=
  cb0 g₀ ∘ asw g₀ (apN g₀ N.epsilon)
noncomputable def fWH (g₀ : k5)
    (N : d9 g) : Set (azR.{u} g₀ (apN g₀ N.epsilon)) :=
  {y | g₀.s9.radius + 2 <
    acJ g₀ ‖asw g₀ (apN g₀ N.epsilon) y‖}
theorem pB5 (g₀ : k5) (N : d9 g) :
    IsOpen (fWH g₀ N) :=
  isOpen_lt continuous_const ((bGb g₀).continuous.comp
    (cbZ g₀ _).continuous.norm)
theorem iuz (g₀ : k5) (N : d9 g)
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : y ∈ fWH g₀ N) :
    asw g₀ (apN g₀ N.epsilon) y ≠ 0 := by
  intro hz
  change g₀.s9.radius + 2 <
    acJ g₀ ‖asw g₀ (apN g₀ N.epsilon) y‖ at hy
  rw [hz, norm_zero, aXq] at hy
  linarith [g₀.s9.radius_pos]
theorem pB6 (g₀ : k5) (N : d9 g) :
    Qq (𝓡 3) 𝓘(ℝ, ℝ) ∞ (chH g₀ N) :=
  (lUX g₀).contMDiff.comp (cbZ g₀ _)
theorem lUg (g₀ : k5) (N : d9 g) :
    tsupport (chH g₀ N) ⊆ fWH g₀ N := by
  intro y hy
  have hmem := tsupport_comp_subset_preimage (cb0 g₀)
    (cbZ g₀ (apN g₀ N.epsilon)).continuous hy
  have hR := pDn g₀ hmem
  change g₀.s9.radius + 4 - 7 / 4 ≤
    acJ g₀ ‖asw g₀ (apN g₀ N.epsilon) y‖ at hR
  change g₀.s9.radius + 2 <
    acJ g₀ ‖asw g₀ (apN g₀ N.epsilon) y‖
  linarith
noncomputable def pB4 (g₀ : k5) (N : d9 g) :
    RiemannianMetric 3 (azR.{u} g₀ (apN g₀ N.epsilon)) :=
  bAL g₀.metric (asw g₀ _)
    (cbZ g₀ _) (xhB g₀ _)
noncomputable def eb7 (g₀ : k5)
    (N : d9 g) (C q r : ℝ) :
    azR.{u} g₀ (apN g₀ N.epsilon) → ℝ :=
  bcH g₀ C q N.epsilon r ∘
    asw g₀ (apN g₀ N.epsilon)
theorem xjG (g₀ : k5)
    (N : d9 g) (C q : ℝ) {r : ℝ} (hr : 0 < r) :
    Qq (𝓡 3) 𝓘(ℝ, ℝ) ∞ (eb7 g₀ N C q r) :=
  (ddo g₀ C q N.epsilon hr).contMDiff.comp
    (cbZ g₀ _)
noncomputable def a0X (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹) (C q eta r : ℝ)
    (aaY : 0 < N.connection.aF N.center) (jh : 0 < eta) (hr : 0 < r) :
    RiemannianMetric 3 (azR.{u} g₀ (apN g₀ N.epsilon)) :=
  let background := aHK (pB4 g₀ N)
    (fun _ => eta / N.connection.aF N.center) contMDiff_const
    (fun _ => div_pos jh aaY)
  let aSQ := pB3 g background (aHX g₀ N)
    (chH g₀ N) (fWH g₀ N)
    (pB5 g₀ N) (pB6 g₀ N)
    (fun y => jSe g₀ (asw g₀ _ y))
    (lUg g₀ N)
    (fun _ hy => dUw g₀ N j8
      (iuz g₀ N hy))
    (fun _ hy => lUh g₀ N j8
      (iuz g₀ N hy))
  aHK aSQ (eb7 g₀ N C q r)
    (xjG g₀ N C q hr)
    (fun y => cCg g₀ C q N.epsilon r (asw g₀ _ y))
theorem fWI (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹) (C q eta r : ℝ)
    (aaY : 0 < N.connection.aF N.center) (jh : 0 < eta) (hr : 0 < r)
    (y : azR.{u} g₀ (apN g₀ N.epsilon))
    (v w : Qb (𝓡 3) y) :
    (a0X g₀ N j8 C q eta r aaY jh hr).inner y v w =
      eb7 g₀ N C q r y *
        (chH g₀ N y * aGB g (aHX g₀ N) y v w +
          (1 - chH g₀ N y) * (eta / N.connection.aF N.center *
            aGB g₀.metric (asw g₀ _) y v w)) := rfl
theorem lUR (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹) (C q eta r : ℝ)
    (aaY : 0 < N.connection.aF N.center) (jh : 0 < eta) (hr : 0 < r)
    (hq : 0 < q) (hrA : r ≤ g₀.s9.radius)
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : aGN g₀ (asw g₀ _ y) ≤ 0)
    (v w : Qb (𝓡 3) y) :
    (a0X g₀ N j8 C q eta r aaY jh hr).inner y v w =
      aGB g (aHX g₀ N) y v w := by
  have ha : chH g₀ N y = 1 := lUm (by linarith)
  have hm : eb7 g₀ N C q r y = 1 :=
    xi2 g₀ C N.epsilon hq hr hrA hy
  rw [fWI, ha, hm]
  simp
theorem pCi (g₀ : k5) (N : d9 g)
    {x : M} (hx : x ∈ N.carrier) (hs : (N.dD x).2 < aoH g₀) :
    aGN g₀ (asw g₀ _ (aC9 g₀ N x)) =
      (N.dD x).2 := by
  unfold aGN
  rw [jSq g₀ N hx, max_eq_left (sub_pos.mpr hs).le]
  dsimp [aoH]
  ring
set_option backward.isDefEq.respectTransparency false in
theorem pDI (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹)
    {x : M} (hx : x ∈ N.region (-N.epsilon⁻¹) 1) (v : Qb (𝓡 3) x) :
    mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) (aC9 g₀ N x)
      (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v) = v := by
  have hc := ((jRX g₀ N x hx).contMDiffAt
    ((bXK N _ _).mem_nhds hx)).mdifferentiableAt (by simp)
  have hF := (dUw g₀ N j8
    (jSp g₀ N hx)).mdifferentiableAt (by simp)
  have hinv : aHX g₀ N ∘ aC9 g₀ N =ᶠ[nhds x] id := by
    filter_upwards [(bXK N (-N.epsilon⁻¹) 1).mem_nhds hx] with z hz
    exact fWA g₀ N hz
  have hcomp := hinv.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp x hF hc, mfderiv_id] at hcomp
  exact congrArg (fun L => L v) hcomp
set_option backward.isDefEq.respectTransparency false in
theorem lTJ (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹) (C q eta r : ℝ)
    (aaY : 0 < N.connection.aF N.center) (jh : 0 < eta) (hr : 0 < r)
    (hq : 0 < q) (hrA : r ≤ g₀.s9.radius)
    {x : M} (hx : x ∈ N.region (-N.epsilon⁻¹) 0 ∪ N.lK)
    (v w : Qb (𝓡 3) x) :
    (a0X g₀ N j8 C q eta r aaY jh hr).inner (aC9 g₀ N x)
      (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v)
      (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x w) = g.inner x v w := by
  have hret := (gGW N).mp hx
  have ad6 : x ∈ N.region (-N.epsilon⁻¹) 1 :=
    ⟨hret.1, (N.aa3 x hret.1).2.1, by linarith [hret.2]⟩
  have hs : (N.dD x).2 < aoH g₀ :=
    lt_of_le_of_lt hret.2 (eb5 g₀)
  have ju : aGN g₀
      (asw g₀ _ (aC9 g₀ N x)) ≤ 0 := by
    rw [pCi g₀ N hret.1 hs]
    exact hret.2
  rw [lUR g₀ N j8 C q eta r aaY jh hr hq hrA ju,
    bEG, pDI g₀ N j8 ad6,
    pDI g₀ N j8 ad6,
    fWA g₀ N ad6]
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.adY
variable {X : Type u} {Y : Type v} [Qc X] [Qc Y]
  [Qh (Qa ℝ (Fin 3)) X]
  [Qh (Qa ℝ (Fin 3)) Y]
  [Qj (𝓡 3) ∞ X] [Qj (𝓡 3) ∞ Y]
theorem xjZ (g : RiemannianMetric 3 X)
    (h : RiemannianMetric 3 Y) {f : X → Y}
    (hf : Qq (𝓡 3) (𝓡 3) ∞ f)
    (d7 : ∀ x, ∀ v : Qb (𝓡 3) x,
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤
        g.inner x v v) (x y : X) :
    h.edist (f x) (f y) ≤ g.edist x y := by
  by_contra hle
  have hlt := lt_of_not_ge hle
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨gamma, hx, hy, kN, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlt
  have hbound := eTF g h (U := Set.univ)
    (fun z _ => hf z) (fun z _ => d7 z) zero_le_one kN (Set.subset_univ _)
  rw [hx, hy] at hbound
  exact (not_lt_of_ge hbound) hlen
theorem xjQ (g₀ : k5)
    {L : ℝ} (hL : 0 < L) [Nonempty (azR.{u} g₀ L)]
    (h : RiemannianMetric 3 (azR.{u} g₀ L)) {c : ℝ} (hc : 0 < c)
    (d7 : ∀ y, ∀ v : Qb (𝓡 3) y,
      c * aGB g₀.metric (asw g₀ L) y v v ≤ h.inner y v v)
    (y : azR.{u} g₀ L) :
    ENNReal.ofReal (Real.sqrt c * acJ g₀ ‖asw g₀ L y‖) ≤
      h.edist (chF g₀ hL) y := by
  have hbound := xjZ h (ac3 g₀.metric c hc)
    (cbZ g₀ L) d7 (chF g₀ hL) y
  rw [xjP, beT, cht,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg c)] at hbound
  exact hbound
theorem lU9 (g₀ : k5)
    (L : ℝ) [Nonempty (azR.{u} g₀ L)] {x : cZ}
    (hx : x ∈ Metric.ball 0 (auy g₀ L)) (v : cZ) :
    mfderiv (𝓡 3) (𝓡 3) (asw g₀ L) (bcF g₀ L x)
      (mfderiv (𝓡 3) (𝓡 3) (bcF g₀ L) x v) = v := by
  have hc := ((dEP g₀ L x hx).contMDiffAt
    (Metric.isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)
  have hj := (cbZ g₀ L (bcF g₀ L x)).mdifferentiableAt
    (by simp)
  have heq : asw g₀ L ∘ bcF g₀ L =ᶠ[nhds x] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
    exact dUt g₀ L hz
  have hd := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp x hj hc, mfderiv_id] at hd
  exact congrArg (fun D => D v) hd
theorem xjR (g₀ : k5)
    {L : ℝ} (hL : 0 < L) [Nonempty (azR.{u} g₀ L)]
    (h : RiemannianMetric 3 (azR.{u} g₀ L)) {c : ℝ} (hc : 0 < c)
    (d7 : ∀ y, ∀ v : Qb (𝓡 3) y,
      h.inner y v v ≤ c * aGB g₀.metric (asw g₀ L) y v v)
    (y : azR.{u} g₀ L) :
    h.edist (chF g₀ hL) y ≤
      ENNReal.ofReal (Real.sqrt c * acJ g₀ ‖asw g₀ L y‖) := by
  let x := asw g₀ L y
  have hx : x ∈ Metric.ball 0 (auy g₀ L) := y.down.property
  by_cases hx0 : x = 0
  · have hy : y = chF g₀ hL :=
      (dUz g₀ L).injective hx0
    rw [hy, baX]
    exact bot_le
  let e : cZ := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by simp [e, norm_smul, norm_ne_zero_iff.mpr hx0]
  let gamma : ℝ → cZ := fun t => t • e
  have kN : Qq 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma :=
    (contDiff_id.smul contDiff_const).contMDiff
  have hstart : gamma 0 = 0 := zero_smul ℝ e
  have j6 : gamma ‖x‖ = x := by simp [gamma, e, smul_smul, norm_ne_zero_iff.mpr hx0]
  have hrange : gamma '' Set.Icc 0 ‖x‖ ⊆ Metric.ball 0 (auy g₀ L) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    change ‖t • e‖ < _
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  have hpull : ∀ z ∈ Metric.ball 0 (auy g₀ L),
      ∀ v : Qb (𝓡 3) z,
      h.inner (bcF g₀ L z)
        (mfderiv (𝓡 3) (𝓡 3) (bcF g₀ L) z v)
        (mfderiv (𝓡 3) (𝓡 3) (bcF g₀ L) z v) ≤
      (ac3 g₀.metric c hc).inner z v v := by
    intro z hz v
    have hb := d7 (bcF g₀ L z)
      (mfderiv (𝓡 3) (𝓡 3) (bcF g₀ L) z v)
    rw [bEG, lU9 g₀ L hz,
      dUt g₀ L hz] at hb
    exact hb
  have hb := eTF (ac3 g₀.metric c hc) h
    (fun z hz => (dEP g₀ L z hz).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hz)) hpull (norm_nonneg x) kN.contMDiffOn hrange
  rw [hstart, j6, lTK g₀ hL, gGP] at hb
  apply hb.trans_eq
  rw [gl1,
    iqO g₀.metric kN (norm_nonneg x)]
  simp_rw [show gamma = fun t : ℝ => t • e from rfl, pDy g₀ e he]
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
  rfl
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.adY
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem gEV (theta : aZ) :
    (chartAt E₂ theta).target = Set.univ := by
  let : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  change (stereographic' 2 (-theta)).target = Set.univ
  simp
theorem iqP (theta : aZ) :
    Qq (𝓡 2) (𝓡 2) ∞ (chartAt E₂ theta).symm := by
  intro p
  apply contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas theta)
  rw [gEV]
  exact Set.mem_univ p
noncomputable def aw9 (theta : aZ) (s : ℝ) (p : E₃) :
    e8 :=
  ((chartAt E₂ theta).symm (aDs p), ahr p + s)
theorem dcx (theta : aZ) (s : ℝ) :
    Qq (𝓡 3) IC ∞ (aw9 theta s) :=
  ((iqP theta).comp
    aDs.contDiff.contMDiff).prodMk
      (ahr.contDiff.contMDiff.add contMDiff_const)
theorem dTs (theta : aZ) (s : ℝ) :
    aw9 theta s 0 = (theta, s) := by
  simp only [aw9, map_zero, zero_add]
  congr 1
  rw [← aVm theta]
  exact (chartAt E₂ theta).left_inv (mem_chart_source E₂ theta)
theorem cJh (theta : aZ) (s : ℝ) (p v : E₃) :
    mfderiv (𝓡 3) IC (aw9 theta s) p v =
      (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ theta).symm
        (aDs p) (aDs v),
        ahr v) := by
  have hc := (iqP theta).mdifferentiable (by simp)
  have hP := (aDs.contDiff (n := ∞)).contMDiff.mdifferentiable
    (by simp)
  have hd := ((ahr.contDiff (n := ∞)).contMDiff.add
    (contMDiff_const (c := s))).mdifferentiable (by simp)
  have hPd : mfderiv (𝓡 3) (𝓡 2) aDs p =
      aDs := by
    rw [mfderiv_eq_fderiv, aDs.fderiv]
  have hdd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun q => ahr q + s) p =
      ahr := by
    rw [mfderiv_eq_fderiv]
    exact (ahr.hasFDerivAt.add_const s).fderiv
  have hderiv := mfderiv_prodMk ((hc _).comp p (hP p)) (hd p)
  rw [mfderiv_comp p (hc _) (hP p), hPd] at hderiv
  change mfderiv (𝓡 3) IC (aw9 theta s) p =
    (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ theta).symm (aDs p) |>.comp
      aDs).prod
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun q => ahr q + s) p) at hderiv
  rw [hdd] at hderiv
  exact congrArg (fun D => D v) hderiv
variable {M : Type u} [Qc M]
  [Qh E₃ M] [Qj (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
def aL0 (N : d9 g) (s : ℝ) : Set E₃ :=
  {q | ahr q + s ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹}
theorem bjo (N : d9 g) (s : ℝ) :
    IsOpen (aL0 N s) :=
  isOpen_Ioo.preimage (ahr.continuous.add continuous_const)
theorem bmU (N : d9 g) {s : ℝ}
    (hs : s ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) : 0 ∈ aL0 N s := by
  simpa only [aL0, Set.mem_ofPred_eq, map_zero, zero_add] using hs
noncomputable def aku (N : d9 g) (theta : aZ) (s : ℝ) :
    E₃ → M := N.cO ∘ aw9 theta s
theorem chI (N : d9 g) (theta : aZ) (s : ℝ)
    {p : E₃} (hp : p ∈ aL0 N s) :
    aku N theta s p ∈ N.carrier :=
  b6y N (aw9 theta s p) ⟨Set.mem_univ _, hp⟩
theorem a9g (N : d9 g) (theta : aZ) (s : ℝ)
    {p : E₃} (hp : p ∈ aL0 N s) :
    Ql (𝓡 3) (𝓡 3) ∞ (aku N theta s) p :=
  (cSZ N (z := aw9 theta s p)
    ⟨Set.mem_univ _, hp⟩).comp p
    (dcx theta s p)
theorem cJg (N : d9 g) (theta : aZ) (s : ℝ) :
    aku N theta s 0 = N.cO (theta, s) := by
  simp only [aku, Function.comp_apply, dTs]
noncomputable def cTk (N : d9 g) (theta : aZ)
    (s : ℝ) (x : M) : E₃ :=
  aqK.symm
    ((chartAt E₂ theta) (N.dD x).1, (N.dD x).2 - s)
theorem fmM (N : d9 g) (theta : aZ) (s : ℝ)
    {p : E₃} (hp : p ∈ aL0 N s) :
    cTk N theta s (aku N theta s p) = p := by
  have htarget : aDs p ∈ (chartAt E₂ theta).target := by
    rw [gEV]
    exact Set.mem_univ _
  unfold cTk aku
  rw [Function.comp_apply, bPV N (aw9 theta s p)
    ⟨Set.mem_univ _, hp⟩]
  simp only [aw9, (chartAt E₂ theta).right_inv htarget,
    add_sub_cancel_right]
  change aqK.symm (aqK p) = p
  exact aqK.symm_apply_apply p
theorem fWQ (N : d9 g)
    (theta : aZ) (s : ℝ) {p : E₃} (hp : p ∈ aL0 N s) :
    Ql (𝓡 3) (𝓡 3) ∞ (cTk N theta s)
      (aku N theta s p) := by
  have hN := dEf N (chI N theta s hp)
  have hsource : (N.dD (aku N theta s p)).1 ∈
      (chartAt E₂ theta).source := by
    rw [aku, Function.comp_apply,
      bPV N (aw9 theta s p) ⟨Set.mem_univ _, hp⟩]
    exact (chartAt E₂ theta).map_target (by rw [gEV]; exact Set.mem_univ _)
  have hc := contMDiffAt_of_mem_maximalAtlas (I := 𝓡 2) (n := ∞)
    (IsManifold.chart_mem_maximalAtlas theta) hsource
  have fO : Ql (𝓡 3) (𝓡 2) ∞
      (fun x : M => (chartAt E₂ theta) (N.dD x).1)
      (aku N theta s p) :=
    hc.comp (aku N theta s p) hN.fst
  have kJ : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun x : M => (N.dD x).2 - s)
      (aku N theta s p) := hN.snd.sub contMDiffAt_const
  exact aqK.symm.contDiff.contMDiff.contMDiffAt.comp _
    ((contMDiffAt_prod_module_iff _).mpr ⟨fO, kJ⟩)
theorem chv (N : d9 g)
    (theta : aZ) (s : ℝ) {p : E₃} (hp : p ∈ aL0 N s) :
    (mfderiv (𝓡 3) (𝓡 3) (aku N theta s) p).IsInvertible := by
  have he := (a9g N theta s hp).mdifferentiableAt (by simp)
  have hk := (fWQ N theta s hp).mdifferentiableAt (by simp)
  have hlocal : cTk N theta s ∘ aku N theta s =ᶠ[𝓝 p] id := by
    filter_upwards [(bjo N s).mem_nhds hp] with q hq
    exact fmM N theta s hq
  have hinj := fUF he hk hlocal
  let D : E₃ →L[ℝ] E₃ := mfderiv (𝓡 3) (𝓡 3) (aku N theta s) p
  have hbij : Function.Bijective D := ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) rfl).mp hinj⟩
  exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2), rfl⟩
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
set_option maxHeartbeats 1600000
open Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise
namespace PoincareMT.aEd
section Calculus
variable {α E F G : Type*} [Qg E] [Qn ℝ E]
  [Qg F] [Qn ℝ F]
  [Qg G] [Qn ℝ G]
  {l : Filter α} {f : α → E → F} {f₀ : E → F} {x : E}
private theorem iy7 (r : ℕ) : (r : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤)
theorem jWh (r : ℕ)
    (h : Tendsto (fun i => iteratedFDeriv ℝ (r + 1) (f i) x) l
      (𝓝 (iteratedFDeriv ℝ (r + 1) f₀ x))) :
    Tendsto (fun i => iteratedFDeriv ℝ r (fderiv ℝ (f i)) x) l
      (𝓝 (iteratedFDeriv ℝ r (fderiv ℝ f₀) x)) := by
  have heq (q : E → F) : continuousMultilinearCurryRightEquiv' ℝ r E F
      (iteratedFDeriv ℝ (r + 1) q x) = iteratedFDeriv ℝ r (fderiv ℝ q) x := by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  simpa only [Function.comp_def, heq] using
    (continuousMultilinearCurryRightEquiv' ℝ r E F).continuous.continuousAt.tendsto.comp h
theorem xZD (L : F →L[ℝ] G) (r : ℕ)
    (hf : ∀ i, Qf ℝ ∞ (f i) x) (hf₀ : Qf ℝ ∞ f₀ x)
    (h : Tendsto (fun i => iteratedFDeriv ℝ r (f i) x) l
      (𝓝 (iteratedFDeriv ℝ r f₀ x))) :
    Tendsto (fun i => iteratedFDeriv ℝ r (fun y => L (f i y)) x) l
      (𝓝 (iteratedFDeriv ℝ r (fun y => L (f₀ y)) x)) := by
  have hL : Continuous (fun A : E [×r]→L[ℝ] F => L.compContinuousMultilinearMap A) :=
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin r => E) F G) L).continuous
  simpa only [← L.iteratedFDeriv_comp_left (hf₀) (iy7 r),
    ← L.iteratedFDeriv_comp_left (hf _) (iy7 r), Function.comp_def] using
    hL.continuousAt.tendsto.comp h
theorem pRC {ι : Type*} [Fintype ι]
    {q : E → ι → F} (hq : Qf ℝ ∞ q x) (r : ℕ) :
    iteratedFDeriv ℝ r q x =
      ContinuousMultilinearMap.pi (fun j => iteratedFDeriv ℝ r (fun y => q y j) x) := by
  ext v j
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) j).iteratedFDeriv_comp_left
    hq (iy7 r)
  exact (congrArg (fun A => A v) h).symm
theorem eVL {ι : Type*} [Fintype ι]
    {q : α → E → ι → F} {q₀ : E → ι → F}
    (hq : ∀ i, Qf ℝ ∞ (q i) x) (hq₀ : Qf ℝ ∞ q₀ x)
    (r : ℕ) (h : ∀ j, Tendsto (fun i => iteratedFDeriv ℝ r (fun y => q i y j) x) l
      (𝓝 (iteratedFDeriv ℝ r (fun y => q₀ y j) x))) :
    Tendsto (fun i => iteratedFDeriv ℝ r (q i) x) l
      (𝓝 (iteratedFDeriv ℝ r q₀ x)) := by
  simp_rw [pRC (hq _) r, pRC hq₀ r]
  exact (ContinuousMultilinearMap.piₗᵢ ℝ (fun _ : Fin r => E)).continuous.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr h)
theorem pRD {q : α → E → G} {q₀ : E → G}
    (hf : ∀ i, Qf ℝ ∞ (f i) x) (hf₀ : Qf ℝ ∞ f₀ x)
    (hq : ∀ i, Qf ℝ ∞ (q i) x) (hq₀ : Qf ℝ ∞ q₀ x)
    (r : ℕ)
    (h : Tendsto (fun i => iteratedFDeriv ℝ r (f i) x) l
      (𝓝 (iteratedFDeriv ℝ r f₀ x)))
    (h' : Tendsto (fun i => iteratedFDeriv ℝ r (q i) x) l
      (𝓝 (iteratedFDeriv ℝ r q₀ x))) :
    Tendsto (fun i => iteratedFDeriv ℝ r (fun y => (f i y, q i y)) x) l
      (𝓝 (iteratedFDeriv ℝ r (fun y => (f₀ y, q₀ y)) x)) := by
  simp_rw [iteratedFDeriv_prodMk (hf _) (hq _) (iy7 r),
    iteratedFDeriv_prodMk hf₀ hq₀ (iy7 r)]
  have hp : Continuous (fun p : (E [×r]→L[ℝ] F) × (E [×r]→L[ℝ] G) => p.1.prod p.2) :=
    (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin r => E) F G).continuous
  exact hp.continuousAt.tendsto.comp (h.prodMk_nhds h')
theorem l4s
    (h : Tendsto (fun i => iteratedFDeriv ℝ 0 (f i) x) l
      (𝓝 (iteratedFDeriv ℝ 0 f₀ x))) :
    Tendsto (fun i => f i x) l (𝓝 (f₀ x)) := by
  simpa [Function.comp_def] using (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) F
    (fun a => Fin.elim0 a)).continuous.continuousAt.tendsto.comp h
theorem l4t (v : E) (r : ℕ)
    (hf : ∀ i, Qf ℝ ∞ (f i) x) (hf₀ : Qf ℝ ∞ f₀ x)
    (h : Tendsto (fun i => iteratedFDeriv ℝ (r + 1) (f i) x) l
      (𝓝 (iteratedFDeriv ℝ (r + 1) f₀ x))) :
    Tendsto (fun i => iteratedFDeriv ℝ r (fun y => fderiv ℝ (f i) y v) x) l
      (𝓝 (iteratedFDeriv ℝ r (fun y => fderiv ℝ f₀ y v) x)) :=
  xZD (ContinuousLinearMap.apply ℝ F v) r
    (fun i => (hf i).fderiv_right (by simp)) (hf₀.fderiv_right (by simp))
    (jWh r h)
theorem xZE (Φ : F → G)
    (hf : ∀ i, Qm ℝ ∞ (f i)) (hf₀ : Qm ℝ ∞ f₀)
    (hΦ : ∀ i y, Qf ℝ ∞ Φ (f i y))
    (hΦ₀ : ∀ y, Qf ℝ ∞ Φ (f₀ y))
    (hzero : Tendsto (fun i => f i x) l (𝓝 (f₀ x)))
    (hone : Tendsto (fun i => fderiv ℝ (f i) x) l (𝓝 (fderiv ℝ f₀ x)))
    (htwo : Tendsto (fun i => fderiv ℝ (fderiv ℝ (f i)) x) l
      (𝓝 (fderiv ℝ (fderiv ℝ f₀) x))) :
    Tendsto (fun i => fderiv ℝ (fun y => Φ (f i y)) x) l
      (𝓝 (fderiv ℝ (fun y => Φ (f₀ y)) x)) ∧
    Tendsto (fun i => fderiv ℝ (fderiv ℝ (fun y => Φ (f i y))) x) l
      (𝓝 (fderiv ℝ (fderiv ℝ (fun y => Φ (f₀ y))) x)) := by
  let K : F × (E →L[ℝ] F) → E →L[ℝ] G :=
    fun p => (fderiv ℝ Φ p.1).comp p.2
  have hK (p : F × (E →L[ℝ] F)) (hp : Qf ℝ ∞ Φ p.1) :
      Qf ℝ ∞ K p :=
    ((hp.fderiv_right (by simp)).comp p contDiffAt_fst).clm_comp contDiffAt_snd
  have heq (q : E → F) (hq : Qm ℝ ∞ q)
      (hΦq : ∀ y, Qf ℝ ∞ Φ (q y)) :
      fderiv ℝ (fun y => Φ (q y)) = fun y => K (q y, fderiv ℝ q y) := by
    funext y
    exact fderiv_comp y ((hΦq y).differentiableAt (by simp))
      (hq.differentiable (by simp) y)
  have hpair := hzero.prodMk_nhds hone
  have bIa := (hK (f₀ x, fderiv ℝ f₀ x) (hΦ₀ x)).continuousAt.tendsto.comp hpair
  refine ⟨?_, ?_⟩
  · simpa only [heq _ (hf _) (hΦ _), heq _ hf₀ hΦ₀, Function.comp_def] using bIa
  have xZF : Tendsto
      (fun i => (fderiv ℝ (f i) x).prod (fderiv ℝ (fderiv ℝ (f i)) x)) l
      (𝓝 ((fderiv ℝ f₀ x).prod (fderiv ℝ (fderiv ℝ f₀) x))) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.tendsto.comp
      (hone.prodMk_nhds htwo)
  have hDK : Tendsto (fun i => fderiv ℝ K (f i x, fderiv ℝ (f i) x)) l
      (𝓝 (fderiv ℝ K (f₀ x, fderiv ℝ f₀ x))) :=
    ((hK _ (hΦ₀ x)).fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp hpair
  have kJ (q : E → F) (hq : Qm ℝ ∞ q)
      (hΦq : ∀ y, Qf ℝ ∞ Φ (q y)) :
      fderiv ℝ (fderiv ℝ (fun y => Φ (q y))) x =
        (fderiv ℝ K (q x, fderiv ℝ q x)).comp
          ((fderiv ℝ q x).prod (fderiv ℝ (fderiv ℝ q) x)) := by
    rw [heq q hq hΦq]
    have hd : Qi ℝ (fun y => (q y, fderiv ℝ q y)) x :=
      (hq.contDiffAt.differentiableAt (by simp)).prodMk
        ((hq.contDiffAt.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    have hc := fderiv_comp x ((hK _ (hΦq x)).differentiableAt (by simp)) hd
    simp only [Function.comp_def] at hc
    rw [hc]
    rw [DifferentiableAt.fderiv_prodMk (hq.contDiffAt.differentiableAt (by simp))
      ((hq.contDiffAt.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))]
  simp_rw [kJ _ (hf _) (hΦ _), kJ _ hf₀ hΦ₀]
  exact (continuous_fst.clm_comp continuous_snd).continuousAt.tendsto.comp
    (hDK.prodMk_nhds xZF)
end Calculus
open anS
variable {n : ℕ}
theorem l4u
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (b : Module.Basis (Fin n) ℝ (Qa ℝ (Fin n))) :
    Qm ℝ ∞ (dFx g b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hv (i j : Fin n) : Qf ℝ ∞
      (fun y => g.inner y (b i) (b j)) x :=
    ((g.afL x).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have fO (a i j : Fin n) : Qf ℝ ∞
      (fun y => fderiv ℝ (fun z => g.inner z (b i) (b j)) y (b a)) x :=
    ((hv i j).fderiv_right (by simp)).clm_apply contDiffAt_const
  exact (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => hv i j).prodMk
    ((contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      fO a i j).prodMk (contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun c =>
        contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
          ((fO c i j).fderiv_right (by simp)).clm_apply contDiffAt_const))
theorem xZG
    {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (b : Module.Basis (Fin n) ℝ (Qa ℝ (Fin n)))
    (x : Qa ℝ (Fin n))
    (qO : ∀ r : ℕ, r ≤ 4 → ∀ a c : Fin n,
      Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (aa1 i).inner y (b a) (b c)) x) l
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x)))
    (r : ℕ) (hr : r ≤ 2) :
    Tendsto (fun i => iteratedFDeriv ℝ r (dFx (aa1 i) b) x) l
      (𝓝 (iteratedFDeriv ℝ r (dFx g b) x)) := by
  have hV (g' : RiemannianMetric n (Qa ℝ (Fin n))) :=
    (l4u g' b).contDiffAt (x := x)
  have hs (g' : RiemannianMetric n (Qa ℝ (Fin n))) (a c : Fin n) :
      Qf ℝ ∞ (fun y => g'.inner y (b a) (b c)) x :=
    ((g'.afL x).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hf (g' : RiemannianMetric n (Qa ℝ (Fin n))) (d a c : Fin n) :
      Qf ℝ ∞ (fun y => fderiv ℝ (fun z => g'.inner z (b a) (b c)) y (b d)) x :=
    ((hs g' a c).fderiv_right (by simp)).clm_apply contDiffAt_const
  change Tendsto (fun i => iteratedFDeriv ℝ r
    (fun y => ((dFx (aa1 i) b y).1,
      (dFx (aa1 i) b y).2)) x) l
      (𝓝 (iteratedFDeriv ℝ r (fun y =>
        ((dFx g b y).1, (dFx g b y).2)) x))
  apply pRD (fun i => (hV (aa1 i)).fst) (hV g).fst
    (fun i => (hV (aa1 i)).snd) (hV g).snd r
  · apply eVL (fun i => (hV (aa1 i)).fst) (hV g).fst r
    intro a
    apply eVL
      (fun i => (contDiffAt_pi.mp (hV (aa1 i)).fst) a)
      ((contDiffAt_pi.mp (hV g).fst) a) r
    intro c
    exact qO r (by omega) a c
  · apply pRD (fun i => (hV (aa1 i)).snd.fst) (hV g).snd.fst
      (fun i => (hV (aa1 i)).snd.snd) (hV g).snd.snd r
    · apply eVL (fun i => (hV (aa1 i)).snd.fst) (hV g).snd.fst r
      intro d
      apply eVL
        (fun i => (contDiffAt_pi.mp (hV (aa1 i)).snd.fst) d)
        ((contDiffAt_pi.mp (hV g).snd.fst) d) r
      intro a
      apply eVL
        (fun i => (contDiffAt_pi.mp ((contDiffAt_pi.mp (hV (aa1 i)).snd.fst) d)) a)
        ((contDiffAt_pi.mp ((contDiffAt_pi.mp (hV g).snd.fst) d)) a) r
      intro c
      exact l4t (b d) r (fun i => hs (aa1 i) a c) (hs g a c)
        (qO (r + 1) (by omega) a c)
    · apply eVL (fun i => (hV (aa1 i)).snd.snd) (hV g).snd.snd r
      intro d
      apply eVL
        (fun i => (contDiffAt_pi.mp (hV (aa1 i)).snd.snd) d)
        ((contDiffAt_pi.mp (hV g).snd.snd) d) r
      intro e
      apply eVL
        (fun i => (contDiffAt_pi.mp ((contDiffAt_pi.mp (hV (aa1 i)).snd.snd) d)) e)
        ((contDiffAt_pi.mp ((contDiffAt_pi.mp (hV g).snd.snd) d)) e) r
      intro a
      apply eVL
        (fun i => (contDiffAt_pi.mp (contDiffAt_pi.mp
          ((contDiffAt_pi.mp (hV (aa1 i)).snd.snd) d) e)) a)
        ((contDiffAt_pi.mp (contDiffAt_pi.mp
          ((contDiffAt_pi.mp (hV g).snd.snd) d) e)) a) r
      intro c
      exact l4t (b d) r (fun i => hf (aa1 i) e a c) (hf g e a c)
        (l4t (b e) (r + 1) (fun i => hs (aa1 i) a c) (hs g a c)
          (qO (r + 1 + 1) (by omega) a c))
theorem xZv
    {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ i, aO (aa1 i)) (D : aO g)
    (b : Module.Basis (Fin n) ℝ (Qa ℝ (Fin n)))
    (x : Qa ℝ (Fin n))
    (qO : ∀ r : ℕ, r ≤ 4 → ∀ a c : Fin n,
      Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (aa1 i).inner y (b a) (b c)) x) l
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x))) :
    Tendsto (fun i => fderiv ℝ (aiq i).aF x) l
      (𝓝 (fderiv ℝ D.aF x)) ∧
    Tendsto (fun i => fderiv ℝ (fderiv ℝ (aiq i).aF) x) l
      (𝓝 (fderiv ℝ (fderiv ℝ D.aF) x)) := by
  have h := xZG b x qO
  have hzero := l4s (h 0 (by omega))
  have hone := l4s (jWh 0 (h 1 (by omega)))
  have htwo := l4s
    (jWh 0 (jWh 1 (h 2 (by omega))))
  have hΦ (g' : RiemannianMetric n (Qa ℝ (Fin n))) (y : Qa ℝ (Fin n)) :
      Qf ℝ ∞ fY9 (dFx g' b y) :=
    xZz _ (ne_of_gt (xZA g' b y).det_pos)
  have heq (g' : RiemannianMetric n (Qa ℝ (Fin n))) (D' : aO g') :
      D'.aF = fun y => fY9 (dFx g' b y) :=
    funext (xZB D' b)
  simpa only [← heq _ (aiq _), ← heq _ D] using
    xZE fY9
      (fun i => l4u (aa1 i) b) (l4u g b)
      (fun i => hΦ (aa1 i)) (hΦ g) hzero hone htwo
end PoincareMT.aEd
end
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
def gFV : Set E₃ :=
  Metric.ball 0 6 ∩ {x : E₃ | x 2 ∈ Ioo (3 : ℝ) 5}
theorem wUX : IsOpen gFV :=
  Metric.isOpen_ball.inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 2 : E₃ →L[ℝ] ℝ).continuous)
variable {g : RiemannianMetric 3 cZ} (e : ahQ g)
private theorem wUY (q : ℕ → aZ) :
    ∀ m : ℕ, ∃ C : ℝ, ∀ i x, x ∈ gFV →
      ‖iteratedFDeriv ℝ m (bJu e (q i)) x‖ ≤ C := by
  let A : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ := btP 2
  let B : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ := g.jd
  have hA : Qm ℝ ∞ A :=
    pu6.comp (contDiff_const.prodMk contDiff_id)
  have hB : Qm ℝ ∞ B := contDiff_iff_contDiffAt.mpr g.afL
  have abC := dT9 e (a := 3) (b := 5) (by norm_num)
  obtain ⟨R, hR⟩ := abC.isBounded.exists_norm_le
  let V : Set E₃ := Metric.ball 0 (R + 1)
  have hmap : ∀ i, MapsTo (bJu e (q i)) gFV V := by
    intro i x hx
    have hs : bJu e (q i) x ∈ bo5 e 3 5 :=
      ⟨b6N (q i) x, ⟨mem_univ _, hx.2.1.le, hx.2.2.le⟩, rfl⟩
    simpa only [V, Metric.mem_ball, dist_zero_right] using
      (hR _ hs).trans_lt (lt_add_one R)
  obtain ⟨aA, haA, bK8⟩ := bVW
    (isCompact_closedBall (0 : E₃) 6) hA.continuous.continuousOn
    (fun x _ v hv => lMZ (by norm_num) x v hv)
  obtain ⟨aB, haB, bp7⟩ := bVW
    (isCompact_closedBall (0 : E₃) (R + 1)) hB.continuous.continuousOn
    (fun x _ v hv => g.pos x v hv)
  have hpos : 0 < min aA aB := lt_min haA haB
  have hf : ∀ i, Qd ℝ ∞ (bJu e (q i)) gFV := by
    intro i x hx
    have hs : Qf ℝ ∞ (bJu e (q i)) x :=
      contMDiffAt_iff_contDiffAt.mp
        (lO6 e (q i) (by have := hx.2.1; linarith))
    exact hs.contDiffWithinAt
  apply aF4.jfY
    (A := fun _ => A) (B := fun _ => B)
    (f := fun i => bJu e (q i))
    wUX Metric.isOpen_ball Metric.isBounded_ball
    (fun _ => hA.contDiffOn) (fun _ => hB.contDiffOn) hf
    (fun _ x _ u v => by
      simp only [A, ewc]
      ring)
    (fun _ x _ u v => g.symm x u v) hpos
    (fun _ x hx v => (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (bK8 x (Metric.ball_subset_closedBall hx.1) v))
    (fun _ x hx v => (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (bp7 x (Metric.ball_subset_closedBall hx) v))
    ?_ hmap ?_
  · intro m
    obtain ⟨CA, hCA⟩ := (isCompact_closedBall (0 : E₃) 6).exists_bound_of_continuousOn
      ((hA.continuous_iteratedFDeriv (m := m) (by exact_mod_cast le_top)).continuousOn)
    obtain ⟨CB, hCB⟩ := (isCompact_closedBall (0 : E₃) (R + 1)).exists_bound_of_continuousOn
      ((hB.continuous_iteratedFDeriv (m := m) (by exact_mod_cast le_top)).continuousOn)
    exact ⟨max CA CB,
      fun _ x hx => (hCA x (Metric.ball_subset_closedBall hx.1)).trans (le_max_left _ _),
      fun _ x hx => (hCB x (Metric.ball_subset_closedBall hx)).trans (le_max_right _ _)⟩
  · intro i x hx u v
    have h := jP3 e (q i) 0
      (by have := hx.2.1; linarith : 2 < x 2) u v
    rw [pu7, mfderiv_eq_fderiv] at h
    norm_num [bTV] at h
    convert! h using 1
theorem wUZ (m : ℕ) :
    ∃ C : ℝ, ∀ (q : aZ) x, x ∈ gFV →
      ‖iteratedFDeriv ℝ m (bJu e q) x‖ ≤ C := by
  classical
  by_contra! h
  choose q x hx abo using fun n : ℕ => h (n : ℝ)
  obtain ⟨C, hC⟩ := wUY e q m
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact (not_lt_of_ge (hC n (x n) (hx n))) (hn.trans (abo n))
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ} (e : ahQ g)
noncomputable def ebG (t : ℝ) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    RiemannianMetric 3 (aoG e) := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  exact (cJF e t).atF
    (Subtype.val : aoG e → cZ)
    (Poincare.bHw (𝓡 3) (aoG e)
      (aj6 e) ∞)
theorem gFW :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∀ (t : ℝ) (x : aoG e) (u v : cZ),
      (ebG e t).inner x u v =
        bJt e (bTV t) x u v := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  intro t x u v
  change (cJF e t).inner x
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : aoG e → cZ) x u)
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : aoG e → cZ) x v) = _
  rw [eT1 (aj6 e)]
  rfl
theorem wVN :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    RiemannianMetric.ahF (ebG e) (Ico 0 1) := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  exact (wVe e).atF
    (Subtype.val : aoG e → cZ)
    (Poincare.bHw (𝓡 3) (aoG e)
      (aj6 e) ∞)
theorem wVO :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∀ (t : ℝ) (D : aO (ebG e t))
      (x : aoG e) (u v : cZ),
      D.e4 x u v = (g.inner x u v -
        fderiv ℝ (ax0 e) x u * fderiv ℝ (ax0 e) x v) / 2 := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  intro t D x u v
  let DA := (cJF e t).a6k
  have hi := Poincare.bHw (𝓡 3) (aoG e)
    (aj6 e) ∞
  have hr := D.bgB DA isOpen_univ hi.contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x) u v
  rw [eT1 (aj6 e)] at hr
  change D.e4 x u v = DA.e4 (x : cZ) u v at hr
  rw [hr]
  obtain ⟨z, hz, hx⟩ := x.property
  have hh : 2 < z.2 := by have h := hz.2.1; linarith
  exact (congrArg (fun p : cZ => DA.e4 p u v =
    (g.inner p u v - fderiv ℝ (ax0 e) p u *
      fderiv ℝ (ax0 e) p v) / 2) hx).mp
        (wVP e t DA hh u v)
theorem wVQ :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∀ (t : ℝ), t ∈ Ico 0 1 → ∀ (x : aoG e) (u v : cZ),
      HasDerivWithinAt (fun s => (ebG e s).inner x u v)
        (-g.inner x u v + fderiv ℝ (ax0 e) x u * fderiv ℝ (ax0 e) x v)
          (Ico 0 1) t := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  intro t ht x u v
  let a : ℝ := g.inner x u v
  let b : ℝ := fderiv ℝ (ax0 e) x u * fderiv ℝ (ax0 e) x v
  have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const a).add
    ((hasDerivAt_id t).mul_const b)
  have hh : HasDerivWithinAt (fun s : ℝ => (1 - s) * a + s * b) (-a + b) (Ico 0 1) t := by
    convert! h.hasDerivWithinAt using 1
    ring
  apply hh.congr_of_mem _ ht
  intro s hs
  rw [gFW, bTV, if_pos hs, fl0]
noncomputable def ebF :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    bY 3 (aoG e) (Ico 0 1) := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  exact {
    metric := ebG e
    connection := fun t => RiemannianMetric.jkE
      (aoG e) (aj6 e) (ebG e t)
    interval := ordConnected_Ico
    nontrivial := ⟨0, by norm_num, 1 / 2, by norm_num, by norm_num⟩
    smooth := wVN e
    equation := fun t ht x u v => by
      rw [wVO]
      convert! wVQ e t ht x u v using 1
      ring }
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
  [T3Space M] [Qp M] [Qv M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
noncomputable def wOb
    (R : asF F.metric I)
    (p : (aza R).point) (scale duration : ℝ) (jg : 0 < scale)
    (iri : ∀ s ∈ Icc (-duration) 0, p.1 + s / scale ∈ I.domain) :
    flG (aza R) p scale duration := by
  let K : Set ℝ := {s | p.1 + s / scale ∈ I.domain}
  have hzero : 0 ∈ K := by
    simpa only [K, mem_ofPred_eq, zero_div, add_zero] using bPX R p
  refine {
    dEo := K
    jO7 := hzero
    lM4 := ?_
    embedding := jO6 R p scale jg K {p.2} (fun _ hs => hs)
    aL2 := lM2 R p scale jg K {p.2}
      (fun _ hs => hs) hzero p.2
    irj := iri
    maximal := ?_
  }
  · exact I.ordConnected.preimage_mono
      (fun _ _ hab => add_le_add le_rfl (div_le_div_of_nonneg_right hab jg.le))
  · intro K' e' _ hsub _
    apply Subset.antisymm _ hsub
    intro s hs
    exact bPX R (e'.aaF s hs p.2)
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
  [T3Space M] [Qp M] [Qv M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
variable {C : l5.{u}} {origin scale : ℝ}
  {K : Set ℝ} {U : Set C.carrier}
noncomputable def iru
    (e : abI (G) C origin scale K U) (hU : IsOpen U)
    (s : ℝ) (hs : s ∈ K) (ht : origin + s / scale ∈ I.domain) :
    Qr C.carrier M := by
  let f := R.product.ag2 ⟨origin + s / scale, ht⟩
  let b : C.carrier → M := f.symm ∘ e.forward s hs
  have htarget : ∀ y ∈ b '' U, f y ∈ e.forward s hs '' U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (f.apply_symm_apply _).symm⟩
  have hsmooth : Qe (𝓡 3) (𝓡 3) ∞ b U :=
    f.symm.contMDiff.comp_contMDiffOn (e.aa6 s hs)
  have cGy : Qe (𝓡 3) (𝓡 3) ∞ (e.inverse s hs ∘ f) (b '' U) :=
    (e.yF s hs).comp f.contMDiff.contMDiffOn htarget
  refine {
    toFun := b
    invFun := e.inverse s hs ∘ f
    source := U
    target := b '' U
    map_source' := fun x hx => mem_image_of_mem b hx
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    open_source := hU
    open_target := ?_
    continuousOn_toFun := hsmooth.continuousOn
    continuousOn_invFun := cGy.continuousOn
  }
  · rintro _ ⟨x, hx, rfl⟩
    simpa only [Function.comp_apply, b, f.apply_symm_apply, e.tA s hs hx] using hx
  · intro x hx
    simpa only [Function.comp_apply, b, f.apply_symm_apply] using e.tA s hs hx
  · intro y hy
    change f.symm (e.forward s hs (e.inverse s hs (f y))) = y
    rw [e.z7 s hs (htarget y hy), f.symm_apply_apply]
  · have hopen := f.symm.toHomeomorph.isOpenMap _ (e.irl hU hU (Subset.refl U) hs)
    have himage : f.symm.toHomeomorph '' (e.forward s hs '' U) = b '' U := by
      rw [image_image]
      rfl
    rwa [himage] at hopen
theorem wOZ
    (e : abI (G) C origin scale K U) (hU : IsOpen U)
    (s : ℝ) (hs : s ∈ K) (ht : origin + s / scale ∈ I.domain) (x : C.carrier) :
    iru R e hU s hs ht x =
      dpW R e s hs x :=
  lM3 R ⟨origin + s / scale, ht⟩ (e.forward s hs x)
theorem psn
    (e : abI (G) C origin scale K U) (hU : IsOpen U)
    (s : ℝ) (hs : s ∈ K) (ht : origin + s / scale ∈ I.domain) :
    let a := iru R e hU s hs ht
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ a a.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ a.symm a.target := by
  let f := R.product.ag2 ⟨origin + s / scale, ht⟩
  constructor
  · exact f.symm.contMDiff.comp_contMDiffOn (e.aa6 s hs)
  · apply (e.yF s hs).comp f.contMDiff.contMDiffOn
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (f.apply_symm_apply _).symm⟩
end PoincareMT.nD
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aF4
variable {E : Type*} [Qg E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem psg (n : ℕ) {a K : ℝ}
    (ha : 0 < a) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A B : E → E →L[ℝ] E →L[ℝ] ℝ)
      (f : E → E) (U V : Set E) (x : E),
      IsOpen U → IsOpen V → x ∈ U →
      Qd ℝ ∞ A U → Qd ℝ ∞ B V → Qd ℝ ∞ f U →
      (∀ y ∈ U, (A y).IsInvertible) → (∀ y ∈ V, (B y).IsInvertible) →
      (∀ y ∈ V, ∀ v w, B y v w = B y w v) → MapsTo f U V →
      (∀ y ∈ U, ∀ v w,
        A y v w = B (f y) (fderiv ℝ f y v) (fderiv ℝ f y w)) →
      ‖f x‖ ≤ K →
      (∀ j ≤ n + 1, ‖iteratedFDeriv ℝ j A x‖ ≤ K) →
      (∀ j ≤ n + 1, ‖iteratedFDeriv ℝ j B (f x)‖ ≤ K) →
      (∀ v, a * ‖v‖ ^ 2 ≤ A x v v) →
      (∀ v, a * ‖v‖ ^ 2 ≤ B (f x) v v) →
      ∀ j ≤ n + 2, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  obtain ⟨G, hG, hGb⟩ := wON (E := E) n ha hK
  let K1 := max K (max G (Real.sqrt (K / a)))
  have hK1 : 1 ≤ K1 := hK.trans (le_max_left _ _)
  obtain ⟨C, hC, hCb⟩ := wOO
    (E := E) (F := E) n hK1
  refine ⟨C, hC, ?_⟩
  intro A B f U V x hU hV hx hA hB hf hAi hBi hsymm hmap d7
    hzero hAj hBj bK8 bp7
  have hA0 := hA.contDiffAt (hU.mem_nhds hx)
  have hB0 := hB.contDiffAt (hV.mem_nhds (hmap hx))
  have hf0 := hf.contDiffAt (hU.mem_nhds hx)
  have fO : ‖fderiv ℝ f x‖ ≤ Real.sqrt (K / a) := by
    apply gn5 (A x) (B (f x)) (fderiv ℝ f x)
      ha (zero_le_one.trans hK) (fun v => ?_) bp7
      (fun v w => (d7 x hx v w).symm)
    have hnorm : ‖A x‖ ≤ K := by
      simpa only [norm_iteratedFDeriv_zero] using hAj 0 (Nat.zero_le _)
    calc
      A x v v ≤ ‖A x v v‖ := le_abs_self _
      _ ≤ ‖A x‖ * (‖v‖ * ‖v‖) := by
        simpa only [mul_assoc] using (A x).le_opNorm₂ v v
      _ ≤ K * (‖v‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_right hnorm (by positivity)
      _ = K * ‖v‖ ^ 2 := by rw [pow_two]
  have hΓA := abq.aOg hA0 (hAi x hx)
  have hΓB := abq.aOg
    hB0 (hBi (f x) (hmap hx))
  have hH : ∀ᶠ y in 𝓝 x, ∀ v w,
      fderiv ℝ (fderiv ℝ f) y v w =
        fderiv ℝ f y (abq.aaZ A y v w) -
          abq.aaZ B (f y)
            (fderiv ℝ f y v) (fderiv ℝ f y w) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    intro v w
    have he := kOg hU hV hA hB
      hAi hBi hsymm hf hmap
      (fun z hz => faU (hAi z hz) (d7 z hz))
      d7 hy
    simpa only [nZl] using congrArg (fun L => L v w) he
  apply hCb f (abq.aaZ A)
    (abq.aaZ B) x hf0 hΓA hΓB hH
    (hzero.trans (le_max_left _ _))
    (fO.trans ((le_max_right _ _).trans (le_max_right _ _)))
  · intro j hj
    exact (hGb A x hA0 hAj bK8 j hj).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · intro j hj
    exact (hGb B (f x) hB0 hBj bp7 j hj).trans
      ((le_max_left _ _).trans (le_max_right _ _))
end PoincareMT.aF4
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
  [T3Space M] [Qp M] [Qv M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
variable {C : l5.{u}} {origin scale : ℝ}
  {K : Set ℝ} {U : Set C.carrier}
noncomputable def flI
    (e : abI (G) C origin scale K U)
    (base : C.carrier) (hzero : 0 ∈ K) (V : Set C.carrier)
    (K' : Set ℝ) (hK' : K' ⊆ K) :
    abI (G) ((G).slice (origin + 0 / scale))
      (origin + 0 / scale) scale K' (e.forward 0 hzero '' V) :=
  jO6 R (e.aaF 0 hzero base) scale e.iO K'
    (e.forward 0 hzero '' V) (by
      intro s hs
      change (origin + 0 / scale) + s / scale ∈ I.domain
      have h := bPX R (e.aaF s (hK' hs) base)
      change origin + s / scale ∈ I.domain at h
      simpa only [zero_div, add_zero] using h)
theorem psa
    (e : abI (G) C origin scale K U)
    (base : C.carrier) (hzero : 0 ∈ K) (V : Set C.carrier)
    (K' : Set ℝ) (hK' : K' ⊆ K) (hzero' : 0 ∈ K')
    (x : ((G).slice (origin + 0 / scale)).carrier) :
    (flI R e base hzero V K' hK').aaF 0 hzero' x =
      (⟨origin + 0 / scale, x⟩ : (G).point) := by
  unfold flI
  exact lM2 R (e.aaF 0 hzero base)
    scale e.iO K' (e.forward 0 hzero '' V) _ hzero' x
theorem wOu
    (e : abI (G) C origin scale K U)
    (base : C.carrier) (hzero : 0 ∈ K) (V : Set C.carrier)
    (K' : Set ℝ) (hK' : K' ⊆ K) (hzero' : 0 ∈ K') :
    dpW R
      (flI R e base hzero V K' hK') 0 hzero' ∘
        e.forward 0 hzero = dpW R e 0 hzero := by
  funext x
  simp only [dpW, Function.comp_apply]
  rw [psa]
  rfl
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
  [T3Space M] [Qp M] [Qv M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
variable {J : Set ℝ} {L : akC.{u} J}
  {origin scale : ℝ} {K : Set ℝ} {U : Set L.rS.carrier}
theorem ps3
    (e : abI (G) L.rS origin scale K U)
    (hU : IsOpen U) (hK : IsPreconnected K) {s0 : ℝ} (hs0 : s0 ∈ K)
    (q : L.rS.carrier) (a b : Fin 3) :
    Qd ℝ ∞ (azQ e q a b)
      (K ×ˢ ((extChartAt (𝓡 3) q).target ∩ (extChartAt (𝓡 3) q).symm ⁻¹' U)) := by
  let c := extChartAt (𝓡 3) q
  let W := c.target ∩ c.symm ⁻¹' U
  let f := dpW R e s0 hs0
  let φ : Qa ℝ (Fin 3) → M := f ∘ c.symm
  have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) hU
  have hf {x : L.rS.carrier} (hx : x ∈ U) :
      Ql (𝓡 3) (𝓡 3) ∞ f x :=
    (lM9 R e hs0 x hx).contMDiffAt
      (hU.mem_nhds hx)
  have hc {y : Qa ℝ (Fin 3)} (hy : y ∈ c.target) :
      Ql (𝓡 3) (𝓡 3) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hφ : Qe (𝓡 3) (𝓡 3) ∞ φ W :=
    fun y hy => ((hf hy.2).comp y (hc hy.1)).contMDiffWithinAt
  have lB : MapsTo (fun s : ℝ => origin + s / scale) K I.domain :=
    fun s hs => bPX (I := I) (F := F) R (e.aaF s hs q)
  have hτ : Qm ℝ ∞ (fun s : ℝ => origin + s / scale) :=
    contDiff_const.add (contDiff_id.div_const scale)
  have hcoeff := (contDiffOn_const (c := scale)).mul
    (F.lNC hW hφ hτ lB
    (EuclideanSpace.basisFun (Fin 3) ℝ a)
    (EuclideanSpace.basisFun (Fin 3) ℝ b))
  apply hcoeff.congr
  intro p hp
  simp only [azQ, dif_pos hp.1]
  rw [lNa R e hU hK hs0 hp.1 hp.2.2]
  have hd := mfderiv_comp p.2 ((hf hp.2.2).mdifferentiableAt (by simp))
    ((hc hp.2.1).mdifferentiableAt (by simp))
  change _ = scale * (F.metric (origin + p.1 / scale)).inner (φ p.2)
      (mfderiv (𝓡 3) (𝓡 3) φ p.2 (EuclideanSpace.basisFun (Fin 3) ℝ a))
      (mfderiv (𝓡 3) (𝓡 3) φ p.2 (EuclideanSpace.basisFun (Fin 3) ℝ b))
  rw [hd]
  rfl
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  [T3Space M] [ConnectedSpace M] [SecondCountableTopology M]
  [Qp M] [Qv M]
  {I : mO} {F : bY n M I.domain}
noncomputable def itm
    (R : asF F.metric I)
    (asq : a0G R.aIM)
    {T : ℝ} (hT : T ∈ I.domain) (aUx : ℝ) :
    ctB (aY6 R asq) M I
      R.product.amx R.product.aGg F T aUx where
  ahN := by rw [R.product.dQ4]; exact fun _ _ => rfl
  point_map := bld R.product
  cIc := jQH R.product
  ido := (fV9 R.product).continuous.continuousOn
  bqN := fun _ _ _ _ p _ => w1n R asq hT p
  esP := fun _ _ _ _ p _ => congrArg (bld R.product) p.aTy
  dRb := fun _ _ _ _ p _ => congrArg (bld R.product) p.aQy
  fgp := fun _ _ _ _ _ _ _ _ => rfl
  gxr := by
    intro a b x y p _ s hs
    rw [R.product.bIM]
    apply Prod.ext
    · exact Subtype.ext (p.ay6 s hs).symm
    · exact fWa R.product (p.curve s)
  idp := by
    intro a b q
    refine ⟨lQW R asq q, ?_⟩
    intro s hs
    apply congrArg R.product.amx.tol9
    apply Prod.ext
    · exact Subtype.ext ((R.product.oZ.interval I).cgb
        (q.agF s hs)).symm
    · rfl
  eOW := by
    intro a b x y _ _ p s _
    rw [cIe]
    exact mem_univ (p.curve s)
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {I : mO} {F : bY n M I.domain}
theorem gGe {T tau : ℝ} (q : adA F T 0 tau)
    {s : ℝ} (hs : s ∈ abF 0 tau) : T - s ^ 2 ∈ I.domain := by
  have hs0 : 0 ≤ s := by simpa only [abF, Real.sqrt_zero] using hs.1
  have hsq := (sq_le_sq₀ hs0 (Real.sqrt_nonneg tau)).mpr hs.2
  rw [Real.sq_sqrt q.ordered.le] at hsq
  exact q.agF (s ^ 2) ⟨sq_nonneg s, hsq⟩
set_option backward.isDefEq.respectTransparency false in
noncomputable def lQV
    (R : asF F.metric I)
    (asq : a0G R.aIM)
    {T tau : ℝ} (q : adA F T 0 tau) (A : a1F q) :
    agU (aY6 R asq) (lQW R asq q) where
  curve := cS6 R.product.amx T A.curve
  domain := abF 0 tau
  adn := Subset.rfl
  smooth := wR3 R.product.amx T
    (fun _ hs => gGe q hs) (A.smooth.mono A.adn)
  agrees := by
    intro s hs
    change R.product.amx.tol9
      ((R.product.oZ.interval I).aD4 (T - s ^ 2), A.curve s) =
      R.product.amx.tol9
        ((R.product.oZ.interval I).aD4 (T - s ^ 2), q.curve (s ^ 2))
    rw [A.agrees s hs]
  ay6 := fun _ hs => wR2 R.product.amx T A.curve
    (gGe q hs)
  zP := gFL R.product.amx
    R.product.aGg T A.curve
  doh := by
    intro s hs
    have hcast (z w : R.product.e9.Point) (h : z = w)
        (v : R.product.e9.Horizontal w) :
        ((h.symm ▸ v) : R.product.e9.Horizontal z).val = v.val := by
      cases h
      rfl
    apply Subtype.ext
    rw [hcast]
    · change (R.product.aGg.abS
        ((R.product.oZ.interval I).aD4 (T - s ^ 2)) (A.curve s)
        (jV A.curve s)).val =
        ((2 * s) • R.product.aGg.abS
          ((R.product.oZ.interval I).aD4 (T - s ^ 2)) (q.curve (s ^ 2))
          (jV q.curve (s ^ 2))).val
      rw [PoincareMT.M08.lO5 A hs, map_smul,
        A.agrees s ⟨hs.1.le, hs.2.le⟩]
    · change R.product.amx.tol9
        ((R.product.oZ.interval I).aD4 (T - s ^ 2), A.curve s) =
        R.product.amx.tol9
          ((R.product.oZ.interval I).aD4 (T - s ^ 2), q.curve (s ^ 2))
      rw [A.agrees s ⟨hs.1.le, hs.2.le⟩]
  a5B := by
    intro s hs
    have hK : Qy ℝ (abF 0 tau) := by
      simpa only [abF, Real.sqrt_zero] using
        (uniqueDiffOn_Icc (Real.sqrt_pos.mpr q.ordered))
    exact pt1 R.product.amx R.product.aGg T
      (fun _ hr => gGe q hr) hs (hK s hs)
      ((A.smooth.contMDiffAt (A.acq.mem_nhds (A.adn hs))).mdifferentiableAt
        (by simp))
end PoincareMT.nD
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace Poincare.aCt.Conjugate
open PoincareMT.aRH
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
theorem obR
    (g : PoincareMT.RiemannianMetric n M) {N : ℕ} (τ : ℕ → ℝ)
    (α : ℕ → M) (u : ℕ → ℝ × ℝ → Qa ℝ (Fin n)) (p : ℕ → M)
    {s C : ℝ} (hC : 0 < C)
    (hτ : ∀ i < N, τ i ≤ τ (i + 1))
    (hu : ∀ i < N, Qm ℝ 3 (u i))
    (hmem : ∀ i < N, ∀ t ∈ Icc (τ i) (τ (i + 1)),
      u i (s, t) ∈ (extChartAt (𝓡 n) (α i)).target)
    (hleft : ∀ i < N, (extChartAt (𝓡 n) (α i)).symm (u i (s, τ i)) = p i)
    (hright : ∀ i < N,
      (extChartAt (𝓡 n) (α i)).symm (u i (s, τ (i + 1))) = p (i + 1))
    (hmin : ENNReal.ofReal ((τ N - τ 0) * C) ≤ g.edist (p 0) (p N)) :
    (1 / 2 : ℝ) * (τ N - τ 0) * C ^ 2 ≤ ∑ i ∈ Finset.range N,
      ∫ t in (τ i)..(τ (i + 1)), a6t
        (g.c7 (extChartAt (𝓡 n) (α i)).symm) (u i) (0, 1) (s, t) := by
  let γ : ℕ → ℝ → M := fun i => (extChartAt (𝓡 n) (α i)).symm ∘ (fun t => u i (s, t))
  have hus (i : ℕ) (hi : i < N) : Qm ℝ 3 (fun t => u i (s, t)) :=
    (hu i hi).comp (contDiff_const.prodMk contDiff_id)
  have hf (i : ℕ) (hi : i < N) (t : ℝ) (ht : t ∈ Icc (τ i) (τ (i + 1))) :
      Ql (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) (α i)).symm (u i (s, t)) :=
    (contMDiffOn_extChartAt_symm (α i)).contMDiffAt
      ((isOpen_extChartAt_target (α i)).mem_nhds (hmem i hi t ht))
  have hγ (i : ℕ) (hi : i < N) :
      Qe 𝓘(ℝ, ℝ) (𝓡 n) 1 (γ i) (Icc (τ i) (τ (i + 1))) := by
    intro t ht
    exact (((hf i hi t ht).of_le (by simp)).comp t
      (((hus i hi).of_le (by norm_num)).contDiffAt.contMDiffAt)).contMDiffWithinAt
  have hc (i : ℕ) (hi : i < N) : Qu (fun t =>
      g.cV (γ i t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (γ i) t 1))
        (Icc (τ i) (τ (i + 1))) :=
    g.obO (α i)
      (fun _ _ => ((hus i hi).of_le (by norm_num)).contDiffAt) (hmem i hi)
  have hd (i : ℕ) (hi : i < N) (t : ℝ) (ht : t ∈ Icc (τ i) (τ (i + 1))) :
      (g.cV (γ i t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (γ i) t 1)) ^ 2 =
        2 * a6t (g.c7 (extChartAt (𝓡 n) (α i)).symm)
          (u i) (0, 1) (s, t) := by
    refine (g.twe
      ((hf i hi t ht).mdifferentiableAt (by simp))
      ((hus i hi).differentiable (by norm_num) t)).trans ?_
    have hv : deriv (fun t => u i (s, t)) t = fderiv ℝ (u i) (s, t) (0, 1) :=
      (((hu i hi).differentiable (by norm_num) (s, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv
    rw [hv, a6t]
    ring_nf
    rfl
  have h := twf g τ γ p hC hτ hγ hc hleft hright hmin
  have heq : (∑ i ∈ Finset.range N, ∫ t in (τ i)..(τ (i + 1)),
      (g.cV (γ i t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (γ i) t 1)) ^ 2) =
        2 * (∑ i ∈ Finset.range N, ∫ t in (τ i)..(τ (i + 1)), a6t
          (g.c7 (extChartAt (𝓡 n) (α i)).symm) (u i) (0, 1) (s, t)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    exact hd i (Finset.mem_range.mp hi) t
      (by simpa only [uIcc_of_le (hτ i (Finset.mem_range.mp hi))] using ht)
  rw [heq] at h
  linarith
theorem obn
    (g : PoincareMT.RiemannianMetric n M) {N : ℕ} (τ : ℕ → ℝ)
    (α : ℕ → M) (u : ℕ → ℝ × ℝ → Qa ℝ (Fin n)) (p : ℕ → ℝ → M)
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (hτ : ∀ i < N, τ i ≤ τ (i + 1))
    (hu : ∀ i < N, Qm ℝ 3 (u i))
    (hmem : ∀ s ∈ Ioo (-ε) ε, ∀ i < N, ∀ t ∈ Icc (τ i) (τ (i + 1)),
      u i (s, t) ∈ (extChartAt (𝓡 n) (α i)).target)
    (hleft : ∀ s ∈ Ioo (-ε) ε, ∀ i < N,
      (extChartAt (𝓡 n) (α i)).symm (u i (s, τ i)) = p i s)
    (hright : ∀ s ∈ Ioo (-ε) ε, ∀ i < N,
      (extChartAt (𝓡 n) (α i)).symm (u i (s, τ (i + 1))) = p (i + 1) s)
    (hmin : ∀ s ∈ Ioo (-ε) ε,
      ENNReal.ofReal ((τ N - τ 0) * C) ≤ g.edist (p 0 s) (p N s))
    (hzero : ∀ i < N, ∀ t ∈ Icc (τ i) (τ (i + 1)), a6t
      (g.c7 (extChartAt (𝓡 n) (α i)).symm) (u i) (0, 1) (0, t) =
        (1 / 2 : ℝ) * C ^ 2) :
    IsLocalMin (fun s => ∑ i ∈ Finset.range N, ∫ t in (τ i)..(τ (i + 1)),
      a6t (g.c7 (extChartAt (𝓡 n) (α i)).symm)
        (u i) (0, 1) (s, t)) 0 := by
  have hsum : ∑ i ∈ Finset.range N, (τ (i + 1) - τ i) = τ N - τ 0 := by
    clear hzero hmin hright hleft hmem hu hτ
    induction N with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have heq : (∑ i ∈ Finset.range N, ∫ t in (τ i)..(τ (i + 1)),
      a6t (g.c7 (extChartAt (𝓡 n) (α i)).symm)
        (u i) (0, 1) (0, t)) = (1 / 2 : ℝ) * (τ N - τ 0) * C ^ 2 := by
    calc
      _ = ∑ i ∈ Finset.range N, (τ (i + 1) - τ i) * ((1 / 2 : ℝ) * C ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← smul_eq_mul, ← intervalIntegral.integral_const]
        apply intervalIntegral.integral_congr
        intro t ht
        exact hzero i (Finset.mem_range.mp hi) t
          (by simpa only [uIcc_of_le (hτ i (Finset.mem_range.mp hi))] using ht)
      _ = _ := by rw [← Finset.sum_mul, hsum]; ring
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hε) hε] with s hs
  change (∑ i ∈ Finset.range N, ∫ t in (τ i)..(τ (i + 1)),
      a6t (g.c7 (extChartAt (𝓡 n) (α i)).symm)
        (u i) (0, 1) (0, t)) ≤ _
  rw [heq]
  exact obR g τ α u (fun i => p i s) hC hτ hu
    (hmem s hs) (hleft s hs) (hright s hs) (hmin s hs)
theorem twg
    (g : PoincareMT.RiemannianMetric n M) {N : ℕ} (τ : ℕ → ℝ)
    (α : ℕ → M) (u : ℕ → ℝ × ℝ → Qa ℝ (Fin n)) (p : ℕ → M)
    {s C : ℝ} (hC : 0 < C)
    (hτ : ∀ i < N, τ i ≤ τ (i + 1))
    (hu : ∀ i < N, Qm ℝ 3 (u i))
    (hmem : ∀ i < N, ∀ t ∈ Icc (τ i) (τ (i + 1)),
      u i (s, t) ∈ (extChartAt (𝓡 n) (α i)).target)
    (hleft : ∀ i < N, (extChartAt (𝓡 n) (α i)).symm (u i (s, τ i)) = p i)
    (hright : ∀ i < N,
      (extChartAt (𝓡 n) (α i)).symm (u i (s, τ (i + 1))) = p (i + 1))
    (hmin : g.edist (p 0) (p N) = ENNReal.ofReal ((τ N - τ 0) * C)) :
    (1 / 2 : ℝ) * (τ N - τ 0) * C ^ 2 ≤ ∑ i ∈ Finset.range N,
      ∫ t in (τ i)..(τ (i + 1)), a6t
        (g.c7 (extChartAt (𝓡 n) (α i)).symm) (u i) (0, 1) (s, t) := by
  exact obR g τ α u p hC hτ hu
    hmem hleft hright hmin.ge
theorem twh
    (g : PoincareMT.RiemannianMetric n M) {N : ℕ} (τ : ℕ → ℝ)
    (α : ℕ → M) (u : ℕ → ℝ × ℝ → Qa ℝ (Fin n)) (p : ℕ → ℝ → M)
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (hτ : ∀ i < N, τ i ≤ τ (i + 1))
    (hu : ∀ i < N, Qm ℝ 3 (u i))
    (hmem : ∀ s ∈ Ioo (-ε) ε, ∀ i < N, ∀ t ∈ Icc (τ i) (τ (i + 1)),
      u i (s, t) ∈ (extChartAt (𝓡 n) (α i)).target)
    (hleft : ∀ s ∈ Ioo (-ε) ε, ∀ i < N,
      (extChartAt (𝓡 n) (α i)).symm (u i (s, τ i)) = p i s)
    (hright : ∀ s ∈ Ioo (-ε) ε, ∀ i < N,
      (extChartAt (𝓡 n) (α i)).symm (u i (s, τ (i + 1))) = p (i + 1) s)
    (hmin : ∀ s ∈ Ioo (-ε) ε,
      g.edist (p 0 s) (p N s) = ENNReal.ofReal ((τ N - τ 0) * C))
    (hzero : ∀ i < N, ∀ t ∈ Icc (τ i) (τ (i + 1)), a6t
      (g.c7 (extChartAt (𝓡 n) (α i)).symm) (u i) (0, 1) (0, t) =
        (1 / 2 : ℝ) * C ^ 2) :
    IsLocalMin (fun s => ∑ i ∈ Finset.range N, ∫ t in (τ i)..(τ (i + 1)),
      a6t (g.c7 (extChartAt (𝓡 n) (α i)).symm)
        (u i) (0, 1) (s, t)) 0 := by
  exact obn g τ α u p hε hC hτ hu
    hmem hleft hright (fun s hs => (hmin s hs).ge) hzero
end Poincare.aCt.Conjugate
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
open Set Filter
open scoped Topology ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace PoincareMT.aRH
open PoincareMT.ah8
variable {E : Type*} [Qg E] [Qn ℝ E]
theorem twL
    {F : ℝ → ℝ → ℝ} {a b s₀ r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    (hF : Qd ℝ 2 (Function.uncurry F)
            (Set.Ioo (s₀ - r) (s₀ + r) ×ˢ Set.Ioo (a - r) (b + r))) :
    Qk (deriv (fun σ => ∫ t in a..b, F σ t))
      (∫ t in a..b, deriv (fun σ => deriv (fun ρ => F ρ t) σ) s₀) s₀ := by
  set I : Set ℝ := Set.Ioo (s₀ - r) (s₀ + r) with hI
  set J : Set ℝ := Set.Ioo (a - r) (b + r) with hJ
  have hUopen : IsOpen (I ×ˢ J) := isOpen_Ioo.prod isOpen_Ioo
  have hs₀ : s₀ ∈ I := ⟨by linarith, by linarith⟩
  have kU5 : I ∈ 𝓝 s₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hF1 : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ J) := hF.of_le (by norm_num)
  set G : ℝ → ℝ → ℝ := fun σ t => deriv (fun ρ => F ρ t) σ with twK
  have hG1 : Qd ℝ 1 (Function.uncurry G) (I ×ˢ J) := by
    have hfd : Qd ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry F) p) (I ×ˢ J) :=
      ContDiffOn.fderiv_of_isOpen hF hUopen (by norm_num)
    have happ : Qd ℝ 1
        (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry F) p ((1 : ℝ), (0 : ℝ))) (I ×ˢ J) :=
      ContDiffOn.clm_apply hfd contDiffOn_const
    refine happ.congr ?_
    rintro ⟨σ, t⟩ ⟨hσ, ht⟩
    exact (hMo hF1 hσ ht).deriv
  have hEq : deriv (fun σ => ∫ t in a..b, F σ t) =ᶠ[𝓝 s₀] fun σ => ∫ t in a..b, G σ t := by
    filter_upwards [kU5] with σ hσ
    exact (fG9 hab hr hF1 hσ).deriv
  exact (fG9 hab hr hG1 hs₀).congr_of_eventuallyEq hEq
section Piece
variable {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E} {u : ℝ × ℝ → E}
theorem kUP {τ₀ τ₁ r : ℝ} {U : Set E}
    (hτ : τ₀ ≤ τ₁) (hr : 0 < r)
    (hG : Qd ℝ 2 G U) (hu : Qm ℝ 3 u)
    (b0n : ∀ p ∈ Set.Ioo (-r) r ×ˢ Set.Ioo (τ₀ - r) (τ₁ + r), u p ∈ U)
    {s : ℝ} (hs : s ∈ Set.Ioo (-r) r) :
    Qk (fun σ => ∫ t in τ₀..τ₁, a6t G u (0, 1) (σ, t))
      (∫ t in τ₀..τ₁, deriv (fun ρ => a6t G u (0, 1) (ρ, t)) s) s := by
  have hf2 : Qd ℝ 2 (a6t G u ((0 : ℝ), (1 : ℝ)))
      (Set.Ioo ((0 : ℝ) - r) ((0 : ℝ) + r) ×ˢ Set.Ioo (τ₀ - r) (τ₁ + r)) := by
    refine hMt hG hu (fun p hp => b0n p ⟨?_, hp.2⟩) _
    have := hp.1
    simpa using this
  have hf1 : Qd ℝ 1 (a6t G u ((0 : ℝ), (1 : ℝ)))
      (Set.Ioo ((0 : ℝ) - r) ((0 : ℝ) + r) ×ˢ Set.Ioo (τ₀ - r) (τ₁ + r)) :=
    hf2.of_le (by norm_num)
  have hs' : s ∈ Set.Ioo ((0 : ℝ) - r) ((0 : ℝ) + r) := by simpa using hs
  exact fG9
    (F := fun σ t => a6t G u ((0 : ℝ), (1 : ℝ)) (σ, t)) hτ hr hf1 hs'
theorem kUQ {τ₀ τ₁ r : ℝ} {U : Set E}
    (hτ : τ₀ ≤ τ₁) (hr : 0 < r) (hU : IsOpen U)
    (bK2 : ∀ x X Y, G x X Y = G x Y X)
    (bHS : ∀ x X Y, Γ x X Y = Γ x Y X)
    (lV : ∀ x ∈ U, cOJ G Γ x)
    (hG : Qd ℝ 2 G U) (hΓ : Qd ℝ 1 Γ U)
    (hu : Qm ℝ 3 u)
    (b0n : ∀ p ∈ Set.Ioo (-r) r ×ˢ Set.Ioo (τ₀ - r) (τ₁ + r), u p ∈ U)
    (ow : ∀ t ∈ Set.Icc τ₀ τ₁,
      aco Γ u (fun q => fderiv ℝ u q (0, 1)) (0, 1) (0, t) = 0)
    (hj₀ : aco Γ u (fun q => fderiv ℝ u q (1, 0)) (1, 0) (0, τ₀) = 0)
    (hj₁ : aco Γ u (fun q => fderiv ℝ u q (1, 0)) (1, 0) (0, τ₁) = 0) :
    Qk (deriv (fun s => ∫ t in τ₀..τ₁, a6t G u (0, 1) (s, t)))
      (∫ t in τ₀..τ₁, dlx G Γ u t) 0 := by
  have hf2 : Qd ℝ 2 (a6t G u ((0 : ℝ), (1 : ℝ)))
      (Set.Ioo ((0 : ℝ) - r) ((0 : ℝ) + r) ×ˢ Set.Ioo (τ₀ - r) (τ₁ + r)) := by
    refine hMt hG hu (fun p hp => b0n p ⟨?_, hp.2⟩) _
    have := hp.1
    simpa using this
  have hHD := twL
    (F := fun σ t => a6t G u ((0 : ℝ), (1 : ℝ)) (σ, t)) hτ hr hf2
  have hval := twM hτ hr hU bK2 bHS
    lV hG hΓ hu b0n ow hj₀ hj₁
  rw [hHD.deriv] at hval
  rw [← hval]
  exact hHD
end Piece
section Sum
variable {N : ℕ} {f f' : ℕ → ℝ → ℝ} {L : ℕ → ℝ} {ε : ℝ}
private theorem kU6 (g : ℕ → ℝ → ℝ) (n : ℕ) :
    (fun s : ℝ => ∑ i ∈ Finset.range n, g i s) = ∑ i ∈ Finset.range n, g i := by
  funext s
  simp
theorem oca (hε : 0 < ε)
    (hd : ∀ i < N, ∀ s ∈ Set.Ioo (-ε) ε, Qk (f i) (f' i s) s)
    (hd2 : ∀ i < N, Qk (f' i) (L i) 0) :
    Qk (deriv (fun s => ∑ i ∈ Finset.range N, f i s))
      (∑ i ∈ Finset.range N, L i) 0 := by
  have hnhds : Set.Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hEq : deriv (fun s => ∑ i ∈ Finset.range N, f i s)
      =ᶠ[𝓝 (0 : ℝ)] fun s => ∑ i ∈ Finset.range N, f' i s := by
    filter_upwards [hnhds] with s hs
    rw [kU6 f N]
    exact (HasDerivAt.sum (fun i hi => hd i (Finset.mem_range.mp hi) s hs)).deriv
  have ocb : Qk (fun s => ∑ i ∈ Finset.range N, f' i s)
      (∑ i ∈ Finset.range N, L i) 0 := by
    rw [kU6 f' N]
    exact HasDerivAt.sum (fun i hi => hd2 i (Finset.mem_range.mp hi))
  exact ocb.congr_of_eventuallyEq hEq
theorem twN (hε : 0 < ε)
    (hd : ∀ i < N, ∀ s ∈ Set.Ioo (-ε) ε, Qk (f i) (f' i s) s)
    (hd2 : ∀ i < N, Qk (f' i) (L i) 0) :
    deriv (deriv (fun s => ∑ i ∈ Finset.range N, f i s)) 0 = ∑ i ∈ Finset.range N, L i :=
  (oca hε hd hd2).deriv
theorem twO (hε : 0 < ε)
    (hd : ∀ i < N, ∀ s ∈ Set.Ioo (-ε) ε, Qk (f i) (f' i s) s) :
    ContinuousAt (fun s => ∑ i ∈ Finset.range N, f i s) 0 := by
  rw [kU6 f N]
  exact (HasDerivAt.sum
    (fun i hi => hd i (Finset.mem_range.mp hi) 0 ⟨by linarith, hε⟩)).continuousAt
theorem obo (hε : 0 < ε)
    (hd : ∀ i < N, ∀ s ∈ Set.Ioo (-ε) ε, Qk (f i) (f' i s) s)
    (hd2 : ∀ i < N, Qk (f' i) (L i) 0)
    (hmin : IsLocalMin (fun s => ∑ i ∈ Finset.range N, f i s) 0) :
    0 ≤ ∑ i ∈ Finset.range N, L i := by
  rw [← twN hε hd hd2]
  exact ob5 hmin (twO hε hd)
end Sum
end PoincareMT.aRH
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
open Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT
private theorem tvs
    {E : Type*} [Qg E] [Qn ℝ E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {x : E}
    (hΓ : Qi ℝ Γ x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ u v, Γ y u v = Γ y v u) (u v w : E) :
    ah8.aWd Γ x u v w +
      ah8.aWd Γ x v w u +
      ah8.aWd Γ x w u v = 0 := by
  have hd (a b c : E) : fderiv ℝ Γ x a b c = fderiv ℝ Γ x a c b := by
    have hbc := (hΓ.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply
      (hasFDerivAt_const c x)
    have hcb := (hΓ.hasFDerivAt.clm_apply (hasFDerivAt_const c x)).clm_apply
      (hasFDerivAt_const b x)
    have heq : (fun y => Γ y b c) =ᶠ[𝓝 x] (fun y => Γ y c b) :=
      hs.mono fun y hy => hy b c
    have he := congrArg (fun A : E →L[ℝ] E => A a)
      (hbc.fderiv.symm.trans (heq.fderiv_eq.trans hcb.fderiv))
    simpa only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero,
      ContinuousLinearMap.flip_apply, zero_add] using he
  have hsx := hs.self_of_nhds
  simp only [ah8.aWd]
  rw [hd v u w, hd w v u, hd u w v, hsx v w, hsx u w, hsx v u]
  abel
namespace aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem hi5
    (D : aO g) (x : M) (u v w : Qb (𝓡 n) x) :
    D.curvature x u v w + D.curvature x v w u + D.curvature x w u v = 0 := by
  let c := extChartAt (𝓡 n) x
  let B := g.c7 c.symm
  let L := mfderiv (𝓡 n) (𝓡 n) c x
  have hx : x ∈ c.source := mem_extChartAt_source x
  have hcx : c x ∈ c.target := c.map_source hx
  have hB := (g.apf x).contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hcx)
  have hΓ := (abq.aOg hB
    (g.aDh x hcx)).differentiableAt (by simp)
  have hs : ∀ᶠ y in 𝓝 (c x), ∀ a b,
      abq.aaZ B y a b =
        abq.aaZ B y b a := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds hcx] with y hy
    apply abq.cqW
      (((g.apf x).contDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hy)).differentiableAt (by simp))
    exact Filter.Eventually.of_forall fun z a b => g.symm _ _ _
  have hc := tvs hΓ hs (L u) (L v) (L w)
  simp only [← abq.dxM hΓ] at hc
  apply (isInvertible_mfderiv_extChartAt hx).injective
  change L (D.curvature x u v w + D.curvature x v w u + D.curvature x w u v) = L 0
  rw [map_add, map_add, map_zero]
  simpa only [L, B, c, ah8.dM0 g D x hx] using hc
theorem kUW
    (D : aO g) (x : M) (u v w : Qb (𝓡 n) x) :
    g.inner x (D.curvature x u v v) w = g.inner x u (D.curvature x w v v) := by
  have h := congrArg (fun z => g.inner x z v) (D.hi5 x u v w)
  simp only [map_add, add_apply, map_zero, zero_apply] at h
  change D.jW x u v v w + D.jW x v w v u +
    D.jW x w u v v = 0 at h
  rw [D.ayW x u v v w,
    D.awa x v w v u,
    D.ayW x w v v u,
    D.cGe x w u v] at h
  rw [g.symm x u (D.curvature x w v v)]
  change D.jW x u v w v = D.jW x w v u v
  linarith
end aO
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.aOe
open abq ah8
theorem eJD
    {E F : Type*} [Qg E] [Qn ℝ E]
    [Qg F] [Qn ℝ F] [FiniteDimensional ℝ E]
    {P : ℝ → E →L[ℝ] F} {t : ℝ}
    (h : ∀ v, Qf ℝ ∞ (fun s => P s v) t) : Qf ℝ ∞ P t := by
  let d := Module.finrank ℝ E
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  have he : P = fun s => e₂.symm (e₂ (P s)) := by
    funext s
    exact (e₂.symm_apply_apply _).symm
  rw [he]
  exact e₂.symm.contDiff.contDiffAt.comp t (contDiffAt_pi.mpr fun i => h _)
private theorem s5T
    {E F : Type*} [Qg E] [Qn ℝ E]
    [Qg F] [Qn ℝ F]
    {P : ℝ → E →L[ℝ] F} {P' : E →L[ℝ] F} {t : ℝ}
    (hP : Qi ℝ P t)
    (h : ∀ v, Qk (fun s => P s v) (P' v) t) : Qk P P' t := by
  have heq : deriv P t = P' := by
    ext v
    have hd := hP.hasDerivAt.clm_apply (hasDerivAt_const t v)
    simpa only [map_zero, add_zero] using hd.unique (h v)
  exact heq ▸ hP.hasDerivAt
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
def af5 (q : ℝ → M) (a : M)
    (V : (t : ℝ) → Qb (𝓡 n) (q t)) : ℝ → Qa ℝ (Fin n) :=
  fun t => mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (q t) (V t)
theorem crr {q : ℝ → M} {a : M} {t : ℝ}
    (hq : Ql 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (ha : q t ∈ (extChartAt (𝓡 n) a).source) :
    Qf ℝ ∞ ((extChartAt (𝓡 n) a) ∘ q) t := by
  apply contMDiffAt_iff_contDiffAt.mp
  exact (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using ha)).comp t hq
theorem eJJ {q : ℝ → M}
    {V : (t : ℝ) → Qb (𝓡 n) (q t)} {a b : M} {t : ℝ}
    (hq : Ql 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (ha : q t ∈ (extChartAt (𝓡 n) a).source)
    (hb : q t ∈ (extChartAt (𝓡 n) b).source)
    (hV : Qf ℝ ∞ (af5 q a V) t) :
    Qf ℝ ∞ (af5 q b V) t := by
  let ca := extChartAt (𝓡 n) a
  let cb := extChartAt (𝓡 n) b
  let f := cb ∘ ca.symm
  have hf : Qf ℝ ∞ f (ca (q t)) := by
    apply contMDiffAt_iff_contDiffAt.mp
    apply (contMDiffAt_extChartAt' (by
      simpa only [ca.left_inv ha, extChartAt_source] using hb)).comp
    exact (contMDiffOn_extChartAt_symm a).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds (ca.map_source ha))
  have hrep : af5 q b V =ᶠ[𝓝 t]
      (fun s => fderiv ℝ f (ca (q s)) (af5 q a V s)) := by
    filter_upwards [hq.continuousAt.preimage_mem_nhds
      (inter_mem ((isOpen_extChartAt_source a).mem_nhds ha)
        ((isOpen_extChartAt_source b).mem_nhds hb))] with s hs
    exact (kP5 a b hs.1 hs.2 (V s)).symm
  have hs := ((hf.fderiv_right (m := ∞) (by simp)).comp t
    (crr hq ha)).clm_apply hV
  exact hs.congr_of_eventuallyEq hrep
theorem djR (g : RiemannianMetric n M)
    {q : ℝ → M} {V : (t : ℝ) → Qb (𝓡 n) (q t)} {I : Set ℝ}
    (hI : IsOpen I) (hq : Qe 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I)
    (hV : ∀ t ∈ I, Qf ℝ ∞ (af5 q (q t) V) t)
    {t : ℝ} (ht : t ∈ I) {a : M} (ha : q t ∈ (extChartAt (𝓡 n) a).source) :
    Qf ℝ ∞ (af5 q a (afs g q V 1)) t := by
  have hqt := hq.contMDiffAt (hI.mem_nhds ht)
  have iJ := inter_mem (hI.mem_nhds ht) (hqt.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source a).mem_nhds ha))
  have heq : af5 q a (afs g q V 1) =ᶠ[𝓝 t]
      aco (aaZ
        (g.c7 (extChartAt (𝓡 n) a).symm))
        ((extChartAt (𝓡 n) a) ∘ q) (af5 q a V) 1 := by
    filter_upwards [iJ] with s hs
    have hqs := hq.contMDiffAt (hI.mem_nhds hs.1)
    have hVs := eJJ hqs (mem_extChartAt_source _) hs.2 (hV s hs.1)
    exact eJq g a hs.2 hqs.continuousAt
      ((crr hqs hs.2).differentiableAt (by simp))
      (hVs.differentiableAt (by simp)) 1
  have hB := (g.apf a).contDiffAt
    ((isOpen_extChartAt_target a).mem_nhds ((extChartAt (𝓡 n) a).map_source ha))
  have hΓ := aOg hB
    (g.aDh a ((extChartAt (𝓡 n) a).map_source ha))
  have hd := dxL (u := (extChartAt (𝓡 n) a) ∘ q) (p := t)
    hΓ (crr hqt ha)
    (eJJ hqt (mem_extChartAt_source _) ha (hV t ht)) (1 : ℝ)
  exact hd.congr_of_eventuallyEq heq
theorem jjL (g : RiemannianMetric n M)
    {q : ℝ → M} {V : (t : ℝ) → Qb (𝓡 n) (q t)} {t : ℝ} {a : M}
    (hq : Ql 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (ha : q t ∈ (extChartAt (𝓡 n) a).source)
    (hV : Qi ℝ (af5 q a V) t) :
    Qk (af5 q a V)
      (af5 q a (afs g q V 1) t +
        crs (g.c7 (extChartAt (𝓡 n) a).symm)
          ((extChartAt (𝓡 n) a) ∘ q) t (af5 q a V t)) t := by
  have heq := eJq g a ha hq.continuousAt
    ((crr hq ha).differentiableAt (by simp)) hV (1 : ℝ)
  have hd : af5 q a (afs g q V 1) t +
      crs (g.c7 (extChartAt (𝓡 n) a).symm)
        ((extChartAt (𝓡 n) a) ∘ q) t (af5 q a V t) = deriv (af5 q a V) t := by
    change mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (q t)
      (afs g q V 1 t) + _ = _
    rw [heq]
    change deriv (af5 q a V) t + _ + _ = _
    simp only [crs, neg_apply, af5]
    exact add_neg_cancel_right _ _
  rw [hd]
  exact hV.hasDerivAt
private def bp9 (g : RiemannianMetric n M) (q : ℝ → M)
    (V : (t : ℝ) → Qb (𝓡 n) (q t)) (t : ℝ) : Prop :=
  ∃ a : M, q t ∈ (extChartAt (𝓡 n) a).source ∧
    Qf ℝ ∞ (af5 q a V) t ∧
    Qk (af5 q a V)
      (crs (g.c7 (extChartAt (𝓡 n) a).symm)
        ((extChartAt (𝓡 n) a) ∘ q) t (af5 q a V t)) t
private theorem bp9.n13 {g : RiemannianMetric n M}
    {q : ℝ → M} {V : (t : ℝ) → Qb (𝓡 n) (q t)} {t : ℝ}
    (h : bp9 g q V t) (hq : Ql 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t) :
    afs g q V 1 t = 0 := by
  obtain ⟨a, ha, hV, hd⟩ := h
  apply (isInvertible_mfderiv_extChartAt ha).injective
  rw [map_zero, eJq g a ha hq.continuousAt
    ((crr hq ha).differentiableAt (by simp))
    (hV.differentiableAt (by simp))]
  change deriv (af5 q a V) t + _ = 0
  rw [hd.deriv]
  simp [crs, af5]
private theorem bp9.fFF {g : RiemannianMetric n M}
    {q : ℝ → M} {V : (t : ℝ) → Qb (𝓡 n) (q t)} {t : ℝ}
    (h : bp9 g q V t) (hq : Ql 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    {a : M} (ha : q t ∈ (extChartAt (𝓡 n) a).source) :
    Qf ℝ ∞ (af5 q a V) t ∧
    Qk (af5 q a V)
      (crs (g.c7 (extChartAt (𝓡 n) a).symm)
        ((extChartAt (𝓡 n) a) ∘ q) t (af5 q a V t)) t := by
  have hz := h.n13 hq
  obtain ⟨b, hb, hV, _⟩ := h
  have hVa := eJJ hq hb ha hV
  refine ⟨hVa, ?_⟩
  have heq := eJq g a ha hq.continuousAt
    ((crr hq ha).differentiableAt (by simp))
    (hVa.differentiableAt (by simp)) (1 : ℝ)
  rw [hz, map_zero] at heq
  have hd : deriv (af5 q a V) t =
      crs (g.c7 (extChartAt (𝓡 n) a).symm)
        ((extChartAt (𝓡 n) a) ∘ q) t (af5 q a V t) := by
    change 0 = deriv (af5 q a V) t + _ at heq
    simpa [crs, af5] using eq_neg_of_add_eq_zero_left heq.symm
  exact hd ▸ (hVa.differentiableAt (by simp)).hasDerivAt
private theorem bp9.congr {g : RiemannianMetric n M}
    {q : ℝ → M} {V W : ℝ → Qa ℝ (Fin n)} {t : ℝ}
    (h : bp9 g q V t) (heq : V =ᶠ[𝓝 t] W) : bp9 g q W t := by
  obtain ⟨a, ha, hV, hd⟩ := h
  have hrep : af5 q a V =ᶠ[𝓝 t] af5 q a W :=
    heq.mono fun s hs => congrArg (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (q s)) hs
  refine ⟨a, ha, hV.congr_of_eventuallyEq hrep.symm, ?_⟩
  rw [← hrep.self_of_nhds]
  exact hd.congr_of_eventuallyEq hrep.symm
set_option maxHeartbeats 2000000 in
private theorem n14 (g : RiemannianMetric n M)
    {q : ℝ → M} {I : Set ℝ} (hI : IsOpen I)
    (hq : Qe 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I)
    {a : M} {l r : ℝ} (hlr : l < r) (hsub : Icc l r ⊆ I)
    (hsrc : ∀ t ∈ Icc l r, q t ∈ (extChartAt (𝓡 n) a).source)
    {s : ℝ} (hs : s ∈ Ioo l r) (v : Qb (𝓡 n) (q s)) :
    ∃ V : ℝ → Qa ℝ (Fin n), V s = v ∧
      ∀ t ∈ Ioo l r, bp9 g q V t := by
  let c := extChartAt (𝓡 n) a
  let B := g.c7 c.symm
  let J := I ∩ q ⁻¹' c.source
  have hJo : IsOpen J :=
    hq.continuousOn.isOpen_inter_preimage hI (isOpen_extChartAt_source a)
  have hJsub : Icc l r ⊆ J := fun t ht => ⟨hsub ht, hsrc t ht⟩
  have hqc : Qd ℝ ∞ (c ∘ q) J := by
    intro t ht
    exact (crr (hq.contMDiffAt (hI.mem_nhds ht.1)) ht.2).contDiffWithinAt
  obtain ⟨P, _, hPs, hPi, hP, _⟩ := s5U (B := B) (q := c ∘ q) hlr
    (isOpen_extChartAt_target a) (g.apf a)
    (fun _ ht => g.aDh a ht)
    (fun _ _ _ _ => g.symm _ _ _) hJo hqc (fun _ ht => c.map_source ht.2) hJsub
  let z := (P s).inverse (mfderiv (𝓡 n) (𝓡 n) c (q s) v)
  let V : ℝ → Qa ℝ (Fin n) :=
    fun t => (mfderiv (𝓡 n) (𝓡 n) c (q t)).inverse (P t z)
  have yA {t : ℝ} (ht : t ∈ Ioo l r) : af5 q a V t = P t z :=
    (isInvertible_mfderiv_extChartAt (hsrc t ⟨ht.1.le, ht.2.le⟩)).self_apply_inverse _
  refine ⟨V, ?_, ?_⟩
  · dsimp only [V, z]
    rw [(hPi s ⟨hs.1.le, hs.2.le⟩).self_apply_inverse,
      (isInvertible_mfderiv_extChartAt (hsrc s ⟨hs.1.le, hs.2.le⟩)).inverse_apply_self]
  · intro t ht
    have hPt := hPs.contDiffAt (Icc_mem_nhds ht.1 ht.2)
    have hrep : af5 q a V =ᶠ[𝓝 t] (fun u => P u z) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact yA hu
    refine ⟨a, hsrc t ⟨ht.1.le, ht.2.le⟩,
      (hPt.clm_apply contDiffAt_const).congr_of_eventuallyEq hrep, ?_⟩
    rw [yA ht]
    have hd := ((hP t ⟨ht.1.le, ht.2.le⟩).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).clm_apply (hasDerivAt_const t z)
    simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero]
      using hd.congr_of_eventuallyEq hrep
theorem fa5 (g : RiemannianMetric n M) {q : ℝ → M}
    (V W : (t : ℝ) → Qb (𝓡 n) (q t)) {a : M} {t : ℝ}
    (ha : q t ∈ (extChartAt (𝓡 n) a).source) :
    g.c7 (extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a (q t))
      (af5 q a V t) (af5 q a W t) = g.inner (q t) (V t) (W t) := by
  have hi := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 n) ha
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  have hv : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm
      (extChartAt (𝓡 n) a (q t)) (af5 q a V t) = V t :=
    congrArg (fun L => L (V t)) hi
  have hw : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm
      (extChartAt (𝓡 n) a (q t)) (af5 q a W t) = W t :=
    congrArg (fun L => L (W t)) hi
  change g.inner _ _ _ = _
  erw [hv, hw]
  exact congrArg (fun z => g.inner z (V t) (W t)) ((extChartAt (𝓡 n) a).left_inv ha)
private theorem bp9.s5V {g : RiemannianMetric n M} {q : ℝ → M}
    {V W : (t : ℝ) → Qb (𝓡 n) (q t)} {t : ℝ}
    (hV : bp9 g q V t) (hW : bp9 g q W t)
    (hq : Ql 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t) :
    Qk (fun s => g.inner (q s) (V s) (W s)) 0 t := by
  let a := q t
  have ha : q t ∈ (extChartAt (𝓡 n) a).source := mem_extChartAt_source _
  have iJ := hq.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source a).mem_nhds ha)
  have hVa := (hV.fFF hq ha).2
  have hWa := (hW.fFF hq ha).2
  have hB := (g.apf a).contDiffAt
    ((isOpen_extChartAt_target a).mem_nhds ((extChartAt (𝓡 n) a).map_source ha))
  have hd := n12 (S := univ)
    (hB.differentiableAt (by simp))
    (g.aDh a ((extChartAt (𝓡 n) a).map_source ha))
    (Eventually.of_forall fun _ _ _ => g.symm _ _ _)
    ((crr hq ha).differentiableAt (by simp))
    (by simpa only [crs, neg_apply, cem]
      using hVa.hasDerivWithinAt (s := univ))
    (by simpa only [crs, neg_apply, cem]
      using hWa.hasDerivWithinAt (s := univ))
  apply hd.hasDerivAt (by simp) |>.congr_of_eventuallyEq
  filter_upwards [iJ] with s hs
  exact (fa5 g V W hs).symm
private theorem bp9.sub {g : RiemannianMetric n M} {q : ℝ → M}
    {V W : ℝ → Qa ℝ (Fin n)} {t : ℝ}
    (hV : bp9 g q V t) (hW : bp9 g q W t)
    (hq : Ql 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t) :
    bp9 g q (V - W) t := by
  let a := q t
  have ha : q t ∈ (extChartAt (𝓡 n) a).source := mem_extChartAt_source _
  have hVa := hV.fFF hq ha
  have hWa := hW.fFF hq ha
  have hrep : af5 q a (V - W) = af5 q a V - af5 q a W := by
    funext s
    exact map_sub (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (q s)) (V s) (W s)
  refine ⟨a, ha, ?_, ?_⟩
  · rw [hrep]
    exact hVa.1.sub hWa.1
  · rw [hrep, Pi.sub_apply, map_sub]
    exact hVa.2.sub hWa.2
private theorem kP7 {g : RiemannianMetric n M} {q : ℝ → M}
    {V W : ℝ → Qa ℝ (Fin n)} {a b : ℝ} (hab : a < b)
    (hq : ∀ t ∈ Icc a b, Ql 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (hV : ∀ t ∈ Icc a b, bp9 g q V t)
    (hW : ∀ t ∈ Icc a b, bp9 g q W t) {t : ℝ} (ht : t ∈ Icc a b) :
    g.inner (q t) (V t) (W t) = g.inner (q a) (V a) (W a) := by
  have hd := fun s hs => ((hV s hs).s5V (hW s hs) (hq s hs)).hasDerivWithinAt
    (s := Icc a b)
  exact constant_of_derivWithin_zero (fun s hs => (hd s hs).differentiableWithinAt)
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).derivWithin
      (uniqueDiffOn_Icc hab s ⟨hs.1, hs.2.le⟩)) t ht
private theorem s5W {g : RiemannianMetric n M} {q : ℝ → M}
    {V W : ℝ → Qa ℝ (Fin n)} {a b s : ℝ}
    (hq : ∀ t ∈ Icc a b, Ql 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (hV : ∀ t ∈ Icc a b, bp9 g q V t)
    (hW : ∀ t ∈ Icc a b, bp9 g q W t)
    (hs : s ∈ Icc a b) (heq : V s = W s) : EqOn V W (Icc a b) := by
  intro t ht
  rcases lt_or_eq_of_le (hs.1.trans hs.2) with hab | rfl
  · have hd := fun u hu => (hV u hu).sub (hW u hu) (hq u hu)
    have hp := (kP7 hab hq hd hd ht).trans
      (kP7 hab hq hd hd hs).symm
    simp only [Pi.sub_apply, heq, sub_self, map_zero] at hp
    by_contra hne
    exact (ne_of_gt (g.pos (q t) (V t - W t) (sub_ne_zero.mpr hne))) hp
  · have ht' : t = a := le_antisymm ht.2 ht.1
    have hs' : s = a := le_antisymm hs.2 hs.1
    simpa only [ht', hs'] using heq
private theorem bp9.const_smul {g : RiemannianMetric n M} {q : ℝ → M}
    {V : ℝ → Qa ℝ (Fin n)} {t : ℝ}
    (hV : bp9 g q V t) (r : ℝ) : bp9 g q (fun s => r • V s) t := by
  obtain ⟨a, ha, hs, hd⟩ := hV
  have hrep : af5 q a (fun s => r • V s) = fun s => r • af5 q a V s := by
    funext s
    exact map_smul (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (q s)) r (V s)
  refine ⟨a, ha, ?_, ?_⟩
  · rw [hrep]
    exact hs.const_smul r
  · rw [hrep, map_smul]
    exact hd.const_smul r
private theorem bp9.zero (g : RiemannianMetric n M) {q : ℝ → M} {t : ℝ} :
    bp9 g q (fun _ => 0) t := by
  have hrep : af5 (n := n) q (q t) (fun _ => 0) = fun _ => 0 := by
    funext s
    exact map_zero _
  refine ⟨q t, mem_extChartAt_source _, ?_, ?_⟩
  · rw [hrep]
    exact contDiffAt_const
  · rw [hrep, map_zero]
    exact hasDerivAt_const t _
private theorem bp9.add {g : RiemannianMetric n M} {q : ℝ → M}
    {V W : ℝ → Qa ℝ (Fin n)} {t : ℝ}
    (hV : bp9 g q V t) (hW : bp9 g q W t)
    (hq : Ql 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t) : bp9 g q (V + W) t := by
  have heq : V - (fun s => (-1 : ℝ) • W s) = V + W := by
    funext s
    simp
  rw [← heq]
  exact hV.sub (hW.const_smul (-1)) hq
private theorem bp9.sum {ι : Type*} {g : RiemannianMetric n M} {q : ℝ → M}
    {V : ι → ℝ → Qa ℝ (Fin n)} {t : ℝ} (S : Finset ι)
    (hV : ∀ i ∈ S, bp9 g q (V i) t)
    (hq : Ql 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t) :
    bp9 g q (∑ i ∈ S, V i) t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact bp9.zero g (q := q) (t := t)
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hV i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hV j (Finset.mem_insert_of_mem hj))) hq
set_option maxHeartbeats 2000000 in
private theorem s5X (g : RiemannianMetric n M)
    {q : ℝ → M} {I : Set ℝ} {a b : ℝ} (hab : a < b)
    (hI : IsOpen I) (hq : Qe 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I)
    (hsub : Icc a b ⊆ I) (v : Qb (𝓡 n) (q a)) :
    ∃ V : ℝ → Qa ℝ (Fin n), V a = v ∧
      ∀ t ∈ Icc a b, bp9 g q V t := by
  classical
  have hqt := fun t ht => hq.contMDiffAt (hI.mem_nhds (hsub (show t ∈ Icc a b from ht)))
  have lC : ∀ t ∈ Icc a b, ∃ ε > (0 : ℝ),
      Icc (t - ε) (t + ε) ⊆ I ∧
      ∀ s ∈ Icc (t - ε) (t + ε), q s ∈ (extChartAt (𝓡 n) (q t)).source := by
    intro t ht
    have hn := inter_mem (hI.mem_nhds (hsub ht))
      ((hqt t ht).continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓡 n) (q t)).mem_nhds
          (mem_extChartAt_source (I := 𝓡 n) _)))
    obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hn
    have hm : Icc (t - ε / 2) (t + ε / 2) ⊆ Metric.ball t ε := by
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    exact ⟨ε / 2, by positivity, fun s hs => (he (hm hs)).1,
      fun s hs => (he (hm hs)).2⟩
  let S : Set ℝ := {r | r ∈ Ioc a b ∧ ∃ V : ℝ → Qa ℝ (Fin n),
    V a = v ∧ ∀ t ∈ Icc a r, bp9 g q V t}
  obtain ⟨ε₀, hε₀, hI₀, s5Y⟩ := lC a ⟨le_rfl, hab.le⟩
  obtain ⟨V₀, s5Z, hV₀⟩ := n14 g hI hq
    (by linarith : a - ε₀ < a + ε₀) hI₀ s5Y (s := a) ⟨by linarith, by linarith⟩ v
  have hstart : min b (a + ε₀ / 2) ∈ S := by
    refine ⟨⟨lt_min hab (by linarith), min_le_left _ _⟩, V₀, s5Z, ?_⟩
    intro t ht
    apply hV₀ t
    constructor
    · linarith [ht.1]
    · have := min_le_right b (a + ε₀ / 2)
      linarith [ht.2]
  have hSne : S.Nonempty := ⟨_, hstart⟩
  have bqa : BddAbove S := ⟨b, fun _ hr => hr.1.2⟩
  let c := sSup S
  have hac : a < c := (lt_min hab (by linarith : a < a + ε₀ / 2)).trans_le
    (le_csSup bqa hstart)
  have hcb : c ≤ b := csSup_le hSne fun _ hr => hr.1.2
  obtain ⟨ε, hε, hIc, s50⟩ := lC c ⟨hac.le, hcb⟩
  obtain ⟨d, hdS, hld⟩ := exists_lt_of_lt_csSup hSne
    (show max a (c - ε / 2) < sSup S from max_lt hac (by dsimp [c]; linarith))
  have hdc : d ≤ c := le_csSup bqa hdS
  obtain ⟨hdab, V, hVa, hV⟩ := hdS
  obtain ⟨W, hWd, hW⟩ := n14 g hI hq
    (by linarith : c - ε < c + ε) hIc s50 (s := d)
      ⟨by linarith [le_max_right a (c - ε / 2)], by linarith⟩ (V d)
  let l := max a (c - ε / 2)
  have hal : a ≤ l := le_max_left _ _
  have heq : EqOn V W (Icc l d) := by
    apply s5W (s := d)
      (fun t ht => hqt t ⟨hal.trans ht.1, ht.2.trans hdab.2⟩)
      (fun t ht => hV t ⟨hal.trans ht.1, ht.2⟩)
      (fun t ht => hW t ⟨by dsimp [l] at ht; linarith [le_max_right a (c - ε / 2), ht.1],
        by linarith [ht.2]⟩) ⟨hld.le, le_rfl⟩ hWd.symm
  let U : ℝ → Qa ℝ (Fin n) := fun t => if t ≤ d then V t else W t
  let r := min b (c + ε / 2)
  have hcr : c ≤ r := le_min hcb (by linarith)
  have hrS : r ∈ S := by
    refine ⟨⟨hac.trans_le hcr, min_le_left _ _⟩, U, ?_, ?_⟩
    · simp only [U, if_pos hdab.1.le, hVa]
    · intro t ht
      by_cases htd : t < d
      · apply (hV t ⟨ht.1, htd.le⟩).congr
        filter_upwards [isOpen_Iio.mem_nhds htd] with s hs
        simp only [U, if_pos (show s < d from hs).le]
      · have hdt : d ≤ t := le_of_not_gt htd
        apply (hW t ⟨by linarith [le_max_right a (c - ε / 2)],
          by have := min_le_right b (c + ε / 2); linarith [ht.2]⟩).congr
        filter_upwards [isOpen_Ioi.mem_nhds (hld.trans_le hdt)] with s hs
        dsimp only [U]
        split_ifs with hsd
        · exact (heq ⟨hs.le, hsd⟩).symm
        · rfl
  have hrc : r ≤ c := le_csSup bqa hrS
  have hbc : b ≤ c := by
    by_contra h
    have : c < r := lt_min (lt_of_not_ge h) (by linarith)
    exact (not_lt_of_ge hrc) this
  have hrb : r = b := le_antisymm (min_le_left _ _) (hbc.trans hcr)
  rw [hrb] at hrS
  exact hrS.2
private theorem s51 (g : RiemannianMetric n M)
    {q : ℝ → M} {I : Set ℝ} {a b : ℝ} (hab : a < b)
    (hI : IsOpen I) (hq : Qe 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I)
    (hsub : Icc a b ⊆ I) :
    ∃ P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n),
      P a = ContinuousLinearMap.id ℝ _ ∧
      (∀ t ∈ Icc a b, (P t).IsInvertible) ∧
      (∀ t ∈ Icc a b, ∀ u, bp9 g q (fun s => P s u) t) ∧
      ∀ t ∈ Icc a b, ∀ u v, g.inner (q t) (P t u) (P t v) = g.inner (q a) u v := by
  classical
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  choose V hVa hV using fun i => s5X g hab hI hq hsub (e i)
  let P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    fun t => (e.constr ℝ (fun i => V i t)).toContinuousLinearMap
  have hPa : P a = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.coe_injective
    change e.constr ℝ (fun i => V i a) = LinearMap.id
    simp only [hVa]
    exact e.constr_self ℝ LinearMap.id
  have hp : ∀ t ∈ Icc a b, ∀ u, bp9 g q (fun s => P s u) t := by
    intro t ht u
    have heq : (fun s => P s u) = ∑ i : Fin n, fun s => e.repr u i • V i s := by
      funext s
      simp [P, Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply,
        Finset.sum_apply]
    rw [heq]
    exact bp9.sum Finset.univ (fun i _ => (hV i t ht).const_smul _)
      (hq.contMDiffAt (hI.mem_nhds (hsub ht)))
  have hpair : ∀ t ∈ Icc a b, ∀ u v,
      g.inner (q t) (P t u) (P t v) = g.inner (q a) u v := by
    intro t ht u v
    simpa only [hPa, ContinuousLinearMap.id_apply] using
      kP7 hab (fun s hs => hq.contMDiffAt (hI.mem_nhds (hsub hs)))
        (fun s hs => hp s hs u) (fun s hs => hp s hs v) ht
  refine ⟨P, hPa, ?_, hp, hpair⟩
  intro t ht
  have hinj : Function.Injective (P t) := by
    intro u v huv
    have h := hpair t ht (u - v) (u - v)
    rw [map_sub, huv, sub_self, map_zero] at h
    by_contra hne
    exact (ne_of_gt (g.pos _ _ (sub_ne_zero.mpr hne))) h.symm
  let f := LinearEquiv.ofBijective (P t).toLinearMap
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (P t).toLinearMap)).mp hinj⟩
  exact ⟨f.toContinuousLinearEquiv, rfl⟩
theorem jfF
    (g : RiemannianMetric n M)
    {q : ℝ → M} {I : Set ℝ} {a b : ℝ} (hab : a < b)
    (hI : IsOpen I) (hq : Qe 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I)
    (hsub : Icc a b ⊆ I) :
    ∃ P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n),
      P a = ContinuousLinearMap.id ℝ _ ∧
      (∀ t ∈ Icc a b, (P t).IsInvertible) ∧
      (∀ t ∈ Icc a b, ∀ u,
        Qf ℝ ∞ (af5 q (q t) (fun s => P s u)) t ∧
        ah8.afs g q (fun s => P s u) 1 t = 0) ∧
      ∀ t ∈ Icc a b, ∀ u v,
        g.inner (q t) (P t u) (P t v) = g.inner (q a) u v := by
  obtain ⟨P, hPa, hPi, hP, hpair⟩ := s51 g hab hI hq hsub
  refine ⟨P, hPa, hPi, ?_, hpair⟩
  intro t ht u
  have hqt := hq.contMDiffAt (hI.mem_nhds (hsub ht))
  exact ⟨((hP t ht u).fFF hqt (mem_extChartAt_source _)).1,
    (hP t ht u).n13 hqt⟩
theorem bZL (g : RiemannianMetric n M)
    {q : ℝ → M} {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    {P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    (hPi : ∀ s ∈ Icc a b, (P s).IsInvertible)
    (hq : Ql 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (hP : ∀ u, Qf ℝ ∞ (af5 q (q t) (fun s => P s u)) t ∧
      afs g q (fun s => P s u) 1 t = 0)
    {J : (s : ℝ) → Qb (𝓡 n) (q s)}
    (hJ : Qi ℝ (af5 q (q t) J) t) :
    Qk (fun s => (P s).inverse (J s))
      ((P t).inverse (afs g q J 1 t)) t := by
  let L : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    fun s => mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (q t)) (q s)
  let Q : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    fun s => (L s).comp (P s)
  let A := crs (g.c7 (extChartAt (𝓡 n) (q t)).symm)
    ((extChartAt (𝓡 n) (q t)) ∘ q) t
  have hL : (L t).IsInvertible := isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)
  have hQ : Qf ℝ ∞ Q t := eJD fun u => (hP u).1
  have hQd : Qk Q (A.comp (Q t)) t := by
    apply s5T (hQ.differentiableAt (by simp))
    intro u
    have hd := jjL g hq (mem_extChartAt_source _)
      ((hP u).1.differentiableAt (by simp))
    change HasDerivAt (fun s => L s (P s u))
      (L t (afs g q (fun s => P s u) 1 t) + A (L t (P t u))) t at hd
    rw [(hP u).2, map_zero, zero_add] at hd
    exact hd
  let Y := fun s => (P s).inverse (J s)
  have hrep : Y =ᶠ[𝓝 t] fun s => (Q s).inverse (af5 q (q t) J s) := by
    filter_upwards [hq.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡 n) (q t)).mem_nhds (mem_extChartAt_source _))]
      with s hs
    have hLs : (L s).IsInvertible := isInvertible_mfderiv_extChartAt hs
    change (P s).inverse (J s) = ((L s).comp (P s)).inverse (L s (J s))
    rw [hLs.inverse_comp_apply_of_left, hLs.inverse_apply_self]
  have hY : Qi ℝ Y t := by
    have hi := ((hL.comp (hPi t ht)).contDiffAt_map_inverse (n := ∞)).comp t hQ
    exact ((hi.differentiableAt (by simp)).clm_apply hJ).congr_of_eventuallyEq hrep
  have hprod := hQd.clm_apply hY.hasDerivAt
  have heq : EqOn (fun s => Q s (Y s)) (af5 q (q t) J) (Icc a b) := by
    intro s hs
    change L s (P s ((P s).inverse (J s))) = L s (J s)
    rw [(hPi s hs).self_apply_inverse]
  have hd := hprod.hasDerivWithinAt.congr (fun s hs => (heq hs).symm) (heq ht).symm
  have hJd := jjL g hq (mem_extChartAt_source _) hJ
  have hval := (hd.derivWithin (uniqueDiffOn_Icc hab t ht)).symm.trans
    (hJd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht))
  have b0b : Q t (deriv Y t) = af5 q (q t) (afs g q J 1) t := by
    change A (Q t (Y t)) + Q t (deriv Y t) =
      L t (afs g q J 1 t) + A (L t (J t)) at hval
    have c8h : Q t (Y t) = L t (J t) := heq ht
    rw [c8h] at hval
    exact add_left_cancel (hval.trans (add_comm _ _))
  have hder : deriv Y t = (P t).inverse (afs g q J 1 t) := by
    apply (hPi t ht).injective
    rw [(hPi t ht).self_apply_inverse]
    exact hL.injective b0b
  exact hder ▸ hY.hasDerivAt
end PoincareMT.aOe
end
end
section
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
lemma sZI {R H : ℝ} (hH : 0 ≤ H)
    (hderiv : ∀ z ∈ Metric.ball 0 R, ‖fderiv ℝ g.jd z‖ ≤ H)
    {x y : Qa ℝ (Fin n)} (hx : x ∈ Metric.ball 0 R)
    (hy : y ∈ Metric.ball 0 R) :
    ‖g.jd x - g.jd y‖ ≤
      (H * Real.sqrt (2 * R)) * Real.sqrt ‖x - y‖ := by
  have zO := (convex_ball (0 : EuclideanSpace ℝ (Fin n)) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (g.afL z).differentiableAt (by simp))
    hderiv hy hx
  have hdiam : ‖x - y‖ ≤ 2 * R := by
    have hx' : ‖x‖ < R := mem_ball_zero_iff.mp hx
    have hy' : ‖y‖ < R := mem_ball_zero_iff.mp hy
    exact (norm_sub_le x y).trans (by linarith)
  have yT := Real.sqrt_le_sqrt hdiam
  have hdist : ‖x - y‖ ≤ Real.sqrt (2 * R) * Real.sqrt ‖x - y‖ := by
    calc
      _ = Real.sqrt ‖x - y‖ * Real.sqrt ‖x - y‖ :=
        (Real.mul_self_sqrt (norm_nonneg _)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right yT (Real.sqrt_nonneg _)
  calc
    _ ≤ H * ‖x - y‖ := zO
    _ ≤ H * (Real.sqrt (2 * R) * Real.sqrt ‖x - y‖) :=
      mul_le_mul_of_nonneg_left hdist hH
    _ = _ := by ring
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
theorem bHH (g : RiemannianMetric n M) (p : M)
    (v w : Qa ℝ (Fin n)) :
    g.c7 (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p p) v w =
      g.inner p v w := by
  have h := mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := p)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  change g.inner ((extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p p))
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p p) v)
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p p) w) = _
  have hvec (a : Qa ℝ (Fin n)) :
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p p) a = a :=
    congrArg (fun L => L a) h
  rw [hvec v, hvec w]
  exact congrArg (fun y => g.inner y v w)
    ((extChartAt (𝓡 n) p).left_inv (mem_extChartAt_source p))
theorem hg8 (g : RiemannianMetric n M) (p : M)
    {V : Set (Qa ℝ (Fin n))} (hV : V ∈ 𝓝 0) :
    ∃ r : ℝ, 0 < r ∧ {v | g.cV p v < r} ⊆ V := by
  let E := Qa ℝ (Fin n)
  let : Qg (Qb (𝓡 n) p) :=
    inferInstanceAs (Qg E)
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨c, hc, hbound⟩ := bVW
    (B := fun _ : E => (g.inner p : E →L[ℝ] E →L[ℝ] ℝ))
    (K := {(0 : E)}) isCompact_singleton continuousOn_const
    (fun _ _ v hv => g.pos p v hv)
  refine ⟨Real.sqrt c * ε, mul_pos (Real.sqrt_pos.mpr hc) hε, ?_⟩
  intro v hv
  apply hεV
  rw [Metric.mem_ball, dist_zero_right]
  have nW : Real.sqrt c * ‖(v : E)‖ ≤ g.cV p v := by
    have h := Real.sqrt_le_sqrt (hbound 0 (mem_singleton 0) v)
    simpa only [cV, Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg (v : E))] using! h
  have cQ := lt_of_le_of_lt nW hv
  exact (mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr hc)).mp cQ
theorem eHQ (g : RiemannianMetric n M) (p : M) :
    let E := EuclideanSpace ℝ (Fin n)
    let c := extChartAt (𝓡 n) p
    let B := g.c7 c.symm
    ∃ e : OpenPartialHomeomorph E M,
      (0 : E) ∈ e.source ∧ e 0 = p ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      (∀ v ∈ e.source, ∀ w : E,
        g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v v)
          (mfderiv (𝓡 n) (𝓡 n) e v w) = g.inner p v w) ∧
      (∃ r : ℝ, 0 < r ∧ {v : E | g.cV p v < r} ⊆ e.source) ∧
      ∃ Γ : E × ℝ → E × E,
        ContDiffOn ℝ ∞ Γ (e.source ×ˢ Ioo (-2 : ℝ) 2) ∧
        ∀ v ∈ e.source,
          Γ (v, 0) = (c p, v) ∧ c.symm (Γ (v, 1)).1 = e v ∧
          ∀ t ∈ Ioo (-2 : ℝ) 2,
            (Γ (v, t)).1 ∈ c.target ∧
            HasDerivAt (fun s => Γ (v, s)) (aMY B (Γ (v, t))) t := by
  let E := EuclideanSpace ℝ (Fin n)
  let c := extChartAt (𝓡 n) p
  let B := g.c7 c.symm
  have hU : IsOpen c.target := isOpen_extChartAt_target (I := 𝓡 n) p
  have hB : ContDiffOn ℝ ∞ B c.target := g.apf p
  have hinv : ∀ y ∈ c.target, (B y).IsInvertible :=
    fun y hy => g.aDh p hy
  have hsymm : ∀ y ∈ c.target, ∀ u v, B y u v = B y v u :=
    fun y _ u v => g.symm _ _ _
  obtain ⟨D⟩ := abq.nYt hU hB hinv hsymm
    (mem_extChartAt_target p)
  obtain ⟨f, hzero, cGA, hfD, hf, hfinv⟩ := D.jjC
  have hfzero : f 0 = c p := by rw [hfD]; exact D.nYx
  have htarget : f.target ⊆ c.target := by
    intro y hy
    have h := D.faW (cGA (f.map_target hy))
      (by norm_num : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2)
    rwa [D.fE5, ← hfD, f.right_inv hy] at h
  let e : OpenPartialHomeomorph E M := f.trans (chartAt E p).symm
  have hsource : e.source = f.source := by
    ext v
    constructor
    · exact fun hv => hv.1
    · intro hv
      refine ⟨hv, ?_⟩
      simpa [c, extChartAt_target] using htarget (f.map_source hv)
  have gn4 : ∀ v, e v = c.symm (f v) := fun _ => rfl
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
  refine ⟨e, hsource.symm ▸ hzero, ?_, dkA, eJd, ?_,
    g.hg8 p (e.open_source.mem_nhds (hsource.symm ▸ hzero)),
    (fun z => D.trajectory z.1 z.2), ?_, ?_⟩
  · rw [gn4, hfzero]
    exact c.left_inv (mem_extChartAt_source p)
  · intro v hv w
    have hvf : v ∈ f.source := hsource ▸ hv
    have hc := ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p).contMDiffAt
      (hU.mem_nhds (htarget (f.map_source hvf)))).mdifferentiableAt (by simp)
    have hfm : MDifferentiableAt (𝓡 n) (𝓡 n) f v :=
      mdifferentiableAt_iff_differentiableAt.mpr
        ((hf.contDiffAt (f.open_source.mem_nhds hvf)).differentiableAt (by simp))
    have hchain := mfderiv_comp v hc hfm
    rw [mfderiv_eq_fderiv] at hchain
    change mfderiv (𝓡 n) (𝓡 n) e v =
      (mfderiv (𝓡 n) (𝓡 n) c.symm (f v)).comp (fderiv ℝ (f : E → E) v) at hchain
    rw [hchain]
    change B (f v) (fderiv ℝ (f : E → E) v v) (fderiv ℝ (f : E → E) v w) = _
    rw [hfD, D.sX6 hU hB hinv hsymm (cGA hvf) w]
    exact g.bHH p v w
  · exact D.kOn.mono
      (Set.prod_mono (fun v hv => cGA (hsource ▸ hv)) Subset.rfl)
  · intro v hv
    have hvD := cGA (hsource ▸ hv)
    refine ⟨D.gob hvD, ?_, fun t ht =>
      ⟨D.faW hvD ht, D.eJg hvD ht⟩⟩
    rw [D.fE5, gn4, hfD]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 800000
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aei
variable {E : Type*} [Qg E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {k : ℕ}
def eJm : aei E k →L[ℝ]
    ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ :=
  (show aei E k →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ from
    { toFun := fun T =>
        { toMultilinearMap := toMultilinear T
          cont := (toMultilinear T).continuous_of_bound
            (Real.sqrt (∑ a : Fin k → Fin (Module.finrank ℝ E),
              (T (fun i => stdOrthonormalBasis ℝ E (a i))) ^ 2))
            (fun v => by
              simpa only [Real.norm_eq_abs] using
                fFe
                  (toMultilinear T) (stdOrthonormalBasis ℝ E) v) }
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }).toContinuousLinearMap
@[simp] theorem fE9 (T : aei E k) (a : Fin k → E) :
    eJm T a = T a := rfl
theorem fderiv_apply
    {P : Type*} [Qg P] [Qn ℝ P]
    {S : P → aei E k} {V : Fin k → P → E} {p : P}
    (hS : Qi ℝ S p) (hV : ∀ i, Qi ℝ (V i) p)
    (d : P) :
    fderiv ℝ (fun x => S x (fun i => V i x)) p d =
      (fderiv ℝ S p d) (fun i => V i p) +
        ∑ i, S p (Function.update (fun j => V j p) i (fderiv ℝ (V i) p d)) := by
  have hC := (eJm (E := E) (k := k)).hasFDerivAt.comp p hS.hasFDerivAt
  have h := hC.continuousMultilinearMap_apply (fun i => (hV i).hasFDerivAt)
  have he := congrArg (fun L => L d) h.fderiv
  simpa only [Function.comp_apply, fE9, ContinuousLinearMap.comp_apply,
    _root_.add_apply, sum_apply,
    ContinuousMultilinearMap.apply_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply] using he
end PoincareMT.aei
namespace PoincareMT.aO
open ah8
variable {n : ℕ} {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem aXU (D : aO g) (x : M) :
    D.aah 0 x = D.iQ x := by
  classical
  have hsum {ι : Type} [Fintype ι] {k : ℕ} (f : (Fin (k + 1) → ι) → ℝ) :
      (∑ a : Fin (k + 1) → ι, f a) =
        ∑ i : ι, ∑ a : Fin k → ι, f (Fin.cons i a) := by
    simpa only [Fintype.sum_prod_type] using
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => ι))
        (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)).symm
  unfold aah RiemannianMetric.acp
    aaC wX iQ
  apply congrArg Real.sqrt
  simp_rw [hsum]
  simp only [Fintype.sum_unique]
  rfl
theorem bdw
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T) (m : ℕ) :
    vX (D.aaC T m) := by
  induction m with
  | zero => exact hT
  | succ m ih => exact D.a3P ih
theorem sY8
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T) (a : M)
    {P : Type*} [Qg P] [Qn ℝ P]
    {q : P → Qa ℝ (Fin n)} {V : Fin k → P → Qa ℝ (Fin n)}
    {p : P} (hq : Qi ℝ q p)
    (hp : q p ∈ (extChartAt (𝓡 n) a).target)
    (hV : ∀ i, Qi ℝ (V i) p) (d : P) :
    fderiv ℝ (fun z => bSb a T
      ((extChartAt (𝓡 n) a).symm (q z)) (fun i => V i z)) p d =
      bSb a (D.j7 T)
        ((extChartAt (𝓡 n) a).symm (q p))
        (Fin.cons (fderiv ℝ q p d) (fun i => V i p)) +
      ∑ i, bSb a T ((extChartAt (𝓡 n) a).symm (q p))
        (Function.update (fun j => V j p) i
          (aco
            (fun z => D.bZ4 a ((extChartAt (𝓡 n) a).symm z))
            q (V i) d p)) := by
  classical
  let c := extChartAt (𝓡 n) a
  let S := fun z => c75 hT a (c.symm z)
  have hS : Qi ℝ S (q p) :=
    (dx8 hT a hp).differentiableAt (by simp)
  have hSp : Qi ℝ (S ∘ q) p := hS.comp p hq
  have hprod := aei.fderiv_apply hSp hV d
  have hchain := congrArg (fun L => L d) (hS.hasFDerivAt.comp p hq.hasFDerivAt).fderiv
  simp only [ContinuousLinearMap.comp_apply] at hchain
  rw [hchain] at hprod
  have heval := aei.gom hS (fun i => V i p) (fderiv ℝ q p d)
  rw [← heval] at hprod
  have hx : c.symm (q p) ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) a).baseSet := by
    simpa only [c, extChartAt_source, TangentBundle.trivializationAt_baseSet] using c.map_target hp
  have hcov := D.jjO hT a hx
    (fderiv ℝ q p d) (fun i => V i p)
  have hcenter : c (c.symm (q p)) = q p := c.right_inv hp
  change bSb a (D.j7 T) (c.symm (q p))
      (Fin.cons (fderiv ℝ q p d) (fun i => V i p)) =
    fderiv ℝ (fun z => bSb a T (c.symm z) (fun i => V i p))
      (c (c.symm (q p))) (fderiv ℝ q p d) - _ at hcov
  rw [hcenter] at hcov
  simp only [Function.comp_apply, S, cYG] at hprod
  rw [hprod, hcov]
  have aFt (i : Fin k) :
      bSb a T (c.symm (q p))
        (Function.update (fun j => V j p) i
          (aco (fun z => D.bZ4 a (c.symm z)) q (V i) d p)) =
      bSb a T (c.symm (q p))
        (Function.update (fun j => V j p) i (fderiv ℝ (V i) p d)) +
      bSb a T (c.symm (q p))
        (Function.update (fun j => V j p) i
          (D.bZ4 a (c.symm (q p))
            (fderiv ℝ q p d) (V i p))) := by
    simpa only [S, aei.toMultilinear_apply, cYG,
      bp4] using
      (aei.toMultilinear (S (q p))).map_update_add (fun j => V j p) i
        (fderiv ℝ (V i) p d)
        (D.bZ4 a (c.symm (q p)) (fderiv ℝ q p d) (V i p))
  dsimp only [c] at aFt
  simp_rw [aFt]
  rw [Finset.sum_add_distrib]
  ring
end PoincareMT.aO
namespace PoincareMT.aO
open ah8 abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
@[simp] theorem kOB (a v x : EuclideanSpace ℝ (Fin n)) :
    aOj a v x = v := by
  unfold aOj
  rw [TangentBundle.symmL_model_space]
  rfl
@[simp] theorem dNm {k : ℕ}
    (T : r6 n (Qa ℝ (Fin n)) k)
    (a x : Qa ℝ (Fin n)) (v : Fin k → Qa ℝ (Fin n)) :
    bSb a T x v = T x v := by
  simp only [bSb, kOB]
theorem gog (D : aO g)
    (a x : Qa ℝ (Fin n)) :
    D.bZ4 a x = aaZ g.jd x := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [D.goo a (by simp)]
  have hc : aOj a v = fun _ => v := by
    funext z
    exact kOB a v z
  simp only [azr, aiR,
    kOB, hc, TangentBundle.continuousLinearMapAt_model_space]
  change D.connection (fun _ => v) x u = _
  exact D.bbL x u v
theorem c76
    {P : Type*} [Qg P] [Qn ℝ P]
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (q V : P → Qa ℝ (Fin n)) (d p : P) :
    afs g q V d p =
      aco (aaZ g.jd) q V d p := by
  change (mfderiv (𝓡 n) (𝓡 n) id (q p)).inverse
    (aco (aaZ (g.c7 id)) q
      (fun z => mfderiv (𝓡 n) (𝓡 n) id (q z) (V z)) d p) = _
  simp only [mfderiv_id, ContinuousLinearMap.inverse_id]
  have d7 : g.c7 id = g.jd := by
    funext x
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp [RiemannianMetric.c7, RiemannianMetric.jd]
    rfl
  rw [d7]
  rfl
theorem dNo
    (D : aO g) {k : ℕ}
    {T : r6 n (Qa ℝ (Fin n)) k}
    (hT : vX T)
    {P : Type*} [Qg P] [Qn ℝ P]
    {q : P → Qa ℝ (Fin n)} {V : Fin k → P → Qa ℝ (Fin n)}
    {p : P} (hq : Qi ℝ q p)
    (hV : ∀ i, Qi ℝ (V i) p) (d : P) :
    fderiv ℝ (fun z => T (q z) (fun i => V i z)) p d =
      D.j7 T (q p)
        (Fin.cons (fderiv ℝ q p d) (fun i => V i p)) +
      ∑ i, T (q p) (Function.update (fun j => V j p) i
        (afs g q (V i) d p)) := by
  have h := D.sY8 hT (0 : Qa ℝ (Fin n))
    hq (by simp) hV d
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    id_eq, dNm, D.gog,
    c76] using h
theorem cYF (D : aO g) :
    vX D.wX := by
  constructor
  · intro x
    exact D.bRY x
  · intro U hU X hX x hx
    have hXi (i : Fin 4) : Qf ℝ ∞ (X i) x := by
      have h := (contMDiffAt_totalSpace.mp ((hX i).contMDiffAt (hU.mem_nhds hx))).2
      simpa using contMDiffAt_iff_contDiffAt.mp h
    have hB := g.afL x
    have hΓ := aOg hB (g.akx x)
    have hΓd := hΓ.fderiv_right (m := ∞) (by simp)
    have kq : Qf ℝ ∞
        (fun y => aWd (aaZ g.jd) y
          (X 0 y) (X 1 y) (X 3 y)) x := by
      unfold aWd
      have h₁ := ((hΓd.clm_apply (hXi 0)).clm_apply (hXi 1)).clm_apply (hXi 3)
      have h₂ := ((hΓd.clm_apply (hXi 1)).clm_apply (hXi 0)).clm_apply (hXi 3)
      have h₃ := (hΓ.clm_apply (hXi 0)).clm_apply ((hΓ.clm_apply (hXi 1)).clm_apply (hXi 3))
      have h₄ := (hΓ.clm_apply (hXi 1)).clm_apply ((hΓ.clm_apply (hXi 0)).clm_apply (hXi 3))
      exact ((h₁.sub h₂).add h₃).sub h₄
    have heq : (fun y => D.wX y (fun i => X i y)) =
        fun y => g.jd y
          (aWd (aaZ g.jd) y
            (X 0 y) (X 1 y) (X 3 y)) (X 2 y) := by
      funext y
      change g.inner y (D.curvature y (X 0 y) (X 1 y) (X 3 y)) (X 2 y) = _
      rw [← fa4 D,
        dxM
          ((aOg (g.afL y)
            (g.akx y)).differentiableAt (by simp))]
      rfl
    rw [heq]
    exact (contMDiffAt_iff_contDiffAt.mpr
      ((hB.clm_apply kq).clm_apply (hXi 2))).contMDiffWithinAt
theorem nYM
    (D : aO g) (m : ℕ)
    {P : Type*} [Qg P] [Qn ℝ P]
    {q : P → Qa ℝ (Fin n)}
    {V : Fin (4 + m) → P → Qa ℝ (Fin n)}
    {p : P} (hq : Qi ℝ q p)
    (hV : ∀ i, Qi ℝ (V i) p) (d : P) :
    fderiv ℝ (fun z => D.aaC D.wX m
      (q z) (fun i => V i z)) p d =
      D.aaC D.wX (m + 1) (q p)
        (Fin.cons (fderiv ℝ q p d) (fun i => V i p)) +
      ∑ i, D.aaC D.wX m (q p)
        (Function.update (fun j => V j p) i
          (afs g q (V i) d p)) := by
  exact D.dNo
    (D.bdw D.cYF m)
    hq hV d
end PoincareMT.aO
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.abq
open ah8
variable {P E : Type*} [Qg P] [Qn ℝ P]
  [Qg E] [Qn ℝ E]
theorem sZj
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {q V : P → E} {p : P}
    (hq : Qf ℝ 2 q p) (hV : Qf ℝ 2 V p)
    (hΓ : Qi ℝ Γ (q p)) (t s : P)
    (hpar : aco Γ q V t =ᶠ[𝓝 p] fun _ => 0) :
    aco Γ q (aco Γ q V s) t p =
      aWd Γ (q p) (fderiv ℝ q p t) (fderiv ℝ q p s) (V p) := by
  have h := fEj hq hV hΓ t s
  rw [b4D Γ q hpar s, kL9, sub_zero] at h
  exact h
theorem jjH [CompleteSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {q V : P → E}
    {T : P → E →L[ℝ] E} {p d : P}
    (hV : Qi ℝ V p)
    (hT : Qi ℝ T p) (hTi : (T p).IsInvertible)
    (hpar : fderiv ℝ T p d = -(Γ (q p) (fderiv ℝ q p d)).comp (T p)) :
    fderiv ℝ (fun z => (T z).inverse (V z)) p d =
      (T p).inverse (aco Γ q V d p) := by
  let Y : P → E := fun z => (T z).inverse (V z)
  have hi : Qi ℝ (fun z => (T z).inverse) p :=
    ((hTi.contDiffAt_map_inverse (n := 1)).differentiableAt (by norm_num)).comp p hT
  have hY : Qi ℝ Y p := hi.clm_apply hV
  have iJ : ∀ᶠ z in 𝓝 p, (T z).IsInvertible := by
    obtain ⟨e, he⟩ := hTi
    have h := e.nhds
    rw [he] at h
    exact hT.continuousAt.preimage_mem_nhds h
  have heq : (fun z => T z (Y z)) =ᶠ[𝓝 p] V := by
    filter_upwards [iJ] with z hz
    exact hz.self_apply_inverse _
  have hd := (hT.hasFDerivAt.clm_apply hY.hasFDerivAt).fderiv
  have hval := congrArg (fun L : P →L[ℝ] E => L d) (heq.fderiv_eq.symm.trans hd)
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, hpar, neg_apply,
    Y, hTi.self_apply_inverse] at hval
  apply hTi.injective
  rw [hTi.self_apply_inverse]
  change T p (fderiv ℝ Y p d) = _
  rw [aco, hval]
  abel
theorem sZk [CompleteSpace E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {q V : P → E}
    {T : P → E →L[ℝ] E} {p : P}
    (hq : Qf ℝ ∞ q p) (hV : Qf ℝ ∞ V p)
    (hΓ : Qf ℝ ∞ Γ (q p))
    (hT : Qi ℝ T p) (hTi : (T p).IsInvertible)
    (t s : P)
    (sZl : fderiv ℝ T p t = -(Γ (q p) (fderiv ℝ q p t)).comp (T p))
    (sZm : aco Γ q V t =ᶠ[𝓝 p] fun _ => 0) :
    fderiv ℝ (fun z => (T z).inverse (aco Γ q V s z)) p t =
      (T p).inverse
        (aWd Γ (q p) (fderiv ℝ q p t) (fderiv ℝ q p s) (V p)) := by
  rw [jjH
    ((dxL hΓ hq hV s).differentiableAt (by simp)) hT hTi sZl]
  rw [sZj
    (hq.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (hV.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (hΓ.differentiableAt (by simp)) t s sZm]
end PoincareMT.abq
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem og.comp_mul {γ : ℝ → M} {s : Set ℝ}
    (hγ : g.og γ s) (a : ℝ) :
    g.og (fun t => γ (a * t)) ((fun t => a * t) ⁻¹' s) := by
  intro t ht
  obtain ⟨p, q, w, hlocal⟩ := hγ (a * t) ht
  refine ⟨p, fun u => q (a * u), fun u => a • w (a * u), ?_⟩
  have hcont : ContinuousAt (fun u : ℝ => a * u) t := by fun_prop
  filter_upwards [hcont.preimage_mem_nhds hlocal] with u hu
  have zW := hu.2.2.1.prodMk hu.2.2.2
  have hd := abq.goa
    (B := g.c7 (extChartAt (𝓡 n) p).symm)
    (c := a) (t := u) zW
  exact ⟨hu.1, hu.2.1, hd.fst, hd.snd⟩
theorem jjx [T2Space M]
    (p : M) {R : ℝ}
    (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (e : Qa ℝ (Fin n) → M)
    (hexp : ∀ v ∈ Metric.ball 0 R, ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
      g.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = p ∧
      Qk (fun t => extChartAt (𝓡 n) p (γ t)) (L v) 0 ∧ γ 1 = e v)
    {v : Qa ℝ (Fin n)}
    {ε : ℝ} (hε : 0 < ε) {γ : ℝ → M}
    (hγ : g.og γ (Ioo (-ε) (1 + ε))) (hp : γ 0 = p)
    (hd : Qk (fun t => extChartAt (𝓡 n) p (γ t)) (L v) 0)
    {t : ℝ} (ht : t ∈ Ioo (-ε) (1 + ε))
    (htv : t • v ∈ Metric.ball 0 R) : e (t • v) = γ t := by
  obtain ⟨δ, hδ, η, hη, hη0, hηd, hη1⟩ := hexp (t • v) htv
  have jg : g.og (fun u => γ (t * u)) (Icc (0 : ℝ) 1) := by
    intro u hu
    apply hγ.comp_mul t u
    change t * u ∈ Ioo (-ε) (1 + ε)
    simpa only [smul_eq_mul, mul_comm] using
      (convex_Ioo (-ε) (1 + ε)).smul_mem_of_zero_mem
        (by constructor <;> linarith) ht hu
  have hη' : g.og η (Icc (0 : ℝ) 1) := by
    intro u hu
    exact hη u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hd' : Qk (fun u => extChartAt (𝓡 n) p (γ (t * u)))
      (t • L v) 0 := by
    have hdc : Qk (fun u => extChartAt (𝓡 n) p (γ u)) (L v) (t * 0) := by
      simpa only [mul_zero] using hd
    simpa only [mul_one, Function.comp_def] using
      hdc.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul t)
  have heq := jg.b4f hη' (convex_Icc _ _).isPreconnected
    (t₀ := 0) (by simp) p (by simpa only [mul_zero, hp] using mem_extChartAt_source p)
    (by simpa only [mul_zero, hp] using hη0.symm)
    (by rw [hd'.deriv, hηd.deriv, map_smul])
  simpa only [mul_one, hη1] using (heq 1 (by simp)).self_of_nhds.symm
theorem nYu [T2Space M]
    (p : M) {R : ℝ}
    (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (e : Qa ℝ (Fin n) → M)
    (hexp : ∀ v ∈ Metric.ball 0 R, ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
      g.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = p ∧
      Qk (fun t => extChartAt (𝓡 n) p (γ t)) (L v) 0 ∧ γ 1 = e v)
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) :
    g.og (fun t : ℝ => e (t • v)) {t : ℝ | t • v ∈ Metric.ball 0 R} := by
  intro t ht
  have hc : ContinuousAt (fun u : ℝ => u • v) t := by fun_prop
  have hdomain : ∀ᶠ u in 𝓝 t, u • v ∈ Metric.ball 0 R :=
    hc.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ht)
  by_cases ht0 : t = 0
  · subst t
    obtain ⟨ε, hε, γ, hγ, hp, hd, _⟩ := hexp v hv
    have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
    obtain ⟨q, x, w, hlocal⟩ := hγ 0 h0
    refine ⟨q, x, w, ?_⟩
    filter_upwards [hlocal, hdomain, isOpen_Ioo.mem_nhds h0] with u hu huv huI
    exact ⟨(jjx p L e hexp hε hγ hp hd huI huv).trans
      hu.1, hu.2⟩
  · obtain ⟨ε, hε, γ, hγ, hp, hd, _⟩ := hexp (t • v) ht
    have h1 : (1 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
    have htime : t⁻¹ * t ∈ Ioo (-ε) (1 + ε) := by simpa [ht0] using h1
    obtain ⟨q, x, w, hlocal⟩ := hγ.comp_mul t⁻¹ t htime
    have hc' : ContinuousAt (fun u : ℝ => t⁻¹ * u) t := by fun_prop
    have iJ := hc'.preimage_mem_nhds (isOpen_Ioo.mem_nhds htime)
    refine ⟨q, x, w, ?_⟩
    filter_upwards [hlocal, hdomain, iJ] with u hu huv huI
    have jg : (t⁻¹ * u) • (t • v) = u • v := by
      rw [smul_smul, mul_right_comm, inv_mul_cancel₀ ht0, one_mul]
    have heq := jjx p L e hexp hε hγ hp hd huI
      (by simpa only [jg] using huv)
    rw [jg] at heq
    exact ⟨heq.trans hu.1, hu.2⟩
theorem dMs [T2Space M]
    (g : RiemannianMetric n M) (p : M) {R : ℝ} (hR : 0 < R)
    (hcompact : IsCompact (closure (g.ball p R))) :
    let E := EuclideanSpace ℝ (Fin n)
    let c := extChartAt (𝓡 n) p
    ∃ L : E ≃L[ℝ] E, ∃ e : E → M,
      (∀ v w, g.c7 c.symm (c p) (L v) (L w) = inner ℝ v w) ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R) ∧ e 0 = p ∧
      HasFDerivAt (fun v => c (e v)) L.toContinuousLinearMap 0 ∧
      ∀ v ∈ Metric.ball 0 R,
        g.og (fun t : ℝ => e (t • v))
          {t : ℝ | t • v ∈ Metric.ball 0 R} ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          g.cV (e (t • v))
            (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun u : ℝ => e (u • v)) t 1) = ‖v‖ ∧
          g.edist p (e (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t := by
  dsimp only
  obtain ⟨L, e, hL, he, he0, hed, ow⟩ :=
    g.sX9 p hR hcompact
  have hexp : ∀ v ∈ Metric.ball 0 R, ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
      g.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = p ∧
      HasDerivAt (fun t => extChartAt (𝓡 n) p (γ t)) (L v) 0 ∧ γ 1 = e v := by
    intro v hv
    obtain ⟨ε, hε, γ, hγ, hp, hd, j6, _⟩ := ow v hv
    exact ⟨ε, hε, γ, hγ, hp, hd, j6⟩
  refine ⟨L, e, hL, he, he0, hed, ?_⟩
  intro v hv
  obtain ⟨ε, hε, γ, hγ, hp, hd, _, oM, hdist⟩ := ow v hv
  have htime {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Ioo (-ε) (1 + ε) := by
    constructor <;> linarith [ht.1, ht.2]
  have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t • v ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans_lt (by simpa using hv)
  have acP {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      (fun u : ℝ => e (u • v)) =ᶠ[𝓝 t] γ := by
    have hc : ContinuousAt (fun u : ℝ => u • v) t := by fun_prop
    filter_upwards [isOpen_Ioo.mem_nhds (htime ht),
      hc.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hmem ht))] with u hu huv
    exact jjx p L e hexp hε hγ hp hd hu huv
  constructor
  · exact nYu p L e hexp hv
  · intro t ht
    have hgeq := acP ht
    have hpoint : e (t • v) = γ t := hgeq.self_of_nhds
    constructor
    · have god := hgeq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n)
      change g.cV (e (t • v))
        ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun u : ℝ => e (u • v)) t)
          (1 : ℝ)) = ‖v‖
      unfold cV
      change Real.sqrt (g.inner (e (t • v))
        ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun u : ℝ => e (u • v)) t) (1 : ℝ))
        ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun u : ℝ => e (u • v)) t) (1 : ℝ))) = ‖v‖
      simp only [TangentSpace] at god ⊢
      rw [god, hpoint]
      exact oM t (htime ht)
    · rw [hpoint]
      simpa only [abs_of_nonneg ht.1] using hdist t (htime ht)
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
theorem em4
    {e : Qa ℝ (Fin n) → M} (v w : Qa ℝ (Fin n)) (t : ℝ)
    (he : Qx (𝓡 n) (𝓡 n) e (t • v)) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (t • (v + s • w))) 0 1 =
      mfderiv (𝓡 n) (𝓡 n) e (t • v) (t • w) := by
  have w8 : Qk (fun s : ℝ => t • (v + s • w)) (t • w) 0 := by
    simpa only [one_smul, id_eq, Pi.smul_apply] using!
      (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v).const_smul t
  have he' : Qx (𝓡 n) (𝓡 n) e (t • (v + (0 : ℝ) • w)) := by
    simpa using he
  have hd := mfderiv_comp 0 he' w8.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at hd
  have hd1 := congrArg (fun L => L 1) hd
  rw [zero_smul, add_zero] at hd1
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (t • (v + s • w))) 0 1 =
    mfderiv (𝓡 n) (𝓡 n) e (t • v)
      (fderiv ℝ (fun s : ℝ => t • (v + s • w)) 0 1) at hd1
  rw [fderiv_eq_smul_deriv, one_smul, w8.deriv] at hd1
  exact hd1
theorem dMn
    (e : Qa ℝ (Fin n) → M) (v w : Qa ℝ (Fin n)) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e ((0 : ℝ) • (v + s • w))) 0 1 = 0 := by
  have hconst : (fun s : ℝ => e ((0 : ℝ) • (v + s • w))) = fun _ : ℝ => e 0 := by
    funext s
    rw [zero_smul]
  rw [hconst, mfderiv_const]
  rfl
theorem d2X
    {e : Qa ℝ (Fin n) → M} (v w : Qa ℝ (Fin n))
    (he : Qx (𝓡 n) (𝓡 n) e v) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e ((1 : ℝ) • (v + s • w))) 0 1 =
      mfderiv (𝓡 n) (𝓡 n) e v w := by
  have h := em4 v w 1 (by simpa using he)
  rw [show (1 : ℝ) • v = v from one_smul ℝ v,
    show (1 : ℝ) • w = w from one_smul ℝ w] at h
  exact h
theorem glx
    (g : RiemannianMetric n M)
    {e : EuclideanSpace ℝ (Fin n) → M}
    (he : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e 0) (v w : EuclideanSpace ℝ (Fin n)) :
    let γ : ℝ → M := fun t => e (t • v)
    let J : (t : ℝ) → TangentSpace (𝓡 n) (γ t) :=
      fun t => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (t • (v + s • w))) 0 1
    ah8.afs g γ J 1 0 =
      mfderiv (𝓡 n) (𝓡 n) e 0 w := by
  let c := extChartAt (𝓡 n) (e 0)
  let q := c ∘ e
  let γ : ℝ → M := fun t => e (t • v)
  let J : (t : ℝ) → TangentSpace (𝓡 n) (γ t) :=
    fun t => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (t • (v + s • w))) 0 1
  let V : ℝ → EuclideanSpace ℝ (Fin n) := fun t => t • fderiv ℝ q (t • v) w
  have hq : ContDiffAt ℝ ∞ q 0 :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (mem_chart_source _ _)).comp 0 he)
  have iJ : ∀ᶠ t : ℝ in 𝓝 0,
      MDifferentiableAt (𝓡 n) (𝓡 n) e (t • v) ∧ e (t • v) ∈ c.source := by
    have hdiff := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
      (he.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
    have hsource := he.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡 n) (e 0)).mem_nhds
        (mem_extChartAt_source (I := 𝓡 n) (e 0)))
    have w8 : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      have h : Continuous (fun t : ℝ => t • v) := by fun_prop
      have h' := h.continuousAt (x := (0 : ℝ))
      change Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) at h'
      rw [zero_smul] at h'
      exact h'
    filter_upwards [w8 (hdiff.and hsource)] with t ht
    exact ⟨ht.1.mdifferentiableAt (by simp), ht.2⟩
  have dkB : (fun t => mfderiv (𝓡 n) (𝓡 n) c (γ t) (J t)) =ᶠ[𝓝 0] V := by
    filter_upwards [iJ] with t ht
    have hd := mfderiv_comp (t • v)
      (mdifferentiableAt_extChartAt (by simpa only [c, extChartAt_source] using ht.2)) ht.1
    rw [mfderiv_eq_fderiv] at hd
    change mfderiv (𝓡 n) (𝓡 n) c (e (t • v))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (t • (v + s • w))) 0 1) = _
    rw [em4 v w t ht.1]
    have hd1 := congrArg (fun L => L (t • w)) hd
    change mfderiv (𝓡 n) (𝓡 n) c (e (t • v))
      (mfderiv (𝓡 n) (𝓡 n) e (t • v) (t • w)) = V t
    change fderiv ℝ q (t • v) (t • w) =
      mfderiv (𝓡 n) (𝓡 n) c (e (t • v))
        (mfderiv (𝓡 n) (𝓡 n) e (t • v) (t • w)) at hd1
    rw [← hd1]
    exact map_smul _ _ _
  have hF : DifferentiableAt ℝ (fun t : ℝ => fderiv ℝ q (t • v) w) 0 := by
    have h : ContDiffAt ℝ ∞ (fun x => fderiv ℝ q x w) 0 :=
      (hq.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have h' : ContDiffAt ℝ ∞ (fun x => fderiv ℝ q x w) ((0 : ℝ) • v) := by
      simpa using h
    exact (h'.comp (f := fun t : ℝ => t • v) 0
      (by fun_prop)).differentiableAt (by simp)
  have hV : HasDerivAt V (fderiv ℝ q 0 w) 0 := by
    simpa only [Pi.smul_apply, id_eq, one_smul, zero_smul, zero_add, V] using!
      (hasDerivAt_id (0 : ℝ)).smul hF.hasDerivAt
  change ah8.afs g γ J 1 0 = _
  unfold ah8.afs
  have hγ0 : γ 0 = e 0 := by simp [γ]
  rw [hγ0]
  change (mfderiv (𝓡 n) (𝓡 n) c (e 0)).inverse
    (ah8.aco
      (abq.aaZ (g.c7 c.symm))
      (c ∘ γ) (fun t => mfderiv (𝓡 n) (𝓡 n) c (γ t) (J t)) 1 0) = _
  rw [ah8.b4D _ _ dkB,
    ah8.aco]
  have hV0 : V 0 = 0 := by simp [V]
  rw [hV0, map_zero, add_zero, fderiv_eq_smul_deriv, one_smul, hV.deriv]
  have hd := mfderiv_comp 0 (mdifferentiableAt_extChartAt (mem_chart_source _ _))
    (he.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  have hdw := congrArg (fun L => L w) hd
  change fderiv ℝ q 0 w = mfderiv (𝓡 n) (𝓡 n) c (e 0)
    (mfderiv (𝓡 n) (𝓡 n) e 0 w) at hdw
  rw [hdw]
  exact (isInvertible_mfderiv_extChartAt (I := 𝓡 n)
    (mem_extChartAt_source (e 0))).inverse_apply_self _
theorem kOs
    (g : RiemannianMetric n M)
    {e : EuclideanSpace ℝ (Fin n) → M}
    (he : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e 0)
    (hnorm : ∀ v w, g.c7 e 0 v w = inner ℝ v w)
    (v w : EuclideanSpace ℝ (Fin n)) :
    let γ : ℝ → M := fun t => e (t • v)
    let J : (t : ℝ) → TangentSpace (𝓡 n) (γ t) :=
      fun t => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (t • (v + s • w))) 0 1
    g.cV (γ 0) (ah8.afs g γ J 1 0) = ‖w‖ := by
  dsimp only
  rw [g.glx he v w]
  change Real.sqrt (g.inner (e ((0 : ℝ) • v))
    (mfderiv (𝓡 n) (𝓡 n) e 0 w) (mfderiv (𝓡 n) (𝓡 n) e 0 w)) = ‖w‖
  rw [zero_smul]
  have h := hnorm w w
  change g.inner (e 0) (mfderiv (𝓡 n) (𝓡 n) e 0 w)
    (mfderiv (𝓡 n) (𝓡 n) e 0 w) = inner ℝ w w at h
  rw [h, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.atf
variable {n : ℕ}
theorem s4A (f : Qa ℝ (Fin n) → ℝ)
    (x : Qa ℝ (Fin n)) (i : Fin n) :
    _root_.gradient f x i = fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
    (x := EuclideanSpace.basisFun (Fin n) ℝ i) (y := fderiv ℝ f x)
  simpa only [gradient, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] using h
theorem jkw {f : Qa ℝ (Fin n) → ℝ}
    (hf : Qm ℝ ∞ f) : Qm ℝ ∞ (_root_.gradient f) := by
  exact (InnerProductSpace.toDual ℝ (Qa ℝ (Fin n))).symm.contDiff.comp
    (hf.fderiv_right (by simp))
theorem s4B {f : Qa ℝ (Fin n) → ℝ}
    (hf : Qm ℝ ∞ f) (x : Qa ℝ (Fin n)) :
    Poincare.acI.Interior.Kernel.cGD (fderiv ℝ (fderiv ℝ f) x) =
      ∑ i, fderiv ℝ (fun y => _root_.gradient f y i) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  rw [Poincare.acI.Interior.Kernel.n1D (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [s4A]
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h := (hdf.differentiable (by simp) x).hasFDerivAt
  have heval := (ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.basisFun (Fin n) ℝ i)).hasFDerivAt.comp x h
  exact (congrArg (fun L => L (EuclideanSpace.basisFun (Fin n) ℝ i)) heval.fderiv).symm
end PoincareMT.atf
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem n1B (D : aO g)
    (f : Qa ℝ (Fin n) → ℝ) (x : Qa ℝ (Fin n)) :
    g.a7y x (_root_.gradient f x) =
      g.zR id x • D.gradient f x := by
  have ays : innerSL ℝ (_root_.gradient f x) = fderiv ℝ f x := toDual_gradient
  have hg : D.gradient f x = (g.jd x).inverse (fderiv ℝ f x) := by
    unfold aO.gradient
    have hm : mvfderiv (𝓡 n) f x = fderiv ℝ f x := by
      ext v
      simp [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
      rfl
    rw [hm]
    rfl
  simp only [RiemannianMetric.a7y, smul_apply,
    ContinuousLinearMap.comp_apply, ays, hg]
theorem n1A (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ} (hf : Qm ℝ ∞ f)
    (x : Qa ℝ (Fin n)) :
    g.zR id x * D.laplacian f x =
      ∑ i, fderiv ℝ (fun y =>
        (g.a7y y (_root_.gradient f y)) i) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  rw [D.jgM (hf.contDiffAt)]
  simp only [D.n1B]
  rfl
theorem s33 (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ} (hf : Qm ℝ ∞ f)
    (x : Qa ℝ (Fin n)) :
    Poincare.acI.Interior.Kernel.cGD (fderiv ℝ (fderiv ℝ f) x) =
      g.zR id x * D.laplacian f x +
        ∑ i, fderiv ℝ (fun y =>
          ((ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) -
            g.a7y y) (_root_.gradient f y)) i) x
          (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  have oR := atf.jkw hf
  have aqc := g.hlE.clm_apply oR
  have hdiff (i : Fin n) :
      fderiv ℝ (fun y =>
        ((ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) -
          g.a7y y) (_root_.gradient f y)) i) x =
        fderiv ℝ (fun y => _root_.gradient f y i) x -
          fderiv ℝ (fun y =>
            (g.a7y y (_root_.gradient f y)) i) x := by
    have hg := ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp oR).differentiable (by simp) x
    have ha := ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp aqc).differentiable (by simp) x
    simpa only [sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
      Function.comp_def, EuclideanSpace.coe_proj] using fderiv_fun_sub hg ha
  rw [atf.s4B hf,
    D.n1A hf]
  simp_rw [hdiff, sub_apply]
  rw [Finset.sum_sub_distrib]
  ring
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace PoincareMT.atf
variable {n : ℕ}
theorem kPb :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : Qa ℝ (Fin n), ∀ ρ : ℝ, 0 < ρ →
      ∃ η : Qa ℝ (Fin n) → ℝ,
        Qm ℝ ∞ η ∧ Qs η ∧
        tsupport η ⊆ Metric.closedBall z ρ ∧ (∀ x, η x ∈ Icc 0 1) ∧
        (∀ x ∈ Metric.closedBall z (ρ / 2), η x = 1) ∧
        (∀ x, ‖fderiv ℝ η x‖ ≤ A / ρ) := by
  obtain ⟨A, _, hA, _, kPc, _⟩ :=
    Poincare.acI.Interior.jj5
      (E := Qa ℝ (Fin n))
  refine ⟨A, hA, fun z ρ hρ => ?_⟩
  let χ := Poincare.acI.Interior.be7 (E := Qa ℝ (Fin n))
  let η := Poincare.acI.Interior.ceU χ z ρ
  refine ⟨η, Poincare.acI.Interior.gow χ.contDiff z ρ,
    Poincare.acI.Interior.kPd hρ z,
    Poincare.acI.Interior.hjg hρ z,
    Poincare.acI.Interior.gox z ρ, ?_, ?_⟩
  · intro x hx
    apply χ.one_of_mem_closedBall
    change dist (ρ⁻¹ • (x - z)) 0 ≤ (1 / 2 : ℝ)
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),
      ← div_eq_inv_mul, div_le_iff₀ hρ]
    have hx' : ‖x - z‖ ≤ ρ / 2 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    linarith
  · exact Poincare.acI.Interior.jj6 χ.contDiff hρ kPc z
theorem s1r (hn : 2 ≤ n)
    {a b P : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hP : 0 ≤ P) :
    ∃ q : ℝ≥0, (q : ℝ) = 2 * n / (n - 1) ∧ 2 < q ∧
      ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ R : ℝ, 0 < R →
        ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g),
          (∀ x ∈ Metric.ball 0 R, ∀ v : Qa ℝ (Fin n),
            a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
              g.jd x v v ≤ b * ‖v‖ ^ 2) →
          ∀ z : Qa ℝ (Fin n), ∀ ρ : ℝ, 0 < ρ →
            Metric.closedBall z ρ ⊆ Metric.ball 0 R →
          ∀ f : Qa ℝ (Fin n) → ℝ, Qm ℝ ∞ f → (∀ x, 0 < f x) →
          ∀ p κ : ℝ, 1 ≤ p → 0 ≤ κ →
            (∀ η : Qa ℝ (Fin n) → ℝ, Qm ℝ ∞ η →
              Qs η → tsupport η ⊆ Metric.ball 0 R →
              (∫ x, g.inner x (D.gradient (fun y => η y * f y ^ p) x)
                (D.gradient (fun y => η y * f y ^ p) x) ∂g.e6) ≤
                P * p ^ 2 * (κ * (∫ x, η x ^ 2 * (f x ^ p) ^ 2 ∂g.e6) +
                  ∫ x, (f x ^ p) ^ 2 *
                    g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6)) →
            (eLpNorm (fun x => f x ^ p) q
              (volume.restrict (Metric.closedBall z (ρ / 2)))).toReal ^ 2 ≤
              C * R * p ^ 2 * (κ + (A / ρ) ^ 2 / a) *
                ∫ x in Metric.closedBall z ρ, (f x ^ p) ^ 2 := by
  obtain ⟨q, hqeq, hq, S, hS, eoq⟩ := s1s hn ha hb
  obtain ⟨A, hA, j8⟩ := kPb (n := n)
  refine ⟨q, hqeq, hq, S * P * Real.sqrt (b ^ n), A, by positivity, hA,
    fun R hR g D hell z ρ hρ hball f hf hpos p κ hp hκ zQ => ?_⟩
  obtain ⟨η, hη, hηc, hηS, cel, hone, hderiv⟩ := j8 z ρ hρ
  have hfp : Qm ℝ ∞ (fun x => f x ^ p) := contMDiff_iff_contDiff.mp
    (aO.d3P (contMDiff_iff_contDiff.mpr hf) hpos p)
  have nZ9 : Qm ℝ ∞ (fun x => η x * f x ^ p) := hη.mul hfp
  have n0a : Qs (fun x => η x * f x ^ p) := hηc.mul_right
  have s1t : tsupport (fun x => η x * f x ^ p) ⊆ Metric.ball 0 R :=
    (tsupport_mul_subset_left (f := η) (g := fun x => f x ^ p)).trans (hηS.trans hball)
  have hmem : MemLp (fun x => η x * f x ^ p) q volume :=
    nZ9.continuous.memLp_of_hasCompactSupport n0a
  have hnorm := ENNReal.toReal_mono hmem.eLpNorm_ne_top
    (s1u Metric.isClosed_closedBall.measurableSet hone q)
  have s1v := (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mpr hnorm
  have hs := eoq R hR g D hell _ nZ9 n0a s1t
  have he := zQ η hη hηc (hηS.trans hball)
  have aiL := n0b D (isCompact_closedBall z ρ) hη hfp.continuous
    hηS (fun x _ => by rw [abs_of_nonneg (cel x).1]; exact (cel x).2)
    ha (div_nonneg hA hρ.le) hκ (fun x hx v => (hell x (hball hx) v).1)
    (fun x _ => hderiv x)
  have hvol := n0c (g := g) (isCompact_closedBall z ρ) ha
    (fun x hx => hell x (hball hx)) hfp.continuous
  calc
    _ ≤ S * R * (P * p ^ 2 *
        ((κ + (A / ρ) ^ 2 / a) * ∫ x in Metric.closedBall z ρ, (f x ^ p) ^ 2
          ∂g.e6)) :=
      s1v.trans (hs.trans (mul_le_mul_of_nonneg_left
        (he.trans (mul_le_mul_of_nonneg_left aiL (by positivity))) (by positivity)))
    _ ≤ S * R * (P * p ^ 2 *
        ((κ + (A / ρ) ^ 2 / a) * (Real.sqrt (b ^ n) *
          ∫ x in Metric.closedBall z ρ, (f x ^ p) ^ 2))) := by
      gcongr
    _ = _ := by ring
end PoincareMT.atf
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private theorem n1a (x : Qa ℝ (Fin n))
    (v : Qb (𝓡 n) x) : 0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos x v hv).le
private theorem s3v (x : Qa ℝ (Fin n))
    (u v : Qb (𝓡 n) x) :
    g.inner x (u + v) (u + v) ≤ 2 * g.inner x u u + 2 * g.inner x v v := by
  have h := n1a (g := g) x (u - v)
  simp only [map_sub, sub_apply] at h
  simp only [map_add, add_apply]
  rw [g.symm x v u] at h ⊢
  linarith
private theorem n1b {w : ℝ} (hw : 0 < w) (p : ℝ) :
    w ^ (2 * p - 2) * w ^ 2 = (w ^ p) ^ 2 := by
  rw [← Real.rpow_mul_natCast hw.le p 2, ← Real.rpow_two, ← Real.rpow_add hw]
  congr 1
  ring
private theorem n1c (D : aO g)
    {F : r6 n (Qa ℝ (Fin n)) 3}
    {Z : r6 n (Qa ℝ (Fin n)) 2}
    (hF : vX F) (hZ : vX Z)
    (hZc : Qs (fun x (v : Fin 2 → Qa ℝ (Fin n)) => Z x v)) :
    Integrable (g.aZr F (D.j7 Z)) g.e6 := by
  apply (D.n1d hF hZ).continuous.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (D.n1e hZc)
  intro x hx
  by_contra hx'
  exact hx (by simp [RiemannianMetric.aZr, image_eq_zero_of_notMem_tsupport hx'])
theorem s3w (D : aO g)
    {f η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {ε p κ L : ℝ} (hε : 0 < ε) (hp : 1 ≤ p) (hκ : 0 ≤ κ) (hL : 0 ≤ L)
    (ai3 : ∀ x ∈ tsupport η, D.laplacian f =ᶠ[𝓝 x] fun _ => 0)
    (hA : ∀ x ∈ tsupport η,
      let H : r6 n (EuclideanSpace ℝ (Fin n)) 2 :=
        fun y v => D.k8 f y (v 0) (v 1);
      -κ * (g.aHk H H x + ε) ≤
        g.aHk (D.c8g H) H x)
    (hB : ∀ x ∈ tsupport η,
      let H : r6 n (EuclideanSpace ℝ (Fin n)) 2 :=
        fun y v => D.k8 f y (v 0) (v 1)
      g.aZr (D.b9o f) (D.b9o f) x ≤
        L * (g.aHk H H x + ε)) :
    let H : r6 n (EuclideanSpace ℝ (Fin n)) 2 :=
      fun y v => D.k8 f y (v 0) (v 1)
    let w := fun x => Real.sqrt (g.aHk H H x + ε)
    (∫ x, g.inner x (D.gradient (fun y => η y * w y ^ p) x)
      (D.gradient (fun y => η y * w y ^ p) x) ∂g.e6) ≤
      22 * p ^ 2 * ((∫ x, (w x ^ p) ^ 2 *
        g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6) +
        (κ + L) * ∫ x, η x ^ 2 * (w x ^ p) ^ 2 ∂g.e6) := by
  let H : r6 n (EuclideanSpace ℝ (Fin n)) 2 :=
    fun y v => D.k8 f y (v 0) (v 1)
  let A := D.c8g H
  let B := D.b9o f
  let w := fun x => Real.sqrt (g.aHk H H x + ε)
  let Z : r6 n (EuclideanSpace ℝ (Fin n)) 2 :=
    fun x v => (η x ^ 2 * w x ^ (2 * p - 2)) * H x v
  let F := fun x => η x ^ 2 * w x ^ (2 * p - 2) *
    g.inner x (D.gradient w x) (D.gradient w x)
  let G := fun x => (w x ^ p) ^ 2 * g.inner x (D.gradient η x) (D.gradient η x)
  let M := fun x => η x ^ 2 * (w x ^ p) ^ 2
  let ST := g.aZr (D.j7 H) (D.j7 Z)
  let SB := g.aZr B (D.j7 Z)
  let R := g.aHk A Z
  have hfs := contMDiff_iff_contDiff.mpr hf
  have hηs := contMDiff_iff_contDiff.mpr hη
  have hH : vX H := D.dMK hfs
  have hAs : vX A := D.n1f hH
  have hBs : vX B := D.n1g hfs
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w := D.hk5 hH hε
  have ar3 (x : EuclideanSpace ℝ (Fin n)) : 0 < w x :=
    goJ (g := g) H hε x
  have hw2 (x : EuclideanSpace ℝ (Fin n)) : w x ^ 2 = g.aHk H H x + ε :=
    Real.sq_sqrt (Real.sqrt_pos.mp (ar3 x)).le
  have hwp := d3P hw ar3 p
  have hwq := d3P hw ar3 (2 * p - 2)
  have hφ := (hηs.pow 2).mul hwq
  have hZ : vX Z := hH.s3x hφ
  have b9m : HasCompactSupport (fun x => η x ^ 2) := by
    rw [show (fun x => η x ^ 2) = η * η by ext x; simp [pow_two]]
    exact hηc.mul_right
  have n1h : Function.support
      (fun x (v : Fin 2 → EuclideanSpace ℝ (Fin n)) => Z x v) ⊆ tsupport η := by
    intro x hx
    by_contra hx'
    apply hx
    ext v
    simp [Z, image_eq_zero_of_notMem_tsupport hx']
  have hZc : HasCompactSupport (fun x (v : Fin 2 → EuclideanSpace ℝ (Fin n)) => Z x v) :=
    HasCompactSupport.of_support_subset_isCompact hηc n1h
  have hZη : tsupport (fun x (v : Fin 2 → EuclideanSpace ℝ (Fin n)) => Z x v) ⊆ tsupport η :=
    closure_minimal n1h (isClosed_tsupport _)
  have hhZ := fun x hx => ai3 x (hZη hx)
  have hFi : Integrable F g.e6 :=
    (hφ.continuous.mul (D.bBL hw hw).continuous).integrable_of_hasCompactSupport
      b9m.mul_right.mul_right
  have hGi : Integrable G g.e6 :=
    ((hwp.pow 2).continuous.mul (D.bBL hηs hηs).continuous).integrable_of_hasCompactSupport
      (D.cXZ hηc η).mul_left
  have hMi : Integrable M g.e6 :=
    ((hηs.pow 2).continuous.mul (hwp.pow 2).continuous).integrable_of_hasCompactSupport
      b9m.mul_right
  have jkl : Integrable ST g.e6 :=
    n1c D (D.a3P hH) hZ hZc
  have jkm : Integrable SB g.e6 :=
    n1c D hBs hZ hZc
  have hk6 (x) : R x = (η x ^ 2 * w x ^ (2 * p - 2)) * g.aHk A H x := by
    simp only [R, Z, RiemannianMetric.aHk, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hRi : Integrable R g.e6 := by
    have heq : R = fun x => (η x ^ 2 * w x ^ (2 * p - 2)) * g.aHk A H x :=
      funext hk6
    rw [heq]
    exact (hφ.continuous.mul (D.eJy hAs hH).continuous).integrable_of_hasCompactSupport
      b9m.mul_right.mul_right
  have hGn (x) : 0 ≤ G x := mul_nonneg (sq_nonneg _) (n1a x _)
  have hMn (x) : 0 ≤ M x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hG0 : 0 ≤ ∫ x, G x ∂g.e6 := integral_nonneg hGn
  have hM0 : 0 ≤ ∫ x, M x ∂g.e6 := integral_nonneg hMn
  have s3y (x) : η x ^ 2 * w x ^ (2 * p - 2) * g.aZr B B x ≤ L * M x := by
    by_cases hx : x ∈ tsupport η
    · have h := mul_le_mul_of_nonneg_left (hB x hx)
        (mul_nonneg (sq_nonneg (η x)) (Real.rpow_nonneg (ar3 x).le (2 * p - 2)))
      change _ ≤ (η x ^ 2 * w x ^ (2 * p - 2)) * (L * (g.aHk H H x + ε)) at h
      rw [← hw2] at h
      have heq := n1b (ar3 x) p
      dsimp only [M]
      nlinarith only [h, congrArg (fun z : ℝ => L * η x ^ 2 * z) heq]
    · simp [M, image_eq_zero_of_notMem_tsupport hx]
  have hpoint (x) : (p - 1 / 2) * F x ≤
      ST x - SB x + 5 * G x + ((p + 1) * L) * M x := by
    have h := D.s3z hH B hηs hε hp x
    have hb := mul_le_mul_of_nonneg_left (s3y x) (show 0 ≤ p + 1 by linarith)
    change (p - 1 / 2) * F x ≤ ST x - SB x + 5 * G x + _ at h
    nlinarith only [h, hb]
  have hi := integral_mono (hFi.const_mul (p - 1 / 2))
    (((jkl.sub jkm).add (hGi.const_mul 5)).add (hMi.const_mul ((p + 1) * L))) hpoint
  simp only [Pi.add_apply, Pi.sub_apply] at hi
  rw [integral_add (f := fun x => ST x - SB x + 5 * G x)
      ((jkl.sub jkm).add (hGi.const_mul 5)) (hMi.const_mul ((p + 1) * L)),
    integral_add (f := fun x => ST x - SB x) (jkl.sub jkm) (hGi.const_mul 5),
    integral_sub jkl jkm,
    integral_const_mul, integral_const_mul, integral_const_mul] at hi
  have aaj := D.s3A hfs hZ hZc hhZ
  change (∫ x, ST x ∂g.e6) = (∫ x, SB x ∂g.e6) -
    ∫ x, R x ∂g.e6 at aaj
  have fFw : -κ * (∫ x, M x ∂g.e6) ≤ ∫ x, R x ∂g.e6 := by
    rw [← integral_const_mul]
    apply integral_mono (hMi.const_mul (-κ)) hRi
    intro x
    rw [hk6]
    by_cases hx : x ∈ tsupport η
    · have h := mul_le_mul_of_nonneg_left (hA x hx)
        (mul_nonneg (sq_nonneg (η x)) (Real.rpow_nonneg (ar3 x).le (2 * p - 2)))
      change (η x ^ 2 * w x ^ (2 * p - 2)) * (-κ * (g.aHk H H x + ε)) ≤ _ at h
      rw [← hw2] at h
      have heq := n1b (ar3 x) p
      dsimp only [M]
      nlinarith only [h, congrArg (fun z : ℝ => κ * η x ^ 2 * z) heq]
    · simp [M, image_eq_zero_of_notMem_tsupport hx]
  have aqO : (p - 1 / 2) * (∫ x, F x ∂g.e6) ≤
      5 * (∫ x, G x ∂g.e6) + (κ + (p + 1) * L) *
        ∫ x, M x ∂g.e6 := by linarith only [hi, aaj, fFw]
  have dMp : (∫ x, F x ∂g.e6) ≤
      10 * (∫ x, G x ∂g.e6) + 4 * (κ + L) *
        ∫ x, M x ∂g.e6 := by
    apply (mul_le_mul_iff_right₀ (show 0 < p - 1 / 2 by linarith)).mp
    have hkM := mul_nonneg hκ hM0
    have hlM := mul_nonneg hL hM0
    nlinarith only [aqO, hkM,
      mul_nonneg (sub_nonneg.mpr hp) hG0,
      mul_nonneg (sub_nonneg.mpr hp) hkM,
      mul_nonneg (sub_nonneg.mpr hp) hlM]
  have g9t (x) : g.inner x (D.gradient (fun y => η y * w y ^ p) x)
      (D.gradient (fun y => η y * w y ^ p) x) ≤ 2 * G x + 2 * p ^ 2 * F x := by
    rw [D.biq ((hηs x).mdifferentiableAt (by simp))
      ((hwp x).mdifferentiableAt (by simp)), D.faD hw ar3]
    have h := s3v (g := g) x
      (η x • ((p * w x ^ (p - 1)) • D.gradient w x))
      ((w x ^ p) • D.gradient η x)
    have hpow : (w x ^ (p - 1)) ^ 2 = w x ^ (2 * p - 2) := by
      rw [← Real.rpow_mul_natCast (ar3 x).le]
      congr 1
      ring
    simp only [map_smul, smul_apply, smul_eq_mul] at h
    dsimp only [F, G]
    nlinarith only [h, congrArg (fun z : ℝ =>
      2 * η x ^ 2 * p ^ 2 * z * g.inner x (D.gradient w x) (D.gradient w x)) hpow]
  have kPi := D.c66 (hηs.mul hwp) (hηs.mul hwp) hηc.mul_right
  have j8 := integral_mono kPi ((hGi.const_mul 2).add (hFi.const_mul (2 * p ^ 2))) g9t
  simp only [Pi.add_apply] at j8
  rw [integral_add (hGi.const_mul 2) (hFi.const_mul (2 * p ^ 2)),
    integral_const_mul, integral_const_mul] at j8
  change (∫ x, g.inner x (D.gradient (fun y => η y * w y ^ p) x)
    (D.gradient (fun y => η y * w y ^ p) x) ∂g.e6) ≤
      2 * (∫ x, G x ∂g.e6) + 2 * p ^ 2 * ∫ x, F x ∂g.e6 at j8
  have hmul := mul_le_mul_of_nonneg_left dMp (show 0 ≤ 2 * p ^ 2 by positivity)
  have hp2 : 1 ≤ p ^ 2 := by nlinarith only [hp]
  have hKM := mul_nonneg (add_nonneg hκ hL) hM0
  change (∫ x, g.inner x (D.gradient (fun y => η y * w y ^ p) x)
    (D.gradient (fun y => η y * w y ^ p) x) ∂g.e6) ≤
    22 * p ^ 2 * ((∫ x, G x ∂g.e6) + (κ + L) * ∫ x, M x ∂g.e6)
  nlinarith only [j8, hmul, mul_nonneg (sub_nonneg.mpr hp2) hG0,
    mul_nonneg (sq_nonneg p) hKM]
end PoincareMT.aO
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace Topology
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qp M] [Qv M] [T3Space M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω Ω' : Set M}
theorem s0b [PreconnectedSpace M]
    (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : Ω ⊆ Ω') {P : ℝ}
    (hP0 : 0 ≤ P) (hP : ckw D Ω P) (q : aep D Ω') :
    ∃ U : M → ℝ, Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ U Ω ∧
      U =ᵐ[g.e6.restrict Ω]
        (aEN D Ω' q + toL2 D Ω (c8a D Ω hP0 hP q.bSc) :
          Lp ℝ 2 g.e6) ∧
      ∀ x ∈ Ω, D.laplacian U x = 0 := by
  let w := c8a D Ω hP0 hP q.bSc
  let u : aeI D Ω' := (q : aeI D Ω') + inclusion hΩ w
  have hu : toL2 D Ω' u = aEN D Ω' q + toL2 D Ω w := by
    simp only [u, map_add, toL2_coe, toL2_inclusion]
  have fDP : ∃ U : M → ℝ,
      Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ U Ω ∧
      U =ᵐ[g.e6.restrict Ω] (toL2 D Ω' u : M → ℝ) := by
    apply fDO hΩo (toL2 D Ω' u)
    intro x hx
    obtain ⟨e, he, hei, K, hK, hKs, O, hO, hOK, xQ, hOΩ, -⟩ :=
      kKL (n := n) hΩo hx
    have hOs := hOK.trans hKs
    let p (i : Fin n) := bR4 (D := D) (Ω := Ω')
      e he hei hK hKs hOK (EuclideanSpace.single i 1) u
    have enB : MemLp (fun y => toL2 D Ω' u (e y)) 2 (volume.restrict O) :=
      (g.kKW e he hei (toL2 D Ω' u) hK hKs).mono_measure
        (Measure.restrict_mono hOK le_rfl)
    have g8H (i : Fin n) : MemLp (p i) 2 (volume.restrict O) := Lp.memLp (p i)
    obtain ⟨V, hVs, dxw⟩ : ∃ V : Qa ℝ (Fin n) → ℝ,
        Qd ℝ ∞ V O ∧
          V =ᵐ[volume.restrict O] (fun y => toL2 D Ω' u (e y)) := by
      apply Poincare.Analysis.Elliptic.jhb hn hO
        (as3 g e) (fun _ => 0)
        (fun y => toL2 D Ω' u (e y)) (fun i y => p i y)
      · intro i j
        exact (b4z e he hei i j).mono hOs
      · intro y hy
        apply Matrix.PosDef.of_dotProduct_mulVec_pos
        · ext i j
          change as3 g e y j i = as3 g e y i j
          exact eIf e he hei (hOs hy) j i
        · intro v hv
          have hv' : (WithLp.toLp 2 v : Qa ℝ (Fin n)) ≠ 0 := by
            intro hz
            apply hv
            exact congrArg WithLp.ofLp hz
          have hpos := eIg (g := g) e he hei (hOs hy)
            (WithLp.toLp 2 v) hv'
          simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
            Finset.mul_sum, PiLp.toLp_apply, mul_left_comm, mul_comm, mul_assoc] using hpos
      · exact contDiffOn_const
      · intro K _ hKO
        exact enB.mono_measure (Measure.restrict_mono hKO le_rfl)
      · intro i K _ hKO
        exact (g8H i).mono_measure (Measure.restrict_mono hKO le_rfl)
      · intro i φ hφ hc hs
        exact gmp e he hei hK hKs hOK hO u i hφ hc hs
      · intro φ hφ hc hs
        simpa only [zero_mul, integral_zero] using
          s0c hΩ hP0 hP q
            e he hei hK hKs hOK hOΩ hφ hc hs
    obtain ⟨F, hFs, bBY⟩ := g.kKK
      e he hei hO hOs (toL2 D Ω' u) hVs dxw
    exact ⟨e '' O, e.isOpen_image_of_subset_source hO hOs, xQ, hOΩ, F, hFs, bBY⟩
  obtain ⟨U, hUs, hU⟩ := fDP
  rw [hu] at hU
  exact ⟨U, hUs, hU, s0d
    hΩo (aEN D Ω' q) w (jjX hP0 hP q) hUs hU⟩
end PoincareMT.aO.Dirichlet
namespace PoincareMT.atf
open aO.Dirichlet
variable {n : ℕ} [NeZero n]
  {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem s0e (D : aO g)
    {R : ℝ} (hR : 0 < R) {q : Qa ℝ (Fin n) → ℝ}
    (hq : Qm ℝ ∞ q) (w : aeI D (Metric.ball 0 R))
    (hw : ∀ f : aep D (Metric.ball 0 R),
      (∫ x, (q x + (toL2 D (Metric.ball 0 R) w) x) *
        D.laplacian f x ∂g.e6) = 0) :
    ∃ U : Qa ℝ (Fin n) → ℝ,
      Qd ℝ ∞ U (Metric.ball 0 R) ∧
      U =ᵐ[g.e6.restrict (Metric.ball 0 R)]
        (fun x => q x + (toL2 D (Metric.ball 0 R) w) x) ∧
      ∀ x ∈ Metric.ball 0 R, D.laplacian U x = 0 := by
  let b : ContDiffBump (0 : Qa ℝ (Fin n)) := ⟨R, 2 * R, hR, by linarith⟩
  let Q : aep D (Set.univ : Set (Qa ℝ (Fin n))) :=
    ⟨fun x => b x * q x, contMDiff_iff_contDiff.mpr (b.contDiff.mul hq),
      b.hasCompactSupport.mul_right, subset_univ _⟩
  have aoW (x : Qa ℝ (Fin n)) (hx : x ∈ Metric.ball 0 R) : Q x = q x := by
    have hb : b x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    change b x * q x = q x
    rw [hb, one_mul]
  obtain ⟨P, hP0, hP⟩ := nZL g D hR
  have hwQ : gos (aEN D Set.univ Q) w := by
    apply (nZT Q w).mpr
    intro f
    rw [← hw f]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (Q x + (toL2 D (Metric.ball 0 R) w) x) * D.laplacian f x =
        (q x + (toL2 D (Metric.ball 0 R) w) x) * D.laplacian f x
      by_cases hx : x ∈ Metric.ball 0 R
      · rw [aoW x hx]
      · have hz := D.dML
          (f := (f : Qa ℝ (Fin n) → ℝ)) (fun ht => hx (f.support_subset ht))
        simp only [hz, mul_zero]
  have s0f : w = c8a D (Metric.ball 0 R) hP0 hP Q.bSc :=
    (s0g hP0 hP Q).unique hwQ
      (jjX hP0 hP Q)
  obtain ⟨U, hUs, hU, s0h⟩ := s0b
    (Nat.pos_of_ne_zero (NeZero.ne n)) Metric.isOpen_ball (subset_univ _) hP0 hP Q
  rw [← s0f] at hU
  refine ⟨U, hUs.contDiffOn, ?_, s0h⟩
  filter_upwards [hU,
    ae_restrict_of_ae (Lp.coeFn_add (aEN D Set.univ Q) (toL2 D (Metric.ball 0 R) w)),
    ae_restrict_of_ae Q.memLp.coeFn_toLp,
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hadd hQ hxB
  rw [hx, hadd, Pi.add_apply, show (aEN D Set.univ Q) x = Q x from hQ, aoW x hxB]
end PoincareMT.atf
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.abq
variable {E : Type*} [Qg E] [Qn ℝ E]
theorem crq.sZA
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {S I : Set ℝ}
    (Γ : crq B S I) (hS : IsOpen S) (hI : IsOpen I) :
    Qd ℝ ∞ (aTj Γ) I := by
  let u : ℝ × ℝ → E := fun p => (Γ.phase p).1
  let F : ℝ → E := fun t => fderiv ℝ u (0, t) (1, 0)
  have heq (t : ℝ) (ht : t ∈ I) : F t = aTj Γ t := by
    have hus : Qf ℝ ∞ u (0, t) := (Γ.smooth.contDiffAt
      ((hS.prod hI).mem_nhds (show (0, t) ∈ S ×ˢ I from ⟨Γ.aKG, ht⟩))).fst
    have hu := hus.differentiableAt (by simp)
    have hc : Qk (fun s : ℝ => (s, t)) (1, 0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t)
    have hd := hu.hasFDerivAt.comp_hasDerivAt 0 hc
    simpa only [F, aTj, fderiv_eq_smul_deriv, one_smul,
      Function.comp_def, u] using hd.deriv.symm
  intro t ht
  have hu : Qf ℝ ∞ u (0, t) :=
    (Γ.smooth.contDiffAt ((hS.prod hI).mem_nhds ⟨Γ.aKG, ht⟩)).fst
  have hc : Qf ℝ ∞ (fun t : ℝ => ((0 : ℝ), t)) t :=
    contDiffAt_const.prodMk contDiffAt_id
  have hF : Qf ℝ ∞ F t :=
    (((hu.fderiv_right (by simp)).comp t hc).clm_apply contDiffAt_const)
  exact hF.contDiffWithinAt.congr (fun s hs => (heq s hs).symm) (heq t ht).symm
end PoincareMT.abq
end
end
section
noncomputable section
open Set Filter Poincare.Analysis.Calculus
open scoped ContDiff Topology
namespace PoincareMT.aF4
private theorem nYj
    {X Y : Type*} [Qc X] [Qg Y]
    {K : Set X} (hK : Qo K) {f : ℕ → X → Y} {f₀ : X → Y}
    (hf : ∀ k, Qu (f k) K) (hf₀ : Qu f₀ K)
    (hlim : Qw f f₀ atTop K) :
    ∃ C : ℝ, ∀ k x, x ∈ K → ‖f k x‖ ≤ C := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf₀
  have htail : ∀ᶠ k in atTop, ∀ x ∈ K, ‖f k x‖ ≤ B + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim 1 zero_lt_one] with k hk x hx
    have he : ‖f k x‖ ≤ ‖f k x - f₀ x‖ + ‖f₀ x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f k x - f₀ x) (f₀ x)
    have hd : dist (f k x) (f₀ x) < 1 := by simpa only [dist_comm] using hk x hx
    have hd' : ‖f k x - f₀ x‖ < 1 := by
      simpa only [dist_eq_norm, norm_sub_rev] using hd
    linarith [hB x hx]
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  choose b hb using fun k => hK.exists_bound_of_continuousOn (hf k)
  let C := ∑ k ∈ Finset.range N, max (b k) 0
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ => le_max_right (b k) 0
  refine ⟨max (B + 1) 0 + C, ?_⟩
  intro k x hx
  by_cases hk : N ≤ k
  · exact (hN k hk x hx).trans ((le_max_left _ _).trans (le_add_of_nonneg_right hC))
  · have hbC : max (b k) 0 ≤ C :=
      Finset.single_le_sum (fun j _ => le_max_right (b j) 0)
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hk))
    exact (hb k x hx).trans ((le_max_left _ _).trans
      (hbC.trans (le_add_of_nonneg_left (le_max_right _ _))))
private theorem nYk
    {d : ℕ} {K : Set (Qa ℝ (Fin d))} (hK : Qo K)
    {apT : ℕ → Qa ℝ (Fin d) →
      Qa ℝ (Fin d) →L[ℝ] Qa ℝ (Fin d) →L[ℝ] ℝ}
    {B : Qa ℝ (Fin d) →
      Qa ℝ (Fin d) →L[ℝ] Qa ℝ (Fin d) →L[ℝ] ℝ}
    (hB : Qu B K)
    (hpos : ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < B x v v)
    (hlim : Qw apT B atTop K) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
      a * ‖v‖ ^ 2 ≤ apT k x v v := by
  let : Qg
      (Qa ℝ (Fin d) →L[ℝ] Qa ℝ (Fin d) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  obtain ⟨a, ha, jG⟩ := b4G hK hB hpos
  refine ⟨a / 2, by positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim (a / 2) (by positivity)]
    with k hk x hx v
  have hd : ‖apT k x - B x‖ ≤ a / 2 := by
    simpa only [dist_eq_norm, norm_sub_rev] using (hk x hx).le
  have zL : |apT k x v v - B x v v| ≤ a / 2 * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖apT k x - B x‖ * ‖v‖ * ‖v‖ := by
        simpa only [sub_apply, Real.norm_eq_abs] using (apT k x - B x).le_opNorm₂ v v
      _ ≤ a / 2 * ‖v‖ ^ 2 := by
        simpa only [pow_two, mul_assoc] using
          mul_le_mul_of_nonneg_right hd (mul_nonneg (norm_nonneg v) (norm_nonneg v))
  have hh := (abs_le.mp zL).1
  linarith [jG x hx v]
theorem sXt
    {d : ℕ} {U V : Set (Qa ℝ (Fin d))}
    (hU : IsOpen U) (hV : IsOpen V)
    {a6s apT : ℕ → Qa ℝ (Fin d) →
      Qa ℝ (Fin d) →L[ℝ] Qa ℝ (Fin d) →L[ℝ] ℝ}
    {A B : Qa ℝ (Fin d) →
      Qa ℝ (Fin d) →L[ℝ] Qa ℝ (Fin d) →L[ℝ] ℝ}
    {f : ℕ → Qa ℝ (Fin d) → Qa ℝ (Fin d)}
    (e9i : a2s U a6s)
    (eJc : a2s V apT)
    (hf : a2s U f)
    (hA : Qd ℝ ∞ A U) (hB : Qd ℝ ∞ B V)
    (hAsymm : ∀ k x, x ∈ U → ∀ u v, a6s k x u v = a6s k x v u)
    (a8J : ∀ k x, x ∈ V → ∀ u v, apT k x u v = apT k x v u)
    (agt : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < A x v v)
    (am1 : ∀ x ∈ V, ∀ v, v ≠ 0 → 0 < B x v v)
    (a0q : ∀ m K, Qo K → K ⊆ U → Qw
      (fun k => iteratedFDeriv ℝ m (a6s k)) (iteratedFDeriv ℝ m A) atTop K)
    (a7x : ∀ m K, Qo K → K ⊆ V → Qw
      (fun k => iteratedFDeriv ℝ m (apT k)) (iteratedFDeriv ℝ m B) atTop K)
    (htarget : ∀ K, Qo K → K ⊆ U → ∃ L,
      Qo L ∧ L ⊆ V ∧ ∀ᶠ k in atTop, MapsTo (f k) K L)
    (d7 : ∀ K, Qo K → K ⊆ U → ∀ᶠ k in atTop,
      ∀ x ∈ K, ∀ u v,
        apT k (f k x) (fderiv ℝ (f k) x u) (fderiv ℝ (f k) x v) = a6s k x u v) :
    ax4 U f := by
  have hAconv := ckD hU (a0q 0)
  have dNf := ckD hV (a7x 0)
  have hbound : ax4 U f := by
    intro K hK hKU m
    obtain ⟨W, hW, hKW, hWU, biE⟩ :=
      exists_open_between_and_isCompact_closure hK hU hKU
    obtain ⟨L, hL, hLV, hmap⟩ := htarget (closure W) biE hWU
    obtain ⟨Z, hZ, hLZ, hZV, gn2⟩ :=
      exists_open_between_and_isCompact_closure hL hV hLV
    obtain ⟨a, ha, bK8⟩ := nYk biE
      (hA.continuousOn.mono hWU) (fun x hx => agt x (hWU hx))
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact biE).mp
        (hAconv.mono hWU))
    obtain ⟨b, hb, bp7⟩ := nYk gn2
      (hB.continuousOn.mono hZV) (fun x hx => am1 x (hZV hx))
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact gn2).mp
        (dNf.mono hZV))
    have ae3 := (e9i (closure W) biE hWU).and
      ((eJc (closure Z) gn2 hZV).and
        ((hf (closure W) biE hWU).and
          (bK8.and (bp7.and (hmap.and (d7 (closure W) biE hWU))))))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ae3
    have hN' (k : ℕ) := hN (k + N) (Nat.le_add_left N k)
    have hWA (k : ℕ) : Qd ℝ ∞ (a6s (k + N)) W := by
      obtain ⟨O, _, hWO, hs⟩ := (hN' k).1
      exact hs.mono (subset_closure.trans hWO)
    have hZB (k : ℕ) : Qd ℝ ∞ (apT (k + N)) Z := by
      obtain ⟨O, _, hZO, hs⟩ := (hN' k).2.1
      exact hs.mono (subset_closure.trans hZO)
    have hWf (k : ℕ) : Qd ℝ ∞ (f (k + N)) W := by
      obtain ⟨O, _, hWO, hs⟩ := (hN' k).2.2.1
      exact hs.mono (subset_closure.trans hWO)
    have nQ : ∀ q, ∃ C,
        (∀ k x, x ∈ W → ‖iteratedFDeriv ℝ q (a6s (k + N)) x‖ ≤ C) ∧
        (∀ k x, x ∈ Z → ‖iteratedFDeriv ℝ q (apT (k + N)) x‖ ≤ C) := by
      intro q
      have hAc (k : ℕ) : Qu (iteratedFDeriv ℝ q (a6s (k + N))) (closure W) := by
        obtain ⟨O, hO, hWO, hs⟩ := (hN' k).1
        intro x hx
        exact ((hs x (hWO hx)).contDiffAt (hO.mem_nhds (hWO hx))).continuousAt_iteratedFDeriv
          (by exact_mod_cast (show (q : ℕ∞) ≤ ⊤ from le_top)) |>.continuousWithinAt
      have hBc (k : ℕ) : Qu (iteratedFDeriv ℝ q (apT (k + N))) (closure Z) := by
        obtain ⟨O, hO, hZO, hs⟩ := (hN' k).2.1
        intro x hx
        exact ((hs x (hZO hx)).contDiffAt (hO.mem_nhds (hZO hx))).continuousAt_iteratedFDeriv
          (by exact_mod_cast (show (q : ℕ∞) ≤ ⊤ from le_top)) |>.continuousWithinAt
      have sXu : Qu (iteratedFDeriv ℝ q A) (closure W) := by
        intro x hx
        exact ((hA x (hWU hx)).contDiffAt (hU.mem_nhds (hWU hx))).continuousAt_iteratedFDeriv
          (by exact_mod_cast (show (q : ℕ∞) ≤ ⊤ from le_top)) |>.continuousWithinAt
      have sXv : Qu (iteratedFDeriv ℝ q B) (closure Z) := by
        intro x hx
        exact ((hB x (hZV hx)).contDiffAt (hV.mem_nhds (hZV hx))).continuousAt_iteratedFDeriv
          (by exact_mod_cast (show (q : ℕ∞) ≤ ⊤ from le_top)) |>.continuousWithinAt
      obtain ⟨C, hC⟩ := nYj biE hAc sXu
        (fun E hE => (tendsto_add_atTop_nat N).eventually (a0q q _ biE hWU E hE))
      obtain ⟨D, hD⟩ := nYj gn2 hBc sXv
        (fun E hE => (tendsto_add_atTop_nat N).eventually (a7x q _ gn2 hZV E hE))
      exact ⟨max C D, fun k x hx => (hC k x (subset_closure hx)).trans (le_max_left _ _),
        fun k x hx => (hD k x (subset_closure hx)).trans (le_max_right _ _)⟩
    obtain ⟨C, hC⟩ := jfY hW hZ
      (gn2.isBounded.subset subset_closure) hWA hZB hWf
      (fun k x hx => hAsymm (k + N) x (hWU (subset_closure hx)))
      (fun k x hx => a8J (k + N) x (hZV (subset_closure hx)))
      (lt_min ha hb)
      (fun k x hx v => (mul_le_mul_of_nonneg_right (min_le_left a b) (sq_nonneg ‖v‖)).trans
        ((hN' k).2.2.2.1 x (subset_closure hx) v))
      (fun k x hx v => (mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg ‖v‖)).trans
        ((hN' k).2.2.2.2.1 x (subset_closure hx) v))
      nQ (fun k x hx => hLZ ((hN' k).2.2.2.2.2.1 (subset_closure hx)))
      (fun k x hx => (hN' k).2.2.2.2.2.2 x (subset_closure hx)) m
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop N] with k hk x hx
    simpa only [Nat.sub_add_cancel hk] using hC (k - N) x (hKW hx)
  exact hbound
theorem sXw
    {d : ℕ} {U V : ℕ → Set (Qa ℝ (Fin d))}
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    {a6s apT : ℕ → ℕ → Qa ℝ (Fin d) →
      Qa ℝ (Fin d) →L[ℝ] Qa ℝ (Fin d) →L[ℝ] ℝ}
    {A B : ℕ → Qa ℝ (Fin d) →
      Qa ℝ (Fin d) →L[ℝ] Qa ℝ (Fin d) →L[ℝ] ℝ}
    {f : ℕ → ℕ → Qa ℝ (Fin d) → Qa ℝ (Fin d)}
    (e9i : ∀ i, a2s (U i) (a6s i))
    (eJc : ∀ i, a2s (V i) (apT i))
    (hf : ∀ i, a2s (U i) (f i))
    (hA : ∀ i, Qd ℝ ∞ (A i) (U i))
    (hB : ∀ i, Qd ℝ ∞ (B i) (V i))
    (hAsymm : ∀ i k x, x ∈ U i → ∀ u v, a6s i k x u v = a6s i k x v u)
    (a8J : ∀ i k x, x ∈ V i → ∀ u v, apT i k x u v = apT i k x v u)
    (agt : ∀ i x, x ∈ U i → ∀ v, v ≠ 0 → 0 < A i x v v)
    (am1 : ∀ i x, x ∈ V i → ∀ v, v ≠ 0 → 0 < B i x v v)
    (a0q : ∀ i m K, Qo K → K ⊆ U i → Qw
      (fun k => iteratedFDeriv ℝ m (a6s i k)) (iteratedFDeriv ℝ m (A i)) atTop K)
    (a7x : ∀ i m K, Qo K → K ⊆ V i → Qw
      (fun k => iteratedFDeriv ℝ m (apT i k)) (iteratedFDeriv ℝ m (B i)) atTop K)
    (htarget : ∀ i K, Qo K → K ⊆ U i → ∃ L,
      Qo L ∧ L ⊆ V i ∧ ∀ᶠ k in atTop, MapsTo (f i k) K L)
    (d7 : ∀ i K, Qo K → K ⊆ U i → ∀ᶠ k in atTop,
      ∀ x ∈ K, ∀ u v,
        apT i k (f i k x) (fderiv ℝ (f i k) x u) (fderiv ℝ (f i k) x v) =
          a6s i k x u v) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ f₀ : ℕ → Qa ℝ (Fin d) → Qa ℝ (Fin d),
        (∀ i, Qd ℝ ∞ (f₀ i) (U i)) ∧
        (∀ i, MapsTo (f₀ i) (U i) (V i)) ∧
        (∀ i m K, Qo K → K ⊆ U i → Qw
          (fun k => iteratedFDeriv ℝ m (f i (σ k))) (iteratedFDeriv ℝ m (f₀ i)) atTop K) ∧
        ∀ i x, x ∈ U i → ∀ u v,
          B i (f₀ i x) (fderiv ℝ (f₀ i) x u) (fderiv ℝ (f₀ i) x v) = A i x u v := by
  have hbound (i : ℕ) := sXt
    (hU i) (hV i) (e9i i) (eJc i) (hf i) (hA i) (hB i)
    (hAsymm i) (a8J i) (agt i) (am1 i) (a0q i) (a7x i) (htarget i) (d7 i)
  obtain ⟨σ, hσ, f₀, hf₀, hlim⟩ :=
    g5M
      hU f hf hbound
  have hfV (i : ℕ) : MapsTo (f₀ i) (U i) (V i) := by
    intro x hx
    obtain ⟨L, hL, hLV, hmap⟩ := htarget i {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    apply hLV
    exact hL.isClosed.mem_of_tendsto
      ((ckD (hU i) (hlim i 0)).tendsto_at hx)
      ((hσ.tendsto_atTop.eventually hmap).mono fun k hk => hk (mem_singleton x))
  refine ⟨σ, hσ, f₀, hf₀, hfV, hlim, ?_⟩
  intro i
  apply sXs (hU i) (hV i)
    (a6s := fun k => a6s i (σ k)) (apT := fun k => apT i (σ k))
    (fun m K hK hKU E hE => hσ.tendsto_atTop.eventually (a0q i m K hK hKU E hE))
    (fun m K hK hKV E hE => hσ.tendsto_atTop.eventually (a7x i m K hK hKV E hE))
    (hlim i) (hB i).continuousOn (hfV i)
  intro x hx
  exact (hσ.tendsto_atTop.eventually
    (d7 i {x} isCompact_singleton (singleton_subset_iff.mpr hx))).mono
    (fun k hk => hk x (mem_singleton x))
end PoincareMT.aF4
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem kTS (D : aO g)
    (e : Qr (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {z : Qa ℝ (Fin n)} (hz : z ∈ e.source)
    {f : M → ℝ} (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (e z))
    (oR : g.inner (e z) (D.gradient f (e z)) (D.gradient f (e z)) = 1)
    {H A G : ℝ} (hH : 0 ≤ H) (hA : 1 ≤ A) (_hG : 0 ≤ G)
    (d7 : ∀ v : Qa ℝ (Fin n),
      g.c7 e z v v ≤ A * ‖v‖ ^ 2)
    (n9Q : ‖abq.aaZ
      (g.c7 e) z‖ ≤ G)
    (agQ : ∀ w : Qb (𝓡 n) (e z),
      D.k8 f (e z) w w ≤ H * g.inner (e z) w w)
    (v : Qa ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (f ∘ e)) z v v ≤ (H * A + A * G) * ‖v‖ ^ 2 := by
  let T := mfderiv (𝓡 n) (𝓡 n) e z
  let Γ := abq.aaZ (g.c7 e) z
  have hA0 : 0 ≤ A := le_trans (by norm_num) hA
  have aMg (w : Qa ℝ (Fin n)) :
      g.inner (e z) (T w) (T w) ≤ A * ‖w‖ ^ 2 := by
    simpa only [RiemannianMetric.c7,
      ContinuousLinearMap.bilinearComp_apply] using! d7 w
  have hnorm (w : Qa ℝ (Fin n)) :
      g.cV (e z) (T w) ≤ A * ‖w‖ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg hA0 (norm_nonneg _), (aMg w).trans ?_⟩
    have hAA : A ≤ A ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hAA (sq_nonneg ‖w‖)]
  have hez := he.contMDiffAt (e.open_source.mem_nhds hz)
  have fO (w : Qa ℝ (Fin n)) :
      |fderiv ℝ (f ∘ e) z w| ≤ A * ‖w‖ := by
    have heq := congrArg (fun F => F w)
      (mfderiv_comp z (hf.mdifferentiableAt (by simp)) (hez.mdifferentiableAt (by simp)))
    rw [mfderiv_eq_fderiv] at heq
    change fderiv ℝ (f ∘ e) z w = mvfderiv (𝓡 n) f (e z) (T w) at heq
    rw [heq]
    have h := D.b4x f (e z) (T w)
    have hg : g.cV (e z) (D.gradient f (e z)) = 1 := by
      change Real.sqrt _ = 1
      rw [oR, Real.sqrt_one]
    rw [hg, one_mul] at h
    exact h.trans (hnorm w)
  have hΓ : ‖Γ v v‖ ≤ G * ‖v‖ ^ 2 :=
    (Γ.le_opNorm₂ v v).trans (by nlinarith [sq_nonneg ‖v‖])
  have hterm : fderiv ℝ (f ∘ e) z (Γ v v) ≤ A * G * ‖v‖ ^ 2 :=
    (le_abs_self _).trans ((fO _).trans (by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hΓ hA0))
  have cqT := (agQ (T v)).trans (mul_le_mul_of_nonneg_left (aMg v) hH)
  have heq := D.hw6 e he hei hz hf v v
  change D.k8 f (e z) (T v) (T v) =
    fderiv ℝ (fderiv ℝ (f ∘ e)) z v v - fderiv ℝ (f ∘ e) z (Γ v v) at heq
  nlinarith
theorem kTT (D : aO g)
    (e : Qr (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {z : Qa ℝ (Fin n)} (hz : z ∈ e.source)
    {f : M → ℝ} (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (e z))
    {b C L G : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (nW : ∀ v : Qa ℝ (Fin n),
      b * ‖v‖ ^ 2 ≤ g.c7 e z v v)
    (fO : ‖fderiv ℝ (f ∘ e) z‖ ≤ L)
    (kJ : ∀ v : Qa ℝ (Fin n),
      fderiv ℝ (fderiv ℝ (f ∘ e)) z v v ≤ C * ‖v‖ ^ 2)
    (hconn : ‖abq.aaZ
      (g.c7 e) z‖ ≤ G) :
    g.cV (e z) (D.gradient f (e z)) ≤ L / Real.sqrt b ∧
    ∀ w : Qb (𝓡 n) (e z),
      D.k8 f (e z) w w ≤ ((C + L * G) / b) * g.inner (e z) w w := by
  let T := mfderiv (𝓡 n) (𝓡 n) e z
  let Γ := abq.aaZ (g.c7 e) z
  have bRW (v : Qa ℝ (Fin n)) :
      b * ‖v‖ ^ 2 ≤ g.inner (e z) (T v) (T v) := by
    simpa only [RiemannianMetric.c7,
      ContinuousLinearMap.bilinearComp_apply] using! nW v
  have heD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hT : T.IsInvertible := ⟨heD.mfderiv hz, rfl⟩
  have hnorm (v : Qa ℝ (Fin n)) :
      ‖v‖ ≤ g.cV (e z) (T v) / Real.sqrt b := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hb)).mpr
    have h := Real.sqrt_le_sqrt (bRW v)
    simpa +instances only [Real.sqrt_mul hb.le, Real.sqrt_sq (norm_nonneg v),
      RiemannianMetric.cV, mul_comm] using h
  have a1l (v : Qa ℝ (Fin n)) :
      |fderiv ℝ (f ∘ e) z v| ≤ L * ‖v‖ :=
    ((fderiv ℝ (f ∘ e) z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right fO (norm_nonneg v))
  constructor
  · apply (D.cq9 f (e z) (by positivity)).mpr
    intro w
    obtain ⟨v, rfl⟩ := hT.surjective w
    have hez := he.contMDiffAt (e.open_source.mem_nhds hz)
    have heq := congrArg (fun F => F v)
      (mfderiv_comp z (hf.mdifferentiableAt (by simp)) (hez.mdifferentiableAt (by simp)))
    rw [mfderiv_eq_fderiv] at heq
    change fderiv ℝ (f ∘ e) z v = mvfderiv (𝓡 n) f (e z) (T v) at heq
    rw [← heq]
    exact (a1l v).trans (by
      simpa [div_mul_eq_mul_div, mul_div_assoc] using
        mul_le_mul_of_nonneg_left (hnorm v) hL)
  · intro w
    obtain ⟨v, rfl⟩ := hT.surjective w
    have hΓ : ‖Γ v v‖ ≤ G * ‖v‖ ^ 2 :=
      (Γ.le_opNorm₂ v v).trans (by nlinarith [sq_nonneg ‖v‖])
    have hterm : -fderiv ℝ (f ∘ e) z (Γ v v) ≤ L * G * ‖v‖ ^ 2 :=
      (neg_le_abs _).trans ((a1l _).trans (by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hΓ hL))
    have jU : D.k8 f (e z) (T v) (T v) ≤ (C + L * G) * ‖v‖ ^ 2 := by
      rw [D.hw6 e he hei hz hf]
      change fderiv ℝ (fderiv ℝ (f ∘ e)) z v v -
        fderiv ℝ (f ∘ e) z (Γ v v) ≤ _
      nlinarith [kJ v]
    apply jU.trans
    have aek : ‖v‖ ^ 2 ≤ g.inner (e z) (T v) (T v) / b :=
      (le_div_iff₀ hb).mpr (by simpa only [mul_comm] using bRW v)
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using
      mul_le_mul_of_nonneg_left aek (by positivity : 0 ≤ C + L * G)
end PoincareMT.aO
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace Topology
namespace PoincareMT.aO.Dirichlet.Boundary
open Poincare.Analysis.Sobolev
variable {n : ℕ} [NeZero n] {M : Type*} [Qc M]
  [Qp M] [Qv M] [T3Space M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
local notation "E" => EuclideanSpace ℝ (Fin n)
omit [Qp M] [Qv M] in
private theorem tnx
    (g : RiemannianMetric n M) (S : Poincare.Manifold.auB n Ω) (x : closure Ω) :
    ∃ (e : Qr E M) (χ : M → ℝ) (W : Set E)
      (B : aOi.apg n univ),
      (x : M) ∈ e.target ∧ e.symm x ∈ W ∧ IsOpen W ∧
      Qo (closure W) ∧ closure W ⊆ e.source ∧
      Qe (𝓡 n) (𝓡 n) ∞ e e.source ∧
      Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      (∀ z ∈ e.source, e z ∈ Ω ↔ 0 < z 0) ∧
      Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ ∧ Qs χ ∧
      tsupport χ ⊆ e.target ∧ (∀ z ∈ W, χ (e z) = 1) ∧
      EqOn B.a (as3 g e) W := by
  obtain ⟨e, U, hx, hxU, hU, _, hUs, he, hei, hflat, hB⟩ :=
    tny g S x
  obtain ⟨B, hBA, _⟩ := hB 0
  obtain ⟨χ, _, hχs⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (x : M)).mem_iff.mp
    (e.open_target.mem_nhds hx)
  have cd9 : ContinuousAt e (e.symm x) := e.continuousAt (e.map_target hx)
  have tnz : Tendsto e (𝓝 (e.symm x)) (𝓝 (x : M)) := by
    simpa only [e.right_inv hx] using cd9.tendsto
  have hχe : (fun z => χ (e z)) =ᶠ[𝓝 (e.symm x)] 1 := χ.eventuallyEq_one.comp_tendsto tnz
  obtain ⟨T, bfc, hT, hxT⟩ := mem_nhds_iff.mp hχe
  obtain ⟨W, hW, hxW, kTs, hWc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := e.symm x)) (hU.inter hT) (singleton_subset_iff.mpr ⟨hxU, hxT⟩)
  have hWU : W ⊆ U := subset_closure.trans (kTs.trans inter_subset_left)
  exact ⟨e, χ, W, B, hx, hxW (mem_singleton _), hW, hWc,
    (kTs.trans inter_subset_left).trans (subset_closure.trans hUs), he, hei, hflat,
    χ.contMDiff, χ.hasCompactSupport, hχs,
    fun z hz => bfc ((kTs (subset_closure hz)).2), hBA.mono hWU⟩
private theorem tnB
    (B : aOi.apg n univ)
    {W : Set E} (hW : IsOpen W) {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hBA : EqOn B.a A W) {p : Fin n → E → ℝ} {f : E → ℝ}
    (hF : ∀ i, MemLp (fun z => ∑ j, A z i j * p j z)
      2 (volume.restrict (W ∩ {z : E | 0 < z 0})))
    (heq : ∀ φ : E → ℝ, Qm ℝ ∞ φ → Qs φ →
      tsupport φ ⊆ W ∩ {z : E | 0 < z 0} →
      (∫ z in W ∩ {z : E | 0 < z 0}, ∑ i, ∑ j, A z i j * p j z *
        fderiv ℝ φ z (EuclideanSpace.single i 1)) =
      ∫ z in W ∩ {z : E | 0 < z 0}, f z * φ z) :
    (∀ j, MemLp (fun z => ∑ i, B.a z i j * p i z)
      2 (volume.restrict (W ∩ {z : E | 0 < z 0}))) ∧
    (∀ φ : E → ℝ, Qm ℝ ∞ φ → Qs φ →
      tsupport φ ⊆ W ∩ {z : E | 0 < z 0} →
      (∫ z in W ∩ {z : E | 0 < z 0}, ∑ j, (∑ i, B.a z i j * p i z) *
        fderiv ℝ φ z (EuclideanSpace.single j 1)) =
      ∫ z in W ∩ {z : E | 0 < z 0}, f z * φ z) := by
  have hH : IsOpen {z : E | 0 < z 0} := isOpen_lt continuous_const (by fun_prop)
  have aqc (j : Fin n) {z : E} (hz : z ∈ W) :
      (∑ i, B.a z i j * p i z) = ∑ i, A z j i * p i z := by
    apply Finset.sum_congr rfl
    intro i _
    rw [B.symm z i j, hBA hz]
  constructor
  · intro j
    apply (hF j).ae_eq
    filter_upwards [ae_restrict_mem (hW.inter hH).measurableSet] with z hz
    exact (aqc j hz.1).symm
  · intro φ hφ hc hs
    rw [← heq φ hφ hc hs]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hW.inter hH).measurableSet] with z hz
    simp only [aqc _ hz.1, Finset.sum_mul]
omit [NeZero n] in
private theorem n87 {K O : Set E} (hK : Qo K)
    (hO : MeasurableSet O) (hOK : O ⊆ K) {a v : E → ℝ}
    (ha : Qu a K) (hv : MemLp v 2 (volume.restrict O)) :
    MemLp (fun z => a z * v z) 2 (volume.restrict O) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha
  apply hv.of_le_mul (((ha.mono hOK).aestronglyMeasurable hO).mul hv.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hO] with z hz
  change ‖a z * v z‖ ≤ C * ‖v z‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC z (hOK hz)) (norm_nonneg _)
theorem kTt
    (e : OpenPartialHomeomorph E M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (χ : M → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ e.target)
    (hflat : ∀ z ∈ e.source, e z ∈ Ω ↔ 0 < z 0)
    {W : Set E} (hW : IsOpen W) (hWc : IsCompact (closure W))
    (hWs : closure W ⊆ e.source) (hone : ∀ z ∈ W, χ (e z) = 1)
    (u : aeI D Ω) (f : Lp ℝ 2 g.e6)
    (adR : ∀ v : aeI D Ω,
      ⟪u, v⟫_ℝ - ⟪toL2 D Ω u, toL2 D Ω v⟫_ℝ = ⟪f, toL2 D Ω v⟫_ℝ) :
    let F := azX e (fun y => χ y * toL2 D Ω u y)
    let H := {z : E | 0 < z 0}
    Weak.aLR 2 F H ∧
    ∃ p : Fin n → E → ℝ,
      (∀ i, MemLp (p i) 2 (volume.restrict H)) ∧
      (∀ i, Weak.aaK i (p i) F H) ∧
      (∀ i, MemLp (fun z => ∑ j, as3 g e z i j * p j z)
        2 (volume.restrict (W ∩ H))) ∧
      MemLp (fun z => g.zR e z * f (e z))
        2 (volume.restrict (W ∩ H)) ∧
      (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W ∩ H →
        (∫ z in W ∩ H, ∑ i, ∑ j, as3 g e z i j * p j z *
          fderiv ℝ φ z (EuclideanSpace.single i 1)) =
        ∫ z in W ∩ H, g.zR e z * f (e z) * φ z) := by
  classical
  dsimp only
  let F := azX e (fun y => χ y * toL2 D Ω u y)
  let H : Set E := {z | 0 < z 0}
  have hH : IsOpen H := isOpen_lt continuous_const (by fun_prop)
  have hO : IsOpen (W ∩ H) := hW.inter hH
  have hOK : W ∩ H ⊆ closure W := inter_subset_left.trans subset_closure
  have aE4 := Measure.restrict_mono (μ := volume)
    (show W ∩ H ⊆ H from inter_subset_right) le_rfl
  have hF : Weak.aLR 2 F H := fGM e he hei χ hχ hc hs hflat u
  choose p hp hw using hF.1.2
  have eKm {z : E} (hz : z ∈ W ∩ H) : F z = toL2 D Ω u (e z) := by
    simp only [F, b9z e _ (hWs (hOK hz)), hone z hz.1, one_mul]
  have a5m (i : Fin n) : p i =ᵐ[volume.restrict (W ∩ H)]
      bR4 e he hei hWc hWs hOK (EuclideanSpace.single i 1) u := by
    have z8 : Weak.aaK i (p i) (fun z => toL2 D Ω u (e z)) (W ∩ H) := by
      intro φ hφ hφc hφs
      calc
        _ = ∫ z in W ∩ H, F z * fderiv ℝ φ z (EuclideanSpace.single i 1) := by
          apply setIntegral_congr_fun hO.measurableSet
          intro z hz
          dsimp only
          rw [eKm hz]
        _ = _ := (hw i).restrict hO inter_subset_right φ hφ hφc hφs
    exact z8.ae_eq hO (fun φ hφ hφc hφs =>
      gmp e he hei hWc hWs hOK hO u i hφ hφc hφs)
      (((hp i).mono_measure aE4).locallyIntegrable (by norm_num))
      ((Lp.memLp _).locallyIntegrable (by norm_num))
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ : ContinuousOn (g.zR e) (closure W) := by
    intro z hz
    exact (g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds (hWs hz)))
      (hD.mfderiv_injective (hWs hz))).1.continuousAt.continuousWithinAt
  refine ⟨hF, p, hp, hw, ?_, ?_, ?_⟩
  · intro i
    apply memLp_finsetSum
    intro j _
    exact n87 hWc hO.measurableSet hOK
      ((b4z e he hei i j).continuousOn.mono hWs)
      ((hp j).mono_measure aE4)
  · apply n87 hWc hO.measurableSet hOK hρ
    exact (Lp.memLp (g.kKN e he hei hWc hWs hOK f)).ae_eq
      (g.kKP e he hei hWc hWs hOK f)
  · intro φ hφ hφc hφs
    have hΩ : e '' (W ∩ H) ⊆ Ω := by
      rintro y ⟨z, hz, rfl⟩
      exact (hflat z (hWs (hOK hz))).mpr hz.2
    have heq := tnC e he hei hWc hWs hOK hΩ u f adR hφ hφc hφs
    rw [← heq]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr a5m] with z hz
    simp only [hz]
theorem kTu (D : aO g)
    (S : Poincare.Manifold.auB n Ω) (x : closure Ω) :
    ∃ (e : Qr E M) (χ : M → ℝ) (V : Set E),
      (x : M) ∈ e.target ∧ e.symm x ∈ V ∧ IsOpen V ∧
      Qo (closure V) ∧ closure V ⊆ e.source ∧
      Qe (𝓡 n) (𝓡 n) ∞ e e.source ∧
      Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ ∧ Qs χ ∧
      tsupport χ ⊆ e.target ∧ (∀ z ∈ V, χ (e z) = 1) ∧
      (∀ z ∈ e.source, e z ∈ Ω ↔ 0 < z 0) ∧
      ∀ (u : aeI D Ω) (f : Lp ℝ 2 g.e6),
        (∀ v : aeI D Ω,
          ⟪u, v⟫_ℝ - ⟪toL2 D Ω u, toL2 D Ω v⟫_ℝ = ⟪f, toL2 D Ω v⟫_ℝ) →
        Euclidean.ac4 2 2 (azX e (fun y => χ y * toL2 D Ω u y))
          (V ∩ {z : E | 0 < z 0}) := by
  obtain ⟨e, χ, W, B, hx, hxW, hW, hWc, hWs, he, hei, hflat, hχ, hc, hs, hone, hBA⟩ :=
    tnx g S x
  obtain ⟨V, hV, hxV, hVW, hVc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := e.symm x)) hW (singleton_subset_iff.mpr hxW)
  have hVW' : V ⊆ W := subset_closure.trans hVW
  refine ⟨e, χ, V, hx, hxV (mem_singleton _), hV, hVc,
    hVW.trans (subset_closure.trans hWs), he, hei, hχ, hc, hs,
    fun z hz => hone z (hVW' hz), hflat, ?_⟩
  intro u f adR
  obtain ⟨hu, p, hp, hw, hF, hf, heq⟩ :=
    kTt e he hei χ hχ hc hs hflat hW hWc hWs hone u f adR
  let H : Set E := {z | 0 < z 0}
  have hH : IsOpen H := isOpen_lt continuous_const (by fun_prop)
  have hVH : IsOpen (V ∩ H) := hV.inter hH
  have fGN : Qo (closure (V ∩ H)) :=
    hVc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  have hsub : V ∩ H ⊆ W ∩ H := inter_subset_inter_left H hVW'
  have aE4 := Measure.restrict_mono (μ := volume) hsub le_rfl
  have n88 := Measure.restrict_mono (μ := volume)
    (show V ∩ H ⊆ H from inter_subset_right) le_rfl
  have hB := tnB B hW hBA hF heq
  have aks := aPG.kTv
    B hW hV hVc hVW hu hf hp hw hB.1 hB.2
  apply dN9.hE5 B hVH fGN
    (hu.1.1.mono_measure n88) (hf.mono_measure aE4)
    (fun i => (hp i).mono_measure n88)
    (fun i => (hw i).restrict hVH inter_subset_right) aks
  have arT := Poincare.Analysis.Elliptic.enZ hsub
    (show EqOn B.a (as3 g e) (V ∩ H) from fun z hz => hBA (hVW' hz.1))
    (show ∀ i, EqOn (p i) (p i) (V ∩ H) from fun _ _ _ => rfl) heq
  intro φ hφ hφc hφs
  simpa only [Finset.sum_mul] using arT φ hφ hφc hφs
end PoincareMT.aO.Dirichlet.Boundary
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace NNReal Topology
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qp M] [Qv M] [T3Space M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
variable (D : aO g) (Ω : Set M) (hn : 0 < n)
  (hΩ : IsOpen Ω) (hc : Qo (closure Ω))
include hc in
theorem tkU : IsFiniteMeasure (g.e6.restrict Ω) :=
  isFiniteMeasure_restrict.mpr
    ((measure_mono (subset_closure : Ω ⊆ closure Ω)).trans_lt
      (g.cy3 hc)).ne
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff InnerProductSpace NNReal
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qp M] [Qv M] [T3Space M]
  [Qh (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
variable (D : aO g) (Ω : Set M) (hn : 0 < n)
  (hΩ : IsOpen Ω) (hc : Qo (closure Ω))
def a2F (k : ℕ) (t : ℝ) :
    Lp ℝ 2 (g.e6.restrict Ω) →L[ℝ] Lp ℝ 2 (g.e6.restrict Ω) :=
  Poincare.Analysis.Dirichlet.Spectral.b42 (aWc D Ω hn hΩ hc)
    (fGE D Ω hn hΩ hc) k t
theorem eKc (k : ℕ) {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) (i : a5g D Ω) :
    (aWc D Ω hn hΩ hc).repr (a2F D Ω hn hΩ hc k t f) i =
      eigenvalue D Ω i ^ k * Real.exp (-eigenvalue D Ω i * t) *
        (aWc D Ω hn hΩ hc).repr f i :=
  Poincare.Analysis.Dirichlet.Spectral.fbZ _ _ _ ht _ _
theorem d4K {t : ℝ} (ht : 0 < t) :
    a2F D Ω hn hΩ hc 0 t = bEY D Ω hn hΩ hc t.toNNReal :=
  Poincare.Analysis.Dirichlet.Spectral.n8U _ _ ht
def crS (k : ℕ) (t : ℝ) :
    Lp ℝ 2 (g.e6.restrict Ω) →L[ℝ] aeI D Ω :=
  (ceE D Ω).comp
    (a2F D Ω hn hΩ hc k t + a2F D Ω hn hΩ hc (k + 1) t)
theorem toDomainL2_energyHeatSpectralPower (k : ℕ) {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    toDomainL2 D Ω (crS D Ω hn hΩ hc k t f) =
      a2F D Ω hn hΩ hc k t f := by
  change buZ D Ω
    (a2F D Ω hn hΩ hc k t f +
      a2F D Ω hn hΩ hc (k + 1) t f) = _
  apply (aWc D Ω hn hΩ hc).repr.injective
  ext i
  rw [jhX, map_add]
  simp only [lp.coeFn_add, Pi.add_apply, eKc D Ω hn hΩ hc k ht,
    eKc D Ω hn hΩ hc (k + 1) ht, pow_succ]
  calc
    _ = (i.1.1 * (1 + eigenvalue D Ω i)) *
        (eigenvalue D Ω i ^ k * Real.exp (-eigenvalue D Ω i * t) *
          (aWc D Ω hn hΩ hc).repr f i) := by ring
    _ = _ := by rw [kL3, one_mul]
theorem kTk (k : ℕ) {t : ℝ} (_ht : 0 < t)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) (v : aeI D Ω) :
    ⟪crS D Ω hn hΩ hc k t f, v⟫_ℝ -
      ⟪a2F D Ω hn hΩ hc k t f, toDomainL2 D Ω v⟫_ℝ =
      ⟪a2F D Ω hn hΩ hc (k + 1) t f, toDomainL2 D Ω v⟫_ℝ := by
  change ⟪ceE D Ω (_ + _), v⟫_ℝ - _ = _
  rw [gm4, inner_add_left]
  convert! add_sub_cancel_left
    ⟪a2F D Ω hn hΩ hc k t f, toDomainL2 D Ω v⟫_ℝ
    ⟪a2F D Ω hn hΩ hc (k + 1) t f, toDomainL2 D Ω v⟫_ℝ using 1
theorem n8e (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖a2F D Ω hn hΩ hc k t‖ ≤ (k.factorial : ℝ) / t ^ k :=
  Poincare.Analysis.Dirichlet.Spectral.n8V _ _ _ ht
theorem tmX {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    Qk (fun s : ℝ => bEY D Ω hn hΩ hc s.toNNReal f)
      (-a2F D Ω hn hΩ hc 1 t f) t :=
  Poincare.Analysis.Dirichlet.Spectral.tmY _ _ ht _
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open scoped Manifold ContDiff Bundle
namespace Poincare.Geometry.Riemannian.akh
open PoincareMT
abbrev ajl (n : ℕ) :=
  Metric.sphere (0 : Qa ℝ (Fin (n + 1))) 1
noncomputable def ady (n : ℕ) :
    RiemannianMetric n (ajl n) := by
  letI : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
    ⟨by simp⟩
  exact RiemannianMetric.Induced.aOU
    (RiemannianMetric.aFI (n + 1))
    ((↑) : ajl n → Qa ℝ (Fin (n + 1)))
    contMDiff_coe_sphere (fun x => injective_mvfderiv_subtypeVal_sphere x)
@[simp] theorem buU {n : ℕ} (x : ajl n)
    (v w : Qb (𝓡 n) x) :
    (ady n).inner x v w =
      (RiemannianMetric.aFI (n + 1)).inner (x : Qa ℝ (Fin (n + 1)))
        (mfderiv (𝓡 n) 𝓘(ℝ, Qa ℝ (Fin (n + 1)))
          ((↑) : ajl n → Qa ℝ (Fin (n + 1))) x v)
        (mfderiv (𝓡 n) 𝓘(ℝ, Qa ℝ (Fin (n + 1)))
          ((↑) : ajl n → Qa ℝ (Fin (n + 1))) x w) := by
  rfl
end Poincare.Geometry.Riemannian.akh
end
end
