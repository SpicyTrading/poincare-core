/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Multilinear.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Prod
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import PoincareCore.Part058
import PoincareCore.Part060
import PoincareCore.Part059
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => HasCompactSupport
local notation:max "Qi" => NormedAddCommGroup
local notation:max "Qj" => ContDiff
local notation:max "Qk" => IsCompact
local notation:max "Ql" => TendstoUniformlyOn
local notation:max "Qm" => MDifferentiableAt
local notation:max "Qn" => HasDerivAt
local notation:max "Qo" => NormedSpace
local notation:max "Qp" => Continuous
local notation:max "Qq" => DifferentiableAt
local notation:max "Qr" => ContMDiffAt
local notation:max "Qs" => EuclideanHalfSpace
local notation:max "Qt" => TangentBundle
local notation:max "Qu" => OpenPartialHomeomorph
local notation:max "Qv" => MeasurableSpace
local notation:max "Qw" => ContMDiff
local notation:max "Qx" => TendstoLocallyUniformly
local notation:max "Qy" => ConnectedSpace
local notation:max "Qz" => IntervalIntegrable
local notation:max "Ja" => MetricSpace
local notation:max "Jb" => ContDiffOn
local notation:max "Jc" => BorelSpace
local notation:max "Jd" => LipschitzOnWith
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open CategoryTheory HomologicalComplex Set
universe u
namespace Poincare.Topology
theorem nJw
    {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    [∀ n, CategoryTheory.Projective (C.X n)]
    [∀ n, CategoryTheory.Projective (D.X n)]
    (f : C ⟶ D) (hf : QuasiIso f) : QuasiIso (ao1 f) := by
  obtain ⟨e, he⟩ := (ChainComplex.quasiIso_iff_of_projective f).mp hf
  rw [← he]
  exact (aeQ6 e).quasiIso_hom
theorem skB
    {X Y : Type u} [Qc X] [Qc Y]
    (A : Set X) (B : Set Y)
    (f : ahz A ⟶ ahz B) (hf : QuasiIso f) :
    QuasiIso (ao1 f) := by
  let : ∀ n, CategoryTheory.Projective ((ahz A).X n) :=
    g5f A
  let : ∀ n, CategoryTheory.Projective ((ahz B).X n) :=
    g5f B
  exact nJw f hf
theorem aeRh
    {X : Type u} [Qc X]
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = univ) (n : Nat) :
    IsIso (homologyMap
      (ao1
        (aqg (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
          (A := (Subtype.val : B → X) ⁻¹' A) (B := A) (fun _ hb => hb))) n) := by
  let f := aqg (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := (Subtype.val : B → X) ⁻¹' A) (B := A) (fun _ hb => hb)
  have hf : QuasiIso f := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact eWw A B hA hB hcover i
  let : QuasiIso (ao1 f) := skB _ _ f hf
  change IsIso (homologyMap (ao1 f) n)
  infer_instance
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory HomologicalComplex
universe u
namespace Poincare.Topology
variable {X : Type u} [Qc X]
private theorem g5F {K L : Set X} (h : K ⊆ L) :
    aqg (ContinuousMap.id X)
        (show Set.MapsTo (ContinuousMap.id X) Lᶜ Kᶜ from fun _ hx hKL => hx (h hKL)) =
      aP0 h := by
  apply (cancel_epi (agk Lᶜ)).mp
  rw [bjA, bBa]
  simp
theorem slY
    {K L : Set X} (h : K ⊆ L)
    (z : aiG L 3)
    (phi : aRE K 1) :
    djn Lᶜ z
        (arR h 1 phi) =
      djn Kᶜ
        (ahH h 3 z) phi := by
  obtain ⟨cz, hcz⟩ := cNP
    (ahz Lᶜ) 4 3 2 (by simp) (by simp) z
  obtain ⟨a3H, cFg⟩ := cNP
    (azc Kᶜ) 0 1 2 (by simp) (by simp) phi
  let f : ahz Lᶜ ⟶ ahz Kᶜ :=
    aqg (ContinuousMap.id X)
      (show Set.MapsTo (ContinuousMap.id X) Lᶜ Kᶜ from
        fun _ hx hKL => hx (h hKL))
  let g : azc Kᶜ ⟶ azc Lᶜ :=
    ao1 f
  have hf : homologyMap f 3 = ahH h 3 := by
    dsimp [f]
    rw [g5F h]
    rfl
  have hg : homologyMap g 1 = arR h 1 := by
    rfl
  have foM :
      aHe (ahz Kᶜ) 4 3 2 (by simp) (by simp)
          (bN3
            ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.down Nat) 4 3 2).map f) cz) =
        ahH h 3 z := by
    rw [← hcz, ← hf]
    exact (b4b f 4 3 2 (by simp) (by simp) cz).symm
  have jdv :
      aHe (azc Lᶜ) 0 1 2 (by simp) (by simp)
          (bN3
            ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.up Nat) 0 1 2).map g) a3H) =
        arR h 1 phi := by
    rw [← cFg, ← hg]
    exact (b4b g 0 1 2 (by simp) (by simp) a3H).symm
  have hres :
      ahH h 3
          (aHe (ahz Lᶜ) 4 3 2
            (by simp) (by simp) cz) =
        aHe (ahz Kᶜ) 4 3 2
          (by simp) (by simp)
          (bN3
            ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.down Nat) 4 3 2).map f)
              cz) := by
    simpa [hcz] using foM.symm
  have hpush :
      arR h 1
          (aHe (azc Kᶜ) 0 1 2
            (by simp) (by simp) a3H) =
        aHe (azc Lᶜ) 0 1 2
          (by simp) (by simp)
          (bN3
            ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.up Nat) 0 1 2).map g)
              a3H) := by
    simpa [cFg] using jdv.symm
  rw [← hcz, ← cFg, hpush, hres]
  simp only [aHe]
  rw [jdt, jdt]
  apply congrArg (fun t =>
    ((zY X).homologyIsoSc' 3 2 1 (by simp) (by simp)).inv t)
  change a8x ((zY X).sc' 3 2 1)
      ⟨aDe Lᶜ 2 1 cz.val
          (bN3
            ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.up Nat) 0 1 2).map g)
              a3H).val,
        ?_⟩ = _
  congr 1
  apply Subtype.ext
  change aDe Lᶜ 2 1 cz.val (g.f 1 a3H.val) =
    aDe Kᶜ 2 1 (f.f 3 cz.val) a3H.val
  have hn := gkl (X := X) (Y := X)
    (ContinuousMap.id X)
    (show Set.MapsTo (ContinuousMap.id X) Lᶜ Kᶜ from
      fun _ hx hKL => hx (h hKL)) 2 1 cz.val a3H.val
  simpa [f, g, g5F h] using hn
theorem slP
    {K L : Set X} (h : K ⊆ L)
    (z : aiG L 3)
    (phi : aRE K 2) :
    cqC Lᶜ z
        (arR h 2 phi) =
      cqC Kᶜ
        (ahH h 3 z) phi := by
  obtain ⟨cz, hcz⟩ := cNP
    (ahz Lᶜ) 4 3 2 (by simp) (by simp) z
  obtain ⟨a3H, cFg⟩ := cNP
    (azc Kᶜ) 1 2 3 (by simp) (by simp) phi
  let f : ahz Lᶜ ⟶ ahz Kᶜ :=
    aqg (ContinuousMap.id X)
      (show Set.MapsTo (ContinuousMap.id X) Lᶜ Kᶜ from
        fun _ hx hKL => hx (h hKL))
  let g : azc Kᶜ ⟶ azc Lᶜ :=
    ao1 f
  have hf : homologyMap f 3 = ahH h 3 := by
    dsimp [f]
    rw [g5F h]
    rfl
  have hg : homologyMap g 2 = arR h 2 := by
    rfl
  have foM :
      aHe (ahz Kᶜ) 4 3 2 (by simp) (by simp)
          (bN3
            ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.down Nat) 4 3 2).map f) cz) =
        ahH h 3 z := by
    rw [← hcz]
    exact (b4b f 4 3 2 (by simp) (by simp) cz).symm.trans
      (by rw [hf])
  have jdv :
      aHe (azc Lᶜ) 1 2 3 (by simp) (by simp)
          (bN3
            ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.up Nat) 1 2 3).map g) a3H) =
        arR h 2 phi := by
    rw [← cFg, ← hg]
    exact (b4b g 1 2 3 (by simp) (by simp) a3H).symm
  have hres :
      ahH h 3
          (aHe (ahz Lᶜ) 4 3 2
            (by simp) (by simp) cz) =
        aHe (ahz Kᶜ) 4 3 2
          (by simp) (by simp)
          (bN3
            ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.down Nat) 4 3 2).map f)
              cz) := by
    simpa [hcz] using foM.symm
  have hpush :
      arR h 2
          (aHe (azc Kᶜ) 1 2 3
            (by simp) (by simp) a3H) =
        aHe (azc Lᶜ) 1 2 3
          (by simp) (by simp)
          (bN3
            ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.up Nat) 1 2 3).map g)
              a3H) := by
    simpa [cFg] using jdv.symm
  rw [← hcz, ← cFg, hpush, hres]
  simp only [aHe]
  rw [g5w, g5w]
  apply congrArg (fun t =>
    ((zY X).homologyIsoSc' 2 1 0 (by simp) (by simp)).inv t)
  change a8x ((zY X).sc' 2 1 0)
      ⟨aDe Lᶜ 1 2 cz.val
          (bN3
            ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.up Nat) 1 2 3).map g)
              a3H).val,
        ?_⟩ = _
  congr 1
  apply Subtype.ext
  change aDe Lᶜ 1 2 cz.val (g.f 2 a3H.val) =
    aDe Kᶜ 1 2 (f.f 3 cz.val) a3H.val
  have hn := gkl (X := X) (Y := X)
    (ContinuousMap.id X)
    (show Set.MapsTo (ContinuousMap.id X) Lᶜ Kᶜ from
      fun _ hx hKL => hx (h hKL)) 1 2 cz.val a3H.val
  simpa [f, g, g5F h] using hn
theorem aeTg
    {K L : Set X} (h : K ⊆ L)
    (z : aiG L 3)
    (phi : aRE K 3) :
    cxQ Lᶜ z
        (arR h 3 phi) =
      cxQ Kᶜ
        (ahH h 3 z) phi := by
  obtain ⟨cz, hcz⟩ := cNP
    (ahz Lᶜ) 4 3 2 (by simp) (by simp) z
  obtain ⟨a3H, cFg⟩ := cNP
    (azc Kᶜ) 2 3 4 (by simp) (by simp) phi
  let f : ahz Lᶜ ⟶ ahz Kᶜ :=
    aqg (ContinuousMap.id X)
      (show Set.MapsTo (ContinuousMap.id X) Lᶜ Kᶜ from
        fun _ hx hKL => hx (h hKL))
  let g : azc Kᶜ ⟶ azc Lᶜ :=
    ao1 f
  have hf : homologyMap f 3 = ahH h 3 := by
    dsimp [f]
    rw [g5F h]
    rfl
  have hg : homologyMap g 3 = arR h 3 := by
    rfl
  have foM :
      aHe (ahz Kᶜ) 4 3 2 (by simp) (by simp)
          (bN3
            ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.down Nat) 4 3 2).map f) cz) =
        ahH h 3 z := by
    rw [← hcz]
    exact (b4b f 4 3 2 (by simp) (by simp) cz).symm.trans
      (by rw [hf])
  have jdv :
      aHe (azc Lᶜ) 2 3 4 (by simp) (by simp)
          (bN3
            ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.up Nat) 2 3 4).map g) a3H) =
        arR h 3 phi := by
    rw [← cFg, ← hg]
    exact (b4b g 2 3 4 (by simp) (by simp) a3H).symm
  have hres :
      ahH h 3
          (aHe (ahz Lᶜ) 4 3 2
            (by simp) (by simp) cz) =
        aHe (ahz Kᶜ) 4 3 2
          (by simp) (by simp)
          (bN3
            ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.down Nat) 4 3 2).map f)
              cz) := by
    simpa [hcz] using foM.symm
  have hpush :
      arR h 3
          (aHe (azc Kᶜ) 2 3 4
            (by simp) (by simp) a3H) =
        aHe (azc Lᶜ) 2 3 4
          (by simp) (by simp)
          (bN3
            ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.up Nat) 2 3 4).map g)
              a3H) := by
    simpa [cFg] using jdv.symm
  rw [← hcz, ← cFg, hpush, hres]
  simp only [aHe]
  rw [g5x, g5x]
  apply congrArg (fun t =>
    ((zY X).homologyIsoSc' 1 0 0 (by simp) (by simp)).inv t)
  change a8x ((zY X).sc' 1 0 0)
      ⟨aDe Lᶜ 0 3 cz.val
          (bN3
            ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.up Nat) 2 3 4).map g)
              a3H).val,
        ?_⟩ = _
  congr 1
  apply Subtype.ext
  change aDe Lᶜ 0 3 cz.val (g.f 3 a3H.val) =
    aDe Kᶜ 0 3 (f.f 3 cz.val) a3H.val
  have hn := gkl (X := X) (Y := X)
    (ContinuousMap.id X)
    (show Set.MapsTo (ContinuousMap.id X) Lᶜ Kᶜ from
      fun _ hx hKL => hx (h hKL)) 0 3 cz.val a3H.val
  simpa [f, g, g5F h] using hn
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex Set
open scoped BigOperators
universe u
namespace Poincare.Topology
attribute [local instance] Classical.propDecidable
attribute [local instance 2000] Submodule.Quotient.module
variable {X : Type u} [Qc X]
def jc6 (A B : Set X) (n : Nat) :
    (zY X).X n →ₗ[Int] (zY X).X n := by
  classical
  exact (Finsupp.lsum Nat (fun s : C(anC n, X) =>
    if range s ⊆ A ∨ range s ⊆ B then 0 else (ako s).hom)).comp
      (aCU X n).toLinearMap
@[simp]
theorem slJ (A B : Set X) {n : Nat}
    (s : C(anC n, X)) (a : ULift.{u} Int) :
    jc6 A B n (ako s a) =
      if range s ⊆ A ∨ range s ⊆ B then 0 else ako s a := by
  classical
  change (Finsupp.lsum Nat (fun t : C(anC n, X) =>
    if range t ⊆ A ∨ range t ⊆ B then 0 else (ako t).hom))
      (aCU X n (ako s a)) = _
  rw [b7J, Finsupp.lsum_single]
  split_ifs <;> rfl
theorem slK (A B : Set X) (n : Nat)
    (c : (zY X).X n)
    (hc : c ∈ LinearMap.range ((ahU A).f n).hom ∨
      c ∈ LinearMap.range ((ahU B).f n).hom) :
    jc6 A B n c = 0 := by
  classical
  rw [cFP n c, map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [slJ, if_pos]
  rcases hc with hc | hc
  · exact Or.inl ((cd0 A n c).mp hc s hs)
  · exact Or.inr ((cd0 B n c).mp hc s hs)
theorem aeSO (A B : Set X) (n : Nat)
    (c : (zY X).X n) :
    (cdY A B).f n (jc6 A B n c) =
      (cdY A B).f n c := by
  classical
  rw [cFP n c, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [slJ]
  by_cases h : range s ⊆ A ∨ range s ⊆ B
  · rw [if_pos h, map_zero]
    symm
    rcases h with hA | hB
    · obtain ⟨a, ha⟩ := g5q A s hA
        (aCU X n c s)
      rw [← ha]
      exact congrArg (fun f => f.f n a) (gjN A B)
    · obtain ⟨b, hb⟩ := g5q B s hB
        (aCU X n c s)
      rw [← hb]
      exact congrArg (fun f => f.f n b) (fBR A B)
  · rw [if_neg h]
theorem slL (A B : Set X) (n : Nat) :
    Function.Surjective ((cdY A B).f n) :=
  (cdX (bbD A B) n).comp
    (cdX (ahU A) n)
def fBY (A B : Set X) (n : Nat) :
    (cxO A B).X n →ₗ[Int] (zY X).X n := by
  let p := ((cdY A B).f n).hom
  let F := jc6 A B n
  have hker : LinearMap.ker p ≤ LinearMap.ker F := by
    intro c hc
    obtain ⟨a, b, rfl⟩ := (gjO A B n c).mp hc
    rw [LinearMap.mem_ker, map_add]
    rw [slK A B n _ (Or.inl ⟨a, rfl⟩),
      slK A B n _ (Or.inr ⟨b, rfl⟩), add_zero]
  exact ((LinearMap.ker p).liftQ F hker).comp
    (p.quotKerEquivOfSurjective (slL A B n)).symm.toLinearMap
@[simp]
theorem aeSP (A B : Set X) (n : Nat)
    (c : (zY X).X n) :
    fBY A B n ((cdY A B).f n c) =
      jc6 A B n c := by
  simp [fBY]
theorem skS (A B : Set X) (n : Nat)
    (c : (cxO A B).X n) :
    (cdY A B).f n (fBY A B n c) = c := by
  obtain ⟨b, rfl⟩ := slL A B n c
  rw [aeSP, aeSO]
def aeSQ (K L : Set X) (n : Nat) :
    ((cdZ K L).map
      (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) n)).Splitting := by
  let S := (cdZ K L).map
    (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) n)
  have hS : S.ShortExact := (eGz K L).map_of_exact _
  let s : S.X₃ ⟶ S.X₂ := ModuleCat.ofHom (fBY Kᶜ Lᶜ n) ≫
    (agk Kᶜ).f n ≫
      (biprod.inl : ahz Kᶜ ⟶
        ahz Kᶜ ⊞ ahz Lᶜ).f n
  have hs : s ≫ S.g = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    have hg := congrArg (fun f => f.f n
      ((agk Kᶜ).f n (fBY Kᶜ Lᶜ n c)))
        (biprod.inl_desc (c6R Kᶜ Lᶜ)
          (-d2c Kᶜ Lᶜ))
    change (bZo Kᶜ Lᶜ).f n
        ((biprod.inl : ahz Kᶜ ⟶
          ahz Kᶜ ⊞ ahz Lᶜ).f n
            ((agk Kᶜ).f n (fBY Kᶜ Lᶜ n c))) =
      (c6R Kᶜ Lᶜ).f n
        ((agk Kᶜ).f n (fBY Kᶜ Lᶜ n c)) at hg
    exact hg.trans (skS Kᶜ Lᶜ n c)
  exact ShortComplex.Splitting.ofExactOfSection S hS.exact s hs hS.mono_f
theorem aeSR (K L : Set X) :
    skH (cdZ K L) := by
  intro n
  let s := aeSQ K L n
  exact ⟨s.r, s.s, s.f_r, s.s_g, s.id⟩
theorem aeRm (K L : Set X) :
    (fBX (cdZ K L)).ShortExact :=
  aeQ7 _ (aeSR K L)
end Poincare.Topology
end
end
section
open CategoryTheory Limits Metric HomologicalComplex
universe u
namespace Poincare.Topology
noncomputable section
variable {E : Type u} [Qi E] [Qo Real E]
def kEz (c : E) (r : Real) (hr : 0 ≤ r) :
    ahz ((closedBall c r)ᶜ : Set E) ⟶
      ahz ({c}ᶜ : Set E) :=
  aqg (ContinuousMap.id E)
    (show Set.MapsTo (ContinuousMap.id E) ((closedBall c r)ᶜ) ({c}ᶜ : Set E) from
      fun ⦃x⦄ hx => by
        rw [ContinuousMap.id_apply]
        exact r03 c r hr hx)
theorem aeVn (c : E) (r : Real) (hr : 0 ≤ r) :
    QuasiIso (kEz c r hr) := by
  let O : Set E := (closedBall c r)ᶜ
  let P : Set E := {c}ᶜ
  let I : zY O ⟶ zY P :=
    aju.map (TopCat.ofHom (r04 c r hr))
  have hI : QuasiIso I := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    change IsIso (cjH
      (r05 c r hr) n).hom
    infer_instance
  let F : cqf O ⟶ cqf P :=
    { τ₁ := I
      τ₂ := 𝟙 (zY E)
      τ₃ := kEz c r hr
      comm₁₂ := by
        change I ≫ ahU P = ahU O ≫ 𝟙 _
        rw [Category.comp_id]
        dsimp only [I, ahU]
        rw [← Functor.map_comp]
        rfl
      comm₂₃ := by
        change 𝟙 _ ≫ agk P =
          agk O ≫ aqg (ContinuousMap.id E) _
        rw [Category.id_comp, bjA]
        change agk P =
          aju.map (𝟙 (TopCat.of E)) ≫ agk P
        simp }
  exact HomologySequence.quasiIso_τ₃ F
    (bRw O) (bRw P) hI
      (by change QuasiIso (𝟙 (zY E)); infer_instance)
theorem aeQ5
    (c : E) (r : Real) (hr : 0 ≤ r) (n : Nat) :
    IsIso (homologyMap (kEz c r hr) n) := by
  let := aeVn c r hr
  infer_instance
def aeQW
    (c : Qa Real (Fin 3)) (r : Real) (hr : 0 ≤ r) :
    a2o ((closedBall c r)ᶜ : Set (Qa Real (Fin 3))) 3 ≅
      akY :=
  g1K ((closedBall c r)ᶜ) 1 ≪≫
    cjH
      (adHo c r hr) 2 ≪≫ gEW
end
end Poincare.Topology
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u
namespace Poincare.Topology
variable {X Y : Type u} [Qc X] [Qc Y]
def bpP (K U : Set X) :
    ahz ((Subtype.val : U → X) ⁻¹' Kᶜ) ⟶ bpK K :=
  bbD Kᶜ U
theorem sm3
    (K U : Set X) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (n : Nat) :
    IsIso (homologyMap (bpP K U) n) := by
  apply eWw Kᶜ U hK.isOpen_compl hU ?_ n
  apply Set.eq_univ_iff_forall.mpr
  intro x
  by_cases hx : x ∈ K
  · exact Or.inr (hKU hx)
  · exact Or.inl hx
def c6W
    (K U : Set X) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (n : Nat) :
    a2o ((Subtype.val : U → X) ⁻¹' Kᶜ) n ≅
      aiG K n := by
  let := sm3 K U hK hU hKU n
  exact asIso (homologyMap (bpP K U) n)
theorem slO
    {K L : Set X} (hLK : L ⊆ K) (U : Set X) :
    bpP K U ≫ aP0 hLK =
      aAK
        (Set.preimage_mono (Set.compl_subset_compl.mpr hLK)) ≫ bpP L U := by
  apply (cancel_epi (agk ((Subtype.val : U → X) ⁻¹' Kᶜ))).mp
  rw [← Category.assoc, bpP, bRv,
    Category.assoc, bBa,
    ← Category.assoc, bnO,
    bpP, bRv]
def eWt (e : X ≃ₜ Y) (A : Set X) (B : Set Y)
    (h : ∀ x, x ∈ A ↔ e x ∈ B) : ahz A ≅ ahz B :=
  cokernel.mapIso _ _
    (aju.mapIso (TopCat.isoOfHomeo (e.subtype h)))
    (aju.mapIso (TopCat.isoOfHomeo e)) (by
      simp only [Functor.mapIso_hom, ahU, ← Functor.map_comp]
      rfl)
@[reassoc (attr := simp)]
theorem gKM
    (e : X ≃ₜ Y) (A : Set X) (B : Set Y) (h : ∀ x, x ∈ A ↔ e x ∈ B) :
    agk A ≫ (eWt e A B h).hom =
      aju.map (TopCat.ofHom (e : C(X, Y))) ≫
        agk B := by
  simp only [eWt, cokernel.mapIso_hom, cokernel.map,
    cokernel.π_desc, Functor.mapIso_hom]
  rfl
def aeVt (e : Qu X Y)
    (K : Set X) (hK : K ⊆ e.source) :
    ahz ((Subtype.val : e.source → X) ⁻¹' Kᶜ) ≅
      ahz ((Subtype.val : e.target → Y) ⁻¹' (e '' K)ᶜ) :=
  eWt e.toHomeomorphSourceTarget _ _ (by
    intro p
    change p.val ∉ K ↔ e p.val ∉ e '' K
    constructor
    · intro hp he
      obtain ⟨k, hk, hkp⟩ := he
      exact hp ((e.injOn (hK hk) p.property hkp) ▸ hk)
    · intro hp hk
      exact hp ⟨p.val, hk, rfl⟩)
@[reassoc (attr := simp)]
theorem afLh
    (e : Qu X Y) (K : Set X) (hK : K ⊆ e.source) :
    agk ((Subtype.val : e.source → X) ⁻¹' Kᶜ) ≫
      (aeVt e K hK).hom =
        aju.map (TopCat.ofHom
          (e.toHomeomorphSourceTarget : C(e.source, e.target))) ≫
            agk ((Subtype.val : e.target → Y) ⁻¹' (e '' K)ᶜ) :=
  gKM _ _ _ _
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u
namespace Poincare.Topology
variable {E : Type u} [Qi E] [Qo Real E]
theorem nJq
    (K : Set E) (hK : Qk K) (hconv : Convex Real K)
    (x : E) (hx : x ∈ K) :
    QuasiIso (aP0 (Set.singleton_subset_iff.mpr hx)) := by
  let O : Set E := Kᶜ
  let P : Set E := {x}ᶜ
  let incl : zY O ⟶ zY P := aju.map
    (TopCat.ofHom (r02 K x hx))
  have hI : QuasiIso incl := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    change IsIso (cjH
      (nwx K hK hconv x hx) n).hom
    infer_instance
  let F : cqf O ⟶ cqf P :=
    { τ₁ := incl
      τ₂ := 𝟙 (zY E)
      τ₃ := aP0 (Set.singleton_subset_iff.mpr hx)
      comm₁₂ := by
        change incl ≫ ahU P = ahU O ≫ 𝟙 _
        rw [Category.comp_id]
        dsimp only [incl, ahU]
        rw [← Functor.map_comp]
        rfl
      comm₂₃ := by
        change 𝟙 _ ≫ agk P =
          agk O ≫ aP0 _
        rw [Category.id_comp, bBa] }
  exact HomologySequence.quasiIso_τ₃ F
    (bRw O) (bRw P) hI
      (by change QuasiIso (𝟙 (zY E)); infer_instance)
theorem i5e
    (K : Set E) (hK : Qk K) (hconv : Convex Real K)
    (x : E) (hx : x ∈ K) (n : Nat) :
    IsIso (ahH (Set.singleton_subset_iff.mpr hx) n) := by
  let := nJq K hK hconv x hx
  change IsIso (homologyMap (aP0 _) n)
  infer_instance
def aeU6
    (K : Set (Qa Real (Fin 3))) (hK : Qk K)
    (hconv : Convex Real K) (x : Qa Real (Fin 3)) (hx : x ∈ K) :
    aiG K 3 ≅ akY :=
  g1K Kᶜ 1 ≪≫
    cjH
      ((nwx K hK hconv x hx).trans
        ((nwy x).toHomotopyEquiv.trans
          (e6K (Qa Real (Fin 3))))) 2 ≪≫
    gEW
theorem aeRD
    (K : Set (Qa Real (Fin 3))) (hK : Qk K)
    (hconv : Convex Real K) (x : Qa Real (Fin 3)) (hx : x ∈ K) (n : Nat) :
    IsZero (aiG K (n + 4)) :=
  (smM n).of_iso
    (g1K Kᶜ (n + 2) ≪≫
      cjH
        ((nwx K hK hconv x hx).trans
          ((nwy x).toHomotopyEquiv.trans
            (e6K (Qa Real (Fin 3))))) (n + 3))
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u v
namespace Poincare.Topology
variable {X : Type u} [Qc X]
theorem i5d (n : Nat) :
    IsZero (aiG (∅ : Set X) n) := by
  let e : TopCat.of (Set.univ : Set X) ≅ TopCat.of X :=
    TopCat.isoOfHomeo (Homeomorph.Set.univ X)
  have : IsIso (ahU (Set.univ : Set X)) := by
    change IsIso (aju.map e.hom)
    infer_instance
  change IsZero ((ahz (∅ : Set X)ᶜ).homology n)
  rw [Set.compl_empty]
  exact (homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) n).map_isZero
    (isZero_cokernel_of_epi (ahU (Set.univ : Set X)))
theorem nJA
    {ι : Type v} (s : Finset ι) (F : ι → Set X) (d : Nat)
    (hF : ∀ i ∈ s, IsClosed (F i))
    (hI : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ n : Nat,
      IsZero (aiG (⋂ i ∈ t, F i) (n + d))) :
    ∀ n : Nat, IsZero (aiG (⋃ i ∈ s, F i) (n + d)) := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty =>
      intro n
      simpa using (i5d (X := X) (n + d))
  | @insert a s ha ih =>
      intro n
      have hrest : ∀ i ∈ s, IsClosed (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have nK2 : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ m : Nat,
          IsZero (aiG (⋂ i ∈ t, F i) (m + d)) :=
        fun t ht htn m => hI t (ht.trans (Finset.subset_insert a s)) htn m
      have hG : ∀ i ∈ s, IsClosed (F a ∩ F i) :=
        fun i hi => (hF a (Finset.mem_insert_self a s)).inter (hrest i hi)
      have hGI : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ m : Nat,
          IsZero (aiG (⋂ i ∈ t, F a ∩ F i) (m + d)) := by
        intro t ht htn m
        have h := hI (insert a t) (Finset.insert_subset_insert a ht)
          (Finset.insert_nonempty a t) m
        rw [Finset.set_biInter_insert] at h
        have he : (⋂ i ∈ t, F a ∩ F i) = F a ∩ ⋂ i ∈ t, F i :=
          Set.inter_biInter htn.to_set F (F a)
        rw [he]
        exact h
      have adq : IsZero
          (aiG (F a ∩ ⋃ i ∈ s, F i) ((n + d) + 1)) := by
        have h := ih (fun i => F a ∩ F i) hG hGI (n + 1)
        simpa only [Set.inter_iUnion, Nat.add_right_comm n 1 d] using h
      have ha₀ : IsZero (aiG (F a) (n + d)) := by
        simpa using hI {a} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a s))
          (Finset.singleton_nonempty a) n
      rw [Finset.set_biUnion_insert]
      exact g4X (F a) (⋃ i ∈ s, F i)
        (hF a (Finset.mem_insert_self a s)) (isClosed_biUnion_finset hrest) (n + d)
        adq ha₀ (ih F hrest nK2 n)
theorem skW
    {ι : Type v} (s : Finset ι) (F : ι → Set X) (d : Nat)
    (hF : ∀ i ∈ s, IsClosed (F i))
    (hI : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ n : Nat,
      IsZero (aiG (⋂ i ∈ t, F i) (n + (d + 1))))
    (hD : ∀ i ∈ s, ∀ a : aiG (F i) d,
      (∀ x : X, ∀ hx : x ∈ F i,
        ahH (Set.singleton_subset_iff.mpr hx) d a = 0) →
      a = 0)
    (a : aiG (⋃ i ∈ s, F i) d)
    (ha : ∀ x : X, ∀ hx : x ∈ ⋃ i ∈ s, F i,
      ahH (Set.singleton_subset_iff.mpr hx) d a = 0) :
    a = 0 := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty =>
      have h := i5d (X := X) d
      have h' : IsZero (aiG (⋃ i ∈ (∅ : Finset ι), F i) d) := by
        simpa using h
      exact (ModuleCat.isZero_iff_subsingleton.mp h').elim _ _
  | @insert i s hi ih =>
      revert a
      rw [Finset.set_biUnion_insert]
      intro a ha
      have hrest : ∀ j ∈ s, IsClosed (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
      have nK2 : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ n : Nat,
          IsZero (aiG (⋂ j ∈ t, F j) (n + (d + 1))) :=
        fun t ht htn n => hI t (ht.trans (Finset.subset_insert i s)) htn n
      have hG : ∀ j ∈ s, IsClosed (F i ∩ F j) :=
        fun j hj => (hF i (Finset.mem_insert_self i s)).inter (hrest j hj)
      have hGI : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ n : Nat,
          IsZero (aiG (⋂ j ∈ t, F i ∩ F j) (n + (d + 1))) := by
        intro t ht htn n
        have h := hI (insert i t) (Finset.insert_subset_insert i ht)
          (Finset.insert_nonempty i t) n
        rw [Finset.set_biInter_insert] at h
        have he : (⋂ j ∈ t, F i ∩ F j) = F i ∩ ⋂ j ∈ t, F j :=
          Set.inter_biInter htn.to_set F (F i)
        rw [he]
        exact h
      have adq : IsZero
          (aiG (F i ∩ ⋃ j ∈ s, F j) (d + 1)) := by
        have h := nJA s
          (fun j => F i ∩ F j) (d + 1) hG hGI 0
        simpa only [Set.inter_iUnion, Nat.zero_add] using h
      apply fzz (F i) (⋃ j ∈ s, F j)
        (hF i (Finset.mem_insert_self i s)) (isClosed_biUnion_finset hrest) d adq
      · rw [map_zero]
        apply hD i (Finset.mem_insert_self i s)
        intro x hx
        rw [← ConcreteCategory.comp_apply, dwH]
        exact ha x (Set.mem_union_left _ hx)
      · rw [map_zero]
        apply ih F hrest nK2 (fun j hj => hD j (Finset.mem_insert_of_mem hj))
        intro x hx
        rw [← ConcreteCategory.comp_apply, dwH]
        exact ha x (Set.mem_union_right _ hx)
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex Set
universe u
namespace Poincare.Topology
variable {X : Type u} [Qc X]
theorem g4S : ahU (∅ : Set X) = 0 := by
  classical
  have hzero (n : Nat) (a : (zY (∅ : Set X)).X n) : a = 0 := by
    apply (aCU (∅ : Set X) n).injective
    ext s
    exact (s ⟨Pi.single (0 : Fin (n + 1)) 1, single_mem_stdSimplex Real 0⟩).property.elim
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  rw [hzero n a]
  simp
theorem eWv :
    IsIso (agk (∅ : Set X)) := by
  change IsIso (cokernel.π (ahU (∅ : Set X)))
  rw [g4S]
  infer_instance
def f4h (X : Type u) [Qc X] (n : Nat) :
    ayQ X n ≅ aiG (univ : Set X) n := by
  let := eWv (X := X)
  have : IsIso (a9o (∅ : Set X) n) := by
    change IsIso ((homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) n).map
      (agk (∅ : Set X)))
    infer_instance
  change ayQ X n ≅ a2o (univ : Set X)ᶜ n
  rw [Set.compl_univ]
  exact asIso (a9o (∅ : Set X) n)
end Poincare.Topology
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Poincare.Analysis.Elliptic
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem ad6g
    {O : Set E} {u v φ : E → ℝ} {A B ε : ℝ≥0}
    (hu : Jd A u O) (hv : Jd B v O)
    (zL : ∀ x ∈ O, |u x - v x| ≤ ε)
    (hφ : Qj ℝ (⊤ : ℕ∞) φ) (hφc : Qh φ)
    (hφO : tsupport φ ⊆ O) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) :
    (∀ x, 0 ≤ φ x * (v x - u x + ε)) ∧
      ∃ D : ℝ≥0, LipschitzWith D (fun x => φ x * (v x - u x + ε)) := by
  have hdiff : Jd (B + A) (fun x => v x - u x + (ε : ℝ)) O := by
    simpa using (hv.sub hu).add (LipschitzWith.const (ε : ℝ)).lipschitzOnWith
  obtain ⟨w, hw, heq⟩ := hdiff.extend_real
  let z : E → ℝ := fun x => max 0 (min (2 * (ε : ℝ)) (w x))
  have hz : LipschitzWith (B + A) z := (hw.const_min _).const_max _
  have hz0 (x) : 0 ≤ z x := le_max_left _ _
  have hzB (x) : z x ≤ 2 * (ε : ℝ) :=
    max_le (by positivity) (min_le_left _ _)
  have hprod : (fun x => φ x * z x) = (fun x => φ x * (v x - u x + ε)) := by
    funext x
    by_cases hx : φ x = 0
    · simp only [hx, zero_mul]
    · have xQ := hφO (subset_tsupport _ hx)
      have hb := abs_le.mp (zL x xQ)
      have hlo : 0 ≤ v x - u x + (ε : ℝ) := by linarith
      have hhi : v x - u x + (ε : ℝ) ≤ 2 * (ε : ℝ) := by linarith
      simp only [z, ← heq xQ, min_eq_right hhi, max_eq_right hlo]
  constructor
  · intro x
    rw [← congrFun hprod x]
    exact mul_nonneg (hφ0 x) (hz0 x)
  rw [← hprod]
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ (by simp)
  refine ⟨B + A + 2 * ε * C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hp := hC.dist_le_mul x y
  have hq := hz.dist_le_mul x y
  simp only [Real.dist_eq] at hp hq ⊢
  calc
    |φ x * z x - φ y * z y| = |φ x * (z x - z y) + z y * (φ x - φ y)| := by ring_nf
    _ ≤ |φ x * (z x - z y)| + |z y * (φ x - φ y)| := abs_add_le _ _
    _ = φ x * |z x - z y| + z y * |φ x - φ y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hφ0 x), abs_of_nonneg (hz0 y)]
    _ ≤ 1 * ((B + A : ℝ≥0) * dist x y) + (2 * (ε : ℝ)) * (C * dist x y) :=
      add_le_add (mul_le_mul (hφ1 x) hq (abs_nonneg _) (by norm_num))
        (mul_le_mul (hzB y) hp (abs_nonneg _) (by positivity))
    _ = ((B + A + 2 * ε * C : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
theorem sar
    {O : Set E} (hO : IsOpen O) {F : Fin d → E → ℝ} {f u v φ : E → ℝ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict O))
    (hf : MemLp f 2 (volume.restrict O))
    (hle : ∀ ψ : E → ℝ, Qj ℝ (⊤ : ℕ∞) ψ → Qh ψ →
      tsupport ψ ⊆ O → (∀ x, 0 ≤ ψ x) →
      (∫ x in O, ∑ i, F i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) ≤
        ∫ x in O, f x * ψ x)
    {A B ε : ℝ≥0} (hu : Jd A u O) (hv : Jd B v O)
    (zL : ∀ x ∈ O, |u x - v x| ≤ ε)
    (hφ : Qj ℝ (⊤ : ℕ∞) φ) (hφc : Qh φ)
    (hφO : tsupport φ ⊆ O) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) :
    (∫ x in O, ∑ i, F i x *
      (φ x * (fderiv ℝ v x (EuclideanSpace.single i 1) -
        fderiv ℝ u x (EuclideanSpace.single i 1)) +
        (v x - u x + ε) * fderiv ℝ φ x (EuclideanSpace.single i 1))) ≤
      ∫ x in O, f x * (φ x * (v x - u x + ε)) := by
  obtain ⟨hψ0, C, hψ⟩ := ad6g hu hv zL hφ hφc hφO hφ0 hφ1
  have h := sap hO hF hf hle hψ hψ0
    hφc.mul_right ((tsupport_mul_subset_left (f := φ)).trans hφO)
  convert h using 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hO.measurableSet,
    ae_restrict_of_ae (hu.ae_differentiableWithinAt_of_mem (μ := volume)),
    ae_restrict_of_ae (hv.ae_differentiableWithinAt_of_mem (μ := volume))] with x hx hux hvx
  have du := (hux hx).differentiableAt (hO.mem_nhds hx)
  have dv := (hvx hx).differentiableAt (hO.mem_nhds hx)
  rw [fderiv_fun_mul (d := fun x => v x - u x + (ε : ℝ))
    (hφ.differentiable (by simp) x) ((dv.sub du).add_const _),
    fderiv_add_const, fderiv_fun_sub dv du]
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.aOi
open Poincare.Analysis.Sobolev.eF5
open Poincare.Analysis.Sobolev.bR5
open Poincare.Analysis.Sobolev.dM7
open Poincare.Analysis.Sobolev.beM
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
  RealInnerProductSpace
namespace Poincare.Analysis.Sobolev.kB0
variable {d : ℕ} [NeZero d]
local notation "EuclN" => EuclideanSpace ℝ (Fin d)
private lemma aea6
    {Ω : Set EuclN} (B : apg d Ω)
    (V : Fin d → ℝ) (k : Fin d) (h : ℝ) {x : EuclN}
    (nBS : x + h • EuclideanSpace.single k 1 ∈ Ω) :
    B.lam * ∑ i : Fin d, (V i)^2 ≤
      ∑ i : Fin d, ∑ j : Fin d,
        B.a (x + h • EuclideanSpace.single k 1) i j * V i * V j := by
  classical
  set y : EuclN := x + h • EuclideanSpace.single k 1 with hy_def
  set ξ : EuclN := WithLp.toLp 2 V with afGI
  have sbn : ξ.ofLp = V := by
    change (WithLp.toLp 2 V : EuclN).ofLp = V
    rfl
  have aea7 : ‖ξ‖ ^ 2 = ∑ i : Fin d, (V i)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl ?_
    intro i _
    change ‖(WithLp.toLp 2 V : EuclN) i‖ ^ 2 = _
    have : (WithLp.toLp 2 V : EuclN) i = V i := by rfl
    rw [this, Real.norm_eq_abs, sq_abs]
  have bVM : B.lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, Poincare.Analysis.Sobolev.Weak.bEH (B.a y) ξ⟫_ℝ :=
    B.coercive y nBS ξ
  have h_inner :
      ⟪ξ, Poincare.Analysis.Sobolev.Weak.bEH (B.a y) ξ⟫_ℝ =
        ∑ i : Fin d, ∑ j : Fin d, B.a y i j * V i * V j := by
    have aea8 : (Poincare.Analysis.Sobolev.Weak.bEH (B.a y) ξ).ofLp = (B.a y).mulVec V := by
      rw [Poincare.Analysis.Sobolev.Weak.i9Y, sbn]
    change (Poincare.Analysis.Sobolev.Weak.bEH (B.a y) ξ).ofLp ⬝ᵥ star ξ.ofLp = _
    rw [aea8, sbn]
    have aea9 : (star V : Fin d → ℝ) = V := by funext i; simp
    rw [aea9]
    change ∑ i : Fin d, (B.a y).mulVec V i * V i = _
    refine Finset.sum_congr rfl ?_
    intro i _
    change (∑ j : Fin d, B.a y i j * V j) * V i = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [h_inner] at bVM
  rw [← aea7]
  exact bVM
theorem nBQ
    {Ω : Set EuclN} (B : apg d Ω)
    {g : Fin d → EuclN → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure EuclN))
    {η : EuclN → ℝ} (bBH : Qj ℝ (⊤ : ℕ∞) η)
    (aLB : Qh η)
    {Ω' : Set EuclN}
    (aeba : closure Ω' ⊆ Ω)
    {R₀ : ℝ}
    (bxe : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d) {h : ℝ} (aS8 : |h| ≤ R₀) :
    B.lam *
      ∫ x, (η x)^2 *
        ∑ i : Fin d, (Poincare.Analysis.Sobolev.oI k h (g i) x)^2
        ∂(volume : Measure EuclN)
    ≤ ∫ x, ∑ i : Fin d, ∑ j : Fin d,
        (Poincare.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j)) x *
        (η x)^2 *
        Poincare.Analysis.Sobolev.oI k h (g i) x *
        Poincare.Analysis.Sobolev.oI k h (g j) x
      ∂(volume : Measure EuclN) := by
  classical
  have aebb : Metric.cthickening |h| (tsupport η) ⊆ Ω :=
    (bxe aS8).trans (subset_closure.trans aeba)
  have d1L : ∀ x : EuclN,
      B.lam * ((η x)^2 *
          ∑ i : Fin d, (Poincare.Analysis.Sobolev.oI k h (g i) x)^2) ≤
        ∑ i : Fin d, ∑ j : Fin d,
          (Poincare.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x *
          (η x)^2 *
          Poincare.Analysis.Sobolev.oI k h (g i) x *
          Poincare.Analysis.Sobolev.oI k h (g j) x := by
    intro x
    by_cases hx : x ∈ tsupport η
    · have nBS : x + h • EuclideanSpace.single k 1 ∈ Ω := by
        apply aebb
        refine Metric.mem_cthickening_of_dist_le _ x |h| (tsupport η) hx ?_
        have dLj :
            ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
        have gis :
            dist (x + h • EuclideanSpace.single k 1) x = |h| := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, dLj, mul_one,
            Real.norm_eq_abs]
        rw [gis]
      set V : Fin d → ℝ := fun i =>
        Poincare.Analysis.Sobolev.oI k h (g i) x with nBT
      have aebc := aea6 (d := d) B V k h nBS
      have nBU : 0 ≤ (η x)^2 := sq_nonneg _
      have h_mul := mul_le_mul_of_nonneg_left aebc nBU
      have aebd : ∀ i j : Fin d,
          Poincare.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j) x =
          B.a (x + h • EuclideanSpace.single k 1) i j := by
        intro i j; rfl
      have cXF :
          B.lam * ((η x)^2 * ∑ i : Fin d, (V i)^2) =
            (η x)^2 * (B.lam * ∑ i : Fin d, (V i)^2) := by ring
      rw [cXF]
      refine h_mul.trans ?_
      apply le_of_eq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [aebd i j]
      ring
    · have sbp : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      have cFG : B.lam * ((η x)^2 *
          ∑ i : Fin d, (Poincare.Analysis.Sobolev.oI k h (g i) x)^2) = 0 := by
        rw [sbp]; ring
      rw [cFG]
      have dLm : ∑ i : Fin d, ∑ j : Fin d,
          (Poincare.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x *
          (η x)^2 *
          Poincare.Analysis.Sobolev.oI k h (g i) x *
          Poincare.Analysis.Sobolev.oI k h (g j) x = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i _
        refine Finset.sum_eq_zero ?_
        intro j _
        rw [sbp]; ring
      rw [dLm]
  have aebe :
      B.lam *
        ∫ x, (η x)^2 *
          ∑ i : Fin d, (Poincare.Analysis.Sobolev.oI k h (g i) x)^2
        ∂(volume : Measure EuclN) =
      ∫ x, B.lam * ((η x)^2 *
          ∑ i : Fin d, (Poincare.Analysis.Sobolev.oI k h (g i) x)^2)
        ∂(volume : Measure EuclN) := by
    rw [integral_const_mul]
  rw [aebe]
  have aebf : Qj ℝ (⊤ : ℕ∞) η := bBH
  have nBv : Integrable (fun x : EuclN => B.lam * ((η x)^2 *
      ∑ i : Fin d, (Poincare.Analysis.Sobolev.oI k h (g i) x)^2))
      (volume : Measure EuclN) := by
    have giq : ∀ i : Fin d, Integrable (fun x : EuclN =>
        (η x)^2 * (Poincare.Analysis.Sobolev.oI k h (g i) x)^2)
        (volume : Measure EuclN) := by
      intro i
      have hint := fAT (d := d) aVc aebf
        aLB i k h 1
      have h_eq : (fun x : EuclN => (η x)^2 *
          (Poincare.Analysis.Sobolev.oI k h (g i) x)^2) =
          (fun x : EuclN => 1 * (η x)^2 *
          (Poincare.Analysis.Sobolev.oI k h (g i) x)^2) := by
        funext x; ring
      rw [h_eq]
      exact hint
    have elv := integrable_finsetSum (Finset.univ : Finset (Fin d))
      (fun i _ => giq i)
    have aebg : (fun x : EuclN => B.lam * ((η x)^2 *
        ∑ i : Fin d, (Poincare.Analysis.Sobolev.oI k h (g i) x)^2)) =
        (fun x : EuclN => B.lam * ∑ i : Fin d,
          (η x)^2 * (Poincare.Analysis.Sobolev.oI k h (g i) x)^2) := by
      funext x
      rw [Finset.mul_sum]
    rw [aebg]
    exact elv.const_mul B.lam
  have aebh : ∀ i j : Fin d, Integrable (fun x : EuclN =>
      (Poincare.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j)) x *
      (η x)^2 *
      Poincare.Analysis.Sobolev.oI k h (g i) x *
      Poincare.Analysis.Sobolev.oI k h (g j) x)
      (volume : Measure EuclN) := by
    intro i j
    classical
    have b36 : Qp (fun x : EuclN => η x ^ 2) := bBH.continuous.pow 2
    have dwn : Qh (fun x : EuclN => η x ^ 2) := by
      have heq : (fun y : EuclN => η y ^ 2) = (fun y : EuclN => η y * η y) := by
        funext y; ring
      rw [heq]; exact aLB.mul_right
    obtain ⟨Mη2, _, hMη2⟩ :=
      di5 b36 dwn
    have sbq : Qp
        (Poincare.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j)) := by
      unfold Poincare.Analysis.Sobolev.translate
      exact (B.cYn i j).comp (continuous_id.add continuous_const)
    have aebi : Qp
        (fun x : EuclN => (η x)^2 *
          (Poincare.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x) :=
      b36.mul sbq
    have nBw : Qh
        (fun x : EuclN => (η x)^2 *
          (Poincare.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x) :=
      dwn.mul_right
    obtain ⟨elC, aebj, aebk⟩ :=
      di5 aebi nBw
    have e7s : ∀ i', MemLp
        (Poincare.Analysis.Sobolev.oI k h (g i')) 2
        (volume : Measure EuclN) :=
      fun i' => b35 k h (aVc i')
    have g3A : ∀ i', Integrable (fun x : EuclN =>
        (Poincare.Analysis.Sobolev.oI k h (g i') x)^2)
        (volume : Measure EuclN) := by
      intro i'
      have giA : Integrable (fun x : EuclN =>
          ‖Poincare.Analysis.Sobolev.oI k h (g i') x‖ ^ (2 : ℕ))
          (volume : Measure EuclN) := by
        have hh := (e7s i').integrable_norm_rpow
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        have cFF : (2 : ℝ≥0∞).toReal = 2 := by show ENNReal.toReal 2 = 2; rfl
        rw [cFF] at hh
        have heq : (fun x : EuclN =>
            ‖Poincare.Analysis.Sobolev.oI k h (g i') x‖ ^ (2 : ℝ)) =
            (fun x : EuclN =>
            ‖Poincare.Analysis.Sobolev.oI k h (g i') x‖ ^ (2 : ℕ)) := by
          funext x
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_cast, Real.rpow_natCast]
        rw [heq] at hh
        exact hh
      have heq2 : (fun x : EuclN =>
          (Poincare.Analysis.Sobolev.oI k h (g i') x)^2) =
          (fun x : EuclN =>
          ‖Poincare.Analysis.Sobolev.oI k h (g i') x‖ ^ (2 : ℕ)) := by
        funext x
        rw [Real.norm_eq_abs, sq_abs]
      rw [heq2]
      exact giA
    have aebl : Integrable (fun x : EuclN => (elC / 2) *
        ((Poincare.Analysis.Sobolev.oI k h (g i) x)^2 +
         (Poincare.Analysis.Sobolev.oI k h (g j) x)^2))
        (volume : Measure EuclN) :=
      ((g3A i).add (g3A j)).const_mul (elC / 2)
    have aebm : AEStronglyMeasurable
        (fun x : EuclN =>
          (Poincare.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x *
          (η x)^2 *
          Poincare.Analysis.Sobolev.oI k h (g i) x *
          Poincare.Analysis.Sobolev.oI k h (g j) x)
        (volume : Measure EuclN) := by
      have aebn : AEStronglyMeasurable
          (Poincare.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j))
          (volume : Measure EuclN) := sbq.aestronglyMeasurable
      have aebo : AEStronglyMeasurable (fun x : EuclN => (η x)^2)
          (volume : Measure EuclN) := b36.aestronglyMeasurable
      have aebp : AEStronglyMeasurable
          (Poincare.Analysis.Sobolev.oI k h (g i))
          (volume : Measure EuclN) :=
        elw (d := d) k h (aVc i).aestronglyMeasurable
      have aebq : AEStronglyMeasurable
          (Poincare.Analysis.Sobolev.oI k h (g j))
          (volume : Measure EuclN) :=
        elw (d := d) k h (aVc j).aestronglyMeasurable
      exact ((aebn.mul aebo).mul aebp).mul aebq
    refine aebl.mono' aebm ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    set X : ℝ := Poincare.Analysis.Sobolev.oI k h (g i) x with afGL
    set Y : ℝ := Poincare.Analysis.Sobolev.oI k h (g j) x with afGM
    set kB3 : ℝ := (Poincare.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j)) x * (η x)^2 with aebr
    have afGN : (Poincare.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j)) x * (η x)^2 =
        (η x)^2 * (Poincare.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j)) x := by ring
    have aebs : |kB3| ≤ elC := by
      rw [aebr]
      have hb := aebk x
      have aebt :
          (Poincare.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x * (η x) ^ 2 =
          (η x) ^ 2 * (Poincare.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x := by ring
      rw [aebt]
      exact hb
    have cXF : (Poincare.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j)) x * (η x)^2 *
        Poincare.Analysis.Sobolev.oI k h (g i) x *
        Poincare.Analysis.Sobolev.oI k h (g j) x =
        kB3 * X * Y := by
      change (Poincare.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j)) x * (η x)^2 * X * Y =
        (Poincare.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j)) x * (η x)^2 * X * Y
      rfl
    rw [cXF]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have aebu : 0 ≤ |X| := abs_nonneg _
    have aebv : 0 ≤ |Y| := abs_nonneg _
    have bpN : |kB3| * |X| ≤ elC * |X| :=
      mul_le_mul_of_nonneg_right aebs aebu
    have bVs : |kB3| * |X| * |Y| ≤ elC * |X| * |Y| :=
      mul_le_mul_of_nonneg_right bpN aebv
    have afGO : 2 * |X| * |Y| ≤ X^2 + Y^2 := by
      have h := two_mul_le_add_sq |X| |Y|
      rw [sq_abs, sq_abs] at h
      exact h
    have aebw : |X| * |Y| ≤ (1/2) * (X^2 + Y^2) := by linarith
    have i92 : elC * |X| * |Y| ≤ elC * ((1/2) * (X^2 + Y^2)) := by
      have e7t : elC * |X| * |Y| = elC * (|X| * |Y|) := by ring
      rw [e7t]
      exact mul_le_mul_of_nonneg_left aebw aebj
    have h_final : elC * ((1/2) * (X^2 + Y^2)) = (elC / 2) * (X^2 + Y^2) := by ring
    rw [← h_final]
    exact bVs.trans i92
  have jau : Integrable (fun x : EuclN => ∑ i : Fin d, ∑ j : Fin d,
      (Poincare.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j)) x *
      (η x)^2 *
      Poincare.Analysis.Sobolev.oI k h (g i) x *
      Poincare.Analysis.Sobolev.oI k h (g j) x)
      (volume : Measure EuclN) := by
    have h_inner : ∀ i : Fin d, Integrable (fun x : EuclN =>
        ∑ j : Fin d,
        (Poincare.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j)) x *
        (η x)^2 *
        Poincare.Analysis.Sobolev.oI k h (g i) x *
        Poincare.Analysis.Sobolev.oI k h (g j) x)
        (volume : Measure EuclN) :=
      fun i => integrable_finsetSum _ (fun j _ => aebh i j)
    exact integrable_finsetSum _ (fun i _ => h_inner i)
  exact integral_mono nBv jau d1L
end Poincare.Analysis.Sobolev.kB0
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
open Poincare.Analysis.Sobolev.Euclidean
open Poincare.Analysis.Sobolev.cYz
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem aeof {x₀ : E} {R : ℝ} (hR : 0 < R) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → ℝ}, Qj ℝ (⊤ : ℕ∞) u →
      ∀ x ∈ Metric.ball x₀ (R / 2),
        ‖iteratedFDeriv ℝ m u x‖ ≤
          C * (avl 2 (Metric.ball x₀ R) (m + 1 + d) u).toReal := by
  classical
  let Ω := Metric.ball x₀ R
  let k := m + 1 + d
  obtain ⟨χ, A, hχ, hχc, hχs, awy, hA, aix⟩ :=
    aeod hR k
  obtain ⟨p, hp, hp₂, hdp, hreg⟩ :=
    d1R.nC9 (d : ℝ) (d + 1)
      (by omega) (by norm_num : (1 : ℝ) < 2)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) d])
  obtain ⟨q, T, hq, hdq, hT, aeog⟩ :=
    aen6 (Ω := Ω) isOpen_ball m d hp hreg hdp
  obtain ⟨B, hB, kMX⟩ :=
    Poincare.Analysis.Sobolev.dM4.sbN
      hdq hR m
  let N : ℝ≥0∞ := ∑ j ∈ Finset.range (k + 1), (Fintype.card (Fin j → Fin d) : ℝ≥0∞)
  let V : ℝ≥0∞ := (volume.restrict Ω) univ ^
    (1 / (ENNReal.ofReal p).toReal - 1 / (2 : ℝ≥0∞).toReal)
  let Q : ℝ≥0∞ := ENNReal.ofReal T * N * V * ENNReal.ofReal A
  have sdQ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have aeoh : ENNReal.ofReal p ≤ (2 : ℝ≥0∞) := by
    simpa using ENNReal.ofReal_le_ofReal hp₂.le
  have aeoi : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal hq
  have hN : N ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun j hj => ENNReal.natCast_ne_top _)
  have hV : V ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg
    · rw [ENNReal.toReal_ofReal (lt_of_lt_of_le zero_lt_one hp).le]
      norm_num only [ENNReal.toReal_ofNat]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le
        (lt_of_lt_of_le zero_lt_one hp) hp₂.le)
    · rw [Measure.restrict_apply_univ]
      exact measure_ball_lt_top.ne
  have hQ : Q ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN) hV)
    ENNReal.ofReal_ne_top
  refine ⟨B * Q.toReal, mul_nonneg hB ENNReal.toReal_nonneg, ?_⟩
  intro u hu x hx
  let v : E → ℝ := fun y => χ y * u y
  have hv : Qj ℝ (⊤ : ℕ∞) v := hχ.mul hu
  have hvc : Qh v := hχc.mul_right
  have hvs : tsupport v ⊆ Ω := tsupport_mul_subset_left.trans hχs
  have hvp : ac4 k (ENNReal.ofReal p) v Ω :=
    enY isOpen_ball hv hvc hvs sdQ k
  obtain ⟨hvq, mru⟩ := aeog hvc hvs hvp
  have aDT : avl (ENNReal.ofReal q) Ω (m + 1) v ≤
      Q * avl 2 Ω k u := by
    calc
      avl (ENNReal.ofReal q) Ω (m + 1) v ≤
          avz (m + 1) (ENNReal.ofReal q) v Ω :=
        sbU isOpen_ball aeoi (m + 1) hv hvc hvs
      _ ≤ ENNReal.ofReal T * avz k (ENNReal.ofReal p) v Ω := mru
      _ ≤ ENNReal.ofReal T * (N * avl (ENNReal.ofReal p) Ω k v) := by
        gcongr
        exact aeoa isOpen_ball sdQ k hv hvc hvs
      _ ≤ ENNReal.ofReal T * (N * (avl 2 Ω k v * V)) := by
        gcongr
        exact aeob aeoh k hv
      _ ≤ ENNReal.ofReal T * (N *
          ((ENNReal.ofReal A * avl 2 Ω k u) * V)) := by
        gcongr
        exact aix hu
      _ = Q * avl 2 Ω k u := by dsimp [Q]; ring
  have hfinite : avl 2 Ω k u ≠ ⊤ := by
    simpa using sdP (by norm_num : (0 : ℝ) < 2) hR k hu
  have aeoj : (avl (ENNReal.ofReal q) Ω (m + 1) v).toReal ≤
      Q.toReal * (avl 2 Ω k u).toReal := by
    simpa only [ENNReal.toReal_mul] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top hQ hfinite) aDT
  have hsum : (avl (ENNReal.ofReal q) Ω (m + 1) v).toReal =
      ∑ j ∈ Finset.range (m + 2),
        (eLpNorm (fun y => ‖iteratedFDeriv ℝ j v y‖)
          (ENNReal.ofReal q) (volume.restrict Ω)).toReal := by
    apply ENNReal.toReal_sum
    intro j hj
    exact (ENNReal.lt_top_of_sum_ne_top
      (sdP (lt_of_lt_of_le zero_lt_one hq) hR (m + 1) hv) hj).ne
  have heq : v =ᶠ[𝓝 x] u := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    simp only [v, awy hy, one_mul]
  have nQ : iteratedFDeriv ℝ m v x = iteratedFDeriv ℝ m u x :=
    (heq.iteratedFDeriv ℝ m).eq_of_nhds
  have hm := kMX hv x hx
  rw [nQ, ← hsum] at hm
  exact hm.trans ((mul_le_mul_of_nonneg_left aeoj hB).trans_eq (mul_assoc _ _ _).symm)
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Poincare.Analysis.Elliptic.Iteration
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
theorem nEE {V : Set E} (hV : IsOpen V)
    (hc : Qk (closure V)) (r : ℕ) {a : E → ℝ}
    (ha : Qj ℝ (⊤ : ℕ∞) a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p →
      ∀ {u : E → ℝ}, Qj ℝ (⊤ : ℕ∞) u →
        avl p V r (fun x => a x * u x) ≤
          ENNReal.ofReal C * avl p V r u := by
  classical
  have hbounds : ∀ j : ℕ, ∃ A : ℝ, ∀ x ∈ closure V, ‖iteratedFDeriv ℝ j a x‖ ≤ A := by
    intro j
    exact hc.exists_bound_of_continuousOn
      (ha.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose A hA using hbounds
  let B := ∑ j ∈ Finset.range (r + 1), max 0 (A j)
  have hB : 0 ≤ B := Finset.sum_nonneg fun j hj => le_max_left _ _
  have hbound : ∀ j ≤ r, ∀ x ∈ V, ‖iteratedFDeriv ℝ j a x‖ ≤ B := by
    intro j hj x hx
    exact ((hA j x (subset_closure hx)).trans (le_max_right _ _)).trans
      (Finset.single_le_sum (fun i hi => le_max_left _ _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  refine ⟨jbh r B, sdJ r hB, ?_⟩
  intro p hp u hu
  exact sdK hV hp r ha hu hB hbound
theorem aenJ {V : Set E} (hV : IsOpen V)
    (hc : Qk (closure V))
    (A : E → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, Qj ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (r : ℕ) (k : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : E → ℝ},
      Qj ℝ (⊤ : ℕ∞) u → Qj ℝ (⊤ : ℕ∞) f →
      avl 2 V r
          (euN A (fun j => Iteration.aeK j u)
            (fun i j => Iteration.aeK i (Iteration.aeK j u))
            (Iteration.aeK k f) k) ≤
        ENNReal.ofReal C *
          (avl 2 V (r + 2) u + avl 2 V (r + 1) f) := by
  classical
  choose C hC aenK using fun i j =>
    nEE hV hc r (aF7 (hA i j) k)
  choose D hD k4E using fun i j =>
    nEE hV hc r
      (aF7 (aF7 (hA i j) k) i)
  let S : ℝ := ∑ i, ∑ j, (C i j + D i j)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i hi =>
    Finset.sum_nonneg fun j hj => add_nonneg (hC i j) (hD i j)
  refine ⟨1 + S, by positivity, ?_⟩
  intro u f hu hf
  let U := avl 2 V (r + 2) u
  let F := avl 2 V (r + 1) f
  let term : Fin d → Fin d → E → ℝ := fun i j x =>
    Iteration.aeK k (fun y => A y i j) x *
        Iteration.aeK i (Iteration.aeK j u) x +
      Iteration.aeK i (Iteration.aeK k (fun y => A y i j)) x *
        Iteration.aeK j u x
  have hterm (i j) : Qj ℝ (⊤ : ℕ∞) (term i j) :=
    ((aF7 (hA i j) k).mul (aF7 (aF7 hu j) i)).add
      ((aF7 (aF7 (hA i j) k) i).mul (aF7 hu j))
  have aenL (i j) : avl 2 V r (term i j) ≤
      ENNReal.ofReal (C i j + D i j) * U := by
    have fO := aenK i j (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (aF7 (aF7 hu j) i)
    have kJ := k4E i j (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (aF7 hu j)
    have hdu : avl 2 V r (Iteration.aeK j u) ≤ U :=
      (g3Y r j hu).trans
        (nEF (Nat.le_succ (r + 1)) u)
    have n06 : avl 2 V r
        (Iteration.aeK i (Iteration.aeK j u)) ≤ U :=
      (g3Y r i (aF7 hu j)).trans
        (g3Y (r + 1) j hu)
    calc
      avl 2 V r (term i j) ≤
          avl 2 V r (fun x => Iteration.aeK k (fun y => A y i j) x *
            Iteration.aeK i (Iteration.aeK j u) x) +
          avl 2 V r (fun x =>
            Iteration.aeK i (Iteration.aeK k (fun y => A y i j)) x *
              Iteration.aeK j u x) :=
        kCJ hV (by norm_num) r
          ((aF7 (hA i j) k).mul (aF7 (aF7 hu j) i))
          ((aF7 (aF7 (hA i j) k) i).mul (aF7 hu j))
      _ ≤ ENNReal.ofReal (C i j) * U + ENNReal.ofReal (D i j) * U := by
        gcongr
        · exact fO.trans (by gcongr)
        · exact kJ.trans (by gcongr)
      _ = ENNReal.ofReal (C i j + D i j) * U := by
        rw [ENNReal.ofReal_add (hC i j) (hD i j), add_mul]
  have hsum : avl 2 V r (fun x => ∑ i, ∑ j, term i j x) ≤
      ENNReal.ofReal S * U := by
    apply (nEG hV (by norm_num) r Finset.univ
      (fun i hi => ContDiff.sum (fun j hj => hterm i j))).trans
    change (∑ i, avl 2 V r (fun x => ∑ j, term i j x)) ≤
      ENNReal.ofReal (∑ i, ∑ j, (C i j + D i j)) * U
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun i hi => Finset.sum_nonneg fun j hj => add_nonneg (hC i j) (hD i j)),
      Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    apply (nEG hV (by norm_num) r Finset.univ
      (fun j hj => hterm i j)).trans
    rw [ENNReal.ofReal_sum_of_nonneg (fun j hj => add_nonneg (hC i j) (hD i j)),
      Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => aenL i j
  have aenM : Qj ℝ (⊤ : ℕ∞) (fun x => ∑ i, ∑ j, term i j x) :=
    ContDiff.sum (fun i hi => ContDiff.sum (fun j hj => hterm i j))
  have hsource := kCJ hV (by norm_num : (1 : ℝ≥0∞) ≤ 2) r
    (aF7 hf k)
    aenM
  change avl 2 V r (fun x => Iteration.aeK k f x +
    ∑ i, ∑ j, term i j x) ≤ _
  apply hsource.trans
  apply (add_le_add (g3Y r k hf) hsum).trans
  rw [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) hS, ENNReal.ofReal_one]
  calc
    F + ENNReal.ofReal S * U ≤ (1 + ENNReal.ofReal S) * F +
        (1 + ENNReal.ofReal S) * U := by
      apply add_le_add
      · calc
          F = 1 * F := (one_mul F).symm
          _ ≤ (1 + ENNReal.ofReal S) * F := by gcongr; exact le_self_add
      · gcongr; exact le_add_self
    _ = (1 + ENNReal.ofReal S) * (U + F) := by ring
end Poincare.Analysis.Elliptic.aXR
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
theorem elV (p : ℝ≥0∞) (V : Set E) (u : E → ℝ) :
    avl p V 0 u = eLpNorm u p (volume.restrict V) := by
  simp only [avl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (fun x => ‖iteratedFDeriv ℝ 0 u x‖) = (fun x => ‖u x‖) by
    funext x; rw [norm_iteratedFDeriv_zero]]
  exact eLpNorm_norm (f := u)
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal ContDiff
namespace Poincare.ODE.aOT
section aeFN
variable {F G : Type*} [Qi F] [Qo ℝ F]
  [Qi G] [Qo ℝ G] [CompleteSpace G]
noncomputable def el7
    (A : F → ℝ → (G →L[ℝ] G)) (b : F → ℝ → G) (x : F) (t : ℝ) :
    (G × ℝ) →L[ℝ] (G × ℝ) :=
  (((A x t).comp (ContinuousLinearMap.fst ℝ G ℝ)) +
    ((ContinuousLinearMap.snd ℝ G ℝ).smulRight (b x t))).prod 0
omit [Qi F] [Qo ℝ F] [CompleteSpace G] in
@[simp] lemma shW
    (A : F → ℝ → (G →L[ℝ] G)) (b : F → ℝ → G) (x : F) (t : ℝ) (gc : G × ℝ) :
    el7 A b x t gc = (A x t gc.1 + gc.2 • b x t, 0) := by
  simp [el7]
omit [Qo ℝ F] [CompleteSpace G] in
private lemma shX
    {A : F → ℝ → (G →L[ℝ] G)} {b : F → ℝ → G}
    {U : Set F} {a b' : ℝ}
    (arH : Qg (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (fBm : Qg (Function.uncurry b) (U ×ˢ Set.Ioo a b')) :
    Qg (Function.uncurry (el7 A b))
      (U ×ˢ Set.Ioo a b') := by
  have h_first : Qg
      (fun p : F × ℝ => (A p.1 p.2).comp (ContinuousLinearMap.fst ℝ G ℝ))
      (U ×ˢ Set.Ioo a b') := by
    exact arH.clm_comp (continuousOn_const)
  have nGT : Qg
      (fun p : F × ℝ =>
        (ContinuousLinearMap.snd ℝ G ℝ).smulRight (b p.1 p.2))
      (U ×ˢ Set.Ioo a b') := by
    have nGU :
        Qp (fun y : G => (ContinuousLinearMap.snd ℝ G ℝ).smulRight y) :=
      (ContinuousLinearMap.smulRightL ℝ (G × ℝ) G
        (ContinuousLinearMap.snd ℝ G ℝ)).continuous
    exact nGU.comp_continuousOn fBm
  have h_sum : Qg
      (fun p : F × ℝ =>
        ((A p.1 p.2).comp (ContinuousLinearMap.fst ℝ G ℝ)) +
          ((ContinuousLinearMap.snd ℝ G ℝ).smulRight (b p.1 p.2)))
      (U ×ˢ Set.Ioo a b') := h_first.add nGT
  have aeFO :
      Qp (fun q : ((G × ℝ) →L[ℝ] G) × ((G × ℝ) →L[ℝ] ℝ) =>
        q.1.prod q.2) :=
    (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := G × ℝ) (F := G) (G := ℝ)
      ℝ).continuous
  have h_pair : Qg
      (fun p : F × ℝ =>
        (((A p.1 p.2).comp (ContinuousLinearMap.fst ℝ G ℝ)) +
          ((ContinuousLinearMap.snd ℝ G ℝ).smulRight (b p.1 p.2)),
        (0 : (G × ℝ) →L[ℝ] ℝ)))
      (U ×ˢ Set.Ioo a b') := h_sum.prodMk continuousOn_const
  have hcomp : Qg
      ((fun q : ((G × ℝ) →L[ℝ] G) × ((G × ℝ) →L[ℝ] ℝ) => q.1.prod q.2) ∘
        (fun p : F × ℝ =>
          (((A p.1 p.2).comp (ContinuousLinearMap.fst ℝ G ℝ)) +
            ((ContinuousLinearMap.snd ℝ G ℝ).smulRight (b p.1 p.2)),
          (0 : (G × ℝ) →L[ℝ] ℝ))))
      (U ×ˢ Set.Ioo a b') :=
    aeFO.comp_continuousOn h_pair
  exact hcomp
noncomputable def el4
    (A : F → ℝ → (G →L[ℝ] G)) (b : F → ℝ → G)
    (a b' h₀ : ℝ) (Z₀ : F → G) : F → ℝ → G :=
  fun x t =>
    (ayJ (el7 A b) a b' h₀
      (fun y => (Z₀ y, (1 : ℝ))) x t).1
omit [Qi F] [Qo ℝ F] [CompleteSpace G] in
theorem aeAR
    (A : F → ℝ → (G →L[ℝ] G)) (b : F → ℝ → G)
    (a b' h₀ : ℝ) (Z₀ : F → G) (x : F) :
    el4 A b a b' h₀ Z₀ x h₀ = Z₀ x := by
  unfold el4
  rw [epp]
omit [Qo ℝ F] in
private theorem aeFP
    {A : F → ℝ → (G →L[ℝ] G)} {b : F → ℝ → G}
    {a b' h₀ : ℝ} {Z₀ : F → G}
    (aJq : h₀ ∈ Set.Ioo a b')
    {U : Set F}
    (arH : Qg (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (fBm : Qg (Function.uncurry b) (U ×ˢ Set.Ioo a b'))
    {x : F} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Set.Ioo a b') :
    (ayJ (el7 A b) a b' h₀
        (fun y => (Z₀ y, (1 : ℝ))) x t).2 = 1 := by
  set dwz : F → ℝ → (G × ℝ) →L[ℝ] (G × ℝ) := el7 A b with nHF
  set b8E : ℝ → G × ℝ := fun s =>
    ayJ dwz a b' h₀ (fun y => (Z₀ y, (1 : ℝ))) x s with aeFQ
  have nHG : Qg (Function.uncurry dwz) (U ×ˢ Set.Ioo a b') :=
    shX arH fBm
  have nHH : ∀ s ∈ Set.Ioo a b',
      Qn b8E (dwz x s (b8E s)) s :=
    fun s hs => eK0 aJq nHG hx hs
  have aeFR : b8E h₀ = (Z₀ x, (1 : ℝ)) := epp _ _ _ _ _ _
  set w : ℝ → ℝ := fun s => (b8E s).2 with afJZ
  have nHI : w h₀ = 1 := by
    change (b8E h₀).2 = 1
    rw [aeFR]
  have shY : ∀ s ∈ Set.Ioo a b', Qn w 0 s := by
    intro s hs
    have hd : Qn b8E (dwz x s (b8E s)) s := nHH s hs
    have aeFS : (dwz x s (b8E s)).2 = 0 := by
      simp [nHF, shW]
    have aeFT : HasFDerivAt (Prod.snd : G × ℝ → ℝ)
        (ContinuousLinearMap.snd ℝ G ℝ) (b8E s) := hasFDerivAt_snd
    have h_comp := aeFT.comp_hasDerivAt s hd
    have aeFU : (Prod.snd : G × ℝ → ℝ) ∘ b8E = w := rfl
    rw [aeFU] at h_comp
    have aeFV :
        (ContinuousLinearMap.snd ℝ G ℝ) (dwz x s (b8E s)) = (dwz x s (b8E s)).2 := rfl
    rw [aeFV, aeFS] at h_comp
    exact h_comp
  have h_diff : DifferentiableOn ℝ w (Set.Ioo a b') := by
    intro s hs
    exact ((shY s hs).differentiableAt).differentiableWithinAt
  have aeFW : Set.EqOn (deriv w) 0 (Set.Ioo a b') := by
    intro s hs
    have hd : Qn w 0 s := shY s hs
    simp [hd.deriv]
  have h_open : IsOpen (Set.Ioo a b' : Set ℝ) := isOpen_Ioo
  have aeFX : IsPreconnected (Set.Ioo a b' : Set ℝ) := isPreconnected_Ioo
  have h_const := h_open.is_const_of_deriv_eq_zero aeFX h_diff aeFW ht aJq
  change w t = 1
  rw [h_const, nHI]
omit [Qo ℝ F] in
theorem aeAT
    {A : F → ℝ → (G →L[ℝ] G)} {b : F → ℝ → G}
    {a b' h₀ : ℝ} {Z₀ : F → G}
    (aJq : h₀ ∈ Set.Ioo a b')
    {U : Set F}
    (arH : Qg (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (fBm : Qg (Function.uncurry b) (U ×ˢ Set.Ioo a b'))
    {x : F} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Set.Ioo a b') :
    Qn (el4 A b a b' h₀ Z₀ x ·)
      (A x t (el4 A b a b' h₀ Z₀ x t) + b x t) t := by
  set dwz : F → ℝ → (G × ℝ) →L[ℝ] (G × ℝ) := el7 A b with nHF
  set b8E : ℝ → G × ℝ := fun s =>
    ayJ dwz a b' h₀ (fun y => (Z₀ y, (1 : ℝ))) x s with aeFQ
  have nHG : Qg (Function.uncurry dwz) (U ×ˢ Set.Ioo a b') :=
    shX arH fBm
  have nHH : Qn b8E (dwz x t (b8E t)) t :=
    eK0 aJq nHG hx ht
  have aeFY : (b8E t).2 = 1 :=
    aeFP
      aJq arH fBm hx ht
  have aeFZ : (dwz x t (b8E t)).1 = A x t (b8E t).1 + (b8E t).2 • b x t := by
    simp [nHF, shW]
  have aeF0 : HasFDerivAt (Prod.fst : G × ℝ → G)
      (ContinuousLinearMap.fst ℝ G ℝ) (b8E t) := hasFDerivAt_fst
  have h_comp := aeF0.comp_hasDerivAt t nHH
  have g1Y : (Prod.fst : G × ℝ → G) ∘ b8E =
      (el4 A b a b' h₀ Z₀ x ·) := by
    funext s
    rfl
  rw [g1Y] at h_comp
  have aeF1 :
      (ContinuousLinearMap.fst ℝ G ℝ) (dwz x t (b8E t)) = (dwz x t (b8E t)).1 := rfl
  rw [aeF1, aeFZ, aeFY, one_smul] at h_comp
  have aeF2 : (b8E t).1 = el4 A b a b' h₀ Z₀ x t := rfl
  rw [aeF2] at h_comp
  exact h_comp
end aeFN
end Poincare.ODE.aOT
end
end
section
set_option autoImplicit true
open Set
open scoped ContDiff RealInnerProductSpace BigOperators
namespace Poincare.acI.Interior
theorem n7s
    (n : ℕ) (hn : 1 ≤ n) (lam Λ H : ℝ)
    (aq3 : 0 < lam) (cY2 : lam ≤ Λ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : Qa ℝ (Fin n) →
          Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)),
        Jb ℝ ∞ a (Metric.ball 0 2) →
        (∀ x ∈ Metric.ball 0 2, ∀ v w,
          inner ℝ (a x v) w = inner ℝ v (a x w)) →
        (∀ x ∈ Metric.ball 0 2, ∀ v,
          lam * ‖v‖ ^ 2 ≤ inner ℝ v (a x v) ∧
          inner ℝ v (a x v) ≤ Λ * ‖v‖ ^ 2) →
        (∀ x ∈ Metric.ball 0 2, ∀ y ∈ Metric.ball 0 2,
          ‖a x - a y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ)) →
        ∀ (B : ℝ), 0 ≤ B →
        ∀ (f : Qa ℝ (Fin n) × ℝ → ℝ),
          Jb ℝ ∞ f (Metric.ball 0 2 ×ˢ Ioo 0 2) →
          (∀ x ∈ Metric.ball 0 2, ∀ t ∈ Ioc (0 : ℝ) 1,
            Qn (fun s => f (x, s))
              (∑ i : Fin n, ∑ j : Fin n,
                inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
                  (a x (EuclideanSpace.basisFun (Fin n) ℝ j)) *
                fderiv ℝ (fun y => fderiv ℝ (fun z => f (z, t)) y) x
                  (EuclideanSpace.basisFun (Fin n) ℝ i)
                  (EuclideanSpace.basisFun (Fin n) ℝ j)) t) →
          (∀ x ∈ Metric.ball 0 2, ∀ t ∈ Ioc (0 : ℝ) 1, |f (x, t)| ≤ B) →
          ∀ v w : Qa ℝ (Fin n),
            |fderiv ℝ (fun y => fderiv ℝ (fun z => f (z, 1)) y) 0 v w| ≤
              C * B * ‖v‖ * ‖w‖ := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨C, hC, hest⟩ := adT6
    (ι := Fin n) (F := ℝ) lam Λ H aq3 cY2 hH
  refine ⟨C, hC, ?_⟩
  intro a _ha hsym hell aru B hB f hf aXY hb v w
  obtain ⟨g, hg, _hgc, _heq, hlocal, nQ⟩ :=
    adUu a B f hf aXY hb
  have hball {x : Qa ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 1) :
      x ∈ Metric.ball 0 2 := lt_of_le_of_lt hx (by norm_num : (1 : ℝ) < 2)
  have bbJ (p : Qa ℝ (Fin n) × ℝ)
      (hp : p ∈ dLd) :
      |g p| ≤ B ∧ azY g p = Kernel.a0t (a8R (a p.1))
        (ajI (ajI g) p) := by
    apply hlocal p.1 (hp.1.trans (by norm_num : (1 : ℝ) ≤ 3 / 2)) p.2
    exact ⟨(by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans hp.2.1, hp.2.2⟩
  have he := hest a (fun x hx => hsym x (hball hx))
    (fun x hx => hell x (hball hx))
    (fun x hx y hy => aru x (hball hx) y (hball hy)) B hB g hg
    (fun p hp => (bbJ p hp).2) (fun p hp => (bbJ p hp).1) v w
  rw [nQ] at he
  exact he
end Poincare.acI.Interior
end
section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace PoincareMT.bOV
open amv (aeL)
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
abbrev ahl (n : ℕ) := Lp ℝ 2 (volume : Measure (Qa ℝ (Fin n)))
def bTu (h : E) (F : ahl n) : ahl n :=
  Lp.compMeasurePreserving (fun x => x + h) (measurePreserving_add_right volume h) F
theorem fRz (h : E) (F : ahl n) :
    bTu h F =ᵐ[volume] (fun x => F (x + h)) :=
  Lp.coeFn_compMeasurePreserving F (measurePreserving_add_right volume h)
theorem fJE (F : ahl n) : ‖F‖ ^ 2 = ∫ x, (F x) ^ 2 := by
  calc
    ‖F‖ ^ 2 = inner ℝ F F := (real_inner_self_eq_norm_sq F).symm
    _ = ∫ x, inner ℝ (F x) (F x) := L2.inner_def F F
    _ = _ := by simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
theorem eqI {f : E → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 := by
  rw [fJE]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
theorem o6w (x h : E) (s : ℝ) :
    Qn (fun t : ℝ => x + t • h) h s := by
  convert! (hasDerivAt_const s x).add ((hasDerivAt_id s).smul_const h) using 1 <;>
    first | rfl | simp only [one_smul, zero_add, Pi.add_apply, id_eq]
theorem r7s {f : E → ℝ} (hf : Qj ℝ 1 f)
    (x h : E) : Qp (fun s : ℝ => fderiv ℝ f (x + s • h) h) :=
  ((hf.continuous_fderiv one_ne_zero).comp
    (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
theorem adXi {f : E → ℝ} (hf : Qj ℝ 1 f)
    (x h : E) :
    f (x + h) - f x = ∫ s in (0 : ℝ)..1, fderiv ℝ f (x + s • h) h := by
  have hd (s : ℝ) : Qn (fun t : ℝ => f (x + t • h))
      (fderiv ℝ f (x + s • h) h) s :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (o6w x h s)
  have hi : Qz (fun s : ℝ => fderiv ℝ f (x + s • h) h) volume 0 1 :=
    (r7s hf x h).intervalIntegrable 0 1
  simpa only [zero_smul, add_zero, one_smul] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi).symm
theorem adXj {f : E → ℝ}
    (hf : Qj ℝ 1 f) (x h : E) :
    (f (x + h) - f x) ^ 2 ≤
      ∫ s in (0 : ℝ)..1, (fderiv ℝ f (x + s • h) h) ^ 2 := by
  rw [adXi hf x h]
  have hc := r7s hf x h
  simpa only [one_mul] using
    amv.fJ8
      (by norm_num : (0 : ℝ) ≤ 1) (hc.intervalIntegrable 0 1)
      ((hc.pow 2).intervalIntegrable 0 1)
theorem adXk {f : E → ℝ} (hf : Qj ℝ 1 f)
    (h : E) (hD : MemLp (fun x => fderiv ℝ f x h) 2 volume) :
    Integrable (fun p : ℝ × E => (fderiv ℝ f (p.2 + p.1 • h) h) ^ 2)
      ((aeL 1).prod volume) := by
  have hc : Qp (fun p : ℝ × E => (fderiv ℝ f (p.2 + p.1 • h) h) ^ 2) :=
    (((hf.continuous_fderiv one_ne_zero).comp
      (continuous_snd.add (continuous_fst.smul continuous_const))).clm_apply
        continuous_const).pow 2
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  constructor
  · exact Eventually.of_forall (fun s => hD.integrable_sq.comp_add_right (s • h))
  · have heq : (fun s : ℝ => ∫ x, ‖(fderiv ℝ f (x + s • h) h) ^ 2‖) =
        (fun _ : ℝ => ∫ x, (fderiv ℝ f x h) ^ 2) := by
      funext s
      simp only [Real.norm_eq_abs, abs_pow, sq_abs]
      exact integral_add_right_eq_self (fun x => (fderiv ℝ f x h) ^ 2) (s • h)
    rw [heq]
    exact integrable_const _
theorem r7i {f : E → ℝ}
    (hf : Qj ℝ 1 f) (aCX : MemLp f 2 volume)
    (h : E) (hD : MemLp (fun x => fderiv ℝ f x h) 2 volume) :
    (∫ x, (f (x + h) - f x) ^ 2) ≤ ∫ x, (fderiv ℝ f x h) ^ 2 := by
  have hi := adXk hf h hD
  have adx := aCX.comp_measurePreserving (measurePreserving_add_right volume h)
  calc
    _ ≤ ∫ x, ∫ s, (fderiv ℝ f (x + s • h) h) ^ 2 ∂aeL 1 := by
      apply integral_mono (adx.sub aCX).integrable_sq hi.integral_prod_right
      intro x
      simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        aeL, Pi.sub_apply, Function.comp_apply] using
        adXj hf x h
    _ = ∫ s, ∫ x, (fderiv ℝ f (x + s • h) h) ^ 2 ∂volume ∂aeL 1 :=
      (integral_integral_swap hi).symm
    _ = ∫ s, (∫ x, (fderiv ℝ f x h) ^ 2) ∂aeL 1 := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun s =>
        integral_add_right_eq_self (fun x => (fderiv ℝ f x h) ^ 2) (s • h))
    _ = _ := by
      simp [aeL, integral_const, Measure.real, Real.volume_Ioc]
theorem vWw {f : E → ℝ}
    (hf : Qj ℝ 1 f) (aCX : MemLp f 2 volume)
    (h : E) (hD : MemLp (fun x => fderiv ℝ f x h) 2 volume) :
    ‖bTu h (aCX.toLp f) - aCX.toLp f‖ ^ 2 ≤
      ∫ x, (fderiv ℝ f x h) ^ 2 := by
  unfold bTu
  rw [Lp.toLp_compMeasurePreserving, ← MemLp.toLp_sub, eqI]
  exact r7i hf aCX h hD
theorem r7t (L : E →L[ℝ] ℝ) (h : E) :
    L h = ∑ i, h i * L (EuclideanSpace.single i 1) := by
  have hb := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr h
  have heq := congrArg L hb
  simpa only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply] using heq.symm
theorem adXl (L : E →L[ℝ] ℝ) (h : E) :
    (L h) ^ 2 ≤ ‖h‖ ^ 2 * ∑ i, (L (EuclideanSpace.single i 1)) ^ 2 := by
  rw [r7t L h]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => h i) (fun i => L (EuclideanSpace.single i 1))
  have hn : ∑ i, (h i) ^ 2 = ‖h‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) h).symm
  simpa only [hn] using hs
theorem r7j {f : E → ℝ}
    (jU : ∀ i : Fin n,
      MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2 volume) (h : E) :
    MemLp (fun x => fderiv ℝ f x h) 2 volume := by
  have hs : MemLp
      (fun x => ∑ i, h i * fderiv ℝ f x (EuclideanSpace.single i 1)) 2 volume :=
    memLp_finsetSum Finset.univ (fun i _ => (jU i).const_mul (h i))
  have heq : (fun x => fderiv ℝ f x h) =
      (fun x => ∑ i, h i * fderiv ℝ f x (EuclideanSpace.single i 1)) :=
    funext (fun x => r7t (fderiv ℝ f x) h)
  rw [heq]
  exact hs
theorem adWP {f : E → ℝ}
    (jU : ∀ i : Fin n,
      MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2 volume) (h : E) :
    (∫ x, (fderiv ℝ f x h) ^ 2) ≤
      ‖h‖ ^ 2 * ∑ i, ∫ x, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2 := by
  have hsum : Integrable
      (fun x => ∑ i, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2) volume :=
    integrable_finsetSum Finset.univ (fun i _ => (jU i).integrable_sq)
  calc
    _ ≤ ∫ x, ‖h‖ ^ 2 * ∑ i, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2 :=
      integral_mono (r7j jU h).integrable_sq
        (hsum.const_mul _) (fun x => adXl (fderiv ℝ f x) h)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum Finset.univ
        (fun i _ => (jU i).integrable_sq)]
end PoincareMT.bOV
end
end
section
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace PoincareMT.amv
variable {iota : Type*}
abbrev aiB (iota : Type*) (T : ℝ) := Lp (State iota) 2 (aeL T)
theorem fc1 {μ : Measure ℝ} (F : Lp (State iota) 2 μ) :
    ‖F‖ ^ 2 = ∫ t, ‖F t‖ ^ 2 ∂μ := by
  calc
    ‖F‖ ^ 2 = inner ℝ F F := (real_inner_self_eq_norm_sq F).symm
    _ = ∫ t, inner ℝ (F t) (F t) ∂μ := L2.inner_def F F
    _ = _ := by simp only [real_inner_self_eq_norm_sq]
theorem eLu {μ : Measure ℝ} {f : ℝ → State iota} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  rw [fc1]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht]
variable [Countable iota] {T : ℝ}
def dwg (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : aiB iota T :=
  (jqh hT (Lp.memLp F) lambda).toLp (a2M lambda F)
def ck5 (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : aiB iota T :=
  (jpo hT (Lp.memLp F) lambda).toLp (bsP lambda F)
theorem adZD (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F G : aiB iota T) :
    dwg hT lambda (F + G) = dwg hT lambda F + dwg hT lambda G := by
  unfold dwg
  rw [← MemLp.toLp_add]
  apply MemLp.toLp_congr
  exact (r8a hT (Lp.memLp (F + G))
    ((Lp.memLp F).add (Lp.memLp G)) lambda (Lp.coeFn_add F G)).trans
      (adZE hT (Lp.memLp F) (Lp.memLp G) lambda)
theorem adZF (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F G : aiB iota T) :
    ck5 hT lambda (F + G) = ck5 hT lambda F + ck5 hT lambda G := by
  unfold ck5
  rw [← MemLp.toLp_add]
  apply MemLp.toLp_congr
  exact (nzy hT (Lp.memLp (F + G))
    ((Lp.memLp F).add (Lp.memLp G)) lambda (Lp.coeFn_add F G)).trans
      (r8b hT (Lp.memLp F) (Lp.memLp G) lambda)
theorem adZG (hT : 0 ≤ T) (lambda : iota → NNReal)
    (a : ℝ) (F : aiB iota T) :
    dwg hT lambda (a • F) = a • dwg hT lambda F := by
  unfold dwg
  rw [← MemLp.toLp_const_smul]
  apply MemLp.toLp_congr
  exact (r8a hT (Lp.memLp (a • F))
    ((Lp.memLp F).const_smul a) lambda (Lp.coeFn_smul a F)).trans
      (adZH hT (Lp.memLp F) lambda a)
theorem adZI (hT : 0 ≤ T) (lambda : iota → NNReal)
    (a : ℝ) (F : aiB iota T) :
    ck5 hT lambda (a • F) = a • ck5 hT lambda F := by
  unfold ck5
  rw [← MemLp.toLp_const_smul]
  apply MemLp.toLp_congr
  exact (nzy hT (Lp.memLp (a • F))
    ((Lp.memLp F).const_smul a) lambda (Lp.coeFn_smul a F)).trans
      (r8c hT (Lp.memLp F) lambda a)
theorem r8d (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) :
    ‖dwg hT lambda F‖ ^ 2 + ‖ck5 hT lambda F‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  unfold dwg ck5
  rw [eLu, eLu, fc1]
  exact kZC hT (Lp.memLp F) lambda
theorem adZJ (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : ‖dwg hT lambda F‖ ≤ ‖F‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he := r8d hT lambda F
  have hG := sq_nonneg ‖ck5 hT lambda F‖
  linarith
theorem adZK (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : ‖ck5 hT lambda F‖ ≤ ‖F‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he := r8d hT lambda F
  have hD := sq_nonneg ‖dwg hT lambda F‖
  linarith
def adZL (hT : 0 ≤ T) (lambda : iota → NNReal) :
    aiB iota T →ₗ[ℝ] aiB iota T where
  toFun := dwg hT lambda
  map_add' := adZD hT lambda
  map_smul' := adZG hT lambda
def r8e (hT : 0 ≤ T) (lambda : iota → NNReal) :
    aiB iota T →ₗ[ℝ] aiB iota T where
  toFun := ck5 hT lambda
  map_add' := adZF hT lambda
  map_smul' := adZI hT lambda
def adZM (hT : 0 ≤ T) (lambda : iota → NNReal) :
    aiB iota T →L[ℝ] aiB iota T :=
  (adZL hT lambda).mkContinuous 1
    (fun F => by
      change ‖dwg hT lambda F‖ ≤ 1 * ‖F‖
      simpa only [one_mul] using adZJ hT lambda F)
def nzz (hT : 0 ≤ T) (lambda : iota → NNReal) :
    aiB iota T →L[ℝ] aiB iota T :=
  (r8e hT lambda).mkContinuous 1
    (fun F => by
      change ‖ck5 hT lambda F‖ ≤ 1 * ‖F‖
      simpa only [one_mul] using adZK hT lambda F)
@[simp] theorem afFH (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : adZM hT lambda F = dwg hT lambda F := rfl
@[simp] theorem afFI (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : nzz hT lambda F = ck5 hT lambda F := rfl
theorem adZN (hT : 0 ≤ T) (lambda : iota → NNReal) :
    ‖nzz hT lambda‖ ≤ 1 := by
  exact (r8e hT lambda).mkContinuous_norm_le (by norm_num) _
end PoincareMT.amv
end
end
section
set_option autoImplicit true
open Set Filter MeasureTheory Metric
open Poincare.Analysis.Convolution
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Canonical
theorem ad31
    {n : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {C : Coefficients n} (hC : C.bv3 Set.univ)
    (cFD : ∀ i j, Qh (C.principal i j))
    (c6z : ∀ i, Qh (C.drift i))
    (c6A : Qh C.zeroth)
    {u f : l9 n → ℝ} (hu : MemLp u 2 volume) (hf : MemLp f 2 volume)
    {g : Fin n → l9 n → ℝ} (hg : ∀ i, MemLp (g i) 2 volume)
    (ayH : ∀ phi : l9 n → ℝ, Qj ℝ ∞ phi → Qh phi →
      tsupport phi ⊆ U → (∫ y, u y * C.adjoint phi y) = ∫ y, phi y * f y)
    (aaj : ∀ i (phi : l9 n → ℝ), Qj ℝ ∞ phi →
      Qh phi → tsupport phi ⊆ U →
      (∫ y in U, phi y * g i y) = -(∫ y in U, wW i phi y * u y))
    {z : l9 n} (hz : z ∈ U) {κ : ℝ} (hκ : 0 < κ)
    (aZT : ∀ ξ : Euclid n, κ * ‖ξ‖ ^ 2 ≤
      ∑ i, ∑ j, C.principal i j z * ξ i * ξ j)
    {ρ : l9 n → ℝ} (hρ : Qj ℝ ∞ ρ) (hρc : Qh ρ) :
    ∃ s : ℝ, 0 < s ∧ closedBall z s ⊆ U ∧
      ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
        (∫ y in ball z s, (ait (aBP u ρ r) y) ^ 2) +
          (∫ y in ball z s, ∑ i, ∑ j,
            (akD i j (aBP u ρ r) y) ^ 2) ≤ B := by
  have aCM (i j : Fin n) : Qj ℝ ∞ (C.principal i j) :=
    contDiffOn_univ.mp (hC.1 i j)
  have bFa (i : Fin n) : Qj ℝ ∞ (C.drift i) :=
    contDiffOn_univ.mp (hC.2.1 i)
  have d1H : Qj ℝ ∞ C.zeroth := contDiffOn_univ.mp hC.2.2
  have hCU : C.bv3 U :=
    ⟨fun i j => (aCM i j).contDiffOn, fun i => (bFa i).contDiffOn,
      d1H.contDiffOn⟩
  have hul := (hu.locallyIntegrable (by norm_num)).locallyIntegrableOn U
  have hfl := (hf.locallyIntegrable (by norm_num)).locallyIntegrableOn U
  have hgl (i : Fin n) := ((hg i).locallyIntegrable (by norm_num)).locallyIntegrableOn U
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  let V := ball z (δ / 2)
  let K₀ := closedBall z (δ / 2)
  have eAc : K₀ ⊆ U := by
    intro y hy
    exact hδU ((mem_closedBall.mp hy).trans_lt (by linarith))
  have hzV : z ∈ V := mem_ball_self (by positivity)
  obtain ⟨s, hs, hKV, B₀, hB₀, kJ⟩ :=
    ad3Y (show IsOpen V from isOpen_ball)
      (fun i j => (aCM i j).contDiffOn) hzV hκ aZT
  let K := closedBall z (2 * s)
  have hK : Qk K := isCompact_closedBall _ _
  have hKU : K ⊆ U := hKV.trans (ball_subset_closedBall.trans eAc)
  obtain ⟨ε₀, hε₀, hsupport⟩ := i9R
    (show IsCompact K₀ from isCompact_closedBall _ _) hU eAc hρc
  obtain ⟨ε₁, G, hε₁, hG, awQ⟩ :=
    ad32 hU hK hKU hul hg aaj hρ hρc
  let Q (r : ℝ) (i j : Fin n) (y : l9 n) :=
    C.principal i j y * asz (wW i (aqB ρ r)) (g j) y -
      asz (wW i (aqB ρ r))
        (fun x => C.principal i j x * g j x) y +
      asz (aqB ρ r)
        (fun x => wW i (C.principal i j) x * g j x) y
  have hcomm (i j : Fin n) : ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 0 < r →
      MemLp (Q r i j) 2 volume ∧ (∫ y, Q r i j y ^ 2) ≤ M := by
    exact ad33 (aCM i j) (cFD i j)
      (hg j) hρ hρc (ajA i)
  choose M hM hcomm using hcomm
  let d (i : Fin n) (y : l9 n) := C.drift i y * g i y
  let c (y : l9 n) := C.zeroth y * u y
  have hd (i : Fin n) : MemLp (d i) 2 volume :=
    (hg i).mul' ((bFa i).continuous.memLp_top_of_hasCompactSupport (c6z i) volume)
  have hc : MemLp c 2 volume :=
    hu.mul' (d1H.continuous.memLp_top_of_hasCompactSupport c6A volume)
  let E (v : l9 n → ℝ) : ℝ := (∫ y, ‖ρ y‖) ^ 2 * ∫ y, v y ^ 2
  have hE (v : l9 n → ℝ) : 0 ≤ E v :=
    mul_nonneg (sq_nonneg _) (integral_nonneg (fun y => sq_nonneg _))
  let R : ℝ := 4 * ((n : ℝ) ^ 2 * (∑ i, ∑ j, M i j) +
    (n : ℝ) * (∑ i, E (d i)) + E c + E f)
  have hR : 0 ≤ R := by
    have afGf : 0 ≤ ∑ i, ∑ j, M i j :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => (hM i j).le))
    have afGg : 0 ≤ ∑ i, E (d i) := Finset.sum_nonneg (fun i _ => hE (d i))
    have hec := hE c
    have hef := hE f
    dsimp only [R]
    positivity
  let A : ℝ := B₀ * (R + E u + G)
  have hA : 0 < A := mul_pos hB₀ (by have := hE u; linarith)
  have hκ₂ : 0 < κ ^ 2 / 2 := by positivity
  refine ⟨s, hs, (closedBall_subset_closedBall (by linarith : s ≤ 2*s)).trans hKU,
    min ε₀ ε₁, A + A / (κ ^ 2 / 2), lt_min hε₀ hε₁, by positivity, ?_⟩
  intro r hr hrε
  have hr₀ := hrε.trans (min_le_left _ _)
  have hr₁ := hrε.trans (min_le_right _ _)
  have hη : Qj ℝ ∞ (aqB ρ r) :=
    contDiff_const.mul (hρ.comp (contDiff_id.const_smul r⁻¹))
  have hηc : Qh (aqB ρ r) :=
    (hρc.comp_homeomorph
      (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))).mul_left
  let w := aBP u ρ r
  have hw : Qj ℝ ∞ w :=
    g3t (hu.locallyIntegrable (by norm_num)) hη hηc
  have i9S {v : l9 n → ℝ} (hv : MemLp v 2 volume) :
      MemLp (aBP v ρ r) 2 volume :=
    d1J hv hη.continuous hηc
  let P (y : l9 n) := ait w y -
    ∑ i, ∑ j, C.principal i j y * akD i j w y
  have hP (y : l9 n) (hy : y ∈ K) :
      P y = -(∑ i, ∑ j, Q r i j y) - (∑ i, aBP (d i) ρ r y) -
        aBP c ρ r y + aBP f ρ r y := by
    exact ad34 hU (show IsOpen V from isOpen_ball)
      hCU hul hfl ayH hgl aaj hη hηc
      (fun y hy => hsupport r hr hr₀ y (ball_subset_closedBall hy)) (hKV hy)
  have cpM (i j : Fin n) : Integrable (fun y => Q r i j y ^ 2) volume :=
    (hcomm i j r hr).1.integrable_sq
  have c7G (i : Fin n) : Integrable (fun y => aBP (d i) ρ r y ^ 2) volume :=
    (i9S (hd i)).integrable_sq
  have e5m := (i9S hc).integrable_sq
  have eqb := (i9S hf).integrable_sq
  let J (y : l9 n) := (n : ℝ) ^ 2 * (∑ i, ∑ j, Q r i j y ^ 2) +
    (n : ℝ) * (∑ i, aBP (d i) ρ r y ^ 2) +
    aBP c ρ r y ^ 2 + aBP f ρ r y ^ 2
  have hQi := integrable_finsetSum Finset.univ
    (fun i _ => integrable_finsetSum Finset.univ (fun j _ => cpM i j))
  have hdi := integrable_finsetSum Finset.univ (fun i _ => c7G i)
  have hAB : Integrable (fun y => (n : ℝ) ^ 2 * (∑ i, ∑ j, Q r i j y ^ 2) +
      (n : ℝ) * (∑ i, aBP (d i) ρ r y ^ 2)) volume :=
    (hQi.const_mul ((n : ℝ) ^ 2)).add (hdi.const_mul (n : ℝ))
  have hABC : Integrable (fun y => (n : ℝ) ^ 2 * (∑ i, ∑ j, Q r i j y ^ 2) +
      (n : ℝ) * (∑ i, aBP (d i) ρ r y ^ 2) + aBP c ρ r y ^ 2) volume :=
    hAB.add e5m
  have hJi : Integrable J volume := hABC.add eqb
  have hJ0 (y : l9 n) : 0 ≤ J y := by dsimp only [J]; positivity
  have hsum (v : Fin n → ℝ) : (∑ i, v i) ^ 2 ≤ (n : ℝ) * ∑ i, v i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) v
  have hpoint (y : l9 n) (hy : y ∈ K) : P y ^ 2 ≤ 4 * J y := by
    have aEM : (∑ i, ∑ j, Q r i j y) ^ 2 ≤
        (n : ℝ) ^ 2 * (∑ i, ∑ j, Q r i j y ^ 2) := by
      calc
        _ ≤ (n : ℝ) * ∑ i, (∑ j, Q r i j y) ^ 2 := hsum _
        _ ≤ (n : ℝ) * ∑ i, (n : ℝ) * ∑ j, Q r i j y ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hsum _)) (Nat.cast_nonneg _)
        _ = _ := by simp only [← Finset.mul_sum, pow_two, mul_assoc]
    have af9 := hsum (fun i => aBP (d i) ρ r y)
    rw [hP y hy]
    dsimp only [J]
    nlinarith [sq_nonneg ((∑ i, ∑ j, Q r i j y) - ∑ i, aBP (d i) ρ r y),
      sq_nonneg ((∑ i, ∑ j, Q r i j y) - aBP c ρ r y),
      sq_nonneg ((∑ i, ∑ j, Q r i j y) + aBP f ρ r y),
      sq_nonneg ((∑ i, aBP (d i) ρ r y) - aBP c ρ r y),
      sq_nonneg ((∑ i, aBP (d i) ρ r y) + aBP f ρ r y),
      sq_nonneg (aBP c ρ r y + aBP f ρ r y)]
  have hPi : IntegrableOn (fun y => P y ^ 2) K := by
    apply ContinuousOn.integrableOn_compact hK
    apply Continuous.continuousOn
    exact (((dwj hw).continuous).sub
      (continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
        (aCM i j).continuous.mul (dwh hw i j).continuous)))).pow 2
  have hJE : (∫ y, J y) ≤ R / 4 := by
    dsimp only [J]
    rw [integral_add hABC eqb, integral_add hAB e5m]
    rw [integral_add (hQi.const_mul _) (hdi.const_mul _), integral_const_mul, integral_const_mul]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => cpM i j)),
      integral_finsetSum _ (fun i _ => c7G i)]
    simp_rw [integral_finsetSum _ (fun j _ => cpM _ j)]
    have hQb := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (hcomm i j r hr).2))
    have hdb := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      g3v (hd i) hρ.continuous hρc hr)
    have hcb := g3v hc hρ.continuous hρc hr
    have hfb := g3v hf hρ.continuous hρc hr
    have qfc := mul_le_mul_of_nonneg_left hQb (sq_nonneg (n : ℝ))
    have d8S := mul_le_mul_of_nonneg_left hdb (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    dsimp only [R, E]
    linarith
  have ad35 : (∫ y in K, P y ^ 2) ≤ R := by
    have hi := integral_mono_ae hPi (hJi.const_mul 4).integrableOn
      (by filter_upwards [ae_restrict_mem hK.measurableSet] with y hy; exact hpoint y hy)
    rw [integral_const_mul] at hi
    have hk := setIntegral_le_integral hJi (Eventually.of_forall hJ0) (s := K)
    linarith
  have huK : (∫ y in K, w y ^ 2) ≤ E u :=
    (setIntegral_le_integral (i9S hu).integrable_sq
      (Eventually.of_forall (fun y => sq_nonneg _))).trans
        (g3v hu hρ.continuous hρc hr)
  have hgK : (∫ y in K, ∑ i, wW i w y ^ 2) ≤ G := awQ r hr hr₁
  have hwi : IntegrableOn (fun y => w y ^ 2) K := (i9S hu).integrable_sq.integrableOn
  have hgi : IntegrableOn (fun y => ∑ i, wW i w y ^ 2) K :=
    (continuous_finsetSum _ (fun i _ => (aVa hw i).continuous.pow 2)).continuousOn
      |>.integrableOn_compact hK
  have aqO := kJ w hw
  change _ ≤ B₀ * (∫ y in K, P y ^ 2 + w y ^ 2 + ∑ i, wW i w y ^ 2) at aqO
  have hPwi : IntegrableOn (fun y => P y ^ 2 + w y ^ 2) K := hPi.add hwi
  rw [integral_add hPwi hgi, integral_add hPi hwi] at aqO
  have hright := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ad35 huK) hgK) hB₀.le
  have ajC : (∫ y in ball z s, ait w y ^ 2) + (κ ^ 2 / 2) *
      (∫ y in ball z s, ∑ i, ∑ j, akD i j w y ^ 2) ≤ A := aqO.trans hright
  have ht0 : 0 ≤ ∫ y in ball z s, ait w y ^ 2 := integral_nonneg (fun y => sq_nonneg _)
  have hh0 : 0 ≤ ∫ y in ball z s, ∑ i, ∑ j, akD i j w y ^ 2 :=
    integral_nonneg (fun y => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)))
  have ht : (∫ y in ball z s, ait w y ^ 2) ≤ A := by nlinarith
  have hh : (∫ y in ball z s, ∑ i, ∑ j, akD i j w y ^ 2) ≤ A / (κ ^ 2 / 2) := by
    apply (le_div_iff₀ hκ₂).mpr
    nlinarith
  exact add_le_add ht hh
end Poincare.Analysis.acI.aq7.Interior
end
end
section
set_option autoImplicit true
open Set Filter MeasureTheory Metric
open Poincare.Analysis.Convolution
open scoped ContDiff Topology ENNReal
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ}
local instance : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
theorem ad4V
    {n : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {C : Coefficients n} (hC : C.bv3 U)
    (aZT : C.elq U)
    {u : l9 n → ℝ} (hu : Qg u U)
    (hw : cg6 C u U) {z : l9 n} (hz : z ∈ U) :
    ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ U ∧
      MemLp u 2 (volume.restrict (ball z r)) ∧
      ∃ V : Fin n → Lp ℝ 2 (volume.restrict (ball z r)),
        ∀ i (φ : l9 n → ℝ), Qj ℝ ∞ φ → Qh φ →
          tsupport φ ⊆ ball z r →
          (∫ y in ball z r, φ y * V i y) =
            -(∫ y in ball z r, wW i φ y * u y) := by
  obtain ⟨W, C', u', hW, hzW, hWU, hC', hpc, hbc, hcc, hu', huc,
    bHP, gLH, cZv, cyu, hw'⟩ := kBt hU hC hu hw hz
  have lIV : C'.bv3 W :=
    ⟨fun i j => (hC'.1 i j).mono (subset_univ W),
      fun i => (hC'.2.1 i).mono (subset_univ W), hC'.2.2.mono (subset_univ W)⟩
  have nAi : C'.elq W := by
    obtain ⟨κ, hκ, ad48⟩ := aZT
    refine ⟨κ, hκ, ?_⟩
    intro y hy ξ
    simp_rw [bHP _ _ hy]
    exact ad48 y (hWU hy) ξ
  let ρb : ContDiffBump (0 : l9 n) :=
    { rIn := 1
      rOut := 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let ρ : l9 n → ℝ := ρb.normed volume
  have hρ : Qj ℝ ∞ ρ := ρb.contDiff_normed
  have hρc : Qh ρ := ρb.hasCompactSupport_normed
  have al5 : (∫ y, ρ y) = 1 := ρb.integral_normed
  obtain ⟨χ, hχW, ε, B, hε, hB, zQ⟩ :=
    ad4d hW lIV nAi hu'.continuousOn hw' hzW hρ hρc
  let s : Set (l9 n) := ball z χ.rIn
  have hs : IsOpen s := isOpen_ball
  have r91 : closedBall z χ.rIn ⊆ W := by
    apply Subset.trans _ hχW
    rw [χ.tsupport_eq]
    exact closedBall_subset_closedBall χ.rIn_lt_rOut.le
  have hsW : s ⊆ W := ball_subset_closedBall.trans r91
  have awy {y : l9 n} (hy : y ∈ s) : χ y = 1 :=
    χ.one_of_mem_closedBall (ball_subset_closedBall hy)
  letI : IsFiniteMeasure (volume.restrict s) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let r : ℕ → ℝ := fun m => ε / ((m : ℝ) + 1)
  have hr (m : ℕ) : 0 < r m := by dsimp only [r]; positivity
  have hrε (m : ℕ) : r m ≤ ε :=
    div_le_self hε.le (by have h := Nat.cast_nonneg (α := ℝ) m; linarith)
  have bOW : Tendsto r atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := ε)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [r, div_eq_mul_inv, one_mul, mul_zero] using ht
  let f : ℕ → l9 n → ℝ := fun m => aBP u' ρ (r m)
  have hf (m : ℕ) : Qj ℝ ∞ (f m) := by
    apply g3t hu'.locallyIntegrable
    · exact contDiff_const.mul (hρ.comp (contDiff_id.const_smul (r m)⁻¹))
    · exact (hρc.comp_homeomorph
        (Homeomorph.smul (Units.mk0 (r m)⁻¹ (inv_ne_zero (hr m).ne')))).mul_left
  have nAE {g : l9 n → ℝ} (hg : Qp g) :
      MemLp g 2 (volume.restrict s) := by
    have j8 : MemLp (fun y => χ y * g y) 2 (volume.restrict s) :=
      (χ.continuous.mul hg).memLp_of_hasCompactSupport χ.hasCompactSupport.mul_right
    apply MemLp.ae_eq _ j8
    filter_upwards [ae_restrict_mem hs.measurableSet] with y hy
    simp only [awy hy, one_mul]
  have bVV : MemLp u' 2 (volume.restrict s) := nAE hu'
  have hfm (m : ℕ) : MemLp (f m) 2 (volume.restrict s) := nAE (hf m).continuous
  have hdf (m : ℕ) (i : Fin n) : MemLp
      (fun y => fderiv ℝ (f m) y (ajA i)) 2 (volume.restrict s) :=
    nAE (aVa (hf m) i).continuous
  have hlim : Ql f u' atTop s :=
    (ad30 hu' huc hρ hρc al5 hr bOW).tendstoUniformlyOn
  have hnorm (m : ℕ) (i : Fin n) :
      ‖(hdf m i).toLp (fun y => fderiv ℝ (f m) y (ajA i))‖ ^ 2 =
        ∫ y in s, (wW i (f m) y) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [(hdf m i).coeFn_toLp] with y hy
    rw [hy]
    simp only [Real.norm_eq_abs, sq_abs, wW]
  have r92 (m : ℕ) (i : Fin n) : Integrable
      (fun y => (χ y * wW i (f m) y) ^ 2) :=
    ((χ.continuous.mul (aVa (hf m) i).continuous).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro χ.hasCompactSupport (fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport hy]))
  have ad5a (m : ℕ) (i : Fin n) : IntegrableOn
      (fun y => wW i (f m) y ^ 2) s := by
    apply ((r92 m i).integrableOn).congr
    filter_upwards [ae_restrict_mem hs.measurableSet] with y hy
    simp only [awy hy, one_mul]
  have ad5b (m : ℕ) :
      (∑ i, ‖(hdf m i).toLp (fun y => fderiv ℝ (f m) y (ajA i))‖ ^ 2) ≤ B := by
    simp_rw [hnorm]
    rw [← integral_finsetSum _ (fun i _ => ad5a m i)]
    calc
      (∫ y in s, ∑ i, wW i (f m) y ^ 2) =
          ∫ y in s, ∑ i, (χ y * wW i (f m) y) ^ 2 := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hs.measurableSet] with y hy
        simp only [awy hy, one_mul]
      _ ≤ ∫ y, ∑ i, (χ y * wW i (f m) y) ^ 2 :=
        setIntegral_le_integral (integrable_finsetSum _ (fun i _ => r92 m i))
          (Eventually.of_forall (fun y => Finset.sum_nonneg (fun i _ => sq_nonneg _)))
      _ ≤ B := zQ (r m) (hr m) (hrε m)
  obtain ⟨V, k, hk, aaj, hdist, afGh⟩ :=
    ad3t hs bVV f (fun m => (hf m).contDiffOn.of_le (by simp))
      ajA hfm hdf hlim ad5b
  have hueq : u' =ᵐ[volume.restrict s] u := by
    filter_upwards [ae_restrict_mem hs.measurableSet] with y hy
    exact cyu (hsW hy)
  refine ⟨χ.rIn, χ.rIn_pos, r91.trans hWU, MemLp.ae_eq hueq bVV, V, ?_⟩
  intro i φ hφ hφc hφs
  have hid := hdist i φ hφ hφc hφs
  simp only [smul_eq_mul] at hid
  rw [hid]
  congr 1
  exact integral_congr_ae (hueq.mono (fun y hy =>
    congrArg (fun q : ℝ => wW i φ y * q) hy))
end Poincare.Analysis.acI.aq7.Interior
end
end
section
set_option autoImplicit true
open Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Canonical
def aVb {n : ℕ} (U : Set (l9 n)) :
    ℕ → ℕ → (l9 n → ℝ) → Prop
  | 0, k, u => aOS U k u
  | m + 1, k, u => aOS U k u ∧
      ∃ T : l9 n → ℝ, aVb U m k T ∧
        ∀ φ : l9 n → ℝ, Qj ℝ ∞ φ → Qh φ →
          tsupport φ ⊆ U →
          (∫ y in U, φ y * T y) = -(∫ y in U, ait φ y * u y)
theorem aVb.wA
    {n m k : ℕ} {U : Set (l9 n)} {u : l9 n → ℝ}
    (hu : aVb U m k u) : aOS U k u := by
  cases m with
  | zero => exact hu
  | succ m => exact hu.1
theorem aVb.memLp
    {n m k : ℕ} {U : Set (l9 n)} {u : l9 n → ℝ}
    (hu : aVb U m k u) : MemLp u 2 (volume.restrict U) :=
  hu.wA.memLp
theorem aVb.locallyIntegrableOn
    {n m k : ℕ} {U : Set (l9 n)} {u : l9 n → ℝ}
    (hu : aVb U m k u) : LocallyIntegrableOn u U volume :=
  hu.wA.locallyIntegrableOn
theorem aVb.congr_ae
    {n m k : ℕ} {U : Set (l9 n)} {u v : l9 n → ℝ}
    (hu : aVb U m k u) (huv : u =ᵐ[volume.restrict U] v) :
    aVb U m k v := by
  cases m with
  | zero => exact aOS.congr_ae hu huv
  | succ m =>
    obtain ⟨hus, T, hT, hTw⟩ := hu
    refine ⟨hus.congr_ae huv, T, hT, ?_⟩
    intro φ hφ hφc hφU
    rw [hTw φ hφ hφc hφU]
    congr 1
    exact integral_congr_ae (huv.mono fun y hy =>
      congrArg (fun a => ait φ y * a) hy)
theorem aVb.r9Q
    {n m k : ℕ} {U : Set (l9 n)} {u : l9 n → ℝ}
    (hu : aVb U m (k + 1) u) : aVb U m k u := by
  induction m generalizing u with
  | zero => exact hu.lower
  | succ m ih =>
    obtain ⟨hus, T, hT, hTw⟩ := hu
    exact ⟨hus.lower, T, ih hT, hTw⟩
theorem aVb.ad4q
    {n m j k : ℕ} {U : Set (l9 n)} {u : l9 n → ℝ}
    (hu : aVb U m k u) (hjk : j ≤ k) :
    aVb U m j u := by
  induction m generalizing u with
  | zero => exact hu.of_le hjk
  | succ m ih =>
    obtain ⟨hus, T, hT, hTw⟩ := hu
    exact ⟨hus.of_le hjk, T, ih hT, hTw⟩
theorem aVb.r9R
    {n m k : ℕ} {U : Set (l9 n)} {u : l9 n → ℝ}
    (hu : aVb U (m + 1) k u) : aVb U m k u := by
  induction m generalizing u with
  | zero => exact hu.1
  | succ m ih =>
    obtain ⟨hus, T, hT, hTw⟩ := hu
    exact ⟨hus, T, ih hT, hTw⟩
private theorem kBy
    {n : ℕ} {U : Set (l9 n)} {u φ : l9 n → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) (hφ : Qj ℝ ∞ φ)
    (hφc : Qh φ) (hφU : tsupport φ ⊆ U) :
    Integrable (fun y => φ y * u y) (volume.restrict U) := by
  have hul := locallyIntegrableOn_of_locallyIntegrable_restrict
    (hu.locallyIntegrable (by norm_num))
  have hi : Integrable (fun y => φ y * u y) := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_left φ u).trans (subset_tsupport φ))).mp
    exact (hul.integrableOn_compact_subset hφU hφc).continuousOn_mul
      hφ.continuous.continuousOn hφc
  exact hi.integrableOn
theorem aVb.zero
    {n : ℕ} (U : Set (l9 n)) (m k : ℕ) :
    aVb U m k (fun _ => 0) := by
  induction m with
  | zero => exact aOS.zero U k
  | succ m ih =>
    refine ⟨aOS.zero U k, fun _ => 0, ih, ?_⟩
    intro φ hφ hφc hφU
    simp
theorem aVb.add
    {n m k : ℕ} {U : Set (l9 n)} {u w : l9 n → ℝ}
    (hu : aVb U m k u) (hw : aVb U m k w) :
    aVb U m k (fun y => u y + w y) := by
  induction m generalizing u w with
  | zero => exact aOS.add hu hw
  | succ m ih =>
    obtain ⟨hus, T, hT, hTw⟩ := hu
    obtain ⟨hws, S, hS, hSw⟩ := hw
    refine ⟨hus.add hws, fun y => T y + S y, ih hT hS, ?_⟩
    intro φ hφ hφc hφU
    have hDφ : Qj ℝ ∞ (ait φ) :=
      (hφ.fderiv_right (by simp)).clm_apply contDiff_const
    have fAP : Qh (ait φ) := hφc.fderiv_apply ℝ _
    have i9U : tsupport (ait φ) ⊆ U :=
      (tsupport_fderiv_apply_subset ℝ (0, 1)).trans hφU
    simp only [mul_add]
    rw [integral_add (kBy hT.memLp hφ hφc hφU)
        (kBy hS.memLp hφ hφc hφU),
      integral_add (kBy hus.memLp hDφ fAP i9U)
        (kBy hws.memLp hDφ fAP i9U),
      hTw φ hφ hφc hφU, hSw φ hφ hφc hφU]
    ring
theorem aVb.neg
    {n m k : ℕ} {U : Set (l9 n)} {u : l9 n → ℝ}
    (hu : aVb U m k u) : aVb U m k (fun y => -u y) := by
  induction m generalizing u with
  | zero => exact aOS.neg hu
  | succ m ih =>
    obtain ⟨hus, T, hT, hTw⟩ := hu
    refine ⟨hus.neg, fun y => -T y, ih hT, ?_⟩
    intro φ hφ hφc hφU
    simp only [mul_neg, integral_neg, neg_neg]
    linarith only [hTw φ hφ hφc hφU]
theorem aVb.sub
    {n m k : ℕ} {U : Set (l9 n)} {u w : l9 n → ℝ}
    (hu : aVb U m k u) (hw : aVb U m k w) :
    aVb U m k (fun y => u y - w y) := by
  simpa only [sub_eq_add_neg] using hu.add hw.neg
theorem aVb.sum
    {n m k : ℕ} {U : Set (l9 n)} {ι : Type*} (s : Finset ι)
    {f : ι → l9 n → ℝ} (hf : ∀ i ∈ s, aVb U m k (f i)) :
    aVb U m k (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aVb.zero U m k
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
theorem aVb.bVZ
    {n m k : ℕ} {U : Set (l9 n)} {u q : l9 n → ℝ}
    (hu : aVb U m k u) (hU : IsOpen U)
    (hq : Qj ℝ ∞ q) (hqc : Qh q) :
    aVb U m k (fun y => q y * u y) := by
  induction m generalizing u q with
  | zero => exact aOS.bVZ hu hU hq hqc
  | succ m ih =>
    have j1e := hu.r9R
    obtain ⟨hus, T, hT, hTw⟩ := hu
    have hDq : Qj ℝ ∞ (ait q) :=
      (hq.fderiv_right (by simp)).clm_apply contDiff_const
    have nAl : Qh (ait q) := hqc.fderiv_apply ℝ _
    refine ⟨hus.bVZ hU hq hqc,
      fun y => ait q y * u y + q y * T y,
      (ih j1e hDq nAl).add (ih hT hq hqc), ?_⟩
    intro φ hφ hφc hφU
    exact (r9N hU hq (0, 1)
      hus.locallyIntegrableOn hT.locallyIntegrableOn hTw).2.2 φ hφ hφc hφU
theorem aVb.nAr
    {n m k : ℕ} {U : Set (l9 n)} {u : l9 n → ℝ}
    (hu : aVb U m (k + 1) u) (hU : IsOpen U) :
    ∃ g : Fin n → l9 n → ℝ,
      (∀ i, aVb U m k (g i)) ∧
      ∀ i (φ : l9 n → ℝ), Qj ℝ ∞ φ → Qh φ →
        tsupport φ ⊆ U →
        (∫ y in U, φ y * g i y) = -(∫ y in U, wW i φ y * u y) := by
  induction m generalizing u with
  | zero => exact hu.2
  | succ m ih =>
    obtain ⟨hus, T, hT, hTw⟩ := hu
    obtain ⟨hum, g, hg, hgw⟩ := hus
    obtain ⟨d, hd, hdw⟩ := ih hT
    refine ⟨g, ?_, hgw⟩
    intro i
    refine ⟨hg i, d i, hd i, ?_⟩
    intro φ hφ hφc hφU
    exact ad4u hU (0, 1) (ajA i)
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hum.locallyIntegrable (by norm_num)))
      hT.locallyIntegrableOn (hg i).locallyIntegrableOn (hd i).locallyIntegrableOn
      hTw (hgw i) (hdw i) hφ hφc hφU
end Poincare.Analysis.acI.aq7.Interior
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal ContDiff
namespace Poincare.Analysis.Sobolev.dyO
open Weak aPG Poincare.Analysis.Sobolev.Euclidean
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem aew7 {p : ℝ} (hpd : (d : ℝ) < p)
    {u : E → ℝ} (hc : Qh u) (hu : awB (ENNReal.ofReal p) u univ) :
    ∃ F : E → ℝ, Qp F ∧ u =ᵐ[volume] F := by
  obtain ⟨R, hR, hKR⟩ := hc.isBounded.subset_ball_lt 0 (0 : E)
  obtain ⟨χ, hχ, hχc, _, awy, hχs⟩ :=
    aOi.apg.bzR hc Metric.isOpen_ball hKR
  have huB : ac4 1 (ENNReal.ofReal p) u (Metric.ball (0 : E) (4 * R)) :=
    ac4.cOY.mpr (Euclidean.awB.mono_set Metric.isOpen_ball (subset_univ _) hu)
  obtain ⟨F, hF, hFu⟩ := dM4.k8z
    hpd (by positivity : 0 < 4 * R) 0 huB
  have hχu (x : E) : χ x * u x = u x := by
    by_cases hx : u x = 0
    · simp [hx]
    · rw [awy x (subset_tsupport u hx), one_mul]
  have hball : Metric.ball (0 : E) (4 * R / 4) = Metric.ball (0 : E) R := by congr 1; ring
  rw [hball] at hFu
  have k8A : ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : E) R → u x = F x :=
    (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hFu
  refine ⟨fun x => χ x * F x, hχ.continuous.mul hF.continuous, ?_⟩
  filter_upwards [k8A] with x hx
  by_cases hxB : x ∈ Metric.ball (0 : E) R
  · rw [← hx hxB, hχu]
  · have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxB (hKR h))
    have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxB (hχs h))
    simp [hu0, hχ0]
private theorem aew8 {F u : E → ℝ}
    (hF : Qp F) (hae : (acT d).indicator u =ᵐ[volume] F) :
    ∀ x : E, x 0 ≤ 0 → F x = 0 := by
  let L : Set E := {x | x 0 < 0}
  have hL : IsOpen L := isOpen_lt (by fun_prop) continuous_const
  have heq : EqOn F (fun _ => 0) L := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ hL hF.continuousOn continuousOn_const
    filter_upwards [ae_restrict_of_ae hae.symm,
      ae_restrict_mem hL.measurableSet] with x hx hxL
    rw [hx, indicator_of_notMem]
    exact not_lt.mpr (le_of_lt (show x 0 < 0 from hxL))
  intro x hx
  apply heq.closure hF continuous_const
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let y : E := x - (ε / 2) • EuclideanSpace.single (0 : Fin d) 1
  refine ⟨y, ?_, ?_⟩
  · change (x - (ε / 2) • EuclideanSpace.single (0 : Fin d) 1 : E) 0 < 0
    simpa using sub_neg.mpr (lt_of_le_of_lt hx (div_pos hε (by norm_num : (0 : ℝ) < 2)))
  · change dist x (x - (ε / 2) • EuclideanSpace.single (0 : Fin d) 1) < ε
    rw [dist_self_sub_right, norm_smul]
    simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (div_pos hε (by norm_num : (0 : ℝ) < 2))]
    linarith
theorem jna {u : E → ℝ} (hc : Qh u)
    (hu0 : aLR 2 u {x : E | 0 < x 0})
    (hu : ac4 (d + 1) 2 u {x : E | 0 < x 0}) :
    ∃ F : E → ℝ, Qp F ∧
      ({x : E | 0 < x 0}.indicator u =ᵐ[volume] F) ∧
      ∀ x : E, x 0 ≤ 0 → F x = 0 := by
  obtain ⟨p, hp, hpd, hup⟩ := aew9 hc hu
  have hpe : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hz := aexa hpe hu0 hup
  have hzc : Qh ((acT d).indicator u) := by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    apply subset_tsupport u
    change u x ≠ 0
    intro hux
    by_cases hxH : x ∈ acT d <;> simp [hxH, hux] at hx
  obtain ⟨F, hF, hFu⟩ := aew7 hpd hzc hz
  exact ⟨F, hF, hFu, aew8 hF hFu⟩
end Poincare.Analysis.Sobolev.dyO
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT
theorem uAf
    {n : ℕ} {S U : Set (Qa ℝ (Fin n))}
    (hS : IsClosed S) (hU : IsOpen U) (hSU : S ⊆ U)
    (B : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Jb ℝ ∞ B U)
    (hsymm : ∀ x ∈ U, ∀ v w, B x v w = B x w v)
    (hpos : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < B x v v) :
    ∃ (g : RiemannianMetric n (Qa ℝ (Fin n))) (_D : aO g),
      ∀ x ∈ S, g.jd =ᶠ[𝓝 x] B := by
  obtain ⟨oF, hzero, hone, alb⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 n) hU.isClosed_compl hS
      (show Disjoint Uᶜ S from disjoint_left.mpr (fun _ hx hs => hx (hSU hs)))
      (n := ⊤)
  let delta : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  let C : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ :=
    fun x => oF x • B x + (1 - oF x) • delta
  have hCa (x v w : Qa ℝ (Fin n)) :
      C x v w = oF x * B x v w + (1 - oF x) * inner ℝ v w := rfl
  have oCP : Qj ℝ ∞ (fun x => oF x) := oF.contMDiff.contDiff
  have hC : Qj ℝ ∞ C := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have fO : ContDiffAt ℝ ∞ (fun y => oF y • B y) x := by
      by_cases hx : x ∈ U
      · exact oCP.contDiffAt.smul (hB.contDiffAt (hU.mem_nhds hx))
      · have hz : ∀ᶠ y in 𝓝 x, oF y = 0 := hzero.filter_mono (nhds_le_nhdsSet hx)
        apply (contDiffAt_const (c := (0 : Qa ℝ (Fin n) →L[ℝ]
          Qa ℝ (Fin n) →L[ℝ] ℝ))).congr_of_eventuallyEq
        filter_upwards [hz] with y hy
        simp only [hy, zero_smul]
    exact fO.add ((contDiffAt_const.sub oCP.contDiffAt).smul contDiffAt_const)
  have gvc (x : Qa ℝ (Fin n)) (hx : x ∉ U) : oF x = 0 :=
    hzero.self_of_nhdsSet x hx
  have hCs : ∀ x v w, C x v w = C x w v := by
    intro x v w
    rw [hCa, hCa]
    by_cases hx : x ∈ U
    · rw [hsymm x hx v w, real_inner_comm v w]
    · simp only [gvc x hx, zero_mul, zero_add, sub_zero, one_mul, real_inner_comm]
  have hCp : ∀ x v, v ≠ 0 → 0 < C x v v := by
    intro x v hv
    rw [hCa]
    by_cases hc : oF x = 0
    · simpa only [hc, zero_mul, zero_add, sub_zero, one_mul] using real_inner_self_pos.mpr hv
    · have hx : x ∈ U := by
        by_contra hn
        exact hc (gvc x hn)
      exact add_pos_of_pos_of_nonneg
        (mul_pos (lt_of_le_of_ne (alb x).1 (Ne.symm hc)) (hpos x hx v hv))
        (mul_nonneg (sub_nonneg.mpr (alb x).2) real_inner_self_nonneg)
  let g := RiemannianMetric.cyF C hC hCs hCp
  refine ⟨g, g.a6k, ?_⟩
  intro x hx
  have ho : ∀ᶠ y in 𝓝 x, oF y = 1 := hone.filter_mono (nhds_le_nhdsSet hx)
  filter_upwards [ho] with y hy
  change C y = B y
  simp only [C, hy, one_smul, sub_self, zero_smul, add_zero]
end PoincareMT
end
end
section
set_option warningAsError true
open Set Filter
open scoped Topology
namespace PoincareMT
theorem cHC.ovk
    {I : Type*} {l : Filter I} [NeBot l] {f : I → ℝ → ℝ} {g k : ℝ → ℝ}
    {a b s t K : ℝ}
    (z4 : ∀ᶠ i in l, Qg (f i) (Icc a b) ∧
      (∀ x ∈ Icc a b, 0 ≤ f i x) ∧
      ∀ x ∈ Ioo a b, czQ (f i) (k x * f i x) x)
    (abE : ∀ x ∈ Icc a b, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hK : ∀ x ∈ Ioo s t, k x ≤ K) :
    g t ≤ Real.exp (K * (t - s)) * g s := by
  apply le_of_tendsto_of_tendsto (abE t ht)
    (tendsto_const_nhds.mul (abE s hs))
  filter_upwards [z4] with i hi
  apply cHC.uec
    (hi.1.mono (Icc_subset_Icc hs.1 ht.2)) ?_ t ⟨hst, le_rfl⟩
  intro x hx eta jh
  have hxab : x ∈ Ioo a b := ⟨hs.1.trans_lt hx.1, hx.2.trans_le ht.2⟩
  filter_upwards [hi.2.2 x hxab eta jh] with h hh
  exact hh.trans (add_le_add
    (mul_le_mul_of_nonneg_right (hK x hx) (hi.2.1 x (Ioo_subset_Icc_self hxab))) le_rfl)
theorem cHC.uvk
    {g k : ℝ → ℝ} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hgt : 0 ≤ g t) (hk : ContinuousAt k t)
    (mK : ∀ s z : ℝ, s ∈ Icc a b → z ∈ Icc a b → s ≤ z →
      ∀ K : ℝ, (∀ x ∈ Ioo s z, k x ≤ K) →
        g z ≤ Real.exp (K * (z - s)) * g s) :
    czQ g (k t * g t) t := by
  intro eta jh
  let epsilon := eta / (g t + 1)
  let K := k t + epsilon
  have hden : 0 < g t + 1 := by linarith
  have hepsilon : 0 < epsilon := div_pos jh hden
  have hprod : epsilon * (g t + 1) = eta := div_mul_cancel₀ eta hden.ne'
  have o8 : K * g t < k t * g t + eta := by dsimp only [K]; nlinarith
  have apU : ∀ᶠ x in 𝓝[>] t, k x < K :=
    nhdsWithin_le_nhds (hk (Iio_mem_nhds (lt_add_of_pos_right _ hepsilon)))
  obtain ⟨c, hc, hkc⟩ :=
    (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset ht.2).mp apU
  have hd : Qn (fun h : ℝ ↦ Real.exp (K * h) * g t) (K * g t) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul K).exp.mul_const (g t))
  have hquot : Tendsto (fun h : ℝ ↦ (Real.exp (K * h) * g t - g t) / h)
      (𝓝[>] 0) (𝓝 (K * g t)) := by
    simpa only [zero_add, mul_zero, Real.exp_zero, one_mul, smul_eq_mul,
      ← div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have cQ : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo 0 (c - t) :=
    Ioo_mem_nhdsGT (sub_pos.mpr hc.1)
  filter_upwards [cQ, hquot.eventually (Iio_mem_nhds o8)] with h hh hq
  have aMu : t + h ∈ Icc a b := by constructor <;> linarith [ht.1, hc.2, hh.1, hh.2]
  have hbound := mK t (t + h) (Ioo_subset_Icc_self ht) aMu
    (by linarith [hh.1]) K (fun x hx ↦ (hkc ⟨hx.1, by linarith [hx.2, hh.2]⟩).le)
  rw [add_sub_cancel_left] at hbound
  exact (div_le_div_of_nonneg_right (sub_le_sub_right hbound (g t)) hh.1.le).trans hq.le
theorem cHC.uge
    {I : Type*} {l : Filter I} [NeBot l] {f : I → ℝ → ℝ} {g k : ℝ → ℝ}
    {a b : ℝ} (hg : Qg g (Icc a b)) (hk : Qg k (Icc a b))
    (z4 : ∀ᶠ i in l, Qg (f i) (Icc a b) ∧
      (∀ x ∈ Icc a b, 0 ≤ f i x) ∧
      ∀ x ∈ Ioo a b, czQ (f i) (k x * f i x) x)
    (abE : ∀ x ∈ Icc a b, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    ∀ t ∈ Ico a b, czQ g (k t * g t) t := by
  apply cHC.oun hg (hk.mul hg)
  intro t ht
  apply cHC.uvk ht
    (le_of_tendsto_of_tendsto tendsto_const_nhds (abE t (Ioo_subset_Icc_self ht))
      (z4.mono (fun _ hi ↦ hi.2.1 t (Ioo_subset_Icc_self ht))))
    (hk.continuousAt (Icc_mem_nhds ht.1 ht.2))
  intro s z hs hz hsz K hK
  exact cHC.ovk
    z4 abE hs hz hsz hK
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Form" => Plane →L[ℝ] Plane →L[ℝ] ℝ
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem owY (g : RiemannianMetric n M) {f : Plane → M}
    {p : Plane} (hf : Qr (𝓡 2) (𝓡 n) 1 f p) :
    ContinuousAt (show Plane → Form from fun x => q6.aGB (n := 2) g f x) p := by
  let T := Qb (𝓡 2) (M := Plane)
  let E := Qa ℝ (Fin n)
  let TM := Qb (𝓡 n) (M := M)
  have hs : Qr (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Plane →L[ℝ] Plane →L[ℝ] ℝ)) 0
      (fun x => TotalSpace.mk' (Plane →L[ℝ] Plane →L[ℝ] ℝ) x
        (q6.aGB (n := 2) g f x)) p := by
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    let A := inTangentCoordinates (𝓡 2) (𝓡 n) id f (mfderiv (𝓡 2) (𝓡 n) f) p
    let B := fun y => ContinuousLinearMap.inCoordinates E TM (E →L[ℝ] ℝ)
      (fun z => TM z →L[ℝ] ℝ) (f p) y (f p) y (g.inner y)
    have hA : Qr (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] E) 0 A p :=
      hf.mfderiv_const (by norm_num)
    have hB : Qr (𝓡 n) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) 0 B (f p) :=
      (((contMDiffAt_hom_bundle _).mp (g.contMDiff (f p))).2).of_le (by simp)
    have zF := (hA.clm_precomp (F₃ := ℝ)).clm_comp
      ((hB.comp p (hf.of_le (by norm_num))).clm_comp hA)
    apply zF.congr_of_eventuallyEq
    have hx := (trivializationAt Plane T p).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt Plane T p)
    have hy := hf.continuousAt.preimage_mem_nhds
      ((trivializationAt E TM (f p)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E TM (f p)))
    filter_upwards [hx, hy] with x hx hy
    exact q6.gm6 g f hx hy
  rw [Bundle.contMDiffAt_section] at hs
  have k8n : Qr (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] Plane →L[ℝ] ℝ) 0
      (show Plane → Form from fun x => q6.aGB (n := 2) g f x) p := by
    convert! hs using 1
    ext x v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]
  exact k8n.continuousAt
theorem ukr (g : RiemannianMetric n M) (f : Plane → M)
    {U : Set Plane} (hU : IsOpen U) (hf : Qf (𝓡 2) (𝓡 n) 1 f U) :
    ContinuousOn (show Plane → Form from fun x => q6.aGB (n := 2) g f x) U :=
  fun _ hp => (owY g
    (hf.contMDiffAt (hU.mem_nhds hp))).continuousWithinAt
end PoincareMT.agK
end
section
noncomputable section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {E : Type*} [Qi E] [Qo ℝ E]
  {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem uuR
    {g : RiemannianMetric n M} (D : aO g)
    {f : E → M} {Y : (q : E) → Qb (𝓡 n) (f q)}
    {h : ℝ → E} {x : ℝ} (hh : Qq ℝ h x)
    (hf : Qm 𝓘(ℝ, E) (𝓡 n) f (h x))
    (hY : Qm 𝓘(ℝ, E) ((𝓡 n).prod (𝓡 n))
      (fun q => (⟨f q, Y q⟩ : Qt (𝓡 n) M)) (h x)) :
    let H := fun y : ℝ => h x + (y - x) • deriv h x
    adf D (fun y => f (h y)) (fun y => Y (h y)) x =
      adf D (fun y => f (H y)) (fun y => Y (H y)) x := by
  let H := fun y : ℝ => h x + (y - x) • deriv h x
  have hHx : H x = h x := by simp [H]
  have hH : Qn H (deriv h x) x := by
    simpa only [H, id_eq, one_smul] using!
      (((hasDerivAt_id x).sub_const x).smul_const (deriv h x)).const_add (h x)
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) (f (h x))
  let y : E → Qa ℝ (Fin n) := fun q => (e ⟨f q, Y q⟩).2
  have hy : Qq ℝ y (h x) := by
    rw [mdifferentiableAt_totalSpace] at hY
    exact hY.2.differentiableAt
  have hdy : deriv (fun z => y (h z)) x = deriv (fun z => y (H z)) x := by
    have ha := hy.hasFDerivAt.comp_hasDerivAt x hh.hasDerivAt
    have hb := (hHx.symm ▸ hy).hasFDerivAt.comp_hasDerivAt x hH
    change deriv (y ∘ h) x = deriv (y ∘ H) x
    rw [ha.deriv, hb.deriv, hHx]
  have hvh : jV (n := n) (fun z => f (h z)) x =
      mfderiv 𝓘(ℝ, E) (𝓡 n) f (h x) (deriv h x) := by
    have hc := mfderiv_comp_apply x hf hh.mdifferentiableAt (1 : ℝ)
    simpa +instances only [Function.comp_def, jV, mfderiv_eq_fderiv, deriv]
      using! hc
  have hvH : jV (n := n) (fun z => f (H z)) x =
      mfderiv 𝓘(ℝ, E) (𝓡 n) f (h x) (deriv h x) := by
    have hc := mfderiv_comp_apply x (hHx.symm ▸ hf) hH.differentiableAt.mdifferentiableAt
      (1 : ℝ)
    have hc' : jV (n := n) (fun z => f (H z)) x =
        mfderiv 𝓘(ℝ, E) (𝓡 n) f (H x) (deriv H x) := by
      simpa +instances only [Function.comp_def, jV, mfderiv_eq_fderiv, deriv]
        using! hc
    have hp : (H x, deriv H x) = (h x, deriv h x) := Prod.ext hHx hH.deriv
    exact hc'.trans (congrArg (fun q : E × E =>
      (mfderiv 𝓘(ℝ, E) (𝓡 n) f q.1 q.2 : Qa ℝ (Fin n))) hp)
  have hright : adf D (fun z => f (H z))
      (fun z => Y (H z)) x =
      e.symmL ℝ (f (h x)) (deriv (fun z => y (H z)) x) +
        D.connection (FiberBundle.extend (Qa ℝ (Fin n)) (Y (h x)))
          (f (h x)) (jV (fun z => f (H z)) x) := by
    let C : E → Qa ℝ (Fin n) := fun q =>
      let eq := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) (f q)
      eq.symmL ℝ (f q) (deriv (fun z => (eq ⟨f (H z), Y (H z)⟩).2) x) +
        D.connection (FiberBundle.extend (Qa ℝ (Fin n)) (Y q))
          (f q) (jV (fun z => f (H z)) x)
    exact congrArg C hHx
  change adf D (fun z => f (h z)) (fun z => Y (h z)) x = _
  rw [hright]
  change e.symmL ℝ (f (h x)) (deriv (fun z => y (h z)) x) +
      D.connection (FiberBundle.extend (Qa ℝ (Fin n)) (Y (h x)))
        (f (h x)) (jV (fun z => f (h z)) x) = _
  rw [hdy, hvh, hvH]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Complex
open scoped Topology SchwartzMap ContDiff InnerProductSpace
namespace PoincareMT.amO
private theorem tVs (φ : ℂ → ℂ) (hφ : MemLp φ 2 volume)
    (d : Lp ℂ 2 (volume : Measure ℂ)) :
    (∫ z, φ z * d z) = inner ℂ (star (hφ.toLp φ)) d := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star (hφ.toLp φ), hφ.coeFn_toLp] with z hz hφz
  simp only [hz, Pi.star_apply, hφz, RCLike.inner_apply', starRingEnd_apply, star_star]
private theorem ond
    (f : ℕ → 𝓢(ℂ, ℂ)) (hs : ∀ n, Qh (f n : ℂ → ℂ))
    {g : ℂ → ℂ} {B : ℝ} (hb : ∀ n z, ‖av2 (f n) z‖ ≤ B)
    (hconv : TendstoUniformly (fun n => av2 (f n)) g atTop)
    (v : ℂ) (d : ℕ → Lp ℂ 2 (volume : Measure ℂ))
    (dlim : Lp ℂ 2 (volume : Measure ℂ))
    (hd : ∀ n, (fun z => fderiv ℝ (av2 (f n)) z v) =ᵐ[volume] d n)
    (fJc : Tendsto d atTop (𝓝 dlim))
    (φ : ℂ → ℂ) (hφd : Qj ℝ 1 φ) (hφ : Qh φ) :
    (∫ z, φ z * dlim z) = -∫ z, fderiv ℝ φ z v * g z := by
  have hC (n : ℕ) : Qj ℝ 1 (av2 (f n)) :=
    k28 ((f n).smooth 1) (hs n)
  have hDφ : Qp (fun z => fderiv ℝ φ z v) :=
    (hφd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have tVt : Integrable (fun z => ‖fderiv ℝ φ z v‖) :=
    (hDφ.integrable_of_hasCompactSupport (hφ.fderiv_apply ℝ v)).norm
  have hright : Tendsto (fun n => ∫ z, fderiv ℝ φ z v * av2 (f n) z)
      atTop (𝓝 (∫ z, fderiv ℝ φ z v * g z)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖fderiv ℝ φ z v‖ * B)
    · intro n
      exact (hDφ.mul (hC n).continuous).aestronglyMeasurable
    · exact tVt.mul_const B
    · intro n
      filter_upwards [] with z
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb n z) (norm_nonneg _)
    · filter_upwards [] with z
      exact tendsto_const_nhds.mul (hconv.tendsto_at z)
  have hleft : Tendsto (fun n => ∫ z, φ z * d n z)
      atTop (𝓝 (∫ z, φ z * dlim z)) := by
    simp_rw [tVs φ (hφd.continuous.memLp_of_hasCompactSupport hφ)]
    exact tendsto_const_nhds.inner fJc
  have hid (n : ℕ) : (∫ z, φ z * d n z) =
      -∫ z, fderiv ℝ φ z v * av2 (f n) z := by
    have hCD : Qp (fun z => fderiv ℝ (av2 (f n)) z v) :=
      ((hC n).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h1 : Integrable (fun z => fderiv ℝ φ z v * av2 (f n) z) :=
      (hDφ.mul (hC n).continuous).integrable_of_hasCompactSupport
        (hφ.fderiv_apply ℝ v).mul_right
    have h2 : Integrable (fun z => φ z * fderiv ℝ (av2 (f n)) z v) :=
      (hφd.continuous.mul hCD).integrable_of_hasCompactSupport hφ.mul_right
    have h3 : Integrable (fun z => φ z * av2 (f n) z) :=
      (hφd.continuous.mul (hC n).continuous).integrable_of_hasCompactSupport hφ.mul_right
    calc
      _ = ∫ z, φ z * fderiv ℝ (av2 (f n)) z v := by
        apply integral_congr_ae
        filter_upwards [hd n] with z hz
        rw [hz]
      _ = _ := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
        (fun z _ => hφd.differentiable one_ne_zero z)
        (fun z _ => (hC n).differentiable one_ne_zero z)
  exact tendsto_nhds_unique hleft (hright.neg.congr fun n => (hid n).symm)
theorem k2H {h : ℂ → ℂ} {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hh : MemLp h 2 volume)
    (hs : Function.support h ⊆ Metric.closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖h z‖ ≤ B) :
    let u := hh.toLp h
    ∀ φ : ℂ → ℂ, Qj ℝ 1 φ → Qh φ →
      (∫ z, φ z * (u + bkn u) z) =
        -∫ z, fderiv ℝ φ z 1 * av2 h z ∧
      (∫ z, φ z * (I • (bkn u - u)) z) =
        -∫ z, fderiv ℝ φ z I * av2 h z := by
  obtain ⟨f, hfs, _, hCb, hu, hC⟩ :=
    tVm hR hB hh hs hb
  let un (n : ℕ) := (f n).toLp 2 volume
  let u := hh.toLp h
  have dNf : Tendsto (fun n => bkn (un n)) atTop (𝓝 (bkn u)) :=
    bkn.continuous.tendsto u |>.comp hu
  dsimp only
  intro φ hφd hφ
  constructor
  · apply ond f hfs hCb hC 1
      (fun n => un n + bkn (un n)) (u + bkn u) ?_
      (hu.add dNf) φ hφd hφ
    intro n
    filter_upwards [(onf (f n) (hfs n)).1,
      Lp.coeFn_add (un n) (bkn (un n)), (f n).coeFn_toLp 2 volume] with z hz ha hf
    simpa only [ha, Pi.add_apply, un, hf] using hz
  · apply ond f hfs hCb hC I
      (fun n => I • (bkn (un n) - un n)) (I • (bkn u - u)) ?_
      ((dNf.sub hu).const_smul I) φ hφd hφ
    intro n
    filter_upwards [(onf (f n) (hfs n)).2,
      Lp.coeFn_smul I (bkn (un n) - un n),
      Lp.coeFn_sub (bkn (un n)) (un n), (f n).coeFn_toLp 2 volume] with z hz hm hs hf
    simpa only [hm, Pi.smul_apply, hs, Pi.sub_apply, smul_eq_mul, un, hf] using hz
end PoincareMT.amO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Topology ContDiff
namespace PoincareMT.amO
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
theorem omO {A : ℂ → B} {s : Set ℂ}
    (hs : IsOpen s) (h0 : (0 : ℂ) ∈ s) (hA : Jb ℝ 1 A s) :
    ∃ (A0 : ℂ → B) (R B0 B1 δ : ℝ),
      0 < R ∧ 0 ≤ B0 ∧ 0 ≤ B1 ∧ 0 < δ ∧
      Qj ℝ 1 A0 ∧ tsupport A0 ⊆ closedBall (0 : ℂ) R ∧
      (∀ z, ‖A0 z‖ ≤ B0) ∧ (∀ z, ‖fderiv ℝ A0 z‖ ≤ B1) ∧
      8 * R * (B0 + δ * B1) < 1 / 2 ∧ A0 =ᶠ[𝓝 0] A := by
  let B0 := ‖A 0‖ + 1
  have hB0 : 0 < B0 := by dsimp only [B0]; positivity
  have hc : ContinuousAt A 0 := (hA.contDiffAt (hs.mem_nhds h0)).continuousAt
  have hnb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖A z‖ < B0 :=
    hc.norm.eventually (gt_mem_nhds (by dsimp only [B0]; linarith))
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hs.mem_nhds h0) hnb)
  obtain ⟨rho, jD, cll⟩ := exists_pos_mul_lt
    (by norm_num : (0 : ℝ) < 1 / 4) (8 * B0)
  obtain ⟨R, hR, dl9⟩ := exists_between (lt_min hr jD)
  have a2H : 8 * R * B0 < 1 / 4 := by
    calc
      _ = (8 * B0) * R := by ring
      _ ≤ (8 * B0) * rho :=
        mul_le_mul_of_nonneg_left (lt_of_lt_of_le dl9 (min_le_right _ _)).le (by positivity)
      _ < _ := cll
  let θ : ContDiffBump (0 : ℂ) :=
    { rIn := R / 2, rOut := R, rIn_pos := half_pos hR, rIn_lt_rOut := half_lt_self hR }
  let A0 := fun z => θ z • A z
  have gkv : tsupport θ = closedBall (0 : ℂ) R := θ.tsupport_eq
  have hball (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) : z ∈ s ∧ ‖A z‖ < B0 :=
    hrs (closedBall_subset_ball (lt_of_lt_of_le dl9 (min_le_left _ _)) hz)
  have hA0 : Qj ℝ 1 A0 := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport θ
    · have hzs := (hball z (gkv ▸ hz)).1
      exact θ.contDiff.contDiffAt.smul (hA.contDiffAt (hs.mem_nhds hzs))
    · have hzero := notMem_tsupport_iff_eventuallyEq.mp hz
      apply (contDiffAt_const (c := (0 : B))).congr_of_eventuallyEq
      filter_upwards [hzero] with w hw
      change θ w • A w = (0 : B)
      rw [hw, Pi.zero_apply, zero_smul]
  have hsupport : tsupport A0 ⊆ closedBall (0 : ℂ) R :=
    (tsupport_smul_subset_left θ A).trans gkv.subset
  have hcompact : Qh A0 :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure hsupport
  have hvalue (z : ℂ) : ‖A0 z‖ ≤ B0 := by
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · change ‖θ z • A z‖ ≤ B0
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg θ.nonneg]
      exact (mul_le_mul θ.le_one (hball z hz).2.le (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · have hzero : A0 z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hsupport h))
      simpa only [hzero, norm_zero] using hB0.le
  obtain ⟨D, hD⟩ := (hcompact.fderiv ℝ).exists_bound_of_continuous
    (hA0.continuous_fderiv one_ne_zero)
  let B1 := max D 0
  have hB1 : 0 ≤ B1 := le_max_right _ _
  have hderiv (z : ℂ) : ‖fderiv ℝ A0 z‖ ≤ B1 := (hD z).trans (le_max_left _ _)
  obtain ⟨δ, hδ, aqC⟩ := exists_pos_mul_lt
    (by norm_num : (0 : ℝ) < 1 / 4) (8 * R * B1)
  refine ⟨A0, R, B0, B1, δ, hR, hB0.le, hB1, hδ, hA0, hsupport, hvalue, hderiv, ?_, ?_⟩
  · nlinarith only [a2H, aqC]
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hR)] with z hz
    change θ z • A z = A z
    rw [θ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]
end PoincareMT.amO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem fIT (g : RiemannianMetric n M) (p : M) :
    ∃ (gE : RiemannianMetric n (Qa ℝ (Fin n))) (_D : aO gE),
      ∀ᶠ y in 𝓝 (extChartAt (𝓡 n) p p), ∀ u v : Qa ℝ (Fin n),
        gE.inner y u v = g.inner ((extChartAt (𝓡 n) p).symm y)
          (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm y u)
          (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm y v) := by
  let c := extChartAt (𝓡 n) p
  have hc (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      Qr (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) p hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hi (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  obtain ⟨gE, DE, V, hVo, hpV, _, heq⟩ :=
    RiemannianMetric.aIZ (isOpen_extChartAt_target p)
      (mem_extChartAt_target p) (g.c7 c.symm)
      (fun y hy => (g.aii (hc y hy)).contDiffWithinAt)
      (fun y _ u v => g.symm (c.symm y) _ _)
      (fun y hy v hv => by
        apply g.pos (c.symm y)
        intro hzero
        apply hv
        apply (hi y hy).injective
        rw [map_zero]
        convert! hzero using 1)
  refine ⟨gE, DE, ?_⟩
  filter_upwards [hVo.mem_nhds hpV] with y hy u v
  exact congrArg (fun B => B u v) (heq y hy)
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Manifold Bundle Topology
namespace PoincareMT.ak2
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
def ajw (D : aO g) (x : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) := by
  have hc (w : Qa ℝ (Fin n)) :
      Qm (𝓡 n) ((𝓡 n).prod (𝓡 n))
        (fun y => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) y
          (E := Qb (𝓡 n)) w) x := by
    rw [mdifferentiableAt_totalSpace]
    exact ⟨mdifferentiableAt_id, by simpa using
      (mdifferentiableAt_const       (I := 𝓡 n) (I' := 𝓡 n) (c := w) (x := x))⟩
  exact LinearMap.toContinuousLinearMap {
    toFun := fun u => LinearMap.toContinuousLinearMap {
      toFun := fun v => D.aeZ u v x
      map_add' := fun v w => congrArg (fun A => A u)
        (D.connection.isCovariantDerivativeOnUniv.add (hc v) (hc w))
      map_smul' := fun c v => congrArg (fun A => A u)
        (D.connection.isCovariantDerivativeOnUniv.smul_const c (hc v)) }
    map_add' := fun u v => by
      apply ContinuousLinearMap.ext
      intro w
      exact (D.connection (fun _ => w) x).map_add u v
    map_smul' := fun c u => by
      apply ContinuousLinearMap.ext
      intro w
      exact (D.connection (fun _ => w) x).map_smul c u }
theorem e84 (D : aO g)
    (x u v : Qa ℝ (Fin n)) :
    ajw D x u v = D.aeZ u v x := rfl
theorem bEz (D : aO g) :
    Qj ℝ ∞ (ajw D) := by
  apply contDiff_clm_apply_iff.mpr
  intro u
  apply contDiff_clm_apply_iff.mpr
  intro v
  exact contDiff_iff_contDiffAt.mpr fun x => D.bZO x u v
private theorem cGB (x a b c : Qa ℝ (Fin n)) :
    fderiv ℝ (fun y => g.inner y a b) x c =
      fderiv ℝ g.jd x c a b := by
  have hG := ((g.afL x).differentiableAt (by simp)).hasFDerivAt
  have h := (hG.clm_apply (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hh := congrArg (fun L => L c) h.fderiv
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at hh
  convert! hh using 1
private theorem fFE (x a b c : Qa ℝ (Fin n)) :
    fderiv ℝ g.jd x c a b =
      fderiv ℝ g.jd x c b a := by
  rw [← cGB, ← cGB]
  congr 2
  ext y
  exact g.symm y a b
theorem fC2 (D : aO g)
    (x u v w : Qa ℝ (Fin n)) :
    fderiv ℝ g.jd x u v w =
      g.inner x (ajw D x u v) w +
        g.inner x v (ajw D x u w) := by
  have huv := D.bZK x u v w
  have huw := D.bZK x u w v
  rw [cGB, cGB, cGB] at huv huw
  rw [fFE x w v u, fFE x v u w,
    fFE x u w v] at huw
  rw [g.symm x v]
  change fderiv ℝ g.jd x u v w =
    g.inner x (D.connection (fun _ => v) x u) w +
      g.inner x (D.connection (fun _ => w) x u) v
  linarith
theorem e85 (D : aO g)
    (x u v : Qa ℝ (Fin n)) :
    ajw D x u v = ajw D x v u := by
  have hc (w : Qa ℝ (Fin n)) :
      Qm (𝓡 n) ((𝓡 n).prod (𝓡 n))
        (fun y => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) y
          (E := Qb (𝓡 n)) w) x := by
    rw [mdifferentiableAt_totalSpace]
    exact ⟨mdifferentiableAt_id, by simpa using
      (mdifferentiableAt_const       (I := 𝓡 n) (I' := 𝓡 n) (c := w) (x := x))⟩
  have ht := D.cqV (hc u) (hc v)
  change ajw D x u v - ajw D x v u = _ at ht
  simp only [VectorField.mlieBracket, VectorField.mlieBracketWithin_eq_lieBracketWithin,
    VectorField.lieBracketWithin, fderivWithin_univ, fderiv_const_apply,
    zero_apply, sub_self] at ht
  exact sub_eq_zero.mp ht
end PoincareMT.ak2
end
end
section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT.ak2
private theorem tTb {E : ℝ → ℝ} {a delta : ℝ} {Good : ℝ → Prop}
    (hd : 0 < delta) (hda : delta ≤ 1 - a)
    (hE : IntegrableOn E (Ioo a 1))
    (adX : ∀ᵐ r ∂volume.restrict (Ioo a 1), 0 ≤ E r ∧ Good r) :
    ∃ r ∈ Ioo (1 - delta) (1 - delta / 2),
      0 ≤ E r ∧ Good r ∧
        (1 - r) * E r ≤ 2 * ∫ s in Ioo (1 - delta) (1 - delta / 2), E s := by
  let J := Ioo (1 - delta) (1 - delta / 2)
  let μ := volume.restrict J
  have hsub : J ⊆ Ioo a 1 := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have omg : μ.real univ = delta / 2 := by
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ (1 - delta / 2) - (1 - delta))]
    ring
  have hμ : μ ≠ 0 := by
    intro hz
    have hh : μ.real univ = 0 := by rw [hz]; simp
    rw [omg] at hh
    linarith
  have hg : ∀ᵐ r ∂μ, r ∈ J ∧ 0 ≤ E r ∧ Good r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub adX] with r hr hg
    exact ⟨hr, hg⟩
  have aag : μ {r | ¬(r ∈ J ∧ 0 ≤ E r ∧ Good r)} = 0 := hg
  obtain ⟨r, hr, hle⟩ := exists_notMem_null_le_average (μ := μ)
    (N := {r | ¬(r ∈ J ∧ 0 ≤ E r ∧ Good r)}) hμ (hE.mono_set hsub) aag
  have hrr : r ∈ J ∧ 0 ≤ E r ∧ Good r := not_not.mp hr
  rw [average_eq, omg, smul_eq_mul] at hle
  have aJx : (delta / 2) * E r ≤ ∫ s in J, E s := by
    have hh := mul_le_mul_of_nonneg_left hle (half_pos hd).le
    rwa [← mul_assoc, mul_inv_cancel₀ (half_pos hd).ne', one_mul] at hh
  refine ⟨r, hrr.1, hrr.2.1, hrr.2.2, ?_⟩
  calc
    (1 - r) * E r ≤ delta * E r :=
      mul_le_mul_of_nonneg_right (by linarith [hrr.1.1]) hrr.2.1
    _ = 2 * ((delta / 2) * E r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left aJx (by norm_num)
theorem tS1 {E : ℝ → ℝ} {a : ℝ} (ha : a < 1)
    (hE : IntegrableOn E (Ioo a 1)) {Good : ℝ → Prop}
    (adX : ∀ᵐ r ∂volume.restrict (Ioo a 1), 0 ≤ E r ∧ Good r) :
    ∃ r : ℕ → ℝ,
      (∀ n, r n ∈ Ioo a 1 ∧ 0 ≤ E (r n) ∧ Good (r n)) ∧
      Tendsto r atTop (𝓝 1) ∧
      Tendsto (fun n => (1 - r n) * E (r n)) atTop (𝓝 0) := by
  let delta := fun n : ℕ => ((1 - a) / 2) * (1 / 2 : ℝ) ^ n
  let J := fun n => Ioo (1 - delta n) (1 - delta n / 2)
  have hd (n : ℕ) : 0 < delta n := by dsimp only [delta]; positivity
  have hda (n : ℕ) : delta n ≤ 1 - a := by
    have hp : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ (1 - a) / 2 by linarith)
    dsimp only [delta]
    linarith
  have hdt : Tendsto delta atTop (𝓝 0) := by
    simpa only [delta, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)))
  choose r hr hEn hGn hbound using fun n => tTb (hd n) (hda n) hE adX
  have hJsub (n : ℕ) : J n ⊆ Ioo a 1 := by
    intro s hs
    exact ⟨by linarith [hs.1, hda n], by linarith [hs.2, hd n]⟩
  have hvol (n : ℕ) : (volume.restrict (Ioo a 1)) (J n) =
      ENNReal.ofReal (delta n / 2) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (hJsub n),
      Real.volume_Ioo]
    congr 1
    ring
  have bOj : Tendsto (fun n => (volume.restrict (Ioo a 1)) (J n)) atTop (𝓝 0) := by
    simp_rw [hvol]
    simpa only [div_zero, zero_div, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hdt.div_const 2)
  have hIt : Tendsto (fun n => ∫ s in J n, E s) atTop (𝓝 0) := by
    have hh := hE.tendsto_setIntegral_nhds_zero bOj
    simpa only [Measure.restrict_restrict_of_subset (hJsub _)] using hh
  refine ⟨r, fun n => ⟨hJsub n (hr n), hEn n, hGn n⟩, ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => 1 - delta n) atTop (𝓝 1) by
        simpa only [sub_zero] using tendsto_const_nhds.sub hdt)
      tendsto_const_nhds
      (fun n => (hr n).1.le) (fun n => (hJsub n (hr n)).2.le)
  · apply squeeze_zero
      (fun n => mul_nonneg (sub_nonneg.mpr (hJsub n (hr n)).2.le) (hEn n)) hbound
    simpa only [mul_zero] using tendsto_const_nhds.mul hIt
end PoincareMT.ak2
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Icc a b))
noncomputable def fdC (u : ℝ → aW → M)
    (t : ℝ) (z : aW) : ℝ :=
  let e : (s : ℝ) → Fin 2 → Qb (𝓡 n) (u s z) := fun s i =>
    mfderiv (𝓡 2) (𝓡 n) (u s) z (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let A : Fin 2 → Qb (𝓡 n) (u t z) := fun i =>
    adf (F.connection t) (fun s => u s z)
      (fun s => e s i) t
  let B : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
    (F.metric t).inner (u t z) (A i) (e t j) +
      (F.metric t).inner (u t z) (e t i) (A j)
  let G := xZ (F.metric t) (u t) z
  if G.det = 0 then 0
  else (1 / 2 : ℝ) * Matrix.trace (G⁻¹ * B) * abV (F.metric t) (u t) z
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M] [T2Space M] [SecondCountableTopology M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem tWc (ag7 : aVC.{u})
    (g : RiemannianMetric 3 M) (compact : Qk (Set.univ : Set M))
    {a b : ℝ} (hab : a < b) (c : ContinuousMap (Set.Icc a b) (yW (M := M)))
    (aag : ∀ t, a9Q (c t)) :
    Qp (fun t => als g (c t)) := by
  let e := iccHomeoI a b hab
  let family : ContinuousMap abk (yW (M := M)) :=
    ⟨fun z => c (e.symm (M65.h5f z)),
      c.continuous.comp (e.symm.continuous.comp M65.h5f.continuous)⟩
  have acg : a0w family := fun z => aag (e.symm (M65.h5f z))
  have aeW := (ag7.family g compact family acg).onA
  have h := aeW.comp (M65.k3i.continuous.comp e.continuous)
  change Qp (fun t =>
    als g (c (e.symm (M65.h5f (M65.k3i (e t)))))) at h
  simpa only [M65.tWd, Homeomorph.symm_apply_apply] using h
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
  {t₀ t₁ : ℝ} (F : bY 3 M (Set.Icc t₀ t₁))
theorem t83 {a0 a1 b0 b1 e0 e1 eta t : ℝ}
    (z5 : |b0 - a0| ≤ e0) (yP : a1 ≤ b1 + e1)
    (cak : b1 ≤ aVD F b0 t + eta) :
    a1 ≤ aVD F a0 t + eta + e1 +
      Real.exp (-(∫ s in t₀..t, aSJ F s / 2)) * e0 := by
  have hstart : b0 ≤ a0 + e0 := by linarith [le_abs_self (b0 - a0)]
  have aDT := tWx F t hstart
  dsimp only at aDT
  rw [tWv] at aDT
  linarith
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {gamma : ℝ → M} {S : Set ℝ}
theorem og.contMDiffAt_infty (kN : g.og gamma S)
    {t : ℝ} (ht : t ∈ S) : Qr 𝓘(ℝ, ℝ) (𝓡 n) ∞ gamma t := by
  obtain ⟨p, q, w, h⟩ := kN t ht
  let B := g.c7 (extChartAt (𝓡 n) p).symm
  have hqt := h.self_of_nhds.2.1
  have hB : ContDiffAt ℝ ∞ B (q t) :=
    (g.apf p).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hqt)
  have hV := eog hB
    (g.aDh p hqt) (z := (q t, w t))
  have hz : ContDiffAt ℝ ∞ (fun s => (q s, w s)) t :=
    tCG hV
      (h.mono fun _ hs => hs.2.2.1.prodMk hs.2.2.2)
  have hq : Qr 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t :=
    contMDiffAt_iff_contDiffAt.mpr hz.fst
  have yQ : Qr (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) p).symm (q t) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hqt)
  exact (yQ.comp t hq).congr_of_eventuallyEq (h.mono fun _ hs => hs.1)
theorem og.contMDiffOn_infty (kN : g.og gamma S) :
    Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ gamma S :=
  fun _ ht => (kN.contMDiffAt_infty ht).contMDiffWithinAt
end PoincareMT.RiemannianMetric
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
structure akG (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (J : Set ℝ) : Prop where
  aIH : J ⊆ Set.Icc a b
  periodic : ∀ t ∈ J, Function.Periodic (fun x => c x t) c9
  wA_regular : ∀ t ∈ J,
    Qw 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun x => c x t)
  bE3 : Qf 𝓘(ℝ, ℝ × ℝ) (𝓡 n) 1
    (fun z : ℝ × ℝ => c z.1 z.2) (Set.univ ×ˢ interior J)
  immersed : ∀ t ∈ J, ∀ x,
    jV (n := n) (fun y => c y t) x ≠ 0
  continuous : Qg (fun z : ℝ × ℝ => c z.1 z.2)
    (Set.univ ×ˢ J)
  bbX : Qg
    (fun z : ℝ × ℝ =>
      (⟨c z.1 z.2, jV (n := n) (fun y => c y z.2) z.1⟩ :
        Qt (𝓡 n) M)) (Set.univ ×ˢ J)
  bdC : Qg
    (fun z : ℝ × ℝ =>
      (⟨c z.1 z.2, adK F c z.2 z.1⟩ :
        Qt (𝓡 n) M)) (Set.univ ×ˢ J)
  equation : ∀ t ∈ interior J, ∀ x,
    jV (n := n) (fun s => c x s) t = adK F c t x
def bxP (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (J : Set ℝ) : Prop :=
  akG F c J ∧
    Qf 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun z : ℝ × ℝ => c z.1 z.2) (Set.univ ×ˢ interior J)
noncomputable def abb (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) : (i : ℕ) → (t x : ℝ) → Qb (𝓡 n) (c x t)
  | 0, t, x => adK F c t x
  | i + 1, t, x => arh F c t
      (fun y => abb F c i t y) x
noncomputable def aiN (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (i : ℕ) (t x : ℝ) : ℝ :=
  (F.metric t).inner (c x t)
    (abb F c i t x) (abb F c i t x)
structure bom (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (J : Set ℝ) : Prop where
  cG0 : ∀ i : ℕ,
    Qf 𝓘(ℝ, ℝ × ℝ)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) 1
      (fun z : ℝ × ℝ =>
        (⟨c z.1 z.2, abb F c i z.2 z.1⟩ :
          Qt (𝓡 n) M)) (Set.univ ×ˢ interior J)
  dOp : ∀ s T : ℝ, a < s → s ≤ T →
    Set.Icc s T ⊆ J → ∀ i : ℕ,
      Qg (fun z : ℝ × ℝ =>
        (⟨c z.1 z.2, abb F c i z.2 z.1⟩ :
          Qt (𝓡 n) M)) (Set.univ ×ˢ Set.Icc s T)
noncomputable def akH (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (t alpha beta : ℝ) : ℝ :=
  ∫ x in alpha..beta, oc F c t x
noncomputable def aNF (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (t alpha beta : ℝ) : ℝ :=
  ∫ x in alpha..beta, ah2 F c t x * oc F c t x
def d43 (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (t r delta : ℝ) : Prop :=
  ∀ alpha beta : ℝ, alpha ≤ beta → beta ≤ alpha + c9 →
    akH F c t alpha beta ≤ r →
      aNF F c t alpha beta ≤ delta
def aKM {F : bY n M (Set.Icc a b)} {circumference : ℝ}
    (P : oY.ac5 F circumference)
    (gamma : ℝ → P.charts.Point) (t : ℝ) : Prop :=
  ∀ x : ℝ, 0 < aoD P (fun y _ => gamma y) t x
noncomputable def aOo {F : bY n M (Set.Icc a b)}
    {circumference : ℝ} (P : oY.ac5 F circumference)
    (gamma : ℝ → M) (x : ℝ) : P.charts.Point :=
  (gamma x, P.circle.quotient (circumference * x / c9))
structure cPI {F : bY n M (Set.Icc a b)}
    {circumference : ℝ} (P : oY.ac5 F circumference)
    (gamma : ℝ → P.charts.Point) where
  lift : ℝ → ℝ
  regular : Qj ℝ 2 lift
  degree : ℕ
  joR : 0 < degree
  fcu : ∀ x, P.circle.quotient (lift x) = (gamma x).2
  bz4 : ∀ x,
    lift (x + c9) = lift x + (degree : ℝ) * circumference
  odV : ∀ x, 0 < deriv lift x
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qv M] [Jc M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qy M]
  {K : oz n M} {S : afq K}
def bMQ.restrict {τ : ℝ} {R : aUH K τ}
    {L : ccf n} {U V : Set (ℝ × L.carrier.carrier)}
    (e : bMQ (R := R) L V) (hUV : U ⊆ V) :
    bMQ (R := R) L U where
  toFun := e.toFun
  bv0 := e.bv0
  dDu := e.dDu.mono hUV
  inverse := e.inverse
  tA := fun p hp => e.tA p (hUV hp)
  z7 := fun q hq => e.z7 q (image_mono hUV hq)
  cuy := e.cuy.mono hUV
  cBr := e.cBr.mono (image_mono hUV)
def ahf.eWL (G : ahf S)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : ahf S where
  limit := G.limit
  subsequence := G.subsequence ∘ φ
  ahP := G.ahP.comp hφ
  exhaustion := G.exhaustion ∘ φ
  ae9 k := G.ae9 (φ k)
  bhm k := G.bhm (φ k)
  aWt k := G.aWt (φ k)
  a1H k := G.a1H (φ k)
  aM9 k := (monotone_nat_of_le_succ G.aM9)
    (hφ.monotone (Nat.le_succ k))
  aR6 := by
    apply Subset.antisymm (subset_univ _)
    intro x _
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show x ∈ ⋃ j, G.exhaustion j by
      rw [G.aR6]; exact mem_univ x)
    exact mem_iUnion.mpr ⟨j,
      (monotone_nat_of_le_succ G.aM9) (hφ.id_le j) hj⟩
  mcz := G.mcz
  iCd := G.iCd
  fpk := G.fpk
  iCe := G.iCe
  embedding k := (G.embedding (φ k)).restrict
    (prod_mono (eWE (hφ.id_le k)) Subset.rfl)
  wA_time_independent k s t x hs ht hx := G.wA_time_independent (φ k) s t x
    (eWE (hφ.id_le k) hs)
    (eWE (hφ.id_le k) ht) hx
  ay7 k := G.ay7 (φ k)
  aWC := by
    intro q j r A hA hAU ε hε
    have hAφ : A ⊆ {p | p.1 ∈ a9r (φ j) ∧
        p.2 ∈ (extChartAt (𝓡 n) q).target ∧
        (extChartAt (𝓡 n) q).symm p.2 ∈ G.exhaustion (φ j)} :=
      fun p hp => ⟨eWE (hφ.id_le j) (hAU hp).1, (hAU hp).2⟩
    obtain ⟨N, _, hN⟩ := G.aWC q (φ j) r A hA hAφ ε hε
    exact ⟨max j N, le_max_left _ _, fun k hk =>
      hN (φ k) ((le_max_right _ _).trans (hk.trans (hφ.id_le k)))⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
theorem pbQ
    {n : ℕ} {E : Type*} [Qi E] [Qo ℝ E]
    {K : Set E} {A : ℕ → E → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ}
    {B : E → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ}
    (hA : ∀ᶠ k in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ (A k) x)
    (hB : ∀ x ∈ K, ContDiffAt ℝ ∞ B x) (m : ℕ)
    (hentry : ∀ i j : Fin n, Ql
      (fun k => iteratedFDeriv ℝ m (fun x => A k x
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)))
      (iteratedFDeriv ℝ m (fun x => B x
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)))
      atTop K) :
    Ql (fun k => iteratedFDeriv ℝ m (A k)) (iteratedFDeriv ℝ m B) atTop K := by
  apply (Metric.tendstoUniformlyOn_iff
    (F := fun k => iteratedFDeriv ℝ m (A k)) (f := iteratedFDeriv ℝ m B)).mpr
  intro ε hε
  let δ := ε / ((n : ℝ) ^ 2 + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hm : (m : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have he : ∀ᶠ k in atTop, ∀ i j : Fin n, ∀ x ∈ K,
      dist (iteratedFDeriv ℝ m (fun y => B y
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) x)
        (iteratedFDeriv ℝ m (fun y => A k y
          (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) x) < δ :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
      Metric.tendstoUniformlyOn_iff.mp (hentry i j) δ hδ))
  filter_upwards [hA, he] with k hk he x hx
  have hb := hB x hx
  have ha := hk x hx
  have hbound := p5e (hb.sub ha) m hδ.le
    (fun i j => ?_)
  · rw [dist_eq_norm (iteratedFDeriv ℝ m B x) (iteratedFDeriv ℝ m (A k) x),
      ← iteratedFDeriv_sub_apply (hb.of_le hm) (ha.of_le hm)]
    apply hbound.trans_lt
    calc (n : ℝ) ^ 2 * δ < ((n : ℝ) ^ 2 + 1) * δ :=
          mul_lt_mul_of_pos_right (by linarith) hδ
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · let L : (Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ j)).comp
        (ContinuousLinearMap.apply ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ)
          (EuclideanSpace.basisFun (Fin n) ℝ i))
    have hBs : ContDiffAt ℝ ∞ (fun y => L (B y)) x :=
      (hb.clm_apply contDiffAt_const).clm_apply contDiffAt_const
    have hAs : ContDiffAt ℝ ∞ (fun y => L (A k y)) x :=
      (ha.clm_apply contDiffAt_const).clm_apply contDiffAt_const
    change ‖iteratedFDeriv ℝ m (fun y => L ((B - A k) y)) x‖ ≤ δ
    have hf : (fun y => L ((B - A k) y)) = (fun y => L (B y)) - (fun y => L (A k y)) := by
      ext y
      exact L.map_sub (B y) (A k y)
    rw [hf, iteratedFDeriv_sub_apply (hBs.of_le hm) (hAs.of_le hm)]
    simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      dist_eq_norm] using (le_of_lt (he i j x hx) : dist _ _ ≤ δ)
end Poincare.Analysis.Calculus
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem j0e
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S)
    (q : G.f9.carrier) (r : ℕ) (i j : Fin n)
    (K : Set (ℝ × Qa ℝ (Fin n))) (hK : Qk K)
    (hKt : ∀ p ∈ K, p.1 ∈ Ioo a b)
    (hKc : ∀ p ∈ K, p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Ql (fun k ↦ iteratedFDeriv ℝ r
      (G.f9.ahT q
        (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)) i j))
      (iteratedFDeriv ℝ r (G.f9.ahT q
        (fun t x v w ↦ G.f9.aGK (G.m4.w9 t) x v w) i j))
      atTop K := by
  let f := fun p : ℝ × Qa ℝ (Fin n) ↦ (extChartAt (𝓡 n) q).symm p.2
  have hf : Qg f K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.comp
      continuous_snd.continuousOn hKc
  obtain ⟨s, hs⟩ := G.aoZ (hK.image_of_continuousOn hf)
  have hdom : K ⊆ {p | p.1 ∈ Ioo a b ∧ p.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm p.2 ∈ G.exhaustion s} :=
    fun p hp ↦ ⟨hKt p hp, hKc p hp, hs (mem_image_of_mem f hp)⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N, _, hN⟩ := G.aWC q s r K hK hdom ε hε
  filter_upwards [eventually_ge_atTop N] with k hk p hp
  simpa only [dist_eq_norm, norm_sub_rev, bUm] using hN k hk i j p hp
theorem j0c
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S)
    (q : G.f9.carrier) (r : ℕ) (i j : Fin n)
    (t : ℝ) (ht : t ∈ Ioo a b)
    (K : Set (Qa ℝ (Fin n))) (hK : Qk K)
    (hKc : K ⊆ (extChartAt (𝓡 n) q).target) :
    Ql (fun k ↦ iteratedFDeriv ℝ r (fun y ↦
      G.f9.ahT q
        (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k))
        i j (t, y)))
      (iteratedFDeriv ℝ r (fun y ↦ G.f9.ahT q
        (fun s x v w ↦ G.f9.aGK (G.m4.w9 s) x v w) i j (t, y)))
      atTop K := by
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := ℝ) (fun _ : Fin r ↦
      ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin n)))
  let e := fun y : Qa ℝ (Fin n) ↦ (t, y)
  have he : Qp e := continuous_const.prodMk continuous_id
  have kL := G.j0e q r i j (e '' K)
    (hK.image he) (by rintro p ⟨y, hy, rfl⟩; exact ht)
    (by rintro p ⟨y, hy, rfl⟩; exact hKc hy)
  have bZF := (kL.comp e).mono (fun y hy ↦ mem_image_of_mem e hy)
  have aAt := P.uniformContinuous.comp_tendstoUniformlyOn bZF
  have hlim : EqOn (fun y ↦ P (iteratedFDeriv ℝ r
      (G.f9.ahT q
        (fun s x v w ↦ G.f9.aGK (G.m4.w9 s) x v w)
          i j) (t, y)))
      (iteratedFDeriv ℝ r (fun y ↦ G.f9.ahT q
        (fun s x v w ↦ G.f9.aGK (G.m4.w9 s) x v w)
          i j (t, y))) K := by
    intro y hy
    ext v
    exact (Poincare.Analysis.bPq _
      (G.m4.eyJ q i j (t, y) ht (hKc hy)) r v).symm
  have hc : Qg (extChartAt (𝓡 n) q).symm K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc
  obtain ⟨s, hs⟩ := G.aoZ (hK.image_of_continuousOn hc)
  apply (aAt.congr_right hlim).congr
  filter_upwards [eventually_ge_atTop s] with k hk y hy
  ext v
  exact (Poincare.Analysis.bPq _
    ((G.embedding k).j0f (G.ae9 k)
      q i j (t, y) ht ⟨hKc hy,
        G.auQ hk (hs (mem_image_of_mem _ hy))⟩) r v).symm
end PoincareMT.adL
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ahf
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qv M] [Jc M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qy M]
  {K : oz n M} {S : afq K}
theorem aoZ (G : ahf S)
    {A : Set G.limit.carrier.carrier}
    (hA : @IsCompact G.limit.carrier.carrier G.limit.carrier.topologicalSpace A) :
    ∃ j, A ⊆ G.exhaustion j := by
  let : Qc G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  exact hA.elim_directed_cover G.exhaustion G.ae9
    (by rw [G.aR6]; exact subset_univ _) hmono.directed_le
end PoincareMT.ahf
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space
namespace bY
theorem yGD
    {n : ℕ} (C : d5 n) (F : bY n C.carrier (Iic 0)) (p : C.carrier)
    {τ : ℝ} (hτ : τ ≤ 0) (hcomplete : C.aio (F.metric τ))
    (kq : ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 ≤ K ∧
      ∀ t ∈ Icc τ 0, ∀ x ∈ (F.metric 0).ball p A,
        (F.connection t).iQ x ≤ K) :
    C.aio (F.metric 0) := by
  let d₀ := (C.bck (F.metric τ)).toPseudoEMetricSpace
  let d₁ := (C.bck (F.metric 0)).toPseudoEMetricSpace
  change @CompleteSpace C.carrier d₁.toUniformSpace
  apply Poincare.ibk d₀ d₁ p hcomplete
  · change @Continuous C.carrier C.carrier C.topologicalSpace C.topologicalSpace id
    exact continuous_id
  · exact fun x => @Poincare.cOd C.carrier d₁
      (C.gwi (F.metric 0)) x p
  · intro R
    let r : ℝ := R + 1
    have hr : 0 < r := by dsimp only [r]; positivity
    obtain ⟨K, _, hK⟩ := kq (3 * r) (by positivity)
    let L : ℝ := (n : ℝ) ^ 3 * K
    let A : ℝ := Real.exp (L * |τ|)
    refine ⟨Real.toNNReal A, fun x y hx hy => ?_⟩
    have m5 : ∀ t ∈ Icc τ 0, ∀ z ∈ (F.metric 0).ball p (3 * r),
        ∀ v : C.tangent z,
          |(F.connection t).e4 z v v| ≤ L * (F.metric t).inner z v v := by
      intro t ht z hz v
      have hQ : 0 ≤ (F.metric t).inner z v v := by
        by_cases hv : v = 0
        · subst v; simp
        · exact ((F.metric t).pos z v hv).le
      have hnorm := (F.connection t).bxt z v
      have hdim : Module.finrank ℝ (Qb (𝓡 n) z) = n := finrank_euclideanSpace_fin
      simp only [Fintype.card_fin, hdim] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hK t ht z hz) (by positivity)) hQ)
    have hR : (R : ℝ≥0∞) < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_lt_ofReal_iff hr |>.mpr (by dsimp only [r]; linarith)
    have hmem (z : C.carrier) (hz : d₁.edist z p ≤ R) : z ∈ (F.metric 0).ball p r := by
      change d₁.edist p z < ENNReal.ofReal r
      rw [d₁.edist_comm]
      exact hz.trans_lt hR
    have hdist := F.er3 (convex_Icc τ 0)
      (fun _ ht => ht.2) p r L hr
      (show (0 : ℝ) ∈ Icc τ 0 from ⟨hτ, le_rfl⟩)
      (show τ ∈ Icc τ 0 from ⟨le_rfl, hτ⟩) m5 (hmem x hx) (hmem y hy)
    change (F.metric τ).edist x y ≤ ENNReal.ofReal A * (F.metric 0).edist x y
    simpa only [sub_zero] using hdist
end bY
namespace bcx
theorem yGB
    {n : ℕ} (L : d5.{0} n) (C : ℕ → d5.{0} n)
    (g : L.metric) (h : ∀ k, (C k).metric) (q : L.carrier) (p : ∀ k, (C k).carrier)
    (e : ∀ k, L.carrier → (C k).carrier)
    (hbase : ∀ᶠ k in atTop, e k q = p k)
    (hsmooth : ∀ A : Set L.carrier, Qk A → ∀ᶠ k in atTop,
      ∀ x ∈ A, Qr (𝓡 n) (𝓡 n) 1 (e k) x)
    (hbound : ∀ A : Set L.carrier, Qk A → ∀ᶠ k in atTop,
      ∀ x ∈ A, ∀ v : L.tangent x,
        (h k).cV (e k x) (mfderiv (𝓡 n) (𝓡 n) (e k) x v) ≤
          2 * g.cV x v)
    {r : ℝ} {x : L.carrier} (hx : x ∈ g.ball q r) :
    ∀ᶠ k in atTop, e k x ∈ (h k).ball (p k) (2 * r) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : L.carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : ∀ z : L.carrier, ENormSMulClass ℝ (Qb (𝓡 n) z) :=
    fun _ => inferInstance
  change Manifold.riemannianEDist (𝓡 n) q x < ENNReal.ofReal r at hx
  obtain ⟨γ, hγ0, hγ1, hγ, uj, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hx
      (zero_lt_one : (0 : ℝ) < 1)
  have hA : Qk (γ '' Icc (0 : ℝ) 1) := isCompact_Icc.image hγ.continuous
  filter_upwards [hbase, hsmooth _ hA, hbound _ hA] with k hk hs hb
  let η : ℝ → (C k).carrier := fun t => e k (γ t)
  have hη : Qf (𝓘(ℝ, ℝ)) (𝓡 n) 1 η (Icc 0 1) := by
    intro t ht
    exact ((hs _ (mem_image_of_mem γ ht)).comp t hγ.contMDiffAt).contMDiffWithinAt
  have hlen : (h k).pathELength η 0 1 ≤ ENNReal.ofReal 2 * g.pathELength γ 0 1 := by
    rw [RiemannianMetric.aUb,
      RiemannianMetric.aUb,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    have hchain : mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) η t 1 =
        mfderiv (𝓡 n) (𝓡 n) (e k) (γ t)
          (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) :=
      mfderiv_comp_apply t ((hs _ (mem_image_of_mem γ ht)).mdifferentiableAt (by simp))
        (hγ.mdifferentiable (by simp) t) (1 : ℝ)
    rw [hchain]
    exact (ENNReal.ofReal_le_ofReal (hb _ (mem_image_of_mem γ ht) _)).trans_eq
      (ENNReal.ofReal_mul (by norm_num))
  have hdist : (h k).edist (p k) (e k x) ≤ (h k).pathELength η 0 1 := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : (C k).carrier → Type _) :=
      ⟨(h k).toRiemannianMetric⟩
    exact Manifold.riemannianEDist_le_pathELength hη
      (by simpa only [η, hγ0] using hk) (by simp only [η, hγ1]) zero_le_one
  change (h k).edist (p k) (e k x) < ENNReal.ofReal (2 * r)
  calc
    _ ≤ ENNReal.ofReal 2 * g.pathELength γ 0 1 := hdist.trans hlen
    _ < ENNReal.ofReal 2 * ENNReal.ofReal r :=
      (ENNReal.mul_lt_mul_right (by norm_num : ENNReal.ofReal (2 : ℝ) ≠ 0)
        ENNReal.ofReal_ne_top) uj
    _ = ENNReal.ofReal (2 * r) := (ENNReal.ofReal_mul (by norm_num)).symm
end bcx
namespace cck
attribute [local instance] d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
local instance afoy (D : d5 3) : Qy D.carrier :=
  connectedSpace_iff_univ.mpr D.connected
theorem yGC
    (C : ℕ → d5.{0} 3) (K : ∀ k, oz 3 (C k).carrier)
    (p : ∀ k, (C k).carrier)
    (L : d5.{0} 3) (F : bY 3 L.carrier (Iic 0)) (q : L.carrier)
    (σ : ℕ → ℕ) (e : ∀ k, L.carrier → (C (σ k)).carrier)
    (hsource : ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 ≤ B ∧
      ∀ k t, t ≤ 0 → ∀ x ∈ ((K k).flow.metric 0).ball (p k) A,
        |((K k).flow.connection t).iQ x| ≤ B)
    (hball : ∀ A : ℝ, 0 < A → ∀ x ∈ (F.metric 0).ball q A,
      ∀ᶠ k in atTop, e k x ∈ ((K (σ k)).flow.metric 0).ball (p (σ k)) (2 * A))
    (djy : ∀ t : ℝ, t ≤ 0 → ∀ x : L.carrier,
      Tendsto (fun k => ((K (σ k)).flow.connection t).iQ (e k x))
        atTop (𝓝 ((F.connection t).iQ x))) :
    ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t : ℝ, t ≤ 0 → ∀ x ∈ (F.metric 0).ball q A,
        (F.connection t).iQ x ≤ B := by
  intro A hA
  obtain ⟨B, hB, hbound⟩ := hsource (2 * A) (by positivity)
  refine ⟨B, hB, fun t ht x hx => ?_⟩
  apply le_of_tendsto (djy t ht x)
  filter_upwards [hball A hA x hx] with k hk
  exact (le_abs_self _).trans (hbound (σ k) t ht (e k x) hk)
end cck
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem yNl
    (axL : bvE.{u}) (n m : ℕ) (B T A R : ℝ)
    (hT : 0 < T) (hA : 0 < A) (hAR : A < R) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (M : Type u) [Qc M]
        [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
        [T2Space M] [SecondCountableTopology M],
      ∀ (g : RiemannianMetric n M) (p : M) (U : TopologicalSpace.Opens M),
        (U : Set M) = g.ball p R →
      ∀ (G : bY n U (Icc (-T) 0)),
        (∀ (x : U) (v w : Qb (𝓡 n) x),
          (G.metric 0).inner x v w = g.inner x.val
            (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
            (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w)) →
        (∀ s ∈ Icc (-T) 0, ∀ y : U, (G.connection s).iQ y ≤ B) →
        Qk (closure (g.ball p ((A + R) / 2))) →
        ∀ s ∈ Icc (-(T / 2)) 0, ∀ x : U, x.val ∈ g.ball p A →
          (G.connection s).aah m x ≤ D := by
  let r : ℝ := (R - A) / (2 * Real.exp ((n : ℝ) ^ 3 * max B 1 * T))
  have hr : 0 < r := div_pos (sub_pos.mpr hAR) (by positivity)
  obtain ⟨D, hD, hbound⟩ :=
    j0L
      axL n m B T r (T / 2) hT hr (half_pos hT)
  refine ⟨D, hD, ?_⟩
  intro M _ _ _ _ _ g p U hU G d7 kq hcompact
  let V : Set U := (Subtype.val : U → M) ⁻¹' g.ball p A
  have d8R (x : U) (hx : x ∈ V) :
      Qk (closure ((G.metric (-T)).ball x r)) :=
    mf3 g p U hT hA hAR hU
      G d7 kq hcompact x hx
  intro s hs x hx
  exact hbound U G V d8R kq s
    ⟨by linarith [hs.1], hs.2⟩ x hx
end PoincareMT.M30
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem yNm
    (axL : bvE.{u}) (n m : ℕ)
    (B T tau A R : ℝ) (kB : 0 < tau) (b5j : tau < T)
    (hA : 0 < A) (hAR : A < R) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (M : Type u) [Qc M]
        [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
        [T2Space M] [SecondCountableTopology M],
      ∀ (g : RiemannianMetric n M) (p : M) (U : TopologicalSpace.Opens M),
        (U : Set M) = g.ball p R →
      ∀ (G : bY n U (Icc (-T) 0)),
        (∀ (x : U) (v w : Qb (𝓡 n) x),
          (G.metric 0).inner x v w = g.inner x.val
            (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
            (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w)) →
        (∀ s ∈ Icc (-T) 0, ∀ y : U, (G.connection s).iQ y ≤ B) →
        Qk (closure (g.ball p ((A + R) / 2))) →
        ∀ s ∈ Icc (-tau) 0, ∀ x : U, x.val ∈ g.ball p A →
          (G.connection s).aah m x ≤ D := by
  have hT : 0 < T := kB.trans b5j
  let r : ℝ := (R - A) / (2 * Real.exp ((n : ℝ) ^ 3 * max B 1 * T))
  have hr : 0 < r := div_pos (sub_pos.mpr hAR) (by positivity)
  obtain ⟨D, hD, hbound⟩ :=
    j0L
      axL n m B T r (T - tau) hT hr (sub_pos.mpr b5j)
  refine ⟨D, hD, ?_⟩
  intro M _ _ _ _ _ g p U hU G d7 kq hcompact
  let V : Set U := (Subtype.val : U → M) ⁻¹' g.ball p A
  have d8R (x : U) (hx : x ∈ V) :
      Qk (closure ((G.metric (-T)).ball x r)) :=
    mf3 g p U hT hA hAR hU
      G d7 kq hcompact x hx
  intro s hs x hx
  exact hbound U G V d8R kq s ⟨by linarith [hs.1], hs.2⟩ x hx
end PoincareMT.M30
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.M30.bep
theorem yLK
    {n : ℕ} {M : ℕ → Type u} [∀ k, Qc (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qe (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k} {A : ℝ}
    (G : bep g p A) {R : ℝ} (hR : 0 < R)
    (fq : letI := G.f9.topologicalSpace
      ∃ l : ℕ, ∀ᶠ j in atTop, ∀ q ∈ frontier (G.exhaustion l),
        ENNReal.ofReal R ≤ (g (G.subsequence j)).edist
          (p (G.subsequence j)) (G.embedding j q)) :
    ∃ l : ℕ, ∀ᶠ j in atTop,
      (g (G.subsequence j)).ball (p (G.subsequence j)) R ⊆
        G.embedding j '' G.exhaustion l := by
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun i => subset_closure.trans (G.bkG i))
  obtain ⟨l, fq⟩ := fq
  refine ⟨l, ?_⟩
  filter_upwards [fq, eventually_ge_atTop (l + 1)] with j hj hlj
  have adr : closure (G.exhaustion l) ⊆ G.exhaustion j :=
    (G.bkG l).trans (hmono hlj)
  let f := G.embedding j
  have himage : f '' G.exhaustion l =
      (fun x : G.exhaustion j => f x) ''
        ((Subtype.val : G.exhaustion j → G.f9.carrier) ⁻¹' G.exhaustion l) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x, adr (subset_closure hx)⟩, hx, hxy⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x.val, hx, hxy⟩
  have hopen : IsOpen (f '' G.exhaustion l) := by
    rw [himage]
    exact (G.bCJ j).isOpenMap _
      ((G.ae9 l).preimage continuous_subtype_val)
  have afe : Qg f (closure (G.exhaustion l)) := by
    intro x hx
    exact (G.aRj j ⟨x, adr hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  have hclosed : IsClosed (f '' closure (G.exhaustion l)) :=
    ((G.aWt l).image_of_continuousOn afe).isClosed
  have hclosure : closure (f '' G.exhaustion l) ⊆ f '' closure (G.exhaustion l) :=
    closure_minimal (image_mono subset_closure) hclosed
  apply IsPreconnected.subset_of_closure_inter_subset
    ((g (G.subsequence j)).isPreconnected_ball (p (G.subsequence j)) R) hopen
  · refine ⟨p (G.subsequence j), ?_, G.base, G.a1H l,
      G.ay7 j⟩
    change (g (G.subsequence j)).edist (p (G.subsequence j)) (p (G.subsequence j)) <
      ENNReal.ofReal R
    have hself : (g (G.subsequence j)).edist
        (p (G.subsequence j)) (p (G.subsequence j)) = 0 := by
      let : Bundle.RiemannianBundle
          (Qb (𝓡 n) : M (G.subsequence j) → Type _) :=
        ⟨(g (G.subsequence j)).toRiemannianMetric⟩
      exact Manifold.riemannianEDist_self
    rw [hself]
    exact ENNReal.ofReal_pos.mpr hR
  · rintro y ⟨a3k, azk⟩
    obtain ⟨x, hx, rfl⟩ := hclosure a3k
    have hxV : x ∈ G.exhaustion l := by
      by_contra hxV
      have cW : x ∈ frontier (G.exhaustion l) := by
        rw [frontier, (G.ae9 l).interior_eq]
        exact ⟨hx, hxV⟩
      exact (not_lt_of_ge (hj x cW)) azk
    exact mem_image_of_mem f hxV
end PoincareMT.M30.bep
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space
theorem p70
    {n : ℕ} (C : d5.{u} n) {J : Set ℝ}
    (F : bY n C.carrier J) (p : C.carrier)
    {a : ℝ} (ha : a ≤ 0) (abC : Icc a 0 ⊆ J)
    (hcomplete : C.aio (F.metric a))
    (kq : ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 ≤ K ∧
      ∀ t ∈ Icc a 0, ∀ x ∈ (F.metric 0).ball p A,
        (F.connection t).iQ x ≤ K) :
    C.aio (F.metric 0) := by
  let d₀ := (C.bck (F.metric a)).toPseudoEMetricSpace
  let d₁ := (C.bck (F.metric 0)).toPseudoEMetricSpace
  change @CompleteSpace C.carrier d₁.toUniformSpace
  apply Poincare.ibk d₀ d₁ p hcomplete
  · change @Continuous C.carrier C.carrier C.topologicalSpace C.topologicalSpace id
    exact continuous_id
  · exact fun x => @Poincare.cOd C.carrier d₁
      (C.gwi (F.metric 0)) x p
  · intro R
    let r : ℝ := R + 1
    have hr : 0 < r := by dsimp only [r]; positivity
    obtain ⟨K, _, hK⟩ := kq (3 * r) (by positivity)
    let L : ℝ := (n : ℝ) ^ 3 * K
    let E : ℝ := Real.exp (L * |a|)
    refine ⟨Real.toNNReal E, fun x y hx hy => ?_⟩
    have m5 : ∀ t ∈ Icc a 0, ∀ z ∈ (F.metric 0).ball p (3 * r),
        ∀ v : C.tangent z,
          |(F.connection t).e4 z v v| ≤ L * (F.metric t).inner z v v := by
      intro t ht z hz v
      have hQ : 0 ≤ (F.metric t).inner z v v := by
        by_cases hv : v = 0
        · subst v; simp
        · exact ((F.metric t).pos z v hv).le
      have hnorm := (F.connection t).bxt z v
      have hdim : Module.finrank ℝ (Qb (𝓡 n) z) = n :=
        finrank_euclideanSpace_fin
      simp only [Fintype.card_fin, hdim] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hK t ht z hz) (by positivity)) hQ)
    have hR : (R : ℝ≥0∞) < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_lt_ofReal_iff hr |>.mpr (by dsimp only [r]; linarith)
    have hmem (z : C.carrier) (hz : d₁.edist z p ≤ R) :
        z ∈ (F.metric 0).ball p r := by
      change d₁.edist p z < ENNReal.ofReal r
      rw [d₁.edist_comm]
      exact hz.trans_lt hR
    have hdist := F.er3 (convex_Icc a 0)
      abC p r L hr
      (show (0 : ℝ) ∈ Icc a 0 from ⟨ha, le_rfl⟩)
      (show a ∈ Icc a 0 from ⟨le_rfl, ha⟩) m5 (hmem x hx) (hmem y hy)
    change (F.metric a).edist x y ≤ ENNReal.ofReal E * (F.metric 0).edist x y
    simpa only [sub_zero] using hdist
end PoincareMT.M30
end
section
universe u
namespace PoincareMT
structure iyl : Prop where
  constants : ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
    ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
      ∀ C : ℝ, 0 < C →
        ∀ (S : aew.{u}),
          fYP S epsilon C →
            bDu S
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
noncomputable def irA
    (S : aew.{u}) (k : ℕ)
    (x : ((S.flow k).slice (S.base k).1).carrier) (mu : ℝ) : ℝ :=
  mu * S.scale k /
    max (S.scale k) ((S.flow k).scalar ⟨(S.base k).1, x⟩)
structure flG
    (F : uO.{u}) (p : F.point)
    (scale duration : ℝ) where
  dEo : Set ℝ
  jO7 : 0 ∈ dEo
  lM4 : dEo.OrdConnected
  embedding : abI F (F.slice p.1) p.1 scale
    dEo ({p.2} : Set (F.slice p.1).carrier)
  aL2 :
    embedding.aaF 0 jO7 p.2 = p
  irj :
    Set.Icc (-duration) 0 ⊆ dEo
  maximal : ∀ (I' : Set ℝ)
    (_e' : abI F (F.slice p.1) p.1 scale I'
      ({p.2} : Set (F.slice p.1).carrier)),
    I'.OrdConnected →
    ∀ hI : dEo ⊆ I',
      (∀ s (hs : s ∈ dEo),
        _e'.aaF s (hI hs) p.2 = embedding.aaF s hs p.2) →
      I' = dEo
def irz
    (S : aew.{u}) (mu : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in Filter.atTop,
    ∀ x ∈ S.aj2 k A,
      Nonempty (flG
        (S.flow k) ⟨(S.base k).1, x⟩ (S.scale k)
        (irA S k x mu))
structure bAW
    (S : aew.{u})
    (k : ℕ) (A T kappa r₀ : ℝ) where
  embedding : abI (S.flow k)
    ((S.flow k).slice (S.base k).1) (S.base k).1 (S.scale k)
    (Set.Ioc (-T) 0) (S.aj2 k A)
  aL2 : ∀ h₀, ∀ x ∈ S.aj2 k A,
    embedding.aaF 0 h₀ x =
      (⟨(S.base k).1, x⟩ : (S.flow k).point)
  asd : ∀ s hs, ∀ x ∈ S.aj2 k A,
    chx
      (S.flow k) (embedding.aaF s hs x) kappa r₀
structure bf6
    (S : aew.{u})
    (epsilon C kappa r₀ mu : ℝ) where
  epsilon_pos : 0 < epsilon
  C_pos : 0 < C
  aqS : 0 < kappa
  radius_pos : 0 < r₀
  branch : ∀ k, da2 (S.flow k)
  canonical : ∀ k, c0I
    (S.flow k) epsilon C (S.base k).1 (S.base k).2
  awW : ℝ
  bGd : 0 < awW
  lM6_bound : ∀ k t, t ∈ (S.flow k).interval → t ≤ (S.base k).1 →
    ∀ x : ((S.flow k).slice t).carrier,
      4 * S.scale k ≤ ((S.flow k).connection t).aF x →
      ∀ v : Qb (𝓡 3) x, ((S.flow k).metric t).inner x v v = 1 →
        |mvfderiv (𝓡 3) ((S.flow k).connection t).aF x v| ≤
          awW * ((S.flow k).connection t).aF x ^ (3 / 2 : ℝ)
  dp1 : ∀ k b t,
    t ∈ ((S.flow k).box b).interval → t ≤ (S.base k).1 →
    ∀ x : ((S.flow k).box b).carrier.carrier,
      4 * S.scale k ≤ (((S.flow k).box b).flow.connection t).aF x →
      ∃ d : ℝ, HasDerivWithinAt
        (fun s : ℝ => (((S.flow k).box b).flow.connection s).aF x) d
        ((S.flow k).box b).interval t ∧
          |d| ≤ awW *
            (((S.flow k).box b).flow.connection t).aF x ^ 2
  bXL : bT0 S
  asd_at_zero : ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in Filter.atTop,
    ∀ x ∈ S.aj2 k A,
      chx
        (S.flow k) ⟨(S.base k).1, x⟩ kappa r₀
  cJD : 0 < mu
  eTU : irz S mu
structure cS5
    (S : aew.{u})
    (epsilon C kappa r₀ mu : ℝ) (T₀ : ℝ≥0∞)
    extends bf6 S epsilon C kappa r₀ mu where
  cSP : 0 < T₀
  aHW : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < T₀ →
    ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in Filter.atTop,
      Nonempty (bAW S k A T kappa r₀)
structure ddw
    (S : aew.{u}) (T₀ : ℝ≥0∞) where
  cSP : 0 < T₀
  bXL : bT0 S
  lW6 : ∃ rho v : ℝ, 0 < rho ∧ 0 < v ∧
    ∀ᶠ k : ℕ in Filter.atTop,
      ENNReal.ofReal (v / (Real.sqrt (S.scale k)) ^ 3) ≤
        m7 ((S.flow k).metric (S.base k).1)
          (S.aj2 k rho)
  cylinders : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < T₀ →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta →
      ∀ᶠ k : ℕ in Filter.atTop,
        Nonempty (aJN S k A T B eta)
def gLq
    {J : Set ℝ} (L : akC.{u} J) (kappa r₀ : ℝ) : Prop :=
  let C := L.carrier
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qv C.carrier := C.measurableSpace
  letI : Jc C.carrier := C.borelSpace
  letI : Qd (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 3) ∞ C.carrier := C.isManifold
  letI : T3Space C.carrier := C.t3Space
  ∀ t ∈ J, ∀ p : C.carrier, ∀ r : ℝ, 0 < r → r ≤ r₀ →
    Set.Ioc (t - r ^ 2) t ⊆ J →
    (∀ s ∈ Set.Ioc (t - r ^ 2) t, ∀ q ∈ (L.flow.metric t).ball p r,
      |(L.flow.connection s).iQ q| ≤ r⁻¹ ^ 2) →
    ENNReal.ofReal (kappa * r ^ 3) ≤
      m7 (L.flow.metric t) ((L.flow.metric t).ball p r)
structure cS4
    (L : akC (acV ⊤)) (kappa : ℝ) where
  certificate : bPZ L kappa
  domain_eq : acV ⊤ = Set.Iic 0
  a9U :
    let C := L.carrier
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qv C.carrier := C.measurableSpace
    letI : Jc C.carrier := C.borelSpace
    letI : Qd (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
    letI : Qe (𝓡 3) ∞ C.carrier := C.isManifold
    letI : T2Space C.carrier := C.t2Space
    letI : T3Space C.carrier := C.t3Space
    letI : SecondCountableTopology C.carrier := C.abd
    letI : Qy C.carrier := L.connectedSpace
    ∀ t : ℝ, t ≤ 0 →
      HEq (certificate.solution.flow.connection t)
        (L.flow.connection t)
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qv M] [Jc M]
  [T3Space M] {g : RiemannianMetric 3 M}
theorem wej (A : nJ g) {f : ℕ → M → ℝ}
    (hconv : Ql f A.connection.aF atTop A.carrier) :
    Tendsto (fun k => sSup (range (fun x : A.carrier => f k x))) atTop
      (𝓝 (aem g A.connection A.carrier)) := by
  obtain ⟨p, hp⟩ := A.aA1
  have hp' := A.aWy hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv (ε / 2) (by positivity)] with k hk
  have lZ (x : M) (hx : x ∈ A.carrier) :
      |f k x - A.connection.aF x| < ε / 2 := by
    simpa only [Real.dist_eq, abs_sub_comm] using hk x hx
  have hbounded : BddAbove (range (fun x : A.carrier => f k x)) := by
    refine ⟨aem g A.connection A.carrier + ε / 2, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx := (abs_lt.mp (lZ x x.property)).2
    have hs := A.fke x.property
    linarith
  have j4 : sSup (range (fun x : A.carrier => f k x)) ≤
      aem g A.connection A.carrier + ε / 2 := by
    let S : Set ℝ := range (fun x : A.carrier => f k x)
    have hS : S.Nonempty := ⟨f k p, ⟨⟨p, hp'⟩, rfl⟩⟩
    change sSup S ≤ _
    refine csSup_le hS ?_
    rintro _ ⟨x, rfl⟩
    have hx := (abs_lt.mp (lZ x x.property)).2
    have hs := A.fke x.property
    linarith
  have jG : aem g A.connection A.carrier ≤
      sSup (range (fun x : A.carrier => f k x)) + ε / 2 := by
    unfold aem
    refine csSup_le ⟨A.connection.aF p, ⟨⟨p, hp'⟩, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    have hx := (abs_lt.mp (lZ x x.property)).1
    have hs := le_csSup hbounded (mem_range_self x)
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
noncomputable def c16 (B : ℝ) : ℝ :=
  2 * B / B ^ (-1 / 2 : ℝ) + 1
namespace nJ
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qv M] [Jc M]
  [T3Space M] [Qy M]
  {g : RiemannianMetric 3 M}
theorem weh (A B : nJ g)
    (hcover : A.carrier ∪ B.carrier = univ) :
    (A.carrier ∩ B.carrier).Nonempty := by
  obtain ⟨a, ha⟩ := A.aA1
  obtain ⟨b, hb⟩ := B.aA1
  obtain ⟨z, _, hz⟩ := isPreconnected_univ A.carrier B.carrier
    A.rO B.rO (by rw [hcover])
    ⟨a, mem_univ a, A.aWy ha⟩
    ⟨b, mem_univ b, B.aWy hb⟩
  exact ⟨z, hz⟩
omit [Qy M] in
theorem pek (A : nJ g) (D : aO g)
    {B : ℝ} (hB : 0 < B) (hconstant : A.aan ≤ B)
    {x z : M} (hx : x ∈ A.carrier) (hz : z ∈ A.carrier) :
    D.aF z ^ (-1 / 2 : ℝ) ≤
      D.aF x ^ (-1 / 2 : ℝ) / B ^ (-1 / 2 : ℝ) := by
  have hscalar : D.aF x ≤ B * D.aF z := by
    rw [← A.connection.aMm D x,
      ← A.connection.aMm D z]
    exact (A.cSp hz hx).le.trans
      (mul_le_mul_of_nonneg_right hconstant (A.ahx z hz).le)
  have hxpos : 0 < D.aF x := by
    rw [← A.connection.aMm D x]
    exact A.ahx x hx
  have hzpos : 0 < D.aF z := by
    rw [← A.connection.aMm D z]
    exact A.ahx z hz
  have hpow := Real.rpow_le_rpow_of_nonpos hxpos hscalar
    (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  rw [Real.mul_rpow hB.le hzpos.le] at hpow
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hB _)).mpr
  simpa only [mul_comm] using hpow
theorem lEC (A B : nJ g)
    (D : aO g) {C : ℝ} (hC : 0 < C)
    (hA : A.aan ≤ C) (hB : B.aan ≤ C)
    (hcover : A.carrier ∪ B.carrier = univ) (x : M) :
    au4 g univ <
      c16 C * D.aF x ^ (-1 / 2 : ℝ) := by
  obtain ⟨z, hzA, hzB⟩ := A.weh B hcover
  have hmem (y : M) : y ∈ A.carrier ∨ y ∈ B.carrier := by
    change y ∈ A.carrier ∪ B.carrier
    rw [hcover]
    exact mem_univ y
  have hdist (y : M) : (g.edist z y).toReal <
      C * D.aF z ^ (-1 / 2 : ℝ) := by
    rcases hmem y with hy | hy
    · rw [← A.connection.aMm D z]
      exact ENNReal.toReal_lt_of_lt_ofReal (A.jK5 hA hzA hy)
    · rw [← B.connection.aMm D z]
      exact ENNReal.toReal_lt_of_lt_ofReal (B.jK5 hB hzB hy)
  have hdiam : au4 g univ ≤
      2 * C * D.aF z ^ (-1 / 2 : ℝ) := by
    apply csSup_le
    · exact ⟨(g.edist x x).toReal, ⟨(⟨x, mem_univ x⟩, ⟨x, mem_univ x⟩), rfl⟩⟩
    · rintro _ ⟨⟨p, q⟩, rfl⟩
      have adp := g.toReal_edist_triangle (p : M) z (q : M)
      have hcomm : g.edist (p : M) z = g.edist z p := by
        let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
          ⟨g.toRiemannianMetric⟩
        exact Manifold.riemannianEDist_comm
      rw [hcomm] at adp
      have hp := hdist p
      have hq := hdist q
      dsimp at adp hp hq ⊢
      linarith
  have jg : D.aF z ^ (-1 / 2 : ℝ) ≤
      D.aF x ^ (-1 / 2 : ℝ) / C ^ (-1 / 2 : ℝ) := by
    rcases hmem x with hx | hx
    · exact A.pek D hC hA hx hzA
    · exact B.pek D hC hB hx hzB
  have hxpos : 0 < D.aF x := by
    rcases hmem x with hx | hx
    · rw [← A.connection.aMm D x]
      exact A.ahx x hx
    · rw [← B.connection.aMm D x]
      exact B.ahx x hx
  have abK := mul_le_mul_of_nonneg_left jg (by positivity : 0 ≤ 2 * C)
  apply (hdiam.trans abK).trans_lt
  unfold c16
  have hpos := Real.rpow_pos_of_pos hxpos (-1 / 2 : ℝ)
  nlinarith [show 2 * C * (D.aF x ^ (-1 / 2 : ℝ) /
      C ^ (-1 / 2 : ℝ)) = (2 * C / C ^ (-1 / 2 : ℝ)) *
      D.aF x ^ (-1 / 2 : ℝ) by ring]
end nJ
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qv M] [Jc M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qy M]
def aRm
    (_K : oz 3 M) : Prop :=
  ¬ ∃ f : aSh × Set.Ioo (-1 : ℝ) 1 → M,
    Topology.IsOpenEmbedding f
structure lB9 (K : oz 3 M) (t epsilon : ℝ)
    extends v5V K t epsilon where
  iG_epsilon : iG.epsilon = epsilon
  aCZ_univ : iG.carrier = Set.univ
structure do6 (K : oz 3 M)
    (t epsilon C : ℝ) extends v5R K t epsilon C where
  iG_epsilon : iG.epsilon = epsilon
  fjL : ∀ x ∈ iG.carrier, ∃ N : amh K t epsilon,
    N.center = x
  lCl : cap.cap.connection = K.flow.connection t
  aCZ_univ : carrier = Set.univ
structure dcm (K : oz 3 M)
    (t epsilon C : ℝ) extends v5U K t epsilon C where
  iG_epsilon : iG.epsilon = epsilon
  fjL : ∀ x ∈ iG.carrier, ∃ N : amh K t epsilon,
    N.center = x
  o9N : as9.cap.connection = K.flow.connection t
  o9O : azi.cap.connection = K.flow.connection t
  aCZ_univ : carrier = Set.univ
inductive fjJ
    (K : oz 3 M) (epsilon C : ℝ) : Prop where
  | iG (certificate : lB9 K 0 epsilon)
  | capped (certificate : do6 K 0 epsilon C)
inductive v5Y
    (K : oz 3 M) (epsilon C : ℝ) : Prop where
  | round (ae4w :
      aC7 (K.flow.metric 0)
        (K.flow.connection 0))
      (quotient : o9L K)
  | o9P (certificate : lCk K C)
  | eR0 (iG : dcm K 0 epsilon C)
structure lCd
    (K : oz 3 M) (epsilon C : ℝ) where
  epsilon_pos : 0 < epsilon
  an2 : 0 < C
  jJJ : Nonempty (v5Y K epsilon C)
end PoincareMT
end
section
open Set
open scoped Manifold
namespace PoincareMT.aFe
attribute [local instance] d5.topologicalSpace
variable {kappa : ℝ} {S : ami kappa}
theorem auQ (G : aFe S) :
    Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
theorem aoZ₉₉ (G : aFe S)
    {K : Set G.limit.carrier.carrier} (hK : Qk K) :
    ∃ j, K ⊆ G.exhaustion j := by
  exact hK.elim_directed_cover G.exhaustion G.ae9
    (by rw [G.aR6]; exact subset_univ _) G.auQ.directed_le
end PoincareMT.aFe
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem piF
    {n : ℕ} (C : d5 n) {T K : ℝ} (hT : 0 < T)
    (F : bY n C.carrier (Iio T)) (p : C.carrier)
    (hcomplete : C.aio (F.metric 0)) (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Iio T, ∀ x, (F.connection t).iQ x ≤ K) :
    ∀ t ∈ Iio T, C.aio (F.metric t) := by
  intro t ht
  let a := min t 0 - 1
  have ha : a < 0 := by dsimp [a]; linarith [min_le_right t 0]
  have hat : a < t := by dsimp [a]; linarith [min_le_left t 0]
  let B := C.beo F p (fun _ hs => hs.2 : Ioo a T ⊆ Iio T) (ha.trans hT)
  exact B.jyC ⟨ha, hT⟩ hcomplete
    (fun _ _ => ⟨K, hK, fun _ _ s hs x _ => hbound s hs.2 x⟩) t ⟨hat, ht⟩
end PoincareMT.bY
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
namespace RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
set_option backward.isDefEq.respectTransparency false in
private theorem idP
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (f : Qa ℝ (Fin n) → M)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {p : Qa ℝ (Fin n)} (hp : p ∈ U)
    (hf : ∀ x ∈ U, Qr (𝓡 n) (𝓡 n) ∞ f x)
    (hi : ∀ x ∈ U, Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    ∃ (g' : RiemannianMetric n (Qa ℝ (Fin n)))
      (_D : aO g') (V : Set (Qa ℝ (Fin n))),
      IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
        ∀ x ∈ V, g'.jd x = g.c7 f x := by
  apply aIZ hU hp (g.c7 f)
  · intro x hx
    exact (g.aii (hf x hx)).contDiffWithinAt
  · intro x hx v w
    exact g.symm (f x) _ _
  · intro x hx v hv
    apply g.pos (f x)
    intro hzero
    apply hv
    apply hi x hx
    rw [map_zero]
    convert! hzero using 1
end RiemannianMetric
namespace d5
theorem bXw
    {n : ℕ} (C : d5 n) (q : C.carrier)
    (B : ∀ _t : ℝ, ∀ x : C.carrier, C.tangent x → C.tangent x → ℝ)
    (t : ℝ) (p : Qa ℝ (Fin n))
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (h : ∀ᶠ x in 𝓝 p, ∀ a b : Fin n,
      g.jd x (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) = C.ahT q B a b (t, x))
    (r : ℕ) (a b : Fin n) :
    iteratedFDeriv ℝ r (fun x => g.inner x (EuclideanSpace.basisFun (Fin n) ℝ a)
      (EuclideanSpace.basisFun (Fin n) ℝ b)) p =
    iteratedFDeriv ℝ r (fun x => C.ahT q B a b (t, x)) p := by
  have heq : (fun x => g.inner x (EuclideanSpace.basisFun (Fin n) ℝ a)
      (EuclideanSpace.basisFun (Fin n) ℝ b)) =ᶠ[𝓝 p]
      (fun x => C.ahT q B a b (t, x)) := by
    filter_upwards [h] with x hx
    exact hx a b
  exact (heq.iteratedFDeriv ℝ r).self_of_nhds
theorem bDa {n : ℕ} (C : d5 n)
    (g : C.metric) (q : C.carrier) (t : ℝ) (p : Qa ℝ (Fin n))
    (hp :
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      p ∈ (extChartAt (𝓡 n) q).target) :
    ∃ (g' : RiemannianMetric n (Qa ℝ (Fin n)))
      (_D : aO g') (V : Set (Qa ℝ (Fin n))),
      IsOpen V ∧ p ∈ V ∧
        (letI : Qc C.carrier := C.topologicalSpace
         letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
         V ⊆ (extChartAt (𝓡 n) q).target) ∧
        ∀ x ∈ V, ∀ a b : Fin n,
          g'.jd x (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ b) =
          C.ahT q (fun _ y v w => C.aGK g y v w) a b (t, x) := by
  let : Qc C.carrier := C.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  let c := extChartAt (𝓡 n) q
  obtain ⟨g', D, V, hVo, hpV, hV, heq⟩ := g.idP c.symm
    (isOpen_extChartAt_target q) hp
    (fun x hx => (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx).contMDiffAt
      (extChartAt_target_mem_nhds' hx))
    (fun x hx => by
      have h : (mfderiv (𝓡 n) (𝓡 n) c.symm x).IsInvertible := by
        simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
          isInvertible_mfderivWithin_extChartAt_symm hx
      exact h.injective)
  refine ⟨g', D, V, hVo, hpV, hV, ?_⟩
  intro x hx a b
  rw [heq x hx]
  rfl
end d5
namespace aNa
theorem bDa
    {n : ℕ} {T' T : ℝ} {C D : d5 n}
    {F : anZ n T' T C} {G : anZ n T' T D} {U : Set C.carrier}
    (e : aNa F G (Ioo T' T ×ˢ U))
    (hU : @IsOpen C.carrier C.topologicalSpace U)
    (q : C.carrier) (p : ℝ × Qa ℝ (Fin n))
    (ht : p.1 ∈ Ioo T' T)
    (hp :
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      p.2 ∈ (extChartAt (𝓡 n) q).target ∧ (extChartAt (𝓡 n) q).symm p.2 ∈ U) :
    ∃ (g : RiemannianMetric n (Qa ℝ (Fin n)))
      (_D : aO g) (V : Set (Qa ℝ (Fin n))),
      IsOpen V ∧ p.2 ∈ V ∧
        (letI : Qc C.carrier := C.topologicalSpace
         letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
         V ⊆ (extChartAt (𝓡 n) q).target ∩ (extChartAt (𝓡 n) q).symm ⁻¹' U) ∧
        ∀ x ∈ V, ∀ a b : Fin n,
          g.jd x (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ b) =
          C.ahT q (aL1 F G e) a b (p.1, x) := by
  let : Qc C.carrier := C.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  let : Qc D.carrier := D.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
  let : Qe (𝓡 n) ∞ D.carrier := D.isManifold
  let c := extChartAt (𝓡 n) q
  let f : C.carrier → D.carrier := fun y => (e.toFun (p.1, y)).2
  let W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) hU
  have hc (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      Qr (𝓡 n) (𝓡 n) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx.1).contMDiffAt
      (extChartAt_target_mem_nhds' hx.1)
  have hf (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      Qr (𝓡 n) (𝓡 n) ∞ f (c.symm x) :=
    e.aVQ hU ht hx.2
  have hderiv (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x =
        (mfderiv (𝓡 n) (𝓡 n) f (c.symm x)).comp
          (mfderiv (𝓡 n) (𝓡 n) c.symm x) :=
    mfderiv_comp x ((hf x hx).mdifferentiableAt (by simp))
      ((hc x hx).mdifferentiableAt (by simp))
  obtain ⟨g, Dg, V, hVo, hpV, hV, heq⟩ :=
    (G.w9 p.1).idP (f ∘ c.symm) hW hp
      (fun x hx => (hf x hx).comp x (hc x hx))
      (fun x hx => by
        rw [hderiv x hx]
        have hi : (mfderiv (𝓡 n) (𝓡 n) c.symm x).IsInvertible := by
          simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
            isInvertible_mfderivWithin_extChartAt_symm hx.1
        exact (e.f0Z hU ht hx.2).comp hi.injective)
  refine ⟨g, Dg, V, hVo, hpV, hV, ?_⟩
  intro x hx a b
  rw [heq x hx]
  change (G.w9 p.1).inner (f (c.symm x))
    (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin n) ℝ a))
    (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin n) ℝ b)) = _
  rw [hderiv x (hV hx)]
  rfl
end aNa
namespace adL
theorem jLA
    {n : ℕ} {T' T : ℝ} {S : auw n T' T}
    (G : adL S)
    (q : G.f9.carrier) (p : ℝ × Qa ℝ (Fin n))
    (ht : p.1 ∈ Ioo T' T)
    (hp :
      letI : Qc G.f9.carrier := G.f9.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) G.f9.carrier :=
        G.f9.chartedSpace
      p.2 ∈ (extChartAt (𝓡 n) q).target) :
    ∀ᶠ k : ℕ in atTop,
      ∃ (g : RiemannianMetric n (Qa ℝ (Fin n)))
        (_D : aO g) (V : Set (Qa ℝ (Fin n))),
        IsOpen V ∧ p.2 ∈ V ∧
          ∀ x ∈ V, ∀ a b : Fin n,
            g.jd x (EuclideanSpace.basisFun (Fin n) ℝ a)
              (EuclideanSpace.basisFun (Fin n) ℝ b) =
            G.f9.ahT q
              (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k))
              a b (p.1, x) := by
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : Qe (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  obtain ⟨j, hj⟩ := G.aoZ
    (isCompact_singleton (x := (extChartAt (𝓡 n) q).symm p.2))
  filter_upwards [eventually_ge_atTop j] with k hk
  obtain ⟨g, D, V, hVo, hpV, _, heq⟩ :=
    (G.embedding k).bDa (G.ae9 k)
      q p ht ⟨hp, G.auQ hk (hj (mem_singleton _))⟩
  exact ⟨g, D, V, hVo, hpV, heq⟩
end adL
end PoincareMT
end
section
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.axa
open Set
theorem zlJ
    {n : ℕ} {T' T : ℝ}
    (H : axa n T' T)
    (axL : bvE.{0})
    (A : ℝ) (hA : 0 < A) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in Filter.atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
      ∀ x ∈ F.azx A,
        (F.flow.connection 0).aah m x ≤ D := by
  obtain ⟨KA, hKA, fZ9⟩ := H.cmZ A hA
  obtain ⟨K4, hK4, iCH⟩ := H.cmZ (4 * A) (by positivity)
  let LA : ℝ := (n : ℝ) ^ 3 * KA
  let K0 : ℝ := K4 + 1
  let l2 : ℝ := Real.log 2
  let q : ℝ := min (-T') (min T (min (1 / K0) (l2 / (LA + 1))))
  let δ : ℝ := q / 2
  have hK0 : 0 < K0 := by dsimp [K0]; linarith
  have hl2 : 0 < l2 := Real.log_pos (by norm_num)
  have hT' : T' < 0 := H.aTF.1
  have hT : 0 < T := H.aTF.2
  have hLA : 0 ≤ LA := by
    dsimp [LA]
    positivity
  have hq : 0 < q := by
    dsimp [q]
    refine lt_min (by linarith) (lt_min hT (lt_min (by positivity) (by positivity)))
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have oh8 : δ < -T' := by
    have hq' : q ≤ -T' := min_le_left _ _
    dsimp [δ]
    linarith
  have hδT : δ < T := by
    have hq' : q ≤ T := by
      dsimp [q]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp [δ]
    linarith
  have hδK : δ ≤ 1 / K0 := by
    have hq' : q ≤ 1 / K0 := by
      dsimp [q]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    dsimp [δ]
    linarith
  have hδL : LA * δ ≤ l2 := by
    have hq' : q ≤ l2 / (LA + 1) := by
      dsimp [q]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have bj8 : LA * q ≤ l2 := by
      calc
        LA * q ≤ LA * (l2 / (LA + 1)) :=
          mul_le_mul_of_nonneg_left hq' hLA
        _ ≤ l2 := by
          calc
            LA * (l2 / (LA + 1)) ≤ (LA + 1) * (l2 / (LA + 1)) := by
              gcongr
              linarith
            _ = l2 := by field_simp
    dsimp [δ]
    nlinarith
  obtain ⟨Cderiv, d7v, axL⟩ :=
    axL n m K0 1 (4 * A)
      (by linarith) (by norm_num) (by linarith)
  refine ⟨Cderiv / δ ^ ((m : ℝ) / 2), by positivity, ?_⟩
  filter_upwards [fZ9, iCH, H.mdy (4 * A) (by positivity)]
    with k hkA hk4 edP
  let C := H.sequence.carrier k
  let F := H.sequence.flow k
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  letI : T2Space C.carrier := C.t2Space
  letI : SecondCountableTopology C.carrier := C.abd
  have hshift : (fun t : ℝ ↦ t + (-δ)) '' Icc 0 δ ⊆ Ioo T' T := by
    rintro _ ⟨t, ht, rfl⟩
    constructor <;> dsimp
    · linarith [ht.1]
    · linarith [ht.2]
  have edQ : (Icc (0 : ℝ) δ).Nontrivial := by
    exact ⟨0, ⟨le_rfl, hδ.le⟩, δ, ⟨hδ.le, le_rfl⟩, (ne_of_gt hδ).symm⟩
  let Ft := PoincareMT.bY.translate F.flow (-δ) hshift
      Set.ordConnected_Icc edQ
  have hcompact : Qk (closure ((Ft.metric 0).ball F.base (4 * A))) := by
    rw [PoincareMT.bY.ffB F.flow (-δ) hshift
      Set.ordConnected_Icc edQ 0]
    simpa only [anZ.awj, d5.bXB, zero_add] using
      edP (-δ) ⟨by linarith, by linarith⟩
  have kq : ∀ t ∈ Icc 0 δ, ∀ x ∈ (Ft.metric 0).ball F.base (4 * A),
      (Ft.connection t).iQ x ≤ K0 := by
    intro t ht x hx
    have htx : x ∈ F.awj (-δ) (4 * A) := by
      change x ∈ (F.flow.metric (-δ)).ball F.base (4 * A)
      simpa [Ft, PoincareMT.bY.translate] using hx
    exact le_trans (hk4 (-δ) ⟨by linarith, by linarith⟩ (t + (-δ))
      (hshift ⟨t, ht, rfl⟩) x htx) (by linarith)
  have htime := axL C.carrier δ hδ hδK Ft F.base hcompact kq
  have hderiv := htime δ ⟨by linarith, le_rfl⟩
  change ∀ x : C.carrier, x ∈ F.azx A →
    (F.flow.connection 0).aah m x ≤ Cderiv / δ ^ ((m : ℝ) / 2)
  intro x hx
  change x ∈ (F.flow.metric 0).ball F.base A at hx
  have m5 : ∀ τ ∈ Ioo T' T, ∀ y ∈ F.azx A,
      ∀ v : C.tangent y,
        |(F.flow.connection τ).e4 y v v| ≤ LA * (F.flow.metric τ).inner y v v := by
    intro τ hτ y hy v
    have hQ : 0 ≤ (F.flow.metric τ).inner y v v := by
      by_cases hv : v = 0
      · subst v; simp
      · exact ((F.flow.metric τ).pos y v hv).le
    have hnorm := (F.flow.connection τ).bxt y v
    have hdim : Module.finrank ℝ (Qb (𝓡 n) y) = n := finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hkA 0 ⟨H.aTF.1, H.aTF.2⟩ τ hτ y hy)
        (by positivity)) hQ)
  have hball := F.flow.d7o (convex_Ioo T' T)
    (Set.Subset.refl _) F.base A LA (s := 0) (t := -δ)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ m5
  have hx2 : x ∈ (F.flow.metric (-δ)).ball F.base (2 * A) := by
    have hx' := hball hx
    change (F.flow.metric (-δ)).edist F.base x < ENNReal.ofReal (2 * A)
    change x ∈ (F.flow.metric 0).ball F.base A at hx
    have hexp : Real.exp (LA * δ) ≤ 2 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr hδL
    have hrad : Real.exp (LA * δ) * A ≤ 2 * A := by nlinarith
    have habs : |-δ - 0| = δ := by
      simp [abs_of_neg (by linarith : -δ < 0)]
    rw [habs] at hx'
    exact lt_of_lt_of_le hx' (ENNReal.ofReal_le_ofReal hrad)
  have hx2' : x ∈ (Ft.metric 0).ball F.base (4 * A / 2) := by
    rw [PoincareMT.bY.ffB F.flow (-δ) hshift
      Set.ordConnected_Icc edQ 0]
    convert hx2 using 1 <;> ring
  have h := hderiv x hx2'
  have hnorm : (Ft.connection δ).aah m x =
      (F.flow.connection 0).aah m x := by
    change (F.flow.connection (δ + -δ)).aah m x =
      (F.flow.connection 0).aah m x
    rw [add_neg_cancel]
  rw [hnorm] at h
  exact h
end PoincareMT.axa
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Poincare.Gluing Bundle
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.adN
theorem idO
    {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)] (i : ι)
    (g : ℝ → a7w U hU i) {J : Set ℝ}
    (B : ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Jb ℝ ∞ B (J ×ˢ U i))
    (hcoeff :
      letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      ∀ t ∈ J, ∀ (x : Piece U i) v w, (g t).inner x v w = B (t, x) v w) :
    letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    RiemannianMetric.ahF g J := by
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  apply RiemannianMetric.evC (fun _ _ => rfl) g
    (fun p => B (p.1, p.2)) ?_ hcoeff
  have hv := contMDiff_isOpenEmbedding (I := 𝓡 n) (n := ∞)
    (hU i).isOpenEmbedding_subtypeVal
  have hmap : Qw (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) ∞
      (fun p : ℝ × Piece U i => (p.1, (p.2 : Qa ℝ (Fin n)))) :=
    contMDiff_fst.prodMk_space (hv.comp contMDiff_snd)
  exact hB.contMDiffOn.comp hmap.contMDiffOn (fun p hp => ⟨hp.1, p.2.property⟩)
end PoincareMT.adN
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
open Set Filter Poincare.Gluing Poincare.Analysis.Calculus
open scoped Manifold ContDiff Topology
namespace PoincareMT.adN
theorem zm1
    {ι : Type*} [Countable ι] {n : ℕ} {T' T : ℝ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i)) (hO : buN U hU O)
    (hclosed : ∀ i j, IsClosed {q : Piece U i × Piece U j |
      O.Rel ⟨i, q.1⟩ ⟨j, q.2⟩}) [Qy (Quotient O.setoid)]
    (F : anZ n T' T (O.cl1 U hU hO hclosed))
    {D : ℕ → d5 n} (G : ∀ k, anZ n T' T (D k))
    (ayB : ℝ → ∀ i, a7w U hU i)
    (lV : ∀ t, bK7 U hU O (ayB t))
    (hF : let C := O.cl1 U hU hO hclosed
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
      F.flow.metric = fun t => bof U hU O hO (ayB t) (lV t))
    (B : ι → ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : letI : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI : ∀ i, Qe (𝓡 n) ∞ (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
      ∀ t ∈ Ioo T' T, ∀ i (x : Piece U i) v w,
        (ayB t i).inner x v w = B i (t, x) v w)
    (E : ℕ → Set (Quotient O.setoid)) (hE : ∀ k, IsOpen (E k))
    (a4k : Monotone E) (f : ∀ k, Quotient O.setoid → (D k).carrier)
    (hemb : ∀ k, letI : Qc (D k).carrier := (D k).topologicalSpace
      Topology.IsOpenEmbedding (fun x : E k => f k x))
    (hf : letI := atE U hU O
      ∀ k, letI : Qc (D k).carrier := (D k).topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) (D k).carrier := (D k).chartedSpace
      IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (f k) (E k))
    (qO :
      letI : ∀ k, Qc (D k).carrier := fun k => (D k).topologicalSpace
      letI : ∀ k, Qd (Qa ℝ (Fin n)) (D k).carrier :=
        fun k => (D k).chartedSpace
      letI : ∀ k, Qe (𝓡 n) ∞ (D k).carrier := fun k => (D k).isManifold
      ∀ i m K, Qk K → K ⊆ Ioo T' T ×ˢ U i → Ql
        (fun k => iteratedFDeriv ℝ m
          (fun z : ℝ × Qa ℝ (Fin n) =>
            ((G k).flow.metric z.1).c7
              (aeT U hU (f k ∘ O.include i)) z.2))
        (iteratedFDeriv ℝ m (B i)) atTop K) :
    let C := O.cl1 U hU hO hclosed
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
    ∀ (q : C.carrier) (j r : ℕ) (K : Set (ℝ × Qa ℝ (Fin n))),
      Qk K →
      K ⊆ {p | p.1 ∈ Ioo T' T ∧ p.2 ∈ (extChartAt (𝓡 n) q).target ∧
        (extChartAt (𝓡 n) q).symm p.2 ∈ E j} →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N,
        ∀ a b : Fin n, ∀ p ∈ K,
          ‖bUm r
              (C.ahT q
                (aL1 F (G k)
                  (aNa.cvw F (G k)
                    (hE k) (f k) (hemb k) (hf k) (Ioo T' T))) a b) K p -
            bUm r
              (C.ahT q
                (fun t x v w => C.aGK (F.w9 t) x v w) a b) K p‖ < ε := by
  let : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, Qe (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let := atE U hU O
  let := aQU U hU O hO
  let C := O.cl1 U hU hO hclosed
  let : Qc C.carrier := C.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  let : ∀ k, Qc (D k).carrier := fun k => (D k).topologicalSpace
  let : ∀ k, Qd (Qa ℝ (Fin n)) (D k).carrier :=
    fun k => (D k).chartedSpace
  let : ∀ k, Qe (𝓡 n) ∞ (D k).carrier := fun k => (D k).isManifold
  apply aNa.znX
    F G E hE a4k f hemb hf
  intro q m K hK aHh
  obtain ⟨i, _, htarget, yQ⟩ := jBl U hU O q
  have hKU : K ⊆ Ioo T' T ×ˢ U i := by
    simpa only [htarget] using aHh
  have abE : EqOn
      (fun z : ℝ × Qa ℝ (Fin n) =>
        (F.flow.metric z.1).c7 (extChartAt (𝓡 n) q).symm z.2)
      (B i) (Ioo T' T ×ˢ U i) := by
    rw [hF, yQ]
    exact mfx U hU O hO
      (fun i t => ayB t i) lV B hB i
  have hsource (k : ℕ) :=
    p7W U hU O q i yQ
      (G k).flow.metric (fun _ => f k) m
  apply ((qO i m K hK hKU).congr ?_).congr_right ?_
  · exact Eventually.of_forall fun k p _ => congrFun (hsource k).symm p
  · intro p hp
    exact ((baA (isOpen_Ioo.prod (hU i)) abE m)
      (hKU hp)).symm
end PoincareMT.adN
end
section
open Set Filter Metric Poincare.Gluing
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
variable {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type*} [∀ k, Ja (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qe (𝓡 n) ∞ (M k)]
    {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j, Qx
      (fun k (p : Piece U i × Piece U j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
include he in
omit [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qe (𝓡 n) ∞ (M k)] in
theorem zn5
    {j : ι} {C : Set (Piece U j)} (hC : Qk C)
    {a : ℕ → Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (ha : Ql a id atTop (Subtype.val '' C)) :
    Ql
      (fun k (y : Piece U j) => dist (aeT U hU (e k j) (a k y)) (e k j y))
      (fun _ => 0) atTop C := by
  obtain ⟨T, _, hTU, hT⟩ :=
    Poincare.Analysis.Calculus.evL
      (hC.image continuous_subtype_val) (hU j) continuous_id.continuousOn
      (by rintro _ ⟨y, _, rfl⟩; exact y.property) ha
  let b : ℕ → Piece U j → Piece U j := fun k y =>
    (hU j).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm (a k y)
  have atC : ∀ᶠ k in atTop, ∀ y ∈ C,
      (b k y : Qa ℝ (Fin n)) = a k y := by
    filter_upwards [hT] with k hk y hy
    exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_right_inv
      (f := (Subtype.val : Piece U j → Qa ℝ (Fin n)))
      (h := (hU j).isOpenEmbedding_subtypeVal)
      ⟨⟨a k y, hTU (hk (mem_image_of_mem Subtype.val hy))⟩, rfl⟩
  have hb : Ql b id atTop C := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [atC, Metric.tendstoUniformlyOn_iff.mp ha ε hε] with k hk cQ y hy
    change dist (y : Qa ℝ (Fin n)) (b k y : Qa ℝ (Fin n)) < ε
    rw [hk y hy]
    exact cQ y (mem_image_of_mem Subtype.val hy)
  exact znT (fun k => he k j) hb
end PoincareMT.adN
end
section
open Set Filter Metric
open scoped Topology NNReal
namespace PoincareMT.adN
theorem zoi
    {ι : Type*} {X : ι → Type*} [∀ i, Ja (X i)]
    [∀ i, WeaklyLocallyCompactSpace (X i)]
    {M : ℕ → Type*} [∀ k, Ja (M k)]
    {e : ∀ k i, X i → M k} {D : ∀ i j, C(X i × X j, ℝ)}
    (hD : ∀ i j, Qx
      (fun k (p : X i × X j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
    (O : Poincare.Gluing.avO X)
    (hrel : ∀ i j (x : X i) (y : X j), O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {F : ∀ j, Quotient O.setoid → M (σ j)}
    (akM : ∀ i K, Qk K → Ql
      (fun j x => dist (F j (O.include i x)) (e (σ j) i x)) (fun _ => 0) atTop K)
    {i₀ : ι} (p : X i₀) (E : ℕ → Set (Quotient O.setoid))
    (hcompact : ∀ l, Qk (frontier (E l)))
    (aao : ∀ l q, q ∈ frontier (E l) →
      drI (fun i j x y => (hD i j).tendstoLocallyUniformlyOn.tendsto_at
        (mem_univ (x, y))) O hrel p q = (l : ℝ) + 1) :
    ∀ A : ℝ, 0 < A → ∃ l : ℕ, ∀ᶠ j in atTop, ∀ q ∈ frontier (E l),
      ENNReal.ofReal A ≤ edist (e (σ j) i₀ p) (F j q) := by
  have hDσ : ∀ i j, Qx
      (fun k (p : X i × X j) => dist (e (σ k) i p.1) (e (σ k) j p.2))
      (D i j) atTop := by
    intro i j u hu x
    obtain ⟨V, hV, cQc⟩ := hD i j u hu x
    exact ⟨V, hV, hσ.tendsto_atTop.eventually cQc⟩
  exact znW hDσ O hrel akM p E hcompact aao
end PoincareMT.adN
end
section
open Set Filter Metric
open scoped Topology
namespace PoincareMT.adN
theorem zoC
    {ι : Type*} {X : ι → Type*} [∀ i, Ja (X i)]
    [∀ i, LocallyCompactSpace (X i)]
    {M : ℕ → Type*} [∀ k, Ja (M k)]
    {e : ∀ k i, X i → M k} {D : ∀ i j, C(X i × X j, ℝ)}
    (hD : ∀ i j, Qx
      (fun k (p : X i × X j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
    (O : Poincare.Gluing.avO X)
    (hrel : ∀ i j (x : X i) (y : X j), O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0)
    {V : Set (Quotient O.setoid)} (hV : IsOpen V) {F : ∀ k, Quotient O.setoid → M k}
    (hlocal : ∀ q ∈ V, ∃ j, ∃ B : Set (X j), IsOpen B ∧ q ∈ O.include j '' B ∧
      ∀ C, Qk C → C ⊆ B → Ql
        (fun k y => dist (F k (O.include j y)) (e k j y)) (fun _ => 0) atTop C)
    (i : ι) {K : Set (X i)} (hK : Qk K) (hKV : O.include i '' K ⊆ V) :
    Ql (fun k x => dist (F k (O.include i x)) (e k i x))
      (fun _ => 0) atTop K := by
  have hVi : IsOpen (O.include i ⁻¹' V) := hV.preimage (O.buM i).continuous
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hVi).mp ?_ K
    (image_subset_iff.mp hKV) hK
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro x hx
  obtain ⟨j, B, hB, hxB, hBj⟩ := hlocal (O.include i x) hx
  let W := O.include i ⁻¹' (O.include j '' B)
  have hW : IsOpen W := (O.gM9 j _ hB).preimage
    (O.buM i).continuous
  obtain ⟨C, ⟨hCn, hC⟩, hCW⟩ := (compact_basis_nhds x).mem_iff.mp (hW.mem_nhds hxB)
  have bth : C ⊆ (O.transition i j).source := by
    intro y hy
    have h := hCW hy
    change y ∈ O.include i ⁻¹' (O.include j '' B) at h
    rw [O.mnG] at h
    exact h.1
  have hCB : O.transition i j '' C ⊆ B := by
    rintro _ ⟨y, hy, rfl⟩
    have h := hCW hy
    change y ∈ O.include i ⁻¹' (O.include j '' B) at h
    rw [O.mnG] at h
    exact h.2
  have hCt := hC.image_of_continuousOn ((O.transition i j).continuousOn.mono bth)
  refine ⟨C, nhdsWithin_le_nhds hCn, ?_⟩
  apply znU hD O hrel
    (Finset.univ : Finset Unit) (fun _ => j) (fun _ => O.transition i j '' C)
    (fun _ _ => hCt) (fun _ _ => hBj _ hCt hCB) hC
  rintro _ ⟨y, hy, rfl⟩
  apply mem_iUnion.mpr
  refine ⟨(), mem_iUnion.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact ⟨O.transition i j y, mem_image_of_mem _ hy,
    ((O.bZv i j _ _).mpr ⟨bth hy, rfl⟩).symm⟩
theorem zoq
    {ι : Type*} {X : ι → Type*} [∀ i, Ja (X i)]
    [∀ i, WeaklyLocallyCompactSpace (X i)]
    {M : ℕ → Type*} [∀ k, Ja (M k)]
    {e : ∀ k i, X i → M k} {D : ∀ i j, C(X i × X j, ℝ)}
    (hD : ∀ i j, Qx
      (fun k (p : X i × X j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
    (O : Poincare.Gluing.avO X)
    (hrel : ∀ i j (x : X i) (y : X j), O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0)
    {V : Set (Quotient O.setoid)} {F : ∀ k, Quotient O.setoid → M k}
    (akM : ∀ i K, Qk K → O.include i '' K ⊆ V → Ql
      (fun k x => dist (F k (O.include i x)) (e k i x)) (fun _ => 0) atTop K)
    {A : Set (Quotient O.setoid)} (hA : Qk A) (hAc : IsClosed A) (hAV : A ⊆ V)
    {j : ι} {C : Set (X j)} (hC : Qk C) :
    Ql (fun k (p : Quotient O.setoid × X j) => dist (F k p.1) (e k j p.2))
      (fun p => dGv
        (fun i j x y => (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y)))
        O hrel p.1 (O.include j p.2)) atTop (A ×ˢ C) := by
  obtain ⟨s, K, hK, hcover⟩ := gD0 O hA hAc
  have hKV (a : Σ i, X i) (ha : a ∈ s) : O.include a.1 '' K a ⊆ V := by
    intro q hq
    apply hAV
    rw [← hcover]
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, hq⟩⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have zL := s.eventually_all.mpr fun a ha => Metric.tendstoUniformlyOn_iff.mp
    (akM a.1 (K a) (hK a ha) (hKV a ha)) (ε / 2) (by positivity)
  have hdist := s.eventually_all.mpr fun a ha =>
    ips hD (K a ×ˢ C) ((hK a ha).prod hC)
      (show 0 < ε / 2 by positivity)
  filter_upwards [zL, hdist] with k hkF hkD p hp
  obtain ⟨a, ha, x, hx, hqx⟩ := by
    simpa only [← hcover, mem_iUnion, exists_prop, mem_image] using hp.1
  have hd : dist (D a.1 j (x, p.2)) (dist (e k a.1 x) (e k j p.2)) < ε / 2 := by
    simpa only [Real.dist_eq, abs_sub_comm] using hkD a ha (x, p.2) ⟨hx, hp.2⟩
  have hf : dist (F k (O.include a.1 x)) (e k a.1 x) < ε / 2 := by
    simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] using hkF a ha x hx
  rw [← hqx]
  change dist (D a.1 j (x, p.2)) (dist (F k (O.include a.1 x)) (e k j p.2)) < ε
  calc
    _ ≤ dist (D a.1 j (x, p.2)) (dist (e k a.1 x) (e k j p.2)) +
        dist (dist (e k a.1 x) (e k j p.2))
          (dist (F k (O.include a.1 x)) (e k j p.2)) := dist_triangle _ _ _
    _ ≤ dist (D a.1 j (x, p.2)) (dist (e k a.1 x) (e k j p.2)) +
        dist (F k (O.include a.1 x)) (e k a.1 x) := by
      gcongr
      simpa only [dist_self, add_zero, dist_comm] using
        dist_dist_dist_le (e k a.1 x) (e k j p.2) (F k (O.include a.1 x)) (e k j p.2)
    _ < ε := by linarith
end PoincareMT.adN
end
section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
variable {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i)) (hO : buN U hU O)
    {E : ℕ → Set (Quotient O.setoid)}
    (hE : ∀ k, IsOpen (E k)) (a4k : Monotone E) (a1g : (⋃ k, E k) = univ)
    {M : ℕ → Type*} [∀ k, Ja (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qe (𝓡 n) ∞ (M k)]
    (F : ∀ k, Quotient O.setoid → M k)
    (hF : letI := atE U hU O
      ∀ k, IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (F k) (E k))
include hO hE a4k a1g hF in
omit [∀ k, Qe (𝓡 n) ∞ (M k)] in
theorem llS
    (i : ι) {K : Set (Qa ℝ (Fin n))}
    (hK : Qk K) (hKU : K ⊆ U i) :
    ∀ᶠ k in atTop, Qf (𝓡 n) (𝓡 n) ∞
      (aeT U hU (F k ∘ O.include i)) K := by
  let := atE U hU O
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let q := aeT U hU (O.include i)
  have hq : Qf (𝓡 n) (𝓡 n) ∞ q (U i) :=
    caY U hU
      (cxX U hU O hO i).contMDiff
  have hKq : Qk (q '' K) := hK.image_of_continuousOn (hq.continuousOn.mono hKU)
  obtain ⟨N, hN⟩ := hKq.elim_directed_cover E hE
    (by rw [a1g]; exact subset_univ _) a4k.directed_le
  filter_upwards [eventually_ge_atTop N] with k hk
  change Qf (𝓡 n) (𝓡 n) ∞ (F k ∘ q) K
  exact (hF k).contMDiffOn.comp (hq.mono hKU)
    (fun x hx => a4k hk (hN (mem_image_of_mem q hx)))
include hO hE a4k a1g hF in
theorem llM
    {e : ∀ k i, Piece U i → M k}
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
    (akM : ∀ i C, Qk C → Ql
      (fun k x => dist (F k (O.include i x)) (e k i x)) (fun _ => 0) atTop C)
    (a0E : ∀ i m K, Qk K → K ⊆ U i → Ql
      (fun k => iteratedFDeriv ℝ m
        (azr U hU
          (fun x => Function.invFun (e k i) (F k (O.include i x)))))
      (iteratedFDeriv ℝ m id) atTop K)
    (g : ∀ k, RiemannianMetric n (M k))
    (B : ι → Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : ∀ i, Jb ℝ ∞ (B i) (U i))
    (bfW : ∀ i m K, Qk K → K ⊆ U i → Ql
      (fun k => iteratedFDeriv ℝ m
        ((g k).c7 (aeT U hU (e k i))))
      (iteratedFDeriv ℝ m (B i)) atTop K) :
    ∀ i m K, Qk K → K ⊆ U i → Ql
      (fun k => iteratedFDeriv ℝ m
        ((g k).c7 (aeT U hU (F k ∘ O.include i))))
      (iteratedFDeriv ℝ m (B i)) atTop K := by
  intro i
  apply zoc U hU
    (fun k => he k i) (hc i) (fun k => jG k i) (fun k => hopen k i)
    hconn ?_ ?_ (fun k => hsmooth k i) g (B i) (hB i) (bfW i) ?_
  · intro C hC
    simpa only [a6H, Function.comp_apply] using akM i C hC
  · intro x hx
    obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_between isCompact_singleton (hU i)
      (singleton_subset_iff.mpr hx)
    refine ⟨interior K, isOpen_interior, hxK (mem_singleton x),
      interior_subset.trans hKU, ?_⟩
    exact (llS U hU O hO hE a4k
      a1g F hF i hK hKU).mono fun _ hk => hk.mono interior_subset
  · exact a0E i
end PoincareMT.adN
end
section
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.axa
open Set
theorem zoL
    {n : ℕ} {T' T : ℝ}
    (H : axa n T' T)
    (axL : bvE.{0})
    (a b : ℝ) (ha : T' < a) (hb : b < T)
    (A : ℝ) (hA : 0 < A) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in Filter.atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
      ∀ t ∈ Icc a b, ∀ x ∈ F.awj t A,
        (F.flow.connection t).aah m x ≤ D := by
  obtain ⟨KA, hKA, fZ9⟩ := H.cmZ A hA
  obtain ⟨K4, hK4, iCH⟩ := H.cmZ (4 * A) (by positivity)
  let L : ℝ := (n : ℝ) ^ 3 * KA
  let K0 : ℝ := K4 + 1
  let l2 : ℝ := Real.log 2
  let q : ℝ := min (a - T') (min (1 / K0) (l2 / (L + 1)))
  let δ : ℝ := q / 2
  have hK0 : 0 < K0 := by dsimp [K0]; linarith
  have hl2 : 0 < l2 := Real.log_pos (by norm_num)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hq : 0 < q := by
    dsimp [q]
    exact lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδa : δ < a - T' := by
    have hq' : q ≤ a - T' := min_le_left _ _
    dsimp [δ]
    linarith
  have hδK : δ ≤ 1 / K0 := by
    have hq' : q ≤ 1 / K0 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp [δ]
    linarith
  have hδL : L * δ ≤ l2 := by
    have hq' : q ≤ l2 / (L + 1) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have bj8 : L * q ≤ l2 := by
      calc
        L * q ≤ L * (l2 / (L + 1)) := mul_le_mul_of_nonneg_left hq' hL
        _ ≤ (L + 1) * (l2 / (L + 1)) := by
          gcongr
          linarith
        _ = l2 := by field_simp
    dsimp [δ]
    nlinarith
  obtain ⟨Cderiv, d7v, axL⟩ :=
    axL n m K0 1 (4 * A)
      hK0 (by norm_num) (by positivity)
  refine ⟨Cderiv / δ ^ ((m : ℝ) / 2), by positivity, ?_⟩
  filter_upwards [fZ9, iCH,
    H.mdy (4 * A) (by positivity)] with k hkA hk4 edP
  let C := H.sequence.carrier k
  let F := H.sequence.flow k
  let : Qc C.carrier := C.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  let : T2Space C.carrier := C.t2Space
  let : SecondCountableTopology C.carrier := C.abd
  change ∀ t ∈ Icc a b, ∀ x ∈ F.awj t A,
    (F.flow.connection t).aah m x ≤ Cderiv / δ ^ ((m : ℝ) / 2)
  intro t ht x hx
  have htI : t ∈ Ioo T' T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have aBW : t - δ ∈ Ioo T' T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hshift : (fun u : ℝ ↦ u + (t - δ)) '' Icc 0 δ ⊆ Ioo T' T := by
    rintro _ ⟨u, hu, rfl⟩
    constructor <;> dsimp <;> linarith [hu.1, hu.2, aBW.1, htI.2]
  have edQ : (Icc (0 : ℝ) δ).Nontrivial :=
    ⟨0, ⟨le_rfl, hδ.le⟩, δ, ⟨hδ.le, le_rfl⟩, (ne_of_gt hδ).symm⟩
  let Ft := PoincareMT.bY.translate F.flow (t - δ) hshift
    Set.ordConnected_Icc edQ
  have hcompact : Qk (closure ((Ft.metric 0).ball F.base (4 * A))) := by
    rw [PoincareMT.bY.ffB F.flow (t - δ) hshift
      Set.ordConnected_Icc edQ 0]
    simpa only [anZ.awj, d5.bXB, zero_add] using
      edP (t - δ) aBW
  have kq : ∀ u ∈ Icc 0 δ, ∀ y ∈ (Ft.metric 0).ball F.base (4 * A),
      (Ft.connection u).iQ y ≤ K0 := by
    intro u hu y hy
    have hty : y ∈ F.awj (t - δ) (4 * A) := by
      change y ∈ (F.flow.metric (t - δ)).ball F.base (4 * A)
      simpa [Ft, PoincareMT.bY.translate] using hy
    exact le_trans (hk4 (t - δ) aBW (u + (t - δ))
      (hshift ⟨u, hu, rfl⟩) y hty) (by dsimp [K0]; linarith)
  have hderiv := axL C.carrier δ hδ hδK Ft F.base hcompact kq
    δ ⟨hδ, le_rfl⟩
  have m5 : ∀ u ∈ Ioo T' T, ∀ y ∈ F.awj t A,
      ∀ v : C.tangent y,
        |(F.flow.connection u).e4 y v v| ≤ L * (F.flow.metric u).inner y v v := by
    intro u hu y hy v
    have hQ : 0 ≤ (F.flow.metric u).inner y v v := by
      by_cases hv : v = 0
      · subst v; simp
      · exact ((F.flow.metric u).pos y v hv).le
    have hnorm := (F.flow.connection u).bxt y v
    have hdim : Module.finrank ℝ (Qb (𝓡 n) y) = n := finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hkA t htI u hu y hy) (by positivity)) hQ)
  have hball := F.flow.d7o (convex_Ioo T' T)
    (Set.Subset.refl _) F.base A L (s := t) (t := t - δ) htI aBW m5
  have hx2 : x ∈ (F.flow.metric (t - δ)).ball F.base (2 * A) := by
    have hx' := hball hx
    change (F.flow.metric (t - δ)).edist F.base x < ENNReal.ofReal (2 * A)
    have hexp : Real.exp (L * δ) ≤ 2 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr hδL
    have hrad : Real.exp (L * δ) * A ≤ 2 * A := by nlinarith
    have habs : |t - δ - t| = δ := by
      rw [show t - δ - t = -δ by ring, abs_neg, abs_of_pos hδ]
    rw [habs] at hx'
    exact lt_of_lt_of_le hx' (ENNReal.ofReal_le_ofReal hrad)
  have hx2' : x ∈ (Ft.metric 0).ball F.base (4 * A / 2) := by
    rw [PoincareMT.bY.ffB F.flow (t - δ) hshift
      Set.ordConnected_Icc edQ 0, zero_add]
    simpa only [show 4 * A / 2 = 2 * A by ring] using hx2
  have h := hderiv x hx2'
  change (F.flow.connection (δ + (t - δ))).aah m x ≤ _ at h
  rwa [show δ + (t - δ) = t by ring] at h
theorem zlN
    {n : ℕ} {T' T : ℝ}
    (H : axa n T' T)
    (axL : bvE.{0})
    (a b : ℝ) (ha : T' < a) (hb : b < T)
    (A : ℝ) (hA : 0 < A) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in Filter.atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
      ∀ s ∈ Ioo T' T, ∀ t ∈ Icc a b, ∀ x ∈ F.awj s A,
        (F.flow.connection t).aah m x ≤ D := by
  obtain ⟨B, hB, aor⟩ := H.mdz A hA
  obtain ⟨D, hD, hbound⟩ :=
    H.zoL
      axL a b ha hb B hB m
  refine ⟨D, hD, ?_⟩
  filter_upwards [aor, hbound] with k mdA bV5
  dsimp only at bV5 ⊢
  intro s hs t ht x hx
  exact bV5 t ht x (mdA s hs t ⟨by linarith [ht.1], by linarith [ht.2]⟩ hx)
end PoincareMT.axa
end
section
open scoped Manifold ContDiff Bundle
open Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private theorem oKg {α : Type*} (v : Fin 1 → α) (a b : α) :
    Fin.append v ![a, b] = ![v 0, a, b] := by
  funext i
  fin_cases i <;> rfl
private theorem ibG {α : Type*} (v : Fin 2 → α) (a b : α) :
    Fin.append v ![a, b] = ![v 0, v 1, a, b] := by
  funext i
  fin_cases i <;> rfl
private theorem uUH {α : Type*} (v : Fin 3 → α) (a b : α) :
    Fin.append v ![a, b] = ![v 0, v 1, v 2, a, b] := by
  funext i
  fin_cases i <;> rfl
def b5N {k : ℕ} (T : r6 n M k)
    (s : Equiv.Perm (Fin k)) : r6 n M k :=
  fun x v ↦ T x (v ∘ s)
theorem fMt {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    (s : Equiv.Perm (Fin k)) : vX (b5N T s) := by
  constructor
  · intro x
    obtain ⟨L, hL⟩ := hT.1 x
    exact ⟨L.domDomCongr s, fun v ↦ hL (v ∘ s)⟩
  · intro U hU V hV
    exact hT.2 U hU (fun i ↦ V (s i)) (fun i ↦ hV (s i))
set_option backward.isDefEq.respectTransparency false in
theorem esb {g : RiemannianMetric n M}
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (_hT : vX T) (s : Equiv.Perm (Fin k))
    (x : M) (a : Qb (𝓡 n) x) (v : Fin k → Qb (𝓡 n) x) :
    D.j7 (b5N T s) x (Fin.cons a v) =
      D.j7 T x (Fin.cons a (v ∘ s)) := by
  classical
  simp only [aO.j7, b5N,
    Fin.cons_zero, Fin.cons_succ]
  congr 1
  refine Fintype.sum_equiv s.symm _ _ ?_
  intro i
  simp only [Function.comp_def, s.apply_symm_apply]
  apply congrArg (T x)
  change (Function.update v i (D.connection (FiberBundle.extend _ (v i)) x a)) ∘ s = _
  exact Function.update_comp_equiv _ _ _ _
private def jy5 {k : ℕ} (s : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k + 1)) :=
  (finSuccEquiv k).trans ((Equiv.optionCongr s).trans (finSuccEquiv k).symm)
private theorem oKh {α : Type*} {k : ℕ} (s : Equiv.Perm (Fin k))
    (a : α) (v : Fin k → α) :
    Fin.cons a v ∘ jy5 s = Fin.cons a (v ∘ s) := by
  funext i
  cases i using Fin.cases <;> simp [jy5, Function.comp_def]
set_option backward.isDefEq.respectTransparency false in
theorem ibH {g : RiemannianMetric n M}
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T) (s : Equiv.Perm (Fin k))
    (x : M) (a b : Qb (𝓡 n) x) (v : Fin k → Qb (𝓡 n) x) :
    D.aaC (b5N T s) 2 x
        (Fin.cons a (Fin.cons b v)) =
      D.aaC T 2 x (Fin.cons a (Fin.cons b (v ∘ s))) := by
  have he : D.j7 (b5N T s) =
      b5N (D.j7 T) (jy5 s) := by
    funext y w
    conv_lhs => rw [← Fin.cons_self_tail w]
    rw [esb D hT]
    change _ = D.j7 T y (w ∘ jy5 s)
    conv_rhs => rw [← Fin.cons_self_tail w]
    rw [oKh]
  simp only [aO.aaC, he]
  rw [esb D
    (aBA D hT), oKh]
private def cAm (f : M → ℝ) : r6 n M 0 :=
  fun x _ ↦ f x
private theorem ibp {g : RiemannianMetric n M}
    (D : aO g) (f : M → ℝ) (x : M)
    (v : Fin 1 → Qb (𝓡 n) x) :
    D.j7 (cAm f) x v = mvfderiv (𝓡 n) f x (v 0) := by
  simp [aO.j7, cAm]
private theorem jyF {g : RiemannianMetric n M}
    (D : aO g) (f : M → ℝ) (x : M)
    (v : Fin 2 → Qb (𝓡 n) x) :
    D.j7 (D.j7 (cAm f)) x v =
      D.k8 f x (v 0) (v 1) := by
  rw [aO.j7]
  simp only [ibp, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Function.update_self, aO.k8, aO.axg,
    FiberBundle.extend_apply_self, add_zero]
  rfl
private theorem lh6 {g : RiemannianMetric n M} (D : aO g) :
    a2W g D.v9 = cAm D.aF := by
  funext x v
  have hv : v = Fin.elim0 := funext fun i ↦ Fin.elim0 i
  rw [hv]
  simp [a2W, cAm, aO.v9,
    aO.aF]
theorem gsl {g : RiemannianMetric n M}
    (D : aO g) (x : M) (a b c : Qb (𝓡 n) x) :
    D.j7 D.v9 x ![a, b, c] =
      D.j7 D.v9 x ![a, c, b] := by
  classical
  let s := Equiv.swap (0 : Fin 2) 1
  have he : b5N D.v9 s = D.v9 := by
    funext y w
    change D.e4 y (w (s 0)) (w (s 1)) = D.e4 y (w 0) (w 1)
    simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact ricci_symm D y _ _
  have hv : ![b, c] ∘ s = ![c, b] := by
    funext i
    fin_cases i <;> simp [s]
  have hp := esb D
    (isSmoothCovariantTensor_ricciEvaluation D) s x a ![b, c]
  rw [he, hv] at hp
  exact hp
theorem jyZ {g : RiemannianMetric n M}
    (D : aO g) (x : M) (a b c d : Qb (𝓡 n) x) :
    D.aaC D.v9 2 x ![a, b, c, d] =
      D.aaC D.v9 2 x ![a, b, d, c] := by
  classical
  let s := Equiv.swap (0 : Fin 2) 1
  have he : b5N D.v9 s = D.v9 := by
    funext y w
    change D.e4 y (w (s 0)) (w (s 1)) = D.e4 y (w 0) (w 1)
    simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact ricci_symm D y _ _
  have hv : ![c, d] ∘ s = ![d, c] := by
    funext i
    fin_cases i <;> simp [s]
  have hp := ibH D
    (isSmoothCovariantTensor_ricciEvaluation D) s x a b ![c, d]
  rw [he, hv] at hp
  exact hp
theorem oKi {g : RiemannianMetric n M}
    (D : aO g) (x : M) (a : Qb (𝓡 n) x) :
    (∑ i, D.j7 D.v9 x
      ![a, g.orthonormalBasis x i, g.orthonormalBasis x i]) =
        mvfderiv (𝓡 n) D.aF x a := by
  have ht := d7p D
    (isSmoothCovariantTensor_ricciEvaluation D) x ![a]
  rw [lh6, ibp] at ht
  simpa only [a2W, oKg, Matrix.cons_val_zero] using ht.symm
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem uUl {g : RiemannianMetric n M}
    (D : aO g) (x : M) (a b : Qb (𝓡 n) x) :
    (∑ i, D.aaC D.v9 2 x
      ![a, b, g.orthonormalBasis x i, g.orthonormalBasis x i]) =
        D.k8 D.aF x a b := by
  have he : D.j7 (a2W g D.v9) =
      a2W g (D.j7 D.v9) := by
    funext y w
    exact d7p D
      (isSmoothCovariantTensor_ricciEvaluation D) y w
  have ht := d7p D
    (aBA D
      (isSmoothCovariantTensor_ricciEvaluation D)) x ![a, b]
  rw [← he, lh6, jyF] at ht
  simpa only [a2W, ibG, Matrix.cons_val_zero, Matrix.cons_val_one,
    aO.aaC] using ht.symm
set_option backward.isDefEq.respectTransparency false in
private theorem ibI {g : RiemannianMetric n M}
    (D : aO g) {k : ℕ} (T : r6 n M k)
    (x : M) (v : Fin (k + 1) → Qb (𝓡 n) x) :
    D.j7 (fun y w ↦ -T y w) x v =
      -D.j7 T x v := by
  simp only [aO.j7, mvfderiv_fun_neg,
    neg_apply, Finset.sum_neg_distrib]
  ring
private theorem uUI {g : RiemannianMetric n M}
    (D : aO g) (x : M) (a b c d e : Qb (𝓡 n) x) :
    D.j7 D.wX x ![a, b, c, d, e] =
      -D.j7 D.wX x ![a, c, b, d, e] := by
  classical
  let s := Equiv.swap (0 : Fin 4) 1
  have he : b5N D.wX s = fun y w ↦ -D.wX y w := by
    funext y w
    change D.jW y (w (s 0)) (w (s 1)) (w (s 2)) (w (s 3)) = _
    have hs : s 0 = 1 ∧ s 1 = 0 ∧ s 2 = 2 ∧ s 3 = 3 := by decide
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
    exact awa D y (w 0) (w 1) (w 2) (w 3)
  have hv : ![b, c, d, e] ∘ s = ![c, b, d, e] := by
    funext i
    fin_cases i <;> simp [s, Equiv.swap_apply_def]
  have hp := esb D
    (isSmoothCovariantTensor_riemannEvaluation D) s x a ![b, c, d, e]
  rw [he, ibI, hv] at hp
  change -D.j7 D.wX x ![a, b, c, d, e] =
    D.j7 D.wX x ![a, c, b, d, e] at hp
  linarith only [hp]
private theorem uUJ {g : RiemannianMetric n M}
    (D : aO g) (x : M) (a b c d e : Qb (𝓡 n) x) :
    D.j7 D.wX x ![a, b, c, d, e] =
      -D.j7 D.wX x ![a, b, c, e, d] := by
  classical
  let s := Equiv.swap (2 : Fin 4) 3
  have he : b5N D.wX s = fun y w ↦ -D.wX y w := by
    funext y w
    change D.jW y (w (s 0)) (w (s 1)) (w (s 2)) (w (s 3)) = _
    have hs : s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 3 ∧ s 3 = 2 := by decide
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
    exact ayW D y (w 0) (w 1) (w 3) (w 2)
  have hv : ![b, c, d, e] ∘ s = ![b, c, e, d] := by
    funext i
    fin_cases i <;> simp [s, Equiv.swap_apply_def]
  have hp := esb D
    (isSmoothCovariantTensor_riemannEvaluation D) s x a ![b, c, d, e]
  rw [he, ibI, hv] at hp
  change -D.j7 D.wX x ![a, b, c, d, e] =
    D.j7 D.wX x ![a, b, c, e, d] at hp
  linarith only [hp]
theorem ibt {g : RiemannianMetric n M}
    (D : aO g) (x : M) (a b c : Qb (𝓡 n) x) :
    D.j7 D.v9 x ![a, b, c] =
      ∑ i, D.j7 D.wX x
        ![a, b, g.orthonormalBasis x i, c, g.orthonormalBasis x i] := by
  classical
  let s := Equiv.swap (1 : Fin 4) 2
  have he : a2W g (b5N D.wX s) = D.v9 := by
    funext y w
    simp [a2W, b5N, ibG, s, Equiv.swap_apply_def,
      aO.wX, aO.v9,
      aO.e4]
  have hv (d e : Qb (𝓡 n) x) : ![b, c, d, e] ∘ s = ![b, d, c, e] := by
    funext i
    fin_cases i <;> simp [s, Equiv.swap_apply_def]
  have hterm (i) :
      D.j7 (b5N D.wX s) x
        ![a, b, c, g.orthonormalBasis x i, g.orthonormalBasis x i] =
      D.j7 D.wX x
        ![a, b, g.orthonormalBasis x i, c, g.orthonormalBasis x i] := by
    have hp := esb D
      (isSmoothCovariantTensor_riemannEvaluation D) s x a
      ![b, c, g.orthonormalBasis x i, g.orthonormalBasis x i]
    rw [hv] at hp
    exact hp
  have ht := d7p D
    (fMt (isSmoothCovariantTensor_riemannEvaluation D) s)
    x ![a, b, c]
  rw [he] at ht
  simpa only [a2W, uUH, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hterm] using ht
set_option maxHeartbeats 1200000 in
theorem uUK {g : RiemannianMetric n M}
    (D : aO g) (x : M) (a : Qb (𝓡 n) x) :
    (∑ i, D.j7 D.v9 x
      ![g.orthonormalBasis x i, g.orthonormalBasis x i, a]) =
        (1 / 2 : ℝ) * mvfderiv (𝓡 n) D.aF x a := by
  classical
  let e := g.orthonormalBasis x
  let Q := D.j7 D.wX x
  let K := D.j7 D.v9 x
  have h0 : (∑ i, ∑ j, (Q ![a, e i, e j, e i, e j] +
      Q ![e i, e j, a, e i, e j] + Q ![e j, a, e i, e i, e j])) = 0 := by
    have he (i j) : Q ![a, e i, e j, e i, e j] +
        Q ![e i, e j, a, e i, e j] + Q ![e j, a, e i, e i, e j] = 0 :=
      jy4 D x a (e i) (e j) (e i) (e j)
    simp only [he, Finset.sum_const_zero]
  have h1 : (∑ i, ∑ j, Q ![a, e i, e j, e i, e j]) =
      mvfderiv (𝓡 n) D.aF x a := by
    calc
      _ = ∑ i, K ![a, e i, e i] := by
        apply Finset.sum_congr rfl
        intro i _
        exact (ibt D x a (e i) (e i)).symm
      _ = _ := oKi D x a
  have h2 : (∑ i, ∑ j, Q ![e i, e j, a, e i, e j]) =
      -(∑ i, K ![e i, e i, a]) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = -(∑ j, Q ![e i, a, e j, e i, e j]) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        exact uUI D x (e i) (e j) a (e i) (e j)
      _ = -K ![e i, a, e i] := by
        rw [← ibt D x (e i) a (e i)]
      _ = _ := congrArg Neg.neg (gsl D x (e i) a (e i))
  have h3 : (∑ i, ∑ j, Q ![e j, a, e i, e i, e j]) =
      -(∑ i, K ![e i, e i, a]) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = -(∑ i, Q ![e j, a, e i, e j, e i]) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        exact uUJ D x (e j) a (e i) (e i) (e j)
      _ = -K ![e j, a, e j] := by
        rw [← ibt D x (e j) a (e j)]
      _ = _ := congrArg Neg.neg (gsl D x (e j) a (e j))
  simp only [Finset.sum_add_distrib, h1, h2, h3] at h0
  change (∑ i, K ![e i, e i, a]) = _
  linarith only [h0]
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem uUk {g : RiemannianMetric n M}
    (D : aO g) (x : M) (a b : Qb (𝓡 n) x) :
    (∑ i, D.aaC D.v9 2 x
      ![a, g.orthonormalBasis x i, g.orthonormalBasis x i, b]) =
        (1 / 2 : ℝ) * D.k8 D.aF x a b := by
  classical
  let K := D.j7 D.v9
  have hK : vX K :=
    aBA D (isSmoothCovariantTensor_ricciEvaluation D)
  let s := (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)
  let P := b5N K s
  let S0 := cAm (n := n) D.aF
  let S1 := D.j7 S0
  have hS0 : vX S0 := by
    dsimp only [S0]
    rw [← lh6 D]
    exact ffE g (isSmoothCovariantTensor_ricciEvaluation D)
  have hS1 : vX S1 := aBA D hS0
  have he : a2W g P = fun y v ↦ (1 / 2 : ℝ) * S1 y v := by
    funext y v
    have hv (c : Qb (𝓡 n) y) :
        Fin.append v ![c, c] ∘ s = ![c, c, v 0] := by
      funext i
      fin_cases i <;> simp [s, Equiv.swap_apply_def,
        oKg]
    change (∑ i, K y (Fin.append v ![g.orthonormalBasis y i, g.orthonormalBasis y i] ∘ s)) =
      (1 / 2 : ℝ) * D.j7 (cAm D.aF) y v
    simp only [hv, ibp]
    exact uUK D y (v 0)
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) x
  let B := FiberBundle.extend E b
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hB : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% B) e.baseSet :=
    avC b
  have hW (i : Fin 1) : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E))
      ∞ (T% (![B] i)) e.baseSet := by
    fin_cases i
    exact hB
  have hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) (fun y ↦ S1 y ![B y]) x := by
    have hs := hS1.2 e.baseSet e.open_baseSet ![B] hW
    have hp (y : M) : (fun i ↦ ![B] i y) = ![B y] := by
      funext i
      fin_cases i
      rfl
    simp only [hp] at hs
    exact (hs.contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have ffK (T : r6 n M 1) :
      D.j7 T x ![a, b] =
        mvfderiv (𝓡 n) (fun y ↦ T y ![B y]) x a -
          T x ![D.connection B x a] := by
    have htail (y : M) :
        (fun i : Fin 1 ↦ FiberBundle.extend (Qa ℝ (Fin n))
          (![a, b] i.succ) y) = ![B y] := by
      funext i
      fin_cases i
      rfl
    have hfun : (fun y ↦ T y (fun i : Fin 1 ↦
        FiberBundle.extend (Qa ℝ (Fin n)) (![a, b] i.succ) y)) =
        (fun y ↦ T y ![B y]) := by
      funext y
      exact congrArg (T y) (htail y)
    have hu (z : Qb (𝓡 n) x) :
        Function.update (fun j : Fin 1 ↦ ![a, b] j.succ) 0 z = ![z] := by
      funext i
      fin_cases i
      simp
    simp only [aO.j7, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Matrix.cons_val_zero, hu, add_zero]
    rw [hfun]
    rfl
  have jg : D.j7 (fun y v ↦ (1 / 2 : ℝ) * S1 y v) x ![a, b] =
      (1 / 2 : ℝ) * D.j7 S1 x ![a, b] := by
    rw [ffK, ffK]
    have hd : mvfderiv (𝓡 n) (fun y ↦ (1 / 2 : ℝ) * S1 y ![B y]) x a =
        (1 / 2 : ℝ) * mvfderiv (𝓡 n) (fun y ↦ S1 y ![B y]) x a := by
      erw [mvfderiv_fun_mul (mdifferentiableAt_const (c := (1 / 2 : ℝ))) hf]
      simp only [mvfderiv_const, add_apply, smul_apply, smul_eq_mul, zero_apply,
        mul_zero, add_zero]
    rw [hd]
    ring
  have hL : D.j7 (a2W g P) x ![a, b] =
      (1 / 2 : ℝ) * D.k8 D.aF x a b := by
    rw [he, jg]
    change (1 / 2 : ℝ) * D.j7
      (D.j7 (cAm D.aF)) x ![a, b] = _
    rw [jyF]
    rfl
  have hv (c d : Qb (𝓡 n) x) : ![b, c, d] ∘ s = ![c, d, b] := by
    funext i
    fin_cases i <;> simp [s, Equiv.swap_apply_def]
  have hterm (c : Qb (𝓡 n) x) :
      D.j7 (b5N K s) x ![a, b, c, c] =
        D.j7 K x ![a, c, c, b] := by
    have hp := esb D hK s x a ![b, c, c]
    rw [hv] at hp
    exact hp
  have ht := d7p D
    (fMt hK s) x ![a, b]
  rw [hL] at ht
  simp only [a2W, ibG, Matrix.cons_val_zero,
    Matrix.cons_val_one] at ht
  simpa only [hterm, K, aO.aaC] using ht.symm
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private def d7q {i j r : ℕ}
    (σ : (Fin (4 + i) ⊕ Fin (4 + j)) ≃ Fin r) :
    (Fin (4+i) ⊕ Fin (4+(j+1))) ≃ Fin (r+1) :=
  (((Equiv.refl (Fin (4+i))).sumCongr
      ((finSuccEquiv (4+j)).trans
        (Equiv.optionEquivSumPUnit.{0, 0} (Fin (4+j))))).trans
      (Equiv.sumAssoc (Fin (4+i)) (Fin (4+j)) PUnit.{1}).symm).trans
    ((σ.sumCongr (Equiv.refl PUnit.{1})).trans
      ((finSuccEquiv r).trans (Equiv.optionEquivSumPUnit.{0, 0} (Fin r))).symm)
private def ffF {i j r : ℕ}
    (σ : (Fin (4 + i) ⊕ Fin (4 + j)) ≃ Fin r) :
    (Fin (4+(i+1)) ⊕ Fin (4+j)) ≃ Fin (r+1) :=
  (Equiv.sumComm (Fin (4+(i+1))) (Fin (4+j))).trans
    (d7q (i := j) (j := i)
      ((Equiv.sumComm (Fin (4+j)) (Fin (4+i))).trans σ))
private noncomputable def bIC (D : aO g)
    (i j : ℕ) {r : ℕ}
    (σ : (Fin (4 + i) ⊕ Fin (4 + j)) ≃ Fin r) :
    r6 n M r :=
  fun x v ↦
    D.aaC D.wX i x
      (fun a ↦ v (σ (Sum.inl a))) *
    D.aaC D.wX j x
      (fun b ↦ v (σ (Sum.inr b)))
set_option backward.isDefEq.respectTransparency false in
private theorem oJr
    (D : aO g) (i j : ℕ) {r : ℕ}
    (σ : (Fin (4 + i) ⊕ Fin (4 + j)) ≃ Fin r) :
    vX (bIC D i j σ) := by
  have hs (m : ℕ) : vX
      (D.aaC D.wX m) := by
    induction m with
    | zero => exact isSmoothCovariantTensor_riemannEvaluation D
    | succ m ih => exact aBA D ih
  constructor
  · intro x
    obtain ⟨A, hA⟩ := (hs i).1 x
    obtain ⟨B, hB⟩ := (hs j).1 x
    refine ⟨((TensorProduct.lid ℝ ℝ).toLinearMap.compMultilinearMap
      (A.domCoprod B)).domDomCongr σ, ?_⟩
    intro v
    change _ = (TensorProduct.lid ℝ ℝ)
      (TensorProduct.tmul ℝ (A (fun a ↦ v (σ (Sum.inl a))))
        (B (fun b ↦ v (σ (Sum.inr b)))))
    simp only [TensorProduct.lid_tmul, smul_eq_mul, bIC, hA, hB]
  · intro V hV X hX
    exact ((hs i).2 V hV (fun a ↦ X (σ (Sum.inl a)))
      (fun a ↦ hX (σ (Sum.inl a)))).mul
      ((hs j).2 V hV (fun b ↦ X (σ (Sum.inr b)))
        (fun b ↦ hX (σ (Sum.inr b))))
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uSm
    (D : aO g) (i j : ℕ) {r : ℕ}
    (σ : (Fin (4 + i) ⊕ Fin (4 + j)) ≃ Fin r)
    (x : M) (v : Fin (r + 1) → Qb (𝓡 n) x) :
    D.j7 (bIC D i j σ) x v =
      bIC D (i+1) j (ffF σ) x v +
      bIC D i (j+1) (d7q σ) x v := by
  classical
  let u := v 0
  let w : Fin r → Qb (𝓡 n) x := fun a ↦ v a.succ
  have hv : Fin.cons u w = v := by
    funext a
    cases a using Fin.cases <;> rfl
  rw [← hv]
  let S := D.aaC D.wX i
  let T := D.aaC D.wX j
  have hs (m : ℕ) : vX
      (D.aaC D.wX m) := by
    induction m with
    | zero => exact isSmoothCovariantTensor_riemannEvaluation D
    | succ m ih => exact aBA D ih
  have hLl : (fun a : Fin (4+(i+1)) ↦
      (Fin.cons u w : Fin (r+1) → Qb (𝓡 n) x)
        (ffF σ (Sum.inl a))) =
      (Fin.cons u (fun a : Fin (4+i) ↦ w (σ (Sum.inl a))) :
        Fin (4+(i+1)) → Qb (𝓡 n) x) := by
    funext a
    cases a using Fin.cases <;>
      simp [ffF, d7q, Equiv.sumCongr]
  have hLr : (fun b : Fin (4+j) ↦
      (Fin.cons u w : Fin (r+1) → Qb (𝓡 n) x)
        (ffF σ (Sum.inr b))) =
      (fun b ↦ w (σ (Sum.inr b))) := by
    funext b
    simp [ffF, d7q, Equiv.sumCongr]
  have hRl : (fun a : Fin (4+i) ↦
      (Fin.cons u w : Fin (r+1) → Qb (𝓡 n) x)
        (d7q σ (Sum.inl a))) =
      (fun a ↦ w (σ (Sum.inl a))) := by
    funext a
    simp [d7q, Equiv.sumCongr]
  have hRr : (fun b : Fin (4+(j+1)) ↦
      (Fin.cons u w : Fin (r+1) → Qb (𝓡 n) x)
        (d7q σ (Sum.inr b))) =
      (Fin.cons u (fun b : Fin (4+j) ↦ w (σ (Sum.inr b))) :
        Fin (4+(j+1)) → Qb (𝓡 n) x) := by
    funext b
    cases b using Fin.cases <;> simp [d7q, Equiv.sumCongr]
  conv_rhs => simp only [bIC, hLl, hLr, hRl, hRr]
  change D.j7 (bIC D i j σ) x
      (Fin.cons u w) =
    D.j7 S x (Fin.cons u (fun a ↦ w (σ (Sum.inl a)))) *
      T x (fun b ↦ w (σ (Sum.inr b))) +
    S x (fun a ↦ w (σ (Sum.inl a))) *
      D.j7 T x (Fin.cons u (fun b ↦ w (σ (Sum.inr b))))
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) x
  let W (a : Fin r) := FiberBundle.extend E (w a)
  let s := fun y ↦ S y (fun a ↦ W (σ (Sum.inl a)) y)
  let t := fun y ↦ T y (fun b ↦ W (σ (Sum.inr b)) y)
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hW (a : Fin r) : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E))
      ∞ (T% (W a)) e.baseSet := avC (w a)
  have hsd : Qm (𝓡 n) 𝓘(ℝ, ℝ) s x :=
    (((hs i).2 e.baseSet e.open_baseSet (fun a ↦ W (σ (Sum.inl a)))
      (fun a ↦ hW (σ (Sum.inl a)))).contMDiffAt
        (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have htd : Qm (𝓡 n) 𝓘(ℝ, ℝ) t x :=
    (((hs j).2 e.baseSet e.open_baseSet (fun b ↦ W (σ (Sum.inr b)))
      (fun b ↦ hW (σ (Sum.inr b)))).contMDiffAt
        (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd : mvfderiv (𝓡 n)
      (fun y ↦ bIC D i j σ y (fun a ↦ W a y)) x u =
      S x (fun a ↦ w (σ (Sum.inl a))) * mvfderiv (𝓡 n) t x u +
      T x (fun b ↦ w (σ (Sum.inr b))) * mvfderiv (𝓡 n) s x u := by
    have he := congrArg (fun A ↦ A u) (mvfderiv_fun_mul hsd htd)
    simpa only [s, t, W, S, T, bIC, add_apply, smul_apply,
      smul_eq_mul, FiberBundle.extend_apply_self] using he
  let c := fun a ↦ D.connection (W a) x u
  have hleft (a : Fin (4+i)) :
      bIC D i j σ x (Function.update w (σ (Sum.inl a))
        (c (σ (Sum.inl a)))) =
      S x (Function.update (fun b ↦ w (σ (Sum.inl b))) a (c (σ (Sum.inl a)))) *
        T x (fun b ↦ w (σ (Sum.inr b))) := by
    simp only [bIC, Function.update_apply_equiv_apply,
      Equiv.symm_apply_apply, Sum.update_inl_apply_inl, Sum.update_inl_apply_inr,
      Function.comp_def, S, T]
  have hright (b : Fin (4+j)) :
      bIC D i j σ x (Function.update w (σ (Sum.inr b))
        (c (σ (Sum.inr b)))) =
      S x (fun a ↦ w (σ (Sum.inl a))) *
        T x (Function.update (fun a ↦ w (σ (Sum.inr a))) b (c (σ (Sum.inr b)))) := by
    simp only [bIC, Function.update_apply_equiv_apply,
      Equiv.symm_apply_apply, Sum.update_inr_apply_inl, Sum.update_inr_apply_inr,
      Function.comp_def, S, T]
  have hc : (∑ a, bIC D i j σ x (Function.update w a (c a))) =
      (∑ a, S x (Function.update (fun b ↦ w (σ (Sum.inl b))) a
        (c (σ (Sum.inl a))))) * T x (fun b ↦ w (σ (Sum.inr b))) +
      S x (fun a ↦ w (σ (Sum.inl a))) *
        (∑ b, T x (Function.update (fun a ↦ w (σ (Sum.inr a))) b
          (c (σ (Sum.inr b))))) := by
    rw [← σ.sum_comp (fun a ↦ bIC D i j σ x
      (Function.update w a (c a))), Fintype.sum_sum_type]
    simp only [hleft, hright, ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [aO.j7, Fin.cons_zero, Fin.cons_succ]
  change mvfderiv (𝓡 n)
    (fun y ↦ bIC D i j σ y (fun a ↦ W a y)) x u -
      (∑ a, bIC D i j σ x (Function.update w a (c a))) = _
  rw [hd, hc]
  dsimp only [s, t, c, W]
  ring
set_option backward.isDefEq.respectTransparency false in
private theorem uSn (D : aO g)
    (i j : ℕ) {r : ℕ}
    (σ : (Fin (4 + i) ⊕ Fin (4 + j)) ≃ Fin r) (x : M) :
    g.acp (bIC D i j σ) x =
      D.aah i x * D.aah j x := by
  classical
  let d := Module.finrank ℝ (Qb (𝓡 n) x)
  let b := g.orthonormalBasis x
  let S := fun a : Fin (4+i) → Fin d ↦
    D.aaC D.wX i x (fun z ↦ b (a z))
  let T := fun a : Fin (4+j) → Fin d ↦
    D.aaC D.wX j x (fun z ↦ b (a z))
  let e : (Fin r → Fin d) ≃ (Fin (4+i) → Fin d) × (Fin (4+j) → Fin d) :=
    (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  have hsum : (∑ a : Fin r → Fin d,
      (bIC D i j σ x (fun z ↦ b (a z))) ^ 2) =
      (∑ a, (S a) ^ 2) * ∑ a, (T a) ^ 2 := by
    calc
      _ = ∑ a : Fin r → Fin d, (S (e a).1) ^ 2 * (T (e a).2) ^ 2 := by
        apply Finset.sum_congr rfl
        intro a _
        exact mul_pow _ _ 2
      _ = ∑ p : (Fin (4+i) → Fin d) × (Fin (4+j) → Fin d),
          (S p.1) ^ 2 * (T p.2) ^ 2 :=
        e.sum_comp (fun p : (Fin (4+i) → Fin d) × (Fin (4+j) → Fin d) ↦
          (S p.1) ^ 2 * (T p.2) ^ 2)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
  change Real.sqrt (∑ a : Fin r → Fin d,
    (bIC D i j σ x (fun z ↦ b (a z))) ^ 2) =
      Real.sqrt (∑ a, (S a) ^ 2) * Real.sqrt (∑ a, (T a) ^ 2)
  rw [hsum, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
noncomputable def b0X (D : aO g)
    (i j : ℕ) {k : ℕ}
    (σ : (Fin (4 + i) ⊕ Fin (4 + j)) ≃ Fin (k + 4)) :
    r6 n M k :=
  fun x v ↦
    let b := g.orthonormalBasis x
    ∑ p, ∑ q,
      (let W := Fin.append v ![b p, b p, b q, b q]
       D.aaC D.wX i x
         (fun a ↦ W (σ (Sum.inl a))) *
       D.aaC D.wX j x
         (fun c ↦ W (σ (Sum.inr c))))
private theorem jyK
    (D : aO g) (i j : ℕ) {k : ℕ}
    (σ : (Fin (4 + i) ⊕ Fin (4 + j)) ≃ Fin (k + 4)) :
    b0X D i j σ =
      a2W g (a2W g (bIC D i j σ)) := by
  funext x v
  have ha (p q : Qb (𝓡 n) x) :
      Fin.append (Fin.append v ![p, p]) ![q, q] =
        Fin.append v ![p, p, q, q] := by
    have ht : Fin.append ![p, p] ![q, q] = ![p, p, q, q] := by
      funext a
      fin_cases a <;> rfl
    rw [Fin.append_assoc, ht]
    funext a
    rfl
  simp only [b0X, a2W, bIC, ha]
set_option backward.isDefEq.respectTransparency false in
private theorem uSo
    (D : aO g) (i j : ℕ) {k : ℕ}
    (σ : (Fin (4 + i) ⊕ Fin (4 + j)) ≃ Fin (k + 4))
    (x : M) (v : Fin (k + 1) → Qb (𝓡 n) x) :
    D.j7 (b0X D i j σ) x v =
      b0X D (i+1) j (ffF σ) x v +
      b0X D i (j+1) (d7q σ) x v := by
  have hP := oJr D i j σ
  have hder : D.j7 (bIC D i j σ) =
      (fun y w ↦ bIC D (i+1) j (ffF σ) y w +
        bIC D i (j+1) (d7q σ) y w) := by
    funext y w
    exact uSm D i j σ y w
  rw [jyK,
    d7p D
      (ffE g hP)]
  have ht : D.j7 (a2W g
      (bIC D i j σ)) =
      a2W g (D.j7 (bIC D i j σ)) := by
    funext y w
    exact d7p D hP y w
  rw [ht, hder, jyK,
    jyK]
  simp only [a2W, Finset.sum_add_distrib]
theorem oJs
    (D : aO g) (i j : ℕ) {k : ℕ}
    (σ : (Fin (4 + i) ⊕ Fin (4 + j)) ≃ Fin (k + 4)) :
    vX (b0X D i j σ) := by
  rw [jyK]
  exact ffE g
    (ffE g
      (oJr D i j σ))
theorem uSp
    (D : aO g) (i j : ℕ) {k : ℕ}
    (σ : (Fin (4 + i) ⊕ Fin (4 + j)) ≃ Fin (k + 4)) :
    ∃ σL : (Fin (4+(i+1)) ⊕ Fin (4+j)) ≃ Fin ((k+1)+4),
    ∃ σR : (Fin (4+i) ⊕ Fin (4+(j+1))) ≃ Fin ((k+1)+4),
      D.j7 (b0X D i j σ) =
        fun x v ↦ b0X D (i+1) j σL x v +
          b0X D i (j+1) σR x v := by
  refine ⟨ffF σ, d7q σ, ?_⟩
  funext x v
  exact uSo D i j σ x v
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem uSq (D : aO g)
    (i j : ℕ) {k : ℕ}
    (σ : (Fin (4 + i) ⊕ Fin (4 + j)) ≃ Fin (k + 4)) (x : M) :
    g.acp (b0X D i j σ) x ≤
      (Module.finrank ℝ (Qb (𝓡 n) x) : ℝ) *
        D.aah i x * D.aah j x := by
  classical
  let d := Module.finrank ℝ (Qb (𝓡 n) x)
  let b := g.orthonormalBasis x
  let P := bIC D i j σ
  let C := b0X D i j σ
  let diag : (Fin k → Fin d) × (Fin d × Fin d) → (Fin (k+4) → Fin d) :=
    fun z ↦ Fin.append z.1 ![z.2.1, z.2.1, z.2.2, z.2.2]
  let f := fun a : Fin (k+4) → Fin d ↦ (P x (fun z ↦ b (a z))) ^ 2
  have hf (a : Fin (k+4) → Fin d) : 0 ≤ f a := sq_nonneg _
  have hdiag (a : Fin k → Fin d) (p q : Fin d) :
      (fun z ↦ b (diag (a, p, q) z)) =
        Fin.append (fun z ↦ b (a z)) ![b p, b p, b q, b q] := by
    funext z
    refine Fin.addCases ?_ ?_ z
    · intro s
      simp only [diag, Fin.append_left]
    · intro s
      simp only [diag, Fin.append_right]
      fin_cases s <;> rfl
  have hinj : Function.Injective diag := by
    rintro ⟨a, p, q⟩ ⟨a', p', q'⟩ he
    have ha : a = a' := by
      funext s
      simpa only [diag, Fin.append_left] using congrFun he (Fin.castAdd 4 s)
    have hp : p = p' := by
      simpa only [diag, Fin.append_right, Matrix.cons_val_zero] using
        congrFun he (Fin.natAdd k (0 : Fin 4))
    have hq : q = q' := by
      simpa only [diag, Fin.append_right, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] using
        congrFun he (Fin.natAdd k (2 : Fin 4))
    exact Prod.ext ha (Prod.ext hp hq)
  have hpoint (a : Fin k → Fin d) :
      (C x (fun z ↦ b (a z))) ^ 2 ≤
        (d : ℝ) ^ 2 * ∑ pq : Fin d × Fin d, f (diag (a, pq)) := by
    have he : C x (fun z ↦ b (a z)) =
        ∑ pq : Fin d × Fin d, P x (fun z ↦ b (diag (a, pq) z)) := by
      rw [Fintype.sum_prod_type]
      simp only [hdiag, C, P, b0X, bIC, b]
      rfl
    rw [he]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin d × Fin d ↦ (1 : ℝ))
      (fun pq ↦ P x (fun z ↦ b (diag (a, pq) z)))
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_mul, pow_two, f] using hcs
  have bOz : (∑ a : Fin k → Fin d, ∑ pq : Fin d × Fin d,
      f (diag (a, pq))) ≤ ∑ a : Fin (k+4) → Fin d, f a := by
    calc
      _ = ∑ z : (Fin k → Fin d) × (Fin d × Fin d), f (diag z) :=
        (Fintype.sum_prod_type _).symm
      _ = ∑ a ∈ Finset.univ.image diag, f a := by
        rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun a _ _ ↦ hf a)
  have eqC : (∑ a : Fin k → Fin d, (C x (fun z ↦ b (a z))) ^ 2) ≤
      (d : ℝ) ^ 2 * ∑ a : Fin (k+4) → Fin d, f a := by
    calc
      _ ≤ ∑ a : Fin k → Fin d, (d : ℝ) ^ 2 *
          ∑ pq : Fin d × Fin d, f (diag (a, pq)) :=
        Finset.sum_le_sum fun a _ ↦ hpoint a
      _ = (d : ℝ) ^ 2 *
          (∑ a : Fin k → Fin d, ∑ pq : Fin d × Fin d, f (diag (a, pq))) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left bOz (sq_nonneg _)
  have hnorm : g.acp C x ≤ (d : ℝ) * g.acp P x := by
    change Real.sqrt (∑ a : Fin k → Fin d, (C x (fun z ↦ b (a z))) ^ 2) ≤
      (d : ℝ) * Real.sqrt (∑ a : Fin (k+4) → Fin d, f a)
    apply (Real.sqrt_le_iff).2
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun a _ ↦ hf a)]
    exact eqC
  calc
    g.acp (b0X D i j σ) x ≤
        (d : ℝ) * g.acp (bIC D i j σ) x := hnorm
    _ = _ := by rw [uSn]; ring
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def c0w (g : RiemannianMetric n M) {r : ℕ}
    (S T : r6 n M r) (x : M) : ℝ :=
  let b := g.orthonormalBasis x
  ∑ a : Fin r → Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
    S x (fun i => b (a i)) * T x (fun i => b (a i))
def bSQ {r : ℕ} {V : Type*} (a : Fin r → V) : Fin (r * 2) → V :=
  fun j => a ((finProdFinEquiv.symm j).1)
def b0W {k l : ℕ} (h : k = l)
    (T : r6 n M k) : r6 n M l :=
  fun x v => T x (fun i => v (Fin.cast h i))
noncomputable def caN (g : RiemannianMetric n M) {p r : ℕ}
    (A : r6 n M (p + r * 2)) : r6 n M p :=
  fun x v =>
    let b := g.orthonormalBasis x
    ∑ a : Fin r → Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
      A x (Fin.append v (bSQ (fun i => b (a i))))
omit [Qe (𝓡 n) ∞ M] in
private theorem oJo {k l m : ℕ} (h : k = l) (h' : l = m)
    (T : r6 n M k) :
    b0W h' (b0W h T) = b0W (h.trans h') T := by
  cases h
  cases h'
  rfl
private theorem lhz {k l : ℕ} (h : k = l)
    {T : r6 n M k} (hT : vX T) :
    vX (b0W h T) := by
  cases h
  exact hT
private theorem oJp (D : aO g)
    {k l : ℕ} (h : k = l) (T : r6 n M k) :
    D.j7 (b0W h T) =
      b0W (congrArg (fun j => j + 1) h) (D.j7 T) := by
  cases h
  rfl
private theorem uSa (g : RiemannianMetric n M)
    {k l : ℕ} (h : k = l) (T : r6 n M (k + 2)) :
    b0W h (a2W g T) =
      a2W g (b0W (congrArg (fun j => j + 2) h) T) := by
  cases h
  rfl
private theorem uSb {r : ℕ} {α : Type*}
    (a : Fin r → α) (z : α) (h : (r + 1) * 2 = r * 2 + 2) :
    (fun j => Fin.append (bSQ a) ![z, z] (Fin.cast h j)) =
      bSQ (Fin.snoc a z) := by
  funext j
  obtain ⟨⟨q, k⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hd : bSQ (Fin.snoc a z) (finProdFinEquiv (q, k)) =
      (Fin.snoc a z : Fin (r + 1) → α) q := by
    simp only [bSQ, Equiv.symm_apply_apply]
  rw [hd]
  cases q using Fin.lastCases with
  | last =>
    have hi : Fin.cast h (finProdFinEquiv (Fin.last r, k)) = Fin.natAdd (r * 2) k := by
      apply Fin.ext
      simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
    rw [hi, Fin.append_right, Fin.snoc_last]
    fin_cases k <;> rfl
  | cast q =>
    have hi : Fin.cast h (finProdFinEquiv (q.castSucc, k)) =
        Fin.castAdd 2 (finProdFinEquiv (q, k)) := by
      apply Fin.ext
      rfl
    rw [hi, Fin.append_left, Fin.snoc_castSucc]
    simp only [bSQ, Equiv.symm_apply_apply]
private theorem uSc {p r : ℕ} {α : Type*}
    (v : Fin p → α) (a : Fin r → α) (z : α)
    (h : p + (r + 1) * 2 = (p + r * 2) + 2) :
    (fun j => Fin.append (Fin.append v (bSQ a)) ![z, z] (Fin.cast h j)) =
      Fin.append v (bSQ (Fin.snoc a z)) := by
  have ha : Fin.append (Fin.append v (bSQ a)) ![z, z] =
      Fin.append v (Fin.append (bSQ a) ![z, z]) := by
    simpa only [Fin.cast_refl, Function.comp_id] using
      Fin.append_assoc v (bSQ a) ![z, z]
  rw [ha]
  let h0 : (r + 1) * 2 = r * 2 + 2 := by omega
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    have hi : Fin.cast h (Fin.castAdd ((r + 1) * 2) i) = Fin.castAdd (r * 2 + 2) i := by
      apply Fin.ext
      rfl
    rw [hi, Fin.append_left, Fin.append_left]
  · intro i
    have hi : Fin.cast h (Fin.natAdd p i) = Fin.natAdd p (Fin.cast h0 i) := by
      apply Fin.ext
      rfl
    rw [hi, Fin.append_right, Fin.append_right]
    exact congrFun (uSb a z h0) i
private theorem oJq (g : RiemannianMetric n M) {p : ℕ}
    (A : r6 n M p) : caN (r := 0) g A = A := by
  classical
  funext x v
  have ha (a : Fin 0 → Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      Fin.append v (bSQ (fun i => g.orthonormalBasis x (a i))) = v := by
    simpa only [Fin.cast_refl, Function.comp_id] using
      Fin.append_right_nil v (bSQ (fun i => g.orthonormalBasis x (a i))) rfl
  simp only [caN, ha, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, pow_zero, one_smul]
private theorem lhA (g : RiemannianMetric n M) {p r : ℕ}
    (A : r6 n M (p + (r + 1) * 2)) :
    caN g A =
      caN g
        (a2W g
          (b0W (show p + (r + 1) * 2 = (p + r * 2) + 2 from by omega) A)) := by
  classical
  funext x v
  let d := Module.finrank ℝ (Qb (𝓡 n) x)
  let b := g.orthonormalBasis x
  let h : p + (r + 1) * 2 = (p + r * 2) + 2 := by omega
  let f (a : Fin (r + 1) → Fin d) :=
    A x (Fin.append v (bSQ (fun i => b (a i))))
  have hsum : (∑ a, f a) = ∑ i : Fin d, ∑ a : Fin r → Fin d, f (Fin.snoc a i) := by
    calc
      _ = ∑ ia : Fin d × (Fin r → Fin d), f (Fin.snoc ia.2 ia.1) :=
        ((Fin.snocEquiv (fun _ : Fin (r + 1) => Fin d)).sum_comp f).symm
      _ = _ := by rw [Fintype.sum_prod_type]
  change (∑ a, f a) = ∑ a : Fin r → Fin d, ∑ i : Fin d,
    A x (fun j => Fin.append (Fin.append v (bSQ (fun k => b (a k))))
      ![b i, b i] (Fin.cast h j))
  rw [hsum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  have hb : (fun j => b ((Fin.snoc a i : Fin (r + 1) → Fin d) j)) =
      Fin.snoc (fun j => b (a j)) (b i) :=
    Fin.comp_snoc b a i
  change A x (Fin.append v
    (bSQ (fun j => b ((Fin.snoc a i : Fin (r + 1) → Fin d) j)))) = _
  rw [hb]
  exact congrArg (A x) (uSc v (fun j => b (a j)) (b i) h).symm
theorem uRQ (g : RiemannianMetric n M) {p r : ℕ}
    {A : r6 n M (p + r * 2)}
    (hA : vX A) : vX (caN g A) := by
  induction r generalizing p with
  | zero => simpa only [oJq] using hA
  | succ r ih =>
    rw [lhA]
    exact ih (ffE g
      (lhz (by omega) hA))
private theorem lhB {p q : ℕ} {α : Type*}
    (u : α) (v : Fin p → α) (w : Fin q → α)
    (h : (p + q) + 1 = (p + 1) + q) :
    (fun j => Fin.append (Fin.cons u v) w (Fin.cast h j)) =
      Fin.cons u (Fin.append v w) := by
  funext j
  rw [Fin.append_cons]
  simp only [Function.comp_apply]
  apply congrArg (Fin.cons u (Fin.append v w))
  apply Fin.ext
  rfl
private theorem uSd {k l : ℕ} {α : Type*}
    (h : k = l) (u : α) (v : Fin l → α) :
    (fun j => (Fin.cons u v : Fin (l + 1) → α)
      (Fin.cast (congrArg (fun i => i + 1) h) j)) =
      (Fin.cons u (fun i => v (Fin.cast h i)) : Fin (k + 1) → α) := by
  cases h
  rfl
private theorem uSe {p q : ℕ} {α : Type*}
    (u v : α) (w : Fin p → α) (z : Fin q → α)
    (h : (p + q) + 2 = (p + 2) + q) :
    (fun j => Fin.append (Fin.cons u (Fin.cons v w)) z (Fin.cast h j)) =
      Fin.cons u (Fin.cons v (Fin.append w z)) := by
  let h0 : (p + q) + 1 = (p + 1) + q := by omega
  let h1 : ((p + 1) + q) + 1 = (p + 2) + q := by omega
  have H0 := lhB v w z h0
  have H1 := lhB u (Fin.cons v w) z h1
  calc
    _ = (fun j : Fin ((p + q) + 2) =>
        (Fin.cons u (Fin.append (Fin.cons v w) z) : Fin (((p + 1) + q) + 1) → α)
        (Fin.cast (congrArg (fun i => i + 1) h0) j)) := by
      funext j
      exact congrFun H1 (Fin.cast (congrArg (fun i => i + 1) h0) j)
    _ = (Fin.cons u
        (fun i => Fin.append (Fin.cons v w) z (Fin.cast h0 i)) :
        Fin ((p + q) + 2) → α) :=
      uSd h0 u (Fin.append (Fin.cons v w) z)
    _ = _ := congrArg
      (fun t : Fin ((p + q) + 1) → α =>
        (Fin.cons u t : Fin ((p + q) + 2) → α)) H0
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem lhC (D : aO g)
    {p r : ℕ} {A : r6 n M (p + r * 2)}
    (hA : vX A) :
    D.j7 (caN g A) =
      caN g
        (b0W (show (p + r * 2) + 1 = (p + 1) + r * 2 from by omega)
          (D.j7 A)) := by
  induction r generalizing p with
  | zero =>
    simp only [oJq]
    rfl
  | succ r ih =>
    let A0 : r6 n M ((p + r * 2) + 2) :=
      b0W (show p + (r + 1) * 2 = (p + r * 2) + 2 from by omega) A
    have hA0 : vX A0 :=
      lhz (by omega) hA
    have hD0 : D.j7 (a2W g A0) =
        a2W g (D.j7 A0) := by
      funext x v
      exact d7p D hA0 x v
    rw [lhA]
    change D.j7 (caN g (a2W g A0)) = _
    rw [ih (ffE g hA0), hD0,
      uSa, lhA]
    simp only [A0, oJp, oJo]
set_option backward.isDefEq.respectTransparency false in
theorem uSf (D : aO g)
    {p r : ℕ} {A : r6 n M (p + r * 2)}
    (hA : vX A) (x : M) (u : Qb (𝓡 n) x)
    (v : Fin p → Qb (𝓡 n) x) :
    D.j7 (caN g A) x (Fin.cons u v) =
      ∑ a : Fin r → Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
        D.j7 A x
          (Fin.cons u (Fin.append v (bSQ (fun i => g.orthonormalBasis x (a i))))) := by
  classical
  rw [lhC D hA]
  simp only [caN, b0W]
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg (D.j7 A x)
  exact lhB u v (bSQ (fun i => g.orthonormalBasis x (a i))) (by omega)
set_option backward.isDefEq.respectTransparency false in
private theorem uSg (D : aO g)
    {p r : ℕ} {A : r6 n M (p + r * 2)}
    (hA : vX A) :
    D.aaC (caN g A) 2 =
      caN g
        (b0W (show (p + r * 2) + 2 = (p + 2) + r * 2 from by omega)
          (D.aaC A 2)) := by
  let B : r6 n M ((p + 1) + r * 2) :=
    b0W (show (p + r * 2) + 1 = (p + 1) + r * 2 from by omega)
      (D.j7 A)
  have hB : vX B := lhz (by omega)
    (aBA D hA)
  have h1 : D.j7 (caN g A) = caN g B :=
    lhC D hA
  change D.j7 (D.j7 (caN g A)) = _
  rw [h1, lhC D hB]
  simp only [B, oJp, oJo,
    aO.aaC]
set_option backward.isDefEq.respectTransparency false in
theorem uRS (D : aO g)
    {p r : ℕ} {A : r6 n M (p + r * 2)}
    (hA : vX A) (x : M) (u v : Qb (𝓡 n) x)
    (w : Fin p → Qb (𝓡 n) x) :
    D.aaC (caN g A) 2 x
        (Fin.cons u (Fin.cons v w)) =
      ∑ a : Fin r → Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
        D.aaC A 2 x
          (Fin.cons u (Fin.cons v
            (Fin.append w (bSQ (fun i => g.orthonormalBasis x (a i)))))) := by
  classical
  rw [uSg D hA]
  simp only [caN, b0W]
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg (D.aaC A 2 x)
  exact uSe u v w
    (bSQ (fun i => g.orthonormalBasis x (a i))) (by omega)
end PoincareMT.aaH
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "End" => E →L[ℝ] E
local notation "Data" => ℝ × ((E × (E × End)) × ((E × End) × (E × End)))
def liG {κ : Type*}
    (c : κ → Qu M E) (K : κ → Set M)
    (a b L R : ℝ) (k l r : κ) : Set Data :=
  fMM a b L R ((c k) '' K k)
    ((c l) '' (K k ∩ K l)) ((c r) '' (K k ∩ K r))
theorem uWo [T2Space M]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D : aO g)
    (c : κ → Qu M E) (K : κ → Set M)
    (hc : ∀ k, Qf (𝓡 n) 𝓘(ℝ, E) ∞ (c k) (c k).source)
    (hi : ∀ k, Qf 𝓘(ℝ, E) (𝓡 n) ∞ (c k).symm (c k).target)
    (hK : ∀ k, Qk (K k)) (hKs : ∀ k, K k ⊆ (c k).source)
    (a b : ι → ℝ) (hab : ∀ i, a i < b i)
    (L R : ℝ) (hL : 1 ≤ L) (hR : 0 ≤ R) :
    ∃ ρ B : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ B ∧
      ∀ (i : ι) (k l r : κ),
        liG c K (a i) (b i) L R k l r ×ˢ
            Metric.closedBall (0 : E) ρ ⊆
          dnc D (c k) (c l) (c r) (a i) (b i) ∧
        ∀ p ∈ liG c K (a i) (b i) L R k l r,
          let f := clS g D (c k) (c l) (c r) (a i) (b i) p
          ‖fderiv ℝ f 0‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) 0‖ ≤ B ∧
          (∀ v w, fderiv ℝ (fderiv ℝ f) 0 v w =
            fderiv ℝ (fderiv ℝ f) 0 w v) ∧
          ∀ z, ‖z‖ ≤ ρ →
            |f z - f 0 - fderiv ℝ f 0 z - fderiv ℝ (fderiv ℝ f) 0 z z / 2| ≤
              B * ‖z‖ ^ 3 := by
  classical
  have lP (k l r : κ) := oLq (c k) (c l) (c r)
    (hK k) (hK l) (hK r) (hKs k) (hKs l) (hKs r)
  have hlocal (j : ι × κ × κ × κ) :=
    uXR D
      (hc j.2.1) (hi j.2.1) (hc j.2.2.1) (hi j.2.2.1)
      (hc j.2.2.2) (hi j.2.2.2) (a j.1) (b j.1) L R (hab j.1) hL hR
      (lP j.2.1 j.2.2.1 j.2.2.2).1
      (lP j.2.1 j.2.2.1 j.2.2.2).2.1
      (lP j.2.1 j.2.2.1 j.2.2.2).2.2.1
      (lP j.2.1 j.2.2.1 j.2.2.2).2.2.2.1
      (lP j.2.1 j.2.2.1 j.2.2.2).2.2.2.2.1
      (lP j.2.1 j.2.2.1 j.2.2.2).2.2.2.2.2
  choose ρj Bj hρj oLs hBj hdomain hbound using hlocal
  let ρ : ℝ := ∏ j, ρj j
  let B : ℝ := 1 + ∑ j, Bj j
  have hρ : 0 < ρ := Finset.prod_pos (fun j _ => hρj j)
  have hρ1 : ρ ≤ 1 :=
    Finset.prod_le_one (fun j _ => (hρj j).le) (fun j _ => oLs j)
  have crX (j : ι × κ × κ × κ) : ρ ≤ ρj j := by
    have hsubset : ({j} : Finset (ι × κ × κ × κ)) ⊆ Finset.univ :=
      Finset.subset_univ _
    simpa only [Finset.prod_singleton] using
      Finset.prod_le_prod_of_subset_of_le_one hsubset
        (fun k _ => (hρj k).le) (fun k _ _ => oLs k)
  have hsum : 0 ≤ ∑ j, Bj j :=
    Finset.sum_nonneg (fun j _ => zero_le_one.trans (hBj j))
  have hB : 1 ≤ B := by dsimp only [B]; linarith only [hsum]
  have fC5 (j : ι × κ × κ × κ) : Bj j ≤ B := by
    have af9 := Finset.single_le_sum
      (fun k (_ : k ∈ (Finset.univ : Finset (ι × κ × κ × κ))) =>
        zero_le_one.trans (hBj k)) (Finset.mem_univ j)
    dsimp only [B]
    linarith only [af9]
  refine ⟨ρ, B, hρ, hρ1, hB, ?_⟩
  intro i k l r
  let j : ι × κ × κ × κ := (i, k, l, r)
  constructor
  · intro q hq
    exact hdomain j ⟨hq.1, Metric.closedBall_subset_closedBall (crX j) hq.2⟩
  · intro p hp
    obtain ⟨fO, kJ, hsym, yJ⟩ := hbound j p hp
    refine ⟨fO.trans (fC5 j), kJ.trans (fC5 j), hsym, ?_⟩
    intro z hz
    exact (yJ z (hz.trans (crX j))).trans
      (mul_le_mul_of_nonneg_right (fC5 j) (pow_nonneg (norm_nonneg z) 3))
end PoincareMT.aaH
end
section
open Set
open scoped Topology Manifold ContDiff Bundle NNReal
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
private theorem uXh
    {c : Qu M E}
    (hc : Qf (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qf 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {K : Set M} (hKs : K ⊆ c.source) {L : ℝ} (hL : 1 ≤ L)
    (d7 : ∀ z ∈ c '' K, ∀ v : E,
      ‖v‖ ≤ L * Real.sqrt (aIf g c z v v))
    {y : M} (hy : y ∈ K) (P : E →L[ℝ] E)
    (hP : ∀ v w, g.inner y (ayx c (P v) y)
      (ayx c (P w) y) = inner ℝ v w) :
    ‖P‖ ≤ L := by
  apply P.opNorm_le_bound (zero_le_one.trans hL)
  intro v
  have hdiag : aIf g c (c y) (P v) (P v) = ‖v‖ ^ 2 := by
    rw [gtG hc hi (hKs hy), hP, real_inner_self_eq_norm_sq]
  calc
    ‖P v‖ ≤ L * Real.sqrt (aIf g c (c y) (P v) (P v)) :=
      d7 (c y) (mem_image_of_mem _ hy) (P v)
    _ = L * ‖v‖ := by rw [hdiag, Real.sqrt_sq (norm_nonneg v)]
set_option maxHeartbeats 1200000 in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem uWn [T2Space M]
    (D : aO g) {C : Set M} {m : ℕ}
    (c : Fin m → Qu M E) (K : Fin m → Set M)
    (hc : ∀ i, Qf (𝓡 n) 𝓘(ℝ, E) ∞ (c i) (c i).source)
    (hi : ∀ i, Qf 𝓘(ℝ, E) (𝓡 n) ∞ (c i).symm (c i).target)
    (hKs : ∀ i, K i ⊆ (c i).source)
    {r L B R : ℝ} (hr : 0 < r) (hL : 1 ≤ L) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (adr : ∀ y ∈ C, ∃ i, g.ball y r ⊆ interior (K i))
    (d7 : ∀ i z, z ∈ (c i) '' K i → ∀ v : E,
      ‖v‖ ≤ L * Real.sqrt (aIf g (c i) z v v))
    (ahj : ∀ i z, z ∈ (c i) '' K i → ‖axl D (c i) z‖ ≤ B) :
    ∃ N : ℕ, 0 < N ∧ R / (N : ℝ) < r ∧
      1 / (N : ℝ) ≤ 1 / (2 * (B * L * R) + 1) ∧
      let s : ℕ → ℝ := fun k => (k : ℝ) / N
      ∀ γ : ℝ → M, Qw 𝓘(ℝ, ℝ) (𝓡 n) 1 γ →
        MapsTo γ (Icc 0 1) C → (∀ t ∈ Icc 0 1, aPt g γ t ≤ R) →
        ∀ cf5 : E →L[ℝ] Qb (𝓡 n) (γ 1),
        (∀ v w, g.inner (γ 1) (cf5 v) (cf5 w) = inner ℝ v w) →
        ∃ (label : Fin N → Fin m) (P : Fin N → ℝ → E →L[ℝ] E),
          (∀ j, MapsTo γ (Icc (s j.val) (s (j.val + 1))) (interior (K (label j)))) ∧
          (∀ j, Jb ℝ 1 (P j) (Icc (s j.val) (s (j.val + 1)))) ∧
          (∀ j t, t ∈ Icc (s j.val) (s (j.val + 1)) →
            HasDerivWithinAt (P j)
              (-((axl D (c (label j)) (c (label j) (γ t))
                (deriv ((c (label j)) ∘ γ) t)).comp (P j t)))
              (Icc (s j.val) (s (j.val + 1))) t) ∧
          (∀ (j : ℕ) (hj : j + 1 < N) (v : E),
            ayx (c (label ⟨j, (Nat.lt_succ_self j).trans hj⟩))
                (P ⟨j, (Nat.lt_succ_self j).trans hj⟩ (s (j + 1)) v) (γ (s (j + 1))) =
              ayx (c (label ⟨j + 1, hj⟩))
                (P ⟨j + 1, hj⟩ (s (j + 1)) v) (γ (s (j + 1)))) ∧
          (∀ j : Fin N, j.val + 1 = N → ∀ v,
            ayx (c (label j)) (P j 1 v) (γ 1) = cf5 v) ∧
          (∀ (j : Fin N) t, t ∈ Icc (s j.val) (s (j.val + 1)) → ∀ v w,
            g.inner (γ t) (ayx (c (label j)) (P j t v) (γ t))
              (ayx (c (label j)) (P j t w) (γ t)) = inner ℝ v w) ∧
          (∀ (j : Fin N) t, t ∈ Icc (s j.val) (s (j.val + 1)) → ‖P j t‖ ≤ L) ∧
          (∀ (j : Fin N) t, t ∈ Icc (s j.val) (s (j.val + 1)) →
            ‖deriv ((c (label j)) ∘ γ) t‖ ≤ L * R) ∧
          (∀ (j : Fin N) t, t ∈ Icc (s j.val) (s (j.val + 1)) →
            ‖axl D (c (label j)) (c (label j) (γ t))
              (deriv ((c (label j)) ∘ γ) t)‖ ≤ B * L * R) := by
  obtain ⟨N, hN, aIG, tO, arf⟩ :=
    uXi D c K hc hi hKs hr hL hB hR adr d7 ahj
  let s : ℕ → ℝ := fun k => (k : ℝ) / N
  have b43 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hs (j : ℕ) (_hj : j < N) : s j < s (j + 1) := by
    simp only [s, Nat.cast_add, Nat.cast_one]
    exact div_lt_div_of_pos_right (by linarith) b43
  have hsN : s N = 1 := by
    dsimp only [s]
    exact div_self (ne_of_gt b43)
  have hlen (j : Fin N) : s (j.val + 1) - s j.val = 1 / (N : ℝ) := by
    simp only [s, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨N, hN, aIG, tO, ?_⟩
  dsimp only
  intro γ hγ hγC oM cf5 ib0
  obtain ⟨label, agN⟩ := arf γ hγ hγC oM
  have hmap (j : Fin N) :
      MapsTo γ (Icc (s j.val) (s (j.val + 1))) (interior (K (label j))) := by
    simpa only [s, Nat.cast_add, Nat.cast_one] using (agN j).1
  have hT (j : Fin N) (t : ℝ) (ht : t ∈ Icc (s j.val) (s (j.val + 1))) :
      ‖deriv ((c (label j)) ∘ γ) t‖ ≤ L * R := by
    apply (agN j).2.1 t
    simpa only [s, Nat.cast_add, Nat.cast_one] using ht
  have hA (j : Fin N) (t : ℝ) (ht : t ∈ Icc (s j.val) (s (j.val + 1))) :
      ‖axl D (c (label j)) (c (label j) (γ t))
        (deriv ((c (label j)) ∘ γ) t)‖ ≤ B * L * R := by
    apply (agN j).2.2 t
    simpa only [s, Nat.cast_add, Nat.cast_one] using ht
  let κ : ℝ≥0 := ⟨B * L * R, mul_nonneg (mul_nonneg hB (zero_le_one.trans hL)) hR⟩
  have hstep (j : Fin N) : s (j.val + 1) - s j.val ≤ 1 / (2 * (κ : ℝ) + 1) := by
    rw [hlen]
    exact tO
  have lU (j : Fin N) :
      MapsTo γ (Icc (s j.val) (s (j.val + 1))) (c (label j)).source :=
    fun t ht => hKs (label j) (interior_subset (hmap j ht))
  obtain ⟨P, hP, hPd, hjoin, j6, hpair⟩ :=
    uXj D hN s hs (fun j => c (label j))
      (fun j => hc (label j)) (fun j => hi (label j)) hγ lU
      (fun _ => κ) hA hstep cf5
  have uXk (v w : E) :
      g.inner (γ (s N)) (cf5 v) (cf5 w) = inner ℝ v w :=
    (congrArg (fun t : ℝ => g.inner (γ t) (cf5 v) (cf5 w)) hsN).trans (ib0 v w)
  have aT8 (j : Fin N) (t : ℝ) (ht : t ∈ Icc (s j.val) (s (j.val + 1)))
      (v w : E) :
      g.inner (γ t) (ayx (c (label j)) (P j t v) (γ t))
        (ayx (c (label j)) (P j t w) (γ t)) = inner ℝ v w :=
    (hpair j t ht v w).trans (uXk v w)
  refine ⟨label, P, hmap, hP, hPd, hjoin, ?_, aT8, ?_, hT, hA⟩
  · intro j hj v
    have htime := congrArg (fun t : ℝ =>
      (ayx (c (label j)) (P j t v) (γ t) : E)) hsN.symm
    simpa only using! htime.trans (j6 j hj v)
  · intro j t ht
    exact uXh (hc (label j)) (hi (label j))
      (hKs (label j)) hL (d7 (label j)) (interior_subset (hmap j ht))
      (P j t) (aT8 j t ht)
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem uTv (F : bY n M J)
    {U : Set M} {X Y : (y : M) → Qb (𝓡 n) y}
    {t : ℝ} {x : M}
    (hU : IsOpen U)
    (hX : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (ht : t ∈ interior J) (hx : x ∈ U) :
    letI : Bundle.RiemannianBundle
        (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    Qn
      (fun s ↦ (F.connection s).connection Y x (X x))
      (∑ i,
        (-D.j7 D.v9
            x ![X x, Y x, b i] -
          D.j7 D.v9
            x ![Y x, X x, b i] +
          D.j7 D.v9
            x ![b i, X x, Y x]) • b i) t := by
  classical
  let : Bundle.RiemannianBundle
      (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  let a (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :=
    -D.j7 D.v9 x ![X x, Y x, b i] -
      D.j7 D.v9 x ![Y x, X x, b i] +
      D.j7 D.v9 x ![b i, X x, Y x]
  change Qn (fun s ↦ (F.connection s).connection Y x (X x))
    (∑ i, a i • b i) t
  let e := trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n) : M → Type _) x
  have hxe : x ∈ U ∩ e.baseSet :=
    ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
  have hc (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      Qn
        (fun s ↦ (F.metric t).inner x ((F.connection s).connection Y x (X x)) (b i))
        (a i) t := by
    have h := jyS F (hU.inter e.open_baseSet)
      (hX.mono inter_subset_left) (hY.mono inter_subset_left)
      ((avC (n := n) (M := M) (x := x) (b i)).mono
        inter_subset_right) ht hxe
    simpa only [FiberBundle.extend_apply_self] using h
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ ↦ (hc i).smul_const (b i))
  have heq (s : ℝ) :
      (∑ i, (F.metric t).inner x ((F.connection s).connection Y x (X x)) (b i) • b i) =
        (F.connection s).connection Y x (X x) := by
    change (∑ i, inner ℝ ((F.connection s).connection Y x (X x)) (b i) • b i) = _
    simpa only [real_inner_comm] using
      b.sum_repr' ((F.connection s).connection Y x (X x))
  exact hs.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (heq s).symm)
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem oJJ (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M) (u v w z : Qb (𝓡 n) x) :
    Qn (fun s ↦ (F.connection s).jW x u v w z)
      (-2 * (F.connection t).e4 x ((F.connection t).curvature x u v z) w -
        (F.connection t).aaC (F.connection t).v9
          2 x ![u, v, z, w] -
        (F.connection t).aaC (F.connection t).v9
          2 x ![u, z, v, w] +
        (F.connection t).aaC (F.connection t).v9
          2 x ![u, w, v, z] +
        (F.connection t).aaC (F.connection t).v9
          2 x ![v, u, z, w] +
        (F.connection t).aaC (F.connection t).v9
          2 x ![v, z, u, w] -
        (F.connection t).aaC (F.connection t).v9
          2 x ![v, w, u, z]) t := by
  classical
  let g := F.metric t
  let D := F.connection t
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let K := D.j7 D.v9
  let K2 := D.j7 K
  let L : (y : M) → Qb (𝓡 n) y → Qb (𝓡 n) y →
      Qb (𝓡 n) y → ℝ := fun y a b c ↦
    -K y ![a, b, c] - K y ![b, a, c] + K y ![c, a, b]
  have m5 : vX D.v9 :=
    isSmoothCovariantTensor_ricciEvaluation D
  have hK : vX K :=
    aBA D m5
  let e := trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n) : M → Type _) x
  let U := e.baseSet
  have hU : IsOpen U := e.open_baseSet
  have hx : x ∈ U := FiberBundle.mem_baseSet_trivializationAt' x
  let V : Fin 4 → (y : M) → Qb (𝓡 n) y :=
    ![FiberBundle.extend (Qa ℝ (Fin n)) u,
      FiberBundle.extend (Qa ℝ (Fin n)) v,
      FiberBundle.extend (Qa ℝ (Fin n)) z,
      FiberBundle.extend (Qa ℝ (Fin n)) w]
  have hV (i : Fin 4) : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (V i)) U := by
    fin_cases i
    · exact avC u
    · exact avC v
    · exact avC z
    · exact avC w
  let C (s : ℝ) (i j : Fin 4) := fun y ↦ (F.connection s).connection (V j) y (V i y)
  have hCs (s : ℝ) (i j : Fin 4) : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (C s i j)) U := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply cAo (F.metric s) (C s i j)
    intro a
    let q := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) y
    have hyq : y ∈ U ∩ q.baseSet := ⟨hy, FiberBundle.mem_baseSet_trivializationAt' y⟩
    exact (b5J (F.connection s) (hU.inter q.open_baseSet)
      ((hV i).mono inter_subset_left) ((hV j).mono inter_subset_left)
      ((avC a).mono inter_subset_right)).contMDiffAt
        ((hU.inter q.open_baseSet).mem_nhds hyq)
  have b4T {A B : Type} [Qi A] [Qo ℝ A]
      [FiniteDimensional ℝ A] [Qi B] [Qo ℝ B]
      {H : ℝ → A →L[ℝ] B}
      (hH : ∀ a, Qq ℝ (fun s ↦ H s a) t) :
      Qq ℝ H t := by
    let d := Module.finrank ℝ A
    have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
    let e1 := ContinuousLinearEquiv.ofFinrankEq hd
    let e2 := (e1.arrowCongr (1 : B ≃L[ℝ] B)).trans (ContinuousLinearEquiv.piRing (Fin d))
    have hc : Qq ℝ (fun s ↦ e2 (H s)) t :=
      differentiableAt_pi.mpr fun _ ↦ hH _
    have he := e2.symm.toContinuousLinearMap.differentiableAt.comp t hc
    have heq : (fun s ↦ e2.symm (e2 (H s))) = H := by
      funext s
      exact e2.symm_apply_apply (H s)
    have he' : Qq ℝ (fun s ↦ e2.symm (e2 (H s))) t := by
      simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe] using! he
    rwa [heq] at he'
  have hCt {P Q : (y : M) → Qb (𝓡 n) y}
      (hP : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% P) U)
      (hQ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Q) U)
      {y : M} (hy : y ∈ U) :
      Qq ℝ (fun s ↦ (F.connection s).connection Q y (P y)) t := by
    let E := Qb (𝓡 n) y
    let : FiniteDimensional ℝ E := VectorBundle.finiteDimensional ℝ
      (Qa ℝ (Fin n)) (Qb (𝓡 n) : M → Type _) y
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let : Qi (E →L[ℝ] ℝ) := inferInstance
    let : Qo ℝ (E →L[ℝ] ℝ) := inferInstance
    let H : ℝ → E →L[ℝ] ℝ := fun s ↦ g.inner y ((F.connection s).connection Q y (P y))
    have hHd : Qq ℝ H t := by
      apply b4T (A := E) (B := ℝ) (H := H)
      intro a
      let q := trivializationAt (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) y
      have hyq : y ∈ U ∩ q.baseSet := ⟨hy, FiberBundle.mem_baseSet_trivializationAt' y⟩
      have ha := jyS F (hU.inter q.open_baseSet)
        (hP.mono inter_subset_left) (hQ.mono inter_subset_left)
        ((avC (n := n) (M := M) (x := y) a).mono inter_subset_right)
        ht hyq
      simpa only [FiberBundle.extend_apply_self] using! ha.differentiableAt
    let inv : (E →L[ℝ] ℝ) →L[ℝ] E :=
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hid : Qq ℝ (fun k : E →L[ℝ] ℝ ↦ inv k) (H t) :=
      inv.differentiableAt
    have hd : Qq ℝ (fun s ↦ inv (H s)) t := hid.comp t hHd
    have heq : (fun s ↦ inv (H s)) =
        (fun s ↦ (F.connection s).connection Q y (P y)) := by
      funext s
      exact (InnerProductSpace.toDual ℝ E).symm_apply_apply _
    rwa [heq] at hd
  have ibz {P Q : (y : M) → Qb (𝓡 n) y}
      (hP : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% P) U)
      (hQ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Q) U)
      {y : M} (hy : y ∈ U) (a : Qb (𝓡 n) y) :
      g.inner y (deriv (fun s ↦ (F.connection s).connection Q y (P y)) t) a =
        L y (P y) (Q y) a := by
    let E := Qb (𝓡 n) y
    let q := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) y
    have hyq : y ∈ U ∩ q.baseSet := ⟨hy, FiberBundle.mem_baseSet_trivializationAt' y⟩
    have ha := jyS F (hU.inter q.open_baseSet)
      (hP.mono inter_subset_left) (hQ.mono inter_subset_left)
      ((avC (n := n) (M := M) (x := y) a).mono inter_subset_right)
      ht hyq
    have hd : Qn (fun s ↦ g.inner y ((F.connection s).connection Q y (P y)) a)
        (g.inner y (deriv (fun s ↦ (F.connection s).connection Q y (P y)) t) a) t := by
      have hb := (hCt hP hQ hy).hasDerivAt
      have he := ((g.inner y).flip a).hasFDerivAt.comp_hasDerivAt t hb
      simpa only [ContinuousLinearMap.flip_apply] using! he
    simp only [FiberBundle.extend_apply_self] at ha
    exact hd.unique ha
  have oJK (y : M) {p q : ℝ → Qb (𝓡 n) y}
      (hp : Qq ℝ p t) (hq : Qq ℝ q t) :
      Qn (fun s ↦ (F.metric s).inner y (p s) (q s))
        (-2 * D.e4 y (p t) (q t) + g.inner y (deriv p t) (q t) +
          g.inner y (p t) (deriv q t)) t := by
    let E := Qb (𝓡 n) y
    let : FiniteDimensional ℝ E := VectorBundle.finiteDimensional ℝ
      (Qa ℝ (Fin n)) (Qb (𝓡 n) : M → Type _) y
    let : Qi (E →L[ℝ] ℝ) := inferInstance
    let : Qo ℝ (E →L[ℝ] ℝ) := inferInstance
    let : Qi (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let : Qo ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let G : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s ↦ (F.metric s).inner y
    have hg (a b : E) : Qn (fun s ↦ G s a b) (-2 * D.e4 y a b) t :=
      (F.equation t (interior_subset ht) y a b).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
    have hGd : Qq ℝ G t := by
      apply b4T (A := E) (B := E →L[ℝ] ℝ) (H := G)
      intro a
      apply b4T (A := E) (B := ℝ) (H := fun s ↦ G s a)
      intro b
      exact (hg a b).differentiableAt
    have aBC : Qn G (deriv G t) t := hGd.hasDerivAt
    have hG' (a b : E) : deriv G t a b = -2 * D.e4 y a b := by
      have he : Qn (fun s ↦ G s a b) (deriv G t a b) t := by
        simpa only [map_zero, zero_apply, zero_add, add_zero] using!
          (aBC.clm_apply (F := E) (G := E →L[ℝ] ℝ)
            (hasDerivAt_const t a)).clm_apply (F := E) (G := ℝ) (hasDerivAt_const t b)
      exact he.unique (hg a b)
    have hp' : Qn p (deriv p t) t := hp.hasDerivAt
    have hq' : Qn q (deriv q t) t := hq.hasDerivAt
    simpa only [add_apply, hG', G] using!
      (aBC.clm_apply (F := E) (G := E →L[ℝ] ℝ) hp').clm_apply
        (F := E) (G := ℝ) hq'
  have ckz {P Q : (y : M) → Qb (𝓡 n) y}
      (hP : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% P) U)
      (hQ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Q) U)
      {y : M} (hy : y ∈ U) (a : Qb (𝓡 n) y) :
      Qn (fun s ↦ (F.metric s).inner y ((F.connection s).connection Q y (P y)) a)
        (-2 * D.e4 y (D.connection Q y (P y)) a + L y (P y) (Q y) a) t := by
    simpa only [deriv_const, map_zero, add_zero, ibz hP hQ hy a] using!
      oJK y (hCt hP hQ hy) (differentiableAt_const a)
  have d7u (i j k l : Fin 4) :
      Qn (fun s ↦ (F.metric s).inner x (C s i j x) (C s k l x))
        (-2 * D.e4 x (C t i j x) (C t k l x) +
          L x (V i x) (V j x) (C t k l x) +
          L x (V k x) (V l x) (C t i j x)) t := by
    have hd := oJK x (hCt (hV i) (hV j) hx) (hCt (hV k) (hV l) hx)
    apply hd.congr_deriv
    rw [ibz (hV i) (hV j) hx, g.symm x (C t i j x),
      ibz (hV k) (hV l) hx]
  let B := VectorField.mlieBracket (𝓡 n) (V 0) (V 1)
  have hB : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) U := by
    intro y hy
    let : Qe (𝓡 n) (minSmoothness ℝ 2) M := by
      apply IsManifold.of_le (n := (↑(⊤ : ℕ∞) : ℕ∞ω))
      simpa [minSmoothness_eq_infty] using
        (minSmoothness_monotone (𝕜 := ℝ)
          (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)))
    let : Qe (𝓡 n) (∞ + 1) M := by
      simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
    exact (((hV 0).contMDiffAt (hU.mem_nhds hy)).mlieBracket_vectorField
      (m := ⊤) (n := ⊤) ((hV 1).contMDiffAt (hU.mem_nhds hy)) (by simp)).contMDiffWithinAt
  let P (s : ℝ) (i j k : Fin 4) := fun y ↦
    (F.metric s).inner y (C s i j y) (V k y)
  let S (i j k : Fin 4) := fun y ↦
    -2 * D.e4 y (C t i j y) (V k y) + L y (V i y) (V j y) (V k y)
  have bPi (i j k l : Fin 4) :
      Qn (fun s ↦ mvfderiv (𝓡 n) (P s j k l) x (V i x))
        (mvfderiv (𝓡 n) (S j k l) x (V i x)) t :=
    c64 hU
      (fMo F hU (hV j) (hV k) (hV l)) ht hx
      (fun y hy ↦ ckz (hV j) (hV k) hy (V l y)) (V i x)
  have hVd (i : Fin 4) := ((hV i).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hCd (s : ℝ) (i j : Fin 4) :=
    ((hCs s i j).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have bau (s : ℝ) :
      (F.metric s).inner x ((F.connection s).abO (V 0) (V 1) (V 2) x) (V 3 x) =
        mvfderiv (𝓡 n) (P s 1 2 3) x (V 0 x) -
        mvfderiv (𝓡 n) (P s 0 2 3) x (V 1 x) -
        (F.metric s).inner x (C s 1 2 x) (C s 0 3 x) +
        (F.metric s).inner x (C s 0 2 x) (C s 1 3 x) -
        (F.metric s).inner x ((F.connection s).connection (V 2) x (B x)) (V 3 x) := by
    have h1 := bFF (F.connection s) (V 0) (hCd s 1 2) (hVd 3)
    have h2 := bFF (F.connection s) (V 1) (hCd s 0 2) (hVd 3)
    simp only [aO.abO, map_sub, sub_apply]
    dsimp only [P, C, B] at h1 h2 ⊢
    linarith only [h1, h2]
  have lhP := ((((bPi 0 1 2 3).sub (bPi 1 0 2 3)).sub
    (d7u 1 2 0 3)).add (d7u 0 2 1 3)).sub (ckz hB (hV 2) hx (V 3 x))
  have uTJ := lhP.congr_of_eventuallyEq (Eventually.of_forall bau)
  have gwo {P Q R : (y : M) → Qb (𝓡 n) y}
      (hP : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% P) U)
      (hQ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Q) U)
      (hR : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% R) U) :
      mvfderiv (𝓡 n) (fun y ↦ D.e4 y (Q y) (R y)) x (P x) =
        K x ![P x, Q x, R x] + D.e4 x (D.connection Q x (P x)) (R x) +
          D.e4 x (Q x) (D.connection R x (P x)) := by
    have he := bWh D m5 hU (X := ![P, Q, R])
      (by intro i; fin_cases i; exact hP; exact hQ; exact hR) hx
    simp only [aHm, Fin.sum_univ_succ] at he
    change mvfderiv (𝓡 n) (fun y ↦ D.e4 y (Q y) (R y)) x (P x) -
      (D.e4 x (D.connection Q x (P x)) (R x) +
        (D.e4 x (Q x) (D.connection R x (P x)) + 0)) = K x ![P x, Q x, R x] at he
    linarith only [he]
  have uTK (a b c : Qb (𝓡 n) x) : K x ![a, b, c] = K x ![a, c, b] := by
    let Ea := FiberBundle.extend (Qa ℝ (Fin n)) a
    let Eb := FiberBundle.extend (Qa ℝ (Fin n)) b
    let Ec := FiberBundle.extend (Qa ℝ (Fin n)) c
    have hEa : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% Ea) U := avC a
    have hEb : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% Eb) U := avC b
    have hEc : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% Ec) U := avC c
    have heq : (fun y ↦ D.e4 y (Eb y) (Ec y)) = (fun y ↦ D.e4 y (Ec y) (Eb y)) :=
      funext fun y ↦ ricci_symm D y (Eb y) (Ec y)
    have h1 := gwo hEa hEb hEc
    have h2 := gwo hEa hEc hEb
    rw [heq] at h1
    simp only [Ea, Eb, Ec, FiberBundle.extend_apply_self] at h1 h2
    rw [ricci_symm D x b (D.connection Ec x a)] at h1
    rw [ricci_symm D x c (D.connection Eb x a)] at h2
    linarith only [h1, h2]
  have oJL (a b c : Qb (𝓡 n) x) :
      L x a b c + L x a c b = -2 * K x ![a, b, c] := by
    dsimp only [L]
    rw [uTK a c b]
    ring
  have dQJ (a b c d : Qb (𝓡 n) x) :
      L x (a - b) c d = L x a c d - L x b c d := by
    obtain ⟨T, hT⟩ := hK.1 x
    have hu0 (a b c z : Qb (𝓡 n) x) : Function.update ![a, b, c] 0 z = ![z, b, c] := by
      ext i
      fin_cases i <;> simp [Function.update]
    have hu1 (a b c z : Qb (𝓡 n) x) : Function.update ![a, b, c] 1 z = ![a, z, c] := by
      ext i
      fin_cases i <;> simp [Function.update]
    have h0 : T ![a - b, c, d] = T ![a, c, d] - T ![b, c, d] := by
      simpa only [hu0] using T.map_update_sub ![a, c, d] 0 a b
    have h1 : T ![c, a - b, d] = T ![c, a, d] - T ![c, b, d] := by
      simpa only [hu1] using T.map_update_sub ![c, a, d] 1 a b
    have h2 : T ![d, a - b, c] = T ![d, a, c] - T ![d, b, c] := by
      simpa only [hu1] using T.map_update_sub ![d, a, c] 1 a b
    simp only [L, hT, h0, h1, h2]
    ring
  have lhQ (i j k l : Fin 4) :
      mvfderiv (𝓡 n) (fun y ↦ K y ![V j y, V k y, V l y]) x (V i x) =
        K2 x ![V i x, V j x, V k x, V l x] +
          K x ![C t i j x, V k x, V l x] +
          K x ![V j x, C t i k x, V l x] + K x ![V j x, V k x, C t i l x] := by
    have he := bWh D (k := 3) (T := K) hK hU
      (X := ![V i, V j, V k, V l])
      (by intro a; fin_cases a; exact hV i; exact hV j; exact hV k; exact hV l) hx
    have hpoint : (fun a : Fin 4 ↦ ![V i, V j, V k, V l] a x) =
        ![V i x, V j x, V k x, V l x] := by
      funext a
      fin_cases a <;> rfl
    have htail (y : M) : (fun a : Fin 3 ↦ ![V i, V j, V k, V l] a.succ y) =
        ![V j y, V k y, V l y] := by
      funext a
      fin_cases a <;> rfl
    have hu0 (a b c z : Qb (𝓡 n) x) : Function.update ![a, b, c] 0 z = ![z, b, c] := by
      funext d
      fin_cases d <;> simp [Function.update]
    have hu1 (a b c z : Qb (𝓡 n) x) : Function.update ![a, b, c] 1 z = ![a, z, c] := by
      funext d
      fin_cases d <;> simp [Function.update]
    have hu2 (a b c z : Qb (𝓡 n) x) : Function.update ![a, b, c] 2 z = ![a, b, z] := by
      funext d
      fin_cases d <;> simp [Function.update]
    rw [hpoint] at he
    simp only [aHm, htail, Fin.sum_univ_succ, hu0] at he
    change mvfderiv (𝓡 n) (fun y ↦ K y ![V j y, V k y, V l y]) x (V i x) -
      (K x ![C t i j x, V k x, V l x] +
        (K x ![V j x, C t i k x, V l x] +
          (K x ![V j x, V k x, C t i l x] + 0))) =
      K2 x ![V i x, V j x, V k x, V l x] at he
    linarith only [he]
  have hKs (i j k : Fin 4) : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y ↦ K y ![V i y, V j y, V k y]) U := by
    have heq (y : M) : (fun a : Fin 3 ↦ ![V i, V j, V k] a y) =
        ![V i y, V j y, V k y] := by
      funext a
      fin_cases a <;> rfl
    simpa only [heq] using hK.2 U hU ![V i, V j, V k]
      (by intro a; fin_cases a; exact hV i; exact hV j; exact hV k)
  have hKd (i j k : Fin 4) := ((hKs i j k).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hLs (i j k : Fin 4) : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y ↦ L y (V i y) (V j y) (V k y)) U :=
    ((hKs i j k).neg.sub (hKs j i k)).add (hKs k i j)
  let N (i j k l : Fin 4) :=
    -K2 x ![V i x, V j x, V k x, V l x] -
      K2 x ![V i x, V k x, V j x, V l x] + K2 x ![V i x, V l x, V j x, V k x]
  have uTL (i j k l : Fin 4) :
      mvfderiv (𝓡 n) (fun y ↦ L y (V j y) (V k y) (V l y)) x (V i x) =
        N i j k l + L x (C t i j x) (V k x) (V l x) +
          L x (V j x) (C t i k x) (V l x) + L x (V j x) (V k x) (C t i l x) := by
    dsimp only [L]
    erw [mvfderiv_add ((hKd j k l).neg.sub (hKd k j l)) (hKd l j k),
      mvfderiv_sub (hKd j k l).neg (hKd k j l), mvfderiv_neg]
    simp only [add_apply, sub_apply, neg_apply, lhQ, N]
    ring
  have jyT (i j k l : Fin 4) :
      mvfderiv (𝓡 n) (S j k l) x (V i x) =
        -2 * (K x ![V i x, C t j k x, V l x] +
          D.e4 x (D.connection (C t j k) x (V i x)) (V l x) +
          D.e4 x (C t j k x) (C t i l x)) + N i j k l +
          L x (C t i j x) (V k x) (V l x) +
          L x (V j x) (C t i k x) (V l x) + L x (V j x) (V k x) (C t i l x) := by
    have hr := ((iby D hU (hCs t j k) (hV l)).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hl := ((hLs j k l).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    dsimp only [S]
    erw [mvfderiv_add (mdifferentiableAt_const.mul hr) hl,
      mvfderiv_fun_mul mdifferentiableAt_const hr]
    simp only [add_apply, smul_apply, mvfderiv_const, zero_apply, mul_zero, add_zero, smul_eq_mul]
    rw [gwo (hV i) (hCs t j k) (hV l), uTL]
    ring
  have aJ4 (a b c : Qb (𝓡 n) x) :
      D.e4 x (a - b) c = D.e4 x a c - D.e4 x b c := by
    obtain ⟨T, hT⟩ := m5.1 x
    have hu0 (a b z : Qb (𝓡 n) x) : Function.update ![a, b] 0 z = ![z, b] := by
      ext i
      fin_cases i <;> simp [Function.update]
    change D.v9 x ![a - b, c] =
      D.v9 x ![a, c] - D.v9 x ![b, c]
    simp only [hT]
    simpa only [hu0] using T.map_update_sub ![a, c] 0 a b
  have uTM : D.e4 x (D.abO (V 0) (V 1) (V 2) x) (V 3 x) =
      D.e4 x (D.connection (C t 1 2) x (V 0 x)) (V 3 x) -
        D.e4 x (D.connection (C t 0 2) x (V 1 x)) (V 3 x) -
        D.e4 x (D.connection (V 2) x (B x)) (V 3 x) := by
    simp only [aO.abO, aJ4, C, B, D]
  have e9y : B x = C t 0 1 x - C t 1 0 x :=
    (c0x D (hVd 0) (hVd 1)).symm
  have uTN :
      mvfderiv (𝓡 n) (S 1 2 3) x (V 0 x) - mvfderiv (𝓡 n) (S 0 2 3) x (V 1 x) -
        (-2 * D.e4 x (C t 1 2 x) (C t 0 3 x) +
          L x (V 1 x) (V 2 x) (C t 0 3 x) + L x (V 0 x) (V 3 x) (C t 1 2 x)) +
        (-2 * D.e4 x (C t 0 2 x) (C t 1 3 x) +
          L x (V 0 x) (V 2 x) (C t 1 3 x) + L x (V 1 x) (V 3 x) (C t 0 2 x)) -
        (-2 * D.e4 x (D.connection (V 2) x (B x)) (V 3 x) + L x (B x) (V 2 x) (V 3 x)) =
      -2 * D.e4 x (D.abO (V 0) (V 1) (V 2) x) (V 3 x) +
        N 0 1 2 3 - N 1 0 2 3 := by
    rw [jyT, jyT, uTM]
    have hb : L x (B x) (V 2 x) (V 3 x) =
        L x (C t 0 1 x) (V 2 x) (V 3 x) - L x (C t 1 0 x) (V 2 x) (V 3 x) := by
      rw [e9y, dQJ]
    rw [hb]
    linarith only [oJL (V 0 x) (C t 1 2 x) (V 3 x),
      oJL (V 1 x) (C t 0 2 x) (V 3 x)]
  have oJM := uTJ.congr_deriv uTN
  have uTO : D.abO (V 0) (V 1) (V 2) x = D.curvature x u v z := by
    rfl
  rw [uTO] at oJM
  have heq (s : ℝ) : (F.connection s).jW x u v w z =
      (F.metric s).inner x ((F.connection s).abO (V 0) (V 1) (V 2) x) (V 3 x) := by
    simp [V, aO.jW, aO.curvature]
  have uTP := oJM.congr_of_eventuallyEq (Eventually.of_forall heq)
  apply uTP.congr_deriv
  simp only [N, K2, K, aO.aaC, V,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, FiberBundle.extend_apply_self, D]
  ring
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Set Topology
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem epW (F : bY n M J)
    {U : Set M} (hU : IsOpen U)
    (X : Fin 4 → (x : M) → Qb (𝓡 n) x)
    (hX : ∀ i, Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (X i)) U) :
    Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ (F.connection p.1).wX p.2 (fun i ↦ X i p.2))
      (J ×ˢ U) := by
  let C (s : ℝ) (i j : Fin 4) := fun y ↦ (F.connection s).connection (X j) y (X i y)
  let P (i j k : Fin 4) : ℝ × M → ℝ := fun p ↦
    (F.metric p.1).inner p.2 (C p.1 i j p.2) (X k p.2)
  have ckz (i j k : Fin 4) :
      Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (P i j k) (J ×ˢ U) :=
    fMo F hU (hX i) (hX j) (hX k)
  have d7u (i j k l : Fin 4) :
      Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M ↦ (F.metric p.1).inner p.2
          (C p.1 i j p.2) (C p.1 k l p.2)) (J ×ˢ U) := by
    let L : (p : ℝ × M) → Qb (𝓡 n) p.2 →L[ℝ] ℝ :=
      fun p ↦ (F.metric p.1).inner p.2 (C p.1 i j p.2)
    apply lhT F hU L ?_ (hX k) (hX l)
    intro V hV hVU Z hZ
    exact fMo F hV
      ((hX i).mono hVU) ((hX j).mono hVU) hZ
  let B := VectorField.mlieBracket (𝓡 n) (X 0) (X 1)
  have hB : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) U := by
    intro y hy
    let : Qe (𝓡 n) (minSmoothness ℝ 2) M := by
      apply IsManifold.of_le (n := (↑(⊤ : ℕ∞) : ℕ∞ω))
      simpa [minSmoothness_eq_infty] using
        (minSmoothness_monotone (𝕜 := ℝ)
          (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)))
    let : Qe (𝓡 n) (∞ + 1) M := by
      simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
    exact (((hX 0).contMDiffAt (hU.mem_nhds hy)).mlieBracket_vectorField
      (m := ⊤) (n := ⊤) ((hX 1).contMDiffAt (hU.mem_nhds hy)) (by simp)).contMDiffWithinAt
  have hCs (s : ℝ) (i j : Fin 4) : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (C s i j)) U := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply cAo (F.metric s) (C s i j)
    intro a
    let e := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) y
    have hye : y ∈ U ∩ e.baseSet := ⟨hy, FiberBundle.mem_baseSet_trivializationAt' y⟩
    exact (b5J (F.connection s) (hU.inter e.open_baseSet)
      ((hX i).mono inter_subset_left) ((hX j).mono inter_subset_left)
      ((avC a).mono inter_subset_right)).contMDiffAt
        ((hU.inter e.open_baseSet).mem_nhds hye)
  have hs := ((((cf2 hU (ckz 1 3 2) (hX 0)).sub
    (cf2 hU (ckz 0 3 2) (hX 1))).sub
    (d7u 1 3 0 2)).add (d7u 0 3 1 2)).sub
    (fMo F hU hB (hX 3) (hX 2))
  apply hs.congr
  intro p hp
  have hVd (i : Fin 4) := ((hX i).contMDiffAt (hU.mem_nhds hp.2)).mdifferentiableAt (by simp)
  have hCd (i j : Fin 4) :=
    ((hCs p.1 i j).contMDiffAt (hU.mem_nhds hp.2)).mdifferentiableAt (by simp)
  have h1 := bFF (F.connection p.1) (X 0) (hCd 1 3) (hVd 2)
  have h2 := bFF (F.connection p.1) (X 1) (hCd 0 3) (hVd 2)
  change (F.metric p.1).inner p.2
    ((F.connection p.1).curvature p.2 (X 0 p.2) (X 1 p.2) (X 3 p.2)) (X 2 p.2) = _
  rw [← bOc (F.connection p.1) hU (hX 0) (hX 1) (hX 3) hp.2]
  simp only [aO.abO, map_sub, sub_apply, Pi.add_apply]
  dsimp only [P, C, B] at h1 h2 ⊢
  linarith only [h1, h2]
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem gwt (F : bY n M J)
    (x : M) (u v w z : Qb (𝓡 n) x) :
    Jb ℝ ∞ (fun t ↦ (F.connection t).jW x u v w z) J := by
  let e := trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n) : M → Type _) x
  let U := e.baseSet
  have hx : x ∈ U := FiberBundle.mem_baseSet_trivializationAt' x
  let X : Fin 4 → (y : M) → Qb (𝓡 n) y :=
    ![FiberBundle.extend (Qa ℝ (Fin n)) u,
      FiberBundle.extend (Qa ℝ (Fin n)) v,
      FiberBundle.extend (Qa ℝ (Fin n)) w,
      FiberBundle.extend (Qa ℝ (Fin n)) z]
  have hX (i : Fin 4) : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (X i)) U := by
    fin_cases i
    · exact avC u
    · exact avC v
    · exact avC w
    · exact avC z
  have sO : Qw 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun t : ℝ ↦ (t, x)) := contMDiff_id.prodMk contMDiff_const
  have hs := (epW F e.open_baseSet X hX).comp
    sO.contMDiffOn (show MapsTo (fun t : ℝ ↦ (t, x)) J (J ×ˢ U) from
      fun _ ht ↦ ⟨ht, hx⟩)
  have ht : Qf 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun t ↦ (F.connection t).jW x u v w z) J := by
    apply hs.congr
    intro t ht
    simp [aO.wX, X]
  exact ht.contDiffOn
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter Function
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {U : Set M}
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem uTZ (F : bY n M J)
    (hU : IsOpen U) {X Y : (y : M) → Qb (𝓡 n) y}
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U) :
    Qg
      (fun p : ℝ × M ↦
        (F.connection p.1).agS (F.connection p.1).v9
          p.2 ![X p.2, Y p.2] +
        (F.connection p.1).bhf p.2 (X p.2) (Y p.2)) (J ×ˢ U) := by
  classical
  let H : ℝ → r6 n M 4 := fun s ↦
    (F.connection s).aaC (F.connection s).v9 2
  have hH (s : ℝ) : vX (H s) :=
    aBA (F.connection s)
      (aBA (F.connection s)
        (isSmoothCovariantTensor_ricciEvaluation (F.connection s)))
  have aox {V : Set M} (hV : IsOpen V)
      (Z : Fin 4 → (y : M) → Qb (𝓡 n) y)
      (hZ : ∀ i, Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (Z i)) V) :
      Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M ↦ H p.1 p.2 (fun i ↦ Z i p.2)) (J ×ˢ V) :=
    dzv F
      (fun s ↦ isSmoothCovariantTensor_ricciEvaluation (F.connection s))
      (fun W hW Z hZ ↦ contMDiffOn_flow_ricciEvaluation F hW hZ) 2 hV hZ
  have aCV {V : Set M} (hV : IsOpen V)
      (A B C D : (y : M) → Qb (𝓡 n) y)
      (hA : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) V)
      (hB : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) V)
      (hC : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% C) V)
      (hD : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% D) V) :
      Qg (fun p : ℝ × M ↦ H p.1 p.2 ![A p.2, B p.2, C p.2, D p.2])
        (J ×ˢ V) := by
    have hZ : ∀ i : Fin 4,
        Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (![A, B, C, D] i)) V := by
      intro i
      fin_cases i
      · exact hA
      · exact hB
      · exact hC
      · exact hD
    apply (aox hV ![A, B, C, D] hZ).continuousOn.congr
    intro p hp
    apply congrArg (H p.1 p.2)
    funext i
    fin_cases i <;> rfl
  choose A hA using fun p : ℝ × M ↦ (hH p.1).1 p.2
  let S : Fin 3 → (p : ℝ × M) →
      MultilinearMap ℝ (fun _ : Fin 2 ↦ Qb (𝓡 n) p.2) ℝ :=
    fun i p ↦ (((A p).curryMid (Fin.last 3)) (Y p.2)).curryMid i (X p.2)
  have hS2 (p : ℝ × M) (r s : Qb (𝓡 n) p.2) :
      S 2 p ![r, s] = H p.1 p.2 ![r, s, X p.2, Y p.2] := by
    calc
      _ = A p ![r, s, X p.2, Y p.2] := by
        apply congrArg (A p)
        funext i
        fin_cases i <;> rfl
      _ = _ := (hA p _).symm
  have hS0 (p : ℝ × M) (r s : Qb (𝓡 n) p.2) :
      S 0 p ![r, s] = H p.1 p.2 ![X p.2, r, s, Y p.2] := by
    calc
      _ = A p ![X p.2, r, s, Y p.2] := by
        apply congrArg (A p)
        funext i
        fin_cases i <;> rfl
      _ = _ := (hA p _).symm
  have hS1 (p : ℝ × M) (r s : Qb (𝓡 n) p.2) :
      S 1 p ![r, s] = H p.1 p.2 ![r, X p.2, s, Y p.2] := by
    calc
      _ = A p ![r, X p.2, s, Y p.2] := by
        apply congrArg (A p)
        funext i
        fin_cases i <;> rfl
      _ = _ := (hA p _).symm
  let D : Fin 3 → ℝ × M → ℝ := fun j p ↦ ∑ i, S j p
    ![(F.metric p.1).orthonormalBasis p.2 i, (F.metric p.1).orthonormalBasis p.2 i]
  have hD (j : Fin 3) : Qg (D j) (J ×ˢ U) := by
    apply gwr F hU (S j)
    intro V hV hVU R Q hR hQ
    fin_cases j
    · apply (aCV hV X R Q Y (hX.mono hVU) hR hQ (hY.mono hVU)).congr
      intro p hp
      exact hS0 p (R p.2) (Q p.2)
    · apply (aCV hV R X Q Y hR (hX.mono hVU) hQ (hY.mono hVU)).congr
      intro p hp
      exact hS1 p (R p.2) (Q p.2)
    · apply (aCV hV R Q X Y hR hQ (hX.mono hVU) (hY.mono hVU)).congr
      intro p hp
      exact hS2 p (R p.2) (Q p.2)
  have ab7 (p : ℝ × M) :
      (F.connection p.1).agS (F.connection p.1).v9
        p.2 ![X p.2, Y p.2] = D 2 p := by
    simp only [aO.agS, D, hS2]
    apply Finset.sum_congr rfl
    intro i hi
    apply congrArg (H p.1 p.2)
    funext j
    fin_cases j <;> rfl
  have a2z (p : ℝ × M) :
      (F.connection p.1).bhf p.2 (X p.2) (Y p.2) =
        2 * (D 0 p - D 1 p) := by
    simpa only [D, hS0, hS1, H, Finset.sum_sub_distrib] using
      (uT0 (F.connection p.1) p.2
        (X p.2) (Y p.2)).symm
  have hc : Qg (fun p ↦ D 2 p + 2 * (D 0 p - D 1 p)) (J ×ˢ U) :=
    (hD 2).add ((continuousOn_const (c := (2 : ℝ))).mul ((hD 0).sub (hD 1)))
  apply hc.congr
  intro p hp
  exact congrArg₂ (fun a b : ℝ ↦ a + b) (ab7 p) (a2z p)
private theorem uT1 {E : M → Type*}
    (G : ℝ → (y : M) → E y → E y → ℝ) (X Y : (y : M) → E y)
    (hG : Qg (fun p : ℝ × M ↦ G p.1 p.2 (X p.2) (Y p.2)) (J ×ˢ U))
    (x : M) (hx : x ∈ U) (u v : E x) (hXu : X x = u) (hYv : Y x = v) :
    Qg (fun s ↦ G s x u v) J := by
  have sO : Qg (fun s ↦ G s x (X x) (Y x)) J :=
    hG.comp (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun s : ℝ ↦ (s, x)) J (J ×ˢ U) from fun _ hs ↦ ⟨hs, hx⟩)
  simpa only [hXu, hYv] using sO
set_option maxHeartbeats 1000000 in
theorem uT2 (F : bY n M J)
    (x : M) (u v : Qb (𝓡 n) x) :
    Qg
      (fun s : ℝ ↦
        (F.connection s).agS (F.connection s).v9 x ![u, v] +
        (F.connection s).bhf x u v) J := by
  let t := trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n) : M → Type _) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let X := FiberBundle.extend (Qa ℝ (Fin n)) u
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) v
  have hXu : X x = u := FiberBundle.extend_apply_self _ _
  have hYv : Y x = v := FiberBundle.extend_apply_self _ _
  have aox := uTZ F t.open_baseSet (X := X) (Y := Y)
    (avC u) (avC v)
  exact uT1
    (fun s y a b ↦
      (F.connection s).agS (F.connection s).v9 y ![a, b] +
        (F.connection s).bhf y a b) X Y aox x hx u v hXu hYv
end PoincareMT.aaH
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem jpe
    (W : ℝ → (p : M) → Qb (𝓡 n) p) (p : M) (x : ℝ)
    (hW : Qm ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n))
      (fun z : ℝ × M ↦ (⟨z.2, W z.1 z.2⟩ : Qt (𝓡 n) M)) (x, p)) :
    Qn (fun r ↦ W r p) (fdx W p x) x := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  let C : ℝ × M → Qa ℝ (Fin n) := fun z ↦ (e ⟨z.2, W z.1 z.2⟩).2
  have hC : Qm ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) C (x, p) :=
    ((e.mdifferentiableAt_totalSpace_iff (𝓡 n) _ (e.mem_source.mpr hp)).mp hW).2
  have hc : Qq ℝ (fun r ↦ C (r, p)) x :=
    (hC.comp x (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).differentiableAt
  have hlin : Qn (fun r ↦ e.symmL ℝ p (C (r, p)))
      (e.symmL ℝ p (deriv (fun r ↦ C (r, p)) x)) x := by
    rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS]
    simpa only [Function.comp_def, map_sub, map_smul,
      ContinuousLinearMap.toSpanSingleton_apply] using
      (e.symmL ℝ p).isBigOTVS_comp.trans_isLittleOTVS hc.hasDerivAt.hasFDerivAt.isLittleOTVS
  have hrep : (fun r ↦ e.symmL ℝ p (C (r, p))) = (fun r ↦ W r p) := by
    funext r
    change e.symmL ℝ p (e ⟨p, W r p⟩).2 = W r p
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp]
    exact e.symmL_continuousLinearMapAt hp _
  rw [hrep] at hlin
  exact hlin
theorem jpf {g : RiemannianMetric n M}
    (D : aO g) {γ : ℝ → M} {x : ℝ}
    (hγ : Qm (𝓘(ℝ, ℝ)) (𝓡 n) γ x)
    (W : ℝ → (p : M) → Qb (𝓡 n) p)
    (hW : Qm ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n))
      (fun z : ℝ × M ↦ (⟨z.2, W z.1 z.2⟩ : Qt (𝓡 n) M)) (x, γ x)) :
    adf D γ (fun r ↦ W r (γ r)) x =
      fdx W (γ x) x +
        D.connection (W x) (γ x) (jV γ x) := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) (γ x)
  have hp : γ x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ x)
  let C : ℝ × M → Qa ℝ (Fin n) := fun z ↦ (e ⟨z.2, W z.1 z.2⟩).2
  have hC : Qm ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) C (x, γ x) :=
    ((e.mdifferentiableAt_totalSpace_iff (𝓡 n) _ (e.mem_source.mpr hp)).mp hW).2
  have hsplit := PoincareMT.xT.gLY C γ x hC hγ
  have hCs : Qm (𝓡 n) (𝓡 n) (fun p ↦ C (x, p)) (γ x) :=
    hC.comp (γ x) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have ag1 : Qn (fun r ↦ C (x, γ r))
      (mvfderiv (𝓡 n) (fun p ↦ C (x, p)) (γ x) (jV γ x)) x :=
    (hCs.hasMFDerivAt.comp x hγ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  have hWs : Qm (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (fun p ↦ (⟨p, W x p⟩ : Qt (𝓡 n) M)) (γ x) :=
    hW.comp (γ x) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  rw [← dOt D hγ (W x) hWs]
  change e.symmL ℝ (γ x) (deriv (fun r ↦ C (r, γ r)) x) +
      D.connection (FiberBundle.extend (Qa ℝ (Fin n)) (W x (γ x)))
        (γ x) (jV γ x) =
    e.symmL ℝ (γ x) (deriv (fun r ↦ C (r, γ x)) x) +
      (e.symmL ℝ (γ x) (deriv (fun r ↦ C (x, γ r)) x) +
        D.connection (FiberBundle.extend (Qa ℝ (Fin n)) (W x (γ x)))
          (γ x) (jV γ x))
  rw [hsplit.deriv, ag1.deriv, map_add, add_assoc]
end PoincareMT.oY
end
section
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem k1R
    (hc : Qg (fun z : ℝ × ℝ ↦ c z.1 z.2) (Set.univ ×ˢ Set.Icc a b))
    (Y Z : ∀ z : ℝ × ℝ, Qb (𝓡 n) (c z.1 z.2))
    (hY : Qg (fun z : ℝ × ℝ ↦
      (⟨c z.1 z.2, Y z⟩ : Qt (𝓡 n) M)) (Set.univ ×ˢ Set.Icc a b))
    (hZ : Qg (fun z : ℝ × ℝ ↦
      (⟨c z.1 z.2, Z z⟩ : Qt (𝓡 n) M)) (Set.univ ×ˢ Set.Icc a b)) :
    Qg (fun z : ℝ × ℝ ↦ (F.metric z.2).inner (c z.1 z.2) (Y z) (Z z))
      (Set.univ ×ˢ Set.Icc a b) := by
  have hg := F.smooth.continuousOn.comp
    (continuous_snd.continuousOn.prodMk hc) (fun z hz ↦ ⟨hz.2, Set.mem_univ _⟩)
  intro z hz
  have hp : ContinuousWithinAt
      (fun w : ℝ × ℝ ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
        (c w.1 w.2) ((F.metric w.2).inner (c w.1 w.2) (Y w) (Z w)))
      (Set.univ ×ˢ Set.Icc a b) z :=
    (hg z hz).clm_bundle_apply₂ (hY z hz) (hZ z hz)
  rw [FiberBundle.continuousWithinAt_totalSpace] at hp
  exact hp.2
theorem bdE (hc : aeE F c) :
    Qg (fun z : ℝ × ℝ ↦ oc F c z.2 z.1)
      (Set.univ ×ˢ Set.Icc a b) := by
  exact (k1R F c hc.continuous _ _
    hc.bbX hc.bbX).sqrt
theorem c8X (hc : aeE F c) :
    Qg (fun z : ℝ × ℝ ↦ abB F c z.2 z.1)
      (Set.univ ×ˢ Set.Icc a b) := by
  exact k1R F c hc.continuous _ _
    hc.bdC hc.bdC
theorem dl5 (hc : aeE F c) :
    Qg (fun z : ℝ × ℝ ↦ ah2 F c z.2 z.1)
      (Set.univ ×ˢ Set.Icc a b) :=
  (c8X F c hc).sqrt
theorem jrl (hc : aeE F c) (ε : ℝ) :
    Qg (fun z : ℝ × ℝ ↦ ati F c ε z.2 z.1)
      (Set.univ ×ˢ Set.Icc a b) :=
  ((c8X F c hc).add continuousOn_const).sqrt
theorem fdw (hc : aeE F c) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    Qz (oc F c t) MeasureTheory.volume 0 c9 := by
  have hcont : Qp (oc F c t) :=
    (bdE F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨Set.mem_univ _, ht⟩)
  exact hcont.intervalIntegrable _ _
theorem jrF (hc : aeE F c) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    Qz (fun x ↦ ah2 F c t x * oc F c t x)
      MeasureTheory.volume 0 c9 := by
  have hcont : Qp (fun x ↦ ah2 F c t x * oc F c t x) :=
    ((dl5 F c hc).mul (bdE F c hc)).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨Set.mem_univ _, ht⟩)
  exact hcont.intervalIntegrable _ _
theorem jrG (hc : aeE F c) (ε : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    Qz (fun x ↦ ati F c ε t x * oc F c t x)
      MeasureTheory.volume 0 c9 := by
  have hcont : Qp
      (fun x ↦ ati F c ε t x * oc F c t x) :=
    ((jrl F c hc ε).mul (bdE F c hc)).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨Set.mem_univ _, ht⟩)
  exact hcont.intervalIntegrable _ _
theorem gqO (hc : aeE F c) :
    Qg (aik F c) (Set.Icc a b) :=
  (bdE F c hc).epT 0 c9
theorem fcs (hc : aeE F c) :
    Qg (aDk F c) (Set.Icc a b) :=
  ((dl5 F c hc).mul (bdE F c hc)).epT
    0 c9
theorem yTm (hc : aeE F c) (ε : ℝ) :
    Qg (cfE F c ε) (Set.Icc a b) :=
  ((jrl F c hc ε).mul (bdE F c hc)).epT
    0 c9
theorem yTn (hc : aeE F c)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : t ∈ Set.Icc a b) :
    0 ≤ cfE F c ε t - aDk F c t ∧
      cfE F c ε t - aDk F c t ≤
        ε * aik F c t :=
  k1Y F c hε (fdw F c hc ht)
    (jrF F c hc ht) (jrG F c hc ε ht)
end PoincareMT.oY
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem yTo {K0 K1 K2 : ℝ}
    (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hL : Qg (aik F c) (Set.Icc a b))
    (hT : Qg (aDk F c) (Set.Icc a b))
    (hR : ∀ ε : ℝ, 0 < ε →
      Qg (cfE F c ε) (Set.Icc a b))
    (hdiff : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Ioo a b,
      Qq ℝ (cfE F c ε) t)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Ioo a b,
      deriv (cfE F c ε) t ≤
        (aAS K0 K1 K2 + K2) * cfE F c ε t +
          aAS K0 K1 K2 * aik F c t)
    (yJ : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Icc a b,
      0 ≤ cfE F c ε t - aDk F c t ∧
        cfE F c ε t - aDk F c t ≤
          ε * aik F c t)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
    aDk F c t - aDk F c s ≤
      ∫ r in s..t, (aAS K0 K1 K2 + K2) * aDk F c r +
        aAS K0 K1 K2 * aik F c r := by
  have hA : 0 ≤ aAS K0 K1 K2 + K2 := by
    unfold aAS aPK
    positivity
  refine intervalIntegral.yTp
    hA hT hL hR yJ ?_ hs ht hst
  intro ε hε s t hs ht hst
  have hsub : Set.Icc s t ⊆ Set.Icc a b := Set.Icc_subset_Icc hs.1 ht.2
  have hinterior : Set.Ioo s t ⊆ Set.Ioo a b :=
    Set.Ioo_subset_Ioo hs.1 ht.2
  have hRc := (hR ε hε).mono hsub
  have j4 : Qg (fun r ↦
      (aAS K0 K1 K2 + K2) * cfE F c ε r +
        aAS K0 K1 K2 * aik F c r) (Set.Icc s t) :=
    (continuousOn_const.mul hRc).add (continuousOn_const.mul (hL.mono hsub))
  exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hst hRc
    (fun r hr ↦ (hdiff ε hε r (hinterior hr)).hasDerivAt.hasDerivWithinAt)
    j4.integrableOn_Icc (fun r hr ↦ hbound ε hε r (hinterior hr))
theorem yTq {K0 K1 K2 : ℝ}
    (hL : Qg (aik F c) (Set.Icc a b))
    (hT : Qg (aDk F c) (Set.Icc a b))
    (hbound : ∀ s t : ℝ, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      aDk F c t - aDk F c s ≤
        ∫ r in s..t, (aAS K0 K1 K2 + K2) * aDk F c r +
          aAS K0 K1 K2 * aik F c r)
    {t : ℝ} (ht : t ∈ Set.Ico a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → t + h ∈ Set.Icc a b →
      (aDk F c (t + h) - aDk F c t) / h ≤
        (aAS K0 K1 K2 + K2) * aDk F c t +
          aAS K0 K1 K2 * aik F c t + ε := by
  exact intervalIntegral.yTr
    ((continuousOn_const.mul hT).add (continuousOn_const.mul hL)) hbound ht hε
end PoincareMT.oY
end
section
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem qaw (hc : aeE F c)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) (x : ℝ) :
    Qn (abB F c t)
      (2 * (F.metric t).inner (c x t)
        (adf (F.connection t) (fun y ↦ c y t)
          (adK F c t) x)
        (adK F c t x)) x := by
  have hmem : (x, t) ∈ (Set.univ ×ˢ Set.Ioo a b : Set (ℝ × ℝ)) := ⟨Set.mem_univ _, ht⟩
  have oD : Qm (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ))
      (fun y : ℝ ↦ (y, t)) x :=
    (differentiableAt_id.prodMk (differentiableAt_const t)).mdifferentiableAt
  have hH := ((((dlO F c hc) (x, t) hmem).contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hmem)).mdifferentiableAt (by simp)).comp x oD
  have hγ := (hc.wA_regular t (Set.Ioo_subset_Icc_self ht) x).mdifferentiableAt
    (by norm_num)
  have h := bSs (F.connection t) (γ := fun y ↦ c y t)
    (Y := adK F c t) (Z := adK F c t) hγ hH hH
  apply h.congr_deriv
  rw [(F.metric t).symm (c x t) (adK F c t x)
    (adf (F.connection t) (fun y ↦ c y t)
      (adK F c t) x)]
  ring
theorem yTz (hc : aeE F c)
    {ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Ioo a b) (x : ℝ) :
    ab4 F c t (ati F c ε t) x =
      (F.metric t).inner (c x t) (bxT F c t x)
        (adK F c t x) / ati F c ε t x := by
  have h := yTv F c hε
    (qaw F c hc ht x)
  have horth : (F.metric t).inner (c x t) (afv F c t x)
      (adK F c t x) = 0 := by
    rw [(F.metric t).symm]
    exact gsm F c hc (Set.Ioo_subset_Icc_self ht) x
  have hh := (d5I F c hε t x).ne'
  have hv := (aDl F c hc (Set.Ioo_subset_Icc_self ht) x).ne'
  rw [ab4, h.deriv]
  simp only [bxT, arh, map_sub, sub_apply, map_smul,
    smul_apply, smul_eq_mul, horth, mul_zero, sub_zero]
  field_simp
theorem iDN (hc : aeE F c)
    {ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Ioo a b) (x : ℝ) :
    let P := bxT F c t x
    (ab4 F c t (ati F c ε t) x) ^ 2 ≤
      (F.metric t).inner (c x t) P P := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let P := bxT F c t x
  let H := adK F c t x
  have hCS : ((F.metric t).inner (c x t) P H) ^ 2 ≤
      (F.metric t).inner (c x t) P P * abB F c t x := by
    change (inner ℝ P H) ^ 2 ≤ inner ℝ P P * inner ℝ H H
    simpa only [pow_two] using real_inner_mul_inner_self_le P H
  have hP : 0 ≤ (F.metric t).inner (c x t) P P := by
    change 0 ≤ inner ℝ P P
    exact real_inner_self_nonneg
  have hk : abB F c t x ≤ ati F c ε t x ^ 2 := by
    rw [mg9 F c ε t x]
    exact le_add_of_nonneg_right (sq_nonneg ε)
  have hbound := hCS.trans (mul_le_mul_of_nonneg_left hk hP)
  rw [yTz F c hc hε ht x, div_pow]
  exact (div_le_iff₀ (sq_pos_of_pos (d5I F c hε t x))).mpr hbound
end PoincareMT.oY
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
theorem u04
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (P60 : gl9 g) :
    oMB g := by
  obtain ⟨e₀, he₀, cQ, f, aFM, oMC, aeW⟩ := P60
  have asM : IsLeast (lj0 g) e₀ := by
    refine ⟨?_, ?_⟩
    · exact ⟨f, aFM.smooth.of_le (by simp), oMC, aeW⟩
    · rintro a ⟨h, l7, hnontrivial, rfl⟩
      exact le_of_not_gt (fun hlt => hnontrivial (cQ h l7 hlt))
  have oT : jzY g = e₀ := asM.csInf_eq
  refine ⟨?_, ?_, f, aFM, oMC, aeW.trans oT.symm⟩
  · simpa only [oT] using he₀
  · simpa only [oT] using asM
theorem u05
    (core : aVC.{u}) (u06 : kJY.{u}) :
    oMD.{u} := by
  intro M _ _ _ _ _ g hcompact eta jh
  obtain ⟨zeta, axi, u07, cQ⟩ := u06 g hcompact eta jh
  refine ⟨zeta, axi, u07, ?_⟩
  intro F aag uj
  obtain ⟨c, hc⟩ := (core.family g hcompact F aag).attained
  obtain ⟨_, _, _, aeW⟩ := cQ (F c) (uj c)
  rw [← hc]
  exact aeW
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
structure eOA {t₀ t₁ : ℝ}
    (P : bLt M t₀ t₁) where
  u2f : t₀ < t₁
  connected : IsConnected (Set.univ : Set M)
  basepoint : M
  ff4 : Subsingleton (HomotopyGroup.Pi 2 M basepoint)
  oMc : ¬ P.family.Homotopic (dxp basepoint)
  lka : ∀ t : Set.Icc t₀ t₁, ∃ x : M,
    (P.flow.connection t.1).aF x =
      aSJ P.flow t.1
  jzL : Qp (fun t : Set.Icc t₀ t₁ =>
    aSJ P.flow t.1)
noncomputable def bhh {t₀ t₁ : ℝ}
    (P : bLt M t₀ t₁)
    (t : Set.Icc t₀ t₁) : ℝ :=
  b04 (P.flow.metric t.1) P.family
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
theorem oMy
    {M : Type u} [Qc M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (P60 : g8o g)
    (F : ContinuousMap abk (yW (M := M)))
    (aag : a0w F) : fNe g F := by
  have afe : Qp (fun c => als g (F c)) :=
    P60.nRw.comp_continuous F.continuous aag
  obtain ⟨c, _, hc⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set abk).Nonempty)
    afe.continuousOn
  have dmL : IsGreatest (Set.range (fun c => als g (F c)))
      (als g (F c)) := by
    refine ⟨⟨c, rfl⟩, ?_⟩
    rintro _ ⟨d, rfl⟩
    exact hc (Set.mem_univ d)
  have oT : bCs g F = als g (F c) := dmL.csSup_eq
  exact
    { onA := afe
      h5g := ⟨als g (F c), dmL.2⟩
      attained := ⟨c, oT.symm⟩
      nonnegative := oT.symm ▸ P60.nonnegative (F c) (aag c) }
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
private theorem u0B (g : RiemannianMetric 3 M) (x : M)
    (v : Qb (𝓡 3) x) : 0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos x v hv).le
theorem u0C (g h : RiemannianMetric 3 M)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ x : M, ∀ v : Qb (𝓡 3) x,
      h.inner x v v ≤ c * g.inner x v v)
    (x : M) (u v : Qb (𝓡 3) x) :
    h.inner x u u * h.inner x v v - (h.inner x u v) ^ 2 ≤
      c ^ 2 * (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) := by
  by_cases hu : u = 0
  · simp [hu]
  have hgu : 0 < g.inner x u u := g.pos x u hu
  let a := g.inner x u v / g.inner x u u
  let w := v - a • u
  have aro (k : RiemannianMetric 3 M) :
      k.inner x u u * k.inner x v v - (k.inner x u v) ^ 2 =
        k.inner x u u * k.inner x w w - (k.inner x u w) ^ 2 := by
    dsimp [w]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [k.symm x v u]
    ring
  have horth : g.inner x u w = 0 := by
    dsimp [w, a]
    simp only [map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  rw [aro h, aro g, horth, zero_pow (by decide : 2 ≠ 0), sub_zero]
  calc
    _ ≤ h.inner x u u * h.inner x w w := sub_le_self _ (sq_nonneg _)
    _ ≤ (c * g.inner x u u) * (c * g.inner x w w) :=
      mul_le_mul (hbound x u) (hbound x w) (u0B h x w)
        (mul_nonneg hc hgu.le)
    _ = _ := by ring
theorem u0D (g h : RiemannianMetric 3 M)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ x : M, ∀ v : Qb (𝓡 3) x,
      h.inner x v v ≤ c * g.inner x v v)
    (f : aW → M) (z : aW) :
    bxx h f z ≤ c * bxx g f z := by
  let e := fun i : Fin 2 => mfderiv (𝓡 2) (𝓡 3) f z
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hdet := u0C g h hc hbound (f z) (e 0) (e 1)
  have hdet' : Matrix.det (xZ h f z) ≤
      c ^ 2 * Matrix.det (xZ g f z) := by
    unfold xZ
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    change h.inner (f z) (e 0) (e 0) * h.inner (f z) (e 1) (e 1) -
      h.inner (f z) (e 0) (e 1) * h.inner (f z) (e 1) (e 0) ≤ _
    rw [h.symm (f z) (e 1) (e 0), g.symm (f z) (e 1) (e 0)]
    simpa only [pow_two] using hdet
  change Real.sqrt (max 0 (Matrix.det (xZ h f z))) ≤
    c * Real.sqrt (max 0 (Matrix.det (xZ g f z)))
  rw [max_eq_right (dj4 h f z),
    max_eq_right (dj4 g f z)]
  calc
    _ ≤ Real.sqrt (c ^ 2 * Matrix.det (xZ g f z)) := Real.sqrt_le_sqrt hdet'
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
noncomputable def jzN [T2Space M]
    (g h : RiemannianMetric 3 M) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : M, ∀ v : Qb (𝓡 3) x,
      h.inner x v v ≤ c * g.inner x v v)
    {γ : yW (M := M)} (D : aok g γ) :
    aok h γ := by
  have hC : 0 ≤ Real.sqrt c * D.axD :=
    mul_nonneg (Real.sqrt_nonneg _) D.aLK
  have zO : ∀ x y : c7y,
      h.edist (D.map x) (D.map y) ≤
        ENNReal.ofReal (Real.sqrt c * D.axD) *
          ENNReal.ofReal ‖(x : aW) - y‖ := by
    intro x y
    have he := g.bSm h
      (F := id) contMDiff_id (Real.sqrt_pos.mpr hc)
      (fun z v => by
        simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply,
          Real.sq_sqrt hc.le] using hbound z v) (D.map x) (D.map y)
    calc
      _ ≤ ENNReal.ofReal (Real.sqrt c) * g.edist (D.map x) (D.map y) := he
      _ ≤ ENNReal.ofReal (Real.sqrt c) *
          (ENNReal.ofReal D.axD * ENNReal.ofReal ‖(x : aW) - y‖) :=
        mul_le_mul_right (D.bZR x y) _
      _ = _ := by rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc]
  exact {
    map := D.map
    b4t := D.b4t
    beY := D.beY
    reparameterization := D.reparameterization
    aBy := D.aBy
    axD := Real.sqrt c * D.axD
    aLK := hC
    bZR := zO
    a2y := nRO h hC zO
    bKV := integral_nonneg (fun _ => Real.sqrt_nonneg _) }
theorem u0E [T2Space M]
    (g h : RiemannianMetric 3 M) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : M, ∀ v : Qb (𝓡 3) x,
      h.inner x v v ≤ c * g.inner x v v)
    {γ : yW (M := M)} (D : aok g γ) :
    (jzN g h hc hbound D).area ≤ c * D.area := by
  change (∫ z in n7, bxx h D.map z) ≤
    c * ∫ z in n7, bxx g D.map z
  rw [← integral_const_mul]
  exact integral_mono (jzN g h hc hbound D).a2y
    (D.a2y.const_mul c) (u0D g h hc.le hbound D.map)
theorem u0F [T2Space M]
    (g h : RiemannianMetric 3 M) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : M, ∀ v : Qb (𝓡 3) x,
      h.inner x v v ≤ c * g.inner x v v)
    {d : ℝ} (hd : 0 < d)
    (ano : ∀ x : M, ∀ v : Qb (𝓡 3) x,
      g.inner x v v ≤ d * h.inner x v v)
    (γ : yW (M := M)) :
    als h γ ≤ c * als g γ := by
  classical
  by_cases hnonempty : Nonempty (aok g γ)
  swap
  · have hg : Set.range (fun D : aok g γ => D.area) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨D, rfl⟩
      exact hnonempty ⟨D⟩
    have hh : Set.range (fun D : aok h γ => D.area) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨D, rfl⟩
      exact hnonempty ⟨jzN h g hd ano D⟩
    simp only [als, hg, hh, Real.sInf_empty, mul_zero, le_refl]
  obtain ⟨D⟩ := hnonempty
  have hle : als h γ / c ≤ als g γ := by
    change als h γ / c ≤ sInf (Set.range (fun E : aok g γ => E.area))
    apply le_csInf (show (Set.range (fun E : aok g γ => E.area)).Nonempty
      from ⟨D.area, D, rfl⟩)
    rintro _ ⟨E, rfl⟩
    apply (div_le_iff₀ hc).mpr
    calc
      _ ≤ (jzN g h hc hbound E).area :=
        dMF h γ _
      _ ≤ c * E.area := u0E g h hc hbound E
      _ = _ := mul_comm _ _
  exact (div_le_iff₀ hc).mp hle |>.trans_eq (mul_comm _ _)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT
variable {M N : Type*}
  [Qc M] [Qd lQ M] [Qe (𝓡 3) ∞ M]
  [Qc N] [Qd lQ N] [Qe (𝓡 3) ∞ N]
private theorem u22 (g : RiemannianMetric 3 M) (x : M)
    (v : Qb (𝓡 3) x) : 0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos x v hv).le
theorem u23
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (f : M → N) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ x v,
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤
        c * g.inner x v v)
    (x : M) (u v : Qb (𝓡 3) x) :
    let L := mfderiv (𝓡 3) (𝓡 3) f x
    h.inner (f x) (L u) (L u) * h.inner (f x) (L v) (L v) -
        (h.inner (f x) (L u) (L v)) ^ 2 ≤
      c ^ 2 * (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) := by
  dsimp only
  let L := mfderiv (𝓡 3) (𝓡 3) f x
  by_cases hu : u = 0
  · simp [hu]
  have hgu : 0 < g.inner x u u := g.pos x u hu
  let a := g.inner x u v / g.inner x u u
  let w := v - a • u
  have u24 : g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 =
      g.inner x u u * g.inner x w w - (g.inner x u w) ^ 2 := by
    dsimp [w]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [g.symm x v u]
    ring
  have u25 : h.inner (f x) (L u) (L u) * h.inner (f x) (L v) (L v) -
      (h.inner (f x) (L u) (L v)) ^ 2 =
      h.inner (f x) (L u) (L u) * h.inner (f x) (L w) (L w) -
        (h.inner (f x) (L u) (L w)) ^ 2 := by
    dsimp [w]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [h.symm (f x) (L v) (L u)]
    ring
  have horth : g.inner x u w = 0 := by
    dsimp [w, a]
    simp only [map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  change h.inner (f x) (L u) (L u) * h.inner (f x) (L v) (L v) -
    (h.inner (f x) (L u) (L v)) ^ 2 ≤ _
  rw [u25, u24, horth, zero_pow (by decide : 2 ≠ 0), sub_zero]
  calc
    _ ≤ h.inner (f x) (L u) (L u) * h.inner (f x) (L w) (L w) :=
      sub_le_self _ (sq_nonneg _)
    _ ≤ (c * g.inner x u u) * (c * g.inner x w w) :=
      mul_le_mul (hbound x u) (hbound x w) (u22 h (f x) (L w))
        (mul_nonneg hc hgu.le)
    _ = _ := by ring
theorem u20 [T2Space M] [T2Space N]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    {f : M → N} (hf : MDifferentiable (𝓡 3) (𝓡 3) f)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ x y, h.edist (f x) (f y) ≤ ENNReal.ofReal L * g.edist x y)
    {d : aW → M} {z : aW}
    (hd : Qm (𝓡 2) (𝓡 3) d z) :
    bxx h (f ∘ d) z ≤ L ^ 2 * bxx g d z := by
  let e := fun i : Fin 2 => mfderiv (𝓡 2) (𝓡 3) d z
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hdet := u23 g h f (sq_nonneg L)
    (u2M g h hf hL hbound) (d z) (e 0) (e 1)
  have hdet' : Matrix.det (xZ h (f ∘ d) z) ≤
      (L ^ 2) ^ 2 * Matrix.det (xZ g d z) := by
    unfold xZ
    rw [mfderiv_comp z (hf (d z)) hd, Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
    rw [h.symm (f (d z)) (mfderiv (𝓡 3) (𝓡 3) f (d z) (e 1))
      (mfderiv (𝓡 3) (𝓡 3) f (d z) (e 0)), g.symm (d z) (e 1) (e 0)]
    simpa only [pow_two] using hdet
  change Real.sqrt (max 0 (Matrix.det (xZ h (f ∘ d) z))) ≤
    L ^ 2 * Real.sqrt (max 0 (Matrix.det (xZ g d z)))
  rw [max_eq_right (dj4 h (f ∘ d) z),
    max_eq_right (dj4 g d z)]
  calc
    _ ≤ Real.sqrt ((L ^ 2) ^ 2 * Matrix.det (xZ g d z)) := Real.sqrt_le_sqrt hdet'
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg L)]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
open Set Bundle
universe u
noncomputable section
namespace PoincareMT.bY.Frame
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem wk5
    (F : bY n M (Ico a b)) (x₀ x : M)
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x₀).baseSet)
    {t : ℝ} (ht : t ∈ Ico a b) :
    HasDerivWithinAt
      (fun s => ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) x₀ x x₀ x (anK F s x))
      ((ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) x₀ x x₀ x (bC2 F x t)).comp
        (ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n))
          (Qb (𝓡 n) : M → Type _) (Qa ℝ (Fin n))
          (Qb (𝓡 n) : M → Type _) x₀ x x₀ x (anK F t x)))
      (Ico a b) t := by
  let : RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  let : Qi (Qb (𝓡 n) x) := inferInstance
  let : Qo ℝ (Qb (𝓡 n) x) := inferInstance
  let e := (trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n) : M → Type _) x₀).continuousLinearEquivAt ℝ x hx
  simp only [ContinuousLinearMap.inCoordinates_eq hx hx]
  have hd := (e.arrowCongr e).hasFDerivAt.comp_hasDerivWithinAt t
    (lGu F ht x)
  convert hd using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  change e (bC2 F x t
    (e.symm (e (anK F t x (e.symm v))))) =
      e (bC2 F x t (anK F t x (e.symm v)))
  rw [e.symm_apply_apply]
theorem wk4
    (F : bY n M (Ico a b)) (hab : a < b) (x₀ x : M)
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x₀).baseSet) :
    ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x₀ x x₀ x (anK F a x) =
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) := by
  rw [lGv F hab, ContinuousLinearMap.inCoordinates_eq hx hx]
  ext v
  simp
end PoincareMT.bY.Frame
end
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (d7Y)
end PoincareMT.Proofs.M03
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Set Filter Bundle
universe u v
namespace PoincareMT
noncomputable section
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {T : ayA K} {C : Type v} [Qc C]
  [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
theorem fgf (e : aFv F T C)
    (p : T.Point × C) :
    (mfderiv (gI n) (gI n) e.tol9 p).IsInvertible := by
  let L : ahC n →L[ℝ] ahC n :=
    mfderiv (gI n) (gI n) e.tol9 p
  have hL : Function.Bijective L :=
    ⟨e.b09 p,
      (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp
        (e.b09 p)⟩
  exact ⟨ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hL.1) (LinearMap.range_eq_top.mpr hL.2), rfl⟩
theorem ic7 (e : aFv F T C)
    (G : aX3 e) (t : T.Point) (x : C)
    (v : Qb (𝓡 n) x) :
    mfderiv (gI n) (gI n) e.tol9 (t, x) (0, v) =
      (G.abS t x v).val := by
  let : Qi (Qb (𝓡∂ 1) t) :=
    inferInstanceAs (Qi (Qa ℝ (Fin 1)))
  let : Qo ℝ (Qb (𝓡∂ 1) t) :=
    inferInstanceAs (Qo ℝ (Qa ℝ (Fin 1)))
  let : Qi (Qb (𝓡 n) x) :=
    inferInstanceAs (Qi (Qa ℝ (Fin n)))
  let : Qo ℝ (Qb (𝓡 n) x) :=
    inferInstanceAs (Qo ℝ (Qa ℝ (Fin n)))
  let : Qi
      (Qb (gI n) (e.tol9 (t, x))) :=
    inferInstanceAs (Qi (ahC n))
  let : Qo ℝ
      (Qb (gI n) (e.tol9 (t, x))) :=
    inferInstanceAs (Qo ℝ (ahC n))
  have h := mfderiv_prod_eq_add_apply (p := (t, x))
    (e.smooth.mdifferentiableAt (by simp)) (v := (0, v))
  simpa only [map_zero, zero_add, G.abS_eq] using h
theorem oNV (e : aFv F T C)
    (G : aX3 e) :
    VectorField.mpullback (gI n) (gI n) e.tol9
      (show (p : F.Point) → TangentSpace (gI n) p from F.ajt) =
      fun p : T.Point × C => (T.apD p.1, aRh G p.1 p.2) := by
  funext p
  rw [VectorField.mpullback_apply,
    ← oNC e G p.1 p.2]
  exact (fgf e p).inverse_apply_self _
theorem jAD (e : aFv F T C)
    (G : aX3 e) (V : as6 F) :
    VectorField.mpullback (gI n) (gI n) e.tol9
      (a84 F V) =
      fun p : T.Point × C => (0, aQw G V p.1 p.2) := by
  funext p
  have h := ic7 e G p.1 p.2
    (aQw G V p.1 p.2)
  simp only [aQw, ContinuousLinearEquiv.apply_symm_apply] at h
  rw [VectorField.mpullback_apply]
  change (mfderiv (gI n) (gI n) e.tol9 p).inverse
    (V (e.tol9 p)).val = _
  rw [← h]
  exact (fgf e p).inverse_apply_self _
theorem oNS
    (e : aFv F T C) (G : aX3 e) :
    Qw (gI n) (gI n).tangent ∞
      (fun p : T.Point × C => (⟨p, (T.apD p.1, aRh G p.1 p.2)⟩ :
        Qt (gI n) (T.Point × C))) := by
  let : Qd (ModelProd (Qs 1)
      (Qa ℝ (Fin n))) F.Point := F.chartedSpace
  let : Qe (gI n) ∞ F.Point := F.isManifold
  let : Qd (Qs 1) T.Point := T.chartedSpace
  let : Qe (𝓡∂ 1) ∞ T.Point := T.isManifold
  have hs := F.b1a.mpullback_vectorField e.smooth
    (fgf e) (by simp)
  simpa only [oNV e G] using hs
theorem jAE
    (e : aFv F T C) (G : aX3 e)
    (V : as6 F) (O : Set F.Point) (hO : IsOpen O)
    (hV : aBV F V O) (p : T.Point × C)
    (hp : e.tol9 p ∈ O) :
    Qr (gI n) (gI n).tangent ∞
      (fun q : T.Point × C => (⟨q, (0, aQw G V q.1 q.2)⟩ :
        Qt (gI n) (T.Point × C))) p := by
  let : Qd (ModelProd (Qs 1)
      (Qa ℝ (Fin n))) F.Point := F.chartedSpace
  let : Qe (gI n) ∞ F.Point := F.isManifold
  let : Qd (Qs 1) T.Point := T.chartedSpace
  let : Qe (𝓡∂ 1) ∞ T.Point := T.isManifold
  have hs := (hV.eOQ.contMDiffAt (hO.mem_nhds hp)).mpullback_vectorField_preimage
    (e.smooth p) (fgf e p) (by simp)
  simpa only [jAD e G V] using hs
theorem gxl
    (e : aFv F T C) (G : aX3 e)
    (V : as6 F) (O : Set F.Point) (hO : IsOpen O)
    (hV : aBV F V O) (p : T.Point × C)
    (hp : e.tol9 p ∈ O) :
    Qr (gI n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q : T.Point × C => Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n)) q.2 (aQw G V q.1 q.2)) p := by
  let : Qd (ModelProd (Qs 1)
      (Qa ℝ (Fin n))) F.Point := F.chartedSpace
  let : Qe (gI n) ∞ F.Point := F.isManifold
  let : Qd (Qs 1) T.Point := T.chartedSpace
  let : Qe (𝓡∂ 1) ∞ T.Point := T.isManifold
  have hs := jAE e G V O hO hV p hp
  have r8 := (contMDiff_equivTangentBundleProd
    (I := 𝓡∂ 1) (M := T.Point) (I' := 𝓡 n) (M' := C) (n := ∞)).snd
  exact (r8.contMDiffAt.comp p hs)
theorem u4S
    (e : aFv F T C) (G : aX3 e)
    (V : as6 F) (O : Set F.Point) (hO : IsOpen O)
    (hV : aBV F V O) (t : T.Point) (x : C)
    (hp : e.tol9 (t, x) ∈ O) :
    (0, (G.abS t x).symm
      (bqL F V (e.tol9 (t, x)))) =
      VectorField.mlieBracket (gI n)
        (fun p : T.Point × C => (T.apD p.1, aRh G p.1 p.2))
        (fun p : T.Point × C => (0, aQw G V p.1 p.2)) (t, x) := by
  let : Qd (ModelProd (Qs 1)
      (Qa ℝ (Fin n))) F.Point := F.chartedSpace
  let : Qe (gI n) ∞ F.Point := F.isManifold
  let : Qd (Qs 1) T.Point := T.chartedSpace
  let : Qe (𝓡∂ 1) ∞ T.Point := T.isManifold
  let : Qe (gI n) (minSmoothness ℝ 2) (T.Point × C) := by
    simp only [minSmoothness_of_isRCLikeNormedField, gI]
    infer_instance
  let : Qe (gI n) (minSmoothness ℝ 2) F.Point := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hb := VectorField.mpullback_mlieBracket
    ((F.b1a (e.tol9 (t, x))).mdifferentiableAt (by simp))
    ((hV.eOQ.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp))
    (e.smooth (t, x)) (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  rw [oNV e G,
    jAD e G V] at hb
  rw [VectorField.mpullback_apply, ← oNW hO hV hp] at hb
  have hs := ic7 e G t x
    ((G.abS t x).symm (bqL F V (e.tol9 (t, x))))
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hs
  rw [← hs] at hb
  simpa only [ContinuousLinearEquiv.apply_symm_apply,
    (fgf e (t, x)).inverse_apply_self] using hb
theorem u4T
    (e : aFv F T C) (G : aX3 e)
    (c : a82 G.metric)
    (hW : Qw (gI n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q : T.Point × C => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        q.2 (aRh G q.1 q.2)))
    (V : as6 F) (O : Set F.Point) (hO : IsOpen O)
    (hV : aBV F V O) (t : T.Point) (x : C)
    (hp : e.tol9 (t, x) ∈ O) :
    VectorField.mlieBracket (𝓡 n) (aRh G t)
      (aQw G V t) x =
      (c t.val).connection (aQw G V t) x (aRh G t x) -
        (c t.val).connection (aRh G t) x (aQw G V t x) := by
  let : Qd (Qs 1) T.Point := T.chartedSpace
  let : Qe (𝓡∂ 1) ∞ T.Point := T.isManifold
  apply ((c t.val).connection.torsion_eq_zero_iff.mp (c t.val).aTg _ _).symm
  · exact ((hW (t, x)).comp x (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
      (by simp)
  · exact ((gxl e G V O hO hV (t, x) hp).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
theorem lkG
    (e : aFv F T C) (G : aX3 e)
    (V : as6 F) (O : Set F.Point) (hO : IsOpen O)
    (hV : aBV F V O) (t : T.Point) (x : C)
    (hp : e.tol9 (t, x) ∈ O) :
    eOM G V t x =
      mfderiv (𝓡∂ 1) (𝓡 n)
        (fun s : T.Point => (show EuclideanSpace ℝ (Fin n) from aQw G V s x))
        t (T.apD t) := by
  let : Qd (Qs 1) T.Point := T.chartedSpace
  let : Qe (𝓡∂ 1) ∞ T.Point := T.isManifold
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : C → Type _) :=
    ⟨(G.metric t.val).toRiemannianMetric⟩
  let L : Qb (𝓡 n) x ≃L[ℝ] Qa ℝ (Fin n) :=
    (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x).continuousLinearEquivAt
      ℝ x (mem_baseSet_trivializationAt _ _ x)
  have hL (w : TangentSpace (𝓡 n) x) : L w = (show EuclideanSpace ℝ (Fin n) from w) := by
    dsimp only [L]
    rw [Trivialization.coe_continuousLinearEquivAt_eq,
      TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source _ x),
      mfderiv_extChartAt_self]
    rfl
  have oNX (w : EuclideanSpace ℝ (Fin n)) : L.symm w = (show TangentSpace (𝓡 n) x from w) := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using (hL (L.symm w)).symm
  have hs := (gxl e G V O hO hV (t, x) hp).comp t
    (contMDiffAt_id.prodMk contMDiffAt_const)
  have z8 : Qr (𝓡∂ 1) (𝓡 n) ∞
      (fun s : T.Point => (show EuclideanSpace ℝ (Fin n) from aQw G V s x)) t := by
    have hc := (Bundle.contMDiffAt_totalSpace.mp hs).2
    change Qr (𝓡∂ 1) (𝓡 n) ∞
      (fun s : T.Point => L (aQw G V s x)) t at hc
    simpa only [hL] using hc
  have hcomp := mfderiv_comp_apply (x := t)
    L.symm.differentiableAt.mdifferentiableAt
    (z8.mdifferentiableAt (by simp)) (T.apD t)
  have hfun : L.symm ∘
      (fun s : T.Point => (show EuclideanSpace ℝ (Fin n) from aQw G V s x)) =
      (fun s : T.Point => aQw G V s x) := by
    funext s
    exact oNX _
  rw [hfun, mfderiv_eq_fderiv, L.symm.fderiv] at hcomp
  change mfderiv (𝓡∂ 1) 𝓘(ℝ, Qb (𝓡 n) x)
      (fun s : T.Point => aQw G V s x) t (T.apD t) =
    L.symm (mfderiv (𝓡∂ 1) (𝓡 n)
      (fun s : T.Point => (show EuclideanSpace ℝ (Fin n) from aQw G V s x))
      t (T.apD t)) at hcomp
  rw [oNX] at hcomp
  exact hcomp
theorem u4N
    (e : aFv F T C) (G : aX3 e)
    (c : a82 G.metric)
    (hW : Qw (gI n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q : T.Point × C => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        q.2 (aRh G q.1 q.2)))
    (V : as6 F) (O : Set F.Point) (hO : IsOpen O)
    (hV : aBV F V O) (t : T.Point) (x : C)
    (hp : e.tol9 (t, x) ∈ O) :
    bqL F V (e.tol9 (t, x)) =
      G.abS t x
        (eOM G V t x +
          (c t.val).connection (aQw G V t) x (aRh G t x) -
          (c t.val).connection (aRh G t) x (aQw G V t x)) := by
  let : Qd (Qs 1) T.Point := T.chartedSpace
  let : Qe (𝓡∂ 1) ∞ T.Point := T.isManifold
  have hb := congrArg Prod.snd (u4S e G V O hO hV t x hp)
  have hs := Poincare.Manifold.VectorField.nMh T.apD (aRh G)
    (aQw G V) (t, x)
    (oNS e G (t, x))
    (jAE e G V O hO hV (t, x) hp)
  apply (G.abS t x).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have h := hb.trans hs
  rw [← lkG e G V O hO hV t x hp,
    u4T e G c hW V O hO hV t x hp] at h
  simpa only [add_sub_assoc] using h
end
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {S : ∀ s : ℝ, aFQ F s}
  {T : ayA K} {C : Type v} [Qc C]
  [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
  {e : aFv F T C}
structure u37
    (e : aFv F T C)
    (G : aX3 e) : Prop where
  cH7 : ∀ t : T.Point,
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (aFR e S t)
  gxh : ∀ (t : T.Point) (x : C) (u : Qb (𝓡 n) x),
    (S t.val).aoE (aFR e S t x)
      (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) x u) =
        G.abS t x u
  dnl : ∀ (t : T.Point) (x : C)
      (u v : Qb (𝓡 n) x),
    (S t.val).abN.inner (aFR e S t x)
      (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) x u)
      (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) x v) =
        (G.metric t.val).inner x u v
theorem lkx
    (e : aFv F T C)
    (G : aX3 e) :
    u37 (S := S) e G where
  cH7 := fun t ↦ dnm e S G t
  gxh := fun t x u ↦ eOL e S G t x u
  dnl := fun t x u v ↦
    u38 e S G t x u v
      (eOL e S G t x u)
      (eOL e S G t x v)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.Generalized.asS
theorem u6H
    {n : ℕ} {X : Type u} [Qc X]
    {time : X → ℝ} {I K : mO}
    (G : wN n X time I)
    (D : ayA K)
    {C : Type v} [Qc C]
    [Qd (Qa ℝ (Fin n)) C]
    [Qe (𝓡 n) ∞ C]
    (e : auf G.e9 D C)
    (g : aPa e)
    (q : D.Point × C) :
    Set.range e.tol9 ∈
      𝓝[{p : G.Point | G.e9.rW p ∈ K.domain}]
        (e.tol9 q) := by
  obtain ⟨i, z, hz⟩ := G.jN.covers (e.tol9 q)
  let e0 := G.jN.cylinder i
  let hlocal := G.jN.aHq i z
  let phi := hlocal.localInverse
  have hp0 : e.tol9 q ∈ phi.source := by
    rw [← hz]
    exact hlocal.localInverse_mem_source
  have hbase : phi (e.tol9 q) = z := by
    rw [← hz]
    exact hlocal.localInverse_left_inv hlocal.localInverse_mem_target
  have lB : z.1.val = q.1.val := by
    rw [← e0.asE z, ← e.asE q]
    exact congrArg G.e9.rW hz
  obtain ⟨A, V0, hA, hzA, hV0, eOY, afm⟩ :=
    mem_nhds_prod_iff'.mp (phi.open_target.mem_nhds hlocal.localInverse_mem_target)
  let O1 := phi.source ∩ phi ⁻¹' (A ×ˢ V0)
  have hO1 : IsOpen O1 := phi.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
    phi.open_source (hA.prod hV0)
  have jAT : e.tol9 q ∈ O1 := by
    refine ⟨hp0, ?_⟩
    change phi (e.tol9 q) ∈ A ×ˢ V0
    rw [hbase]
    exact ⟨hzA, eOY⟩
  obtain ⟨U, V, hU, hqU, hV, hqV, hprod⟩ := mem_nhds_prod_iff'.mp
    (e.embedding.continuous.continuousAt (hO1.mem_nhds jAT))
  obtain ⟨delta, hdelta, fNJ⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hqU)
  have bOP (t : D.Point) (ht : |t.val - q.1.val| < delta)
      (c : C) (hc : c ∈ V) : e.tol9 (t, c) ∈ O1 := by
    apply hprod
    exact ⟨fNJ (by simpa only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht), hc⟩
  let eT := aFR e.toaFv G.slices q.1
  let gT : G.jN.wA i → (G.slices q.1.val).Point :=
    fun c => ⟨e0.tol9 (z.1, c), (e0.asE _).trans lB⟩
  have u6I : IsOpen (eT '' V) :=
    (dnm e.toaFv G.slices
      g.toaX3 q.1).isOpenMap V hV
  have hgT : Qp gT :=
    (e0.embedding.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  let W := V0 ∩ gT ⁻¹' (eT '' V)
  have hW : IsOpen W := hV0.inter (u6I.preimage hgT)
  have hzW : z.2 ∈ W := by
    refine ⟨eOY, q.2, hqV, ?_⟩
    apply Subtype.ext
    exact hz.symm
  let O2 := phi.source ∩ (fun p : G.Point => (phi p).2) ⁻¹' W
  have hO2 : IsOpen O2 :=
    (continuous_snd.comp_continuousOn phi.contMDiffOn_toFun.continuousOn).isOpen_inter_preimage
      phi.open_source hW
  have u6K : e.tol9 q ∈ O2 := by
    refine ⟨hp0, ?_⟩
    change (phi (e.tol9 q)).2 ∈ W
    rwa [hbase]
  let O := O1 ∩ O2 ∩ {p : G.Point | |G.e9.rW p - q.1.val| < delta}
  have eOZ : Qp G.e9.rW :=
    (show ContMDiff (gI n) 𝓘(ℝ) ∞ G.e9.rW from
      G.e9.bdJ).continuous
  have hO : IsOpen O := (hO1.inter hO2).inter
    (isOpen_lt ((eOZ.sub continuous_const).abs) continuous_const)
  have hpO : e.tol9 q ∈ O := by
    refine ⟨⟨jAT, u6K⟩, ?_⟩
    change |G.e9.rW (e.tol9 q) - q.1.val| < delta
    simpa only [e.asE, sub_self, abs_zero] using hdelta
  apply mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hpO))
    self_mem_nhdsWithin)
  rintro p ⟨hp, htK⟩
  have oOL : p ∈ phi.source := hp.1.1.1
  have hpW : (phi p).2 ∈ W := hp.1.2.2
  obtain ⟨c, hc, hmatch⟩ := hpW.2
  let t : D.Point := ⟨G.e9.rW p, htK⟩
  have csb : |t.val - q.1.val| < delta := hp.2
  have j6 : e.tol9 (t, c) ∈ O1 := bOP t csb c hc
  have nT : (z.1, (phi p).2) ∈ phi.target := afm ⟨hzA, hpW.1⟩
  have u6L : phi (e.tol9 (q.1, c)) = (z.1, (phi p).2) := by
    have hm : e.tol9 (q.1, c) = e0.tol9 (z.1, (phi p).2) :=
      congrArg (fun w : (G.slices q.1.val).Point => w.val) hmatch
    rw [hm]
    exact hlocal.localInverse_left_inv nT
  have hconstant : (phi (e.tol9 (q.1, c))).2 =
      (phi (e.tol9 (t, c))).2 := by
    rcases le_total q.1.val t.val with hle | hle
    · apply jAU e0 z hlocal
        e.toa7V c q.1 t hle
      intro s nW tW
      apply (bOP s ?_ c hc).1
      rw [abs_of_nonneg (sub_nonneg.mpr nW)]
      exact (sub_le_sub_right tW q.1.val).trans_lt
        ((le_abs_self (t.val - q.1.val)).trans_lt csb)
    · symm
      apply jAU e0 z hlocal
        e.toa7V c t q.1 hle
      intro s nW tW
      apply (bOP s ?_ c hc).1
      rw [abs_of_nonpos (sub_nonpos.mpr tW)]
      have hbound := (neg_le_abs (t.val - q.1.val)).trans_lt csb
      linarith
  have ag1 : (phi (e.tol9 (t, c))).2 = (phi p).2 := by
    rw [u6L] at hconstant
    exact hconstant.symm
  have htime (w : G.Point) (hw : w ∈ phi.source) :
      (phi w).1.val = G.e9.rW w := by
    rw [← e0.asE (phi w), hlocal.localInverse_right_inv hw]
  have yQ : phi (e.tol9 (t, c)) = phi p := by
    apply Prod.ext
    · apply Subtype.ext
      rw [htime _ j6.1, htime _ oOL, e.asE]
    · exact ag1
  refine ⟨(t, c), ?_⟩
  exact (hlocal.localInverse_right_inv j6.1).symm.trans
    ((congrArg e0.tol9 yQ).trans (hlocal.localInverse_right_inv oOL))
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.Generalized.asS
theorem oOw
    {n : ℕ} {X : Type u} [Qc X]
    {time : X → ℝ} {I K : mO}
    {F : ald n X time I}
    {D : ayA K}
    {C : Type v} [Qc C]
    [Qd (Qa ℝ (Fin n)) C]
    [Qe (𝓡 n) ∞ C]
    (e : auf F D C)
    (g : aPa e)
    {J : Set ℝ} {s : ℝ} (L : ℝ → D.Point × C)
    (hL : MDifferentiableWithinAt 𝓘(ℝ) (gI n) L J s)
    (hJ : UniqueDiffWithinAt ℝ J s) :
    g.abS (L s).1 (L s).2
      (mfderivWithin 𝓘(ℝ) (𝓡 n) (fun r => (L r).2) J s 1) =
      F.aou (e.tol9 (L s))
        (mfderivWithin 𝓘(ℝ) (gI n) (e.tol9 ∘ L) J s 1) := by
  let w := mfderivWithin 𝓘(ℝ) (gI n) L J s 1
  let a : ℝ := D.aWs (L s).1 w.1
  have htime : w.1 = a • D.apD (L s).1 := by
    calc
      w.1 = (D.aWs (L s).1).symm a :=
        ((D.aWs (L s).1).symm_apply_apply w.1).symm
      _ = a • D.apD (L s).1 := by
        change (D.aWs (L s).1).symm a =
          a • (D.aWs (L s).1).symm 1
        simpa only [smul_eq_mul, mul_one] using
          (D.aWs (L s).1).symm.map_smul a (1 : ℝ)
  have ag1 : mfderivWithin 𝓘(ℝ) (𝓡 n) (fun r => (L r).2) J s 1 = w.2 := by
    have h := mfderiv_comp_mfderivWithin s
      (mdifferentiableAt_snd (I := 𝓡∂ 1) (I' := 𝓡 n)) hL hJ.uniqueMDiffWithinAt
    have hh := congrArg (fun A => A (1 : ℝ)) h
    rw [mfderiv_snd] at hh
    exact hh
  have hcomp : mfderivWithin 𝓘(ℝ) (gI n) (e.tol9 ∘ L) J s 1 =
      mfderiv (gI n) (gI n) e.tol9 (L s) w := by
    exact congrArg (fun A => A (1 : ℝ))
      (mfderiv_comp_mfderivWithin s
        (e.smooth.mdifferentiableAt (by simp)) hL hJ.uniqueMDiffWithinAt)
  have hw : w = (a • D.apD (L s).1, w.2) := Prod.ext htime rfl
  rw [ag1, hcomp, hw]
  have h := jAw e.toaFv
    g.toaX3 (L s).1 (L s).2 a w.2
  rw [fNq, smul_zero, sub_zero] at h
  exact h.symm
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO}
structure byh
    (G : wN n X time I)
    (T : ℝ) (x : (G.slices T).Point) (r : ℝ) (K : mO)
    (C : Type u) [Qc C]
    [Qd (Qa ℝ (Fin n)) C]
    [Qe (𝓡 n) ∞ C] [T2Space C] [SecondCountableTopology C] where
  radius_pos : 0 < r
  dQ7 : K.domain = Set.Icc (T - r ^ 2) T
  aKG : T ∈ K.domain
  embedding : auf G.e9
    (G.oZ.interval K) C
  metric : aPa embedding
  aSP : C → (G.slices T).Point
  d7Q : Topology.IsEmbedding aSP
  da4 : Set.range aSP =
    (G.slices T).abN.ball x r
  based : ∀ c : C,
    embedding.tol9 (⟨⟨T, aKG⟩, c⟩) = (aSP c).val
  ic9 :
    Qf (𝓡 n) (𝓡 n) ∞ aSP Set.univ
  jAF : ∀ c,
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) aSP c)
  apC : ∀ s : (G.oZ.interval K).Point, ∀ c : C,
    bfH G.wC
      (embedding.tol9 (s, c)) ≤ r⁻¹ ^ 2
structure dBu
    (G : wN n X time I)
    (T : ℝ) (x : (G.slices T).Point)
    (E : acB G T x.val)
    (auO l₀ V : ℝ)
    (r : ℝ) (K : mO)
    (C : Type u) [Qc C]
    [Qd (Qa ℝ (Fin n)) C]
    [Qe (𝓡 n) ∞ C] [T2Space C] [SecondCountableTopology C]
    (B : byh G T x r K C) where
  caU : ℝ
  fgg : 0 < caU
  fgi : caU ≤ auO
  fNv : r ^ 2 ≤ caU
  bhj : T - caU ∈ I.domain
  dBv :
    Qk (closure ((G.slices T).abN.ball x r))
  stable : alT G T caU x.val E
  W : Set (G.Horizontal x.val)
  W_open : IsOpen W
  fgj : W ⊆ stable.carrier
  fNw : ∀ Z, Z ∈ W →
    E.bmG Z (Real.sqrt caU) ≤ l₀
  fgk : ENNReal.ofReal V ≤
    m7 (G.slices (T - caU)).abN
      (stable.ahe '' W)
def oN5
    {G : wN n X time I}
    {T : ℝ} {x : (G.slices T).Point}
    {E : acB G T x.val}
    {auO l₀ V r : ℝ} {K : mO} {C : Type u} [Qc C]
    [Qd (Qa ℝ (Fin n)) C]
    [Qe (𝓡 n) ∞ C] [T2Space C] [SecondCountableTopology C]
    {B : byh G T x r K C}
    (_configuration : dBu G T x E auO l₀ V r K C B)
    (κ : ℝ) : Prop :=
  ENNReal.ofReal (κ * r ^ n) ≤
    m7 (G.slices T).abN
      ((G.slices T).abN.ball x r)
structure bvJ (n : ℕ) (auO l₀ V : ℝ) where
  jAG : 0 < auO
  jAH : 0 < l₀
  jAI : 0 < V
  kappa : ℝ
  aqS : 0 < kappa
  estimate : ∀ (X : Type u) [Qc X] (time : X → ℝ)
    (I : mO)
    (G : wN n X time I)
    (T : ℝ) (x : (G.slices T).Point)
    (E : acB G T x.val)
    (r : ℝ) (K : mO)
    (C : Type u) [Qc C]
    [Qd (Qa ℝ (Fin n)) C]
    [Qe (𝓡 n) ∞ C] [T2Space C] [SecondCountableTopology C]
    (B : byh G T x r K C),
    (configuration : dBu G T x E auO l₀ V r K C B) →
      oN5 configuration kappa
def fNu (n : ℕ) : Prop :=
  ∀ (auO l₀ V : ℝ), 0 < auO → 0 < l₀ → 0 < V →
    Nonempty (bvJ.{u} n auO l₀ V)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {E H M : Type*} [Qi E] [Qo ℝ E]
  [Qc H] {J : ModelWithCorners ℝ E H}
  [Qc M] [Qd H M]
  {t : ℝ} {f : M → (G.slices t).Point} {S : Set M} {z : M}
theorem vHb
    (hf : ContMDiffWithinAt J (gI n) ∞ (fun a => (f a).val) S z) :
    ContMDiffWithinAt J (𝓡 n) ∞ f S z := by
  obtain ⟨b, U, lift, hU, hzU, hlift, hrec, htime⟩ := cbj G (f z).val
  have ht : t ∈ (G.jN.interval b).domain := by
    have h := (lift (f z).val).1.property
    rwa [(htime _ hzU).trans (f z).property] at h
  let t₀ : (G.oZ.interval (G.jN.interval b)).Point := ⟨t, ht⟩
  let g := aFR (G.jN.cylinder b).toaFv G.slices t₀
  have hg : Qw (𝓡 n) (𝓡 n) ∞ g :=
    (dnm (G.jN.cylinder b).toaFv
      G.slices (G.jN.metric b).toaX3 t₀).contMDiff
  have heq (a : M) (ha : (f a).val ∈ U) : g (lift (f a).val).2 = f a := by
    apply Subtype.ext
    change (G.jN.cylinder b).tol9 (t₀, (lift (f a).val).2) = (f a).val
    have lB : t₀ = (lift (f a).val).1 :=
      Subtype.ext ((htime _ ha).trans (f a).property).symm
    rw [lB]
    exact hrec _ ha
  have hc := ((hlift _ hzU).contMDiffAt (hU.mem_nhds hzU)).comp_contMDiffWithinAt z hf
  have hcomp := hg.contMDiffAt.comp_contMDiffWithinAt z hc.snd
  apply hcomp.congr_of_eventuallyEq _ (heq z hzU).symm
  filter_upwards [hf.continuousWithinAt (hU.mem_nhds hzU)] with a ha
  exact (heq a ha).symm
theorem jGc
    (hf : Qr J (gI n) ∞ (fun a => (f a).val) z) :
    Qr J (𝓡 n) ∞ f z :=
  (vHb (S := univ) hf.contMDiffWithinAt).contMDiffAt univ_mem
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
private theorem vGY (E : acB G T x)
    {O : Set G.Point} (hO : IsOpen O) (hx : x ∈ O) (Z : G.Horizontal x) :
    (Z, 0) ∈ interior ((b1B G T x)ᶜ ∪
      (E.domain ∩ {z | E.gamma z.1 z.2 ∈ O})) := by
  obtain ⟨U, hU, hZU, hUD⟩ := E.d8W (Z, 0) (E.bkW Z)
  have hD : E.domain ∈ 𝓝[b1B G T x] (Z, 0) :=
    mem_nhdsWithin.mpr ⟨U, hU, hZU, hUD⟩
  have hγ := (E.fPN (Z, 0) (E.bkW Z)).mono_of_mem_nhdsWithin hD
  have hO' : O ∈ 𝓝 (E.gamma Z 0) := by
    rw [E.bfQ]
    exact hO.mem_nhds hx
  have hS := Filter.inter_mem hD (hγ.preimage_mem_nhdsWithin hO')
  obtain ⟨V, hV, hVS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hS
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset hV
  intro z hz
  by_cases ha : z ∈ b1B G T x
  · exact Or.inr (hVS ⟨hz, ha⟩)
  · exact Or.inl ha
theorem lwT (E : acB G T x)
    {B : Set (G.Horizontal x)} (hB : Qk B) {K : Set G.Point}
    (hK : ∃ O : Set G.Point, IsOpen O ∧ x ∈ O ∧ O ⊆ K)
    {δ : ℝ} (hδ : 0 < δ) (ko : Set.Icc (T - δ) T ⊆ I.domain) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ δ ∧
      ∀ Z ∈ B, ∀ τ ∈ Set.Icc 0 τ₀,
        (Z, Real.sqrt τ) ∈ E.domain ∧ E.gamma Z (Real.sqrt τ) ∈ K := by
  obtain ⟨O, hO, xQ, hOK⟩ := hK
  let U := interior ((b1B G T x)ᶜ ∪
    (E.domain ∩ {z | E.gamma z.1 z.2 ∈ O}))
  have hBU : B ×ˢ {(0 : ℝ)} ⊆ U := by
    rintro ⟨Z, s⟩ ⟨_, hs⟩
    rcases Set.mem_singleton_iff.mp hs with rfl
    exact vGY E hO xQ Z
  obtain ⟨V, W, _, hW, hBV, aTp, hVW⟩ :=
    generalized_tube_lemma hB isCompact_singleton isOpen_interior hBU
  have hW0 : W ∈ 𝓝 (0 : ℝ) := hW.mem_nhds (aTp (Set.mem_singleton 0))
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW0
  let τ₀ := min δ ((ε / 2) ^ 2)
  have hτ₀ : 0 < τ₀ := lt_min hδ (sq_pos_of_pos (half_pos hε))
  refine ⟨τ₀, hτ₀, min_le_left _ _, ?_⟩
  intro Z hZ τ hτ
  have hτδ : τ ≤ δ := hτ.2.trans (min_le_left _ _)
  have yT : Real.sqrt τ ≤ ε / 2 :=
    Real.sqrt_le_iff.mpr ⟨(half_pos hε).le, hτ.2.trans (min_le_right _ _)⟩
  have hball : Real.sqrt τ ∈ Metric.ball (0 : ℝ) ε := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.sqrt_nonneg _)] using yT.trans_lt (half_lt_self hε)
  have hU : (Z, Real.sqrt τ) ∈ U := hVW ⟨hBV hZ, hεW hball⟩
  have hA : (Z, Real.sqrt τ) ∈ b1B G T x := by
    refine ⟨Real.sqrt_nonneg _, ko ?_⟩
    rw [Real.sq_sqrt hτ.1]
    exact ⟨sub_le_sub_left hτδ T, sub_le_self T hτ.1⟩
  have adX : (Z, Real.sqrt τ) ∈ E.domain ∩ {z | E.gamma z.1 z.2 ∈ O} :=
    (interior_subset hU).resolve_left (fun hnot => hnot hA)
  exact ⟨adX.1, hOK adX.2⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
private theorem vGd {x y : G.Point} (h : x = y)
    (v : G.Horizontal x) :
    (h ▸ v.val : Qb (gI n) y) = (h ▸ v : G.Horizontal y).val := by
  cases h
  rfl
theorem vGe {T τ : ℝ} {x y : G.Point} {Z : G.Horizontal x}
    (P : aIj G T τ x y Z) :
    ∃ h : P.adZ.curve 0 = x,
      h ▸ mfderivWithin (𝓘(ℝ, ℝ)) (gI n) P.adZ.curve
        (nU 0 τ) 0 (1 : ℝ) =
          (2 : ℝ) • (Z : Qb (gI n) x) := by
  obtain ⟨h, hv⟩ := P.bSZ
  refine ⟨h, ?_⟩
  have hzero : (0 : ℝ) ∈ nU 0 τ :=
    ⟨by rw [Real.sqrt_zero], Real.sqrt_nonneg τ⟩
  have hd := P.adZ.a5B 0 hzero
  simp only [mul_zero, neg_zero, zero_smul, zero_add] at hd
  rw [hd, vGd h, hv]
  rfl
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
private theorem vFW {q r : G.Point} (h : q = r)
    (v : Qb (gI n) q) :
    (show ahC n from
      (h ▸ v : Qb (gI n) r)) = v := by
  cases h
  rfl
theorem cmx (E : acB G T x)
    (Z : G.Horizontal x) {s : ℝ} (hs : (Z, s) ∈ E.domain) (hpos : 0 < s)
    {r : ℝ} (hr : r ∈ nU 0 (s ^ 2)) :
    (E.adZ Z s hs hpos).curve r = E.gamma Z r := by
  have hr0 : 0 ≤ r := by simpa [nU] using hr.1
  have hrs : r ≤ s := by
    simpa [nU, Real.sqrt_sq hpos.le] using hr.2
  have hsq : r ^ 2 ∈ Set.Icc 0 (s ^ 2) :=
    ⟨sq_nonneg r, (sq_le_sq₀ hr0 hpos.le).mpr hrs⟩
  calc
    (E.adZ Z s hs hpos).curve r =
        (E.path Z s hs hpos).curve (r ^ 2) :=
      (E.adZ Z s hs hpos).agrees r hr
    _ = E.gamma Z (Real.sqrt (r ^ 2)) := E.cH8 Z s hs hpos _ hsq
    _ = E.gamma Z r := by rw [Real.sqrt_sq hr0]
theorem o0v (E : acB G T x)
    (Z : G.Horizontal x) {s : ℝ} (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) :
    (show ahC n from
      mfderivWithin (𝓘(ℝ, ℝ)) (gI n)
        (E.adZ Z s hs hpos).curve (nU 0 (s ^ 2))
        0 (1 : ℝ)) = (2 : ℝ) • Z.val := by
  obtain ⟨hbase, hderiv⟩ := E.doj Z s hs hpos
  have oq := congrArg
    (fun v : Qb (gI n) x =>
      (show ahC n from v)) hderiv
  simpa only [vFW] using oq
theorem o0w (E : acB G T x)
    {Z W : G.Horizontal x} {s : ℝ}
    (hZ : (Z, s) ∈ E.domain) (hW : (W, s) ∈ E.domain) (hpos : 0 < s)
    (h : Set.EqOn (E.gamma Z) (E.gamma W) (nU 0 (s ^ 2))) :
    Z = W := by
  have d3r : Set.EqOn (E.adZ Z s hZ hpos).curve
      (E.adZ W s hW hpos).curve (nU 0 (s ^ 2)) := by
    intro r hr
    exact (cmx E Z hZ hpos hr).trans
      ((h hr).trans (cmx E W hW hpos hr).symm)
  have hzero : (0 : ℝ) ∈ nU 0 (s ^ 2) := by
    exact ⟨by simp, Real.sqrt_nonneg _⟩
  have hd := mfderivWithin_congr_of_mem
    (I := 𝓘(ℝ, ℝ)) (I' := gI n) d3r hzero
  have hv := congrArg (fun L : ℝ →L[ℝ] ahC n => L 1) hd
  have vFX : (2 : ℝ) • Z.val = (2 : ℝ) • W.val :=
    (o0v E Z hZ hpos).symm.trans
      (hv.trans (o0v E W hW hpos))
  apply Subtype.ext
  exact smul_right_injective (ahC n)
    (by norm_num : (2 : ℝ) ≠ 0) vFX
theorem lt5
    (E : acB G T x) {Z W : G.Horizontal x} {s : ℝ}
    (hZ : (Z, s) ∈ E.domain) (hW : (W, s) ∈ E.domain) (hpos : 0 < s)
    (h : Set.EqOn (fun t => E.gamma Z (Real.sqrt t))
      (fun t => E.gamma W (Real.sqrt t)) (Set.Icc 0 (s ^ 2))) : Z = W := by
  apply o0w E hZ hW hpos
  intro r hr
  have hr0 : 0 ≤ r := by simpa [nU] using hr.1
  have hrs : r ≤ s := by
    simpa [nU, Real.sqrt_sq hpos.le] using hr.2
  have heq := h (show r ^ 2 ∈ Set.Icc 0 (s ^ 2) from
    ⟨sq_nonneg r, (sq_le_sq₀ hr0 hpos.le).mpr hrs⟩)
  simpa only [Real.sqrt_sq hr0] using heq
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO}
structure ltI
    (G : wN n X time I)
    (T : ℝ) (x : G.Point) (E : acB G T x) where
  image : Set G.Point
  image_eq : image = Set.range (fun z : aFx G E =>
    E.gamma z.1.1 z.1.2)
  injective : Set.InjOn (fun z : aFx G E => E.gamma z.1.1 z.1.2) Set.univ
  vwF : ∃ U : Set G.Point, IsOpen U ∧ image = U
  map_continuous : Qp
    (fun z : aFx G E => E.gamma z.1.1 z.1.2)
  map_open : ∀ S : Set (aFx G E), IsOpen S →
    IsOpen ((fun z : aFx G E => E.gamma z.1.1 z.1.2) '' S)
  inverse : G.Point → G.Horizontal x × ℝ
  auh : ∀ q, q ∈ image → inverse q ∈ aFx G E
  vwG : ∀ q, q ∈ image →
    E.gamma (inverse q).1 (inverse q).2 = q
  inverse_left : ∀ z : aFx G E,
    inverse (E.gamma z.1.1 z.1.2) = z.1
  b6b : Qg inverse image
  oXD : Module.Basis (Fin n) ℝ (G.Horizontal x)
  vwH : Qf (gI n) (𝓡 n) ∞
    (fun q => (WithLp.equiv 2 (Fin n → ℝ)).symm
      (oXD.equivFun (inverse q).1)) image
  vwI : Qf (gI n) (𝓘(ℝ, ℝ)) ∞
    (fun q => (inverse q).2) image
  vwJ : ∀ z : aFx G E,
    ∃ H : alT G T (z.1.2 ^ 2) x E,
      ∃ hZ : z.1.1 ∈ H.carrier,
        Function.Bijective (H.eQt z.1.1 hZ)
  vwK : ∀ z : aFx G E,
    G.e9.rW (E.gamma z.1.1 z.1.2) = T - z.1.2 ^ 2
  vwL : ∀ z : aFx G E,
    ∃ H : alT G T (z.1.2 ^ 2) x E,
      z.1.1 ∈ H.carrier ∧
      ∃ p : zH G T 0 (z.1.2 ^ 2) x (E.gamma z.1.1 z.1.2),
        ajV p ∧
        E.action z.1.1 z.1.2 = ag5 G p ∧
        E.bmG z.1.1 z.1.2 =
          aQx G T 0 (z.1.2 ^ 2) x (E.gamma z.1.1 z.1.2)
def oXE
    (G : wN n X time I) : Prop :=
  ∀ (T : ℝ) (x : G.Point) (E : acB G T x),
    letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨G.e9.q8.toRiemannianMetric⟩
    Qf ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ)) ∞ (fun z => E.action z.1 z.2)
      (E.domain ∩ {z | 0 < z.2}) ∧
    ∀ (Z : G.Horizontal x) (s : ℝ) (hs : (Z, s) ∈ E.domain) (hpos : 0 < s),
      Qm (𝓘(ℝ, G.Horizontal x)) (𝓘(ℝ, ℝ))
        (fun V => E.action V s) Z ∧
      ∀ W : G.Horizontal x,
        ∃ h : (E.adZ Z s hs hpos).curve s = E.gamma Z s,
          mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓘(ℝ, ℝ))
              (fun V => E.action V s) Z W =
            G.e9.q8.inner (E.gamma Z s)
              (h ▸ (E.adZ Z s hs hpos).zP s)
              (E.differential Z s hs W)
structure gzv
    (G : wN n X time I) where
  family : ∀ (T : ℝ) (x : G.Point),
    G.e9.rW x = T →
    Nonempty (acB G T x)
  dRW : oXE G
  vwM : ∀ (T : ℝ) (x : G.Point)
    (E : acB G T x) (Z : G.Horizontal x) (s : ℝ)
    (hs : (Z, s) ∈ E.domain) (W : G.Horizontal x),
    (E.differential Z s hs W).val =
      dof G E.gamma s Z W
  vwN : ∀ (T : ℝ) (x : G.Point)
    (E : acB G T x) (Z : G.Horizontal x) (s : ℝ)
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s),
    b6c G (E.path Z s hs hpos) (E.jEE Z s hs hpos)
  ltJ : ∀ (T : ℝ) (x : G.Point)
    (E : acB G T x) (Z : G.Horizontal x) (s : ℝ)
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s),
    E.action Z s = ag5 G (E.path Z s hs hpos)
  gxn : ∀ (T : ℝ) (x : G.Point)
    (E : acB G T x) (Z : G.Horizontal x) (s : ℝ)
    (_hs : (Z, s) ∈ E.domain) (_hpos : 0 < s),
    E.bmG Z s = E.action Z s / (2 * s)
  vwO : ∀ (T : ℝ) (x : G.Point)
    (E : acB G T x) (Z : G.Horizontal x) (s : ℝ)
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s),
    ajV (E.path Z s hs hpos) →
      E.action Z s = aMx G T 0 (s ^ 2) x (E.gamma Z s)
  vwP : ∀ (T : ℝ) (x : G.Point)
    (E : acB G T x) (Z : G.Horizontal x) (s : ℝ)
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s),
    ajV (E.path Z s hs hpos) →
      E.bmG Z s =
        aQx G T 0 (s ^ 2) x (E.gamma Z s)
  vwQ : ∀ (T : ℝ) (x : G.Point)
    (E : acB G T x) (Z : G.Horizontal x) (s : ℝ),
    0 < s →
      ((Z, s) ∈ E.domain ↔
        ∃ y : G.Point,
          Nonempty (aIj G T (s ^ 2) x y Z))
  vwR : ∀ (T : ℝ) (x : G.Point)
    (E : acB G T x) (Z : G.Horizontal x) (s : ℝ)
    (_hpos : 0 < s) (y : G.Point)
    (P : aIj G T (s ^ 2) x y Z),
    Set.EqOn P.path.curve (fun τ => E.gamma Z (Real.sqrt τ)) (Set.Icc 0 (s ^ 2))
  stable : ∀ (T τ : ℝ) (x : G.Point)
    (_hbase : G.e9.rW x = T) (_hτ : 0 < τ)
    (E : acB G T x),
    (∃ Z, (Z, Real.sqrt τ) ∈ E.domain) →
    Nonempty (alT G T τ x E)
  vwS : ∀ (T : ℝ) (x : G.Point)
    (E : acB G T x),
      aFx G E = gzw
      (b1B G T x) (fPL G E)
  vwT : ∀ (T : ℝ) (x : G.Point)
    (E : acB G T x),
    Nonempty (ltI G T x E)
  vwU : ∀ (T τ₀ τ : ℝ) (x : G.Point)
    (E : acB G T x)
    (H₀ : alT G T τ₀ x E),
    0 < τ → τ < τ₀ → T - τ ∈ I.domain →
    ∀ Z, Z ∈ H₀.carrier →
      ∃ H : alT G T τ x E,
        Z ∈ H.carrier ∧ (Z, Real.sqrt τ) ∈ aFx G E
  vwV : ∀ (T : ℝ) (x : G.Point)
    (E : acB G T x) (Z : G.Horizontal x) (s : ℝ)
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s),
    ∀ r ∈ nU 0 (s ^ 2), ∀ W,
      aCy G (E.adZ Z s hs hpos)
        (E.c0O Z s hs hpos) r W = 0
  vwW : ∀ (T : ℝ) (x : G.Point)
    (E : acB G T x) (Z : G.Horizontal x) (s : ℝ)
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s),
    ∀ (W : G.Horizontal x), ∀ r ∈ nU 0 (s ^ 2), ∀ V,
      bAC G (E.adZ Z s hs hpos)
        (E.gzx Z s hs hpos W).1 r V = 0
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO}
noncomputable instance ae3U
    (G : wN n X time I) (x : G.Point) :
    Qv (G.Horizontal x) := borel (G.Horizontal x)
instance ae3V
    (G : wN n X time I) (x : G.Point) :
    Jc (G.Horizontal x) := ⟨rfl⟩
noncomputable def cIO
    (G : wN n X time I)
    {T τ : ℝ} {x : G.Point} {E : acB G T x}
    {H : alT G T τ x E}
    (Z : G.Horizontal x) (hZ : Z ∈ H.carrier) :
    G.Horizontal x →L[ℝ]
      Qb (𝓡 n) (H.ahe Z) :=
  (((G.slices (T - τ)).aoE (H.ahe Z)).symm :
      G.Horizontal (H.ahe Z).val →L[ℝ]
        Qb (𝓡 n) (H.ahe Z)).comp
    ((H.bPn Z hZ).symm ▸ H.eQt Z hZ)
noncomputable def eQ3
    (G : wN n X time I)
    {T τ : ℝ} {x : G.Point} {E : acB G T x}
    {H : alT G T τ x E}
    (bcm : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (_targetBasis : ∀ Z : G.Horizontal x, Z ∈ H.carrier →
      Module.Basis (Fin n) ℝ
        (Qb (𝓡 n) (H.ahe Z)))
    (Z : G.Horizontal x) (hZ : Z ∈ H.carrier) : ℝ :=
  Real.sqrt (max 0 (Matrix.det (fun i j : Fin n =>
    (G.slices (T - τ)).abN.inner (H.ahe Z)
      ((cIO G Z hZ) (bcm i))
      ((cIO G Z hZ) (bcm j)))))
noncomputable def o2k
    (G : wN n X time I)
    {T τ : ℝ} {x : G.Point} {E : acB G T x}
    {H : alT G T τ x E}
    (bcm : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (c1w : ∀ Z : G.Horizontal x, Z ∈ H.carrier →
      Module.Basis (Fin n) ℝ
        (Qb (𝓡 n) (H.ahe Z)))
    (Z : G.Horizontal x) (hZ : Z ∈ H.carrier) : ℝ :=
  |Matrix.det (LinearMap.toMatrix bcm (c1w Z hZ)
      (cIO G Z hZ).toLinearMap)|
noncomputable def eum
    (G : wN n X time I)
    {x : G.Point}
    (bcm : Module.Basis (Fin n) ℝ (G.Horizontal x)) :
    MeasureTheory.Measure (G.Horizontal x) :=
  MeasureTheory.Measure.map (bcm.equivFun).symm MeasureTheory.volume
structure cmE
    (G : wN n X time I)
    (T τ : ℝ) (x : G.Point) (E : acB G T x)
    (H : alT G T τ x E) where
  btp : MeasureTheory.Measure (G.Horizontal x)
  bcm : Module.Basis (Fin n) ℝ (G.Horizontal x)
  c1w : ∀ Z : G.Horizontal x, Z ∈ H.carrier →
    Module.Basis (Fin n) ℝ
      (Qb (𝓡 n) (H.ahe Z))
  fNA : ∀ i j,
    G.e9.q8.inner x (bcm i) (bcm j) =
      if i = j then 1 else 0
  o1u : ∀ Z hZ i j,
    (G.slices (T - τ)).abN.inner (H.ahe Z)
      (c1w Z hZ i) (c1w Z hZ j) =
      if i = j then 1 else 0
  idh :
    btp = eum G bcm
  fNy : MeasurableSet H.carrier
  o1v : Measurable
    (fun Z : H.carrier => H.ahe Z.val)
  idd : MeasurableSet (H.ahe '' H.carrier)
  jacobian : G.Horizontal x → ℝ
  gAB : ∀ Z hZ,
    jacobian Z = eQ3 G bcm c1w Z hZ
  o1w : ∀ Z hZ,
    jacobian Z = o2k G bcm c1w Z hZ
  lxt : ∀ Z, 0 ≤ jacobian Z
  idf : ∀ φ : (G.slices (T - τ)).Point → ℝ,
    Measurable φ →
    (MeasureTheory.IntegrableOn
      (fun Z => φ (H.ahe Z) * jacobian Z) H.carrier
        btp ↔
      MeasureTheory.IntegrableOn φ (H.ahe '' H.carrier)
        (m7 (G.slices (T - τ)).abN)) ∧
    (∫ Z in H.carrier, φ (H.ahe Z) * jacobian Z ∂btp) =
      (∫ q in H.ahe '' H.carrier, φ q
        ∂m7 (G.slices (T - τ)).abN)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} (G : wN n X time I) (T : ℝ)
noncomputable def ct8 (q : G.Point) : ℝ :=
  Real.sqrt (T - G.e9.rW q)
theorem vIN : Qp (ct8 G T) := by
  have ht : Qw (gI n) (𝓘(ℝ, ℝ)) ∞ G.e9.rW :=
    G.e9.bdJ
  exact Real.continuous_sqrt.comp (continuous_const.sub ht.continuous)
theorem oXR :
    Qf (gI n) (𝓘(ℝ, ℝ)) ∞ (ct8 G T)
      {q | G.e9.rW q < T} := by
  intro q hq
  have ht : Qw (gI n) (𝓘(ℝ, ℝ)) ∞ G.e9.rW :=
    G.e9.bdJ
  exact ((Real.contDiffAt_sqrt (ne_of_gt (sub_pos.mpr hq))).contMDiffAt.comp q
    ((contMDiff_const.sub ht).contMDiffAt)).contMDiffWithinAt
theorem jEQ {q : G.Point}
    (hq : G.e9.rW q ≤ T) :
    0 ≤ ct8 G T q ∧
      T - ct8 G T q ^ 2 = G.e9.rW q ∧
      T - ct8 G T q ^ 2 ∈ I.domain := by
  have heq : T - ct8 G T q ^ 2 = G.e9.rW q := by
    rw [ct8, Real.sq_sqrt (sub_nonneg.mpr hq), sub_sub_cancel]
  refine ⟨Real.sqrt_nonneg _, heq, ?_⟩
  rw [heq, ← G.e9.ct9]
  exact ⟨q, rfl⟩
theorem jEP {x : G.Point}
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) : ct8 G T (E.gamma Z s) = s := by
  rw [ct8, E.clock Z s hs, sub_sub_cancel,
    Real.sqrt_sq (E.cII hs).1]
theorem oXQ {x : G.Point}
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) {C : Set ℝ}
    (hC : C ∈ 𝓝[{r | 0 ≤ r ∧ T - r ^ 2 ∈ I.domain}] s) :
    ∃ O : Set G.Point, IsOpen O ∧ E.gamma Z s ∈ O ∧
      ∀ q ∈ O, G.e9.rW q < T ∧ ct8 G T q ∈ C := by
  have htime : G.e9.rW (E.gamma Z s) < T := by
    rw [E.clock Z s hs]
    exact sub_lt_self T (sq_pos_of_pos hpos)
  have vIO : Qw (gI n) (𝓘(ℝ, ℝ)) ∞ G.e9.rW :=
    G.e9.bdJ
  have hn : {q : G.Point | G.e9.rW q < T} ∈ 𝓝 (E.gamma Z s) :=
    (isOpen_lt vIO.continuous continuous_const).mem_nhds htime
  have hadm : ∀ᶠ q in 𝓝 (E.gamma Z s),
      ct8 G T q ∈ {r | 0 ≤ r ∧ T - r ^ 2 ∈ I.domain} := by
    filter_upwards [hn] with q hq
    exact ⟨(jEQ G T hq.le).1,
      (jEQ G T hq.le).2.2⟩
  have ht : Tendsto (ct8 G T) (𝓝 (E.gamma Z s))
      (𝓝[{r | 0 ≤ r ∧ T - r ^ 2 ∈ I.domain}] s) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hadm⟩
    have hcont : Tendsto (ct8 G T) (𝓝 (E.gamma Z s))
        (𝓝 (ct8 G T (E.gamma Z s))) :=
      (vIN G T).continuousAt
    rwa [jEP G T E hs] at hcont
  obtain ⟨O, b0w, hO, hpO⟩ := mem_nhds_iff.mp (inter_mem hn (ht hC))
  exact ⟨O, hO, hpO, fun _ hq => b0w hq⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point}
def cmv (p : zH G T τ₁ τ₂ x y) (b : ℝ)
    (hab : τ₁ < b) (hb : b ≤ τ₂) : zH G T τ₁ b x (p.curve b) :=
  { iij p τ₁ b le_rfl hab hb with
    a0H := p.a0H
    aTy := p.aTy }
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point}
def lwt (p : zH G T τ₁ τ₂ x y) (a : ℝ)
    (ha : τ₁ ≤ a) (hab : a < τ₂) : zH G T a τ₂ (p.curve a) y :=
  { iij p a τ₂ ha hab le_rfl with
    bhl := p.bhl
    aQy := p.aQy }
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ c : ℝ} {x y : G.Point}
theorem vGu (q : zH G T τ₁ τ₂ x y)
    (p : zH G T τ₁ c x (q.curve c)) (hc : c < τ₂) :
    Nonempty (cIR q p) := by
  obtain ⟨b, N, lift, hN, hqN, hlift, hrec, htime⟩ := cbj G (q.curve c)
  let z := (lift (q.curve c)).2.val
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((G.jN.wA b).isOpen.mem_nhds (lift (q.curve c)).2.property)
  let K := closedBall z (ε / 2)
  have hKsub : K ⊆ G.jN.wA b :=
    (closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hball
  let V := N ∩ (fun w => (lift w).2.val) ⁻¹' ball z (ε / 2)
  have aae : Qg (fun w => (lift w).2.val) N :=
    continuous_subtype_val.comp_continuousOn hlift.continuousOn.snd
  have hV : IsOpen V := aae.isOpen_inter_preimage hN isOpen_ball
  have hqV : q.curve c ∈ V := ⟨hqN, mem_ball_self (by linarith)⟩
  have hpV : p.curve c ∈ V := by rw [p.aQy]; exact hqV
  have nNB := (p.bqM c ⟨p.ad4.le, le_rfl⟩).preimage_mem_nhdsWithin
    (hV.mem_nhds hpV)
  obtain ⟨P, hP, hcP, hPV⟩ := mem_nhdsWithin.mp nNB
  have vIA : q.curve ⁻¹' V ∈ 𝓝 c :=
    (q.bqM.continuousAt (Icc_mem_nhds p.ad4 hc)).preimage_mem_nhds
      (hV.mem_nhds hqV)
  have iJ : P ∩ q.curve ⁻¹' V ∩ Ioo τ₁ τ₂ ∈ 𝓝 c :=
    inter_mem (inter_mem (hP.mem_nhds hcP) vIA) (Ioo_mem_nhds p.ad4 hc)
  obtain ⟨δ, hδ, bxD⟩ := Metric.mem_nhds_iff.mp iJ
  let r := δ / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have ko : Icc (c - r) (c + r) ⊆ P ∩ q.curve ⁻¹' V ∩ Ioo τ₁ τ₂ := by
    intro s hs
    apply bxD
    change dist s c < δ
    rw [Real.dist_eq, abs_lt]
    dsimp only [r] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hprefix : ∀ s ∈ Icc (c - r) c, p.curve s ∈ V := by
    intro s hs
    have hw := ko (show s ∈ Icc (c - r) (c + r) from ⟨hs.1, by linarith [hs.2]⟩)
    exact hPV ⟨hw.1.1, hw.2.1.le, hs.2⟩
  refine ⟨{
    index := b
    image := V
    lxA := hV
    lift := lift
    et9 := hlift.mono inter_subset_left
    fQI := fun w hw => hrec w hw.1
    ijN := fun w hw => htime w hw.1
    radius := r
    radius_pos := hr
    c1x := (ko (show c - r ∈ Icc (c - r) (c + r) from
      ⟨le_rfl, by linarith⟩)).2.1
    eQ4 := (ko (show c + r ∈ Icc (c - r) (c + r) from
      ⟨by linarith, le_rfl⟩)).2.2
    euo := K
    o1C := isCompact_closedBall _ _
    o1B := convex_closedBall _ _
    dnt := hKsub
    lxz := fun _ hw => ball_subset_closedBall hw.2
    fiG := hprefix
    d9j := fun _ hs => (ko hs).1.2 }⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.k6
theorem jGq {I : mO} {T b : ℝ}
    (hT : T ∈ I.domain) (hb : 0 ≤ b) (lB : T - b ^ 2 ∈ I.domain) :
    ∀ s ∈ Icc 0 b, T - s ^ 2 ∈ I.domain := by
  intro s hs
  have hsq : s ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hs.1 hb).mpr hs.2
  exact I.ordConnected.out lB hT ⟨by linarith, sub_le_self _ (sq_nonneg s)⟩
theorem lua {I : mO} {T s : ℝ}
    (hT : T ∈ I.domain) (hs : 0 < s) (lB : T - s ^ 2 ∈ I.domain) :
    ∃ b : ℝ, s ≤ b ∧ (∀ r ∈ Icc 0 b, T - r ^ 2 ∈ I.domain) ∧
      Icc 0 b ∈ 𝓝[{r | 0 ≤ r ∧ T - r ^ 2 ∈ I.domain}] s := by
  by_cases hnext : ∃ b : ℝ, 0 ≤ b ∧ T - b ^ 2 ∈ I.domain ∧ s < b
  · obtain ⟨b, hb, htime, hsb⟩ := hnext
    exact ⟨b, hsb.le, jGq hT hb htime,
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hs hsb)⟩
  · refine ⟨s, le_rfl, jGq hT hs.le lB, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨hr.1, le_of_not_gt (fun hsr => hnext ⟨r, hr.1, hr.2, hsr⟩)⟩
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem oYX (b : G.jN.index)
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b) {T s : ℝ} (hT : T ∈ I.domain) (hs : 0 < s)
    (lB : T - s ^ 2 = t₀.val) :
    ∃ a c : ℝ, 0 < a ∧ a < s ∧ s ≤ c ∧
      (∀ r ∈ Icc a c, T - r ^ 2 ∈ (G.jN.interval b).domain) ∧
      Icc a c ∈ 𝓝[{r | 0 ≤ r ∧ T - r ^ 2 ∈ I.domain}] s := by
  have aar : T - s ^ 2 ∈ I.domain :=
    lB ▸ (G.jN.cylinder b).adn t₀.property
  obtain ⟨m, hsm, htime, iJ⟩ := lua hT hs aar
  have hlocal := vB7 b t₀ x₀ lB htime
  obtain ⟨a, c, ha, has, hsc, _, hsub, hC⟩ := ija hs hsm hlocal
  exact ⟨a, c, ha, has, hsc, fun r hr => hsub hr, nhdsWithin_le_of_mem iJ hC⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point}
noncomputable def bI0 {p : zH G T τ₁ τ₂ x y}
    (R : agU G p) (s : ℝ) : ℝ :=
  2 * s ^ 2 * afA G.wC (R.curve s) +
    (1 / 2 : ℝ) * G.e9.q8.inner (R.curve s)
      (R.zP s) (R.zP s)
private theorem eQC {q r : G.Point} (h : q = r)
    (v w : G.Horizontal r) :
    G.e9.q8.inner q (h.symm ▸ v) (h.symm ▸ w) =
      G.e9.q8.inner r v w := by
  cases h
  rfl
theorem o1P
    {p : zH G T τ₁ τ₂ x y} (R : agU G p)
    {s : ℝ} (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    bI0 R s = a0I G p (s ^ 2) * (2 * s) := by
  have hpos : 0 < s := (Real.sqrt_nonneg τ₁).trans_lt hs.1
  have aak := R.agrees s ⟨hs.1.le, hs.2.le⟩
  unfold bI0 a0I aD5
  rw [R.doh s hs, eQC aak]
  rw [aak, Real.sqrt_sq hpos.le]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring
theorem lxJ (p : zH G T τ₁ τ₂ x y) :
    ag5 G p =
      ∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
        a0I G p (s ^ 2) * (2 * s) := by
  have hle := Real.sqrt_le_sqrt p.ad4.le
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := Real.sqrt τ₁) (b := Real.sqrt τ₂)
    (f := fun s : ℝ => s ^ 2) (f' := fun s => 2 * s)
    (g := a0I G p) (continuous_id.pow 2).continuousOn
    (fun s _ => by simpa using hasDerivAt_pow 2 s)
    (fun s hs => by
      rw [min_eq_left hle, max_eq_right hle] at hs
      exact mul_nonneg (by norm_num) ((Real.sqrt_nonneg τ₁).trans hs.1.le))
  simpa only [Real.sq_sqrt p.akW,
    Real.sq_sqrt (p.akW.trans p.ad4.le), Function.comp_def,
    ag5] using hsub.symm
theorem fPU
    {p : zH G T τ₁ τ₂ x y} (R : agU G p) :
    (∫ s in Real.sqrt τ₁..Real.sqrt τ₂, bI0 R s) =
      ag5 G p := by
  rw [lxJ p]
  exact intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_le_sqrt p.ad4.le)
    (fun _ hs => o1P R hs)
theorem oXY
    {p : zH G T τ₁ τ₂ x y} (R : agU G p) :
    Qz (bI0 R) MeasureTheory.volume
      (Real.sqrt τ₁) (Real.sqrt τ₂) := by
  have hle := Real.sqrt_le_sqrt p.ad4.le
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (a := Real.sqrt τ₁) (b := Real.sqrt τ₂)
    (f := fun s : ℝ => s ^ 2) (f' := fun s => 2 * s)
    (g := a0I G p) (continuous_id.pow 2).continuousOn
    (fun s _ => by simpa using hasDerivAt_pow 2 s)
    (fun s hs => by
      rw [min_eq_left hle, max_eq_right hle] at hs
      exact mul_nonneg (by norm_num) ((Real.sqrt_nonneg τ₁).trans hs.1.le))
  have adx : Qz
      (fun s => a0I G p (s ^ 2) * (2 * s))
      MeasureTheory.volume (Real.sqrt τ₁) (Real.sqrt τ₂) := by
    apply hiff.mpr
    simpa only [Real.sq_sqrt p.akW,
      Real.sq_sqrt (p.akW.trans p.ad4.le),
      a0I] using p.a7U
  apply adx.congr_uIoo
  intro s hs
  rw [Set.uIoo_of_le hle] at hs
  exact (o1P R hs).symm
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T b : ℝ} {x y : G.Point}
theorem vxQ (E : acB G T x)
    (p : zH G T 0 b x y) (hp : ajV p)
    {Z : G.Horizontal x} {s : ℝ} (hD : (Z, s) ∈ E.domain) (hs : 0 < s)
    (hpoint : E.gamma Z s = y) : ag5 G p ≤ E.action Z s := by
  subst y
  have hb : b = s ^ 2 := by linarith [p.bhl, E.clock Z s hD]
  subst b
  rw [E.bPp Z s hD hs]
  exact hp (E.path Z s hD hs)
theorem vxR (E : acB G T x)
    (p : zH G T 0 b x y)
    {Z : G.Horizontal x} {s : ℝ} (hD : (Z, s) ∈ E.domain) (hs : 0 < s)
    (hpoint : E.gamma Z s = y)
    (aak : EqOn p.curve (fun t => E.gamma Z (Real.sqrt t)) (Icc 0 b)) :
    ag5 G p = E.action Z s := by
  subst y
  have hb : b = s ^ 2 := by linarith [p.bhl, E.clock Z s hD]
  subst b
  rw [E.bPp Z s hD hs]
  apply et7 p (E.path Z s hD hs)
  intro t ht
  exact (aak (Ioo_subset_Icc_self ht)).trans (E.cH8 Z s hD hs t
    (Ioo_subset_Icc_self ht)).symm
theorem vxS (E : acB G T x)
    {Z : G.Horizontal x} {s : ℝ} (hD : (Z, s) ∈ E.domain) (hs : 0 < s)
    (hp : ajV (E.path Z s hD hs)) :
    azw G T 0 x (E.gamma Z s) = E.action Z s / (2 * s) := by
  unfold azw
  rw [E.clock Z s hD, sub_sub_cancel, ← E.fNx Z s hD hs hp,
    E.c0M Z s hD hs]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point}
theorem vxA (E : acB G T x)
    (H : alT G T τ x E) {Z : G.Horizontal x} (hZ : Z ∈ H.carrier)
    {P : Set (G.Horizontal x × ℝ)} (hP : IsOpen P) (hzP : (Z, Real.sqrt τ) ∈ P) :
    ∃ U : Set G.Point, IsOpen U ∧ H.av4 Z ∈ U ∧
      ∃ J : Set ℝ, IsOpen J ∧ Real.sqrt τ ∈ J ∧
        ∀ q ∈ U, G.e9.rW q = T - τ →
          ∀ s ∈ J, ∃ W ∈ H.carrier, (W, s) ∈ P ∧ H.av4 W = q := by
  obtain ⟨A, J, hA, hZA, hJ, hsJ, hAJ⟩ := mem_nhds_prod_iff'.mp (hP.mem_nhds hzP)
  obtain ⟨U0, V0, inv, hU0, _, vxB, _, vxC, _, _, hopen, _⟩ :=
    H.ihT Z hZ
  have himage : IsOpen (H.ahe '' (A ∩ U0)) :=
    hopen _ (hA.inter hU0) inter_subset_right
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp himage
  have hcenter : H.ahe Z ∈ H.ahe '' (A ∩ U0) :=
    ⟨Z, ⟨hZA, vxB⟩, rfl⟩
  rw [← hUeq] at hcenter
  have hZU : H.av4 Z ∈ U := by
    simpa only [mem_preimage, H.bPn Z hZ] using hcenter
  refine ⟨U, hU, hZU, J, hJ, hsJ, ?_⟩
  intro q hq htime s hs
  let qs : (G.slices (T - τ)).Point := ⟨q, htime⟩
  have hqs : qs ∈ H.ahe '' (A ∩ U0) := by
    rw [← hUeq]
    exact hq
  obtain ⟨W, hW, aTi⟩ := hqs
  have fgK := vxC hW.2
  refine ⟨W, fgK, hAJ ⟨hW.1, hs⟩, ?_⟩
  exact (H.bPn W fgK).symm.trans
    (congrArg Subtype.val aTi)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO}
noncomputable def aEb (G : wN n X time I)
    (γ : ℝ → G.Point) (s : ℝ) : G.Horizontal (γ s) :=
  G.e9.aou (γ s)
    (mfderiv (𝓘(ℝ, ℝ)) (gI n) γ s (1 : ℝ))
noncomputable def bcs (G : wN n X time I)
    (γ : ℝ → G.Point) (J : Set ℝ) (s : ℝ) : G.Horizontal (γ s) :=
  G.e9.aou (γ s)
    (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ))
variable {G : wN n X time I} {γ β : ℝ → G.Point} {J : Set ℝ}
theorem lvz (hJ : UniqueDiffOn ℝ J)
    (hγ : Qf (𝓘(ℝ, ℝ)) (gI n) ∞ γ J) :
    Qf (𝓘(ℝ, ℝ)) ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.Horizontal) (γ s) (bcs G γ J s)) J := by
  have aks := hγ.gzW hJ (1 : ℝ) (k := ∞) (by simp)
  have r8 : Qw (gI n).tangent
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : Qt (gI n) G.Point =>
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := G.Horizontal) v.proj (G.e9.aou v.proj v.2)) :=
    G.e9.b5W
  exact r8.comp_contMDiffOn aks
theorem iiy {T s : ℝ}
    (hγ : Qm (𝓘(ℝ, ℝ)) (gI n) γ s)
    (lB : (fun r => G.e9.rW (γ r)) =ᶠ[𝓝 s] fun r => T - r) :
    mfderiv (𝓘(ℝ, ℝ)) (gI n) γ s (1 : ℝ) =
      -G.e9.ajt (γ s) + (aEb G γ s).val := by
  have ht : Qw (gI n) 𝓘(ℝ) ∞ G.e9.rW :=
    G.e9.bdJ
  have hd := ((ht.mdifferentiable (by simp) (γ s)).hasMFDerivAt.comp s
    hγ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  have hc : Qn (fun r => G.e9.rW (γ r)) (-1) s := by
    simpa only [zero_sub] using
      ((hasDerivAt_const s T).sub (hasDerivAt_id s)).congr_of_eventuallyEq lB
  have hv : (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW (γ s)
      (mfderiv (𝓘(ℝ, ℝ)) (gI n) γ s (1 : ℝ))) = -1 := hd.unique hc
  unfold aEb
  rw [G.e9.cRj]
  change _ = -G.e9.ajt (γ s) +
    (mfderiv (𝓘(ℝ, ℝ)) (gI n) γ s (1 : ℝ) -
      (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW (γ s)
        (mfderiv (𝓘(ℝ, ℝ)) (gI n) γ s (1 : ℝ))) •
          G.e9.ajt (γ s))
  rw [hv, neg_smul, one_smul, sub_neg_eq_add]
  abel
theorem d86 {s : ℝ} (h : γ =ᶠ[𝓝 s] β) :
    aD5 G γ (aEb G γ) s =
      aD5 G β (aEb G β) s := by
  have hd := h.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := gI n)
  unfold aD5 aEb
  rw [hd, h.eq_of_nhds]
end PoincareMT.k6
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
open Set
universe u
namespace PoincareMT.je
variable {g₀ : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem pEy
    (E : amG g₀ K P slice metric T) {x : (slice T).carrier}
    (hfree : ∀ i, Disjoint (connectedComponent x) (E.caps i).carrier) :
    connectedComponent x ⊆ interior E.at5 := by
  let : LocallyConnectedSpace (slice T).carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) (slice T).carrier
  apply isOpen_connectedComponent.subset_interior_iff.2
  intro y hy
  have hcover : y ∈ E.at5 ∪ (⋃ i, (E.caps i).carrier) := by
    rw [E.b13]
    exact mem_univ y
  apply hcover.resolve_right
  intro hcap
  obtain ⟨i, hi⟩ := mem_iUnion.1 hcap
  exact Set.disjoint_left.1 (hfree i) hy hi
end PoincareMT.je
end
