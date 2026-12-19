/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright 2026 The DifferentialGeometry contributors -/
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Conformal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Algebra.Star.Module
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import PoincareCore.Part046
import PoincareCore.Part048
import PoincareCore.Part047
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => HasCompactSupport
local notation:max "Qe" => ContMDiffOn
local notation:max "Qf" => ChartedSpace
local notation:max "Qg" => ContDiff
local notation:max "Qh" => IsManifold
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => HasDerivWithinAt
local notation:max "Qk" => OpenPartialHomeomorph
local notation:max "Ql" => IsCompact
local notation:max "Qm" => ContMDiffAt
local notation:max "Qn" => NormedAddCommGroup
local notation:max "Qo" => Continuous
local notation:max "Qp" => MDifferentiableAt
local notation:max "Qq" => ContDiffOn
local notation:max "Qr" => HasDerivAt
local notation:max "Qs" => TendstoUniformlyOn
local notation:max "Qt" => MeasurableSpace
local notation:max "Qu" => ConnectedSpace
local notation:max "Qv" => ContMDiff
local notation:max "Qw" => CompleteSpace
local notation:max "Qx" => NormedSpace
local notation:max "Qy" => MetricSpace
local notation:max "Qz" => HasFDerivAt
local notation:max "Ja" => AddCircle
local notation:max "Jb" => LipschitzWith
local notation:max "Jc" => LocallyConnectedSpace
local notation:max "Jd" => DifferentiableAt
local notation:max "Je" => BorelSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
open scoped BigOperators
universe u v
namespace Poincare.Topology
attribute [local instance 2000] Submodule.Quotient.module
variable {X : Type u} {Y : Type v} [Qc X] [Qc Y]
def nJN (e : X ≃ₜ Y) (n : Nat) :
    C(anC n, X) ≃ C(anC n, Y) where
  toFun s := (e : C(X, Y)).comp s
  invFun s := (e.symm : C(Y, X)).comp s
  left_inv s := by ext z; exact e.symm_apply_apply (s z)
  right_inv s := by ext z; exact e.apply_symm_apply (s z)
def nJO : ULift.{u} Int ≃ₗ[Int] ULift.{v} Int :=
  ULift.moduleEquiv.trans ULift.moduleEquiv.symm
def cjX (e : X ≃ₜ Y) (n : Nat) :
    (zY X).X n ≃ₗ[Int] (zY Y).X n :=
  (aCU X n).trans
    ((Finsupp.lcongr (nJN e n)
      nJO).trans (aCU Y n).symm)
@[simp]
theorem slg (e : X ≃ₜ Y) {n : Nat}
    (s : C(anC n, X)) (a : ULift.{u} Int) :
    cjX e n (ako s a) =
      ako ((e : C(X, Y)).comp s) (ULift.up a.down) := by
  apply (aCU Y n).injective
  change aCU Y n ((aCU Y n).symm
      (Finsupp.lcongr (nJN e n)
        nJO
          (aCU X n (ako s a)))) = _
  rw [LinearEquiv.apply_symm_apply, b7J,
    Finsupp.lcongr_single, b7J]
  rfl
theorem slh (e : X ≃ₜ Y) (n : Nat)
    (c : (zY X).X n) (s : C(anC n, Y)) :
    aCU Y n (cjX e n c) s =
      ULift.up ((aCU X n c
        ((e.symm : C(Y, X)).comp s)).down) := by
  simp [cjX, Finsupp.lcongr_apply_apply,
    nJN, nJO]
theorem aeSq (e : X ≃ₜ Y) (n : Nat)
    (c : (zY X).X (n + 1)) :
    cjX e n ((zY X).d (n + 1) n c) =
      (zY Y).d (n + 1) n (cjX e (n + 1) c) := by
  have hgen (s : C(anC (n + 1), X)) (a : ULift.{u} Int) :
      cjX e n
          ((zY X).d (n + 1) n (ako s a)) =
        (zY Y).d (n + 1) n
          (cjX e (n + 1) (ako s a)) := by
    have hx := congrArg (fun f => f.hom a) (dLM s)
    have hy := congrArg (fun f => f.hom (ULift.up a.down))
      (dLM ((e : C(X, Y)).comp s))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
      LinearMap.sum_apply, ModuleCat.hom_zsmul] at hx hy
    rw [hx, slg, hy]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change cjX e n
        (((-1 : Int) ^ i.val) • ako (s.comp (bN2 n i)) a) =
      ((-1 : Int) ^ i.val) • ako
        (((e : C(X, Y)).comp s).comp (bN2 n i)) (ULift.up a.down)
    rw [map_zsmul, slg]
    rfl
  rw [cFP (n + 1) c]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  exact hgen s _
theorem slj (e : X ≃ₜ Y) (i j : Nat)
    (c : (zY X).X i) :
    cjX e j ((zY X).d i j c) =
      (zY Y).d i j (cjX e i c) := by
  by_cases h : j + 1 = i
  · subst i
    exact aeSq e j c
  · rw [(zY X).shape i j h, (zY Y).shape i j h]
    simp
theorem slk (e : X ≃ₜ Y)
    (A : Set X) (B : Set Y) (h : ∀ x, x ∈ A ↔ e x ∈ B) (n : Nat)
    (c : (zY X).X n) :
    cjX e n c ∈
        LinearMap.range ((ahU B).f n).hom ↔
      c ∈ LinearMap.range ((ahU A).f n).hom := by
  rw [cd0, cd0]
  constructor
  · intro hc s hs x hx
    obtain ⟨z, rfl⟩ := hx
    apply (h (s z)).mpr
    apply hc ((e : C(X, Y)).comp s) ?_ ⟨z, rfl⟩
    rw [Finsupp.mem_support_iff, slh]
    have he : (e.symm : C(Y, X)).comp ((e : C(X, Y)).comp s) = s := by
      ext z
      exact e.symm_apply_apply (s z)
    rw [he]
    intro hz
    apply Finsupp.mem_support_iff.mp hs
    apply ULift.ext
    exact congrArg (fun z : ULift.{v} Int => z.down) hz
  · intro hc s hs y hy
    obtain ⟨z, rfl⟩ := hy
    have hm : ((e.symm : C(Y, X)).comp s) ∈ (aCU X n c).support := by
      rw [Finsupp.mem_support_iff]
      intro hz
      rw [Finsupp.mem_support_iff, slh, hz] at hs
      exact hs rfl
    have hx := (h (e.symm (s z))).mp (hc _ hm ⟨z, rfl⟩)
    simpa only [e.apply_symm_apply] using hx
theorem aeSr (e : X ≃ₜ Y)
    (A : Set X) (B : Set Y) (h : ∀ x, x ∈ A ↔ e x ∈ B) (n : Nat) :
    (LinearMap.range ((ahU A).f n).hom).map
        (cjX e n).toLinearMap =
      LinearMap.range ((ahU B).f n).hom := by
  ext c
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (slk e A B h n a).mpr ha
  · intro hc
    obtain ⟨a, rfl⟩ := (cjX e n).surjective c
    exact ⟨a, (slk e A B h n a).mp hc, rfl⟩
def g5l (A : Set X) (n : Nat) :
    (ahz A).X n ≃ₗ[Int]
      ((zY X).X n ⧸ LinearMap.range ((ahU A).f n).hom) :=
  (((agk A).f n).hom.quotKerEquivOfSurjective
    (cdX (ahU A) n)).symm.trans
      (Submodule.quotEquivOfEq
        (LinearMap.ker ((agk A).f n).hom)
        (LinearMap.range ((ahU A).f n).hom) (by
          apply Submodule.ext
          intro c
          exact cdW (ahU A) n c))
@[simp]
theorem afLb (A : Set X) (n : Nat)
    (c : (zY X).X n) :
    g5l A n ((agk A).f n c) =
      (LinearMap.range ((ahU A).f n).hom).mkQ c := by
  simp [g5l]
def gj7 (e : X ≃ₜ Y)
    (A : Set X) (B : Set Y) (h : ∀ x, x ∈ A ↔ e x ∈ B) (n : Nat) :
    (ahz A).X n ≃ₗ[Int] (ahz B).X n :=
  (g5l A n).trans
    ((Submodule.Quotient.equiv _ _ (cjX e n)
      (aeSr e A B h n)).trans
        (g5l B n).symm)
@[simp]
theorem kEJ (e : X ≃ₜ Y)
    (A : Set X) (B : Set Y) (h : ∀ x, x ∈ A ↔ e x ∈ B) (n : Nat)
    (c : (zY X).X n) :
    gj7 e A B h n ((agk A).f n c) =
      (agk B).f n (cjX e n c) := by
  apply (g5l B n).injective
  simp [gj7]
theorem aeSs (e : X ≃ₜ Y)
    (A : Set X) (B : Set Y) (h : ∀ x, x ∈ A ↔ e x ∈ B) (i j : Nat)
    (c : (ahz A).X i) :
    gj7 e A B h j ((ahz A).d i j c) =
      (ahz B).d i j (gj7 e A B h i c) := by
  obtain ⟨a, rfl⟩ := cdX (ahU A) i c
  have hA := congrArg (fun f => f a) ((agk A).comm i j)
  have hB := congrArg (fun f => f (cjX e i a))
    ((agk B).comm i j)
  change (ahz A).d i j ((agk A).f i a) =
    (agk A).f j ((zY X).d i j a) at hA
  change (ahz B).d i j ((agk B).f i
      (cjX e i a)) =
    (agk B).f j ((zY Y).d i j
      (cjX e i a)) at hB
  rw [hA, kEJ,
    kEJ, hB, slj]
theorem aeSt (e : X ≃ₜ Y)
    {A A' : Set X} {B B' : Set Y}
    (h : ∀ x, x ∈ A ↔ e x ∈ B) (h' : ∀ x, x ∈ A' ↔ e x ∈ B')
    (hA : A ⊆ A') (hB : B ⊆ B') (n : Nat) (c : (ahz A).X n) :
    (aAK hB).f n (gj7 e A B h n c) =
      gj7 e A' B' h' n ((aAK hA).f n c) := by
  obtain ⟨a, rfl⟩ := cdX (ahU A) n c
  have hPA := congrArg (fun f => f.f n a) (bnO hA)
  have hPB := congrArg (fun f => f.f n (cjX e n a))
    (bnO hB)
  change (aAK hA).f n ((agk A).f n a) =
    (agk A').f n a at hPA
  change (aAK hB).f n ((agk B).f n
      (cjX e n a)) =
    (agk B').f n (cjX e n a) at hPB
  rw [kEJ, hPB, hPA,
    kEJ]
end Poincare.Topology
end
end
section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
universe u
namespace Poincare.Topology
noncomputable section
attribute [local instance 2000] Submodule.Quotient.module
attribute [local instance 2000] Submodule.module
variable {X : Type u} [Qc X]
private def nKL
    {S T U S' T' U' : ModuleCat.{u} Int}
    (eS : S ≅ S') (eT : T ≅ T') (eU : U ≅ U')
    (F : S' →ₗ[Int] (T' →ₗ[Int] U')) : S →ₗ[Int] (T →ₗ[Int] U) := by
  let G : S →+ (T →ₗ[Int] U) :=
    { toFun := fun z => eU.inv.hom.comp ((F (eS.hom z)).comp eT.hom.hom)
      map_zero' := by
        ext phi
        change eU.inv (F (eS.hom 0) (eT.hom phi)) = 0
        rw [map_zero, F.map_zero, LinearMap.zero_apply, map_zero]
      map_add' := by
        intro z w
        apply LinearMap.ext
        intro phi
        change eU.inv (F (eS.hom (z + w)) (eT.hom phi)) =
          eU.inv (F (eS.hom z) (eT.hom phi)) + eU.inv (F (eS.hom w) (eT.hom phi))
        rw [map_add, F.map_add, LinearMap.add_apply, map_add] }
  exact
    { toFun := G
      map_add' := G.map_add
      map_smul' := fun a z => by
        convert! map_zsmul G a z
        ext
        apply int_smul_eq_zsmul }
private theorem nKM (A : Set X) (z : LinearMap.ker
    ((ahz A).sc' 4 3 2).g.hom)
    (phi : LinearMap.ker ((azc A).sc' 0 1 2).g.hom) :
    (zY X).d 2 1 (aDe A 2 1 z.val phi.val) = 0 := by
  have hz : (ahz A).d 3 2 z.val = 0 := z.property
  have hp : (azc A).d 1 2 phi.val = 0 := phi.property
  have hb := kEX A
    (c := (z.val : (ahz A).X 3))
    (phi := (phi.val : (azc A).X 1))
  simpa only [Nat.reduceAdd] using hb ▸ (by rw [hz, hp]; simp)
private theorem aeUr (A : Set X)
    (a : ((ahz A).sc' 4 3 2).X₁)
    (phi : LinearMap.ker ((azc A).sc' 0 1 2).g.hom) :
    aDe A 2 1 (((ahz A).sc' 4 3 2).f a) phi.val ∈
      LinearMap.range (((zY X).sc' 3 2 1).f).hom := by
  have hp : (azc A).d 1 2 phi.val = 0 := phi.property
  refine ⟨-aDe A 3 1 a phi.val, ?_⟩
  change (zY X).d 3 2 (-aDe A 3 1 a phi.val) =
    aDe A 2 1 ((ahz A).d 4 3 a) phi.val
  have hb := aeTu A
    (c := (a : (ahz A).X 4))
    (phi := (phi.val : (azc A).X 1))
  rw [map_neg]
  rw [hp] at hb
  simpa only [map_zero, zero_sub, neg_neg] using congrArg Neg.neg hb
private theorem aeUs (A : Set X)
    (z : LinearMap.ker ((ahz A).sc' 4 3 2).g.hom)
    (b : ((azc A).sc' 0 1 2).X₁) :
    aDe A 2 1 z.val (((azc A).sc' 0 1 2).f b) ∈
      LinearMap.range (((zY X).sc' 3 2 1).f).hom := by
  have hz : (ahz A).d 3 2 z.val = 0 := z.property
  refine ⟨-aDe A 3 0 z.val b, ?_⟩
  change (zY X).d 3 2 (-aDe A 3 0 z.val b) =
    aDe A 2 1 z.val ((azc A).d 0 1 b)
  have hb := aeTs A
    (c := (z.val : (ahz A).X 3))
    (phi := (b : (azc A).X 0))
  rw [map_neg]
  rw [hz] at hb
  simpa only [map_zero, LinearMap.zero_apply, zero_sub, neg_neg] using congrArg Neg.neg hb
def nKN (A : Set X) :
    ((ahz A).sc' 4 3 2).homology →ₗ[Int]
      (((azc A).sc' 0 1 2).homology →ₗ[Int]
        ((zY X).sc' 3 2 1).homology) :=
  kE6 ((ahz A).sc' 4 3 2)
    ((azc A).sc' 0 1 2) ((zY X).sc' 3 2 1)
    (aDe A 2 1) (nKM A) (aeUr A) (aeUs A)
theorem aeUt (A : Set X)
    (z : LinearMap.ker ((ahz A).sc' 4 3 2).g.hom)
    (phi : LinearMap.ker ((azc A).sc' 0 1 2).g.hom) :
    nKN A
      (a8x ((ahz A).sc' 4 3 2) z)
      (a8x ((azc A).sc' 0 1 2) phi) =
    a8x ((zY X).sc' 3 2 1)
      ⟨aDe A 2 1 z.val phi.val, nKM A z phi⟩ :=
  nKO _ _ _ _ _ _ _ z phi
def djn (A : Set X) :
    a2o A 3 →ₗ[Int]
      (emh A 1 →ₗ[Int] ayQ X 2) :=
  nKL
    ((ahz A).homologyIsoSc' 4 3 2 (by simp) (by simp))
    ((azc A).homologyIsoSc' 0 1 2 (by simp) (by simp))
    ((zY X).homologyIsoSc' 3 2 1 (by simp) (by simp))
    (nKN A)
private theorem nKP (A : Set X) (z : LinearMap.ker
    ((ahz A).sc' 4 3 2).g.hom)
    (phi : LinearMap.ker ((azc A).sc' 1 2 3).g.hom) :
    (zY X).d 1 0 (aDe A 1 2 z.val phi.val) = 0 := by
  have hz : (ahz A).d 3 2 z.val = 0 := z.property
  have hp : (azc A).d 2 3 phi.val = 0 := phi.property
  have hb := kEY A
    (c := (z.val : (ahz A).X 3))
    (phi := (phi.val : (azc A).X 2))
  simpa only [Nat.reduceAdd] using hb ▸ (by rw [hz, hp]; simp)
private theorem aeUu (A : Set X)
    (a : ((ahz A).sc' 4 3 2).X₁)
    (phi : LinearMap.ker ((azc A).sc' 1 2 3).g.hom) :
    aDe A 1 2 (((ahz A).sc' 4 3 2).f a) phi.val ∈
      LinearMap.range (((zY X).sc' 2 1 0).f).hom := by
  have hp : (azc A).d 2 3 phi.val = 0 := phi.property
  refine ⟨aDe A 2 2 a phi.val, ?_⟩
  change (zY X).d 2 1 (aDe A 2 2 a phi.val) =
    aDe A 1 2 ((ahz A).d 4 3 a) phi.val
  have hb := aeTw A
    (c := (a : (ahz A).X 4))
    (phi := (phi.val : (azc A).X 2))
  rw [hp] at hb
  simpa only [map_zero, sub_zero] using hb
private theorem aeUv (A : Set X)
    (z : LinearMap.ker ((ahz A).sc' 4 3 2).g.hom)
    (b : ((azc A).sc' 1 2 3).X₁) :
    aDe A 1 2 z.val (((azc A).sc' 1 2 3).f b) ∈
      LinearMap.range (((zY X).sc' 2 1 0).f).hom := by
  have hz : (ahz A).d 3 2 z.val = 0 := z.property
  refine ⟨aDe A 2 1 z.val b, ?_⟩
  change (zY X).d 2 1 (aDe A 2 1 z.val b) =
    aDe A 1 2 z.val ((azc A).d 1 2 b)
  have hb := kEX A
    (c := (z.val : (ahz A).X 3))
    (phi := (b : (azc A).X 1))
  rw [hz] at hb
  simpa only [map_zero, LinearMap.zero_apply, sub_zero] using hb
def nKQ (A : Set X) :
    ((ahz A).sc' 4 3 2).homology →ₗ[Int]
      (((azc A).sc' 1 2 3).homology →ₗ[Int]
        ((zY X).sc' 2 1 0).homology) :=
  kE6 ((ahz A).sc' 4 3 2)
    ((azc A).sc' 1 2 3) ((zY X).sc' 2 1 0)
    (aDe A 1 2) (nKP A) (aeUu A) (aeUv A)
theorem aeUw (A : Set X)
    (z : LinearMap.ker ((ahz A).sc' 4 3 2).g.hom)
    (phi : LinearMap.ker ((azc A).sc' 1 2 3).g.hom) :
    nKQ A
      (a8x ((ahz A).sc' 4 3 2) z)
      (a8x ((azc A).sc' 1 2 3) phi) =
    a8x ((zY X).sc' 2 1 0)
      ⟨aDe A 1 2 z.val phi.val, nKP A z phi⟩ :=
  nKO _ _ _ _ _ _ _ z phi
def cqC (A : Set X) :
    a2o A 3 →ₗ[Int]
      (emh A 2 →ₗ[Int] ayQ X 1) :=
  nKL
    ((ahz A).homologyIsoSc' 4 3 2 (by simp) (by simp))
    ((azc A).homologyIsoSc' 1 2 3 (by simp) (by simp))
    ((zY X).homologyIsoSc' 2 1 0 (by simp) (by simp))
    (nKQ A)
private theorem nKR (A : Set X) (z : LinearMap.ker
    ((ahz A).sc' 4 3 2).g.hom)
    (phi : LinearMap.ker ((azc A).sc' 2 3 4).g.hom) :
    (zY X).d 0 0 (aDe A 0 3 z.val phi.val) = 0 := by
  rw [(zY X).shape 0 0 (by simp)]
  simp
private theorem aeUx (A : Set X)
    (a : ((ahz A).sc' 4 3 2).X₁)
    (phi : LinearMap.ker ((azc A).sc' 2 3 4).g.hom) :
    aDe A 0 3 (((ahz A).sc' 4 3 2).f a) phi.val ∈
      LinearMap.range (((zY X).sc' 1 0 0).f).hom := by
  have hp : (azc A).d 3 4 phi.val = 0 := phi.property
  refine ⟨-aDe A 1 3 a phi.val, ?_⟩
  change (zY X).d 1 0 (-aDe A 1 3 a phi.val) =
    aDe A 0 3 ((ahz A).d 4 3 a) phi.val
  have hb := aeTy A
    (c := (a : (ahz A).X 4))
    (phi := (phi.val : (azc A).X 3))
  rw [map_neg]
  rw [hp] at hb
  simpa only [map_zero, zero_sub, neg_neg] using congrArg Neg.neg hb
private theorem aeUy (A : Set X)
    (z : LinearMap.ker ((ahz A).sc' 4 3 2).g.hom)
    (b : ((azc A).sc' 2 3 4).X₁) :
    aDe A 0 3 z.val (((azc A).sc' 2 3 4).f b) ∈
      LinearMap.range (((zY X).sc' 1 0 0).f).hom := by
  have hz : (ahz A).d 3 2 z.val = 0 := z.property
  refine ⟨-aDe A 1 2 z.val b, ?_⟩
  change (zY X).d 1 0 (-aDe A 1 2 z.val b) =
    aDe A 0 3 z.val ((azc A).d 2 3 b)
  have hb := kEY A
    (c := (z.val : (ahz A).X 3))
    (phi := (b : (azc A).X 2))
  rw [map_neg]
  rw [hz] at hb
  simpa only [map_zero, LinearMap.zero_apply, zero_sub, neg_neg] using congrArg Neg.neg hb
def nKS (A : Set X) :
    ((ahz A).sc' 4 3 2).homology →ₗ[Int]
      (((azc A).sc' 2 3 4).homology →ₗ[Int]
        ((zY X).sc' 1 0 0).homology) :=
  kE6 ((ahz A).sc' 4 3 2)
    ((azc A).sc' 2 3 4) ((zY X).sc' 1 0 0)
    (aDe A 0 3) (nKR A) (aeUx A) (aeUy A)
theorem aeUz (A : Set X)
    (z : LinearMap.ker ((ahz A).sc' 4 3 2).g.hom)
    (phi : LinearMap.ker ((azc A).sc' 2 3 4).g.hom) :
    nKS A
      (a8x ((ahz A).sc' 4 3 2) z)
      (a8x ((azc A).sc' 2 3 4) phi) =
    a8x ((zY X).sc' 1 0 0)
      ⟨aDe A 0 3 z.val phi.val, nKR A z phi⟩ :=
  nKO _ _ _ _ _ _ _ z phi
def cxQ (A : Set X) :
    a2o A 3 →ₗ[Int]
      (emh A 3 →ₗ[Int] ayQ X 0) :=
  nKL
    ((ahz A).homologyIsoSc' 4 3 2 (by simp) (by simp))
    ((azc A).homologyIsoSc' 2 3 4 (by simp) (by simp))
    ((zY X).homologyIsoSc' 1 0 0 (by simp) (by simp))
    (nKS A)
theorem aeUA (A : Set X)
    (z : a2o A 3) (phi : emh A 1) :
    djn A z phi =
      ((zY X).homologyIsoSc' 3 2 1 (by simp) (by simp)).inv
        (nKN A
          (((ahz A).homologyIsoSc' 4 3 2 (by simp) (by simp)).hom z)
          (((azc A).homologyIsoSc' 0 1 2 (by simp) (by simp)).hom phi)) := rfl
theorem aeUB (A : Set X)
    (z : a2o A 3) (phi : emh A 2) :
    cqC A z phi =
      ((zY X).homologyIsoSc' 2 1 0 (by simp) (by simp)).inv
        (nKQ A
          (((ahz A).homologyIsoSc' 4 3 2 (by simp) (by simp)).hom z)
          (((azc A).homologyIsoSc' 1 2 3 (by simp) (by simp)).hom phi)) := rfl
theorem aeUC (A : Set X)
    (z : a2o A 3) (phi : emh A 3) :
    cxQ A z phi =
      ((zY X).homologyIsoSc' 1 0 0 (by simp) (by simp)).inv
        (nKS A
          (((ahz A).homologyIsoSc' 4 3 2 (by simp) (by simp)).hom z)
          (((azc A).homologyIsoSc' 2 3 4 (by simp) (by simp)).hom phi)) := rfl
theorem jdt (A : Set X)
    (z : LinearMap.ker ((ahz A).sc' 4 3 2).g.hom)
    (phi : LinearMap.ker ((azc A).sc' 0 1 2).g.hom) :
    let eS := (ahz A).homologyIsoSc' 4 3 2 (by simp) (by simp)
    let eT := (azc A).homologyIsoSc' 0 1 2 (by simp) (by simp)
    let eU := (zY X).homologyIsoSc' 3 2 1 (by simp) (by simp)
    djn A
      (eS.inv (a8x ((ahz A).sc' 4 3 2) z))
      (eT.inv (a8x ((azc A).sc' 0 1 2) phi)) =
    eU.inv (a8x ((zY X).sc' 3 2 1)
      ⟨aDe A 2 1 z.val phi.val, nKM A z phi⟩) := by
  dsimp only
  rw [aeUA, Iso.inv_hom_id_apply,
    Iso.inv_hom_id_apply, aeUt]
theorem g5w (A : Set X)
    (z : LinearMap.ker ((ahz A).sc' 4 3 2).g.hom)
    (phi : LinearMap.ker ((azc A).sc' 1 2 3).g.hom) :
    let eS := (ahz A).homologyIsoSc' 4 3 2 (by simp) (by simp)
    let eT := (azc A).homologyIsoSc' 1 2 3 (by simp) (by simp)
    let eU := (zY X).homologyIsoSc' 2 1 0 (by simp) (by simp)
    cqC A
      (eS.inv (a8x ((ahz A).sc' 4 3 2) z))
      (eT.inv (a8x ((azc A).sc' 1 2 3) phi)) =
    eU.inv (a8x ((zY X).sc' 2 1 0)
      ⟨aDe A 1 2 z.val phi.val, nKP A z phi⟩) := by
  dsimp only
  rw [aeUB, Iso.inv_hom_id_apply,
    Iso.inv_hom_id_apply, aeUw]
theorem g5x (A : Set X)
    (z : LinearMap.ker ((ahz A).sc' 4 3 2).g.hom)
    (phi : LinearMap.ker ((azc A).sc' 2 3 4).g.hom) :
    let eS := (ahz A).homologyIsoSc' 4 3 2 (by simp) (by simp)
    let eT := (azc A).homologyIsoSc' 2 3 4 (by simp) (by simp)
    let eU := (zY X).homologyIsoSc' 1 0 0 (by simp) (by simp)
    cxQ A
      (eS.inv (a8x ((ahz A).sc' 4 3 2) z))
      (eT.inv (a8x ((azc A).sc' 2 3 4) phi)) =
    eU.inv (a8x ((zY X).sc' 1 0 0)
      ⟨aDe A 0 3 z.val phi.val, nKR A z phi⟩) := by
  dsimp only
  rw [aeUC, Iso.inv_hom_id_apply,
    Iso.inv_hom_id_apply, aeUz]
end
end Poincare.Topology
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u
namespace Poincare.Topology
variable {X : Type u} [Qc X]
def eE7 (A B : Set X) (h : A ⊆ B) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.mk (bbD A B) (aAK h)
    (by
      apply (cancel_epi
        (agk ((Subtype.val : B → X) ⁻¹' A))).mp
      rw [← Category.assoc, bRv, Category.assoc,
        bnO,
        cokernel.condition]
      simp)
theorem ekC
    (A B : Set X) (h : A ⊆ B) :
    (eE7 A B h).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro y hy
    obtain ⟨c, hc⟩ := cdX
      (ahU A) n y
    have hz : (agk B).f n c = 0 := by
      have hp := congrArg (fun f => f.f n c)
        (bnO h)
      change (aAK h).f n
          ((agk A).f n c) =
        (agk B).f n c at hp
      rw [hc] at hp
      exact hp.symm.trans (by
        change (aAK h).f n y = 0 at hy
        exact hy)
    obtain ⟨b, hb⟩ := (cdW
      (ahU B) n c).mp hz
    refine ⟨(agk
      ((Subtype.val : B → X) ⁻¹' A)).f n b, ?_⟩
    · have hp := congrArg (fun f => f.f n b)
        (bRv A B)
      change (bbD A B).f n
          ((agk
            ((Subtype.val : B → X) ⁻¹' A)).f n b) = y
      change (bbD A B).f n
          ((agk
            ((Subtype.val : B → X) ⁻¹' A)).f n b) =
        (agk A).f n ((ahU B).f n b) at hp
      rw [hp, hb]
      exact hc
  · apply (ModuleCat.mono_iff_injective _).mpr
    exact fBO A B n
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro y
    obtain ⟨c, hc⟩ := cdX
      (ahU B) n y
    refine ⟨(agk A).f n c, ?_⟩
    have hp := congrArg (fun f => f.f n c)
      (bnO h)
    change (aAK h).f n
        ((agk A).f n c) =
      (agk B).f n c at hp
    exact hp.trans hc
def eGA (A B : Set X) :
    B ≃ₜ ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B) where
  toFun b := ⟨⟨b.val, Or.inr b.property⟩, b.property⟩
  invFun b := ⟨b.val.val, b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
def g41 (A B : Set X) :
    ((Subtype.val : B → X) ⁻¹' A) ≃ₜ
      ((Subtype.val : ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B) → ↥(A ∪ B)) ⁻¹'
        ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A)) where
  toFun a := ⟨eGA A B a.val, a.property⟩
  invFun a := ⟨(eGA A B).symm a.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((eGA A B).continuous.comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((eGA A B).symm.continuous.comp
    continuous_subtype_val).subtype_mk _
def gjV (A B : Set X) :
    ahz ((Subtype.val : B → X) ⁻¹' A) ≅
      ahz
        ((Subtype.val : ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B) → ↥(A ∪ B)) ⁻¹'
          ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A)) :=
  cokernel.mapIso _ _
    (aju.mapIso
      (TopCat.isoOfHomeo (g41 A B)))
    (aju.mapIso
      (TopCat.isoOfHomeo (eGA A B))) (by
      simp only [Functor.mapIso_hom, ahU, ← Functor.map_comp]
      rfl)
def d2d (A B : Set X) :
    ahz ((Subtype.val : B → X) ⁻¹' A) ⟶
      ahz ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) :=
  aqg
    (⟨fun b => ⟨b.val, Or.inr b.property⟩,
      continuous_subtype_val.subtype_mk _⟩ : C(B, ↥(A ∪ B)))
    (show Set.MapsTo _ ((Subtype.val : B → X) ⁻¹' A)
      ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) from fun _ hx => hx)
@[reassoc (attr := simp)]
theorem gjW (A B : Set X) :
    agk ((Subtype.val : B → X) ⁻¹' A) ≫
      d2d A B =
        aCF (Set.subset_union_right : B ⊆ A ∪ B) ≫
          agk ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) := by
  exact bjA _ _
theorem g43 (A B : Set X) :
    d2d A B ≫ bbD A (A ∪ B) =
      bbD A B := by
  apply (cancel_epi (agk ((Subtype.val : B → X) ⁻¹' A))).mp
  rw [← Category.assoc, gjW,
    Category.assoc, bRv,
    ← Category.assoc, c6Q,
    bRv]
theorem g42
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (d2d A B) n) := by
  let UA : Set ↥(A ∪ B) := (Subtype.val : ↥(A ∪ B) → X) ⁻¹' A
  let UB : Set ↥(A ∪ B) := (Subtype.val : ↥(A ∪ B) → X) ⁻¹' B
  let e := bbD UA UB
  have hcover : UA ∪ UB = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    exact x.property
  let : IsIso (HomologicalComplex.homologyMap e n) :=
    eWw UA UB (hA.preimage continuous_subtype_val)
      (hB.preimage continuous_subtype_val) hcover n
  have xg : (gjV A B).hom ≫ e =
      d2d A B := by
    apply (cancel_epi
      (agk ((Subtype.val : B → X) ⁻¹' A))).mp
    simp only [gjV, cokernel.mapIso_hom, cokernel.map,
      cokernel.π_desc_assoc, Functor.mapIso_hom]
    dsimp only [e, UA, UB]
    rw [Category.assoc, bRv,
      gjW, ← Category.assoc]
    dsimp only [ahU]
    rw [← aju.map_comp]
    rfl
  rw [← xg, HomologicalComplex.homologyMap_comp]
  infer_instance
def g4T (A B : Set X) :
    ShortComplex.cokernelSequence (bbD A B) ⟶
      eE7 A (A ∪ B) Set.subset_union_left where
  τ₁ := d2d A B
  τ₂ := 𝟙 _
  τ₃ := djj A B
  comm₁₂ := by
    change d2d A B ≫ bbD A (A ∪ B) =
      bbD A B ≫ 𝟙 _
    rw [Category.comp_id, g43]
  comm₂₃ := by
    change 𝟙 _ ≫ aAK Set.subset_union_left =
      c6R A B ≫ djj A B
    rw [Category.id_comp, gjP]
theorem g4U
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) :
    QuasiIso (djj A B) := by
  have hS : (ShortComplex.cokernelSequence (bbD A B)).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := gjM A B }
  have hleft : QuasiIso (d2d A B) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact g42 A B hA hB n
  have hid : QuasiIso (𝟙 (ahz A)) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    infer_instance
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃
    (g4T A B) hS
    (ekC A (A ∪ B) Set.subset_union_left)
    hleft hid
theorem fBS
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (djj A B) n) := by
  let := g4U A B hA hB
  infer_instance
end Poincare.Topology
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u v
namespace Poincare.Topology
variable {X : Type u} [Qc X]
def eGw {I : Type v} (U : I → Set X)
    (A : Set X) (i : I) (hi : A ⊆ U i) :
    zY A ⟶ bYM U where
  f n := by
    letI : Module Int (awu U n) := (awu U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (awu U n)
      ((ahU A).f n).hom (fun c =>
        nJ0 U A i hi n ⟨c, rfl⟩))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun f => f c) ((ahU A).comm i j)
@[reassoc (attr := simp)]
theorem fBJ {I : Type v} (U : I → Set X)
    (A : Set X) (i : I) (hi : A ⊆ U i) :
    eGw U A i hi ≫ a8l U =
      ahU A := by
  ext n c
  rfl
abbrev aPl (A B : Set X) : Bool → Set X :=
  fun b => if b then A else B
def bjL (A B : Set X) :
    zY ↥(A ∩ B) ⟶ zY A ⊞ zY B :=
  biprod.lift
    (aCF (Set.inter_subset_left : A ∩ B ⊆ A))
    (-aCF (Set.inter_subset_right : A ∩ B ⊆ B))
def bwN (A B : Set X) :
    zY A ⊞ zY B ⟶
      bYM (aPl A B) :=
  biprod.desc
    (eGw (aPl A B) A true (fun _ h => h))
    (eGw (aPl A B) B false (fun _ h => h))
@[reassoc (attr := simp)]
theorem egw (A B : Set X) :
    bwN A B ≫ a8l (aPl A B) =
      biprod.desc (ahU A) (ahU B) := by
  apply biprod.hom_ext' <;> simp [bwN]
@[reassoc (attr := simp)]
theorem fBL (A B : Set X) :
    bjL A B ≫ bwN A B = 0 := by
  let := e6L (aPl A B)
  apply (cancel_mono (a8l (aPl A B))).mp
  rw [Category.assoc, egw, zero_comp]
  simp [bjL, biprod.lift_desc, Preadditive.neg_comp]
def dgs (A B : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.mk (bjL A B) (bwN A B)
    (fBL A B)
theorem fBK {A B : Set X} (h : A ⊆ B) (n : Nat) :
    Function.Injective ((aCF h).f n) := by
  let := cNN A
  intro a b hab
  apply (ModuleCat.mono_iff_injective ((ahU A).f n)).mp inferInstance
  have hcomp := congrArg (fun f => f.f n) (c6Q h)
  exact (congrArg (fun f => f a) hcomp).symm.trans
    ((congrArg ((ahU B).f n) hab).trans
      (congrArg (fun f => f b) hcomp))
theorem g4J (A B : Set X) (n : Nat) :
    Function.Injective ((bjL A B).f n) := by
  intro a b hab
  apply fBK (Set.inter_subset_left : A ∩ B ⊆ A) n
  have h := congrArg ((biprod.fst : zY A ⊞ zY B ⟶ _).f n) hab
  have hf := congrArg (fun f => f.f n)
    (show bjL A B ≫ biprod.fst =
      aCF (Set.inter_subset_left : A ∩ B ⊆ A) by
      simp [bjL])
  exact (congrArg (fun f => f a) hf).symm.trans
    (h.trans (congrArg (fun f => f b) hf))
theorem gjG (A B : Set X) (n : Nat)
    (y : (zY A ⊞ zY B).X n) :
    (a8l (aPl A B)).f n
      ((bwN A B).f n y) =
    (ahU A).f n
      ((biprod.fst : zY A ⊞ zY B ⟶ zY A).f n y) +
    (ahU B).f n
      ((biprod.snd : zY A ⊞ zY B ⟶ zY B).f n y) := by
  have h : bwN A B ≫
      a8l (aPl A B) =
      biprod.fst ≫ ahU A + biprod.snd ≫ ahU B := by
    rw [egw]
    apply biprod.hom_ext' <;> simp [Preadditive.comp_add]
  exact congrArg (fun f => f.f n y) h
theorem dH5 (A B : Set X) :
    (dgs A B).ShortExact := by
  let := cNN A
  let := cNN B
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro y hy
    let a := (biprod.fst : zY A ⊞ zY B ⟶ zY A).f n y
    let b := (biprod.snd : zY A ⊞ zY B ⟶ zY B).f n y
    have hz : (ahU A).f n a + (ahU B).f n b = 0 := by
      have h := gjG A B n y
      change (bwN A B).f n y = 0 at hy
      rw [hy, map_zero] at h
      exact h.symm
    have ha : (ahU A).f n a ∈
        LinearMap.range ((ahU A).f n).hom ⊓
          LinearMap.range ((ahU B).f n).hom := by
      refine ⟨⟨a, rfl⟩, ⟨-b, ?_⟩⟩
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left hz).symm
    rw [slF] at ha
    obtain ⟨c, hc⟩ := ha
    refine ⟨c, ?_⟩
    apply e70
    · have hf := congrArg (fun f => f.f n c)
        (show bjL A B ≫ biprod.fst =
          aCF (Set.inter_subset_left : A ∩ B ⊆ A) by
          simp [bjL])
      change (biprod.fst : zY A ⊞ zY B ⟶ zY A).f n
        ((bjL A B).f n c) = a
      refine hf.trans ?_
      apply (ModuleCat.mono_iff_injective ((ahU A).f n)).mp inferInstance
      exact (congrArg (fun f => f.f n c)
        (c6Q (Set.inter_subset_left : A ∩ B ⊆ A))).trans hc
    · have hf := congrArg (fun f => f.f n c)
        (show bjL A B ≫ biprod.snd =
          -aCF (Set.inter_subset_right : A ∩ B ⊆ B) by
          simp [bjL])
      change (biprod.snd : zY A ⊞ zY B ⟶ zY B).f n
        ((bjL A B).f n c) = b
      refine hf.trans ?_
      apply (ModuleCat.mono_iff_injective ((ahU B).f n)).mp inferInstance
      change (ahU B).f n
        (-((aCF (Set.inter_subset_right : A ∩ B ⊆ B)).f n c)) = _
      rw [map_neg]
      have hc' := congrArg (fun f => f.f n c)
        (c6Q (Set.inter_subset_right : A ∩ B ⊆ B))
      change (ahU B).f n
        ((aCF (Set.inter_subset_right : A ∩ B ⊆ B)).f n c) =
          (ahU (A ∩ B)).f n c at hc'
      rw [hc', hc]
      exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hz)
  · exact (ModuleCat.mono_iff_injective _).mpr (g4J A B n)
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    let c : (zY X).X n := z.val
    have hz : c ∈ awu (aPl A B) n := z.property
    rw [kEQ] at hz
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.mp hz
    refine ⟨(biprod.inl : zY A ⟶ zY A ⊞ zY B).f n a +
      (biprod.inr : zY B ⟶ zY A ⊞ zY B).f n b, ?_⟩
    apply Subtype.ext
    change (a8l (aPl A B)).f n
      ((bwN A B).f n _) = z.val
    rw [map_add, map_add]
    have hA := congrArg (fun f => f.f n a)
      (show biprod.inl ≫ bwN A B ≫
        a8l (aPl A B) = ahU A by
        simp)
    have hB := congrArg (fun f => f.f n b)
      (show biprod.inr ≫ bwN A B ≫
        a8l (aPl A B) = ahU B by
        simp)
    exact (congrArg₂ (· + ·) hA hB).trans hab
theorem ftq (A B : Set X) (hA : IsOpen A)
    (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    QuasiIso (a8l (aPl A B)) := by
  apply nJ1
  · intro b
    cases b <;> assumption
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ A ∪ B := hcover ▸ Set.mem_univ x
    rcases hx with hx | hx
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩
def e6M (A B : Set X) (hA : IsOpen A)
    (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    (bYM (aPl A B)).homology n ≅
      ayQ X n := by
  let := ftq A B hA hB hcover
  exact asIso (homologyMap (a8l (aPl A B)) n)
def cNk (A B : Set X) (hA : IsOpen A)
    (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    ayQ X (n + 1) ⟶ ayQ ↥(A ∩ B) n :=
  (e6M A B hA hB hcover (n + 1)).inv ≫
    (dH5 A B).δ (n + 1) n rfl
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory
universe u
namespace Poincare.Topology
variable {X : Type u} [Qc X]
def g1K
    (A : Set X) [ContractibleSpace X] (n : Nat) :
    a2o A (n + 2) ≅ ayQ A (n + 1) := by
  let S := bRw A
  exact S.δIso (n + 2) (n + 1) rfl
    (cJA X (n + 2) (by omega))
    (cJA X (n + 1) (by omega))
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory HomologicalComplex
universe u v
namespace Poincare.Topology
theorem smD
    {X : Type u} [Qc X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X)
    (z : a2o A 3) :
    ∃ c : (zY X).X 3,
      c ∈ awu U 3 ∧
      (zY X).d 3 2 c ∈
        LinearMap.range ((ahU A).f 2).hom ∧
      ∃ bap : (ahz A).d 3 2
          ((agk A).f 3 c) = 0,
        aHe (ahz A) 4 3 2
          (by simp) (by simp) ⟨(agk A).f 3 c, bap⟩ = z := by
  let F := g5I U A
  let : IsIso (homologyMap F 3) :=
    smY U hU hcover A 3
  let e := asIso (homologyMap F 3)
  obtain ⟨r, hr⟩ := cNP
    (nKZ U A) 4 3 2 (by simp) (by simp) (e.inv z)
  obtain ⟨c, hc⟩ := cdX (e8t U A) 3 r.val
  change (bYM U).X 3 at c
  change (nK0 U A).f 3 c = r.val at hc
  let r' := bN3
    ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.down Nat) 4 3 2).map F) r
  have hval : r'.val = (agk A).f 3 c.val := by
    change F.f 3 r.val = (agk A).f 3 c.val
    rw [← hc]
    exact congrArg (fun f => f.f 3 c) (nK1 U A)
  have bap : (ahz A).d 3 2
      ((agk A).f 3 c.val) = 0 := by
    rw [← hval]
    exact r'.property
  have hdc : (zY X).d 3 2 c.val ∈
      LinearMap.range ((ahU A).f 2).hom := by
    apply (cdW (ahU A) 2 _).mp
    have hcomm := congrArg (fun f => f c.val) ((agk A).comm 3 2)
    change (ahz A).d 3 2
        ((agk A).f 3 c.val) =
      (agk A).f 2 ((zY X).d 3 2 c.val) at hcomm
    exact hcomm.symm.trans bap
  refine ⟨c.val, c.property, hdc, bap, ?_⟩
  have alR : aHe (ahz A) 4 3 2
      (by simp) (by simp) r' = z := by
    rw [← b4b F 4 3 2 (by simp) (by simp) r]
    exact (congrArg e.hom hr).trans (e.inv_hom_id_apply z)
  have hr' : (⟨(agk A).f 3 c.val, bap⟩ :
      LinearMap.ker ((ahz A).sc' 4 3 2).g.hom) = r' :=
    Subtype.ext hval.symm
  rw [hr']
  exact alR
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u
namespace Poincare.Topology
variable {X : Type u} [Qc X]
@[reassoc (attr := simp)]
theorem g0K {A B D : Set X}
    (hAB : A ⊆ B) (hBD : B ⊆ D) :
    aAK hAB ≫ aAK hBD =
      aAK (hAB.trans hBD) := by
  apply (cancel_epi (agk A)).mp
  rw [← Category.assoc, bnO,
    bnO, bnO]
theorem aeVr [T2Space X]
    (n : Nat) (c : (zY X).X n) (x : X)
    (hc : (agk ({x}ᶜ : Set X)).f n c = 0) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      (agk Uᶜ).f n c = 0 := by
  classical
  let F := (aCU X n c).support
  let S : Set X := ⋃ s ∈ F, Set.range s
  have hS : Ql S :=
    F.isCompact_biUnion (fun s _ => isCompact_range s.continuous)
  have hr : c ∈ LinearMap.range
      ((ahU ({x}ᶜ : Set X)).f n).hom :=
    (cdW (ahU ({x}ᶜ : Set X)) n c).mp hc
  have hs := (cd0 ({x}ᶜ : Set X) n c).mp hr
  refine ⟨Sᶜ, hS.isClosed.isOpen_compl, ?_, ?_⟩
  · intro hx
    obtain ⟨s, hsf, hx⟩ := Set.mem_iUnion₂.mp hx
    exact hs s hsf hx rfl
  · rw [compl_compl]
    apply (cdW (ahU S) n c).mpr
    apply (cd0 S n c).mpr
    intro s hsf y hy
    exact Set.mem_iUnion₂.mpr ⟨s, hsf, hy⟩
private theorem sm1
    (C : ChainComplex (ModuleCat.{u} Int) Nat) (n : Nat) (z : C.cycles n) :
    C.homologyπ n z = 0 ↔
      ∃ b : C.X (n + 1), C.d (n + 1) n b = C.iCycles n z := by
  let S := ShortComplex.mk (C.toCycles (n + 1) n) (C.homologyπ n)
    (C.toCycles_comp_homologyπ (n + 1) n)
  have hS : S.Exact := S.exact_of_g_is_cokernel
    (C.homologyIsCokernel (n + 1) n (by simp))
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS z hz
    refine ⟨b, ?_⟩
    have he := congrArg (C.iCycles n) hb
    simpa only [S, ← ConcreteCategory.comp_apply, toCycles_i] using he
  · rintro ⟨b, hb⟩
    have he : C.toCycles (n + 1) n b = z := by
      apply (ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance
      simpa only [← ConcreteCategory.comp_apply, toCycles_i] using hb
    rw [← he]
    exact congrArg (fun f => f b) (C.toCycles_comp_homologyπ (n + 1) n)
theorem nJB [T2Space X]
    (K : Set X) (n : Nat) (a : a2o Kᶜ n)
    (x : X) (hx : x ∈ K)
    (ha : homologyMap (aAK
      (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx))) n a = 0) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      homologyMap (aAK
        (Set.compl_subset_compl.mpr (Set.inter_subset_left : K ∩ U ⊆ K))) n a = 0 := by
  let C := zY X
  let R := ahz Kᶜ
  let P := ahz ({x}ᶜ : Set X)
  let f : R ⟶ P := aAK
    (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx))
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (R.homologyπ n)).mp inferInstance a
  obtain ⟨c, hc⟩ := cdX (ahU Kᶜ) n
    (R.iCycles n z)
  have hlocal : P.homologyπ n (cyclesMap f n z) = 0 := by
    have he := congrArg (fun g => g z) (homologyπ_naturality (φ := f) (i := n))
    change homologyMap f n (R.homologyπ n z) = P.homologyπ n (cyclesMap f n z) at he
    rw [hz] at he
    exact he.symm.trans ha
  obtain ⟨b, hb⟩ := (sm1 P n _).mp hlocal
  obtain ⟨d, hd⟩ := cdX
    (ahU ({x}ᶜ : Set X)) (n + 1) b
  have hp : (agk ({x}ᶜ : Set X)).f n c =
      P.iCycles n (cyclesMap f n z) := by
    have he := congrArg (fun g => g.f n c)
      (bnO
        (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)))
    change f.f n ((agk Kᶜ).f n c) =
      (agk ({x}ᶜ : Set X)).f n c at he
    rw [hc] at he
    exact he.symm.trans
      (congrArg (fun g => g z) (cyclesMap_i f n)).symm
  have hres : (agk ({x}ᶜ : Set X)).f n
      (c - C.d (n + 1) n d) = 0 := by
    rw [map_sub, hp]
    have he := congrArg (fun g => g d)
      ((agk ({x}ᶜ : Set X)).comm (n + 1) n)
    change P.d (n + 1) n ((agk ({x}ᶜ : Set X)).f (n + 1) d) =
      (agk ({x}ᶜ : Set X)).f n (C.d (n + 1) n d) at he
    rw [hd, hb] at he
    exact sub_eq_zero.mpr he
  obtain ⟨U, hU, hxU, aeVs⟩ :=
    aeVr n (c - C.d (n + 1) n d) x hres
  refine ⟨U, hU, hxU, ?_⟩
  let Q := ahz (K ∩ U)ᶜ
  let g : R ⟶ Q := aAK
    (Set.compl_subset_compl.mpr (Set.inter_subset_left : K ∩ U ⊆ K))
  have sm2 : (agk (K ∩ U)ᶜ).f n
      (c - C.d (n + 1) n d) = 0 := by
    have he := congrArg (fun k => k.f n (c - C.d (n + 1) n d))
      (bnO
        (Set.compl_subset_compl.mpr (Set.inter_subset_right : K ∩ U ⊆ U)))
    change (aAK
        (Set.compl_subset_compl.mpr (Set.inter_subset_right : K ∩ U ⊆ U))).f n
        ((agk Uᶜ).f n (c - C.d (n + 1) n d)) =
      (agk (K ∩ U)ᶜ).f n
        (c - C.d (n + 1) n d) at he
    rw [aeVs, map_zero] at he
    exact he.symm
  have fq : Q.homologyπ n (cyclesMap g n z) = 0 := by
    apply (sm1 Q n _).mpr
    refine ⟨(agk (K ∩ U)ᶜ).f (n + 1) d, ?_⟩
    have hdQ := congrArg (fun k => k d)
      ((agk (K ∩ U)ᶜ).comm (n + 1) n)
    change Q.d (n + 1) n ((agk (K ∩ U)ᶜ).f (n + 1) d) =
      (agk (K ∩ U)ᶜ).f n (C.d (n + 1) n d) at hdQ
    rw [hdQ]
    rw [map_sub, sub_eq_zero] at sm2
    rw [← sm2]
    have he := congrArg (fun k => k.f n c)
      (bnO
        (Set.compl_subset_compl.mpr (Set.inter_subset_left : K ∩ U ⊆ K)))
    change g.f n ((agk Kᶜ).f n c) =
      (agk (K ∩ U)ᶜ).f n c at he
    rw [hc] at he
    exact he.symm.trans
      (congrArg (fun k => k z) (cyclesMap_i g n)).symm
  have he := congrArg (fun k => k z) (homologyπ_naturality (φ := g) (i := n))
  change homologyMap g n (R.homologyπ n z) = Q.homologyπ n (cyclesMap g n z) at he
  rw [hz] at he
  exact he.trans fq
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Metric
open scoped ContinuousMap Topology
universe u
namespace Poincare.Topology
def kEy
    {X : Type u} [Qc X] (A B : Set X) :
    ↥(A ∩ B) ≃ₜ ((Subtype.val : B → X) ⁻¹' A) where
  toFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  invFun x := ⟨x.val.val, x.property, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def smN (n : Nat) :
    ayQ (sphere (0 : Qa Real (Fin (n + 3))) 1) (n + 2) ≅
      ayQ (sphere (0 : Qa Real (Fin (n + 2))) 1) (n + 1) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    kAv (n + 1)
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  exact ⟨slN A B hA hB hcover n ≪≫
    cjH
      (((kEy A B).symm.toHomotopyEquiv).trans hAB) (n + 1)⟩
end Poincare.Topology
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal
namespace Poincare.Analysis.Sobolev
open bR5 dM7
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
private lemma fAZ
    {a v : E → ℝ} (ha : Qo a) (hac : Qd a)
    (hv : MemLp v 2 volume) : MemLp (fun x => a x * v x) 2 volume := by
  obtain ⟨C, _, hC⟩ := di5 ha hac
  exact fAW ha.aestronglyMeasurable hC hv
private lemma aesq
    {a b z t N : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : |b| ≤ N) :
    (a ^ 2 * t + 2 * a * b * z) ^ 2 ≤
      8 * N ^ 2 * z ^ 2 + 2 * a ^ 2 * t ^ 2 := by
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
  have hb2 : b ^ 2 ≤ N ^ 2 := by
    have hN : 0 ≤ N := (abs_nonneg b).trans hb
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hab : a ^ 2 * b ^ 2 ≤ N ^ 2 :=
    (mul_le_mul_of_nonneg_right ha2 (sq_nonneg b)).trans (by simpa using hb2)
  have hz := mul_le_mul_of_nonneg_right hab (sq_nonneg z)
  have hat := mul_le_mul_of_nonneg_right ha2 (mul_nonneg (sq_nonneg a) (sq_nonneg t))
  nlinarith [sq_nonneg (a ^ 2 * t - 2 * a * b * z)]
theorem nBP
    {u g : E → ℝ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (k : Fin d) (aaj : Weak.aaK k g u Set.univ)
    {η : E → ℝ} (hη : Qg ℝ (⊤ : ℕ∞) η)
    (hηc : Qd η) (a1o : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {h : ℝ} (hh : h ≠ 0) :
    ∫ x, (beM.bpM k h η u x) ^ 2 ≤
      8 * N ^ 2 * (∫ x in tsupport η, (oI k h u x) ^ 2) +
      2 * (∫ x, (η x) ^ 2 * (oI k h g x) ^ 2) := by
  let q : E → ℝ := fun x => η x ^ 2 * oI k h u x
  let a : E → ℝ := fun x =>
    (fderiv ℝ (fun y => η y ^ 2) x) (EuclideanSpace.single k 1)
  let G : E → ℝ := fun x => η x ^ 2 * oI k h g x + a x * oI k h u x
  have b9m : Qd (fun x => η x ^ 2) := by
    simp only [pow_two]
    exact hηc.mul_right
  have gim := b35 k h hu
  have seL := b35 k h hg
  have hq : MemLp q 2 volume :=
    fAZ (hη.continuous.pow 2) b9m gim
  have hac : Qd a := b9m.fderiv_apply (𝕜 := ℝ) _
  have ha : Qo a :=
    ((hη.pow 2).continuous_fderiv (by simp)).clm_apply continuous_const
  have hG : MemLp G 2 volume :=
    (fAZ (hη.continuous.pow 2) b9m seL).add
      (fAZ ha hac gim)
  have ilG : Weak.aaK k G q Set.univ := by
    exact gnx.sbe k k h hη
      (by simpa using hu.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      (by simpa using hg.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)) aaj
  let v := bsE k h η u
  have hvc : Qd v := ji3 k h hηc u
  have hbase := kB2 hq hG k ilG
    MeasurableSet.univ (isClosed_tsupport v).measurableSet
    (by simpa only [(isClosed_tsupport v).closure_eq] using hvc.isCompact :
      Ql (closure (tsupport v)))
    (show 0 < |h| + 1 by positivity) (Set.subset_univ _)
    (neg_ne_zero.mpr hh) (show |-h| ≤ |h| + 1 by rw [abs_neg]; linarith)
  have aYT : ∫ x, v x ^ 2 ≤ ∫ x, G x ^ 2 := by
    change ∫ x in tsupport v, v x ^ 2 ≤ ∫ x in Set.univ, G x ^ 2 at hbase
    rw [Measure.restrict_univ,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx]; norm_num)] at hbase
    exact hbase
  have aesr (x : E) : a x =
      2 * η x * (fderiv ℝ η x) (EuclideanSpace.single k 1) := by
    dsimp [a]
    rw [fderiv_fun_pow 2 (hη.differentiable (by simp) x)]
    rw [smul_apply]
    norm_num only [Nat.reduceSub, pow_one]
    rw [two_smul, smul_eq_mul]
    ring
  have hpoint (x : E) : G x ^ 2 ≤
      8 * N ^ 2 * (tsupport η).indicator (fun y => (oI k h u y) ^ 2) x +
      2 * (η x) ^ 2 * (oI k h g x) ^ 2 := by
    dsimp [G]
    rw [aesr]
    by_cases hx : x ∈ tsupport η
    · rw [Set.indicator_of_mem hx]
      apply aesq (a1o ⟨x, rfl⟩)
      have hb := (fderiv ℝ η x).le_opNorm (EuclideanSpace.single k 1)
      simpa [Real.norm_eq_abs] using hb.trans (by simpa using hN x)
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
      simp
  have hG2 : Integrable (fun x => G x ^ 2) volume := by
    simpa only [Pi.mul_def, pow_two] using hG.integrable_mul hG
  have hdu2 : Integrable (fun x => oI k h u x ^ 2) volume := by
    simpa only [Pi.mul_def, pow_two] using gim.integrable_mul gim
  have seM : MemLp (fun x => η x * oI k h g x) 2 volume :=
    fAZ hη.continuous hηc seL
  have aest : Integrable (fun x => η x ^ 2 * oI k h g x ^ 2) volume := by
    convert seM.integrable_mul seM using 1
    funext x
    simp only [Pi.mul_apply]
    ring
  have fO := (hdu2.indicator (isClosed_tsupport η).measurableSet).const_mul (8 * N ^ 2)
  have kJ : Integrable (fun x => 2 * η x ^ 2 * oI k h g x ^ 2) volume := by
    simpa only [mul_assoc] using aest.const_mul 2
  have hbound := integral_mono hG2 (fO.add kJ) hpoint
  simp only [Pi.add_apply] at hbound
  rw [integral_add fO kJ, integral_const_mul,
    integral_indicator (isClosed_tsupport η).measurableSet] at hbound
  have aesu : ∫ x, 2 * η x ^ 2 * oI k h g x ^ 2 =
      2 * ∫ x, η x ^ 2 * oI k h g x ^ 2 := by
    simp_rw [mul_assoc]
    rw [integral_const_mul]
  rw [aesu] at hbound
  exact aYT.trans hbound
end Poincare.Analysis.Sobolev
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
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
namespace Poincare.Analysis.Sobolev.bR5
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private lemma saV (a b ε : ℝ) (hε : 0 < ε) :
    2 * |a| * |b| ≤ ε * a^2 + (1/ε) * b^2 := by
  have giv : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have nAX : Real.sqrt ε ≠ 0 := ne_of_gt giv
  set u : ℝ := Real.sqrt ε * |a|
  set v : ℝ := |b| / Real.sqrt ε
  have huv : 2 * u * v = 2 * |a| * |b| := by
    change 2 * (Real.sqrt ε * |a|) * (|b| / Real.sqrt ε) = 2 * |a| * |b|
    field_simp
  have giw : u^2 = ε * a^2 := by
    change (Real.sqrt ε * |a|) ^ 2 = ε * a^2
    rw [mul_pow, Real.sq_sqrt hε.le, sq_abs]
  have gix : v^2 = (1/ε) * b^2 := by
    change (|b| / Real.sqrt ε) ^ 2 = (1/ε) * b^2
    rw [div_pow, Real.sq_sqrt hε.le, sq_abs]
    field_simp
  calc 2 * |a| * |b| = 2 * u * v := huv.symm
    _ ≤ u^2 + v^2 := two_mul_le_add_sq u v
    _ = ε * a^2 + (1/ε) * b^2 := by rw [giw, gix]
omit [NeZero d] in
private lemma ad8z
    {u : E → ℝ}
    {η : E → ℝ}
    {Ω' : Set E}
    {R₀ : ℝ}
    (bxe : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d) {h : ℝ} (aS8 : |h| ≤ R₀) :
    tsupport
      (Poincare.Analysis.Sobolev.beM.bpM
        k h η u) ⊆ Ω' :=
  (Poincare.Analysis.Sobolev.beM.giC
    (d := d) η u k h).trans (bxe aS8)
omit [NeZero d] in
private lemma ad8A
    {η : E → ℝ} (aLB : Qd η)
    {u : E → ℝ} (k : Fin d) (h : ℝ) :
    Qd
      (Poincare.Analysis.Sobolev.beM.bpM
        k h η u) :=
  beM.ad8B
    aLB k h
omit [NeZero d] in
private lemma ad8C
    {u : E → ℝ} (a9J : MemLp u 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qg ℝ (⊤ : ℕ∞) η) (aLB : Qd η)
    (k : Fin d) (h : ℝ) :
    MemLp (fun x : E => (η x) ^ 2 * oI k h u x) 2
      (volume : Measure E) := by
  classical
  have b36 : Qo (fun x : E => (η x) ^ 2) := hη.continuous.pow 2
  have dwn : Qd (fun x : E => (η x) ^ 2) := by
    have heq : (fun y : E => η y ^ 2) = (fun y : E => η y * η y) := by
      funext y; ring
    rw [heq]; exact aLB.mul_right
  obtain ⟨M, _, hM⟩ :=
    di5 b36 dwn
  have ad8D : MemLp (oI k h u) 2 (volume : Measure E) :=
    b35 k h a9J
  exact fAW b36.aestronglyMeasurable hM ad8D
omit [NeZero d] in
private lemma ad8E
    {u : E → ℝ} (a9J : MemLp u 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qg ℝ (⊤ : ℕ∞) η) (aLB : Qd η)
    (k : Fin d) (h : ℝ) :
    MemLp
      (Poincare.Analysis.Sobolev.beM.bpM
        k h η u) 2 (volume : Measure E) := by
  classical
  have h_inner : MemLp (fun x : E => (η x) ^ 2 * oI k h u x) 2
      (volume : Measure E) :=
    ad8C (d := d) a9J hη aLB k h
  have h_eq :
      Poincare.Analysis.Sobolev.beM.bpM
        k h η u =
      oI k (-h) (fun x : E => (η x) ^ 2 * oI k h u x) := rfl
  rw [h_eq]
  exact b35 k (-h) h_inner
omit [NeZero d] in
private lemma ad8F
    (f : E → ℝ) (azC : E → ℝ) {ε : ℝ} (hε : 0 < ε) (x : E) :
    |f x * azC x| ≤ (ε/2) * (azC x) ^ 2 + (1/(2*ε)) * (f x) ^ 2 := by
  have h_y := saV (azC x) (f x) ε hε
  have nBa : |f x * azC x| = |azC x| * |f x| := by
    rw [show (f x * azC x) = azC x * f x from by ring, abs_mul]
  rw [nBa]
  have jat : (1 / ε) * (f x) ^ 2 = 2 * ((1 / (2 * ε)) * (f x) ^ 2) := by
    have ad8f : ε ≠ 0 := ne_of_gt hε
    field_simp
  have nBb : ε * (azC x) ^ 2 = 2 * ((ε / 2) * (azC x) ^ 2) := by ring
  linarith [h_y, jat, nBb]
omit [NeZero d] in
private lemma ad8G
    (f azC : E → ℝ) (x : E) :
    |f x * azC x| ≤ (1/2) * ((f x) ^ 2 + (azC x) ^ 2) := by
  have h_y := saV (f x) (azC x) 1 zero_lt_one
  simp only [one_mul, div_one] at h_y
  have h_abs : |f x * azC x| = |f x| * |azC x| := abs_mul _ _
  linarith
omit [NeZero d] in
theorem ad6r
    {Ω : Set E}
    {f : E → ℝ} (e7n : ∀ {Ω' : Set E}, Ql (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {u : E → ℝ}
    (a9J : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    {η : E → ℝ} (hη : Qg ℝ (⊤ : ℕ∞) η) (aLB : Qd η)
    {N : ℝ}
    {Ω' : Set E} (d1K : closure Ω' ⊆ Ω)
    (a1c : Ql (closure Ω'))
    {R₀ : ℝ}
    (bxe : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (cNz : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (Poincare.Analysis.Sobolev.oI k h u x) ^ 2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (ad8H : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (Poincare.Analysis.Sobolev.beM.bpM
            k h η u x) ^ 2 ∂(volume : Measure E) ≤
        8 * N ^ 2 *
          ∫ x in tsupport η,
              (Poincare.Analysis.Sobolev.oI k h u x) ^ 2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d,
              (Poincare.Analysis.Sobolev.oI k h (g i) x) ^ 2
          ∂(volume : Measure E))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      |∫ x in Ω, f x *
          Poincare.Analysis.Sobolev.beM.bpM
            k h η u x| ≤
        ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d,
              Poincare.Analysis.Sobolev.oI k h (g i) x ^ 2
          ∂(volume : Measure E) +
        (max (4 * ε * N ^ 2) (1 / (2 * ε))) * (∫ x in Ω',
              ∑ i : Fin d, ((g i) x) ^ 2
            ∂(volume : Measure E) +
          ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E)) := by
  classical
  set C : ℝ := max (4 * ε * N ^ 2) (1 / (2 * ε)) with hC_def
  have cxH : 0 ≤ C := by
    rw [hC_def]
    refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) hε.le
  intro h hh aS8
  have eGc : Metric.cthickening |h| (tsupport η) ⊆ Ω' := bxe aS8
  set azC : E → ℝ :=
    Poincare.Analysis.Sobolev.beM.bpM
      k h η u with ad72
  have jas : tsupport azC ⊆ Ω' :=
    ad8z (d := d) bxe k aS8
  have afGx : Qd azC :=
    ad8A (d := d) aLB k h
  have saW : MemLp azC 2 (volume : Measure E) :=
    ad8E (d := d) a9J hη aLB k h
  have nA7 : ∀ x ∉ Ω, azC x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport
      (fun hy => hx (d1K (subset_closure (jas hy))))
  have g3E : ∀ x ∉ Ω', azC x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hy => hx (jas hy))
  have d1N : MemLp f 2 (volume.restrict Ω') := e7n a1c
  have nBm : IntegrableOn (fun x : E => (f x) ^ 2) Ω' volume :=
    d1N.integrable_sq
  have nA9 : ∫ x in Ω, f x * azC x ∂(volume : Measure E) =
      ∫ x in Ω', f x * azC x ∂(volume : Measure E) := by
    have ad8I : ∀ x, x ∉ Ω → f x * azC x = 0 := by
      intro x hx; rw [nA7 x hx]; ring
    have ad8J : ∀ x, x ∉ Ω' → f x * azC x = 0 := by
      intro x hx; rw [g3E x hx]; ring
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero ad8I,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero ad8J]
  rw [nA9]
  have d1L : ∀ x : E,
      |f x * azC x| ≤ (ε/2) * (azC x) ^ 2 + (1/(2*ε)) * (f x) ^ 2 :=
    ad8F (d := d) f azC hε
  have ad8K : Integrable (fun x : E => (azC x) ^ 2)
      (volume : Measure E) := by
    have ad8L : Integrable
        (fun x : E => ‖azC x‖ ^ (2 : ℕ)) (volume : Measure E) := by
      have hh' := saW.integrable_norm_rpow
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      have cFF : (2 : ℝ≥0∞).toReal = 2 := by
        show ENNReal.toReal 2 = 2; rfl
      rw [cFF] at hh'
      have heq : (fun x : E => ‖azC x‖ ^ (2 : ℝ)) =
          (fun x : E => ‖azC x‖ ^ (2 : ℕ)) := by
        funext x
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_cast, Real.rpow_natCast]
      rw [heq] at hh'
      exact hh'
    have heq2 : (fun x : E => (azC x) ^ 2) =
        (fun x : E => ‖azC x‖ ^ (2 : ℕ)) := by
      funext x
      rw [Real.norm_eq_abs, sq_abs]
    rw [heq2]
    exact ad8L
  have g3F : IntegrableOn (fun x : E => (azC x) ^ 2) Ω' volume :=
    ad8K.integrableOn
  have ad8M : IntegrableOn (fun x : E => f x * azC x) Ω' volume := by
    have ad8N : ∀ x : E,
        |f x * azC x| ≤ (1/2) * ((f x) ^ 2 + (azC x) ^ 2) :=
      ad8G (d := d) f azC
    have jau : IntegrableOn (fun x : E => (1/2) * ((f x) ^ 2 + (azC x) ^ 2)) Ω' volume :=
      (nBm.add g3F).const_mul (1/2)
    have ad8O : AEStronglyMeasurable f (volume.restrict Ω') :=
      d1N.aestronglyMeasurable
    have ad8P : AEStronglyMeasurable azC (volume.restrict Ω') :=
      saW.aestronglyMeasurable.restrict
    have ad8Q : AEStronglyMeasurable (fun x : E => f x * azC x)
        (volume.restrict Ω') := ad8O.mul ad8P
    refine ⟨ad8Q, ?_⟩
    refine HasFiniteIntegral.mono' jau.hasFiniteIntegral ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    rw [Real.norm_eq_abs]
    exact ad8N x
  have nBd : IntegrableOn (fun x : E =>
      (ε/2) * (azC x) ^ 2 + (1/(2*ε)) * (f x) ^ 2) Ω' volume := by
    refine (g3F.const_mul (ε/2)).add (nBm.const_mul (1/(2*ε)))
  have bpN : |∫ x in Ω', f x * azC x ∂(volume : Measure E)| ≤
      ∫ x in Ω', |f x * azC x| ∂(volume : Measure E) :=
    abs_integral_le_integral_abs (μ := (volume : Measure E).restrict Ω')
  have bVs : ∫ x in Ω', |f x * azC x| ∂(volume : Measure E) ≤
      ∫ x in Ω', ((ε/2) * (azC x) ^ 2 + (1/(2*ε)) * (f x) ^ 2) ∂(volume : Measure E) := by
    refine integral_mono_ae ad8M.abs nBd ?_
    refine Filter.Eventually.of_forall ?_
    intro x; exact d1L x
  refine (bpN.trans bVs).trans ?_
  rw [integral_add (g3F.const_mul (ε/2)) (nBm.const_mul (1/(2*ε)))]
  rw [integral_const_mul, integral_const_mul]
  have nBe :
      ∫ x in Ω', (azC x) ^ 2 ∂(volume : Measure E) ≤
      ∫ x, (azC x) ^ 2 ∂(volume : Measure E) := by
    have ad8R : ∫ x, (azC x) ^ 2 ∂(volume : Measure E) =
        ∫ x in Ω', (azC x) ^ 2 ∂(volume : Measure E) := by
      have h_eq_zero : ∀ x, x ∉ Ω' → (azC x) ^ 2 = 0 := by
        intro x hx
        rw [g3E x hx]; ring
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero h_eq_zero).symm
    rw [ad8R]
  have nBf := ad8H hh aS8
  have nBg :
      ∫ x in Ω', (azC x) ^ 2 ∂(volume : Measure E) ≤
        8 * N ^ 2 *
          ∫ x in tsupport η, (oI k h u x) ^ 2 ∂(volume : Measure E) +
        2 * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, (oI k h (g i) x) ^ 2
          ∂(volume : Measure E) :=
    nBe.trans nBf
  have giE :
      ∫ x in tsupport η, (oI k h u x) ^ 2 ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
          ∂(volume : Measure E) :=
    cNz hh aS8
  have nBh : 0 ≤ ∫ x in Ω',
        ∑ i : Fin d, ((g i) x) ^ 2
          ∂(volume : Measure E) :=
    integral_nonneg (fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have ad8S : 0 ≤ ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E) :=
    integral_nonneg (fun x => sq_nonneg _)
  have ad8u :
      (ε/2) * ∫ x in Ω', (azC x) ^ 2 ∂(volume : Measure E) ≤
      4 * ε * N ^ 2 *
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
          ∂(volume : Measure E) +
      ε * ∫ x, (η x) ^ 2 *
          ∑ i : Fin d, (oI k h (g i) x) ^ 2
        ∂(volume : Measure E) := by
    have nBi := mul_le_mul_of_nonneg_left nBg (by linarith : 0 ≤ ε/2)
    have jaq : (ε/2) * (8 * N ^ 2 *
            ∫ x in tsupport η, (oI k h u x) ^ 2 ∂(volume : Measure E) +
          2 * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, (oI k h (g i) x) ^ 2
            ∂(volume : Measure E)) ≤
        4 * ε * N ^ 2 *
            ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
        ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, (oI k h (g i) x) ^ 2
            ∂(volume : Measure E) := by
      have h1 : (ε/2) * (8 * N ^ 2 *
            ∫ x in tsupport η, (oI k h u x) ^ 2 ∂(volume : Measure E)) =
          4 * ε * N ^ 2 *
            ∫ x in tsupport η, (oI k h u x) ^ 2 ∂(volume : Measure E) := by ring
      have h2 : (ε/2) * (2 * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, (oI k h (g i) x) ^ 2
            ∂(volume : Measure E)) =
          ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, (oI k h (g i) x) ^ 2
            ∂(volume : Measure E) := by ring
      have nBj : 0 ≤ 4 * ε * N ^ 2 := by
        refine mul_nonneg ?_ (sq_nonneg _)
        exact mul_nonneg (by linarith) hε.le
      have ad8v : 4 * ε * N ^ 2 *
            ∫ x in tsupport η, (oI k h u x) ^ 2 ∂(volume : Measure E) ≤
          4 * ε * N ^ 2 *
            ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) :=
        mul_le_mul_of_nonneg_left giE nBj
      linarith [h1, h2]
    linarith
  have nBk : 4 * ε * N ^ 2 ≤ C := le_max_left _ _
  have ad8T : 1 / (2 * ε) ≤ C := le_max_right _ _
  have d1M :
      4 * ε * N ^ 2 *
          ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
            ∂(volume : Measure E) +
      (1 / (2 * ε)) * ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E) ≤
      C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E)) := by
    have nBl := mul_le_mul_of_nonneg_right nBk nBh
    have ad8y := mul_le_mul_of_nonneg_right ad8T ad8S
    have sav : C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E)) =
        C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E)) +
        C * ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E) := by ring
    linarith
  linarith
end Poincare.Analysis.Sobolev.bR5
end
end
section
set_option autoImplicit true
noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory Set
open scoped ENNReal
open Poincare.Analysis.Sobolev.Euclidean
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
def avl (p : ℝ≥0∞) (Ω : Set E) (k : ℕ) (u : E → ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1),
    eLpNorm (fun x => ‖iteratedFDeriv ℝ j u x‖) p (volume.restrict Ω)
theorem sdP [NeZero d] {p : ℝ} (_hp : 0 < p)
    {x₀ : E} {R : ℝ} (_hR : 0 < R) (k : ℕ)
    {u : E → ℝ} (hu : Qg ℝ (⊤ : ℕ∞) u) :
    avl (ENNReal.ofReal p) (Metric.ball x₀ R) k u ≠ ⊤ := by
  apply ENNReal.sum_ne_top.mpr
  intro j hj
  have hcont : Qo (fun x => ‖iteratedFDeriv ℝ j u x‖) :=
    (hu.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).norm
  obtain ⟨A, hA⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    hcont.continuousOn
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  apply MemLp.eLpNorm_ne_top
  apply MemLp.of_le_mul (g := fun _ : E => (1 : ℝ)) (c := A) (memLp_const 1)
    hcont.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  simpa using hA x (Metric.ball_subset_closedBall hx)
theorem aen9 (n : ℕ) :
    ∀ (j : ℕ) (α : Fin n → Fin d) {u : E → ℝ},
      Qg ℝ (⊤ : ℕ∞) u → ∀ x,
        ‖iteratedFDeriv ℝ j (bHp n α u) x‖ ≤
          ‖iteratedFDeriv ℝ (j + n) u x‖ := by
  induction n with
  | zero => intro j α u hu x; simp
  | succ n ih =>
      intro j α u hu x
      rw [jaD]
      have h := (ih j (fun i => α i.succ) (nEv hu (α 0)) x).trans
        (nEu hu (α 0) (j + n) x)
      exact h.trans_eq (congrArg (fun r => ‖iteratedFDeriv ℝ r u x‖)
        (Nat.add_assoc j n 1))
theorem aeoa {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (k : ℕ)
    {u : E → ℝ} (hu : Qg ℝ (⊤ : ℕ∞) u)
    (hc : Qd u) (hs : tsupport u ⊆ Ω) :
    avz k p u Ω ≤
      (∑ j ∈ Finset.range (k + 1), (Fintype.card (Fin j → Fin d) : ℝ≥0∞)) *
        avl p Ω k u := by
  classical
  unfold avz
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  calc
    ∑ α : Fin j → Fin d, eLpNorm (aNp p j α u Ω) p (volume.restrict Ω) ≤
        ∑ _α : Fin j → Fin d, avl p Ω k u := by
      apply Finset.sum_le_sum
      intro α hα
      rw [eLpNorm_congr_ae
        (nCs hp hΩ j α hu hc hs)]
      calc
        eLpNorm (bHp j α u) p (volume.restrict Ω) ≤
            eLpNorm (fun x => ‖iteratedFDeriv ℝ j u x‖) p (volume.restrict Ω) := by
          apply eLpNorm_mono_ae (Filter.Eventually.of_forall fun x => ?_)
          have h := aen9 j 0 α hu x
          rw [norm_iteratedFDeriv_zero] at h
          rw [norm_norm]
          exact h.trans_eq (congrArg (fun r => ‖iteratedFDeriv ℝ r u x‖) (Nat.zero_add j))
        _ ≤ avl p Ω k u := by
          unfold avl
          exact Finset.single_le_sum
            (f := fun i => eLpNorm (fun x => ‖iteratedFDeriv ℝ i u x‖) p (volume.restrict Ω))
            (fun i hi => zero_le) hj
    _ = (Fintype.card (Fin j → Fin d) : ℝ≥0∞) * avl p Ω k u := by
      simp [nsmul_eq_mul]
theorem aeob {Ω : Set E} {p q : ℝ≥0∞}
    (hpq : p ≤ q) (k : ℕ) {u : E → ℝ}
    (hu : Qg ℝ (⊤ : ℕ∞) u) :
    avl p Ω k u ≤ avl q Ω k u *
      (volume.restrict Ω) univ ^ (1 / p.toReal - 1 / q.toReal) := by
  unfold avl
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj =>
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq
      (hu.continuous_iteratedFDeriv
        (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).norm.aestronglyMeasurable
def jbh (k : ℕ) (A : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A
theorem sdJ (k : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ jbh k A := by
  exact Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun i hi =>
    mul_nonneg (Nat.cast_nonneg _) hA
theorem sdK {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (k : ℕ) {χ u : E → ℝ}
    (hχ : Qg ℝ (⊤ : ℕ∞) χ) (hu : Qg ℝ (⊤ : ℕ∞) u)
    {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ j ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j χ x‖ ≤ A) :
    avl p Ω k (fun x => χ x * u x) ≤
      ENNReal.ofReal (jbh k A) * avl p Ω k u := by
  classical
  have hcoeff (j i : ℕ) : 0 ≤ (j.choose i : ℝ) * A :=
    mul_nonneg (Nat.cast_nonneg _) hA
  unfold avl
  rw [jbh, ENNReal.ofReal_sum_of_nonneg
    (fun j hj => Finset.sum_nonneg fun i hi => hcoeff j i), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => hcoeff j i), Finset.sum_mul]
  calc
    eLpNorm (fun x => ‖iteratedFDeriv ℝ j (fun x => χ x * u x) x‖)
        p (volume.restrict Ω) ≤
        eLpNorm (fun x => ∑ i ∈ Finset.range (j + 1),
          ((j.choose i : ℝ) * A) * ‖iteratedFDeriv ℝ (j - i) u x‖)
          p (volume.restrict Ω) := by
      apply eLpNorm_mono_ae
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      rw [norm_norm, Real.norm_eq_abs, abs_of_nonneg
        (Finset.sum_nonneg fun i hi => mul_nonneg (hcoeff j i) (norm_nonneg _))]
      apply (norm_iteratedFDeriv_mul_le hχ hu x
        (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).trans
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hjk
      gcongr
      exact hbound i hik x hx
    _ ≤ ∑ i ∈ Finset.range (j + 1),
        eLpNorm (fun x => ((j.choose i : ℝ) * A) *
          ‖iteratedFDeriv ℝ (j - i) u x‖) p (volume.restrict Ω) := by
      have hmeas (i : ℕ) : AEStronglyMeasurable
          (fun x => ((j.choose i : ℝ) * A) * ‖iteratedFDeriv ℝ (j - i) u x‖)
          (volume.restrict Ω) := by
        have hle : ((j - i : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
          WithTop.coe_le_coe.mpr le_top
        exact (continuous_const.mul
          (hu.continuous_iteratedFDeriv hle).norm).aestronglyMeasurable
      have heq : (fun x => ∑ i ∈ Finset.range (j + 1),
          ((j.choose i : ℝ) * A) * ‖iteratedFDeriv ℝ (j - i) u x‖) =
          ∑ i ∈ Finset.range (j + 1),
            (fun x => ((j.choose i : ℝ) * A) * ‖iteratedFDeriv ℝ (j - i) u x‖) := by
        funext x
        rw [Finset.sum_apply]
      rw [heq]
      exact eLpNorm_sum_le (fun i hi => hmeas i) hp
    _ ≤ ∑ i ∈ Finset.range (j + 1), ENNReal.ofReal ((j.choose i : ℝ) * A) *
        ∑ n ∈ Finset.range (k + 1),
          eLpNorm (fun x => ‖iteratedFDeriv ℝ n u x‖) p (volume.restrict Ω) := by
      apply Finset.sum_le_sum
      intro i hi
      change eLpNorm (((j.choose i : ℝ) * A) •
        (fun x => ‖iteratedFDeriv ℝ (j - i) u x‖)) p (volume.restrict Ω) ≤ _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (hcoeff j i)]
      gcongr
      exact Finset.single_le_sum
        (f := fun n => eLpNorm (fun x => ‖iteratedFDeriv ℝ n u x‖) p (volume.restrict Ω))
        (fun n hn => zero_le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le j i).trans hjk)))
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Poincare.Analysis.Sobolev.Euclidean
open Poincare.Analysis.Sobolev.cYz
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem aen6 {Ω : Set E} (hΩ : IsOpen Ω) (m s : ℕ)
    {p : ℝ} (hp : 1 ≤ p)
    (hreg : d1R.IsRegular (d : ℝ) p (s + 1))
    (hdp : (d : ℝ) < ((s + 1 : ℕ) : ℝ) * p) :
    ∃ q C : ℝ, 1 ≤ q ∧ (d : ℝ) < q ∧ 0 ≤ C ∧
      ∀ {f : E → ℝ}, Qd f → tsupport f ⊆ Ω →
        ac4 (m + 1 + s) (ENNReal.ofReal p) f Ω →
          ac4 (m + 1) (ENNReal.ofReal q) f Ω ∧
          avz (m + 1) (ENNReal.ofReal q) f Ω ≤
            ENNReal.ofReal C *
              avz (m + 1 + s) (ENNReal.ofReal p) f Ω := by
  induction s generalizing p with
  | zero =>
      have hd : (d : ℝ) < p := by simpa using hdp
      refine ⟨p, 1, hp, hd, by norm_num, ?_⟩
      intro f hf hs hmem
      simpa using And.intro hmem (le_refl
        (avz (m + 1) (ENNReal.ofReal p) f Ω))
  | succ s ih =>
      have hpne : p ≠ (d : ℝ) := hreg.nC5 (by omega)
      rcases lt_or_gt_of_ne hpne with dao | gAU
      · let p₁ : ℝ := dAw.cZZ d p
        have hp₁ : 1 ≤ p₁ := dAw.kCt hp dao
        have dDS : d1R.IsRegular (d : ℝ) p₁ (s + 1) :=
          hreg.nC6 hp dao
        have hdp₁ : (d : ℝ) < ((s + 1 : ℕ) : ℝ) * p₁ := by
          apply kCv.nC4 d (s + 1) p
            (lt_of_lt_of_le zero_lt_one hp) dao
          simpa only [Nat.cast_add, Nat.cast_one] using hdp
        obtain ⟨q, C, hq, hdq, hC, hbound⟩ := ih hp₁ dDS hdp₁
        let A := dAw.cXJ (m + 1 + s) d p
        have hA : 0 ≤ A := dAw.scs _ _ _
        refine ⟨q, C * A, hq, hdq, mul_nonneg hC hA, ?_⟩
        intro f hf hs hmem
        have hmem' : ac4 ((m + 1 + s) + 1) (ENNReal.ofReal p) f Ω := by
          simpa only [Nat.add_assoc] using hmem
        obtain ⟨hnext, afHZ⟩ := dAw.lal
          (m + 1 + s) hp dao hΩ hf hs hmem'
        obtain ⟨hfinal, aen8⟩ := hbound hf hs hnext
        refine ⟨hfinal, aen8.trans ?_⟩
        calc
          ENNReal.ofReal C * avz (m + 1 + s)
              (ENNReal.ofReal p₁) f Ω ≤
              ENNReal.ofReal C * (ENNReal.ofReal A *
                avz ((m + 1 + s) + 1)
                  (ENNReal.ofReal p) f Ω) := by gcongr
          _ = ENNReal.ofReal (C * A) *
              avz (m + 1 + (s + 1))
                (ENNReal.ofReal p) f Ω := by
            rw [ENNReal.ofReal_mul hC, mul_assoc]
            simp only [Nat.add_assoc]
      · refine ⟨p, 1, hp, gAU, by norm_num, ?_⟩
        intro f hf hs hmem
        refine ⟨hmem.le_of_le (by omega), ?_⟩
        simpa using jaS.kCq (d := d)
          (f := f) (Ω := Ω) (p := ENNReal.ofReal p)
          (show m + 1 ≤ m + 1 + (s + 1) by omega)
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
open Poincare.Analysis.Elliptic.Iteration
open Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Sobolev.aOi
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
def a3V (a : E → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → E → ℝ) (u : E → ℝ) : E → ℝ := fun x =>
  (∑ i, ∑ j, a x i j * aeK i (aeK j u) x) +
    ∑ i, b i x * aeK i u x
def e7F (a : E → Matrix (Fin d) (Fin d) ℝ) (u : E → ℝ) : E → ℝ :=
  fun x => -(∑ i, aeK i (b9e a (fun j => aeK j u) i) x)
theorem g8T
    (a : E → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → E → ℝ)
    {u v : E → ℝ} {x : E} (h : u =ᶠ[𝓝 x] v) :
    a3V a b u x = a3V a b v x := by
  have hp (i : Fin d) : aeK i u =ᶠ[𝓝 x] aeK i v := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun A : E →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) hy
  have hp₂ (i j : Fin d) : aeK i (aeK j u) x =
      aeK i (aeK j v) x :=
    congrArg (fun A : E →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) (hp j).fderiv_eq
  simp only [a3V, hp₂, (hp _).self_of_nhds]
theorem kLd {V : Set E} (hV : IsOpen V)
    {a a' : E → Matrix (Fin d) (Fin d) ℝ} {b b' : Fin d → E → ℝ}
    (ha : EqOn a a' V) (hb : ∀ i, EqOn (b i) (b' i) V)
    {u v : E → ℝ} (hu : EqOn u v V) :
    EqOn (a3V a b u) (a3V a' b' v) V := by
  intro x hx
  have hg : u =ᶠ[𝓝 x] v := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact hu hy
  rw [g8T a b hg]
  simp only [a3V, ha hx, hb _ hx]
theorem aenq {V : Set E} (hV : IsOpen V)
    {a a' : E → Matrix (Fin d) (Fin d) ℝ} {b b' : Fin d → E → ℝ}
    (ha : EqOn a a' V) (hb : ∀ i, EqOn (b i) (b' i) V)
    {u v : E → ℝ} (hu : EqOn u v V) (j : ℕ) :
    EqOn ((a3V a b)^[j] u) ((a3V a' b')^[j] v) V := by
  induction j with
  | zero => exact hu
  | succ j ih =>
      simpa only [Function.iterate_succ_apply'] using kLd hV ha hb ih
theorem kCK
    {a : E → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → E → ℝ}
    (ha : ∀ i j, Qg ℝ ∞ (fun x => a x i j))
    (hb : ∀ i, Qg ℝ ∞ (b i)) {u : E → ℝ} (hu : Qg ℝ ∞ u) :
    Qg ℝ ∞ (a3V a b u) := by
  apply ContDiff.add
  · exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (ha i j).mul (aF7 (aF7 hu j) i)
  · exact ContDiff.sum fun i _ => (hb i).mul (aF7 hu i)
theorem sdL {V : Set E} (hV : IsOpen V)
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, Qg ℝ ∞ (fun x => a x i j))
    {u : E → ℝ} (hu : Qg ℝ ∞ u) :
    bBZ V (b9e a (fun j => aeK j u)) (e7F a u) := by
  let F := b9e a (fun j => aeK j u)
  have hF (i) : Qg ℝ ∞ (F i) :=
    ContDiff.sum fun j _ => (ha i j).mul (aF7 hu j)
  intro φ hφ hφc hφV
  have hi (i) := aaK.of_contDiff (i := i) hV
    ((hF i).of_le (by simp)) φ hφ hφc hφV
  have hFi (i) : LocallyIntegrable (F i) (volume.restrict V) :=
    (hF i).continuous.locallyIntegrable.mono_measure Measure.restrict_le_self
  have hDi (i) : LocallyIntegrable (aeK i (F i)) (volume.restrict V) :=
    (aF7 (hF i) i).continuous.locallyIntegrable.mono_measure
      Measure.restrict_le_self
  change (∫ x in V, ∑ i, F i x * aeK i φ x) =
    ∫ x in V, (-(∑ i, aeK i (F i) x)) * φ x
  rw [integral_finsetSum _ (fun i _ => enH (hFi i) hφ hφc i)]
  simp_rw [neg_mul, Finset.sum_mul]
  rw [integral_neg, integral_finsetSum _ (fun i _ => buY (hDi i) hφ hφc),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => hi i)
theorem aenN [NeZero d] {Ω V : Set E}
    (B : apg d Ω) (hV : IsOpen V)
    {u : E → ℝ} (hu : Qg ℝ ∞ u) :
    ∀ φ : E → ℝ, Qg ℝ ∞ φ → Qd φ → tsupport φ ⊆ V →
      (∫ x in V, B.aT5 u φ x) =
        ∫ x in V, e7F B.a u x * φ x := by
  intro φ hφ hφc hφV
  have h := sdL hV B.bxB hu φ hφ hφc hφV
  convert h using 1
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [apg.aT5, b9e,
    aeK, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [B.symm]
theorem sdM
    {a : E → Matrix (Fin d) (Fin d) ℝ} (b : Fin d → E → ℝ)
    (ha : ∀ i j, Qg ℝ ∞ (fun x => a x i j))
    {u : E → ℝ} (hu : Qg ℝ ∞ u) (x : E) :
    e7F a u x = -a3V a b u x +
      ∑ j, (b j x - ∑ i, aeK i (fun y => a y i j) x) * aeK j u x := by
  have hd (i j) : Jd ℝ (fun y => a y i j * aeK j u y) x :=
    ((ha i j).mul (aF7 hu j)).differentiable (by simp) x
  have hprod (i j) : aeK i (fun y => a y i j * aeK j u y) x =
      a x i j * aeK i (aeK j u) x +
        aeK i (fun y => a y i j) x * aeK j u x := by
    change (fderiv ℝ (fun y => a y i j * aeK j u y) x)
      (EuclideanSpace.single i 1) = _
    rw [fderiv_fun_mul ((ha i j).differentiable (by simp) x)
      ((aF7 hu j).differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul, aeK]
    ring
  have aqc (i) : aeK i (b9e a (fun j => aeK j u) i) x =
      ∑ j, (a x i j * aeK i (aeK j u) x +
        aeK i (fun y => a y i j) x * aeK j u x) := by
    change (fderiv ℝ (fun y => ∑ j, a y i j * aeK j u y) x)
      (EuclideanSpace.single i 1) = _
    rw [fderiv_fun_sum (fun j _ => hd i j)]
    simp only [sum_apply]
    exact Finset.sum_congr rfl (fun j _ => hprod i j)
  unfold e7F a3V
  simp_rw [aqc, Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j i =>
    aeK i (fun y => a y i j) x * aeK j u x)]
  ring
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal ContDiff
namespace Poincare
namespace Analysis
namespace Sobolev
namespace g9h
open Poincare.Analysis.Sobolev.Euclidean
open Poincare.Analysis.Sobolev.cYz
variable {d : ℕ} [NeZero d]
local notation "EuN" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private theorem aejw
    {x₀ : EuN} {R : ℝ} (hR : 0 < R) :
    ∃ χ : EuN → ℝ,
      Qg ℝ (⊤ : ℕ∞) χ ∧
      Qd χ ∧
      Set.range χ ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ Metric.closedBall x₀ R, χ x = 1) ∧
      tsupport χ ⊆ Metric.closedBall x₀ (3 * R / 2) := by
  classical
  have hδ_pos : (0 : ℝ) < R / 4 := by linarith
  have hclosed : IsClosed (Metric.closedBall x₀ R) := Metric.isClosed_closedBall
  have nCA :
      IsOpen (Metric.thickening (R / 4) (Metric.closedBall x₀ R)) :=
    isOpen_thickening
  have hsub : Metric.closedBall x₀ R ⊆
      Metric.thickening (R / 4) (Metric.closedBall x₀ R) :=
    Metric.self_subset_thickening hδ_pos _
  rcases exists_contMDiff_support_eq_eq_one_iff
      (I := modelWithCornersSelf ℝ EuN)
      (s := Metric.thickening (R / 4) (Metric.closedBall x₀ R))
      (t := Metric.closedBall x₀ R)
      nCA hclosed hsub with
    ⟨χ, dwo, kCi, aejx, aejy⟩
  have jaH :
      tsupport χ ⊆ Metric.closedBall x₀ (3 * R / 2) := by
    have h_closed : IsClosed (Metric.closedBall x₀ (3 * R / 2)) :=
      Metric.isClosed_closedBall
    rw [tsupport, aejx]
    refine closure_minimal ?_ h_closed
    intro y hy
    rw [Metric.mem_thickening_iff] at hy
    rcases hy with ⟨z, hz_mem, hyz⟩
    rw [Metric.mem_closedBall] at hz_mem ⊢
    calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle _ _ _
      _ ≤ R / 4 + R := by
          have sbQ : dist y z ≤ R / 4 := le_of_lt hyz
          linarith
      _ ≤ 3 * R / 2 := by linarith
  refine ⟨χ, contMDiff_iff_contDiff.mp dwo, ?_, kCi, ?_,
    jaH⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (x := x₀) (3 * R / 2)) ?_
    exact (subset_tsupport _).trans jaH
  · intro x hx
    exact (aejy x).1 hx
omit [NeZero d] in
private lemma aejz
    {χ : EuN → ℝ} (hχ : Qg ℝ (⊤ : ℕ∞) χ) (eGg : Qd χ)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ x : EuN, ‖iteratedFDeriv ℝ j χ x‖ ≤ C := by
  classical
  have elG : ∀ j, ∃ Cj : ℝ, 0 ≤ Cj ∧
      ∀ x : EuN, ‖iteratedFDeriv ℝ j χ x‖ ≤ Cj := by
    intro j
    have h_cont : Qo (fun x : EuN => iteratedFDeriv ℝ j χ x) :=
      hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    have h_supp : Qd (fun x : EuN => iteratedFDeriv ℝ j χ x) :=
      eGg.iteratedFDeriv (𝕜 := ℝ) j
    obtain ⟨Mj, hMj⟩ := h_supp.exists_bound_of_continuous h_cont
    exact ⟨max 0 Mj, le_max_left _ _, fun x => (hMj x).trans (le_max_right _ _)⟩
  let Cj : ℕ → ℝ := fun j => Classical.choose (elG j)
  have nCB : ∀ j, 0 ≤ Cj j := fun j => (Classical.choose_spec (elG j)).1
  have nCC : ∀ j, ∀ x : EuN, ‖iteratedFDeriv ℝ j χ x‖ ≤ Cj j := fun j =>
    (Classical.choose_spec (elG j)).2
  have h_nonempty : (Finset.range (m + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  let C : ℝ := (Finset.range (m + 1)).sup' h_nonempty Cj
  have fA4 : ∀ j ∈ Finset.range (m + 1), Cj j ≤ C := fun j hj =>
    Finset.le_sup' Cj hj
  refine ⟨C, le_trans (nCB 0)
    (fA4 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))), ?_⟩
  intro j hj x
  exact le_trans (nCC j x)
    (fA4 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
omit [NeZero d] in
private lemma aejB
    {x₀ : EuN} {R : ℝ} (hR : 0 < R)
    {χ : EuN → ℝ} (hχ : Qg ℝ (⊤ : ℕ∞) χ) (eGg : Qd χ)
    {u : EuN → ℝ} {Ω : Set EuN}
    (hball : Metric.ball x₀ (2 * R) ⊆ Ω)
    {k : ℕ} (hu : ac4 (d := d) k 2 u Ω) :
    ac4 (d := d) k 2 (fun x => χ x * u x) (Metric.ball x₀ (2 * R)) := by
  have scX : (0 : ℝ) < 2 * R := by linarith
  have ja3 : IsOpen (Metric.ball x₀ (2 * R)) := Metric.isOpen_ball
  have hp_one : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have aejC : ac4 (d := d) k 2 u (Metric.ball x₀ (2 * R)) :=
    ac4.mono_set (d := d) hp_one ja3 hball hu
  obtain ⟨C, _hC_nn, aejD⟩ :=
    aejz (d := d) hχ eGg k
  have aejE : ∀ j ≤ k, ∀ x ∈ Metric.ball x₀ (2 * R),
      ‖iteratedFDeriv ℝ j χ x‖ ≤ C := fun j hj x _ => aejD j hj x
  exact ac4.nCD (d := d) k hp_one ja3 hχ aejE aejC
private theorem nDX
    {Ω : Set EuN} (asU : IsOpen Ω) (m : ℕ) :
    ∀ (s : ℕ) {p : ℝ}, 1 ≤ p →
      d1R.IsRegular (d : ℝ) p (s + 1) →
      (d : ℝ) < ((s + 1 : ℕ) : ℝ) * p →
      ∀ {f : EuN → ℝ}, Qd f → tsupport f ⊆ Ω →
        ac4 (d := d) (m + 1 + s) (ENNReal.ofReal p) f Ω →
          ∃ q : ℝ, 1 ≤ q ∧ (d : ℝ) < q ∧
            ac4 (d := d) (m + 1) (ENNReal.ofReal q) f Ω := by
  intro s
  induction s with
  | zero =>
      intro p hp_one _hreg hkp f _hf_cpt _hf_supp hf
      have cNA : (d : ℝ) < p := by
        have : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
        rw [this, one_mul] at hkp
        exact hkp
      exact ⟨p, hp_one, cNA, by simpa using hf⟩
  | succ s ih =>
      intro p hp_one hreg hkp f g3J buG hf
      have aejF : p ≠ (d : ℝ) := hreg.nC5 (by omega)
      rcases lt_or_gt_of_ne aejF with f4A | aejG
      · have hp_pos : 0 < p := by linarith
        have hf' : ac4 (d := d) ((m + 1 + s) + 1) (ENNReal.ofReal p) f Ω := by
          have nCw : m + 1 + (s + 1) = (m + 1 + s) + 1 := by ring
          rw [nCw] at hf
          exact hf
        obtain ⟨aejH, _h_norm_p1⟩ :=
          dAw.lal (d := d) (m + 1 + s)
            hp_one f4A asU g3J buG hf'
        set p_1 : ℝ := (d : ℝ) * p / ((d : ℝ) - p) with kCB
        have hd_pos : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
        have g3M : 0 < (d : ℝ) - p := by linarith
        have aejI : p ≤ p_1 := by
          rw [kCB, le_div_iff₀ g3M]
          nlinarith [hp_pos]
        have nCX : 1 ≤ p_1 := le_trans hp_one aejI
        have aejJ : (d : ℝ) < ((s + 1 : ℕ) : ℝ) * p_1 := by
          have aejK : (d : ℝ) < ((s + 1 : ℕ) + 1 : ℝ) * p := by
            have aejL : ((s + 1 + 1 : ℕ) : ℝ) * p =
                ((s + 1 : ℕ) + 1 : ℝ) * p := by push_cast; ring
            rw [aejL] at hkp
            exact hkp
          have h_id :=
            kCv.nC4 d (s + 1) p hp_pos f4A aejK
          rw [kCB]
          exact h_id
        have aejM : d1R.IsRegular (d : ℝ) p_1 (s + 1) := by
          rw [kCB]
          exact hreg.nC6 hp_one f4A
        have aejN : ac4 (d := d) (m + 1 + s) (ENNReal.ofReal p_1) f Ω := by
          rw [kCB]; exact aejH
        exact ih nCX aejM aejJ g3J buG aejN
      · exact ⟨p, hp_one, aejG, ac4.le_of_le (by omega) hf⟩
private theorem nDY
    {x₀ : EuN} {R : ℝ} (hR : 0 < R)
    {u : EuN → ℝ} {Ω : Set EuN}
    (hball : Metric.ball x₀ (2 * R) ⊆ Ω)
    (m : ℕ) (hu : ac4 (d := d) (m + 1 + d) 2 u Ω) :
    ∃ f : EuN → ℝ,
      Qg ℝ m f ∧
      u =ᵐ[volume.restrict (Metric.ball x₀ (R / 2))] f := by
  classical
  have scX : (0 : ℝ) < 2 * R := by linarith
  have ja3 : IsOpen (Metric.ball x₀ (2 * R)) := Metric.isOpen_ball
  have hd_pos : 0 < d := NeZero.pos d
  have afHK : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  obtain ⟨χ, dwo, aejO, _hχ_range, dLn, jaI⟩ :=
    aejw (d := d) hR
  set v : EuN → ℝ := fun x => χ x * u x with eFu
  have aejP : ac4 (d := d) (m + 1 + d) 2 v (Metric.ball x₀ (2 * R)) :=
    aejB (d := d) hR dwo aejO hball hu
  have jaw : Function.support v ⊆ Function.support χ := by
    intro x hx
    have hvx : v x ≠ 0 := hx
    intro hχx
    exact hvx (by simp [eFu, hχx])
  have aejQ : tsupport v ⊆ tsupport χ := closure_mono jaw
  have nDZ : tsupport v ⊆ Metric.closedBall x₀ (3 * R / 2) :=
    aejQ.trans jaI
  have aejR :
      Metric.closedBall x₀ (3 * R / 2) ⊆ Metric.ball x₀ (2 * R) := by
    intro y hy
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    linarith
  have aejS : tsupport v ⊆ Metric.ball x₀ (2 * R) :=
    nDZ.trans aejR
  have kCj : Qd v :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (x := x₀) (3 * R / 2))
      ((subset_tsupport _).trans nDZ)
  have aejT : 1 ≤ d + 1 := by omega
  have aejU : (1 : ℝ) < 2 := by norm_num
  have aejV : (d : ℝ) < ((d + 1 : ℕ) : ℝ) * 2 := by
    have heq : ((d + 1 : ℕ) : ℝ) * 2 = (2 * (d + 1) : ℕ) := by
      push_cast; ring
    rw [heq]
    have : (d : ℝ) < (2 * (d + 1) : ℕ) := by
      push_cast; linarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]
    exact this
  obtain ⟨p₀, scY, aejW, aejX, aejY⟩ :=
    d1R.nC9
      (d : ℝ) (d + 1) aejT aejU aejV
  have aejZ : ac4 (d := d) (m + 1 + d) 2 v
      (Metric.ball x₀ (2 * R)) := aejP
  have aej0 : ENNReal.ofReal p₀ ≤ (2 : ℝ≥0∞) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.ofReal_natCast]; rfl]
    exact ENNReal.ofReal_le_ofReal aejW.le
  have aej1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p₀ := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal scY
  have aej2 : ac4 (d := d) (m + 1 + d) (ENNReal.ofReal p₀) v
      (Metric.ball x₀ (2 * R)) :=
    gus.h7A (d := d)
      (m + 1 + d) ja3 Metric.isClosed_closedBall
      ((measure_closedBall_lt_top (x := x₀) (r := 3 * R / 2)).ne)
      aej1 aej0 nDZ aejZ
  obtain ⟨q, _hq_one, aej3, aej4⟩ :=
    nDX (d := d) ja3 m d scY aejY
      aejX kCj aejS aej2
  obtain ⟨f, nD0, hf_ae⟩ :=
    dM4.k8z (d := d) (p := q)
      (x₀ := x₀) (R := 2 * R) (u := v) aej3 scX m aej4
  refine ⟨f, nD0, ?_⟩
  have aej5 : Metric.ball x₀ (2 * R / 4) = Metric.ball x₀ (R / 2) := by
    congr 1; ring
  have aej6 : u =ᵐ[volume.restrict (Metric.ball x₀ (R / 2))] v := by
    refine (ae_restrict_iff' (Metric.isOpen_ball.measurableSet)).mpr ?_
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    have aej7 : x ∈ Metric.closedBall x₀ R := by
      rw [Metric.mem_ball] at hx
      rw [Metric.mem_closedBall]
      linarith
    simp only [eFu, dLn x aej7, one_mul]
  have aej8 : v =ᵐ[volume.restrict (Metric.ball x₀ (R / 2))] f := by
    rw [← aej5]
    exact hf_ae
  exact aej6.trans aej8
private theorem aej9
    {x₀ : EuN} {R : ℝ} (hR : 0 < R)
    {u : EuN → ℝ} {Ω : Set EuN}
    (hball : Metric.ball x₀ (2 * R) ⊆ Ω)
    (hu : ∀ k : ℕ, ac4 (d := d) k 2 u Ω) :
    ∃ f : EuN → ℝ,
      Qq ℝ (∞ : WithTop ℕ∞) f (Metric.ball x₀ (R / 2)) ∧
      u =ᵐ[volume.restrict (Metric.ball x₀ (R / 2))] f := by
  classical
  have afHL : (0 : ℝ) < R / 2 := by linarith
  have aeka : IsOpen (Metric.ball x₀ (R / 2)) := Metric.isOpen_ball
  obtain ⟨f₀, aekb, scZ⟩ :=
    nDY (d := d) hR hball 0 (hu _)
  refine ⟨f₀, ?_, scZ⟩
  rw [contDiffOn_infty]
  intro m
  obtain ⟨fₘ, sc0, aekc⟩ :=
    nDY (d := d) hR hball m (hu _)
  have h_ae_eq : f₀ =ᵐ[volume.restrict (Metric.ball x₀ (R / 2))] fₘ :=
    (scZ.symm).trans aekc
  have h_eqOn : Set.EqOn f₀ fₘ (Metric.ball x₀ (R / 2)) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq h_ae_eq aeka
      aekb.continuous.continuousOn sc0.continuous.continuousOn
  refine (sc0.contDiffOn (s := Metric.ball x₀ (R / 2))).congr ?_
  intro x hx
  exact h_eqOn hx
private theorem aekd
    {u : EuN → ℝ} {Ω : Set EuN} (hΩ : IsOpen Ω)
    (hu : ∀ k : ℕ, ac4 (d := d) k 2 u Ω) {x : EuN} (hx : x ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Ω ∧
      ∃ f : EuN → ℝ,
        Qq ℝ (∞ : WithTop ℕ∞) f (Metric.ball x r) ∧
        u =ᵐ[volume.restrict (Metric.ball x r)] f := by
  classical
  obtain ⟨ρ, giT, aeke⟩ := Metric.isOpen_iff.mp hΩ x hx
  set R : ℝ := ρ / 4 with nD1
  have hR_pos : 0 < R := by rw [nD1]; linarith
  have sc1 : Metric.ball x (2 * R) ⊆ Ω := by
    intro y hy
    refine aeke ?_
    rw [Metric.mem_ball] at hy ⊢
    have h2R : 2 * R ≤ ρ := by rw [nD1]; linarith
    exact lt_of_lt_of_le hy h2R
  obtain ⟨f, nD0, hf_ae⟩ :=
    aej9 (d := d) hR_pos sc1 hu
  exact ⟨R / 2, by linarith, fun y hy => sc1 (by
    rw [Metric.mem_ball] at hy ⊢; linarith), f, nD0, hf_ae⟩
theorem tnR
    {u : EuN → ℝ} {Ω : Set EuN} (hΩ : IsOpen Ω)
    (hu : ∀ k : ℕ, ac4 (d := d) k 2 u Ω) :
    ∃ u_smooth : EuN → ℝ,
      Qq ℝ (∞ : WithTop ℕ∞) u_smooth Ω ∧
      u =ᵐ[volume.restrict Ω] u_smooth := by
  suffices h : ∃ U : EuN → ℝ, Qq ℝ ∞ U Ω ∧
      U =ᵐ[volume.restrict Ω] u from
    h.imp fun U hU => ⟨hU.1, hU.2.symm⟩
  apply Poincare.Analysis.Elliptic.fDO
  intro x hx
  obtain ⟨r, hr, hball, f, hf, hfu⟩ := aekd hΩ hu hx
  exact ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr,
    hball, f, hf, hfu.symm⟩
theorem kMf
    {u : EuN → ℝ} {Ω : Set EuN}
    (hu : ∀ x ∈ Ω, ∀ k : ℕ, ∃ V : Set EuN,
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ac4 k 2 u V) :
    ∃ U : EuN → ℝ, Qq ℝ ∞ U Ω ∧ U =ᵐ[volume.restrict Ω] u := by
  have hrep : ∀ x ∈ Ω, ∀ m : ℕ, ∃ V : Set EuN,
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ∃ f : EuN → ℝ,
        Qg ℝ m f ∧ f =ᵐ[volume.restrict V] u := by
    intro x hx m
    obtain ⟨V, hV, hxV, hVΩ, huV⟩ := hu x hx (m + 1 + d)
    obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.mp hV x hxV
    have hR : 0 < ρ / 4 := by positivity
    have hball : Metric.ball x (2 * (ρ / 4)) ⊆ V := by
      apply Set.Subset.trans (Metric.ball_subset_ball (by linarith)) hρV
    obtain ⟨f, hf, hfu⟩ := nDY hR hball m huV
    refine ⟨Metric.ball x (ρ / 4 / 2), Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity), ?_, f, hf, hfu.symm⟩
    exact ((Metric.ball_subset_ball (by linarith)).trans hball).trans hVΩ
  apply Poincare.Analysis.Elliptic.fDO
  intro x hx
  obtain ⟨V, hV, hxV, hVΩ, f, hf, hfu⟩ := hrep x hx 0
  refine ⟨V, hV, hxV, hVΩ, f, ?_, hfu⟩
  rw [contDiffOn_infty]
  intro m
  apply contDiffOn_of_locally_contDiffOn
  intro y hy
  obtain ⟨W, hW, hyW, _, g, hg, hgu⟩ := hrep y (hVΩ hy) m
  refine ⟨W, hW, hyW, ?_⟩
  have heq : Set.EqOn f g (V ∩ W) :=
    Poincare.Analysis.Elliptic.saj hV hW
      hf.continuous.continuousOn hg.continuous.continuousOn hfu hgu
  exact hg.contDiffOn.congr heq
end g9h
end Sobolev
end Analysis
end Poincare
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open Poincare.Analysis.Sobolev.Weak
namespace Poincare.Analysis.Elliptic
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem ad59
    {O : Set E} (hO : IsOpen O) {F : Fin d → E → ℝ} {f v : E → ℝ}
    {q : Fin d → E → ℝ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict O))
    (hf : MemLp f 2 (volume.restrict O))
    (hle : ∀ φ : E → ℝ, Qg ℝ (⊤ : ℕ∞) φ → Qd φ →
      tsupport φ ⊆ O → (∀ x, 0 ≤ φ x) →
      (∫ x in O, ∑ i, F i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) ≤
        ∫ x in O, f x * φ x)
    (hv : MemLp v 2 volume) (hq : ∀ i, MemLp (q i) 2 volume)
    (hwq : ∀ i, aaK i (q i) v univ)
    (hv0 : ∀ x, 0 ≤ v x) (hvc : Qd v) (hvO : tsupport v ⊆ O) :
    (∫ x in O, ∑ i, F i x * q i x) ≤ ∫ x in O, f x * v x := by
  obtain ⟨K, φ, hK, hKO, _, hφ, hφK, hφ0, hD6, nAM⟩ :=
    ad6a (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num) hv hq hwq hv0 hvc hO hvO
  have hφc (k : ℕ) : Qd (φ k) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hφK k)
  have bgL (k : ℕ) : MemLp (φ k) 2 (volume.restrict O) :=
    ((hφ k).continuous.memLp_of_hasCompactSupport (hφc k)).restrict O
  have eIr (k : ℕ) (i : Fin d) :
      MemLp (fun x => fderiv ℝ (φ k) x (EuclideanSpace.single i 1))
        2 (volume.restrict O) := by
    have hdφ := ((hφ k).fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply
      (contDiff_const (c := EuclideanSpace.single i (1 : ℝ)))
    exact (hdφ.continuous.memLp_of_hasCompactSupport
      ((hφc k).fderiv_apply (𝕜 := ℝ) _)).restrict O
  have arT {a : ℕ → E → ℝ}
      (ha : Tendsto (fun k => eLpNorm (a k) 2 volume) atTop (𝓝 0)) :
      Tendsto (fun k => eLpNorm (a k) 2 (volume.restrict O)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha (fun _ => bot_le)
      (fun k => eLpNorm_mono_measure (a k) Measure.restrict_le_self)
  have hlim (i : Fin d) : Tendsto
      (fun k => ∫ x in O, F i x * fderiv ℝ (φ k) x (EuclideanSpace.single i 1))
      atTop (𝓝 (∫ x in O, F i x * q i x)) :=
    kBK (hF i) ((hq i).restrict O)
      (fun k => eIr k i) (arT (nAM i))
  have hleft : Tendsto
      (fun k => ∫ x in O, ∑ i, F i x * fderiv ℝ (φ k) x (EuclideanSpace.single i 1))
      atTop (𝓝 (∫ x in O, ∑ i, F i x * q i x)) := by
    have eYe : (∫ x in O, ∑ i, F i x * q i x) =
        ∑ i, ∫ x in O, F i x * q i x := by
      simpa using integral_finsetSum Finset.univ
        (fun i _ => (hF i).integrable_mul ((hq i).restrict O))
    rw [eYe]
    convert tendsto_finsetSum Finset.univ (fun i _ => hlim i) using 1
    ext k
    simpa using integral_finsetSum Finset.univ
      (fun i _ => (hF i).integrable_mul (eIr k i))
  have hright := kBK hf (hv.restrict O) bgL
    (arT hD6)
  exact le_of_tendsto_of_tendsto hleft hright <|
    Filter.Eventually.of_forall fun k => hle _ (hφ k) (hφc k) ((hφK k).trans hKO) (hφ0 k)
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal ContDiff
namespace Poincare.ODE.aOT
section aeEm
variable {G : Type*} [Qn G] [Qx ℝ G] [Qw G]
theorem shk
    {A : ℝ → (G →L[ℝ] G)} {c T M : ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (arH : Qi A (Icc (c - T) (c + T)))
    (aEJ : ∀ t ∈ Icc (c - T) (c + T), ‖A t‖ ≤ M)
    (Y_c : G) :
    ∃ Z : ℝ → G, Z c = Y_c ∧
      ∀ t ∈ Icc (c - T) (c + T), Qj Z (A t (Z t))
        (Icc (c - T) (c + T)) t :=
  aeEg (A := A) (h₀ := c) (T := T) (M := M)
    hT hM hMT arH aEJ Y_c
omit [Qw G] in
private theorem nG9
    {f g : ℝ → G} {A : ℝ → (G →L[ℝ] G)} {α t₁ β : ℝ}
    (gjp : α ≤ t₁) (gjq : t₁ ≤ β)
    (hf : ∀ t ∈ Icc α t₁, Qj f (A t (f t)) (Icc α t₁) t)
    (hg : ∀ t ∈ Icc t₁ β, Qj g (A t (g t)) (Icc t₁ β) t)
    (el8 : f t₁ = g t₁) :
    let Z : ℝ → G := fun t => if t ≤ t₁ then f t else g t
    Z t₁ = f t₁ ∧
      ∀ t ∈ Icc α β, Qj Z (A t (Z t)) (Icc α β) t := by
  intro Z
  have jb4 : Z t₁ = f t₁ := by simp [Z]
  refine ⟨jb4, ?_⟩
  have jb5 : ∀ t, t ≤ t₁ → Z t = f t := by
    intro t ht; simp [Z, ht]
  have jb6 : ∀ t, t₁ ≤ t → Z t = g t := by
    intro t ht
    by_cases dOh : t ≤ t₁
    · have : t = t₁ := le_antisymm dOh ht
      simp [Z, this, el8]
    · simp [Z, dOh]
  intro t ht
  have hunion : Icc α t₁ ∪ Icc t₁ β = Icc α β :=
    Set.Icc_union_Icc_eq_Icc gjp gjq
  rcases le_total t t₁ with dOh | eCm
  · have nHa : t ∈ Icc α t₁ := ⟨ht.1, dOh⟩
    have nHb : Qj f (A t (f t)) (Icc α t₁) t := hf t nHa
    have nHc : EqOn Z f (Icc α t₁) := fun s hs => jb5 s hs.2
    have kDH : Qj Z (A t (f t)) (Icc α t₁) t :=
      nHb.congr (fun s hs => nHc hs) (jb5 t dOh)
    by_cases hteq : t = t₁
    · subst hteq
      have nHd : t ∈ Icc t β := ⟨le_rfl, gjq⟩
      have jb7 : Qj g (A t (g t)) (Icc t β) t := hg t nHd
      have nHe : EqOn Z g (Icc t β) := fun s hs => jb6 s hs.1
      have kDI : Qj Z (A t (g t)) (Icc t β) t :=
        jb7.congr (fun s hs => nHe hs) (jb6 t le_rfl)
      have jb8 : Z t = f t := jb4
      have nHf : A t (Z t) = A t (f t) := by rw [jb8]
      have nHg : A t (Z t) = A t (g t) := by rw [jb8, el8]
      have nHh : Qj Z (A t (Z t)) (Icc α t) t := by
        rw [nHf]; exact kDH
      have nHi : Qj Z (A t (Z t)) (Icc t β) t := by
        rw [nHg]; exact kDI
      have := (nHh).union nHi
      rwa [hunion] at this
    · have bLf : t < t₁ := lt_of_le_of_ne dOh hteq
      have nHj : A t (Z t) = A t (f t) := by rw [jb5 t dOh]
      have shl : Qj Z (A t (Z t)) (Icc α t₁) t := by
        rw [nHj]; exact kDH
      have nHk : 𝓝[Icc α β] t = 𝓝[Icc α t₁] t := by
        apply le_antisymm
        · rw [nhdsWithin_le_iff]
          have shm : Iic t₁ ∈ 𝓝 t := Iic_mem_nhds bLf
          have : Iic t₁ ∈ 𝓝[Icc α β] t := mem_nhdsWithin_of_mem_nhds shm
          have h_inter : Icc α β ∩ Iic t₁ = Icc α t₁ := by
            ext s; constructor
            · intro ⟨h1, h2⟩; exact ⟨h1.1, h2⟩
            · intro ⟨h1, h2⟩; exact ⟨⟨h1, le_trans h2 gjq⟩, h2⟩
          have := inter_mem_nhdsWithin (Icc α β) shm
          rw [h_inter] at this; exact this
        · exact nhdsWithin_mono _ (Icc_subset_Icc_right gjq)
      rw [HasDerivWithinAt, nHk.symm] at shl
      exact shl
  · have nHd : t ∈ Icc t₁ β := ⟨eCm, ht.2⟩
    have jb7 : Qj g (A t (g t)) (Icc t₁ β) t := hg t nHd
    have nHe : EqOn Z g (Icc t₁ β) := fun s hs => jb6 s hs.1
    have kDI : Qj Z (A t (g t)) (Icc t₁ β) t :=
      jb7.congr (fun s hs => nHe hs) (jb6 t eCm)
    by_cases hteq : t = t₁
    · subst hteq
      have nHa : t ∈ Icc α t := ⟨gjp, le_rfl⟩
      have nHb : Qj f (A t (f t)) (Icc α t) t := hf t nHa
      have nHc : EqOn Z f (Icc α t) := fun s hs => jb5 s hs.2
      have kDH : Qj Z (A t (f t)) (Icc α t) t :=
        nHb.congr (fun s hs => nHc hs) (jb5 t le_rfl)
      have jb8 : Z t = f t := jb4
      have nHf : A t (Z t) = A t (f t) := by rw [jb8]
      have nHg : A t (Z t) = A t (g t) := by rw [jb8, el8]
      have nHh : Qj Z (A t (Z t)) (Icc α t) t := by
        rw [nHf]; exact kDH
      have nHi : Qj Z (A t (Z t)) (Icc t β) t := by
        rw [nHg]; exact kDI
      have := (nHh).union nHi
      rwa [hunion] at this
    · have aKg : t₁ < t := lt_of_le_of_ne eCm (Ne.symm hteq)
      have nHj : A t (Z t) = A t (g t) := by rw [jb6 t eCm]
      have shn : Qj Z (A t (Z t)) (Icc t₁ β) t := by
        rw [nHj]; exact kDI
      have nHk : 𝓝[Icc α β] t = 𝓝[Icc t₁ β] t := by
        apply le_antisymm
        · rw [nhdsWithin_le_iff]
          have aeEn : Ici t₁ ∈ 𝓝 t := Ici_mem_nhds aKg
          have h_inter : Icc α β ∩ Ici t₁ = Icc t₁ β := by
            ext s; constructor
            · intro ⟨h1, h2⟩; exact ⟨h2, h1.2⟩
            · intro ⟨h1, h2⟩; exact ⟨⟨le_trans gjp h1, h2⟩, h1⟩
          have := inter_mem_nhdsWithin (Icc α β) aeEn
          rw [h_inter] at this; exact this
        · exact nhdsWithin_mono _ (Icc_subset_Icc_left gjp)
      rw [HasDerivWithinAt, nHk.symm] at shn
      exact shn
private theorem aeEo
    {A : ℝ → (G →L[ℝ] G)} {h₀ M T B : ℝ}
    (cqv : 0 < T) (aRD : 0 ≤ M) (hMT : M * T < 1)
    (arH : Qi A (Icc (h₀ - T) (h₀ + B + T)))
    (aEJ : ∀ t ∈ Icc (h₀ - T) (h₀ + B + T), ‖A t‖ ≤ M)
    (Y₀ : G) :
    ∀ n : ℕ, (n : ℝ) * T ≤ B →
      ∃ Z : ℝ → G, Z h₀ = Y₀ ∧
        ∀ t ∈ Icc h₀ (h₀ + (n : ℝ) * T),
          Qj Z (A t (Z t)) (Icc h₀ (h₀ + (n : ℝ) * T)) t := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨fun _ => Y₀, rfl, fun t ht => ?_⟩
    simp only [Nat.cast_zero, zero_mul, add_zero] at ht ⊢
    have hsub : (Icc h₀ h₀).Subsingleton := by
      intro x hx y hy
      have hx_eq : x = h₀ := le_antisymm hx.2 hx.1
      have hy_eq : y = h₀ := le_antisymm hy.2 hy.1
      rw [hx_eq, hy_eq]
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    exact HasFDerivWithinAt.of_finite hsub.finite
  | succ k ih =>
    intro hkT
    have nHl : (k : ℝ) * T ≤ B := by
      have : ((k : ℝ) + 1) * T = (k : ℝ) * T + T := by ring
      push_cast at hkT
      linarith [cqv]
    obtain ⟨Z_k, kDJ, nHm⟩ := ih nHl
    set c : ℝ := h₀ + (k : ℝ) * T + T with hc_def
    have sho : Icc (c - T) (c + T) ⊆ Icc (h₀ - T) (h₀ + B + T) := by
      intro s hs
      refine ⟨?_, ?_⟩
      · have : h₀ - T ≤ c - T := by
          rw [hc_def]; have kDK : (0 : ℝ) ≤ k * T := by positivity
          linarith
        linarith [hs.1]
      · have : c + T ≤ h₀ + B + T := by
          rw [hc_def]; have h_step : (↑k + 1) * T ≤ B := by push_cast at hkT; exact hkT
          have : (k : ℝ) * T + T + T = ((k : ℝ) + 1) * T + T := by ring
          linarith
        linarith [hs.2]
    have afJD : Qi A (Icc (c - T) (c + T)) := arH.mono sho
    have afJE : ∀ t ∈ Icc (c - T) (c + T), ‖A t‖ ≤ M :=
      fun t ht => aEJ t (sho ht)
    set Y_c : G := Z_k (h₀ + (k : ℝ) * T) with shp
    have afJF : h₀ + (k : ℝ) * T ∈ Icc (c - T) (c + T) := by
      rw [hc_def]; refine ⟨by linarith, by linarith [cqv]⟩
    set t₁ : ℝ := h₀ + (k : ℝ) * T with gjr
    have jb9 : Icc (t₁ - T) (t₁ + T) ⊆ Icc (h₀ - T) (h₀ + B + T) := by
      intro s hs
      refine ⟨?_, ?_⟩
      · have : h₀ - T ≤ t₁ - T := by
          rw [gjr]; have kDK : (0 : ℝ) ≤ k * T := by positivity
          linarith
        linarith [hs.1]
      · have : t₁ + T ≤ h₀ + B + T := by
          rw [gjr]; have h_step : (↑k + 1) * T ≤ B := by push_cast at hkT; exact hkT
          have : (k : ℝ) * T + T = ((k : ℝ) + 1) * T := by ring
          linarith
        linarith [hs.2]
    have nHn : Qi A (Icc (t₁ - T) (t₁ + T)) := arH.mono jb9
    have nHo : ∀ t ∈ Icc (t₁ - T) (t₁ + T), ‖A t‖ ≤ M :=
      fun t ht => aEJ t (jb9 ht)
    obtain ⟨c6L, jca, nHp⟩ :=
      shk cqv aRD hMT nHn nHo Y_c
    have aeEp : ∀ t ∈ Icc t₁ (t₁ + T),
        Qj c6L (A t (c6L t)) (Icc t₁ (t₁ + T)) t := by
      intro t ht
      have nHq : t ∈ Icc (t₁ - T) (t₁ + T) :=
        ⟨by linarith [ht.1, cqv], ht.2⟩
      have hd : Qj c6L (A t (c6L t)) (Icc (t₁ - T) (t₁ + T)) t :=
        nHp t nHq
      exact hd.mono (Icc_subset_Icc_left (by linarith [cqv]))
    have el8 : Z_k t₁ = c6L t₁ := by
      rw [jca]
    have aeEr : ∀ t ∈ Icc h₀ t₁,
        Qj Z_k (A t (Z_k t)) (Icc h₀ t₁) t := by
      intro t ht
      exact nHm t ht
    have aeEs : t₁ ≤ t₁ + T := by linarith [cqv]
    have shq : h₀ ≤ t₁ := by
      change h₀ ≤ h₀ + (k : ℝ) * T
      have kDK : (0 : ℝ) ≤ k * T := mul_nonneg (Nat.cast_nonneg _) cqv.le
      linarith
    have jcb :=
      nG9 (f := Z_k) (g := c6L) (A := A)
        (α := h₀) (t₁ := t₁) (β := t₁ + T) shq aeEs
        aeEr aeEp el8
    set Z : ℝ → G := fun t => if t ≤ t₁ then Z_k t else c6L t with el0
    obtain ⟨jb4, cXM⟩ := jcb
    have dLx : Z h₀ = Y₀ := by
      simp [Z, shq, kDJ]
    have afJG : h₀ + ((k : ℝ) + 1) * T = t₁ + T := by
      rw [gjr]; ring
    refine ⟨Z, dLx, fun t ht => ?_⟩
    have aeEt : h₀ + ((k : ℕ) + 1 : ℝ) * T = t₁ + T := by
      change h₀ + ((k : ℝ) + 1) * T = (h₀ + (k : ℝ) * T) + T; ring
    have jcc : h₀ + (↑(k + 1) : ℝ) * T = t₁ + T := by
      have : (↑(k + 1) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      rw [this]; exact aeEt
    have nHr : t ∈ Icc h₀ (t₁ + T) := by
      rcases ht with ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [jcc] at h2; exact h2
    have hd := cXM t nHr
    have nHs : Icc h₀ (t₁ + T) = Icc h₀ (h₀ + (↑(k + 1) : ℝ) * T) := by
      rw [jcc]
    rw [nHs] at hd
    exact hd
private theorem aeEu
    {A : ℝ → (G →L[ℝ] G)} {h₀ M T B : ℝ}
    (cqv : 0 < T) (aRD : 0 ≤ M) (hMT : M * T < 1)
    (arH : Qi A (Icc (h₀ - B - T) (h₀ + T)))
    (aEJ : ∀ t ∈ Icc (h₀ - B - T) (h₀ + T), ‖A t‖ ≤ M)
    (Y₀ : G) :
    ∀ n : ℕ, (n : ℝ) * T ≤ B →
      ∃ Z : ℝ → G, Z h₀ = Y₀ ∧
        ∀ t ∈ Icc (h₀ - (n : ℝ) * T) h₀,
          Qj Z (A t (Z t)) (Icc (h₀ - (n : ℝ) * T) h₀) t := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨fun _ => Y₀, rfl, fun t ht => ?_⟩
    simp only [Nat.cast_zero, zero_mul, sub_zero] at ht ⊢
    have hsub : (Icc h₀ h₀).Subsingleton := by
      intro x hx y hy
      have hx_eq : x = h₀ := le_antisymm hx.2 hx.1
      have hy_eq : y = h₀ := le_antisymm hy.2 hy.1
      rw [hx_eq, hy_eq]
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    exact HasFDerivWithinAt.of_finite hsub.finite
  | succ k ih =>
    intro hkT
    have nHl : (k : ℝ) * T ≤ B := by
      have : ((k : ℝ) + 1) * T = (k : ℝ) * T + T := by ring
      push_cast at hkT
      linarith [cqv]
    obtain ⟨Z_k, kDJ, nHm⟩ := ih nHl
    set t₁ : ℝ := h₀ - (k : ℝ) * T with gjr
    have jb9 : Icc (t₁ - T) (t₁ + T) ⊆ Icc (h₀ - B - T) (h₀ + T) := by
      intro s hs
      refine ⟨?_, ?_⟩
      · have : h₀ - B - T ≤ t₁ - T := by
          rw [gjr]; have h_step : (↑k + 1) * T ≤ B := by push_cast at hkT; exact hkT
          have : (k : ℝ) * T + T = ((k : ℝ) + 1) * T := by ring
          linarith
        linarith [hs.1]
      · have : t₁ + T ≤ h₀ + T := by
          rw [gjr]; have kDK : (0 : ℝ) ≤ k * T := mul_nonneg (Nat.cast_nonneg _) cqv.le
          linarith
        linarith [hs.2]
    have nHn : Qi A (Icc (t₁ - T) (t₁ + T)) := arH.mono jb9
    have nHo : ∀ t ∈ Icc (t₁ - T) (t₁ + T), ‖A t‖ ≤ M :=
      fun t ht => aEJ t (jb9 ht)
    set Y_c : G := Z_k t₁ with shp
    obtain ⟨c6L, jca, nHp⟩ :=
      shk cqv aRD hMT nHn nHo Y_c
    have aeEv : ∀ t ∈ Icc (t₁ - T) t₁,
        Qj c6L (A t (c6L t)) (Icc (t₁ - T) t₁) t := by
      intro t ht
      have nHq : t ∈ Icc (t₁ - T) (t₁ + T) :=
        ⟨ht.1, by linarith [ht.2, cqv]⟩
      have hd : Qj c6L (A t (c6L t)) (Icc (t₁ - T) (t₁ + T)) t :=
        nHp t nHq
      exact hd.mono (Icc_subset_Icc_right (by linarith [cqv]))
    have el8 : c6L t₁ = Z_k t₁ := jca
    have aeEw : ∀ t ∈ Icc t₁ h₀,
        Qj Z_k (A t (Z_k t)) (Icc t₁ h₀) t := by
      intro t ht
      exact nHm t ht
    have shr : t₁ ≤ h₀ := by
      change h₀ - (k : ℝ) * T ≤ h₀
      have kDK : (0 : ℝ) ≤ k * T := mul_nonneg (Nat.cast_nonneg _) cqv.le
      linarith
    have aeEx : t₁ - T ≤ t₁ := by linarith [cqv]
    have jcb :=
      nG9 (f := c6L) (g := Z_k) (A := A)
        (α := t₁ - T) (t₁ := t₁) (β := h₀) aeEx shr
        aeEv aeEw el8
    set Z : ℝ → G := fun t => if t ≤ t₁ then c6L t else Z_k t with el0
    obtain ⟨jb4, cXM⟩ := jcb
    have dLx : Z h₀ = Y₀ := by
      by_cases h : h₀ ≤ t₁
      · have h_eq : h₀ = t₁ := le_antisymm h shr
        have aeEy : c6L t₁ = Y₀ := by rw [shp] at jca
                                      rw [jca, ← h_eq, kDJ]
        simp only [Z, h, ↓reduceIte]
        rw [h_eq]; exact aeEy
      · rw [not_le] at h
        simp only [Z, not_le.mpr h, ↓reduceIte, kDJ]
    have jcc : h₀ - (↑(k + 1) : ℝ) * T = t₁ - T := by
      rw [gjr]; push_cast; ring
    refine ⟨Z, dLx, fun t ht => ?_⟩
    have nHr : t ∈ Icc (t₁ - T) h₀ := by
      rcases ht with ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [jcc] at h1; exact h1
    have hd := cXM t nHr
    have nHs : Icc (t₁ - T) h₀ = Icc (h₀ - (↑(k + 1) : ℝ) * T) h₀ := by
      rw [jcc]
    rw [nHs] at hd
    exact hd
private theorem aeEz
    {A : ℝ → (G →L[ℝ] G)} {a b α β h₀ : ℝ}
    (fcg : a < α) (g39 : β < b)
    (gjp : α ≤ h₀) (gjq : h₀ ≤ β)
    (arH : Qi A (Ioo a b))
    (Y₀ : G) :
    ∃ Z : ℝ → G, Z h₀ = Y₀ ∧
      ∀ t ∈ Icc α β, Qj Z (A t (Z t)) (Icc α β) t := by
  set α'' : ℝ := (a + α) / 2 with shs
  set β'' : ℝ := (β + b) / 2 with sht
  have aeEA : a < α'' := by rw [shs]; linarith
  have afJH : α'' < α := by rw [shs]; linarith
  have aeEB : β'' < b := by rw [sht]; linarith
  have afJI : β < β'' := by rw [sht]; linarith
  have h_subset : Icc α'' β'' ⊆ Ioo a b := fun s hs =>
    ⟨lt_of_lt_of_le aeEA hs.1, lt_of_le_of_lt hs.2 aeEB⟩
  have aeEC : α'' ≤ β'' := by linarith [gjp.trans gjq]
  have afJJ : α'' < β'' := by linarith [gjp.trans gjq]
  have hcont' : Qi A (Icc α'' β'') := arH.mono h_subset
  have jb3 : Qi (fun t => ‖A t‖) (Icc α'' β'') :=
    continuous_norm.comp_continuousOn hcont'
  have bxj : Ql (Icc α'' β'') := isCompact_Icc
  have hne : (Icc α'' β'').Nonempty := ⟨α'', left_mem_Icc.mpr aeEC⟩
  rcases bxj.exists_isMaxOn hne jb3 with ⟨aeED, _, nGg⟩
  set M : ℝ := ‖A aeED‖ with hM_def
  have aRD : 0 ≤ M := norm_nonneg _
  have g4g : ∀ t ∈ Icc α'' β'', ‖A t‖ ≤ M := fun t ht => nGg ht
  set T : ℝ := 1 / (2 * (M + 1)) with fA8
  have cqv : 0 < T := by
    rw [fA8]; positivity
  have hMT : M * T < 1 := by
    have aeEE : 0 < 2 * (M + 1) := by positivity
    have aeEF : T = 1 / (2 * (M + 1)) := fA8
    rw [aeEF]
    have : M * (1 / (2 * (M + 1))) = M / (2 * (M + 1)) := by ring
    rw [this, div_lt_one aeEE]
    have aeEG : M ≤ M + 1 := by linarith
    calc M = M * 1 := (mul_one _).symm
      _ ≤ (M + 1) * 1 := mul_le_mul_of_nonneg_right aeEG zero_le_one
      _ < 2 * (M + 1) := by linarith
  set δ_R : ℝ := (β'' - β) / 2 with shu
  set δ_L : ℝ := (α - α'') / 2 with shv
  have aeEH : 0 < δ_R := by rw [shu]; linarith
  have aeEI : 0 < δ_L := by rw [shv]; linarith
  set T' : ℝ := min T (min δ_R δ_L) with kDL
  have fBr : 0 < T' := by
    rw [kDL]; exact lt_min cqv (lt_min aeEH aeEI)
  have aeEJ : T' ≤ T := by rw [kDL]; exact min_le_left _ _
  have afJK : T' ≤ δ_R := by
    rw [kDL]; exact (min_le_right _ _).trans (min_le_left _ _)
  have afJL : T' ≤ δ_L := by
    rw [kDL]; exact (min_le_right _ _).trans (min_le_right _ _)
  have shw : M * T' < 1 := by
    have : M * T' ≤ M * T := mul_le_mul_of_nonneg_left aeEJ aRD
    linarith
  set B_R : ℝ := β - h₀ with nHt
  set B_L : ℝ := h₀ - α with nHu
  have aeEK : 0 ≤ B_R := by rw [nHt]; linarith
  have aeEL : 0 ≤ B_L := by rw [nHu]; linarith
  set n_R : ℕ := ⌈B_R / T'⌉₊ with shx
  have aeEM : B_R ≤ (n_R : ℝ) * T' := by
    rw [shx]
    have := Nat.le_ceil (B_R / T')
    have h_div : B_R / T' * T' = B_R := by
      field_simp
    calc B_R = B_R / T' * T' := h_div.symm
      _ ≤ (⌈B_R / T'⌉₊ : ℝ) * T' := mul_le_mul_of_nonneg_right this fBr.le
  have afJM : (n_R : ℝ) * T' ≤ B_R + T' := by
    rw [shx]
    have cOq := Nat.ceil_lt_add_one (a := B_R / T') (div_nonneg aeEK fBr.le)
    have : (⌈B_R / T'⌉₊ : ℝ) ≤ B_R / T' + 1 := le_of_lt cOq
    calc (⌈B_R / T'⌉₊ : ℝ) * T' ≤ (B_R / T' + 1) * T' :=
          mul_le_mul_of_nonneg_right this fBr.le
      _ = B_R / T' * T' + T' := by ring
      _ = B_R + T' := by field_simp
  set n_L : ℕ := ⌈B_L / T'⌉₊ with shy
  have aeEN : B_L ≤ (n_L : ℝ) * T' := by
    rw [shy]
    have := Nat.le_ceil (B_L / T')
    have h_div : B_L / T' * T' = B_L := by field_simp
    calc B_L = B_L / T' * T' := h_div.symm
      _ ≤ (⌈B_L / T'⌉₊ : ℝ) * T' := mul_le_mul_of_nonneg_right this fBr.le
  have afJN : (n_L : ℝ) * T' ≤ B_L + T' := by
    rw [shy]
    have cOq := Nat.ceil_lt_add_one (a := B_L / T') (div_nonneg aeEL fBr.le)
    have : (⌈B_L / T'⌉₊ : ℝ) ≤ B_L / T' + 1 := le_of_lt cOq
    calc (⌈B_L / T'⌉₊ : ℝ) * T' ≤ (B_L / T' + 1) * T' :=
          mul_le_mul_of_nonneg_right this fBr.le
      _ = B_L / T' * T' + T' := by ring
      _ = B_L + T' := by field_simp
  have aeEO : h₀ + (n_R : ℝ) * T' + T' ≤ β'' := by
    have : (n_R : ℝ) * T' + T' ≤ B_R + 2 * T' := by linarith
    have h1 : h₀ + (B_R + 2 * T') = β + 2 * T' := by rw [nHt]; ring
    have h2 : β + 2 * T' ≤ β + 2 * δ_R := by linarith
    have h3 : β + 2 * δ_R = β'' := by rw [shu]; ring
    linarith
  have aeEP : α'' ≤ h₀ - (n_L : ℝ) * T' - T' := by
    have h1 : (n_L : ℝ) * T' + T' ≤ B_L + 2 * T' := by linarith
    have h2 : h₀ - (B_L + 2 * T') = α - 2 * T' := by rw [nHu]; ring
    have h3 : α - 2 * T' ≥ α - 2 * δ_L := by linarith
    have h4 : α - 2 * δ_L = α'' := by rw [shv]; ring
    linarith
  have shz : Icc (h₀ - T') (h₀ + (n_R : ℝ) * T' + T') ⊆ Icc α'' β'' := by
    intro s hs
    refine ⟨?_, ?_⟩
    · have : α'' ≤ h₀ - T' := by
        have afJO : h₀ - (n_L : ℝ) * T' - T' ≤ h₀ - T' := by
          have : (0 : ℝ) ≤ (n_L : ℝ) * T' := by positivity
          linarith
        linarith
      linarith [hs.1]
    · linarith [hs.2, aeEO]
  have aeEQ : Qi A (Icc (h₀ - T') (h₀ + (n_R : ℝ) * T' + T')) :=
    hcont'.mono shz
  have aeER : ∀ t ∈ Icc (h₀ - T') (h₀ + (n_R : ℝ) * T' + T'), ‖A t‖ ≤ M :=
    fun t ht => g4g t (shz ht)
  obtain ⟨Z_R, aeES, aeET⟩ :=
    aeEo (A := A) (h₀ := h₀) (M := M) (T := T')
      (B := (n_R : ℝ) * T') fBr aRD shw aeEQ aeER Y₀ n_R le_rfl
  have shA : Icc (h₀ - (n_L : ℝ) * T' - T') (h₀ + T') ⊆ Icc α'' β'' := by
    intro s hs
    refine ⟨?_, ?_⟩
    · linarith [hs.1, aeEP]
    · have : h₀ + T' ≤ β'' := by
        have afJP : h₀ + T' ≤ h₀ + (n_R : ℝ) * T' + T' := by
          have : (0 : ℝ) ≤ (n_R : ℝ) * T' := by positivity
          linarith
        linarith
      linarith [hs.2]
  have aeEU : Qi A (Icc (h₀ - (n_L : ℝ) * T' - T') (h₀ + T')) :=
    hcont'.mono shA
  have aeEV : ∀ t ∈ Icc (h₀ - (n_L : ℝ) * T' - T') (h₀ + T'), ‖A t‖ ≤ M :=
    fun t ht => g4g t (shA ht)
  obtain ⟨Z_L, shB, aeEW⟩ :=
    aeEu (A := A) (h₀ := h₀) (M := M) (T := T')
      (B := (n_L : ℝ) * T') fBr aRD shw aeEU aeEV Y₀ n_L le_rfl
  have el8 : Z_L h₀ = Z_R h₀ := by rw [shB, aeES]
  have aeEX : h₀ - (n_L : ℝ) * T' ≤ h₀ := by
    have h : (0 : ℝ) ≤ (n_L : ℝ) * T' := by positivity
    linarith
  have aeEY : h₀ ≤ h₀ + (n_R : ℝ) * T' := by
    have h : (0 : ℝ) ≤ (n_R : ℝ) * T' := by positivity
    linarith
  have jcb := nG9
    (f := Z_L) (g := Z_R) (A := A)
    (α := h₀ - (n_L : ℝ) * T') (t₁ := h₀) (β := h₀ + (n_R : ℝ) * T')
    aeEX aeEY aeEW aeET el8
  set Z : ℝ → G := fun t => if t ≤ h₀ then Z_L t else Z_R t with el0
  obtain ⟨afJQ, aeEZ⟩ := jcb
  have dLx : Z h₀ = Y₀ := by
    simp only [Z, le_refl, ↓reduceIte, shB]
  refine ⟨Z, dLx, ?_⟩
  have aeE0 : h₀ - (n_L : ℝ) * T' ≤ α := by
    have : (n_L : ℝ) * T' ≥ B_L := aeEN
    have afJR : h₀ - B_L = α := by rw [nHu]; ring
    linarith
  have aeE1 : β ≤ h₀ + (n_R : ℝ) * T' := by
    have : (n_R : ℝ) * T' ≥ B_R := aeEM
    have afJS : h₀ + B_R = β := by rw [nHt]; ring
    linarith
  have shC : Icc α β ⊆ Icc (h₀ - (n_L : ℝ) * T') (h₀ + (n_R : ℝ) * T') := fun s hs =>
    ⟨le_trans aeE0 hs.1, le_trans hs.2 aeE1⟩
  intro t ht
  have ht' : t ∈ Icc (h₀ - (n_L : ℝ) * T') (h₀ + (n_R : ℝ) * T') := shC ht
  have hd := aeEZ t ht'
  exact hd.mono shC
theorem nGc
    {F G : Type*} [Qn F]
    [Qn G] [Qx ℝ G] [Qw G]
    {A : F → ℝ → (G →L[ℝ] G)} {h₀ : ℝ} {Z₀ : F → G}
    {a b : ℝ} (aJq : h₀ ∈ Set.Ioo a b)
    {U : Set F}
    (arH : Qi (Function.uncurry A) (U ×ˢ Set.Ioo a b))
    {x : F} (hx : x ∈ U) :
    g4c A a b h₀ Z₀ x := by
  classical
  have shD : Qi (A x) (Ioo a b) :=
    ContinuousOn.uncurry_left (a := x) (sα := U) (sβ := Ioo a b) hx arH
  have hh0a : a < h₀ := aJq.1
  have hh0b : h₀ < b := aJq.2
  let α : ℕ → ℝ := fun n => a + (h₀ - a) / ((n : ℝ) + 2)
  let β : ℕ → ℝ := fun n => b - (b - h₀) / ((n : ℝ) + 2)
  have hden : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 2 := fun n => by positivity
  have shE : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 2 := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
  have jbN : ∀ n, a < α n := fun n => by
    change a < a + (h₀ - a) / ((n : ℝ) + 2)
    have h : 0 < (h₀ - a) / ((n : ℝ) + 2) := div_pos (by linarith) (hden n)
    linarith
  have jbO : ∀ n, β n < b := fun n => by
    change b - (b - h₀) / ((n : ℝ) + 2) < b
    have h : 0 < (b - h₀) / ((n : ℝ) + 2) := div_pos (by linarith) (hden n)
    linarith
  have aeE2 : ∀ n, α n ≤ h₀ := fun n => by
    change a + (h₀ - a) / ((n : ℝ) + 2) ≤ h₀
    have h : (h₀ - a) / ((n : ℝ) + 2) ≤ h₀ - a := by
      rw [div_le_iff₀ (hden n)]
      calc h₀ - a = (h₀ - a) * 1 := (mul_one _).symm
        _ ≤ (h₀ - a) * ((n : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left (shE n) (by linarith)
    linarith
  have aeE3 : ∀ n, h₀ ≤ β n := fun n => by
    change h₀ ≤ b - (b - h₀) / ((n : ℝ) + 2)
    have h : (b - h₀) / ((n : ℝ) + 2) ≤ b - h₀ := by
      rw [div_le_iff₀ (hden n)]
      calc b - h₀ = (b - h₀) * 1 := (mul_one _).symm
        _ ≤ (b - h₀) * ((n : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left (shE n) (by linarith)
    linarith
  have h_exists : ∀ n : ℕ, ∃ Z : ℝ → G, Z h₀ = Z₀ x ∧
      ∀ t ∈ Icc (α n) (β n), Qj Z (A x t (Z t)) (Icc (α n) (β n)) t :=
    fun n => aeEz
      (jbN n) (jbO n) (aeE2 n) (aeE3 n) shD (Z₀ x)
  choose Zn nHx nHy using h_exists
  have shF : ∀ k₁ k₂, k₁ ≤ k₂ → α k₂ ≤ α k₁ := by
    intro k₁ k₂ hk
    change a + (h₀ - a) / ((k₂ : ℝ) + 2) ≤ a + (h₀ - a) / ((k₁ : ℝ) + 2)
    have h_le : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) + 2 := by exact_mod_cast by linarith
    have hd2 : (h₀ - a) / ((k₂ : ℝ) + 2) ≤ (h₀ - a) / ((k₁ : ℝ) + 2) :=
      div_le_div_of_nonneg_left (by linarith) (hden k₁) h_le
    linarith
  have shG : ∀ k₁ k₂, k₁ ≤ k₂ → β k₁ ≤ β k₂ := by
    intro k₁ k₂ hk
    change b - (b - h₀) / ((k₁ : ℝ) + 2) ≤ b - (b - h₀) / ((k₂ : ℝ) + 2)
    have h_le : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) + 2 := by exact_mod_cast by linarith
    have hd2 : (b - h₀) / ((k₂ : ℝ) + 2) ≤ (b - h₀) / ((k₁ : ℝ) + 2) :=
      div_le_div_of_nonneg_left (by linarith) (hden k₁) h_le
    linarith
  have h_unique : ∀ n m : ℕ, ∀ s ∈ Ioo (α (min n m)) (β (min n m)),
      Zn n s = Zn m s := by
    intro n m s aeE4
    set N := min n m
    have shH : α n ≤ α N := shF N n (min_le_left _ _)
    have shI : α m ≤ α N := shF N m (min_le_right _ _)
    have shJ : β N ≤ β n := shG N n (min_le_left _ _)
    have shK : β N ≤ β m := shG N m (min_le_right _ _)
    have aeE5 : Ioo (α N) (β N) ⊆ Icc (α n) (β n) := fun u hu =>
      ⟨le_of_lt (lt_of_le_of_lt shH hu.1), le_of_lt (lt_of_lt_of_le hu.2 shJ)⟩
    have aeE6 : Ioo (α N) (β N) ⊆ Icc (α m) (β m) := fun u hu =>
      ⟨le_of_lt (lt_of_le_of_lt shI hu.1), le_of_lt (lt_of_lt_of_le hu.2 shK)⟩
    have aeE7 : h₀ ∈ Ioo (α N) (β N) := by
      refine ⟨?_, ?_⟩
      · change a + (h₀ - a) / ((N : ℝ) + 2) < h₀
        have h_pos : 0 < (h₀ - a) / ((N : ℝ) + 2) :=
          div_pos (by linarith) (hden N)
        have h_lt : (h₀ - a) / ((N : ℝ) + 2) < h₀ - a := by
          have nHz : (1 : ℝ) < (N : ℝ) + 2 := by
            have : (0 : ℝ) ≤ N := Nat.cast_nonneg _; linarith
          have aeE8 : 0 < h₀ - a := by linarith
          calc (h₀ - a) / ((N : ℝ) + 2)
              < (h₀ - a) / 1 := by
                apply div_lt_div_of_pos_left aeE8 (by norm_num) nHz
            _ = h₀ - a := by norm_num
        linarith
      · change h₀ < b - (b - h₀) / ((N : ℝ) + 2)
        have h_pos : 0 < (b - h₀) / ((N : ℝ) + 2) :=
          div_pos (by linarith) (hden N)
        have h_lt : (b - h₀) / ((N : ℝ) + 2) < b - h₀ := by
          have nHz : (1 : ℝ) < (N : ℝ) + 2 := by
            have : (0 : ℝ) ≤ N := Nat.cast_nonneg _; linarith
          have aeE9 : 0 < b - h₀ := by linarith
          calc (b - h₀) / ((N : ℝ) + 2)
              < (b - h₀) / 1 := by
                apply div_lt_div_of_pos_left aeE9 (by norm_num) nHz
            _ = b - h₀ := by norm_num
        linarith
    have aeFa : Ioo (α N) (β N) ⊆ Ioo a b := fun u hu =>
      ⟨lt_of_lt_of_le (jbN N) hu.1.le, lt_of_le_of_lt hu.2.le (jbO N)⟩
    have aeFb : Qi (A x) (Ioo (α N) (β N)) :=
      shD.mono aeFa
    have aeFc : ∀ u ∈ Ioo (α N) (β N), Qr (Zn n) (A x u (Zn n u)) u := by
      intro u hu
      have hd := nHy n u (aeE5 hu)
      exact hd.hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt shH hu.1) (lt_of_lt_of_le hu.2 shJ))
    have aeFd : ∀ u ∈ Ioo (α N) (β N), Qr (Zn m) (A x u (Zn m u)) u := by
      intro u hu
      have hd := nHy m u (aeE6 hu)
      exact hd.hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt shI hu.1) (lt_of_lt_of_le hu.2 shK))
    have el8 : Zn n h₀ = Zn m h₀ := by rw [nHx, nHx]
    exact fa9 (A := A x) aeE7 aeFb
      aeFc aeFd el8 aeE4
  have aeFe : ∀ t ∈ Ioo a b, ∃ n : ℕ, t ∈ Ioo (α n) (β n) := by
    intro t ht
    have hta : 0 < t - a := by linarith [ht.1]
    have htb : 0 < b - t := by linarith [ht.2]
    obtain ⟨N, hN⟩ :=
      exists_nat_gt (max ((h₀ - a) / (t - a)) ((b - h₀) / (b - t)))
    have hN1 : (h₀ - a) / (t - a) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have hN2 : (b - h₀) / (b - t) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    refine ⟨N, ?_, ?_⟩
    · change a + (h₀ - a) / ((N : ℝ) + 2) < t
      have nHA : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have h_key : (h₀ - a) / ((N : ℝ) + 2) < t - a := by
        rw [div_lt_iff₀ nHA]
        have h_eq : (h₀ - a) = (h₀ - a) / (t - a) * (t - a) := by field_simp
        rw [h_eq]
        rw [mul_comm (t - a) ((N : ℝ) + 2)]
        calc (h₀ - a) / (t - a) * (t - a)
            < (N : ℝ) * (t - a) := mul_lt_mul_of_pos_right hN1 hta
          _ ≤ ((N : ℝ) + 2) * (t - a) :=
              mul_le_mul_of_nonneg_right (by linarith) hta.le
      linarith
    · change t < b - (b - h₀) / ((N : ℝ) + 2)
      have nHA : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have h_key : (b - h₀) / ((N : ℝ) + 2) < b - t := by
        rw [div_lt_iff₀ nHA]
        have h_eq : (b - h₀) = (b - h₀) / (b - t) * (b - t) := by field_simp
        rw [h_eq]
        rw [mul_comm (b - t) ((N : ℝ) + 2)]
        calc (b - h₀) / (b - t) * (b - t)
            < (N : ℝ) * (b - t) := mul_lt_mul_of_pos_right hN2 htb
          _ ≤ ((N : ℝ) + 2) * (b - t) :=
              mul_le_mul_of_nonneg_right (by linarith) htb.le
      linarith
  let Z : ℝ → G := fun t =>
    if h : ∃ n, t ∈ Ioo (α n) (β n) then Zn (Nat.find h) t else Z₀ x
  refine ⟨Z, ?_, ?_⟩
  · have aeFf : ∃ n, h₀ ∈ Ioo (α n) (β n) := by
      refine ⟨0, ?_, ?_⟩
      · change a + (h₀ - a) / ((0 : ℕ) + 2 : ℝ) < h₀
        have : 0 < (h₀ - a) / ((0 : ℕ) + 2 : ℝ) :=
          div_pos (by linarith) (by norm_num)
        linarith
      · change h₀ < b - (b - h₀) / ((0 : ℕ) + 2 : ℝ)
        have : 0 < (b - h₀) / ((0 : ℕ) + 2 : ℝ) :=
          div_pos (by linarith) (by norm_num)
        linarith
    change (if h : ∃ n, h₀ ∈ Ioo (α n) (β n) then Zn (Nat.find h) h₀ else Z₀ x) = Z₀ x
    rw [dif_pos aeFf]
    exact nHx _
  · intro t ht
    obtain ⟨N, hN⟩ := aeFe t ht
    have shL : ∃ n, t ∈ Ioo (α n) (β n) := ⟨N, hN⟩
    let N₀ := Nat.find shL
    have g4n : t ∈ Ioo (α N₀) (β N₀) := Nat.find_spec shL
    have aeFg : t ∈ Icc (α N₀) (β N₀) := ⟨g4n.1.le, g4n.2.le⟩
    have nFj : Icc (α N₀) (β N₀) ∈ 𝓝 t := Icc_mem_nhds g4n.1 g4n.2
    have aeFh := nHy N₀ t aeFg
    have hd : Qr (Zn N₀) (A x t (Zn N₀ t)) t := aeFh.hasDerivAt nFj
    have shM : Z =ᶠ[𝓝 t] Zn N₀ := by
      have aeFi : Ioo (α N₀) (β N₀) ∈ 𝓝 t := Ioo_mem_nhds g4n.1 g4n.2
      filter_upwards [aeFi] with s hs
      have nHB : ∃ n, s ∈ Ioo (α n) (β n) := ⟨N₀, hs⟩
      change (if h : ∃ n, s ∈ Ioo (α n) (β n) then Zn (Nat.find h) s else Z₀ x) = Zn N₀ s
      rw [dif_pos nHB]
      let M_s := Nat.find nHB
      have shN : s ∈ Ioo (α M_s) (β M_s) := Nat.find_spec nHB
      apply h_unique M_s N₀ s
      refine ⟨?_, ?_⟩
      · rcases le_total M_s N₀ with h | h
        · rw [min_eq_left h]; exact shN.1
        · rw [min_eq_right h]; exact hs.1
      · rcases le_total M_s N₀ with h | h
        · rw [min_eq_left h]; exact shN.2
        · rw [min_eq_right h]; exact hs.2
    have aeFj : Z t = Zn N₀ t := shM.eq_of_nhds
    rw [aeFj]
    exact hd.congr_of_eventuallyEq shM
theorem eK0
    {F G : Type*} [Qn F] [Qn G] [Qx ℝ G] [Qw G]
    {A : F → ℝ → (G →L[ℝ] G)} {h₀ : ℝ} {Z₀ : F → G}
    {a b : ℝ} (aJq : h₀ ∈ Set.Ioo a b)
    {U : Set F}
    (arH : Qi (Function.uncurry A) (U ×ˢ Set.Ioo a b))
    {x : F} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    Qr (ayJ A a b h₀ Z₀ x ·)
      (A x t (ayJ A a b h₀ Z₀ x t)) t :=
  nGd A a b h₀ Z₀
    (nGc aJq arH hx) ht
end aeEm
end Poincare.ODE.aOT
end
end
section
noncomputable section
set_option maxSynthPendingDepth 3
open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
namespace Poincare.acI.Interior
variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Qn F] [Qx ℝ F] [Qw F]
theorem adT7
    (lam upper : ℝ) (aq3 : 0 < lam) (j4 : lam ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (c₁ c₂ cₜ : ℝ), 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ cₜ →
        (∀ y : Qa ℝ ι,
          ‖fderiv ℝ (be7 (E := Qa ℝ ι) : _ → ℝ) y‖ ≤ c₁) →
        (∀ y : Qa ℝ ι,
          ‖fderiv ℝ (fderiv ℝ (be7 (E := Qa ℝ ι) : _ → ℝ)) y‖ ≤ c₂) →
        (∀ s : ℝ, ‖fderiv ℝ (be7 (E := ℝ) : ℝ → ℝ) s‖ ≤ cₜ) →
      ∀ (a : Qa ℝ ι → Qa ℝ ι →L[ℝ] Qa ℝ ι)
        (f : Qa ℝ ι × ℝ → F), Qg ℝ ∞ f →
      ∀ (H B G M r T : ℝ), 0 ≤ H → 0 ≤ B → 0 ≤ G → 0 ≤ M → 0 < r → 0 < T →
      ∀ x : Qa ℝ ι,
        (∀ v w, inner ℝ (a x v) w = inner ℝ v (a x w)) →
        (∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ v (a x v)) →
        (∀ v, inner ℝ v (a x v) ≤ upper * ‖v‖ ^ 2) →
        (∀ y ∈ Metric.closedBall x r, ‖a y - a x‖ ≤ H * ‖y - x‖ ^ (1 / 2 : ℝ)) →
        (∀ s ∈ Ioo (0 : ℝ) T, ∀ y ∈ Metric.closedBall x r,
          azY f (y, s) = Kernel.a0t (a8R (a y))
            (ajI (ajI f) (y, s))) →
        (∀ s ∈ Ioo (0 : ℝ) T, ∀ y ∈ Metric.closedBall x r, ‖f (y, s)‖ ≤ B) →
        (∀ s ∈ Ioo (0 : ℝ) T, ∀ y ∈ Metric.closedBall x r,
          ‖ajI f (y, s)‖ ≤ G) →
        (∀ s ∈ Ioo (0 : ℝ) T, ∀ y ∈ Metric.closedBall x r,
          ‖ajI (ajI f) (y, s)‖ ≤ M) →
      ∀ v w : Qa ℝ ι,
        ‖fderiv ℝ (fun y => fderiv ℝ (fun z => f (z, T)) y) x v w‖ ≤
          C * (((Fintype.card ι : ℝ) ^ 2 * H * M +
            (Fintype.card ι : ℝ) ^ 2 * upper * (2 * (c₁ / r) * G + (c₂ / r ^ 2) * B) /
              (r / 2) ^ (1 / 2 : ℝ)) * T ^ (1 / 4 : ℝ) + 2 * cₜ * B / T) * ‖v‖ * ‖w‖ := by
  obtain ⟨C, hC, hest⟩ := adU2 (ι := ι) (F := F)
    lam upper aq3 j4
  refine ⟨C, hC, ?_⟩
  intro c₁ c₂ cₜ hc₁ hc₂ hcₜ hb₁ hb₂ hbₜ a f hf H B G M r T hH hB hG hM hr hT
    x hsym hell hbound ha aXY hb hg hD v w
  let A := a8R (a x)
  let χ := cqo x r T
  let K := (Fintype.card ι : ℝ) ^ 2 * H * M +
    (Fintype.card ι : ℝ) ^ 2 * upper * (2 * (c₁ / r) * G + (c₂ / r ^ 2) * B) /
      (r / 2) ^ (1 / 2 : ℝ)
  have hu : 0 ≤ upper := aq3.le.trans j4
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA : A.PosDef := kSH (a x) hsym aq3 hell
  have hnorm : ‖a x‖ ≤ upper := n7Y (a x) hsym aq3 hu hell hbound
  have hentry (i j : ι) : ‖A i j‖ ≤ upper := by
    rw [show A i j = inner ℝ (EuclideanSpace.basisFun ι ℝ i)
      (a x (EuclideanSpace.basisFun ι ℝ j)) from kSC _ _ _]
    calc
      _ ≤ ‖EuclideanSpace.basisFun ι ℝ i‖ * ‖a x (EuclideanSpace.basisFun ι ℝ j)‖ :=
        norm_inner_le_norm _ _
      _ ≤ ‖EuclideanSpace.basisFun ι ℝ i‖ * (‖a x‖ * ‖EuclideanSpace.basisFun ι ℝ j‖) := by
        gcongr; exact (a x).le_opNorm _
      _ ≤ upper := by simpa using hnorm
  have hχ : Qg ℝ ∞ χ := kAF x r T
  have hχb (p : Qa ℝ ι × ℝ) : ‖χ p‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (r6p x r T p).1]
    exact (r6p x r T p).2
  have hχ₁ (p : Qa ℝ ι × ℝ) : ‖ajI χ p‖ ≤ c₁ / r :=
    adUN hr hb₁ x p.1 T p.2
  have hχ₂ (p : Qa ℝ ι × ℝ) :
      ‖ajI (ajI χ) p‖ ≤ c₂ / r ^ 2 :=
    adUO hc₂ hr hb₂ x p.1 T p.2
  have iJ (p : Qa ℝ ι × ℝ) (hp : ‖p.1 - x‖ < r / 2) :
      (fun y => χ (y, p.2)) =ᶠ[𝓝 p.1] fun _ => χ p := by
    have hh := jkv hr x hp
    have hval := hh.eq_of_nhds
    filter_upwards [hh] with y hy
    simp [χ, cqo, hy, hval]
  have hmem (s : ℝ) (y : Qa ℝ ι) (hp : (y, s) ∈ tsupport χ) :
      y ∈ Metric.closedBall x r := (r6q x hr hT hp).1
  have hres (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) (y : Qa ℝ ι)
      (hp : (y, s) ∈ tsupport χ) :
      ‖cNu A f (y, s)‖ ≤
        (Fintype.card ι : ℝ) ^ 2 * H * M * ‖y - x‖ ^ (1 / 2 : ℝ) :=
    adUp hH x y s (ha y (hmem s y hp))
      (hD s hs y (hmem s y hp)) (aXY s hs y (hmem s y hp))
  have hsource (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) (y : Qa ℝ ι) :
      ‖cNu A (fun p => χ p • f p) (y, s)‖ ≤ K * ‖y - x‖ ^ (1 / 2 : ℝ) + cₜ / T * B := by
    apply r6l A hu (by positivity) hB hG
      (by positivity) (by positivity) (by positivity) (half_pos hr) hentry hχ hf x (y, s)
      (hχb _) (hχ₁ _) (hχ₂ _) (iJ _)
      (fun hp => hb s hs y (hmem s y hp)) (fun hp => hg s hs y (hmem s y hp)) (hres s hs y)
    intro hp
    exact mul_le_mul (adUP hT hbₜ x y r s)
      (hb s hs y (hmem s y hp)) (norm_nonneg _) (by positivity)
  have aIB (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) (o8 : T - T / 2 < s)
      (y : Qa ℝ ι) :
      ‖cNu A (fun p => χ p • f p) (y, s)‖ ≤ K * ‖y - x‖ ^ (1 / 2 : ℝ) := by
    have hz : azY χ (y, s) = 0 :=
      adUQ x y r hT (by linarith) hs.2.le
    have hh := r6l A hu
      (by positivity : 0 ≤ (Fintype.card ι : ℝ) ^ 2 * H * M) hB hG
      (by positivity : 0 ≤ c₁ / r) (by positivity : 0 ≤ c₂ / r ^ 2) (Q := 0)
      le_rfl (half_pos hr) hentry hχ hf x (y, s) (hχb _) (hχ₁ _) (hχ₂ _) (iJ _)
      (fun hp => hb s hs y (hmem s y hp)) (fun hp => hg s hs y (hmem s y hp)) (hres s hs y)
      (fun _ => by simp [hz])
    simpa only [add_zero] using hh
  have he := hest A hA (by simpa [A] using hell) (by simpa [A] using hbound)
    (fun p => χ p • f p) (hχ.smul hf) (r6m
      (adUL x hr hT) f)
    (fun y => by simp [χ, adUJ x y r hT]) K (cₜ / T * B) (T / 2) T
    hK (by positivity) (half_pos hT) hT x hsource aIB v w
  have heq := (adUK x hr hT).comp_tendsto
    ((continuous_id.prodMk continuous_const).tendsto x)
  have hj := adUr (χ := fun y => χ (y, T)) heq (fun y => f (y, T))
  rw [hj] at he
  convert he using 1
  dsimp only [K]
  congr 3
  field_simp
end Poincare.acI.Interior
end
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter
universe u
namespace PoincareMT.aaH
theorem jPC
    {M : Type u} [Qc M] {C : Set M} (hC : Ql C)
    {T K : ℝ} (hT : 0 < T) (f v : ℝ → M → ℝ)
    (hf : Qi (Function.uncurry f) (Icc 0 T ×ˢ C))
    (hderiv : ∀ t ∈ Icc 0 T, ∀ x ∈ C,
      Qj (fun s ↦ f s x) (v t x) (Icc 0 T) t)
    (hmin : ∀ t ∈ Ioc 0 T, ∀ x ∈ C,
      (∀ y ∈ C, f t x ≤ f t y) → f t x < 0 → -K * f t x ≤ v t x)
    (oC : ∀ x ∈ C, 0 ≤ f 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ C, 0 ≤ f t x := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hmap : Continuous (fun p : C × ℝ ↦ (p.2, (p.1 : M))) := by fun_prop
  have hcont : Qi (fun p : C × ℝ ↦ -f p.2 p.1)
      (univ ×ˢ Icc 0 T) :=
    hf.neg.comp hmap.continuousOn (fun p hp ↦ ⟨hp.2, p.1.2⟩)
  have h := Poincare.acI.dyL
    (F := fun x : C ↦ fun t ↦ -f t x) (F' := fun x : C ↦ fun t ↦ -v t x)
    (K := -K) hcont
    (fun x t ht ↦ (hderiv t ⟨ht.1.le, ht.2⟩ x x.2).neg)
    (fun x t ht hneg oD ↦ by
      have hv := hmin t ht x x.2
        (fun y hy ↦ neg_le_neg_iff.mp (oD ⟨y, hy⟩)) (by linarith)
      linarith)
    (fun x ↦ neg_nonpos.mpr (oC x x.2))
  exact fun t ht x hx ↦ neg_nonpos.mp (h ⟨x, hx⟩ t ht)
end PoincareMT.aaH
end
section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace PoincareMT.amv
variable {iota : Type*}
theorem fAI {μ : Measure ℝ} {F : ℝ → State iota}
    (hF : MemLp F 2 μ) (i : iota) : MemLp (fun t => F t i) 2 μ :=
  hF.continuousLinearMap_comp (lp.evalCLM ℝ (fun _ : iota => ℝ) 2 i)
theorem adZ6 {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) (i : iota) :
    Qi (fun t => d1D lambda F t i) (Icc (0 : ℝ) T) := by
  have hfi := (e7i hT (fAI hF i)).1
  simpa only [d1D, uIcc_of_le hT] using
    (i9v
      (lambda := (lambda i : ℝ)) (c := 0) hfi).continuousOn
theorem r8q {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) (i : iota) :
    Qi (fun t => diZ lambda F t i) (Icc (0 : ℝ) T) :=
  continuousOn_const.mul (adZ6 hT hF lambda i)
theorem g3l {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) (i : iota) :
    AEStronglyMeasurable (fun t => diZ lambda F t i) (aeL T) :=
  ((r8q hT hF lambda i).mono
    Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
theorem i9x {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) (i : iota) :
    AEStronglyMeasurable (fun t => di0 lambda F t i) (aeL T) :=
  (fAI hF i).aestronglyMeasurable.sub
    (g3l hT hF lambda i)
private theorem adZ7 {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) (i : iota) :
    (∫⁻ t, ENNReal.ofReal (di0 lambda F t i ^ 2) ∂aeL T) +
        (∫⁻ t, ENNReal.ofReal (diZ lambda F t i ^ 2) ∂aeL T) ≤
      ∫⁻ t, ENNReal.ofReal (F t i ^ 2) ∂aeL T := by
  have jU := fAI hF i
  obtain ⟨hfi, hfi2⟩ := e7i hT jU
  have hD : Integrable (fun t => di0 lambda F t i ^ 2) (aeL T) :=
    (r8h
      (lambda := (lambda i : ℝ)) (c := 0) hfi hfi2).1
  have hA : Integrable (fun t => diZ lambda F t i ^ 2) (aeL T) :=
    ((r8q hT hF lambda i).pow 2).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hR : Integrable (fun t => F t i ^ 2) (aeL T) := jU.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hD (Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hA (Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hR (Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ENNReal.ofReal_add (integral_nonneg (fun _ => sq_nonneg _))
      (integral_nonneg (fun _ => sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have he := adZT
    (lambda := (lambda i : ℝ)) (c := 0) hT jU
  have htrace : 0 ≤ (lambda i : ℝ) *
      aTq (lambda i) 0 (fun s => F s i) T ^ 2 :=
    mul_nonneg (lambda i).coe_nonneg (sq_nonneg _)
  have hsum :
      (∫ t in (0 : ℝ)..T,
        (F t i - (lambda i : ℝ) * aTq (lambda i) 0 (fun s => F s i) t) ^ 2) +
      (∫ t in (0 : ℝ)..T,
        ((lambda i : ℝ) * aTq (lambda i) 0 (fun s => F s i) t) ^ 2) ≤
        ∫ t in (0 : ℝ)..T, F t i ^ 2 := by
    nlinarith
  simpa only [di0, diZ, d1D,
    intervalIntegral.integral_of_le hT] using hsum
theorem nzF [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) :
    (∫⁻ t, csi (di0 lambda F t) ∂aeL T) +
        (∫⁻ t, csi (diZ lambda F t) ∂aeL T) ≤
      ∫⁻ t, ENNReal.ofReal (‖F t‖ ^ 2) ∂aeL T := by
  have hD (i : iota) : AEMeasurable
      (fun t => ENNReal.ofReal (di0 lambda F t i ^ 2)) (aeL T) :=
    ((i9x hT hF lambda i).aemeasurable.pow_const 2).ennreal_ofReal
  have hA (i : iota) : AEMeasurable
      (fun t => ENNReal.ofReal (diZ lambda F t i ^ 2)) (aeL T) :=
    ((g3l hT hF lambda i).aemeasurable.pow_const 2).ennreal_ofReal
  have hR (i : iota) : AEMeasurable
      (fun t => ENNReal.ofReal (F t i ^ 2)) (aeL T) :=
    ((fAI hF i).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
  calc
    _ = (∑' i, ∫⁻ t, ENNReal.ofReal (di0 lambda F t i ^ 2) ∂aeL T) +
        (∑' i, ∫⁻ t, ENNReal.ofReal (diZ lambda F t i ^ 2) ∂aeL T) := by
      simp only [csi]
      rw [lintegral_tsum hD, lintegral_tsum hA]
    _ = ∑' i, ((∫⁻ t, ENNReal.ofReal (di0 lambda F t i ^ 2) ∂aeL T) +
        (∫⁻ t, ENNReal.ofReal (diZ lambda F t i ^ 2) ∂aeL T)) :=
      ENNReal.tsum_add.symm
    _ ≤ ∑' i, ∫⁻ t, ENNReal.ofReal (F t i ^ 2) ∂aeL T :=
      ENNReal.tsum_le_tsum (adZ7 hT hF lambda)
    _ = ∫⁻ t, csi (F t) ∂aeL T := (lintegral_tsum hR).symm
    _ = _ := by simp only [jp2]
theorem nzG {T : ℝ} {F : ℝ → State iota}
    (hF : MemLp F 2 (aeL T)) :
    (∫⁻ t, ENNReal.ofReal (‖F t‖ ^ 2) ∂aeL T) < ∞ := by
  have hi := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_lt_top
theorem kA8 [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) :
    (∫⁻ t, csi (diZ lambda F t) ∂aeL T) < ∞ :=
  lt_of_le_of_lt
    ((le_add_left le_rfl).trans (nzF hT hF lambda))
    (nzG hF)
theorem kA9 [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) :
    (∫⁻ t, csi (di0 lambda F t) ∂aeL T) < ∞ :=
  lt_of_le_of_lt
    ((le_add_right le_rfl).trans (nzF hT hF lambda))
    (nzG hF)
theorem jpo [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) : MemLp (bsP lambda F) 2 (aeL T) :=
  jp3 (g3l hT hF lambda)
    (kA8 hT hF lambda)
theorem jqh [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) : MemLp (a2M lambda F) 2 (aeL T) :=
  jp3 (i9x hT hF lambda)
    (kA9 hT hF lambda)
theorem hU5 [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) :
    IntervalIntegrable (a2M lambda F) volume 0 T := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
  exact MemLp.integrable (by norm_num : (1 : ENNReal) ≤ 2)
    (jqh hT hF lambda)
theorem grX [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) :
    Qi (aD0 lambda F) (Icc (0 : ℝ) T) := by
  change Qi (fun t => ∫ s in (0 : ℝ)..t, a2M lambda F s)
    (Icc (0 : ℝ) T)
  simpa only [uIcc_of_le hT] using
    intervalIntegral.continuousOn_primitive_interval'
      (hU5 hT hF lambda) left_mem_uIcc
theorem adZ8 [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) :
    ∀ᵐ t ∂aeL T, ∀ i, a2M lambda F t i = di0 lambda F t i := by
  have hm := g3j
    (i9x hT hF lambda)
    (kA9 hT hF lambda)
  filter_upwards [hm] with t ht
  intro i
  exact eLx ht i
theorem e7j [Countable iota] {T t : ℝ}
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) (ht : t ∈ Icc (0 : ℝ) T) (i : iota) :
    aD0 lambda F t i = d1D lambda F t i := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hD := hU5 hT hF lambda
  have hDt : IntervalIntegrable (a2M lambda F) volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hD).mono_set
      (Ioc_subset_Ioc le_rfl ht.2)
  have hcoeff : (fun s => a2M lambda F s i) =ᵐ[aeL t]
      (fun s => di0 lambda F s i) :=
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl ht.2)
      (adZ8 hT hF lambda)).mono (fun s hs => hs i)
  have hfi := (e7i hT (fAI hF i)).1
  have hscalar := oho
    (lambda := (lambda i : ℝ)) (c := 0) hfi (by simpa only [uIcc_of_le hT] using ht)
  calc
    aD0 lambda F t i = ∫ s in (0 : ℝ)..t, a2M lambda F s i :=
      ((lp.evalCLM ℝ (fun _ : iota => ℝ) 2 i).intervalIntegral_comp_comm hDt).symm
    _ = ∫ s in (0 : ℝ)..t, di0 lambda F s i := by
      apply intervalIntegral.integral_congr_ae_restrict
      simpa only [uIoc_of_le ht.1] using hcoeff
    _ = d1D lambda F t i := by
      simpa only [di0, diZ, d1D, zero_add] using hscalar.symm
theorem tIQ [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) :
    ∀ᵐ t ∂aeL T,
      Qr (aD0 lambda F) (a2M lambda F t) t := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hD := hU5 hT hF lambda
  filter_upwards [hD.ae_hasDerivAt_integral] with t ht hmem
  exact ht (by simpa only [uIcc_of_le hT] using Ioc_subset_Icc_self hmem) 0 left_mem_uIcc
theorem dOB [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) :
    ∀ᵐ t ∂aeL T, a2M lambda F t + bsP lambda F t = F t := by
  have hD := g3j
    (i9x hT hF lambda)
    (kA9 hT hF lambda)
  have hA := g3j
    (g3l hT hF lambda)
    (kA8 hT hF lambda)
  filter_upwards [hD, hA] with t htD htA
  apply lp.ext
  funext i
  change csh (di0 lambda F t) i +
    csh (diZ lambda F t) i = F t i
  rw [eLx htD, eLx htA]
  exact sub_add_cancel _ _
theorem dOV [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) :
    ∀ᵐ t ∂aeL T, ∀ i,
      bsP lambda F t i = (lambda i : ℝ) * aD0 lambda F t i := by
  have hm := g3j
    (g3l hT hF lambda)
    (kA8 hT hF lambda)
  filter_upwards [hm, ae_restrict_mem measurableSet_Ioc] with t ht hmem
  intro i
  change csh (diZ lambda F t) i = _
  rw [eLx ht,
    e7j hF lambda (Ioc_subset_Icc_self hmem)]
  rfl
theorem kZC [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) :
    (∫ t, ‖a2M lambda F t‖ ^ 2 ∂aeL T) +
        (∫ t, ‖bsP lambda F t‖ ^ 2 ∂aeL T) ≤
      ∫ t, ‖F t‖ ^ 2 ∂aeL T := by
  have hD := kA9 hT hF lambda
  have hA := kA8 hT hF lambda
  have hR := nzG hF
  have he := ENNReal.toReal_mono hR.ne (nzF hT hF lambda)
  rw [ENNReal.toReal_add hD.ne hA.ne] at he
  have hd := kZb
    (i9x hT hF lambda) hD
  have ha := kZb
    (g3l hT hF lambda) hA
  have hi := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hr := ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun _ => sq_nonneg _))
  have hn : 0 ≤ ∫ t, ‖F t‖ ^ 2 ∂aeL T := integral_nonneg (fun _ => sq_nonneg _)
  rw [← hd, ← ha, ← hr, ENNReal.toReal_ofReal hn] at he
  exact he
end PoincareMT.amv
end
end
section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace PoincareMT.g3h
open amv
variable {iota : Type*}
def gh9 (T : ℝ) (F : ℝ → State iota) (i : iota) : ℝ :=
  ∫ t, F t i ^ 2 ∂aeL T
theorem nzw (T : ℝ) (F : ℝ → State iota) (i : iota) :
    0 ≤ gh9 T F i := integral_nonneg (fun _ => sq_nonneg _)
theorem bHT {T : ℝ} {F : ℝ → State iota}
    (hF : MemLp F 2 (aeL T)) (i : iota) :
    MemLp (fun t => F t i) 2 (aeL T) :=
  hF.continuousLinearMap_comp (lp.evalCLM ℝ (fun _ : iota => ℝ) 2 i)
theorem r74 [Countable iota] {T : ℝ}
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T)) :
    (∑' i, ENNReal.ofReal (gh9 T F i)) =
      ∫⁻ t, ENNReal.ofReal (‖F t‖ ^ 2) ∂aeL T := by
  calc
    _ = ∑' i, ∫⁻ t, ENNReal.ofReal (F t i ^ 2) ∂aeL T := by
      apply tsum_congr
      intro i
      exact ofReal_integral_eq_lintegral_ofReal (bHT hF i).integrable_sq
        (Eventually.of_forall (fun _ => sq_nonneg _))
    _ = ∫⁻ t, csi (F t) ∂aeL T := by
      exact (lintegral_tsum (fun i =>
        ((bHT hF i).1.aemeasurable.pow_const 2).ennreal_ofReal)).symm
    _ = _ := by simp only [jp2]
theorem kA4 [Countable iota] {T : ℝ}
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T)) :
    Summable (gh9 T F) := by
  have hi := (memLp_two_iff_integrable_sq_norm hF.1).mp hF
  have hne : (∑' i, ENNReal.ofReal (gh9 T F i)) ≠ ∞ := by
    rw [r74 hF,
      ← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (fun _ => sq_nonneg _))]
    exact ENNReal.ofReal_ne_top
  have hs := ENNReal.summable_toReal hne
  simpa only [ENNReal.toReal_ofReal (nzw T F _)] using hs
theorem adZo [Countable iota] {T : ℝ}
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T)) :
    (∑' i, gh9 T F i) = ∫ t, ‖F t‖ ^ 2 ∂aeL T := by
  have hi := (memLp_two_iff_integrable_sq_norm hF.1).mp hF
  have he := r74 hF
  rw [← ENNReal.ofReal_tsum_of_nonneg (nzw T F)
    (kA4 hF),
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (fun _ => sq_nonneg _))] at he
  simpa only [ENNReal.toReal_ofReal (tsum_nonneg (nzw T F)),
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))] using
    congrArg ENNReal.toReal he
def e7h (lambda : iota → NNReal) (F : ℝ → State iota) (t : ℝ) (i : iota) : ℝ :=
  Real.sqrt (lambda i) * d1D lambda F t i
theorem kA5 {T t : ℝ} {F : ℝ → State iota}
    (hF : MemLp F 2 (aeL T)) (lambda : iota → NNReal)
    (ht : t ∈ Icc (0 : ℝ) T) (i : iota) :
    e7h lambda F t i ^ 2 ≤ gh9 T F i := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hFi := bHT hF i
  have hprefix : (lambda i : ℝ) * d1D lambda F t i ^ 2 ≤
      ∫ s in (0 : ℝ)..t, F s i ^ 2 := by
    simpa only [d1D, zero_pow two_ne_zero, mul_zero, add_zero] using
      adZp (c := 0) (lambda i).coe_nonneg hFi ht
  have hmono := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall (fun s => sq_nonneg (F s i)))
    (e7i hT hFi).2
  rw [e7h, mul_pow, Real.sq_sqrt (lambda i).coe_nonneg]
  exact hprefix.trans (by simpa only [gh9, intervalIntegral.integral_of_le hT]
    using hmono)
theorem adZq [Countable iota] {T t : ℝ} {F : ℝ → State iota}
    (hF : MemLp F 2 (aeL T)) (lambda : iota → NNReal)
    (ht : t ∈ Icc (0 : ℝ) T) : Memℓp (e7h lambda F t) 2 := by
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
  have hs := (kA4 hF).of_nonneg_of_le
    (fun i => sq_nonneg (e7h lambda F t i)) (kA5 hF lambda ht)
  simpa using hs
def traceState (lambda : iota → NNReal) (F : ℝ → State iota) (t : ℝ) : State iota :=
  csh (e7h lambda F t)
theorem i9u [Countable iota] {T t : ℝ} {F : ℝ → State iota}
    (hF : MemLp F 2 (aeL T)) (lambda : iota → NNReal)
    (ht : t ∈ Icc (0 : ℝ) T) (i : iota) :
    traceState lambda F t i = e7h lambda F t i :=
  eLx (adZq hF lambda ht) i
theorem adZr [Countable iota] {T t : ℝ} {F : ℝ → State iota}
    (hF : MemLp F 2 (aeL T)) (lambda : iota → NNReal)
    (ht : t ∈ Icc (0 : ℝ) T) :
    ‖traceState lambda F t‖ ^ 2 ≤ ∫ s, ‖F s‖ ^ 2 ∂aeL T := by
  rw [g3i, ← adZo hF]
  apply Summable.tsum_le_tsum
  · intro i
    simpa only [i9u hF lambda ht, sq_abs] using kA5 hF lambda ht i
  · simpa using (lp.memℓp (traceState lambda F t)).summable
      (by norm_num : 0 < (2 : ENNReal).toReal)
  · exact kA4 hF
theorem adZs {T : ℝ} (hT : 0 ≤ T) {F : ℝ → State iota}
    (hF : MemLp F 2 (aeL T)) (lambda : iota → NNReal) (i : iota) :
    Qi (fun t => e7h lambda F t i) (Icc (0 : ℝ) T) := by
  have hc := (i9v
    (lambda := (lambda i : ℝ)) (c := 0)
    (e7i hT (bHT hF i)).1).continuousOn
  have d5y : Qi (fun t => d1D lambda F t i) (Icc (0 : ℝ) T) := by
    simpa only [d1D, uIcc_of_le hT] using hc
  exact continuousOn_const.mul d5y
theorem adZt [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) :
    Qi (traceState lambda F) (Icc (0 : ℝ) T) := by
  have hc (i : iota) : Qi (fun t => traceState lambda F t i) (Icc (0 : ℝ) T) :=
    (adZs hT hF lambda i).congr
      (fun t ht => i9u hF lambda ht i)
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsum := (kA4 hF).mul_left 4
  have hconv : Tendsto
      (fun s => ∑' i, |traceState lambda F s i - traceState lambda F t i| ^ 2)
      (𝓝[Icc (0 : ℝ) T] t) (𝓝 (∑' _i : iota, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence hsum
    · intro i
      have hct : Tendsto (fun s => traceState lambda F s i)
          (𝓝[Icc (0 : ℝ) T] t) (𝓝 (traceState lambda F t i)) := hc i t ht
      simpa using (hct.sub (tendsto_const_nhds (x := traceState lambda F t i))).pow 2
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro i
      have ca2 := kA5 hF lambda hs i
      have a0p := kA5 hF lambda ht i
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_abs,
        i9u hF lambda hs, i9u hF lambda ht]
      nlinarith [sq_nonneg (e7h lambda F s i + e7h lambda F t i)]
  have hn : ∀ s : ℝ,
      ‖traceState lambda F s - traceState lambda F t‖ ^ 2 =
        ∑' i, |traceState lambda F s i - traceState lambda F t i| ^ 2 := by
    intro s
    rw [g3i]
    rfl
  simp only [tsum_zero] at hconv
  have yT := Real.continuous_sqrt.continuousAt.tendsto.comp hconv
  simpa only [Function.comp_def, ← hn, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_zero] using yT
end PoincareMT.g3h
end
end
section
set_option autoImplicit true
open Set MeasureTheory
open Poincare.Analysis.Convolution
open scoped ContDiff
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
local instance {n : ℕ} : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
private theorem kBw {n : ℕ} {u η : l9 n → ℝ}
    (hu : MemLp u 2 volume) (hη : Qo η) (hηc : Qd η)
    (x : l9 n) : Integrable (fun y => η (x-y) * u y) volume := by
  simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
    (hηc.convolutionExists_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
      hη (hu.locallyIntegrable (by norm_num)) x).integrable_swap
private theorem r9I {n : ℕ} {u : l9 n → ℝ}
    (hu : MemLp u 2 volume) : ‖hu.toLp u‖ ^ 2 = ∫ y, (u y) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with y hy
  simp [hy, pow_two]
theorem ad33
    {n : ℕ} {q u ρ : l9 n → ℝ}
    (hq : Qg ℝ ∞ q) (hqc : Qd q)
    (hu : MemLp u 2 volume) (hρ : Qg ℝ ∞ ρ)
    (hρc : Qd ρ) (v : l9 n) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 0 < r →
      let F : l9 n → ℝ := fun x =>
        q x * asz (fun y => fderiv ℝ (aqB ρ r) y v) u x -
          asz (fun y => fderiv ℝ (aqB ρ r) y v)
            (fun y => q y * u y) x +
          asz (aqB ρ r)
            (fun y => fderiv ℝ q y v * u y) x
      MemLp F 2 volume ∧ (∫ x, (F x) ^ 2) ≤ B := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hqc hq (by simp)
  let M : ℝ := (L : ℝ) * ((∫ y, ‖y‖ * |fderiv ℝ ρ y v|) +
    ‖v‖ * ∫ y, |ρ y|)
  have huI : 0 ≤ ∫ y, (u y) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨M ^ 2 * (∫ y, (u y) ^ 2) + 1, by positivity, ?_⟩
  intro r hr
  dsimp only
  let η := aqB ρ r
  let D : l9 n → ℝ := fun y => fderiv ℝ η y v
  let K : l9 n → ℝ := fun y =>
    (L : ℝ) * (‖y‖ * |D y|) + (L : ℝ) * ‖v‖ * |η y|
  let F : l9 n → ℝ := fun x =>
    q x * asz D u x - asz D (fun y => q y * u y) x +
      asz η (fun y => fderiv ℝ q y v * u y) x
  have hη : Qg ℝ ∞ η :=
    contDiff_const.mul (hρ.comp (contDiff_id.const_smul r⁻¹))
  have hηc : Qd η :=
    (hρc.comp_homeomorph
      (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))).mul_left
  have hD : Continuous D := (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDc : Qd D := hηc.fderiv_apply ℝ v
  have hK : Qo K :=
    (continuous_const.mul (continuous_norm.mul hD.abs)).add
      (continuous_const.mul hη.continuous.abs)
  have hKc : Qd K :=
    (hDc.abs.mul_left.mul_left).add hηc.abs.mul_left
  have hK0 (y : l9 n) : 0 ≤ K y := by dsimp only [K]; positivity
  have e14 : MemLp q ⊤ volume := hq.continuous.memLp_top_of_hasCompactSupport hqc volume
  have ad4b : MemLp (fun y => fderiv ℝ q y v) ⊤ volume :=
    ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
      (hqc.fderiv_apply ℝ v) volume
  have hqu : MemLp (fun y => q y * u y) 2 volume := hu.mul' e14
  have gim : MemLp (fun y => fderiv ℝ q y v * u y) 2 volume := hu.mul' ad4b
  have hFm : MemLp F 2 volume :=
    (((d1J hu hD hDc).mul' e14).sub
      (d1J hqu hD hDc)).add
      (d1J gim hη.continuous hηc)
  have hua : MemLp (fun y => |u y|) 2 volume := by
    simpa only [Real.norm_eq_abs] using hu.norm
  have arJ (x : l9 n) : |F x| ≤ asz K (fun y => |u y|) x :=
    ad4c hL (hq.of_le (by simp)) hr v x
      (kBw hu hD hDc x) (kBw hqu hD hDc x)
      (kBw gim hη.continuous hηc x) (kBw hua hK hKc x)
  have hKm : MemLp (asz K (fun y => |u y|)) 2 volume :=
    d1J hua hK hKc
  have al5 : (∫ y, ‖K y‖) = M := by
    simp_rw [Real.norm_of_nonneg (hK0 _)]
    have hi1 : Integrable (fun y => (L : ℝ) * (‖y‖ * |D y|)) volume :=
      (continuous_const.mul (continuous_norm.mul hD.abs)).integrable_of_hasCompactSupport
        hDc.abs.mul_left.mul_left
    have hi2 : Integrable (fun y => (L : ℝ) * ‖v‖ * |η y|) volume :=
      (continuous_const.mul hη.continuous.abs).integrable_of_hasCompactSupport hηc.abs.mul_left
    rw [show K = fun y => (L : ℝ) * (‖y‖ * |D y|) +
      (L : ℝ) * ‖v‖ * |η y| from rfl, integral_add hi1 hi2]
    simp only [integral_const_mul]
    have gpX := r9J volume
      (hρ.differentiable (by simp)) hr v
    have habs : (∫ y, |η y|) = ∫ y, |ρ y| := by
      have he : (fun y => |η y|) = aqB (fun y => |ρ y|) r := by
        funext y
        simp only [η, aqB, abs_mul, abs_inv, abs_pow, abs_of_pos hr]
      rw [he, fAN volume _ hr]
    change (L : ℝ) * (∫ y, ‖y‖ * |fderiv ℝ (aqB ρ r) y v|) +
      (L : ℝ) * ‖v‖ * (∫ y, |η y|) = M
    rw [gpX, habs]
    dsimp only [M]
    ring
  have fdk := r9H hua hK hKc
  rw [al5] at fdk
  have hsq := mul_self_le_mul_self (norm_nonneg _) fdk
  simp only [← pow_two, mul_pow, r9I hKm, r9I hua, sq_abs] at hsq
  refine ⟨hFm, ?_⟩
  have acM : (∫ y, (F y) ^ 2) ≤
      ∫ y, (asz K (fun y => |u y|) y) ^ 2 := by
    apply integral_mono hFm.integrable_sq hKm.integrable_sq
    intro y
    have hm := arJ y
    simpa only [← pow_two, sq_abs] using mul_self_le_mul_self (abs_nonneg (F y)) hm
  exact acM.trans (hsq.trans (by linarith))
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open Set MeasureTheory
open Poincare.Analysis.Convolution
open scoped ContDiff
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
local instance {n : ℕ} : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
private theorem eLu {n : ℕ} {u : l9 n → ℝ}
    (hu : MemLp u 2 volume) : ‖hu.toLp u‖ ^ 2 = ∫ y, (u y) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with y hy
  simp [hy, pow_two]
theorem g3v
    {n : ℕ} {u ρ : l9 n → ℝ} (hu : MemLp u 2 volume)
    (hρ : Qo ρ) (hρc : Qd ρ)
    {r : ℝ} (hr : 0 < r) :
    (∫ y, (aBP u ρ r y) ^ 2) ≤
      (∫ y, ‖ρ y‖) ^ 2 * (∫ y, (u y) ^ 2) := by
  have hη : Qo (aqB ρ r) :=
    continuous_const.mul (hρ.comp (continuous_id.const_smul r⁻¹))
  have hηc : Qd (aqB ρ r) :=
    (hρc.comp_homeomorph
      (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))).mul_left
  have al5 : (∫ y, ‖aqB ρ r y‖) = ∫ y, ‖ρ y‖ := by
    have he : (fun y => ‖aqB ρ r y‖) =
        aqB (fun y => ‖ρ y‖) r := by
      funext y
      simp only [aqB, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow,
        abs_of_pos hr]
    rw [he, fAN volume _ hr]
  have hm := d1J hu hη hηc
  have hb := r9H hu hη hηc
  rw [al5] at hb
  have hs := mul_self_le_mul_self (norm_nonneg _) hb
  simpa only [← pow_two, mul_pow, eLu hm, eLu hu,
    aBP] using hs
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ}
local instance : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
private theorem kBv {f g : l9 n → ℝ}
    (hf : Qg ℝ ∞ f) (hg : Qg ℝ ∞ g) (y w : l9 n) :
    fderiv ℝ (fun x => f x * g x) y w =
      fderiv ℝ f y w * g y + f y * fderiv ℝ g y w := by
  rw [fderiv_fun_mul (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring
private theorem ad3W {f g : l9 n → ℝ}
    (hf : Qg ℝ ∞ f) (hg : Qg ℝ ∞ g) (i j : Fin n) (y : l9 n) :
    akD i j (fun x => f x * g x) y =
      akD i j f y * g y + wW j f y * wW i g y +
        wW i f y * wW j g y + f y * akD i j g y := by
  have he : wW j (fun x => f x * g x) =
      fun x => wW j f x * g x + f x * wW j g x := by
    funext x
    exact kBv hf hg x (ajA j)
  dsimp only [akD]
  rw [he]
  change fderiv ℝ (fun x => wW j f x * g x + f x * wW j g x)
    y (ajA i) = _
  rw [fderiv_fun_add
    (((aVa hf j).mul hg).differentiable (by simp) y)
    ((hf.mul (aVa hg j)).differentiable (by simp) y)]
  simp only [add_apply,
    kBv (aVa hf j) hg,
    kBv hf (aVa hg j)]
  simp only [wW]
  ring
private theorem ad3X {χ u : l9 n → ℝ}
    (hχ : Qg ℝ ∞ χ) (hu : Qg ℝ ∞ u)
    (a : Fin n → Fin n → l9 n → ℝ) (y : l9 n) :
    ait (fun x => χ x * u x) y -
        ∑ i, ∑ j, a i j y * akD i j (fun x => χ x * u x) y =
      χ y * (ait u y - ∑ i, ∑ j, a i j y * akD i j u y) +
        (ait χ y - ∑ i, ∑ j, a i j y * akD i j χ y) * u y +
        ∑ i, (-(∑ j, (a i j y + a j i y) * wW j χ y)) *
          wW i u y := by
  have ht := kBv hχ hu y (0, 1)
  change ait (fun x => χ x * u x) y =
    ait χ y * u y + χ y * ait u y at ht
  rw [ht]
  simp_rw [ad3W hχ hu]
  simp only [mul_add, Finset.sum_add_distrib, mul_sub, sub_mul,
    Finset.mul_sum, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
  have mD : (∑ i, ∑ j, a i j y * (wW i χ y * wW j u y)) =
      ∑ i, ∑ j, a j i y * wW j χ y * wW i u y := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [mD]
  ring_nf
  simp only [Finset.sum_add_distrib]
  ring
theorem ad3Y
    {n : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {a : Fin n → Fin n → l9 n → ℝ}
    (ha : ∀ i j, Qq ℝ ∞ (a i j) U)
    {z : l9 n} (hz : z ∈ U) {κ : ℝ} (hκ : 0 < κ)
    (aZT : ∀ ξ : Euclid n, κ * ‖ξ‖ ^ 2 ≤
      ∑ i, ∑ j, a i j z * ξ i * ξ j) :
    ∃ r : ℝ, 0 < r ∧ closedBall z (2 * r) ⊆ U ∧
      ∃ B : ℝ, 0 < B ∧ ∀ u : l9 n → ℝ, Qg ℝ ∞ u →
        (∫ y in ball z r, (ait u y) ^ 2) + (κ ^ 2 / 2) *
            (∫ y in ball z r, ∑ i, ∑ j, (akD i j u y) ^ 2) ≤
          B * (∫ y in closedBall z (2 * r),
            (ait u y - ∑ i, ∑ j, a i j y * akD i j u y) ^ 2 +
              u y ^ 2 + ∑ i, (wW i u y) ^ 2) := by
  obtain ⟨s, hs, hsU, atg⟩ := ad3C hU ha hz hκ aZT
  let χ : ContDiffBump z :=
    { rIn := s / 4
      rOut := s / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let K := closedBall z (s / 2)
  have hK : Ql K := isCompact_closedBall _ _
  have hKU : K ⊆ U := (closedBall_subset_closedBall (by linarith : s / 2 ≤ s)).trans hsU
  have hχK : tsupport χ = K := χ.tsupport_eq
  have hχs : tsupport χ ⊆ ball z s := by
    rw [hχK]
    exact closedBall_subset_ball (by linarith)
  let q : l9 n → ℝ := fun y => ait χ y -
    ∑ i, ∑ j, a i j y * akD i j χ y
  let b : Fin n → l9 n → ℝ := fun i y =>
    -(∑ j, (a i j y + a j i y) * wW j χ y)
  have hq : Qi q K := by
    apply (dwj χ.contDiff).continuous.continuousOn.sub
    exact continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ =>
      ((ha i j).continuousOn.mono hKU).mul (dwh χ.contDiff i j).continuous.continuousOn))
  have hb (i : Fin n) : Qi (b i) K := by
    apply ContinuousOn.neg
    exact continuousOn_finsetSum _ (fun j _ =>
      (((ha i j).continuousOn.mono hKU).add ((ha j i).continuousOn.mono hKU)).mul
        (aVa χ.contDiff j).continuous.continuousOn)
  let C : l9 n → ℝ := fun y => χ y ^ 2 + q y ^ 2 + ∑ i, b i y ^ 2
  have hC : Qi C K :=
    ((χ.continuous.continuousOn.pow 2).add (hq.pow 2)).add
      (continuousOn_finsetSum _ (fun i _ => (hb i).pow 2))
  obtain ⟨M, hM⟩ := hK.bddAbove_image hC
  let L := max M 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCL (y : l9 n) (hy : y ∈ K) : C y ≤ L :=
    (hM ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  refine ⟨s / 4, by positivity, ?_, 6 * L, by positivity, ?_⟩
  · convert hKU using 1
    congr 1
    ring
  intro u hu
  let v : l9 n → ℝ := fun y => χ y * u y
  let P (w : l9 n → ℝ) : l9 n → ℝ := fun y =>
    ait w y - ∑ i, ∑ j, a i j y * akD i j w y
  let F : l9 n → ℝ := fun y => P u y ^ 2 + u y ^ 2 + ∑ i, wW i u y ^ 2
  have hv : Qg ℝ ∞ v := χ.contDiff.mul hu
  have hvc : Qd v := χ.hasCompactSupport.mul_right
  have hvs : tsupport v ⊆ tsupport χ := tsupport_mul_subset_left
  have hPv (y : l9 n) : P v y = χ y * P u y + q y * u y +
      ∑ i, b i y * wW i u y := ad3X χ.contDiff hu a y
  have hpoint (y : l9 n) (hy : y ∈ K) : P v y ^ 2 ≤ 3 * L * F y := by
    have hsum : 0 ≤ ∑ i, b i y ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have oR : 0 ≤ ∑ i, wW i u y ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hχL : χ y ^ 2 ≤ L := by have := hCL y hy; dsimp only [C] at this; nlinarith [sq_nonneg (q y)]
    have hqL : q y ^ 2 ≤ L := by have := hCL y hy; dsimp only [C] at this; nlinarith [sq_nonneg (χ y)]
    have hbL : (∑ i, b i y ^ 2) ≤ L := by have := hCL y hy; dsimp only [C] at this; nlinarith [sq_nonneg (χ y), sq_nonneg (q y)]
    have hχP := mul_le_mul_of_nonneg_right hχL (sq_nonneg (P u y))
    have hqu := mul_le_mul_of_nonneg_right hqL (sq_nonneg (u y))
    have hbg := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => b i y)
      (fun i => wW i u y)).trans (mul_le_mul_of_nonneg_right hbL oR)
    rw [hPv]
    dsimp only [F]
    nlinarith [sq_nonneg (χ y * P u y - q y * u y),
      sq_nonneg (χ y * P u y - ∑ i, b i y * wW i u y),
      sq_nonneg (q y * u y - ∑ i, b i y * wW i u y)]
  have dBc (w : l9 n → ℝ) (hw : Qg ℝ ∞ w) : Qi (P w) K := by
    apply (dwj hw).continuous.continuousOn.sub
    exact continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ =>
      ((ha i j).continuousOn.mono hKU).mul (dwh hw i j).continuous.continuousOn))
  have hFi : IntegrableOn F K := by
    apply ContinuousOn.integrableOn_compact hK
    exact (((dBc u hu).pow 2).add (hu.continuous.continuousOn.pow 2)).add
      (continuousOn_finsetSum _ (fun i _ => (aVa hu i).continuous.continuousOn.pow 2))
  have hPi : IntegrableOn (fun y => P v y ^ 2) K :=
    ((dBc v hv).pow 2).integrableOn_compact hK
  have hbound := integral_mono_ae hPi (hFi.const_mul (3 * L))
    (by filter_upwards [ae_restrict_mem hK.measurableSet] with y hy; exact hpoint y hy)
  rw [integral_const_mul] at hbound
  have abY (y : l9 n) (hy : y ∉ K) : P v y = 0 := by
    have hnot : y ∉ tsupport v := fun h => hy (hχK ▸ hvs h)
    have ht : ait v y = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hnot ((tsupport_fderiv_apply_subset ℝ (0, 1)) h))
    have hd (i j : Fin n) : akD i j v y = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hnot (((tsupport_fderiv_apply_subset ℝ (ajA i)).trans
        (tsupport_fderiv_apply_subset ℝ (ajA j))) h))
    simp only [P, ht, hd, mul_zero, Finset.sum_const_zero, sub_self]
  have arT : (∫ y in K, P v y ^ 2) = ∫ y, P v y ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [abY y hy]; norm_num)
  rw [arT] at hbound
  have zQ := atg v hv hvc (hvs.trans hχs)
  have heq : EqOn v u (ball z (s / 4)) := by
    intro y hy
    change χ y * u y = u y
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
  have htime (y : l9 n) (hy : y ∈ ball z (s / 4)) : ait u y = ait v y := by
    exact congrArg (fun A : l9 n →L[ℝ] ℝ => A (0, 1))
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)).fderiv_eq.symm
  have kJ (i j : Fin n) (y : l9 n) (hy : y ∈ ball z (s / 4)) :
      akD i j u y = akD i j v y := by
    have he : EqOn (wW j v) (wW j u) (ball z (s / 4)) := by
      intro x hx
      exact congrArg (fun A : l9 n →L[ℝ] ℝ => A (ajA j))
        (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)).fderiv_eq
    exact congrArg (fun A : l9 n →L[ℝ] ℝ => A (ajA i))
      (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)).fderiv_eq.symm
  have a0p : (∫ y in ball z (s / 4), ait u y ^ 2) ≤ ∫ y, ait v y ^ 2 := by
    rw [setIntegral_congr_fun isOpen_ball.measurableSet (fun y hy => by rw [htime y hy])]
    exact setIntegral_le_integral (nAb hv hvc)
      (Eventually.of_forall (fun y => sq_nonneg _))
  have crV : (∫ y in ball z (s / 4), ∑ i, ∑ j, akD i j u y ^ 2) ≤
      ∫ y, ∑ i, ∑ j, akD i j v y ^ 2 := by
    have he : (∫ y in ball z (s / 4), ∑ i, ∑ j, akD i j u y ^ 2) =
        ∫ y in ball z (s / 4), ∑ i, ∑ j, akD i j v y ^ 2 := by
      apply setIntegral_congr_fun isOpen_ball.measurableSet
      intro y hy
      simp_rw [kJ _ _ y hy]
    rw [he]
    exact setIntegral_le_integral
      (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
        i9K hv hvc i j)))
      (Eventually.of_forall (fun y => Finset.sum_nonneg (fun i _ =>
        Finset.sum_nonneg (fun j _ => sq_nonneg _))))
  have hfinal := (add_le_add a0p (mul_le_mul_of_nonneg_left crV
    (by positivity : 0 ≤ κ ^ 2 / 2))).trans zQ
  have htarget : closedBall z (2 * (s / 4)) = K := by dsimp only [K]; congr 1; ring
  rw [htarget]
  change _ ≤ 6 * L * ∫ y in K, F y
  change _ ≤ 2 * ∫ y, P v y ^ 2 at hfinal
  nlinarith
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open Set Filter MeasureTheory
open Poincare.Analysis.Convolution
open scoped ContDiff Topology ENNReal
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Poincare.Analysis.Sobolev.bgM
open Poincare.Analysis.Sobolev.bgM
open Canonical
local instance {n : ℕ} : Measure.IsAddHaarMeasure (volume : Measure (l9 n)) := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
theorem ad4R
    {n : ℕ} {s : Set (l9 n)} (hs : IsOpen s)
    {f : l9 n → ℝ} (hf : MemLp f 2 (volume.restrict s))
    (u : ℕ → l9 n → ℝ) (hu : ∀ m, Qq ℝ 1 (u m) s)
    {ι : Type*} [Fintype ι] (b : ι → l9 n)
    (hU : ∀ m, MemLp (u m) 2 (volume.restrict s))
    (hV : ∀ m i, MemLp
      (fun z => fderiv ℝ (u m) z (b i)) 2 (volume.restrict s))
    (hlim : Tendsto (fun m => (hU m).toLp (u m)) atTop (𝓝 (hf.toLp f)))
    {B : ℝ} (hB : ∀ m, (∑ i, ‖(hV m i).toLp
      (fun z => fderiv ℝ (u m) z (b i))‖ ^ 2) ≤ B) :
    ∃ V : ι → Lp ℝ 2 (volume.restrict s), ∃ k : ℕ → ℕ, StrictMono k ∧
      (∀ i, aLL
        (fun m => (hV (k m) i).toLp
          (fun z => fderiv ℝ (u (k m)) z (b i))) (V i)) ∧
      (∀ i (phi : l9 n → ℝ), Qg ℝ ∞ phi → Qd phi →
        tsupport phi ⊆ s →
        (∫ z in s, phi z • V i z) = -(∫ z in s, fderiv ℝ phi z (b i) • f z)) ∧
      (∑ i, ‖V i‖ ^ 2) ≤ liminf
        (fun m => ∑ i, ‖(hV (k m) i).toLp
          (fun z => fderiv ℝ (u (k m)) z (b i))‖ ^ 2) atTop ∧
      (∑ i, ‖V i‖ ^ 2) ≤ B := by
  obtain ⟨A, hA⟩ := (Metric.isBounded_range_of_tendsto _ hlim).exists_norm_le
  obtain ⟨u₀, V, k, hk, hu₀, hVv, hdist, fKE, zQ⟩ :=
    r9w hs u hu b hU hV
      (fun m => hA _ (mem_range_self m)) hB
  have nAc : u₀ = hf.toLp f :=
    jis (hlim.comp hk.tendsto_atTop) hu₀
  refine ⟨V, k, hk, hVv, ?_, fKE, zQ⟩
  intro i phi jw hc hsub
  rw [hdist i phi jw hc hsub, nAc]
  congr 1
  exact integral_congr_ae (hf.coeFn_toLp.mono fun z hz =>
    congrArg (fun y => fderiv ℝ phi z (b i) • y) hz)
private theorem ad4S
    {n : ℕ} (s : Set (l9 n)) {f : l9 n → ℝ} (hf : MemLp f 2 volume)
    {u : ℕ → l9 n → ℝ} (hU : ∀ m, MemLp (u m) 2 volume)
    (hlim : Tendsto (fun m => (hU m).toLp (u m)) atTop (𝓝 (hf.toLp f))) :
    Tendsto (fun m => ((hU m).restrict s).toLp (u m)) atTop
      (𝓝 ((hf.restrict s).toLp f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε] with m hm
  have hnorm := ENNReal.toReal_mono ((hU m).sub hf).eLpNorm_ne_top
    (eLpNorm_mono_measure (u m - f) (Measure.restrict_le_self (s := s)))
  have hdist : dist (((hU m).restrict s).toLp (u m)) ((hf.restrict s).toLp f) ≤
      dist ((hU m).toLp (u m)) (hf.toLp f) := by
    simpa only [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp] using hnorm
  exact hdist.trans_lt hm
theorem ad4T
    {n : ℕ} {s : Set (l9 n)} (hs : IsOpen s)
    {u ρ : l9 n → ℝ} (hu : MemLp u 2 volume)
    (hρ : Qg ℝ ∞ ρ) (hρc : Qd ρ)
    (al5 : (∫ y, ρ y) = 1) {r : ℕ → ℝ} (hr : ∀ m, 0 < r m)
    (bOW : Tendsto r atTop (𝓝 0))
    {ι : Type*} [Fintype ι] (b : ι → l9 n)
    (hV : ∀ m i, MemLp
      (fun z => fderiv ℝ (aBP u ρ (r m)) z (b i)) 2 (volume.restrict s))
    {B : ℝ} (hB : ∀ m, (∑ i, ‖(hV m i).toLp
      (fun z => fderiv ℝ (aBP u ρ (r m)) z (b i))‖ ^ 2) ≤ B) :
    ∃ V : ι → Lp ℝ 2 (volume.restrict s), ∃ k : ℕ → ℕ, StrictMono k ∧
      (∀ i, aLL
        (fun m => (hV (k m) i).toLp
          (fun z => fderiv ℝ (aBP u ρ (r (k m))) z (b i))) (V i)) ∧
      (∀ i (phi : l9 n → ℝ), Qg ℝ ∞ phi → Qd phi →
        tsupport phi ⊆ s →
        (∫ z in s, phi z • V i z) = -(∫ z in s, fderiv ℝ phi z (b i) • u z)) ∧
      (∑ i, ‖V i‖ ^ 2) ≤ liminf
        (fun m => ∑ i, ‖(hV (k m) i).toLp
          (fun z => fderiv ℝ (aBP u ρ (r (k m))) z (b i))‖ ^ 2) atTop ∧
      (∑ i, ‖V i‖ ^ 2) ≤ B := by
  obtain ⟨hU, hlim⟩ := ad4a hu hρ hρc al5 hr bOW
  have hsmooth (m : ℕ) : Qq ℝ 1 (aBP u ρ (r m)) s := by
    have hsm : Qg ℝ ∞ (aBP u ρ (r m)) := by
      apply g3t (hu.locallyIntegrable (by norm_num))
      · exact contDiff_const.mul (hρ.comp (contDiff_id.const_smul (r m)⁻¹))
      · exact (hρc.comp_homeomorph
          (Homeomorph.smul (Units.mk0 (r m)⁻¹ (inv_ne_zero (hr m).ne')))).mul_left
    exact (hsm.of_le (by norm_num)).contDiffOn
  exact ad4R hs (hu.restrict s)
    (fun m => aBP u ρ (r m)) hsmooth b (fun m => (hU m).restrict s) hV
    (ad4S s hu hU hlim) hB
theorem r9K
    {n : ℕ} {u ρ : l9 n → ℝ} (hu : MemLp u 2 volume)
    (hρ : Qg ℝ ∞ ρ) (hρc : Qd ρ)
    {r : ℝ} (hr : 0 < r) (v : l9 n) :
    MemLp (fun z => fderiv ℝ (aBP u ρ r) z v) 2 volume := by
  have jg : Qg ℝ ∞ (aqB ρ r) :=
    contDiff_const.mul (hρ.comp (contDiff_id.const_smul r⁻¹))
  have hcompact : Qd (aqB ρ r) :=
    (hρc.comp_homeomorph
      (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))).mul_left
  have he : (fun z => fderiv ℝ (aBP u ρ r) z v) =
      asz (fun y => fderiv ℝ (aqB ρ r) y v) u := by
    funext z
    exact kBp (hu.locallyIntegrable (by norm_num)) jg hcompact z v
  rw [he]
  exact d1J hu
    ((jg.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    (hcompact.fderiv_apply ℝ v)
theorem r9L
    {n : ℕ} {s : Set (l9 n)} (hs : IsOpen s)
    {u ρ : l9 n → ℝ} (hu : MemLp u 2 volume)
    (hρ : Qg ℝ ∞ ρ) (hρc : Qd ρ)
    (al5 : (∫ y, ρ y) = 1) {r : ℕ → ℝ} (hr : ∀ m, 0 < r m)
    (bOW : Tendsto r atTop (𝓝 0))
    {ι : Type*} [Fintype ι] (b : ι → l9 n)
    {B : ℝ} (hB : ∀ m, (∫ z in s,
      ∑ i, (fderiv ℝ (aBP u ρ (r m)) z (b i)) ^ 2) ≤ B) :
    ∃ V : ι → Lp ℝ 2 (volume.restrict s),
      (∀ i (phi : l9 n → ℝ), Qg ℝ ∞ phi → Qd phi →
        tsupport phi ⊆ s →
        (∫ z in s, phi z • V i z) = -(∫ z in s, fderiv ℝ phi z (b i) • u z)) ∧
      (∑ i, ‖V i‖ ^ 2) ≤ B := by
  have hV (m : ℕ) (i : ι) : MemLp
      (fun z => fderiv ℝ (aBP u ρ (r m)) z (b i)) 2 (volume.restrict s) :=
    (r9K hu hρ hρc (hr m) (b i)).restrict s
  have hnorm (m : ℕ) (i : ι) :
      ‖(hV m i).toLp (fun z => fderiv ℝ (aBP u ρ (r m)) z (b i))‖ ^ 2 =
        ∫ z in s, (fderiv ℝ (aBP u ρ (r m)) z (b i)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hV m i).coeFn_toLp] with z hz
    simp [hz, pow_two]
  have hB' (m : ℕ) : (∑ i, ‖(hV m i).toLp
      (fun z => fderiv ℝ (aBP u ρ (r m)) z (b i))‖ ^ 2) ≤ B := by
    simp_rw [hnorm]
    rw [← integral_finsetSum _ (fun i _ => (hV m i).integrable_sq)]
    exact hB m
  obtain ⟨V, k, hk, aaj, hdist, nW, hbound⟩ :=
    ad4T hs hu hρ hρc al5 hr bOW b hV hB'
  exact ⟨V, hdist, hbound⟩
end Poincare.Analysis.acI.aq7.Interior
end
end
section
set_option autoImplicit true
open Set MeasureTheory Filter
open Poincare.Analysis.Convolution
open scoped ContDiff Topology Convolution
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
local instance {n : ℕ} : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
theorem ad4e
    {n : ℕ} {C : Coefficients n} {u ρ χ : l9 n → ℝ}
    {U : Set (l9 n)} {κ : ℝ}
    (aCM : ∀ i j, Qg ℝ ∞ (C.principal i j))
    (cFD : ∀ i j, Qd (C.principal i j))
    (bFa : ∀ i, Qg ℝ ∞ (C.drift i))
    (c6z : ∀ i, Qd (C.drift i))
    (d1H : Qg ℝ ∞ C.zeroth)
    (c6A : Qd C.zeroth)
    (hu : Qo u) (huc : Qd u)
    (hw : cg6 C u U)
    (hρ : Qg ℝ ∞ ρ) (hρc : Qd ρ)
    (hχ : Qg ℝ ∞ χ) (hχc : Qd χ)
    (hκ : 0 < κ)
    (aZT : ∀ z ∈ tsupport χ, ∀ ξ : Euclid n,
      κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, C.principal i j z * ξ i * ξ j) :
    ∃ B : ℝ, 0 < B ∧ ∀ r > 0,
      (∀ z ∈ tsupport χ,
        tsupport (a44 (aqB ρ r) z) ⊆ U) →
      (∫ z, ∑ i, (χ z * wW i (aBP u ρ r) z) ^ 2) ≤ B := by
  obtain ⟨M, hMpos, c0r, ad4v, ad4w⟩ :=
    ad28 aCM cFD bFa c6z
      d1H c6A hu huc (hρ.of_le (by simp)) hρc
  obtain ⟨B, am1, hB⟩ := ad3N (M := M)
    hκ hMpos.le aCM hχ hχc aZT
  refine ⟨B, am1, ?_⟩
  intro r hr hs
  let η : l9 n → ℝ := aqB ρ r
  have hη : Qg ℝ ∞ η :=
    contDiff_const.mul (hρ.comp (contDiff_id.const_smul r⁻¹))
  have hηc : Qd η :=
    (hρc.comp_homeomorph
      (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))).mul_left
  have hconv {k g : l9 n → ℝ} (hk : Qg ℝ ∞ k)
      (hkc : Qd k) (hg : Qo g) :
      Qg ℝ ∞ (asz k g) :=
    g3t hg.locallyIntegrable hk hkc
  have hval : Qg ℝ ∞ (aBP u ρ r) :=
    hconv hη hηc hu
  let d : Fin n → l9 n → ℝ := fun i y =>
    C.drift i y + ∑ j, wW j (C.principal j i) y
  have hd : ∀ i, Qg ℝ ∞ (d i) := fun i =>
    (bFa i).add (ContDiff.sum (fun j _ =>
      aVa (aCM j i) j))
  have hH : Qg ℝ ∞ (fun y =>
      (∑ i, wW i (d i) y) - C.zeroth y) :=
    (ContDiff.sum (fun i _ => aVa (hd i) i)).sub d1H
  have hscalar : Qg ℝ ∞ (nz6 C u ρ r) :=
    hconv hη hηc (hH.continuous.mul hu)
  have aqc : ∀ i, Qg ℝ ∞ (nz7 C u ρ r i) := by
    intro i
    have hterm (j : Fin n) : Qg ℝ ∞ (fun z =>
        C.principal i j z * wW j (aBP u ρ r) z -
          asz (fun y => wW j η y)
            (fun w => C.principal i j w * u w) z +
          asz η
            (fun w => wW j (C.principal i j) w * u w) z) :=
      (((aCM i j).mul (aVa hval j)).sub
        (hconv (aVa hη j)
          (hηc.fderiv_apply ℝ (ajA j))
          ((aCM i j).continuous.mul hu))).add
        (hconv hη hηc
          ((aVa (aCM i j) j).continuous.mul hu))
    exact (ContDiff.sum (fun j _ => hterm j)).neg.sub
      (hconv hη hηc ((hd i).continuous.mul hu))
  apply hB hval hscalar aqc
  · exact fun z _ => c0r r hr z
  · exact fun z _ => ad4v r hr z
  · exact fun i z _ => ad4w r hr i z
  · intro z hz
    exact cg6.ad3T aCM bFa d1H hu hw
      hη hηc (hs z hz)
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal Convolution
namespace Poincare.Analysis.Sobolev.nFR
open dMN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem sfK : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ≠ 0 ∧ |h| ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with h hh hb
  exact ⟨hh, le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hb)⟩
private theorem aewM {v : E → ℝ} (hv : Qg ℝ 1 v)
    (k : Fin d) {V : Set E} (hV : IsOpen V) (hVc : Ql (closure V)) :
    Tendsto (fun h : ℝ => eLpNorm
      (fun x => oI k h v x - fderiv ℝ v x (EuclideanSpace.single k 1))
      2 (volume.restrict V)) (𝓝[≠] 0) (𝓝 0) := by
  let dv : E → ℝ := fun x => fderiv ℝ v x (EuclideanSpace.single k 1)
  have a6j : Qo dv :=
    (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨R, hVR⟩ := hVc.isBounded.subset_closedBall (0 : E)
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : E) (R + 1)).exists_bound_of_continuousOn
    (hv.continuous_fderiv one_ne_zero).continuousOn
  let C : ℝ := max C₀ 0
  have hC (x : E) (hx : x ∈ Metric.closedBall 0 (R + 1)) : ‖fderiv ℝ v x‖ ≤ C :=
    (hC₀ x hx).trans (le_max_left _ _)
  have hxn (x : E) (hx : x ∈ V) : ‖x‖ ≤ R := by
    simpa using hVR (subset_closure hx)
  have hxb (x : E) (hx : x ∈ V) : x ∈ Metric.closedBall 0 (R + 1) := by
    simpa using (hxn x hx).trans (by linarith : R ≤ R + 1)
  have hbound (h : ℝ) (hh : h ≠ 0) (hh1 : |h| ≤ 1) (x : E) (hx : x ∈ V) :
      ‖oI k h v x - dv x‖ ≤ 2 * C := by
    have hyb : x + h • EuclideanSpace.single k 1 ∈ Metric.closedBall (0 : E) (R + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        _ ≤ ‖x‖ + ‖h • EuclideanSpace.single k (1 : ℝ)‖ := norm_add_le _ _
        _ = ‖x‖ + |h| := by simp [norm_smul, Real.norm_eq_abs]
        _ ≤ R + 1 := add_le_add (hxn x hx) hh1
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hv.differentiable_one y) hC (convex_closedBall (0 : E) (R + 1))
      (hxb x hx) hyb
    have hdq : ‖oI k h v x‖ ≤ C := by
      rw [a3Y k hh, norm_div, Real.norm_eq_abs]
      apply (div_le_iff₀ (abs_pos.mpr hh)).mpr
      simpa [norm_smul, Real.norm_eq_abs] using hmv
    have hdv : ‖dv x‖ ≤ C := by
      have hop := (fderiv ℝ v x).le_opNorm (EuclideanSpace.single k (1 : ℝ))
      have kSd : ‖dv x‖ ≤ ‖fderiv ℝ v x‖ := by simpa [dv] using hop
      exact kSd.trans (hC x (hxb x hx))
    exact (norm_sub_le _ _).trans ((add_le_add hdq hdv).trans_eq (by ring))
  have hvol : (volume : Measure E) V < ∞ :=
    (measure_mono subset_closure).trans_lt hVc.measure_lt_top
  let : IsFiniteMeasure (volume.restrict V) := ⟨by simpa using hvol⟩
  have hint : Tendsto
      (fun h : ℝ => ∫⁻ x, (‖oI k h v x - dv x‖ₑ : ℝ≥0∞) ^ 2
        ∂(volume.restrict V)) (𝓝[≠] 0) (𝓝 0) := by
    have ht := tendsto_lintegral_filter_of_dominated_convergence'
      (μ := volume.restrict V) (l := 𝓝[≠] (0 : ℝ))
      (F := fun h x => (‖oI k h v x - dv x‖ₑ : ℝ≥0∞) ^ 2)
      (f := fun _ => (0 : ℝ≥0∞)) (fun _ => (ENNReal.ofReal (2 * C)) ^ 2)
      (Eventually.of_forall fun h => by
        have hm : Measurable (fun x => (‖oI k h v x - dv x‖ₑ : ℝ≥0∞)) :=
          ((faI k h hv.continuous).sub a6j).measurable.enorm
        exact (hm.pow_const 2).aemeasurable) ?_ ?_ ?_
    · simpa using ht
    · filter_upwards [sfK] with h hh
      filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
      apply pow_le_pow_left' _ 2
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hbound h hh.1 hh.2 x hx)
    · simp only [lintegral_const]
      finiteness
    · exact Eventually.of_forall fun x => by
        have hp : Tendsto (fun h => (‖oI k h v x - dv x‖ₑ : ℝ≥0∞))
            (𝓝[≠] 0) (𝓝 0) := by
          simpa [dv] using ((sey hv k x).sub_const
            (fderiv ℝ v x (EuclideanSpace.single k 1))).enorm
        simpa only [Function.comp_def, zero_pow (by norm_num : 2 ≠ 0)] using
          ((ENNReal.continuous_pow                   2).tendsto 0).comp hp
  have hr := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hint
  convert! hr using 1
  · funext h
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    norm_num [dv, ENNReal.rpow_natCast]
  · norm_num
private theorem sfL {u : E → ℝ} (hu : MemLp u 2 volume)
    (k : Fin d) (h : ℝ) : MemLp (oI k h u) 2 volume := by
  by_cases hh : h = 0
  · simp only [hh, dkv]
    exact MemLp.zero
  · rw [kNw k hh]
    simpa only [div_eq_mul_inv, Pi.sub_apply] using
      ((d3X k h hu).sub hu).mul_const h⁻¹
private theorem gmG {u v g q : E → ℝ} (k : Fin d)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hg : MemLp g 2 volume) (hq : MemLp q 2 volume)
    (hgu : Weak.aaK k g u univ)
    (hqv : Weak.aaK k q v univ) :
    Weak.aaK k (g - q) (u - v) univ := by
  intro φ hφ hc hs
  have bgL : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have cOC : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single k 1)) 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  have h1 := hgu φ hφ hc hs
  have h2 := hqv φ hφ hc hs
  simp only [Measure.restrict_univ] at h1 h2 ⊢
  simp only [Pi.sub_apply, sub_mul]
  have hs1 := integral_sub (hu.integrable_mul cOC) (hv.integrable_mul cOC)
  have hs2 := integral_sub (hg.integrable_mul bgL) (hq.integrable_mul bgL)
  simp only [Pi.mul_apply] at hs1 hs2
  rw [hs1, hs2, h1, h2]
  ring
private theorem aewN {ε : ℝ} (hε : 0 < ε) (u : E → ℝ) :
    aI1 hε u =
      u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] azq hε := by
  funext x
  unfold aI1
  rw [convolution_lsmul, convolution_lsmul_swap]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by simp [smul_eq_mul, mul_comm]
theorem sfJ
    {u g : E → ℝ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (k : Fin d) (aaj : Weak.aaK k g u Set.univ)
    {V : Set E} (hV : IsOpen V) (hVc : Ql (closure V)) :
    Tendsto (fun h : ℝ => eLpNorm (fun x => oI k h u x - g x)
      2 (volume.restrict V)) (𝓝[≠] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases iLg : ε = ∞
  · simp [iLg]
  let a : ℝ≥0∞ := ENNReal.ofReal (ε.toReal / 3)
  have ha : 0 < a := ENNReal.ofReal_pos.mpr
    (div_pos (ENNReal.toReal_pos hε.ne' iLg) (by norm_num))
  obtain ⟨δ, hδ, happ⟩ := Euclidean.nCn
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hg ha
  let v : E → ℝ := aI1 hδ u
  let q : E → ℝ := aI1 hδ g
  have akM : eLpNorm (q - g) 2 volume ≤ a := by
    change eLpNorm (fun x => q x - g x) 2 volume ≤ a
    simpa only [q, aewN hδ, Pi.sub_apply] using happ δ hδ le_rfl
  have sfM := hu.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have aewO := hg.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hvs : Qg ℝ (⊤ : ℕ∞) v := fER hδ sfM
  have hqs : Qg ℝ (⊤ : ℕ∞) q := fER hδ aewO
  have hv : MemLp v 2 volume :=
    ⟨hvs.continuous.aestronglyMeasurable, (nEW hδ hu).trans_lt hu.2⟩
  have hq : MemLp q 2 volume :=
    ⟨hqs.continuous.aestronglyMeasurable, (nEW hδ hg).trans_lt hg.2⟩
  have hderiv (x : E) : fderiv ℝ v x (EuclideanSpace.single k 1) = q x :=
    nEf hδ sfM aaj x
  have ilG : Weak.aaK k q v univ := by
    have heq : (fun x => fderiv ℝ v x (EuclideanSpace.single k 1)) = q := funext hderiv
    rw [← heq]
    exact Weak.aaK.of_contDiff isOpen_univ (hvs.of_le (by norm_cast))
  have hsub := gmG k hu hv hg hq aaj ilG
  have hsmooth : Tendsto
      (fun h : ℝ => eLpNorm (fun x => oI k h v x - q x) 2 (volume.restrict V))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [hderiv] using aewM (hvs.of_le (by norm_cast)) k hV hVc
  filter_upwards [sfK, ENNReal.tendsto_nhds_zero.mp hsmooth a ha] with h hh hmid
  have fO : eLpNorm (oI k h (u - v)) 2 (volume.restrict V) ≤ a := by
    have hb := aeqg (hu.sub hv) (hg.sub hq) k hsub
      isOpen_univ hV hVc (show (0 : ℝ) < 1 by norm_num) (subset_univ _) hh.1 hh.2
    simp only [Measure.restrict_univ] at hb
    exact hb.trans (by simpa only [eLpNorm_sub_comm] using akM)
  have apq : eLpNorm (q - g) 2 (volume.restrict V) ≤ a :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans akM
  have hA := (sfL (hu.sub hv) k h).restrict V
  have hB := ((sfL hv k h).restrict V).sub (hq.restrict V)
  have hC := (hq.sub hg).restrict V
  have hsum : a + a + a = ε := by
    dsimp [a]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    convert ENNReal.ofReal_toReal iLg using 1
    congr 1
    ring
  calc
    _ = eLpNorm (fun x =>
        (oI k h (u - v) x + (oI k h v x - q x)) + (q x - g x))
        2 (volume.restrict V) := by
      congr 1
      funext x
      simp only [aerF, Pi.sub_apply]
      ring
    _ ≤ (eLpNorm (oI k h (u - v)) 2 (volume.restrict V) +
          eLpNorm (fun x => oI k h v x - q x) 2 (volume.restrict V)) +
        eLpNorm (q - g) 2 (volume.restrict V) :=
      (eLpNorm_add_le (hA.add hB).1 hC.1 (by norm_num)).trans
        (add_le_add (eLpNorm_add_le hA.1 hB.1 (by norm_num)) le_rfl)
    _ ≤ a + a + a := add_le_add (add_le_add fO hmid) apq
    _ = ε := hsum
end Poincare.Analysis.Sobolev.nFR
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Poincare.Analysis.Sobolev.dyO
open Weak aPG eM0 Poincare.Analysis.Sobolev.Euclidean
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem sfQ {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ))
    {u : E → ℝ} (hc : Qd u) (hu : awB (ENNReal.ofReal p) u (acT d)) :
    MemLp u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)))
      (volume.restrict (acT d)) := by
  have hpe : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hv : ac4 1 (ENNReal.ofReal p) (dPY u) univ :=
    ac4.cOY.mpr (oxy hpe ENNReal.ofReal_ne_top hu)
  have hb := cYz.jiU.jiW
    hp hpd isOpen_univ hv (oxz hc) (subset_univ _)
  have hnorm : eLpNorm (dPY u)
      (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) (volume.restrict univ) < ⊤ := by
    refine hb.trans_lt ?_
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top d))
      (g9V hv)
  have hvq : MemLp (dPY u)
      (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume := by
    simpa only [Measure.restrict_univ] using
      (show MemLp (dPY u) _ (volume.restrict univ) from
        ⟨hv.memLp.aestronglyMeasurable, hnorm⟩)
  apply (hvq.restrict (acT d)).ae_eq
  filter_upwards [ae_restrict_mem ayw.measurableSet] with x hx
  exact oxA u hx
theorem k8B (k : ℕ) {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ))
    {u : E → ℝ} (hc : Qd u)
    (hu : ac4 (k + 1) (ENNReal.ofReal p) u {x : E | 0 < x 0}) :
    ac4 k (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) u {x : E | 0 < x 0} := by
  have hpe : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hqe : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)) := by
    simpa only [ENNReal.ofReal_one, cYz.dAw.cZZ] using ENNReal.ofReal_le_ofReal
      (cYz.dAw.kCt hp hpd)
  induction k generalizing u with
  | zero => exact ac4.kTy.mpr (sfQ hp hpd hc hu.aDZ)
  | succ k ih =>
    let K := tsupport u
    let g (i : Fin d) := bx3 (ENNReal.ofReal p) (acT d) K
      1 (fun _ : Fin 1 => i) u
    have hgc (i : Fin d) : Qd (g i) :=
      k8C hc (isClosed_tsupport u) (subset_refl _) 1 _
    have hg (i : Fin d) : ac4 (k + 1) (ENNReal.ofReal p) (g i) (acT d) := by
      simpa using jvd hpe ayw (isClosed_tsupport u)
        1 (k + 1 + 1) (by omega) (fun _ : Fin 1 => i) hu (subset_refl _)
    have k9q (i : Fin d) : g i =ᵐ[volume.restrict (acT d)]
        afg (ENNReal.ofReal p) i u (acT d) := by
      have h := h7B hpe ayw
        (isClosed_tsupport u) 1 (k + 1 + 1) (by omega) (fun _ : Fin 1 => i) hu (subset_refl _)
      simpa only [cQx, dmB] using h
    apply i90 ayw hqe
      (sfQ hp hpd hc hu.aDZ)
    · intro i
      exact (bu0 hqe ayw (k9q i)).mp (ih (hgc i) (hg i))
    · intro i
      exact aMo hu.aDZ i
end Poincare.Analysis.Sobolev.dyO
end
end
section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Poincare.Analysis.Sobolev.dyO
open Weak aPG Poincare.Analysis.Sobolev.Euclidean
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem aexa {p : ℝ≥0∞} (hp : 1 ≤ p) {u : E → ℝ}
    (hu0 : aLR 2 u (acT d)) (hu : awB p u (acT d)) :
    awB p ((acT d).indicator u) univ := by
  let g (i : Fin d) := afg 2 i u (acT d)
  have hg2 (i : Fin d) : MemLp (g i) 2 (volume.restrict (acT d)) :=
    aXW hu0.1 i
  have hgp (i : Fin d) : MemLp (g i) p (volume.restrict (acT d)) := by
    have hae := cYz.jaS.kCr
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hp ayw hu0.1 hu i
    exact (aXW hu i).ae_eq hae.symm
  let w : aLN (ENNReal.ofReal (2 : ℝ)) u (acT d) :=
    { memLp := by simpa using hu0.1.1
      ak8 := fun x => WithLp.toLp 2 (fun i => g i x)
      aJC := fun i => by simpa using hg2 i
      aWg := fun i => aMo hu0.1 i }
  have eG1 : aLR (ENNReal.ofReal (2 : ℝ)) u (acT d) := by simpa using hu0
  have aaj (i : Fin d) : aaK i ((acT d).indicator (g i))
      ((acT d).indicator u) univ :=
    (eIX ayw (by norm_num : (1 : ℝ) < 2) eG1 w).aWg i
  refine ⟨?_, fun i => ⟨(acT d).indicator (g i), ?_, aaj i⟩⟩
  · simpa only [Measure.restrict_univ] using
      (memLp_indicator_iff_restrict ayw.measurableSet).mpr hu.1
  · simpa only [Measure.restrict_univ] using
      (memLp_indicator_iff_restrict ayw.measurableSet).mpr (hgp i)
end Poincare.Analysis.Sobolev.dyO
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Poincare.Analysis.Sobolev.aPG
open Weak dM7 bR5
open Poincare.Analysis.Elliptic
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem sfz {u v : E → ℝ}
    (huv : EqOn u v (acT d)) (k : Fin d) (hk : k ≠ 0) (h : ℝ) :
    EqOn (oI k h u) (oI k h v) (acT d) := by
  intro x hx
  by_cases hh : h = 0
  · simp [hh]
  have hs : x + h • EuclideanSpace.single k 1 ∈ acT d := by
    simpa [acT, PiLp.add_apply, PiLp.smul_apply, hk.symm] using hx
  rw [a3Y k hh, a3Y k hh, huv hx, huv hs]
private theorem aews {u η : E → ℝ}
    (k : Fin d) (hk : k ≠ 0) (h : ℝ) :
    EqOn (bsE k h η ((acT d).indicator u))
      (bsE k h η u) (acT d) := by
  have hi : EqOn ((acT d).indicator u) u (acT d) :=
    fun x hx => indicator_of_mem hx u
  have hd := sfz hi k hk h
  apply sfz (k := k) (hk := hk) (h := -h)
  intro x hx
  exact congrArg (fun a : ℝ => η x ^ 2 * a) (hd hx)
private theorem nFK {u : E → ℝ} {p : Fin d → E → ℝ}
    (hu : aLR 2 u (acT d))
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict (acT d)))
    (hw : ∀ i, aaK i (p i) u (acT d)) (i : Fin d) :
    aaK i ((acT d).indicator (p i)) ((acT d).indicator u) univ := by
  let w : aLN (ENNReal.ofReal (2 : ℝ)) u (acT d) :=
    { memLp := by simpa using hu.1.1
      ak8 := fun x => WithLp.toLp 2 (fun j => p j x)
      aJC := fun j => by simpa using hp j
      aWg := hw }
  have hu' : aLR (ENNReal.ofReal (2 : ℝ)) u (acT d) := by simpa using hu
  exact (eIX ayw (by norm_num : (1 : ℝ) < 2) hu' w).aWg i
theorem aewq
    {W : Set E} (hW : IsOpen W)
    {u f : E → ℝ} {p F : Fin d → E → ℝ}
    (hu : aLR 2 u (acT d))
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict (acT d)))
    (hw : ∀ i, aaK i (p i) u (acT d))
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict (W ∩ acT d)))
    (hf : MemLp f 2 (volume.restrict (W ∩ acT d)))
    (heq : ∀ φ : E → ℝ, Qg ℝ (⊤ : ℕ∞) φ → Qd φ →
      tsupport φ ⊆ W ∩ acT d →
      (∫ x in W ∩ acT d,
        ∑ i, F i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in W ∩ acT d, f x * φ x)
    {η : E → ℝ} (hη : Qg ℝ (⊤ : ℕ∞) η) (hc : Qd η)
    (k : Fin d) (hk : k ≠ 0) {h : ℝ} (hh : h ≠ 0)
    (hthick : Metric.cthickening |h| (tsupport η) ⊆ W) :
    -(∑ i, ∫ x,
      oI k h ((acT d).indicator (F i)) x *
        d1O k i h η ((acT d).indicator u)
          (fun j => (acT d).indicator (p j)) x) =
      ∫ x in W ∩ acT d, f x * bsE k h η u x := by
  let u₀ := (acT d).indicator u
  let p₀ : Fin d → E → ℝ := fun i => (acT d).indicator (p i)
  let FW : Fin d → E → ℝ := fun i => (W ∩ acT d).indicator (F i)
  let F₀ : Fin d → E → ℝ := fun i => (acT d).indicator (F i)
  let r : Fin d → E → ℝ := fun i => d1O k i h η u₀ p₀
  let q : Fin d → E → ℝ := fun i => oI k (-h) (r i)
  let v := bsE k h η u
  let v₀ := bsE k h η u₀
  have hWH : IsOpen (W ∩ acT d) := hW.inter ayw
  have hu₀ : MemLp u₀ 2 volume :=
    (memLp_indicator_iff_restrict ayw.measurableSet).mpr hu.1.1
  have hp₀ (i : Fin d) : MemLp (p₀ i) 2 volume :=
    (memLp_indicator_iff_restrict ayw.measurableSet).mpr (hp i)
  have hFW (i : Fin d) : MemLp (FW i) 2 volume :=
    (memLp_indicator_iff_restrict hWH.measurableSet).mpr (hF i)
  have hw₀ (i : Fin d) : aaK i (p₀ i) u₀ univ :=
    nFK hu hp hw i
  have hr (i : Fin d) : MemLp (r i) 2 volume :=
    sbk hu₀ hp₀ hη hc k i h
  have hq (i : Fin d) : MemLp (q i) 2 volume := b35 k (-h) (hr i)
  have hv : aLR 2 v (W ∩ acT d) :=
    aewh hW hu hη hc k hk h hthick
  have cYi : EqOn v₀ v (acT d) := aews k hk h
  have hwq (i : Fin d) : aaK i (q i) v (W ∩ acT d) := by
    have hg : aaK i (q i) v₀ univ :=
      kNx k i h hη
        (by simpa using hu₀.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        (by simpa using (hp₀ i).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)) (hw₀ i)
    intro φ hφ hφc hφs
    calc
      _ = ∫ x in W ∩ acT d, v₀ x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hWH.measurableSet] with x hx
        rw [cYi hx.2]
      _ = _ := (hg.restrict hWH (subset_univ _)) φ hφ hφc hφs
  have af3 := saq hWH hF hf heq hv
    (fun i => (hq i).restrict _) hwq
  have oL : (∫ x in W ∩ acT d, ∑ i, F i x * q i x) =
      ∫ x, ∑ i, FW i x * q i x := by
    rw [← integral_indicator hWH.measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ W ∩ acT d <;> simp [FW, hx]
  rw [oL] at af3
  have hsum : (∫ x, ∑ i, FW i x * q i x) = ∑ i, ∫ x, FW i x * q i x := by
    simpa using integral_finsetSum Finset.univ (fun i _ => (hFW i).integrable_mul (hq i))
  rw [hsum] at af3
  have hpair (i : Fin d) : (∫ x, oI k h (FW i) x * r i x) =
      ∫ x, oI k h (F₀ i) x * r i x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      by_cases hηx : η x = 0
      · simp [r, d1O, hηx]
      have hxη : x ∈ tsupport η := subset_tsupport η hηx
      have hxW : x ∈ W := hthick (Metric.self_subset_cthickening (tsupport η) hxη)
      have kNp : x + h • EuclideanSpace.single k 1 ∈ W := by
        apply hthick
        apply Metric.mem_cthickening_of_dist_le _ x |h| (tsupport η) hxη
        simp [dist_eq_norm, norm_smul, Real.norm_eq_abs]
      have hbase : FW i x = F₀ i x := by
        by_cases hxH : x ∈ acT d <;> simp [FW, F₀, hxW, hxH]
      have hshift : FW i (x + h • EuclideanSpace.single k 1) =
          F₀ i (x + h • EuclideanSpace.single k 1) := by
        by_cases hxH : x + h • EuclideanSpace.single k 1 ∈ acT d <;>
          simp [FW, F₀, kNp, hxH]
      change oI k h (FW i) x * r i x = oI k h (F₀ i) x * r i x
      rw [a3Y k hh, a3Y k hh, hbase, hshift]
  have b96 (i : Fin d) : (∫ x, FW i x * q i x) =
      -(∫ x, oI k h (F₀ i) x * r i x) := by
    have hi := nBM k hh (hFW i) (hr i)
    rw [hpair i] at hi
    dsimp [q]
    linarith
  simpa only [b96, Finset.sum_neg_distrib] using af3
end Poincare.Analysis.Sobolev.aPG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Poincare.GromovHausdorff
universe u
namespace Poincare.Alexandrov
theorem sAl
    {X Z : ℕ → axe.{u}}
    {Y : axe.{u}} [ProperSpace Y.carrier]
    {L : ℝ} (hL : 0 < L) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hpos : ∀ j, 0 < L + δ j)
    (S : beS
      (fun j => (asB (Z j) (L + δ j) (hpos j)).toaxe)
      (asB Y L hL).toaxe)
    (u : ∀ j, (asB (Z j) (L + δ j) (hpos j)).carrier)
    (u₀ : (asB Y L hL).carrier) (hu : S.bj2 u u₀)
    (hX : ∀ j, bsn (X j).carrier)
    (ow : ∀ j, ∀ x y : (X j).carrier,
      ∃ γ : ℝ → (X j).carrier, γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y)
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j)
    (ht0 : Tendsto t atTop (𝓝 0))
    (F : ∀ j, (X j).carrier → (Z j).carrier)
    (djD : ∀ j, F j (X j).base = (u j).val)
    (jg : ∀ j (x y : (X j).carrier),
      dist x y = t j * dist (F j x) (F j y))
    {k : ℕ} (q : ∀ j, Fin k → (X j).carrier)
    (b : Fin k → ℝ) (d : Fin k → Fin k → ℝ)
    (hb : ∀ i, 0 < b i)
    (hqb : ∀ i, Tendsto (fun j => dist (X j).base (q j i)) atTop (𝓝 (b i)))
    (hqd : ∀ i l, Tendsto (fun j => dist (q j i) (q j l)) atTop (𝓝 (d i l)))
    {θ c ε : ℝ} (hθ : 0 < θ) (bN7 : θ < Real.pi / 2)
    (hc : 0 ≤ c) (hcθ : c < Real.cos (2 * θ)) (hε : 0 < ε)
    (hangle : ∀ i l : Fin k, i ≠ l → θ < aLG (b i) (b l) (d i l))
    (y : ∀ j, (X j).carrier)
    (hy0 : Tendsto (fun j => dist (X j).base (y j)) atTop (𝓝 0))
    (dMk : ∀ᶠ j in atTop, ε * t j ≤ dist (X j).base (y j))
    (bZA : ∀ᶠ j in atTop,
      ¬ (∀ s : ℝ, 0 < s → ∃ z : (X j).carrier,
        dist (y j) z < s ∧
          c * dist (y j) z < dist (X j).base z - dist (X j).base (y j))) :
    bEv θ u₀.val (k + 1) := by
  classical
  obtain ⟨β, hθβ, glp, cOi⟩ :=
    sz2 hX ow t ht ht0
      q b d hb hqb hqd hθ bN7 hc hcθ hε hangle y hy0 dMk bZA
  obtain ⟨R₀, hR₀, sAo⟩ :=
    sz9 hθ hθβ
      (glp.trans (by linarith [Real.pi_pos]))
  let a : ℝ := dist Y.base u₀.val
  have haL : a < L := by
    have h := u₀.property
    change dist u₀.val Y.base < L at h
    simpa only [a, dist_comm] using h
  let gap : ℝ := L - a
  have o8 : 0 < gap := sub_pos.mpr haL
  let ρc : ℝ := a + gap / 4
  let σ : ℝ := a + 3 * gap / 4
  have sAp : a < ρc := by dsimp [ρc]; linarith
  have hσL : σ < L := by dsimp [σ, gap]; linarith
  have hcenter : Tendsto (fun j => dist (Z j).base (u j).val) atTop (𝓝 a) :=
    S.e8G u u₀ hu
  have hbounded : ∀ᶠ j in atTop, dist (Z j).base (u j).val ≤ ρc :=
    (hcenter.eventually_lt_const sAp).mono (fun _ h => h.le)
  intro ρ hρ
  let R := min ρ (min ε (min R₀ (gap / 8))) / 2
  have hR : 0 < R := half_pos (lt_min hρ (lt_min hε (lt_min hR₀ (by positivity))))
  have hRρ : R < ρ := by
    dsimp [R]
    linarith [min_le_left ρ (min ε (min R₀ (gap / 8)))]
  have hRε : R < ε := by
    dsimp [R]
    linarith [min_le_right ρ (min ε (min R₀ (gap / 8))), min_le_left ε (min R₀ (gap / 8))]
  have d2T : R < R₀ := by
    dsimp [R]
    linarith [min_le_right ρ (min ε (min R₀ (gap / 8))),
      min_le_right ε (min R₀ (gap / 8)), min_le_left R₀ (gap / 8)]
  have aeWV : R < gap / 8 := by
    dsimp [R]
    linarith [min_le_right ρ (min ε (min R₀ (gap / 8))),
      min_le_right ε (min R₀ (gap / 8)), min_le_right R₀ (gap / 8)]
  have aMU : ρc + R < σ := by dsimp [ρc, σ]; linarith
  have hsource : ∀ᶠ j in atTop, ρc + R < L + δ j := by
    have hlim : Tendsto (fun j => L + δ j) atTop (𝓝 L) := by
      simpa only [add_zero] using hδ.const_add L
    exact hlim.eventually_const_lt (aMU.trans hσL)
  obtain ⟨φ, hφ, fC8⟩ := Filter.extraction_of_frequently_atTop
    (((cOi R hR hRε).and (hbounded.and hsource)).frequently)
  choose w hw sAq using fun j => (fC8 j).1
  let A : ℕ → aIy.{u} := fun j =>
    asB (Z j) (L + δ j) (hpos j)
  let B : aIy.{u} := asB Y L hL
  have nPo (j : ℕ) (i : Fin (k + 1)) :
      dist (u (φ j)).val (F (φ j) (w j i)) = R := by
    apply (mul_left_cancel₀ (ht (φ j)).ne')
    rw [← djD (φ j), ← jg]
    exact hw j i
  have sAr (j : ℕ) (i : Fin (k + 1)) :
      dist (Z (φ j)).base (F (φ j) (w j i)) ≤ ρc + R := by
    calc
      dist (Z (φ j)).base (F (φ j) (w j i)) ≤
          dist (Z (φ j)).base (u (φ j)).val +
            dist (u (φ j)).val (F (φ j) (w j i)) := dist_triangle _ _ _
      _ ≤ ρc + R := by rw [nPo]; exact add_le_add (fC8 j).2.1 le_rfl
  let x : ∀ j, Fin (k + 1) → (A (φ j)).carrier := fun j i =>
    ⟨F (φ j) (w j i), by
      change dist (F (φ j) (w j i)) (Z (φ j)).base < L + δ (φ j)
      rw [dist_comm]
      exact (sAr j i).trans_lt (fC8 j).2.2⟩
  have hx (j : ℕ) (i : Fin (k + 1)) : dist (u (φ j)) (x j i) = R :=
    nPo j i
  have hcompact : Ql (Metric.closedBall B.base σ) := by
    apply Subtype.isCompact_iff.mpr
    have heq : Subtype.val '' Metric.closedBall B.base σ = Metric.closedBall Y.base σ := by
      ext z
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hz
        have hzL : z ∈ Metric.ball Y.base L := by
          change dist z Y.base < L
          exact (show dist z Y.base ≤ σ from hz).trans_lt hσL
        exact ⟨⟨z, hzL⟩, hz, rfl⟩
    rw [heq]
    exact isCompact_closedBall Y.base σ
  have eHA : ∀ᶠ j in atTop, ∀ i l : Fin (k + 1), i ≠ l →
      β ≤ aLG (t (φ j) * dist (u (φ j)) (x j i))
        (t (φ j) * dist (u (φ j)) (x j l)) (t (φ j) * dist (x j i) (x j l)) := by
    apply Eventually.of_forall
    intro j i l hil
    change β ≤ aLG (t (φ j) * dist (u (φ j)).val (F (φ j) (w j i)))
      (t (φ j) * dist (u (φ j)).val (F (φ j) (w j l)))
      (t (φ j) * dist (F (φ j) (w j i)) (F (φ j) (w j l)))
    rw [← djD (φ j), ← jg, ← jg, ← jg]
    exact (sAq j i l hil).le
  obtain ⟨z, hz, sAs⟩ := sAo (S.comp φ hφ.tendsto_atTop)
    (hu.comp φ hφ.tendsto_atTop) hR d2T aMU hcompact
    (Eventually.of_forall (fun j => (fC8 j).2.1)) x hx (fun j => t (φ j))
    (ht0.comp hφ.tendsto_atTop) (Eventually.of_forall (fun j => (ht (φ j)).ne')) eHA
  exact ⟨R, hR, hRρ, fun i => (z i).val, hz, sAs⟩
end Poincare.Alexandrov
end
end
section
open Set
namespace Poincare.apI
theorem ssX
    {X : Type*} [Qy X] {K : Set X} (hK : Ql K)
    (b : X → ℝ) (hb : ∀ x ∈ K, 0 < b x) :
    ∃ F S : Finset X, (F : Set X) ⊆ K ∧ (S : Set X) ⊆ K ∧
      (S : Set X) = {x | x ∈ K ∧ ∀ y ∈ K, y ≠ x → b y ≤ dist y x} ∧
      K \ (S : Set X) ⊆ ⋃ y ∈ F, Metric.ball y (b y) \ {y} := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨F, S, hS, hcover⟩ := nNg
    (isCompact_univ : Ql (univ : Set K))
    (fun x : K => b x) (fun x => hb x x.property)
  refine ⟨F.image Subtype.val, S.image Subtype.val, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  · ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hyS : y ∈ (S : Set K) := hy
      rw [hS] at hyS
      refine ⟨y.property, ?_⟩
      intro z hz hzy
      exact hyS.2 ⟨z, hz⟩ (fun h => hzy (congrArg Subtype.val h))
    · rintro ⟨hxK, hx⟩
      refine Finset.mem_image.mpr ⟨⟨x, hxK⟩, ?_, rfl⟩
      change (⟨x, hxK⟩ : K) ∈ (S : Set K)
      rw [hS]
      refine ⟨mem_univ _, ?_⟩
      intro y hy
      exact hx y y.property (fun h => hy (Subtype.ext h))
  · intro x hx
    have hxS : (⟨x, hx.1⟩ : K) ∉ (S : Set K) := by
      intro h
      exact hx.2 (Finset.mem_image.mpr ⟨⟨x, hx.1⟩, h, rfl⟩)
    obtain ⟨y, hy, hxy, hne⟩ := mem_iUnion₂.mp (hcover ⟨mem_univ _, hxS⟩)
    refine mem_iUnion₂.mpr ⟨y.val, Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_, ?_⟩
    · exact hxy
    · intro h
      exact hne (Subtype.ext (mem_singleton_iff.mp h))
end Poincare.apI
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle InnerProductSpace
universe u
namespace Poincare.apI
theorem swr
    {E : Type*} [Qn E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) [V.HasOrthogonalProjection] (z z' : E) {δ : ℝ}
    (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1)
    (a7r : ⟪z, z'⟫_ℝ ≤ -1 + 2 * δ) :
    ‖V.starProjection z + V.starProjection z'‖ ^ 2 ≤ 4 * δ := by
  rw [← map_add]
  have r8 := Submodule.norm_starProjection_apply_le V (z + z')
  have hsq : ‖V.starProjection (z + z')‖ ^ 2 ≤ ‖z + z'‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) r8 2
  have bZG : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have aeWB : ‖z'‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z']
  rw [norm_add_sq_real] at hsq
  linarith
end Poincare.apI
namespace PoincareMT.RiemannianMetric
variable {m k : ℕ} {M : Type*} [Qc M]
  [Qf (Qa ℝ (Fin (m + k))) M]
  [Qh (𝓡 (m + k)) ∞ M]
local instance aeWC :
    Fact (Module.finrank ℝ (Qa ℝ (Fin (m + k))) = m + k) :=
  ⟨finrank_euclideanSpace_fin⟩
theorem sws
    {f : M → Fin k → ℝ}
    (hf : Qv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f) (U : Opens M)
    (hreg : ∀ y ∈ U, Surjective (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) f y))
    (c : Fin k → ℝ) (g : RiemannianMetric (m + k) M)
    {φ ψ : M → ℝ}
    (hφ : Qv (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ φ)
    (hψ : Qv (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ ψ)
    (x : afj f U c) {δ : ℝ}
    (g6W : g.cV (abe f U c x)
      (g.gradient φ (abe f U c x)) ≤ 1)
    (g6X : g.cV (abe f U c x)
      (g.gradient ψ (abe f U c x)) ≤ 1)
    (hpair : g.inner (abe f U c x)
      (g.gradient φ (abe f U c x))
      (g.gradient ψ (abe f U c x)) ≤ -1 + 2 * δ) :
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    let gL := aoz hf U hreg c g
    gL.cV x (gL.gradient (φ ∘ abe f U c) x +
      gL.gradient (ψ ∘ abe f U c) x) ^ 2 ≤ 4 * δ := by
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let : Bundle.RiemannianBundle (Qb (𝓡 (m + k)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 (m + k)) (abe f U c x)) := by
    unfold TangentSpace
    infer_instance
  dsimp only
  rw [je5, map_add,
    je6 hf U hreg c g hφ x,
    je6 hf U hreg c g hψ x]
  exact Poincare.apI.swr
    (Submodule.span ℝ (Set.range (fun i : Fin k =>
      g.gradient (fun y => f y i) (abe f U c x))))ᗮ
    (g.gradient φ (abe f U c x)) (g.gradient ψ (abe f U c x))
    g6W g6X hpair
theorem svw
    {m k : ℕ} {M : Type u} [Qc M]
    [Qf (Qa ℝ (Fin (m + k))) M]
    [Qh (𝓡 (m + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m + k) M)
    (f : Fin k → M → ℝ)
    (hf : ∀ i, Qv (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ (f i))
    (U : TopologicalSpace.Opens M)
    (w : ∀ y : M, Fin k → Qb (𝓡 (m + k)) y)
    {δ : ℝ} (hδ : 0 ≤ δ) (cQ : δ ≤ 1 / (8 * ((k : ℝ) + 1)))
    (hw : ∀ y ∈ U, ∀ i, g.cV y (w y i) ≤ 1)
    (atY : ∀ y ∈ U, ∀ i,
      g.inner y (g.gradient (f i) y) (w y i) ≤ -1 + 2 * δ)
    (mD : ∀ y ∈ U, ∀ i j, i ≠ j →
      |g.inner y (g.gradient (f i) y) (g.gradient (f j) y)| ≤ δ)
    {φ ψ : M → ℝ}
    (hφ : Qv (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ φ)
    (hψ : Qv (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ ψ)
    (g6W : ∀ y ∈ U, g.cV y (g.gradient φ y) ≤ 1)
    (g6X : ∀ y ∈ U, g.cV y (g.gradient ψ y) ≤ 1)
    (hpair : ∀ y ∈ U,
      g.inner y (g.gradient φ y) (g.gradient ψ y) ≤ -1 + 2 * δ)
    (kHj : ∀ y ∈ U, ∀ i,
      |g.inner y (g.gradient φ y) (g.gradient (f i) y)| ≤ δ)
    (swt : ∀ y ∈ U, ∀ i,
      |g.inner y (g.gradient ψ y) (g.gradient (f i) y)| ≤ δ) :
    letI : Fact (Module.finrank ℝ (Qa ℝ (Fin (m + k))) = m + k) :=
      ⟨finrank_euclideanSpace_fin⟩
    ∃ hreg : ∀ y ∈ U, Function.Surjective
        (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) (fun x i => f i x) y),
      ∀ c : Fin k → ℝ,
        letI := ajb (m := m) (contMDiff_pi_space.mpr hf) U hreg c
        letI := akU (m := m) (contMDiff_pi_space.mpr hf) U hreg c
        let gL := PoincareMT.RiemannianMetric.aoz
          (contMDiff_pi_space.mpr hf) U hreg c g
        ∀ x : afj (fun y i => f i y) U c,
          let vφ := gL.gradient (φ ∘ abe (fun y i => f i y) U c) x
          let vψ := gL.gradient (ψ ∘ abe (fun y i => f i y) U c) x
          (1 / 2 ≤ gL.cV x vφ ∧ gL.cV x vφ ≤ 1) ∧
          (1 / 2 ≤ gL.cV x vψ ∧ gL.cV x vψ ≤ 1) ∧
          gL.cV x (vφ + vψ) ^ 2 ≤ 4 * δ := by
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin (m + k))) = m + k) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hb := Poincare.apI.g6R k hδ cQ
  let hreg := g.kHh f hf U w hδ hb.1 hb.2 hw atY mD
  refine ⟨hreg, ?_⟩
  intro c
  let := ajb (m := m) (contMDiff_pi_space.mpr hf) U hreg c
  let := akU (m := m) (contMDiff_pi_space.mpr hf) U hreg c
  let gL := aoz (contMDiff_pi_space.mpr hf) U hreg c g
  dsimp only
  intro x
  let p := abe (fun y i => f i y) U c x
  have hp : p ∈ U := (x : U).2
  have swu := kHm
    (contMDiff_pi_space.mpr hf) U hreg c g hφ x (w p) (g.gradient ψ p)
    hδ cQ (hw p hp) (atY p hp) (mD p hp)
    (g6X p hp) (hpair p hp) (kHj p hp)
  have swv : g.inner p (g.gradient ψ p) (g.gradient φ p) ≤ -1 + 2 * δ := by
    rw [g.symm]
    exact hpair p hp
  have nOb := kHm
    (contMDiff_pi_space.mpr hf) U hreg c g hψ x (w p) (g.gradient φ p)
    hδ cQ (hw p hp) (atY p hp) (mD p hp)
    (g6W p hp) swv (swt p hp)
  have sww := kHn
    (contMDiff_pi_space.mpr hf) U hreg c g hφ x
  have swx := kHn
    (contMDiff_pi_space.mpr hf) U hreg c g hψ x
  exact ⟨⟨swu, sww.trans (g6W p hp)⟩,
    ⟨nOb, swx.trans (g6X p hp)⟩,
    sws
      (contMDiff_pi_space.mpr hf) U hreg c g hφ hψ x
      (g6W p hp) (g6X p hp) (hpair p hp)⟩
end PoincareMT.RiemannianMetric
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [T2Space M] {g : RiemannianMetric n M}
theorem emT (D : aO g) (x : M)
    (v w : Qb (𝓡 n) x) :
    D.e4 x v w =
      ∑ i, ∑ j, D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x j) *
        g.inner x (g.orthonormalBasis x i) v *
        g.inner x (g.orthonormalBasis x j) w := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let B := ∑ a, D.a3N x (b a) (b a)
  have hB (u z : Qb (𝓡 n) x) : B u z = D.e4 x u z := by
    simp [B, e4, b, LinearMap.sum_apply]
  rw [← hB v w]
  conv_lhs => rw [← b.sum_repr' v, ← b.sum_repr' w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hB]
  change inner ℝ (b j) w * (inner ℝ (b i) v * D.e4 x (b i) (b j)) =
    D.e4 x (b i) (b j) * inner ℝ (b i) v * inner ℝ (b j) w
  ring
theorem aH9
    (D : aO g) (hD : D.adt) (x : M)
    (yZ : D.aaO x)
    (v : Qb (𝓡 n) x) :
    0 ≤ D.e4 x v v ∧ D.e4 x v v ≤ D.aF x * g.inner x v v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let R := fun i j k l ↦ D.jW x (b i) (b j) (b k) (b l)
  let Ric := fun i j ↦ D.e4 x (b i) (b j)
  have hsym := hD.2.2.2.1
  have hlast : ∀ i j k l, R i j k l = -R i j l k :=
    fun i j k l ↦ (hsym x (b i) (b j) (b k) (b l)).1
  have hpair : ∀ i j k l, R i j k l = R k l i j :=
    fun i j k l ↦ (hsym x (b i) (b j) (b k) (b l)).2.1
  have fO : ∀ i j k l, R i j k l = -R j i k l := by
    intro i j k l
    rw [hpair i j k l, hlast k l i j, hpair k l j i]
  have hop : ∀ A : Fin (Module.finrank ℝ (Qb (𝓡 n) x)) →
      Fin (Module.finrank ℝ (Qb (𝓡 n) x)) → ℝ,
      (∀ i j, A i j = -A j i) →
      0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * A i j * A k l := by
    intro A hA
    simpa only [bVG, R, b, mul_comm, mul_left_comm,
      mul_assoc] using yZ A hA
  have hb := Poincare.Geometry.avP.Operator.szz
    R Ric fO hlast (fun _ _ ↦ rfl) (fun i ↦ inner ℝ (b i) v) hop
  have hnorm : (∑ i, (inner ℝ (b i) v) ^ 2) = g.inner x v v := by
    rw [b.sum_sq_inner_right]
    exact (real_inner_self_eq_norm_sq v).symm
  have jU := D.emT x v v
  change D.e4 x v v = ∑ i, ∑ j, Ric i j * inner ℝ (b i) v *
    inner ℝ (b j) v at jU
  rw [← jU, hnorm] at hb
  exact hb
end PoincareMT.aO
end
section
open Set Filter
open scoped Topology
namespace PoincareMT
theorem cHC.oum
    {f : ℝ → ℝ} {q t R : ℝ}
    (hf : czQ f q t) (hR : q < R) :
    ∃ᶠ z in 𝓝[>] t, slope f t z < R := by
  obtain ⟨delta, hdelta, hbound⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (hf ((R - q) / 2) (by linarith))
  have cQ : ∀ᶠ z in 𝓝[>] t, z ∈ Ioo t (t + delta) :=
    Ioo_mem_nhdsGT (lt_add_of_pos_right t hdelta)
  apply (cQ.mono ?_).frequently
  intro z hz
  have h := hbound (show z - t ∈ Ioo (0 : ℝ) delta by
    constructor <;> linarith [hz.1, hz.2])
  change (f (t + (z - t)) - f t) / (z - t) ≤ q + (R - q) / 2 at h
  rw [show t + (z - t) = z by ring] at h
  rw [slope_def_field]
  linarith
theorem cHC.ud9
    {f q : ℝ → ℝ} {s t C : ℝ} (hst : s ≤ t)
    (hf : Qi f (Icc s t))
    (yI : ∀ x ∈ Ico s t, czQ f (q x) x)
    (hq : ∀ x ∈ Ico s t, q x ≤ C) :
    f t ≤ f s + C * (t - s) := by
  have hderiv (x : ℝ) : Qr (fun y => f s + C * (y - s)) C x := by
    simpa using (((hasDerivAt_id x).sub_const s).const_mul C).const_add (f s)
  apply image_le_of_liminf_slope_right_le_deriv_boundary hf
    (B := fun x => f s + C * (x - s)) (B' := fun _ => C)
    (by simp) (by fun_prop) (fun x _ => (hderiv x).hasDerivWithinAt) ?_ ⟨hst, le_rfl⟩
  intro x hx R hR
  exact cHC.oum
    (yI x hx) ((hq x hx).trans_lt hR)
theorem cHC.uea
    {f q : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Qi f (Icc a b))
    (hq : ContinuousWithinAt q (Icc a b) a)
    (yI : ∀ t ∈ Ioo a b, czQ f (q t) t) :
    czQ f (q a) a := by
  intro eta jh
  have apU : ∀ᶠ x in 𝓝[Icc a b] a, q x < q a + eta :=
    hq (Iio_mem_nhds (by linarith))
  have hright : ∀ᶠ x in 𝓝[>] a, q x < q a + eta :=
    nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ⟨le_rfl, hab⟩) apU
  obtain ⟨c, hc, hqc⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hab).mp hright
  have hbound (z : ℝ) (hz : z ∈ Ioo a c) :
      f z ≤ f a + (q a + eta) * (z - a) := by
    have dAg : z < b := hz.2.trans_le hc.2
    have hsub : Ioo a z ⊆ Icc a b := fun x hx =>
      ⟨hx.1.le, hx.2.le.trans dAg.le⟩
    have ueb : a ∈ closure (Ioo a z) := by
      rw [closure_Ioo hz.1.ne]
      exact ⟨le_rfl, hz.1.le⟩
    apply ContinuousWithinAt.closure_le ueb continuousWithinAt_const
      (((hf a ⟨le_rfl, hab.le⟩).mono hsub).add
        (continuousWithinAt_const.mul
          (continuousWithinAt_const.sub continuousWithinAt_id)))
    intro s hs
    apply cHC.ud9 hs.2.le
      (hf.mono (Icc_subset_Icc hs.1.le dAg.le))
    · intro x hx
      exact yI x ⟨hs.1.trans_le hx.1, hx.2.trans dAg⟩
    · intro x hx
      exact (hqc ⟨hs.1.trans_le hx.1, hx.2.trans hz.2⟩).le
  have cQ : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo 0 (c - a) :=
    Ioo_mem_nhdsGT (sub_pos.mpr hc.1)
  filter_upwards [cQ] with h hh
  have h := hbound (a + h) (by constructor <;> linarith [hh.1, hh.2])
  apply (div_le_iff₀ hh.1).mpr
  nlinarith
theorem cHC.oun
    {f q : ℝ → ℝ} {a b : ℝ}
    (hf : Qi f (Icc a b)) (hq : Qi q (Icc a b))
    (yI : ∀ t ∈ Ioo a b, czQ f (q t) t) :
    ∀ t ∈ Ico a b, czQ f (q t) t := by
  intro t ht
  rcases ht.1.eq_or_lt with hta | hta
  · subst t
    exact cHC.uea ht.2 hf
      (hq a ⟨le_rfl, ht.2.le⟩) yI
  · exact yI t ⟨hta, ht.2⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Complex
open scoped Topology ContDiff
namespace PoincareMT.amO
variable {E : Type*} [Qn E] [Qx ℂ E]
theorem jrM {f : ℂ → E} {z : ℂ}
    (hf : Jd ℝ f z) (hz : ahO f z = 0) : Jd ℂ f z := by
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hf, ?_⟩
  have hsum : fderiv ℝ f z 1 + I • fderiv ℝ f z I = 0 := by
    change (2 : ℂ)⁻¹ • (fderiv ℝ f z 1 + I • fderiv ℝ f z I) = 0 at hz
    exact (smul_eq_zero.mp hz).resolve_left (inv_ne_zero (by norm_num))
  have hI := congrArg (fun v : E => I • v) hsum
  simp only [smul_add, smul_smul, I_mul_I, neg_one_smul, smul_zero] at hI
  exact (eq_of_sub_eq_zero (show I • fderiv ℝ f z 1 - fderiv ℝ f z I = 0 by
    simpa only [sub_eq_add_neg] using hI)).symm
theorem h4d {P : ℂ → E →L[ℂ] E} {F : ℂ → E} {z : ℂ}
    (hP : Jd ℝ P z) (hF : Jd ℝ F z) :
    ahO (fun w => P w (F w)) z = ahO P z (F z) + P z (ahO F z) := by
  let L := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hR := L.hasFDerivAt.comp z hP.hasFDerivAt
  have hD := hR.clm_apply hF.hasFDerivAt
  have adD (v : ℂ) : fderiv ℝ (fun w => P w (F w)) z v =
      P z (fderiv ℝ F z v) + fderiv ℝ P z v (F z) := by
    exact congrArg (fun D : ℂ →L[ℝ] E => D v) hD.fderiv
  simp only [ahO, bfo, smul_apply, add_apply, ContinuousLinearMap.apply_apply,
    adD, map_add, map_smul]
  module
end PoincareMT.amO
end
section
open Set Metric MeasureTheory
open scoped Topology
namespace PoincareMT.amO
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
  [Qw B] [NormOneClass B]
theorem tUT {A : ℂ → B} {R B0 : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B0) (hA : AEStronglyMeasurable A volume)
    (hs : Function.support A ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖A z‖ ≤ B0) (n : ℕ) :
    Qo (a8V A n) ∧
      ∀ z, ‖a8V A n z‖ ≤ (8 * R * B0) ^ n := by
  let q := 8 * R * B0
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  change Qo (a8V A n) ∧ ∀ z, ‖a8V A n z‖ ≤ q ^ n
  induction n with
  | zero =>
    exact ⟨continuous_const, fun _ => by simp only [a8V, norm_one, pow_zero, le_refl]⟩
  | succ n ih =>
    have hp : AEStronglyMeasurable (fun z => A z * a8V A n z) volume :=
      hA.mul ih.1.aestronglyMeasurable
    have hps : Function.support (fun z => A z * a8V A n z) ⊆
        closedBall (0 : ℂ) R := (Function.support_mul_subset_left _ _).trans hs
    have hpb (z : ℂ) : ‖A z * a8V A n z‖ ≤ B0 * q ^ n :=
      (norm_mul_le _ _).trans (mul_le_mul (hb z) (ih.2 z) (norm_nonneg _) hB)
    refine ⟨jr5 (by positivity) hp hps hpb, ?_⟩
    intro z
    exact (omV hR (by positivity) hp hps hpb z).trans_eq
      (by dsimp only [q]; rw [pow_succ]; ring)
theorem d5U {A : ℂ → B} {R B0 : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B0) (hA : AEStronglyMeasurable A volume)
    (hs : Function.support A ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖A z‖ ≤ B0) (cQ : 8 * R * B0 < 1 / 2) :
    Qo (aAT A) ∧
      (∀ z, aAT A z = 1 + av2 (fun w => A w * aAT A w) z) ∧
      (∀ z, ‖aAT A z - 1‖ < 1) ∧
      (∀ z, IsUnit (aAT A z)) := by
  let q := 8 * R * B0
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have gsW : q < 1 / 2 := cQ
  have hq1 : q < 1 := lt_trans gsW (by norm_num)
  have hT (n : ℕ) : Qo (a8V A n) ∧
      ∀ z, ‖a8V A n z‖ ≤ q ^ n :=
    tUT hR hB hA hs hb n
  have ad5 : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_lt_one hq0 hq1
  have hsum (z : ℂ) : Summable (fun n => a8V A n z) :=
    ad5.of_norm_bounded (fun n => (hT n).2 z)
  have hcont : Qo (aAT A) :=
    continuous_tsum (fun n => (hT n).1) ad5 (fun n z => (hT n).2 z)
  have heq (z : ℂ) : aAT A z =
      1 + av2 (fun w => A w * aAT A w) z := by
    let F (n : ℕ) (w : ℂ) := (z - w)⁻¹ • (A w * a8V A n w)
    have hFi (n : ℕ) : Integrable (F n) :=
      ep6 (hA.mul (hT n).1.aestronglyMeasurable)
        ((Function.support_mul_subset_left _ _).trans hs)
        (fun w => (norm_mul_le _ _).trans
          (mul_le_mul (hb w) ((hT n).2 w) (norm_nonneg _) hB)) z
    have hk := ep6 hA hs hb z
    have hFb (n : ℕ) (w : ℂ) :
        ‖F n w‖ ≤ ‖(z - w)⁻¹ • A w‖ * q ^ n := by
      dsimp only [F]
      rw [← smul_mul_assoc]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left ((hT n).2 w) (norm_nonneg _))
    have omW : Summable (fun n => ∫ w : ℂ, ‖F n w‖) := by
      apply (ad5.mul_left (∫ w : ℂ, ‖(z - w)⁻¹ • A w‖)).of_norm_bounded
      intro n
      rw [Real.norm_of_nonneg (integral_nonneg fun w => norm_nonneg (F n w))]
      calc
        _ ≤ ∫ w : ℂ, ‖(z - w)⁻¹ • A w‖ * q ^ n :=
          integral_mono_ae (hFi n).norm (hk.norm.mul_const _) (ae_of_all _ (hFb n))
        _ = _ := integral_mul_const _ _
    have k24 : Summable (fun n => ∫ w : ℂ, F n w) :=
      (hasSum_integral_of_summable_integral_norm hFi omW).summable
    have hpoint (w : ℂ) : (∑' n, F n w) =
        (z - w)⁻¹ • (A w * aAT A w) :=
      (((hsum w).hasSum.mul_left (A w)).const_smul (z - w)⁻¹).tsum_eq
    have hC : av2 (fun w => A w * aAT A w) z =
        ∑' n, a8V A (n + 1) z := by
      calc
        _ = (Real.pi : ℂ)⁻¹ • ∫ w : ℂ, ∑' n, F n w := by
          rw [av2]
          congr 1
          exact integral_congr_ae (ae_of_all _ fun w => (hpoint w).symm)
        _ = (Real.pi : ℂ)⁻¹ • ∑' n, ∫ w : ℂ, F n w := by
          rw [integral_tsum_of_summable_integral_norm hFi omW]
        _ = ∑' n, (Real.pi : ℂ)⁻¹ • ∫ w : ℂ, F n w :=
          (k24.tsum_const_smul _).symm
        _ = _ := rfl
    rw [hC, aAT, (hsum z).tsum_eq_zero_add]
    rfl
  have lZ (z : ℂ) : ‖aAT A z - 1‖ < 1 := by
    have htail : aAT A z - 1 = ∑' n, a8V A (n + 1) z := by
      rw [aAT, (hsum z).tsum_eq_zero_add]
      change (1 : B) + (∑' n, a8V A (n + 1) z) - 1 = _
      abel
    have hsucc : HasSum (fun n : ℕ => q ^ (n + 1)) (q / (1 - q)) := by
      simpa only [pow_succ', div_eq_mul_inv] using
        HasSum.mul_left q (hasSum_geometric_of_lt_one hq0 hq1)
    have hle : ‖aAT A z - 1‖ ≤ q / (1 - q) := by
      rw [htail]
      exact tsum_of_norm_bounded hsucc (fun n => (hT (n + 1)).2 z)
    exact hle.trans_lt ((div_lt_one (sub_pos.mpr hq1)).mpr (by linarith))
  refine ⟨hcont, heq, lZ, ?_⟩
  intro z
  have hrev : ‖1 - aAT A z‖ < 1 := by rw [norm_sub_rev]; exact lZ z
  simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hrev
end PoincareMT.amO
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ}
structure k1U {F : bY n M (Set.Icc a b)}
    (G : aRX F) : Prop where
  bdJ : G.charts.d5T G.charts.ajt
  gsC : ∀ q, G.metric.inner q (G.charts.ajt q) (G.charts.ajt q) = 1
  jrz : ∀ q,
    G.connection.connection G.charts.ajt q (G.charts.ajt q) = 0
  jrA : ∀ (B : ℝ → (p : M) → Qb (𝓡 n) p),
    G.charts.d5T (G.charts.a1y B) →
    ∀ (q : G.charts.Point) (V : Qb (𝓡 n) q.1),
      G.charts.split q
          (G.connection.connection (G.charts.a1y B) q
            (G.charts.horizontal q V)) =
        ((F.connection q.2).connection (B q.2) q.1 V,
          (F.connection q.2).e4 q.1 V (B q.2 q.1))
  wA_time_vertical : ∀ (q : G.charts.Point) (V : Qb (𝓡 n) q.1),
    (G.charts.split q (G.connection.connection G.charts.ajt q
      (G.charts.horizontal q V))).2 = 0
  fIP : ∀ (q : G.charts.Point) (V W : Qb (𝓡 n) q.1),
    G.metric.inner q
      (G.connection.connection G.charts.ajt q (G.charts.horizontal q V))
      (G.charts.horizontal q W) = -(F.connection q.2).e4 q.1 V W
  jrB : ∀ (B : ℝ → (p : M) → Qb (𝓡 n) p),
    G.charts.d5T (G.charts.a1y B) → ∀ q,
      (G.charts.split q (G.connection.connection (G.charts.a1y B)
        q (G.charts.ajt q))).2 = 0
  jrC : ∀ (B : ℝ → (p : M) → Qb (𝓡 n) p),
    G.charts.d5T (G.charts.a1y B) →
    ∀ (q : G.charts.Point) (W : Qb (𝓡 n) q.1),
      G.metric.inner q
        (G.connection.connection (G.charts.a1y B) q (G.charts.ajt q))
        (G.charts.horizontal q W) =
      (F.metric q.2).inner q.1 (fdx B q.1 q.2) W -
        (F.connection q.2).e4 q.1 (B q.2 q.1) W
  gauss : ∀ (q : G.charts.Point) (A B C D : Qb (𝓡 n) q.1),
    G.connection.jW q
        (G.charts.horizontal q A) (G.charts.horizontal q B)
        (G.charts.horizontal q C) (G.charts.horizontal q D) =
      (F.connection q.2).jW q.1 A B C D -
        (F.connection q.2).e4 q.1 B D * (F.connection q.2).e4 q.1 A C +
        (F.connection q.2).e4 q.1 A D * (F.connection q.2).e4 q.1 B C
  jrD : ∀ (q : G.charts.Point) (B C D : Qb (𝓡 n) q.1),
    G.connection.jW q (G.charts.ajt q)
        (G.charts.horizontal q B) (G.charts.horizontal q C) (G.charts.horizontal q D) =
      (F.connection q.2).j7 (F.connection q.2).v9
          q.1 ![C, B, D] -
        (F.connection q.2).j7 (F.connection q.2).v9
          q.1 ![D, B, C]
structure okT {circumference : ℝ} (C : a37 circumference) : Prop where
  jpd : Qv (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, Qa ℝ (Fin 1))) ∞
    (fun q : C.Point => (⟨q, C.frame q⟩ : TangentBundle (𝓡 1) C.Point))
  gq3 : ∀ q : C.Point, C.abN.inner q (C.frame q) (C.frame q) = 1
  tPV : ∀ (q : C.Point) (V : Qb (𝓡 1) q),
    C.fdy.connection C.frame q V = 0
  tPW : ∀ (q : C.Point) (V W Z T : Qb (𝓡 1) q),
    C.fdy.jW q V W Z T = 0
  tPX :
    C.abN.pathELength C.quotient 0 circumference = ENNReal.ofReal circumference
structure kWf {F : bY n M (Set.Icc a b)}
    {circumference : ℝ} (P : ac5 F circumference) : Prop where
  d47 : okT P.circle
  c8V : Qv (𝓡 (n + 1))
    ((𝓡 (n + 1)).prod 𝓘(ℝ, Qa ℝ (Fin (n + 1)))) ∞
    (fun q : P.charts.Point =>
      (⟨q, P.charts.aWi q⟩ : TangentBundle (𝓡 (n + 1)) P.charts.Point))
  hP8 : ∀ (t : ℝ) (q : P.charts.Point),
    (P.flow.metric t).inner q (P.charts.aWi q) (P.charts.aWi q) = 1
  fHz : ∀ (t : ℝ) (q : P.charts.Point) (V : Qb (𝓡 (n + 1)) q),
    (P.flow.connection t).connection P.charts.aWi q V = 0
  jrE : ∀ (t : ℝ) (q : P.charts.Point) (V : Qb (𝓡 (n + 1)) q),
    (P.flow.connection t).e4 q V (P.charts.aWi q) = 0
  okU : ∀ (t : ℝ) (q : P.charts.Point)
    (V W Z T : Qb (𝓡 (n + 1)) q),
    (P.flow.connection t).jW q V W Z T =
      (F.connection t).jW q.1 (P.charts.split q V).1
        (P.charts.split q W).1 (P.charts.split q Z).1 (P.charts.split q T).1
  e4_split : ∀ (t : ℝ) (q : P.charts.Point) (V W : Qb (𝓡 (n + 1)) q),
    (P.flow.connection t).e4 q V W =
      (F.connection t).e4 q.1 (P.charts.split q V).1 (P.charts.split q W).1
  e4_derivative_split : ∀ (t : ℝ) (q : P.charts.Point)
    (A V W : Qb (𝓡 (n + 1)) q),
    (P.flow.connection t).j7 (P.flow.connection t).v9
      q ![A, V, W] =
    (F.connection t).j7 (F.connection t).v9
      q.1 ![(P.charts.split q A).1, (P.charts.split q V).1, (P.charts.split q W).1]
def okW {F : bY n M (Set.Icc a b)}
    {circumference : ℝ} (P : ac5 F circumference)
    (G : aRX P.flow) : Prop :=
  ∀ (q : G.charts.Point) (V : Qb (𝓡 (n + 1 + 1)) q),
    G.connection.connection
      (G.charts.a1y (fun _ => P.charts.aWi)) q V = 0
end PoincareMT.oY
end
section
open AddCircle Set
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
theorem tGM
    {P ι : Type*} [Qc P] [Fintype ι]
    (Φ : P → (ι → ℂ) → ℂ) (Φ1 : P → (ι → ℂ) → (ι → ℂ) →L[ℝ] ℂ)
    (dOO : Qo (fun z : P × (ι → ℂ) => Φ z.1 z.2))
    (grD : Qo (fun z : P × (ι → ℂ) => Φ1 z.1 z.2))
    (hΦ : ∀ p z, Qz (Φ p) (Φ1 p z) z)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ p z, ‖Φ1 p z‖ ≤ A)
    (zO : ∀ p z w, ‖Φ1 p z - Φ1 p w‖ ≤ B * ‖z - w‖) :
    ∃ G : P → (ι → lp (fun _ : ℤ => ℂ) 2) → lp (fun _ : ℤ => ℂ) 2,
      Qo (fun z : P × (ι → lp (fun _ : ℤ => ℂ) 2) => G z.1 z.2) ∧
      (∀ p u x, aAw (L := L) 0 0 (by omega) (G p u) x =
        Φ p (cP2 (L := L) ι u x)) ∧
      ∀ p u v, ‖G p u - G p v‖ ≤ 4 * (1 + (Fintype.card ι : ℝ)) *
        (A * ‖u - v‖ + B * ‖cP2 (L := L) ι (u - v)‖ * ‖v‖) := by
  classical
  choose G _hG aWj hest using fun p =>
    tL9 (L := L) (Φ p) (Φ1 p) (hΦ p) hA hB (hbound p) (zO p)
  refine ⟨G, ?_, aWj, hest⟩
  let X := ι → lp (fun _ : ℤ => ℂ) 2
  let s : Set X := {u | ∀ i, u i ∈ dl0 (L := L)}
  let D := aAw (L := L) 0 0 (by omega)
  let DX := cP2 (L := L) ι
  let c : ℝ := 4 * (1 + (Fintype.card ι : ℝ))
  let d := ‖(⟨(fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)),
    csf (Fact.out : 0 < L)⟩ : lp (fun _ : ℤ => ℝ) 2)‖
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hd : 0 ≤ d := norm_nonneg _
  have hs : Dense s := by
    simpa only [Set.pi, Set.mem_univ, true_implies, SetLike.mem_coe, s, X] using
      dense_pi (univ : Set ι) (fun _ _ => gsb (L := L))
  apply tLz G s hs
  · intro u hu
    let g (i : ι) : C(Ja L, ℂ) := (hu i).choose
    have hg (i : ι) (x : ℝ) : Qr
        (fun y : ℝ => D (u i) (y : Ja L)) (g i (x : Ja L)) x :=
      (hu i).choose_spec x
    let V : C(Ja L, ι → ℂ) :=
      ⟨fun x i => g i x, continuous_pi (fun i => (g i).continuous)⟩
    let C (p : P) : C(Ja L, ℂ) :=
      ⟨fun x => Φ p (DX u x), dOO.comp (continuous_const.prodMk (DX u).continuous)⟩
    let C1 (p : P) : C(Ja L, ℂ) :=
      ⟨fun x => Φ1 p (DX u x) (V x),
        (grD.comp (continuous_const.prodMk (DX u).continuous)).clm_apply V.continuous⟩
    have hC : Qo C := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact dOO.comp (continuous_fst.prodMk ((DX u).continuous.comp continuous_snd))
    have hC1 : Qo C1 := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact (grD.comp (continuous_fst.prodMk ((DX u).continuous.comp continuous_snd))).clm_apply
        (V.continuous.comp continuous_snd)
    have hder (p : P) (x : ℝ) : Qr (fun y : ℝ => C p (y : Ja L))
        (C1 p (x : Ja L)) x := by
      have hv : Qr (fun y : ℝ => DX u (y : Ja L)) (V (x : Ja L)) x :=
        hasDerivAt_pi.mpr (fun i => hg i x)
      exact (hΦ p (DX u (x : Ja L))).comp_hasDerivAt x hv
    have heq (p : P) : G p u = bxS (C p) (C1 p) (hder p) := by
      apply c9e (L := L)
      rw [dO2]
      ext x
      exact aWj p u x
    simpa only [heq] using tMq C C1 hC hC1 hder
  · intro R hR
    refine ⟨⟨c * (A + B * d * R), by positivity⟩, ?_⟩
    intro p
    apply LipschitzOnWith.of_dist_le_mul
    intro u _ v hv
    simp only [dist_eq_norm]
    have hDX : ‖DX (u - v)‖ ≤ d * ‖u - v‖ := kYG _
    calc
      ‖G p u - G p v‖ ≤ c * (A * ‖u - v‖ + B * ‖DX (u - v)‖ * ‖v‖) := hest p u v
      _ ≤ c * (A * ‖u - v‖ + B * (d * ‖u - v‖) * R) := by
        gcongr
        exact hv
      _ = (c * (A + B * d * R)) * ‖u - v‖ := by ring
end PoincareMT.u9
end
section
open Set
open scoped RealInnerProductSpace
namespace PoincareMT.u9
variable {E : Type*} [Qn E] [InnerProductSpace ℝ E]
noncomputable def dzq (A : ℝ) (b₀ r₁ r₂ r₃ U P : E) : E :=
  A • r₂ + b₀ +
    (-(A * (⟪r₂, r₁⟫ - 2 * ⟪P, r₂⟫ - ⟪U, r₃⟫) + ⟪b₀, r₁⟫) /
      ⟪r₁ + P, r₁⟫) • (r₁ + P)
theorem tJ5
    {r₁ r₂ r₃ U P Q eta b₀ : E} {A lambda : ℝ}
    (hd : ⟪r₁ + P, r₁⟫ ≠ 0)
    (tJ6 : ⟪Q, r₁⟫ = -2 * ⟪P, r₂⟫ - ⟪U, r₃⟫)
    (acn : eta = A • (r₂ + Q) + b₀ - lambda • (r₁ + P)) :
    eta - (⟪eta, r₁⟫ / ⟪r₁ + P, r₁⟫) • (r₁ + P) =
      A • Q + dzq A b₀ r₁ r₂ r₃ U P := by
  have hinner : ⟪eta, r₁⟫ =
      A * (⟪r₂, r₁⟫ - 2 * ⟪P, r₂⟫ - ⟪U, r₃⟫) + ⟪b₀, r₁⟫ -
        lambda * ⟪r₁ + P, r₁⟫ := by
    rw [acn, inner_sub_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, inner_add_left, tJ6]
    ring
  have hcoeff : -lambda - ⟪eta, r₁⟫ / ⟪r₁ + P, r₁⟫ =
      -(A * (⟪r₂, r₁⟫ - 2 * ⟪P, r₂⟫ - ⟪U, r₃⟫) + ⟪b₀, r₁⟫) /
        ⟪r₁ + P, r₁⟫ := by
    rw [hinner]
    field_simp
    ring
  nth_rw 1 [acn]
  rw [dzq, smul_add]
  calc
    _ = A • Q + (A • r₂ + b₀) +
        (-lambda - ⟪eta, r₁⟫ / ⟪r₁ + P, r₁⟫) • (r₁ + P) := by
      rw [sub_smul, neg_smul]
      abel
    _ = _ := by rw [hcoeff]; abel
theorem tJ7
    {Q eta B V r₁ : E} {A : ℝ} (hA : A ≠ 0)
    (r7 : eta - (⟪eta, r₁⟫ / ⟪V, r₁⟫) • V = A • Q + B) :
    Q = A⁻¹ • (eta - (⟪eta, r₁⟫ / ⟪V, r₁⟫) • V - B) := by
  rw [r7, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hA, one_smul]
theorem tJ8
    {Z : Type*} [Qc Z] {s : Set Z}
    {A : Z → ℝ} {B V r₁ eta Q : Z → E}
    (hA : Qi A s) (hB : Qi B s)
    (hV : Qi V s) (hr₁ : Qi r₁ s)
    (jh : Qi eta s)
    (bz7 : ∀ z ∈ s, A z ≠ 0) (hd : ∀ z ∈ s, ⟪V z, r₁ z⟫ ≠ 0)
    (r7 : ∀ z ∈ s,
      eta z - (⟪eta z, r₁ z⟫ / ⟪V z, r₁ z⟫) • V z = A z • Q z + B z) :
    Qi Q s := by
  have r8 : Qi
      (fun z => eta z - (⟪eta z, r₁ z⟫ / ⟪V z, r₁ z⟫) • V z - B z) s :=
    (jh.sub (((jh.inner hr₁).div (hV.inner hr₁) hd).smul hV)).sub hB
  exact ((hA.inv₀ bz7).smul r8).congr
    (fun z hz => tJ7 (bz7 z hz) (r7 z hz))
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Manifold Topology
namespace Poincare.Manifold
open Poincare.Analysis.Calculus
theorem sns
    {n : ℕ} {M : Type*} [Qc M]
    [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    [SecondCountableTopology M]
    (f : ℕ → M → ℝ)
    (hsmooth : ∀ a : M, a2s (extChartAt (𝓡 n) a).target
      (fun k => f k ∘ (extChartAt (𝓡 n) a).symm))
    (hbound : ∀ a : M, ax4
      (extChartAt (𝓡 n) a).target (fun k => f k ∘ (extChartAt (𝓡 n) a).symm)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ b : M → ℝ,
      Qv (𝓡 n) 𝓘(ℝ, ℝ) ∞ b ∧
      (∀ x, Tendsto (fun k => f (σ k) x) atTop (𝓝 (b x))) ∧
      ∀ (a : M) (m : ℕ) (K : Set (Qa ℝ (Fin n))),
        Ql K → K ⊆ (extChartAt (𝓡 n) a).target →
        Qs
          (fun k => iteratedFDeriv ℝ m (f (σ k) ∘ (extChartAt (𝓡 n) a).symm))
          (iteratedFDeriv ℝ m (b ∘ (extChartAt (𝓡 n) a).symm)) atTop K := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨id, strictMono_id, fun _ => 0, contMDiff_const,
      fun x => isEmptyElim x, fun a => isEmptyElim a⟩
  obtain ⟨S, hS, hcover⟩ := TopologicalSpace.countable_cover_nhds
    (fun x : M => extChartAt_source_mem_nhds (I := 𝓡 n) x)
  obtain ⟨a, ha⟩ := countable_iff_exists_subset_range.mp hS
  have asK (x : M) : ∃ i, x ∈ (extChartAt (𝓡 n) (a i)).source := by
    have hx : x ∈ ⋃ y ∈ S, (extChartAt (𝓡 n) y).source := hcover.symm ▸ mem_univ x
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    obtain ⟨i, rfl⟩ := ha hy
    exact ⟨i, hxy⟩
  let c := fun i : ℕ => extChartAt (𝓡 n) (a i)
  obtain ⟨σ, hσ, u, hu, nQ⟩ :=
    g5M
      (X := fun _ => Qa ℝ (Fin n)) (Y := fun _ => ℝ)
      (fun i => isOpen_extChartAt_target (a i))
      (fun i k => f k ∘ (c i).symm) (fun i => hsmooth (a i)) (fun i => hbound (a i))
  have hp (i : ℕ) (z : Qa ℝ (Fin n)) (hz : z ∈ (c i).target) :
      Tendsto (fun k => f (σ k) ((c i).symm z)) atTop (𝓝 (u i z)) := by
    have he := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → Qa ℝ (Fin n))).comp_tendstoUniformlyOn
        (nQ i 0 {z} isCompact_singleton (singleton_subset_iff.mpr hz))
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      he.tendsto_at (mem_singleton z)
  choose j hj using asK
  let b : M → ℝ := fun x => u (j x) (c (j x) x)
  have fB9 (x : M) : Tendsto (fun k => f (σ k) x) atTop (𝓝 (b x)) := by
    have he := hp (j x) (c (j x) x) ((c (j x)).map_source (hj x))
    simpa only [(c (j x)).left_inv (hj x), b] using he
  have hbeq (i : ℕ) (x : M) (hx : x ∈ (c i).source) : b x = u i (c i x) := by
    have he := hp i (c i x) ((c i).map_source hx)
    rw [(c i).left_inv hx] at he
    exact tendsto_nhds_unique (fB9 x) he
  have kFc : Qv (𝓡 n) 𝓘(ℝ, ℝ) ∞ b := by
    intro x
    have hx : x ∈ (c (j x)).source := hj x
    have hc : Qm (𝓡 n) (𝓡 n) ∞ (c (j x)) x := by
      apply (contMDiffOn_extChartAt (I := 𝓡 n) (x := a (j x))).contMDiffAt
      simpa only [extChartAt_source] using extChartAt_source_mem_nhds' hx
    have eGT : ContDiffAt ℝ ∞ (u (j x)) (c (j x) x) :=
      (hu (j x)).contDiffAt (extChartAt_target_mem_nhds' ((c (j x)).map_source hx))
    apply (eGT.contMDiffAt.comp x hc).congr_of_eventuallyEq
    filter_upwards [extChartAt_source_mem_nhds' hx] with y hy
    exact hbeq (j x) y hy
  refine ⟨σ, hσ, b, kFc, fB9, ?_⟩
  intro p m K hK hKp
  apply snt
    (isOpen_extChartAt_target p)
    (fun z _ => fB9 ((extChartAt (𝓡 n) p).symm z))
    (fun A hA hAp => hσ.tendsto_atTop.eventually (hsmooth p A hA hAp))
    (fun A hA hAp l => ?_) m hK hKp
  obtain ⟨B, hB⟩ := hbound p A hA hAp l
  exact ⟨B, hσ.tendsto_atTop.eventually hB⟩
end Poincare.Manifold
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure awl (kappa : ℝ) where
  carrier : d5 3
  connectedSpace : @ConnectedSpace carrier.carrier carrier.topologicalSpace
  flow :
    let C := carrier
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qt C.carrier := C.measurableSpace
    letI : Je C.carrier := C.borelSpace
    letI : Qf (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
    letI : Qh (𝓡 3) ∞ C.carrier := C.isManifold
    letI : T2Space C.carrier := C.t2Space
    letI : T3Space C.carrier := C.t3Space
    letI : SecondCountableTopology C.carrier := C.abd
    letI : Qu C.carrier := connectedSpace
    oz 3 C.carrier
  base : carrier.carrier
  dct :
    let C := carrier
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qt C.carrier := C.measurableSpace
    letI : Je C.carrier := C.borelSpace
    letI : Qf (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
    letI : Qh (𝓡 3) ∞ C.carrier := C.isManifold
    letI : T2Space C.carrier := C.t2Space
    letI : T3Space C.carrier := C.t3Space
    letI : SecondCountableTopology C.carrier := C.abd
    letI : Qu C.carrier := connectedSpace
    flow.kappa = kappa
  bC9 :
    let C := carrier
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qt C.carrier := C.measurableSpace
    letI : Je C.carrier := C.borelSpace
    letI : Qf (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
    letI : Qh (𝓡 3) ∞ C.carrier := C.isManifold
    letI : T2Space C.carrier := C.t2Space
    letI : T3Space C.carrier := C.t3Space
    letI : SecondCountableTopology C.carrier := C.abd
    letI : Qu C.carrier := connectedSpace
    (flow.flow.connection 0).aF base = 1
structure ami (kappa : ℝ) where
  aqS : 0 < kappa
  term : ℕ → awl kappa
structure aGJ
    {kappa : ℝ} {source target : awl kappa}
    (domain : Set (ℝ × target.carrier.carrier)) where
  toFun : ℝ × target.carrier.carrier → ℝ × source.carrier.carrier
  bv0 : ∀ t x, (toFun (t, x)).1 = t
  dDu : Set.InjOn toFun domain
  inverse : ℝ × source.carrier.carrier → ℝ × target.carrier.carrier
  tA : ∀ p ∈ domain, inverse (toFun p) = p
  z7 : ∀ q ∈ toFun '' domain, toFun (inverse q) = q
  cuy :
    let C := target.carrier
    let D := source.carrier
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qf (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
    letI : Qh (𝓡 3) ∞ C.carrier := C.isManifold
    letI : Qc D.carrier := D.topologicalSpace
    letI : Qf (Qa ℝ (Fin 3)) D.carrier := D.chartedSpace
    letI : Qh (𝓡 3) ∞ D.carrier := D.isManifold
    Qe (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      toFun domain
  cBr :
    let C := target.carrier
    let D := source.carrier
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qf (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
    letI : Qh (𝓡 3) ∞ C.carrier := C.isManifold
    letI : Qc D.carrier := D.topologicalSpace
    letI : Qf (Qa ℝ (Fin 3)) D.carrier := D.chartedSpace
    letI : Qh (𝓡 3) ∞ D.carrier := D.isManifold
    Qe (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      inverse (toFun '' domain)
noncomputable def dDo
    {kappa : ℝ} {source target : awl kappa}
    {domain : Set (ℝ × target.carrier.carrier)}
    (e : aGJ (source := source) (target := target) domain)
    (t : ℝ) (x : target.carrier.carrier)
    (v w : target.carrier.tangent x) : ℝ :=
  let C := target.carrier
  let D := source.carrier
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qf (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
  letI : Qh (𝓡 3) ∞ C.carrier := C.isManifold
  letI : Qc D.carrier := D.topologicalSpace
  letI : Qt D.carrier := D.measurableSpace
  letI : Je D.carrier := D.borelSpace
  letI : Qf (Qa ℝ (Fin 3)) D.carrier := D.chartedSpace
  letI : Qh (𝓡 3) ∞ D.carrier := D.isManifold
  letI : T2Space D.carrier := D.t2Space
  letI : T3Space D.carrier := D.t3Space
  letI : SecondCountableTopology D.carrier := D.abd
  letI : Qu D.carrier := source.connectedSpace
  let ψ : target.carrier.carrier → source.carrier.carrier :=
    fun y => (e.toFun (t, y)).2
  (source.flow.flow.metric t).inner (ψ x)
    (mfderiv (𝓡 3) (𝓡 3) ψ x v)
    (mfderiv (𝓡 3) (𝓡 3) ψ x w)
noncomputable def dDn
    {kappa : ℝ} {source target : awl kappa}
    {domain : Set (ℝ × target.carrier.carrier)}
    (e : aGJ (source := source) (target := target) domain)
    (q : target.carrier.carrier) (a b : Fin 3)
    (p : ℝ × Qa ℝ (Fin 3)) : ℝ :=
  let C := target.carrier
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qf (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
  letI : Qh (𝓡 3) ∞ C.carrier := C.isManifold
  let c := extChartAt (𝓡 3) q
  let A := mfderiv (𝓡 3) (𝓡 3) c.symm p.2
  dDo e p.1 (c.symm p.2)
    (A (EuclideanSpace.basisFun (Fin 3) ℝ a))
    (A (EuclideanSpace.basisFun (Fin 3) ℝ b))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
theorem yyd
    {n : ℕ} {M : Type u} [Qc M]
    [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    [Qt M] [Je M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qu M]
    {δ κ : ℝ} (F : bY n M (Iio δ)) (hδ : 0 < δ)
    (hκ : ∀ t ∈ Iio δ, a9p (F.metric t) (F.connection t) κ) :
    aBl
      (Poincare.Geometry.bY.ad8.asr F
        (show Iic (0 : ℝ) ⊆ Iio δ from fun _ ht => ht.trans_lt hδ)
        ordConnected_Iic (show (Iic (0 : ℝ)).Nontrivial from
          ⟨-1, by norm_num, 0, by simp, by norm_num⟩)) κ := by
  intro r₀ _ t ht x r hr _ kq
  apply (hκ t (ht.trans_lt hδ)).2 x r hr
  intro y hy
  exact kq t ⟨by nlinarith [sq_pos_of_pos hr], le_rfl⟩ y hy
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open Poincare.aPh
open scoped Topology ContDiff
namespace PoincareMT.bfX
variable {E : Type*} [Qn E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance : Qn (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qx ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance : Qc (E →L[ℝ] E) :=
  (inferInstance : Qy (E →L[ℝ] E)).toUniformSpace.toTopologicalSpace
local instance : AddCommGroup (E →L[ℝ] E) :=
  (inferInstance : Qn (E →L[ℝ] E)).toAddCommGroup
local instance : Module ℝ (E →L[ℝ] E) :=
  (inferInstance : Qx ℝ (E →L[ℝ] E)).toModule
private theorem mco {A : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) : (bwo A).IsSymmetric := by
  unfold bwo
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact ((hA.mul_of_commute hA (Commute.refl A)).smul (by simp) |>.sub
    (hA.smul (by simp))).add (LinearMap.IsSymmetric.one.smul (by simp))
private theorem mcp
    {A : E →L[ℝ] E} (hA : A.toLinearMap.IsSymmetric) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → E →L[ℝ] E,
      γ 0 = A ∧ (∀ t, (γ t).toLinearMap.IsSymmetric) ∧
      ∀ t ∈ Icc (-ε) ε, Qj γ
        (bwo (γ t).toLinearMap).toContinuousLinearMap (Icc (-ε) ε) t := by
  let : Qw E := FiniteDimensional.complete ℝ E
  let S := ↥(selfAdjoint.submodule ℝ (E →L[ℝ] E))
  let ι : S →L[ℝ] (E →L[ℝ] E) := (selfAdjoint.submodule ℝ (E →L[ℝ] E)).subtypeL
  let π : (E →L[ℝ] E) →L[ℝ] S :=
    (show (E →L[ℝ] E) →ₗ[ℝ] S from selfAdjointPart ℝ).toContinuousLinearMap
  let f : S → S := fun B => π (bwo (ι B).toLinearMap).toContinuousLinearMap
  have hf : Qg ℝ 1 f :=
    (ContinuousLinearMap.contDiff π).comp ((mcq.of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ by norm_num)).comp ι.contDiff)
  have iCb (B : S) : ι (f B) =
      (bwo (ι B).toLinearMap).toContinuousLinearMap := by
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (mco
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp B.property))).coe_selfAdjointPart_apply ℝ
  let A₀ : S := ⟨A, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hA⟩
  obtain ⟨r, ε, Z, L, hr, hε, hZ, _⟩ :=
    Poincare.ODE.Parameter.p3z
      (hf.contDiffAt (x := A₀)) (U := univ) (Filter.univ_mem)
  obtain ⟨hZ₀, hd, _⟩ := hZ A₀ (Metric.mem_closedBall_self hr.le)
  refine ⟨ε, hε, fun t => ι (Z A₀ t), ?_, ?_, ?_⟩
  · simp only [hZ₀]
    rfl
  · intro t
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (Z A₀ t).property
  · intro t ht
    convert! ι.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht) using 1
    exact (iCb _).symm
theorem yzv (hn : Module.finrank ℝ E = 3)
    {c : ℝ} (hc : 1 ≤ c) {A : E →L[ℝ] E} (hA : A ∈ cn3 c)
    (l : (E →L[ℝ] E) →L[ℝ] ℝ)
    (hsupport : ∀ B ∈ cn3 c, l (B - A) ≤ 0) :
    l (bwo A.toLinearMap).toContinuousLinearMap ≤ 0 := by
  obtain ⟨ε, hε, γ, hγ₀, hsymm, hd⟩ := mcp hA.1
  have hsub : Icc 0 ε ⊆ Icc (-ε) ε := Icc_subset_Icc (by linarith) le_rfl
  have hcont : Qi γ (Icc 0 ε) :=
    fun s hs => ((hd s (hsub hs)).mono hsub).continuousWithinAt
  have hinv : ∀ s ∈ Icc 0 ε, γ s ∈ cn3 c := by
    apply yy5 hn hε.le hc (A := fun s => (γ s).toLinearMap)
      (fun v => (ContinuousLinearMap.apply ℝ E v).continuous.comp_continuousOn hcont)
      (fun s _ => hsymm s)
    · intro s hs v
      have hds := (hd s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds (by linarith [hs.1]) hs.2)
      simpa using hds.clm_apply (hasDerivAt_const s v)
    · change γ 0 ∈ cn3 c
      rwa [hγ₀]
  have hd₀ : Qr γ
      (bwo A.toLinearMap).toContinuousLinearMap 0 := by
    simpa only [hγ₀] using
      (hd 0 ⟨by linarith, hε.le⟩).hasDerivAt (Icc_mem_nhds (by linarith) hε)
  have hscalar := l.hasFDerivAt.comp_hasDerivAt 0 (hd₀.sub_const A)
  have hmax : IsMaxOn (fun s => l (γ s - A)) (Icc 0 ε) 0 := by
    intro s hs
    change l (γ s - A) ≤ l (γ 0 - A)
    simpa only [hγ₀, sub_self, map_zero] using hsupport _ (hinv s hs)
  have hcone : ε - 0 ∈ posTangentConeAt (Icc (0 : ℝ) ε) 0 :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc 0 ε).segment_subset ⟨le_rfl, hε.le⟩ ⟨hε.le, le_rfl⟩)
  have h := hmax.localize.hasFDerivWithinAt_nonpos
    hscalar.hasDerivWithinAt.hasFDerivWithinAt hcone
  change (ε - 0) * l (bwo A.toLinearMap).toContinuousLinearMap ≤ 0 at h
  nlinarith
end PoincareMT.bfX
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M] [Qt M] [Je M]
  [T3Space M] [CompactSpace M]
theorem yzK (g : RiemannianMetric n M)
    (hn : 0 < n) (p : M) :
    Tendsto (fun r : ℝ => (g.e6 (g.ball p r)).toReal / r ^ n)
      atTop (𝓝 0) := by
  apply tendsto_bdd_div_atTop_nhds_zero (b := 0)
    (B := (g.e6 univ).toReal)
  · exact Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  · exact Eventually.of_forall fun _ =>
      ENNReal.toReal_mono (g.cy3 isCompact_univ).ne
        (measure_mono (subset_univ _))
  · exact tendsto_pow_atTop hn.ne'
end PoincareMT.RiemannianMetric
namespace PoincareMT.oz
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M] [Qt M] [Je M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qu M]
  [CompactSpace M]
theorem yzJ (K : oz n M)
    (aDO : (K.flow.connection 0).adt) :
    gED K := by
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) (K.p3D aDO)
  intro t ht p
  exact (K.flow.metric t).p3E p
    (fun r _ => ((K.flow.metric t).cF4 (K.complete t ht) p r).ne)
    ((K.flow.metric t).yzK hn p)
end PoincareMT.oz
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M] [Qt M] [Je M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qu M]
structure yEC
    (K : oz n M) (reference : M) (tau : ℕ → ℝ) where
  sequence : afq K
  gEk : sequence.reference = reference
  baS : sequence.scale = tau
end PoincareMT
end
section
open scoped Manifold ContDiff
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qf (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem fkm :
    N.scale ^ 2 * N.connection.aF N.center = 1 := by
  rw [N.aye, ← Real.rpow_natCast, ← Real.rpow_mul N.aiy.le]
  norm_num only [Nat.cast_ofNat, neg_div, neg_mul, one_div_mul_cancel, Real.rpow_neg_one]
  exact inv_mul_cancel₀ N.aiy.ne'
theorem fkn (D : aO g) :
    N.scale ^ 2 * D.aF N.center = 1 := by
  have hscalar : D.aF N.center = N.connection.aF N.center := by
    unfold aO.aF aO.e4
    simp_rw [D.bHY N.connection N.center]
  rw [hscalar]
  exact N.fkm
theorem whg (N' : d9 g)
    (hscalar : (1 / 2 : ℝ) ≤ N.scale ^ 2 * N.connection.aF N'.center) :
    N'.scale ≤ 2 * N.scale := by
  have hnormal := N'.fkn N.connection
  have hmul := mul_le_mul_of_nonneg_left hscalar (sq_nonneg N'.scale)
  have hprod : N'.scale ^ 2 * (N.scale ^ 2 * N.connection.aF N'.center) =
      N.scale ^ 2 := by
    calc
      _ = N.scale ^ 2 * (N'.scale ^ 2 * N.connection.aF N'.center) := by ring
      _ = N.scale ^ 2 := by rw [hnormal, mul_one]
  rw [hprod] at hmul
  nlinarith [N.iO, N'.iO]
theorem whh (N' : d9 g)
    (hscalar : |N.scale ^ 2 * N.connection.aF N'.center - 1| < 1 / 2) :
    N'.scale ≤ 2 * N.scale :=
  N.whg N' (by linarith [(abs_lt.mp hscalar).1])
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT
theorem cmY {T : ℝ} (hT : 0 < T)
    {K : Set ℝ} (hK : Ql K) (hKT : K ⊆ Iio T) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ b < T ∧ K ⊆ Ioo a b := by
  obtain ⟨l, hl⟩ := (hK.insert 0).exists_isLeast (insert_nonempty 0 K)
  obtain ⟨u, hu⟩ := (hK.insert 0).exists_isGreatest (insert_nonempty 0 K)
  have hl0 : l ≤ 0 := hl.2 (mem_insert 0 K)
  have hu0 : 0 ≤ u := hu.2 (mem_insert 0 K)
  have huT : u < T := by
    rcases hu.1 with rfl | huK
    · exact hT
    · exact hKT huK
  refine ⟨l - 1, (u + T) / 2, by linarith, by linarith, by linarith, ?_⟩
  intro t ht
  have hlt := hl.2 (mem_insert_of_mem 0 ht)
  have htu := hu.2 (mem_insert_of_mem 0 ht)
  constructor <;> linarith
theorem dpi {J : ℕ → Set ℝ} {a b : ℝ}
    (h : ∀ᶠ k in Filter.atTop, Icc a b ⊆ J k) :
    ∃ N : ℕ, ∀ k, Ioo a b ⊆ J (k + N) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  exact ⟨N, fun k ↦ Ioo_subset_Icc_self.trans (hN (k + N) (by omega))⟩
noncomputable def d5.beo {n : ℕ} (C : d5 n)
    {J : Set ℝ} {a b : ℝ}
    (F : @bY n C.carrier C.topologicalSpace C.chartedSpace C.isManifold J)
    (p : C.carrier) (hsub : Ioo a b ⊆ J) (hab : a < b) : anZ n a b C := by
  letI := C.topologicalSpace
  letI := C.chartedSpace
  letI := C.isManifold
  exact {
    base := p
    flow := Poincare.Geometry.bY.ad8.asr F hsub ordConnected_Ioo (by
      refine ⟨(2 * a + b) / 3, ⟨?_, ?_⟩, (a + 2 * b) / 3, ⟨?_, ?_⟩, ?_⟩ <;> linarith)
    e6 := C.cg9 (F.metric 0)
    dDG := fun _ _ ↦ (1, 0)
    eSJ := fun _ _ ↦ rfl
    dpn := fun _ _ ↦ rfl }
noncomputable def eyR {n : ℕ} (C : ℕ → d5 n)
    {J : ℕ → Set ℝ} {a b : ℝ}
    (F : ∀ k, @bY n (C k).carrier (C k).topologicalSpace
      (C k).chartedSpace (C k).isManifold (J k))
    (p : ∀ k, (C k).carrier) (N : ℕ)
    (hsub : ∀ k, Ioo a b ⊆ J (k + N)) (hab : a < b) :
    auw n a b where
  carrier := fun k ↦ C (k + N)
  flow := fun k ↦ (C (k + N)).beo (F (k + N)) (p (k + N)) (hsub k) hab
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.adL
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
theorem jZ5 (G : adL S)
    (q : G.f9.carrier) (r : ℕ) (a b : Fin n)
    (p : ℝ × Qa ℝ (Fin n)) (ht : p.1 ∈ Ioo T' T)
    (hp :
      letI : Qc G.f9.carrier := G.f9.topologicalSpace
      letI : Qf (Qa ℝ (Fin n)) G.f9.carrier :=
        G.f9.chartedSpace
      p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Tendsto (fun k ↦ iteratedFDeriv ℝ r
      (d5.ahT G.f9 q
        (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)) a b) p)
      atTop (𝓝 (iteratedFDeriv ℝ r
        (d5.ahT G.f9 q
          (fun t x v w ↦ G.f9.aGK (G.m4.w9 t) x v w) a b) p)) := by
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  let : Qf (Qa ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : Qh (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  obtain ⟨j, hj⟩ := G.aoZ
    (isCompact_singleton (x := (extChartAt (𝓡 n) q).symm p.2))
  have hdom : {p} ⊆ {z | z.1 ∈ Ioo T' T ∧ z.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion j} :=
    singleton_subset_iff.mpr ⟨ht, hp, hj (mem_singleton _)⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, _, hN⟩ := G.aWC q j r {p} isCompact_singleton hdom ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  simpa only [dist_eq_norm, bUm] using hN k hk a b p (mem_singleton p)
theorem yMa (G : adL S)
    (q : G.f9.carrier) (r : ℕ) (a b : Fin n)
    (p : ℝ × Qa ℝ (Fin n)) (ht : p.1 ∈ Ioo T' T)
    (hp :
      letI : Qc G.f9.carrier := G.f9.topologicalSpace
      letI : Qf (Qa ℝ (Fin n)) G.f9.carrier :=
        G.f9.chartedSpace
      p.2 ∈ (extChartAt (𝓡 n) q).target)
    (v : Fin r → ℝ × Qa ℝ (Fin n)) :
    Tendsto (fun k ↦ iteratedFDeriv ℝ r
      (d5.ahT G.f9 q
        (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)) a b) p v)
      atTop (𝓝 (iteratedFDeriv ℝ r
        (d5.ahT G.f9 q
          (fun t x v w ↦ G.f9.aGK (G.m4.w9 t) x v w) a b) p v)) :=
  (continuous_eval_const v).continuousAt.tendsto.comp
    (G.jZ5 q r a b p ht hp)
end PoincareMT.adL
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.adL
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
theorem zoG
    (G : adL S) (k : ℕ) (t : ℝ)
    (x : G.f9.carrier) {ε : ℝ}
    (lZ : ∀ u w : G.f9.tangent x,
      G.f9.bJH (G.m4.w9 t) x u ≤ 1 →
      G.f9.bJH (G.m4.w9 t) x w ≤ 1 →
      |aL1 G.m4 (S.flow (G.subsequence k))
          (G.embedding k) t x u w -
        G.f9.aGK (G.m4.w9 t) x u w| < ε)
    (v : G.f9.tangent x) :
    |aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)
        t x v v - G.f9.aGK (G.m4.w9 t) x v v| ≤
      ε * G.f9.aGK (G.m4.w9 t) x v v := by
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  let : Qf (Qa ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : Qh (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  let C := S.carrier (G.subsequence k)
  let : Qc C.carrier := C.topologicalSpace
  let : Qf (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qh (𝓡 n) ∞ C.carrier := C.isManifold
  by_cases hv : v = 0
  · subst v
    simp [aL1, d5.aGK]
  let a := G.f9.bJH (G.m4.w9 t) x v
  have ha : 0 < a := Real.sqrt_pos.mpr ((G.m4.w9 t).pos x v hv)
  have ha2 : a ^ 2 = G.f9.aGK (G.m4.w9 t) x v v :=
    Real.sq_sqrt ((G.m4.w9 t).pos x v hv).le
  have hi : a⁻¹ ^ 2 * a ^ 2 = 1 := by field_simp
  let u : G.f9.tangent x := a⁻¹ • v
  have hu : G.f9.bJH (G.m4.w9 t) x u = 1 := by
    change Real.sqrt _ = 1
    simp only [u, d5.aGK, map_smul, smul_apply, smul_eq_mul]
    rw [show a⁻¹ * (a⁻¹ * (G.m4.w9 t).inner x v v) = 1 by
      change a⁻¹ * (a⁻¹ * G.f9.aGK (G.m4.w9 t) x v v) = 1
      rw [← ha2]
      nlinarith [hi]]
    exact Real.sqrt_one
  have hc := (lZ u u hu.le hu.le).le
  have jg :
      aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)
          t x u u - G.f9.aGK (G.m4.w9 t) x u u =
        a⁻¹ ^ 2 *
          (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)
            t x v v - G.f9.aGK (G.m4.w9 t) x v v) := by
    simp only [u, aL1, d5.aGK, map_smul,
      smul_apply, smul_eq_mul]
    ring
  rw [jg, abs_mul, abs_of_nonneg (sq_nonneg _)] at hc
  have h := mul_le_mul_of_nonneg_right hc (sq_nonneg a)
  rw [mul_comm (a⁻¹ ^ 2), mul_assoc, hi, mul_one, ha2] at h
  exact h
theorem gK9
    (G : adL S) {K : Set G.f9.carrier}
    (hK : @IsCompact G.f9.carrier G.f9.topologicalSpace K)
    {t : ℝ} (ht : t ∈ Ioo T' T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ K, ∀ v : G.f9.tangent x,
      (1 - ε) * G.f9.aGK (G.m4.w9 t) x v v ≤
        aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)
          t x v v ∧
      aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)
          t x v v ≤
        (1 + ε) * G.f9.aGK (G.m4.w9 t) x v v := by
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  obtain ⟨j, hj⟩ := G.aoZ hK
  obtain ⟨N, _, hN⟩ := G.b12 j K {t} hK hj
    isCompact_singleton (singleton_subset_iff.mpr ht) ε hε
  filter_upwards [eventually_ge_atTop N] with k hk x hx v
  have h := abs_le.mp (G.zoG k t x
    (hN k hk t (mem_singleton t) x hx) v)
  constructor <;> linarith [h.1, h.2]
theorem dF3
    (G : adL S) {K : Set G.f9.carrier}
    (hK : @IsCompact G.f9.carrier G.f9.topologicalSpace K)
    {t C : ℝ} (ht : t ∈ Ioo T' T) (hC : 1 < C) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ K, ∀ v : G.f9.tangent x,
      Real.sqrt (aL1 G.m4 (S.flow (G.subsequence k))
          (G.embedding k) t x v v) ≤
        C * G.f9.bJH (G.m4.w9 t) x v ∧
      G.f9.bJH (G.m4.w9 t) x v ≤
        C * Real.sqrt (aL1 G.m4 (S.flow (G.subsequence k))
          (G.embedding k) t x v v) := by
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  let : Qf (Qa ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : Qh (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  have hCpos : 0 < C := zero_lt_one.trans hC
  have j4 : 0 < C ^ 2 - 1 := by nlinarith
  have jG : 0 < 1 - C⁻¹ ^ 2 := by
    have hi := inv_pos.mpr hCpos
    have hi1 := (inv_lt_one₀ hCpos).mpr hC
    nlinarith
  let ε := min (C ^ 2 - 1) (1 - C⁻¹ ^ 2)
  filter_upwards [G.gK9 hK ht (lt_min j4 jG)]
    with k hk x hx v
  let a := G.f9.aGK (G.m4.w9 t) x v v
  let b := aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k) t x v v
  have ha : 0 ≤ a := by
    by_cases hv : v = 0
    · simp [a, hv, d5.aGK]
    · exact ((G.m4.w9 t).pos x v hv).le
  have hh := hk x hx v
  change (1 - ε) * a ≤ b ∧ b ≤ (1 + ε) * a at hh
  have he1 : ε ≤ C ^ 2 - 1 := min_le_left _ _
  have he2 : ε ≤ 1 - C⁻¹ ^ 2 := min_le_right _ _
  have hab : b ≤ C ^ 2 * a := hh.2.trans
    (mul_le_mul_of_nonneg_right (by linarith) ha)
  have hba : a ≤ C ^ 2 * b := by
    have hh' : C⁻¹ ^ 2 * a ≤ b :=
      (mul_le_mul_of_nonneg_right (by linarith) ha).trans hh.1
    have hm := mul_le_mul_of_nonneg_left hh' (sq_nonneg C)
    have hi : C ^ 2 * C⁻¹ ^ 2 = 1 := by field_simp
    simpa only [← mul_assoc, hi, one_mul] using hm
  change Real.sqrt b ≤ C * Real.sqrt a ∧ Real.sqrt a ≤ C * Real.sqrt b
  constructor
  · rw [← Real.sqrt_sq hCpos.le, ← Real.sqrt_mul (sq_nonneg C)]
    exact Real.sqrt_le_sqrt hab
  · rw [← Real.sqrt_sq hCpos.le, ← Real.sqrt_mul (sq_nonneg C)]
    exact Real.sqrt_le_sqrt hba
end PoincareMT.adL
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aNa
variable {n : ℕ} {T' T : ℝ} {C D : d5 n}
  {F : anZ n T' T C} {G : anZ n T' T D} {U : Set C.carrier}
noncomputable def baT
    (e : aNa F G (Ioo T' T ×ˢ U))
    (hU : @IsOpen C.carrier C.topologicalSpace U) {t : ℝ} (ht : t ∈ Ioo T' T) :
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qc D.carrier := D.topologicalSpace
    Qk C.carrier D.carrier := by
  let : Qc C.carrier := C.topologicalSpace
  let : Qf (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qh (𝓡 n) ∞ C.carrier := C.isManifold
  let : Qc D.carrier := D.topologicalSpace
  let : Qf (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
  let : Qh (𝓡 n) ∞ D.carrier := D.isManifold
  let f := fun x => (e.toFun (t, x)).2
  let f' := fun y => (e.inverse (t, y)).2
  have hleft (x : C.carrier) (hx : x ∈ U) : f' (f x) = x := by
    have hp : e.toFun (t, x) = (t, f x) := Prod.ext (e.bv0 t x) rfl
    simpa only [hp] using congrArg Prod.snd (e.tA (t, x) ⟨ht, hx⟩)
  exact
    { toFun := f
      invFun := f'
      source := U
      target := f '' U
      map_source' := fun x hx => mem_image_of_mem f hx
      map_target' := by rintro _ ⟨x, hx, rfl⟩; simpa only [hleft x hx] using hx
      left_inv' := hleft
      right_inv' := by rintro _ ⟨x, hx, rfl⟩; rw [hleft x hx]
      open_source := hU
      open_target := e.iCz hU ht
      continuousOn_toFun := fun x hx =>
        (e.aVQ hU ht hx).continuousAt.continuousWithinAt
      continuousOn_invFun := by
        rintro _ ⟨x, hx, rfl⟩
        exact (e.cBx hU ht hx).continuousAt.continuousWithinAt }
end PoincareMT.aNa
namespace PoincareMT.RiemannianMetric
theorem cGW
    {n : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    [Qf (Qa ℝ (Fin n)) N] [Qh (𝓡 n) ∞ N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (e : Qk M N) (he : e.MDifferentiable (𝓡 n) (𝓡 n))
    {V : Set M} (hV : V ⊆ e.source) {C : ℝ}
    (hbound : ∀ x ∈ V, ∀ v : Qb (𝓡 n) x,
      g.cV x v ≤ C * h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)) :
    ∀ y ∈ e '' V, ∀ v : Qb (𝓡 n) y,
      g.cV (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y v) ≤
        C * h.cV y v := by
  rintro _ ⟨x, hx, rfl⟩ v
  obtain ⟨w, hw⟩ := (he.mfderiv (hV hx)).surjective v
  change mfderiv (𝓡 n) (𝓡 n) e x w = v at hw
  have wL := congrArg (fun L => L w) (he.symm_comp_deriv (hV hx))
  change mfderiv (𝓡 n) (𝓡 n) e.symm (e x)
    (mfderiv (𝓡 n) (𝓡 n) e x w) = w at wL
  rw [← hw, wL, e.left_inv (hV hx)]
  exact hbound x hx w
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.adL
theorem zlP
    {n : ℕ} {T' T : ℝ} (H : axa n T' T)
    (G : adL H.sequence) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Ioo T' T,
      ∀ x ∈ G.m4.awj s A, ∀ᶠ k : ℕ in atTop,
        let C := H.sequence.carrier (G.subsequence k)
        letI : Qc C.carrier := C.topologicalSpace
        letI : Qf (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
        letI : Qh (𝓡 n) ∞ C.carrier := C.isManifold
        ∀ t ∈ Ioo T' T,
          ((H.sequence.flow (G.subsequence k)).flow.connection t).iQ
            ((G.embedding k).toFun (t, x)).2 ≤ K := by
  obtain ⟨K, hK, hbound⟩ := H.cmZ (2 * A) (by positivity)
  refine ⟨K, hK, ?_⟩
  intro s hs x hx
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  obtain ⟨j, hj⟩ := G.aoZ (isCompact_singleton (x := x))
  have hxj : x ∈ G.exhaustion j := hj (mem_singleton x)
  have hsub := G.ahP.tendsto_atTop.eventually hbound
  filter_upwards [hsub, G.lHl H.aTF hs hx,
    eventually_ge_atTop j] with k hk hball hjk
  let C := H.sequence.carrier (G.subsequence k)
  let : Qc C.carrier := C.topologicalSpace
  let : Qf (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qh (𝓡 n) ∞ C.carrier := C.isManifold
  intro t ht
  have htime := (G.embedding k).f0N ht hs (G.auQ hjk hxj)
  rw [htime]
  exact hk s hs t ht _ hball
theorem zlQ
    {n : ℕ} {T' T : ℝ} (H : axa n T' T)
    (G : adL H.sequence) (A : ℝ) (hA : 0 < A)
    (zlR : letI : Qc G.f9.carrier := G.f9.topologicalSpace;
      letI : Qf (Qa ℝ (Fin n)) G.f9.carrier := G.f9.chartedSpace;
      letI : Qh (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold;
      ∀ s ∈ Ioo T' T, ∀ x ∈ G.m4.awj s A,
      ∀ t ∈ Ioo T' T,
        Tendsto (fun k : ℕ =>
          let C := H.sequence.carrier (G.subsequence k)
          letI : Qc C.carrier := C.topologicalSpace
          letI : Qf (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
          letI : Qh (𝓡 n) ∞ C.carrier := C.isManifold
          ((H.sequence.flow (G.subsequence k)).flow.connection t).iQ
            ((G.embedding k).toFun (t, x)).2)
          Filter.atTop (𝓝 ((G.m4.flow.connection t).iQ x))) :
    (letI : Qc G.f9.carrier := G.f9.topologicalSpace;
      letI : Qf (Qa ℝ (Fin n)) G.f9.carrier := G.f9.chartedSpace;
      letI : Qh (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold;
      ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Ioo T' T,
      ∀ x ∈ G.m4.awj s A, ∀ t ∈ Ioo T' T,
        (G.m4.flow.connection t).iQ x ≤ K) := by
  letI : Qc G.f9.carrier := G.f9.topologicalSpace
  letI : Qf (Qa ℝ (Fin n)) G.f9.carrier := G.f9.chartedSpace
  letI : Qh (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  obtain ⟨K, hK, hbound⟩ := zlP H G A hA
  refine ⟨K, hK, ?_⟩
  intro s hs x hx t ht
  apply le_of_tendsto (zlR s hs x hx t ht)
  filter_upwards [hbound s hs x hx] with k hk
  exact hk t ht
end PoincareMT.adL
end
section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
variable {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type*} [∀ k, Qy (M k)]
    [∀ k, Qf (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qh (𝓡 n) ∞ (M k)]
    {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
      (𝓝 (D i j (x, y))))
    (L : ι → ℝ≥0) (he : ∀ k i, Jb (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, Qf (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
include hD he hc jG hopen hconn hsmooth in
theorem znn
    (g : ∀ k, RiemannianMetric n (M k))
    (B : ι → Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : ∀ i, TendstoLocallyUniformlyOn
      (fun k => (g k).c7 (aeT U hU (e k i)))
      (B i) atTop (U i))
    (bka : ∀ i, Qi (B i) (U i))
    (i j : ι)
    (hbound : ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x)))) :
    let f := azr U hU (transition (fun i j => D i j) i j)
    ∀ x ∈ Subtype.val '' overlap (fun i j => D i j) i j, ∀ v w,
      B j (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) = B i x v w := by
  let : ∀ i, Qf (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, Qh (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  apply aF4.jjp (hU j)
    (a6s := fun k => (g k).c7 (aeT U hU (e k i)))
    (apT := fun k => (g k).c7 (aeT U hU (e k j)))
    (fseq := fun k => azr U hU
      (fun x => Function.invFun (e k j) (e k i x)))
    ?_ (hB j) (bka j) ?_ ?_ ?_ ?_
  · intro x hx v w
    obtain ⟨x, hx, rfl⟩ := hx
    exact ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (_ →L[ℝ] ℝ) v).continuous.tendsto _).comp
        ((hB i).tendsto_at x.property))
  · rintro _ ⟨x, hx, rfl⟩
    rw [dBD]
    exact (transition (fun i j => D i j) i j x).property
  · intro x hx
    exact gHy U hU hD L he c hc jG hopen hconn i j hx
  · intro x hx v
    have nQ := pGk U hU hD L he c hc jG
      hopen hconn hsmooth i j hbound 1 hx
    have hev := ContinuousMultilinearMap.uniformContinuous_eval_const
      (𝕜 := ℝ) (F := Qa ℝ (Fin n)) (fun _ : Fin 1 => v)
    simpa only [Function.comp_def, iteratedFDeriv_one_apply] using
      (hev.continuous.tendsto _).comp nQ
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨V, _, hxV, K, _, hrep⟩ :=
      ivw hD L he c hc jG hopen hconn hx
    filter_upwards [hrep] with k hk v w
    exact qkr U hU (g k) (hsmooth k i).contMDiff
      (hsmooth k j) (hopen k j).injective (hopen k j).isOpen_range x
      (image_subset_range _ _ (hk x hxV).1) v w
end PoincareMT.adN
end
section
set_option backward.isDefEq.respectTransparency false
open Set Poincare.Gluing
open scoped Manifold ContDiff Topology
namespace PoincareMT.adN
variable {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
private theorem znC (i : ι) (x : Piece U i) :
    letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    mfderiv (𝓡 n) (𝓡 n)
      (hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm
      (x : Qa ℝ (Fin n)) =
        ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) := by
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  have hc : ⇑(extChartAt (𝓡 n) x) =
      (Subtype.val : Piece U i → Qa ℝ (Fin n)) := rfl
  have hi : ⇑(extChartAt (𝓡 n) x).symm =
      (hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm := rfl
  have hd := mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ, hc, hi] at hd
  exact hd
theorem cRn
    {M : Type*} [Qc M]
    [Qf (Qa ℝ (Fin n)) M]
    {i : ι} {e : Piece U i → M} (x : Piece U i)
    (he : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      Qm (𝓡 n) (𝓡 n) ∞ e x) :
    letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    mfderiv (𝓡 n) (𝓡 n) (aeT U hU e)
      (x : Qa ℝ (Fin n)) = mfderiv (𝓡 n) (𝓡 n) e x := by
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let r := (hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm
  have hr : r (x : Qa ℝ (Fin n)) = x :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv
      (Subtype.val : Piece U i → Qa ℝ (Fin n))
      (hU i).isOpenEmbedding_subtypeVal
  have hrs : Qm (𝓡 n) (𝓡 n) ∞ r (x : Qa ℝ (Fin n)) :=
    (contMDiffOn_isOpenEmbedding_symm (I := 𝓡 n) (n := ∞)
      (hU i).isOpenEmbedding_subtypeVal).contMDiffAt
      ((hU i).isOpenEmbedding_subtypeVal.isOpen_range.mem_nhds ⟨x, rfl⟩)
  have he' : Qm (𝓡 n) (𝓡 n) ∞ e (r (x : Qa ℝ (Fin n))) := by
    rw [hr]
    exact he
  have hd := mfderiv_comp (x : Qa ℝ (Fin n))
    (he'.mdifferentiableAt (by simp)) (hrs.mdifferentiableAt (by simp))
  have hdr : mfderiv (𝓡 n) (𝓡 n) r (x : Qa ℝ (Fin n)) =
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) :=
    znC U hU i x
  rw [hr, hdr] at hd
  ext v
  exact congrArg (fun A => A v) hd
variable (O : avO (fun i => Piece U i)) (hs : buN U hU O)
    (g : ∀ i, a7w U hU i) (hg : bK7 U hU O g)
theorem znD (i : ι) (x : Piece U i) :
    letI : ∀ j, Qf (Qa ℝ (Fin n)) (Piece U j) :=
      fun j => (hU j).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ j, Qh (𝓡 n) ∞ (Piece U j) :=
      fun j => (hU j).isOpenEmbedding_subtypeVal.isManifold_singleton
    letI := atE U hU O
    letI := aQU U hU O hs
    (bof U hU O hs g hg).c7
      (aeT U hU (O.include i)) (x : Qa ℝ (Fin n)) =
        (g i).inner x := by
  let : ∀ j, Qf (Qa ℝ (Fin n)) (Piece U j) :=
    fun j => (hU j).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ j, Qh (𝓡 n) ∞ (Piece U j) :=
    fun j => (hU j).isOpenEmbedding_subtypeVal.isManifold_singleton
  let := atE U hU O
  let := aQU U hU O hs
  have hd := cRn U hU x
    ((cxX U hU O hs i).contMDiff x)
  ext v w
  change (bof U hU O hs g hg).inner
    (aeT U hU (O.include i) x)
    (mfderiv (𝓡 n) (𝓡 n) (aeT U hU (O.include i)) x v)
    (mfderiv (𝓡 n) (𝓡 n) (aeT U hU (O.include i)) x w) =
      (g i).inner x v w
  rw [a6H, hd]
  exact (faR U hU O hs g hg i x v w).symm
theorem llN
    (B : ι → Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : letI : ∀ j, Qf (Qa ℝ (Fin n)) (Piece U j) :=
        fun j => (hU j).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI : ∀ j, Qh (𝓡 n) ∞ (Piece U j) :=
        fun j => (hU j).isOpenEmbedding_subtypeVal.isManifold_singleton
      ∀ j (x : Piece U j) v w, (g j).inner x v w = B j x v w)
    (i : ι) :
    letI := atE U hU O
    letI := aQU U hU O hs
    EqOn ((bof U hU O hs g hg).c7
      (aeT U hU (O.include i))) (B i) (U i) := by
  let : ∀ j, Qf (Qa ℝ (Fin n)) (Piece U j) :=
    fun j => (hU j).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ j, Qh (𝓡 n) ∞ (Piece U j) :=
    fun j => (hU j).isOpenEmbedding_subtypeVal.isManifold_singleton
  let := atE U hU O
  let := aQU U hU O hs
  intro x hx
  rw [znD U hU O hs g hg i ⟨x, hx⟩]
  ext v w
  exact hB i ⟨x, hx⟩ v w
theorem mfx
    (j4s : ∀ i, ℝ → a7w U hU i)
    (lV : ∀ t, bK7 U hU O (fun i => j4s i t))
    {J : Set ℝ}
    (B : ι → ℝ × Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : letI : ∀ j, Qf (Qa ℝ (Fin n)) (Piece U j) :=
        fun j => (hU j).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI : ∀ j, Qh (𝓡 n) ∞ (Piece U j) :=
        fun j => (hU j).isOpenEmbedding_subtypeVal.isManifold_singleton
      ∀ t ∈ J, ∀ j (x : Piece U j) v w, (j4s j t).inner x v w = B j (t, x) v w)
    (i : ι) :
    letI := atE U hU O
    letI := aQU U hU O hs
    EqOn (fun p : ℝ × Qa ℝ (Fin n) =>
      (bof U hU O hs (fun j => j4s j p.1) (lV p.1)).c7
        (aeT U hU (O.include i)) p.2) (B i) (J ×ˢ U i) := by
  let : ∀ j, Qf (Qa ℝ (Fin n)) (Piece U j) :=
    fun j => (hU j).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ j, Qh (𝓡 n) ∞ (Piece U j) :=
    fun j => (hU j).isOpenEmbedding_subtypeVal.isManifold_singleton
  let := atE U hU O
  let := aQU U hU O hs
  intro p hp
  exact llN U hU O hs
    (fun j => j4s j p.1) (lV p.1) (fun j x => B j (p.1, x))
    (hB p.1 hp.1) i hp.2
end PoincareMT.adN
end
section
open Set Filter Metric
open scoped Topology NNReal
namespace PoincareMT.adN
variable {ι : Type*} {X : ι → Type*} [∀ i, Qy (X i)]
    {M : ℕ → Type*} [∀ k, Qy (M k)]
    {e : ∀ k i, X i → M k} {D : ∀ i j, C(X i × X j, ℝ)}
    (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
      (𝓝 (D i j (x, y))))
    (O : Poincare.Gluing.avO X)
    (hrel : ∀ i j (x : X i) (y : X j), O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0)
include hD in
theorem mnC {i j l : ι} (p : X i) {x : X j} {y : X l}
    (hxy : D j l (x, y) = 0) : D i j (p, x) = D i l (p, y) := by
  apply le_antisymm
  · have hrev : D l j (y, x) = 0 := (comm hD l j y x).trans hxy
    simpa only [hrev, add_zero] using triangle hD i l j p y x
  · simpa only [hxy, add_zero] using triangle hD i j l p x y
noncomputable def drI {i₀ : ι} (p : X i₀) : C(Quotient O.setoid, ℝ) where
  toFun := Quotient.lift (fun x : Σ i, X i => D i₀ x.1 (p, x.2))
    (fun a b hab => mnC hD p ((hrel a.1 b.1 a.2 b.2).mp hab))
  continuous_toFun := continuous_quot_lift _ (continuous_sigma_iff.mpr fun i =>
    (D i₀ i).continuous.comp (continuous_const.prodMk continuous_id))
@[simp] theorem aft8 {i₀ : ι} (p : X i₀) (i : ι) (x : X i) :
    drI hD O hrel p (O.include i x) = D i₀ i (p, x) := rfl
@[simp] theorem znF {i₀ : ι} (p : X i₀) :
    drI hD O hrel p (O.include i₀ p) = 0 := self hD i₀ p
theorem znG
    (L : ι → ℝ≥0) (he : ∀ k i, Jb (L i) (e k i))
    (s : Finset ι) (K : ∀ j, Set (X j)) (hK : ∀ j ∈ s, Ql (K j))
    {i₀ : ι} (p : X i₀) {r R : ℝ} (hr : r < R)
    (hcover : ∀ᶠ k in atTop, ball (e k i₀ p) R ⊆ ⋃ j ∈ s, e k j '' K j) :
    Ql {q | drI hD O hrel p q ≤ r} := by
  obtain ⟨hcompact, an4⟩ :=
    zng hD L he O hrel s K hK p R hcover
  apply hcompact.of_isClosed_subset
    (isClosed_le (drI hD O hrel p).continuous continuous_const)
  intro q hq
  induction q using Quotient.inductionOn with
  | h x => exact an4 x.1 x.2 (lt_of_le_of_lt hq hr)
theorem znH
    (L : ι → ℝ≥0) (he : ∀ k i, Jb (L i) (e k i))
    {i₀ : ι} (p : X i₀)
    (hcover : ∀ R : ℝ, 0 < R → ∃ s : Finset ι, ∃ K : ∀ j, Set (X j),
      (∀ j ∈ s, Ql (K j)) ∧
        ∀ᶠ k in atTop, ball (e k i₀ p) R ⊆ ⋃ j ∈ s, e k j '' K j) :
    ∃ V : ℕ → Set (Quotient O.setoid),
      (∀ j, V j = {q | drI hD O hrel p q < (j : ℝ) + 1}) ∧
      (∀ j, IsOpen (V j)) ∧ (∀ j, O.include i₀ p ∈ V j) ∧
      (∀ j, Ql (closure (V j))) ∧
      (∀ j, closure (V j) ⊆ V (j + 1)) ∧ (⋃ j, V j) = univ := by
  let ρ := drI hD O hrel p
  let V : ℕ → Set (Quotient O.setoid) := fun j => {q | ρ q < (j : ℝ) + 1}
  have hclosure (j : ℕ) : closure (V j) ⊆ {q | ρ q ≤ (j : ℝ) + 1} :=
    (isClosed_le ρ.continuous continuous_const).closure_subset_iff.mpr
      (fun q h => show ρ q ≤ (j : ℝ) + 1 from le_of_lt h)
  have hc (j : ℕ) : Ql {q | ρ q ≤ (j : ℝ) + 1} := by
    obtain ⟨s, K, hK, hcov⟩ := hcover ((j : ℝ) + 2) (by positivity)
    exact znG hD O hrel L he s K hK p
      (by linarith) hcov
  refine ⟨V, fun _ => rfl, fun _ => isOpen_lt ρ.continuous continuous_const,
    ?_, ?_, ?_, ?_⟩
  · intro j
    change drI hD O hrel p (O.include i₀ p) < (j : ℝ) + 1
    rw [znF]
    positivity
  · intro j
    exact (hc j).of_isClosed_subset isClosed_closure (hclosure j)
  · intro j q hq
    have h : ρ q ≤ (j : ℝ) + 1 := hclosure j hq
    change ρ q < ((j + 1 : ℕ) : ℝ) + 1
    push_cast
    linarith
  · apply eq_univ_of_forall
    intro q
    obtain ⟨j, hj⟩ := exists_nat_gt (ρ q)
    exact mem_iUnion.mpr ⟨j, show ρ q < (j : ℝ) + 1 by linarith⟩
private theorem znI {Y : Type*} [Qc Y]
    [Jc Y] {V : Set Y} (hV : IsOpen V) (p : Y) :
    frontier (connectedComponentIn V p) ⊆ frontier V := by
  intro q hq
  refine ⟨closure_mono (connectedComponentIn_subset V p) hq.1, ?_⟩
  rw [hV.interior_eq]
  intro hqV
  have hqC : q ∈ connectedComponentIn V q := mem_connectedComponentIn hqV
  obtain ⟨y, hyq, hyp⟩ := mem_closure_iff_nhds.mp hq.1
    (connectedComponentIn V q) (hV.connectedComponentIn.mem_nhds hqC)
  have heq : connectedComponentIn V q = connectedComponentIn V p :=
    (connectedComponentIn_eq hyq).trans (connectedComponentIn_eq hyp).symm
  apply hq.2
  rw [hV.connectedComponentIn.interior_eq]
  exact heq ▸ hqC
theorem znJ
    [PreconnectedSpace (Quotient O.setoid)] [Jc (Quotient O.setoid)]
    (L : ι → ℝ≥0) (he : ∀ k i, Jb (L i) (e k i))
    {i₀ : ι} (p : X i₀)
    (hcover : ∀ R : ℝ, 0 < R → ∃ s : Finset ι, ∃ K : ∀ j, Set (X j),
      (∀ j ∈ s, Ql (K j)) ∧
        ∀ᶠ k in atTop, ball (e k i₀ p) R ⊆ ⋃ j ∈ s, e k j '' K j) :
    ∃ V : ℕ → Set (Quotient O.setoid),
      (∀ j, IsOpen (V j)) ∧ (∀ j, IsConnected (V j)) ∧
      (∀ j, O.include i₀ p ∈ V j) ∧ (∀ j, Ql (closure (V j))) ∧
      (∀ j, closure (V j) ⊆ V (j + 1)) ∧ (⋃ j, V j) = univ ∧
      ∀ j q, q ∈ frontier (V j) → drI hD O hrel p q = (j : ℝ) + 1 := by
  obtain ⟨U, hUeq, hUopen, hUp, hUc, qkA, hUcover⟩ :=
    znH hD O hrel L he p hcover
  let b := O.include i₀ p
  have znK : Monotone U := monotone_nat_of_le_succ fun j =>
    subset_closure.trans (qkA j)
  refine ⟨fun j => connectedComponentIn (U j) b,
    fun j => (hUopen j).connectedComponentIn,
    fun j => isConnected_connectedComponentIn_iff.mpr (hUp j),
    fun j => mem_connectedComponentIn (hUp j), ?_, ?_,
    Poincare.qkB U hUopen znK hUcover b, ?_⟩
  · intro j
    exact (hUc j).of_isClosed_subset isClosed_closure
      (closure_mono (connectedComponentIn_subset _ _))
  · intro j
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn (hUp j)))
      ((closure_mono (connectedComponentIn_subset _ _)).trans (qkA j))
  · intro j q hq
    have hqU := znI (hUopen j) b hq
    rw [hUeq j] at hqU
    exact frontier_lt_subset_eq (drI hD O hrel p).continuous
      continuous_const hqU
theorem znL
    [∀ i, Jc (X i)]
    (hlocal : ∀ i j, TendstoLocallyUniformly
      (fun k (p : X i × X j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
    (L : ι → ℝ≥0) (he : ∀ k i, Jb (L i) (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    {i₀ : ι} (p : X i₀)
    (hcover : ∀ R : ℝ, 0 < R → ∃ s : Finset ι, ∃ K : ∀ j, Set (X j),
      (∀ j ∈ s, Ql (K j)) ∧
        ∀ᶠ k in atTop, ball (e k i₀ p) R ⊆ ⋃ j ∈ s, e k j '' K j) :
    Qu (Quotient O.setoid) ∧
    ∃ V : ℕ → Set (Quotient O.setoid),
      (∀ j, IsOpen (V j)) ∧ (∀ j, IsConnected (V j)) ∧
      (∀ j, O.include i₀ p ∈ V j) ∧ (∀ j, Ql (closure (V j))) ∧
      (∀ j, closure (V j) ⊆ V (j + 1)) ∧ (⋃ j, V j) = univ ∧
      ∀ j q, q ∈ frontier (V j) → drI hD O hrel p q = (j : ℝ) + 1 := by
  let : PreconnectedSpace (Quotient O.setoid) :=
    znj hlocal O hrel L he hconn p hcover
  let : Jc (Quotient O.setoid) := oPq O
  let : Nonempty (Quotient O.setoid) := ⟨O.include i₀ p⟩
  exact ⟨⟨⟨O.include i₀ p⟩⟩, znJ hD O hrel L he p hcover⟩
end PoincareMT.adN
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.adL
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
theorem znc
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    {A : ℝ} {j : ℕ}
    (hcover : ∀ᶠ k in atTop,
      (S.flow (G.subsequence k)).azx (2 * A) ⊆
        (fun x => ((G.embedding k).toFun (0, x)).2) '' G.exhaustion j) :
    G.m4.azx A ⊆ G.exhaustion j := by
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  intro x hx
  have apn : x ∈ G.m4.awj 0 A := hx
  obtain ⟨jx, hjx⟩ := G.aoZ (K := {x}) isCompact_singleton
  have fpD : x ∈ G.exhaustion jx := hjx (mem_singleton x)
  obtain ⟨k, bqR, ddt, hkj, lWE⟩ :=
    (hcover.and ((G.lHl hT hT apn).and
      ((eventually_ge_atTop j).and (eventually_ge_atTop jx)))).exists
  obtain ⟨y, hy, heq⟩ := bqR ddt
  have heq' : (G.embedding k).toFun (0, y) = (G.embedding k).toFun (0, x) := by
    apply Prod.ext
    · simp only [(G.embedding k).bv0]
    · exact heq
  have hyx : y = x := congrArg Prod.snd ((G.embedding k).dDu (x₁ := (0, y))
    (x₂ := (0, x))
    ⟨hT, G.auQ hkj hy⟩
    ⟨hT, G.auQ lWE fpD⟩ heq')
  simpa only [hyx] using hy
theorem lI4
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    (hcover : ∀ A : ℝ, 0 < A → ∃ j : ℕ, ∀ᶠ k in atTop,
      (S.flow (G.subsequence k)).azx A ⊆
        (fun x => ((G.embedding k).toFun (0, x)).2) '' G.exhaustion j)
    (A : ℝ) (hA : 0 < A) :
    letI : Qc G.f9.carrier := G.f9.topologicalSpace
    Ql (closure (G.m4.azx A)) := by
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  obtain ⟨j, hj⟩ := hcover (2 * A) (by positivity)
  exact (G.aWt j).of_isClosed_subset isClosed_closure
    (closure_mono (G.znc hT hj))
set_option backward.isDefEq.respectTransparency false in
theorem zm8
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    (hcover : ∀ A : ℝ, 0 < A → ∃ j : ℕ, ∀ᶠ k in atTop,
      (S.flow (G.subsequence k)).azx A ⊆
        (fun x => ((G.embedding k).toFun (0, x)).2) '' G.exhaustion j) :
    G.f9.aio (G.m4.w9 0) := by
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  let : EMetricSpace G.f9.carrier :=
    G.f9.bck (G.m4.w9 0)
  let : PreconnectedSpace G.f9.carrier :=
    d5.gwi G.f9 (G.m4.w9 0)
  change Qw G.f9.carrier
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff'.mp hu 1 zero_lt_one
  let d := edist (u N) G.m4.base
  have hd : d ≠ ⊤ := Poincare.cOd _ _
  let R : ℝ := d.toReal + 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hcompact := G.lI4 hT hcover R hR
  have htail : ∀ᶠ k in atTop, u k ∈ closure (G.m4.azx R) := by
    filter_upwards [eventually_ge_atTop N] with k hk
    apply subset_closure
    change edist G.m4.base (u k) < ENNReal.ofReal R
    rw [edist_comm]
    calc
      edist (u k) G.m4.base ≤ edist (u k) (u N) + d := edist_triangle _ _ _
      _ < 1 + d := ENNReal.add_lt_add_right hd (hN k hk)
      _ ≤ ENNReal.ofReal R := by
        dsimp [R]
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num),
          ENNReal.ofReal_toReal hd]
        norm_num
        simpa only [add_comm d] using
          add_le_add_left (by norm_num : (1 : ℝ≥0∞) ≤ 2) d
  obtain ⟨x, _, hx⟩ := hcompact.isComplete (map u atTop) hu
    (le_principal_iff.mpr htail)
  exact ⟨x, hx⟩
end PoincareMT.adL
end
section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
variable {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
theorem zn7
    {i j : ι} (τ : Qk (Piece U i) (Piece U j))
    {Q : Type*} (qi : Piece U i → Q) (qj : Piece U j → Q)
    (hq : ∀ x ∈ τ.source, qi x = qj (τ x))
    {N : Set (Piece U j)} (hN : IsOpen N)
    {x : Piece U i} (hx : x ∈ τ.source) (hxN : τ x ∈ N)
    {M : ℕ → Type*} {e : ∀ k l, Piece U l → M k}
    {F : ∀ k, Q → M k}
    {a : ℕ → Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hF : ∀ᶠ k in atTop, ∀ y ∈ N,
      F k (qj y) = aeT U hU (e k j) (a k y)) :
    ∃ W : Set (Qa ℝ (Fin n)), IsOpen W ∧
      (x : Qa ℝ (Fin n)) ∈ W ∧ W ⊆ Subtype.val '' τ.source ∧
      ∀ᶠ k in atTop, EqOn
        (azr U hU (fun z => Function.invFun (e k i) (F k (qi z))))
        (azr U hU (fun y => Function.invFun (e k i) (e k j y)) ∘
          (a k ∘ azr U hU τ)) W := by
  let V := τ.source ∩ τ ⁻¹' N
  have hV : IsOpen V := τ.continuousOn.isOpen_inter_preimage τ.open_source hN
  refine ⟨Subtype.val '' V, (hU i).isOpenEmbedding_subtypeVal.isOpenMap _ hV,
    mem_image_of_mem Subtype.val ⟨hx, hxN⟩, image_mono inter_subset_left, ?_⟩
  filter_upwards [hF] with k hk z hz
  obtain ⟨y, hy, rfl⟩ := hz
  simp only [Function.comp_apply, dBD]
  rw [hq y hy.1, hk (τ y) hy.2]
  rfl
variable {M : ℕ → Type*} [∀ k, Qy (M k)]
    [∀ k, Qf (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qh (𝓡 n) ∞ (M k)]
    {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j, TendstoLocallyUniformly
      (fun k (p : Piece U i × Piece U j) => dist (e k i p.1) (e k j p.2))
      (D i j) atTop)
    (L : ι → ℝ≥0) (he : ∀ k i, Jb (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, Qf (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
include hD he hc jG hopen hconn hsmooth in
theorem zn8
    (hbound : ∀ i j, ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x))))
    (i j : ι)
    {a : ℕ → Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (drG : ∀ᶠ k in atTop, Qg ℝ ∞ (a k))
    (bDe : ∀ m K, Ql K →
      Qs (fun k => iteratedFDeriv ℝ m (a k))
        (iteratedFDeriv ℝ m id) atTop K) :
    let V := Subtype.val '' overlap (fun i j => D i j) i j
    let τ := azr U hU (transition (fun i j => D i j) i j)
    let f := fun k => azr U hU
      (fun y => Function.invFun (e k i) (e k j y))
    (∀ x ∈ V, ∃ W : Set (Qa ℝ (Fin n)),
      IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      ∀ᶠ k in atTop, Qq ℝ ∞ (f k ∘ (a k ∘ τ)) W) ∧
    ∀ m K, Ql K → K ⊆ V →
      Qs (fun k => iteratedFDeriv ℝ m (f k ∘ (a k ∘ τ)))
        (iteratedFDeriv ℝ m id) atTop K := by
  let : ∀ l, LocallyCompactSpace (Piece U l) := fun l => (hU l).locallyCompactSpace
  let hp := fun l q x y => (hD l q).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  have hopen' (l q : ι) : IsOpen (Subtype.val '' overlap (fun l q => D l q) l q) :=
    (hU l).isOpenEmbedding_subtypeVal.isOpenMap _
      (iGb hp L he c hc jG hopen hconn l q)
  have hs (l q : ι) : Qq ℝ ∞
      (azr U hU (transition (fun l q => D l q) l q))
      (Subtype.val '' overlap (fun l q => D l q) l q) :=
    gp3
      (fun _ hx => gHy U hU hp L he c hc jG
        hopen hconn l q hx)
      (fun _ hx => iGc U hU hp
        L he c hc jG hopen hconn hsmooth l q hx) (hbound l q)
  apply zn9 (hopen' i j) (hopen' j i) (hs i j) (hs j i)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨transition (fun l q => D l q) i j x, mnA hp hx,
      (dBD U hU _ x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, dBD, id_eq,
      mnB hp c hc jG hx]
  · intro x hx
    obtain ⟨W, hW, hxW, _, hWs⟩ :=
      iGc U hU hp L he c hc jG
        hopen hconn hsmooth j i hx
    exact ⟨W, hW, hxW, hWs⟩
  · intro m K hK hKV
    exact zny U hU hp L he c hc jG
      hopen hconn hsmooth j i (hbound j i) m hK hKV
  · exact drG
  · exact bDe
end PoincareMT.adN
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Poincare.Gluing
open scoped Topology Manifold ContDiff
namespace PoincareMT.adN
theorem jBn
    {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : Type*} [Qc M]
    [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    {i : ι} {e : Piece U i → M}
    (he : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e)
    (hinj : Function.Injective e) (hopen : IsOpen (range e))
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qm (𝓡 n) (𝓡 n) ∞ f x) (hx : f x ∈ range e) :
    ContDiffAt ℝ ∞ (fun y => (Function.invFun e (f y)).val) x := by
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  have hi := (gD2 he hinj).contMDiffAt
    (hopen.mem_nhds hx)
  have hv := contMDiff_isOpenEmbedding (I := 𝓡 n) (n := ∞)
    (hU i).isOpenEmbedding_subtypeVal
  exact ((hv _).comp _ (hi.comp _ hf)).contDiffAt
theorem qkF
    {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : Type*} [Qc M]
    [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {i : ι} {e : Piece U i → M}
    (he : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e)
    (hinj : Function.Injective e) (hopen : IsOpen (range e))
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qm (𝓡 n) (𝓡 n) ∞ f x) (hx : f x ∈ range e) :
    let a : Qa ℝ (Fin n) → Qa ℝ (Fin n) :=
      fun y => (Function.invFun e (f y)).val
    (g.c7 (aeT U hU e) (a x)).bilinearComp
      (fderiv ℝ a x) (fderiv ℝ a x) = g.c7 f x := by
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let a : Qa ℝ (Fin n) → Qa ℝ (Fin n) :=
    fun y => (Function.invFun e (f y)).val
  let q := aeT U hU e
  have iJ : ∀ᶠ y in 𝓝 x, f y ∈ range e :=
    hf.continuousAt.preimage_mem_nhds (hopen.mem_nhds hx)
  have ha : ContDiffAt ℝ ∞ a x :=
    jBn U hU he hinj hopen hf hx
  have hq : Qm (𝓡 n) (𝓡 n) ∞ q (a x) :=
    (caY U hU he.contMDiff).contMDiffAt
      ((hU i).mem_nhds (Function.invFun e (f x)).property)
  have heq : q ∘ a =ᶠ[𝓝 x] f := by
    filter_upwards [iJ] with y hy
    change aeT U hU e (Subtype.val (Function.invFun e (f y))) = f y
    rw [a6H, Function.invFun_eq hy]
  have hd := mfderiv_comp x (hq.mdifferentiableAt (by simp))
    (ha.differentiableAt (by simp)).mdifferentiableAt
  rw [heq.mfderiv_eq, mfderiv_eq_fderiv] at hd
  ext v w
  change g.inner (q (a x))
      (mfderiv (𝓡 n) (𝓡 n) q (a x) (fderiv ℝ a x v))
      (mfderiv (𝓡 n) (𝓡 n) q (a x) (fderiv ℝ a x w)) =
    g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)
  have hdv := congrArg (fun A => A v) hd
  have hdw := congrArg (fun A => A w) hd
  have hb := congrArg (fun z : M => g.inner z
    (mfderiv (𝓡 n) (𝓡 n) q (a x) (fderiv ℝ a x v))
    (mfderiv (𝓡 n) (𝓡 n) q (a x) (fderiv ℝ a x w))) heq.self_of_nhds
  exact hb.trans (congrArg₂ (fun v w : Qa ℝ (Fin n) => g.inner (f x) v w)
    hdv.symm hdw.symm)
end PoincareMT.adN
end
section
open Set Filter Metric Poincare.Gluing
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
theorem zn2
    {X : Type*} [Qc X] {f : ℕ → X → ℝ} {F : X → ℝ}
    {K V : Set X} (hK : Ql K) (hV : IsOpen V)
    (hF : Qi F K) (hf : Qs f F atTop K)
    (hzero : ∀ x ∈ K, F x = 0 → x ∈ V) :
    ∀ᶠ k in atTop, ∀ x ∈ K, f k x = 0 → x ∈ V := by
  by_cases hne : (K \ V).Nonempty
  · obtain ⟨x, hx, hmin⟩ := (hK.diff hV).exists_isMinOn hne
      (hF.abs.mono sdiff_subset)
    have hpos : 0 < |F x| := abs_pos.mpr (fun hz => hx.2 (hzero x hx.1 hz))
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf _ hpos] with k hk y hy hfy
    by_contra hyv
    have cQ := hk y hy
    rw [hfy, Real.dist_eq, sub_zero] at cQ
    exact (not_lt_of_ge (hmin ⟨hy, hyv⟩)) cQ
  · exact Eventually.of_forall fun _ x hx _ =>
      by_contra fun hxV => hne ⟨x, hx, hxV⟩
theorem zn3
    {X Y : Type*} [Qy X] [Qy Y]
    {M : ℕ → Type*} [∀ k, Qy (M k)]
    {e : ∀ k, X → M k} {f : ∀ k, Y → M k}
    {D : X × Y → ℝ} {L : ℝ≥0} (hf : ∀ k, Jb L (f k))
    {K : Set X} {C : Set Y}
    (hD : Qs (fun k p => dist (e k p.1) (f k p.2)) D atTop (K ×ˢ C))
    {a : ℕ → Y → Y} (ha : Qs a id atTop C) :
    Qs (fun k p => dist (e k p.1) (f k (a k p.2))) D atTop (K ×ˢ C) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hden : 0 < (L : ℝ) + 1 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hD (ε / 2) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp ha (ε / (2 * ((L : ℝ) + 1))) (by positivity)]
    with k hkD hka p hp
  have oQ : ((L : ℝ) + 1) * dist (a k p.2) p.2 < ε / 2 := by
    have h := hka p.2 hp.2
    rw [id_eq, dist_comm] at h
    have h' := (lt_div_iff₀ (show 0 < 2 * ((L : ℝ) + 1) by positivity)).mp h
    nlinarith
  have hdist : dist (f k (a k p.2)) (f k p.2) < ε / 2 :=
    ((hf k).dist_le_mul _ _).trans_lt
      ((mul_le_mul_of_nonneg_right (by linarith : (L : ℝ) ≤ L + 1)
        dist_nonneg).trans_lt oQ)
  calc
    dist (D p) (dist (e k p.1) (f k (a k p.2))) ≤
        dist (D p) (dist (e k p.1) (f k p.2)) +
          dist (dist (e k p.1) (f k p.2)) (dist (e k p.1) (f k (a k p.2))) :=
      dist_triangle _ _ _
    _ ≤ dist (D p) (dist (e k p.1) (f k p.2)) +
          dist (f k (a k p.2)) (f k p.2) := by
      gcongr
      simpa only [dist_self, zero_add, dist_comm] using
        dist_dist_dist_le (e k p.1) (f k p.2) (e k p.1) (f k (a k p.2))
    _ < ε := by linarith [hkD p hp]
end PoincareMT.adN
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Filter Set
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {J : Set ℝ}
private lemma wkK
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x : M) (a b : Qb (𝓡 n) x) :
    (F.connection t).e4 x a b = (F.connection t).e4 x b a := by
  have hi (u v : Qb (𝓡 n) x) :=
    (F.equation t (interior_subset ht) x u v).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)
  have h := (hi a b).unique (by simpa only [(F.metric _).symm] using hi b a)
  linarith
private lemma wkL
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x : M) (a b c : Qb (𝓡 n) x) :
    (F.connection t).e4 x (a - b) c =
      (F.connection t).e4 x a c - (F.connection t).e4 x b c := by
  have hi (u v : Qb (𝓡 n) x) :=
    (F.equation t (interior_subset ht) x u v).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)
  have h := (hi (a - b) c).unique (((hi a c).sub (hi b c)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp only [map_sub, sub_apply, Pi.sub_apply]))
  linarith
private lemma wkM
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) {x : M}
    {Y Z : (x : M) → Qb (𝓡 n) x}
    (hY : Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x) :
    Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => (F.connection t).e4 y (Y y) (Z y)) x := by
  exact (F.er5 ht hY hZ).comp x
    (contMDiffAt_const.prodMk contMDiffAt_id)
lemma lGl
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    {x : M}
    {Y Z : (x : M) → Qb (𝓡 n) x}
    (hY : Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x)
    (v : Qb (𝓡 n) x) :
    Qr (fun s => mvfderiv (𝓡 n)
      (fun y => (F.metric s).inner y (Y y) (Z y)) x v)
      (-2 * mvfderiv (𝓡 n) (fun y => (F.connection t).e4 y (Y y) (Z y)) x v) t := by
  have hR := (wkM F ht hY hZ).mdifferentiableAt (by simp)
  have h := Poincare.Manifold.c64
    (F.cq7 ht hY hZ)
    (fun y => (F.equation t (interior_subset ht) y (Y y) (Z y)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)) v
  apply h.congr_deriv
  rw [mvfderiv_fun_mul mdifferentiableAt_const hR]
  simp [mvfderiv]
private lemma wkN
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) {x : M}
    {Y : (y : M) → Qb (𝓡 n) y}
    (hY : Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (u w : Qb (𝓡 n) x) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    Qr (fun s => (F.metric s).inner x ((F.connection s).connection Y x u) w)
      (-2 * (F.connection t).e4 x ((F.connection t).connection Y x u) w +
        (F.metric t).inner x ((deriv (fun s => (F.connection s).connection Y x) t) u) w) t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let : Qn (Qb (𝓡 n) x) := inferInstance
  let : Qx ℝ (Qb (𝓡 n) x) := inferInstance
  let : Qn (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Qx ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  have ha := (F.contDiffAt_inner ht x).differentiableAt (by simp) |>.hasDerivAt
  have hb := (F.dA6 ht hY).differentiableAt (by simp) |>.hasDerivAt
  have hbu := hb.clm_apply (hasDerivAt_const t u)
  have h := (ha.clm_apply hbu).clm_apply (hasDerivAt_const t w)
  have hc := (ha.clm_apply (hasDerivAt_const t ((F.connection t).connection Y x u))).clm_apply
    (hasDerivAt_const t w)
  have heq := hc.unique ((F.equation t (interior_subset ht) x
    ((F.connection t).connection Y x u) w).hasDerivAt (mem_interior_iff_mem_nhds.mp ht))
  simp only [map_zero, add_zero, add_apply] at h heq
  exact h.congr_deriv (by rw [heq])
private lemma wkO
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    {x : M}
    {X Y Z : (x : M) → Qb (𝓡 n) x}
    (hX : Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    (F.metric t).inner x ((deriv (fun s => (F.connection s).connection Y x) t) (X x)) (Z x) =
      -mvfderiv (𝓡 n) (fun y => (F.connection t).e4 y (Y y) (Z y)) x (X x) -
      mvfderiv (𝓡 n) (fun y => (F.connection t).e4 y (Z y) (X y)) x (Y x) +
      mvfderiv (𝓡 n) (fun y => (F.connection t).e4 y (X y) (Y y)) x (Z x) -
      (F.connection t).e4 x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x) +
      (F.connection t).e4 x (VectorField.mlieBracket (𝓡 n) Y Z x) (X x) -
      (F.connection t).e4 x (VectorField.mlieBracket (𝓡 n) Z X x) (Y x) +
      2 * (F.connection t).e4 x ((F.connection t).connection Y x (X x)) (Z x) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  have hi (a b : Qb (𝓡 n) x) :=
    (F.equation t (interior_subset ht) x a b).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  have h := (((((lGl F ht hY hZ (X x)).add
    (lGl F ht hZ hX (Y x))).sub
    (lGl F ht hX hY (Z x))).add
    (hi (VectorField.mlieBracket (𝓡 n) X Y x) (Z x))).sub
    (hi (VectorField.mlieBracket (𝓡 n) Y Z x) (X x))).add
    (hi (VectorField.mlieBracket (𝓡 n) Z X x) (Y x))
  have heq : (fun s => 2 * (F.metric s).inner x ((F.connection s).connection Y x (X x)) (Z x))
      =ᶠ[𝓝 t] (fun s =>
        mvfderiv (𝓡 n) (fun y => (F.metric s).inner y (Y y) (Z y)) x (X x) +
        mvfderiv (𝓡 n) (fun y => (F.metric s).inner y (Z y) (X y)) x (Y x) -
        mvfderiv (𝓡 n) (fun y => (F.metric s).inner y (X y) (Y y)) x (Z x) +
        (F.metric s).inner x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x) -
        (F.metric s).inner x (VectorField.mlieBracket (𝓡 n) Y Z x) (X x) +
        (F.metric s).inner x (VectorField.mlieBracket (𝓡 n) Z X x) (Y x)) :=
    Filter.Eventually.of_forall fun s => (F.connection s).djU
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp))
  have hl := (wkN F ht hY (X x) (Z x)).const_mul 2
  have he := hl.unique (h.congr_of_eventuallyEq heq)
  linarith
theorem gwm
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x : M) (u v w : Qb (𝓡 n) x) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    (F.metric t).inner x
        ((deriv (fun s => (F.connection s).connection
          (FiberBundle.extend (Qa ℝ (Fin n)) v) x) t) u) w =
      -(F.connection t).j7 (F.connection t).v9 x ![u, v, w] -
        (F.connection t).j7 (F.connection t).v9 x ![v, u, w] +
        (F.connection t).j7 (F.connection t).v9 x ![w, u, v] := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  have hX := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) u
  have hY := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) v
  have hZ := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) w
  have hs (y : M) (a b : Qb (𝓡 n) y) :
      (F.connection t).e4 y a b = (F.connection t).e4 y b a :=
    wkK F ht y a b
  have hsub (a b c : Qb (𝓡 n) x) :
      (F.connection t).e4 x (a - b) c =
        (F.connection t).e4 x a c - (F.connection t).e4 x b c :=
    wkL F ht x a b c
  have h := wkO F ht hX hY hZ
  rw [← (F.connection t).cqV
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp)),
    ← (F.connection t).cqV
      (hY.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)),
    ← (F.connection t).cqV
      (hZ.mdifferentiableAt (by simp)) (hX.mdifferentiableAt (by simp))] at h
  simp only [aO.aiR, FiberBundle.extend_apply_self,
    hsub] at h
  simp only [aO.j7, aO.v9,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
    Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  rw [h]
  simp only [hs x _ ((F.connection t).connection _ x _)]
  have he : (fun y => (F.connection t).e4 y
      (FiberBundle.extend (Qa ℝ (Fin n)) w y)
      (FiberBundle.extend (Qa ℝ (Fin n)) u y)) =
      (fun y => (F.connection t).e4 y
      (FiberBundle.extend (Qa ℝ (Fin n)) u y)
      (FiberBundle.extend (Qa ℝ (Fin n)) w y)) := funext fun y => hs y _ _
  rw [he]
  ring
theorem pgE
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (hD : (F.connection t).adt)
    (x : M) (u v w : Qb (𝓡 n) x) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    (F.metric t).inner x
        ((deriv (fun s => (F.connection s).connection
          (FiberBundle.extend (Qa ℝ (Fin n)) v) x) t) u) w =
      -(F.connection t).j7 (F.connection t).v9 x ![u, v, w] -
        (F.connection t).j7 (F.connection t).v9 x ![v, u, w] +
        (F.connection t).j7 (F.connection t).v9 x ![w, u, v] := by
  have _ := hD
  exact F.gwm ht x u v w
theorem vLP
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x : M) (v : Qb (𝓡 n) x) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    ∃ A : Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x,
      Qr (fun s => (F.connection s).connection
        (FiberBundle.extend (Qa ℝ (Fin n)) v) x) A t ∧
      ∀ u w : Qb (𝓡 n) x,
        (F.metric t).inner x (A u) w =
          -(F.connection t).j7 (F.connection t).v9 x ![u, v, w] -
            (F.connection t).j7 (F.connection t).v9 x ![v, u, w] +
            (F.connection t).j7 (F.connection t).v9 x ![w, u, v] := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  refine ⟨_, (F.dA6 ht
    (FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) v)).differentiableAt
      (by simp) |>.hasDerivAt, ?_⟩
  intro u w
  exact F.gwm ht x u v w
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem cux (F : bY n M J) (hJ : IsOpen J)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M}
    (he : Qe (𝓡 n) (𝓡 n) ∞ e U) :
    Qq ℝ ∞ (fun z : ℝ × Qa ℝ (Fin n) =>
      (F.metric z.1).c7 e z.2) (J ×ˢ U) := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w p hp
  apply ContDiffAt.contDiffWithinAt
  let f : ℝ × Qa ℝ (Fin n) → M := fun z => e z.2
  have hf {z : ℝ × Qa ℝ (Fin n)} (hz : z.2 ∈ U) :
      Qm 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) ∞ f z :=
    (he.contMDiffAt (hU.mem_nhds hz)).comp z contDiffAt_snd.contMDiffAt
  apply (F.fSf (hJ.mem_nhds hp.1)
    (hf hp.2) (0, v) (0, w)).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.preimage_mem_nhds (hU.mem_nhds hp.2)] with z hz
  have hv := RiemannianMetric.dNd ((hf hz).mdifferentiableAt (by simp)) v
  have hw := RiemannianMetric.dNd ((hf hz).mdifferentiableAt (by simp)) w
  rw [← hv, ← hw]
  rfl
end PoincareMT.bY
end
section
open scoped Manifold ContDiff Bundle
open Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem jy4 (D : aO g) (x : M)
    (a b c d e : Qb (𝓡 n) x) :
    D.j7 D.wX x ![a, b, c, d, e] +
      D.j7 D.wX x ![b, c, a, d, e] +
      D.j7 D.wX x ![c, a, b, d, e] = 0 := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let t := trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n) : M → Type _) x
  let U := t.baseSet
  have hU : IsOpen U := t.open_baseSet
  have hx : x ∈ U := FiberBundle.mem_baseSet_trivializationAt' x
  let V : Fin 3 → (y : M) → Qb (𝓡 n) y :=
    ![FiberBundle.extend (Qa ℝ (Fin n)) a,
      FiberBundle.extend (Qa ℝ (Fin n)) b,
      FiberBundle.extend (Qa ℝ (Fin n)) c]
  let W := FiberBundle.extend (Qa ℝ (Fin n)) d
  let A := FiberBundle.extend (Qa ℝ (Fin n)) e
  have hV (i : Fin 3) : Qe (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (V i)) U := by
    fin_cases i
    · exact avC a
    · exact avC b
    · exact avC c
  have hW : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% W) U := avC d
  have hA : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% A) U := avC e
  let : Qh (𝓡 n) (minSmoothness ℝ 2) M := by
    apply IsManifold.of_le (n := (↑(⊤ : ℕ∞) : ℕ∞ω))
    simpa [minSmoothness_eq_infty] using
      (minSmoothness_monotone (𝕜 := ℝ)
        (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)))
  let : Qh (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : Qh (𝓡 n) (minSmoothness ℝ 3) M := by
    apply IsManifold.of_le (n := (↑(⊤ : ℕ∞) : ℕ∞ω))
    simpa [minSmoothness_eq_infty] using
      (minSmoothness_monotone (𝕜 := ℝ)
        (WithTop.coe_le_coe.mpr (show (3 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)))
  let B (i j : Fin 3) := VectorField.mlieBracket (𝓡 n) (V i) (V j)
  have hB (i j : Fin 3) : Qe (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (B i j)) U := by
    intro y hy
    exact (((hV i y hy).contMDiffAt (hU.mem_nhds hy)).mlieBracket_vectorField
      (m := ⊤) (n := ⊤) ((hV j y hy).contMDiffAt (hU.mem_nhds hy))
      (by simp)).contMDiffWithinAt
  let G (i : Fin 3) := fun y ↦ D.connection A y (V i y)
  have hG (i : Fin 3) : Qe (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (G i)) U := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply cAo g (G i)
    intro v
    let q := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) y
    have hyq : y ∈ U ∩ q.baseSet := ⟨hy, FiberBundle.mem_baseSet_trivializationAt' y⟩
    exact (b5J D (hU.inter q.open_baseSet)
      ((hV i).mono Set.inter_subset_left) (hA.mono Set.inter_subset_left)
      ((avC v).mono Set.inter_subset_right)).contMDiffAt
        ((hU.inter q.open_baseSet).mem_nhds hyq)
  let H (i j : Fin 3) := fun y ↦ D.connection (G j) y (V i y)
  have hH (i j : Fin 3) (_hij : i ≠ j) : Qe (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (H i j)) U := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply cAo g (H i j)
    intro v
    let q := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) y
    have hyq : y ∈ U ∩ q.baseSet := ⟨hy, FiberBundle.mem_baseSet_trivializationAt' y⟩
    exact (b5J D (hU.inter q.open_baseSet)
      ((hV i).mono Set.inter_subset_left) ((hG j).mono Set.inter_subset_left)
      ((avC v).mono Set.inter_subset_right)).contMDiffAt
        ((hU.inter q.open_baseSet).mem_nhds hyq)
  let K (i j : Fin 3) := fun y ↦ D.connection A y (B i j y)
  have hK (i j : Fin 3) (_hij : i ≠ j) : Qe (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (K i j)) U := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply cAo g (K i j)
    intro v
    let q := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) y
    have hyq : y ∈ U ∩ q.baseSet := ⟨hy, FiberBundle.mem_baseSet_trivializationAt' y⟩
    exact (b5J D (hU.inter q.open_baseSet)
      ((hB i j).mono Set.inter_subset_left) (hA.mono Set.inter_subset_left)
      ((avC v).mono Set.inter_subset_right)).contMDiffAt
        ((hU.inter q.open_baseSet).mem_nhds hyq)
  let L (i j : Fin 3) := fun y ↦ D.connection (V j) y (V i y)
  have hL (i j : Fin 3) (_hij : i ≠ j) : Qe (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (L i j)) U := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply cAo g (L i j)
    intro v
    let q := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) y
    have hyq : y ∈ U ∩ q.baseSet := ⟨hy, FiberBundle.mem_baseSet_trivializationAt' y⟩
    exact (b5J D (hU.inter q.open_baseSet)
      ((hV i).mono Set.inter_subset_left) ((hV j).mono Set.inter_subset_left)
      ((avC v).mono Set.inter_subset_right)).contMDiffAt
        ((hU.inter q.open_baseSet).mem_nhds hyq)
  let C (i j : Fin 3) := D.abO (V i) (V j) A
  have hC (i j : Fin 3) : Qe (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (C i j)) U :=
    jy0 D hU (hV i) (hV j) hA
  have aBz {P Q : (y : M) → Qb (𝓡 n) y}
      (hP : Qp (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% P) x)
      (hQ : Qp (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Q) x) :
      D.connection (P - Q) x = D.connection P x - D.connection Q x := by
    have hn : D.connection (-Q) x = -D.connection Q x := by
      simpa only [neg_one_smul] using
        D.connection.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) hQ
    have ha := D.connection.isCovariantDerivativeOnUniv.add hP
      (mdifferentiableAt_neg_section hQ)
    rw [hn] at ha
    simpa only [sub_eq_add_neg] using ha
  have hDC (i j k : Fin 3) (hjk : j ≠ k) :
      D.connection (C j k) x (V i x) =
        D.connection (H j k) x (V i x) - D.connection (H k j) x (V i x) -
          D.connection (K j k) x (V i x) := by
    have h1 := ((hH j k hjk x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have h2 := ((hH k j hjk.symm x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have h3 := ((hK j k hjk x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    change D.connection ((H j k - H k j) - K j k) x (V i x) = _
    rw [aBz (mdifferentiableAt_sub_section h1 h2) h3, aBz h1 h2]
    rfl
  have dQK (i : Fin 3) := (hV i x hx).contMDiffAt (hU.mem_nhds hx)
  have hmin : (minSmoothness ℝ 2 : ℕ∞ω) ≤ ∞ := by
    simpa [minSmoothness_eq_infty] using
      (minSmoothness_monotone (𝕜 := ℝ)
        (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)))
  have cHw : VectorField.mlieBracket (𝓡 n) (B 0 1) (V 2) x +
      VectorField.mlieBracket (𝓡 n) (B 1 2) (V 0) x +
      VectorField.mlieBracket (𝓡 n) (B 2 0) (V 1) x = 0 := by
    have hJ := VectorField.leibniz_identity_mlieBracket_apply
      ((dQK 0).of_le hmin) ((dQK 1).of_le hmin) ((dQK 2).of_le hmin)
    rw [VectorField.mlieBracket_swap (V := V 0) (W := V 2)] at hJ
    have hn : VectorField.mlieBracket (𝓡 n) (V 1)
        (-VectorField.mlieBracket (𝓡 n) (V 2) (V 0)) x =
        -VectorField.mlieBracket (𝓡 n) (V 1) (B 2 0) x := by
      simpa only [neg_one_smul] using
        VectorField.mlieBracket_const_smul_right (V := V 1) (c := (-1 : ℝ))
          (((hB 2 0 x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    rw [hn] at hJ
    rw [VectorField.mlieBracket_swap_apply (V := B 1 2) (W := V 0),
      VectorField.mlieBracket_swap_apply (V := B 2 0) (W := V 1)]
    change VectorField.mlieBracket (𝓡 n) (V 0) (B 1 2) x =
      VectorField.mlieBracket (𝓡 n) (B 0 1) (V 2) x -
        VectorField.mlieBracket (𝓡 n) (V 1) (B 2 0) x at hJ
    rw [hJ]
    abel
  have hOp :
      (D.connection (C 1 2) x (V 0 x) - D.abO (V 1) (V 2) (G 0) x) +
      (D.connection (C 2 0) x (V 1 x) - D.abO (V 2) (V 0) (G 1) x) +
      (D.connection (C 0 1) x (V 2 x) - D.abO (V 0) (V 1) (G 2) x) =
        D.abO (B 0 1) (V 2) A x +
          D.abO (B 1 2) (V 0) A x +
          D.abO (B 2 0) (V 1) A x := by
    calc
      _ = (D.abO (B 0 1) (V 2) A x +
          D.abO (B 1 2) (V 0) A x +
          D.abO (B 2 0) (V 1) A x) +
          D.connection A x (VectorField.mlieBracket (𝓡 n) (B 0 1) (V 2) x +
            VectorField.mlieBracket (𝓡 n) (B 1 2) (V 0) x +
            VectorField.mlieBracket (𝓡 n) (B 2 0) (V 1) x) := by
        rw [hDC 0 1 2 (by decide), hDC 1 2 0 (by decide), hDC 2 0 1 (by decide)]
        simp only [aO.abO, H, G, K, B, map_add]
        abel
      _ = _ := by rw [cHw, map_zero, add_zero]
  have hT (i j : Fin 3) : Set.EqOn (L i j - L j i) (B i j) U := by
    intro y hy
    exact c0x D
      (((hV i y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
      (((hV j y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
  have aJ4 (i j k : Fin 3) (hij : i ≠ j) :
      D.abO (L i j) (V k) A x - D.abO (L j i) (V k) A x =
        D.abO (B i j) (V k) A x := by
    have hn : D.abO (-(L j i)) (V k) A x =
        -D.abO (L j i) (V k) A x := by
      simpa only [Pi.smul_def', Pi.neg_def, neg_one_smul] using dMv D hU
        (f := fun _ ↦ (-1 : ℝ)) contMDiffOn_const
        (hL j i hij.symm) (hV k) hA hx
    have ha := d29 D hU (hL i j hij)
      (hL j i hij.symm).neg_section (hV k) hA hx
    rw [hn] at ha
    have he := lh1 D hU
      ((hL i j hij).sub_section (hL j i hij.symm)) (hV k) hA
      (hB i j) (hV k) hA (hT i j) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hx
    simpa only [sub_eq_add_neg] using ha.symm.trans he
  have fHN :
      (D.abO (L 0 1) (V 2) A x + D.abO (V 1) (L 0 2) A x) +
      (D.abO (L 1 2) (V 0) A x + D.abO (V 2) (L 1 0) A x) +
      (D.abO (L 2 0) (V 1) A x + D.abO (V 0) (L 2 1) A x) =
        D.abO (B 0 1) (V 2) A x +
          D.abO (B 1 2) (V 0) A x +
          D.abO (B 2 0) (V 1) A x := by
    rw [bLa D (L 0 2) (V 1) A x,
      bLa D (L 1 0) (V 2) A x,
      bLa D (L 2 1) (V 0) A x,
      ← aJ4 0 1 2 (by decide), ← aJ4 1 2 0 (by decide), ← aJ4 2 0 1 (by decide)]
    abel
  let Q (i j k : Fin 3) := D.connection (C j k) x (V i x) -
    D.abO (L i j) (V k) A x - D.abO (V j) (L i k) A x -
    D.abO (V j) (V k) (G i) x
  have hQ : Q 0 1 2 + Q 1 2 0 + Q 2 0 1 = 0 := by
    calc
      _ = ((D.connection (C 1 2) x (V 0 x) - D.abO (V 1) (V 2) (G 0) x) +
          (D.connection (C 2 0) x (V 1 x) - D.abO (V 2) (V 0) (G 1) x) +
          (D.connection (C 0 1) x (V 2 x) - D.abO (V 0) (V 1) (G 2) x)) -
          ((D.abO (L 0 1) (V 2) A x + D.abO (V 1) (L 0 2) A x) +
          (D.abO (L 1 2) (V 0) A x + D.abO (V 2) (L 1 0) A x) +
          (D.abO (L 2 0) (V 1) A x + D.abO (V 0) (L 2 1) A x)) := by
        dsimp only [Q]
        abel
      _ = 0 := by rw [hOp, fHN, sub_self]
  have hR {X Y Z : (y : M) → Qb (𝓡 n) y}
      (hX : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
      (hY : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
      (hZ : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
      {y : M} (hy : y ∈ U) (w : Qb (𝓡 n) y) :
      D.jW y (X y) (Y y) w (Z y) =
        g.inner y (D.abO X Y Z y) w := by
    rw [aO.jW, ← bOc D hU hX hY hZ hy]
  have cZr (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) :
      D.j7 D.wX x
        ![V i x, V j x, V k x, W x, A x] = g.inner x (Q i j k) (W x) := by
    let Z : Fin 5 → (y : M) → Qb (𝓡 n) y := ![V i, V j, V k, W, A]
    have hZ (l : Fin 5) : Qe (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (Z l)) U := by
      fin_cases l
      · exact hV i
      · exact hV j
      · exact hV k
      · exact hW
      · exact hA
    have he := bWh D
      (isSmoothCovariantTensor_riemannEvaluation D) hU hZ hx
    have daN : (fun l ↦ Z l x) = ![V i x, V j x, V k x, W x, A x] := by
      funext l
      fin_cases l <;> rfl
    rw [daN] at he
    rw [← he]
    have hE : (fun y ↦ D.jW y (V j y) (V k y) (W y) (A y)) =ᶠ[𝓝 x]
        (fun y ↦ g.inner y (C j k y) (W y)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hR (hV j) (hV k) hA hy (W y)
    have hDE := hE.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ))
    simp only [aHm, Fin.sum_univ_succ]
    change mvfderiv (𝓡 n)
        (fun y ↦ D.jW y (V j y) (V k y) (W y) (A y)) x (V i x) -
      (D.jW x (L i j x) (V k x) (W x) (A x) +
        (D.jW x (V j x) (L i k x) (W x) (A x) +
          (D.jW x (V j x) (V k x) (D.connection W x (V i x)) (A x) +
            (D.jW x (V j x) (V k x) (W x) (G i x) + 0)))) = _
    simp only [mvfderiv]
    erw [hDE]
    erw [bFF D (V i)
      (((hC j k x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hW x hx).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp))]
    rw [hR (hL i j hij) (hV k) hA hx (W x), hR (hV j) (hL i k hik) hA hx (W x),
      hR (hV j) (hV k) hA hx (D.connection W x (V i x)),
      hR (hV j) (hV k) (hG i) hx (W x)]
    simp only [Q, C, map_sub, sub_apply]
    ring
  have hFinal :
      D.j7 D.wX x ![V 0 x, V 1 x, V 2 x, W x, A x] +
      D.j7 D.wX x ![V 1 x, V 2 x, V 0 x, W x, A x] +
      D.j7 D.wX x ![V 2 x, V 0 x, V 1 x, W x, A x] = 0 := by
    rw [cZr 0 1 2 (by decide) (by decide), cZr 1 2 0 (by decide) (by decide),
      cZr 2 0 1 (by decide) (by decide)]
    simpa only [map_add, add_apply, map_zero, zero_apply] using
      congrArg (fun v ↦ g.inner x v (W x)) hQ
  simpa [V, W, A] using hFinal
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem uUX
    (D : aO g) {ι : Type} [Finite ι]
    (x : M) (v : ι → Qb (𝓡 n) x) :
    ∃ (U : Set M) (X : ι → (y : M) → Qb (𝓡 n) y),
      IsOpen U ∧ x ∈ U ∧
      (∀ i, Qe (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (X i)) U) ∧
      (∀ i, X i x = v i) ∧ ∀ i, D.connection (X i) x = 0 := by
  classical
  choose U X hU hx hX hval hzero using fun i ↦
    gww D x (v i)
  refine ⟨⋂ i, U i, X, isOpen_iInter_of_finite hU, mem_iInter.mpr hx, ?_, hval, hzero⟩
  intro i
  exact (hX i).mono (iInter_subset U i)
set_option backward.isDefEq.respectTransparency false in
private theorem fMu (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    {U : Set M} (hU : IsOpen U)
    {V : Fin (k + 1) → (y : M) → Qb (𝓡 n) y}
    (hV : ∀ i, Qe (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (V i)) U)
    {x : M} (hx : x ∈ U) :
    mvfderiv (𝓡 n) (fun y ↦ T y (fun i ↦ V i.succ y)) x (V 0 x) =
      D.j7 T x (fun i ↦ V i x) +
        ∑ i, T x (Function.update (fun j ↦ V j.succ x) i
          (D.connection (V i.succ) x (V 0 x))) := by
  have h := bWh D hT hU hV hx
  exact sub_eq_iff_eq_add.mp h
set_option backward.isDefEq.respectTransparency false in
private theorem uUY (D : aO g)
    {U : Set M} (hU : IsOpen U)
    {V : Fin 5 → (y : M) → Qb (𝓡 n) y}
    (hV : ∀ i, Qe (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (V i)) U)
    {x : M} (hx : x ∈ U)
    (hzero : ∀ i : Fin 4, D.connection (V i.succ) x (V 0 x) = 0) :
    g.inner x
        (D.connection (D.abO (V 1) (V 2) (V 4)) x (V 0 x))
        (V 3 x) =
      D.j7 D.wX x (fun i ↦ V i x) := by
  classical
  have hRm := isSmoothCovariantTensor_riemannEvaluation D
  have h := fMu D hRm hU hV hx
  obtain ⟨L, hL⟩ := hRm.1 x
  have bn1 (i : Fin 4) : D.wX x
      (Function.update (fun j ↦ V j.succ x) i
        (D.connection (V i.succ) x (V 0 x))) = 0 := by
    rw [hzero, hL, L.map_update_zero]
  simp only [bn1, Finset.sum_const_zero, add_zero] at h
  have he : (fun y ↦ D.wX y (fun i ↦ V i.succ y)) =ᶠ[𝓝 x]
      (fun y ↦ g.inner y (D.abO (V 1) (V 2) (V 4) y) (V 3 y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [bOc D hU (hV 1) (hV 2) (hV 4) hy]
    rfl
  have hC := jy0 D hU (hV 1) (hV 2) (hV 4)
  have d7 := bFF D (V 0)
    (hC.contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp))
    ((hV 3).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp))
  have hz : D.connection (V 3) x (V 0 x) = 0 := hzero 2
  simp only [hz, map_zero, add_zero] at d7
  have hder : mvfderiv (𝓡 n)
      (fun y ↦ D.wX y (fun i ↦ V i.succ y)) x =
      mvfderiv (𝓡 n)
        (fun y ↦ g.inner y (D.abO (V 1) (V 2) (V 4) y) (V 3 y)) x :=
    he.mfderiv_eq
  rw [hder, d7] at h
  exact h
set_option backward.isDefEq.respectTransparency false in
private theorem uUZ {k : ℕ}
    (s : Finset (Fin k)) {f : Fin k → M → ℝ} {x : M}
    (hf : ∀ i ∈ s, Qp (𝓡 n) 𝓘(ℝ, ℝ) (f i) x)
    (c : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y ↦ ∑ i ∈ s, f i y) x c =
      ∑ i ∈ s, mvfderiv (𝓡 n) (f i) x c := by
  have h := (HasMFDerivAt.sum (fun i hi ↦ (hf i hi).hasMFDerivAt)).mfderiv
  have he : (∑ i ∈ s, f i) = (fun y ↦ ∑ i ∈ s, f i y) := by
    funext y
    simp only [Finset.sum_fn]
  rw [he] at h
  simpa [mvfderiv, NormedSpace.fromTangentSpace, Finset.sum_fn] using!
    congrArg (fun L : Qb (𝓡 n) x →L[ℝ] ℝ ↦ L c) h
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem uUG (D : aO g)
    {k : ℕ} {T : r6 n M k}
    (hT : vX T) (x : M)
    (c a d : Qb (𝓡 n) x)
    (v : Fin k → Qb (𝓡 n) x) :
    let b := g.orthonormalBasis x
    D.aaC T 3 x
        (Fin.cons c (Fin.cons a (Fin.cons d v))) -
      D.aaC T 3 x
        (Fin.cons c (Fin.cons d (Fin.cons a v))) =
      -(∑ r, ∑ q,
        (D.j7 D.wX x
            ![c, a, d, b q, v r] * T x (Function.update v r (b q)) +
          D.jW x a d (b q) (v r) *
            D.j7 T x
              (Fin.cons c (Function.update v r (b q))))) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  obtain ⟨U, W, hU, hx, hW, hWx, hDW⟩ := uUX D x
    (Sum.elim (Fin.cons c (Fin.cons a (Fin.cons d v))) b)
  let X := W (Sum.inl 0)
  let A := W (Sum.inl 1)
  let B := W (Sum.inl 2)
  let V := fun r : Fin k ↦ W (Sum.inl r.succ.succ.succ)
  let E := fun q : Fin (Module.finrank ℝ (Qb (𝓡 n) x)) ↦ W (Sum.inr q)
  let Smooth (Z : (y : M) → Qb (𝓡 n) y) :=
    Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U
  have hX : Smooth X := hW (Sum.inl 0)
  have hA : Smooth A := hW (Sum.inl 1)
  have hB : Smooth B := hW (Sum.inl 2)
  have hV (r : Fin k) : Smooth (V r) := hW (Sum.inl r.succ.succ.succ)
  have hE (q : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) : Smooth (E q) :=
    hW (Sum.inr q)
  have hXx : X x = c := hWx (Sum.inl 0)
  have hAx : A x = a := hWx (Sum.inl 1)
  have hBx : B x = d := hWx (Sum.inl 2)
  have hVx (r : Fin k) : V r x = v r := hWx (Sum.inl r.succ.succ.succ)
  have hEx (q : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) : E q x = b q :=
    hWx (Sum.inr q)
  have hDA : D.connection A x = 0 := hDW (Sum.inl 1)
  have hDB : D.connection B x = 0 := hDW (Sum.inl 2)
  have hDV (r : Fin k) : D.connection (V r) x = 0 := hDW (Sum.inl r.succ.succ.succ)
  have hDE (q : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      D.connection (E q) x = 0 := hDW (Sum.inr q)
  have c0z {l : ℕ} {P : (y : M) → Qb (𝓡 n) y}
      {Z : Fin l → (y : M) → Qb (𝓡 n) y}
      (hP : Smooth P) (hZ : ∀ i, Smooth (Z i)) :
      ∀ i, Smooth ((Fin.cons P Z : Fin (l + 1) →
        (y : M) → Qb (𝓡 n) y) i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hP
    | succ i => exact hZ i
  have b0Y {l : ℕ} (P : (y : M) → Qb (𝓡 n) y)
      (Z : Fin l → (y : M) → Qb (𝓡 n) y) (y : M) :
      (fun i ↦ (Fin.cons P Z : Fin (l + 1) →
        (z : M) → Qb (𝓡 n) z) i y) =
        Fin.cons (P y) (fun i ↦ Z i y) := by
    funext i
    cases i using Fin.cases <;> rfl
  have ffL (Z : Fin k → (y : M) → Qb (𝓡 n) y)
      (r : Fin k) (P : (y : M) → Qb (𝓡 n) y) (y : M) :
      (fun i ↦ Function.update Z r P i y) =
        Function.update (fun i ↦ Z i y) r (P y) := by
    funext i
    by_cases hi : i = r <;> simp [Function.update, hi]
  have car {l : ℕ} {S : r6 n M l}
      (hS : vX S)
      {Z : Fin l → (y : M) → Qb (𝓡 n) y}
      (hZ : ∀ i, Smooth (Z i)) :
      mvfderiv (𝓡 n) (fun y ↦ S y (fun i ↦ Z i y)) x c =
        D.j7 S x (Fin.cons c (fun i ↦ Z i x)) +
          ∑ i, S x (Function.update (fun j ↦ Z j x) i
            (D.connection (Z i) x c)) := by
    simpa only [Fin.cons_zero, Fin.cons_succ, b0Y, hXx] using
      fMu D hS hU (c0z hX hZ) hx
  have oKp {l : ℕ} {S : r6 n M l}
      (hS : vX S)
      {Z : Fin l → (y : M) → Qb (𝓡 n) y}
      (hZ : ∀ i, Smooth (Z i)) (hDZ : ∀ i, D.connection (Z i) x = 0) :
      mvfderiv (𝓡 n) (fun y ↦ S y (fun i ↦ Z i y)) x c =
        D.j7 S x (Fin.cons c (fun i ↦ Z i x)) := by
    have he := car hS hZ
    obtain ⟨L, hL⟩ := hS.1 x
    have hz (i : Fin l) : S x (Function.update (fun j ↦ Z j x) i
        (D.connection (Z i) x c)) = 0 := by
      rw [hDZ, zero_apply, hL, L.map_update_zero]
    simpa only [hz, Finset.sum_const_zero, add_zero] using he
  let K := D.j7 T
  let K2 := D.j7 K
  have hK : vX K := aBA D hT
  have hK2 : vX K2 := aBA D hK
  let C := fun r : Fin k ↦ D.abO A B (V r)
  have hC (r : Fin k) : Smooth (C r) :=
    jy0 D hU hA hB (hV r)
  have hCx (r : Fin k) : C r x = D.curvature x a d (v r) := by
    simpa only [C, hAx, hBx, hVx] using
      bOc D hU hA hB (hV r) hx
  have lic (r : Fin k) (q : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      g.inner x (C r x) (b q) = D.jW x a d (b q) (v r) := by
    rw [hCx]
    rfl
  have uU0 (r : Fin k) (q : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      g.inner x (D.connection (C r) x c) (b q) =
        D.j7 D.wX x ![c, a, d, b q, v r] := by
    let Z : Fin 5 → (y : M) → Qb (𝓡 n) y := ![X, A, B, E q, V r]
    have hZ (i : Fin 5) : Smooth (Z i) := by
      fin_cases i
      · exact hX
      · exact hA
      · exact hB
      · exact hE q
      · exact hV r
    have hz (i : Fin 4) : D.connection (Z i.succ) x (Z 0 x) = 0 := by
      fin_cases i
      · change D.connection A x (X x) = 0
        rw [hDA, zero_apply]
      · change D.connection B x (X x) = 0
        rw [hDB, zero_apply]
      · change D.connection (E q) x (X x) = 0
        rw [hDE, zero_apply]
      · change D.connection (V r) x (X x) = 0
        rw [hDV, zero_apply]
    have he := uUY D hU hZ hx hz
    have hp : (fun i ↦ Z i x) = ![c, a, d, b q, v r] := by
      funext i
      fin_cases i
      · exact hXx
      · exact hAx
      · exact hBx
      · exact hEx q
      · exact hVx r
    rw [hp] at he
    change g.inner x (D.connection (C r) x (X x)) (E q x) = _ at he
    simpa only [hXx, hEx] using he
  have caO {l : ℕ}
      (L : MultilinearMap ℝ (fun _ : Fin l ↦ Qb (𝓡 n) x) ℝ)
      (w : Fin l → Qb (𝓡 n) x) (r : Fin l)
      (z : Qb (𝓡 n) x) :
      L (Function.update w r z) =
        ∑ q, g.inner x z (b q) * L (Function.update w r (b q)) := by
    have hb : (∑ q, g.inner x z (b q) • b q) = z := by
      change (∑ q, inner ℝ z (b q) • b q) = z
      simpa only [real_inner_comm] using b.sum_repr' z
    conv_lhs => rw [← hb]
    simp only [L.map_update_sum, L.map_update_smul, smul_eq_mul]
  let Z := fun r : Fin k ↦ Function.update V r (C r)
  have hZ (r i : Fin k) : Smooth (Z r i) := by
    by_cases hi : i = r
    · subst i
      simpa only [Z, Function.update_self] using hC r
    · simpa only [Z, Function.update_of_ne hi] using hV i
  have hTd (r : Fin k) : Qp (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y ↦ T y (fun i ↦ Z r i y)) x :=
    ((hT.2 U hU _ (hZ r)).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have uU1 (r : Fin k) :
      mvfderiv (𝓡 n) (fun y ↦ T y (fun i ↦ Z r i y)) x c =
        ∑ q,
          (D.j7 D.wX x ![c, a, d, b q, v r] *
              T x (Function.update v r (b q)) +
            D.jW x a d (b q) (v r) *
              K x (Fin.cons c (Function.update v r (b q)))) := by
    have he := car hT (hZ r)
    have hp : (fun i ↦ Z r i x) = Function.update v r (C r x) := by
      simp only [Z, ffL, hVx]
    rw [hp] at he
    obtain ⟨L, hL⟩ := hT.1 x
    have bn1 (i : Fin k) :
        T x (Function.update (Function.update v r (C r x)) i
          (D.connection (Z r i) x c)) =
        if i = r then T x (Function.update v r (D.connection (C r) x c)) else 0 := by
      by_cases hi : i = r
      · subst i
        simp only [Z, Function.update_self, Function.update_idem, if_true]
      · simp only [Z, Function.update_of_ne hi, hDV, zero_apply, hL,
          L.map_update_zero, if_neg hi]
    simp only [bn1, Finset.sum_ite_eq', Finset.mem_univ, if_true] at he
    obtain ⟨LK, hLK⟩ := hK.1 x
    have fO : K x (Fin.cons c (Function.update v r (C r x))) =
        ∑ q, D.jW x a d (b q) (v r) *
          K x (Fin.cons c (Function.update v r (b q))) := by
      simpa only [hLK, Fin.cons_update, lic] using
        caO LK (Fin.cons c v) r.succ (C r x)
    have kJ : T x (Function.update v r (D.connection (C r) x c)) =
        ∑ q, D.j7 D.wX x ![c, a, d, b q, v r] *
          T x (Function.update v r (b q)) := by
      simpa only [hL, uU0] using caO L v r (D.connection (C r) x c)
    change _ = K x _ + _ at he
    rw [fO, kJ, ← Finset.sum_add_distrib] at he
    rw [he]
    apply Finset.sum_congr rfl
    intro q _
    ring
  let S1 : Fin (k + 2) → (y : M) → Qb (𝓡 n) y := Fin.cons A (Fin.cons B V)
  let S2 : Fin (k + 2) → (y : M) → Qb (𝓡 n) y := Fin.cons B (Fin.cons A V)
  have hS1 : ∀ i, Smooth (S1 i) := c0z hA (c0z hB hV)
  have hS2 : ∀ i, Smooth (S2 i) := c0z hB (c0z hA hV)
  have uU2 (i : Fin (k + 2)) : D.connection (S1 i) x = 0 := by
    cases i using Fin.cases with
    | zero => exact hDA
    | succ i =>
      cases i using Fin.cases with
      | zero => exact hDB
      | succ i => exact hDV i
  have uU3 (i : Fin (k + 2)) : D.connection (S2 i) x = 0 := by
    cases i using Fin.cases with
    | zero => exact hDB
    | succ i =>
      cases i using Fin.cases with
      | zero => exact hDA
      | succ i => exact hDV i
  let f1 := fun y ↦ K2 y (fun i ↦ S1 i y)
  let f2 := fun y ↦ K2 y (fun i ↦ S2 i y)
  have hf1 : Qp (𝓡 n) 𝓘(ℝ, ℝ) f1 x :=
    ((hK2.2 U hU _ hS1).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hf2 : Qp (𝓡 n) 𝓘(ℝ, ℝ) f2 x :=
    ((hK2.2 U hU _ hS2).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have uU4 : mvfderiv (𝓡 n) f1 x c =
      D.aaC T 3 x
        (Fin.cons c (Fin.cons a (Fin.cons d v))) := by
    simpa only [f1, S1, b0Y, hAx, hBx, hVx,
      aO.aaC, K2, K] using oKp hK2 hS1 uU2
  have uU5 : mvfderiv (𝓡 n) f2 x c =
      D.aaC T 3 x
        (Fin.cons c (Fin.cons d (Fin.cons a v))) := by
    simpa only [f2, S2, b0Y, hAx, hBx, hVx,
      aO.aaC, K2, K] using oKp hK2 hS2 uU3
  have acP : (f1 - f2) =ᶠ[𝓝 x]
      (fun y ↦ -(∑ r, T y (fun i ↦ Z r i y))) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hc (r : Fin k) : C r y = D.curvature y (A y) (B y) (V r y) :=
      bOc D hU hA hB (hV r) hy
    simpa only [Pi.sub_apply, f1, f2, S1, S2, b0Y, Z, ffL, hc,
      aO.aaC, K2, K] using
      d40 D hT y (A y) (B y) (fun r ↦ V r y)
  have hder : mvfderiv (𝓡 n) (f1 - f2) x =
      mvfderiv (𝓡 n) (fun y ↦ -(∑ r, T y (fun i ↦ Z r i y))) x := acP.mfderiv_eq
  have hsum := uUZ Finset.univ (fun r _ ↦ hTd r) c
  have he := congrArg (fun L : Qb (𝓡 n) x →L[ℝ] ℝ ↦ L c) hder
  rw [mvfderiv_sub hf1 hf2, sub_apply, uU4, uU5] at he
  simp only [mvfderiv_fun_neg, neg_apply, hsum, uU1] at he
  exact he
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
theorem iby (D : aO g)
    {U : Set M} (hU : IsOpen U) {X Y : (x : M) → Qb (𝓡 n) x}
    (hX : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) U)
    (hY : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) U) :
    Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ D.e4 y (X y) (Y y)) U := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have bqm := isSmoothCovariantTensor_riemannEvaluation D
  choose T hT using bqm.1
  let R := fun y a b ↦ D.jW y (X y) a (Y y) b
  have hRT (y : M) (a b : Qb (𝓡 n) y) :
      R y a b = T y ![X y, a, Y y, b] := hT y ![X y, a, Y y, b]
  have oJZ {y : M} (a b c d z : Qb (𝓡 n) y) :
      Function.update ![a, b, c, d] 1 z = ![a, z, c, d] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have oJ0 {y : M} (a b c d z : Qb (𝓡 n) y) :
      Function.update ![a, b, c, d] 3 z = ![a, b, c, z] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have hRa (y : M) (a b z : Qb (𝓡 n) y) :
      R y (a + b) z = R y a z + R y b z := by
    simp only [hRT]
    simpa only [oJZ] using (T y).map_update_add ![X y, a, Y y, z] 1 a b
  have hRb (y : M) (a b z : Qb (𝓡 n) y) :
      R y z (a + b) = R y z a + R y z b := by
    simp only [hRT]
    simpa only [oJ0] using (T y).map_update_add ![X y, z, Y y, a] 3 a b
  have lh2 (y : M) (c : ℝ) (a b : Qb (𝓡 n) y) :
      R y (c • a) b = c • R y a b := by
    simp only [hRT]
    simpa only [oJZ] using (T y).map_update_smul ![X y, a, Y y, b] 1 c a
  have uUv (y : M) (c : ℝ) (a b : Qb (𝓡 n) y) :
      R y a (c • b) = c • R y a b := by
    simp only [hRT]
    simpa only [oJ0] using (T y).map_update_smul ![X y, a, Y y, b] 3 c b
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  let E := Qa ℝ (Fin n)
  let t := trivializationAt E (Qb (𝓡 n) : M → Type _) x
  let O := U ∩ t.baseSet
  have hO : IsOpen O := hU.inter t.open_baseSet
  have hxT : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have xQ : x ∈ O := ⟨hx, hxT⟩
  let S := fun y ↦ t.symmL ℝ y
  have b5K (v : E) {y : M} (hy : y ∈ t.baseSet) :
      FiberBundle.extend E (S x v) y = S y v := by
    change t.symm y (t ⟨x, t.symmL ℝ x v⟩).2 = t.symmL ℝ y v
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) t hxT,
      t.continuousLinearMapAt_symmL hxT, t.symmL_apply hy]
  have hS (v : E) :
      Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (fun y ↦ S y v)) t.baseSet := by
    apply (avC (S x v)).congr
    intro y hy
    exact congrArg (Bundle.TotalSpace.mk y) (b5K v hy).symm
  let B : M → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
    (g.inner y).bilinearComp (S y) (S y)
  let C : M → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ LinearMap.toContinuousLinearMap
          { toFun := fun w ↦ R y (S y v) (S y w)
            map_add' := by intro a b; rw [map_add, hRb]
            map_smul' := by intro c a; rw [map_smul, uUv]; rfl }
        map_add' := by
          intro a b
          ext w
          change R y (S y (a + b)) (S y w) = R y (S y a) (S y w) + R y (S y b) (S y w)
          rw [map_add, hRa]
        map_smul' := by
          intro c a
          ext w
          change R y (S y (c • a)) (S y w) = c • R y (S y a) (S y w)
          rw [map_smul, lh2] }
  have hB : Qm (𝓡 n) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B x := by
    apply bkb
    intro v
    apply bkb
    intro w
    exact ((hS v).inner_bundle (hS w)).contMDiffAt (t.open_baseSet.mem_nhds hxT)
  have hC : Qm (𝓡 n) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ C x := by
    apply bkb
    intro v
    apply bkb
    intro w
    let V : Fin 4 → (y : M) → Qb (𝓡 n) y :=
      ![X, fun y ↦ S y v, Y, fun y ↦ S y w]
    have hV (i : Fin 4) :
        Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (V i)) O := by
      fin_cases i
      · exact hX.mono Set.inter_subset_left
      · exact (hS v).mono Set.inter_subset_right
      · exact hY.mono Set.inter_subset_left
      · exact (hS w).mono Set.inter_subset_right
    exact (bqm.2 O hO V hV).contMDiffAt (hO.mem_nhds xQ)
  let Q := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  let A : M → E →L[ℝ] E := fun y ↦ Q.toContinuousLinearMap.comp (B y)
  let H : M → E →L[ℝ] E := fun y ↦ Q.toContinuousLinearMap.comp (C y)
  have hA : Qm (𝓡 n) 𝓘(ℝ, E →L[ℝ] E) ∞ A x :=
    contMDiffAt_const.clm_comp hB
  have hH : Qm (𝓡 n) 𝓘(ℝ, E →L[ℝ] E) ∞ H x :=
    contMDiffAt_const.clm_comp hC
  have hInv {y : M} (hy : y ∈ t.baseSet) : (A y).IsInvertible := by
    have hz (v : E) (hv : A y v = 0) : v = 0 := by
      have hBv : B y v = 0 := Q.injective (by simpa [A] using hv)
      have hi : g.inner y (S y v) (S y v) = 0 := by
        simpa [B] using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hBv
      have hSv : S y v = 0 := by
        by_contra hne
        exact (ne_of_gt (g.pos y _ hne)) hi
      have hv' := congrArg (t.continuousLinearMapAt ℝ y) hSv
      simpa only [S, t.continuousLinearMapAt_symmL hy, map_zero] using hv'
    have hinj : Function.Injective (A y) := by
      intro v w h
      apply sub_eq_zero.mp
      apply hz
      rw [map_sub, h, sub_self]
    have hsurj : Function.Surjective (A y) := (LinearMap.injective_iff_surjective).mp hinj
    exact ⟨(LinearEquiv.ofBijective (A y).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
      by ext v; rfl⟩
  let L := fun y ↦ (A y).inverse.comp (H y)
  have hL : Qm (𝓡 n) 𝓘(ℝ, E →L[ℝ] E) ∞ L x :=
    ((hInv hxT).contDiffAt_map_inverse.contMDiffAt.comp x hA).clm_comp hH
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let tr := fun y ↦ ∑ i, b.repr (L y (b i)) i
  have htr : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ tr x := by
    apply ContMDiffAt.sum
    intro i _
    exact (b.coord i).toContinuousLinearMap.contMDiffAt.comp x
      (hL.clm_apply contMDiffAt_const)
  have er8 (y : M) : LinearMap.trace ℝ E (L y).toLinearMap = tr y := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, tr]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  have heq {y : M} (hy : y ∈ t.baseSet) : tr y = D.e4 y (X y) (Y y) := by
    let e := (t.continuousLinearEquivAt ℝ y hy).symm
    let K := e.toLinearEquiv.conj (L y).toLinearMap
    have hrec (v : E) : B y (L y v) = C y v := by
      apply Q.injective
      change A y ((A y).inverse (H y v)) = H y v
      exact (hInv hy).self_apply_inverse _
    have hK (a b : Qb (𝓡 n) y) : g.inner y (K a) b = R y a b := by
      have h := congrArg (fun f : E →L[ℝ] ℝ ↦ f (e.symm b)) (hrec (e.symm a))
      have hSe (v : E) : S y v = e v :=
        (congrFun (t.symm_continuousLinearEquivAt_eq hy) v).symm
      change g.inner y (S y (L y (e.symm a))) (S y (e.symm b)) =
        R y (S y (e.symm a)) (S y (e.symm b)) at h
      simp only [hSe, e.apply_symm_apply] at h
      exact h
    calc
      tr y = LinearMap.trace ℝ E (L y).toLinearMap := (er8 y).symm
      _ = LinearMap.trace ℝ (Qb (𝓡 n) y) K :=
        (LinearMap.trace_conj' (L y).toLinearMap e.toLinearEquiv).symm
      _ = ∑ i, inner ℝ (g.orthonormalBasis y i) (K (g.orthonormalBasis y i)) := by
        rw [LinearMap.trace_eq_matrix_trace ℝ (g.orthonormalBasis y).toBasis]
        simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        change g.inner y (g.orthonormalBasis y i) (K (g.orthonormalBasis y i)) =
          R y (g.orthonormalBasis y i) (g.orthonormalBasis y i)
        rw [g.symm, hK]
  apply htr.congr_of_eventuallyEq
  filter_upwards [hO.mem_nhds xQ] with y hy
  exact (heq hy.2).symm
set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
theorem isSmoothCovariantTensor_ricciEvaluation (D : aO g) :
    vX D.v9 := by
  constructor
  · intro x
    obtain ⟨T, hT⟩ := (isSmoothCovariantTensor_riemannEvaluation D).1 x
    have hR (a b c d : Qb (𝓡 n) x) :
        D.jW x a b c d = T ![a, b, c, d] := hT ![a, b, c, d]
    have oJ1 (a b c d z : Qb (𝓡 n) x) :
        Function.update ![a, b, c, d] 0 z = ![z, b, c, d] := by
      ext i
      fin_cases i <;> simp [Function.update]
    have oJ2 (a b c d z : Qb (𝓡 n) x) :
        Function.update ![a, b, c, d] 2 z = ![a, b, z, d] := by
      ext i
      fin_cases i <;> simp [Function.update]
    have ha1 (a a' b c d : Qb (𝓡 n) x) :
        D.jW x (a + a') b c d =
          D.jW x a b c d + D.jW x a' b c d := by
      simp only [hR]
      simpa only [oJ1] using T.map_update_add ![a, b, c, d] 0 a a'
    have ha3 (a b c c' d : Qb (𝓡 n) x) :
        D.jW x a b (c + c') d =
          D.jW x a b c d + D.jW x a b c' d := by
      simp only [hR]
      simpa only [oJ2] using T.map_update_add ![a, b, c, d] 2 c c'
    have hs1 (s : ℝ) (a b c d : Qb (𝓡 n) x) :
        D.jW x (s • a) b c d = s • D.jW x a b c d := by
      simp only [hR]
      simpa only [oJ1] using T.map_update_smul ![a, b, c, d] 0 s a
    have hs3 (s : ℝ) (a b c d : Qb (𝓡 n) x) :
        D.jW x a b (s • c) d = s • D.jW x a b c d := by
      simp only [hR]
      simpa only [oJ2] using T.map_update_smul ![a, b, c, d] 2 s c
    refine ⟨MultilinearMap.mk' (R := ℝ) (D.v9 x) ?_ ?_, fun _ ↦ rfl⟩
    · intro v i a b
      fin_cases i <;>
        simp [aO.v9, aO.e4, Function.update,
          ha1, ha3, Finset.sum_add_distrib]
    · intro v i s a
      fin_cases i <;>
        simp [aO.v9, aO.e4, Function.update,
          hs1, hs3, Finset.mul_sum]
  · intro U hU X hX
    exact iby D hU (hX 0) (hX 1)
end PoincareMT.aaH
end
section
open Set Filter Function
open scoped Topology Manifold ContDiff Bundle ENNReal BigOperators
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option synthInstance.maxHeartbeats 400000 in
theorem uXM [T2Space M] (D : aO g)
    {c : Qk M E}
    (hc : Qe (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qe 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {K : Set M} (hK : Ql K) (hKs : K ⊆ c.source) :
    Ql (c '' K) ∧
      ∃ L B : ℝ, 1 ≤ L ∧ 0 ≤ B ∧
        (∀ z ∈ c '' K, ∀ v : E,
          ‖v‖ ≤ L * Real.sqrt (aIf g c z v v)) ∧
        (∀ z ∈ c '' K, ‖axl D c z‖ ≤ B) := by
  let H := c '' K
  have hH : Ql H := hK.image_of_continuousOn (hc.continuousOn.mono hKs)
  have hHt : H ⊆ c.target := by
    rintro z ⟨y, hy, rfl⟩
    exact c.map_source (hKs hy)
  let S : Set (E × E) := H ×ˢ Metric.sphere 0 1
  have hS : Ql S := hH.prod (isCompact_sphere 0 1)
  have hG : Qi (fun p : E × E => aIf g c p.1) S :=
    (fMA g hc hi).continuousOn.comp continuousOn_fst
      (fun _ hp => hHt hp.1)
  have hf : Qi
      (fun p : E × E => Real.sqrt (aIf g c p.1 p.2 p.2)) S :=
    ((hG.clm_apply continuousOn_snd).clm_apply continuousOn_snd).sqrt
  have hpos (p : E × E) (hp : p ∈ S) :
      0 < Real.sqrt (aIf g c p.1 p.2 p.2) := by
    apply Real.sqrt_pos.2
    apply jt2 g hc hi (hHt hp.1)
    have hn : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
    intro he
    rw [he, norm_zero] at hn
    norm_num at hn
  obtain ⟨δ, hδ, cO8⟩ := hS.exists_forall_le' hf hpos
  obtain ⟨B₀, hB₀⟩ := hH.exists_bound_of_continuousOn
    («E» := E →L[ℝ] E →L[ℝ] E) (f := axl D c)
    ((d5L D hc hi).continuousOn.mono hHt)
  refine ⟨hH, max 1 (1 / δ), max 0 B₀, le_max_left _ _, le_max_left _ _, ?_, ?_⟩
  · intro z hz v
    by_cases hv : v = 0
    · simp [hv]
    let w : E := (‖v‖⁻¹ : ℝ) • v
    have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
    have hrep : ‖v‖ • w = v := by
      simp only [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
    have hδw := cO8 (z, w) ⟨hz, mem_sphere_zero_iff_norm.mpr hw⟩
    have hdiag : aIf g c z v v =
        ‖v‖ ^ 2 * aIf g c z w w := by
      calc
        _ = aIf g c z (‖v‖ • w) (‖v‖ • w) := by rw [hrep]
        _ = _ := by
          simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
          ring
    have hroot : Real.sqrt (aIf g c z v v) =
        ‖v‖ * Real.sqrt (aIf g c z w w) := by
      rw [hdiag, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have hnorm : ‖v‖ ≤ Real.sqrt (aIf g c z v v) / δ := by
      apply (le_div_iff₀ hδ).2
      rw [hroot]
      nlinarith [mul_le_mul_of_nonneg_left hδw (norm_nonneg v)]
    calc
      ‖v‖ ≤ Real.sqrt (aIf g c z v v) / δ := hnorm
      _ = (1 / δ) * Real.sqrt (aIf g c z v v) := by ring
      _ ≤ max 1 (1 / δ) * Real.sqrt (aIf g c z v v) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  · intro z hz
    exact (hB₀ z hz).trans (le_max_right _ _)
set_option maxHeartbeats 1200000 in
theorem uWl [T2Space M] (D : aO g)
    {C : Set M} (hC : Ql C) :
    ∃ (m : ℕ) (c : Fin m → Qk M E)
      (K : Fin m → Set M) (r L B : ℝ),
      0 < r ∧ r ≤ 1 ∧ 1 ≤ L ∧ 0 ≤ B ∧
      (∀ i, Qe (𝓡 n) 𝓘(ℝ, E) ∞ (c i) (c i).source) ∧
      (∀ i, Qe 𝓘(ℝ, E) (𝓡 n) ∞ (c i).symm (c i).target) ∧
      (∀ i, Ql (K i)) ∧ (∀ i, K i ⊆ (c i).source) ∧
      (∀ i, Ql ((c i) '' K i)) ∧
      (∀ y ∈ C, ∃ i, y ∈ interior (K i)) ∧
      (∀ y ∈ C, ∃ i, g.ball y r ⊆ interior (K i)) ∧
      (∀ i z, z ∈ (c i) '' K i → ∀ v : E,
        ‖v‖ ≤ L * Real.sqrt (aIf g (c i) z v v)) ∧
      (∀ i z, z ∈ (c i) '' K i → ‖axl D (c i) z‖ ≤ B) := by
  classical
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hlocal (y : C) : ∃ K : Set M,
      Ql K ∧ (y : M) ∈ interior K ∧ K ⊆ (chartAt E (y : M)).source :=
    exists_compact_subset (chartAt E (y : M)).open_source (mem_chart_source E (y : M))
  choose K₀ hK₀ k6j aw5 using hlocal
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun y : C => interior (K₀ y))
    (fun _ => isOpen_interior) (by
      intro y hy
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, k6j ⟨y, hy⟩⟩)
  let e : Fin s.card ≃ s := s.equivFin.symm
  let c : Fin s.card → Qk M E := fun i => chartAt E ((e i).1 : M)
  let K : Fin s.card → Set M := fun i => K₀ (e i).1
  have hc (i : Fin s.card) : Qe (𝓡 n) 𝓘(ℝ, E) ∞ (c i) (c i).source :=
    contMDiffOn_chart (I := 𝓡 n)
  have hi (i : Fin s.card) : Qe 𝓘(ℝ, E) (𝓡 n) ∞ (c i).symm (c i).target :=
    contMDiffOn_chart_symm (I := 𝓡 n)
  have hK (i : Fin s.card) : Ql (K i) := hK₀ (e i).1
  have hKs (i : Fin s.card) : K i ⊆ (c i).source := aw5 (e i).1
  have hcover (y : M) (hy : y ∈ C) : ∃ i, y ∈ interior (K i) := by
    obtain ⟨z, hzs, hz⟩ := mem_iUnion₂.mp (hs hy)
    refine ⟨e.symm ⟨z, hzs⟩, ?_⟩
    simpa only [K, Equiv.apply_symm_apply] using hz
  have hbound (i : Fin s.card) := uXM D (hc i) (hi i) (hK i) (hKs i)
  choose L₀ B₀ hL₀ hB₀ ib5 uXN using fun i => (hbound i).2
  let L : ℝ := 1 + ∑ i, L₀ i
  let B : ℝ := ∑ i, B₀ i
  have jr6 : 0 ≤ ∑ i, L₀ i :=
    Finset.sum_nonneg fun i _ => zero_le_one.trans (hL₀ i)
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hB₀ i
  have hLi (i : Fin s.card) : L₀ i ≤ L := by
    have h := Finset.single_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin s.card))) => zero_le_one.trans (hL₀ j))
      (Finset.mem_univ i)
    dsimp [L]
    linarith
  have hBi (i : Fin s.card) : B₀ i ≤ B :=
    Finset.single_le_sum (fun j _ => hB₀ j) (Finset.mem_univ i)
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  letI : PseudoEMetricSpace M := .ofRiemannianMetric (𝓡 n) M
  obtain ⟨η, hη, uXO⟩ := lebesgue_number_lemma_of_emetric hC
    (fun i : Fin s.card => isOpen_interior (s := K i)) (by
      intro y hy
      exact mem_iUnion.mpr (hcover y hy))
  obtain ⟨r, _, hr, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη
  have hrpos : 0 < r := ENNReal.ofReal_pos.mp hr
  have adr (y : M) (hy : y ∈ C) : ∃ i, g.ball y (min 1 r) ⊆ interior (K i) := by
    obtain ⟨i, hiη⟩ := uXO y hy
    refine ⟨i, fun z hz => hiη ?_⟩
    apply Metric.mem_eball'.2
    change g.edist y z < η
    exact hz.trans ((ENNReal.ofReal_le_ofReal (min_le_right 1 r)).trans_lt hrη)
  refine ⟨s.card, c, K, min 1 r, L, B, lt_min zero_lt_one hrpos,
    min_le_left _ _, hL, hB, hc, hi, hK, hKs, fun i => (hbound i).1,
    hcover, adr, ?_, ?_⟩
  · intro i z hz v
    exact (ib5 i z hz v).trans
      (mul_le_mul_of_nonneg_right (hLi i) (Real.sqrt_nonneg _))
  · intro i z hz
    exact (uXN i z hz).trans (hBi i)
set_option backward.isDefEq.respectTransparency false in
theorem oKN
    {c : Qk M E}
    (hc : Qe (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qe 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {γ : ℝ → M} (hγ : Qv 𝓘(ℝ, ℝ) (𝓡 n) 1 γ)
    {t : ℝ} (ht : γ t ∈ c.source) :
    deriv (c ∘ γ) t = mvfderiv (𝓡 n) c (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) ∧
      Real.sqrt (aIf g c (c (γ t))
        (deriv (c ∘ γ) t) (deriv (c ∘ γ) t)) = aPt g γ t := by
  have hcd := (hc.contMDiffAt (c.open_source.mem_nhds ht)).mdifferentiableAt (by simp)
  have hder : deriv (c ∘ γ) t =
      mvfderiv (𝓡 n) c (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv, mvfderiv]
      using! mfderiv_comp_apply t hcd (hγ.mdifferentiableAt one_ne_zero) (1 : ℝ)
  refine ⟨hder, ?_⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have aaL : ayx c (deriv (c ∘ γ) t) (γ t) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1 := by
    rw [hder]
    exact (eqM hc hi ht).inverse_apply_self _
  have d7 : aIf g c (c (γ t))
      (deriv (c ∘ γ) t) (deriv (c ∘ γ) t) =
      g.inner (γ t) (ayx c (deriv (c ∘ γ) t) (γ t))
        (ayx c (deriv (c ∘ γ) t) (γ t)) := by
    change g.inner (c.symm (c (γ t)))
      (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm (c (γ t)) (deriv (c ∘ γ) t))
      (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm (c (γ t)) (deriv (c ∘ γ) t)) = _
    rw [← bvt hc hi (c.map_source ht)]
    exact congrArg (fun y => g.inner y
      (ayx c (deriv (c ∘ γ) t) y) (ayx c (deriv (c ∘ γ) t) y))
      (c.left_inv ht)
  rw [d7, aaL]
  rfl
set_option maxHeartbeats 1200000 in
theorem uXi (D : aO g) {C : Set M} {m : ℕ}
    (c : Fin m → Qk M E) (K : Fin m → Set M)
    (hc : ∀ i, Qe (𝓡 n) 𝓘(ℝ, E) ∞ (c i) (c i).source)
    (hi : ∀ i, Qe 𝓘(ℝ, E) (𝓡 n) ∞ (c i).symm (c i).target)
    (hKs : ∀ i, K i ⊆ (c i).source)
    {r L B R : ℝ} (hr : 0 < r) (hL : 1 ≤ L) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (adr : ∀ y ∈ C, ∃ i, g.ball y r ⊆ interior (K i))
    (d7 : ∀ i z, z ∈ (c i) '' K i → ∀ v : E,
      ‖v‖ ≤ L * Real.sqrt (aIf g (c i) z v v))
    (ahj : ∀ i z, z ∈ (c i) '' K i → ‖axl D (c i) z‖ ≤ B) :
    ∃ N : ℕ, 0 < N ∧ R / (N : ℝ) < r ∧
      1 / (N : ℝ) ≤ 1 / (2 * (B * L * R) + 1) ∧
      ∀ γ : ℝ → M, Qv 𝓘(ℝ, ℝ) (𝓡 n) 1 γ →
        MapsTo γ (Icc 0 1) C → (∀ t ∈ Icc 0 1, aPt g γ t ≤ R) →
        ∃ label : Fin N → Fin m, ∀ j : Fin N,
          let a : ℝ := (j.val : ℝ) / N
          let b : ℝ := ((j.val : ℝ) + 1) / N
          MapsTo γ (Icc a b) (interior (K (label j))) ∧
          (∀ t ∈ Icc a b, ‖deriv ((c (label j)) ∘ γ) t‖ ≤ L * R) ∧
          (∀ t ∈ Icc a b,
            ‖axl D (c (label j)) (c (label j) (γ t))
              (deriv ((c (label j)) ∘ γ) t)‖ ≤ B * L * R) := by
  classical
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hR1 : 0 < R + 1 := by linarith
  have hden : 0 < 2 * (B * L * R) + 1 := by positivity
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt
    (lt_min (div_pos hr hR1) (one_div_pos.mpr hden))
  let N := k + 1
  have hN : 0 < N := Nat.succ_pos k
  have b43 : 0 < (N : ℝ) := by exact_mod_cast hN
  have bOQ : 1 / (N : ℝ) < min (r / (R + 1)) (1 / (2 * (B * L * R) + 1)) := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using hk
  have aIG : R / (N : ℝ) < r := by
    calc
      R / (N : ℝ) ≤ (R + 1) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) b43.le
      _ < r := by
        have h := (lt_div_iff₀ hR1).mp (lt_min_iff.mp bOQ).1
        simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using h
  refine ⟨N, hN, aIG, (lt_min_iff.mp bOQ).2.le, ?_⟩
  intro γ hγ hγC oM
  have ae0 (j : Fin N) : ∃ i : Fin m,
      MapsTo γ (Icc ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) (interior (K i)) := by
    let a : ℝ := (j.val : ℝ) / N
    let b : ℝ := ((j.val : ℝ) + 1) / N
    have hj : (j.val : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt j.isLt
    have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) b43.le
    have hb1 : b ≤ 1 := (div_le_one b43).2 hj
    have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) b43.le
    have hba : b - a = 1 / (N : ℝ) := by dsimp [a, b]; ring
    obtain ⟨i, uXQ⟩ := adr (γ a) (hγC ⟨ha0, hab.trans hb1⟩)
    have hint : (∫ t in a..b, aPt g γ t) ≤ R * (b - a) := by
      calc
        _ ≤ ∫ _ in a..b, R := intervalIntegral.integral_mono_on hab
          ((bR2 g hγ).intervalIntegrable a b)
          (continuous_const.intervalIntegrable a b)
          (fun t ht => oM t ⟨ha0.trans ht.1, ht.2.trans hb1⟩)
        _ = R * (b - a) := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
          ring
    have tO : g.pathELength γ a b < ENNReal.ofReal r := by
      rw [cey g hγ hab]
      apply (ENNReal.ofReal_le_ofReal hint).trans_lt
      apply (ENNReal.ofReal_lt_ofReal_iff hr).2
      simpa only [hba, mul_one_div] using aIG
    exact ⟨i, fun t ht => uXQ
      (eKs g (γ a) hab hγ.contMDiffOn rfl tO ht)⟩
  choose label agN using ae0
  refine ⟨label, ?_⟩
  intro j
  dsimp only
  have hT (t : ℝ)
      (ht : t ∈ Icc ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) :
      ‖deriv ((c (label j)) ∘ γ) t‖ ≤ L * R := by
    have lP : γ t ∈ K (label j) := interior_subset (agN j ht)
    have hsource : γ t ∈ (c (label j)).source := hKs (label j) lP
    have ht0 : 0 ≤ t := (div_nonneg (Nat.cast_nonneg _) b43.le).trans ht.1
    have hj : (j.val : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt j.isLt
    have ht1 : t ≤ 1 := ht.2.trans ((div_le_one b43).2 hj)
    calc
      _ ≤ L * Real.sqrt (aIf g (c (label j)) (c (label j) (γ t))
          (deriv ((c (label j)) ∘ γ) t) (deriv ((c (label j)) ∘ γ) t)) :=
        d7 (label j) _ (mem_image_of_mem _ lP) _
      _ = L * aPt g γ t := by
        rw [(oKN (hc (label j)) (hi (label j)) hγ hsource).2]
      _ ≤ L * R := mul_le_mul_of_nonneg_left (oM t ⟨ht0, ht1⟩) hL0
  refine ⟨agN j, hT, ?_⟩
  intro t ht
  have lP : γ t ∈ K (label j) := interior_subset (agN j ht)
  calc
    _ ≤ ‖axl D (c (label j)) (c (label j) (γ t))‖ *
        ‖deriv ((c (label j)) ∘ γ) t‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ B * ‖deriv ((c (label j)) ∘ γ) t‖ :=
      mul_le_mul_of_nonneg_right (ahj (label j) _ (mem_image_of_mem _ lP)) (norm_nonneg _)
    _ ≤ B * (L * R) := mul_le_mul_of_nonneg_left (hT t ht) hB
    _ = B * L * R := by ring
end PoincareMT.aaH
end
section
open Set Filter Function
open scoped Topology Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option backward.isDefEq.respectTransparency false in
theorem hY7 (D : aO g) {U : Set M} {f : M → ℝ}
    (hU : IsOpen U) (hf : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    {x : M} (hx : x ∈ U) (a b : Qb (𝓡 n) x) :
    D.k8 f x a b = D.k8 f x b a := by
  let t := trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n) : M → Type _) x
  let O := U ∩ t.baseSet
  have hO : IsOpen O := hU.inter t.open_baseSet
  have xQ : x ∈ O := ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
  let X := FiberBundle.extend (Qa ℝ (Fin n)) a
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) b
  have hX : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) O := (avC a).mono inter_subset_right
  have hY : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) O := (avC b).mono inter_subset_right
  have hbr := ibD hO (hf.mono inter_subset_left) hX hY xQ
  have hc := congrArg (mvfderiv (𝓡 n) f x)
    (c0x D
      ((hX.contMDiffAt (hO.mem_nhds xQ)).mdifferentiableAt (by simp))
      ((hY.contMDiffAt (hO.mem_nhds xQ)).mdifferentiableAt (by simp)))
  simp only [map_sub, X, Y, FiberBundle.extend_apply_self] at hc hbr
  simp only [aO.k8, aO.axg,
    FiberBundle.extend_apply_self]
  linarith only [hc, hbr]
theorem oLa (D : aO g) (c : ℝ) (x : M)
    (a b : Qb (𝓡 n) x) : D.k8 (fun _ : M => c) x a b = 0 := by
  simp only [aO.k8, aO.axg,
    mvfderiv_const, ContinuousLinearMap.zero_apply, sub_zero]
set_option backward.isDefEq.respectTransparency false in
theorem oLb (D : aO g) {U : Set M} {f h : M → ℝ}
    (hU : IsOpen U) (hf : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hh : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ h U) {x : M} (hx : x ∈ U)
    (a b : Qb (𝓡 n) x) :
    D.k8 (fun y => f y + h y) x a b = D.k8 f x a b + D.k8 h x a b := by
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) b
  let df := fun y => mvfderiv (𝓡 n) f y (Y y)
  let dh := fun y => mvfderiv (𝓡 n) h y (Y y)
  have hfd {y : M} (hy : y ∈ U) :=
    (hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hhd {y : M} (hy : y ∈ U) :=
    (hh.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hdf : Qp (𝓡 n) 𝓘(ℝ, ℝ) df x :=
    (cON (hf.contMDiffAt (hU.mem_nhds hx))
      (FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n)
        (EuclideanSpace ℝ (Fin n)) b)).mdifferentiableAt (by simp)
  have hdh : Qp (𝓡 n) 𝓘(ℝ, ℝ) dh x :=
    (cON (hh.contMDiffAt (hU.mem_nhds hx))
      (FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n)
        (EuclideanSpace ℝ (Fin n)) b)).mdifferentiableAt (by simp)
  have he : (fun y => mvfderiv (𝓡 n) (fun z => f z + h z) y (Y y)) =ᶠ[𝓝 x]
      (fun y => df y + dh y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp only [mvfderiv_fun_add (hfd hy) (hhd hy), add_apply, df, dh]
  have he' : mvfderiv (𝓡 n)
      (fun y => mvfderiv (𝓡 n) (fun z => f z + h z) y (Y y)) x =
      mvfderiv (𝓡 n) (fun y => df y + dh y) x := he.mfderiv_eq
  have hd := congrArg (fun A : Qb (𝓡 n) x →L[ℝ] ℝ => A a) he'
  rw [mvfderiv_fun_add hdf hdh] at hd
  simp only [add_apply] at hd
  simp only [aO.k8, aO.axg,
    FiberBundle.extend_apply_self, mvfderiv_fun_add (hfd hx) (hhd hx), add_apply]
  change _ - _ =
    (mvfderiv (𝓡 n) df x a - mvfderiv (𝓡 n) f x (D.connection Y x a)) +
    (mvfderiv (𝓡 n) dh x a - mvfderiv (𝓡 n) h x (D.connection Y x a))
  change mvfderiv (𝓡 n)
    (fun y => mvfderiv (𝓡 n) (fun z => f z + h z) y (Y y)) x a = _ at hd
  rw [hd]
  ring
set_option backward.isDefEq.respectTransparency false in
theorem oLc (D : aO g) {U : Set M} {f h : M → ℝ}
    (hU : IsOpen U) (hf : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hh : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ h U) {x : M} (hx : x ∈ U)
    (a b : Qb (𝓡 n) x) :
    D.k8 (fun y => f y * h y) x a b =
      f x * D.k8 h x a b + h x * D.k8 f x a b +
        mvfderiv (𝓡 n) f x a * mvfderiv (𝓡 n) h x b +
        mvfderiv (𝓡 n) h x a * mvfderiv (𝓡 n) f x b := by
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) b
  let df := fun y => mvfderiv (𝓡 n) f y (Y y)
  let dh := fun y => mvfderiv (𝓡 n) h y (Y y)
  have hfd {y : M} (hy : y ∈ U) :=
    (hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hhd {y : M} (hy : y ∈ U) :=
    (hh.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hdf : Qp (𝓡 n) 𝓘(ℝ, ℝ) df x :=
    (cON (hf.contMDiffAt (hU.mem_nhds hx))
      (FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n)
        (EuclideanSpace ℝ (Fin n)) b)).mdifferentiableAt (by simp)
  have hdh : Qp (𝓡 n) 𝓘(ℝ, ℝ) dh x :=
    (cON (hh.contMDiffAt (hU.mem_nhds hx))
      (FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n)
        (EuclideanSpace ℝ (Fin n)) b)).mdifferentiableAt (by simp)
  have hprod {y : M} (hy : y ∈ U) (v : Qb (𝓡 n) y) :
      mvfderiv (𝓡 n) (fun z => f z * h z) y v =
        f y * mvfderiv (𝓡 n) h y v + h y * mvfderiv (𝓡 n) f y v := by
    simp only [mvfderiv_fun_mul (hfd hy) (hhd hy), add_apply, smul_apply, smul_eq_mul]
  have he : (fun y => mvfderiv (𝓡 n) (fun z => f z * h z) y (Y y)) =ᶠ[𝓝 x]
      (fun y => f y * dh y + h y * df y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hprod hy (Y y)
  have he' : mvfderiv (𝓡 n)
      (fun y => mvfderiv (𝓡 n) (fun z => f z * h z) y (Y y)) x =
      mvfderiv (𝓡 n) (fun y => f y * dh y + h y * df y) x := he.mfderiv_eq
  have hd := congrArg (fun A : Qb (𝓡 n) x →L[ℝ] ℝ => A a) he'
  erw [mvfderiv_fun_add ((hfd hx).mul hdh) ((hhd hx).mul hdf),
    mvfderiv_fun_mul (hfd hx) hdh, mvfderiv_fun_mul (hhd hx) hdf] at hd
  simp only [add_apply, smul_apply, smul_eq_mul, df, dh, Y,
    FiberBundle.extend_apply_self] at hd
  simp only [aO.k8, aO.axg,
    FiberBundle.extend_apply_self]
  rw [hd, hprod hx]
  ring
theorem oLd (D : aO g) {U : Set M} {f : M → ℝ}
    (hU : IsOpen U) (hf : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    {x : M} (hx : x ∈ U) (c : ℝ) (a b : Qb (𝓡 n) x) :
    D.k8 (fun y => c * f y) x a b = c * D.k8 f x a b := by
  simpa only [oLa, mvfderiv_const, ContinuousLinearMap.zero_apply,
    mul_zero, zero_mul, add_zero] using
    oLc D hU (contMDiffOn_const (c := c)) hf hx a b
theorem oLe (D : aO g) {ι : Type*}
    (s : Finset ι) {U : Set M} {f : ι → M → ℝ}
    (hU : IsOpen U) (hf : ∀ i ∈ s, Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i) U)
    {x : M} (hx : x ∈ U) (a b : Qb (𝓡 n) x) :
    D.k8 (fun y => ∑ i ∈ s, f i y) x a b = ∑ i ∈ s, D.k8 (f i) x a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, oLa]
  | @insert i s his ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j) U :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert his]
    rw [oLb D hU hfi (contMDiffOn_finsetSum hfs) hx, ih hfs]
set_option backward.isDefEq.respectTransparency false in
theorem uXw [T2Space M] (D : aO g)
    {U : Set M} {f : M → ℝ} (hU : IsOpen U)
    (hf : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U) {q : M} (hq : q ∈ U) :
    ∃ B : Qb (𝓡 n) q →L[ℝ] Qb (𝓡 n) q →L[ℝ] ℝ,
      ∀ a b, D.k8 f q a b = B a b := by
  obtain ⟨A, hA⟩ := jyU D hU hf hq
  let T := Qb (𝓡 n) q
  letI : FiniteDimensional ℝ T :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) q
  let B₀ : T →ₗ[ℝ] T →ₗ[ℝ] ℝ :=
    (MultilinearMap.ofSubsingletonₗ ℝ ℝ T ℝ (0 : Fin 1)).symm.toLinearMap.comp
      A.curryLeft
  let B : T →L[ℝ] T →L[ℝ] ℝ :=
    ((LinearMap.toContinuousLinearMap : (T →ₗ[ℝ] ℝ) ≃ₗ[ℝ] T →L[ℝ] ℝ).toLinearMap.comp
      B₀).toContinuousLinearMap
  refine ⟨B, ?_⟩
  intro a b
  change D.k8 f q a b = A (Fin.cons a (fun _ : Fin 1 => b))
  simpa only [Fin.cons_zero, Fin.cons_one] using hA (Fin.cons a (fun _ : Fin 1 => b))
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem oLf [T2Space M] (D : aO g)
    {U : Set M} {f : M → ℝ} (hU : IsOpen U)
    (hf : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U) {q : M} (hq : q ∈ U)
    (J : E →L[ℝ] Qb (𝓡 n) q) (u v : E) :
    D.k8 f q (J u) (J v) =
      ∑ j : Fin n, ∑ k : Fin n,
        (u j * v k) * D.k8 f q
          (J (EuclideanSpace.basisFun (Fin n) ℝ j))
          (J (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
  classical
  obtain ⟨B, hB⟩ := uXw D hU hf hq
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have he (w : E) : J w = ∑ i : Fin n, w i • J (e i) := by
    have hw : (∑ i : Fin n, w i • e i) = w := by
      simpa only [EuclideanSpace.basisFun_repr, e] using e.sum_repr w
    calc
      J w = J (∑ i : Fin n, w i • e i) := congrArg J hw.symm
      _ = ∑ i : Fin n, w i • J (e i) := by simp only [map_sum, map_smul]
  rw [hB]
  calc
    B (J u) (J v) = ∑ j : Fin n, u j * B (J (e j)) (J v) := by
      rw [he u]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    _ = ∑ j : Fin n, ∑ k : Fin n,
        (u j * v k) * B (J (e j)) (J (e k)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [he v]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]
    _ = _ := by simp only [← hB, e]
noncomputable def dBh (C : Fin n → Fin n → Fin n → ℝ) (w : E) : E :=
  w + ∑ i : Fin n,
    ((-1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n, C i j k * (w j * w k)) •
      EuclideanSpace.basisFun (Fin n) ℝ i
theorem uXx (C : Fin n → Fin n → Fin n → ℝ)
    (w : E) (i : Fin n) :
    dBh C w i =
      w i + (-1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n, C i j k * (w j * w k) := by
  classical
  let p : E →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i
  change p (dBh C w) = _
  simp [dBh, map_add, map_sum, map_smul, p,
    EuclideanSpace.basisFun_apply, PiLp.single_apply]
@[simp] theorem uXy (C : Fin n → Fin n → Fin n → ℝ) :
    dBh C 0 = 0 := by
  simp [dBh]
theorem uXz (C : Fin n → Fin n → Fin n → ℝ) :
    Qg ℝ ∞ (dBh C) := by
  apply contDiff_id.add
  apply ContDiff.sum
  intro i hi
  apply ContDiff.smul_const
  apply contDiff_const.mul
  apply ContDiff.sum
  intro j hj
  apply ContDiff.sum
  intro k hk
  exact contDiff_const.mul
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j).contDiff.mul
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) k).contDiff)
theorem oLg
    (C : Fin n → Fin n → Fin n → ℝ) :
    Qz (dBh C) (ContinuousLinearMap.id ℝ E) 0 := by
  have hp (j k : Fin n) :
      Qz (fun w : E => w j * w k) (0 : E →L[ℝ] ℝ) 0 := by
    let pj : E →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j
    let pk : E →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) k
    have hj : Qz (fun w : E => w j) pj 0 := pj.hasFDerivAt
    have hk : Qz (fun w : E => w k) pk 0 := pk.hasFDerivAt
    simpa +instances using! hj.mul hk
  have hs (i : Fin n) : Qz
      (fun w : E => ∑ j : Fin n, ∑ k : Fin n, C i j k * (w j * w k))
      (0 : E →L[ℝ] ℝ) 0 := by
    simpa using HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hp j k).const_mul (C i j k)))
  have ht (i : Fin n) : Qz
      (fun w : E => ((-1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n,
          C i j k * (w j * w k)) • EuclideanSpace.basisFun (Fin n) ℝ i)
      (0 : E →L[ℝ] E) 0 := by
    simpa using ((hs i).const_mul (-1 / 2 : ℝ)).smul_const
      (EuclideanSpace.basisFun (Fin n) ℝ i)
  simpa +instances only [dBh, Pi.add_apply, id_eq,
    Finset.sum_const_zero, add_zero] using!
    (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).add
      (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => ht i))
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem uXA [T2Space M] (D : aO g)
    {U : Set M} {h : M → E} (hU : IsOpen U)
    (hh : Qe (𝓡 n) 𝓘(ℝ, E) ∞ h U) {q : M} (hq : q ∈ U)
    (hzero : h q = 0) (J : E ≃L[ℝ] Qb (𝓡 n) q)
    (hd : ∀ v, mfderiv (𝓡 n) 𝓘(ℝ, E) h q (J v) = v) (i : Fin n) (u v : E) :
    D.k8
      (fun y => dBh
        (fun i j k => D.k8 (fun x => h x i) q
          (J (EuclideanSpace.basisFun (Fin n) ℝ j))
          (J (EuclideanSpace.basisFun (Fin n) ℝ k))) (h y) i) q (J u) (J v) = 0 := by
  classical
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let f (i : Fin n) : M → ℝ := fun y => h y i
  let C (i j k : Fin n) := D.k8 (f i) q (J (e j)) (J (e k))
  have hf (j : Fin n) : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j) U :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j).contMDiff.comp_contMDiffOn hh
  have hf0 (j : Fin n) : f j q = 0 := by simp [f, hzero]
  have hfd (j : Fin n) (w : E) : mvfderiv (𝓡 n) (f j) q (J w) = w j := by
    let p : E →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j
    have hhD := (hh.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
    calc
      mvfderiv (𝓡 n) (f j) q (J w) = (mvfderiv (𝓡 n) h q (J w)) j := by
        change mvfderiv (𝓡 n) (p ∘ h) q (J w) = _
        rw [mvfderiv_comp_apply q p.differentiableAt.mdifferentiableAt hhD]
        simpa only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] using!
          congrArg (fun K : E →L[ℝ] ℝ => K (mvfderiv (𝓡 n) h q (J w)))
            (p.fderiv (x := h q))
      _ = w j := by
        have hw : mvfderiv (𝓡 n) h q (J w) = w := by
          change (mfderiv (𝓡 n) 𝓘(ℝ, E) h q (J w) : E) = w
          exact hd w
        exact congrArg (fun z : E => z j) hw
  let S : M → ℝ := fun y =>
    ∑ j : Fin n, ∑ k : Fin n, C i j k * (f j y * f k y)
  have hs : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ S U :=
    contMDiffOn_finsetSum (fun j _ => contMDiffOn_finsetSum
      (fun k _ => contMDiffOn_const.mul ((hf j).mul (hf k))))
  have hprod (j k : Fin n) :
      D.k8 (fun y => f j y * f k y) q (J u) (J v) =
        u j * v k + u k * v j := by
    rw [oLc D hU (hf j) (hf k) hq, hf0, hf0, hfd, hfd, hfd, hfd]
    ring
  have huv : D.k8 (f i) q (J u) (J v) =
      ∑ j : Fin n, ∑ k : Fin n, (u j * v k) * C i j k :=
    oLf D hU (hf i) hq J.toContinuousLinearMap u v
  have hvu : D.k8 (f i) q (J v) (J u) =
      ∑ j : Fin n, ∑ k : Fin n, (v j * u k) * C i j k :=
    oLf D hU (hf i) hq J.toContinuousLinearMap v u
  have hsum : D.k8 S q (J u) (J v) =
      D.k8 (f i) q (J u) (J v) + D.k8 (f i) q (J v) (J u) := by
    have ht (j k : Fin n) : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y => C i j k * (f j y * f k y)) U :=
      contMDiffOn_const.mul ((hf j).mul (hf k))
    calc
      _ = ∑ j : Fin n, D.k8
          (fun y => ∑ k : Fin n, C i j k * (f j y * f k y)) q (J u) (J v) :=
        oLe D Finset.univ hU
          (fun j _ => contMDiffOn_finsetSum (fun k _ => ht j k)) hq (J u) (J v)
      _ = ∑ j : Fin n, ∑ k : Fin n,
          C i j k * (u j * v k + u k * v j) := by
        apply Finset.sum_congr rfl
        intro j hj
        calc
          _ = ∑ k : Fin n, D.k8
              (fun y => C i j k * (f j y * f k y)) q (J u) (J v) :=
            oLe D Finset.univ hU (fun k _ => ht j k) hq (J u) (J v)
          _ = _ := by
            apply Finset.sum_congr rfl
            intro k hk
            have hm : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞
                (fun y => f j y * f k y) U := (hf j).mul (hf k)
            exact (oLd D hU hm hq (C i j k) (J u) (J v)).trans
              (congrArg (fun r : ℝ => C i j k * r) (hprod j k))
      _ = _ := by
        rw [huv, hvu]
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj <;>
          apply Finset.sum_congr rfl <;> intro k hk <;> ring
  have he : (fun y => dBh C (h y) i) =
      (fun y => f i y + (-1 / 2 : ℝ) * S y) := by
    funext y
    exact uXx C (h y) i
  change D.k8 (fun y => dBh C (h y) i) q (J u) (J v) = 0
  rw [he]
  have jg : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => (-1 / 2 : ℝ) * S y) U := contMDiffOn_const.mul hs
  calc
    _ = D.k8 (f i) q (J u) (J v) +
        D.k8 (fun y => (-1 / 2 : ℝ) * S y) q (J u) (J v) :=
      oLb D hU (hf i) jg hq (J u) (J v)
    _ = D.k8 (f i) q (J u) (J v) +
        (-1 / 2 : ℝ) * D.k8 S q (J u) (J v) :=
      congrArg (fun r : ℝ => D.k8 (f i) q (J u) (J v) + r)
        (oLd D hU hs hq (-1 / 2 : ℝ) (J u) (J v))
    _ = 0 := by
      rw [hsum]
      have hsym := hY7 D hU (hf i) hq (J v) (J u)
      linarith only [hsym]
theorem uXB
    (C : Fin n → Fin n → Fin n → ℝ) :
    ∃ c : Qk E E,
      (c : E → E) = dBh C ∧ 0 ∈ c.source ∧
      Qq ℝ ∞ c c.source ∧ Qq ℝ ∞ c.symm c.target := by
  let Q := dBh C
  have hQ : Qg ℝ ∞ Q := uXz C
  have hd : Qz Q
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0 :=
    oLg C
  let c₀ := hQ.contDiffAt.toOpenPartialHomeomorph Q hd (by simp)
  let U : Set E := (fderiv ℝ Q) ⁻¹'
    Set.range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)
  have hU : IsOpen U :=
    ContinuousLinearEquiv.isOpen.preimage
      ((hQ.fderiv_right (m := ∞) (by simp)).continuous)
  have h0U : (0 : E) ∈ U := ⟨ContinuousLinearEquiv.refl ℝ E, hd.fderiv.symm⟩
  let c := c₀.restrOpen U hU
  have hc : (c : E → E) = Q := rfl
  have h0 : (0 : E) ∈ c.source :=
    ⟨hQ.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp), h0U⟩
  refine ⟨c, hc, h0, ?_, ?_⟩
  · rw [hc]
    exact hQ.contDiffOn
  · intro w hw
    have hcw : c.symm w ∈ U := (c.map_target hw).2
    obtain ⟨A, hA⟩ := hcw
    apply ContDiffAt.contDiffWithinAt
    apply c.contDiffAt_symm hw (f₀' := A)
    · rw [hc, hA]
      exact (hQ.differentiable (by simp) (c.symm w)).hasFDerivAt
    · rw [hc]
      exact hQ.contDiffAt
set_option backward.isDefEq.respectTransparency false in
theorem jzh (g : RiemannianMetric n M) (q : M) :
    ∃ (J : E ≃L[ℝ] Qb (𝓡 n) q)
      (σ : Fin n ≃ Fin (Module.finrank ℝ (Qb (𝓡 n) q))),
      (∀ i, J (EuclideanSpace.basisFun (Fin n) ℝ i) = g.orthonormalBasis q (σ i)) ∧
      ∀ u v, g.inner q (J u) (J v) = inner ℝ u v := by
  have hdim : Module.finrank ℝ (Qb (𝓡 n) q) = n := by
    change Module.finrank ℝ E = n
    simp
  let σ : Fin n ≃ Fin (Module.finrank ℝ (Qb (𝓡 n) q)) :=
    finCongr hdim.symm
  let K : E ≃ₗ[ℝ] Qb (𝓡 n) q :=
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ((EuclideanSpace.basisFun (Fin n) ℝ).equiv (g.orthonormalBasis q) σ).toLinearEquiv
  refine ⟨K.toContinuousLinearEquiv, σ, ?_, ?_⟩
  · intro i
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact (EuclideanSpace.basisFun (Fin n) ℝ).equiv_apply_basis (g.orthonormalBasis q) σ i
  · intro u v
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact ((EuclideanSpace.basisFun (Fin n) ℝ).equiv (g.orthonormalBasis q) σ).inner_map_map u v
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem uXC (q : M) (J : E ≃L[ℝ] Qb (𝓡 n) q) :
    ∃ h : Qk M E,
      q ∈ h.source ∧ h q = 0 ∧
      Qe (𝓡 n) 𝓘(ℝ, E) ∞ h h.source ∧
      Qe 𝓘(ℝ, E) (𝓡 n) ∞ h.symm h.target ∧
      ∀ v, mfderiv (𝓡 n) 𝓘(ℝ, E) h q (J v) = v := by
  let c := chartAt E q
  have hqc : q ∈ c.source := mem_chart_source E q
  let A : Qb (𝓡 n) q ≃L[ℝ] E :=
    (mdifferentiable_chart (I := 𝓡 n) q).mfderiv hqc
  let L : E ≃L[ℝ] E := J.trans A
  let a : E ≃ₜ E := (Homeomorph.subRight (c q)).trans L.symm.toHomeomorph
  let h := c.trans a.toOpenPartialHomeomorph
  have hs : h.source = c.source := by
    simp [h]
  have hh (y : M) : h y = L.symm (c y - c q) := rfl
  have hi (w : E) : h.symm w = c.symm (L w + c q) := rfl
  have hc : Qe (𝓡 n) 𝓘(ℝ, E) ∞ c c.source :=
    contMDiffOn_chart (I := 𝓡 n)
  have hci : Qe 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_chart_symm (I := 𝓡 n)
  have li2 : Qe (𝓡 n) 𝓘(ℝ, E) ∞ h h.source := by
    rw [hs]
    exact L.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn (hc.sub contMDiffOn_const)
  have uXD : Qe 𝓘(ℝ, E) (𝓡 n) ∞ h.symm h.target := by
    apply hci.comp (L.toContinuousLinearMap.contMDiff.add contMDiff_const).contMDiffOn
    intro w hw
    exact hw.2
  refine ⟨h, hs.symm ▸ hqc, ?_, li2, uXD, ?_⟩
  · simp [hh]
  · intro v
    have hcD := (hc.contMDiffAt (c.open_source.mem_nhds hqc)).mdifferentiableAt (by simp)
    have ha : Qz (fun w : E => L.symm (w - c q))
        (L.symm : E →L[ℝ] E) (c q) := by
      simpa only [sub_zero, ContinuousLinearMap.comp_id, Function.comp_def, Pi.sub_apply,
        id_eq] using L.symm.hasFDerivAt.comp (c q)
        ((hasFDerivAt_id (𝕜 := ℝ) (c q)).sub (hasFDerivAt_const (c q) (c q)))
    change mfderiv (𝓡 n) 𝓘(ℝ, E) ((fun w : E => L.symm (w - c q)) ∘ c) q (J v) = v
    rw [mfderiv_comp_apply q ha.differentiableAt.mdifferentiableAt hcD,
      mfderiv_eq_fderiv, ha.fderiv]
    change L.symm (L v) = v
    exact L.symm_apply_apply v
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
theorem uWm [T2Space M] (D : aO g) (q : M) :
    ∃ (c : Qk M E) (J : E ≃L[ℝ] Qb (𝓡 n) q)
      (σ : Fin n ≃ Fin (Module.finrank ℝ (Qb (𝓡 n) q))),
      q ∈ c.source ∧ c q = 0 ∧
      Qe (𝓡 n) 𝓘(ℝ, E) ∞ c c.source ∧
      Qe 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target ∧
      (∀ i, J (EuclideanSpace.basisFun (Fin n) ℝ i) = g.orthonormalBasis q (σ i)) ∧
      (∀ u v, g.inner q (J u) (J v) = inner ℝ u v) ∧
      mfderiv (𝓡 n) 𝓘(ℝ, E) c q = (J.symm : Qb (𝓡 n) q →L[ℝ] E) ∧
      ∀ i a b, D.k8 (fun y => c y i) q a b = 0 := by
  classical
  obtain ⟨J, σ, hJ, uXE⟩ := jzh g q
  obtain ⟨h, hq, hzero, hh, hi, hd⟩ := uXC q J
  let C (i j k : Fin n) := D.k8 (fun y => h y i) q
    (J (EuclideanSpace.basisFun (Fin n) ℝ j))
    (J (EuclideanSpace.basisFun (Fin n) ℝ k))
  obtain ⟨Q, hQ, h0Q, hQs, hQi⟩ := uXB C
  let c := h.trans Q
  have hqc : q ∈ c.source := by
    change q ∈ h.source ∧ h q ∈ Q.source
    exact ⟨hq, by simpa only [hzero] using h0Q⟩
  have hc0 : c q = 0 := by
    change Q (h q) = 0
    rw [hQ, hzero, uXy]
  have hcs : Qe (𝓡 n) 𝓘(ℝ, E) ∞ c c.source :=
    hQs.contMDiffOn.comp (hh.mono inter_subset_left) (fun y hy => hy.2)
  have fao : Qe 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target :=
    hi.comp (hQi.contMDiffOn.mono inter_subset_left) (fun w hw => hw.2)
  refine ⟨c, J, σ, hqc, hc0, hcs, fao, hJ, uXE, ?_, ?_⟩
  · ext a
    obtain ⟨v, rfl⟩ := J.surjective a
    have hhd := (hh.contMDiffAt (h.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
    have uXF : h q ∈ Q.source := by simpa only [hzero] using h0Q
    have hQd : Qp 𝓘(ℝ, E) 𝓘(ℝ, E) Q (h q) :=
      ((hQs.contDiffAt (Q.open_source.mem_nhds uXF)).differentiableAt (by simp)).mdifferentiableAt
    change mfderiv (𝓡 n) 𝓘(ℝ, E) (Q ∘ h) q (J v) = J.symm (J v)
    rw [mfderiv_comp_apply q hQd hhd, mfderiv_eq_fderiv, hQ, hzero,
      (oLg C).fderiv]
    change (mfderiv (𝓡 n) 𝓘(ℝ, E) h q (J v) : E) = J.symm (J v)
    exact (hd v).trans (J.symm_apply_apply v).symm
  · intro i a b
    have he := uXA D h.open_source hh hq hzero J hd i
      (J.symm a) (J.symm b)
    simpa only [c, OpenPartialHomeomorph.trans_apply, hQ,
      ContinuousLinearEquiv.apply_symm_apply, C] using he
set_option backward.isDefEq.respectTransparency false in
theorem li3
    {c : Qk M E} {q : M}
    (hc : Qe (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qe 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    (hq : q ∈ c.source) (J : E ≃L[ℝ] Qb (𝓡 n) q)
    (hd : mvfderiv (𝓡 n) c q =
      (J.symm : Qb (𝓡 n) q →L[ℝ] E)) (v : E) :
    ayx c v q = J v := by
  apply J.symm.injective
  calc
    J.symm (ayx c v q) = v := by
      simpa +instances only [hd, ContinuousLinearEquiv.coe_coe] using!
        cZC hc hi hq v
    _ = J.symm (J v) := (J.symm_apply_apply v).symm
set_option backward.isDefEq.respectTransparency false in
theorem uXG [T2Space M]
    (D : aO g) {c : Qk M E} {q : M}
    (hc : Qe (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qe 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    (hq : q ∈ c.source)
    (hH : ∀ i a b, D.k8 (bWS c i) q a b = 0) (v : E) :
    D.connection (ayx c v) q = 0 := by
  ext a : 1
  change D.connection (ayx c v) q a = 0
  have hInv := eqM hc hi hq
  apply hInv.injective
  change mvfderiv (𝓡 n) c q (D.connection (ayx c v) q a) =
    mvfderiv (𝓡 n) c q 0
  rw [map_zero]
  ext i
  have ha : ayx c (mvfderiv (𝓡 n) c q a) q = a :=
    hInv.inverse_apply_self a
  have he := oLh D hc hi hq i
    (mvfderiv (𝓡 n) c q a) v
  rw [hH, ha] at he
  have hz : mvfderiv (𝓡 n) (bWS c i) q
      (D.connection (ayx c v) q a) = 0 := neg_eq_zero.mp he.symm
  rw [ffS hc hq] at hz
  simpa only [PiLp.zero_apply] using hz
set_option backward.isDefEq.respectTransparency false in
theorem oLi
    {c : Qk M E} {q : M}
    (hc : Qe (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hq : q ∈ c.source) (h0 : c q = 0)
    (J : E ≃L[ℝ] Qb (𝓡 n) q)
    (hd : mvfderiv (𝓡 n) c q =
      (J.symm : Qb (𝓡 n) q →L[ℝ] E))
    {P : E → ℝ} (hP : Qg ℝ ∞ P) (u : E) :
    mvfderiv (𝓡 n) (P ∘ c) q (J u) = fderiv ℝ P 0 u := by
  have hcD := (hc.contMDiffAt (c.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hpD := (hP.differentiable (by simp) (c q)).mdifferentiableAt
  have hdu : (mfderiv (𝓡 n) 𝓘(ℝ, E) c q (J u) : E) = u := by
    change mvfderiv (𝓡 n) c q (J u) = u
    rw [hd]
    exact J.symm_apply_apply u
  calc
    mvfderiv (𝓡 n) (P ∘ c) q (J u) =
        fderiv ℝ P (c q) (mfderiv (𝓡 n) 𝓘(ℝ, E) c q (J u)) := by
      simpa only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] using!
        mvfderiv_comp_apply q hpD hcD (J u)
    _ = fderiv ℝ P 0 u := by rw [hdu, h0]
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem uXH [T2Space M]
    (D : aO g) {c : Qk M E} {q : M}
    (hc : Qe (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qe 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    (hq : q ∈ c.source) (h0 : c q = 0)
    (J : E ≃L[ℝ] Qb (𝓡 n) q)
    (hd : mvfderiv (𝓡 n) c q =
      (J.symm : Qb (𝓡 n) q →L[ℝ] E))
    (hH : ∀ i a b, D.k8 (bWS c i) q a b = 0)
    {P : E → ℝ} (hP : Qg ℝ ∞ P) (u v : E) :
    D.k8 (P ∘ c) q (J u) (J v) =
      fderiv ℝ (fderiv ℝ P) 0 u v := by
  let P1 : E → ℝ := fun w => fderiv ℝ P w v
  have hDP : ContDiff ℝ ∞ (fderiv ℝ P) := hP.fderiv_right (m := ∞) (by simp)
  have hP1 : Qg ℝ ∞ P1 := hDP.clm_apply contDiff_const
  have hPc : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ (P ∘ c) c.source :=
    hP.contMDiff.comp_contMDiffOn hc
  have cAn :
      (fun y => mvfderiv (𝓡 n) (P ∘ c) y (ayx c v y)) =ᶠ[𝓝 q]
        (P1 ∘ c) := by
    filter_upwards [c.open_source.mem_nhds hq] with y hy
    have hcD := (hc.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have hpD := (hP.differentiable (by simp) (c y)).mdifferentiableAt
    have he : mvfderiv (𝓡 n) (P ∘ c) y (ayx c v y) =
        fderiv ℝ P (c y) (mvfderiv (𝓡 n) c y (ayx c v y)) := by
      simpa only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] using!
        mvfderiv_comp_apply y hpD hcD (ayx c v y)
    rw [cZC hc hi hy] at he
    exact he
  have hderiv : mvfderiv (𝓡 n)
      (fun y => mvfderiv (𝓡 n) (P ∘ c) y (ayx c v y)) q =
      mvfderiv (𝓡 n) (P1 ∘ c) q := cAn.mfderiv_eq
  have hu := li3 hc hi hq J hd u
  have hv := li3 hc hi hq J hd v
  have hconn := uXG D hc hi hq hH v
  calc
    D.k8 (P ∘ c) q (J u) (J v) =
        D.axg (P ∘ c) (ayx c u) (ayx c v) q := by
      simpa only [hu, hv] using
        (jyV D c.open_source hPc
          (caj hc hi u) (caj hc hi v) hq).symm
    _ = mvfderiv (𝓡 n) (P1 ∘ c) q (J u) := by
      simp only [aO.axg, hderiv, hconn, zero_apply,
        map_zero, sub_zero, hu]
    _ = fderiv ℝ P1 0 u := oLi hc hq h0 J hd hP1 u
    _ = fderiv ℝ (fderiv ℝ P) 0 u v := by
      have he := ((hDP.differentiable (by simp) (0 : E)).hasFDerivAt.clm_apply
        (hasFDerivAt_const v (0 : E))).fderiv
      simpa only [P1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_zero, add_apply, zero_apply, map_zero, add_zero,
        zero_add] using! congrArg (fun A : E →L[ℝ] ℝ => A u) he
set_option backward.isDefEq.respectTransparency false in
theorem uWk [T2Space M]
    (D : aO g) {c : Qk M E} {q : M}
    (hc : Qe (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qe 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    (hq : q ∈ c.source) (h0 : c q = 0)
    (J : E ≃L[ℝ] Qb (𝓡 n) q)
    (σ : Fin n ≃ Fin (Module.finrank ℝ (Qb (𝓡 n) q)))
    (hJ : ∀ i, J (EuclideanSpace.basisFun (Fin n) ℝ i) =
      g.orthonormalBasis q (σ i))
    (hd : mvfderiv (𝓡 n) c q =
      (J.symm : Qb (𝓡 n) q →L[ℝ] E))
    (hH : ∀ i a b, D.k8 (bWS c i) q a b = 0)
    {P : E → ℝ} (hP : Qg ℝ ∞ P) :
    aOX g (P ∘ c) q = ‖fderiv ℝ P 0‖ ^ 2 ∧
      D.laplacian (P ∘ c) q =
        ∑ i : Fin n, fderiv ℝ (fderiv ℝ P) 0
          (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  constructor
  · unfold aOX
    rw [← σ.sum_comp (fun i =>
      (mvfderiv (𝓡 n) (P ∘ c) q (g.orthonormalBasis q i)) ^ 2)]
    simp_rw [← hJ, oLi hc hq h0 J hd hP]
    exact ((EuclideanSpace.basisFun (Fin n) ℝ).norm_dual (fderiv ℝ P 0)).symm
  · change (∑ i, D.k8 (P ∘ c) q
      (g.orthonormalBasis q i) (g.orthonormalBasis q i)) = _
    rw [← σ.sum_comp (fun i => D.k8 (P ∘ c) q
      (g.orthonormalBasis q i) (g.orthonormalBasis q i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hJ i]
    exact uXH D hc hi hq h0 J hd hH hP
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ i)
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem iC2 (D : aO g)
    {U : Set M} (hU : IsOpen U)
    {X Y Z W : (x : M) → Qb (𝓡 n) x}
    (hX : Qe (𝓡 n) (𝓡 n).tangent ∞ (T% X) U)
    (hY : Qe (𝓡 n) (𝓡 n).tangent ∞ (T% Y) U)
    (hZ : Qe (𝓡 n) (𝓡 n).tangent ∞ (T% Z) U)
    (hW : Qe (𝓡 n) (𝓡 n).tangent ∞ (T% W) U)
    {x : M} (hx : x ∈ U)
    (hbr : VectorField.mlieBracket (𝓡 n) X Y x = 0) :
    D.jW x (X x) (Y x) (Z x) (W x) =
      mvfderiv (𝓡 n) (fun y => g.inner y (D.connection W y (Y y)) (Z y)) x (X x) -
        g.inner x (D.connection W x (Y x)) (D.connection Z x (X x)) -
      mvfderiv (𝓡 n) (fun y => g.inner y (D.connection W y (X y)) (Z y)) x (Y x) +
        g.inner x (D.connection W x (X x)) (D.connection Z x (Y x)) := by
  have hYW := ((aaH.gwI D hU hY hW).contMDiffAt
    (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hXW := ((aaH.gwI D hU hX hW).contMDiffAt
    (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hZd := (hZ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have h1 := aaH.bFF D X hYW hZd
  have h2 := aaH.bFF D Y hXW hZd
  change g.inner x (D.curvature x (X x) (Y x) (W x)) (Z x) = _
  rw [← aaH.bOc D hU hX hY hW hx]
  simp only [aO.abO, hbr, map_zero, sub_zero, map_sub, sub_apply]
  linarith only [h1, h2]
end PoincareMT.oY
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem aPJ (t x : ℝ) : 0 ≤ oc F c t x :=
  Real.sqrt_nonneg _
theorem cr6 (t x : ℝ) :
    oc F c t x ^ 2 =
      (F.metric t).inner (c x t) (jV (fun y ↦ c y t) x)
        (jV (fun y ↦ c y t) x) := by
  apply Real.sq_sqrt
  exact ((F.metric t).toRiemannianMetric.toCore (c x t)).re_inner_nonneg _
theorem aDl (hc : aeE F c) {t : ℝ} (ht : t ∈ Set.Icc a b)
    (x : ℝ) : 0 < oc F c t x := by
  exact Real.sqrt_pos.mpr ((F.metric t).pos _ _ (hc.immersed t ht x))
theorem jpG (hc : aeE F c) {t : ℝ}
    (ht : t ∈ Set.Icc a b) (x : ℝ) :
    (F.metric t).inner (c x t) (afv F c t x)
      (afv F c t x) = 1 := by
  have hv := (aDl F c hc ht x).ne'
  simp only [afv, map_smul, smul_apply, smul_eq_mul]
  rw [← cr6 F c t x]
  field_simp
theorem bxQ (hc : aeE F c) {t : ℝ}
    (ht : t ∈ Set.Icc a b) (x : ℝ) :
    (F.metric t).cV (c x t) (afv F c t x) = 1 := by
  rw [RiemannianMetric.cV, jpG F c hc ht x, Real.sqrt_one]
end PoincareMT.oY
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (fMP)
end PoincareMT.M04
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (isSmoothCovariantTensor_riemannEvaluation)
end PoincareMT.M04
end
