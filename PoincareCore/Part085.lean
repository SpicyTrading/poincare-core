/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Order.Filter.Finite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import PoincareCore.Part078
import PoincareCore.Part080
import PoincareCore.Part082
import PoincareCore.Part079
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContinuousOn
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => IsCompact
local notation:max "Qi" => MDifferentiableAt
local notation:max "Qj" => ContinuousMap
local notation:max "Qk" => HasCompactSupport
local notation:max "Ql" => Continuous
local notation:max "Qm" => ContDiff
local notation:max "Qn" => HasDerivWithinAt
local notation:max "Qo" => NormedAddCommGroup
local notation:max "Qp" => ContDiffOn
local notation:max "Qq" => ContDiffAt
local notation:max "Qr" => ContMDiff
local notation:max "Qs" => HasDerivAt
local notation:max "Qt" => ContMDiffAt
local notation:max "Qu" => DifferentiableAt
local notation:max "Qv" => MeasurableSpace
local notation:max "Qw" => ConnectedSpace
local notation:max "Qx" => IsCompactOperator
local notation:max "Qy" => LocallyCompactSpace
local notation:max "Qz" => OpenPartialHomeomorph
local notation:max "Ja" => IntervalIntegrable
local notation:max "Jb" => SimplyConnectedSpace
local notation:max "Jc" => BorelSpace
local notation:max "Jd" => LipschitzOnWith
local notation:max "Je" => CompleteSpace
local notation:max "Jf" => AddCircle
local notation:max "Jg" => TendstoUniformlyOn
local notation:max "Jh" => InnerProductSpace
local notation:max "Ji" => DenseRange
local notation:max "Jj" => IsLocalDiffeomorphOn
local notation:max "Jk" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {X : Type u} [Qb X]
def bsi (U : Set X) : Qj U X :=
  ⟨Subtype.val, continuous_subtype_val⟩
def bZp (U V : Set X) (hU : IsOpen U) :
    Qj ↥(U ∩ V) U :=
  ⟨fun x => ⟨x.1, x.2.1⟩, by
    exact hU.isOpenEmbedding_subtypeVal.isEmbedding.continuous_iff.mpr
      continuous_subtype_val⟩
def bRG (U V : Set X) (hV : IsOpen V) :
    Qj ↥(U ∩ V) V :=
  ⟨fun x => ⟨x.1, x.2.2⟩, by
    exact hV.isOpenEmbedding_subtypeVal.isEmbedding.continuous_iff.mpr
      continuous_subtype_val⟩
theorem d2g
    (U : Set X) (hU : IsOpen U) :
    _root_.Topology.IsOpenEmbedding (bsi U) := by
  exact hU.isOpenEmbedding_subtypeVal
theorem dwL
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    _root_.Topology.IsOpenEmbedding (bZp U V hU) := by
  apply _root_.Topology.IsOpenEmbedding.of_comp
    (bZp U V hU)
    (d2g U hU)
  change _root_.Topology.IsOpenEmbedding
    ((bsi U).comp (bZp U V hU))
  change _root_.Topology.IsOpenEmbedding (bsi (U ∩ V))
  exact (hU.inter hV).isOpenEmbedding_subtypeVal
theorem djk
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    _root_.Topology.IsOpenEmbedding (bRG U V hV) := by
  apply _root_.Topology.IsOpenEmbedding.of_comp
    (bRG U V hV)
    (d2g V hV)
  change _root_.Topology.IsOpenEmbedding (bsi (U ∩ V))
  exact (hU.inter hV).isOpenEmbedding_subtypeVal
def aMQ (U V : Set X) (hU : IsOpen U) :
    Qj U ↥(U ∪ V) :=
  ⟨fun x => ⟨x.1, Or.inl x.2⟩, by
    exact hU.isOpenEmbedding_subtypeVal.continuous.subtype_mk
      (fun x => show (x : X) ∈ U ∪ V from Or.inl x.2)⟩
def aMb (U V : Set X) (hV : IsOpen V) :
    Qj V ↥(U ∪ V) :=
  ⟨fun x => ⟨x.1, Or.inr x.2⟩, by
    exact hV.isOpenEmbedding_subtypeVal.continuous.subtype_mk
      (fun x => show (x : X) ∈ U ∪ V from Or.inr x.2)⟩
theorem djl
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    _root_.Topology.IsOpenEmbedding (aMQ U V hU) := by
  apply _root_.Topology.IsOpenEmbedding.of_comp
    (aMQ U V hU)
    ((hU.union hV).isOpenEmbedding_subtypeVal)
  change _root_.Topology.IsOpenEmbedding (bsi U)
  exact hU.isOpenEmbedding_subtypeVal
theorem dwM
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    _root_.Topology.IsOpenEmbedding (aMb U V hV) := by
  apply _root_.Topology.IsOpenEmbedding.of_comp
    (aMb U V hV)
    ((hU.union hV).isOpenEmbedding_subtypeVal)
  change _root_.Topology.IsOpenEmbedding (bsi V)
  exact hV.isOpenEmbedding_subtypeVal
def cjW
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat)
    [T2Space X] :
    a6e ↥(U ∩ V) q ⟶
      a6e U q ⊞ a6e V q :=
  biprod.lift
    (aMP
      (bZp U V hU)
      (dwL U V hU hV) q)
    (-aMP
      (bRG U V hV)
      (djk U V hU hV) q)
def b4c
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat)
    [T2Space X] :
    a6e U q ⊞ a6e V q ⟶
      a6e ↥(U ∪ V) q :=
  biprod.desc
    (aMP
      (aMQ U V hU)
      (djl U V hU hV) q)
    (aMP
      (aMb U V hV)
      (dwM U V hU hV) q)
@[reassoc (attr := simp)]
theorem sk4
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat)
    [T2Space X] :
    cjW U V hU hV q ≫
      b4c U V hU hV q = 0 := by
  rw [cjW, b4c,
    biprod.lift_desc, Preadditive.neg_comp]
  rw [g5i,
    g5i]
  have hmaps :
      (aMQ U V hU).comp
          (bZp U V hU) =
        (aMb U V hV).comp
          (bRG U V hV) := by
    ext x
    rfl
  let hu := (djl U V hU hV).comp
    (dwL U V hU hV)
  let hv := (dwM U V hU hV).comp
    (djk U V hU hV)
  have hmap :
      aMP
          ((aMQ U V hU).comp
            (bZp U V hU)) hu q =
        aMP
          ((aMb U V hV).comp
            (bRG U V hV)) hv q := by
    cases hmaps
    rfl
  simpa only [hu, hv] using (hmap ▸ add_neg_cancel
    (aMP
      ((aMb U V hV).comp
        (bRG U V hV)) hv q))
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {X Y : Type u} [Qb X] [Qb Y]
theorem aeSe
    [T2Space Y] (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    {K L P : Compacts X} (hKP : K ≤ P) (hLP : L ≤ P) (q : Nat)
    (a : aRE (f '' (K : Set X)) q)
    (b : aRE (f '' (L : Set X)) q)
    (h : arR (image_mono hKP) q a =
      arR (image_mono hLP) q b) :
    aJr K q
        ((a45 f hf K q).hom a) =
      aJr L q
        ((a45 f hf L q).hom b) := by
  apply (nJE _ _).mpr
  refine ⟨P, hKP, hLP, ?_⟩
  have hK := congrArg (fun g => g a)
    (jcW f hf hKP q)
  have hL := congrArg (fun g => g b)
    (jcW f hf hLP q)
  exact hK.symm.trans
    ((congrArg (a45 f hf P q).hom h).trans hL)
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory HomologicalComplex TopologicalSpace
universe u
namespace Poincare.Topology
variable {X Y : Type u} [Qb X] [Qb Y]
theorem jc1
    [T2Space Y] (e : X ≃ₜ Y) (q : Nat) :
    IsIso (aMP
      (e : C(X, Y)) e.isOpenEmbedding q) := by
  let : T2Space X := e.isEmbedding.t2Space
  let f : C(X, Y) := e
  let g : C(Y, X) := e.symm
  let hf : _root_.Topology.IsOpenEmbedding f := e.isOpenEmbedding
  let hg : _root_.Topology.IsOpenEmbedding g := e.symm.isOpenEmbedding
  let F := aMP f hf q
  let G := aMP g hg q
  have hFG : F ≫ G = 𝟙 _ := by
    change aMP f hf q ≫
        aMP g hg q = 𝟙 _
    rw [g5i]
    simp [f, g]
  have hGF : G ≫ F = 𝟙 _ := by
    change aMP g hg q ≫
        aMP f hf q = 𝟙 _
    rw [g5i]
    simp [f, g]
  exact ⟨G, hFG, hGF⟩
theorem nJJ
    (e : X ≃ₜ Y) (n : Nat) :
    IsIso (homologyMap
      (aju.map (TopCat.ofHom (e : C(X, Y)))) n) := by
  change IsIso (bRE e n).hom
  infer_instance
end Poincare.Topology
end
end
section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u
namespace Poincare.Topology
attribute [local instance 2000] Submodule.Quotient.module
attribute [local instance 2000] Submodule.module
theorem skL
    (C : ChainComplex (ModuleCat.{u} Int) Nat) (d : Nat)
    (z : C.cycles d) (phi : (bbE C).cycles d) :
    e78 C d (C.homologyπ d z)
        ((bbE C).homologyπ d phi) =
      (show C.X d ⟶ akY from (bbE C).iCycles d phi)
        (C.iCycles d z) := by
  have hz := congrArg (fun f => f z) (C.sc d).π_moduleCatCyclesIso_hom
  have hp := congrArg (fun f => f phi)
    ((bbE C).sc d).π_moduleCatCyclesIso_hom
  change (C.sc d).moduleCatHomologyIso.toLinearEquiv (C.homologyπ d z) = _ at hz
  change ((bbE C).sc d).moduleCatHomologyIso.toLinearEquiv
    ((bbE C).homologyπ d phi) = _ at hp
  unfold e78
  erw [LinearMap.comp_apply, LinearMap.compl₂_apply, hz, hp]
  change (show C.X d ⟶ akY from
      (((bbE C).sc d).moduleCatCyclesIso.hom phi).val)
      (((C.sc d).moduleCatCyclesIso.hom z).val) = _
  have hzi := congrArg (fun f => f z) (C.sc d).moduleCatCyclesIso_hom_i
  have hpi := congrArg (fun f => f phi)
    ((bbE C).sc d).moduleCatCyclesIso_hom_i
  change (((C.sc d).moduleCatCyclesIso.hom z).val) = C.iCycles d z at hzi
  change (((bbE C).sc d).moduleCatCyclesIso.hom phi).val =
    (bbE C).iCycles d phi at hpi
  rw [hzi, hpi]
variable (C : ChainComplex (ModuleCat.{u} Int) Nat) (d : Nat)
  [CategoryTheory.Projective (C.homology d)]
  [∀ n, CategoryTheory.Projective (C.X n)]
  (hC : ∀ n : Nat, n ≠ d → IsZero (C.homology n))
theorem aeRi
    (a : C.homology d) (b : (bbE C).homology d) :
    (jcU d C hC).hom b a =
      e78 C d a b := by
  obtain ⟨phi, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((bbE C).homologyπ d)).mp inferInstance b
  have he := congrArg (fun f => f phi) (aeRg d C hC)
  change (jcU d C hC).hom
      ((bbE C).homologyπ d phi) =
    (e8a C d ≫ C.iCycles d) ≫
      ((bbE C).iCycles d phi) at he
  rw [he]
  have hs := congrArg (fun f => f a) (skM C d)
  change C.homologyπ d (e8a C d a) = a at hs
  have hp := skL C d
    (e8a C d a) phi
  rw [hs] at hp
  exact hp.symm
def skE :
    (bbE C).homology d ≃ₗ[Int]
      (C.homology d →ₗ[Int] ULift.{u} Int) :=
  (jcU d C hC).toLinearEquiv.trans ModuleCat.homLinearEquiv
theorem aeQZ
    (b : (bbE C).homology d) (a : C.homology d) :
    skE C d hC b a =
      e78 C d a b :=
  aeRi C d hC a b
end Poincare.Topology
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits HomologicalComplex Set
universe u
namespace Poincare.Topology
variable {X : Type u} [Qb X]
theorem aeRr
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (q : Nat) :
    arR (subset_union_left : K ⊆ K ∪ L) q ≫
      bN5 K L hK hL q = 0 := by
  have h : homologyMap (biprod.inl : atd K ⟶
      atd K ⊞ atd L) q ≫
      homologyMap (bVw K L) q =
        arR (subset_union_left : K ⊆ K ∪ L) q := by
    rw [← homologyMap_comp]
    change homologyMap (biprod.inl ≫ biprod.desc _ _) q = _
    rw [biprod.inl_desc]
    rfl
  rw [← h, Category.assoc, kEC, comp_zero]
theorem aeRs
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (q : Nat) :
    arR (subset_union_right : L ⊆ K ∪ L) q ≫
      bN5 K L hK hL q = 0 := by
  have h : homologyMap (biprod.inr : atd L ⟶
      atd K ⊞ atd L) q ≫
      homologyMap (bVw K L) q =
        arR (subset_union_right : L ⊆ K ∪ L) q := by
    rw [← homologyMap_comp]
    change homologyMap (biprod.inr ≫ biprod.desc _ _) q = _
    rw [biprod.inr_desc]
    rfl
  rw [← h, Category.assoc, kEC, comp_zero]
theorem aeRt
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (q : Nat) :
    bN5 K L hK hL q ≫
      arR (inter_subset_left : K ∩ L ⊆ K) (q + 1) = 0 := by
  have h : homologyMap (bRF K L) (q + 1) ≫
      homologyMap (biprod.fst : atd K ⊞
        atd L ⟶ atd K) (q + 1) =
        arR (inter_subset_left : K ∩ L ⊆ K) (q + 1) := by
    rw [← homologyMap_comp]
    change homologyMap (biprod.lift _ _ ≫ biprod.fst) (q + 1) = _
    rw [biprod.lift_fst]
    rfl
  rw [← h, ← Category.assoc, kED, zero_comp]
theorem aeRu
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (q : Nat) :
    bN5 K L hK hL q ≫
      arR (inter_subset_right : K ∩ L ⊆ L) (q + 1) = 0 := by
  have h : homologyMap (bRF K L) (q + 1) ≫
      homologyMap (biprod.snd : atd K ⊞
        atd L ⟶ atd L) (q + 1) =
        -arR (inter_subset_right : K ∩ L ⊆ L) (q + 1) := by
    rw [← homologyMap_comp]
    change homologyMap (biprod.lift _ _ ≫ biprod.snd) (q + 1) = _
    rw [biprod.lift_snd, homologyMap_neg]
    rfl
  have hz : bN5 K L hK hL q ≫
      (-arR (inter_subset_right : K ∩ L ⊆ L) (q + 1)) = 0 := by
    rw [← h, ← Category.assoc, kED, zero_comp]
  simpa only [Preadditive.comp_neg, neg_eq_zero] using hz
theorem aeRv
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (q : Nat)
    (a : aRE (K ∪ L) q)
    (ha : bN5 K L hK hL q a = 0) :
    ∃ (aK : aRE K q) (bL : aRE L q),
      arR (subset_union_left : K ⊆ K ∪ L) q aK +
        arR (subset_union_right : L ⊆ K ∪ L) q bL = a := by
  obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (aeRp K L hK hL q) a ha
  let C := atd K
  let D := atd L
  change (C ⊞ D).homology q at v
  change homologyMap (bVw K L) q v = a at hv
  let aK := homologyMap (biprod.fst : C ⊞ D ⟶ C) q v
  let bL := homologyMap (biprod.snd : C ⊞ D ⟶ D) q v
  have ht := congrArg (fun f => homologyMap f q)
    (biprod.total : (biprod.fst : C ⊞ D ⟶ C) ≫ biprod.inl +
      (biprod.snd : C ⊞ D ⟶ D) ≫ biprod.inr = 𝟙 _)
  simp only [homologyMap_add, homologyMap_comp, homologyMap_id] at ht
  have hd := congrArg (fun f => f v) ht
  change homologyMap (biprod.inl : C ⟶ C ⊞ D) q aK +
      homologyMap (biprod.inr : D ⟶ C ⊞ D) q bL = v at hd
  refine ⟨aK, bL, ?_⟩
  have hl : (biprod.inl : C ⟶ C ⊞ D) ≫ bVw K L =
      bN4 (subset_union_left : K ⊆ K ∪ L) := by
    change biprod.inl ≫ biprod.desc _ _ = _
    rw [biprod.inl_desc]
  have hr : (biprod.inr : D ⟶ C ⊞ D) ≫ bVw K L =
      bN4 (subset_union_right : L ⊆ K ∪ L) := by
    change biprod.inr ≫ biprod.desc _ _ = _
    rw [biprod.inr_desc]
  have hl' : homologyMap (biprod.inl : C ⟶ C ⊞ D) q ≫
      homologyMap (bVw K L) q =
      arR (subset_union_left : K ⊆ K ∪ L) q := by
    rw [← homologyMap_comp, hl]
    rfl
  have hr' : homologyMap (biprod.inr : D ⟶ C ⊞ D) q ≫
      homologyMap (bVw K L) q =
      arR (subset_union_right : L ⊆ K ∪ L) q := by
    rw [← homologyMap_comp, hr]
    rfl
  have he := congrArg (homologyMap (bVw K L) q) hd
  rw [map_add] at he
  change (homologyMap (biprod.inl : C ⟶ C ⊞ D) q ≫
      homologyMap (bVw K L) q) aK +
    (homologyMap (biprod.inr : D ⟶ C ⊞ D) q ≫
      homologyMap (bVw K L) q) bL =
    homologyMap (bVw K L) q v at he
  rw [hl', hr', hv] at he
  exact he
theorem aeRw
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (q : Nat)
    (c : aRE (K ∩ L) (q + 1))
    (hcK : arR
      (inter_subset_left : K ∩ L ⊆ K) (q + 1) c = 0)
    (hcL : arR
      (inter_subset_right : K ∩ L ⊆ L) (q + 1) c = 0) :
    ∃ a : aRE (K ∪ L) q,
      bN5 K L hK hL q a = c := by
  let C := atd K
  let D := atd L
  let v := homologyMap (bRF K L) (q + 1) c
  have hvK : homologyMap (biprod.fst : C ⊞ D ⟶ C) (q + 1) v = 0 := by
    change (homologyMap (bRF K L) (q + 1) ≫
      homologyMap (biprod.fst : C ⊞ D ⟶ C) (q + 1)) c = 0
    rw [← homologyMap_comp]
    change (homologyMap (bRF K L ≫
      (biprod.fst : C ⊞ D ⟶ C)) (q + 1)).hom c = 0
    rw [bRF, biprod.lift_fst]
    exact hcK
  have hvL : homologyMap (biprod.snd : C ⊞ D ⟶ D) (q + 1) v = 0 := by
    change (homologyMap (bRF K L) (q + 1) ≫
      homologyMap (biprod.snd : C ⊞ D ⟶ D) (q + 1)) c = 0
    rw [← homologyMap_comp]
    change (homologyMap (bRF K L ≫
      (biprod.snd : C ⊞ D ⟶ D)) (q + 1)).hom c = 0
    rw [bRF, biprod.lift_snd, homologyMap_neg]
    change -(homologyMap (bN4 inter_subset_right) (q + 1) c) = 0
    change homologyMap (bN4 inter_subset_right) (q + 1) c = 0 at hcL
    rw [hcL, neg_zero]
  have ht := congrArg (fun f => homologyMap f (q + 1))
    (biprod.total : (biprod.fst : C ⊞ D ⟶ C) ≫ biprod.inl +
      (biprod.snd : C ⊞ D ⟶ D) ≫ biprod.inr = 𝟙 _)
  simp only [homologyMap_add, homologyMap_comp, homologyMap_id] at ht
  have he := congrArg (fun f => f v) ht
  change homologyMap (biprod.inl : C ⟶ C ⊞ D) (q + 1)
      (homologyMap (biprod.fst : C ⊞ D ⟶ C) (q + 1) v) +
    homologyMap (biprod.inr : D ⟶ C ⊞ D) (q + 1)
      (homologyMap (biprod.snd : C ⊞ D ⟶ D) (q + 1) v) = v at he
  rw [hvK, hvL, map_zero, map_zero, zero_add] at he
  exact (ShortComplex.moduleCat_exact_iff _).mp
    (aeRq K L hK hL q) c he.symm
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u
namespace Poincare.Topology
attribute [local instance 2000] Submodule.Quotient.module Submodule.module
private theorem aeRj
    (S : ShortComplex (ModuleCat.{u} Int))
    (z w : LinearMap.ker S.g.hom)
    (h : a8x S z = a8x S w) :
    ∃ a : S.X₁, S.f a = z.val - w.val := by
  have he := congrArg S.moduleCatHomologyIso.hom h
  simp only [a8x, Iso.inv_hom_id_apply] at he
  change (Submodule.Quotient.mk z :
    LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) =
      Submodule.Quotient.mk w at he
  obtain ⟨a, ha⟩ := (Submodule.Quotient.eq (LinearMap.range S.moduleCatToCycles)).mp he
  exact ⟨a, congrArg Subtype.val ha⟩
private theorem aeRk
    (S : ShortComplex (CochainComplex (ModuleCat.{u} Int) Nat))
    (hS : S.ShortExact) (C : CochainComplex (ModuleCat.{u} Int) Nat)
    (F : C ⟶ S.X₁) (q : Nat) (hF : IsIso (homologyMap F (q + 1)))
    (z : S.X₃.X q) (hz : S.X₃.d q (q + 1) z = 0) :
    ∃ (b : S.X₂.X q) (gamma : C.X (q + 1)),
      S.g.f q b = z ∧ C.d (q + 1) (q + 2) gamma = 0 ∧
        S.f.f (q + 1) (F.f (q + 1) gamma) = S.X₂.d q (q + 1) b := by
  let := hF
  have hseq (n : Nat) := (shortExact_iff_degreewise_shortExact S).mp hS n
  obtain ⟨b, hb⟩ := (hseq q).moduleCat_surjective_g z
  change S.X₂.X q at b
  change S.g.f q b = z at hb
  have hdb : S.g.f (q + 1) (S.X₂.d q (q + 1) b) = 0 := by
    have hc := congrArg (fun f => f b) (S.g.comm q (q + 1))
    change S.X₃.d q (q + 1) (S.g.f q b) =
      S.g.f (q + 1) (S.X₂.d q (q + 1) b) at hc
    exact hc.symm.trans (by rw [hb, hz])
  obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (hseq (q + 1)).exact (S.X₂.d q (q + 1) b) hdb
  change S.X₁.X (q + 1) at v
  change S.f.f (q + 1) v = S.X₂.d q (q + 1) b at hv
  have aeRl : S.X₁.d (q + 1) (q + 2) v = 0 := by
    apply (hseq (q + 2)).moduleCat_injective_f
    change S.f.f (q + 2) (S.X₁.d (q + 1) (q + 2) v) = S.f.f (q + 2) 0
    have hc := congrArg (fun f => f v) (S.f.comm (q + 1) (q + 2))
    change S.X₂.d (q + 1) (q + 2) (S.f.f (q + 1) v) =
      S.f.f (q + 2) (S.X₁.d (q + 1) (q + 2) v) at hc
    rw [← hc, hv, map_zero]
    exact congrArg (fun f => f b) (S.X₂.d_comp_d q (q + 1) (q + 2))
  have hi : (ComplexShape.up Nat).prev (q + 1) = q :=
    (ComplexShape.up Nat).prev_eq' (show (ComplexShape.up Nat).Rel q (q + 1) from rfl)
  have hk : (ComplexShape.up Nat).next (q + 1) = q + 2 :=
    (ComplexShape.up Nat).next_eq'
      (show (ComplexShape.up Nat).Rel (q + 1) (q + 2) from rfl)
  let skN : LinearMap.ker (S.X₁.sc' q (q + 1) (q + 2)).g.hom := ⟨v, aeRl⟩
  let e := asIso (homologyMap F (q + 1))
  obtain ⟨gamma, kN⟩ := cNP C q (q + 1)
    (q + 2) hi hk
    (e.inv (aHe S.X₁ q (q + 1) (q + 2) hi hk skN))
  have alR : aHe S.X₁ q (q + 1) (q + 2) hi hk skN =
      aHe S.X₁ q (q + 1) (q + 2) hi hk
        (bN3
          ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.up Nat)
            q (q + 1) (q + 2)).map F) gamma) := by
    have he := congrArg e.hom kN
    rw [Iso.inv_hom_id_apply] at he
    exact he.symm.trans (b4b F q (q + 1) (q + 2) hi hk gamma)
  have skO := congrArg (S.X₁.homologyIsoSc' q (q + 1) (q + 2) hi hk).hom alR
  simp only [aHe, Iso.inv_hom_id_apply] at skO
  obtain ⟨lambda, aaY⟩ := aeRj _ _ _ skO
  change S.X₁.d q (q + 1) lambda = v - F.f (q + 1) gamma.val at aaY
  refine ⟨b - S.f.f q lambda, gamma.val, ?_, gamma.property, ?_⟩
  · have hzero := congrArg (fun f => f.f q lambda) S.zero
    change S.g.f q (S.f.f q lambda) = 0 at hzero
    rw [map_sub, hzero, sub_zero, hb]
  · have hc := congrArg (fun f => f lambda) (S.f.comm q (q + 1))
    change S.X₂.d q (q + 1) (S.f.f q lambda) =
      S.f.f (q + 1) (S.X₁.d q (q + 1) lambda) at hc
    rw [map_sub, hc, aaY, map_sub, hv, sub_sub_cancel]
theorem skP
    {X : Type u} [Qb X]
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (q : Nat)
    (z : (atd (K ∪ L)).X q)
    (hz : (atd (K ∪ L)).d q (q + 1) z = 0) :
    ∃ (b : (atd K ⊞ atd L).X q)
      (gamma : (atd (K ∩ L)).X (q + 1)),
      (bVw K L).f q b = z ∧
      (atd (K ∩ L)).d (q + 1) (q + 2) gamma = 0 ∧
      (bRF K L).f (q + 1) gamma =
        (atd K ⊞ atd L).d q (q + 1) b := by
  let F := ao1 (b4a K L)
  let : QuasiIso F := skQ K L hK hL
  have hF : IsIso (homologyMap F (q + 1)) :=
    (quasiIsoAt_iff_isIso_homologyMap F (q + 1)).mp inferInstance
  obtain ⟨b, gamma, hb, kN, fq⟩ := aeRk
    (cXO K L) (emi K L)
    (atd (K ∩ L)) F q hF z hz
  refine ⟨b, gamma, ?_, kN, ?_⟩
  · rw [← kEB]
    exact hb
  · have hf := congrArg (fun f => f.f (q + 1) gamma) (nJx K L)
    exact hf.symm.trans fq
end Poincare.Topology
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits HomologicalComplex Set
universe u
namespace Poincare.Topology
variable {X : Type u} [Qb X]
def gj5 {K L K' L' : Set X}
    (hK : K ⊆ K') (hL : L ⊆ L') :
    cdZ K' L' ⟶ cdZ K L := by
  let S := cdZ K L
  let S' := cdZ K' L'
  let u := aP0 (union_subset_union hK hL)
  let v := biprod.map (aP0 hK) (aP0 hL)
  have huv : u ≫ S.f = S'.f ≫ v := by
    apply biprod.hom_ext
    · simp only [S, S', u, v, cdZ, b8H,
        Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc,
        dwI]
    · simp only [S, S', u, v, cdZ, b8H,
        Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
        dwI]
  let hS' := eGz K' L'
  letI := hS'.epi_g
  have hv : S'.f ≫ (v ≫ S.g) = 0 := by
    rw [← Category.assoc, ← huv, Category.assoc, S.zero, comp_zero]
  exact
    { τ₁ := u
      τ₂ := v
      τ₃ := hS'.exact.desc (v ≫ S.g) hv
      comm₁₂ := huv
      comm₂₃ := (hS'.exact.g_desc (v ≫ S.g) hv).symm }
theorem aeRx
    {K L K' L' : Set X} (hK : K ⊆ K') (hL : L ⊆ L') :
    (gj5 hK hL).τ₃ ≫
        b4a K L =
      b4a K' L' ≫
        aP0 (inter_subset_inter hK hL) := by
  let S' := cdZ K' L'
  let := (eGz K' L').epi_g
  apply (cancel_epi S'.g).mp
  rw [← Category.assoc,
    ← (gj5 hK hL).comm₂₃,
    Category.assoc]
  change (gj5 hK hL).τ₂ ≫
      bZo Kᶜ Lᶜ ≫ b4a K L =
    bZo K'ᶜ L'ᶜ ≫ b4a K' L' ≫
      aP0 (inter_subset_inter hK hL)
  rw [gjQ, gjQ_assoc]
  change biprod.map (aP0 hK) (aP0 hL) ≫
      dLN K L =
    dLN K' L' ≫ aP0 (inter_subset_inter hK hL)
  apply biprod.hom_ext'
  · simp [dLN, dwI]
  · simp [dLN, dwI,
      Preadditive.comp_neg, Preadditive.neg_comp]
def aeRy
    {S T : ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat)} (f : S ⟶ T) :
    fBX T ⟶ fBX S where
  τ₁ := ao1 f.τ₃
  τ₂ := ao1 f.τ₂
  τ₃ := ao1 f.τ₁
  comm₁₂ := by
    change ao1 f.τ₃ ≫ ao1 S.g =
      ao1 T.g ≫ ao1 f.τ₂
    rw [← buJ, ← buJ, f.comm₂₃]
  comm₂₃ := by
    change ao1 f.τ₂ ≫ ao1 S.f =
      ao1 T.f ≫ ao1 f.τ₁
    rw [← buJ, ← buJ, f.comm₁₂]
def aeRz {K L K' L' : Set X}
    (hK : K ⊆ K') (hL : L ⊆ L') :
    cXO K L ⟶ cXO K' L' :=
  (nJy K L).inv ≫
    aeRy (gj5 hK hL) ≫
      (nJy K' L').hom
@[reassoc]
theorem skT
    {K L K' L' : Set X} (hK : K ⊆ K') (hL : L ⊆ L')
    (hKC : IsClosed K) (hLC : IsClosed L)
    (kD6 : IsClosed K') (j8c : IsClosed L') (q : Nat) :
    bN5 K L hKC hLC q ≫
        arR (inter_subset_inter hK hL) (q + 1) =
      arR (union_subset_union hK hL) q ≫
        bN5 K' L' kD6 j8c q := by
  let φ := aeRz hK hL
  let e := eGE K L hKC hLC (q + 1)
  let e' := eGE K' L' kD6 j8c (q + 1)
  have hφ₁ : φ.τ₁ = ao1
      (gj5 hK hL).τ₃ := by
    change (𝟙 _ ≫ ao1
      (gj5 hK hL).τ₃ ≫ 𝟙 _) = _
    simp only [Category.comp_id, Category.id_comp]
  have hφ₃ : φ.τ₃ = bN4 (union_subset_union hK hL) := by
    change (𝟙 _ ≫ bN4
      (union_subset_union hK hL) ≫ 𝟙 _) = _
    simp only [Category.comp_id, Category.id_comp]
  have hn : e.hom ≫ homologyMap φ.τ₁ (q + 1) =
      arR (inter_subset_inter hK hL) (q + 1) ≫ e'.hom := by
    rw [hφ₁]
    change homologyMap (ao1 (b4a K L)) (q + 1) ≫
        homologyMap (ao1
          (gj5 hK hL).τ₃) (q + 1) =
      homologyMap (ao1
          (aP0 (inter_subset_inter hK hL))) (q + 1) ≫
        homologyMap (ao1 (b4a K' L')) (q + 1)
    rw [← homologyMap_comp, ← homologyMap_comp, ← buJ,
      ← buJ, aeRx]
  have hn' : e.inv ≫
      arR (inter_subset_inter hK hL) (q + 1) =
        homologyMap φ.τ₁ (q + 1) ≫ e'.inv := by
    apply (cancel_epi e.hom).mp
    simp only [Iso.hom_inv_id_assoc]
    rw [← Category.assoc, hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hδ := HomologySequence.δ_naturality φ
    (emi K L)
    (emi K' L') q (q + 1) rfl
  change ((emi K L).δ q (q + 1) rfl ≫ e.inv) ≫
      arR (inter_subset_inter hK hL) (q + 1) =
    arR (union_subset_union hK hL) q ≫
      (emi K' L').δ q (q + 1) rfl ≫ e'.inv
  rw [Category.assoc, hn', ← Category.assoc, hδ, hφ₃]
  rfl
end Poincare.Topology
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u
namespace Poincare.Topology
variable {X : Type u} [Qb X]
theorem gke {A B : Set X} (h : A ⊆ B) (n : Nat) :
    LinearMap.range ((ahU A).f n).hom ≤
      LinearMap.range ((ahU B).f n).hom := by
  rintro _ ⟨c, rfl⟩
  exact ⟨(aCF h).f n c,
    congrArg (fun f => f.f n c) (c6Q h)⟩
theorem nKg {K L : Set X} (h : K ⊆ L)
    (q : Nat) (phi : (atd K).X q) :
    (ao1 (agk Lᶜ)).f q
      ((bN4 h).f q phi) =
      (ao1 (agk Kᶜ)).f q phi := by
  have he : bN4 h ≫
      ao1 (agk Lᶜ) =
      ao1 (agk Kᶜ) := by
    rw [bN4, ← buJ,
      bBa]
  exact congrArg (fun f => f.f q phi) he
theorem kEU {U V K L : Set X}
    (hU : U ⊆ V) (hK : K ⊆ L) (p q : Nat)
    (c : (zY X).X (p + q))
    (hcU : c ∈ awu (aPl U Kᶜ) (p + q))
    (hcV : c ∈ awu (aPl V Lᶜ) (p + q))
    (phi : (atd K).X q) :
    (aCF hU).f p (bHu U K p q c hcU phi) =
      bHu V L p q c hcV
        ((bN4 hK).f q phi) := by
  let := cNN V
  apply (ModuleCat.mono_iff_injective ((ahU V).f p)).mp inferInstance
  have hcomp := congrArg (fun f => f.f p (bHu U K p q c hcU phi))
    (c6Q hU)
  refine hcomp.trans ?_
  rw [eGM, eGM,
    nKg]
theorem sl4 (U K : Set X)
    (c : (zY X).X 3)
    (hc : c ∈ awu (aPl U Kᶜ) 3)
    (hdc : (zY X).d 3 2 c ∈
      LinearMap.range ((ahU Kᶜ).f 2).hom)
    (phi : (atd K).X 1) :
    (zY U).d 2 1 (bHu U K 2 1 c hc phi) =
      bHu U K 1 2 c hc ((atd K).d 1 2 phi) := by
  let := cNN U
  apply (ModuleCat.mono_iff_injective ((ahU U).f 1)).mp inferInstance
  have hcomm := congrArg (fun f => f (bHu U K 2 1 c hc phi))
    ((ahU U).comm 2 1)
  change (zY X).d 2 1
    ((ahU U).f 2 (bHu U K 2 1 c hc phi)) =
      (ahU U).f 1
        ((zY U).d 2 1 (bHu U K 2 1 c hc phi)) at hcomm
  rw [← hcomm, eGM, eGM,
    sl5]
  have jw := congrArg (fun f => f phi)
    ((ao1 (agk Kᶜ)).comm 1 2)
  change (aWQ X).d 1 2
    ((ao1 (agk Kᶜ)).f 1 phi) =
      (ao1 (agk Kᶜ)).f 2
        ((atd K).d 1 2 phi) at jw
  rw [jw, g5t Kᶜ 1 1 _ hdc, sub_zero]
theorem sl6 (U K : Set X)
    (c : (zY X).X 3)
    (hc : c ∈ awu (aPl U Kᶜ) 3)
    (hdc : (zY X).d 3 2 c ∈
      LinearMap.range ((ahU Kᶜ).f 2).hom)
    (phi : (atd K).X 2)
    (jw : (atd K).d 2 3 phi = 0) :
    (zY U).d 1 0 (bHu U K 1 2 c hc phi) = 0 := by
  let := cNN U
  apply (ModuleCat.mono_iff_injective ((ahU U).f 0)).mp inferInstance
  have hcomm := congrArg (fun f => f (bHu U K 1 2 c hc phi))
    ((ahU U).comm 1 0)
  change (zY X).d 1 0
    ((ahU U).f 1 (bHu U K 1 2 c hc phi)) =
      (ahU U).f 0
        ((zY U).d 1 0 (bHu U K 1 2 c hc phi)) at hcomm
  rw [← hcomm, eGM, map_zero, nKh]
  have hpull := congrArg (fun f => f phi)
    ((ao1 (agk Kᶜ)).comm 2 3)
  change (aWQ X).d 2 3
    ((ao1 (agk Kᶜ)).f 2 phi) =
      (ao1 (agk Kᶜ)).f 3
        ((atd K).d 2 3 phi) at hpull
  rw [hpull, jw, map_zero, g5t Kᶜ 0 2 _ hdc,
    map_zero, sub_zero]
theorem sl7 (U K : Set X)
    (c : (zY X).X 3)
    (hc : c ∈ awu (aPl U Kᶜ) 3)
    (hdc : (zY X).d 3 2 c ∈
      LinearMap.range ((ahU Kᶜ).f 2).hom)
    (phi : (atd K).X 2) :
    (zY U).d 1 0 (bHu U K 1 2 c hc phi) =
      -bHu U K 0 3 c hc
        ((atd K).d 2 3 phi) := by
  let := cNN U
  apply (ModuleCat.mono_iff_injective ((ahU U).f 0)).mp inferInstance
  have hcomm := congrArg (fun f => f (bHu U K 1 2 c hc phi))
    ((ahU U).comm 1 0)
  change (zY X).d 1 0
    ((ahU U).f 1 (bHu U K 1 2 c hc phi)) =
      (ahU U).f 0
        ((zY U).d 1 0 (bHu U K 1 2 c hc phi)) at hcomm
  rw [← hcomm, eGM, map_neg,
    eGM, nKh]
  have hpull := congrArg (fun f => f phi)
    ((ao1 (agk Kᶜ)).comm 2 3)
  change (aWQ X).d 2 3
    ((ao1 (agk Kᶜ)).f 2 phi) =
      (ao1 (agk Kᶜ)).f 3
        ((atd K).d 2 3 phi) at hpull
  rw [hpull, g5t Kᶜ 0 2 _ hdc, zero_sub]
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u
namespace Poincare.Topology
variable {X : Type u} [Qb X]
theorem slG
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (q : Nat)
    (z : LinearMap.ker ((atd (K ∪ L)).sc' q (q + 1) (q + 2)).g.hom)
    (b : (atd K ⊞ atd L).X (q + 1))
    (hb : (bVw K L).f (q + 1) b = z.val)
    (gamma : LinearMap.ker
      ((atd (K ∩ L)).sc' (q + 1) (q + 2) (q + 3)).g.hom)
    (fq : (bRF K L).f (q + 2) gamma.val =
      (atd K ⊞ atd L).d (q + 1) (q + 2) b) :
    bN5 K L hK hL (q + 1)
        (aHe (atd (K ∪ L))
          q (q + 1) (q + 2) (by simp) (by simp) z) =
      aHe (atd (K ∩ L))
        (q + 1) (q + 2) (q + 3) (by simp) (by simp) gamma := by
  let S := cXO K L
  let hS := emi K L
  let F := ao1 (b4a K L)
  let e := eGE K L hK hL (q + 2)
  let nJZ := bN3
    ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.up Nat)
      (q + 1) (q + 2) (q + 3)).map F) gamma
  have hb' : S.g.f (q + 1) b = z.val := by
    rw [kEB]
    exact hb
  have hf : S.f.f (q + 2) nJZ.val = S.X₂.d (q + 1) (q + 2) b := by
    have h := congrArg (fun f => f.f (q + 2) gamma.val)
      (nJx K L)
    exact h.trans fq
  have he := slH S hS
    q (q + 1) (q + 2) (q + 3) (by simp) rfl (by simp)
    z.val z.property b hb' nJZ.val nJZ.property hf
  have hn := b4b F
    (q + 1) (q + 2) (q + 3) (by simp) (by simp) gamma
  have he' : hS.δ (q + 1) (q + 2) rfl
      (aHe (atd (K ∪ L))
        q (q + 1) (q + 2) (by simp) (by simp) z) =
    e.hom (aHe (atd (K ∩ L))
      (q + 1) (q + 2) (q + 3) (by simp) (by simp) gamma) := he.trans hn.symm
  change e.inv (hS.δ (q + 1) (q + 2) rfl _) = _
  rw [he', Iso.hom_inv_id_apply]
theorem slI
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (n : Nat)
    (z : LinearMap.ker
      ((bYM (aPl U V)).sc' (n + 2) (n + 1) n).g.hom)
    (b : (zY U ⊞ zY V).X (n + 1))
    (hb : (bwN U V).f (n + 1) b = z.val)
    (a : LinearMap.ker ((zY ↥(U ∩ V)).sc' (n + 1) n (n - 1)).g.hom)
    (fq : (bjL U V).f n a.val =
      (zY U ⊞ zY V).d (n + 1) n b) :
    cNk U V hU hV hcover n
        (homologyMap (a8l (aPl U V)) (n + 1)
          (aHe (bYM (aPl U V))
            (n + 2) (n + 1) n (by simp) (by simp) z)) =
      aHe (zY ↥(U ∩ V))
        (n + 1) n (n - 1) (by simp) (by cases n <;> simp) a := by
  let S := dgs U V
  let hS := dH5 U V
  let e := e6M U V hU hV hcover (n + 1)
  change hS.δ (n + 1) n rfl (e.inv (e.hom _)) = _
  rw [Iso.hom_inv_id_apply]
  exact slH S hS
    (n + 2) (n + 1) n (n - 1) (by simp) rfl (by cases n <;> simp)
    z.val z.property b hb a.val a.property fq
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex Set Metric
open scoped Topology
universe u v
namespace Poincare.Topology
theorem g4E
    {X : Type u} {Y : Type v} [Qb X] [Qb Y]
    [T2Space X] [T2Space Y] (e : Qz X Y) {K L : Set X}
    (hK : Qh K) (hL : Qh L) (hKs : K ⊆ e.source)
    (hLs : L ⊆ e.source) (hLK : L ⊆ K) (n : Nat)
    (h : IsIso (ahH (image_mono (f := e) hLK) n)) :
    IsIso (ahH hLK n) := by
  let EK := gj9 e K hK hKs n
  let EL := gj9 e L hL hLs n
  have hr := (ConcreteCategory.isIso_iff_bijective
    (ahH (image_mono (f := e) hLK) n)).mp h
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b hab
    apply EK.injective
    apply hr.injective
    rw [← kER e hK hL hKs hLs hLK n a,
      ← kER e hK hL hKs hLs hLK n b, hab]
  · intro b
    obtain ⟨c, hc⟩ := hr.surjective (EL b)
    refine ⟨EK.symm c, EL.injective ?_⟩
    rw [kER e hK hL hKs hLs hLK n,
      LinearEquiv.apply_symm_apply]
    exact hc
theorem g4D
    {X : Type u} [Qb X] [T2Space X]
    (e : Qz X (Qa Real (Fin 3)))
    (x : X) (hx : x ∈ e.source) :
    ∃ K U : Set X, Qh K ∧ IsOpen U ∧ x ∈ U ∧ ∃ hUK : U ⊆ K,
      Nonempty (Int ≃ₗ[Int] aiG K 3) ∧
      ∀ y : X, ∀ hy : y ∈ U,
        IsIso (ahH
          (singleton_subset_iff.mpr (hUK hy)) 3) := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hx))
  let B := closedBall (e x) r
  let K := e.symm '' B
  let U := e.source ∩ e ⁻¹' ball (e x) r
  have hB : Qh B := isCompact_closedBall (e x) r
  have hK : Qh K := hB.image_of_continuousOn (e.symm.continuousOn.mono hball)
  have hKs : K ⊆ e.source := by
    rintro y ⟨z, hz, rfl⟩
    exact e.map_target (hball hz)
  have heK : e '' K = B := by
    apply subset_antisymm
    · rintro z ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      simpa only [e.right_inv (hball hw)] using hw
    · intro z hz
      exact ⟨e.symm z, ⟨z, hz, rfl⟩, e.right_inv (hball hz)⟩
  have hU : IsOpen U := e.isOpen_inter_preimage isOpen_ball
  have hxU : x ∈ U := ⟨hx, mem_ball_self hr⟩
  have hUK : U ⊆ K := by
    intro y hy
    exact ⟨e y, ball_subset_closedBall hy.2, e.left_inv hy.1⟩
  have hconv : Convex Real (e '' K) := by
    rw [heK]
    exact convex_closedBall (e x) r
  have himage : Qh (e '' K) := by
    rw [heK]
    exact hB
  have hex : e x ∈ e '' K := mem_image_of_mem e (hUK hxU)
  let eZ : aiG K 3 ≃ₗ[Int] Int :=
    (gj9 e K hK hKs 3).trans
      ((aeU6 (e '' K) himage hconv (e x)
        hex).toLinearEquiv.trans
        ULift.moduleEquiv)
  refine ⟨K, U, hK, hU, hxU, hUK, ⟨eZ.symm⟩, ?_⟩
  intro y hy
  apply g4E e hK isCompact_singleton hKs
    (singleton_subset_iff.mpr hy.1) (singleton_subset_iff.mpr (hUK hy)) 3
  have hi := i5e (e '' K) himage hconv
    (e y) (mem_image_of_mem e (hUK hy)) 3
  have himg (S : Set (Qa Real (Fin 3))) (hS : S ⊆ e '' K)
      (m1j : S = {e y}) : IsIso (ahH hS 3) := by
    subst S
    exact hi
  exact himg _ _ image_singleton
theorem fzy
    {X : Type u} [Qb X] [T2Space X]
    [Qd (Qa Real (Fin 3)) X] :
    Nonempty (g0L X 3) := by
  classical
  choose K U hK hU hxU hUK hb hr using fun x : X =>
    g4D (chartAt (Qa Real (Fin 3)) x) x
      (mem_chart_source _ x)
  exact ⟨{ support := K
           baseSet := U
           isOpen_baseSet := hU
           diE := hxU
           d03 := hUK
           basis := fun x => Classical.choice (hb x)
           smU := hr }⟩
theorem eyw
    {X : Type u} [Qb X] [T2Space X]
    [Qd (Qa Real (Fin 3)) X]
    [Jb X] (x0 : X) :
    ∃ omega : ∀ x : X, aiG ({x} : Set X) 3,
      (∀ x : X, ∃ e : Int ≃ₗ[Int] aiG ({x} : Set X) 3,
        e 1 = omega x) ∧
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∃ b : aiG U 3,
          ∀ y : X, ∀ hy : y ∈ U,
            ahH (singleton_subset_iff.mpr hy) 3 b = omega y := by
  let : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (Qa Real (Fin 3)) X
  obtain ⟨A⟩ := fzy (X := X)
  exact A.aeU7 x0
end Poincare.Topology
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {X Y : Type u} [Qb X] [Qb Y]
theorem e6N [T2Space Y]
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (K : Compacts X) (q : Nat) :
    IsIso (homologyMap (aFZ f hf.injective (K : Set X)) q) := by
  let R := Set.range f
  let e : X ≃ₜ R := hf.isEmbedding.toHomeomorph
  let A : Set R := (Subtype.val : R → Y) ⁻¹' (f '' (K : Set X))ᶜ
  have hA (x : X) : x ∈ (K : Set X)ᶜ ↔ e x ∈ A := by
    change x ∉ (K : Set X) ↔ f x ∉ f '' (K : Set X)
    constructor
    · intro hx
      rintro ⟨y, hy, hxy⟩
      exact hx (hf.injective hxy ▸ hy)
    · intro hx hxK
      exact hx ⟨x, hxK, rfl⟩
  let E := eWt e (K : Set X)ᶜ A hA
  let i := bpP (f '' (K : Set X)) R
  have heq : aFZ f hf.injective (K : Set X) = E.hom ≫ i := by
    apply (cancel_epi (agk (K : Set X)ᶜ)).mp
    rw [eFr, ← Category.assoc,
      gKM, Category.assoc]
    change _ = aju.map (TopCat.ofHom (e : C(X, R))) ≫
      agk A ≫ bbD (f '' (K : Set X))ᶜ R
    rw [bRv, ← Category.assoc,
      ahU, ← Functor.map_comp]
    rfl
  have hi : IsIso (homologyMap i q) := by
    apply sm3 (f '' (K : Set X)) R
      (K.isCompact.image f.continuous).isClosed hf.isOpen_range ?_ q
    exact Set.image_subset_range f (K : Set X)
  let := hi
  rw [heq, homologyMap_comp]
  have hE : IsIso (homologyMap E.hom q) := by
    change IsIso ((homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) q).map E.hom)
    infer_instance
  infer_instance
end Poincare.Topology
end
end
section
set_option autoImplicit true
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators
namespace Poincare.Analysis.Elliptic
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem aenh
    {O : Set E} (hO : IsOpen O) [IsFiniteMeasure (volume.restrict O)]
    {F G : Fin d → E → ℝ} {f g u v φ : E → ℝ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict O))
    (hG : ∀ i, MemLp (G i) 2 (volume.restrict O))
    (hf : MemLp f 2 (volume.restrict O)) (hg : MemLp g 2 (volume.restrict O))
    (nAU : ∀ ψ : E → ℝ, Qm ℝ (⊤ : ℕ∞) ψ → Qk ψ →
      tsupport ψ ⊆ O → (∀ x, 0 ≤ ψ x) →
      (∫ x in O, ∑ i, F i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) ≤
        ∫ x in O, f x * ψ x)
    (nAV : ∀ ψ : E → ℝ, Qm ℝ (⊤ : ℕ∞) ψ → Qk ψ →
      tsupport ψ ⊆ O → (∀ x, 0 ≤ ψ x) →
      (∫ x in O, ∑ i, G i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) ≤
        ∫ x in O, g x * ψ x)
    {A B ε : ℝ≥0} (hu : Jd A u O) (hv : Jd B v O)
    (zL : ∀ x ∈ O, |u x - v x| ≤ ε)
    (hφ : Qm ℝ (⊤ : ℕ∞) φ) (hφc : Qk φ)
    (hφO : tsupport φ ⊆ O) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfC : ∀ x ∈ O, |f x| ≤ C) (hgC : ∀ x ∈ O, |g x| ≤ C)
    (hFC : ∀ i x, x ∈ O → |F i x| ≤ C)
    (hGC : ∀ i x, x ∈ O → |G i x| ≤ C)
    (hdφ : ∀ i x, x ∈ O → |fderiv ℝ φ x (EuclideanSpace.single i 1)| ≤ D) :
    (∫ x in O, φ x * ∑ i, (G i x - F i x) *
      (fderiv ℝ u x (EuclideanSpace.single i 1) -
        fderiv ℝ v x (EuclideanSpace.single i 1))) ≤
      4 * ε * C * (1 + (d : ℝ) * D) * volume.real O := by
  let w := fun x => v x - u x + (ε : ℝ)
  let z := fun x => u x - v x + (ε : ℝ)
  let dp := fun i x => fderiv ℝ φ x (EuclideanSpace.single i 1)
  have a8M (x) (hx : x ∈ O) : |w x| ≤ 2 * ε := by
    have h := abs_le.mp (zL x hx)
    dsimp only [w]
    exact abs_le.mpr ⟨by linarith [ε.coe_nonneg], by linarith⟩
  have bXe (x) (hx : x ∈ O) : |z x| ≤ 2 * ε := by
    have h := abs_le.mp (zL x hx)
    dsimp only [z]
    exact abs_le.mpr ⟨by linarith [ε.coe_nonneg], by linarith⟩
  have hw : MemLp w ∞ (volume.restrict O) := by
    apply memLp_top_of_bound
      (((hv.continuousOn.sub hu.continuousOn).add continuousOn_const).aestronglyMeasurable
        hO.measurableSet) (2 * (ε : ℝ))
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    exact (Real.norm_eq_abs _).symm ▸ a8M x hx
  have hz : MemLp z ∞ (volume.restrict O) := by
    apply memLp_top_of_bound
      (((hu.continuousOn.sub hv.continuousOn).add continuousOn_const).aestronglyMeasurable
        hO.measurableSet) (2 * (ε : ℝ))
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    exact (Real.norm_eq_abs _).symm ▸ bXe x hx
  have hp : MemLp φ ∞ (volume.restrict O) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict O
  have hdp (i) : MemLp (dp i) ∞ (volume.restrict O) := by
    have h := (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply
      (contDiff_const (c := EuclideanSpace.single i (1 : ℝ)))
    exact (h.continuous.memLp_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) _)).restrict O
  let R₁ := fun x => f x * (φ x * w x)
  let R₂ := fun x => g x * (φ x * z x)
  let bd := fun x => ∑ i, (w x * F i x + z x * G i x) * dp i x
  have hwp : MemLp (fun x => φ x * w x) ∞ (volume.restrict O) := hw.mul' hp
  have hzp : MemLp (fun x => φ x * z x) ∞ (volume.restrict O) := hz.mul' hp
  have hR₁ : MemLp R₁ 2 (volume.restrict O) := hwp.mul' hf
  have hR₂ : MemLp R₂ 2 (volume.restrict O) := hzp.mul' hg
  have hbd : MemLp bd 2 (volume.restrict O) := by
    apply memLp_finsetSum
    intro i _
    have fO : MemLp (fun x => w x * F i x) 2 (volume.restrict O) := (hF i).mul' hw
    have kJ : MemLp (fun x => z x * G i x) 2 (volume.restrict O) := (hG i).mul' hz
    exact (hdp i).mul' (fO.add kJ)
  have hR := (hR₁.add hR₂).sub hbd
  have hbound : (∫ x in O, R₁ x + R₂ x - bd x) ≤
      4 * ε * C * (1 + (d : ℝ) * D) * volume.real O := by
    have h := integral_mono_ae (hR.integrable (by norm_num))
      (integrable_const (4 * (ε : ℝ) * C * (1 + (d : ℝ) * D))) ?_
    · simpa only [Pi.sub_apply, Pi.add_apply, integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
        mul_comm] using h
    · filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
      exact aem5 ε.coe_nonneg hC hD
        (hfC x hx) (hgC x hx) (fun i => hFC i x hx) (fun i => hGC i x hx)
        (fun i => hdφ i x hx) (by rw [abs_of_nonneg (hφ0 x)]; exact hφ1 x)
        (a8M x hx) (bXe x hx)
  have aqc := ad7a hO hF hG hf hg nAU nAV
    hu hv zL hφ hφc hφO hφ0 hφ1
  change _ ≤ (∫ x in O, R₁ x) + (∫ x in O, R₂ x) - ∫ x in O, bd x at aqc
  have hsum : IntegrableOn (fun x => R₁ x + R₂ x) O :=
    (hR₁.integrable (by norm_num)).add (hR₂.integrable (by norm_num))
  rw [integral_sub hsum (hbd.integrable (by norm_num)),
    integral_add (hR₁.integrable (by norm_num)) (hR₂.integrable (by norm_num))] at hbound
  exact aqc.trans hbound
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory
open scoped ENNReal
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.bR5
open Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Sobolev.Euclidean
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem kLM
    {V : Set E} (hV : IsOpen V) (hVc : Qh (closure V))
    {p : Fin d → E → ℝ} (hp : ∀ i, MemLp (p i) 2 volume)
    {h₀ : ℝ} (hh₀ : 0 < h₀) {C : Fin d → ℝ}
    (hbound : ∀ k : Fin d, ∀ h : ℝ, h ≠ 0 → |h| ≤ h₀ →
      (∫ x in V, ∑ i, oI k h (p i) x ^ 2) ≤ C k)
    (i k : Fin d) :
    ∃ q : E → ℝ, MemLp q 2 (volume.restrict V) ∧
      aaK k q (p i) V ∧
      eLpNorm q 2 (volume.restrict V) ≤ ENNReal.ofReal (Real.sqrt (C k)) := by
  have hb (h : ℝ) (hh : 0 < |h|) (hle : |h| ≤ h₀) :
      eLpNorm (oI k h (p i)) 2 (volume.restrict V) ≤
        ENNReal.ofReal (Real.sqrt (C k)) := by
    have hq (j : Fin d) := (b35 k h (hp j)).restrict V
    have hsq (j : Fin d) : Integrable (fun x => oI k h (p j) x ^ 2)
        (volume.restrict V) := by
      simpa only [pow_two, Pi.mul_def] using (hq j).integrable_mul (hq j)
    apply i9Z (hq i)
    apply le_trans _ (hbound k h (abs_pos.mp hh) hle)
    apply integral_mono (hsq i)
      (integrable_finsetSum _ (fun j _ => hsq j))
    intro x
    exact Finset.single_le_sum (fun j _ => sq_nonneg (oI k h (p j) x))
      (Finset.mem_univ i)
  exact nAN isOpen_univ hV hVc hh₀
    (subset_univ _) (by simpa using hp i) k (Real.sqrt_nonneg (C k)) hb
theorem aenF
    {V : Set E} (hV : IsOpen V) (hVc : Qh (closure V))
    {p : Fin d → E → ℝ} (hp : ∀ i, MemLp (p i) 2 volume)
    (diN : ∀ i, Qm ℝ 1 (p i))
    {h₀ : ℝ} (hh₀ : 0 < h₀) {C : Fin d → ℝ}
    (hbound : ∀ k : Fin d, ∀ h : ℝ, h ≠ 0 → |h| ≤ h₀ →
      (∫ x in V, ∑ i, oI k h (p i) x ^ 2) ≤ C k)
    (i k : Fin d) :
    MemLp (fun x => fderiv ℝ (p i) x (EuclideanSpace.single k 1)) 2
        (volume.restrict V) ∧
      eLpNorm (fun x => fderiv ℝ (p i) x (EuclideanSpace.single k 1)) 2
        (volume.restrict V) ≤ ENNReal.ofReal (Real.sqrt (C k)) := by
  obtain ⟨q, hq, aaj, hnorm⟩ :=
    kLM hV hVc hp hh₀ hbound i k
  have aenG := aaK.of_contDiff (i := k) hV (diN i)
  have hcont : Ql (fun x => fderiv ℝ (p i) x (EuclideanSpace.single k 1)) :=
    ((diN i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have heq := aaK.ae_eq hV aaj aenG
    (hq.locallyIntegrable (by norm_num))
    (hcont.locallyIntegrable.mono_measure Measure.restrict_le_self)
  refine ⟨hq.ae_eq heq, ?_⟩
  rw [← eLpNorm_congr_ae heq]
  exact hnorm
theorem aenH
    {V : Set E} (hV : IsOpen V) (hVc : Qh (closure V))
    {p : Fin d → E → ℝ} (hp : ∀ i, MemLp (p i) 2 volume)
    (diN : ∀ i, Qm ℝ 1 (p i))
    {h₀ : ℝ} (hh₀ : 0 < h₀) {C : Fin d → ℝ} (hC : ∀ k, 0 ≤ C k)
    (hbound : ∀ k : Fin d, ∀ h : ℝ, h ≠ 0 → |h| ≤ h₀ →
      (∫ x in V, ∑ i, oI k h (p i) x ^ 2) ≤ C k)
    (i k : Fin d) :
    (∫ x in V, (fderiv ℝ (p i) x (EuclideanSpace.single k 1)) ^ 2) ≤ C k := by
  obtain ⟨hm, hn⟩ := aenF
    hV hVc hp diN hh₀ hbound i k
  have hn' := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hn
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hn'
  rw [← cYk hm, ← Real.sq_sqrt (hC k)]
  exact (sq_le_sq₀ ENNReal.toReal_nonneg (Real.sqrt_nonneg _)).mpr hn'
theorem aenE
    [NeZero d] {Ω V : Set E} (B : aOi.apg d Ω)
    (hV : IsOpen V) {u f : E → ℝ} {p : Fin d → E → ℝ}
    (hu : MemLp u 2 volume) (hf : MemLp f 2 volume)
    (hp : ∀ i, MemLp (p i) 2 volume)
    (diN : ∀ i, Qm ℝ 1 (p i))
    (hw : ∀ i, aaK i (p i) u univ)
    (hF : ∀ j, MemLp (fun x => ∑ i : Fin d, B.a x i j * p i x) 2 volume)
    (heq : ∀ φ : E → ℝ, Qm ℝ (⊤ : ℕ∞) φ → Qk φ →
      tsupport φ ⊆ V →
      (∫ x in V, ∑ j : Fin d,
        (∑ i : Fin d, B.a x i j * p i x) *
          fderiv ℝ φ x (EuclideanSpace.single j 1)) = ∫ x in V, f x * φ x)
    {η : E → ℝ} (hη : Qm ℝ (⊤ : ℕ∞) η) (hηc : Qk η)
    (a1o : range η ⊆ Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (hDη : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' Ω'' : Set E} (hΩ' : IsOpen Ω') (e7u : closure Ω' ⊆ Ω)
    (eGf : Qh (closure Ω')) (giK : Ω' ⊆ V)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hthick : ∀ {h : ℝ}, |h| ≤ R₀ → Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (bbM : ∀ x ∈ Ω'', η x = 1)
    (fA0 : IsOpen Ω'') (aenI : Qh (closure Ω'')) (i k : Fin d) :
    (∫ x in Ω'', (fderiv ℝ (p i) x (EuclideanSpace.single k 1)) ^ 2) ≤
      (2 * dkf B N eGf k / B.lam) *
        ((∫ x in Ω', ∑ i : Fin d, (p i x) ^ 2) +
          (∫ x in Ω', (u x) ^ 2) + (∫ x in Ω', (f x) ^ 2)) := by
  let energy : ℝ := (∫ x in Ω', ∑ i : Fin d, (p i x) ^ 2) +
    (∫ x in Ω', (u x) ^ 2) + (∫ x in Ω', (f x) ^ 2)
  have zQ : 0 ≤ energy := by
    dsimp [energy]
    positivity
  apply aenH fA0 aenI hp
    diN hR₀ (C := fun k =>
      (2 * dkf B N eGf k / B.lam) * energy) ?_ ?_ i k
  · intro k
    exact mul_nonneg (div_nonneg
      (mul_nonneg (by norm_num) (jhK B hN eGf k))
      B.cOD.le) zQ
  · intro k h hh rYn
    have aWf := nUk B hV hu hf hp hw hF heq
      hη hηc a1o hN hDη hΩ' e7u eGf giK hR₀ hthick bbM
      fA0.measurableSet k hh rYn
    rw [mul_comm (B.lam / 2)] at aWf
    have h' := (le_div_iff₀
      (div_pos B.cOD (by norm_num : (0 : ℝ) < 2))).mpr aWf
    calc
      _ ≤ dkf B N eGf k * energy / (B.lam / 2) := h'
      _ = _ := by rw [div_div_eq_mul_div]; ring
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
open Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Sobolev.Euclidean
namespace Poincare.Analysis.Elliptic.Iteration
variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)
omit [NeZero n] in
theorem aesV
    {O : Set E} (hO : IsOpen O) {m : ℕ}
    {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, Qm ℝ ∞ (fun x => A x i j))
    {p : Fin n → E → ℝ} {q : Fin n → Fin n → E → ℝ} {g : E → ℝ}
    (hp : ∀ j, bxC m (p j) O)
    (hq : ∀ i j, bxC m (q i j) O)
    (hg : bxC m g O) (k : Fin n) :
    bxC m (euN A p q g k) O := by
  apply hg.add
  apply bxC.sum hO Finset.univ
  intro i _
  apply bxC.sum hO Finset.univ
  intro j _
  exact ((hq i j).nFl (aF7 (hA i j) k)).add
    ((hp j).nFl (aF7 (aF7 (hA i j) k) i))
theorem nU6 (k : ℕ)
    {O : Set E} (hO : IsOpen O)
    {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, Qm ℝ ∞ (fun x => A x i j))
    (hpos : ∀ x ∈ O, (A x).PosDef)
    {u f : E → ℝ} {p : Fin n → E → ℝ}
    (hu : MemLp u 2 (volume.restrict O))
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict O))
    (hpartial : ∀ i, aaK i (p i) u O)
    (hf : bxC k f O)
    (heq : bBZ O (b9e A p) f) :
    bxC (k + 2) u O := by
  induction k generalizing O u f p with
  | zero =>
      intro x hx
      apply ad55 hO A u f p
        (fun i j => (hA i j).contDiffOn) hpos
        (fun K _ hKO => hu.mono_measure (Measure.restrict_mono hKO le_rfl))
        (fun i K _ hKO => (hp i).mono_measure (Measure.restrict_mono hKO le_rfl))
        (aesQ hf) hpartial _ hx
      intro φ hφ hφc hφO
      simpa only [b9e, aeK, Finset.sum_mul] using heq φ hφ hφc hφO
  | succ k ih =>
      have nAs := ih hO hpos hu hp hpartial (hf.b4F (Nat.le_succ k)) heq
      intro x hx
      obtain ⟨U, hU, hxU, hUO, huU⟩ := nAs x hx
      obtain ⟨V, hV, hxV, _, hfV⟩ := hf x hx
      let W := U ∩ V
      have hW : IsOpen W := hU.inter hV
      have hWO : W ⊆ O := inter_subset_left.trans hUO
      have huW : ac4 (k + 2) 2 u W :=
        huU.mono_set (by norm_num) hW inter_subset_left
      have hfW : ac4 (k + 1) 2 f W :=
        hfV.mono_set (by norm_num) hW inter_subset_right
      let P : Fin n → E → ℝ := fun i => afg 2 i u W
      let Q : Fin n → Fin n → E → ℝ := fun i j => afg 2 i (P j) W
      let G : Fin n → E → ℝ := fun i => afg 2 i f W
      have hP (i) : ac4 (k + 1) 2 (P i) W := huW.bO8 i
      have hQ (i j) : ac4 k 2 (Q i j) W := (hP j).bO8 i
      have hG (i) : ac4 k 2 (G i) W := hfW.bO8 i
      have hwP (i) : aaK i (P i) u W :=
        aMo huW.aDZ i
      have hwQ (i j) : aaK i (Q i j) (P j) W :=
        aMo (hP j).aDZ i
      have hwG (i) : aaK i (G i) f W :=
        aMo hfW.aDZ i
      have hpP (i) : p i =ᵐ[volume.restrict W] P i :=
        aaK.ae_eq hW ((hpartial i).restrict hW hWO) (hwP i)
          (((hp i).mono_measure (Measure.restrict_mono hWO le_rfl)).locallyIntegrable
            (by norm_num)) ((hP i).memLp.locallyIntegrable (by norm_num))
      have heqW : bBZ W (b9e A P) f :=
        (heq.restrict hWO).kLe (aesL A hpP)
      have bLk i := (hP i).memLp.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have bCh i j := (hQ i j).memLp.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have mXx (i) : bxC (k + 2) (P i) W := by
        apply ih hW (fun y hy => hpos y (hWO hy)) (hP i).memLp
          (fun j => (hQ i j).memLp)
          (aesN hW hwP hwQ bCh i)
        · exact aesV hW hA
            (fun j => g32 hW (hP j).le_succ)
            (fun a b => g32 hW (hQ a b))
            (g32 hW (hG i)) i
        · exact sdO hW i hA bLk bCh
            ((hG i).memLp.locallyIntegrable (by norm_num)) hwQ (hwG i) heqW
      have akj := aesU hW
        (g32 hW (k := 0) huW.memLp) mXx hwP
      obtain ⟨Z, hZ, hxZ, hZW, huZ⟩ := akj x ⟨hxU, hxV⟩
      exact ⟨Z, hZ, hxZ, hZW.trans hWO, huZ⟩
theorem ad6c
    {O : Set E} (hO : IsOpen O)
    {A : E → Matrix (Fin n) (Fin n) ℝ} {c u : E → ℝ} {p : Fin n → E → ℝ}
    (hA : ∀ i j, Qm ℝ ∞ (fun x => A x i j))
    (hpos : ∀ x ∈ O, (A x).PosDef) (hc : Qm ℝ ∞ c)
    (hu : MemLp u 2 (volume.restrict O))
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict O))
    (hpartial : ∀ i, aaK i (p i) u O)
    (heq : bBZ O (b9e A p) (fun x => c x * u x)) :
    ∀ k, bxC k u O := by
  intro k
  induction k with
  | zero => exact g32 hO hu
  | succ k ih =>
      exact (nU6 k hO hA hpos hu hp hpartial
        (ih.nFl hc) heq).b4F (by omega)
end Poincare.Analysis.Elliptic.Iteration
end
end
section
set_option autoImplicit true
noncomputable section
namespace Poincare.ODE.aOT
open Set Metric Function
open scoped ContDiff NNReal
variable {E : Type*} [Qo E] [Jk ℝ E]
  [FiniteDimensional ℝ E]
theorem nLJ
    [Je E]
    {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E}
    (hf : Qm ℝ ∞ (Function.uncurry f)) :
    ∃ (r : ℝ≥0) (ε : ℝ) (_ : 0 < (r : ℝ)) (_ : 0 < ε)
      (Φ : E × ℝ → E),
      bZm f t₀ x₀ r (t₀ - ε) (t₀ + ε) Φ ∧
      ∃ (ρ : ℝ) (T : ℝ), 0 < ρ ∧ 0 < T ∧ (ρ : ℝ) ≤ r ∧ T ≤ ε ∧
        Qp ℝ ∞ Φ
          (Metric.ball x₀ ρ ×ˢ Set.Ioo (t₀ - T) (t₀ + T)) := by
  have bl0 : Qp ℝ 1 (Function.uncurry f) (univ : Set (ℝ × E)) :=
    hf.contDiffOn.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  obtain ⟨rN, εN, hrN, hεN, Φ, hΦ⟩ :=
    aeAO f bl0 t₀ x₀
  have afJV : (0 : ℝ) < rN := hrN
  have aeFE : Qf (fun p : ℝ × E => fderiv ℝ (f p.1) p.2)
      (univ : Set (ℝ × E)) := by
    have h := kDt (f := f)
      (s := (univ : Set ℝ)) (u := (univ : Set E))
      (by rwa [univ_prod_univ]) isOpen_univ isOpen_univ
    rwa [univ_prod_univ] at h
  have nHD : Qf
      (fun q : E × ℝ => (q.2, Φ q))
      (closedBall x₀ rN ×ˢ Icc (t₀ - εN) (t₀ + εN)) :=
    continuousOn_snd.prodMk hΦ.continuousOn
  have aeFF : Qf
      (fun q : E × ℝ => fderiv ℝ (f q.2) (Φ q))
      (closedBall x₀ rN ×ˢ Icc (t₀ - εN) (t₀ + εN)) :=
    aeFE.comp nHD (fun _ _ => mem_univ _)
  have jbu : Qf
      (fun q : E × ℝ => ‖fderiv ℝ (f q.2) (Φ q)‖)
      (closedBall x₀ rN ×ˢ Icc (t₀ - εN) (t₀ + εN)) :=
    continuous_norm.comp_continuousOn aeFF
  have hK : Qh (closedBall x₀ (rN : ℝ) ×ˢ Icc (t₀ - εN) (t₀ + εN)) :=
    (ProperSpace.isCompact_closedBall x₀ rN).prod isCompact_Icc
  have hne : (closedBall x₀ (rN : ℝ) ×ˢ Icc (t₀ - εN) (t₀ + εN)).Nonempty :=
    ⟨⟨x₀, t₀⟩, mem_prod.mpr
      ⟨mem_closedBall_self (by exact_mod_cast le_of_lt hrN),
       mem_Icc.mpr ⟨by linarith, by linarith⟩⟩⟩
  obtain ⟨q₀, afJW, aeFG⟩ := hK.exists_isMaxOn hne jbu
  set c6M := ‖fderiv ℝ (f q₀.2) (Φ q₀)‖
  have nHE : 0 ≤ c6M := norm_nonneg _
  have aeFH : ∀ x ∈ closedBall x₀ (rN : ℝ),
      ∀ τ ∈ Icc (t₀ - εN) (t₀ + εN), ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ c6M := by
    intro x hx τ hτ
    exact aeFG (show (x, τ) ∈ _ from ⟨hx, hτ⟩)
  set a5n : ℝ := min εN (1 / (2 * (c6M + 1)))
  have afJX : 0 < a5n := lt_min hεN (by positivity)
  set bsh : ℝ := a5n / 2
  set aH6 : ℝ := a5n / 4
  set T : ℝ := a5n / 8
  have cqv : 0 < T := by change 0 < a5n / 8; linarith
  have d14 : T < aH6 := by change a5n / 8 < a5n / 4; linarith
  have el9 : aH6 < bsh := by change a5n / 4 < a5n / 2; linarith
  have shU : bsh ≤ εN := by
    change a5n / 2 ≤ εN
    have : a5n ≤ εN := min_le_left _ _
    linarith
  have aeFI : c6M * aH6 < 1 := by
    have afJY : a5n ≤ 1 / (2 * (c6M + 1)) := min_le_right _ _
    have aeFJ : aH6 ≤ 1 / (8 * (c6M + 1)) := by
      change a5n / 4 ≤ 1 / (8 * (c6M + 1))
      have heq : (1 / (2 * (c6M + 1))) / 4 = 1 / (8 * (c6M + 1)) := by
        field_simp; ring
      linarith
    have aeFK : (0 : ℝ) < 8 * (c6M + 1) := by positivity
    calc c6M * aH6 ≤ c6M * (1 / (8 * (c6M + 1))) :=
            mul_le_mul_of_nonneg_left aeFJ nHE
      _ = c6M / (8 * (c6M + 1)) := by ring
      _ ≤ 1 / 8 := by
            rw [div_le_div_iff₀ aeFK (by norm_num : (0 : ℝ) < 8)]
            nlinarith [nHE]
      _ < 1 := by norm_num
  have shV : Icc (t₀ - bsh) (t₀ + bsh) ⊆
      Icc (t₀ - εN) (t₀ + εN) :=
    Icc_subset_Icc (by linarith [shU]) (by linarith [shU])
  set cxN : ℝ≥0 := ⟨(rN : ℝ) / 2, by positivity⟩
  set bEr : ℝ≥0 := ⟨(rN : ℝ) / 4, by positivity⟩
  set ρ : ℝ≥0 := ⟨(rN : ℝ) / 8, by positivity⟩
  set r' : ℝ≥0 := ⟨(rN : ℝ) / 8, by positivity⟩
  have aeFL : 0 < r' := by
    change (0 : ℝ) < (rN : ℝ) / 8; linarith
  have giT : (0 : ℝ) < (ρ : ℝ) := by
    change (0 : ℝ) < (rN : ℝ) / 8; linarith
  have c6N : (ρ : ℝ) < (bEr : ℝ) := by
    change (rN : ℝ) / 8 < (rN : ℝ) / 4; linarith
  have djb : (bEr : ℝ) < (cxN : ℝ) := by
    change (rN : ℝ) / 4 < (rN : ℝ) / 2; linarith
  have djc : (bEr : ℝ) + (r' : ℝ) ≤ (rN : ℝ) := by
    change (rN : ℝ) / 4 + (rN : ℝ) / 8 ≤ (rN : ℝ); linarith
  have d15 : (cxN : ℝ) ≤ (rN : ℝ) := by
    change (rN : ℝ) / 2 ≤ (rN : ℝ); linarith
  have aEJ : ∀ x ∈ closedBall x₀ (cxN : ℝ),
      ∀ τ ∈ Icc (t₀ - bsh) (t₀ + bsh),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ c6M := by
    intro x hx τ hτ
    exact aeFH x (closedBall_subset_closedBall d15 hx) τ (shV hτ)
  have bnV :=
    bZm.aeFM
      hΦ hf cqv d14 el9 nHE aeFI shV
      aeFL c6N djb djc d15 aEJ
  refine ⟨rN, εN, hrN, hεN, Φ, hΦ, (ρ : ℝ), T, giT, cqv, ?_, ?_, bnV⟩
  · change (rN : ℝ) / 8 ≤ (rN : ℝ); linarith
  · change a5n / 8 ≤ εN
    have : a5n ≤ εN := min_le_left _ _
    linarith
end Poincare.ODE.aOT
end
end
section
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PoincareMT.amv
variable {iota : Type*}
def bqk (lambda : iota → NNReal) (k : ℕ) (i : iota) : ℝ :=
  Real.sqrt (1 + (lambda i : ℝ)) ^ k
theorem r8u (lambda : iota → NNReal) (k : ℕ) (i : iota) :
    1 ≤ bqk lambda k i := by
  apply one_le_pow₀
  simpa only [Real.sqrt_one] using
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (lambda i).coe_nonneg :
      (1 : ℝ) ≤ 1 + (lambda i : ℝ))
theorem i9y (lambda : iota → NNReal) (k : ℕ) (i : iota) :
    0 < bqk lambda k i := lt_of_lt_of_le zero_lt_one (r8u lambda k i)
@[simp] theorem afFP (lambda : iota → NNReal) (i : iota) :
    bqk lambda 0 i = 1 := pow_zero _
theorem o9g (lambda : iota → NNReal) (k l : ℕ) (i : iota) :
    bqk lambda (k + l) i = bqk lambda k i * bqk lambda l i :=
  pow_add _ _ _
theorem gBv (lambda : iota → NNReal) (i : iota) :
    bqk lambda 2 i = 1 + (lambda i : ℝ) :=
  Real.sq_sqrt (by positivity)
private theorem ad0e (lambda : iota → NNReal) (k : ℕ) (i : iota) :
    |(bqk lambda k i)⁻¹| ≤ 1 := by
  rw [abs_of_pos (inv_pos.mpr (i9y lambda k i)),
    inv_le_one₀ (i9y lambda k i)]
  exact r8u lambda k i
def aIe (lambda : iota → NNReal) (k : ℕ) : State iota →L[ℝ] State iota :=
  multiplier (fun i => (bqk lambda k i)⁻¹) 1 zero_le_one
    (ad0e lambda k)
@[simp] theorem c80 (lambda : iota → NNReal) (k : ℕ)
    (z : State iota) (i : iota) :
    aIe lambda k z i = (bqk lambda k i)⁻¹ * z i := rfl
theorem fRo (lambda : iota → NNReal) (k : ℕ) :
    Function.Injective (aIe lambda k) := by
  intro z w h
  apply lp.ext
  funext i
  exact mul_left_cancel₀ (inv_ne_zero (i9y lambda k i).ne')
    (congrArg (fun x : State iota => x i) h)
@[simp] theorem afFQ (lambda : iota → NNReal) :
    aIe lambda 0 = ContinuousLinearMap.id ℝ (State iota) := by
  ext z i
  simp
theorem ilb (lambda : iota → NNReal) (k l : ℕ) :
    aIe lambda (k + l) = (aIe lambda k).comp (aIe lambda l) := by
  ext z i
  simp only [c80, o9g, mul_inv_rev, ContinuousLinearMap.comp_apply]
  ring
def eFU (lambda : iota → NNReal) (k : ℕ) (u : State iota) : Prop :=
  Memℓp (fun i => bqk lambda k i * u i) 2
def g3m (lambda : iota → NNReal) (k : ℕ) (u : State iota)
    (hu : eFU lambda k u) : State iota :=
  ⟨fun i => bqk lambda k i * u i, hu⟩
@[simp] theorem ad0f (lambda : iota → NNReal) (k : ℕ) (u : State iota)
    (hu : eFU lambda k u) (i : iota) :
    g3m lambda k u hu i = bqk lambda k i * u i := rfl
theorem fi6 (lambda : iota → NNReal) (k : ℕ) (u : State iota)
    (hu : eFU lambda k u) : aIe lambda k (g3m lambda k u hu) = u := by
  apply lp.ext
  funext i
  simp only [c80, ad0f, ← mul_assoc,
    inv_mul_cancel₀ (i9y lambda k i).ne', one_mul]
theorem ad0g (lambda : iota → NNReal) (k : ℕ) (z : State iota) :
    eFU lambda k (aIe lambda k z) := by
  have heq : (fun i => bqk lambda k i * aIe lambda k z i) = z := by
    funext i
    simp only [c80, ← mul_assoc,
      mul_inv_cancel₀ (i9y lambda k i).ne', one_mul]
  unfold eFU
  rw [heq]
  exact lp.memℓp z
theorem r8v (lambda : iota → NNReal) (k : ℕ) (u : State iota) :
    eFU lambda k u ↔ u ∈ Set.range (aIe lambda k) := by
  constructor
  · intro hu
    exact ⟨g3m lambda k u hu, fi6 lambda k u hu⟩
  · rintro ⟨z, rfl⟩
    exact ad0g lambda k z
theorem v1X [Countable iota] {T : ℝ}
    (hT : 0 ≤ T) (lambda : iota → NNReal) (F : aiB iota T)
    (t : Icc (0 : ℝ) T) :
    aIe lambda 1 (bSt hT lambda F t) = aD0 lambda F t := by
  apply lp.ext
  funext i
  rw [c80, jp5]
  change (Real.sqrt (1 + (lambda i : ℝ)) ^ 1)⁻¹ *
    (Real.sqrt (1 + (lambda i : ℝ)) * aD0 lambda F t i) = _
  rw [pow_one, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
theorem ilf [Countable iota] {T : ℝ}
    (hT : 0 ≤ T) (lambda : iota → NNReal) (F : aiB iota T) :
    ∀ᵐ t ∂aeL T,
      aIe lambda 2 (awD hT lambda F t) = aD0 lambda F t := by
  filter_upwards [kZB hT lambda F] with t ht
  apply lp.ext
  funext i
  rw [c80, gBv, ht i, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]
theorem ad0h (lambda : iota → NNReal) {k l : ℕ} (hkl : k ≤ l)
    {u : State iota} (hu : eFU lambda l u) : eFU lambda k u := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [r8v]
  refine ⟨aIe lambda j (g3m lambda (k + j) u hu), ?_⟩
  rw [← ContinuousLinearMap.comp_apply, ← ilb, fi6]
theorem v3a [Countable iota] {T : ℝ}
    (hT : 0 ≤ T) (lambda : iota → NNReal) (F : aiB iota T)
    {f : ℝ → State iota} (hf : Qf f (Icc (0 : ℝ) T))
    (hF : F =ᵐ[aeL T] f) (Z : C(Icc (0 : ℝ) T, State iota))
    (hZ : ∀ t : Icc (0 : ℝ) T,
      aIe lambda 2 (Z t) = aD0 lambda F t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Qn (aD0 lambda F)
      (f t - (Z ⟨t, ht⟩ - aD0 lambda F t)) (Icc (0 : ℝ) T) t := by
  let dSW : ℝ → State iota := IccExtend hT (Z : Icc (0 : ℝ) T → State iota)
  let H : ℝ → State iota := fun s => f s - (dSW s - aD0 lambda F s)
  have lBL : Ql dSW := Z.continuous.Icc_extend'
  have hH : Qf H (Icc (0 : ℝ) T) :=
    hf.sub (lBL.continuousOn.sub (grX hT (Lp.memLp F) lambda))
  have ad0i (s : Icc (0 : ℝ) T) (i : iota) :
      Z s i = (1 + (lambda i : ℝ)) * aD0 lambda F s i := by
    have h := congrArg (fun u : State iota => (1 + (lambda i : ℝ)) * u i) (hZ s)
    simpa only [c80, gBv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (1 + (lambda i : ℝ)) ≠ 0), one_mul] using h
  have kXM : bsP lambda F =ᵐ[aeL T]
      (fun s => dSW s - aD0 lambda F s) := by
    filter_upwards [dOV hT (Lp.memLp F) lambda,
      ae_restrict_mem measurableSet_Ioc] with s hs hmem
    apply lp.ext
    funext i
    have hsi := Ioc_subset_Icc_self hmem
    change bsP lambda F s i = dSW s i - aD0 lambda F s i
    rw [hs i, show dSW s = Z ⟨s, hsi⟩ from IccExtend_of_mem hT _ hsi, ad0i]
    ring
  have aYO : a2M lambda F =ᵐ[aeL T] H := by
    filter_upwards [dOB hT (Lp.memLp F) lambda,
      kXM, hF] with s hs hgen ayH
    rw [hgen, ayH] at hs
    exact eq_sub_of_add_eq hs
  have kXL : ∀ s ∈ Icc (0 : ℝ) T,
      aD0 lambda F s = dC0 (0 : State iota) H s := by
    intro s hs
    simp only [aD0, dC0, zero_add]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hs.1]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc le_rfl hs.2) aYO] with s hs
    exact hs
  have hd := (ilg (x₀ := (0 : State iota)) hH ht).congr_of_mem
    kXL ht
  simpa only [H, dSW, IccExtend_of_mem hT _ ht] using hd
end PoincareMT.amv
end
end
section
noncomputable section
open Set
open scoped Topology BigOperators
namespace PoincareMT.jvo
variable {ι H : Type*} [Fintype ι] [Qo H] [Jk ℝ H]
  {V : ι → Type*} [∀ i, Qo (V i)] [∀ i, Jk ℝ (V i)]
  [∀ i, Je (V i)]
theorem nzs {S : Set H}
    (P : ∀ i, H → V i) (Q : ∀ i, V i →L[ℝ] H)
    (hlocal : ∀ i, TotallyBounded (P i '' S))
    (dAx : ∀ u ∈ S, (∑ i, Q i (P i u)) = u) : TotallyBounded S := by
  let K : Set (∀ i, V i) := {z | ∀ i, z i ∈ closure (P i '' S)}
  have hK : Qh K :=
    isCompact_pi_infinite (fun i => (hlocal i).closure.isCompact_of_isClosed isClosed_closure)
  let R : (∀ i, V i) → H := fun z => ∑ i, Q i (z i)
  have hR : Ql R :=
    continuous_finsetSum Finset.univ (fun i _ => (Q i).continuous.comp (continuous_apply i))
  apply (hK.image hR).totallyBounded.subset
  intro u hu
  refine ⟨fun i => P i u, ?_, dAx u hu⟩
  intro i
  exact subset_closure ⟨u, hu, rfl⟩
theorem unq [Je H] {S : Set H}
    (P : ∀ i, H → V i) (Q : ∀ i, V i →L[ℝ] H)
    (hlocal : ∀ i, TotallyBounded (P i '' S))
    (dAx : ∀ u ∈ S, (∑ i, Q i (P i u)) = u) : Qh (closure S) :=
  (nzs P Q hlocal dAx).closure.isCompact_of_isClosed
    isClosed_closure
end PoincareMT.jvo
end
end
section
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set TopologicalSpace
namespace PoincareMT.c1P
variable {V H : Type*}
  [Qo V] [Jh ℝ V] [Je V]
  [Qo H] [Jh ℝ H] [Je H]
def eF0 (J : V →L[ℝ] H) (hc : Qx J) (i : a5g J) : V :=
  (Real.sqrt i.1.val)⁻¹ • J.adjoint (eigenvector J hc i)
theorem r80 (J : V →L[ℝ] H) (hc : Qx J)
    (i : a5g J) (v : V) :
    inner ℝ (eF0 J hc i) v =
      (Real.sqrt i.1.val)⁻¹ * inner ℝ (eigenvector J hc i) (J v) := by
  rw [eF0, real_inner_smul_left, J.adjoint_inner_left]
theorem ad1U (J : V →L[ℝ] H) (hc : Qx J)
    (hd : Ji J) (i j : a5g J) :
    inner ℝ (eF0 J hc i) (eF0 J hc j) =
      if i = j then 1 else 0 := by
  classical
  simp only [eF0, real_inner_smul_left, real_inner_smul_right]
  rw [← kBh, kBg, real_inner_smul_right]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, real_inner_self_eq_norm_sq, (i9B J hc).norm_eq_one]
    have hpos := g3o J hc hd i
    have yT := Real.sq_sqrt hpos.le
    have hnz := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
    nlinarith
  · rw [if_neg hij, (i9B J hc).inner_eq_zero hij]
    ring
theorem ad1V (J : V →L[ℝ] H) (hc : Qx J)
    (hd : Ji J) : Orthonormal ℝ (eF0 J hc) := by
  classical
  exact orthonormal_iff_ite.mpr (ad1U J hc hd)
theorem ad1W (J : V →L[ℝ] H) (hc : Qx J)
    (hd : Ji J) (hinj : Function.Injective J) :
    (Submodule.span ℝ (Set.range (eF0 J hc)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro v hv
  change v = 0
  apply hinj
  rw [map_zero]
  apply (aWc J hc hd).repr.injective
  apply lp.ext
  funext i
  simp only [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply, nzU]
  have hz := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (show eF0 J hc i ∈ Set.range (eF0 J hc)
      from ⟨i, rfl⟩)) hv
  rw [r80] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (inv_ne_zero ((Real.sqrt_pos.mpr (g3o J hc hd i)).ne'))
def gBQ (J : V →L[ℝ] H) (hc : Qx J)
    (hd : Ji J) (hinj : Function.Injective J) : HilbertBasis (a5g J) ℝ V :=
  HilbertBasis.mkOfOrthogonalEqBot (ad1V J hc hd)
    (ad1W J hc hd hinj)
@[simp] theorem ad1X (J : V →L[ℝ] H) (hc : IsCompactOperator J)
    (hd : Ji J) (hinj : Function.Injective J) (i : a5g J) :
    gBQ J hc hd hinj i = eF0 J hc i := by
  simp only [gBQ, HilbertBasis.coe_mkOfOrthogonalEqBot]
theorem ad1Y (J : V →L[ℝ] H) (hc : Qx J)
    (hd : Ji J) (hinj : Function.Injective J) (v : V) (i : a5g J) :
    (aWc J hc hd).repr (J v) i =
      Real.sqrt i.1.val * (gBQ J hc hd hinj).repr v i := by
  simp only [HilbertBasis.repr_apply_apply, nzU, ad1X,
    r80]
  rw [← mul_assoc, mul_inv_cancel₀ ((Real.sqrt_pos.mpr (g3o J hc hd i)).ne'),
    one_mul]
theorem ad1q (J : V →L[ℝ] H) (hc : Qx J)
    (hd : Ji J) (hinj : Function.Injective J)
    (z : amv.State (a5g J)) (i : a5g J) :
    (aWc J hc hd).repr (J ((gBQ J hc hd hinj).repr.symm z)) i =
      Real.sqrt i.1.val * z i := by
  rw [ad1Y J hc hd hinj, LinearIsometryEquiv.apply_symm_apply]
theorem ad1r (J : V →L[ℝ] H) (hc : Qx J)
    (hd : Ji J) (hnorm : ‖J‖ ≤ 1) (i : a5g J) :
    Real.sqrt i.1.val * Real.sqrt (1 + (d1F J hc hd hnorm i : ℝ)) = 1 := by
  rw [← Real.sqrt_mul (g3o J hc hd i).le]
  have ad7 : i.1.val * (1 + (d1F J hc hd hnorm i : ℝ)) = 1 := by
    rw [mul_comm]
    exact ad1S i.1.val (g3o J hc hd i)
      (r8W J hc hd hnorm i)
  rw [ad7, Real.sqrt_one]
open amv (aiB)
end PoincareMT.c1P
end
end
section
set_option autoImplicit true
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Canonical
private theorem r9S {n : ℕ} {U V : Set (l9 n)}
    (hVU : V ⊆ U) {u g : l9 n → ℝ} (v : l9 n)
    (hw : ∀ φ : l9 n → ℝ, Qm ℝ ∞ φ → Qk φ →
      tsupport φ ⊆ U → (∫ y in U, φ y * g y) = -(∫ y in U, fderiv ℝ φ y v * u y))
    (φ : l9 n → ℝ) (hφ : Qm ℝ ∞ φ)
    (hφc : Qk φ) (hφV : tsupport φ ⊆ V) :
    (∫ y in V, φ y * g y) = -(∫ y in V, fderiv ℝ φ y v * u y) := by
  have hpair {ψ : l9 n → ℝ} (hψ : tsupport ψ ⊆ V) (a : l9 n → ℝ) :
      (∫ y in V, ψ y * a y) = ∫ y in U, ψ y * a y := by
    calc
      _ = ∫ y, ψ y * a y := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hψ h)), zero_mul])
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hVU (hψ h))), zero_mul])).symm
  rw [hpair hφV, hpair (ψ := fun y => fderiv ℝ φ y v)
    ((tsupport_fderiv_apply_subset ℝ v).trans hφV)]
  exact hw φ hφ hφc (hφV.trans hVU)
private theorem ad4A {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ d : ℝ, 0 < d ∧ ∀ i, d ≤ f i := by
  classical
  have aux (s : Finset ι) : ∃ d : ℝ, 0 < d ∧ ∀ i ∈ s, d ≤ f i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨d, hd, hdf⟩ := ih
      refine ⟨min (f i) d, lt_min (hf i) hd, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hdf j hj)
  simpa using aux Finset.univ
theorem ad4B
    {n k : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {C : Coefficients n} (hC : C.bv3 Set.univ)
    (cFD : ∀ i j, Qk (C.principal i j))
    (c6z : ∀ i, Qk (C.drift i))
    (c6A : Qk C.zeroth)
    {u f : l9 n → ℝ} (hu : MemLp u 2 (volume.restrict U))
    (hf : aOS U k f)
    {g : Fin n → l9 n → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict U))
    (ayH : ∀ φ : l9 n → ℝ, Qm ℝ ∞ φ → Qk φ →
      tsupport φ ⊆ U → (∫ y, u y * C.adjoint φ y) = ∫ y, φ y * f y)
    (aaj : ∀ i (φ : l9 n → ℝ), Qm ℝ ∞ φ →
      Qk φ → tsupport φ ⊆ U →
      (∫ y in U, φ y * g i y) = -(∫ y in U, wW i φ y * u y))
    {z : l9 n} (hz : z ∈ U) {κ : ℝ} (hκ : 0 < κ)
    (aZT : ∀ ξ : Euclid n, κ * ‖ξ‖ ^ 2 ≤
      ∑ i, ∑ j, C.principal i j z * ξ i * ξ j) :
    ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ U ∧
      aOS (ball z r) (k + 2) u ∧
      ∀ i, aOS (ball z r) (k + 1) (g i) := by
  classical
  induction k generalizing U u f g with
  | zero =>
    obtain ⟨r, hr, hrU, T, H, hT, hH, hgw, hTw, hHw⟩ :=
      ad4C hU hC cFD c6z c6A
        hu hf hg ayH aaj hz hκ aZT
    have hbU : ball z r ⊆ U := ball_subset_closedBall.trans hrU
    have hgj (j : Fin n) : aOS (ball z r) 1 (g j) :=
      ⟨(hg j).mono_measure (Measure.restrict_mono hbU le_rfl),
        fun i => H i j, fun i => (hH i j).restrict _, fun i => hHw i j⟩
    exact ⟨r, hr, hrU,
      ⟨hu.mono_measure (Measure.restrict_mono hbU le_rfl), g, hgj, hgw⟩, hgj⟩
  | succ k ih =>
    obtain ⟨R, hR, hRU, huR, hgR⟩ := ih hU hu hf.lower hg ayH aaj hz
    have hbU : ball z R ⊆ U := ball_subset_closedBall.trans hRU
    have r9T (i : Fin n) (φ : l9 n → ℝ) (hφ : Qm ℝ ∞ φ)
        (hφc : Qk φ) (hφR : tsupport φ ⊆ ball z R) :
        (∫ y in ball z R, φ y * g i y) = -(∫ y in ball z R, wW i φ y * u y) :=
      r9S hbU (ajA i) (aaj i) φ hφ hφc hφR
    obtain ⟨hfm, fv, hfv, ad4D⟩ := hf.restrict hbU
    choose A hA hAw using fun j => (hgR j).2
    let H (i j : Fin n) := A j i
    have hHJ (i j : Fin n) : aOS (ball z R) k (H i j) := hA j i
    have hHW (i j : Fin n) (φ : l9 n → ℝ) (hφ : Qm ℝ ∞ φ)
        (hφc : Qk φ) (hφR : tsupport φ ⊆ ball z R) :
        (∫ y in ball z R, φ y * H i j y) =
          -(∫ y in ball z R, wW i φ y * g j y) := hAw j i φ hφ hφc hφR
    let F (j : Fin n) (y : l9 n) := fv j y +
      (∑ a, ∑ b, wW j (C.principal a b) y * H a b y) -
      (∑ a, wW j (C.drift a) y * g a y) - wW j C.zeroth y * u y
    have hFJ (j : Fin n) : aOS (ball z R) k (F j) := by
      have aCM (a b : Fin n) : aOS (ball z R) k
          (fun y => wW j (C.principal a b) y * H a b y) :=
        (hHJ a b).bVZ isOpen_ball
          (aVa (contDiffOn_univ.mp (hC.1 a b)) j)
          ((cFD a b).fderiv_apply ℝ _)
      have bFa (a : Fin n) : aOS (ball z R) k
          (fun y => wW j (C.drift a) y * g a y) :=
        (hgR a).lower.bVZ isOpen_ball
          (aVa (contDiffOn_univ.mp (hC.2.1 a)) j)
          ((c6z a).fderiv_apply ℝ _)
      have hzero : aOS (ball z R) k
          (fun y => wW j C.zeroth y * u y) :=
        (huR.of_le (by omega : k ≤ k + 2)).bVZ isOpen_ball
          (aVa (contDiffOn_univ.mp hC.2.2) j)
          (c6A.fderiv_apply ℝ _)
      exact ((hfv j).add (aOS.sum Finset.univ
        (fun a _ => aOS.sum Finset.univ (fun b _ => aCM a b)))).sub
          (aOS.sum Finset.univ (fun a _ => bFa a)) |>.sub hzero
    have hCR : C.bv3 (ball z R) :=
      ⟨fun i j => (hC.1 i j).mono (subset_univ _),
        fun i => (hC.2.1 i).mono (subset_univ _), hC.2.2.mono (subset_univ _)⟩
    have ad4E (φ : l9 n → ℝ) (hφ : Qm ℝ ∞ φ)
        (hφc : Qk φ) (hφR : tsupport φ ⊆ ball z R) :
        (∫ y, u y * C.adjoint φ y) = ∫ y, φ y * f y :=
      ayH φ hφ hφc (hφR.trans hbU)
    have ad4F (j : Fin n) (φ : l9 n → ℝ) (hφ : Qm ℝ ∞ φ)
        (hφc : Qk φ) (hφR : tsupport φ ⊆ ball z R) :
        (∫ y, g j y * C.adjoint φ y) = ∫ y, φ y * F j y :=
      ad4G isOpen_ball hCR huR.locallyIntegrableOn
        ((hf.restrict hbU).locallyIntegrableOn) (hfv j).locallyIntegrableOn ad4E
        (ajA j) (fun i => (hgR i).locallyIntegrableOn)
        (fun i j => (hHJ i j).locallyIntegrableOn) (hgR j).locallyIntegrableOn
        r9T hHW (r9T j) (ad4D j) hφ hφc hφR
    have hnext (j : Fin n) : ∃ s : ℝ, 0 < s ∧ closedBall z s ⊆ ball z R ∧
        aOS (ball z s) (k + 2) (g j) := by
      obtain ⟨s, hs, hsR, hgj, hHj⟩ := ih isOpen_ball (hgR j).memLp (hFJ j)
        (fun i => (hHJ i j).memLp) (ad4F j) (fun i => hHW i j) (mem_ball_self hR)
      exact ⟨s, hs, hsR, hgj⟩
    choose S hS hSR hSJ using hnext
    obtain ⟨d, hd, hdS⟩ := ad4A S hS
    let s : ℝ := min (R / 2) d
    have hs : 0 < s := lt_min (by positivity) hd
    have hsR : closedBall z s ⊆ ball z R := by
      intro y hy
      exact (mem_closedBall.mp hy).trans_lt
        ((min_le_left (R / 2) d).trans_lt (by linarith))
    have hsU : ball z s ⊆ U := ball_subset_closedBall.trans (hsR.trans hbU)
    have hgS (j : Fin n) : aOS (ball z s) (k + 2) (g j) :=
      (hSJ j).restrict (ball_subset_ball ((min_le_right _ _).trans (hdS j)))
    refine ⟨s, hs, hsR.trans hbU, ?_, hgS⟩
    refine ⟨hu.mono_measure (Measure.restrict_mono hsU le_rfl), g, hgS, ?_⟩
    intro i φ hφ hφc hφs
    exact r9S hsU (ajA i) (aaj i) φ hφ hφc hφs
end Poincare.Analysis.acI.aq7.Interior
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Poincare.Analysis.Sobolev.aPG
open Weak aOi bR5
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem aewj (v : E → ℝ)
    (k : Fin d) (hk : k ≠ 0) (h : ℝ) {x : E} (hx : x ∈ acT d) :
    oI k h ((acT d).indicator v) x = oI k h v x := by
  by_cases hh : h = 0
  · simp [hh]
  have hs : x + h • EuclideanSpace.single k 1 ∈ acT d := by
    simpa [acT, PiLp.add_apply, PiLp.smul_apply, hk.symm] using hx
  simp [a3Y k hh, hx, hs]
theorem kTv
    (B : apg d univ)
    {W V : Set E} (hW : IsOpen W) (hV : IsOpen V)
    (hVc : Qh (closure V)) (hVW : closure V ⊆ W)
    {u f : E → ℝ} {p : Fin d → E → ℝ}
    (hu : aLR 2 u (acT d))
    (hf : MemLp f 2 (volume.restrict (W ∩ acT d)))
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict (acT d)))
    (hw : ∀ i, aaK i (p i) u (acT d))
    (hF : ∀ j, MemLp (fun x => ∑ i : Fin d, B.a x i j * p i x)
      2 (volume.restrict (W ∩ acT d)))
    (heq : ∀ φ : E → ℝ, Qm ℝ (⊤ : ℕ∞) φ → Qk φ →
      tsupport φ ⊆ W ∩ acT d →
      (∫ x in W ∩ acT d, ∑ j : Fin d,
        (∑ i : Fin d, B.a x i j * p i x) *
          fderiv ℝ φ x (EuclideanSpace.single j 1)) =
        ∫ x in W ∩ acT d, f x * φ x) :
    ∀ k : Fin d, k ≠ 0 → ∀ i : Fin d, ∃ q : E → ℝ,
      MemLp q 2 (volume.restrict (V ∩ acT d)) ∧
      aaK k q (p i) (V ∩ acT d) := by
  classical
  obtain ⟨U₀, hU₀, nFH, nFI⟩ := exists_isOpen_superset_and_isCompact_closure hVc
  obtain ⟨U, hU, hVU, sfu⟩ := hVc.exists_isOpen_closure_subset
    ((hW.inter hU₀).mem_nhdsSet.mpr (subset_inter hVW nFH))
  have kFD : closure U ⊆ U₀ := fun x hx => (sfu hx).2
  have hUc : Qh (closure U) :=
    nFI.of_isClosed_subset isClosed_closure (kFD.trans subset_closure)
  have hUW : U ⊆ W := fun x hx => (sfu (subset_closure hx)).1
  obtain ⟨η, hη, hηc, a1o, bbM, hηU, N, hN, hDη⟩ :=
    apg.jhJ hVc hU hVU
  obtain ⟨R, hR, hRU⟩ := hηc.isCompact.exists_cthickening_subset_open hU hηU
  have hVH : IsOpen (V ∩ acT d) := hV.inter ayw
  have fGN : Qh (closure (V ∩ acT d)) :=
    hVc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  let p₀ : Fin d → E → ℝ := fun i => (acT d).indicator (p i)
  have hp₀ (i : Fin d) : MemLp (p₀ i) 2 volume :=
    (memLp_indicator_iff_restrict ayw.measurableSet).mpr (hp i)
  intro k hk i
  obtain ⟨C, _, hC⟩ := aewk B hW hu hf hp hw hF heq
    hη hηc a1o hN hDη hU (subset_univ _) hUc hUW hR
    (fun {h} hh => (Metric.cthickening_mono hh _).trans hRU)
    (fun x hx => bbM x (subset_closure hx)) hV.measurableSet k hk
  let C₀ : ℝ := (C * ((∫ x in U ∩ acT d, ∑ j : Fin d, p j x ^ 2) +
    (∫ x in U ∩ acT d, u x ^ 2) +
    (∫ x in U ∩ acT d, f x ^ 2))) / (B.lam / 2)
  have hbound (h : ℝ) (hh : 0 < |h|) (hle : |h| ≤ R) :
      eLpNorm (oI k h (p₀ i)) 2 (volume.restrict (V ∩ acT d)) ≤
        ENNReal.ofReal (Real.sqrt C₀) := by
    have hq (j : Fin d) := (b35 k h (hp₀ j)).restrict (V ∩ acT d)
    have hsq (j : Fin d) : Integrable (fun x => oI k h (p₀ j) x ^ 2)
        (volume.restrict (V ∩ acT d)) := (hq j).integrable_sq
    apply i9Z (hq i)
    calc
      _ ≤ ∫ x in V ∩ acT d, ∑ j : Fin d, oI k h (p₀ j) x ^ 2 := by
        apply integral_mono (hsq i) (integrable_finsetSum _ (fun j _ => hsq j))
        intro x
        exact Finset.single_le_sum (fun j _ => sq_nonneg (oI k h (p₀ j) x))
          (Finset.mem_univ i)
      _ = ∫ x in V ∩ acT d, ∑ j : Fin d, oI k h (p j) x ^ 2 := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hVH.measurableSet] with x hx
        apply Finset.sum_congr rfl
        intro j _
        rw [show oI k h (p₀ j) x = oI k h (p j) x from
          aewj (p j) k hk h hx.2]
      _ ≤ C₀ := (le_div_iff₀ (div_pos B.cOD (by norm_num))).mpr (by
        simpa only [mul_comm] using hC (abs_pos.mp hh) hle)
  obtain ⟨q, hq, aaj, _⟩ := nAN
    isOpen_univ hVH fGN hR (subset_univ _) (by simpa using hp₀ i)
    k (Real.sqrt_nonneg C₀) hbound
  refine ⟨q, hq, ?_⟩
  intro φ hφ hφc hφs
  calc
    _ = ∫ x in V ∩ acT d, p₀ i x * fderiv ℝ φ x (EuclideanSpace.single k 1) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hVH.measurableSet] with x hx
      simp [p₀, hx.2]
    _ = _ := aaj φ hφ hφc hφs
end Poincare.Analysis.Sobolev.aPG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open PoincareMT
open scoped ContDiff
namespace Poincare.Geometry.avP.aIX
variable {E : Type*} [Qo E] [Jk ℝ E]
  {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem kHS (D : aO g)
    {F W : E → Qa ℝ (Fin n)} {x : E}
    (hF : Qq ℝ ∞ F x) (hW : Qq ℝ ∞ W x) (u v : E) :
    awK D F (fun y => awK D F W y v) x u -
      awK D F (fun y => awK D F W y u) x v =
    D.curvature (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) (W x) := by
  have hFd : DifferentiableAt ℝ F x := hF.differentiableAt (by simp)
  have hWd : DifferentiableAt ℝ W x := hW.differentiableAt (by simp)
  have hdF : Qu ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hdW : Qu ℝ (fderiv ℝ W) x :=
    (hW.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hΓ := D.bEz.differentiable (by simp)
  have hΓF : Qu ℝ (fun y => D.ajw (F y)) x :=
    (hΓ (F x)).comp x hFd
  have hiter (a b : E) :
      awK D F (fun y => awK D F W y b) x a =
        fderiv ℝ (fderiv ℝ W) x a b +
        (fderiv ℝ D.ajw (F x) (fderiv ℝ F x a)
          (fderiv ℝ F x b) (W x) +
        D.ajw (F x) (fderiv ℝ (fderiv ℝ F) x a b) (W x) +
        D.ajw (F x) (fderiv ℝ F x b) (fderiv ℝ W x a)) +
        D.ajw (F x) (fderiv ℝ F x a)
          (fderiv ℝ W x b + D.ajw (F x) (fderiv ℝ F x b) (W x)) := by
    have hleft := hdW.clm_apply (differentiableAt_const b)
    have hright := (hΓF.clm_apply (hdF.clm_apply (differentiableAt_const b))).clm_apply hWd
    simp only [awK]
    rw [fderiv_fun_add hleft hright]
    rw [fderiv_clm_apply hdW (differentiableAt_const b)]
    rw [fderiv_clm_apply (hΓF.clm_apply (hdF.clm_apply (differentiableAt_const b))) hWd]
    rw [fderiv_clm_apply hΓF (hdF.clm_apply (differentiableAt_const b))]
    rw [fderiv_fun_comp x (hΓ (F x)) hFd]
    rw [fderiv_clm_apply hdF (differentiableAt_const b)]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      fderiv_const_apply, zero_apply, map_zero, zero_add]
    abel
  have hcoef (a b c : Qa ℝ (Fin n)) :
      fderiv ℝ (D.aeZ b c) (F x) a =
        fderiv ℝ D.ajw (F x) a b c := by
    change fderiv ℝ (fun y => D.ajw y b c) (F x) a = _
    rw [fderiv_clm_apply ((hΓ (F x)).clm_apply (differentiableAt_const b))
      (differentiableAt_const c)]
    rw [fderiv_clm_apply (hΓ (F x)) (differentiableAt_const b)]
    simp
  have hsF := hF.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  have hsW := hW.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  rw [hiter, hiter, D.bZJ, hcoef, hcoef]
  rw [hsF u v, hsW u v]
  simp only [map_add, ← D.e84]
  abel
end Poincare.Geometry.avP.aIX
end
end
section
noncomputable section
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency false
open PoincareMT
open scoped ContDiff InnerProductSpace Topology
namespace Poincare.Geometry.avP.aIX
variable {m n : ℕ}
  {g : RiemannianMetric n (Qa ℝ (Fin n))}
  {h : RiemannianMetric m (Qa ℝ (Fin m))}
def sza (D : aO g) (D' : aO h)
    (F : Qa ℝ (Fin m) → Qa ℝ (Fin n))
    (x : Qa ℝ (Fin m)) :
    Qa ℝ (Fin m) →ₗ[ℝ] Qa ℝ (Fin m) →ₗ[ℝ]
      Qa ℝ (Fin n) where
  toFun u := {
    toFun := ayE D D' F x u
    map_add' := by
      intro v w
      simp only [ayE, a5a, map_add]
      abel
    map_smul' := by
      intro c v
      simp only [ayE, a5a, map_smul, smul_add, smul_sub]
      rfl }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    change ayE D D' F x (u + v) w =
      ayE D D' F x u w + ayE D D' F x v w
    simp only [ayE, a5a, map_add, add_apply]
    abel
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro v
    change ayE D D' F x (c • u) v =
      c • ayE D D' F x u v
    simp only [ayE, a5a, map_smul, smul_apply,
      smul_add, smul_sub]
def nOV (D : aO g) (D' : aO h)
    (F : Qa ℝ (Fin m) → Qa ℝ (Fin n))
    (x : Qa ℝ (Fin m)) (N : Qa ℝ (Fin n)) :
    Qa ℝ (Fin m) →ₗ[ℝ] Qa ℝ (Fin m) →ₗ[ℝ] ℝ :=
  (sza D D' F x).compr₂ (g.inner (F x) N).toLinearMap
def biu (D : aO g) (D' : aO h)
    (F : Qa ℝ (Fin m) → Qa ℝ (Fin n))
    (x : Qa ℝ (Fin m)) (N : Qa ℝ (Fin n)) :
    Qa ℝ (Fin m) →ₗ[ℝ] Qa ℝ (Fin m) :=
  (show EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ
    from h.inner x).inverse.toLinearMap.comp
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (nOV D D' F x N))
theorem dw1 (D : aO g) (D' : aO h)
    (F : Qa ℝ (Fin m) → Qa ℝ (Fin n))
    (x u v : Qa ℝ (Fin m)) (N : Qa ℝ (Fin n)) :
    h.inner x (biu D D' F x N u) v =
      g.inner (F x) N (ayE D D' F x u v) := by
  have he := congrArg (fun L => L v) ((h.akx x).self_apply_inverse
    (show EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ from
      LinearMap.toContinuousLinearMap (nOV D D' F x N u)))
  exact he
theorem szb (D : aO g) (D' : aO h)
    {F : Qa ℝ (Fin m) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin m)} (hF : Qq ℝ ∞ F x)
    (N : Qa ℝ (Fin n)) (u v : Qa ℝ (Fin m)) :
    h.inner x (biu D D' F x N u) v =
      h.inner x u (biu D D' F x N v) := by
  rw [h.symm x u, dw1, dw1,
    fC1 D D' hF]
theorem kGt
    (D : aO g) (D' : aO h)
    {F : Qa ℝ (Fin m) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin m)} (hF : Qq ℝ ∞ F x)
    {N : Qa ℝ (Fin m) → Qa ℝ (Fin n)}
    (hN : Qu ℝ N x)
    (hNT : ∀ᶠ y in 𝓝 x, ∀ v,
      g.inner (F y) (N y) (fderiv ℝ F y v) = 0)
    (u v : Qa ℝ (Fin m)) :
    h.inner x (biu D D' F x (-N x) u) v =
      g.inner (F x) (awK D F N x u) (fderiv ℝ F x v) := by
  have hzero : (fun y => g.inner (F y) (N y) (fderiv ℝ F y v))
      =ᶠ[𝓝 x] fun _ => 0 := hNT.mono fun _ hy => hy v
  have hc : Qq ℝ ∞ (fun y => fderiv ℝ F y v) x :=
    (hF.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hd := hc.differentiableAt (by simp)
  have hp := d2S D
    (hF.differentiableAt (by simp)) hN hd u
  rw [hzero.fderiv_eq, fderiv_const_apply, zero_apply,
    djL D hF] at hp
  have hn := hNT.self_of_nhds (D'.ajw x u v)
  rw [dw1]
  simp only [map_neg, neg_apply, ayE, map_sub, hn, sub_zero]
  linarith
end Poincare.Geometry.avP.aIX
end
end
section
open Set MeasureTheory TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qv M] [Jc M] [T3Space M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qe (𝓡 (n + 1)) ∞ M]
  (g : RiemannianMetric (n + 1) M)
  {f : M → ℝ} (hf : Qr (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  (U : Opens M)
  (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
theorem g6J
    {a b : ℝ} (hcompact : Qh (f ⁻¹' Icc a b))
    (hKU : f ⁻¹' Icc a b ⊆ U) {h : M → ℝ} (hh : Qf h U) :
    Qf (fun c => ∫ z, h (aai f U c z)
      ∂g.awL hf U hreg c) (Icc a b) := by
  let : Qy M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin (n + 1))) M
  obtain ⟨χ, awy, b8R, bZE, _⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hcompact U.isOpen hKU
  let P := fun x => χ x * h x
  have hPs : tsupport P ⊆ U := tsupport_mul_subset_left.trans bZE
  have hPc : HasCompactSupport P := (show HasCompactSupport (χ : M → ℝ) from b8R).mul_right
  have hP : Ql P :=
    (χ.continuous.continuousOn.mul hh).continuous_of_tsupport_subset U.isOpen hPs
  apply (g.eHh hf U hreg hP hPc hPs).continuousOn.congr
  intro c hc
  apply integral_congr_ae
  filter_upwards [] with z
  have hz : aai f U c z ∈ f ⁻¹' Icc a b := by
    change f (aai f U c z) ∈ Icc a b
    rwa [show f (aai f U c z) = c from z.2]
  simp only [P, awy hz, Pi.one_apply, one_mul]
theorem kG4
    {a b : ℝ} (hcompact : Qh (f ⁻¹' Icc a b))
    (hKU : f ⁻¹' Icc a b ⊆ U) {h : M → ℝ} (hh : Qf h U) :
    (∫ x in f ⁻¹' Icc a b, h x ∂g.e6) =
      ∫ c in Icc a b, ∫ z,
        h (aai f U c z) /
          g.cV (aai f U c z)
            (g.gradient f (aai f U c z))
        ∂g.awL hf U hreg c := by
  let : Qy M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin (n + 1))) M
  obtain ⟨χ, awy, b8R, bZE, _⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hcompact U.isOpen hKU
  let s := fun x => g.cV x (g.gradient f x)
  have hs : Ql s := g.cqP hf
  have hsne (x : M) (hx : x ∈ U) : s x ≠ 0 :=
    ((g.b8S f x).mpr (hreg x hx)).ne'
  let P := fun x => χ x * (h x / s x)
  have hPs : tsupport P ⊆ U := tsupport_mul_subset_left.trans bZE
  have hPc : HasCompactSupport P := (show HasCompactSupport (χ : M → ℝ) from b8R).mul_right
  have hP : Ql P :=
    (χ.continuous.continuousOn.mul (hh.div hs.continuousOn hsne)).continuous_of_tsupport_subset
      U.isOpen hPs
  have aQg (x : M) (hx : x ∈ f ⁻¹' Icc a b) : P x = h x / s x := by
    dsimp only [P]
    rw [awy hx, Pi.one_apply, one_mul]
  calc
    (∫ x in f ⁻¹' Icc a b, h x ∂g.e6) =
        ∫ x in f ⁻¹' Icc a b, P x * s x ∂g.e6 := by
      apply setIntegral_congr_fun (isClosed_Icc.preimage hf.continuous).measurableSet
      intro x hx
      change h x = P x * s x
      rw [aQg x hx, div_mul_cancel₀ _ (hsne x (hKU hx))]
    _ = ∫ c in Icc a b, ∫ z, P (aai f U c z)
        ∂g.awL hf U hreg c :=
      g.kG5 hf U hreg hP hPc hPs a b
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro c hc
      apply integral_congr_ae
      filter_upwards [] with z
      apply aQg
      change f (aai f U c z) ∈ Icc a b
      rwa [show f (aai f U c z) = c from z.2]
end PoincareMT.RiemannianMetric
end
section
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle Topology
set_option backward.isDefEq.respectTransparency false
theorem PoincareMT.dxd.mono
    {n m k : ℕ} {hdim : n=m+k} {M : Type*}
    [Qb M] [T3Space M] [Qv M] [Jc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {δ H η C δ' H' η' C' : ℝ}
    (hb : PoincareMT.dxd n m k hdim M δ H η C)
    (hδ : δ' ≤ δ) (hH : H' ≤ H) (hη : η ≤ η') (hC : C ≤ C') :
    PoincareMT.dxd n m k hdim M δ' H' η' C' := by
  intro g D hc hsec f h hf hh U hunit hpair mD aJw agQ P hP hreg c
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin n)) = m+k) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hdim⟩
  let := ajb (m := m) hP U hreg c
  let := akU (m := m) hP U hreg c
  let L := afj P U c
  let incl := abe P U c
  let gL : PoincareMT.RiemannianMetric m L :=
    PoincareMT.RiemannianMetric.Induced.aOU g incl
      (aF1 (m := m) hP U hreg c)
      (bRL (m := m) hP U hreg c)
  dsimp only
  intro hcompact hconnected hcomplete hdiam adr K hK b4k cee
  have aT8 : ∀ x ∈ U, ∀ i,
      g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1+2*δ := by
    intro x hx i
    exact (hpair x hx i).trans (by linarith)
  have bn2 : ∀ x ∈ U, ∀ i j, i ≠ j →
      |g.inner x (D.gradient (f i) x) (D.gradient (f j) x)| ≤ δ ∧
      |g.inner x (D.gradient (f i) x) (D.gradient (h j) x)| ≤ δ ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (f j) x)| ≤ δ ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (h j) x)| ≤ δ := by
    intro x hx i j hij
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mD x hx i j hij
    exact ⟨h₁.trans hδ,h₂.trans hδ,h₃.trans hδ,h₄.trans hδ⟩
  have dL6 : ∀ x ∈ U, ∀ i v,
      D.k8 (f i) x v v ≤ H*g.inner x v v ∧
      D.k8 (h i) x v v ≤ H*g.inner x v v := by
    intro x hx i v
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hv : 0 ≤ g.inner x v v := by
      change 0 ≤ inner ℝ v v
      exact real_inner_self_nonneg
    exact ⟨(agQ x hx i v).1.trans (mul_le_mul_of_nonneg_right hH hv),
      (agQ x hx i v).2.trans (mul_le_mul_of_nonneg_right hH hv)⟩
  have c7m : ∀ x : L, ∀ y : M, g.edist (incl x) y ≤ ENNReal.ofReal η → y ∈ U :=
    fun x y hxy => adr x y (hxy.trans (ENNReal.ofReal_le_ofReal hη))
  have ht := hb g D hc hsec f h hf hh U hunit aT8 bn2 aJw dL6
    hreg c hcompact hconnected hcomplete hdiam c7m K hK b4k cee
  have hi : 0 ≤ ∫ x, K x ∂gL.e6 := integral_nonneg b4k
  exact ht.trans (mul_le_mul_of_nonneg_right hC (by
    change 0 ≤ 1+∫ x, K x ∂gL.e6
    linarith))
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma szJ (D : aO g) (x : M)
    (u v : Qc (𝓡 n) x) :
    D.jW x u v u v =
      ∑ i, ∑ j, ∑ k, ∑ l,
        D.jW x (g.orthonormalBasis x i) (g.orthonormalBasis x j)
          (g.orthonormalBasis x k) (g.orthonormalBasis x l) *
          g.inner x (g.orthonormalBasis x i) u *
          g.inner x (g.orthonormalBasis x j) v *
          g.inner x (g.orthonormalBasis x k) u *
          g.inner x (g.orthonormalBasis x l) v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hpair (p q y z : Qc (𝓡 n) x) :
      D.jW x p y q z =
        ∑ i, ∑ k, D.jW x (b i) y (b k) z *
          inner ℝ (b i) p * inner ℝ (b k) q := by
    rw [← D.bEt]
    conv_lhs => rw [← b.sum_repr' p, ← b.sum_repr' q]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    simp only [bEt]
    ring
  have hswap (p q y z : Qc (𝓡 n) x) :
      D.jW x p y q z = D.jW x y p z q := by
    rw [D.awa, D.ayW, neg_neg]
  rw [hpair u u v v]
  simp_rw [hswap (b _) (b _) v v, hpair v v (b _) (b _)]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [← hswap (b i) (b k) (b j) (b l)]
  change _ = _ * inner ℝ (b i) u * inner ℝ (b j) v * inner ℝ (b k) u * inner ℝ (b l) v
  ring
theorem aLF
    (D : aO g) (x : M) (yZ : D.aaO x)
    (u v : Qc (𝓡 n) x) : 0 ≤ D.jW x u v u v := by
  let b := g.orthonormalBasis x
  let U := fun i => g.inner x (b i) u
  let V := fun i => g.inner x (b i) v
  let A := fun i j => (U i * V j - V i * U j) / 2
  have hA : dMi _ A := by
    intro i j
    dsimp only [A]
    ring
  have hop := yZ A hA
  unfold bVG at hop
  let R := fun i j k l => D.jW x (b i) (b j) (b k) (b l)
  have heq := Poincare.bY.ad8.jfu R
    (fun i j k l => D.awa x (b i) (b j) (b k) (b l))
    (fun i j k l => D.ayW x (b i) (b j) (b k) (b l)) U V
  have hnonneg : 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * A i j * A k l := by
    change 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * R i j k l at hop
    convert hop using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  dsimp only [A] at hnonneg
  rw [heq] at hnonneg
  rw [D.szJ x u v]
  exact hnonneg
theorem kHZ
    (D : aO g) (x : M) (yZ : D.aaO x)
    (u v : Qc (𝓡 n) x) : 0 ≤ D.oH x u v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply div_nonneg (D.aLF x yZ u v)
  change 0 ≤ inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2
  simpa only [pow_two] using sub_nonneg.mpr (real_inner_mul_inner_self_le u v)
end PoincareMT.aO
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
theorem uc5 (f : aW → M) :
    0 ≤ cfH g f :=
  integral_nonneg (fun _ => Real.sqrt_nonneg _)
theorem cZR :
    MeasurableSet pJ := by
  change MeasurableSet {p : aW |
    0 ≤ p 0 ∧ p 0 ≤ c9 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}
  measurability
theorem aR3 : Qh pJ := by
  have hmap : Ql (fun p : ℝ × ℝ => g8 p.1 p.2) := by
    unfold g8
    fun_prop
  have heq : pJ =
      (fun p : ℝ × ℝ => g8 p.1 p.2) ''
        (Icc 0 c9 ×ˢ Icc (0 : ℝ) 1) := by
    ext z
    constructor
    · intro hz
      refine ⟨(z 0, z 1), ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩, ?_⟩
      ext i
      fin_cases i <;> rfl
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image hmap
theorem dmp :
    volume pJ ≠ (⊤ : ENNReal) :=
  aR3.measure_ne_top
theorem agw.otN (A : agw g c0 c1) : 0 ≤ A.area :=
  uc5 A.map
theorem juq (A : agw g c0 c1) :
    (eqN g c0 c1).Nonempty :=
  ⟨A.area, A, rfl⟩
theorem fJ1 (g : RiemannianMetric n M) (c0 c1 : ℝ → M) :
    BddBelow (eqN g c0 c1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨A, rfl⟩
  exact A.otN
theorem otO (A : agw g c0 c1) :
    0 ≤ aMt g c0 c1 := by
  have hnonempty := juq A
  have hbounded := fJ1 g c0 c1
  apply le_csInf hnonempty
  rintro _ ⟨B, rfl⟩
  exact B.otN
theorem fJ2 (A : agw g c0 c1) :
    aMt g c0 c1 ≤ A.area :=
  csInf_le (fJ1 g c0 c1) ⟨A, rfl⟩
theorem otP (A : agw g c0 c1)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ B : agw g c0 c1,
      B.area < aMt g c0 c1 + epsilon := by
  have hnonempty := juq A
  have hbounded := fJ1 g c0 c1
  obtain ⟨_, ⟨B, rfl⟩, hB⟩ := exists_lt_of_csInf_lt hnonempty
    (show aMt g c0 c1 <
      aMt g c0 c1 + epsilon from lt_add_of_pos_right _ hepsilon)
  exact ⟨B, hB⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.M64
theorem uet {circumference : ℝ}
    (C : oY.a37 circumference) (f : aW → C.Point)
    (hf : Qf f {p : aW | p 1 ∈ Icc (0 : ℝ) 1})
    (hfi : Qg (𝓡 2) (𝓡 1) ∞ f
      {p : aW | p 1 ∈ Ioo (0 : ℝ) 1})
    (hper : ∀ x s, f (g8 (x + c9) s) = f (g8 x s))
    (jG : ∀ x, f (g8 x 0) = C.quotient 0)
    {delta : ℝ} (j4 : ∀ x, f (g8 x 1) = C.quotient delta) :
    ∃ (L : aW → ℝ) (c : ℝ), Ql L ∧
      Qp ℝ ∞ L {p : aW | p 1 ∈ Ioo (0 : ℝ) 1} ∧
      (∀ p, p 1 ∈ Icc (0 : ℝ) 1 → C.quotient (L p) = f p) ∧
      (∀ x, L (g8 x 0) = 0) ∧
      (∀ x, L (g8 x 1) = c) ∧
      (∀ x s, L (g8 (x + c9) s) = L (g8 x s)) ∧
      C.quotient c = C.quotient delta := by
  let := C.chartedSpace
  let R : aW → aW := fun p => g8 (p 0) (max 0 (min 1 (p 1)))
  have hR : Continuous R := by unfold R g8; fun_prop
  have hRm (p : aW) : (R p) 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hRe (p : aW) (hp : p 1 ∈ Icc (0 : ℝ) 1) : R p = p := by
    ext i
    fin_cases i
    · rfl
    · change max 0 (min 1 (p 1)) = p 1
      rw [min_eq_right hp.2, max_eq_right hp.1]
  have hbase : C.quotient 0 = (f ∘ R) (g8 0 0) := by
    rw [Function.comp_apply, hRe _ (by change (0 : ℝ) ∈ Icc 0 1; norm_num)]
    exact (jG 0).symm
  let cov := AddCircle.isCoveringMap_coe circumference
  obtain ⟨L, hL, -⟩ := cov.existsUnique_continuousMap_lifts
    ⟨f ∘ R, hf.comp_continuous hR hRm⟩ (g8 0 0) 0 hbase
  have hquot (p : aW) : C.quotient (L p) = f (R p) := congrFun hL.2 p
  have hq (p : aW) (hp : p 1 ∈ Icc (0 : ℝ) 1) :
      C.quotient (L p) = f p := by rw [hquot, hRe p hp]
  have w8 (s : ℝ) : Ql (fun x => g8 x s) := by
    unfold g8
    fun_prop
  have h0 (x : ℝ) : L (g8 x 0) = 0 := by
    have heq := cov.eq_of_comp_eq (L.continuous.comp (w8 0)) continuous_const
      (show (fun y => (L (g8 y 0) : AddCircle circumference)) =
        (fun _ : ℝ => ((0 : ℝ) : Jf circumference)) from by
          funext y
          exact (hq _ (by change (0 : ℝ) ∈ Icc 0 1; norm_num)).trans (jG y))
      0 hL.1
    exact congrFun heq x
  let c := L (g8 0 1)
  have hc : C.quotient c = C.quotient delta :=
    (hq _ (by change (1 : ℝ) ∈ Icc 0 1; norm_num)).trans (j4 0)
  have h1 (x : ℝ) : L (g8 x 1) = c := by
    have heq := cov.eq_of_comp_eq (L.continuous.comp (w8 1)) continuous_const
      (show (fun y => (L (g8 y 1) : AddCircle circumference)) =
        (fun _ : ℝ => (c : Jf circumference)) from by
          funext y
          exact ((hq _ (by change (1 : ℝ) ∈ Icc 0 1; norm_num)).trans
            (j4 y)).trans hc.symm) 0 rfl
    exact congrFun heq x
  have hLi : Qp ℝ ∞ L {p : aW | p 1 ∈ Ioo (0 : ℝ) 1} := by
    intro p hp
    have hopen : IsOpen {p : aW | p 1 ∈ Ioo (0 : ℝ) 1} :=
      isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous
    have heq : C.quotient ∘ L =ᶠ[𝓝 p] f := by
      filter_upwards [hopen.mem_nhds hp] with q hq'
      exact hq q ⟨hq'.1.le, hq'.2.le⟩
    have hcomp := (hfi.contMDiffAt (hopen.mem_nhds hp)).congr_of_eventuallyEq heq
    exact (contMDiffAt_iff_contDiffAt.mp
      ((C.eLM (L p)).jqR
        (I := 𝓡 2) le_rfl L.continuous.continuousAt hcomp)).contDiffWithinAt
  refine ⟨L, c, L.continuous, hLi, hq, h0, h1, ?_, hc⟩
  have hshift : Ql (fun p : aW =>
      g8 (p 0 + c9) (p 1)) := by unfold g8; fun_prop
  have heq := cov.eq_of_comp_eq (L.continuous.comp hshift) L.continuous
    (show (fun p : aW => (L (g8 (p 0 + c9) (p 1)) :
      Jf circumference)) = (fun p => (L p : Jf circumference)) from by
        funext p
        change C.quotient (L _) = C.quotient (L p)
        rw [hquot, hquot]
        exact hper (p 0) (max 0 (min 1 (p 1))))
    (g8 0 0) (by change L (g8 (0 + c9) 0) = L _; rw [h0, h0])
  intro x s
  exact congrFun heq (g8 x s)
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
private def csW (x : ℝ) : ℝ := max 0 (min c9 x)
private def h7W (s : ℝ) : ℝ := max 0 (min 1 s)
private def d6B (p : aW) : aW :=
  g8 (csW (p 0)) (h7W (p 1))
private theorem guH (x : ℝ) : csW x ∈ Icc 0 c9 := by
  have hP : (0 : ℝ) ≤ c9 := by unfold c9; positivity
  exact ⟨le_max_left _ _, max_le hP (min_le_left _ _)⟩
private theorem ozt (s : ℝ) : h7W s ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private theorem urx (p : aW) : d6B p ∈ pJ := by
  exact ⟨(guH (p 0)).1, (guH (p 0)).2,
    (ozt (p 1)).1, (ozt (p 1)).2⟩
private theorem ozu {p : aW} (hp : p ∈ pJ) :
    d6B p = p := by
  change 0 ≤ p 0 ∧ p 0 ≤ c9 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 at hp
  ext i
  fin_cases i
  · simp [d6B, g8, csW, min_eq_right hp.2.1,
      max_eq_right hp.1]
  · simp [d6B, g8, h7W, min_eq_right hp.2.2.2,
      max_eq_right hp.2.2.1]
theorem ury {circumference : ℝ}
    (C : oY.a37 circumference) (f : aW → C.Point)
    (hf : Qf f pJ)
    (hf1 : Qg (𝓡 2) (𝓡 1) 1 f (interior pJ))
    (L0 : ℝ → ℝ) (hL0 : Ql L0)
    (hzero : ∀ x ∈ Icc (0 : ℝ) c9,
      C.quotient (L0 x) = f (g8 x 0)) :
    ∃ L : aW → ℝ, Ql L ∧
      Qp ℝ 1 L (interior pJ) ∧
      (∀ p ∈ pJ, C.quotient (L p) = f p) ∧
      ∀ x ∈ Icc (0 : ℝ) c9, L (g8 x 0) = L0 x := by
  let := C.chartedSpace
  have hP : (0 : ℝ) ≤ c9 := by unfold c9; positivity
  have bqd : Ql d6B := by
    unfold d6B csW h7W g8
    fun_prop
  have hF : Ql (f ∘ d6B) :=
    hf.comp_continuous bqd urx
  have hbase : C.quotient (L0 0) = (f ∘ d6B) (g8 0 0) := by
    rw [Function.comp_apply, ozu (show g8 0 0 ∈ pJ from
      ⟨le_rfl, hP, le_rfl, zero_le_one⟩)]
    exact hzero 0 ⟨le_rfl, hP⟩
  let cov := AddCircle.isCoveringMap_coe circumference
  obtain ⟨L, hL, -⟩ := cov.existsUnique_continuousMap_lifts
    ⟨f ∘ d6B, hF⟩ (g8 0 0) (L0 0) hbase
  have hquot (p : aW) : C.quotient (L p) = f (d6B p) := congrFun hL.2 p
  have h7X (p : aW) (hp : p ∈ pJ) : C.quotient (L p) = f p := by
    rw [hquot, ozu hp]
  have l7 : Qp ℝ 1 L (interior pJ) := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    apply contMDiffAt_iff_contDiffAt.mp
    apply (C.eLM (L p)).jqR
      (I := 𝓡 2) (m := 1) (by decide) L.continuous.continuousAt
    have iJ : C.quotient ∘ L =ᶠ[𝓝 p] f := by
      filter_upwards [isOpen_interior.mem_nhds hp] with q hq
      exact h7X q (interior_subset hq)
    exact ((hf1 p hp).contMDiffAt (isOpen_interior.mem_nhds hp)).congr_of_eventuallyEq iJ
  have w8 : Ql (fun x : ℝ => g8 x 0) := by
    unfold g8
    fun_prop
  have aTm : Continuous csW := by unfold csW; fun_prop
  have jG : ∀ x, L (g8 x 0) = L0 (csW x) := by
    have heq := cov.eq_of_comp_eq (L.continuous.comp w8) (hL0.comp aTm)
      (show (fun x => (L (g8 x 0) : AddCircle circumference)) =
        (fun x => (L0 (csW x) : Jf circumference)) from by
          funext x
          change C.quotient (L (g8 x 0)) = C.quotient (L0 (csW x))
          rw [hquot]
          simpa only [d6B, g8, Matrix.cons_val_zero,
            Matrix.cons_val_one, h7W, min_eq_right zero_le_one, max_self] using
              (hzero (csW x) (guH x)).symm)
      0 (by simpa [csW, min_eq_right hP] using hL.1)
    exact congrFun heq
  refine ⟨L, L.continuous, l7, h7X, ?_⟩
  intro x hx
  rw [jG]
  simp only [csW, min_eq_right hx.2, max_eq_right hx.1]
theorem urz {circumference : ℝ}
    (C : oY.a37 circumference) (f : aW → C.Point)
    (L : aW → ℝ) (hL : Ql L)
    (hquot : ∀ p ∈ pJ, C.quotient (L p) = f p)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (Lb : ℝ → ℝ) (hLb : Ql Lb)
    (hb : ∀ x ∈ Icc (0 : ℝ) c9,
      C.quotient (Lb x) = f (g8 x s)) :
    ∀ x ∈ Icc (0 : ℝ) c9,
      L (g8 x s) = Lb x + (L (g8 0 s) - Lb 0) := by
  have hP : (0 : ℝ) ≤ c9 := by unfold c9; positivity
  let d := L (g8 0 s) - Lb 0
  have hd : (d : Jf circumference) = 0 := by
    change ((L (g8 0 s) - Lb 0 : ℝ) : Jf circumference) = 0
    rw [AddCircle.coe_sub]
    apply sub_eq_zero.mpr
    exact (hquot _ ⟨le_rfl, hP, hs.1, hs.2⟩).trans (hb 0 ⟨le_rfl, hP⟩).symm
  have aTm : Continuous csW := by unfold csW; fun_prop
  have w8 : Ql (fun x : ℝ => g8 (csW x) s) := by
    unfold g8
    fun_prop
  have heq := (AddCircle.isCoveringMap_coe circumference).eq_of_comp_eq
    (hL.comp w8) ((hLb.comp aTm).add continuous_const)
    (show (fun x => (L (g8 (csW x) s) : AddCircle circumference)) =
      (fun x => ((Lb (csW x) + d : ℝ) : Jf circumference)) from by
        funext x
        rw [AddCircle.coe_add, hd, add_zero]
        exact (hquot _ ⟨(guH x).1, (guH x).2, hs.1, hs.2⟩).trans
          (hb (csW x) (guH x)).symm)
    0 (by simp only [Function.comp_apply, Pi.add_apply, csW,
      min_eq_right hP, max_self]; ring)
  intro x hx
  have h := congrFun heq x
  simpa only [Function.comp_apply, Pi.add_apply, csW,
    min_eq_right hx.2, max_eq_right hx.1] using h
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
namespace PoincareMT.agK
theorem ukJ {Y : Type*} {f g : aW → Y}
    (hf : ∀ x s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      f (g8 (x + c9) s) = f (g8 x s))
    (hg : ∀ x s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      g (g8 (x + c9) s) = g (g8 x s))
    (heq : EqOn f g pJ) :
    EqOn f g {p | p 1 ∈ Icc (0 : ℝ) 1} := by
  intro p hp
  have hP : 0 < c9 := by unfold c9; positivity
  let k : ℤ := ⌊p 0 / c9⌋
  let q := g8 (p 0 - (k : ℝ) * c9) (p 1)
  have hlo : (k : ℝ) * c9 ≤ p 0 :=
    (le_div_iff₀ hP).mp (Int.floor_le (p 0 / c9))
  have hhi : p 0 < ((k : ℝ) + 1) * c9 :=
    (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (p 0 / c9))
  have hq : q ∈ pJ := by
    change 0 ≤ p 0 - (k : ℝ) * c9 ∧
      p 0 - (k : ℝ) * c9 ≤ c9 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1
    exact ⟨by linarith, by nlinarith, hp⟩
  have hfp : Function.Periodic (fun x : ℝ => f (g8 x (p 1))) c9 :=
    fun x => hf x (p 1) hp
  have hgp : Function.Periodic (fun x : ℝ => g (g8 x (p 1))) c9 :=
    fun x => hg x (p 1) hp
  have ju4 : g8 (p 0) (p 1) = p := by
    ext i
    fin_cases i <;> rfl
  have hfq : f q = f p := by
    simpa only [q, ju4] using hfp.sub_int_mul_eq (x := p 0) k
  have hgq : g q = g p := by
    simpa only [q, ju4] using hgp.sub_int_mul_eq (x := p 0) k
  exact hfq.symm.trans ((heq hq).trans hgq)
end PoincareMT.agK
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
noncomputable def bWs (x : ℝ) : q9 :=
  ⟨!₂[Real.cos x, Real.sin x], by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩
section Polygons
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {N : ℕ}
structure eqS (polygon : aO2 g D N) where
  map : Qj q9 M
  eK4 : ∀ x, map (bWs x) = polygon.map x
noncomputable def dmo (polygon : aO2 g D N) : ℝ :=
  ∫ x in (0 : ℝ)..c9,
    g.cV (polygon.map x) (jV (n := n) polygon.map x)
end Polygons
section Families
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {D : aO g} {N : ℕ}
def csF (gamma : yW (M := M))
    (polygon : aO2 g D N) : Prop :=
  ∀ j : Fin N, polygon.vertices j = qo gamma (acv N j)
structure feb (g : RiemannianMetric 3 M)
    (D : aO g)
    (Gamma : Qj abk (yW (M := M)))
    (zeta : ℝ) where
  count : ℕ
  gqK : 0 < count
  polygon : abk → aO2 g D count
  otp : ∀ z, csF (Gamma z) (polygon z)
  boundary : ∀ z, eqS (polygon z)
  ubQ : Ql (fun p : abk × ℝ => (polygon p.1).map p.2)
  ubR : Ql (fun p : abk × q9 => (boundary p.1).map p.2)
  k6o : ∀ z, dmo (polygon z) =
    ∑ j : Fin count, agY count * ((polygon z).side j).speed
  ubS : ∀ z, otq (boundary z).map
  ony : ∀ z, fDC g (Gamma z)
  ubT : ∀ z, Nonempty (eMH g (boundary z).map)
  ubU : ∀ z, BddBelow (h6F g (boundary z).map)
  ubV : ∀ z, 0 ≤ gtT g (boundary z).map
  ubW : ∀ z,
    |gtT g (boundary z).map - als g (Gamma z)| < zeta
  annulus : ∀ z, agw g (qo (Gamma z)) (polygon z).map
  ubX : ∀ z, eqT (annulus z)
  ubY : ∀ z, eqU D (annulus z)
  ubZ : ∀ z, 0 ≤ (annulus z).area ∧ (annulus z).area < zeta
  family : Qj abk (yW (M := M))
  eK3 : a0w family
  homotopic : Gamma.Homotopic family
  eK4 : ∀ z x,
    qo (family z) x = aZx (polygon z) x
  dOn : ∀ z,
    Qr 𝓘(ℝ, ℝ) (𝓡 3) ∞ (qo (family z))
  gqL : Ql (fun p : abk × ℝ =>
    bsK (n := 3) (qo (family p.1)) p.2)
  gqM : Ql (fun p : abk × ℝ =>
    dOm D (qo (family p.1)) p.2)
  kWm : ∀ z, ayZ g (family z) = dmo (polygon z)
  ub0 : ∀ z, fDC g (family z)
  ub3 : ∀ z,
    h6F g (boundary z).map =
      Set.range (fun disk : aok g (family z) => disk.area)
  gqN : ∀ z,
    0 ≤ ayZ g (Gamma z) - ayZ g (family z) ∧
      ayZ g (Gamma z) - ayZ g (family z) < zeta
  eK5 : ∀ z, |als g (family z) - als g (Gamma z)| < zeta
def feb.tou9 {a b : ℝ}
    {F : bY 3 M (Set.Icc a b)}
    {Gamma : Qj abk (yW (M := M))}
    {zeta : ℝ}
    (A : feb (F.metric a) (F.connection a) Gamma zeta) :
    cGY F Gamma zeta where
  count := A.count
  gqK := A.gqK
  polygon := A.polygon
  odE := A.otp
  family := A.family
  eK3 := A.eK3
  homotopic := A.homotopic
  eK4 := A.eK4
  dOn := A.dOn
  gqL := A.gqL
  gqM := A.gqM
  gqN := A.gqN
  eK5 := A.eK5
end Families
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
namespace PoincareMT
theorem ucG
    {b00 b01 b11 s00 s01 s11 : ℝ}
    (h5p : 0 ≤ b00) (h5q : 0 ≤ b11) (eqV : 0 ≤ s00) (eqW : 0 ≤ s11)
    (k6B : b01 ^ 2 ≤ b00 * b11)
    (otB : s01 ^ 2 ≤ s00 * s11) :
    b00 * b11 - b01 ^ 2 ≤
      (b00 + s00) * (b11 + s11) - (b01 + s01) ^ 2 := by
  have hprod : 0 ≤ (b00 * b11 - b01 ^ 2) * (s00 * s11) :=
    mul_nonneg (sub_nonneg.mpr k6B) (mul_nonneg eqV eqW)
  have hsq : 0 ≤ (b00 * s11 - s00 * b11) ^ 2 := sq_nonneg _
  have hsum : 0 ≤ b00 * s11 + s00 * b11 :=
    add_nonneg (mul_nonneg h5p eqW) (mul_nonneg eqV h5q)
  have mD : 2 * b01 * s01 ≤ b00 * s11 + s00 * b11 := by
    nlinarith [hprod, hsq]
  nlinarith
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Topology ENNReal NNReal
namespace PoincareMT
private theorem ucU (p : aW) :
    g8 (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl
theorem otG
    {Y : Type*} [PseudoEMetricSpace Y] {f : aW → Y}
    (aDY : ∀ x s : ℝ,
      f (g8 (x + c9) s) = f (g8 x s))
    {K : ℝ≥0} (zO : Jd K f pJ) (k : ℤ) :
    Jd K f {p | (k : ℝ) * c9 ≤ p 0 ∧
      p 0 ≤ (k : ℝ) * c9 + c9 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1} := by
  let v := g8 ((k : ℝ) * c9) 0
  have heq (p : aW) : f (p - v) = f p := by
    have hp : Function.Periodic (fun x => f (g8 x (p 1))) c9 :=
      fun x => aDY x (p 1)
    have h := hp.int_mul k (p 0 - (k : ℝ) * c9)
    have hpoint : p - v = g8 (p 0 - (k : ℝ) * c9) (p 1) := by
      ext i
      fin_cases i <;> simp [v, g8]
    rw [hpoint]
    simpa only [sub_add_cancel, ucU] using h.symm
  have hmem {p : aW}
      (hp : (k : ℝ) * c9 ≤ p 0 ∧
        p 0 ≤ (k : ℝ) * c9 + c9 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1) :
      p - v ∈ pJ := by
    change 0 ≤ (p - v) 0 ∧ (p - v) 0 ≤ c9 ∧
      0 ≤ (p - v) 1 ∧ (p - v) 1 ≤ 1
    simp only [PiLp.sub_apply, v, g8, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
    exact ⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2⟩
  intro p hp q hq
  have h := zO (hmem hp) (hmem hq)
  simpa only [heq, edist_sub_right] using h
theorem ucE
    {Y : Type*} [PseudoEMetricSpace Y] {f : aW → Y}
    (aDY : ∀ x s : ℝ,
      f (g8 (x + c9) s) = f (g8 x s))
    {K : ℝ≥0} (zO : Jd K f pJ) :
    LocallyLipschitzOn {p : aW | 0 ≤ p 1 ∧ p 1 ≤ 1} f := by
  classical
  intro p hp
  let k : ℤ := Int.floor (p 0 / c9)
  let lo : ℝ := ((k : ℝ) - 1) * c9
  let mid : ℝ := (k : ℝ) * c9
  let hi : ℝ := ((k : ℝ) + 1) * c9
  let S : Set aW := {q | lo ≤ q 0 ∧ q 0 ≤ hi ∧ 0 ≤ q 1 ∧ q 1 ≤ 1}
  have hlo : lo < p 0 := by
    have h := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (p 0 / c9))
    dsimp only [lo, k, c9] at h ⊢
    nlinarith [Real.pi_pos]
  have hhi : p 0 < hi := by
    have h := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (p 0 / c9))
    simpa only [hi, k, c9] using h
  have hconvex : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change lo ≤ (a • x + b • y) 0 ∧ (a • x + b • y) 0 ≤ hi ∧
      0 ≤ (a • x + b • y) 1 ∧ (a • x + b • y) 1 ≤ 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, add_nonneg (mul_nonneg ha hx.2.2.1)
      (mul_nonneg hb hy.2.2.1), ?_⟩
    · calc
        lo = a * lo + b * lo := by rw [← add_mul, hab, one_mul]
        _ ≤ a * x 0 + b * y 0 := add_le_add
          (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
    · calc
        a * x 0 + b * y 0 ≤ a * hi + b * hi := add_le_add
          (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
        _ = hi := by rw [← add_mul, hab, one_mul]
    · calc
        a * x 1 + b * y 1 ≤ a * 1 + b * 1 := add_le_add
          (mul_le_mul_of_nonneg_left hx.2.2.2 ha)
          (mul_le_mul_of_nonneg_left hy.2.2.2 hb)
        _ = 1 := by rw [← add_mul, hab, one_mul]
  have hleft : Jd K f (S ∩ {q | q 0 ≤ mid}) := by
    apply (otG aDY zO (k - 1)).mono
    intro q hq
    refine ⟨?_, ?_, hq.1.2.2⟩
    · simpa only [Int.cast_sub, Int.cast_one] using hq.1.1
    · simp only [Int.cast_sub, Int.cast_one]
      calc
        q 0 ≤ (k : ℝ) * c9 := hq.2
        _ = ((k : ℝ) - 1) * c9 + c9 := by ring
  have hright : Jd K f (S ∩ {q | mid ≤ q 0}) := by
    apply (otG aDY zO k).mono
    intro q hq
    refine ⟨hq.2, ?_, hq.1.2.2⟩
    calc
      q 0 ≤ hi := hq.1.2.1
      _ = (k : ℝ) * c9 + c9 := by dsimp only [hi]; ring
  have a7D := q6.g8q hconvex
    (fun q : aW => q 0)
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).continuousOn mid hleft hright
    (fun _ _ _ => rfl)
  have hS : S ∈ 𝓝[{q : aW | 0 ≤ q 1 ∧ q 1 ≤ 1}] p := by
    have hopen : IsOpen {q : aW | lo < q 0 ∧ q 0 < hi} :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).inter
        (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0) continuous_const)
    apply mem_of_superset (inter_mem (nhdsWithin_le_nhds (hopen.mem_nhds ⟨hlo, hhi⟩))
      self_mem_nhdsWithin)
    intro q hq
    exact ⟨hq.1.1.le, hq.1.2.le, hq.2⟩
  refine ⟨K, S, hS, ?_⟩
  simpa only [piecewise_same, max_self] using a7D
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Function Metric
open scoped Topology
namespace PoincareMT
theorem lbX
    {γ : ℝ → d6} {T : ℝ} (hT : 0 < T)
    (hc : Qf γ (Icc 0 T)) (j6 : γ 0 = γ T)
    (hinj : InjOn γ (Ico 0 T)) :
    ∃ U V : Set d6,
      IsOpen U ∧ IsOpen V ∧ IsPathConnected U ∧ IsPathConnected V ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧ Disjoint U V ∧
      U ∪ V = (γ '' Icc 0 T)ᶜ ∧
      frontier U = γ '' Icc 0 T ∧ frontier V = γ '' Icc 0 T ∧
      Qh (closure U) := by
  let : Fact (0 < T) := ⟨hT⟩
  let f : Jf T → d6 := AddCircle.liftIco T 0 γ
  have hfc : Ql f := AddCircle.liftIco_zero_continuous j6 hc
  have hfi : Injective f := by
    intro x y hxy
    apply (AddCircle.equivIco T 0).injective
    apply Subtype.ext
    apply hinj
    · simpa only [zero_add] using (AddCircle.equivIco T 0 x).property
    · simpa only [zero_add] using (AddCircle.equivIco T 0 y).property
    · exact hxy
  have bFy : range f = γ '' Ico 0 T := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(AddCircle.equivIco T 0 x).val, ?_, rfl⟩
      simpa only [zero_add] using (AddCircle.equivIco T 0 x).property
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(t : Jf T), AddCircle.liftIco_zero_coe_apply ht⟩
  have himage : γ '' Ico 0 T = γ '' Icc 0 T := by
    apply Subset.antisymm (image_mono Ico_subset_Icc_self)
    rintro p ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with rfl | htT
    · exact ⟨0, ⟨le_rfl, hT⟩, j6⟩
    · exact ⟨t, ⟨ht.1, htT⟩, rfl⟩
  let e : sphere (0 : d6) 1 ≃ₜ Jf T :=
    Poincare.Topology.Plane.Jordan.d6K.uCz.trans
      (AddCircle.homeomorphCircle hT.ne').symm
  have hrange : range (f ∘ e) = γ '' Icc 0 T := by
    rw [e.surjective.range_comp, bFy, himage]
  obtain ⟨U, V, hU, hV, hpU, hpV, hbU, hbV, hdisj, hunion, hfU, hfV, hcompact⟩ :=
    Poincare.Topology.Plane.Jordan.lbY
      (hfc.comp e.continuous) (hfi.comp e.injective)
  rw [hrange] at hunion hfU hfV
  exact ⟨U, V, hU, hV, hpU, hpV, hbU, hbV, hdisj, hunion, hfU, hfV, hcompact⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
def oCW
    {gamma : yW (M := M)}
    {boundary : Qj q9 M}
    (r : b4v)
    (h : ∀ z : q9, boundary z = gamma (r.map z))
    (D : aok g gamma) :
    eMH g boundary where
  map := D.map
  b4t := D.b4t
  beY := D.beY
  reparameterization := D.reparameterization.trans r.symm
  aBy := by
    intro z
    rw [D.aBy, h]
    change gamma (D.reparameterization.map z) =
      gamma (r.map (r.inverse (D.reparameterization.map z)))
    rw [r.z7]
  axD := D.axD
  aLK := D.aLK
  bZR := D.bZR
  a2y := D.a2y
  bKV := D.bKV
def uAT
    {gamma : yW (M := M)}
    {boundary : Qj q9 M}
    (r : b4v)
    (h : ∀ z : q9, boundary z = gamma (r.map z))
    (D : eMH g boundary) :
    aok g gamma where
  map := D.map
  b4t := D.b4t
  beY := D.beY
  reparameterization := D.reparameterization.trans r
  aBy := by
    intro z
    rw [D.aBy, h]
    rfl
  axD := D.axD
  aLK := D.aLK
  bZR := D.bZR
  a2y := D.a2y
  bKV := D.bKV
theorem oCX
    {gamma : yW (M := M)}
    {boundary : Qj q9 M}
    (r : b4v)
    (h : ∀ z : q9, boundary z = gamma (r.map z)) :
    h6F g boundary =
      Set.range (fun D : aok g gamma => D.area) := by
  ext area
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨uAT r h D, hD⟩
  · rintro ⟨D, hD⟩
    exact ⟨oCW r h D, hD⟩
theorem uAU
    {gamma : yW (M := M)}
    {boundary : Qj q9 M}
    (r : b4v)
    (h : ∀ z : q9, boundary z = gamma (r.map z)) :
    gtT g boundary = als g gamma := by
  unfold gtT als
  rw [oCX r h]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {gamma : Qj q9 M}
theorem uAV
    (_D : eMH g gamma) :
    BddBelow (h6F g gamma) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨E, rfl⟩
  exact E.bKV
theorem uAW
    (_D : eMH g gamma) :
    0 ≤ gtT g gamma := by
  unfold gtT
  apply Real.sInf_nonneg
  rintro _ ⟨E, rfl⟩
  exact E.bKV
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Complex
open scoped Topology ContDiff BigOperators
namespace PoincareMT.amO
variable {n : ℕ}
def bOS :
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) →L[ℝ]
      ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun L => ContinuousLinearMap.pi fun k =>
      ∑ j : Fin n, ((L (EuclideanSpace.basisFun (Fin n) ℝ j)) k : ℂ) •
        ContinuousLinearMap.proj j
    map_add' := by
      intro L T
      ext v k
      simp only [add_apply, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, PiLp.add_apply, Pi.add_apply, ofReal_add,
        smul_eq_mul, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro r L
      ext v k
      simp only [smul_apply, ContinuousLinearMap.pi_apply, sum_apply,
        ContinuousLinearMap.proj_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, ofReal_mul,
        RingHom.id_apply, Complex.real_smul, Finset.mul_sum, mul_assoc]
      }
theorem h4o
    (L : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    (v : Qa ℝ (Fin n)) :
    bOS L (aTt v) =
      aTt (L v) := by
  ext k
  change (∑ j : Fin n,
    ((L (EuclideanSpace.basisFun (Fin n) ℝ j)) k : ℂ) •
      (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ))
        (aTt v) = ((L v) k : ℂ)
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  change (∑ j : Fin n,
    ((L (EuclideanSpace.basisFun (Fin n) ℝ j)) k : ℂ) * (v j : ℂ)) = ((L v) k : ℂ)
  have hv : ∑ j : Fin n, v j • EuclideanSpace.basisFun (Fin n) ℝ j = v :=
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  have hk := congrArg ((EuclideanSpace.proj k).comp L) hv
  simp only [map_sum, map_smul, smul_eq_mul] at hk
  have hkc := congrArg (fun r : ℝ => (r : ℂ)) hk
  simpa only [ofReal_sum, ofReal_mul, mul_comm, ContinuousLinearMap.comp_apply,
    EuclideanSpace.proj, PiLp.proj_apply] using hkc
variable {g : RiemannianMetric n (Qa ℝ (Fin n))}
def bfp (D : aO g) (H : ℂ → Qa ℝ (Fin n))
    (z : ℂ) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  (-(2 : ℂ)⁻¹) •
    (bOS (ak2.ajw D (H z) (fderiv ℝ H z 1)) +
      I • bOS (ak2.ajw D (H z) (fderiv ℝ H z I)))
theorem k2f (D : aO g)
    {H : ℂ → Qa ℝ (Fin n)} {s : Set ℂ}
    (hs : IsOpen s) (hH : Qp ℝ ∞ H s) :
    Qp ℝ 1 (bfp D H) s := by
  have hD : Qp ℝ 1 (fderiv ℝ H) s :=
    hH.fderiv_of_isOpen hs (WithTop.coe_le_coe.mpr le_top)
  have hC : Qp ℝ 1 (fun z => ak2.ajw D (H z)) s :=
    ((ak2.bEz D).comp_contDiffOn hH).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hpart (v : ℂ) : Qp ℝ 1 (fun z =>
      bOS (ak2.ajw D (H z) (fderiv ℝ H z v))) s :=
    bOS.contDiff.comp_contDiffOn (hC.clm_apply (hD.clm_apply contDiffOn_const))
  exact ((hpart 1).add ((hpart I).const_smul I)).const_smul (-(2 : ℂ)⁻¹)
theorem k23 (D : aO g)
    (H : ℂ → Qa ℝ (Fin n)) (z : ℂ) :
    bfp D H z (amD H z) = (-(2 : ℂ)⁻¹) •
      aTt
        (ak2.ajw D (H z) (fderiv ℝ H z 1) (fderiv ℝ H z 1) +
          ak2.ajw D (H z) (fderiv ℝ H z I) (fderiv ℝ H z I)) := by
  unfold bfp
  rw [smul_apply]
  congr 1
  simp only [amD, smul_apply, add_apply, map_sub, map_smul,
    h4o]
  rw [ak2.e85 D (H z) (fderiv ℝ H z I) (fderiv ℝ H z 1)]
  simp only [map_add, smul_add, smul_smul, I_mul_I, neg_one_smul]
  module
end PoincareMT.amO
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap Convolution
namespace PoincareMT.amO
theorem om5 {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LocallyIntegrable F volume) (hU : IsOpen U) (hc : Qf F U)
    (φ : ℕ → ContDiffBump (0 : ℂ))
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn
      (fun n => (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F)
      F atTop U := by
  apply hU.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  have hcx : ContinuousAt F x := (hc x hx).continuousAt (hU.mem_nhds hx)
  have hval : Tendsto (fun p : ℕ × ℂ => F p.2) (atTop ×ˢ 𝓝 x) (𝓝 (F x)) :=
    hcx.tendsto.comp tendsto_snd
  have hconv : Tendsto (fun p : ℕ × ℂ =>
      ((φ p.1).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (F x)) :=
    ContDiffBump.convolution_tendsto_right (φ := fun p : ℕ × ℂ => φ p.1)
      (g := fun _ => F) (hφ.comp tendsto_fst)
      (Eventually.of_forall fun _ => hF.aestronglyMeasurable)
      (hcx.tendsto.comp tendsto_snd) tendsto_snd
  exact (hval.prodMk_nhds hconv).mono_right (nhds_le_uniformity (F x))
theorem omZ {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LocallyIntegrable F volume) (hU : IsOpen U) (hc : Qf F U)
    (aaj : ∀ ψ : 𝓢(ℂ, ℂ), Qk (ψ : ℂ → ℂ) →
      tsupport (ψ : ℂ → ℂ) ⊆ U → (∫ w, ahO ψ w * F w) = 0) :
    DifferentiableOn ℂ F U := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let φ (n : ℕ) : ContDiffBump (0 : ℂ) :=
    { rIn := δ n / 3
      rOut := δ n
      rIn_pos := div_pos (hδ n) (by norm_num)
      rIn_lt_rOut := by linarith [hδ n] }
  let f (n : ℕ) : ℂ → ℂ :=
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
  let k (n : ℕ) (z : ℂ) : ℂ := (φ n).normed volume z
  have hks (n : ℕ) : tsupport (k n) ⊆ closedBall (0 : ℂ) (δ n) := by
    apply closure_minimal ?_ isClosed_closedBall
    intro z hz
    have hz' : z ∈ Function.support ((φ n).normed volume) := by
      intro hz0
      apply hz
      change ((φ n).normed volume z : ℂ) = 0
      rw [hz0]
      simp
    rw [(φ n).support_normed_eq] at hz'
    exact ball_subset_closedBall hz'
  have hkc (n : ℕ) : Qk (k n) :=
    (isCompact_closedBall (0 : ℂ) (δ n)).of_isClosed_subset (isClosed_tsupport _) (hks n)
  have hk (n : ℕ) : Qm ℝ ∞ (k n) :=
    ofRealCLM.contDiff.comp (φ n).contDiff_normed
  have aap (n : ℕ) :
      (k n ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] F) = f n := by
    funext z
    apply integral_congr_ae
    filter_upwards [] with w
    simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply, k,
      real_smul]
  have hf (n : ℕ) : Qm ℝ ∞ (f n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).contDiff_normed hF
  have hconv : TendstoLocallyUniformlyOn f F atTop U :=
    om5 hF hU hc φ hδ0
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have kF : 0 < r / 2 := half_pos hr
  have cQ : ∀ᶠ n in atTop, δ n < r / 2 := hδ0.eventually (gt_mem_nhds kF)
  have cZE : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) (ball x (r / 2)) := by
    filter_upwards [cQ] with n hn y hy
    apply DifferentiableAt.differentiableWithinAt
    apply jrM ((hf n).differentiable (by simp) y)
    rw [← aap n]
    apply om6 (hk n) (hkc n) hF aaj y
    intro w hw
    apply hsub
    have hwy : dist w y ≤ δ n := by
      have he := mem_closedBall_zero_iff.mp (hks n hw)
      simpa only [dist_eq_norm, norm_sub_rev] using he
    exact mem_ball.mpr ((dist_triangle w y x).trans_lt (by
      have hy' := mem_ball.mp hy
      linarith))
  have hFU : ball x (r / 2) ⊆ U :=
    (ball_subset_ball (by linarith)).trans hsub
  exact (((hconv.mono hFU).differentiableOn cZE isOpen_ball).differentiableAt
    (ball_mem_nhds x kF)).differentiableWithinAt
end PoincareMT.amO
end
section
noncomputable section
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped ContDiff Topology
namespace PoincareMT.ak2
private abbrev E (k : ℕ) := Qa ℝ (Fin k)
variable {m n : ℕ} {g : RiemannianMetric n (E n)} {h : RiemannianMetric m (E m)}
theorem g7b (D : aO g) (D' : aO h)
    {F : E m → E n} {x : E m} (hF : Qq ℝ ∞ F x) (u v : E m) :
    Qq ℝ ∞ (fun y => ayE D D' F y u v) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) x := hF.fderiv_right (by simp)
  have hdd : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ F)) x := hd.fderiv_right (by simp)
  have hΓ := (bEz D).contDiffAt.comp x hF
  have hΓ' := (bEz D').contDiffAt (x := x)
  exact (((hdd.clm_apply contDiffAt_const).clm_apply contDiffAt_const).add
    ((hΓ.clm_apply (hd.clm_apply contDiffAt_const)).clm_apply
      (hd.clm_apply contDiffAt_const))).sub
    (hd.clm_apply ((hΓ'.clm_apply contDiffAt_const).clm_apply contDiffAt_const))
private theorem kHO (D : aO g)
    (F : E m → E n) {V W : E m → E n} {x : E m}
    (hVW : V =ᶠ[𝓝 x] W) (u : E m) :
    awK D F V x u = awK D F W x u := by
  unfold awK
  rw [hVW.fderiv_eq, hVW.self_of_nhds]
private theorem kHP (D : aO g)
    (F : E m → E n) {V W : E m → E n} {x : E m}
    (hV : Qu ℝ V x) (hW : Qu ℝ W x) (u : E m) :
    awK D F (fun y => V y + W y) x u =
      awK D F V x u + awK D F W x u := by
  simp only [awK, fderiv_fun_add hV hW, add_apply, map_add]
  abel
theorem tUH
    (D : aO g) (D' : aO h)
    {F : E m → E n} {x : E m} (hF : ∀ᶠ y in 𝓝 x, Qq ℝ ∞ F y)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (u v z w : E m) :
    g.inner (F x)
        (awK D F (fun y => ayE D D' F y v z) x u)
        (fderiv ℝ F x w) =
      -g.inner (F x) (ayE D D' F x v z)
        (ayE D D' F x u w) := by
  have hFx := hF.self_of_nhds
  have hB := g7b D D' hFx v z
  have hT : Qq ℝ ∞ (fun y => fderiv ℝ F y w) x :=
    (hFx.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hzero : (fun y => g.inner (F y) (ayE D D' F y v z)
      (fderiv ℝ F y w)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [d7.eventually_nhds, hF] with y hy hFy
    exact c7o D D' hFy hy v z w
  have hprod := d2S D
    (hFx.differentiableAt (by simp)) (hB.differentiableAt (by simp))
    (hT.differentiableAt (by simp)) u
  rw [hzero.fderiv_eq, fderiv_const_apply, zero_apply,
    djL D hFx] at hprod
  have hn := c7o D D' hFx d7
    v z (ajw D' x u w)
  change g.inner (F x)
      (awK D F (fun y => ayE D D' F y v z) x u)
      (fderiv ℝ F x w) =
    -g.inner (F x) (ayE D D' F x v z)
      (a5a D F x u w - fderiv ℝ F x (ajw D' x u w))
  rw [map_sub, hn, sub_zero]
  linarith
private theorem kHQ
    (D : aO g) (D' : aO h)
    {F : E m → E n} {Y : E m → E m} {x : E m} (hF : Qq ℝ ∞ F x)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (hY : Qu ℝ Y x) (u w : E m) :
    g.inner (F x)
      (awK D F (fun y => fderiv ℝ F y (Y y)) x u)
      (fderiv ℝ F x w) = h.inner x (D'.connection Y x u) w := by
  have hn := c7o D D' hF d7 u (Y x) w
  rw [kHR D D' hF hY,
    map_sub, sub_apply, ← d7.self_of_nhds] at hn
  linarith
private theorem g7c
    (D : aO g) (D' : aO h)
    {F : E m → E n} {x : E m} (hF : ∀ᶠ y in 𝓝 x, Qq ℝ ∞ F y)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (u v z w : E m) :
    g.inner (F x)
        (awK D F
          (fun y => awK D F (fun q => fderiv ℝ F q z) y v) x u)
        (fderiv ℝ F x w) =
      h.inner x (D'.connection (fun y => ajw D' y v z) x u) w -
        g.inner (F x) (ayE D D' F x v z)
          (ayE D D' F x u w) := by
  have hFx := hF.self_of_nhds
  have hC : Qm ℝ ∞ (fun y => ajw D' y v z) :=
    ((bEz D').clm_apply contDiff_const).clm_apply contDiff_const
  have hT : Qq ℝ ∞ (fun y => fderiv ℝ F y (ajw D' y v z)) x :=
    (hFx.fderiv_right (by simp)).clm_apply hC.contDiffAt
  have hB := g7b D D' hFx v z
  have he : (fun y => awK D F (fun q => fderiv ℝ F q z) y v) =ᶠ[𝓝 x]
      fun y => fderiv ℝ F y (ajw D' y v z) +
        ayE D D' F y v z := by
    filter_upwards [hF] with y hy
    rw [djL D hy]
    unfold ayE
    abel
  rw [kHO D F he, kHP D F
    (hT.differentiableAt (by simp)) (hB.differentiableAt (by simp)),
    map_add, add_apply, kHQ D D' hFx d7
      (hC.differentiable (by simp) x),
    tUH D D' hF d7]
  rfl
theorem olX (D : aO g) (D' : aO h)
    {F : E m → E n} {x : E m} (hF : ∀ᶠ y in 𝓝 x, Qq ℝ ∞ F y)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (u v w z : E m) :
    D'.jW x u v w z =
      D.jW (F x) (fderiv ℝ F x u) (fderiv ℝ F x v)
        (fderiv ℝ F x w) (fderiv ℝ F x z) +
      g.inner (F x) (ayE D D' F x u w)
        (ayE D D' F x v z) -
      g.inner (F x) (ayE D D' F x u z)
        (ayE D D' F x v w) := by
  have hC (a b : E m) : Qm ℝ ∞ (fun y => ajw D' y a b) :=
    ((bEz D').clm_apply contDiff_const).clm_apply contDiff_const
  have hs : D'.curvature x u v z =
      D'.connection (fun y => ajw D' y v z) x u -
        D'.connection (fun y => ajw D' y u z) x v := by
    rw [D'.buP ((hC v z).differentiable (by simp) x),
      D'.buP ((hC u z).differentiable (by simp) x)]
    exact D'.bZJ x u v z
  have hT : Qq ℝ ∞ (fun y => fderiv ℝ F y z) x :=
    (hF.self_of_nhds.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hc := congrArg (fun a => g.inner (F x) a (fderiv ℝ F x w))
    (kHS D hF.self_of_nhds hT u v)
  rw [map_sub, sub_apply, g7c D D' hF d7,
    g7c D D' hF d7] at hc
  change h.inner x (D'.curvature x u v z) w =
    g.inner (F x) (D.curvature (F x) (fderiv ℝ F x u) (fderiv ℝ F x v)
      (fderiv ℝ F x z)) (fderiv ℝ F x w) + _ - _
  rw [hs, map_sub, sub_apply]
  rw [g.symm (F x) (ayE D D' F x u w)]
  linarith
end PoincareMT.ak2
end
end
section
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ak2
private theorem ol8
    {h : RiemannianMetric 2 aW} {x : aW} {c : ℝ}
    (hc : ∀ i j : Fin 2,
      h.jd x (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ j) = if i = j then c else 0)
    (v : aW) (k : Fin 2) :
    h.jd x v (EuclideanSpace.basisFun (Fin 2) ℝ k) = c * v k := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hv : v = ∑ i : Fin 2, e.repr v i • e i := (e.sum_repr v).symm
  have hp (i : Fin 2) : h.jd x (e i) (e k) =
      if i = k then c else 0 := hc i k
  nth_rw 1 [hv]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  change (∑ i : Fin 2, e.repr v i * h.jd x (e i) (e k)) = c * v k
  simp_rw [hp]
  fin_cases k <;> simp [e, mul_comm]
theorem tSw
    {h : RiemannianMetric 2 aW} (D : aO h)
    {x : aW} {c : aW → ℝ} (hc : Qu ℝ c x)
    (hcpos : 0 < c x)
    (abP : ∀ᶠ y in 𝓝 x, ∀ i j : Fin 2,
      h.jd y (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ j) = if i = j then c y else 0)
    (i j k : Fin 2) :
    ajw D x (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ j) k =
      (if j = k then fderiv ℝ (fun y => Real.log (c y)) x
        (EuclideanSpace.basisFun (Fin 2) ℝ i) / 2 else 0) +
      (if i = k then fderiv ℝ (fun y => Real.log (c y)) x
        (EuclideanSpace.basisFun (Fin 2) ℝ j) / 2 else 0) -
      (if i = j then fderiv ℝ (fun y => Real.log (c y)) x
        (EuclideanSpace.basisFun (Fin 2) ℝ k) / 2 else 0) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hp (a b d : Fin 2) :
      fderiv ℝ (fun y => h.jd y (e a) (e b)) x (e d) =
        if a = b then fderiv ℝ c x (e d) else 0 := by
    have he : (fun y => h.jd y (e a) (e b)) =ᶠ[𝓝 x]
        (fun y => if a = b then c y else 0) := abP.mono fun y hy => hy a b
    rw [he.fderiv_eq]
    split_ifs <;> simp
  have hk := D.bZK x (e i) (e j) (e k)
  change 2 * h.jd x (ajw D x (e i) (e j)) (e k) =
    fderiv ℝ (fun y => h.jd y (e j) (e k)) x (e i) +
    fderiv ℝ (fun y => h.jd y (e k) (e i)) x (e j) -
    fderiv ℝ (fun y => h.jd y (e i) (e j)) x (e k) at hk
  rw [ol8 abP.self_of_nhds, hp, hp, hp] at hk
  simp only [fderiv.log hc hcpos.ne', smul_apply, smul_eq_mul]
  dsimp only [e] at hk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at hk ⊢ <;>
    field_simp [hcpos.ne'] <;> nlinarith
private theorem ol9 {F : aW → aW} {x : aW}
    (hF : Qu ℝ F x) (u : aW) (k : Fin 2) :
    (fderiv ℝ F x u) k = fderiv ℝ (fun y => F y k) x u := by
  have hd := (EuclideanSpace.proj k).hasFDerivAt.comp x hF.hasFDerivAt
  exact (congrArg (fun L => L u) hd.fderiv).symm
theorem olW
    {h : RiemannianMetric 2 aW} (D : aO h)
    {U : Set aW} (hU : IsOpen U) {x : aW} (hx : x ∈ U)
    {c : aW → ℝ} (hc : Qp ℝ ∞ c U)
    (hcpos : ∀ y ∈ U, 0 < c y)
    (abP : ∀ y ∈ U, ∀ i j : Fin 2,
      h.jd y (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ j) = if i = j then c y else 0) :
    D.jW x (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1)
        (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) / c x =
      -(∑ i : Fin 2, fderiv ℝ (fun y =>
        fderiv ℝ (fun z => Real.log (c z)) y (EuclideanSpace.basisFun (Fin 2) ℝ i))
          x (EuclideanSpace.basisFun (Fin 2) ℝ i)) / 2 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let l := fun y => Real.log (c y)
  let p (i : Fin 2) (y : aW) := fderiv ℝ l y (e i) / 2
  have hl : Qq ℝ ∞ l x :=
    ((hc x hx).contDiffAt (hU.mem_nhds hx)).log (hcpos x hx).ne'
  have hdl : Qu ℝ (fderiv ℝ l) x :=
    (hl.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hcoef (y : aW) (hy : y ∈ U) (i j k : Fin 2) :
      ajw D y (e i) (e j) k =
        (if j = k then p i y else 0) + (if i = k then p j y else 0) -
          (if i = j then p k y else 0) :=
    tSw D
      (((hc y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
      (hcpos y hy) (Filter.Eventually.mono (hU.mem_nhds hy) fun z hz => abP z hz) i j k
  have h11 : (fun y => D.aeZ (e 1) (e 1) y 0) =ᶠ[𝓝 x]
      (fun y => -p 0 y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simpa [e84] using hcoef y hy 1 1 0
  have h01 : (fun y => D.aeZ (e 0) (e 1) y 0) =ᶠ[𝓝 x]
      (p 1) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simpa [e84] using hcoef y hy 0 1 0
  have tSx : (fderiv ℝ (D.aeZ (e 1) (e 1)) x (e 0)) 0 =
      -fderiv ℝ (p 0) x (e 0) := by
    rw [ol9 ((D.bZO x (e 1) (e 1)).differentiableAt
      (by simp)), h11.fderiv_eq, fderiv_fun_neg]
    rfl
  have k2N : (fderiv ℝ (D.aeZ (e 0) (e 1)) x (e 1)) 0 =
      fderiv ℝ (p 1) x (e 1) := by
    rw [ol9 ((D.bZO x (e 0) (e 1)).differentiableAt
      (by simp)), h01.fderiv_eq]
  have hv (v : aW) : v = v 0 • e 0 + v 1 • e 1 := by
    ext i
    fin_cases i <;> simp [e, EuclideanSpace.basisFun_apply]
  have afR :
      (ajw D x (e 0) (ajw D x (e 1) (e 1))) 0 -
        (ajw D x (e 1) (ajw D x (e 0) (e 1))) 0 = 0 := by
    nth_rw 1 [hv (ajw D x (e 1) (e 1))]
    nth_rw 1 [hv (ajw D x (e 0) (e 1))]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [hcoef x hx, Fin.isValue, reduceIte]
    ring
  have kq : (show aW from D.curvature x (e 0) (e 1) (e 1)) 0 =
      -fderiv ℝ (p 0) x (e 0) - fderiv ℝ (p 1) x (e 1) := by
    rw [D.bZJ]
    simp only [PiLp.add_apply, PiLp.sub_apply, tSx, k2N]
    change -fderiv ℝ (p 0) x (e 0) +
      ajw D x (e 0) (ajw D x (e 1) (e 1)) 0 -
      (fderiv ℝ (p 1) x (e 1) +
        ajw D x (e 1) (ajw D x (e 0) (e 1)) 0) = _
    linarith
  have hpd (i : Fin 2) : fderiv ℝ (p i) x (e i) =
      fderiv ℝ (fun y => fderiv ℝ l y (e i)) x (e i) / 2 := by
    have hd := (hdl.clm_apply (differentiableAt_const (e i))).hasFDerivAt.mul_const ((2 : ℝ)⁻¹)
    simpa only [p, div_eq_mul_inv, smul_apply, smul_eq_mul, mul_comm] using
      congrArg (fun L => L (e i)) hd.fderiv
  change h.jd x (D.curvature x (e 0) (e 1) (e 1)) (e 0) / c x = _
  rw [ol8 (abP x hx), kq, hpd, hpd]
  rw [mul_div_cancel_left₀ _ (hcpos x hx).ne']
  simp only [Fin.sum_univ_two, l, e]
  ring
end PoincareMT.ak2
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
namespace PoincareMT
theorem gsY : Qh pJ := by
  have hmap : Ql (fun p : ℝ × ℝ => g8 p.1 p.2) := by
    unfold g8
    fun_prop
  have heq : pJ =
      (fun p : ℝ × ℝ => g8 p.1 p.2) '' (Icc 0 c9 ×ˢ Icc (0 : ℝ) 1) := by
    ext z
    constructor
    · intro hz
      refine ⟨(z 0, z 1), ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩, ?_⟩
      ext i
      fin_cases i <;> rfl
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image hmap
theorem tVQ : Convex ℝ pJ := by
  intro x hx y hy u v hu hv huv
  have h0 := (convex_Icc (0 : ℝ) c9) ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ hu hv huv
  have h1 := (convex_Icc (0 : ℝ) 1) hx.2.2 hy.2.2 hu hv huv
  exact ⟨h0.1, h0.2, h1.1, h1.2⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped ContDiff intervalIntegral
namespace PoincareMT
theorem bve {N : ℕ} (hN : 0 < N) : 0 < agY N := by
  exact div_pos (show 0 < c9 from Real.two_pi_pos) (Nat.cast_pos.mpr hN)
theorem bLm {N : ℕ} (hN : 0 < N) :
    (N : ℝ) * agY N = 2 * Real.pi := by
  dsimp [agY, c9]
  field_simp
theorem od4 (N : ℕ) : Qm ℝ ∞ (dlD N) := by
  exact expNegInvGlue.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).cos))
theorem od5 (N : ℕ) (x : ℝ) : 0 ≤ dlD N x :=
  expNegInvGlue.nonneg _
theorem od6 {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (agY N)) : 0 < dlD N x := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hx0 : 0 < (N : ℝ) * x := mul_pos hNr hx.1
  have hx1 : (N : ℝ) * x < 2 * Real.pi := by
    calc
      (N : ℝ) * x < (N : ℝ) * agY N := mul_lt_mul_of_pos_left hx.2 hNr
      _ = 2 * Real.pi := bLm hN
  apply expNegInvGlue.pos_of_pos
  apply sub_pos.mpr
  exact lt_of_le_of_ne (Real.cos_le_one _) (fun h =>
    hx0.ne' ((Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [Real.pi_pos]) hx1).mp h))
theorem tCb {N : ℕ} (hN : 0 < N) :
    Function.Periodic (dlD N) (agY N) := by
  intro x
  simp only [dlD, mul_add, bLm hN, Real.cos_add_two_pi]
theorem tCc {N : ℕ} (hN : 0 < N) (x : ℝ) :
    dlD N (agY N - x) = dlD N x := by
  simp only [dlD, mul_sub, bLm hN, Real.cos_two_pi_sub]
theorem tCd {N : ℕ} (hN : 0 < N) :
    MonotoneOn (dlD N) (Set.Icc 0 (agY N / 2)) := by
  intro x hx y hy hxy
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  apply expNegInvGlue.monotone
  apply sub_le_sub_left
  apply Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hNr hx.1)
  · have h := mul_le_mul_of_nonneg_left hy.2 hNr
    have heq := bLm hN
    nlinarith
  · exact mul_le_mul_of_nonneg_left hxy hNr
theorem gqQ {N : ℕ} (hN : 0 < N) :
    0 < ∫ x in (0 : ℝ)..agY N, dlD N x := by
  have hell := bve hN
  apply intervalIntegral.integral_pos hell (od4 N).continuous.continuousOn
    (fun x _ => od5 N x)
  refine ⟨agY N / 2, ⟨by linarith, by linarith⟩, ?_⟩
  exact od6 hN ⟨by linarith, by linarith⟩
theorem d45 (N : ℕ) : Qm ℝ ∞ (aPH N) := by
  exact (contDiff_const.mul (od4 N)).div_const _
theorem hOX {N : ℕ} (hN : 0 < N) :
    Function.Periodic (aPH N) (agY N) := by
  intro x
  simp only [aPH, tCb hN x]
theorem kWq {N : ℕ} (hN : 0 < N) (x : ℝ) : 0 ≤ aPH N x := by
  exact div_nonneg (mul_nonneg (bve hN).le (od5 N x))
    (gqQ hN).le
theorem tBX {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (agY N)) : 0 < aPH N x := by
  exact div_pos (mul_pos (bve hN) (od6 hN hx))
    (gqQ hN)
theorem odW {N : ℕ} (hN : 0 < N) (x : ℝ) :
    aPH N (agY N - x) = aPH N x := by
  simp only [aPH, tCc hN x]
theorem odX {N : ℕ} (hN : 0 < N) :
    MonotoneOn (aPH N) (Set.Icc 0 (agY N / 2)) := by
  intro x hx y hy hxy
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (tCd hN hx hy hxy)
      (bve hN).le) (gqQ hN).le
theorem joS {N : ℕ} (hN : 0 < N) :
    (∫ x in (0 : ℝ)..agY N, aPH N x) = agY N := by
  simp only [aPH, intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
  exact mul_div_cancel_right₀ _ (gqQ hN).ne'
theorem fHo {N : ℕ} (hN : 0 < N) (i : ℕ) (j : ℤ) :
    iteratedDeriv i (aPH N) ((j : ℝ) * agY N) = 0 := by
  have harg : (N : ℝ) * ((j : ℝ) * agY N) = (j : ℝ) * (2 * Real.pi) := by
    rw [mul_left_comm, bLm hN]
  have hbase : iteratedDeriv i (dlD N) ((j : ℝ) * agY N) = 0 := by
    apply expNegInvGlue.tCe (f := fun x => 1 - Real.cos ((N : ℝ) * x))
      (contDiff_const.sub ((contDiff_const.mul contDiff_id).cos)).contDiffAt
    simp only [harg, Real.cos_int_mul_two_pi, sub_self]
  unfold aPH
  rw [iteratedDeriv_div_const, iteratedDeriv_const_mul_field, hbase, mul_zero, zero_div]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
section Analytic
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
structure d44 (F : bY n M (Set.Icc a b))
    (G : bbY F) : Prop where
  tBD : b46 F
  tBE : ∀ circumference (h : 0 < circumference),
    b46 (G.product circumference h).flow
  tBF : ∀ T : ℝ, a < T → T ≤ b → ∀ c : ℝ → ℝ → M,
    akG F c (Set.Icc a T) →
      dlE F c T G.K0 G.K1 G.K2
  joP : ∀ circumference (h : 0 < circumference),
    ∀ T : ℝ, a < T → T ≤ b →
    ∀ c : ℝ → ℝ → (G.product circumference h).charts.Point,
      akG (G.product circumference h).flow c (Set.Icc a T) →
        dlE (G.product circumference h).flow c T G.K0 G.K1 G.K2
  slope : ∀ circumference (h : 0 < circumference),
    ∀ T : ℝ, a < T → T ≤ b →
    ∀ c : ℝ → ℝ → (G.product circumference h).charts.Point,
      akG (G.product circumference h).flow c (Set.Icc a T) →
        kWj (G.product circumference h) c T G.K2
  tBG : ∀ circumference (h : 0 < circumference),
    ∀ gamma : ℝ → (G.product circumference h).charts.Point,
      Function.Periodic gamma c9 →
      Qr 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 gamma →
      ∀ t ∈ Set.Icc a b, aKM (G.product circumference h) gamma t →
        Nonempty (cPI (G.product circumference h) gamma)
  preservation : ∀ circumference (h : 0 < circumference),
    ∀ T : ℝ, a < T → T ≤ b →
    ∀ c : ℝ → ℝ → (G.product circumference h).charts.Point,
      akG (G.product circumference h).flow c (Set.Icc a T) →
      aKM (G.product circumference h) (fun x => c x a) a →
        odG (G.product circumference h) c T G.K0 G.K1 G.K2
  tBH : ∀ circumference (h : 0 < circumference),
    odH (G.product circumference h)
  j8j_existence : ∀ circumference (h : 0 < circumference),
    odI (G.product circumference h)
  polygons : ∀ circumference (h : 0 < circumference), ∀ t ∈ Set.Icc a b,
    ∀ N : ℕ, 0 < N →
    ∀ polygon : aO2 (F.metric t) (F.connection t) N,
      odM (G.product circumference h) t N polygon
  tBJ : odN F
  odQ : ∀ L0 czf : ℝ, 0 ≤ L0 → 0 ≤ czf →
    Nonempty (joM G L0 czf)
structure tBK (F : bY n M (Set.Icc a b)) where
  geometry : bbY F
  analytic : d44 F geometry
end Analytic
section tBL
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
  {a b : ℝ}
noncomputable def cr1 (g : RiemannianMetric 3 M)
    (Gamma : Qj abk (yW (M := M))) : ℝ :=
  sSup (Set.range (fun z => ayZ g (Gamma z)))
structure bmm {F : bY 3 M (Set.Icc a b)}
    (G : bbY F)
    (Gamma : Qj abk (yW (M := M))) (zeta : ℝ) where
  approximation : cGY F Gamma zeta
  tBM : BddAbove (Set.range (fun z => ayZ (F.metric a) (Gamma z)))
  tBN : ∃ z, ayZ (F.metric a) (Gamma z) =
    cr1 (F.metric a) Gamma
  dyY : ℝ
  hOy : 0 < dyY
  joQ : cr1 (F.metric a) Gamma + 1 ≤ dyY
  kWn : (approximation.count : ℝ) * Real.pi ≤ dyY
  a93 : joM G dyY dyY
  kWo : ∀ circumference (h : 0 < circumference), circumference < 1 →
    ∀ z : abk,
      aik (G.product circumference h).flow
        (fun x _ => aOo (G.product circumference h)
          (qo (approximation.family z)) x) a ≤
        cr1 (F.metric a) Gamma + 1
  odR : ∀ circumference (h : 0 < circumference),
    ∀ z : abk,
      aDk (G.product circumference h).flow
        (fun x _ => aOo (G.product circumference h)
          (qo (approximation.family z)) x) a ≤
        (approximation.count : ℝ) * Real.pi
  solutions : ∀ circumference (h : 0 < circumference),
    ept (G.product circumference h) approximation
  hOG : ∀ circumference (h : 0 < circumference), circumference < 1 →
    ∀ z t, t ∈ Set.Icc a b →
      aik (G.product circumference h).flow (solutions circumference h |>.curve z) t ≤
        (cr1 (F.metric a) Gamma + 1) * Real.exp (G.K2 * (t - a))
  odS : ∀ circumference (h : 0 < circumference), circumference < 1 →
    ∀ z t, t ∈ Set.Icc a b →
      aDk (G.product circumference h).flow (solutions circumference h |>.curve z) t +
        aik (G.product circumference h).flow (solutions circumference h |>.curve z) t ≤
          (cr1 (F.metric a) Gamma + 1 + (approximation.count : ℝ) * Real.pi) *
            Real.exp ((aAS G.K0 G.K1 G.K2 + G.K2) * (t - a))
end tBL
def kWp : Prop :=
  ∀ {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (_compact : Qh (Set.univ : Set M)),
    ∀ η : ℝ, 0 < η → ∃ ζ : ℝ, 0 < ζ ∧ ζ < η / 2 ∧
      ∀ gamma : yW (M := M), ayZ g gamma < ζ →
        ∃ D : aok g gamma, D.area < η
def eK7 : Prop :=
  (∀ N : ℕ, 0 < N → odL N) ∧
  (∀ (n : ℕ) (M : Type u) [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [T2Space M] [SecondCountableTopology M] (a b : ℝ)
    (F : bY n M (Set.Icc a b)), Qh (Set.univ : Set M) →
      Nonempty (tBK F)) ∧
  (∀ (M : Type u) [Qb M] [Qd lQ M]
    [Qe (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M]
    (a b : ℝ) (F : bY 3 M (Set.Icc a b)),
    Qh (Set.univ : Set M) → ∀ G : bbY F,
    ∀ Gamma : Qj abk (yW (M := M)),
      a0w Gamma → ∀ zeta : ℝ, 0 < zeta → zeta < 1 →
        Nonempty (bmm G Gamma zeta)) ∧
  (∀ (M : Type u) [Qb M] [Qd lQ M]
    [Qe (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M]
    (a b : ℝ) (F : bY 3 M (Set.Icc a b)),
    Qh (Set.univ : Set M) → ∀ G : bbY F,
    ∀ Gamma : Qj abk (yW (M := M)),
      a0w Gamma → ∀ zeta : ℝ, 0 < zeta →
        ∀ A : cGY F Gamma zeta,
          Nonempty {C : bmm G Gamma zeta // C.approximation = A})
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {c d : ℝ → ℝ → M} {J K : Set ℝ}
theorem bsM (hc : akG F c J) (hK : K ⊆ J) :
    akG F c K where
  aIH := hK.trans hc.aIH
  periodic t ht := hc.periodic t (hK ht)
  wA_regular t ht := hc.wA_regular t (hK ht)
  bE3 := hc.bE3.mono (Set.prod_mono Subset.rfl (interior_mono hK))
  immersed t ht := hc.immersed t (hK ht)
  continuous := hc.continuous.mono (Set.prod_mono Subset.rfl hK)
  bbX := hc.bbX.mono (Set.prod_mono Subset.rfl hK)
  bdC := hc.bdC.mono (Set.prod_mono Subset.rfl hK)
  equation t ht := hc.equation t (interior_mono hK ht)
theorem gq8 (hc : akG F c J)
    (h : ∀ t ∈ J, ∀ x, d x t = c x t) : akG F d J := by
  have sO (t : ℝ) (ht : t ∈ J) : (fun x => d x t) = (fun x => c x t) :=
    funext (h t ht)
  refine
    { aIH := hc.aIH
      periodic := fun t ht => ?_
      wA_regular := fun t ht => ?_
      bE3 := hc.bE3.congr (fun z hz => h z.2 (interior_subset hz.2) z.1)
      immersed := fun t ht x => ?_
      continuous := hc.continuous.congr (fun z hz => h z.2 hz.2 z.1)
      bbX := hc.bbX.congr (fun z hz => ?_)
      bdC := hc.bdC.congr (fun z hz => ?_)
      equation := fun t ht x => ?_ }
  · rw [sO t ht]
    exact hc.periodic t ht
  · rw [sO t ht]
    exact hc.wA_regular t ht
  · rw [sO t ht]
    exact hc.immersed t ht x
  · exact congrArg (fun gamma : ℝ → M =>
      (⟨gamma z.1, jV (n := n) gamma z.1⟩ : TangentBundle (𝓡 n) M))
      (sO z.2 hz.2)
  · exact congrArg (fun gamma : ℝ → M =>
      (⟨gamma z.1, adK F (fun x _ => gamma x) z.2 z.1⟩ :
        TangentBundle (𝓡 n) M)) (sO z.2 hz.2)
  · have heq : (fun s => d x s) =ᶠ[𝓝 t] (fun s => c x s) := by
      filter_upwards [isOpen_interior.mem_nhds ht] with s hs
      exact h s (interior_subset hs) x
    have hv : jV (n := n) (fun s => d x s) t =
        jV (n := n) (fun s => c x s) t := by
      unfold jV
      rw [heq.mfderiv_eq]
      rfl
    have hH : adK F d t x = adK F c t x :=
      congrArg (fun gamma : ℝ → M => adK F (fun y _ => gamma y) t x)
        (sO t (interior_subset ht))
    rw [hv, hH]
    exact hc.equation t ht x
theorem tDv {T : ℝ}
    (hprefix : ∀ t ∈ Ico a T, ∃ s, t < s ∧ s < T ∧
      akG F c (Icc a s)) :
    akG F c (Ico a T) := by
  have hcont {Z : Type u} [Qb Z] (f : ℝ × ℝ → Z)
      (hf : ∀ s, akG F c (Icc a s) →
        Qf f (univ ×ˢ Icc a s)) : Qf f (univ ×ˢ Ico a T) := by
    apply continuousOn_of_locally_continuousOn
    intro z hz
    obtain ⟨s, hts, _, hs⟩ := hprefix z.2 hz.2
    refine ⟨univ ×ˢ Iio s, isOpen_univ.prod isOpen_Iio, ⟨mem_univ _, hts⟩, ?_⟩
    exact (hf s hs).mono (fun y hy => ⟨mem_univ _, hy.1.2.1, hy.2.2.le⟩)
  refine
    { aIH := fun t ht => ?_
      periodic := fun t ht => ?_
      wA_regular := fun t ht => ?_
      bE3 := ?_
      immersed := fun t ht => ?_
      continuous := hcont _ (fun _ hs => hs.continuous)
      bbX := hcont _ (fun _ hs => hs.bbX)
      bdC := hcont _ (fun _ hs => hs.bdC)
      equation := fun t ht => ?_ }
  · obtain ⟨s, hts, _, hs⟩ := hprefix t ht
    exact hs.aIH ⟨ht.1, hts.le⟩
  · obtain ⟨s, hts, _, hs⟩ := hprefix t ht
    exact hs.periodic t ⟨ht.1, hts.le⟩
  · obtain ⟨s, hts, _, hs⟩ := hprefix t ht
    exact hs.wA_regular t ⟨ht.1, hts.le⟩
  · rw [interior_Ico]
    apply contMDiffOn_of_locally_contMDiffOn
    intro z hz
    obtain ⟨s, hts, _, hs⟩ := hprefix z.2 (Ioo_subset_Ico_self hz.2)
    refine ⟨univ ×ˢ Iio s, isOpen_univ.prod isOpen_Iio, ⟨mem_univ _, hts⟩, ?_⟩
    apply hs.bE3.mono
    rw [interior_Icc]
    exact fun y hy => ⟨mem_univ _, hy.1.2.1, hy.2.2⟩
  · obtain ⟨s, hts, _, hs⟩ := hprefix t ht
    exact hs.immersed t ⟨ht.1, hts.le⟩
  · rw [interior_Ico] at ht
    obtain ⟨s, hts, _, hs⟩ := hprefix t (Ioo_subset_Ico_self ht)
    exact hs.equation t (by rw [interior_Icc]; exact ⟨ht.1, hts⟩)
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
open Set Filter Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem pgf
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {f : Qa ℝ (Fin n) → G.f9.carrier}
    (hf : Qg (𝓡 n) (𝓡 n) ∞ f U) (r : ℕ)
    {K : Set (ℝ × Qa ℝ (Fin n))} (hK : Qh K)
    (hKU : K ⊆ Ioo a b ×ˢ U) :
    Jg
      (fun k => iteratedFDeriv ℝ r (fun z : ℝ × Qa ℝ (Fin n) =>
        ((S.flow (G.subsequence k)).w9 z.1).c7
          (fun y => ((G.embedding k).toFun (0, f y)).2) z.2))
      (iteratedFDeriv ℝ r (fun z : ℝ × Qa ℝ (Fin n) =>
        (G.m4.w9 z.1).c7 f z.2)) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_Ioo.prod hU)).mp ?_ K hKU hK
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z hz
  let q := f z.2
  let c := extChartAt (𝓡 n) q
  let V := U ∩ f ⁻¹' c.source
  have hV : IsOpen V := hf.continuousOn.isOpen_inter_preimage hU
    (isOpen_extChartAt_source (I := 𝓡 n) q)
  have hzV : z.2 ∈ V := ⟨hz.2, mem_extChartAt_source q⟩
  let α : Qa ℝ (Fin n) → Qa ℝ (Fin n) := c ∘ f
  have hα : Qp ℝ ∞ α V := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (contMDiffOn_extChartAt (n := ∞) (x := q)).comp (hf.mono inter_subset_left)
      (fun _ hx => by simpa only [c, extChartAt_source] using hx.2)
  have hαV : MapsTo α V c.target := fun x hx => c.map_source hx.2
  have hB₀ : Qp ℝ ∞
      (fun y : ℝ × Qa ℝ (Fin n) =>
        (G.m4.w9 y.1).c7 c.symm y.2) (Ioo a b ×ˢ c.target) := by
    intro y hy
    exact (G.m4.flow.smooth.cbK isOpen_Ioo
      ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hy.2)) hy.1).contDiffWithinAt
  have nQ := p5m isOpen_Ioo hV
    (isOpen_extChartAt_target (I := 𝓡 n) q) hα hαV hB₀
    (G.p5n hzero q)
    (fun m A hA hAU => G.p5o hzero q m hA hAU)
  obtain ⟨C, hC, hzC, hCV⟩ := exists_compact_between isCompact_singleton hV
    (singleton_subset_iff.mpr hzV)
  have hCf : Qf f C := hf.continuousOn.mono (hCV.trans inter_subset_left)
  obtain ⟨s, hs⟩ := G.aoZ (hC.image_of_continuousOn hCf)
  let W := Ioo a b ×ˢ interior C
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_interior
  have hzW : z ∈ W := ⟨hz.1, hzC (mem_singleton z.2)⟩
  have hWV : W ⊆ Ioo a b ×ˢ V := fun y hy => ⟨hy.1, hCV (interior_subset hy.2)⟩
  obtain ⟨A, ⟨hAn, hA⟩, hAW⟩ := (compact_basis_nhds z).mem_iff.mp (hW.mem_nhds hzW)
  refine ⟨A, nhdsWithin_le_nhds hAn, ((nQ r A hA (hAW.trans hWV)).congr ?_).congr_right ?_⟩
  · filter_upwards [eventually_ge_atTop s] with k hk y hy
    have heq : EqOn
        (fun p : ℝ × Qa ℝ (Fin n) =>
          (G.fpv q k (p.1, α p.2)).bilinearComp
            (fderiv ℝ α p.2) (fderiv ℝ α p.2))
        (fun p : ℝ × Qa ℝ (Fin n) =>
          ((S.flow (G.subsequence k)).w9 p.1).c7
            (fun x => ((G.embedding k).toFun (0, f x)).2) p.2) W := by
      intro p hp
      have hpV := (hWV hp).2
      have hfs : f p.2 ∈ G.exhaustion k :=
        G.auQ hk (hs (mem_image_of_mem f (interior_subset hp.2)))
      let ψ := fun x => ((G.embedding k).toFun (0, c.symm x)).2
      have hψ : Qi (𝓡 n) (𝓡 n) ψ (α p.2) := by
        have hcs : c.symm (α p.2) = f p.2 := c.left_inv hpV.2
        have hh := (G.embedding k).aVQ (G.ae9 k) hzero hfs
        rw [← hcs] at hh
        exact (hh.comp _ ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
          ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds (hαV hpV)))).mdifferentiableAt
            (by simp)
      have bzH : ψ ∘ α =ᶠ[𝓝 p.2]
          (fun x => ((G.embedding k).toFun (0, f x)).2) := by
        filter_upwards [hV.mem_nhds hpV] with x hx
        dsimp only [ψ, α, Function.comp_apply]
        rw [c.left_inv hx.2]
      ext v w
      exact ((S.flow (G.subsequence k)).w9 p.1).c7r
        hψ ((hα.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)) bzH v w
    exact (baA hW heq r) (hAW hy)
  · intro y hy
    have heq : EqOn
        (fun p : ℝ × Qa ℝ (Fin n) =>
          ((G.m4.w9 p.1).c7 c.symm (α p.2)).bilinearComp
            (fderiv ℝ α p.2) (fderiv ℝ α p.2))
        (fun p : ℝ × Qa ℝ (Fin n) =>
          (G.m4.w9 p.1).c7 f p.2) W := by
      intro p hp
      have hpV := (hWV hp).2
      have bzH : c.symm ∘ α =ᶠ[𝓝 p.2] f := by
        filter_upwards [hV.mem_nhds hpV] with x hx
        exact c.left_inv hx.2
      ext v w
      exact (G.m4.w9 p.1).c7r
        (((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
          ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds (hαV hpV))).mdifferentiableAt
            (by simp))
        ((hα.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)) bzH v w
    exact (baA hW heq r) (hAW hy)
end PoincareMT.adL
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bfX
theorem yzw
    {α : Type*} {l : Filter α} {f g h : α → ℝ} {r : ℝ}
    (htrace : Tendsto (fun i => f i + g i + h i) l (𝓝 (3 * r)))
    (zQ : Tendsto (fun i => f i ^ 2 + g i ^ 2 + h i ^ 2) l (𝓝 (3 * r ^ 2))) :
    Tendsto f l (𝓝 r) ∧ Tendsto g l (𝓝 r) ∧ Tendsto h l (𝓝 r) := by
  let d (i : α) := (f i - r) ^ 2 + (g i - r) ^ 2 + (h i - r) ^ 2
  have hd : Tendsto d l (𝓝 0) := by
    have ht := (zQ.sub (htrace.const_mul (2 * r))).add_const (3 * r ^ 2)
    convert ht using 1
    · funext i
      dsimp only [d]
      ring
    · congr 1
      ring
  have xO (u : α → ℝ) (hu : ∀ i, (u i - r) ^ 2 ≤ d i) :
      Tendsto u l (𝓝 r) := by
    have hs : Tendsto (fun i => (u i - r) ^ 2) l (𝓝 0) :=
      squeeze_zero (fun i => sq_nonneg _) hu hd
    have habs := Real.continuous_sqrt.continuousAt.tendsto.comp hs
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.dist_eq] using habs
  refine ⟨xO f ?_, xO g ?_, xO h ?_⟩
  · intro i
    dsimp only [d]
    nlinarith [sq_nonneg (g i - r), sq_nonneg (h i - r)]
  · intro i
    dsimp only [d]
    nlinarith [sq_nonneg (f i - r), sq_nonneg (h i - r)]
  · intro i
    dsimp only [d]
    nlinarith [sq_nonneg (f i - r), sq_nonneg (g i - r)]
theorem yzx
    {M : Type*} [Qb M] [T2Space M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (hD : D.adt) (x : M) :
    ∃ l m n : ℝ,
      D.aF x = 2 * (l + m + n) ∧
      D.iQ x ^ 2 = 4 * (l ^ 2 + m ^ 2 + n ^ 2) ∧
      (letI : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      ∀ c : ℝ, 0 ≤ c →
        (D.a4s hD x ∈ a1Q c ↔ 0 ≤ n ∧ l ≤ c * n)) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨b, hsym, d7, hunit, hpair, k, e, horder, bxu, asM, hscalar, hnorm⟩ :=
    D.jf2 hD x
  refine ⟨k 0, k 1, k 2, hscalar, hnorm, fun c hc => ?_⟩
  rw [D.mcr hD x b,
    jZN, mck]
  exact mcb hsym e bxu horder hc
theorem yzz
    {α : Type*} {l : Filter α}
    {M : α → Type*} [∀ i, Qb (M i)] [∀ i, T2Space (M i)]
    [∀ i, Qd (Qa ℝ (Fin 3)) (M i)]
    [∀ i, Qe (𝓡 3) ∞ (M i)]
    {g : ∀ i, RiemannianMetric 3 (M i)} (D : ∀ i, aO (g i))
    (hD : ∀ i, (D i).adt) (x : ∀ i, M i)
    {r : ℝ} (hr : 0 < r)
    (hscalar : Tendsto (fun i => (D i).aF (x i)) l (𝓝 (6 * r)))
    (hnorm : Tendsto (fun i => (D i).iQ (x i) ^ 2) l (𝓝 (12 * r ^ 2)))
    {c : ℝ} (hc : 1 < c) :
    ∀ᶠ i in l,
      letI : Bundle.RiemannianBundle (Qc (𝓡 3) : M i → Type _) :=
        ⟨(g i).toRiemannianMetric⟩
      (D i).a4s (hD i) (x i) ∈ a1Q c := by
  choose f g' h htrace zQ hcone using
    fun i => yzx (D i) (hD i) (x i)
  have ht : Tendsto (fun i => f i + g' i + h i) l (𝓝 (3 * r)) := by
    have hh := hscalar.div_const 2
    simpa only [htrace, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      show 6 * r / 2 = 3 * r by ring] using hh
  have he : Tendsto (fun i => f i ^ 2 + g' i ^ 2 + h i ^ 2) l (𝓝 (3 * r ^ 2)) := by
    have hh := hnorm.div_const 4
    simpa only [zQ, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0),
      show 12 * r ^ 2 / 4 = 3 * r ^ 2 by ring] using hh
  obtain ⟨hf, _, hh⟩ := yzw ht he
  have hpos := (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt hh hr
  have hratio := hf.eventually_lt (hh.const_mul c) (by nlinarith : r < c * r)
  filter_upwards [hpos, hratio] with i hi hi'
  exact (hcone i c (by linarith)).mpr ⟨hi.le, hi'.le⟩
end PoincareMT.bfX
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology InnerProductSpace
namespace PoincareMT.bfX
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
local instance (x : M) : FiniteDimensional ℝ (Qc (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
private theorem mce
    {g : RiemannianMetric 3 M} (D : aO g)
    (hD : D.adt) (x : M) :
    letI : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ v w : Qc (𝓡 3) x,
      D.bed x ![v, w] = inner ℝ v
        (aei.a7F.symm (D.a4s hD x) w) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro v w
  calc
    _ = D.a4s hD x ![v, w] := (D.cJR hD x _).symm
    _ = aei.bOI
        (aei.a7F.symm (D.a4s hD x)).toLinearMap
          ![v, w] := congrArg (fun T : aei (Qc (𝓡 3) x) 2 => T ![v, w])
            (aei.a7F.apply_symm_apply (D.a4s hD x)).symm
    _ = _ := rfl
theorem p3m
    {g : RiemannianMetric 3 M} (D : aO g)
    (hD : D.adt) (x : M) (c : ℝ) :
    letI : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    D.a4s hD x ∈ a1Q c ↔
      (∀ v : Qc (𝓡 3) x, g.inner x v v = 1 →
        0 ≤ D.bed x ![v, v]) ∧
      ∀ v w : Qc (𝓡 3) x, g.inner x v v = 1 → g.inner x w w = 1 →
        D.bed x ![v, v] ≤ c * D.bed x ![w, w] := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A := aei.a7F.symm (D.a4s hD x)
  have hpair (v w : Qc (𝓡 3) x) :
      inner ℝ v (A w) = D.bed x ![v, w] :=
    (mce D hD x v w).symm
  have hsym : A.toLinearMap.IsSymmetric := by
    intro v w
    change inner ℝ (A v) w = inner ℝ v (A w)
    rw [real_inner_comm, hpair, hpair]
    exact D.pE0 hD x w v
  have hunit (v : Qc (𝓡 3) x) : ‖v‖ = 1 ↔ g.inner x v v = 1 := by
    change ‖v‖ = 1 ↔ inner ℝ v v = 1
    rw [real_inner_self_eq_norm_sq]
    constructor
    · intro h
      rw [h]
      norm_num
    · intro h
      nlinarith [norm_nonneg v]
  change (A.toLinearMap.IsSymmetric ∧ _ ∧ _) ↔ _
  dsimp only [A] at hpair
  simp only [hsym, true_and, hpair, hunit]
private theorem yza
    {g : RiemannianMetric 3 M} (D : aO g)
    (hD : D.adt) (x : M)
    (a : ℝ) (v w : Qc (𝓡 3) x) :
    D.bed x ![a • v, a • w] =
      a ^ 2 * D.bed x ![v, w] := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [mce D hD x,
    mce D hD x]
  simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
  ring
variable [Qv M] [Jc M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qw M]
  {K : oz 3 M} {τ : ℝ}
theorem pdU
    (R : aUH K τ) {t : ℝ} (ht : t < 0)
    (hsource : (K.flow.connection (τ * t)).adt)
    (yzb : (R.flow.connection t).adt)
    (x : M) (c : ℝ)
    (hmem : letI : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
        ⟨(R.flow.metric t).toRiemannianMetric⟩
      (R.flow.connection t).a4s yzb x ∈ a1Q c) :
    letI : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
      ⟨(K.flow.metric (τ * t)).toRiemannianMetric⟩
    (K.flow.connection (τ * t)).a4s hsource x ∈ a1Q c := by
  rw [p3m] at hmem ⊢
  have hτ : τ ≠ 0 := R.ai5.ne'
  have yT : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt R.ai5.le
  have hunit (v : Qc (𝓡 3) x)
      (hv : (K.flow.metric (τ * t)).inner x v v = 1) :
      (R.flow.metric t).inner x (Real.sqrt τ • v) (Real.sqrt τ • v) = 1 := by
    rw [R.dVx t ht]
    simp only [map_smul, smul_apply, smul_eq_mul, hv]
    field_simp [hτ]
    nlinarith [yT]
  have heval (v w : Qc (𝓡 3) x) :
      (R.flow.connection t).bed x ![v, w] =
        (K.flow.connection (τ * t)).bed x ![v, w] := by
    change ((R.flow.connection t).aF x / 2) * (R.flow.metric t).inner x v w -
        (R.flow.connection t).e4 x v w =
      ((K.flow.connection (τ * t)).aF x / 2) *
          (K.flow.metric (τ * t)).inner x v w - (K.flow.connection (τ * t)).e4 x v w
    rw [R.dDt t ht, R.dVx t ht, R.e4_scale t ht]
    field_simp [hτ]
  have abK (v : Qc (𝓡 3) x) :
      (R.flow.connection t).bed x ![Real.sqrt τ • v, Real.sqrt τ • v] =
        τ * (K.flow.connection (τ * t)).bed x ![v, v] := by
    rw [heval, yza _ hsource, yT]
  constructor
  · intro v hv
    have h := hmem.1 (Real.sqrt τ • v) (hunit v hv)
    rw [abK] at h
    exact (mul_nonneg_iff_of_pos_left R.ai5).mp h
  · intro v w hv hw
    have h := hmem.2 (Real.sqrt τ • v) (Real.sqrt τ • w) (hunit v hv) (hunit w hw)
    rw [abK, abK] at h
    apply (mul_le_mul_iff_right₀ R.ai5).mp
    simpa only [mul_left_comm] using h
end PoincareMT.bfX
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable def bpe (g : RiemannianMetric n M)
    (f : aZ → M) (p : aZ) : ℝ :=
  g.inner (f p) (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 0))
    (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 0))
theorem mbT (g : RiemannianMetric n M)
    (f : aZ → M) (p : aZ) :
    0 ≤ bpe g f p := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact real_inner_self_nonneg (x := mfderiv (𝓡 2) (𝓡 n) f p
    (EuclideanSpace.basisFun (Fin 2) ℝ 0))
theorem mbU (g : RiemannianMetric n M)
    (f : aZ → M) (hc : bEF g f)
    (p : aZ) (v w : Qc (𝓡 2) p) :
    g.inner (f p) (mfderiv (𝓡 2) (𝓡 n) f p v) (mfderiv (𝓡 2) (𝓡 n) f p w) =
      bpe g f p * cys p v w := by
  obtain ⟨s, -, hs⟩ := hc p
  have he : cys p (EuclideanSpace.basisFun (Fin 2) ℝ 0)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1 := by
    rw [eIh]
    change inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1
    simp only [real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one, one_pow]
  have jg : bpe g f p = s := by
    unfold bpe
    rw [hs, he, mul_one]
  rw [jg]
  exact hs v w
theorem yxN (g : RiemannianMetric n M)
    (f : aZ → M) (hc : bEF g f) (p : aZ) :
    bpe g f p = 0 ↔ p ∈ dka (n := n) f := by
  constructor
  · intro h
    change mfderiv (𝓡 2) (𝓡 n) f p = 0
    ext v
    change mfderiv (𝓡 2) (𝓡 n) f p v = 0
    by_contra hv
    have hp := g.pos (f p) _ hv
    rw [mbU g f hc, h, zero_mul] at hp
    exact lt_irrefl 0 hp
  · intro h
    change mfderiv (𝓡 2) (𝓡 n) f p = 0 at h
    simp [bpe, h]
theorem fpf (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qr (𝓡 2) (𝓡 n) ∞ f)
    (hc : bEF g f) :
    Qr (𝓡 2) 𝓘(ℝ, ℝ) ∞ (bpe g f) := by
  intro p
  let v : Qc (𝓡 2) p := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let V := FiberBundle.extend aW v
  have hV : Qt (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
      (fun q => (⟨q, V q⟩ : TangentBundle (𝓡 2) aZ)) p :=
    FiberBundle.contMDiffAt_extend (𝓡 2) aW v
  let A : aZ → ℝ := fun q =>
    q6.aGB (n := 2) g f q (V q) (V q)
  let B : aZ → ℝ := fun q => auC.inner q (V q) (V q)
  have hA : Qt (𝓡 2) 𝓘(ℝ, ℝ) ∞ A p := by
    have h := (q6.eIA g (hf p)).clm_bundle_apply₂
      (F₃ := ℝ) (E₃ := Bundle.Trivial aZ ℝ) hV hV
    simpa using (Bundle.contMDiffAt_totalSpace.mp h).2
  have hB : Qt (𝓡 2) 𝓘(ℝ, ℝ) ∞ B p := by
    have h := (auC.contMDiff p).clm_bundle_apply₂
      (F₃ := ℝ) (E₃ := Bundle.Trivial aZ ℝ) hV hV
    simpa using (Bundle.contMDiffAt_totalSpace.mp h).2
  have hBp : B p = 1 := by
    dsimp only [B, V]
    rw [FiberBundle.extend_apply_self, d3L,
      eIh]
    change inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1
    simp only [real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one, one_pow]
  have hne : B p ≠ 0 := by rw [hBp]; norm_num
  apply (hA.div₀ hB hne).congr_of_eventuallyEq
  filter_upwards [hB.continuousAt.eventually_ne hne] with q hq
  change bpe g f q = A q / B q
  dsimp only [A, B]
  rw [q6.bEG, mbU g f hc,
    d3L]
  exact (mul_div_cancel_right₀ _ hq).symm
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30.Cylinder
noncomputable def mfT (F : uO.{u}) (b : F.alS)
    (origin scale : ℝ) (jg : 0 < scale) {I : Set ℝ}
    (hI : I ⊆ (fun s : ℝ => origin + s / scale) ⁻¹' (F.box b).interval) :
    abI F (F.box b).carrier origin scale I univ where
  iO := jg
  forward s hs := (F.box b).forward (origin + s / scale) (hI hs)
  inverse s hs := (F.box b).inverse (origin + s / scale) (hI hs)
  aa6 s hs := ((F.box b).aa6 _ (hI hs)).contMDiffOn
  yF s hs := by
    simpa only [image_univ] using (F.box b).yF _ (hI hs)
  tA s hs x _ := (F.box b).tA _ (hI hs) x
  z7 s hs := by
    simpa only [image_univ] using (F.box b).z7 _ (hI hs)
  embedding := by
    have lB : Topology.IsEmbedding (fun s : I => origin + s.val / scale) :=
      (bLZ scale jg origin).symm.toHomeomorph.isEmbedding.comp
        Topology.IsEmbedding.subtypeVal
    exact (F.ctu b).isEmbedding.comp
      ((lB.codRestrict (F.box b).interval (fun s => hI s.property)).prodMap
        Topology.IsEmbedding.subtypeVal)
  aAZ s _ x _ := by
    refine ⟨b, x, 1, zero_lt_one, ?_⟩
    intro s' hs' _
    exact ⟨hI hs', rfl⟩
@[simp] theorem afoP (F : uO.{u}) (b : F.alS)
    (origin scale : ℝ) (jg : 0 < scale) {I : Set ℝ}
    (hI : I ⊆ (fun s : ℝ => origin + s / scale) ⁻¹' (F.box b).interval)
    (s : ℝ) (hs : s ∈ I) (x : (F.box b).carrier.carrier) :
    (mfT F b origin scale jg hI).aaF s hs x =
      (⟨origin + s / scale, (F.box b).forward _ (hI hs) x⟩ : F.point) := rfl
@[simp] theorem afoQ (F : uO.{u}) (b : F.alS)
    (origin scale : ℝ) (jg : 0 < scale) {I : Set ℝ}
    (hI : I ⊆ (fun s : ℝ => origin + s / scale) ⁻¹' (F.box b).interval)
    (s : ℝ) (hs : s ∈ I) (x : (F.box b).carrier.carrier)
    (v w : Qc (𝓡 3) x) :
    (mfT F b origin scale jg hI).abL s hs x v w =
      scale * ((F.box b).flow.metric (origin + s / scale)).inner x v w := by
  exact congrArg (scale * ·) ((F.box b).amg _ (hI hs) x v w)
theorem p75
    {F : uO.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI F C origin scale I U) (hI : I.OrdConnected)
    {x : C.carrier} (hx : x ∈ U) (b : F.alS) (y : (F.box b).carrier.carrier)
    {s : ℝ} (hs : s ∈ I) (hb : origin + s / scale ∈ (F.box b).interval)
    (nZ : e.forward s hs x = (F.box b).forward _ hb y) :
    ∀ t (ht : t ∈ I) (htb : origin + t / scale ∈ (F.box b).interval),
      e.forward t ht x = (F.box b).forward _ htb y := by
  let K := I ∩ (fun t : ℝ => origin + t / scale) ⁻¹' (F.box b).interval
  have hK : K.OrdConnected := hI.inter ((F.box b).flow.interval.preimage_mono
    (p76 scale e.iO origin).monotone)
  let eK := restrict e (show K ⊆ I from inter_subset_left) Subset.rfl
  let eB := mfT F b origin scale e.iO
    (show K ⊆ (fun t : ℝ => origin + t / scale) ⁻¹' (F.box b).interval from
      inter_subset_right)
  have heq : eK.aaF s ⟨hs, hb⟩ x = eB.aaF s ⟨hs, hb⟩ y :=
    congrArg (fun z => (⟨origin + s / scale, z⟩ : F.point)) nZ
  have hall := j0O eK eB hK hx (mem_univ y) ⟨hs, hb⟩ heq
  intro t ht htb
  exact eq_of_heq (Sigma.mk.inj_iff.mp (hall t ⟨ht, htb⟩)).2
end PoincareMT.M30.Cylinder
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem yOr
    (S : aew.{u}) (T B : ℕ → ℝ)
    (hprefix : ∀ n : ℕ, ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∀ j : ℕ, j ≤ n → ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta →
        ∀ᶠ k : ℕ in atTop,
          Nonempty (aJN S (phi k) A (T j) (B j) eta)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
      ∀ j : ℕ, ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta →
        ∀ᶠ k : ℕ in atTop,
          Nonempty (aJN S (sigma k) A (T j) (B j) eta) := by
  let W (n : ℕ) : ℝ := (n : ℝ) + 1
  let error (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; positivity
  have yJ (n : ℕ) : 0 < error n := by dsimp [error]; positivity
  have hrows : ∀ n : ℕ, ∃ᶠ k : ℕ in atTop,
      ∀ j : ℕ, j ≤ n →
        Nonempty (aJN S k (W n) (T j) (B j) (error n)) := by
    intro n
    obtain ⟨phi, jw, yOs⟩ := hprefix n
    have hfinite : ∀ᶠ k : ℕ in atTop, ∀ j ∈ Finset.range (n + 1),
        Nonempty (aJN S (phi k) (W n) (T j) (B j)
          (error n)) := by
      apply (Filter.eventually_all_finset (Finset.range (n + 1))).2
      intro j hj
      exact yOs j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        (W n) (hW n) (error n) (yJ n)
    apply frequently_atTop.2
    intro N
    obtain ⟨k, hkN, hk⟩ := ((eventually_ge_atTop N).and hfinite).exists
    refine ⟨phi k, hkN.trans (jw.id_le k), ?_⟩
    intro j hj
    exact hk j (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
  obtain ⟨sigma, oO, hrow⟩ := extraction_forall_of_frequently hrows
  refine ⟨sigma, oO, ?_⟩
  intro j A _hA eta jh
  have abo : ∀ᶠ k : ℕ in atTop, A ≤ W k := by
    filter_upwards [(tendsto_natCast_atTop_atTop :
      Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop).eventually
        (eventually_ge_atTop A)] with k hk
    dsimp only [W]
    linarith
  have cQ : ∀ᶠ k : ℕ in atTop, error k ≤ eta := by
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (Iio_mem_nhds jh)] with k hk
    exact le_of_lt hk
  filter_upwards [eventually_ge_atTop j, abo, cQ] with k hjk hAk hek
  obtain ⟨E⟩ := hrow k j hjk
  have hball : S.aj2 (sigma k) A ⊆ S.aj2 (sigma k) (W k) := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hAk (Real.sqrt_nonneg _)))
  refine ⟨{
    embedding := Cylinder.restrict E.embedding Subset.rfl hball
    aL2 := fun hs x hx => E.aL2 hs x (hball hx)
    apC := fun s hs x hx => E.apC s hs x (hball hx)
    bA1 := ?_ }⟩
  intro s hs x hx
  exact (E.bA1 s hs x (hball hx)).trans
    (mul_le_mul_of_nonneg_right hek (S.aez (sigma k)).le)
theorem yN8
    (S : aew.{u}) (T B : ℕ → ℝ)
    (hprefix : ∀ n : ℕ, ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∀ j : ℕ, j ≤ n → ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta →
        ∀ᶠ k : ℕ in atTop,
          Nonempty (aJN S (phi k) A (T j) (B j) eta)) :
    ∃ sigma : ℕ → ℕ, ∃ oO : StrictMono sigma,
      ∀ j : ℕ, ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta →
        ∀ᶠ k : ℕ in atTop,
          Nonempty (aJN
            (bGt S sigma oO) k A (T j) (B j) eta) := by
  obtain ⟨sigma, oO, hC⟩ := yOr S T B hprefix
  refine ⟨sigma, oO, ?_⟩
  intro j A hA eta jh
  filter_upwards [hC j A hA eta jh] with k hk
  obtain ⟨E⟩ := hk
  exact ⟨{
    embedding := E.embedding
    aL2 := E.aL2
    apC := E.apC
    bA1 := E.bA1 }⟩
end PoincareMT.M30
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qv M] [Jc M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qw M]
structure fjE (K : oz 3 M) (C : ℝ) where
  compact : Qh (Set.univ : Set M)
  positive : bTx K 0
  topology :
    Nonempty (aDp .bFK (Set.univ : Set M)) ∨
      Nonempty (aDp .boG (Set.univ : Set M))
  bIJ : ∀ x : M,
    C ^ (-1 / 2 : ℝ) * (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ) <
      au4 (K.flow.metric 0) Set.univ
  bvH : ∀ x : M,
    au4 (K.flow.metric 0) Set.univ <
      C * (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ)
  lB7 : ∀ x : M,
    ENNReal.ofReal (C⁻¹ * (K.flow.connection 0).aF x ^ (-3 / 2 : ℝ)) <
      m7 (K.flow.metric 0) Set.univ
  lB8 : ∀ x : M,
    m7 (K.flow.metric 0) Set.univ <
      ENNReal.ofReal (C * (K.flow.connection 0).aF x ^ (-3 / 2 : ℝ))
  fSh : ∀ x y : M, ∀ a b : Qc (𝓡 3) y,
    (K.flow.metric 0).inner y a a = 1 →
    (K.flow.metric 0).inner y b b = 1 →
    (K.flow.metric 0).inner y a b = 0 →
      C⁻¹ * (K.flow.connection 0).aF x <
        (K.flow.connection 0).oH y a b ∧
      (K.flow.connection 0).oH y a b <
        C * (K.flow.connection 0).aF x
def fjF (K : oz 3 M) (C : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ B < C ∧ ∀ t, t ≤ 0 → ∀ x : M,
    0 < (K.flow.connection t).aF x ∧
    aje (K.flow.metric t) (K.flow.connection t) x ≤
      B * (K.flow.connection t).aF x ^ (3 / 2 : ℝ) ∧
    ∃ d : ℝ,
      Qn (fun s => (K.flow.connection s).aF x) d (Set.Iic 0) t ∧
      |d| ≤ B * (K.flow.connection t).aF x ^ 2
inductive cbz (K : oz 3 M)
    (epsilon C : ℝ) : Prop where
  | round (ae4v : aWx K)
      (quotient : o9I K)
  | gCt (geometry : fjE K C)
  | eR0 (iG : dcm K 0 epsilon C)
      (positive : bTx K 0)
      (topology :
        Nonempty (aDp .bFK (Set.univ : Set M)) ∨
          Nonempty (aDp .boG (Set.univ : Set M)))
      (coverage : ∀ x : M, x ∈ iG.as9.cap.core ∨ x ∈ iG.azi.cap.core ∨
        ∃ N : amh K 0 epsilon, N.center = x)
  | gCu (iG : do6 K 0 epsilon C)
      (positive : bTx K 0)
      (identification : Diffeomorph (𝓡 3) (𝓡 3) (Qa ℝ (Fin 3)) M ∞)
      (coverage : ∀ x : M, x ∈ iG.cap.cap.core ∨
        ∃ N : amh K 0 epsilon, N.center = x)
  | gCv (model : ais K)
      (iG : do6 K 0 epsilon C)
      (coverage : ∀ x : M, x ∈ iG.cap.cap.core ∨
        ∃ N : amh K 0 epsilon, N.center = x)
  | cSl (model : bfV K)
      (iG : lB9 K 0 epsilon)
  | fjG (model : bvY K)
structure v5M
    (K : oz 3 M) (epsilon C : ℝ) : Prop where
  epsilon_pos : 0 < epsilon
  an2 : 0 < C
  alternatives : cbz K epsilon C
  derivatives : fjF K C
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal Topology
noncomputable section
universe u
namespace PoincareMT
theorem pcy :
    Qr ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ∞ a0N := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  exact (contMDiff_neg_sphere (E := Qa ℝ (Fin 3)) (n := 2)).prodMap
    (contMDiff_neg 𝓘(ℝ, ℝ) ∞ (G := ℝ))
theorem wa4 (p : aZ × ℝ) :
    a0N p ≠ p := by
  intro h
  exact (ne_neg_of_mem_unit_sphere ℝ p.1) (congrArg Prod.fst h).symm
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qv M] [Jc M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qw M]
  {K : oz 3 M}
def bvY.lDS
    (F : bvZ) (q : aZ × ℝ → M)
    (hq : Function.Surjective q)
    (hd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q)
    (abD : ∀ p p', q p = q p' ↔ p' = p ∨ p' = (-p.1, p.2))
    (d7 : ∀ t, t ≤ 0 → ∀ p : aZ × ℝ,
      ∀ v w : Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) p,
        (K.flow.metric t).inner (q p)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) q p v)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) q p w) =
          F.bmR t p v w) : bvY K := by
  let h := eva.lDT q hq hd abD
  let e := h.choose
  have he := h.choose_spec
  exact
    { sphere := F
      cover := q
      a5J := hq
      aY4 := hd
      bTA := abD
      do8 := e
      jJN := he
      bTz := d7 }
def ais.lDS
    (F : bvZ) (q : aZ × ℝ → M)
    (hq : Function.Surjective q)
    (hd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q)
    (abD : ∀ p p', q p = q p' ↔ p' = p ∨ p' = a0N p)
    (d7 : ∀ t, t ≤ 0 → ∀ p : aZ × ℝ,
      ∀ v w : Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) p,
        (K.flow.metric t).inner (q p)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) q p v)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) q p w) =
          F.bmR t p v w) : ais K := by
  let h := eva.lDU q hq hd abD
  let e := h.choose
  let C := h.choose_spec.choose
  refine
    { sphere := F
      cmR := pcy
      fSp := wa4
      fSq := ?_
      cover := q
      a5J := hq
      aY4 := hd
      bTA := abD
      bTz := d7
      puncture := cBu
      jJO := e
      eR4 := C }
  intro t ht p v w
  have hcomp : q ∘ a0N = q := by
    funext x
    exact ((abD x (a0N x)).mpr (Or.inr rfl)).symm
  have hder (a : Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) p) :
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) q (a0N p)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
          a0N p a) =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) q p a := by
    rw [← mfderiv_comp_apply p (hd.mdifferentiable (by simp) _)
      (pcy.mdifferentiable (by simp) _), hcomp]
  rw [← d7 t ht, hder v, hder w]
  have hp := congrFun hcomp p
  change q (a0N p) = q p at hp
  rw [hp]
  exact d7 t ht p v w
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Topology
namespace PoincareMT.pcb
abbrev cBt := aZ × Ioo (-2 : ℝ) 2
def cJd (p : cBt) : cBt :=
  (-p.1, ⟨-p.2.val, by constructor <;> linarith [p.2.property.1, p.2.property.2]⟩)
theorem wac : Ql cJd :=
  continuous_fst.neg.prodMk (continuous_snd.subtype_val.neg.subtype_mk _)
@[simp] theorem ae5p (p : cBt) : cJd (cJd p) = p := by
  ext <;> simp [cJd]
def inu (p : aZ × Icc (-1 : ℝ) 1) : cBt :=
  (p.1, ⟨p.2.val, by constructor <;> linarith [p.2.property.1, p.2.property.2]⟩)
theorem wad : Ql inu :=
  continuous_fst.prodMk (continuous_snd.subtype_val.subtype_mk _)
def fj4 (p : aZ × Ioo (1 : ℝ) 2) : cBt :=
  (p.1, ⟨p.2.val, by constructor <;> linarith [p.2.property.1, p.2.property.2]⟩)
theorem pcd :
    Topology.IsOpenEmbedding fj4 := by
  let i : Ioo (1 : ℝ) 2 → Ioo (-2 : ℝ) 2 := fun t =>
    ⟨t.val, by constructor <;> linarith [t.property.1, t.property.2]⟩
  have hi : Topology.IsOpenEmbedding i :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.of_comp i
      (isOpen_Ioo (a := (1 : ℝ)) (b := 2)).isOpenEmbedding_subtypeVal
  exact Topology.IsOpenEmbedding.id.prodMap hi
theorem wae
    {M : Type*} [Qb M] [Jb M]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (abf : IsPathConnected U) (hinter : IsSimplyConnected (U ∩ V)) :
    IsSimplyConnected U := by
  let : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp abf
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, ?_⟩
  intro x p
  rw [← Path.Homotopic.Quotient.eq]
  apply VanKampen.pce U V x hU hV hcover hinter
  exact Subsingleton.elim _ _
theorem waa
    {M : Type*} [Qb M] [T2Space M]
    [Jb M] [LocallyPathConnectedSpace M]
    (f : cBt → M) (hf : IsLocalHomeomorph f)
    (abD : ∀ x y, f x = f y ↔ y = x ∨ y = cJd x) : False := by
  let C : Set M := range (f ∘ inu)
  have hC : Qh C := isCompact_range
    (hf.continuous.comp wad)
  let U : Set M := range f
  let V : Set M := Cᶜ
  have hU : IsOpen U := by
    change IsOpen (range f)
    rw [← image_univ]
    exact hf.isOpenMap _ isOpen_univ
  have hV : IsOpen V := hC.isClosed.isOpen_compl
  have hCU : C ⊆ U := by rintro _ ⟨p, rfl⟩; exact mem_range_self _
  have hcover : U ∪ V = univ := by
    ext z
    simp only [mem_union, mem_univ, iff_true]
    by_cases hz : z ∈ C
    · exact Or.inl (hCU hz)
    · exact Or.inr hz
  have lP (x : cBt) : f x ∈ C ↔ |x.2.val| ≤ 1 := by
    constructor
    · rintro ⟨y, hy⟩
      rcases (abD x (inu y)).mp hy.symm with he | he
      · have ht := congrArg (fun p : cBt => p.2.val) he
        dsimp [inu] at ht
        rw [← ht]
        exact abs_le.mpr y.2.property
      · have ht := congrArg (fun p : cBt => p.2.val) he
        dsimp [inu, cJd] at ht
        rw [← abs_neg, ← ht]
        exact abs_le.mpr y.2.property
    · intro hx
      exact ⟨(x.1, ⟨x.2.val, abs_le.mp hx⟩), rfl⟩
  let g : aZ × Ioo (1 : ℝ) 2 → M := f ∘ fj4
  have jKz : IsLocalHomeomorph g :=
    hf.comp pcd.isLocalHomeomorph
  have hginj : Function.Injective g := by
    intro x y he
    rcases (abD (fj4 x) (fj4 y)).mp he with h | h
    · exact pcd.injective h.symm
    · have ht := congrArg (fun p : cBt => p.2.val) h
      dsimp [fj4, cJd] at ht
      linarith [x.2.property.1, y.2.property.1]
  have hg : Topology.IsOpenEmbedding g := jKz.isOpenEmbedding_of_injective hginj
  have adq : U ∩ V = range g := by
    ext z
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      have hx' : 1 < |x.2.val| := lt_of_not_ge (fun h => hx ((lP x).mpr h))
      rcases lt_or_ge 0 x.2.val with hp | hn
      · exact ⟨(x.1, ⟨x.2.val, by simpa [abs_of_pos hp] using hx', x.2.property.2⟩), rfl⟩
      · refine ⟨(-x.1, ⟨-x.2.val, ?_⟩), ?_⟩
        · constructor
          · simpa [abs_of_nonpos hn] using hx'
          · linarith [x.2.property.1]
        · exact ((abD x (cJd x)).mpr (Or.inr rfl)).symm
    · rintro ⟨x, rfl⟩
      refine ⟨mem_range_self (fj4 x), ?_⟩
      intro hx
      have hb := (lP (fj4 x)).mp hx
      have hp : 0 < x.2.val := lt_trans zero_lt_one x.2.property.1
      simp only [fj4, abs_of_pos hp] at hb
      linarith [x.2.property.1]
  let : Jb (aZ × Ioo (1 : ℝ) 2) :=
    eah.jKA 1 2 (by norm_num)
  have hinter : IsSimplyConnected (U ∩ V) := by
    rw [adq]
    simpa only [image_univ] using
      (hg.isEmbedding.isSimplyConnected_image (s := univ)).mpr
        (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
  let : Jb cBt :=
    eah.jKA (-2) 2 (by norm_num)
  have abf : IsPathConnected U := by
    simpa only [image_univ] using isPathConnected_univ.image hf.continuous
  let : Jb U :=
    wae hU hV hcover abf hinter
  let : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  let F : cBt → U := fun x => ⟨f x, mem_range_self x⟩
  have b0K : IsLocalHomeomorph F :=
    IsLocalHomeomorph.of_comp (g := (Subtype.val : U → M))
      hf hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      (hf.continuous.subtype_mk _)
  have jdQ : Function.Surjective F := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have jKB (x y : cBt) : F x = F y ↔ y = x ∨ y = cJd x := by
    rw [Subtype.mk.injEq]
    exact abD x y
  have csS : IsClosedMap F := by
    have hquot := b0K.isOpenMap.isQuotientMap b0K.continuous jdQ
    intro A hA
    apply hquot.isClosed_preimage.mp
    have he : F ⁻¹' (F '' A) = A ∪ cJd ⁻¹' A := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        rcases (jKB x y).mp hyx.symm with h | h
        · exact Or.inl (h ▸ hy)
        · exact Or.inr (show cJd x ∈ A from h ▸ hy)
      · rintro (hx | hx)
        · exact ⟨x, hx, rfl⟩
        · exact ⟨cJd x, hx, ((jKB x (cJd x)).mpr (Or.inr rfl)).symm⟩
    rw [he]
    exact hA.union (hA.preimage wac)
  have c14 : IsCoveringMap F := by
    apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
    apply csS.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun y _ => ?_) b0K.isLocalHomeomorphOn
    obtain ⟨x, rfl⟩ := jdQ y
    have he : F ⁻¹' {F x} = {x, cJd x} := by
      ext y
      change F y = F x ↔ y = x ∨ y = cJd x
      rw [eq_comm, jKB]
    rw [he]
    exact (finite_singleton _).insert _
  have awv := (Poincare.Topology.d2q c14).1
  let x : cBt := (Classical.choice inferInstance, ⟨0, by norm_num⟩)
  have he := awv ((jKB x (cJd x)).mpr (Or.inr rfl))
  exact ne_neg_of_mem_unit_sphere ℝ x.1 (congrArg Prod.fst he)
end PoincareMT.pcb
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qv M] [Jc M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qw M]
  {K : oz 3 M}
theorem v6C (C : ais K) (r : ℝ) :
    C.cover ⁻¹' C.au5 r = univ ×ˢ Icc (-r) r := by
  ext p
  simp only [mem_preimage, C.dco, mem_prod, mem_univ,
    true_and, mem_Icc, abs_le]
theorem o97 (C : ais K)
    (r : ℝ) :
    C.cover ⁻¹' interior (C.au5 r) = univ ×ˢ Ioo (-r) r := by
  rw [C.aY4.isOpenMap.preimage_interior_eq_interior_preimage
    C.aY4.isLocalHomeomorph.continuous, C.v6C]
  simp only [interior_prod_eq, interior_univ, interior_Icc]
theorem c1X (C : ais K)
    (r : ℝ) (p : aZ × ℝ) :
    C.cover p ∈ interior (C.au5 r) ↔ |p.2| < r := by
  change p ∈ C.cover ⁻¹' interior (C.au5 r) ↔ _
  rw [C.o97]
  simp only [mem_prod, mem_univ, true_and, mem_Ioo, abs_lt]
theorem imD (C : ais K) (r : ℝ) :
    interior (C.au5 r) = C.cover '' (univ ×ˢ Ioo (-r) r) := by
  rw [← C.o97, image_preimage_eq _ C.a5J]
theorem imE (C : ais K)
    (r : ℝ) (p : aZ × ℝ) :
    C.cover p ∈ frontier (C.au5 r) ↔ |p.2| = r := by
  rw [(C.do9 r).isClosed.frontier_eq, mem_sdiff,
    C.dco, C.c1X]
  exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2), fun h => ⟨h.le, not_lt.mpr h.ge⟩⟩
theorem fSt (C : ais K)
    {r : ℝ} (hr : 0 ≤ r) :
    frontier (C.au5 r) = C.cover '' (univ ×ˢ {r}) := by
  ext x
  obtain ⟨p, rfl⟩ := C.a5J x
  rw [C.imE]
  constructor
  · intro hp
    by_cases hsign : 0 ≤ p.2
    · have hs : p.2 = r := by simpa only [abs_of_nonneg hsign] using hp
      exact ⟨p, ⟨mem_univ _, hs⟩, rfl⟩
    · have hs : -p.2 = r := by simpa only [abs_of_neg (lt_of_not_ge hsign)] using hp
      refine ⟨a0N p, ⟨mem_univ _, hs⟩, ?_⟩
      exact ((C.bTA p (a0N p)).mpr (Or.inr rfl)).symm
  · rintro ⟨q, hq, heq⟩
    have hmem : C.cover q ∈ frontier (C.au5 r) := by
      rw [C.imE, hq.2, abs_of_nonneg hr]
    rw [heq, C.imE] at hmem
    exact hmem
theorem jJV
    (C : ais K) {r : ℝ} (hr : 0 < r)
    {A : Set M} (hA : IsOpen A) {x : M} (hx : x ∈ frontier (C.au5 r))
    (hxA : x ∈ A) :
    ∃ U : Set M, ∃ f : M → ℝ, IsOpen U ∧ x ∈ U ∧ U ⊆ A ∧
      (∀ y ∈ U, y ∈ C.au5 r ↔ f y ≤ 0) ∧ f x = 0 ∧
      Qg (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U ∧
      ∃ d : Qc (𝓡 3) x, d ≠ 0 ∧ mvfderiv (𝓡 3) f x d ≠ 0 := by
  rw [C.fSt hr.le] at hx
  obtain ⟨⟨a, s⟩, ⟨_, hs⟩, rfl⟩ := hx
  have hs' : s = r := hs
  subst s
  let hlocal := C.aY4 (a, r)
  let e := hlocal.localInverse
  have hleft : e (C.cover (a, r)) = (a, r) :=
    hlocal.localInverse_left_inv hlocal.localInverse_mem_target
  let U : Set M := (e.source ∩ e ⁻¹' (univ ×ˢ Ioi (0 : ℝ))) ∩ A
  let g : aZ × ℝ → ℝ := fun q => q.2 - r
  have hg : Qr ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ g :=
    contMDiff_snd.sub contMDiff_const
  have he : Qg (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e e.source :=
    hlocal.localInverse_contMDiffOn
  refine ⟨U, g ∘ e, ?_, ?_, fun _ hy => hy.2, ?_, ?_, ?_, ?_⟩
  · exact (e.toOpenPartialHomeomorph.isOpen_inter_preimage
      (isOpen_univ.prod isOpen_Ioi)).inter hA
  · exact ⟨⟨hlocal.localInverse_mem_source, by simpa only [mem_preimage, hleft,
      mem_prod, mem_univ, true_and, mem_Ioi] using hr⟩, hxA⟩
  · intro y hy
    have hpos : 0 < (e y).2 := hy.1.2.2
    have hright : C.cover (e y) = y := hlocal.localInverse_right_inv hy.1.1
    rw [← hright, C.dco, hright,
      abs_of_pos hpos]
    exact sub_nonpos.symm
  · simp only [Function.comp_apply, hleft, g, sub_self]
  · exact hg.comp_contMDiffOn (he.mono (fun _ hy => hy.1.1))
  · let L := hlocal.localInverse_isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (by simp)
    let d : Qc (𝓡 3) (C.cover (a, r)) := L.symm (0, 1)
    have hLd : mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e (C.cover (a, r)) d =
        (0, 1) := L.apply_symm_apply _
    have hd : mvfderiv (𝓡 3) (g ∘ e) (C.cover (a, r)) d = 1 := by
      rw [mvfderiv_comp_apply _
        (hg.contMDiffAt.mdifferentiableAt (by simp))
        (hlocal.localInverse_mdifferentiableAt (by simp)), hLd]
      dsimp only [g]
      rw [mvfderiv_fun_sub mdifferentiableAt_snd mdifferentiableAt_const]
      simp [mvfderiv, mfderiv_snd]
      rfl
    refine ⟨d, ?_, by rw [hd]; exact one_ne_zero⟩
    intro hd0
    rw [hd0, map_zero] at hd
    exact zero_ne_one hd
end PoincareMT.ais
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qv M] [Jc M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qw M]
  {K : oz 3 M}
theorem fjR (C : ais K) :
    ¬ Qh (univ : Set M) := by
  classical
  obtain ⟨s, hs⟩ := C.a5J.hasRightInverse
  let height : M → ℝ := fun x => |(s x).2|
  have ju (p : aZ × ℝ) : height (C.cover p) = |p.2| := by
    rcases (C.bTA (s (C.cover p)) p).mp (hs (C.cover p)) with hp | hp
    · exact congrArg (fun q : aZ × ℝ => |q.2|) hp.symm
    · have h := congrArg (fun q : aZ × ℝ => |q.2|) hp
      simpa only [a0N, abs_neg] using h.symm
  have hquot := C.aY4.isOpenMap.isQuotientMap
    C.aY4.isLocalHomeomorph.continuous C.a5J
  have afe : Ql height := by
    apply hquot.continuous_iff.mpr
    have heq : height ∘ C.cover = fun p : aZ × ℝ => |p.2| :=
      funext ju
    rw [heq]
    exact continuous_snd.abs
  intro hcompact
  obtain ⟨b, hb⟩ := hcompact.bddAbove_image afe.continuousOn
  let a : aZ := Classical.choice inferInstance
  have hbound : height (C.cover (a, b + 1)) ≤ b :=
    hb (mem_image_of_mem height (mem_univ _))
  rw [ju] at hbound
  have habs := le_abs_self (b + 1)
  linarith
end PoincareMT.ais
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qv M] [Jc M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qw M]
  {K : oz 3 M}
private theorem v7o (C : ais K)
    {r : ℝ} (hr : 0 ≤ r) : InjOn C.cover (univ ×ˢ Ioi r) := by
  intro p hp q hq heq
  rcases (C.bTA p q).mp heq with he | he
  · exact he.symm
  · have hh : q.2 = -p.2 := congrArg Prod.snd he
    have hp' : r < p.2 := hp.2
    have hq' : r < q.2 := hq.2
    linarith
noncomputable def eSa (C : ais K)
    {r : ℝ} (hr : 0 ≤ r) : Qz e8 M :=
  OpenPartialHomeomorph.ofContinuousOpen
    ((C.v7o hr).toPartialEquiv C.cover (univ ×ˢ Ioi r))
    C.aY4.contMDiff.continuous.continuousOn
    C.aY4.isOpenMap (isOpen_univ.prod isOpen_Ioi)
@[simp] theorem ae4O (C : ais K)
    {r : ℝ} (hr : 0 ≤ r) (p : e8) :
    C.eSa hr p = C.cover p := rfl
@[simp] theorem ae4P (C : ais K)
    {r : ℝ} (hr : 0 ≤ r) : (C.eSa hr).source = univ ×ˢ Ioi r := rfl
theorem gCK (C : ais K)
    {r : ℝ} (hr : 0 ≤ r) : (C.eSa hr).target = (C.au5 r)ᶜ := by
  rw [C.lCs hr]
  change C.cover '' (univ ×ˢ Ioi r) = _
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, ⟨p.2, hp.2⟩), rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨(p.1, p.2.1), ⟨mem_univ _, p.2.2⟩, rfl⟩
theorem paG (C : ais K)
    {r : ℝ} (hr : 0 ≤ r) :
    Qg (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (C.eSa hr).symm (C.eSa hr).target := by
  intro x hx
  let e := C.eSa hr
  let h := C.aY4 (e.symm x)
  have he : C.cover (e.symm x) = x := e.right_inv hx
  have hc : ContinuousAt e.symm x :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hx)
  have iJ : ∀ᶠ y in 𝓝 x, e.symm y ∈ h.localInverse.target :=
    hc.preimage_mem_nhds (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)
  have hsmooth : Qt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ h.localInverse x := by
    simpa only [he] using h.localInverse_contMDiffAt
  apply ContMDiffAt.contMDiffWithinAt
  apply hsmooth.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hx, iJ] with y hy hlocal
  change e.symm y = h.localInverse y
  have hright := h.localInverse_left_inv hlocal
  change h.localInverse (e (e.symm y)) = e.symm y at hright
  rw [e.right_inv hy] at hright
  exact hright.symm
private def endLine (r s : ℝ) : ℝ := r + s / (1 - s)
private def dTa (r h : ℝ) : ℝ := (h - r) / (1 + (h - r))
private theorem lCP (r : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    endLine r s ∈ Ioi r := by
  dsimp [endLine]
  exact lt_add_of_pos_right r (div_pos hs.1 (sub_pos.mpr hs.2))
private theorem lCQ {r h : ℝ} (hh : r < h) :
    dTa r h ∈ Ioo (0 : ℝ) 1 := by
  have hd : 0 < 1 + (h - r) := by linarith
  exact ⟨div_pos (sub_pos.mpr hh) hd, (div_lt_one hd).mpr (by linarith)⟩
private theorem paH (r : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    dTa r (endLine r s) = s := by
  have hd : 1 - s ≠ 0 := ne_of_gt (sub_pos.mpr hs.2)
  dsimp [dTa, endLine]
  field_simp
  ring
private theorem jJ7 {r h : ℝ} (hh : r < h) :
    endLine r (dTa r h) = h := by
  have hd : 1 + (h - r) ≠ 0 := by linarith
  dsimp [endLine, dTa]
  field_simp
  ring
private def v7p (r : ℝ) : Ioo (0 : ℝ) 1 ≃ₜ Ioi r where
  toFun s := ⟨endLine r s.1, lCP r s.2⟩
  invFun h := ⟨dTa r h.1, lCQ h.2⟩
  left_inv s := Subtype.ext (paH r s.2)
  right_inv h := Subtype.ext (jJ7 h.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_subtype_val.div
      (continuous_const.sub continuous_subtype_val) (fun s => by linarith [s.2.2]))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.sub continuous_const).div
      (continuous_const.add (continuous_subtype_val.sub continuous_const))
      (fun h => by linarith [show r < h.1 from h.2])
private theorem v7q (r : ℝ) {s : ℝ} (hs : s < 1) :
    Qq ℝ ∞ (endLine r) s :=
  contDiffAt_const.add (contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id)
    (by linarith))
private theorem v7r {r h : ℝ} (hh : r < h) :
    Qq ℝ ∞ (dTa r) h :=
  (contDiffAt_id.sub contDiffAt_const).div
    (contDiffAt_const.add (contDiffAt_id.sub contDiffAt_const)) (by linarith)
noncomputable def fSx (C : ais K)
    {r : ℝ} (hr : 0 ≤ r) : ae2 (C.au5 r)ᶜ := by
  let e := C.eSa hr
  let h : (aZ × Ioi r) ≃ₜ (univ ×ˢ Ioi r : Set e8) :=
    (((Homeomorph.Set.univ aZ).symm).prodCongr
      (Homeomorph.refl (Ioi r))).trans (Homeomorph.Set.prod univ (Ioi r)).symm
  refine {
    homeomorph := (((Homeomorph.refl aZ).prodCongr
      (v7p r)).trans h).trans
        (e.toHomeomorphSourceTarget.trans (Homeomorph.setCongr (C.gCK hr)))
    coordinate := fun z => C.cover (z.1, endLine r z.2)
    aLn := fun z => rfl
    av5 := ?_
    inverse := fun x => ((e.symm x).1, dTa r (e.symm x).2)
    auh := ?_
    tA := ?_
    z7 := ?_
    yF := ?_ }
  · intro z hz
    exact (C.aY4.contMDiff.contMDiffAt.comp z
      (contMDiffAt_fst.prodMk
        ((v7q r hz.2.2).contMDiffAt.comp z contMDiffAt_snd))).contMDiffWithinAt
  · intro x hx
    have hm := e.map_target ((C.gCK hr).symm ▸ hx)
    exact ⟨mem_univ _, lCQ hm.2⟩
  · intro z hz
    change ((e.symm (e (z.1, endLine r z.2))).1,
      dTa r (e.symm (e (z.1, endLine r z.2))).2) = z
    rw [e.left_inv (show (z.1, endLine r z.2) ∈ e.source from
      ⟨mem_univ _, lCP r hz.2⟩)]
    exact Prod.ext rfl (paH r hz.2)
  · intro x hx
    have hm := e.map_target ((C.gCK hr).symm ▸ hx)
    change C.cover ((e.symm x).1, endLine r (dTa r (e.symm x).2)) = x
    rw [jJ7 hm.2]
    exact e.right_inv ((C.gCK hr).symm ▸ hx)
  · intro x hx
    have hx' : x ∈ e.target := (C.gCK hr).symm ▸ hx
    have hm := e.map_target hx'
    have he := (C.paG hr).contMDiffAt (e.open_target.mem_nhds hx')
    exact ((contMDiffAt_fst.comp x he).prodMk
      ((v7r hm.2).contMDiffAt.comp x
        (contMDiffAt_snd.comp x he))).contMDiffWithinAt
@[simp] theorem ae4Q (C : ais K)
    {r : ℝ} (hr : 0 ≤ r) (z : e8) :
    (C.fSx hr).coordinate z = C.cover (z.1, r + z.2 / (1 - z.2)) := rfl
theorem v7s (C : ais K)
    {r : ℝ} (hr : 0 ≤ r) :
    (C.fSx hr).asu = range (fun q => C.cover (q, r + 1)) := by
  ext x
  constructor
  · rintro ⟨⟨q, s⟩, ⟨_, hs⟩, he⟩
    have hs' : s = 1 / 2 := hs
    subst s
    exact ⟨q, by norm_num at he ⊢; exact he⟩
  · rintro ⟨q, rfl⟩
    exact ⟨(q, 1 / 2), ⟨mem_univ _, rfl⟩, by norm_num⟩
private theorem paI (r : ℝ) {s a : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) 1) :
    endLine r s < endLine r a ↔ s < a := by
  dsimp only [endLine]
  rw [add_lt_add_iff_left, div_lt_div_iff₀ (sub_pos.mpr hs.2) (sub_pos.mpr ha.2)]
  constructor <;> intro h <;> nlinarith
theorem v7i (C : ais K)
    {r : ℝ} (hr : 0 ≤ r) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    (C.fSx hr).tail false a =
      C.cover '' (univ ×ˢ Ioo r (r + a / (1 - a))) := by
  change (fun z => C.cover (z.1, endLine r z.2)) '' (univ ×ˢ Ioo 0 a) =
    C.cover '' (univ ×ˢ Ioo r (endLine r a))
  ext x
  constructor
  · rintro ⟨p, hp, he⟩
    have hs : p.2 ∈ Ioo (0 : ℝ) 1 := ⟨hp.2.1, hp.2.2.trans ha.2⟩
    exact ⟨(p.1, endLine r p.2),
      ⟨mem_univ _, lCP r hs, (paI r hs ha).mpr hp.2.2⟩, he⟩
  · rintro ⟨p, hp, he⟩
    have hs := lCQ hp.2.1
    have hlt : dTa r p.2 < a := (paI r hs ha).mp (by
      rw [jJ7 hp.2.1]
      exact hp.2.2)
    refine ⟨(p.1, dTa r p.2), ⟨mem_univ _, hs.1, hlt⟩, ?_⟩
    dsimp only
    rw [jJ7 hp.2.1]
    exact he
theorem v7t (C : ais K)
    {r : ℝ} (hr : 0 ≤ r) {h : ℝ} (hh : r < h) :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun q => C.cover (q, h)) :=
  (C.eSa hr).jea
    C.aY4.contMDiff.contMDiffOn
    (C.paG hr) (RiemannianMetric.alu 2)
    h (fun _ => ⟨mem_univ _, hh⟩)
theorem v7u (C : ais K)
    {r : ℝ} (hr : 0 ≤ r) {h₀ h₁ : ℝ} (h₀r : r < h₀) (h₁r : r < h₁) :
    at2 (C.au5 r)ᶜ
      (range (fun q => C.cover (q, h₀))) (range (fun q => C.cover (q, h₁))) := by
  let height := fun z : ℝ × aZ => (1 - z.1) * h₀ + z.1 * h₁
  have hsmooth : Qr (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ height :=
    ((contMDiff_const.sub contMDiff_fst).mul contMDiff_const).add
      (contMDiff_fst.mul contMDiff_const)
  have ju (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      r < (1 - t) * h₀ + t * h₁ :=
    convex_Ioi r h₀r h₁r (sub_nonneg.mpr ht.2) ht.1 (by ring)
  refine ⟨fun z => C.cover (z.2, height z),
    (C.aY4.contMDiff.comp (contMDiff_snd.prodMk hsmooth)).contMDiffOn,
    ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨C.v7t hr (ju t ht), ?_⟩
    rintro x ⟨q, rfl⟩
    rw [← C.gCK hr]
    exact (C.eSa hr).map_source ⟨mem_univ _, ju t ht⟩
  · simp only [height, sub_zero, one_mul, zero_mul, add_zero]
  · simp only [height, sub_self, zero_mul, one_mul, zero_add]
theorem v7e
    (C : ais K)
    {r : ℝ} (hr : 0 ≤ r) {h : ℝ} (hh : r < h) :
    at2 (C.au5 r)ᶜ (range (fun q => C.cover (q, h)))
      (C.fSx hr).asu := by
  rw [C.v7s hr]
  exact C.v7u hr hh (by linarith)
end PoincareMT.ais
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Poincare.Gluing
open scoped Manifold ContDiff Topology
namespace PoincareMT.adN
theorem zm0
    {ι : Type*} [Countable ι] {n : ℕ} {T' T : ℝ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i)) (hO : buN U hU O)
    (hclosed : ∀ i j, IsClosed {q : Piece U i × Piece U j |
      O.Rel ⟨i, q.1⟩ ⟨j, q.2⟩}) [Qw (Quotient O.setoid)]
    (F : anZ n T' T (O.cl1 U hU hO hclosed))
    {D : ℕ → d5 n} (G : ∀ k, anZ n T' T (D k))
    (ayB : ℝ → ∀ i, a7w U hU i)
    (lV : ∀ t, bK7 U hU O (ayB t))
    (hF : let C := O.cl1 U hU hO hclosed
      letI : Qb C.carrier := C.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
      F.flow.metric = fun t => bof U hU O hO (ayB t) (lV t))
    {E : ℕ → Set (Quotient O.setoid)} (hE : ∀ k, IsOpen (E k))
    (a4k : Monotone E) (a1g : (⋃ k, E k) = Set.univ)
    [T2Space (Quotient O.setoid)]
    (f : ∀ k, Quotient O.setoid → (D k).carrier)
    (hemb : ∀ k, letI : Qb (D k).carrier := (D k).topologicalSpace
      Topology.IsOpenEmbedding (fun x : E k => f k x))
    (hf : letI := atE U hU O
      ∀ k, letI : Qb (D k).carrier := (D k).topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) (D k).carrier := (D k).chartedSpace
      Jj (𝓡 n) (𝓡 n) ∞ (f k) (E k))
    {B : ι → ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ}
    (hB : ∀ i, Qf (B i) (Ioo T' T ×ˢ U i))
    (hcoeff : letI : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI : ∀ i, Qe (𝓡 n) ∞ (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
      ∀ i t, t ∈ Ioo T' T → ∀ (x : Piece U i) v w,
        (ayB t i).inner x v w = B i (t, x) v w)
    (hconv : letI : ∀ k, Qb (D k).carrier :=
        fun k => (D k).topologicalSpace
      letI : ∀ k, Qd (Qa ℝ (Fin n)) (D k).carrier :=
        fun k => (D k).chartedSpace
      letI : ∀ k, Qe (𝓡 n) ∞ (D k).carrier :=
        fun k => (D k).isManifold
      ∀ i C, Qh C → C ⊆ Ioo T' T ×ˢ U i →
      Jg
        (fun k p => ((G k).flow.metric p.1).c7
          (aeT U hU (f k ∘ O.include i)) p.2)
        (B i) atTop C) :
    let C := O.cl1 U hU hO hclosed
    letI : Qb C.carrier := C.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
    ∀ (j : ℕ) (K : Set (Quotient O.setoid)) (I : Set ℝ),
      Qh K → K ⊆ E j → Qh I → I ⊆ Ioo T' T →
      ∀ ε > 0, ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N,
        ∀ t ∈ I, ∀ x ∈ K, ∀ v w : C.tangent x,
          C.bJH (F.flow.metric t) x v ≤ 1 →
          C.bJH (F.flow.metric t) x w ≤ 1 →
          |aL1 F (G k)
              (aNa.cvw F (G k) (hE k) (f k)
                (hemb k) (hf k) (Ioo T' T)) t x v w -
            C.aGK (F.flow.metric t) x v w| < ε := by
  let C := O.cl1 U hU hO hclosed
  let : Qb C.carrier := C.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) (Quotient O.setoid) :=
    atE U hU O
  let : Qe (𝓡 n) ∞ (Quotient O.setoid) :=
    aQU U hU O hO
  let : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  let : Bundle.RiemannianBundle
      (Qc (𝓡 n) : C.carrier → Type _) :=
    ⟨(F.flow.metric 0).toRiemannianMetric⟩
  let : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, Qe (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ k, Qb (D k).carrier := fun k => (D k).topologicalSpace
  let : ∀ k, Qd (Qa ℝ (Fin n)) (D k).carrier :=
    fun k => (D k).chartedSpace
  let : ∀ k, Qe (𝓡 n) ∞ (D k).carrier := fun k => (D k).isManifold
  refine fun (j : ℕ) (Kq : Set (Quotient O.setoid)) (Iq : Set ℝ)
    hK hKj hI hIJ ε hε => ?_
  have hbase := pGj U hU O hO hE a4k a1g
    (F := fun k => f k) (hF := hf) (gSource := fun k => (G k).flow.metric)
    (g := fun i t => ayB t i) (hg := lV) (J := Ioo T' T) B
    hB hcoeff (by
      intro i C hC hCJ
      exact hconv i C hC hCJ)
    (K := Kq) (I := Iq) hK hI hIJ ε hε
  obtain ⟨N, hN⟩ := (eventually_atTop.1 hbase)
  refine ⟨max j N, Nat.le_max_left j N, ?_⟩
  intro k hk t ht x hx v w hv hw
  have hkN : N ≤ k := le_trans (le_max_right j N) hk
  have d7 : C.aGK (F.flow.metric t) x v w =
      (bof U hU O hO (fun i => ayB t i) (lV t)).inner x v w := by
    rw [hF]
    rfl
  have gFg : Real.sqrt
      ((bof U hU O hO (fun i => ayB t i) (lV t)).inner x v v) ≤ 1 := by
    simpa [d5.bJH, d5.aGK, hF] using hv
  have fG4 : Real.sqrt
      ((bof U hU O hO (fun i => ayB t i) (lV t)).inner x w w) ≤ 1 := by
    simpa [d5.bJH, d5.aGK, hF] using hw
  rw [d7]
  simpa [aNa.znZ,
    d5.aGK] using hN k hkN t ht x hx v w gFg fG4
end PoincareMT.adN
end
section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
variable {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type*} [∀ k, MetricSpace (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qe (𝓡 n) ∞ (M k)]
    {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j, TendstoLocallyUniformly
      (fun k (p : Piece U i × Piece U j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
include hD he hc jG hopen hconn hsmooth in
theorem pk9
    (hbound : ∀ i j, ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x))))
    (i₀ : ι) {C₀ : Set (Piece U i₀)} (hC₀ : Qh C₀) :
    letI : ∀ l, Qy (Piece U l) := fun l => (hU l).locallyCompactSpace
    let O := a7W (fun l q x y =>
      (hD l q).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))) L he c hc jG hopen hconn
    letI := atE U hU O
    ∀ K : Set (Quotient O.setoid), Qh K →
      ∃ V : Set (Quotient O.setoid), IsOpen V ∧ Qh (closure V) ∧
        K ∪ O.include i₀ '' C₀ ⊆ V ∧
      ∃ F : ∀ k, Quotient O.setoid → M k,
        bv5 U hU O e F V ∧
        ∀ᶠ k in atTop, Topology.IsOpenEmbedding (fun x : V => F k x) ∧
          Jj (𝓡 n) (𝓡 n) ∞ (F k) V ∧
          ∀ y ∈ C₀, F k (O.include i₀ y) = e k i₀ y := by
  classical
  let : ∀ l, Qy (Piece U l) := fun l => (hU l).locallyCompactSpace
  let hp := fun l q x y => (hD l q).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  let O := a7W hp L he c hc jG hopen hconn
  let hrel := fun l q x y => (esU hp c hc jG (i := l) (j := q)
    (x := x) (y := y)).symm
  let := znS hp O hrel L he c hc jG hopen hconn
  let := atE U hU O
  let : Qy (Quotient O.setoid) :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) (Quotient O.setoid)
  let (k : ℕ) : Nonempty (M k) := ⟨e k i₀ Classical.ofNonempty⟩
  let : ∀ l, Qd (Qa ℝ (Fin n)) (Piece U l) :=
    fun l => (hU l).isOpenEmbedding_subtypeVal.singletonChartedSpace
  have hO := cIh U hU hp L he c hc jG hopen hconn hsmooth hbound
  have axB : Qh (O.include i₀ '' C₀) :=
    hC₀.image (O.buM i₀).continuous
  obtain ⟨V₀, hV₀, zok, zol, F₀, zom, hF₀⟩ :=
    zon U hU O hO i₀ hC₀ (fun k => hopen k i₀) (fun k => hsmooth k i₀)
  have hfinite : ∀ (s : Finset (Σ i, Piece U i)) (C : ∀ a : Σ i, Piece U i, Set (Piece U a.1)),
      (∀ a ∈ s, Qh (C a)) →
      ∃ V : Set (Quotient O.setoid), IsOpen V ∧ Qh (closure V) ∧
        (O.include i₀ '' C₀ ∪ ⋃ a ∈ s, O.include a.1 '' C a) ⊆ V ∧
        ∃ F : ∀ k, Quotient O.setoid → M k,
          bv5 U hU O e F V ∧
          ∀ᶠ k in atTop, Topology.IsOpenEmbedding (fun x : V => F k x) ∧
            Jj (𝓡 n) (𝓡 n) ∞ (F k) V ∧
            ∀ y ∈ C₀, F k (O.include i₀ y) = e k i₀ y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro C _
      exact ⟨V₀, hV₀, zok, by simpa using zol, F₀, zom, Eventually.of_forall hF₀⟩
    | @insert a s ha ih =>
      intro C hC
      have hCs : ∀ b ∈ s, Qh (C b) := fun b hb => hC b (Finset.mem_insert_of_mem hb)
      obtain ⟨V, hV, _, hKV, F, ayf, hF⟩ := ih C hCs
      have hK : Qh (O.include i₀ '' C₀ ∪ ⋃ b ∈ s, O.include b.1 '' C b) :=
        axB.union (s.isCompact_biUnion fun b hb =>
          (hCs b hb).image (O.buM b.1).continuous)
      obtain ⟨A', hA', zop, ezi⟩ := exists_compact_between hK hV hKV
      obtain ⟨A, hA, hKA, hAA'⟩ := exists_compact_between hK isOpen_interior zop
      obtain ⟨B, hB, hCB⟩ := exists_compact_superset (hC a (Finset.mem_insert_self _ _))
      have hdist := zoq hD O hrel
        (fun i K hK hKV => bv5.ipr (O := O)
          hD hrel L he ayf hV i hK hKV)
        hA' hA'.isClosed ezi hB
      have yA := qkD U hU hD L he c hc jG
        hopen hconn hsmooth hbound hV ayf a.1
      obtain ⟨b, zor, mnE⟩ := zos (hU a.1)
        (O.buM a.1) (fun k => hopen k a.1) (fun k => he k a.1)
        (hc a.1) (fun k => jG k a.1) hconn hV hA hA' hAA' ezi hB
        (hF.mono fun _ hk => hk.1) hdist
        (fun x hx => by
          obtain ⟨W, hW, hxW, _, hs⟩ := yA.1 x hx
          exact ⟨W, hW, hxW, hs⟩) yA.2
      obtain ⟨G, hG⟩ := Filter.skolem.mp (mnE.mono fun _ hk => hk.2.2.2)
      let W := interior A ∪ O.include a.1 '' interior B
      have hW : IsOpen W := isOpen_interior.union (O.gM9 a.1 _ isOpen_interior)
      have hAV : interior A ⊆ V := interior_subset.trans (hAA'.trans (interior_subset.trans ezi))
      have biE : Qh (closure W) :=
        (hA.union (hB.image (O.buM a.1).continuous)).of_isClosed_subset
          isClosed_closure (closure_minimal
            (union_subset_union interior_subset (image_mono interior_subset))
            (hA.isClosed.union (hB.image (O.buM a.1).continuous).isClosed))
      refine ⟨W, hW, biE, ?_, G, ?_, ?_⟩
      · intro q hq
        rcases hq with hq | hq
        · exact Or.inl (hKA (Or.inl hq))
        · simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left] at hq
          rcases hq with hq | hq
          · exact Or.inr ((image_mono hCB) hq)
          · exact Or.inl (hKA (Or.inr hq))
      · exact ayf.extend isOpen_interior hAV isOpen_interior
          (mnE.mono fun _ hk => hk.1) zor
          (hG.mono fun _ hk => hk.2.1) (hG.mono fun _ hk => hk.2.2)
      · filter_upwards [hG, mnE, hF] with k hk hbk hFk
        exact ⟨hk.1, zot (hU a.1)
          (cxX U hU O hO a.1) (hsmooth k a.1)
          isOpen_interior isOpen_interior hAV hFk.2.1 (b k) hbk.1 hbk.2.1 hbk.2.2.1
          hk.2.1 hk.2.2, fun y hy =>
            (hk.2.1 (hKA (Or.inl (mem_image_of_mem _ hy)))).trans (hFk.2.2 y hy)⟩
  dsimp only
  intro K hK
  obtain ⟨s, C, hC, hcover⟩ := gD0 O hK hK.isClosed
  obtain ⟨V, hV, hVc, hKV, F, ayf, hF⟩ := hfinite s C hC
  refine ⟨V, hV, hVc, ?_, F, ayf, hF⟩
  rw [hcover, union_comm] at hKV
  exact hKV
include hD he hc jG hopen hconn hsmooth in
theorem zof
    (hbound : ∀ i j, ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x))))
    {i₀ : ι} (p : Piece U i₀) :
    letI : ∀ l, Qy (Piece U l) := fun l => (hU l).locallyCompactSpace
    let O := a7W (fun l q x y =>
      (hD l q).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))) L he c hc jG hopen hconn
    letI := atE U hU O
    ∀ K : Set (Quotient O.setoid), Qh K →
      ∃ V : Set (Quotient O.setoid), IsOpen V ∧ Qh (closure V) ∧
        K ∪ {O.include i₀ p} ⊆ V ∧
      ∃ F : ∀ k, Quotient O.setoid → M k,
        (∀ᶠ k in atTop, Topology.IsOpenEmbedding (fun x : V => F k x) ∧
          Jj (𝓡 n) (𝓡 n) ∞ (F k) V ∧ F k (O.include i₀ p) = e k i₀ p) ∧
        (∀ i C, Qh C → O.include i '' C ⊆ V → Jg
          (fun k x => dist (F k (O.include i x)) (e k i x)) (fun _ => 0) atTop C) ∧
        ∀ i m B, Qh B → B ⊆ Subtype.val '' (O.include i ⁻¹' V) →
          Jg (fun k => iteratedFDeriv ℝ m
            (azr U hU (fun x => Function.invFun (e k i) (F k (O.include i x)))))
            (iteratedFDeriv ℝ m id) atTop B := by
  let : ∀ l, Qy (Piece U l) := fun l => (hU l).locallyCompactSpace
  let hp := fun l q x y => (hD l q).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  let O := a7W hp L he c hc jG hopen hconn
  let := atE U hU O
  dsimp only
  intro K hK
  obtain ⟨V, hV, hVc, hKV, F, ayf, hF⟩ :=
    pk9 U hU hD L he c hc jG hopen hconn hsmooth
      hbound i₀ (C₀ := {p}) isCompact_singleton K hK
  refine ⟨V, hV, hVc, by simpa only [image_singleton] using hKV, F, ?_, ?_, ?_⟩
  · exact hF.mono fun k hk => ⟨hk.1, hk.2.1, hk.2.2 p (mem_singleton p)⟩
  · intro i C hC hCV
    exact bv5.ipr (O := O) hD
      (fun i j x y => (esU hp c hc jG).symm) L he ayf hV i hC hCV
  · intro i
    exact (qkD U hU hD L he c hc jG
      hopen hconn hsmooth hbound hV ayf i).2
end PoincareMT.adN
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {J : Set ℝ}
set_option backward.isDefEq.respectTransparency false in
private theorem uSr {U : Set M} {f : ℝ × M → ℝ}
    (hU : IsOpen U)
    (hf : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ U))
    {t : ℝ} (ht : t ∈ interior J) {x : M} (hx : x ∈ U) :
    Qi (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y ↦ deriv (fun s ↦ f (s, y)) t) x := by
  have htx : J ×ˢ U ∈ 𝓝 (t, x) :=
    prod_mem_nhds_iff.mpr ⟨mem_interior_iff_mem_nhds.mp ht, hU.mem_nhds hx⟩
  have hswap : Qt ((𝓡 n).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun p : M × ℝ ↦ (p.2, p.1)) (x, t) :=
    contMDiffAt_snd.prodMk contMDiffAt_fst
  have hfs : Qt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ ↦ f (p.2, p.1)) (x, t) :=
    (hf.contMDiffAt htx).comp (x, t) hswap
  have hg : Qt (𝓡 n) 𝓘(ℝ, ℝ) 1 (fun _ : M ↦ t) x :=
    contMDiffAt_const
  have hd := hfs.mfderiv (fun y s ↦ f (s, y)) (fun _ : M ↦ t) hg
    (by simpa only [Nat.cast_add, Nat.cast_one] using
      ENat.natCast_le_of_coe_top_le_withTop (N := (∞ : ℕ∞ω)) le_rfl (1 + 1))
  have he := hd.clm_apply
    (show ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 (fun _ : M ↦ (1 : ℝ)) x from
      contMDiffAt_const)
  have hs : Qt (𝓡 n) 𝓘(ℝ, ℝ) 1
      (fun y ↦ deriv (fun s ↦ f (s, y)) t) x := by
    simpa only [inTangentCoordinates_model_space, mfderiv_eq_fderiv, deriv] using he
  exact hs.mdifferentiableAt (by simp)
set_option backward.isDefEq.respectTransparency false in
private theorem uSs (D : aO g)
    {k : ℕ} (S T : r6 n M k)
    (x : M) (a : Qc (𝓡 n) x)
    (v : Fin k → Qc (𝓡 n) x)
    (hS : Qi (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y ↦ S y (fun i ↦ FiberBundle.extend
        (Qa ℝ (Fin n)) (v i) y)) x)
    (hT : Qi (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y ↦ T y (fun i ↦ FiberBundle.extend
        (Qa ℝ (Fin n)) (v i) y)) x) :
    D.j7 (fun y w ↦ S y w - T y w) x (Fin.cons a v) =
      D.j7 S x (Fin.cons a v) -
        D.j7 T x (Fin.cons a v) := by
  simp only [aO.j7, Fin.cons_zero, Fin.cons_succ,
    mvfderiv_fun_sub hS hT, sub_apply, Finset.sum_sub_distrib]
  ring
noncomputable def ibr (D : aO g) {k : ℕ}
    (T : r6 n M k) : r6 n M (k + 1) :=
  fun x V ↦
    let a := V 0
    let v := fun i : Fin k ↦ V i.succ
    let b := g.orthonormalBasis x
    let K := D.j7 T
    (∑ i, ∑ q, ((D.j7 D.v9 x ![a, v i, b q] +
      D.j7 D.v9 x ![v i, a, b q] -
      D.j7 D.v9 x ![b q, a, v i]) *
        T x (Function.update v i (b q)))) -
    (∑ p, ∑ q, (D.jW x a (b p) (b q) (b p) *
      K x (Fin.cons (b q) v))) -
    2 * (∑ p, ∑ i, ∑ q, (D.jW x a (b p) (b q) (v i) *
      K x (Fin.cons (b p) (Function.update v i (b q))))) -
    (∑ p, ∑ i, ∑ q, (D.j7 D.wX x
      ![b p, a, b p, b q, v i] * T x (Function.update v i (b q))))
noncomputable def cQ7 (D : aO g) :
    (m : ℕ) → r6 n M (4 + m)
  | 0 => fun x v ↦ D.aMV x (v 0) (v 1) (v 2) (v 3)
  | m + 1 => fun x v ↦
      D.j7 (cQ7 D m) x v +
        ibr D
          (D.aaC D.wX m) x v
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem uSt (F : bY n M J)
    (m : ℕ) {t : ℝ} (ht : t ∈ interior J) (x : M)
    (v : Fin (4 + m) → Qc (𝓡 n) x) :
    let D := F.connection t
    Qs
      (fun s ↦ (F.connection s).aaC
        (F.connection s).wX m x v)
      (D.agS (D.aaC
        D.wX m) x v + cQ7 D m x v) t := by
  classical
  let D := F.connection t
  let U (j : ℕ) (s : ℝ) := (F.connection s).aaC
    (F.connection s).wX j
  have bnV (j : ℕ) (s : ℝ) : vX (U j s) := by
    induction j with
    | zero => exact isSmoothCovariantTensor_riemannEvaluation (F.connection s)
    | succ j ih => exact aBA (F.connection s) ih
  have caP (j : ℕ) (V : Set M) (hV : IsOpen V)
      (X : Fin (4 + j) → (y : M) → Qc (𝓡 n) y)
      (hX : ∀ i, Qg (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (X i)) V) :
      Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M ↦ U j p.1 p.2 (fun i ↦ X i p.2)) (J ×ˢ V) :=
    dzv F
      (fun s ↦ isSmoothCovariantTensor_riemannEvaluation (F.connection s))
      (fun W hW Y hY ↦ epW F hW Y hY) j hV hX
  induction m generalizing x with
  | zero =>
    have hv : ![v 0, v 1, v 2, v 3] = v := by
      funext i
      fin_cases i <;> rfl
    simpa only [aO.aaC,
      aO.wX, cQ7, hv] using
      oJt F ht x (v 0) (v 1) (v 2) (v 3)
  | succ m ih =>
    let a := v 0
    let w : Fin (4 + m) → Qc (𝓡 n) x := fun i ↦ v i.succ
    have hv : Fin.cons a w = v := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [← hv]
    let S : r6 n M (4 + m) :=
      fun y z ↦ deriv (fun s ↦ U m s y z) t
    let L := D.agS (U m t)
    have hQ : cQ7 D m = (fun y z ↦ S y z - L y z) := by
      funext y z
      have he : S y z = L y z + cQ7 D m y z :=
        (ih y z).deriv
      linarith only [he]
    let e := trivializationAt (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) x
    let W := fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (w i)
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    have hW (i : Fin (4 + m)) : Qg (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (W i)) e.baseSet :=
      avC (w i)
    have hS : Qi (𝓡 n) 𝓘(ℝ, ℝ)
        (fun y ↦ S y (fun i ↦ W i y)) x :=
      uSr e.open_baseSet
        (caP m e.baseSet e.open_baseSet W hW) ht hx
    have hL : Qi (𝓡 n) 𝓘(ℝ, ℝ)
        (fun y ↦ L y (fun i ↦ W i y)) x :=
      (((uSu D (bnV m t)).2
        e.baseSet e.open_baseSet W hW).contMDiffAt
          (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
    have hsub := uSs D S L x a w hS hL
    rw [← hQ] at hsub
    have oD := uSv D
      (bnV m t) x a w
    dsimp only at oD
    change D.j7 L x (Fin.cons a w) -
      D.agS (U (m + 1) t) x (Fin.cons a w) = _ at oD
    have htime := uSw F (bnV m)
      (caP m) ht x a w
    apply htime.congr_deriv
    rw [cQ7]
    simp only [ibr, Fin.cons_zero, Fin.cons_succ]
    dsimp only [D, U, S, L] at hsub oD ⊢
    linarith only [hsub, oD]
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option backward.isDefEq.respectTransparency false in
theorem uWR {f : M → ℝ} {x : M}
    (hf : Qi (𝓡 n) 𝓘(ℝ, ℝ) f x) (hmax : IsLocalMax f x) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  let X := FiberBundle.extend (Qa ℝ (Fin n)) v
  obtain ⟨γ, hγ0, hγ⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0
      (FiberBundle.contMDiffAt_extend (k := 1) (𝓡 n)
        (Qa ℝ (Fin n)) v)
  have uWS : IsLocalMax (f ∘ γ) 0 := by
    have htend : Tendsto γ (𝓝 0) (𝓝 x) := hγ0 ▸ hγ.continuousAt.tendsto
    filter_upwards [htend.eventually hmax] with t ht
    simpa [Function.comp_def, hγ0] using ht
  have hfγ : Qi (𝓡 n) 𝓘(ℝ, ℝ) f (γ 0) := by
    simpa [hγ0] using hf
  have hd : Qs (f ∘ γ)
      (mvfderiv (𝓡 n) f (γ 0) (X (γ 0))) 0 := by
    have hc := hfγ.hasMFDerivAt.comp 0 hγ.hasMFDerivAt
    rw [hasDerivAt_iff_hasFDerivAt, ← hasMFDerivAt_iff_hasFDerivAt]
    apply hc.congr_mfderiv
    ext
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.toSpanSingleton, LinearMap.toSpanSingleton, mvfderiv, X]
    change _ = (1 : ℝ) • (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ 0)) (X (γ 0))
    rw [one_smul]
  have hz := uWS.hasDerivAt_eq_zero hd
  have hz' : mvfderiv (𝓡 n) f x (X x) = 0 :=
    (congrArg (fun y => mvfderiv (𝓡 n) f y (X y)) hγ0).symm.trans hz
  change mvfderiv (𝓡 n) f x
    (FiberBundle.extend (Qa ℝ (Fin n)) v x) = 0 at hz'
  rw [FiberBundle.extend_apply_self] at hz'
  change (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x) v = 0 at hz'
  exact hz'
set_option backward.isDefEq.respectTransparency false in
private theorem oK1 {f : M → ℝ} {x : M}
    (hf : Qt (𝓡 n) 𝓘(ℝ, ℝ) 2 f x) (v : Qc (𝓡 n) x) :
    Qt (𝓡 n) 𝓘(ℝ, ℝ) 1
      (fun y => mvfderiv (𝓡 n) f y
        (FiberBundle.extend (Qa ℝ (Fin n)) v y)) x := by
  let X := FiberBundle.extend (Qa ℝ (Fin n)) v
  have hϕ := hf.mfderiv_const (m := 1) (by norm_num)
  have hX := FiberBundle.contMDiffAt_extend
    (k := 1) (𝓡 n) (Qa ℝ (Fin n)) v
  have hf1 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 f x := hf.of_le (by norm_num)
  have happ := ContMDiffAt.clm_apply_of_inCoordinates
    (F₁ := Qa ℝ (Fin n)) (F₂ := ℝ)
    (B₁ := M) (B₂ := ℝ) (E₁ := fun y : M => Qc (𝓡 n) y)
    (E₂ := fun y : ℝ => Qc 𝓘(ℝ, ℝ) y)
    (b₁ := id) (b₂ := f) (m₀ := x)
    (ϕ := fun y => mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f y)
    (v := X) hϕ hX hf1
  exact ((contMDiff_snd_tangentBundle_modelSpace (n := 1) ℝ 𝓘(ℝ, ℝ)) _).comp x happ
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem uWT (D : aO g) {U : Set M} {f h : M → ℝ}
    (hU : IsOpen U) (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) 2 f U)
    (hh : Qg (𝓡 n) 𝓘(ℝ, ℝ) 2 h U) {x : M} (hx : x ∈ U) :
    D.laplacian (fun y => f y * h y) x =
      f x * D.laplacian h x + h x * D.laplacian f x +
        2 * caQ g f h x := by
  have hfd {y : M} (hy : y ∈ U) :=
    (hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by norm_num)
  have hhd {y : M} (hy : y ∈ U) :=
    (hh.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by norm_num)
  have hprod {y : M} (hy : y ∈ U) (v : Qc (𝓡 n) y) :
      mvfderiv (𝓡 n) (fun z => f z * h z) y v =
        f y * mvfderiv (𝓡 n) h y v + h y * mvfderiv (𝓡 n) f y v := by
    simp only [mvfderiv_fun_mul (hfd hy) (hhd hy),
      add_apply, smul_apply, smul_eq_mul]
  have hH (u v : Qc (𝓡 n) x) :
      D.k8 (fun y => f y * h y) x u v =
        f x * D.k8 h x u v + h x * D.k8 f x u v +
          mvfderiv (𝓡 n) f x u * mvfderiv (𝓡 n) h x v +
          mvfderiv (𝓡 n) h x u * mvfderiv (𝓡 n) f x v := by
    let Y := FiberBundle.extend (Qa ℝ (Fin n)) v
    let df := fun y => mvfderiv (𝓡 n) f y (Y y)
    let dh := fun y => mvfderiv (𝓡 n) h y (Y y)
    have hdf : Qi (𝓡 n) 𝓘(ℝ, ℝ) df x :=
      (oK1 (hf.contMDiffAt (hU.mem_nhds hx)) v).mdifferentiableAt
        (by norm_num)
    have hdh : Qi (𝓡 n) 𝓘(ℝ, ℝ) dh x :=
      (oK1 (hh.contMDiffAt (hU.mem_nhds hx)) v).mdifferentiableAt
        (by norm_num)
    have he : (fun y => mvfderiv (𝓡 n) (fun z => f z * h z) y (Y y)) =ᶠ[𝓝 x]
        (fun y => f y * dh y + h y * df y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hprod hy (Y y)
    have hd : mvfderiv (𝓡 n)
        (fun y => mvfderiv (𝓡 n) (fun z => f z * h z) y (Y y)) x u =
        f x * mvfderiv (𝓡 n) dh x u +
          mvfderiv (𝓡 n) h x v * mvfderiv (𝓡 n) f x u +
          (h x * mvfderiv (𝓡 n) df x u +
            mvfderiv (𝓡 n) f x v * mvfderiv (𝓡 n) h x u) := by
      have hd' : mvfderiv (𝓡 n)
          (fun y => mvfderiv (𝓡 n) (fun z => f z * h z) y (Y y)) x =
          mvfderiv (𝓡 n) (fun y => f y * dh y + h y * df y) x := he.mfderiv_eq
      rw [hd']
      erw [mvfderiv_fun_add ((hfd hx).mul hdh) ((hhd hx).mul hdf),
        mvfderiv_fun_mul (hfd hx) hdh, mvfderiv_fun_mul (hhd hx) hdf]
      simp only [add_apply, smul_apply, smul_eq_mul, df, dh, Y,
        FiberBundle.extend_apply_self]
    change mvfderiv (𝓡 n)
      (fun y => mvfderiv (𝓡 n) (fun z => f z * h z) y (Y y)) x
        (FiberBundle.extend (Qa ℝ (Fin n)) u x) -
      mvfderiv (𝓡 n) (fun z => f z * h z) x
        (D.connection Y x (FiberBundle.extend (Qa ℝ (Fin n)) u x)) = _
    simp only [FiberBundle.extend_apply_self]
    rw [hd, hprod hx]
    simp only [aO.k8, aO.axg,
      FiberBundle.extend_apply_self]
    change _ = f x *
      (mvfderiv (𝓡 n) dh x u - mvfderiv (𝓡 n) h x (D.connection Y x u)) +
      h x * (mvfderiv (𝓡 n) df x u - mvfderiv (𝓡 n) f x (D.connection Y x u)) + _ + _
    ring
  simp only [aO.laplacian, hH, Finset.sum_add_distrib,
    ← Finset.mul_sum, caQ]
  have hcomm : (∑ i, mvfderiv (𝓡 n) h x (g.orthonormalBasis x i) *
      mvfderiv (𝓡 n) f x (g.orthonormalBasis x i)) = caQ g f h x := by
    unfold caQ
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [hcomm]
  unfold caQ
  ring
set_option backward.isDefEq.respectTransparency false in
theorem uWU {f h : M → ℝ} {x : M}
    (hf : Qi (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hh : Qi (𝓡 n) 𝓘(ℝ, ℝ) h x)
    (hmax : IsLocalMax (fun y => f y * h y) x) :
    f x * caQ g f h x + h x * aOX g f x = 0 := by
  have hz := uWR (hf.mul hh) hmax
  change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => f y * h y) x = 0 at hz
  have hdir (v : Qc (𝓡 n) x) :
      f x * mvfderiv (𝓡 n) h x v + h x * mvfderiv (𝓡 n) f x v = 0 := by
    have hv : mvfderiv (𝓡 n) (fun y => f y * h y) x v = 0 := by
      change (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => f y * h y) x) v = 0
      rw [hz]
      rfl
    simpa only [mvfderiv_fun_mul hf hh, add_apply, smul_apply, smul_eq_mul] using hv
  unfold caQ aOX
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  have hi := congrArg (fun r => mvfderiv (𝓡 n) f x (g.orthonormalBasis x i) * r)
    (hdir (g.orthonormalBasis x i))
  nlinarith only [hi]
noncomputable def dQL (c d L G Θ : ℝ) : ℝ :=
  max (2 * (1 / (2 * c)))
    (max 1 (4 * (d * Θ ^ 2 + 1 / (4 * c) + Θ * (L + 2 * G)) / c))
private theorem uWV
    {κ c d L G Θ τ E q qd ed lq le p z ε : ℝ}
    (hκ : 0 ≤ κ) (hc : 0 < c) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hG : 0 ≤ G) (hΘ : 0 ≤ Θ) (hτ : 0 < τ) (hτΘ : τ ≤ Θ)
    (hE : 0 < E) (hE1 : E ≤ 1) (hq : 0 ≤ q)
    (alz : qd - κ * lq ≤ -c * q ^ 2 + d)
    (jh : ed - κ * le ≤ L + ε) (oR : κ * z ≤ G * E)
    (bqz : E * p + q * z = 0) (hmax : E * lq + q * le + 2 * p ≤ 0)
    (hW : dQL c d L G Θ < τ * E * q) :
    E * q + τ * (ed * q + E * qd) < τ * q * ε := by
  let W := τ * E * q
  let b := 1 / (2 * c)
  let d0 := d * Θ ^ 2 + 1 / (4 * c)
  let V := E * q + τ * (ed * q + E * qd)
  let P := E * lq + q * le + 2 * p
  have hW0 : 0 ≤ W := mul_nonneg (mul_nonneg hτ.le hE.le) hq
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hd0 : 0 ≤ d0 := by dsimp [d0]; positivity
  have hR : -c * (W - E * b) ^ 2 + d0 * E ^ 2 + τ * (L + 2 * G) * W < 0 := by
    by_contra hnot
    have hi : c * (W - E * b) ^ 2 ≤ d0 * E ^ 2 + τ * (L + 2 * G) * W := by
      linarith [le_of_not_gt hnot]
    have aq1 := uWD hc hb hd0 hL hG hΘ hτ hτΘ
      hE.le hE1 hW0 hi
    exact (not_le_of_gt hW) aq1
  have ht2 : τ ^ 2 ≤ Θ ^ 2 := by nlinarith
  have htime : d * τ ^ 2 * E ^ 2 ≤ d * Θ ^ 2 * E ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 hd) (sq_nonneg E)
  have lil := mul_le_mul_of_nonneg_left alz
    (show 0 ≤ τ ^ 2 * E ^ 2 by positivity)
  have fKF := mul_le_mul_of_nonneg_left jh
    (show 0 ≤ τ ^ 2 * E * q by positivity)
  have ckC := mul_le_mul_of_nonneg_left oR
    (show 0 ≤ 2 * τ ^ 2 * q by positivity)
  have halg : τ * E * (V - κ * τ * P - τ * q * ε) =
      E * W + (τ ^ 2 * E ^ 2) * (qd - κ * lq) +
        (τ ^ 2 * E * q) * (ed - κ * le) + (2 * τ ^ 2 * q) * (κ * z) -
          τ ^ 2 * E * q * ε := by
    dsimp [V, P, W]
    linear_combination -2 * κ * τ ^ 2 * bqz
  have z8 : τ * E * (V - κ * τ * P - τ * q * ε) ≤
      E * W - c * W ^ 2 + d * Θ ^ 2 * E ^ 2 + τ * (L + 2 * G) * W := by
    rw [halg]
    dsimp [W]
    nlinarith only [lil, fKF, ckC, htime]
  have hcomplete : E * W - c * W ^ 2 + d * Θ ^ 2 * E ^ 2 + τ * (L + 2 * G) * W =
      -c * (W - E * b) ^ 2 + d0 * E ^ 2 + τ * (L + 2 * G) * W := by
    dsimp [b, d0]
    field_simp [ne_of_gt hc]
    ring
  rw [hcomplete] at z8
  have hneg : V - κ * τ * P - τ * q * ε < 0 := by
    by_contra hn
    have hnonneg := mul_nonneg (mul_pos hτ hE).le (le_of_not_gt hn)
    exact (not_lt_of_ge hnonneg) (z8.trans_lt hR)
  have hdiff : κ * τ * P ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hκ hτ.le) hmax
  change V < τ * q * ε
  linarith
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem oKu
    (g : ℝ → RiemannianMetric n M) (D : (t : ℝ) → aO (g t))
    {C : Set M} (hC : Qh C) {S κ c d L G Θ a I : ℝ}
    (hS : 0 < S) (hκ : 0 ≤ κ) (hc : 0 < c) (hd : 0 ≤ d)
    (hL : 0 ≤ L) (hG : 0 ≤ G) (ha : 0 ≤ a) (hI : 0 ≤ I) (hcap : a + S ≤ Θ)
    (Q η : ℝ → M → ℝ)
    (hQ : Qf (Function.uncurry Q) (Icc 0 S ×ˢ C))
    (hη : Qf (Function.uncurry η) (Icc 0 S ×ˢ C))
    (hQ0 : ∀ t ∈ Icc 0 S, ∀ x ∈ C, 0 ≤ Q t x)
    (hη0 : ∀ t ∈ Icc 0 S, ∀ x ∈ C, 0 ≤ η t x)
    (hη1 : ∀ t ∈ Icc 0 S, ∀ x ∈ C, η t x ≤ 1)
    (fq : ∀ t ∈ Icc 0 S, ∀ x ∈ C \ interior C, η t x = 0)
    (oC : ∀ x ∈ C, a * η 0 x * Q 0 x ≤ I)
    (oD : ∀ t ∈ Ioc 0 S, Qr (𝓡 n) 𝓘(ℝ, ℝ) ∞ (Q t))
    (alz : ∀ t ∈ Ioc 0 S, ∀ x ∈ interior C, ∃ qd : ℝ,
      Qn (fun s => Q s x) qd (Icc 0 t) t ∧
        qd - κ * (D t).laplacian (Q t) x ≤ -c * Q t x ^ 2 + d)
    (hsupport : ∀ t ∈ Ioc 0 S, ∀ x ∈ interior C, 0 < η t x →
      ∀ ε > 0, ∃ e : ℝ → M → ℝ, ∃ ed : ℝ, ∃ U : Set M,
        IsOpen U ∧ x ∈ U ∧ Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (e t) U ∧
        e t x = η t x ∧ (∀ᶠ y in 𝓝 x, e t y ≤ η t y) ∧
        (∀ᶠ s in 𝓝[Icc 0 t] t, e s x ≤ η s x) ∧
        Qn (fun s => e s x) ed (Icc 0 t) t ∧
        κ * aOX (g t) (e t) x ≤ G * η t x ∧
        ed - κ * (D t).laplacian (e t) x ≤ L + ε) :
    ∀ t ∈ Icc 0 S, ∀ x ∈ C,
      (a + t) * η t x * Q t x ≤ max I (dQL c d L G Θ) := by
  let B := max I (dQL c d L G Θ)
  let f : ℝ → M → ℝ := fun s y => B - (a + s) * η s y * Q s y
  have hB0 : 0 ≤ B := hI.trans (le_max_left _ _)
  have hΘ : 0 ≤ Θ := le_trans (by linarith : 0 ≤ a + S) hcap
  have z5 : ∀ x ∈ C, 0 ≤ f 0 x := by
    intro x hx
    dsimp [f]
    simpa only [add_zero] using sub_nonneg.mpr ((oC x hx).trans (le_max_left _ _))
  have aq1 : ∀ t ∈ Icc 0 S, ∀ x ∈ C \ interior C, 0 ≤ f t x := by
    intro t ht x hx
    simpa only [f, fq t ht x hx, mul_zero, zero_mul, sub_zero] using hB0
  have hf : Qf (Function.uncurry f) (Icc 0 S ×ˢ C) :=
    continuousOn_const.sub
      (((continuous_const.add continuous_fst).continuousOn.mul hη).mul hQ)
  have hs : ∀ t ∈ Ioc 0 S, ∀ x ∈ interior C,
      (∀ y ∈ C, f t x ≤ f t y) → f t x < 0 →
      ∀ δ > 0, ∃ ψ : ℝ → ℝ, ∃ v : ℝ,
        ψ t = f t x ∧ (∀ᶠ s in 𝓝[ Icc 0 t ] t, f s x ≤ ψ s) ∧
        Qn ψ v (Icc 0 t) t ∧ -0 * f t x - δ ≤ v := by
    intro t ht x hx hmin hneg δ hδ
    have htS : t ∈ Icc 0 S := ⟨ht.1.le, ht.2⟩
    have hxC : x ∈ C := interior_subset hx
    have hτ : 0 < a + t := add_pos_of_nonneg_of_pos ha ht.1
    have hτΘ : a + t ≤ Θ := by linarith [ht.2]
    have hq0 := hQ0 t htS x hxC
    have he0 := hη0 t htS x hxC
    have he1 := hη1 t htS x hxC
    have hW : B < (a + t) * η t x * Q t x := by
      change B - (a + t) * η t x * Q t x < 0 at hneg
      linarith
    have aqp : 0 < η t x := by
      by_contra hnot
      have hez : η t x = 0 := le_antisymm (le_of_not_gt hnot) he0
      rw [hez, mul_zero, zero_mul] at hW
      exact (not_lt_of_ge hB0) hW
    let ε := δ / (1 + (a + t) * Q t x)
    have hden : 0 < 1 + (a + t) * Q t x := by positivity
    have hε : 0 < ε := div_pos hδ hden
    obtain ⟨e, ed, U, hU, hxU, he, heq, ibK, ibL, hed, lio, jy9⟩ :=
      hsupport t ht x hx aqp ε hε
    obtain ⟨qd, hqd, uWW⟩ := alz t ht x hx
    have hmax : IsLocalMax (fun y => e t y * Q t y) x := by
      filter_upwards [ibK, isOpen_interior.mem_nhds hx] with y hey hy
      have hyC : y ∈ C := interior_subset hy
      have hprod : η t y * Q t y ≤ η t x * Q t x := by
        apply le_of_mul_le_mul_left (a := a + t) _ hτ
        have hmy := hmin y hyC
        dsimp [f] at hmy
        nlinarith only [hmy]
      calc
        e t y * Q t y ≤ η t y * Q t y :=
          mul_le_mul_of_nonneg_right hey (hQ0 t htS y hyC)
        _ ≤ η t x * Q t x := hprod
        _ = e t x * Q t x := by rw [heq]
    have uWX := (he.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
    have uWY := (oD t ht x).mdifferentiableAt (by simp)
    have bqz := uWU (g := g t) uWX uWY hmax
    rw [heq] at bqz
    have bgJ := laplacian_nonpos_of_isLocalMax (D t)
      ((he.contMDiffAt (hU.mem_nhds hxU)).mul (oD t ht x)) hmax
    change (D t).laplacian (fun y => e t y * Q t y) x ≤ 0 at bgJ
    have htwo : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
      exact WithTop.coe_le_coe.mpr le_top
    rw [uWT (D t) hU (he.of_le htwo)
      ((oD t ht).contMDiffOn.of_le htwo) hxU, heq] at bgJ
    have hV := uWV hκ hc hd hL hG hΘ hτ hτΘ aqp he1 hq0
      uWW jy9 lio bqz bgJ ((le_max_right _ _).trans_lt hW)
    let V := η t x * Q t x + (a + t) * (ed * Q t x + η t x * qd)
    have hVδ : V ≤ δ := by
      have oQ : (a + t) * Q t x * ε ≤ δ := by
        have uW0 : (1 + (a + t) * Q t x) * ε = δ := by
          dsimp [ε]
          exact mul_div_cancel₀ δ (ne_of_gt hden)
        nlinarith only [uW0, hε]
      exact hV.le.trans oQ
    let ψ : ℝ → ℝ := fun s => B - (a + s) * e s x * Q s x
    refine ⟨ψ, -V, ?_, ?_, ?_, ?_⟩
    · dsimp [ψ, f]
      rw [heq]
    · filter_upwards [ibL, self_mem_nhdsWithin] with s hes hs
      have hsS : s ∈ Icc 0 S := ⟨hs.1, hs.2.trans ht.2⟩
      exact sub_le_sub_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hes (add_nonneg ha hs.1))
          (hQ0 s hsS x hxC)) B
    · have aiL : Qn (fun s : ℝ => a + s) 1 (Icc 0 t) t :=
        ((hasDerivAt_id t).const_add a).hasDerivWithinAt
      have hprod := (aiL.mul hed).mul hqd
      have hvalue : (1 * e t x + (a + t) * ed) * Q t x +
          ((a + t) * e t x) * qd = V := by
        dsimp only [V]
        rw [heq]
        ring
      have hd := hprod.congr_deriv hvalue
      convert! hd.const_sub B using 1
    · simpa only [neg_zero, zero_mul, zero_sub] using neg_le_neg hVδ
  have akj := fMI
    hC hS f z5 aq1 hf hs
  intro t ht x hx
  exact sub_nonneg.mp (akj t ht x hx)
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uT3 (F : bY n M J)
    (x : M) (a b : Qc (𝓡 n) x) :
    Qf (fun t ↦ (F.metric t).inner x a b) J := by
  let E := Qa ℝ (Fin n)
  have sO : Qr 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun t : ℝ ↦ (t, x)) := contMDiff_id.prodMk contMDiff_const
  have acg := F.smooth.comp sO.contMDiffOn
    (show MapsTo (fun t : ℝ ↦ (t, x)) J (J ×ˢ univ) from
      fun _ ht ↦ ⟨ht, mem_univ x⟩)
  have hm : Qg 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun t ↦ (F.metric t).inner x a b) J := by
    intro t ht
    have he : ContMDiffWithinAt 𝓘(ℝ, ℝ) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
        (fun s ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
          x ((F.metric s).inner x a b)) J t :=
      (acg t ht).clm_bundle_apply₂
        (contMDiffWithinAt_const (c := Bundle.TotalSpace.mk' E x a))
        (contMDiffWithinAt_const (c := Bundle.TotalSpace.mk' E x b))
    simp only [Bundle.contMDiffWithinAt_totalSpace] at he
    exact he.2
  exact hm.contDiffOn.continuousOn
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uT4 (F : bY n M J)
    (x : M) (u v z : Qc (𝓡 n) x) :
    Qf (fun t ↦ (F.connection t).curvature x u v z) J := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let E := Qc (𝓡 n) x
  let : FiniteDimensional ℝ E := VectorBundle.finiteDimensional ℝ
    (Qa ℝ (Fin n)) (Qc (𝓡 n) : M → Type _) x
  let : Je E := FiniteDimensional.complete ℝ E
  let B : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun t ↦ (F.metric t).inner x
  let K : ℝ → E := fun t ↦ (F.connection t).curvature x u v z
  let P : ℝ → E →L[ℝ] ℝ := fun t ↦ B t (K t)
  have hB : Qf B J := by
    have h := (continuousOn_clm_apply (𝕜 := ℝ) (f := B) (s := J)).mpr (by
      intro a
      have ha := (continuousOn_clm_apply (𝕜 := ℝ) (f := fun t ↦ B t a) (s := J)).mpr
        (fun b ↦ uT3 F x a b)
      simpa only using! ha)
    simpa only using! h
  have hP : Qf P J := by
    apply continuousOn_clm_apply.mpr
    intro a
    exact (gwt F x u v a z).continuousOn
  let Q := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  let A : ℝ → E →L[ℝ] E := fun t ↦ Q.toContinuousLinearMap.comp (B t)
  have hA : Qf A J := continuousOn_const.clm_comp hB
  have hInv (t : ℝ) : (A t).IsInvertible := by
    have hz (a : E) (ha : A t a = 0) : a = 0 := by
      have hBa : B t a = 0 := Q.injective (by simpa [A] using ha)
      have hi : (F.metric t).inner x a a = 0 := by
        simpa [B] using congrArg (fun L : E →L[ℝ] ℝ ↦ L a) hBa
      by_contra hne
      exact (ne_of_gt ((F.metric t).pos x a hne)) hi
    have hinj : Function.Injective (A t) := by
      intro a b hab
      apply sub_eq_zero.mp
      apply hz
      rw [map_sub, hab, sub_self]
    have hsurj : Function.Surjective (A t) := LinearMap.injective_iff_surjective.mp hinj
    exact ⟨(LinearEquiv.ofBijective (A t).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
      by ext a; rfl⟩
  have hAi : Qf (fun t ↦ (A t).inverse) J := by
    intro t ht
    have hi : Qq ℝ ∞ ContinuousLinearMap.inverse (A t) :=
      (hInv t).contDiffAt_map_inverse
    exact hi.continuousAt.comp_continuousWithinAt (hA t ht)
  have hrec : Qf (fun t ↦ (A t).inverse (Q (P t))) J :=
    hAi.clm_apply (Q.continuous.comp_continuousOn hP)
  apply hrec.congr
  intro t ht
  symm
  apply (hInv t).inverse_apply_eq.mpr
  rfl
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uT5 (F : bY n M J)
    (x : M) (a b c d : Qc (𝓡 n) x) :
    Qf (fun t ↦ (F.connection t).aaC
      (F.connection t).v9 2 x ![a, b, c, d]) J := by
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qc (𝓡 n) : M → Type _) x
  let U := e.baseSet
  have hx : x ∈ U := FiberBundle.mem_baseSet_trivializationAt' x
  let X : Fin 4 → (y : M) → Qc (𝓡 n) y :=
    ![FiberBundle.extend E a, FiberBundle.extend E b,
      FiberBundle.extend E c, FiberBundle.extend E d]
  have hX (i : Fin 4) : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (X i)) U := by
    fin_cases i
    · exact avC a
    · exact avC b
    · exact avC c
    · exact avC d
  have acg := dzv F
    (fun s ↦ isSmoothCovariantTensor_ricciEvaluation (F.connection s))
    (fun V hV Y hY ↦ contMDiffOn_flow_ricciEvaluation F hV hY) 2 e.open_baseSet hX
  have sO : Qr 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun t : ℝ ↦ (t, x)) := contMDiff_id.prodMk contMDiff_const
  have hs := acg.comp sO.contMDiffOn
    (show MapsTo (fun t : ℝ ↦ (t, x)) J (J ×ˢ U) from fun _ ht ↦ ⟨ht, hx⟩)
  have ht : Qg 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun t ↦ (F.connection t).aaC
        (F.connection t).v9 2 x ![a, b, c, d]) J := by
    apply hs.congr
    intro t ht
    apply congrArg ((F.connection t).aaC
      (F.connection t).v9 2 x)
    funext i
    fin_cases i <;> simp [X, FiberBundle.extend_apply_self]
  exact ht.contDiffOn.continuousOn
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uT6 (F : bY n M J)
    (x : M) (u v w z : Qc (𝓡 n) x) :
    Qf (fun t ↦ (F.connection t).e4 x
      ((F.connection t).curvature x u v z) w) J := by
  classical
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let E := Qc (𝓡 n) x
  let : FiniteDimensional ℝ E := VectorBundle.finiteDimensional ℝ
    (Qa ℝ (Fin n)) (Qc (𝓡 n) : M → Type _) x
  choose T hT using fun t : ℝ ↦ (isSmoothCovariantTensor_ricciEvaluation (F.connection t)).1 x
  let L : ℝ → E →L[ℝ] ℝ := fun t ↦ ((T t).toLinearMap ![0, w] 0).toContinuousLinearMap
  have daM (t : ℝ) (a : E) : L t a = (F.connection t).e4 x a w := by
    have hu : Function.update ![0, w] 0 a = ![a, w] := by
      funext i
      fin_cases i <;> simp [Function.update]
    change T t (Function.update ![0, w] 0 a) = (F.connection t).e4 x a w
    rw [hu]
    exact (hT t ![a, w]).symm
  have hL : Qf L J := by
    apply continuousOn_clm_apply.mpr
    intro a
    apply (oJP F x a w).continuousOn.congr
    intro t ht
    exact daM t a
  apply (hL.clm_apply (uT4 F x u v z)).congr
  intro t ht
  exact (daM t _).symm
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem uT7 (F : bY n M J)
    (x : M) (u v w z : Qc (𝓡 n) x) :
    Qf (fun t ↦
      (F.connection t).agS (F.connection t).wX x ![u, v, w, z] +
        (F.connection t).aMV x u v w z) J := by
  have hK := uT6 F x u v w z
  have hH := uT5 F x
  have hs := ((((((continuousOn_const (c := (-2 : ℝ))).mul hK).sub (hH u v z w)).sub
    (hH u z v w)).add (hH u w v z)).add (hH v u z w)).add (hH v z u w)
  apply (hs.sub (hH v w u z)).congr
  intro t ht
  exact (oJQ (F.connection t) x u v w z).symm
theorem uT8 (F : bY n M J)
    (x : M) (u v w z : Qc (𝓡 n) x) (q : ℝ → ℝ)
    (hq : Qf q J)
    (hi : ∀ t ∈ interior J,
      Qs (fun s ↦ (F.connection s).jW x u v w z) (q t) t) :
    ∀ t ∈ J, Qn
      (fun s ↦ (F.connection s).jW x u v w z) (q t) J t := by
  let f := fun t ↦ (F.connection t).jW x u v w z
  have hf : Qp ℝ ∞ f J := gwt F x u v w z
  have hconv : Convex ℝ J := F.interval.convex
  have hne : (interior J).Nonempty := hconv.nontrivial_iff_nonempty_interior.mp F.nontrivial
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_convex hconv hne
  have hdense : J ⊆ closure (interior J) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  have lU : EqOn (derivWithin f J) q (interior J) := by
    intro t ht
    exact (hi t ht).hasDerivWithinAt.derivWithin (hJ t (interior_subset ht))
  have heq : EqOn (derivWithin f J) q J := lU.of_subset_closure
    (hf.continuousOn_derivWithin hJ (by simp)) hq interior_subset hdense
  intro t ht
  exact ((hf t ht).differentiableWithinAt (by simp)).hasDerivWithinAt.congr_deriv (heq ht)
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology unitInterval
universe u
namespace PoincareMT
structure cRg (X : Type u) [Qb X] (n : ℕ) where
  whisker : ∀ {x y : X}, Path x y →
    GenLoop (Fin n) X x → GenLoop (Fin n) X y
  oMI : ∀ {x y : X} (p : Path x y)
    {a b : GenLoop (Fin n) X x},
    GenLoop.Homotopic a b →
      GenLoop.Homotopic (whisker p a) (whisker p b)
namespace cRg
def map {X : Type u} [Qb X] {n : ℕ}
    (W : cRg X n) {x y : X} (p : Path x y) :
    HomotopyGroup.Pi n X x → HomotopyGroup.Pi n X y :=
  Quotient.map (W.whisker p) (by
    intro a b h
    exact W.oMI p h)
end cRg
structure bfF (X : Type u) [Qb X]
    (n : ℕ) where
  whisker : cRg X n
  map_refl : ∀ {x : X} (a : HomotopyGroup.Pi n X x),
    cRg.map whisker (Path.refl x) a = a
  map_trans : ∀ {x y z : X} (p : Path x y) (q : Path y z)
    (a : HomotopyGroup.Pi n X x),
    cRg.map whisker (p.trans q) a =
      cRg.map whisker q
        (cRg.map whisker p a)
  esy : ∀ {x y : X} (p : Path x y)
    (a : HomotopyGroup.Pi n X x),
    cRg.map whisker p.symm
      (cRg.map whisker p a) = a
  map_one : ∀ {x y : X} (p : Path x y) [Nonempty (Fin n)],
    cRg.map whisker p (1 : HomotopyGroup.Pi n X x) = 1
  map_mul : ∀ {x y : X} (p : Path x y) [Nonempty (Fin n)]
    (a b : HomotopyGroup.Pi n X x),
    cRg.map whisker p (a * b) =
      cRg.map whisker p a *
        cRg.map whisker p b
namespace bfF
abbrev map {X : Type u} [Qb X] {n : ℕ}
    (B : bfF X n) {x y : X}
    (p : Path x y) : HomotopyGroup.Pi n X x → HomotopyGroup.Pi n X y :=
  cRg.map B.whisker p
end bfF
structure aGH where
  transport : ∀ (n : ℕ) {X : Type u} [Qb X],
    bfF X n
  naturality :
    ∀ (n : ℕ) {X Y : Type u} [Qb X] [Qb Y]
      (f : Qj X Y) {x y : X} (p : Path x y)
      (a : HomotopyGroup.Pi n X x),
      bfF.map
          (transport n (X := Y)) (p.map f.continuous)
          (aBg (n := n) f (rfl : f x = f x) a) =
        aBg (n := n) f (rfl : f y = f y)
          (bfF.map
            (transport n (X := X)) p a)
structure fNb {M : Type u} [Qb M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    {x y : M} (p : Path x y) where
  loop : Path (aky x) (aky y)
  pointwise : ∀ (t : I) (z : q9), loop t z = p t
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal unitInterval
universe u
namespace PoincareMT
section Carrier
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
structure dQX (q : aGf) (x : M) where
  boE :
    HomotopyGroup.Pi 2 (yW (M := M)) (aky x) ≃*
      HomotopyGroup.Pi 3 M x
  u1c : ∀ gamma : yW (M := M),
    jz0 x gamma ↔ a9Q gamma
  gw5 :
    ∀ alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x),
      ∃ Gamma : beX (M := M),
        bvG q x Gamma ∧ bCF Gamma = ⟨x, alpha⟩
  oMF :
    ∀ F : Qj abk (yW (M := M)),
      (∀ c, a9Q (F c)) →
        ∃ Gamma : beX (M := M),
          bvG q x Gamma ∧ F.Homotopic (boF Gamma)
  icK :
    ∀ Gamma Delta : beX (M := M),
      bvG q x Gamma → bvG q x Delta →
        ((boF Gamma).Homotopic (boF Delta) ↔
          bCF Gamma = bCF Delta)
  u1d :
    ∀ Gamma Delta : beX (M := M),
      bvG q x Gamma → bvG q x Delta →
        (boF Gamma).Homotopic (boF Delta) →
          oMG Gamma Delta
  u1e :
    ∀ F : Qj (Fin 2 → I) (yW (M := M)),
      daW x F →
        ∃ gamma : GenLoop (Fin 2) (yW (M := M)) (aky x),
          ContinuousMap.HomotopicWith F gamma.1 (daW x)
  u1f :
    ∀ gamma delta : GenLoop (Fin 2) (yW (M := M)) (aky x),
      ContinuousMap.HomotopicWith gamma.1 delta.1 (daW x) ↔
        GenLoop.Homotopic gamma delta
end Carrier
structure aPQ where
  quotient : aGf
  core : ∀ {M : Type u} [Qb M]
      [Qd lQ M] [Qe (𝓡 3) ∞ M]
      [T2Space M] [SecondCountableTopology M]
      (_compact : Qh (Set.univ : Set M))
      (_connected : IsConnected (Set.univ : Set M))
      (x : M) (_pi_two_trivial : Subsingleton (HomotopyGroup.Pi 2 M x)),
      dQX quotient x
  postcomposition : ∀ {M N : Type u}
      [Qb M] [Qd lQ M] [Qe (𝓡 3) ∞ M]
      [Qb N] [Qd lQ N] [Qe (𝓡 3) ∞ N]
      (f : Qj M N), Qr (𝓡 3) (𝓡 3) ∞ f →
        Nonempty (bto f)
  oMH : ∀ {M N : Type u}
      [Qb M] [Qd lQ M] [Qe (𝓡 3) ∞ M]
      [Qb N] [Qd lQ N] [Qe (𝓡 3) ∞ N]
      (f : Qj M N) (_smooth : Qr (𝓡 3) (𝓡 3) ∞ f)
      (L : bto f) (Gamma : beX (M := M)),
      ∃ Delta : beX (M := N),
        (∀ c, Delta.family c = L.map (Gamma.family c)) ∧
        Delta.bCG.b5U =
          Gamma.bCG.b5U ∧
        bCF Delta =
          ⟨f Gamma.basepoint,
            aBg (n := 2) L.map (L.cto Gamma.basepoint)
              Gamma.cYb⟩
  naturality : ∀ {M N : Type u}
      [Qb M] [Qd lQ M] [Qe (𝓡 3) ∞ M]
      [T2Space M] [SecondCountableTopology M]
      [Qb N] [Qd lQ N] [Qe (𝓡 3) ∞ N]
      [T2Space N] [SecondCountableTopology N]
      (dQY : Qh (Set.univ : Set M))
      (esD : IsConnected (Set.univ : Set M))
      (dBq : Qh (Set.univ : Set N))
      (d7J : IsConnected (Set.univ : Set N))
      (x : M) (y : N)
      (dBr : Subsingleton (HomotopyGroup.Pi 2 M x))
      (dnh : Subsingleton (HomotopyGroup.Pi 2 N y))
      (f : Qj M N) (_smooth : Qr (𝓡 3) (𝓡 3) ∞ f)
      (based : f x = y)
      (L : bto f)
      (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)),
      (core dBq d7J y dnh).boE
        (aBg (n := 2) L.map (L.caT based) alpha) =
      aBg (n := 3) f based
        ((core dQY esD x dBr).boE alpha)
  u1g : ∀ {M N : Type u}
      [Qb M] [Qd lQ M] [Qe (𝓡 3) ∞ M]
      [Qb N] [Qd lQ N] [Qe (𝓡 3) ∞ N]
      (f : Qj M N) (L : bto f)
      (x : M)
      (F G : Qj (Fin 2 → I) (yW (M := M))),
      ContinuousMap.HomotopicWith F G (daW x) →
        ContinuousMap.HomotopicWith (L.map.comp F) (L.map.comp G)
          (daW (f x))
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal unitInterval ContinuousMap
universe u
namespace PoincareMT
section Cover
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
structure oMN (x : M) where
  space : l5.{u}
  projection : Qj space.carrier M
  covering : IsCoveringMap projection
  surjective : Function.Surjective projection
  ae1R : ∀ y : M, (projection ⁻¹' {y}).Finite
  aHq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ projection
  compact : Qh (Set.univ : Set space.carrier)
  ae1S : Jb space.carrier
  lift : space.carrier
  based : projection lift = x
  icN : Nonempty (space.carrier ≃ₕ aBi)
  u1r :
    HomotopyGroup.Pi 3 space.carrier lift ≃* Multiplicative ℤ
  oMO :
    HomotopyGroup.Pi 3 space.carrier lift ≃* HomotopyGroup.Pi 3 M x
  ae1T : ∀ alpha,
    oMO alpha = aBg (n := 3) projection based alpha
noncomputable def oMN.ae1U {x : M}
    (U : oMN x) :
    HomotopyGroup.Pi 3 M x ≃* Multiplicative ℤ :=
  U.oMO.symm.trans U.u1r
end Cover
section Width
variable {A : l5.{u}} (C : aAY A)
  (b5U : Qj (Fin 2 → I) abk)
  (cH2 :
    HomotopyGroup.Pi 2 (yW (M := C.carrier.carrier))
      (aky C.basepoint) ≃*
        HomotopyGroup.Pi 3 C.carrier.carrier C.basepoint)
  (xi : HomotopyGroup.Pi 3 C.carrier.carrier C.basepoint)
structure icM where
  family : beX (M := C.carrier.carrier)
  u1p : family.bCG.b5U = b5U
  class_eq : bCF family = ⟨C.basepoint, cH2.symm xi⟩
namespace icM
variable {C b5U cH2 xi}
theorem jz3
    (R : icM C b5U cH2 xi) :
    R.family.basepoint = C.basepoint :=
  congrArg Sigma.fst R.class_eq
variable (R : icM C b5U cH2 xi)
  (a8A : RiemannianMetric 3 A.carrier)
  (metric : RiemannianMetric 3 C.carrier.carrier)
  (connection : aO metric)
  (amg : ∀ x v w,
    a8A.inner (C.inclusion x)
      (mfderiv (𝓡 3) (𝓡 3) C.inclusion x v)
      (mfderiv (𝓡 3) (𝓡 3) C.inclusion x w) = metric.inner x v w)
  (orientation : oMp C.carrier.carrier ≃ₗ[ℤ] ULift.{u} ℤ)
  (aRI : Subsingleton (HomotopyGroup.Pi 2 C.carrier.carrier C.basepoint))
  (dng : HomotopyGroup.Pi 3 C.carrier.carrier C.basepoint ≃*
    Multiplicative ℤ)
def toLegacy : u0R.{u} :=
  { ambient := A
    carrier := C.carrier
    inclusion := C.inclusion
    bSV := C.bSV
    aBh := C.aBh
    a8A := a8A
    metric := metric
    connection := connection
    amg := amg
    compact := C.compact
    connected := C.connected
    family := R.family
    u0S := by simpa only [R.jz3] using C.cRh
    gw2 := by simpa only [R.jz3] using aRI
    cH2 := Eq.mpr
      (congrArg (fun x : C.carrier.carrier =>
        HomotopyGroup.Pi 2 (yW (M := C.carrier.carrier))
          (aky x) ≃* HomotopyGroup.Pi 3 C.carrier.carrier x)
        R.jz3) cH2
    dng := Eq.mpr
      (congrArg (fun x : C.carrier.carrier =>
        HomotopyGroup.Pi 3 C.carrier.carrier x ≃* Multiplicative ℤ)
        R.jz3) dng
    orientation := orientation }
@[simp] theorem toLegacy_ambient :
    (R.toLegacy a8A metric connection amg orientation
      aRI dng).ambient = A := rfl
@[simp] theorem toLegacy_carrier :
    (R.toLegacy a8A metric connection amg orientation
      aRI dng).carrier = C.carrier := rfl
@[simp] theorem toLegacy_inclusion :
    (R.toLegacy a8A metric connection amg orientation
      aRI dng).inclusion = C.inclusion := rfl
@[simp] theorem toLegacy_ambient_metric :
    (R.toLegacy a8A metric connection amg orientation
      aRI dng).a8A = a8A := rfl
@[simp] theorem toLegacy_metric :
    (R.toLegacy a8A metric connection amg orientation
      aRI dng).metric = metric := rfl
@[simp] theorem toLegacy_connection :
    (R.toLegacy a8A metric connection amg orientation
      aRI dng).connection = connection := rfl
@[simp] theorem toLegacy_orientation :
    (R.toLegacy a8A metric connection amg orientation
      aRI dng).orientation = orientation := rfl
@[simp] theorem toLegacy_family :
    (R.toLegacy a8A metric connection amg orientation
      aRI dng).family = R.family := rfl
end icM
end Width
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set
universe u
noncomputable section
namespace PoincareMT.bY.Frame
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
def pgP (F : bY n M (Ico a b)) (x : M) (p : ℝ × M) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n)) (Qc (𝓡 n))
    (Qa ℝ (Fin n)) (Qc (𝓡 n)) x p.2 x p.2
    (bC2 F p.2 p.1)
theorem wlf (F : bY n M (Ico a b)) (x y : M)
    {t : ℝ} (ht : t ∈ Ico a b)
    (hy : y ∈ (trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x).baseSet) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) ∞
      (pgP F x) (Ico a b ×ˢ univ) (t, y) := by
  let e := trivializationAt (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    (fun z => Qc (𝓡 n) z →L[ℝ] Qc (𝓡 n) z) x
  have he : TotalSpace.mk' (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
      (E := fun z => Qc (𝓡 n) z →L[ℝ] Qc (𝓡 n) z)
      y (bC2 F y t) ∈ e.source := by
    simpa [e] using hy
  have h := (e.contMDiffWithinAt_iff
    (f := fun p : ℝ × M => TotalSpace.mk'
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
      (E := fun z => Qc (𝓡 n) z →L[ℝ] Qc (𝓡 n) z)
      p.2 (bC2 F p.2 p.1)) (x₀ := (t, y)) he).mp
    (ij4 F (t, y) ⟨ht, mem_univ y⟩) |>.2
  simp only [e, hom_trivializationAt_apply] at h
  convert h using 1 <;> rfl
def fiN (F : bY n M (Ico a b)) (x : M)
    (z : Qa ℝ (Fin n)) (t : ℝ) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  pgP F x (t, (extChartAt (𝓡 n) x).symm z)
theorem lyq (F : bY n M (Ico a b)) (x : M) :
    Qp ℝ ∞ (Function.uncurry (fiN F x))
      ((extChartAt (𝓡 n) x).target ×ˢ Ico a b) := by
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  have hz' : (extChartAt (𝓡 n) x).symm z ∈
      (trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    simpa only [extChartAt_source] using (extChartAt (𝓡 n) x).map_target hz
  have harg : ContMDiffWithinAt
      (𝓘(ℝ, Qa ℝ (Fin n)).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun p : Qa ℝ (Fin n) × ℝ => (p.2, (extChartAt (𝓡 n) x).symm p.1))
      ((extChartAt (𝓡 n) x).target ×ˢ Ico a b) (z, t) :=
    contMDiffWithinAt_snd.prodMk
      (((contMDiffOn_extChartAt_symm x) z hz).comp (z, t) contMDiffWithinAt_fst mapsTo_fst_prod)
  have h := (wlf F x _ ht hz').comp (z, t) harg
    (show MapsTo (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      (p.2, (extChartAt (𝓡 n) x).symm p.1))
      ((extChartAt (𝓡 n) x).target ×ˢ Ico a b) (Ico a b ×ˢ univ) from
      fun p hp => ⟨hp.2, mem_univ _⟩)
  simp +instances only [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiffWithinAt
end PoincareMT.bY.Frame
end
end
section
set_option autoImplicit true
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace PoincareMT.bY.Frame
variable {P G : Type*} [Qo P] [Jk ℝ P]
  [Qo G] [Jk ℝ G]
private theorem jLJ
    {f : P × ℝ → G} {q : P × ℝ} (hf : Qu ℝ f q) :
    fderiv ℝ (fun x => f (x, q.2)) q.1 =
      (fderiv ℝ f q).comp (ContinuousLinearMap.inl ℝ P ℝ) := by
  exact (hf.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left q.1 q.2)).fderiv
private theorem wlm
    {f : P × ℝ → G} {g : P × ℝ → G} {U : Set P} (hU : IsOpen U)
    {T : Set ℝ} (hT : IsOpen T)
    (hf : Qp ℝ ∞ f (U ×ˢ T))
    (ht : ∀ q ∈ U ×ˢ T, Qs (fun t => f (q.1, t)) (g q) q.2)
    {x : P} (hx : x ∈ U) {t : ℝ} (htmem : t ∈ T) :
    Qs (fun t => fderiv ℝ (fun p => f (p, t)) x)
      (fderiv ℝ (fun p => g (p, t)) x) t := by
  let j := ContinuousLinearMap.inl ℝ P ℝ
  let e : P × ℝ := (0, 1)
  let D := fderiv ℝ (fderiv ℝ f) (x, t)
  have hopen : IsOpen (U ×ˢ T) := hU.prod hT
  have hp : (x, t) ∈ U ×ˢ T := ⟨hx, htmem⟩
  have hfd : ∀ q ∈ U ×ˢ T, Qu ℝ f q := fun q hq =>
    ((hf q hq).contDiffAt (hopen.mem_nhds hq)).differentiableAt (by simp)
  have hD : HasFDerivAt (fderiv ℝ f) D (x, t) :=
    (((hf _ hp).contDiffAt (hopen.mem_nhds hp)).fderiv_right
      (m := 1) (by decide)).differentiableAt
        (by simp) |>.hasFDerivAt
  have htime : Qs (fun s => fderiv ℝ f (x, s)) (D e) t := by
    exact hD.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have wln : Qs (fun s => (fderiv ℝ f (x, s)).comp j) ((D e).comp j) t := by
    simpa using htime.clm_comp (hasDerivAt_const t j)
  have kZG : (fun s => (fderiv ℝ f (x, s)).comp j) =ᶠ[𝓝 t]
      (fun s => fderiv ℝ (fun p => f (p, s)) x) := by
    filter_upwards [hT.mem_nhds htmem] with s hs
    exact (jLJ (hfd (x, s) ⟨hx, hs⟩)).symm
  have hgeq : (fun p => (fderiv ℝ f (p, t)) e) =ᶠ[𝓝 x]
      (fun p => g (p, t)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have aak : Qs (fun s : ℝ => (y, s)) e t :=
      (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
    have hd := (hfd (y, t) ⟨hy, htmem⟩).hasFDerivAt.comp_hasDerivAt t aak
    exact hd.unique (ht (y, t) ⟨hy, htmem⟩)
  have gDB : HasFDerivAt (fun p => g (p, t)) ((D.flip e).comp j) x := by
    have h1 := (hD.clm_apply (hasFDerivAt_const (𝕜 := ℝ) e (x, t))).comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
    have h2 : HasFDerivAt (fun p => (fderiv ℝ f (p, t)) e) ((D.flip e).comp j) x := by
      simpa [j, Function.comp_def] using h1
    exact h2.congr_of_eventuallyEq hgeq.symm
  have hsymm : (D e).comp j = (D.flip e).comp j := by
    ext v
    exact ((hf _ hp).contDiffAt (hopen.mem_nhds hp)).isSymmSndFDerivAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; decide) e (j v)
  rw [gDB.fderiv, ← hsymm]
  exact wln.congr_of_eventuallyEq kZG.symm
private theorem wlp
    {f g : ℝ → G} {a b : ℝ} (hab : a < b)
    (hf : Qf f (Icc a b)) (hg : Qf g (Icc a b))
    (hd : ∀ s ∈ Ioo a b, Qs f (g s) s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Qn f (g t) (Icc a b) t := by
  have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  have hc : ∀ s ∈ closure (Ioo a b), ContinuousWithinAt f (Ioo a b) s := by
    intro s hs
    rw [hcl] at hs
    exact (hf s hs).mono Ioo_subset_Icc_self
  have hlim : Tendsto (fun s => fderiv ℝ f s) (𝓝[Ioo a b] t)
      (𝓝 (ContinuousLinearMap.toSpanSingleton ℝ (g t))) := by
    have hcont : ContinuousWithinAt (fun s => ContinuousLinearMap.toSpanSingleton ℝ (g s))
        (Icc a b) t :=
      ContinuousLinearMap.toSpanSingletonCLE.continuous.continuousAt.comp_continuousWithinAt
        (hg t ht)
    apply (hcont.mono Ioo_subset_Icc_self).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hd s hs).hasFDerivAt.fderiv.symm
  have hfderiv := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (convex_Ioo a b) isOpen_Ioo hc hlim
  rw [hcl] at hfderiv
  simpa using hfderiv.hasDerivWithinAt
theorem wld
    [FiniteDimensional ℝ P] [Je G]
    (A : P → ℝ → G →L[ℝ] G) {a b : ℝ} (hab : a ≤ b)
    {U : Set P} (hU : IsOpen U)
    (hA : Qp ℝ ∞ (Function.uncurry A) (U ×ˢ Icc a b))
    (Φ : P → ℝ → G) (oC : Qp ℝ ∞ (fun p => Φ p a) U)
    (adR : ∀ p ∈ U, ∀ t ∈ Icc a b,
      Qn (Φ p) (A p t (Φ p t)) (Icc a b) t)
    {x : P} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc a b) :
    Qn (fun s => fderiv ℝ (fun p => Φ p s) x)
      ((fderiv ℝ (fun p => A p t) x).flip (Φ x t) +
        (A x t).comp (fderiv ℝ (fun p => Φ p t) x)) (Icc a b) t := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst b
    simp only [Icc_self] at *
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    exact HasFDerivWithinAt.singleton
  let DΦ : P × ℝ → P →L[ℝ] G := fun q => fderiv ℝ (fun p => Φ p q.2) q.1
  let DA : P × ℝ → P →L[ℝ] G →L[ℝ] G := fun q => fderiv ℝ (fun p => A p q.2) q.1
  let R : P × ℝ → P →L[ℝ] G := fun q =>
    (DA q).flip (Φ q.1 q.2) + (A q.1 q.2).comp (DΦ q)
  have dOO := lGx A hab hU hA Φ oC adR
  have pgR : Qf DΦ (U ×ˢ Icc a b) :=
    wlj A hab hU hA Φ oC adR
  have wlq : Qf DA (U ×ˢ Icc a b) :=
    (pgN hlt hU hA).continuousOn
  have bFH : Qf R (U ×ˢ Icc a b) := by
    exact ((ContinuousLinearMap.flipₗᵢ ℝ P G G).continuous.comp_continuousOn wlq).clm_apply
      dOO |>.add (hA.continuousOn.clm_comp pgR)
  have sO : Qf (fun s : ℝ => (x, s)) (Icc a b) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hmaps : MapsTo (fun s : ℝ => (x, s)) (Icc a b) (U ×ˢ Icc a b) :=
    fun _ hs => ⟨hx, hs⟩
  change Qn (fun s => DΦ (x, s)) (R (x, t)) (Icc a b) t
  apply wlp hlt
    (pgR.comp sO hmaps) (bFH.comp sO hmaps) ?_ ht
  intro s hs
  have lGz := wlk A hab hU hA Φ oC adR
  have hd := wlm hU isOpen_Ioo lGz
    (g := fun q => A q.1 q.2 (Φ q.1 q.2))
    (fun q hq => (adR q.1 hq.1 q.2 (Ioo_subset_Icc_self hq.2)).hasDerivAt
      (Icc_mem_nhds hq.2.1 hq.2.2)) hx hs
  have hAt : Qp ℝ ∞ (fun p => A p s) U :=
    hA.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun _ hp => ⟨hp, Ioo_subset_Icc_self hs⟩)
  have hΦt := pgO A hab hU hA Φ oC adR
    (Ioo_subset_Icc_self hs)
  have hdA := ((hAt x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdΦ := ((hΦt x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hR : fderiv ℝ (fun p => A p s (Φ p s)) x = R (x, s) := by
    rw [(hdA.hasFDerivAt.clm_apply hdΦ.hasFDerivAt).fderiv]
    exact add_comm _ _
  rw [hR] at hd
  exact hd
end PoincareMT.bY.Frame
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
open Set
section Moving
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
  {T : ayA K} {C : Type v} [Qb C]
  [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
  {e : aFv F T C}
theorem oNx
    (D : arj F S)
    (G : aX3 e)
    (c : a82 G.metric)
    (bvI : ∀ (t : T.Point) (x : C) (u v : Qc (𝓡 n) x),
      Qn (fun s ↦ (G.metric s).inner x u v)
        (byf F (e.tol9 (t, x))
          (G.abS t x u) (G.abS t x v) -
          esM (G.metric t.val) (c t.val)
            (aRh G t) x u v) K.domain t.val)
    (asq : ∀ (t : T.Point) (x : C) (u v : Qc (𝓡 n) x),
      (c t.val).e4 x u v = arB D (e.tol9 (t, x))
        (G.abS t x u) (G.abS t x v)) :
    esN D (Set.range e.tol9) ↔
      jAu G c := by
  constructor
  · intro h t' ht' x' u v
    let t : T.Point := ⟨t', ht'⟩
    have hpoint := h (e.tol9 (t, x')) ⟨(t, x'), rfl⟩
      (G.abS t x' u)
      (G.abS t x' v)
    have hderiv := bvI t x' u v
    rw [← asq t x' u v] at hpoint
    rw [hpoint] at hderiv
    simpa [t] using hderiv
  · intro h p hp u v
    rcases hp with ⟨⟨t, x⟩, rfl⟩
    let u' : Qc (𝓡 n) x := (G.abS t x).symm u
    let v' : Qc (𝓡 n) x := (G.abS t x).symm v
    have cf9 := h (t : ℝ) t.property x u' v'
    have u3Z := bvI t x u' v'
    have u30 := asq t x u' v'
    have fcz : UniqueDiffWithinAt ℝ K.domain (t : ℝ) :=
      gxf K t
    have hEq :
        byf F (e.tol9 (t, x))
            (G.abS t x u') (G.abS t x v') -
          esM (G.metric t.val) (c t.val)
            (aRh G t) x u' v' =
        -2 * (c t.val).e4 x u' v' -
          esM (G.metric t.val) (c t.val)
            (aRh G t) x u' v' := by
      exact fcz.eq_deriv K.domain u3Z cf9
    rw [u30] at hEq
    have u31 :
        byf F (e.tol9 (t, x)) u v =
          -2 * arB D (e.tol9 (t, x)) u v := by
      simpa [u', v'] using (show
        byf F (e.tol9 (t, x))
            (G.abS t x u') (G.abS t x v') =
          -2 * arB D (e.tol9 (t, x))
            (G.abS t x u') (G.abS t x v') by
        linarith)
    exact u31
theorem u33
    (D : arj F S)
    (G : aX3 e)
    (c : a82 G.metric)
    (h : c0J D G c) :
    esN D (Set.range e.tol9) ↔
      jAu G c :=
  oNx D G c
    h.oNy h.b86
theorem oNz
    {n : ℕ} {C : Type v} [Qb C]
    [Qd (Qa ℝ (Fin n)) C]
    [Qe (𝓡 n) ∞ C]
    (g : RiemannianMetric n C) (D : aO g)
    (x : C) (u v : Qc (𝓡 n) x) :
    esM g D (fun _ ↦ 0) x u v = 0 := by
  change g.inner x (D.connection 0 x u) v + g.inner x u (D.connection 0 x v) = 0
  rw [show D.connection 0 = 0 by simp]
  simp
theorem u34
    {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
    {I K : mO} {F : ald n X time I}
    {T : ayA K} {C : Type v} [Qb C]
    [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
    {e : aFv F T C}
    (G : aX3 e)
    (c : a82 G.metric)
    (hzero : ∀ (t : T.Point) (x : C), aRh G t x = 0) :
    jAu G c ↔ eOK G.metric c K := by
  constructor
  · intro h t ht x u v
    have h' := h t ht x u v
    have hz : aRh G ⟨t, ht⟩ = fun _ ↦ 0 := by
      funext y
      exact hzero ⟨t, ht⟩ y
    rw [hz] at h'
    simpa [oNz] using h'
  · intro h t ht x u v
    have h' := h t ht x u v
    have hz : aRh G ⟨t, ht⟩ = fun _ ↦ 0 := by
      funext y
      exact hzero ⟨t, ht⟩ y
    rw [hz]
    simpa [oNz] using h'
section Witness
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
  {T : ayA K} {C : Type v} [Qb C]
  [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
theorem u35
    (D : arj F S)
    (e : auf F T C)
    (G : aPa e)
    (c : a82 G.metric)
    (cf9 : eOK G.metric c K)
    (asq : ∀ (t : T.Point) (x : C) (u v : Qc (𝓡 n) x),
      (c t.val).e4 x u v =
        arB D (e.tol9 (t, x))
          (G.abS t x u) (G.abS t x v)) :
    Nonempty (aZN D e G) := by
  let flow : bY n C K.domain :=
    { metric := G.metric
      connection := c
      interval := K.ordConnected
      nontrivial := K.nontrivial
      smooth := G.smooth
      equation := cf9 }
  let witness : aZN D e G :=
    { flow := flow
      ahN := rfl
      amg := by
        intro t x u v
        exact G.ahN t x u v
      lkv := by
        intro t x u v
        exact asq t x u v }
  exact ⟨witness⟩
theorem lkw
    (D : arj F S)
    (e : auf F T C)
    (G : aPa e)
    (c : a82 G.metric)
    (dnk : c0J D
      G.toaX3 c)
    (hzero : ∀ (t : T.Point) (x : C),
      aRh G.toaX3 t x = 0) :
    esN D (Set.range e.tol9) ↔
      eOK G.metric c K := by
  exact (u33 D
      G.toaX3 c dnk).trans
    (u34
      G.toaX3 c hzero)
theorem oNA
    (D : arj F S)
    (e : auf F T C)
    (G : aPa e)
    (c : a82 G.metric)
    (dnk : c0J D
      G.toaX3 c)
    (hzero : ∀ (t : T.Point) (x : C),
      aRh G.toaX3 t x = 0)
    (gxg : esN D (Set.range e.tol9)) :
    Nonempty (aZN D e G) := by
  apply u35 D e G c
    ((lkw D e G c dnk hzero).mp
      gxg)
  exact dnk.b86
theorem u36
    {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
    {I : mO} {F : ald n X time I}
    {S : ∀ t : ℝ, aFQ F t}
    (D : arj F S)
    (T : a83)
    (B : Type u) (C : B → Type v)
    [∀ b, Qb (C b)]
    [∀ b, Qd (Qa ℝ (Fin n)) (C b)]
    [∀ b, Qe (𝓡 n) ∞ (C b)]
    (K : B → mO)
    (e : ∀ b, auf F (T.interval (K b)) (C b))
    (G : ∀ b, aPa (e b))
    (c : ∀ b, a82 (G b).metric)
    (dnk : ∀ b, c0J D
      (G b).toaX3 (c b))
    (hzero : ∀ b (t : (T.interval (K b)).Point) (x : C b),
      aRh (G b).toaX3 t x = 0)
    (hcover : ∀ p : F.Point, ∃ b, ∃ q, (e b).tol9 q = p)
    (cf9 : ∀ b, eOK (G b).metric (c b) (K b)) :
    a0G D := by
  intro p u v
  obtain ⟨b, q, hq⟩ := hcover p
  subst p
  have hEq := lkw D (e b) (G b)
    (c b) (dnk b) (hzero b)
  have bKJ := hEq.mpr (cf9 b)
    ((e b).tol9 q) ⟨q, rfl⟩ u v
  exact bKJ
end Witness
end Moving
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {I : mO}
noncomputable def a4j
    (F : bY n M I.domain)
    (P : asF F.metric I) :
    wN n (I.domain × M) (fun q => q.1.val) I where
  e9 := P.product.e9
  slices := P.product.slices
  oZ := P.product.oZ
  jN := P.cover
  wC := P.aIM
  d7S := (P.equation_iff F.connection).mpr F.equation
noncomputable def dRa
    (F : bY n M I.domain)
    (P : asF F.metric I) :
    aPa P.product.amx where
  metric := F.metric
  smooth := F.smooth
  abS := P.product.aGg.abS
  abS_eq := P.product.aGg.abS_eq
  ahN := fun t x v w => by
    have h := P.product.aGg.ahN t x v w
    simpa only [P.product.dQ4] using h
theorem lkW
    (j5 : aaM.{u} n)
    (F : bY n M I.domain)
    (P : asF F.metric I) :
    c0J (a4j F P).wC
      (dRa F P).toaX3 F.connection := by
  have H := j5.gauges (I.domain × M) (fun q => q.1.val) I P.product.e9
    P.product.slices P.product.oZ P.cover P.aIM
  exact H.fge M I P.product.amx.toaFv
    (dRa F P).toaX3 F.connection
theorem cIe
    (F : bY n M I.domain)
    (P : asF F.metric I) :
    range P.product.amx.tol9 = univ := by
  apply range_eq_univ.mpr
  intro q
  exact ⟨q, P.product.bIM q⟩
theorem lkX
    (F : bY n M I.domain)
    (P : asF F.metric I) :
    Qr (gI n) (𝓡 n) ∞
      (fun q : (a4j F P).Point => q.2) := by
  have h := contMDiff_snd.comp P.product.aLW.symm.contMDiff
  have heq : (fun q : (a4j F P).Point =>
      (P.product.aLW.symm q).2) = (fun q => q.2) := by
    funext q
    have hi := P.product.c0K (P.product.aLW.symm q)
    rw [P.product.aLW.apply_symm_apply] at hi
    exact congrArg Prod.snd hi.symm
  simpa only [Function.comp_def, heq] using! h
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I K : mO}
  (G : wN n X time I)
  (D : ayA K)
  {C : Type v} [Qb C]
  [Qd (Qa ℝ (Fin n)) C]
  [Qe (𝓡 n) ∞ C]
  (e : auf G.e9 D C)
  (g : aPa e)
include g
theorem u6O
    (q : D.Point × C) {U : Set C} (hU : IsOpen U) (hq : q.2 ∈ U) :
    e.tol9 '' (Set.univ ×ˢ U) ∈
      nhdsWithin (e.tol9 q)
        {p : G.Point | G.e9.rW p ∈ K.domain} := by
  obtain ⟨O, hO, hOU⟩ := e.embedding.isInducing.isOpen_iff.mp (isOpen_univ.prod hU)
  have hqO : e.tol9 q ∈ O := by
    change q ∈ e.tol9 ⁻¹' O
    rw [hOU]
    exact ⟨mem_univ _, hq⟩
  have hn := u6H G D e g q
  have ho : O ∈ 𝓝[{p : G.Point | G.e9.rW p ∈ K.domain}]
      (e.tol9 q) := mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hqO)
  filter_upwards [hn, ho] with p hp hpO
  obtain ⟨z, rfl⟩ := hp
  refine ⟨z, ?_, rfl⟩
  rw [← hOU]
  exact hpO
theorem u6P
    (hK : Qh K.domain)
    {U A : Set C} (hU : IsOpen U) (hA : Qh A) (hAU : A ⊆ U)
    (q : D.Point × C) (hq : q.2 ∈ A)
    {S : ℝ} (hS : 0 ≤ S) (gamma : ℝ → G.Point)
    (kN : Qg 𝓘(ℝ) (gI n) ∞ gamma (Set.Icc 0 S))
    (hzero : gamma 0 = e.tol9 q)
    (htime : ∀ s ∈ Set.Icc 0 S,
      G.e9.rW (gamma s) ∈ K.domain)
    (crW : ∀ b ∈ Set.Ioc 0 S,
      (∀ s ∈ Set.Icc 0 b, gamma s ∈ e.tol9 '' (Set.univ ×ˢ U)) →
      gamma b ∈ e.tol9 '' (Set.univ ×ˢ A)) :
    ∃ L : ℝ → D.Point × C,
      L 0 = q ∧
      Qg 𝓘(ℝ) (gI n) ∞ L (Set.Icc 0 S) ∧
      ∀ s ∈ Set.Icc 0 S,
        e.tol9 (L s) = gamma s ∧ (L s).2 ∈ A := by
  let : CompactSpace D.Point := isCompact_iff_compactSpace.mp hK
  have hQ : Qh (e.tol9 '' (univ ×ˢ A)) :=
    (isCompact_univ.prod hA).image e.embedding.continuous
  let H := gamma ⁻¹' (e.tol9 '' (univ ×ˢ A))
  have hH : IsClosed (H ∩ Icc 0 S) := by
    simpa only [H, inter_comm] using
      kN.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hQ.isClosed
  have h0 : (0 : ℝ) ∈ H := ⟨q, ⟨mem_univ _, hq⟩, hzero.symm⟩
  have bFk : Icc 0 S ⊆ H := by
    apply hH.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0
    intro t ht hprefix
    obtain ⟨qt, hqt, c8h⟩ := hprefix ⟨ht.1, le_rfl⟩
    have hn := u6O
      G D e g qt hU (hAU hqt.2)
    rw [c8h] at hn
    have hpre : gamma ⁻¹' (e.tol9 '' (univ ×ˢ U)) ∈ 𝓝[Icc 0 S] t :=
      ((kN t ⟨ht.1, ht.2.le⟩).continuousWithinAt.tendsto_nhdsWithin
        (t := {p : G.Point | G.e9.rW p ∈ K.domain})
        (fun s hs => htime s hs)) hn
    obtain ⟨O, hO, hOI⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
    obtain ⟨delta, hdelta, u6Q⟩ := Metric.mem_nhds_iff.mp hO
    let m := min S (t + delta / 2)
    have htm : t < m := lt_min ht.2 (by linarith)
    apply (mem_nhdsGT_iff_exists_Ioo_subset' ht.2).mpr
    refine ⟨m, htm, ?_⟩
    intro b hb
    have hbS : b ≤ S := hb.2.le.trans (min_le_left _ _)
    apply crW b ⟨lt_of_le_of_lt ht.1 hb.1, hbS⟩
    intro s hs
    by_cases hst : s ≤ t
    · obtain ⟨qs, hqs, heqs⟩ := hprefix ⟨hs.1, hst⟩
      exact ⟨qs, ⟨mem_univ _, hAU hqs.2⟩, heqs⟩
    · have hts : t < s := lt_of_not_ge hst
      apply hOI
      refine ⟨u6Q ?_, ⟨hs.1, hs.2.trans hbS⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
      have hbm : b < t + delta / 2 := hb.2.trans_le (min_le_right _ _)
      linarith [hs.2]
  let : Nonempty (D.Point × C) := ⟨q⟩
  let L := fun s => Function.invFun e.tol9 (gamma s)
  have hL (s : ℝ) (hs : s ∈ Icc 0 S) : e.tol9 (L s) = gamma s := by
    apply Function.invFun_eq
    obtain ⟨z, _, hz⟩ := bFk hs
    exact ⟨z, hz⟩
  refine ⟨L, ?_, oOK G D e g kN L hL, ?_⟩
  · apply e.embedding.injective
    exact (hL 0 ⟨le_rfl, hS⟩).trans hzero
  · intro s hs
    refine ⟨hL s hs, ?_⟩
    obtain ⟨z, hz, hez⟩ := bFk hs
    have hLz : L s = z := e.embedding.injective ((hL s hs).trans hez.symm)
    rw [hLz]
    exact hz.2
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.Generalized.asS
theorem u6D
    {n : ℕ} {X : Type u} [Qb X]
    {time : X → ℝ} {I K : mO}
    (G : wN n X time I)
    (D : ayA K)
    {C : Type v} [Qb C]
    [Qd (Qa ℝ (Fin n)) C]
    [Qe (𝓡 n) ∞ C]
    (e : auf G.e9 D C)
    (g : aPa e)
    {T tau : ℝ} {x y : G.Point} {p : zH G T 0 tau x y}
    (R : agU G p)
    {S : ℝ} (hS : 0 < S) (cRm : S ≤ Real.sqrt tau)
    (L : ℝ → D.Point × C)
    (hL : ∀ s ∈ Set.Icc 0 S, e.tol9 (L s) = R.curve s)
    (s : ℝ) (hs : s ∈ Set.Icc 0 S) :
    (g.metric (L s).1.val).cV (L s).2
      (mfderivWithin 𝓘(ℝ) (𝓡 n) (fun r => (L r).2) (Set.Icc 0 S) s 1) =
      Real.sqrt (G.e9.q8.inner (R.curve s)
        (R.zP s) (R.zP s)) := by
  have hsub : Icc 0 S ⊆ nU 0 tau := by
    simpa only [nU, Real.sqrt_zero] using
      (show Icc 0 S ⊆ Icc 0 (Real.sqrt tau) from fun _ ht =>
        ⟨ht.1, ht.2.trans cRm⟩)
  have hR := R.smooth.mono R.adn
  have hLs := oOK G D e g (hR.mono hsub) L hL
  have hU := uniqueDiffOn_Icc hS s hs
  have r8 := oOw e g L
    ((hLs s hs).mdifferentiableWithinAt (by simp)) hU
  have hderiv :
      mfderivWithin 𝓘(ℝ) (gI n) (e.tol9 ∘ L) (Icc 0 S) s 1 =
        -(2 * s) • G.e9.ajt (R.curve s) +
          (R.zP s).val := by
    have aap := congrArg (fun A : ℝ →L[ℝ] ahC n => A 1)
      (mfderivWithin_congr (I := 𝓘(ℝ)) (I' := gI n) hL (hL s hs))
    have arT := congrArg (fun A : ℝ →L[ℝ] ahC n => A 1)
      (((hR s (hsub hs)).mdifferentiableWithinAt (by simp)).mfderivWithin_mono
        hU.uniqueMDiffWithinAt hsub)
    exact aap.trans (arT.trans (R.a5B s (hsub hs)))
  have htime : G.e9.aou (R.curve s)
      (G.e9.ajt (R.curve s)) = 0 := by
    apply Subtype.ext
    simp only [G.e9.cRj,
      G.e9.ajt_normalized, one_smul, sub_self]
    rfl
  unfold RiemannianMetric.cV
  rw [g.ahN, r8]
  change Real.sqrt (G.e9.q8.inner (e.tol9 (L s))
    (G.e9.aou (e.tol9 (L s))
      (mfderivWithin 𝓘(ℝ) (gI n) (e.tol9 ∘ L) (Icc 0 S) s 1))
    (G.e9.aou (e.tol9 (L s))
      (mfderivWithin 𝓘(ℝ) (gI n) (e.tol9 ∘ L) (Icc 0 S) s 1))) = _
  rw [hL s hs, hderiv, map_add, map_smul, htime, smul_zero,
    G.e9.bIL, zero_add]
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Metric
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.k6
theorem vGM {Y : Type*} [Qb Y]
    {A S : Set Y} {z : Y} (hz : z ∈ gzw A S) :
    gzw A S ∈ 𝓝[A] z := by
  obtain ⟨_, U, hU, hzU, hsub⟩ := hz
  apply mem_nhdsWithin.mpr
  refine ⟨U, hU, hzU, ?_⟩
  intro w hw
  exact ⟨hsub hw, U, hU, hw.1, hsub⟩
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem fP2 (E : acB G T x)
    {z : G.Horizontal x × ℝ} (hz : z ∈ aFx G E) : 0 < z.2 := by
  obtain ⟨τ, _, hτ, _, ht⟩ := hz.1
  rw [ht]
  exact Real.sqrt_pos.mpr hτ
theorem vGN (E : acB G T x)
    {Z : G.Horizontal x} {s : ℝ} (hz : (Z, s) ∈ aFx G E) :
    ∃ (b : G.jN.index) (N : Set G.Point)
      (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
        G.jN.wA b),
      IsOpen N ∧ E.gamma Z s ∈ N ∧
      Qg (gI n) (gI n) ∞ lift N ∧
      (∀ q ∈ N, (G.jN.cylinder b).tol9 (lift q) = q) ∧
      (∀ q ∈ N, (lift q).1.val = G.e9.rW q) ∧
      ∃ V : Set (G.Horizontal x), IsOpen V ∧ Convex ℝ V ∧ Z ∈ V ∧
        ∃ a c : ℝ, 0 < a ∧ a < s ∧ s ≤ c ∧
          V ×ˢ Icc a c ⊆ aFx G E ∧
          (∀ z ∈ V ×ˢ Icc a c, E.gamma z.1 z.2 ∈ N) ∧
          V ×ˢ Icc a c ∈ 𝓝[b1B G T x] (Z, s) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qo (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : Jh ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  have hs : 0 < s := fP2 E hz
  have akt := dRZ E hz
  have lt9 := E.cII akt
  have hT : T ∈ I.domain := by
    rw [← G.e9.ct9]
    exact ⟨x, E.a0H⟩
  obtain ⟨d, hsd, lB, iJ⟩ := lua hT hs lt9.2
  let A := b1B G T x
  let B := (univ : Set (G.Horizontal x)) ×ˢ Icc 0 d
  have hBA : B ⊆ A := fun z hz => ⟨hz.2.1, lB z.2 hz.2⟩
  have hJn : aFx G E ∈ 𝓝[A] (Z, s) := vGM hz
  have hDn : E.domain ∈ 𝓝[A] (Z, s) := mem_of_superset hJn (dRZ E)
  obtain ⟨b, N, lift, hN, hpN, hlift, hrec, htime⟩ := cbj G (E.gamma Z s)
  have hpre : {z : G.Horizontal x × ℝ | E.gamma z.1 z.2 ∈ N} ∈ 𝓝[A] (Z, s) :=
    nhdsWithin_le_of_mem hDn
      ((E.fPN (Z, s) akt).preimage_mem_nhdsWithin (hN.mem_nhds hpN))
  have cQ : aFx G E ∩ {z | E.gamma z.1 z.2 ∈ N} ∈ 𝓝[B] (Z, s) :=
    nhdsWithin_mono (Z, s) hBA (inter_mem hJn hpre)
  obtain ⟨U, hU, hZU, _, a, c, ha, has, hsc, _, hsub, hCn⟩ :=
    iid isOpen_univ (mem_univ Z) hs hsd cQ
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hZU)
  let V := ball Z ε
  have hVU : V ⊆ U := hεU
  have hVZ : Z ∈ V := mem_ball_self hε
  refine ⟨b, N, lift, hN, hpN, hlift, hrec, htime, V, isOpen_ball, convex_ball Z ε,
    hVZ, a, c, ha, has, hsc, ?_, ?_, ?_⟩
  · exact fun z hz => (hsub ⟨hVU hz.1, hz.2⟩).1
  · exact fun z hz => (hsub ⟨hVU hz.1, hz.2⟩).2
  · have hprod : A = (univ : Set (G.Horizontal x)) ×ˢ
        {r | 0 ≤ r ∧ T - r ^ 2 ∈ I.domain} := by
      ext z
      simp only [A, b1B, mem_ofPred_eq, mem_prod, mem_univ, true_and]
    change V ×ˢ Icc a c ∈ 𝓝[A] (Z, s)
    rw [hprod, nhdsWithin_prod_eq, nhdsWithin_univ]
    exact prod_mem_prod (isOpen_ball.mem_nhds hVZ) (nhdsWithin_le_of_mem iJ hCn)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {γ : ℝ → G.Point} {U : Set ℝ}
theorem vKL (hU : IsOpen U)
    (hγ : Qg (𝓘(ℝ, ℝ)) (gI n) 1 γ U) :
    Qg (𝓘(ℝ, ℝ)) ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) 0
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.Horizontal) (γ s) (aEb G γ s)) U := by
  have aks := hγ.gzW hU.uniqueDiffOn (1 : ℝ)
    (k := 0) (by norm_num)
  have r8 : Qr (gI n).tangent
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : TangentBundle (gI n) G.Point =>
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := G.Horizontal) v.proj (G.e9.aou v.proj v.2)) :=
    G.e9.b5W
  apply ((r8.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn aks).congr
  intro s hs
  simp only [Function.comp_apply, aEb,
    mfderivWithin_of_mem_nhds (hU.mem_nhds hs)]
theorem oYE
    (j5 : aaM.{u} n) (hU : IsOpen U)
    (hγ : Qg (𝓘(ℝ, ℝ)) (gI n) 1 γ U) :
    Qf (aD5 G γ (aEb G γ)) U := by
  have hv := vKL hU hγ
  have jGB := G.e9.q8.contMDiff.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)
  have d7 := jGB.comp_contMDiffOn (hγ.of_le (by simp))
  have hpair := d7.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial G.Point ℝ) hv hv
  have dCI : Qg (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) 0
      (fun s => G.e9.q8.inner (γ s)
        (aEb G γ s) (aEb G γ s)) U := by
    intro s hs
    simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
      using (Bundle.contMDiffWithinAt_totalSpace.mp (hpair s hs)).2
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  exact Real.continuous_sqrt.continuousOn.mul
    ((H.bdO.continuous.comp_continuousOn hγ.continuousOn).add dCI.continuousOn)
theorem eQK {T τ₁ τ₂ : ℝ} {x y : G.Point}
    (p : zH G T τ₁ τ₂ x y) {s : ℝ} (hs : s ∈ Ioo τ₁ τ₂) :
    p.zP s = aEb G p.curve s := by
  have hp := iiy (T := T)
    (((p.a2Y s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt
      (by simp)) (show (fun r => G.e9.rW (p.curve r)) =ᶠ[𝓝 s]
        (fun r => T - r) from by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact p.ay6 r (Ioo_subset_Icc_self hr))
  exact Subtype.ext (add_left_cancel ((p.a5B s hs).symm.trans hp))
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
private theorem bys : T2Space (G.Horizontal x) :=
  FiberBundle.t2Space (Qa ℝ (Fin n)) G.Horizontal x
attribute [local instance] bys
noncomputable def dSi (H : alT G T τ x E)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal x)) :
    Qz (Qa ℝ (Fin n)) (G.slices (T - τ)).Point :=
  b.bTr.toHomeomorph.transOpenPartialHomeomorph (d9f H)
theorem lxs (H : alT G T τ x E)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal x)) :
    Qg (𝓡 n) (𝓡 n) ∞ (dSi H b)
      (dSi H b).source := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  have hs : Qg (𝓘(ℝ, G.Horizontal x)) (𝓡 n) ∞
      H.ahe H.carrier := H.jEz
  exact hs.comp b.bTr.toContinuousLinearMap.contMDiff.contMDiffOn
    (fun _ hz => hz)
theorem o1t (H : alT G T τ x E)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal x)) :
    Qg (𝓡 n) (𝓡 n) ∞ (dSi H b).symm
      (dSi H b).target := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  have hs : Qg (𝓡 n) (𝓘(ℝ, G.Horizontal x)) ∞
      (d9f H).symm (d9f H).target :=
    o0L H
  exact b.bTr.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn hs
set_option maxHeartbeats 3200000 in
theorem o2v (H : alT G T τ x E)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (z : Qa ℝ (Fin n))
    (hz : b.bTr z ∈ H.carrier) (v : Qa ℝ (Fin n)) :
    mfderiv (𝓡 n) (𝓡 n) (dSi H b) z v =
      cIO G (b.bTr z) hz
        (b.bTr v) := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  let C := b.bTr
  have hs : Qg (𝓘(ℝ, G.Horizontal x)) (𝓡 n) ∞
      H.ahe H.carrier := H.jEz
  have hf := (hs.contMDiffAt (H.rO.mem_nhds hz)).mdifferentiableAt (by simp)
  rw [vFI]
  change mfderiv (𝓡 n) (𝓡 n) (H.ahe ∘ C) z v =
    mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓡 n) H.ahe (C z) (C v)
  have hd := mfderiv_comp_apply z hf C.differentiableAt.mdifferentiableAt v
  rw [mfderiv_eq_fderiv, C.fderiv] at hd
  exact hd
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.asF
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : ℝ → RiemannianMetric n M} {I : mO}
def toacL (P : asF g I)
    (h : a0G P.aIM) :
    wN n (I.domain × M) (fun p => p.1.val) I where
  e9 := P.product.e9
  slices := P.product.slices
  oZ := P.product.oZ
  jN := P.cover
  wC := P.aIM
  d7S := h
theorem vw9 (F : bY n M I.domain)
    (P : asF F.metric I) :
    a0G P.aIM :=
  (P.equation_iff F.connection).mpr F.equation
def vxc (F : bY n M I.domain)
    (P : asF F.metric I) :
    wN n (I.domain × M) (fun p => p.1.val) I :=
  P.toacL (P.vw9 F)
variable (P : asF g I)
theorem ltD : Function.Surjective P.product.amx.tol9 :=
  fun p => ⟨p, P.product.bIM p⟩
@[simp] theorem fgl : Set.range P.product.amx.tol9 =
    Set.univ := Set.range_eq_univ.mpr P.ltD
def aaF : P.product.e9.Point → M := fun p => p.2
@[simp] theorem ae3P (p : P.product.e9.Point) :
    P.aaF p = p.2 := rfl
@[simp] theorem ihU
    (t : (P.product.oZ.interval I).Point) (x : M) :
    P.aaF (P.product.amx.tol9 (t, x)) = x := by
  rw [P.product.bIM]
  rfl
theorem oXB : Ql P.aaF := continuous_snd
theorem ihW : Qr (gI n) (𝓡 n) ∞ P.aaF := by
  have h : P.aaF = fun p => (P.product.aLW.symm p).2 := by
    funext p
    have he := P.product.c0K (P.product.aLW.symm p)
    rw [P.product.aLW.apply_symm_apply] at he
    exact congrArg Prod.snd he
  rw [h]
  exact contMDiff_snd.comp P.product.aLW.symm.contMDiff
theorem vwX
    (p : P.product.e9.Point) (t : ℝ)
    (ht : t ∈ I.domain) (hp : P.product.e9.rW p = t) :
    P.product.amx.tol9 (⟨t, ht⟩, P.aaF p) = p := by
  rw [P.product.bIM]
  apply Prod.ext
  · exact Subtype.ext hp.symm
  · rfl
theorem lkL
    (h : a0G P.aIM)
    {T τ₁ τ₂ : ℝ} {x y : (P.toacL h).Point}
    (p : zH (P.toacL h) T τ₁ τ₂ x y) (s : ℝ) :
    p.curve s ∈ Set.range P.product.amx.tol9 := by
  rw [P.fgl]
  trivial
end PoincareMT.asF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
noncomputable section
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
theorem oY1
    (E : ahK G p.curve (Ioo τ₁ τ₂) p.zP) :
    Qg (𝓘(ℝ, ℝ)) (gI n) ∞ p.curve (Ioo τ₁ τ₂) := by
  obtain ⟨U, _, r7, hE⟩ := E.aoa
  let base : ContMDiffMap ((𝓘(ℝ, ℝ)).prod (gI n))
      (gI n) (ℝ × G.Point) G.Point ∞ := ⟨Prod.snd, contMDiff_snd⟩
  let : ∀ z, AddCommGroup
      (((base : ℝ × G.Point → G.Point) *ᵖ
        (Qc (gI n) : G.Point → Type _)) z) :=
    fun z => inferInstanceAs (AddCommGroup (Qc (gI n) (base z)))
  let : ∀ z, Module ℝ
      (((base : ℝ × G.Point → G.Point) *ᵖ
        (Qc (gI n) : G.Point → Type _)) z) :=
    fun z => inferInstanceAs (Module ℝ (Qc (gI n) (base z)))
  let V : ∀ z,
      ((base : ℝ × G.Point → G.Point) *ᵖ (Qc (gI n) : G.Point → Type _)) z :=
    fun z => G.e9.ajt z.2
  let W : ∀ z,
      ((base : ℝ × G.Point → G.Point) *ᵖ (Qc (gI n) : G.Point → Type _)) z :=
    fun z => (E.extension z.1 z.2).val
  have ht : Qr (gI n) (gI n).tangent ∞
      (fun q : G.Point => Bundle.TotalSpace.mk' (ahC n)
        (E := (Qc (gI n) : G.Point → Type _)) q
        (G.e9.ajt q)) := G.e9.b1a
  have htime := ht.comp base.contMDiff
  have hi : Qr ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (gI n).tangent ∞
      (fun v : Bundle.TotalSpace (Qa ℝ (Fin n)) G.Horizontal =>
        Bundle.TotalSpace.mk' (ahC n)
          (E := (Qc (gI n) : G.Point → Type _)) v.proj v.2.val) :=
    G.e9.dR9
  have aaL := hi.comp_contMDiffOn hE
  have hV : Qg ((𝓘(ℝ, ℝ)).prod (gI n))
      (((𝓘(ℝ, ℝ)).prod (gI n)).prod 𝓘(ℝ, ahC n)) ∞
      (fun z => Bundle.TotalSpace.mk' (ahC n) z (V z)) U := by
    intro z hz
    exact (Bundle.dR4 base V U z).mpr
      (htime.contMDiffOn z hz)
  have hW : Qg ((𝓘(ℝ, ℝ)).prod (gI n))
      (((𝓘(ℝ, ℝ)).prod (gI n)).prod 𝓘(ℝ, ahC n)) ∞
      (fun z => Bundle.TotalSpace.mk' (ahC n) z (W z)) U := by
    intro z hz
    exact (Bundle.dR4 base W U z).mpr (aaL z hz)
  have hsum := hV.neg_section.add_section hW
  have adD : Qg ((𝓘(ℝ, ℝ)).prod (gI n))
      (gI n).tangent ∞
      (fun z : ℝ × G.Point => Bundle.TotalSpace.mk' (ahC n) z.2
        (-G.e9.ajt z.2 + (E.extension z.1 z.2).val)) U := by
    intro z hz
    exact (Bundle.dR4 base (fun z => -V z + W z) U z).mp
      (hsum z hz)
  apply vEj isOpen_Ioo
    (p.a2Y.mdifferentiableOn (by simp))
    (fun t q => -G.e9.ajt q + (E.extension t q).val) adD r7
  intro t ht
  rw [E.agrees t ht]
  exact p.a5B t ht
end PoincareMT.k6
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
set_option backward.isDefEq.respectTransparency false in
theorem oXX (R : agU G p)
    {f : G.Point → ℝ} {s : ℝ} (hs : s ∈ nU τ₁ τ₂)
    (hf : Qi (gI n) (𝓘(ℝ, ℝ)) f (R.curve s)) :
    Qn (fun r => f (R.curve r))
      (2 * s * aQB G f (R.curve s) +
        mvfderiv (gI n) f (R.curve s) (R.zP s).val)
      (nU τ₁ τ₂) s := by
  have hR := ((R.smooth.mono R.adn) s hs).mdifferentiableWithinAt (by simp)
  have hcomp := hf.hasMFDerivAt.comp_hasMFDerivWithinAt s hR.hasMFDerivWithinAt
  have h := hcomp.hasFDerivWithinAt.hasDerivWithinAt
  change Qn (fun r => f (R.curve r))
    (mvfderiv (gI n) f (R.curve s)
      (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) R.curve
        (nU τ₁ τ₂) s (1 : ℝ))) _ s at h
  rw [R.a5B s hs, map_add, map_smul, smul_eq_mul] at h
  convert h using 1
  unfold aQB
  ring
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p)
structure bFV (a b : ℝ)
    (P : ∀ s, G.Horizontal (R.curve s)) : Prop where
  ordered : a < b
  adn : Icc a b ⊆ nU τ₁ τ₂
  smooth : Qg (𝓘(ℝ, ℝ))
    ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
    (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (P s)) (Icc a b)
  equation : ∃ E : ahK G R.curve (Icc a b) P,
    ∀ s ∈ Icc a b, ∀ W : G.Horizontal (R.curve s),
      G.e9.q8.inner (R.curve s)
        (as7 G R.curve (Icc a b) P E s) W =
          -(2 * s) * arB G.wC (R.curve s) (P s) W
variable {R} {a b : ℝ} {P Q : ∀ s, G.Horizontal (R.curve s)}
theorem bFV.congr (h : bFV R a b P)
    (heq : ∀ s ∈ Icc a b, P s = Q s) : bFV R a b Q := by
  obtain ⟨E, hE⟩ := h.equation
  let E' := eQN E rfl (fun s hs => heq_of_eq (heq s hs))
  refine ⟨h.ordered, h.adn, ?_, E', ?_⟩
  · exact h.smooth.congr (fun s hs => by rw [← heq s hs])
  · intro s hs W
    change G.e9.q8.inner (R.curve s)
      (as7 G R.curve (Icc a b) P E s) W =
        -(2 * s) * arB G.wC (R.curve s) (Q s) W
    rw [← heq s hs]
    exact hE s hs W
theorem bFV.oYG
    (h : bFV R a b P)
    (E : ahK G R.curve (Icc a b) P) :
    ∀ s ∈ Icc a b, ∀ W : G.Horizontal (R.curve s),
      G.e9.q8.inner (R.curve s)
        (as7 G R.curve (Icc a b) P E s) W =
          -(2 * s) * arB G.wC (R.curve s) (P s) W := by
  obtain ⟨E₀, hE₀⟩ := h.equation
  have hR := R.smooth.mono (h.adn.trans R.adn)
  intro s hs W
  rw [← eub E₀ E hs
    (uniqueDiffOn_Icc h.ordered s hs) ((hR s hs).mdifferentiableWithinAt (by simp))]
  exact hE₀ s hs W
theorem bFV.restrict
    (h : bFV R a b P)
    {c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    bFV R c d P := by
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  have hR := R.smooth.mono (h.adn.trans R.adn)
  obtain ⟨E, hE⟩ := h.equation
  refine ⟨hcd, hsub.trans h.adn, h.smooth.mono hsub,
    bXg E hsub, ?_⟩
  intro s hs W
  rw [← cRV E hsub
    (uniqueDiffOn_Icc hcd s hs) ((hR s (hsub hs)).mdifferentiableWithinAt (by simp))]
  exact hE s (hsub hs) W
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
  (b : G.jN.index)
  (θ : ℝ → (G.oZ.interval (G.jN.interval b)).Point)
  (x : G.jN.wA b)
noncomputable def cgH (z : ℝ × Qa ℝ (Fin n)) : ℝ :=
  Real.sqrt z.1 * afA G.wC
    ((G.jN.cylinder b).tol9
      (θ z.1, (chartAt (Qa ℝ (Fin n)) x).symm z.2))
theorem vzM (t : ℝ) (y : G.jN.wA b) :
    cgH b θ x (t, y.val) = Real.sqrt t *
      afA G.wC ((G.jN.cylinder b).tol9 (θ t, y)) := by
  simp only [cgH, (G.jN.wA b).fQb]
theorem jE6
    (j5 : aaM.{u} n) {J : Set ℝ}
    (hθ : Qg (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞ θ J)
    (hpos : ∀ t ∈ J, 0 < t) :
    Qp ℝ ∞ (cgH b θ x)
      (J ×ˢ (G.jN.wA b : Set _)) := by
  have ht : Qg (𝓘(ℝ, ℝ × Qa ℝ (Fin n))) (𝓡∂ 1) ∞
      (fun z : ℝ × Qa ℝ (Fin n) => θ z.1)
      (J ×ˢ (G.jN.wA b : Set (Qa ℝ (Fin n)))) := by
    have hf : Qm ℝ ∞ (Prod.fst : ℝ × Qa ℝ (Fin n) → ℝ) := contDiff_fst
    exact hθ.comp hf.contMDiff.contMDiffOn (fun _ hz => hz.1)
  have hc : Qg (𝓡 n) (𝓡 n) ∞
      (chartAt (Qa ℝ (Fin n)) x).symm
      (G.jN.wA b : Set _) := by
    simpa only [(G.jN.wA b).dov] using
      (contMDiffOn_chart_symm (I := 𝓡 n) (x := x))
  have hs : Qg (𝓘(ℝ, ℝ × Qa ℝ (Fin n))) (𝓡 n) ∞
      (fun z : ℝ × Qa ℝ (Fin n) =>
        (chartAt (Qa ℝ (Fin n)) x).symm z.2)
      (J ×ˢ (G.jN.wA b : Set (Qa ℝ (Fin n)))) := by
    have hf : Qm ℝ ∞
        (Prod.snd : ℝ × Qa ℝ (Fin n) → Qa ℝ (Fin n)) := contDiff_snd
    exact hc.comp hf.contMDiff.contMDiffOn (fun _ hz => hz.2)
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hscalar := (H.bdO.comp (G.jN.cylinder b).smooth).comp_contMDiffOn
    (ht.prodMk hs)
  exact (contDiffOn_fst.sqrt (fun z hz => (hpos z.1 hz.1).ne')).mul hscalar.contDiffOn
theorem oYw (u : ℝ → G.jN.wA b) {T s : ℝ}
    (hθ : Qi (𝓘(ℝ, ℝ)) (𝓡∂ 1) θ s)
    (hu : Qi (𝓘(ℝ, ℝ)) (𝓡 n) u s)
    (lB : (θ s).val = T - s) :
    aD5 G (fun t => (G.jN.cylinder b).tol9 (θ t, u t))
      (aEb G
        (fun t => (G.jN.cylinder b).tol9 (θ t, u t))) s =
      bTo (G.jN.wA b) (G.jN.metric b).metric T x
        (s, (u s).val) (deriv (fun t => (u t).val) s) (deriv (fun t => (u t).val) s) / 2 +
      cgH b θ x (s, (u s).val) := by
  rw [iiv b θ u hθ hu, luD,
    vzM, lB]
  ring
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {γ : ℝ → G.Point} {J : Set ℝ} {Y Z H : ∀ s, G.Horizontal (γ s)}
noncomputable def ih6 (EY : ahK G γ J Y)
    (EZ : ahK G γ J Z) (c : ℝ) :
    ahK G γ J (fun s => Y s + c • Z s) := by
  let W : ℝ → as6 G.e9 := fun s q =>
    EY.extension s q + c • EZ.extension s q
  let U := EY.aoa.choose ∩ EZ.aoa.choose
  have hU : IsOpen U := EY.aoa.choose_spec.1.inter EZ.aoa.choose_spec.1
  have r7 (s : ℝ) (hs : s ∈ J) : (s, γ s) ∈ U :=
    ⟨EY.aoa.choose_spec.2.1 s hs, EZ.aoa.choose_spec.2.1 s hs⟩
  let base : ContMDiffMap ((𝓘(ℝ, ℝ)).prod (gI n))
      (gI n) (ℝ × G.Point) G.Point ∞ := ⟨Prod.snd, contMDiff_snd⟩
  let : ∀ z, AddCommGroup (((base : ℝ × G.Point → G.Point) *ᵖ G.Horizontal) z) :=
    fun z => inferInstanceAs (AddCommGroup (G.Horizontal (base z)))
  let : ∀ z, Module ℝ (((base : ℝ × G.Point → G.Point) *ᵖ G.Horizontal) z) :=
    fun z => inferInstanceAs (Module ℝ (G.Horizontal (base z)))
  let A : ∀ z, ((base : ℝ × G.Point → G.Point) *ᵖ G.Horizontal) z :=
    fun z => EY.extension z.1 z.2
  let B : ∀ z, ((base : ℝ × G.Point → G.Point) *ᵖ G.Horizontal) z :=
    fun z => EZ.extension z.1 z.2
  have hA : Qg ((𝓘(ℝ, ℝ)).prod (gI n))
      (((𝓘(ℝ, ℝ)).prod (gI n)).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun z => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) z (A z)) U := by
    intro z hz
    exact (Bundle.dR4 base A U z).mpr
      ((EY.aoa.choose_spec.2.2 z hz.1).mono inter_subset_left)
  have hB : Qg ((𝓘(ℝ, ℝ)).prod (gI n))
      (((𝓘(ℝ, ℝ)).prod (gI n)).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun z => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) z (B z)) U := by
    intro z hz
    exact (Bundle.dR4 base B U z).mpr
      ((EZ.aoa.choose_spec.2.2 z hz.2).mono inter_subset_right)
  have hsum := hA.add_section (hB.const_smul_section (a := c))
  have hW : Qg ((𝓘(ℝ, ℝ)).prod (gI n))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun z : ℝ × G.Point => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.Horizontal) z.2 (W z.1 z.2)) U := by
    intro z hz
    exact (Bundle.dR4 base
      (fun z => A z + c • B z) U z).mp (hsum z hz)
  refine {
    extension := W
    domain := EY.domain ∩ EZ.domain
    aHN := EY.aHN.inter EZ.aHN
    arY := fun s hs => ⟨EY.arY s hs, EZ.arY s hs⟩
    wA_smooth := ?_
    aoa := ⟨U, hU, r7, hW⟩
    agrees := ?_
    b5X := ?_ }
  · intro s
    exact ((EY.wA_smooth s).mono inter_subset_left).add_section
      (((EZ.wA_smooth s).mono inter_subset_right).const_smul_section)
  · intro s hs
    dsimp only [W]
    rw [EY.agrees s hs, EZ.agrees s hs]
  · intro s hs
    exact jE9 W s (γ s)
      ((hW _ (r7 s hs)).contMDiffAt (hU.mem_nhds (r7 s hs)))
theorem oXL
    (EY : ahK G γ J Y) (EZ : ahK G γ J Z) (c : ℝ)
    {s : ℝ} (hs : s ∈ J) :
    as7 G γ J (fun r => Y r + c • Z r)
        (ih6 EY EZ c) s =
      as7 G γ J Y EY s +
        c • as7 G γ J Z EZ s := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qo (G.Horizontal (γ s)) :=
    (metric.toCore (γ s)).toNormedAddCommGroupOfTopology
      (metric.continuousAt (γ s)) (metric.isVonNBounded (γ s))
  let : Jh ℝ (G.Horizontal (γ s)) :=
    .ofCoreOfTopology (metric.toCore (γ s))
      (metric.continuousAt (γ s)) (metric.isVonNBounded (γ s))
  obtain ⟨dY, hdY⟩ := EY.b5X s hs
  obtain ⟨dZ, hdZ⟩ := EZ.b5X s hs
  have hd := (hdY.differentiableAt.hasDerivAt.add
    (hdZ.differentiableAt.hasDerivAt.const_smul c)).deriv
  change deriv (fun r => EY.extension r (γ s) + c • EZ.extension r (γ s)) s =
    deriv (fun r => EY.extension r (γ s)) s + c • deriv (fun r => EZ.extension r (γ s)) s at hd
  have hY := ((EY.wA_smooth s _ (EY.arY s hs)).contMDiffAt
    (EY.aHN.mem_nhds (EY.arY s hs))).mdifferentiableAt (by simp)
  have hZ := ((EZ.wA_smooth s _ (EZ.arY s hs)).contMDiffAt
    (EZ.aHN.mem_nhds (EZ.arY s hs))).mdifferentiableAt (by simp)
  have hD := fQl G.wC
  have hadd := hD.add hY ((mdifferentiableAt_const (c := c)).smul_section hZ)
  have hsmul := hD.smul_const c hZ
  change aYW G.wC (EY.extension s + c • EZ.extension s)
      (γ s) = aYW G.wC (EY.extension s) (γ s) +
        aYW G.wC (c • EZ.extension s) (γ s) at hadd
  rw [hsmul] at hadd
  change deriv (fun r => EY.extension r (γ s) + c • EZ.extension r (γ s)) s +
    aYW G.wC (EY.extension s + c • EZ.extension s) (γ s)
      (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ)) = _
  rw [hd, hadd]
  simp only [as7, add_apply, smul_apply, smul_add]
  abel
theorem oZd
    (EY : ahK G γ J Y) (EZ : ahK G γ J Z)
    (EH : ahK G γ J H) (c : ℝ)
    (hH : ∀ s ∈ J, H s = Y s + c • Z s) {s : ℝ} (hs : s ∈ J)
    (hJ : UniqueDiffWithinAt ℝ J s)
    (hγ : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n) γ J s) :
    as7 G γ J H EH s =
      as7 G γ J Y EY s +
        c • as7 G γ J Z EZ s := by
  let EA := d89 EH (fun _ _ => rfl) (fun r hr => heq_of_eq (hH r hr))
  have h := eq_of_heq
    (eQO EH (fun _ _ => rfl)
      (fun r hr => heq_of_eq (hH r hr)) hs)
  exact h.trans ((eub EA
    (ih6 EY EZ c) hs hJ hγ).trans
      (oXL EY EZ c hs))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {γ : ℝ → G.Point} {J : Set ℝ} {P : ∀ s, G.Horizontal (γ s)}
noncomputable def luR (E : ahK G γ J P)
    (c : ℝ → ℝ) (hc : Qm ℝ ∞ c) :
    ahK G γ J (fun s => c s • P s) :=
  jFA E id c contDiff_id hc (fun _ hs => hs)
theorem vAv (E : ahK G γ J P)
    (c : ℝ → ℝ) (hc : Qm ℝ ∞ c) {s : ℝ} (hs : s ∈ J) :
    as7 G γ J (fun r => c r • P r)
        (luR E c hc) s =
      deriv c s • P s + c s • as7 G γ J P E s := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qo (G.Horizontal (γ s)) :=
    (metric.toCore (γ s)).toNormedAddCommGroupOfTopology
      (metric.continuousAt (γ s)) (metric.isVonNBounded (γ s))
  let : Jh ℝ (G.Horizontal (γ s)) :=
    .ofCoreOfTopology (metric.toCore (γ s))
      (metric.continuousAt (γ s)) (metric.isVonNBounded (γ s))
  obtain ⟨d, hd⟩ := E.b5X s hs
  have hc' := (hc.differentiable (by simp) s).hasDerivAt
  have u7 : deriv (fun r => c r • E.extension r (γ s)) s =
      c s • deriv (fun r => E.extension r (γ s)) s + deriv c s • P s := by
    simpa only [Pi.smul_def', E.agrees s hs] using
      (hc'.smul hd.differentiableAt.hasDerivAt).deriv
  have oD := ((E.wA_smooth s _ (E.arY s hs)).contMDiffAt
    (E.aHN.mem_nhds (E.arY s hs))).mdifferentiableAt (by simp)
  have hcov := (fQl G.wC).smul_const
    (c s) oD
  change deriv (fun r => c r • E.extension r (γ s)) s +
    aYW G.wC (c s • E.extension s) (γ s)
      (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ)) = _
  rw [u7, hcov]
  simp only [as7, smul_apply, smul_add]
  abel
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {γ : ℝ → G.Point} {J : Set ℝ} {Y P : ∀ s, G.Horizontal (γ s)}
def oZ0 (EY : ahK G γ J Y)
    (EP : ahK G γ J P)
    (hP : ∀ s ∈ J, as7 G γ J Y EY s = P s) :
    cbg G γ J where
  field := Y
  extension := EY
  bCX := { EP with
    agrees := fun s hs => (EP.agrees s hs).trans (hP s hs).symm }
theorem vDp (EY : ahK G γ J Y)
    (EP : ahK G γ J P)
    (hP : ∀ s ∈ J, as7 G γ J Y EY s = P s)
    {s : ℝ} (hs : s ∈ J) : bjg (oZ0 EY EP hP) s = P s :=
  hP s hs
variable {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
theorem jFJ
    (Q : cbg G R.curve (nU τ₁ τ₂))
    (hQ : ∀ s ∈ nU τ₁ τ₂,
      ∀ W : G.Horizontal (R.curve s), bAC G R Q s W = 0) :
    bC1 R (Real.sqrt τ₁) (Real.sqrt τ₂)
      (fun s => (Q.field s, bjg Q s)) := by
  have hR := R.smooth.mono R.adn
  refine ⟨Real.sqrt_lt_sqrt p.akW p.ad4, Subset.rfl,
    dR1 Q.extension hR,
    dR1 Q.bCX hR,
    Q.extension, Q.bCX, fun _ _ => rfl, ?_⟩
  exact hQ
theorem bC1.vDn
    {z : ∀ s, G.Horizontal (R.curve s) × G.Horizontal (R.curve s)}
    (h : bC1 R (Real.sqrt τ₁) (Real.sqrt τ₂) z) :
    ∃ Q : cbg G R.curve (nU τ₁ τ₂),
      Q.field = (fun s => (z s).1) ∧
      (∀ s ∈ nU τ₁ τ₂, bjg Q s = (z s).2) ∧
      ∀ s ∈ nU τ₁ τ₂,
        ∀ W : G.Horizontal (R.curve s), bAC G R Q s W = 0 := by
  obtain ⟨EY, EP, hY, hP⟩ := h.equations
  refine ⟨oZ0 EY EP hY, rfl,
    fun _ hs => vDp EY EP hY hs, ?_⟩
  intro s hs W
  change dCq R s (z s).1
    (as7 G R.curve (Icc (Real.sqrt τ₁) (Real.sqrt τ₂))
      (fun r => (z r).1) EY s)
    (as7 G R.curve (Icc (Real.sqrt τ₁) (Real.sqrt τ₂))
      (fun r => (z r).2) EP s) W = 0
  rw [hY s hs]
  exact hP s hs W
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
private theorem vDb (p : F.Point) :
    F.aou p (F.ajt p) = 0 := by
  apply Subtype.ext
  simp only [F.cRj, F.ajt_normalized, one_smul, sub_self]
  rfl
private theorem vDc
    (f g : F.Point → ℝ) (V W : as6 F) {p : F.Point}
    (hf : Qi (gI n) 𝓘(ℝ) f p)
    (hg : Qi (gI n) 𝓘(ℝ) g p)
    (hV : Qi (gI n) (gI n).tangent
      (T% (a84 F V)) p)
    (hW : Qi (gI n) (gI n).tangent
      (T% (a84 F W)) p) :
    F.aou p (VectorField.mlieBracket (gI n)
      (fun q : F.Point => f q • F.ajt q + (V q).val)
      (fun q : F.Point => g q • F.ajt q + (W q).val) p) =
      f p • bqL F W p - g p • bqL F V p +
        (show F.Horizontal p from F.aou p (VectorField.mlieBracket
          (gI n) (a84 F V)
            (a84 F W) p)) := by
  let χ : (q : F.Point) → Qc (gI n) q := F.ajt
  have hχs : Qr (gI n) (gI n).tangent ∞ (T% χ) :=
    F.b1a
  have hχ : Qi (gI n) (gI n).tangent (T% χ) p :=
    (hχs p).mdifferentiableAt (by simp)
  have hswap : VectorField.mlieBracket (gI n)
      (a84 F V) χ p =
        -VectorField.mlieBracket (gI n) χ (a84 F V) p :=
    VectorField.mlieBracket_swap_apply
  change F.aou p (VectorField.mlieBracket (gI n)
    (f • χ + a84 F V)
    (g • χ + a84 F W) p) = _
  simp only [VectorField.mlieBracket_add_left (hf.smul_section hχ) hV,
    VectorField.mlieBracket_add_right (hg.smul_section hχ) hW,
    VectorField.mlieBracket_smul_left hf hχ,
    VectorField.mlieBracket_smul_right hg hχ, VectorField.mlieBracket_self,
    Pi.zero_apply, smul_zero, smul_neg, add_zero, hswap, map_add, map_smul, map_neg,
    show F.aou p (χ p) = 0 from vDb p, zero_add,
    bqL]
  dsimp only [χ]
  abel
theorem vDd
    (v8 : ao8.{0} n)
    (D : arj F S) {T : a83}
    (cover : b08 F T)
    {O : Set F.Point} (hO : IsOpen O) (f g : F.Point → ℝ)
    {V W : as6 F}
    (hV : aBV F V O)
    (hW : aBV F W O) {p : F.Point} (hp : p ∈ O)
    (hf : Qi (gI n) 𝓘(ℝ) f p)
    (hg : Qi (gI n) 𝓘(ℝ) g p) :
    aYW D W p (f p • F.ajt p + (V p).val) -
        aYW D V p (g p • F.ajt p + (W p).val) =
      F.aou p (VectorField.mlieBracket (gI n)
        (fun q : F.Point => f q • F.ajt q + (V q).val)
        (fun q : F.Point => g q • F.ajt q + (W q).val) p) := by
  rw [vDc f g V W hf hg
    ((hV.eOQ.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hW.eOQ.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp))]
  simp only [map_add, map_smul, oZU,
    oZV]
  rw [← jFI v8 D cover hO hV hW hp]
  abel
theorem oZW
    {V : (p : F.Point) → Qc (gI n) p} {p : F.Point}
    (hV : Qt (gI n) (gI n).tangent ∞ (T% V) p) :
    Qt (gI n) 𝓘(ℝ) ∞
      (fun q => (show ℝ from mfderiv (gI n) 𝓘(ℝ) F.rW q (V q))) p := by
  have ht : Qr (gI n) 𝓘(ℝ) ∞ F.rW := F.bdJ
  have hd := ((ht p).mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
    (b₁ := id) (b₂ := F.rW) hV (ht p)
  simpa using (contMDiffAt_totalSpace.mp hd).2
theorem vCj
    (v8 : ao8.{0} n)
    (D : arj F S) {T : a83}
    (cover : b08 F T)
    {O : Set F.Point} (hO : IsOpen O)
    {V W : (p : F.Point) → Qc (gI n) p}
    (hV : Qg (gI n) (gI n).tangent ∞ (T% V) O)
    (hW : Qg (gI n) (gI n).tangent ∞ (T% W) O)
    {p : F.Point} (hp : p ∈ O) :
    aYW D (fun q => F.aou q (W q)) p (V p) -
        aYW D (fun q => F.aou q (V q)) p (W p) =
      F.aou p (VectorField.mlieBracket (gI n) V W p) := by
  let f : F.Point → ℝ := fun q => mfderiv (gI n) 𝓘(ℝ) F.rW q (V q)
  let g : F.Point → ℝ := fun q => mfderiv (gI n) 𝓘(ℝ) F.rW q (W q)
  have r8 : Qr (gI n).tangent
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : TangentBundle (gI n) F.Point =>
        TotalSpace.mk' (Qa ℝ (Fin n)) (E := F.Horizontal) v.proj
          (F.aou v.proj v.2)) := F.b5W
  have hVh : aBV F (fun q => F.aou q (V q)) O :=
    r8.comp_contMDiffOn hV
  have hWh : aBV F (fun q => F.aou q (W q)) O :=
    r8.comp_contMDiffOn hW
  have hf := (oZW (hV.contMDiffAt (hO.mem_nhds hp))).mdifferentiableAt
    (by simp)
  have hg := (oZW (hW.contMDiffAt (hO.mem_nhds hp))).mdifferentiableAt
    (by simp)
  have h := vDd v8 D cover hO f g hVh hWh hp hf hg
  have hVeq : (fun q => f q • F.ajt q + (F.aou q (V q)).val) = V :=
    funext fun q => (F.eON q (V q)).symm
  have aTi : (fun q => g q • F.ajt q + (F.aou q (W q)).val) = W :=
    funext fun q => (F.eON q (W q)).symm
  rw [hVeq, aTi] at h
  rw [congrFun hVeq p, congrFun aTi p] at h
  exact h
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma lJw
    (D : aO g) (hD : D.adt)
    (x : M) (a b c : Qc (𝓡 n) x) :
    (∑ i, D.j7 D.wX x
      ![g.orthonormalBasis x i, g.orthonormalBasis x i, a, b, c]) =
      akR D x b c a := by
  simp_rw [D.dMu hD x
    (g.orthonormalBasis x _) (g.orthonormalBasis x _) a b c]
  rw [Finset.sum_neg_distrib,
    D.jou hD]
  simp only [akR]
  rw [D.cPG hD x c a b,
    D.cPG hD x b a c]
  ring
lemma wAR
    (D : aO g) (hD : D.adt)
    (x : M) (s a b c : Qc (𝓡 n) x) :
    (∑ i, D.j7
      (D.j7 D.wX) x
      ![s, g.orthonormalBasis x i, g.orthonormalBasis x i, a, b, c]) =
      D.j7
        (fun y z => akR D y (z 0) (z 1) (z 2)) x ![s, b, c, a] := by
  let P : r6 n M 3 := fun y z => akR D y (z 0) (z 1) (z 2)
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![1, 2, 0] (by decide)
  have heq : g.ak7 (D.j7 D.wX) =
      fun y z => P y (z ∘ σ) := by
    funext y z
    have hz : z = ![z 0, z 1, z 2] := by ext i; fin_cases i <;> rfl
    rw [hz]
    change (∑ i, D.j7 D.wX y
      ![g.orthonormalBasis y i, g.orthonormalBasis y i, z 0, z 1, z 2]) = _
    exact lJw D hD y _ _ _
  have h := D.cq1 (hD.2.2.1 _ _ hD.1) x s ![a, b, c]
  rw [heq, D.bpY] at h
  simp only [Matrix.Fin.cons_vecCons] at h
  have hz : Fin.cons s (fun j : Fin 3 => (![s, a, b, c] (σ j).succ)) =
      ![s, b, c, a] := by ext i; fin_cases i <;> rfl
  change D.j7 P x
    (Fin.cons s (fun j => (![s, a, b, c] (σ j).succ))) = _ at h
  rw [hz] at h
  exact h.symm
lemma wAS
    (D : aO g) (hD : D.adt)
    (x : M) (s a b c : Qc (𝓡 n) x) :
    let e := g.orthonormalBasis x
    (∑ i, D.j7
      (D.j7 D.wX) x ![e i, s, e i, a, b, c]) =
      D.j7
        (fun y z => akR D y (z 0) (z 1) (z 2)) x ![s, b, c, a] +
      (∑ j, D.e4 x s (e j) * D.jW x (e j) a b c) -
      (∑ i, ∑ j, D.jW x (e i) s (e j) a *
        D.jW x (e i) (e j) b c) -
      (∑ i, ∑ j, D.jW x (e i) s (e j) b *
        D.jW x (e i) a (e j) c) -
      (∑ i, ∑ j, D.jW x (e i) s (e j) c *
        D.jW x (e i) a b (e j)) := by
  let e := g.orthonormalBasis x
  have hcomm (i) := D.d40 hD.1 x (e i) s ![e i, a, b, c]
  simp_rw [D.epn hD.1] at hcomm
  simp only [Matrix.Fin.cons_vecCons, Fin.sum_univ_four, aO.wX,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    ↓reduceIte] at hcomm
  simp at hcomm
  have hsum := congrArg (fun f : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) → ℝ =>
    ∑ i, f i) (funext hcomm)
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib] at hsum
  have fO (p q r z : Qc (𝓡 n) x) :
      D.jW x p q r z = -D.jW x q p r z := by
    rw [(hD.2.2.2.1 x p q r z).2.1, (hD.2.2.2.1 x r z p q).1,
      (hD.2.2.2.1 x r z q p).2.1]
  have htrace : (∑ i, ∑ j, D.jW x (e i) s (e j) (e i) *
      D.jW x (e j) a b c) =
      -(∑ j, D.e4 x s (e j) * D.jW x (e j) a b c) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul]
    simp_rw [fO (e _) s]
    rw [Finset.sum_neg_distrib, neg_mul]
    rfl
  change (∑ i, D.j7
      (D.j7 D.wX) x ![e i, s, e i, a, b, c]) = _
  rw [htrace] at hsum
  have hdiv := wAR D hD x s a b c
  dsimp only [e] at hsum
  linarith only [hsum, hdiv]
lemma wz5
    (D : aO g) (hD : D.adt)
    (x : M) (s a b c : Qc (𝓡 n) x) :
    let e := g.orthonormalBasis x
    (∑ i, D.j7
      (D.j7 D.wX) x ![e i, s, e i, a, b, c]) =
      D.j7
        (fun y z => akR D y (z 0) (z 1) (z 2)) x ![s, b, c, a] +
      (∑ j, D.e4 x s (e j) * D.jW x (e j) a b c) +
      D.aua x s a c b - D.aua x s a b c +
      D.aua x s c a b - D.aua x s b a c := by
  let e := g.orthonormalBasis x
  have fO (p q r z : Qc (𝓡 n) x) :
      D.jW x p q r z = -D.jW x q p r z := by
    rw [(hD.2.2.2.1 x p q r z).2.1, (hD.2.2.2.1 x r z p q).1,
      (hD.2.2.2.1 x r z q p).2.1]
  have aCw (p q r z : Qc (𝓡 n) x) :
      D.jW x p q r z = D.jW x q p z r := by
    rw [fO p q r z, (hD.2.2.2.1 x q p r z).1, neg_neg]
  have bFz (i j) : D.jW x (e i) (e j) b c =
      D.jW x b (e i) c (e j) - D.jW x c (e i) b (e j) := by
    have h := (hD.2.2.2.1 x (e i) (e j) b c).2.2.1
    rw [(hD.2.2.2.1 x (e j) b (e i) c).2.1,
      aCw (e i) c (e j) b, (hD.2.2.2.1 x b (e i) (e j) c).1] at h
    linarith only [h]
  have hA : (∑ i, ∑ j, D.jW x (e i) s (e j) a *
        D.jW x (e i) (e j) b c) =
      D.aua x s a b c - D.aua x s a c b := by
    simp_rw [aCw (e _) s, bFz, mul_sub]
    simp only [Finset.sum_sub_distrib]
    rfl
  have hB : (∑ i, ∑ j, D.jW x (e i) s (e j) b *
        D.jW x (e i) a (e j) c) = D.aua x s b a c := by
    simp_rw [aCw (e _) s, aCw (e _) a]
    rfl
  have hC : (∑ i, ∑ j, D.jW x (e i) s (e j) c *
        D.jW x (e i) a b (e j)) = -D.aua x s c a b := by
    simp_rw [aCw (e _) s, fO (e _) a, mul_neg]
    simp only [Finset.sum_neg_distrib]
    rfl
  have h := wAS D hD x s a b c
  dsimp only at h ⊢
  change (∑ i, D.j7
    (D.j7 D.wX) x ![e i, s, e i, a, b, c]) = _ at h
  rw [hA, hB, hC] at h
  linarith only [h]
end Poincare.bY.ad8
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
lemma wmI
    (hC : kD.{u}) {T₀ T₁ : ℝ}
    (F : bY n M (Set.Ioo T₀ T₁)) {t : ℝ}
    (_ht : t ∈ Set.Ioo T₀ T₁) (x : M) (τ : ℝ)
    (aPN : dpm F t x τ) :
    0 ≤ (F.connection t).laplacian (F.connection t).aF x +
      2 * (F.connection t).z6 x + (F.connection t).aF x / τ := by
  have hsum : 0 ≤ ∑ i, aLs (F.connection t) τ x
      ((F.metric t).orthonormalBasis x i) ((F.metric t).orthonormalBasis x i) := by
    apply Finset.sum_nonneg
    intro i _
    exact Matrix.PosSemidef.diag_nonneg aPN (i := Sum.inr i)
  calc
    0 ≤ 2 * (∑ i, aLs (F.connection t) τ x
        ((F.metric t).orthonormalBasis x i) ((F.metric t).orthonormalBasis x i)) :=
      mul_nonneg (by norm_num) hsum
    _ = _ := by
      rw [plW (F.connection t)
        (hC.acO n M (F.metric t) (F.connection t)) τ x]
      ring
end Poincare.bY.ad8
end
section
open Set Filter Metric Poincare.Gluing
open scoped Topology NNReal
namespace PoincareMT.adN
theorem bv5.wv1
    {n : ℕ} {U : ℕ → Set (Qa ℝ (Fin n))} {hU : ∀ i, IsOpen (U i)}
    [∀ i, Nonempty (Piece U i)] {O : avO (fun i => Piece U i)}
    {M : ℕ → Type*} [∀ k, MetricSpace (M k)] {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j, TendstoLocallyUniformly
      (fun k (p : Piece U i × Piece U j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
    (hrel : ∀ i j (x : Piece U i) (y : Piece U j),
      O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0)
    (L : ℕ → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    {F : ∀ k, Quotient O.setoid → M k} {V : Set (Quotient O.setoid)}
    (h : bv5 U hU O e F V) (hV : IsOpen V)
    (hF : ∀ᶠ k in atTop, Topology.IsOpenEmbedding (fun z : V => F k z))
    {Y : Type*} [MetricSpace Y] {f : Quotient O.setoid → Y}
    (hf : Topology.IsOpenEmbedding f) {K : Set Y} (hK : Qh K) (hKV : K ⊆ f '' V)
    (o : ∀ i, Piece U i) {C : ℝ≥0}
    (lC : ∀ i, LipschitzWith C (f ∘ O.include i))
    (hcenter : ∀ i, f (O.include i (o i)) ∈ K)
    {r₀ c : ℝ} (hr₀ : 0 < r₀) (hc : 0 < c)
    (hcompact : ∀ r : ℝ, 0 < r → r < r₀ → ∀ i, Qh (closedBall (o i) r))
    (jG : ∀ k i y, y ∈ closedBall (o i) r₀ →
      c * dist y (o i) ≤ dist (e k i y) (e k i (o i)))
    (hconn : ∀ k i r, IsPreconnected (ball (e k i (o i)) r))
    (p : ∀ k, M k)
    (evJ : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ᶠ k in atTop,
      ∀ x : M k, |dist (p k) x - 1| ≤ δ → ∃ j ≤ N, dist x (e k j (o j)) < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
      {x : M k | |dist (p k) x - 1| ≤ δ} ⊆ F k '' V := by
  obtain ⟨a, ha, lU⟩ := Poincare.Topology.wv2
    hf hV hK hKV O.include o lC hcenter
  let r := min a (r₀ / 2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hra : r ≤ a := min_le_left _ _
  have cru : r < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
  have bXd (i : ℕ) : O.include i '' closedBall (o i) r ⊆ V :=
    (image_mono (closedBall_subset_closedBall hra)).trans (lU i)
  obtain ⟨δ, hδ, N, d6k⟩ := evJ (c * r / 2) (by positivity)
  have hcover (i : ℕ) : ∀ᶠ k in atTop,
      ball (e k i (o i)) (c * r / 2) ⊆ (F k ∘ O.include i) '' ball (o i) r :=
    h.wvY hD hrel L he hV hF hr hc (hcompact r hr cru i)
      (bXd i) (fun k y hy => jG k i y (closedBall_subset_closedBall cru.le hy))
      (fun k => hconn k i _)
  have hfinite := (Finset.range (N + 1)).eventually_all.mpr fun i _ => hcover i
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [d6k, hfinite] with k wv3 bqR x hx
  obtain ⟨i, hi, hxi⟩ := wv3 x hx
  obtain ⟨y, hy, hxy⟩ := bqR i (Finset.mem_range.mpr (by omega)) hxi
  exact ⟨O.include i y, bXd i (mem_image_of_mem _ (ball_subset_closedBall hy)), hxy⟩
end PoincareMT.adN
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.al3
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space
theorem wya
    {n : ℕ} {C : ℕ → d5.{0} n} {J : ℕ → Set ℝ}
    (F : ∀ k, bY n (C k).carrier (J k)) {p : ∀ k, (C k).carrier} {T : ℝ}
    (G : al3 C (fun k => (F k).metric) p T)
    (hT : 0 < T)
    (htime : ∀ a b : ℝ, b < T → ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (v : ℝ)
    (z9 : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      ENNReal.ofReal (v * r ^ n) ≤
        ((F k).metric 0).e6 (((F k).metric 0).ball (p k) r)) :
    ∀ r : ℝ, 0 < r → ENNReal.ofReal (v * r ^ n) ≤
      (G.m4.metric 0).e6 ((G.m4.metric 0).ball G.base r) := by
  obtain ⟨a, b, ha, hb, hbT, _⟩ := cmY hT
    isCompact_singleton (singleton_subset_iff.mpr hT)
  obtain ⟨N, hN⟩ := dpi
    (G.ahP.tendsto_atTop.eventually (htime a b hbT))
  let W := G.window F (ha.trans hb) hbT.le N hN
  apply W.ioO ⟨ha, hb⟩ hcomplete v
  intro r hr
  exact (G.ahP.tendsto_atTop.comp (tendsto_add_atTop_nat N)).eventually
    (z9 r hr)
end PoincareMT.al3
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem aO.lG5
    {g : RiemannianMetric n M} (D : aO g) (hn : n ≤ 1) (x : M) :
    D.iQ x = 0 := by
  let b := g.orthonormalBasis x
  have hdim : Module.finrank ℝ (Qc (𝓡 n) x) = n :=
    finrank_euclideanSpace_fin
  have hindex (k l : Fin (Module.finrank ℝ (Qc (𝓡 n) x))) : k = l := by
    apply Fin.ext
    have hk := k.isLt
    have hl := l.isLt
    omega
  have hzero (i j k l : Fin (Module.finrank ℝ (Qc (𝓡 n) x))) :
      D.jW x (b i) (b j) (b k) (b l) = 0 := by
    rw [hindex l k]
    exact D.cGe x (b i) (b j) (b k)
  change Real.sqrt (∑ i, ∑ j, ∑ k, ∑ l,
    (D.jW x (b i) (b j) (b k) (b l)) ^ 2) = 0
  simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, Real.sqrt_zero]
theorem bY.lG5
    {J : Set ℝ} (F : bY n M J) (hn : n ≤ 1) (t : ℝ) (x : M) :
    (F.connection t).iQ x = 0 :=
  (F.connection t).lG5 hn x
theorem bY.phT
    {J : Set ℝ} (F : bY n M J) (hn : n ≤ 1) :
    ∀ t : ℝ, ∀ x : M, (F.connection t).iQ x ≤ 0 := by
  intro t x
  exact le_of_eq (F.lG5 hn t x)
end PoincareMT
end
section
open Set MeasureTheory Filter
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qv M] [Jc M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem wnz
    (F : bY n M J) {a b P : ℝ} (hab : a ≤ b)
    (hJ : Icc a b ⊆ interior J)
    (hD : ∀ t ∈ Icc a b, (F.connection t).adt)
    {S K : Set M} (hS : MeasurableSet S) (hK : Qh K) (hSK : S ⊆ K)
    (hP : ∀ t ∈ Ioo a b,
      (∫ y in S, (F.connection t).aF y ∂(F.metric t).e6) ≤ P) :
    ((F.metric a).e6 S).toReal - P * (b - a) ≤
      ((F.metric b).e6 S).toReal := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      Qs (fun s => ((F.metric s).e6 S).toReal)
        (-(∫ y in S, (F.connection t).aF y
          ∂(F.metric t).e6)) t :=
    F.phU (hJ ht) (hD t ht) hS hK hSK
  have hcont : Qf (fun s => ((F.metric s).e6 S).toReal) (Icc a b) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun s => ((F.metric s).e6 S).toReal)
      (interior (Icc a b)) :=
    fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hbound : ∀ t ∈ interior (Icc a b),
      -P ≤ deriv (fun s => ((F.metric s).e6 S).toReal) t := by
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact neg_le_neg (hP t (by simpa only [interior_Icc] using ht))
  have h := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont hdiff hbound
    a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  linarith
theorem wnA
    (F : bY n M J) {a b : ℝ}
    (hJ : Icc a b ⊆ interior J)
    (hD : ∀ t ∈ Icc a b, (F.connection t).adt)
    {S K : Set M} (hS : MeasurableSet S) (hK : Qh K) (hSK : S ⊆ K)
    (hR : ∀ t ∈ Ioo a b, 0 ≤
      ∫ y in S, (F.connection t).aF y ∂(F.metric t).e6) :
    AntitoneOn (fun t => ((F.metric t).e6 S).toReal) (Icc a b) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      Qs (fun s => ((F.metric s).e6 S).toReal)
        (-(∫ y in S, (F.connection t).aF y
          ∂(F.metric t).e6)) t :=
    F.phU (hJ ht) (hD t ht) hS hK hSK
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  exact neg_nonpos.mpr (hR t (by simpa only [interior_Icc] using ht))
theorem phV
    (F : bY n M J) {a b : ℝ}
    (hJ : Icc a b ⊆ interior J)
    (hD : ∀ t ∈ Icc a b, (F.connection t).adt)
    {S K : Set M} (hS : MeasurableSet S) (hK : Qh K) (hSK : S ⊆ K)
    (hR : ∀ t ∈ Icc a b, ∀ x ∈ S, 0 ≤ (F.connection t).aF x) :
    AntitoneOn (fun t => ((F.metric t).e6 S).toReal) (Icc a b) := by
  apply F.wnA hJ hD hS hK hSK
  intro t ht
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem hS] with x hx
  exact hR t (Ioo_subset_Icc_self ht) x hx
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology
namespace Poincare.bY.ad8
open PoincareMT Poincare.VectorBundle
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem wni [T2Space M]
    (g : RiemannianMetric n M) {K : Set M} (hK : Qh K) :
    letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    Qh {q : dcC (F := Qa ℝ (Fin n))
        (E := Qc (𝓡 n)) (Fin n) ×
        Qa ℝ ((Fin n × Fin n) ⊕ Fin n) |
      q.1.val.1 ∈ K ∧ Orthonormal ℝ (bmX.vector q.1) ∧ ‖q.2‖ = 1 ∧
        ∀ i j, q.2 (Sum.inl (i, j)) = -q.2 (Sum.inl (j, i))} := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Qy M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  let A := dcC (F := Qa ℝ (Fin n))
    (E := (Qc (𝓡 n) : M → Type _)) (Fin n)
  let C := Qa ℝ ((Fin n × Fin n) ⊕ Fin n)
  have hframe := wnj
    (F := Qa ℝ (Fin n)) (E := Qc (𝓡 n)) (I := Fin n) hK
  have bgF : IsClosed {q : A × C |
      ∀ i j, q.2 (Sum.inl (i, j)) = -q.2 (Sum.inl (j, i))} := by
    have heq : {q : A × C | ∀ i j, q.2 (Sum.inl (i, j)) = -q.2 (Sum.inl (j, i))} =
        ⋂ i, ⋂ j, {q : A × C | q.2 (Sum.inl (i, j)) = -q.2 (Sum.inl (j, i))} := by
      ext q
      simp only [mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((PiLp.continuous_apply 2 _ (Sum.inl (i, j))).comp continuous_snd)
        (((PiLp.continuous_apply 2 _ (Sum.inl (j, i))).comp continuous_snd).neg)
  have h := (hframe.prod (isCompact_sphere (0 : C) 1)).inter_right bgF
  convert h using 1
  ext q
  simp only [mem_inter_iff, mem_prod, mem_ofPred_eq, Metric.mem_sphere,
    dist_zero_right]
  tauto
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators Topology
open Filter
namespace PoincareMT.aO
private def qkS
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) (u v : E) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ := by
  have h1 (a b c : E) : Function.update ![u, a, v, b] 1 c = ![u, c, v, b] := by
    ext i; fin_cases i <;> simp
  have h3 (a b c : E) : Function.update ![u, a, v, b] 3 c = ![u, a, v, c] := by
    ext i; fin_cases i <;> simp
  exact LinearMap.mk₂ ℝ (fun a b => A ![u, a, v, b])
    (fun a a' b => by simpa only [MultilinearMap.toLinearMap_apply, h1] using
      (A.toLinearMap   ![u, a, v, b] 1).map_add a a')
    (fun c a b => by simpa only [MultilinearMap.toLinearMap_apply, h1] using
      (A.toLinearMap  ![u, a, v, b] 1).map_smul c a)
    (fun a b b' => by simpa only [MultilinearMap.toLinearMap_apply, h3] using
      (A.toLinearMap   ![u, a, v, b] 3).map_add b b')
    (fun c a b => by simpa only [MultilinearMap.toLinearMap_apply, h3] using
      (A.toLinearMap  ![u, a, v, b] 3).map_smul c b)
section Manifold
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem fmf (D : aO g) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qc (𝓡 n) x))
    (A : MultilinearMap ℝ (fun _ : Fin 4 => Qc (𝓡 n) x) ℝ)
    (hA : ∀ w, D.jW x (w 0) (w 1) (w 2) (w 3) = A w)
    (u v : Qc (𝓡 n) x) :
    D.e4 x u v = ∑ i, ∑ j,
      (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j *
        D.jW x u (b i) v (b j) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := cew (qkS A u v)
    b (g.orthonormalBasis x)
  change (∑ i, A ![u, g.orthonormalBasis x i, v, g.orthonormalBasis x i]) =
    ∑ i, ∑ j, (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j *
      A ![u, b i, v, b j] at h
  simpa [← hA, e4] using h
theorem zpn
    {N : Type*} [Qb N]
    [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
    {h : RiemannianMetric n N} (D : aO g) (D' : aO h)
    (x : M) (y : N)
    (e : Qc (𝓡 n) x ≃ₗ[ℝ] Qc (𝓡 n) y)
    (d7 : ∀ u v, h.inner y (e u) (e v) = g.inner x u v)
    (kq : ∀ u v w z, D'.jW y (e u) (e v) (e w) (e z) =
      D.jW x u v w z)
    (B : MultilinearMap ℝ (fun _ : Fin 4 => Qc (𝓡 n) y) ℝ)
    (hB : ∀ w, D'.jW y (w 0) (w 1) (w 2) (w 3) = B w)
    (u v : Qc (𝓡 n) x) :
    D.e4 x u v = D'.e4 y (e u) (e v) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let e' := e.isometryOfInner d7
  have hc := bRM (qkS B (e u) (e v))
    ((g.orthonormalBasis x).map e') (h.orthonormalBasis y)
  change (∑ i, B ![e u, e (g.orthonormalBasis x i), e v,
    e (g.orthonormalBasis x i)]) =
      ∑ i, B ![e u, h.orthonormalBasis y i, e v, h.orthonormalBasis y i] at hc
  simpa [← hB, kq, e4] using hc
end Manifold
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem fDk
    {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ a, aO (aa1 a)) (D : aO g)
    (x u v : Qa ℝ (Fin n))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qa ℝ (Fin n)))
    (h : ∀ r : ℕ, r ≤ 2 → ∀ a c : ι,
      Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (aa1 i).inner y (b a) (b c)) x) l
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x))) :
    Tendsto (fun i => (aiq i).e4 x u v) l (𝓝 (D.e4 x u v)) := by
  classical
  obtain ⟨hzero, hone, htwo⟩ :=
    RiemannianMetric.em9 x b h
  let bvd : α → Matrix ι ι ℝ := fun a i j => (aa1 a).inner x (b i) (b j)
  let G : Matrix ι ι ℝ := fun i j => g.inner x (b i) (b j)
  have a7E : Tendsto bvd l (𝓝 G) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact ((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.continuousAt.tendsto.comp
      ((ContinuousLinearMap.apply ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) (b i)).continuous.continuousAt.tendsto.comp hzero))
  have hdet : G.det ≠ 0 := by
    let : Bundle.RiemannianBundle
        (Qc (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change (Matrix.gram ℝ (show Module.Basis ι ℝ (TangentSpace (𝓡 n) x) from b)).det ≠ 0
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr b.linearIndependent
  have hinv : Tendsto (fun a => (bvd a)⁻¹) l (𝓝 G⁻¹) := by
    apply (continuousAt_matrix_inv G ?_).tendsto.comp a7E
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hdet
  have heq (g' : RiemannianMetric n (Qa ℝ (Fin n)))
      (D' : aO g') :=
    D'.fmf x b (D'.bRY x).choose
      (D'.bRY x).choose_spec u v
  simp_rw [heq]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv i)) j).mul
    (fDi aiq D x u (b i) v (b j) hzero hone htwo)
theorem ewE
    {N : Type*} [Qb N]
    [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
    {h : RiemannianMetric n N} (D : aO g) (D' : aO h)
    {f : Qa ℝ (Fin n) → N} {x : Qa ℝ (Fin n)}
    (hf : Qt (𝓡 n) (𝓡 n) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : Qa ℝ (Fin n),
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    (u v : Qa ℝ (Fin n)) :
    D.e4 x u v = D'.e4 (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) := by
  obtain ⟨e, he⟩ := hinv.self_of_nhds
  obtain ⟨B, hB⟩ := D.bRY x
  have h := D'.zpn D (f x) x e.symm.toLinearEquiv
    (fun a b => by
      rw [d7.self_of_nhds, ← he]
      simp)
    (fun a b c d => by
      rw [D.cqU D' hf hinv d7, ← he]
      simp) B hB (e u) (e v)
  rw [← he]
  simpa using h.symm
end PoincareMT.aO
end
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem vTO
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    {U : Set M} (hU : IsOpen U)
    (X Y Z : (x : M) → Qc (𝓡 n) x)
    (hX : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    let c := extChartAt (𝓡 n) x
    let q := fun y (u v : Qc (𝓡 n) y) =>
      -2 * (F.connection t).e4 y u v
    let d := fun (V W : (y : M) → Qc (𝓡 n) y)
        (a : Qa ℝ (Fin n)) =>
      fderiv ℝ (fun z => q (c.symm z) (V (c.symm z)) (W (c.symm z)))
        (c x) a
    Qs
      (fun s => 2 * (F.metric s).inner x
        ((F.connection s).connection Y x (X x)) (Z x))
      (d Y Z (X x) + d Z X (Y x) - d X Y (Z x) +
        q x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x) -
        q x (Y x) (VectorField.mlieBracket (𝓡 n) X Z x) -
        q x (X x) (VectorField.mlieBracket (𝓡 n) Y Z x)) t := by
  dsimp only
  let c := extChartAt (𝓡 n) x
  let q := fun y (u v : Qc (𝓡 n) y) =>
    -2 * (F.connection t).e4 y u v
  let d := fun (V W : (y : M) → Qc (𝓡 n) y)
      (a : Qa ℝ (Fin n)) =>
    fderiv ℝ (fun z => q (c.symm z) (V (c.symm z)) (W (c.symm z)))
      (c x) a
  have hcx : c x ∈ c.target := mem_extChartAt_target x
  have dbg : c.symm (c x) = x := c.left_inv (mem_extChartAt_source x)
  have fiX : interior J ∈ 𝓝 t := isOpen_interior.mem_nhds ht
  have hc (z : Qa ℝ (Fin n)) (hz : z ∈ c.target) :
      Qt 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) ∞ c.symm z :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).contMDiffAt
      (extChartAt_target_mem_nhds' hz)
  have lC (s : ℝ) (hs : s ∈ interior J)
      (A B : (y : M) → Qc (𝓡 n) y)
      (hA : Qg (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U)
      (hB : Qg (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) U)
      (a : Qa ℝ (Fin n)) :
      fderiv ℝ (fun z => (F.metric s).inner (c.symm z)
        (A (c.symm z)) (B (c.symm z))) (c x) a =
        mvfderiv (𝓡 n) (fun y => (F.metric s).inner y (A y) (B y)) x a := by
    have hpair := contMDiffOn_family_metric_pair F.smooth A B hA hB
    have aT8 := hpair.mono
      (show interior J ×ˢ U ⊆ J ×ˢ U from fun _ hp =>
        ⟨interior_subset hp.1, hp.2⟩)
    have hp := (aT8 (s, x) ⟨hs, hx⟩).contMDiffAt
      ((isOpen_interior.prod hU).mem_nhds ⟨hs, hx⟩)
    let f : M → ℝ := fun y => (F.metric s).inner y (A y) (B y)
    have hf : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x := by
      have hh := hp.comp x
        (contMDiffAt_const.prodMk contMDiffAt_id)
      simpa only [Function.comp_def, f] using hh
    have b5z : mfderiv 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n)
        c.symm (c x) = ContinuousLinearMap.id ℝ
          (Qc (𝓡 n) (c x)) := by
      simpa only [(𝓡 n).range_eq_univ, mfderivWithin_univ] using
        (mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x))
    have hdf : fderiv ℝ (fun z => f (c.symm z)) (c x) =
        mvfderiv (𝓡 n) f x := by
      rw [← mfderiv_eq_fderiv]
      change mvfderiv 𝓘(ℝ, Qa ℝ (Fin n))
        (f ∘ c.symm) (c x) = _
      have hf' : Qi (𝓡 n) 𝓘(ℝ, ℝ) f (c.symm (c x)) := by
        simpa [dbg] using hf.mdifferentiableAt (by simp)
      rw [mvfderiv_comp (c x) hf'
        ((hc (c x) hcx).mdifferentiableAt (by simp)), b5z]
      change mvfderiv (𝓡 n) f (c.symm (c x)) = mvfderiv (𝓡 n) f x
      rw [dbg]
    have hdf' := congrArg (fun L => L a) hdf
    change (fderiv ℝ (fun z => (F.metric s).inner (c.symm z)
      (A (c.symm z)) (B (c.symm z))) (c x)) a =
      (mvfderiv (𝓡 n) (fun y => (F.metric s).inner y (A y) (B y)) x) a
    exact hdf'
  have hterm (B C : (y : M) → Qc (𝓡 n) y)
      (hB : Qg (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) U)
      (hC : Qg (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% C) U)
      (a : Qa ℝ (Fin n)) :
      Qs (fun s => mvfderiv (𝓡 n)
        (fun y => (F.metric s).inner y (B y) (C y)) x a)
        (d B C a) t := by
    have hg := vSI F ht hU B C hB
      hC x hcx (by rw [dbg]; exact hx) a
    have heq : (fun s => fderiv ℝ (fun z => (F.metric s).inner
        (c.symm z) (B (c.symm z)) (C (c.symm z))) (c x) a) =ᶠ[𝓝 t]
        (fun s => mvfderiv (𝓡 n) (fun y => (F.metric s).inner y (B y) (C y)) x a) := by
      filter_upwards [fiX] with s hs
      exact lC s hs B C hB hC a
    change Qs (fun s => fderiv ℝ (fun z => (F.metric s).inner
      (c.symm z) (B (c.symm z)) (C (c.symm z))) (c x) a)
      _ t at hg
    have hg' := hg.congr_of_eventuallyEq heq.symm
    simpa [d, q, c] using hg'
  have hYZ := hterm Y Z hY hZ (X x)
  have hZX := hterm Z X hZ hX (Y x)
  have hXY := hterm X Y hX hY (Z x)
  have hbr (u v : Qc (𝓡 n) x) :
      Qs (fun s => (F.metric s).inner x
        u v) (q x u v) t := by
    have he := (F.equation t (interior_subset ht) x
      u v).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)
    simpa [q] using he
  have fDx := hbr (VectorField.mlieBracket (𝓡 n) X Y x) (Z x)
  have fDy := hbr (Y x) (VectorField.mlieBracket (𝓡 n) X Z x)
  have fDz := hbr (X x) (VectorField.mlieBracket (𝓡 n) Y Z x)
  have hsum := (((((hYZ.add hZX).sub hXY).add fDx).sub fDy).sub fDz)
  have euG :
      (fun s => 2 * (F.metric s).inner x
        ((F.connection s).connection Y x (X x)) (Z x)) =ᶠ[𝓝 t]
      (fun s =>
        mvfderiv (𝓡 n) (fun y => (F.metric s).inner y (Y y) (Z y)) x (X x) +
        mvfderiv (𝓡 n) (fun y => (F.metric s).inner y (Z y) (X y)) x (Y x) -
        mvfderiv (𝓡 n) (fun y => (F.metric s).inner y (X y) (Y y)) x (Z x) +
        (F.metric s).inner x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x) -
        (F.metric s).inner x (Y x) (VectorField.mlieBracket (𝓡 n) X Z x) -
        (F.metric s).inner x (X x) (VectorField.mlieBracket (𝓡 n) Y Z x)) := by
    filter_upwards [fiX] with s hs
    have hk := (F.connection s).eRv X Y Z
      ((hX.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hY.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hZ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    simpa only [Function.comp_def] using hk
  apply hsum.congr_of_eventuallyEq euG
end PoincareMT.bY.Local
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.acL
variable {E : Type*} [Qo E] [Jk ℝ E] [Je E]
theorem f0i {a b : ℝ} (u η : ℝ → E)
    (hu : Qf u (Icc a b)) (hη : Qf η (Icc a b))
    {K : Set E} (huK : u '' Icc a b ⊆ interior K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : ℝ, |ε| < δ →
      MapsTo (fun s ↦ u s + ε • η s) (Icc a b) K := by
  obtain ⟨r, hr, aby⟩ := (isCompact_Icc.image_of_continuousOn hu).exists_cthickening_subset_open
    isOpen_interior huK
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hη
  let C := max D 0
  have hC : 0 ≤ C := le_max_right _ _
  have hCp : 0 < C + 1 := by positivity
  let δ := min 1 (r / (C + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hr hCp)
  have hδr : δ * (C + 1) ≤ r := (le_div_iff₀ hCp).mp (min_le_right _ _)
  refine ⟨δ, hδ, min_le_left _ _, ?_⟩
  intro ε hε s hs
  have cel : ‖η s‖ ≤ C := (hD s hs).trans (le_max_left _ _)
  have hnorm : ‖ε • η s‖ < r := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul_of_nonneg_left cel (abs_nonneg ε)
    have hmul' := mul_le_mul_of_nonneg_right hε.le hC
    nlinarith
  apply interior_subset (aby ?_)
  apply Metric.mem_cthickening_of_dist_le _ (u s) _ _ (mem_image_of_mem u hs)
  simpa only [dist_eq_norm, add_sub_cancel_left] using hnorm.le
theorem yYc {a b : ℝ} (hab : a ≤ b)
    (u : ℝ → E) (w : axc E a b)
    (hw : ∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, w r)
    (η ν : ℝ → E) (hη : Qf η (Icc a b))
    (hd : ∀ s ∈ Ioo a b, Qs η (ν s) s)
    (hν : MemLp ν 2 (volume.restrict (Icc a b))) (ε : ℝ) :
    ∃ v : axc E a b,
      (v : ℝ → E) =ᵐ[volume.restrict (Icc a b)] (fun s ↦ w s + ε • ν s) ∧
      ∀ s ∈ Icc a b, u s + ε • η s = u a + ε • η a + ∫ r in a..s, v r := by
  have hLp : MemLp (fun s ↦ w s + ε • ν s) 2 (volume.restrict (Icc a b)) :=
    (Lp.memLp w).add (hν.const_smul ε)
  let v := hLp.toLp (fun s ↦ w s + ε • ν s)
  refine ⟨v, hLp.coeFn_toLp, ?_⟩
  intro s hs
  have hsub : uIcc a s ⊆ uIcc a b := by
    rw [uIcc_of_le hs.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right hs.2
  have mjl : Ja w volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((Lp.memLp w).integrable (by norm_num))
  have cib := mjl.mono_set hsub
  have iEO : Ja ν volume a s := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    exact IntegrableOn.mono_set (hν.integrable (by norm_num)) (Icc_subset_Icc_right hs.2)
  have heq : (∫ r in a..s, v r) = ∫ r in a..s, w r + ε • ν r := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hs.1]
    exact ae_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) le_rfl) hLp.coeFn_toLp
  have avp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hη.mono (Icc_subset_Icc_right hs.2))
    (fun r hr ↦ hd r ⟨hr.1, hr.2.trans_le hs.2⟩) iEO
  have hεν : Ja (fun r ↦ ε • ν r) volume a s := iEO.smul ε
  rw [heq, intervalIntegral.integral_add cib hεν,
    intervalIntegral.integral_smul, avp, hw s hs, smul_sub]
  abel
universe uM
variable {n : ℕ} {M : Type uM} [MetricSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem iBj {a b : ℝ} (x : M)
    (γ : ℝ → M) (hγ : Qf γ (Icc a b))
    (hsrc : MapsTo γ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (η : ℝ → Qa ℝ (Fin n)) (hη : Qf η (Icc a b)) :
    ∃ K : Set (Qa ℝ (Fin n)), Qh K ∧
      K ⊆ (extChartAt (𝓡 n) x).target ∧
      (extChartAt (𝓡 n) x ∘ γ) '' Icc a b ⊆ interior K ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : ℝ, |ε| < δ →
        MapsTo (fun s ↦ extChartAt (𝓡 n) x (γ s) + ε • η s) (Icc a b) K := by
  let e := extChartAt (𝓡 n) x
  have aG9 : MapsTo γ (Icc a b) e.source := by
    simpa only [e, extChartAt_source] using hsrc
  have hu : Qf (e ∘ γ) (Icc a b) :=
    (continuousOn_extChartAt (I := 𝓡 n) x).comp hγ aG9
  have htarget : (e ∘ γ) '' Icc a b ⊆ e.target := by
    rintro _ ⟨s, hs, rfl⟩
    exact e.map_source (aG9 hs)
  obtain ⟨K, hK, huK, hKt⟩ := exists_compact_between
    (isCompact_Icc.image_of_continuousOn hu) (isOpen_extChartAt_target (I := 𝓡 n) x) htarget
  obtain ⟨δ, hδ, hδ1, hδK⟩ := f0i (e ∘ γ) η hu hη huK
  exact ⟨K, hK, hKt, huK, δ, hδ, hδ1, hδK⟩
theorem iBk {a b : ℝ} (hab : a ≤ b)
    (x : M) (γ : ℝ → M) (hγ : Qf γ (Icc a b))
    (hsrc : MapsTo γ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (w : axc (Qa ℝ (Fin n)) a b)
    (hw : ∀ s ∈ Icc a b, extChartAt (𝓡 n) x (γ s) =
      extChartAt (𝓡 n) x (γ a) + ∫ r in a..s, w r)
    (η ν : ℝ → Qa ℝ (Fin n))
    (hη : Qf η (Icc a b)) (hd : ∀ s ∈ Ioo a b, Qs η (ν s) s)
    (hν : MemLp ν 2 (volume.restrict (Icc a b)))
    (hηa : η a = 0) (hηb : η b = 0) (ε : ℝ)
    (htarget : MapsTo (fun s ↦ extChartAt (𝓡 n) x (γ s) + ε • η s) (Icc a b)
      (extChartAt (𝓡 n) x).target) :
    ∃ (ξ : ℝ → M) (v : axc (Qa ℝ (Fin n)) a b),
      Qf ξ (Icc a b) ∧ ξ a = γ a ∧ ξ b = γ b ∧
      MapsTo ξ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source ∧
      (∀ s, ξ s = (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x (γ s) + ε • η s)) ∧
      ((v : ℝ → Qa ℝ (Fin n)) =ᵐ[volume.restrict (Icc a b)]
        (fun s ↦ w s + ε • ν s)) ∧
      (∀ s ∈ Icc a b, extChartAt (𝓡 n) x (ξ s) =
        extChartAt (𝓡 n) x (γ s) + ε • η s) ∧
      ∀ s ∈ Icc a b, extChartAt (𝓡 n) x (ξ s) =
        extChartAt (𝓡 n) x (ξ a) + ∫ r in a..s, v r := by
  let e := extChartAt (𝓡 n) x
  let u : ℝ → Qa ℝ (Fin n) := e ∘ γ
  have aG9 : MapsTo γ (Icc a b) e.source := by
    simpa only [e, extChartAt_source] using hsrc
  have hu : Qf u (Icc a b) :=
    (continuousOn_extChartAt (I := 𝓡 n) x).comp hγ aG9
  obtain ⟨v, hv, anz⟩ := yYc hab u w hw η ν hη hd hν ε
  let ξ : ℝ → M := fun s ↦ e.symm (u s + ε • η s)
  have hξ : Qf ξ (Icc a b) :=
    (continuousOn_extChartAt_symm (I := 𝓡 n) x).comp (hu.add (hη.const_smul ε)) htarget
  have hξa : ξ a = γ a := by
    simp only [ξ, hηa, smul_zero, add_zero]
    exact e.left_inv (aG9 ⟨le_rfl, hab⟩)
  have hξb : ξ b = γ b := by
    simp only [ξ, hηb, smul_zero, add_zero]
    exact e.left_inv (aG9 ⟨hab, le_rfl⟩)
  have bQm : MapsTo ξ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source := by
    intro s hs
    simpa only [ξ, u, Function.comp_apply, e, extChartAt_source] using e.map_target (htarget hs)
  have jU (s : ℝ) (hs : s ∈ Icc a b) : e (ξ s) = u s + ε • η s :=
    e.right_inv (htarget hs)
  refine ⟨ξ, v, hξ, hξa, hξb, bQm, fun _ ↦ rfl, hv, jU, ?_⟩
  intro s hs
  change e (ξ s) = e (ξ a) + _
  rw [jU s hs, jU a ⟨le_rfl, hab⟩]
  exact anz s hs
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [MetricSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem gKV {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {α β : ℝ → M} {s : ℝ} (h : α =ᶠ[𝓝 s] β) :
    axb F T α s = axb F T β s := by
  have hd := h.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n)
  simp only [axb, jV, hd, h.eq_of_nhds]
  congr 2
  exact congrArg (fun x : M ↦ (F.metric (T - s ^ 2)).inner x
    ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) β s) 1)
    ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) β s) 1)) h.eq_of_nhds
variable [Qw M]
theorem jZJ {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ)
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (htime : ∀ s ∈ Icc (t 0) (t (Fin.last m)), T - s ^ 2 ∈ J)
    (γ : ℝ → M) (β : Fin m → ℝ → M)
    (hβ : ∀ i, Qf (β i) (Icc (t i.castSucc) (t i.succ)))
    (hβa : ∀ i, β i (t i.castSucc) = γ (t i.castSucc))
    (hβb : ∀ i, β i (t i.succ) = γ (t i.succ))
    (x : Fin m → M)
    (hsrc : ∀ i, MapsTo (β i) (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin n)) (x i)).source)
    (w : ∀ i : Fin m, axc (Qa ℝ (Fin n)) (t i.castSucc) (t i.succ))
    (anz : ∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
      extChartAt (𝓡 n) (x i) (β i s) = extChartAt (𝓡 n) (x i) (β i (t i.castSucc)) +
        ∫ r in t i.castSucc..s, w i r) :
    ∃ α : ℕ → ℝ → M,
      (∀ k, Qr (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (α k) ∧
        α k (t 0) = γ (t 0) ∧ α k (t (Fin.last m)) = γ (t (Fin.last m)) ∧
        Ja (axb F T (α k)) volume (t 0) (t (Fin.last m))) ∧
      (∀ i, Jg α (β i) atTop (Icc (t i.castSucc) (t i.succ))) ∧
      Tendsto (fun k ↦ ∫ s in t 0..t (Fin.last m), axb F T (α k) s)
        atTop (𝓝 (∑ i, ((∫ s in t i.castSucc..t i.succ,
          a4H F T (x i) (s, β i s) (w i s) (w i s)) +
          ∫ s in t i.castSucc..t i.succ,
            2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (β i s)))) := by
  classical
  have acW (i : Fin m) : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have hsub (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc (t 0) (t (Fin.last m)) :=
    Icc_subset_Icc (ht (Fin.zero_le _)) (ht (Fin.le_last _))
  choose f d a6q K hK hKs hγK hf hlim a6o using fun i : Fin m ↦
    f0f (acW i) (x i) (β i) (hβ i) (hsrc i) (w i) (anz i)
  choose α hα aiE hleft hright f0g gKn using fun k : ℕ ↦
    mje m t ht γ (fun i ↦ f i k)
      (fun i ↦ (hf i k).1)
      (fun i s hs ↦ ((hf i k).2.2.2.2.2.1 s hs).trans (hβa i))
      (fun i s hs ↦ ((hf i k).2.2.2.2.2.2.1 s hs).trans (hβb i))
      (fun i ↦ (hf i k).2.2.2.1.trans (Eventually.of_forall (fun _ ↦ hβa i)))
      (fun i ↦ (hf i k).2.2.2.2.1.trans (Eventually.of_forall (fun _ ↦ hβb i)))
  have aI4 (i : Fin m) (s : ℝ) (hs : s ∈ Icc (t i.castSucc) (t i.succ)) :
      T - s ^ 2 ∈ J := htime s (hsub i hs)
  have hfk (i : Fin m) (k : ℕ) : MapsTo (f i k) (Icc (t i.castSucc) (t i.succ)) (K i) :=
    (hf i k).2.2.2.2.2.2.2.1
  let v : ∀ i : Fin m, ℕ → axc (Qa ℝ (Fin n)) (t i.castSucc) (t i.succ) :=
    fun i k ↦ (a6q i k).toLp (d i k)
  have hv (i : Fin m) (k : ℕ) :
      (v i k : ℝ → Qa ℝ (Fin n)) =ᵐ[volume.restrict (Icc (t i.castSucc) (t i.succ))]
        deriv ((extChartAt (𝓡 n) (x i)) ∘ f i k) := by
    apply (a6q i k).coeFn_toLp.trans
    exact Eventually.of_forall (fun s ↦ ((hf i k).2.2.2.2.2.2.2.2 s).deriv.symm)
  have iEK (i : Fin m) (k : ℕ) :
      Ja (axb F T (f i k)) volume (t i.castSucc) (t i.succ) :=
    gKU F jo T (acW i) (x i) (f i k)
      (hf i k).1.continuous.continuousOn ((hf i k).1.of_le (by simp)).contMDiffOn
      (fun s hs ↦ hKs i (hfk i k hs)) (aI4 i) (v i k) (hv i k)
  have hdensity (i : Fin m) (k : ℕ) :
      EqOn (axb F T (α k)) (axb F T (f i k))
        (Ioo (t i.castSucc) (t i.succ)) := by
    intro s hs
    apply gKV
    exact eventually_of_mem (isOpen_Ioo.mem_nhds hs)
      (fun r hr ↦ aiE k i (Ioo_subset_Icc_self hr))
  have iEL (i : Fin m) (k : ℕ) :
      Ja (axb F T (α k)) volume (t i.castSucc) (t i.succ) := by
    apply (iEK i k).congr_uIoo
    intro s hs
    rw [uIoo_of_le (acW i)] at hs
    exact (hdensity i k hs).symm
  have hint (k : ℕ) :
      Ja (axb F T (α k)) volume (t 0) (t (Fin.last m)) :=
    (dd7 t _ (fun i ↦ iEL i k)).1
  have afT (i : Fin m) (k : ℕ) :
      ((∫ s in t i.castSucc..t i.succ,
        a4H F T (x i) (s, f i k s) (v i k s) (v i k s)) +
        ∫ s in t i.castSucc..t i.succ,
          2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (f i k s)) =
        ∫ s in t i.castSucc..t i.succ, axb F T (α k) s := by
    rw [eWB F jo T (acW i) (x i) (f i k)
      (hf i k).1.continuous.continuousOn ((hf i k).1.of_le (by simp)).contMDiffOn
      (fun s hs ↦ hKs i (hfk i k hs)) (aI4 i) (iEK i k) (v i k) (hv i k)]
    exact intervalIntegral.integral_congr_Ioo_of_le (acW i)
      (fun s hs ↦ (hdensity i k hs).symm)
  refine ⟨α, fun k ↦ ⟨hα k, hleft k _ le_rfl, hright k _ le_rfl, hint k⟩, ?_, ?_⟩
  · intro i
    exact (hlim i).congr (Eventually.of_forall (fun k s hs ↦ (aiE k i hs).symm))
  · have hlocal (i : Fin m) := mjd F jo T (acW i) (x i)
      (hK i) (hKs i) (aI4 i) (f i) (β i) (fun k ↦ (hf i k).1.continuous.continuousOn)
      (hβ i) (hfk i) (hγK i) (hlim i) (v i) (w i) (a6o i)
    have hsum := tendsto_finsetSum Finset.univ (fun i _ ↦ hlocal i)
    have mjf (k : ℕ) := (dd7 t _ (fun i ↦ iEL i k)).2
    simpa only [afT, mjf] using hsum
theorem yX4 {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (jo : kD.{u}) (hT : T ∈ J)
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (hτ₁ : 0 ≤ τ₁) (aj4 : τ₁ < τ₂) (hτ₂ : τ₂ ≤ iE)
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hta : t 0 = Real.sqrt τ₁) (htb : t (Fin.last m) = Real.sqrt τ₂)
    (γ : ℝ → M) (β : Fin m → ℝ → M)
    (hβ : ∀ i, Qf (β i) (Icc (t i.castSucc) (t i.succ)))
    (hβa : ∀ i, β i (t i.castSucc) = γ (t i.castSucc))
    (hβb : ∀ i, β i (t i.succ) = γ (t i.succ))
    (x : Fin m → M)
    (hsrc : ∀ i, MapsTo (β i) (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin n)) (x i)).source)
    (w : ∀ i : Fin m, axc (Qa ℝ (Fin n)) (t i.castSucc) (t i.succ))
    (anz : ∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
      extChartAt (𝓡 n) (x i) (β i s) = extChartAt (𝓡 n) (x i) (β i (t i.castSucc)) +
        ∫ r in t i.castSucc..s, w i r) :
    sInf (cvE F T τ₁ τ₂ (γ (t 0)) (γ (t (Fin.last m)))) ≤
      ∑ i, ((∫ s in t i.castSucc..t i.succ,
        a4H F T (x i) (s, β i s) (w i s) (w i s)) +
        ∫ s in t i.castSucc..t i.succ,
          2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (β i s)) := by
  have htime (τ : ℝ) (hτ : τ ∈ Icc τ₁ τ₂) : T - τ ∈ J :=
    ko (gL7 hτ₁ hτ₂ hτ)
  have miQ (s : ℝ) (hs : s ∈ Icc (t 0) (t (Fin.last m))) : T - s ^ 2 ∈ J := by
    rw [hta, htb] at hs
    have hsn : 0 ≤ s := (Real.sqrt_nonneg τ₁).trans hs.1
    apply htime
    constructor
    · simpa only [Real.sq_sqrt hτ₁] using
        (sq_le_sq₀ (Real.sqrt_nonneg τ₁) hsn).mpr hs.1
    · simpa only [Real.sq_sqrt (hτ₁.trans aj4.le)] using
        (sq_le_sq₀ hsn (Real.sqrt_nonneg τ₂)).mpr hs.2
  obtain ⟨α, hα, _, hlim⟩ := jZJ F jo T t ht miQ
    γ β hβ hβa hβb x hsrc w anz
  have hcont (k : ℕ) : Qf (α k) (Icc (Real.sqrt τ₁) (Real.sqrt τ₂)) :=
    (hα k).1.continuous.continuousOn
  have hreg (k : ℕ) : Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 (α k)
      (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) := ((hα k).1.of_le (by simp)).contMDiffOn
  have hint (k : ℕ) : Ja (axb F T (α k)) volume
      (Real.sqrt τ₁) (Real.sqrt τ₂) := by
    simpa only [hta, htb] using (hα k).2.2.2
  let p : ℕ → adA F T τ₁ τ₂ := fun k ↦
    dFj F T τ₁ τ₂ hτ₁ aj4 hT htime (α k) (hcont k) (hreg k) (hint k)
  have hpa (k : ℕ) : (p k).curve τ₁ = γ (t 0) := by
    change α k (Real.sqrt τ₁) = _
    rw [← hta]
    exact (hα k).2.1
  have hpb (k : ℕ) : (p k).curve τ₂ = γ (t (Fin.last m)) := by
    change α k (Real.sqrt τ₂) = _
    rw [← htb]
    exact (hα k).2.2.1
  have foZ (k : ℕ) : ag4 F T τ₁ τ₂ (p k).curve =
      ∫ s in t 0..t (Fin.last m), axb F T (α k) s := by
    rw [fnH]
    simp only [chR, hta, htb]
  apply ge_of_tendsto hlim
  apply Eventually.of_forall
  intro k
  have h := csInf_le (miR jo acn hτ₂
    (γ (t 0)) (γ (t (Fin.last m))))
    (show ag4 F T τ₁ τ₂ (p k).curve ∈
      cvE F T τ₁ τ₂ (γ (t 0)) (γ (t (Fin.last m))) from
      ⟨p k, hpa k, hpb k, rfl⟩)
  simpa only [foZ] using h
end PoincareMT.acL
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 320000 in
theorem y3w (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {y : Qa ℝ (Fin n)}
    (hB : Qq ℝ 1 (axQ g f) y)
    (hD : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f y))
    (C : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (hC : ∀ v, mfderiv (𝓡 n) (𝓡 n) f y (C v) = apY g (f y) v)
    (w : Qa ℝ (Fin n)) :
    fderiv ℝ (asc g f) y w = asc g f y *
      ((∑ i : Fin n, fderiv ℝ (axQ g f) y w
        (C (EuclideanSpace.basisFun (Fin n) ℝ i))
        (C (EuclideanSpace.basisFun (Fin n) ℝ i))) / 2) := by
  let β := fun i : Fin n ↦ C (EuclideanSpace.basisFun (Fin n) ℝ i)
  let A := fun s : ℝ ↦
    (fun i j : Fin n ↦ axQ g f (y + s • w) (β i) (β j))
  let Q : Matrix (Fin n) (Fin n) ℝ := fun i j ↦
    fderiv ℝ (axQ g f) y w (β i) (β j)
  let J := fun s : ℝ ↦ asc g f (y + s • w)
  have w8 : Qs (fun s : ℝ ↦ y + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have hBD := (hB.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
    0 w8 (by simp)
  have hA : Qs A Q 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [Function.comp_def, map_zero, add_zero, zero_add] using
      (hBD.clm_apply (hasDerivAt_const 0 (β i))).clm_apply (hasDerivAt_const 0 (β j))
  have hAt : A 0 = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    dsimp only [A]
    rw [zero_smul, add_zero]
    change g.inner (f y)
      (mfderiv (𝓡 n) (𝓡 n) f y (C (EuclideanSpace.basisFun (Fin n) ℝ i)))
      (mfderiv (𝓡 n) (𝓡 n) f y (C (EuclideanSpace.basisFun (Fin n) ℝ j))) = _
    rw [hC, hC, gLl, Matrix.one_apply]
  have jg : (fun s ↦ C.toLinearMap.normDet * J s) =ᶠ[𝓝 0]
      (fun s ↦ Real.sqrt (Matrix.det (A s))) := by
    apply Eventually.of_forall
    intro s
    convert (gLm g f (y + s • w) C.toLinearMap).symm using 1
    · exact mul_comm _ _
    · rfl
  have hJ := gAt
    (iCT C).ne' jg hA hAt
  have adD := ((qen g hB hD).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 w8 (by simp)
  have heq := adD.unique hJ
  simpa only [J, zero_smul, add_zero, Matrix.trace, Matrix.diag, Q, β] using heq
end PoincareMT.abG
end
section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T3Space M] [Qv M] [Jc M]
theorem jGf (g : RiemannianMetric n M)
    (e : Qz (Qa ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) 1 e.symm e.target)
    (hρ : Qf (asc g e) e.source) {f : M → ℝ}
    (hf : AEStronglyMeasurable f ((m7 g).restrict e.target)) :
    IntegrableOn f e.target (m7 g) ↔
      IntegrableOn (fun y ↦ asc g e y * f (e y)) e.source volume := by
  have hmap := j2K g e he hei
  have hm := e.continuousOn.aemeasurable (μ := volume.withDensity
    (fun y ↦ ENNReal.ofReal (asc g e y))) e.open_source.measurableSet
  have hf' := hf
  rw [← hmap] at hf'
  change Integrable f _ ↔ _
  rw [← hmap, integrable_map_measure hf' hm, restrict_withDensity e.open_source.measurableSet]
  rw [integrable_withDensity_iff_integrable_smul₀'
    (hρ.aemeasurable e.open_source.measurableSet).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (d9h g e _),
    smul_eq_mul, IntegrableOn]
theorem jGg (g : RiemannianMetric n M)
    (e : Qz (Qa ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) 1 e.symm e.target)
    (hρ : Qf (asc g e) e.source) {f : M → ℝ}
    (hf : AEStronglyMeasurable f ((m7 g).restrict e.target)) :
    (∫ q in e.target, f q ∂m7 g) =
      ∫ y in e.source, asc g e y * f (e y) := by
  have hmap := j2K g e he hei
  have hm := e.continuousOn.aemeasurable (μ := volume.withDensity
    (fun y ↦ ENNReal.ofReal (asc g e y))) e.open_source.measurableSet
  rw [← hmap] at hf ⊢
  rw [integral_map hm hf, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (hρ.aemeasurable e.open_source.measurableSet).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))
    (fun y ↦ f (e y)) e.open_source.measurableSet]
  simp only [ENNReal.toReal_ofReal (d9h g e _), smul_eq_mul]
end PoincareMT.abG
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T3Space M] [Qv M] [Jc M]
theorem qd7 (g : RiemannianMetric n M)
    (e : Qz (Qa ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) 1 e.symm e.target)
    (hρ : Qf (asc g e) e.source)
    {P : M → Prop} (hP : ∀ᵐ q ∂m7 g, P q) :
    ∀ᵐ y ∂volume, y ∈ e.source → P (e y) := by
  let d := fun y ↦ ENNReal.ofReal (asc g e y)
  let ν := (volume.withDensity d).restrict e.source
  have hm : AEMeasurable e ν := e.continuousOn.aemeasurable e.open_source.measurableSet
  have hmap : ∀ᵐ q ∂ν.map e, P q := by
    rw [show ν.map e = (m7 g).restrict e.target from
      j2K g e he hei]
    exact ae_restrict_of_ae hP
  have hw : ∀ᵐ y ∂(volume.restrict e.source).withDensity d, P (e y) := by
    have h := ae_of_ae_map hm hmap
    simpa only [ν, restrict_withDensity e.open_source.measurableSet] using h
  have hd : AEMeasurable d (volume.restrict e.source) :=
    (hρ.aemeasurable e.open_source.measurableSet).ennreal_ofReal
  have heD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn one_ne_zero, hei.mdifferentiableOn one_ne_zero⟩
  have akF : ∀ᵐ y ∂volume.restrict e.source, d y ≠ 0 := by
    filter_upwards [ae_restrict_mem e.open_source.measurableSet] with y hy
    exact (ENNReal.ofReal_pos.mpr
      (evZ g (heD.mfderiv_bijective hy).injective)).ne'
  exact (ae_restrict_iff' e.open_source.measurableSet).mp
    (hw.filter_mono (withDensity_absolutelyContinuous' hd akF).ae_le)
end PoincareMT.abG
end
section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem iE5 {f : M → ℝ} (q₀ : M)
    {y : Qa ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡 n) q₀).target)
    (hf : Qt (𝓡 n) (𝓘(ℝ, ℝ)) 2 f ((extChartAt (𝓡 n) q₀).symm y)) :
    Qq ℝ 2 (f ∘ (extChartAt (𝓡 n) q₀).symm) y := by
  have hc : Qt (𝓡 n) (𝓡 n) 2 (extChartAt (𝓡 n) q₀).symm y :=
    (contMDiffOn_extChartAt_symm q₀).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q₀).mem_nhds hy)
  exact (hf.comp y hc).contDiffAt
set_option backward.isDefEq.respectTransparency false in
theorem qdp (g : RiemannianMetric n M) {f : M → ℝ} (q₀ : M)
    {y : Qa ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡 n) q₀).target)
    (hf : Qi (𝓡 n) (𝓘(ℝ, ℝ)) f ((extChartAt (𝓡 n) q₀).symm y))
    (w : Qc (𝓡 n) ((extChartAt (𝓡 n) q₀).symm y)) :
    let e := extChartAt (𝓡 n) q₀
    let a := (axQ g e.symm y).inverse (fderiv ℝ (f ∘ e.symm) y)
    g.inner (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y a) w =
      mvfderiv (𝓡 n) f (e.symm y) w := by
  let e := extChartAt (𝓡 n) q₀
  have hc : Qi (𝓡 n) (𝓡 n) e.symm y :=
    ((contMDiffOn_extChartAt_symm q₀).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q₀).mem_nhds hy)).mdifferentiableAt
        (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have hi := f1O (axQ g e.symm y)
    (fun _ hv ↦ gMu g q₀ hy hv)
  obtain ⟨L, hL⟩ := gMt q₀ hy
  have hLv : mfderiv (𝓡 n) (𝓡 n) e.symm y (L.symm w) = w := by
    rw [← hL]
    exact L.apply_symm_apply w
  have hdv : fderiv ℝ (f ∘ e.symm) y (L.symm w) =
      mvfderiv (𝓡 n) f (e.symm y) w := by
    have hd := mfderiv_comp_apply y hf hc (L.symm w)
    rw [mfderiv_eq_fderiv, hLv] at hd
    exact hd
  have h := congrArg (fun d : Qa ℝ (Fin n) →L[ℝ] ℝ ↦ d (L.symm w))
    (hi.self_apply_inverse (fderiv ℝ (f ∘ e.symm) y))
  change g.inner (e.symm y)
    (mfderiv (𝓡 n) (𝓡 n) e.symm y
      ((axQ g e.symm y).inverse (fderiv ℝ (f ∘ e.symm) y)))
    (mfderiv (𝓡 n) (𝓡 n) e.symm y (L.symm w)) = _ at h
  rw [hLv] at h
  exact h.trans hdv
set_option backward.isDefEq.respectTransparency false in
theorem y1u (g : RiemannianMetric n M) (D : aO g)
    {f : M → ℝ} (q₀ : M) {y : Qa ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) q₀).target)
    (hf : Qt (𝓡 n) (𝓘(ℝ, ℝ)) 2 f ((extChartAt (𝓡 n) q₀).symm y))
    (v : Qa ℝ (Fin n)) :
    let e := extChartAt (𝓡 n) q₀
    let B := axQ g e.symm
    let a := fun z ↦ (B z).inverse (fderiv ℝ (f ∘ e.symm) z)
    D.k8 f (e.symm y)
        (mfderiv (𝓡 n) (𝓡 n) e.symm y v)
        (mfderiv (𝓡 n) (𝓡 n) e.symm y v) =
      B y (fderiv ℝ a y v) v + fderiv ℝ B y (a y) v v / 2 := by
  let e := extChartAt (𝓡 n) q₀
  let B := axQ g e.symm
  let a := fun z ↦ (B z).inverse (fderiv ℝ (f ∘ e.symm) z)
  let X := FiberBundle.extend (Qa ℝ (Fin n))
    (E := Qc (𝓡 n)) (x := q₀) v
  have hq : e.symm y ∈ (chartAt (Qa ℝ (Fin n)) q₀).source := by
    simpa only [e, extChartAt_source] using e.map_target hy
  have hB : Qq ℝ 1 B y :=
    ((euD g q₀).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q₀).mem_nhds hy)).of_le (by simp)
  have hi := f1O (B y)
    (fun _ hv ↦ gMu g q₀ hy hv)
  have hd := qdt hB (iE5 q₀ hy hf) hi v v
  have hs := y1a g (hB.differentiableAt one_ne_zero) v (a y) v
  have hh := qdo g D q₀ hq hf v
  have hk := qdl g D q₀ v (a y) hq
  have aaL (w : Qa ℝ (Fin n)) :
      FiberBundle.extend (Qa ℝ (Fin n))
          (E := Qc (𝓡 n)) (x := q₀) w (e.symm y) =
        mfderiv (𝓡 n) (𝓡 n) e.symm y w := by
    rw [f1N q₀ w hq, e.right_inv hy]
  dsimp only at hk hh
  rw [e.right_inv hy] at hh
  rw [← j2B g q₀ hy v v (a y),
    ← j2B g q₀ hy (a y) v v, aaL (a y)] at hk
  rw [g.symm, qdp g q₀ hy (hf.mdifferentiableAt two_ne_zero)] at hk
  rw [aaL v] at hh
  change B y (fderiv ℝ a y v) v + fderiv ℝ B y v (a y) v = _ at hd
  change fderiv ℝ B y v (a y) v = fderiv ℝ B y v v (a y) at hs
  rw [aaL v] at hk
  dsimp only
  change D.k8 f (e.symm y)
    (mfderiv (𝓡 n) (𝓡 n) e.symm y v) (mfderiv (𝓡 n) (𝓡 n) e.symm y v) =
      B y (fderiv ℝ a y v) v + fderiv ℝ B y (a y) v v / 2
  linarith
end PoincareMT.abG
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qw M] [T3Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem y3C
    (hL : an6 F T iE) (G : alj F T iE p)
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {b : ℝ} (hb : 0 < b) (hbmax : b < iE) (L : ℝ) :
    ∃ C : Set M, Qh C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ b → ∀ q : M,
      aat F T p q τ ≤ L → q ∈ C := by
  classical
  obtain ⟨R, hR, hscalar⟩ := iq9 F acn
  obtain ⟨Q, hQ, d7⟩ := y1B
    (hb.trans hbmax) ko acn
  let K : ℝ := 2 * Q * (2 * Real.sqrt b * max L 0 + (2 * R / 3) * b * Real.sqrt b)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let A := {w : Qc (𝓡 n) p × ℝ |
    0 < w.2 ∧ w.2 ≤ b ∧
      G.toapa.action w.1 w.2 ≤ 2 * Real.sqrt w.2 * L}
  have zQ (i : A) :
      (∫ s in 0..Real.sqrt i.val.2, eek G i.val.1 s) ≤ K := by
    have ht := i.property.1
    have htb := i.property.2.1
    have htmax := htb.trans_lt hbmax
    have yT : Real.sqrt i.val.2 ≤ Real.sqrt b := Real.sqrt_le_sqrt htb
    have ha : G.toapa.action i.val.1 i.val.2 ≤
        2 * Real.sqrt b * max L 0 := by
      calc
        _ ≤ 2 * Real.sqrt i.val.2 * L := i.property.2.2
        _ ≤ 2 * Real.sqrt i.val.2 * max L 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left yT (by norm_num)) (le_max_right _ _)
    have bn1 : (2 * R / 3) * i.val.2 * Real.sqrt i.val.2 ≤
        (2 * R / 3) * b * Real.sqrt b := by
      apply mul_le_mul
        (mul_le_mul_of_nonneg_left htb (by positivity)) yT (Real.sqrt_nonneg _)
      positivity
    apply (y3E G i.val.1 ht htmax hQ ?_ ?_).trans
      (mul_le_mul_of_nonneg_left (add_le_add ha bn1) (by positivity))
    · intro r hr q
      exact (abs_le.mp (hscalar (T - r)
        ⟨by linarith [hr.2], by linarith [hr.1]⟩ q)).1
    · intro r hr q v
      exact d7 r ⟨hr.1, hr.2.trans htmax.le⟩ q v
  obtain ⟨C, hC, j6⟩ := y3F G
    (acn.1 T ⟨by linarith [hb.trans hbmax], le_rfl⟩)
    (fun i : A ↦ i.val.1) (fun i : A ↦ i.val.2) hb hbmax
    (fun i ↦ i.property.1) (fun i ↦ i.property.2.1) hK zQ
  refine ⟨C, hC, ?_⟩
  intro τ hτ hτb q hq
  obtain ⟨Z, erH, _, hval⟩ := f1K hL G q τ hτ (hτb.trans_lt hbmax)
  have afT : G.toapa.action Z τ ≤ 2 * Real.sqrt τ * L := by
    rw [hval] at hq
    simpa only [mul_comm L] using
      (div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hτ))).mp hq
  have bvD := j6 (⟨(Z, τ), hτ, hτb, afT⟩ : A)
  simpa only [erH] using bvD
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qw M] [T3Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem y3y
    (hL : an6 F T iE) (G : alj F T iE p)
    (akk : aKl F T iE)
    (acn : azg F (Icc (T - iE) T))
    (hcont : Qf (fun s : ℝ ↦ sInf (range (fun q ↦ aat F T p q s)))
      (Ioo 0 iE))
    (cka : ∀ s ∈ Ioo 0 iE, ∃ q : M,
      aat F T p q s = sInf (range (fun y ↦ aat F T p y s)))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < iE) :
    b * sInf (range (fun q ↦ aat F T p q b)) -
        a * sInf (range (fun q ↦ aat F T p q a)) ≤
      (n : ℝ) / 2 * (b - a) := by
  let m := fun s : ℝ ↦ sInf (range (fun q ↦ aat F T p q s))
  have mK : ∀ x ∈ Icc a b, x * m x ≤ a * m a + (n : ℝ) / 2 * (x - a) := by
    apply image_le_of_liminf_slope_right_le_deriv_boundary
      (continuousOn_id.mul (hcont.mono (fun s hs ↦ ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩)))
      (B' := fun _ ↦ (n : ℝ) / 2)
    · simp [m]
    · fun_prop
    · intro x _
      simpa only [mul_one, id_eq] using
        ((((hasDerivAt_id x).sub_const a).const_mul ((n : ℝ) / 2)).const_add
          (a * m a)).hasDerivWithinAt
    · intro x hx r hr
      have hxI : x ∈ Ioo 0 iE := ⟨ha.trans_le hx.1, hx.2.trans hb⟩
      let ε : ℝ := (r - (n : ℝ) / 2) / (2 * x)
      have hε : 0 < ε := div_pos (sub_pos.mpr hr) (mul_pos (by norm_num) hxI.1)
      obtain ⟨q, hq⟩ := cka x hxI
      obtain ⟨B, hres⟩ := akk.mjH p q x hxI.1 hxI.2 ε hε
      have hmin : IsLocalMin (fun y ↦ B.representative (y, x)) q := by
        have iJ := (continuous_id.prodMk continuous_const).continuousAt
          (B.a5x.mem_nhds B.aCc)
        change ∀ᶠ y in 𝓝 q, B.representative (q, x) ≤ B.representative (y, x)
        filter_upwards [iJ] with y hy
        rw [B.touches, hq]
        exact (csInf_le (j2G hL G acn hxI.1 hxI.2)
          (mem_range_self y)).trans (B.dominates (y, x) hy)
      have ab7 := laplacian_nonneg_of_isLocalMin (F.metric (T - x)) (F.connection (T - x))
        (B.dSj.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)) hmin
      obtain ⟨d, hd⟩ := B.fUl_derivative
      have hS : Qs (fun s : ℝ ↦ s * B.representative (q, s))
          (B.representative (q, x) + x * d) x := by
        simpa only [Pi.mul_def, id_eq, one_mul] using! (hasDerivAt_id x).mul hd
      have heq : x * B.representative (q, x) = x * m x := by rw [B.touches, hq]
      have j4 : ∀ᶠ s in 𝓝 x, s * m s ≤ s * B.representative (q, s) := by
        have iJ := (continuous_const.prodMk continuous_id).continuousAt
          (B.a5x.mem_nhds B.aCc)
        filter_upwards [iJ, isOpen_Ioo.mem_nhds hxI] with s hs dbJ
        apply mul_le_mul_of_nonneg_left _ dbJ.1.le
        exact (csInf_le (j2G hL G acn dbJ.1 dbJ.2)
          (mem_range_self q)).trans (B.dominates (q, s) hs)
      have hderiv : B.representative (q, x) + x * d < r := by
        change deriv (fun s ↦ B.representative (q, s)) x +
          (F.connection (T - x)).laplacian (fun y ↦ B.representative (y, x)) q -
            ((n : ℝ) / 2 - B.representative (q, x)) / x ≤ ε at hres
        rw [hd.deriv] at hres
        have hmul := mul_le_mul_of_nonneg_left hres hxI.1.le
        have hcancel : x * (((n : ℝ) / 2 - B.representative (q, x)) / x) =
            (n : ℝ) / 2 - B.representative (q, x) := by field_simp [hxI.1.ne']
        rw [mul_sub, mul_add, hcancel] at hmul
        have hεx : x * ε = (r - (n : ℝ) / 2) / 2 := by
          dsimp only [ε]
          field_simp [hxI.1.ne']
        rw [hεx] at hmul
        nlinarith only [hmul, mul_nonneg hxI.1.le ab7, hr]
      exact iCZ hS heq j4 hderiv
  exact sub_le_iff_le_add.mpr
    (by simpa only [add_comm] using mK b ⟨hab, le_rfl⟩)
theorem y3z
    (hL : an6 F T iE) (G : alj F T iE p)
    (akk : aKl F T iE)
    (hmax : 0 < iE) (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (hcont : Qf (fun s : ℝ ↦ sInf (range (fun q ↦ aat F T p q s)))
      (Ioo 0 iE))
    (cka : ∀ s ∈ Ioo 0 iE, ∃ q : M,
      aat F T p q s = sInf (range (fun y ↦ aat F T p y s)))
    {b : ℝ} (hb : 0 < b) (hbmax : b < iE) :
    ∃ q : M, (∀ y : M, aat F T p q b ≤ aat F T p y b) ∧
      aat F T p q b ≤ (n : ℝ) / 2 := by
  let m := fun s : ℝ ↦ sInf (range (fun q ↦ aat F T p q s))
  have hzero := y3A hL G hmax hT ko acn
  have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun a : ℝ ↦ a * m a + (n : ℝ) / 2 * (b - a))
      (𝓝[>] (0 : ℝ)) (𝓝 ((n : ℝ) / 2 * b)) := by
    simpa only [zero_mul, sub_zero, zero_add, id_eq, m] using
      (hid.mul hzero).add ((tendsto_const_nhds.sub hid).const_mul ((n : ℝ) / 2))
  have hbound : b * m b ≤ (n : ℝ) / 2 * b := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hb] with a ha
    have h := y3y hL G akk acn hcont cka
      ha.1 ha.2.le hbmax
    dsimp only [m]
    linarith only [h]
  obtain ⟨q, hq⟩ := cka b ⟨hb, hbmax⟩
  refine ⟨q, ?_, ?_⟩
  · intro y
    rw [hq]
    exact csInf_le (j2G hL G acn hb hbmax) (mem_range_self y)
  · rw [hq]
    change m b ≤ (n : ℝ) / 2
    nlinarith only [hbound, hb]
end PoincareMT.abG
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qw M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem y0H
    (hL : an6 F T iE) (ko : Icc (T - iE) T ⊆ J)
    (G : alj F T iE p) {q : M} {τ : ℝ}
    (hτ : 0 < τ) (hmax : τ < iE)
    (hd : Qi (𝓡 n) (𝓘(ℝ, ℝ)) (fun x ↦ aat F T p x τ) q)
    (hc : q ∉ (fun Z ↦ G.gamma Z τ) ''
      {Z | ¬ Function.Bijective (G.toapa.aGm Z τ)}) :
    (q, τ) ∈ G.cBb := by
  obtain ⟨Z, j6, hmin, _⟩ := f1K hL G q τ hτ hmax
  have aqb (W : Qc (𝓡 n) p) (hW : G.gamma W τ = q) :
      Function.Bijective (G.toapa.aGm W τ) := by
    by_contra hbad
    exact hc ⟨W, hbad, hW⟩
  have hcZ := aqb Z j6
  have hl : Qi (𝓡 n) (𝓘(ℝ, ℝ))
      (fun x ↦ aat F T p x τ) (G.gamma Z τ) := j6.symm ▸ hd
  have huniq : G.toapa.dCG Z τ := by
    refine ⟨hτ, hmax, hmin, ?_⟩
    intro path hstart ax8 abf
    obtain ⟨W, hW, _⟩ := G.fQP τ hτ hmax path hstart abf
    have iE3 : G.gamma W τ = G.gamma Z τ :=
      (hW ⟨hτ.le, le_rfl⟩).symm.trans ax8
    have f1L : EqOn path.curve (G.path W τ hτ hmax).curve (Icc 0 τ) := by
      simpa only [G.aFA] using hW
    have dPQ := eQ0 abf f1L
    have acM := y0I hL ko G Z W hτ hmax
      hmin dPQ iE3.symm hl hcZ (aqb W (iE3.trans j6))
    exact fun s hs ↦ (hW hs).trans (acM hs).symm
  have hsource : (Z, τ) ∈ G.aJi.source := by
    rw [G.cuh]
    exact ⟨huniq, hcZ⟩
  have himage := G.aJi.map_source hsource
  rw [G.cgM, j6] at himage
  exact himage
variable [T3Space M] [Qv M] [Jc M]
theorem jGh
    (hL : an6 F T iE)
    (akk : aKl F T iE)
    (ko : Icc (T - iE) T ⊆ J) (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    m7 (F.metric (T - τ)) {q | (q, τ) ∉ G.cBb} = 0 := by
  have hnd := y0E
    hL akk ko p hτ hmax
  have hcv := y0y hL G hτ hmax
  apply measure_mono_null (t :=
    {q | ¬ Qi (𝓡 n) (𝓘(ℝ, ℝ)) (fun x ↦ aat F T p x τ) q} ∪
      (fun Z ↦ G.gamma Z τ) ''
        {Z | ¬ Function.Bijective (G.toapa.aGm Z τ)})
    ?_ (measure_union_null hnd hcv)
  intro q hq
  by_contra hbad
  have hd : Qi (𝓡 n) (𝓘(ℝ, ℝ)) (fun x ↦ aat F T p x τ) q := by
    by_contra y0J
    exact hbad (Or.inl y0J)
  have hc : q ∉ (fun Z ↦ G.gamma Z τ) ''
      {Z | ¬ Function.Bijective (G.toapa.aGm Z τ)} :=
    fun h8r ↦ hbad (Or.inr h8r)
  exact hq (y0H hL ko G hτ hmax hd hc)
end PoincareMT.abG
end
section
universe u
namespace PoincareMT
theorem aRq.l7i
    {F : kW.{u}} {T : ℝ} (A : aRq F T) :
    Nonempty (F.slice A.start).carrier := by
  obtain ⟨t, ht, x, hx⟩ := A.ip2 0 A.start A.start_lt
  exact ⟨x⟩
theorem aGo.b2v
    {F : kW.{u}} {T : ℝ} (I : aGo F T)
    (t : ℝ) (ht : t ∈ F.vO) : Nonempty (F.slice t).carrier := by
  classical
  have htT : t < T := (I.azJ ▸ ht).2
  rcases le_total I.akS.start t with hst | hts
  · obtain ⟨x⟩ := I.akS.l7i
    exact ⟨I.akS.identify ⟨t, hst, htT⟩ x⟩
  · by_contra hempty
    let : IsEmpty (F.slice t).carrier := not_nonempty_iff.mp hempty
    let := F.bMs t I.akS.start ht I.akS.ea6 hts
      (inferInstance : IsEmpty (F.slice t).carrier)
    obtain ⟨x⟩ := I.akS.l7i
    exact isEmptyElim x
end PoincareMT
end
