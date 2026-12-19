/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The DifferentialGeometry contributors.
Released under Apache 2.0 license. -/
import Mathlib.Topology.Sets.Compacts
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Piecewise
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import PoincareCore.Part085
import PoincareCore.Part086
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => HasCompactSupport
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => ContMDiffOn
local notation:max "Qj" => ContDiff
local notation:max "Qk" => ContDiffOn
local notation:max "Ql" => IsCompact
local notation:max "Qm" => HasDerivAt
local notation:max "Qn" => ContDiffAt
local notation:max "Qo" => Continuous
local notation:max "Qp" => NormedSpace
local notation:max "Qq" => IntervalIntegrable
local notation:max "Qr" => MDifferentiableAt
local notation:max "Qs" => ContMDiffAt
local notation:max "Qt" => TendstoUniformlyOn
local notation:max "Qu" => MeasurableSpace
local notation:max "Qv" => ContMDiff
local notation:max "Qw" => BorelSpace
local notation:max "Qx" => ContinuousMap
local notation:max "Qy" => ConnectedSpace
local notation:max "Qz" => HasDerivWithinAt
local notation:max "Ja" => OpenPartialHomeomorph
local notation:max "Jb" => CompleteSpace
local notation:max "Jc" => ContinuousAt
local notation:max "Jd" => AddCircle
local notation:max "Je" => DifferentiableAt
local notation:max "Jf" => LocallyCompactSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {X Y Z : Type u} [Qc X] [Qc Y] [Qc Z]
theorem aeSi [T2Space Y] [T2Space Z]
    (f : C(X, Y)) (g : C(Y, Z))
    (hf : _root_.Topology.IsOpenEmbedding f) (hg : _root_.Topology.IsOpenEmbedding g)
    (K : Compacts X) (q : Nat)
    (himage : g '' (f '' (K : Set X)) ⊆ (g.comp f) '' (K : Set X)) :
    arR himage q ≫
        (a45 (g.comp f) (hg.comp hf) K q).hom =
      (a45 g hg (K.map f f.continuous) q).hom ≫
        (a45 f hf K q).hom := by
  change homologyMap (ao1 (aP0 himage)) q ≫
      homologyMap (ao1
        (aFZ (g.comp f) (hg.injective.comp hf.injective) K)) q =
    homologyMap (ao1 (aFZ g hg.injective (f '' (K :
      Set X)))) q ≫
      homologyMap (ao1 (aFZ f hf.injective K)) q
  rw [← homologyMap_comp, ← homologyMap_comp, ← buJ,
    ← buJ, nJC f g hf.injective hg.injective
      K himage]
theorem aeSg
    [T2Space Y] [T2Space Z] (f : C(X, Y)) (g : C(Y, Z))
    (hf : _root_.Topology.IsOpenEmbedding f) (hg : _root_.Topology.IsOpenEmbedding g)
    {S : Compacts X} {A P : Compacts Y}
    (hSP : S.map f f.continuous ≤ P) (hAP : A ≤ P) (q : Nat)
    (c : aRE ((g.comp f) '' (S : Set X)) q)
    (a : aRE (A : Set Y) q)
    (h : arR
        (show (g.comp f) '' (S : Set X) ⊆ g '' (P : Set Y) from by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨f x, hSP ⟨x, hx, rfl⟩, rfl⟩) q c =
      arR (image_mono hAP) q
        ((a45 g hg A q).inv a)) :
    (aJr S q ≫
        aMP f hf q)
        ((a45 (g.comp f) (hg.comp hf) S q).hom c) =
      aJr A q a := by
  let T := S.map f f.continuous
  let ef := a45 f hf S q
  let eg := a45 g hg T q
  let ec := a45 (g.comp f) (hg.comp hf) S q
  have hCG : (g.comp f) '' (S : Set X) ⊆ g '' (T : Set Y) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
  have hGC : g '' (T : Set Y) ⊆ (g.comp f) '' (S : Set X) := by
    rintro _ ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  let d := arR hCG q c
  have hdc : arR hGC q d = c := by
    change (arR hCG q ≫
      arR hGC q) c = c
    rw [c6T]
    have he : arR (hCG.trans hGC) q =
        𝟙 (aRE ((g.comp f) '' (S : Set X)) q) :=
      jcY _ q
    rw [he]
    rfl
  have hec : ec.hom c = ef.hom (eg.hom d) := by
    have he := congrArg (fun k => k d)
      (aeSi f g hf hg S q hGC)
    change ec.hom (arR hGC q d) =
      ef.hom (eg.hom d) at he
    rwa [hdc] at he
  have hmap :
      (aJr S q ≫
          aMP f hf q) (ec.hom c) =
        aJr T q (eg.hom d) := by
    rw [hec]
    exact congrArg (fun k => k (eg.hom d))
      (g5h f hf S q)
  have hd : arR (image_mono hSP) q d =
      arR (image_mono hAP) q
        ((a45 g hg A q).inv a) := by
    change (arR hCG q ≫
      arR (image_mono hSP) q) c = _
    rw [c6T]
    exact h
  have alR := aeSe
    g hg hSP hAP q d ((a45 g hg A q).inv a) hd
  have ha : (a45 g hg A q).hom
      ((a45 g hg A q).inv a) = a := by
    change ((a45 g hg A q).inv ≫
      (a45 g hg A q).hom) a = a
    rw [Iso.inv_hom_id]
    rfl
  rw [ha] at alR
  exact hmap.trans alR
end Poincare.Topology
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {I W : Type u} [Qc I] [Qc W]
theorem aeRJ [T2Space W]
    (f : C(I, W)) (hf : _root_.Topology.IsOpenEmbedding f)
    (R : Compacts W) (hR : (R : Set W) ⊆ Set.range f) (q : Nat)
    (c : aRE (R : Set W) q) :
    ∃ (S : Compacts I) (d : aRE (S : Set I) q),
      (aJr S q ≫
          aMP f hf q) d =
        (aJr R q) c := by
  let S : Compacts I :=
    ⟨f ⁻¹' (R : Set W), hf.isEmbedding.isCompact_preimage' R.isCompact hR⟩
  have hSR : S.map f f.continuous = R := by
    apply Compacts.ext
    exact image_preimage_eq_of_subset hR
  let e := a45 f hf S q
  let c' : aRE ((S.map f f.continuous : Compacts W) : Set W) q :=
    hSR.symm ▸ c
  let d : aRE (S : Set I) q := e.hom c'
  refine ⟨S, d, ?_⟩
  have hc := kEG f hf S q
  have he := congrArg (fun g => g d) hc
  change (aJr S q ≫
      aMP f hf q) d = _ at he
  rw [he]
  change (aJr (S.map f f.continuous) q) (e.inv d) = _
  have hcd : e.inv d = c' := by
    change (e.hom ≫ e.inv) c' = c'
    rw [e.hom_inv_id]
    rfl
  rw [hcd]
  have transport (R T : Compacts W) (h : T = R)
      (c : aRE (R : Set W) q) :
      (aJr T q) (h.symm ▸ c) =
        (aJr R q) c := by
    subst T
    rfl
  exact transport R (S.map f f.continuous) hSR c
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory HomologicalComplex
open scoped BigOperators
universe u
namespace Poincare.Topology
variable {X : Type u} [Qc X]
def g5A (X : Type u) [Qc X] :
    (zY X).X 0 ⟶ akY :=
  ((zY X).iCyclesIso 0 0 (by simp) (by simp)).inv ≫
    (zY X).homologyπ 0 ≫ bjZ X
theorem aeT6
    (s : C(anC 0, X)) (a : ULift.{u} Int) :
    g5A X (ako s a) = a := by
  let C := zY X
  let e := C.iCyclesIso 0 0 (by simp) (by simp)
  have hs : s = ContinuousMap.const (anC 0) (s default) := by
    ext t
    exact congrArg s (Subsingleton.elim t default)
  have hl : ako s ≫ e.inv =
      C.liftCycles (ako s) 0 (by simp) (by simp) := by
    apply (cancel_mono (C.iCycles 0)).mp
    rw [Category.assoc, iCyclesIso_inv_hom_id, Category.comp_id, liftCycles_i]
  have he : ako s ≫ g5A X = 𝟙 _ := by
    change ako s ≫ e.inv ≫ C.homologyπ 0 ≫ _ = _
    rw [← Category.assoc (ako s), hl, hs]
    exact fBP (s default)
  exact congrArg (fun f => f a) he
theorem aeT7
    (z : LinearMap.ker ((zY X).sc' 1 0 0).g.hom) :
    bjZ X
      (aHe (zY X) 1 0 0 (by simp) (by simp) z) =
        g5A X z.val := by
  rw [jdp]
  have he : (zY X).cyclesMk z.val 0 (by simp) z.property =
      ((zY X).iCyclesIso 0 0 (by simp) (by simp)).inv z.val := by
    apply (ModuleCat.mono_iff_injective ((zY X).iCycles 0)).mp inferInstance
    exact ((zY X).i_cyclesMk z.val 0 (by simp) z.property).trans
      (congrArg (fun f => f z.val)
        ((zY X).iCyclesIso 0 0 (by simp) (by simp)).inv_hom_id).symm
  rw [he]
  rfl
theorem aeT8 (c : (zY X).X 3)
    (phi : (aWQ X).X 3) :
    g5A X (aMR 0 3 c phi) =
      (show (zY X).X 3 ⟶ akY from phi) c := by
  classical
  have cW : cFT 0 3 = ContinuousMap.id (anC 3) := by
    apply ContinuousMap.ext
    intro t
    exact stdSimplex.map_id_apply t
  rw [cFP 3 c]
  simp only [map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  let a := aCU X 3 c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  have hg : ako s a =
      a.down • ako s (ULift.up 1) := by
    conv_lhs => rw [ha, map_zsmul]
  change g5A X (aMR 0 3 (ako s a) phi) =
    (show (zY X).X 3 ⟶ akY from phi) (ako s a)
  rw [hg, cqD, map_zsmul, map_zsmul, gkk,
    map_zsmul, aeT6, cW, ContinuousMap.comp_id]
  congr 1
  apply ULift.ext
  simp
theorem aeT9 (A : Set X)
    (c : (ahz A).X 3) (phi : (azc A).X 3) :
    g5A X (aDe A 0 3 c phi) =
      (show (ahz A).X 3 ⟶ akY from phi) c := by
  obtain ⟨b, rfl⟩ := cdX (ahU A) 3 c
  rw [cd2, aeT8]
  rfl
theorem aeUa
    (C : ChainComplex (ModuleCat.{u} Int) Nat)
    (z : LinearMap.ker (C.sc' 4 3 2).g.hom)
    (phi : LinearMap.ker ((bbE C).sc' 2 3 4).g.hom) :
    e78 C 3
      (aHe C 4 3 2 (by simp) (by simp) z)
      (aHe (bbE C) 2 3 4 (by simp) (by simp) phi) =
        (show C.X 3 ⟶ akY from phi.val) z.val := by
  rw [jdp, jdp,
    skL]
  have hz := C.i_cyclesMk z.val 2 (by simp) z.property
  have hp := (bbE C).i_cyclesMk phi.val 4 (by simp) phi.property
  exact congrArg₂ (fun (f : C.X 3 ⟶ akY) (c : C.X 3) => f c) hp hz
theorem aeT1 (A : Set X)
    (z : a2o A 3) (phi : emh A 3) :
    bjZ X (cxQ A z phi) =
      e78 (ahz A) 3 z phi := by
  obtain ⟨zc, rfl⟩ := cNP
    (ahz A) 4 3 2 (by simp) (by simp) z
  obtain ⟨pc, rfl⟩ := cNP
    (azc A) 2 3 4 (by simp) (by simp) phi
  rw [aeUa]
  change bjZ X
    (cxQ A
      (((ahz A).homologyIsoSc' 4 3 2 (by simp) (by simp)).inv
        (a8x _ zc))
      (((azc A).homologyIsoSc' 2 3 4 (by simp) (by simp)).inv
        (a8x _ pc))) = _
  rw [g5x]
  change bjZ X
    (aHe (zY X) 1 0 0 (by simp) (by simp) _) = _
  rw [aeT7]
  exact aeT9 A zc.val pc.val
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex Set
universe u
namespace Poincare.Topology
variable {X : Type u} [Qc X]
def e8r (U K V L : Set X) (p q : Nat)
    (c : (zY X).X (p + q))
    (hc : c ∈ awu (cXT U K V L) (p + q))
    (phi : (atd K).X q)
    (psi : (atd L).X q) :
    (zY U ⊞ zY V).X p :=
  (biprod.inl : zY U ⟶ zY U ⊞ zY V).f p
      (bHu U K p q c
        (g5y U K V L (p + q) hc) phi) +
    (biprod.inr : zY V ⟶ zY U ⊞ zY V).f p
      (bHu V L p q c
        (g5z U K V L (p + q) hc) psi)
theorem nKG (U K V L : Set X) (p q : Nat)
    (c : (zY X).X (p + q))
    (hc : c ∈ awu (cXT U K V L) (p + q))
    (phi : (atd K).X q)
    (psi : (atd L).X q) :
    (biprod.fst : zY U ⊞ zY V ⟶ zY U).f p
      (e8r U K V L p q c hc phi psi) =
    bHu U K p q c
      (g5y U K V L (p + q) hc) phi := by
  simp only [e8r, map_add, ← ModuleCat.comp_apply,
    biprod_inl_fst_f, biprod_inr_fst_f, ModuleCat.id_apply]
  exact add_zero _
theorem nKH (U K V L : Set X) (p q : Nat)
    (c : (zY X).X (p + q))
    (hc : c ∈ awu (cXT U K V L) (p + q))
    (phi : (atd K).X q)
    (psi : (atd L).X q) :
    (biprod.snd : zY U ⊞ zY V ⟶ zY V).f p
      (e8r U K V L p q c hc phi psi) =
    bHu V L p q c
      (g5z U K V L (p + q) hc) psi := by
  simp only [e8r, map_add, ← ModuleCat.comp_apply,
    biprod_inl_snd_f, biprod_inr_snd_f, ModuleCat.id_apply]
  exact zero_add _
private theorem smF {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    (p r : Nat) (b : (C ⊞ D).X p) :
    (biprod.fst : C ⊞ D ⟶ C).f r ((C ⊞ D).d p r b) =
      C.d p r ((biprod.fst : C ⊞ D ⟶ C).f p b) :=
  (congrArg (fun f => f b) ((biprod.fst : C ⊞ D ⟶ C).comm p r)).symm
private theorem smG {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    (p r : Nat) (b : (C ⊞ D).X p) :
    (biprod.snd : C ⊞ D ⟶ D).f r ((C ⊞ D).d p r b) =
      D.d p r ((biprod.snd : C ⊞ D ⟶ D).f p b) :=
  (congrArg (fun f => f b) ((biprod.snd : C ⊞ D ⟶ D).comm p r)).symm
private theorem smH (U V : Set X) (p : Nat)
    (a : (zY ↥(U ∩ V)).X p) :
    (biprod.fst : zY U ⊞ zY V ⟶ zY U).f p
      ((bjL U V).f p a) =
      (aCF (inter_subset_left : U ∩ V ⊆ U)).f p a :=
  congrArg (fun f => f.f p a)
    (show bjL U V ≫ biprod.fst =
      aCF (inter_subset_left : U ∩ V ⊆ U) by
      simp [bjL])
private theorem smI (U V : Set X) (p : Nat)
    (a : (zY ↥(U ∩ V)).X p) :
    (biprod.snd : zY U ⊞ zY V ⟶ zY V).f p
      ((bjL U V).f p a) =
      -((aCF (inter_subset_right : U ∩ V ⊆ V)).f p a) :=
  congrArg (fun f => f.f p a)
    (show bjL U V ≫ biprod.snd =
      -aCF (inter_subset_right : U ∩ V ⊆ V) by
      simp [bjL])
theorem aeUh
    (U K V L : Set X) (c : (zY X).X 3)
    (hc : c ∈ awu (cXT U K V L) 3)
    (hdc : (zY X).d 3 2 c ∈
      LinearMap.range ((ahU (K ∪ L)ᶜ).f 2).hom)
    (phi : (atd K).X 1)
    (psi : (atd L).X 1)
    (gamma : (atd (K ∩ L)).X 2)
    (jw : (atd K).d 1 2 phi =
      (bN4 inter_subset_left).f 2 gamma)
    (aad : (atd L).d 1 2 psi =
      -((bN4 inter_subset_right).f 2 gamma)) :
    (bjL U V).f 1
        (bHu (U ∩ V) (K ∩ L) 1 2 c
          (dLR U K V L 3 hc) gamma) =
      (zY U ⊞ zY V).d 2 1
        (e8r U K V L 2 1 c hc phi psi) := by
  apply e70
  · have ake := kEU
      (U := U ∩ V) (V := U) (K := K ∩ L) (L := K)
      inter_subset_left inter_subset_left 1 2 c
      (dLR U K V L 3 hc)
      (g5y U K V L 3 hc) gamma
    have fq := sl4 U K c
      (g5y U K V L 3 hc)
      (gke
        (compl_subset_compl.mpr subset_union_left) 2 hdc) phi
    rw [smH, smF, nKG]
    rw [ake, fq, jw]
  · have ake := kEU
      (U := U ∩ V) (V := V) (K := K ∩ L) (L := L)
      inter_subset_right inter_subset_right 1 2 c
      (dLR U K V L 3 hc)
      (g5z U K V L 3 hc) gamma
    have fq := sl4 V L c
      (g5z U K V L 3 hc)
      (gke
        (compl_subset_compl.mpr subset_union_right) 2 hdc) psi
    rw [smI, smG, nKH]
    rw [ake, fq, aad]
    simp
theorem aeUj
    (U K V L : Set X) (c : (zY X).X 3)
    (hc : c ∈ awu (cXT U K V L) 3)
    (hdc : (zY X).d 3 2 c ∈
      LinearMap.range ((ahU (K ∪ L)ᶜ).f 2).hom)
    (phi : (atd K).X 2)
    (psi : (atd L).X 2)
    (gamma : (atd (K ∩ L)).X 3)
    (jw : (atd K).d 2 3 phi =
      (bN4 inter_subset_left).f 3 gamma)
    (aad : (atd L).d 2 3 psi =
      -((bN4 inter_subset_right).f 3 gamma)) :
    (bjL U V).f 0
        (-bHu (U ∩ V) (K ∩ L) 0 3 c
          (dLR U K V L 3 hc) gamma) =
      (zY U ⊞ zY V).d 1 0
        (e8r U K V L 1 2 c hc phi psi) := by
  apply e70
  · have ake := kEU
      (U := U ∩ V) (V := U) (K := K ∩ L) (L := K)
      inter_subset_left inter_subset_left 0 3 c
      (dLR U K V L 3 hc)
      (g5y U K V L 3 hc) gamma
    have fq := sl7 U K c
      (g5y U K V L 3 hc)
      (gke
        (compl_subset_compl.mpr subset_union_left) 2 hdc) phi
    rw [smH, smF, nKG]
    rw [map_neg, ake, fq, jw]
  · have ake := kEU
      (U := U ∩ V) (V := V) (K := K ∩ L) (L := L)
      inter_subset_right inter_subset_right 0 3 c
      (dLR U K V L 3 hc)
      (g5z U K V L 3 hc) gamma
    have fq := sl7 V L c
      (g5z U K V L 3 hc)
      (gke
        (compl_subset_compl.mpr subset_union_right) 2 hdc) psi
    rw [smI, smG, nKH]
    rw [map_neg, ake, fq, aad]
    simp
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u
namespace Poincare.Topology
variable {X : Type u} [Qc X]
theorem smh (U K : Set X) (n : Nat)
    (c : (zY X).X n)
    (hc : c ∈ awu (aPl U Kᶜ) n) :
    ∃ a : (ahz ((Subtype.val : U → X) ⁻¹' Kᶜ)).X n,
      (bpP K U).f n a = (agk Kᶜ).f n c := by
  rw [kEQ] at hc
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.mp hc
  refine ⟨(agk ((Subtype.val : U → X) ⁻¹' Kᶜ)).f n a, ?_⟩
  have ha := congrArg (fun f => f.f n a) (bRv Kᶜ U)
  have hb := congrArg (fun f => f.f n b) (cokernel.condition (ahU Kᶜ))
  change (agk Kᶜ).f n ((ahU Kᶜ).f n b) = 0 at hb
  rw [← hab, map_add, hb, add_zero]
  exact ha
theorem smi (U K : Set X) (n m : Nat)
    (a : (ahz ((Subtype.val : U → X) ⁻¹' Kᶜ)).X n)
    (c : (zY X).X n)
    (ha : (bpP K U).f n a = (agk Kᶜ).f n c)
    (hdc : (zY X).d n m c ∈
      LinearMap.range ((ahU Kᶜ).f m).hom) :
    (ahz ((Subtype.val : U → X) ⁻¹' Kᶜ)).d n m a = 0 := by
  apply fBO Kᶜ U m
  rw [map_zero]
  change (bpP K U).f m
    ((ahz ((Subtype.val : U → X) ⁻¹' Kᶜ)).d n m a) = 0
  have hinc := congrArg (fun f => f a) ((bpP K U).comm n m)
  have r8 := congrArg (fun f => f c) ((agk Kᶜ).comm n m)
  change (ahz Kᶜ).d n m ((bpP K U).f n a) =
    (bpP K U).f m
      ((ahz ((Subtype.val : U → X) ⁻¹' Kᶜ)).d n m a) at hinc
  rw [← hinc, ha]
  exact r8.trans ((cdW (ahU Kᶜ) m _).mpr hdc)
theorem smj (U K : Set X) (p q : Nat)
    (c : (zY X).X (p + q))
    (hc : c ∈ awu (aPl U Kᶜ) (p + q))
    (a : (ahz ((Subtype.val : U → X) ⁻¹' Kᶜ)).X (p + q))
    (ha : (bpP K U).f (p + q) a =
      (agk Kᶜ).f (p + q) c)
    (phi : (atd K).X q) :
    bHu U K p q c hc phi =
      aDe ((Subtype.val : U → X) ⁻¹' Kᶜ) p q a
        ((ao1 (bpP K U)).f q phi) := by
  let := cNN U
  apply (ModuleCat.mono_iff_injective ((ahU U).f p)).mp inferInstance
  rw [eGM]
  have hn := gkl
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
    (A := (Subtype.val : U → X) ⁻¹' Kᶜ) (B := Kᶜ) (fun _ hx => hx) p q a phi
  change (ahU U).f p
      (aDe ((Subtype.val : U → X) ⁻¹' Kᶜ) p q a
        ((ao1 (bpP K U)).f q phi)) =
    aDe Kᶜ p q ((bpP K U).f (p + q) a) phi at hn
  rw [ha, cd2] at hn
  exact hn.symm
theorem smk
    (U K : Set X) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (a : LinearMap.ker
      ((ahz ((Subtype.val : U → X) ⁻¹' Kᶜ)).sc' 4 3 2).g.hom)
    (z : LinearMap.ker ((ahz Kᶜ).sc' 4 3 2).g.hom)
    (ha : (bpP K U).f 3 a.val = z.val) :
    aHe (ahz ((Subtype.val : U → X) ⁻¹' Kᶜ))
        4 3 2 (by simp) (by simp) a =
      (c6W K U hK hU hKU 3).inv
        (aHe (ahz Kᶜ) 4 3 2 (by simp) (by simp) z) := by
  let e := c6W K U hK hU hKU 3
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  rw [Iso.inv_hom_id_apply]
  change homologyMap (bpP K U) 3 _ = _
  rw [b4b]
  congr 1
  exact Subtype.ext ha
theorem aeTZ
    (U K : Set X) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (c : (zY X).X 3)
    (hc : c ∈ awu (aPl U Kᶜ) 3)
    (hdc : (zY X).d 3 2 c ∈
      LinearMap.range ((ahU Kᶜ).f 2).hom)
    (z : LinearMap.ker ((ahz Kᶜ).sc' 4 3 2).g.hom)
    (hz : z.val = (agk Kᶜ).f 3 c)
    (phi : LinearMap.ker ((atd K).sc' 1 2 3).g.hom) :
    cqC ((Subtype.val : U → X) ⁻¹' Kᶜ)
        ((c6W K U hK hU hKU 3).inv
          (aHe (ahz Kᶜ) 4 3 2 (by simp) (by simp) z))
        (homologyMap (ao1 (bpP K U)) 2
          (aHe (atd K) 1 2 3
            (by simp) (by simp) phi)) =
      aHe (zY U) 2 1 0 (by simp) (by simp)
        ⟨bHu U K 1 2 c hc phi.val,
          sl6 U K c hc hdc phi.val phi.property⟩ := by
  obtain ⟨a, ha⟩ := smh U K 3 c hc
  let ac : LinearMap.ker
      ((ahz ((Subtype.val : U → X) ⁻¹' Kᶜ)).sc' 4 3 2).g.hom :=
    ⟨a, smi U K 3 2 a c ha hdc⟩
  rw [← smk U K hU hK hKU ac z (ha.trans hz.symm),
    b4b]
  simp only [aHe]
  rw [g5w]
  apply congrArg ((zY U).homologyIsoSc' 2 1 0 (by simp) (by simp)).inv
  apply congrArg (a8x ((zY U).sc' 2 1 0))
  apply Subtype.ext
  exact (smj U K 1 2 c hc a ha phi.val).symm
theorem aeT0
    (U K : Set X) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (c : (zY X).X 3)
    (hc : c ∈ awu (aPl U Kᶜ) 3)
    (hdc : (zY X).d 3 2 c ∈
      LinearMap.range ((ahU Kᶜ).f 2).hom)
    (z : LinearMap.ker ((ahz Kᶜ).sc' 4 3 2).g.hom)
    (hz : z.val = (agk Kᶜ).f 3 c)
    (phi : LinearMap.ker ((atd K).sc' 2 3 4).g.hom) :
    cxQ ((Subtype.val : U → X) ⁻¹' Kᶜ)
        ((c6W K U hK hU hKU 3).inv
          (aHe (ahz Kᶜ) 4 3 2 (by simp) (by simp) z))
        (homologyMap (ao1 (bpP K U)) 3
          (aHe (atd K) 2 3 4
            (by simp) (by simp) phi)) =
      aHe (zY U) 1 0 0 (by simp) (by simp)
        ⟨bHu U K 0 3 c hc phi.val, by
          change (zY U).d 0 0 _ = 0
          rw [(zY U).shape 0 0 (by simp)]
          rfl⟩ := by
  obtain ⟨a, ha⟩ := smh U K 3 c hc
  let ac : LinearMap.ker
      ((ahz ((Subtype.val : U → X) ⁻¹' Kᶜ)).sc' 4 3 2).g.hom :=
    ⟨a, smi U K 3 2 a c ha hdc⟩
  rw [← smk U K hU hK hKU ac z (ha.trans hz.symm),
    b4b]
  simp only [aHe]
  rw [g5x]
  apply congrArg ((zY U).homologyIsoSc' 1 0 0 (by simp) (by simp)).inv
  apply congrArg (a8x ((zY U).sc' 1 0 0))
  apply Subtype.ext
  exact (smj U K 0 3 c hc a ha phi.val).symm
end Poincare.Topology
end
end
section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits HomologicalComplex Metric Set TopologicalSpace
namespace Poincare.Topology
private theorem nJs (r : Real) (hr : 0 ≤ r) :
    CategoryTheory.Projective (aiG
      (closedBall (0 : Qa Real (Fin 3)) r) 3) := by
  let : Module.Free Int (aiG
      (closedBall (0 : Qa Real (Fin 3)) r) 3) :=
    Module.Free.of_equiv (aeQW 0 r hr).symm.toLinearEquiv
  infer_instance
theorem aeQV
    (r : Real) (hr : 0 ≤ r) (q : Nat) (hq : q ≠ 3) :
    IsZero (aRE
      (closedBall (0 : Qa Real (Fin 3)) r) q) := by
  let C := bpK (closedBall (0 : Qa Real (Fin 3)) r)
  let : CategoryTheory.Projective (C.homology 3) := nJs r hr
  let : ∀ n, CategoryTheory.Projective (C.X n) := g5f _
  exact aeQX 3 C
    (nJt r hr) q hq
def nJu
    (r : Real) (hr : 0 ≤ r) :
    aRE (closedBall (0 : Qa Real (Fin 3)) r) 3 ≃ₗ[Int]
      (aiG (closedBall (0 : Qa Real (Fin 3)) r) 3
        →ₗ[Int] ULift Int) := by
  let C := bpK (closedBall (0 : Qa Real (Fin 3)) r)
  let : CategoryTheory.Projective (C.homology 3) := nJs r hr
  let : ∀ n, CategoryTheory.Projective (C.X n) := g5f _
  exact skE C 3
    (nJt r hr)
theorem aeQY
    (r : Real) (hr : 0 ≤ r)
    (b : aRE (closedBall (0 : Qa Real (Fin 3)) r) 3)
    (a : aiG (closedBall (0 : Qa Real (Fin 3)) r) 3) :
    nJu r hr b a =
    e78
        (bpK (closedBall (0 : Qa Real (Fin 3)) r)) 3 a b := by
  let C := bpK (closedBall (0 : Qa Real (Fin 3)) r)
  let : CategoryTheory.Projective (C.homology 3) := nJs r hr
  let : ∀ n, CategoryTheory.Projective (C.X n) := g5f _
  exact aeQZ C 3
    (nJt r hr) b a
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex Set
universe u
namespace Poincare.Topology
variable {X : Type u} [Qc X]
abbrev dLK (U V : Set X) := U ∪ V
abbrev bKC (U V : Set X) : Set (dLK U V) :=
  (Subtype.val : dLK U V → X) ⁻¹' U
abbrev bKD (U V : Set X) : Set (dLK U V) :=
  (Subtype.val : dLK U V → X) ⁻¹' V
theorem djh (U V : Set X) (hU : IsOpen U) :
    IsOpen (bKC U V) :=
  hU.preimage continuous_subtype_val
theorem dji (U V : Set X) (hV : IsOpen V) :
    IsOpen (bKD U V) :=
  hV.preimage continuous_subtype_val
omit [Qc X] in
theorem eme (U V : Set X) :
    bKC U V ∪ bKD U V = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro x
  rcases x.property with hx | hx
  · exact Or.inl hx
  · exact Or.inr hx
abbrev djg (U V : Set X) : Set (dLK U V) :=
  bKC U V ∩ bKD U V
def e71 (U V : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  dgs (bKC U V) (bKD U V)
theorem d2b
    (U V : Set X) :
    (e71 U V).ShortExact :=
  dH5
    (bKC U V) (bKD U V)
def dwG
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    (bYM (aPl
      (bKC U V) (bKD U V))).homology n ≅
      ayQ (dLK U V) n :=
  e6M (bKC U V) (bKD U V)
    (djh U V hU) (dji U V hV)
    (eme U V) n
def g4K
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    ayQ (dLK U V) (n + 1) ⟶
      ayQ (djg U V) n :=
  cNk
    (bKC U V) (bKD U V)
    (djh U V hU) (dji U V hV)
    (eme U V) n
def e72 (U V : Set X) :
    bKC U V ≃ₜ U :=
  { toEquiv :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Or.inl x.2⟩, x.2⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    continuous_toFun :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
def e73 (U V : Set X) :
    bKD U V ≃ₜ V :=
  { toEquiv :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Or.inr x.2⟩, x.2⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    continuous_toFun :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
def cqA (U V : Set X) :
    djg U V ≃ₜ ↥(U ∩ V) :=
  { toEquiv :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Or.inl x.2.1⟩, x.2⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    continuous_toFun :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
def cdV (U V : Set X) (n : Nat) :
    ayQ ↥(U ∩ V) n ⟶ ayQ U n ⊞ ayQ V n :=
  biprod.lift
    (homologyMap (aCF (Set.inter_subset_left : U ∩ V ⊆ U)) n)
    (-homologyMap (aCF (Set.inter_subset_right : U ∩ V ⊆ V)) n)
def b39 (U V : Set X) (n : Nat) :
    ayQ U n ⊞ ayQ V n ⟶ ayQ ↥(U ∪ V) n :=
  biprod.desc
    (homologyMap (aCF (Set.subset_union_left : U ⊆ U ∪ V)) n)
    (homologyMap (aCF (Set.subset_union_right : V ⊆ U ∪ V)) n)
def dLL (U V : Set X) (n : Nat) :
    (zY (bKC U V) ⊞
      zY (bKD U V)).homology n ≅
        ayQ U n ⊞ ayQ V n where
  hom := biprod.lift
    (homologyMap biprod.fst n ≫
      (bRE (e72 U V) n).hom)
    (homologyMap biprod.snd n ≫
      (bRE (e73 U V) n).hom)
  inv := biprod.desc
    ((bRE (e72 U V) n).inv ≫
      homologyMap biprod.inl n)
    ((bRE (e73 U V) n).inv ≫
      homologyMap biprod.inr n)
  hom_inv_id := by
    rw [biprod.lift_desc]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add, biprod.total,
      homologyMap_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [Category.assoc, ← homologyMap_comp_assoc]
theorem g4M (U V : Set X) (n : Nat) :
    homologyMap (aCF
      (Set.inter_subset_left : djg U V ⊆
        bKC U V)) n ≫
      (bRE (e72 U V) n).hom =
    (bRE (cqA U V) n).hom ≫
      homologyMap (aCF (Set.inter_subset_left : U ∩ V ⊆ U)) n := by
  change homologyMap _ n ≫ homologyMap _ n = homologyMap _ n ≫ homologyMap _ n
  rw [← homologyMap_comp, ← homologyMap_comp]
  congr 1
  change aju.map _ ≫ aju.map _ =
    aju.map _ ≫ aju.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl
theorem g4O (U V : Set X) (n : Nat) :
    homologyMap (aCF
      (Set.inter_subset_right : djg U V ⊆
        bKD U V)) n ≫
      (bRE (e73 U V) n).hom =
    (bRE (cqA U V) n).hom ≫
      homologyMap (aCF (Set.inter_subset_right : U ∩ V ⊆ V)) n := by
  change homologyMap _ n ≫ homologyMap _ n = homologyMap _ n ≫ homologyMap _ n
  rw [← homologyMap_comp, ← homologyMap_comp]
  congr 1
  change aju.map _ ≫ aju.map _ =
    aju.map _ ≫ aju.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl
theorem g4N (U V : Set X) (n : Nat) :
    (bRE (e72 U V) n).hom ≫
      homologyMap (aCF (Set.subset_union_left : U ⊆ U ∪ V)) n =
    homologyMap (ahU (bKC U V)) n := by
  change homologyMap _ n ≫ homologyMap _ n = homologyMap _ n
  rw [← homologyMap_comp]
  congr 1
  change aju.map _ ≫ aju.map _ =
    aju.map _
  rw [← Functor.map_comp]
  rfl
theorem g4P (U V : Set X) (n : Nat) :
    (bRE (e73 U V) n).hom ≫
      homologyMap (aCF (Set.subset_union_right : V ⊆ U ∪ V)) n =
    homologyMap (ahU (bKD U V)) n := by
  change homologyMap _ n ≫ homologyMap _ n = homologyMap _ n
  rw [← homologyMap_comp]
  congr 1
  change aju.map _ ≫ aju.map _ =
    aju.map _
  rw [← Functor.map_comp]
  rfl
@[reassoc]
theorem fBN (U V : Set X) (n : Nat) :
    homologyMap (bjL
      (bKC U V) (bKD U V)) n ≫
      (dLL U V n).hom =
    (bRE (cqA U V) n).hom ≫
      cdV U V n := by
  apply biprod.hom_ext
  · simpa [dLL, cdV,
      Category.assoc, ← homologyMap_comp_assoc, bjL] using
      g4M U V n
  · simpa [dLL, cdV,
      Category.assoc, ← homologyMap_comp_assoc, bjL,
      homologyMap_neg, Preadditive.neg_comp, Preadditive.comp_neg] using
      congrArg Neg.neg (g4O U V n)
@[reassoc]
theorem eGx
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    (dLL U V n).hom ≫
      b39 U V n =
    homologyMap (bwN
      (bKC U V) (bKD U V)) n ≫
      (dwG U V hU hV n).hom := by
  change _ = homologyMap _ n ≫ homologyMap _ n
  rw [← homologyMap_comp, egw]
  change biprod.lift _ _ ≫ biprod.desc _ _ = _
  rw [biprod.lift_desc, Category.assoc, Category.assoc,
    g4N, g4P,
    ← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add]
  congr 1
  apply biprod.hom_ext' <;> simp [Preadditive.comp_add]
def cNL
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    ayQ (dLK U V) (n + 1) ⟶ ayQ ↥(U ∩ V) n :=
  g4K U V hU hV n ≫
    (bRE (cqA U V) n).hom
@[reassoc (attr := simp)]
theorem fBM
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    (dwG U V hU hV (n + 1)).hom ≫
      cNL U V hU hV n =
    (d2b U V).δ (n + 1) n rfl ≫
      (bRE (cqA U V) n).hom := by
  change (dwG U V hU hV (n + 1)).hom ≫
    ((dwG U V hU hV (n + 1)).inv ≫ _) ≫ _ = _
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun f => f ≫
      (bRE (cqA U V) n).hom)
      (Iso.hom_inv_id_assoc (dwG U V hU hV (n + 1)) _))
@[reassoc (attr := simp)]
theorem g4L
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    cdV U V n ≫
      b39 U V n = 0 := by
  apply (cancel_epi
    (bRE (cqA U V) n).hom).mp
  rw [← Category.assoc, ← fBN,
    Category.assoc, eGx U V hU hV, ← Category.assoc,
    ← homologyMap_comp, fBL, homologyMap_zero, zero_comp, comp_zero]
@[reassoc (attr := simp)]
theorem gjL
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    b39 U V (n + 1) ≫
      cNL U V hU hV n = 0 := by
  apply (cancel_epi (dLL U V (n + 1)).hom).mp
  rw [← Category.assoc, eGx U V hU hV,
    Category.assoc, fBM]
  erw [← Category.assoc]
  change (homologyMap (e71 U V).g (n + 1) ≫
    (d2b U V).δ (n + 1) n rfl) ≫ _ = _
  exact (congrArg (fun f => f ≫
    (bRE (cqA U V) n).hom)
    ((d2b U V).comp_δ (n + 1) n rfl)).trans
      (zero_comp.trans comp_zero.symm)
@[reassoc (attr := simp)]
theorem gjH
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    cNL U V hU hV n ≫
      cdV U V n = 0 := by
  apply (cancel_epi (dwG U V hU hV (n + 1)).hom).mp
  rw [← Category.assoc, fBM]
  erw [Category.assoc, ← fBN, ← Category.assoc]
  change ((d2b U V).δ (n + 1) n rfl ≫
    homologyMap (e71 U V).f n) ≫ _ = _
  exact (congrArg (fun f => f ≫ (dLL U V n).hom)
    ((d2b U V).δ_comp (n + 1) n rfl)).trans
      (zero_comp.trans comp_zero.symm)
def gjI
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    ShortComplex (ModuleCat.{u} Int) :=
  ShortComplex.mk (cdV U V n)
    (b39 U V n)
    (g4L U V hU hV n)
theorem gjJ
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    (gjI U V hU hV n).Exact := by
  let S := e71 U V
  let e : (ShortComplex.mk (homologyMap S.f n) (homologyMap S.g n)
      (by rw [← homologyMap_comp, S.zero, homologyMap_zero])) ≅
      gjI U V hU hV n :=
    ShortComplex.isoMk
      (bRE (cqA U V) n)
      (dLL U V n)
      (dwG U V hU hV n)
      (fBN U V n).symm
      (eGx U V hU hV n)
  exact ShortComplex.exact_of_iso e
    ((d2b U V).homology_exact₂ n)
theorem gjK
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    (ShortComplex.mk (b39 U V (n + 1))
      (cNL U V hU hV n)
      (gjL U V hU hV n)).Exact := by
  let hS := d2b U V
  let e := ShortComplex.isoMk
    (dLL U V (n + 1))
    (dwG U V hU hV (n + 1))
    (bRE (cqA U V) n)
    (S₁ := ShortComplex.mk _ _ (hS.comp_δ (n + 1) n rfl))
    (S₂ := ShortComplex.mk _ _ (gjL U V hU hV n))
    (eGx U V hU hV (n + 1))
    (fBM U V hU hV n)
  exact ShortComplex.exact_of_iso e (hS.homology_exact₃ (n + 1) n rfl)
end Poincare.Topology
end
end
section
noncomputable section
open Set TopologicalSpace
universe u
namespace Poincare.Topology
variable {X : Type u} [Qc X] [T2Space X] [RegularSpace X]
variable (hD : ∀ L : Set X, Ql L → aTK L 3)
  (omega : ∀ x : X, aiG ({x} : Set X) 3)
  (hlocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ b : aiG U 3,
      ∀ y : X, ∀ hy : y ∈ U,
        ahH (singleton_subset_iff.mpr hy) 3 b = omega y)
def aBO
    (hD : ∀ L : Set X, Ql L → aTK L 3)
    (omega : ∀ x : X, aiG ({x} : Set X) 3)
    (K : Compacts X)
    (hlocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ b : aiG U 3,
        ∀ y : X, ∀ hy : y ∈ U,
          ahH (singleton_subset_iff.mpr hy) 3 b = omega y) :
    aiG (K : Set X) 3 :=
  Classical.choose (eWu
    3 hD omega (K : Set X) (by exact K.isCompact) (fun x _ => hlocal x))
theorem g1J
    (hD : ∀ L : Set X, Ql L → aTK L 3)
    (omega : ∀ x : X, aiG ({x} : Set X) 3)
    (K : Compacts X)
    (hlocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ b : aiG U 3,
        ∀ y : X, ∀ hy : y ∈ U,
          ahH (singleton_subset_iff.mpr hy) 3 b = omega y) :
    ∀ x : X, ∀ hx : x ∈ (K : Set X),
      ahH (singleton_subset_iff.mpr hx) 3
          (aBO hD omega K hlocal) = omega x :=
  (Classical.choose_spec (eWu
    3 hD omega (K : Set X) (by exact K.isCompact) (fun x _ => hlocal x))).1
theorem fBZ
    (hD : ∀ L : Set X, Ql L → aTK L 3)
    (omega : ∀ x : X, aiG ({x} : Set X) 3)
    (hlocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ b : aiG U 3,
        ∀ y : X, ∀ hy : y ∈ U,
          ahH (singleton_subset_iff.mpr hy) 3 b = omega y)
    {K L : Compacts X} (hKL : K ≤ L) :
    ahH (show (K : Set X) ⊆ (L : Set X) from hKL) 3
        (aBO hD omega L hlocal) =
      aBO hD omega K hlocal := by
  apply sub_eq_zero.mp
  apply hD (K : Set X) K.isCompact
  intro x hx
  rw [map_sub]
  have hL := g1J hD omega L hlocal x (hKL hx)
  have hK := g1J hD omega K hlocal x hx
  have hcomp := dwH
    (singleton_subset_iff.mpr hx)
    (show (K : Set X) ⊆ (L : Set X) from fun y hy => hKL hy) 3
  let aeVg : (K : Set X) ⊆ (L : Set X) := fun y hy => hKL hy
  have hL' :
      (ahH (singleton_subset_iff.mpr hx) 3)
          ((ahH aeVg 3)
            (aBO hD omega L hlocal)) = omega x := by
    have hc := congrArg
      (fun q => q (aBO hD omega L hlocal)) hcomp
    exact hc.trans hL
  rw [hL', hK, sub_self]
end Poincare.Topology
end
end
section
noncomputable section
open Set TopologicalSpace
namespace Poincare.Topology
abbrev a3I := Qa Real (Fin 3)
theorem eFq :
    ∀ L : Set a3I, Ql L → aTK L 3 :=
  fun L hL => skX L hL
theorem ntA :
    ∃ (omega : ∀ x : a3I,
      aiG ({x} : Set a3I) 3),
      (∀ x, ∃ e : Int ≃ₗ[Int]
        aiG ({x} : Set a3I) 3, e 1 = omega x) ∧
      (∀ x : a3I, ∃ U : Set a3I, IsOpen U ∧ x ∈ U ∧
        ∃ b : aiG U 3,
          ∀ y : a3I, ∀ hy : y ∈ U,
            ahH (singleton_subset_iff.mpr hy) 3 b = omega y) := by
  simpa only [a3I] using
    (eyw
      (X := a3I) (0 : a3I))
end Poincare.Topology
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {X Y : Type u} [Qc X] [Qc Y]
  [T2Space X] [T2Space Y] [Jf X]
private def aeUX (x : X) : Compacts X :=
  ⟨{x}, isCompact_singleton⟩
private theorem nKT
    {X Y : Type u} [Qc X] [Qc Y]
    [T2Space X] [T2Space Y] [Jf X]
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f) (x : X) :
    IsIso (homologyMap
      (aFZ f hf.injective ({x} : Set X)) 3) := by
  have h := e6N f hf (aeUX x) 3
  exact h
def bNV
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (x : X) : aiG ({x} : Set X) 3 := by
  letI := nKT f hf x
  exact inv (homologyMap
    (aFZ f hf.injective ({x} : Set X)) 3)
    (ahH
      (show f '' ({x} : Set X) ⊆ ({f x} : Set Y) from by
        rintro y ⟨z, rfl, rfl⟩
        rfl) 3 (ade (f x)))
theorem dKY
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (x : X) :
    homologyMap (aFZ f hf.injective ({x} : Set X)) 3
        (bNV f hf ade x) =
      ahH
        (show f '' ({x} : Set X) ⊆ ({f x} : Set Y) from by
          rintro y ⟨z, rfl, rfl⟩
          rfl) 3 (ade (f x)) := by
  let := nKT f hf x
  change homologyMap (aFZ f hf.injective ({x} : Set X)) 3
      (inv (homologyMap
        (aFZ f hf.injective ({x} : Set X)) 3)
        (ahH _ 3 (ade (f x)))) = _
  exact IsIso.inv_hom_id_apply
    (homologyMap (aFZ f hf.injective ({x} : Set X)) 3) _
theorem ntG
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (alY : ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
      ∃ c : aiG B 3,
        ∀ z : Y, ∀ hz : z ∈ B,
          ahH (singleton_subset_iff.mpr hz) 3 c = ade z) :
    ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ b : aiG U 3,
        ∀ y : X, ∀ hy : y ∈ U,
          ahH (singleton_subset_iff.mpr hy) 3 b =
            bNV f hf ade y := by
  intro x
  obtain ⟨B, hB, hfxB, c, hc⟩ := alY (f x)
  have hpre : IsOpen (f ⁻¹' B) := hB.preimage f.continuous
  obtain ⟨K, hK, hxK, eQm⟩ := exists_compact_between isCompact_singleton hpre
    (singleton_subset_iff.mpr hfxB)
  let KC : Compacts X := ⟨K, hK⟩
  have cQM : f '' K ⊆ B := by
    rintro z ⟨y, hy, rfl⟩
    exact eQm hy
  have hiK := e6N f hf KC 3
  let : IsIso (homologyMap
      (aFZ f hf.injective K) 3) := hiK
  let a : aiG K 3 :=
    inv (homologyMap (aFZ f hf.injective K) 3)
      (ahH cQM 3 c)
  let U := interior K
  have hUK : U ⊆ K := interior_subset
  refine ⟨U, isOpen_interior, hxK (mem_singleton x),
    ahH hUK 3 a, ?_⟩
  intro y hy
  have hiY := nKT f hf y
  let : IsIso (homologyMap
      (aFZ f hf.injective ({y} : Set X)) 3) := hiY
  apply (ModuleCat.mono_iff_injective
    (homologyMap (aFZ f hf.injective ({y} : Set X)) 3)).mp
    inferInstance
  rw [dKY]
  have hyK : y ∈ K := hUK hy
  have smR : ({y} : Set X) ⊆ U := singleton_subset_iff.mpr hy
  have gko : ({y} : Set X) ⊆ K := singleton_subset_iff.mpr hyK
  have hnat := jcV f hf.injective gko
  have eml := congrArg (fun g => homologyMap g 3) hnat
  rw [homologyMap_comp, homologyMap_comp] at eml
  have ncL : homologyMap (aFZ f hf.injective K) 3 a =
      ahH cQM 3 c := by
    change homologyMap (aFZ f hf.injective K) 3
      (inv (homologyMap (aFZ f hf.injective K) 3)
        (ahH cQM 3 c)) = _
    exact IsIso.inv_hom_id_apply
      (homologyMap (aFZ f hf.injective K) 3) _
  have he := congrArg (fun g => g a) eml
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ncL] at he
  change homologyMap (aFZ f hf.injective ({y} : Set X)) 3
      (ahH smR 3
        (ahH hUK 3 a)) = _
  rw [bVv]
  have l61 : smR.trans hUK = gko := Subsingleton.elim _ _
  rw [l61]
  change homologyMap (aFZ f hf.injective ({y} : Set X)) 3
      (homologyMap (aP0 gko) 3 a) = _
  rw [← he]
  change ahH (image_mono gko) 3
      (ahH cQM 3 c) = _
  rw [bVv]
  have smS : f y ∈ B := cQM ⟨y, hyK, rfl⟩
  have hcomp : (image_mono gko).trans cQM =
      (show f '' ({y} : Set X) ⊆ B from fun z hz => cQM (image_mono gko hz)) :=
    Subsingleton.elim _ _
  rw [hcomp]
  have aeU0 : f '' ({y} : Set X) ⊆ ({f y} : Set Y) := by
    rintro z ⟨w, hw, rfl⟩
    rw [mem_singleton_iff] at hw
    subst w
    rfl
  have htoB : f '' ({y} : Set X) ⊆ B := fun z hz => cQM (image_mono gko hz)
  have etq := bVv
    aeU0 (singleton_subset_iff.mpr smS) 3 c
  rw [hc (f y) smS] at etq
  rw [← etq]
end Poincare.Topology
end
end
section
noncomputable section
open Set TopologicalSpace
universe u
namespace Poincare.Topology
variable {X : Type u} [Qc X]
def nKW (U : Set X) (P : Set X) (hP : Ql P)
    (hPU : P ⊆ U) : Compacts U :=
  ⟨(Subtype.val : U → X) ⁻¹' P,
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hP (by
      intro x hx
      exact ⟨⟨x, hPU hx⟩, rfl⟩))⟩
theorem smV (U P : Set X) (hP : Ql P)
    (hPU : P ⊆ U) :
    (bsi U) ''
        ((nKW U P hP hPU : Compacts U) : Set U) ⊆ P := by
  intro x hx
  rcases hx with ⟨y, hy, rfl⟩
  exact hy
theorem aeRW
    [T2Space X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (A : Compacts U) (B : Compacts V) (P : Compacts ↥(U ∪ V))
    (hA : A.map (aMQ U V hU)
        (aMQ U V hU).continuous ≤ P)
    (hB : B.map (aMb U V hV)
        (aMb U V hV).continuous ≤ P) :
    ∃ A' : Compacts U, ∃ B' : Compacts V,
      A ≤ A' ∧ B ≤ B' ∧
        A'.map (aMQ U V hU)
            (aMQ U V hU).continuous ⊔
          B'.map (aMb U V hV)
            (aMb U V hV).continuous = P := by
  let vW : C(↥(U ∪ V), X) := bsi (U ∪ V)
  let PX : Compacts X := P.map vW vW.continuous
  have hPX : (PX : Set X) ⊆ U ∪ V := by
    intro x hx
    change x ∈ vW '' (P : Set ↥(U ∪ V)) at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact y.property
  obtain ⟨PU, PV, smW, smX, hPU, hPV, nKX⟩ :=
    PX.isCompact.binary_compact_cover hU hV hPX
  let A0 := nKW U PU smW hPU
  let B0 := nKW V PV smX hPV
  let A' := A ⊔ A0
  let B' := B ⊔ B0
  have hA0 : (A0.map (aMQ U V hU)
      (aMQ U V hU).continuous : Set ↥(U ∪ V)) ⊆ P := by
    intro y hy
    change y ∈ (aMQ U V hU) '' (A0 : Set U) at hy
    rcases hy with ⟨x, hx, rfl⟩
    have hxPU : (bsi U) x ∈ PU := by
      exact smV U PU smW hPU ⟨x, hx, rfl⟩
    have jdy : (x : X) ∈ PX := by
      change (x : X) ∈ (PX : Set X)
      rw [nKX]
      exact Or.inl hxPU
    change (x : X) ∈ vW '' (P : Set ↥(U ∪ V)) at jdy
    rcases jdy with ⟨p, hp, hpx⟩
    have hxp : (aMQ U V hU) x = p :=
      Subtype.ext hpx.symm
    exact hxp ▸ hp
  have hB0 : (B0.map (aMb U V hV)
      (aMb U V hV).continuous : Set ↥(U ∪ V)) ⊆ P := by
    intro y hy
    change y ∈ (aMb U V hV) '' (B0 : Set V) at hy
    rcases hy with ⟨x, hx, rfl⟩
    have hxPV : (bsi V) x ∈ PV := by
      exact smV V PV smX hPV ⟨x, hx, rfl⟩
    have jdy : (x : X) ∈ PX := by
      change (x : X) ∈ (PX : Set X)
      rw [nKX]
      exact Or.inr hxPV
    change (x : X) ∈ vW '' (P : Set ↥(U ∪ V)) at jdy
    rcases jdy with ⟨p, hp, hpx⟩
    have hxp : (aMb U V hV) x = p :=
      Subtype.ext hpx.symm
    exact hxp ▸ hp
  have hA' : (A'.map (aMQ U V hU)
      (aMQ U V hU).continuous : Set ↥(U ∪ V)) ⊆ P := by
    change (aMQ U V hU) ''
      ((A : Set U) ∪ (A0 : Set U)) ⊆ P
    rw [Set.image_union]
    exact union_subset hA hA0
  have hB' : (B'.map (aMb U V hV)
      (aMb U V hV).continuous : Set ↥(U ∪ V)) ⊆ P := by
    change (aMb U V hV) ''
      ((B : Set V) ∪ (B0 : Set V)) ⊆ P
    rw [Set.image_union]
    exact union_subset hB hB0
  refine ⟨A', B', le_sup_left, le_sup_left, ?_⟩
  apply Compacts.ext
  apply Set.Subset.antisymm
  · rw [Compacts.coe_sup]
    exact union_subset hA' hB'
  · intro y hy
    have nKY : (vW y : X) ∈ PX := ⟨y, hy, rfl⟩
    change (vW y : X) ∈ (PX : Set X) at nKY
    rw [nKX] at nKY
    change y ∈
      (aMQ U V hU) '' (A' : Set U) ∪
        (aMb U V hV) '' (B' : Set V)
    rcases nKY with hpU | hpV
    · let x : U := ⟨(y : X), hPU hpU⟩
      have bjT : x ∈ A0 := by
        change (x : X) ∈ PU
        exact hpU
      left
      exact ⟨x, Or.inr bjT, Subtype.ext rfl⟩
    · let x : V := ⟨(y : X), hPV hpV⟩
      have m5h : x ∈ B0 := by
        change (x : X) ∈ PV
        exact hpV
      right
      exact ⟨x, Or.inr m5h, Subtype.ext rfl⟩
end Poincare.Topology
end
end
section
set_option autoImplicit true
open Set MeasureTheory
open scoped ContDiff
namespace Poincare.Analysis.Elliptic
theorem jhb
    {n : ℕ} (hn : 0 < n)
    {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O)
    (A : Qa ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (c u : Qa ℝ (Fin n) → ℝ)
    (p : Fin n → Qa ℝ (Fin n) → ℝ)
    (hA : ∀ i j, Qk ℝ ∞ (fun x => A x i j) O)
    (hpos : ∀ x ∈ O, (A x).PosDef)
    (hc : Qk ℝ ∞ c O)
    (hu : ∀ K, Ql K → K ⊆ O → MemLp u 2 (volume.restrict K))
    (hp : ∀ i K, Ql K → K ⊆ O → MemLp (p i) 2 (volume.restrict K))
    (hpartial : ∀ i φ, Qj ℝ ∞ φ → Qf φ → tsupport φ ⊆ O →
      (∫ x in O, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        -(∫ x in O, p i x * φ x))
    (heq : ∀ φ, Qj ℝ ∞ φ → Qf φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i, ∑ j, A x i j * p j x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      ∫ x in O, c x * u x * φ x) :
    ∃ U : Qa ℝ (Fin n) → ℝ,
      Qk ℝ ∞ U O ∧ U =ᵐ[volume.restrict O] u := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  apply Sobolev.g9h.kMf
  intro x hx k
  obtain ⟨V, hV, hxV, hVc, hVO, B, hBA, hBc⟩ :=
    gm9 hO (isCompact_singleton (x := x))
      (singleton_subset_iff.mpr hx) A c hA hpos hc
  have eIC : V ⊆ O := subset_closure.trans hVO
  have huV := (hu (closure V) hVc hVO).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)
  have hpV (i : Fin n) := (hp i (closure V) hVc hVO).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)
  have hwV (i : Fin n) : Sobolev.Weak.aaK i (p i) u V :=
    (show Sobolev.Weak.aaK i (p i) u O from hpartial i).restrict hV eIC
  have g9i : ∀ y ∈ V, (B.a y).PosDef := by
    intro y hy
    rw [hBA hy]
    exact hpos y (eIC hy)
  have dkm : Iteration.bBZ V (Iteration.b9e B.a p)
      (fun y => B.c y * u y) := by
    intro φ hφ hφc hφV
    have he := enZ eIC hBA (fun _ _ _ => rfl) heq
      φ hφ hφc hφV
    calc
      _ = ∫ y in V, c y * u y * φ y := he
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
        rw [hBc hy]
  obtain ⟨W, hW, hxW, hWV, huW⟩ :=
    Iteration.ad6c hV B.bxB g9i B.d3A
      huV hpV hwV dkm k x (hxV (mem_singleton x))
  exact ⟨W, hW, hxW, hWV.trans eIC, huW⟩
end Poincare.Analysis.Elliptic
end
section
set_option autoImplicit true
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators
open Poincare.Analysis.Sobolev.Weak
namespace Poincare.Analysis.Elliptic
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem aem2
    {O : Set E} (hO : IsOpen O) [IsFiniteMeasure (volume.restrict O)]
    {F G : Fin d → E → ℝ} {u v φ : E → ℝ}
    {A B : E → Fin d → Fin d → ℝ} {L : ℝ≥0} {c δ : ℝ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict O))
    (hG : ∀ i, MemLp (G i) 2 (volume.restrict O))
    (hu : LipschitzOnWith L u O) (hv : LipschitzOnWith L v O)
    (hp : MemLp φ ∞ (volume.restrict O))
    (hp0 : ∀ x ∈ O, 0 ≤ φ x) (hp1 : ∀ x ∈ O, φ x ≤ 1)
    (hδ : 0 ≤ δ)
    (hcoeff : ∀ x ∈ O, ∀ i j, |A x i j - B x i j| ≤ δ)
    (hell : ∀ x ∈ O, ∀ w : Fin d → ℝ,
      c * ∑ i, (w i) ^ 2 ≤ ∑ i, ∑ j, A x i j * w j * w i)
    (g3X : ∀ x ∈ O, ∀ i, F i x =
      -(∑ j, A x i j * fderiv ℝ u x (EuclideanSpace.single j 1)))
    (efc : ∀ x ∈ O, ∀ i, G i x =
      -(∑ j, B x i j * fderiv ℝ v x (EuclideanSpace.single j 1))) :
    c * (∫ x in O, φ x * ∑ i,
      (fderiv ℝ u x (EuclideanSpace.single i 1) -
        fderiv ℝ v x (EuclideanSpace.single i 1)) ^ 2) ≤
      (∫ x in O, φ x * ∑ i, (G i x - F i x) *
        (fderiv ℝ u x (EuclideanSpace.single i 1) -
          fderiv ℝ v x (EuclideanSpace.single i 1))) +
      (d : ℝ) ^ 2 * δ * (2 * (L : ℝ) ^ 2) * volume.real O := by
  let du := fun i x => fderiv ℝ u x (EuclideanSpace.single i 1)
  let dv := fun i x => fderiv ℝ v x (EuclideanSpace.single i 1)
  let q := fun x => φ x * ∑ i, (du i x - dv i x) ^ 2
  let energy := fun x => φ x * ∑ i, (G i x - F i x) * (du i x - dv i x)
  let error := (d : ℝ) ^ 2 * δ * (2 * (L : ℝ) ^ 2)
  have hd (i) : MemLp (fun x => du i x - dv i x) ∞ (volume.restrict O) :=
    (b0L hO hu _).sub
      (b0L hO hv _)
  have hq : MemLp q ∞ (volume.restrict O) := by
    have hsum : MemLp (fun x => ∑ i, (du i x - dv i x) ^ 2)
        ∞ (volume.restrict O) := by
      apply memLp_finsetSum
      intro i _
      simpa only [pow_two] using (hd i).mul' (r := ∞) (hd i)
    exact hsum.mul' hp
  have he : MemLp energy 2 (volume.restrict O) := by
    have hsum : MemLp (fun x => ∑ i, (G i x - F i x) * (du i x - dv i x))
        2 (volume.restrict O) := by
      apply memLp_finsetSum
      intro i _
      exact (hd i).mul' ((hG i).sub (hF i))
    exact hsum.mul' hp
  have yJ : 0 ≤ error := by dsimp only [error]; positivity
  have hpoint (x) (hx : x ∈ O) : c * q x ≤ energy x + error := by
    have h := aem3 L.coe_nonneg hδ (hell x hx)
      (fun i => fpp hO hu hx i)
      (fun i => fpp hO hv hx i) (hcoeff x hx)
    have hid : (∑ i, ((∑ j, A x i j * du j x) - ∑ j, B x i j * dv j x) *
        (du i x - dv i x)) = ∑ i, (G i x - F i x) * (du i x - dv i x) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [g3X x hx i, efc x hx i, neg_sub_neg]
    change c * (∑ i, (du i x - dv i x) ^ 2) ≤ _ + error at h
    rw [hid] at h
    have hmul := mul_le_mul_of_nonneg_left h (hp0 x hx)
    have he' : φ x * error ≤ error := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hp1 x hx) yJ
    dsimp only [q, energy]
    nlinarith
  have h := setIntegral_mono_on ((hq.const_mul c).integrable le_top)
    ((he.integrable (by norm_num)).add (integrable_const error)) hO.measurableSet hpoint
  change c * (∫ x in O, q x) ≤ (∫ x in O, energy x) + error * volume.real O
  simpa only [Pi.add_apply, integral_const_mul, integral_add (he.integrable (by norm_num))
    (integrable_const error), integral_const, smul_eq_mul,
    measureReal_restrict_apply_univ, mul_comm (volume.real O) error] using h
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Function Filter Topology
open scoped ENNReal ContDiff
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Sobolev.aOi
open Poincare.Analysis.Sobolev.bR5
open Poincare.Analysis.Elliptic.Iteration
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private theorem nED {U : Set E} (hU : IsOpen U) {u v : E → ℝ}
    (heq : EqOn u v U) (i : Fin d) : EqOn (aeK i u) (aeK i v) U := by
  intro x hx
  have hloc : u =ᶠ[𝓝 x] v := Filter.mem_of_superset (hU.mem_nhds hx) heq
  exact congrArg (fun A : E →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) hloc.fderiv_eq
private theorem sdG
    {Ω V U : Set E} (B : apg d Ω)
    (hU : IsOpen U) (hUV : U ⊆ V) {u v f : E → ℝ}
    (huv : EqOn v u U)
    (heq : ∀ φ : E → ℝ, Qj ℝ ∞ φ → Qf φ → tsupport φ ⊆ V →
      (∫ x in V, B.aT5 u φ x) = ∫ x in V, f x * φ x) :
    ∀ φ : E → ℝ, Qj ℝ ∞ φ → Qf φ → tsupport φ ⊆ U →
      (∫ x in U, ∑ j : Fin d, (∑ i : Fin d, B.a x i j * aeK i v x) *
        aeK j φ x) = ∫ x in U, U.indicator f x * φ x := by
  intro φ hφ hφc hφU
  have z8 : ∀ ψ : E → ℝ, Qj ℝ ∞ ψ → Qf ψ → tsupport ψ ⊆ V →
      (∫ x in V, ∑ i : Fin d, ∑ j : Fin d, B.a x i j * aeK j u x *
        fderiv ℝ ψ x (EuclideanSpace.single i 1)) = ∫ x in V, f x * ψ x := by
    intro ψ hψ hψc hψV
    rw [← heq ψ hψ hψc hψV]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [apg.aT5, aeK]
    rw [Finset.sum_comm]
    simp only [B.symm]
  have hloc := enZ hUV (show EqOn B.a B.a U from fun _ _ => rfl)
    (fun i => nED hU huv i) z8 φ hφ hφc hφU
  calc
    _ = ∫ x in U, f x * φ x := by simpa only [B.symm, aeK] using hloc
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      simp [hx]
theorem aenw
    {Ω V U : Set E} (B : apg d Ω)
    (hU : IsOpen U) (hUV : U ⊆ V) {u f : E → ℝ}
    (heq : ∀ φ : E → ℝ, Qj ℝ ∞ φ → Qf φ → tsupport φ ⊆ V →
      (∫ x in V, B.aT5 u φ x) = ∫ x in V, f x * φ x) :
    ∀ φ : E → ℝ, Qj ℝ ∞ φ → Qf φ → tsupport φ ⊆ U →
      (∫ x in U, B.aT5 u φ x) = ∫ x in U, f x * φ x := by
  intro φ hφ hφc hφU
  have h := sdG B hU hUV (fun _ _ => rfl) heq φ hφ hφc hφU
  calc
    _ = ∫ x in U, ∑ j : Fin d, (∑ i : Fin d, B.a x i j * aeK i u x) *
        aeK j φ x := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [apg.aT5, aeK,
        Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∫ x in U, U.indicator f x * φ x := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      simp [hx]
theorem aenv
    {Ω V W : Set E} (B : apg d Ω)
    (hV : IsOpen V) (hVc : Ql (closure V)) (hVΩ : closure V ⊆ Ω)
    (hW : IsOpen W) (hWc : Ql (closure W)) (hWV : closure W ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : E → ℝ}, Qj ℝ ∞ u →
      MemLp f 2 (volume.restrict V) →
      (∀ φ : E → ℝ, Qj ℝ ∞ φ → Qf φ → tsupport φ ⊆ V →
        (∫ x in V, B.aT5 u φ x) = ∫ x in V, f x * φ x) →
      (∫ x in W, ∑ k : Fin d, ∑ i : Fin d, (aeK k (aeK i u) x) ^ 2) ≤
        C * ((∫ x in V, ∑ i : Fin d, (aeK i u x) ^ 2) +
          (∫ x in V, u x ^ 2) + ∫ x in V, f x ^ 2) := by
  obtain ⟨η, hη, hηc, a1o, bbM, hηV, N, hN, hDη⟩ :=
    apg.jhJ hWc hV hWV
  obtain ⟨R, hR, hRV⟩ := hηc.isCompact.exists_cthickening_subset_open hV hηV
  obtain ⟨χ, hχ, hχc, _, awy, _⟩ :=
    apg.bzR hVc isOpen_univ (subset_univ _)
  let c : Fin d → ℝ := fun k => 2 * dkf B N hVc k / B.lam
  have hc (k : Fin d) : 0 ≤ c k :=
    div_nonneg (mul_nonneg (by norm_num)
      (jhK B hN hVc k)) B.cOD.le
  refine ⟨(d : ℝ) * ∑ k : Fin d, c k,
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun k _ => hc k)), ?_⟩
  intro u f hu hf heq
  let u₀ : E → ℝ := fun x => χ x * u x
  let p₀ : Fin d → E → ℝ := fun i => aeK i u₀
  let f₀ : E → ℝ := V.indicator f
  have hu₀ : Qj ℝ ∞ u₀ := hχ.mul hu
  have sdH : Qf u₀ := hχc.mul_right
  have hu₀m : MemLp u₀ 2 volume := hu₀.continuous.memLp_of_hasCompactSupport sdH
  have hp₀ (i : Fin d) : Qj ℝ ∞ (p₀ i) := aF7 hu₀ i
  have fD6 (i : Fin d) : Qf (p₀ i) := eIl sdH i
  have sdI (i : Fin d) : MemLp (p₀ i) 2 volume :=
    (hp₀ i).continuous.memLp_of_hasCompactSupport (fD6 i)
  have hf₀ : MemLp f₀ 2 volume :=
    (memLp_indicator_iff_restrict hV.measurableSet).mpr hf
  have hF (j : Fin d) : MemLp (fun x => ∑ i : Fin d, B.a x i j * p₀ i x) 2 volume :=
    memLp_finsetSum _ (fun i _ => kLO
      (B.cYn i j) (sdI i) (fD6 i))
  have cyu : EqOn u₀ u V := fun x hx => by
    dsimp [u₀]
    rw [awy x (subset_closure hx), one_mul]
  have bHP (i : Fin d) : EqOn (p₀ i) (aeK i u) V := nED hV cyu i
  have aenD (i k : Fin d) : EqOn (aeK k (p₀ i))
      (aeK k (aeK i u)) V := nED hV (bHP i) k
  have aMk : (∫ x in V, ∑ i : Fin d, (p₀ i x) ^ 2) =
      ∫ x in V, ∑ i : Fin d, (aeK i u x) ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    simp only [bHP _ hx]
  have huint : (∫ x in V, u₀ x ^ 2) = ∫ x in V, u x ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    rw [cyu hx]
  have hfint : (∫ x in V, f₀ x ^ 2) = ∫ x in V, f x ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    simp [f₀, hx]
  let energy : ℝ := (∫ x in V, ∑ i : Fin d, (aeK i u x) ^ 2) +
    (∫ x in V, u x ^ 2) + ∫ x in V, f x ^ 2
  have hbound (i k : Fin d) :
      (∫ x in W, (aeK k (aeK i u) x) ^ 2) ≤ c k * energy := by
    have h := aenE B hV hu₀m hf₀ sdI
      (fun i => (hp₀ i).of_le (by simp))
      (fun i => aaK.of_contDiff isOpen_univ (hu₀.of_le (by simp)))
      hF (sdG B hV (Subset.rfl) cyu heq)
      hη hηc a1o hN hDη hV hVΩ hVc (Subset.rfl) hR
      (fun {h} hh => (Metric.cthickening_mono hh _).trans hRV)
      (fun x hx => bbM x (subset_closure hx)) hW hWc i k
    rw [aMk, huint, hfint] at h
    change (∫ x in W, (aeK k (p₀ i) x) ^ 2) ≤ c k * energy at h
    convert h using 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    rw [aenD i k (hWV (subset_closure hx))]
  have hint (i k : Fin d) : Integrable
      (fun x => (aeK k (aeK i u) x) ^ 2) (volume.restrict W) :=
    ((d1Y (aF7 (aF7 hu i) k).continuous
      hWc).mono_measure (Measure.restrict_mono subset_closure le_rfl)).integrable_sq
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun i _ => hint i k))]
  calc
    _ ≤ ∑ k : Fin d, ∑ _i : Fin d, c k * energy := by
      apply Finset.sum_le_sum
      intro k _
      rw [integral_finsetSum _ (fun i _ => hint i k)]
      exact Finset.sum_le_sum (fun i _ => hbound i k)
    _ = _ := by simp [Finset.mul_sum, Finset.sum_mul, mul_assoc, energy]
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
namespace Poincare.ODE.aOT
open Set Metric Filter
open scoped ContDiff _root_.Topology NNReal
variable {E : Type*} [Qg E] [Qp ℝ E]
private theorem nsV
    {U : Set E} (hU : IsOpen U) {χ : E → ℝ} {F : E → E}
    (hχ : Qj ℝ ∞ χ) (hχU : tsupport χ ⊆ U)
    (hF : Qk ℝ ∞ F U) :
    Qj ℝ ∞ (fun x => χ x • F x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.smul (hF.contDiffAt (hU.mem_nhds (hχU hx)))
  · have heq : (fun y => χ y • F y) =ᶠ[𝓝 x] (fun _ => (0 : E)) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq heq
variable [FiniteDimensional ℝ E]
theorem dNi
    {U : Set E} (hU : IsOpen U) {F : E → E}
    (hF : Qk ℝ ∞ F U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ (V : Set E) (δ : ℝ) (Φ : E × ℝ → E),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ 0 < δ ∧
      Qk ℝ ∞ Φ (V ×ˢ Ioo (-δ) δ) ∧
      (∀ x ∈ V, Φ (x, 0) = x) ∧
      (∀ x ∈ V, ∀ t ∈ Ioo (-δ) δ, Φ (x, t) ∈ U) ∧
      (∀ x ∈ V, ∀ t ∈ Ioo (-δ) δ,
        Qm (fun s => Φ (x, s)) (F (Φ (x, t))) t) := by
  obtain ⟨d, hd, hdU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx₀)
  let χ : ContDiffBump x₀ :=
    { rIn := d / 2
      rOut := d
      rIn_pos := half_pos hd
      rIn_lt_rOut := half_lt_self hd }
  let G : E → E := fun x => χ x • F x
  have hχU : tsupport (χ : E → ℝ) ⊆ U := by
    rw [χ.tsupport_eq]
    exact hdU
  have hG : Qj ℝ ∞ G := nsV hU χ.contDiff hχU hF
  have hGF : EqOn G F (ball x₀ (d / 2)) := by
    intro x hx
    change χ x • F x = F x
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_smul]
  obtain ⟨r, ε, hr, hε, Φ, hΦ, ρ, T, hρ, hT, hρr, hTε, bnV⟩ :=
    nLJ (f := fun _ => G) (t₀ := 0) (x₀ := x₀)
      (hG.comp contDiff_snd)
  simp only [zero_sub, zero_add] at hΦ bnV
  let D : Set (E × ℝ) := ball x₀ ρ ×ˢ Ioo (-T) T
  let W : Set (E × ℝ) := D ∩ Φ ⁻¹' ball x₀ (d / 2)
  have amu : IsOpen W :=
    bnV.continuousOn.isOpen_inter_preimage (isOpen_ball.prod isOpen_Ioo) isOpen_ball
  have bzG : (x₀, 0) ∈ W := by
    refine ⟨⟨mem_ball_self hρ, ⟨by linarith, hT⟩⟩, ?_⟩
    change Φ (x₀, 0) ∈ ball x₀ (d / 2)
    rw [hΦ.eGY x₀ (mem_closedBall_self (le_of_lt hr))]
    exact mem_ball_self (half_pos hd)
  obtain ⟨a, ha, haW⟩ := Metric.isOpen_iff.mp amu (x₀, 0) bzG
  have hsub : ball x₀ a ×ˢ Ioo (-a) a ⊆ W := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    apply haW
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
    exact ⟨hx, abs_lt.mpr ht⟩
  have oC : ∀ x ∈ ball x₀ a, Φ (x, 0) = x := by
    intro x hx
    have hxρ := (hsub (show (x, 0) ∈ _ from ⟨hx, ⟨by linarith, ha⟩⟩)).1.1
    exact hΦ.eGY x (ball_subset_closedBall (ball_subset_ball hρr hxρ))
  have hmaps : ∀ x ∈ ball x₀ a, ∀ t ∈ Ioo (-a) a, Φ (x, t) ∈ U := by
    intro x hx t ht
    exact hdU (closedBall_subset_closedBall (by linarith)
      (ball_subset_closedBall (hsub (show (x, t) ∈ _ from ⟨hx, ht⟩)).2))
  refine ⟨ball x₀ a, a, Φ, isOpen_ball, mem_ball_self ha, ?_, ha,
    bnV.mono (fun q hq => (hsub hq).1), oC, hmaps, ?_⟩
  · intro x hx
    simpa only [oC x hx] using hmaps x hx 0 ⟨by linarith, ha⟩
  · intro x hx t ht
    have hq := hsub (show (x, t) ∈ _ from ⟨hx, ht⟩)
    have htε : t ∈ Ioo (-ε) ε :=
      ⟨lt_of_le_of_lt (neg_le_neg hTε) hq.1.2.1, hq.1.2.2.trans_le hTε⟩
    have hderiv := hΦ.hasDerivWithinAt x
      (ball_subset_closedBall (ball_subset_ball hρr hq.1.1)) t
      (Ioo_subset_Icc_self htε)
    have hderiv' := hderiv.hasDerivAt (Icc_mem_nhds htε.1 htε.2)
    rw [show G (Φ (x, t)) = F (Φ (x, t)) from hGF hq.2] at hderiv'
    exact hderiv'
end Poincare.ODE.aOT
end
end
section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Manifold ContDiff SchwartzMap
universe u
namespace PoincareMT.aUD.aXl
open bg2 fjf bIl
  c1L bOV
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qu M] [Qw M] [T2Space M] [CompactSpace M]
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {d : a6P (n := n) (M := M)} (L : aXl d)
theorem bI7 (a : L.patches) : Ql (tsupport (L.weight a)) :=
  (isClosed_tsupport (L.weight a)).isCompact
theorem eRG (a : L.patches) :
    ∀ x ∉ tsupport (L.weight a), L.weight a x = 0 :=
  fun _ hx => image_eq_zero_of_notMem_tsupport hx
def aHt (a : L.patches) : 𝓢(E, ℝ) :=
  (gh3 a.val.1.val (L.bI7 a)
    (L.bvT a) (L.eRG a)).toSchwartzMap
      (gh7 a.val.1.val (L.b1L a) (L.bI7 a)
        (L.bvT a) (L.eRG a))
@[simp] theorem lAE (a : L.patches) (z : E) :
    L.aHt a z = bse a.val.1.val (L.weight a) z := rfl
theorem fjj (a : L.patches) :
    tsupport (L.aHt a) ⊆ L.region a :=
  (fjg a.val.1.val (L.bI7 a)
    (L.bvT a) (L.eRG a)).trans
      (L.ilc a)
def aVO (a : L.patches) : Lp ℝ 2 d.measure →L[ℝ] ahl n :=
  (dwe (L.aHt a) (L.aKS a).measurableSet).comp
    (dCV (L.chart a) (L.aKS a).measurableSet (L.db3 a)
      (L.doQ a) (L.d9F a))
theorem jIp (a : L.patches) (F : Lp ℝ 2 d.measure) :
    L.aVO a F =ᵐ[volume] fun z => L.aHt a z * F ((L.chart a).symm z) := by
  have hp := r7Z (L.chart a) (L.aKS a).measurableSet
    (L.db3 a) (L.doQ a) (L.d9F a) F
  filter_upwards [i9h (L.aHt a) (L.aKS a).measurableSet
    (L.fjj a)
    (dCV (L.chart a) (L.aKS a).measurableSet (L.db3 a)
      (L.doQ a) (L.d9F a) F),
    (ae_restrict_iff' (L.aKS a).measurableSet).mp hp] with z j8 hpz
  apply j8.trans
  by_cases hz : z ∈ L.region a
  · exact congrArg (fun q : ℝ => L.aHt a z * q) (hpz hz)
  · have hzero : L.aHt a z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz (L.fjj a h))
    simp only [hzero, zero_mul]
theorem lAI (a : L.patches) {f : M → ℝ} (hf : MemLp f 2 d.measure) :
    L.aVO a (hf.toLp f) =ᵐ[volume]
      fun z => L.aHt a z * f ((L.chart a).symm z) := by
  have hp := gBe (L.chart a) (L.aKS a).measurableSet
    (L.db3 a) (L.doQ a) (L.d9F a) hf
  filter_upwards [i9h (L.aHt a) (L.aKS a).measurableSet
    (L.fjj a)
    (dCV (L.chart a) (L.aKS a).measurableSet (L.db3 a)
      (L.doQ a) (L.d9F a) (hf.toLp f)),
    (ae_restrict_iff' (L.aKS a).measurableSet).mp hp] with z j8 hpz
  apply j8.trans
  by_cases hz : z ∈ L.region a
  · exact congrArg (fun q : ℝ => L.aHt a z * q) (hpz hz)
  · have hzero : L.aHt a z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz (L.fjj a h))
    simp only [hzero, zero_mul]
theorem lBd (a : L.patches) (f : M → ℝ) (z : E) :
    L.aHt a z * f ((L.chart a).symm z) =
      bse a.val.1.val (fun x => L.weight a x * f x) z := by
  rw [lAE]
  by_cases hz : z ∈ (L.chart a).target
  · rw [cI1 a.val.1.val (L.weight a) hz,
      cI1 a.val.1.val (fun x => L.weight a x * f x) hz]
    rfl
  · rw [elo a.val.1.val (L.weight a) hz,
      elo a.val.1.val (fun x => L.weight a x * f x) hz, zero_mul]
theorem gh8 (a : L.patches) (f : M → ℝ) :
    ∀ x ∉ tsupport (L.weight a), L.weight a x * f x = 0 := by
  intro x hx
  rw [L.eRG a x hx, zero_mul]
theorem kA1 (a : L.patches) {f : M → ℝ}
    (hf : Qv (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    MemLp (bse (n := n) a.val.1.val (fun x => L.weight a x * f x)) 2 volume :=
  nzt a.val.1.val ((L.b1L a).mul hf) (L.bI7 a)
    (L.bvT a) (L.gh8 a f)
theorem nzu (a : L.patches) {f : M → ℝ}
    (hf : Qv (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hfμ : MemLp f 2 d.measure) :
    L.aVO a (hfμ.toLp f) =
      (L.kA1 a hf).toLp (bse a.val.1.val (fun x => L.weight a x * f x)) := by
  apply Lp.ext
  apply (L.lAI a hfμ).trans
  apply EventuallyEq.trans _ (L.kA1 a hf).coeFn_toLp.symm
  exact Eventually.of_forall (L.lBd a f)
def r70 (a : L.patches) : ℝ≥0∞ :=
  (d.fRr a.val.1.val (L.bI7 a)
    (L.bvT a)).choose
theorem jIl (a : L.patches) : L.r70 a ≠ ⊤ :=
  (d.fRr a.val.1.val (L.bI7 a)
    (L.bvT a)).choose_spec.1
theorem jIm (a : L.patches) :
    d.measure.restrict (tsupport (L.weight a)) ≤
      L.r70 a • db4 (L.chart a) (tsupport (L.weight a)) :=
  (d.fRr a.val.1.val (L.bI7 a)
    (L.bvT a)).choose_spec.2
def fRB (a : L.patches) : ahl n →L[ℝ] Lp ℝ 2 d.measure :=
  ilZ (L.chart a) (isClosed_tsupport (L.weight a)).measurableSet
    (L.bvT a) (L.jIl a) (L.jIm a)
theorem kA2 (a : L.patches) {f : M → ℝ}
    (hf : Qv (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) : MemLp (fun x => L.weight a x * f x) 2 d.measure :=
  ((L.weight a).continuous.mul hf.continuous).memLp_of_hasCompactSupport
    (isClosed_tsupport _).isCompact
theorem adZc (a : L.patches) {f : M → ℝ}
    (hf : Qv (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hfμ : MemLp f 2 d.measure) :
    L.fRB a (L.aVO a (hfμ.toLp f)) =
      (L.kA2 a hf).toLp (fun x => L.weight a x * f x) := by
  rw [L.nzu a hf hfμ]
  exact adZd a.val.1.val ((L.b1L a).mul hf)
    (L.bI7 a) (L.bvT a) (L.gh8 a f)
    (L.kA2 a hf) (L.jIl a) (L.jIm a)
theorem adZe (f : M → ℝ)
    (hf : Qv (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hfμ : MemLp f 2 d.measure) :
    (∑ a : L.patches, L.fRB a (L.aVO a (hfμ.toLp f))) = hfμ.toLp f := by
  classical
  simp_rw [L.adZc _ hf hfμ]
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun a : L.patches => (L.kA2 a hf).toLp (fun x => L.weight a x * f x)),
    ae_all_iff.mpr (fun a : L.patches => (L.kA2 a hf).coeFn_toLp),
    hfμ.coeFn_toLp] with x hsum ad7 hfx
  rw [hsum, hfx]
  calc
    _ = ∑ a : L.patches, L.weight a x * f x := Finset.sum_congr rfl (fun a _ => ad7 a)
    _ = (∑ a : L.patches, L.weight a x) * f x := (Finset.sum_mul _ _ _).symm
    _ = f x := by rw [L.weight_sum, one_mul]
end PoincareMT.aUD.aXl
end
end
section
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set TopologicalSpace
namespace PoincareMT.c1P
open amv (State)
variable {V H : Type*}
  [Qg V] [InnerProductSpace ℝ V] [Jb V]
  [Qg H] [InnerProductSpace ℝ H] [Jb H]
def i9A (J : V →L[ℝ] H) (hc : IsCompactOperator J)
    (hd : DenseRange J) (hnorm : ‖J‖ ≤ 1) (k : ℕ) :
    State (a5g J) →L[ℝ] H :=
  (aWc J hc hd).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (amv.aIe (d1F J hc hd hnorm) k)
@[simp] theorem ad1p (J : V →L[ℝ] H) (hc : IsCompactOperator J)
    (hd : DenseRange J) (hnorm : ‖J‖ ≤ 1) (k : ℕ) (z : State (a5g J)) :
    i9A J hc hd hnorm k z = (aWc J hc hd).repr.symm
      (amv.aIe (d1F J hc hd hnorm) k z) := rfl
theorem r8L (J : V →L[ℝ] H) (hc : IsCompactOperator J)
    (hd : DenseRange J) (hnorm : ‖J‖ ≤ 1) (k : ℕ) (z : State (a5g J)) :
    (aWc J hc hd).repr (i9A J hc hd hnorm k z) =
      amv.aIe (d1F J hc hd hnorm) k z := by
  rw [ad1p, LinearIsometryEquiv.apply_symm_apply]
theorem vXF (J : V →L[ℝ] H) (hc : IsCompactOperator J)
    (hd : DenseRange J) (hinj : Function.Injective J) (hnorm : ‖J‖ ≤ 1)
    (z : State (a5g J)) :
    i9A J hc hd hnorm 1 z = J ((gBQ J hc hd hinj).repr.symm z) := by
  apply (aWc J hc hd).repr.injective
  apply lp.ext
  funext i
  rw [r8L, amv.c80, ad1q]
  change (Real.sqrt (1 + (d1F J hc hd hnorm i : ℝ)) ^ 1)⁻¹ * z i =
    Real.sqrt i.1.val * z i
  rw [pow_one]
  have hq : Real.sqrt (1 + (d1F J hc hd hnorm i : ℝ)) ≠ 0 := by positivity
  have heq : Real.sqrt i.1.val =
      (Real.sqrt (1 + (d1F J hc hd hnorm i : ℝ)))⁻¹ := by
    rw [inv_eq_one_div]
    exact (eq_div_iff hq).mpr (ad1r J hc hd hnorm i)
  rw [heq]
theorem vXH (J : V →L[ℝ] H) (hc : IsCompactOperator J)
    (hd : DenseRange J) (hnorm : ‖J‖ ≤ 1) (z : State (a5g J)) :
    i9A J hc hd hnorm 2 z = operator J ((aWc J hc hd).repr.symm z) := by
  apply (aWc J hc hd).repr.injective
  apply lp.ext
  funext i
  rw [r8L, amv.c80,
    amv.gBv, nzR, LinearIsometryEquiv.apply_symm_apply]
  have heq : 1 + (d1F J hc hd hnorm i : ℝ) = i.1.val⁻¹ := by
    rw [nzS]
    ring
  rw [heq, inv_inv]
end PoincareMT.c1P
end
end
section
set_option autoImplicit true
open Set MeasureTheory Filter Metric
open Poincare.Analysis.Convolution
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Canonical
theorem ad4h
    {n k : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {C : Coefficients n} (hC : C.bv3 U)
    (aZT : C.elq U)
    {u : l9 n → ℝ} (hu : Qh u U)
    (hw : cg6 C u U) {z : l9 n} (hz : z ∈ U)
    {ρ : l9 n → ℝ} (hρ : Qj ℝ ∞ ρ)
    (hρc : Qf ρ) :
    ∃ s : ℝ, 0 < s ∧ closedBall z s ⊆ U ∧ aOS (ball z s) k u ∧
      ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
        (∫ y in ball z s, ∑ p : Fin k → Fin n,
          (fAQ k p (aBP u ρ r) y) ^ 2) ≤ B := by
  obtain ⟨V, C', u', hV, hzV, hVU, hC', hpc, hbc, hcc, hu', huc,
    bHP, gLH, cZv, cyu, hw'⟩ := kBt hU hC hu hw hz
  obtain ⟨κ, hκ, hell⟩ := aZT
  have nAk : C'.elq V := by
    refine ⟨κ, hκ, ?_⟩
    intro y hy ξ
    simp_rw [bHP _ _ hy]
    exact hell y (hVU hy) ξ
  have nAj : C'.bv3 V :=
    ⟨fun i j => (hC'.1 i j).mono (subset_univ V),
      fun i => (hC'.2.1 i).mono (subset_univ V), hC'.2.2.mono (subset_univ V)⟩
  obtain ⟨R, hR, hRV, g, hgm, hgc, aaj⟩ :=
    ad4U hV nAj nAk hu'.continuousOn hw' hzV
  have bXd : ball z R ⊆ V := ball_subset_closedBall.trans hRV
  have hwR : cg6 C' u' (ball z R) :=
    cg6.restrict isOpen_ball bXd hw'
  have hu2 : MemLp u' 2 (volume.restrict (ball z R)) :=
    hu'.memLp_of_hasCompactSupport huc
  have ayH (φ : l9 n → ℝ) (hφ : Qj ℝ ∞ φ)
      (hφc : Qf φ) (hφR : tsupport φ ⊆ ball z R) :
      (∫ y, u' y * C'.adjoint φ y) = ∫ y, φ y * (0 : ℝ) := by
    simpa only [mul_zero, integral_zero] using hwR.2 φ hφ hφc hφR
  have ad4W : ∀ ξ : Euclid n, κ * ‖ξ‖ ^ 2 ≤
      ∑ i, ∑ j, C'.principal i j z * ξ i * ξ j := by
    intro ξ
    simp_rw [bHP _ _ hzV]
    exact hell z hz ξ
  obtain ⟨t, ht, htR, nQ, bq4⟩ := ad4B
    isOpen_ball hC' hpc hbc hcc hu2 (aOS.zero (ball z R) k)
    (fun i => (hgm i).restrict _) ayH aaj (mem_ball_self hR) hκ ad4W
  have htV : ball z t ⊆ V := ball_subset_closedBall.trans (htR.trans bXd)
  have hueq : u' =ᵐ[volume.restrict (ball z t)] u := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact cyu (htV hy)
  have r9W : aOS (ball z t) k u :=
    (nQ.of_le (by omega : k ≤ k + 2)).congr_ae hueq
  obtain ⟨s, hs, hst, ε, B, hε, hB, zQ⟩ :=
    r9W.ad4z isOpen_ball (mem_ball_self ht) hρ hρc
  exact ⟨s, hs, hst.trans (htV.trans hVU),
    r9W.restrict (ball_subset_closedBall.trans hst), ε, B, hε, hB, zQ⟩
end Poincare.Analysis.acI.aq7.Interior
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff ENNReal
namespace Poincare.Analysis.Sobolev.aPG
open Weak aOi Poincare.Analysis.Sobolev.Euclidean
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private theorem gi8 {O V : Set E} (hs : V ⊆ O)
    {a : E → Matrix (Fin d) (Fin d) ℝ} {p : Fin d → E → ℝ} {f : E → ℝ}
    (heq : ∀ φ : E → ℝ, Qj ℝ ∞ φ → Qf φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i, ∑ j, a x i j * p j x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, f x * φ x) :
    ∀ φ : E → ℝ, Qj ℝ ∞ φ → Qf φ → tsupport φ ⊆ V →
      (∫ x in V, ∑ i, ∑ j, a x i j * p j x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in V, f x * φ x := by
  intro φ hφ hc ht
  simpa only [Finset.sum_mul] using
    Poincare.Analysis.Elliptic.enZ hs
      (a := a) (q := p) (fun _ _ => rfl) (fun _ _ _ => rfl) heq φ hφ hc ht
omit [NeZero d] in
private theorem cqt {W O : Set E} (hWc : Ql (closure W))
    (hO : IsOpen O) (hs : O ⊆ W) {a v : E → ℝ} (ha : Qo a)
    (hv : MemLp v 2 (volume.restrict O)) :
    MemLp (fun x => a x * v x) 2 (volume.restrict O) := by
  obtain ⟨C, hC⟩ := hWc.exists_bound_of_continuousOn ha.continuousOn
  apply hv.of_le_mul (c := C) (ha.aestronglyMeasurable.mul hv.1)
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  simp only [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x (subset_closure (hs hx))) (norm_nonneg _)
omit [NeZero d] in
private theorem sfC {O : Set E} {a v : E → ℝ}
    (ha : Qo a) (hc : Qf a)
    (hv : MemLp v 2 (volume.restrict O)) :
    MemLp (fun x => a x * v x) 2 (volume.restrict O) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous ha
  apply hv.of_le_mul (c := C) (ha.aestronglyMeasurable.mul hv.1)
  exact Eventually.of_forall fun x => by
    simp only [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
private theorem aewy
    (B : apg d univ)
    {W V : Set E} (hW : IsOpen W) (hWc : Ql (closure W))
    (hV : IsOpen V) (hVc : Ql (closure V)) (hVW : closure V ⊆ W)
    {u f : E → ℝ} {p : Fin d → E → ℝ}
    (hu : aLR 2 u (acT d))
    (hf : MemLp f 2 (volume.restrict (W ∩ acT d)))
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict (acT d)))
    (hw : ∀ i, aaK i (p i) u (acT d))
    (heq : ∀ φ : E → ℝ, Qj ℝ ∞ φ → Qf φ →
      tsupport φ ⊆ W ∩ acT d →
      (∫ x in W ∩ acT d, ∑ i, ∑ j, B.a x i j * p j x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in W ∩ acT d, f x * φ x) :
    ac4 2 2 u (V ∩ acT d) := by
  have hWH := hW.inter ayw
  have hVH := hV.inter ayw
  have hsub : V ∩ acT d ⊆ W ∩ acT d :=
    inter_subset_inter_left _ (subset_closure.trans hVW)
  have hF (j : Fin d) : MemLp (fun x => ∑ i : Fin d, B.a x i j * p i x)
      2 (volume.restrict (W ∩ acT d)) :=
    memLp_finsetSum _ (fun i _ => cqt hWc hWH inter_subset_left
      (B.bxB i j).continuous
      ((hp i).mono_measure (Measure.restrict_mono_set volume inter_subset_right)))
  have heq' : ∀ φ : E → ℝ, Qj ℝ ∞ φ → Qf φ →
      tsupport φ ⊆ W ∩ acT d →
      (∫ x in W ∩ acT d, ∑ j : Fin d,
        (∑ i : Fin d, B.a x i j * p i x) *
          fderiv ℝ φ x (EuclideanSpace.single j 1)) =
        ∫ x in W ∩ acT d, f x * φ x := by
    intro φ hφ hc hs
    rw [← heq φ hφ hc hs]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [B.symm x j i]
  apply dN9.hE5 B hVH
    (hVc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left))
    (hu.1.1.mono_measure (Measure.restrict_mono_set volume inter_subset_right))
    (hf.mono_measure (Measure.restrict_mono_set volume hsub))
    (fun i => (hp i).mono_measure (Measure.restrict_mono_set volume inter_subset_right))
    (fun i => (hw i).restrict hVH inter_subset_right)
    (kTv B hW hV hVc hVW hu hf hp hw hF heq')
  exact gi8 hsub heq
theorem ul4
    (B : apg d univ)
    {V : Set E} (hV : IsOpen V) (hVc : Ql (closure V))
    {u f : E → ℝ} (hu0 : aLR 2 u (acT d))
    (hu2 : ac4 2 2 u (acT d)) (hf : awB 2 f (acT d))
    (heq : ∀ φ : E → ℝ, Qj ℝ ∞ φ → Qf φ →
      tsupport φ ⊆ acT d →
      (∫ x in acT d, ∑ i, ∑ j,
        B.a x i j * afg 2 j u (acT d) x *
          fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in acT d, f x * φ x) :
    ac4 3 2 u (V ∩ acT d) := by
  classical
  let H := acT d
  let p (i : Fin d) := afg 2 i u H
  let q (i j : Fin d) := afg 2 j (p i) H
  have hp (i : Fin d) : awB 2 (p i) H := (hu2.bO8 i).aDZ
  have hw (i : Fin d) : aaK i (p i) u H :=
    aMo hu2.aDZ i
  have hq (i j : Fin d) : MemLp (q i j) 2 (volume.restrict H) :=
    aXW (hp i) j
  have hwq (i j : Fin d) : aaK j (q i j) (p i) H :=
    aMo (hp i) j
  obtain ⟨W, hW, hVW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hVc
  obtain ⟨U, hU, hWU, hUc⟩ := exists_isOpen_superset_and_isCompact_closure hWc
  have hWsub : W ⊆ U := subset_closure.trans hWU
  have hUH : IsOpen (U ∩ H) := hU.inter ayw
  have hWH : IsOpen (W ∩ H) := hW.inter ayw
  have hVH : IsOpen (V ∩ H) := hV.inter ayw
  have h7y : Ql (closure (U ∩ H)) :=
    hUc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  have fGN : Ql (closure (V ∩ H)) :=
    hVc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  obtain ⟨χ, hχ, hχc, _, awy, _⟩ :=
    apg.bzR hWc hU hWU
  have huV : ac4 2 2 u (V ∩ H) :=
    hu2.mono_set (by norm_num) hVH inter_subset_right
  have hfV : awB 2 f (V ∩ H) :=
    awB.mono_set hVH inter_subset_right hf
  have hpV (i : Fin d) : p i =ᵐ[volume.restrict (V ∩ H)]
      afg 2 i u (V ∩ H) :=
    fKR (by norm_num) hVH inter_subset_right hu2.aDZ i
  have dkm : ∀ φ : E → ℝ, Qj ℝ ∞ φ → Qf φ →
      tsupport φ ⊆ V ∩ H →
      (∫ x in V ∩ H, ∑ i, ∑ j, B.a x i j * afg 2 j u (V ∩ H) x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in V ∩ H, f x * φ x := by
    intro φ hφ hc hs
    rw [← gi8 inter_subset_right heq φ hφ hc hs]
    apply integral_congr_ae
    filter_upwards [eventually_all.mpr hpV] with x hx
    simp only [← hx, p, H]
  apply dN9.aeww B hVH fGN huV hfV
    (heq := dkm)
  intro k hk
  obtain ⟨F, hF, hFeq⟩ : ∃ F : E → ℝ, MemLp F 2 (volume.restrict (U ∩ H)) ∧
      ∀ φ : E → ℝ, Qj ℝ ∞ φ → Qf φ → tsupport φ ⊆ U ∩ H →
        (∫ x in U ∩ H, ∑ i, ∑ j, B.a x i j * q k j x *
          fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in U ∩ H, F x * φ x := by
    refine ⟨_, nFE hUH h7y B.a B.bxB k
      (fun j => (hp j).1.mono_measure (Measure.restrict_mono_set volume inter_subset_right))
      (fun i j => (hq i j).mono_measure (Measure.restrict_mono_set volume inter_subset_right))
      (fun i j => (ern i j (hw i) (hw j) (hwq i j)).restrict hUH inter_subset_right)
      (hf.1.mono_measure (Measure.restrict_mono_set volume inter_subset_right))
      ((aXW hf k).mono_measure
        (Measure.restrict_mono_set volume inter_subset_right))
      ((aMo hf k).restrict hUH inter_subset_right)
      (gi8 inter_subset_right heq)⟩
  let v : E → ℝ := fun x => χ x * p k x
  let r (j : Fin d) (x : E) :=
    χ x * q k j x + fderiv ℝ χ x (EuclideanSpace.single j 1) * p k x
  have hv0 : aLR 2 v H :=
    sfD hu0 hu2 hχ hχc k hk
  have hr (j : Fin d) : MemLp (r j) 2 (volume.restrict H) :=
    (sfC hχ.continuous hχc (hq k j)).add
      (sfC ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hχc.fderiv_apply ℝ _) (hp k).1)
  have hwr (j : Fin d) : aaK j (r j) v H :=
    (hwq k j).bVZ ayw hχ
      ((hp k).1.locallyIntegrable (by norm_num)) ((hq k j).locallyIntegrable (by norm_num))
  have hvr := Poincare.Analysis.Elliptic.kLP
    (u := p k) (p := q k) hW (fun x hx => awy x (subset_closure hx))
  have aewz : ∀ φ : E → ℝ, Qj ℝ ∞ φ → Qf φ →
      tsupport φ ⊆ W ∩ H →
      (∫ x in W ∩ H, ∑ i, ∑ j, B.a x i j * r j x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in W ∩ H, F x * φ x := by
    intro φ hφ hc hs
    simpa only [Finset.sum_mul] using Poincare.Analysis.Elliptic.enZ
      (inter_subset_inter_left H hWsub) (a := B.a) (q := r)
      (fun _ _ => rfl) (fun j x hx => hvr.2 j hx.1) hFeq φ hφ hc hs
  have hv2 : ac4 2 2 v (V ∩ H) :=
    aewy B hW hWc hV hVc hVW hv0
      (hF.mono_measure (Measure.restrict_mono_set volume (inter_subset_inter_left H hWsub)))
      hr hwr aewz
  apply (bu0 (by norm_num) hVH (v := afg 2 k u (V ∩ H)) ?_).mp hv2
  filter_upwards [hpV k, ae_restrict_mem hVH.measurableSet] with x hx hxV
  change χ x * p k x = _
  rw [awy x (subset_closure (hVW (subset_closure hxV.1))), one_mul, hx]
end Poincare.Analysis.Sobolev.aPG
end
end
section
noncomputable section
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency false
open PoincareMT Filter
open scoped ContDiff Topology
namespace Poincare.Geometry.avP.aIX
private abbrev E (k : ℕ) := Qa ℝ (Fin k)
variable {m n : ℕ} {g : RiemannianMetric n (E n)} {h : RiemannianMetric m (E m)}
theorem g7b (D : aO g) (D' : aO h)
    {F : E m → E n} {x : E m} (hF : Qn ℝ ∞ F x) (u v : E m) :
    Qn ℝ ∞ (fun y => ayE D D' F y u v) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) x := hF.fderiv_right (by simp)
  have hdd : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ F)) x := hd.fderiv_right (by simp)
  have hΓ := D.bEz.contDiffAt.comp x hF
  have hΓ' := D'.bEz.contDiffAt (x := x)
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
    (hV : Je ℝ V x) (hW : Je ℝ W x) (u : E m) :
    awK D F (fun y => V y + W y) x u =
      awK D F V x u + awK D F W x u := by
  simp only [awK, fderiv_fun_add hV hW, add_apply, map_add]
  abel
theorem syG
    (D : aO g) (D' : aO h)
    {F : E m → E n} {x : E m} (hF : ∀ᶠ y in 𝓝 x, Qn ℝ ∞ F y)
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
  have hT : Qn ℝ ∞ (fun y => fderiv ℝ F y w) x :=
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
    v z (D'.ajw x u w)
  change g.inner (F x)
      (awK D F (fun y => ayE D D' F y v z) x u)
      (fderiv ℝ F x w) =
    -g.inner (F x) (ayE D D' F x v z)
      (a5a D F x u w - fderiv ℝ F x (D'.ajw x u w))
  rw [map_sub, hn, sub_zero]
  linarith
private theorem kHQ
    (D : aO g) (D' : aO h)
    {F : E m → E n} {Y : E m → E m} {x : E m}
    (hF : Qn ℝ ∞ F x)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (hY : Je ℝ Y x) (u w : E m) :
    g.inner (F x)
      (awK D F (fun y => fderiv ℝ F y (Y y)) x u)
      (fderiv ℝ F x w) = h.inner x (D'.connection Y x u) w := by
  have hn := c7o D D' hF d7 u (Y x) w
  rw [kHR D D' hF hY,
    map_sub, sub_apply, ← d7.self_of_nhds] at hn
  linarith
private theorem g7c
    (D : aO g) (D' : aO h)
    {F : E m → E n} {x : E m} (hF : ∀ᶠ y in 𝓝 x, Qn ℝ ∞ F y)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (u v z w : E m) :
    g.inner (F x)
        (awK D F
          (fun y => awK D F (fun q => fderiv ℝ F q z) y v) x u)
        (fderiv ℝ F x w) =
      h.inner x (D'.connection (fun y => D'.ajw y v z) x u) w -
        g.inner (F x) (ayE D D' F x v z)
          (ayE D D' F x u w) := by
  have hFx := hF.self_of_nhds
  have hC : Qj ℝ ∞ (fun y => D'.ajw y v z) :=
    (D'.bEz.clm_apply contDiff_const).clm_apply contDiff_const
  have hT : Qn ℝ ∞ (fun y => fderiv ℝ F y (D'.ajw y v z)) x :=
    (hFx.fderiv_right (by simp)).clm_apply hC.contDiffAt
  have hB := g7b D D' hFx v z
  have he : (fun y => awK D F (fun q => fderiv ℝ F q z) y v) =ᶠ[𝓝 x]
      fun y => fderiv ℝ F y (D'.ajw y v z) +
        ayE D D' F y v z := by
    filter_upwards [hF] with y hy
    rw [djL D hy]
    unfold ayE
    abel
  rw [kHO D F he, kHP D F
    (hT.differentiableAt (by simp)) (hB.differentiableAt (by simp)),
    map_add, add_apply, kHQ D D' hFx d7
      (hC.differentiable (by simp) x),
    syG D D' hF d7]
  rfl
theorem g7d (D : aO g) (D' : aO h)
    {F : E m → E n} {x : E m} (hF : ∀ᶠ y in 𝓝 x, Qn ℝ ∞ F y)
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
  have hC (a b : E m) : Qj ℝ ∞ (fun y => D'.ajw y a b) :=
    (D'.bEz.clm_apply contDiff_const).clm_apply contDiff_const
  have hs : D'.curvature x u v z =
      D'.connection (fun y => D'.ajw y v z) x u -
        D'.connection (fun y => D'.ajw y u z) x v := by
    rw [D'.buP ((hC v z).differentiable (by simp) x),
      D'.buP ((hC u z).differentiable (by simp) x)]
    exact D'.bZJ x u v z
  have hT : Qn ℝ ∞ (fun y => fderiv ℝ F y z) x :=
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
end Poincare.Geometry.avP.aIX
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {m : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin (m + 1))) M]
  [Qe (𝓡 (m + 1)) ∞ M]
  {g : RiemannianMetric (m + 1) M}
theorem nNP
    (D : aO g) (x : M) (K : ℝ) (hK : 0 ≤ K)
    (hsec : ∀ v w : Qb (𝓡 (m + 1)) x,
      -K ≤ D.oH x v w)
    (N : Qb (𝓡 (m + 1)) x) (hN : g.inner x N N = 1) :
    2 * D.e4 x N N ≤ D.aF x + (m : ℝ) ^ 2 * K := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 (m + 1)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 (m + 1)) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin (m + 1)))
      (Qb (𝓡 (m + 1))) x
  have hdim : Module.finrank ℝ (Qb (𝓡 (m + 1)) x) =
      Fintype.card (Option (Fin m)) := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin (m + 1))),
      finrank_euclideanSpace]
    simp
  have af9 : Orthonormal ℝ
      (({none} : Set (Option (Fin m))).domRestrict (fun _ => N)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := by
      apply Subtype.ext
      have hi : i.val = none := Set.mem_singleton_iff.mp i.property
      have hj : j.val = none := Set.mem_singleton_iff.mp j.property
      exact hi.trans hj.symm
    subst j
    simp only
    exact hN
  obtain ⟨B, hB⟩ := af9.exists_orthonormalBasis_extension_of_card_eq hdim
  have hB0 : B none = N := hB none (by simp)
  have hzero : D.jW x N N N N = 0 := by
    have hz := D.awa x N N N N
    linarith
  have asQ : D.e4 x N N =
      ∑ i : Fin m, D.jW x N (B (some i)) N (B (some i)) := by
    have ht := bRM
      (D.a3N x N N) (g.orthonormalBasis x) B
    simp only [bEt] at ht
    simp_rw [← D.d2K x N] at ht
    simpa only [e4, Fintype.sum_option, hB0, hzero, zero_add] using ht
  have htrace :
      (∑ i : Fin m, ∑ j : Fin m,
        D.jW x (B (some i)) (B (some j))
          (B (some i)) (B (some j))) =
        D.aF x - 2 * D.e4 x N N := by
    have hs := D.e8P x B
    simp only [Fintype.sum_option, hB0, hzero, zero_add,
      Finset.sum_add_distrib] at hs
    simp_rw [← D.d2K x N] at hs
    rw [← asQ] at hs
    linarith
  have hinner (i j : Option (Fin m)) :
      g.inner x (B i) (B j) = if i = j then 1 else 0 := B.inner_eq_ite i j
  have hterm (i j : Fin m) : -K ≤
      D.jW x (B (some i)) (B (some j))
        (B (some i)) (B (some j)) := by
    by_cases hij : i = j
    · subst j
      have hz := D.awa x
        (B (some i)) (B (some i)) (B (some i)) (B (some i))
      linarith
    · have hs := hsec (B (some i)) (B (some j))
      simpa [oH, hinner, hij] using hs
  have jG : -(m : ℝ) ^ 2 * K ≤
      ∑ i : Fin m, ∑ j : Fin m,
        D.jW x (B (some i)) (B (some j))
          (B (some i)) (B (some j)) := by
    calc
      -(m : ℝ) ^ 2 * K = ∑ _i : Fin m, ∑ _j : Fin m, -K := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  rw [htrace] at jG
  linarith
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
theorem urK {circumference : ℝ}
    (C : oY.a37 circumference) (f : aW → C.Point)
    (L : aW → ℝ) (hL : Qo L)
    (hquot : ∀ p ∈ pJ, C.quotient (L p) = f p)
    (L1 : ℝ → ℝ) (hL1 : Qo L1)
    (j4 : ∀ x ∈ Icc (0 : ℝ) c9,
      C.quotient (L1 x) = f (g8 x 1)) :
    ∃ k : ℤ, ∀ x ∈ Icc (0 : ℝ) c9,
      L (g8 x 1) = L1 x + k * circumference := by
  have hP : 0 ≤ c9 := by unfold c9; positivity
  have hd : ((L (g8 0 1) - L1 0 : ℝ) : Jd circumference) = 0 := by
    rw [AddCircle.coe_sub]
    apply sub_eq_zero.mpr
    exact (hquot _ ⟨le_rfl, hP, zero_le_one, le_rfl⟩).trans
      (j4 0 ⟨le_rfl, hP⟩).symm
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff circumference).mp hd
  have hdiff := urz C f L hL hquot
    (by norm_num : (1 : ℝ) ∈ Icc 0 1) L1 hL1 j4
  refine ⟨k, fun x hx => ?_⟩
  rw [hdiff x hx, ← hk]
  simp only [zsmul_eq_mul]
theorem urL {circumference : ℝ}
    (C : oY.a37 circumference) (f : aW → C.Point)
    (L : aW → ℝ) (hL : Qo L)
    (hquot : ∀ p ∈ pJ, C.quotient (L p) = f p)
    (aDY : ∀ s ∈ Icc (0 : ℝ) 1,
      f (g8 c9 s) = f (g8 0 s))
    {D : ℝ} (hbase : L (g8 c9 0) = L (g8 0 0) + D) :
    ∀ s ∈ Icc (0 : ℝ) 1,
      L (g8 c9 s) = L (g8 0 s) + D := by
  have hP : 0 ≤ c9 := by unfold c9; positivity
  have hq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (L (g8 c9 s) : Jd circumference) =
        (L (g8 0 s) : Jd circumference) :=
    (hquot _ ⟨hP, le_rfl, hs.1, hs.2⟩).trans
      ((aDY s hs).trans (hquot _ ⟨le_rfl, hP, hs.1, hs.2⟩).symm)
  have hD : (D : Jd circumference) = 0 := by
    have hh := hq 0 ⟨le_rfl, zero_le_one⟩
    rw [hbase, AddCircle.coe_add] at hh
    exact add_left_cancel (hh.trans (add_zero _).symm)
  let R : ℝ → ℝ := fun s => projIcc (0 : ℝ) 1 (by norm_num) s
  have hR : Qo R := continuous_subtype_val.comp continuous_projIcc
  have guI (s : ℝ) : R s ∈ Icc (0 : ℝ) 1 :=
    (projIcc (0 : ℝ) 1 zero_le_one s).property
  have hR0 : R 0 = 0 := congrArg Subtype.val
    (projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩))
  have hright : Qo (fun s : ℝ => g8 c9 (R s)) := by
    unfold g8
    fun_prop
  have hleft : Qo (fun s : ℝ => g8 0 (R s)) := by
    unfold g8
    fun_prop
  have heq := (AddCircle.isCoveringMap_coe circumference).eq_of_comp_eq
    (hL.comp hright) ((hL.comp hleft).add continuous_const)
    (show (fun s : ℝ => (L (g8 c9 (R s)) : AddCircle circumference)) =
      (fun s : ℝ => ((L (g8 0 (R s)) + D : ℝ) : Jd circumference)) from by
        funext s
        rw [AddCircle.coe_add, hD, add_zero]
        exact hq (R s) (guI s))
    0 (by simpa only [Function.comp_apply, Pi.add_apply, hR0] using hbase)
  intro s hs
  simpa only [Function.comp_apply, Pi.add_apply, R,
    projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) hs, Subtype.coe_mk] using congrFun heq s
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem uuL (g : RiemannianMetric n M)
    (f : aW → M) (z : aW) {r : ℝ} (hr : 0 < r) :
    abV g f z ≤
      (r * xZ g f z 0 0 + r⁻¹ * xZ g f z 1 1) / 2 := by
  have h00 := bZU g f z 0
  have h11 := bZU g f z 1
  have hprod : (r * xZ g f z 0 0) * (r⁻¹ * xZ g f z 1 1) =
      xZ g f z 0 0 * xZ g f z 1 1 := by
    calc
      _ = (r * r⁻¹) * (xZ g f z 0 0 * xZ g f z 1 1) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hr.ne', one_mul]
  unfold abV
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [max_le_iff]
  refine ⟨sq_nonneg _, ?_⟩
  rw [Matrix.det_fin_two, d3x g f z 1 0]
  nlinarith [sq_nonneg (r * xZ g f z 0 0 - r⁻¹ * xZ g f z 1 1),
    sq_nonneg (xZ g f z 0 1)]
theorem agw.oug
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
    (A : agw g c0 c1) {r : ℝ} (hr : 0 < r)
    (hE : IntegrableOn (fun p => (r * xZ g A.map p 0 0 +
      r⁻¹ * xZ g A.map p 1 1) / 2) pJ volume) :
    A.area ≤ ∫ p in pJ,
      (r * xZ g A.map p 0 0 + r⁻¹ * xZ g A.map p 1 1) / 2 := by
  unfold agw.area cfH
  exact setIntegral_mono_on A.a2y hE cZR
    (fun p _ => uuL g A.map p hr)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
section uck
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Set.Icc a b)}
noncomputable def bLC {circumference : ℝ}
    (P : oY.ac5 F circumference)
    (c0 c1 : ℝ → ℝ → P.charts.Point) (t : ℝ) : ℝ :=
  aMt (P.flow.metric t) (fun x => c0 x t) (fun x => c1 x t)
structure jua (G : bbY F)
    {circumference : ℝ} (h : 0 < circumference)
    (c0 c1 : ℝ → ℝ → (G.product circumference h).charts.Point) : Prop where
  nonempty : ∀ t ∈ Set.Icc a b,
    Nonempty (agw ((G.product circumference h).flow.metric t)
      (fun x => c0 x t) (fun x => c1 x t))
  bounded_below : ∀ t ∈ Set.Icc a b,
    BddBelow (eqN ((G.product circumference h).flow.metric t)
      (fun x => c0 x t) (fun x => c1 x t))
  nonnegative : ∀ t ∈ Set.Icc a b,
    0 <= bLC (G.product circumference h) c0 c1 t
  continuous : Qh (bLC (G.product circumference h) c0 c1)
    (Set.Icc a b)
  forward : ∀ t ∈ Set.Ico a b,
    czQ (bLC (G.product circumference h) c0 c1)
      (((2 : ℝ) * n - 1) * dPH F t *
        bLC (G.product circumference h) c0 c1 t) t
  exponential : ∀ s t : ℝ, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s <= t →
    bLC (G.product circumference h) c0 c1 t <=
      Real.exp (((2 : ℝ) * n - 1) * G.K0 * (t - s)) *
        bLC (G.product circumference h) c0 c1 s
structure h6q (G : bbY F) : Prop where
  odP : ∀ t ∈ Set.Icc a b,
    BddAbove (Set.range (fun x : M => (F.connection t).iQ x))
  ucl : ∀ t ∈ Set.Icc a b, 0 <= dPH F t
  bdC : Qh (dPH F) (Set.Icc a b)
  curves : ∀ circumference (h : 0 < circumference),
    ∀ c0 c1 : ℝ → ℝ → (G.product circumference h).charts.Point,
      akG (G.product circumference h).flow c0 (Set.Icc a b) →
      akG (G.product circumference h).flow c1 (Set.Icc a b) →
      aKM (G.product circumference h) (fun x => c0 x a) a →
      aKM (G.product circumference h) (fun x => c1 x a) a →
      (∃ L : cPI (G.product circumference h) (fun x => c0 x a),
        L.degree = 1) →
      (∃ L : cPI (G.product circumference h) (fun x => c1 x a),
        L.degree = 1) →
      agw ((G.product circumference h).flow.metric a)
        (fun x => c0 x a) (fun x => c1 x a) →
      jua G h c0 c1
def h5d {circumference : ℝ}
    (P : oY.ac5 F circumference) (t : ℝ) : Prop :=
  ∀ (c0 c1 : ℝ → P.charts.Point) (A : agw (P.flow.metric t) c0 c1),
    0 <= A.area ∧
      ∃ B : agw (F.metric t) (fun x => (c0 x).1) (fun x => (c1 x).1),
        B.map = (fun z => (A.map z).1) ∧
        B.area = fec P t A ∧ 0 <= B.area ∧ B.area <= A.area
end uck
section k6u
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
structure k3e {circumference : ℝ}
    (P : oY.ac5 F circumference) (t : ℝ)
    {c0 c1 : ℝ → P.charts.Point} (A : agw (P.flow.metric t) c0 c1)
    (ad9 agM : yW (M := M)) : Prop where
  forward : ∀ eta : ℝ, 0 < eta → ∀ D0 : aok (F.metric t) ad9,
    ∃ D1 : aok (F.metric t) agM,
      D1.area <= D0.area + fec P t A + eta
  reverse : ∀ eta : ℝ, 0 < eta → ∀ D1 : aok (F.metric t) agM,
    ∃ D0 : aok (F.metric t) ad9,
      D0.area <= D1.area + fec P t A + eta
  infimum : Nonempty (aok (F.metric t) ad9) →
    Nonempty (aok (F.metric t) agM) →
      |als (F.metric t) agM - als (F.metric t) ad9| <=
        fec P t A
def d51 {circumference : ℝ}
    (P : oY.ac5 F circumference) (t : ℝ) : Prop :=
  ∀ (c0 c1 : ℝ → P.charts.Point) (A : agw (P.flow.metric t) c0 c1)
    (ad9 agM : yW (M := M)),
      (∀ x, qo ad9 x = (c0 x).1) →
      (∀ x, qo agM x = (c1 x).1) →
        k3e P t A ad9 agM
end k6u
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
structure k6s (g : RiemannianMetric 3 M)
    (D : aO g) : Prop where
  ucf : ∀ gamma : yW (M := M), ∀ N : ℕ, 0 < N →
    ∃ polygon : aO2 g D N,
      csF gamma polygon ∧ Nonempty (eqS polygon)
  k6o : ∀ N : ℕ, 0 < N → ∀ polygon : aO2 g D N,
    dmo polygon = ∑ j : Fin N, agY N * (polygon.side j).speed
  ucg : ∀ X : Set (yW (M := M)), Ql X →
    ∀ zeta : ℝ, 0 < zeta → ∃ N0 : ℕ, 0 < N0 ∧
      ∀ N : ℕ, N0 ≤ N → ∀ gamma : yW (M := M), gamma ∈ X →
        ∃ polygon : aO2 g D N,
          csF gamma polygon ∧
          (∀ other : aO2 g D N, csF gamma other →
            ∀ x, other.map x = polygon.map x) ∧
          Nonempty (eqS polygon) ∧
          (0 ≤ ayZ g gamma - dmo polygon ∧
            ayZ g gamma - dmo polygon < zeta) ∧
          ∃ A : agw g (qo gamma) polygon.map,
            eqT A ∧ eqU D A ∧
              0 ≤ A.area ∧ A.area < zeta
  h5e : ∀ Gamma : Qx abk (yW (M := M)),
    a0w Gamma → ∀ zeta : ℝ, 0 < zeta →
      ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
        ∃ A : feb g D Gamma zeta, A.count = N
variable {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
structure dPD (G : bbY F)
    {Gamma : Qx abk (yW (M := M))}
    {zeta : ℝ} (C : bmm G Gamma zeta) : Prop where
  fIs : ∀ circumference (h : 0 < circumference), ∀ z : abk,
    dlE (G.product circumference h).flow
      ((C.solutions circumference h).curve z) b G.K0 G.K1 G.K2
structure ots (G : bbY F)
    (Gamma : Qx abk (yW (M := M)))
    (zeta : ℝ) (N : ℕ) where
  raw : feb (F.metric a) (F.connection a) Gamma zeta
  count_eq : raw.count = N
  family : bmm G Gamma zeta
  uce : family.approximation = raw.tou9
  estimates : dPD G family
def jul (F : bY 3 M (Set.Icc a b))
    (G : bbY F) : Prop :=
  ∀ Gamma : Qx abk (yW (M := M)),
    a0w Gamma → ∀ zeta : ℝ, 0 < zeta →
      ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
        Nonempty (ots G Gamma zeta N)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Set.Icc a b)}
  {circumference : ℝ} (P : oY.ac5 F circumference)
theorem otL
    (t : ℝ) (f : aW → P.charts.Point) (z : aW)
    (hf : Qr (𝓡 2) (𝓡 (n + 1)) f z) :
    abV (F.metric t) (fun w => (f w).1) z ≤
      abV (P.flow.metric t) f z := by
  let := P.charts.chartedSpace
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 1) : P.circle.Point → Type _) :=
    ⟨P.circle.abN.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 (n + 1)) : P.charts.Point → Type _) :=
    ⟨(P.flow.metric t).toRiemannianMetric⟩
  let hfst : Qv (𝓡 (n + 1)) (𝓡 n) ∞
      (Prod.fst : P.charts.Point → M) :=
    contMDiff_fst.comp P.charts.aI7
  have hcomp (i : Fin 2) :
      mfderiv (𝓡 2) (𝓡 n) (fun w => (f w).1) z
          (EuclideanSpace.basisFun (Fin 2) ℝ i) =
        (P.charts.split (f z)
          (mfderiv (𝓡 2) (𝓡 (n + 1)) f z
            (EuclideanSpace.basisFun (Fin 2) ℝ i))).1 := by
    have h := mfderiv_comp_apply (f := f) (g := (Prod.fst : P.charts.Point → M))
      z (hfst.mdifferentiableAt (by simp)) hf
        (EuclideanSpace.basisFun (Fin 2) ℝ i)
    rw [P.charts.bmo]
    simpa +instances only [Function.comp_def] using h
  let e (i : Fin 2) : Qb (𝓡 (n + 1)) (f z) :=
    mfderiv (𝓡 2) (𝓡 (n + 1)) f z (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let b00 : ℝ := (F.metric t).inner (f z).1 (P.charts.split (f z) (e 0)).1
      (P.charts.split (f z) (e 0)).1
  let b01 : ℝ := (F.metric t).inner (f z).1 (P.charts.split (f z) (e 0)).1
      (P.charts.split (f z) (e 1)).1
  let b11 : ℝ := (F.metric t).inner (f z).1 (P.charts.split (f z) (e 1)).1
      (P.charts.split (f z) (e 1)).1
  let s00 : ℝ := P.circle.abN.inner (f z).2
      (P.charts.split (f z) (e 0)).2 (P.charts.split (f z) (e 0)).2
  let s01 : ℝ := P.circle.abN.inner (f z).2
      (P.charts.split (f z) (e 0)).2 (P.charts.split (f z) (e 1)).2
  let s11 : ℝ := P.circle.abN.inner (f z).2
      (P.charts.split (f z) (e 1)).2 (P.charts.split (f z) (e 1)).2
  have h5p : 0 ≤ b00 := by
    exact (F.metric t).toRiemannianMetric.toCore (f z).1 |>.re_inner_nonneg _
  have h5q : 0 ≤ b11 := by
    exact (F.metric t).toRiemannianMetric.toCore (f z).1 |>.re_inner_nonneg _
  have eqV : 0 ≤ s00 := by
    exact P.circle.abN.toRiemannianMetric.toCore (f z).2 |>.re_inner_nonneg _
  have eqW : 0 ≤ s11 := by
    exact P.circle.abN.toRiemannianMetric.toCore (f z).2 |>.re_inner_nonneg _
  have k6B : b01 ^ 2 ≤ b00 * b11 := by
    dsimp [b00, b01, b11]
    change (inner ℝ (P.charts.split (f z) (e 0)).1
        (P.charts.split (f z) (e 1)).1) ^ 2 ≤
      inner ℝ (P.charts.split (f z) (e 0)).1
        (P.charts.split (f z) (e 0)).1 *
      inner ℝ (P.charts.split (f z) (e 1)).1
        (P.charts.split (f z) (e 1)).1
    simpa only [pow_two] using real_inner_mul_inner_self_le
      (P.charts.split (f z) (e 0)).1 (P.charts.split (f z) (e 1)).1
  have otB : s01 ^ 2 ≤ s00 * s11 := by
    dsimp [s00, s01, s11]
    change (inner ℝ (P.charts.split (f z) (e 0)).2
        (P.charts.split (f z) (e 1)).2) ^ 2 ≤
      inner ℝ (P.charts.split (f z) (e 0)).2
        (P.charts.split (f z) (e 0)).2 *
      inner ℝ (P.charts.split (f z) (e 1)).2
        (P.charts.split (f z) (e 1)).2
    simpa only [pow_two] using real_inner_mul_inner_self_le
      (P.charts.split (f z) (e 0)).2 (P.charts.split (f z) (e 1)).2
  have k6I : xZ (F.metric t) (fun w => (f w).1) z 0 0 = b00 := by
    simp only [xZ]
    change (F.metric t).inner (f z).1
        (mfderiv (𝓡 2) (𝓡 n) (fun w => (f w).1) z
          (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (mfderiv (𝓡 2) (𝓡 n) (fun w => (f w).1) z
          (EuclideanSpace.basisFun (Fin 2) ℝ 0)) = b00
    rw [hcomp 0]
  have k6J : xZ (F.metric t) (fun w => (f w).1) z 0 1 = b01 := by
    simp only [xZ]
    change (F.metric t).inner (f z).1
        (mfderiv (𝓡 2) (𝓡 n) (fun w => (f w).1) z
          (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (mfderiv (𝓡 2) (𝓡 n) (fun w => (f w).1) z
          (EuclideanSpace.basisFun (Fin 2) ℝ 1)) = b01
    rw [hcomp 0, hcomp 1]
  have k2P : xZ (F.metric t) (fun w => (f w).1) z 1 1 = b11 := by
    simp only [xZ]
    change (F.metric t).inner (f z).1
        (mfderiv (𝓡 2) (𝓡 n) (fun w => (f w).1) z
          (EuclideanSpace.basisFun (Fin 2) ℝ 1))
        (mfderiv (𝓡 2) (𝓡 n) (fun w => (f w).1) z
          (EuclideanSpace.basisFun (Fin 2) ℝ 1)) = b11
    rw [hcomp 1]
  have gtX : xZ (P.flow.metric t) f z 0 0 = b00 + s00 := by
    simp [xZ, e, b00, s00, P.ahN]
  have d6n : xZ (P.flow.metric t) f z 0 1 = b01 + s01 := by
    simp [xZ, e, b01, s01, P.ahN]
  have uc3 : xZ (P.flow.metric t) f z 1 1 = b11 + s11 := by
    simp [xZ, e, b11, s11, P.ahN]
  have hdet :
      Matrix.det (xZ (F.metric t) (fun w => (f w).1) z) ≤
        Matrix.det (xZ (P.flow.metric t) f z) := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    rw [d3x (F.metric t) (fun w => (f w).1) z 1 0]
    rw [d3x (P.flow.metric t) f z 1 0]
    rw [k6I, k2P, k6J, gtX, uc3, d6n]
    simpa only [pow_two] using
      (ucG h5p h5q eqV eqW k6B otB)
  unfold abV
  exact Real.sqrt_le_sqrt (max_le_max (le_refl _) hdet)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PoincareMT
theorem uQ7
    {X : Type*} [Qc X]
    (abp : ∀ x : X, ∃ C : Ja ℝ X, x ∈ C.target)
    {f : ℝ → X} {a b : ℝ} (hf : Qh f (Icc a b))
    (hinj : InjOn f (Icc a b)) : IsOpen (f '' Ioo a b) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨C, hC⟩ := abp (f t)
  have hft : Jc f t :=
    (hf t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have iJ : Ioo a b ∩ f ⁻¹' C.target ∈ 𝓝 t :=
    inter_mem (Ioo_mem_nhds ht.1 ht.2) (hft.preimage_mem_nhds (C.open_target.mem_nhds hC))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp iJ
  let u := t - r / 2
  let v := t + r / 2
  have hut : u < t := by dsimp only [u]; linarith
  have htv : t < v := by dsimp only [v]; linarith
  have huv : u < v := hut.trans htv
  have hlocal : Icc u v ⊆ Ioo a b ∩ f ⁻¹' C.target := by
    intro s hs
    apply hball
    rw [mem_ball, Real.dist_eq, abs_lt]
    dsimp only [u, v] at hs
    constructor <;> linarith [hs.1, hs.2]
  let g : ℝ → ℝ := C.symm ∘ f
  have hg : Qh g (Icc u v) := C.continuousOn_symm.comp
    (hf.mono (fun s hs => Ioo_subset_Icc_self (hlocal hs).1)) (fun s hs => (hlocal hs).2)
  have hginj : InjOn g (Icc u v) := by
    intro s hs w hw hsw
    apply hinj (Ioo_subset_Icc_self (hlocal hs).1) (Ioo_subset_Icc_self (hlocal hw).1)
    exact C.symm.injOn (hlocal hs).2 (hlocal hw).2 hsw
  have hopen : IsOpen (g '' Ioo u v) := by
    rcases hg.strictMonoOn_of_injOn_Icc' huv.le hginj with hm | hm
    · rw [hg.image_Ioo_of_strictMonoOn huv.le hm]
      exact isOpen_Ioo
    · rw [hg.image_Ioo_of_strictAntiOn huv.le hm]
      exact isOpen_Ioo
  have hsource : g '' Ioo u v ⊆ C.source := by
    rintro _ ⟨s, hs, rfl⟩
    exact C.map_target (hlocal (Ioo_subset_Icc_self hs)).2
  have bV1 := (C.isOpen_image_of_subset_source hopen hsource).mem_nhds
    (show f t ∈ C '' (g '' Ioo u v) from
      ⟨g t, ⟨t, ⟨hut, htv⟩, rfl⟩, C.right_inv hC⟩)
  apply mem_of_superset bV1
  rintro _ ⟨z, ⟨s, hs, rfl⟩, rfl⟩
  exact ⟨s, (hlocal (Ioo_subset_Icc_self hs)).1,
    (C.right_inv (hlocal (Ioo_subset_Icc_self hs)).2).symm⟩
theorem oIY
    {X : Type*} [Qc X] [T2Space X]
    (abp : ∀ x : X, ∃ C : Ja ℝ X, x ∈ C.target)
    {f : ℝ → X} {a b : ℝ} (hab : a < b)
    (hf : Qh f (Icc a b)) (hinj : InjOn f (Icc a b)) :
    IsClosed (f '' Icc a b) ∧ closure (interior (f '' Icc a b)) = f '' Icc a b ∧
      frontier (f '' Icc a b) ⊆ {f a, f b} := by
  have hclosed := (isCompact_Icc.image_of_continuousOn hf).isClosed
  have hopen := uQ7 abp hf hinj
  have hdense : closure (f '' Ioo a b) = f '' Icc a b := by
    apply Subset.antisymm (closure_minimal (image_mono Ioo_subset_Icc_self) hclosed)
    have h := (show ContinuousOn f (closure (Ioo a b)) by rwa [closure_Ioo hab.ne]).image_closure
    rwa [closure_Ioo hab.ne] at h
  have hint : f '' Ioo a b ⊆ interior (f '' Icc a b) :=
    interior_maximal (image_mono Ioo_subset_Icc_self) hopen
  refine ⟨hclosed, Subset.antisymm hclosed.closure_interior_subset ?_, ?_⟩
  · simpa only [hdense] using closure_mono hint
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := hclosed.frontier_subset hx
    rcases eq_or_lt_of_le ht.1 with h | ha
    · exact Or.inl (congrArg f h.symm)
    rcases eq_or_lt_of_le ht.2 with h | hb
    · exact Or.inr (congrArg f h)
    exact False.elim (hx.2 (hint ⟨t, ⟨ha, hb⟩, rfl⟩))
theorem oIZ
    {X : Type*} [Qc X] [T2Space X]
    (abp : ∀ x : X, ∃ C : Ja ℝ X, x ∈ C.target)
    {f : ℝ → X} {a b : ℝ} (hab : a < b)
    (hf : Qh f (Icc a b)) (hinj : InjOn f (Icc a b)) :
    f a ∉ interior (f '' Icc a b) := by
  intro aRV
  obtain ⟨C, hC⟩ := abp (f a)
  have iJ : f ⁻¹' C.target ∈ 𝓝[Icc a b] a :=
    (hf a ⟨le_rfl, hab.le⟩).preimage_mem_nhdsWithin (C.open_target.mem_nhds hC)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp iJ
  let d := min r (b - a) / 2
  let u := a + d
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdr : d < r := by dsimp only [d]; linarith [min_le_left r (b - a)]
  have hdb : d < b - a := by dsimp only [d]; linarith [min_le_right r (b - a)]
  have hau : a < u := by dsimp only [u]; linarith
  have hub : u < b := by dsimp only [u]; linarith
  have hlocal : Icc a u ⊆ f ⁻¹' C.target := by
    intro t ht
    apply hball
    refine ⟨?_, ht.1, ht.2.trans hub.le⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    dsimp only [u] at ht
    constructor <;> linarith [ht.1, ht.2]
  let g : ℝ → ℝ := C.symm ∘ f
  have hg : Qh g (Icc a u) := C.continuousOn_symm.comp
    (hf.mono (Icc_subset_Icc le_rfl hub.le)) hlocal
  have hginj : InjOn g (Icc a u) := by
    intro s hs t ht hst
    apply hinj (Icc_subset_Icc le_rfl hub.le hs) (Icc_subset_Icc le_rfl hub.le ht)
    exact C.symm.injOn (hlocal hs) (hlocal ht) hst
  have acH := (isCompact_Icc.image_of_continuousOn
    (hf.mono (Icc_subset_Icc hau.le le_rfl))).isClosed
  have uQ8 : f a ∉ f '' Icc u b := by
    rintro ⟨t, ht, hta⟩
    have heq := hinj ⟨hau.le.trans ht.1, ht.2⟩ ⟨le_rfl, hab.le⟩ hta
    subst t
    exact hau.not_ge ht.1
  let O := interior (f '' Icc a b) ∩ C.target ∩ (f '' Icc u b)ᶜ
  have hO : IsOpen O := (isOpen_interior.inter C.open_target).inter acH.isOpen_compl
  have haO : f a ∈ O := ⟨⟨aRV, hC⟩, uQ8⟩
  have hsource : O ⊆ C.target := fun _ hx => hx.1.2
  have hopen := C.isOpen_image_symm_of_subset_target hO hsource
  have hgO : g a ∈ C.symm '' O := ⟨f a, haO, rfl⟩
  have aAW : ∀ z ∈ C.symm '' O, ∃ t ∈ Icc a u, g t = z := by
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨t, ht, rfl⟩ := interior_subset hx.1.1
    have htu : t < u := by
      by_contra! h
      exact hx.2 ⟨t, ⟨h, ht.2⟩, rfl⟩
    exact ⟨t, ⟨ht.1, htu.le⟩, rfl⟩
  rcases hg.strictMonoOn_of_injOn_Icc' hau.le hginj with hm | hm
  · have hsubset : C.symm '' O ⊆ Ici (g a) := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := aAW z hz
      exact hm.monotoneOn ⟨le_rfl, hau.le⟩ ht ht.1
    have h := interior_mono hsubset (hopen.interior_eq.symm ▸ hgO)
    simp only [interior_Ici, mem_Ioi, lt_self_iff_false] at h
  · have hsubset : C.symm '' O ⊆ Iic (g a) := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := aAW z hz
      exact hm.antitoneOn ⟨le_rfl, hau.le⟩ ht ht.1
    have h := interior_mono hsubset (hopen.interior_eq.symm ▸ hgO)
    simp only [interior_Iic, mem_Iio, lt_self_iff_false] at h
theorem uQ9
    {X : Type*} [Qc X] [T2Space X]
    (abp : ∀ x : X, ∃ C : Ja ℝ X, x ∈ C.target)
    {f : ℝ → X} {a b : ℝ} (hab : a < b)
    (hf : Qh f (Icc a b)) (hinj : InjOn f (Icc a b)) :
    frontier (f '' Icc a b) = {f a, f b} := by
  have hreg := oIY abp hab hf hinj
  apply Subset.antisymm hreg.2.2
  have ha := oIZ abp hab hf hinj
  have ano : (fun t : ℝ => f (-t)) '' Icc (-b) (-a) = f '' Icc a b := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp only [neg_neg]⟩
  have hmaps : MapsTo (fun t : ℝ => -t) (Icc (-b) (-a)) (Icc a b) := by
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hb := oIZ abp (neg_lt_neg hab)
    (hf.comp continuous_neg.continuousOn hmaps)
    (hinj.comp neg_injective.injOn hmaps)
  change f (-(-b)) ∉ interior ((fun t : ℝ => f (-t)) '' Icc (-b) (-a)) at hb
  rw [neg_neg, ano] at hb
  rintro x (rfl | rfl)
  · exact ⟨subset_closure ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, ha⟩
  · exact ⟨subset_closure ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, hb⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PoincareMT
theorem uKe
    {K : Set d6} (hK : Ql K) (hzero : (0 : d6) ∉ K)
    (afW : frontier K ⊆ ap4) : K ⊆ ap4 := by
  intro x hx
  change 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2
  constructor
  · by_contra nW
    have caF : ‖x‖ < 1 := lt_of_not_ge nW
    obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn ⟨x, hx⟩ continuous_norm.continuousOn
    have dAR : ‖p‖ < 1 := (hmin hx).trans_lt caF
    have hpzero : p ≠ 0 := fun h => hzero (h ▸ hp)
    have lfc : 0 < ‖p‖ := norm_pos_iff.mpr hpzero
    have aMk : p ∈ interior K := by
      by_contra hnot
      have h := afW ⟨subset_closure hp, hnot⟩
      exact (not_le.mpr dAR) h.1
    have hsc : Qo (fun t : ℝ => t • p) := continuous_id.smul continuous_const
    have iJ : (fun t : ℝ => t • p) ⁻¹' K ∈ 𝓝 (1 : ℝ) :=
      hsc.continuousAt.preimage_mem_nhds (by
        simpa only [one_smul] using mem_interior_iff_mem_nhds.mp aMk)
    obtain ⟨d, hd, hdK⟩ := Metric.mem_nhds_iff.mp iJ
    let e := min (d / 2) (1 / 2)
    have he : 0 < e := lt_min (half_pos hd) (by norm_num)
    have he' : e < d := (min_le_left _ _).trans_lt (by linarith)
    have he1 : e < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hpt : (1 - e) • p ∈ K := by
      apply hdK
      change |1 - e - 1| < d
      rw [show 1 - e - 1 = -e by ring, abs_neg, abs_of_pos he]
      exact he'
    have h := hmin hpt
    change ‖p‖ ≤ ‖(1 - e) • p‖ at h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr he1)] at h
    nlinarith [mul_pos he lfc]
  · by_contra tW
    have cfY : 2 < ‖x‖ := lt_of_not_ge tW
    obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ continuous_norm.continuousOn
    have uKf : 2 < ‖p‖ := cfY.trans_le (hmax hx)
    have aMk : p ∈ interior K := by
      by_contra hnot
      have h := afW ⟨subset_closure hp, hnot⟩
      exact (not_le.mpr uKf) h.2
    have hsc : Qo (fun t : ℝ => t • p) := continuous_id.smul continuous_const
    have iJ : (fun t : ℝ => t • p) ⁻¹' K ∈ 𝓝 (1 : ℝ) :=
      hsc.continuousAt.preimage_mem_nhds (by
        simpa only [one_smul] using mem_interior_iff_mem_nhds.mp aMk)
    obtain ⟨d, hd, hdK⟩ := Metric.mem_nhds_iff.mp iJ
    have hpt : (1 + d / 2) • p ∈ K := by
      apply hdK
      change |1 + d / 2 - 1| < d
      rw [show 1 + d / 2 - 1 = d / 2 by ring, abs_of_pos (half_pos hd)]
      linarith
    have h := hmax hpt
    change ‖(1 + d / 2) • p‖ ≤ ‖p‖ at h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + d / 2)] at h
    nlinarith [mul_pos (half_pos hd) (by linarith : 0 < ‖p‖)]
theorem oES
    {U : Set d6} (hcompact : Ql (closure U))
    (hzero : (0 : d6) ∉ closure U)
    (afW : frontier U ⊆ ap4) :
    closure U ⊆ ap4 :=
  uKe hcompact hzero
    (frontier_closure_subset.trans afW)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Function Metric
open scoped Topology
namespace PoincareMT
theorem jxa
    {α β : ℝ → d6}
    (hαc : Qh α (Icc 0 1)) (hβc : Qh β (Icc 0 1))
    (lfU : InjOn α (Icc 0 1)) (iaL : InjOn β (Icc 0 1))
    (h0 : α 0 = β 0) (h1 : α 1 = β 1)
    (nZ : ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
      α s = β t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    ∃ U V : Set d6,
      IsOpen U ∧ IsOpen V ∧ IsPathConnected U ∧ IsPathConnected V ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧ Disjoint U V ∧
      U ∪ V = (α '' Icc 0 1 ∪ β '' Icc 0 1)ᶜ ∧
      frontier U = α '' Icc 0 1 ∪ β '' Icc 0 1 ∧
      frontier V = α '' Icc 0 1 ∪ β '' Icc 0 1 ∧ Ql (closure U) := by
  classical
  let γ : ℝ → d6 := fun t => if t ≤ 1 then α t else β (2 - t)
  have hγc : Qh γ (Icc 0 2) := by
    apply ContinuousOn.if
    · intro t ht
      have ht' : t = 1 := by
        have h := ht.2
        change t ∈ frontier (Iic (1 : ℝ)) at h
        simpa only [frontier_Iic, mem_singleton_iff] using h
      subst t
      convert h1 using 1
      norm_num
    · apply hαc.mono
      intro t ht
      exact ⟨ht.1.1, by simpa only [show {a : ℝ | a ≤ 1} = Iic 1 from rfl,
        isClosed_Iic.closure_eq, mem_Iic] using ht.2⟩
    · apply hβc.comp (continuous_const.sub continuous_id).continuousOn
      intro t ht
      have ht1 : 1 ≤ t := by
        have h := ht.2
        simp only [not_le] at h
        change t ∈ closure (Ioi (1 : ℝ)) at h
        simpa only [closure_Ioi, mem_Ici] using h
      change 2 - t ∈ Icc 0 1
      exact ⟨by linarith [ht.1.2], by linarith⟩
  have hγ0 : γ 0 = α 0 := by norm_num [γ]
  have hγ2 : γ 2 = β 0 := by norm_num [γ]
  have cX7 : γ 0 = γ 2 := hγ0.trans (h0.trans hγ2.symm)
  have cQW : InjOn γ (Ico 0 2) := by
    intro s hs t ht heq
    wlog hst : s ≤ t generalizing s t
    · exact (this ht hs heq.symm (le_of_not_ge hst)).symm
    by_cases ht1 : t ≤ 1
    · have hs1 : s ≤ 1 := hst.trans ht1
      apply lfU ⟨hs.1, hs1⟩ ⟨ht.1, ht1⟩
      simpa only [γ, if_pos hs1, if_pos ht1] using heq
    · by_cases hs1 : s ≤ 1
      · have h := nZ s ⟨hs.1, hs1⟩ (2 - t)
          ⟨by linarith [ht.2], by linarith⟩
          (by simpa only [γ, if_pos hs1, if_neg ht1] using heq)
        rcases h with ⟨_, ht0⟩ | ⟨_, ht'⟩
        · linarith [ht.2]
        · linarith
      · have h := iaL (x₁ := 2 - s) (x₂ := 2 - t)
          ⟨by linarith [hs.2], by linarith⟩
          ⟨by linarith [ht.2], by linarith⟩
          (by simpa only [γ, if_neg hs1, if_neg ht1] using heq)
        linarith
  have ctf : γ '' Icc 0 2 = α '' Icc 0 1 ∪ β '' Icc 0 1 := by
    apply Subset.antisymm
    · rintro p ⟨t, ht, rfl⟩
      by_cases ht1 : t ≤ 1
      · exact Or.inl ⟨t, ⟨ht.1, ht1⟩, (if_pos ht1).symm⟩
      · exact Or.inr ⟨2 - t, ⟨by linarith [ht.2], by linarith⟩, (if_neg ht1).symm⟩
    · rintro p (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, if_pos ht.2⟩
      · refine ⟨2 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
        by_cases ht1 : t = 1
        · subst t
          norm_num [γ]
          exact h1
        · have bLf : t < 1 := lt_of_le_of_ne ht.2 ht1
          rw [show γ (2 - t) = β (2 - (2 - t)) from if_neg (by linarith)]
          congr 1
          ring
  obtain ⟨U, V, hU, hV, hpU, hpV, hbU, hbV, hdisj, hunion, hfU, hfV, hcompact⟩ :=
    lbX (by norm_num : (0 : ℝ) < 2) hγc cX7 cQW
  rw [ctf] at hunion hfU hfV
  exact ⟨U, V, hU, hV, hpU, hpV, hbU, hbV, hdisj, hunion, hfU, hfV, hcompact⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle BigOperators intervalIntegral Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {N : ℕ}
private theorem oC9 {N : ℕ} (hN : 0 < N) : 0 < agY N := by
  dsimp only [agY]
  exact div_pos Real.two_pi_pos (by exact_mod_cast hN)
private theorem uBU {N : ℕ} (hN : 0 < N) :
    (N : ℝ) * agY N = c9 := by
  dsimp only [agY, c9]
  field_simp
omit [Qe (𝓡 n) ∞ M] in
private theorem uBV {gamma : ℝ → M} {phi : ℝ → ℝ} {x v : ℝ}
    (kN : Qr 𝓘(ℝ, ℝ) (𝓡 n) gamma (phi x))
    (jw : Qm phi v x) :
    jV (n := n) (fun y => gamma (phi y)) x =
      v • jV (n := n) gamma (phi x) := by
  have hvalue : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) phi x 1 = v := by
    rw [mfderiv_eq_fderiv, jw.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ v
  have hcomp := mfderiv_comp_apply (f := phi) (g := gamma) x kN
    jw.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (1 : ℝ)
  exact hcomp.trans ((congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma (phi x)) hvalue).trans (by
    simpa only [jV, smul_eq_mul, mul_one] using
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma (phi x)).map_smul v (1 : ℝ)))
private theorem oDa
    (polygon : aO2 g D N) (hN : 0 < N)
    (j : Fin N) :
    ∀ᵐ x : ℝ ∂volume,
      x ∈ Set.uIoc (acv N j)
        (acv N j + agY N) →
      g.cV (polygon.map x)
          (jV (n := n) polygon.map x) =
        (polygon.side j).speed := by
  let ell := agY N
  let left := acv N j
  let right := left + ell
  have hell : 0 < ell := oC9 hN
  have hleft : left < right := by dsimp [right]; linarith
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ right := by
    simp [ae_iff, measure_singleton]
  filter_upwards [hne] with x hx hxu
  have hxu' : x ∈ Ioc left right := by
    simpa only [uIoc_of_le hleft.le, left, right, ell] using hxu
  have aga : x ∈ Ioo left right := ⟨hxu'.1, lt_of_le_of_ne hxu'.2 hx⟩
  let S : Set ℝ := Icc left right
  have hxS : x ∈ S := ⟨aga.1.le, aga.2.le⟩
  have hmap : EqOn polygon.map ((polygon.side j).map ∘ (fun y => y - left)) S := by
    intro y hy
    have hys : y - left ∈ Icc 0 ell := by
      dsimp [S, left, right, ell] at hy ⊢
      constructor <;> linarith [hy.1, hy.2]
    simpa [left, Function.comp_apply, sub_add_cancel] using polygon.d42 j (y - left) hys
  have uBW : x - left ∈ Icc 0 ell := by
    dsimp [left, right, ell] at aga ⊢
    constructor <;> linarith [aga.1, aga.2]
  have d6J : Qr 𝓘(ℝ, ℝ) (𝓡 n)
      (polygon.side j).map (x - left) :=
    ((polygon.side j).smooth.contMDiffAt
      ((polygon.side j).aHN.mem_nhds
        ((polygon.side j).adn uBW))).mdifferentiableAt (by simp)
  have kH : Qr 𝓘(ℝ, ℝ) (𝓡 n)
      ((polygon.side j).map ∘ (fun y : ℝ => y - left)) x :=
    d6J.comp x ((hasDerivAt_id x).sub_const left).differentiableAt.mdifferentiableAt
  have hflat : Qr 𝓘(ℝ, ℝ) (𝓡 n) polygon.map x := by
    have uBX : polygon.map =ᶠ[𝓝 x] (polygon.side j).map ∘ (fun y : ℝ => y - left) :=
      by
        filter_upwards [isOpen_Ioo.mem_nhds aga] with y hy
        exact hmap ⟨hy.1.le, hy.2.le⟩
    exact kH.congr_of_eventuallyEq uBX
  have hunique : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) S x :=
    ((uniqueDiffOn_Icc hleft) x hxS).uniqueMDiffWithinAt
  have hderiv := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℝ))
    (I' := 𝓡 n) hmap hxS
  rw [mfderivWithin_eq_mfderiv hunique hflat,
    mfderivWithin_eq_mfderiv hunique kH] at hderiv
  have aev : jV (n := n) polygon.map x =
      jV (n := n) ((polygon.side j).map ∘ (fun y : ℝ => y - left)) x := by
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) polygon.map x 1 = _
    exact congrArg (fun L => L 1) hderiv
  have hpoint : polygon.map x = (polygon.side j).map (x - left) := hmap hxS
  rw [hpoint, aev]
  have jw : Qm (fun y : ℝ => y - left) 1 x :=
    (hasDerivAt_id x).sub_const left
  change g.cV ((polygon.side j).map (x - left))
    (jV (n := n) (fun y : ℝ => (polygon.side j).map (y - left)) x) = _
  rw [uBV (gamma := (polygon.side j).map)
    (phi := fun y : ℝ => y - left) (x := x) (v := 1) d6J jw]
  simpa only [Function.comp_apply, jV, one_smul] using
    ((polygon.side j).epr (x - left) (by
      dsimp [left, right, ell] at aga ⊢
      constructor <;> linarith [aga.1, aga.2]))
theorem jwL
    (polygon : aO2 g D N) (hN : 0 < N) :
    dmo polygon =
      ∑ j : Fin N, agY N * (polygon.side j).speed := by
  let ell := agY N
  have hell : 0 < ell := oC9 hN
  have hcell (j : Fin N) :
      (∫ x in acv N j..(acv N j + ell),
        g.cV (polygon.map x) (jV (n := n) polygon.map x)) =
        ell * (polygon.side j).speed := by
    have hEq : (fun x => g.cV (polygon.map x)
        (jV (n := n) polygon.map x)) =ᵐ[volume.restrict
          (Set.uIoc (acv N j) (acv N j + ell))]
        (fun _ => (polygon.side j).speed) := by
      apply (ae_restrict_iff' measurableSet_uIoc).2
      simpa only [ell] using oDa polygon hN j
    rw [intervalIntegral.integral_congr_ae_restrict hEq]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    dsimp [ell]
    ring
  have hsum :
      (∑ j : Fin N, ∫ x in acv N j..(acv N j + ell),
        g.cV (polygon.map x) (jV (n := n) polygon.map x)) =
      ∫ x in (0 : ℝ)..c9,
        g.cV (polygon.map x) (jV (n := n) polygon.map x) := by
    have bH9 := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => (k : ℝ) * ell) (n := N) (μ := volume)
      (fun j hj => by
        let jj : Fin N := ⟨j, hj⟩
        have hEq : (fun x => g.cV (polygon.map x)
            (jV (n := n) polygon.map x)) =ᵐ[volume.restrict
              (Set.uIoc (acv N jj)
                (acv N jj + ell))]
            (fun _ => (polygon.side jj).speed) := by
          apply (ae_restrict_iff' measurableSet_uIoc).2
          simpa only [ell, jj] using oDa polygon hN jj
        have hint := (intervalIntegrable_congr_ae hEq).mpr intervalIntegrable_const
        simpa only [acv, ell, Nat.cast_add, Nat.cast_one, add_mul,
          one_mul] using hint)
    rw [← Fin.sum_univ_eq_sum_range] at bH9
    simpa only [acv, ell, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Nat.cast_zero, zero_mul, uBU hN, c9] using bH9
  change (∫ x in (0 : ℝ)..c9,
      g.cV (polygon.map x) (jV (n := n) polygon.map x)) = _
  rw [← hsum]
  exact Finset.sum_congr rfl (fun j _ => hcell j)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {N : ℕ}
theorem uBY
    (P Q : aO2 g D N) (hN : 0 < N)
    (kH : ∀ j : Fin N, ∀ s ∈ Icc (0 : ℝ) (agY N),
      (Q.side j).map s = (P.side j).map s) :
    ∀ x : ℝ, Q.map x = P.map x := by
  have hell : 0 < agY N := bve hN
  have cPB : (N : ℝ) * agY N = c9 :=
    bLm hN
  have hcover {x : ℝ} (hx : x ∈ Icc (0 : ℝ) c9) :
      ∃ j : Fin N, ∃ s ∈ Icc (0 : ℝ) (agY N),
        x = acv N j + s := by
    rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · have dy4 : 0 ≤ x / agY N := div_nonneg hx.1 hell.le
      have hj : Nat.floor (x / agY N) < N :=
        (Nat.floor_lt dy4).mpr
          ((div_lt_iff₀ hell).mpr (by simpa only [cPB] using hlt))
      let j : Fin N := ⟨Nat.floor (x / agY N), hj⟩
      refine ⟨j, x - acv N j, ⟨?_, ?_⟩, by ring⟩
      · exact sub_nonneg.mpr ((le_div_iff₀ hell).mp (Nat.floor_le dy4))
      · have hh := (div_lt_iff₀ hell).mp
          (Nat.lt_floor_add_one (x / agY N))
        change x - (Nat.floor (x / agY N) : ℝ) *
          agY N ≤ agY N
        nlinarith only [hh]
    · let j : Fin N := ⟨N - 1, by omega⟩
      refine ⟨j, agY N, ⟨hell.le, le_rfl⟩, ?_⟩
      have hn : ((N - 1 : ℕ) : ℝ) + 1 = N := by
        exact_mod_cast (by omega : N - 1 + 1 = N)
      change c9 = ((N - 1 : ℕ) : ℝ) * agY N +
        agY N
      rw [← cPB, ← hn]
      ring
  intro x
  let k : ℤ := Int.floor (x / c9)
  let y : ℝ := x - (k : ℝ) * c9
  have hy : y ∈ Icc (0 : ℝ) c9 := by
    have h0 := (le_div_iff₀ Real.two_pi_pos).mp
      (Int.floor_le (x / c9))
    have h1 := (div_lt_iff₀ Real.two_pi_pos).mp
      (Int.lt_floor_add_one (x / c9))
    dsimp only [y, k]
    dsimp only [c9] at h0 h1 ⊢
    constructor <;> linarith only [h0, h1]
  have hx : x = y + (k : ℝ) * c9 := by
    dsimp only [y]
    ring
  rw [hx, Q.periodic.int_mul k y, P.periodic.int_mul k y]
  obtain ⟨j, s, hs, hy_eq⟩ := hcover hy
  rw [hy_eq]
  rw [Q.d42 j s hs, P.d42 j s hs]
  exact kH j s hs
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap
namespace PoincareMT.amO
theorem omX {E G : Type*}
    [Qg E] [Qp ℂ E]
    [Qg G] [Qp ℂ G]
    (L : E →L[ℂ] G) {F : ℂ → E} {z : ℂ}
    (hF : Je ℝ F z) :
    ahO (fun w => L (F w)) z = L (ahO F z) := by
  have hd := (L.restrictScalars ℝ).hasFDerivAt.comp z hF.hasFDerivAt
  change HasFDerivAt (fun w => L (F w)) _ z at hd
  simp only [ahO, hd.fderiv, bfo, smul_apply, add_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', map_add, map_smul]
theorem omY {E : Type*}
    [Qg E] [Qp ℂ E] [Jb E]
    {Q : ℂ → E →L[ℂ] E} (hQ : Qj ℝ 1 Q)
    (hunit : ∀ z, IsUnit (Q z)) :
    Qj ℝ 1 (fun z => Ring.inverse (Q z)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  obtain ⟨u, hu⟩ := hunit z
  have hi : Qn ℝ 1 Ring.inverse (Q z) := by
    simpa only [hu] using contDiffAt_ringInverse ℝ (n := 1) u
  exact hi.comp z hQ.contDiffAt
theorem tU1 {E : Type*}
    [Qg E] [Qp ℂ E] [Jb E]
    {A Q : ℂ → E →L[ℂ] E} {z : ℂ}
    (hQ : Qj ℝ 1 Q) (hunit : ∀ w, IsUnit (Q w))
    (heq : ahO Q z = A z * Q z) (v : E) :
    ahO (fun w => Ring.inverse (Q w) v) z =
      -Ring.inverse (Q z) (A z v) := by
  let R (w : ℂ) := Ring.inverse (Q w)
  have hR := omY hQ hunit
  have hRv : Qj ℝ 1 (fun w => R w v) :=
    ((ContinuousLinearMap.apply ℂ E v).restrictScalars ℝ).contDiff.comp hR
  have hid : (fun w => Q w (R w v)) = fun _ : ℂ => v := by
    funext w
    change (Q w * Ring.inverse (Q w)) v = v
    rw [Ring.mul_inverse_cancel _ (hunit w)]
    rfl
  have hp := h4d (hQ.differentiable one_ne_zero z)
    (hRv.differentiable one_ne_zero z)
  rw [hid, heq] at hp
  have hz : ahO (fun _ : ℂ => v) z = 0 := by
    simp [ahO, bfo, fderiv_const_apply]
  rw [hz] at hp
  change 0 = A z (Q z (R z v)) + Q z (ahO (fun w => R w v) z) at hp
  rw [congrFun hid z] at hp
  have hr := congrArg (R z) hp
  change R z 0 = R z (A z v + Q z (ahO (fun w => R w v) z)) at hr
  rw [map_zero, map_add] at hr
  have hcancel (x : E) : R z (Q z x) = x := by
    change (Ring.inverse (Q z) * Q z) x = x
    rw [Ring.inverse_mul_cancel _ (hunit z)]
    rfl
  rw [hcancel] at hr
  exact add_eq_zero_iff_eq_neg.mp (by simpa only [add_comm] using hr.symm)
private theorem k27 {n : ℕ}
    (L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (v : Fin n → ℂ) (i : Fin n) :
    L v i = ∑ j, L (Pi.single j 1) i * v j := by
  have hv : (∑ j, v j • Pi.single j 1) = v := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    simp
  calc
    L v i = L (∑ j, v j • Pi.single j 1) i := congrArg (fun w => L w i) hv.symm
    _ = _ := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
theorem tU2 {n : ℕ}
    {A Q : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    {F : ℂ → Fin n → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : Qo F) (hQ : Qj ℝ 1 Q)
    (hunit : ∀ z, IsUnit (Q z))
    (aoW : ∀ z ∈ U, ahO Q z = A z * Q z)
    (hG : ∀ i, LocallyIntegrable (fun z => A z (F z) i) volume)
    (aaj : ∀ i (φ : ℂ → ℂ), Qj ℝ 1 φ → Qf φ →
      tsupport φ ⊆ U →
      (∫ z, ahO φ z * F z i) = -∫ z, φ z * A z (F z) i) :
    DifferentiableOn ℂ (fun z => Ring.inverse (Q z) (F z)) U := by
  let R (z : ℂ) := Ring.inverse (Q z)
  have hR : Qj ℝ 1 R := omY hQ hunit
  let q (i j : Fin n) (z : ℂ) := R z (Pi.single j 1) i
  have hq (i j : Fin n) : Qj ℝ 1 (q i j) := by
    have hev := ((ContinuousLinearMap.apply ℂ (Fin n → ℂ)
      (Pi.single j 1)).restrictScalars ℝ).contDiff.comp hR
    have hp := ((ContinuousLinearMap.proj i :
      (Fin n → ℂ) →L[ℂ] ℂ).restrictScalars ℝ).contDiff (n := 1)
    exact hp.comp hev
  have hdq (i j : Fin n) (z : ℂ) (hz : z ∈ U) :
      ahO (q i j) z = -R z (A z (Pi.single j 1)) i := by
    have hev := ((ContinuousLinearMap.apply ℂ (Fin n → ℂ)
      (Pi.single j 1)).restrictScalars ℝ).contDiff.comp hR
    have hRv : Je ℝ (fun w => R w (Pi.single j 1)) z :=
      hev.differentiable one_ne_zero z
    change ahO (fun w => (ContinuousLinearMap.proj i :
      (Fin n → ℂ) →L[ℂ] ℂ) (R w (Pi.single j 1))) z = _
    rw [omX (ContinuousLinearMap.proj i) hRv,
      tU1 hQ hunit (aoW z hz)]
    rfl
  have hRF : Qo (fun z => R z (F z)) := by
    have hres := (ContinuousLinearMap.restrictScalarsL ℂ
      (Fin n → ℂ) (Fin n → ℂ) ℝ ℝ).continuous.comp hR.continuous
    exact hres.clm_apply hF
  have cZE (i : Fin n) : DifferentiableOn ℂ (fun z => R z (F z) i) U := by
    have hc : Qo (fun z => R z (F z) i) := (continuous_apply i).comp hRF
    apply omZ hc.locallyIntegrable hU hc.continuousOn
    intro φ hs hφU
    have hφ : Qj ℝ 1 (φ : ℂ → ℂ) := φ.smooth 1
    have hm (j : Fin n) : (∫ z, ahO φ z * (q i j z * F z j)) =
        -∫ z, φ z * (ahO (q i j) z * F z j + q i j z * A z (F z) j) :=
      tU3 ((continuous_apply j).comp hF).locallyIntegrable
        (hG j) (hq i j) (aaj j) φ hφ hs hφU
    have hiL (j : Fin n) : Integrable (fun z => ahO φ z * (q i j z * F z j)) := by
      exact ((eL5 hφ).mul ((hq i j).continuous.mul
        ((continuous_apply j).comp hF))).integrable_of_hasCompactSupport
          (h4Y hs).mul_right
    have hiR (j : Fin n) : Integrable
        (fun z => φ z * (ahO (q i j) z * F z j + q i j z * A z (F z) j)) := by
      have h1 : Integrable (fun z => (φ z * ahO (q i j) z) * F z j) :=
        ((hφ.continuous.mul (eL5 (hq i j))).mul
        ((continuous_apply j).comp hF)).integrable_of_hasCompactSupport
          (hs.mul_right.mul_right)
      have h2 : Integrable (fun z => (φ z * q i j z) * A z (F z) j) := by
        simpa only [smul_eq_mul, Pi.mul_apply] using
          (hG j).integrable_smul_left_of_hasCompactSupport
            (hφ.continuous.mul (hq i j).continuous) hs.mul_right
      exact (h1.add h2).congr (ae_of_all _ fun z => by
        dsimp only [Pi.add_apply]
        ring)
    calc
      (∫ z, ahO φ z * R z (F z) i) =
          ∑ j, ∫ z, ahO φ z * (q i j z * F z j) := by
        simp_rw [k27 (R _) (F _) i, Finset.mul_sum]
        exact integral_finsetSum _ (fun j _ => hiL j)
      _ = -∫ z, ∑ j, φ z *
          (ahO (q i j) z * F z j + q i j z * A z (F z) j) := by
        simp_rw [hm]
        rw [Finset.sum_neg_distrib]
        rw [integral_finsetSum _ (fun j _ => hiR j)]
      _ = 0 := by
        have hzero (z : ℂ) : (∑ j, φ z *
            (ahO (q i j) z * F z j + q i j z * A z (F z) j)) = 0 := by
          by_cases hz : z ∈ U
          · rw [← Finset.mul_sum, Finset.sum_add_distrib]
            simp_rw [hdq i _ z hz, neg_mul]
            rw [Finset.sum_neg_distrib]
            have h1 := k27 ((R z).comp (A z)) (F z) i
            have h2 := k27 (R z) (A z (F z)) i
            dsimp only [ContinuousLinearMap.comp_apply] at h1
            dsimp only [q]
            rw [← h1, ← h2]
            ring
          · have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hφU h))
            simp only [hφz, zero_mul, Finset.sum_const_zero]
        simp_rw [hzero, integral_zero, neg_zero]
  intro z hz
  exact differentiableWithinAt_pi.mpr (fun i => cZE i z hz)
end PoincareMT.amO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Complex Filter
open scoped Topology ContDiff BigOperators
namespace PoincareMT.amO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem omR (D : aO g)
    {H : ℂ → Qa ℝ (Fin n)} {z : ℂ}
    (hH : Qn ℝ ∞ H z)
    (heq : (fderiv ℝ (fderiv ℝ H) z 1 1 + fderiv ℝ (fderiv ℝ H) z I I) +
      (ak2.ajw D (H z) (fderiv ℝ H z 1) (fderiv ℝ H z 1) +
        ak2.ajw D (H z) (fderiv ℝ H z I) (fderiv ℝ H z I)) = 0) :
    ahO (amD H) z = bfp D H z (amD H z) := by
  rw [jse hH, k23]
  have hh := congrArg aTt heq
  simp only [map_add, map_zero] at hh
  simp only [map_add]
  rw [eq_neg_of_add_eq_zero_left hh]
  simp only [smul_neg, neg_smul]
private theorem omS
    (G : aW → Qa ℝ (Fin n)) (e : ℂ ≃L[ℝ] aW)
    (z u v : ℂ) :
    fderiv ℝ (fderiv ℝ (G ∘ e)) z u v =
      fderiv ℝ (fderiv ℝ G) (e z) (e u) (e v) := by
  have h := e.iteratedFDerivWithin_comp_right G uniqueDiffOn_univ
    (Set.mem_univ (e z)) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  have hh := congrArg (fun T => T ![u, v]) h
  simpa only [iteratedFDeriv_two_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, Matrix.cons_val_zero, Matrix.cons_val_one] using hh
theorem jrQ (D : aO g)
    {G : aW → Qa ℝ (Fin n)} {z : ℂ}
    (hG : Qn ℝ ∞ G (orthonormalBasisOneI.repr z))
    (heq : (∑ i : Fin 2, fderiv ℝ (fderiv ℝ G) (orthonormalBasisOneI.repr z)
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) +
      ∑ i : Fin 2, ak2.ajw D (G (orthonormalBasisOneI.repr z))
        (fderiv ℝ G (orthonormalBasisOneI.repr z) (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (fderiv ℝ G (orthonormalBasisOneI.repr z) (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0) :
    let H := G ∘ orthonormalBasisOneI.repr
    ahO (amD H) z = bfp D H z (amD H z) := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let H := G ∘ e
  have hH : Qn ℝ ∞ H z := hG.comp z e.contDiff.contDiffAt
  have he1 : e 1 = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext i
    fin_cases i <;> simp [e, orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  have heI : e I = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i
    fin_cases i <;> simp [e, orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  have hd := (hG.differentiableAt (by simp)).hasFDerivAt.comp z e.hasFDerivAt
  have hcol (v : ℂ) : fderiv ℝ H z v = fderiv ℝ G (e z) (e v) :=
    congrArg (fun L : ℂ →L[ℝ] Qa ℝ (Fin n) => L v) hd.fderiv
  apply omR D hH
  change (fderiv ℝ (fderiv ℝ (G ∘ e)) z 1 1 +
    fderiv ℝ (fderiv ℝ (G ∘ e)) z I I) + _ = 0
  rw [omS, omS, hcol, hcol, he1, heI]
  simpa only [Fin.sum_univ_two, H, e, Function.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using heq
end PoincareMT.amO
end
section
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ak2
variable {m n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
  {gE : RiemannianMetric n (Qa ℝ (Fin n))}
  {h : RiemannianMetric m (Qa ℝ (Fin m))}
theorem tQX
    (D : aO g) (DE : aO gE) (D' : aO h)
    {ψ : Qa ℝ (Fin n) → M}
    {G : Qa ℝ (Fin m) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin m)}
    (hG : ∀ᶠ y in 𝓝 x, Qn ℝ ∞ G y)
    (hψ : ∀ᶠ y in 𝓝 (G x), Qs (𝓡 n) (𝓡 n) ∞ ψ y)
    (hinv : ∀ᶠ y in 𝓝 (G x), (mfderiv (𝓡 n) (𝓡 n) ψ y).IsInvertible)
    (k22 : ∀ᶠ y in 𝓝 (G x), ∀ u v : Qa ℝ (Fin n),
      gE.inner y u v = g.inner (ψ y)
        (mfderiv (𝓡 n) (𝓡 n) ψ y u) (mfderiv (𝓡 n) (𝓡 n) ψ y v))
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : Qa ℝ (Fin m),
      h.inner y u v = g.inner ((ψ ∘ G) y)
        (mfderiv (𝓡 m) (𝓡 n) (ψ ∘ G) y u) (mfderiv (𝓡 m) (𝓡 n) (ψ ∘ G) y v))
    (u v w z : Qa ℝ (Fin m)) :
    D'.jW x u v w z =
      D.jW ((ψ ∘ G) x)
        (mfderiv (𝓡 m) (𝓡 n) (ψ ∘ G) x u) (mfderiv (𝓡 m) (𝓡 n) (ψ ∘ G) x v)
        (mfderiv (𝓡 m) (𝓡 n) (ψ ∘ G) x w) (mfderiv (𝓡 m) (𝓡 n) (ψ ∘ G) x z) +
      g.inner ((ψ ∘ G) x)
        (mfderiv (𝓡 n) (𝓡 n) ψ (G x) (ayE DE D' G x u w))
        (mfderiv (𝓡 n) (𝓡 n) ψ (G x) (ayE DE D' G x v z)) -
      g.inner ((ψ ∘ G) x)
        (mfderiv (𝓡 n) (𝓡 n) ψ (G x) (ayE DE D' G x u z))
        (mfderiv (𝓡 n) (𝓡 n) ψ (G x) (ayE DE D' G x v w)) := by
  have hchain (y : Qa ℝ (Fin m)) (hGy : Qn ℝ ∞ G y)
      (hψy : Qs (𝓡 n) (𝓡 n) ∞ ψ (G y)) :
      mfderiv (𝓡 m) (𝓡 n) (ψ ∘ G) y =
        (mfderiv (𝓡 n) (𝓡 n) ψ (G y)).comp (fderiv ℝ G y) := by
    rw [mfderiv_comp y (hψy.mdifferentiableAt (by simp))
      (hGy.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  have hcont : Jc G x := hG.self_of_nhds.continuousAt
  have jU : ∀ᶠ y in 𝓝 x, ∀ u v : Qa ℝ (Fin m),
      h.inner y u v = gE.inner (G y) (fderiv ℝ G y u) (fderiv ℝ G y v) := by
    filter_upwards [hG, d7, hcont.eventually hψ, hcont.eventually k22]
      with y hGy hy hψy tUG u v
    rw [tUG, hy, hchain y hGy hψy]
    rfl
  have h := olX DE D' hG jU u v w z
  rw [DE.cqU D hψ.self_of_nhds hinv k22] at h
  simp only [k22.self_of_nhds] at h
  simpa +instances only [hchain x hG.self_of_nhds hψ.self_of_nhds,
    ContinuousLinearMap.comp_apply, Function.comp_apply] using! h
end PoincareMT.ak2
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Complex
open scoped ContDiff
namespace PoincareMT.atB
open amO
def cQe (G : lQ →L[ℝ] lQ →L[ℝ] ℝ)
    (V : lQ) (j : Fin 3) : lQ →L[ℝ] lQ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => if k = j then G V else
      EuclideanSpace.proj k - (V k / V j) • EuclideanSpace.proj j)
theorem jrT (G : lQ →L[ℝ] lQ →L[ℝ] ℝ)
    (V W : lQ) (j k : Fin 3) :
    cQe G V j W k = if k = j then G V W else W k - (V k / V j) * W j := by
  simp only [cQe, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply,
    ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl
theorem tQG (G : lQ →L[ℝ] lQ →L[ℝ] ℝ)
    (V : lQ) (j : Fin 3) (hV : V j ≠ 0)
    (hpos : ∀ W : lQ, W ≠ 0 → 0 < G W W) :
    Function.Injective (cQe G V j) := by
  have hzero (W : lQ) (hW : cQe G V j W = 0) : W = 0 := by
    have hrows (k : Fin 3) : (if k = j then G V W else W k - (V k / V j) * W j) = 0 := by
      rw [← jrT]
      exact congrArg (fun X : lQ => X k) hW
    have zF : W = (W j / V j) • V := by
      ext k
      change W k = (W j / V j) * V k
      by_cases hk : k = j
      · subst k
        exact (div_mul_cancel₀ (W j) hV).symm
      · have h := hrows k
        rw [if_neg hk] at h
        linear_combination h
    have hV0 : V ≠ 0 := fun h => hV (by rw [h]; rfl)
    have hG : G V W = 0 := by simpa using hrows j
    rw [zF, map_smul, smul_eq_mul] at hG
    have ha : W j / V j = 0 := (mul_eq_zero.mp hG).resolve_right (hpos V hV0).ne'
    rw [zF, ha, zero_smul]
  intro W Z heq
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, heq, sub_self]
theorem oll
    {G : lQ → lQ →L[ℝ] lQ →L[ℝ] ℝ}
    {V : lQ → lQ} {U : Set lQ} (j : Fin 3)
    (hG : Qk ℝ ∞ G U) (hV : Qk ℝ ∞ V U)
    (hj : ∀ q ∈ U, V q j ≠ 0) :
    Qk ℝ ∞ (fun q => cQe (G q) (V q) j) U := by
  apply contDiffOn_clm_apply.mpr
  intro W
  have hv (k : Fin 3) : Qk ℝ ∞ (fun q => V q k) U :=
    (EuclideanSpace.proj k : lQ →L[ℝ] ℝ).contDiff.comp_contDiffOn hV
  have hrows : Qk ℝ ∞
      (fun q => fun k : Fin 3 => if k = j then G q (V q) W else
        W k - (V q k / V q j) * W j) U := by
    apply contDiffOn_pi.mpr
    intro k
    by_cases hk : k = j
    · simpa only [if_pos hk] using (hG.clm_apply hV).clm_apply contDiffOn_const
    · convert! (contDiffOn_const (c := W k)).sub
        (((hv k).div (hv j) hj).mul (contDiffOn_const (c := W j))) using 1
      funext q
      simp only [if_neg hk]
      rfl
  have h := (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn hrows
  apply h.congr
  intro q _
  ext k
  exact jrT (G q) (V q) W j k
def c9s (j : Fin 3) : (Fin 3 → ℂ) ≃ₗᵢ[ℝ] (Fin 3 → ℂ) := by
  let e (k : Fin 3) : ℂ ≃ₗᵢ[ℝ] ℂ :=
    if k = j then conjLIE else conjLIE.trans (LinearIsometryEquiv.neg ℝ)
  exact {
    toLinearEquiv := LinearEquiv.piCongrRight fun k => (e k).toLinearEquiv
    norm_map' := fun v => by
      simp only [Pi.norm_def, LinearEquiv.piCongrRight_apply,
        LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.nnnorm_map] }
theorem k2i (j : Fin 3) (v : Fin 3 → ℂ) (k : Fin 3) :
    c9s j v k = if k = j then star (v k) else -star (v k) := by
  simp only [c9s, LinearIsometryEquiv.coe_mk,
    LinearEquiv.piCongrRight_apply]
  split_ifs <;> rfl
theorem olm (j : Fin 3) (c : ℂ) (v : Fin 3 → ℂ) :
    c9s j (c • v) = star c • c9s j v := by
  ext k
  simp only [k2i, Pi.smul_apply, smul_eq_mul, star_mul]
  split_ifs <;> ring
theorem oln (j : Fin 3) :
    Function.Involutive (c9s j) := by
  intro v
  ext k
  simp only [k2i]
  split_ifs <;> simp
theorem tQH
    (G : lQ →L[ℝ] lQ →L[ℝ] ℝ)
    (V X Y : lQ) (j : Fin 3) (hV : V j ≠ 0)
    (hpos : ∀ W : lQ, W ≠ 0 → 0 < G W W)
    (hX : ∃ a : ℝ, X = a • V)
    (hdiag : G X X = G Y Y) (aIE : G X Y = 0) :
    cQe G V j Y j = 0 ∧ ∀ k, k ≠ j → cQe G V j X k = 0 := by
  obtain ⟨a, rfl⟩ := hX
  constructor
  · rw [jrT, if_pos rfl]
    by_cases ha : a = 0
    · have hYY : G Y Y = 0 := by simpa only [ha, zero_smul, map_zero, zero_apply] using hdiag.symm
      have hY : Y = 0 := by
        by_contra hn
        exact (hpos Y hn).ne' hYY
      rw [hY, map_zero]
    · have hh : a * G V Y = 0 := by
        simpa only [map_smul, smul_apply, smul_eq_mul] using aIE
      exact (mul_eq_zero.mp hh).resolve_left ha
  · intro k hk
    rw [jrT, if_neg hk]
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
theorem tQI (j : Fin 3) (X Y : lQ)
    (hY : Y j = 0) (hX : ∀ k, k ≠ j → X k = 0) :
    c9s j (aTt X - I • aTt Y) =
      aTt X - I • aTt Y := by
  ext k
  rw [k2i]
  change (if k = j then star ((X k : ℂ) - I * (Y k : ℂ)) else
    -star ((X k : ℂ) - I * (Y k : ℂ))) = (X k : ℂ) - I * (Y k : ℂ)
  by_cases hk : k = j
  · subst k
    simp [hY]
  · simp [hk, hX k hk]
theorem tQJ
    (G : lQ →L[ℝ] lQ →L[ℝ] ℝ)
    (V X Y : lQ) (j : Fin 3) (hV : V j ≠ 0)
    (hpos : ∀ W : lQ, W ≠ 0 → 0 < G W W)
    (hX : ∃ a : ℝ, X = a • V)
    (hdiag : G X X = G Y Y) (aIE : G X Y = 0) :
    c9s j (bOS (cQe G V j)
      (aTt X - I • aTt Y)) =
      bOS (cQe G V j)
        (aTt X - I • aTt Y) := by
  obtain ⟨hY, hX⟩ := tQH G V X Y j hV hpos hX hdiag aIE
  simpa only [map_sub, map_smul, h4o] using
    tQI j (cQe G V j X) (cQe G V j Y) hY hX
theorem olo {n : ℕ}
    (L : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    (hL : Function.Injective L) : Function.Injective (bOS L) := by
  have hzero (v : Fin n → ℂ) (hv : bOS L v = 0) : v = 0 := by
    let a : Qa ℝ (Fin n) := WithLp.toLp 2 (fun k => (v k).re)
    let b : Qa ℝ (Fin n) := WithLp.toLp 2 (fun k => (v k).im)
    have fCj : v = aTt a + I • aTt b := by
      ext k
      change v k = ((v k).re : ℂ) + I * ((v k).im : ℂ)
      simpa only [mul_comm] using (Complex.re_add_im (v k)).symm
    have heq : aTt (L a) + I • aTt (L b) = 0 := by
      rw [fCj, map_add, map_smul, h4o, h4o] at hv
      exact hv
    have ha : L a = 0 := by
      ext k
      have hk := congrArg (fun w : Fin n → ℂ => (w k).re) heq
      change (((L a) k : ℂ) + I * ((L b) k : ℂ)).re = 0 at hk
      simpa using hk
    have hb : L b = 0 := by
      ext k
      have hk := congrArg (fun w : Fin n → ℂ => (w k).im) heq
      change (((L a) k : ℂ) + I * ((L b) k : ℂ)).im = 0 at hk
      simpa using hk
    have ha0 : a = 0 := hL (ha.trans L.map_zero.symm)
    have hb0 : b = 0 := hL (hb.trans L.map_zero.symm)
    rw [fCj, ha0, hb0, map_zero, smul_zero, add_zero]
  intro v w hvw
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hvw, sub_self]
theorem olp
    (G : lQ →L[ℝ] lQ →L[ℝ] ℝ)
    (V : lQ) (j : Fin 3) (hV : V j ≠ 0)
    (hpos : ∀ W : lQ, W ≠ 0 → 0 < G W W) :
    IsUnit (bOS (cQe G V j)) := by
  have hi := olo (cQe G V j)
    (tQG G V j hV hpos)
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hi, (LinearMap.injective_iff_surjective).mp hi⟩
end PoincareMT.atB
end
end
section
open Set Metric Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap Convolution
namespace PoincareMT.avb
open amO
private theorem t4N {oF : ℂ → ℂ}
    (hc : Qj ℝ ∞ oF) (hs : Qf oF)
    (hone : oF =ᶠ[𝓝 (0 : ℂ)] fun _ => 1) :
    ∃ k : ℂ → ℂ, Qj ℝ ∞ k ∧ Qf k ∧
      tsupport k ⊆ tsupport oF ∧
      ∀ (G : ℂ → ℂ), Qj ℝ ∞ G →
        (∀ z ∈ tsupport oF, ahO G z = 0) →
        (∫ z, k z * G z) = G 0 := by
  let k (z : ℂ) := -(Real.pi : ℂ)⁻¹ * (z⁻¹ * ahO oF z)
  have hd : Qj ℝ ∞ (ahO oF) :=
    bfo.contDiff.comp (hc.fderiv_right (by simp))
  have hd0 : ahO oF =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
    filter_upwards [hone.fderiv (𝕜 := ℝ)] with z hz
    simp only [ahO, hz, fderiv_const_apply, map_zero]
  have hk : Qj ℝ ∞ k := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst z
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hd0] with w hw
      change -(Real.pi : ℂ)⁻¹ * (w⁻¹ * ahO oF w) = 0
      rw [hw, mul_zero, mul_zero]
    · exact contDiffAt_const.mul ((contDiffAt_id.inv hz).mul hd.contDiffAt)
  have hsub : tsupport k ⊆ tsupport oF := by
    apply closure_minimal ?_ (isClosed_tsupport _)
    intro z hz
    by_contra hnot
    have bV4 : ahO oF z = 0 := by
      change bfo (fderiv ℝ oF z) = 0
      rw [fderiv_of_notMem_tsupport ℝ hnot, map_zero]
    exact hz (by simp only [k, bV4, mul_zero])
  refine ⟨k, hk, hs.of_isClosed_subset (isClosed_tsupport _) hsub, hsub, ?_⟩
  intro G hG hbar
  have hp (z : ℂ) : ahO (fun w => oF w * G w) z = ahO oF z * G z := by
    rw [om7 (hc.differentiable (by simp) z) (hG.differentiable (by simp) z)]
    by_cases hz : z ∈ tsupport oF
    · rw [hbar z hz, mul_zero, add_zero]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, add_zero]
  have hi := onb ((hc.mul hG).of_le (by simp)) hs.mul_right
  have hχ0 : oF 0 = 1 := hone.eq_of_nhds
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  calc
    (∫ z, k z * G z) = -(Real.pi : ℂ)⁻¹ *
        (∫ z : ℂ, z⁻¹ • ahO (fun w => oF w * G w) z) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [hp, smul_eq_mul, k, mul_assoc]
    _ = G 0 := by
      rw [hi.2, hχ0, one_mul, smul_eq_mul]
      field_simp
private theorem t4O {k j F : ℂ → ℂ}
    (hk : Qo k) (hks : Qf k)
    (hj : Qo j) (hjs : Qf j)
    (hF : Integrable F volume) :
    k ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
        (j ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] F) =
      j ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
        (k ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] F) := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  let LR := ContinuousLinearMap.mul ℝ ℝ
  have assoc (a b : ℂ → ℂ) (ha : Qo a) (has : Qf a)
      (hb : Qo b) (hbs : Qf b) (x : ℂ) :
      ((a ⋆[L, volume] b) ⋆[L, volume] F) x =
        (a ⋆[L, volume] (b ⋆[L, volume] F)) x := by
    have hai : Integrable a volume := ha.integrable_of_hasCompactSupport has
    have hbi : Integrable b volume := hb.integrable_of_hasCompactSupport hbs
    apply convolution_assoc L L L L (fun _ _ _ => mul_assoc _ _ _)
      ha.aestronglyMeasurable hb.aestronglyMeasurable hF.aestronglyMeasurable
      (hai.ae_convolution_exists L hbi) (hbi.norm.ae_convolution_exists LR hF.norm)
    exact has.norm.convolutionExists_left LR ha.norm
      (hbi.norm.integrable_convolution LR hF.norm).locallyIntegrable x
  have hcomm : k ⋆[L, volume] j = j ⋆[L, volume] k := by
    have aCw : L.flip = L := by
      ext a b
      exact mul_comm b a
    rw [← convolution_flip L, aCw]
  funext x
  rw [← assoc k j hk hks hj hjs x, hcomm, assoc j k hj hjs hk hks x]
set_option maxHeartbeats 1200000 in
theorem t4E {F : ℂ → ℂ} {U : Set ℂ}
    (hF : Integrable F volume) (hU : IsOpen U)
    (aaj : ∀ ψ : 𝓢(ℂ, ℂ), Qf (ψ : ℂ → ℂ) →
      tsupport (ψ : ℂ → ℂ) ⊆ U → (∫ w, ahO ψ w * F w) = 0)
    {x : ℂ} (hx : x ∈ U) :
    ∃ r > 0, ∃ H : ℂ → ℂ, Qj ℝ ∞ H ∧
      DifferentiableOn ℂ H (ball x r) ∧ F =ᵐ[volume.restrict (ball x r)] H := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have aiw : 0 < r / 4 := by positivity
  let χ : ContDiffBump (0 : ℂ) :=
    { rIn := r / 8
      rOut := r / 4
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let oF (z : ℂ) : ℂ := χ z
  have hc : Qj ℝ ∞ oF := ofRealCLM.contDiff.comp χ.contDiff
  have hcs : Qf oF :=
    χ.hasCompactSupport.comp_left (g := fun a : ℝ => (a : ℂ)) ofReal_zero
  have hc1 : oF =ᶠ[𝓝 (0 : ℂ)] fun _ => 1 := by
    filter_upwards [χ.eventuallyEq_one] with z hz
    change (χ z : ℂ) = 1
    rw [hz]
    simp
  have dMU : tsupport oF ⊆ closedBall (0 : ℂ) (r / 4) := by
    apply closure_minimal ?_ isClosed_closedBall
    intro z hz
    have hχ : z ∈ Function.support (χ : ℂ → ℝ) := by
      intro hz0
      exact hz (by simp only [oF, hz0, ofReal_zero])
    rw [χ.support_eq] at hχ
    exact ball_subset_closedBall hχ
  obtain ⟨k, hk, hks, _hksub, t4P⟩ := t4N hc hcs hc1
  let L := ContinuousLinearMap.mul ℝ ℂ
  let H : ℂ → ℂ := k ⋆[L, volume] F
  have hH : Qj ℝ ∞ H := hks.contDiff_convolution_left L hk hF.locallyIntegrable
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let φ (n : ℕ) : ContDiffBump (0 : ℂ) :=
    { rIn := δ n / 3
      rOut := δ n
      rIn_pos := div_pos (hδ n) (by norm_num)
      rIn_lt_rOut := by linarith [hδ n] }
  let j (n : ℕ) (z : ℂ) : ℂ := (φ n).normed volume z
  let f (n : ℕ) : ℂ → ℂ := j n ⋆[L, volume] F
  have hj (n : ℕ) : Qj ℝ ∞ (j n) :=
    ofRealCLM.contDiff.comp (φ n).contDiff_normed
  have hjs (n : ℕ) : Qf (j n) :=
    (φ n).hasCompactSupport_normed.comp_left (g := fun a : ℝ => (a : ℂ)) ofReal_zero
  have t4Q (n : ℕ) : tsupport (j n) ⊆ closedBall (0 : ℂ) (δ n) := by
    apply closure_minimal ?_ isClosed_closedBall
    intro z hz
    have hz' : z ∈ Function.support ((φ n).normed volume) := by
      intro hz0
      exact hz (by simp only [j, hz0, ofReal_zero])
    rw [(φ n).support_normed_eq] at hz'
    exact ball_subset_closedBall hz'
  have aap (n : ℕ) (G : ℂ → ℂ) :
      (j n ⋆[L, volume] G) =
        (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G := by
    funext z
    apply integral_congr_ae
    filter_upwards [] with w
    simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply, j,
      real_smul, L]
  have hf (n : ℕ) : Qj ℝ ∞ (f n) :=
    (hjs n).contDiff_convolution_left L (hj n) hF.locallyIntegrable
  have cQ : ∀ᶠ n in atTop, δ n < r / 4 := hδ0.eventually (gt_mem_nhds aiw)
  have hrep (y : ℂ) (hy : y ∈ ball x (r / 4)) :
      ∀ᶠ n in atTop, (k ⋆[L, volume] f n) y = f n y := by
    filter_upwards [cQ] with n hn
    let G (z : ℂ) := f n (y - z)
    have hG : Qj ℝ ∞ G := (hf n).comp (contDiff_const.sub contDiff_id)
    have hbar (z : ℂ) (hz : z ∈ tsupport oF) : ahO G z = 0 := by
      have hfn : ahO (f n) (y - z) = 0 := by
        apply om6 (hj n) (hjs n) hF.locallyIntegrable
          aaj (y - z)
        intro w hw
        apply hsub
        have hwz : dist w (y - z) ≤ δ n := by
          have he := mem_closedBall_zero_iff.mp (t4Q n hw)
          simpa only [dist_eq_norm, norm_sub_rev] using he
        have hzy : dist (y - z) y ≤ r / 4 := by
          simpa only [dist_eq_norm, sub_sub_cancel_left, norm_neg] using
            mem_closedBall_zero_iff.mp (dMU hz)
        have hy' := mem_ball.mp hy
        exact mem_ball.mpr ((dist_triangle w (y - z) x).trans_lt (by
          have ht := dist_triangle (y - z) y x
          linarith))
      have hd := ((hf n).differentiable (by simp) (y - z)).hasFDerivAt.comp z
        ((hasFDerivAt_const y z).sub (hasFDerivAt_id z))
      change HasFDerivAt G _ z at hd
      have he : ahO G z = -ahO (f n) (y - z) := by
        simp only [ahO, hd.fderiv, bfo, smul_apply, add_apply,
          ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
          zero_sub, neg_apply, ContinuousLinearMap.id_apply, map_neg, smul_eq_mul]
        ring
      rw [he, hfn, neg_zero]
    have he := t4P G hG hbar
    change (∫ z, k z * f n (y - z)) = f n y
    simpa only [G, sub_zero] using he
  have hlim : ∀ᵐ y ∂volume, Tendsto (fun n => f n y) atTop (𝓝 (F y)) := by
    have hratio : ∀ᶠ n in atTop, (φ n).rOut ≤ 3 * (φ n).rIn :=
      Eventually.of_forall fun n => by change δ n ≤ 3 * (δ n / 3); linarith
    have hh := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := φ) hδ0 hratio hF.locallyIntegrable
    simpa only [f, aap] using hh
  have t4R : ∀ y : ℂ, Tendsto (fun n => (j n ⋆[L, volume] H) y) atTop (𝓝 (H y)) := by
    intro y
    have hh := om5
      hH.continuous.locallyIntegrable isOpen_univ hH.continuous.continuousOn φ hδ0
    simpa only [aap] using hh.tendsto_at (mem_univ y)
  have heq : F =ᵐ[volume.restrict (ball x (r / 4))] H := by
    filter_upwards [ae_restrict_of_ae hlim, ae_restrict_mem measurableSet_ball] with y hy azk
    have gre := t4R y
    have t4S : Tendsto (fun n => f n y) atTop (𝓝 (H y)) := by
      apply gre.congr'
      filter_upwards [hrep y azk] with n hn
      have hcomm := congrFun (t4O hk.continuous hks
        (hj n).continuous (hjs n) hF) y
      exact hcomm.symm.trans hn
    exact tendsto_nhds_unique hy t4S
  refine ⟨r / 4, aiw, H, hH, ?_, heq⟩
  apply omZ hH.continuous.locallyIntegrable
    isOpen_ball hH.continuous.continuousOn
  intro ψ hψ oqu
  have b5u : ball x (r / 4) ⊆ U :=
    (ball_subset_ball (by linarith)).trans hsub
  have af3 := aaj ψ hψ (oqu.trans b5u)
  rw [← af3]
  apply integral_congr_ae
  have heq' : ∀ᵐ z ∂volume, z ∈ ball x (r / 4) → F z = H z :=
    (ae_restrict_iff' measurableSet_ball).mp heq
  filter_upwards [heq'] with z hz
  by_cases hzb : z ∈ ball x (r / 4)
  · rw [hz hzb]
  · have hdψ : ahO ψ z = 0 := by
      change bfo (fderiv ℝ ψ z) = 0
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hzb (oqu h)), map_zero]
    rw [hdψ, zero_mul, zero_mul]
end PoincareMT.avb
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
section Curves
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def tBd {J : Set ℝ} (F : bY n M J) (J' : Set ℝ)
    (hsub : J' ⊆ J) (tBe : J'.OrdConnected) (tBf : J'.Nontrivial) :
    bY n M J' where
  metric := F.metric
  connection := F.connection
  interval := tBe
  nontrivial := tBf
  smooth := F.smooth.mono (Set.prod_mono hsub Set.Subset.rfl)
  equation t ht x v w := (F.equation t (hsub ht) x v w).mono hsub
def bkh {J : Set ℝ} (F : bY n M J) (s t : ℝ)
    (hsub : Set.Icc s t ⊆ J) (hst : s < t) : bY n M (Set.Icc s t) :=
  tBd F (Set.Icc s t) hsub Set.ordConnected_Icc
    ⟨s, ⟨le_rfl, hst.le⟩, t, ⟨hst.le, le_rfl⟩, hst.ne⟩
variable {a b : ℝ}
def kWl {F : bY n M (Set.Icc a b)}
    {circumference : ℝ} (P : oY.ac5 F circumference)
    (s t : ℝ) (hsub : Set.Icc s t ⊆ Set.Icc a b) (hst : s < t) :
    oY.ac5 (bkh F s t hsub hst) circumference where
  circle := P.circle
  charts := P.charts
  flow := bkh P.flow s t hsub hst
  ahN := P.ahN
theorem b0q {F : bY n M (Set.Icc a b)} {c : ℝ → ℝ → M}
    (h : aeE F c) : akG F c (Set.Icc a b) where
  aIH := Set.Subset.rfl
  periodic := h.periodic
  wA_regular := h.wA_regular
  bE3 := by
    simpa only [interior_Icc] using h.aoa.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  immersed := h.immersed
  continuous := h.continuous
  bbX := h.bbX
  bdC := h.bdC
  equation := by simpa only [interior_Icc] using h.equation
theorem gqP {F : bY n M (Set.Icc a b)} {c : ℝ → ℝ → M} :
    bxP F c (Set.Icc a b) ↔ aeE F c := by
  constructor
  · intro h
    exact {
      periodic := h.1.periodic
      wA_regular := h.1.wA_regular
      aoa := by simpa only [interior_Icc] using h.2
      immersed := h.1.immersed
      continuous := h.1.continuous
      bbX := h.1.bbX
      bdC := h.1.bdC
      equation := by simpa only [interior_Icc] using h.1.equation }
  · intro h
    exact ⟨b0q h, by simpa only [interior_Icc] using h.aoa⟩
theorem bLl {F : bY n M (Set.Icc a b)}
    {c : ℝ → ℝ → M} {J : Set ℝ} (h : bxP F c J)
    (s t : ℝ) (hJ : Set.Icc s t ⊆ J) (hst : s < t) :
    aeE (bkh F s t (hJ.trans h.1.aIH) hst) c := by
  have hi : Set.Ioo s t ⊆ interior J := by
    simpa only [interior_Icc] using interior_mono hJ
  exact {
    periodic := fun r hr => h.1.periodic r (hJ hr)
    wA_regular := fun r hr => h.1.wA_regular r (hJ hr)
    aoa := h.2.mono (Set.prod_mono Set.Subset.rfl hi)
    immersed := fun r hr => h.1.immersed r (hJ hr)
    continuous := h.1.continuous.mono (Set.prod_mono Set.Subset.rfl hJ)
    bbX := h.1.bbX.mono (Set.prod_mono Set.Subset.rfl hJ)
    bdC := h.1.bdC.mono (Set.prod_mono Set.Subset.rfl hJ)
    equation := fun r hr => h.1.equation r (hi hr) }
theorem dlF {F : bY n M (Set.Icc a b)} {K0 K1 K2 : ℝ}
    (h : awg F K0 K1 K2) (s t : ℝ)
    (hsub : Set.Icc s t ⊆ Set.Icc a b) (hst : s < t) :
    awg (bkh F s t hsub hst) K0 K1 K2 where
  cPK r hr := h.cPK r (hsub hr)
  e4_derivative r hr := h.e4_derivative r (hsub hr)
  e4 r hr := h.e4 r (hsub hr)
theorem tBg [T2Space M] [SecondCountableTopology M]
    (cZh : dOo.{u}) {F : bY n M (Set.Icc a b)}
    (hcompact : Ql (Set.univ : Set M)) {K0 K1 K2 : ℝ}
    (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (af6 : awg F K0 K1 K2)
    {c : ℝ → ℝ → M} {J : Set ℝ} (hc : bxP F c J)
    (s t : ℝ) (hJ : Set.Icc s t ⊆ J) (hst : s < t) :
    epu
      (bkh F s t (hJ.trans hc.1.aIH) hst) c K0 K1 K2 := by
  obtain ⟨E⟩ := cZh n M s t
    (bkh F s t (hJ.trans hc.1.aIH) hst) hcompact
  exact (E.hOx.estimates K0 K1 K2 hK0 hK1 hK2
    (dlF af6 s t (hJ.trans hc.1.aIH) hst)
    c (bLl hc s t hJ hst)).1
end Curves
section Labels
end Labels
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped ContDiff intervalIntegral
namespace PoincareMT
theorem fcv (N : ℕ) (x : ℝ) :
    Qm (aM1 N) (aPH N x) x := by
  have hc := (d45 N).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
theorem gqR (N : ℕ) : Qj ℝ ∞ (aM1 N) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (fcv N x).differentiableAt, ?_⟩
  have hderiv : deriv (aM1 N) = aPH N :=
    funext fun x => (fcv N x).deriv
  rw [hderiv]
  exact d45 N
theorem gqS (N : ℕ) : aM1 N 0 = 0 := by
  simp only [aM1, intervalIntegral.integral_same]
theorem tB7 {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : x ∉ Set.range (fun j : ℤ => (j : ℝ) * agY N)) :
    0 < aPH N x := by
  have harg : 0 < 1 - Real.cos ((N : ℝ) * x) := by
    apply sub_pos.mpr
    apply lt_of_le_of_ne (Real.cos_le_one _)
    intro h
    obtain ⟨j, hj⟩ := (Real.cos_eq_one_iff _).mp h
    apply hx
    refine ⟨j, ?_⟩
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0)
    rw [mul_left_comm, bLm hN]
    exact hj
  exact div_pos (mul_pos (bve hN) (expNegInvGlue.pos_of_pos harg))
    (gqQ hN)
theorem fHp {N : ℕ} (hN : 0 < N) :
    StrictMono (aM1 N) := by
  intro x y hxy
  have hc := (d45 N).continuous
  have hdense := (Set.countable_range (fun j : ℤ => (j : ℝ) * agY N)).dense_compl ℝ
  obtain ⟨z, hz, hxz, hzy⟩ := hdense.exists_between hxy
  have hpos : 0 < ∫ s in x..y, aPH N s := by
    apply intervalIntegral.integral_pos hxy hc.continuousOn
      (fun s _ => kWq hN s)
    exact ⟨z, ⟨hxz.le, hzy.le⟩, tB7 hN hz⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x y)
  change (∫ s in (0 : ℝ)..x, aPH N s) < ∫ s in (0 : ℝ)..y, aPH N s
  linarith
theorem kWr {N : ℕ} (hN : 0 < N) (x : ℝ) :
    aM1 N (x + agY N) = aM1 N x + agY N := by
  unfold aM1
  rw [(hOX hN).intervalIntegral_add_eq_add 0 x
    (fun s t => (d45 N).continuous.intervalIntegrable s t)]
  rw [zero_add, joS hN]
theorem kWs {N : ℕ} (hN : 0 < N) (x : ℝ) :
    aM1 N (x + c9) = aM1 N x + c9 := by
  have hiter (k : ℕ) : aM1 N (x + (k : ℝ) * agY N) =
      aM1 N x + (k : ℝ) * agY N := by
    induction k with
    | zero => simp only [Nat.cast_zero, zero_mul, add_zero]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, kWr hN, ih]
      ring
  simpa only [bLm hN, c9] using hiter N
theorem fHq {N : ℕ} (hN : 0 < N) :
    ∃ e : Jd c9 ≃ₜ Jd c9,
      ∀ x : ℝ, e (x : Jd c9) = (aM1 N x : Jd c9) := by
  exact AddCircle.tB8 Real.two_pi_pos
    (gqR N).continuous (fHp hN)
    (kWs hN)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem tEO
    (F : bY n M (Icc a b))
    {s T U : ℝ} (hsT : s < T) (hTU : T < U)
    {e : M → W} (he : Qv (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {O : Set W} (hO : IsOpen O) (heO : range e ⊆ O)
    {ρ : W → M} (hρ : Qi 𝓘(ℝ, W) (𝓡 n) ∞ ρ O)
    (hρe : ∀ p, ρ (e p) = p)
    {c : ℝ → ℝ → M}
    (hleft : akG F c (Icc s T))
    (hright : akG F c (Icc T U)) :
    akG F c (Icc s U) := by
  have hcover : (univ ×ˢ Icc s U : Set (ℝ × ℝ)) ⊆
      (univ ×ˢ Icc s T) ∪ (univ ×ˢ Icc T U) := by
    intro z hz
    by_cases ht : z.2 ≤ T
    · exact Or.inl ⟨mem_univ _, hz.2.1, ht⟩
    · exact Or.inr ⟨mem_univ _, (lt_of_not_ge ht).le, hz.2.2⟩
  have hvalue := (hleft.continuous.union_of_isClosed hright.continuous
    (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)).mono hcover
  have aev := (hleft.bbX.union_of_isClosed hright.bbX
    (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)).mono hcover
  have acn := (hleft.bdC.union_of_isClosed hright.bdC
    (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)).mono hcover
  have ag1 (t : ℝ) (ht : t ∈ Icc s U) :
      Qv 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun x => c x t) := by
    by_cases h : t ≤ T
    · exact hleft.wA_regular t ⟨ht.1, h⟩
    · exact hright.wA_regular t ⟨(lt_of_not_ge h).le, ht.2⟩
  let q : ℝ → ℝ → W := fun x t => e (c x t)
  let P : ℝ → ℝ → W := fun x t => deriv (fun y => q y t) x
  let H : ℝ → ℝ → W := fun x t =>
    mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x)
  have jpA := b9I hleft he
  have jpB := b9I hright he
  have hq : Qh (Function.uncurry q) (univ ×ˢ Icc s U) :=
    (jpA.2.2.1.union_of_isClosed jpB.2.2.1
      (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)).mono hcover
  have hP : Qh (Function.uncurry P) (univ ×ˢ Icc s U) :=
    (jpA.2.2.2.1.union_of_isClosed jpB.2.2.2.1
      (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)).mono hcover
  have hH : Qh (Function.uncurry H) (univ ×ˢ Icc s U) :=
    (jpA.2.2.2.2.union_of_isClosed jpB.2.2.2.2
      (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)).mono hcover
  have oD (x t : ℝ) (ht : t ∈ Icc s U) :
      Qm (fun y => q y t) (P x t) x := by
    have hq2 : Qj ℝ 2 (fun y => q y t) := by
      by_cases htT : t ≤ T
      · exact jpA.1 t ⟨ht.1, htT⟩
      · exact jpB.1 t ⟨(lt_of_not_ge htT).le, ht.2⟩
    exact (hq2.differentiable (by norm_num) x).hasDerivAt
  have kX1 := (epw hleft he).2
  have jpC := (epw hright he).2
  have bZu (x : ℝ) : Qh (q x) (Icc s U) :=
    hq.comp (s := Icc s U) (f := fun t : ℝ => (x, t))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨mem_univ _, ht⟩)
  have cZl (x : ℝ) : Qh (H x) (Icc s U) :=
    hH.comp (s := Icc s U) (f := fun t : ℝ => (x, t))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨mem_univ _, ht⟩)
  have ofP (x t : ℝ) (ht : t ∈ Icc s T) :
      (∫ r in s..t, H x r) = q x t - q x s := by
    have hsub : Icc s t ⊆ Icc s U := Icc_subset_Icc_right (ht.2.trans hTU.le)
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((bZu x).mono hsub) _
      (ContinuousOn.intervalIntegrable_of_Icc ht.1 ((cZl x).mono hsub))
    intro r hr
    exact kX1 r (by rw [interior_Icc]; exact ⟨hr.1, hr.2.trans_le ht.2⟩) x
  have tEP (x t : ℝ) (ht : t ∈ Icc T U) :
      (∫ r in T..t, H x r) = q x t - q x T := by
    have hsub : Icc T t ⊆ Icc s U := Icc_subset_Icc hsT.le ht.2
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((bZu x).mono hsub) _
      (ContinuousOn.intervalIntegrable_of_Icc ht.1 ((cZl x).mono hsub))
    intro r hr
    exact jpC r (by rw [interior_Icc]; exact ⟨hr.1, hr.2.trans_le ht.2⟩) x
  have anz (x t : ℝ) (ht : t ∈ Icc s U) :
      q x t = q x s + ∫ r in s..t, H x r := by
    by_cases htT : t ≤ T
    · rw [ofP x t ⟨ht.1, htT⟩]
      abel
    have hTt : T ≤ t := (lt_of_not_ge htT).le
    have hl : Qq (H x) volume s T :=
      ContinuousOn.intervalIntegrable_of_Icc hsT.le
        ((cZl x).mono (Icc_subset_Icc_right hTU.le))
    have hr : Qq (H x) volume T t :=
      ContinuousOn.intervalIntegrable_of_Icc hTt
        ((cZl x).mono (Icc_subset_Icc hsT.le ht.2))
    rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,
      ofP x T ⟨hsT.le, le_rfl⟩, tEP x t ⟨hTt, ht.2⟩]
    abel
  have htime (x t : ℝ) (ht : t ∈ Ioo s U) : Qm (q x) (H x t) t :=
    jpq (hsT.trans hTU).le
      (ContinuousOn.intervalIntegrable_of_Icc (hsT.trans hTU).le (cZl x))
      (cZl x) (Filter.EventuallyEq.rfl) (anz x) ht
  let D : Set (ℝ × ℝ) := univ ×ˢ Ioo s U
  have hD : IsOpen D := isOpen_univ.prod isOpen_Ioo
  let L : W →L[ℝ] (ℝ →L[ℝ] W) := ContinuousLinearMap.smulRightL ℝ ℝ W 1
  have fcO : Qk ℝ 1 (Function.uncurry q) D := by
    apply ofg hD
      (f₁ := fun x t => L (P x t)) (f₂ := fun x t => L (H x t))
    · exact (L.continuous.comp_continuousOn hP).mono
        (prod_mono Subset.rfl Ioo_subset_Icc_self)
    · exact (L.continuous.comp_continuousOn hH).mono
        (prod_mono Subset.rfl Ioo_subset_Icc_self)
    · exact fun z hz => (oD z.1 z.2 (Ioo_subset_Icc_self hz.2)).hasFDerivAt
    · exact fun z hz => (htime z.1 z.2 hz.2).hasFDerivAt
  have cPV : Qi 𝓘(ℝ, ℝ × ℝ) (𝓡 n) 1
      (fun z : ℝ × ℝ => c z.1 z.2) D :=
    ((hρ.of_le (by norm_num)).comp fcO.contMDiffOn
      (fun z _ => heO (mem_range_self (c z.1 z.2)))).congr
        (fun z _ => (hρe (c z.1 z.2)).symm)
  have eLm := (boq he hO heO hρ hρe).2.2
  refine
    { aIH := ?_
      periodic := ?_
      wA_regular := ag1
      bE3 := by simpa only [interior_Icc] using cPV
      immersed := ?_
      continuous := hvalue
      bbX := aev
      bdC := acn
      equation := ?_ }
  · intro t ht
    by_cases h : t ≤ T
    · exact hleft.aIH ⟨ht.1, h⟩
    · exact hright.aIH ⟨(lt_of_not_ge h).le, ht.2⟩
  · intro t ht
    by_cases h : t ≤ T
    · exact hleft.periodic t ⟨ht.1, h⟩
    · exact hright.periodic t ⟨(lt_of_not_ge h).le, ht.2⟩
  · intro t ht
    by_cases h : t ≤ T
    · exact hleft.immersed t ⟨ht.1, h⟩
    · exact hright.immersed t ⟨(lt_of_not_ge h).le, ht.2⟩
  · intro t ht x
    have ht' : t ∈ Ioo s U := by simpa only [interior_Icc] using ht
    have hd := htime x t ht'
    have hchain := mfderiv_comp t
      ((hρ.contMDiffAt (hO.mem_nhds (heO (mem_range_self (c x t))))).mdifferentiableAt
        (by simp)) hd.differentiableAt.mdifferentiableAt
    have hv := congrArg (fun A : ℝ →L[ℝ] Qb (𝓡 n) (ρ (q x t)) => A 1) hchain
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at hv
    have heq : (fun r => ρ (q x r)) = (fun r => c x r) :=
      funext (fun r => hρe (c x r))
    change jV (fun r => ρ (q x r)) t =
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q x t) ((1 : ℝ) • H x t) at hv
    have hv' : jV (fun r => ρ (q x r)) t =
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q x t) (H x t) := by
      simpa only [one_smul] using! hv
    rw [heq] at hv'
    exact hv'.trans (eLm (c x t) (adK F c t x))
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
namespace PoincareMT.u9
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
theorem tDt (hlocal : b46 F)
    (gamma : ℝ → M) (hper : Function.Periodic gamma c9)
    (hreg : Qv 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma)
    (ajq : ∀ x, jV (n := n) gamma x ≠ 0) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ T, a < T → T ≤ b → ∀ c : ℝ → ℝ → M,
      akG F c (Icc a T) → (∀ x, c x a = gamma x) →
        ∀ t ∈ Icc a T, ∀ x, ah2 F c t x ≤ K) :
    ∃ c : ℝ → ℝ → M, akG F c (Icc a b) ∧
      (∀ x, c x a = gamma x) ∧ bom F c (Icc a b) := by
  classical
  let E : Set ℝ := {s | a < s ∧ s ≤ b ∧ ∃ c : ℝ → ℝ → M,
    akG F c (Icc a s) ∧ ∀ x, c x a = gamma x}
  obtain ⟨T0, hT0, dy1, c0, hc0, fcG, _⟩ :=
    hlocal.kWd gamma hper hreg ajq
  have hE0 : T0 ∈ E := ⟨hT0, dy1, c0, hc0, fcG⟩
  have hne : E.Nonempty := ⟨T0, hE0⟩
  have hbd : BddAbove E := ⟨b, fun s hs => hs.2.1⟩
  let T := sSup E
  have haT : a < T := hT0.trans_le (le_csSup hbd hE0)
  have hTb : T ≤ b := csSup_le hne (fun s hs => hs.2.1)
  choose C hC oC using (fun s : E => s.property.2.2)
  have hagree (s r : E) (t : ℝ) (ht : t ∈ Icc a (min (s : ℝ) (r : ℝ))) :
      ∀ x, C s x t = C r x t :=
    hlocal.kWe (min (s : ℝ) (r : ℝ)) (lt_min s.property.1 r.property.1)
      ((min_le_left _ _).trans s.property.2.1) (C s) (C r)
      (bsM (hC s) (Icc_subset_Icc le_rfl (min_le_left _ _)))
      (bsM (hC r) (Icc_subset_Icc le_rfl (min_le_right _ _)))
      (fun x => (oC s x).trans (oC r x).symm) t ht
  have habove (t : ℝ) (ht : t ∈ Ico a T) : ∃ s : E, t < (s : ℝ) := by
    obtain ⟨s, hs, hts⟩ := (lt_csSup_iff hbd hne).mp ht.2
    exact ⟨⟨s, hs⟩, hts⟩
  choose endpoint ao4 using habove
  let c (x t : ℝ) : M := if ht : t ∈ Ico a T then C (endpoint t ht) x t else gamma x
  have acM (s : E) (t : ℝ) (ht : t ∈ Ico a T) (hts : t ≤ (s : ℝ)) :
      ∀ x, c x t = C s x t := by
    intro x
    dsimp only [c]
    rw [dif_pos ht]
    exact hagree (endpoint t ht) s t ⟨ht.1, le_min (ao4 t ht).le hts⟩ x
  have tDu (x : ℝ) : c x a = gamma x :=
    (acM ⟨T0, hE0⟩ a ⟨le_rfl, haT⟩ hT0.le x).trans (oC ⟨T0, hE0⟩ x)
  have hc : akG F c (Ico a T) := by
    apply tDv
    intro t ht
    let s := endpoint t ht
    obtain ⟨r, htr, hrs⟩ := exists_between (ao4 t ht)
    have hsT : (s : ℝ) ≤ T := le_csSup hbd s.property
    have hrT : r < T := hrs.trans_le hsT
    refine ⟨r, htr, hrT, ?_⟩
    apply gq8 (bsM (hC s) (Icc_subset_Icc le_rfl hrs.le))
    exact fun y hy => acM s y ⟨hy.1, hy.2.trans_lt hrT⟩ (hy.2.trans hrs.le)
  have acn (t : ℝ) (ht : t ∈ Ico a T) (x : ℝ) :
      ah2 F c t x ≤ K := by
    let s := endpoint t ht
    rw [oeM F (acM s t ht (ao4 t ht).le)]
    exact hbound s s.property.1 s.property.2.1 (C s) (hC s) (oC s)
      t ⟨ht.1, (ao4 t ht).le⟩ x
  obtain ⟨T', hTT', hS7, hstrict, d, hd, hdc⟩ :=
    hlocal.continuation T haT hTb c hc K hK acn
  have oeN (x : ℝ) : d x a = gamma x :=
    (hdc a ⟨le_rfl, haT⟩ x).trans (tDu x)
  have tDw : T' ∈ E := ⟨haT.trans_le hTT', hS7, d, hd, oeN⟩
  have tDx : T' ≤ T := le_csSup hbd tDw
  have hTeq : T = b := by
    apply le_antisymm hTb
    by_contra! h
    exact (not_lt_of_ge tDx) (hstrict h)
  have tDy : T' = b := le_antisymm hS7 (hTeq ▸ hTT')
  have oeO : akG F d (Icc a b) := tDy ▸ hd
  exact ⟨d, oeO, oeN,
    hlocal.odB b (haT.trans_le hTb) le_rfl
      (Icc a b) (Or.inl rfl) d oeO⟩
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.u9
theorem tKf
    {X Y : Type*} [Qc Y] [T2Space Y]
    {c d : X → ℝ → Y} {a b : ℝ}
    (hc : ∀ x, Qh (c x) (Icc a b))
    (hd : ∀ x, Qh (d x) (Icc a b))
    (oC : ∀ x, c x a = d x a)
    (yI : ∀ s ∈ Ico a b, (∀ x, c x s = d x s) →
      ∃ r, s < r ∧ ∀ t ∈ Icc s r, t ≤ b → ∀ x, c x t = d x t) :
    ∀ t ∈ Icc a b, ∀ x, c x t = d x t := by
  let E : Set ℝ := {t | ∀ x, c x t = d x t}
  have hclosed : IsClosed (E ∩ Icc a b) := by
    have hc' : Qh (fun t x => c x t) (Icc a b) := continuousOn_pi.mpr hc
    have hd' : Qh (fun t x => d x t) (Icc a b) := continuousOn_pi.mpr hd
    convert isClosed_Icc.isClosed_eq hc' hd' using 1
    ext t
    simp only [E, mem_inter_iff, mem_ofPred_eq, funext_iff]
    exact and_comm
  apply hclosed.Icc_subset_of_forall_mem_nhdsWithin oC
  intro s hs
  obtain ⟨r, hsr, hagree⟩ := yI s hs.2 hs.1
  filter_upwards [Ioo_mem_nhdsGT hsr, Ioo_mem_nhdsGT hs.2.2] with t htr htb
  exact hagree t ⟨htr.1.le, htr.2.le⟩ htb.2.le
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
theorem tKg
    (hclosed : ∀ T : ℝ, a < T → T ≤ b → ∀ c d : ℝ → ℝ → M,
      akG F c (Icc a T) →
      akG F d (Icc a T) →
      (∀ x, c x a = d x a) → ∀ t ∈ Icc a T, ∀ x, c x t = d x t)
    {T : ℝ} (_haT : a < T) (hTb : T ≤ b)
    {c d : ℝ → ℝ → M}
    (hc : akG F c (Ico a T))
    (hd : akG F d (Ico a T))
    (oC : ∀ x, c x a = d x a) :
    ∀ t ∈ Ico a T, ∀ x, c x t = d x t := by
  intro t ht
  obtain ⟨s, hts, hsT⟩ := exists_between ht.2
  have hsub : Icc a s ⊆ Ico a T := fun _ hy => ⟨hy.1, hy.2.trans_lt hsT⟩
  exact hclosed s (ht.1.trans_lt hts) (hsT.le.trans hTb) c d
    (bsM hc hsub) (bsM hd hsub) oC t ⟨ht.1, hts.le⟩
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
open Set Filter Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
theorem p5c
    {J : Set ℝ} (hJ : IsOpen J) {g : ℕ → ℝ → RiemannianMetric n N}
    (hg : ∀ k, ahF (g k) J) {f : ℕ → M → N}
    (hf : ∀ x : M, ∃ V, IsOpen V ∧ x ∈ V ∧
      ∀ᶠ k in atTop, Qi (𝓡 n) (𝓡 n) ∞ (f k) V)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M} (he : Qi (𝓡 n) (𝓡 n) ∞ e U) :
    ∀ z ∈ J ×ˢ U, ∃ W, IsOpen W ∧ z ∈ W ∧
      ∀ᶠ k in atTop, Qk ℝ ∞
        (fun y : ℝ × Qa ℝ (Fin n) =>
          (g k y.1).c7 (f k ∘ e) y.2) W := by
  intro z hz
  obtain ⟨V, hV, hzV, hfV⟩ := hf (e z.2)
  let U' := U ∩ e ⁻¹' V
  have hU' : IsOpen U' := he.continuousOn.isOpen_inter_preimage hU hV
  refine ⟨J ×ˢ U', hJ.prod hU', ⟨hz.1, hz.2, hzV⟩, ?_⟩
  filter_upwards [hfV] with k hk p hp
  exact ((hg k).cbK hJ
    ((hk.contMDiffAt (hV.mem_nhds hp.2.2)).comp p.2
      (he.contMDiffAt (hU.mem_nhds hp.2.1))) hp.1).contDiffWithinAt
theorem yDr
    {ι : Type*} (q : ι → M) (hcover : ∀ x : M, ∃ i, x ∈ (extChartAt (𝓡 n) (q i)).source)
    {J : Set ℝ} (hJ : IsOpen J) {g : ℕ → ℝ → RiemannianMetric n N}
    {g₀ : ℝ → RiemannianMetric n M}
    (hg : ∀ k, ahF (g k) J) (hg₀ : ahF g₀ J)
    {f : ℕ → M → N}
    (hf : ∀ x : M, ∃ V, IsOpen V ∧ x ∈ V ∧
      ∀ᶠ k in atTop, Qi (𝓡 n) (𝓡 n) ∞ (f k) V)
    (nQ : ∀ i r K, Ql K → K ⊆ J ×ˢ (extChartAt (𝓡 n) (q i)).target →
      Qt
        (fun k => iteratedFDeriv ℝ r (fun z : ℝ × Qa ℝ (Fin n) =>
          (g k z.1).c7 (f k ∘ (extChartAt (𝓡 n) (q i)).symm) z.2))
        (iteratedFDeriv ℝ r (fun z : ℝ × Qa ℝ (Fin n) =>
          (g₀ z.1).c7 (extChartAt (𝓡 n) (q i)).symm z.2)) atTop K)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M} (he : Qi (𝓡 n) (𝓡 n) ∞ e U)
    (r : ℕ) {K : Set (ℝ × Qa ℝ (Fin n))}
    (hK : Ql K) (hKU : K ⊆ J ×ˢ U) :
    Qt
      (fun k => iteratedFDeriv ℝ r (fun z : ℝ × Qa ℝ (Fin n) =>
        (g k z.1).c7 (f k ∘ e) z.2))
      (iteratedFDeriv ℝ r (fun z : ℝ × Qa ℝ (Fin n) =>
        (g₀ z.1).c7 e z.2)) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact (hJ.prod hU)).mp ?_ K hKU hK
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z hz
  obtain ⟨i, hi⟩ := hcover (e z.2)
  obtain ⟨O, hO, hzO, hfO⟩ := hf (e z.2)
  let c := extChartAt (𝓡 n) (q i)
  let V := U ∩ e ⁻¹' (c.source ∩ O)
  have hV : IsOpen V := he.continuousOn.isOpen_inter_preimage hU
    ((isOpen_extChartAt_source (I := 𝓡 n) (q i)).inter hO)
  have hzV : z.2 ∈ V := ⟨hz.2, hi, hzO⟩
  let α : Qa ℝ (Fin n) → Qa ℝ (Fin n) := c ∘ e
  have hα : Qk ℝ ∞ α V := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (contMDiffOn_extChartAt (n := ∞) (x := q i)).comp (he.mono inter_subset_left)
      (fun _ hx => by simpa only [c, extChartAt_source, mem_preimage] using hx.2.1)
  have hαV : MapsTo α V c.target := fun x hx => c.map_source hx.2.1
  have hB₀ : Qk ℝ ∞ (fun y : ℝ × Qa ℝ (Fin n) =>
      (g₀ y.1).c7 c.symm y.2) (J ×ˢ c.target) := by
    intro y hy
    exact (hg₀.cbK hJ
      ((contMDiffOn_extChartAt_symm (n := ∞) (q i)).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 n) (q i)).mem_nhds hy.2)) hy.1).contDiffWithinAt
  have adx := p5m hJ hV
    (isOpen_extChartAt_target (I := 𝓡 n) (q i)) hα hαV hB₀
    (p5c hJ hg hf
      (isOpen_extChartAt_target (I := 𝓡 n) (q i)) (contMDiffOn_extChartAt_symm (n := ∞) (q i)))
    (nQ i)
  let W := J ×ˢ V
  have hW : IsOpen W := hJ.prod hV
  obtain ⟨A, ⟨hAn, hA⟩, hAW⟩ := (compact_basis_nhds z).mem_iff.mp (hW.mem_nhds ⟨hz.1, hzV⟩)
  refine ⟨A, nhdsWithin_le_nhds hAn, ((adx r A hA hAW).congr ?_).congr_right ?_⟩
  · filter_upwards [hfO] with k hk y hy
    have heq : EqOn
        (fun p : ℝ × Qa ℝ (Fin n) =>
          ((g k p.1).c7 (f k ∘ c.symm) (α p.2)).bilinearComp
            (fderiv ℝ α p.2) (fderiv ℝ α p.2))
        (fun p : ℝ × Qa ℝ (Fin n) =>
          (g k p.1).c7 (f k ∘ e) p.2) W := by
      intro p hp
      have hcs : c.symm (α p.2) = e p.2 := c.left_inv hp.2.2.1
      have hψ : Qr (𝓡 n) (𝓡 n) (f k ∘ c.symm) (α p.2) := by
        have hh := hk.contMDiffAt (hO.mem_nhds hp.2.2.2)
        rw [← hcs] at hh
        exact (hh.comp _ ((contMDiffOn_extChartAt_symm (n := ∞) (q i)).contMDiffAt
          ((isOpen_extChartAt_target (I := 𝓡 n) (q i)).mem_nhds (hαV hp.2)))).mdifferentiableAt
            (by simp)
      have bzH : (f k ∘ c.symm) ∘ α =ᶠ[𝓝 p.2] f k ∘ e := by
        filter_upwards [hV.mem_nhds hp.2] with x hx
        dsimp only [α, Function.comp_apply]
        rw [c.left_inv hx.2.1]
      ext v w
      exact (g k p.1).c7r hψ
        ((hα.contDiffAt (hV.mem_nhds hp.2)).differentiableAt (by simp)) bzH v w
    exact (baA hW heq r) (hAW hy)
  · intro y hy
    have heq : EqOn
        (fun p : ℝ × Qa ℝ (Fin n) =>
          ((g₀ p.1).c7 c.symm (α p.2)).bilinearComp
            (fderiv ℝ α p.2) (fderiv ℝ α p.2))
        (fun p : ℝ × Qa ℝ (Fin n) => (g₀ p.1).c7 e p.2) W := by
      intro p hp
      have bzH : c.symm ∘ α =ᶠ[𝓝 p.2] e := by
        filter_upwards [hV.mem_nhds hp.2] with x hx
        exact c.left_inv hx.2.1
      ext v w
      exact (g₀ p.1).c7r
        (((contMDiffOn_extChartAt_symm (n := ∞) (q i)).contMDiffAt
          ((isOpen_extChartAt_target (I := 𝓡 n) (q i)).mem_nhds (hαV hp.2))).mdifferentiableAt
            (by simp))
        ((hα.contDiffAt (hV.mem_nhds hp.2)).differentiableAt (by simp)) bzH v w
    exact (baA hW heq r) (hAW hy)
end PoincareMT.RiemannianMetric
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT
variable {n : ℕ} {M : Type u} {N : Type v}
  [Qc M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [T3Space M] [Qu M] [Qw M]
  [Qc N] [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ N] [T3Space N] [Qu N] [Qw N]
theorem aI5.mb5
    {g : RiemannianMetric n M} {h : RiemannianMetric n N}
    {f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞} {Q : ℝ}
    (H : aI5 g h f Q) (hQ : 0 < Q)
    (p : M) (r κ : ℝ) :
    (ENNReal.ofReal (κ * (Real.sqrt Q * r) ^ n) ≤
      m7 h (h.ball (f p) (Real.sqrt Q * r))) ↔
    ENNReal.ofReal (κ * r ^ n) ≤ m7 g (g.ball p r) := by
  have jg : Real.rpow Q ((n : ℝ) / 2) = Real.sqrt Q ^ n := by
    rw [Real.rpow_eq_pow, Real.rpow_div_two_eq_sqrt _ hQ.le, Real.rpow_natCast]
  have hpos : 0 < Real.sqrt Q ^ n := pow_pos (Real.sqrt_pos.mpr hQ) n
  have hne : ENNReal.ofReal (Real.sqrt Q ^ n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpos).ne'
  rw [← H.ceW, H.b4V, jg, mul_pow]
  rw [show κ * (Real.sqrt Q ^ n * r ^ n) =
    Real.sqrt Q ^ n * (κ * r ^ n) by ring]
  rw [ENNReal.ofReal_mul hpos.le]
  exact ENNReal.mul_le_mul_iff_right hne ENNReal.ofReal_ne_top
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.M30
theorem p8e (F : uO.{u})
    (b : F.alS) (t : ℝ) (ht : t ∈ (F.box b).interval)
    (x : (F.box b).carrier.carrier) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) ((F.box b).forward t ht) x) :=
  ((F.box b).flow.metric t).aXJ (F.metric t) x
    ((F.box b).amg t ht x)
theorem yNj (F : uO.{u})
    (b : F.alS) (t : ℝ) (ht : t ∈ (F.box b).interval)
    (x : (F.slice t).carrier) (hx : x ∈ range ((F.box b).forward t ht)) :
    Qs (𝓡 3) (𝓡 3) ∞ ((F.box b).inverse t ht) x ∧
      Function.Bijective (mfderiv (𝓡 3) (𝓡 3) ((F.box b).inverse t ht) x) := by
  have hi := ((F.box b).yF t ht).contMDiffAt
    (((F.box b).az5 t ht).isOpen_range.mem_nhds hx)
  refine ⟨hi, ?_⟩
  obtain ⟨y, rfl⟩ := hx
  have hf := ((F.box b).aa6 t ht).contMDiffAt (x := y)
  have heq : (F.box b).inverse t ht ∘ (F.box b).forward t ht = id :=
    funext ((F.box b).tA t ht)
  have hcomp := mfderiv_comp y (hi.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [heq, mfderiv_id] at hcomp
  apply (Function.Bijective.of_comp_iff _ (p8e F b t ht y)).mp
  change Function.Bijective
    ((mfderiv (𝓡 3) (𝓡 3) ((F.box b).inverse t ht)
      ((F.box b).forward t ht y)).comp
        (mfderiv (𝓡 3) (𝓡 3) ((F.box b).forward t ht) y))
  rw [← hcomp]
  exact Function.bijective_id
namespace Cylinder
variable {F : uO.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ}
  {M : Type v} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  {p : M → C.carrier}
theorem p8f
    (e : ∀ a : M, abI F C origin scale I {p a})
    (hI : I.OrdConnected) {a : M} {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (b : F.alS) (hbs : origin + s / scale ∈ (F.box b).interval)
    (hbt : origin + t / scale ∈ (F.box b).interval)
    (ha : (e a).forward s hs (p a) ∈ range ((F.box b).forward _ hbs))
    (hreg : Qs (𝓡 3) (𝓡 3) ∞ (fun z => (e z).forward s hs (p z)) a ∧
      Function.Bijective
        (mfderiv (𝓡 3) (𝓡 3) (fun z => (e z).forward s hs (p z)) a)) :
    Qs (𝓡 3) (𝓡 3) ∞ (fun z => (e z).forward t ht (p z)) a ∧
      Function.Bijective
        (mfderiv (𝓡 3) (𝓡 3) (fun z => (e z).forward t ht (p z)) a) := by
  let fs := fun z : M => (e z).forward s hs (p z)
  let ft := fun z : M => (e z).forward t ht (p z)
  let ib := (F.box b).inverse (origin + s / scale) hbs
  let fb := (F.box b).forward (origin + t / scale) hbt
  have iJ : ∀ᶠ z in 𝓝 a, fs z ∈ range ((F.box b).forward _ hbs) :=
    hreg.1.continuousAt.preimage_mem_nhds
      (((F.box b).az5 _ hbs).isOpen_range.mem_nhds ha)
  have heq : ft =ᶠ[𝓝 a] fb ∘ (ib ∘ fs) := by
    filter_upwards [iJ] with z hz
    exact p75 (e z) hI (mem_singleton (p z)) b (ib (fs z))
      hs hbs (((F.box b).z7 _ hbs hz).symm) t ht hbt
  have hi := yNj F b _ hbs (fs a) ha
  have hinner : Qs (𝓡 3) (𝓡 3) ∞ (ib ∘ fs) a := hi.1.comp a hreg.1
  have o9 : Qs (𝓡 3) (𝓡 3) ∞ fb (ib (fs a)) :=
    ((F.box b).aa6 _ hbt).contMDiffAt
  have yNk : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (ib ∘ fs) a) := by
    rw [mfderiv_comp a (hi.1.mdifferentiableAt (by simp))
      (hreg.1.mdifferentiableAt (by simp))]
    exact hi.2.comp hreg.2
  refine ⟨(o9.comp a hinner).congr_of_eventuallyEq heq, ?_⟩
  change Function.Bijective (mfderiv (𝓡 3) (𝓡 3) ft a)
  rw [heq.mfderiv_eq, mfderiv_comp a (o9.mdifferentiableAt (by simp))
    (hinner.mdifferentiableAt (by simp))]
  exact (p8e F b _ hbt _).comp yNk
theorem yNa
    (e : ∀ a : M, abI F C origin scale I {p a})
    (hI : I.OrdConnected) (a : M) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (oC : Qs (𝓡 3) (𝓡 3) ∞ (fun z => (e z).forward s₀ hs₀ (p z)) a ∧
      Function.Bijective
        (mfderiv (𝓡 3) (𝓡 3) (fun z => (e z).forward s₀ hs₀ (p z)) a)) :
    ∀ t (ht : t ∈ I),
      Qs (𝓡 3) (𝓡 3) ∞ (fun z => (e z).forward t ht (p z)) a ∧
        Function.Bijective
          (mfderiv (𝓡 3) (𝓡 3) (fun z => (e z).forward t ht (p z)) a) := by
  let P : I → Prop := fun t =>
    Qs (𝓡 3) (𝓡 3) ∞ (fun z => (e z).forward t.1 t.2 (p z)) a ∧
      Function.Bijective
        (mfderiv (𝓡 3) (𝓡 3) (fun z => (e z).forward t.1 t.2 (p z)) a)
  have hlocal (s : I) : ∀ᶠ t in 𝓝 s, (P s ↔ P t) ∧ (P t ↔ P s) := by
    obtain ⟨b, y, delta, hdelta, hb⟩ :=
      (e a).aAZ s.1 s.2 (p a) (mem_singleton (p a))
    obtain ⟨hbs, hse⟩ := hb s.1 s.2 (by simpa using hdelta)
    have iJ : {t : I | |t.1 - s.1| < delta} ∈ 𝓝 s := by
      apply (isOpen_lt (continuous_subtype_val.sub continuous_const).abs
        continuous_const).mem_nhds
      simpa using hdelta
    filter_upwards [iJ] with t ht
    obtain ⟨hbt, hte⟩ := hb t.1 t.2 ht
    have hequiv : P s ↔ P t :=
      ⟨fun hs => p8f e hI s.2 t.2 b hbs hbt ⟨y, hse.symm⟩ hs,
       fun ht => p8f e hI t.2 s.2 b hbt hbs ⟨y, hte.symm⟩ ht⟩
    exact ⟨hequiv, hequiv.symm⟩
  let : PreconnectedSpace I := Subtype.preconnectedSpace hI.isPreconnected
  intro t ht
  exact (PreconnectedSpace.induction₂' (fun s t => P s ↔ P t) hlocal
    ⟨fun _ _ _ hs ht => hs.trans ht⟩ (⟨s₀, hs₀⟩ : I) ⟨t, ht⟩).mp oC
end Cylinder
end PoincareMT.M30
end
section
open Set Filter
open scoped Topology
universe u v
namespace PoincareMT.M30.Cylinder
variable {F : uO.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {M : Type v}
  {p : M → C.carrier}
theorem yMW [Qc M]
    (e : ∀ a : M, abI F C origin scale I {p a})
    (hI : I.OrdConnected)
    (hf : ∀ t (ht : t ∈ I), Qo (fun a => (e a).forward t ht (p a))) :
    Qo (fun z : I × M => (e z.2).aaF z.1.1 z.1.2 (p z.2)) := by
  classical
  rw [continuous_iff_continuousAt]
  rintro ⟨s, a⟩
  obtain ⟨b, y, delta, hdelta, hb⟩ :=
    (e a).aAZ s.1 s.2 (p a) (mem_singleton (p a))
  obtain ⟨hbs, hse⟩ := hb s.1 s.2 (by simpa using hdelta)
  have htime : ∀ᶠ t : I in 𝓝 s, origin + t.1 / scale ∈ (F.box b).interval := by
    have iJ : {t : I | |t.1 - s.1| < delta} ∈ 𝓝 s := by
      apply (isOpen_lt (continuous_subtype_val.sub continuous_const).abs
        continuous_const).mem_nhds
      simpa using hdelta
    filter_upwards [iJ] with t ht
    exact (hb t.1 t.2 ht).choose
  let clock : I → (F.box b).interval := fun t =>
    if ht : origin + t.1 / scale ∈ (F.box b).interval then
      ⟨origin + t.1 / scale, ht⟩ else ⟨origin + s.1 / scale, hbs⟩
  have yMX : (fun t : I => (clock t).1) =ᶠ[𝓝 s]
      (fun t => origin + t.1 / scale) := by
    filter_upwards [htime] with t ht
    simp only [clock, dif_pos ht]
  have lB : Jc clock s := by
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    have hreal : Jc (fun t : I => origin + t.1 / scale) s :=
      (continuous_const.add (continuous_subtype_val.div_const scale)).continuousAt
    exact hreal.congr_of_eventuallyEq yMX
  let fs := fun z : M => (e z).forward s.1 s.2 (p z)
  let wA := (F.box b).inverse (origin + s.1 / scale) hbs ∘ fs
  have ha : fs a ∈ range ((F.box b).forward _ hbs) := ⟨y, hse.symm⟩
  have iJ : ∀ᶠ z in 𝓝 a, fs z ∈ range ((F.box b).forward _ hbs) :=
    (hf s.1 s.2).continuousAt.preimage_mem_nhds
      (((F.box b).az5 _ hbs).isOpen_range.mem_nhds ha)
  have ag1 : Jc wA a :=
    (((F.box b).yF _ hbs).continuousOn.continuousAt
      (((F.box b).az5 _ hbs).isOpen_range.mem_nhds ha)).comp
        (hf s.1 s.2).continuousAt
  let B := fun z : I × M =>
    (⟨(clock z.1).1, (F.box b).forward _ (clock z.1).2 (wA z.2)⟩ : F.point)
  have hpair : Jc (fun z : I × M => (clock z.1, wA z.2)) (s, a) :=
    (ContinuousAt.comp (x := (s, a)) (g := clock) (f := Prod.fst)
      lB continuous_fst.continuousAt).prodMk
      (ContinuousAt.comp (x := (s, a)) (g := wA) (f := Prod.snd)
        ag1 continuous_snd.continuousAt)
  have hB : Jc B (s, a) :=
    (F.ctu b).continuous.continuousAt.comp hpair
  apply hB.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt htime,
    continuous_snd.continuousAt iJ] with z hzt hzs
  have heq := p75 (e z.2) hI (mem_singleton (p z.2)) b
    (wA z.2) s.2 hbs (((F.box b).z7 _ hbs hzs).symm)
      z.1.1 z.1.2 hzt
  have yMY : clock z.1 = ⟨origin + z.1.1 / scale, hzt⟩ := dif_pos hzt
  dsimp only [B]
  rw [yMY]
  exact congrArg (fun w => (⟨origin + z.1.1 / scale, w⟩ : F.point)) heq
theorem yMZ
    (e : ∀ a : M, abI F C origin scale I {p a})
    (hI : I.OrdConnected) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (z5 : Function.Injective (fun a => (e a).forward s₀ hs₀ (p a))) :
    Function.Injective (fun z : I × M => (e z.2).aaF z.1.1 z.1.2 (p z.2)) := by
  rintro ⟨s, a⟩ ⟨t, b⟩ heq
  have hst : s = t := Subtype.ext
    ((p76 scale (e a).iO origin).injective
      (congrArg Sigma.fst heq))
  subst t
  have hzero := j0O (e a) (e b) hI
    (mem_singleton (p a)) (mem_singleton (p b)) s.2 heq s₀ hs₀
  have hab := z5 (eq_of_heq (Sigma.mk.inj_iff.mp hzero).2)
  exact Prod.ext rfl hab
theorem yM0 [Qc M]
    (e : ∀ a : M, abI F C origin scale I {p a})
    (hI : I.OrdConnected) (hIc : Ql I)
    (hf : ∀ t (ht : t ∈ I), Qo (fun a => (e a).forward t ht (p a)))
    {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (z5 : Function.Injective (fun a => (e a).forward s₀ hs₀ (p a)))
    {K : Set M} (hK : Ql K) :
    Topology.IsEmbedding
      (fun z : I × K => (e z.2.1).aaF z.1.1 z.1.2 (p z.2.1)) := by
  let : CompactSpace I := isCompact_iff_compactSpace.mp hIc
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : T2Space F.point := F.dni
  have hc : Qo
      (fun z : I × K => (e z.2.1).aaF z.1.1 z.1.2 (p z.2.1)) :=
    (yMW e hI hf).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  apply (hc.isClosedEmbedding ?_).isEmbedding
  exact (yMZ e hI hs₀ z5).comp
    (Function.Injective.prodMap Function.injective_id Subtype.val_injective)
end PoincareMT.M30.Cylinder
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal Topology
noncomputable section
universe u
namespace PoincareMT.eva
theorem pcz (a : ℝ) (p : aZ × ℝ)
    (v : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) p) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fSP a) p v = v := by
  change (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (Prod.map (id : aZ → aZ) (fun z : ℝ => z - a)) p v :
      Qa ℝ (Fin 2) × ℝ) = v
  have hs : Qv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ => z - a) :=
    contMDiff_id.sub contMDiff_const
  have hl := hs.mdifferentiable (by simp) p.2
  rw [mfderiv_prodMap mdifferentiableAt_id
    hl,
    mfderiv_id, mfderiv_eq_fderiv]
  rw [fderiv_sub_const]
  simp
  rfl
theorem wa5 (F : bvZ)
    (a t : ℝ) (p : aZ × ℝ)
    (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) p) :
    F.bmR t (fSP a p)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (fSP a) p v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (fSP a) p w) = F.bmR t p v w := by
  rw [pcz, pcz]
  rfl
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qu M] [Qw M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qy M]
  {K : oz 3 M}
theorem waO
    (F : bvZ) (q : aZ × ℝ → M)
    (hq : Function.Surjective q)
    (hd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q)
    (d7 : ∀ t, t ≤ 0 → ∀ p : aZ × ℝ,
      ∀ v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) p,
        (K.flow.metric t).inner (q p)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) q p v)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) q p w) =
          F.bmR t p v w)
    (abD : Function.Injective q ∨
      (∀ p p', q p = q p' ↔ p' = p ∨ p' = (-p.1, p.2)) ∨
      ∃ a : ℝ, ∀ p p', q p = q p' ↔ p' = p ∨ p' = (-p.1, 2 * a - p.2)) :
    Nonempty (bfV K) ∨
      Nonempty (bvY K) ∨
      Nonempty (ais K) := by
  rcases abD with hi | abD | ⟨a, abD⟩
  · exact Or.inl ⟨{
      sphere := F
      identification := hd.diffeomorphOfBijective ⟨hi, hq⟩
      bTz := d7 }⟩
  · exact Or.inr (Or.inl ⟨bvY.lDS
      F q hq hd abD d7⟩)
  · let e := fSP (-a)
    let q' := q ∘ e
    have hq' : Function.Surjective q' := hq.comp e.surjective
    have hd' : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q' :=
      fun p => (e.isLocalDiffeomorph p).comp (𝓡 3) M (hd _)
    have bPQ : ∀ p p', q' p = q' p' ↔
        p' = p ∨ p' = a0N p := by
      intro p p'
      change q (e p) = q (e p') ↔ _
      rw [abD]
      constructor
      · rintro (h | h)
        · exact Or.inl (e.injective h)
        · right
          apply Prod.ext
          · have hh := congrArg Prod.fst h
            change p'.1 = -p.1 at hh ⊢
            exact hh
          · have hh := congrArg Prod.snd h
            change p'.2 - -a = 2 * a - (p.2 - -a) at hh
            change p'.2 = -p.2
            linarith
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · right
          apply Prod.ext
          · rfl
          · change -p.2 - -a = 2 * a - (p.2 - -a)
            ring
    have hm' : ∀ t, t ≤ 0 → ∀ p : aZ × ℝ,
        ∀ v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) p,
          (K.flow.metric t).inner (q' p)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) q' p v)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) q' p w) =
            F.bmR t p v w := by
      intro t ht p v w
      change (K.flow.metric t).inner (q (e p))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (q ∘ e) p v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (q ∘ e) p w) = _
      rw [mfderiv_comp_apply p (hd.mdifferentiable (by simp) _)
        (e.contMDiff.mdifferentiable (by simp) _),
        mfderiv_comp_apply p (hd.mdifferentiable (by simp) _)
        (e.contMDiff.mdifferentiable (by simp) _), d7 t ht]
      exact wa5 F (-a) t p v w
    exact Or.inr (Or.inr ⟨ais.lDS
      F q' hq' hd' bPQ hm'⟩)
end PoincareMT.eva
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qu M] [Qw M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qy M]
  {K : oz 3 M}
theorem paB (C : ais K)
    {s : Set ℝ} (hs : s ⊆ Ici 0) (p : aZ × ℝ) :
    C.cover p ∈ C.cover '' (univ ×ˢ s) ↔ |p.2| ∈ s := by
  constructor
  · rintro ⟨q, hq, heq⟩
    have ckg : 0 ≤ q.2 := hs hq.2
    rcases (C.bTA q p).mp heq with hp | hp
    · rw [hp, abs_of_nonneg ckg]
      exact hq.2
    · rw [hp]
      simpa only [a0N, abs_neg,
        abs_of_nonneg ckg] using hq.2
  · intro hp
    by_cases hsign : 0 ≤ p.2
    · refine ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩
      simpa only [abs_of_nonneg hsign] using hp
    · refine ⟨a0N p, ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa only [a0N,
          abs_of_neg (lt_of_not_ge hsign)] using hp
      · exact ((C.bTA p (a0N p)).mpr (Or.inr rfl)).symm
theorem dS9 (C : ais K)
    {l u : ℝ} (hl : 0 ≤ l) (p : aZ × ℝ) :
    C.cover p ∈ C.cover '' (univ ×ˢ Ioo l u) ↔ l < |p.2| ∧ |p.2| < u :=
  C.paB (fun _ hx => hl.trans hx.1.le) p
theorem v60 (C : ais K)
    {l u : ℝ} (hl : 0 ≤ l) (p : aZ × ℝ) :
    C.cover p ∈ C.cover '' (univ ×ˢ Icc l u) ↔ l ≤ |p.2| ∧ |p.2| ≤ u :=
  C.paB (fun _ hx => hl.trans hx.1) p
theorem lCJ (C : ais K)
    {l u : ℝ} (hlu : l < u) :
    closure (C.cover '' (univ ×ˢ Ioo l u)) = C.cover '' (univ ×ˢ Icc l u) := by
  have hc := C.aY4.isLocalHomeomorph.continuous
  apply Subset.antisymm
  · apply closure_minimal (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self))
    exact ((isCompact_univ.prod isCompact_Icc).image hc).isClosed
  · have hclosure : closure (univ ×ˢ Ioo l u : Set (aZ × ℝ)) =
        univ ×ˢ Icc l u := by
      rw [closure_prod_eq, closure_univ, closure_Ioo hlu.ne]
    rw [← hclosure]
    exact image_closure_subset_closure_image hc
theorem paC (C : ais K)
    {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) (p : aZ × ℝ) :
    C.cover p ∈ frontier (C.cover '' (univ ×ˢ Ioo l u)) ↔
      |p.2| = l ∨ |p.2| = u := by
  rw [(C.aY4.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).frontier_eq,
    C.lCJ hlu, mem_sdiff, C.v60 hl,
    C.dS9 hl]
  constructor
  · intro h
    by_cases hp : |p.2| = l
    · exact Or.inl hp
    · have hlo : l < |p.2| := lt_of_le_of_ne h.1.1 (Ne.symm hp)
      have j4 : ¬ |p.2| < u := fun hu => h.2 ⟨hlo, hu⟩
      exact Or.inr (le_antisymm h.1.2 (le_of_not_gt j4))
  · rintro (h | h) <;> rw [h] <;> constructor
    · exact ⟨le_rfl, hlu.le⟩
    · exact fun h => (lt_irrefl _ h.1)
    · exact ⟨hlu.le, le_rfl⟩
    · exact fun h => (lt_irrefl _ h.2)
theorem pao (C : ais K)
    {L : ℝ} (hL : 0 < L) :
    C.cover '' (univ ×ˢ Ioo L (3 * L)) ⊆ interior (C.au5 (3 * L)) := by
  intro x hx
  obtain ⟨p, rfl⟩ := C.a5J x
  rw [C.c1X]
  exact ((C.dS9 hL.le p).mp hx).2
theorem pau (C : ais K)
    {L : ℝ} (hL : 0 < L) :
    C.cover '' (univ ×ˢ Ioo 0 (2 * L)) ⊆ interior (C.au5 (3 * L)) := by
  intro x hx
  obtain ⟨p, rfl⟩ := C.a5J x
  rw [C.c1X]
  have hp := ((C.dS9 (le_refl 0) p).mp hx).2
  linarith
theorem paq (C : ais K)
    {L : ℝ} (hL : 0 < L) :
    C.au5 L = interior (C.au5 (3 * L)) \
      C.cover '' (univ ×ˢ Ioo L (3 * L)) := by
  ext x
  obtain ⟨p, rfl⟩ := C.a5J x
  rw [mem_sdiff, C.dco, C.c1X,
    C.dS9 hL.le]
  constructor
  · intro hp
    exact ⟨by linarith, fun h => (not_lt_of_ge hp) h.1⟩
  · rintro ⟨hp, hnot⟩
    by_contra h
    exact hnot ⟨lt_of_not_ge h, hp⟩
theorem pav (C : ais K)
    {L : ℝ} (hL : 0 < L) :
    interior (C.au5 (3 * L)) ∩ frontier (C.cover '' (univ ×ˢ Ioo L (3 * L))) =
      frontier (C.au5 L) := by
  ext x
  obtain ⟨p, rfl⟩ := C.a5J x
  rw [mem_inter_iff, C.c1X,
    C.paC hL.le (by linarith),
    C.imE]
  constructor
  · rintro ⟨hp, h | h⟩
    · exact h
    · linarith
  · intro hp
    exact ⟨by linarith, Or.inl hp⟩
theorem paw
    (C : ais K) {L : ℝ} (hL : 0 < L) :
    frontier (C.au5 L) ⊆ closure (C.cover '' (univ ×ˢ Ioo L (3 * L / 2))) := by
  rw [C.fSt hL.le, C.lCJ (by linarith)]
  apply image_mono
  rintro p ⟨hp, w8⟩
  exact ⟨hp, by rw [mem_singleton_iff] at w8; rw [mem_Icc, w8]; constructor <;> linarith⟩
theorem eu5 (C : ais K)
    {r : ℝ} (hr : 0 < r) : (interior (C.au5 r)).Nonempty := by
  classical
  let a : aZ := Classical.choice inferInstance
  refine ⟨C.cover (a, 0), ?_⟩
  simpa only [C.c1X, abs_zero] using hr
theorem lCK (C : ais K)
    {r R : ℝ} (hrR : r < R) : C.au5 r ⊆ interior (C.au5 R) := by
  intro x hx
  obtain ⟨p, rfl⟩ := C.a5J x
  rw [C.c1X]
  exact ((C.dco r p).mp hx).trans_lt hrR
theorem lCG (C : ais K)
    {L : ℝ} (hL : 0 < L) : C.au5 L ⊆ interior (C.au5 (3 * L)) :=
  C.lCK (by linarith)
end PoincareMT.ais
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qu M] [Qw M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qy M]
  {K : oz 3 M}
noncomputable def imF (C : ais K)
    (f : ℝ → ℝ) (x : M) : M :=
  let p := Classical.choose (C.a5J x)
  C.cover (p.1, f p.2)
theorem gCH (C : ais K)
    {f : ℝ → ℝ} (hf : Function.Odd f) (p : aZ × ℝ) :
    C.imF f (C.cover p) = C.cover (p.1, f p.2) := by
  let q := Classical.choose (C.a5J (C.cover p))
  have hq : C.cover q = C.cover p := Classical.choose_spec (C.a5J (C.cover p))
  change C.cover (q.1, f q.2) = C.cover (p.1, f p.2)
  rcases (C.bTA q p).mp hq with hp | hp
  · exact congrArg (fun z : aZ × ℝ => C.cover (z.1, f z.2)) hp.symm
  · apply (C.bTA _ _).mpr
    right
    rw [hp]
    change (-q.1, f (-q.2)) = (-q.1, -f q.2)
    rw [hf q.2]
theorem o98 (C : ais K)
    {f : ℝ → ℝ} (hf : Function.Odd f) (p : aZ × ℝ)
    (bMa : Qn ℝ ∞ f p.2) :
    Qs (𝓡 3) (𝓡 3) ∞ (C.imF f) (C.cover p) := by
  let hlocal := C.aY4 p
  let e := hlocal.localInverse
  have hleft : e (C.cover p) = p :=
    hlocal.localInverse_left_inv hlocal.localInverse_mem_target
  have hprod : Qs ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ∞ (fun q : aZ × ℝ => (q.1, f q.2)) p :=
    contMDiffAt_fst.prodMk (bMa.contMDiffAt.comp p contMDiffAt_snd)
  have hcover := C.aY4.contMDiff.contMDiffAt.comp p hprod
  have hcomp := hcover.comp_of_eq hlocal.localInverse_contMDiffAt hleft
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hlocal.localInverse_mem_source] with y hy
  change C.imF f y = C.cover ((e y).1, f (e y).2)
  rw [← C.gCH hf (e y), hlocal.localInverse_right_inv hy]
private noncomputable def d98 (r s : ℝ) : ℝ :=
  (2 * r / Real.pi) * Real.arctan s
private noncomputable def fjS (r s : ℝ) : ℝ :=
  Real.tan (s / (2 * r / Real.pi))
private theorem jJW (r : ℝ) : Function.Odd (d98 r) := by
  intro s
  simp [d98, Real.arctan_neg]
private theorem lCC (r : ℝ) : Function.Odd (fjS r) := by
  intro s
  simp only [fjS, neg_div, Real.tan_neg]
private theorem o99 (r : ℝ) :
    (2 * r / Real.pi) * (Real.pi / 2) = r := by
  field_simp
private theorem v6D {r : ℝ} (hr : 0 < r) (s : ℝ) :
    d98 r s ∈ Ioo (-r) r := by
  have ha : 0 < 2 * r / Real.pi := div_pos (by positivity) Real.pi_pos
  have hlo := mul_lt_mul_of_pos_left (Real.arctan_mem_Ioo s).1 ha
  have hhi := mul_lt_mul_of_pos_left (Real.arctan_mem_Ioo s).2 ha
  have hs := o99 r
  constructor <;> dsimp only [d98] <;> nlinarith
private theorem paa {r s : ℝ} (hr : 0 < r)
    (hs : s ∈ Ioo (-r) r) :
    s / (2 * r / Real.pi) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have ha : 0 < 2 * r / Real.pi := div_pos (by positivity) Real.pi_pos
  have jg := o99 r
  constructor
  · rw [lt_div_iff₀ ha]
    nlinarith [hs.1]
  · rw [div_lt_iff₀ ha]
    nlinarith [hs.2]
private theorem v6E {r : ℝ} (hr : 0 < r) (s : ℝ) :
    fjS r (d98 r s) = s := by
  have ha : 2 * r / Real.pi ≠ 0 := ne_of_gt (div_pos (by positivity) Real.pi_pos)
  simp only [fjS, d98, mul_div_cancel_left₀ _ ha, Real.tan_arctan]
private theorem v6F {r s : ℝ} (hr : 0 < r)
    (hs : s ∈ Ioo (-r) r) : d98 r (fjS r s) = s := by
  have ha : 2 * r / Real.pi ≠ 0 := ne_of_gt (div_pos (by positivity) Real.pi_pos)
  have harg := paa hr hs
  rw [d98, fjS, Real.arctan_tan harg.1 harg.2]
  exact mul_div_cancel₀ _ ha
private theorem v6G (r : ℝ) : Qj ℝ ∞ (d98 r) :=
  contDiff_const.mul Real.contDiff_arctan
private theorem v6H {r s : ℝ} (hr : 0 < r)
    (hs : s ∈ Ioo (-r) r) : Qn ℝ ∞ (fjS r) s := by
  apply (Real.contDiffAt_tan.mpr
    (Real.cos_pos_of_mem_Ioo (paa hr hs)).ne').comp s
  exact contDiffAt_id.div_const _
noncomputable def jJX (C : ais K)
    {r : ℝ} (hr : 0 < r) :
    aRl .bcw C.puncture
      (C.cover '' (univ ×ˢ Ioo (-r) r)) where
  model := M
  az6 := inferInstance
  aEV := inferInstance
  aKT := inferInstance
  aXi := C.jJO.trans Homeomorph.ulift.symm
  aZO := ⟨C.eR4⟩
  forward := C.imF (fjS r)
  inverse := C.imF (d98 r)
  auh := by
    intro x
    obtain ⟨p, rfl⟩ := C.a5J x
    rw [C.gCH (jJW r)]
    exact ⟨(p.1, d98 r p.2), ⟨mem_univ _, v6D hr _⟩, rfl⟩
  tA := by
    rintro _ ⟨p, hp, rfl⟩
    rw [C.gCH (lCC r), C.gCH (jJW r)]
    simp only [v6F hr hp.2, Prod.eta]
  z7 := by
    intro x
    obtain ⟨p, rfl⟩ := C.a5J x
    rw [C.gCH (jJW r), C.gCH (lCC r)]
    simp only [v6E hr, Prod.eta]
  aa6 := by
    rintro _ ⟨p, hp, rfl⟩
    exact (C.o98 (lCC r) p
      (v6H hr hp.2)).contMDiffWithinAt
  yF := by
    intro x _
    obtain ⟨p, rfl⟩ := C.a5J x
    exact (C.o98 (jJW r) p
      (v6G r).contDiffAt).contMDiffWithinAt
end PoincareMT.ais
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure c1V : Prop where
  jJM : ∃ b1O : ℝ, 0 < b1O ∧
    ∀ epsilon : ℝ, 0 < epsilon → epsilon < b1O →
      ∃ C : ℝ, 0 < C ∧
        ∀ {M : Type u} [Qc M]
          [Qd (Qa ℝ (Fin 3)) M]
          [Qe (𝓡 3) ∞ M] [Qu M] [Qw M]
          [T2Space M] [T3Space M] [SecondCountableTopology M]
          [Qy M],
          ∀ K : oz 3 M,
            v5M K epsilon C
  lCo : ∃ byB : ℝ, 0 < byB ∧
    ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ byB →
      ∃ C : ℝ, 0 < C ∧
        ∀ {M : Type u} [Qc M]
          [Qd (Qa ℝ (Fin 3)) M]
          [Qe (𝓡 3) ∞ M] [Qu M] [Qw M]
          [T2Space M] [T3Space M] [SecondCountableTopology M]
          [Qy M],
          ∀ K : oz 3 M,
            ¬ Nonempty (bvY K) →
              ∀ t, t ≤ 0 → ∀ x : M,
                c1U K t x epsilon C
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
private theorem wjH
    {E B : Type*} [Qg E] [Qp ℝ E]
    [Qg B] [Qp ℝ B]
    {A : ℕ → ℝ × E → B} {A₀ : ℝ × E → B} (t : ℝ) (r : ℕ) {K : Set E}
    (nQ : Qt (fun k => iteratedFDeriv ℝ r (A k))
      (iteratedFDeriv ℝ r A₀) atTop ((fun x => (t, x)) '' K))
    (hreg : ∀ᶠ k in atTop, ∀ x ∈ K, Qn ℝ ∞ (A k) (t, x))
    (d2N : ∀ x ∈ K, Qn ℝ ∞ A₀ (t, x)) :
    Qt (fun k => iteratedFDeriv ℝ r (fun x => A k (t, x)))
      (iteratedFDeriv ℝ r (fun x => A₀ (t, x))) atTop K := by
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := B) (fun _ : Fin r => ContinuousLinearMap.inr ℝ ℝ E)
  have bZF := (nQ.comp (fun x => (t, x))).mono
    (fun x hx => mem_image_of_mem (fun y => (t, y)) hx)
  have aAt := P.uniformContinuous.comp_tendstoUniformlyOn bZF
  apply (aAt.congr ?_).congr_right ?_
  · filter_upwards [hreg] with k hk x hx
    apply ContinuousMultilinearMap.ext
    intro v
    exact (Poincare.Analysis.bPq _ (hk x hx) r v).symm
  · intro x hx
    apply ContinuousMultilinearMap.ext
    intro v
    exact (Poincare.Analysis.bPq _ (d2N x hx) r v).symm
theorem wjI
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {f : Qa ℝ (Fin n) → G.f9.carrier}
    (hf : Qi (𝓡 n) (𝓡 n) ∞ f U)
    {t : ℝ} (ht : t ∈ Ioo a b) (r : ℕ)
    {K : Set (Qa ℝ (Fin n))} (hK : Ql K) (hKU : K ⊆ U) :
    Qt
      (fun k => iteratedFDeriv ℝ r
        (((S.flow (G.subsequence k)).w9 t).c7
          (fun y => ((G.embedding k).toFun (0, f y)).2)))
      (iteratedFDeriv ℝ r ((G.m4.w9 t).c7 f)) atTop K := by
  let e : Qa ℝ (Fin n) → ℝ × Qa ℝ (Fin n) := fun x => (t, x)
  have he : Qo e := continuous_const.prodMk continuous_id
  have nQ := G.pgf hzero hU hf r
    (hK.image he) (by rintro _ ⟨x, hx, rfl⟩; exact ⟨ht, hKU hx⟩)
  obtain ⟨j, hj⟩ := G.aoZ
    (hK.image_of_continuousOn (hf.continuousOn.mono hKU))
  apply wjH t r nQ
  · filter_upwards [eventually_ge_atTop j] with k hk x hx
    have hxj := G.auQ hk (hj (mem_image_of_mem f hx))
    have hmap := ((G.embedding k).aVQ (G.ae9 k)
      hzero hxj).comp x (hf.contMDiffAt (hU.mem_nhds (hKU hx)))
    exact (S.flow (G.subsequence k)).flow.smooth.cbK
      isOpen_Ioo hmap ht
  · intro x hx
    exact G.m4.flow.smooth.cbK
      isOpen_Ioo (hf.contMDiffAt (hU.mem_nhds (hKU hx))) ht
theorem wjJ
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {f : Qa ℝ (Fin n) → G.f9.carrier}
    (hf : Qi (𝓡 n) (𝓡 n) ∞ f U) (t : ℝ) :
    ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ᶠ k in atTop, Qk ℝ ∞
        (((S.flow (G.subsequence k)).w9 t).c7
          (fun y => ((G.embedding k).toFun (0, f y)).2)) W := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_between isCompact_singleton hU
    (singleton_subset_iff.mpr hx)
  obtain ⟨j, hj⟩ := G.aoZ
    (hK.image_of_continuousOn (hf.continuousOn.mono hKU))
  refine ⟨interior K, isOpen_interior, hxK (mem_singleton _), interior_subset.trans hKU, ?_⟩
  filter_upwards [eventually_ge_atTop j] with k hk y hy
  have hym := G.auQ hk (hj (mem_image_of_mem f (interior_subset hy)))
  have hmap := ((G.embedding k).aVQ (G.ae9 k) hzero hym).comp y
    (hf.contMDiffAt (hU.mem_nhds (hKU (interior_subset hy))))
  exact (((S.flow (G.subsequence k)).w9 t).aii hmap).contDiffWithinAt
end PoincareMT.adL
namespace PoincareMT
private theorem inb
    {E E' : Type*} [Qg E] [Qp ℝ E]
    [Qg E'] [Qp ℝ E']
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M]
    (e : E' ≃L[ℝ] E) (f : E → M) (x v : E') :
    mfderiv 𝓘(ℝ, E') (𝓡 n) (f ∘ e) x v =
      mfderiv 𝓘(ℝ, E) (𝓡 n) f (e x) (e v) := by
  by_cases hf : Qr 𝓘(ℝ, E) (𝓡 n) f (e x)
  · rw [mfderiv_comp x hf e.mdifferentiableAt, ContinuousLinearEquiv.mfderiv_eq]
    rfl
  · have hc : ¬ Qr 𝓘(ℝ, E') (𝓡 n) (f ∘ e) x := by
      intro hc
      have hc' : Qr 𝓘(ℝ, E') (𝓡 n) (f ∘ e) (e.symm (e x)) := by
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using hc
      have wL := hc'.comp (e x) e.symm.mdifferentiableAt
      apply hf
      simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using wL
    rw [mfderiv_zero_of_not_mdifferentiableAt hc, mfderiv_zero_of_not_mdifferentiableAt hf]
    rfl
namespace adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem wjC
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    {E : Type*} [Qg E] [Qp ℝ E]
    (e : E ≃L[ℝ] Qa ℝ (Fin n))
    {U : Set E} (hU : IsOpen U) {f : E → G.f9.carrier}
    (hf : Qi 𝓘(ℝ, E) (𝓡 n) ∞ f U)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    let A : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ := fun k =>
      ((S.flow (G.subsequence k)).w9 t).aiY
        (fun y => ((G.embedding k).toFun (0, f y)).2)
    let A₀ := (G.m4.w9 t).aiY f
    (∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qk ℝ ∞ (A k) W) ∧
    ∀ m K, Ql K → K ⊆ U → Qt
      (fun k => iteratedFDeriv ℝ m (A k)) (iteratedFDeriv ℝ m A₀) atTop K := by
  let V := e.symm ⁻¹' U
  have hV : IsOpen V := hU.preimage e.symm.continuous
  have u7 : Qi (𝓡 n) (𝓡 n) ∞ (f ∘ e.symm) V :=
    hf.comp e.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
  let L : (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ) := (e.symm.arrowCongr
    (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))).toContinuousLinearMap
  have hlim : Qk ℝ ∞ ((G.m4.w9 t).c7 (f ∘ e.symm)) V :=
    fun x hx => ((G.m4.w9 t).aii
      (u7.contMDiffAt (hV.mem_nhds hx))).contDiffWithinAt
  obtain ⟨hloc, nQ⟩ :=
    Poincare.Analysis.Calculus.eSh (G := E →L[ℝ] E →L[ℝ] ℝ) L hV hlim
      (fun x hx =>
        let ⟨W, hW, hxW, _, hks⟩ :=
          G.wjJ hzero hV u7 t x hx
        ⟨W, hW, hxW, hks⟩)
      (fun m K hK hKV =>
        G.wjI hzero hV u7 ht m hK hKV)
  have lF4 := Poincare.Analysis.Calculus.fTm
    e hloc
  have fkr := Poincare.Analysis.Calculus.eSi
    e nQ
  have heq {D : d5 n} (g : RiemannianMetric n D.carrier)
      (F : E → D.carrier) (x : E) :
      L (g.c7 (F ∘ e.symm) (e x)) =
        g.aiY F x := by
    ext v w
    change g.c7 (F ∘ e.symm) (e x) (e v) (e w) =
      g.aiY F x v w
    rw [RiemannianMetric.cGz]
    simp only [RiemannianMetric.c7,
      ContinuousLinearMap.bilinearComp_apply]
    erw [inb, inb]
    simp only [ContinuousLinearEquiv.symm_apply_apply, Function.comp_apply]
    exact congrArg (fun z => g.inner (F z)
      (mfderiv 𝓘(ℝ, E) (𝓡 n) F z v) (mfderiv 𝓘(ℝ, E) (𝓡 n) F z w))
      (e.symm_apply_apply x)
  have hs (k : ℕ) :
      ((L ∘ ((S.flow (G.subsequence k)).w9 t).c7
        (fun y => ((G.embedding k).toFun (0, (f ∘ e.symm) y)).2)) ∘ e) =
        ((S.flow (G.subsequence k)).w9 t).aiY
          (fun y => ((G.embedding k).toFun (0, f y)).2) :=
    funext (heq ((S.flow (G.subsequence k)).w9 t)
      (fun y => ((G.embedding k).toFun (0, f y)).2))
  have hs₀ : ((L ∘ (G.m4.w9 t).c7 (f ∘ e.symm)) ∘ e) =
      (G.m4.w9 t).aiY f :=
    funext (heq (G.m4.w9 t) f)
  simp only [hs, hs₀] at lF4 fkr
  have fj1 : e ⁻¹' V = U := by ext x; simp [V]
  rw [fj1] at lF4 fkr
  exact ⟨lF4, fkr⟩
end adL
end PoincareMT
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
private theorem wgF {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    Real.sqrt c * R ^ (-1 / 2 : ℝ) = (c⁻¹ * R) ^ (-1 / 2 : ℝ) := by
  rw [Real.mul_rpow (inv_nonneg.mpr hc.le) hR.le, Real.inv_rpow hc.le,
    neg_div, Real.rpow_neg hc.le, inv_inv, Real.sqrt_eq_rpow]
theorem wgG
    (g : RiemannianMetric 3 M) (c : ℝ) (hc : 0 < c)
    (s : ℝ) (coordinate : e8 → M) :
    (fun z v w => (Real.sqrt c * s)⁻¹ ^ 2 *
      oP (ac3 g c hc) coordinate z v w) =
      (fun z v w => s⁻¹ ^ 2 * oP g coordinate z v w) := by
  funext z v w
  simp only [oP, a0l, mul_inv_rev, mul_pow]
  field_simp
  rw [Real.sq_sqrt hc.le]
noncomputable def d9.rescale
    {g : RiemannianMetric 3 M} (N : d9 g) (c : ℝ) (hc : 0 < c) :
    d9 (ac3 g c hc) where
  epsilon := N.epsilon
  epsilon_pos := N.epsilon_pos
  aiJ := N.aiJ
  scale := Real.sqrt c * N.scale
  iO := mul_pos (Real.sqrt_pos.mpr hc) N.iO
  center := N.center
  connection := asA g N.connection c hc
  aiy := by
    rw [bnW]
    exact mul_pos (inv_pos.mpr hc) N.aiy
  aye := by
    rw [bnW, N.aye]
    exact wgF hc N.aiy
  carrier := N.carrier
  rO := N.rO
  coordinate := N.coordinate
  cO := N.cO
  cO_eq := N.cO_eq
  acz := N.acz
  dD := N.dD
  aa3 := N.aa3
  dD_left := N.dD_left
  dD_right := N.dD_right
  afX := N.afX
  lK := N.lK
  amF := N.amF
  aay := N.aay
  abQ := N.abQ
  aj0 := ⟨by
    rw [wgG]
    exact N.aj0.close⟩
@[simp] theorem d9.ae6v
    {g : RiemannianMetric 3 M} (N : d9 g) (c : ℝ) (hc : 0 < c) :
    (N.rescale c hc).scale = Real.sqrt c * N.scale := rfl
@[simp] theorem d9.ae6w
    {g : RiemannianMetric 3 M} (N : d9 g) (c : ℝ) (hc : 0 < c) :
    (N.rescale c hc).coordinate = N.coordinate := rfl
@[simp] theorem d9.ae6x
    {g : RiemannianMetric 3 M} (N : d9 g) (c : ℝ) (hc : 0 < c)
    (a b : ℝ) :
    (N.rescale c hc).region a b = N.region a b := rfl
theorem d9.gCW
    {g g' : RiemannianMetric 3 M} (h : g = g') (N : d9 g) :
    ∃ N' : d9 g',
      N'.epsilon = N.epsilon ∧
      N'.scale = N.scale ∧
      N'.center = N.center ∧
      N'.carrier = N.carrier ∧
      N'.cO = N.cO ∧
      N'.dD = N.dD ∧
      N'.lK = N.lK := by
  subst g'
  exact ⟨N, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem d9.pe0
    {g : RiemannianMetric 3 M} (c : ℝ) (hc : 0 < c)
    (N : d9 (ac3 g c hc)) :
    ∃ N' : d9 g,
      N'.epsilon = N.epsilon ∧
      N'.scale = N.scale / Real.sqrt c ∧
      N'.center = N.center ∧
      N'.carrier = N.carrier ∧
      N'.cO = N.cO ∧
      N'.dD = N.dD ∧
      N'.lK = N.lK := by
  have d7 : ac3 (ac3 g c hc) c⁻¹ (inv_pos.mpr hc) = g := by
    cases g
    simp only [ac3, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  obtain ⟨N', oQ, jg, hcenter, o7, jU, hinv, aaW⟩ :=
    d9.gCW d7 (N.rescale c⁻¹ (inv_pos.mpr hc))
  refine ⟨N', oQ, ?_, hcenter, o7, jU, hinv, aaW⟩
  rw [jg]
  change Real.sqrt c⁻¹ * N.scale = N.scale / Real.sqrt c
  rw [Real.sqrt_inv, div_eq_mul_inv, mul_comm]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem dTt {n : ℕ}
    {B B' : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ}
    (h : ∀ a b : Fin n, B (EuclideanSpace.basisFun (Fin n) ℝ a)
      (EuclideanSpace.basisFun (Fin n) ℝ b) =
        B' (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) :
    B = B' := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  intro a
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  exact h a
namespace d5
theorem exA
    {n : ℕ} (C : d5 n) (gM : C.metric)
    (DM : @aO n C.carrier C.topologicalSpace C.chartedSpace C.isManifold gM)
    (q : C.carrier) (t : ℝ) (p : Qa ℝ (Fin n))
    (hp :
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      p ∈ (extChartAt (𝓡 n) q).target)
    (gE : RiemannianMetric n (Qa ℝ (Fin n))) (DE : aO gE)
    (h : ∀ᶠ x in 𝓝 p, ∀ a b : Fin n,
      gE.jd x (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) =
      C.ahT q (fun _ y v w => C.aGK gM y v w) a b (t, x)) :
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
    DE.iQ p = DM.iQ ((extChartAt (𝓡 n) q).symm p) := by
  let : Qc C.carrier := C.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  let c := extChartAt (𝓡 n) q
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp
    (inter_mem (extChartAt_target_mem_nhds' hp) h)
  apply DE.bj7 DM hVo
    (fun x hx => (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q
      (hV hx).1).contMDiffAt (extChartAt_target_mem_nhds' (hV hx).1)
        |>.contMDiffWithinAt) (x := p) (hx := hpV)
  · intro x hx
    have hB : gE.jd x = gM.c7 c.symm x :=
      dTt (hV hx).2
    intro u v
    exact congrArg (fun B => B u v) hB
end d5
namespace aNa
theorem exA
    {n : ℕ} {T' T : ℝ} {C D : d5 n}
    {F : anZ n T' T C} {G : anZ n T' T D} {U : Set C.carrier}
    (e : aNa F G (Ioo T' T ×ˢ U))
    (hU : @IsOpen C.carrier C.topologicalSpace U)
    (q : C.carrier) (p : ℝ × Qa ℝ (Fin n))
    (ht : p.1 ∈ Ioo T' T)
    (hp :
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      p.2 ∈ (extChartAt (𝓡 n) q).target ∧ (extChartAt (𝓡 n) q).symm p.2 ∈ U)
    (gE : RiemannianMetric n (Qa ℝ (Fin n))) (DE : aO gE)
    (h : ∀ᶠ x in 𝓝 p.2, ∀ a b : Fin n,
      gE.jd x (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) =
      C.ahT q (aL1 F G e) a b (p.1, x)) :
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
    letI : Qc D.carrier := D.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
    letI : Qe (𝓡 n) ∞ D.carrier := D.isManifold
    DE.iQ p.2 = (G.flow.connection p.1).iQ
      ((e.toFun (p.1, (extChartAt (𝓡 n) q).symm p.2)).2) := by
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
      Qs (𝓡 n) (𝓡 n) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx.1).contMDiffAt
      (extChartAt_target_mem_nhds' hx.1)
  have hf (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      Qs (𝓡 n) (𝓡 n) ∞ f (c.symm x) :=
    e.aVQ hU ht hx.2
  have hderiv (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x =
        (mfderiv (𝓡 n) (𝓡 n) f (c.symm x)).comp
          (mfderiv (𝓡 n) (𝓡 n) c.symm x) :=
    mfderiv_comp x ((hf x hx).mdifferentiableAt (by simp))
      ((hc x hx).mdifferentiableAt (by simp))
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp (inter_mem (hW.mem_nhds hp) h)
  apply DE.bj7 (G.flow.connection p.1) hVo
    (fun x hx => ((hf x (hV hx).1).comp x (hc x (hV hx).1)).contMDiffWithinAt)
    (x := p.2) (hx := hpV)
  · intro x hx
    have hcoeff := (hV hx).2
    have hB : gE.jd x =
        (G.w9 p.1).c7 (f ∘ c.symm) x := by
      apply dTt
      intro a b
      rw [hcoeff a b]
      change _ = (G.w9 p.1).inner (f (c.symm x))
        (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin n) ℝ a))
        (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin n) ℝ b))
      rw [hderiv x (hV hx).1]
      rfl
    intro u v
    exact congrArg (fun B => B u v) hB
end aNa
namespace adL
theorem gDE
    {n : ℕ} {T' T : ℝ} {S : auw n T' T}
    (G : adL S) (t : ℝ) (ht : t ∈ Ioo T' T)
    (x : G.f9.carrier) :
    letI : Qc G.f9.carrier := G.f9.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) G.f9.carrier :=
      G.f9.chartedSpace
    letI : Qe (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
    Tendsto (fun k : ℕ =>
      let C := S.carrier (G.subsequence k)
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
      ((S.flow (G.subsequence k)).flow.connection t).iQ
        ((G.embedding k).toFun (t, x)).2)
      atTop (𝓝 ((G.m4.flow.connection t).iQ x)) := by
  classical
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : Qe (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  let c := extChartAt (𝓡 n) x
  let p := c x
  have hp : p ∈ c.target := c.map_source (mem_extChartAt_source x)
  have hcx : (extChartAt (𝓡 n) x).symm p = x := c.left_inv (mem_extChartAt_source x)
  obtain ⟨g, D, V, hVo, hpV, _, heq⟩ := G.f9.bDa
    (G.m4.w9 t) x t p hp
  have hg : ∀ᶠ y in 𝓝 p, ∀ a b : Fin n,
      g.jd y (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) =
      G.f9.ahT x
        (fun _ y v w => G.f9.aGK (G.m4.w9 t) y v w)
        a b (t, y) := Filter.Eventually.mono (hVo.mem_nhds hpV) heq
  have hreal : ∀ᶠ k : ℕ in atTop,
      ∃ gd : Σ g : RiemannianMetric n (Qa ℝ (Fin n)), aO g,
        ∀ᶠ y in 𝓝 p, ∀ a b : Fin n,
          gd.1.jd y (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ b) =
          G.f9.ahT x
            (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k))
            a b (t, y) := by
    filter_upwards [G.jLA x (t, p) ht hp]
      with k hk
    obtain ⟨gk, Dk, Vk, dcz, eSE, heqk⟩ := hk
    exact ⟨⟨gk, Dk⟩, Filter.Eventually.mono (dcz.mem_nhds eSE) heqk⟩
  obtain ⟨gd, hgd⟩ := hreal.choice
  have hnorm := aO.e9j
    (l := atTop) (fun k => (gd k).2) D p (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (by
      intro r _ a b
      simp only [OrthonormalBasis.coe_toBasis]
      erw [G.f9.bXw
        x _ t p g hg r a b]
      apply (G.gDx x r a b (t, p) ht hp).congr'
      filter_upwards [hgd] with k hk
      exact (G.f9.bXw
        x _ t p (gd k).1 hk r a b).symm)
  have hlim : D.iQ p =
      (G.m4.flow.connection t).iQ x := by
    simpa only [hcx] using G.f9.exA
      (G.m4.w9 t) (G.m4.flow.connection t) x t p hp g D hg
  rw [hlim] at hnorm
  apply hnorm.congr'
  obtain ⟨j, hj⟩ := G.aoZ (isCompact_singleton (x := x))
  filter_upwards [hgd, eventually_ge_atTop j] with k hk hjk
  simpa only [hcx] using (G.embedding k).exA
    (G.ae9 k) x (t, p) ht
    ⟨hp, by rw [hcx]; exact G.auQ hjk (hj (mem_singleton x))⟩
    (gd k).1 (gd k).2 hk
theorem zlK
    {n : ℕ} {T' T : ℝ} (H : axa n T' T)
    (G : adL H.sequence) (A : ℝ) (hA : 0 < A) :
    letI : Qc G.f9.carrier := G.f9.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) G.f9.carrier :=
      G.f9.chartedSpace
    letI : Qe (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Ioo T' T,
      ∀ x ∈ G.m4.awj s A, ∀ t ∈ Ioo T' T,
        (G.m4.flow.connection t).iQ x ≤ K := by
  apply G.zlQ H A hA
  intro s hs x hx t ht
  exact G.gDE t ht x
end adL
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter Poincare.Gluing
open scoped Manifold ContDiff Topology
namespace PoincareMT.adN
noncomputable def mfL
    {ι : Type} [Countable ι] {n : ℕ} {T' T : ℝ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i)) (hO : buN U hU O)
    (hclosed : ∀ i j, IsClosed {q : Piece U i × Piece U j |
      O.Rel ⟨i, q.1⟩ ⟨j, q.2⟩})
    [Qy (Quotient O.setoid)]
    {D : ℕ → d5 n}
    (G : ∀ k, anZ n T' T (D k))
    (F : anZ n T' T (O.cl1 U hU hO hclosed))
    (ayB : ℝ → ∀ i, a7w U hU i)
    (lV : ∀ t, bK7 U hU O (ayB t))
    (hF : let C := O.cl1 U hU hO hclosed
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
      F.flow.metric = fun t => bof U hU O hO (ayB t) (lV t))
    {E : ℕ → Set (Quotient O.setoid)}
    (hE : ∀ k, IsOpen (E k)) (zmZ : ∀ k, IsConnected (E k))
    (dQq : ∀ k, Ql (closure (E k)))
    (a4k : Monotone E) (a1g : (⋃ k, E k) = Set.univ)
    (f : ∀ k, Quotient O.setoid → (D k).carrier)
    (hemb : ∀ k, letI : Qc (D k).carrier := (D k).topologicalSpace
      Topology.IsOpenEmbedding (fun x : E k => f k x))
    (hf : letI := atE U hU O
      ∀ k, letI : Qc (D k).carrier := (D k).topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) (D k).carrier := (D k).chartedSpace
      IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (f k) (E k))
    (hbase : ∀ k, F.base ∈ E k)
    (gM8 : ∀ k, f k F.base = (G k).base)
    (B : ι → ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (bka : ∀ i, Qh (B i) (Set.Ioo T' T ×ˢ U i))
    (hB : letI : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI : ∀ i, Qe (𝓡 n) ∞ (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
      ∀ t ∈ Set.Ioo T' T, ∀ i (x : Piece U i) v w,
        (ayB t i).inner x v w = B i (t, x) v w)
    (qO : letI : ∀ k, Qc (D k).carrier :=
        fun k => (D k).topologicalSpace
      letI : ∀ k, Qd (Qa ℝ (Fin n)) (D k).carrier :=
        fun k => (D k).chartedSpace
      letI : ∀ k, Qe (𝓡 n) ∞ (D k).carrier := fun k => (D k).isManifold
      ∀ i m K, Ql K → K ⊆ Set.Ioo T' T ×ˢ U i →
        Qt
          (fun k => iteratedFDeriv ℝ m
            (fun z : ℝ × Qa ℝ (Fin n) =>
              ((G k).flow.metric z.1).c7
                (aeT U hU (f k ∘ O.include i)) z.2))
          (iteratedFDeriv ℝ m (B i)) atTop K) :
    adL { carrier := D, flow := G } := by
  let C := O.cl1 U hU hO hclosed
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  letI : T2Space (Quotient O.setoid) := O.ePa hclosed
  letI : ∀ k, Qc (D k).carrier := fun k => (D k).topologicalSpace
  letI : ∀ k, Qd (Qa ℝ (Fin n)) (D k).carrier :=
    fun k => (D k).chartedSpace
  letI : ∀ k, Qe (𝓡 n) ∞ (D k).carrier := fun k => (D k).isManifold
  have hconv : ∀ i K, Ql K → K ⊆ Set.Ioo T' T ×ˢ U i →
      Qt
        (fun k p => ((G k).flow.metric p.1).c7
          (aeT U hU (f k ∘ O.include i)) p.2) (B i) atTop K := by
    intro i K hK hKU
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → ℝ × Qa ℝ (Fin n))).comp_tendstoUniformlyOn
          (qO i 0 K hK hKU)
  have hpull := zm0
    U hU O hO hclosed F G ayB lV hF hE a4k a1g f hemb hf
    bka (fun i t ht => hB t ht i) hconv
  have dnw := zm1
    U hU O hO hclosed F G ayB lV hF B hB E hE a4k f hemb hf qO
  refine
    { f9 := C
      m4 := F
      subsequence := fun k => k
      ahP := strictMono_id
      exhaustion := E
      ae9 := hE
      bhm := zmZ
      aWt := dQq
      aM9 := fun j => a4k (Nat.le_succ j)
      aR6 := a1g
      embedding := fun k => aNa.cvw F (G k)
        (hE k) (f k) (hemb k) (hf k) (Set.Ioo T' T)
      a1H := hbase
      ay7 := ?_
      b12 := hpull
      aWC := dnw }
  intro k
  exact congrArg (fun x => (0, x)) (gM8 k)
end PoincareMT.adN
namespace PoincareMT
noncomputable def adL.reindex
    {n : ℕ} {T' T : ℝ} {S : auw n T' T}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (G : adL
      { carrier := fun k => S.carrier (φ k)
        flow := fun k => S.flow (φ k) }) :
    adL S :=
  G.c2f hφ
end PoincareMT
end
section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
theorem oPr
    {n : ℕ} (U : ℕ → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type*} [∀ k, MetricSpace (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qe (𝓡 n) ∞ (M k)]
    {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j, TendstoLocallyUniformly
      (fun k (p : Piece U i × Piece U j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
    (L : ℕ → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
    (hbound : ∀ i j, ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x))))
    {i₀ : ℕ} (p : Piece U i₀) :
    letI : ∀ l, Jf (Piece U l) := fun l => (hU l).locallyCompactSpace
    let O := a7W (fun l q x y =>
      (hD l q).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))) L he c hc jG hopen hconn
    letI := atE U hU O
    ∀ A : ℕ → Set (Quotient O.setoid), (∀ j, Ql (A j)) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ V : ℕ → Set (Quotient O.setoid),
        (∀ j, IsOpen (V j) ∧ Ql (closure (V j)) ∧ A j ∪ {O.include i₀ p} ⊆ V j) ∧
      ∃ F : ∀ j, Quotient O.setoid → M (σ j),
        (∀ j, Topology.IsOpenEmbedding (fun x : V j => F j x) ∧
          IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (F j) (V j) ∧
          F j (O.include i₀ p) = e (σ j) i₀ p) ∧
        (∀ i C, Ql C → Qt
          (fun j x => dist (F j (O.include i x)) (e (σ j) i x)) (fun _ => 0) atTop C) ∧
        ∀ i m B, Ql B → B ⊆ U i →
          Qt (fun j => iteratedFDeriv ℝ m
            (azr U hU
              (fun x => Function.invFun (e (σ j) i) (F j (O.include i x)))))
            (iteratedFDeriv ℝ m id) atTop B := by
  classical
  let : ∀ l, Jf (Piece U l) := fun l => (hU l).locallyCompactSpace
  let hp := fun l q x y => (hD l q).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  let O := a7W hp L he c hc jG hopen hconn
  let := atE U hU O
  dsimp only
  intro A hA
  let C : ∀ i, CompactExhaustion (Piece U i) := fun i => CompactExhaustion.choice (Piece U i)
  let H : ℕ → Set (Quotient O.setoid) := fun j =>
    A j ∪ ⋃ i ∈ Finset.range (j + 1), O.include i '' C i j
  have hH (j : ℕ) : Ql (H j) :=
    (hA j).union ((Finset.range (j + 1)).isCompact_biUnion fun i _ =>
      ((C i).isCompact j).image (O.buM i).continuous)
  choose V hV hVc hHV F hF akM nQ using fun j =>
    zof U hU hD L he c hc jG hopen hconn
      hsmooth hbound p (H j) (hH j)
  have hCV (j i : ℕ) (hij : i ≤ j) : O.include i '' C i j ⊆ V j := by
    intro q hq
    apply hHV j
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hij), hq⟩⟩))
  let P : ℕ → ℕ → Prop := fun j k =>
    (Topology.IsOpenEmbedding (fun x : V j => F j k x) ∧
      IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (F j k) (V j) ∧
      F j k (O.include i₀ p) = e k i₀ p) ∧
    ∀ i ≤ j, ∀ x ∈ C i j, dist (F j k (O.include i x)) (e k i x) < 1 / ((j : ℝ) + 1)
  have hP (j : ℕ) : ∀ᶠ k in atTop, P j k := by
    have cQ := (Finset.range (j + 1)).eventually_all.mpr fun i hi =>
      Metric.tendstoUniformlyOn_iff.mp
        (akM j i (C i j) ((C i).isCompact j)
          (hCV j i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
        (1 / ((j : ℝ) + 1)) (by positivity)
    filter_upwards [hF j, cQ] with k hk hs
    refine ⟨hk, ?_⟩
    intro i hij x hx
    simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] using
      hs i (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hij)) x hx
  let f := fun (t j k : ℕ) => iteratedFDeriv ℝ t.unpair.2
    (azr U hU
      (fun x => Function.invFun (e k t.unpair.1) (F j k (O.include t.unpair.1 x))))
  let g := fun t : ℕ => iteratedFDeriv ℝ t.unpair.2 (id : Qa ℝ (Fin n) → _)
  let B := fun (t j : ℕ) => Subtype.val '' C t.unpair.1 j
  have hB (t : ℕ) : Monotone (B t) := fun j l hjl => image_mono ((C t.unpair.1).subset hjl)
  have hconv (j t : ℕ) (htj : t ≤ j) : Qt (f t j) (g t) atTop (B t j) := by
    apply nQ j t.unpair.1 t.unpair.2 (B t j)
      (((C t.unpair.1).isCompact j).image continuous_subtype_val)
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem Subtype.val
      (hCV j t.unpair.1 ((Nat.unpair_left_le t).trans htj) (mem_image_of_mem _ hx))
  obtain ⟨σ, hσ, hσP, zog⟩ :=
    Poincare.p5b f g B hB hconv hP
  refine ⟨σ, hσ, V, ?_, (fun j => F j (σ j)), (fun j => (hσP j).1), ?_, ?_⟩
  · intro j
    exact ⟨hV j, hVc j, (union_subset_union_left _ subset_union_left).trans (hHV j)⟩
  · intro i K hK
    obtain ⟨l, hKl⟩ := (C i).exists_superset_of_isCompact hK
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have cQ : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) < ε :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)
    filter_upwards [eventually_ge_atTop i, eventually_ge_atTop l, cQ] with j hij hlj hj x hx
    simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] using
      ((hσP j).2 i hij x ((C i).subset hlj (hKl hx))).trans hj
  · intro i m K hK hKU
    have hKr : K ⊆ range (Subtype.val : Piece U i → Qa ℝ (Fin n)) := by
      rintro x hx
      exact ⟨⟨x, hKU hx⟩, rfl⟩
    have hKi := (hU i).isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hK hKr
    obtain ⟨l, hKl⟩ := (C i).exists_superset_of_isCompact hKi
    have hsub : K ⊆ Subtype.val '' C i l := by
      intro x hx
      exact ⟨⟨x, hKU hx⟩, hKl hx, rfl⟩
    have h := zog (Nat.pair i m) l
    dsimp only [f, g, B] at h
    rw [Nat.unpair_pair] at h
    exact h.mono hsub
end PoincareMT.adN
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
structure bCE (m : ℕ) where
  bID : ℕ
  bLU : ℕ
  er6 : bID + bLU = m
  negative : Bool
  slots : (Fin (4 + bID) ⊕ Fin (4 + bLU)) ≃ Fin ((4 + m) + 4)
noncomputable def bmE (D : aO g)
    {m : ℕ} (T : bCE m) : r6 n M (4 + m) :=
  fun x v ↦ if T.negative = true then
    -(b0X D T.bID T.bLU T.slots x v)
  else b0X D T.bID T.bLU T.slots x v
noncomputable def btk (D : aO g)
    {m : ℕ} (L : List (bCE m)) : r6 n M (4 + m) :=
  fun x v ↦ (L.map (fun T ↦ bmE D T x v)).sum
private def eOg (k : ℕ) :
    (Fin 5 ⊕ Fin k) ≃ Fin ((k + 1) + 4) :=
  let h4 : Fin 5 ≃ (Fin 4 ⊕ PUnit.{1}) :=
    (finSuccEquiv 4).trans (Equiv.optionEquivSumPUnit.{0, 0} (Fin 4))
  let hk : Fin (k + 1) ≃ (Fin k ⊕ PUnit.{1}) :=
    (finSuccEquiv k).trans (Equiv.optionEquivSumPUnit.{0, 0} (Fin k))
  (h4.sumCongr (Equiv.refl (Fin k))).trans <|
    (Equiv.sumAssoc (Fin 4) PUnit.{1} (Fin k)).trans <|
      ((Equiv.refl (Fin 4)).sumCongr (Equiv.sumComm PUnit.{1} (Fin k))).trans <|
        (Equiv.sumComm (Fin 4) (Fin k ⊕ PUnit.{1})).trans <|
          (hk.symm.sumCongr (Equiv.refl (Fin 4))).trans finSumFinEquiv
private theorem uSN (k : ℕ) :
    eOg k (Sum.inl 0) = Fin.castAdd 4 (0 : Fin (k + 1)) := by
  simp [eOg, Equiv.sumCongr]
private theorem uSO (k : ℕ) (s : Fin 4) :
    eOg k (Sum.inl s.succ) = Fin.natAdd (k + 1) s := by
  simp [eOg, Equiv.sumCongr]
private theorem uSP (k : ℕ) (r : Fin k) :
    eOg k (Sum.inr r) = Fin.castAdd 4 r.succ := by
  simp [eOg, Equiv.sumCongr]
private def ffH (k : ℕ) :
    (Fin 4 ⊕ Fin (k + 1)) ≃ Fin ((k + 1) + 4) :=
  (Equiv.sumComm (Fin 4) (Fin (k + 1))).trans finSumFinEquiv
private theorem oJv (k : ℕ) (s : Fin 4) :
    ffH k (Sum.inl s) = Fin.natAdd (k + 1) s := by
  rfl
private theorem oJw (k : ℕ) (s : Fin (k + 1)) :
    ffH k (Sum.inr s) = Fin.castAdd 4 s := by
  rfl
private def oJx : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 4, 1, 6, 2, 5, 3, 7], ![0, 4, 1, 6, 3, 5, 2, 7],
    ![0, 4, 3, 6, 1, 5, 2, 7], ![0, 4, 2, 6, 1, 5, 3, 7],
    ![0, 4, 6, 5, 7, 1, 2, 3], ![1, 4, 6, 5, 0, 7, 2, 3],
    ![2, 4, 6, 5, 0, 1, 7, 3], ![3, 4, 6, 5, 0, 1, 2, 7]]
private theorem uSQ (row : Fin 8) :
    Function.Bijective (oJx row) := by
  fin_cases row <;> decide
private noncomputable def uSR (row : Fin 8) : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective (oJx row) (uSQ row)
private def lhE : Fin 4 → Fin 5 → Fin 5 :=
  ![![0, 4, 1, 3, 2], ![4, 0, 1, 3, 2],
    ![3, 0, 1, 4, 2], ![1, 0, 2, 3, 4]]
private theorem uSS (row : Fin 4) :
    Function.Bijective (lhE row) := by
  fin_cases row <;> decide
private noncomputable def oJy (row : Fin 4) :
    Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (lhE row) (uSS row)
private def jyL : Fin 2 → Fin 4 → Fin 4 :=
  ![![3, 0, 2, 1], ![1, 0, 2, 3]]
private theorem uST (row : Fin 2) :
    Function.Bijective (jyL row) := by
  fin_cases row <;> decide
private noncomputable def jyM (row : Fin 2) :
    Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (jyL row) (uST row)
private noncomputable def eOh (k : ℕ) (row : Fin 4) (r : Fin k) :
    (Fin 5 ⊕ Fin k) ≃ Fin ((k + 1) + 4) :=
  ((oJy row).sumCongr (Equiv.refl (Fin k))).trans
    ((Equiv.swap (Sum.inr r : Fin 5 ⊕ Fin k) (Sum.inl 4)).trans
      (eOg k))
private noncomputable def eOi (k : ℕ) :
    (Fin 4 ⊕ Fin (k + 1)) ≃ Fin ((k + 1) + 4) :=
  ((jyM 0).sumCongr (Equiv.refl (Fin (k + 1)))).trans
    ((Equiv.swap (Sum.inr (0 : Fin (k + 1)) : Fin 4 ⊕ Fin (k + 1))
      (Sum.inl 3)).trans (ffH k))
private noncomputable def d7t (k : ℕ) (r : Fin k) :
    (Fin 4 ⊕ Fin (k + 1)) ≃ Fin ((k + 1) + 4) :=
  ((jyM 1).sumCongr (Equiv.refl (Fin (k + 1)))).trans
    ((Equiv.swap (Sum.inr (0 : Fin (k + 1)) : Fin 4 ⊕ Fin (k + 1))
      (Sum.inl 1)).trans
      ((Equiv.swap (Sum.inr r.succ : Fin 4 ⊕ Fin (k + 1)) (Sum.inl 3)).trans
        (ffH k)))
private noncomputable def dA5 (row : Fin 8) (negative : Bool) :
    bCE 0 where
  bID := 0
  bLU := 0
  er6 := rfl
  negative := negative
  slots := finSumFinEquiv.trans (uSR row)
private noncomputable def jyN : List (bCE 0) :=
  [dA5 0 false, dA5 0 false,
   dA5 1 true, dA5 1 true,
   dA5 2 true, dA5 2 true,
   dA5 3 false, dA5 3 false,
   dA5 4 true, dA5 5 true,
   dA5 6 true, dA5 7 true]
private noncomputable def gwl (m : ℕ) (row : Fin 4)
    (r : Fin (4 + m)) : bCE (m + 1) where
  bID := 1
  bLU := m
  er6 := Nat.add_comm 1 m
  negative := ![false, false, true, true] row
  slots := eOh (4 + m) row r
private noncomputable def jyO (m : ℕ) (r : Fin (4 + m)) :
    bCE (m + 1) where
  bID := 0
  bLU := m + 1
  er6 := Nat.zero_add (m + 1)
  negative := true
  slots := d7t (4 + m) r
private noncomputable def lhF (m : ℕ) : bCE (m + 1) where
  bID := 0
  bLU := m + 1
  er6 := Nat.zero_add (m + 1)
  negative := true
  slots := eOi (4 + m)
private noncomputable def lhG (m : ℕ) (r : Fin (4 + m)) :
    List (bCE (m + 1)) :=
  [gwl m 0 r, gwl m 1 r,
   gwl m 2 r, jyO m r,
   jyO m r, gwl m 3 r]
private noncomputable def ibs (m : ℕ) :
    List (bCE (m + 1)) :=
  (List.ofFn (fun r : Fin (4 + m) ↦ lhG m r)).flatten ++
    [lhF m]
set_option maxHeartbeats 2000000 in
private theorem uSU (D : aO g)
    (row : Fin 8) (negative : Bool) (x : M)
    (v : Fin 4 → Qb (𝓡 n) x) :
    bmE D (dA5 row negative) x v =
      let b := g.orthonormalBasis x
      let R := D.jW x
      let C := ∑ p, ∑ q,
        (![R (v 0) (b p) (v 1) (b q) * R (v 2) (b p) (v 3) (b q),
           R (v 0) (b p) (v 1) (b q) * R (v 3) (b p) (v 2) (b q),
           R (v 0) (b p) (v 3) (b q) * R (v 1) (b p) (v 2) (b q),
           R (v 0) (b p) (v 2) (b q) * R (v 1) (b p) (v 3) (b q),
           R (v 0) (b p) (b q) (b p) * R (b q) (v 1) (v 2) (v 3),
           R (v 1) (b p) (b q) (b p) * R (v 0) (b q) (v 2) (v 3),
           R (v 2) (b p) (b q) (b p) * R (v 0) (v 1) (b q) (v 3),
           R (v 3) (b p) (b q) (b p) * R (v 0) (v 1) (v 2) (b q)] :
          Fin 8 → ℝ) row
      if negative = true then -C else C := by
  cases negative <;> fin_cases row <;> rfl
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uSV (D : aO g)
    (m : ℕ) (row : Fin 4) (r : Fin (4 + m)) (x : M)
    (a : Qb (𝓡 n) x)
    (v : Fin (4 + m) → Qb (𝓡 n) x) :
    bmE D (gwl m row r) x (Fin.cons a v) =
      let b := g.orthonormalBasis x
      let H := D.j7 D.wX x
      let T := D.aaC D.wX m x
      ∑ p, ∑ q,
        (![H ![a, v r, b p, b q, b p] * T (Function.update v r (b q)),
           H ![v r, a, b p, b q, b p] * T (Function.update v r (b q)),
           -(H ![b q, a, b p, v r, b p] * T (Function.update v r (b q))),
           -(H ![b p, a, b p, b q, v r] * T (Function.update v r (b q)))] :
          Fin 4 → ℝ) row := by
  classical
  let d := Module.finrank ℝ (Qb (𝓡 n) x)
  let b := g.orthonormalBasis x
  let W (p q : Fin d) : Fin ((4 + m + 1) + 4) → Qb (𝓡 n) x :=
    Fin.append (Fin.cons a v) ![b p, b p, b q, b q]
  have hE (p q : Fin d) (z : Fin 5) :
      W p q (eOg (4 + m) (Sum.inl z)) =
        (![a, b p, b p, b q, b q] : Fin 5 → Qb (𝓡 n) x) z := by
    cases z using Fin.cases with
    | zero => simp [W, uSN]
    | succ z =>
      rw [uSO]
      simp only [W, Fin.append_right]
      rfl
  have hF (p q : Fin d) (s : Fin (4 + m)) :
      W p q (eOg (4 + m) (Sum.inr s)) = v s := by
    simp [W, uSP]
  have hL (p q : Fin d) :
      (fun z : Fin 5 ↦ W p q (eOh (4 + m) row r (Sum.inl z))) =
        (![![a, v r, b p, b q, b p], ![v r, a, b p, b q, b p],
          ![b q, a, b p, v r, b p], ![b p, a, b p, b q, v r]] :
          Fin 4 → (Fin 5 → Qb (𝓡 n) x)) row := by
    fin_cases row <;> funext z <;> fin_cases z <;>
      simp [eOh, oJy, lhE,
        Equiv.sumCongr, Equiv.swap_apply_def, hE, hF]
  have hR (p q : Fin d) :
      (fun s : Fin (4 + m) ↦
        W p q (eOh (4 + m) row r (Sum.inr s))) =
        Function.update v r (b q) := by
    funext s
    by_cases hs : s = r
    · subst s
      simp [eOh, Equiv.sumCongr, hE]
    · simp [eOh, Equiv.sumCongr, Equiv.swap_apply_def, hF, hs]
  have hc : b0X D 1 m
      (eOh (4 + m) row r) x (Fin.cons a v) =
      ∑ p : Fin d, ∑ q : Fin d,
        D.j7 D.wX x
          ((![![a, v r, b p, b q, b p], ![v r, a, b p, b q, b p],
            ![b q, a, b p, v r, b p], ![b p, a, b p, b q, v r]] :
            Fin 4 → (Fin 5 → Qb (𝓡 n) x)) row) *
          D.aaC D.wX m x
            (Function.update v r (b q)) := by
    change (∑ p : Fin d, ∑ q : Fin d,
      D.j7 D.wX x
        (fun z ↦ W p q (eOh (4 + m) row r (Sum.inl z))) *
      D.aaC D.wX m x
        (fun s ↦ W p q (eOh (4 + m) row r (Sum.inr s)))) = _
    simp only [hL, hR]
  simp only [bmE, gwl, hc]
  fin_cases row <;> simp [Finset.sum_neg_distrib, b, d]
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uSW (D : aO g)
    (m : ℕ) (r : Fin (4 + m)) (x : M)
    (a : Qb (𝓡 n) x)
    (v : Fin (4 + m) → Qb (𝓡 n) x) :
    bmE D (jyO m r) x (Fin.cons a v) =
      let b := g.orthonormalBasis x;
      -(∑ p, ∑ q, D.jW x a (b p) (b q) (v r) *
        D.aaC D.wX (m + 1) x
          (Fin.cons (b p) (Function.update v r (b q)))) := by
  classical
  let d := Module.finrank ℝ (Qb (𝓡 n) x)
  let b := g.orthonormalBasis x
  let W (p q : Fin d) : Fin ((4 + m + 1) + 4) → Qb (𝓡 n) x :=
    Fin.append (Fin.cons a v) ![b p, b p, b q, b q]
  have hE (p q : Fin d) (z : Fin 4) :
      W p q (ffH (4 + m) (Sum.inl z)) =
        (![b p, b p, b q, b q] : Fin 4 → Qb (𝓡 n) x) z := by
    simp [W, oJv]
  have hF (p q : Fin d) (s : Fin (4 + m + 1)) :
      W p q (ffH (4 + m) (Sum.inr s)) =
        (Fin.cons a v : Fin (4 + m + 1) → Qb (𝓡 n) x) s := by
    simp [W, oJw]
  have hL (p q : Fin d) :
      (fun z : Fin 4 ↦ W p q (d7t (4 + m) r (Sum.inl z))) =
        (![a, b p, b q, v r] : Fin 4 → Qb (𝓡 n) x) := by
    funext z
    fin_cases z <;>
      simp [d7t, jyM, jyL,
        Equiv.sumCongr, Equiv.swap_apply_def, hE, hF, Ne.symm (Fin.succ_ne_zero r)]
  have hR (p q : Fin d) :
      (fun s : Fin (4 + m + 1) ↦
        W p q (d7t (4 + m) r (Sum.inr s))) =
        Fin.cons (b p) (Function.update v r (b q)) := by
    funext s
    cases s using Fin.cases with
    | zero =>
      simp [d7t, Equiv.sumCongr, Equiv.swap_apply_def,
        hE]
    | succ s =>
      by_cases hs : s = r
      · subst s
        simp [d7t, Equiv.sumCongr, Equiv.swap_apply_def, hE]
      · simp [d7t, Equiv.sumCongr, Equiv.swap_apply_def,
          hF, hs]
  simp only [bmE, jyO, if_true,
    b0X]
  change -(∑ p : Fin d, ∑ q : Fin d,
    D.wX x
      (fun z ↦ W p q (d7t (4 + m) r (Sum.inl z))) *
    D.aaC D.wX (m + 1) x
      (fun s ↦ W p q (d7t (4 + m) r (Sum.inr s)))) = _
  apply congrArg (fun z : ℝ ↦ -z)
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  have hleft : D.wX x
      (fun z ↦ W p q (d7t (4 + m) r (Sum.inl z))) =
      D.wX x (![a, b p, b q, v r] : Fin 4 → Qb (𝓡 n) x) := by
    exact congrArg (D.wX x) (hL p q)
  have hright : D.aaC D.wX (m + 1) x
      (fun s ↦ W p q (d7t (4 + m) r (Sum.inr s))) =
      D.aaC D.wX (m + 1) x
        (Fin.cons (b p) (Function.update v r (b q))) := by
    exact congrArg
      (D.aaC D.wX (m + 1) x)
      (hR p q)
  exact congrArg₂ (· * ·) hleft hright
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uSX (D : aO g)
    (m : ℕ) (x : M) (a : Qb (𝓡 n) x)
    (v : Fin (4 + m) → Qb (𝓡 n) x) :
    bmE D (lhF m) x (Fin.cons a v) =
      let b := g.orthonormalBasis x;
      -(∑ p, ∑ q, D.jW x a (b p) (b q) (b p) *
        D.aaC D.wX (m + 1) x
          (Fin.cons (b q) v)) := by
  classical
  let d := Module.finrank ℝ (Qb (𝓡 n) x)
  let b := g.orthonormalBasis x
  let W (p q : Fin d) : Fin ((4 + m + 1) + 4) → Qb (𝓡 n) x :=
    Fin.append (Fin.cons a v) ![b p, b p, b q, b q]
  have hE (p q : Fin d) (z : Fin 4) :
      W p q (ffH (4 + m) (Sum.inl z)) =
        (![b p, b p, b q, b q] : Fin 4 → Qb (𝓡 n) x) z := by
    simp [W, oJv]
  have hF (p q : Fin d) (s : Fin (4 + m + 1)) :
      W p q (ffH (4 + m) (Sum.inr s)) =
        (Fin.cons a v : Fin (4 + m + 1) → Qb (𝓡 n) x) s := by
    simp [W, oJw]
  have hL (p q : Fin d) :
      (fun z : Fin 4 ↦ W p q (eOi (4 + m) (Sum.inl z))) =
        (![a, b p, b q, b p] : Fin 4 → Qb (𝓡 n) x) := by
    funext z
    fin_cases z <;>
      simp [eOi, jyM, jyL,
        Equiv.sumCongr, Equiv.swap_apply_def, hE, hF]
  have hR (p q : Fin d) :
      (fun s : Fin (4 + m + 1) ↦
        W p q (eOi (4 + m) (Sum.inr s))) = Fin.cons (b q) v := by
    funext s
    cases s using Fin.cases <;>
      simp [eOi, Equiv.sumCongr, Equiv.swap_apply_def, hE, hF]
  simp only [bmE, lhF, if_true,
    b0X]
  change -(∑ p : Fin d, ∑ q : Fin d,
    D.wX x
      (fun z ↦ W p q (eOi (4 + m) (Sum.inl z))) *
    D.aaC D.wX (m + 1) x
      (fun s ↦ W p q (eOi (4 + m) (Sum.inr s)))) = _
  apply congrArg (fun z : ℝ ↦ -z)
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  have hleft : D.wX x
      (fun z ↦ W p q (eOi (4 + m) (Sum.inl z))) =
      D.wX x (![a, b p, b q, b p] : Fin 4 → Qb (𝓡 n) x) := by
    exact congrArg (D.wX x) (hL p q)
  have hright : D.aaC D.wX (m + 1) x
      (fun s ↦ W p q (eOi (4 + m) (Sum.inr s))) =
      D.aaC D.wX (m + 1) x
        (Fin.cons (b q) v) := by
    exact congrArg
      (D.aaC D.wX (m + 1) x)
      (hR p q)
  exact congrArg₂ (· * ·) hleft hright
private theorem uSY : jyN.length = 12 := by
  rfl
private theorem uSZ (m : ℕ) (r : Fin (4 + m)) :
    (lhG m r).length = 6 := by
  rfl
private theorem uS0 (m : ℕ) :
    (ibs m).length = 6 * (4 + m) + 1 := by
  simp [ibs, List.length_flatten, List.map_ofFn,
    Function.comp_def, uSZ, Nat.mul_comm]
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uS1 (D : aO g) :
    (fun (x : M) (v : Fin 4 → Qb (𝓡 n) x) ↦
      D.aMV x (v 0) (v 1) (v 2) (v 3)) =
      btk D jyN := by
  classical
  funext x v
  let b := g.orthonormalBasis x
  have htrace (u : Qb (𝓡 n) x) (f : Qb (𝓡 n) x → ℝ) :
      (∑ q, D.e4 x u (b q) * f (b q)) =
        ∑ p, ∑ q, D.jW x u (b p) (b q) (b p) * f (b q) := by
    simp only [aO.e4, b, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [btk, jyN, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, uSU]
  simp only [Matrix.cons_val, Bool.false_eq_true, if_false, if_true]
  simp only [aO.aMV, aO.aua,
    Finset.sum_add_distrib]
  rw [htrace (v 0) (fun z ↦ D.jW x z (v 1) (v 2) (v 3)),
    htrace (v 1) (fun z ↦ D.jW x (v 0) z (v 2) (v 3)),
    htrace (v 2) (fun z ↦ D.jW x (v 0) (v 1) z (v 3)),
    htrace (v 3) (fun z ↦ D.jW x (v 0) (v 1) (v 2) z)]
  ring
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uS2 (D : aO g) (m : ℕ) :
    ibr D
      (D.aaC D.wX m) =
      btk D (ibs m) := by
  classical
  funext x V
  obtain ⟨a, v, rfl⟩ := Fin.exists_cons V
  let d := Module.finrank ℝ (Qb (𝓡 n) x)
  let b := g.orthonormalBasis x
  let H := D.j7 D.wX x
  let T := D.aaC D.wX m x
  let K := D.aaC D.wX (m + 1) x
  have bvo :
      (∑ r : Fin (4 + m), ∑ q : Fin d, ∑ p : Fin d,
        H ![a, v r, b p, b q, b p] * T (Function.update v r (b q))) =
      ∑ r : Fin (4 + m), ∑ p : Fin d, ∑ q : Fin d,
        H ![a, v r, b p, b q, b p] * T (Function.update v r (b q)) := by
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
  have oJz :
      (∑ r : Fin (4 + m), ∑ q : Fin d, ∑ p : Fin d,
        H ![v r, a, b p, b q, b p] * T (Function.update v r (b q))) =
      ∑ r : Fin (4 + m), ∑ p : Fin d, ∑ q : Fin d,
        H ![v r, a, b p, b q, b p] * T (Function.update v r (b q)) := by
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
  have oJA :
      (∑ r : Fin (4 + m), ∑ q : Fin d, ∑ p : Fin d,
        H ![b q, a, b p, v r, b p] * T (Function.update v r (b q))) =
      ∑ r : Fin (4 + m), ∑ p : Fin d, ∑ q : Fin d,
        H ![b q, a, b p, v r, b p] * T (Function.update v r (b q)) := by
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
  have ag1 :
      (∑ p : Fin d, ∑ r : Fin (4 + m), ∑ q : Fin d,
        D.jW x a (b p) (b q) (v r) *
          K (Fin.cons (b p) (Function.update v r (b q)))) =
      ∑ r : Fin (4 + m), ∑ p : Fin d, ∑ q : Fin d,
        D.jW x a (b p) (b q) (v r) *
          K (Fin.cons (b p) (Function.update v r (b q))) := by
    rw [Finset.sum_comm]
  have aYO :
      (∑ p : Fin d, ∑ r : Fin (4 + m), ∑ q : Fin d,
        H ![b p, a, b p, b q, v r] * T (Function.update v r (b q))) =
      ∑ r : Fin (4 + m), ∑ p : Fin d, ∑ q : Fin d,
        H ![b p, a, b p, b q, v r] * T (Function.update v r (b q)) := by
    rw [Finset.sum_comm]
  simp only [K, aO.aaC] at ag1
  dsimp only [H, T, b] at bvo oJz oJA ag1 aYO
  simp only [btk, ibs, List.map_append, List.sum_append,
    List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, lhG, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, uSV, uSW,
    uSX]
  simp only [Matrix.cons_val, ibr, Fin.cons_zero, Fin.cons_succ,
    ibt, add_mul, sub_mul,
    Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, add_zero]
  rw [bvo, oJz, oJA, ag1, aYO]
  simp only [aO.aaC, d]
  ring
theorem uSG (D : aO g) :
    ∃ L : List (bCE 0), L.length = 12 ∧
      (fun (x : M) (v : Fin 4 → Qb (𝓡 n) x) ↦
        D.aMV x (v 0) (v 1) (v 2) (v 3)) =
        btk D L := by
  exact ⟨jyN, uSY, uS1 D⟩
theorem uSH (D : aO g) (m : ℕ) :
    ∃ L : List (bCE (m + 1)), L.length = 6 * (4 + m) + 1 ∧
      ibr D
        (D.aaC D.wX m) =
        btk D L := by
  exact ⟨ibs m, uS0 m, uS2 D m⟩
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
lemma lhL
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M) (u v : Qb (𝓡 n) x) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    F.aIL (fun s => (F.connection s).v9) t x ![u, v] =
      2 * ∑ i, ∑ j, D.jW x u (b i) v (b j) * D.e4 x (b i) (b j) := by
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  have hD := hC.acO n M (F.metric t) D
  have hd := (hC.e4_evolution n M J F t (interior_subset ht) x u v).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  have ha := D.jyR D.v9 x u v
  simp only [aO.v9, Matrix.cons_val_zero, Matrix.cons_val_one] at ha
  have hact : D.aWq D.v9 x ![u, v] =
      2 * ∑ i, D.e4 x u (b i) * D.e4 x (b i) v := by
    rw [ha, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hD.2.2.2.1 x v (b i) u v).2.2.2]
    ring
  dsimp only
  unfold aIL
  change deriv (fun s => (F.connection s).e4 x u v) t +
    D.aWq D.v9 x ![u, v] -
    D.agS D.v9 x ![u, v] = _
  rw [hd.deriv, hact]
  dsimp only [aO.bhf, D, b]
  ring
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
lemma oJH
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (a b c d : Qb (𝓡 n) x) :
    let D := F.connection t
    F.aIL (fun s => (F.connection s).wX)
        t x ![a, b, c, d] =
      2 * (D.aua x a b c d - D.aua x a b d c -
        D.aua x a d b c + D.aua x a c b d) := by
  classical
  let D := F.connection t
  let e := (F.metric t).orthonormalBasis x
  have hd := (hC.bSP n M J F t (interior_subset ht) x a b c d).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  have ha : D.aWq D.wX x ![a, b, c, d] =
      (∑ i, D.e4 x a (e i) * D.jW x (e i) b c d) +
      (∑ i, D.e4 x b (e i) * D.jW x a (e i) c d) +
      (∑ i, D.e4 x c (e i) * D.jW x a b (e i) d) +
      (∑ i, D.e4 x d (e i) * D.jW x a b c (e i)) := by
    unfold aO.aWq
    rw [Fin.sum_univ_four]
    simp [aO.wX, Function.update, e]
  dsimp only
  unfold aIL
  change deriv (fun s => (F.connection s).jW x a b c d) t +
    D.aWq D.wX x ![a, b, c, d] -
    D.agS D.wX x ![a, b, c, d] = _
  rw [hd.deriv, ha]
  dsimp only [aO.aMV, D, e]
  simp only [Finset.sum_add_distrib]
  ring
end PoincareMT.bY
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem ffD (F : bY n M J)
    (t : ℝ) (ht : t ∈ J) (x : M) (u v w z : Qb (𝓡 n) x) :
    Qz (fun s ↦ (F.connection s).jW x u v w z)
      ((F.connection t).agS (F.connection t).wX x ![u, v, w, z] +
        (F.connection t).aMV x u v w z) J t := by
  exact aaH.uT8 F x u v w z
    (fun s ↦
      (F.connection s).agS (F.connection s).wX x ![u, v, w, z] +
        (F.connection s).aMV x u v w z)
    (aaH.uT7 F x u v w z)
    (fun s hs ↦ aaH.oJt F hs x u v w z) t ht
theorem ibn (F : bY n M J)
    (t : ℝ) (ht : t ∈ J) (x : M) (u v : Qb (𝓡 n) x) :
    Qz (fun s ↦ (F.connection s).e4 x u v)
      ((F.connection t).agS (F.connection t).v9 x ![u, v] +
        (F.connection t).bhf x u v) J t := by
  exact aaH.uUh F x u v
    (fun s ↦ (F.connection s).agS (F.connection s).v9 x ![u, v] +
      (F.connection s).bhf x u v)
    (aaH.uT2 F x u v)
    (fun s hs ↦ aaH.uUi F hs x u v) t ht
end PoincareMT.bY
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem jz1 {q : aGf} {x : M}
    (C : dQX q x)
    {alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)}
    {F : Qx abk (yW (M := M))}
    (hF : bLY q x alpha F)
    (G : Qx abk (yW (M := M))) :
    bLY q x alpha G ↔ F.Homotopic G := by
  obtain ⟨Gamma, ahj, fNf, eOD⟩ := hF
  constructor
  · rintro ⟨Delta, aOs, icL, u1h⟩
    have u1i := (C.icK Gamma Delta ahj aOs).mpr
      (fNf.trans icL.symm)
    exact eOD.trans (u1i.trans u1h.symm)
  · intro hFG
    exact ⟨Gamma, ahj, fNf, hFG.symm.trans eOD⟩
theorem u1j {q : aGf} {x : M}
    (C : dQX q x) : oME q x := by
  intro F aag
  obtain ⟨Gamma, ahj, eOD⟩ := C.oMF F aag
  have seed : ∃ alpha : HomotopyGroup.Pi 2 (yW (M := M))
      (aky x), bCF Gamma = ⟨x, alpha⟩ := by
    have hbase := ahj.1
    cases hbase
    exact ⟨Gamma.cYb, rfl⟩
  obtain ⟨alpha, fNf⟩ := seed
  refine ⟨alpha, ⟨Gamma, ahj, fNf, eOD⟩, ?_⟩
  rintro beta ⟨Delta, aOs, icL, u1k⟩
  have ctp := (C.icK Gamma Delta ahj aOs).mp
    (eOD.symm.trans u1k)
  have ae0 := icL.symm.trans (ctp.symm.trans fNf)
  exact eq_of_heq (Sigma.mk.inj ae0).2
theorem lj2 {q : aGf} {x : M}
    (C : dQX q x) (g : RiemannianMetric 3 M)
    {alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)}
    {F : Qx abk (yW (M := M))}
    (hF : bLY q x alpha F) :
    icJ q g x alpha = esA g F := by
  ext w
  constructor
  · rintro ⟨G, aag, hG, oT⟩
    exact ⟨G, aag, (jz1 C hF G).mp hG, oT⟩
  · rintro ⟨G, aag, hFG, oT⟩
    exact ⟨G, aag, (jz1 C hF G).mpr hFG, oT⟩
theorem u1l [T2Space M] [SecondCountableTopology M]
    (W : aVC.{u}) {q : aGf} {x : M}
    (C : dQX q x) (g : RiemannianMetric 3 M)
    (compact : Ql (Set.univ : Set M))
    (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)) :
    ff9 q g x alpha := by
  obtain ⟨Gamma, ahj, alR⟩ := C.gw5 alpha
  let F := boF Gamma
  have aag : a0w F := Gamma.eOE
  have hF : bLY q x alpha F :=
    ⟨Gamma, ahj, alR, ContinuousMap.Homotopic.refl F⟩
  have aDX := W.ff5 g compact F aag
  have hrange := lj2 C g hF
  have oT : bdN q g x alpha = b04 g F :=
    congrArg sInf hrange
  refine
    { u08 := ⟨Gamma, ahj, alR⟩
      nonempty := hrange.symm ▸ aDX.nonempty
      bounded_below := hrange.symm ▸ aDX.bounded_below
      nonnegative := oT.symm ▸ aDX.nonnegative
      u09 := fun _ _ hG => lj2 C g hG
      jzZ := fun _ _ hG => congrArg sInf (lj2 C g hG)
      e9E := ?_ }
  intro epsilon hepsilon
  obtain ⟨G, esC, hFG, iJ⟩ := aDX.e9E epsilon hepsilon
  exact ⟨G, esC, (jz1 C hF G).mpr hFG,
    oT.symm ▸ iJ⟩
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal unitInterval
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
noncomputable def icO
    (q : aGf) (x : M) : beX (M := M) := by
  let F : Qx abk (yW (M := M)) :=
    dxp x
  let R : Qx (Fin 2 → I) (yW (M := M)) :=
    ContinuousMap.const _ (aky x)
  let E : abk × aW → M := fun _ => x
  refine {
    basepoint := x
    family := F
    cYb := 1
    bCG := {
      daX := R
      d7K := by intro y hy; rfl
      b5U := q.map
      jz4 := q.surjective
      jz5 := ⟨q.pole, q.cf7⟩
      jz6 := q.dQZ
      esE := by intro y; rfl
      class_eq := by
        rfl }
    continuous := F.continuous
    jz7 := by
      intro i
      change Qo (fun p : abk × q9 =>
        esF (aky x) p.2 i)
      convert (continuous_const : Qo (fun _ : abk × q9 =>
        (⟨x, 0⟩ : TangentBundle (𝓡 3) M))) using 1
      funext p
      simp only [esF]
      congr 1
      rw [show oMR (aky x) = (fun _ : aW => x) by rfl]
      rw [mfderiv_const]
      rfl
    eOE := by
      intro c
      refine ⟨fun _ => x, continuous_const, ?_⟩
      intro z
      rfl
    jz8 := by
      refine ⟨E, ?_, ?_, ?_⟩
      · exact continuous_const.continuousOn
      · intro c z
        rfl
      · intro c
        simpa using (contMDiff_const.contMDiffOn :
          Qi (𝓡 2) (𝓡 3) 1 (fun _ : aW => x) b84) }
theorem u1B
    (q : aGf) (x : M) :
    bvG q x (icO q x) := by
  refine ⟨rfl, ?_⟩
  rfl
theorem u1C
    (q : aGf) (x : M) :
    bCF (icO q x) =
      ⟨x, (1 : HomotopyGroup.Pi 2
        (yW (M := M)) (aky x))⟩ := by
  rfl
theorem u1D
    (S : aPQ.{u})
    [T2Space M] [SecondCountableTopology M]
    (compact : Ql (Set.univ : Set M))
    (connected : IsConnected (Set.univ : Set M))
    (x : M)
    (gw2 : Subsingleton (HomotopyGroup.Pi 2 M x))
    (alpha : HomotopyGroup.Pi 2 (yW (M := M))
      (aky x))
    (Gamma : beX (M := M))
    (aiA : bvG S.quotient x Gamma)
    (alR : bCF Gamma = ⟨x, alpha⟩)
    (aal : alpha ≠ 1) :
    ¬ (boF Gamma).Homotopic (dxp x) := by
  intro hconst
  let C := S.core compact connected x gw2
  have hzero := u1B S.quotient x
  have u1E := u1C S.quotient x
  have hhom : (boF Gamma).Homotopic
      (boF (icO S.quotient x)) := by
    exact hconst.trans (ContinuousMap.Homotopic.refl (dxp x))
  have oO : bCF Gamma =
      bCF (icO S.quotient x) :=
    (C.icK Gamma (icO S.quotient x)
      aiA hzero).mp hhom
  have hpair : (⟨x, alpha⟩ : Sigma (fun z : M =>
      HomotopyGroup.Pi 2 (yW (M := M)) (aky z))) =
      ⟨x, (1 : HomotopyGroup.Pi 2
        (yW (M := M)) (aky x))⟩ := by
    exact alR.symm.trans (oO.trans u1E)
  apply aal
  exact eq_of_heq (Sigma.mk.inj hpair).2
end PoincareMT
end
section
open scoped Topology unitInterval
universe u v w
namespace PoincareMT
theorem lke
    {X : Type u} {Y : Type v} {Z : Type w}
    [Qc X] [Qc Y] [Qc Z]
    {n : ℕ} {x : X} {y : Y} {z : Z}
    (f : C(X, Y)) (g : C(Y, Z)) (hf : f x = y) (hg : g y = z)
    (a : HomotopyGroup.Pi n X x) :
    aBg g hg (aBg f hf a) =
      aBg (g.comp f) ((congrArg g hf).trans hg) a := by
  induction a using Quotient.inductionOn with | h a => rfl
theorem u2E
    {X : Type u} [Qc X] {n : ℕ} {x : X}
    (a : HomotopyGroup.Pi n X x) :
    aBg (ContinuousMap.id X) rfl a = a := by
  induction a using Quotient.inductionOn with | h a => rfl
theorem oM5
    (B : aGH.{u})
    {X Y : Type u} [Qc X] [Qc Y]
    {n : ℕ} {x y : X} {x' y' : Y}
    (f : C(X, Y)) (p : Path x y) (q : Path x' y')
    (h₀ : f x = x') (h₁ : f y = y')
    (hq : ∀ t, q t = f (p t)) (a : HomotopyGroup.Pi n X x) :
    bfF.map (B.transport n) q
        (aBg f h₀ a) =
      aBg f h₁
        (bfF.map (B.transport n) p a) := by
  subst x'
  subst y'
  have hq' : q = p.map f.continuous := by ext t; exact hq t
  subst q
  exact B.naturality n f p a
private theorem u3G
    {X : Type u} [Qc X] {n : ℕ} (x : X) :
    Function.Injective (aBg (n := n) (x := (1, x)) (y := x)
      (⟨Prod.snd, continuous_snd⟩ : C(I × X, X))
      (rfl : ((1 : I), x).2 = x)) := by
  let oNs : C(X, I × X) := ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  have yQ (a : HomotopyGroup.Pi n (I × X) (1, x)) :
      aBg oNs rfl
        (aBg (⟨Prod.snd, continuous_snd⟩ : C(I × X, X)) rfl a) = a := by
    induction a using Quotient.inductionOn with | h a =>
      apply Quotient.sound
      apply ContinuousMap.HomotopicRel.symm
      refine ⟨{ toFun := fun z => (max z.1 (a z.2).1, (a z.2).2)
                continuous_toFun := ?_
                map_zero_left := ?_
                map_one_left := ?_
                prop' := ?_ }⟩
      · exact (continuous_fst.max (continuous_fst.comp
          (a.val.continuous.comp continuous_snd))).prodMk
          (continuous_snd.comp (a.val.continuous.comp continuous_snd))
      · intro z
        simp
      · intro z
        simp [oNs, fNk, unitInterval.le_one']
      · intro t z hz
        change (max t (a z).1, (a z).2) = a z
        have haz : a z = (1, x) := a.property z hz
        rw [haz]
        simp [unitInterval.le_one']
  intro a b h
  rw [← yQ a, ← yQ b, h]
theorem u3H
    (B : aGH.{u})
    {X Y : Type u} [Qc X] [Qc Y]
    {n : ℕ} {f g : C(X, Y)} (H : f.Homotopy g)
    (x : X) (a : HomotopyGroup.Pi n X x) :
    let p : Path (f x) (g x) :=
      { toFun := fun t => H (t, x)
        continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
        source' := H.apply_zero x
        target' := H.apply_one x }
    bfF.map (B.transport n) p
      (aBg f rfl a) = aBg g rfl a := by
  let i₀ : C(X, I × X) := ⟨fun z => (0, z), continuous_const.prodMk continuous_id⟩
  let i₁ : C(X, I × X) := ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  let r : C(I × X, X) := ⟨Prod.snd, continuous_snd⟩
  let p : Path ((0 : I), x) (1, x) :=
    { toFun := fun t => (t, x)
      continuous_toFun := continuous_id.prodMk continuous_const
      source' := rfl
      target' := rfl }
  have r8 (t : I) : r.comp (⟨fun z => (t, z),
      continuous_const.prodMk continuous_id⟩ : C(X, I × X)) = ContinuousMap.id X := rfl
  have hp : p.map r.continuous = Path.refl x := by ext t; rfl
  have aAA : bfF.map (B.transport n) p
      (aBg i₀ rfl a) = aBg i₁ rfl a := by
    apply u3G x
    rw [← B.naturality n r p, hp]
    exact ((B.transport n (X := X)).map_refl _).trans (by
      simp only [lke]
      rfl)
  let q : Path (f x) (g x) :=
    { toFun := fun t => H (t, x)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := H.apply_zero x
      target' := H.apply_one x }
  have hnat := oM5 B H.toContinuousMap p q
    (H.apply_zero x) (H.apply_one x) (fun _ => rfl)
    (aBg i₀ rfl a)
  rw [aAA] at hnat
  simp only [lke] at hnat
  have hf : H.toContinuousMap.comp i₀ = f := by ext z; exact H.apply_zero z
  have hg : H.toContinuousMap.comp i₁ = g := by ext z; exact H.apply_one z
  simp only [hf, hg] at hnat
  exact hnat
theorem u3F
    (B : aGH.{u})
    {X Y : Type u} [Qc X] [Qc Y]
    {n : ℕ} {f g : C(X, Y)} (H : f.Homotopy g)
    (x : X) {y z : Y} (p : Path y z)
    (hy : f x = y) (hz : g x = z)
    (hp : ∀ t, H (t, x) = p t) (a : HomotopyGroup.Pi n X x) :
    bfF.map (B.transport n) p
      (aBg f hy a) = aBg g hz a := by
  subst y
  subst z
  have h := u3H B H x a
  have abf : (show Path (f x) (g x) from
      { toFun := fun t => H (t, x)
        continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
        source' := H.apply_zero x
        target' := H.apply_one x }) = p := by ext t; exact hp t
  dsimp only at h
  subst p
  exact h
end PoincareMT
end
section
set_option maxHeartbeats 1000000
open Set
open scoped ContDiff NNReal
noncomputable section
namespace PoincareMT.bY.Frame
variable {P G : Type*}
  [Qg P] [Qp ℝ P] [FiniteDimensional ℝ P]
  [Qg G] [Qp ℝ G] [Jb G]
noncomputable local instance : Qg (G →L[ℝ] G) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qp ℝ (G →L[ℝ] G) :=
  ContinuousLinearMap.toNormedSpace
private def lGw (A D : G →L[ℝ] G) : (G × G) →L[ℝ] (G × G) :=
  (A.comp (ContinuousLinearMap.fst ℝ G G)).prod
    (D.comp (ContinuousLinearMap.fst ℝ G G) + A.comp (ContinuousLinearMap.snd ℝ G G))
private theorem wk7 (A D : G →L[ℝ] G) (z : G × G) :
    lGw A D z = (A z.1, D z.1 + A z.2) := rfl
private theorem wk8
    {A D : P × ℝ → G →L[ℝ] G} {S : Set (P × ℝ)}
    (hA : Qk ℝ ∞ A S) (hD : Qk ℝ ∞ D S) :
    Qk ℝ ∞ (fun q => lGw (A q) (D q)) S := by
  letI : Qg ((G × G) →L[ℝ] G) := ContinuousLinearMap.toNormedAddCommGroup
  letI : Qp ℝ ((G × G) →L[ℝ] G) := ContinuousLinearMap.toNormedSpace
  letI : Qg ((G × G) →L[ℝ] (G × G)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : Qp ℝ ((G × G) →L[ℝ] (G × G)) := ContinuousLinearMap.toNormedSpace
  exact (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := G × G) (F := G) (G := G) ℝ).contDiff.comp_contDiffOn
    ((hA.clm_comp contDiffOn_const).prodMk
      ((hD.clm_comp contDiffOn_const).add (hA.clm_comp contDiffOn_const)))
theorem wk9
    (n : ℕ) (A : P → ℝ → G →L[ℝ] G) {a b : ℝ} (hab : a ≤ b)
    {U : Set P} (hU : IsOpen U)
    (hA : Qk ℝ ∞ (Function.uncurry A) (U ×ˢ Icc a b))
    (Φ : P → ℝ → G) (oC : Qk ℝ ∞ (fun p => Φ p a) U)
    (adR : ∀ p ∈ U, ∀ t ∈ Icc a b,
      Qz (Φ p) (A p t (Φ p t)) (Icc a b) t) :
    Qk ℝ (n : WithTop ℕ∞) (Function.uncurry Φ) (U ×ˢ Icc a b) := by
  induction n generalizing G with
  | zero =>
      exact contDiffOn_zero.mpr (lGx A hab hU hA Φ oC adR)
  | succ n ih =>
      rcases eq_or_lt_of_le hab with heq | hlt
      · have h0 : Qk ℝ (n + 1 : WithTop ℕ∞)
            (fun q : P × ℝ => Φ q.1 a) (U ×ˢ Icc a b) :=
          (oC.of_le (by exact_mod_cast (show (n + 1 : ℕ∞) ≤ ⊤ from le_top))).comp
            contDiffOn_fst (fun _ hq => hq.1)
        apply h0.congr
        intro q hq
        have ht : q.2 = a := by obtain ⟨ht₁, ht₂⟩ := hq.2; linarith
        simp only [Function.uncurry, ht]
      have hΦn : Qk ℝ (n : WithTop ℕ∞) (Function.uncurry Φ) (U ×ˢ Icc a b) :=
        ih A hA Φ oC adR
      have hD : Qk ℝ (n : WithTop ℕ∞)
          (fun q : P × ℝ => fderiv ℝ (fun p => Φ p q.2) q.1) (U ×ˢ Icc a b) := by
        rw [contDiffOn_clm_apply]
        intro v
        let DA : P → ℝ → G →L[ℝ] G := fun p t => (fderiv ℝ (fun x => A x t) p) v
        let B : P → ℝ → (G × G) →L[ℝ] (G × G) :=
          fun p t => lGw (A p t) (DA p t)
        let Z : P → ℝ → G × G := fun p t => (Φ p t, (fderiv ℝ (fun x => Φ x t) p) v)
        have hDA : Qk ℝ ∞ (Function.uncurry DA) (U ×ˢ Icc a b) :=
          (pgN hlt hU hA).clm_apply contDiffOn_const
        have hB : Qk ℝ ∞ (Function.uncurry B) (U ×ˢ Icc a b) :=
          wk8 hA hDA
        have wlb : Qk ℝ ∞ (fun p => Z p a) U :=
          oC.prodMk ((oC.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const)
        have wlc : ∀ p ∈ U, ∀ t ∈ Icc a b,
            Qz (Z p) (B p t (Z p t)) (Icc a b) t := by
          intro p hp t ht
          have hv := (wld A hab hU hA Φ oC adR hp ht).clm_apply
            (hasDerivWithinAt_const (x := t) (s := Icc a b) (c := v))
          have hpair := (adR p hp t ht).prodMk hv
          simpa [Z, B, DA, wk7] using hpair
        exact (ih B hB Z wlb wlc).snd
      have htime : Qk ℝ (n : WithTop ℕ∞)
          (fun q : P × ℝ => A q.1 q.2 (Φ q.1 q.2)) (U ×ˢ Icc a b) :=
        (hA.of_le (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top))).clm_apply hΦn
      let D : P × ℝ → (P × ℝ) →L[ℝ] G := fun q =>
        (fderiv ℝ (fun p => Φ p q.2) q.1).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (A q.1 q.2 (Φ q.1 q.2)))
      have kX1 : Qk ℝ (n : WithTop ℕ∞)
          (fun q : P × ℝ => ContinuousLinearMap.toSpanSingleton ℝ (A q.1 q.2 (Φ q.1 q.2)))
          (U ×ˢ Icc a b) :=
        (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := G)).contDiff.comp_contDiffOn htime
      have hDn : Qk ℝ (n : WithTop ℕ∞) D (U ×ˢ Icc a b) := by
        exact (ContinuousLinearMap.coprodEquivL ℝ (E := P) (F := ℝ) (G := G)).contDiff.comp_contDiffOn
          (hD.prodMk kX1)
      have hder : ∀ q ∈ U ×ˢ Icc a b,
          HasFDerivWithinAt (Function.uncurry Φ) (D q) (U ×ˢ Icc a b) q := by
        intro q hq
        have hs := pgO A hab hU hA Φ oC adR hq.2
        have hx := (((hs q.1 hq.1).contDiffAt (hU.mem_nhds hq.1)).differentiableAt
          (by simp)).hasFDerivAt
        apply Poincare.wle (convex_Icc a b) hq hx
          (fun r hr => (adR r.1 hr.1 r.2 hr.2).hasFDerivWithinAt)
        exact ContinuousLinearMap.toSpanSingletonCLE.continuous.continuousAt.comp_continuousWithinAt
          ((hA.continuousOn.clm_apply
            (lGx A hab hU hA Φ oC adR)) q hq)
      have hud : UniqueDiffOn ℝ (U ×ˢ Icc a b) := hU.uniqueDiffOn.prod (uniqueDiffOn_Icc hlt)
      change Qk ℝ ((n : WithTop ℕ∞) + 1) (Function.uncurry Φ) (U ×ˢ Icc a b)
      exact (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hud).mpr
        ⟨by simp, D, hDn, hder⟩
theorem o3c
    (A : P → ℝ → G →L[ℝ] G) {a b : ℝ} (hab : a ≤ b)
    {U : Set P} (hU : IsOpen U)
    (hA : Qk ℝ ∞ (Function.uncurry A) (U ×ˢ Icc a b))
    (Φ : P → ℝ → G) (oC : Qk ℝ ∞ (fun p => Φ p a) U)
    (adR : ∀ p ∈ U, ∀ t ∈ Icc a b,
      Qz (Φ p) (A p t (Φ p t)) (Icc a b) t) :
    Qk ℝ ∞ (Function.uncurry Φ) (U ×ˢ Icc a b) := by
  rw [contDiffOn_infty]
  intro n
  exact wk9 n A hab hU hA Φ oC adR
end PoincareMT.bY.Frame
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {I : mO}
theorem u59
    (j5 : aaM.{u} n)
    (F : bY n M I.domain)
    (P : asF F.metric I)
    {T a b : ℝ} (q : adA F T a b) :
    ∃ p : zH (a4j F P) T a b
      (P.product.amx.tol9
        ((⟨T - a, q.agF a ⟨le_rfl, q.ordered.le⟩⟩, q.curve a)))
      (P.product.amx.tol9
        ((⟨T - b, q.agF b ⟨q.ordered.le, le_rfl⟩⟩, q.curve b))),
      ∀ (s : ℝ) (hs : s ∈ Icc a b),
        P.product.amx.tol9
          ((⟨T - s, q.agF s hs⟩, q.curve s)) = p.curve s := by
  let G := a4j F P
  let D := P.product.oZ.interval I
  let e := P.product.amx
  let g := dRa F P
  let α : ℝ → D.Point := fun s => D.aD4 (T - s)
  let L : ℝ → D.Point × M := fun s => (α s, q.curve s)
  let γ : ℝ → G.Point := e.tol9 ∘ L
  let v : ∀ s, G.Horizontal (γ s) := fun s =>
    g.abS (α s) (q.curve s) (jV (n := n) q.curve s)
  have lkY (s : ℝ) (hs : s ∈ Icc a b) : (α s).val = T - s :=
    D.cgb (q.agF s hs)
  have hα : Qi 𝓘(ℝ) (𝓡∂ 1) 1 α (Icc a b) :=
    (D.dBt.of_le (by simp)).comp
      (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn q.agF
  have hL : Qi 𝓘(ℝ) (gI n) 1 L (Ioo a b) :=
    (hα.mono Ioo_subset_Icc_self).prodMk q.regular
  have hγ : Qi 𝓘(ℝ) (gI n) 1 γ (Ioo a b) :=
    (e.smooth.of_le (by simp)).comp_contMDiffOn hL
  have hlift (s : ℝ) (hs : s ∈ Icc a b) :
      e.tol9 ((⟨T - s, q.agF s hs⟩, q.curve s)) = γ s := by
    have ht : α s = ⟨T - s, q.agF s hs⟩ := Subtype.ext (lkY s hs)
    change e.tol9 _ = e.tol9 (α s, q.curve s)
    rw [ht]
  have lB (s : ℝ) (hs : s ∈ Icc a b) : G.e9.rW (γ s) = T - s :=
    (e.asE (L s)).trans (lkY s hs)
  have hderiv (s : ℝ) (hs : s ∈ Ioo a b) :
      mfderiv 𝓘(ℝ) (gI n) γ s 1 =
        -G.e9.ajt (γ s) + (v s).val := by
    have hnh : Ioo a b ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
    have hu : UniqueDiffWithinAt ℝ (Ioo a b) s := isOpen_Ioo.uniqueDiffWithinAt hs
    have ht := q.agF s (Ioo_subset_Icc_self hs)
    have hsub : Qm (fun r : ℝ => T - r) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub T
    have fNF : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ)
        (fun r : ℝ => T - r) (Ioo a b) s :=
      hsub.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    have h9H : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ => T - r)
        (Ioo a b) s 1 = -1 := by
      rw [mfderivWithin_eq_fderivWithin]
      simpa using! congrArg (fun A : ℝ →L[ℝ] ℝ => A 1)
        (hsub.hasFDerivAt.hasFDerivWithinAt.fderivWithin hu)
    have hαd : mfderiv 𝓘(ℝ) (𝓡∂ 1) α s 1 = -D.apD (α s) := by
      rw [← mfderivWithin_of_mem_nhds hnh]
      change mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (D.aD4 ∘ (fun r => T - r))
        (Ioo a b) s 1 = _
      rw [mfderivWithin_comp s
        ((D.dBt (T - s) ht).mdifferentiableWithinAt (by simp))
        fNF (fun r hr => q.agF r (Ioo_subset_Icc_self hr)) hu.uniqueMDiffWithinAt]
      change mfderivWithin 𝓘(ℝ) (𝓡∂ 1) D.aD4 I.domain (T - s)
        (mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ => T - r) (Ioo a b) s 1) = _
      rw [h9H, D.lkZ ht]
      change (D.aWs (α s)).symm (-1) =
        -(D.aWs (α s)).symm 1
      exact map_neg _ _
    have hαm := ((hα.mono Ioo_subset_Icc_self s hs).mdifferentiableWithinAt
      (by simp)).mdifferentiableAt hnh
    have hqm := ((q.regular s hs).mdifferentiableWithinAt (by simp)).mdifferentiableAt hnh
    have hLm := ((hL s hs).mdifferentiableWithinAt (by simp)).mdifferentiableAt hnh
    have hLd : mfderiv 𝓘(ℝ) (gI n) L s 1 =
        (-D.apD (α s), jV (n := n) q.curve s) := by
      change mfderiv 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 n))
        (fun r => (α r, q.curve r)) s 1 = _
      rw [mfderiv_prodMk hαm hqm]
      change (mfderiv 𝓘(ℝ) (𝓡∂ 1) α s 1,
        mfderiv 𝓘(ℝ) (𝓡 n) q.curve s 1) = _
      rw [hαd]
      rfl
    change mfderiv 𝓘(ℝ) (gI n) (e.tol9 ∘ L) s 1 = _
    rw [mfderiv_comp_apply s (e.smooth.mdifferentiableAt (by simp)) hLm, hLd]
    rw [mfderiv_prod_eq_add_apply (e.smooth.mdifferentiableAt (by simp)),
      map_neg, e.bqJ, ← g.abS_eq]
    rfl
  have hdensity (s : ℝ) (hs : s ∈ Ioo a b) :
      aD5 G γ v s = aBX F T q.curve s := by
    have hc := lkW j5 F P
    unfold aD5 aBX
    change Real.sqrt s * (afA G.wC
      (e.tol9 (α s, q.curve s)) +
      G.e9.q8.inner (e.tol9 (α s, q.curve s))
        (g.abS (α s) (q.curve s) (jV (n := n) q.curve s))
        (g.abS (α s) (q.curve s) (jV (n := n) q.curve s))) = _
    erw [← hc.scalar_eq, ← g.ahN]
    change Real.sqrt s * ((F.connection (α s).val).aF (q.curve s) +
      (F.metric (α s).val).inner (q.curve s) _ _) = _
    rw [lkY s (Ioo_subset_Icc_self hs)]
  refine ⟨{
    akW := q.nonnegative
    ad4 := q.ordered
    a0H := e.asE _
    bhl := e.asE _
    curve := γ
    aTy := (hlift a ⟨le_rfl, q.ordered.le⟩).symm
    aQy := (hlift b ⟨q.ordered.le, le_rfl⟩).symm
    ay6 := lB
    bqM := e.smooth.continuous.comp_continuousOn
      (hα.continuousOn.prodMk q.continuous)
    a2Y := hγ
    zP := v
    a5B := hderiv
    a7U := ?_
  }, hlift⟩
  apply q.a1G.congr_uIoo
  intro s hs
  exact (hdensity s (by simpa only [uIoo_of_le q.ordered.le] using hs)).symm
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {I : mO}
theorem oOv
    (j5 : aaM.{u} n)
    (F : bY n M I.domain)
    (P : asF F.metric I)
    {T a b : ℝ} {x y : (a4j F P).Point}
    (p : zH (a4j F P) T a b x y)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    aBX F T (fun t => (p.curve t).2) s =
      a0I (a4j F P) p s := by
  let G := a4j F P
  let L : ℝ → (P.product.oZ.interval I).Point × M :=
    P.product.aLW.symm ∘ p.curve
  have hid : ∀ q : G.Point, P.product.aLW.symm q = q := by
    intro q
    have h := P.product.c0K (P.product.aLW.symm q)
    rw [P.product.aLW.apply_symm_apply] at h
    exact h.symm
  have hL : L = p.curve := funext fun t => hid (p.curve t)
  have he : P.product.amx.tol9 ∘ L = p.curve := by
    funext t
    exact (P.product.bIM (L t)).trans (congrFun hL t)
  have hreg : Qi 𝓘(ℝ) (gI n) 1 L (Ioo a b) :=
    (P.product.aLW.symm.contMDiff.of_le (by simp)).comp_contMDiffOn
      p.a2Y
  have hnh : Ioo a b ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have r8 := oOw P.product.amx
    (dRa F P) L
    ((hreg s hs).mdifferentiableWithinAt (by simp))
    (isOpen_Ioo.uniqueDiffWithinAt hs)
  rw [he, mfderivWithin_of_mem_nhds hnh,
    mfderivWithin_of_mem_nhds hnh] at r8
  have htime : G.e9.aou (p.curve s)
      (G.e9.ajt (p.curve s)) = 0 := by
    apply Subtype.ext
    simp only [G.e9.cRj,
      G.e9.ajt_normalized, one_smul, sub_self]
    rfl
  have lB : (p.curve s).1.val = T - s := p.ay6 s (Ioo_subset_Icc_self hs)
  have hscalar := (lkW j5 F P).scalar_eq
    (p.curve s).1 (p.curve s).2
  change (F.connection (p.curve s).1.val).aF (p.curve s).2 =
    afA G.wC
      (P.product.amx.tol9 (p.curve s)) at hscalar
  rw [P.product.bIM, lB] at hscalar
  have d7 := (dRa F P).ahN
    (L s).1 (L s).2
    (jV (n := n) (fun t => (L t).2) s)
    (jV (n := n) (fun t => (L t).2) s)
  unfold jV at d7
  rw [r8] at d7
  erw [hL, P.product.bIM] at d7
  erw [p.a5B s hs, map_add, map_neg, htime, neg_zero,
    G.e9.bIL, zero_add] at d7
  change (F.metric (p.curve s).1.val).inner _ _ _ = _ at d7
  rw [lB] at d7
  unfold aBX a0I aD5
  erw [hscalar, d7]
  rfl
theorem oOx
    (j5 : aaM.{u} n)
    (F : bY n M I.domain)
    (P : asF F.metric I)
    {T a b : ℝ} (hT : T ∈ I.domain)
    {x y : (a4j F P).Point}
    (p : zH (a4j F P) T a b x y) :
    ∃ q : adA F T a b,
      q.curve = (fun t => (p.curve t).2) := by
  refine ⟨{
    curve := fun t => (p.curve t).2
    nonnegative := p.akW
    ordered := p.ad4
    bhj := hT
    agF := ?_
    continuous := (lkX F P).continuous.comp_continuousOn
      p.bqM
    regular := (lkX F P).of_le (by simp)
      |>.comp_contMDiffOn p.a2Y
    a1G := ?_
  }, rfl⟩
  · intro s hs
    have h := (p.curve s).1.property
    change (p.curve s).1.val ∈ I.domain at h
    have ht : (p.curve s).1.val = T - s := p.ay6 s hs
    rwa [ht] at h
  · apply p.a7U.congr_uIoo
    intro s hs
    have hi : s ∈ Ioo a b := by simpa only [uIoo_of_le p.ad4.le] using hs
    exact (oOv j5 F P p hi).symm
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Metric
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vxy (E : acB G T x)
    {Z : G.Horizontal x} {s : ℝ} (akt : (Z, s) ∈ E.domain) (hs : 0 < s) :
    ∃ (b : G.jN.index) (N : Set G.Point)
      (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
        G.jN.wA b),
      IsOpen N ∧ E.gamma Z s ∈ N ∧
      Qi (gI n) (gI n) ∞ lift N ∧
      (∀ q ∈ N, (G.jN.cylinder b).tol9 (lift q) = q) ∧
      (∀ q ∈ N, (lift q).1.val = G.e9.rW q) ∧
      ∃ V : Set (G.Horizontal x), IsOpen V ∧ Convex ℝ V ∧ Z ∈ V ∧
        ∃ a c : ℝ, 0 < a ∧ a < s ∧ s ≤ c ∧
          V ×ˢ Icc a c ⊆ E.domain ∧
          (∀ z ∈ V ×ˢ Icc a c, E.gamma z.1 z.2 ∈ N) ∧
          V ×ˢ Icc a c ∈ 𝓝[b1B G T x] (Z, s) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qg (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  have lt9 := E.cII akt
  have hT : T ∈ I.domain := by
    rw [← G.e9.ct9]
    exact ⟨x, E.a0H⟩
  obtain ⟨d, hsd, lB, iJ⟩ := lua hT hs lt9.2
  let A := b1B G T x
  let B := (univ : Set (G.Horizontal x)) ×ˢ Icc 0 d
  have hBA : B ⊆ A := fun z hz => ⟨hz.2.1, lB z.2 hz.2⟩
  have hDn : E.domain ∈ 𝓝[A] (Z, s) := by
    obtain ⟨U, hU, hzU, hsub⟩ := E.d8W (Z, s) akt
    exact mem_nhdsWithin.mpr ⟨U, hU, hzU, hsub⟩
  obtain ⟨b, N, lift, hN, hpN, hlift, hrec, htime⟩ := cbj G (E.gamma Z s)
  have hpre : {z : G.Horizontal x × ℝ | E.gamma z.1 z.2 ∈ N} ∈ 𝓝[A] (Z, s) :=
    nhdsWithin_le_of_mem hDn
      ((E.fPN (Z, s) akt).preimage_mem_nhdsWithin (hN.mem_nhds hpN))
  have cQ : E.domain ∩ {z | E.gamma z.1 z.2 ∈ N} ∈ 𝓝[B] (Z, s) :=
    nhdsWithin_mono (Z, s) hBA (inter_mem hDn hpre)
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
set_option autoImplicit true
namespace PoincareMT.M10
export PoincareMT.abG
  (fgo cBa gAt jGf jGg ijw dbT ijx eQ0 asc dbU d9h jGh gAu lw6 lw7)
end PoincareMT.M10
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p} {a b : ℝ} {P Q : ∀ s, G.Horizontal (R.curve s)}
set_option backward.isDefEq.respectTransparency false in
theorem vAp
    (j5 : aaM.{u} n)
    (hP : bFV R a b P)
    (hQ : bFV R a b Q) {s : ℝ} (hs : s ∈ Icc a b) :
    Qz (fun r => G.e9.q8.inner (R.curve r) (P r) (Q r))
      0 (Icc a b) s := by
  obtain ⟨E, hE⟩ := hP.equation
  obtain ⟨F, hF⟩ := hQ.equation
  have hR := R.smooth.mono R.adn
  have hJ := uniqueDiffOn_Icc hP.ordered s hs
  have lB : (show ℝ from mfderiv (gI n) 𝓘(ℝ)
      G.e9.rW (R.curve s)
      (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) R.curve (Icc a b) s (1 : ℝ))) =
        -(2 * s) := by
    rw [mfderivWithin_subset hP.adn hJ.uniqueMDiffWithinAt
      ((hR s (hP.adn hs)).mdifferentiableWithinAt (by simp))]
    exact jET R (hP.adn hs)
  have hd := iiA E F hs hJ
    (((hR.mono hP.adn) s hs).mdifferentiableWithinAt (by simp))
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  rw [lB, G.e9.q8.symm (R.curve s) (P s),
    hE s hs, hF s hs, H.ena (R.curve s) (Q s)] at hd
  convert hd using 1
  ring
theorem jFb (j5 : aaM.{u} n)
    (hP : bFV R a b P)
    (hQ : bFV R a b Q)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    G.e9.q8.inner (R.curve t) (P t) (Q t) =
      G.e9.q8.inner (R.curve s) (P s) (Q s) := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => vAp j5 hP hQ hr)
    (C := 0) (fun _ _ => by simp) hs ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h
theorem vAo (j5 : aaM.{u} n)
    (hP : bFV R a b P)
    (hQ : bFV R a b Q)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (heq : P t₀ = Q t₀) :
    ∀ s ∈ Icc a b, P s = Q s := by
  intro s hs
  have hPP := jFb j5 hP hP ht₀ hs
  have hPQ := jFb j5 hP hQ ht₀ hs
  have hQQ := jFb j5 hQ hQ ht₀ hs
  rw [heq] at hPP hPQ
  by_contra hne
  have hpos := G.e9.q8.pos (R.curve s) (P s - Q s)
    (sub_ne_zero.mpr hne)
  simp only [map_sub, sub_apply] at hpos
  rw [G.e9.q8.symm (R.curve s) (Q s) (P s)] at hpos
  linarith
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
noncomputable def eQT (x : G.Point) (v : ahC n) :
    as6 G.e9 :=
  fun p => G.e9.aou p (VectorField.oX (gI n) x v p)
theorem oZD (x : G.Point) (v : ahC n) :
    aBV G.e9 (eQT x v)
      (extChartAt (gI n) x).source := by
  have r8 : Qv (gI n).tangent
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : TangentBundle (gI n) G.Point =>
        TotalSpace.mk' (Qa ℝ (Fin n)) (E := G.Horizontal) v.proj
          (G.e9.aou v.proj v.2)) := G.e9.b5W
  simpa only [extChartAt_source, aBV, eQT,
    Function.comp_def] using
    r8.comp_contMDiffOn (VectorField.aXO (gI n) x v)
variable (e : Trivialization (Qa ℝ (Fin n))
    (TotalSpace.proj : TotalSpace (Qa ℝ (Fin n)) G.Horizontal → G.Point))
  [MemTrivializationAtlas e]
noncomputable def fQp (x p : G.Point) :
    ahC n →L[ℝ] Qa ℝ (Fin n) :=
  (e.continuousLinearMapAt ℝ p).comp ((G.e9.aou p).comp
    ((trivializationAt (ahC n)
      (Qb (gI n) : G.Point → Type _) x).symmL ℝ p))
theorem vCh {x p : G.Point}
    (hx : p ∈ (extChartAt (gI n) x).source) (he : p ∈ e.baseSet) :
    Qs (gI n)
      𝓘(ℝ, ahC n →L[ℝ] Qa ℝ (Fin n)) ∞
      (fQp e x) p := by
  apply e8z
  intro v
  have hs := (oZD x v).contMDiffAt
    ((isOpen_extChartAt_source (I := gI n) x).mem_nhds hx)
  have hc := (e.contMDiffAt_iff (f := fun q =>
    TotalSpace.mk' (Qa ℝ (Fin n)) (E := G.Horizontal) q
      (eQT x v q)) (e.mem_source.mpr he)).mp hs
  apply hc.2.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with q hq
  exact e.continuousLinearMapAt_apply_of_mem ℝ hq _
theorem oZE
    {γ : ℝ → G.Point} {x : G.Point} {s : ℝ}
    (hx : γ s ∈ (extChartAt (gI n) x).source)
    (hγ : Qr 𝓘(ℝ) (gI n) γ s) :
    fQp e x (γ s)
        (deriv ((extChartAt (gI n) x) ∘ γ) s) =
      e.continuousLinearMapAt ℝ (γ s) (G.e9.aou (γ s)
        (mfderiv 𝓘(ℝ) (gI n) γ s (1 : ℝ))) := by
  change e.continuousLinearMapAt ℝ (γ s) (G.e9.aou (γ s)
    (VectorField.oX (gI n) x
      (deriv ((extChartAt (gI n) x) ∘ γ) s) (γ s))) = _
  rw [VectorField.lvD (gI n)
    (by simpa only [extChartAt_source] using hx) hγ]
omit [MemTrivializationAtlas e] in
theorem vCi
    (v8 : ao8.{0} n) {x p : G.Point}
    (hx : p ∈ (extChartAt (gI n) x).source) (v w : ahC n) :
    aYW G.wC (eQT x v) p
        (VectorField.oX (gI n) x w p) =
      aYW G.wC (eQT x w) p
        (VectorField.oX (gI n) x v p) := by
  have hframe (z : ahC n) :
      Qi (gI n) (gI n).tangent ∞
        (T% (VectorField.oX (gI n) x z))
        (extChartAt (gI n) x).source := by
    simpa only [extChartAt_source] using
      VectorField.aXO (gI n) x z
  have h := vCj v8 G.wC
    G.jN (isOpen_extChartAt_source (I := gI n) x) (hframe w) (hframe v) hx
  rw [VectorField.dbP (gI n)
    (by simpa only [extChartAt_source] using hx), map_zero] at h
  exact sub_eq_zero.mp h
theorem vCk
    (v8 : ao8.{0} n) {x p : G.Point}
    (hx : p ∈ (extChartAt (gI n) x).source) (he : p ∈ e.baseSet)
    (v w : ahC n) :
    mvfderiv (gI n) (fun q => fQp e x q v) p
        (VectorField.oX (gI n) x w p) +
      e.continuousLinearMapAt ℝ p (lvE e p
        (eQT x v p) (VectorField.oX (gI n) x w p)) =
    mvfderiv (gI n) (fun q => fQp e x q w) p
        (VectorField.oX (gI n) x v p) +
      e.continuousLinearMapAt ℝ p (lvE e p
        (eQT x w p) (VectorField.oX (gI n) x v p)) := by
  have hdiff (z : ahC n) :=
    ((oZD x z).contMDiffAt
      ((isOpen_extChartAt_source (I := gI n) x).mem_nhds hx)).mdifferentiableAt
        (by simp)
  have jU (a b : ahC n) :=
    e.jFF
      ((fQl G.wC).mono
        (subset_univ e.baseSet)) he (hdiff a) (VectorField.oX (gI n) x b p)
  have h := congrArg (e.continuousLinearMapAt ℝ p)
    (vCi v8 hx v w)
  rw [jU v w, jU w v, map_add, map_add,
    e.continuousLinearMapAt_symmL he, e.continuousLinearMapAt_symmL he] at h
  exact h
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point}
theorem gzR
    (p : zH G T τ₁ τ₂ x y) {γ : ℝ → G.Point} {s : ℝ}
    (hs : s ∈ Ioo τ₁ τ₂) (h : γ =ᶠ[𝓝 s] p.curve) :
    aD5 G γ (aEb G γ) s = a0I G p s := by
  rw [d86 h]
  unfold a0I aD5
  rw [eQK p hs]
theorem jFa (p : zH G T τ₁ τ₂ x y)
    {γ : ℝ → G.Point} {a b : ℝ} (abY : ∀ t ∉ Icc a b, γ t = p.curve t)
    {s : ℝ} (hs : s ∈ Ioo τ₁ τ₂) (hsab : s ∉ Icc a b) :
    aD5 G γ (aEb G γ) s = a0I G p s := by
  apply gzR p hs
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hsab] with t ht
  exact abY t ht
theorem oYD (j5 : aaM.{u} n)
    (p : zH G T τ₁ τ₂ x y) (γ : ℝ → G.Point) {a b : ℝ}
    (ha : τ₁ < a) (hab : a < b) (hb : b < τ₂)
    (hγ : Qi (𝓘(ℝ, ℝ)) (gI n) 1 γ (Ioo τ₁ τ₂))
    (abY : ∀ t ∉ Icc a b, γ t = p.curve t) :
    Qq (aD5 G γ (aEb G γ)) volume τ₁ τ₂ := by
  have agG : Qq (aD5 G γ (aEb G γ))
      volume a b := ((oYE j5 isOpen_Ioo hγ).mono
        (fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩)).intervalIntegrable_of_Icc hab.le
  have luL := p.a7U.mono_set
    (show uIcc τ₁ a ⊆ uIcc τ₁ τ₂ by
      rw [uIcc_of_le ha.le, uIcc_of_le p.ad4.le]
      exact Icc_subset_Icc_right (hab.le.trans hb.le))
  have hleft : Qq (aD5 G γ (aEb G γ))
      volume τ₁ a := luL.congr_uIoo (by
    intro s hs
    rw [uIoo_of_le ha.le] at hs
    exact (jFa p abY
      ⟨hs.1, hs.2.trans (hab.trans hb)⟩ (fun h => (not_le_of_gt hs.2) h.1)).symm)
  have luM := p.a7U.mono_set
    (show uIcc b τ₂ ⊆ uIcc τ₁ τ₂ by
      rw [uIcc_of_le hb.le, uIcc_of_le p.ad4.le]
      exact Icc_subset_Icc_left (ha.le.trans hab.le))
  have hright : Qq (aD5 G γ (aEb G γ))
      volume b τ₂ := luM.congr_uIoo (by
    intro s hs
    rw [uIoo_of_le hb.le] at hs
    exact (jFa p abY
      ⟨(ha.trans hab).trans hs.1, hs.2⟩ (fun h => (not_le_of_gt hs.1) h.2)).symm)
  exact hleft.trans (agG.trans hright)
noncomputable def luN (j5 : aaM.{u} n)
    (p : zH G T τ₁ τ₂ x y) (γ : ℝ → G.Point) {a b : ℝ}
    (ha : τ₁ < a) (hab : a < b) (hb : b < τ₂)
    (hcont : Qh γ (Icc τ₁ τ₂))
    (hγ : Qi (𝓘(ℝ, ℝ)) (gI n) 1 γ (Ioo τ₁ τ₂))
    (lB : ∀ t ∈ Icc τ₁ τ₂, G.e9.rW (γ t) = T - t)
    (abY : ∀ t ∉ Icc a b, γ t = p.curve t) : zH G T τ₁ τ₂ x y where
  akW := p.akW
  ad4 := p.ad4
  a0H := p.a0H
  bhl := p.bhl
  curve := γ
  aTy := (abY τ₁ (fun h => (not_le_of_gt ha) h.1)).trans p.aTy
  aQy := (abY τ₂ (fun h => (not_le_of_gt hb) h.2)).trans p.aQy
  ay6 := lB
  bqM := hcont
  a2Y := hγ
  zP := aEb G γ
  a5B := by
    intro s hs
    apply iiy (T := T)
      (((hγ s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt (by simp))
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact lB t (Ioo_subset_Icc_self ht)
  a7U := oYD j5 p γ ha hab hb hγ abY
theorem vAg (j5 : aaM.{u} n)
    (p : zH G T τ₁ τ₂ x y) (γ : ℝ → G.Point) {a b : ℝ}
    (ha : τ₁ < a) (hab : a < b) (hb : b < τ₂)
    (hcont : Qh γ (Icc τ₁ τ₂))
    (hγ : Qi (𝓘(ℝ, ℝ)) (gI n) 1 γ (Ioo τ₁ τ₂))
    (lB : ∀ t ∈ Icc τ₁ τ₂, G.e9.rW (γ t) = T - t)
    (abY : ∀ t ∉ Icc a b, γ t = p.curve t) :
    ag5 G (luN j5 p γ ha hab hb hcont hγ lB abY) =
      (∫ t in τ₁..a, a0I G p t) +
        (∫ t in a..b, aD5 G γ (aEb G γ) t) +
        ∫ t in b..τ₂, a0I G p t := by
  let f := aD5 G γ (aEb G γ)
  have hint := oYD j5 p γ ha hab hb hγ abY
  have hleft : Qq f volume τ₁ a := hint.mono_set (by
    rw [uIcc_of_le ha.le, uIcc_of_le p.ad4.le]
    exact Icc_subset_Icc_right (hab.le.trans hb.le))
  have agG : Qq f volume a b := hint.mono_set (by
    rw [uIcc_of_le hab.le, uIcc_of_le p.ad4.le]
    exact Icc_subset_Icc ha.le hb.le)
  have hright : Qq f volume b τ₂ := hint.mono_set (by
    rw [uIcc_of_le hb.le, uIcc_of_le p.ad4.le]
    exact Icc_subset_Icc_left (ha.le.trans hab.le))
  have fNp : (∫ t in τ₁..a, f t) = ∫ t in τ₁..a, a0I G p t :=
    intervalIntegral.integral_congr_Ioo_of_le ha.le (fun s hs =>
      jFa p abY ⟨hs.1, hs.2.trans (hab.trans hb)⟩
        (fun h => (not_le_of_gt hs.2) h.1))
  have iiz : (∫ t in b..τ₂, f t) = ∫ t in b..τ₂, a0I G p t :=
    intervalIntegral.integral_congr_Ioo_of_le hb.le (fun s hs =>
      jFa p abY ⟨(ha.trans hab).trans hs.1, hs.2⟩
        (fun h => (not_le_of_gt hs.1) h.2))
  change (∫ t in τ₁..τ₂, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hleft.trans agG) hright,
    ← intervalIntegral.integral_add_adjacent_intervals hleft agG, fNp, iiz]
theorem vAh (j5 : aaM.{u} n)
    (p : zH G T τ₁ τ₂ x y) (hmin : ajV p)
    (γ : ℝ → G.Point) {a b : ℝ} (ha : τ₁ < a) (hab : a < b) (hb : b < τ₂)
    (hcont : Qh γ (Icc τ₁ τ₂))
    (hγ : Qi (𝓘(ℝ, ℝ)) (gI n) 1 γ (Ioo τ₁ τ₂))
    (lB : ∀ t ∈ Icc τ₁ τ₂, G.e9.rW (γ t) = T - t)
    (abY : ∀ t ∉ Icc a b, γ t = p.curve t) :
    (∫ t in a..b, a0I G p t) ≤
      ∫ t in a..b, aD5 G γ (aEb G γ) t := by
  have hleft := p.a7U.mono_set (show uIcc τ₁ a ⊆ uIcc τ₁ τ₂ by
    rw [uIcc_of_le ha.le, uIcc_of_le p.ad4.le]
    exact Icc_subset_Icc_right (hab.le.trans hb.le))
  have agG := p.a7U.mono_set (show uIcc a b ⊆ uIcc τ₁ τ₂ by
    rw [uIcc_of_le hab.le, uIcc_of_le p.ad4.le]
    exact Icc_subset_Icc ha.le hb.le)
  have hright := p.a7U.mono_set (show uIcc b τ₂ ⊆ uIcc τ₁ τ₂ by
    rw [uIcc_of_le hb.le, uIcc_of_le p.ad4.le]
    exact Icc_subset_Icc_left (ha.le.trans hab.le))
  change Qq (a0I G p) volume τ₁ a at hleft
  change Qq (a0I G p) volume a b at agG
  change Qq (a0I G p) volume b τ₂ at hright
  have hineq := hmin (luN j5 p γ ha hab hb hcont hγ lB abY)
  rw [vAg, ag5,
    ← intervalIntegral.integral_add_adjacent_intervals (hleft.trans agG) hright,
    ← intervalIntegral.integral_add_adjacent_intervals hleft agG] at hineq
  linarith
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vzN
    (j5 : aaM.{u} n) (b : G.jN.index)
    (θ : ℝ → (G.oZ.interval (G.jN.interval b)).Point)
    (x : G.jN.wA b) {J : Set ℝ} (hθ : Qh θ J) :
    Qh (cgH b θ x)
      (J ×ˢ (G.jN.wA b : Set (Qa ℝ (Fin n)))) := by
  have hc : Qh (chartAt (Qa ℝ (Fin n)) x).symm
      (G.jN.wA b : Set _) := by
    simpa only [(G.jN.wA b).dov] using
      (contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x)).continuousOn
  have hpair : Qh
      (fun z : ℝ × Qa ℝ (Fin n) =>
        (θ z.1, (chartAt (Qa ℝ (Fin n)) x).symm z.2))
      (J ×ˢ (G.jN.wA b : Set _)) :=
    (hθ.comp continuousOn_fst (fun _ hz => hz.1)).prodMk
      (hc.comp continuousOn_snd (fun _ hz => hz.2))
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hscalar : Qo (afA G.wC) := H.bdO.continuous
  exact (Real.continuous_sqrt.comp continuous_fst).continuousOn.mul
    (hscalar.comp_continuousOn
      ((G.jN.cylinder b).smooth.continuous.comp_continuousOn hpair))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {γ : ℝ → G.Point} {J : Set ℝ} {Y : ∀ s, G.Horizontal (γ s)}
theorem vDl
    (E : ahK G γ J Y) (hY : ∀ r ∈ J, Y r = 0)
    {s : ℝ} (hs : s ∈ J) (hJ : UniqueDiffWithinAt ℝ J s)
    (hγ : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n) γ J s) :
    as7 G γ J Y E s = 0 := by
  have h := oZd E E E (1 : ℝ)
    (fun r hr => by rw [hY r hr, smul_zero, add_zero]) hs hJ hγ
  rw [one_smul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
end PoincareMT.k6
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {J : Set ℝ}
private lemma evo
    {E G : Type*} [Qg E] [Qp ℝ E]
    [Qg G] [Qp ℝ G] [FiniteDimensional ℝ E]
    {f : ℝ → E →L[ℝ] G} {t : ℝ}
    (hf : ∀ v, Qn ℝ ∞ (fun s => f s v) t) :
    Qn ℝ ∞ f t := by
  let d := Module.finrank ℝ E
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℝ] G)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contDiffAt.comp t
    (contDiffAt_pi.mpr fun i => hf _)
private lemma pmw
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    ∀ {V : ℝ → Qb (𝓡 n) x} {V' : Qb (𝓡 n) x},
      Qm V V' t → ∀ w : Qb (𝓡 n) x,
      Qm (fun s => (F.connection s).e4 x (V s) w)
        ((F.connection t).agS (F.connection t).v9 x ![V t, w] +
          (F.connection t).bhf x (V t) w + (F.connection t).e4 x V' w) t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  intro V V' hV w
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  choose A hA using fun s => (hC.acO n M (F.metric s) (F.connection s)).2.1.1 x
  let L : ℝ → Qb (𝓡 n) x →L[ℝ] ℝ := fun s =>
    ((A s).toLinearMap ![0, w] 0).toContinuousLinearMap
  have hL (s : ℝ) (v : Qb (𝓡 n) x) : L s v = (F.connection s).e4 x v w := by
    have he : Function.update ![0, w] 0 v = ![v, w] := by
      ext i
      fin_cases i <;> simp
    simpa [L, he, aO.v9] using (hA s ![v, w]).symm
  have hLs : Qn ℝ ∞ L t := by
    apply evo
    intro v
    have hv := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) v
    have hw := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) w
    have h := (F.er5 ht hv hw).comp t
      (contMDiffAt_id.prodMk contMDiffAt_const)
    simpa only [Function.comp_def, id_eq, FiberBundle.extend_apply_self, hL] using h.contDiffAt
  have hLd := (hLs.differentiableAt (by simp)).hasDerivAt
  have nT := hLd.clm_apply (hasDerivAt_const t (V t))
  have he := nT.unique (by
    simpa only [hL] using
      (hC.e4_evolution n M J F t (interior_subset ht) x (V t) w).hasDerivAt
        (mem_interior_iff_mem_nhds.mp ht))
  have h := hLd.clm_apply hV
  simp only [map_zero, add_zero] at he
  simpa only [hL, he, add_comm] using h
private lemma wAA
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (v w : Qb (𝓡 n) x) :
    (F.connection t).agS (F.connection t).v9 x ![v, w] +
        (F.connection t).bhf x v w =
      (F.connection t).agS (F.connection t).v9 x ![w, v] +
        (F.connection t).bhf x w v := by
  have hs (s : ℝ) : (F.connection s).e4 x v w = (F.connection s).e4 x w v :=
    ((hC.acO n M (F.metric s) (F.connection s)).2.2.2.1 x v w v w).2.2.2
  have hv := (hC.e4_evolution n M J F t (interior_subset ht) x v w).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  have hw := (hC.e4_evolution n M J F t (interior_subset ht) x w v).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  exact hv.unique (by simpa only [hs] using hw)
private lemma wAB
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    ∀ {V : ℝ → Qb (𝓡 n) x} {V' : Qb (𝓡 n) x},
      Qm V V' t → ∀ w : Qb (𝓡 n) x,
      Qm (fun s => (F.connection s).e4 x w (V s))
        ((F.connection t).agS (F.connection t).v9 x ![w, V t] +
          (F.connection t).bhf x w (V t) + (F.connection t).e4 x w V') t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  intro V V' hV w
  have hs (s : ℝ) (v : Qb (𝓡 n) x) :
      (F.connection s).e4 x v w = (F.connection s).e4 x w v :=
    ((hC.acO n M (F.metric s) (F.connection s)).2.2.2.1 x v w v w).2.2.2
  simpa only [hs, wAA hC F ht x (V t) w] using
    pmw hC F ht x hV w
lemma wAC
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (u v w : Qb (𝓡 n) x) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    let S : r6 n M 2 := fun y z =>
      (F.connection t).agS (F.connection t).v9 y z +
        (F.connection t).bhf y (z 0) (z 1)
    let A := fun z : Qb (𝓡 n) x => deriv (fun s =>
      (F.connection s).connection (FiberBundle.extend (Qa ℝ (Fin n)) z) x) t
    Qm (fun s =>
      (F.connection s).j7 (F.connection s).v9 x ![u, v, w])
      ((F.connection t).j7 S x ![u, v, w] -
        (F.connection t).e4 x (A v u) w - (F.connection t).e4 x v (A w u)) t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let X := fun z : Qb (𝓡 n) x =>
    FiberBundle.extend (Qa ℝ (Fin n)) z
  have hX (z : Qb (𝓡 n) x) :=
    FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) z
  have hconn (z : Qb (𝓡 n) x) :=
    ((F.dA6 ht (hX z)).differentiableAt (by simp)).hasDerivAt
  have eaO (z : Qb (𝓡 n) x) := (hconn z).clm_apply (hasDerivAt_const t u)
  simp only [map_zero, add_zero] at eaO
  have hl := pmw hC F ht x (eaO v) w
  have hr := wAB hC F ht x (eaO w) v
  have z8 := PoincareMT.bY.uRB hC F ht (hX v) (hX w) u
  have h := z8.sub (hl.add hr)
  have heval (y : M) :
      (fun i : Fin 2 => FiberBundle.extend (Qa ℝ (Fin n)) (![v, w] i) y) =
        ![X v y, X w y] := by
    ext i
    fin_cases i <;> rfl
  have jMU (a b c : Qb (𝓡 n) x) :
      Function.update ![a, b] 0 c = ![c, b] := by
    ext i
    fin_cases i <;> simp
  have lJy (a b c : Qb (𝓡 n) x) :
      Function.update ![a, b] 1 c = ![a, c] := by
    ext i
    fin_cases i <;> simp
  convert h using 1 <;> try rfl
  · funext s
    simp [aO.j7, aO.v9,
      Fin.sum_univ_two]
  · simp [aO.j7, Fin.sum_univ_two, heval, jMU, lJy, X]
    ring
private lemma pmx
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (u v w : Qb (𝓡 n) x) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    D.e4 x v ((deriv (fun s => (F.connection s).connection
      (FiberBundle.extend (Qa ℝ (Fin n)) w) x) t) u) =
      ∑ i, D.e4 x v (b i) *
        (-D.j7 D.v9 x ![u, w, b i] -
          D.j7 D.v9 x ![w, u, b i] +
          D.j7 D.v9 x ![b i, u, w]) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  let z := (deriv (fun s => (F.connection s).connection
    (FiberBundle.extend (Qa ℝ (Fin n)) w) x) t) u
  have hD := hC.acO n M (F.metric t) D
  obtain ⟨A, hA⟩ := hD.2.1.1 x
  let L := c8T A v
  have hL (a : Qb (𝓡 n) x) : L a = D.e4 x v a := (hA ![v, a]).symm
  have hz := congrArg L (b.sum_repr' z)
  simp only [map_sum, map_smul, smul_eq_mul] at hz
  simp only [hL] at hz
  dsimp only
  rw [← hz]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]
  change (F.metric t).inner x z (b i) * D.e4 x v (b i) = _
  dsimp only [z]
  rw [F.pgE ht hD]
  ring
lemma wAD
    (D : aO g) (hD : D.adt)
    (x : M) (u v w : Qb (𝓡 n) x) :
    D.agS (fun y z => akR D y (z 0) (z 1) (z 2)) x ![u, v, w] =
      D.agS (D.j7 D.v9) x ![u, v, w] -
        D.agS (D.j7 D.v9) x ![v, u, w] := by
  let A := D.j7 D.v9
  let B := D.j7 A
  have hA := hD.2.2.1 2 D.v9 hD.2.1
  have hB := hD.2.2.1 3 A hA
  have fO : D.j7
      (fun y z => akR D y (z 0) (z 1) (z 2)) =
      fun y z => B y z - B y (z ∘ Equiv.swap 1 2) := by
    funext y z
    have hz : ![z 0, z 1, z 2, z 3] = z := by
      ext i
      fin_cases i <;> rfl
    have hswap : ![z 0, z 2, z 1, z 3] = z ∘ Equiv.swap 1 2 := by
      ext i
      fin_cases i <;> simp [Equiv.swap_apply_def]
    simpa only [hz, hswap] using
      jMQ D hD y (z 0) (z 1) (z 2) (z 3)
  have kJ (a b : Qb (𝓡 n) x) :
      D.j7 (D.j7
        (fun y z => akR D y (z 0) (z 1) (z 2))) x ![a, b, u, v, w] =
      D.j7 B x ![a, b, u, v, w] -
        D.j7 B x ![a, b, v, u, w] := by
    rw [fO, D.cYN hB (hB.perm (Equiv.swap 1 2))]
    dsimp only
    rw [D.bpY B (Equiv.swap 1 2) x ![a, b, u, v, w]]
    congr 2
    ext i
    fin_cases i <;> simp [Equiv.swap_apply_def] <;> rfl
  simp only [aO.agS, aO.aaC,
    Matrix.Fin.cons_vecCons]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => kJ _ _)
private lemma wAE
    (D : aO g) (hD : D.adt)
    (x : M) (u v w : Qb (𝓡 n) x) :
    let b := g.orthonormalBasis x
    let S : r6 n M 2 := fun y z =>
      D.agS D.v9 y z + D.bhf y (z 0) (z 1)
    D.j7 S x ![u, v, w] -
      (∑ i, D.e4 x w (b i) *
        (-D.j7 D.v9 x ![u, v, b i] -
          D.j7 D.v9 x ![v, u, b i] +
          D.j7 D.v9 x ![b i, u, v])) -
      (∑ i, D.e4 x v (b i) *
        (-D.j7 D.v9 x ![u, w, b i] -
          D.j7 D.v9 x ![w, u, b i] +
          D.j7 D.v9 x ![b i, u, w])) =
      D.agS (D.j7 D.v9) x ![u, v, w] +
        gEb D x u v w -
        ∑ i, (D.e4 x u (b i) * D.j7 D.v9 x ![b i, v, w] +
          D.e4 x v (b i) * D.j7 D.v9 x ![u, b i, w] +
          D.e4 x w (b i) * D.j7 D.v9 x ![u, v, b i]) := by
  have hL : vX (D.agS D.v9) :=
    (hD.2.2.1 _ _ (hD.2.2.1 _ _ hD.2.1)).ak7
  dsimp only
  rw [D.crw hL (D.wAo hD)]
  dsimp only
  rw [D.wAp hD]
  have hc := D.tzP hD hD.2.1 x u v w
  dsimp only at hc
  have heval (p q : Qb (𝓡 n) x) :
      D.v9 x ![p, q] = D.e4 x p q := rfl
  simp_rw [heval] at hc
  have hr (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      D.e4 x (g.orthonormalBasis x i) w = D.e4 x w (g.orthonormalBasis x i) :=
    (hD.2.2.2.1 x (g.orthonormalBasis x i) w u v).2.2.2
  have hs (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      D.j7 D.v9 x ![u, w, g.orthonormalBasis x i] =
        D.j7 D.v9 x ![u, g.orthonormalBasis x i, w] :=
    D.cPG hD x u w (g.orthonormalBasis x i)
  simp_rw [hr, hs] at hc ⊢
  have hmul (z : Fin 3 → Qb (𝓡 n) x) (r : ℝ) :
      D.j7 D.v9 x z * r =
        r * D.j7 D.v9 x z := mul_comm _ _
  simp only [gEb, mul_add, mul_sub, sub_mul, mul_neg,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hc ⊢
  simp_rw [hmul] at hc ⊢
  linear_combination hc
lemma pmy
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (u v w : Qb (𝓡 n) x) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    Qm (fun s => (F.connection s).j7
      (F.connection s).v9 x ![u, v, w])
      (D.agS (D.j7 D.v9) x ![u, v, w] +
        gEb D x u v w -
        ∑ i, (D.e4 x u (b i) * D.j7 D.v9 x ![b i, v, w] +
          D.e4 x v (b i) * D.j7 D.v9 x ![u, b i, w] +
          D.e4 x w (b i) * D.j7 D.v9 x ![u, v, b i])) t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let D := F.connection t
  let A := fun z : Qb (𝓡 n) x => deriv (fun s =>
    (F.connection s).connection (FiberBundle.extend (Qa ℝ (Fin n)) z) x) t
  have hD := hC.acO n M (F.metric t) D
  have h := wAC hC F ht x u v w
  have hs : D.e4 x (A v u) w = D.e4 x w (A v u) :=
    (hD.2.2.2.1 x (A v u) w u v).2.2.2
  dsimp only at h ⊢
  rw [hs, pmx hC F ht x u w v,
    pmx hC F ht x u v w] at h
  exact h.congr_deriv (wAE D hD x u v w)
theorem gD6
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {J : Set ℝ} (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (u v w : Qb (𝓡 n) x) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    Qm (fun s => akR (F.connection s) x u v w)
      (D.agS (fun y z => akR D y (z 0) (z 1) (z 2)) x ![u, v, w] +
        2 * (∑ d, ∑ e, D.jW x u (b d) v (b e) *
          akR D x (b d) (b e) w) +
        2 * (∑ d, ∑ e, D.jW x u (b d) w (b e) *
          akR D x (b d) v (b e)) +
        2 * (∑ d, ∑ e, D.jW x v (b d) w (b e) *
          akR D x u (b d) (b e)) -
        2 * (∑ d, ∑ e, D.e4 x (b d) (b e) *
          D.j7 D.wX x ![b d, u, v, w, b e]) -
        ∑ i, (D.e4 x u (b i) * akR D x (b i) v w +
          D.e4 x v (b i) * akR D x u (b i) w +
          D.e4 x w (b i) * akR D x u v (b i))) t := by
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  have hD := hC.acO n M (F.metric t) D
  have h := (pmy hC F ht x u v w).sub
    (pmy hC F ht x v u w)
  have hpre := wAl D hD x u v w
  have c9l :
      (∑ i, (D.e4 x u (b i) * D.j7 D.v9 x ![b i, v, w] +
        D.e4 x v (b i) * D.j7 D.v9 x ![u, b i, w] +
        D.e4 x w (b i) * D.j7 D.v9 x ![u, v, b i])) -
      (∑ i, (D.e4 x v (b i) * D.j7 D.v9 x ![b i, u, w] +
        D.e4 x u (b i) * D.j7 D.v9 x ![v, b i, w] +
        D.e4 x w (b i) * D.j7 D.v9 x ![v, u, b i])) =
      ∑ i, (D.e4 x u (b i) * akR D x (b i) v w +
        D.e4 x v (b i) * akR D x u (b i) w +
        D.e4 x w (b i) * akR D x u v (b i)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [akR]
    ring
  dsimp only at h ⊢
  convert h using 1 <;> try rfl
  rw [wAD D hD]
  simp only [Finset.sum_add_distrib] at hpre
  dsimp only [D, b] at hpre c9l
  linear_combination -hpre + c9l
theorem wAF
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (u v w : Qb (𝓡 n) x) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    deriv (fun s => akR (F.connection s) x u v w) t +
        (∑ i, (D.e4 x u (b i) * akR D x (b i) v w +
          D.e4 x v (b i) * akR D x u (b i) w +
          D.e4 x w (b i) * akR D x u v (b i))) -
        D.agS (fun y z => akR D y (z 0) (z 1) (z 2)) x ![u, v, w] =
      2 * (∑ d, ∑ e, D.jW x u (b d) v (b e) * akR D x (b d) (b e) w) +
      2 * (∑ d, ∑ e, D.jW x u (b d) w (b e) * akR D x (b d) v (b e)) +
      2 * (∑ d, ∑ e, D.jW x v (b d) w (b e) * akR D x u (b d) (b e)) -
      2 * (∑ d, ∑ e, D.e4 x (b d) (b e) *
        D.j7 D.wX x ![b d, u, v, w, b e]) := by
  have h := (gD6 hC F ht x u v w).deriv
  dsimp only at h ⊢
  linarith only [h]
lemma pmz
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) :
    F.aIL (fun s y z => akR (F.connection s) y (z 0) (z 1) (z 2)) t =
      fkT (F.connection t) := by
  funext x z
  have hz : z = ![z 0, z 1, z 2] := by ext i; fin_cases i <;> rfl
  rw [hz]
  have h := wAF hC F ht x (z 0) (z 1) (z 2)
  dsimp only at h
  unfold bY.aIL
  simp only [aO.aWq, Fin.sum_univ_three,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  simp only [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
    fkT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  simp only [Finset.sum_add_distrib] at h
  exact h
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma pmm
    (D : aO g) (hD : D.adt)
    (x : M) (p a b c : Qb (𝓡 n) x) :
    D.j7 (fun y z => akR D y (z 0) (z 1) (z 2)) x ![p, a, b, c] =
      -D.j7 (fun y z => akR D y (z 0) (z 1) (z 2)) x ![p, b, a, c] := by
  rw [jMQ D hD, jMQ D hD]
  ring
lemma wz2
    (D : aO g) (hD : D.adt)
    (x : M) (a b : Qb (𝓡 n) x) :
    let e := g.orthonormalBasis x
    2 * (∑ i, ∑ j, akR D x a (e j) (e i) * akR D x (e i) (e j) b) +
      2 * (∑ i, ∑ j, akR D x b (e j) (e i) * akR D x (e i) a (e j)) =
      (∑ i, ∑ j, akR D x (e i) (e j) a * akR D x (e i) (e j) b) -
        2 * (∑ i, ∑ j, akR D x a (e i) (e j) * akR D x b (e j) (e i)) := by
  let e := g.orthonormalBasis x
  have hswap : (∑ i, ∑ j, akR D x a (e j) (e i) * akR D x (e i) (e j) b) =
      -(∑ i, ∑ j, akR D x a (e i) (e j) * akR D x (e i) (e j) b) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [fkO D x (e j) (e i) b]
    ring
  have bFz (i j) : akR D x (e i) (e j) a =
      akR D x a (e j) (e i) - akR D x a (e i) (e j) := by
    have h := wyo D hD x a (e j) (e i)
    rw [fkO D x (e j) (e i) a, fkO D x (e i) a (e j)] at h
    linarith only [h]
  have hB : (∑ i, ∑ j, akR D x b (e j) (e i) * akR D x (e i) a (e j)) =
      -(∑ i, ∑ j, akR D x a (e i) (e j) * akR D x b (e j) (e i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [fkO D x (e i) a (e j)]
    ring
  change 2 * (∑ i, ∑ j, akR D x a (e j) (e i) * akR D x (e i) (e j) b) + _ = _
  rw [hB]
  dsimp only [e] at bFz hswap ⊢
  simp_rw [bFz, sub_mul]
  simp only [Finset.sum_sub_distrib]
  linarith only [hswap]
lemma wz3
    (D : aO g) (hD : D.adt)
    (x : M) (a b : Qb (𝓡 n) x) :
    let e := g.orthonormalBasis x
    (∑ k, ∑ i, ∑ j, D.j7 D.wX x ![e k, a, e i, b, e j] *
      akR D x (e k) (e i) (e j)) -
    (∑ k, ∑ i, ∑ j, D.j7 D.v9 x ![e k, e i, e j] *
      D.j7 D.wX x ![e i, e k, a, b, e j]) =
    ∑ k, ∑ i, ∑ j, D.j7 D.wX x ![e k, a, e i, b, e j] *
      D.j7 D.v9 x ![e k, e i, e j] := by
  let e := g.orthonormalBasis x
  have hswap : (∑ k, ∑ i, ∑ j, D.j7 D.v9 x ![e k, e i, e j] *
      D.j7 D.wX x ![e i, e k, a, b, e j]) =
      -(∑ k, ∑ i, ∑ j, D.j7 D.wX x ![e k, a, e i, b, e j] *
        D.j7 D.v9 x ![e i, e k, e j]) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [D.dMu hD x (e k) (e i) a b (e j)]
    ring
  change (∑ k, ∑ i, ∑ j, D.j7 D.wX x ![e k, a, e i, b, e j] *
    akR D x (e k) (e i) (e j)) - _ = _
  rw [hswap]
  simp only [akR, mul_sub, Finset.sum_sub_distrib]
  ring
lemma pmn
    (D : aO g) (hD : D.adt)
    (x : M) (a : Qb (𝓡 n) x)
    (Z : Qb (𝓡 n) x → Qb (𝓡 n) x → Qb (𝓡 n) x → ℝ) :
    let e := g.orthonormalBasis x
    (∑ k, ∑ i, ∑ j, D.jW x (e k) (e i) a (e j) * Z (e k) (e i) (e j)) +
      (∑ k, ∑ i, ∑ j, D.jW x (e k) (e i) a (e j) * Z (e i) (e k) (e j)) = 0 := by
  let e := g.orthonormalBasis x
  have hswap : (∑ k, ∑ i, ∑ j, D.jW x (e k) (e i) a (e j) * Z (e i) (e k) (e j)) =
      -(∑ k, ∑ i, ∑ j, D.jW x (e k) (e i) a (e j) * Z (e k) (e i) (e j)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [(hD.2.2.2.1 x (e i) (e k) a (e j)).2.1,
      (hD.2.2.2.1 x a (e j) (e i) (e k)).1,
      (hD.2.2.2.1 x a (e j) (e k) (e i)).2.1]
    ring
  dsimp only [e] at hswap
  dsimp only
  rw [hswap]
  ring
lemma pmo
    (D : aO g) (hD : D.adt)
    (x : M) (a : Qb (𝓡 n) x)
    (Z : Qb (𝓡 n) x → Qb (𝓡 n) x → ℝ) :
    let e := g.orthonormalBasis x
    (∑ k, ∑ i, ∑ j, D.j7 D.wX x
      ![e k, e k, e i, a, e j] * Z (e i) (e j)) =
      ∑ i, ∑ j, akR D x a (e j) (e i) * Z (e i) (e j) := by
  dsimp only
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, lJw D hD]
lemma wz4
    (D : aO g) (hD : D.adt)
    (x : M) (a b : Qb (𝓡 n) x) :
    let e := g.orthonormalBasis x
    let P : r6 n M 3 := fun y z => akR D y (z 0) (z 1) (z 2)
    (∑ k, ∑ i, ∑ j, D.e4 x (e i) (e j) * D.j7
      (D.j7 D.wX) x ![e k, e i, e k, a, b, e j]) =
      -(∑ i, ∑ j, D.e4 x (e i) (e j) * D.j7 P x ![e i, e j, b, a]) -
      (∑ i, ∑ j, ∑ k, D.e4 x (e i) (e j) * D.e4 x (e i) (e k) *
        D.jW x a (e k) b (e j)) +
      (∑ i, ∑ j, D.e4 x (e i) (e j) *
        (D.aua x (e i) a (e j) b - D.aua x (e i) a b (e j) +
          D.aua x (e i) (e j) a b - D.aua x (e i) b a (e j))) := by
  let e := g.orthonormalBasis x
  have hterm (i j) : (∑ k, D.e4 x (e i) (e j) * D.j7
      (D.j7 D.wX) x ![e k, e i, e k, a, b, e j]) =
      -(D.e4 x (e i) (e j) * D.j7
        (fun y z => akR D y (z 0) (z 1) (z 2)) x ![e i, e j, b, a]) -
      (∑ k, D.e4 x (e i) (e j) * D.e4 x (e i) (e k) * D.jW x a (e k) b (e j)) +
      D.e4 x (e i) (e j) * (D.aua x (e i) a (e j) b - D.aua x (e i) a b (e j) +
        D.aua x (e i) (e j) a b - D.aua x (e i) b a (e j)) := by
    rw [← Finset.mul_sum, wz5 D hD]
    rw [pmm D hD x (e i) b (e j) a]
    have kq (k) : D.jW x (e k) a b (e j) = -D.jW x a (e k) b (e j) := by
      rw [(hD.2.2.2.1 x (e k) a b (e j)).2.1,
        (hD.2.2.2.1 x b (e j) (e k) a).1,
        (hD.2.2.2.1 x b (e j) a (e k)).2.1]
    dsimp only [e] at kq ⊢
    simp_rw [kq, mul_neg]
    simp only [Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  dsimp only
  rw [Finset.sum_comm]
  have horder (i) : (∑ k, ∑ j, D.e4 x (e i) (e j) * D.j7
      (D.j7 D.wX) x ![e k, e i, e k, a, b, e j]) =
      ∑ j, ∑ k, D.e4 x (e i) (e j) * D.j7
      (D.j7 D.wX) x ![e k, e i, e k, a, b, e j] := Finset.sum_comm
  dsimp only [e] at horder hterm
  simp_rw [horder, hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem wrz
    (D : aO g) (hD : D.adt)
    (V : (x : M) → Qb (𝓡 n) x)
    (bhe : Qv (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V)) (c : ℝ)
    (hV : ∀ x, ∀ v : Qb (𝓡 n) x, D.connection V x v = c • v)
    (x : M) (u a b w : Qb (𝓡 n) x) :
    D.j7 D.wX x ![u, a, b, w, V x] =
      -D.jW x a b w (c • u) := by
  let X := fun z : Qb (𝓡 n) x =>
    FiberBundle.extend (Qa ℝ (Fin n)) z
  have hs (z : Qb (𝓡 n) x) :
      Qr (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (X z)) x :=
    FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) z
  have hv := bhe.mdifferentiable (by simp) x
  have h := D.ceT hD.1 ![X a, X b, X w, V] x
    (by intro i; fin_cases i <;> first | exact hs _ | exact hv) u
  have heval (y : M) : (fun i : Fin 4 => (![X a, X b, X w, V] i) y) =
      ![X a y, X b y, X w y, V y] := by
    ext i
    fin_cases i <;> rfl
  simp only [heval] at h
  have hzero (y : M) (a b w : Qb (𝓡 n) y) :=
    D.ll6 hD V bhe c hV y a b w
  simpa [X, wX, Fin.sum_univ_succ, hzero, hV, mvfderiv_const] using h
theorem lH2
    (D : aO g) (hD : D.adt)
    (V : (x : M) → Qb (𝓡 n) x)
    (bhe : Qv (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V)) (c : ℝ)
    (hV : ∀ x, ∀ v : Qb (𝓡 n) x, D.connection V x v = c • v)
    (x : M) (u a b w : Qb (𝓡 n) x) :
    D.j7 D.wX x ![u, V x, a, b, w] =
      -D.jW x (c • u) a b w := by
  rw [D.em6 hD,
    D.eHH hD,
    D.wrz hD V bhe c hV,
    neg_neg, (hD.2.2.2.1 x b w a (c • u)).2.1,
    D.awa]
theorem wrA
    (D : aO g) (hD : D.adt)
    (V : (x : M) → Qb (𝓡 n) x)
    (bhe : Qv (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V)) (c : ℝ)
    (hV : ∀ x, ∀ v : Qb (𝓡 n) x, D.connection V x v = c • v)
    (x : M) (u a b w : Qb (𝓡 n) x) :
    D.j7 D.wX x ![u, a, b, V x, w] =
      -D.jW x a b (c • u) w := by
  rw [D.em6 hD,
    D.lH2 hD V bhe c hV,
    (hD.2.2.2.1 x (c • u) w a b).2.1]
theorem wrB
    (D : aO g) (hD : D.adt)
    (V : (x : M) → Qb (𝓡 n) x)
    (bhe : Qv (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V)) (c : ℝ)
    (hV : ∀ x, ∀ v : Qb (𝓡 n) x, D.connection V x v = c • v)
    (x : M) (u a b : Qb (𝓡 n) x) :
    D.j7 D.wX x ![u, V x, a, V x, b] = 0 := by
  rw [D.lH2 hD V bhe c hV,
    (hD.2.2.2.1 x (c • u) a (V x) b).1,
    D.ll6 hD V bhe c hV]
  simp
theorem wrC
    (D : aO g) (hD : D.adt)
    (V : (x : M) → Qb (𝓡 n) x)
    (bhe : Qv (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V)) (c : ℝ)
    (hV : ∀ x, ∀ v : Qb (𝓡 n) x, D.connection V x v = c • v)
    (x : M) (u w : Qb (𝓡 n) x) :
    D.j7 (D.j7 D.wX)
      x ![u, u, V x, w, V x, w] = 2 * c ^ 2 * D.jW x u w u w := by
  let X := fun z : Qb (𝓡 n) x =>
    FiberBundle.extend (Qa ℝ (Fin n)) z
  have hs (z : Qb (𝓡 n) x) :
      Qr (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (X z)) x :=
    FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) z
  have hv := bhe.mdifferentiable (by simp) x
  have h := D.ceT (hD.2.2.1 4 _ hD.1)
    ![X u, V, X w, V, X w] x
    (by intro i; fin_cases i <;> first | exact hs _ | exact hv) u
  have heval (y : M) : (fun i : Fin 5 => (![X u, V, X w, V, X w] i) y) =
      ![X u y, V y, X w y, V y, X w y] := by
    ext i
    fin_cases i <;> rfl
  simp only [heval] at h
  have hzero (y : M) (u a b : Qb (𝓡 n) y) :=
    D.wrB
      hD V bhe c hV y u a b
  simp only [Matrix.vecCons, X, FiberBundle.extend_apply_self,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
    ← Fin.cons_update, hV] at h
  simp only [← Matrix.vecCons.eq_def] at h
  simp only [hzero, mvfderiv_const, zero_apply, Finset.univ_eq_empty, Finset.sum_empty,
    D.lH2 hD V bhe c hV,
    D.wrA hD V bhe c hV,
    D.bnX, D.bN8] at h
  rw [h]
  ring
theorem wry
    (D : aO g) (hD : D.adt)
    (V : (x : M) → Qb (𝓡 n) x)
    (bhe : Qv (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V)) (c : ℝ)
    (hV : ∀ x, ∀ v : Qb (𝓡 n) x, D.connection V x v = c • v)
    (x : M) (w : Qb (𝓡 n) x) :
    D.agS D.wX x ![V x, w, V x, w] =
      2 * c ^ 2 * D.e4 x w w := by
  simp only [agS, aaC, Matrix.Fin.cons_vecCons,
    D.wrC hD V bhe c hV,
    D.d2K x _ w, e4, Finset.mul_sum]
end PoincareMT.aO
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
theorem pi8
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (x : M) (v w : Qb (𝓡 n) x)
    (hzero : (F.connection 0).jW x v w v w = 0) :
    (F.connection 0).agS (F.connection 0).wX x ![v, w, v, w] +
      (F.connection 0).aMV x v w v w ≤ 0 := by
  have hmin : IsMinOn (fun t => (F.connection t).jW x v w v w) (Iic 0) 0 := by
    intro t ht
    change (F.connection 0).jW x v w v w ≤ _
    rw [hzero]
    exact (F.connection t).aLF
      x (yZ t ht x) v w
  have hcone : (-1 : ℝ) ∈ posTangentConeAt (Iic (0 : ℝ)) 0 := by
    simpa using sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Iic (0 : ℝ)).segment_subset (by simp : (0 : ℝ) ∈ Iic (0 : ℝ))
        (by norm_num : (-1 : ℝ) ∈ Iic (0 : ℝ)))
  have h := hmin.localize.hasFDerivWithinAt_nonneg
    (hC.bSP n M (Iic 0) F 0 self_mem_Iic x v w v w).hasFDerivWithinAt hcone
  change 0 ≤ (-1 : ℝ) * (_ + _) at h
  linarith
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qu M] [Qw M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [Qu M] [Qw M] in
private lemma jLP (g : RiemannianMetric n M) (p : M) (r : ℝ) :
    IsOpen (g.ball p r) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have heq : g.ball p r = Metric.eball p (ENNReal.ofReal r) := by
    ext x
    change g.edist p x < ENNReal.ofReal r ↔ edist x p < ENNReal.ofReal r
    rw [edist_comm]
    rfl
  rw [heq]
  exact Metric.isOpen_eball
private lemma wnY (g : RiemannianMetric n M)
    (hc : mC g) (p : M) (r : ℝ) :
    g.e6 (g.ball p r) ≠ ⊤ := by
  have hs : g.ball p r ⊆ {q | g.edist p q ≤ ENNReal.ofReal r} := by
    intro q hq
    exact (show g.edist p q < ENNReal.ofReal r from hq).le
  exact (lt_of_le_of_lt (measure_mono hs)
    (g.cy3
      (g.aEl hc p r))).ne
theorem bY.wnZ
    {J : Set ℝ} (F : bY n M J) {a b P : ℝ} (hab : a ≤ b)
    (hJ : Icc a b ⊆ interior J)
    (hD : ∀ t ∈ Icc a b, (F.connection t).adt)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (m5 : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    (p : M) (r : ℝ)
    (hP : ∀ t ∈ Ioo a b,
      (∫ y in (F.metric t).ball p r, (F.connection t).aF y
        ∂(F.metric t).e6) ≤ P) :
    ((F.metric a).e6 ((F.metric a).ball p r)).toReal - P * (b - a) ≤
      ((F.metric b).e6 ((F.metric b).ball p r)).toReal := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hball (t : ℝ) (ht : t ∈ Icc a b) :
      (F.metric a).ball p r ⊆ (F.metric t).ball p r :=
    F.c2c hJ p r ha ht ht.1
      (fun s hs x _ v => m5 s hs x v)
  have hR (t : ℝ) (ht : t ∈ Icc a b) (x : M) :
      0 ≤ (F.connection t).aF x :=
    Finset.sum_nonneg (fun i _ => m5 t ht x _)
  have nT := F.wnz hab hJ hD
    (jLP (F.metric a) p r).measurableSet
    ((F.metric a).aEl (hcomplete a ha) p r)
    (fun q hx => (show (F.metric a).edist p q < ENNReal.ofReal r from hx).le)
    (P := P) (by
      intro t ht
      have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
      have hi : IntegrableOn (F.connection t).aF
          ((F.metric t).ball p r) (F.metric t).e6 :=
        ((hD t ht').atH.continuous.continuousOn.integrableOn_compact
        ((F.metric t).aEl (hcomplete t ht') p r)).mono_set
          (show (F.metric t).ball p r ⊆
            {q | (F.metric t).edist p q ≤ ENNReal.ofReal r} from
              fun q hx => (show (F.metric t).edist p q < ENNReal.ofReal r from hx).le)
      exact (setIntegral_mono_set hi (Eventually.of_forall (hR t ht'))
        (hball t ht').eventuallyLE).trans (hP t ht))
  exact nT.trans (ENNReal.toReal_mono
    (wnY (F.metric b) (hcomplete b hb) p r)
    (measure_mono (hball b hb)))
theorem bY.wnD
    {J : Set ℝ} (F : bY n M J) {a b P : ℝ} (hab : a ≤ b)
    (hJ : Icc a b ⊆ interior J)
    (hD : ∀ t ∈ Icc a b, (F.connection t).adt)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (yZ : ∀ t ∈ Icc a b, ∀ x : M,
      (F.connection t).aaO x)
    (p : M) (r : ℝ)
    (hP : ∀ t ∈ Ioo a b,
      (∫ y in (F.metric t).ball p r, (F.connection t).aF y
        ∂(F.metric t).e6) ≤ P) :
    ((F.metric a).e6 ((F.metric a).ball p r)).toReal - P * (b - a) ≤
      ((F.metric b).e6 ((F.metric b).ball p r)).toReal :=
  F.wnZ hab hJ hD hcomplete
    (fun t ht x v => ((F.connection t).aH9
      (hD t ht) x (yZ t ht x) v).1) p r hP
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem piq
    (F : bY n M J) {γ : ℝ → M} {I : Set ℝ}
    (hI : IsOpen I) (hγ : Qi 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I)
    {t : ℝ} (an1 : -t ∈ interior J) (ht : t ∈ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc t (t + δ),
      ((F.metric (-s)).edist (γ t) (γ s)).toReal ≤
        ((F.metric (-t)).cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) + ε) *
          (s - t) := by
  have hcont := F.woq hI hγ an1 ht
  obtain ⟨d, hd, lZ⟩ := Metric.continuousAt_iff.mp hcont ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI t ht
  refine ⟨min d r / 2, by positivity, ?_⟩
  intro s hs
  have hs0 : 0 ≤ s - t := sub_nonneg.mpr hs.1
  have hsd : s - t < d := by linarith [min_le_left d r, hs.2]
  have hsr : s - t < r := by linarith [min_le_right d r, hs.2]
  have hsub : Icc t s ⊆ I := by
    intro u hu
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
    linarith [hu.2]
  have hbound (u : ℝ) (hu : u ∈ Icc t s) :
      (F.metric (-s)).cV (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1) ≤
        (F.metric (-t)).cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) + ε := by
    have hdu : dist (-s, u) (-t, t) < d := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · simpa only [dist_neg_neg, Real.dist_eq, abs_of_nonneg hs0] using hsd
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        linarith [hu.2]
    have h := lZ hdu
    rw [Real.dist_eq] at h
    exact le_of_lt (by linarith [(abs_lt.mp h).2])
  apply ((F.metric (-s)).toReal_edist_le_integral_speed hs.1 hI hsub hγ).trans
  calc
    _ ≤ ∫ _u in t..s,
        (F.metric (-t)).cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) + ε :=
      intervalIntegral.integral_mono_on hs.1
        (((F.metric (-s)).enz hI hγ).mono hsub
          |>.intervalIntegrable_of_Icc hs.1) intervalIntegrable_const hbound
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
namespace RiemannianMetric
private theorem jg0
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (x : M) :
    ∃ (g' : RiemannianMetric n (Qa ℝ (Fin n)))
      (_D : aO g'),
      ∀ᶠ y in 𝓝 (extChartAt (𝓡 n) x x),
        g'.jd y =
          g.c7 (extChartAt (𝓡 n) x).symm y := by
  let c := extChartAt (𝓡 n) x
  have hc (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      Qs (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hi (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  obtain ⟨g', D, V, hVo, hpV, _, heq⟩ :=
    aIZ (isOpen_extChartAt_target x) (mem_extChartAt_target x)
      (g.c7 c.symm)
      (fun y hy => (g.aii (hc y hy)).contDiffWithinAt)
      (fun y _ v w => g.symm (c.symm y) _ _)
      (fun y hy v hv => by
        apply g.pos (c.symm y)
        intro hzero
        apply hv
        apply (hi y hy).injective
        rw [map_zero]
        convert! hzero using 1)
  exact ⟨g', D, Filter.mem_of_superset (hVo.mem_nhds hpV) heq⟩
end RiemannianMetric
namespace aO
theorem jBf
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric n M} {g : RiemannianMetric n M}
    (aiq : ∀ i, aO (aa1 i)) (D : aO g)
    (x : M) (u v : Qb (𝓡 n) x)
    (h : ∀ r : ℕ, r ≤ 2 → ∀ a b : Fin n,
      Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (aa1 i).c7 (extChartAt (𝓡 n) x).symm y
          (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b)) (extChartAt (𝓡 n) x x)) l
        (𝓝 (iteratedFDeriv ℝ r
          (fun y => g.c7 (extChartAt (𝓡 n) x).symm y
            (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ b)) (extChartAt (𝓡 n) x x)))) :
    Tendsto (fun i => (aiq i).e4 x u v) l (𝓝 (D.e4 x u v)) := by
  classical
  let c := extChartAt (𝓡 n) x
  let p := c x
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  choose G DG hG using fun i => (aa1 i).jg0 x
  obtain ⟨H, DH, hH⟩ := g.jg0 x
  have nQ (g' : RiemannianMetric n (Qa ℝ (Fin n)))
      (g'' : RiemannianMetric n M)
      (heq : ∀ᶠ y in 𝓝 p, g'.jd y =
        g''.c7 c.symm y)
      (r : ℕ) (a d : Fin n) :
      iteratedFDeriv ℝ r (fun y => g'.inner y (b a) (b d)) p =
        iteratedFDeriv ℝ r
          (fun y => g''.c7 c.symm y (b a) (b d)) p := by
    have heq' : (fun y => g'.inner y (b a) (b d)) =ᶠ[𝓝 p]
        (fun y => g''.c7 c.symm y (b a) (b d)) := by
      filter_upwards [heq] with y hy
      exact congrArg (fun B => B (b a) (b d)) hy
    exact (heq'.iteratedFDeriv ℝ r).self_of_nhds
  have hc : Qs (𝓡 n) (𝓡 n) ∞ c.symm p :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt
        (extChartAt_target_mem_nhds' (mem_extChartAt_target x))
  have hi : ∀ᶠ y in 𝓝 p, (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)]
      with y hy
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  obtain ⟨e, he⟩ := hi.self_of_nhds
  have hp : c.symm p = x := (extChartAt (𝓡 n) x).left_inv (mem_extChartAt_source x)
  have asQ (g' : RiemannianMetric n (Qa ℝ (Fin n)))
      (g'' : RiemannianMetric n M) (D' : aO g') (D'' : aO g'')
      (heq : ∀ᶠ y in 𝓝 p, g'.jd y =
        g''.c7 c.symm y) :
      D'.e4 p (e.symm u) (e.symm v) = D''.e4 x u v := by
    have hm : ∀ᶠ y in 𝓝 p, ∀ w z : Qa ℝ (Fin n),
        g'.inner y w z = g''.inner (c.symm y)
          (mfderiv (𝓡 n) (𝓡 n) c.symm y w)
          (mfderiv (𝓡 n) (𝓡 n) c.symm y z) := by
      filter_upwards [heq] with y hy w z
      exact congrArg (fun B => B w z) hy
    have hnat := D'.ewE D'' hc hi hm (e.symm u) (e.symm v)
    simp only [← he, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hnat
    exact hnat.trans (congrArg (fun z => D''.e4 z
      (show EuclideanSpace ℝ (Fin n) from u)
      (show EuclideanSpace ℝ (Fin n) from v)) hp)
  have abE := fDk (l := l) DG DH p
    (e.symm u) (e.symm v) b.toBasis
    (fun r hr a d => by
      change Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (G i).inner y (b a) (b d)) p) l
          (𝓝 (iteratedFDeriv ℝ r (fun y => H.inner y (b a) (b d)) p))
      rw [show (fun i => iteratedFDeriv ℝ r
          (fun y => (G i).inner y (b a) (b d)) p) =
          (fun i => iteratedFDeriv ℝ r
            (fun y => (aa1 i).c7 c.symm y (b a) (b d)) p)
          from funext (fun i => nQ (G i) (aa1 i) (hG i) r a d), nQ H g hH r a d]
      exact h r hr a d)
  simpa only [asQ (G _) _ (DG _) (aiq _) (hG _), asQ H _ DH D hH] using abE
end aO
end PoincareMT
end
section
set_option maxHeartbeats 2400000
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem ly4
    {J : Set ℝ} (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J)
    {U : Set M} (hU : IsOpen U)
    (X : (x : M) → Qb (𝓡 n) x)
    (V : ℝ → (x : M) → Qb (𝓡 n) x)
    (hX : Qi (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hV : Qi (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n)) p.2 (V p.1 p.2)) (J ×ˢ U))
    {x : M} (hx : x ∈ U) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let cul := fun y => deriv (fun s => V s y) t
    let C := fun s => (F.connection s).connection (V s) x (X x)
    let C0 := fun s => (F.connection s).connection (V t) x (X x)
    Qm C
      (deriv C0 t + (F.connection t).connection cul x (X x)) t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let cul := fun y => deriv (fun s => V s y) t
  let C := fun s => (F.connection s).connection (V s) x (X x)
  let C0 := fun s => (F.connection s).connection (V t) x (X x)
  have htJ : J ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
  have hVs (s : ℝ) (hs : s ∈ J) : Qi (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (V s)) U :=
    hV.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hy => ⟨hs, hy⟩)
  have hpair {S : Set M}
      (A B : (p : ℝ × M) → Qb (𝓡 n) p.2)
      (hA : Qi (𝓘(ℝ, ℝ).prod (𝓡 n))
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (fun p => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (A p))
        (J ×ˢ S))
      (hB : Qi (𝓘(ℝ, ℝ).prod (𝓡 n))
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (fun p => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (B p))
        (J ×ˢ S)) :
      Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p => (F.metric p.1).inner p.2 (A p) (B p)) (J ×ˢ S) := by
    have hp := ContMDiffOn.clm_bundle_apply₂
      (F₁ := Qa ℝ (Fin n)) (F₂ := Qa ℝ (Fin n)) (F₃ := ℝ)
      (E₁ := fun y : M => Qb (𝓡 n) y)
      (E₂ := fun y : M => Qb (𝓡 n) y) (E₃ := fun _ : M => ℝ)
      (ψ := fun p : ℝ × M => (F.metric p.1).inner p.2) (b := Prod.snd)
      (F.smooth.mono (Set.prod_mono subset_rfl (subset_univ S))) hA hB
    intro p hpS
    exact (Bundle.contMDiffWithinAt_totalSpace.mp (hp p hpS)).2
  have hC : Qi (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p.2
        ((F.connection p.1).connection (V p.1) p.2 (X p.2))) (J ×ˢ U) := by
    apply ikM F.smooth hU
    intro S hS hSU W hW
    have hVS := hV.mono (Set.prod_mono subset_rfl hSU)
    have hWS := hW.comp (I := 𝓘(ℝ, ℝ).prod (𝓡 n)) contMDiffOn_snd
      (fun (p : ℝ × M) (hp : p ∈ J ×ˢ S) => hp.2)
    have hAS := contMDiffOn_connection_family_apply F.smooth F.connection
      hS W X hW (hX.mono hSU)
    have hp := hpair _ _ hVS hWS
    have hd := eRh
      (f := fun s y => (F.metric s).inner y (V s y) (W y)) hS hp X (hX.mono hSU)
    apply (hd.sub (hpair _ _ hVS hAS)).congr
    intro p hpS
    have hVp := ((hVs p.1 hpS.1).contMDiffAt
      (hU.mem_nhds (hSU hpS.2))).mdifferentiableAt (by simp)
    have hWp := (hW.contMDiffAt (hS.mem_nhds hpS.2)).mdifferentiableAt (by simp)
    rw [(F.connection p.1).cbs X (V p.1) W hVp hWp]
    ring
  have hC0 := contMDiffOn_connection_family_apply F.smooth F.connection
    hU (V t) X (hVs t (interior_subset ht)) hX
  have aFr := c1C (F.metric 0) hU V hV ht
  have hCd : Qm C (deriv C t) t :=
    (c1C (F.metric 0) hU
      (fun s y => (F.connection s).connection (V s) y (X y)) hC ht).1 x hx
  have vTS : Qm C0 (deriv C0 t) t :=
    (c1C (F.metric 0) hU
      (fun s y => (F.connection s).connection (V t) y (X y)) hC0 ht).1 x hx
  have af3 (z : Qb (𝓡 n) x) :
      (F.metric t).inner x (deriv C t - deriv C0 t) z =
        (F.metric t).inner x ((F.connection t).connection cul x (X x)) z := by
    obtain ⟨Sz, hSz, hz⟩ := FiberBundle.exists_contMDiffOn_extend
      (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) z
    obtain ⟨S, hSsub, hS, hxS⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (hU.mem_nhds hx) hSz)
    have hSU : S ⊆ U := fun _ hy => (hSsub hy).1
    let W := FiberBundle.extend (Qa ℝ (Fin n)) z
    have hW : Qi (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) S :=
      hz.mono (fun _ hy => (hSsub hy).2)
    have hWx : W x = z := FiberBundle.extend_apply_self (Qa ℝ (Fin n)) z
    let L := fun s y => V s y - V t y
    let A := fun s y => (F.connection s).connection W y (X y)
    let f := fun s y => (F.metric s).inner y (L s y) (W y)
    have hVS := hV.mono (Set.prod_mono subset_rfl hSU)
    have vTT := ((hVs t (interior_subset ht)).mono hSU).comp
      (I := 𝓘(ℝ, ℝ).prod (𝓡 n)) contMDiffOn_snd
      (fun (p : ℝ × M) (hp : p ∈ J ×ˢ S) => hp.2)
    have hWS := hW.comp (I := 𝓘(ℝ, ℝ).prod (𝓡 n)) contMDiffOn_snd
      (fun (p : ℝ × M) (hp : p ∈ J ×ˢ S) => hp.2)
    have hp := hpair _ _ hVS hWS
    have hp0 := hpair _ _ vTT hWS
    have hf : Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry f) (J ×ˢ S) := by
      apply (hp.sub hp0).congr
      intro p _hp
      change (F.metric p.1).inner p.2 (V p.1 p.2 - V t p.2) (W p.2) = _
      rw [map_sub ((F.metric p.1).inner p.2), sub_apply]
    have hAd := (c1C (F.metric 0) hS A
      (contMDiffOn_connection_family_apply F.smooth F.connection
        hS W X hW (hX.mono hSU)) ht).1 x hxS
    have hfderiv (y : M) (hy : y ∈ S) :
        Qm (fun s => f s y) ((F.metric t).inner y (cul y) (W y)) t := by
      let : Qg (Qb (𝓡 n) y →L[ℝ] ℝ) := inferInstance
      let : Qp ℝ (Qb (𝓡 n) y →L[ℝ] ℝ) := inferInstance
      let G := fun s => (F.metric s).inner y
      have hG : Qm G (deriv G t) t :=
        (((jG7 F.smooth y).contDiffAt htJ).differentiableAt
          (by simp)).hasDerivAt
      have hL := (aFr.1 y (hSU hy)).sub (hasDerivAt_const t (V t y))
      have hd := (hG.clm_apply hL).clm_apply (hasDerivAt_const t (W y))
      simpa only [f, L, G, cul, Pi.sub_apply, sub_self, sub_zero, map_zero, add_zero, zero_add,
        add_apply, zero_apply] using hd
    have vTU : (fun y => deriv (fun s => f s y) t) =ᶠ[𝓝 x]
        (fun y => (F.metric t).inner y (cul y) (W y)) := by
      filter_upwards [hS.mem_nhds hxS] with y hy
      exact (hfderiv y hy).deriv
    have hdf := vN1 hS hf ht hxS (X x)
    have h1T :
        mvfderiv (𝓡 n) (fun y => deriv (fun s => f s y) t) x (X x) =
          mvfderiv (𝓡 n) (fun y => (F.metric t).inner y (cul y) (W y)) x (X x) := by
      simp only [mvfderiv, vTU.mfderiv_eq]
      rw [(hfderiv x hxS).deriv]
      rfl
    rw [h1T] at hdf
    have vTV := (aFr.2.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have lzU := (hW.contMDiffAt (hS.mem_nhds hxS)).mdifferentiableAt (by simp)
    rw [(F.connection t).cbs X cul W vTV lzU] at hdf
    let : Qg (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
    let : Qp ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
    let G := fun s => (F.metric s).inner x
    have hG : Qm G (deriv G t) t :=
      (((jG7 F.smooth x).contDiffAt htJ).differentiableAt
        (by simp)).hasDerivAt
    have hL := (aFr.1 x hx).sub (hasDerivAt_const t (V t x))
    have hq : Qm (fun s => G s (L s x) (A s x))
        (G t (cul x) (A t x)) t := by
      have hd := (hG.clm_apply hL).clm_apply hAd
      simpa only [L, cul, Pi.sub_apply, sub_self, sub_zero, map_zero, add_zero, zero_add,
        add_apply, zero_apply] using hd
    have hzero : C t - C0 t = 0 := sub_self _
    have hleft : Qm (fun s => G s (C s - C0 s) (W x))
        (G t (deriv C t - deriv C0 t) (W x)) t := by
      have hd := (hG.clm_apply (hCd.sub vTS)).clm_apply (hasDerivAt_const t (W x))
      simpa only [Pi.sub_apply, hzero, map_zero, add_zero, zero_add, add_apply, zero_apply] using hd
    have heq : (fun s => G s (C s - C0 s) (W x)) =ᶠ[𝓝 t]
        (fun s => mvfderiv (𝓡 n) (f s) x (X x) - G s (L s x) (A s x)) := by
      filter_upwards [htJ] with s hs
      have hsp := hp.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun _ hy => ⟨hs, hy⟩)
      have vTW := hp0.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun _ hy => ⟨hs, hy⟩)
      have o5t := (hsp.contMDiffAt (hS.mem_nhds hxS)).mdifferentiableAt (by simp)
      have o5u := (vTW.contMDiffAt (hS.mem_nhds hxS)).mdifferentiableAt (by simp)
      dsimp only [Function.comp_def, id_eq] at o5t o5u
      have hVx := ((hVs s hs).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
      have vTX := ((hVs t (interior_subset ht)).contMDiffAt
        (hU.mem_nhds hx)).mdifferentiableAt (by simp)
      have hfeq : f s = fun y => (F.metric s).inner y (V s y) (W y) -
          (F.metric s).inner y (V t y) (W y) := by
        funext y
        simp only [f, L, map_sub, sub_apply]
      rw [hfeq, mvfderiv_fun_sub o5t o5u, sub_apply,
        (F.connection s).cbs X (V s) W hVx lzU,
        (F.connection s).cbs X (V t) W vTX lzU]
      dsimp only [G, C, C0, L, A]
      simp only [map_sub, sub_apply]
      ring
    have hh := hleft.unique ((hdf.sub hq).congr_of_eventuallyEq heq)
    dsimp only [G, A] at hh
    rw [hWx] at hh
    linarith only [hh]
  have heq : deriv C t - deriv C0 t =
      (F.connection t).connection cul x (X x) := by
    apply sub_eq_zero.mp
    by_contra hne
    have hz := af3 (deriv C t - deriv C0 t -
      (F.connection t).connection cul x (X x))
    have hzero : (F.metric t).inner x
        (deriv C t - deriv C0 t - (F.connection t).connection cul x (X x))
        (deriv C t - deriv C0 t - (F.connection t).connection cul x (X x)) = 0 := by
      rw [map_sub ((F.metric t).inner x), sub_apply, hz, sub_self]
    exact ((F.metric t).pos x _ hne).ne' hzero
  apply hCd.congr_deriv
  exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem fiQ
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    {U : Set M} (hU : IsOpen U)
    (X Y Z : (x : M) → Qb (𝓡 n) x)
    (hX : Qi (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qi (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qi (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let c := extChartAt (𝓡 n) x
    let r := fun y (a b : Qb (𝓡 n) y) =>
      (F.connection t).e4 y a b
    let cr := fun (A B C : (y : M) → Qb (𝓡 n) y) =>
      fderiv ℝ (fun z => r (c.symm z) (B (c.symm z)) (C (c.symm z)))
          (c x) (A x) -
        r x ((F.connection t).connection B x (A x)) (C x) -
        r x (B x) ((F.connection t).connection C x (A x))
    let V := fun s => (F.connection s).connection Y x (X x)
    Qm V (deriv V t) t ∧
      (F.metric t).inner x (deriv V t) (Z x) =
        -cr X Y Z - cr Y Z X + cr Z X Y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let : Qg (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Qp ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let c := extChartAt (𝓡 n) x
  let r := fun y (a b : Qb (𝓡 n) y) =>
    (F.connection t).e4 y a b
  let cr := fun (A B C : (y : M) → Qb (𝓡 n) y) =>
    fderiv ℝ (fun z => r (c.symm z) (B (c.symm z)) (C (c.symm z)))
        (c x) (A x) -
      r x ((F.connection t).connection B x (A x)) (C x) -
      r x (B x) ((F.connection t).connection C x (A x))
  let V := fun s => (F.connection s).connection Y x (X x)
  change Qm V (deriv V t) t ∧
    (F.metric t).inner x (deriv V t) (Z x) =
      -cr X Y Z - cr Y Z X + cr Z X Y
  have htJ : J ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
  have hV : Qm V (deriv V t) t := by
    have hs := contMDiffOn_connection_family_apply F.smooth F.connection hU Y X hY hX
    have hi : Qs 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun s : ℝ => (s, x)) t := contMDiffAt_id.prodMk contMDiffAt_const
    have fRk := (hs.contMDiffAt (prod_mem_nhds htJ (hU.mem_nhds hx))).comp t hi
    let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
    have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    let L := e.continuousLinearEquivAt ℝ x he
    have hc : Qn ℝ ∞ (fun s => L (V s)) t :=
      (Bundle.contMDiffAt_totalSpace.mp fRk).2.contDiffAt
    have hv := L.symm.contDiff.contDiffAt.comp t hc
    have hv' : Qn ℝ ∞ V t := by
      simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hv
    exact (hv'.differentiableAt (by simp)).hasDerivAt
  refine ⟨hV, ?_⟩
  let G (s : ℝ) : Qb (𝓡 n) x →L[ℝ]
      Qb (𝓡 n) x →L[ℝ] ℝ := (F.metric s).inner x
  have hG : Qm G (deriv G t) t :=
    (((jG7 F.smooth x).contDiffAt htJ).differentiableAt
      (by simp)).hasDerivAt
  have he (a b : Qb (𝓡 n) x) :
      Qm (fun s => (F.metric s).inner x a b) (-2 * r x a b) t :=
    (F.equation t (interior_subset ht) x a b).hasDerivAt htJ
  have hq (a b : Qb (𝓡 n) x) : (deriv G t) a b = -2 * r x a b := by
    have hd := (hG.clm_apply (hasDerivAt_const t a)).clm_apply (hasDerivAt_const t b)
    have hd' : Qm (fun s => (F.metric s).inner x a b) ((deriv G t) a b) t := by
      simpa only [map_zero, add_zero] using hd
    exact hd'.unique (he a b)
  have hprod : Qm
      (fun s => 2 * (F.metric s).inner x (V s) (Z x))
      (2 * (-2 * r x (V t) (Z x) + (F.metric t).inner x (deriv V t) (Z x))) t := by
    have hd := ((hG.clm_apply hV).clm_apply (hasDerivAt_const t (Z x))).const_mul 2
    simpa only [map_zero, add_zero, add_apply, hq] using hd
  have jg (B C : (y : M) → Qb (𝓡 n) y)
      (a : Qa ℝ (Fin n)) :
      fderiv ℝ (fun z => -2 * r (c.symm z) (B (c.symm z)) (C (c.symm z)))
          (c x) a =
        -2 * fderiv ℝ (fun z => r (c.symm z) (B (c.symm z)) (C (c.symm z)))
          (c x) a := by
    change fderiv ℝ ((-2 : ℝ) •
      (fun z => r (c.symm z) (B (c.symm z)) (C (c.symm z)))) (c x) a = _
    rw [fderiv_const_smul_field]
    rfl
  have hk := (vTO F ht hU X Y Z hX hY hZ hx).unique hprod
  change
    fderiv ℝ (fun z => -2 * r (c.symm z) (Y (c.symm z)) (Z (c.symm z))) (c x) (X x) +
    fderiv ℝ (fun z => -2 * r (c.symm z) (Z (c.symm z)) (X (c.symm z))) (c x) (Y x) -
    fderiv ℝ (fun z => -2 * r (c.symm z) (X (c.symm z)) (Y (c.symm z))) (c x) (Z x) +
    -2 * r x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x) -
    -2 * r x (Y x) (VectorField.mlieBracket (𝓡 n) X Z x) -
    -2 * r x (X x) (VectorField.mlieBracket (𝓡 n) Y Z x) =
      2 * (-2 * r x (V t) (Z x) + (F.metric t).inner x (deriv V t) (Z x)) at hk
  rw [jg Y Z (X x), jg Z X (Y x), jg X Y (Z x)] at hk
  have hsub₁ (a b z : Qb (𝓡 n) x) :
      r x (a - b) z = r x a z - r x b z := by
    have hh : (deriv G t) (a - b) z = (deriv G t) a z - (deriv G t) b z := by
      rw [map_sub, sub_apply]
    rw [hq, hq, hq] at hh
    linarith only [hh]
  have cmA (a b z : Qb (𝓡 n) x) :
      r x a (b - z) = r x a b - r x a z := by
    have hh := map_sub ((deriv G t) a) b z
    rw [hq, hq, hq] at hh
    linarith only [hh]
  have hsymm (a b : Qb (𝓡 n) x) : r x a b = r x b a := by
    have hb := (he b a).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun s => (F.metric s).symm x a b))
    have hh := (he a b).unique hb
    linarith only [hh]
  have hXx := (hX.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hYx := (hY.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hZx := (hZ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [← ((F.connection t).connection.torsion_eq_zero_iff.mp
      (F.connection t).aTg) hXx hYx,
    ← ((F.connection t).connection.torsion_eq_zero_iff.mp
      (F.connection t).aTg) hXx hZx,
    ← ((F.connection t).connection.torsion_eq_zero_iff.mp
      (F.connection t).aTg) hYx hZx,
    hsub₁, cmA, cmA] at hk
  dsimp only [cr]
  rw [hsymm (Z x) ((F.connection t).connection X x (Y x)),
    hsymm ((F.connection t).connection X x (Z x)) (Y x),
    hsymm ((F.connection t).connection Z x (Y x)) (X x)]
  change _ = _ at hk
  dsimp only [V] at hk
  linarith only [hk]
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1200000
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
namespace PoincareMT.cfq
open amv
variable {iota : Type*} [Countable iota] {T : ℝ}
private theorem lBK (F : aiB iota T) :
    ‖(Lp.memLp F).norm.toLp (fun t => ‖F t‖)‖ = ‖F‖ := by
  rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]
theorem ohM (F G H K : aiB iota T) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ᵐ t ∂aeL T,
      ‖F t‖ ≤ a * ‖G t‖ + b * ‖H t‖ + c * ‖K t‖) :
    ‖F‖ ≤ a * ‖G‖ + b * ‖H‖ + c * ‖K‖ := by
  let g : Lp ℝ 2 (aeL T) := (Lp.memLp G).norm.toLp (fun t => ‖G t‖)
  let h' : Lp ℝ 2 (aeL T) := (Lp.memLp H).norm.toLp (fun t => ‖H t‖)
  let k : Lp ℝ 2 (aeL T) := (Lp.memLp K).norm.toLp (fun t => ‖K t‖)
  have hg : g =ᵐ[aeL T] fun t => ‖G t‖ := (Lp.memLp G).norm.coeFn_toLp
  have hh : h' =ᵐ[aeL T] fun t => ‖H t‖ := (Lp.memLp H).norm.coeFn_toLp
  have hk : k =ᵐ[aeL T] fun t => ‖K t‖ := (Lp.memLp K).norm.coeFn_toLp
  have hdom : ‖F‖ ≤ ‖a • g + b • h' + c • k‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [h, hg, hh, hk, Lp.coeFn_smul a g, Lp.coeFn_smul b h',
      Lp.coeFn_smul c k, Lp.coeFn_add (a • g) (b • h'),
      Lp.coeFn_add (a • g + b • h') (c • k)]
      with t ht hgt hht hkt hat hbt hct hab habc
    simp only [habc, Pi.add_apply, hab, hat, hbt, hct, Pi.smul_apply,
      hgt, hht, hkt, smul_eq_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    exact ht
  calc
    ‖F‖ ≤ ‖a • g + b • h' + c • k‖ := hdom
    _ ≤ ‖a • g‖ + ‖b • h'‖ + ‖c • k‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = a * ‖G‖ + b * ‖H‖ + c * ‖K‖ := by
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc,
        lBK, lBK, lBK]
theorem o8S (hT : 0 ≤ T) (F : aiB iota T) {C : ℝ}
    (hC : 0 ≤ C) (hF : ∀ᵐ t ∂aeL T, ‖F t‖ ≤ C) :
    ‖F‖ ≤ Real.sqrt T * C := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hC)).mp
  rw [fc1, mul_pow, Real.sq_sqrt hT]
  calc
    _ ≤ ∫ _t, C ^ 2 ∂aeL T := by
      apply integral_mono_ae
        ((memLp_two_iff_integrable_sq_norm (Lp.memLp F).aestronglyMeasurable).mp
          (Lp.memLp F)) (integrable_const _)
      filter_upwards [hF] with t ht
      exact (sq_le_sq₀ (norm_nonneg _) hC).mpr ht
    _ = _ := by
      simp [aeL, integral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal hT, smul_eq_mul]
theorem grP (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) :
    ∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
      aea lambda (awD hT lambda F t) =
        bSt hT lambda F ⟨t, ht⟩ := by
  filter_upwards [kZB hT lambda F] with t ht
  intro hmem
  apply lp.ext
  funext i
  change 1 / Real.sqrt (1 + (lambda i : ℝ)) *
    awD hT lambda F t i = _
  rw [ht, jp5]
  have hp : 0 < 1 + (lambda i : ℝ) := by positivity
  have hz : Real.sqrt (1 + (lambda i : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  field_simp
  rw [Real.sq_sqrt hp.le]
theorem ohL (hT : 0 ≤ T)
    (lambda : iota → NNReal) (F : aiB iota T) :
    ∀ᵐ t ∂aeL T,
      ‖aea lambda (awD hT lambda F t)‖ ≤
        (Real.sqrt T + 1) * ‖F‖ := by
  filter_upwards [grP hT lambda F,
    ae_restrict_mem measurableSet_Ioc] with t ht hmem
  rw [ht (Ioc_subset_Icc_self hmem)]
  exact (ContinuousMap.norm_coe_le_norm _ _).trans (jp6 hT lambda F)
theorem eLA (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (lambda : iota → NNReal) (F : aiB iota T) :
    ∀ᵐ t ∂aeL T,
      ‖aea lambda (awD hT lambda F t)‖ ≤ 2 * ‖F‖ := by
  filter_upwards [grP hT lambda F,
    ae_restrict_mem measurableSet_Ioc] with t ht hmem
  rw [ht (Ioc_subset_Icc_self hmem)]
  calc
    _ ≤ ‖bSt hT lambda F‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ (Real.sqrt T + 1) * ‖F‖ := jp6 hT lambda F
    _ ≤ 2 * ‖F‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hs : Real.sqrt T ≤ 1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hT1
      linarith
theorem ohN (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (lambda : iota → NNReal) (F : aiB iota T) :
    ‖(aea lambda).compLpL 2 (aeL T)
      (awD hT lambda F)‖ ≤ 2 * Real.sqrt T * ‖F‖ := by
  have h := o8S hT
    ((aea lambda).compLpL 2 (aeL T)
      (awD hT lambda F)) (by positivity : 0 ≤ 2 * ‖F‖) (by
        filter_upwards [(aea lambda).coeFn_compLpL
          (awD hT lambda F), eLA hT hT1 lambda F]
          with t ht hbound
        rwa [ht])
  simpa only [mul_left_comm, mul_assoc] using h
structure gBT (lambda : iota → NNReal) where
  toFun : State iota → State iota
  continuous : Qo toFun
  aI9 : NNReal
  aOp : NNReal
  mixed : ∀ x y, ‖toFun x - toFun y‖ ≤
    (aI9 : ℝ) *
      (max ‖aea lambda x‖ ‖aea lambda y‖ * ‖x - y‖ +
        ‖aea lambda (x - y)‖ * ‖y‖) +
      (aOp : ℝ) * ‖aea lambda (x - y)‖
namespace gBT
variable {lambda : iota → NNReal} (N : gBT lambda)
theorem norm_le (x : State iota) :
    ‖N.toFun x‖ ≤
      ((N.aI9 : ℝ) * ‖aea lambda x‖ + N.aOp) *
        ‖x‖ + ‖N.toFun 0‖ := by
  have h := N.mixed x 0
  simp only [map_zero, norm_zero, max_eq_left (norm_nonneg _), sub_zero,
    mul_zero, add_zero] at h
  calc
    _ ≤ ‖N.toFun x - N.toFun 0‖ + ‖N.toFun 0‖ := norm_le_norm_sub_add _ _
    _ ≤ ((N.aI9 : ℝ) * ‖aea lambda x‖ * ‖x‖ +
        (N.aOp : ℝ) * ‖x‖) + ‖N.toFun 0‖ := by
      apply add_le_add_left
      apply h.trans
      exact add_le_add (le_of_eq (mul_assoc _ _ _).symm) (mul_le_mul_of_nonneg_left
        (grN lambda x) N.aOp.coe_nonneg)
    _ = _ := by ring
theorem hZh (hT : 0 ≤ T) (F : aiB iota T) :
    MemLp (fun t => N.toFun (awD hT lambda F t)) 2 (aeL T) := by
  let H := awD hT lambda F
  let B : ℝ := N.aI9 * ((Real.sqrt T + 1) * ‖F‖) + N.aOp
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have arJ : MemLp (fun t => B * ‖H t‖ + ‖N.toFun 0‖) 2 (aeL T) :=
    ((Lp.memLp H).norm.const_mul B).add (memLp_const _)
  apply arJ.of_le (N.continuous.comp_aestronglyMeasurable (Lp.memLp H).aestronglyMeasurable)
  filter_upwards [ohL hT lambda F] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (N.norm_le (H t)).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact add_le_add_left (mul_le_mul_of_nonneg_left ht N.aI9.coe_nonneg) _
def a8U (hT : 0 ≤ T) (F : aiB iota T) : aiB iota T :=
  (N.hZh hT F).toLp (fun t => N.toFun (awD hT lambda F t))
theorem d5z (hT : 0 ≤ T) (F : aiB iota T) :
    N.a8U hT F =ᵐ[aeL T]
      fun t => N.toFun (awD hT lambda F t) :=
  (N.hZh hT F).coeFn_toLp
theorem v26 (hT : 0 ≤ T) :
    ‖N.a8U hT 0‖ ≤ Real.sqrt T * ‖N.toFun 0‖ := by
  apply o8S hT _ (norm_nonneg _)
  have h := N.d5z hT 0
  simp only [map_zero] at h
  filter_upwards [h, Lp.coeFn_zero (State iota) 2 (aeL T)] with t ht hz
  simp only [ht, hz, Pi.zero_apply, le_refl]
theorem grA (hT : 0 ≤ T) (hT1 : T ≤ 1)
    {r : ℝ} (hr : 0 ≤ r)
    (F G : aiB iota T) (hF : ‖F‖ ≤ r) (hG : ‖G‖ ≤ r) :
    ‖N.a8U hT F - N.a8U hT G‖ ≤
      (8 * N.aI9 * r + 2 * N.aOp * Real.sqrt T) * ‖F - G‖ := by
  have hb (H : aiB iota T) (hH : ‖H‖ ≤ r) :
      ∀ᵐ t ∂aeL T,
        ‖aea lambda (awD hT lambda H t)‖ ≤ 2 * r :=
    (eLA hT hT1 lambda H).mono
      (fun _ ht => ht.trans (mul_le_mul_of_nonneg_left hH (by norm_num)))
  let A := awD hT lambda
  let J := (aea lambda).compLpL 2 (aeL T)
  have hmain : ‖N.a8U hT F - N.a8U hT G‖ ≤
      (N.aI9 : ℝ) * (2 * r) * ‖A (F - G)‖ +
      (N.aI9 : ℝ) * (2 * ‖F - G‖) * ‖A G‖ +
      (N.aOp : ℝ) * ‖J (A (F - G))‖ := by
    apply ohM _ _ _ _ (by positivity) (by positivity) N.aOp.coe_nonneg
    filter_upwards [N.d5z hT F, N.d5z hT G,
      Lp.coeFn_sub (N.a8U hT F) (N.a8U hT G),
      Lp.coeFn_sub (A F) (A G), (aea lambda).coeFn_compLpL (A (F - G)),
      hb F hF, hb G hG, eLA hT hT1 lambda (F - G)]
      with t hNF hNG cZx fe2 hJ hFt hGt hdiff
    have hAt : A (F - G) t = A F t - A G t := by rw [map_sub, fe2, Pi.sub_apply]
    rw [cZx, Pi.sub_apply, hNF, hNG]
    change ‖N.toFun (A F t) - N.toFun (A G t)‖ ≤ _
    have h := N.mixed (A F t) (A G t)
    rw [hAt] at hdiff
    have htop := mul_le_mul_of_nonneg_right (max_le hFt hGt)
      (norm_nonneg (A F t - A G t))
    have mD := mul_le_mul_of_nonneg_right hdiff (norm_nonneg (A G t))
    apply h.trans
    change _ ≤ _ + _ + (N.aOp : ℝ) * ‖J (A (F - G)) t‖
    rw [hJ, hAt]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add htop mD)
      N.aI9.coe_nonneg]
  have tW : ‖awD hT lambda (F - G)‖ ≤ 2 * ‖F - G‖ :=
    ((awD hT lambda).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((jqg hT lambda).trans
        (by linarith)) (norm_nonneg _))
  have hZl : ‖A G‖ ≤ 2 * r :=
    ((A.le_opNorm G).trans (mul_le_mul_of_nonneg_right
      ((jqg hT lambda).trans (by linarith)) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hG (by norm_num))
  calc
    _ ≤ N.aI9 * (2 * r) * ‖awD hT lambda (F - G)‖ +
        N.aI9 * (2 * ‖F - G‖) * ‖A G‖ +
        N.aOp * ‖(aea lambda).compLpL 2 (aeL T)
          (awD hT lambda (F - G))‖ := hmain
    _ ≤ N.aI9 * (2 * r) * (2 * ‖F - G‖) +
        N.aI9 * (2 * ‖F - G‖) * (2 * r) +
        N.aOp * (2 * Real.sqrt T * ‖F - G‖) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left tW (by positivity))
        (mul_le_mul_of_nonneg_left hZl (by positivity)))
        (mul_le_mul_of_nonneg_left (ohN hT hT1 lambda (F - G))
          N.aOp.coe_nonneg)
    _ = _ := by ring
def boR : ℝ := 1 / (64 * ((N.aI9 : ℝ) + 1))
theorem ilm : 0 < N.boR := by
  unfold boR
  positivity
theorem v27 :
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ 1 ∧
      ‖N.a8U hT.le 0‖ ≤ N.boR / 4 ∧
      ∀ F G : aiB iota T, ‖F‖ ≤ N.boR → ‖G‖ ≤ N.boR →
        ‖N.a8U hT.le F - N.a8U hT.le G‖ ≤
          ((1 / 4 : NNReal) : ℝ) * ‖F - G‖ := by
  let C1 : ℝ := N.aI9
  let C2 : ℝ := N.aOp
  have hC1 : 0 ≤ C1 := N.aI9.coe_nonneg
  have hC2 : 0 ≤ C2 := N.aOp.coe_nonneg
  let r := N.boR
  have hr : 0 < r := N.ilm
  let s := min 1 (min (1 / (16 * (C2 + 1))) (r / (4 * (‖N.toFun 0‖ + 1))))
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsC : s ≤ 1 / (16 * (C2 + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hsz : s ≤ r / (4 * (‖N.toFun 0‖ + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let T := s ^ 2
  have hT : 0 < T := sq_pos_of_pos hs
  have hT1 : T ≤ 1 := by dsimp [T]; nlinarith
  have hroot : Real.sqrt T = s := Real.sqrt_sq hs.le
  have hrad : (64 * (C1 + 1)) * r = 1 := by
    dsimp [r, boR, C1]
    exact mul_one_div_cancel (by positivity)
  have dOX : 8 * C1 * r ≤ 1 / 8 := by nlinarith
  have oio : 2 * C2 * Real.sqrt T ≤ 1 / 8 := by
    rw [hroot]
    have h := (le_div_iff₀ (by positivity : 0 < 16 * (C2 + 1))).mp hsC
    nlinarith
  have v28 : Real.sqrt T * ‖N.toFun 0‖ ≤ r / 4 := by
    rw [hroot]
    have h := (le_div_iff₀ (by positivity : 0 < 4 * (‖N.toFun 0‖ + 1))).mp hsz
    nlinarith
  have hzero : ‖N.a8U hT.le 0‖ ≤ r / 4 :=
    (N.v26 hT.le).trans v28
  have zO (F G : aiB iota T) (hF : ‖F‖ ≤ r) (hG : ‖G‖ ≤ r) :
      ‖N.a8U hT.le F - N.a8U hT.le G‖ ≤
        ((1 / 4 : NNReal) : ℝ) * ‖F - G‖ := by
    apply (N.grA hT.le hT1 hr.le F G hF hG).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    norm_num
    linarith
  exact ⟨T, hT, hT1, hzero, zO⟩
theorem v29 :
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ 1 ∧ ∃ F : aiB iota T,
      N.a8U hT.le F = F ∧ ‖F‖ ≤ N.boR / 3 ∧
      ‖F‖ < N.boR ∧
      ∀ G H : aiB iota T, ‖G‖ ≤ N.boR → ‖H‖ ≤ N.boR →
        ‖N.a8U hT.le G - N.a8U hT.le H‖ ≤
          ((1 / 4 : NNReal) : ℝ) * ‖G - H‖ := by
  obtain ⟨T, hT, hT1, hzero, zO⟩ := N.v27
  have hr := N.ilm
  have hzero' : ‖N.a8U hT.le 0‖ ≤
      (1 - ((1 / 4 : NNReal) : ℝ)) * N.boR := by
    norm_num
    linarith
  obtain ⟨F, hF, hfix, _, _⟩ := ohR
    (N.a8U hT.le) hr.le (by norm_num : (1 / 4 : NNReal) < 1)
      hzero' zO
  have hbound := zO F 0 hF (by simpa using hr.le)
  rw [hfix, sub_zero] at hbound
  have hnorm := norm_le_norm_sub_add F (N.a8U hT.le 0)
  have apq : ‖F‖ ≤ N.boR / 3 := by
    norm_num at hbound
    linarith
  exact ⟨T, hT, hT1, F, hfix, apq, by linarith, zO⟩
theorem v17 (hT : 0 ≤ T) (F : aiB iota T)
    (hfix : N.a8U hT F = F) (Z : C(Icc (0 : ℝ) T, State iota))
    (hZ : ∀ t : Icc (0 : ℝ) T, aIe lambda 2 (Z t) = aD0 lambda F t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Qz (aD0 lambda F)
      (N.toFun (Z ⟨t, ht⟩) - (Z ⟨t, ht⟩ - aD0 lambda F t))
      (Icc (0 : ℝ) T) t := by
  let dSW : ℝ → State iota := IccExtend hT (Z : Icc (0 : ℝ) T → State iota)
  have lBL : Qo dSW := Z.continuous.Icc_extend'
  have tW : awD hT lambda F =ᵐ[aeL T] dSW := by
    filter_upwards [ilf hT lambda F,
      ae_restrict_mem measurableSet_Ioc] with s hs hmem
    apply fRo lambda 2
    rw [hs, show dSW s = Z ⟨s, Ioc_subset_Icc_self hmem⟩ from
      IccExtend_of_mem hT _ (Ioc_subset_Icc_self hmem), hZ]
  have ayH : F =ᵐ[aeL T] fun s => N.toFun (dSW s) := by
    have hsource := N.d5z hT F
    rw [hfix] at hsource
    filter_upwards [hsource, tW] with s hs hh
    exact hs.trans (congrArg N.toFun hh)
  have hd := v3a hT lambda F
    (N.continuous.comp lBL).continuousOn ayH Z hZ ht
  simpa only [Function.comp_apply, dSW, IccExtend_of_mem hT _ ht] using hd
end gBT
section v3b
variable {P X : Type*} [Qg P] [Qp ℝ P] [Jb P]
  [Qg X] [Qp ℝ X] [Jb X]
theorem k0o (R : P × X → X) {p : P} {x : X} {k : ℕ∞ω}
    (hk : k ≠ 0) (hR : Qn ℝ k R (p, x)) (hfix : R (p, x) = x)
    (cQ : ‖(fderiv ℝ R (p, x)).comp (ContinuousLinearMap.inr ℝ P X)‖ < 1) :
    ∃ u : P → X, u p = x ∧ Qn ℝ k u p ∧
      (∀ᶠ q in 𝓝 p, R (q, u q) = u q) ∧
      (∀ᶠ q in 𝓝 (p, x), R q = q.2 ↔ u q.1 = q.2) := by
  let H : P × X → X := fun q => q.2 - R q
  have hH : Qn ℝ k H (p, x) := contDiffAt_snd.sub hR
  have hH0 : H (p, x) = 0 := sub_eq_zero.mpr hfix.symm
  have hD : fderiv ℝ H (p, x) = ContinuousLinearMap.snd ℝ P X - fderiv ℝ R (p, x) :=
    (hasFDerivAt_snd.sub (hR.differentiableAt hk).hasFDerivAt).fderiv
  have hpartial : (fderiv ℝ H (p, x)).comp (ContinuousLinearMap.inr ℝ P X) =
      1 - (fderiv ℝ R (p, x)).comp (ContinuousLinearMap.inr ℝ P X) := by
    rw [hD]
    ext y
    rfl
  have hinv : ((fderiv ℝ H (p, x)).comp (ContinuousLinearMap.inr ℝ P X)).IsInvertible := by
    rw [hpartial]
    obtain ⟨v, hv⟩ := isUnit_one_sub_of_norm_lt_one cQ
    exact ⟨ContinuousLinearEquiv.ofUnit v, hv⟩
  refine ⟨hH.implicitFunction hk hinv, hH.implicitFunction_apply_self hk hinv,
    hH.contDiffAt_implicitFunction hk hinv, ?_, ?_⟩
  · filter_upwards [hH.eventually_apply_implicitFunction hk hinv] with q hq
    rw [hH0] at hq
    exact (sub_eq_zero.mp hq).symm
  · filter_upwards [hH.eventually_apply_eq_iff_implicitFunction hk hinv] with q hq
    rw [hH0] at hq
    simpa only [H, sub_eq_zero, eq_comm] using hq
theorem ogx (R : P × X → X)
    {p : P} {x : X} {k : ℕ∞ω} {r K : ℝ} (hk : k ≠ 0)
    (hR : Qn ℝ k R (p, x)) (hfix : R (p, x) = x)
    (hx : ‖x‖ < r) (hK : 0 ≤ K) (hK1 : K < 1)
    (zO : ∀ y z : X, ‖y‖ ≤ r → ‖z‖ ≤ r →
      ‖R (p, y) - R (p, z)‖ ≤ K * ‖y - z‖) :
    ∃ u : P → X, u p = x ∧ Qn ℝ k u p ∧
      (∀ᶠ q in 𝓝 p, R (q, u q) = u q) ∧
      (∀ᶠ q in 𝓝 (p, x), R q = q.2 ↔ u q.1 = q.2) := by
  apply k0o R hk hR hfix
  have sO : HasFDerivAt (fun y : X => R (p, y))
      ((fderiv ℝ R (p, x)).comp (ContinuousLinearMap.inr ℝ P X)) x := by
    have hprod : (0 : X →L[ℝ] P).prod (ContinuousLinearMap.id ℝ X) =
        ContinuousLinearMap.inr ℝ P X := by ext y <;> rfl
    simpa only [Function.comp_def, hprod] using
      (hR.differentiableAt hk).hasFDerivAt.comp x
        ((hasFDerivAt_const p x).prodMk (hasFDerivAt_id x))
  apply (sO.le_of_lip' hK ?_).trans_lt hK1
  filter_upwards [Metric.closedBall_mem_nhds_of_mem
    (show x ∈ Metric.ball (0 : X) r by simpa using hx)] with y hy
  exact zO y x (by simpa using hy) hx.le
end v3b
end PoincareMT.cfq
end
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [MetricSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable def a9q {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (x : M) (a b : ℝ) (γ : ℝ → M) (w : axc (Qa ℝ (Fin n)) a b) : ℝ :=
  (∫ s in a..b, a4H F T x (s, γ s) (w s) (w s)) +
    ∫ s in a..b, 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (γ s)
theorem gMb [Qy M] {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (jo : kD.{u}) (hT : T ∈ J)
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (hτ₁ : 0 ≤ τ₁) (aj4 : τ₁ < τ₂) (hτ₂ : τ₂ ≤ iE)
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hta : t 0 = Real.sqrt τ₁) (htb : t (Fin.last m) = Real.sqrt τ₂)
    (γ : ℝ → M) (hγ : Qh γ (Icc (t 0) (t (Fin.last m))))
    (x : Fin m → M)
    (hsrc : ∀ i, MapsTo γ (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin n)) (x i)).source)
    (w : ∀ i : Fin m, axc (Qa ℝ (Fin n)) (t i.castSucc) (t i.succ))
    (anz : ∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
      extChartAt (𝓡 n) (x i) (γ s) = extChartAt (𝓡 n) (x i) (γ (t i.castSucc)) +
        ∫ r in t i.castSucc..s, w i r)
    (hmin : (∑ i, a9q F T (x i) (t i.castSucc) (t i.succ) γ (w i)) ≤
      sInf (cvE F T τ₁ τ₂ (γ (t 0)) (γ (t (Fin.last m)))))
    (j : Fin m) (ξ : ℝ → M)
    (hξ : Qh ξ (Icc (t j.castSucc) (t j.succ)))
    (hξa : ξ (t j.castSucc) = γ (t j.castSucc))
    (hξb : ξ (t j.succ) = γ (t j.succ))
    (bQm : MapsTo ξ (Icc (t j.castSucc) (t j.succ))
      (chartAt (Qa ℝ (Fin n)) (x j)).source)
    (v : axc (Qa ℝ (Fin n)) (t j.castSucc) (t j.succ))
    (hv : ∀ s ∈ Icc (t j.castSucc) (t j.succ),
      extChartAt (𝓡 n) (x j) (ξ s) = extChartAt (𝓡 n) (x j) (ξ (t j.castSucc)) +
        ∫ r in t j.castSucc..s, v r) :
    a9q F T (x j) (t j.castSucc) (t j.succ) γ (w j) ≤
      a9q F T (x j) (t j.castSucc) (t j.succ) ξ v := by
  classical
  let β : Fin m → ℝ → M := Function.update (fun _ ↦ γ) j ξ
  let v' : ∀ i : Fin m, axc (Qa ℝ (Fin n)) (t i.castSucc) (t i.succ) :=
    Function.update w j v
  have hsub (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc (t 0) (t (Fin.last m)) :=
    Icc_subset_Icc (ht (Fin.zero_le _)) (ht (Fin.le_last _))
  have hβ (i : Fin m) : Qh (β i) (Icc (t i.castSucc) (t i.succ)) := by
    by_cases hij : i = j
    · subst i
      simpa only [β, Function.update_self] using hξ
    · simpa only [β, Function.update_of_ne hij] using hγ.mono (hsub i)
  have hβa (i : Fin m) : β i (t i.castSucc) = γ (t i.castSucc) := by
    by_cases hij : i = j
    · subst i
      simpa only [β, Function.update_self] using hξa
    · simp only [β, Function.update_of_ne hij]
  have hβb (i : Fin m) : β i (t i.succ) = γ (t i.succ) := by
    by_cases hij : i = j
    · subst i
      simpa only [β, Function.update_self] using hξb
    · simp only [β, Function.update_of_ne hij]
  have iED (i : Fin m) : MapsTo (β i) (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin n)) (x i)).source := by
    by_cases hij : i = j
    · subst i
      simpa only [β, Function.update_self] using bQm
    · simpa only [β, Function.update_of_ne hij] using hsrc i
  have miV (i : Fin m) (s : ℝ) (hs : s ∈ Icc (t i.castSucc) (t i.succ)) :
      extChartAt (𝓡 n) (x i) (β i s) = extChartAt (𝓡 n) (x i) (β i (t i.castSucc)) +
        ∫ r in t i.castSucc..s, v' i r := by
    by_cases hij : i = j
    · subst i
      simpa only [β, v', Function.update_self] using hv s hs
    · simpa only [β, v', Function.update_of_ne hij] using anz i s hs
  let A : Fin m → ℝ := fun i ↦ a9q F T (x i) (t i.castSucc) (t i.succ) γ (w i)
  let B : Fin m → ℝ := fun i ↦ a9q F T (x i) (t i.castSucc) (t i.succ) (β i) (v' i)
  have hineq : ∑ i, A i ≤ ∑ i, B i := hmin.trans
    (yX4 jo hT ko acn hτ₁ aj4 hτ₂
      t ht hta htb γ β hβ hβa hβb x iED v' miV)
  have heq : ∑ i ∈ Finset.univ.erase j, B i = ∑ i ∈ Finset.univ.erase j, A i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [B, A, β, v', Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [← Finset.add_sum_erase Finset.univ A (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ B (Finset.mem_univ j), heq] at hineq
  simpa only [A, B, β, v', Function.update_self] using (add_le_add_iff_right _).mp hineq
end PoincareMT.acL
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T3Space M] [Qu M] [Qw M]
theorem y3r (g : RiemannianMetric n M)
    (e : Ja (Qa ℝ (Fin n)) M)
    (he : Qi (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qi (𝓡 n) (𝓡 n) 1 e.symm e.target)
    (hρ : Qh (asc g e) e.source)
    {f : M → ℝ} {a : Qa ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f (m7 g))
    (hfzero : ∀ q ∉ e.target, f q = 0) (ha : Integrable a volume)
    (hazero : ∀ y ∉ e.source, a y = 0)
    (heq : ∀ y ∈ e.source, asc g e y * f (e y) = a y) :
    Integrable f (m7 g) ∧
      (∫ q, f q ∂m7 g) = ∫ y, a y := by
  have jmP : (fun y ↦ asc g e y * f (e y)) =ᵐ[volume.restrict e.source] a :=
    (ae_restrict_iff' e.open_source.measurableSet).mpr (Eventually.of_forall heq)
  have hfi : IntegrableOn f e.target (m7 g) :=
    (jGf g e he hei hρ hf.restrict).mpr
      (ha.integrableOn.congr jmP.symm)
  refine ⟨hfi.integrable_of_forall_notMem_eq_zero hfzero, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hfzero,
    jGg g e he hei hρ hf.restrict]
  exact (integral_congr_ae jmP).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero hazero)
end PoincareMT.abG
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
noncomputable def deI (G : alj F T iE p)
    (τ : ℝ) (z : Qa ℝ (Fin n)) : ℝ :=
  asc (F.metric (T - τ)) (aym G τ) z
theorem y38 (G : alj F T iE p)
    (τ : ℝ) (z : Qa ℝ (Fin n)) :
    0 ≤ deI G τ z :=
  d9h _ _ _
theorem y4b (G : alj F T iE p)
    (τ : ℝ) :
    Qh (deI G τ) (aym G τ).source := by
  intro z hz
  exact (dbU _
    (((mjO G τ).contMDiffAt
      ((aym G τ).open_source.mem_nhds hz)).of_le (by simp))).continuousWithinAt
variable [T3Space M] [Qu M] [Qw M]
theorem y4c (G : alj F T iE p)
    (τ : ℝ) :
    ((volume.withDensity (fun z ↦ ENNReal.ofReal (deI G τ z))).restrict
      (aym G τ).source).map (aym G τ) =
        (m7 (F.metric (T - τ))).restrict
          (aym G τ).target := by
  exact j2K _ _
    ((mjO G τ).of_le (by simp))
    ((qdJ G τ).of_le (by simp))
variable [Qy M]
theorem y4d
    (hL : an6 F T iE)
    (akk : aKl F T iE)
    (ko : Icc (T - iE) T ⊆ J) (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    (m7 (F.metric (T - τ))).restrict
      (aym G τ).target = m7 (F.metric (T - τ)) := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact ae_iff.mpr (jGh hL akk ko G hτ hmax)
theorem y4e
    (hL : an6 F T iE)
    (akk : aKl F T iE)
    (ko : Icc (T - iE) T ⊆ J) (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    ((volume.withDensity (fun z ↦ ENNReal.ofReal (deI G τ z))).restrict
      (aym G τ).source).map (aym G τ) =
        m7 (F.metric (T - τ)) := by
  rw [y4c,
    y4d hL akk ko G hτ hmax]
theorem qek
    (hL : an6 F T iE)
    (akk : aKl F T iE)
    (ko : Icc (T - iE) T ⊆ J) (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) {f : M → ℝ≥0∞}
    (hf : AEMeasurable f (m7 (F.metric (T - τ)))) :
    ∫⁻ q, f q ∂m7 (F.metric (T - τ)) =
      ∫⁻ z in (aym G τ).source,
        ENNReal.ofReal (deI G τ z) * f (aym G τ z) := by
  let e := aym G τ
  let j := fun z ↦ ENNReal.ofReal (deI G τ z)
  have hj : AEMeasurable j (volume.restrict e.source) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (y4b G τ)).aemeasurable e.open_source.measurableSet
  have hmap := y4e
    hL akk ko G hτ hmax
  have he : AEMeasurable e ((volume.withDensity j).restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  have hfm : AEMeasurable f (((volume.withDensity j).restrict e.source).map e) :=
    hmap.symm ▸ hf
  have hfe : AEMeasurable (fun z ↦ f (e z)) ((volume.restrict e.source).withDensity j) := by
    rw [← restrict_withDensity e.open_source.measurableSet]
    exact hfm.comp_aemeasurable he
  calc
    _ = ∫⁻ z in e.source, f (e z) ∂volume.withDensity j := by
      rw [← hmap]
      exact lintegral_map' hfm he
    _ = _ := by
      rw [restrict_withDensity e.open_source.measurableSet]
      exact lintegral_withDensity_eq_lintegral_mul₀' hj hfe
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure l6h
    {A B : l5.{u}}
    (C : a8b A B)
    (E : fZs C) where
  pUi : ∀ (i : Fin C.a4D),
    C.kind i = .awG →
      ∀ x : (C.piece i).carrier,
        Subsingleton (FundamentalGroup (C.piece i).carrier x)
  x7Y : ∀ (i : Fin C.a4D),
    C.kind i = .awG → SimplyConnectedSpace (C.piece i).carrier
  l6i : ∀ (i : Fin C.a4D),
    C.kind i = .awG → B.carrier
  pUj : ∀ (i : Fin C.a4D),
    ∀ hi : C.kind i = .awG,
      C.bA8 i =
        connectedComponent (l6i i hi)
end PoincareMT
end
