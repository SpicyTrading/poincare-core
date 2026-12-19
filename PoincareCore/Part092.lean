/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Neighborhoods
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Analysis.ODE.Gronwall
import PoincareCore.Part089
import PoincareCore.Part090
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContinuousOn
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => ContDiffOn
local notation:max "Qi" => HasDerivAt
local notation:max "Qj" => ContMDiffAt
local notation:max "Qk" => NormedAddCommGroup
local notation:max "Ql" => IsCompact
local notation:max "Qm" => HasCompactSupport
local notation:max "Qn" => ContMDiffWithinAt
local notation:max "Qo" => MeasurableSpace
local notation:max "Qp" => HasDerivWithinAt
local notation:max "Qq" => NormedSpace
local notation:max "Qr" => Continuous
local notation:max "Qs" => OpenPartialHomeomorph
local notation:max "Qt" => ContDiff
local notation:max "Qu" => IntervalIntegrable
local notation:max "Qv" => ContDiffAt
local notation:max "Qw" => ContMDiff
local notation:max "Qx" => BorelSpace
local notation:max "Qy" => ConnectedSpace
local notation:max "Qz" => MeasurableSet
local notation:max "Ja" => DifferentiableAt
local notation:max "Jb" => IsLocalDiffeomorph
local notation:max "Jc" => LipschitzOnWith
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open CategoryTheory HomologicalComplex Set TopologicalSpace
universe u
namespace Poincare.Topology
theorem aeSB
    {X Y : Type u} [Qc X] [Qc Y] [T2Space Y]
    (hDY : ∀ L : Set Y, Ql L → aTK L 3)
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (K : Set X) (hK : Ql K) :
    aTK K 3 := by
  intro a ha
  let KC : Compacts X := ⟨K, hK⟩
  let m := homologyMap (aFZ f hf.injective K) 3
  let : IsIso m := e6N f hf KC 3
  apply (ModuleCat.mono_iff_injective m).mp inferInstance
  rw [map_zero]
  apply hDY (f '' K) (hK.image f.continuous)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have bHA : ({x} : Set X) ⊆ K := singleton_subset_iff.mpr hx
  have hnat := jcV f hf.injective bHA
  have eml := congrArg (fun g => homologyMap g 3) hnat
  rw [homologyMap_comp, homologyMap_comp] at eml
  have he := congrArg (fun g => g a) eml
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at he
  change ahH (image_mono bHA) 3 (m a) =
      homologyMap (aFZ f hf.injective ({x} : Set X)) 3
        (ahH bHA 3 a) at he
  rw [ha x hx, map_zero] at he
  have ano : ({f x} : Set Y) ⊆ f '' ({x} : Set X) := by
    intro z hz
    rw [mem_singleton_iff] at hz
    exact ⟨x, mem_singleton x, hz.symm⟩
  have he' := congrArg (fun b => ahH ano 3 b) he
  rw [map_zero, bVv] at he'
  exact he'
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
universe u v
namespace Poincare.Topology
variable {X : Type u} [Qc X] [T2Space X]
private theorem skZ
    {X : Type u} [Qc X]
    {I : Type v} (U : I → Set X) (i : I)
    (hU : ∀ j, IsOpen (U j)) :
    _root_.Topology.IsOpenEmbedding (cqB U i) := by
  let B : Set X := ⋃ j, U j
  have hB : IsOpen B := isOpen_iUnion hU
  apply _root_.Topology.IsOpenEmbedding.of_comp
    (cqB U i)
    (hB.isOpenEmbedding_subtypeVal)
  change _root_.Topology.IsOpenEmbedding (bsi (U i))
  exact (hU i).isOpenEmbedding_subtypeVal
private theorem aeRI
    {X : Type u} [Qc X] [T2Space X]
    {I : Type v} (U : I → Set X) (i : I)
    {K : Set (⋃ j, U j)}
    (hK : K ⊆ (Subtype.val : (⋃ j, U j) → X) ⁻¹' U i) :
    K ⊆ Set.range (cqB U i) := by
  intro x hx
  exact ⟨⟨x.1, hK hx⟩, rfl⟩
theorem kEF
    {I : Type v} [Nonempty I] (U : I → Set X)
    (hU : ∀ i, IsOpen (U i))
    (hdir : Directed (fun A B : Set X => A ⊆ B) U)
    (q : Nat) (a : a6e (⋃ i, U i) q) :
    ∃ i, ∃ b : a6e (U i) q,
      (aMP
        (cqB U i)
        (skZ U i hU) q) b = a := by
  let B : Set X := ⋃ i, U i
  obtain ⟨K, c, hc⟩ := kEw q a
  let W : I → Set B := fun i => (Subtype.val : B → X) ⁻¹' U i
  have hW : ∀ i, IsOpen (W i) := by
    intro i
    exact (hU i).preimage continuous_subtype_val
  have b2P : (K : Set B) ⊆ ⋃ i, W i := by
    intro x hx
    have hx' : (x : X) ∈ ⋃ i, U i := x.property
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨i, hKi⟩ := K.isCompact.elim_directed_cover W hW b2P (by
    intro i j
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact ⟨k, (fun x hx => hik hx), (fun x hx => hjk hx)⟩)
  have hKr : (K : Set B) ⊆
      Set.range (fun x => cqB U i x) :=
    aeRI U i hKi
  obtain ⟨S, d, hd⟩ :=
    aeRJ
      (cqB U i) (skZ U i hU)
      K hKr q c
  refine ⟨i, aJr S q d, ?_⟩
  rw [← hc]
  exact hd
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {I Y W : Type u} [Qc I] [Qc Y] [Qc W]
theorem aeSf
    [T2Space Y] [T2Space W]
    (f : C(I, Y)) (g : C(Y, W))
    (hf : _root_.Topology.IsOpenEmbedding f) (hg : _root_.Topology.IsOpenEmbedding g)
    (S : Compacts I) (R : Compacts W) (A : Compacts Y)
    (hSR : S.map (g.comp f) (g.comp f).continuous = R)
    (hRS : (R : Set W) ⊆ (g.comp f) '' (S : Set I))
    (hRA : (R : Set W) ⊆ g '' (A : Set Y))
    (q : Nat) (c : aRE (R : Set W) q) :
    (aJr S q ≫
        aMP f hf q)
      ((a45 (g.comp f) (hg.comp hf) S q).hom
        (arR hRS q c)) =
      aJr A q
        ((a45 g hg A q).hom
          (arR hRA q c)) := by
  have hSA : S.map f f.continuous ≤ A := by
    rintro _ ⟨x, hx, rfl⟩
    have hxR : (g.comp f) x ∈ (R : Set W) := by
      rw [← hSR]
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, heq⟩ := hRA hxR
    exact hg.injective heq ▸ hy
  let e := a45 g hg A q
  have hinv : e.inv (e.hom (arR hRA q c)) =
      arR hRA q c := by
    change (e.hom ≫ e.inv) _ = _
    rw [e.hom_inv_id]
    rfl
  apply aeSg
    f g hf hg hSA (le_refl A) q
  change (arR hRS q ≫
      arR _ q) c =
    arR (image_mono (le_refl A)) q
      (e.inv (e.hom (arR hRA q c)))
  rw [c6T, hinv,
    jcY]
  rfl
theorem aeSh
    [T2Space Y] [T2Space W]
    (f : C(I, Y)) (g : C(Y, W)) (t : C(I, W))
    (hf : _root_.Topology.IsOpenEmbedding f) (hg : _root_.Topology.IsOpenEmbedding g)
    (ht : _root_.Topology.IsOpenEmbedding t) (heq : t = g.comp f)
    (S : Compacts I) (R : Compacts W) (A : Compacts Y)
    (hSR : S.map t t.continuous = R)
    (hRS : (R : Set W) ⊆ t '' (S : Set I))
    (hRA : (R : Set W) ⊆ g '' (A : Set Y))
    (q : Nat) (c : aRE (R : Set W) q) :
    (aJr S q ≫
        aMP f hf q)
      ((a45 t ht S q).hom
        (arR hRS q c)) =
      aJr A q
        ((a45 g hg A q).hom
          (arR hRA q c)) := by
  subst t
  exact aeSf
    f g hf hg S R A hSR hRS hRA q c
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex Set
universe u
namespace Poincare.Topology
variable {X : Type u} [Qc X]
theorem aeUf (K L : Set X) (q : Nat)
    (b : (atd K ⊞ atd L).X q) :
    (bVw K L).f q b =
      (bN4 (subset_union_left : K ⊆ K ∪ L)).f q
          ((biprod.fst : atd K ⊞ atd L ⟶ _).f q b) +
        (bN4 (subset_union_right : L ⊆ K ∪ L)).f q
          ((biprod.snd : atd K ⊞ atd L ⟶ _).f q b) := by
  have h : bVw K L =
      biprod.fst ≫ bN4 (subset_union_left : K ⊆ K ∪ L) +
        biprod.snd ≫ bN4 (subset_union_right : L ⊆ K ∪ L) := by
    apply biprod.hom_ext' <;> simp [bVw, Preadditive.comp_add]
  exact congrArg (fun f => f.f q b) h
theorem smA
    (U K V L : Set X) (p q : Nat) (c : (zY X).X (p + q))
    (hc : c ∈ awu (cXT U K V L) (p + q))
    (b : (atd K ⊞ atd L).X q) :
    (a8l (aPl U V)).f p
        ((bwN U V).f p
          (e8r U K V L p q c hc
            ((biprod.fst : atd K ⊞ atd L ⟶ _).f q b)
            ((biprod.snd : atd K ⊞ atd L ⟶ _).f q b))) =
      aDe (K ∪ L)ᶜ p q ((agk (K ∪ L)ᶜ).f (p + q) c)
        ((bVw K L).f q b) := by
  rw [gjG, nKG,
    nKH, eGM,
    eGM, cd2,
    aeUf, map_add, map_add,
    nKg, nKg]
theorem smB
    (K L : Set X) (q : Nat)
    (b : (atd K ⊞ atd L).X q)
    (gamma : (atd (K ∩ L)).X (q + 1))
    (hb : (bRF K L).f (q + 1) gamma =
      (atd K ⊞ atd L).d q (q + 1) b) :
    (atd K).d q (q + 1)
        ((biprod.fst : atd K ⊞ atd L ⟶ _).f q b) =
      (bN4 (inter_subset_left : K ∩ L ⊆ K)).f (q + 1) gamma ∧
    (atd L).d q (q + 1)
        ((biprod.snd : atd K ⊞ atd L ⟶ _).f q b) =
      -((bN4 (inter_subset_right : K ∩ L ⊆ L)).f (q + 1) gamma) := by
  constructor
  · have he := congrArg
      ((biprod.fst : atd K ⊞ atd L ⟶ _).f (q + 1)) hb
    have hcomm := congrArg (fun f => f b)
      ((biprod.fst : atd K ⊞ atd L ⟶ _).comm q (q + 1))
    have hf := congrArg (fun f => f.f (q + 1) gamma)
      (show bRF K L ≫ biprod.fst =
        bN4 (inter_subset_left : K ∩ L ⊆ K) by
        simp [bRF])
    exact hcomm.trans (he.symm.trans hf)
  · have he := congrArg
      ((biprod.snd : atd K ⊞ atd L ⟶ _).f (q + 1)) hb
    have hcomm := congrArg (fun f => f b)
      ((biprod.snd : atd K ⊞ atd L ⟶ _).comm q (q + 1))
    have hf := congrArg (fun f => f.f (q + 1) gamma)
      (show bRF K L ≫ biprod.snd =
        -bN4 (inter_subset_right : K ∩ L ⊆ L) by
        simp [bRF])
    exact hcomm.trans (he.symm.trans hf)
private theorem smC
    (U V : Set X) (n : Nat)
    (b : (zY U ⊞ zY V).X (n + 1))
    (a : (zY ↥(U ∩ V)).X n)
    (hb : (bjL U V).f n a =
      (zY U ⊞ zY V).d (n + 1) n b) :
    (bYM (aPl U V)).d (n + 1) n
      ((bwN U V).f (n + 1) b) = 0 := by
  have hcomm := congrArg (fun f => f b) ((bwN U V).comm (n + 1) n)
  have hz := congrArg (fun f => f.f n a) (fBL U V)
  refine hcomm.trans ?_
  change (bwN U V).f n
    ((zY U ⊞ zY V).d (n + 1) n b) = 0
  rw [← hb]
  exact hz
theorem aeUg
    (U K V L : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ)
    (c : (zY X).X 3)
    (hc : c ∈ awu (cXT U K V L) 3)
    (hdc : (zY X).d 3 2 c ∈
      LinearMap.range ((ahU (K ∪ L)ᶜ).f 2).hom)
    (z : LinearMap.ker ((ahz (K ∪ L)ᶜ).sc' 4 3 2).g.hom)
    (hz : z.val = (agk (K ∪ L)ᶜ).f 3 c)
    (phi : LinearMap.ker ((atd (K ∪ L)).sc' 0 1 2).g.hom)
    (b : (atd K ⊞ atd L).X 1)
    (hb : (bVw K L).f 1 b = phi.val)
    (gamma : LinearMap.ker ((atd (K ∩ L)).sc' 1 2 3).g.hom)
    (fq : (bRF K L).f 2 gamma.val =
      (atd K ⊞ atd L).d 1 2 b) :
    cNk U V hU hV hcover 1
        (djn (K ∪ L)ᶜ
          (aHe (ahz (K ∪ L)ᶜ)
            4 3 2 (by simp) (by simp) z)
          (aHe (atd (K ∪ L))
            0 1 2 (by simp) (by simp) phi)) =
      aHe (zY ↥(U ∩ V)) 2 1 0 (by simp) (by simp)
        ⟨bHu (U ∩ V) (K ∩ L) 1 2 c
          (dLR U K V L 3 hc) gamma.val,
          sl6 (U ∩ V) (K ∩ L) c
            (dLR U K V L 3 hc)
            (gke
              (compl_subset_compl.mpr (inter_subset_left.trans subset_union_left)) 2 hdc)
            gamma.val gamma.property⟩ := by
  obtain ⟨hleft, hright⟩ := smB
    K L 1 b gamma.val fq
  let p := e8r U K V L 2 1 c hc
    ((biprod.fst : atd K ⊞ atd L ⟶ _).f 1 b)
    ((biprod.snd : atd K ⊞ atd L ⟶ _).f 1 b)
  let a := bHu (U ∩ V) (K ∩ L) 1 2 c
    (dLR U K V L 3 hc) gamma.val
  have hp : (bjL U V).f 1 a =
      (zY U ⊞ zY V).d 2 1 p :=
    aeUh U K V L c hc hdc _ _ gamma.val hleft hright
  let s : LinearMap.ker
      ((bYM (aPl U V)).sc' 3 2 1).g.hom :=
    ⟨(bwN U V).f 2 p, smC U V 1 p a hp⟩
  have hs : homologyMap (a8l (aPl U V)) 2
      (aHe _ 3 2 1 (by simp) (by simp) s) =
      djn (K ∪ L)ᶜ
        (aHe _ 4 3 2 (by simp) (by simp) z)
        (aHe _ 0 1 2 (by simp) (by simp) phi) := by
    rw [b4b]
    simp only [aHe]
    rw [jdt]
    congr 2
    apply Subtype.ext
    change (a8l (aPl U V)).f 2
      ((bwN U V).f 2 p) = aDe (K ∪ L)ᶜ 2 1 z.val phi.val
    rw [hz, ← hb]
    exact smA U K V L 2 1 c hc b
  rw [← hs]
  exact slI U V hU hV hcover 1 s p rfl _ hp
theorem aeTd
    (U K V L : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hK : IsClosed K) (hL : IsClosed L) (hKU : K ⊆ U) (hLV : L ⊆ V)
    (hcover : U ∪ V = univ)
    (z : aiG (K ∪ L) 3)
    (phi : aRE (K ∪ L) 1) :
    cNk U V hU hV hcover 1
        (djn (K ∪ L)ᶜ z phi) =
      cqC ((Subtype.val : ↥(U ∩ V) → X) ⁻¹' (K ∩ L)ᶜ)
        ((c6W (K ∩ L) (U ∩ V) (hK.inter hL)
          (hU.inter hV) (inter_subset_inter hKU hLV) 3).inv
            (ahH
              (inter_subset_left.trans subset_union_left : K ∩ L ⊆ K ∪ L) 3 z))
        (homologyMap (ao1 (bpP (K ∩ L) (U ∩ V))) 2
          (bN5 K L hK hL 1 phi)) := by
  obtain ⟨c, hc, hdc, nKI, alR⟩ := smD
    (cXT U K V L) (smp U K V L hU hK hV hL)
    (smq U K V L hKU hLV) (K ∪ L)ᶜ z
  obtain ⟨e8s, jw⟩ := cNP
    (atd (K ∪ L)) 0 1 2 (by simp) (by simp) phi
  obtain ⟨b, gamma, hb, kN, fq⟩ := skP
    K L hK hL 1 e8s.val e8s.property
  let zc : LinearMap.ker ((ahz (K ∪ L)ᶜ).sc' 4 3 2).g.hom :=
    ⟨(agk (K ∪ L)ᶜ).f 3 c, nKI⟩
  let gc : LinearMap.ker ((atd (K ∩ L)).sc' 1 2 3).g.hom :=
    ⟨gamma, kN⟩
  let f := aP0
    (inter_subset_left.trans subset_union_left : K ∩ L ⊆ K ∪ L)
  let zi := bN3
    ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.down Nat) 4 3 2).map f) zc
  have hzi : zi.val = (agk (K ∩ L)ᶜ).f 3 c :=
    congrArg (fun f => f.f 3 c) (bBa
      (inter_subset_left.trans subset_union_left : K ∩ L ⊆ K ∪ L))
  have nKJ : ahH
      (inter_subset_left.trans subset_union_left : K ∩ L ⊆ K ∪ L) 3 z =
      aHe (ahz (K ∩ L)ᶜ)
        4 3 2 (by simp) (by simp) zi := by
    rw [← alR]
    exact b4b f 4 3 2 (by simp) (by simp) zc
  have hdelta : bN5 K L hK hL 1 phi =
      aHe (atd (K ∩ L))
        1 2 3 (by simp) (by simp) gc := by
    rw [← jw]
    exact slG K L hK hL 0 e8s b hb gc fq
  rw [nKJ, hdelta]
  rw [aeTZ (U ∩ V) (K ∩ L) (hU.inter hV)
    (hK.inter hL) (inter_subset_inter hKU hLV) c
    (dLR U K V L 3 hc)
    (gke
      (compl_subset_compl.mpr (inter_subset_left.trans subset_union_left)) 2 hdc) zi hzi gc]
  rw [← alR, ← jw]
  exact aeUg
    U K V L hU hV hcover c hc hdc zc rfl e8s b hb gc fq
theorem aeUi
    (U K V L : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ)
    (c : (zY X).X 3)
    (hc : c ∈ awu (cXT U K V L) 3)
    (hdc : (zY X).d 3 2 c ∈
      LinearMap.range ((ahU (K ∪ L)ᶜ).f 2).hom)
    (z : LinearMap.ker ((ahz (K ∪ L)ᶜ).sc' 4 3 2).g.hom)
    (hz : z.val = (agk (K ∪ L)ᶜ).f 3 c)
    (phi : LinearMap.ker ((atd (K ∪ L)).sc' 1 2 3).g.hom)
    (b : (atd K ⊞ atd L).X 2)
    (hb : (bVw K L).f 2 b = phi.val)
    (gamma : LinearMap.ker ((atd (K ∩ L)).sc' 2 3 4).g.hom)
    (fq : (bRF K L).f 3 gamma.val =
      (atd K ⊞ atd L).d 2 3 b) :
    cNk U V hU hV hcover 0
        (cqC (K ∪ L)ᶜ
          (aHe (ahz (K ∪ L)ᶜ)
            4 3 2 (by simp) (by simp) z)
          (aHe (atd (K ∪ L))
            1 2 3 (by simp) (by simp) phi)) =
      -aHe (zY ↥(U ∩ V)) 1 0 0 (by simp) (by simp)
        ⟨bHu (U ∩ V) (K ∩ L) 0 3 c
          (dLR U K V L 3 hc) gamma.val, by
          change (zY ↥(U ∩ V)).d 0 0 _ = 0
          rw [(zY ↥(U ∩ V)).shape 0 0 (by simp)]
          rfl⟩ := by
  obtain ⟨hleft, hright⟩ := smB
    K L 2 b gamma.val fq
  let p := e8r U K V L 1 2 c hc
    ((biprod.fst : atd K ⊞ atd L ⟶ _).f 2 b)
    ((biprod.snd : atd K ⊞ atd L ⟶ _).f 2 b)
  let a : LinearMap.ker ((zY ↥(U ∩ V)).sc' 1 0 0).g.hom :=
    ⟨bHu (U ∩ V) (K ∩ L) 0 3 c
      (dLR U K V L 3 hc) gamma.val, by
      change (zY ↥(U ∩ V)).d 0 0 _ = 0
      rw [(zY ↥(U ∩ V)).shape 0 0 (by simp)]
      rfl⟩
  have hp : (bjL U V).f 0 (-a.val) =
      (zY U ⊞ zY V).d 1 0 p :=
    aeUj U K V L c hc hdc _ _ gamma.val hleft hright
  let s : LinearMap.ker
      ((bYM (aPl U V)).sc' 2 1 0).g.hom :=
    ⟨(bwN U V).f 1 p, smC U V 0 p (-a.val) hp⟩
  have hs : homologyMap (a8l (aPl U V)) 1
      (aHe _ 2 1 0 (by simp) (by simp) s) =
      cqC (K ∪ L)ᶜ
        (aHe _ 4 3 2 (by simp) (by simp) z)
        (aHe _ 1 2 3 (by simp) (by simp) phi) := by
    rw [b4b]
    simp only [aHe]
    rw [g5w]
    congr 2
    apply Subtype.ext
    change (a8l (aPl U V)).f 1
      ((bwN U V).f 1 p) = aDe (K ∪ L)ᶜ 1 2 z.val phi.val
    rw [hz, ← hb]
    exact smA U K V L 1 2 c hc b
  rw [← hs]
  have he := slI U V hU hV hcover 0 s p rfl (-a) hp
  refine he.trans ?_
  change aHe _ 1 0 0 (by simp) (by simp) (-a) =
    -aHe _ 1 0 0 (by simp) (by simp) a
  exact map_neg
    ((((zY ↥(U ∩ V)).sc' 1 0 0).moduleCatLeftHomologyData.π ≫
      ((zY ↥(U ∩ V)).sc' 1 0 0).moduleCatHomologyIso.inv ≫
      ((zY ↥(U ∩ V)).homologyIsoSc' 1 0 0 (by simp) (by simp)).inv).hom) a
theorem aeS2
    (U K V L : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hK : IsClosed K) (hL : IsClosed L) (hKU : K ⊆ U) (hLV : L ⊆ V)
    (hcover : U ∪ V = univ)
    (z : aiG (K ∪ L) 3)
    (phi : aRE (K ∪ L) 2) :
    cNk U V hU hV hcover 0
        (cqC (K ∪ L)ᶜ z phi) =
      -cxQ ((Subtype.val : ↥(U ∩ V) → X) ⁻¹' (K ∩ L)ᶜ)
        ((c6W (K ∩ L) (U ∩ V) (hK.inter hL)
          (hU.inter hV) (inter_subset_inter hKU hLV) 3).inv
            (ahH
              (inter_subset_left.trans subset_union_left : K ∩ L ⊆ K ∪ L) 3 z))
        (homologyMap (ao1 (bpP (K ∩ L) (U ∩ V))) 3
          (bN5 K L hK hL 2 phi)) := by
  obtain ⟨c, hc, hdc, nKI, alR⟩ := smD
    (cXT U K V L) (smp U K V L hU hK hV hL)
    (smq U K V L hKU hLV) (K ∪ L)ᶜ z
  obtain ⟨e8s, jw⟩ := cNP
    (atd (K ∪ L)) 1 2 3 (by simp) (by simp) phi
  obtain ⟨b, gamma, hb, kN, fq⟩ := skP
    K L hK hL 2 e8s.val e8s.property
  let zc : LinearMap.ker ((ahz (K ∪ L)ᶜ).sc' 4 3 2).g.hom :=
    ⟨(agk (K ∪ L)ᶜ).f 3 c, nKI⟩
  let gc : LinearMap.ker ((atd (K ∩ L)).sc' 2 3 4).g.hom :=
    ⟨gamma, kN⟩
  let f := aP0
    (inter_subset_left.trans subset_union_left : K ∩ L ⊆ K ∪ L)
  let zi := bN3
    ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.down Nat) 4 3 2).map f) zc
  have hzi : zi.val = (agk (K ∩ L)ᶜ).f 3 c :=
    congrArg (fun f => f.f 3 c) (bBa
      (inter_subset_left.trans subset_union_left : K ∩ L ⊆ K ∪ L))
  have nKJ : ahH
      (inter_subset_left.trans subset_union_left : K ∩ L ⊆ K ∪ L) 3 z =
      aHe (ahz (K ∩ L)ᶜ)
        4 3 2 (by simp) (by simp) zi := by
    rw [← alR]
    exact b4b f 4 3 2 (by simp) (by simp) zc
  have hdelta : bN5 K L hK hL 2 phi =
      aHe (atd (K ∩ L))
        2 3 4 (by simp) (by simp) gc := by
    rw [← jw]
    exact slG K L hK hL 1 e8s b hb gc fq
  rw [nKJ, hdelta]
  rw [aeT0 (U ∩ V) (K ∩ L) (hU.inter hV)
    (hK.inter hL) (inter_subset_inter hKU hLV) c
    (dLR U K V L 3 hc)
    (gke
      (compl_subset_compl.mpr (inter_subset_left.trans subset_union_left)) 2 hdc) zi hzi gc]
  rw [← alR, ← jw]
  exact aeUi
    U K V L hU hV hcover c hc hdc zc rfl e8s b hb gc fq
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {X : Type u} [Qc X] [T2Space X] [RegularSpace X]
variable (hD : ∀ L : Set X, Ql L → aTK L 3)
  (omega : ∀ x : X, aiG ({x} : Set X) 3)
  (hlocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ b : aiG U 3,
      ∀ y : X, ∀ hy : y ∈ U,
        ahH (singleton_subset_iff.mpr hy) 3 b = omega y)
private def jdc (K : Compacts X) :
    aRE (K : Set X) 1 ⟶ ayQ X 2 :=
  ModuleCat.ofHom (djn (K : Set X)ᶜ
    (aBO hD omega K hlocal))
private def jdd (K : Compacts X) :
    aRE (K : Set X) 2 ⟶ ayQ X 1 :=
  ModuleCat.ofHom (cqC (K : Set X)ᶜ
    (aBO hD omega K hlocal))
private def jde (K : Compacts X) :
    aRE (K : Set X) 3 ⟶ ayQ X 0 :=
  ModuleCat.ofHom (cxQ (K : Set X)ᶜ
    (aBO hD omega K hlocal))
private theorem slZ {K L : Compacts X} (hKL : K ≤ L) :
    arR (show (K : Set X) ⊆ (L : Set X) from fun x hx =>
      @hKL x hx) 1 ≫ jdc hD omega hlocal L =
      jdc hD omega hlocal K := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro phi
  change djn (L : Set X)ᶜ
      (aBO hD omega L hlocal)
        (arR hKL 1 phi) =
    djn (K : Set X)ᶜ
      (aBO hD omega K hlocal) phi
  rw [slY (fun x hx => hKL hx)]
  rw [fBZ hD omega hlocal hKL]
private theorem sl0 {K L : Compacts X} (hKL : K ≤ L) :
    arR (show (K : Set X) ⊆ (L : Set X) from fun x hx =>
      @hKL x hx) 2 ≫ jdd hD omega hlocal L =
      jdd hD omega hlocal K := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro phi
  change cqC (L : Set X)ᶜ
      (aBO hD omega L hlocal)
        (arR hKL 2 phi) =
    cqC (K : Set X)ᶜ
      (aBO hD omega K hlocal) phi
  rw [slP (fun x hx => hKL hx)]
  rw [fBZ hD omega hlocal hKL]
private theorem sl3 {K L : Compacts X} (hKL : K ≤ L) :
    arR (show (K : Set X) ⊆ (L : Set X) from fun x hx =>
      @hKL x hx) 3 ≫ jde hD omega hlocal L =
      jde hD omega hlocal K := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro phi
  change cxQ (L : Set X)ᶜ
      (aBO hD omega L hlocal)
        (arR hKL 3 phi) =
    cxQ (K : Set X)ᶜ
      (aBO hD omega K hlocal) phi
  rw [aeTg (fun x hx => hKL hx)]
  rw [fBZ hD omega hlocal hKL]
def bJW :
    a6e X 1 ⟶ ayQ X 2 :=
  g5g 1 (ayQ X 2)
    (jdc hD omega hlocal)
    (fun K L hKL => slZ hD omega hlocal (K := K) (L := L) hKL)
def a7q :
    a6e X 2 ⟶ ayQ X 1 :=
  g5g 2 (ayQ X 1)
    (jdd hD omega hlocal)
    (fun K L hKL => sl0 hD omega hlocal (K := K) (L := L) hKL)
def beP :
    a6e X 3 ⟶ ayQ X 0 :=
  g5g 3 (ayQ X 0)
    (jde hD omega hlocal)
    (fun K L hKL => sl3 hD omega hlocal (K := K) (L := L) hKL)
@[reassoc (attr := simp)]
theorem slW (K : Compacts X) :
    aJr K 1 ≫
        bJW hD omega hlocal =
      jdc hD omega hlocal K :=
  jcX 1 (ayQ X 2)
    (jdc hD omega hlocal)
    (fun K L hKL => slZ hD omega hlocal (K := K) (L := L) hKL) K
@[reassoc (attr := simp)]
theorem nJM (K : Compacts X) :
    aJr K 2 ≫
        a7q hD omega hlocal =
      jdd hD omega hlocal K :=
  jcX 2 (ayQ X 1)
    (jdd hD omega hlocal)
    (fun K L hKL => sl0 hD omega hlocal (K := K) (L := L) hKL) K
@[reassoc (attr := simp)]
theorem sla (K : Compacts X) :
    aJr K 3 ≫
        beP hD omega hlocal =
      jde hD omega hlocal K :=
  jcX 3 (ayQ X 0)
    (jde hD omega hlocal)
    (fun K L hKL => sl3 hD omega hlocal (K := K) (L := L) hKL) K
end Poincare.Topology
end
end
section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits HomologicalComplex Metric Set TopologicalSpace
namespace Poincare.Topology
def fBW (r : Real) :
    Compacts (Qa Real (Fin 3)) :=
  ⟨closedBall 0 r, isCompact_closedBall 0 r⟩
set_option maxHeartbeats 1000000 in
theorem skA
    (r R : Real) (hr : 0 ≤ r) (hrR : r ≤ R) (q : Nat) :
    IsIso (arR
      (closedBall_subset_closedBall hrR :
        closedBall (0 : Qa Real (Fin 3)) r ⊆ closedBall 0 R) q) := by
  let h0r : ({0} : Set (Qa Real (Fin 3))) ⊆ closedBall 0 r :=
    singleton_subset_iff.mpr (mem_closedBall_self hr)
  let f := aP0
    (closedBall_subset_closedBall hrR :
      closedBall (0 : Qa Real (Fin 3)) r ⊆ closedBall 0 R)
  let g := aP0 h0r
  let : QuasiIso g := nJq
    (closedBall 0 r) (isCompact_closedBall 0 r) (convex_closedBall 0 r) 0
      (mem_closedBall_self hr)
  have hfg : QuasiIso (f ≫ g) := by
    rw [show f ≫ g = aP0
      (h0r.trans (closedBall_subset_closedBall hrR)) from dwI _ _]
    exact nJq
      (closedBall 0 R) (isCompact_closedBall 0 R) (convex_closedBall 0 R) 0
        (mem_closedBall_self (hr.trans hrR))
  let : QuasiIso (f ≫ g) := hfg
  have hf : QuasiIso f := quasiIso_of_comp_right f g
  let : QuasiIso (ao1 f) := skB _ _ f hf
  change IsIso (homologyMap (ao1 f) q)
  infer_instance
set_option maxHeartbeats 1000000 in
theorem skC
    (r : Real) (hr : 0 ≤ r) (q : Nat) :
    IsIso (aJr (fBW r) q) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨P, hrP, a35⟩ := (nJr a).mp ha
    obtain ⟨R, hrR, hPR⟩ := P.isCompact.isBounded.subset_closedBall_lt r
      (0 : Qa Real (Fin 3))
    let Q := fBW R
    have hPQ : P ≤ Q := hPR
    have hrQ : fBW r ≤ Q := closedBall_subset_closedBall hrR.le
    let := skA r R hr hrR.le q
    have hinj : Function.Injective (arR hrQ q) :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    apply (injective_iff_map_eq_zero _).mp hinj a
    have he := congrArg (fun f => f a)
      (c6T hrP hPQ q)
    change arR hPQ q
      (arR hrP q a) =
        arR hrQ q a at he
    rw [a35, map_zero] at he
    exact he.symm
  · intro a
    obtain ⟨K, b, hb⟩ := kEw q a
    obtain ⟨R, hrR, hKR⟩ := K.isCompact.isBounded.subset_closedBall_lt r
      (0 : Qa Real (Fin 3))
    let Q := fBW R
    have hKQ : K ≤ Q := hKR
    have hrQ : fBW r ≤ Q := closedBall_subset_closedBall hrR.le
    let := skA r R hr hrR.le q
    obtain ⟨b', hb'⟩ := (ModuleCat.epi_iff_surjective
      (arR hrQ q)).mp inferInstance
        (arR hKQ q b)
    refine ⟨b', ?_⟩
    calc
      aJr (fBW r) q b' =
          aJr Q q
            (arR hrQ q b') :=
        (congrArg (fun f => f b')
          (emg hrQ q)).symm
      _ = aJr Q q
            (arR hKQ q b) := congrArg _ hb'
      _ = aJr K q b :=
        congrArg (fun f => f b) (emg hKQ q)
      _ = a := hb
set_option maxHeartbeats 1000000 in
theorem skD
    (q : Nat) (hq : q ≠ 3) :
    IsZero (a6e (Qa Real (Fin 3)) q) := by
  let := skC 1 (by norm_num) q
  exact (aeQV 1 (by norm_num) q hq).of_iso
    (asIso (aJr (fBW 1) q)).symm
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {X : Type u} [Qc X]
theorem aeSS
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    Epi (b39 U V 0) := by
  let A := bKC U V
  let B := bKD U V
  let S := dgs A B
  let hS := dH5 A B
  let : Epi ((bwN A B).f 0) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS 0).epi_g
  let : Epi (HomologicalComplex.homologyMap (bwN A B) 0) :=
    HomologicalComplex.epi_homologyMap_of_epi_of_not_rel
      (bwN A B) 0 (by
        intro j hj
        simp [ComplexShape.down] at hj)
  let : Epi (HomologicalComplex.homologyMap (bwN A B) 0 ≫
      (dwG U V hU hV 0).hom) := by
    infer_instance
  exact epi_of_epi_fac (eGx U V hU hV 0)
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
  [T2Space X] [T2Space Y] [RegularSpace X] [RegularSpace Y]
theorem gkf
    (hDX : ∀ L : Set X, Ql L → aTK L 3)
    (hDY : ∀ L : Set Y, Ql L → aTK L 3)
    (aln : ∀ x : X, aiG ({x} : Set X) 3)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (avN : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ b : aiG U 3,
        ∀ y : X, ∀ hy : y ∈ U,
          ahH (singleton_subset_iff.mpr hy) 3 b = aln y)
    (alY : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∃ b : aiG U 3,
        ∀ z : Y, ∀ hz : z ∈ U,
          ahH (singleton_subset_iff.mpr hz) 3 b = ade z)
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (hpoint : ∀ x : X,
      homologyMap (aFZ f hf.injective ({x} : Set X)) 3
        (aln x) =
      ahH
        (show f '' ({x} : Set X) ⊆ ({f x} : Set Y) from by
          rintro y ⟨z, rfl, rfl⟩
          rfl) 3 (ade (f x)))
    (K : Compacts X) :
    homologyMap (aFZ f hf.injective (K : Set X)) 3
        (aBO hDX aln K avN) =
      aBO hDY ade (K.map f f.continuous) alY := by
  apply sub_eq_zero.mp
  apply hDY ((K.map f f.continuous : Compacts Y) : Set Y)
    (K.isCompact.image f.continuous)
  intro y hy
  change y ∈ f '' (K : Set X) at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [map_sub]
  have bHA : ({x} : Set X) ⊆ (K : Set X) := singleton_subset_iff.mpr hx
  have hnat := jcV f hf.injective bHA
  have eml := congrArg (fun g => homologyMap g 3) hnat
  rw [homologyMap_comp, homologyMap_comp] at eml
  have hleft := congrArg (fun g => g (aBO hDX aln K avN)) eml
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hleft
  change ahH (image_mono bHA) 3
      (homologyMap (aFZ f hf.injective (K : Set X)) 3
        (aBO hDX aln K avN)) =
    homologyMap (aFZ f hf.injective ({x} : Set X)) 3
      (ahH bHA 3
        (aBO hDX aln K avN)) at hleft
  rw [g1J hDX aln K avN x hx,
    hpoint x] at hleft
  have himage : f '' ({x} : Set X) ⊆ ({f x} : Set Y) := by
    rintro z ⟨w, rfl, rfl⟩
    rfl
  have ano : ({f x} : Set Y) ⊆ f '' ({x} : Set X) := by
    intro z hz
    rw [mem_singleton_iff] at hz
    exact ⟨x, mem_singleton x, hz.symm⟩
  have bxs := congrArg
    (fun a => ahH ano 3 a) hleft
  rw [bVv,
    bVv] at bxs
  have aeVd : (singleton_subset_iff.mpr ⟨x, hx, rfl⟩ :
      ({f x} : Set Y) ⊆ f '' (K : Set X)) = ano.trans (image_mono bHA) :=
    Subsingleton.elim _ _
  have hrefl : Set.Subset.refl ({f x} : Set Y) = ano.trans himage :=
    Subsingleton.elim _ _
  rw [← aeVd, ← hrefl] at bxs
  have aeVe :
      ahH (Set.Subset.refl ({f x} : Set Y)) 3 =
        𝟙 (aiG ({f x} : Set Y) 3) := by
    change homologyMap (aP0 (Set.Subset.refl ({f x} : Set Y))) 3 = _
    have hs : aP0 (Set.Subset.refl ({f x} : Set Y)) =
        𝟙 (bpK ({f x} : Set Y)) := by
      apply (cancel_epi (agk ({f x} : Set Y)ᶜ)).mp
      rw [bBa, Category.comp_id]
    rw [hs, homologyMap_id]
  rw [aeVe, ModuleCat.id_apply] at bxs
  have fO :
      ahH
          (singleton_subset_iff.mpr (show f x ∈ ((K.map f f.continuous : Compacts Y) : Set Y) from
            ⟨x, hx, rfl⟩)) 3
          (homologyMap (aFZ f hf.injective (K : Set X)) 3
            (aBO hDX aln K avN)) = ade (f x) := by
    exact bxs
  rw [fO]
  have nKV : f x ∈ ((K.map f f.continuous : Compacts Y) : Set Y) := ⟨x, hx, rfl⟩
  change ade (f x) -
      ahH (singleton_subset_iff.mpr nKV) 3
        (aBO hDY ade (K.map f f.continuous) alY) = 0
  have hspec := g1J hDY ade
    (K.map f f.continuous) alY (f x) nKV
  have aeVf :
      ahH (singleton_subset_iff.mpr nKV) 3
          (aBO hDY ade (K.map f f.continuous) alY) =
        ade (f x) := by
    convert hspec using 1
  rw [aeVf, sub_self]
end Poincare.Topology
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Function Filter Topology
open scoped ENNReal ContDiff BigOperators
namespace Poincare.Analysis.Elliptic
open Iteration Sobolev.Weak
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
private theorem sak {O : Set E} {u ψ : E → ℝ}
    (hu : ∀ K, Ql K → K ⊆ O → MemLp u 2 (volume.restrict K))
    (hψ : Qr ψ) (hψc : Qm ψ) (hψO : tsupport ψ ⊆ O) :
    Integrable (fun x => u x * ψ x) (volume.restrict O) := by
  let : IsFiniteMeasure (volume.restrict (tsupport ψ)) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hψc.measure_lt_top (μ := volume)⟩
  have huK : IntegrableOn u (tsupport ψ) :=
    (hu (tsupport ψ) hψc hψO).integrable (by norm_num)
  have hprod := huK.mul_continuousOn hψ.continuousOn hψc
  exact (hprod.integrable_of_forall_notMem_eq_zero
    (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])).integrableOn
theorem ad58 [NeZero n]
    {O : Set E} (hO : IsOpen O)
    (A : E → Matrix (Fin n) (Fin n) ℝ) (u : E → ℝ) (p : Fin n → E → ℝ)
    (hA : ∀ i j, Qh ℝ ∞ (fun x => A x i j) O)
    (hsymm : ∀ x ∈ O, ∀ i j, A x i j = A x j i)
    (hu : ∀ K, Ql K → K ⊆ O → MemLp u 2 (volume.restrict K))
    (hp : ∀ i K, Ql K → K ⊆ O → MemLp (p i) 2 (volume.restrict K))
    (hpartial : ∀ i, aaK i (p i) u O)
    (hadj : ∀ φ : E → ℝ, Qt ℝ ∞ φ → Qm φ → tsupport φ ⊆ O →
      (∫ x in O, u x * ∑ i, fderiv ℝ
        (fun y => ∑ j, A y i j * fderiv ℝ φ y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1)) = 0) :
    ∀ φ : E → ℝ, Qt ℝ ∞ φ → Qm φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i, ∑ j, A x i j * p j x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = 0 := by
  intro φ hφ hφc hφO
  let ψ : Fin n → E → ℝ := fun i x => ∑ j, A x i j * aeK j φ x
  have hψ (i : Fin n) : Qt ℝ ∞ (ψ i) := by
    apply ContDiff.sum
    intro j _
    simpa only [mul_comm] using g3c hO (aF7 hφ j)
      (hA i j) ((eIm j φ).trans hφO)
  have sal (i : Fin n) : tsupport (ψ i) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_contra hxφ
    apply hx
    change (∑ j, A x i j * aeK j φ x) = 0
    apply Finset.sum_eq_zero
    intro j _
    rw [image_eq_zero_of_notMem_tsupport
      (fun h => hxφ (eIm j φ h)), mul_zero]
  have hψc (i : Fin n) : Qm (ψ i) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) (sal i)
  have hψO (i : Fin n) : tsupport (ψ i) ⊆ O := (sal i).trans hφO
  have hleft (i : Fin n) : Integrable (fun x => u x * aeK i (ψ i) x)
      (volume.restrict O) :=
    sak hu (aF7 (hψ i) i).continuous
      (eIl (hψc i) i) ((eIm i (ψ i)).trans (hψO i))
  have hright (i : Fin n) : Integrable (fun x => p i x * ψ i x) (volume.restrict O) :=
    sak (hp i) (hψ i).continuous (hψc i) (hψO i)
  have b96 (i : Fin n) : (∫ x in O, u x * aeK i (ψ i) x) =
      -(∫ x in O, p i x * ψ i x) :=
    hpartial i (ψ i) (hψ i) (hψc i) (hψO i)
  have hzero := hadj φ hφ hφc hφO
  change (∫ x in O, u x * ∑ i, aeK i (ψ i) x) = 0 at hzero
  simp_rw [Finset.mul_sum] at hzero
  rw [integral_finsetSum Finset.univ (fun i _ => hleft i)] at hzero
  simp_rw [b96] at hzero
  rw [Finset.sum_neg_distrib] at hzero
  have aqc : (∫ x in O, ∑ i, p i x * ψ i x) = 0 := by
    rw [integral_finsetSum Finset.univ (fun i _ => hright i)]
    exact neg_eq_zero.mp hzero
  calc
    (∫ x in O, ∑ i, ∑ j, A x i j * p j x *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in O, ∑ i, p i x * ψ i x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
      dsimp only [ψ, aeK]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hsymm x hx j i]
      ring
    _ = 0 := aqc
theorem sVr (hn : 0 < n)
    {O : Set E} (hO : IsOpen O) (A : E → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, Qh ℝ ∞ (fun x => A x i j) O)
    (hpos : ∀ x ∈ O, (A x).PosDef)
    (u : E → ℝ) (hu : Qf u O) (p : Fin n → E → ℝ)
    (enB : ∀ K, Ql K → K ⊆ O → MemLp u 2 (volume.restrict K))
    (hp : ∀ i K, Ql K → K ⊆ O → MemLp (p i) 2 (volume.restrict K))
    (hpartial : ∀ i φ, Qt ℝ ∞ φ → Qm φ → tsupport φ ⊆ O →
      (∫ x in O, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        -(∫ x in O, p i x * φ x))
    (hadj : ∀ φ : E → ℝ, Qt ℝ ∞ φ → Qm φ → tsupport φ ⊆ O →
      (∫ x in O, u x * ∑ i, fderiv ℝ
        (fun y => ∑ j, A y i j * fderiv ℝ φ y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1)) = 0) :
    Qh ℝ ∞ u O := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hsymm : ∀ x ∈ O, ∀ i j, A x i j = A x j i := by
    intro x hx i j
    simpa using (hpos x hx).isHermitian.apply j i
  have heq := ad58 hO A u p hA hsymm enB hp hpartial hadj
  obtain ⟨U, hU, hUu⟩ := jhb hn hO A (fun _ => 0) u p
    hA hpos contDiffOn_const enB hp hpartial (by
      intro φ hφ hφc hφO
      simpa only [zero_mul, integral_zero] using heq φ hφ hφc hφO)
  have heqOn := Measure.eqOn_open_of_ae_eq hUu hO hU.continuousOn hu
  exact hU.congr fun x hx => (heqOn hx).symm
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators InnerProductSpace
namespace Poincare.Analysis.Elliptic
def c6H {d : ℕ} {O : Set (Qa ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict O)] (hO : IsOpen O)
    {u : Qa ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hu : Jc L u O) (i : Fin d) : Lp ℝ 2 (volume.restrict O) :=
  ((Poincare.Analysis.Sobolev.Weak.b0L hO hu
    (EuclideanSpace.single i 1)).mono_exponent (p := 2) le_top).toLp _
theorem sdx {d : ℕ} {O : Set (Qa ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict O)] (hO : IsOpen O)
    {u : Qa ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hu : Jc L u O) (i : Fin d) :
    c6H hO hu i =ᵐ[volume.restrict O]
      fun x => fderiv ℝ u x (EuclideanSpace.single i 1) :=
  MemLp.coeFn_toLp _
theorem nEB
    {X : Type*} [Qo X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ x, (f x - g x) ^ 2 ∂μ := by
  rw [← MemLp.toLp_sub hf hg, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hf.sub hg).coeFn_toLp] with x hx
  rw [hx]
  simp only [Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
theorem aenf
    {X : Type*} [Qo X] {μ : Measure X} {U O : Set X}
    (hU : Qz U) (hO : Qz O) (hUO : U ⊆ O)
    {f g energy : X → ℝ}
    (hf : MemLp f 2 (μ.restrict U)) (hg : MemLp g 2 (μ.restrict U))
    (he : IntegrableOn energy O μ)
    (he0 : ∀ x ∈ O, 0 ≤ energy x)
    (hbound : ∀ x ∈ U, (f x - g x) ^ 2 ≤ energy x) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 ≤ ∫ x in O, energy x ∂μ := by
  rw [nEB]
  have hsq : IntegrableOn (fun x => (f x - g x) ^ 2) U μ := by
    have heq : (fun x => (f x - g x) ^ 2) = (f - g) * (f - g) := by
      funext x
      simp only [pow_two, Pi.mul_apply, Pi.sub_apply]
    rw [IntegrableOn, heq]
    exact (hf.sub hg).integrable_mul (hf.sub hg)
  refine (setIntegral_mono_on hsq (he.mono_set hUO) hU hbound).trans ?_
  apply setIntegral_mono_set he
  · filter_upwards [ae_restrict_mem hO] with x hx
    exact he0 x hx
  · exact Eventually.of_forall hUO
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open Poincare.Analysis.Sobolev.aOi
open Poincare.Analysis.Elliptic.Iteration
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem aenu
    {Ω V W : Set E} (B : apg d Ω)
    (hV : IsOpen V) (hVc : Ql (closure V)) (hVΩ : closure V ⊆ Ω)
    (hW : IsOpen W) (hWc : Ql (closure W)) (hWV : closure W ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : E → ℝ}, Qt ℝ ∞ u →
      MemLp f 2 (volume.restrict V) →
      (∀ φ : E → ℝ, Qt ℝ ∞ φ → Qm φ → tsupport φ ⊆ V →
        (∫ x in V, B.aT5 u φ x) = ∫ x in V, f x * φ x) →
      (∫ x in W, ∑ k : Fin d, ∑ i : Fin d, (aeK k (aeK i u) x) ^ 2) ≤
        C * ((∫ x in V, u x ^ 2) + ∫ x in V, f x ^ 2) := by
  obtain ⟨U, hU, hWU, hUV⟩ := hWc.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hWV)
  have hUc : Ql (closure U) :=
    hVc.of_isClosed_subset isClosed_closure (hUV.trans subset_closure)
  have hUΩ : closure U ⊆ Ω := hUV.trans (subset_closure.trans hVΩ)
  obtain ⟨H, hH, bpX⟩ := aenv
    B hU hUc hUΩ hW hWc hWU
  obtain ⟨G, hG, a1t⟩ := sdE
    B hV (subset_closure.trans hVΩ) hU hUc hUV
  refine ⟨H * (G + 1), mul_nonneg hH (by positivity), ?_⟩
  intro u f hu hf heq
  have hum : MemLp u 2 (volume.restrict V) :=
    (d1Y hu.continuous hVc).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have hfU := hf.mono_measure (Measure.restrict_mono (subset_closure.trans hUV) le_rfl)
  have fb7 := aenw B hU (subset_closure.trans hUV) heq
  have kJ := bpX hu hfU fb7
  have fO := a1t hu hum hf heq
  have sdF : (∫ x in U, u x ^ 2) ≤ ∫ x in V, u x ^ 2 :=
    setIntegral_mono_set hum.integrable_sq
      (Eventually.of_forall (fun x => sq_nonneg (u x)))
      (Eventually.of_forall (subset_closure.trans hUV))
  have aenx : (∫ x in U, f x ^ 2) ≤ ∫ x in V, f x ^ 2 :=
    setIntegral_mono_set hf.integrable_sq
      (Eventually.of_forall (fun x => sq_nonneg (f x)))
      (Eventually.of_forall (subset_closure.trans hUV))
  apply kJ.trans
  calc
    _ ≤ H * (G * ((∫ x in V, u x ^ 2) + ∫ x in V, f x ^ 2) +
        (∫ x in V, u x ^ 2) + ∫ x in V, f x ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hH
      exact add_le_add (add_le_add fO sdF) aenx
    _ = _ := by ring
theorem aeny
    {Ω V W : Set E} (B : apg d Ω)
    (hV : IsOpen V) (hVc : Ql (closure V)) (hVΩ : closure V ⊆ Ω)
    (hW : IsOpen W) (hWc : Ql (closure W)) (hWV : closure W ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : E → ℝ}, Qt ℝ ∞ u →
      MemLp f 2 (volume.restrict V) →
      (∀ φ : E → ℝ, Qt ℝ ∞ φ → Qm φ → tsupport φ ⊆ V →
        (∫ x in V, B.aT5 u φ x) = ∫ x in V, f x * φ x) →
      ((∫ x in W, u x ^ 2) +
        (∫ x in W, ∑ i : Fin d, (aeK i u x) ^ 2) +
        (∫ x in W, ∑ k : Fin d, ∑ i : Fin d, (aeK k (aeK i u) x) ^ 2)) ≤
        C * ((∫ x in V, u x ^ 2) + ∫ x in V, f x ^ 2) := by
  obtain ⟨H, hH, bpX⟩ := aenu B hV hVc hVΩ hW hWc hWV
  obtain ⟨G, hG, a1t⟩ := sdE
    B hV (subset_closure.trans hVΩ) hW hWc hWV
  refine ⟨1 + G + H, by positivity, ?_⟩
  intro u f hu hf heq
  have hum : MemLp u 2 (volume.restrict V) :=
    (d1Y hu.continuous hVc).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have sdF : (∫ x in W, u x ^ 2) ≤ ∫ x in V, u x ^ 2 :=
    setIntegral_mono_set hum.integrable_sq
      (Eventually.of_forall (fun x => sq_nonneg (u x)))
      (Eventually.of_forall (subset_closure.trans hWV))
  have bZQ : 0 ≤ ∫ x in V, f x ^ 2 := integral_nonneg (fun x => sq_nonneg (f x))
  have fO := a1t hu hum hf heq
  have kJ := bpX hu hf heq
  dsimp [aeK] at kJ ⊢
  nlinarith
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
namespace Poincare.ODE
open Set Filter
open scoped ContDiff _root_.Topology
variable {E : Type*} [Qk E] [Qq ℝ E]
theorem nFX
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {F : ℝ → E → E} {γ₁ γ₂ : ℝ → E}
    (h₁ : ∀ t ∈ Icc a c, Qp γ₁ (F t (γ₁ t)) (Icc a c) t)
    (h₂ : ∀ t ∈ Icc c b, Qp γ₂ (F t (γ₂ t)) (Icc c b) t)
    (hjoin : γ₂ c = γ₁ c) :
    ∀ t ∈ Icc a b, Qp
      (fun s => if s ≤ c then γ₁ s else γ₂ s)
      (F t (if t ≤ c then γ₁ t else γ₂ t)) (Icc a b) t := by
  let γ : ℝ → E := fun t => if t ≤ c then γ₁ t else γ₂ t
  change ∀ t ∈ Icc a b, Qp γ (F t (γ t)) (Icc a b) t
  intro t ht
  rcases lt_trichotomy t c with htc | he | hct
  · have hval : γ t = γ₁ t := if_pos htc.le
    have hset : (Icc a c : Set ℝ) =ᶠ[𝓝 t] Icc a b := by
      rw [Filter.eventuallyEq_set]
      filter_upwards [isOpen_Iio.mem_nhds htc] with s hs
      exact ⟨fun h => ⟨h.1, h.2.trans hcb⟩, fun h => ⟨h.1, hs.le⟩⟩
    have heq : γ =ᶠ[𝓝[Icc a b] t] γ₁ := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds htc)] with s hs
      exact if_pos hs.le
    rw [hval]
    exact ((h₁ t ⟨ht.1, htc.le⟩).congr_set hset).congr_of_eventuallyEq heq hval
  · subst t
    have hval : γ c = γ₁ c := if_pos le_rfl
    have hleft : Qp γ (F c (γ c)) (Icc a c) c := by
      rw [hval]
      exact (h₁ c ⟨hac, le_rfl⟩).congr (fun s hs => if_pos hs.2) hval
    have hright : Qp γ (F c (γ c)) (Icc c b) c := by
      rw [hval, ← hjoin]
      refine (h₂ c ⟨le_rfl, hcb⟩).congr (fun s hs => ?_) (hval.trans hjoin.symm)
      by_cases hsc : s ≤ c
      · have he : s = c := le_antisymm hsc hs.1
        subst s
        exact hval.trans hjoin.symm
      · exact if_neg hsc
    simpa only [Icc_union_Icc_eq_Icc hac hcb] using hleft.union hright
  · have hval : γ t = γ₂ t := if_neg hct.not_ge
    have hset : (Icc c b : Set ℝ) =ᶠ[𝓝 t] Icc a b := by
      rw [Filter.eventuallyEq_set]
      filter_upwards [isOpen_Ioi.mem_nhds hct] with s hs
      exact ⟨fun h => ⟨hac.trans h.1, h.2⟩, fun h => ⟨hs.le, h.2⟩⟩
    have heq : γ =ᶠ[𝓝[Icc a b] t] γ₂ := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hct)] with s hs
      exact if_neg hs.not_ge
    rw [hval]
    exact ((h₂ t ⟨hct.le, ht.2⟩).congr_set hset).congr_of_eventuallyEq heq hval
theorem aexX [FiniteDimensional ℝ E]
    {U K : Set E} (hU : IsOpen U) (hK : Ql K) (hKU : K ⊆ U)
    {F : E → E} (hF : Qh ℝ ∞ F U) :
    ∃ δ > 0, ∀ x ∈ K, ∃ γ : ℝ → E, γ 0 = x ∧
      ∀ t ∈ Ioo (-δ) δ, γ t ∈ U ∧ Qi γ (F (γ t)) t := by
  let P : Set E → Prop := fun S => ∃ δ > 0, ∀ x ∈ S, ∃ γ : ℝ → E, γ 0 = x ∧
    ∀ t ∈ Ioo (-δ) δ, γ t ∈ U ∧ Qi γ (F (γ t)) t
  change P K
  refine hK.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨1, zero_lt_one, fun _ hx => False.elim hx⟩
  · rintro S T hST ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun x hx => h x (hST hx)⟩
  · rintro S T ⟨δ, hδ, hS⟩ ⟨ε, hε, hT⟩
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨γ, oC, hγ⟩ := hS x hx
      exact ⟨γ, oC, fun t ht => hγ t
        ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
          ht.2.trans_le (min_le_left _ _)⟩⟩
    · obtain ⟨γ, oC, hγ⟩ := hT x hx
      exact ⟨γ, oC, fun t ht => hγ t
        ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
          ht.2.trans_le (min_le_right _ _)⟩⟩
  · intro x hx
    obtain ⟨V, δ, Φ, hV, hxV, _, hδ, _, oC, hmaps, hderiv⟩ :=
      aOT.dNi hU hF (hKU hx)
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), δ, hδ, ?_⟩
    intro y hy
    exact ⟨fun t => Φ (y, t), oC y hy, fun t ht =>
      ⟨hmaps y hy t ht, hderiv y hy t ht⟩⟩
end Poincare.ODE
end
end
section
set_option autoImplicit true
namespace Poincare.ODE
open Set Metric Filter
open scoped _root_.Topology NNReal ContDiff
variable {E : Type*} [Qk E] [Qq ℝ E]
theorem aexD
    {F : E → E} {S : Set E} (hS : Ql S) (hF : Qf F S)
    {a b : ℝ} {γ : ℝ → E}
    (hmem : ∀ t ∈ Ioo a b, γ t ∈ S)
    (hγ : ∀ t ∈ Ioo a b, Qi γ (F (γ t)) t) :
    ∃ K : ℝ≥0, Jc K γ (Ioo a b) := by
  obtain ⟨K, hK, hbound⟩ :=
    (hS.image_of_continuousOn hF).isBounded.exists_pos_norm_le
  refine ⟨⟨K, hK.le⟩, (convex_Ioo a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t ht => (hγ t ht).hasDerivWithinAt) ?_⟩
  intro t ht
  exact_mod_cast hbound (F (γ t)) (mem_image_of_mem F (hmem t ht))
theorem aexE
    {F : E → E} {S : Set E} (hS : Ql S) (hF : Qf F S)
    {a b : ℝ} (hab : a < b) {γ : ℝ → E}
    (hmem : ∀ t ∈ Ioo a b, γ t ∈ S)
    (hγ : ∀ t ∈ Ioo a b, Qi γ (F (γ t)) t) :
    ∃ z ∈ S, Tendsto γ (𝓝[<] b) (𝓝 z) := by
  obtain ⟨K, hK⟩ := aexD hS hF hmem hγ
  have ahM : 𝓝[<] b ≤ 𝓟 (Ioo a b) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hab]
    exact inf_le_right
  have hc : Cauchy (𝓝[<] b) := cauchy_nhds.mono nhdsWithin_le_nhds
  apply hS.isComplete (map γ (𝓝[<] b)) (hc.map_of_le hK.uniformContinuousOn ahM)
  rw [le_principal_iff, mem_map]
  exact mem_of_superset (le_principal_iff.mp ahM) hmem
theorem sXA [FiniteDimensional ℝ E]
    {U S : Set E} (hU : IsOpen U) (hS : Ql S) (hSU : S ⊆ U)
    {F : E → E} (hF : Qh ℝ ∞ F U)
    {a b : ℝ} (hab : a < b) {γ : ℝ → E}
    (hmem : ∀ t ∈ Ioo a b, γ t ∈ S)
    (hγ : ∀ t ∈ Ioo a b, Qi γ (F (γ t)) t) :
    ∃ δ > 0, ∃ η : ℝ → E,
      EqOn η γ (Ioo a b) ∧ η b ∈ S ∧
      (∀ t ∈ Ioo a (b + δ), η t ∈ U) ∧
      (∀ t ∈ Ioo a (b + δ), Qi η (F (η t)) t) := by
  obtain ⟨z, hz, hlim⟩ := aexE hS
    (hF.continuousOn.mono hSU) hab hmem hγ
  obtain ⟨V, δ, Φ, _, hzV, _, hδ, _, oC, hmaps, an1⟩ :=
    aOT.dNi hU hF (hSU hz)
  let β : ℝ → E := fun t => Φ (z, t - b)
  have hβb : β b = z := by simpa [β] using oC z hzV
  have hβ : ∀ t ∈ Ioo (b - δ) (b + δ), Qi β (F (β t)) t := by
    intro t ht
    have htδ : t - b ∈ Ioo (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa [β, Function.comp_def] using
      (an1 z hzV (t - b) htδ).scomp t ((hasDerivAt_id t).sub_const b)
  let η : ℝ → E := fun t => if t < b then γ t else β t
  have hηb : η b = z := by simp [η, hβb]
  have b8W : EqOn η γ (Ioo a b) := fun t ht => if_pos ht.2
  have iJV : ∀ t ∈ Ioo a b, Qi η (F (η t)) t := by
    intro t ht
    have heq : η =ᶠ[𝓝 t] γ := by
      filter_upwards [isOpen_Iio.mem_nhds ht.2] with s hs
      exact if_pos hs
    rw [b8W ht]
    exact (hγ t ht).congr_of_eventuallyEq heq
  have mx6 : ∀ t ∈ Ioo b (b + δ), Qi η (F (η t)) t := by
    intro t ht
    have heq : η =ᶠ[𝓝 t] β := by
      filter_upwards [isOpen_Ioi.mem_nhds ht.1] with s hs
      exact if_neg (not_lt.mpr hs.le)
    rw [show η t = β t from if_neg (not_lt.mpr ht.1.le)]
    exact (hβ t ⟨by linarith [ht.1], ht.2⟩).congr_of_eventuallyEq heq
  have dN2 : Tendsto η (𝓝[<] b) (𝓝 z) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (if_pos ht).symm
  have hIoo : Ioo a b ∈ 𝓝[<] b := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hab]
    exact self_mem_nhdsWithin
  have hleft : Qp η (F z) (Iic b) b := by
    apply hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun t ht => (iJV t ht).differentiableAt.differentiableWithinAt)
    · change Tendsto η (𝓝[Ioo a b] b) (𝓝 (η b))
      rw [hηb, nhdsWithin_Ioo_eq_nhdsLT hab]
      exact dN2
    · exact hIoo
    · have hFz := hF.continuousOn.continuousAt (hU.mem_nhds (hSU hz))
      apply (hFz.tendsto.comp dN2).congr'
      filter_upwards [hIoo] with t ht
      exact (iJV t ht).deriv.symm
  have hright : Qp η (F z) (Ici b) b := by
    have hb := (hβ b ⟨by linarith, by linarith⟩).hasDerivWithinAt (s := Ici b)
    rw [hβb] at hb
    apply hb.congr
    · intro t ht
      exact if_neg (not_lt.mpr ht)
    · exact if_neg (lt_irrefl b)
  have hjoin : Qi η (F (η b)) b := by
    rw [hηb]
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  refine ⟨δ, hδ, η, b8W, by simpa only [hηb] using hz, ?_, ?_⟩
  · intro t ht
    by_cases htb : t < b
    · rw [b8W ⟨ht.1, htb⟩]
      exact hSU (hmem t ⟨ht.1, htb⟩)
    · change (if t < b then γ t else β t) ∈ U
      rw [if_neg htb]
      exact hmaps z hzV (t - b) ⟨by linarith, by linarith [ht.2]⟩
  · intro t ht
    rcases lt_trichotomy t b with htb | rfl | hbt
    · exact iJV t ⟨ht.1, htb⟩
    · exact hjoin
    · exact mx6 t ⟨hbt, ht.2⟩
end Poincare.ODE
end
section
set_option autoImplicit true
noncomputable section
namespace Poincare.ODE.aOT
open Set Filter
open scoped ContDiff _root_.Topology
private theorem aeEc
    {E F : Type*} [Qk E] [Qq ℝ E]
    [FiniteDimensional ℝ E] [Qk F] [Qq ℝ F]
    [FiniteDimensional ℝ F]
    {U : Set E} (hU : IsOpen U) {V : E → E} (hV : Qh ℝ ∞ V U)
    {p : E} (hp : p ∈ U) (A : (F × ℝ) ≃L[ℝ] E) (hA : A (0, 1) = V p) :
    ∃ e : Qs (F × ℝ) E,
      (0, 0) ∈ e.source ∧ e (0, 0) = p ∧ e.target ⊆ U ∧
      Qh ℝ ∞ e e.source ∧ Qh ℝ ∞ e.symm e.target ∧
      (∀ s, (s, 0) ∈ e.source → e (s, 0) = p + A (s, 0)) ∧
      ∀ s t, (s, t) ∈ e.source →
        Qi (fun r => e (s, r)) (V (e (s, t))) t := by
  obtain ⟨W, δ, Φ, hW, hpW, _, hδ, hΦ, oC, hmaps, hderiv⟩ :=
    dNi hU hV hp
  let B : F × ℝ → E × ℝ := fun z => (p + A (z.1, 0), z.2)
  let f : F × ℝ → E := fun z => Φ (B z)
  let D : Set (F × ℝ) := B ⁻¹' (W ×ˢ Ioo (-δ) δ)
  have hB : Qt ℝ ∞ B :=
    (contDiff_const.add (A.contDiff.comp (contDiff_fst.prodMk contDiff_const))).prodMk
      contDiff_snd
  have hD : IsOpen D := (hW.prod isOpen_Ioo).preimage hB.continuous
  have hA0 : A (0, 0) = 0 := map_zero A
  have h0D : (0, 0) ∈ D := by
    change (p + A (0, 0), (0 : ℝ)) ∈ W ×ˢ Ioo (-δ) δ
    rw [hA0, add_zero]
    exact ⟨hpW, by linarith, hδ⟩
  have hf : Qh ℝ ∞ f D := hΦ.comp hB.contDiffOn (fun _ h => h)
  have hf0 : Qv ℝ ∞ f (0, 0) := hf.contDiffAt (hD.mem_nhds h0D)
  have hfzero : f (0, 0) = p := by
    simpa [f, B, hA0] using oC p hpW
  have hleft : (fun s : F => f (s, 0)) =ᶠ[𝓝 0] (fun s => p + A (s, 0)) := by
    have ht : Tendsto (fun s : F => (s, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) := by
      exact (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [ht.eventually (hD.mem_nhds h0D)] with s hs
    exact oC _ hs.1
  have cNY : HasFDerivAt (fun s : F => f (s, 0))
      (A.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ F ℝ)) 0 :=
    ((A.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ F ℝ)).hasFDerivAt.const_add p)
      |>.congr_of_eventuallyEq hleft
  have cqI : Qi (fun t : ℝ => f (0, t)) (V p) 0 := by
    simpa [f, B, hA0, oC p hpW] using hderiv p hpW 0 h0D.2
  have hd : HasFDerivAt f A.toContinuousLinearMap (0, 0) := by
    have hdf := (hf0.differentiableAt (by simp)).hasFDerivAt
    have heq : fderiv ℝ f (0, 0) = A.toContinuousLinearMap := by
      apply ContinuousLinearMap.prod_ext
      · have hc : HasFDerivAt (fun s : F => f (s, 0))
            ((fderiv ℝ f (0, 0)).comp (ContinuousLinearMap.inl ℝ F ℝ)) 0 :=
          hdf.comp (f := fun s : F => (s, (0 : ℝ))) (0 : F)
            (hasFDerivAt_prodMk_left (0 : F) (0 : ℝ))
        exact hc.unique cNY
      · have he := (hdf.comp (0 : ℝ) (hasFDerivAt_prodMk_right (0 : F) (0 : ℝ))).unique
          cqI.hasFDerivAt
        rw [he]
        apply ContinuousLinearMap.ext
        intro t
        change t • V p = A (0, t)
        rw [← hA, ← map_smul]
        simp
    rwa [heq] at hdf
  let Q := hf0.toOpenPartialHomeomorph f hd (by simp)
  let N : Set (F × ℝ) := D ∩ (fderiv ℝ f) ⁻¹'
    range ((↑) : ((F × ℝ) ≃L[ℝ] E) → (F × ℝ) →L[ℝ] E)
  have hN : IsOpen N :=
    (hf.continuousOn_fderiv_of_isOpen hD (by simp)).isOpen_inter_preimage hD
      ContinuousLinearEquiv.isOpen
  have h0N : (0, 0) ∈ N := ⟨h0D, A, hd.fderiv.symm⟩
  let e := Q.restrOpen N hN
  have hsource : e.source ⊆ D := fun _ h => h.2.1
  have fBq : (e : F × ℝ → E) = f := rfl
  refine ⟨e, ⟨hf0.mem_toOpenPartialHomeomorph_source hd (by simp), h0N⟩,
    hfzero, ?_, hf.mono hsource, ?_, ?_, ?_⟩
  · intro y hy
    have hx := hsource (e.map_target hy)
    have hm := hmaps _ hx.1 _ hx.2
    change f (e.symm y) ∈ U at hm
    simpa only [← fBq, e.right_inv hy] using hm
  · intro y hy
    have hx := e.map_target hy
    obtain ⟨C, hC⟩ := hx.2.2
    have hfat := hf.contDiffAt (hD.mem_nhds (hsource hx))
    apply (e.contDiffAt_symm hy (f₀' := C) ?_ hfat).contDiffWithinAt
    rw [fBq, hC]
    exact (hfat.differentiableAt (by simp)).hasFDerivAt
  · intro s hs
    exact oC _ (hsource hs).1
  · intro s t hst
    exact hderiv _ (hsource hst).1 _ (hsource hst).2
private theorem aeEd
    (v : Qa ℝ (Fin 2)) (hv : v ≠ 0) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] Qa ℝ (Fin 2), A (0, 1) = v := by
  let w : Qa ℝ (Fin 2) := !₂[-v 1, v 0]
  let L : (ℝ × ℝ) →ₗ[ℝ] Qa ℝ (Fin 2) := {
    toFun := fun z => z.1 • w + z.2 • v
    map_add' := by intro a b; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
    map_smul' := by intro c a; simp [smul_add, mul_smul] }
  have hn : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    intro h
    apply hv
    ext i
    fin_cases i
    · change v 0 = 0
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 1)])
    · change v 1 = 0
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0)])
  have hker : ∀ z, L z = 0 → z = 0 := by
    rintro ⟨s, t⟩ hz
    have h0 := congrArg (fun x : Qa ℝ (Fin 2) => x 0) hz
    have h1 := congrArg (fun x : Qa ℝ (Fin 2) => x 1) hz
    change s * (-v 1) + t * v 0 = 0 at h0
    change s * v 0 + t * v 1 = 0 at h1
    have hs : s * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
      linear_combination v 0 * h1 - v 1 * h0
    have ht : t * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
      linear_combination v 0 * h0 + v 1 * h1
    exact Prod.ext ((mul_eq_zero.mp hs).resolve_right hn) ((mul_eq_zero.mp ht).resolve_right hn)
  have hi : Function.Injective L := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, hxy, sub_self]
  let A := (LinearEquiv.ofInjectiveOfFinrankEq L hi (by simp [Module.finrank_prod])).toContinuousLinearEquiv
  refine ⟨A, ?_⟩
  change L (0, 1) = v
  simp [L]
theorem aeEe
    {U : Set (Qa ℝ (Fin 2))} (hU : IsOpen U)
    {V : Qa ℝ (Fin 2) → Qa ℝ (Fin 2)}
    (hV : Qh ℝ ∞ V U) {p : Qa ℝ (Fin 2)}
    (hp : p ∈ U) (hne : V p ≠ 0) :
    ∃ e : Qs (ℝ × ℝ) (Qa ℝ (Fin 2)),
      (0, 0) ∈ e.source ∧ e (0, 0) = p ∧ e.target ⊆ U ∧
      Qh ℝ ∞ e e.source ∧ Qh ℝ ∞ e.symm e.target ∧
      ∀ s t, (s, t) ∈ e.source →
        Qi (fun r => e (s, r)) (V (e (s, t))) t := by
  obtain ⟨A, hA⟩ := aeEd (V p) hne
  obtain ⟨e, h0, he0, htarget, he, hi, _, ht⟩ :=
    aeEc hU hV hp A hA
  exact ⟨e, h0, he0, htarget, he, hi, ht⟩
end Poincare.ODE.aOT
end
end
section
set_option autoImplicit true
namespace Poincare.ODE
open Set Filter
open scoped ContDiff _root_.Topology
variable {E : Type*} [Qk E] [Qq ℝ E]
theorem qg3
    {F : E → E} {γ η : ℝ → E} {t : ℝ}
    (hF : Qv ℝ 1 F (γ t))
    (hγ : ∀ᶠ s in 𝓝 t, Qi γ (F (γ s)) s)
    (hη : ∀ᶠ s in 𝓝 t, Qi η (F (η s)) s)
    (heq : γ t = η t) : γ =ᶠ[𝓝 t] η := by
  obtain ⟨K, S, hS, zO⟩ := hF.exists_lipschitzOnWith
  have nvG : ∀ᶠ s in 𝓝 t, γ s ∈ S :=
    hγ.self_of_nhds.continuousAt.preimage_mem_nhds hS
  have aeKV : ∀ᶠ s in 𝓝 t, η s ∈ S :=
    hη.self_of_nhds.continuousAt.preimage_mem_nhds (heq ▸ hS)
  exact ODE_solution_unique_of_eventually (v := fun _ => F) (s := fun _ => S)
    (Eventually.of_forall (fun _ => zO)) (hγ.and nvG) (hη.and aeKV) heq
theorem dsG
    {F : E → E} {U : Set E} (hU : IsOpen U) (hF : Qh ℝ ∞ F U)
    {γ η : ℝ → E} {J : Set ℝ} (hJ : IsOpen J) (hconn : IsPreconnected J)
    (hγ : ∀ t ∈ J, γ t ∈ U ∧ Qi γ (F (γ t)) t)
    (hη : ∀ t ∈ J, η t ∈ U ∧ Qi η (F (η t)) t)
    {a : ℝ} (ha : a ∈ J) (heq : γ a = η a) : EqOn γ η J := by
  have hlocal (t : ℝ) (ht : t ∈ J) (he : γ t = η t) : γ =ᶠ[𝓝 t] η :=
    qg3
      ((hF.contDiffAt (hU.mem_nhds (hγ t ht).1)).of_le (by simp))
      (Filter.Eventually.mono (hJ.mem_nhds ht) fun s hs => (hγ s hs).2)
      (Filter.Eventually.mono (hJ.mem_nhds ht) fun s hs => (hη s hs).2) he
  let G : Set ℝ := {t | γ =ᶠ[𝓝 t] η}
  have hopen : IsOpen G := isOpen_setOfPred_eventually_nhds
  have hclosed : closure G ∩ J ⊆ G := by
    intro t ht
    have hfreq : ∃ᶠ s in 𝓝 t, s ∈ G := mem_closure_iff_frequently.mp ht.1
    apply hlocal t ht.2
    exact tendsto_nhds_unique_of_frequently_eq (hγ t ht.2).2.continuousAt
      (hη t ht.2).2.continuousAt (hfreq.mono fun s hs => hs.self_of_nhds)
  have hall := hconn.subset_of_closure_inter_subset hopen ⟨a, ha, hlocal a ha heq⟩ hclosed
  exact fun t ht => (hall ht).self_of_nhds
end Poincare.ODE
end
section
set_option autoImplicit true
open Set MeasureTheory Metric
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Canonical
theorem ad2L
    {n m k : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {C : Coefficients n} (hC : C.bv3 U)
    (aZT : C.elq U)
    {u : l9 n → ℝ} (hu : Qf u U)
    (hw : cg6 C u U) {z : l9 n} (hz : z ∈ U) :
    ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ U ∧
      aVb (ball z r) m k u := by
  obtain ⟨V, C', u', hV, hzV, hVU, hC', hpc, hbc, hcc, hu', huc,
    bHP, gLH, cZv, cyu, hw'⟩ := kBt hU hC hu hw hz
  have nAj : C'.bv3 V :=
    ⟨fun i j => (hC'.1 i j).mono (subset_univ V),
      fun i => (hC'.2.1 i).mono (subset_univ V), hC'.2.2.mono (subset_univ V)⟩
  have nAk : C'.elq V := by
    obtain ⟨κ, hκ, hell⟩ := aZT
    refine ⟨κ, hκ, ?_⟩
    intro y hy ξ
    simp_rw [bHP _ _ hy]
    exact hell y (hVU hy) ξ
  let ρ : ContDiffBump (0 : l9 n) :=
    { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  obtain ⟨r, hr, hrV, nQ, ε, B, hε, hB, zQ⟩ :=
    ad4h (k := k + 2 * m)
      hV nAj nAk hu'.continuousOn hw' hzV ρ.contDiff ρ.hasCompactSupport
  have bXd : ball z r ⊆ V := ball_subset_closedBall.trans hrV
  have ayH (φ : l9 n → ℝ) (hφ : Qt ℝ ∞ φ)
      (hφc : Qm φ) (hφr : tsupport φ ⊆ ball z r) :
      (∫ y, u' y * C'.adjoint φ y) = 0 := hw'.2 φ hφ hφc (hφr.trans bXd)
  have htime : aVb (ball z r) m k u' :=
    ad4i
      isOpen_ball hC' hpc hbc hcc nQ ayH
  have hueq : u' =ᵐ[volume.restrict (ball z r)] u := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact cyu (bXd hy)
  exact ⟨r, hr, hrV.trans hVU, htime.congr_ae hueq⟩
end Poincare.Analysis.acI.aq7.Interior
end
end
section
noncomputable section
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency false
open PoincareMT Filter
open scoped ContDiff Topology Manifold Bundle InnerProductSpace
namespace Poincare.Geometry.avP.aIX
private abbrev E (k : ℕ) := Qa ℝ (Fin k)
theorem jfo {m : ℕ}
    (g : RiemannianMetric (m + 1) (E (m + 1))) (p : E (m + 1))
    (L : E m →ₗ[ℝ] E (m + 1)) (hL : Function.Injective L)
    (N : E (m + 1)) (hN : g.inner p N N = 1)
    (hNT : ∀ a, g.inner p N (L a) = 0)
    (v w : E (m + 1)) (hw : ∀ a, g.inner p w (L a) = 0) :
    g.inner p v w = g.inner p v N * g.inner p w N := by
  let : Bundle.RiemannianBundle (Qb (𝓡 (m + 1)) : E (m + 1) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qk (Qb (𝓡 (m + 1)) p) := inferInstance
  let : InnerProductSpace ℝ (Qb (𝓡 (m + 1)) p) := inferInstance
  let : FiniteDimensional ℝ (Qb (𝓡 (m + 1)) p) :=
    inferInstanceAs (FiniteDimensional ℝ (E (m + 1)))
  let T : Submodule ℝ (Qb (𝓡 (m + 1)) p) := L.range
  have hdim : Module.finrank ℝ T + 1 =
      Module.finrank ℝ (Qb (𝓡 (m + 1)) p) := by
    change Module.finrank ℝ L.range + 1 = Module.finrank ℝ (E (m + 1))
    rw [LinearMap.finrank_range_of_inj hL]
    simp [E]
  have szc : N ∈ Tᗮ := by
    apply (Submodule.mem_orthogonal' (E := Qb (𝓡 (m + 1)) p) T N).2
    rintro _ ⟨a, rfl⟩
    exact hNT a
  have hw' : w ∈ Tᗮ := by
    apply (Submodule.mem_orthogonal' (E := Qb (𝓡 (m + 1)) p) T w).2
    rintro _ ⟨a, rfl⟩
    exact hw a
  exact sy3 T hdim N hN szc v w hw'
theorem g7f {m n : ℕ}
    {g : RiemannianMetric n (E n)} {h : RiemannianMetric m (E m)}
    {F : E m → E n} {x : E m}
    (d7 : ∀ a b, h.inner x a b =
      g.inner (F x) (fderiv ℝ F x a) (fderiv ℝ F x b)) :
    Function.Injective (fderiv ℝ F x) := by
  intro a b hab
  have hz : fderiv ℝ F x (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hab' : a - b = 0 := by
    by_contra hne
    have hp := h.pos x (a - b) hne
    rw [d7, hz] at hp
    simp at hp
  exact sub_eq_zero.mp hab'
theorem szd {m : ℕ}
    {g : RiemannianMetric (m + 1) (E (m + 1))} {h : RiemannianMetric m (E m)}
    (D : aO g) (D' : aO h)
    {F : E m → E (m + 1)} {x : E m} (hF : ∀ᶠ y in 𝓝 x, Qv ℝ ∞ F y)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (N : E (m + 1)) (hN : g.inner (F x) N N = 1)
    (hNT : ∀ a, g.inner (F x) N (fderiv ℝ F x a) = 0)
    (u v : E m) (hu : h.inner x u u = 1) (hv : h.inner x v v = 1)
    (huv : h.inner x u v = 0) :
    D'.oH x u v =
      D.oH (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) +
      h.inner x (biu D D' F x N u) u *
        h.inner x (biu D D' F x N v) v -
      h.inner x (biu D D' F x N u) v ^ 2 := by
  have hL := g7f d7.self_of_nhds
  have hpair (a b c d : E m) :
      g.inner (F x) (ayE D D' F x a b)
        (ayE D D' F x c d) =
      h.inner x (biu D D' F x N a) b *
        h.inner x (biu D D' F x N c) d := by
    rw [jfo g (F x) (fderiv ℝ F x).toLinearMap hL N hN hNT
      _ _ (c7o D D' hF.self_of_nhds d7 c d)]
    rw [g.symm (F x) (ayE D D' F x a b),
      g.symm (F x) (ayE D D' F x c d),
      dw1, dw1]
  have dMg := g7d D D' hF d7 u v u v
  rw [hpair, fC1 D D' hF.self_of_nhds v u, hpair] at dMg
  simpa only [aO.oH, ← d7.self_of_nhds,
    hu, hv, huv, zero_pow (by decide : 2 ≠ 0), mul_one, sub_zero, div_one, pow_two]
    using dMg
theorem sze {m : ℕ}
    (h : RiemannianMetric (m + 1) (E (m + 1))) (x : E (m + 1))
    (A : E (m + 1) →ₗ[ℝ] E (m + 1))
    (hA : ∀ u v, h.inner x (A u) v = h.inner x u (A v)) (β : ℝ)
    (j4 : ∀ κ, Module.End.HasEigenvalue A κ → κ ≤ β) (hβ : 0 ≤ β)
    (u v : E (m + 1)) (hu : h.inner x u u = 1) (hv : h.inner x v v = 1)
    (huv : h.inner x u v = 0) :
    -(bRO (A.trace ℝ (E (m + 1))) + (m : ℝ) * β) * β ≤
      h.inner x (A u) u * h.inner x (A v) v - h.inner x (A u) v ^ 2 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 (m + 1)) : E (m + 1) → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : Qk (Qb (𝓡 (m + 1)) x) := inferInstance
  let : InnerProductSpace ℝ (Qb (𝓡 (m + 1)) x) := inferInstance
  let : FiniteDimensional ℝ (Qb (𝓡 (m + 1)) x) :=
    inferInstanceAs (FiniteDimensional ℝ (E (m + 1)))
  let A' : Qb (𝓡 (m + 1)) x →ₗ[ℝ] Qb (𝓡 (m + 1)) x := A
  have hA' : A'.IsSymmetric := hA
  have hdim : Module.finrank ℝ (Qb (𝓡 (m + 1)) x) = m + 1 := by
    change Module.finrank ℝ (E (m + 1)) = m + 1
    simp [E]
  exact szf hdim A' hA' β
    (fun i => j4 _ (hA'.hasEigenvalue_eigenvalues hdim i)) hβ u v hu hv huv
theorem sy0 {m : ℕ}
    {g : RiemannianMetric (m + 2) (E (m + 2))}
    {h : RiemannianMetric (m + 1) (E (m + 1))}
    (D : aO g) (D' : aO h)
    {F : E (m + 1) → E (m + 2)} {x : E (m + 1)}
    (hF : ∀ᶠ y in 𝓝 x, Qv ℝ ∞ F y)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (N : E (m + 2)) (hN : g.inner (F x) N N = 1)
    (hNT : ∀ a, g.inner (F x) N (fderiv ℝ F x a) = 0)
    (K β : ℝ) (hβ : 0 ≤ β)
    (aEL : ∀ a b, g.inner (F x) a a = 1 → g.inner (F x) b b = 1 →
      g.inner (F x) a b = 0 → -K ≤ D.oH (F x) a b)
    (j4 : ∀ κ, Module.End.HasEigenvalue (biu D D' F x N) κ → κ ≤ β)
    (u v : E (m + 1)) (hu : h.inner x u u = 1) (hv : h.inner x v v = 1)
    (huv : h.inner x u v = 0) :
    -K - (bRO ((biu D D' F x N).trace ℝ (E (m + 1))) +
      ((m + 1 : ℕ) : ℝ) * β) * β ≤ D'.oH x u v := by
  have hdet := sze h x
    (biu D D' F x N) (szb D D' hF.self_of_nhds N)
    β j4 hβ u v hu hv huv
  have kq := aEL (fderiv ℝ F x u) (fderiv ℝ F x v)
    ((d7.self_of_nhds u u).symm.trans hu)
    ((d7.self_of_nhds v v).symm.trans hv)
    ((d7.self_of_nhds u v).symm.trans huv)
  rw [szd D D' hF d7 N hN hNT u v hu hv huv]
  push_cast
  nlinarith [sq_nonneg β]
end Poincare.Geometry.avP.aIX
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Set.Icc a b)}
theorem udf
    {circumference : ℝ} {P : oY.ac5 F circumference}
    {c0 c1 : ℝ → ℝ → P.charts.Point}
    (hA : ∀ t ∈ Set.Icc a b,
      Nonempty (agw (P.flow.metric t)
        (fun x => c0 x t) (fun x => c1 x t))) :
    (∀ t ∈ Set.Icc a b,
      Nonempty (agw (P.flow.metric t)
        (fun x => c0 x t) (fun x => c1 x t))) ∧
    (∀ t ∈ Set.Icc a b,
      BddBelow (eqN (P.flow.metric t)
        (fun x => c0 x t) (fun x => c1 x t))) ∧
    (∀ t ∈ Set.Icc a b,
      0 ≤ bLC P c0 c1 t) := by
  refine ⟨hA, ?_, ?_⟩
  · intro t ht
    exact fJ1 (P.flow.metric t)
      (fun x => c0 x t) (fun x => c1 x t)
  · intro t ht
    obtain ⟨A⟩ := hA t ht
    simpa only [bLC] using otO A
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Set.Icc a b)}
theorem ugH
    {circumference : ℝ} {P : oY.ac5 F circumference}
    {c0 c1 : ℝ → ℝ → P.charts.Point} {t rate : ℝ}
    (A : agw (P.flow.metric t)
      (fun x => c0 x t) (fun x => c1 x t))
    (hmin : A.area = bLC P c0 c1 t)
    (hcomp : ∀ eta : ℝ, 0 < eta → ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ B : agw (P.flow.metric (t + h))
          (fun x => c0 x (t + h)) (fun x => c1 x (t + h)),
        B.area ≤ A.area + h * (rate + eta)) :
    czQ (bLC P c0 c1) rate t := by
  intro eta jh
  filter_upwards [hcomp eta jh, self_mem_nhdsWithin] with h hB hh
  obtain ⟨B, hB⟩ := hB
  have asM := fJ2 B
  have hquot :
      (bLC P c0 c1 (t + h) -
        bLC P c0 c1 t) / h ≤ rate + eta := by
    have uvj : bLC P c0 c1 (t + h) ≤ B.area := by
      exact asM
    rw [hmin] at hB
    dsimp only [bLC] at uvj hB ⊢
    rw [div_le_iff₀ hh]
    linarith
  exact hquot
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
  {ad9 agM : yW (M := M)}
theorem ucO
    {q : ℝ}
    (hD0 : Nonempty (aok g ad9))
    (yI : ∀ eta : ℝ, 0 < eta →
      ∀ D0 : aok g ad9,
        ∃ D1 : aok g agM,
          D1.area ≤ D0.area + q + eta) :
    als g agM ≤ als g ad9 + q := by
  apply le_of_forall_pos_le_add
  intro epsilon hepsilon
  obtain ⟨D0⟩ := hD0
  obtain ⟨h6H, iJ⟩ := jgt g ad9 D0
    (half_pos hepsilon)
  obtain ⟨D1, a7D⟩ := yI (epsilon / 2) (half_pos hepsilon) h6H
  have hle := dMF g agM D1
  have hq' : D1.area < als g ad9 + q + epsilon := by
    calc
      D1.area ≤ h6H.area + q + epsilon / 2 := a7D
      _ < (als g ad9 + epsilon / 2) + q + epsilon / 2 := by
        linarith
      _ = als g ad9 + q + epsilon := by ring
  have hq : D1.area ≤ als g ad9 + q + epsilon := hq'.le
  linarith
theorem ucP
    {q : ℝ}
    (hD1 : Nonempty (aok g agM))
    (ano : ∀ eta : ℝ, 0 < eta →
      ∀ D1 : aok g agM,
        ∃ D0 : aok g ad9,
          D0.area ≤ D1.area + q + eta) :
    als g ad9 ≤ als g agM + q := by
  apply le_of_forall_pos_le_add
  intro epsilon hepsilon
  obtain ⟨D1⟩ := hD1
  obtain ⟨h6H, iJ⟩ := jgt g agM D1
    (half_pos hepsilon)
  obtain ⟨D0, a7D⟩ := ano (epsilon / 2) (half_pos hepsilon) h6H
  have hle := dMF g ad9 D0
  have hq' : D0.area < als g agM + q + epsilon := by
    calc
      D0.area ≤ h6H.area + q + epsilon / 2 := a7D
      _ < (als g agM + epsilon / 2) + q + epsilon / 2 := by
        linarith
      _ = als g agM + q + epsilon := by ring
  have hq : D0.area ≤ als g agM + q + epsilon := hq'.le
  linarith
theorem ucQ
    {q : ℝ}
    (hD0 : Nonempty (aok g ad9))
    (hD1 : Nonempty (aok g agM))
    (yI : ∀ eta : ℝ, 0 < eta →
      ∀ D0 : aok g ad9,
        ∃ D1 : aok g agM,
          D1.area ≤ D0.area + q + eta)
    (ano : ∀ eta : ℝ, 0 < eta →
      ∀ D1 : aok g agM,
        ∃ D0 : aok g ad9,
          D0.area ≤ D1.area + q + eta) :
    |als g agM - als g ad9| ≤ q := by
  have h01 := ucO hD0 yI
  have h10 := ucP hD1 ano
  rw [abs_le]
  constructor <;> linarith
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open MeasureTheory Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
theorem jum :
    pJ =ᵐ[volume]
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' (Set.pi Set.univ
        (fun i : Fin 2 => Set.Ioo ((0 : Fin 2 → ℝ) i)
          (![c9, 1] i))) := by
  let e : aW → (Fin 2 → ℝ) := @WithLp.ofLp 2 (Fin 2 → ℝ)
  let lo : Fin 2 → ℝ := 0
  let hi : Fin 2 → ℝ := ![c9, 1]
  have agg : (Set.pi Set.univ (fun i : Fin 2 => Set.Ioo (lo i) (hi i))) =ᵐ[
      (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))]
      Set.pi Set.univ (fun i : Fin 2 => Set.Icc (lo i) (hi i)) :=
    by
      simpa only [pi_univ_Icc] using
        (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin 2 => (volume : Measure ℝ))
          (f := lo) (g := hi))
  have hpre : e ⁻¹' (Set.pi Set.univ (fun i : Fin 2 => Set.Ioo (lo i) (hi i))) =ᵐ[volume]
      e ⁻¹' (Set.pi Set.univ (fun i : Fin 2 => Set.Icc (lo i) (hi i))) :=
    (PiLp.volume_preserving_ofLp (ι := Fin 2)).quasiMeasurePreserving.preimage_ae_eq agg
  have hdom : pJ =
      e ⁻¹' (Set.pi Set.univ (fun i : Fin 2 => Set.Icc (lo i) (hi i))) := by
    ext p
    simp only [pJ, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, Set.mem_Icc]
    dsimp [e]
    simp only [true_implies]
    change (0 ≤ p 0 ∧ p 0 ≤ c9 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1) ↔
      (∀ i : Fin 2, lo i ≤ p i ∧ p i ≤ hi i)
    constructor
    · intro hp i
      fin_cases i
      · exact ⟨hp.1, hp.2.1⟩
      · exact ⟨hp.2.2.1, hp.2.2.2⟩
    · intro hp
      have h0 := hp 0
      have h1 := hp 1
      simpa [lo, hi] using ⟨h0.1, h0.2, h1.1, h1.2⟩
  rw [hdom]
  simpa only [e, lo, hi] using hpre.symm
theorem ucZ
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {a b : ℝ} {F : bY n M (Set.Icc a b)}
    {circumference : ℝ} (P : oY.ac5 F circumference)
    (t : ℝ) (c0 c1 : ℝ → P.charts.Point)
    (A : agw (P.flow.metric t) c0 c1) :
    IntegrableOn
      (abV (F.metric t) (fun z => (A.map z).1))
      pJ volume := by
  let e : aW → (Fin 2 → ℝ) := @WithLp.ofLp 2 (Fin 2 → ℝ)
  let lo : Fin 2 → ℝ := 0
  let hi : Fin 2 → ℝ := ![c9, 1]
  let S : Set aW := e ⁻¹' (Set.pi Set.univ
    (fun i : Fin 2 => Set.Ioo (lo i) (hi i)))
  have hS : IsOpen S := by
    apply (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).preimage
    exact PiLp.continuous_ofLp 2 _
  have eMK : S ⊆ pJ := by
    intro p hp
    simp only [S, e, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Ioo] at hp
    change 0 ≤ p 0 ∧ p 0 ≤ c9 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1
    have h0 := hp 0 trivial
    have h1 := hp 1 trivial
    simpa [lo, hi] using ⟨h0.1.le, h0.2.le, h1.1.le, h1.2.le⟩
  have hcont : Qf (fun z => (A.map z).1) S :=
    continuous_fst.continuousOn.comp (A.d54.mono eMK)
      (fun _ _ => mem_univ _)
  have hmeas := jgu (F.metric t) hS hcont
  have uc0 : IntegrableOn (abV (P.flow.metric t) A.map) S volume :=
    A.a2y.mono_set eMK
  have hpoint : ∀ᵐ z ∂volume.restrict S,
      abV (F.metric t) (fun w => (A.map w).1) z ≤
        abV (P.flow.metric t) A.map z := by
    filter_upwards [ae_restrict_mem hS.measurableSet,
      ae_restrict_of_ae A.beY] with z aVF hz
    exact otL P t A.map z (hz (eMK aVF))
  have uc2 : IntegrableOn
      (abV (F.metric t) (fun z => (A.map z).1)) S volume :=
    uc0.mono' hmeas (by
      simpa only [Real.norm_eq_abs,
        abs_of_nonneg (ckn (F.metric t)
          (fun z => (A.map z).1) _)] using hpoint)
  have hae : pJ =ᵐ[volume] S := by
    simpa only [S, e, lo, hi] using jum
  exact (integrableOn_congr_set_ae hae).mpr uc2
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
  {G : bbY F}
  {Gamma : ContinuousMap abk (yW (M := M))}
  {zeta : ℝ}
theorem ucc
    (analytic : d44 F G) (C : bmm G Gamma zeta) :
    dPD G C := by
  have hab : a < b := by
    obtain ⟨s, hs, t, ht, hst⟩ := F.nontrivial.exists_lt
    exact lt_of_le_of_lt hs.1 (lt_of_lt_of_le hst ht.2)
  exact ⟨fun circumference h z =>
    analytic.joP circumference h b hab le_rfl
      ((C.solutions circumference h).curve z)
      (b0q ((C.solutions circumference h).shrinking z))⟩
theorem ucd
    [T2Space M] [SecondCountableTopology M]
    (dAc : eK7.{u})
    (compact : Ql (Set.univ : Set M))
    (analytic : d44 F G)
    (eK3 : a0w Gamma) (axi : 0 < zeta)
    {N : ℕ}
    (raw : feb (F.metric a) (F.connection a) Gamma zeta)
    (count_eq : raw.count = N) :
    Nonempty (ots G Gamma zeta N) := by
  obtain ⟨C, hC⟩ := dAc.2.2.2 M a b F compact G Gamma eK3 zeta axi raw.tou9
  exact ⟨{ raw := raw
           count_eq := count_eq
           family := C
           uce := hC
           estimates := ucc analytic C }⟩
theorem osG (C : bmm G Gamma zeta)
    (circumference : ℝ) (h : 0 < circumference) (z : abk) :
    aik (G.product circumference h).flow
      ((C.solutions circumference h).curve z) a =
      aik (G.product circumference h).flow
        (fun x _ => aOo (G.product circumference h)
          (qo (C.approximation.family z)) x) a := by
  exact congrArg
    (fun gamma : ℝ → (G.product circumference h).charts.Point =>
      ∫ x in (0 : ℝ)..c9,
        ((G.product circumference h).flow.metric a).cV (gamma x)
          (jV (n := 3 + 1) gamma x))
    (funext ((C.solutions circumference h).cGZ z))
theorem osa (C : bmm G Gamma zeta)
    (E : dPD G C)
    (circumference : ℝ) (h : 0 < circumference) (z : abk) :
    Qu
      (fun t => ∫ x in (0 : ℝ)..c9,
        abB (G.product circumference h).flow
          ((C.solutions circumference h).curve z) t x *
          oc (G.product circumference h).flow
            ((C.solutions circumference h).curve z) t x)
      MeasureTheory.volume a b :=
  (E.fIs circumference h z).boa
theorem osb (C : bmm G Gamma zeta)
    (E : dPD G C)
    (circumference : ℝ) (h : 0 < circumference) (hlt : circumference < 1)
    (z : abk) :
    (∫ t in a..b, ∫ x in (0 : ℝ)..c9,
      abB (G.product circumference h).flow
        ((C.solutions circumference h).curve z) t x *
        oc (G.product circumference h).flow
          ((C.solutions circumference h).curve z) t x) ≤
      (cr1 (F.metric a) Gamma + 1) * Real.exp (G.K2 * (b - a)) := by
  have gtU : aik (G.product circumference h).flow
      ((C.solutions circumference h).curve z) a ≤
        cr1 (F.metric a) Gamma + 1 :=
    (osG C circumference h z).trans_le
      (C.kWo circumference h hlt z)
  exact (E.fIs circumference h z).jhp.trans
    (mul_le_mul_of_nonneg_right gtU (Real.exp_nonneg _))
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PoincareMT
theorem uRa
    {X : Type*} [Qc X] (C : Qs ℝ X)
    {p : X} (hp : p ∈ C.target) {N : Set X} (hN : N ∈ 𝓝 p) :
    ∃ W A B : Set X, IsOpen W ∧ p ∈ W ∧ W ⊆ N ∧
      W \ {p} = A ∪ B ∧ IsPreconnected A ∧ IsPreconnected B ∧
      A.Nonempty ∧ B.Nonempty ∧ p ∈ closure A ∧ p ∈ closure B ∧
      W ⊆ closure (A ∪ B) := by
  let x := C.symm p
  have hx : x ∈ C.source := C.map_target hp
  have hxp : C x = p := C.right_inv hp
  have iJ : C.source ∩ C ⁻¹' N ∈ 𝓝 x :=
    inter_mem (C.open_source.mem_nhds hx)
      ((C.continuousAt hx).preimage_mem_nhds (hxp.symm ▸ hN))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp iJ
  let d := r / 2
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdr : d < r := by dsimp only [d]; linarith
  have hlocal : Icc (x - d) (x + d) ⊆ C.source ∩ C ⁻¹' N := by
    intro t ht
    apply hball
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  let W := C '' Ioo (x - d) (x + d)
  let A := C '' Ioo (x - d) x
  let B := C '' Ioo x (x + d)
  have hleft : Icc (x - d) x ⊆ C.source := fun t ht =>
    (hlocal ⟨ht.1, ht.2.trans (by linarith)⟩).1
  have hright : Icc x (x + d) ⊆ C.source := fun t ht =>
    (hlocal ⟨(by linarith : x - d ≤ x).trans ht.1, ht.2⟩).1
  have d7n : p ∈ closure A := by
    have h := (show ContinuousOn C (closure (Ioo (x - d) x)) by
      rw [closure_Ioo (by linarith : x - d ≠ x)]
      exact C.continuousOn.mono hleft).image_closure
    apply h
    refine ⟨x, ?_, hxp⟩
    rw [closure_Ioo (by linarith : x - d ≠ x)]
    exact ⟨by linarith, le_rfl⟩
  have uRb : p ∈ closure B := by
    have h := (show ContinuousOn C (closure (Ioo x (x + d))) by
      rw [closure_Ioo (by linarith : x ≠ x + d)]
      exact C.continuousOn.mono hright).image_closure
    apply h
    refine ⟨x, ?_, hxp⟩
    rw [closure_Ioo (by linarith : x ≠ x + d)]
    exact ⟨le_rfl, by linarith⟩
  have asY : W \ {p} = A ∪ B := by
    ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hne⟩
      have htx : t ≠ x := by
        intro h
        exact hne (by simp only [h, hxp, mem_singleton_iff])
      rcases lt_or_gt_of_ne htx with h | h
      · exact Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩
      · exact Or.inr ⟨t, ⟨h, ht.2⟩, rfl⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨⟨t, ⟨ht.1, ht.2.trans (by linarith)⟩, rfl⟩, ?_⟩
        intro heq
        have heq' : C t = C x := (mem_singleton_iff.mp heq).trans hxp.symm
        exact ht.2.ne (C.injOn (hleft (Ioo_subset_Icc_self ht)) hx heq')
      · refine ⟨⟨t, ⟨(by linarith : x - d < x).trans ht.1, ht.2⟩, rfl⟩, ?_⟩
        intro heq
        have heq' : C t = C x := (mem_singleton_iff.mp heq).trans hxp.symm
        exact ht.1.ne' (C.injOn (hright (Ioo_subset_Icc_self ht)) hx heq')
  refine ⟨W, A, B,
    C.isOpen_image_of_subset_source isOpen_Ioo
      (fun t ht => (hlocal (Ioo_subset_Icc_self ht)).1),
    ⟨x, ⟨by linarith, by linarith⟩, hxp⟩, ?_, asY,
    isPreconnected_Ioo.image C (C.continuousOn.mono (Ioo_subset_Icc_self.trans hleft)),
    isPreconnected_Ioo.image C (C.continuousOn.mono (Ioo_subset_Icc_self.trans hright)),
    (nonempty_Ioo.mpr (by linarith : x - d < x)).image C,
    (nonempty_Ioo.mpr (by linarith : x < x + d)).image C,
    d7n, uRb, ?_⟩
  · rintro z ⟨t, ht, rfl⟩
    exact (hlocal (Ioo_subset_Icc_self ht)).2
  · intro z hz
    by_cases hzp : z = p
    · subst z
      exact closure_mono subset_union_left d7n
    · exact subset_closure (asY ▸ ⟨hz, hzp⟩)
theorem uRc
    {X I : Type*} [Qc X] [T2Space X] [Finite I]
    (abp : ∀ x : X, ∃ C : Qs ℝ X, x ∈ C.target)
    (A : I → Set X) (hclosed : ∀ i, IsClosed (A i))
    (l7 : ∀ i, closure (interior (A i)) = A i)
    (hdisjoint : Pairwise (fun i j => Disjoint (interior (A i)) (interior (A j))))
    (hcover : (⋃ i, A i) = univ) (hfinite : (⋃ i, frontier (A i)).Finite)
    {p : X} (hp : ∃ i, p ∈ frontier (A i)) :
    ∃ i j : I, i ≠ j ∧ ∀ k, p ∈ A k ↔ k = i ∨ k = j := by
  let K := ⋃ i, frontier (A i)
  have hK : (K \ {p}).Finite := hfinite.sdiff
  have hN : (K \ {p})ᶜ ∈ 𝓝 p :=
    hK.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨C, hC⟩ := abp p
  obtain ⟨W, U, V, hW, hpW, hWN, asY, hU, hV, hUne, hVne, hpU, hpV, hdense⟩ :=
    uRa C hC hN
  have cW : ∀ i, W ∩ frontier (A i) ⊆ {p} := by
    intro i z hz
    by_contra hzp
    exact hWN hz.1 ⟨mem_iUnion.mpr ⟨i, hz.2⟩, hzp⟩
  obtain ⟨i, j, hij, _, _, cHN⟩ :=
    Poincare.Topology.lfj
      A hclosed l7 hdisjoint hcover (hW.mem_nhds hpW) asY
      hU hV hUne hVne hpU hpV hdense cW hp
  exact ⟨i, j, hij, cHN⟩
theorem uQE
    {X I : Type*} [Qc X] [T2Space X] [Finite I]
    (abp : ∀ x : X, ∃ C : Qs ℝ X, x ∈ C.target)
    (f : I → ℝ → X) (hc : ∀ i, Qf (f i) (Icc 0 1))
    (hinj : ∀ i, InjOn (f i) (Icc 0 1))
    (nZ : ∀ i j, i ≠ j → f i '' Icc 0 1 ∩ f j '' Icc 0 1 ⊆ {f i 0, f i 1})
    (hcover : (⋃ i, f i '' Icc 0 1) = univ)
    {p : X} (hp : ∃ i, p = f i 0 ∨ p = f i 1) :
    ∃ i j : I, i ≠ j ∧ ∀ k, p ∈ f k '' Icc 0 1 ↔ k = i ∨ k = j := by
  have l7 (i : I) := oIY
    abp (by norm_num : (0 : ℝ) < 1) (hc i) (hinj i)
  have cW (i : I) := uQ9
    abp (by norm_num : (0 : ℝ) < 1) (hc i) (hinj i)
  apply uRc abp
    (fun i => f i '' Icc 0 1) (fun i => (l7 i).1)
    (fun i => (l7 i).2.1) ?_ hcover ?_ ?_
  · intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    have h : x ∈ frontier (f i '' Icc 0 1) :=
      (cW i).symm ▸ nZ i j hij ⟨interior_subset hxi, interior_subset hxj⟩
    exact h.2 hxi
  · simp_rw [cW]
    exact finite_iUnion (fun i => (finite_singleton (f i 1)).insert (f i 0))
  · obtain ⟨i, hi⟩ := hp
    exact ⟨i, (cW i).symm ▸ hi⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Function
open scoped Topology
namespace PoincareMT
theorem lcT
    {alpha beta : ℝ → d6} {A B : ℝ}
    (ha : Qr alpha) (hb : Qr beta)
    (ha0 : alpha 0 ∉ beta '' Icc 0 B) (hb0 : beta 0 ∉ alpha '' Icc 0 A)
    (nZ : ∃ s ∈ Icc 0 A, ∃ t ∈ Icc 0 B, alpha s = beta t) :
    ∃ s t : ℝ, 0 < s ∧ s ≤ A ∧ 0 < t ∧ t ≤ B ∧ alpha s = beta t ∧
      ∀ x ∈ Icc 0 s, ∀ y ∈ Icc 0 t,
        alpha x = beta y → x = s ∧ y = t := by
  let C : Set (ℝ × ℝ) := (Icc 0 A ×ˢ Icc 0 B) ∩
    {p | alpha p.1 = beta p.2}
  have hC : Ql C :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_eq (ha.comp continuous_fst) (hb.comp continuous_snd))
  obtain ⟨s, hs, t, ht, hst⟩ := nZ
  have aYC : C.Nonempty := ⟨(s, t), ⟨⟨hs, ht⟩, hst⟩⟩
  obtain ⟨p, hp, hmin⟩ := hC.exists_isMinOn aYC
    (continuous_fst.add continuous_snd).continuousOn
  have bHP : alpha p.1 = beta p.2 := hp.2
  have hp0 : 0 < p.1 := by
    apply lt_of_le_of_ne hp.1.1.1
    intro hzero
    apply ha0
    exact ⟨p.2, hp.1.2, by simpa only [← hzero] using bHP.symm⟩
  have hp1 : 0 < p.2 := by
    apply lt_of_le_of_ne hp.1.2.1
    intro hzero
    apply hb0
    exact ⟨p.1, hp.1.1, by simpa only [← hzero] using bHP⟩
  refine ⟨p.1, p.2, hp0, hp.1.1.2, hp1, hp.1.2.2, hp.2, ?_⟩
  intro x hx y hy hxy
  have lcV : (x, y) ∈ C :=
    ⟨⟨⟨hx.1, hx.2.trans hp.1.1.2⟩, ⟨hy.1, hy.2.trans hp.1.2.2⟩⟩, hxy⟩
  have hsum := hmin lcV
  change p.1 + p.2 ≤ x + y at hsum
  constructor <;> linarith [hx.2, hy.2]
theorem jw9
    {alpha beta : ℝ → d6}
    (ha : Qf alpha (Icc 0 1)) (hb : Qf beta (Icc 0 1))
    (hai : InjOn alpha (Icc 0 1)) (hbi : InjOn beta (Icc 0 1))
    (j6 : alpha 1 = beta 0)
    (nZ : ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
      alpha s = beta t → s = 1 ∧ t = 0) :
    ∃ gamma : ℝ → d6,
      Qf gamma (Icc 0 1) ∧ InjOn gamma (Icc 0 1) ∧
      gamma 0 = alpha 0 ∧ gamma 1 = beta 1 ∧
      gamma '' Icc 0 1 = alpha '' Icc 0 1 ∪ beta '' Icc 0 1 := by
  classical
  let gamma : ℝ → d6 :=
    fun t => if t ≤ 1 / 2 then alpha (2 * t) else beta (2 * t - 1)
  have hgc : Qf gamma (Icc 0 1) := by
    apply ContinuousOn.if
    · intro t ht
      have ht' : t = 1 / 2 := by
        have h := ht.2
        change t ∈ frontier (Iic (1 / 2 : ℝ)) at h
        simpa only [frontier_Iic, mem_singleton_iff] using h
      subst t
      simpa using j6
    · apply ha.comp (continuous_const.mul continuous_id).continuousOn
      intro t ht
      have ht' : t ≤ 1 / 2 := by
        have h := ht.2
        change t ∈ closure (Iic (1 / 2 : ℝ)) at h
        simpa only [isClosed_Iic.closure_eq, mem_Iic] using h
      change 2 * t ∈ Icc (0 : ℝ) 1
      exact ⟨by linarith [ht.1.1], by linarith⟩
    · apply hb.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
      intro t ht
      have ht' : 1 / 2 ≤ t := by
        have h := ht.2
        simp only [not_le] at h
        change t ∈ closure (Ioi (1 / 2 : ℝ)) at h
        simpa only [closure_Ioi, mem_Ici] using h
      change 2 * t - 1 ∈ Icc (0 : ℝ) 1
      exact ⟨by linarith, by linarith [ht.1.2]⟩
  have hgi : InjOn gamma (Icc 0 1) := by
    intro s hs t ht heq
    wlog hst : s ≤ t generalizing s t
    · exact (this ht hs heq.symm (le_of_not_ge hst)).symm
    by_cases ht2 : t ≤ 1 / 2
    · have hs2 := hst.trans ht2
      have h := hai (x₁ := 2 * s) (x₂ := 2 * t)
        ⟨by linarith [hs.1], by linarith⟩
        ⟨by linarith [ht.1], by linarith⟩
        (by simpa only [gamma, if_pos hs2, if_pos ht2] using heq)
      linarith
    · by_cases hs2 : s ≤ 1 / 2
      · have h := nZ (2 * s) ⟨by linarith [hs.1], by linarith⟩
          (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
          (by simpa only [gamma, if_pos hs2, if_neg ht2] using heq)
        linarith [h.2]
      · have h := hbi (x₁ := 2 * s - 1) (x₂ := 2 * t - 1)
          ⟨by linarith, by linarith [hs.2]⟩
          ⟨by linarith, by linarith [ht.2]⟩
          (by simpa only [gamma, if_neg hs2, if_neg ht2] using heq)
        linarith
  refine ⟨gamma, hgc, hgi, by norm_num [gamma], by norm_num [gamma], ?_⟩
  apply Subset.antisymm
  · rintro p ⟨t, ht, rfl⟩
    by_cases ht2 : t ≤ 1 / 2
    · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩,
        (if_pos ht2).symm⟩
    · exact Or.inr ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩,
        (if_neg ht2).symm⟩
  · rintro p (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      simp only [gamma, if_pos (by linarith [ht.2] : t / 2 ≤ 1 / 2)]
      congr 1
      ring
    · refine ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      by_cases ht0 : t = 0
      · subst t
        simpa [gamma] using j6
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        simp only [gamma, if_neg (by linarith : ¬ (t + 1) / 2 ≤ 1 / 2)]
        congr 1
        ring
theorem oFW
    {alpha beta base : ℝ → d6} {A B : ℝ}
    (ha : Qr alpha) (hb : Qr beta)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hc : Qf base (Icc 0 1)) (hci : InjOn base (Icc 0 1))
    (hstart : base 0 = alpha 0) (j6 : base 1 = beta 0)
    (hca : ∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 A,
      base x = alpha t → x = 0 ∧ t = 0)
    (hcb : ∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 B,
      base x = beta t → x = 1 ∧ t = 0)
    (nZ : ∃ s ∈ Icc 0 A, ∃ t ∈ Icc 0 B, alpha s = beta t) :
    ∃ s t : ℝ, 0 < s ∧ s ≤ A ∧ 0 < t ∧ t ≤ B ∧ alpha s = beta t ∧
      ∃ U V : Set d6,
        IsOpen U ∧ IsOpen V ∧ IsPathConnected U ∧ IsPathConnected V ∧
        Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧ Disjoint U V ∧
        U ∪ V = (base '' Icc 0 1 ∪ (alpha '' Icc 0 s ∪ beta '' Icc 0 t))ᶜ ∧
        frontier U = base '' Icc 0 1 ∪ (alpha '' Icc 0 s ∪ beta '' Icc 0 t) ∧
        frontier V = base '' Icc 0 1 ∪ (alpha '' Icc 0 s ∪ beta '' Icc 0 t) ∧
        Ql (closure U) := by
  have ha0 : alpha 0 ∉ beta '' Icc 0 B := by
    rintro ⟨t, ht, heq⟩
    have h := (hcb 0 (by norm_num) t ht (hstart.trans heq.symm)).1
    norm_num at h
  have hb0 : beta 0 ∉ alpha '' Icc 0 A := by
    rintro ⟨s, hs, heq⟩
    have h := (hca 1 (by norm_num) s hs (j6.trans heq.symm)).1
    norm_num at h
  obtain ⟨s, t, hs, hsA, ht, htB, hst, fO⟩ :=
    lcT ha hb ha0 hb0 nZ
  let f : ℝ → d6 := fun x => alpha (s * x)
  let g : ℝ → d6 := fun x => beta (t * (1 - x))
  have dan (x : ℝ) (hx : x ∈ Icc 0 1) : s * x ∈ Icc 0 s :=
    ⟨mul_nonneg hs.le hx.1, by nlinarith [hx.2]⟩
  have b0g (x : ℝ) (hx : x ∈ Icc 0 1) : t * (1 - x) ∈ Icc 0 t :=
    ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩
  have hf : Qf f (Icc 0 1) :=
    (ha.comp (continuous_const.mul continuous_id)).continuousOn
  have hg : Qf g (Icc 0 1) :=
    (hb.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hfi : InjOn f (Icc 0 1) := by
    intro x hx y hy hxy
    have h := hai ⟨(dan x hx).1, (dan x hx).2.trans hsA⟩
      ⟨(dan y hy).1, (dan y hy).2.trans hsA⟩ hxy
    exact mul_left_cancel₀ hs.ne' h
  have hgi : InjOn g (Icc 0 1) := by
    intro x hx y hy hxy
    have h := hbi ⟨(b0g x hx).1, (b0g x hx).2.trans htB⟩
      ⟨(b0g y hy).1, (b0g y hy).2.trans htB⟩ hxy
    nlinarith
  have hfg : f 1 = g 0 := by simpa only [f, g, mul_one, sub_zero] using hst
  have lcO : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
      f x = g y → x = 1 ∧ y = 0 := by
    intro x hx y hy hxy
    have h := fO (s * x) (dan x hx) (t * (1 - y)) (b0g y hy) hxy
    constructor <;> nlinarith [h.1, h.2]
  obtain ⟨q, hq, hqi, hq0, hq1, bg8⟩ :=
    jw9 hf hg hfi hgi hfg lcO
  have aNM : f '' Icc 0 1 = alpha '' Icc 0 s := by
    change (alpha ∘ fun x => s * x) '' Icc 0 1 = _
    rw [image_comp, image_mul_left_Icc' hs]
    simp only [mul_zero, mul_one]
  have ax9 : g '' Icc 0 1 = beta '' Icc 0 t := by
    change (beta ∘ (fun x => t * x) ∘ (fun x => 1 - x)) '' Icc 0 1 = _
    rw [image_comp, image_comp, image_const_sub_Icc]
    norm_num only [sub_self, sub_zero]
    rw [image_mul_left_Icc' ht]
    simp only [mul_zero, mul_one]
  have dmQ : q 0 = alpha 0 := by simpa only [f, mul_zero] using hq0
  have dQi : q 1 = beta 0 := by simpa only [g, sub_self, mul_zero] using hq1
  have fLg : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
      base x = q y → (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) := by
    intro x hx y hy hxy
    have caD : q y ∈ f '' Icc 0 1 ∪ g '' Icc 0 1 :=
      bg8 ▸ mem_image_of_mem q hy
    rcases caD with ⟨z, hz, hzq⟩ | ⟨z, hz, hzq⟩
    · have h := hca x hx (s * z)
        ⟨(dan z hz).1, (dan z hz).2.trans hsA⟩ (hxy.trans hzq.symm)
      refine Or.inl ⟨h.1, hqi hy (by norm_num) ?_⟩
      rw [← hxy, h.1, dmQ, hstart]
    · have h := hcb x hx (t * (1 - z))
        ⟨(b0g z hz).1, (b0g z hz).2.trans htB⟩ (hxy.trans hzq.symm)
      refine Or.inr ⟨h.1, hqi hy (by norm_num) ?_⟩
      rw [← hxy, h.1, dQi, j6]
  obtain ⟨U, V, hU, hV, hpU, hpV, hbU, hbV, hdisj, hcover, hfU, hfV, hcompact⟩ :=
    jxa hc hq hci hqi
      (hstart.trans dmQ.symm) (j6.trans dQi.symm) fLg
  rw [bg8, aNM, ax9] at hcover hfU hfV
  exact ⟨s, t, hs, hsA, ht, htB, hst, U, V, hU, hV, hpU, hpV, hbU, hbV,
    hdisj, hcover, hfU, hfV, hcompact⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Function
open scoped Topology
namespace PoincareMT
theorem uQN
    {gamma : ℝ → d6} {T : ℝ} (hT : 0 < T)
    (hc : Qf gamma (Icc 0 T)) (j6 : gamma 0 = gamma T)
    (hinj : InjOn gamma (Ico 0 T)) :
    ∃ e : AddCircle T ≃ₜ (gamma '' Icc 0 T),
      ∀ t ∈ Ico (0 : ℝ) T, (e (t : AddCircle T)).1 = gamma t := by
  let : Fact (0 < T) := ⟨hT⟩
  let f : AddCircle T → d6 := AddCircle.liftIco T 0 gamma
  have hfc : Qr f := AddCircle.liftIco_zero_continuous j6 hc
  have hfi : Injective f := by
    intro x y hxy
    apply (AddCircle.equivIco T 0).injective
    apply Subtype.ext
    apply hinj
    · simpa only [zero_add] using (AddCircle.equivIco T 0 x).property
    · simpa only [zero_add] using (AddCircle.equivIco T 0 y).property
    · exact hxy
  have hrange : range f = gamma '' Icc 0 T := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(AddCircle.equivIco T 0 x).1, ?_, rfl⟩
      exact Ico_subset_Icc_self (by
        simpa only [zero_add] using (AddCircle.equivIco T 0 x).property)
    · rintro ⟨t, ht, rfl⟩
      rcases ht.2.eq_or_lt with rfl | htT
      · refine ⟨(0 : ℝ), ?_⟩
        exact (AddCircle.liftIco_zero_coe_apply ⟨le_rfl, hT⟩).trans j6
      · exact ⟨(t : AddCircle T), AddCircle.liftIco_zero_coe_apply ⟨ht.1, htT⟩⟩
  let e := (hfc.isClosedEmbedding hfi).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hrange)
  exact ⟨e, fun t ht => AddCircle.liftIco_zero_coe_apply ht⟩
theorem uQF
    {gamma : ℝ → d6} {T : ℝ} (hT : 0 < T)
    (hc : Qf gamma (Icc 0 T)) (j6 : gamma 0 = gamma T)
    (hinj : InjOn gamma (Ico 0 T)) :
    ∀ p : gamma '' Icc 0 T,
      ∃ C : Qs ℝ (gamma '' Icc 0 T), p ∈ C.target := by
  let : Fact (0 < T) := ⟨hT⟩
  obtain ⟨e, _⟩ := uQN hT hc j6 hinj
  intro p
  let t : ℝ := (AddCircle.equivIco T 0 (e.symm p)).1
  let C := AddCircle.openPartialHomeomorphCoe T (t - T / 2)
  have ht : t ∈ C.source := by
    change t ∈ Ioo (t - T / 2) (t - T / 2 + T)
    constructor <;> linarith
  refine ⟨C.trans e.toOpenPartialHomeomorph, ?_⟩
  have hp := C.map_source ht
  have hvalue : C t = e.symm p := AddCircle.coe_equivIco
  rw [hvalue] at hp
  change p ∈ univ ∩ e.symm ⁻¹' C.target
  exact ⟨mem_univ p, hp⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
namespace PoincareMT
private theorem uL3
    {alpha beta : ℝ → d6}
    (aal : Qf alpha (Icc 0 1)) (aam : Qf beta (Icc 0 1))
    (lf2 : InjOn alpha (Icc 0 1)) (fL3 : InjOn beta (Icc 0 1))
    (h0 : alpha 0 = beta 0) (j6 : alpha 1 = beta 1)
    (nZ : ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    ∃ loop : ℝ → d6,
      Qf loop (Icc 0 2) ∧ loop 0 = loop 2 ∧ InjOn loop (Ico 0 2) ∧
      loop '' Icc 0 2 = alpha '' Icc 0 1 ∪ beta '' Icc 0 1 := by
  classical
  let loop : ℝ → d6 := fun t => if t ≤ 1 then alpha t else beta (2 - t)
  have hcont : Qf loop (Icc 0 2) := by
    apply ContinuousOn.if
    · intro t ht
      have ht' : t = 1 := by
        have h := ht.2
        change t ∈ frontier (Iic (1 : ℝ)) at h
        simpa only [frontier_Iic, mem_singleton_iff] using h
      subst t
      convert j6 using 1
      norm_num
    · apply aal.mono
      intro t ht
      exact ⟨ht.1.1, by simpa only [show {a : ℝ | a ≤ 1} = Iic 1 from rfl,
        isClosed_Iic.closure_eq, mem_Iic] using ht.2⟩
    · apply aam.comp (continuous_const.sub continuous_id).continuousOn
      intro t ht
      have ht1 : 1 ≤ t := by
        have h := ht.2
        simp only [not_le] at h
        change t ∈ closure (Ioi (1 : ℝ)) at h
        simpa only [closure_Ioi, mem_Ici] using h
      change 2 - t ∈ Icc 0 1
      exact ⟨by linarith [ht.1.2], by linarith⟩
  have hstart : loop 0 = alpha 0 := by norm_num [loop]
  have ax8 : loop 2 = beta 0 := by norm_num [loop]
  have hclosed : loop 0 = loop 2 := hstart.trans (h0.trans ax8.symm)
  have hinj : InjOn loop (Ico 0 2) := by
    intro s hs t ht heq
    wlog hst : s ≤ t generalizing s t
    · exact (this ht hs heq.symm (le_of_not_ge hst)).symm
    by_cases ht1 : t ≤ 1
    · have hs1 : s ≤ 1 := hst.trans ht1
      apply lf2 ⟨hs.1, hs1⟩ ⟨ht.1, ht1⟩
      simpa only [loop, if_pos hs1, if_pos ht1] using heq
    · by_cases hs1 : s ≤ 1
      · have h := nZ s ⟨hs.1, hs1⟩ (2 - t)
          ⟨by linarith [ht.2], by linarith⟩
          (by simpa only [loop, if_pos hs1, if_neg ht1] using heq)
        rcases h with ⟨_, ht0⟩ | ⟨_, ht'⟩
        · linarith [ht.2]
        · linarith
      · have h := fL3 (x₁ := 2 - s) (x₂ := 2 - t)
          ⟨by linarith [hs.2], by linarith⟩
          ⟨by linarith [ht.2], by linarith⟩
          (by simpa only [loop, if_neg hs1, if_neg ht1] using heq)
        linarith
  have himage : loop '' Icc 0 2 = alpha '' Icc 0 1 ∪ beta '' Icc 0 1 := by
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
          norm_num [loop]
          exact j6
        · have bLf : t < 1 := lt_of_le_of_ne ht.2 ht1
          rw [show loop (2 - t) = beta (2 - (2 - t)) from if_neg (by linarith)]
          congr 1
          ring
  exact ⟨loop, hcont, hclosed, hinj, himage⟩
theorem jxd
    {alpha beta : ℝ → d6} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (aal : Qf alpha (Icc 0 A)) (aam : Qf beta (Icc 0 B))
    (lf2 : InjOn alpha (Icc 0 A)) (fL3 : InjOn beta (Icc 0 B))
    (h0 : alpha 0 = beta 0) (j6 : alpha A = beta B)
    (nZ : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B)) :
    ∃ loop : ℝ → d6,
      Qf loop (Icc 0 2) ∧ loop 0 = loop 2 ∧ InjOn loop (Ico 0 2) ∧
      loop '' Icc 0 2 = alpha '' Icc 0 A ∪ beta '' Icc 0 B := by
  let fL4 : ℝ → d6 := fun s => alpha (A * s)
  let fL5 : ℝ → d6 := fun s => beta (B * s)
  have jg {C : ℝ} (hC : 0 < C) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      C * s ∈ Icc 0 C :=
    ⟨mul_nonneg hC.le hs.1, by nlinarith [hs.2]⟩
  have uL4 : Qf fL4 (Icc 0 1) :=
    aal.comp (continuous_const.mul continuous_id).continuousOn (fun _ hs => jg hA hs)
  have lf3 : Qf fL5 (Icc 0 1) :=
    aam.comp (continuous_const.mul continuous_id).continuousOn (fun _ hs => jg hB hs)
  have uL5 : InjOn fL4 (Icc 0 1) := by
    intro s hs t ht heq
    exact mul_left_cancel₀ hA.ne' (lf2 (jg hA hs) (jg hA ht) heq)
  have uL6 : InjOn fL5 (Icc 0 1) := by
    intro s hs t ht heq
    exact mul_left_cancel₀ hB.ne' (fL3 (jg hB hs) (jg hB ht) heq)
  have a0A : fL4 0 = fL5 0 := by simpa only [fL4, fL5, mul_zero] using h0
  have la9 : fL4 1 = fL5 1 := by simpa only [fL4, fL5, mul_one] using j6
  have uL7 : ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
      fL4 s = fL5 t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
    intro s hs t ht heq
    rcases nZ (A * s) (jg hA hs) (B * t) (jg hB ht) heq with h | h
    · exact Or.inl ⟨(mul_eq_zero.mp h.1).resolve_left hA.ne',
        (mul_eq_zero.mp h.2).resolve_left hB.ne'⟩
    · exact Or.inr ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
  have oG2 (f : ℝ → d6) {C : ℝ} (hC : 0 < C) :
      (fun s => f (C * s)) '' Icc (0 : ℝ) 1 = f '' Icc 0 C := by
    apply Subset.antisymm
    · rintro p ⟨s, hs, rfl⟩
      exact ⟨C * s, jg hC hs, rfl⟩
    · rintro p ⟨s, hs, rfl⟩
      refine ⟨s / C, ⟨div_nonneg hs.1 hC.le, (div_le_one hC).mpr hs.2⟩, ?_⟩
      field_simp
  obtain ⟨loop, hcont, hclosed, hinj, himage⟩ :=
    uL3 uL4 lf3 uL5 uL6
      a0A la9 uL7
  refine ⟨loop, hcont, hclosed, hinj, ?_⟩
  exact himage.trans (congrArg₂ (· ∪ ·) (oG2 alpha hA) (oG2 beta hB))
end PoincareMT
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT
open Poincare.Geometry.avP.aIX
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uxA
    {m n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
    {h : RiemannianMetric m (Qa ℝ (Fin m))}
    (D : aO g) (Dh : aO h)
    {F : Qa ℝ (Fin m) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin m)}
    (hF : Qv ℝ ∞ F x)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (u v : Qa ℝ (Fin m))
    (ai3 : a5a D F x u u + a5a D F x v v = 0) :
    ayE D Dh F x u u + ayE D Dh F x v v = 0 := by
  let S := ayE D Dh F x u u + ayE D Dh F x v v
  let w := -(Dh.ajw x u u + Dh.ajw x v v)
  have heq : S = fderiv ℝ F x w := by
    dsimp only [S, w, ayE]
    rw [map_neg, map_add, sub_add_sub_comm, ai3, zero_sub]
  have hnormal : g.inner (F x) S (fderiv ℝ F x w) = 0 := by
    simp only [S, map_add, add_apply,
      c7o D Dh hF d7, add_zero]
  rw [← heq] at hnormal
  by_contra hne
  exact (ne_of_gt (g.pos (F x) S hne)) hnormal
theorem uxB
    {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
    {h : RiemannianMetric 2 (Qa ℝ (Fin 2))}
    (D : aO g) (Dh : aO h)
    {F : Qa ℝ (Fin 2) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin 2)}
    (hF : ∀ᶠ y in 𝓝 x, Qv ℝ ∞ F y)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (u v : Qa ℝ (Fin 2))
    (hu : h.inner x u u = 1) (hv : h.inner x v v = 1) (huv : h.inner x u v = 0)
    (aJx : ayE D Dh F x u u + ayE D Dh F x v v = 0) :
    Dh.aF x / 2 ≤
      D.oH (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) := by
  have hsource : Dh.jW x u v u v = Dh.aF x / 2 := by
    rw [Dh.cYp, hu, hv, huv, h.symm x v u, huv]
    ring
  have aEL : D.oH (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) =
      D.jW (F x) (fderiv ℝ F x u) (fderiv ℝ F x v)
        (fderiv ℝ F x u) (fderiv ℝ F x v) := by
    unfold aO.oH
    rw [← d7.self_of_nhds u u, ← d7.self_of_nhds v v,
      ← d7.self_of_nhds u v, hu, hv, huv]
    norm_num
  have htrace : ayE D Dh F x v v = -ayE D Dh F x u u := by
    rw [eq_neg_iff_add_eq_zero]
    simpa only [add_comm] using aJx
  have hnonneg (w : Qa ℝ (Fin n)) : 0 ≤ g.inner (F x) w w := by
    by_cases hw : w = 0
    · simp only [hw, map_zero, le_refl]
    · exact (g.pos (F x) w hw).le
  have afr := g7d D Dh hF d7 u v u v
  rw [hsource, htrace, map_neg,
    fC1 D Dh hF.self_of_nhds v u] at afr
  rw [aEL]
  linarith only [afr, hnonneg (ayE D Dh F x u u),
    hnonneg (ayE D Dh F x u v)]
theorem uxC
    {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
    {h : RiemannianMetric 2 (Qa ℝ (Fin 2))}
    (D : aO g) (Dh : aO h)
    {F : Qa ℝ (Fin 2) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin 2)}
    (hF : ∀ᶠ y in 𝓝 x, Qv ℝ ∞ F y)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (u v : Qa ℝ (Fin 2))
    (hu : h.inner x u u = 1) (hv : h.inner x v v = 1) (huv : h.inner x u v = 0)
    (ai3 : a5a D F x u u + a5a D F x v v = 0) :
    Dh.aF x / 2 ≤
      D.oH (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) :=
  uxB D Dh hF d7 u v hu hv huv
    (uxA D Dh hF.self_of_nhds d7 u v ai3)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
def otr : Prop :=
  ∀ delta r K : ℝ, 0 < delta → delta < 1 / 100 → 0 < r →
    ∃ mu : ℝ, 0 < mu ∧ ∀ N : ajz,
      N.aW9 K →
      r < aki N.metric 1 0 acA →
      N.bdL delta r →
      aAU N.metric < mu →
        (3 / 4 : ℝ) * aki N.metric 1 0 acA ≤
          aki N.metric 2 0 acA
section ub4
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Set.Icc a b)}
def k6p (G : bbY F) : Prop :=
  3 ≤ n → ∀ r : ℝ, 0 < r → ∃ mu : ℝ, 0 < mu ∧
    ∀ circumference (h : 0 < circumference),
      let P := G.product circumference h
      ∀ t ∈ Set.Icc a b, ∀ ad9 agM : ℝ → P.charts.Point,
        Function.Periodic ad9 c9 →
        Function.Periodic agM c9 →
        Qw 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ad9 →
        Qw 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 agM →
        aKM P ad9 t → aKM P agM t →
        r ≤ aik P.flow (fun x _ => ad9 x) t →
        (∀ alpha beta : ℝ, alpha ≤ beta → beta ≤ alpha + c9 →
          akH P.flow (fun x _ => ad9 x) t alpha beta ≤ r →
            aNF P.flow (fun x _ => ad9 x) t alpha beta <
              (1 / 200 : ℝ)) →
        ∀ A : agw (P.flow.metric t) ad9 agM, A.area < mu →
          (3 / 4 : ℝ) * aik P.flow (fun x _ => ad9 x) t ≤
            aik P.flow (fun x _ => agM x) t
end ub4
section Families
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
structure oso (G : bbY F)
    (Gamma : ContinuousMap abk (yW (M := M)))
    (mu : ℝ) where
  k6q : ℕ
  nodes : Fin k6q → abk
  gtJ : ℝ
  osp : 0 < gtJ
  covers : ∀ z : abk, ∃ i : Fin k6q,
    ∀ circumference (h : 0 < circumference), circumference < gtJ →
      ∃ A : agw ((G.product circumference h).flow.metric a)
        (aOo (G.product circumference h) (qo (Gamma z)))
        (aOo (G.product circumference h)
          (qo (Gamma (nodes i)))), A.area < mu
def k6r (G : bbY F) : Prop :=
  ∀ Gamma : ContinuousMap abk (yW (M := M)),
    ∀ mu : ℝ, 0 < mu → Nonempty (oso G Gamma mu)
end Families
structure gtS {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {a b : ℝ} (F : bY n M (Set.Icc a b)) where
  geometry : bbY F
  evolution : h6q geometry
  ckY_comparison : k6p geometry
  projection : ∀ circumference (h : 0 < circumference), ∀ t ∈ Set.Icc a b,
    h5d (geometry.product circumference h) t
structure cln {M : Type u} [Qc M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    {a b : ℝ} (F : bY 3 M (Set.Icc a b)) where
  flow : gtS F
  approximation : jul F flow.geometry
  disks : ∀ circumference (h : 0 < circumference), ∀ t ∈ Set.Icc a b,
    d51 (flow.geometry.product circumference h) t
  gtH : k6r flow.geometry
def aLi : Prop :=
  otr ∧
  (∀ (M : Type u) [Qc M] [T2Space M] [SecondCountableTopology M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g),
      Ql (Set.univ : Set M) → k6s g D) ∧
  (∀ (n : ℕ) (M : Type u) [Qc M] [T2Space M] [SecondCountableTopology M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (a b : ℝ) (F : bY n M (Set.Icc a b)),
      3 ≤ n → Ql (Set.univ : Set M) → Nonempty (gtS F)) ∧
  (∀ (M : Type u) [Qc M] [T2Space M] [SecondCountableTopology M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    (a b : ℝ) (F : bY 3 M (Set.Icc a b)),
      Ql (Set.univ : Set M) → Nonempty (cln F))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Complex
open scoped Topology ContDiff
namespace PoincareMT.amO
theorem k19 {E : Type*}
    [Qk E] [Qq ℂ E] {F : ℂ → E} {z : ℂ}
    (hF : Ja ℂ F z) : ahO F z = 0 := by
  have hI := (differentiableAt_complex_iff_differentiableAt_real.mp hF).2
  change (2 : ℂ)⁻¹ • (fderiv ℝ F z 1 + I • fderiv ℝ F z I) = 0
  rw [hI, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]
theorem tU4 {E : Type*}
    [Qk E] [Qq ℂ E] [CompleteSpace E] [Nontrivial E]
    {A : ℂ → E →L[ℂ] E} {U : Set ℂ} {z0 : ℂ}
    (hU : IsOpen U) (hz0 : z0 ∈ U) (hA : Qh ℝ 1 A U) :
    ∃ (Q : ℂ → E →L[ℂ] E) (V : Set ℂ), IsOpen V ∧ z0 ∈ V ∧ V ⊆ U ∧
      Qt ℝ 1 Q ∧ (∀ z, IsUnit (Q z)) ∧
      ∀ z ∈ V, ahO Q z = A z * Q z := by
  let om0 (z : ℂ) := A (z0 + z)
  let jso := (fun z : ℂ => z0 + z) ⁻¹' U
  have hshift : Qt ℝ 1 (fun z : ℂ => z0 + z) := contDiff_const.add contDiff_id
  have tU5 : IsOpen jso := hU.preimage hshift.continuous
  have h0 : (0 : ℂ) ∈ jso := by simpa only [jso, mem_preimage, add_zero] using hz0
  have tU6 : Qh ℝ 1 om0 jso :=
    hA.comp hshift.contDiffOn (fun _ hz => hz)
  obtain ⟨A0, R, B0, B1, δ, hR, hB0, hB1, hδ, hA0, hs, hb, hd, cQ, heq⟩ :=
    omO tU5 h0 tU6
  have hQ0 := omP hR hB0 hB1 hδ hA0 hs hb hd cQ
  let Q (z : ℂ) := aAT A0 (z - z0)
  have wL : Qt ℝ 1 (fun z : ℂ => z - z0) := contDiff_id.sub contDiff_const
  have hQ : Qt ℝ 1 Q := hQ0.1.comp wL
  obtain ⟨W, hW, amu, h0W⟩ := _root_.mem_nhds_iff.mp heq
  let V := U ∩ (fun z : ℂ => z - z0) ⁻¹' W
  have hzV : z0 ∈ V := ⟨hz0, by simpa only [mem_preimage, sub_self] using h0W⟩
  refine ⟨Q, V, hU.inter (amu.preimage wL.continuous), hzV,
    inter_subset_left, hQ, fun z => hQ0.2.2.2 (z - z0), ?_⟩
  intro z hz
  have hder := (hQ0.1.differentiable one_ne_zero (z - z0)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const z0)
  change HasFDerivAt Q _ z at hder
  have hbar : ahO Q z = ahO (aAT A0) (z - z0) := by
    simp only [ahO, hder.fderiv, ContinuousLinearMap.comp_id]
  rw [hbar, hQ0.2.1, hW hz.2]
  have hcancel : z0 + (z - z0) = z := by abel
  simp only [om0, hcancel, Q]
theorem tU7 {n : ℕ} [Nonempty (Fin n)]
    {A : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)} {F : ℂ → Fin n → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hA : Qh ℝ 1 A U) (hF : Qr F)
    (hG : ∀ i, LocallyIntegrable (fun z => A z (F z) i) volume)
    (aaj : ∀ i (φ : ℂ → ℂ), Qt ℝ 1 φ → Qm φ →
      tsupport φ ⊆ U →
      (∫ z, ahO φ z * F z i) = -∫ z, φ z * A z (F z) i) :
    Qh ℝ 1 F U ∧ ∀ z ∈ U, ahO F z = A z (F z) := by
  have hlocal (z : ℂ) (hz : z ∈ U) :
      Qv ℝ 1 F z ∧ ahO F z = A z (F z) := by
    obtain ⟨Q, V, hV, hzV, hVU, hQ, hunit, heq⟩ := tU4 hU hz hA
    let H (w : ℂ) := Ring.inverse (Q w) (F w)
    have hH : DifferentiableOn ℂ H V := tU2
      hV hF hQ hunit heq hG (fun i φ hφ hs hφV => aaj i φ hφ hs (hφV.trans hVU))
    have hHz : Qv ℝ 1 H z :=
      ((hH.analyticAt (hV.mem_nhds hzV)).contDiffAt : Qv ℂ 1 H z).restrict_scalars ℝ
    have aro : (fun w => Q w (H w)) = F := by
      funext w
      change (Q w * Ring.inverse (Q w)) (F w) = F w
      rw [Ring.mul_inverse_cancel _ (hunit w)]
      rfl
    have hreal : Qv ℝ 1 F z := by
      rw [← aro]
      exact ((ContinuousLinearMap.restrictScalarsL ℂ
        (Fin n → ℂ) (Fin n → ℂ) ℝ ℝ).contDiff.contDiffAt.comp z hQ.contDiffAt).clm_apply hHz
    refine ⟨hreal, ?_⟩
    have hp := h4d (hQ.differentiable one_ne_zero z)
      (hHz.differentiableAt one_ne_zero)
    rw [aro, heq z hzV,
      k19 (hH.differentiableAt (hV.mem_nhds hzV)),
      map_zero, add_zero] at hp
    change ahO F z = A z (Q z (H z)) at hp
    simpa only [congrFun aro z] using hp
  exact ⟨fun z hz => (hlocal z hz).1.contDiffWithinAt, fun z hz => (hlocal z hz).2⟩
theorem h4g {n : ℕ} [Nonempty (Fin n)]
    {A : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)} {R B0 : ℝ} {U : Set ℂ}
    (hR : 0 < R) (hB : 0 ≤ B0) (hA : AEStronglyMeasurable A volume)
    (hs : Function.support A ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖A z‖ ≤ B0) (cQ : 8 * R * B0 < 1 / 2)
    (hU : IsOpen U) (cfF : Qh ℝ 1 A U) :
    Qh ℝ 1 (aAT A) U ∧
      ∀ z ∈ U, ahO (aAT A) z = A z * aAT A z := by
  let E := Fin n → ℂ
  let P := aAT A
  have hP := d5U hR hB hA hs hb cQ
  have hPb (z : ℂ) : ‖P z‖ ≤ 2 := by
    have hh := norm_le_norm_sub_add (P z) (1 : E →L[ℂ] E)
    rw [norm_one] at hh
    linarith [hP.2.2.1 z]
  have ayH : AEStronglyMeasurable (fun z => A z * P z) volume :=
    hA.mul hP.1.aestronglyMeasurable
  have tU8 : Function.support (fun z => A z * P z) ⊆ closedBall (0 : ℂ) R :=
    (Function.support_mul_subset_left _ _).trans hs
  have tU9 (z : ℂ) : ‖A z * P z‖ ≤ B0 * 2 :=
    (norm_mul_le _ _).trans (mul_le_mul (hb z) (hPb z) (norm_nonneg _) hB)
  have aPw (v : E) : Qh ℝ 1 (fun z => P z v) U ∧
      ∀ z ∈ U, ahO (fun w => P w v) z = A z (P z v) := by
    let L (i : Fin n) : (E →L[ℂ] E) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℂ E v)
    have hF : Qr (fun z => P z v) :=
      (ContinuousLinearMap.apply ℂ E v).continuous.comp hP.1
    apply tU7 hU cfF hF
    · intro i
      have hm := (L i).continuous.comp_aestronglyMeasurable ayH
      have hsup := (Function.support_comp_subset (map_zero (L i))
        (fun z => A z * P z)).trans tU8
      have hbound (z : ℂ) : ‖L i (A z * P z)‖ ≤ ‖L i‖ * (B0 * 2) :=
        ((L i).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (tU9 z) (norm_nonneg _))
      exact (memLp_one_iff_integrable.mp
        (k2G hm hsup hbound 1)).locallyIntegrable
    · intro i φ hφ hφs _hφU
      exact tUY hR hB hA hs hb cQ (L i) φ hφ hφs
  let T : (E →L[ℂ] E) ≃L[ℂ] (Fin n → E) := ContinuousLinearEquiv.piRing (Fin n)
  have hPc : Qh ℝ 1 P U := by
    have ht : Qh ℝ 1 (fun z => T (P z)) U :=
      contDiffOn_pi.mpr (fun j => (aPw (Pi.single j 1)).1)
    have hh := (T.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn ht
    change Qh ℝ 1 (fun z => T.symm (T (P z))) U at hh
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hh
  refine ⟨hPc, ?_⟩
  intro z hz
  apply ContinuousLinearMap.ext
  intro v
  have hd := omX (ContinuousLinearMap.apply ℂ E v)
    ((hPc.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
  exact hd.symm.trans ((aPw v).2 z hz)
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
  {h : RiemannianMetric m (Qa ℝ (Fin m))}
theorem tQN
    (D : aO g) (D' : aO h)
    {f : Qa ℝ (Fin m) → M} {x : Qa ℝ (Fin m)}
    (hf : ∀ᶠ y in 𝓝 x, Qj (𝓡 m) (𝓡 n) ∞ f y)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : Qa ℝ (Fin m),
      h.inner y u v = g.inner (f y)
        (mfderiv (𝓡 m) (𝓡 n) f y u) (mfderiv (𝓡 m) (𝓡 n) f y v)) :
    let c := extChartAt (𝓡 n) (f x)
    let G := c ∘ f
    ∃ (gE : RiemannianMetric n (Qa ℝ (Fin n))) (DE : aO gE),
      (∀ᶠ y in 𝓝 (G x), ∀ u v : Qa ℝ (Fin n),
        gE.inner y u v = g.inner (c.symm y)
          (mfderiv (𝓡 n) (𝓡 n) c.symm y u) (mfderiv (𝓡 n) (𝓡 n) c.symm y v)) ∧
      ∀ u v w z : Qa ℝ (Fin m),
        D'.jW x u v w z =
          D.jW (f x)
            (mfderiv (𝓡 m) (𝓡 n) f x u) (mfderiv (𝓡 m) (𝓡 n) f x v)
            (mfderiv (𝓡 m) (𝓡 n) f x w) (mfderiv (𝓡 m) (𝓡 n) f x z) +
          g.inner (f x)
            (mfderiv (𝓡 n) (𝓡 n) c.symm (G x) (ayE DE D' G x u w))
            (mfderiv (𝓡 n) (𝓡 n) c.symm (G x) (ayE DE D' G x v z)) -
          g.inner (f x)
            (mfderiv (𝓡 n) (𝓡 n) c.symm (G x) (ayE DE D' G x u z))
            (mfderiv (𝓡 n) (𝓡 n) c.symm (G x) (ayE DE D' G x v w)) := by
  let c := extChartAt (𝓡 n) (f x)
  let G := c ∘ f
  have hsrc : ∀ᶠ y in 𝓝 x, f y ∈ c.source :=
    hf.self_of_nhds.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡 n) (f x))
  have hG : ∀ᶠ y in 𝓝 x, Qv ℝ ∞ G y := by
    filter_upwards [hf, hsrc] with y hfy hy
    have hy' : f y ∈ (chartAt (Qa ℝ (Fin n)) (f x)).source := by
      simpa only [c, extChartAt_source] using hy
    exact contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' hy').comp y hfy)
  have hψ : ∀ᶠ y in 𝓝 (G x), Qj (𝓡 n) (𝓡 n) ∞ c.symm y := by
    filter_upwards [extChartAt_target_mem_nhds' (mem_extChartAt_target (f x))] with y hy
    exact (contMDiffWithinAt_extChartAt_symm_target (n := ∞) (f x) hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hinv : ∀ᶠ y in 𝓝 (G x), (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    filter_upwards [extChartAt_target_mem_nhds' (mem_extChartAt_target (f x))] with y hy
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  have hcomp : c.symm ∘ G =ᶠ[𝓝 x] f := by
    filter_upwards [hsrc] with y hy
    exact c.left_inv hy
  have aMg : ∀ᶠ y in 𝓝 x, ∀ u v : Qa ℝ (Fin m),
      h.inner y u v = g.inner ((c.symm ∘ G) y)
        (mfderiv (𝓡 m) (𝓡 n) (c.symm ∘ G) y u)
        (mfderiv (𝓡 m) (𝓡 n) (c.symm ∘ G) y v) := by
    filter_upwards [d7, hcomp.eventually_nhds] with y hy heq u v
    change c.symm ∘ G =ᶠ[𝓝 y] f at heq
    rw [heq.self_of_nhds, heq.mfderiv_eq]
    exact hy u v
  obtain ⟨gE, DE, hE⟩ := fIT g (f x)
  refine ⟨gE, DE, hE, fun u v w z => ?_⟩
  have h := tQX D DE D' hG hψ hinv hE aMg u v w z
  have hpoint : (c.symm ∘ G) x = f x := hcomp.self_of_nhds
  rw [hpoint, hcomp.mfderiv_eq] at h
  exact h
end PoincareMT.ak2
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.atB
theorem k2t {h : ℝ → ℝ} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hs : s ∈ I) (hh : Qh ℝ ∞ h I)
    (hder : deriv h s ≠ 0) :
    ∃ e : Qs ℝ ℝ, (e : ℝ → ℝ) = h ∧ s ∈ e.source ∧
      e.source ⊆ I ∧ (∀ t ∈ e.source, deriv h t ≠ 0) ∧
      Qh ℝ ∞ e.symm e.target := by
  have hhs : Qv ℝ ∞ h s := (hh s hs).contDiffAt (hI.mem_nhds hs)
  have hds := (hhs.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hder
  let e₀ := hhs.toOpenPartialHomeomorph h hds (by simp)
  have hs₀ : s ∈ e₀.source := hhs.mem_toOpenPartialHomeomorph_source hds (by simp)
  let J := I ∩ (deriv h) ⁻¹' ({0}ᶜ)
  have hdh : ContDiffOn ℝ ∞ (deriv h) I := hh.deriv_of_isOpen hI (by simp)
  have hJ : IsOpen J := hdh.continuousOn.isOpen_inter_preimage
    hI isClosed_singleton.isOpen_compl
  let e := e₀.restrOpen J hJ
  have he : (e : ℝ → ℝ) = h := rfl
  have hsource : e.source = e₀.source ∩ J := rfl
  have hsub : e.source ⊆ I := fun _ ht => ht.2.1
  have hne (t : ℝ) (ht : t ∈ e.source) : deriv h t ≠ 0 := ht.2.2
  refine ⟨e, he, ⟨hs₀, hs, hder⟩, hsub, hne, ?_⟩
  intro y hy
  have ht := e.map_target hy
  have hd : Qv ℝ ∞ h (e.symm y) :=
    (hh _ (hsub ht)).contDiffAt (hI.mem_nhds (hsub ht))
  apply (e.contDiffAt_symm_deriv (hne _ ht) hy ?_ ?_).contDiffWithinAt
  · simpa only [he] using (hd.differentiableAt (by simp)).hasDerivAt
  · simpa only [he] using hd
theorem jrZ {c : ℝ → lQ} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hs : s ∈ I) (hc : Qh ℝ ∞ c I)
    (hder : deriv c s ≠ 0) :
    ∃ (j : Fin 3) (U : Set lQ) (J : Set ℝ)
      (sigma : lQ → ℝ) (V : lQ → lQ),
      IsOpen U ∧ IsOpen J ∧ c s ∈ U ∧ s ∈ J ∧ J ⊆ I ∧ MapsTo c J U ∧
      Qh ℝ ∞ sigma U ∧ Qh ℝ ∞ V U ∧
      (∀ t ∈ J, sigma (c t) = t) ∧
      (∀ q ∈ U, sigma q ∈ J ∧ V q = deriv c (sigma q) ∧ V q j ≠ 0) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, deriv c s j ≠ 0 := by
    by_contra h
    push Not at h
    apply hder
    ext j
    exact h j
  let pr : lQ →L[ℝ] ℝ := EuclideanSpace.proj j
  let h : ℝ → ℝ := fun t => c t j
  have hhc : Qh ℝ ∞ h I := pr.contDiff.comp_contDiffOn hc
  have hcd (t : ℝ) (ht : t ∈ I) : Ja ℝ c t :=
    ((hc t ht).contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)
  have hd (t : ℝ) (ht : t ∈ I) : deriv h t = deriv c t j :=
    (pr.hasFDerivAt.comp_hasDerivAt t (hcd t ht).hasDerivAt).deriv
  obtain ⟨e, he, hse, hsub, hne, hinv⟩ :=
    k2t hI hs hhc (by rwa [hd s hs])
  let U : Set lQ := pr ⁻¹' e.target
  let sigma : lQ → ℝ := fun q => e.symm (pr q)
  let V : lQ → lQ := fun q => deriv c (sigma q)
  have hU : IsOpen U := e.open_target.preimage pr.continuous
  have hsig : Qh ℝ ∞ sigma U :=
    hinv.comp pr.contDiff.contDiffOn (fun _ hq => hq)
  have dPg (q : lQ) (hq : q ∈ U) : sigma q ∈ e.source := e.map_target hq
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
theorem tQK
    {c b : ℝ → lQ} {I J : Set ℝ} {U : Set lQ}
    {sigma : lQ → ℝ} {V : lQ → lQ} {a : ℝ}
    (hI : IsOpen I) (hU : IsOpen U) (hc : Qh ℝ ∞ c I)
    (oO : Qh ℝ ∞ sigma U) (hb : Ja ℝ b a)
    (hba : b a ∈ U) (u7 : sigma (b a) ∈ I)
    (hinv : ∀ t ∈ J, sigma (c t) = t)
    (hV : V (b a) = deriv c (sigma (b a)))
    (afn : ∀ᶠ t in 𝓝 a, b t ∈ c '' J) :
    ∃ r : ℝ, deriv b a = r • V (b a) := by
  have hsig : Ja ℝ sigma (b a) :=
    ((oO _ hba).contDiffAt (hU.mem_nhds hba)).differentiableAt (by simp)
  have hp := hsig.comp a hb
  have aak : Ja ℝ c (sigma (b a)) :=
    ((hc _ u7).contDiffAt (hI.mem_nhds u7)).differentiableAt (by simp)
  have heq : (fun t => c (sigma (b t))) =ᶠ[𝓝 a] b := by
    filter_upwards [afn] with t ht
    obtain ⟨u, hu, he⟩ := ht
    rw [← he, hinv u hu]
  have hderiv := (aak.hasDerivAt.scomp a hp.hasDerivAt).congr_of_eventuallyEq heq.symm
  refine ⟨deriv (fun t => sigma (b t)) a, ?_⟩
  rw [hV]
  exact hderiv.deriv
end PoincareMT.atB
end
end
section
open Set Metric Filter MeasureTheory Complex
open scoped Topology ContDiff Convolution SchwartzMap
namespace PoincareMT.avb
open amO
private theorem t4A {h : ℂ → ℂ} {R S : ℝ}
    (hs : Function.support h ⊆ closedBall (0 : ℂ) R)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) S) :
    av2 h z = (Real.pi : ℂ)⁻¹ *
      (h ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
        (closedBall (0 : ℂ) (R + S)).indicator (fun w => w⁻¹)) z := by
  rw [av2, smul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with w
  change (z - w)⁻¹ * h w =
    h w * (closedBall (0 : ℂ) (R + S)).indicator (fun v => v⁻¹) (z - w)
  by_cases hw : h w = 0
  · rw [hw, mul_zero, zero_mul]
  · have hwr := mem_closedBall_zero_iff.mp (hs hw)
    have hzr := mem_closedBall_zero_iff.mp hz
    have hzw : z - w ∈ closedBall (0 : ℂ) (R + S) :=
      mem_closedBall_zero_iff.mpr ((norm_sub_le z w).trans (by linarith))
    rw [indicator_of_mem hzw, mul_comm]
theorem t4B {h : ℂ → ℂ} {R : ℝ}
    (hh : Integrable h volume)
    (hs : Function.support h ⊆ closedBall (0 : ℂ) R) :
    LocallyIntegrable (av2 h) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨S, _hS, hKS⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℂ)
  let k := (closedBall (0 : ℂ) (R + S)).indicator (fun w : ℂ => w⁻¹)
  have hk : Integrable k volume :=
    (fdJ.integrableOn_isCompact
      (isCompact_closedBall (0 : ℂ) (R + S))).integrable_indicator
      isClosed_closedBall.measurableSet
  have hconv := (hh.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hk).const_mul
    (Real.pi : ℂ)⁻¹
  apply hconv.integrableOn.congr
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  exact (t4A hs (ball_subset_closedBall (hKS hz))).symm
private theorem t4C {h : ℂ → ℂ} {R : ℝ}
    (hh : Integrable h volume) (hs : Function.support h ⊆ closedBall (0 : ℂ) R)
    {φ : ℂ → ℂ} (hφ : Qt ℝ 1 φ) (hφs : Qm φ) :
    Integrable (fun p : ℂ × ℂ => ahO φ p.1 * ((p.1 - p.2)⁻¹ * h p.2))
      (volume.prod volume) := by
  obtain ⟨S, _hS, hS⟩ := hφs.isCompact.isBounded.subset_ball_lt 0 (0 : ℂ)
  let k := (closedBall (0 : ℂ) (R + S)).indicator (fun w : ℂ => w⁻¹)
  have hk : Integrable k volume :=
    (fdJ.integrableOn_isCompact
      (isCompact_closedBall (0 : ℂ) (R + S))).integrable_indicator
      isClosed_closedBall.measurableSet
  have hbase : Integrable (fun p : ℂ × ℂ => h p.2 * k (p.1 - p.2))
      (volume.prod volume) := hh.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hk
  have hbar := eL5 hφ
  obtain ⟨B, hB⟩ := hbar.norm.bddAbove_range_of_hasCompactSupport
    (h4Y hφs).norm
  have hbound : ∀ᵐ p : ℂ × ℂ ∂volume.prod volume, ‖ahO φ p.1‖ ≤ B :=
    Eventually.of_forall fun p => hB ⟨p.1, rfl⟩
  have hi := hbase.mul_bdd (hbar.comp continuous_fst).aestronglyMeasurable hbound
  apply hi.congr
  filter_upwards [] with p
  dsimp only [Function.comp_apply]
  by_cases hh0 : h p.2 = 0
  · simp only [hh0, zero_mul, mul_zero]
  by_cases hφ0 : ahO φ p.1 = 0
  · simp only [hφ0, zero_mul, mul_zero]
  have hz : p.1 ∈ tsupport φ := by
    by_contra hnot
    apply hφ0
    change bfo (fderiv ℝ φ p.1) = 0
    rw [fderiv_of_notMem_tsupport ℝ hnot, map_zero]
  have hzw : p.1 - p.2 ∈ closedBall (0 : ℂ) (R + S) := by
    have hwr := mem_closedBall_zero_iff.mp (hs hh0)
    have hzr := mem_ball_zero_iff.mp (hS hz)
    exact mem_closedBall_zero_iff.mpr ((norm_sub_le p.1 p.2).trans (by linarith))
  dsimp only [k]
  rw [indicator_of_mem hzw]
  ring
theorem t4D {h : ℂ → ℂ} {R : ℝ}
    (hh : Integrable h volume) (hs : Function.support h ⊆ closedBall (0 : ℂ) R)
    (φ : ℂ → ℂ) (hφ : Qt ℝ 1 φ) (hφs : Qm φ) :
    (∫ z, ahO φ z * av2 h z) = -(∫ z, φ z * h z) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinv (w : ℂ) : (∫ z : ℂ, (z - w)⁻¹ * ahO φ z) =
      -(Real.pi : ℂ) * φ w := by
    have adD := onc hφ hφs w
    simp only [av2, smul_eq_mul] at adD
    have hJ : (∫ z : ℂ, (w - z)⁻¹ * ahO φ z) = (Real.pi : ℂ) * φ w := by
      calc
        _ = (Real.pi : ℂ) * ((Real.pi : ℂ)⁻¹ *
            (∫ z : ℂ, (w - z)⁻¹ * ahO φ z)) := by field_simp
        _ = _ := by rw [adD]
    calc
      _ = -(∫ z : ℂ, (w - z)⁻¹ * ahO φ z) := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards [] with z
        rw [← neg_sub w z, inv_neg, neg_mul]
      _ = _ := by rw [hJ, neg_mul]
  have hpoint (z : ℂ) : ahO φ z * av2 h z =
      (Real.pi : ℂ)⁻¹ * ∫ w, ahO φ z * ((z - w)⁻¹ * h w) := by
    simp only [av2, smul_eq_mul, integral_const_mul]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul, integral_integral_swap (t4C hh hs hφ hφs)]
  have hinner (w : ℂ) : (∫ z, ahO φ z * ((z - w)⁻¹ * h w)) =
      -(Real.pi : ℂ) * (φ w * h w) := by
    calc
      _ = (∫ z : ℂ, (z - w)⁻¹ * ahO φ z) * h w := by
        rw [← integral_mul_const]
        apply integral_congr_ae
        filter_upwards [] with z
        ring
      _ = _ := by rw [hinv]; ring
  simp_rw [hinner]
  rw [integral_const_mul]
  field_simp
theorem opH {W h : ℂ → ℂ} {U : Set ℂ} {R : ℝ}
    (hW : LocallyIntegrable W volume) (hh : Integrable h volume)
    (hs : Function.support h ⊆ closedBall (0 : ℂ) R) (hU : IsOpen U)
    (aaj : ∀ ψ : 𝓢(ℂ, ℂ), Qm (ψ : ℂ → ℂ) →
      tsupport (ψ : ℂ → ℂ) ⊆ U →
        (∫ z, ahO ψ z * W z) = -(∫ z, ψ z * h z))
    {x : ℂ} (hx : x ∈ U) :
    ∃ r > 0, ∃ H : ℂ → ℂ, Qt ℝ ∞ H ∧ DifferentiableOn ℂ H (ball x r) ∧
      ∀ᵐ z ∂volume.restrict (ball x r), W z = av2 h z + H z := by
  let V := U ∩ ball x 1
  let D := closedBall x 2
  let F := D.indicator (fun z => W z - av2 h z)
  have hC := t4B hh hs
  have hF : Integrable F volume :=
    ((hW.sub hC).integrableOn_isCompact (isCompact_closedBall x 2)).integrable_indicator
      isClosed_closedBall.measurableSet
  have hV : IsOpen V := hU.inter isOpen_ball
  have hxV : x ∈ V := ⟨hx, mem_ball_self (by norm_num)⟩
  have h6c (ψ : 𝓢(ℂ, ℂ)) (hψ : Qm (ψ : ℂ → ℂ))
      (hψV : tsupport (ψ : ℂ → ℂ) ⊆ V) : (∫ z, ahO ψ z * F z) = 0 := by
    have hd := eL5 (ψ.smooth 1)
    have hds := h4Y hψ
    have hiW : Integrable (fun z => ahO ψ z * W z) volume := by
      simpa only [smul_eq_mul] using hW.integrable_smul_left_of_hasCompactSupport hd hds
    have hiC : Integrable (fun z => ahO ψ z * av2 h z) volume := by
      simpa only [smul_eq_mul] using hC.integrable_smul_left_of_hasCompactSupport hd hds
    have heq : (∫ z, ahO ψ z * F z) =
        (∫ z, ahO ψ z * W z) - ∫ z, ahO ψ z * av2 h z := by
      rw [← integral_sub hiW hiC]
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : z ∈ D
      · simp only [F, indicator_of_mem hz, mul_sub]
      · have hd0 : ahO ψ z = 0 := by
          change bfo (fderiv ℝ ψ z) = 0
          have hnot : z ∉ tsupport (ψ : ℂ → ℂ) := by
            intro hzψ
            apply hz
            have hz1 := (hψV hzψ).2
            exact ball_subset_closedBall ((ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)) hz1)
          rw [fderiv_of_notMem_tsupport ℝ hnot, map_zero]
        simp only [hd0, zero_mul, sub_self]
    rw [heq, aaj ψ hψ (hψV.trans inter_subset_left),
      t4D hh hs ψ (ψ.smooth 1) hψ, sub_self]
  obtain ⟨r, hr, H, hH, cZE, heq⟩ := t4E hF hV h6c hxV
  have hr' : 0 < min r 1 := lt_min hr (by norm_num)
  have cQ : ball x (min r 1) ⊆ ball x r := ball_subset_ball (min_le_left _ _)
  refine ⟨min r 1, hr', H, hH, cZE.mono cQ, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset cQ heq,
    ae_restrict_mem measurableSet_ball] with z hz aYy
  have hzD : z ∈ D := ball_subset_closedBall
    ((ball_subset_ball ((min_le_right r 1).trans (by norm_num : (1 : ℝ) ≤ 2))) aYy)
  change D.indicator (fun z => W z - av2 h z) z = H z at hz
  rw [indicator_of_mem hzD] at hz
  linear_combination hz
end PoincareMT.avb
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
  {circumference t : ℝ} {P : oY.ac5 F circumference}
  {c0 c1 : ℝ → P.charts.Point}
  {A : agw (P.flow.metric t) c0 c1}
  {ad9 agM : yW (M := M)}
theorem onr
    (projection : h5d P t)
    (gluing : k3e P t A ad9 agM)
    (D0 : aok (F.metric t) ad9) :
    ∃ _D1 : aok (F.metric t) agM,
      0 ≤ als (F.metric t) agM ∧
        |als (F.metric t) agM - als (F.metric t) ad9| ≤
          A.area := by
  obtain ⟨D1, _⟩ := gluing.forward 1 zero_lt_one D0
  obtain ⟨_, B, _, aeW, _, hle⟩ := projection c0 c1 A
  refine ⟨D1, kJ3 _ _ D1, ?_⟩
  exact (gluing.infimum ⟨D0⟩ ⟨D1⟩).trans (aeW.symm.trans_le hle)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped ContDiff
namespace PoincareMT
theorem hO7 {N : ℕ} (hN : 0 < N) (x : ℝ) (j : ℤ) :
    aM1 N (x + (j : ℝ) * agY N) =
      aM1 N x + (j : ℝ) * agY N := by
  have hp : Function.Periodic (fun y => aM1 N y - y) (agY N) := by
    intro y
    change aM1 N (y + agY N) - (y + agY N) =
      aM1 N y - y
    rw [kWr hN]
    ring
  have h := hp.int_mul j x
  linarith
theorem hO6 {N : ℕ} (hN : 0 < N) (j : ℤ) :
    aM1 N ((j : ℝ) * agY N) = (j : ℝ) * agY N := by
  simpa only [zero_add, gqS] using hO7 hN 0 j
theorem tCi {N : ℕ} (hN : 0 < N) {i : ℕ} (hi : 0 < i) (j : ℤ) :
    iteratedDeriv i (aM1 N) ((j : ℝ) * agY N) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [iteratedDeriv_succ']
  have hd : deriv (aM1 N) = aPH N :=
    funext fun x => (fcv N x).deriv
  rw [hd]
  exact fHo hN k j
theorem hO5 {N : ℕ} (hN : 0 < N) (j : ℤ) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (agY N)) :
    aM1 N ((j : ℝ) * agY N + s) - (j : ℝ) * agY N ∈
      Set.Icc 0 (agY N) := by
  rw [add_comm ((j : ℝ) * agY N) s,
    hO7 hN, add_sub_cancel_right]
  have hleft := (fHp hN).monotone hs.1
  have hright := (fHp hN).monotone hs.2
  have j6 : aM1 N (agY N) = agY N := by
    simpa only [Int.cast_one, one_mul] using hO6 hN 1
  exact ⟨by simpa only [gqS] using hleft, by simpa only [j6] using hright⟩
theorem tCj {N : ℕ} (hN : 0 < N) (j : ℤ) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (agY N)) :
    aM1 N ((j : ℝ) * agY N + s) - (j : ℝ) * agY N ∈
      Set.Ioo 0 (agY N) := by
  rw [add_comm ((j : ℝ) * agY N) s,
    hO7 hN, add_sub_cancel_right]
  have hleft := fHp hN hs.1
  have hright := fHp hN hs.2
  have j6 : aM1 N (agY N) = agY N := by
    simpa only [Int.cast_one, one_mul] using hO6 hN 1
  exact ⟨by simpa only [gqS] using hleft, by simpa only [j6] using hright⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
namespace PoincareMT
theorem tBS {N : ℕ} (hN : 0 < N) : odL N where
  tBh := gqQ hN
  smooth := d45 N
  periodic := hOX hN
  nonnegative := kWq hN
  positive := fun _ hx => tBX hN hx
  symmetric := odW hN
  tBi := odX hN
  flat := fHo hN
  tBj := joS hN
  tBk := gqR N
  tBl := fcv N
  tBm := fHp hN
  tBn := gqS N
  tBo := kWr hN
  tBp := kWs hN
  tBq := fHq hN
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b T : ℝ} (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
  (hc : akG F c (Icc a T))
include hc
theorem h1W {t : ℝ} (ht : t ∈ Icc a T) (x : ℝ) :
    0 < oc F c t x :=
  Real.sqrt_pos.mpr ((F.metric t).pos _ _ (hc.immersed t ht x))
theorem k0B {t : ℝ} (ht : t ∈ Icc a T) (x : ℝ) :
    (F.metric t).cV (c x t) (afv F c t x) = 1 := by
  have hv := (h1W F c hc ht x).ne'
  have hinner : (F.metric t).inner (c x t) (afv F c t x)
      (afv F c t x) = 1 := by
    simp only [afv, map_smul, smul_apply, smul_eq_mul]
    rw [← oY.cr6 F c t x]
    field_simp
  rw [RiemannianMetric.cV, hinner, Real.sqrt_one]
theorem k0D (hT : a < T)
    (Y Z : (z : ℝ × ℝ) → Qb (𝓡 n) (c z.1 z.2))
    (hY : Qf (fun z : ℝ × ℝ =>
      (⟨c z.1 z.2, Y z⟩ : TangentBundle (𝓡 n) M)) (univ ×ˢ Icc a T))
    (hZ : Qf (fun z : ℝ × ℝ =>
      (⟨c z.1 z.2, Z z⟩ : TangentBundle (𝓡 n) M)) (univ ×ˢ Icc a T)) :
    Qf (fun z : ℝ × ℝ =>
      (F.metric z.2).inner (c z.1 z.2) (Y z) (Z z)) (univ ×ˢ Icc a T) := by
  exact oY.k1R
    (bkh F a T hc.aIH hT) c hc.continuous Y Z hY hZ
theorem h2j (hT : a < T) :
    Qf (fun z : ℝ × ℝ => oc F c z.2 z.1) (univ ×ˢ Icc a T) :=
  (k0D F c hc hT _ _
    hc.bbX hc.bbX).sqrt
theorem h1Y (hT : a < T) :
    Qf (fun z : ℝ × ℝ => abB F c z.2 z.1)
      (univ ×ˢ Icc a T) :=
  k0D F c hc hT _ _
    hc.bdC hc.bdC
theorem ojU (hT : a < T) :
    Qf (fun z : ℝ × ℝ => ah2 F c z.2 z.1) (univ ×ˢ Icc a T) :=
  (h1Y F c hc hT).sqrt
theorem ojx (hT : a < T) (epsilon : ℝ) :
    Qf (fun z : ℝ × ℝ => ati F c epsilon z.2 z.1)
      (univ ×ˢ Icc a T) :=
  ((h1Y F c hc hT).add continuousOn_const).sqrt
theorem tPr (hT : a < T) :
    Qf (aik F c) (Icc a T) :=
  (h2j F c hc hT).epT 0 c9
theorem tPs (hT : a < T) :
    Qf (aDk F c) (Icc a T) :=
  ((ojU F c hc hT).mul
    (h2j F c hc hT)).epT 0 c9
theorem okJ (hT : a < T) :
    Qf (fun t => ∫ x in (0 : ℝ)..c9,
      abB F c t x * oc F c t x) (Icc a T) :=
  ((h1Y F c hc hT).mul
    (h2j F c hc hT)).epT 0 c9
theorem tPt (hT : a < T) :
    Qu (fun t => ∫ x in (0 : ℝ)..c9,
      abB F c t x * oc F c t x) MeasureTheory.volume a T :=
  ContinuousOn.intervalIntegrable_of_Icc hT.le (okJ F c hc hT)
end PoincareMT.u9
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Metric
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold
private theorem soU
    {E : Type*} [Qk E] [Qq ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} (hU : IsOpen U) {F : ℝ → E → E}
    (hF : Qh ℝ ∞ (Function.uncurry F) U) {s : ℝ} {x₀ : E}
    (hx₀ : (s, x₀) ∈ U) :
    ∃ (V : Set E) (δ : ℝ) (Φ : E × ℝ → E),
      IsOpen V ∧ x₀ ∈ V ∧ 0 < δ ∧
      Qh ℝ ∞ Φ (V ×ˢ Ioo (s - δ) (s + δ)) ∧
      (∀ x ∈ V, Φ (x, s) = x) ∧
      (∀ x ∈ V, ∀ t ∈ Ioo (s - δ) (s + δ), (t, Φ (x, t)) ∈ U) ∧
      (∀ x ∈ V, ∀ t ∈ Ioo (s - δ) (s + δ),
        Qi (fun r => Φ (x, r)) (F t (Φ (x, t))) t) := by
  obtain ⟨d, hd, hdU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx₀)
  let χ : ContDiffBump (s, x₀) :=
    { rIn := d / 2
      rOut := d
      rIn_pos := half_pos hd
      rIn_lt_rOut := half_lt_self hd }
  let G : ℝ × E → E := fun p => χ p • F p.1 p.2
  have hχU : tsupport (χ : ℝ × E → ℝ) ⊆ U := by
    rw [χ.tsupport_eq]
    exact hdU
  have hG : Qt ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ tsupport (χ : ℝ × E → ℝ)
    · exact χ.contDiff.contDiffAt.smul (hF.contDiffAt (hU.mem_nhds (hχU hp)))
    · have heq : G =ᶠ[𝓝 p] (fun _ => (0 : E)) := by
        filter_upwards [(isClosed_tsupport (χ : ℝ × E → ℝ)).isOpen_compl.mem_nhds hp]
          with y hy
        change χ y • F y.1 y.2 = 0
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hGF : EqOn G (Function.uncurry F) (ball (s, x₀) (d / 2)) := by
    intro p hp
    change χ p • F p.1 p.2 = F p.1 p.2
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hp), one_smul]
  obtain ⟨r, ε, hr, hε, Φ, hΦ, ρ, T, hρ, hT, hρr, hTε, bnV⟩ :=
    Poincare.ODE.aOT.nLJ
      (f := fun t x => G (t, x)) (t₀ := s) (x₀ := x₀) hG
  let D : Set (E × ℝ) := ball x₀ ρ ×ˢ Ioo (s - T) (s + T)
  let W : Set (E × ℝ) := D ∩ (fun q => (q.2, Φ q)) ⁻¹' ball (s, x₀) (d / 2)
  have amu : IsOpen W :=
    (continuousOn_snd.prodMk bnV.continuousOn).isOpen_inter_preimage
      (isOpen_ball.prod isOpen_Ioo) isOpen_ball
  have bzG : (x₀, s) ∈ W := by
    refine ⟨⟨mem_ball_self hρ, ⟨by linarith, by linarith⟩⟩, ?_⟩
    change (s, Φ (x₀, s)) ∈ ball (s, x₀) (d / 2)
    rw [hΦ.eGY x₀ (mem_closedBall_self hr.le)]
    exact mem_ball_self (half_pos hd)
  obtain ⟨a, ha, haW⟩ := Metric.isOpen_iff.mp amu (x₀, s) bzG
  have hsub : ball x₀ a ×ˢ Ioo (s - a) (s + a) ⊆ W := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    apply haW
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq]
    exact ⟨hx, abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have oC : ∀ x ∈ ball x₀ a, Φ (x, s) = x := by
    intro x hx
    have hxρ := (hsub (show (x, s) ∈ _ from ⟨hx, ⟨by linarith, by linarith⟩⟩)).1.1
    exact hΦ.eGY x (ball_subset_closedBall (ball_subset_ball hρr hxρ))
  refine ⟨ball x₀ a, a, Φ, isOpen_ball, mem_ball_self ha, ha,
    bnV.mono (fun q hq => (hsub hq).1), oC, ?_, ?_⟩
  · intro x hx t ht
    exact hdU (closedBall_subset_closedBall (by linarith)
      (ball_subset_closedBall (hsub (show (x, t) ∈ _ from ⟨hx, ht⟩)).2))
  · intro x hx t ht
    have hq := hsub (show (x, t) ∈ _ from ⟨hx, ht⟩)
    have htε : t ∈ Ioo (s - ε) (s + ε) :=
      ⟨by linarith [hq.1.2.1], by linarith [hq.1.2.2]⟩
    have hderiv := hΦ.hasDerivWithinAt x
      (ball_subset_closedBall (ball_subset_ball hρr hq.1.1)) t
      (Ioo_subset_Icc_self htε)
    have hderiv' := hderiv.hasDerivAt (Icc_mem_nhds htε.1 htε.2)
    rw [show G (t, Φ (x, t)) = F t (Φ (x, t)) from hGF hq.2] at hderiv'
    exact hderiv'
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem nLC
    {J : Set ℝ} (hJ : IsOpen J)
    {X : ℝ → (x : M) → Qb (𝓡 n) x}
    (hX : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun tx : ℝ × M => (⟨tx.2, X tx.1 tx.2⟩ : TangentBundle (𝓡 n) M))
      (J ×ˢ univ))
    {s : ℝ} (hs : s ∈ J) (p : M) :
    ∃ (V : Set M) (δ : ℝ) (Φ : ℝ × M → M),
      IsOpen V ∧ p ∈ V ∧ 0 < δ ∧ Ioo (s - δ) (s + δ) ⊆ J ∧
      Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ
        (Ioo (s - δ) (s + δ) ×ˢ V) ∧
      (∀ y ∈ V, Φ (s, y) = y) ∧
      ∀ y ∈ V, ∀ t ∈ Ioo (s - δ) (s + δ),
        HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun r => Φ (r, y)) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ (t, y)))) := by
  let E := Qa ℝ (Fin n)
  let c := extChartAt (𝓡 n) p
  have lC : Qg (𝓡 n) (𝓡 n) ∞ c c.source := by
    simpa only [c, extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓡 n) (x := p) (n := ∞))
  have hc (y : M) (hy : y ∈ c.source) : Qj (𝓡 n) (𝓡 n) ∞ c y :=
    lC.contMDiffAt (extChartAt_source_mem_nhds' hy)
  have hci (z : E) (hz : z ∈ c.target) : Qj (𝓡 n) (𝓡 n) ∞ c.symm z :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) p hz).contMDiffAt
      (extChartAt_target_mem_nhds' hz)
  let F : ℝ → E → E := fun t z =>
    mfderiv (𝓡 n) (𝓡 n) c (c.symm z) (X t (c.symm z))
  have hF : Qh ℝ ∞ (Function.uncurry F) (J ×ˢ c.target) := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    have hbase : Qj (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
        (fun q : ℝ × E => c.symm q.2) (t, z) :=
      (hci z hz).comp (t, z) contMDiffAt_snd
    have u7 : Qj (𝓘(ℝ, ℝ).prod (𝓡 n))
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun q : ℝ × E => (q.1, c.symm q.2)) (t, z) :=
      contMDiffAt_fst.prodMk hbase
    have hX' := (hX.contMDiffAt
      ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)).comp (t, z) u7
    have hmf := ((hc _ (c.map_target hz)).mfderiv_const (m := ∞) (by simp)).comp
      (t, z) hbase
    have hd := hmf.clm_apply_of_inCoordinates hX'
      ((hc _ (c.map_target hz)).comp (t, z) hbase)
    have jU := (contMDiff_snd_tangentBundle_modelSpace E (𝓡 n)).contMDiffAt.comp _ hd
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at jU
    exact jU.contDiffAt.contDiffWithinAt
  have hpush (t : ℝ) (z : E) (hz : z ∈ c.target) :
      mfderiv (𝓡 n) (𝓡 n) c.symm z (F t z) = X t (c.symm z) := by
    have h := congrArg (fun L => L (X t (c.symm z)))
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 n)
        (c.map_target hz))
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
      ContinuousLinearMap.comp_apply] at h
    change mfderiv (𝓡 n) (𝓡 n) c.symm (c (c.symm z)) (F t z) =
      X t (c.symm z) at h
    rw [c.right_inv hz] at h
    exact h
  obtain ⟨B, δ, q, hB, hpB, hδ, hq, hq0, hqmem, bZu⟩ :=
    soU (hJ.prod (isOpen_extChartAt_target p))
      hF (show (s, c p) ∈ J ×ˢ c.target from ⟨hs, mem_extChartAt_target p⟩)
  let V := c.source ∩ c ⁻¹' B
  have hV : IsOpen V :=
    lC.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_source p) hB
  let Φ : ℝ × M → M := fun z => c.symm (q (c z.2, z.1))
  have hΦ : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ
      (Ioo (s - δ) (s + δ) ×ˢ V) := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    have hp : Qj (𝓘(ℝ, ℝ).prod (𝓡 n))
        ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M => (c z.2, z.1)) (t, y) :=
      ((hc y hy.1).comp (t, y) contMDiffAt_snd).prodMk contMDiffAt_fst
    have hqm : Qj ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞ q (c y, t) := by
      have hqd := hq.contDiffAt ((hB.prod isOpen_Ioo).mem_nhds
        (show (c y, t) ∈ B ×ˢ Ioo (s - δ) (s + δ) from ⟨hy.2, ht⟩))
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hqd.contMDiffAt
    exact ((hci _ (hqmem _ hy.2 t ht).2).comp (t, y)
      (hqm.comp (t, y) hp)).contMDiffWithinAt
  refine ⟨V, δ, Φ, hV, ⟨mem_extChartAt_source p, hpB⟩, hδ,
    (fun t ht => (hqmem _ hpB t ht).1), hΦ, ?_, ?_⟩
  · intro y hy
    change c.symm (q (c y, s)) = y
    rw [hq0 _ hy.2, c.left_inv hy.1]
  · intro y hy t ht
    have hd := ((hci _ (hqmem _ hy.2 t ht).2).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      (bZu _ hy.2 t ht).hasFDerivAt.hasMFDerivAt
    apply hd.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro a
    change ℝ at a
    change mfderiv (𝓡 n) (𝓡 n) c.symm (q (c y, t)) (a • F t (q (c y, t))) =
      a • X t (c.symm (q (c y, t)))
    rw [map_smul, hpush _ _ (hqmem _ hy.2 t ht).2]
end Poincare.Manifold
end
end
section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aO
private theorem cSFₚ
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qb (𝓡 n) x)) :
    D.aF x = ∑ i, ∑ j,
      (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j * D.e4 x (b i) (b j) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let B := ∑ i, D.a3N x
    (g.orthonormalBasis x i) (g.orthonormalBasis x i)
  have h := cew (E := Qb (𝓡 n) x)
    B b (g.orthonormalBasis x)
  change (∑ i, B (g.orthonormalBasis x i) (g.orthonormalBasis x i)) =
    ∑ i, ∑ j, (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j * B (b i) (b j) at h
  simpa only [B, LinearMap.sum_apply, bEt,
    e4, aF] using h
theorem yDb
    {n : ℕ} {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ i, aO (aa1 i)) (D : aO g)
    (a75 : α → Qa ℝ (Fin n)) (x : Qa ℝ (Fin n))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qa ℝ (Fin n)))
    (qO : ∀ r : ℕ, r ≤ 2 → ∀ a c : ι,
      Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (aa1 i).inner y (b a) (b c)) (a75 i)) l
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x))) :
    Tendsto (fun i => (aiq i).aF (a75 i)) l (𝓝 (D.aF x)) := by
  classical
  obtain ⟨hzero, hone, htwo⟩ :=
    RiemannianMetric.p40 a75 x b qO
  let bvd : α → Matrix ι ι ℝ := fun k i j => (aa1 k).inner (a75 k) (b i) (b j)
  let G : Matrix ι ι ℝ := fun i j => g.inner x (b i) (b j)
  have a7E : Tendsto bvd l (𝓝 G) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact ((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.continuousAt.tendsto.comp
      ((ContinuousLinearMap.apply ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ)
        (b i)).continuous.continuousAt.tendsto.comp hzero))
  have hdet : G.det ≠ 0 := by
    let : Bundle.RiemannianBundle
        (Qb (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change (Matrix.gram ℝ (show Module.Basis ι ℝ (TangentSpace (𝓡 n) x) from b)).det ≠ 0
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr b.linearIndependent
  have hinv : Tendsto (fun k => (bvd k)⁻¹) l (𝓝 G⁻¹) := by
    apply (continuousAt_matrix_inv G ?_).tendsto.comp a7E
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hdet
  have asQ (u v : Qa ℝ (Fin n)) :
      Tendsto (fun i => (aiq i).e4 (a75 i) u v) l (𝓝 (D.e4 x u v)) := by
    have heq (g' : RiemannianMetric n (Qa ℝ (Fin n)))
        (D' : aO g') (y : Qa ℝ (Fin n)) :=
      D'.fmf y b (D'.bRY y).choose
        (D'.bRY y).choose_spec u v
    simp_rw [heq]
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv i)) j).mul
      (p41 aiq D a75 x u (b i) v (b j)
        hzero hone htwo)
  simp_rw [cSFₚ _ _ b]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv i)) j).mul (asQ (b i) (b j))
end PoincareMT.aO
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def bDx : mO :=
  ⟨Iic 0, ordConnected_Iic, ⟨-1, by norm_num, 0, by simp, by norm_num⟩⟩
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qo M] [Qx M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qy M]
omit [T2Space M] [SecondCountableTopology M] [Qy M] in
theorem aBl.yzL
    {F G : bY n M (Iic 0)} {κ Q b : ℝ}
    (hF : aBl F κ) (hQ : 0 < Q) (hb : b ≤ 0)
    (atI : ∀ s : ℝ, aI5 (F.metric (b + s / Q))
      (G.metric s) (Diffeomorph.refl (𝓡 n) M ∞) Q) :
    aBl G κ := by
  intro r₀ _ t ht p r hr _ kq
  have hq : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hr' : 0 < r / Real.sqrt Q := div_pos hr hq
  have ht' : b + t / Q ≤ 0 := add_nonpos hb (div_nonpos_of_nonpos_of_nonneg ht hQ.le)
  have hrad : (r / Real.sqrt Q) ^ 2 = r ^ 2 / Q := by
    rw [div_pow, Real.sq_sqrt hQ.le]
  have hball : (F.metric (b + t / Q)).ball p (r / Real.sqrt Q) =
      (G.metric t).ball p r := by
    have h := (atI t).ceW p (r / Real.sqrt Q)
    simpa only [Diffeomorph.coe_refl, id_eq, image_id', mul_div_cancel₀ r hq.ne'] using h
  have hnorm (s : ℝ) (x : M) :
      (G.connection s).iQ x =
        (F.connection (b + s / Q)).iQ x / Q := by
    simpa only [Diffeomorph.coe_refl, id_eq] using
      (atI s).bEU (F.connection (b + s / Q)) (G.connection s) x
  have bl8 : ∀ s ∈ Ioc (b + t / Q - (r / Real.sqrt Q) ^ 2) (b + t / Q),
      ∀ x ∈ (F.metric (b + t / Q)).ball p (r / Real.sqrt Q),
        |(F.connection s).iQ x| ≤ (r / Real.sqrt Q)⁻¹ ^ 2 := by
    intro s hs x hx
    have htime : Q * (s - b) ∈ Ioc (t - r ^ 2) t := by
      rw [hrad] at hs
      constructor
      · have h := mul_lt_mul_of_pos_left hs.1 hQ
        field_simp at h
        nlinarith
      · have h := mul_le_mul_of_nonneg_left hs.2 hQ.le
        field_simp at h
        nlinarith
    have h := kq (Q * (s - b)) htime x (hball ▸ hx)
    have aI4 : b + Q * (s - b) / Q = s := by field_simp; ring
    rw [hnorm, aI4, abs_div, abs_of_pos hQ] at h
    have hbound := (div_le_iff₀ hQ).mp h
    have aao : r⁻¹ ^ 2 * Q = (r / Real.sqrt Q)⁻¹ ^ 2 := by
      rw [inv_div, div_pow, Real.sq_sqrt hQ.le]
      simp only [div_eq_mul_inv, inv_pow]
      ring
    exact aao ▸ hbound
  have hvol := hF (r / Real.sqrt Q) hr' (b + t / Q) ht' p
    (r / Real.sqrt Q) hr' le_rfl bl8
  have abK := ((atI t).mb5 hQ p
    (r / Real.sqrt Q) κ).mpr hvol
  simpa only [Diffeomorph.coe_refl, id_eq, mul_div_cancel₀ r hq.ne'] using abK
namespace oz
variable (K : oz n M) {Q b : ℝ} (hQ : 0 < Q) (hb : b ≤ 0)
  (R : bIN (I := bDx) K.flow Q hQ b)
def iCc : bY n M (Iic 0) :=
  Poincare.Geometry.bY.ad8.asr R.flow
    (by
      intro s hs
      rw [a4i]
      exact add_nonpos hb (div_nonpos_of_nonpos_of_nonneg hs hQ.le))
    ordConnected_Iic bDx.nontrivial
theorem f0C (s : ℝ) :
    aI5 (K.flow.metric (b + s / Q))
      ((K.iCc hQ hb R).metric s) (Diffeomorph.refl (𝓡 n) M ∞) Q :=
  R.ctA s
theorem mcs (s : ℝ) (x : M) :
    ((K.iCc hQ hb R).connection s).iQ x =
      (K.flow.connection (b + s / Q)).iQ x / Q := by
  simpa only [Diffeomorph.coe_refl, id_eq] using
    (K.f0C hQ hb R s).bEU
      (K.flow.connection (b + s / Q)) ((K.iCc hQ hb R).connection s) x
def ch9 : oz n M where
  flow := K.iCc hQ hb R
  kappa := K.kappa
  aqS := K.aqS
  complete := by
    intro s hs
    exact (K.f0C hQ hb R s).fbh.mpr
      (K.complete _ (add_nonpos hb (div_nonpos_of_nonpos_of_nonneg hs hQ.le)))
  au2 := by
    intro s hs x
    have htime := add_nonpos hb (div_nonpos_of_nonpos_of_nonneg hs hQ.le)
    simpa only [Diffeomorph.coe_refl, id_eq] using
      ((K.f0C hQ hb R s).jkP
        (K.flow.connection (b + s / Q)) ((K.iCc hQ hb R).connection s) x).mpr
          (K.au2 _ htime x)
  a72 := by
    intro s hs
    have htime := add_nonpos hb (div_nonpos_of_nonpos_of_nonneg hs hQ.le)
    obtain ⟨C, hC, hbound⟩ := K.a72 _ htime
    refine ⟨C / Q, div_nonneg hC hQ.le, fun x => ?_⟩
    rw [K.mcs hQ hb R, abs_div, abs_of_pos hQ]
    exact div_le_div_of_nonneg_right (hbound x) hQ.le
  a6N := by
    intro s hs
    have htime := add_nonpos hb (div_nonpos_of_nonpos_of_nonneg hs hQ.le)
    obtain ⟨x, hx⟩ := K.a6N _ htime
    refine ⟨x, ?_⟩
    rw [K.mcs hQ hb R]
    exact div_ne_zero hx hQ.ne'
  asd := K.asd.yzL hQ hb
    (K.f0C hQ hb R)
@[simp] theorem afnD : (K.ch9 hQ hb R).kappa = K.kappa := rfl
theorem mcu (s : ℝ) :
    aI5 (K.flow.metric (b + s / Q))
      ((K.ch9 hQ hb R).flow.metric s) (Diffeomorph.refl (𝓡 n) M ∞) Q :=
  R.ctA s
theorem mcv (s : ℝ) (x : M) (v w : Qb (𝓡 n) x) :
    ((K.ch9 hQ hb R).flow.metric s).inner x v w =
      Q * (K.flow.metric (b + s / Q)).inner x v w := R.ahN s x v w
theorem jZO (s : ℝ) (x : M) :
    ((K.ch9 hQ hb R).flow.connection s).aF x =
      (K.flow.connection (b + s / Q)).aF x / Q := by
  simpa only [Diffeomorph.coe_refl, id_eq] using
    (K.f0C hQ hb R s).scalar_eq
      (K.flow.connection (b + s / Q)) ((K.ch9 hQ hb R).flow.connection s) x
theorem p3F (s : ℝ) (x : M) :
    ((K.ch9 hQ hb R).flow.connection s).iQ x =
      (K.flow.connection (b + s / Q)).iQ x / Q :=
  K.mcs hQ hb R s x
theorem p3G (p : M) (r κ : ℝ) :
    (ENNReal.ofReal (κ * (Real.sqrt Q * r) ^ n) ≤
      m7 ((K.ch9 hQ hb R).flow.metric 0)
        (((K.ch9 hQ hb R).flow.metric 0).ball p (Real.sqrt Q * r))) ↔
      ENNReal.ofReal (κ * r ^ n) ≤
        m7 (K.flow.metric b) ((K.flow.metric b).ball p r) := by
  simpa only [zero_div, add_zero, Diffeomorph.coe_refl, id_eq, ch9] using
    (K.f0C hQ hb R 0).mb5 hQ p r κ
theorem yzM (p : M) (r : ℝ)
    (kq : ∀ s ∈ Icc (b - r ^ 2) b, ∀ x ∈ (K.flow.metric b).ball p r,
      |(K.flow.connection s).iQ x| ≤ r⁻¹ ^ 2) :
    ∀ s ∈ Icc (-((Real.sqrt Q * r) ^ 2)) 0,
      ∀ x ∈ ((K.ch9 hQ hb R).flow.metric 0).ball p (Real.sqrt Q * r),
        |((K.ch9 hQ hb R).flow.connection s).iQ x| ≤
          (Real.sqrt Q * r)⁻¹ ^ 2 := by
  have hball : (K.flow.metric b).ball p r =
      ((K.ch9 hQ hb R).flow.metric 0).ball p (Real.sqrt Q * r) := by
    simpa only [zero_div, add_zero, Diffeomorph.coe_refl, id_eq, image_id', ch9] using
      (K.f0C hQ hb R 0).ceW p r
  intro s hs x hx
  have htime : b + s / Q ∈ Icc (b - r ^ 2) b := by
    rw [mul_pow, Real.sq_sqrt hQ.le] at hs
    constructor
    · have hdiv : -(r ^ 2) ≤ s / Q := (le_div_iff₀ hQ).mpr (by nlinarith [hs.1])
      linarith
    · have hdiv := div_nonpos_of_nonpos_of_nonneg hs.2 hQ.le
      linarith
  have hbound := kq (b + s / Q) htime x (hball.symm ▸ hx)
  rw [K.p3F hQ hb R, abs_div, abs_of_pos hQ]
  have aao : r⁻¹ ^ 2 / Q = (Real.sqrt Q * r)⁻¹ ^ 2 := by
    simp only [mul_inv_rev, mul_pow, inv_pow, Real.sq_sqrt hQ.le, div_eq_mul_inv]
  rw [← aao]
  exact div_le_div_of_nonneg_right hbound hQ.le
def c3s (b : ℝ) (hb : b ≤ 0)
    (R : bIN (I := bDx) K.flow 1 zero_lt_one b) :
    oz n M :=
  K.ch9 zero_lt_one hb R
@[simp] theorem afnE (b : ℝ) (hb : b ≤ 0)
    (R : bIN (I := bDx) K.flow 1 zero_lt_one b) :
    (K.c3s b hb R).kappa = K.kappa := rfl
theorem mb4 (b : ℝ) (hb : b ≤ 0)
    (R : bIN (I := bDx) K.flow 1 zero_lt_one b)
    (s : ℝ) :
    (K.c3s b hb R).flow.metric s = K.flow.metric (s + b) := by
  have hinner : ((K.c3s b hb R).flow.metric s).inner =
      (K.flow.metric (s + b)).inner := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simpa only [c3s, div_one, one_mul, add_comm b s] using
      K.mcv zero_lt_one hb R s x v w
  have hext (g₁ g₂ : RiemannianMetric n M) (hh : g₁.inner = g₂.inner) : g₁ = g₂ := by
    cases g₁
    cases g₂
    cases hh
    rfl
  exact hext _ _ hinner
theorem yzN (b : ℝ) (hb : b ≤ 0)
    (R : bIN (I := bDx) K.flow 1 zero_lt_one b)
    (s : ℝ) :
    aI5 (K.flow.metric (s + b))
      ((K.c3s b hb R).flow.metric s) (Diffeomorph.refl (𝓡 n) M ∞) 1 := by
  simpa only [c3s, div_one, add_comm b s] using
    K.mcu zero_lt_one hb R s
theorem yyw (b : ℝ) (hb : b ≤ 0)
    (R : bIN (I := bDx) K.flow 1 zero_lt_one b)
    (s : ℝ) (x : M) :
    ((K.c3s b hb R).flow.connection s).iQ x =
      (K.flow.connection (s + b)).iQ x := by
  simpa only [Diffeomorph.coe_refl, id_eq, div_one] using
    (K.yzN b hb R s).bEU
      (K.flow.connection (s + b)) ((K.c3s b hb R).flow.connection s) x
end oz
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30
theorem yM8 (F : uO.{u})
    {s t : ℝ} (ht : t = s)
    (f : (F.slice s).carrier → (F.slice t).carrier) (x : (F.slice s).carrier)
    (hf : ∀ᶠ y in 𝓝 x, (⟨t, f y⟩ : F.point) = (⟨s, y⟩ : F.point)) :
    Qj (𝓡 3) (𝓡 3) ∞ f x ∧
      Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f x) := by
  subst t
  have heq : f =ᶠ[𝓝 x] id := by
    filter_upwards [hf] with y hy
    exact eq_of_heq (Sigma.mk.inj_iff.mp hy).2
  refine ⟨contMDiffAt_id.congr_of_eventuallyEq heq, ?_⟩
  rw [heq.mfderiv_eq, mfderiv_id]
  exact Function.bijective_id
namespace Cylinder
theorem yM9
    {F : uO.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hIc : Ql I)
    (V : TopologicalSpace.Opens C.carrier) {U : Set C.carrier}
    (hU : IsOpen U) (hUn : U.Nonempty) (hUc : Ql (closure U))
    (hUV : closure U ⊆ V) (p : C.carrier → C.carrier)
    (e : ∀ x : C.carrier, abI F C origin scale I {p x})
    {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (l7 : ∀ x ∈ V,
      Qj (𝓡 3) (𝓡 3) ∞ (fun z => (e z).forward s₀ hs₀ (p z)) x ∧
        Function.Bijective
          (mfderiv (𝓡 3) (𝓡 3) (fun z => (e z).forward s₀ hs₀ (p z)) x))
    (z5 : InjOn (fun z => (e z).forward s₀ hs₀ (p z)) V) :
    ∃ E : abI F C origin scale I U,
      ∀ s (hs : s ∈ I) (x : C.carrier), E.aaF s hs x = (e x).aaF s hs (p x) := by
  classical
  let : Nonempty C.carrier := ⟨hUn.choose⟩
  let f := fun s (hs : s ∈ I) (x : C.carrier) => (e x).forward s hs (p x)
  have hreg (s : ℝ) (hs : s ∈ I) (x : C.carrier) (hx : x ∈ V) :
      Qj (𝓡 3) (𝓡 3) ∞ (f s hs) x ∧
        Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (f s hs) x) :=
    yNa e hI x hs₀ (l7 x hx) s hs
  have hinj (s : ℝ) (hs : s ∈ I) : InjOn (f s hs) V := by
    intro x hx y hy hxy
    apply z5 hx hy
    have nZ : (e x).aaF s hs (p x) = (e y).aaF s hs (p y) :=
      congrArg (fun z => (⟨origin + s / scale, z⟩ : F.point)) hxy
    have hzero := j0O (e x) (e y) hI (mem_singleton (p x))
      (mem_singleton (p y)) hs nZ s₀ hs₀
    exact eq_of_heq (Sigma.mk.inj_iff.mp hzero).2
  have hUV' : U ⊆ V := subset_closure.trans hUV
  have hleft (s : ℝ) (hs : s ∈ I) :
      LeftInvOn (Function.invFunOn (f s hs) U) (f s hs) U :=
    ((hinj s hs).mono hUV').leftInvOn_invFunOn
  have yQ (s : ℝ) (hs : s ∈ I) :
      Qg (𝓡 3) (𝓡 3) ∞ (Function.invFunOn (f s hs) U) (f s hs '' U) := by
    rintro _ ⟨x, hx, rfl⟩
    have hlocal : ∀ᶠ z in 𝓝 x, Function.invFunOn (f s hs) U (f s hs z) = z := by
      filter_upwards [hU.mem_nhds hx] with z hz
      exact hleft s hs hz
    exact (Poincare.cxZ (hreg s hs x (hUV' hx)).1
      (hreg s hs x (hUV' hx)).2 hlocal).contMDiffWithinAt
  let K : Set V := (Subtype.val : V → C.carrier) ⁻¹' closure U
  have hK : Ql K := Topology.IsInducing.subtypeVal.isCompact_preimage' hUc
    (fun x hx => ⟨⟨x, hUV hx⟩, rfl⟩)
  let inclusion : U → K := fun x => ⟨⟨x.1, hUV' x.2⟩, subset_closure x.2⟩
  have cZi : Topology.IsEmbedding inclusion := by
    have hcomp : Topology.IsEmbedding
        ((Subtype.val : V → C.carrier) ∘ (Subtype.val : K → V)) :=
      Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
    apply hcomp.of_comp_iff.mp
    exact Topology.IsEmbedding.subtypeVal
  have hfV (s : ℝ) (hs : s ∈ I) : Qr (fun x : V => f s hs x.1) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hreg s hs x.1 x.2).1.continuousAt.comp continuous_subtype_val.continuousAt
  have yNb : Function.Injective (fun x : V => (e x.1).forward s₀ hs₀ (p x.1)) := by
    intro x y hxy
    exact Subtype.ext (z5 x.2 y.2 hxy)
  have yNc := yM0
    (p := fun x : V => p x.1) (fun x : V => e x.1) hI hIc hfV hs₀ yNb hK
  have yNd : Topology.IsEmbedding
      (fun z : I × U => (e z.2.1).aaF z.1.1 z.1.2 (p z.2.1)) :=
    yNc.comp (Topology.IsEmbedding.id.prodMap cZi)
  let E : abI F C origin scale I U := {
    iO := (e hUn.choose).iO
    forward := f
    inverse := fun s hs => Function.invFunOn (f s hs) U
    aa6 := fun s hs x hx => (hreg s hs x (hUV' hx)).1.contMDiffWithinAt
    yF := yQ
    tA := hleft
    z7 := fun _ _ _ hx => Function.invFunOn_eq hx
    embedding := yNd
    aAZ := fun s hs x _ =>
      (e x).aAZ s hs (p x) (mem_singleton (p x)) }
  exact ⟨E, fun _ _ _ => rfl⟩
end Cylinder
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold VectorField
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.M30
theorem ySX
    {n : ℕ} {N : Type u} {M : Type v}
    [Qc N] [Qc M]
    [Qd (Qa ℝ (Fin n)) N]
    [Qd (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ N] [Qe (𝓡 n) ∞ M]
    {gN : RiemannianMetric n N} {gM : RiemannianMetric n M}
    (DN : aO gN) (DM : aO gM)
    {f : N → M} (hf : Jb (𝓡 n) (𝓡 n) ∞ f)
    (d7 : ∀ y, ∀ a b : Qb (𝓡 n) y,
      gN.inner y a b = gM.inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y a) (mfderiv (𝓡 n) (𝓡 n) f y b))
    {U : Set N} (hU : IsOpen U) {x : N} (hx : x ∈ U)
    (V : (y : N) → Qb (𝓡 n) y)
    (hV : Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) U)
    (hn : ∀ y ∈ U, gN.inner y (V y) (V y) = 1 ∧
      (∀ w, DN.e4 y (V y) w = 0) ∧ ∀ w, DN.connection V y w = 0) :
    ∃ (W : Set M) (Z : (y : M) → Qb (𝓡 n) y),
      IsOpen W ∧ f x ∈ W ∧
      Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Z) W ∧
      Z (f x) = mfderiv (𝓡 n) (𝓡 n) f x (V x) ∧
      ∀ y ∈ W, gM.inner y (Z y) (Z y) = 1 ∧
        (∀ w, DM.e4 y (Z y) w = 0) ∧ ∀ w, DM.connection Z y w = 0 := by
  let e := (hf x).localInverse
  let k : M → N := e
  let T : Set M := e.source
  have hT : IsOpen T := e.open_source
  have hxT : f x ∈ T := (hf x).localInverse_mem_source
  have hkx : k (f x) = x := (hf x).localInverse_left_inv (hf x).localInverse_mem_target
  have hk : Qg (𝓡 n) (𝓡 n) ∞ k T := e.contMDiffOn_toFun
  have hks (y : M) (hy : y ∈ T) : Qj (𝓡 n) (𝓡 n) ∞ k y :=
    hk.contMDiffAt (hT.mem_nhds hy)
  have hinv (y : M) (hy : y ∈ T) : (mfderiv (𝓡 n) (𝓡 n) k y).IsInvertible :=
    ⟨(e.isLocalDiffeomorphAt _ _ _ hy).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have hright (y : M) (hy : y ∈ T) : f (k y) = y :=
    (hf x).localInverse_right_inv hy
  have hderiv (y : M) (hy : y ∈ T) :
      (mfderiv (𝓡 n) (𝓡 n) f (k y)).comp (mfderiv (𝓡 n) (𝓡 n) k y) =
        ContinuousLinearMap.id ℝ (Qb (𝓡 n) y) := by
    have acP : f ∘ k =ᶠ[𝓝 y] id := by
      filter_upwards [hT.mem_nhds hy] with z hz
      exact hright z hz
    rw [← mfderiv_comp y (hf.contMDiff.mdifferentiable (by simp) (k y))
      ((hks y hy).mdifferentiableAt (by simp)), acP.mfderiv_eq]
    exact mfderiv_id
  have mg7 (y : M) (hy : y ∈ T) (a b : Qb (𝓡 n) y) :
      gM.inner y a b = gN.inner (k y)
        (mfderiv (𝓡 n) (𝓡 n) k y a) (mfderiv (𝓡 n) (𝓡 n) k y b) := by
    have ha (v : Qb (𝓡 n) y) :
        mfderiv (𝓡 n) (𝓡 n) f (k y) (mfderiv (𝓡 n) (𝓡 n) k y v) = v :=
      congrArg (fun L => L v) (hderiv y hy)
    have hm := d7 (k y)
      (mfderiv (𝓡 n) (𝓡 n) k y a) (mfderiv (𝓡 n) (𝓡 n) k y b)
    rw [ha a, ha b, hright y hy] at hm
    exact hm.symm
  let W : Set M := T ∩ k ⁻¹' U
  have hW : IsOpen W := hk.continuousOn.isOpen_inter_preimage hT hU
  have hxW : f x ∈ W := ⟨hxT, by simpa only [mem_preimage, hkx] using hx⟩
  let Z := mpullback (𝓡 n) (𝓡 n) k V
  have hpush (y : M) (hy : y ∈ T) :
      mfderiv (𝓡 n) (𝓡 n) k y (Z y) = V (k y) :=
    (hinv y hy).self_apply_inverse _
  have hZ (y : M) (hy : y ∈ W) :
      Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Z) y :=
    (hV.contMDiffAt (hU.mem_nhds hy.2)).mpullback_vectorField_preimage
      (hks y hy.1) (hinv y hy.1) (by simp)
  refine ⟨W, Z, hW, hxW, fun y hy => (hZ y hy).contMDiffWithinAt, ?_, ?_⟩
  · apply ((e.isLocalDiffeomorphAt _ _ _ hxT).mfderivToContinuousLinearEquiv
      (by simp)).injective
    change mfderiv (𝓡 n) (𝓡 n) k (f x) (Z (f x)) =
      mfderiv (𝓡 n) (𝓡 n) k (f x) (mfderiv (𝓡 n) (𝓡 n) f x (V x))
    have hleft : mfderiv (𝓡 n) (𝓡 n) k (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x (V x)) = V x :=
      ((hf x).mfderivToContinuousLinearEquiv (by simp)).symm_apply_apply (V x)
    rw [hpush _ hxT, hleft, hkx]
  · intro y hy
    refine ⟨?_, ?_, ?_⟩
    · rw [mg7 y hy.1, hpush y hy.1]
      exact (hn _ hy.2).1
    · intro w
      rw [DM.bgB DN hW (hk.mono inter_subset_left)
        (fun z hz => mg7 z hz.1) hy, hpush y hy.1]
      exact (hn _ hy.2).2.1 _
    · intro w
      have hi : ∀ᶠ z in 𝓝 y, (mfderiv (𝓡 n) (𝓡 n) k z).IsInvertible := by
        filter_upwards [hT.mem_nhds hy.1] with z hz
        exact hinv z hz
      have hm : ∀ᶠ z in 𝓝 y, ∀ a b : Qb (𝓡 n) z,
          gM.inner z a b = gN.inner (k z)
            (mfderiv (𝓡 n) (𝓡 n) k z a) (mfderiv (𝓡 n) (𝓡 n) k z b) := by
        filter_upwards [hT.mem_nhds hy.1] with z hz
        exact mg7 z hz
      change DM.connection (mpullback (𝓡 n) (𝓡 n) k V) y w = 0
      rw [DM.bZP DN (hks y hy.1) hi hm
        ((hV.contMDiffAt (hU.mem_nhds hy.2)).mdifferentiableAt (by simp)) w,
        (hn _ hy.2).2.2, map_zero]
end PoincareMT.M30
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qo M] [Qx M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qy M] {K : oz 3 M}
theorem pc3 (C : ais K)
    {L : ℝ} (hL : 0 < L) :
    C.cover '' (univ ×ˢ Ioo (2 * L) (4 * L)) ⊆ interior (C.au5 (4 * L)) := by
  intro x hx
  obtain ⟨p, rfl⟩ := C.a5J x
  rw [C.c1X]
  exact ((C.dS9 (by positivity) p).mp hx).2
theorem pc5 (C : ais K)
    {L : ℝ} (hL : 0 < L) :
    C.cover '' (univ ×ˢ Ioo L (3 * L)) ⊆ interior (C.au5 (4 * L)) := by
  intro x hx
  obtain ⟨p, rfl⟩ := C.a5J x
  rw [C.c1X]
  have hp := ((C.dS9 hL.le p).mp hx).2
  linarith
theorem pc4 (C : ais K)
    {L : ℝ} (hL : 0 < L) :
    C.au5 (2 * L) = interior (C.au5 (4 * L)) \
      C.cover '' (univ ×ˢ Ioo (2 * L) (4 * L)) := by
  ext x
  obtain ⟨p, rfl⟩ := C.a5J x
  rw [mem_sdiff, C.dco, C.c1X,
    C.dS9 (by positivity)]
  constructor
  · intro hp
    exact ⟨by linarith, fun h => (not_lt_of_ge hp) h.1⟩
  · rintro ⟨hp, hnot⟩
    by_contra h
    exact hnot ⟨lt_of_not_ge h, hp⟩
theorem pc6 (C : ais K)
    {L : ℝ} (hL : 0 < L) :
    interior (C.au5 (4 * L)) ∩ frontier (C.cover '' (univ ×ˢ Ioo (2 * L) (4 * L))) =
      frontier (C.au5 (2 * L)) := by
  ext x
  obtain ⟨p, rfl⟩ := C.a5J x
  rw [mem_inter_iff, C.c1X,
    C.paC (by positivity) (by linarith),
    C.imE]
  constructor
  · rintro ⟨hp, h | h⟩
    · exact h
    · linarith
  · intro hp
    exact ⟨by linarith, Or.inl hp⟩
theorem pc7
    (C : ais K) {L : ℝ} (hL : 0 < L) :
    frontier (C.au5 (2 * L)) ⊆
      closure (C.cover '' (univ ×ˢ Ioo (2 * L) (5 * L / 2))) := by
  rw [C.fSt (by positivity), C.lCJ (by linarith)]
  apply image_mono
  rintro p ⟨hp, w8⟩
  refine ⟨hp, ?_⟩
  rw [mem_singleton_iff] at w8
  rw [mem_Icc, w8]
  constructor <;> linarith
theorem pc8
    (C : ais K) (r : ℝ) :
    Ql (closure (interior (C.au5 r))) :=
  (C.do9 r).of_isClosed_subset isClosed_closure
    (closure_minimal interior_subset (C.do9 r).isClosed)
end PoincareMT.ais
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qo M] [Qx M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qy M]
  {K : oz 3 M}
noncomputable def height (C : ais K) (x : M) : ℝ :=
  |(C.a5J x).choose.2|
@[simp] theorem jJ3 (C : ais K)
    (p : aZ × ℝ) : C.height (C.cover p) = |p.2| := by
  unfold height
  rcases (C.bTA _ p).mp (C.a5J (C.cover p)).choose_spec with h | h
  · exact congrArg (fun q : aZ × ℝ => |q.2|) h.symm
  · simpa only [a0N, abs_neg] using
      congrArg (fun q : aZ × ℝ => |q.2|) h.symm
theorem jJ4 (C : ais K) (x : M) :
    0 ≤ C.height x := abs_nonneg _
theorem v6I (C : ais K) (r : ℝ) (x : M) :
    x ∈ C.au5 r ↔ C.height x ≤ r := by
  obtain ⟨p, rfl⟩ := C.a5J x
  rw [C.dco, C.jJ3]
private theorem v6J (C : ais K)
    {f : M → ℝ} (hf : Qw ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (f ∘ C.cover)) :
    Qw (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := by
  intro x
  obtain ⟨p, rfl⟩ := C.a5J x
  let h := C.aY4 p
  have hh := hf.contMDiffAt.comp (C.cover p) h.localInverse_contMDiffAt
  apply hh.congr_of_eventuallyEq
  filter_upwards [h.localInverse_eventuallyEq_right] with y hy
  exact congrArg f hy.symm
private theorem paf {δ : ℝ} (hδ : 0 < δ) :
    Qt ℝ ∞ (fun s : ℝ => Real.sqrt (s ^ 2 + δ)) :=
  ((contDiff_id.pow 2).add contDiff_const).sqrt (fun s => by positivity)
private theorem v6K {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    Qi (fun s : ℝ => Real.sqrt (s ^ 2 + δ))
      (s / Real.sqrt (s ^ 2 + δ)) s := by
  convert (((hasDerivAt_id s).pow 2).add_const δ).sqrt
    (by positivity : s ^ 2 + δ ≠ 0) using 1 <;> dsimp
  ring
private theorem v6L {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    |s / Real.sqrt (s ^ 2 + δ)| ≤ 1 := by
  have hs : 0 < Real.sqrt (s ^ 2 + δ) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hs, div_le_one hs]
  exact (Real.sqrt_sq_eq_abs s) ▸ Real.sqrt_le_sqrt (le_add_of_nonneg_right hδ.le)
private theorem pag (C : ais K)
    {δ : ℝ} (hδ : 0 < δ) :
    Qw (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => Real.sqrt (C.height x ^ 2 + δ)) := by
  apply C.v6J
  simpa only [Function.comp_def, C.jJ3, sq_abs] using
    (contMDiff_iff_contDiff.mpr (paf hδ)).comp
      (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)))
private theorem v6M
    (C : ais K) {δ : ℝ} (hδ : 0 < δ)
    (p : aZ × ℝ) (v : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) p) :
    mvfderiv (𝓡 3) (fun x => Real.sqrt (C.height x ^ 2 + δ)) (C.cover p)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) C.cover p v) =
      (p.2 / Real.sqrt (p.2 ^ 2 + δ)) * v.2 := by
  let f : M → ℝ := fun x => Real.sqrt (C.height x ^ 2 + δ)
  have heq : f ∘ C.cover =
      (fun s : ℝ => Real.sqrt (s ^ 2 + δ)) ∘ Prod.snd := by
    ext q
    simp [f]
  have hf := C.pag hδ
  have hc := mvfderiv_comp p (hf.mdifferentiable (by simp) (C.cover p))
    (C.aY4.contMDiff.mdifferentiable (by simp) p)
  have hh := congrArg (fun D => D v) hc
  change mvfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (f ∘ C.cover) p v = _ at hh
  rw [heq] at hh
  simp only [ContinuousLinearMap.comp_apply] at hh
  rw [← hh, mvfderiv_comp p
    ((contMDiff_iff_contDiff.mpr (paf hδ)).mdifferentiable (by simp) p.2)
    ((contMDiff_snd (n := ∞)).mdifferentiable (by simp) p)]
  simp only [mvfderiv, mfderiv_snd, mfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply]
  rw [(v6K hδ p.2).hasFDerivAt.fderiv]
  change v.2 * (p.2 / Real.sqrt (p.2 ^ 2 + δ)) = _
  exact mul_comm _ _
private theorem v6N (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (p : aZ × ℝ)
    (v : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) p) :
    |v.2| ≤ (K.flow.metric t).cV (C.cover p)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) C.cover p v) := by
  have hn : 0 ≤ (C.sphere.metric t).inner p.1 v.1 v.1 := by
    by_cases hv : v.1 = 0
    · simp [hv]
    · exact ((C.sphere.metric t).pos p.1 v.1 hv).le
  change |v.2| ≤ Real.sqrt _
  rw [C.bTz t ht]
  dsimp only [bvZ.bmR]
  rw [← Real.sqrt_sq_eq_abs v.2]
  apply Real.sqrt_le_sqrt
  nlinarith
private theorem v6O
    (C : ais K) {t δ : ℝ} (ht : t ≤ 0) (hδ : 0 < δ)
    (x : M) (v : Qb (𝓡 3) x) :
    |mvfderiv (𝓡 3) (fun y => Real.sqrt (C.height y ^ 2 + δ)) x v| ≤
      (K.flow.metric t).cV x v := by
  obtain ⟨p, rfl⟩ := C.a5J x
  obtain ⟨w, rfl⟩ := (C.aY4.mfderivToContinuousLinearEquiv
    (by simp) p).surjective v
  change |mvfderiv (𝓡 3) (fun y => Real.sqrt (C.height y ^ 2 + δ)) (C.cover p)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) C.cover p w)| ≤ _
  rw [C.v6M hδ, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (v6L hδ p.2)).trans
    (C.v6N ht p w)
theorem pah (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (x y : M) :
    EDist.edist (C.height x) (C.height y) ≤ (K.flow.metric t).edist x y := by
  have hb (δ : ℝ) (hδ : 0 < δ) :
      EDist.edist (Real.sqrt (C.height x ^ 2 + δ))
        (Real.sqrt (C.height y ^ 2 + δ)) ≤ (K.flow.metric t).edist x y := by
    simpa using (K.flow.metric t).dxK
      ((C.pag hδ).of_le (by simp)) (K := 1) (by norm_num)
      (fun z v => by simpa using C.v6O ht hδ z v) x y
  have hc : Qr (fun δ : ℝ =>
      EDist.edist (Real.sqrt (C.height x ^ 2 + δ)) (Real.sqrt (C.height y ^ 2 + δ))) :=
    (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).edist
      (Real.continuous_sqrt.comp (continuous_const.add continuous_id))
  have hlim := (hc.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h := le_of_tendsto hlim (eventually_nhdsWithin_of_forall (fun δ hδ => hb δ hδ))
  simpa only [add_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (C.jJ4 x),
    abs_of_nonneg (C.jJ4 y)] using h
theorem v6P (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (x y : M) :
    |C.height x - C.height y| ≤ ((K.flow.metric t).edist x y).toReal := by
  have h := ENNReal.toReal_mono ((K.flow.metric t).edist_ne_top x y)
    (C.pah ht x y)
  simpa only [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)] using h
theorem v6Q (C : ais K)
    {t r R : ℝ} (ht : t ≤ 0) (hR : 0 ≤ R) {x y : M}
    (hx : x ∈ C.au5 r) (hy : (K.flow.metric t).edist x y ≤ ENNReal.ofReal R) :
    y ∈ C.au5 (r + R) := by
  rw [C.v6I] at hx ⊢
  have hdist : ((K.flow.metric t).edist x y).toReal ≤ R := by
    simpa only [ENNReal.toReal_ofReal hR] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
  have hh := C.v6P ht x y
  linarith [neg_le_abs (C.height x - C.height y)]
private theorem pai (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (p : aZ) {a b : ℝ} (hab : a ≤ b) :
    (K.flow.metric t).edist (C.cover (p, a)) (C.cover (p, b)) ≤ ENNReal.ofReal (b - a) := by
  let γ : ℝ → M := fun s => C.cover (p, s)
  have hι : Qw 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun s : ℝ => (p, s)) :=
    contMDiff_const.prodMk contMDiff_id
  have hγ : Qw 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ :=
    C.aY4.contMDiff.comp hι
  have oM (s : ℝ) :
      (K.flow.metric t).cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s 1) = 1 := by
    change Real.sqrt ((K.flow.metric t).inner _ _ _) = 1
    have hc := mfderiv_comp s
      (C.aY4.contMDiff.mdifferentiable (by simp) (p, s))
      (hι.mdifferentiable (by simp) s)
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s = _ at hc
    rw [hc]
    erw [C.bTz t ht]
    rw [mfderiv_prod_right]
    norm_num [bvZ.bmR]
    change (C.sphere.metric t).inner p 0 0 + (1 : ℝ) * 1 = 1
    simp
  simpa only [one_mul] using
    (K.flow.metric t).eo7 hab isOpen_univ (subset_univ _)
      hγ.contMDiffOn zero_le_one (fun s _ => (oM s).le)
theorem v6R (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (p : aZ) (a b : ℝ) :
    (K.flow.metric t).edist (C.cover (p, a)) (C.cover (p, b)) ≤ ENNReal.ofReal |a - b| := by
  rcases le_total a b with hab | hba
  · simpa only [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] using
      C.pai ht p hab
  · have hc : (K.flow.metric t).edist (C.cover (p, a)) (C.cover (p, b)) =
        (K.flow.metric t).edist (C.cover (p, b)) (C.cover (p, a)) := by
      let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
        ⟨(K.flow.metric t).toRiemannianMetric⟩
      exact Manifold.riemannianEDist_comm
    rw [hc, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact C.pai ht p hba
theorem v6S (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (p : aZ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (K.flow.metric t).edist (C.cover (p, a)) (C.cover (p, b)) = ENNReal.ofReal |a - b| := by
  apply le_antisymm (C.v6R ht p a b)
  simpa only [C.jJ3, abs_of_nonneg ha, abs_of_nonneg hb, edist_dist, Real.dist_eq] using
    C.pah ht (C.cover (p, a)) (C.cover (p, b))
end PoincareMT.ais
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Filter
open scoped Manifold ContDiff Topology
open Poincare.Analysis.Calculus
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem wjA
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    {E : Type*} [Qk E] [Qq ℝ E] [FiniteDimensional ℝ E]
    (e : E ≃L[ℝ] Qa ℝ (Fin n))
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {f : E → G.f9.carrier}
    (hf : Qg 𝓘(ℝ, E) (𝓡 n) ∞ f U)
    {c : ℕ → E → E}
    (ini : ∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qh ℝ ∞ (c k) W)
    (dzW : ∀ K, Ql K → K ⊆ V → ∀ m, ∃ C : ℝ,
      ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (c k) x‖ ≤ C)
    (bW4 : ∀ K, Ql K → K ⊆ V → ∃ T,
      Ql T ∧ T ⊆ U ∧ ∀ᶠ k in atTop, MapsTo (c k) K T)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    let A : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ := fun k x =>
      ((S.flow (G.subsequence k)).w9 t).aiY
        (fun y => ((G.embedding k).toFun (0, f (c k y))).2) x -
      (G.m4.w9 t).aiY (f ∘ c k) x
    (∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qh ℝ ∞ (A k) W) ∧
    ∀ m K, Ql K → K ⊆ V → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (A k)) (fun _ => 0) atTop K := by
  let F : (k : ℕ) → E → (S.carrier (G.subsequence k)).carrier :=
    fun k y => ((G.embedding k).toFun (0, f y)).2
  let B := fun k => ((S.flow (G.subsequence k)).w9 t).aiY (F k)
  let B₀ := (G.m4.w9 t).aiY f
  let D := fun k y => ((B k (c k y)) - B₀ (c k y)).bilinearComp
    (fderiv ℝ (c k) y) (fderiv ℝ (c k) y)
  let A := fun k x =>
    ((S.flow (G.subsequence k)).w9 t).aiY (F k ∘ c k) x -
      (G.m4.w9 t).aiY (f ∘ c k) x
  obtain ⟨bfK, bfW⟩ := G.wjC hzero e hU hf ht
  have hB₀ : Qh ℝ ∞ B₀ U := fun x hx =>
    ((G.m4.w9 t).b4O
      (hf.contMDiffAt (hU.mem_nhds hx))).contDiffWithinAt
  obtain ⟨lDq, lDr⟩ := wjD hU hB₀ bfK bfW
  obtain ⟨bJd, dDp⟩ := lDm hV
    lDq ini lDr dzW bW4
  have iJ (K : Set E) (hK : Ql K) (hKV : K ⊆ V) :
      ∃ W, IsOpen W ∧ K ⊆ W ∧ ∀ᶠ k in atTop, EqOn (D k) (A k) W := by
    obtain ⟨K', hK', hKK', cuz⟩ := exists_compact_between hK hV hKV
    obtain ⟨T, hT, hTU, hmap⟩ := bW4 K' hK' cuz
    obtain ⟨j, hj⟩ := G.aoZ
      (hT.image_of_continuousOn (hf.continuousOn.mono hTU))
    refine ⟨interior K', isOpen_interior, hKK', ?_⟩
    filter_upwards [hmap, eventually_ge_atTop j,
      b6v hK' cuz ini] with k a29 hkj hkc x hx
    have hxT := a29 (interior_subset hx)
    have hfx := hf.contMDiffAt (hU.mem_nhds (hTU hxT))
    have hF : MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) (F k) (c k x) :=
      (((G.embedding k).aVQ (G.ae9 k) hzero
        (G.auQ hkj (hj (mem_image_of_mem f hxT)))).comp
          (c k x) hfx).mdifferentiableAt (by simp)
    have hc := (hkc x (interior_subset hx)).differentiableAt (by simp)
    change ((B k (c k x)) - B₀ (c k x)).bilinearComp
      (fderiv ℝ (c k) x) (fderiv ℝ (c k) x) = A k x
    have hsub : ((B k (c k x)) - B₀ (c k x)).bilinearComp
        (fderiv ℝ (c k) x) (fderiv ℝ (c k) x) =
        (B k (c k x)).bilinearComp (fderiv ℝ (c k) x) (fderiv ℝ (c k) x) -
        (B₀ (c k x)).bilinearComp (fderiv ℝ (c k) x) (fderiv ℝ (c k) x) := by
      ext v w
      rfl
    rw [hsub]
    exact congrArg₂ (fun v w => v - w)
      (((S.flow (G.subsequence k)).w9 t).d37
        hF hc Filter.EventuallyEq.rfl)
      ((G.m4.w9 t).d37
        (hfx.mdifferentiableAt (by simp)) hc Filter.EventuallyEq.rfl)
  change (∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
    ∀ᶠ k in atTop, Qh ℝ ∞ (A k) W) ∧ _
  constructor
  · intro x hx
    obtain ⟨W, hW, hxW, _, hs⟩ := bJd x hx
    obtain ⟨W', hW', hxW', heq⟩ := iJ {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    refine ⟨W ∩ W', hW.inter hW', ⟨hxW, hxW' (mem_singleton x)⟩, ?_⟩
    filter_upwards [hs, heq] with k hks hkeq
    exact (hks.mono inter_subset_left).congr (fun y hy => (hkeq hy.2).symm)
  · intro m K hK hKV
    obtain ⟨W, hW, hKW, heq⟩ := iJ K hK hKV
    apply (dDp m K hK hKV).congr
    filter_upwards [heq] with k hk x hx
    exact (baA hW hk m) (hKW hx)
end PoincareMT.adL
end
section
open Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
theorem adL.drp
    {n : ℕ} {T' T : ℝ}
    {H : axa n T' T}
    (G : adL H.sequence)
    (hcomplete : G.f9.aio (G.m4.w9 0)) :
    ∀ t ∈ Set.Ioo T' T,
      G.f9.aio (G.m4.w9 t) := by
  apply G.m4.jyC H.aTF hcomplete
  intro A hA
  obtain ⟨K, hK, hbound⟩ := G.zlK H A hA
  exact ⟨K, hK, fun s hs t ht x hx => hbound s hs x hx t ht⟩
theorem zlL
    {n : ℕ} {T' T : ℝ}
    {H : axa n T' T}
    (G : adL H.sequence)
    (hcomplete : G.f9.aio (G.m4.w9 0)) :
    Nonempty (b17 H) :=
  ⟨⟨G, G.drp hcomplete⟩⟩
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem qkL
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (φ : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n))
    (hφ : ∀ᶠ y in 𝓝 x, Qj (𝓡 n) (𝓡 n) ∞ φ y ∧
      Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ y)) :
    ∃ gd : Σ h : RiemannianMetric n (Qa ℝ (Fin n)), aO h,
      (gd.1.jd =ᶠ[𝓝 0]
        fun y ↦ g.c7 φ (y + x)) ∧
      gd.2.iQ 0 = D.iQ (φ x) := by
  obtain ⟨V, hVφ, hVo, hxV⟩ := mem_nhds_iff.mp hφ
  let U := (fun y ↦ y + x) ⁻¹' V
  have hU : IsOpen U := hVo.preimage (continuous_id.add continuous_const)
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ U := by simpa only [U, mem_preimage, zero_add] using hxV
  have hshift : Qw (𝓡 n) (𝓡 n) ∞ (fun y : Qa ℝ (Fin n) ↦ y + x) :=
    (contDiff_id.add contDiff_const).contMDiff
  have hd (y) (hy : y ∈ U) :
      mfderiv (𝓡 n) (𝓡 n) (fun z ↦ φ (z + x)) y = mfderiv (𝓡 n) (𝓡 n) φ (y + x) := by
    have hh := mfderiv_comp y ((hVφ hy).1.mdifferentiableAt (by simp))
      (hshift.mdifferentiable (by simp) y)
    change mfderiv (𝓡 n) (𝓡 n) (φ ∘ (fun z ↦ z + x)) y = _
    rw [hh]
    ext v
    simp +instances [mfderiv_eq_fderiv, fderiv_add_const]
    rfl
  have hpos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < g.c7 φ (y + x) v v := by
    intro y hy v hv
    apply g.pos (φ (y + x))
    intro hz
    apply hv
    apply (hVφ hy).2
    rw [map_zero]
    convert! hz using 1
  obtain ⟨h, Dh, W, hWo, h0W, hWU, heq⟩ := RiemannianMetric.aIZ hU h0
    (fun y ↦ g.c7 φ (y + x))
    (fun y hy ↦ ((g.aii (hVφ hy).1).comp y
      (contDiff_id.add contDiff_const).contDiffAt).contDiffWithinAt)
    (fun y _ v w ↦ g.symm _ _ _) hpos
  refine ⟨⟨h, Dh⟩, Filter.Eventually.mono (hWo.mem_nhds h0W) heq, ?_⟩
  have hh := Dh.bj7 D (f := fun y ↦ φ (y + x)) hWo
    (fun y hy ↦ ((hVφ (hWU hy)).1.comp y hshift.contMDiffAt).contMDiffWithinAt)
    (fun y hy v w ↦ by
      change h.jd y v w = _
      rw [heq y hy]
      simp +instances only [hd y (hWU hy)]
      rfl) h0W
  simpa only [zero_add] using hh
theorem fYz
    {α : Type*} {l : Filter α} [l.NeBot] {n : ℕ}
    {M : α → Type*} [∀ k, Qc (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qe (𝓡 n) ∞ (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} (D : ∀ k, aO (g k))
    (φ : ∀ k, Qa ℝ (Fin n) → M k)
    {h : RiemannianMetric n (Qa ℝ (Fin n))} (Dh : aO h)
    (x : α → Qa ℝ (Fin n)) (y : Qa ℝ (Fin n))
    (hφ : ∀ᶠ k in l, ∀ᶠ z in 𝓝 (x k), Qj (𝓡 n) (𝓡 n) ∞ (φ k) z ∧
      Function.Injective (mfderiv (𝓡 n) (𝓡 n) (φ k) z))
    (qO : ∀ r : ℕ, r ≤ 2 → ∀ a b : Fin n,
      Tendsto (fun k ↦ iteratedFDeriv ℝ r (fun z ↦
        (g k).c7 (φ k) z (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b)) (x k)) l
        (𝓝 (iteratedFDeriv ℝ r (fun z ↦ h.inner z (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b)) y))) :
    Tendsto (fun k ↦ (D k).iQ (φ k (x k))) l
      (𝓝 (Dh.iQ y)) := by
  have hreal := hφ.mono fun k hk ↦ qkL (D k) (φ k) (x k) hk
  obtain ⟨gd, hgd⟩ := hreal.choice
  obtain ⟨hd, hhd, hnorm⟩ := qkL Dh id y (Eventually.of_forall (fun z ↦ by
    refine ⟨contMDiffAt_id, ?_⟩
    rw [mfderiv_id]
    exact Function.injective_id))
  have hid : h.c7 id = h.jd := by
    ext z v w
    simp +instances [RiemannianMetric.c7, mfderiv_id,
      RiemannianMetric.jd]
    rfl
  rw [hid] at hhd
  have hj (r : ℕ) (hr : r ≤ 2) (a b : Fin n) :
      Tendsto (fun k ↦ iteratedFDeriv ℝ r (fun z ↦ (gd k).1.jd z
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) 0) l
        (𝓝 (iteratedFDeriv ℝ r (fun z ↦ hd.1.jd z
          (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) 0)) := by
    have heq : (fun z ↦ hd.1.inner z (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b)) =ᶠ[𝓝 0]
        (fun z ↦ h.inner (z + y) (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b)) := hhd.mono (fun z hz ↦ congrArg
            (fun B ↦ B (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) hz)
    have heq' := (heq.iteratedFDeriv ℝ r).self_of_nhds
    change iteratedFDeriv ℝ r (fun z ↦ hd.1.jd z
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) 0 =
      iteratedFDeriv ℝ r ((fun z ↦ h.jd z
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) ∘
          (fun z ↦ z + y)) 0 at heq'
    have hs := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun z ↦ h.jd z
      (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) r y 0
    have heq'' := heq'.trans hs
    simp only [zero_add] at heq''
    rw [heq'']
    apply (qO r hr a b).congr'
    filter_upwards [hgd] with k hk
    have hk' : (fun z ↦ (gd k).1.inner z (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b)) =ᶠ[𝓝 0]
        (fun z ↦ (g k).c7 (φ k) (z + x k)
          (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) :=
      hk.1.mono (fun z hz ↦ congrArg
        (fun B ↦ B (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) hz)
    have hkj := (hk'.iteratedFDeriv ℝ r).self_of_nhds
    change iteratedFDeriv ℝ r (fun z ↦ (gd k).1.jd z
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) 0 =
      iteratedFDeriv ℝ r ((fun z ↦ (g k).c7 (φ k) z
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) ∘
          (fun z ↦ z + x k)) 0 at hkj
    have hks := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun z ↦ (g k).c7 (φ k) z
      (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) r (x k) 0
    simpa only [zero_add] using (hkj.trans hks).symm
  have ht := e9j (fun k ↦ (gd k).2) hd.2 0
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis hj
  rw [hnorm] at ht
  exact ht.congr' (hgd.mono fun _ hk ↦ hk.2)
end PoincareMT.aO
end
end
section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
theorem ivm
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
      ∀ k i, Jb (𝓡 n) (𝓡 n) ∞ (e k i))
    (hbound : ∀ i j, ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x))))
    {i₀ : ℕ} (p : Piece U i₀)
    (hcover : ∀ R : ℝ, 0 < R → ∃ s : Finset ℕ, ∃ K : ∀ i, Set (Piece U i),
      (∀ i ∈ s, Ql (K i)) ∧
        ∀ᶠ k in atTop, ball (e k i₀ p) R ⊆ ⋃ i ∈ s, e k i '' K i) :
    letI : ∀ l, LocallyCompactSpace (Piece U l) := fun l => (hU l).locallyCompactSpace
    let O := a7W (fun l q x y =>
      (hD l q).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))) L he c hc jG hopen hconn
    letI := atE U hU O
    Qy (Quotient O.setoid) ∧
    ∃ E : ℕ → Set (Quotient O.setoid),
      (∀ j, IsOpen (E j)) ∧ (∀ j, IsConnected (E j)) ∧
      (∀ j, O.include i₀ p ∈ E j) ∧ (∀ j, Ql (closure (E j))) ∧
      (∀ j, closure (E j) ⊆ E (j + 1)) ∧ (⋃ j, E j) = univ ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ F : ∀ j, Quotient O.setoid → M (σ j),
      (∀ j, Topology.IsOpenEmbedding (fun x : E j => F j x) ∧
        IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (F j) (E j) ∧
        F j (O.include i₀ p) = e (σ j) i₀ p) ∧
      (∀ i C, Ql C → TendstoUniformlyOn
        (fun j x => dist (F j (O.include i x)) (e (σ j) i x)) (fun _ => 0) atTop C) ∧
      (∀ i m B, Ql B → B ⊆ U i →
        TendstoUniformlyOn (fun j => iteratedFDeriv ℝ m
          (azr U hU
            (fun x => Function.invFun (e (σ j) i) (F j (O.include i x)))))
          (iteratedFDeriv ℝ m id) atTop B) ∧
      ∀ A : ℝ, 0 < A → ∃ l : ℕ, ∀ᶠ j in atTop, ∀ q ∈ frontier (E l),
        ENNReal.ofReal A ≤ edist (e (σ j) i₀ p) (F j q) := by
  let : ∀ l, LocallyCompactSpace (Piece U l) := fun l => (hU l).locallyCompactSpace
  let : ∀ l, LocallyConnectedSpace (Piece U l) := fun l => (hU l).locallyConnectedSpace
  let hp := fun l q x y => (hD l q).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  let O := a7W hp L he c hc jG hopen hconn
  let := atE U hU O
  have hrel : ∀ i j (x : Piece U i) (y : Piece U j), O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0 :=
    fun i j x y => (esU hp c hc jG).symm
  obtain ⟨hQ, E, hE, hEc, hEp, hEK, ctF, a1g, zoh⟩ :=
    znL hp O hrel hD L he hconn p hcover
  obtain ⟨σ, hσ, V, hV, F, hF, akM, nQ⟩ :=
    oPr U hU hD L he c hc jG
      hopen hconn hsmooth hbound p (fun j => closure (E j)) hEK
  refine ⟨hQ, E, hE, hEc, hEp, hEK, ctF, a1g, σ, hσ, F, ?_, akM, nQ, ?_⟩
  · intro j
    have hEV : E j ⊆ V j := subset_closure.trans
      (subset_union_left.trans (hV j).2.2)
    exact ⟨(hF j).1.comp (.inclusion hEV ((hE j).preimage continuous_subtype_val)),
      (fun x => (hF j).2.1 ⟨x, hEV x.property⟩), (hF j).2.2⟩
  · exact zoi hD O hrel hσ akM p E
      (fun j => (hEK j).of_isClosed_subset isClosed_frontier frontier_subset_closure) zoh
end PoincareMT.adN
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def cHU : ℕ → ℕ
  | 0 => 12
  | m + 1 => 2 * cHU m + 6 * m + 25
private theorem uSx (D : aO g)
    {m : ℕ} (L₁ L₂ : List (bCE m)) :
    btk D (L₁ ++ L₂) =
      fun x v ↦ btk D L₁ x v + btk D L₂ x v := by
  funext x v
  simp [btk, List.map_append, List.sum_append]
private theorem uSy
    (D : aO g) {m : ℕ} (T : bCE m) :
    vX (bmE D T) := by
  classical
  by_cases hneg : T.negative = true
  · have hC := oJs D
      T.bID T.bLU T.slots
    constructor
    · intro x
      obtain ⟨A, hA⟩ := hC.1 x
      refine ⟨-A, ?_⟩
      intro v
      simp only [bmE, hneg, ↓reduceIte, neg_apply, hA]
    · intro U hU X hX
      have h := hC.2 U hU X hX
      simpa only [bmE, hneg, ↓reduceIte, Pi.neg_apply] using h.neg
  · have hC := oJs D
      T.bID T.bLU T.slots
    constructor
    · intro x
      obtain ⟨A, hA⟩ := hC.1 x
      refine ⟨A, ?_⟩
      intro v
      simp [bmE, hneg, hA]
    · intro U hU X hX
      have h := hC.2 U hU X hX
      convert h using 1 <;> ext y <;> simp [bmE, hneg]
private theorem uSz
    (D : aO g) {m : ℕ} (L : List (bCE m)) :
    vX (btk D L) := by
  classical
  induction L with
  | nil =>
      constructor
      · intro x
        refine ⟨0, ?_⟩
        intro v
        simp [btk]
      · intro U hU X hX
        simp only [btk, List.map_nil, List.sum_nil]
        exact contMDiffOn_const
  | cons T L ih =>
      have hT := uSy D T
      constructor
      · intro x
        obtain ⟨A, hA⟩ := hT.1 x
        obtain ⟨B, hB⟩ := ih.1 x
        refine ⟨A + B, ?_⟩
        intro v
        change bmE D T x v + btk D L x v = A v + B v
        rw [hA, hB]
      · intro U hU X hX
        have hT' := hT.2 U hU X hX
        have hL' := ih.2 U hU X hX
        change Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞
          (fun x ↦ bmE D T x (fun i ↦ X i x) +
            btk D L x (fun i ↦ X i x)) U
        convert hT'.add hL' using 1 <;> ext y <;> rfl
private theorem oJu
    (D : aO g) {m : ℕ} (L : List (bCE m)) (x : M)
    (v : Fin (4 + m) → Qb (𝓡 n) x) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ)
      (fun (y : M) ↦ btk D L y
        (fun i : Fin (4 + m) ↦ FiberBundle.extend
          (Qa ℝ (Fin n)) (v i) y)) x := by
  classical
  let E := Qa ℝ (Fin n)
  let S := fun i : Fin (4 + m) ↦
    FiberBundle.extend E (v i)
  choose U hU hS using fun i : Fin (4 + m) =>
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) E (v i)
  have hInt : (⋂ i : Fin (4 + m), U i) ∈ 𝓝 x :=
    Filter.iInter_mem.2 hU
  obtain ⟨V, asj, hVopen, hxV⟩ := mem_nhds_iff.mp hInt
  have hlist := uSz D L
  have aKL : ∀ i : Fin (4 + m),
      Qg (𝓡 n) ((𝓡 n).prod (𝓘(ℝ, E))) ∞ (T% (S i)) V := by
    intro i
    exact (hS i).mono (fun y hy => (Set.mem_iInter.mp (asj hy)) i)
  have hscalar := hlist.2 V hVopen S aKL
  have hat := hscalar.contMDiffAt (hVopen.mem_nhds hxV)
  exact hat.mdifferentiableAt (by simp)
private theorem uSA
    (D : aO g) {m : ℕ} (T : bCE m)
    (L : List (bCE m)) :
    D.j7 (btk D (T :: L)) =
      fun x v ↦ D.j7 (bmE D T) x v +
        D.j7 (btk D L) x v := by
  classical
  funext x v
  have hT := oJu D [T] x
    (fun i : Fin (4 + m) ↦ v i.succ)
  have hL := oJu D L x
    (fun i : Fin (4 + m) ↦ v i.succ)
  have hT' : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ)
      (fun (y : M) ↦ bmE D T y
        (fun i : Fin (4 + m) ↦ FiberBundle.extend
          (Qa ℝ (Fin n)) (v i.succ) y)) x := by
    simpa [btk] using hT
  change D.j7
      (fun y w ↦ bmE D T y w + btk D L y w) x v = _
  simp only [aO.j7, Fin.cons_zero,
    Fin.cons_succ, mvfderiv_fun_add hT' hL, sub_apply,
    Finset.sum_add_distrib, add_apply]
  ring
private theorem uSB (D : aO g)
    {m : ℕ} (T : bCE m) :
    ∃ T₁ T₂ : bCE (m + 1),
      D.j7 (bmE D T) =
        fun x v ↦ bmE D T₁ x v +
          bmE D T₂ x v := by
  classical
  obtain ⟨σL, σR, hσ⟩ := uSp D
    T.bID T.bLU T.slots
  let T₁ : bCE (m + 1) :=
    { bID := T.bID + 1
      bLU := T.bLU
      er6 := by
        have d7s := T.er6
        omega
      negative := T.negative
      slots := σL }
  let T₂ : bCE (m + 1) :=
    { bID := T.bID
      bLU := T.bLU + 1
      er6 := by
        have d7s := T.er6
        omega
      negative := T.negative
      slots := σR }
  have uSC (S : r6 n M (4 + m)) :
      D.j7 (fun y w ↦ -S y w) =
        fun x v ↦ -D.j7 S x v := by
    funext x v
    simp only [aO.j7, Fin.cons_zero,
      Fin.cons_succ, mvfderiv_fun_neg, neg_apply, Function.update,
      Finset.sum_neg_distrib]
    ring
  by_cases hneg : T.negative = true
  · refine ⟨T₁, T₂, ?_⟩
    have h := uSC (b0X D T.bID T.bLU T.slots)
    rw [show bmE D T =
        (fun x v ↦ -b0X D T.bID T.bLU T.slots x v) by
          funext x v; simp [bmE, hneg]]
    rw [h]
    simp only [T₁, T₂, bmE, hneg, ↓reduceIte]
    rw [hσ]
    funext x v
    ring
  · refine ⟨T₁, T₂, ?_⟩
    have hfalse : T.negative = false := by
      cases h : T.negative <;> simp_all
    have heval : bmE D T =
        b0X D T.bID T.bLU T.slots := by
      funext y v
      simp [bmE, hneg]
    calc
      D.j7 (bmE D T) =
          D.j7
            (b0X D T.bID T.bLU T.slots) := by
        rw [heval]
      _ = fun y v ↦
          b0X D (T.bID + 1) T.bLU σL y v +
            b0X D T.bID (T.bLU + 1) σR y v := hσ
      _ = fun y v ↦ bmE D T₁ y v +
          bmE D T₂ y v := by
        funext y v
        simp [T₁, T₂, bmE, hfalse]
private theorem uSD (D : aO g)
    {m : ℕ} (L : List (bCE m)) :
    ∃ L' : List (bCE (m + 1)),
      L'.length = 2 * L.length ∧
      D.j7 (btk D L) =
        btk D L' := by
  classical
  induction L with
  | nil =>
      refine ⟨[], by simp, ?_⟩
      funext x v
      simp [btk, aO.j7,
        mvfderiv_const, Finset.sum_const_zero]
  | cons T L ih =>
      obtain ⟨T₁, T₂, hT⟩ := uSB D T
      obtain ⟨L', uSE, hL⟩ := ih
      refine ⟨T₁ :: T₂ :: L', ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · rw [uSA D T L, hT, hL]
        funext x v
        simp [btk]
        ring
private theorem uSF
    (D : aO g) (m : ℕ) :
    ∃ L : List (bCE m), L.length = cHU m ∧
      cQ7 D m = btk D L := by
  induction m with
  | zero =>
      obtain ⟨L, hlen, heval⟩ := uSG D
      exact ⟨L, by simpa [cHU] using hlen,
        by simpa [cQ7] using heval⟩
  | succ m ih =>
      obtain ⟨L, uSE, hL⟩ := ih
      obtain ⟨Ld, ae1E, hLd⟩ := uSD D L
      obtain ⟨Lc, ae1F, hLc⟩ := uSH D m
      refine ⟨Ld ++ Lc, ?_, ?_⟩
      · simp only [List.length_append]
        simp only [cHU] at *
        omega
      · have hder := congrArg D.j7 hL
        rw [cQ7, hder, hLd, hLc,
          uSx]
private theorem uSI (D : aO g)
    {m : ℕ} (T : bCE m) (x : M) :
    g.acp (bmE D T) x ≤
      (Module.finrank ℝ (Qb (𝓡 n) x) : ℝ) *
        D.aah T.bID x * D.aah T.bLU x := by
  have h := uSq D T.bID T.bLU
    (k := 4 + m) T.slots x
  by_cases hneg : T.negative = true
  · simpa [bmE, hneg, RiemannianMetric.acp,
      sq, mul_assoc] using h
  · have heval : bmE D T =
        b0X D T.bID T.bLU T.slots := by
      funext y v
      simp [bmE, hneg]
    rw [heval]
    exact h
private noncomputable def ffG (D : aO g)
    {m : ℕ} (L : List (bCE m)) (x : M) :
    Qa ℝ
      (Fin (4 + m) → Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :=
  WithLp.toLp 2
    (fun a : Fin (4 + m) → Fin (Module.finrank ℝ (Qb (𝓡 n) x)) ↦
      btk D L x
        (fun i : Fin (4 + m) ↦ g.orthonormalBasis x (a i)))
private theorem uSJ (D : aO g)
    {m : ℕ} (T : bCE m) (L : List (bCE m)) (x : M) :
    ffG D (T :: L) x =
      ffG D [T] x + ffG D L x := by
  apply congrArg (WithLp.toLp 2)
  funext a
  simp [ffG, btk, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]
private theorem lhD (D : aO g)
    {m : ℕ} (L : List (bCE m)) (x : M) :
    ‖ffG D L x‖ = g.acp (btk D L) x := by
  classical
  rw [EuclideanSpace.norm_eq]
  simp only [ffG, PiLp.toLp_apply,
    Real.norm_eq_abs, sq_abs]
  rfl
private theorem uSK
    (D : aO g) {m : ℕ} (T : bCE m) (x : M) :
    g.acp (bmE D T) x ≤
      (Module.finrank ℝ (Qb (𝓡 n) x) : ℝ) *
        (∑ i ∈ Finset.range (m + 1),
          D.aah i x * D.aah (m - i) x) := by
  have hterm := uSI D T x
  have hnon : ∀ i ∈ Finset.range (m + 1),
      0 ≤ D.aah i x * D.aah (m - i) x := by
    intro i hi
    exact mul_nonneg
      (by unfold aO.aah RiemannianMetric.acp
          exact Real.sqrt_nonneg _)
      (by unfold aO.aah RiemannianMetric.acp
          exact Real.sqrt_nonneg _)
  have hmem : T.bID ∈ Finset.range (m + 1) := by
    apply Finset.mem_range.mpr
    have d7s : T.bID + T.bLU = m := T.er6
    omega
  have hprod : D.aah T.bID x *
      D.aah T.bLU x ≤
      ∑ i ∈ Finset.range (m + 1),
        D.aah i x * D.aah (m - i) x := by
    have hs := Finset.single_le_sum hnon hmem
    have d7s : T.bID + T.bLU = m := T.er6
    simpa [show m - T.bID = T.bLU by omega] using hs
  have er7 : g.acp (bmE D T) x ≤
      (Module.finrank ℝ (Qb (𝓡 n) x) : ℝ) *
        (D.aah T.bID x *
          D.aah T.bLU x) := by
    simpa only [mul_assoc] using hterm
  exact er7.trans (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _))
private theorem uSL (D : aO g)
    {m : ℕ} (L : List (bCE m)) (x : M) :
    g.acp (btk D L) x ≤
      (Module.finrank ℝ (Qb (𝓡 n) x) : ℝ) * (L.length : ℝ) *
        (∑ i ∈ Finset.range (m + 1),
          D.aah i x * D.aah (m - i) x) := by
  classical
  induction L with
  | nil =>
      have hzero : btk D ([] : List (bCE m)) = 0 := by
        funext y v
        simp [btk]
      rw [hzero]
      simp [RiemannianMetric.acp]
  | cons T L ih =>
      have hT := uSK D T x
      have hvec := uSJ D T L x
      have hnorm := norm_add_le (ffG D [T] x)
        (ffG D L x)
      rw [← hvec, lhD D (T :: L) x,
        lhD D [T] x,
        lhD D L x] at hnorm
      have bHA : g.acp (btk D [T]) x =
          g.acp (bmE D T) x := by
        have heval : btk D [T] = bmE D T := by
          funext y v
          simp [btk]
        rw [heval]
      calc
        g.acp (btk D (T :: L)) x ≤
            g.acp (bmE D T) x +
              g.acp (btk D L) x := by
          simpa [bHA] using hnorm
        _ ≤ (Module.finrank ℝ (Qb (𝓡 n) x) : ℝ) *
              (∑ i ∈ Finset.range (m + 1),
                D.aah i x * D.aah (m - i) x) +
            (Module.finrank ℝ (Qb (𝓡 n) x) : ℝ) * (L.length : ℝ) *
              (∑ i ∈ Finset.range (m + 1),
                D.aah i x * D.aah (m - i) x) :=
          add_le_add hT ih
        _ = (Module.finrank ℝ (Qb (𝓡 n) x) : ℝ) *
              ((T :: L).length : ℝ) *
              (∑ i ∈ Finset.range (m + 1),
                D.aah i x * D.aah (m - i) x) := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring
theorem uSM (D : aO g)
    (m : ℕ) (x : M) :
    g.acp (cQ7 D m) x ≤
      (Module.finrank ℝ (Qb (𝓡 n) x) : ℝ) *
        (cHU m : ℝ) *
        (∑ i ∈ Finset.range (m + 1),
          D.aah i x * D.aah (m - i) x) := by
  obtain ⟨L, hlen, hrep⟩ := uSF D m
  rw [hrep]
  have h := uSL D L x
  simpa [hlen, mul_assoc] using h
end PoincareMT.aaH
end
section
open scoped Topology unitInterval
open Topology
universe u
namespace PoincareMT
def icW {X : Type u} [Qc X]
    (q : aGf) (F : C(abk, X))
    (x : X) (hx : F q.pole = x) : GenLoop (Fin 2) X x :=
  ⟨F.comp q.map, fun z hz => by
    change F (q.map z) = x
    rw [q.cf7 z hz, hx]⟩
theorem oNq
    {X : Type u} [Qc X] (q : aGf)
    (F : C(I × (Fin 2 → I), X))
    (hF : ∀ t z w, z ∈ Cube.boundary (Fin 2) → w ∈ Cube.boundary (Fin 2) →
      F (t, z) = F (t, w)) :
    ∃ G : C(I × abk, X), ∀ t z, G (t, q.map z) = F (t, z) := by
  classical
  let lift : abk → (Fin 2 → I) := fun c => (q.surjective c).choose
  have hlift (c : abk) : q.map (lift c) = c := (q.surjective c).choose_spec
  let G : I × abk → X := fun z => F (z.1, lift z.2)
  have hG (t : I) (z : Fin 2 → I) : G (t, q.map z) = F (t, z) := by
    change F (t, lift (q.map z)) = F (t, z)
    rcases (q.dQZ _ _).mp (hlift (q.map z)) with h | h
    · rw [h]
    · exact hF t _ _ h.1 h.2
  let Q : C(I × (Fin 2 → I), I × abk) :=
    ⟨fun z => (z.1, q.map z.2),
      continuous_fst.prodMk (q.map.continuous.comp continuous_snd)⟩
  have lkp : Function.Surjective Q := by
    rintro ⟨t, c⟩
    exact ⟨(t, lift c), by change (t, q.map (lift c)) = (t, c); rw [hlift]⟩
  have nUw : IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap
    Q.continuous lkp
  have hcont : Qr G := nUw.continuous_iff.mpr (by
    have heq : G ∘ Q = F := by funext z; exact hG z.1 z.2
    rw [heq]
    exact F.continuous)
  exact ⟨⟨G, hcont⟩, hG⟩
theorem u3C
    (B : aGH.{u})
    {X : Type u} [Qc X] (q : aGf)
    (F : C(abk, X)) {x y : X} (hx : F q.pole = x) (p : Path x y) :
    ∃ (G : C(abk, X)) (hy : G q.pole = y),
      F.Homotopic G ∧
      bfF.map (B.transport 2) p
        (Quotient.mk' (icW q F x hx)) =
          Quotient.mk' (icW q G y hy) := by
  let side : C(I × Cube.boundary (Fin 2), X) :=
    ⟨fun z => p z.1, p.continuous.comp continuous_fst⟩
  obtain ⟨H, hH0, hHb⟩ := Poincare.Topology.d7O
    (F.comp q.map) side (by
      intro z
      change p 0 = F (q.map z.val)
      rw [p.source, q.cf7 z.val z.property, hx])
  obtain ⟨J, hJ⟩ := oNq q H (by
    intro t z w hz hw
    exact (hHb t ⟨z, hz⟩).trans (hHb t ⟨w, hw⟩).symm)
  have hJ0 (c : abk) : J (0, c) = F c := by
    obtain ⟨z, rfl⟩ := q.surjective c
    rw [hJ, hH0]
    rfl
  have oNr (t : I) : J (t, q.pole) = p t := by
    let z : Fin 2 → I := fun _ => 0
    have hz : z ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
    rw [← q.cf7 z hz, hJ]
    exact hHb t ⟨z, hz⟩
  let G : C(abk, X) :=
    ⟨fun c => J (1, c), J.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hy : G q.pole = y := (oNr 1).trans p.target
  let hom : F.Homotopy G :=
    { toContinuousMap := J
      map_zero_left := hJ0
      map_one_left := fun _ => rfl }
  refine ⟨G, hy, ⟨hom⟩, ?_⟩
  let down : C(ULift.{u} abk, abk) :=
    ⟨ULift.down, continuous_uliftDown⟩
  let generator : GenLoop (Fin 2) (ULift.{u} abk) (ULift.up q.pole) :=
    ⟨⟨fun z => ULift.up (q.map z), continuous_uliftUp.comp q.map.continuous⟩,
      fun z hz => congrArg ULift.up (q.cf7 z hz)⟩
  exact u3F B (hom.compContinuousMap down)
    (ULift.up q.pole) p hx hy oNr (Quotient.mk' generator)
theorem u3D
    {X : Type u} [Qc X] (q : aGf)
    (F G : C(abk, X)) (x : X)
    (hF : F q.pole = x) (hG : G q.pole = x)
    (alR : Quotient.mk' (icW q F x hF) =
      Quotient.mk' (icW q G x hG)) : F.Homotopic G := by
  obtain ⟨H⟩ := Quotient.exact alR
  obtain ⟨J, hJ⟩ := oNq q H.toHomotopy.toContinuousMap (by
    intro t z w hz hw
    exact (H.prop t z hz).trans ((show F (q.map z) = F (q.map w) by
      rw [q.cf7 z hz, q.cf7 w hw]).trans
        (H.prop t w hw).symm))
  refine ⟨{ toContinuousMap := J
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro c
    obtain ⟨z, rfl⟩ := q.surjective c
    exact (hJ 0 z).trans (H.apply_zero z)
  · intro c
    obtain ⟨z, rfl⟩ := q.surjective c
    exact (hJ 1 z).trans (H.apply_one z)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology intervalIntegral
universe u
namespace PoincareMT
noncomputable def u2d
    {M : Type u} [Qc M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {a b : ℝ}
    (input : bLt M a b)
    (hab : a < b)
    (connected : IsConnected (Set.univ : Set M))
    (basepoint : M)
    (gw2 : Subsingleton (HomotopyGroup.Pi 2 M basepoint))
    (S : aPQ.{u})
    (alpha : HomotopyGroup.Pi 2 (yW (M := M))
      (aky basepoint))
    (hrep : bLY S.quotient basepoint alpha input.family)
    (cH2 : HomotopyGroup.Pi 2
      (yW (M := M)) (aky basepoint) ≃*
      HomotopyGroup.Pi 3 M basepoint)
    (hnonzero : cH2 alpha ≠ 1)
    (lka : ∀ t : Set.Icc a b, ∃ x : M,
      (input.flow.connection t.1).aF x =
        aSJ input.flow t.1)
    (jzL : Qr (fun t : Set.Icc a b =>
      aSJ input.flow t.1)) :
    eOA input := by
  let witness := Classical.choose hrep
  let daZ := Classical.choose_spec hrep
  let Gamma : beX (M := M) := witness
  have aiA : bvG S.quotient basepoint Gamma := daZ.1
  have alR : bCF Gamma = ⟨basepoint, alpha⟩ := daZ.2.1
  have hhom : input.family.Homotopic (boF Gamma) := daZ.2.2
  have aal : alpha ≠ 1 := by
    intro h
    apply hnonzero
    rw [h]
    exact cH2.map_one
  have u2e :
      ¬ (boF Gamma).Homotopic (dxp basepoint) :=
    u1D S input.compact connected basepoint
      gw2 alpha Gamma aiA alR aal
  refine {
    u2f := hab
    connected := connected
    basepoint := basepoint
    ff4 := gw2
    oMc := ?_
    lka := lka
    jzL := jzL }
  intro hconst
  apply u2e
  exact hhom.symm.trans hconst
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
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
private def gDA (F : bY n M (Ico a b)) (x : M)
    (z : Qa ℝ (Fin n)) (t : ℝ) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n)) (Qb (𝓡 n))
    (Qa ℝ (Fin n)) (Qb (𝓡 n))
    x ((extChartAt (𝓡 n) x).symm z) x ((extChartAt (𝓡 n) x).symm z)
    (anK F t ((extChartAt (𝓡 n) x).symm z))
private theorem wk3
    (F : bY n M (Ico a b)) (x : M) {c : ℝ} (hac : a ≤ c) (hcb : c < b) :
    Qh ℝ ∞ (Function.uncurry (gDA F x))
      ((extChartAt (𝓡 n) x).target ×ˢ Icc a c) := by
  let E := Qa ℝ (Fin n)
  let : Qk (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qq ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let : Qk ((E →L[ℝ] E) →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : Qq ℝ ((E →L[ℝ] E) →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedSpace
  let e := extChartAt (𝓡 n) x
  let A : E → ℝ → (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E := fun z s =>
    ContinuousLinearMap.compL ℝ E E E (fiN F x z s)
  have hsub : Icc a c ⊆ Ico a b := fun s hs => ⟨hs.1, hs.2.trans_lt hcb⟩
  have cbq (z : E) (hz : z ∈ e.target) : e.symm z ∈
      (trivializationAt E (Qb (𝓡 n)) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    simpa only [e, extChartAt_source] using e.map_target hz
  have hA : Qh ℝ ∞ (Function.uncurry A) (e.target ×ˢ Icc a c) :=
    (ContinuousLinearMap.compL ℝ E E E).contDiff.comp_contDiffOn
      ((lyq F x).mono (prod_mono Subset.rfl hsub))
  have oC : Qh ℝ ∞ (fun z => gDA F x z a) e.target := by
    apply (contDiffOn_const : Qh ℝ ∞ (fun _ : E => ContinuousLinearMap.id ℝ E)
      e.target).congr
    intro z hz
    exact wk4 F (hac.trans_lt hcb) x _ (cbq z hz)
  have adR : ∀ z ∈ e.target, ∀ s ∈ Icc a c,
      Qp (gDA F x z)
        (A z s (gDA F x z s)) (Icc a c) s := by
    intro z hz s hs
    exact (wk5 F x _ (cbq z hz)
      (hsub hs)).mono hsub
  exact o3c A hac (isOpen_extChartAt_target x) hA
    (gDA F x) oC adR
private theorem wk6
    (F : bY n M (Ico a b)) {m : WithTop ℕ∞}
    (lC : ∀ x : M, ∀ c : ℝ, a ≤ c → c < b →
      Qh ℝ m (Function.uncurry (gDA F x))
        ((extChartAt (𝓡 n) x).target ×ˢ Icc a c)) :
    Qg (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))) m
      (fun p : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        (E := fun y => Qb (𝓡 n) y →L[ℝ] Qb (𝓡 n) y)
        p.2 (anK F p.1 p.2)) (Ico a b ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, _⟩
  obtain ⟨c, htc, hcb⟩ := exists_between ht.2
  have hac : a ≤ c := ht.1.trans htc.le
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  let e := extChartAt (𝓡 n) x
  let S : Set (ℝ × M) := Icc a c ×ˢ e.source
  have harg : Qn (𝓘(ℝ, ℝ).prod (𝓡 n))
      (𝓘(ℝ, Qa ℝ (Fin n)).prod 𝓘(ℝ, ℝ)) m
      (fun p : ℝ × M => (e p.2, p.1)) S (t, x) :=
    ((contMDiffAt_extChartAt (I := 𝓡 n) (x := x)).comp (t, x)
      contMDiffAt_snd).contMDiffWithinAt.prodMk contMDiffWithinAt_fst
  have hmap : MapsTo (fun p : ℝ × M => (e p.2, p.1)) S (e.target ×ˢ Icc a c) :=
    fun p hp => ⟨e.map_source hp.2, hp.1⟩
  have h := ((lC x c hac hcb) (e x, t)
    ⟨mem_extChartAt_target x, ht.1, htc.le⟩).contMDiffWithinAt
  have hc := h.comp (t, x) (by
    simpa +instances only [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] using harg) hmap
  have hS : S ∈ 𝓝[Ico a b ×ˢ univ] (t, x) := by
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨Iio c ×ˢ e.source,
      (isOpen_Iio.prod (isOpen_extChartAt_source (I := 𝓡 n) x)).mem_nhds
        ⟨htc, mem_extChartAt_source x⟩, ?_⟩
    intro p hp
    exact ⟨⟨hp.2.1.1, hp.1.1.le⟩, hp.1.2⟩
  have hlocal := hc.mono_of_mem_nhdsWithin hS
  apply hlocal.congr_of_eventuallyEq
  · filter_upwards [hS] with p hp
    exact congrArg (fun y : M =>
      ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n)) (Qb (𝓡 n))
        (Qa ℝ (Fin n)) (Qb (𝓡 n)) x y x y
        (anK F p.1 y)) (e.left_inv hp.2).symm
  · exact congrArg (fun y : M =>
      ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n)) (Qb (𝓡 n))
        (Qa ℝ (Fin n)) (Qb (𝓡 n)) x y x y
        (anK F t y)) (e.left_inv (mem_extChartAt_source x)).symm
theorem lGt (F : bY n M (Ico a b)) :
    Qg (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        (E := fun y => Qb (𝓡 n) y →L[ℝ] Qb (𝓡 n) y)
        p.2 (anK F p.1 p.2)) (Ico a b ×ˢ univ) :=
  wk6 F (fun x _ hac hcb =>
    wk3 F x hac hcb)
end PoincareMT.bY.Frame
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open MeasureTheory
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {x : G.Point}
private theorem bys : T2Space (G.Horizontal x) :=
  FiberBundle.t2Space (Qa ℝ (Fin n)) G.Horizontal x
attribute [local instance] bys
theorem vKv
    (b : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (hb : ∀ i j, G.e9.q8.inner x (b i) (b j) =
      if i = j then 1 else 0) (v : Qa ℝ (Fin n)) :
    G.e9.q8.inner x
      (b.bTr v) (b.bTr v) = ‖v‖ ^ 2 := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  have ho : Orthonormal ℝ b := orthonormal_iff_ite.mpr hb
  let e := (b.toOrthonormalBasis ho).repr.symm
  have hi := e.inner_map_map v v
  exact hi.trans (real_inner_self_eq_norm_sq v)
private theorem o2l
    (b : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (hb : ∀ i j, G.e9.q8.inner x (b i) (b j) =
      if i = j then 1 else 0) :
    (fun Z => Real.rpow (2 : ℝ) (n : ℝ) *
      Real.exp (-G.e9.q8.inner x Z Z)) ∘ b.bTr =
      fun v => (2 : ℝ) ^ n * Real.exp (-‖v‖ ^ 2) := by
  funext v
  have hpow : Real.rpow (2 : ℝ) (n : ℝ) = (2 : ℝ) ^ n := Real.rpow_natCast _ _
  simp only [Function.comp_apply, vKv b hb, hpow]
theorem o2m
    (b : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (hb : ∀ i j, G.e9.q8.inner x (b i) (b j) =
      if i = j then 1 else 0) :
    Integrable (fun Z => Real.rpow (2 : ℝ) (n : ℝ) *
      Real.exp (-G.e9.q8.inner x Z Z))
      (eum G b) := by
  have h := b.lxu
    (fun Z => Real.rpow (2 : ℝ) (n : ℝ) *
      Real.exp (-G.e9.q8.inner x Z Z)) Set.univ
  rw [o2l b hb] at h
  simpa only [Set.preimage_univ, integrableOn_univ, eum] using
    h.mpr (by simpa only [Set.preimage_univ, integrableOn_univ] using
      M10.gAu  n)
theorem vKw
    (b : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (hb : ∀ i j, G.e9.q8.inner x (b i) (b j) =
      if i = j then 1 else 0) :
    (∫ Z, Real.rpow (2 : ℝ) (n : ℝ) *
      Real.exp (-G.e9.q8.inner x Z Z)
      ∂eum G b) = bFY n := by
  have h := b.lxv
    (fun Z => Real.rpow (2 : ℝ) (n : ℝ) *
      Real.exp (-G.e9.q8.inner x Z Z)) Set.univ
  rw [o2l b hb] at h
  simpa only [Set.preimage_univ, setIntegral_univ,
    M10.ijw, eum] using h
theorem vKx
    {T τ : ℝ} {E : acB G T x} {H : alT G T τ x E}
    (D : cmE G T τ x E H) :
    Integrable (fun Z => Real.rpow (2 : ℝ) (n : ℝ) *
      Real.exp (-G.e9.q8.inner x Z Z)) D.btp := by
  rw [D.idh]
  exact o2m D.bcm D.fNA
end PoincareMT.k6
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.k6
theorem o2z {n : ℕ} {a J : ℝ → ℝ}
    {K R L s : ℝ} (hs : 0 < s) (ha : Qi a (-K / s ^ 2) s)
    (hJ : Qi J (2 * s * J s * (R + L)) s) :
    Qi (fun r => Real.rpow r (-(n : ℝ)) * Real.exp (-a r) * J r)
      ((Real.rpow s (-(n : ℝ)) * Real.exp (-a s) * J s) *
        (2 * s * (R + L) + K / s ^ 2 - (n : ℝ) / s)) s := by
  have hJ' : Qi J (J s * (2 * s * R + 2 * s * L)) s := by
    convert hJ using 1
    ring
  have h := M10.lw7 (n := 2 * n) hs ha hJ'
  have hdim : -( ((2 * n : ℕ) : ℝ)) / 2 = -(n : ℝ) := by
    push_cast
    ring
  rw [hdim] at h
  apply h.congr_deriv
  congr 1
  push_cast
  ring
theorem vK3 {n : ℕ} {a J : ℝ → ℝ}
    {K R L s : ℝ} (hs : 0 < s) (ha : Qi a (-K / s ^ 2) s)
    (hJ : Qi J (2 * s * J s * (R + L)) s) (vK4 : 0 ≤ J s)
    (hL : L ≤ (n : ℝ) / (2 * s ^ 2) - R - K / (2 * s ^ 3)) :
    deriv (fun r => Real.rpow r (-(n : ℝ)) * Real.exp (-a r) * J r) s ≤ 0 := by
  rw [(o2z hs ha hJ).deriv]
  apply mul_nonpos_of_nonneg_of_nonpos
  · exact mul_nonneg (mul_pos (Real.rpow_pos_of_pos hs _) (Real.exp_pos _)).le vK4
  · have heq : 2 * s * (R + L) + K / s ^ 2 - (n : ℝ) / s =
        2 * s * (L - ((n : ℝ) / (2 * s ^ 2) - R - K / (2 * s ^ 3))) := by
      field_simp [hs.ne']
      ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos zero_lt_two hs).le (sub_nonpos.mpr hL)
theorem vKK {f : ℝ → ℝ} {b c s : ℝ}
    (hanti : AntitoneOn f (Ioc 0 b)) (hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 c))
    (hs : s ∈ Ioc 0 b) : f s ≤ c := by
  apply ge_of_tendsto hlim
  filter_upwards [Ioc_mem_nhdsGT hs.1] with r hr
  exact hanti ⟨hr.1, hr.2.trans hs.2⟩ hs hr.2
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {C : Type u} [Qc C]
  [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
  {J : Set ℝ} {F : bY n C J} {T iE τ : ℝ} {p q : C}
theorem vKq {γ δ : ℝ → C} {s : ℝ}
    (h : γ =ᶠ[𝓝 s] δ) (d : ℝ → ℝ) :
    c1z F T γ d s = c1z F T δ d s := by
  have hd := h.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n)
  have hv : (jV (n := n) γ s : Qa ℝ (Fin n)) =
      jV (n := n) δ s :=
    congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin n) => L 1) hd
  have zW : (⟨γ s, jV (n := n) γ s⟩ : TangentBundle (𝓡 n) C) =
      ⟨δ s, jV (n := n) δ s⟩ :=
    Bundle.TotalSpace.ext h.eq_of_nhds (heq_of_eq hv)
  have hvalue := congrArg (fun v : TangentBundle (𝓡 n) C =>
    -d s - (F.connection (T - s)).aF v.1 / s -
      2 * mvfderiv (𝓡 n) (F.connection (T - s)).aF v.1 v.2 +
      2 * (F.connection (T - s)).e4 v.1 v.2 v.2) zW
  unfold c1z
  exact hvalue
noncomputable def vJ8
    (r : aZQ F T iE p q τ) (a : adA F T 0 τ)
    (heq : EqOn r.path.curve a.curve (Icc 0 τ)) :
    aZQ F T iE p q τ where
  ai5 := r.ai5
  ad4 := r.ad4
  path := a
  fiH := (heq ⟨le_rfl, r.ai5.le⟩).symm.trans r.fiH
  fiI := (heq ⟨r.ai5.le, le_rfl⟩).symm.trans r.fiI
  minimizing := M10.eQ0 r.minimizing heq
  ijW := r.ijW.trans
    (congrArg (fun b : ℝ => b / (2 * Real.sqrt τ))
      (M10.fgo r.ai5.le heq))
  ijV := fun a' ha' hb' hm' =>
    (r.ijV a' ha' hb' hm').trans heq
  neighborhood := r.neighborhood
  a5x := r.a5x
  aCc := r.aCc
  representative := r.representative
  cbo := r.cbo
  eQ7 := r.eQ7
  eQ8 := r.eQ8
  dSj := r.dSj
  fUl_derivative := r.fUl_derivative
  bI3 := r.bI3
  ijX := by
    intro s hs
    simpa only [heq (Ioo_subset_Icc_self hs)] using r.ijX s hs
  jGx := r.jGx.congr_uIoo (by
    intro s hs
    have hso : s ∈ Ioo 0 τ := by simpa only [uIoo_of_le r.ai5.le] using hs
    have iJ : r.path.curve =ᶠ[𝓝 s] a.curve :=
      eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hso) (heq.mono Ioo_subset_Icc_self)
    exact congrArg (fun b : ℝ => s * Real.sqrt s * b)
      (vKq iJ r.bI3))
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.k6
variable {n : ℕ} {M N : Type*}
  [Qc M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [T3Space M] [Qo M] [Qx M]
  [Qc N] [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ N] [T3Space N] [Qo N] [Qx N]
  (g : RiemannianMetric n M) (h : RiemannianMetric n N)
  (f : Qs M N)
  (hsource : f.source = univ)
  (hf : Qw (𝓡 n) (𝓡 n) ∞ f)
  (hfi : Qg (𝓡 n) (𝓡 n) ∞ f.symm f.target)
  (d7 : ∀ x (v w : Qb (𝓡 n) x),
    h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) =
      g.inner x v w)
include hf d7 in
omit [T3Space M] [Qo M] [Qx M]
  [T3Space N] [Qo N] [Qx N] in
private theorem vJY
    (c : Qs (Qa ℝ (Fin n)) M)
    (hc : Qg (𝓡 n) (𝓡 n) ∞ c c.source)
    {z : Qa ℝ (Fin n)} (hz : z ∈ c.source) :
    M10.asc h (c.trans f) z = M10.asc g c z := by
  have hd := mfderiv_comp z ((hf (c z)).mdifferentiableAt (by simp))
    ((hc.contMDiffAt (c.open_source.mem_nhds hz)).mdifferentiableAt (by simp))
  unfold M10.asc
  congr 1
  congr 1
  funext i j
  change h.inner (f (c z))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c) z (EuclideanSpace.basisFun (Fin n) ℝ i))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c) z (EuclideanSpace.basisFun (Fin n) ℝ j)) =
    g.inner (c z)
      (mfderiv (𝓡 n) (𝓡 n) c z (EuclideanSpace.basisFun (Fin n) ℝ i))
      (mfderiv (𝓡 n) (𝓡 n) c z (EuclideanSpace.basisFun (Fin n) ℝ j))
  rw [hd]
  exact d7 (c z) _ _
include hsource hf hfi d7
private theorem vJZ
    (c : Qs (Qa ℝ (Fin n)) M)
    (hc : Qg (𝓡 n) (𝓡 n) ∞ c c.source)
    (hci : Qg (𝓡 n) (𝓡 n) ∞ c.symm c.target)
    {B : Set M} (hB : Qz B) (hBc : B ⊆ c.target) :
    m7 h (f '' B) = m7 g B := by
  let A := c ⁻¹' B ∩ c.source
  have hsub : Qz ((Subtype.val : c.source → Qa ℝ (Fin n)) ⁻¹'
      (c ⁻¹' B)) := hB.preimage c.continuousOn.domRestrict.measurable
  have hA : Qz A := by
    simpa only [A, Subtype.range_coe] using
      (MeasurableEmbedding.subtype_coe c.open_source.measurableSet).measurableSet_preimage.mp hsub
  have hAc : A ⊆ c.source := inter_subset_right
  have hcA : c '' A = B := by
    change c '' (c ⁻¹' B ∩ c.source) = B
    rw [image_preimage_inter, c.image_source_eq_target, inter_eq_left.mpr hBc]
  have hAf : A ⊆ (c.trans f).source := by
    intro z hz
    exact ⟨hAc hz, by rw [hsource]; exact mem_univ _⟩
  have hcf : Qg (𝓡 n) (𝓡 n) ∞ (c.trans f) (c.trans f).source :=
    hf.comp_contMDiffOn (hc.mono inter_subset_left)
  have vJ0 : Qg (𝓡 n) (𝓡 n) ∞ (c.trans f).symm (c.trans f).target :=
    hci.comp (hfi.mono inter_subset_left) inter_subset_right
  have vJ1 : (c.trans f) '' A = f '' B := by
    change (f ∘ c) '' A = f '' B
    exact (image_image f c A).symm.trans (congrArg (fun S => f '' S) hcA)
  rw [← vJ1, M10.cBa h (c.trans f)
    (hcf.of_le (by simp)) (vJ0.of_le (by simp)) hA hAf,
    ← hcA, M10.cBa g c
      (hc.of_le (by simp)) (hci.of_le (by simp)) hA hAc]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hA] with z hz
  rw [vJY g h f hf d7 c hc (hAc hz)]
variable [SecondCountableTopology M]
theorem vJ2 :
    ((m7 h).restrict f.target).map f.symm = m7 g := by
  let μ := ((m7 h).restrict f.target).map f.symm
  let ν := m7 g
  have hlocal (x : M) : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ A : Set M, Qz A → A ⊆ U → μ A = ν A := by
    let c := (chartAt (Qa ℝ (Fin n)) x).symm
    have hc : Qg (𝓡 n) (𝓡 n) ∞ c c.source := contMDiffOn_chart_symm
    have hci : Qg (𝓡 n) (𝓡 n) ∞ c.symm c.target := contMDiffOn_chart
    refine ⟨c.target, c.open_target, mem_chart_source _ x, ?_⟩
    intro A hA hAU
    change ((m7 h).restrict f.target).map f.symm A =
      m7 g A
    rw [M10.dbT f (m7 h) hA
      (by rw [hsource]; exact subset_univ _)]
    exact vJZ g h f hsource hf hfi d7 c hc hci hA hAU
  ext A hA
  apply M10.ijx (U := univ) (fun _ => (1 : ℝ≥0∞))
    tendsto_const_nhds ?_ ?_ hA (subset_univ A)
  · intro _ x _
    obtain ⟨U, hU, hx, heq⟩ := hlocal x
    exact ⟨U, hU, hx, fun B hB hBU => by rw [one_mul, heq B hB hBU]⟩
  · intro _ x _
    obtain ⟨U, hU, hx, heq⟩ := hlocal x
    exact ⟨U, hU, hx, fun B hB hBU => by rw [one_mul, heq B hB hBU]⟩
theorem vJ3 {A : Set M} (hA : Qz A) :
    m7 h (f '' A) = m7 g A := by
  rw [← M10.dbT f (m7 h) hA
    (by rw [hsource]; exact subset_univ _),
    vJ2 g h f hsource hf hfi d7]
theorem o2c :
    (m7 g).map f = (m7 h).restrict f.target := by
  have hrange : range f = f.target := by
    rw [← image_univ, ← hsource, f.image_source_eq_target]
  ext A hA
  rw [Measure.map_apply hf.continuous.measurable hA,
    ← vJ3 g h f hsource hf hfi d7
      (hA.preimage hf.continuous.measurable),
    image_preimage_eq_inter_range, hrange, Measure.restrict_apply hA]
theorem vJ4 {A : Set N}
    (hA : Qz A) (bzP : A ⊆ f.target) :
    ((m7 g).restrict (f ⁻¹' A)).map f =
      (m7 h).restrict A := by
  rw [← Measure.restrict_map hf.continuous.measurable hA,
    o2c g h f hsource hf hfi d7,
    Measure.restrict_restrict hA, inter_eq_left.mpr bzP]
theorem vJ5 {A : Set N}
    (hA : Qz A) (bzP : A ⊆ f.target) (φ : N → ℝ) :
    (∫ q in A, φ q ∂m7 h) =
      ∫ c in f ⁻¹' A, φ (f c) ∂m7 g := by
  rw [← vJ4 g h f hsource hf hfi d7 hA bzP]
  exact (f.isOpenEmbedding hsource).measurableEmbedding.integral_map φ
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
  {T τ₁ c τ₂ : ℝ} {x z₁ z₂ y : G.Point}
theorem vIK (j5 : aaM.{u} n)
    (p : zH G T τ₁ c x z₁) (q : zH G T c τ₂ z₂ y)
    (γ : ℝ → G.Point) {a b : ℝ}
    (ha : τ₁ < a) (hac : a < c) (hcb : c < b) (hb : b < τ₂)
    (hγ : Qg (𝓘(ℝ, ℝ)) (gI n) 1 γ (Ioo τ₁ τ₂))
    (hleft : ∀ t ≤ a, γ t = p.curve t) (hright : ∀ t, b ≤ t → γ t = q.curve t) :
    Qu (aD5 G γ (aEb G γ)) volume τ₁ τ₂ := by
  have hab : a < b := hac.trans hcb
  have agG : Qu (aD5 G γ (aEb G γ))
      volume a b := ((oYE j5 isOpen_Ioo hγ).mono
        (fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩)).intervalIntegrable_of_Icc hab.le
  have luL := p.a7U.mono_set
    (show uIcc τ₁ a ⊆ uIcc τ₁ c by
      rw [uIcc_of_le ha.le, uIcc_of_le p.ad4.le]
      exact Icc_subset_Icc_right hac.le)
  have vIL : Qu (aD5 G γ (aEb G γ))
      volume τ₁ a := luL.congr_uIoo (by
    intro s hs
    rw [uIoo_of_le ha.le] at hs
    symm
    apply gzR p ⟨hs.1, hs.2.trans hac⟩
    filter_upwards [gt_mem_nhds hs.2] with t ht
    exact hleft t ht.le)
  have luM := q.a7U.mono_set
    (show uIcc b τ₂ ⊆ uIcc c τ₂ by
      rw [uIcc_of_le hb.le, uIcc_of_le q.ad4.le]
      exact Icc_subset_Icc_left hcb.le)
  have vIM : Qu (aD5 G γ (aEb G γ))
      volume b τ₂ := luM.congr_uIoo (by
    intro s hs
    rw [uIoo_of_le hb.le] at hs
    symm
    apply gzR q ⟨hcb.trans hs.1, hs.2⟩
    filter_upwards [lt_mem_nhds hs.1] with t ht
    exact hright t ht.le)
  exact vIL.trans (agG.trans vIM)
noncomputable def vIz (j5 : aaM.{u} n)
    (p : zH G T τ₁ c x z₁) (q : zH G T c τ₂ z₂ y)
    (γ : ℝ → G.Point) {a b : ℝ}
    (ha : τ₁ < a) (hac : a < c) (hcb : c < b) (hb : b < τ₂)
    (hcont : Qf γ (Icc τ₁ τ₂))
    (hγ : Qg (𝓘(ℝ, ℝ)) (gI n) 1 γ (Ioo τ₁ τ₂))
    (lB : ∀ t ∈ Icc τ₁ τ₂, G.e9.rW (γ t) = T - t)
    (hleft : ∀ t ≤ a, γ t = p.curve t) (hright : ∀ t, b ≤ t → γ t = q.curve t) :
    zH G T τ₁ τ₂ x y where
  akW := p.akW
  ad4 := p.ad4.trans q.ad4
  a0H := p.a0H
  bhl := q.bhl
  curve := γ
  aTy := (hleft τ₁ ha.le).trans p.aTy
  aQy := (hright τ₂ hb.le).trans q.aQy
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
  a7U := vIK j5 p q γ ha hac hcb hb hγ hleft hright
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6.cIR
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ c : ℝ} {x y : G.Point}
  {q : zH G T τ₁ τ₂ x y}
  {p : zH G T τ₁ c x (q.curve c)} (D : cIR q p)
private noncomputable local instance cIM :
    Qk (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 :
    Qq ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qk
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Qq ℝ
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem vIE :
    Qg (𝓘(ℝ, ℝ)) (𝓡∂ 1) 1 (fun s => (D.lift (q.curve s)).1)
      (Icc (c - D.radius) (c + D.radius)) := by
  have hsub : Icc (c - D.radius) (c + D.radius) ⊆ Ioo τ₁ τ₂ :=
    fun _ hs => ⟨D.c1x.trans_le hs.1, hs.2.trans_lt D.eQ4⟩
  have hL := (D.et9.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp
    (q.a2Y.mono hsub) D.d9j
  exact fun s hs => (hL s hs).fst
theorem vID (j5 : aaM.{u} n) :
    let x₀ := (D.lift (q.curve c)).2
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (c - D.radius) (c + D.radius), ∀ v ∈ D.euo,
      ‖bTo (G.jN.wA D.index)
        (G.jN.metric D.index).metric T x₀ (s, v)‖ ≤ C ∧
      ‖cgH D.index (fun t => (D.lift (q.curve t)).1) x₀ (s, v)‖ ≤ C := by
  dsimp only
  let J := Icc (c - D.radius) (c + D.radius)
  let x₀ := (D.lift (q.curve c)).2
  let B := bTo (G.jN.wA D.index)
    (G.jN.metric D.index).metric T x₀
  let V := cgH D.index (fun t => (D.lift (q.curve t)).1) x₀
  have hpos : ∀ s ∈ J, 0 < s :=
    fun _ hs => (p.akW.trans_lt D.c1x).trans_le hs.1
  have htime : ∀ s ∈ J, T - s ∈ (G.jN.interval D.index).domain := by
    intro s hs
    have ht := (D.ijN _ (D.d9j s hs)).trans
      (q.ay6 s ⟨D.c1x.le.trans hs.1, hs.2.trans D.eQ4.le⟩)
    rw [← ht]
    exact (D.lift (q.curve s)).1.property
  have hM : Qf B (J ×ˢ D.euo) :=
    (gzY (G.jN.wA D.index)
      (G.jN.metric D.index).metric (G.jN.metric D.index).smooth
      T x₀ hpos htime).continuousOn.mono (fun _ hz => ⟨hz.1, D.dnt hz.2⟩)
  have hV : Qf V (J ×ˢ D.euo) :=
    (vzN j5 D.index
      (fun t => (D.lift (q.curve t)).1) x₀ D.vIE.continuousOn).mono
        (fun _ hz => ⟨hz.1, D.dnt hz.2⟩)
  have hcompact : Ql (J ×ˢ D.euo) := isCompact_Icc.prod D.o1C
  obtain ⟨CM, hCM⟩ := hcompact.exists_bound_of_continuousOn hM
  obtain ⟨CV, hCV⟩ := hcompact.exists_bound_of_continuousOn hV
  refine ⟨max (max CM CV) 0, le_max_right _ _, ?_⟩
  intro s hs v hv
  exact ⟨(hCM (s, v) ⟨hs, hv⟩).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (hCV (s, v) ⟨hs, hv⟩).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
end PoincareMT.k6.cIR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n))
noncomputable def cA3 (v t : ℝ) : G.Point :=
  (G.jN.cylinder b).tol9 ((lift (p.curve t)).1,
    (G.jN.wA b).bCZ (lift (p.curve t)).2 (v • η t))
noncomputable def bhw (v t : ℝ) : G.Point := by
  classical
  exact if t ∈ tsupport η then cA3 p b lift η v t else p.curve t
theorem eQH {t : ℝ} (ht : t ∉ tsupport η)
    (v : ℝ) : bhw p b lift η v t = p.curve t := by
  simp only [bhw, if_neg ht]
theorem fh6 {t : ℝ}
    (ht : (G.jN.cylinder b).tol9 (lift (p.curve t)) = p.curve t) (v : ℝ) :
    bhw p b lift η v t = cA3 p b lift η v t := by
  by_cases hs : t ∈ tsupport η
  · simp only [bhw, if_pos hs]
  · rw [eQH p b lift η hs]
    simp only [cA3, image_eq_zero_of_notMem_tsupport hs, smul_zero,
      TopologicalSpace.Opens.cIL, Prod.mk.eta]
    exact ht.symm
theorem jE7
    (hsrc : ∀ t ∈ tsupport η,
      (G.jN.cylinder b).tol9 (lift (p.curve t)) = p.curve t) (t : ℝ) :
    bhw p b lift η 0 t = p.curve t := by
  by_cases hs : t ∈ tsupport η
  · rw [fh6 p b lift η (hsrc t hs)]
    simp only [cA3, zero_smul, TopologicalSpace.Opens.cIL,
      Prod.mk.eta, hsrc t hs]
  · exact eQH p b lift η hs 0
theorem jE8
    (lB : ∀ t ∈ tsupport η, (lift (p.curve t)).1.val =
      G.e9.rW (p.curve t)) {t : ℝ} (ht : t ∈ Icc τ₁ τ₂) (v : ℝ) :
    G.e9.rW (bhw p b lift η v t) = T - t := by
  by_cases hs : t ∈ tsupport η
  · simp only [bhw, if_pos hs, cA3,
      (G.jN.cylinder b).asE, lB t hs, p.ay6 t ht]
  · rw [eQH p b lift η hs,
      p.ay6 t ht]
theorem vzO {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qg (gI n) (gI n) ∞ lift U)
    (hη : Qt ℝ ∞ η) {t v : ℝ} (ht : t ∈ Ioo τ₁ τ₂) (hsrc : p.curve t ∈ U)
    (hshift : (lift (p.curve t)).2.val + v • η t ∈ G.jN.wA b) :
    Qj (𝓘(ℝ, ℝ)) (gI n) 1 (cA3 p b lift η v) t := by
  have hp := (p.a2Y t ht).contMDiffAt (isOpen_Ioo.mem_nhds ht)
  have hL := (((hlift _ hsrc).contMDiffAt (hU.mem_nhds hsrc)).of_le (by simp)).comp t hp
  have kXv : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hη1 : Qj (𝓘(ℝ, ℝ)) (𝓡 n) 1 (fun s => v • η s) t :=
    ((contDiff_const (c := v)).smul kXv).contMDiff.contMDiffAt
  have hS := ((((G.jN.wA b).dCp _ hshift).contMDiffAt
    ((G.jN.wA b).d84.mem_nhds hshift)).of_le
      (by simp)).comp t (hL.snd.prodMk hη1)
  exact ((G.jN.cylinder b).smooth.of_le (by simp)).contMDiffAt.comp t
    (hL.fst.prodMk hS)
theorem luE {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qg (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : Qt ℝ ∞ η) (hsrc : ∀ t ∈ tsupport η, p.curve t ∈ U) {v : ℝ}
    (hshift : ∀ t ∈ tsupport η,
      (lift (p.curve t)).2.val + v • η t ∈ G.jN.wA b) :
    Qg (𝓘(ℝ, ℝ)) (gI n) 1
      (bhw p b lift η v) (Ioo τ₁ τ₂) := by
  intro t ht
  by_cases hs : t ∈ tsupport η
  · have hp := (p.a2Y t ht).contMDiffAt (isOpen_Ioo.mem_nhds ht)
    have heq : bhw p b lift η v =ᶠ[𝓝 t]
        cA3 p b lift η v := by
      filter_upwards [hp.continuousAt.preimage_mem_nhds (hU.mem_nhds (hsrc t hs))]
        with s hsp
      exact fh6 p b lift η (hright _ hsp) v
    exact ((vzO p b lift η hU hlift hη ht (hsrc t hs)
      (hshift t hs)).congr_of_eventuallyEq heq).contMDiffWithinAt
  · have heq : bhw p b lift η v =ᶠ[𝓝 t] p.curve := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hs] with s hsp
      exact eQH p b lift η hsp v
    exact (p.a2Y t ht).congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) heq.eq_of_nhds
theorem oYx {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qg (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : Qt ℝ ∞ η) (hsupport : tsupport η ⊆ Ioo τ₁ τ₂)
    (hsrc : ∀ t ∈ tsupport η, p.curve t ∈ U) {v : ℝ}
    (hshift : ∀ t ∈ tsupport η,
      (lift (p.curve t)).2.val + v • η t ∈ G.jN.wA b) :
    Qf (bhw p b lift η v) (Icc τ₁ τ₂) := by
  intro t ht
  by_cases hs : t ∈ tsupport η
  · exact (((luE p b lift η hU hlift hright hη
      hsrc hshift) t (hsupport hs)).contMDiffAt
        (isOpen_Ioo.mem_nhds (hsupport hs))).continuousAt.continuousWithinAt
  · have heq : bhw p b lift η v =ᶠ[𝓝 t] p.curve := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hs] with s hsp
      exact eQH p b lift η hsp v
    exact (p.bqM t ht).congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) heq.eq_of_nhds
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem wAO
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (a b c d : Qb (𝓡 n) x) :
    let D := F.connection t
    let e := (F.metric t).orthonormalBasis x
    let P : ℝ → r6 n M 3 := fun s y z =>
      akR (F.connection s) y (z 0) (z 1) (z 2)
    F.aIL (fun s => (F.connection s).j7 (P s)) t x ![a, b, c, d] -
      D.j7 (F.aIL P t) x ![a, b, c, d] =
      2 * (∑ i, ∑ j, D.jW x a (e i) b (e j) *
        D.j7 (P t) x ![e i, e j, c, d]) +
      2 * (∑ i, ∑ j, D.jW x a (e i) c (e j) *
        D.j7 (P t) x ![e i, b, e j, d]) +
      2 * (∑ i, ∑ j, D.jW x a (e i) d (e j) *
        D.j7 (P t) x ![e i, b, c, e j]) := by
  let P : ℝ → r6 n M 3 := fun s y z =>
    akR (F.connection s) y (z 0) (z 1) (z 2)
  let W : ℝ → r6 n M 3 := fun s y z =>
    deriv (fun r => P r y z) s
  apply F.wAQ (W := W) hC ht
  · exact fun s => dDD (F.connection s)
      (hC.acO n M (F.metric s) (F.connection s))
  · exact fun _ _ hX => jLN hC F ht hX
  · intro y z
    exact (gD6 hC F ht y (z 0) (z 1) (z 2)).differentiableAt.hasDerivAt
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
lemma wAh
    (D : aO g) (hD : D.adt) (τ : ℝ) (x : M)
    (W : Fin (Module.finrank ℝ (Qb (𝓡 n) x)) → ℝ) :
    let b := g.orthonormalBasis x
    let R := fun a c d e => D.jW x (b a) (b c) (b d) (b e)
    let Ric := fun a c => D.e4 x (b a) (b c)
    let dP := fun e a c d => D.j7
      (fun y z => akR D y (z 0) (z 1) (z 2)) x ![b e, b a, b c, b d]
    let k := (2 * τ)⁻¹
    let V := fun e a c =>
      ((Ric e a + k * (if e = a then 1 else 0)) * W c -
        W a * (Ric e c + k * (if e = c then 1 else 0))) / 2
    2 * (∑ e, ∑ a, ∑ c, ∑ d, Ric e a * (dP e a c d + dP e a d c) * W c * W d) -
      4 * (∑ e, ∑ a, ∑ c, ∑ d, dP e a c d * V e a c * W d) +
      4 * k * (∑ a, ∑ c, aLs D τ x (b a) (b c) * W a * W c) -
      2 * k ^ 2 * (∑ a, ∑ c, Ric a c * W a * W c) +
      2 * (∑ e, ∑ a, ∑ c, ∑ d, ∑ f, R a c d f * Ric e a * W c * Ric e d * W f) -
      2 * (∑ e, ∑ a, ∑ c, ∑ d, ∑ f, R a c d f * V e a c * V e d f) = 0 := by
  let b := g.orthonormalBasis x
  let R := fun a c d e => D.jW x (b a) (b c) (b d) (b e)
  let Ric := fun a c => D.e4 x (b a) (b c)
  have fO (a c d e) : R a c d e = -R c a d e := by
    dsimp [R]
    rw [(hD.2.2.2.1 x (b a) (b c) (b d) (b e)).2.1,
      (hD.2.2.2.1 x (b d) (b e) (b a) (b c)).1,
      (hD.2.2.2.1 x (b d) (b e) (b c) (b a)).2.1]
  have hlast (a c d e) : R a c d e = -R a c e d :=
    (hD.2.2.2.1 x (b a) (b c) (b d) (b e)).1
  have m5 (c e) : (∑ a, R a c a e) = Ric c e := by
    change (∑ a, R a c a e) = ∑ a, R c a e a
    apply Finset.sum_congr rfl
    intro a _
    rw [fO a c a e, hlast c a a e, neg_neg]
  apply wAi R _ Ric
    (fun a c => aLs D τ x (b a) (b c)) W ((2 * τ)⁻¹)
    fO hlast m5
    (fun a c => (hD.2.2.2.1 x (b a) (b c) (b a) (b c)).2.2.2)
    (fun e a c d => pmm D hD x
      (b e) (b a) (b c) (b d))
  intro c e
  have h := jMR D hD τ x (b c) (b e)
  dsimp only at h
  dsimp only [R, Ric]
  rw [div_eq_mul_inv] at h
  linarith only [h]
lemma wAj
    (D : aO g) (hD : D.adt) (k : ℝ) (x : M)
    (U : Fin (Module.finrank ℝ (Qb (𝓡 n) x)) →
      Fin (Module.finrank ℝ (Qb (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (Qb (𝓡 n) x)) → ℝ) :
    let b := g.orthonormalBasis x
    let Ric := fun a c => D.e4 x (b a) (b c)
    let P := fun a c d => akR D x (b a) (b c) (b d)
    let dR := fun e a c d f => D.j7 D.wX
      x ![b e, b a, b c, b d, b f]
    let V := fun e a c =>
      ((Ric e a + k * (if e = a then 1 else 0)) * W c -
        W a * (Ric e c + k * (if e = c then 1 else 0))) / 2;
    -(4 * (∑ a, ∑ c, ∑ d, ∑ e, ∑ f, Ric e f * dR e a c d f * U a c * W d)) +
      4 * k * (∑ a, ∑ c, ∑ d, P a c d * U a c * W d) -
      4 * (∑ e, ∑ a, ∑ c, ∑ d, ∑ f, dR e a c d f * V e a c * U d f) = 0 := by
  let b := g.orthonormalBasis x
  apply wAk
  · intro e a c d f
    exact D.dMu hD x
      (b e) (b a) (b c) (b d) (b f)
  · intro e a c d f
    exact D.em6 hD x
      (b e) (b a) (b c) (b d) (b f)
  · intro e a c d f
    exact D.eHH hD x
      (b e) (b a) (b c) (b d) (b f)
  · intro c d f
    exact lJw D hD x (b c) (b d) (b f)
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
lemma wAz
    (hC : ai0.{u}) (F : bY n M J)
    (T₀ : ℝ) {t : ℝ} (ht : t ∈ interior J) (hτ : t - T₀ ≠ 0)
    (x : M) (u v : Qb (𝓡 n) x) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    F.aIL (fun s y z => (F.connection s).v9 y z / (2 * (s - T₀)))
        t x ![u, v] =
      2 * (∑ i, ∑ j, D.jW x u (b i) v (b j) *
        (D.e4 x (b i) (b j) / (2 * (t - T₀)))) -
      D.e4 x u v / (2 * (t - T₀) ^ 2) := by
  let D := F.connection t
  have hD := hC.acO n M (F.metric t) D
  have hf := (((hasDerivAt_id t).sub_const T₀).const_mul 2).inv
    (mul_ne_zero (by norm_num) hτ)
  have hd := (hC.e4_evolution n M J F t (interior_subset ht) x u v).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  have heq : (fun s y z => (F.connection s).v9 y z / (2 * (s - T₀))) =
      (fun s y z => (2 * (s - T₀))⁻¹ * (F.connection s).v9 y z) := by
    funext s y z
    rw [div_eq_mul_inv, mul_comm]
  dsimp only
  rw [heq]
  have h := F.wAJ (T := fun s => (F.connection s).v9)
    hf hD.2.1 (hD.2.2.1 _ _ hD.2.1)
    x ![u, v] hd.differentiableAt
  simp only [Pi.inv_apply, id_eq, mul_one] at h
  rw [h, F.lhL hC ht]
  simp only [aO.v9, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← mul_div_assoc, ← Finset.sum_div]
  field_simp [hτ]
  ring
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
open Matrix Filter
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma pma
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T)
    (E : Fin k → (y : M) → Qb (𝓡 n) y) (x : M)
    (hE : ∀ i, Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (E i)) x)
    (fO : ∀ i a, D.connection (E i) x a = 0)
    (a : Qb (𝓡 n) x) :
    D.j7 T x (Fin.cons a (fun i => E i x)) =
      mvfderiv (𝓡 n) (fun y => T y (fun i => E i y)) x a := by
  obtain ⟨B, hB⟩ := hT.1 x
  rw [D.ceT hT E x
    (fun i => (hE i).mdifferentiableAt (by simp)) a]
  simp only [fO, hB, B.map_update_zero, Finset.sum_const_zero, sub_zero]
theorem wyY [T2Space M]
    {I J : Type} [Fintype I]
    (D : aO g) (k : I → I → ℕ)
    (T : (i j : I) → r6 n M (k i j))
    (hT : ∀ i j, vX (T i j))
    (s : (i j : I) → Fin (k i j) → J)
    (x : M) (v : J → Qb (𝓡 n) x)
    (hpos : ∀ᶠ y in 𝓝 x, ∀ e : J → Qb (𝓡 n) y,
      Matrix.PosSemidef (fun i j => T i j y (fun l => e (s i j l))))
    (z : I → ℝ)
    (aag : z ⬝ᵥ ((fun i j => T i j x (fun l => v (s i j l))) *ᵥ z) = 0)
    (V : I → Qb (𝓡 n) x) :
    0 ≤ (∑ i, ∑ j, z i * D.agS (T i j) x
        (fun l => v (s i j l)) * z j) +
      4 * (∑ i, ∑ j, z i * D.j7 (T i j) x
          (Fin.cons (V j) (fun l => v (s i j l)))) +
      2 * (∑ i, ∑ j,
        T i j x (fun l => v (s i j l)) * g.inner x (V i) (V j)) := by
  classical
  choose r Y hr hrU hY oC aum fO kJ using
    fun j => D.kV2 x (v j)
  let E := fun j => aO.aVB x (Y j)
  let A : M → Matrix I I ℝ := fun y i j => T i j y (fun l => E (s i j l) y)
  have hE (j : J) (y : M) (hy : y ∈ (extChartAt (𝓡 n) x).source) :
      Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (E j)) y :=
    aO.dlC x (hY j).contDiffAt hy
  have hA (i j : I) : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => A y i j) (extChartAt (𝓡 n) x).source :=
    (hT i j).2 _ (isOpen_extChartAt_source x) _
      (fun l y hy => (hE (s i j l) y hy).contMDiffWithinAt)
  have mo : ∀ᶠ y in 𝓝 x, (A y).PosSemidef := by
    filter_upwards [hpos] with y hy
    exact hy (fun j => E j y)
  have hvalue (i j : I) : A x i j = T i j x (fun l => v (s i j l)) := by
    simp only [A, E, oC]
  have wzJ : z ⬝ᵥ (A x *ᵥ z) = 0 := by
    simpa only [dotProduct, mulVec, hvalue] using aag
  have ab7 (i j : I) : D.laplacian (fun y => A y i j) x =
      D.agS (T i j) x (fun l => v (s i j l)) := by
    have h := D.kVQ (hT i j)
      (fun l => E (s i j l)) x
      (fun l => hE (s i j l) x (mem_extChartAt_source x))
      (fun l => fO (s i j l)) (fun l => kJ (s i j l))
    simpa only [E, oC] using h.symm
  have hder (i j : I) (a : Qb (𝓡 n) x) :
      mvfderiv (𝓡 n) (fun y => A y i j) x a =
        D.j7 (T i j) x
          (Fin.cons a (fun l => v (s i j l))) := by
    have h := pma D (hT i j)
      (fun l => E (s i j l)) x
      (fun l => hE (s i j l) x (mem_extChartAt_source x))
      (fun l => fO (s i j l)) a
    simpa only [E, oC] using h.symm
  have h := wzK D
    (isOpen_extChartAt_source x) hA (mem_extChartAt_source x) mo z wzJ V
  have hright (i j : I) :
      g.inner x (V i) (D.gradient (fun y => A y i j) x) =
        D.j7 (T i j) x
          (Fin.cons (V i) (fun l => v (s i j l))) := by
    rw [g.symm, D.aha, hder]
  simp only [ab7, D.aha, hder, hright, hvalue,
    Finset.sum_add_distrib] at h
  have hsym (i j : I) (a : Qb (𝓡 n) x) :
      D.j7 (T i j) x
          (Fin.cons a (fun l => v (s i j l))) =
        D.j7 (T j i) x
          (Fin.cons a (fun l => v (s j i l))) := by
    rw [← hder, ← hder]
    have heq : (fun y => A y i j) =ᶠ[𝓝 x] (fun y => A y j i) := by
      filter_upwards [mo] with y hy
      simpa only [star_trivial] using hy.1.apply j i
    rw [Poincare.aMc heq]
  have hswap : (∑ i, ∑ j, z j * D.j7 (T i j) x
      (Fin.cons (V i) (fun l => v (s i j l)))) =
      ∑ i, ∑ j, z i * D.j7 (T i j) x
        (Fin.cons (V j) (fun l => v (s i j l))) := by
    rw [Finset.sum_comm]
    simp_rw [hsym]
  rw [hswap] at h
  linarith only [h]
end Poincare.bY.ad8
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY
theorem piX
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {J : Set ℝ} (aeN : ℕ → bY n M J)
    (g : ℝ → RiemannianMetric n M) (D : ∀ t, aO (g t))
    (hJ : UniqueDiffOn ℝ J) (hg : RiemannianMetric.ahF g J)
    (oD : ∀ t ∈ J, ∀ x : M, ∀ r : ℕ, r ≤ 2 → ∀ a c : Fin n,
      Tendsto (fun k => iteratedFDeriv ℝ r
        (fun y => ((aeN k).metric t).c7
          (extChartAt (𝓡 n) x).symm y
          (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ c)) (extChartAt (𝓡 n) x x)) atTop
        (𝓝 (iteratedFDeriv ℝ r
          (fun y => (g t).c7 (extChartAt (𝓡 n) x).symm y
            (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ c)) (extChartAt (𝓡 n) x x))))
    (htime : ∀ t ∈ J, ∀ (x : M) (u v : Qb (𝓡 n) x),
      Tendsto (fun k => derivWithin (fun s => ((aeN k).metric s).inner x u v) J t)
        atTop (𝓝 (derivWithin (fun s => (g s).inner x u v) J t))) :
    ∀ t ∈ J, ∀ (x : M) (u v : Qb (𝓡 n) x),
      Qp (fun s => (g s).inner x u v) (-2 * (D t).e4 x u v) J t := by
  intro t ht x u v
  have m5 := aO.jBf
    (fun k => (aeN k).connection t) (D t) x u v (oD t ht x)
  have heq (k : ℕ) : derivWithin (fun s => ((aeN k).metric s).inner x u v) J t =
      -2 * ((aeN k).connection t).e4 x u v :=
    ((aeN k).equation t ht x u v).derivWithin (hJ t ht)
  have abE : derivWithin (fun s => (g s).inner x u v) J t =
      -2 * (D t).e4 x u v := by
    apply tendsto_nhds_unique (htime t ht x u v)
    simpa only [heq] using m5.const_mul (-2)
  rw [← abE]
  exact ((hg.dQ6 ht x u v).differentiableWithinAt
    (by simp)).hasDerivWithinAt
end PoincareMT.bY
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem wrQ
    (D : aO g) (hD : D.adt)
    (x : M) (v : Qb (𝓡 n) x)
    (aag : ∀ a b : Qb (𝓡 n) x, D.curvature x a b v = 0)
    (a b c : Qb (𝓡 n) x) :
    D.aMV x v a b c = 0 := by
  have hlast (u w z : Qb (𝓡 n) x) :
      D.jW x u w z v = 0 := by
    simp only [jW, aag, map_zero, zero_apply]
  have fO (u w z : Qb (𝓡 n) x) :
      D.jW x v u w z = 0 := by
    rw [(hD.2.2.2.1 x v u w z).2.1,
      (hD.2.2.2.1 x w z v u).1, hlast, neg_zero]
  have m5 (u : Qb (𝓡 n) x) : D.e4 x v u = 0 := by
    simp only [e4, fO, Finset.sum_const_zero]
  simp only [aMV, aua, fO, m5, zero_mul,
    Finset.sum_const_zero, sub_zero, mul_zero, add_zero]
end PoincareMT.aO
namespace PoincareMT.bY
theorem wrx
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (x : M) (v w : Qb (𝓡 n) x)
    (aag : ∀ a b : Qb (𝓡 n) x, (F.connection 0).curvature x a b v = 0) :
    (F.connection 0).agS (F.connection 0).wX
      x ![v, w, v, w] ≤ 0 := by
  have hD := hC.acO n M (F.metric 0) (F.connection 0)
  have hzero : (F.connection 0).jW x v w v w = 0 := by
    rw [(hD.2.2.2.1 x v w v w).1]
    simp only [aO.jW, aag, map_zero, zero_apply, neg_zero]
  have h := F.pi8 hC yZ x v w hzero
  simpa only [(F.connection 0).wrQ
    hD x v aag w v w, add_zero] using h
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M] [T3Space M] [PreconnectedSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem woL
    (F : bY n M J) {γ η : ℝ → M} {I : Set ℝ}
    (hI : IsOpen I) (hγ : Qg 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I)
    (hη : Qg 𝓘(ℝ, ℝ) (𝓡 n) ∞ η I)
    {t : ℝ} (an1 : -t ∈ interior J) (ht : t ∈ I)
    {u : ℝ → ℝ} {d r : ℝ}
    (hu : u t = ((F.metric (-t)).edist (γ t) (η t)).toReal)
    (j4 : ∀ s, ((F.metric (-s)).edist (γ t) (η t)).toReal ≤ u s)
    (hd : Qi u d t)
    (hr : d + (F.metric (-t)).cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) +
      (F.metric (-t)).cV (η t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η t 1) < r) :
    ∀ᶠ s in 𝓝[>] t,
      slope (fun s => ((F.metric (-s)).edist (γ s) (η s)).toReal) t s < r := by
  let a := (F.metric (-t)).cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
  let b := (F.metric (-t)).cV (η t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η t 1)
  let ε := (r - (d + a + b)) / 4
  have hε : 0 < ε := by dsimp [ε, a, b]; linarith
  obtain ⟨δγ, hδγ, woM⟩ := F.piq hI hγ an1 ht hε
  obtain ⟨δη, hδη, woO⟩ := F.piq hI hη an1 ht hε
  have hslope : ∀ᶠ s in 𝓝[>] t, slope u t s < d + ε := by
    have hle : 𝓝[>] t ≤ 𝓝[≠] t := nhdsWithin_mono t (fun s hs => by
      simpa only [mem_compl_iff, mem_singleton_iff] using ne_of_gt hs)
    exact (hd.tendsto_slope.mono_left hle).eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hslope, Ioo_mem_nhdsGT (show t < t + δγ by linarith),
    Ioo_mem_nhdsGT (show t < t + δη by linarith)] with s hsu hsγ hsη
  have hs : 0 < s - t := sub_pos.mpr hsγ.1
  have c7q := woM s ⟨hsγ.1.le, hsγ.2.le⟩
  have eKo := woO s ⟨hsη.1.le, hsη.2.le⟩
  have htri : ((F.metric (-s)).edist (γ s) (η s)).toReal ≤
      ((F.metric (-s)).edist (γ t) (γ s)).toReal + u s +
        ((F.metric (-s)).edist (η t) (η s)).toReal := by
    let := (F.metric (-s)).toMetricSpace
    change dist (γ s) (η s) ≤ dist (γ t) (γ s) + u s + dist (η t) (η s)
    have h₁ := dist_triangle (γ s) (γ t) (η s)
    have h₂ := dist_triangle (γ t) (η t) (η s)
    have h₃ := j4 s
    change dist (γ t) (η t) ≤ u s at h₃
    rw [dist_comm (γ s) (γ t)] at h₁
    linarith
  rw [slope_def_field, ← hu]
  apply (div_lt_iff₀ hs).mpr
  rw [slope_def_field] at hsu
  have fIf := (div_lt_iff₀ hs).mp hsu
  change _ ≤ (a + ε) * (s - t) at c7q
  change _ ≤ (b + ε) * (s - t) at eKo
  have o8 : d + a + b + 3 * ε < r := by dsimp [ε]; linarith
  have dMB := mul_lt_mul_of_pos_right o8 hs
  nlinarith
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bY
theorem gHA
    {n : ℕ} {ι : Type*} [Nonempty ι] {P : ι → Type*} {N : Type*}
    [∀ i, Qc (P i)] [Qc N]
    [∀ i, Qd (Qa ℝ (Fin n)) (P i)]
    [Qd (Qa ℝ (Fin n)) N]
    [∀ i, Qe (𝓡 n) ∞ (P i)] [Qe (𝓡 n) ∞ N]
    {J : Set ℝ} (F : ∀ i, bY n (P i) J)
    (gN : ℝ → RiemannianMetric n N)
    (hgN : RiemannianMetric.ahF gN J)
    (t₀ : ℝ) (D₀ : aO (gN t₀))
    (q : ∀ i, P i → N)
    (hq : ∀ i, Jb (𝓡 n) (𝓡 n) ∞ (q i))
    (hcover : ∀ y, ∃ i x, q i x = y)
    (hpres : ∀ t ∈ J, ∀ i (x : P i) (a b : Qb (𝓡 n) x),
      ((F i).metric t).inner x a b = (gN t).inner (q i x)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x b)) :
    ∃ FN : bY n N J, FN.metric = gN := by
  classical
  let i₀ : ι := Classical.choice inferInstance
  let D : ∀ t, aO (gN t) := fun t => D₀.dkL (gN t)
  refine ⟨{
    metric := gN
    connection := D
    interval := (F i₀).interval
    nontrivial := (F i₀).nontrivial
    smooth := hgN
    equation := ?_ }, rfl⟩
  intro t ht y u v
  obtain ⟨i, x, rfl⟩ := hcover y
  let A := (hq i x).mfderivToContinuousLinearEquiv (by simp)
  obtain ⟨a, ha⟩ := A.surjective u
  obtain ⟨b, hb⟩ := A.surjective v
  have ha' : mfderiv (𝓡 n) (𝓡 n) (q i) x a = u := ha
  have hb' : mfderiv (𝓡 n) (𝓡 n) (q i) x b = v := hb
  have asq := ((F i).connection t).bgB (D t)
    isOpen_univ (hq i).contMDiff.contMDiffOn
    (fun z _ a b => hpres t ht i z a b) (mem_univ x) a b
  have hderiv := (F i).equation t ht x a b
  rw [asq, ha', hb'] at hderiv
  apply hderiv.congr_of_mem ?_ ht
  intro s hs
  simpa only [ha', hb'] using (hpres s hs i x a b).symm
end PoincareMT.bY
end
section
open scoped Manifold ContDiff Bundle Topology
open Filter
namespace PoincareMT.bY
theorem zpl
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {J : Set ℝ} (aeN : ℕ → bY n M J)
    (g : ℝ → RiemannianMetric n M) (D : ∀ t, aO (g t))
    (hJ : IsOpen J) (hg : RiemannianMetric.ahF g J)
    (oD : ∀ t ∈ J, ∀ x : M, ∀ r : ℕ, r ≤ 2 → ∀ a c : Fin n,
      Tendsto (fun k => iteratedFDeriv ℝ r
        (fun y => ((aeN k).metric t).c7
          (extChartAt (𝓡 n) x).symm y
          (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ c)) (extChartAt (𝓡 n) x x)) atTop
        (𝓝 (iteratedFDeriv ℝ r
          (fun y => (g t).c7 (extChartAt (𝓡 n) x).symm y
            (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ c)) (extChartAt (𝓡 n) x x))))
    (htime : ∀ t ∈ J, ∀ (x : M) (u v : Qb (𝓡 n) x),
      Tendsto (fun k => deriv (fun s => ((aeN k).metric s).inner x u v) t) atTop
        (𝓝 (deriv (fun s => (g s).inner x u v) t))) :
    ∀ t ∈ J, ∀ (x : M) (u v : Qb (𝓡 n) x),
      Qp (fun s => (g s).inner x u v) (-2 * (D t).e4 x u v) J t := by
  intro t ht x u v
  have m5 := aO.jBf
    (fun k => (aeN k).connection t) (D t) x u v (oD t ht x)
  have heq (k : ℕ) : deriv (fun s => ((aeN k).metric s).inner x u v) t =
      -2 * ((aeN k).connection t).e4 x u v :=
    (((aeN k).equation t ht x u v).hasDerivAt (hJ.mem_nhds ht)).deriv
  have abE : deriv (fun s => (g s).inner x u v) t = -2 * (D t).e4 x u v := by
    apply tendsto_nhds_unique (htime t ht x u v)
    simpa only [heq] using m5.const_mul (-2)
  rw [← abE]
  exact (hg.jn6 hJ ht x u v).hasDerivWithinAt
end PoincareMT.bY
end
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem vPy
    {J : Set ℝ} (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J)
    {U : Set M} (hU : IsOpen U)
    (X Y Z : (x : M) → Qb (𝓡 n) x)
    (hX : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let D := F.connection t
    let B := fun (A C : (y : M) → Qb (𝓡 n) y) (y : M) =>
      deriv (fun s => (F.connection s).connection C y (A y)) t
    let d9u := fun
        (A C E : (y : M) → Qb (𝓡 n) y) (y : M) =>
      D.connection (B C E) y (A y) -
        B (fun z => D.connection C z (A z)) E y -
        B C (fun z => D.connection E z (A z)) y
    Qi
      (fun s => (F.connection s).curvature x (X x) (Y x) (Z x))
      (d9u X Y Z x - d9u Y X Z x) t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let D := F.connection t
  let B := fun (A C : (y : M) → Qb (𝓡 n) y) (y : M) =>
    deriv (fun s => (F.connection s).connection C y (A y)) t
  let d9u := fun
      (A C E : (y : M) → Qb (𝓡 n) y) (y : M) =>
    D.connection (B C E) y (A y) -
      B (fun z => D.connection C z (A z)) E y -
      B C (fun z => D.connection E z (A z)) y
  have hYZ := contMDiffOn_connection_family_apply F.smooth F.connection hU Z Y hZ hY
  have hXZ := contMDiffOn_connection_family_apply F.smooth F.connection hU Z X hZ hX
  have fO := ly4 F ht hU X
    (fun s y => (F.connection s).connection Z y (Y y)) hX hYZ hx
  have kJ := ly4 F ht hU Y
    (fun s y => (F.connection s).connection Z y (X y)) hY hXZ hx
  change Qi
    (fun s => (F.connection s).connection
      (fun y => (F.connection s).connection Z y (Y y)) x (X x))
    (B X (fun y => D.connection Z y (Y y)) x + D.connection (B Y Z) x (X x)) t
    at fO
  change Qi
    (fun s => (F.connection s).connection
      (fun y => (F.connection s).connection Z y (X y)) x (Y x))
    (B Y (fun y => D.connection Z y (X y)) x + D.connection (B X Z) x (Y x)) t
    at kJ
  let Axy := fun y => D.connection Y y (X y)
  let Ayx := fun y => D.connection X y (Y y)
  have h3k := D.baN hU X Y hX hY
  have vP5 := D.baN hU Y X hY hX
  have ly5 := (c1C (F.metric 0) hU
    (fun s y => (F.connection s).connection Z y (Axy y))
    (contMDiffOn_connection_family_apply F.smooth F.connection hU Z Axy hZ h3k) ht).1 x hx
  have ly6 := (c1C (F.metric 0) hU
    (fun s y => (F.connection s).connection Z y (Ayx y))
    (contMDiffOn_connection_family_apply F.smooth F.connection hU Z Ayx hZ vP5) ht).1 x hx
  have htors := (D.connection.torsion_eq_zero_iff.mp D.aTg)
    ((hX.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    ((hY.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
  have hbr : Qi
      (fun s => (F.connection s).connection Z x (VectorField.mlieBracket (𝓡 n) X Y x))
      (B Axy Z x - B Ayx Z x) t := by
    apply (ly5.sub ly6).congr_of_eventuallyEq
    filter_upwards [] with s
    rw [← htors, map_sub]
    rfl
  have hd := (fO.sub kJ).sub hbr
  apply (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s =>
    bSd (F.connection s) hU X Y Z hX hY hZ hx))).congr_deriv
  dsimp only [d9u, Axy, Ayx]
  module
theorem vP6
    {J : Set ℝ} (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) {U : Set M} (hU : IsOpen U) (k : ℕ)
    (P : (y : M) → Qb (𝓡 n) y)
    (X : Fin (k + 3) → (y : M) → Qb (𝓡 n) y)
    (hP : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% P) U)
    (hX : ∀ j, Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (X j)) U)
    {x : M} (hx : x ∈ U) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let N := fun s (A C : (y : M) → Qb (𝓡 n) y) y =>
      (F.connection s).connection C y (A y)
    let K := fun s => arL (F.connection s) k
    let bAJ := fun Z y => deriv (fun s => K s Z y) t
    let B := fun A C y => deriv (fun s => N s A C y) t
    Qi
      (fun s => arL (F.connection s) (k + 1)
        (Fin.cons P X) x)
      (N t P (bAJ X) x - (∑ j, bAJ (Function.update X j (N t P (X j))) x) +
        B P (K t X) x - ∑ j, K t (Function.update X j (B P (X j))) x) t := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let N := fun s (A C : (y : M) → Qb (𝓡 n) y) y =>
    (F.connection s).connection C y (A y)
  let K := fun s => arL (F.connection s) k
  let bAJ := fun Z y => deriv (fun s => K s Z y) t
  let B := fun A C y => deriv (fun s => N s A C y) t
  let S := fun A : (y : M) → Qb (𝓡 n) y =>
    Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U
  let SF := fun A : ℝ → (y : M) → Qb (𝓡 n) y =>
    Qg (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n)) p.2
        (A p.1 p.2)) (J ×ˢ U)
  have nT (A : (y : M) → Qb (𝓡 n) y) (hA : S A) :
      SF (fun _ => A) := hA.comp contMDiffOn_snd (fun _ hp => hp.2)
  have hNK (j : Fin (k + 3)) : SF (fun s => N s P (X j)) :=
    contMDiffOn_connection_family_apply F.smooth F.connection hU (X j) P (hX j) hP
  have hB (j : Fin (k + 3)) : S (B P (X j)) :=
    (c1C (F.metric 0) hU
      (fun s => N s P (X j)) (hNK j) ht).2
  have hK : SF (fun s => K s X) :=
    fQ1
      F.smooth F.connection hU k (fun j _ => X j) (fun j => nT _ (hX j))
  have o9 := ly4 F ht hU P
    (fun s => K s X) hP hK hx
  change Qi (fun s => N s P (K s X) x)
    (B P (K t X) x + N t P (bAJ X) x) t at o9
  have hup (Z : Fin (k + 3) → (y : M) → Qb (𝓡 n) y)
      (hZ : ∀ j, S (Z j)) (i : Fin (k + 3))
      (A : (y : M) → Qb (𝓡 n) y) (hA : S A) :
      ∀ j, S (Function.update Z i A j) := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using hA
    · simpa only [Function.update_of_ne hji] using hZ j
  obtain ⟨L, hL⟩ :=
    cR1 (F.connection t) k x
  have hzero (Z : Fin (k + 3) → (y : M) → Qb (𝓡 n) y)
      (hZ : ∀ j, S (Z j)) (i : Fin (k + 3)) :
      K t (Function.update Z i (fun y => 0)) x = 0 := by
    change arL (F.connection t) k
      (Function.update Z i (fun y => 0)) x = 0
    rw [← hL hU _ (hup Z hZ i _
      (contMDiffOn_zeroSection ℝ (TangentSpace (𝓡 n)))) hx]
    apply L.map_coord_zero i
    simp only [Function.update_self]
  have aFt (j : Fin (k + 3)) :
      Qi (fun s => K s (Function.update X j (N s P (X j))) x)
        (bAJ (Function.update X j (N t P (X j))) x +
          K t (Function.update X j (B P (X j))) x) t := by
    let Y := fun (i : Fin (k + 3)) s => Function.update X j (N s P (X j)) i
    have hY : ∀ i, SF (Y i) := by
      intro i
      by_cases hij : i = j
      · subst i
        simpa only [Y, Function.update_self] using hNK j
      · simpa only [Y, Function.update_of_ne hij] using nT _ (hX i)
    have hYt : ∀ i, S (Y i t) :=
      hup X hX j _ ((F.connection t).baN hU P (X j) hP (hX j))
    have hd := vP7
      F ht hU k Y hY hx
    have aFr (i : Fin (k + 3)) :
        (fun y => deriv (fun s => Y i s y) t) =
          Function.update (fun _ : Fin (k + 3) => fun y : M => (0 : Qb (𝓡 n) y))
            j (B P (X j)) i := by
      funext y
      by_cases hij : i = j
      · subst i
        simp only [Y, Function.update_self]
        rfl
      · simp only [Y, Function.update_of_ne hij, deriv_const]
    apply hd.congr_deriv
    change bAJ (Function.update X j (N t P (X j))) x +
      (∑ i, K t (Function.update (fun l => Y l t) i
        (fun y => deriv (fun s => Y i s y) t)) x) = _
    congr 1
    rw [Finset.sum_eq_single j]
    · rw [aFr, Function.update_self]
      change K t (Function.update (Function.update X j (N t P (X j))) j (B P (X j))) x = _
      rw [Function.update_idem]
    · intro i _ hij
      rw [aFr, Function.update_of_ne hij]
      exact hzero _ hYt i
    · simp
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => aFt j)
  have hd := o9.sub hsum
  apply (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => by
    simp only [arL, Fin.tail_cons, Fin.cons_zero,
      Fin.cons_succ]
    rfl))).congr_deriv
  simp only [Finset.sum_add_distrib]
  change (B P (K t X) x + N t P (bAJ X) x) -
    ((∑ j, bAJ (Function.update X j (N t P (X j))) x) +
      ∑ j, K t (Function.update X j (B P (X j))) x) = _
  abel
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1400000
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace PoincareMT.cfq
open amv
variable {iota : Type*} [Countable iota]
def b6o (lambda : iota → NNReal) (r : ℝ) (x : State iota) : ℝ :=
  r / max r ‖aea lambda x‖
def bsU (lambda : iota → NNReal) (r : ℝ) (x : State iota) : State iota :=
  b6o lambda r x • x
theorem gBS (lambda : iota → NNReal) {r : ℝ} (hr : 0 < r)
    (x : State iota) : 0 ≤ b6o lambda r x :=
  div_nonneg hr.le (hr.le.trans (le_max_left _ _))
theorem jIA (lambda : iota → NNReal) {r : ℝ} (hr : 0 < r)
    (x : State iota) : b6o lambda r x ≤ 1 := by
  exact (div_le_one (hr.trans_le (le_max_left _ _))).mpr (le_max_left _ _)
theorem ohO (lambda : iota → NNReal) {r : ℝ} (hr : 0 < r) :
    Qr (bsU lambda r) := by
  have hd : ∀ x : State iota, max r ‖aea lambda x‖ ≠ 0 :=
    fun x => (hr.trans_le (le_max_left _ _)).ne'
  exact (continuous_const.div
    (continuous_const.max (aea lambda).continuous.norm) hd).smul
      continuous_id
@[simp] theorem ohP (lambda : iota → NNReal) {r : ℝ}
    (hr : 0 < r) {x : State iota} (hx : ‖aea lambda x‖ ≤ r) :
    bsU lambda r x = x := by
  simp only [bsU, b6o, max_eq_left hx, div_self hr.ne', one_smul]
@[simp] theorem tIO (lambda : iota → NNReal) (r : ℝ) :
    bsU lambda r 0 = 0 := by simp [bsU]
theorem vXJ (lambda : iota → NNReal) {r : ℝ} (hr : 0 < r)
    (x : State iota) : ‖bsU lambda r x‖ ≤ ‖x‖ := by
  rw [bsU, norm_smul, Real.norm_eq_abs, abs_of_nonneg (gBS lambda hr x)]
  exact (mul_le_mul_of_nonneg_right (jIA lambda hr x) (norm_nonneg x)).trans_eq
    (one_mul _)
theorem grW (lambda : iota → NNReal) {r : ℝ} (hr : 0 < r)
    (x : State iota) :
    ‖aea lambda (bsU lambda r x)‖ ≤ r := by
  rw [bsU, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (gBS lambda hr x)]
  calc
    _ ≤ b6o lambda r x * max r ‖aea lambda x‖ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (gBS lambda hr x)
    _ = r := div_mul_cancel₀ _ (hr.trans_le (le_max_left _ _)).ne'
theorem kZz (lambda : iota → NNReal)
    {r : ℝ} (hr : 0 < r) (x : State iota) :
    ‖aea lambda (bsU lambda r x)‖ ≤
      ‖aea lambda x‖ := by
  rw [bsU, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (gBS lambda hr x)]
  exact (mul_le_mul_of_nonneg_right (jIA lambda hr x)
    (norm_nonneg _)).trans_eq (one_mul _)
private theorem vXK {r : ℝ} (hr : 0 < r) (t s : ℝ) :
    max r s * |r / max r t - r / max r s| ≤ |t - s| := by
  let a := max r t
  let b := max r s
  have ha : 0 < a := hr.trans_le (le_max_left _ _)
  have hb : 0 < b := hr.trans_le (le_max_left _ _)
  have hc : 0 ≤ r / a := div_nonneg hr.le ha.le
  have hc1 : r / a ≤ 1 := (div_le_one ha).mpr (le_max_left _ _)
  have hm : |b - a| ≤ |t - s| := by
    change |max r s - max r t| ≤ |t - s|
    calc
      _ ≤ max |r - r| |s - t| := abs_max_sub_max_le_max r s r t
      _ = |t - s| := by
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg (s - t)), abs_sub_comm]
  have heq : r / a - r / b = (r / a) * (b - a) / b := by
    field_simp [ha.ne', hb.ne']
    <;> ring
  change b * |r / a - r / b| ≤ _
  rw [heq, abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos hb]
  calc
    _ = (r / a) * |b - a| := by field_simp [hb.ne']
    _ ≤ |b - a| := (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)).trans_eq (one_mul _)
    _ ≤ |t - s| := hm
theorem o6Q (lambda : iota → NNReal) {r : ℝ}
    (hr : 0 < r) (x y : State iota) :
    max r ‖aea lambda y‖ *
        |b6o lambda r x - b6o lambda r y| ≤
      ‖aea lambda (x - y)‖ := by
  apply (vXK hr _ _).trans
  simpa only [map_sub] using abs_norm_sub_norm_le
    (aea lambda x) (aea lambda y)
private theorem o6R (lambda : iota → NNReal) (r : ℝ) (x y : State iota) :
    bsU lambda r x - bsU lambda r y =
      b6o lambda r x • (x - y) +
        (b6o lambda r x - b6o lambda r y) • y := by
  simp only [bsU, smul_sub, sub_smul]
  abel
theorem vXL (lambda : iota → NNReal) {r : ℝ} (hr : 0 < r)
    (x y : State iota) :
    ‖bsU lambda r x - bsU lambda r y‖ ≤
      ‖x - y‖ + |b6o lambda r x - b6o lambda r y| * ‖y‖ := by
  rw [o6R]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (gBS lambda hr x)]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (jIA lambda hr x)
      (norm_nonneg (x - y))).trans_eq (one_mul _)) le_rfl
theorem ohQ (lambda : iota → NNReal) {r : ℝ}
    (hr : 0 < r) (x y : State iota) :
    ‖aea lambda (bsU lambda r x - bsU lambda r y)‖ ≤
      2 * ‖aea lambda (x - y)‖ := by
  have hw : |b6o lambda r x - b6o lambda r y| *
      ‖aea lambda y‖ ≤ ‖aea lambda (x - y)‖ := by
    calc
      _ = ‖aea lambda y‖ *
          |b6o lambda r x - b6o lambda r y| := mul_comm _ _
      _ ≤ max r ‖aea lambda y‖ *
          |b6o lambda r x - b6o lambda r y| :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
      _ ≤ _ := o6Q lambda hr x y
  rw [o6R, map_add, map_smul, map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (gBS lambda hr x)]
  have hx := mul_le_mul_of_nonneg_right (jIA lambda hr x)
    (norm_nonneg (aea lambda (x - y)))
  nlinarith
theorem vXM (lambda : iota → NNReal) {r : ℝ}
    (hr : 0 < r) (x y : State iota) :
    max ‖aea lambda (bsU lambda r x)‖
        ‖aea lambda (bsU lambda r y)‖ *
      ‖bsU lambda r x - bsU lambda r y‖ ≤
        max ‖aea lambda x‖ ‖aea lambda y‖ * ‖x - y‖ +
          ‖aea lambda (x - y)‖ * ‖y‖ := by
  let m := max ‖aea lambda (bsU lambda r x)‖
    ‖aea lambda (bsU lambda r y)‖
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (le_max_left _ _)
  have hmr : m ≤ r := max_le (grW lambda hr x)
    (grW lambda hr y)
  have hmo : m ≤ max ‖aea lambda x‖ ‖aea lambda y‖ :=
    max_le_max (kZz lambda hr x)
      (kZz lambda hr y)
  have hm : m * |b6o lambda r x - b6o lambda r y| ≤
      ‖aea lambda (x - y)‖ :=
    (mul_le_mul_of_nonneg_right (hmr.trans (le_max_left _ _)) (abs_nonneg _)).trans
      (o6Q lambda hr x y)
  change m * _ ≤ _
  calc
    _ ≤ m * (‖x - y‖ + |b6o lambda r x - b6o lambda r y| * ‖y‖) :=
      mul_le_mul_of_nonneg_left (vXL lambda hr x y) hm0
    _ = m * ‖x - y‖ + (m * |b6o lambda r x - b6o lambda r y|) * ‖y‖ := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hmo (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
def cI4 (lambda : iota → NNReal) (r : ℝ) (C L : NNReal)
    (N : State iota → State iota) : Prop :=
  ∀ x y, ‖aea lambda x‖ ≤ r →
    ‖aea lambda y‖ ≤ r →
    ‖N x - N y‖ ≤ (C : ℝ) *
      (max ‖aea lambda x‖ ‖aea lambda y‖ * ‖x - y‖ +
        ‖aea lambda (x - y)‖ * ‖y‖) +
      (L : ℝ) * ‖aea lambda (x - y)‖
theorem cI4.vXN (lambda : iota → NNReal) {r : ℝ}
    (hr : 0 ≤ r) (A : State iota → State iota →L[ℝ] State iota)
    (b : State iota → State iota) {C L : NNReal}
    (hA : Jc C A (Metric.closedBall 0 r))
    (hb : Jc L b (Metric.closedBall 0 r)) (hA0 : A 0 = 0) :
    cI4 lambda r C L (fun x =>
      A (aea lambda x) x + b (aea lambda x)) := by
  intro x y hx hy
  have hxmem : aea lambda x ∈ Metric.closedBall 0 r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hymem : aea lambda y ∈ Metric.closedBall 0 r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  have hzero : (0 : State iota) ∈ Metric.closedBall 0 r := by
    simpa only [Metric.mem_closedBall, dist_self] using hr
  have aB6 : ‖A (aea lambda x)‖ ≤
      (C : ℝ) * ‖aea lambda x‖ := by
    have h := (lipschitzOnWith_iff_dist_le_mul.mp hA)
      (aea lambda x) hxmem 0 hzero
    simpa only [hA0, dist_zero_right] using h
  have vXO :
      ‖A (aea lambda x) - A (aea lambda y)‖ ≤
        (C : ℝ) * ‖aea lambda (x - y)‖ := by
    simpa only [dist_eq_norm, map_sub] using
      (lipschitzOnWith_iff_dist_le_mul.mp hA)
        (aea lambda x) hxmem (aea lambda y) hymem
  have jG :
      ‖b (aea lambda x) - b (aea lambda y)‖ ≤
        (L : ℝ) * ‖aea lambda (x - y)‖ := by
    simpa only [dist_eq_norm, map_sub] using
      (lipschitzOnWith_iff_dist_le_mul.mp hb)
        (aea lambda x) hxmem (aea lambda y) hymem
  have fO : ‖A (aea lambda x) (x - y)‖ ≤
      ((C : ℝ) * max ‖aea lambda x‖
        ‖aea lambda y‖) * ‖x - y‖ :=
    ((A (aea lambda x)).le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right
        (aB6.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) C.coe_nonneg))
        (norm_nonneg _))
  have kJ :
      ‖(A (aea lambda x) - A (aea lambda y)) y‖ ≤
        ((C : ℝ) * ‖aea lambda (x - y)‖) * ‖y‖ :=
    ((A (aea lambda x) -
      A (aea lambda y)).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right vXO (norm_nonneg y))
  calc
    _ = ‖A (aea lambda x) (x - y) +
        (A (aea lambda x) - A (aea lambda y)) y +
        (b (aea lambda x) - b (aea lambda y))‖ := by
      congr 1
      simp only [map_sub, ContinuousLinearMap.sub_apply]
      abel
    _ ≤ (‖A (aea lambda x) (x - y)‖ +
        ‖(A (aea lambda x) - A (aea lambda y)) y‖) +
        ‖b (aea lambda x) - b (aea lambda y)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (((C : ℝ) * max ‖aea lambda x‖
        ‖aea lambda y‖) * ‖x - y‖ +
        ((C : ℝ) * ‖aea lambda (x - y)‖) * ‖y‖) +
        (L : ℝ) * ‖aea lambda (x - y)‖ :=
      add_le_add (add_le_add fO kJ) jG
    _ = _ := by ring
theorem vXP (lambda : iota → NNReal)
    (A : State iota → State iota →L[ℝ] State iota) (b : State iota → State iota)
    (hA : Qv ℝ 1 A 0) (hb : Qv ℝ 1 b 0) (hA0 : A 0 = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ C L : NNReal,
      cI4 lambda r C L (fun x =>
        A (aea lambda x) x + b (aea lambda x)) := by
  obtain ⟨C, s, hs, hAs⟩ := hA.exists_lipschitzOnWith
  obtain ⟨L, t, ht, hbt⟩ := hb.exists_lipschitzOnWith
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hs ht)
  have hsubset : Metric.closedBall (0 : State iota) (epsilon / 2) ⊆ s ∩ t := by
    intro z hz
    apply hball
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp hz).trans_lt (by linarith)
  refine ⟨epsilon / 2, half_pos hepsilon, C, L, ?_⟩
  exact cI4.vXN lambda (half_pos hepsilon).le A b
    (hAs.mono (fun z hz => (hsubset hz).1))
    (hbt.mono (fun z hz => (hsubset hz).2)) hA0
theorem cI4.continuousOn {lambda : iota → NNReal} {r : ℝ}
    (hr : 0 < r) {C L : NNReal} {N : State iota → State iota}
    (hN : cI4 lambda r C L N) :
    Qf N {x | ‖aea lambda x‖ ≤ r} := by
  intro y hy
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let K : ℝ := C * (r + ‖y‖) + L + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨ε / K, div_pos hε hK, ?_⟩
  intro x hx hxy
  rw [dist_eq_norm] at hxy ⊢
  have hbase := grN lambda (x - y)
  have hmain : ‖N x - N y‖ ≤ K * ‖x - y‖ := by
    apply (hN x y hx hy).trans
    have hm := mul_le_mul_of_nonneg_right (max_le hx hy) (norm_nonneg (x - y))
    have hc := mul_le_mul_of_nonneg_right hbase (norm_nonneg y)
    have h := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hm hc) C.coe_nonneg)
      (mul_le_mul_of_nonneg_left hbase L.coe_nonneg)
    dsimp [K]
    nlinarith [norm_nonneg (x - y)]
  exact hmain.trans_lt ((mul_lt_mul_of_pos_left hxy hK).trans_eq (mul_div_cancel₀ ε hK.ne'))
theorem cI4.vXQ {lambda : iota → NNReal} {r : ℝ}
    (hr : 0 < r) {C L : NNReal} {N : State iota → State iota}
    (hN : cI4 lambda r C L N) (x y : State iota) :
    ‖N (bsU lambda r x) - N (bsU lambda r y)‖ ≤
      (3 * (C : ℝ)) *
        (max ‖aea lambda x‖ ‖aea lambda y‖ * ‖x - y‖ +
          ‖aea lambda (x - y)‖ * ‖y‖) +
        (2 * (L : ℝ)) * ‖aea lambda (x - y)‖ := by
  have hmain := hN (bsU lambda r x) (bsU lambda r y)
    (grW lambda hr x) (grW lambda hr y)
  have tW := vXM lambda hr x y
  have htrace := ohQ lambda hr x y
  have mD := mul_le_mul htrace (vXJ lambda hr y)
    (norm_nonneg _) (by positivity)
  have hc := mul_le_mul_of_nonneg_left (add_le_add tW mD) C.coe_nonneg
  have hl := mul_le_mul_of_nonneg_left htrace L.coe_nonneg
  have mo : 0 ≤ (C : ℝ) *
      (max ‖aea lambda x‖ ‖aea lambda y‖ * ‖x - y‖) :=
    mul_nonneg C.coe_nonneg (mul_nonneg ((norm_nonneg _).trans (le_max_left _ _))
      (norm_nonneg _))
  nlinarith
def dSL (lambda : iota → NNReal) {r : ℝ} (hr : 0 < r)
    (N : State iota → State iota) (C L : NNReal)
    (hN : cI4 lambda r C L N) : gBT lambda where
  toFun x := N (bsU lambda r x)
  continuous := (hN.continuousOn hr).comp_continuous (ohO lambda hr)
    (fun x => grW lambda hr x)
  aI9 := 3 * C + Real.toNNReal (1 / r)
  aOp := 2 * L
  mixed x y := by
    apply (hN.vXQ hr x y).trans
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
      Real.coe_toNNReal (1 / r) (by positivity : 0 ≤ 1 / r)]
    have hM : 0 ≤
        max ‖aea lambda x‖ ‖aea lambda y‖ * ‖x - y‖ +
          ‖aea lambda (x - y)‖ * ‖y‖ := add_nonneg
      (mul_nonneg ((norm_nonneg _).trans (le_max_left _ _)) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith [mul_nonneg (show 0 ≤ 1 / r by positivity) hM]
theorem o6S (lambda : iota → NNReal) {r : ℝ}
    (hr : 0 < r) (N : State iota → State iota) (C L : NNReal)
    (hN : cI4 lambda r C L N) {x : State iota}
    (hx : ‖aea lambda x‖ ≤ r) :
    (dSL lambda hr N C L hN).toFun x = N x := by
  change N (bsU lambda r x) = N x
  rw [ohP lambda hr hx]
theorem o6T (lambda : iota → NNReal) {r : ℝ}
    (hr : 0 < r) (N : State iota → State iota) (C L : NNReal)
    (hN : cI4 lambda r C L N) :
    2 * (dSL lambda hr N C L hN).boR < r := by
  let P : ℝ := (dSL lambda hr N C L hN).aI9
  have hP : 0 ≤ P := (dSL lambda hr N C L hN).aI9.coe_nonneg
  have hPr : 1 / r ≤ P := by
    change 1 / r ≤ ((3 * C + Real.toNNReal (1 / r) : NNReal) : ℝ)
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
      Real.coe_toNNReal (1 / r) (by positivity : 0 ≤ 1 / r)]
    nlinarith [C.coe_nonneg]
  have hp := (div_le_iff₀ hr).mp hPr
  change 2 * (1 / (64 * (P + 1))) < r
  rw [mul_one_div, div_lt_iff₀ (by positivity : 0 < 64 * (P + 1))]
  nlinarith
theorem vXR {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (lambda : iota → NNReal) {r : ℝ} (hr : 0 < r)
    (N : State iota → State iota) (C L : NNReal)
    (hN : cI4 lambda r C L N) (F : aiB iota T)
    (hF : ‖F‖ ≤ (dSL lambda hr N C L hN).boR) :
    ∀ᵐ t ∂aeL T,
      (dSL lambda hr N C L hN).toFun (awD hT lambda F t) =
        N (awD hT lambda F t) := by
  filter_upwards [eLA hT hT1 lambda F] with t ht
  apply o6S lambda hr N C L hN
  exact ht.trans ((mul_le_mul_of_nonneg_left hF (by norm_num)).trans
    (o6T lambda hr N C L hN).le)
end PoincareMT.cfq
end
end
section
open scoped Manifold ContDiff Bundle
open Set
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
set_option backward.isDefEq.respectTransparency false in
theorem uY3
    (F : bY n M J) (t : ℝ) (ht : t ∈ J)
    (x : M) (u : Qb (𝓡 n) x) (hu : u ≠ 0) :
    Qp
      (fun s ↦ (F.connection s).e4 x u u / (F.metric s).inner x u u)
      (((F.connection t).agS (F.connection t).v9 x ![u, u] +
          (F.connection t).bhf x u u) / (F.metric t).inner x u u +
        2 * ((F.connection t).e4 x u u / (F.metric t).inner x u u) ^ 2) J t := by
  have hne : (F.metric t).inner x u u ≠ 0 := ne_of_gt ((F.metric t).pos x u hu)
  have hd := (F.ibn t ht x u u).div (F.equation t ht x u u) hne
  convert! hd using 1
  field_simp
  ring
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem kYh
    (F : bY n M J) (c : M) :
    let E := Qa ℝ (Fin n)
    let e := trivializationAt E (Qb (𝓡 n) : M → Type _) c
    Qf (fun p : (ℝ × M) × E ↦
      (F.connection p.1.1).e4 p.1.2
          (e.symmL ℝ p.1.2 p.2) (e.symmL ℝ p.1.2 p.2) /
        (F.metric p.1.1).inner p.1.2
          (e.symmL ℝ p.1.2 p.2) (e.symmL ℝ p.1.2 p.2))
      ((J ×ˢ e.baseSet) ×ˢ {w : E | w ≠ 0}) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) c
  let S := fun y ↦ e.symmL ℝ y
  have hc : c ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' c
  have b5K (a : E) {y : M} (hy : y ∈ e.baseSet) :
      FiberBundle.extend E (S c a) y = S y a := by
    change e.symm y (e ⟨c, e.symmL ℝ c a⟩).2 = e.symmL ℝ y a
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hc,
      e.continuousLinearMapAt_symmL hc, e.symmL_apply hy]
  have hS (a : E) :
      Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
        (T% (fun y ↦ S y a)) e.baseSet := by
    apply (avC (S c a)).congr
    intro y hy
    exact congrArg (Bundle.TotalSpace.mk y) (b5K a hy).symm
  choose A hA using fun p : ℝ × M ↦
    (isSmoothCovariantTensor_ricciEvaluation (F.connection p.1)).1 p.2
  have hu0 {y : M} (a b d : Qb (𝓡 n) y) :
      Function.update ![a, b] 0 d = ![d, b] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have hu1 {y : M} (a b d : Qb (𝓡 n) y) :
      Function.update ![a, b] 1 d = ![a, d] := by
    funext i
    fin_cases i <;> simp [Function.update]
  let L : ℝ × M → E →ₗ[ℝ] E →L[ℝ] ℝ := fun p ↦
    { toFun := fun a ↦
        (((A p).toLinearMap ![S p.2 a, 0] 1).comp (S p.2).toLinearMap).toContinuousLinearMap
      map_add' := by
        intro a b
        ext d
        simp only [add_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.comp_apply, MultilinearMap.toLinearMap_apply, hu1]
        change A p ![S p.2 (a + b), S p.2 d] =
          A p ![S p.2 a, S p.2 d] + A p ![S p.2 b, S p.2 d]
        rw [map_add]
        simpa only [hu0] using (A p).map_update_add ![0, S p.2 d] 0 (S p.2 a) (S p.2 b)
      map_smul' := by
        intro r a
        ext b
        simp only [smul_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.comp_apply, MultilinearMap.toLinearMap_apply, hu1, RingHom.id_apply]
        change A p ![S p.2 (r • a), S p.2 b] = r • A p ![S p.2 a, S p.2 b]
        rw [map_smul]
        simpa only [hu0] using (A p).map_update_smul ![0, S p.2 b] 0 r (S p.2 a) }
  let B : ℝ × M → E →L[ℝ] E →L[ℝ] ℝ := fun p ↦ (L p).toContinuousLinearMap
  have a2K (p : ℝ × M) (a b : E) :
      B p a b = (F.connection p.1).e4 p.2 (S p.2 a) (S p.2 b) := by
    change A p (Function.update ![S p.2 a, 0] 1 (S p.2 b)) = _
    rw [hu1]
    exact (hA p ![S p.2 a, S p.2 b]).symm
  have hR (a b : E) :
      Qf (fun p : ℝ × M ↦
        (F.connection p.1).e4 p.2 (S p.2 a) (S p.2 b)) (J ×ˢ e.baseSet) := by
    have hX : ∀ i : Fin 2, Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
        (T% ((![fun y ↦ S y a, fun y ↦ S y b] :
          Fin 2 → (y : M) → Qb (𝓡 n) y) i)) e.baseSet := by
      intro i
      fin_cases i
      · exact hS a
      · exact hS b
    exact (contMDiffOn_flow_ricciEvaluation F e.open_baseSet hX).continuousOn
  have hB : Qf B (J ×ˢ e.baseSet) := by
    apply continuousOn_clm_apply.mpr
    intro a
    apply continuousOn_clm_apply.mpr
    intro b
    simpa only [a2K] using hR a b
  let G : ℝ × M → E →L[ℝ] E →L[ℝ] ℝ := fun p ↦
    ((F.metric p.1).inner p.2).bilinearComp (S p.2) (S p.2)
  have hG : Qf G (J ×ˢ e.baseSet) := by
    apply continuousOn_clm_apply.mpr
    intro a
    apply continuousOn_clm_apply.mpr
    intro b
    have hSa : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' E p.2 (S p.2 a)) (J ×ˢ e.baseSet) :=
      (hS a).comp contMDiffOn_snd
      (show MapsTo (Prod.snd : ℝ × M → M) (J ×ˢ e.baseSet) e.baseSet from fun _ hp ↦ hp.2)
    have hSb : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' E p.2 (S p.2 b)) (J ×ˢ e.baseSet) :=
      (hS b).comp contMDiffOn_snd
      (show MapsTo (Prod.snd : ℝ × M → M) (J ×ˢ e.baseSet) e.baseSet from fun _ hp ↦ hp.2)
    have hg : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M ↦ G p a b) (J ×ˢ e.baseSet) := by
      intro p hp
      have hm := (F.smooth p ⟨hp.1, mem_univ p.2⟩).mono
        (show J ×ˢ e.baseSet ⊆ J ×ˢ univ from fun q hq ↦ ⟨hq.1, mem_univ q.2⟩)
      have he : Qn (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
          (fun q ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q.2
            (G q a b)) (J ×ˢ e.baseSet) p :=
        hm.clm_bundle_apply₂ (hSa p hp) (hSb p hp)
      simp only [Bundle.contMDiffWithinAt_totalSpace] at he
      exact he.2
    exact hg.continuousOn
  let V := (J ×ˢ e.baseSet) ×ˢ {w : E | w ≠ 0}
  have hBP : Qf (fun p : (ℝ × M) × E ↦ B p.1 p.2 p.2) V :=
    ((hB.comp continuousOn_fst (fun _ hp ↦ hp.1)).clm_apply continuousOn_snd).clm_apply
      continuousOn_snd
  have hGP : Qf (fun p : (ℝ × M) × E ↦ G p.1 p.2 p.2) V :=
    ((hG.comp continuousOn_fst (fun _ hp ↦ hp.1)).clm_apply continuousOn_snd).clm_apply
      continuousOn_snd
  have hGne (p : (ℝ × M) × E) (hp : p ∈ V) : G p.1 p.2 p.2 ≠ 0 := by
    apply ne_of_gt ((F.metric p.1.1).pos p.1.2 (S p.1.2 p.2) ?_)
    intro hz
    have hw := congrArg (e.continuousLinearMapAt ℝ p.1.2) hz
    have he : p.2 = 0 := by
      simpa only [S, e.continuousLinearMapAt_symmL hp.1.2, map_zero] using hw
    exact hp.2 he
  apply (hBP.div hGP hGne).congr
  intro p hp
  change (F.connection p.1.1).e4 p.1.2 (S p.1.2 p.2) (S p.1.2 p.2) /
    (F.metric p.1.1).inner p.1.2 (S p.1.2 p.2) (S p.1.2 p.2) =
      B p.1 p.2 p.2 / G p.1 p.2 p.2
  rw [a2K]
  rfl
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
noncomputable def aj1 (g : RiemannianMetric n M) (x : M)
    (u v : Qb (𝓡 n) x) : ℝ :=
  g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2
noncomputable def b5P (g : RiemannianMetric n M) :
    r6 n M 4 := fun x v ↦
  g.inner x (v 0) (v 2) * g.inner x (v 1) (v 3) -
    g.inner x (v 0) (v 3) * g.inner x (v 1) (v 2)
theorem eso (g : RiemannianMetric n M) :
    vX (b5P g) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  constructor
  · intro x
    refine ⟨MultilinearMap.mk' (R := ℝ) (b5P g x) ?_ ?_, fun _ ↦ rfl⟩
    · intro v i a b
      fin_cases i <;>
        simp [b5P, Function.update, map_add, add_apply] <;> ring
    · intro v i r a
      fin_cases i <;>
        simp [b5P, Function.update, map_smul, smul_apply, smul_eq_mul] <;> ring
  · intro U hU X hX
    exact ((hX 0).inner_bundle (hX 2) |>.mul ((hX 1).inner_bundle (hX 3))).sub
      ((hX 0).inner_bundle (hX 3) |>.mul ((hX 1).inner_bundle (hX 2)))
theorem cAr (g : RiemannianMetric n M) (x : M)
    (u v : Qb (𝓡 n) x) (hlin : LinearIndependent ℝ ![u, v]) :
    0 < aj1 g x u v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := (Matrix.posDef_gram_of_linearIndependent hlin).det_pos
  have hinner (a b : Qb (𝓡 n) x) : inner ℝ a b = g.inner x a b := rfl
  simpa only [Matrix.det_fin_two, Matrix.gram, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, hinner, g.symm x v u, ← pow_two, aj1] using h
set_option backward.isDefEq.respectTransparency false in
theorem ib9
    (F : bY n M J) (t : ℝ) (ht : t ∈ J)
    (x : M) (u v : Qb (𝓡 n) x)
    (acN : 0 < aj1 (F.metric t) x u v) :
    Qp
      (fun s ↦ (F.connection s).jW x u v u v /
        aj1 (F.metric s) x u v)
      (((F.connection t).agS (F.connection t).wX
          x ![u, v, u, v] + (F.connection t).aMV x u v u v) /
        aj1 (F.metric t) x u v -
        (F.connection t).jW x u v u v *
          (-2 * (F.connection t).e4 x u u * (F.metric t).inner x v v -
            2 * (F.metric t).inner x u u * (F.connection t).e4 x v v +
            4 * (F.connection t).e4 x u v * (F.metric t).inner x u v) /
          (aj1 (F.metric t) x u v) ^ 2) J t := by
  have hg : Qp (fun s ↦ aj1 (F.metric s) x u v)
      (-2 * (F.connection t).e4 x u u * (F.metric t).inner x v v -
        2 * (F.metric t).inner x u u * (F.connection t).e4 x v v +
        4 * (F.connection t).e4 x u v * (F.metric t).inner x u v) J t := by
    have h := ((F.equation t ht x u u).mul (F.equation t ht x v v)).sub
      ((F.equation t ht x u v).pow 2)
    convert! h using 1
    ring
  have h := (F.ffD t ht x u v u v).div hg acN.ne'
  convert! h using 1
  field_simp
def a7S (n : ℕ) :
    Set (Qa ℝ (Fin n) × Qa ℝ (Fin n)) :=
  {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ inner ℝ p.1 p.2 = 0}
theorem d7C (n : ℕ) :
    Ql (a7S n) := by
  let E := Qa ℝ (Fin n)
  have hclosed : IsClosed (a7S n) :=
    (isClosed_eq continuous_fst.norm continuous_const).inter
      ((isClosed_eq continuous_snd.norm continuous_const).inter
        (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const))
  apply ((isCompact_sphere (0 : E) 1).prod (isCompact_sphere (0 : E) 1)).of_isClosed_subset
    hclosed
  intro p hp
  exact ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using hp.1,
    by simpa only [Metric.mem_sphere, dist_zero_right] using hp.2.1⟩
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem fMS
    (F : bY n M J) (c : M) :
    let E := Qa ℝ (Fin n)
    let e := trivializationAt E (Qb (𝓡 n) : M → Type _) c
    Qf (fun p : (ℝ × M) × (E × E) ↦
      (F.connection p.1.1).jW p.1.2
          (e.symmL ℝ p.1.2 p.2.1) (e.symmL ℝ p.1.2 p.2.2)
          (e.symmL ℝ p.1.2 p.2.1) (e.symmL ℝ p.1.2 p.2.2) /
        aj1 (F.metric p.1.1) p.1.2
          (e.symmL ℝ p.1.2 p.2.1) (e.symmL ℝ p.1.2 p.2.2))
      ((J ×ˢ e.baseSet) ×ˢ a7S n) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) c
  let S := fun y ↦ e.symmL ℝ y
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let W := J ×ˢ e.baseSet
  let V := W ×ˢ a7S n
  have hc : c ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' c
  have b5K (a : E) {y : M} (hy : y ∈ e.baseSet) :
      FiberBundle.extend E (S c a) y = S y a := by
    change e.symm y (e ⟨c, e.symmL ℝ c a⟩).2 = e.symmL ℝ y a
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hc,
      e.continuousLinearMapAt_symmL hc, e.symmL_apply hy]
  have hS (a : E) :
      Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
        (T% (fun y ↦ S y a)) e.baseSet := by
    apply (avC (S c a)).congr
    intro y hy
    exact congrArg (Bundle.TotalSpace.mk y) (b5K a hy).symm
  let R (a : Fin 4 → Fin n) : ℝ × M → ℝ := fun p ↦
    (F.connection p.1).wX p.2 (fun j ↦ S p.2 (b (a j)))
  have hR (a : Fin 4 → Fin n) : Qf (R a) W :=
    (epW F e.open_baseSet
      (fun j y ↦ S y (b (a j))) (fun j ↦ hS (b (a j)))).continuousOn
  let v : (ℝ × M) × (E × E) → Fin 4 → E :=
    fun p ↦ ![p.2.1, p.2.2, p.2.1, p.2.2]
  have hv (j : Fin 4) : Qr (fun p : (ℝ × M) × (E × E) ↦ v p j) := by
    fin_cases j
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  have caO (p : (ℝ × M) × (E × E)) :
      (F.connection p.1.1).wX p.1.2 (fun j ↦ S p.1.2 (v p j)) =
        ∑ a : Fin 4 → Fin n, (∏ j, inner ℝ (b (a j)) (v p j)) * R a p.1 := by
    obtain ⟨A, hA⟩ := (isSmoothCovariantTensor_riemannEvaluation (F.connection p.1.1)).1 p.1.2
    have hrec (w : E) : (∑ i, inner ℝ (b i) w • S p.1.2 (b i)) = S p.1.2 w := by
      calc
        _ = S p.1.2 (∑ i, inner ℝ (b i) w • b i) := by simp only [map_sum, map_smul]
        _ = S p.1.2 w := congrArg (S p.1.2) (b.sum_repr' w)
    rw [hA]
    calc
      A (fun j ↦ S p.1.2 (v p j)) =
          A (fun j ↦ ∑ i, inner ℝ (b i) (v p j) • S p.1.2 (b i)) := by
            simp only [hrec]
      _ = ∑ a : Fin 4 → Fin n,
          A (fun j ↦ inner ℝ (b (a j)) (v p j) • S p.1.2 (b (a j))) := A.map_sum _
      _ = _ := by simp only [A.map_smul_univ, smul_eq_mul, R, hA]
  have hRP : Qf (fun p : (ℝ × M) × (E × E) ↦
      (F.connection p.1.1).jW p.1.2
        (S p.1.2 p.2.1) (S p.1.2 p.2.2) (S p.1.2 p.2.1) (S p.1.2 p.2.2)) V := by
    have hs : Qf (fun p : (ℝ × M) × (E × E) ↦
        ∑ a : Fin 4 → Fin n, (∏ j, inner ℝ (b (a j)) (v p j)) * R a p.1) V := by
      apply continuousOn_finsetSum
      intro a ha
      apply ContinuousOn.mul
      · apply continuousOn_finsetProd
        intro j hj
        exact (continuous_const.inner (hv j)).continuousOn
      · exact (hR a).comp continuousOn_fst (fun _ hp ↦ hp.1)
    apply hs.congr
    intro p hp
    exact caO p
  let G : ℝ × M → E →L[ℝ] E →L[ℝ] ℝ := fun p ↦
    ((F.metric p.1).inner p.2).bilinearComp (S p.2) (S p.2)
  have hG : Qf G W := by
    apply continuousOn_clm_apply.mpr
    intro a
    apply continuousOn_clm_apply.mpr
    intro d
    have hSa : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' E p.2 (S p.2 a)) W :=
      (hS a).comp contMDiffOn_snd
        (show MapsTo (Prod.snd : ℝ × M → M) W e.baseSet from fun _ hp ↦ hp.2)
    have hSd : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' E p.2 (S p.2 d)) W :=
      (hS d).comp contMDiffOn_snd
        (show MapsTo (Prod.snd : ℝ × M → M) W e.baseSet from fun _ hp ↦ hp.2)
    have hg : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M ↦ G p a d) W := by
      intro p hp
      have hm := (F.smooth p ⟨hp.1, mem_univ p.2⟩).mono
        (show W ⊆ J ×ˢ univ from fun q hq ↦ ⟨hq.1, mem_univ q.2⟩)
      have he : Qn (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
          (fun q ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q.2
            (G q a d)) W p :=
        hm.clm_bundle_apply₂ (hSa p hp) (hSd p hp)
      simp only [Bundle.contMDiffWithinAt_totalSpace] at he
      exact he.2
    exact hg.continuousOn
  have hGP (a d : (ℝ × M) × (E × E) → E) (ha : Qr a) (hd : Qr d) :
      Qf (fun p : (ℝ × M) × (E × E) ↦ G p.1 (a p) (d p)) V :=
    ((hG.comp continuousOn_fst (fun _ hp ↦ hp.1)).clm_apply ha.continuousOn).clm_apply
      hd.continuousOn
  have hfst : Qr (fun p : (ℝ × M) × (E × E) ↦ p.2.1) :=
    continuous_fst.comp continuous_snd
  have hsnd : Qr (fun p : (ℝ × M) × (E × E) ↦ p.2.2) :=
    continuous_snd.comp continuous_snd
  have hH : Qf (fun p : (ℝ × M) × (E × E) ↦
      aj1 (F.metric p.1.1) p.1.2 (S p.1.2 p.2.1) (S p.1.2 p.2.2)) V :=
    ((hGP _ _ hfst hfst).mul (hGP _ _ hsnd hsnd)).sub ((hGP _ _ hfst hsnd).pow 2)
  apply hRP.div hH
  intro p hp
  apply ne_of_gt (cAr (F.metric p.1.1) p.1.2
    (S p.1.2 p.2.1) (S p.1.2 p.2.2) ?_)
  have horth : Orthonormal ℝ (![p.2.1, p.2.2] : Fin 2 → E) := by
    constructor
    · intro i
      fin_cases i
      · exact hp.2.1
      · exact hp.2.2.1
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hp.2.2.2
      · change inner ℝ p.2.2 p.2.1 = 0
        rw [real_inner_comm]
        exact hp.2.2.2
      · exact (hij rfl).elim
  have hinj : Function.Injective (S p.1.2) := by
    intro a d had
    have h := congrArg (e.continuousLinearMapAt ℝ p.1.2) had
    simpa only [S, e.continuousLinearMapAt_symmL hp.1.2] using h
  have hl := horth.linearIndependent.map' (S p.1.2).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  convert! hl using 1
  funext i
  fin_cases i <;> rfl
end PoincareMT.aaH
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bY
noncomputable def caM
    {n : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qd (Qa ℝ (Fin n)) M]
    [Qd (Qa ℝ (Fin n)) N]
    [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
    {J : Set ℝ} (F : bY n N J) (e : M → N)
    (he : Jb (𝓡 n) (𝓡 n) ∞ e)
    (D : ∀ t, aO ((F.metric t).atF e he)) :
    bY n M J where
  metric t := (F.metric t).atF e he
  connection := D
  interval := F.interval
  nontrivial := F.nontrivial
  smooth := F.smooth.atF e he
  equation t ht x v w := by
    have asq := (D t).bgB (F.connection t)
      isOpen_univ he.contMDiff.contMDiffOn (fun _ _ _ _ => rfl) (mem_univ x) v w
    rw [asq]
    exact F.equation t ht (e x)
      (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w)
noncomputable def cQ6
    {n : ℕ} {N : Type*} [Qc N]
    [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
    {J : Set ℝ} (F : bY n N J)
    (U : Set (Qa ℝ (Fin n))) (hU : IsOpen U) [Nonempty U]
    (e : U → N)
    (he : letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
      Jb (𝓡 n) (𝓡 n) ∞ e) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    bY n U J := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  exact F.caM e he (fun t =>
    RiemannianMetric.jkE U hU
      ((F.metric t).atF e he))
@[simp] theorem ae1D
    {n : ℕ} {N : Type*} [Qc N]
    [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
    {J : Set ℝ} (F : bY n N J)
    (U : Set (Qa ℝ (Fin n))) (hU : IsOpen U) [Nonempty U]
    (e : U → N)
    (he : letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
      Jb (𝓡 n) (𝓡 n) ∞ e) (t : ℝ) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    (F.cQ6 U hU e he).metric t =
      (F.metric t).atF e he := rfl
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.acL
section Derivative
variable {E H : Type*} [Qk E] [Qq ℝ E]
  [Qk H] [Qq ℝ H]
noncomputable def aAB (f : ℝ × E → H) (z : ℝ × E) : E →L[ℝ] H :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ E)
theorem cT5 {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (f : ℝ × E → H) (hf : Qh ℝ ∞ f Ω) :
    Qf (aAB f) Ω :=
  (hf.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_comp continuousOn_const
theorem bPA {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (f : ℝ × E → H) (hf : Qh ℝ ∞ f Ω) {s : ℝ} {u : E}
    (hu : (s, u) ∈ Ω) :
    HasFDerivAt (fun v : E ↦ f (s, v)) (aAB f (s, u)) u := by
  have hpair : HasFDerivAt (fun v : E ↦ (s, v)) (ContinuousLinearMap.inr ℝ ℝ E) u := by
    convert (hasFDerivAt_const s u).prodMk (hasFDerivAt_id u) using 1 <;> ext v <;> simp
  exact (((hf (s, u) hu).contDiffAt (hΩ.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt.comp
    u hpair
end Derivative
theorem eyZ {J : Set ℝ} {T iE τ₁ τ₂ s : ℝ}
    (ko : Icc (T - iE) T ⊆ J) (hτ₁ : 0 ≤ τ₁)
    (aj4 : τ₁ < τ₂) (hτ₂ : τ₂ ≤ iE)
    (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) : T - s ^ 2 ∈ interior J := by
  apply interior_mono ko
  rw [interior_Icc]
  have hpos : 0 < s := (Real.sqrt_nonneg τ₁).trans_lt hs.1
  have c11 : s ^ 2 < τ₂ := by
    simpa only [Real.sq_sqrt (hτ₁.trans aj4.le)] using
      (sq_lt_sq₀ hpos.le (Real.sqrt_nonneg τ₂)).mpr hs.2
  constructor <;> nlinarith [sq_pos_of_pos hpos]
universe uM
variable {n : ℕ} {M : Type uM} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable local instance : Qk (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qq ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance :
    Qk (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance :
    Qq ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem mjm {J : Set ℝ} (F : bY n M J)
    (jo : kD.{uM}) (T : ℝ) (x : M) {a b : ℝ}
    (K : Set (Qa ℝ (Fin n))) (hK : Ql K)
    (hKt : K ⊆ (extChartAt (𝓡 n) x).target)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ interior J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc a b, ∀ v ∈ K,
      ‖ac9 F T x (s, v)‖ ≤ C ∧
      ‖aAB (ac9 F T x) (s, v)‖ ≤ C ∧
      ‖aAB (ay9 F T x) (s, v)‖ ≤ C := by
  have hsub : Icc a b ×ˢ K ⊆ aVU F T x :=
    fun z hz ↦ ⟨htime z.1 hz.1, hKt hz.2⟩
  have hG := bhO F T x
  have hV := cKA F jo T x
  have hDG := cT5 (aTO F T x) _ hG
  have hDV := cT5 (aTO F T x) _ hV
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (f := ac9 F T x)
    (hG.continuousOn.mono hsub)
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn (hDG.mono hsub)
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn (hDV.mono hsub)
  refine ⟨|C₀| + |C₁| + |C₂|, by positivity, ?_⟩
  intro s hs v hv
  have h₀ := hC₀ (s, v) ⟨hs, hv⟩
  have h₁ := hC₁ (s, v) ⟨hs, hv⟩
  have h₂ := hC₂ (s, v) ⟨hs, hv⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    linarith [le_abs_self C₀, le_abs_self C₁, le_abs_self C₂,
      abs_nonneg C₀, abs_nonneg C₁, abs_nonneg C₂]
theorem yX1 {a b s : ℝ} (hs : s ∈ Ioo a b)
    (x : M) (γ : ℝ → M)
    (hsrc : MapsTo γ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (hreg : Qh ℝ 1 ((extChartAt (𝓡 n) x) ∘ γ) (Icc a b)) :
    Qj (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ s := by
  let e := extChartAt (𝓡 n) x
  have aG9 : MapsTo γ (Icc a b) e.source := by
    simpa only [e, extChartAt_source] using hsrc
  have htarget : MapsTo (e ∘ γ) (Icc a b) e.target :=
    fun r hr ↦ e.map_source (aG9 hr)
  have hinv := (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hcomp := hinv.comp hreg.contMDiffOn htarget
  have yYd : Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Icc a b) := by
    apply hcomp.congr
    intro r hr
    exact (e.left_inv (aG9 hr)).symm
  exact (yYd s (Ioo_subset_Icc_self hs)).contMDiffAt (Icc_mem_nhds hs.1 hs.2)
section Action
variable {X : Type uM} [MetricSpace X]
  [Qd (Qa ℝ (Fin n)) X] [Qe (𝓡 n) ∞ X]
set_option maxHeartbeats 800000 in
theorem iER {J : Set ℝ} (F : bY n X J)
    (jo : kD.{uM}) (T : ℝ) {a b : ℝ} (hab : a ≤ b)
    (x : X) (ξ : ℝ → X) (hξ : Qf ξ (Icc a b))
    (hsrc : MapsTo ξ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (u : ℝ → Qa ℝ (Fin n))
    (aak : ∀ s ∈ Icc a b, ξ s = (extChartAt (𝓡 n) x).symm (u s))
    (v : axc (Qa ℝ (Fin n)) a b)
    (d : ℝ → Qa ℝ (Fin n))
    (hd : (v : ℝ → Qa ℝ (Fin n)) =ᵐ[volume.restrict (Icc a b)] d) :
    a9q F T x a b ξ v =
      ∫ s in a..b, ac9 F T x (s, u s) (d s) (d s) / 2 +
        ay9 F T x (s, u s) := by
  let B := fun s ↦ a4H F T x (s, ξ s)
  have hB : Qf B (Icc a b) :=
    (cT4 F T x
      (K := (chartAt (Qa ℝ (Fin n)) x).source) htime Subset.rfl).comp
      (continuousOn_id.prodMk hξ) (fun s hs ↦ ⟨hs, hsrc hs⟩)
  have aOh : Qu (fun s ↦ B s (v s) (v s)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (eWk B (bJE hB) v)
  have hV : Qf (fun s ↦
      2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (ξ s)) (Icc a b) :=
    (eed F jo T (K := univ) htime).comp
      (continuousOn_id.prodMk hξ) (fun s hs ↦ ⟨hs, mem_univ _⟩)
  rw [a9q, ← intervalIntegral.integral_add aOh (hV.intervalIntegrable_of_Icc hab)]
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with s hsd hs
  rw [hsd]
  simp only [B, a4H, ContinuousLinearMap.smul_apply, smul_eq_mul,
    aak s hs, ac9, ay9]
  ring
end Action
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
  [Qy M]
theorem j18 {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ)
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (htime : ∀ s ∈ Icc (t 0) (t (Fin.last m)), T - s ^ 2 ∈ J)
    (γ : ℝ → M) (hγ : Qf γ (Icc (t 0) (t (Fin.last m))))
    (hreg : Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Ioo (t 0) (t (Fin.last m))))
    (x : Fin m → M)
    (hsrc : ∀ i, MapsTo γ (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin n)) (x i)).source)
    (w : ∀ i : Fin m, axc (Qa ℝ (Fin n)) (t i.castSucc) (t i.succ))
    (anz : ∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
      extChartAt (𝓡 n) (x i) (γ s) = extChartAt (𝓡 n) (x i) (γ (t i.castSucc)) +
        ∫ r in t i.castSucc..s, w i r) :
    Qu (axb F T γ) volume (t 0) (t (Fin.last m)) ∧
      (∑ i, a9q F T (x i) (t i.castSucc) (t i.succ) γ (w i)) =
        ∫ s in t 0..t (Fin.last m), axb F T γ s := by
  have acW (i : Fin m) : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have hsub (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc (t 0) (t (Fin.last m)) :=
    Icc_subset_Icc (ht (Fin.zero_le _)) (ht (Fin.le_last _))
  have a2v (i : Fin m) :
      Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Ioo (t i.castSucc) (t i.succ)) := by
    apply hreg.mono
    intro s hs
    exact ⟨(ht (Fin.zero_le _)).trans_lt hs.1, hs.2.trans_le (ht (Fin.le_last _))⟩
  have hv (i : Fin m) :
      (w i : ℝ → Qa ℝ (Fin n)) =ᵐ[volume.restrict (Icc (t i.castSucc) (t i.succ))]
        deriv ((extChartAt (𝓡 n) (x i)) ∘ γ) := by
    filter_upwards [gKo (acW i)
      ((extChartAt (𝓡 n) (x i)) ∘ γ) (w i) (anz i)] with s hs
    exact hs.deriv.symm
  have hint (i : Fin m) :
      Qu (axb F T γ) volume (t i.castSucc) (t i.succ) :=
    gKU F jo T (acW i) (x i) γ (hγ.mono (hsub i)) (a2v i)
      (hsrc i) (fun s hs ↦ htime s (hsub i hs)) (w i) (hv i)
  obtain ⟨ahv, hsum⟩ := dd7 t (axb F T γ) hint
  refine ⟨ahv, ?_⟩
  calc
    _ = ∑ i : Fin m, ∫ s in t i.castSucc..t i.succ, axb F T γ s := by
      apply Finset.sum_congr rfl
      intro i hi
      exact eWB F jo T (acW i) (x i) γ (hγ.mono (hsub i))
        (a2v i) (hsrc i) (fun s hs ↦ htime s (hsub i hs)) (hint i) (w i) (hv i)
    _ = _ := hsum
theorem yXZ {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (jo : kD.{u}) (hT : T ∈ J)
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (hτ₁ : 0 ≤ τ₁) (aj4 : τ₁ < τ₂) (hτ₂ : τ₂ ≤ iE)
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hta : t 0 = Real.sqrt τ₁) (htb : t (Fin.last m) = Real.sqrt τ₂)
    (γ : ℝ → M) (hγ : Qf γ (Icc (t 0) (t (Fin.last m))))
    (hreg : Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Ioo (t 0) (t (Fin.last m))))
    (p₁ p₂ : M) (hγa : γ (Real.sqrt τ₁) = p₁) (hγb : γ (Real.sqrt τ₂) = p₂)
    (x : Fin m → M)
    (hsrc : ∀ i, MapsTo γ (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin n)) (x i)).source)
    (w : ∀ i : Fin m, axc (Qa ℝ (Fin n)) (t i.castSucc) (t i.succ))
    (anz : ∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
      extChartAt (𝓡 n) (x i) (γ s) = extChartAt (𝓡 n) (x i) (γ (t i.castSucc)) +
        ∫ r in t i.castSucc..s, w i r)
    (hmin : (∑ i, a9q F T (x i) (t i.castSucc) (t i.succ) γ (w i)) ≤
      sInf (cvE F T τ₁ τ₂ p₁ p₂)) :
    ∃ p : adA F T τ₁ τ₂,
      p.curve τ₁ = p₁ ∧ p.curve τ₂ = p₂ ∧ aEx F T τ₁ τ₂ p ∧
        ag4 F T τ₁ τ₂ p.curve = sInf (cvE F T τ₁ τ₂ p₁ p₂) ∧
          ∀ τ, p.curve τ = γ (Real.sqrt τ) := by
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
  obtain ⟨hint, hact⟩ :=
    j18 F jo T t ht miQ γ hγ hreg x hsrc w anz
  have hcont : Qf γ (Icc (Real.sqrt τ₁) (Real.sqrt τ₂)) := by
    simpa only [hta, htb] using hγ
  have l7 : Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ
      (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) := by
    simpa only [hta, htb] using hreg
  have cN8 : Qu (axb F T γ) volume
      (Real.sqrt τ₁) (Real.sqrt τ₂) := by
    simpa only [hta, htb] using hint
  let p := dFj F T τ₁ τ₂ hτ₁ aj4 hT htime γ hcont l7 cN8
  have hpa : p.curve τ₁ = p₁ := hγa
  have hpb : p.curve τ₂ = p₂ := hγb
  have foZ : ag4 F T τ₁ τ₂ p.curve =
      ∑ i, a9q F T (x i) (t i.castSucc) (t i.succ) γ (w i) := by
    rw [fnH]
    simpa only [chR, hta, htb] using hact.symm
  have hple : ag4 F T τ₁ τ₂ p.curve ≤
      sInf (cvE F T τ₁ τ₂ p₁ p₂) := foZ.trans_le hmin
  have hbdd : BddBelow (cvE F T τ₁ τ₂ p₁ p₂) :=
    miR jo acn hτ₂ p₁ p₂
  have a5m : ag4 F T τ₁ τ₂ p.curve =
      sInf (cvE F T τ₁ τ₂ p₁ p₂) :=
    le_antisymm hple (csInf_le hbdd ⟨p, hpa, hpb, rfl⟩)
  refine ⟨p, hpa, hpb, ?_, a5m, fun _ ↦ rfl⟩
  intro q hqa hqb
  exact hple.trans (csInf_le hbdd ⟨q, hqa.trans hpa, hqb.trans hpb, rfl⟩)
end PoincareMT.acL
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
noncomputable def bQo (G : alj F T iE p)
    (τ : ℝ) (x : Qa ℝ (Fin n)) : ℝ :=
  Real.rpow τ (-(n : ℝ) / 2) *
    Real.exp (-(G.toapa.action (apY (F.metric T) p x) τ /
      (2 * Real.sqrt τ))) * deI G τ x
theorem mjZ (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (x : Qa ℝ (Fin n)) :
    0 ≤ bQo G τ x :=
  mul_nonneg (mul_pos (Real.rpow_pos_of_pos hτ _) (Real.exp_pos _)).le
    (y38 G τ x)
variable [Qy M]
theorem qel (hL : an6 F T iE)
    (G : alj F T iE p) (x : Qa ℝ (Fin n)) {τ : ℝ}
    (hreg : (apY (F.metric T) p x, τ) ∈ G.toapa.ahS) :
    bQo G τ x =
      cbp F T p τ (aym G τ x) *
        deI G τ x := by
  obtain ⟨hτ, hmax, hmin, _⟩ := hreg.1
  have ha := mjI hL G
    (apY (F.metric T) p x) hτ hmax hmin
  simp only [bQo, cbp, drE,
    ha, if_pos hτ]
theorem j2J
    (ko : Icc (T - iE) T ⊆ J) (hL : an6 F T iE)
    (akk : aKl F T iE)
    (G : alj F T iE p) (x : Qa ℝ (Fin n)) {τ : ℝ}
    (hreg : (apY (F.metric T) p x, τ) ∈ G.toapa.ahS) :
    let q := G.gamma (apY (F.metric T) p x) τ
    Qi (fun s ↦ bQo G s x)
      (bQo G τ x *
        ((F.connection (T - τ)).aF q +
          (F.connection (T - τ)).laplacian (fun y ↦ aat F T p y τ) q -
          (deriv (fun s ↦ aat F T p q s) τ +
            aTL F T (fun z ↦ aat F T p z.1 z.2) τ q) -
          (n : ℝ) / (2 * τ))) τ := by
  obtain ⟨hτ, _, _, _⟩ := hreg.1
  have ha := y2F hL akk G
    (apY (F.metric T) p x) hreg
  have hj := lx0 ko hL G x hreg
  simp only [drE] at hj
  exact lw7 hτ ha hj
theorem y39
    (ko : Icc (T - iE) T ⊆ J) (hL : an6 F T iE)
    (akk : aKl F T iE)
    (G : alj F T iE p) (x : Qa ℝ (Fin n)) {τ : ℝ}
    (hreg : (apY (F.metric T) p x, τ) ∈ G.toapa.ahS) :
    deriv (fun s ↦ bQo G s x) τ ≤ 0 := by
  let Z := apY (F.metric T) p x
  have hsrc : (Z, τ) ∈ G.aJi.source := G.cuh.symm ▸ hreg
  have aKg : (G.gamma Z τ, τ) ∈ G.aJi.target := by
    simpa only [G.cgM] using G.aJi.map_source hsrc
  have hres := (y0D akk
    (G.cBc (G.gamma Z τ, τ) aKg)).1
  obtain ⟨hτ, _, _, _⟩ := hreg.1
  rw [(j2J ko hL akk G x hreg).deriv]
  refine mul_nonpos_of_nonneg_of_nonpos (mjZ G hτ x) ?_
  dsimp only [cic] at hres
  linarith only [hres]
theorem mj0
    (ko : Icc (T - iE) T ⊆ J) (hL : an6 F T iE)
    (akk : aKl F T iE)
    (G : alj F T iE p) (x : Qa ℝ (Fin n)) :
    AntitoneOn (fun s ↦ bQo G s x)
      {s | (apY (F.metric T) p x, s) ∈ G.toapa.ahS} := by
  intro a ha b hb hab
  obtain ⟨ha0, _, _, _⟩ := ha.1
  have hreg (s : ℝ) (hs : s ∈ Icc a b) :
      (apY (F.metric T) p x, s) ∈ G.toapa.ahS :=
    G.fpq _ b hb s (ha0.trans_le hs.1) hs.2
  have hanti : AntitoneOn (fun s ↦ bQo G s x) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun s hs ↦ (j2J ko hL akk G x
        (hreg s hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (j2J ko hL akk G x
        (hreg s (interior_subset hs))).differentiableAt.differentiableWithinAt)
    intro s hs
    exact y39 ko hL akk G x
      (hreg s (interior_subset hs))
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem qdU (G : alj F T iE p)
    (hmax : 0 < iE) (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (x : Qa ℝ (Fin n)) :
    Tendsto (fun s : ℝ ↦ (s⁻¹) ^ 2 • (fun i j : Fin n ↦
      axQ (F.metric (T - s ^ 2)) (aym G (s ^ 2)) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let β := apY (F.metric T) p
  let Z := β x
  let W := fun i : Fin n ↦ β (EuclideanSpace.basisFun (Fin n) ℝ i)
  let L := (trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n)) p).continuousLinearMapAt ℝ p
  let B := fun s : ℝ ↦ cn6 F T p (G.wJ Z s, s ^ 2)
  let B₀ := cn6 F T p (p, 0)
  let V := fun (i : Fin n) (s : ℝ) ↦
    s⁻¹ • fderiv ℝ (cn7 G) (Z, s) (W i, 0)
  have hB : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 B₀) :=
    qdR G hmax hT ko Z
  have hV (i : Fin n) : Tendsto (V i) (𝓝[>] (0 : ℝ)) (𝓝 ((2 : ℝ) • L (W i))) :=
    y2P G hmax Z (W i)
  have lC : ∀ᶠ s in 𝓝[>] (0 : ℝ), G.wJ Z s ∈
      (chartAt (Qa ℝ (Fin n)) p).source :=
    ((mjR G hmax Z).mono_left nhdsWithin_le_nhds)
      ((chartAt (Qa ℝ (Fin n)) p).open_source.mem_nhds (mem_chart_source _ _))
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have mjT : Qr (fun z :
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) ×
        Qa ℝ (Fin n) ↦ z.1 z.2) := continuous_fst.clm_apply continuous_snd
  have mjU : Qr (fun z :
      (Qa ℝ (Fin n) →L[ℝ] ℝ) × Qa ℝ (Fin n) ↦ z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hpair := mjU.continuousAt.tendsto.comp
    ((mjT.continuousAt.tendsto.comp (hB.prodMk_nhds (hV i))).prodMk_nhds (hV j))
  have hvalue : B₀ ((2 : ℝ) • L (W i)) ((2 : ℝ) • L (W j)) =
      (4 : ℝ) * (if i = j then 1 else 0) := by
    have heq := eei (F := F) (T := T) p (p, 0)
      (mem_chart_source _ _) ((2 : ℝ) • W i) ((2 : ℝ) • W j)
    simp only [map_smul, smul_apply, smul_eq_mul, sub_zero] at heq
    have hinner := gLl (F.metric T) p i j
    change (F.metric T).inner p (W i) (W j) = _ at hinner
    change B₀ (2 • L (W i)) (2 • L (W j)) = _
    simp only [map_smul, smul_apply, smul_eq_mul]
    change 2 * (2 * B₀ (L (W i)) (L (W j))) =
      2 * (2 * (F.metric T).inner p (W i) (W j)) at heq
    rw [heq, hinner]
    ring
  simp only [Function.comp_def, hvalue] at hpair
  apply hpair.congr'
  filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.2 hmax), lC] with s hs hqs
  have hq : G.gamma Z (s ^ 2) ∈ (chartAt (Qa ℝ (Fin n)) p).source := by
    rwa [G.azL Z s ⟨hs.1.le, hs.2⟩] at hqs
  change B s (s⁻¹ • _) (s⁻¹ • _) = _
  simp only [map_smul, smul_apply, smul_eq_mul]
  change s⁻¹ * (s⁻¹ * _) = s⁻¹ ^ 2 *
    axQ (F.metric (T - s ^ 2)) (aym G (s ^ 2)) x
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)
  rw [y2S G hmax x
    (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j) hs hq]
  ring
theorem y2T (G : alj F T iE p)
    (hmax : 0 < iE) (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (x : Qa ℝ (Fin n)) :
    Tendsto (fun s : ℝ ↦ (s ^ n)⁻¹ * deI G (s ^ 2) x)
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 : ℝ) ^ n)) :=
  lw6 (qdU G hmax hT ko x)
end PoincareMT.abG
end
section
open Set Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T τ : ℝ}
noncomputable local instance afrz : Qk
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afrA : Qq ℝ
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option backward.isDefEq.respectTransparency false in
theorem y1v {f : M × ℝ → ℝ} (q₀ : M)
    {y : Qa ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡 n) q₀).target)
    (hf : MDifferentiableAt (𝓡 n) (𝓘(ℝ, ℝ)) (fun q ↦ f (q, τ))
      ((extChartAt (𝓡 n) q₀).symm y))
    {S : ℝ} (hS : 0 ≤ S)
    (hB : ‖axQ (F.metric (T - τ)) (extChartAt (𝓡 n) q₀).symm y‖ ≤ S)
    (oR : aTL F T f τ ((extChartAt (𝓡 n) q₀).symm y) ≤ S) :
    ‖fderiv ℝ ((fun q ↦ f (q, τ)) ∘ (extChartAt (𝓡 n) q₀).symm) y‖ ≤ S := by
  let e := extChartAt (𝓡 n) q₀
  let B := axQ (F.metric (T - τ)) e.symm y
  have hq : e.symm y ∈ (chartAt (Qa ℝ (Fin n)) q₀).source := by
    simpa only [e, extChartAt_source] using e.map_target hy
  apply ContinuousLinearMap.opNorm_le_bound _ hS
  intro v
  have hd := gMs q₀ v hq hf
  rw [e.right_inv hy] at hd
  have z8 := qdj oR
    (FiberBundle.extend (Qa ℝ (Fin n))
      (E := Qb (𝓡 n)) (x := q₀) v (e.symm y))
  rw [← hd] at z8
  change |fderiv ℝ ((fun q ↦ f (q, τ)) ∘ e.symm) y v| ≤
    Real.sqrt S * Real.sqrt ((F.metric (T - τ)).inner (e.symm y)
      (FiberBundle.extend (Qa ℝ (Fin n))
        (E := Qb (𝓡 n)) (x := q₀) v (e.symm y))
      (FiberBundle.extend (Qa ℝ (Fin n))
        (E := Qb (𝓡 n)) (x := q₀) v (e.symm y))) at z8
  rw [← gBb (F.metric (T - τ)) q₀ hy v v] at z8
  have hval : B v v ≤ S * ‖v‖ ^ 2 := calc
    B v v ≤ |B v v| := le_abs_self _
    _ ≤ ‖B‖ * ‖v‖ * ‖v‖ := B.le_opNorm₂ v v
    _ ≤ S * ‖v‖ * ‖v‖ := by gcongr
    _ = S * ‖v‖ ^ 2 := by ring
  have yT : Real.sqrt (B v v) ≤ Real.sqrt S * ‖v‖ := by
    simpa only [Real.sqrt_mul hS, Real.sqrt_sq (norm_nonneg v)] using
      Real.sqrt_le_sqrt hval
  change |fderiv ℝ ((fun q ↦ f (q, τ)) ∘ e.symm) y v| ≤ S * ‖v‖
  apply z8.trans
  calc
    Real.sqrt S * Real.sqrt (B v v) ≤ Real.sqrt S * (Real.sqrt S * ‖v‖) :=
      mul_le_mul_of_nonneg_left yT (Real.sqrt_nonneg S)
    _ = S * ‖v‖ := by rw [← mul_assoc, Real.mul_self_sqrt hS]
set_option backward.isDefEq.respectTransparency false in
theorem y0Z {f : M × ℝ → ℝ} (q₀ : M)
    {y : Qa ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡 n) q₀).target)
    (hf : Qj (𝓡 n) (𝓘(ℝ, ℝ)) 2 (fun q ↦ f (q, τ))
      ((extChartAt (𝓡 n) q₀).symm y))
    {S : ℝ} (hS : 0 ≤ S)
    (hB : ‖axQ (F.metric (T - τ)) (extChartAt (𝓡 n) q₀).symm y‖ ≤ S)
    (hDB : ‖fderiv ℝ
      (axQ (F.metric (T - τ)) (extChartAt (𝓡 n) q₀).symm) y‖ ≤ S)
    (hI : ‖(axQ (F.metric (T - τ)) (extChartAt (𝓡 n) q₀).symm y).inverse‖ ≤ S)
    (oR : aTL F T f τ ((extChartAt (𝓡 n) q₀).symm y) ≤ S)
    (hH : ∀ v : Qb (𝓡 n) ((extChartAt (𝓡 n) q₀).symm y),
      (F.connection (T - τ)).k8 (fun q ↦ f (q, τ))
        ((extChartAt (𝓡 n) q₀).symm y) v v ≤
          S * (F.metric (T - τ)).inner ((extChartAt (𝓡 n) q₀).symm y) v v)
    (v : Qa ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ ((fun q ↦ f (q, τ)) ∘ (extChartAt (𝓡 n) q₀).symm)) y v v ≤
      (S ^ 2 + 2 * S ^ 3) * ‖v‖ ^ 2 := by
  rw [y1n (F.metric (T - τ)) (F.connection (T - τ)) q₀ hy hf v]
  exact y1o _ _ _ v hS hB hDB hI
    (y1v q₀ hy (hf.mdifferentiableAt two_ne_zero) hS hB oR)
    (hH (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q₀).symm y v))
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem cyq (D : aO g) (f : M → ℝ) :
    tsupport (D.laplacian f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hnot
  apply hx
  exact (aUf D (notMem_tsupport_iff_eventuallyEq.mp hnot)).trans
    (flT D 0 x)
set_option backward.isDefEq.respectTransparency false in
theorem bir (D : aO g) {f : M → ℝ}
    (hf : Qw (𝓡 n) (𝓘(ℝ, ℝ)) 2 f) : Qr (D.laplacian f) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let e := extChartAt (𝓡 n) q
  let B := axQ g e.symm
  let ρ := asc g e.symm
  let u := f ∘ e.symm
  let V := bko B ρ u
  let δ := fun y ↦ LinearMap.trace ℝ (Qa ℝ (Fin n)) (fderiv ℝ V y).toLinearMap
  have hU : IsOpen e.target := isOpen_extChartAt_target q
  have hB : ContDiffOn ℝ 1 B e.target := (euD g q).of_le (by simp)
  have hρ : ContDiffOn ℝ 1 ρ e.target := (j2C g q).of_le (by simp)
  have hu : Qh ℝ 2 u e.target := fun y hy ↦
    (iE5 q hy (hf (e.symm y))).contDiffWithinAt
  have hi (y : Qa ℝ (Fin n)) (hy : y ∈ e.target) : (B y).IsInvertible :=
    f1O _ (fun _ hv ↦ gMu g q hy hv)
  have aLe (y : Qa ℝ (Fin n)) (hy : y ∈ e.target) : 0 < ρ y := by
    obtain ⟨A, hA⟩ := gMt q hy
    apply evZ g
    rw [← hA]
    exact A.injective
  have hV : Qh ℝ 1 V e.target := fun y hy ↦
    (mjL (hB.contDiffAt (hU.mem_nhds hy))
      (hρ.contDiffAt (hU.mem_nhds hy)) (hu.contDiffAt (hU.mem_nhds hy))
      (hi y hy)).contDiffWithinAt
  have hδ : Qf δ e.target := by
    dsimp only [δ]
    simp_rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
    exact continuousOn_finsetSum _ (fun i _ ↦
      continuousOn_const.inner
        ((hV.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const))
  have hquot : ContinuousAt (fun y ↦ δ y / ρ y) (e q) :=
    (hδ.continuousAt (extChartAt_target_mem_nhds (I := 𝓡 n) q)).div
      (hρ.continuousOn.continuousAt (extChartAt_target_mem_nhds (I := 𝓡 n) q))
      (aLe (e q) (mem_extChartAt_target q)).ne'
  apply (hquot.comp (continuousAt_extChartAt (I := 𝓡 n) q)).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) q] with x hx
  apply (eq_div_iff (aLe (e x) (e.map_source hx)).ne').mpr
  have h := qdr g D q (e.map_source hx) (hf (e.symm (e x)))
  change ρ (e x) * D.laplacian f (e.symm (e x)) = δ (e x) at h
  simpa only [e.left_inv hx, mul_comm] using h
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qy M] [T3Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ}
theorem yZY
    (hL : an6 F T iE) (akk : aKl F T iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (p : M) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    ∃ q : M, (∀ y : M, aat F T p q τ ≤ aat F T p y τ) ∧
      aat F T p q τ ≤ (n : ℝ) / 2 := by
  obtain ⟨G⟩ := akk.euq p
  obtain ⟨hcont, cka⟩ := y3B hL G akk ko acn
  exact y3z hL G akk (hτ.trans hmax)
    hT ko acn hcont cka hτ hmax
end PoincareMT.abG
end
section
noncomputable section
open Set
open scoped Manifold ContDiff
namespace PoincareMT
def bY.cCS
    {n : ℕ} {N : Type*} [Qc N]
    [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
    (F : bY n N (Iio 0)) (Q : ℝ) (hQ : 0 < Q) (t₀ : ℝ) :
    bY n N (Iio (-t₀ * Q)) :=
  F.cmV Q hQ t₀
    (fun s hs => by
      have h := (div_lt_iff₀ hQ).mpr hs
      change t₀ + s / Q < 0
      linarith)
    ordConnected_Iio ⟨-t₀ * Q - 2, by simp, -t₀ * Q - 1, by simp, by linarith⟩
end PoincareMT
end
end
section
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J K : Set ℝ}
  (F : bY n M J) (c : ℝ) (hc : 0 < c) (τ : ℝ)
  (hKJ : Set.MapsTo (fun s : ℝ ↦ τ + s / c) K J)
  (hK : K.OrdConnected) (hne : K.Nontrivial)
theorem yK5 (s : ℝ) (x : M) (u v : Qb (𝓡 n) x) :
    ((F.cmV c hc τ hKJ hK hne).connection s).e4 x u v =
      (F.connection (τ + s / c)).e4 x u v :=
  dj1 _ _ c hc x u v
theorem dDK (s : ℝ) (x : M) :
    ((F.cmV c hc τ hKJ hK hne).connection s).aF x =
      c⁻¹ * (F.connection (τ + s / c)).aF x :=
  bnW _ _ c hc x
theorem cJk (s : ℝ) (x : M)
    (h : (F.connection (τ + s / c)).aaO x) :
    ((F.cmV c hc τ hKJ hK hne).connection s).aaO x :=
  jL1 _ _ c hc x h
theorem dDO [T3Space M] (s : ℝ)
    (h : mC (F.metric (τ + s / c))) :
    mC ((F.cmV c hc τ hKJ hK hne).metric s) :=
  cj3 _ c hc h
end PoincareMT.bY
namespace PoincareMT.bY
end PoincareMT.bY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure avd (n : ℕ) : Prop where
  rescale : ∀ (X : Type u) [Qc X]
    (A : apE n X) (R : GeneralizedFlowCarrierConclusion A)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ), Nonempty (p7o R Q hQ a)
  bkE : ∀ (M N : Type u) [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [Qc N] [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
    [T3Space M] [Qo M] [Qx M]
    [T3Space N] [Qo N] [Qx N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ), 0 < Q →
    ame g h f Q → aI5 g h f Q
  yKW : ∀ (M N : Type) [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [Qc N] [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
    [T3Space M] [Qo M] [Qx M]
    [T3Space N] [Qo N] [Qx N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ), 0 < Q →
    ame g h f Q → aI5 g h f Q
  a4h : ∀ (M : Type u) [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    (I : mO) (F : bY n M I.domain) (Q : ℝ) (hQ : 0 < Q) (a : ℝ),
    Nonempty (bIN F Q hQ a)
  yKX : ∀ (M : Type u) [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M] [Nonempty M]
    (I : mO) (F : bY n M I.domain) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (R : bIN F Q hQ a)
    (source : asF F.metric I)
    (target : asF R.flow.metric (alD Q hQ a I)),
    Nonempty (p7p R source target)
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem dNi
    {X : (x : M) → Qb (𝓡 n) x}
    (hX : Qw (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X)) (x : M) :
    ∃ (V : Set M) (δ : ℝ) (Φ : ℝ × M → M),
      IsOpen V ∧ x ∈ V ∧ 0 < δ ∧
      Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ (Ioo (-δ) δ ×ˢ V) ∧
      (∀ y ∈ V, Φ (0, y) = y) ∧
      ∀ y ∈ V, IsMIntegralCurveOn (I := 𝓡 n) (fun t => Φ (t, y)) X (Ioo (-δ) δ) := by
  let E := Qa ℝ (Fin n)
  let c := extChartAt (𝓡 n) x
  have lC : Qg (𝓡 n) (𝓡 n) ∞ c c.source := by
    simpa only [c, extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓡 n) (x := x) (n := ∞))
  have hc (y : M) (hy : y ∈ c.source) : Qj (𝓡 n) (𝓡 n) ∞ c y :=
    lC.contMDiffAt (extChartAt_source_mem_nhds' hy)
  have hci (z : E) (hz : z ∈ c.target) : Qj (𝓡 n) (𝓡 n) ∞ c.symm z :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hz).contMDiffAt
      (extChartAt_target_mem_nhds' hz)
  let F : E → E := fun z => mfderiv (𝓡 n) (𝓡 n) c (c.symm z) (X (c.symm z))
  have hF : Qh ℝ ∞ F c.target := by
    intro z hz
    have hd := ((hc _ (c.map_target hz)).mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
      (hX _) (hc _ (c.map_target hz))
    have hs := (contMDiff_snd_tangentBundle_modelSpace E (𝓡 n)).contMDiffAt.comp _ hd
    exact (contMDiffAt_iff_contDiffAt.mp (hs.comp z (hci z hz))).contDiffWithinAt
  have hpush (z : E) (hz : z ∈ c.target) :
      mfderiv (𝓡 n) (𝓡 n) c.symm z (F z) = X (c.symm z) := by
    have h := congrArg (fun L => L (X (c.symm z)))
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 n)
        (c.map_target hz))
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
      ContinuousLinearMap.comp_apply] at h
    change mfderiv (𝓡 n) (𝓡 n) c.symm (c (c.symm z)) (F z) = X (c.symm z) at h
    have hz' : c (c.symm z) = z := c.right_inv hz
    rw [hz'] at h
    exact h
  obtain ⟨B, δ, q, hB, hxB, hBc, hδ, hq, hq0, hqmem, bZu⟩ :=
    Poincare.ODE.aOT.dNi (isOpen_extChartAt_target x) hF
      (mem_extChartAt_target x)
  let V := c.source ∩ c ⁻¹' B
  have hV : IsOpen V :=
    lC.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_source x) hB
  let Φ : ℝ × M → M := fun p => c.symm (q (c p.2, p.1))
  have hΦ : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ (Ioo (-δ) δ ×ˢ V) := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    have hp : Qj (𝓘(ℝ, ℝ).prod (𝓡 n))
        ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × M => (c p.2, p.1)) (t, y) :=
      ((hc y hy.1).comp (t, y) contMDiffAt_snd).prodMk contMDiffAt_fst
    have hqm : Qj ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞ q (c y, t) := by
      have hqd := hq.contDiffAt ((hB.prod isOpen_Ioo).mem_nhds
        (show (c y, t) ∈ B ×ˢ Ioo (-δ) δ from ⟨hy.2, ht⟩))
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hqd.contMDiffAt
    exact ((hci _ (hqmem _ hy.2 t ht)).comp (t, y) (hqm.comp (t, y) hp)).contMDiffWithinAt
  refine ⟨V, δ, Φ, hV, ⟨mem_extChartAt_source x, hxB⟩, hδ, hΦ, ?_, ?_⟩
  · intro y hy
    change c.symm (q (c y, 0)) = y
    rw [hq0 _ hy.2, c.left_inv hy.1]
  · intro y hy t ht
    have hd := ((hci _ (hqmem _ hy.2 t ht)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      (bZu _ hy.2 t ht).hasFDerivAt.hasMFDerivAt
    apply HasMFDerivAt.hasMFDerivWithinAt
    apply hd.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro a
    change ℝ at a
    change mfderiv (𝓡 n) (𝓡 n) c.symm (q (c y, t)) (a • F (q (c y, t))) =
      a • X (c.symm (q (c y, t)))
    rw [map_smul, hpush _ (hqmem _ hy.2 t ht)]
end Poincare.Manifold
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem zcR (D : aO g) {f : M → ℝ}
    (hf : Qw (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {γ : ℝ → M} {t : ℝ}
    (hγ : IsMIntegralCurveAt (I := 𝓡 n) γ (D.gradient f) t) :
    Qi (fun s => g.inner (γ s) (D.gradient f (γ s)) (D.gradient f (γ s)))
      (2 * D.k8 f (γ t) (D.gradient f (γ t)) (D.gradient f (γ t))) t := by
  have hq : Qw (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => g.inner x (D.gradient f x) (D.gradient f x)) :=
    g.bBL hf hf
  have hd := (((hq (γ t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    hγ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  change Qi _
    (mvfderiv (𝓡 n) (fun x => g.inner x (D.gradient f x) (D.gradient f x))
      (γ t) ((1 : ℝ) • D.gradient f (γ t))) t at hd
  simpa only [one_smul, D.emE (hf (γ t)), Function.comp_def] using hd
theorem zcS (D : aO g) {f : M → ℝ}
    (hf : Qw (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {C : ℝ}
    (aze : ∀ x : M, ∀ v : Qb (𝓡 n) x,
      |D.k8 f x v v| ≤ C * g.inner x v v)
    {γ : ℝ → M} {a : ℝ} (ha : 0 < a)
    (amZ : IsMIntegralCurveOn (I := 𝓡 n) γ (D.gradient f) (Ioo (-a) a))
    {t : ℝ} (ht : t ∈ Ioo (-a) a) :
    g.inner (γ t) (D.gradient f (γ t)) (D.gradient f (γ t)) ≤
      g.inner (γ 0) (D.gradient f (γ 0)) (D.gradient f (γ 0)) *
        Real.exp (2 * C * |t|) := by
  let q : ℝ → ℝ := fun s => g.inner (γ s) (D.gradient f (γ s)) (D.gradient f (γ s))
  let q' : ℝ → ℝ := fun s =>
    2 * D.k8 f (γ s) (D.gradient f (γ s)) (D.gradient f (γ s))
  have hq (s : ℝ) : 0 ≤ q s := by
    by_cases h : D.gradient f (γ s) = 0
    · simp [q, h]
    · exact (g.pos _ _ h).le
  have h0 : (0 : ℝ) ∈ Ioo (-a) a := ⟨by linarith, ha⟩
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : s * t ∈ Ioo (-a) a :=
    (convex_Ioo (-a) a).smul_mem_of_zero_mem h0 ht hs
  have hderiv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Qi (fun r => q (r * t)) (q' (s * t) * t) s := by
    simpa only [Function.comp_def, id_eq, one_mul] using
      (D.zcR hf
      (amZ.isMIntegralCurveAt (isOpen_Ioo.mem_nhds (hmem s hs)))).comp s
        ((hasDerivAt_id s).mul_const t)
  have hcont : Qf (fun s => q (s * t)) (Icc (0 : ℝ) 1) :=
    fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
  have hbound (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      ‖q' (s * t) * t‖ ≤ (2 * C * |t|) * ‖q (s * t)‖ + 0 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hq _), add_zero]
    calc
      |q' (s * t) * t| = 2 *
          |D.k8 f (γ (s * t)) (D.gradient f (γ (s * t)))
            (D.gradient f (γ (s * t)))| * |t| := by
        simp [q', abs_mul]
      _ ≤ 2 * (C * q (s * t)) * |t| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (aze _ _) (by norm_num))
          (abs_nonneg _)
      _ = (2 * C * |t|) * q (s * t) := by ring
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hcont
    (fun s hs => (hderiv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (δ := q 0) (K := 2 * C * |t|) (ε := 0)
    (by simp [Real.norm_eq_abs, abs_of_nonneg (hq 0)]) hbound 1 (by simp)
  simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (hq t), sub_zero,
    gronwallBound_ε0, mul_one] using h
theorem qhy (D : aO g) {f : M → ℝ}
    (hf : Qw (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {C : ℝ} (hC : 0 ≤ C)
    (aze : ∀ x : M, ∀ v : Qb (𝓡 n) x,
      |D.k8 f x v v| ≤ C * g.inner x v v)
    {γ : ℝ → M} {a A : ℝ} (ha : 0 < a) (haA : a ≤ A)
    (amZ : IsMIntegralCurveOn (I := 𝓡 n) γ (D.gradient f) (Ioo (-a) a))
    {t : ℝ} (ht : t ∈ Ioo (-a) a) :
    g.cV (γ t) (D.gradient f (γ t)) ≤
      g.inner (γ 0) (D.gradient f (γ 0)) (D.gradient f (γ 0)) *
        Real.exp (2 * C * A) + 1 := by
  let q : M → ℝ := fun x => g.inner x (D.gradient f x) (D.gradient f x)
  have hq (x : M) : 0 ≤ q x := by
    by_cases h : D.gradient f x = 0
    · simp [q, h]
    · exact (g.pos _ _ h).le
  have htA : |t| ≤ A := (abs_lt.mpr ht).le.trans haA
  have zQ : q (γ t) ≤ q (γ 0) * Real.exp (2 * C * A) :=
    (D.zcS hf aze ha amZ ht).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left htA (mul_nonneg (by norm_num) hC))) (hq _))
  change Real.sqrt (q (γ t)) ≤ q (γ 0) * Real.exp (2 * C * A) + 1
  have hB : 0 ≤ q (γ 0) * Real.exp (2 * C * A) :=
    mul_nonneg (hq _) (Real.exp_pos _).le
  exact (Real.sqrt_le_iff).mpr ⟨by linarith,
    by nlinarith [sq_nonneg (q (γ 0) * Real.exp (2 * C * A))]⟩
theorem zcT (D : aO g) {f : M → ℝ}
    (hf : Qw (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {C : ℝ} (hC : 0 ≤ C)
    (aze : ∀ x : M, ∀ v : Qb (𝓡 n) x,
      |D.k8 f x v v| ≤ C * g.inner x v v)
    {γ : ℝ → M} {a A : ℝ} (ha : 0 < a) (haA : a ≤ A)
    (hγ : Qg 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Ioo (-a) a))
    (amZ : IsMIntegralCurveOn (I := 𝓡 n) γ (D.gradient f) (Ioo (-a) a))
    {t : ℝ} (ht : t ∈ Ioo (-a) a) :
    g.edist (γ 0) (γ t) ≤ ENNReal.ofReal (A *
      (g.inner (γ 0) (D.gradient f (γ 0)) (D.gradient f (γ 0)) *
        Real.exp (2 * C * A) + 1)) := by
  let B := g.inner (γ 0) (D.gradient f (γ 0)) (D.gradient f (γ 0)) *
    Real.exp (2 * C * A) + 1
  have h0 : (0 : ℝ) ∈ Ioo (-a) a := ⟨by linarith, ha⟩
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans
    (D.qhy hf hC aze ha haA amZ h0)
  have oM (s : ℝ) (hs : s ∈ Ioo (-a) a) :
      g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) ≤ B := by
    rw [(amZ.isMIntegralCurveAt (isOpen_Ioo.mem_nhds hs)).hasMFDerivAt.mfderiv]
    change g.cV (γ s) ((1 : ℝ) • D.gradient f (γ s)) ≤ B
    rw [one_smul]
    exact D.qhy hf hC aze ha haA amZ hs
  rcases le_total 0 t with ht0 | ht0
  · have hsub : Icc 0 t ⊆ Ioo (-a) a := fun s hs =>
      ⟨h0.1.trans_le hs.1, hs.2.trans_lt ht.2⟩
    apply (g.em5 isOpen_Ioo hγ ht0 hsub
      (fun s hs => oM s (hsub hs))).trans
    apply ENNReal.ofReal_le_ofReal
    dsimp only [B] at *
    nlinarith [ht.2.trans_le haA]
  · have hsub : Icc t 0 ⊆ Ioo (-a) a := fun s hs =>
      ⟨ht.1.trans_le hs.1, hs.2.trans_lt h0.2⟩
    have hsym : g.edist (γ 0) (γ t) = g.edist (γ t) (γ 0) := by
      let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      exact Manifold.riemannianEDist_comm
    rw [hsym]
    apply (g.em5 isOpen_Ioo hγ ht0 hsub
      (fun s hs => oM s (hsub hs))).trans
    apply ENNReal.ofReal_le_ofReal
    dsimp only [B] at *
    nlinarith [ht.1]
theorem zcU [T3Space M]
    (D : aO g) (hc : mC g) {f : M → ℝ}
    (hf : Qw (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {C : ℝ} (hC : 0 ≤ C)
    (aze : ∀ x : M, ∀ v : Qb (𝓡 n) x,
      |D.k8 f x v v| ≤ C * g.inner x v v) (x : M) (A : ℝ) :
    ∃ K : Set M, Ql K ∧ ∀ (a : ℝ), 0 < a → a ≤ A →
      ∀ (γ : ℝ → M), γ 0 = x →
        Qg 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Ioo (-a) a) →
        IsMIntegralCurveOn (I := 𝓡 n) γ (D.gradient f) (Ioo (-a) a) →
        ∀ t ∈ Ioo (-a) a, γ t ∈ K := by
  let R := A * (g.inner x (D.gradient f x) (D.gradient f x) *
    Real.exp (2 * C * A) + 1)
  refine ⟨{y | g.edist x y ≤ ENNReal.ofReal R},
    g.aEl hc x R, ?_⟩
  intro a ha haA γ h0 hγ amZ t ht
  subst x
  exact D.zcT hf hC aze ha haA hγ amZ ht
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.apL
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qo M] [Qx M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qy M]
  {S : akq n M}
theorem zdA (G : apL S)
    (eWD : ∀ x : M, ∀ u v : Qb (𝓡 n) x,
      S.connection.e4 x u v = (1 / 2 : ℝ) * S.metric.inner x u v)
    (t : ℝ) (ht : t < 0) (x : M) (u v : Qb (𝓡 n) x) :
    (G.flow.metric t).inner x u v = (-t) * S.metric.inner x u v := by
  have hder (s : ℝ) (hs : s < 0) :
      Qi (fun r => (G.flow.metric r).inner x u v)
        ((G.flow.metric s).inner x u v / s) s := by
    obtain ⟨H⟩ := G.ccu s hs
    have habs : 0 < |s| := abs_pos.mpr hs.ne
    let Ds := asA S.metric S.connection |s| habs
    have hR := (G.flow.connection s).bgB Ds
      isOpen_univ H.map.contMDiff.contMDiffOn
      (fun y _ a b => by simpa only [a0l] using H.inner_eq y a b)
      (Set.mem_univ x) u v
    rw [dj1, eWD] at hR
    have aB6 : -2 * (G.flow.connection s).e4 x u v =
        (G.flow.metric s).inner x u v / s := by
      rw [hR, H.inner_eq]
      simp only [abs_of_neg hs]
      field_simp [hs.ne]
    rw [← aB6]
    exact (G.flow.equation s hs x u v).hasDerivAt (isOpen_Iio.mem_nhds hs)
  have hquot (s : ℝ) (hs : s < 0) :
      Qi (fun r => (G.flow.metric r).inner x u v / r) 0 s := by
    have hd := (hder s hs).div (hasDerivAt_id s) hs.ne
    convert hd using 1 <;> first | rfl | simp [hs.ne]
  have heq := isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio (0 : ℝ)).isPreconnected
    (fun s hs => (hquot s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hquot s hs).deriv) ht (by norm_num : (-1 : ℝ) < 0)
  rw [G.drH] at heq
  have hmul := (div_eq_iff ht.ne).mp heq
  simpa only [div_neg, div_one, neg_mul, mul_neg, mul_comm] using hmul
end PoincareMT.apL
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {J : Set ℝ}
private noncomputable def mm9 : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective ![1, 2, 0, 3, 4] (by decide)
private lemma zjg (D : aO g)
    {S T : r6 n M 2}
    (hS : vX S) (hT : vX T) :
    D.j7 (tensorProduct S T) = fun x v =>
      tensorProduct (D.j7 S) T x v +
      tensorProduct S (D.j7 T) x (v ∘ mm9) := by
  funext x v
  have hv : v = Fin.cons (v 0) (fun i : Fin 4 => v i.succ) := by
    ext i
    fin_cases i <;> rfl
  conv_lhs => rw [hv]
  rw [D.cO7 hS hT]
  simp only [tensorProduct]
  congr 2 <;> congr 1 <;> ext i <;> fin_cases i <;> rfl
lemma aO.zjh
    (D : aO g) {S T : r6 n M 2}
    (hS : vX S) (hT : vX T)
    (hDS : vX (D.j7 S))
    (hDT : vX (D.j7 T))
    (x : M) (a b c d : Qb (𝓡 n) x) :
    D.agS (tensorProduct S T) x ![a,b,c,d] =
      D.agS S x ![a,b] * T x ![c,d] +
      S x ![a,b] * D.agS T x ![c,d] +
      2 * ∑ i, D.j7 S x ![g.orthonormalBasis x i,a,b] *
        D.j7 T x ![g.orthonormalBasis x i,c,d] := by
  have kJ (u w : Qb (𝓡 n) x) :
      D.aaC (tensorProduct S T) 2 x ![u,w,a,b,c,d] =
        D.aaC S 2 x ![u,w,a,b] * T x ![c,d] +
        D.j7 S x ![w,a,b] *
          D.j7 T x ![u,c,d] +
        (D.j7 S x ![u,a,b] *
          D.j7 T x ![w,c,d] +
        S x ![a,b] * D.aaC T 2 x ![u,w,c,d]) := by
    simp only [aO.aaC]
    rw [zjg D hS hT,
      D.crw (bHX hDS hT)
        ((bHX hS hDT).perm mm9)]
    dsimp only
    rw [D.bpY]
    have hv : Fin.cons (![u,w,a,b,c,d] 0)
        (fun i => ![u,w,a,b,c,d] (mm9 i).succ) = ![u,a,b,w,c,d] := by
      ext i
      fin_cases i <;> rfl
    rw [hv]
    have h₁ := D.cO7 hDS hT x u ![w,a,b,c,d]
    have h₂ := D.cO7 hS hDT x u ![a,b,w,c,d]
    simp only [Matrix.Fin.cons_vecCons] at h₁ h₂
    rw [h₁, h₂]
    congr 2 <;> congr 1 <;> congr 1 <;> ext i <;> fin_cases i <;> rfl
  simp only [aO.agS, Matrix.Fin.cons_vecCons]
  simp_rw [kJ]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring
lemma bY.zji
    (F : bY n M J) {S T : ℝ → r6 n M 2} {t : ℝ}
    (hS : vX (S t)) (hT : vX (T t))
    (hDS : vX ((F.connection t).j7 (S t)))
    (hDT : vX ((F.connection t).j7 (T t)))
    (hSt : ∀ y z, Ja ℝ (fun s => S s y z) t)
    (hTt : ∀ y z, Ja ℝ (fun s => T s y z) t)
    (x : M) (a b c d : Qb (𝓡 n) x) :
    F.aIL (fun s => tensorProduct (S s) (T s)) t x ![a,b,c,d] =
      F.aIL S t x ![a,b] * T t x ![c,d] +
      S t x ![a,b] * F.aIL T t x ![c,d] -
      2 * ∑ i, (F.connection t).j7 (S t) x
        ![(F.metric t).orthonormalBasis x i,a,b] *
        (F.connection t).j7 (T t) x
          ![(F.metric t).orthonormalBasis x i,c,d] := by
  have hp (s : ℝ) : tensorProduct (S s) (T s) x ![a,b,c,d] =
      S s x ![a,b] * T s x ![c,d] := by
    unfold tensorProduct
    congr 1 <;> congr 1 <;> ext i <;> fin_cases i <;> rfl
  have ha := (F.connection t).qjB (S t) (T t) x ![a,b,c,d]
  have hv₁ : (fun i : Fin 2 => ![a,b,c,d] (Fin.castAdd 2 i)) = ![a,b] := by
    ext i; fin_cases i <;> rfl
  have hv₂ : (fun i : Fin 2 => ![a,b,c,d] (Fin.natAdd 2 i)) = ![c,d] := by
    ext i; fin_cases i <;> rfl
  rw [hv₁, hv₂] at ha
  simp only [bY.aIL, hp, deriv_fun_mul (hSt _ _) (hTt _ _), ha,
    aO.zjh _ hS hT hDS hDT]
  ring
lemma bY.zjj
    (hC : kD.{u}) (F : bY n M J)
    {T W : ℝ → r6 n M 2} {t : ℝ} (ht : t ∈ interior J)
    (hT : ∀ s, vX (T s))
    (hW : ∀ (y : M) (z : Fin 2 → Qb (𝓡 n) y),
      Qi (fun s => T s y z) (W t y z) t) (x : M) :
    deriv (fun s => ∑ i, T s x ![(F.metric s).orthonormalBasis x i,
      (F.metric s).orthonormalBasis x i]) t -
      (F.connection t).laplacian (fun y => ∑ i,
        T t y ![(F.metric t).orthonormalBasis y i, (F.metric t).orthonormalBasis y i]) x =
      ∑ i, F.aIL T t x ![(F.metric t).orthonormalBasis x i,
        (F.metric t).orthonormalBasis x i] := by
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  have hD := hC.acO n M (F.metric t) D
  have htime := (F.dQH ht x hT (hW x) (Fin.elim0)).deriv
  have ab7 := D.oc0 (hT t)
    (hD.2.2.1 _ _ (hT t)) x
  have aWX (a c : Qb (𝓡 n) x) : Fin.cons a (Fin.cons c Fin.elim0) = ![a,c] := by
    ext i; fin_cases i <;> rfl
  simp only [RiemannianMetric.ak7, aWX] at htime
  rw [htime, ← ab7]
  simp only [bY.aIL, (hW _ _).deriv,
    aO.jyR, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  change (∑ i, W t x ![b i,b i]) +
      2 * (∑ i, ∑ j, D.e4 x (b i) (b j) * T t x ![b i,b j]) - _ = _
  have hs : (∑ i, ∑ j, D.e4 x (b i) (b j) * T t x ![b j,b i]) =
      ∑ i, ∑ j, D.e4 x (b i) (b j) * T t x ![b i,b j] := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [(hD.2.2.2.1 x (b j) (b i) (b i) (b j)).2.2.2]
  dsimp only [D, b] at hs
  rw [hs]
  ring
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem zen
    (D : aO g) (hD : D.adt)
    (yZ : ∀ x, D.aaO x)
    (hnot : ¬ ∀ x : M, ∀ v : Qb (𝓡 3) x, v ≠ 0 →
      0 < D.e4 x v v) :
    ∃ (x : M) (v w : Qb (𝓡 3) x),
      g.inner x v v = 1 ∧ g.inner x w w = 1 ∧ g.inner x v w = 0 ∧
        D.jW x v w v w = 0 := by
  push Not at hnot
  obtain ⟨x, v, hv, m5⟩ := hnot
  have hzero : D.e4 x v v = 0 :=
    le_antisymm m5 (D.aH9 hD x
      (yZ x) v).1
  have kq := bY.Splitting.fiK
    D hD x (fun u w => D.aLF
      x (yZ x) u w) hzero
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 3) x) := by
    unfold TangentSpace
    infer_instance
  let u := (‖v‖⁻¹ : ℝ) • v
  have hu : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq]
    have hn : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
    rw [hn, one_pow]
  have hframe : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ => u)) := by
    apply orthonormal_iff_ite.mpr
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i = 0 := hi
    have hj' : j = 0 := hj
    subst i
    subst j
    simpa using hu
  obtain ⟨b, hb⟩ := hframe.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ (TangentSpace (𝓡 3) x) = Fintype.card (Fin 3) from
      finrank_euclideanSpace_fin)
  have hb0 : b 0 = u := hb 0 (by simp)
  refine ⟨x, b 0, b 1, ?_, ?_, ?_, ?_⟩
  · exact b.inner_eq_ite 0 0
  · exact b.inner_eq_ite 1 1
  · exact b.inner_eq_ite 0 1
  · rw [hb0]
    simp only [u, D.bnX, kq, mul_zero]
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.bY
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {J : Set ℝ}
theorem zkT
    (F : bY 2 M J) {t : ℝ} (ht : t ∈ interior J)
    (f : Qa ℝ (Fin 2) → M) (x : Qa ℝ (Fin 2))
    (hi : Function.Injective (mfderiv (𝓡 2) (𝓡 2) f x)) :
    Qi (fun s => (F.metric s).zR f x)
      (-(F.connection t).aF (f x) *
        (F.metric t).zR f x) t := by
  classical
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let v := fun i => mfderiv (𝓡 2) (𝓡 2) f x (b i)
  let G := fun s => Matrix.of (fun i j => (F.metric s).inner (f x) (v i) (v j))
  let R := (F.connection t).aF (f x)
  have hpos : 0 < (G t).det := by
    let : Bundle.RiemannianBundle (Qb (𝓡 2) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    exact (Matrix.posDef_gram_of_linearIndependent
      (b.toBasis.linearIndependent.map' (mfderiv (𝓡 2) (𝓡 2) f x).toLinearMap
        (LinearMap.ker_eq_bot.mpr hi))).det_pos
  have hG (i j : Fin 2) : Qi (fun s => G s i j) ((-R • G t) i j) t := by
    have h := (F.equation t (interior_subset ht) (f x) (v i) (v j)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)
    rw [(F.connection t).dcv] at h
    convert h using 1 <;> first | rfl | (dsimp [G, R]; ring)
  have hd := Poincare.Matrix.phQ G (-R • G t) t hG hpos
  have htrace : Matrix.trace ((G t)⁻¹ * (-R • G t)) = -2 * R := by
    rw [Matrix.mul_smul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos.ne'), Matrix.trace_smul,
      Matrix.trace_one]
    norm_num
    ring
  rw [htrace] at hd
  change Qi (fun s => Real.sqrt (G s).det) (-R * Real.sqrt (G t).det) t
  exact hd.congr_deriv (by ring)
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private lemma zk9 (g : RiemannianMetric n M)
    {Z : (x : M) → Qb (𝓡 n) x} {x : M}
    (hZ : Qj (𝓡 n) ((𝓡 n).prod
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] ℝ)) 1
      (fun y => TotalSpace.mk' (Qa ℝ (Fin n) →L[ℝ] ℝ) y
        (g.inner y (Z y))) x) :
    Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) 1
      (T% Z) x := by
  let E := Qa ℝ (Fin n)
  let V := Qb (𝓡 n) (M := M)
  let e := trivializationAt E V x
  let e' := trivializationAt (E →L[ℝ] ℝ) (fun y => V y →L[ℝ] ℝ) x
  let G (y : M) := ContinuousLinearMap.inCoordinates E V (E →L[ℝ] ℝ)
    (fun y => V y →L[ℝ] ℝ) x y x y (g.inner y)
  have hG : Qj (𝓡 n) 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] ℝ)) ∞ G x :=
    (contMDiffAt_hom_bundle _).mp (g.contMDiff x) |>.2
  have apS (y : M) (hy : y ∈ e.baseSet) (hy' : y ∈ e'.baseSet) :
      (G y).IsInvertible := by
    dsimp only [G]
    rw [ContinuousLinearMap.inCoordinates_eq hy hy']
    exact ContinuousLinearMap.isInvertible_equiv.comp
      ((g.akx y).comp ContinuousLinearMap.isInvertible_equiv)
  have hi := (apS x (FiberBundle.mem_baseSet_trivializationAt E V x)
    (FiberBundle.mem_baseSet_trivializationAt (E →L[ℝ] ℝ)
      (fun y => V y →L[ℝ] ℝ) x)).contDiffAt_map_inverse (n := 1)
  have hinv := hi.contMDiffAt.comp x (hG.of_le (by simp))
  have jU := (contMDiffAt_totalSpace.mp hZ).2
  have akj := hinv.clm_apply jU
  rw [contMDiffAt_section]
  apply akj.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E V x),
    e'.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt (E →L[ℝ] ℝ)
        (fun y => V y →L[ℝ] ℝ) x)] with y hy hy'
  change (e ⟨y, Z y⟩).2 = (G y).inverse ((e' ⟨y, g.inner y (Z y)⟩).2)
  symm
  apply (apS y hy hy').inverse_apply_eq.mpr
  symm
  dsimp only [G]
  rw [ContinuousLinearMap.inCoordinates_eq hy hy']
  change (e'.continuousLinearEquivAt ℝ y hy')
    (g.inner y ((e.continuousLinearEquivAt ℝ y hy).symm
      ((e.continuousLinearEquivAt ℝ y hy) (Z y)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl
namespace aO
variable {g : RiemannianMetric n M}
theorem iF8 (D : aO g)
    {f : M → ℝ} {x : M} (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) 2 f x) :
    Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) 1
      (T% (D.gradient f)) x := by
  apply zk9 g
  have heq (y : M) : g.inner y (D.gradient f y) = mvfderiv (𝓡 n) f y := by
    ext v
    exact D.aha f y v
  simp_rw [heq]
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  convert hf.mfderiv_const (m := 1) (by norm_num) using 1
  funext y
  simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates, mvfderiv,
    NormedSpace.fromTangentSpace]
  rfl
theorem j4h (D : aO g)
    {f : M → ℝ} {x : M} (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) 2 f x)
    (u v : Qb (𝓡 n) x) :
    D.k8 f x u v = g.inner x (D.connection (D.gradient f) x u) v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := D.a7t.mvfderiv_inner_eq
    (FiberBundle.extend (Qa ℝ (Fin n)) u)
    ((D.iF8 hf).mdifferentiableAt (by norm_num))
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) v)
  change mvfderiv (𝓡 n)
    (fun y => g.inner y (D.gradient f y)
      (FiberBundle.extend (Qa ℝ (Fin n)) v y)) x
        (FiberBundle.extend (Qa ℝ (Fin n)) u x) =
      g.inner x (D.connection (D.gradient f) x
        (FiberBundle.extend (Qa ℝ (Fin n)) u x))
        (FiberBundle.extend (Qa ℝ (Fin n)) v x) +
      g.inner x (D.gradient f x)
        (D.connection (FiberBundle.extend (Qa ℝ (Fin n)) v) x
          (FiberBundle.extend (Qa ℝ (Fin n)) u x)) at h
  simp only [D.aha, FiberBundle.extend_apply_self] at h
  simpa only [k8, axg, FiberBundle.extend_apply_self] using
    sub_eq_iff_eq_add.mpr h
theorem qh6 (D : aO g)
    {f : M → ℝ} {x : M} (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) 2 f x)
    (v : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x v =
      2 * D.k8 f x v (D.gradient f x) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have oR := (D.iF8 hf).mdifferentiableAt (by norm_num)
  have h := D.a7t.mvfderiv_inner_eq
    (FiberBundle.extend (Qa ℝ (Fin n)) v) oR oR
  change mvfderiv (𝓡 n) (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x
    (FiberBundle.extend (Qa ℝ (Fin n)) v x) =
      g.inner x (D.connection (D.gradient f) x
        (FiberBundle.extend (Qa ℝ (Fin n)) v x)) (D.gradient f x) +
      g.inner x (D.gradient f x) (D.connection (D.gradient f) x
        (FiberBundle.extend (Qa ℝ (Fin n)) v x)) at h
  simp only [FiberBundle.extend_apply_self] at h
  rw [D.j4h hf]
  rw [g.symm x (D.gradient f x)] at h
  linarith
end aO
namespace akq
end akq
namespace akq
end akq
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bY
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
theorem zjN
    (F : bY 2 M (Set.Iio 0))
    (hR : ∀ t : ℝ, t < 0 → ∀ x : M, (F.connection t).aF x = -1 / t)
    (t : ℝ) (ht : t < 0) (x : M) (u v : Qb (𝓡 2) x) :
    (F.metric t).inner x u v = -t * (F.metric (-1)).inner x u v := by
  have hg (s : ℝ) (hs : s < 0) :
      Qi (fun z => (F.metric z).inner x u v)
        ((F.metric s).inner x u v / s) s := by
    have h := (F.equation s hs x u v).hasDerivAt (isOpen_Iio.mem_nhds hs)
    have hc : -2 * (F.connection s).e4 x u v = (F.metric s).inner x u v / s := by
      rw [(F.connection s).dcv, hR s hs]
      ring
    rw [hc] at h
    exact h
  have hq (s : ℝ) (hs : s < 0) :
      Qi (fun z => (F.metric z).inner x u v / (-z)) 0 s := by
    have hs0 : s ≠ 0 := ne_of_lt hs
    have h := (hg s hs).div (hasDerivAt_id s).neg (neg_ne_zero.mpr hs0)
    have hc : ((F.metric s).inner x u v / s * (-s) -
        (F.metric s).inner x u v * (-1)) / (-s) ^ 2 = 0 := by
      field_simp
      ring
    simp only [Pi.neg_apply, id_eq] at h
    rw [hc] at h
    exact h
  have heq := isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio (0 : ℝ)).isPreconnected
    (fun s hs => (hq s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hq s hs).deriv) ht (show (-1 : ℝ) ∈ Set.Iio 0 by norm_num)
  norm_num only [neg_neg, div_one] at heq
  have h := (div_eq_iff (neg_ne_zero.mpr (ne_of_lt ht))).mp heq
  simpa only [mul_comm] using h
theorem zjO
    (F : bY 2 M (Set.Iio 0))
    (hR : ∀ t : ℝ, t < 0 → ∀ x : M, (F.connection t).aF x = -1 / t)
    (t : ℝ) (ht : t < 0) :
    Nonempty (bDC (F.metric (-1)) (F.metric t) |t|) := by
  refine ⟨{ map := Diffeomorph.refl (𝓡 2) M ∞, inner_eq := ?_ }⟩
  intro x u v
  simpa only [Diffeomorph.coe_refl, id_eq, mfderiv_id, ContinuousLinearMap.id_apply,
    abs_of_neg ht] using F.zjN hR t ht x u v
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
namespace aO
theorem ezb
    {g : RiemannianMetric 2 M} (D : aO g) (x : M)
    (yZ : D.aaO x) :
    0 ≤ D.aF x := by
  unfold aO.aF aO.e4
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    D.aLF x yZ _ _
theorem mnc {g : RiemannianMetric 2 M}
    (D : aO g) (x : M) (yZ : D.aaO x)
    (aBm : D.iQ x ≠ 0) : 0 < D.aF x := by
  refine lt_of_le_of_ne (D.ezb x yZ) ?_
  intro hzero
  apply aBm
  have hz (u v w z : Qb (𝓡 2) x) :
      D.jW x u v w z = 0 := by
    rw [D.cYp, ← hzero]
    simp
  simp [aO.iQ, hz]
theorem zjM {g : RiemannianMetric 2 M}
    (D : aO g) (f : M → ℝ) (α : ℝ) (hα : 0 < α)
    (yZ : ∀ x : M, D.aaO x)
    (aBm : ∃ x : M, D.iQ x ≠ 0) (A C : ℝ)
    (hA : ∀ x : M, D.aF x * Real.exp (-f x) = A)
    (hC : ∀ x : M, D.aF x +
      g.inner x (g.gradient f x) (g.gradient f x) - α * f x = C) :
    ∃ k : ℝ, 0 < k ∧ ∀ x : M, ∀ v : Qb (𝓡 2) x,
      k * g.inner x v v ≤ D.e4 x v v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨p, hp⟩ := aBm
  have hp := D.mnc p (yZ p) hp
  have agt : 0 < A := by
    rw [← hA p]
    exact mul_pos hp (Real.exp_pos _)
  have hfn (x : M) : -C / α ≤ f x := by
    apply (div_le_iff₀ hα).mpr
    have hn : 0 ≤ g.inner x (g.gradient f x) (g.gradient f x) :=
      show 0 ≤ inner ℝ (g.gradient f x) (g.gradient f x) from real_inner_self_nonneg
    have hR := D.ezb x (yZ x)
    linarith [hC x]
  have hR (x : M) : A * Real.exp (-C / α) ≤ D.aF x := by
    calc
      A * Real.exp (-C / α) ≤ A * Real.exp (f x) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hfn x)) agt.le
      _ = D.aF x := by
        rw [← hA x, mul_assoc, ← Real.exp_add]
        simp
  refine ⟨A * Real.exp (-C / α) / 2, div_pos (mul_pos agt (Real.exp_pos _))
    (by norm_num), fun x v => ?_⟩
  rw [D.dcv]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hR x) (by norm_num))
    (show 0 ≤ inner ℝ v v from real_inner_self_nonneg)
end aO
namespace akq
end akq
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.bY.Splitting
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma o2Q
    (D : aO g) (hD : D.adt)
    (V : (y : M) → Qb (𝓡 n) y) {x : M}
    (hV : Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) x)
    (aag : ∀ᶠ y in 𝓝 x, ∀ w, D.e4 y (V y) w = 0)
    (a w : Qb (𝓡 n) x) :
    D.j7 D.v9 x ![a, V x, w] =
      -D.e4 x (D.connection V x a) w := by
  let W := FiberBundle.extend (Qa ℝ (Fin n)) w
  have hW := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) w
  have heq : (fun y => D.e4 y (V y) (W y)) =ᶠ[𝓝 x] fun _ => 0 :=
    aag.mono fun y hy => hy (W y)
  have h := D.tzv hD.2.1 V W x
    (hV.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp)) a
  simp only [aO.v9, Matrix.cons_val_zero, Matrix.cons_val_one,
    W, FiberBundle.extend_apply_self] at h
  rw [Poincare.aMc heq, mvfderiv_const] at h
  simpa only [zero_apply, aag.self_of_nhds _, sub_zero, zero_sub] using h
theorem vLW
    (D : aO g) (hD : D.adt)
    (V : (y : M) → Qb (𝓡 n) y) {x : M}
    (hV : Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) x)
    (aag : ∀ᶠ y in 𝓝 x, ∀ w, D.e4 y (V y) w = 0)
    (a : Qb (𝓡 n) x) :
    D.j7 (D.j7 D.v9)
        x ![a, a, V x, V x] =
      2 * D.e4 x (D.connection V x a) (D.connection V x a) := by
  have hsym (y : M) (u v : Qb (𝓡 n) y) :
      D.e4 y u v = D.e4 y v u := (hD.2.2.2.1 y u v u v).2.2.2
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) a
  let W : Fin 2 → (y : M) → Qb (𝓡 n) y := fun _ => V
  have k8_zero : D.k8 (fun y => D.e4 y (V y) (V y)) x a a = 0 := by
    rw [D.dMH (aag.mono fun y hy => hy (V y))]
    simp [aO.k8, aO.axg, mvfderiv_const]
  have h := D.odo hD.2.1 W x (fun _ => hV) a a
  dsimp only [W] at h
  simp only [Fin.sum_univ_two, aO.v9,
    Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h
  have vLY : mvfderiv (𝓡 n) (fun y =>
      D.e4 y (D.aiR Y V y) (V y) +
        D.e4 y (V y) (D.aiR Y V y)) x a = 0 := by
    have he : (fun y => D.e4 y (D.aiR Y V y) (V y) +
        D.e4 y (V y) (D.aiR Y V y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [aag] with y hy
      simp only [hsym y _ (V y), hy, add_zero]
    rw [Poincare.aMc he, mvfderiv_const]
    rfl
  have o20 (v z : Qb (𝓡 n) x) :
      Fin.cons a (Function.update (fun _ : Fin 2 => v) 0 z) = ![a, z, v] ∧
        Fin.cons a (Function.update (fun _ : Fin 2 => v) 1 z) = ![a, v, z] := by
    constructor <;> ext i <;> fin_cases i <;> rfl
  rw [(o20 _ _).1, (o20 _ _).2] at h
  have hleft := o2Q D hD V hV aag a
    (D.connection V x a)
  have hright := D.cPG hD x a
    (D.connection V x a) (V x)
  have agG : D.e4 x (D.connection V x (D.connection Y x a)) (V x) +
      D.e4 x (V x) (D.connection V x (D.connection Y x a)) = 0 := by
    simp only [hsym x _ (V x), aag.self_of_nhds, add_zero]
  have heval : Fin.cons a (Fin.cons a (fun _ : Fin 2 => V x)) = ![a, a, V x, V x] := by
    ext i
    fin_cases i <;> rfl
  rw [heval] at h
  rw [k8_zero, vLY, agG, hright, hleft] at h
  linarith
theorem vLZ
    (D : aO g) (hD : D.adt)
    (V : (y : M) → Qb (𝓡 n) y) {x : M}
    (hV : Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) x)
    (aag : ∀ᶠ y in 𝓝 x, ∀ w, D.e4 y (V y) w = 0) :
    D.agS D.v9 x ![V x, V x] =
      2 * ∑ i, D.e4 x (D.connection V x (g.orthonormalBasis x i))
        (D.connection V x (g.orthonormalBasis x i)) := by
  rw [Finset.mul_sum]
  unfold aO.agS
  apply Finset.sum_congr rfl
  intro i _
  exact vLW D hD V hV aag _
theorem jBu
    (hC : ai0.{u}) {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (V : (y : M) → Qb (𝓡 n) y) {x : M}
    (hV : Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) x)
    (aag : ∀ᶠ y in 𝓝 x, (F.connection b).e4 y (V y) (V y) = 0)
    (u w : Qb (𝓡 n) x) :
    (F.connection b).e4 x ((F.connection b).connection V x u) w = 0 := by
  let D := F.connection b
  let g := F.metric b
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hD : D.adt := hC.acO n M g D
  have m5 (t : ℝ) (ht : t ∈ Icc a b) (y : M) (v : Qb (𝓡 n) y) :
      0 ≤ (F.connection t).e4 y v v :=
    Finset.sum_nonneg fun i _ => hsec t ht y v ((F.metric t).orthonormalBasis y i)
  have hn : ∀ᶠ y in 𝓝 x, ∀ z, D.e4 y (V y) z = 0 := by
    filter_upwards [aag] with y hy
    exact dSn D hD y (m5 b hb y) hy
  have hd := hC.e4_evolution n M (Icc a b) F b hb x (V x) (V x)
  have hmin : IsLocalMinOn (fun t => (F.connection t).e4 x (V x) (V x))
      (Icc a b) b := by
    rw [IsLocalMinOn]
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [aag.self_of_nhds] using m5 t ht x (V x)
  have hcone : a - b ∈ posTangentConeAt (Icc a b) b :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a b).segment_subset hb ⟨le_rfl, hab.le⟩)
  have hsign := hmin.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt hcone
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hsign
  have a2z : D.bhf x (V x) (V x) = 0 :=
    o2P D hD x (hsec b hb x)
      aag.self_of_nhds (V x)
  have zQ := vLZ D hD V hV hn
  change 0 ≤ (a - b) * (D.agS D.v9 x ![V x, V x] +
    D.bhf x (V x) (V x)) at hsign
  rw [a2z, add_zero, zQ] at hsign
  have hsum : (∑ i, D.e4 x (D.connection V x (g.orthonormalBasis x i))
      (D.connection V x (g.orthonormalBasis x i))) = 0 := by
    have hnonneg := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      m5 b hb x (D.connection V x (g.orthonormalBasis x i))
    nlinarith
  have hdiag (i) : D.e4 x (D.connection V x (g.orthonormalBasis x i))
      (D.connection V x (g.orthonormalBasis x i)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => m5 b hb x
      (D.connection V x (g.orthonormalBasis x j)))).mp hsum i (Finset.mem_univ i)
  have hbasis (i) : D.e4 x (D.connection V x (g.orthonormalBasis x i)) w = 0 :=
    dSn D hD x (m5 b hb x) (hdiag i) w
  let B := ∑ i, D.a3N x
    (g.orthonormalBasis x i) (g.orthonormalBasis x i)
  have hB (v z : Qb (𝓡 n) x) : B v z = D.e4 x v z := by
    simp [B, aO.e4, LinearMap.sum_apply, g]
  let L := (B.flip w).comp (D.connection V x).toLinearMap
  have hL (v : Qb (𝓡 n) x) : L v = D.e4 x (D.connection V x v) w := by
    change B ((D.connection V x) v) w = _
    exact hB _ _
  have hLb (i) : L (g.orthonormalBasis x i) = 0 := (hL _).trans (hbasis i)
  have hLu : L u = 0 := by
    rw [← (g.orthonormalBasis x).sum_repr' u]
    simp only [map_sum, map_smul, hLb, smul_zero, Finset.sum_const_zero]
  exact (hL u).symm.trans hLu
end PoincareMT.bY.Splitting
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set
universe u
namespace PoincareMT.bY.Splitting
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
omit [Qe (𝓡 n) ∞ M] in
private lemma dA7
    {E G : Type*} [Qk E] [Qq ℝ E]
    [Qk G] [Qq ℝ G] [FiniteDimensional ℝ E]
    {f : ℝ × M → E →L[ℝ] G} {S : Set (ℝ × M)} {p : ℝ × M}
    (hf : ∀ v, Qn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, G) ∞
      (fun q => f q v) S p) :
    Qn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, E →L[ℝ] G) ∞ f S p := by
  let d := Module.finrank ℝ E
  let e₁ : E ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℝ] G)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt p
    (contMDiffWithinAt_pi_space.mpr fun i => hf _)
private lemma lyr
    {J : Set ℝ} {f : ℝ × M → ℝ} {t : ℝ} {x : M} (ht : t ∈ J)
    (hJ : UniqueDiffOn ℝ J)
    (hf : Qn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f
      (J ×ˢ univ) (t, x)) :
    Qn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => derivWithin (fun s => f (s, p.2)) J p.1)
      (J ×ˢ univ) (t, x) := by
  have hc : Qn ((𝓘(ℝ, ℝ).prod (𝓡 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × M) × ℝ => f (p.2, p.1.2))
      ((J ×ˢ univ) ×ˢ J) ((t, x), t) := by
    exact hf.comp_of_eq (contMDiffWithinAt_snd.prodMk
      (contMDiffWithinAt_snd.comp _ contMDiffWithinAt_fst (fun _ _ => mem_univ _)))
      (fun p hp => ⟨hp.2, mem_univ _⟩) rfl
  have hd := hc.mfderivWithin (f := fun p s => f (s, p.2))
    (g := Prod.fst) contMDiffWithinAt_fst
    (show (t, x) ∈ J ×ˢ (univ : Set M) from ⟨ht, mem_univ _⟩)
    (fun p hp => hp.1) (m := ∞) (by simp) hJ.uniqueMDiffOn
  have h := hd.clm_apply (contMDiffWithinAt_const (c := (1 : ℝ)))
  convert h using 1
  funext p
  rw [inTangentCoordinates_model_space]
  simp only [mfderivWithin_eq_fderivWithin, derivWithin]
theorem jGL
    (hab : a < b) (F : bY n M (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) {x : M}
    {X Y : (y : M) → Qb (𝓡 n) y}
    (hX : Qj (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qj (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x) :
    Qn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.connection p.1).e4 p.2 (X p.2) (Y p.2))
      (Icc a b ×ˢ univ) (t, x) := by
  have h := lyr ht (uniqueDiffOn_Icc hab)
    (F.fQX ht hX hY)
  apply (h.div_const (-2 : ℝ)).congr_of_eventuallyEq_of_mem
    (hx := show (t, x) ∈ Icc a b ×ˢ (univ : Set M) from ⟨ht, mem_univ _⟩)
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [(F.equation p.1 hp.1 p.2 (X p.2) (Y p.2)).derivWithin
    (uniqueDiffOn_Icc hab p.1 hp.1)]
  ring
theorem lys
    (hab : a < b) (F : bY n M (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) (x : M) :
    Qn (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) ∞
      (fun p : ℝ × M => ContinuousLinearMap.inCoordinates
        (Qa ℝ (Fin n)) (Qb (𝓡 n))
        (Qa ℝ (Fin n)) (Qb (𝓡 n))
        x p.2 x p.2 (bC2 F p.2 p.1))
      (Icc a b ×ˢ univ) (t, x) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric b).toRiemannianMetric⟩
  let E := Qa ℝ (Fin n)
  let V := Qb (𝓡 n) (M := M)
  let e := trivializationAt E V x
  let e' := trivializationAt (E →L[ℝ] ℝ) (fun y => V y →L[ℝ] ℝ) x
  let G (p : ℝ × M) := ContinuousLinearMap.inCoordinates E V (E →L[ℝ] ℝ)
    (fun y => V y →L[ℝ] ℝ) x p.2 x p.2 ((F.metric p.1).inner p.2)
  let R (p : ℝ × M) := ContinuousLinearMap.inCoordinates E V (E →L[ℝ] ℝ)
    (fun y => V y →L[ℝ] ℝ) x p.2 x p.2 (cmG F p.2 p.1)
  have hG : Qn (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ G (Icc a b ×ˢ univ) (t, x) :=
    (contMDiffWithinAt_hom_bundle _).mp (F.smooth (t, x) ⟨ht, mem_univ _⟩) |>.2
  have hR : Qn (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ R (Icc a b ×ˢ univ) (t, x) := by
    apply dA7
    intro v
    apply dA7
    intro w
    have aaL (z : E) : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
        (fun y => TotalSpace.mk' E y (e.symmL ℝ y z)) x := by
      have hz : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
          (fun y => TotalSpace.mk' E y z) x := by
        rw [contMDiffAt_totalSpace]
        exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := z)⟩
      exact (e.contMDiffAt_symmL (IB := 𝓡 n) (n := ∞)
        (FiberBundle.mem_baseSet_trivializationAt E V x)).clm_bundle_apply hz
    have h := jGL hab F ht (aaL v) (aaL w)
    apply h.congr_of_eventuallyEq_of_mem (hx := ⟨ht, mem_univ x⟩)
    have he' : ∀ᶠ p : ℝ × M in 𝓝[Icc a b ×ˢ univ] (t, x),
        p.2 ∈ e'.baseSet :=
      continuousAt_snd.continuousWithinAt.eventually
        (e'.open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt (E →L[ℝ] ℝ)
            (fun y => V y →L[ℝ] ℝ) x))
    filter_upwards [he', self_mem_nhdsWithin] with p hp hpJ
    dsimp only [R]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp]
    change (ContinuousLinearMap.inCoordinates E V ℝ (fun _ : M => ℝ)
      x p.2 x p.2 (cmG F p.2 p.1 (e.symmL ℝ p.2 v))) w = _
    have lyt : trivializationAt ℝ (fun _ : M => ℝ) x =
        Bundle.Trivial.trivialization M ℝ := rfl
    simp only [ContinuousLinearMap.inCoordinates, lyt,
      ContinuousLinearMap.comp_apply, Bundle.Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.id_apply]
    exact fQV hab F p.2 hpJ.1 _ _
  have apS (p : ℝ × M) (hp : p.2 ∈ e.baseSet) (hp' : p.2 ∈ e'.baseSet) :
      (G p).IsInvertible := by
    dsimp only [G]
    rw [ContinuousLinearMap.inCoordinates_eq hp hp']
    exact ContinuousLinearMap.isInvertible_equiv.comp
      (((F.metric p.1).akx p.2).comp ContinuousLinearMap.isInvertible_equiv)
  have hinv := (apS (t, x) (FiberBundle.mem_baseSet_trivializationAt E V x)
    (FiberBundle.mem_baseSet_trivializationAt (E →L[ℝ] ℝ)
      (fun y => V y →L[ℝ] ℝ) x)).contDiffAt_map_inverse (n := ∞)
  have h := (hinv.contMDiffAt.comp_contMDiffWithinAt (t, x) hG).clm_comp hR
  apply h.congr_of_eventuallyEq_of_mem (hx := ⟨ht, mem_univ x⟩)
  have he : ∀ᶠ p : ℝ × M in 𝓝[Icc a b ×ˢ univ] (t, x),
      p.2 ∈ e.baseSet ∧ p.2 ∈ e'.baseSet := by
    apply (continuousAt_snd : ContinuousAt (Prod.snd : ℝ × M → M) (t, x)).continuousWithinAt.eventually
      (p := fun y => y ∈ e.baseSet ∧ y ∈ e'.baseSet)
    exact inter_mem (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E V x))
      (e'.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt (E →L[ℝ] ℝ)
        (fun y => V y →L[ℝ] ℝ) x))
  filter_upwards [he] with p hp
  apply ContinuousLinearMap.ext
  intro v
  symm
  apply (apS p hp.1 hp.2).inverse_apply_eq.mpr
  symm
  dsimp only [G, R]
  rw [ContinuousLinearMap.inCoordinates_eq hp.1 hp.2,
    ContinuousLinearMap.inCoordinates_eq hp.1 hp.1,
    ContinuousLinearMap.inCoordinates_eq hp.1 hp.2]
  change (e'.continuousLinearEquivAt ℝ p.2 hp.2)
    ((F.metric p.1).inner p.2
      ((e.continuousLinearEquivAt ℝ p.2 hp.1).symm
        ((e.continuousLinearEquivAt ℝ p.2 hp.1)
          (((F.metric p.1).inner p.2).inverse
            (cmG F p.2 p.1 ((e.continuousLinearEquivAt ℝ p.2 hp.1).symm v)))))) =
      (e'.continuousLinearEquivAt ℝ p.2 hp.2)
        (cmG F p.2 p.1 ((e.continuousLinearEquivAt ℝ p.2 hp.1).symm v))
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [((F.metric p.1).akx p.2).self_apply_inverse]
theorem ij4
    (hab : a < b) (F : bY n M (Icc a b)) :
    Qg (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        (E := fun y : M => Qb (𝓡 n) y →L[ℝ] Qb (𝓡 n) y)
        p.2 (bC2 F p.2 p.1)) (Icc a b ×ˢ univ) := by
  intro p hp
  rw [contMDiffWithinAt_hom_bundle]
  exact ⟨contMDiffWithinAt_snd,
    lys hab F hp.1 p.2⟩
theorem vNj
    (hab : a < b) (F : bY n M (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b)
    (x : M) {y : M}
    (hy : y ∈ (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x).baseSet) :
    Qn (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) ∞
      (fun p : ℝ × M => ContinuousLinearMap.inCoordinates
        (Qa ℝ (Fin n)) (Qb (𝓡 n))
        (Qa ℝ (Fin n)) (Qb (𝓡 n))
        x p.2 x p.2 (bC2 F p.2 p.1))
      (Icc a b ×ˢ univ) (t, y) := by
  let E := Qa ℝ (Fin n)
  let e := trivializationAt (E →L[ℝ] E)
    (fun y : M => Qb (𝓡 n) y →L[ℝ] Qb (𝓡 n) y) x
  have hm : (TotalSpace.mk' (E →L[ℝ] E) y (bC2 F y t)) ∈ e.source := by
    change y ∈ (trivializationAt E (Qb (𝓡 n)) x).baseSet ∩
      (trivializationAt E (Qb (𝓡 n)) x).baseSet
    exact ⟨hy, hy⟩
  exact (e.contMDiffWithinAt_iff
    (f := fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M => Qb (𝓡 n) y →L[ℝ] Qb (𝓡 n) y)
      p.2 (bC2 F p.2 p.1)) (x₀ := (t, y)) hm).mp
    (ij4 hab F (t, y) ⟨ht, mem_univ y⟩) |>.2
noncomputable def fiN (F : bY n M (Icc a b)) (x : M)
    (z : Qa ℝ (Fin n)) (t : ℝ) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  let y := (extChartAt (𝓡 n) x).symm z
  ContinuousLinearMap.inCoordinates
    (Qa ℝ (Fin n)) (Qb (𝓡 n))
    (Qa ℝ (Fin n)) (Qb (𝓡 n))
    x y x y (bC2 F y t)
theorem lyq
    (hab : a < b) (F : bY n M (Icc a b)) (x : M) :
    Qh ℝ ∞ (Function.uncurry (fiN F x))
      ((extChartAt (𝓡 n) x).target ×ˢ Icc a b) := by
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  have hz' : (extChartAt (𝓡 n) x).symm z ∈
      (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    simpa only [extChartAt_source] using (extChartAt (𝓡 n) x).map_target hz
  have harg : Qn
      (𝓘(ℝ, Qa ℝ (Fin n)).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun p : Qa ℝ (Fin n) × ℝ => (p.2, (extChartAt (𝓡 n) x).symm p.1))
      ((extChartAt (𝓡 n) x).target ×ˢ Icc a b) (z, t) :=
    contMDiffWithinAt_snd.prodMk
      (((contMDiffOn_extChartAt_symm x) z hz).comp (z, t) contMDiffWithinAt_fst mapsTo_fst_prod)
  have h := (vNj hab F ht x hz').comp
    (z, t) harg
    (show MapsTo (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      (p.2, (extChartAt (𝓡 n) x).symm p.1))
      ((extChartAt (𝓡 n) x).target ×ˢ Icc a b) (Icc a b ×ˢ univ) from
      fun p hp => ⟨hp.2, mem_univ _⟩)
  simp +instances only [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiffWithinAt
end PoincareMT.bY.Splitting
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem pKn
    {F : kW.{u}} {S : anL F.n5}
    {t eta A a : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    {J : Set ℝ} {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (ha : 0 < a) (haa : a ≤ A) :
    ∃ small : asT F t hT i a,
      ∃ c2U : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2)
          J (initial.chart '' F.n5.metric.ball 0 a),
        atT F S a eta c2U small.chart ∧
          small.chart = initial.chart ∧ small.inverse = initial.inverse := by
  have hA : 0 < A := initial.A_pos
  have hball : F.n5.metric.ball 0 a ⊆
      F.n5.metric.ball 0 A := by
    intro x hx
    change F.n5.metric.edist 0 x < ENNReal.ofReal A
    have hx' : F.n5.metric.edist 0 x < ENNReal.ofReal a := hx
    exact hx'.trans_le (ENNReal.ofReal_le_ofReal haa)
  have himage : initial.chart '' F.n5.metric.ball 0 a ⊆ U := by
    rw [← (comparison.choose_spec.2.2.2.1 :
      initial.chart '' F.n5.metric.ball 0 A = U)]
    exact image_mono hball
  let small : asT F t hT i a := {
    A_pos := ha
    chart := initial.chart
    inverse := initial.inverse
    a4n := initial.a4n.mono hball
    yF := initial.yF
    tA := by
      intro x hx
      exact initial.tA (hball hx)
    z7 := by
      intro y hy
      exact initial.z7 hy
    dEb := initial.dEb
    fk7 := by
      obtain ⟨kappa, aaS, Q, hdelta, aor, hmap⟩ :=
        initial.fk7
      refine ⟨kappa, aaS, Q, hdelta, ?_, ?_⟩
      · exact hball.trans aor
      · intro x hx
        exact hmap x (hball hx)
  }
  let c2U := e.restrict Subset.rfl e.aJd himage
  have xEM : small.chart = initial.chart := rfl
  have xEN : small.inverse = initial.inverse := rfl
  obtain ⟨bound, hbound, bMt, ahM, _himage, nQ⟩ := comparison
  refine ⟨small, c2U, ?_, xEM, xEN⟩
  refine ⟨bound, hbound, bMt, ahM, rfl, ?_⟩
  intro s hs x hx
  exact nQ s hs x (hball hx)
end PoincareMT.je
end
section
open Set
universe u
namespace PoincareMT.Proofs.je
theorem xvx
    {F : kW.{u}} {T c : ℝ} {I : Set ℝ} {U : Set (F.slice T).carrier}
    (E : rJ F (F.slice T) T 1 I U) (hzero : (0 : ℝ) ∈ I)
    (agZ : ∀ hs x, x ∈ U → HEq (E.forward 0 hs x) x)
    (hTc : T < c) (hJ : Icc T c ⊆ F.vO)
    (hfree : Disjoint F.lG (Ioc T c))
    (s : ℝ) (hs : s ∈ I) (aar : T + s / 1 ∈ Icc T c)
    (x : (F.slice T).carrier) (hx : x ∈ U) :
    E.forward s hs x =
      (F.am3 T c hTc hJ hfree).identify ⟨T + s / 1, aar⟩ x := by
  let S := F.am3 T c hTc hJ hfree
  have jTP : T + 0 / 1 ∈ Icc T c := by
    simpa only [zero_div, add_zero] using (show T ∈ Icc T c from ⟨le_rfl, hTc.le⟩)
  have dEZ (t : ℝ) (ht : t = T) (htS : t ∈ Icc T c) :
      HEq (S.identify ⟨t, htS⟩ x) x := by
    subst t
    exact heq_of_eq (S.bqI x)
  have lWQ : E.forward 0 hzero x = S.identify ⟨T + 0 / 1, jTP⟩ x :=
    eq_of_heq ((agZ hzero x hx).trans
      (dEZ _ (by simp only [zero_div, add_zero]) jTP).symm)
  have aeF := E.aNd T c hTc hJ hfree
    0 hzero s hs jTP aar x hx
  change S.identify ⟨T + s / 1, aar⟩
    ((S.identify ⟨T + 0 / 1, jTP⟩).symm (E.forward 0 hzero x)) =
      E.forward s hs x at aeF
  rw [lWQ, Diffeomorph.symm_apply_apply] at aeF
  exact aeF.symm
end PoincareMT.Proofs.je
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure gwV : Prop where
  continuation : x9A.{u} →
    x9O.{u} →
    ∀ {F : kW.{u}} {T : ℝ},
    ∀ (I : aGo F T) (branch : cKg I),
      Nonempty (x9P I branch)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure b5S
    {M : Type u} [Qc M] [Qo M] [Qx M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M]
    (N : aPs (M := M)) where
  schedule : gEn N
  certificate : eOz N
  gwT : certificate.flow = schedule.flow
  afkX : HEq certificate.schedule schedule.schedule
  afkY : certificate.cH1 = schedule.cH1
end PoincareMT
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (fiQ)
end PoincareMT.Proofs.M03
end
section
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
namespace PoincareMT.M13
export PoincareMT.aNR (aNS)
end PoincareMT.M13
end
