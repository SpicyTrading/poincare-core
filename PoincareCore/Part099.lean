/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import PoincareCore.Part095
import PoincareCore.Part096
import PoincareCore.Part097
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {X : Type u} [TopologicalSpace X] [T2Space X]
def bKF
    (U V : Set X) (hU : IsOpen U) : C(↥(U ∩ V), ↥(U ∪ V)) :=
  (aMQ U V hU).comp
    (bZp U V hU)
omit [T2Space X] in
theorem cXP
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    _root_.Topology.IsOpenEmbedding (bKF U V hU) :=
  (djl U V hU hV).comp
    (dwL U V hU hV)
def bim
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (A : Compacts U) (B : Compacts V) : Compacts ↥(U ∪ V) :=
  A.map (aMQ U V hU)
      (aMQ U V hU).continuous ⊔
    B.map (aMb U V hV)
      (aMb U V hV).continuous
def c6U
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (A : Compacts U) (B : Compacts V) : Compacts ↥(U ∪ V) :=
  A.map (aMQ U V hU)
      (aMQ U V hU).continuous ⊓
    B.map (aMb U V hV)
      (aMb U V hV).continuous
omit [T2Space X] in
theorem g5j
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    {A A' : Compacts U} {B B' : Compacts V} (hA : A ≤ A') (hB : B ≤ B') :
    bim U V hU hV A B ≤
      bim U V hU hV A' B' :=
  union_subset_union (image_mono hA) (image_mono hB)
theorem aeRU
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    {A A' : Compacts U} {B B' : Compacts V} (hA : A ≤ A') (hB : B ≤ B') :
    c6U U V hU hV A B ≤
      c6U U V hU hV A' B' :=
  inter_subset_inter (image_mono hA) (image_mono hB)
theorem eGH
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (A : Compacts U) (B : Compacts V) :
    (c6U U V hU hV A B : Set ↥(U ∪ V)) ⊆
      Set.range (bKF U V hU) := by
  intro x hx
  rcases hx with ⟨⟨a, _, ha⟩, ⟨b, _, hb⟩⟩
  have hxa : (x : X) ∈ U := by
    rw [← ha]
    exact a.property
  have hxb : (x : X) ∈ V := by
    rw [← hb]
    exact b.property
  exact ⟨⟨x, hxa, hxb⟩, Subtype.ext rfl⟩
def cd1
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (A : Compacts U) (B : Compacts V) (q : Nat) :
    aRE
        (bim U V hU hV A B : Set ↥(U ∪ V)) q ⟶
      a6e ↥(U ∩ V) (q + 1) :=
  bN5
      (A.map (aMQ U V hU)
        (aMQ U V hU).continuous : Set ↥(U ∪ V))
      (B.map (aMb U V hV)
        (aMb U V hV).continuous : Set ↥(U ∪ V))
      (Compacts.isCompact _).isClosed (Compacts.isCompact _).isClosed q ≫
    cNQ
      (bKF U V hU)
      (cXP U V hU hV)
      (c6U U V hU hV A B)
      (eGH U V hU hV A B) (q + 1)
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem sk5
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    {A A' : Compacts U} {B B' : Compacts V} (hA : A ≤ A') (hB : B ≤ B')
    (q : Nat) :
    arR
        (g5j U V hU hV hA hB) q ≫
        cd1 U V hU hV A' B' q =
      cd1 U V hU hV A B q := by
  have hK :
      (A.map (aMQ U V hU)
        (aMQ U V hU).continuous : Set ↥(U ∪ V)) ⊆
      (A'.map (aMQ U V hU)
        (aMQ U V hU).continuous : Set ↥(U ∪ V)) :=
    image_mono hA
  have hL :
      (B.map (aMb U V hV)
        (aMb U V hV).continuous : Set ↥(U ∪ V)) ⊆
      (B'.map (aMb U V hV)
        (aMb U V hV).continuous : Set ↥(U ∪ V)) :=
    image_mono hB
  have hn := skT hK hL
    (Compacts.isCompact _).isClosed (Compacts.isCompact _).isClosed
    (Compacts.isCompact _).isClosed (Compacts.isCompact _).isClosed q
  unfold cd1
  rw [← Category.assoc, ← hn, Category.assoc,
    nJF _ _
      (aeRU U V hU hV hA hB)]
theorem aeRV
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (P : Compacts ↥(U ∪ V)) (A A' : Compacts U) (B B' : Compacts V)
    (hP : P ≤ bim U V hU hV A B)
    (hP' : P ≤ bim U V hU hV A' B') (q : Nat) :
    arR hP q ≫
        cd1 U V hU hV A B q =
      arR hP' q ≫
        cd1 U V hU hV A' B' q := by
  have hAB := g5j U V hU hV
    (show A ≤ A ⊔ A' from le_sup_left) (show B ≤ B ⊔ B' from le_sup_left)
  have hAB' := g5j U V hU hV
    (show A' ≤ A ⊔ A' from le_sup_right) (show B' ≤ B ⊔ B' from le_sup_right)
  rw [← sk5 U V hU hV
      (show A ≤ A ⊔ A' from le_sup_left) (show B ≤ B ⊔ B' from le_sup_left) q,
    ← sk5 U V hU hV
      (show A' ≤ A ⊔ A' from le_sup_right) (show B' ≤ B ⊔ B' from le_sup_right) q,
    ← Category.assoc, c6T hP hAB q,
    ← Category.assoc, c6T hP' hAB' q]
theorem g5k
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (P : Compacts ↥(U ∪ V)) :
    ∃ AB : Compacts U × Compacts V,
      P ≤ bim U V hU hV AB.1 AB.2 := by
  obtain ⟨A, B, _, _, hAB⟩ := aeRW U V hU hV
    ⊥ ⊥ P (by rintro _ ⟨x, hx, _⟩; exact hx.elim)
      (by rintro _ ⟨x, hx, _⟩; exact hx.elim)
  exact ⟨(A, B), hAB.symm.le⟩
def jc0
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (P : Compacts ↥(U ∪ V)) :
    Compacts U × Compacts V :=
  Classical.choose (g5k U V hU hV P)
theorem sk6
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (P : Compacts ↥(U ∪ V)) :
    P ≤ bim U V hU hV
      (jc0 U V hU hV P).1
      (jc0 U V hU hV P).2 :=
  Classical.choose_spec (g5k U V hU hV P)
def kEH
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat)
    (P : Compacts ↥(U ∪ V)) :
    aRE (P : Set ↥(U ∪ V)) q ⟶
      a6e ↥(U ∩ V) (q + 1) :=
  arR
      (sk6 U V hU hV P) q ≫
    cd1 U V hU hV
      (jc0 U V hU hV P).1
      (jc0 U V hU hV P).2 q
theorem nJG
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat)
    (P : Compacts ↥(U ∪ V)) (A : Compacts U) (B : Compacts V)
    (hP : P ≤ bim U V hU hV A B) :
    kEH U V hU hV q P =
      arR hP q ≫
        cd1 U V hU hV A B q :=
  aeRV U V hU hV P _ A _ B _ hP q
theorem aeRX
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat)
    (P Q : Compacts ↥(U ∪ V)) (hPQ : P ≤ Q) :
    arR hPQ q ≫
        kEH U V hU hV q Q =
      kEH U V hU hV q P := by
  let AB := jc0 U V hU hV Q
  have hQ : Q ≤ bim U V hU hV AB.1 AB.2 :=
    sk6 U V hU hV Q
  rw [nJG U V hU hV q Q AB.1 AB.2 hQ,
    nJG U V hU hV q P AB.1 AB.2
      (hPQ.trans hQ), ← Category.assoc, c6T hPQ hQ q]
def cFQ
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat) :
    a6e ↥(U ∪ V) q ⟶
      a6e ↥(U ∩ V) (q + 1) :=
  g5g q _
    (kEH U V hU hV q)
    (aeRX U V hU hV q)
@[reassoc]
theorem gj6
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat)
    (P : Compacts ↥(U ∪ V)) (A : Compacts U) (B : Compacts V)
    (hP : P ≤ bim U V hU hV A B) :
    aJr P q ≫
        cFQ U V hU hV q =
      arR hP q ≫
        cd1 U V hU hV A B q := by
  rw [cFQ, jcX]
  exact nJG U V hU hV q P A B hP
@[reassoc]
theorem aeRP
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat)
    (A : Compacts U) (B : Compacts V) :
    aJr
        (bim U V hU hV A B) q ≫
        cFQ U V hU hV q =
      cd1 U V hU hV A B q := by
  rw [gj6 U V hU hV q _ A B le_rfl,
    jcY, Category.id_comp]
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {I W : Type u} [TopologicalSpace I] [TopologicalSpace W]
def cxP (f : C(I, W)) (R : Set W) :
    ahz (f ⁻¹' Rᶜ) ⟶ bpK R :=
  aqg f (fun _ hx => hx)
theorem aeSj (f : C(I, W)) (R : Set W) :
    agk (f ⁻¹' Rᶜ) ≫ cxP f R =
      aju.map (TopCat.ofHom f) ≫ agk Rᶜ :=
  bjA f _
theorem nJK
    (f : C(I, W)) (hf : Function.Injective f)
    (R : Set W) (hR : R ⊆ range f) :
    aFZ f hf (f ⁻¹' R) ≫
      aP0 (image_preimage_eq_of_subset hR).symm.le =
      cxP f R := by
  apply (cancel_epi (agk (f ⁻¹' R)ᶜ)).mp
  rw [← Category.assoc, eFr, Category.assoc,
    bBa]
  exact (aeSj f R).symm
theorem aeSk {K L : Set W} (h : K = L) :
    aP0 h.le =
      (c6t (congrArg (fun S : Set W => Sᶜ) h).symm).hom := by
  apply (cancel_epi (agk Lᶜ)).mp
  rw [bBa, ekT]
theorem sk7 [T2Space W]
    (f : C(I, W)) (hf : _root_.Topology.IsOpenEmbedding f)
    (R : Compacts W) (hR : (R : Set W) ⊆ range f) (q : Nat) :
    IsIso (homologyMap (cxP f (R : Set W)) q) := by
  have hE : IsIso (homologyMap
      (aFZ f hf.injective (f ⁻¹' (R : Set W))) q) :=
    e6N f hf
      (b4d f hf R hR) q
  let := hE
  have hF : IsIso (homologyMap (aP0
      (image_preimage_eq_of_subset hR).symm.le) q) := by
    rw [aeSk (image_preimage_eq_of_subset hR).symm]
    change IsIso ((homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) q).map
      (c6t _).hom)
    infer_instance
  let := hF
  rw [← nJK f hf.injective (R : Set W) hR,
    homologyMap_comp]
  infer_instance
theorem sk8 [T2Space W]
    (f : C(I, W)) (hf : _root_.Topology.IsOpenEmbedding f)
    (R : Compacts W) (hR : (R : Set W) ⊆ range f) (q : Nat) :
    cNQ f hf R hR q =
      homologyMap (ao1 (cxP f (R : Set W))) q ≫
        aJr
          (b4d f hf R hR) q := by
  have he : aFZ f hf.injective
      (b4d f hf R hR : Set I) ≫
      aP0
        (e8b f hf R hR).symm.le =
      cxP f (R : Set W) :=
    nJK f hf.injective (R : Set W) hR
  have hH := congrArg (fun g => homologyMap (ao1 g) q) he
  rw [buJ, homologyMap_comp] at hH
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun g => g ≫ aJr
      (b4d f hf R hR) q) hH)
variable [T2Space I] [T2Space W] [RegularSpace I] [RegularSpace W]
variable (hDI : ∀ L : Set I, IsCompact L → aTK L 3)
  (hDW : ∀ L : Set W, IsCompact L → aTK L 3)
  (c6V : ∀ x : I, aiG ({x} : Set I) 3)
  (kEI : ∀ x : W, aiG ({x} : Set W) 3)
  (cEU : ∀ x : I, ∃ U : Set I, IsOpen U ∧ x ∈ U ∧
    ∃ b : aiG U 3,
      ∀ y : I, ∀ hy : y ∈ U,
        ahH (singleton_subset_iff.mpr hy) 3 b = c6V y)
  (nJL : ∀ x : W, ∃ U : Set W, IsOpen U ∧ x ∈ U ∧
    ∃ b : aiG U 3,
      ∀ y : W, ∀ hy : y ∈ U,
        ahH (singleton_subset_iff.mpr hy) 3 b = kEI y)
theorem sk9
    (f : C(I, W)) (hf : _root_.Topology.IsOpenEmbedding f)
    (aAg : ∀ K : Compacts I,
      homologyMap (aFZ f hf.injective (K : Set I)) 3
        (aBO hDI c6V K cEU) =
      aBO hDW kEI (K.map f f.continuous) nJL)
    (R : Compacts W) (hR : (R : Set W) ⊆ range f) :
    homologyMap (cxP f (R : Set W)) 3
        (aBO hDI c6V
          (b4d f hf R hR) cEU) =
      aBO hDW kEI R nJL := by
  rw [← nJK f hf.injective (R : Set W) hR,
    homologyMap_comp]
  change homologyMap (aP0
      (image_preimage_eq_of_subset hR).symm.le) 3
    (homologyMap (aFZ f hf.injective (f ⁻¹' (R : Set W))) 3
      (aBO hDI c6V
        (b4d f hf R hR) cEU)) = _
  have he := aAg (b4d f hf R hR)
  change homologyMap
      (aFZ f hf.injective (f ⁻¹' (R : Set W))) 3 _ = _ at he
  rw [he]
  exact fBZ hDW kEI nJL
    (show R ≤ (b4d f hf R hR).map f f.continuous from
      (e8b f hf R hR).symm.le)
omit [RegularSpace W] in
theorem aeSl
    (f : C(I, W)) (hf : _root_.Topology.IsOpenEmbedding f)
    (R : Compacts W) (hR : (R : Set W) ⊆ range f)
    (phi : aRE (R : Set W) 2) :
    a7q hDI c6V cEU
        (cNQ f hf R hR 2 phi) =
      cqC (f ⁻¹' (R : Set W)ᶜ)
        (aBO hDI c6V
          (b4d f hf R hR) cEU)
        (homologyMap (ao1 (cxP f (R : Set W))) 2 phi) := by
  rw [sk8]
  exact congrArg (fun g => g
    (homologyMap (ao1 (cxP f (R : Set W))) 2 phi))
      (nJM hDI c6V cEU
        (b4d f hf R hR))
omit [RegularSpace W] in
theorem aeSm
    (f : C(I, W)) (hf : _root_.Topology.IsOpenEmbedding f)
    (R : Compacts W) (hR : (R : Set W) ⊆ range f)
    (phi : aRE (R : Set W) 3) :
    beP hDI c6V cEU
        (cNQ f hf R hR 3 phi) =
      cxQ (f ⁻¹' (R : Set W)ᶜ)
        (aBO hDI c6V
          (b4d f hf R hR) cEU)
        (homologyMap (ao1 (cxP f (R : Set W))) 3 phi) := by
  rw [sk8]
  exact congrArg (fun g => g
    (homologyMap (ao1 (cxP f (R : Set W))) 3 phi))
      (sla hDI c6V cEU
        (b4d f hf R hR))
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {I W : Type u} [TopologicalSpace I] [TopologicalSpace W] [T2Space W]
theorem aeR6
    (f : C(I, W)) (hf : _root_.Topology.IsOpenEmbedding f)
    (R : Compacts W) (hR : (R : Set W) ⊆ Set.range f) (q : Nat)
    (c : aRE (R : Set W) q) :
    cNQ f hf R hR q c = 0 ↔
      ∃ (S : Compacts I) (hRS : (R : Set W) ⊆ f '' (S : Set I)),
        arR hRS q c = 0 := by
  constructor
  · intro hc
    let S := b4d f hf R hR
    have hRS : (R : Set W) ⊆ f '' (S : Set I) :=
      (e8b f hf R hR).symm.le
    change aJr S q
      ((a45 f hf S q).hom
        (arR hRS q c)) = 0 at hc
    obtain ⟨P, hSP, hP⟩ := (nJr _).mp hc
    refine ⟨P, hRS.trans (image_mono hSP), ?_⟩
    let e := a45 f hf P q
    have he := congrArg (fun k => k.hom (arR hRS q c))
      (jcW f hf hSP q)
    have hz : e.hom
        (arR (hRS.trans (image_mono hSP)) q c) = 0 := by
      rw [← c6T hRS (image_mono hSP) q]
      exact he.trans hP
    apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    simpa only [map_zero] using hz
  · rintro ⟨S, hRS, hc⟩
    have hn := congrArg (fun k => k.hom c)
      (nJF f hf
        (show R ≤ S.map f f.continuous from hRS) hR (image_subset_range _ _) q)
    exact hn.symm.trans
      ((congrArg (cNQ f hf
        (S.map f f.continuous) (image_subset_range _ _) q).hom hc).trans (map_zero _))
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory HomologicalComplex Set TopologicalSpace
universe u
namespace Poincare.Topology
theorem aeTM
    {X : Type} [TopologicalSpace X] [T2Space X] [RegularSpace X]
    (e : X ≃ₜ a3I)
    (hDX : ∀ L : Set X, IsCompact L → aTK L 3)
    (aln : ∀ x : X, aiG ({x} : Set X) 3)
    (avN : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ c : aiG U 3, ∀ y : X, ∀ hy : y ∈ U,
        ahH (singleton_subset_iff.mpr hy) 3 c = aln y)
    (hDE : ∀ L : Set a3I, IsCompact L → aTK L 3)
    (bHv : ∀ y : a3I,
      aiG ({y} : Set a3I) 3)
    (bZH : ∀ y : a3I, ∃ U : Set a3I,
      IsOpen U ∧ y ∈ U ∧ ∃ c : aiG U 3, ∀ z, ∀ hz : z ∈ U,
        ahH (singleton_subset_iff.mpr hz) 3 c = bHv z)
    (e1t : Epi (bJW hDE bHv bZH))
    (aAg : ∀ K : Compacts X,
      homologyMap (aFZ (e : C(X, a3I))
        e.injective (K : Set X)) 3
        (aBO hDX aln K avN) =
      aBO hDE bHv
        (K.map (e : C(X, a3I)) e.continuous) bZH) :
    Epi (bJW hDX aln avN) := by
  let cX := bJW hDX aln avN
  let cE := bJW hDE bHv bZH
  let : IsIso (homologyMap
      (aju.map (TopCat.ofHom (e : C(X, a3I)))) 2) :=
    nJJ e 2
  let : IsIso (aMP
      (e : C(X, a3I)) e.isOpenEmbedding 1) :=
    jc1 e 1
  let : Epi cE := e1t
  let : Epi (aMP
      (e : C(X, a3I)) e.isOpenEmbedding 1 ≫ cE) := by
    infer_instance
  have hnat := kES hDX hDE
    aln bHv avN bZH (e : C(X, a3I))
    e.isOpenEmbedding aAg
  let : Epi (cX ≫ homologyMap
      (aju.map (TopCat.ofHom (e : C(X, a3I)))) 2) := by
    rw [hnat]
    infer_instance
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro z
  have aeUq : Function.Surjective
      (cX ≫ homologyMap
        (aju.map (TopCat.ofHom (e : C(X, a3I)))) 2) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨x, hx⟩ := aeUq
    ((homologyMap (aju.map
      (TopCat.ofHom (e : C(X, a3I)))) 2) z)
  refine ⟨x, ?_⟩
  apply (ModuleCat.mono_iff_injective
    (homologyMap (aju.map
      (TopCat.ofHom (e : C(X, a3I)))) 2)).mp inferInstance
  exact hx
theorem aeTO
    {X : Type} [TopologicalSpace X] [T2Space X] [RegularSpace X]
    (e : X ≃ₜ a3I)
    (hDX : ∀ L : Set X, IsCompact L → aTK L 3)
    (aln : ∀ x : X, aiG ({x} : Set X) 3)
    (avN : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ c : aiG U 3, ∀ y : X, ∀ hy : y ∈ U,
        ahH (singleton_subset_iff.mpr hy) 3 c = aln y)
    (hDE : ∀ L : Set a3I, IsCompact L → aTK L 3)
    (bHv : ∀ y : a3I,
      aiG ({y} : Set a3I) 3)
    (bZH : ∀ y : a3I, ∃ U : Set a3I,
      IsOpen U ∧ y ∈ U ∧ ∃ c : aiG U 3, ∀ z, ∀ hz : z ∈ U,
        ahH (singleton_subset_iff.mpr hz) 3 c = bHv z)
    (e1t : IsIso (a7q hDE bHv bZH))
    (aAg : ∀ K : Compacts X,
      homologyMap (aFZ (e : C(X, a3I))
        e.injective (K : Set X)) 3
        (aBO hDX aln K avN) =
      aBO hDE bHv
        (K.map (e : C(X, a3I)) e.continuous) bZH) :
    IsIso (a7q hDX aln avN) := by
  let cX := a7q hDX aln avN
  let cE := a7q hDE bHv bZH
  let : IsIso (homologyMap
      (aju.map (TopCat.ofHom (e : C(X, a3I)))) 1) :=
    nJJ e 1
  let : IsIso (aMP
      (e : C(X, a3I)) e.isOpenEmbedding 2) :=
    jc1 e 2
  let : IsIso cE := e1t
  have hnat := fB4 hDX hDE
    aln bHv avN bZH (e : C(X, a3I))
    e.isOpenEmbedding aAg
  have hcomp : IsIso (cX ≫ homologyMap
      (aju.map (TopCat.ofHom (e : C(X, a3I)))) 1) := by
    rw [hnat]
    infer_instance
  let := hcomp
  exact IsIso.of_isIso_comp_right cX
    (homologyMap (aju.map
      (TopCat.ofHom (e : C(X, a3I)))) 1)
theorem aeTQ
    {X : Type} [TopologicalSpace X] [T2Space X] [RegularSpace X]
    (e : X ≃ₜ a3I)
    (hDX : ∀ L : Set X, IsCompact L → aTK L 3)
    (aln : ∀ x : X, aiG ({x} : Set X) 3)
    (avN : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ c : aiG U 3, ∀ y : X, ∀ hy : y ∈ U,
        ahH (singleton_subset_iff.mpr hy) 3 c = aln y)
    (hDE : ∀ L : Set a3I, IsCompact L → aTK L 3)
    (bHv : ∀ y : a3I,
      aiG ({y} : Set a3I) 3)
    (bZH : ∀ y : a3I, ∃ U : Set a3I,
      IsOpen U ∧ y ∈ U ∧ ∃ c : aiG U 3, ∀ z, ∀ hz : z ∈ U,
        ahH (singleton_subset_iff.mpr hz) 3 c = bHv z)
    (e1t : IsIso (beP hDE bHv bZH))
    (aAg : ∀ K : Compacts X,
      homologyMap (aFZ (e : C(X, a3I))
        e.injective (K : Set X)) 3
        (aBO hDX aln K avN) =
      aBO hDE bHv
        (K.map (e : C(X, a3I)) e.continuous) bZH) :
    IsIso (beP hDX aln avN) := by
  let cX := beP hDX aln avN
  let cE := beP hDE bHv bZH
  let : IsIso (homologyMap
      (aju.map (TopCat.ofHom (e : C(X, a3I)))) 0) :=
    nJJ e 0
  let : IsIso (aMP
      (e : C(X, a3I)) e.isOpenEmbedding 3) :=
    jc1 e 3
  let : IsIso cE := e1t
  have hnat := fB3 hDX hDE
    aln bHv avN bZH (e : C(X, a3I))
    e.isOpenEmbedding aAg
  have hcomp : IsIso (cX ≫ homologyMap
      (aju.map (TopCat.ofHom (e : C(X, a3I)))) 0) := by
    rw [hnat]
    infer_instance
  let := hcomp
  exact IsIso.of_isIso_comp_right cX
    (homologyMap (aju.map
      (TopCat.ofHom (e : C(X, a3I)))) 0)
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {X : Type u} [TopologicalSpace X] [T2Space X] [RegularSpace X]
  [LocallyCompactSpace X]
def cv5
    (hDX : ∀ L : Set X, IsCompact L → aTK L 3)
    (aln : ∀ x : X, aiG ({x} : Set X) 3)
    (avN : ∀ x : X, ∃ B : Set X, IsOpen B ∧ x ∈ B ∧
      ∃ c : aiG B 3, ∀ y : X, ∀ hy : y ∈ B,
        ahH (singleton_subset_iff.mpr hy) 3 c = aln y)
    (U : Set X) (hU : IsOpen U) : Prop :=
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  Epi (bJW
    (an8 U hDX hU)
    (akm hU aln)
    (an9 hU aln avN)) ∧
  IsIso (a7q
    (an8 U hDX hU)
    (akm hU aln)
    (an9 hU aln avN)) ∧
  IsIso (beP
    (an8 U hDX hU)
    (akm hU aln)
    (an9 hU aln avN)) ∧
  ∀ q : Nat, 4 ≤ q → IsZero (a6e U q)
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
theorem sdu
    {O U : Set E} (hU : IsOpen U) (hUc : IsCompact (closure U))
    (elU : closure U ⊆ O) {u : E → ℝ} {L : ℝ≥0}
    (hu : LipschitzOnWith L u O) : MemLp u 2 (volume.restrict U) := by
  let : IsFiniteMeasure (volume.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hUc.measure_lt_top⟩
  obtain ⟨B, hB⟩ := hUc.bddAbove_image (hu.continuousOn.mono elU).norm
  have ht : MemLp u ∞ (volume.restrict U) := by
    apply memLp_top_of_bound
      ((hu.continuousOn.mono (subset_closure.trans elU)).aestronglyMeasurable
        hU.measurableSet) B
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact hB (mem_image_of_mem _ (subset_closure hx))
  exact ht.mono_exponent le_top
theorem aem7
    {O U : Set E} (hO : IsOpen O) (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (elU : closure U ⊆ O)
    [IsFiniteMeasure (volume.restrict O)] [IsFiniteMeasure (volume.restrict U)]
    {u : ℕ → E → ℝ} {v : E → ℝ}
    {F : ℕ → Fin d → E → ℝ} {f : ℕ → E → ℝ}
    {A : ℕ → E → Fin d → Fin d → ℝ} {L : ℝ≥0} {c C D : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hu : ∀ k, LipschitzOnWith L (u k) O)
    (hlim : TendstoUniformlyOn u v atTop O) (hAc : UniformCauchySeqOn A atTop O)
    (hF : ∀ k i, MemLp (F k i) 2 (volume.restrict O))
    (hf : ∀ k, MemLp (f k) 2 (volume.restrict O))
    (hfC : ∀ k x, x ∈ O → |f k x| ≤ C)
    (hFC : ∀ k i x, x ∈ O → |F k i x| ≤ C)
    (hell : ∀ k x, x ∈ O → ∀ w : Fin d → ℝ,
      c * ∑ i, (w i) ^ 2 ≤ ∑ i, ∑ j, A k x i j * w j * w i)
    (g3X : ∀ k x, x ∈ O → ∀ i, F k i x =
      -(∑ j, A k x i j * fderiv ℝ (u k) x (EuclideanSpace.single j 1)))
    (hle : ∀ k (ψ : E → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ O → (∀ x, 0 ≤ ψ x) →
      (∫ x in O, ∑ i, F k i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) ≤
        ∫ x in O, f k x * ψ x)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφO : tsupport φ ⊆ O) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hφU : ∀ x ∈ U, φ x = 1)
    (hdφ : ∀ i x, x ∈ O → |fderiv ℝ φ x (EuclideanSpace.single i 1)| ≤ D)
    (i : Fin d) :
    Tendsto (fun k => c6H hU
      ((hu k).mono (subset_closure.trans elU)) i) atTop
      (𝓝 (c6H hU
        ((nEx hu hlim).mono
          (subset_closure.trans elU)) i)) := by
  have hUO : U ⊆ O := subset_closure.trans elU
  have hv := nEx hu hlim
  have hXl := aem8 hO hU hUO hc hC hD
    hu hlim.uniformCauchySeqOn hAc hF hf hfC hFC hell g3X hle hφ hφc hφO hφ0 hφ1 hφU hdφ i
  exact aem9 hU (fun k => (hu k).mono hUO) (hv.mono hUO)
    (fun k => sdu hU hUc elU (hu k))
    (sdu hU hUc elU hv) (hlim.mono hUO) i hXl
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open Poincare.Analysis.Sobolev.aOi
open Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Elliptic.Iteration
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem aenV {Ω V : Set E}
    (B : apg d Ω) {u f : E → ℝ}
    (heq : bBZ V (b9e B.a (fun j => aeK j u)) f) :
    ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ x in V, B.aT5 u φ x) = ∫ x in V, f x * φ x := by
  intro φ hφ hφc hφV
  have h := heq φ hφ hφc hφV
  convert h using 1
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [apg.aT5, b9e,
    aeK, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [B.symm]
omit [NeZero d] in
private theorem aenW
    (A : E → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j))
    {u f : E → ℝ} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f) (k : Fin d) :
    ContDiff ℝ ∞ (euN A (fun j => aeK j u)
      (fun i j => aeK i (aeK j u)) (aeK k f) k) := by
  apply ContDiff.add (aF7 hf k)
  apply ContDiff.sum
  intro i hi
  apply ContDiff.sum
  intro j hj
  exact ((aF7 (hA i j) k).mul (aF7 (aF7 hu j) i)).add
    ((aF7 (aF7 (hA i j) k) i).mul (aF7 hu j))
omit [NeZero d] in
private theorem aenX {V : Set E} (hV : IsOpen V)
    (A : E → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j))
    {u f : E → ℝ} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (heq : bBZ V (b9e A (fun j => aeK j u)) f) (k : Fin d) :
    bBZ V (b9e A (fun j => aeK j (aeK k u)))
      (euN A (fun j => aeK j u)
        (fun i j => aeK i (aeK j u)) (aeK k f) k) := by
  have hlocal {v : E → ℝ} (hv : Continuous v) : LocallyIntegrable v (volume.restrict V) :=
    hv.locallyIntegrable.mono_measure Measure.restrict_le_self
  have hdiff := sdO hV k hA
    (fun j => hlocal (aF7 hu j).continuous)
    (fun i j => hlocal (aF7 (aF7 hu j) i).continuous)
    (hlocal (aF7 hf k).continuous)
    (fun i j => aaK.of_contDiff (i := i) hV
      ((aF7 hu j).of_le (by simp)))
    (aaK.of_contDiff (i := k) hV (hf.of_le (by simp))) heq
  apply hdiff.kLe
  intro i
  exact Eventually.of_forall fun x => by
    unfold b9e
    apply Finset.sum_congr rfl
    intro j hj
    change A x i j * aeK k (aeK j u) x =
      A x i j * aeK j (aeK k u) x
    exact congrArg (fun v : E → ℝ => A x i j * v x) (fDY hu k j)
theorem aenT
    {Ω : Set E} (B : apg d Ω) (k : ℕ)
    {V W : Set E} (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (hW : IsOpen W) (hWc : IsCompact (closure W)) (hWV : closure W ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : E → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ f →
      bBZ V (b9e B.a (fun j => aeK j u)) f →
      avl 2 W (k + 2) u ≤ ENNReal.ofReal C *
        (avl 2 V 0 u + avl 2 V k f) := by
  induction k generalizing V W with
  | zero =>
      obtain ⟨C, hC, hbound⟩ := aenY B hV hVc hVΩ hW hWc hWV
      refine ⟨C, hC, ?_⟩
      intro u f hu hf heq
      exact hbound hu ((d1Y hf.continuous hVc).mono_measure
        (Measure.restrict_mono subset_closure le_rfl)) (aenV B heq)
  | succ k ih =>
      obtain ⟨U, hU, hWU, hUV⟩ := hWc.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hWV)
      have hUc : IsCompact (closure U) :=
        hVc.of_isClosed_subset isClosed_closure (hUV.trans subset_closure)
      have hUΩ : closure U ⊆ Ω := hUV.trans (subset_closure.trans hVΩ)
      obtain ⟨A, hA, bFZ⟩ := ih hV hVc hVΩ hU hUc hUV
      obtain ⟨H, hH, hpartial⟩ := ih hU hUc hUΩ hW hWc hWU
      choose D hD hcomm using fun i => aenJ hU hUc B.a B.bxB k i
      let coeff : Fin d → ℝ := fun i => H * (A + D i * (A + 1))
      have hcoeff (i : Fin d) : 0 ≤ coeff i :=
        mul_nonneg hH (add_nonneg hA (mul_nonneg (hD i) (add_nonneg hA zero_le_one)))
      let C : ℝ := 1 + ∑ i, coeff i
      refine ⟨C, add_nonneg zero_le_one (Finset.sum_nonneg (fun i hi => hcoeff i)), ?_⟩
      intro u f hu hf heq
      let T := avl 2 V 0 u + avl 2 V (k + 1) f
      let source : Fin d → E → ℝ := fun i =>
        euN B.a (fun j => aeK j u)
          (fun a b => aeK a (aeK b u)) (aeK i f) i
      have fb7 := heq.restrict (subset_closure.trans hUV)
      have huU : avl 2 U (k + 2) u ≤ ENNReal.ofReal A * T := by
        apply (bFZ hu hf heq).trans
        dsimp [T]
        gcongr
        exact nEF (Nat.le_succ k) f
      have hfU : avl 2 U (k + 1) f ≤ T :=
        (jbi (subset_closure.trans hUV) 2 (k + 1) f).trans le_add_self
      have aenZ (i : Fin d) : avl 2 U 0 (aeK i u) ≤
          ENNReal.ofReal A * T :=
        ((g3Y 0 i hu).trans
          (nEF (by omega : 1 ≤ k + 2) u)).trans huU
      have hsource (i : Fin d) : avl 2 U k (source i) ≤
          ENNReal.ofReal (D i * (A + 1)) * T := by
        apply (hcomm i hu hf).trans
        calc
          ENNReal.ofReal (D i) *
              (avl 2 U (k + 2) u + avl 2 U (k + 1) f) ≤
              ENNReal.ofReal (D i) * (ENNReal.ofReal A * T + T) := by gcongr
          _ = ENNReal.ofReal (D i * (A + 1)) * T := by
            rw [ENNReal.ofReal_mul (hD i), ENNReal.ofReal_add hA zero_le_one,
              ENNReal.ofReal_one]
            ring
      have hpart (i : Fin d) : avl 2 W (k + 2) (aeK i u) ≤
          ENNReal.ofReal (coeff i) * T := by
        have h := hpartial (aF7 hu i)
          (aenW B.a B.bxB hu hf i)
          (aenX hU B.a B.bxB hu hf fb7 i)
        apply h.trans
        calc
          ENNReal.ofReal H *
              (avl 2 U 0 (aeK i u) + avl 2 U k (source i)) ≤
              ENNReal.ofReal H *
                (ENNReal.ofReal A * T + ENNReal.ofReal (D i * (A + 1)) * T) := by
                  exact mul_le_mul_of_nonneg_left (add_le_add (aenZ i) (hsource i)) zero_le
          _ = ENNReal.ofReal (coeff i) * T := by
            dsimp [coeff]
            rw [ENNReal.ofReal_mul hH,
              ENNReal.ofReal_add hA (mul_nonneg (hD i) (by positivity))]
            ring
      have hu0 : avl 2 W 0 u ≤ T :=
        (jbi (subset_closure.trans hWV) 2 0 u).trans le_self_add
      have dAx := kCM
        (Ω := W) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (k + 2) hu
      have horder : k + 1 + 2 = k + 2 + 1 := by omega
      rw [horder]
      apply dAx.trans
      apply (add_le_add hu0 (Finset.sum_le_sum (fun i hi => hpart i))).trans_eq
      dsimp [C]
      rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg (fun i hi => hcoeff i)),
        ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun i hi => hcoeff i),
        add_mul, one_mul, Finset.sum_mul]
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
namespace Poincare.ODE
open Set Metric
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem aexF
    {U : Set E} {F : E → E} {C T : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ y ∈ U, ‖F y‖ ≤ C) {γ : ℝ → E}
    (hγ : ∀ t ∈ Icc 0 T, γ t ∈ U ∧
      HasDerivWithinAt γ (F (γ t)) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : dist (γ t) (γ 0) ≤ C * t := by
  have hlip := (convex_Icc (0 : ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (C := ⟨C, hC⟩) (fun s hs => (hγ s hs).2)
    (fun s hs => show ‖F (γ s)‖₊ ≤ ⟨C, hC⟩ from hbound (γ s) (hγ s hs).1)
  have hb : dist (γ t) (γ 0) ≤ C * dist t 0 :=
    hlip.dist_le_mul t ht 0 ⟨le_rfl, ht.1.trans ht.2⟩
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] using hb
variable [FiniteDimensional ℝ E]
theorem aexG
    {U : Set E} (hU : IsOpen U) {F : E → E} (hF : ContDiffOn ℝ ∞ F U)
    {p x : E} {R C T : ℝ} (hball : closedBall p R ⊆ U)
    (hC : 0 ≤ C) (hbound : ∀ y ∈ U, ‖F y‖ ≤ C) (hT : 0 ≤ T)
    (aby : dist x p + C * T ≤ R) :
    ∃ γ : ℝ → E, γ 0 = x ∧
      ∀ t ∈ Icc 0 T, γ t ∈ U ∧ dist (γ t) p ≤ dist x p + C * t ∧
        HasDerivWithinAt γ (F (γ t)) (Icc 0 T) t := by
  have hx : x ∈ closedBall p R := by
    apply (mem_closedBall).mpr
    nlinarith [mul_nonneg hC hT]
  have hdist {t : ℝ} {γ : ℝ → E} (oC : γ 0 = x)
      (hγ : ∀ r ∈ Icc 0 t, γ r ∈ U ∧ HasDerivWithinAt γ (F (γ r)) (Icc 0 t) r)
      (ht : 0 ≤ t) : dist (γ t) p ≤ dist x p + C * t := by
    have hb := aexF hC hbound hγ ⟨ht, le_rfl⟩
    have hh := dist_triangle (γ t) (γ 0) p
    rw [oC] at hb hh
    linarith
  obtain ⟨γ, oC, hγ⟩ := aexH hU
    (isCompact_closedBall p R) hball hF hx hT (fun t ht γ oC hγ => by
      apply (hdist oC hγ ht.1).trans
      nlinarith [mul_le_mul_of_nonneg_left ht.2 hC])
  refine ⟨γ, oC, fun t ht => ⟨(hγ t ht).1, ?_, (hγ t ht).2⟩⟩
  exact hdist oC (fun r hr => ⟨(hγ r ⟨hr.1, hr.2.trans ht.2⟩).1,
    (hγ r ⟨hr.1, hr.2.trans ht.2⟩).2.mono (Icc_subset_Icc_right ht.2)⟩) ht.1
end Poincare.ODE
end
end
section
set_option autoImplicit true
noncomputable section
namespace Poincare.ODE.aOT
open Set Filter Metric
open scoped ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem siR
    {V : E → E} (hV : ContDiff ℝ ∞ V) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (V (γ t)) t)
    (e : OpenPartialHomeomorph (ℝ × ℝ) E)
    (he : ∀ s t, (s, t) ∈ e.source →
      HasDerivAt (fun u => e (s, u)) (V (e (s, t))) t)
    {ε : ℝ} (hε : 0 < ε)
    (agg : Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source)
    {a s : ℝ} (hs : s ∈ Ioo (-ε) ε) (ha : γ a = e (s, 0)) :
    ∀ t ∈ Ioo (-ε) ε, γ (a + t) = e (s, t) := by
  have hleft : ∀ t ∈ Ioo (-ε) ε,
      γ (a + t) ∈ (univ : Set E) ∧
        HasDerivAt (fun u => γ (a + u)) (V (γ (a + t))) t := by
    intro t _
    refine ⟨mem_univ _, ?_⟩
    simpa only [Function.comp_def, one_smul, id_eq] using
      (hγ (a + t)).scomp t ((hasDerivAt_id t).const_add a)
  apply Poincare.ODE.dsG isOpen_univ hV.contDiffOn
    isOpen_Ioo (convex_Ioo (-ε) ε).isPreconnected hleft
    (fun t ht => ⟨mem_univ _, he s t (agg ⟨hs, ht⟩)⟩)
    (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, hε⟩)
  simpa only [add_zero] using ha
theorem aeyq
    {V : E → E} (hV : ContDiff ℝ ∞ V) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (V (γ t)) t)
    (e : OpenPartialHomeomorph (ℝ × ℝ) E)
    (he : ∀ s t, (s, t) ∈ e.source →
      HasDerivAt (fun u => e (s, u)) (V (e (s, t))) t)
    {ε r : ℝ} (hr : 0 < r) (hrε : r < ε)
    (agg : Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source)
    (hp : MapClusterPt (e (0, 0)) atTop γ) :
    ∀ T : ℝ, ∃ t > T, ∃ s ∈ Icc (-r) r, γ t = e (s, 0) := by
  have hε : 0 < ε := hr.trans hrε
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have he0 : (0, 0) ∈ e.source := agg ⟨hzero, hzero⟩
  let O : Set E := e.target ∩ e.symm ⁻¹' (Ioo (-r) r ×ˢ Ioo (-ε) ε)
  have hO : IsOpen O :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (isOpen_Ioo.prod isOpen_Ioo)
  have hpO : e (0, 0) ∈ O := by
    refine ⟨e.map_source he0, ?_⟩
    change e.symm (e (0, 0)) ∈ Ioo (-r) r ×ˢ Ioo (-ε) ε
    rw [e.left_inv he0]
    exact ⟨⟨by linarith, hr⟩, hzero⟩
  intro T
  have aIB : ∃ᶠ n : ℝ in atTop, γ n ∈ O :=
    (mapClusterPt_iff_frequently.mp hp) O (hO.mem_nhds hpO)
  obtain ⟨n, hnO, hn⟩ :=
    (aIB.and_eventually (eventually_gt_atTop (T + ε))).exists
  let s : ℝ := (e.symm (γ n)).1
  let u : ℝ := (e.symm (γ n)).2
  have hs : s ∈ Ioo (-r) r := hnO.2.1
  have hsε : s ∈ Ioo (-ε) ε := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hu : u ∈ Ioo (-ε) ε := hnO.2.2
  have jcg : γ n = e (s, u) := (e.right_inv hnO.1).symm
  let α : ℝ → E := fun t => γ (n + t - u)
  have hα : ∀ t ∈ Ioo (-ε) ε,
      α t ∈ (univ : Set E) ∧ HasDerivAt α (V (α t)) t := by
    intro t _
    refine ⟨mem_univ _, ?_⟩
    simpa only [α, Function.comp_def, one_smul, id_eq] using
      (hγ (n + t - u)).scomp t (((hasDerivAt_id t).const_add n).sub_const u)
  have oC : α u = e (s, u) := by simpa only [α, add_sub_cancel_right] using jcg
  have heq := Poincare.ODE.dsG isOpen_univ hV.contDiffOn
    isOpen_Ioo (convex_Ioo (-ε) ε).isPreconnected hα
    (fun t ht => ⟨mem_univ _, he s t (agg ⟨hsε, ht⟩)⟩) hu oC
  refine ⟨n - u, by linarith [hu.2], s, ⟨hs.1.le, hs.2.le⟩, ?_⟩
  simpa only [α, add_zero] using heq hzero
private theorem aeKC
    {r H : ℝ} (hr : 0 < r) (hH : 0 < H) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (adi : Icc (-r) r ×ˢ ({0} : Set ℝ) ⊆ U) :
    ∃ R h : ℝ, r < R ∧ 0 < h ∧ h < H ∧
      Icc (-R) R ×ˢ Icc (-h) h ⊆ U := by
  obtain ⟨δ, hδ, hδU⟩ :=
    (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open hU adi
  let h : ℝ := min (δ / 2) (H / 2)
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hhδ : h ≤ δ / 2 := min_le_left _ _
  have hhH : h < H := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨r + δ / 2, h, by linarith, hh, hhH, ?_⟩
  rintro ⟨s, u⟩ ⟨hs, hu⟩
  apply hδU
  have huδ : |u| ≤ δ := by
    apply abs_le.mpr
    constructor <;> linarith [hu.1, hu.2]
  by_cases hsl : s < -r
  · apply mem_cthickening_of_dist_le (s, u) (-r, 0) δ
      (Icc (-r) r ×ˢ ({0} : Set ℝ))
      ⟨⟨le_rfl, by linarith⟩, rfl⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_le_iff]
    exact ⟨abs_le.mpr ⟨by linarith [hs.1], by linarith⟩, huδ⟩
  · by_cases hsr : r < s
    · apply mem_cthickening_of_dist_le (s, u) (r, 0) δ
        (Icc (-r) r ×ˢ ({0} : Set ℝ))
        ⟨⟨by linarith, le_rfl⟩, rfl⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_le_iff]
      exact ⟨abs_le.mpr ⟨by linarith, by linarith [hs.2]⟩, huδ⟩
    · apply mem_cthickening_of_dist_le (s, u) (s, 0) δ
        (Icc (-r) r ×ˢ ({0} : Set ℝ))
        ⟨⟨le_of_not_gt hsl, le_of_not_gt hsr⟩, rfl⟩
      simpa only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
        max_le_iff, hδ.le, true_and] using huδ
theorem aeyr
    {V : E → E} (hV : ContDiff ℝ ∞ V) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (V (γ t)) t)
    (e : OpenPartialHomeomorph (ℝ × ℝ) E)
    (he : ∀ s t, (s, t) ∈ e.source →
      HasDerivAt (fun u => e (s, u)) (V (e (s, t))) t)
    {ε r : ℝ} (hr : 0 < r) (hrε : r < ε)
    (agg : Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source)
    (aqe : ∀ T : ℝ, ∃ t > T, ∃ s ∈ Icc (-r) r, γ t = e (s, 0)) :
    ∃ a b s₁ s₂ R h : ℝ,
      0 < a ∧ a + 2 * h < b ∧ r < R ∧ 0 < h ∧ h < ε / 8 ∧
      s₁ ∈ Icc (-r) r ∧ s₂ ∈ Icc (-r) r ∧
      Icc (-R) R ×ˢ Icc (-h) h ⊆ e.source ∧
      (∀ u ∈ Ioo (-ε) ε, γ (a + u) = e (s₁, u)) ∧
      (∀ u ∈ Ioo (-ε) ε, γ (b + u) = e (s₂, u)) ∧
      ∀ t ∈ Icc (a + h) (b - h),
        γ t ∉ e '' (Ioo (-R) R ×ˢ Ioo (-h) h) := by
  have hε : 0 < ε := hr.trans hrε
  have cQ : Icc (-r) r ⊆ Ioo (-ε) ε := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  let C : Set (ℝ × ℝ) := Icc (-r) r ×ˢ ({0} : Set ℝ)
  let S : Set E := e '' C
  have hC : IsCompact C := isCompact_Icc.prod isCompact_singleton
  have bth : C ⊆ e.source := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    have hu0 : u = 0 := hu
    subst u
    exact agg ⟨cQ hs, hzero⟩
  have hS : IsCompact S := hC.image_of_continuousOn (e.continuousOn.mono bth)
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨a, ha, s₁, hs₁, bgS⟩ := aqe 0
  have heqa := siR hV hγ e he hε agg (cQ hs₁) bgS
  have tO (t : ℝ) (ht : t ∈ Ioo a (a + ε)) : γ t ∉ S := by
    rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, hsu⟩
    have hu0 : u = 0 := hu
    subst u
    have htime : t - a ∈ Ioo (-ε) ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have heq : e (s₁, t - a) = e (s, 0) := by
      rw [← heqa (t - a) htime]
      simpa only [add_sub_cancel] using hsu.symm
    have aae := e.injOn (agg ⟨cQ hs₁, htime⟩) (bth ⟨hs, rfl⟩) heq
    have := congrArg Prod.snd aae
    change t - a = 0 at this
    linarith [ht.1]
  obtain ⟨c, hc, s₃, hs₃, bK1⟩ := aqe (a + ε)
  let A : Set ℝ := Icc (a + ε / 2) c ∩ γ ⁻¹' S
  have hA : IsCompact A := isCompact_Icc.inter_right (hS.isClosed.preimage hγc)
  have hcA : c ∈ A := ⟨⟨by linarith, le_rfl⟩, ⟨(s₃, 0), ⟨hs₃, rfl⟩, bK1.symm⟩⟩
  obtain ⟨b, hb⟩ := hA.exists_isLeast ⟨c, hcA⟩
  have hbmin : a + ε / 2 ≤ b := hb.1.1.1
  have hbc : b ≤ c := hb.1.1.2
  have hab : a < b := by linarith
  obtain ⟨⟨s₂, u₂⟩, ⟨hs₂, hu₂⟩, aeKD⟩ := hb.1.2
  have hu₂0 : u₂ = 0 := hu₂
  subst u₂
  change s₂ ∈ Icc (-r) r at hs₂
  have heqb := siR hV hγ e he hε agg (cQ hs₂) aeKD.symm
  have aAb (t : ℝ) (ht : t ∈ Ioo a b) : γ t ∉ S := by
    intro htS
    by_cases mgb : t < a + ε
    · exact tO t ⟨ht.1, mgb⟩ htS
    · have htA : t ∈ A := ⟨⟨by linarith, ht.2.le.trans hbc⟩, htS⟩
      exact (not_lt_of_ge (hb.2 htA)) ht.2
  let K : Set E := γ '' Icc (a + ε / 8) (b - ε / 8)
  have hK : IsCompact K := isCompact_Icc.image hγc
  have hKS : Disjoint K S := by
    rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ htS
    exact aAb t ⟨by linarith [ht.1], by linarith [ht.2]⟩ htS
  let N : Set (ℝ × ℝ) := e.source ∩ e ⁻¹' Kᶜ
  have hN : IsOpen N :=
    e.continuousOn.isOpen_inter_preimage e.open_source hK.isClosed.isOpen_compl
  have hCN : C ⊆ N := by
    intro z hz
    refine ⟨bth hz, ?_⟩
    exact fun hzK => Set.disjoint_left.mp hKS hzK ⟨z, hz, rfl⟩
  obtain ⟨R, h, hrR, hh, hhε, afm⟩ :=
    aeKC hr (show 0 < ε / 8 by positivity) hN hCN
  have siS : Icc (-R) R ×ˢ Icc (-h) h ⊆ e.source :=
    fun z hz => (afm hz).1
  refine ⟨a, b, s₁, s₂, R, h, ha, by linarith, hrR, hh, hhε,
    hs₁, hs₂, siS, heqa, heqb, ?_⟩
  intro t ht ghA
  obtain ⟨⟨s, u⟩, ⟨hs, hu⟩, hsu⟩ := ghA
  have siT : (s, u) ∈ Icc (-R) R ×ˢ Icc (-h) h :=
    ⟨⟨hs.1.le, hs.2.le⟩, ⟨hu.1.le, hu.2.le⟩⟩
  have siU := siS siT
  by_cases g2C : t < a + ε / 8
  · have htime : t - a ∈ Ioo (-ε) ε := by
      constructor <;> linarith [ht.1]
    have heq : e (s₁, t - a) = e (s, u) := by
      rw [← heqa (t - a) htime]
      simpa only [add_sub_cancel] using hsu.symm
    have hc := congrArg Prod.snd
      (e.injOn (agg ⟨cQ hs₁, htime⟩) siU heq)
    change t - a = u at hc
    linarith [ht.1, hu.2]
  · by_cases dUZ : b - ε / 8 < t
    · have htime : t - b ∈ Ioo (-ε) ε := by
        constructor <;> linarith [ht.2]
      have heq : e (s₂, t - b) = e (s, u) := by
        rw [← heqb (t - b) htime]
        simpa only [add_sub_cancel] using hsu.symm
      have hc := congrArg Prod.snd
        (e.injOn (agg ⟨cQ hs₂, htime⟩) siU heq)
      change t - b = u at hc
      linarith [ht.2, hu.1]
    · apply (afm siT).2
      rw [hsu]
      exact mem_image_of_mem γ ⟨le_of_not_gt g2C, le_of_not_gt dUZ⟩
end Poincare.ODE.aOT
end
end
section
set_option autoImplicit true
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ} {U : Set (l9 n)}
private theorem e7k (hU : IsOpen U) {f : l9 n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) :
    ContDiffOn ℝ ∞ (wW i f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
private theorem e7l {f g : l9 n → ℝ} {z : l9 n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : Fin n) :
    wW i (fun y => f y * g y) z =
      wW i f z * g z + f z * wW i g z := by
  simp only [wW, fderiv_fun_mul hf hg, add_apply,
    smul_apply, smul_eq_mul]
  ring
private theorem i9I {f g : l9 n → ℝ} {z : l9 n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : Fin n) :
    wW i (fun y => f y + g y) z =
      wW i f z + wW i g z := by
  simp only [wW, fderiv_fun_add hf hg, add_apply]
private theorem ad2P (hU : IsOpen U) {f g : l9 n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {z : l9 n} (hz : z ∈ U) (i j : Fin n) :
    wW j (wW i (fun y => f y * g y)) z =
      wW j (wW i f) z * g z +
      wW i f z * wW j g z +
      wW j f z * wW i g z +
      f z * wW j (wW i g) z := by
  have hdiff {v : l9 n → ℝ} (hv : ContDiffOn ℝ ∞ v U) :
      DifferentiableAt ℝ v z := (hv.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have heq : wW i (fun y => f y * g y) =ᶠ[𝓝 z]
      (fun y => wW i f y * g y + f y * wW i g y) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact e7l ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
      ((hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) i
  unfold wW at heq ⊢
  rw [heq.fderiv_eq]
  change wW j (fun y => wW i f y * g y +
    f y * wW i g y) z = _
  rw [i9I (f := fun y => wW i f y * g y)
    (g := fun y => f y * wW i g y)
    ((hdiff (e7k hU hf i)).fun_mul (hdiff hg))
    ((hdiff hf).fun_mul (hdiff (e7k hU hg i))) j,
    e7l (hdiff (e7k hU hf i)) (hdiff hg),
    e7l (hdiff hf) (hdiff (e7k hU hg i))]
  simp only [wW]
  change (fderiv ℝ (fun y => fderiv ℝ f y (ajA i)) z (ajA j)) * g z +
      fderiv ℝ f z (ajA i) * fderiv ℝ g z (ajA j) +
      (fderiv ℝ f z (ajA j) * fderiv ℝ g z (ajA i) +
      f z * fderiv ℝ (fun y => fderiv ℝ g y (ajA i)) z (ajA j)) = _
  ring
def dDB (a : Fin n → Fin n → l9 n → ℝ)
    (b : Fin n → l9 n → ℝ) : Coefficients n where
  principal := a
  drift i z := b i z - ∑ j, (wW j (a i j) z + wW j (a j i) z)
  zeroth z :=
    (∑ i, wW i (fun y => b i y -
      ∑ j, (wW j (a i j) y + wW j (a j i) y)) z) +
    ∑ i, ∑ j, wW j (wW i (a i j)) z
theorem lGJ (hU : IsOpen U)
    {a : Fin n → Fin n → l9 n → ℝ} {b : Fin n → l9 n → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U) :
    (dDB a b).bv3 U := by
  have hd (i) : ContDiffOn ℝ ∞ ((dDB a b).drift i) U := by
    apply (hb i).sub
    apply ContDiffOn.sum
    intro j _
    exact (e7k hU (ha i j) j).add (e7k hU (ha j i) j)
  refine ⟨ha, hd, ?_⟩
  apply ContDiffOn.add
  · apply ContDiffOn.sum
    intro i _
    exact e7k hU (hd i) i
  · apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    exact e7k hU (e7k hU (ha i j) i) j
theorem lGI (hU : IsOpen U)
    {a : Fin n → Fin n → l9 n → ℝ} {b : Fin n → l9 n → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U)
    {φ : l9 n → ℝ} (hφ : ContDiffOn ℝ ∞ φ U)
    {z : l9 n} (hz : z ∈ U) :
    (dDB a b).adjoint φ z =
      -ait φ z - (∑ i, ∑ j, a i j z * wW j (wW i φ) z) -
        ∑ i, b i z * wW i φ z := by
  have hd := (lGJ hU ha hb).2.1
  have fO (i) := e7l
    ((hd i).contDiffAt (hU.mem_nhds hz) |>.differentiableAt (by simp))
    (hφ.contDiffAt (hU.mem_nhds hz) |>.differentiableAt (by simp)) i
  have mD : (∑ i, ∑ j, wW i (a i j) z * wW j φ z) =
      ∑ i, ∑ j, wW j (a j i) z * wW i φ z := by
    rw [Finset.sum_comm]
  simp only [Coefficients.adjoint, fO]
  dsimp only [dDB]
  simp only [ad2P hU (ha _ _) hφ hz, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_mul, sub_mul, add_mul]
  rw [mD]
  ring
theorem Coefficients.pha (C : Coefficients n)
    (φ : l9 n → ℝ) {z : l9 n} (hz : z ∉ tsupport φ) :
    C.adjoint φ z = 0 := by
  have hd {f : l9 n → ℝ} (hs : tsupport f ⊆ tsupport φ)
      (v : l9 n) : fderiv ℝ f z v = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ f x v) (fun h => hz (hs
      (tsupport_fderiv_apply_subset ℝ v h)))
  have ha (i j : Fin n) :
      wW j (wW i (fun y => C.principal i j y * φ y)) z = 0 := by
    apply hd (v := ajA j)
    exact (tsupport_fderiv_apply_subset ℝ (ajA i)).trans tsupport_mul_subset_right
  have hb (i : Fin n) : wW i (fun y => C.drift i y * φ y) z = 0 :=
    hd tsupport_mul_subset_right _
  simp only [Coefficients.adjoint, ha, hb, Finset.sum_const_zero,
    ait, hd Subset.rfl, image_eq_zero_of_notMem_tsupport hz]
  ring
theorem wl6 (hU : IsOpen U)
    {a : Fin n → Fin n → l9 n → ℝ} {b : Fin n → l9 n → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U)
    (hpos : ∀ z ∈ U, ∀ ξ : Euclid n, ξ ≠ 0 →
      0 < ∑ i, ∑ j, a i j z * ξ i * ξ j)
    {u : l9 n → ℝ} (hu : ContinuousOn u U)
    (hw : ∀ φ : l9 n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∫ z in U, u z * (-ait φ z -
        (∑ i, ∑ j, a i j z * wW j (wW i φ) z) -
        ∑ i, b i z * wW i φ z)) = 0) :
    ContDiffOn ℝ ∞ u U := by
  apply ad2N hU
    (C := dDB a b) (lGJ hU ha hb) hpos hu
  refine ⟨hu.locallyIntegrableOn hU.measurableSet, ?_⟩
  intro φ hφ hφc hφU
  calc
    (∫ z, u z * (dDB a b).adjoint φ z) =
        ∫ z in U, u z * (dDB a b).adjoint φ z := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [Coefficients.pha _ _
        (fun hs => hz (hφU hs)), mul_zero]
    _ = ∫ z in U, u z * (-ait φ z -
        (∑ i, ∑ j, a i j z * wW j (wW i φ) z) -
        ∑ i, b i z * wW i φ z) := by
      apply setIntegral_congr_fun hU.measurableSet
      intro z hz
      dsimp only
      rw [lGI hU ha hb hφ.contDiffOn hz]
    _ = 0 := hw φ hφ hφc hφU
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma nMw (D : aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (w : M → ℝ) (x : M) :
    w x * ((D.laplacian f x) ^ 2 -
      (∑ i, ∑ j, (D.k8 f x
        (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) -
      D.e4 x (D.gradient f x) (D.gradient f x)) =
    w x * (D.laplacian f x) ^ 2 +
      w x * g.inner x (D.gradient (D.laplacian f) x) (D.gradient f x) -
      (1 / 2 : ℝ) * (w x * D.laplacian
        (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x) := by
  have hb := D.d2w hf x
  rw [← D.aha] at hb
  have h := congrArg (fun z : ℝ => w x * z) hb
  nlinarith only [h]
variable [MeasurableSpace M] [BorelSpace M] [T3Space M]
lemma sqQ (D : aO g)
    {w f : M → ℝ} (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hwc : HasCompactSupport w) :
    Integrable (fun x => w x * ((D.laplacian f x) ^ 2 -
      (∑ i, ∑ j, (D.k8 f x
        (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) -
      D.e4 x (D.gradient f x) (D.gradient f x))) g.e6 := by
  simp_rw [nMw D hf w]
  apply Integrable.sub
  · apply Integrable.add
    · exact (hw.continuous.mul ((D.bBM hf).pow 2).continuous).integrable_of_hasCompactSupport
        hwc.mul_right
    · exact (hw.continuous.mul
        (D.bsj (D.bBM hf) hf)).integrable_of_hasCompactSupport
        hwc.mul_right
  · exact (D.c67 hw (D.bBL hf hf) hwc).const_mul _
theorem sqR (D : aO g)
    {w f : M → ℝ} (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hwc : HasCompactSupport w) :
    (∫ x, w x * ((D.laplacian f x) ^ 2 -
      (∑ i, ∑ j, (D.k8 f x
        (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) -
      D.e4 x (D.gradient f x) (D.gradient f x)) ∂g.e6) =
    ∫ x, (1 / 2 : ℝ) * g.inner x (D.gradient w x)
        (D.gradient (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x) -
      D.laplacian f x * g.inner x (D.gradient w x) (D.gradient f x)
      ∂g.e6 := by
  let q := fun x => g.inner x (D.gradient f x) (D.gradient f x)
  let A := fun x => w x * (D.laplacian f x) ^ 2
  let B := fun x => w x * g.inner x (D.gradient (D.laplacian f) x) (D.gradient f x)
  let C := fun x => D.laplacian f x * g.inner x (D.gradient w x) (D.gradient f x)
  let Q := fun x => w x * D.laplacian q x
  let E := fun x => g.inner x (D.gradient w x) (D.gradient q x)
  have hl := D.bBM hf
  have hq : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q := D.bBL hf hf
  have hA : Integrable A g.e6 :=
    (hw.continuous.mul (hl.pow 2).continuous).integrable_of_hasCompactSupport hwc.mul_right
  have hB : Integrable B g.e6 :=
    (hw.continuous.mul (D.bsj hl hf)).integrable_of_hasCompactSupport
      hwc.mul_right
  have hC : Integrable C g.e6 :=
    (hl.continuous.mul (D.bsj hw hf)).integrable_of_hasCompactSupport
      (D.cXZ hwc f).mul_left
  have hQ : Integrable Q g.e6 := D.c67 hw hq hwc
  have hE : Integrable E g.e6 := D.c66 hw hq hwc
  have aqU : (∫ x, A x ∂g.e6) =
      -((∫ x, B x ∂g.e6) + ∫ x, C x ∂g.e6) := by
    have hp := D.kGp (hw.mul hl) hf hwc.mul_right
    have heq (x : M) :
        g.inner x (D.gradient (fun y => w y * D.laplacian f y) x) (D.gradient f x) =
          B x + C x := by
      rw [D.biq ((hw x).mdifferentiableAt (by simp))
        ((hl x).mdifferentiableAt (by simp))]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, B, C]
    simp only [Pi.mul_def, heq] at hp
    rw [integral_add hB hC] at hp
    simpa only [A, pow_two, mul_assoc] using hp
  have sqS : (∫ x, Q x ∂g.e6) = -(∫ x, E x ∂g.e6) :=
    D.kGp hw hq hwc
  calc
    _ = ∫ x, A x + B x - (1 / 2 : ℝ) * Q x ∂g.e6 := by
      apply integral_congr_ae
      exact Eventually.of_forall (nMw D hf w)
    _ = ((∫ x, A x ∂g.e6) + ∫ x, B x ∂g.e6) -
        (1 / 2 : ℝ) * ∫ x, Q x ∂g.e6 := by
      have hsub := integral_sub (hA.add hB) (hQ.const_mul (1 / 2 : ℝ))
      simp only [Pi.add_apply] at hsub
      rw [hsub, integral_add hA hB, integral_const_mul]
    _ = (1 / 2 : ℝ) * (∫ x, E x ∂g.e6) - ∫ x, C x ∂g.e6 := by
      rw [aqU, sqS]
      ring
    _ = _ := by
      rw [integral_sub (hE.const_mul _) hC, integral_const_mul]
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T3Space M] [T3Space N] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace N] [BorelSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N]
theorem nMJ
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (hinner : ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
      g.inner x v w = h.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x w))
    (p : M) :
    let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
    let E := Poincare.eG5 e p
    let gC := g.aFF p
    let hC := h.aFF (e p)
    (∀ (x : C) (v w : TangentSpace (𝓡 n) x),
      gC.inner x v w = hC.inner (E x) (mfderiv (𝓡 n) (𝓡 n) E x v)
        (mfderiv (𝓡 n) (𝓡 n) E x w)) ∧
    (∀ x y : C, hC.edist (E x) (E y) = gC.edist x y) ∧
    MeasurePreserving E gC.e6 hC.e6 ∧
    (∀ x : C, gC.abj.aF x =
      hC.abj.aF (E x)) ∧
    (∀ K : C → ℝ,
      (∫ x, K x ∂gC.e6) = ∫ y, K (E.symm y) ∂hC.e6) ∧
    ∀ Ψ : ℝ → ℝ,
      (∫ x, Ψ (gC.abj.aF x) ∂gC.e6) =
        ∫ y, Ψ (hC.abj.aF y) ∂hC.e6 := by
  dsimp only
  let E := Poincare.eG5 e p
  let gC := g.aFF p
  let hC := h.aFF (e p)
  have hm (x : Poincare.atD (EuclideanSpace ℝ (Fin n)) p)
      (v w : TangentSpace (𝓡 n) x) :
      gC.inner x v w = hC.inner (E x)
        (mfderiv (𝓡 n) (𝓡 n) E x v) (mfderiv (𝓡 n) (𝓡 n) E x w) := by
    simpa only [one_mul] using (g.syF h e
      (a := 1) (fun x v w => by simpa only [one_mul] using (hinner x v w).symm)
      p x v w).symm
  have hd := gC.dLZ hC E hm
  refine ⟨hm, hd, ?_, ?_, ?_, ?_⟩
  · exact gC.eG6 hC E.toEquiv hd
  · intro x
    exact gC.abj.av9 hC.abj
      isOpen_univ E.contMDiff.contMDiffOn (fun x _ => hm x) (mem_univ x)
  · intro K
    have hint := gC.gkz hC E.toEquiv hd (K ∘ E.symm)
    change (∫ x, K (E.symm (E x)) ∂gC.e6) =
      ∫ y, K (E.symm y) ∂hC.e6 at hint
    simpa only [Diffeomorph.symm_apply_apply] using hint
  · exact fun Ψ => gC.abj.kGm
      hC.abj E hm Ψ
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology
theorem PoincareMT.RiemannianMetric.swF
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + k))) M]
    [IsManifold (𝓡 (m + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m + k) M)
    {f : M → Fin k → ℝ} (hf : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (U : Opens M) (hreg : ∀ x ∈ U, Function.Surjective
      (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) f x)) (c : Fin k → ℝ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + k))) = m + k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    let L := afj f U c
    let incl := abe f U c
    let gL := g.aoz hf U hreg c
    ∀ p : L, ∃ V : Opens M,
      (V : Set M) ⊆ U ∧ incl ⁻¹' (V : Set M) = connectedComponent p ∧
      ∃ a2w : ∀ x ∈ V, Function.Surjective
        (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) f x),
        letI := ajb (m := m) hf V a2w c
        letI := akU (m := m) hf V a2w c
        let C := Poincare.atD (EuclideanSpace ℝ (Fin m)) p
        let gC := gL.aFF p
        let gV := g.aoz hf V a2w c
        ∃ e : C ≃ₘ⟮𝓡 m, 𝓡 m⟯ afj f V c,
          (∀ x : C, abe f V c (e x) = incl x.val) ∧
          ConnectedSpace (afj f V c) ∧
          (IsCompact (connectedComponent p) → CompactSpace (afj f V c)) ∧
          (∀ (x : C) (v w : TangentSpace (𝓡 m) x),
            gV.inner (e x) (mfderiv (𝓡 m) (𝓡 m) e x v)
              (mfderiv (𝓡 m) (𝓡 m) e x w) = gC.inner x v w) ∧
          (∀ x y : C, gV.edist (e x) (e y) = gC.edist x y) ∧
          MeasurePreserving e gC.e6 gV.e6 ∧
          (∀ x : C, gC.abj.aF x =
            gV.abj.aF (e x)) ∧
          ∀ F : afj f V c → ℝ,
            (∫ x, F (e x) ∂gC.e6) = ∫ y, F y ∂gV.e6 := by
  classical
  dsimp only
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + k))) = m + k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let L := afj f U c
  let incl := abe f U c
  let gL := g.aoz hf U hreg c
  intro p
  let C := Poincare.atD (EuclideanSpace ℝ (Fin m)) p
  obtain ⟨A, hA, hAC⟩ := (b8O f U c).isInducing.isOpen_iff.mp C.isOpen
  let V : Opens M := ⟨A ∩ U, hA.inter U.isOpen⟩
  have hVU : (V : Set M) ⊆ U := inter_subset_right
  have hVC : incl ⁻¹' (V : Set M) = connectedComponent p := by
    ext x
    change (incl x ∈ A ∧ incl x ∈ U) ↔ x ∈ C
    have hx : incl x ∈ U := x.1.2
    rw [and_iff_left hx]
    change x ∈ incl ⁻¹' A ↔ x ∈ C
    rw [hAC]
    rfl
  have a2w : ∀ x ∈ V, Function.Surjective
      (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) f x) :=
    fun x hx => hreg x (hVU hx)
  refine ⟨V, hVU, hVC, a2w, ?_⟩
  let := ajb (m := m) hf V a2w c
  let := akU (m := m) hf V a2w c
  let LV := afj f V c
  let eHq := abe f V c
  let gC := gL.aFF p
  let gV := g.aoz hf V a2w c
  let E : C ≃ LV :=
    { toFun := fun x => ⟨⟨incl x.val, by
        change x.val ∈ incl ⁻¹' (V : Set M)
        rw [hVC]
        exact x.property⟩, x.val.property⟩
      invFun := fun y => ⟨⟨⟨eHq y, hVU y.1.2⟩, y.property⟩, by
        change (⟨⟨eHq y, hVU y.1.2⟩, y.property⟩ : L) ∈ connectedComponent p
        rw [← hVC]
        exact y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : C ≃ₘ⟮𝓡 m, 𝓡 m⟯ LV :=
    { E with
      contMDiff_toFun := by
        intro x
        apply (dwY (m := m) hf c V a2w E x).mpr
        exact ((aF1 hf U hreg c).comp contMDiff_subtype_val) x
      contMDiff_invFun := by
        apply (ContMDiff.subtypeVal_comp_iff C E.symm).mp
        intro y
        apply (dwY (m := m) hf c U hreg
          (Subtype.val ∘ E.symm) y).mpr
        exact aF1 hf V a2w c y }
  have hincl (x : C) : eHq (e x) = incl x.val := rfl
  have d7 (x : C) (v w : TangentSpace (𝓡 m) x) :
      gC.inner x v w = gV.inner (e x) (mfderiv (𝓡 m) (𝓡 m) e x v)
        (mfderiv (𝓡 m) (𝓡 m) e x w) := by
    have hcV := mfderiv_comp x
      ((aF1 hf V a2w c (e x)).mdifferentiableAt (by simp))
      (e.contMDiff.mdifferentiable (by simp) x)
    have hval : ContMDiff (𝓡 m) (𝓡 m) ∞ (Subtype.val : C → L) := contMDiff_subtype_val
    have hcC := mfderiv_comp x
      ((aF1 hf U hreg c x.val).mdifferentiableAt (by simp))
      (hval.mdifferentiable (by simp) x)
    have heq : eHq ∘ e = incl ∘ (Subtype.val : C → L) := rfl
    change mfderiv (𝓡 m) (𝓡 (m + k)) (eHq ∘ e) x = _ at hcV
    change mfderiv (𝓡 m) (𝓡 (m + k)) (incl ∘ (Subtype.val : C → L)) x = _ at hcC
    rw [heq, hcC] at hcV
    change gL.inner x.val
      (mfderiv (𝓡 m) (𝓡 m) (Subtype.val : C → L) x v)
      (mfderiv (𝓡 m) (𝓡 m) (Subtype.val : C → L) x w) = _
    rw [dMc, dMc]
    have hv := congrArg (fun A => A v) hcV
    have hw := congrArg (fun A => A w) hcV
    exact congrArg₂ (fun v w => g.inner (incl x.val) v w) hv hw
  have a49 := gC.dLZ gV e d7
  refine ⟨e, hincl, e.surjective.connectedSpace e.continuous, ?_,
    fun x v w => (d7 x v w).symm, a49, ?_, ?_, ?_⟩
  · intro hcompact
    let : CompactSpace C := isCompact_iff_compactSpace.mp hcompact
    exact e.toHomeomorph.compactSpace
  · exact gC.eG6 gV e.toEquiv a49
  · intro x
    exact gC.abj.av9 gV.abj
      isOpen_univ e.contMDiff.contMDiffOn (fun x _ => d7 x) (mem_univ x)
  · intro F
    exact gC.gkz gV e.toEquiv a49 F
end
section
open Set MeasureTheory PoincareMT
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle Topology
set_option backward.isDefEq.respectTransparency false
theorem PoincareMT.RiemannianMetric.syd
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m+k))) M] [IsManifold (𝓡 (m+k)) ∞ M]
    (g : RiemannianMetric (m+k) M) {f : M → Fin k → ℝ}
    (hf : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ f)
    (U V : TopologicalSpace.Opens M) (hVU : (V:Set M)⊆U)
    (hreg : ∀ x∈U, Function.Surjective (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) f x))
    (c : Fin k → ℝ) (F : M → ℝ) {I : Set ℝ}
    (kZ : IsProperMap (I.restrictPreimage (F ∘ abe f V c))) :
    let a2w := fun x hx => hreg x (hVU hx)
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k)))=m+k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    letI := ajb (m := m) hf V a2w c
    letI := akU (m := m) hf V a2w c
    let gU := g.aoz hf U hreg c
    let gV := g.aoz hf V a2w c
    let j : afj f V c → afj f U c := fun x =>
      ⟨⟨abe f V c x,hVU x.1.2⟩,x.2⟩
    ∀ a b : ℝ, Icc a b⊆I →
      (∀ Ψ : ℝ → ℝ,
        (∫ x in (F ∘ abe f V c) ⁻¹' Icc a b,
          Ψ (gV.abj.aF x) ∂gV.e6) =
        ∫ x in {x : afj f U c | abe f U c x∈V ∧
          F (abe f U c x)∈Icc a b},
          Ψ (gU.abj.aF x) ∂gU.e6) ∧
      ∀ K : afj f U c → ℝ,
        (∫ x in (F ∘ abe f V c) ⁻¹' Icc a b,
          K (j x) ∂gV.e6) =
        ∫ x in {x : afj f U c | abe f U c x∈V ∧
          F (abe f U c x)∈Icc a b}, K x ∂gU.e6 := by
  dsimp only
  let a2w := fun x hx => hreg x (hVU hx)
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k)))=m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let := ajb (m := m) hf V a2w c
  let := akU (m := m) hf V a2w c
  let gU := g.aoz hf U hreg c
  let gV := g.aoz hf V a2w c
  let j : afj f V c → afj f U c := fun x =>
    ⟨⟨abe f V c x,hVU x.1.2⟩,x.2⟩
  intro a b hab
  let A := (F ∘ abe f V c) ⁻¹' Icc a b
  have hA : IsCompact A := Poincare.bRN.dxc kZ hab
  have himage : j '' A = {x : afj f U c | abe f U c x∈V ∧
      F (abe f U c x)∈Icc a b} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.1.2,hz⟩
    · intro hx
      refine ⟨⟨⟨abe f U c x,hx.1⟩,x.2⟩,hx.2,?_⟩
      rfl
  obtain ⟨_,_,_,_,adx⟩ := g.nOF hf U V hVU hreg c
  obtain ⟨_,aiL,hscalar⟩ := adx A hA
  change j '' A = _ at himage
  constructor
  · intro Ψ
    have hs := hscalar Ψ
    change (∫ x in A, Ψ (gV.abj.aF x) ∂gV.e6) =
      ∫ x in j '' A, Ψ (gU.abj.aF x) ∂gU.e6 at hs
    rw [himage] at hs
    exact hs
  · intro K
    have hw := aiL K
    change (∫ x in A, K (j x) ∂gV.e6) =
      ∫ x in j '' A, K x ∂gU.e6 at hw
    rw [himage] at hw
    exact hw
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
set_option maxHeartbeats 400000 in
theorem PoincareMT.RiemannianMetric.sq5
    {m k : ℕ} {M : Type*} [TopologicalSpace M]
    [T3Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin ((m + 1) + k))) M]
    [IsManifold (𝓡 ((m + 1) + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric ((m + 1) + k) M)
    {f : M → Fin k → ℝ} {φ : M → ℝ}
    (hf : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (hφ : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ φ)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, Function.Surjective
      (mfderiv (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin k → ℝ) f x)) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
      (m + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
    letI (c : Fin k → ℝ) := ajb (m := m + 1) hf U hreg c
    letI (c : Fin k → ℝ) := akU (m := m + 1) hf U hreg c
    (∀ c : Fin k → ℝ, ∀ x : afj f U c,
      mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (φ ∘ abe f U c) x ≠ 0) →
    let joint := fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (φ y) (f y)
    ∃ aox : ∀ x ∈ U, Function.Surjective
        (mfderiv (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) joint x),
      ∃ a3K : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ joint,
      ∀ (c : Fin k → ℝ) (t : ℝ),
        let a9L := PoincareMT.RiemannianMetric.aoz hf U hreg c g
        let b4h := φ ∘ abe f U c
        let bVC := hφ.comp (aF1 (m := m + 1) hf U hreg c)
        ∃ oW : ∀ x : afj f U c, mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) b4h x ≠ 0,
          letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
            ⟨finrank_euclideanSpace_fin⟩
          letI := ahu bVC ⊤ (fun x _ => oW x) m t
          letI := alx bVC ⊤ (fun x _ => oW x) m t
          let cea := PoincareMT.RiemannianMetric.arI
            bVC ⊤ (fun x _ => oW x) t a9L
          letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
            m + (k + 1)) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
          letI := ajb (m := m) a3K U aox (Fin.cons t c)
          letI := akU (m := m) a3K U aox (Fin.cons t c)
          let b4i := PoincareMT.RiemannianMetric.Induced.aOU g
            (abe joint U (Fin.cons t c))
            (aF1 (m := m) a3K U aox (Fin.cons t c))
            (bRL (m := m) a3K U aox (Fin.cons t c))
          ∃ e : akZ b4h ⊤ t ≃ₘ⟮𝓡 m, 𝓡 m⟯ afj joint U (Fin.cons t c),
            e.toEquiv = jeh f φ U c t ∧
            (∀ (x : akZ b4h ⊤ t) (v w : TangentSpace (𝓡 m) x),
              cea.inner x v w = b4i.inner (e x)
                (mfderiv (𝓡 m) (𝓡 m) e x v) (mfderiv (𝓡 m) (𝓡 m) e x w)) ∧
            (∀ x y : akZ b4h ⊤ t,
              PoincareMT.RiemannianMetric.edist b4i (e x) (e y) = cea.edist x y) ∧
            MeasureTheory.MeasurePreserving e (PoincareMT.RiemannianMetric.e6 cea) (PoincareMT.RiemannianMetric.e6 b4i) ∧
            ∀ Ψ : ℝ → ℝ,
              (∫ x, Ψ ((PoincareMT.RiemannianMetric.abj cea).aF x) ∂(PoincareMT.RiemannianMetric.e6 cea)) =
                ∫ y, Ψ ((PoincareMT.RiemannianMetric.abj b4i).aF y) ∂(PoincareMT.RiemannianMetric.e6 b4i) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
      (m + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
  let (c : Fin k → ℝ) := ajb (m := m + 1) hf U hreg c
  let (c : Fin k → ℝ) := akU (m := m + 1) hf U hreg c
  dsimp only
  intro emD
  let joint := fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (φ y) (f y)
  obtain ⟨aox, a3K, hiter⟩ :=
    g.kGq hf hφ U hreg emD
  refine ⟨aox, a3K, ?_⟩
  intro c t
  let a9L := PoincareMT.RiemannianMetric.aoz hf U hreg c g
  let b4h := φ ∘ abe f U c
  let bVC := hφ.comp (aF1 (m := m + 1) hf U hreg c)
  obtain ⟨oW, z4⟩ := hiter c t
  refine ⟨oW, ?_⟩
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu bVC ⊤ (fun x _ => oW x) m t
  let := alx bVC ⊤ (fun x _ => oW x) m t
  let cea := PoincareMT.RiemannianMetric.arI
    bVC ⊤ (fun x _ => oW x) t a9L
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
      m + (k + 1)) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let := ajb (m := m) a3K U aox (Fin.cons t c)
  let := akU (m := m) a3K U aox (Fin.cons t c)
  let b4i := PoincareMT.RiemannianMetric.Induced.aOU g
    (abe joint U (Fin.cons t c))
    (aF1 (m := m) a3K U aox (Fin.cons t c))
    (bRL (m := m) a3K U aox (Fin.cons t c))
  obtain ⟨e, he, d7, hdist⟩ := z4
  refine ⟨e, he, d7, hdist, ?_, ?_⟩
  · exact PoincareMT.RiemannianMetric.eG6
      cea b4i e.toEquiv hdist
  · intro Ψ
    exact PoincareMT.aO.kGm
      (PoincareMT.RiemannianMetric.abj cea)
      (PoincareMT.RiemannianMetric.abj b4i) e d7 Ψ
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
omit [MeasurableSpace M] [BorelSpace M] in
theorem jex (g : RiemannianMetric n M)
    (hcomplete : mC g) (p : M) :
    mC (g.aFF p) :=
  jey isClosed_connectedComponent g _
    (fun _ _ _ => rfl) hcomplete
omit [T3Space M] [MeasurableSpace M] [BorelSpace M] in
theorem gkH
    (g : RiemannianMetric n M) (D : aO g) (p : M)
    (x : Poincare.atD (EuclideanSpace ℝ (Fin n)) p)
    (v w : TangentSpace (𝓡 n) x) :
    (g.aFF p).abj.oH x v w =
      D.oH x
        (mfderiv (𝓡 n) (𝓡 n) Subtype.val x v)
        (mfderiv (𝓡 n) (𝓡 n) Subtype.val x w) := by
  have hR := (g.aFF p).abj.bdj
    D isOpen_univ contMDiff_subtype_val.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x) v w v w
  unfold aO.oH
  rw [hR]
  rfl
theorem srN
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g)
    (hsec : ∀ x (v w : TangentSpace (𝓡 n) x), -1 ≤ D.oH x v w)
    (C : ℝ)
    (hbound : ∀ (N : Type u) [TopologicalSpace N] [T3Space N]
      [MeasurableSpace N] [BorelSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
      [PreconnectedSpace N] (h : RiemannianMetric n N) (E : aO h),
      mC h →
      (∀ x (v w : TangentSpace (𝓡 n) x), -1 ≤ E.oH x v w) →
      ∀ q, (∫ x in h.ball q 1, E.aF x ∂h.e6) ≤ C)
    (p : M) :
    (∫ x in g.ball p 1, D.aF x ∂g.e6) ≤ C := by
  let U := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
  let gU := g.aFF p
  have fCA (x : U) (v w : TangentSpace (𝓡 n) x) :
      -1 ≤ gU.abj.oH x v w := by
    rw [gkH]
    exact hsec _ _ _
  have h := hbound U gU gU.abj
    (g.jex hcomplete p) fCA
    ⟨p, mem_connectedComponent⟩
  rw [← g.sr5 D p 1]
  exact h
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.aO
variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T3Space M] [T3Space N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem sqG
    (D : aO g) (D' : aO h)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) {a : ℝ} (ha : 0 < a)
    (d7 : ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
      h.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x w) = a * g.inner x v w)
    (s : Set M) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : ℝ → E) :
    (∫ y in e '' s, Ψ (D'.aF y) ∂h.e6) =
      (Real.sqrt a) ^ n • ∫ x in s, Ψ (a⁻¹ * D.aF x) ∂g.e6 := by
  let G := ac3 g a ha
  let DS := asA g D a ha
  have hm (x : M) (v w : TangentSpace (𝓡 n) x) :
      G.inner x v w = h.inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w) :=
    (d7 x v w).symm
  have a49 := G.dLZ h e hm
  have hp := G.eG6 h e.toEquiv a49
  change MeasurePreserving e G.e6 h.e6 at hp
  have hemb : MeasurableEmbedding e :=
    e.toHomeomorph.isClosedEmbedding.measurableEmbedding
  rw [hp.setIntegral_image_emb hemb]
  have hscalar (x : M) : D'.aF (e x) = a⁻¹ * D.aF x := by
    exact (DS.av9 D' isOpen_univ
      e.contMDiff.contMDiffOn (fun y _ => hm y) (mem_univ x)).symm.trans
        (bnW g D a ha x)
  simp only [hscalar, G, djz, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg a)]
theorem nMu
    (D : aO g) (D' : aO h)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) {a : ℝ} (ha : 0 < a)
    (d7 : ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
      h.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x w) = a * g.inner x v w)
    (s : Set M) :
    (∫ y in e '' s, max 0 (D'.aF y) ∂h.e6) =
      (Real.sqrt a) ^ n / a *
        ∫ x in s, max 0 (D.aF x) ∂g.e6 := by
  rw [D.sqG D' e ha d7 s
    (fun r => max 0 r)]
  have heq (x : M) : max 0 (a⁻¹ * D.aF x) =
      a⁻¹ * max 0 (D.aF x) := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr ha.le), mul_zero]
  simp only [heq, integral_const_mul, smul_eq_mul]
  rw [div_eq_mul_inv]
  ring
end PoincareMT.aO
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Function
open PoincareMT.Surface.Combinatorial.Incidence
namespace PoincareMT
theorem uJv
    {X E : Type*} (edge : E → ℝ → X)
    (hinj : ∀ e, InjOn (edge e) (Icc 0 1))
    (nZ : ∀ e f, e ≠ f →
      edge e '' Icc 0 1 ∩ edge f '' Icc 0 1 ⊆ {edge e 0, edge e 1})
    (S : Set E) (e : E) :
    edge e (1 / 2) ∈ (⋃ f ∈ S, edge f '' Icc 0 1) ↔ e ∈ S := by
  constructor
  · intro hmem
    obtain ⟨f, hf⟩ := mem_iUnion.mp hmem
    obtain ⟨hfS, hpf⟩ := mem_iUnion.mp hf
    by_cases hef : e = f
    · simpa only [hef] using hfS
    · have cQU := nZ e f hef
        ⟨mem_image_of_mem (edge e) (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1), hpf⟩
      rcases cQU with hp0 | hp1
      · have := hinj e (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) (by norm_num) hp0
        norm_num at this
      · have := hinj e (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) (by norm_num)
          (mem_singleton_iff.mp hp1)
        norm_num at this
  · intro he
    exact mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨he,
      mem_image_of_mem (edge e) (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)⟩⟩
theorem uJw
    {V E I : Type*} [Finite V] [Fintype E] [Fintype I]
    (ends : E → V × V) (point : V → d6) (hpoint : Injective point)
    (edge : E → ℝ → d6)
    (hcont : ∀ e, ContinuousOn (edge e) (Icc 0 1))
    (hinj : ∀ e, InjOn (edge e) (Icc 0 1))
    (hstart : ∀ e, edge e 0 = point (ends e).1)
    (j6 : ∀ e, edge e 1 = point (ends e).2)
    (nZ : ∀ e f, e ≠ f →
      edge e '' Icc 0 1 ∩ edge f '' Icc 0 1 ⊆ {edge e 0, edge e 1})
    (A : I → Set d6) (hclosed : ∀ i, IsClosed (A i))
    (l7 : ∀ i, closure (interior (A i)) = A i)
    (hconnected : ∀ i, IsPreconnected (interior (A i)))
    (hcover : (⋃ i, A i) = univ)
    (kO : ∀ i, Disjoint (interior (A i)) (⋃ e, edge e '' Icc 0 1))
    (adjacent : E → I × I)
    (hinc : ∀ e i, edge e (1 / 2) ∈ A i ↔ i = (adjacent e).1 ∨ i = (adjacent e).2) :
    LinearMap.ker (a4f ends).transpose.mulVecLin ≤
      LinearMap.range (a4f adjacent).mulVecLin := by
  classical
  apply Submodule.uAg
  intro x hx hnonzero aFM
  obtain ⟨e0, hx0⟩ : ∃ e, x e ≠ 0 := by
    by_contra h
    apply hnonzero
    funext e
    push Not at h
    exact h e
  have he0 : (ends e0).1 ≠ (ends e0).2 := by
    intro heq
    have h01 : edge e0 0 = edge e0 1 := by rw [hstart, j6, heq]
    have := hinj e0 (by norm_num) (by norm_num) h01
    norm_num at this
  obtain ⟨p, hp, chosen, aOl, hsupport⟩ :=
    uJx ends x e0 (LinearMap.mem_ker.mp hx)
      hx0 he0 (fun y hy => aFM y (LinearMap.mem_ker.mpr hy))
  let G := bPe ends x e0
  have aAg (d : G.Dart) :
      ∃ alpha : ℝ → d6,
        ContinuousOn alpha (Icc 0 1) ∧ InjOn alpha (Icc 0 1) ∧
        alpha 0 = point d.fst ∧ alpha 1 = point d.snd ∧
        alpha '' Icc 0 1 = edge (chosen d) '' Icc 0 1 := by
    apply uJy (hcont (chosen d)) (hinj (chosen d))
    rcases (aOl d).2.2 with h | h
    · exact Or.inl ⟨(hstart _).trans (congrArg point h.1),
        (j6 _).trans (congrArg point h.2)⟩
    · exact Or.inr ⟨(hstart _).trans (congrArg point h.1),
        (j6 _).trans (congrArg point h.2)⟩
  choose arc uJz fLE eNY jxA iag using aAg
  have hpair (d : G.Dart) :
      ({edge (chosen d) 0, edge (chosen d) 1} : Set d6) =
        {point d.fst, point d.snd} := by
    rw [hstart, j6]
    rcases (aOl d).2.2 with h | h
    · rw [h.1, h.2]
    · rw [h.1, h.2, pair_comm]
  have oF2 (d : G.Dart) : d.edge = s((ends (chosen d)).1, (ends (chosen d)).2) := by
    change s(d.fst, d.snd) = _
    rcases (aOl d).2.2 with h | h
    · rw [h.1, h.2]
    · rw [h.1, h.2]
      exact Sym2.eq_swap
  have uJA (d f : G.Dart) (hdf : d.edge ≠ f.edge) :
      arc d '' Icc 0 1 ∩ arc f '' Icc 0 1 ⊆
        {point d.fst, point d.snd} ∩ {point f.fst, point f.snd} := by
    have oF3 : chosen d ≠ chosen f := by
      intro h
      apply hdf
      rw [oF2 d, oF2 f, h]
    rw [iag d, iag f, ← hpair d, ← hpair f]
    intro z hz
    exact ⟨nZ _ _ oF3 hz, nZ _ _ oF3.symm ⟨hz.2, hz.1⟩⟩
  have le3 (d : G.Dart) (_hd : d ∈ p.darts) :
      edge e0 '' Icc 0 1 ∩ arc d '' Icc 0 1 ⊆
        {point (ends e0).1, point (ends e0).2} := by
    rw [iag d, ← hstart e0, ← j6 e0]
    exact nZ _ _ (aOl d).1.symm
  obtain ⟨U, W, hU, hW, _, _, _, _, hdisjoint, asY, a6F, jxB, _⟩ :=
    uJB point hpoint arc uJz fLE
      eNY jxA uJA p hp (SimpleGraph.Walk.not_nil_of_ne he0)
      (hcont e0) (hinj e0) (hstart e0) (j6 e0) le3
  let K := edge e0 '' Icc 0 1 ∪ ⋃ d ∈ p.darts, arc d '' Icc 0 1
  have bn3 : K = ⋃ e ∈ Function.support x, edge e '' Icc 0 1 := by
    apply subset_antisymm
    · intro z hz
      rcases hz with hz | hz
      · exact mem_iUnion.mpr ⟨e0, mem_iUnion.mpr ⟨hx0, hz⟩⟩
      · obtain ⟨d, hd⟩ := mem_iUnion.mp hz
        obtain ⟨_hdp, uJC⟩ := mem_iUnion.mp hd
        exact mem_iUnion.mpr ⟨chosen d,
          mem_iUnion.mpr ⟨(aOl d).2.1, iag d ▸ uJC⟩⟩
    · intro z hz
      obtain ⟨e, he⟩ := mem_iUnion.mp hz
      obtain ⟨hxe, hze⟩ := mem_iUnion.mp he
      rcases (hsupport e).mp hxe with he0 | ⟨d, hdp, hde⟩
      · exact Or.inl (he0 ▸ hze)
      · exact Or.inr (mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨hdp, by
          rw [iag d, hde]
          exact hze⟩⟩)
  have hKsub : K ⊆ ⋃ e, edge e '' Icc 0 1 := by
    rw [bn3]
    intro z hz
    obtain ⟨e, he⟩ := mem_iUnion.mp hz
    obtain ⟨_, hze⟩ := mem_iUnion.mp he
    exact mem_iUnion.mpr ⟨e, hze⟩
  have aeG (e : E) : edge e (1 / 2) ∈ K ↔ x e ≠ 0 := by
    rw [bn3]
    exact uJv edge hinj nZ (Function.support x) e
  exact uJD A hclosed l7 hconnected hcover
    hU hW hdisjoint asY a6F jxB
    (fun i => (kO i).mono_right hKsub) adjacent (fun e => edge e (1 / 2)) hinc x aeG
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
theorem oFN
    {R κ : ℝ} (hR : 0 < R) (hκ : 0 ≤ κ) (das : κ * R ≤ Real.pi)
    {J J' J'' k : ℝ → ℝ}
    (hJ : ∀ t ∈ Icc (0 : ℝ) R, HasDerivAt J (J' t) t)
    (hJ' : ContinuousOn J' (Icc (0 : ℝ) R))
    (hJ'' : ∀ t ∈ Ioo (0 : ℝ) R, HasDerivAt J' (J'' t) t)
    (hzero : J 0 = 0)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) R, 0 ≤ J t)
    (hjac : ∀ t ∈ Ioo (0 : ℝ) R, J'' t + k t * J t = 0)
    (hk : ∀ t ∈ Ioo (0 : ℝ) R, k t ≤ κ ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) R,
      0 ≤ J' t * Real.sin (κ * t) - κ * J t * Real.cos (κ * t) := by
  have hJc : ContinuousOn J (Icc (0 : ℝ) R) :=
    fun t ht => (hJ t ht).continuousAt.continuousWithinAt
  have hlin : Continuous (fun t : ℝ => κ * t) :=
    continuous_const.mul continuous_id
  have uNh : ContinuousOn (fun t : ℝ => Real.sin (κ * t))
      (Icc (0 : ℝ) R) :=
    (Real.continuous_sin.comp hlin).continuousOn
  have uNi : ContinuousOn (fun t : ℝ => Real.cos (κ * t))
      (Icc (0 : ℝ) R) :=
    (Real.continuous_cos.comp hlin).continuousOn
  have hWc : ContinuousOn
      (fun t => J' t * Real.sin (κ * t) - κ * J t * Real.cos (κ * t))
      (Icc (0 : ℝ) R) := by
    exact (hJ'.mul uNh).sub ((continuousOn_const.mul hJc).mul uNi)
  have hWd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) R) :
      HasDerivAt (fun s => J' s * Real.sin (κ * s) -
          κ * J s * Real.cos (κ * s))
        ((J'' t + κ ^ 2 * J t) * Real.sin (κ * t)) t := by
    have dm7 : HasDerivAt (fun s : ℝ => κ * s) κ t := by
      simpa [id_eq] using (hasDerivAt_id t).const_mul κ
    have h8f : HasDerivAt (fun s : ℝ => Real.sin (κ * s))
        (κ * Real.cos (κ * t)) t := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sin (κ * t)).comp t dm7
    have hcos' : HasDerivAt (fun s : ℝ => Real.cos (κ * s))
        (-κ * Real.sin (κ * t)) t := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_cos (κ * t)).comp t dm7
    convert! ((hJ'' t ht).mul h8f).sub
      ((hJ t ⟨ht.1.le, ht.2.le⟩).mul hcos' |>.const_mul κ) using 1
    · funext s
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    · ring_nf
  have hmono : MonotoneOn
      (fun t => J' t * Real.sin (κ * t) - κ * J t * Real.cos (κ * t))
      (Icc (0 : ℝ) R) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hWc
      (fun t ht => (hWd t (by simpa only [interior_Icc] using ht)).hasDerivWithinAt)
    intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) R := by simpa only [interior_Icc] using ht
    have hsin : 0 ≤ Real.sin (κ * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg hκ ht'.1.le)
        ((mul_le_mul_of_nonneg_left ht'.2.le hκ).trans das)
    have hcoef : 0 ≤ J'' t + κ ^ 2 * J t := by
      have hprod := mul_nonneg (sub_nonneg.mpr (hk t ht')) (hpos t ht')
      nlinarith [hjac t ht']
    exact mul_nonneg hcoef hsin
  intro t ht
  simpa only [Real.sin_zero, Real.cos_zero, hzero, mul_zero, mul_one, sub_zero]
    using hmono ⟨le_rfl, hR.le⟩ ht ht.1
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open MeasureTheory Set
open scoped ENNReal
namespace PoincareMT
theorem k9T (c : ℝ) :
    volume {p : aW | p 0 = c} = 0 := by
  let e : aW → (Fin 2 → ℝ) := @WithLp.ofLp 2 (Fin 2 → ℝ)
  let q : (Fin 2 → ℝ) → ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  have hq : MeasurePreserving q volume volume :=
    MeasureTheory.volume_preserving_finTwoArrow ℝ
  have hcomp : MeasurePreserving (q ∘ e) volume volume := hq.comp he
  let S : Set (ℝ × ℝ) := {c} ×ˢ (Set.univ : Set ℝ)
  have hS : NullMeasurableSet S volume := by measurability
  have hzero : volume S = 0 := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    simp
  have hpre := hcomp.measure_preimage hS
  have heq : (q ∘ e) ⁻¹' S = {p : aW | p 0 = c} := by
    ext p
    simp [q, e, S, MeasurableEquiv.finTwoArrow_apply]
  rw [← heq, hpre, hzero]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M]
  {t₀ t₁ : ℝ} {P : bLt M t₀ t₁}
  {zeta circumference : ℝ}
  {A : cGY P.flow P.family zeta}
  {product : oY.ac5 P.flow circumference}
theorem tQc
    (S : ept product A) (t : Set.Icc t₀ t₁) :
    P.family.Homotopic (S.projected t) := by
  have h := ContinuousMap.tQd
    S.projected S.joG ⟨t₀, le_rfl, P.cPM⟩ t
  rw [S.fHm ⟨le_rfl, P.cPM⟩] at h
  exact A.homotopic.trans h
theorem tQe
    (S : ept product A) (c : abk) :
    |als (P.flow.metric t₀)
        (S.projected ⟨t₀, le_rfl, P.cPM⟩ c) -
      als (P.flow.metric t₀) (P.family c)| < zeta := by
  rw [S.fHm ⟨le_rfl, P.cPM⟩]
  exact A.eK5 c
def tQb
    (S : ept product A)
    (terminal : ∀ c,
      ayZ (P.flow.metric t₁)
          (S.projected ⟨t₁, P.cPM, le_rfl⟩ c) < zeta ∨
        als (P.flow.metric t₁)
            (S.projected ⟨t₁, P.cPM, le_rfl⟩ c) ≤
          aVD P.flow
            (als (P.flow.metric t₀) (A.family c)) t₁ + zeta) :
    k13 M P zeta where
  family := S.projected
  ok2 := S.joG
  null := S.hOl
  k14 := tQc S
  k15 := tQe S
  jrI c := by
    rw [S.fHm ⟨le_rfl, P.cPM⟩]
    exact terminal c
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff
namespace PoincareMT.amO
theorem tSi {n : ℕ} [Nonempty (Fin n)]
    {A : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)} {R B0 : ℝ} {U : Set ℂ}
    (hR : 0 < R) (hB : 0 ≤ B0) (hA : AEStronglyMeasurable A volume)
    (hs : Function.support A ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖A z‖ ≤ B0) (cQ : 8 * R * B0 < 1 / 2)
    (hU : IsOpen U) (cfF : ContDiffOn ℝ 1 A U) :
    MemLp (fun z => fderiv ℝ (aAT A) z 1) 2 (volume.restrict U) ∧
      MemLp (fun z => fderiv ℝ (aAT A) z I) 2 (volume.restrict U) := by
  let E := Fin n → ℂ
  let T : (E →L[ℂ] E) ≃L[ℂ] (Fin n → E) := ContinuousLinearEquiv.piRing (Fin n)
  have hP := (h4g
    hR hB hA hs hb cQ hU cfF).1
  have hpart (v : ℂ) (hv : v = 1 ∨ v = I) :
      MemLp (fun z => fderiv ℝ (aAT A) z v) 2 (volume.restrict U) := by
    have ht : MemLp (fun z => T (fderiv ℝ (aAT A) z v)) 2 (volume.restrict U) := by
      apply memLp_pi_iff.mpr
      intro j
      apply memLp_pi_iff.mpr
      intro i
      let L : (E →L[ℂ] E) →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℂ E (Pi.single j 1))
      have hh := tRv
        hR hB hA hs hb cQ hU cfF L
      have hvh : MemLp (fun z => fderiv ℝ (fun w => L (aAT A w)) z v)
          2 (volume.restrict U) := hv.elim (fun h => h ▸ hh.1) (fun h => h ▸ hh.2)
      apply hvh.ae_eq
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      have hd := (L.restrictScalars ℝ).hasFDerivAt.comp z
        ((hP.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
      change HasFDerivAt (fun w => L (aAT A w)) _ z at hd
      rw [hd.fderiv]
      rfl
    have hh := T.symm.toContinuousLinearMap.comp_memLp' ht
    exact hh.ae_eq (ae_of_all _ fun z => T.symm_apply_apply _)
  exact ⟨hpart 1 (Or.inl rfl), hpart I (Or.inr rfl)⟩
theorem tSj {n : ℕ} [Nonempty (Fin n)]
    {A : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)} {R B0 : ℝ} {U V K : Set ℂ}
    (hR : 0 < R) (hB : 0 ≤ B0) (hA : AEStronglyMeasurable A volume)
    (hs : Function.support A ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖A z‖ ≤ B0) (cQ : 8 * R * B0 < 1 / 2)
    (hU : IsOpen U) (cfF : ContDiffOn ℝ 1 A U)
    {u : ℂ → Fin n → ℂ} (hV : IsOpen V) (hu : ContDiffOn ℝ 1 u V)
    (hK : IsCompact K) (hKV : K ⊆ V) :
    MemLp (fun z => fderiv ℝ (fun w => aAT A w (u w)) z 1)
      2 (volume.restrict (K ∩ U)) ∧
    MemLp (fun z => fderiv ℝ (fun w => aAT A w (u w)) z I)
      2 (volume.restrict (K ∩ U)) := by
  let E := Fin n → ℂ
  let P := aAT A
  let mu := volume.restrict (K ∩ U)
  have hKU : MeasurableSet (K ∩ U) := hK.measurableSet.inter hU.measurableSet
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    (lt_of_le_of_lt (measure_mono inter_subset_left) hK.measure_lt_top).ne
  have hP := (h4g
    hR hB hA hs hb cQ hU cfF).1
  have hPs := d5U hR hB hA hs hb cQ
  have hPb (z : ℂ) : ‖P z‖ ≤ 2 := by
    have hh := norm_le_norm_sub_add (P z) (1 : E →L[ℂ] E)
    rw [norm_one] at hh
    linarith [hPs.2.2.1 z]
  have hDP := tSi hR hB hA hs hb cQ hU cfF
  have huK := hu.continuousOn.mono hKV
  have hum : AEStronglyMeasurable u mu :=
    (huK.mono inter_subset_left).aestronglyMeasurable hKU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn huK
  have hpart (v : ℂ) (hv : v = 1 ∨ v = I) :
      MemLp (fun z => fderiv ℝ (fun w => P w (u w)) z v) 2 mu := by
    have hdP : MemLp (fun z => fderiv ℝ P z v) 2 mu := by
      apply MemLp.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
      exact hv.elim (fun h => h ▸ hDP.1) (fun h => h ▸ hDP.2)
    have huD : ContinuousOn (fun z => fderiv ℝ u z v) K :=
      ((hu.fderiv_of_isOpen (m := 0) hV (by norm_num)).continuousOn.clm_apply
        continuousOn_const).mono hKV
    obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn huD
    have hdu : MemLp (fun z => fderiv ℝ u z v) 2 mu :=
      MemLp.of_bound ((huD.mono inter_subset_left).aestronglyMeasurable hKU) C1
        ((ae_restrict_mem hKU).mono fun z hz => hC1 z hz.1)
    have fO : MemLp (fun z => P z (fderiv ℝ u z v)) 2 mu := by
      apply hdu.of_le_mul (c := 2)
      · exact (ContinuousLinearMap.id ℂ (E →L[ℂ] E)).aestronglyMeasurable_comp₂
          hPs.1.aestronglyMeasurable hdu.1
      · filter_upwards [] with z
        exact ((P z).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hPb z) (norm_nonneg _))
    have kJ : MemLp (fun z => fderiv ℝ P z v (u z)) 2 mu := by
      apply hdP.of_le_mul (c := C)
      · exact (ContinuousLinearMap.id ℂ (E →L[ℂ] E)).aestronglyMeasurable_comp₂ hdP.1 hum
      · filter_upwards [ae_restrict_mem hKU] with z hz
        exact ((fderiv ℝ P z v).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_left (hC z hz.1) (norm_nonneg _)).trans_eq (mul_comm _ _))
    apply (fO.add kJ).ae_eq
    filter_upwards [ae_restrict_mem hKU] with z hz
    have hp := (hP.contDiffAt (hU.mem_nhds hz.2)).differentiableAt one_ne_zero
    have huz := (hu.contDiffAt (hV.mem_nhds (hKV hz.1))).differentiableAt one_ne_zero
    let L := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
    have hR := L.hasFDerivAt.comp z hp.hasFDerivAt
    have hD := hR.clm_apply huz.hasFDerivAt
    exact (congrArg (fun D : ℂ →L[ℝ] E => D v) hD.fderiv).symm
  exact ⟨hpart 1 (Or.inl rfl), hpart I (Or.inr rfl)⟩
theorem tR3 {n : ℕ} [Nonempty (Fin n)]
    {A : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)} {R B0 : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B0) (hA : AEStronglyMeasurable A volume)
    (hs : Function.support A ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖A z‖ ≤ B0) (cQ : 8 * R * B0 < 1 / 2)
    (cfF : ContDiffOn ℝ 1 A (ball (0 : ℂ) R ∩ {z | z.im ≠ 0}))
    {u : ℂ → Fin n → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      ContinuousOn (fun z => aAT A z (u z)) (closedBall (0 : ℂ) r) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, aAT A z (u z) ≠ 0) ∧
      MemLp (fun z => fderiv ℝ (fun w => aAT A w (u w)) z 1)
        2 (volume.restrict (closedBall (0 : ℂ) r ∩ {z | z.im ≠ 0})) ∧
      MemLp (fun z => fderiv ℝ (fun w => aAT A w (u w)) z I)
        2 (volume.restrict (closedBall (0 : ℂ) r ∩ {z | z.im ≠ 0})) := by
  have hP := d5U hR hB hA hs hb cQ
  have hQ0 : aAT A 0 (u 0) ≠ 0 := by
    intro h
    apply hu0
    have hh := congrArg
      (fun v => (Ring.inverse (aAT A 0) :
        (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) v) h
    change (Ring.inverse (aAT A 0) * aAT A 0) (u 0) = _ at hh
    rw [Ring.inverse_mul_cancel _ (hP.2.2.2 0)] at hh
    simpa using hh
  have hQc : ContinuousAt (fun z => aAT A z (u z)) 0 :=
    hP.1.continuousAt.clm_apply hu.continuousAt
  have iJ := hu.eventually_analyticAt.and (hQc.eventually_ne hQ0)
  obtain ⟨s, hs0, cHl⟩ := Metric.mem_nhds_iff.mp iJ
  let r := min s R / 2
  have hr : 0 < r := half_pos (lt_min hs0 hR)
  have hrs : r < s := (half_lt_self (lt_min hs0 hR)).trans_le (min_le_left s R)
  have hrR : r < R := (half_lt_self (lt_min hs0 hR)).trans_le (min_le_right s R)
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) s :=
    closedBall_subset_ball hrs
  have huC : ContDiffOn ℝ 1 u (ball (0 : ℂ) s) := fun z hz =>
    (((cHl hz).1.contDiffAt : ContDiffAt ℂ 1 u z).restrict_scalars ℝ).contDiffWithinAt
  have hU : IsOpen (ball (0 : ℂ) R ∩ {z : ℂ | z.im ≠ 0}) :=
    isOpen_ball.inter (isOpen_ne_fun continuous_im continuous_const)
  have hmem := tSj hR hB hA hs hb cQ
    hU cfF isOpen_ball huC (isCompact_closedBall (0 : ℂ) r) hsub
  have hset : closedBall (0 : ℂ) r ∩ (ball (0 : ℂ) R ∩ {z : ℂ | z.im ≠ 0}) =
      closedBall (0 : ℂ) r ∩ {z : ℂ | z.im ≠ 0} := by
    ext z
    exact ⟨fun hz => ⟨hz.1, hz.2.2⟩,
      fun hz => ⟨hz.1, closedBall_subset_ball hrR hz.1, hz.2⟩⟩
  refine ⟨r, hr, hrR,
    hP.1.continuousOn.clm_apply (huC.continuousOn.mono hsub),
    fun z hz => (cHl (hsub hz)).2, ?_⟩
  simpa only [hset] using hmem
end PoincareMT.amO
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Complex
open scoped Topology ContDiff
namespace PoincareMT.atB
open amO
variable {n : ℕ} {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))}
theorem tQQ (D : aO g)
    {G : ℂ → EuclideanSpace ℝ (Fin n)} {psi : ℂ → ℂ} {z p : ℂ}
    (hG : DifferentiableAt ℝ G (psi z)) (aad : HasDerivAt psi p z) :
    bfp D (G ∘ psi) z = star p • bfp D G (psi z) := by
  have hd := hG.hasFDerivAt.comp z (aad.hasFDerivAt.restrictScalars ℝ)
  have hcol (v : ℂ) : fderiv ℝ (G ∘ psi) z v = fderiv ℝ G (psi z) (v * p) := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
      congrArg (fun T : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n) => T v) hd.fderiv
  let L : ℂ →L[ℝ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
    bOS.comp
      ((ak2.ajw D (G (psi z))).comp (fderiv ℝ G (psi z)))
  have hlin : L p + I • L (I * p) = star p • (L 1 + I • L I) := by
    have ab8 : star p = (p.re : ℂ) - (p.im : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [ab8, fdA L p, fdA L (I * p)]
    simp only [I_mul_re, I_mul_im, ofReal_neg, smul_add, smul_smul,
      sub_mul, mul_assoc, I_mul_I, mul_neg_one, sub_neg_eq_add]
    module
  simp only [bfp, hcol, one_mul, Function.comp_apply]
  change (-(2 : ℂ)⁻¹) • (L p + I • L (I * p)) =
    star p • ((-(2 : ℂ)⁻¹) • (L 1 + I • L I))
  rw [hlin, smul_comm]
theorem ols (D : aO g)
    {G : ℂ → EuclideanSpace ℝ (Fin n)} {U W : Set ℂ} {psi : ℂ → ℂ}
    (hU : IsOpen U) (hW : IsOpen W) (hG : ContDiffOn ℝ ∞ G U)
    (aad : ContDiffOn ℂ ∞ psi W) (hmap : MapsTo psi W U)
    (heq : ∀ w ∈ U, ahO (amD G) w =
      bfp D G w (amD G w)) {z : ℂ} (hz : z ∈ W) :
    ahO (amD (G ∘ psi)) z =
      bfp D (G ∘ psi) z (amD (G ∘ psi) z) := by
  have oR : ContDiffOn ℝ 1 (amD G) U := h4m hU hG
  have hGd (w : ℂ) (hw : w ∈ W) : DifferentiableAt ℝ G (psi w) :=
    (hG.contDiffAt (hU.mem_nhds (hmap hw))).differentiableAt (by simp)
  have hpd (w : ℂ) (hw : w ∈ W) : HasDerivAt psi (deriv psi w) w :=
    ((aad.contDiffAt (hW.mem_nhds hw)).differentiableAt (by simp)).hasDerivAt
  have hderiv : ContDiffOn ℂ ∞ (deriv psi) W := aad.deriv_of_isOpen hW (by simp)
  have hp : DifferentiableAt ℂ (deriv psi) z :=
    (hderiv.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
  have aaL : amD (G ∘ psi) =ᶠ[𝓝 z]
      fun w => deriv psi w • amD G (psi w) := by
    filter_upwards [hW.mem_nhds hz] with w hw
    exact k18 (hGd w hw) (hpd w hw)
  have hbar : ahO (amD (G ∘ psi)) z =
      ahO (fun w => deriv psi w • amD G (psi w)) z :=
    congrArg bfo aaL.fderiv_eq
  rw [hbar, tQg
    ((oR.contDiffAt (hU.mem_nhds (hmap hz))).differentiableAt one_ne_zero)
    (hpd z hz) hp (heq _ (hmap hz)),
    tQQ D (hGd z hz) (hpd z hz),
    k18 (hGd z hz) (hpd z hz)]
end PoincareMT.atB
end
end
section
open Set Metric MeasureTheory Complex
open scoped Topology
namespace PoincareMT.avb
open amO
theorem t25 {b : ℝ} (hb : 1 < b) (hb2 : b < 2) :
    ∃ C > 0, ∀ (h : ℂ → ℂ) (x : ℂ), AEStronglyMeasurable h volume →
      Integrable (fun w => ‖h w‖ * ‖w - x‖ ^ (1 - b)) →
      Integrable (fun z => ‖x - z‖ ^ (-b) * ‖av2 h z‖) ∧
      (∫ z, ‖x - z‖ ^ (-b) * ‖av2 h z‖) ≤
        C * ∫ w, ‖h w‖ * ‖w - x‖ ^ (1 - b) := by
  obtain ⟨C, hC, aNB⟩ := t48 hb hb2
  refine ⟨Real.pi⁻¹ * C, by positivity, ?_⟩
  intro h x hh hw
  let G : ℂ × ℂ → ℂ := fun p => ((‖x - p.1‖ ^ (-b) : ℝ) : ℂ) *
    ((p.1 - p.2)⁻¹ * h p.2)
  have hG : AEStronglyMeasurable G (volume.prod volume) := by
    apply AEStronglyMeasurable.mul
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · exact (by fun_prop : Measurable (fun p : ℂ × ℂ => (p.1 - p.2)⁻¹)).aestronglyMeasurable.mul
        hh.comp_snd
  have hnorm (z w : ℂ) : ‖G (z, w)‖ =
      ‖h w‖ * (‖x - z‖ ^ (-b) / ‖z - w‖) := by
    simp only [G, norm_mul, norm_inv, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (x - z)) (-b)), div_eq_mul_inv]
    ring
  have hne : ∀ᵐ w : ℂ ∂volume, w ≠ x := by
    exact ae_iff.mpr (by simp)
  have hinner : ∀ᵐ w : ℂ ∂volume,
      Integrable (fun z => G (z, w)) ∧
        (∫ z, ‖G (z, w)‖) ≤ C * (‖h w‖ * ‖w - x‖ ^ (1 - b)) := by
    filter_upwards [hne] with w hwx
    obtain ⟨hi, aq1⟩ := aNB x w hwx.symm
    constructor
    · apply (hi.const_mul ‖h w‖).mono'
        (by apply Measurable.aestronglyMeasurable; dsimp only [G]; fun_prop)
      filter_upwards [] with z
      exact (hnorm z w).le
    · simp_rw [hnorm, integral_const_mul]
      calc
        _ ≤ ‖h w‖ * (C * ‖w - x‖ ^ (1 - b)) :=
          mul_le_mul_of_nonneg_left aq1 (norm_nonneg _)
        _ = _ := by ring
  have hJ : Integrable (fun w => ∫ z, ‖G (z, w)‖) := by
    apply (hw.const_mul C).mono' hG.norm.prod_swap.integral_prod_right'
    filter_upwards [hinner] with w hw'
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hw'.2
  have hiG : Integrable G (volume.prod volume) :=
    (integrable_prod_iff' hG).mpr ⟨hinner.mono (fun _ h' => h'.1), hJ⟩
  have hpoint (z : ℂ) : (Real.pi : ℂ)⁻¹ * (∫ w, G (z, w)) =
      ((‖x - z‖ ^ (-b) : ℝ) : ℂ) * av2 h z := by
    simp only [G, av2, integral_const_mul, smul_eq_mul]
    ring
  have oqB (z : ℂ) : Real.pi⁻¹ * ‖∫ w, G (z, w)‖ =
      ‖x - z‖ ^ (-b) * ‖av2 h z‖ := by
    have hn := congrArg norm (hpoint z)
    simpa only [norm_mul, norm_inv, norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (x - z)) (-b))] using hn
  have aQh : Integrable (fun z => ‖x - z‖ ^ (-b) * ‖av2 h z‖) := by
    apply (hiG.integral_prod_left.norm.const_mul Real.pi⁻¹).congr
    exact ae_of_all _ oqB
  refine ⟨aQh, ?_⟩
  calc
    _ ≤ ∫ z, Real.pi⁻¹ * ∫ w, ‖G (z, w)‖ := by
      apply integral_mono_ae aQh (hiG.integral_norm_prod_left.const_mul Real.pi⁻¹)
      filter_upwards [] with z
      rw [← oqB]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = Real.pi⁻¹ * ∫ w, ∫ z, ‖G (z, w)‖ := by
      rw [integral_const_mul, integral_integral_swap hiG.norm]
    _ ≤ Real.pi⁻¹ * ∫ w, C * (‖h w‖ * ‖w - x‖ ^ (1 - b)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact integral_mono_ae hJ (hw.const_mul C) (hinner.mono (fun _ h' => h'.2))
    _ = _ := by rw [integral_const_mul, mul_assoc]
end PoincareMT.avb
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
  {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
theorem osl (aoN : aLi.{u})
    (compact : IsCompact (Set.univ : Set M)) (V : cln F)
    (C : bmm V.flow.geometry Gamma zeta)
    (circumference : ℝ) (h : 0 < circumference) (z w : abk)
    (A : agw ((V.flow.geometry.product circumference h).flow.metric a)
      (aOo (V.flow.geometry.product circumference h)
        (qo (C.approximation.family z)))
      (aOo (V.flow.geometry.product circumference h)
        (qo (C.approximation.family w)))) (t : Set.Icc a b) :
    |als (F.metric t) ((C.solutions circumference h).projected t w) -
      als (F.metric t) ((C.solutions circumference h).projected t z)| ≤
        Real.exp (5 * V.flow.geometry.K0 * ((t : ℝ) - a)) * A.area := by
  let S := C.solutions circumference h
  have E := orW S V.flow.evolution z w A
  obtain ⟨D⟩ := jsv aoN compact S t z
  exact (t8Q S
    (V.flow.projection circumference h) (V.disks circumference h) z w E t D).trans
      (orX S z w E A t)
theorem t72 (aoN : aLi.{u})
    (compact : IsCompact (Set.univ : Set M)) (V : cln F)
    (C : bmm V.flow.geometry Gamma zeta) (hab : a ≤ b)
    {eta : ℝ} (jh : 0 < eta) :
    ∃ mu : ℝ, 0 < mu ∧ ∀ circumference (h : 0 < circumference), ∀ z w : abk,
      ∀ A : agw ((V.flow.geometry.product circumference h).flow.metric a)
        (aOo (V.flow.geometry.product circumference h)
          (qo (C.approximation.family z)))
        (aOo (V.flow.geometry.product circumference h)
          (qo (C.approximation.family w))), A.area < mu →
      als (F.metric b) ((C.solutions circumference h).projected ⟨b, hab, le_rfl⟩ w) ≤
        aVD F (als (F.metric a) (C.approximation.family w)) b + eta / 2 →
      als (F.metric b) ((C.solutions circumference h).projected ⟨b, hab, le_rfl⟩ z) ≤
        aVD F (als (F.metric a) (C.approximation.family z)) b + eta := by
  let E := Real.exp (5 * V.flow.geometry.K0 * (b - a))
  let Q := Real.exp (-(∫ t in a..b, aSJ F t / 2))
  have hE : 0 < E := Real.exp_pos _
  have hQ : 0 < Q := Real.exp_pos _
  let mu := eta / (4 * (E + Q))
  have hmu : 0 < mu := div_pos jh (mul_pos (by norm_num) (add_pos hE hQ))
  have yJ : E * mu + Q * mu < eta / 2 := by
    have hcancel : mu * (4 * (E + Q)) = eta :=
      div_mul_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) (add_pos hE hQ)))
    nlinarith
  refine ⟨mu, hmu, ?_⟩
  intro circumference h z w A hA cak
  let S := C.solutions circumference h
  have hstart := osl aoN compact V C
    circumference h z w A ⟨a, le_rfl, hab⟩
  rw [(C.solutions circumference h).fHm ⟨le_rfl, hab⟩] at hstart
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hstart
  have j6 := osl aoN compact V C
    circumference h z w A ⟨b, hab, le_rfl⟩
  have z5 : |als (F.metric a) (C.approximation.family w) -
      als (F.metric a) (C.approximation.family z)| ≤ mu := hstart.trans hA.le
  have yP : als (F.metric b) (S.projected ⟨b, hab, le_rfl⟩ z) ≤
      als (F.metric b) (S.projected ⟨b, hab, le_rfl⟩ w) + E * mu := by
    have he := j6.trans (mul_le_mul_of_nonneg_left hA.le hE.le)
    have ha := neg_le_abs
      (als (F.metric b) (S.projected ⟨b, hab, le_rfl⟩ w) -
        als (F.metric b) (S.projected ⟨b, hab, le_rfl⟩ z))
    linarith
  have h := t83 F z5 yP cak
  change _ ≤ aVD F _ b + eta / 2 + E * mu + Q * mu at h
  linarith
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)} {G : bbY F}
  {Gamma : ContinuousMap abk (yW (M := M))}
  {zeta circumference : ℝ} {h : 0 < circumference}
  {approximation : cGY F Gamma zeta}
theorem t7Z
    (S : ept (G.product circumference h) approximation)
    (evolution : h6q G) (z w : abk)
    {mu epsilon : ℝ} (hmu : 0 < mu)
    (ap3 : Real.exp (5 * G.K0 * (b - a)) * mu < epsilon)
    (A : agw ((G.product circumference h).flow.metric a)
      (aOo (G.product circumference h)
        (qo (approximation.family z)))
      (aOo (G.product circumference h)
        (qo (approximation.family w))))
    (hA : A.area < mu) (t : Set.Icc a b) :
    ∃ At : agw ((G.product circumference h).flow.metric t)
      (fun x => S.curve z x t) (fun x => S.curve w x t), At.area < epsilon := by
  have E := orW S evolution z w A
  have hexp : Real.exp (5 * G.K0 * ((t : ℝ) - a)) ≤
      Real.exp (5 * G.K0 * (b - a)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a)
      (mul_nonneg (by norm_num) G.nonnegative.1)
  have aeW := (orX S z w E A t).trans_lt
    ((mul_lt_mul_of_pos_left hA (Real.exp_pos _)).trans_le
      (mul_le_mul_of_nonneg_right hexp hmu.le))
  have hne : (eqN ((G.product circumference h).flow.metric t)
      (fun x => S.curve z x t) (fun x => S.curve w x t)).Nonempty := by
    obtain ⟨At⟩ := E.nonempty t t.2
    exact ⟨At.area, At, rfl⟩
  obtain ⟨area, ⟨At, rfl⟩, hAt⟩ := exists_lt_of_csInf_lt hne (aeW.trans ap3)
  exact ⟨At, hAt⟩
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {X : ℝ → (x : M) → TangentSpace (𝓡 n) x}
theorem soM
    {J : Set ℝ} (hJ : IsOpen J)
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun tx : ℝ × M => (⟨tx.2, X tx.1 tx.2⟩ : TangentBundle (𝓡 n) M))
      (J ×ˢ univ))
    {a b s : ℝ} (hs : s ∈ Ioo a b) (nLF : Icc a b ⊆ J) (x : M)
    (abP : ∃ K : Set M, IsCompact K ∧ ∀ (I : Set ℝ),
      IsOpen I → Convex ℝ I → s ∈ I → ∀ (γ : ℝ → M), γ s = x →
        ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I →
        (∀ t ∈ I, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) γ t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t)))) →
        ∀ t ∈ I ∩ Icc a b, γ t ∈ K) :
    ∃ (V : Set M) (Φ : ℝ × M → M), IsOpen V ∧ x ∈ V ∧
      cd5 X V (Ioo a b) Φ ∧
      ∀ y ∈ V, Φ (s, y) = y := by
  let L := s - a
  let R := b - s
  have hL : 0 < L := sub_pos.mpr hs.1
  have hR : 0 < R := sub_pos.mpr hs.2
  let T := fun r : ℝ => Ioo (s - r * L) (s + r * R)
  let S : Set ℝ := {r | 0 < r ∧ T r ⊆ J ∧ ∃ (V : Set M) (Φ : ℝ × M → M),
    IsOpen V ∧ x ∈ V ∧ cd5 X V (T r) Φ ∧
      ∀ y ∈ V, Φ (s, y) = y}
  have hsT {r : ℝ} (hr : 0 < r) : s ∈ T r := by
    constructor <;> nlinarith [mul_pos hr hL, mul_pos hr hR]
  obtain ⟨V₀, δ₀, Φ₀, hV₀, hxV₀, hδ₀, soN, hΦ₀, hi₀, hd₀⟩ :=
    nLC hJ hX (nLF (Ioo_subset_Icc_self hs)) x
  let ε := δ₀ / (L + R + 1)
  have hden : 0 < L + R + 1 := by linarith
  have hε : 0 < ε := div_pos hδ₀ hden
  have heq : ε * (L + R + 1) = δ₀ := div_mul_cancel₀ _ hden.ne'
  have hεL : ε * L < δ₀ := by nlinarith [mul_pos hε hR]
  have hεR : ε * R < δ₀ := by nlinarith [mul_pos hε hL]
  have b4e : T ε ⊆ Ioo (s - δ₀) (s + δ₀) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hεS : ε ∈ S := ⟨hε, b4e.trans soN, V₀, Φ₀, hV₀, hxV₀,
    (show cd5 X V₀ (Ioo (s - δ₀) (s + δ₀)) Φ₀ from
      ⟨hΦ₀, hd₀⟩).mono subset_rfl b4e, hi₀⟩
  have hSne : S.Nonempty := ⟨ε, hεS⟩
  have hex : ∃ r ∈ S, 1 < r := by
    by_contra! hstop
    have hbounded : BddAbove S := ⟨1, hstop⟩
    let B := sSup S
    have hεB : ε ≤ B := le_csSup hbounded hεS
    have hB : 0 < B := hε.trans_le hεB
    have hB1 : B ≤ 1 := csSup_le hSne hstop
    obtain ⟨K, hK, kFG⟩ := abP
    obtain ⟨δ, hδ, hlocal⟩ := soF hJ hX
      (isCompact_Icc.prod hK) (prod_mono nLF (subset_univ K))
    let η := min (B / 2) (δ / (4 * (L + R + 1)))
    have hη : 0 < η := lt_min (half_pos hB) (div_pos hδ (by positivity))
    have hηB : η ≤ B / 2 := min_le_left _ _
    have hηδ : η * (4 * (L + R + 1)) ≤ δ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hηL : 2 * η * L < δ := by nlinarith [mul_pos hη hL, mul_pos hη hR]
    have hηR : 2 * η * R < δ := by nlinarith [mul_pos hη hL, mul_pos hη hR]
    obtain ⟨r, hrS, iJ⟩ := Real.add_neg_lt_sSup hSne (ε := -η) (by linarith)
    have hrB : r ≤ B := le_csSup hbounded hrS
    obtain ⟨hr, hrJ, V, Φ, hV, hxV, hΦ, hiΦ⟩ := hrS
    let u := B - η
    let q := B + η
    let l := s - u * L
    let v := s + u * R
    have hu : 0 < u := by dsimp [u]; linarith
    have hur : u < r := by simpa only [u, sub_eq_add_neg] using iJ
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hlT : l ∈ T r := by
      dsimp [l, T]
      constructor <;> nlinarith [mul_pos hu hL, mul_pos hr hR]
    have hvT : v ∈ T r := by
      dsimp [v, T]
      constructor <;> nlinarith [mul_pos hr hL, mul_pos hu hR]
    have cxW : l ∈ Icc a b := by
      dsimp [l, L, R] at *
      constructor <;> nlinarith
    have fCj : v ∈ Icc a b := by
      dsimp [v, L, R] at *
      constructor <;> nlinarith
    have fCk : ∀ t ∈ T r ∩ Icc a b, Φ (t, x) ∈ K :=
      kFG (T r) isOpen_Ioo (convex_Ioo _ _) (hsT hr) (fun t => Φ (t, x))
        (hiΦ x hxV) (hΦ.kFF hxV) (hΦ.orbit x hxV)
    obtain ⟨Wl, Ψl, hWl, kFH, hlJ, soO, hil, soP⟩ :=
      hlocal (l, Φ (l, x)) ⟨cxW, fCk l ⟨hlT, cxW⟩⟩
    obtain ⟨Wr, Ψr, hWr, kFI, hvJ, soQ, hir, soR⟩ :=
      hlocal (v, Φ (v, x)) ⟨fCj, fCk v ⟨hvT, fCj⟩⟩
    have hΨl : cd5 X Wl (Ioo (l - δ) (l + δ)) Ψl :=
      ⟨soO, soP⟩
    have hΨr : cd5 X Wr (Ioo (v - δ) (v + δ)) Ψr :=
      ⟨soQ, soR⟩
    let Vl := V ∩ (fun y => Φ (l, y)) ⁻¹' Wl
    let Vr := V ∩ (fun y => Φ (v, y)) ⁻¹' Wr
    let W := Vl ∩ Vr
    obtain ⟨hVl, hleft⟩ := hΦ.restart hV hWl isOpen_Ioo isOpen_Ioo hlT hΨl
    obtain ⟨hVr, hright⟩ := hΦ.restart hV hWr isOpen_Ioo isOpen_Ioo hvT hΨr
    have hW : IsOpen W := hVl.inter hVr
    have hxW : x ∈ W := ⟨⟨hxV, kFH⟩, ⟨hxV, kFI⟩⟩
    have hWV : W ⊆ V := fun _ hy => hy.1.1
    have hX₁ := hX.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    obtain ⟨Θ, hΘ, heΘ, _⟩ := (hΦ.mono hWV subset_rfl).glue hX₁
      isOpen_Ioo (convex_Ioo _ _) hrJ isOpen_Ioo (convex_Ioo _ _) hW
      (hleft.mono inter_subset_left subset_rfl)
      (show l ∈ T r ∩ Ioo (l - δ) (l + δ) from
        ⟨hlT, ⟨by linarith, by linarith⟩⟩) (fun y hy => (hil _ hy.1.2).symm)
    have cqG : Ioo (s - q * L) (s + r * R) ⊆ T r ∪ Ioo (l - δ) (l + δ) := by
      intro t ht
      by_cases hlo : s - r * L < t
      · exact Or.inl ⟨hlo, ht.2⟩
      · right
        dsimp [l, u, q] at *
        constructor <;> nlinarith [ht.1, ht.2]
    have hvL : v ∈ Ioo (s - q * L) (s + r * R) := by
      dsimp [v, q]
      constructor <;> nlinarith [mul_pos hu hR, mul_pos hB hL, mul_pos hη hL]
    have hLJ : Ioo (s - q * L) (s + r * R) ⊆ J :=
      cqG.trans (union_subset hrJ hlJ)
    obtain ⟨Ξ, hΞ, heΞ, _⟩ := (hΘ.mono subset_rfl cqG).glue hX₁
      isOpen_Ioo (convex_Ioo _ _) hLJ isOpen_Ioo (convex_Ioo _ _) hW
      (hright.mono inter_subset_right subset_rfl)
      (show v ∈ Ioo (s - q * L) (s + r * R) ∩ Ioo (v - δ) (v + δ) from
        ⟨hvL, ⟨by linarith, by linarith⟩⟩)
      (fun y hy => (heΘ ⟨hvT, hy⟩).trans (hir _ hy.2.2).symm)
    have bZt : T q ⊆ Ioo (s - q * L) (s + r * R) ∪ Ioo (v - δ) (v + δ) := by
      intro t ht
      by_cases hhi : t < s + r * R
      · exact Or.inl ⟨ht.1, hhi⟩
      · right
        dsimp [v, u, q, T] at *
        constructor <;> nlinarith [ht.1, ht.2]
    have hq : 0 < q := by dsimp [q]; positivity
    have hsL : s ∈ Ioo (s - q * L) (s + r * R) := by
      constructor <;> nlinarith [mul_pos hq hL, mul_pos hr hR]
    have hqS : q ∈ S := by
      refine ⟨hq, bZt.trans (union_subset hLJ hvJ), W, Ξ, hW, hxW,
        hΞ.mono subset_rfl bZt, ?_⟩
      intro y hy
      exact (heΞ ⟨hsL, hy⟩).trans ((heΘ ⟨hsT hr, hy⟩).trans (hiΦ y (hWV hy)))
    have hqB := le_csSup hbounded hqS
    dsimp [q] at hqB
    linarith
  obtain ⟨r, ⟨_, _, V, Φ, hV, hxV, hΦ, hiΦ⟩, hr⟩ := hex
  refine ⟨V, Φ, hV, hxV, hΦ.mono subset_rfl ?_, hiΦ⟩
  intro t ht
  dsimp [T, L, R]
  constructor <;> nlinarith [ht.1, ht.2]
private theorem soS {J : Set ℝ} (hJ : IsOpen J)
    (hcJ : Convex ℝ J) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    ∃ a b : ℝ, s ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Icc a b ⊆ J := by
  have hlo : min s t ∈ J := by rcases le_total s t with h | h <;> simp [h, hs, ht]
  have hhi : max s t ∈ J := by rcases le_total s t with h | h <;> simp [h, hs, ht]
  obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hlo)
  obtain ⟨l', r', gku, hsub'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hhi)
  let a := (l + min s t) / 2
  let b := (max s t + r') / 2
  have ha : a < min s t := by dsimp [a]; linarith [hlr.1]
  have hb : max s t < b := by dsimp [b]; linarith [gku.2]
  have haJ : a ∈ J := hsub ⟨by dsimp [a]; linarith [hlr.1], ha.trans hlr.2⟩
  have hbJ : b ∈ J := hsub' ⟨gku.1.trans hb, by dsimp [b]; linarith [gku.2]⟩
  exact ⟨a, b, ⟨ha.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hb⟩,
    ⟨ha.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hb⟩,
    hcJ.ordConnected.out haJ hbJ⟩
theorem nLI
    {J : Set ℝ} (hJ : IsOpen J) (hcJ : Convex ℝ J)
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun tx : ℝ × M => (⟨tx.2, X tx.1 tx.2⟩ : TangentBundle (𝓡 n) M))
      (J ×ˢ univ))
    {s : ℝ} (hs : s ∈ J)
    (abP : ∀ (x : M) (a b : ℝ), s ∈ Icc a b → Icc a b ⊆ J →
      ∃ K : Set M, IsCompact K ∧ ∀ (I : Set ℝ),
        IsOpen I → Convex ℝ I → s ∈ I → ∀ (γ : ℝ → M), γ s = x →
          ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I →
          (∀ t ∈ I, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) γ t
            ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t)))) →
          ∀ t ∈ I ∩ Icc a b, γ t ∈ K) :
    ∃ Φ : ℝ × M → M, (∀ x, Φ (s, x) = x) ∧
      cd5 X univ J Φ := by
  classical
  have ahM (t : J) := soS hJ hcJ hs t.property
  choose a b hsa hta hab using ahM
  have acg (t : J) (x : M) :
      ∃ (V : Set M) (Φ : ℝ × M → M), IsOpen V ∧ x ∈ V ∧
        cd5 X V (Ioo (a t) (b t)) Φ ∧
        ∀ y ∈ V, Φ (s, y) = y :=
    soM hJ hX (hsa t) (hab t) x
      (abP x (a t) (b t) (Ioo_subset_Icc_self (hsa t)) (hab t))
  choose V Ψ hV hxV hΨ hiΨ using acg
  let Φ : ℝ × M → M := fun p => if ht : p.1 ∈ J then Ψ ⟨p.1, ht⟩ p.2 p else p.2
  have hX₁ := hX.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have he (t : J) (x : M) : EqOn Φ (Ψ t x) (Ioo (a t) (b t) ×ˢ V t x) := by
    rintro ⟨r, y⟩ ⟨hr, hy⟩
    have hrJ : r ∈ J := hab t (Ioo_subset_Icc_self hr)
    change (if h : r ∈ J then Ψ ⟨r, h⟩ y (r, y) else y) = Ψ t x (r, y)
    rw [dif_pos hrJ]
    exact fCi (isOpen_Ioo.inter isOpen_Ioo)
      ((convex_Ioo (a ⟨r, hrJ⟩) (b ⟨r, hrJ⟩)).inter (convex_Ioo (a t) (b t))).isPreconnected
      (hX₁.mono (prod_mono (inter_subset_right.trans
        (Ioo_subset_Icc_self.trans (hab t))) subset_rfl))
      (fun u hu => (hΨ ⟨r, hrJ⟩ y).orbit y (hxV _ _) u hu.1)
      (fun u hu => (hΨ t x).orbit y hy u hu.2)
      ⟨hsa _, hsa _⟩ ((hiΨ _ _ y (hxV _ _)).trans (hiΨ t x y hy).symm)
      ⟨hta _, hr⟩
  refine ⟨Φ, ?_, ⟨?_, ?_⟩⟩
  · intro x
    change (if h : s ∈ J then Ψ ⟨s, h⟩ x (s, x) else x) = x
    rw [dif_pos hs]
    exact hiΨ _ _ x (hxV _ _)
  · rintro ⟨t, x⟩ ⟨ht, _⟩
    have hmem : (t, x) ∈ Ioo (a ⟨t, ht⟩) (b ⟨t, ht⟩) ×ˢ V ⟨t, ht⟩ x :=
      ⟨hta _, hxV _ _⟩
    have hev : Φ =ᶠ[𝓝 (t, x)] Ψ ⟨t, ht⟩ x :=
      Filter.Eventually.mono ((isOpen_Ioo.prod (hV _ _)).mem_nhds hmem)
        (fun _ hp => he _ _ hp)
    exact (((hΨ _ _).smooth.contMDiffAt
      ((isOpen_Ioo.prod (hV _ _)).mem_nhds hmem)).congr_of_eventuallyEq hev).contMDiffWithinAt
  · intro x _ t ht
    have hev : (fun r => Φ (r, x)) =ᶠ[𝓝 t] (fun r => Ψ ⟨t, ht⟩ x (r, x)) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds (hta ⟨t, ht⟩))
        (fun r hr => he _ _ ⟨hr, hxV _ _⟩)
    have heval : Φ (t, x) = Ψ ⟨t, ht⟩ x (t, x) := he _ _ ⟨hta _, hxV _ _⟩
    apply (((hΨ ⟨t, ht⟩ x).orbit x (hxV _ _) t (hta _)).congr_of_eventuallyEq hev).congr_mfderiv
    rw [heval]
theorem jdT
    {J : Set ℝ} (hJ : IsOpen J) (hcJ : Convex ℝ J)
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun tx : ℝ × M => (⟨tx.2, X tx.1 tx.2⟩ : TangentBundle (𝓡 n) M))
      (J ×ˢ univ))
    (abP : ∀ (s : ℝ), s ∈ J → ∀ (x : M) (a b : ℝ),
      s ∈ Icc a b → Icc a b ⊆ J → ∃ K : Set M, IsCompact K ∧ ∀ (I : Set ℝ),
        IsOpen I → Convex ℝ I → s ∈ I → ∀ (γ : ℝ → M), γ s = x →
          ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I →
          (∀ t ∈ I, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) γ t
            ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t)))) →
          ∀ t ∈ I ∩ Icc a b, γ t ∈ K) :
    ∃ E : ℝ → ℝ → M → M,
      (∀ s ∈ J, ∀ x, E s s x = x) ∧
      (∀ s ∈ J, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
        (fun p : ℝ × M => E s p.1 p.2) (J ×ˢ univ)) ∧
      (∀ s ∈ J, ∀ x, ∀ t ∈ J, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun r => E s r x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (E s t x)))) ∧
      (∀ s ∈ J, ∀ t ∈ J, ∀ r ∈ J, ∀ x, E t r (E s t x) = E s r x) ∧
      (∀ s ∈ J, ∀ t ∈ J, Function.LeftInverse (E t s) (E s t) ∧
        Function.RightInverse (E t s) (E s t)) := by
  classical
  have hex (s : J) := nLI
    hJ hcJ hX s.property (abP s s.property)
  choose Φ hi hΦ using hex
  let E : ℝ → ℝ → M → M := fun s t x => if hs : s ∈ J then Φ ⟨s, hs⟩ (t, x) else x
  have oC : ∀ s ∈ J, ∀ x, E s s x = x := by
    intro s hs x
    simpa only [E, dif_pos hs] using hi ⟨s, hs⟩ x
  have hsmooth : ∀ s ∈ J, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : ℝ × M => E s p.1 p.2) (J ×ˢ univ) := by
    intro s hs
    simpa only [E, dif_pos hs] using (hΦ ⟨s, hs⟩).smooth
  have amZ : ∀ s ∈ J, ∀ x, ∀ t ∈ J, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n)
      (fun r => E s r x) t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (E s t x))) := by
    intro s hs x t ht
    have hE : E s = fun r y => Φ ⟨s, hs⟩ (r, y) := by
      funext r y
      exact dif_pos hs
    rw [hE]
    exact (hΦ ⟨s, hs⟩).orbit x (mem_univ x) t ht
  have hcomp : ∀ s ∈ J, ∀ t ∈ J, ∀ r ∈ J, ∀ x, E t r (E s t x) = E s r x := by
    intro s hs t ht r hr x
    exact fCi hJ hcJ.isPreconnected
      (hX.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
      (amZ t ht (E s t x)) (amZ s hs x) ht (oC t ht _) hr
  refine ⟨E, oC, hsmooth, amZ, hcomp, ?_⟩
  intro s hs t ht
  exact ⟨fun x => (hcomp s hs t ht s hs x).trans (oC s hs x),
    fun x => (hcomp t ht s hs t ht x).trans (oC t ht x)⟩
end Poincare.Manifold
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
structure agf
    (K : oz n M) : Prop where
  structural : p2X.{u} n
  cY1 : b6A.{u}
  dEa :
    ∀ {T' T : ℝ}, T' < 0 → 0 < T →
      ∀ H : axa n T' T,
        Nonempty (b17 H)
  wWv : ∀ R : ℝ, 0 < R →
    Nonempty (an6 K.flow 0 R)
  bmG : ∀ R : ℝ, 0 < R →
    Nonempty (aKl K.flow 0 R)
  cAZ : ∀ R : ℝ, 0 < R →
    Nonempty (dRc K.flow 0 R)
def mcx
    {K : oz n M} (S : afq K) : Prop :=
  Nonempty (awI S)
structure lPs (n : ℕ) : Prop where
  limits : ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (K : oz n M) (S : afq K),
    mcx S
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
structure auG : Prop where
  acO :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      (g : RiemannianMetric n M) (D : aO g), D.adt
  dA4 :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      (g : RiemannianMetric n M) (D : aO g) (x : M),
      D.aah 0 x = D.iQ x
  azp :
    ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (J : Set ℝ) (F : bY 3 M J),
      ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × M ↦ (F.connection p.1).aF p.2) (J ×ˢ Set.univ)
  ay4 :
    ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (J : Set ℝ) (F : bY 3 M J) (t : ℝ), t ∈ J → ∀ x : M,
      HasDerivWithinAt (fun s ↦ (F.connection s).aF x)
        ((F.connection t).laplacian (F.connection t).aF x +
          2 * (F.connection t).z6 x) J t
  bSP :
    ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (J : Set ℝ) (F : bY 3 M J) (t : ℝ), t ∈ J →
      ∀ (x : M) (v₁ v₂ v₃ v₄ : TangentSpace (𝓡 3) x),
      HasDerivWithinAt (fun s ↦ (F.connection s).jW x v₁ v₂ v₃ v₄)
        ((F.connection t).agS (F.connection t).wX x
          ![v₁, v₂, v₃, v₄] + (F.connection t).aMV x v₁ v₂ v₃ v₄) J t
  e4_evolution :
    ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (J : Set ℝ) (F : bY 3 M J) (t : ℝ), t ∈ J →
      ∀ (x : M) (v w : TangentSpace (𝓡 3) x),
      HasDerivWithinAt (fun s ↦ (F.connection s).e4 x v w)
        ((F.connection t).agS (F.connection t).v9 x ![v, w] +
          (F.connection t).bhf x v w) J t
  bfE :
    ∀ (k : ℕ) (K α r : ℝ), 0 < K → 0 < α → 0 < r →
      ∃ C : ℝ, 0 < C ∧
        ∀ (M : Type) [TopologicalSpace M]
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
          [T2Space M] [SecondCountableTopology M],
        ∀ (T : ℝ), 0 < T → T ≤ α / K →
        ∀ (F : bY 3 M (Set.Icc 0 T)) (p : M),
          IsCompact (closure ((F.metric 0).ball p r)) →
          (∀ t ∈ Set.Icc 0 T, ∀ x ∈ (F.metric 0).ball p r,
            (F.connection t).iQ x ≤ K) →
          ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ (F.metric 0).ball p (r / 2),
            (F.connection t).aah k x ≤ C / t ^ ((k : ℝ) / 2)
  ibo :
    ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [T2Space M] [SecondCountableTopology M] [ConnectedSpace M],
      ∀ (T : ℝ), 0 < T → ∀ F : bY 3 M (Set.Icc 0 T),
      (∀ t ∈ Set.Icc 0 T, (F.connection t).ahW) →
      ∀ p : M, (F.connection T).aF p = 0 →
        ∀ t ∈ Set.Icc 0 T, ∀ x : M, (F.connection t).iQ x = 0
  dEa :
    ∀ {T' T : ℝ}, T' < 0 → 0 < T →
      ∀ H : axa 3 T' T,
        Nonempty (b17 H)
  ev3 :
    ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [T2Space M] [SecondCountableTopology M]
      (I : mO) (F : bY 3 M I.domain)
      (Q : ℝ) (hQ : 0 < Q) (a : ℝ),
      Nonempty (bIN F Q hQ a)
  ahx :
    ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
      [SecondCountableTopology M] [ConnectedSpace M]
      (K : oz 3 M),
      ∀ t : ℝ, t ≤ 0 → ∀ x : M, 0 < (K.flow.connection t).aF x
  cS9 :
    ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
      [SecondCountableTopology M] [ConnectedSpace M]
      (K : oz 3 M),
      ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ x : M,
        (K.flow.connection s).aF x ≤ (K.flow.connection t).aF x
  bmQ :
    ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
      [SecondCountableTopology M] [ConnectedSpace M]
      (K : oz 3 M),
      ∀ t b : ℝ, t ≤ b → b ≤ 0 → ∀ x : M,
        (K.flow.connection t).iQ x ≤
          (K.flow.connection b).aF x
  dp9 :
    ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
      [SecondCountableTopology M] [ConnectedSpace M]
      (K : oz 3 M),
      ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ x : M, ∀ r : ℝ,
        (K.flow.metric s).ball x r ⊆ (K.flow.metric t).ball x r
  cSm :
    ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
      [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
      [SecondCountableTopology M] [ConnectedSpace M]
      (K : oz 2 M),
      Nonempty (bC7 K)
  isz :
    ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
      [SecondCountableTopology M] [ConnectedSpace M]
      (K : oz 3 M) (t : ℝ), t ≤ 0 →
      ∀ p : M, flB (K.flow.metric t) p
  iqf :
    ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
      [SecondCountableTopology M] [ConnectedSpace M]
      (K : oz 3 M), gED K
def eyL
    {kappa : ℝ} (S : ami kappa) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧
    ∀ k : ℕ,
      let B := S.term k
      let Crr := B.carrier
      letI : TopologicalSpace Crr.carrier := Crr.topologicalSpace
      letI : MeasurableSpace Crr.carrier := Crr.measurableSpace
      letI : BorelSpace Crr.carrier := Crr.borelSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Crr.carrier := Crr.chartedSpace
      letI : IsManifold (𝓡 3) ∞ Crr.carrier := Crr.isManifold
      letI : T2Space Crr.carrier := Crr.t2Space
      letI : T3Space Crr.carrier := Crr.t3Space
      letI : SecondCountableTopology Crr.carrier := Crr.abd
      letI : ConnectedSpace Crr.carrier := B.connectedSpace
      ∀ x : Crr.carrier,
        x ∈ Crr.bXB (B.flow.flow.metric 0) B.base r →
          (B.flow.flow.connection 0).aF x ≤ C
def bwv
    {kappa : ℝ} (S : ami kappa) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧
    ∀ k : ℕ,
      let B := S.term k
      let Crr := B.carrier
      letI : TopologicalSpace Crr.carrier := Crr.topologicalSpace
      letI : MeasurableSpace Crr.carrier := Crr.measurableSpace
      letI : BorelSpace Crr.carrier := Crr.borelSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Crr.carrier := Crr.chartedSpace
      letI : IsManifold (𝓡 3) ∞ Crr.carrier := Crr.isManifold
      letI : T2Space Crr.carrier := Crr.t2Space
      letI : T3Space Crr.carrier := Crr.t3Space
      letI : SecondCountableTopology Crr.carrier := Crr.abd
      letI : ConnectedSpace Crr.carrier := B.connectedSpace
      ∀ t : ℝ, t ≤ 0 → ∀ x : Crr.carrier,
        x ∈ Crr.bXB (B.flow.flow.metric 0) B.base r →
          |(B.flow.flow.connection t).iQ x| ≤ C
def p5G {kappa : ℝ}
    (B : awl kappa) : Prop :=
  let C := B.carrier
  letI : TopologicalSpace C.carrier := C.topologicalSpace
  letI : MeasurableSpace C.carrier := C.measurableSpace
  letI : BorelSpace C.carrier := C.borelSpace
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
  letI : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
  letI : T2Space C.carrier := C.t2Space
  letI : T3Space C.carrier := C.t3Space
  letI : SecondCountableTopology C.carrier := C.abd
  letI : ConnectedSpace C.carrier := B.connectedSpace
  ∀ t : ℝ, t ≤ 0 → ∃ K : ℝ, 0 ≤ K ∧ ∀ x : C.carrier,
    |(B.flow.flow.connection t).iQ x| ≤ K
def p5H {kappa : ℝ}
    (B : awl kappa) : Prop :=
  let C := B.carrier
  letI : TopologicalSpace C.carrier := C.topologicalSpace
  letI : MeasurableSpace C.carrier := C.measurableSpace
  letI : BorelSpace C.carrier := C.borelSpace
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
  letI : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
  letI : T2Space C.carrier := C.t2Space
  letI : T3Space C.carrier := C.t3Space
  letI : SecondCountableTopology C.carrier := C.abd
  letI : ConnectedSpace C.carrier := B.connectedSpace
  ∀ r₀ : ℝ, 0 < r₀ → ∀ p : C.carrier, ∀ r : ℝ, 0 < r → r ≤ r₀ →
    (∀ s ∈ Set.Ioc (-r ^ 2) 0, ∀ q ∈ (B.flow.flow.metric 0).ball p r,
      |(B.flow.flow.connection s).iQ q| ≤ r⁻¹ ^ 2) →
    ENNReal.ofReal (B.flow.kappa * r ^ 3) ≤
      m7 (B.flow.flow.metric 0)
        ((B.flow.flow.metric 0).ball p r)
def yET {kappa : ℝ}
    (B : awl kappa) : Prop :=
  let C := B.carrier
  letI : TopologicalSpace C.carrier := C.topologicalSpace
  letI : MeasurableSpace C.carrier := C.measurableSpace
  letI : BorelSpace C.carrier := C.borelSpace
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
  letI : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
  letI : T2Space C.carrier := C.t2Space
  letI : T3Space C.carrier := C.t3Space
  letI : SecondCountableTopology C.carrier := C.abd
  letI : ConnectedSpace C.carrier := B.connectedSpace
  d5.aio C (B.flow.flow.metric 0)
def yEU {kappa : ℝ}
    (B : awl kappa) : Prop :=
  let C := B.carrier
  letI : TopologicalSpace C.carrier := C.topologicalSpace
  letI : MeasurableSpace C.carrier := C.measurableSpace
  letI : BorelSpace C.carrier := C.borelSpace
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
  letI : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
  letI : T2Space C.carrier := C.t2Space
  letI : T3Space C.carrier := C.t3Space
  letI : SecondCountableTopology C.carrier := C.abd
  letI : ConnectedSpace C.carrier := B.connectedSpace
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x : C.carrier,
    |(B.flow.flow.connection 0).iQ x| ≤ K
def yEV {kappa : ℝ}
    (B : awl kappa) : Prop :=
  let C := B.carrier
  letI : TopologicalSpace C.carrier := C.topologicalSpace
  letI : MeasurableSpace C.carrier := C.measurableSpace
  letI : BorelSpace C.carrier := C.borelSpace
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
  letI : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
  letI : T2Space C.carrier := C.t2Space
  letI : T3Space C.carrier := C.t3Space
  letI : SecondCountableTopology C.carrier := C.abd
  letI : ConnectedSpace C.carrier := B.connectedSpace
  (B.flow.flow.connection 0).aF B.base = 1
noncomputable def cSr (r : ℕ)
    (f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 3)) :=
  iteratedFDerivWithin ℝ r f (Set.Iic (0 : ℝ) ×ˢ Set.univ) p
def aqw {kappa : ℝ}
    {S : ami kappa}
    (G : aFe S)
    (e : ∀ j, aGJ
      (source := S.term (G.subsequence j)) (target := G.limit)
      (Set.Iic 0 ×ˢ G.exhaustion j)) : Prop :=
  let C := G.limit.carrier
  letI : TopologicalSpace C.carrier := C.topologicalSpace
  letI : MeasurableSpace C.carrier := C.measurableSpace
  letI : BorelSpace C.carrier := C.borelSpace
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
  letI : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
  letI : T2Space C.carrier := C.t2Space
  letI : T3Space C.carrier := C.t3Space
  letI : SecondCountableTopology C.carrier := C.abd
  letI : ConnectedSpace C.carrier := G.limit.connectedSpace
  ∀ q : C.carrier, ∀ j r : ℕ,
    ∀ K : Set (ℝ × EuclideanSpace ℝ (Fin 3)), IsCompact K →
    K ⊆ {p | p.1 ≤ 0 ∧ p.2 ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm p.2 ∈ G.exhaustion j} →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N,
      ∀ a b : Fin 3, ∀ p ∈ K,
        ‖cSr r
            (dDn
              (source := S.term (G.subsequence k)) (target := G.limit)
              (e k) q a b) p -
          cSr r
            (d5.ahT C q
              (fun t x v w ↦ (G.limit.flow.flow.metric t).inner x v w) a b) p‖ < ε
structure bdZ {kappa : ℝ}
    {S : ami kappa}
    (G : aFe S) : Prop where
  yEW : ∀ j,
    ((0 : ℝ), G.limit.base) ∈ Set.Iic 0 ×ˢ G.exhaustion j
  dTg :
    ∃ e : ∀ j, aGJ
      (source := S.term (G.subsequence j)) (target := G.limit)
      (Set.Iic 0 ×ˢ G.exhaustion j),
      (∀ j,
        (∀ t ∈ G.cRl j, ∀ x ∈ G.exhaustion j,
          (e j).toFun (t, x) = (G.embedding j).toFun (t, x)) ∧
        (e j).toFun (0, G.limit.base) =
          (0, (S.term (G.subsequence j)).base)) ∧
      (∀ j (s t : ℝ) (x : G.limit.carrier.carrier),
        s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion j →
          ((e j).toFun (s, x)).2 = ((e j).toFun (t, x)).2) ∧
      aqw G e
  yEX : yET G.limit
  yEY : yEU G.limit
  asd_at_zero : p5H G.limit
  yEZ : yEV G.limit
structure fjH
    (N : fSj) where
  convergence : aFe N.sequence
  lEN : eyL N.sequence
  cmZ : bwv N.sequence
  yES : p5G convergence.limit
  cmU : bdZ convergence
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T3Space M]
def jZB (g : RiemannianMetric n M) (p : M) (r : ℝ) :
    Opens M := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  exact ⟨g.ball p r, isOpen_lt (continuous_const.edist continuous_id) continuous_const⟩
namespace asF
variable {I : mO} {g : ℝ → RiemannianMetric n M}
theorem jZD (P : asF g I)
    (c : a82 g) (p : P.product.e9.Point) :
    bfH P.aIM p =
      (c (P.product.e9.rW p)).iQ (P.aaF p) := by
  obtain ⟨t, x⟩ := p
  have hs := (c t.val).bj7
    (P.aIM.at1 t.val) isOpen_univ
    (P.product.ag2 t).contMDiff.contMDiffOn
    (fun y _ v w => (P.product.dBx t y v w).symm) (mem_univ x)
  have heq : P.product.ag2 t x =
      (⟨(t, x), rfl⟩ : (P.product.slices t.val).Point) := by
    apply Subtype.ext
    exact P.product.b1d t x
  rw [heq] at hs
  exact hs.symm
variable [T2Space M] [SecondCountableTopology M]
theorem yyC (F : bY n M I.domain)
    (P : asF F.metric I)
    (T : ℝ) (hT : T ∈ I.domain) (p : M) (r : ℝ) (hr : 0 < r)
    (J : mO) (hJ : J.domain = Icc (T - r ^ 2) T)
    (hJI : J.domain ⊆ I.domain)
    (kq : ∀ s ∈ Icc (T - r ^ 2) T, ∀ q ∈ (F.metric T).ball p r,
      (F.connection s).iQ q ≤ r⁻¹ ^ 2) :
    Nonempty (byh (P.vxc F) T
      (P.product.ag2 ⟨T, hT⟩ p) r J
      (jZB (F.metric T) p r)) := by
  let U := jZB (F.metric T) p r
  let e := P.product.ag2 ⟨T, hT⟩
  obtain ⟨ct, hct⟩ := P.product.compatible.fgq M I J hJI
    P.product.amx
  obtain ⟨cs, hcs⟩ := P.product.compatible.fgr M J ct U
  obtain ⟨gm⟩ := P.product.compatible.d7P U J cs
  have hmap (s : (P.product.oZ.interval J).Point) (q : U) :
      cs.tol9 (s, q) = (⟨s.val, hJI s.property⟩, q.val) := by
    rw [hcs, hct, P.product.bIM]
    rfl
  have hbase : T ∈ J.domain := by rw [hJ]; exact ⟨by nlinarith [sq_nonneg r], le_rfl⟩
  refine ⟨{
    radius_pos := hr
    dQ7 := hJ
    aKG := hbase
    embedding := cs
    metric := gm
    aSP := fun q : U => e q.val
    d7Q := e.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal
    da4 := ?_
    based := ?_
    ic9 := (e.contMDiff.comp contMDiff_subtype_val).contMDiffOn
    jAF := ?_
    apC := ?_ }⟩
  · change range (fun q : U => e q.val) = _
    rw [show range (fun q : U => e q.val) = e '' (F.metric T).ball p r by
      ext y; constructor
      · rintro ⟨q, rfl⟩; exact ⟨q.val, q.property, rfl⟩
      · rintro ⟨q, hq, rfl⟩; exact ⟨⟨q, hq⟩, rfl⟩]
    exact RiemannianMetric.g6l (F.metric T)
      (P.product.slices T).abN e
      (fun q v w => (P.product.dBx ⟨T, hT⟩ q v w).symm) p r
  · intro q
    rw [hmap, P.product.b1d]
  · intro q
    rw [Poincare.Geometry.Manifold.ahV.djr U e
      (e.contMDiff.mdifferentiable (by simp) q.val)]
    exact ((F.metric T).aXJ
      (P.product.slices T).abN q.val
      (fun v w => P.product.dBx ⟨T, hT⟩ q.val v w)).injective
  · intro s q
    change bfH P.aIM (cs.tol9 (s, q)) ≤ _
    rw [hmap, P.jZD F.connection]
    exact kq s.val (hJ ▸ s.property) q.val q.property
end asF
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.bfX
private lemma dSo
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ E]
    {f : ℝ → E →L[ℝ] G} {S : Set ℝ} {t : ℝ}
    (hf : ∀ v, DifferentiableWithinAt ℝ (fun s => f s v) S t) :
    DifferentiableWithinAt ℝ f S t := by
  let d := Module.finrank ℝ E
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℝ] G)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.differentiableAt.comp_differentiableWithinAt t
    (differentiableWithinAt_pi.mpr fun i => hf _)
private lemma eSF
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set ℝ} {t : ℝ}
    (ht : UniqueDiffWithinAt ℝ S t) (L : ℝ → E →L[ℝ] ℝ)
    (hL : ∀ a, DifferentiableWithinAt ℝ (fun s => L s a) S t)
    {v : ℝ → E} {v' : E} {d : ℝ}
    (hv : HasDerivWithinAt v v' S t)
    (hd : HasDerivWithinAt (fun s => L s (v t)) d S t) :
    HasDerivWithinAt (fun s => L s (v s)) (d + L t v') S t := by
  have h := (dSo hL).hasDerivWithinAt
  have nT := h.clm_apply (hasDerivWithinAt_const t S (v t))
  have he := hd.derivWithin ht
  have he' := nT.derivWithin ht
  have hval : d = (derivWithin L S t) (v t) := by
    calc
      d = derivWithin (fun s => L s (v t)) S t := he.symm
      _ = (derivWithin L S t) (v t) := by simpa only [map_zero, add_zero] using he'
  simpa only [hval, add_comm] using h.clm_apply hv
private lemma lGn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set ℝ} {t : ℝ}
    (ht : UniqueDiffWithinAt ℝ S t)
    (A : ℝ → MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (dA : (Fin 4 → E) → ℝ)
    (hA : ∀ q, HasDerivWithinAt (fun s => A s q) (dA q) S t)
    {u v w z : ℝ → E} {u' v' w' z' : E}
    (hu : HasDerivWithinAt u u' S t) (hv : HasDerivWithinAt v v' S t)
    (hw : HasDerivWithinAt w w' S t) (hz : HasDerivWithinAt z z' S t) :
    HasDerivWithinAt (fun s => A s ![u s, v s, w s, z s])
      (dA ![u t, v t, w t, z t] + A t ![u', v t, w t, z t] +
        A t ![u t, v', w t, z t] + A t ![u t, v t, w', z t] +
        A t ![u t, v t, w t, z']) S t := by
  classical
  let L (s : ℝ) (q : Fin 4 → E) (i : Fin 4) :=
    ((A s).toLinearMap q i).toContinuousLinearMap
  have hL (s : ℝ) (q : Fin 4 → E) (i : Fin 4) (a : E) :
      L s q i a = A s (Function.update q i a) := rfl
  have e0 (a b c d r : E) : Function.update ![a, b, c, d] 0 r = ![r, b, c, d] := by
    ext i; fin_cases i <;> simp
  have e1 (a b c d r : E) : Function.update ![a, b, c, d] 1 r = ![a, r, c, d] := by
    ext i; fin_cases i <;> simp
  have e2 (a b c d r : E) : Function.update ![a, b, c, d] 2 r = ![a, b, r, d] := by
    ext i; fin_cases i <;> simp
  have e3 (a b c d r : E) : Function.update ![a, b, c, d] 3 r = ![a, b, c, r] := by
    ext i; fin_cases i <;> simp
  have h1 (b c d : E) : HasDerivWithinAt (fun s => A s ![u s, b, c, d])
      (dA ![u t, b, c, d] + A t ![u', b, c, d]) S t := by
    simpa only [hL, e0] using eSF ht
      (fun s => L s ![0, b, c, d] 0)
      (fun a => by simpa only [hL, e0] using (hA ![a, b, c, d]).differentiableWithinAt)
      hu (by simpa only [hL, e0] using hA ![u t, b, c, d])
  have h2 (c d : E) : HasDerivWithinAt (fun s => A s ![u s, v s, c, d])
      (dA ![u t, v t, c, d] + A t ![u', v t, c, d] + A t ![u t, v', c, d]) S t := by
    simpa only [hL, e1] using eSF ht
      (fun s => L s ![u s, 0, c, d] 1)
      (fun b => by simpa only [hL, e1] using (h1 b c d).differentiableWithinAt)
      hv (by simpa only [hL, e1] using h1 (v t) c d)
  have h3 (d : E) : HasDerivWithinAt (fun s => A s ![u s, v s, w s, d])
      (dA ![u t, v t, w t, d] + A t ![u', v t, w t, d] +
        A t ![u t, v', w t, d] + A t ![u t, v t, w', d]) S t := by
    simpa only [hL, e2] using eSF ht
      (fun s => L s ![u s, v s, 0, d] 2)
      (fun c => by simpa only [hL, e2] using (h2 c d).differentiableWithinAt)
      hw (by simpa only [hL, e2] using h2 (w t) d)
  simpa only [hL, e3] using eSF ht
    (fun s => L s ![u s, v s, w s, 0] 3)
    (fun d => by simpa only [hL, e3] using (h3 d).differentiableWithinAt)
    hz (by simpa only [hL, e3] using h3 (z t))
end PoincareMT.bfX
namespace PoincareMT.bY.Frame
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {a b : ℝ}
theorem yzt
    (F : bY n M (Ico a b))
    (aDO : ∀ s, (F.connection s).adt)
    (ay2 : ∀ t ∈ Ico a b, ∀ x : M,
      ∀ u v w z : TangentSpace (𝓡 n) x,
      HasDerivWithinAt (fun s => (F.connection s).jW x u v w z)
        ((F.connection t).agS (F.connection t).wX x ![u, v, w, z] +
          (F.connection t).aMV x u v w z) (Ico a b) t)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : M)
    (u v w z : TangentSpace (𝓡 n) x) :
    HasDerivAt
      (fun s => (F.connection s).jW x
        (anK F s x u) (anK F s x v)
        (anK F s x w) (anK F s x z))
      ((F.connection t).agS (F.connection t).wX x
          ![anK F t x u, anK F t x v,
            anK F t x w, anK F t x z] +
        2 * ((F.connection t).aua x
            (anK F t x u) (anK F t x v)
            (anK F t x w) (anK F t x z) -
          (F.connection t).aua x
            (anK F t x u) (anK F t x v)
            (anK F t x z) (anK F t x w) -
          (F.connection t).aua x
            (anK F t x u) (anK F t x z)
            (anK F t x v) (anK F t x w) +
          (F.connection t).aua x
            (anK F t x u) (anK F t x w)
            (anK F t x v) (anK F t x z))) t := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) x
  choose A hA using fun s => (aDO s).1.1 x
  let dA (q : Fin 4 → TangentSpace (𝓡 n) x) :=
    (F.connection t).agS (F.connection t).wX x
        ![q 0, q 1, q 2, q 3] +
      (F.connection t).aMV x (q 0) (q 1) (q 2) (q 3)
  have nT (q : Fin 4 → TangentSpace (𝓡 n) x) :
      HasDerivWithinAt (fun s => A s q) (dA q) (Ico a b) t := by
    simpa only [← hA, aO.wX] using
      ay2 t ⟨ht.1.le, ht.2⟩ x (q 0) (q 1) (q 2) (q 3)
  have anc (q : TangentSpace (𝓡 n) x) :
      HasDerivWithinAt (fun s => anK F s x q)
        (bEC (F.connection t) x (anK F t x q)) (Ico a b) t := by
    have h := (lGu F ⟨ht.1.le, ht.2⟩ x).clm_apply
      (hasDerivWithinAt_const t (Ico a b) q)
    simpa only [map_zero, add_zero, ContinuousLinearMap.comp_apply,
      pgI F x ⟨ht.1.le, ht.2⟩, bEC] using h
  have hn : Ico a b ∈ 𝓝 t := Ico_mem_nhds ht.1 ht.2
  have fRc := bfX.lGn
    (uniqueDiffWithinAt_of_mem_nhds hn) A dA nT
    (anc u) (anc v) (anc w) (anc z)
  simp [← hA, aO.wX, dA] at fRc
  apply (fRc.hasDerivAt hn).congr_deriv
  have hcancel := nP1 (F.connection t) (aDO t) x
    (anK F t x u) (anK F t x v)
    (anK F t x w) (anK F t x z)
  linear_combination hcancel
end PoincareMT.bY.Frame
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure b2k (_n : ℕ) : Prop where
  acO :
    ∀ (d : ℕ) (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
      (g : RiemannianMetric d M) (D : aO g), D.adt
  dA4 :
    ∀ (d : ℕ) (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
      (g : RiemannianMetric d M) (D : aO g) (x : M),
      D.aah 0 x = D.iQ x
  azp :
    ∀ (d : ℕ) (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
      (J : Set ℝ) (F : bY d M J),
      ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 d)) (𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × M ↦ (F.connection p.1).aF p.2) (J ×ˢ Set.univ)
  ay4 :
    ∀ (d : ℕ) (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
      (J : Set ℝ) (F : bY d M J) (t : ℝ), t ∈ J → ∀ x : M,
      HasDerivWithinAt (fun s ↦ (F.connection s).aF x)
        ((F.connection t).laplacian (F.connection t).aF x +
          2 * (F.connection t).z6 x) J t
  bSP :
    ∀ (d : ℕ) (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
      (J : Set ℝ) (F : bY d M J) (t : ℝ), t ∈ J →
      ∀ (x : M) (v₁ v₂ v₃ v₄ : TangentSpace (𝓡 d) x),
      HasDerivWithinAt (fun s ↦ (F.connection s).jW x v₁ v₂ v₃ v₄)
        ((F.connection t).agS (F.connection t).wX x
          ![v₁, v₂, v₃, v₄] + (F.connection t).aMV x v₁ v₂ v₃ v₄) J t
  e4_evolution :
    ∀ (d : ℕ) (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
      (J : Set ℝ) (F : bY d M J) (t : ℝ), t ∈ J →
      ∀ (x : M) (v w : TangentSpace (𝓡 d) x),
      HasDerivWithinAt (fun s ↦ (F.connection s).e4 x v w)
        ((F.connection t).agS (F.connection t).v9 x ![v, w] +
          (F.connection t).bhf x v w) J t
  bfE :
    ∀ (d k : ℕ) (K α r : ℝ), 0 < K → 0 < α → 0 < r →
      ∃ C : ℝ, 0 < C ∧
        ∀ (M : Type u) [TopologicalSpace M]
          [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
          [T2Space M] [SecondCountableTopology M],
        ∀ T : ℝ, 0 < T → T ≤ α / K →
        ∀ (F : bY d M (Set.Icc 0 T)) (p : M),
          IsCompact (closure ((F.metric 0).ball p r)) →
          (∀ t ∈ Set.Icc 0 T, ∀ x ∈ (F.metric 0).ball p r,
            (F.connection t).iQ x ≤ K) →
          ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ (F.metric 0).ball p (r / 2),
            (F.connection t).aah k x ≤ C / t ^ ((k : ℝ) / 2)
  fkA :
    ∀ (d : ℕ) (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
      [T3Space M] (g : RiemannianMetric d M) (x y : M),
      letI : Bundle.RiemannianBundle (TangentSpace (𝓡 d) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
          (TangentSpace (𝓡 d) : M → Type _) :=
        ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
      letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 d) M
      edist x y = g.edist x y
  fkB :
    ∀ (d : ℕ) (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M],
      ∀ F : bY d M (Set.Iic 0),
      (∀ t ≤ 0, mC (F.metric t)) →
      (∀ t ≤ 0, ∀ x : M,
        aO.aaO (F.connection t) x) →
      (∀ t ≤ 0, ∃ K : ℝ, 0 ≤ K ∧
        ∀ x : M, aO.bEA (F.connection t) K x) →
      (∀ t ≤ 0, ∃ x : M, (F.connection t).iQ x ≠ 0) →
      ∀ t ≤ 0, ∀ x : M, ∀ v : TangentSpace (𝓡 d) x,
        ∃ dR : ℝ,
          HasDerivWithinAt (fun s ↦ (F.connection s).aF x) dR
            (Set.Iic 0) t ∧
          dR + 2 * (mvfderiv (𝓡 d)
            (fun y ↦ (F.connection t).aF y) x) v +
            2 * (F.connection t).e4 x v v ≥ 0
  dEa :
    ∀ {d : ℕ} {T' T : ℝ}, T' < 0 → 0 < T →
      ∀ H : axa d T' T,
        Nonempty (b17 H)
  eTv : b1b.{u} 3
  dno :
    ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [T2Space M] [SecondCountableTopology M] [Nonempty M]
      (I : mO) (F : bY 3 M I.domain),
      ∃ R : asF F.metric I,
        a0G R.aIM
  ev3 :
    ∀ (d : ℕ) (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
      [T2Space M] [SecondCountableTopology M]
      (I : mO) (F : bY d M I.domain)
      (Q : ℝ) (hQ : 0 < Q) (a : ℝ),
      Nonempty (bIN F Q hQ a)
  bkE :
    ∀ (d : ℕ) (M N : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
      [TopologicalSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
      [T3Space M] [MeasurableSpace M] [BorelSpace M]
      [T3Space N] [MeasurableSpace N] [BorelSpace N]
      (g : RiemannianMetric d M) (h : RiemannianMetric d N)
      (f : Diffeomorph (𝓡 d) (𝓡 d) M N ∞) (Q : ℝ), 0 < Q →
      ame g h f Q → aI5 g h f Q
  exponential :
    ∀ (X : Type u) [TopologicalSpace X] (time : X → ℝ)
      (I : mO) (G : wN 3 X time I),
      Nonempty (gzv G)
  d7W :
    ∀ (X : Type u) [TopologicalSpace X] (time : X → ℝ)
      (I : mO) (G : wN 3 X time I)
      (O : b1b.{u} 3),
      fh0 G O
  cnb_generalized : fNu.{u} 3
  imr : lPm.{u} 3
  wWq :
    ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
      [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
      [SecondCountableTopology M] [ConnectedSpace M]
      (_K : oz 2 M), CompactSpace M
  ims :
    ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
      [SecondCountableTopology M] [ConnectedSpace M]
      (K : oz 3 M) (S : afq K),
      ∃ L : awI S,
        fSi S L
  wWr : ∀ d : ℕ, lPk.{u} d
structure gFi (n : ℕ) where
  data : p23
  yyA :
    ∀ {M₃ : Type u} [TopologicalSpace M₃]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃]
      [IsManifold (𝓡 3) ∞ M₃] [MeasurableSpace M₃] [BorelSpace M₃]
      [T2Space M₃] [T3Space M₃] [SecondCountableTopology M₃]
      [ConnectedSpace M₃]
      (K : oz 3 M₃),
      aWx K ∨
        aBl K.flow data.ewx
  gF1 :
    ∀ {M₃ : Type u} [TopologicalSpace M₃]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃]
      [IsManifold (𝓡 3) ∞ M₃] [MeasurableSpace M₃] [BorelSpace M₃]
      [T2Space M₃] [T3Space M₃] [SecondCountableTopology M₃]
      [ConnectedSpace M₃]
      (K : oz 3 M₃),
      ¬ aWx K →
        aBl K.flow data.ewx
  iq7 :
    ∀ {M' : Type u} [TopologicalSpace M']
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
      [IsManifold (𝓡 n) ∞ M'] [MeasurableSpace M'] [BorelSpace M']
      [T2Space M'] [T3Space M'] [SecondCountableTopology M']
      [ConnectedSpace M']
      (K : oz n M'),
      gED K
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
private noncomputable def yEB
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (acC : avd.{u} n)
    (K : oz n M) (tau : ℝ) (kB : 0 < tau) :
    aUH K tau := by
  let I : mO := ⟨Iic 0, ordConnected_Iic,
    ⟨-1, by norm_num, 0, by simp, by norm_num⟩⟩
  have hQ : 0 < 1 / tau := one_div_pos.mpr kB
  let R := Classical.choice (acC.a4h M I K.flow (1 / tau) hQ 0)
  have htime (s : ℝ) : am6 (1 / tau) 0 s = tau * s := by
    simp [am6, mul_comm]
  have hsub : Iio 0 ⊆ (alD (1 / tau) hQ 0 I).domain := by
    intro s hs
    rw [a4i]
    change am6 (1 / tau) 0 s ≤ 0
    rw [htime]
    exact mul_nonpos_of_nonneg_of_nonpos kB.le hs.le
  let G := Poincare.Geometry.bY.ad8.asr R.flow hsub
    ordConnected_Iio ⟨-2, by norm_num, -1, by norm_num, by norm_num⟩
  have atI (s : ℝ) : aI5 (K.flow.metric (tau * s))
      (G.metric s) (Diffeomorph.refl (𝓡 n) M ∞) (1 / tau) := by
    change aI5 (K.flow.metric (tau * s))
      (R.flow.metric s) (Diffeomorph.refl (𝓡 n) M ∞) (1 / tau)
    rw [← htime]
    exact R.ctA s
  exact {
    ai5 := kB
    flow := G
    dVx := by
      intro s _ x v w
      change (R.flow.metric s).inner x v w = _
      rw [← htime]
      exact R.ahN s x v w
    e4_scale := by
      intro s _ x v w
      have h := (atI s).b86 (K.flow.connection (tau * s)) (G.connection s) x v w
      simp only [Diffeomorph.coe_refl, mfderiv_id] at h
      change (G.connection s).e4 x v w =
        (K.flow.connection (tau * s)).e4 x v w at h
      exact h
    dDt := by
      intro s _ x
      simpa only [Diffeomorph.coe_refl, id_eq, one_div, div_inv_eq_mul, mul_comm]
        using (atI s).scalar_eq (K.flow.connection (tau * s)) (G.connection s) x
    jZA := by
      intro s _ x
      simpa only [Diffeomorph.coe_refl, id_eq, one_div, div_inv_eq_mul, mul_comm]
        using (atI s).bEU (K.flow.connection (tau * s)) (G.connection s) x }
theorem pvB (n : ℕ)
    (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (K : oz n M) (reference : M) (tau : ℕ → ℝ)
    (ai5 : ∀ k, 0 < tau k)
    (gFZ : Filter.Tendsto tau Filter.atTop Filter.atTop)
    (isv : lPl K)
    (acC : avd.{u} n) :
    lCa K reference tau := by
  classical
  have hmin (k : ℕ) : ∃ q : M,
      (∀ y : M, aat K.flow 0 reference q (tau k) ≤
        aat K.flow 0 reference y (tau k)) ∧
      aat K.flow 0 reference q (tau k) ≤ (n : ℝ) / 2 := by
    let V := Classical.choice (isv (tau k + 1) (by linarith [ai5 k]))
    exact V.idu reference (tau k) (ai5 k) (by linarith)
  choose base hbase hbound using hmin
  exact ⟨{
    sequence := {
      reference := reference
      scale := tau
      iO := ai5
      fkc := gFZ
      rescaling := fun k ↦ yEB acC K (tau k) (ai5 k)
      base := base
      p21 := hbase
      f0y := hbound }
    gEk := rfl
    baS := rfl }⟩
end PoincareMT
end
section
open Filter Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
variable {S : aew.{u}}
  {epsilon aQJ kappa r₀ mu : ℝ}
theorem Cylinder.p93
    (hC : kD.{u})
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    {k : ℕ} {C : l5.{u}} {U : Set C.carrier}
    {tau D : ℝ} (kB : 0 ≤ tau) (hD : 4 ≤ D)
    (e : abI (S.flow k) C (S.base k).1 (S.scale k)
      (Icc (-tau) 0) U)
    (x : C.carrier) (hx : x ∈ U)
    (yP : (S.flow k).scalar (e.aaF 0 ⟨neg_nonpos.mpr kB, le_rfl⟩ x) ≤
      D * S.scale k)
    (htime : 8 * H.awW * D * tau ≤ 1) :
    ∀ s (hs : s ∈ Icc (-tau) 0),
      (S.flow k).scalar (e.aaF s hs x) ≤ 2 * D * S.scale k := by
  classical
  let f : ℝ → ℝ := dF8 e x
  have atG (s : ℝ) : ∃ d : ℝ, s ∈ Icc (-tau) 0 →
      HasDerivWithinAt f d (Icc (-tau) 0) s ∧
        (4 * S.scale k ≤ f s →
          |d| ≤ H.awW / S.scale k * f s ^ 2) := by
    by_cases hs : s ∈ Icc (-tau) 0
    · obtain ⟨d, hd, apU⟩ := mfV hC H e hs hs.2 x hx
      exact ⟨d, fun _ => ⟨hd, apU⟩⟩
    · exact ⟨0, fun hs' => (hs hs').elim⟩
  choose d hd using atG
  have hQ : 0 < S.scale k := S.aez k
  have aNG : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have aI4 : 8 * (H.awW / S.scale k) * (D * S.scale k) *
      (0 - -tau) ≤ 1 := by
    calc
      8 * (H.awW / S.scale k) * (D * S.scale k) * (0 - -tau) =
          8 * H.awW * D * tau := by
        rw [zero_sub, neg_neg]
        field_simp
      _ ≤ 1 := htime
  have hzero : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨neg_nonpos.mpr kB, le_rfl⟩
  have evD : f 0 ≤ D * S.scale k := by
    simpa only [f, f04 e x hzero] using yP
  have hbound := p8i
    (f := f) (f' := d) (div_pos H.bGd hQ) (mul_pos aNG hQ)
    (mul_le_mul_of_nonneg_right hD hQ.le)
    (fun s hs => (hd s hs).1) evD (fun s hs => (hd s hs).2) aI4
  intro s hs
  simpa only [f, f04 e x hs, mul_assoc] using hbound s hs
theorem yRT
    (hC : kD.{u})
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    (hbound : bDu S) (A : ℝ) (hA : 0 < A) :
    ∃ D : ℝ, 4 ≤ D ∧ ∃ tau : ℝ, 0 < tau ∧ ∀ᶠ k : ℕ in atTop,
      ∀ x ∈ S.aj2 k A,
        ∃ e : abI (S.flow k) ((S.flow k).slice (S.base k).1)
          (S.base k).1 (S.scale k) (Icc (-tau) 0) ({x} : Set _),
          (∀ h₀, e.aaF 0 h₀ x = (⟨(S.base k).1, x⟩ : (S.flow k).point)) ∧
            ∀ s (hs : s ∈ Icc (-tau) 0),
              (S.flow k).scalar (e.aaF s hs x) ≤ 2 * D * S.scale k := by
  obtain ⟨D₀, _, hD₀⟩ := hbound A hA
  let D : ℝ := max 4 D₀
  have hD : 4 ≤ D := le_max_left _ _
  have aNG : 0 < D := lt_of_lt_of_le (by norm_num) hD
  obtain ⟨caU, yR3, yR4⟩ := yR5
    hbound H.cJD H.eTU A hA
  have hden : 0 < 8 * H.awW * D := by
    exact mul_pos (mul_pos (by norm_num) H.bGd) aNG
  let tau : ℝ := min caU (1 / (8 * H.awW * D))
  have kB : 0 < tau := lt_min yR3 (one_div_pos.mpr hden)
  have htime : 8 * H.awW * D * tau ≤ 1 := by
    have hle : tau ≤ 1 / (8 * H.awW * D) := min_le_right _ _
    simpa only [mul_comm] using (le_div_iff₀ hden).mp hle
  refine ⟨D, hD, tau, kB, ?_⟩
  filter_upwards [hD₀, yR4] with k hk bMD
  intro x hx
  obtain ⟨e₀, he₀⟩ := bMD x hx
  have j1f : Icc (-tau) 0 ⊆ Icc (-caU) 0 :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) le_rfl
  let e := Cylinder.restrict e₀ j1f Subset.rfl
  have hzero : ∀ h₀, e.aaF 0 h₀ x = (⟨(S.base k).1, x⟩ : (S.flow k).point) :=
    fun h₀ => he₀ (j1f h₀)
  have yP : (S.flow k).scalar
      (e.aaF 0 ⟨neg_nonpos.mpr kB.le, le_rfl⟩ x) ≤ D * S.scale k := by
    exact (congrArg (S.flow k).scalar (hzero _)).le.trans ((hk x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right 4 D₀) (S.aez k).le))
  refine ⟨e, hzero, ?_⟩
  exact Cylinder.p93 hC H kB.le hD e x
    (mem_singleton x) yP htime
theorem yRV
    (hC : kD.{u})
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    {D : ℝ} (hD : 4 ≤ D)
    (yP : ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      ∀ x ∈ S.aj2 k A,
        (S.flow k).scalar ⟨(S.base k).1, x⟩ ≤ D * S.scale k) :
    ∃ tau : ℝ, 0 < tau ∧ ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      ∀ x ∈ S.aj2 k A,
        ∃ e : abI (S.flow k) ((S.flow k).slice (S.base k).1)
          (S.base k).1 (S.scale k) (Icc (-tau) 0) ({x} : Set _),
          (∀ h₀, e.aaF 0 h₀ x = (⟨(S.base k).1, x⟩ : (S.flow k).point)) ∧
            ∀ s (hs : s ∈ Icc (-tau) 0),
              (S.flow k).scalar (e.aaF s hs x) ≤ 2 * D * S.scale k := by
  have aNG : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have hden : 0 < 8 * H.awW * D :=
    mul_pos (mul_pos (by norm_num) H.bGd) aNG
  let tau : ℝ := min (mu / D) (1 / (8 * H.awW * D))
  have kB : 0 < tau :=
    lt_min (div_pos H.cJD aNG) (one_div_pos.mpr hden)
  have htime : 8 * H.awW * D * tau ≤ 1 := by
    have hle : tau ≤ 1 / (8 * H.awW * D) := min_le_right _ _
    simpa only [mul_comm] using (le_div_iff₀ hden).mp hle
  refine ⟨tau, kB, ?_⟩
  intro A hA
  filter_upwards [yP A hA, H.eTU A hA] with k hbound aRR
  intro x hx
  obtain ⟨line⟩ := aRR x hx
  have j1f : Icc (-tau) 0 ⊆ line.dEo := by
    apply Subset.trans _ line.irj
    have hle : tau ≤ irA S k x mu :=
      (min_le_left _ _).trans
        (p94 H.cJD.le (by linarith) (hbound x hx))
    exact Icc_subset_Icc (neg_le_neg hle) le_rfl
  let e := Cylinder.restrict line.embedding j1f Subset.rfl
  have hzero : ∀ h₀, e.aaF 0 h₀ x = (⟨(S.base k).1, x⟩ : (S.flow k).point) :=
    fun _ => line.aL2
  refine ⟨e, hzero, ?_⟩
  apply Cylinder.p93 hC H kB.le hD e x
    (mem_singleton x) _ htime
  exact (congrArg (S.flow k).scalar (hzero _)).le.trans (hbound x hx)
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle Topology ENNReal intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M]
structure ljY {t₀ t₁ : ℝ}
    (ag7 : aVC.{u})
    {aoN : aLi.{u}}
    (ari : a1z ag7 aoN)
    (P : bLt M t₀ t₁)
    (C : eOA P) where
  width : ∀ t : Set.Icc t₀ t₁,
    icI (P.flow.metric t.1) P.family
  deformation : ∀ {a b : ℝ} (Q : bLt M a b),
    Nonempty (jrK M Q
      (k17 ag7 aoN Q))
  d3k : bR3.{u}
  lkr : ∀ t : Set.Icc t₀ t₁, ∃ ζ : ℝ, 0 < ζ ∧
    ∀ source : ContinuousMap abk
        (yW (M := M)),
      (∀ c, a9Q (source c)) →
      (∀ c, ayZ (P.flow.metric t.1) (source c) < ζ) →
        source.Homotopic (dxp C.basepoint)
structure oMi {t₀ t₁ : ℝ}
    (ag7 : aVC.{u})
    {aoN : aLi.{u}}
    (ari : a1z ag7 aoN)
    (P : bLt M t₀ t₁)
    (C : eOA P)
    (H : ljY ag7 ari P C) where
  gwX : ∀ t : Set.Icc t₀ t₁, 0 ≤ bhh P t
  oMe : ∀ t : Set.Icc t₀ t₁,
    t.1 < t₁ → ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ s : Set.Icc t₀ t₁, t.1 < s.1 → s.1 < t.1 + delta →
        (bhh P s - bhh P t) / (s.1 - t.1) ≤
          -2 * Real.pi -
            aSJ P.flow t.1 / 2 * bhh P t +
              epsilon
  jzK : ∀ t : Set.Icc t₀ t₁,
    ContinuousAt (fun s : Set.Icc t₀ t₁ => bhh P s) t
set_option linter.style.haveILetI false
theorem ljX
    (ag7 : aVC.{u})
    (aPI : bR3.{u})
    {aoN : aLi.{u}}
    (ari : a1z ag7 aoN)
    {t₀ t₁ : ℝ} (P : bLt M t₀ t₁)
    (C : eOA P) : ljY ag7 ari P C := by
  letI : T2Space M := P.hausdorff
  letI : SecondCountableTopology M := P.eK6
  have lkr : ∀ t : Set.Icc t₀ t₁, ∃ ζ : ℝ, 0 < ζ ∧
      ∀ source : ContinuousMap abk
          (yW (M := M)),
        (∀ c, a9Q (source c)) →
        (∀ c, ayZ (P.flow.metric t.1) (source c) < ζ) →
          source.Homotopic (dxp C.basepoint) := by
    intro t
    exact aPI.d3k.jgs
      (P.flow.metric t.1) P.compact C.connected C.basepoint
      C.ff4
  refine
    { width := fun t => ag7.ff5 (P.flow.metric t.1) P.compact
        P.family P.cQd
      deformation := fun Q => ari M Q
      d3k := aPI
      lkr := lkr }
def daU
    (ag7 : aVC.{u})
    (aPI : bR3.{u})
    {aoN : aLi.{u}}
    (ari : a1z ag7 aoN) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M]
    {t₀ t₁ : ℝ} (P : bLt M t₀ t₁)
    (C : eOA P),
    Nonempty (oMi ag7 ari P C
      (ljX ag7 aPI ari P C))
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
variable {n : ℕ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
  {T : ayA K} {C : Type v} [TopologicalSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) C] [IsManifold (𝓡 n) ∞ C]
  {e : aFv F T C}
theorem u39
    (D : arj F S) (G : aX3 e)
    (c : a82 G.metric)
    (u4a : ContMDiff (gI n)
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p : T.Point × C => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n))
        (E := (TangentSpace (𝓡 n) : C → Type _)) p.2 (aRh G p.1 p.2)))
    (oNB : ∀ (t : T.Point) (x : C) (u v : TangentSpace (𝓡 n) x),
      HasDerivWithinAt (fun s => (G.metric s).inner x u v)
        (byf F (e.tol9 (t, x))
          (G.abS t x u) (G.abS t x v) -
            esM (G.metric t.val) (c t.val)
              (aRh G t) x u v) K.domain t.val)
    (fNl : ∀ (V : as6 F) (O : Set F.Point),
      IsOpen O → aBV F V O →
      ∀ (t : T.Point) (x : C), e.tol9 (t, x) ∈ O →
      ∀ u : TangentSpace (𝓡 n) x,
        aUw D V (e.tol9 (t, x))
          (G.abS t x u) =
        G.abS t x ((c t.val).connection (aQw G V t) x u))
    (ic0 : ∀ (V : as6 F) (O : Set F.Point),
      IsOpen O → aBV F V O →
      ∀ (t : T.Point) (x : C), e.tol9 (t, x) ∈ O →
      ∀ (a : ℝ) (u : TangentSpace (𝓡 n) x),
        aYW D V (e.tol9 (t, x))
          (mfderiv (gI n) (gI n) e.tol9 (t, x)
            (a • T.apD t, u)) =
        G.abS t x
          (a • eOM G V t x +
            (c t.val).connection (aQw G V t) x u -
              a • (c t.val).connection (aRh G t) x
                (aQw G V t x))) : c0J D G c := by
  have hs := lkx (S := S) e G
  have hc := jAv D e G c
  exact
    { cH7 := hs.cH7
      gxh := hs.gxh
      dnl := hs.dnl
      lky := u4a
      lkz := oNC e G
      clW := jAw e G
      oNy := oNB
      dNA := hc.dNA
      b86 := hc.b86
      scalar_eq := hc.scalar_eq
      bEU := hc.bEU
      ic1 := fNl
      fNm := ic0
      equation_iff := oNx D G c
        oNB hc.b86 }
theorem u4b
    (D : arj F S) (G : aX3 e)
    (c : a82 G.metric) : c0J D G c := by
  have lkA := jAx D e G c
  exact u39 D G c lkA.lky
    (u4c D G c) lkA.ic1
    lkA.fNm
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Generalized.asS
section Rescaling
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] {J : mO}
theorem u5q
    (jo : kD.{u})
    (F : bY n M J.domain) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (R : bIN F Q hQ a)
    (s : ℝ) (hs : s ∈ (alD Q hQ a J).domain)
    (c : M) (v : TangentSpace (𝓡 n) c) :
    mvfderiv (𝓡 n) (F.connection (am6 Q a s)).aF c v =
      Q * mvfderiv (𝓡 n) (R.flow.connection s).aF c v := by
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let : RegularSpace M :=
    .of_hasBasis compact_basis_nhds fun _ _ h => h.2.isClosed
  let : T3Space M := ⟨⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hfun : (F.connection (am6 Q a s)).aF =
      fun z => Q * (R.flow.connection s).aF z := by
    funext z
    have jg := (R.ctA s).scalar_eq
      (F.connection (am6 Q a s)) (R.flow.connection s) z
    change (R.flow.connection s).aF z = _ at jg
    exact ((eq_div_iff hQ.ne').mp jg).symm.trans (mul_comm _ _)
  have sO : ContMDiff (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun z : M => (s, z)) := contMDiff_const.prodMk contMDiff_id
  have hreg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (R.flow.connection s).aF :=
    ContMDiffOn.comp_contMDiff (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ).prod (𝓡 n))
      (I'' := 𝓘(ℝ, ℝ)) (f := fun z : M => (s, z))
      (g := fun p : ℝ × M => (R.flow.connection p.1).aF p.2)
      (jo.azp n M _ R.flow) sO (fun z => ⟨hs, Set.mem_univ z⟩)
  rw [hfun, mvfderiv_fun_mul mdifferentiableAt_const (hreg.mdifferentiable (by simp) c)]
  simp [mvfderiv_const]
end Rescaling
section Cylinder
variable {n : ℕ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T r : ℝ} {x : (G.slices T).Point} {K : mO}
  {C : Type u} [TopologicalSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) C] [IsManifold (𝓡 n) ∞ C]
  [T2Space C] [SecondCountableTopology C]
theorem u5r
    (j5 : aaM.{u} n)
    (B : byh G T x r K C)
    (F : bY n C K.domain)
    (hscalar : ∀ (t : (G.oZ.interval K).Point) (c : C),
      (F.connection t.val).aF c =
        afA G.wC (B.embedding.tol9 (t, c)))
    (t : (G.oZ.interval K).Point) (c : C)
    (v : TangentSpace (𝓡 n) c) :
    mvfderiv (𝓡 n) (F.connection t.val).aF c v =
      aKR G (B.embedding.tol9 (t, c))
        (B.metric.abS t c v).val := by
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  let f : C → G.Point := fun z => B.embedding.tol9 (t, z)
  have hf : ContMDiff (𝓡 n) (gI n) ∞ f :=
    B.embedding.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hfun : (F.connection t.val).aF =
      afA G.wC ∘ f := funext (hscalar t)
  rw [hfun]
  simpa only [aKR, B.metric.abS_eq] using
    mvfderiv_comp_apply c (H.bdO.mdifferentiable (by simp) (f c))
      (hf.mdifferentiable (by simp) c) v
end Cylinder
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContMDiff ContDiff Bundle Topology intervalIntegral BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {I : mO}
structure bFL
    (G : wN n X time I)
    (T τ : ℝ) (x : G.Point) (E : acB G T x)
    (H : alT G T τ x E) where
  density : (G.slices (T - τ)).Point → ℝ
  gxo : ∀ q ∈ H.ahe '' H.carrier, density q =
    Real.rpow τ (-(n : ℝ) / 2) *
      Real.exp (-aQx G T 0 τ x q.val)
  oOa :
    Measurable (fun q : H.ahe '' H.carrier => density q.1)
  lxT : ∀ q ∈ H.ahe '' H.carrier, 0 ≤ density q
  bvL : cmE G T τ x E H
  fgm : G.Horizontal x → ℝ
  oOq : ∀ Z, fgm Z =
    Real.rpow (2 : ℝ) (n : ℝ) *
      Real.exp (-G.e9.q8.inner x Z Z)
  oOd : ∀ Z, Z ∈ H.carrier →
    density (H.ahe Z) * bvL.jacobian Z ≤ fgm Z
  fgn : MeasureTheory.IntegrableOn density
    (H.ahe '' H.carrier)
    (m7 (G.slices (T - τ)).abN)
  oOc :
    MeasureTheory.IntegrableOn
      (fun Z => density (H.ahe Z) * bvL.jacobian Z)
      H.carrier bvL.btp
  vKt :
    (∫ Z in H.carrier,
      density (H.ahe Z) * bvL.jacobian Z
        ∂bvL.btp) =
      (∫ q in H.ahe '' H.carrier, density q
        ∂m7 (G.slices (T - τ)).abN)
  vKu : ∀ W : Set (G.Horizontal x), W ⊆ H.carrier →
    ∀ Z, Z ∈ W →
      ∃ p : zH G T 0 τ x (H.av4 Z),
        ajV p ∧
        ∀ σ, σ ∈ Set.Ioc 0 τ →
          ∃ Hσ : alT G T σ x E,
            Z ∈ Hσ.carrier ∧ p.curve σ = Hσ.av4 Z
  lxU : ∀ W : Set (G.Horizontal x), W ⊆ H.carrier →
    W.Nonempty → IsOpen W → MeasurableSet W →
    (∀ Z, Z ∈ W → ∃ p : zH G T 0 τ x (H.av4 Z),
      ajV p) →
    ∀ σ, 0 < σ → σ ≤ τ →
      ∃ Hσ : alT G T σ x E,
        W ⊆ Hσ.carrier ∧
        (∫ q in H.ahe '' W,
          density q ∂m7 (G.slices (T - τ)).abN) ≤
        (∫ q in Hσ.ahe '' W,
          Real.rpow σ (-(n : ℝ) / 2) *
            Real.exp (-aQx G T 0 σ x q.val)
            ∂m7 (G.slices (T - σ)).abN)
noncomputable def bvK
    {G : wN n X time I}
    {T τ : ℝ} {x : G.Point} {E : acB G T x}
    {H : alT G T τ x E}
    (A : bFL G T τ x E H)
    (W : Set (G.Horizontal x)) : ℝ :=
  ∫ q in H.ahe '' W, A.density q
    ∂m7 (G.slices (T - τ)).abN
structure esO
    (G : wN n X time I) where
  lxV :
    ∀ (T : ℝ) (x : G.Point) (E : acB G T x)
      (B : ℕ → Set (G.Horizontal x)) (δ : ℝ),
      0 < δ → Set.Icc (T - δ) T ⊆ I.domain →
      (∀ k, IsCompact (B k)) →
      (∀ k, B k ⊆ B (k + 1)) →
      (∀ Z, ∃ k, Z ∈ B k) →
      (K : ℕ → Set G.Point) →
      (∀ k, IsCompact (K k) ∧
        (∃ O : Set G.Point, IsOpen O ∧ x ∈ O ∧ O ⊆ K k) ∧
        (∃ R : ℝ, 0 ≤ R ∧ ∀ Z, Z ∈ B k →
          G.e9.q8.inner x Z Z ≤ R)) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ p : G.Point,
        G.e9.rW p ∈ Set.Icc (T - δ) T →
          bfH G.wC p ≤ C) →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ δ ∧
        ∃ H : ∀ (τ : ℝ) (_hτ : 0 < τ) (_hτ₀ : τ < τ₀),
          alT G T τ x E,
          ∃ A : ∀ (τ : ℝ) (_hτ : 0 < τ) (_hτ₀ : τ < τ₀),
            bFL G T τ x E (H τ _hτ _hτ₀),
            (∀ (τ : ℝ) (_hτ : 0 < τ) (_hτ₀ : τ < τ₀),
              bvK (A τ _hτ _hτ₀)
                (H τ _hτ _hτ₀).carrier =
                eQu G T x τ (H τ _hτ _hτ₀)) ∧
            (∀ k, ∃ η : ℝ, 0 < η ∧ η ≤ τ₀ ∧
              ∀ (τ : ℝ) (_hτ : 0 < τ) (_hτ₀ : τ < τ₀),
                τ < η → B k ⊆ (H τ _hτ _hτ₀).carrier ∧
                  ∀ Z, Z ∈ B k → ∀ s ∈ Set.Icc 0 τ,
                    E.gamma Z (Real.sqrt s) ∈ K k) ∧
            Filter.Tendsto
              (fun τ : ℝ =>
                if hτ : 0 < τ then
                  if hτ₀ : τ < τ₀ then
                    bvK (A τ hτ hτ₀)
                      (H τ hτ hτ₀).carrier
                  else 0
                else 0)
              (𝓝[>] (0 : ℝ)) (𝓝 (bFY n))
  jAJ :
    ∀ (T τ : ℝ) (x : G.Point) (E : acB G T x)
      (H : alT G T τ x E)
      (A : bFL G T τ x E H),
      Set.InjOn H.ahe H.carrier ∧
      ∀ (W₁ W₂ : Set (G.Horizontal x)),
        W₁ ⊆ H.carrier → W₂ ⊆ H.carrier →
        MeasurableSet W₁ → MeasurableSet W₂ → Disjoint W₁ W₂ →
          MeasurableSet (H.ahe '' W₁) ∧
          MeasurableSet (H.ahe '' W₂) ∧
          MeasurableSet (H.ahe '' (W₁ ∪ W₂)) ∧
          Disjoint (H.ahe '' W₁)
            (H.ahe '' W₂) ∧
          bvK A (W₁ ∪ W₂) =
            bvK A W₁ +
              bvK A W₂
  oOP :
    ∀ (T iE : ℝ) (x : G.Point) (E : acB G T x)
      (τ₀ : ℝ),
      0 < τ₀ → τ₀ ≤ iE →
      ∀ (H₀ : alT G T τ₀ x E)
        (A₀ : bFL G T τ₀ x E H₀)
        (W : Set (G.Horizontal x)),
        IsOpen W → W.Nonempty → MeasurableSet W → W ⊆ H₀.carrier →
        ∀ l₀ V : ℝ, 0 ≤ l₀ → 0 < V →
          (∀ Z, Z ∈ W →
            aQx G T 0 τ₀ x (H₀.av4 Z) ≤ l₀) →
          ENNReal.ofReal V ≤
            m7 (G.slices (T - τ₀)).abN
              (H₀.ahe '' W) →
          Real.rpow τ₀ (-(n : ℝ) / 2) * Real.exp (-l₀) * V ≤
              bvK A₀ W ∧
          ∀ τ, 0 < τ → τ ≤ τ₀ →
            ∃ Hτ : alT G T τ x E,
              W ⊆ Hτ.carrier ∧
              ∃ Aτ : bFL G T τ x E Hτ,
                Real.rpow τ₀ (-(n : ℝ) / 2) * Real.exp (-l₀) * V ≤
                  bvK Aτ W
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology intervalIntegral
open Set Filter
universe u
namespace PoincareMT.asF
noncomputable section
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {I : mO} (F : bY n M I.domain)
  (P : asF F.metric I)
  {T τ₁ τ₂ : ℝ} (q : adA F T τ₁ τ₂)
def aSI (s : ℝ) : P.product.e9.Point :=
  P.product.amx.tol9
    ((P.product.oZ.interval I).aD4 (T - s), q.curve s)
@[simp] theorem oXw (s : ℝ) :
    P.aaF (P.aSI F q s) = q.curve s :=
  P.ihU _ _
theorem ltB {s : ℝ} (hs : s ∈ Icc τ₁ τ₂) :
    P.product.e9.rW (P.aSI F q s) = T - s := by
  rw [aSI, P.product.amx.asE]
  exact (P.product.oZ.interval I).cgb (q.agF s hs)
theorem vwl : ContinuousOn (P.aSI F q) (Icc τ₁ τ₂) := by
  apply P.product.amx.smooth.continuous.comp_continuousOn
  exact ((P.product.oZ.interval I).ihV.comp
    (continuous_const.sub continuous_id).continuousOn
    (fun s hs => q.agF s hs)).prodMk q.continuous
theorem ltC :
    ContMDiffOn 𝓘(ℝ) (gI n) 1 (P.aSI F q) (Ioo τ₁ τ₂) := by
  apply (P.product.amx.smooth.of_le (by simp)).comp_contMDiffOn
  exact (((P.product.oZ.interval I).dBt.of_le (by simp)).comp
    (contMDiff_const.sub contMDiff_id).contMDiffOn
    (fun s hs => q.agF s ⟨hs.1.le, hs.2.le⟩)).prodMk q.regular
def fh1 (s : ℝ) : P.product.e9.Horizontal (P.aSI F q s) :=
  P.product.e9.aou (P.aSI F q s)
    (mfderiv 𝓘(ℝ) (gI n) (P.aSI F q) s (1 : ℝ))
theorem oXx {s : ℝ} (hs : s ∈ Ioo τ₁ τ₂) :
    mfderiv 𝓘(ℝ) (gI n) (P.aSI F q) s (1 : ℝ) =
      -P.product.e9.ajt (P.aSI F q s) +
        (P.fh1 F q s).val := by
  have hd := ((P.ltC F q).mdifferentiableOn (by simp) s hs).mdifferentiableAt
    (isOpen_Ioo.mem_nhds hs)
  have ht : HasDerivAt
      (P.product.e9.rW ∘ P.aSI F q) (-1) s := by
    have ha : HasDerivAt (fun r : ℝ => T - r) (-1) s := by
      exact HasDerivAt.const_sub T (hasDerivAt_id s)
    apply ha.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact P.ltB F q ⟨hr.1.le, hr.2.le⟩
  have hts : ContMDiff (gI n) 𝓘(ℝ) ∞
      P.product.e9.rW := P.product.e9.bdJ
  have hc := mfderiv_comp s
    (hts.mdifferentiable (by simp) (P.aSI F q s)) hd
  have hc1 := congrArg (fun L => L (1 : ℝ)) hc
  have lB : mfderiv 𝓘(ℝ) 𝓘(ℝ)
      (P.product.e9.rW ∘ P.aSI F q) s (1 : ℝ) = -1 := by
    rw [mfderiv_eq_fderiv]
    exact ht.deriv
  have htime : mfderiv (gI n) 𝓘(ℝ)
      P.product.e9.rW (P.aSI F q s)
      (mfderiv 𝓘(ℝ) (gI n) (P.aSI F q) s (1 : ℝ)) = -1 :=
    hc1.symm.trans lB
  have hsplit := P.product.e9.eON (P.aSI F q s)
    (mfderiv 𝓘(ℝ) (gI n) (P.aSI F q) s (1 : ℝ))
  change mfderiv 𝓘(ℝ) (gI n) (P.aSI F q) s (1 : ℝ) =
    (mfderiv (gI n) 𝓘(ℝ) P.product.e9.rW
      (P.aSI F q s)
      (mfderiv 𝓘(ℝ) (gI n) (P.aSI F q) s (1 : ℝ))) •
      P.product.e9.ajt (P.aSI F q s) +
      (P.fh1 F q s).val at hsplit
  erw [htime] at hsplit
  exact hsplit.trans (congrArg
    (fun v : TangentSpace (gI n) (P.aSI F q s) =>
      v + (P.fh1 F q s).val)
    (neg_one_smul ℝ (P.product.e9.ajt (P.aSI F q s))))
theorem vwm {s : ℝ} (hs : s ∈ Ioo τ₁ τ₂) :
    mfderiv (gI n) (𝓡 n) P.aaF (P.aSI F q s)
      (P.fh1 F q s).val = jV q.curve s := by
  have hd := ((P.ltC F q).mdifferentiableOn (by simp) s hs).mdifferentiableAt
    (isOpen_Ioo.mem_nhds hs)
  have hc := mfderiv_comp s
    (P.ihW.mdifferentiable (by simp) (P.aSI F q s)) hd
  have heq : P.aaF ∘ P.aSI F q = q.curve := by
    funext r
    exact P.oXw F q r
  rw [heq] at hc
  have hc1 := congrArg (fun L => L (1 : ℝ)) hc
  change jV q.curve s =
    mfderiv (gI n) (𝓡 n) P.aaF (P.aSI F q s)
      (mfderiv 𝓘(ℝ) (gI n) (P.aSI F q) s (1 : ℝ)) at hc1
  erw [P.oXx F q hs,
    map_add, map_neg, P.oXy, neg_zero, zero_add] at hc1
  exact hc1.symm
theorem vwn
    (h : a0G P.aIM)
    {s : ℝ} (hs : s ∈ Ioo τ₁ τ₂) :
    aD5 (P.toacL h) (P.aSI F q) (P.fh1 F q) s =
      aBX F T q.curve s := by
  have ht := P.ltB F q ⟨hs.1.le, hs.2.le⟩
  unfold aD5 aBX
  change Real.sqrt s *
      (afA P.aIM (P.aSI F q s) +
        P.product.e9.q8.inner (P.aSI F q s)
          (P.fh1 F q s) (P.fh1 F q s)) = _
  rw [P.jED F.connection, ← P.oXz,
    P.vwm F q hs, ht, P.oXw]
def vwo (h : a0G P.aIM) :
    zH (P.toacL h) T τ₁ τ₂
      (P.product.amx.tol9
        (⟨T - τ₁, q.agF τ₁ ⟨le_rfl, q.ordered.le⟩⟩, q.curve τ₁))
      (P.product.amx.tol9
        (⟨T - τ₂, q.agF τ₂ ⟨q.ordered.le, le_rfl⟩⟩, q.curve τ₂)) where
  akW := q.nonnegative
  ad4 := q.ordered
  a0H := P.product.amx.asE _
  bhl := P.product.amx.asE _
  curve := P.aSI F q
  aTy := by
    unfold aSI
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      exact (P.product.oZ.interval I).cgb
        (q.agF τ₁ ⟨le_rfl, q.ordered.le⟩)
    · rfl
  aQy := by
    unfold aSI
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      exact (P.product.oZ.interval I).cgb
        (q.agF τ₂ ⟨q.ordered.le, le_rfl⟩)
    · rfl
  ay6 := fun _ hs => P.ltB F q hs
  bqM := P.vwl F q
  a2Y := P.ltC F q
  zP := P.fh1 F q
  a5B := fun _ hs => P.oXx F q hs
  a7U := q.a1G.congr_uIoo (by
    intro s hs
    exact (P.vwn F q h
      (by simpa only [Set.uIoo_of_le q.ordered.le] using hs)).symm)
end
end PoincareMT.asF
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {J : Set ℝ}
lemma wAe
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M) (a b : TangentSpace (𝓡 n) x) :
    let D := F.connection t
    let e := (F.metric t).orthonormalBasis x
    let P : ℝ → r6 n M 3 := fun s y z =>
      akR (F.connection s) y (z 0) (z 1) (z 2)
    F.aIL (fun s => (F.metric s).ak7
        ((F.connection s).j7 (P s))) t x ![a, b] =
      2 * (∑ k, ∑ i, ∑ j, D.jW x a (e i) b (e j) *
        D.j7 (P t) x ![e k, e k, e i, e j]) +
      2 * (∑ i, ∑ j, D.e4 x (e i) (e j) *
        D.j7 (P t) x ![e i, e j, a, b]) +
      (∑ i, ∑ j, akR D x (e i) (e j) a * akR D x (e i) (e j) b) -
      2 * (∑ i, ∑ j, akR D x a (e i) (e j) * akR D x b (e j) (e i)) +
      2 * (∑ k, ∑ i, ∑ j, D.j7 D.wX x ![e k, a, e i, b, e j] *
        D.j7 D.v9 x ![e k, e i, e j]) -
      2 * (∑ k, ∑ i, ∑ j, D.e4 x (e i) (e j) * D.j7
        (D.j7 D.wX) x ![e k, e i, e k, a, b, e j]) := by
  let D := F.connection t
  let e := (F.metric t).orthonormalBasis x
  let P : r6 n M 3 := fun y z => akR D y (z 0) (z 1) (z 2)
  have hD := hC.acO n M (F.metric t) D
  have h := wAf hC F ht x a b
  dsimp only at h ⊢
  have hder (k) := wz6 D hD x (e k) (e k) a b
  have htrace : (F.metric t).ak7 (D.j7 (fkT D)) x ![a, b] =
      ∑ k, D.j7 (fkT D) x ![e k, e k, a, b] := rfl
  rw [htrace] at h
  simp_rw [hder] at h
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  have ha := pmn D hD x a
    (fun p q r => D.j7 P x ![p, q, r, b])
  have hb := pmn D hD x b
    (fun p q r => D.j7 P x ![p, q, a, r])
  have hdiva := pmo D hD x a (fun p q => akR D x p q b)
  have hdivb := pmo D hD x b (fun p q => akR D x p a q)
  have afR := wz2 D hD x a b
  have oR := wz3 D hD x a b
  dsimp only [D, e, P] at ha hb hdiva hdivb afR oR h
  linarith only [h, ha, hb, hdiva, hdivb, afR, oR]
lemma wAg
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M) (a b : TangentSpace (𝓡 n) x) :
    let D := F.connection t
    let e := (F.metric t).orthonormalBasis x
    let P : ℝ → r6 n M 3 := fun s y z =>
      akR (F.connection s) y (z 0) (z 1) (z 2)
    F.aIL (fun s => (F.metric s).ak7
        ((F.connection s).j7 (P s))) t x ![a, b] =
      2 * (∑ k, ∑ i, ∑ j, D.jW x a (e i) b (e j) *
        D.j7 (P t) x ![e k, e k, e i, e j]) +
      2 * (∑ i, ∑ j, D.e4 x (e i) (e j) *
        (D.j7 (P t) x ![e i, e j, a, b] +
          D.j7 (P t) x ![e i, e j, b, a])) +
      (∑ i, ∑ j, akR D x (e i) (e j) a * akR D x (e i) (e j) b) -
      2 * (∑ i, ∑ j, akR D x a (e i) (e j) * akR D x b (e j) (e i)) +
      2 * (∑ i, ∑ j, ∑ k, D.e4 x (e i) (e j) * D.e4 x (e i) (e k) *
        D.jW x a (e k) b (e j)) +
      2 * (∑ k, ∑ i, ∑ j, D.j7 D.wX x ![e k, a, e i, b, e j] *
        D.j7 D.v9 x ![e k, e i, e j]) -
      2 * (∑ i, ∑ j, D.e4 x (e i) (e j) *
        (D.aua x (e i) a (e j) b - D.aua x (e i) a b (e j) +
          D.aua x (e i) (e j) a b - D.aua x (e i) b a (e j))) := by
  have hD := hC.acO n M (F.metric t) (F.connection t)
  have h := wAe hC F ht x a b
  dsimp only at h ⊢
  rw [wz4 (F.connection t) hD] at h
  simp only [mul_add, Finset.sum_add_distrib]
  linarith only [h]
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Matrix Filter Bundle
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def bq7 (g : RiemannianMetric n M) :
    r6 n M 4 := fun x v =>
  (g.inner x (v 0) (v 2) * g.inner x (v 1) (v 3) -
    g.inner x (v 0) (v 3) * g.inner x (v 1) (v 2)) / 2
lemma bES (g : RiemannianMetric n M) :
    vX (fun x (v : Fin 2 → TangentSpace (𝓡 n) x) =>
      g.inner x (v 0) (v 1)) := by
  constructor
  · intro x
    refine ⟨{ toFun := fun v => g.inner x (v 0) (v 1)
              map_update_add' := ?_
              map_update_smul' := ?_ }, fun _ => rfl⟩
    · intro _ v i a b
      fin_cases i <;> simp [Function.update, map_add]
    · intro _ v i c a
      fin_cases i <;> simp [Function.update, map_smul]
  · intro U hU X hX x hx
    have h := ((g.contMDiff x).clm_bundle_apply
      ((hX 0 x hx).contMDiffAt (hU.mem_nhds hx))).clm_bundle_apply
      ((hX 1 x hx).contMDiffAt (hU.mem_nhds hx))
    exact (contMDiffAt_totalSpace.mp h).2.contMDiffWithinAt
lemma ipA {φ : M → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) :
    vX (fun x (v : Fin 2 → TangentSpace (𝓡 n) x) =>
      φ x * g.inner x (v 0) (v 1)) := by
  constructor
  · intro x
    obtain ⟨A, hA⟩ := (bES g).1 x
    exact ⟨φ x • A, fun v => by simp only [_root_.smul_apply, smul_eq_mul, ← hA]⟩
  · intro U hU X hX
    exact hφ.contMDiffOn.mul ((bES g).2 U hU X hX)
lemma gD9 (g : RiemannianMetric n M) :
    vX (bq7 g) := by
  have hG := bES g
  have hGG := bHX hG hG
  have h := ((hGG.perm (Equiv.swap 1 2)).sub
    (hGG.perm (Equiv.swap 1 3))).const_mul (1 / 2)
  convert h using 1
  funext x v
  simp only [tensorProduct, Function.comp_apply]
  change bq7 g x v =
    1 / 2 * (g.inner x (v 0) (v 2) * g.inner x (v 1) (v 3) -
      g.inner x (v 0) (v 3) * g.inner x (v 2) (v 1))
  dsimp only [bq7]
  rw [g.symm x (v 2) (v 1)]
  ring
private lemma pl8 (D : aO g) (x : M) :
    ∃ E : TangentSpace (𝓡 n) x → (y : M) → TangentSpace (𝓡 n) y,
      (∀ v, E v x = v) ∧
      (∀ v, ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (E v)) x) ∧
      (∀ v a, D.connection (E v) x a = 0) ∧
      (∀ v a, D.connection (D.aiR
        (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) a) (E v)) x a = 0) ∧
      (∀ᶠ y in 𝓝 x, ∀ v w, g.inner y (E v y) (E w y) = g.inner x v w) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨r, Y, hr, _, hY, oC, _, fO, kJ, P, hP⟩ :=
    D.hN8 x
  refine ⟨fun v => aO.aVB x (Y v),
    oC, ?_, fO, kJ, ?_⟩
  · intro v
    exact aO.dlC x
      (hY v).contDiffAt (mem_extChartAt_source x)
  · filter_upwards [(aO.fcm (n := n) x r).mem_nhds
      (aO.fco (n := n) x hr)] with y hy v w
    rw [← hP ⟨y, hy⟩ v, ← hP ⟨y, hy⟩ w]
    exact (P ⟨y, hy⟩).inner_map_map v w
lemma lJq (D : aO g) {φ : M → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (x : M)
    (v : Fin 2 → TangentSpace (𝓡 n) x) :
    D.agS (fun y (z : Fin 2 → TangentSpace (𝓡 n) y) =>
      φ y * g.inner y (z 0) (z 1)) x v =
        D.laplacian φ x * g.inner x (v 0) (v 1) := by
  obtain ⟨E, oC, hE, fO, kJ, hinner⟩ := pl8 D x
  have h := D.kVQ
    (ipA (g := g) hφ) (fun i => E (v i)) x
    (fun i => hE (v i)) (fun i => fO (v i)) (fun i => kJ (v i))
  simp only [oC] at h
  rw [h]
  have he : (fun y => φ y * g.inner y (E (v 0) y) (E (v 1) y)) =ᶠ[𝓝 x]
      (fun y => g.inner x (v 0) (v 1) * φ y) := by
    filter_upwards [hinner] with y hy
    rw [hy]
    exact mul_comm _ _
  rw [D.aUf he, D.beZ, mul_comm]
lemma pl9 (D : aO g) :
    D.j7 (bq7 g) = fun _ _ => 0 := by
  funext x v
  obtain ⟨E, oC, hE, fO, _, hinner⟩ := pl8 D x
  have h := pma D
    (gD9 g) (fun i => E (v i.succ)) x
    (fun i => hE (v i.succ)) (fun i => fO (v i.succ)) (v 0)
  have hv : Fin.cons (v 0) (fun i => v i.succ) = v := by ext i; fin_cases i <;> rfl
  simp only [oC, hv] at h
  rw [h]
  have he : (fun y => bq7 g y (fun i => E (v i.succ) y)) =ᶠ[𝓝 x]
      (fun _ => bq7 g x (fun i => v i.succ)) := by
    filter_upwards [hinner] with y hy
    simp only [bq7, hy]
  unfold mvfderiv
  rw [he.mfderiv_eq]
  simp
lemma wzc (D : aO g) :
    D.agS (bq7 g) = fun _ _ => 0 := by
  funext x v
  simp only [aO.agS,
    aO.aaC,
    pl9]
  simp [aO.j7, mvfderiv]
noncomputable def fkS {I : Type} [Fintype I]
    (D : aO g) (R : r6 n M 4)
    (P : r6 n M 3) (B : r6 n M 2)
    (x : M) (v : I → TangentSpace (𝓡 n) x) (U : I → I → ℝ) (W : I → ℝ)
    (A : I → I → TangentSpace (𝓡 n) x) : ℝ :=
  (∑ a, ∑ b, D.agS B x ![v a, v b] * W a * W b) +
    2 * (∑ a, ∑ b, ∑ c, D.agS P x ![v a, v b, v c] * U a b * W c) +
    (∑ a, ∑ b, ∑ c, ∑ d,
      D.agS R x ![v a, v b, v c, v d] * U a b * U c d) +
    4 * (∑ a, ∑ b, ∑ c, ∑ d,
      U a b * D.j7 R x ![A c d, v a, v b, v c, v d]) +
    4 * (∑ a, ∑ b, ∑ c,
      W c * D.j7 P x ![A a b, v a, v b, v c]) +
    2 * (∑ a, ∑ b, ∑ c, ∑ d,
      R x ![v a, v b, v c, v d] * g.inner x (A a b) (A c d))
lemma wzd {I : Type} [Fintype I]
    (D : aO g) {R : r6 n M 4}
    {P : r6 n M 3} {B : r6 n M 2}
    (hR : vX R) (hB : vX B)
    {φ : M → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (ψ : ℝ)
    (x : M) (v : I → TangentSpace (𝓡 n) x) (U : I → I → ℝ) (W : I → ℝ)
    (A : I → I → TangentSpace (𝓡 n) x) :
    fkS D (fun y z => R y z + ψ * bq7 g y z) P
        (fun y z => B y z + φ y * g.inner y (z 0) (z 1)) x v U W A =
      fkS D R P B x v U W A +
        D.laplacian φ x * (∑ a, ∑ b, g.inner x (v a) (v b) * W a * W b) +
        2 * ψ * (∑ a, ∑ b, ∑ c, ∑ d,
          bq7 g x ![v a, v b, v c, v d] *
            g.inner x (A a b) (A c d)) := by
  have hI := gD9 g
  have hφg := ipA (g := g) hφ
  have hψI := hI.const_mul ψ
  have hDR := D.a3P hR
  have hDB := D.a3P hB
  have hDI := D.a3P hI
  have wze := D.a3P hφg
  have wzf := D.a3P hψI
  unfold fkS
  simp only [D.hOk hB hφg hDB wze,
    D.hOk hR hψI hDR wzf,
    D.joF hI hDI,
    lJq D hφ, wzc,
    D.crw hR hψI,
    D.d41 hI,
    pl9,
    mul_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring
theorem wzg [T2Space M]
    {I : Type} [Fintype I] (D : aO g)
    {R : r6 n M 4} {P : r6 n M 3}
    {B : r6 n M 2}
    (hR : vX R) (hP : vX P)
    (hB : vX B)
    {φ : M → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (ψ : ℝ)
    (x : M) (v : I → TangentSpace (𝓡 n) x)
    (hpos : ∀ᶠ y in 𝓝 x, ∀ e : I → TangentSpace (𝓡 n) y,
      (Matrix.fromBlocks (fun ab cd : I × I =>
        R y ![e ab.1, e ab.2, e cd.1, e cd.2] +
          ψ * bq7 g y ![e ab.1, e ab.2, e cd.1, e cd.2])
        (fun ab c => P y ![e ab.1, e ab.2, e c])
        (fun a bc => P y ![e bc.1, e bc.2, e a])
        (fun a b => B y ![e a, e b] + φ y * g.inner y (e a) (e b))).PosSemidef)
    (U : I → I → ℝ) (W : I → ℝ)
    (aag : (∑ a, ∑ b, (B x ![v a, v b] + φ x * g.inner x (v a) (v b)) * W a * W b) +
      2 * (∑ a, ∑ b, ∑ c, P x ![v a, v b, v c] * U a b * W c) +
      (∑ a, ∑ b, ∑ c, ∑ d,
        (R x ![v a, v b, v c, v d] +
          ψ * bq7 g x ![v a, v b, v c, v d]) * U a b * U c d) = 0)
    (A : I → I → TangentSpace (𝓡 n) x) :
    0 ≤ fkS D R P B x v U W A +
      D.laplacian φ x * (∑ a, ∑ b, g.inner x (v a) (v b) * W a * W b) +
      2 * ψ * (∑ a, ∑ b, ∑ c, ∑ d,
        bq7 g x ![v a, v b, v c, v d] *
          g.inner x (A a b) (A c d)) := by
  have h := wyX D
    (hR.add ((gD9 g).const_mul ψ)) hP
    (hB.add (ipA (g := g) hφ)) x v hpos U W aag A
  change 0 ≤ fkS D _ P _ x v U W A at h
  rwa [wzd D hR hB hφ ψ] at h
lemma eS7 (g : RiemannianMetric n M) (x : M)
    (a b : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))) :
    g.inner x (g.orthonormalBasis x a) (g.orthonormalBasis x b) =
      if a = b then 1 else 0 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact (g.orthonormalBasis x).inner_eq_ite a b
lemma fTZ (g : RiemannianMetric n M) (x : M)
    (a b c d : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))) :
    bq7 g x ![g.orthonormalBasis x a, g.orthonormalBasis x b,
      g.orthonormalBasis x c, g.orthonormalBasis x d] = aNX a b c d := by
  simp only [bq7, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, eS7, aNX]
  split_ifs <;> simp_all
private lemma pmc (g : RiemannianMetric n M) (x : M)
    (W : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ) :
    (∑ a, ∑ b, g.inner x (g.orthonormalBasis x a) (g.orthonormalBasis x b) * W a * W b) =
      ∑ a, W a ^ 2 := by
  simp only [eS7, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, pow_two]
private lemma pmd (g : RiemannianMetric n M) (x : M)
    (v w : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ) :
    g.inner x (∑ e, v e • g.orthonormalBasis x e)
      (∑ e, w e • g.orthonormalBasis x e) = ∑ e, v e * w e := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change inner ℝ (∑ e, v e • g.orthonormalBasis x e)
    (∑ e, w e • g.orthonormalBasis x e) = _
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    (g.orthonormalBasis x).inner_eq_ite, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply Finset.sum_congr rfl
  intro e _
  ring
private lemma pme {I : Type} [Fintype I] (f : I → I → I → I → ℝ) :
    (∑ a, ∑ c, ∑ d, ∑ e, f a c d e) = ∑ e, ∑ a, ∑ c, ∑ d, f a c d e := by
  calc
    _ = ∑ a, ∑ e, ∑ c, ∑ d, f a c d e := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm_cycle
    _ = _ := Finset.sum_comm
private lemma lJr {I : Type} [Fintype I] (f : I → I → I → I → I → ℝ) :
    (∑ a, ∑ c, ∑ d, ∑ f', ∑ e, f a c d f' e) =
      ∑ e, ∑ a, ∑ c, ∑ d, ∑ f', f a c d f' e := by
  calc
    _ = ∑ a, ∑ e, ∑ c, ∑ d, ∑ f', f a c d f' e := by
      apply Finset.sum_congr rfl
      intro a _
      exact pme (f a)
    _ = _ := Finset.sum_comm
lemma wzh (g : RiemannianMetric n M) (x : M)
    (V : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (hV : ∀ e a b, V e a b = -V e b a) :
    (∑ a, ∑ b, ∑ c, ∑ d,
      bq7 g x ![g.orthonormalBasis x a, g.orthonormalBasis x b,
        g.orthonormalBasis x c, g.orthonormalBasis x d] *
      g.inner x (∑ e, V e a b • g.orthonormalBasis x e)
        (∑ e, V e c d • g.orthonormalBasis x e)) = ∑ e, ∑ a, ∑ b, (V e a b) ^ 2 := by
  simp only [fTZ, pmd, Finset.mul_sum]
  rw [lJr]
  apply Finset.sum_congr rfl
  intro e _
  simpa only [mul_assoc] using ipw (V e) (hV e)
theorem wzi [T2Space M]
    (D : aO g)
    {R : r6 n M 4} {P : r6 n M 3}
    {B : r6 n M 2}
    (hR : vX R) (hP : vX P)
    (hB : vX B)
    {φ : M → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (ψ : ℝ) (x : M)
    (hpos : ∀ᶠ y in 𝓝 x, let b := g.orthonormalBasis y
      (Matrix.fromBlocks
        (fun ac de : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) y)) ×
            Fin (Module.finrank ℝ (TangentSpace (𝓡 n) y)) =>
          R y ![b ac.1, b ac.2, b de.1, b de.2] + ψ * aNX ac.1 ac.2 de.1 de.2)
        (fun ac d => P y ![b ac.1, b ac.2, b d])
        (fun c de => P y ![b de.1, b de.2, b c])
        (fun a c => B y ![b a, b c] + φ y * (if a = c then 1 else 0))).PosSemidef)
    (U : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (hU : ∀ a b, U a b = -U b a)
    (aag : let b := g.orthonormalBasis x
      (∑ a, ∑ b', B x ![b a, b b'] * W a * W b') +
      2 * (∑ a, ∑ b', ∑ c, P x ![b a, b b', b c] * U a b' * W c) +
      (∑ a, ∑ b', ∑ c, ∑ d, R x ![b a, b b', b c, b d] * U a b' * U c d) +
      φ x * (∑ a, W a ^ 2) + ψ * (∑ a, ∑ b', (U a b') ^ 2) = 0)
    (V : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (hV : ∀ e a b, V e a b = -V e b a) :
    0 ≤ fkS D R P B x (g.orthonormalBasis x) U W
      (fun a b => ∑ e, V e a b • g.orthonormalBasis x e) +
      D.laplacian φ x * (∑ a, W a ^ 2) + 2 * ψ * (∑ e, ∑ a, ∑ b, (V e a b) ^ 2) := by
  let R' : r6 n M 4 := fun y z => R y z + ψ * bq7 g y z
  let B' : r6 n M 2 := fun y z => B y z + φ y * g.inner y (z 0) (z 1)
  have hR' : vX R' := hR.add ((gD9 g).const_mul ψ)
  have hB' : vX B' := hB.add (ipA (g := g) hφ)
  have hp : ∀ᶠ y in 𝓝 x, ∀ e : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      TangentSpace (𝓡 n) y,
      (Matrix.fromBlocks (fun ab cd : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) ×
          Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) =>
          R' y ![e ab.1, e ab.2, e cd.1, e cd.2])
        (fun ab c => P y ![e ab.1, e ab.2, e c])
        (fun a bc => P y ![e bc.1, e bc.2, e a])
        (fun a b => B' y ![e a, e b])).PosSemidef := by
    filter_upwards [hpos] with y hy e
    apply lJk g hR' hP hB' y _ e
    simpa only [R', B', fTZ,
      Matrix.cons_val_zero, Matrix.cons_val_one, eS7] using hy
  let b := g.orthonormalBasis x
  have hn : (∑ a, ∑ c, B' x ![b a, b c] * W a * W c) +
      2 * (∑ a, ∑ c, ∑ d, P x ![b a, b c, b d] * U a c * W d) +
      (∑ a, ∑ c, ∑ d, ∑ e, R' x ![b a, b c, b d, b e] * U a c * U d e) = 0 := by
    dsimp only [R', B', b, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [fTZ, add_mul, Finset.sum_add_distrib]
    have hg := pmc g x W
    have hi := ipw U hU
    have hg' : (∑ a, ∑ c, φ x * g.inner x (b a) (b c) * W a * W c) =
        φ x * (∑ a, W a ^ 2) := by
      rw [← hg]
      simp only [b, Finset.mul_sum, mul_assoc]
    have hi' : (∑ a, ∑ c, ∑ d, ∑ e, ψ * aNX a c d e * U a c * U d e) =
        ψ * (∑ a, ∑ c, (U a c) ^ 2) := by
      rw [← hi]
      simp only [Finset.mul_sum, mul_assoc]
    rw [hg', hi']
    dsimp only at aag
    linarith only [aag]
  have h := wzg D hR hP hB hφ ψ x b hp U W hn
    (fun a b => ∑ e, V e a b • g.orthonormalBasis x e)
  simpa only [b, pmc, wzh g x V hV] using h
noncomputable def ipx (D : aO g) (τ : ℝ) (x : M)
    (U : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (V : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ) : ℝ :=
  let b := g.orthonormalBasis x
  (∑ a, ∑ c, D.agS (fun y z =>
    aLs D τ y (z 0) (z 1)) x ![b a, b c] * W a * W c) +
    2 * (∑ a, ∑ c, ∑ d,
      D.agS (fun y z => akR D y
        (z 0) (z 1) (z 2)) x ![b a, b c, b d] * U a c * W d) +
    (∑ a, ∑ c, ∑ d, ∑ e,
      D.agS D.wX x ![b a, b c, b d, b e] * U a c * U d e) +
    4 * (∑ e, ∑ a, ∑ c, ∑ d,
      D.j7 (fun y z => akR D y (z 0) (z 1) (z 2))
        x ![b e, b a, b c, b d] * V e a c * W d) +
    4 * (∑ e, ∑ a, ∑ c, ∑ d, ∑ f,
      D.j7 D.wX x ![b e, b a, b c, b d, b f] *
        V e a c * U d f) +
    2 * (∑ e, ∑ a, ∑ c, ∑ d, ∑ f,
      D.jW x (b a) (b c) (b d) (b f) * V e a c * V e d f)
private lemma pmg
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T) (x : M)
    (w : Fin k → TangentSpace (𝓡 n) x)
    (c : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ) :
    D.j7 T x
      (Fin.cons (∑ e, c e • g.orthonormalBasis x e) w) =
      ∑ e, c e * D.j7 T x (Fin.cons (g.orthonormalBasis x e) w) := by
  classical
  obtain ⟨L, hL⟩ := (D.a3P hT).1 x
  rw [← Fin.update_cons_zero (x := (0 : TangentSpace (𝓡 n) x)), hL,
    L.map_update_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [L.map_update_smul]
  simp only [smul_eq_mul, Fin.update_cons_zero, ← hL]
lemma wzj
    (D : aO g) (hD : D.adt) (τ : ℝ) (x : M)
    (U : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (V : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ) :
    ipx D τ x U W V =
      fkS D D.wX
        (fun y z => akR D y (z 0) (z 1) (z 2))
        (fun y z => aLs D τ y (z 0) (z 1)) x (g.orthonormalBasis x) U W
        (fun a c => ∑ e, V e a c • g.orthonormalBasis x e) := by
  let b := g.orthonormalBasis x
  let P : r6 n M 3 := fun y z => akR D y (z 0) (z 1) (z 2)
  let A := fun a c => ∑ e, V e a c • b e
  have hP : vX P := dDD D hD
  have wzk (a c d) : D.j7 P x ![A a c, b a, b c, b d] =
      ∑ e, V e a c * D.j7 P x ![b e, b a, b c, b d] :=
    pmg D hP x ![b a, b c, b d] (fun e => V e a c)
  have jMT (a c d f) : D.j7 D.wX x
      ![A d f, b a, b c, b d, b f] =
      ∑ e, V e d f * D.j7 D.wX x
        ![b e, b d, b f, b a, b c] := by
    rw [D.em6 hD]
    exact pmg D hD.1 x ![b d, b f, b a, b c]
      (fun e => V e d f)
  have hinner (a c d f) : g.inner x (A a c) (A d f) = ∑ e, V e a c * V e d f :=
    pmd g x (fun e => V e a c) (fun e => V e d f)
  have wzl : (∑ a, ∑ c, ∑ d,
      W d * D.j7 P x ![A a c, b a, b c, b d]) =
      ∑ e, ∑ a, ∑ c, ∑ d,
        D.j7 P x ![b e, b a, b c, b d] * V e a c * W d := by
    simp only [wzk, Finset.mul_sum]
    rw [pme]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring
  have wzm : (∑ a, ∑ c, ∑ d, ∑ f,
      U a c * D.j7 D.wX x ![A d f, b a, b c, b d, b f]) =
      ∑ e, ∑ a, ∑ c, ∑ d, ∑ f,
        D.j7 D.wX x ![b e, b a, b c, b d, b f] *
          V e a c * U d f := by
    simp only [jMT, Finset.mul_sum]
    rw [lJr]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_comm_cycle]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_comm_cycle]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    ring
  have wzn : (∑ a, ∑ c, ∑ d, ∑ f,
      D.wX x ![b a, b c, b d, b f] * g.inner x (A a c) (A d f)) =
      ∑ e, ∑ a, ∑ c, ∑ d, ∑ f,
        D.jW x (b a) (b c) (b d) (b f) * V e a c * V e d f := by
    simp only [hinner, Finset.mul_sum]
    rw [lJr]
    simp only [mul_assoc, aO.wX, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  unfold ipx fkS
  rw [wzl, wzm, wzn]
  ring
theorem wyS [T2Space M]
    (D : aO g) (hD : D.adt) (τ : ℝ)
    {φ : M → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (ψ : ℝ) (x : M)
    (hpos : ∀ᶠ y in 𝓝 x, let b := g.orthonormalBasis y
      (Matrix.fromBlocks
        (fun ac de : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) y)) ×
            Fin (Module.finrank ℝ (TangentSpace (𝓡 n) y)) =>
          D.jW y (b ac.1) (b ac.2) (b de.1) (b de.2) +
            ψ * aNX ac.1 ac.2 de.1 de.2)
        (fun ac d => akR D y (b ac.1) (b ac.2) (b d))
        (fun c de => akR D y (b de.1) (b de.2) (b c))
        (fun a c => aLs D τ y (b a) (b c) + φ y * (if a = c then 1 else 0))).PosSemidef)
    (U : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (hU : ∀ a b, U a b = -U b a)
    (aag : let b := g.orthonormalBasis x
      (∑ a, ∑ c, aLs D τ x (b a) (b c) * W a * W c) +
      2 * (∑ a, ∑ c, ∑ d, akR D x (b a) (b c) (b d) * U a c * W d) +
      (∑ a, ∑ c, ∑ d, ∑ e, D.jW x (b a) (b c) (b d) (b e) * U a c * U d e) +
      φ x * (∑ a, W a ^ 2) + ψ * (∑ a, ∑ c, (U a c) ^ 2) = 0)
    (V : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (hV : ∀ e a b, V e a b = -V e b a) :
    0 ≤ ipx D τ x U W V +
      D.laplacian φ x * (∑ a, W a ^ 2) + 2 * ψ * (∑ e, ∑ a, ∑ b, (V e a b) ^ 2) := by
  rw [wzj D hD]
  exact wzi D hD.1
    (dDD D hD) (ioA D hD τ)
    hφ ψ x hpos U W hU aag V hV
end Poincare.bY.ad8
end
section
open scoped Manifold ContDiff Bundle Topology
open Filter Set
namespace PoincareMT.bY
theorem zpm
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {J : Set ℝ} (aeN : ℕ → bY n M J)
    (g : ℝ → RiemannianMetric n M)
    (hJ : IsOpen J) (hg : RiemannianMetric.ahF g J)
    (qO : ∀ (x : M) (r : ℕ) (a b : Fin n)
      (K : Set (ℝ × EuclideanSpace ℝ (Fin n))), IsCompact K →
      K ⊆ J ×ˢ (extChartAt (𝓡 n) x).target →
      TendstoUniformlyOn
        (fun k z => iteratedFDeriv ℝ r
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
            ((aeN k).metric p.1).c7 (extChartAt (𝓡 n) x).symm p.2
              (EuclideanSpace.basisFun (Fin n) ℝ a)
              (EuclideanSpace.basisFun (Fin n) ℝ b)) z)
        (fun z => iteratedFDeriv ℝ r
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
            (g p.1).c7 (extChartAt (𝓡 n) x).symm p.2
              (EuclideanSpace.basisFun (Fin n) ℝ a)
              (EuclideanSpace.basisFun (Fin n) ℝ b)) z) atTop K) :
    ∃ F : bY n M J, F.metric = g := by
  have hj (t : ℝ) (ht : t ∈ J) (x : M) :=
    RiemannianMetric.lWH
      (fun k => (aeN k).metric) g (fun k => (aeN k).smooth) hg hJ ht x
      (fun r _ a b => RiemannianMetric.lWI r
        (qO x r a b) ⟨ht, mem_extChartAt_target x⟩)
  exact zpj aeN g hJ hg
    (fun t ht x => (hj t ht x).1) (fun t ht x => (hj t ht x).2)
end PoincareMT.bY
end
section
set_option maxHeartbeats 3600000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
theorem o3F
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x : M) (u v w : TangentSpace (𝓡 n) x) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    let E := fun i => FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (b i)
    let X := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) u
    let Y := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v
    let Z := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) w
    let dR := fun
        (A B C E : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      D.connection (fun z => D.abO B C E z) y (A y) -
        D.abO
          (fun z => D.connection B z (A z)) C E y -
        D.abO B
          (fun z => D.connection C z (A z)) E y -
        D.abO B C
          (fun z => D.connection E z (A z)) y
    let ddR := fun
        (P Q A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      D.connection (fun z => dR Q A B C z) y (P y) -
        dR (fun z => D.connection Q z (P z)) A B C y -
        dR Q (fun z => D.connection A z (P z)) B C y -
        dR Q A (fun z => D.connection B z (P z)) C y -
        dR Q A B (fun z => D.connection C z (P z)) y
    let R := fun (a c d : TangentSpace (𝓡 n) x) => D.curvature x a c d
    let P := fun a : TangentSpace (𝓡 n) x => ∑ i, D.e4 x a (b i) • b i
    let L := ∑ i, ddR (E i) (E i) X Y Z x
    let Q := (∑ i,
        (R (R u v (b i)) (b i) w -
          (2 : ℝ) • R v (b i) (R (b i) u w) +
          (2 : ℝ) • R (b i) u (R v (b i) w))) +
      P (R u v w) - R (P u) v w - R u (P v) w - R u v (P w)
    HasDerivAt (fun s => (F.connection s).curvature x u v w) (L + Q) t := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  classical
  let D := F.connection t
  let g := F.metric t
  let ι := Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))
  let b := g.orthonormalBasis x
  let b0 : Module.Basis ι ℝ (TangentSpace (𝓡 n) x) :=
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    b.toBasis
  have hb0 (i : ι) : b0 i = b i := by
    simp only [b0, OrthonormalBasis.coe_toBasis]
  let ext := fun a : TangentSpace (𝓡 n) x =>
    FiberBundle.extend (EuclideanSpace ℝ (Fin n)) a
  let E := fun i : ι => ext (b i)
  let X := ext u
  let Y := ext v
  let Z := ext w
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x
  let U := e.baseSet
  have hU : IsOpen U := e.open_baseSet
  have hx : x ∈ U := FiberBundle.mem_baseSet_trivializationAt' x
  let S := fun A : (y : M) → TangentSpace (𝓡 n) y =>
    ContMDiffOn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% A) U
  have biN (a : TangentSpace (𝓡 n) x) : S (ext a) := by
    suffices hh : ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (fun y => (e ⟨y, ext a y⟩).2) U by
      intro y hy
      rw [e.contMDiffWithinAt_section _ hy]
      exact hh y hy
    have hh : ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (fun _y : M => (e ⟨x, a⟩).2) U := contMDiffOn_const
    apply hh.congr
    intro y hy
    change (e ⟨y, e.symm y (e ⟨x, a⟩).2⟩).2 = (e ⟨x, a⟩).2
    simpa only using congrArg Prod.snd (e.apply_mk_symm hy (e ⟨x, a⟩).2)
  have doM (a : TangentSpace (𝓡 n) x) : ext a x = a :=
    FiberBundle.extend_apply_self _ _
  have hX : S X := biN u
  have hY : S Y := biN v
  have hZ : S Z := biN w
  have hE (i : ι) : S (E i) := biN (b i)
  let : IsManifold (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : IsManifold (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (2 : ℕ∞ω))))
  let N := fun (A B : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    D.connection B y (A y)
  let Rf := fun (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    D.abO A B C y
  let K := fun (A B C G : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    N A (Rf B C G) y - Rf (N A B) C G y -
      Rf B (N A C) G y - Rf B C (N A G) y
  let H := fun (A B C G L : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    N A (K B C G L) y - K (N A B) C G L y -
      K B (N A C) G L y - K B C (N A G) L y - K B C G (N A L) y
  let c := fun (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    mvfderiv (𝓡 n) (fun z => D.e4 z (B z) (C z)) y (A y) -
      D.e4 y (N A B y) (C y) - D.e4 y (B y) (N A C y)
  let I2 := fun (A B C G : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    mvfderiv (𝓡 n) (c B C G) y (A y) -
      c (N A B) C G y - c B (N A C) G y - c B C (N A G) y
  let R := fun (a c d : TangentSpace (𝓡 n) x) => D.curvature x a c d
  let P := fun a : TangentSpace (𝓡 n) x => ∑ i, D.e4 x a (b i) • b i
  let L := ∑ i, H (E i) (E i) X Y Z x
  let Q := (∑ i,
      (R (R u v (b i)) (b i) w -
        (2 : ℝ) • R v (b i) (R (b i) u w) +
        (2 : ℝ) • R (b i) u (R v (b i) w))) +
    P (R u v w) - R (P u) v w - R u (P v) w - R u v (P w)
  let d9v := fun s => (F.connection s).curvature x u v w
  change HasDerivAt d9v (L + Q) t
  have hmd (A : (y : M) → TangentSpace (𝓡 n) y) (hA : S A)
      {y : M} (hy : y ∈ U) :
      MDifferentiableAt (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (T% A) y :=
    (hA.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hN (A B : (y : M) → TangentSpace (𝓡 n) y)
      (hA : S A) (hB : S B) : S (N A B) :=
    D.baN hU A B hA hB
  have hRf (A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) : S (Rf A B C) := by
    have hbr : S (VectorField.mlieBracket (𝓡 n) A B) := by
      intro y hy
      exact ((hA.contMDiffAt (hU.mem_nhds hy)).mlieBracket_vectorField
        (hB.contMDiffAt (hU.mem_nhds hy)) (m := ⊤) (n := ⊤)
        (by simp)).contMDiffWithinAt
    exact ((hN A _ hA (hN B C hB hC)).sub_section
      (hN B _ hB (hN A C hA hC))).sub_section (hN _ C hbr hC)
  have hK (A B C G : (y : M) → TangentSpace (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hG : S G) : S (K A B C G) :=
    (((hN A _ hA (hRf B C G hB hC hG)).sub_section
      (hRf _ C G (hN A B hA hB) hC hG)).sub_section
      (hRf B _ G hB (hN A C hA hC) hG)).sub_section
      (hRf B C _ hB hC (hN A G hA hG))
  have hc := D.connection.isCovariantDerivativeOn (s := univ)
  have o3Z (A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hB : S B) (hC : S C) {y : M} (hy : y ∈ U) :
      N A (B + C) y = N A B y + N A C y :=
    congrArg (fun f => f (A y)) (hc.add (hmd B hB hy) (hmd C hC hy))
  have cIU (A B : (y : M) → TangentSpace (𝓡 n) y)
      (hB : S B) {y : M} (hy : y ∈ U) : N A (-B) y = -N A B y := by
    simpa only [neg_one_smul, neg_apply, N] using
      congrArg (fun f => f (A y)) (hc.smul_const (-1) (hmd B hB hy))
  have vPM (A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hB : S B) (hC : S C) (heq : ∀ y ∈ U, B y = C y)
      {y : M} (hy : y ∈ U) : N A B y = N A C y :=
    congrArg (fun f => f (A y))
      ((D.connection.isCovariantDerivativeOn (s := U)).congr_of_eqOn
        (hmd B hB hy) (hmd C hC hy) (hU.mem_nhds hy) heq)
  have jG8 (A B C : (y : M) → TangentSpace (𝓡 n) y) :
      Rf A B C = -Rf B A C :=
    funext fun y => bLa D A B C y
  have ikA (A B C G : (y : M) → TangentSpace (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hG : S G)
      {y : M} (hy : y ∈ U) : K A B C G y = -K A C B G y := by
    dsimp only [K]
    rw [jG8 B C G, cIU A (Rf C B G) (hRf C B G hC hB hG) hy,
      jG8 (N A B) C G, jG8 B (N A C) G, jG8 B C (N A G)]
    simp only [Pi.neg_apply]
    module
  have ikB (A B C G : (y : M) → TangentSpace (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hG : S G)
      {y : M} (hy : y ∈ U) :
      K A B C G y + K B C A G y + K C A B G y = 0 :=
    o30 D hU A B C G hA hB hC hG hy
  have vPN (P Q A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hQ : S Q) (hA : S A) (hB : S B) (hC : S C) :
      H P Q A B C x + H P A B Q C x + H P B Q A C x = 0 := by
    have hs := ((hK Q A B C hQ hA hB hC).add_section
      (hK A B Q C hA hB hQ hC)).add_section (hK B Q A C hB hQ hA hC)
    have heq := congrArg (fun f => f (P x))
      ((D.connection.isCovariantDerivativeOn (s := U)).congr_of_eqOn
        (hmd _ hs hx) (Bundle.mdifferentiableAt_zeroSection ..) (hU.mem_nhds hx)
        (fun y hy => ikB Q A B C hQ hA hB hC hy))
    have hd : N P (K Q A B C) x + N P (K A B Q C) x +
        N P (K B Q A C) x = 0 := by
      change N P (K Q A B C + K A B Q C + K B Q A C) x =
        D.connection 0 x (P x) at heq
      rw [o3Z P _ _ ((hK Q A B C hQ hA hB hC).add_section
          (hK A B Q C hA hB hQ hC)) (hK B Q A C hB hQ hA hC) hx,
        o3Z P _ _ (hK Q A B C hQ hA hB hC) (hK A B Q C hA hB hQ hC) hx,
        hc.zero, zero_apply] at heq
      exact heq
    have hq := ikB (N P Q) A B C (hN P Q hP hQ) hA hB hC hx
    have ha := ikB Q (N P A) B C hQ (hN P A hP hA) hB hC hx
    have hb := ikB Q A (N P B) C hQ hA (hN P B hP hB) hC hx
    have hh := ikB Q A B (N P C) hQ hA hB (hN P C hP hC) hx
    calc
      _ = (N P (K Q A B C) x + N P (K A B Q C) x + N P (K B Q A C) x) -
          (K (N P Q) A B C x + K A B (N P Q) C x + K B (N P Q) A C x) -
          (K Q (N P A) B C x + K (N P A) B Q C x + K B Q (N P A) C x) -
          (K Q A (N P B) C x + K A (N P B) Q C x + K (N P B) Q A C x) -
          (K Q A B (N P C) x + K A B Q (N P C) x + K B Q A (N P C) x) := by
        dsimp only [H]
        module
      _ = 0 := by rw [hd, hq, ha, hb, hh]; module
  have vPO (P Q A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hQ : S Q) (hA : S A) (hB : S B) (hC : S C) :
      H P Q A B C x = -H P Q B A C x := by
    have hd := vPM P (K Q A B C) (-K Q B A C)
      (hK Q A B C hQ hA hB hC) (hK Q B A C hQ hB hA hC).neg_section
      (fun y hy => ikA Q A B C hQ hA hB hC hy) hx
    rw [cIU P _ (hK Q B A C hQ hB hA hC) hx] at hd
    dsimp only [H]
    rw [hd,
      ikA (N P Q) A B C (hN P Q hP hQ) hA hB hC hx,
      ikA Q (N P A) B C hQ (hN P A hP hA) hB hC hx,
      ikA Q A (N P B) C hQ hA (hN P B hP hB) hC hx,
      ikA Q A B (N P C) hQ hA hB (hN P C hP hC) hx]
    module
  have o31 (A B C G : (y : M) → TangentSpace (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hG : S G) :
      (∑ i, b0.repr (H A (E i) B C G x) i) =
        I2 A B C G x - I2 A C B G x := by
    have hh₁ := jG9 D hU A B C G
      hA hB hC hG hx b0
    have hh₂ := jG9 D hU A C B G
      hA hC hB hG hx b0
    change I2 A B C G x = ∑ i, b0.repr (H A B (E i) C G x) i at hh₁
    change I2 A C B G x = ∑ i, b0.repr (H A C (E i) B G x) i at hh₂
    rw [hh₁, hh₂, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _hi
    have hc := vPN A (E i) B C G hA (hE i) hB hC hG
    rw [vPO A B C (E i) G hA hB hC (hE i) hG] at hc
    have hi : H A (E i) B C G x = H A B (E i) C G x - H A C (E i) B G x := by
      apply eq_of_sub_eq_zero
      calc
        _ = H A (E i) B C G x + -H A B (E i) C G x + H A C (E i) B G x := by
          module
        _ = 0 := hc
    rw [hi, map_sub, Finsupp.sub_apply]
  have jU (a : TangentSpace (𝓡 n) x) (i : ι) :
      b0.repr a i = g.inner x a (b i) := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change b.toBasis.repr a i = _
    rw [b.coe_toBasis_repr_apply, b.repr_apply_apply]
    exact g.symm x (b i) a
  have lyY (A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) :
      Rf A B C x = R (A x) (B x) (C x) :=
    (bSd D hU A B C hA hB hC hx).symm
  let CR := fun (a b c d e : TangentSpace (𝓡 n) x) =>
    R a b (R c d e) - R (R a b c) d e - R c (R a b d) e - R c d (R a b e)
  let Cr := fun (a b c d : TangentSpace (𝓡 n) x) =>
    -D.e4 x (R a b c) d - D.e4 x c (R a b d)
  let U0 := fun d : TangentSpace (𝓡 n) x =>
    ∑ i, g.inner x (CR d (b i) u v w - CR w (b i) u v d) (b i)
  let V0 := fun d : TangentSpace (𝓡 n) x =>
    -Cr u v w d - Cr u w v d + Cr v w u d + Cr u d v w - Cr v d u w
  have o32 (A B C G W : (y : M) → TangentSpace (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hG : S G) (hW : S W) :
      H A B C G W x - H B A C G W x = CR (A x) (B x) (C x) (G x) (W x) := by
    have hh := o33 D hU
      A B C G W hA hB hC hG hW hx
    change H A B C G W x - H B A C G W x =
      Rf A B (Rf C G W) x - Rf (Rf A B C) G W x -
        Rf C (Rf A B G) W x - Rf C G (Rf A B W) x at hh
    simp (disch := solve_by_elim [hRf]) only [lyY] at hh
    exact hh
  have fMs (A B C G : (y : M) → TangentSpace (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hG : S G) :
      I2 A B C G x - I2 B A C G x = Cr (A x) (B x) (C x) (G x) := by
    have hh := vPP D hU
      A B C G hA hB hC hG hx
    change I2 A B C G x - I2 B A C G x =
      -D.e4 x (Rf A B C x) (G x) - D.e4 x (C x) (Rf A B G x) at hh
    rw [lyY A B C hA hB hC, lyY A B G hA hB hG] at hh
    exact hh
  have vPQ (W : (y : M) → TangentSpace (𝓡 n) y) (hW : S W) :
      (I2 W X Y Z x - I2 W Y X Z x) - (I2 Z X Y W x - I2 Z Y X W x) =
        g.inner x L (W x) + U0 (W x) := by
    rw [← o31 W X Y Z hW hX hY hZ,
      ← o31 Z X Y W hZ hX hY hW, ← Finset.sum_sub_distrib]
    have hi (i : ι) :
        b0.repr (H W (E i) X Y Z x) i -
            b0.repr (H Z (E i) X Y W x) i =
          g.inner x (H (E i) (E i) X Y Z x) (W x) +
            g.inner x (CR (W x) (b i) u v w - CR w (b i) u v (W x)) (b i) := by
      have hc₁ := congrArg (fun a => g.inner x a (b i))
        (o32 W (E i) X Y Z hW (hE i) hX hY hZ)
      have hc₂ := congrArg (fun a => g.inner x a (b i))
        (o32 Z (E i) X Y W hZ (hE i) hX hY hW)
      simp only [X, Y, Z, E, doM, map_sub, sub_apply] at hc₁ hc₂
      have hp := vPR D hU
        (E i) W X Y Z (E i) (hE i) hW hX hY hZ (hE i) hx
      change g.inner x (H (E i) W X Y Z x) (E i x) -
          g.inner x (H (E i) Z X Y W x) (E i x) =
        g.inner x (H (E i) (E i) X Y Z x) (W x) at hp
      have hei : E i x = b i := doM (b i)
      rw [hei] at hp
      simp only [jU, map_sub, sub_apply, X, Y, Z, E] at hp ⊢
      linarith only [hc₁, hc₂, hp]
    calc
      _ = ∑ i, (g.inner x (H (E i) (E i) X Y Z x) (W x) +
          g.inner x (CR (W x) (b i) u v w - CR w (b i) u v (W x)) (b i)) :=
        Finset.sum_congr rfl (fun i _hi => hi i)
      _ = _ := by
        simp only [Finset.sum_add_distrib, L, U0, map_sum, sum_apply]
        rfl
  have vPS (d : TangentSpace (𝓡 n) x) :
      g.inner x (deriv d9v t) d = g.inner x L d + U0 d + V0 d := by
    let W := ext d
    have hW : S W := biN d
    have hh := (o3V F ht hU
      X Y Z W hX hY hZ hW hx).2
    have hxv : X x = u := doM u
    have hyv : Y x = v := doM v
    have hzv : Z x = w := doM w
    have hwv : W x = d := doM d
    change g.inner x (deriv (fun s => (F.connection s).curvature x (X x) (Y x) (Z x)) t)
        (W x) = -I2 X Y Z W x - I2 X Z Y W x + I2 X W Y Z x +
          I2 Y X Z W x + I2 Y Z X W x - I2 Y W X Z x at hh
    rw [hxv, hyv, hzv, hwv] at hh
    have hp := vPQ W hW
    rw [hwv] at hp
    have h₁ := fMs X Y Z W hX hY hZ hW
    have h₂ := fMs X Z Y W hX hZ hY hW
    have h₃ := fMs Y Z X W hY hZ hX hW
    have h₄ := fMs X W Y Z hX hW hY hZ
    have h₅ := fMs Y W X Z hY hW hX hZ
    rw [hxv, hyv, hzv, hwv] at h₁ h₂ h₃ h₄ h₅
    change g.inner x (deriv d9v t) d = _ at hh
    dsimp only [V0]
    linarith only [hh, hp, h₁, h₂, h₃, h₄, h₅]
  let E0 := TangentSpace (𝓡 n) x
  let k := fun (a b c d : E0) => g.inner x (R a b c) d
  let ρ := D.e4 x
  obtain ⟨T, hT⟩ := cmH D x
  have hRT (a b c : E0) : R a b c = T a b c := (hT a b c).symm
  have hrec (a : E0) : ∑ i, b0.repr a i • b i = a := b0.sum_repr a
  have hk12 (A B C G : E0) : k A B C G = -k B A C G := by
    have hh := congrArg (fun a => g.inner x a G)
      (bLa D (ext A) (ext B) (ext C) x)
    change g.inner x (D.abO (ext A) (ext B) (ext C) x) G =
      -g.inner x (D.abO (ext B) (ext A) (ext C) x) G
    simpa only [map_neg, neg_apply] using hh
  have jHa (A B C G : E0) : k A B C G = -k A B G C := by
    have hh := ikC D x A B C G
    rw [g.symm x C (D.curvature x A B G)] at hh
    exact hh
  have lyZ (A B C G : E0) : k A B C G = k G C B A :=
    cf3 D x A B G C
  have eRl (A B C G : E0) : k A B C G = k C G A B := by
    rw [lyZ A B C G, hk12 G C B A, jHa C G B A, neg_neg]
  have ikD (A B C G : E0) : k A B C G + k B C A G + k C A B G = 0 := by
    have hh := congrArg (fun a => g.inner x a G)
      (o34 D hU (ext A) (ext B) (ext C)
        (biN A) (biN B) (biN C) hx)
    change g.inner x (D.abO (ext A) (ext B) (ext C) x) G +
      g.inner x (D.abO (ext B) (ext C) (ext A) x) G +
      g.inner x (D.abO (ext C) (ext A) (ext B) x) G = 0
    simpa only [map_add, add_apply, map_zero, zero_apply] using hh
  have htrace (A B : E0) : ρ A B = ∑ p, k (b p) A B (b p) := by
    have hh := cR3 D x A B b0
    simpa only [ρ, jU, k, R, hb0] using hh
  have ly0 (A B : E0) : ρ A B = ρ B A := by
    have he (A B : E0) :
        HasDerivAt (fun s => (F.metric s).inner x A B) (-2 * ρ A B) t :=
      (F.equation t (interior_subset ht) x A B).hasDerivAt
        (mem_interior_iff_mem_nhds.mp ht)
    have hb := (he B A).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun s => (F.metric s).symm x A B))
    have hh := (he A B).unique hb
    linarith only [hh]
  have o35 (a : ι → E0) (f : ι → ℝ) (B C G : E0) :
      k (∑ i, f i • a i) B C G = ∑ i, f i * k (a i) B C G := by
    simp only [k, hRT, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      sum_apply, smul_apply, smul_eq_mul]
  have ly1 (a : ι → E0) (f : ι → ℝ) (A C G : E0) :
      k A (∑ i, f i • a i) C G = ∑ i, f i * k A (a i) C G := by
    simp only [k, hRT, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      sum_apply, smul_apply, smul_eq_mul]
  have ly2 (a : ι → E0) (f : ι → ℝ) (A B G : E0) :
      k A B (∑ i, f i • a i) G = ∑ i, f i * k A B (a i) G := by
    simp only [k, hRT, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have vPT (a : ι → E0) (f : ι → ℝ) (B : E0) :
      ρ (∑ i, f i • a i) B = ∑ i, f i * ρ (a i) B := by
    simp only [htrace, ly1, Finset.mul_sum]
    rw [Finset.sum_comm]
  have o36 (a : ι → E0) (f : ι → ℝ) (A : E0) :
      ρ A (∑ i, f i • a i) = ∑ i, f i * ρ A (a i) := by
    simp only [htrace, ly2, Finset.mul_sum]
    rw [Finset.sum_comm]
  have o37 (A B C G L W : E0) :
      k (R A B C) G L W = ∑ i, k A B C (b i) * k (b i) G L W := by
    calc
      _ = k (∑ i, b0.repr (R A B C) i • b i) G L W := by rw [hrec]
      _ = _ := by rw [o35]; simp only [jU, k]; rfl
  have vPU (A B C G L W : E0) :
      k A (R B C G) L W = ∑ i, k B C G (b i) * k A (b i) L W := by
    calc
      _ = k A (∑ i, b0.repr (R B C G) i • b i) L W := by rw [hrec]
      _ = _ := by rw [ly1]; simp only [jU, k]; rfl
  have ly3 (A B C G L W : E0) :
      k A B (R C G L) W = ∑ i, k C G L (b i) * k A B (b i) W := by
    calc
      _ = k A B (∑ i, b0.repr (R C G L) i • b i) W := by rw [hrec]
      _ = _ := by rw [ly2]; simp only [jU, k]; rfl
  have vPV (A B C G : E0) :
      ρ (R A B C) G = ∑ i, k A B C (b i) * ρ (b i) G := by
    calc
      _ = ρ (∑ i, b0.repr (R A B C) i • b i) G := by rw [hrec]
      _ = _ := by rw [vPT]; simp only [jU, k]; rfl
  have o38 (A B C G : E0) :
      ρ A (R B C G) = ∑ i, k B C G (b i) * ρ A (b i) := by
    calc
      _ = ρ A (∑ i, b0.repr (R B C G) i • b i) := by rw [hrec]
      _ = _ := by rw [o36]; simp only [jU, k]; rfl
  have vPW (A B : E0) : g.inner x (P A) B = ρ A B := by
    calc
      _ = ∑ i, ρ A (b i) * g.inner x (b i) B := by
        simp only [P, ρ, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      _ = ∑ i, b0.repr B i * ρ A (b i) := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [jU, g.symm x (b i) B]
        ring
      _ = ρ A (∑ i, b0.repr B i • b i) := (o36 _ _ A).symm
      _ = ρ A B := by rw [hrec]
  let F0 := fun (d : E0) (p a : ι) =>
    k u v (b p) (b a) * k (b a) (b p) w d
  let Fp := fun (d : E0) (p a : ι) =>
    k (b p) u (b a) d * k v (b p) w (b a)
  let Fm := fun (d : E0) (p a : ι) =>
    k (b p) u w (b a) * k v (b p) (b a) d
  let Q0 := fun d : E0 => ∑ p, ∑ a,
    (F0 d p a - 2 * Fm d p a + 2 * Fp d p a)
  let O := fun d : E0 => ∑ a, ρ d (b a) * k u v w (b a)
  let I := fun d : E0 => ∑ a, ρ u (b a) * k (b a) v w d
  let jHb := fun d : E0 => ∑ a, ρ v (b a) * k u (b a) w d
  let gA1 := fun d : E0 => ∑ a, ρ w (b a) * k u v (b a) d
  let U8 := fun (d : E0) (p a : ι) =>
    k u v w (b a) * k d (b p) (b a) (b p) -
    k d (b p) u (b a) * k (b a) v w (b p) -
    k d (b p) v (b a) * k u (b a) w (b p) -
    k d (b p) w (b a) * k u v (b a) (b p) -
    k u v d (b a) * k w (b p) (b a) (b p) +
    k w (b p) u (b a) * k (b a) v d (b p) +
    k w (b p) v (b a) * k u (b a) d (b p) +
    k w (b p) d (b a) * k u v (b a) (b p)
  let V4 := fun (d : E0) (a : ι) =>
    (k u v w (b a) + k u w v (b a) - k v w u (b a)) * ρ (b a) d +
    (k u v d (b a) - k u d v (b a) + k v d u (b a)) * ρ (b a) w +
    (k u w d (b a) - k u d w (b a)) * ρ v (b a) +
    (-k v w d (b a) + k v d w (b a)) * ρ u (b a)
  have vPX (d : E0) (p a : ι) :
      U8 d p a =
        (k u v w (b a) * k d (b p) (b a) (b p) -
          k u v d (b a) * k w (b p) (b a) (b p)) +
        (F0 d a p - 2 * Fm d a p + 2 * Fp d a p) := by
    have h0 :
        (k w (b p) d (b a) - k d (b p) w (b a)) *
          k u v (b a) (b p) = F0 d a p := by
      have hc := ikD w (b p) d (b a)
      rw [hk12 (b p) d w (b a), hk12 d w (b p) (b a),
        eRl w d (b p) (b a)] at hc
      have he : k w (b p) d (b a) - k d (b p) w (b a) =
          k (b p) (b a) w d := by
        linarith only [hc]
      dsimp only [F0]
      rw [he]
      ring
    have h1 : k d (b p) u (b a) * k (b a) v w (b p) = -Fp d a p := by
      dsimp only [Fp]
      rw [lyZ d (b p) u (b a), hk12 (b a) v w (b p)]
      ring
    have h2 : k w (b p) u (b a) * k (b a) v d (b p) = -Fm d a p := by
      dsimp only [Fm]
      rw [eRl w (b p) u (b a), hk12 u (b a) w (b p),
        hk12 (b a) v d (b p), jHa v (b a) d (b p)]
      ring
    have h3 : k d (b p) v (b a) * k u (b a) w (b p) = Fm d a p := by
      dsimp only [Fm]
      rw [lyZ d (b p) v (b a), hk12 (b a) v (b p) d,
        hk12 u (b a) w (b p)]
      ring
    have h4 : k w (b p) v (b a) * k u (b a) d (b p) = Fp d a p := by
      dsimp only [Fp]
      rw [eRl w (b p) v (b a), hk12 u (b a) d (b p), jHa (b a) u d (b p)]
      ring
    calc
      U8 d p a =
          (k u v w (b a) * k d (b p) (b a) (b p) -
            k u v d (b a) * k w (b p) (b a) (b p)) +
          ((k w (b p) d (b a) - k d (b p) w (b a)) * k u v (b a) (b p)) -
          (k d (b p) u (b a) * k (b a) v w (b p)) +
          (k w (b p) u (b a) * k (b a) v d (b p)) -
          (k d (b p) v (b a) * k u (b a) w (b p)) +
          (k w (b p) v (b a) * k u (b a) d (b p)) := by
        dsimp only [U8]
        ring
      _ = _ := by
        conv_lhs => rw [h0, h1, h2, h3, h4]
        ring
  have o39 (A B : E0) : (∑ p, k A (b p) B (b p)) = -ρ A B := by
    calc
      _ = ∑ p, -k (b p) A B (b p) := by
        apply Finset.sum_congr rfl
        intro p _hp
        exact hk12 A (b p) B (b p)
      _ = -ρ A B := by rw [Finset.sum_neg_distrib, ← htrace A B]
  have vPY (d : E0) :
      (∑ p, ∑ a, k u v w (b a) * k d (b p) (b a) (b p)) = -O d := by
    calc
      _ = ∑ a, ∑ p, k u v w (b a) * k d (b p) (b a) (b p) := Finset.sum_comm
      _ = ∑ a, k u v w (b a) * (-ρ d (b a)) := by
        apply Finset.sum_congr rfl
        intro a _ha
        rw [← Finset.mul_sum, o39 d (b a)]
      _ = ∑ a, -(ρ d (b a) * k u v w (b a)) := by
        apply Finset.sum_congr rfl
        intro a _ha
        ring
      _ = -O d := by simp only [O, Finset.sum_neg_distrib]
  have vPZ (d : E0) :
      (∑ p, ∑ a, k u v d (b a) * k w (b p) (b a) (b p)) = gA1 d := by
    calc
      _ = ∑ a, ∑ p, k u v d (b a) * k w (b p) (b a) (b p) := Finset.sum_comm
      _ = ∑ a, k u v d (b a) * (-ρ w (b a)) := by
        apply Finset.sum_congr rfl
        intro a _ha
        rw [← Finset.mul_sum, o39 w (b a)]
      _ = gA1 d := by
        dsimp only [gA1]
        apply Finset.sum_congr rfl
        intro a _ha
        rw [jHa u v d (b a)]
        ring
  have jHc (d : E0) : (∑ p, ∑ a, U8 d p a) = Q0 d - O d - gA1 d := by
    have afR :
        (∑ p, ∑ a, (F0 d a p - 2 * Fm d a p + 2 * Fp d a p)) = Q0 d := by
      dsimp only [Q0]
      exact Finset.sum_comm
    calc
      _ = (∑ p, ∑ a, k u v w (b a) * k d (b p) (b a) (b p)) -
          (∑ p, ∑ a, k u v d (b a) * k w (b p) (b a) (b p)) +
          (∑ p, ∑ a, (F0 d a p - 2 * Fm d a p + 2 * Fp d a p)) := by
        simp_rw [vPX d]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rfl
      _ = _ := by rw [vPY d, vPZ d, afR]; ring
  have gA3 (d : E0) (a : ι) :
      V4 d a = 2 * (ρ d (b a) * k u v w (b a)) -
        ρ u (b a) * k (b a) v w d - ρ v (b a) * k u (b a) w d := by
    have h1 : k u v w (b a) + k u w v (b a) - k v w u (b a) =
        2 * k u v w (b a) := by
      have hc := ikD u v w (b a)
      rw [hk12 w u v (b a)] at hc
      linarith only [hc]
    have h2 : k u v d (b a) - k u d v (b a) + k v d u (b a) = 0 := by
      have hc := ikD u v d (b a)
      rw [hk12 d u v (b a)] at hc
      linarith only [hc]
    have h3 : k u w d (b a) - k u d w (b a) = -k u (b a) w d := by
      have hc := ikD u w d (b a)
      rw [hk12 d u w (b a), eRl w d u (b a)] at hc
      linarith only [hc]
    have h4 : -k v w d (b a) + k v d w (b a) = -k (b a) v w d := by
      have hc := ikD v w d (b a)
      rw [hk12 d v w (b a), eRl w d v (b a), hk12 v (b a) w d] at hc
      linarith only [hc]
    dsimp only [V4]
    rw [h1, h2, h3, h4, ly0 (b a) d]
    ring
  have hV (d : E0) : (∑ a, V4 d a) = 2 * O d - I d - jHb d := by
    calc
      _ = ∑ a, (2 * (ρ d (b a) * k u v w (b a)) -
          ρ u (b a) * k (b a) v w d - ρ v (b a) * k u (b a) w d) := by
        apply Finset.sum_congr rfl
        intro a _ha
        exact gA3 d a
      _ = _ := by
        simp only [O, I, jHb, Finset.sum_sub_distrib, Finset.mul_sum]
  have vP0 (d : E0) : U0 d = ∑ p, ∑ a, U8 d p a := by
    dsimp only [U0]
    apply Finset.sum_congr rfl
    intro p _hp
    dsimp only [CR]
    simp only [map_sub, sub_apply]
    change (k d (b p) (R u v w) (b p) - k (R d (b p) u) v w (b p) -
        k u (R d (b p) v) w (b p) - k u v (R d (b p) w) (b p)) -
      (k w (b p) (R u v d) (b p) - k (R w (b p) u) v d (b p) -
        k u (R w (b p) v) d (b p) - k u v (R w (b p) d) (b p)) = _
    simp only [o37, vPU, ly3, U8, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have vP1 (d : E0) : V0 d = ∑ a, V4 d a := by
    dsimp only [V0, Cr]
    change -(-ρ (R u v w) d - ρ w (R u v d)) -
      (-ρ (R u w v) d - ρ v (R u w d)) +
      (-ρ (R v w u) d - ρ u (R v w d)) +
      (-ρ (R u d v) w - ρ v (R u d w)) -
      (-ρ (R v d u) w - ρ u (R v d w)) = _
    simp only [vPV, o38, ly0 w, V4, add_mul, sub_mul, neg_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  have b1I (d : E0) :
      g.inner x Q d = Q0 d + O d - I d - jHb d - gA1 d := by
    have afR :
        g.inner x (∑ p,
          (R (R u v (b p)) (b p) w - (2 : ℝ) • R v (b p) (R (b p) u w) +
            (2 : ℝ) • R (b p) u (R v (b p) w))) d = Q0 d := by
      simp only [map_sum, sum_apply, map_add, add_apply,
        map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
      change (∑ p, (k (R u v (b p)) (b p) w d -
          2 * k v (b p) (R (b p) u w) d + 2 * k (b p) u (R v (b p) w) d)) = _
      dsimp only [Q0]
      apply Finset.sum_congr rfl
      intro p _hp
      rw [o37, ly3, ly3]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _ha
      dsimp only [F0, Fp, Fm]
      ring
    have ho : g.inner x (P (R u v w)) d = O d := by
      rw [vPW, ly0 (R u v w) d, o38]
      dsimp only [O]
      apply Finset.sum_congr rfl
      intro a _ha
      ring
    have hi : g.inner x (R (P u) v w) d = I d :=
      o35 (fun a => b a) (fun a => ρ u (b a)) v w d
    have hj : g.inner x (R u (P v) w) d = jHb d :=
      ly1 (fun a => b a) (fun a => ρ v (b a)) u w d
    have hk : g.inner x (R u v (P w)) d = gA1 d :=
      ly2 (fun a => b a) (fun a => ρ w (b a)) u v d
    simp only [Q, map_sub, sub_apply, map_add, add_apply, afR, ho, hi, hj, hk]
  have eOk (d : E0) : U0 d + V0 d = g.inner x Q d := by
    rw [vP0, vP1, jHc, hV, b1I]
    ring
  have vP2 : deriv d9v t = L + Q := by
    apply b0.repr.injective
    ext i
    rw [jU, jU, map_add, add_apply]
    have h₁ := vPS (b i)
    have h₂ := eOk (b i)
    linarith only [h₁, h₂]
  have jHd := (o3V F ht hU
    X Y Z X hX hY hZ hX hx).1
  have hxv : X x = u := doM u
  have hyv : Y x = v := doM v
  have hzv : Z x = w := doM w
  rw [hxv, hyv, hzv] at jHd
  change HasDerivAt d9v (deriv d9v t) t at jHd
  rw [vP2] at jHd
  exact jHd
theorem vP3
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (x0 x : M)
    (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n)) x0).baseSet)
    (u v w : TangentSpace (𝓡 n) x) :
    let V := EuclideanSpace ℝ (Fin n)
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let b := g.orthonormalBasis x
    let G := ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
      (V →L[ℝ] ℝ) (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
      x0 x x0 x (g.inner x)
    let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
    let R := D.curvature x
    let P := fun z : TangentSpace (𝓡 n) x => ∑ r, D.e4 x z (b r) • b r
    let Z := fun r s : TangentSpace (𝓡 n) x =>
      R (R u v r) s w - (2 : ℝ) • R v r (R s u w) +
        (2 : ℝ) • R r u (R v s w) + R (R u v w) r s -
        R (R u r s) v w - R u (R v r s) w - R u v (R w r s)
    (∑ r, (R (R u v (b r)) (b r) w -
        (2 : ℝ) • R v (b r) (R (b r) u w) +
        (2 : ℝ) • R (b r) u (R v (b r) w))) +
      P (R u v w) - R (P u) v w - R u (P v) w - R u v (P w) =
        ∑ i : Fin n, ∑ j : Fin n, a i j • Z (E i x) (E j x) := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let V := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let theta := e.localFrameCoeff (𝓡 n) cb
  let b := g.orthonormalBasis x
  let G := ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
    (V →L[ℝ] ℝ) (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
    x0 x x0 x (g.inner x)
  let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
  obtain ⟨T, hT⟩ := cmH D x
  let P := fun z : TangentSpace (𝓡 n) x => ∑ r, D.e4 x z (b r) • b r
  have m5 (z q : TangentSpace (𝓡 n) x) :
      D.e4 x z q = ∑ r, g.inner x (T z (b r) (b r)) q := by
    simp only [hT, b, aO.e4, aO.jW]
  have hP (z : TangentSpace (𝓡 n) x) :
      P z = ∑ r, T z (b r) (b r) := by
    simp only [P, m5, Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    calc
      _ = ∑ s, g.inner x (b s) (T z (b r) (b r)) • b s := by
        apply Finset.sum_congr rfl
        intro s _
        rw [g.symm x]
      _ = _ := b.sum_repr' _
  let Z0 := fun r s : TangentSpace (𝓡 n) x =>
    T (T u v r) s w - (2 : ℝ) • T v r (T s u w) +
      (2 : ℝ) • T r u (T v s w) + T (T u v w) r s -
      T (T u r s) v w - T u (T v r s) w - T u v (T w r s)
  let Z : TangentSpace (𝓡 n) x →ₗ[ℝ]
      TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x :=
    LinearMap.mk₂ ℝ Z0
      (by
        intro r r' s
        simp only [Z0, map_add, LinearMap.add_apply]
        module)
      (by
        intro c r s
        simp only [Z0, map_smul, LinearMap.smul_apply, smul_add, smul_sub,
          smul_smul]
        module)
      (by
        intro r s s'
        simp only [Z0, map_add, LinearMap.add_apply]
        module)
      (by
        intro c r s
        simp only [Z0, map_smul, LinearMap.smul_apply, smul_add, smul_sub,
          smul_smul]
        module)
  have hZ (r s : TangentSpace (𝓡 n) x) : Z r s = Z0 r s := rfl
  have hrec (z : TangentSpace (𝓡 n) x) :
      z = ∑ i : Fin n, theta i x z • E i x := by
    simpa only [FiberBundle.extend_apply_self] using
      e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := cb)
        (s := FiberBundle.extend V z) hx
  have lyU (r s : TangentSpace (𝓡 n) x) :
      Z r s = ∑ i : Fin n, ∑ j : Fin n,
        (theta i x r * theta j x s) • Z (E i x) (E j x) := by
    nth_rw 1 [hrec r]
    rw [map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, LinearMap.smul_apply]
    nth_rw 1 [hrec s]
    rw [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, smul_smul]
  have htrace (i j : Fin n) : a i j =
      ∑ r, theta i x (b r) * theta j x (b r) :=
    cR0 g x0 x hx i j
  have ate : (∑ r, Z (b r) (b r)) =
      ∑ i : Fin n, ∑ j : Fin n, a i j • Z (E i x) (E j x) := by
    calc
      _ = ∑ r, ∑ i : Fin n, ∑ j : Fin n,
          (theta i x (b r) * theta j x (b r)) • Z (E i x) (E j x) :=
        Finset.sum_congr rfl (fun r _ => lyU (b r) (b r))
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_smul, ← htrace]
  have aQ9 :
      (∑ r, (T (T u v (b r)) (b r) w -
          (2 : ℝ) • T v (b r) (T (b r) u w) +
          (2 : ℝ) • T (b r) u (T v (b r) w))) +
        P (T u v w) - T (P u) v w - T u (P v) w - T u v (P w) =
          ∑ r, Z (b r) (b r) := by
    simp only [hP, hZ, Z0, map_sum, LinearMap.sum_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  dsimp only
  simpa only [hZ, Z0, hT, P, a, G, b, E, cb, e, V] using
    aQ9.trans ate
theorem vP4
    {g : RiemannianMetric n M} (D : aO g) (x0 x : M)
    (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n)) x0).baseSet)
    (u v w z : TangentSpace (𝓡 n) x) :
    let V := EuclideanSpace ℝ (Fin n)
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let E := fun i => e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i x
    let G := ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
      (V →L[ℝ] ℝ) (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
      x0 x x0 x (g.inner x)
    let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
    let R := D.curvature x
    let L := fun A B C Z => g.inner x (R A B C) Z
    let Z := fun r s : TangentSpace (𝓡 n) x =>
      R (R u v r) s w - (2 : ℝ) • R v r (R s u w) +
        (2 : ℝ) • R r u (R v s w) + R (R u v w) r s -
        R (R u r s) v w - R u (R v r s) w - R u v (R w r s)
    g.inner x (∑ j0 : Fin n, ∑ j1 : Fin n, a j0 j1 • Z (E j0) (E j1)) z =
      ∑ j0 : Fin n, ∑ j1 : Fin n, ∑ i0 : Fin n, ∑ i1 : Fin n,
        (a i0 i1 * a j0 j1) *
          (L u v (E j0) (E i1) * L (E i0) (E j1) w z -
            2 * (L v (E j0) (E i0) z * L (E j1) u w (E i1)) +
            2 * (L (E j0) u (E i0) z * L v (E j1) w (E i1)) +
            L u v w (E i1) * L (E i0) (E j0) (E j1) z -
            L u (E j0) (E j1) (E i1) * L (E i0) v w z -
            L v (E j0) (E j1) (E i1) * L u (E i0) w z -
            L w (E j0) (E j1) (E i1) * L u v (E i0) z) := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let V := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := fun i => e.localFrame cb i x
  let theta := e.localFrameCoeff (𝓡 n) cb
  let b := g.orthonormalBasis x
  let G := ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
    (V →L[ℝ] ℝ) (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
    x0 x x0 x (g.inner x)
  let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
  have hframe (W : TangentSpace (𝓡 n) x) :
      W = ∑ i : Fin n, theta i x W • E i := by
    simpa only [FiberBundle.extend_apply_self] using
      e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := cb)
        (s := FiberBundle.extend V W) hx
  have acN (i j : Fin n) :
      a i j = ∑ r, theta i x (b r) * theta j x (b r) :=
    cR0 g x0 x hx i j
  have hinner (W : TangentSpace (𝓡 n) x) (r) :
      (∑ j : Fin n, theta j x (b r) * g.inner x W (E j)) = g.inner x W (b r) := by
    nth_rw 2 [hframe (b r)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have horth (W : TangentSpace (𝓡 n) x) :
      (∑ r, g.inner x W (b r) • b r) = W := by
    have hh := b.sum_repr' W
    change (∑ r, g.inner x (b r) W • b r) = W at hh
    simpa only [g.symm x W] using hh
  have hcoeff (i : Fin n) (W : TangentSpace (𝓡 n) x) :
      (∑ j : Fin n, a i j * g.inner x W (E j)) = theta i x W := by
    simp only [acN, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ r, theta i x (b r) *
          (∑ j : Fin n, theta j x (b r) * g.inner x W (E j)) := by
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ r, theta i x (b r) * g.inner x W (b r) := by simp only [hinner]
      _ = theta i x (∑ r, g.inner x W (b r) • b r) := by
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = _ := by rw [horth]
  have hrec (W : TangentSpace (𝓡 n) x) :
      W = ∑ i : Fin n, ∑ j : Fin n,
        (a i j * g.inner x W (E j)) • E i := by
    nth_rw 1 [hframe W]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_smul, hcoeff]
  obtain ⟨T, hT⟩ := cmH D x
  let L := fun A B C Z => g.inner x (T A B C) Z
  have fO (W A B : TangentSpace (𝓡 n) x) :
      g.inner x (T W A B) z =
        ∑ i : Fin n, ∑ j : Fin n,
          a i j * (g.inner x W (E j) * L (E i) A B z) := by
    nth_rw 1 [hrec W]
    simp only [L, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      sum_apply, smul_apply, smul_eq_mul, mul_assoc]
  have kJ (A W B : TangentSpace (𝓡 n) x) :
      g.inner x (T A W B) z =
        ∑ i : Fin n, ∑ j : Fin n,
          a i j * (g.inner x W (E j) * L A (E i) B z) := by
    nth_rw 1 [hrec W]
    simp only [L, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      sum_apply, smul_apply, smul_eq_mul, mul_assoc]
  have apq (A B W : TangentSpace (𝓡 n) x) :
      g.inner x (T A B W) z =
        ∑ i : Fin n, ∑ j : Fin n,
          a i j * (g.inner x W (E j) * L A B (E i) z) := by
    nth_rw 1 [hrec W]
    simp only [L, map_sum, map_smul,
      sum_apply, smul_apply, smul_eq_mul, mul_assoc]
  let Z := fun r s : TangentSpace (𝓡 n) x =>
    T (T u v r) s w - (2 : ℝ) • T v r (T s u w) +
      (2 : ℝ) • T r u (T v s w) + T (T u v w) r s -
      T (T u r s) v w - T u (T v r s) w - T u v (T w r s)
  have hZ (r s : TangentSpace (𝓡 n) x) :
      g.inner x (Z r s) z =
        ∑ i : Fin n, ∑ j : Fin n, a i j *
          (L u v r (E j) * L (E i) s w z -
            2 * (L v r (E i) z * L s u w (E j)) +
            2 * (L r u (E i) z * L v s w (E j)) +
            L u v w (E j) * L (E i) r s z -
            L u r s (E j) * L (E i) v w z -
            L v r s (E j) * L u (E i) w z -
            L w r s (E j) * L u v (E i) z) := by
    dsimp only [Z]
    simp only [map_sub, sub_apply, map_add, add_apply, map_smul, smul_apply,
      smul_eq_mul]
    rw [fO (T u v r) s w, apq v r (T s u w),
      apq r u (T v s w), fO (T u v w) r s,
      fO (T u r s) v w, kJ u (T v r s) w, apq u v (T w r s)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [L]
    ring
  dsimp only
  simp only [← hT]
  change g.inner x (∑ j0 : Fin n, ∑ j1 : Fin n, a j0 j1 • Z (E j0) (E j1)) z = _
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, hZ,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j0 _
  apply Finset.sum_congr rfl
  intro j1 _
  apply Finset.sum_congr rfl
  intro i0 _
  apply Finset.sum_congr rfl
  intro i1 _
  change a j0 j1 * (a i0 i1 * _) = a i0 i1 * a j0 j1 * _
  ring
end PoincareMT.bY.Local
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bY.Frame
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {a b : ℝ}
private theorem mhA
    (F : bY n M (Ico a b)) {t : ℝ} (ht : t ∈ Ico a b)
    {Y : (x : M) → TangentSpace (𝓡 n) x} {x : M}
    (hY : MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Y) x) :
    MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (T% (fun y => anK F t y (Y y))) x := by
  exact ((mhz F ht x).mdifferentiableAt
    (by simp)).clm_bundle_apply hY
def mhB (F : bY n M (Ico a b)) {t : ℝ}
    (ht : t ∈ Ico a b) :
    CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) where
  toFun Y x := (dDA F t x).symm.toContinuousLinearMap.comp
    ((F.connection t).connection (fun y => anK F t y (Y y)) x)
  isCovariantDerivativeOnUniv := {
    add := by
      intro Y Z x hY hZ hx
      have hadd : (fun y => anK F t y ((Y + Z) y)) =
          (fun y => anK F t y (Y y)) +
            (fun y => anK F t y (Z y)) := by
        funext y
        simp only [Pi.add_apply, map_add]
      rw [hadd, (F.connection t).connection.isCovariantDerivativeOnUniv.add
        (mhA F ht hY)
        (mhA F ht hZ)]
      ext v
      simp
    leibniz := by
      intro Y f x hY hf hx
      have hsmul : (fun y => anK F t y ((f • Y) y)) =
          f • (fun y => anK F t y (Y y)) := by
        funext y
        change anK F t y (f y • Y y) =
          f y • anK F t y (Y y)
        exact map_smul (anK F t y) (f y) (Y y)
      rw [hsmul, (F.connection t).connection.isCovariantDerivativeOnUniv.leibniz
        (mhA F ht hY) hf]
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
        map_add, map_smul]
      change _ + _ • ((dDA F t x).symm
        (dDA F t x (Y x))) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
  }
@[simp] theorem qa0
    (F : bY n M (Ico a b)) {t : ℝ} (ht : t ∈ Ico a b)
    (Y : (x : M) → TangentSpace (𝓡 n) x) (x : M)
    (v : TangentSpace (𝓡 n) x) :
    mhB F ht Y x v = (dDA F t x).symm
      ((F.connection t).connection (fun y => anK F t y (Y y)) x v) :=
  rfl
end PoincareMT.bY.Frame
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle InnerProductSpace
open Poincare.aPh
universe u
namespace PoincareMT.aO
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem yUL
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = 3)
    (D : aO g) (hD : D.adt) (x : M)
    (e : E ≃ₗ[ℝ] TangentSpace (𝓡 3) x)
    (he : ∀ v w, g.inner x (e v) (e w) = inner ℝ v w)
    {t : ℝ} (ht : 0 ≤ t) :
    aei.toMultilinear.symm
        ((aei.toMultilinear (D.a4s hD x)).compLinearMap
          (fun _ => e.toLinearMap)) ∈ ba8 hn t ↔
      (D.aF x / 2, D.agn x) ∈ b2C t := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) := by
    unfold TangentSpace
    infer_instance
  have hm : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    simp
  let L : E ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) x := e.isometryOfInner he
  have h := j1y hm hn L.symm ht
    (D.a4s hD x)
  exact h.trans (D.j1x hD x hm ht)
end PoincareMT.aO
namespace PoincareMT.bY.Frame
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {a b : ℝ}
local instance (x : M) : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
def cCT (F : bY 3 M (Ico a b))
    (hC : kD.{u}) (t : ℝ) (x : M) :
    aei (TangentSpace (𝓡 3) x) 2 :=
  aei.toMultilinear.symm
    ((aei.toMultilinear ((F.connection t).a4s
      (hC.acO 3 M (F.metric t) (F.connection t)) x)).compLinearMap
        (fun _ => (anK F t x).toLinearMap))
@[simp] theorem mhv
    (F : bY 3 M (Ico a b)) (hC : kD.{u})
    (t : ℝ) (x : M) (v : Fin 2 → TangentSpace (𝓡 3) x) :
    cCT F hC t x v =
      (F.connection t).bed x
        (fun i => anK F t x (v i)) := by
  exact (F.connection t).cJR _ x _
@[simp] theorem yUM
    (F : bY 3 M (Ico a b)) (hC : kD.{u})
    (hab : a < b) (x : M) :
    cCT F hC a x =
      (F.connection a).a4s
        (hC.acO 3 M (F.metric a) (F.connection a)) x := by
  apply aei.ext
  intro v
  simp only [mhv, lGv F hab,
    ContinuousLinearMap.id_apply, aO.cJR]
theorem yUN [T2Space M]
    (F : bY 3 M (Ico a b)) (hC : kD.{u})
    (hab : a < b) (x : M) (hn : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3)
    {t : ℝ} (ht : t ∈ Ico a b) {s : ℝ} (hs : 0 ≤ s) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    cCT F hC t x ∈ ba8 hn s ↔
      ((F.connection t).aF x / 2,
        (F.connection t).agn x) ∈ b2C s := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  exact (F.connection t).yUL hn
    (hC.acO 3 M (F.metric t) (F.connection t)) x
    (dDA F t x).toLinearEquiv
    (fky F hab ht x) hs
theorem yUO [T2Space M]
    (F : bY 3 M (Ico a b)) (hC : kD.{u})
    (ha : 0 ≤ a) (hab : a < b) (x : M)
    (hn : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3)
    {t : ℝ} (ht : t ∈ Ico a b) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    (1 + t) • cCT F hC t x ∈ ba8 hn 0 ↔
      ((F.connection t).aF x / 2,
        (F.connection t).agn x) ∈ b2C t := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  rw [← j1z hn (ha.trans ht.1)]
  exact yUN F hC hab x hn ht
    (ha.trans ht.1)
theorem yUP [T2Space M]
    (F : bY 3 M (Ico a b)) (hC : kD.{u})
    (ha : 0 ≤ a) (hab : a < b) (x : M)
    (hn : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3)
    (htrace : -6 / (1 + 4 * a) ≤ (F.connection a).aF x)
    (hlog : 0 < (F.connection a).agn x →
      2 * (F.connection a).agn x *
        (Real.log ((F.connection a).agn x) + Real.log (1 + a) - 3) ≤
          (F.connection a).aF x) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    (1 + a) • cCT F hC a x ∈ ba8 hn 0 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  rw [yUM F hC hab]
  exact (F.connection a).yUg
    (hC.acO 3 M (F.metric a) (F.connection a)) x hn ha htrace hlog
theorem yUQ [T2Space M]
    (F : bY 3 M (Ico a b)) (hC : kD.{u})
    (ha : 0 ≤ a) (hab : a < b) (x : M)
    (hn : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3)
    {t : ℝ} (ht : t ∈ Ico a b) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    (1 + t) • cCT F hC t x ∈ ba8 hn 0 →
      0 < (F.connection t).agn x →
        2 * (F.connection t).agn x *
          (Real.log ((F.connection t).agn x) + Real.log (1 + t) - 3) ≤
            (F.connection t).aF x := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  intro hmem
  have hscalar := (yUO F hC ha hab x hn ht).mp
    hmem
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  have hD := hC.acO 3 M (F.metric t) (F.connection t)
  apply (F.connection t).yUi
    hD x hn (ha.trans ht.1)
  apply (j1z hn (ha.trans ht.1) _).mp
  exact ((F.connection t).j1x hD x hn
    (ha.trans ht.1)).mpr hscalar
end PoincareMT.bY.Frame
end
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.acL
section mjg
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
theorem fip {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (f : ℝ × E → H) (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (aAB f) Ω := by
  exact (hf.fderiv_of_isOpen hΩ (by simp)).clm_comp contDiffOn_const
end mjg
section Force
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
noncomputable local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem fQu :
    ContDiff ℝ ∞ (fun z : ((E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) × E ↦
      aQC z.1.1 z.1.2 z.2) := by
  have hD : ContDiff ℝ ∞
      (fun z : ((E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) × E ↦ z.1.1) :=
    contDiff_fst.fst
  have hDf := (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.contDiff.comp hD
  have hDq := hDf.clm_apply contDiff_snd
  have f1C := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.contDiff.comp hDq
  have f1D := f1C.clm_apply contDiff_snd
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    (((contDiff_const (c := (1 / 2 : ℝ))).smul f1D).add contDiff_fst.snd)
theorem fQt {X : Type*} [TopologicalSpace X] {S : Set X}
    {DG : X → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {DV : X → E →L[ℝ] ℝ} {q : X → E}
    (hDG : ContinuousOn DG S) (hDV : ContinuousOn DV S) (hq : ContinuousOn q S) :
    ContinuousOn (fun s ↦ aQC (DG s) (DV s) (q s)) S := by
  have hDf := (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).continuous.comp_continuousOn hDG
  have hDq := hDf.clm_apply hq
  have f1C := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp_continuousOn hDq
  have f1D := f1C.clm_apply hq
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (((continuousOn_const (c := (1 / 2 : ℝ))).smul f1D).add hDV)
end Force
universe uM
variable {n : ℕ} {M : Type uM} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
noncomputable local instance : NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable def f1E {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
    (s : ℝ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  let v := Ring.inverse (aGl F T x (s, z.1)) z.2
  (v, aQC (aAB (ac9 F T x) (s, z.1))
    (aAB (ay9 F T x) (s, z.1)) v)
set_option maxHeartbeats 800000 in
theorem mjh {J : Set ℝ} (F : bY n M J)
    (jo : kD.{uM}) (T : ℝ) (x : M) {a b : ℝ}
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ interior J) :
    ContDiffOn ℝ ∞ (Function.uncurry (f1E F T x))
      (Icc a b ×ˢ ((extChartAt (𝓡 n) x).target ×ˢ univ)) := by
  let Ω := Icc a b ×ˢ ((extChartAt (𝓡 n) x).target ×ˢ
    (univ : Set (EuclideanSpace ℝ (Fin n))))
  let k := fun z : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ (z.1, z.2.1)
  have hk : ContDiffOn ℝ ∞ k Ω := contDiffOn_fst.prodMk contDiffOn_snd.fst
  have hmap : MapsTo k Ω (aVU F T x) :=
    fun z hz ↦ ⟨htime z.1 hz.1, hz.2.1⟩
  have hB := (iEM F T x).comp hk hmap
  have hv := hB.clm_apply contDiffOn_snd.snd
  have hDG := (fip (aTO F T x) _
    (bhO F T x)).comp hk hmap
  have hDV := (fip (aTO F T x) _
    (cKA F jo T x)).comp hk hmap
  have hQ := (fQu (E := EuclideanSpace ℝ (Fin n))).comp_contDiffOn
    ((hDG.prodMk hDV).prodMk hv)
  exact hv.prodMk hQ
set_option maxHeartbeats 1200000 in
theorem j1J {J : Set ℝ} (F : bY n M J)
    (jo : kD.{uM}) (T : ℝ) {a b : ℝ} (hab : a < b)
    (x : M) (γ : ℝ → M) (hγ : ContinuousOn γ (Icc a b))
    (hsrc : MapsTo γ (Icc a b) (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ interior J)
    (w : axc (EuclideanSpace ℝ (Fin n)) a b)
    (hw : ∀ s ∈ Icc a b, extChartAt (𝓡 n) x (γ s) =
      extChartAt (𝓡 n) x (γ a) + ∫ r in a..s, w r)
    (hmin : deB F T x a b γ w) :
    let u : ℝ → EuclideanSpace ℝ (Fin n) := extChartAt (𝓡 n) x ∘ γ
    ContDiffOn ℝ ∞ u (Icc a b) ∧ ∀ s ∈ Ioo a b,
      HasDerivAt (fun r ↦ aPc (ac9 F T x (r, u r)) (deriv u r))
        (aQC (aAB (ac9 F T x) (s, u s))
          (aAB (ay9 F T x) (s, u s)) (deriv u s)) s := by
  let e := extChartAt (𝓡 n) x
  let u : ℝ → EuclideanSpace ℝ (Fin n) := e ∘ γ
  let q := derivWithin u (Icc a b)
  have hreg : ContDiffOn ℝ 1 u (Icc a b) :=
    j2b F jo T hab x γ hγ hsrc htime w hw hmin
  have hq : ContinuousOn q (Icc a b) :=
    hreg.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by rfl)
  have hud (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt u (q s) (Icc a b) s :=
    ((hreg.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have hwq : (w : ℝ → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (Icc a b)] q := by
    filter_upwards [gKo hab.le u w hw,
      ae_restrict_mem measurableSet_Icc] with s hs hmem
    exact (hs.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab s hmem)).symm
  have aG9 : MapsTo γ (Icc a b) e.source := by
    simpa only [e, extChartAt_source] using hsrc
  have hpair : ContinuousOn (fun s ↦ (s, u s)) (Icc a b) :=
    continuousOn_id.prodMk hreg.continuousOn
  have hdom : MapsTo (fun s ↦ (s, u s)) (Icc a b) (aVU F T x) :=
    fun s hs ↦ ⟨htime s hs, e.map_source (aG9 hs)⟩
  let G := fun s ↦ ac9 F T x (s, u s)
  let DG := fun s ↦ aAB (ac9 F T x) (s, u s)
  let DV := fun s ↦ aAB (ay9 F T x) (s, u s)
  let P := fun s ↦ aPc (G s) (q s)
  let Q := fun s ↦ aQC (DG s) (DV s) (q s)
  have hG : ContinuousOn G (Icc a b) :=
    (bhO F T x).continuousOn.comp hpair hdom
  have hDG : ContinuousOn DG (Icc a b) :=
    (cT5 (aTO F T x) _
      (bhO F T x)).comp hpair hdom
  have hDV : ContinuousOn DV (Icc a b) :=
    (cT5 (aTO F T x) _
      (cKA F jo T x)).comp hpair hdom
  have hP : ContinuousOn P (Icc a b) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      (hG.clm_apply hq)
  have hQ : ContinuousOn Q (Icc a b) :=
    fQt hDG hDV hq
  have bLk : IntervalIntegrable P volume a b := hP.intervalIntegrable_of_Icc hab.le
  have bCh : IntervalIntegrable Q volume a b := hQ.intervalIntegrable_of_Icc hab.le
  have aaj : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b → (∫ s in a..b, deriv φ s • P s) =
        -(∫ s in a..b, φ s • Q s) := by
    intro φ hφ _ hsupp
    have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport
      (fun ha ↦ (lt_irrefl a) (hsupp ha).1)
    have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport
      (fun hb ↦ (lt_irrefl b) (hsupp hb).2)
    apply gAi P Q bLk bCh φ hφ
    intro z
    have a8G := iEN F jo T hab x γ hγ hsrc htime w hw hmin
      (fun s ↦ φ s • z) (fun s ↦ deriv φ s • z)
      (hφ.continuous.continuousOn.smul continuousOn_const)
      ((hφ.continuous_deriv (by simp)).continuousOn.smul continuousOn_const)
      (fun s _ ↦ ((hφ.differentiable (by simp)) s).hasDerivAt.smul_const z)
      (by simp only [hφa, zero_smul]) (by simp only [hφb, zero_smul])
    calc
      _ = ∫ s in a..b, DG s (φ s • z) (q s) (q s) / 2 +
          G s (q s) (deriv φ s • z) + DV s (φ s • z) := by
        apply intervalIntegral.integral_congr
        intro s hs
        dsimp only [P, Q]
        rw [dbM, dbN]
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      _ = ∫ s in a..b, DG s (φ s • z) (w s) (w s) / 2 +
          G s (w s) (deriv φ s • z) + DV s (φ s • z) := by
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc_of_le hab.le]
        filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hwq] with s hs
        rw [hs]
      _ = 0 := a8G
  obtain ⟨c, hc⟩ := eNe hab P Q bLk bCh aaj
  have hpc : ∀ s ∈ Icc a b, P s = c + ∫ r in a..s, Q r := by
    apply Measure.eqOn_Icc_of_ae_eq volume hab.ne hc hP
    have h := intervalIntegral.continuousOn_primitive_interval' bCh left_mem_uIcc
    rw [uIcc_of_le hab.le] at h
    exact continuousOn_const.add h
  have hca : c = P a := by
    simpa only [intervalIntegral.integral_same, add_zero] using (hpc a ⟨le_rfl, hab.le⟩).symm
  have ii7 (s : ℝ) (hs : s ∈ Icc a b) : P s = P a + ∫ r in a..s, Q r := by
    rw [hpc s hs, hca]
  obtain ⟨hPd, _⟩ := erq hab P Q hQ ii7
  have hinv (s : ℝ) (hs : s ∈ Icc a b) :
      Ring.inverse (aGl F T x (s, u s)) (P s) = q s :=
    cyC _ (f1F F T x (hdom hs)) (q s)
  have zW (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (fun r ↦ (u r, P r))
        (f1E F T x s (u s, P s)) (Icc a b) s := by
    simpa only [f1E, hinv s hs] using (hud s hs).prodMk (hPd s hs)
  have iD0 : MapsTo (fun s ↦ (u s, P s)) (Icc a b)
      ((extChartAt (𝓡 n) x).target ×ˢ univ) :=
    fun s hs ↦ ⟨(hdom hs).2, mem_univ _⟩
  have gIw := ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤)
    (mjh F jo T x htime) zW iD0
  refine ⟨gIw.fst, ?_⟩
  intro s hs
  have hqs : q s = deriv u s := derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  have heq : (fun r ↦ aPc (G r) (deriv u r)) =ᶠ[𝓝 s] P := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    dsimp only [P, q]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
  have hd := ((hPd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).congr_of_eventuallyEq heq
  simpa only [Q, hqs] using hd
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [ed5 : TopologicalSpace M]
  [ed6 : ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [ed7 : IsManifold (𝓡 n) ∞ M] [ed8 : ConnectedSpace M] [mT3 : T3Space M]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem miT {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (jo : kD.{u}) (hT : T ∈ J)
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (hτ₁ : 0 ≤ τ₁) (aj4 : τ₁ < τ₂) (hτ₂ : τ₂ ≤ iE) (p₁ p₂ : M)
    (p : ℕ → adA F T τ₁ τ₂)
    (hanti : Antitone (fun k ↦ ag4 F T τ₁ τ₂ (p k).curve))
    (hmin : Tendsto (fun k ↦ ag4 F T τ₁ τ₂ (p k).curve)
      atTop (𝓝 (sInf (cvE F T τ₁ τ₂ p₁ p₂))))
    (γ : ℝ → M) (hγ : Continuous γ)
    (hγa : γ (Real.sqrt τ₁) = p₁) (hγb : γ (Real.sqrt τ₂) = p₂)
    (hlim : letI : MetricSpace M := byY (F.metric T)
      TendstoUniformlyOn (fun k ↦ aB2 (p k).curve) γ atTop
        (Icc (Real.sqrt τ₁) (Real.sqrt τ₂))) :
    ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) := by
  letI : MetricSpace M := byY (F.metric T)
  letI : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 n)
  intro s hs
  obtain ⟨m, t, x, K, j, ht, hta, htb, hK, haj, hjs, hsj, hjb⟩ :=
    f0h
      (fun x : M ↦ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
      (fun x ↦ (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source)
      (fun y ↦ ⟨y, mem_chart_source _ y⟩) hs γ hγ
  obtain ⟨w, hw, hsum⟩ := @mhP n M ed5 ed6 ed7
    ed8 mT3 J F T iE τ₁ τ₂ jo ko acn hτ₁ aj4 hτ₂
    p₁ p₂ p hanti hmin γ hγ hlim m t ht hta htb x K hK
  have hsrc (i : Fin m) : MapsTo γ (Icc (t i.castSucc) (t i.succ))
      (chartAt (EuclideanSpace ℝ (Fin n)) (x i)).source :=
    fun r hr ↦ (hK i).2.2 (interior_subset ((hK i).2.1 (mem_image_of_mem γ hr)))
  have hsum' : (∑ i, a9q F T (x i) (t i.castSucc) (t i.succ) γ (w i)) ≤
      sInf (cvE F T τ₁ τ₂ (γ (t 0)) (γ (t (Fin.last m)))) := by
    simpa only [a9q, hta, htb, hγa, hγb] using hsum
  have hlocal : deB F T (x j) (t j.castSucc) (t j.succ) γ (w j) := by
    intro ξ hξ hξa hξb bQm v hv
    exact gMb jo hT ko acn hτ₁ aj4 hτ₂
      t ht hta htb γ hγ.continuousOn x hsrc w hw hsum' j ξ hξ hξa hξb bQm v hv
  have htime (r : ℝ) (hr : r ∈ Icc (t j.castSucc) (t j.succ)) :
      T - r ^ 2 ∈ interior J :=
    eyZ ko hτ₁ aj4 hτ₂
      ⟨haj.trans_le hr.1, hr.2.trans_lt hjb⟩
  have hreg := j2b F jo T (hjs.trans hsj) (x j) γ hγ.continuousOn
    (hsrc j) htime (w j) (hw j) hlocal
  exact (yX1 ⟨hjs, hsj⟩ (x j) γ (hsrc j) hreg).contMDiffWithinAt
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem qa7 {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (jo : kD.{u}) (hT : T ∈ J)
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (hτ₁ : 0 ≤ τ₁) (aj4 : τ₁ < τ₂) (hτ₂ : τ₂ ≤ iE) (p₁ p₂ : M) :
    ∃ p : adA F T τ₁ τ₂,
      p.curve τ₁ = p₁ ∧ p.curve τ₂ = p₂ ∧ aEx F T τ₁ τ₂ p := by
  letI : MetricSpace M := byY (F.metric T)
  letI : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 n)
  obtain ⟨p, γ, _, hanti, hmin, hγ, hγa, hγb, hlim⟩ :=
    @yX2 n M ed5 ed6 ed7 ed8 mT3
      J F T iE τ₁ τ₂ jo hT ko acn hτ₁ aj4 hτ₂ p₁ p₂
  have hreg := @miT n M ed5 ed6 ed7
    ed8 mT3 J F T iE τ₁ τ₂ jo hT ko acn hτ₁ aj4 hτ₂
    p₁ p₂ p hanti hmin γ hγ hγa hγb hlim
  obtain ⟨m, t, x, K, _, ht, hta, htb, hK, _⟩ :=
    foY
      (fun x : M ↦ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
      (fun x ↦ (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source)
      (fun y ↦ ⟨y, mem_chart_source _ y⟩) (Real.sqrt_lt_sqrt hτ₁ aj4).le γ hγ
      (fun k ↦ aB2 (p k).curve) hlim
  obtain ⟨w, hw, hsum⟩ := @mhP n M ed5 ed6 ed7
    ed8 mT3 J F T iE τ₁ τ₂ jo ko acn hτ₁ aj4 hτ₂
    p₁ p₂ p hanti hmin γ hγ hlim m t ht hta htb x K hK
  have hsrc (i : Fin m) : MapsTo γ (Icc (t i.castSucc) (t i.succ))
      (chartAt (EuclideanSpace ℝ (Fin n)) (x i)).source :=
    fun r hr ↦ (hK i).2.2 (interior_subset ((hK i).2.1 (mem_image_of_mem γ hr)))
  have a2v : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Ioo (t 0) (t (Fin.last m))) := by
    simpa only [hta, htb] using hreg
  obtain ⟨q, hqa, hqb, aKC, _, _⟩ := yXZ
    jo hT ko acn hτ₁ aj4 hτ₂ t ht hta htb γ hγ.continuousOn a2v
    p₁ p₂ hγa hγb x hsrc w hw hsum
  exact ⟨q, hqa, hqb, aKC⟩
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
section Derivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable local instance yXy : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance yXz : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance afqf : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance yXA : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem yXB (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    {u v : ℝ → E} {s : ℝ} {q a : E}
    {dG : (ℝ × E) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (hG : HasFDerivAt G dG (s, u s)) (hu : HasDerivAt u q s) (hv : HasDerivAt v a s)
    (z : E) :
    HasDerivAt (fun r ↦ G (r, u r) (v r) z)
      (dG (1, 0) (v s) z + dG (0, q) (v s) z + G (s, u s) a z) s := by
  have h := (((hG.comp_hasDerivAt s (HasDerivAt.prodMk (hasDerivAt_id s) hu)).clm_apply hv).clm_apply
    (hasDerivAt_const s z))
  have hsplit : ((1 : ℝ), q) = (1, 0) + (0, q) := by ext <;> simp
  simpa only [Function.comp_def, id_eq, hsplit, map_add, ContinuousLinearMap.add_apply,
    map_zero, add_zero, add_assoc] using h
end Derivative
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
noncomputable local instance yXC : NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance yXD : NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance yXE :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance yXF :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem a5H {J : Set ℝ} (F : bY n M J) (T : ℝ)
    {x y : M} (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (s : ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    ac9 F T x (s, extChartAt (𝓡 n) x y) v w =
      (F.metric (T - s ^ 2)).inner y (oX x v y) (oX x w y) := by
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by simpa only [extChartAt_source] using hy
  unfold ac9
  rw [(extChartAt (𝓡 n) x).left_inv hy']
  exact cCW _ hy v w
theorem iD1 (g : RiemannianMetric n M) {x y : M}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (v w : EuclideanSpace ℝ (Fin n)) :
    ContMDiffAt (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun p ↦ g.inner p (oX x v p) (oX x w p)) y := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  exact ((aXO x v y hy).contMDiffAt
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds hy)).inner_bundle
      ((aXO x w y hy).contMDiffAt
        ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds hy))
set_option maxHeartbeats 800000 in
theorem fpQ {J : Set ℝ} (F : bY n M J) (T : ℝ)
    {x y : M} (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    {s : ℝ} (ht : T - s ^ 2 ∈ interior J) (z v w : EuclideanSpace ℝ (Fin n)) :
    aAB (ac9 F T x) (s, extChartAt (𝓡 n) x y) z v w =
      mvfderiv (𝓡 n) (fun p ↦ (F.metric (T - s ^ 2)).inner p
        (oX x v p) (oX x w p)) y (oX x z y) := by
  let e := extChartAt (𝓡 n) x
  have hy' : y ∈ e.source := by simpa only [e, extChartAt_source] using hy
  have htarget : e y ∈ e.target := e.map_source hy'
  have hd := bPA (aTO F T x) _
    (bhO F T x) ⟨ht, htarget⟩
  have heval := (hd.clm_apply (hasFDerivAt_const v (e y))).clm_apply
    (hasFDerivAt_const w (e y))
  have eea := congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ A z) heval.fderiv
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at eea
  let f : M → ℝ := fun p ↦ (F.metric (T - s ^ 2)).inner p
    (oX x v p) (oX x w p)
  have heq : (fun q ↦ ac9 F T x (s, q) v w) =ᶠ[𝓝 (e y)] f ∘ e.symm := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds htarget] with q hq
    have hq' : e.symm q ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source := by
      simpa only [e, extChartAt_source] using e.map_target hq
    exact cCW (F.metric (T - s ^ 2)) hq' v w
  calc
    _ = fderiv ℝ (fun q ↦ ac9 F T x (s, q) v w) (e y) z := eea.symm
    _ = fderiv ℝ (f ∘ e.symm) (e y) z :=
      congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ A z) (heq.fderiv_eq (𝕜 := ℝ))
    _ = _ := dGg hy f
      ((iD1 _ hy v w).mdifferentiableAt (by simp)) z
theorem yXG {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) {t : ℝ} (ht : t ∈ interior J) (y : M) :
    ContMDiffAt (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (F.connection t).aF y := by
  have h := ((jo.azp n M J F) (t, y) ⟨interior_subset ht, mem_univ y⟩).contMDiffAt
    (prod_mem_nhds (mem_interior_iff_mem_nhds.mp ht) univ_mem)
  exact h.comp y (contMDiffAt_const.prodMk contMDiffAt_id)
set_option maxHeartbeats 800000 in
theorem f1l {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ)
    {x y : M} (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    {s : ℝ} (ht : T - s ^ 2 ∈ interior J) (w : EuclideanSpace ℝ (Fin n)) :
    aAB (ay9 F T x) (s, extChartAt (𝓡 n) x y) w =
      2 * s ^ 2 * mvfderiv (𝓡 n) (F.connection (T - s ^ 2)).aF y
        (oX x w y) := by
  let e := extChartAt (𝓡 n) x
  let f := (F.connection (T - s ^ 2)).aF
  have hy' : y ∈ e.source := by simpa only [e, extChartAt_source] using hy
  have htarget : e y ∈ e.target := e.map_source hy'
  have hf : ContMDiffAt (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f y :=
    yXG F jo ht y
  have hinv : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e.symm (e y) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x _ htarget).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds htarget)
  have hf' : ContMDiffAt (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f (e.symm (e y)) := by
    rwa [e.left_inv hy']
  have hc : DifferentiableAt ℝ (f ∘ e.symm) (e y) :=
    (hf'.comp (e y) hinv).contDiffAt.differentiableAt (by simp)
  have hd := bPA (aTO F T x) _
    (cKA F jo T x) ⟨ht, htarget⟩
  have heq := hd.unique (hc.hasFDerivAt.const_mul (2 * s ^ 2))
  have h := congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ A w) heq
  change aAB (ay9 F T x) (s, e y) w =
    2 * s ^ 2 * mvfderiv (𝓡 n) f y (oX x w y)
  calc
    _ = 2 * s ^ 2 * fderiv ℝ (f ∘ e.symm) (e y) w := by
      simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul] using h
    _ = _ := congrArg (fun a : ℝ ↦ 2 * s ^ 2 * a)
      (dGg hy f (hf.mdifferentiableAt (by simp)) w)
theorem yV6 {J : Set ℝ} (F : bY n M J) (T : ℝ)
    {x y : M} (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    {s : ℝ} (ht : T - s ^ 2 ∈ interior J) (v w : EuclideanSpace ℝ (Fin n)) :
    (F.metric (T - s ^ 2)).inner y
      ((F.connection (T - s ^ 2)).connection (oX x v) y (oX x v y))
      (oX x w y) =
      aAB (ac9 F T x) (s, extChartAt (𝓡 n) x y) v v w -
        aAB (ac9 F T x) (s, extChartAt (𝓡 n) x y) w v v / 2 := by
  rw [fpQ F T hy ht, fpQ F T hy ht,
    qbs _ _ hy]
  ring
set_option maxHeartbeats 800000 in
theorem yV5 {J : Set ℝ} (F : bY n M J) (T : ℝ)
    {x y : M} (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    {s : ℝ} (ht : T - s ^ 2 ∈ interior J) {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {q a : EuclideanSpace ℝ (Fin n)} (hu : HasDerivAt u q s)
    (hq : HasDerivAt (deriv u) a s) (hus : u s = extChartAt (𝓡 n) x y)
    (w : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun r ↦ ac9 F T x (r, u r) (deriv u r) w)
      (4 * s * (F.connection (T - s ^ 2)).e4 y (oX x q y) (oX x w y) +
        aAB (ac9 F T x) (s, extChartAt (𝓡 n) x y) q q w +
        ac9 F T x (s, extChartAt (𝓡 n) x y) a w) s := by
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by simpa only [extChartAt_source] using hy
  have hdom : (s, u s) ∈ aVU F T x := by
    rw [hus]
    exact ⟨ht, (extChartAt (𝓡 n) x).map_source hy'⟩
  have hG := (((bhO F T x) (s, u s) hdom).contDiffAt
    ((aTO F T x).mem_nhds hdom)).differentiableAt (by simp)
  let dG := fderiv ℝ (ac9 F T x) (s, u s)
  have hdG : HasFDerivAt (ac9 F T x) dG (s, u s) := hG.hasFDerivAt
  have aak := yXB (ac9 F T x) hdG hu hq w
  have htime : HasDerivAt (fun r ↦ ac9 F T x (r, u s) q w)
      (dG (1, 0) q w) s := by
    have h := (((hdG.comp_hasDerivAt s
      (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s (u s)))).clm_apply
        (hasDerivAt_const s q)).clm_apply (hasDerivAt_const s w))
    simpa only [Function.comp_def, id_eq, map_zero, add_zero, ContinuousLinearMap.add_apply] using h
  have aI4 := gMc F T hy ht q w
  rw [← hus] at aI4
  have heq := htime.unique aI4
  have oD : dG (0, q) q w = aAB (ac9 F T x) (s, u s) q q w := rfl
  simpa only [hu.deriv, heq, oD, hus] using aak
end PoincareMT.acL
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
noncomputable def bUr (G : alj F T iE p)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (aym G τ).source.indicator (bQo G τ) x
theorem gMz (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ bUr G τ x := by
  classical
  by_cases hx : x ∈ (aym G τ).source
  · simpa only [bUr, indicator_of_mem hx] using
      mjZ G hτ x
  · simp only [bUr, indicator_of_notMem hx, le_refl]
theorem y3U
    (G : alj F T iE p) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    ContinuousOn (bQo G τ) (aym G τ).source :=
  (mjF G hτ hmax).continuousOn
theorem qeh
    (G : alj F T iE p) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    Measurable (bUr G τ) := by
  classical
  exact (y3U G hτ hmax).measurable_piecewise
    continuousOn_const (aym G τ).open_source.measurableSet
theorem y3V
    (G : alj F T iE p) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), x ∈ (aym G τ).source := by
  obtain ⟨δ, hδ, _, hcover⟩ := G.qei ‖x‖ (norm_nonneg _)
  filter_upwards [Ioo_mem_nhdsGT hδ] with τ hτ
  rw [dGi]
  exact hcover (apY (F.metric T) p x)
    (by rw [meJ]) τ hτ.1 hτ.2
theorem y3W
    (G : alj F T iE p) (x : EuclideanSpace ℝ (Fin n)) :
    (fun τ ↦ bUr G τ x) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun τ ↦ bQo G τ x) := by
  filter_upwards [y3V G x] with τ hτ
  exact indicator_of_mem hτ _
variable [ConnectedSpace M]
theorem y3X
    (ko : Icc (T - iE) T ⊆ J) (hL : an6 F T iE)
    (akk : aKl F T iE)
    (G : alj F T iE p) (x : EuclideanSpace ℝ (Fin n)) :
    AntitoneOn (fun τ ↦ bUr G τ x) (Ioo 0 iE) := by
  classical
  intro a ha b hb hab
  by_cases hx : x ∈ (aym G b).source
  · have hreg : (apY (F.metric T) p x, b) ∈
        G.toapa.ahS := by
      rwa [dGi] at hx
    have iFb := G.fpq _ b hreg a ha.1 hab
    have hxa : x ∈ (aym G a).source := by
      rwa [dGi]
    simp only [bUr, indicator_of_mem hx, indicator_of_mem hxa]
    exact mj0 ko hL akk G x iFb hreg hab
  · simpa only [bUr, indicator_of_notMem hx] using
      gMz G ha.1 x
end PoincareMT.abG
end
section
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [ConnectedSpace M] [T3Space M] [MeasurableSpace M] [BorelSpace M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ}
noncomputable local instance afrF : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afrG : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option backward.isDefEq.respectTransparency false in
theorem y3h
    (hL : an6 F T iE) (akk : aKl F T iE)
    (p q₀ : M) (R : fpl F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    let e := extChartAt (𝓡 n) q₀
    let B := axQ (F.metric (T - τ)) e.symm
    let ρ := asc (F.metric (T - τ)) e.symm
    let u := fun y ↦ aat F T p (e.symm y) τ
    let H := fun q ↦ -deriv (fun s ↦ aat F T p q s) τ +
      ((n : ℝ) / 2 - aat F T p q τ) / τ
    ∃ r K S A : ℝ, 0 < r ∧ 0 ≤ K ∧ 0 ≤ S ∧ 0 ≤ A ∧
      ball (e q₀) (4 * r) ⊆ e.target ∧
      ConcaveOn ℝ (ball (e q₀) (4 * r)) (fun y ↦ u y - K * ‖y‖ ^ 2 / 2) ∧
      (∀ y ∈ ball (e q₀) (4 * r), ‖fderiv ℝ B y‖ ≤ S ∧ ‖(B y).inverse‖ ≤ S ∧
        ρ y ≤ S ∧ ‖fderiv ℝ ρ y‖ ≤ S) ∧
      (∀ y ∈ ball (e q₀) (4 * r), (e.symm y, τ) ∈ R.ahS → |H (e.symm y)| ≤ A) := by
  let e := extChartAt (𝓡 n) q₀
  let u := fun y ↦ aat F T p (e.symm y) τ
  obtain ⟨r₀, hr₀, htarget, K, hK, aUd⟩ :=
    y0Y hL akk p q₀ hτ hmax
  obtain ⟨S, hS, d7⟩ := y3l (F.metric (T - τ)) q₀
  obtain ⟨N, hN, hqN, _, C, hC, hderiv⟩ :=
    R.qc2 (q₀, τ) ⟨mem_univ _, hτ, hmax⟩
  have hN' : ∀ᶠ y in 𝓝 (e q₀), (e.symm y, τ) ∈ N := by
    have ht := (continuousAt_extChartAt_symm (I := 𝓡 n) q₀).prodMk
      (continuousAt_const (y := τ))
    exact ht (hN.mem_nhds (by simpa only [e, extChartAt_to_inv] using hqN))
  have hu : Continuous (fun q ↦ aat F T p q τ) :=
    R.continuous.comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ ↦ ⟨mem_univ _, hτ, hmax⟩)
  have huc : ContinuousAt u (e q₀) :=
    hu.continuousAt.comp (continuousAt_extChartAt_symm (I := 𝓡 n) q₀)
  let L := |u (e q₀)| + 1
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  have hub : ∀ᶠ y in 𝓝 (e q₀), |u y| < L := huc.abs (eventually_lt_nhds (lt_add_one _))
  have iJ : ∀ᶠ y in 𝓝 (e q₀), y ∈ ball (e q₀) r₀ ∧
      (y ∈ e.target ∧
        ‖fderiv ℝ (axQ (F.metric (T - τ)) e.symm) y‖ ≤ S ∧
        ‖(axQ (F.metric (T - τ)) e.symm y).inverse‖ ≤ S ∧
        asc (F.metric (T - τ)) e.symm y ≤ S ∧
        ‖fderiv ℝ (asc (F.metric (T - τ)) e.symm) y‖ ≤ S) ∧
      (e.symm y, τ) ∈ N ∧ |u y| < L := by
    filter_upwards [ball_mem_nhds (e q₀) hr₀, d7, hN', hub] with y hy hm hn hl
    exact ⟨hy, hm, hn, hl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp iJ
  let r := δ / 4
  have h4r : 4 * r = δ := by dsimp only [r]; ring
  let A := C + ((n : ℝ) / 2 + L) / τ
  refine ⟨r, K, S, A, by dsimp only [r]; positivity, hK, hS,
    by dsimp only [A]; positivity, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [h4r] at hy
    exact (hball hy).2.1.1
  · apply aUd.subset _ (convex_ball _ _)
    intro y hy
    rw [h4r] at hy
    exact (hball hy).1
  · intro y hy
    rw [h4r] at hy
    exact (hball hy).2.1.2
  · intro y hy hreg
    rw [h4r] at hy
    obtain ⟨_, _, hyN, hyL⟩ := hball hy
    have hd := (hderiv (e.symm y, τ) ⟨hyN, hreg⟩).1
    have hval : |(n : ℝ) / 2 - u y| ≤ (n : ℝ) / 2 + L :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / 2)]; linarith)
    calc
      _ ≤ |deriv (fun s ↦ aat F T p (e.symm y) s) τ| +
          |((n : ℝ) / 2 - u y) / τ| := by
        simpa only [abs_neg] using abs_add_le
          (-deriv (fun s ↦ aat F T p (e.symm y) s) τ)
          (((n : ℝ) / 2 - u y) / τ)
      _ ≤ C + ((n : ℝ) / 2 + L) / τ := by
        rw [abs_div, abs_of_pos hτ]
        exact add_le_add hd (div_le_div_of_nonneg_right hval hτ.le)
end PoincareMT.abG
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT
theorem vws (n : ℕ)
    (eWT : aaM.{u} n) :
    avd.{u} n := by
  refine {
    rescale := ?_
    bkE := ?_
    yKW := ?_
    a4h := ?_
    yKX := ?_ }
  · intro X _ A R Q hQ a
    exact ⟨aNR.yKY eWT R Q hQ a⟩
  · intro M N _ _ _ _ _ _ _ _ _ _ _ _ g h f Q hQ hf
    exact Homothety.b4U g h f Q hQ hf
  · intro M N _ _ _ _ _ _ _ _ _ _ _ _ g h f Q hQ hf
    exact Homothety.b4U g h f Q hQ hf
  · intro M _ _ _ _ _ I F Q hQ a
    exact aNR.fNN I F Q hQ a
  · intro M _ _ _ _ I F Q hQ a R source target
    exact aNR.yKZ F Q hQ a R source target
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {X : (x : M) → TangentSpace (𝓡 n) x}
theorem qhz
    (hX : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X))
    (abP : ∀ (x : M) (A : ℝ), 0 < A → ∃ K : Set M, IsCompact K ∧
      ∀ a, 0 < a → a ≤ A → ∀ γ : ℝ → M, γ 0 = x →
        ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Ioo (-a) a) →
        IsMIntegralCurveOn (I := 𝓡 n) γ X (Ioo (-a) a) →
        ∀ t ∈ Ioo (-a) a, γ t ∈ K)
    (x : M) (A : ℝ) :
    ∃ (V : Set M) (Φ : ℝ × M → M), IsOpen V ∧ x ∈ V ∧
      cKH X V (Ioo (-A) A) Φ ∧ ∀ y ∈ V, Φ (0, y) = y := by
  let S : Set ℝ := {a | 0 < a ∧ ∃ (V : Set M) (Φ : ℝ × M → M),
    IsOpen V ∧ x ∈ V ∧ cKH X V (Ioo (-a) a) Φ ∧
      ∀ y ∈ V, Φ (0, y) = y}
  obtain ⟨V₀, ε, Φ₀, hV₀, hxV₀, hε, hs₀, hi₀, hd₀⟩ := dNi hX x
  have hεS : ε ∈ S := ⟨hε, V₀, Φ₀, hV₀, hxV₀, ⟨hs₀, hd₀⟩, hi₀⟩
  have hSne : S.Nonempty := ⟨ε, hεS⟩
  have aFo : ¬ BddAbove S := by
    intro hbounded
    let B := sSup S
    have hεB : ε ≤ B := le_csSup hbounded hεS
    have hB : 0 < B := hε.trans_le hεB
    obtain ⟨K, hK, kFG⟩ := abP x (B + 1) (by linarith)
    obtain ⟨δ₀, hδ₀, zc7⟩ := zc6 hX hK
    let δ := min δ₀ B
    have hδ : 0 < δ := lt_min hδ₀ hB
    have hδB : δ ≤ B := min_le_right _ _
    have hlocal : ∀ y ∈ K, ∃ (W : Set M) (Ψ : ℝ × M → M),
        IsOpen W ∧ y ∈ W ∧ cKH X W (Ioo (-δ) δ) Ψ ∧
          ∀ z ∈ W, Ψ (0, z) = z := by
      intro y hy
      obtain ⟨W, Ψ, hW, hyW, hΨ, hi⟩ := zc7 y hy
      exact ⟨W, Ψ, hW, hyW, hΨ.mono subset_rfl
        (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)), hi⟩
    obtain ⟨a, haS, iJ⟩ := Real.add_neg_lt_sSup hSne (ε := -(δ / 2)) (by linarith)
    have haB : a ≤ B := le_csSup hbounded haS
    obtain ⟨ha, V, Φ, hV, hxV, hΦ, hiΦ⟩ := haS
    let s := B - δ / 2
    let R := B + δ / 2
    have hs : 0 < s := by dsimp [s]; linarith
    have hsa : s < a := by simpa only [s, sub_eq_add_neg] using iJ
    have hsI : s ∈ Ioo (-a) a := ⟨by linarith, hsa⟩
    have mmk : -s ∈ Ioo (-a) a := ⟨by linarith, by linarith⟩
    have fCk : ∀ t ∈ Ioo (-a) a, Φ (t, x) ∈ K :=
      kFG a ha (by linarith) (fun t => Φ (t, x)) (hiΦ x hxV)
        (hΦ.kFF hxV) (hΦ.orbit x hxV)
    obtain ⟨Wl, Ψl, hWl, kFH, hΨl, hil⟩ := hlocal _ (fCk (-s) mmk)
    obtain ⟨Wr, Ψr, hWr, kFI, hΨr, hir⟩ := hlocal _ (fCk s hsI)
    let Vl := V ∩ (fun y => Φ (-s, y)) ⁻¹' Wl
    let Vr := V ∩ (fun y => Φ (s, y)) ⁻¹' Wr
    let W := Vl ∩ Vr
    obtain ⟨hVl, hleft⟩ := hΦ.restart hV hWl mmk hΨl
    obtain ⟨hVr, hright⟩ := hΦ.restart hV hWr hsI hΨr
    have hW : IsOpen W := hVl.inter hVr
    have hxW : x ∈ W := ⟨⟨hxV, kFH⟩, ⟨hxV, kFI⟩⟩
    have hWV : W ⊆ V := fun _ hy => hy.1.1
    have hX₁ := hX.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    obtain ⟨Θ, hΘ, heΘ, _⟩ := (hΦ.mono hWV subset_rfl).glue hX₁ hW
      (hleft.mono inter_subset_left subset_rfl)
      (show -s ∈ Ioo (-a) a ∩ Ioo (-s - δ) (-s + δ) from
        ⟨mmk, ⟨by linarith, by linarith⟩⟩)
      (fun y hy => by simpa only [sub_self] using (hil _ hy.1.2).symm)
    have cqG : Ioo (-R) a ⊆ Ioo (-a) a ∪ Ioo (-s - δ) (-s + δ) := by
      intro t ht
      by_cases hlo : -a < t
      · exact Or.inl ⟨hlo, ht.2⟩
      · right
        dsimp [R, s] at *
        constructor <;> linarith [ht.1, ht.2]
    have hsL : s ∈ Ioo (-R) a := ⟨by dsimp [R]; linarith, hsa⟩
    obtain ⟨Ξ, hΞ, heΞ, _⟩ := (hΘ.mono subset_rfl cqG).glue hX₁ hW
      (hright.mono inter_subset_right subset_rfl)
      (show s ∈ Ioo (-R) a ∩ Ioo (s - δ) (s + δ) from
        ⟨hsL, ⟨by linarith, by linarith⟩⟩)
      (fun y hy => (heΘ ⟨hsI, hy⟩).trans (by
        simpa only [sub_self] using (hir _ hy.2.2).symm))
    have bZt : Ioo (-R) R ⊆ Ioo (-R) a ∪ Ioo (s - δ) (s + δ) := by
      intro t ht
      by_cases hhi : t < a
      · exact Or.inl ⟨ht.1, hhi⟩
      · right
        dsimp [R, s] at *
        constructor <;> linarith [ht.1, ht.2]
    have hRS : R ∈ S := by
      refine ⟨by dsimp [R]; positivity, W, Ξ, hW, hxW, hΞ.mono subset_rfl bZt, ?_⟩
      intro y hy
      exact (heΞ ⟨⟨by dsimp [R]; linarith, ha⟩, hy⟩).trans
        ((heΘ ⟨⟨by linarith, ha⟩, hy⟩).trans (hiΦ y (hWV hy)))
    have hRB := le_csSup hbounded hRS
    dsimp [R] at hRB
    linarith
  obtain ⟨a, haS, hAa⟩ := not_bddAbove_iff.mp aFo A
  obtain ⟨_, V, Φ, hV, hxV, hΦ, hi⟩ := haS
  exact ⟨V, Φ, hV, hxV, hΦ.mono subset_rfl
    (Ioo_subset_Ioo (neg_le_neg hAa.le) hAa.le), hi⟩
theorem qhA
    (hX : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X))
    (abP : ∀ (x : M) (A : ℝ), 0 < A → ∃ K : Set M, IsCompact K ∧
      ∀ a, 0 < a → a ≤ A → ∀ γ : ℝ → M, γ 0 = x →
        ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Ioo (-a) a) →
        IsMIntegralCurveOn (I := 𝓡 n) γ X (Ioo (-a) a) →
        ∀ t ∈ Ioo (-a) a, γ t ∈ K) :
    ∃ Φ : ℝ → M → M,
      (∀ x, Φ 0 x = x) ∧ (∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x) X) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ) := by
  classical
  have hX₁ := hX.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hex (x : M) : ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve (I := 𝓡 n) γ X := by
    apply (exists_isMIntegralCurve_iff_exists_isMIntegralCurveOn_Ioo hX₁ x).mpr
    intro A
    obtain ⟨V, Ψ, _, hxV, hΨ, hi⟩ := qhz hX abP x A
    exact ⟨fun t => Ψ (t, x), hi x hxV, hΨ.orbit x hxV⟩
  choose γ hi hγ using hex
  let Φ : ℝ → M → M := fun t x => γ x t
  refine ⟨Φ, hi, hγ, ?_, ?_⟩
  · intro s t x
    have he := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hX₁
      ((hγ x).comp_add t) (hγ (γ x t)) (by simp only [Function.comp_apply, zero_add, hi])
    exact congrFun he s
  · rintro ⟨t, x⟩
    let A := |t| + 1
    have hA : 0 < A := by dsimp [A]; positivity
    have htA : t ∈ Ioo (-A) A := abs_lt.mp (by dsimp [A]; linarith)
    obtain ⟨V, Ψ, hV, hxV, hΨ, hiΨ⟩ :=
      qhz hX abP x A
    have he : EqOn (Function.uncurry Φ) Ψ (Ioo (-A) A ×ˢ V) := by
      rintro ⟨r, y⟩ ⟨hr, hy⟩
      exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
        (show (0 : ℝ) ∈ Ioo (-A) A from ⟨by linarith, hA⟩) hX₁
        ((hγ y).isMIntegralCurveOn _) (hΨ.orbit y hy) ((hi y).trans (hiΨ y hy).symm) hr
    have hev : Function.uncurry Φ =ᶠ[𝓝 (t, x)] Ψ :=
      Filter.Eventually.mono ((isOpen_Ioo.prod hV).mem_nhds ⟨htA, hxV⟩) (fun _ hp => he hp)
    exact (hΨ.smooth.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨htA, hxV⟩)).congr_of_eventuallyEq hev
end Poincare.Manifold
end
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g h : RiemannianMetric 3 M}
theorem bDC.qiX
    {c : ℝ} (E : bDC g h c) (hc : 0 < c)
    (D : aO g) (D' : aO h)
    (hg : aC7 g D) :
    aC7 h D' := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨k, hk, aeV⟩ := hg
  refine ⟨k / c, div_pos hk hc, fun x u v hu hv huv => ?_⟩
  let U := mfderiv (𝓡 3) (𝓡 3) E.map x u
  let V := mfderiv (𝓡 3) (𝓡 3) E.map x v
  have hu' : c * g.inner (E.map x) U U = 1 := (E.inner_eq x u u).symm.trans hu
  have hv' : c * g.inner (E.map x) V V = 1 := (E.inner_eq x v v).symm.trans hv
  have huv' : c * g.inner (E.map x) U V = 0 := (E.inner_eq x u v).symm.trans huv
  have hs : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
  have hi (a b : TangentSpace (𝓡 3) (E.map x)) :
      g.inner (E.map x) (Real.sqrt c • a) (Real.sqrt c • b) =
        c * g.inner (E.map x) a b := by
    change inner ℝ (Real.sqrt c • a) (Real.sqrt c • b) = c * inner ℝ a b
    rw [real_inner_smul_left, real_inner_smul_right]
    rw [← mul_assoc, hs]
  have hsec := aeV (E.map x) (Real.sqrt c • U) (Real.sqrt c • V)
    ((hi U U).trans hu') ((hi V V).trans hv') ((hi U V).trans huv')
  have kq := D'.bdj
    (asA g D c hc) isOpen_univ E.map.contMDiff.contMDiffOn
    (fun y _ a b => E.inner_eq y a b) (Set.mem_univ x) u v u v
  rw [c7x] at kq
  have jg : D.jW (E.map x)
      (Real.sqrt c • U) (Real.sqrt c • V) (Real.sqrt c • U) (Real.sqrt c • V) =
      c ^ 2 * D.jW (E.map x) U V U V := by
    simp only [aO.bnX,
      aO.bxr, aO.bN8,
      aO.bst]
    calc
      _ = (Real.sqrt c * Real.sqrt c) ^ 2 * D.jW (E.map x) U V U V := by ring
      _ = _ := by rw [hs]
  have hk' : c ^ 2 * D.jW (E.map x) U V U V = k := by
    simpa only [aO.oH, hi, hu', hv', huv',
      one_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, div_one, jg] using hsec
  rw [aO.oH, hu, hv, huv]
  simp only [one_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, div_one]
  apply (eq_div_iff hc.ne').mpr
  change D'.jW x u v u v * c = k
  change D'.jW x u v u v = c * D.jW (E.map x) U V U V at kq
  rw [kq]
  nlinarith only [hk']
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT
section lUd
variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem aO.eQn
    (D : aO g) (D' : aO h)
    (hD' : D'.adt)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : TangentSpace (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) : D.z6 x = D'.z6 (f x) := by
  let e : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) (f x) :=
    LinearEquiv.ofBijective (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
      (g.aXJ h x (fun a b => (d7 x hx a b).symm))
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let e' := e.isometryOfInner (fun a b => (d7 x hx a b).symm)
  obtain ⟨A, hA⟩ := hD'.2.1.1 (f x)
  have hinv := nY9 A e'
    (g.orthonormalBasis x) (h.orthonormalBasis (f x))
  have hs {ι : Type} [Fintype ι] (v : ι → TangentSpace (𝓡 n) (f x)) :
      (∑ a : Fin 2 → ι, (A (fun i => v (a i))) ^ 2) =
        ∑ i, ∑ j, (D'.e4 (f x) (v i) (v j)) ^ 2 := by
    rw [Fintype.sum_equiv (finTwoArrowEquiv ι)
      (fun a => (A (fun i => v (a i))) ^ 2)
      (fun p => (D'.e4 (f x) (v p.1) (v p.2)) ^ 2) (fun a => ?_),
      Fintype.sum_prod_type]
    rw [← hA]
    rfl
  rw [hs (fun i => e' (g.orthonormalBasis x i)), hs (h.orthonormalBasis (f x))] at hinv
  change D.z6 x = _
  rw [aO.z6]
  simp_rw [D.bgB D' hU hf d7 hx]
  exact hinv
end lUd
section Scaling
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
private def j4c {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => L u * L v)
    (by intros; simp [add_mul]) (by intros; simp [mul_assoc])
    (by intros; simp [mul_add]) (by intros; simp [mul_left_comm])
theorem pdM (g : RiemannianMetric n M) (D : aO g)
    (hD : D.adt) (c : ℝ) (hc : 0 < c) (x : M) :
    (asA g D c hc).z6 x = c⁻¹ ^ 2 * D.z6 x := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨A, hA⟩ := hD.2.1.1 x
  let B := c8T A
  have hB (u v : TangentSpace (𝓡 n) x) : B u v = D.e4 x u v := by
    exact (hA ![u,v]).symm
  let b := g.orthonormalBasis x
  let e := (ac3 g c hc).orthonormalBasis x
  have hrow (u : TangentSpace (𝓡 n) x) :
      (∑ i, (B u (e i)) ^ 2) = c⁻¹ * ∑ i, (B u (b i)) ^ 2 := by
    simpa only [j4c, LinearMap.mk₂_apply, ← pow_two] using
      gl0 g c hc x (j4c (B u))
  have hcol (v : TangentSpace (𝓡 n) x) :
      (∑ i, (B (e i) v) ^ 2) = c⁻¹ * ∑ i, (B (b i) v) ^ 2 := by
    simpa only [j4c, LinearMap.mk₂_apply, LinearMap.flip_apply,
      ← pow_two] using
      gl0 g c hc x (j4c (B.flip v))
  simp only [aO.z6, dj1, ← hB]
  change (∑ i, ∑ j, (B (e i) (e j)) ^ 2) = c⁻¹ ^ 2 * ∑ i, ∑ j, (B (b i) (b j)) ^ 2
  simp_rw [hrow, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hcol, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring
end Scaling
section Homothety
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g h : RiemannianMetric n M} {c : ℝ}
theorem bDC.z6 (hC : kD.{u})
    (E : bDC g h c) (hc : 0 < c)
    (D : aO g) (D' : aO h) (x : M) :
    D'.z6 x = c⁻¹ ^ 2 * D.z6 (E.map x) := by
  rw [← pdM g D (hC.acO n M g D) c hc]
  exact D'.eQn
    (asA g D c hc)
    (hC.acO n M (ac3 g c hc) (asA g D c hc))
    isOpen_univ E.map.contMDiff.contMDiffOn
    (fun y _ u v => E.inner_eq y u v) (Set.mem_univ x)
theorem bDC.qjF (hC : kD.{u})
    (E : bDC g h c) (hc : 0 < c)
    (D : aO g) (D' : aO h) (x : M) :
    D'.z6 x / D'.aF x ^ 2 =
      D.z6 (E.map x) / D.aF (E.map x) ^ 2 := by
  rw [E.z6 hC hc D D', E.aF hc D D', mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hc.ne'))]
theorem bDC.zjs
    (E : bDC g h c) (hc : 0 < c)
    (D : aO g) (D' : aO h)
    (m5 : ∀ x : M, ∀ v : TangentSpace (𝓡 n) x, v ≠ 0 → 0 < D.e4 x v v)
    (x : M) (v : TangentSpace (𝓡 n) x) (hv : v ≠ 0) : 0 < D'.e4 x v v := by
  have hinj := h.aXJ (ac3 g c hc) x
    (fun a b => (E.inner_eq x a b).symm)
  have hv' : mfderiv (𝓡 n) (𝓡 n) E.map x v ≠ 0 := by
    intro hz
    apply hv
    apply hinj.1
    exact hz.trans (map_zero _).symm
  rw [D'.bgB (asA g D c hc)
    isOpen_univ E.map.contMDiff.contMDiffOn (fun y _ a b => E.inner_eq y a b)
    (Set.mem_univ x), dj1]
  exact m5 _ _ hv'
end Homothety
section zjx
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
  {S : akq n M}
theorem apL.qjD
    (G : apL S) (hR : ∀ x : M, 0 < S.connection.aF x)
    {t : ℝ} (ht : t < 0) (x : M) : 0 < (G.flow.connection t).aF x := by
  obtain ⟨E⟩ := G.ccu t ht
  rw [E.aF (abs_pos.mpr ht.ne) S.connection (G.flow.connection t)]
  exact mul_pos (inv_pos.mpr (abs_pos.mpr ht.ne)) (hR _)
theorem apL.zjt
    [CompactSpace M] (hC : kD.{u}) (G : apL S)
    (hR : ∀ x : M, 0 < S.connection.aF x) {t : ℝ} (ht : t < 0) :
    ∃ x : M,
      (∀ s : ℝ, s < 0 → ∀ y : M,
        (G.flow.connection s).z6 y / (G.flow.connection s).aF y ^ 2 ≤
          (G.flow.connection t).z6 x / (G.flow.connection t).aF x ^ 2) ∧
      deriv (fun s => (G.flow.connection s).z6 x /
        (G.flow.connection s).aF x ^ 2) t = 0 := by
  let q := fun y => S.connection.z6 y / S.connection.aF y ^ 2
  have hD := hC.acO n M S.metric S.connection
  have hq : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q :=
    (bY.eUM S.connection hD).div₀
      (hD.atH.pow 2) (fun y => pow_ne_zero _ (hR y).ne')
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hq.continuous.continuousOn
  obtain ⟨E⟩ := G.ccu t ht
  let x := E.map.symm p
  have hx : (G.flow.connection t).z6 x /
      (G.flow.connection t).aF x ^ 2 = q p := by
    rw [E.qjF hC (abs_pos.mpr ht.ne) S.connection (G.flow.connection t)]
    simp only [x, Diffeomorph.apply_symm_apply]
    rfl
  have hmax (s : ℝ) (hs : s < 0) (y : M) :
      (G.flow.connection s).z6 y / (G.flow.connection s).aF y ^ 2 ≤
        (G.flow.connection t).z6 x / (G.flow.connection t).aF x ^ 2 := by
    obtain ⟨E'⟩ := G.ccu s hs
    rw [hx, E'.qjF hC (abs_pos.mpr hs.ne) S.connection (G.flow.connection s)]
    exact hp (Set.mem_univ (E'.map y))
  refine ⟨x, hmax, ?_⟩
  apply IsLocalMax.deriv_eq_zero
  filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
  exact hmax s hs x
end zjx
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
namespace aO
variable {g : RiemannianMetric n M}
theorem zi9 (D : aO g)
    {x : M} (hR : 0 < D.aF x) : 0 < D.z6 x := by
  classical
  let b := g.orthonormalBasis x
  have htrace : (∑ _i : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)), (0 : ℝ)) <
      ∑ i, D.e4 x (b i) (b i) := by
    simpa only [Finset.sum_const_zero, aF, b] using hR
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt htrace
  have hs : (D.e4 x (b i) (b i)) ^ 2 ≤ D.z6 x :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (D.e4 x (b i) (b j)))
      (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun k _ =>
        sq_nonneg (D.e4 x (b j) (b k))) (Finset.mem_univ i))
  exact (sq_pos_of_pos hi).trans_le hs
theorem zja (D : aO g)
    (hD : D.adt) (hR : ∀ y : M, 0 < D.aF y)
    {x : M}
    (aqb : D.gradient (fun y => D.z6 y / D.aF y ^ 2) x = 0) :
    D.z6 x / D.aF x ^ 2 *
        g.inner x (D.gradient D.aF x) (D.gradient D.aF x) ≤
      ∑ k, ∑ i, ∑ j,
        (D.j7 D.v9 x
          ![g.orthonormalBasis x k, g.orthonormalBasis x i, g.orthonormalBasis x j]) ^ 2 := by
  let q := fun y => D.z6 y / D.aF y ^ 2
  have hRs := hD.atH
  have hSs := bY.eUM D hD
  have hqs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q :=
    hSs.div₀ (hRs.pow 2) (fun y => pow_ne_zero _ (hR y).ne')
  have hprod : (fun y => q y * (D.aF y * D.aF y)) =
      D.z6 := by
    funext y
    simpa only [q, pow_two] using
      div_mul_cancel₀ (D.z6 y) (pow_ne_zero 2 (hR y).ne')
  have oR := D.biq ((hqs x).mdifferentiableAt (by simp))
    (((hRs x).mul (hRs x)).mdifferentiableAt (by simp))
  simp only [Pi.mul_apply, Pi.mul_def] at oR
  rw [hprod, D.biq ((hRs x).mdifferentiableAt (by simp))
    ((hRs x).mdifferentiableAt (by simp)), aqb, smul_zero, add_zero] at oR
  have hnorm : g.inner x (D.gradient D.z6 x) (D.gradient D.z6 x) =
      (2 * q x * D.aF x) ^ 2 *
        g.inner x (D.gradient D.aF x) (D.gradient D.aF x) := by
    rw [oR]
    simp only [smul_add, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  have hpair : g.aHk D.v9 D.v9 = D.z6 := by
    funext y
    simp only [RiemannianMetric.aHk, z6, v9,
      Matrix.cons_val_zero, Matrix.cons_val_one, pow_two]
  have hk := D.jkz hD.2.1 x
  dsimp only at hk
  rw [hpair, hnorm] at hk
  simp only [RiemannianMetric.aZr, ← pow_two] at hk
  have hS := D.zi9 (hR x)
  apply (mul_le_mul_iff_right₀ (show 0 < 4 * D.z6 x from
    mul_pos (by norm_num) hS)).mp
  apply le_of_eq_of_le ?_ hk
  dsimp only [q]
  field_simp [(hR x).ne']
  ring
end aO
namespace bY
theorem zjb
    (hC : kD.{u}) {J : Set ℝ} (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J)
    (hR : ∀ y : M, 0 < (F.connection t).aF y) {x : M}
    (hmax : IsLocalMax (fun y =>
      (F.connection t).z6 y / (F.connection t).aF y ^ 2) x) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    deriv (fun s => (F.connection s).z6 x /
      (F.connection s).aF x ^ 2) t ≤
      4 * ((∑ i, ∑ j, D.e4 x (b i) (b j) *
        (∑ a, ∑ c, D.jW x (b i) (b a) (b j) (b c) *
          D.e4 x (b a) (b c))) - D.z6 x ^ 2 / D.aF x) /
        D.aF x ^ 2 := by
  let D := F.connection t
  let q := fun y => D.z6 y / D.aF y ^ 2
  have hD := hC.acO n M (F.metric t) D
  have hqs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q :=
    (eUM D hD).div₀ (hD.atH.pow 2)
      (fun y => pow_ne_zero _ (hR y).ne')
  have aqb : D.gradient q x = 0 := by
    simp only [aO.gradient,
      aO.e9w hqs hmax, map_zero]
  have hA := D.zja hD hR aqb
  have hL := D.laplacian_nonpos_of_isLocalMax hqs hmax
  have heq := F.zjc hC ht hR x
  dsimp only at heq
  change D.gradient (fun y => D.z6 y / D.aF y ^ 2) x = 0 at aqb
  dsimp only [D] at aqb
  rw [aqb] at heq
  simp only [map_zero, zero_apply, mul_zero, add_zero] at heq
  have halg : 4 * (D.z6 x / D.aF x ^ 2) *
      D.aF x * D.z6 x =
        4 * D.z6 x ^ 2 / D.aF x := by
    field_simp [(hR x).ne']
  rw [halg] at heq
  rw [heq]
  calc
    _ ≤ 0 + (4 * (∑ i, ∑ j, D.e4 x
        ((F.metric t).orthonormalBasis x i) ((F.metric t).orthonormalBasis x j) *
        (∑ a, ∑ c, D.jW x ((F.metric t).orthonormalBasis x i)
          ((F.metric t).orthonormalBasis x a) ((F.metric t).orthonormalBasis x j)
          ((F.metric t).orthonormalBasis x c) * D.e4 x
            ((F.metric t).orthonormalBasis x a) ((F.metric t).orthonormalBasis x c))) -
        4 * D.z6 x ^ 2 / D.aF x) / D.aF x ^ 2 := by
      apply add_le_add hL
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith only [hA]
    _ = _ := by ring
end bY
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [T2Space M] in
theorem j33
    (D : aO g) (hD : D.adt)
    (x : M) (hsec : ∀ u z : TangentSpace (𝓡 n) x,
      0 ≤ D.jW x u z u z)
    {v w : TangentSpace (𝓡 n) x}
    (hzero : D.jW x v w v w = 0)
    (z : TangentSpace (𝓡 n) x) : D.jW x z w v w = 0 := by
  let B : LinearMap.BilinForm ℝ (TangentSpace (𝓡 n) x) :=
    D.a3N x w w
  have hsym : LinearMap.IsSymm B := ⟨fun u z => (hD.2.2.2.1 x u w z w).2.1⟩
  have hk := (B.apply_apply_same_eq_zero_iff (fun u => hsec u w) hsym).mp hzero
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hk) z
  change D.jW x v w z w = 0 at h
  rwa [(hD.2.2.2.1 x v w z w).2.1] at h
omit [T2Space M] in
theorem zhj
    (D : aO g) (hD : D.adt)
    (x : M) (hsec : ∀ u z : TangentSpace (𝓡 n) x,
      0 ≤ D.jW x u z u z)
    {v w : TangentSpace (𝓡 n) x}
    (hzero : D.jW x v w v w = 0) :
    D.aMV x v w v w =
      2 * (D.aua x v w v w - D.aua x v w w v -
        D.aua x v w w v + D.aua x v v w w) := by
  have hswap : D.jW x w v w v = 0 := by
    rw [D.awa, D.ayW, neg_neg, hzero]
  have fO (z) := D.j33 hD x hsec hzero z
  have apq (z) : D.jW x v w z w = 0 := by
    rw [(hD.2.2.2.1 x v w z w).2.1, fO]
  have kJ (z) : D.jW x v z v w = 0 := by
    rw [D.awa, D.ayW, neg_neg]
    exact D.j33 hD x hsec hswap z
  have hlast (z) : D.jW x v w v z = 0 := by
    rw [(hD.2.2.2.1 x v w v z).2.1, kJ]
  have h := D.sCe hD x v w v w
  simpa only [fO, kJ, apq, hlast, add_zero] using h
theorem lWl
    (D : aO g) (hD : D.adt)
    (hsec : D.ahW)
    (x : M) (v w : TangentSpace (𝓡 n) x)
    (hzero : D.jW x v w v w = 0) :
    0 ≤ D.agS D.wX x ![v, w, v, w] := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨r, Y, hr, -, hY, oC, -, fO, kJ, -⟩ :=
    D.hN8 x
  let U := aO.cZg (n := n) x r
  let V : (y : M) → TangentSpace (𝓡 n) y :=
    aO.aVB x (Y v)
  let W : (y : M) → TangentSpace (𝓡 n) y :=
    aO.aVB x (Y w)
  have hU : IsOpen U := aO.fcm x r
  have hxU : x ∈ U := aO.fco x hr
  have hs (z : TangentSpace (𝓡 n) x) :
      ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
        (T% (aO.aVB x (Y z))) U := by
    intro y hy
    exact (aO.dlC x
      (hY z).contDiffAt hy.1).contMDiffWithinAt
  have hmax : IsLocalMax (fun y => ∑ _j : Fin 1, (-1 : ℝ) *
      D.wX y (fun i => ![V, W, V, W] i y)) x := by
    filter_upwards [] with y
    simp only [Fin.sum_univ_one, neg_one_mul]
    change -D.jW y (V y) (W y) (V y) (W y) ≤
      -D.jW x (V x) (W x) (V x) (W x)
    rw [show V x = v from oC v, show W x = w from oC w, hzero, neg_zero]
    exact neg_nonpos.mpr (hsec y _ _)
  have h := D.odl
    (J := Fin 1) (k := 4) hD.1 (fun _ => (-1 : ℝ))
    (fun _ => ![V, W, V, W]) hU
    (by intro j i; fin_cases i <;> exact hs _) hxU
    (by intro j i a; fin_cases i <;> exact fO _ a)
    (by intro j i a; fin_cases i <;> exact kJ _ a) hmax
  have aWX : (fun i => ![V, W, V, W] i x) = ![v, w, v, w] := by
    ext i
    fin_cases i <;> exact oC _
  simpa only [Fin.sum_univ_one, aWX, neg_one_mul, neg_nonpos] using h
end PoincareMT.aO
namespace PoincareMT.bY
theorem zhl
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (hC : kD.{u}) (F : bY n M (Iic 0))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (x : M) (v w : TangentSpace (𝓡 n) x)
    (hzero : (F.connection 0).jW x v w v w = 0) :
    (F.connection 0).aMV x v w v w ≤ 0 := by
  have ab7 := (F.connection 0).lWl
    (hC.acO n M (F.metric 0) (F.connection 0))
    (fun y u z => (F.connection 0).aLF
      y (yZ 0 le_rfl y) u z) x v w hzero
  have aoC := F.pi8 hC yZ x v w hzero
  linarith
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
theorem bY.evc
    (F : bY 2 M (Iic 0)) (x : M) :
    ContinuousOn (fun t => (F.connection t).aF x) (Iic 0) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  have hd : Module.finrank ℝ (TangentSpace (𝓡 2) x) = 2 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace]
    simp
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x) :=
    ((F.metric 0).orthonormalBasis x).reindex (finCongr hd)
  have hv : b 0 ≠ 0 := b.toBasis.ne_zero 0
  have hpos (t : ℝ) : 0 < (F.metric t).inner x (b 0) (b 0) := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    exact real_inner_self_pos.mpr hv
  have hg := (Poincare.Geometry.bY.ad8.inV
    F x (b 0) (b 0)).continuousOn
  have m5 := Poincare.Geometry.bY.ad8.lGR
    F x (b 0) (b 0)
  apply ((m5.const_mul 2).div hg (fun t _ => ne_of_gt (hpos t))).congr
  intro t _
  dsimp only [Pi.div_apply]
  rw [(F.connection t).dcv]
  field_simp [ne_of_gt (hpos t)]
namespace oz
variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
theorem zjR (K : oz 2 M)
    (aeV : ∀ t : ℝ, t < 0 →
      aC7 (K.flow.metric t) (K.flow.connection t)) :
    aC7 (K.flow.metric 0) (K.flow.connection 0) := by
  obtain ⟨p, hp⟩ := K.a6N 0 le_rfl
  apply (bXu _).mpr
  refine ⟨(K.flow.connection 0).aF p,
    (K.flow.connection 0).mnc p
      (K.au2 0 le_rfl p) hp, ?_⟩
  intro x
  have heq : EqOn (fun t => (K.flow.connection t).aF x)
      (fun t => (K.flow.connection t).aF p) (Iio 0) := by
    intro t ht
    obtain ⟨r, _, hr⟩ := (bXu _).mp
      (aeV t ht)
    exact (hr x).trans (hr p).symm
  have hx := K.flow.evc x
  have hp := K.flow.evc p
  exact heq.of_subset_closure hx hp Iio_subset_Iic_self
    (by rw [closure_Iio]) (by simp)
end oz
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oz
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
theorem zka (K : oz 2 M) {t : ℝ} (ht : t ≤ 0)
    (x : M) (v : TangentSpace (𝓡 2) x) : 0 ≤ (K.flow.connection t).e4 x v v := by
  rw [(K.flow.connection t).dcv]
  have hR := (K.flow.connection t).ezb x
    (K.au2 t ht x)
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : M → Type _) :=
    ⟨(K.flow.metric t).toRiemannianMetric⟩
  exact mul_nonneg (div_nonneg hR (by norm_num))
    (show 0 ≤ inner ℝ v v from real_inner_self_nonneg)
theorem qgD (K : oz 2 M) {s t : ℝ}
    (hst : s ≤ t) (ht : t ≤ 0) (x : M) (v : TangentSpace (𝓡 2) x) :
    (K.flow.metric t).inner x v v ≤ (K.flow.metric s).inner x v v := by
  have hm : AntitoneOn (fun t => (K.flow.metric t).inner x v v) (Iic 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
      (fun t ht => (K.flow.equation t ht x v v).continuousWithinAt)
      (f' := fun t => -2 * (K.flow.connection t).e4 x v v)
    · intro t ht
      exact (K.flow.equation t (interior_subset ht) x v v).mono interior_subset
    · intro t ht
      have ht0 : t ∈ Iic (0 : ℝ) := interior_subset ht
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (K.zka ht0 x v)
  exact hm (hst.trans ht) ht hst
end PoincareMT.oz
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.bY.Splitting
open Poincare.bY.Splitting
private lemma o2F
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ E]
    {f : ℝ → E →L[ℝ] G} {t : ℝ}
    (hf : ∀ v, DifferentiableAt ℝ (fun s => f s v) t) :
    DifferentiableAt ℝ f t := by
  let d := Module.finrank ℝ E
  let e₁ : E ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℝ] G)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.differentiableAt.comp t (differentiableAt_pi.mpr fun i => hf _)
private lemma vLj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : ℝ → E →L[ℝ] E →L[ℝ] ℝ) (dL : E → E → ℝ)
    {t : ℝ} (hL : ∀ v w, HasDerivAt (fun s => L s v w) (dL v w) t)
    {V : ℝ → E} {V' : E} (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s => L s (V s) (V s))
      (dL (V t) (V t) + L t V' (V t) + L t (V t) V') t := by
  let : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  have hdiff : DifferentiableAt ℝ L t :=
    o2F fun v =>
      o2F fun w => (hL v w).differentiableAt
  have hd : HasDerivAt L (deriv L t) t := hdiff.hasDerivAt
  have nT := (hd.clm_apply (hasDerivAt_const t (V t))).clm_apply
    (hasDerivAt_const t (V t))
  have hcoeff : deriv L t (V t) (V t) = dL (V t) (V t) := by
    simpa only [map_zero, add_zero, zero_apply] using nT.unique (hL (V t) (V t))
  have hm := (hd.clm_apply hV).clm_apply hV
  simpa only [add_apply, hcoeff, add_comm, add_left_comm, add_assoc] using hm
private theorem kIH
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E) :
    (∑ i, ∑ j, A (b i) (b j) * B (b i) (b j)) =
      ∑ i, ∑ j, A (c i) (c j) * B (c i) (c j) := by
  have hright (v : E) :
      (∑ j, A v (b j) * B v (b j)) = ∑ j, A v (c j) * B v (c j) :=
    bRM ((A v).smulRight (B v)) b c
  simp_rw [hright]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => A (c i) (c j) * B (c i) (c j))]
  apply Finset.sum_congr rfl
  intro j _
  exact bRM
    ((A.flip (c j)).smulRight (B.flip (c j))) b c
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
def cgk (D : aO g) (x : M) :
    TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ :=
  ∑ i, D.a3N x
    (g.orthonormalBasis x i) (g.orthonormalBasis x i)
@[simp] theorem bS8 (D : aO g) (x : M)
    (v w : TangentSpace (𝓡 n) x) : cgk D x v w = D.e4 x v w := by
  simp [cgk, aO.e4, LinearMap.sum_apply]
def cRY (D : aO g) (x : M) :
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x :=
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) x
  (∑ i, ((cgk D x).flip (g.orthonormalBasis x i)).smulRight
    (g.orthonormalBasis x i)).toContinuousLinearMap
theorem eRa (D : aO g) (x : M)
    (v w : TangentSpace (𝓡 n) x) :
    g.inner x (cRY D x v) w = D.e4 x v w := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change inner ℝ (cRY D x v) w = _
  simp only [cRY, LinearMap.coe_toContinuousLinearMap',
    LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.flip_apply]
  rw [sum_inner]
  simp only [real_inner_smul_left]
  conv_rhs => rw [← bS8 D x v w, ← (g.orthonormalBasis x).sum_repr' w]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring
def cBe (D : aO g) (k : ℕ) (x : M) : ℝ :=
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  doI k (cRY D x)
theorem vLk (D : aO g) (x : M)
    {k : ℕ} (hk : k ≤ Module.finrank ℝ (TangentSpace (𝓡 n) x)) :
    ∃ v : Fin k → TangentSpace (𝓡 n) x,
      (∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0) ∧
      (∑ i, D.e4 x (v i) (v i)) = cBe D k x := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) x
  obtain ⟨v, hv, hmin⟩ := ij0 hk (cRY D x)
  refine ⟨v, orthonormal_iff_ite.mp hv, ?_⟩
  change (∑ i, g.inner x (cRY D x (v i)) (v i)) =
    cBe D k x at hmin
  simpa only [eRa] using hmin
theorem o2G (D : aO g) (x : M) {k : ℕ}
    (v : Fin k → TangentSpace (𝓡 n) x)
    (hv : ∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0) :
    cBe D k x ≤ ∑ i, D.e4 x (v i) (v i) := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) x
  have h := jGE (cRY D x)
    (orthonormal_iff_ite.mpr hv)
  change cBe D k x ≤
    ∑ i, g.inner x (cRY D x (v i)) (v i) at h
  simpa only [eRa] using h
theorem lx5 (D : aO g)
    (hD : D.adt) (x : M)
    (m5 : ∀ v : TangentSpace (𝓡 n) x, 0 ≤ D.e4 x v v) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    (cRY D x).IsPositive := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  constructor
  · intro v w
    change g.inner x (cRY D x v) w =
      g.inner x v (cRY D x w)
    rw [g.symm x v, eRa, eRa]
    exact (hD.2.2.2.1 x v w v w).2.2.2
  · intro v
    change 0 ≤ g.inner x (cRY D x v) v
    rw [eRa]
    exact m5 v
theorem o2H (D : aO g)
    (hD : D.adt) (x : M) {k : ℕ} (hk : k ≤ n)
    (m5 : ∀ v : TangentSpace (𝓡 n) x, 0 ≤ D.e4 x v v) :
    0 ≤ cBe D k x := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) x
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin
  exact o2I (hk.trans hdim.ge) (lx5 D hD x m5)
theorem vLl (D : aO g)
    (hD : D.adt) (x : M) {k : ℕ} (hk : k ≤ n)
    (m5 : ∀ v : TangentSpace (𝓡 n) x, 0 ≤ D.e4 x v v) :
    cBe D k x = 0 ↔ k ≤ Module.finrank ℝ (cRY D x).ker := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) x
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin
  exact vLm (hk.trans hdim.ge) (lx5 D hD x m5)
theorem vLn (D : aO g)
    (hD : D.adt) (x : M)
    (hsec : ∀ v w : TangentSpace (𝓡 n) x, 0 ≤ D.jW x v w v w)
    (v : TangentSpace (𝓡 n) x) :
    0 ≤ 2 * ∑ i, ∑ j,
      D.jW x v (g.orthonormalBasis x i) v (g.orthonormalBasis x j) *
        D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x j) := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) x
  let A := cRY D x
  have hA : A.IsPositive := lx5 D hD x
    (fun z => Finset.sum_nonneg fun i _ => hsec z (g.orthonormalBasis x i))
  have hlin : A.toLinearMap.IsPositive := hA
  let e := hlin.isSymmetric.eigenvectorBasis rfl
  let ev := hlin.isSymmetric.eigenvalues rfl
  have hdiag (i j) : D.e4 x (e i) (e j) = ev i * (if i = j then 1 else 0) := by
    rw [← eRa]
    change inner ℝ (A.toLinearMap (e i)) (e j) = _
    rw [hlin.isSymmetric.apply_eigenvectorBasis rfl]
    rw [real_inner_smul_left]
    change ev i * inner ℝ (e i) (e j) = _
    rw [e.inner_eq_ite]
  let C := D.a3N x v v
  have hC (y z) : C y z = D.jW x v y v z := by
    change D.jW x y v z v = _
    rw [(hD.2.2.2.1 x y v z v).2.1, (hD.2.2.2.1 x z v y v).1,
      (hD.2.2.2.1 x z v v y).2.1, (hD.2.2.2.1 x v y z v).1, neg_neg]
  have apo := kIH C (cgk D x)
    (g.orthonormalBasis x) e
  simp only [hC, bS8] at apo
  rw [apo]
  apply mul_nonneg (by norm_num)
  simp_rw [hdiag]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hsec v (e i))
    (hlin.nonneg_eigenvalues rfl i)
theorem vLo (D : aO g)
    (hD : D.adt) (x : M)
    {k : ℕ} (hk : k ≤ Module.finrank ℝ (TangentSpace (𝓡 n) x)) :
    ∃ (U : Set M) (W : Fin k → (y : M) → TangentSpace (𝓡 n) y),
      IsOpen U ∧ x ∈ U ∧
      (∀ i, ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (W i)) U) ∧
      (∀ y ∈ U, ∀ i j, g.inner y (W i y) (W j y) = if i = j then 1 else 0) ∧
      (∑ i, D.e4 x (W i x) (W i x)) = cBe D k x ∧
      (∀ y ∈ U, cBe D k y ≤ ∑ i, D.e4 y (W i y) (W i y)) ∧
      (∑ i, D.agS D.v9 x ![W i x, W i x]) =
        D.laplacian (fun y => ∑ i, D.e4 y (W i y) (W i y)) x := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨v, hv, hmin⟩ := vLk D x hk
  obtain ⟨r, Y, hr, hrU, hY, oC, hpar, fO, kJ, P, hP⟩ :=
    D.hN8 x
  let U := aO.cZg (n := n) x r
  let W : Fin k → (y : M) → TangentSpace (𝓡 n) y :=
    fun i => aO.aVB x (Y (v i))
  have hU : IsOpen U := aO.fcm x r
  have hxU : x ∈ U := aO.fco x hr
  have hWs (i) : ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (W i)) U := by
    intro y hy
    exact (aO.dlC x
      (hY (v i)).contDiffAt hy.1).contMDiffWithinAt
  have hpair (y) (hy : y ∈ U) (i j) :
      g.inner y (W i y) (W j y) = if i = j then 1 else 0 := by
    have heq := (P ⟨y, hy⟩).inner_map_map (v i) (v j)
    rw [hP, hP] at heq
    exact heq.trans (hv i j)
  refine ⟨U, W, hU, hxU, hWs, hpair, ?_,
    fun y hy => o2G D y (fun i => W i y) (hpair y hy), ?_⟩
  · simpa only [W, oC] using hmin
  · have h := D.odq
      (J := Fin k) (k := 2) (T := D.v9) hD.2.1
      (fun _ : Fin k => (1 : ℝ)) (fun i => ![W i, W i]) hU
      (by intro i j; fin_cases j <;> exact hWs i) hxU
      (by intro i j a; fin_cases j <;> exact fO (v i) a)
      (by intro i j a; fin_cases j <;> exact kJ (v i) a)
    have hvec (i : Fin k) (y : M) :
        (fun j => ![W i, W i] j y) = ![W i y, W i y] := by
      ext j
      fin_cases j <;> rfl
    simpa only [one_mul, hvec, aO.v9,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h
theorem vLp (D : aO g) (x : M)
    (v w : TangentSpace (𝓡 n) x) :
    D.e4 x (bEC D x v) w =
      ∑ i, D.e4 x v (g.orthonormalBasis x i) *
        D.e4 x (g.orthonormalBasis x i) w := by
  rw [← bS8]
  simp only [bEC, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, bS8]
theorem vLq (D : aO g) (x : M)
    (v w : TangentSpace (𝓡 n) x) :
    D.e4 x v (bEC D x w) =
      ∑ i, D.e4 x w (g.orthonormalBasis x i) *
        D.e4 x v (g.orthonormalBasis x i) := by
  rw [← bS8]
  simp only [bEC, map_sum, map_smul, smul_eq_mul, bS8]
theorem vLr (hC : ai0.{u})
    {a b : ℝ} (F : bY n M (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b)
    (x : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric b).toRiemannianMetric⟩
    ∀ {V : ℝ → TangentSpace (𝓡 n) x},
      HasDerivAt V (bEC (F.connection t) x (V t)) t →
      HasDerivAt (fun s => (F.connection s).e4 x (V s) (V s))
        ((F.connection t).agS (F.connection t).v9 x ![V t, V t] +
          2 * ∑ i, ∑ j,
            (F.connection t).jW x (V t)
              ((F.metric t).orthonormalBasis x i) (V t) ((F.metric t).orthonormalBasis x j) *
            (F.connection t).e4 x ((F.metric t).orthonormalBasis x i)
              ((F.metric t).orthonormalBasis x j)) t := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric b).toRiemannianMetric⟩
  let : NormedAddCommGroup (TangentSpace (𝓡 n) x) := inferInstance
  let : NormedSpace ℝ (TangentSpace (𝓡 n) x) := inferInstance
  let : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) x
  intro V hV
  let L (s : ℝ) : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (cgk (F.connection s) x)).toContinuousLinearMap
  have hL (s : ℝ) (v w : TangentSpace (𝓡 n) x) :
      L s v w = (F.connection s).e4 x v w := bS8 _ _ _ _
  have htime (v w : TangentSpace (𝓡 n) x) :=
    (hC.e4_evolution n M (Icc a b) F t ⟨ht.1.le, ht.2.le⟩ x v w).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hd := vLj L
    (fun v w => (F.connection t).agS (F.connection t).v9 x ![v, w] +
      (F.connection t).bhf x v w)
    (fun v w => (htime v w).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => hL s v w)) hV
  simp only [hL, vLp, vLq] at hd
  have hsym (v w) := ((hC.acO n M (F.metric t) (F.connection t)).2.2.2.1
    x v w v w).2.2.2
  apply hd.congr_deriv
  simp only [aO.bhf, hsym (V t)]
  ring
theorem vLs (hC : ai0.{u})
    {a b : ℝ} (hab : a < b) (F : bY n M (Icc a b))
    {t : ℝ} (ht : t ∈ Ioo a b) (x : M) {k : ℕ}
    (v : Fin k → TangentSpace (𝓡 n) x)
    (hv : ∀ i j, (F.metric t).inner x (v i) (v j) = if i = j then 1 else 0)
    (hsec : ∀ z w : TangentSpace (𝓡 n) x,
      0 ≤ (F.connection t).jW x z w z w) :
    ∃ (τ : ℝ → ℝ) (d : ℝ), HasDerivAt τ d t ∧
      τ t = ∑ i, (F.connection t).e4 x (v i) (v i) ∧
      (∀ᶠ s in 𝓝 t, cBe (F.connection s) k x ≤ τ s) ∧
      (∑ i, (F.connection t).agS (F.connection t).v9 x
        ![v i, v i]) ≤ d := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric b).toRiemannianMetric⟩
  let : NormedAddCommGroup (TangentSpace (𝓡 n) x) := inferInstance
  let : NormedSpace ℝ (TangentSpace (𝓡 n) x) := inferInstance
  obtain ⟨U, _, hUd, hpair, hinv⟩ := o2J hC hab F x
  have htJ : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  let V (i : Fin k) (s : ℝ) := U s ((U t).inverse (v i))
  have hVt (i : Fin k) : V i t = v i := (hinv t htJ).self_apply_inverse _
  have lhU (s) (hs : s ∈ Icc a b) (i j) :
      (F.metric s).inner x (V i s) (V j s) = if i = j then 1 else 0 := by
    have h := (hpair s hs ((U t).inverse (v i)) ((U t).inverse (v j))).trans
      (hpair t htJ ((U t).inverse (v i)) ((U t).inverse (v j))).symm
    change (F.metric s).inner x (V i s) (V j s) =
      (F.metric t).inner x (V i t) (V j t) at h
    simpa only [hVt, hv] using h
  let τ (s : ℝ) := ∑ i, (F.connection s).e4 x (V i s) (V i s)
  let d := ∑ i, ((F.connection t).agS (F.connection t).v9 x
      ![v i, v i] + 2 * ∑ p, ∑ q,
        (F.connection t).jW x (v i) ((F.metric t).orthonormalBasis x p)
          (v i) ((F.metric t).orthonormalBasis x q) *
        (F.connection t).e4 x ((F.metric t).orthonormalBasis x p)
          ((F.metric t).orthonormalBasis x q))
  refine ⟨τ, d, ?_, ?_, ?_, ?_⟩
  · have hd (i : Fin k) := vLr hC F ht x (V := V i)
      ((hUd t htJ ((U t).inverse (v i))).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    have hfun : (∑ i, fun s => (F.connection s).e4 x (V i s) (V i s)) = τ := by
      funext s
      simp [τ]
    have hsum := HasDerivAt.sum (u := Finset.univ) (fun i _ => hd i)
    rw [hfun] at hsum
    simpa only [d, hVt] using hsum
  · simp only [τ, hVt]
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact o2G (F.connection s) x (fun i => V i s) (lhU s hs)
  · exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_right
      (vLn (F.connection t)
        (hC.acO n M (F.metric t) (F.connection t)) x hsec (v i))
theorem o2K [T2Space M]
    (hC : ai0.{u}) {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b)) {k : ℕ} (hk : k ≤ n)
    (hsec : ∀ t ∈ Ioo a b, ∀ x : M, ∀ v w : TangentSpace (𝓡 n) x,
      0 ≤ (F.connection t).jW x v w v w) :
    MaximumPrinciple.dCJ F.connection univ (Ioo a b)
      (fun x t => cBe (F.connection t) k x) := by
  intro x _ t ht ψ W hW hxW hψ hψeq ij1
  let D := F.connection t
  have hD := hC.acO n M (F.metric t) D
  have hkx : k ≤ Module.finrank ℝ (TangentSpace (𝓡 n) x) := by
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin
    omega
  obtain ⟨U, Y, hU, hxU, hYs, g7Z, eur, vLt, vLu⟩ :=
    vLo D hD x hkx
  obtain ⟨τ, d, hτd, d3Q, lx6, vLv⟩ := vLs hC hab F ht x
    (fun i => Y i x) (g7Z x hxU) (hsec t ht x)
  refine ⟨τ, d, hτd, d3Q.trans eur, lx6, ?_⟩
  let σ (y : M) := ∑ i, D.e4 y (Y i y) (Y i y)
  have hσ : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ U := by
    intro y hy
    exact ContMDiffWithinAt.sum fun i _ =>
      hD.2.1.2 U hU (fun _ : Fin 2 => Y i) (fun _ => hYs i) y hy
  have hmax : IsLocalMax (fun y => ψ y - σ y) x := by
    filter_upwards [hU.mem_nhds hxU, ij1] with y hy hyle
    change ψ y - σ y ≤ ψ x - σ x
    have hx : ψ x = σ x := hψeq.trans eur.symm
    rw [hx, sub_self]
    exact sub_nonpos.mpr (hyle.trans (vLt y hy))
  have hsub := D.odp (hW.inter hU)
    ((hψ.mono inter_subset_left).sub (hσ.mono inter_subset_right)) ⟨hxW, hxU⟩ hmax
  rw [aO.Dirichlet.fES D (hW.inter hU)
    (hψ.mono inter_subset_left) (hσ.mono inter_subset_right) ⟨hxW, hxU⟩] at hsub
  have kNH : D.laplacian σ x ≤ d := by rw [← vLu]; exact vLv
  linarith
end PoincareMT.bY.Splitting
end
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem u0j
    {F : kW.{u}} {W : aFb F}
    (aNP : cRb F W)
    (T : ℝ) (hT : T ∈ F.vO) :
    ∃ n : ℕ, ∃ points : Fin n → (F.slice T).carrier,
      ∀ x : (F.slice T).carrier, ∃ i : Fin n,
        x ∈ Set.range ((aNP.cAs T hT (points i)).component
          ⟨T, F.ao7 hT, le_rfl⟩).inclusion := by
  obtain ⟨n, paths, hcover⟩ := aNP.pUw T hT
  let terminal : Set.Icc (0 : ℝ) T :=
    ⟨T, F.ao7 hT, le_rfl⟩
  let points : Fin n → (F.slice T).carrier := fun i =>
    ((paths i).component terminal).inclusion
      ((paths i).component terminal).basepoint
  refine ⟨n, points, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := hcover x
  refine ⟨i, ?_⟩
  let selected := (aNP.cAs T hT (points i)).component terminal
  have hpoint : points i ∈ connectedComponent
      (selected.inclusion selected.basepoint) := by
    rw [← selected.cRh]
    exact aNP.pUv T hT (points i)
  have hrange : Set.range ((paths i).component terminal).inclusion =
      Set.range selected.inclusion := by
    rw [((paths i).component terminal).cRh,
      selected.cRh]
    exact (connectedComponent_eq hpoint).symm
  exact hrange ▸ hi
set_option linter.style.haveILetI false in
theorem x8g
    {G : Type u} [Group G] (hG : Subsingleton G) :
    jzH G := by
  let F : pUo 0 :=
    { carrier := fun _ => G
      group := fun i => Fin.elim0 i
      kind := fun i => Fin.elim0 i }
  letI : ∀ i, Group (F.carrier i) := F.group
  let H := Monoid.CoprodI F.carrier
  have hH : Subsingleton H := by
    constructor
    intro a b
    have ha : a = 1 := by
      induction a using Monoid.CoprodI.induction_on with
      | one => rfl
      | of i x => exact Fin.elim0 i
      | mul x y hx hy => rw [hx, hy, one_mul]
    have hb : b = 1 := by
      induction b using Monoid.CoprodI.induction_on with
      | one => rfl
      | of i x => exact Fin.elim0 i
      | mul x y hx hy => rw [hx, hy, one_mul]
    exact ha.trans hb.symm
  let hom : G →* H :=
    { toFun := fun _ => 1
      map_one' := rfl
      map_mul' := by intros; simp }
  have x8h : Function.Bijective hom := by
    constructor
    · intro a b _
      exact hG.elim a b
    · intro y
      have hy : y = 1 := hH.elim y 1
      exact ⟨1, hy.symm⟩
  refine ⟨0, F, ?_⟩
  exact ⟨MulEquiv.ofBijective hom x8h⟩
theorem u0h
    {M : Type u} [TopologicalSpace M] [SimplyConnectedSpace M] :
    ∀ x : M, jzH (FundamentalGroup M x) := by
  intro x
  exact x8g
    (inferInstance : Subsingleton (FundamentalGroup M x))
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
noncomputable def bAt
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B]
    [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B]
    (f : Diffeomorph (𝓡 3) (𝓡 3) A B ∞) : ContinuousMap A B :=
  ⟨f, f.continuous⟩
structure aUv
    {g₀ : k5}
    (D : ayb.{u} g₀)
    (W : aFb D.flow)
    {T : ℝ} (P : aMw D.flow T W)
    (K : aO9 D)
    (C : aRf D K) where
  aEw : ∀ (S : Set.Icc (0 : ℝ) T)
      (hS : S.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice S.1).carrier),
    letI := hpost
    d7N D S.1 hS
  jAh : ∀ (S : Set.Icc (0 : ℝ) T)
      (hS : S.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice S.1).carrier),
    letI := hpost
    HEq (aEw S hS hpost).parent
      (P.component ⟨(D.flow.event S.1 hS).kQ,
        ⟨(D.flow.event S.1 hS).ayz,
          (D.flow.event S.1 hS).ag9.le.trans S.2.2⟩⟩)
  lkg : ∀ (S : Set.Icc (0 : ℝ) T)
      (hS : S.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice S.1).carrier),
    letI := hpost
    HEq (aEw S hS hpost).child
      (P.component ⟨S.1, ⟨S.2.1, S.2.2⟩⟩)
  x71 : ∀ (S : Set.Icc (0 : ℝ) T)
      (hS : S.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice S.1).carrier),
    letI := hpost
    (aEw S hS hpost).topology.conclusion = W.topology S.1 hS hpost
  x72 : ∀ (S : Set.Icc (0 : ℝ) T)
      (hS : S.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice S.1).carrier),
    letI := hpost
    (W.topology S.1 hS hpost).bA8
      (P.eV2 S hS hpost) =
      Set.range (P.component S).inclusion
  x73 : ∀ (S : Set.Icc (0 : ℝ) T)
      (hS : S.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice S.1).carrier),
    letI := hpost
    Set.range (aEw S hS hpost).child.inclusion =
      Set.range (P.component S).inclusion
  x74 : ∀ (S : Set.Icc (0 : ℝ) T)
      (hS : S.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice S.1).carrier),
    letI := hpost
    HEq (aEw S hS hpost).parent.basepoint
      (P.component ⟨(D.flow.event S.1 hS).kQ,
        ⟨(D.flow.event S.1 hS).ayz,
          (D.flow.event S.1 hS).ag9.le.trans S.2.2⟩⟩).basepoint
  x75 : ∀ (S : Set.Icc (0 : ℝ) T)
      (hS : S.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice S.1).carrier),
    letI := hpost
    HEq (aEw S hS hpost).child.basepoint
      (P.component S).basepoint
  x76 : ∀ (S : Set.Icc (0 : ℝ) T)
      (hS : S.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice S.1).carrier),
    letI := hpost
    ∀ hdelta : D.flow.parameters.delta S.1 <
        bST D.flow.aj5,
      ∀ hh : D.flow.parameters.h S.1 <
        bSU D.flow.aj5,
      ∃ y : (P.component S).carrier.carrier,
        HEq y (Classical.choice (C.transport S.1 hS
          (aEw S hS hpost) hdelta hh)).val.comparison.da0 ∧
        Nonempty (Path y (P.component S).basepoint)
  oNn : ∀ (a b : Set.Icc (0 : ℝ) T)
      (hab : a.1 < b.1)
      (hdisjoint : Disjoint D.flow.lG (Set.Ioc a.1 b.1)),
    Nonempty (Path
      (bAt (P.bhi a b hab hdisjoint)
        (P.component a).basepoint)
      (P.component b).basepoint)
structure baw
    {g₀ : k5}
    (D : ayb.{u} g₀)
    (W : aFb D.flow)
    {T : ℝ} (P : aMw D.flow T W)
    (K : aO9 D)
    (C : aRf D K)
    (H : aUv D W P K C)
    (B : aGH) where
  cH3 : ∀ (S : Set.Icc (0 : ℝ) T)
      (hS : S.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice S.1).carrier),
    letI := hpost
    ∀ _hdelta : D.flow.parameters.delta S.1 <
        bST D.flow.aj5,
      ∀ _hh : D.flow.parameters.h S.1 <
        bSU D.flow.aj5,
      gw9
        (H.aEw S hS hpost)
  x77 : ∀ (S : Set.Icc (0 : ℝ) T)
      (hS : S.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice S.1).carrier),
    letI := hpost
    ∀ hdelta : D.flow.parameters.delta S.1 <
        bST D.flow.aj5,
      ∀ hh : D.flow.parameters.h S.1 <
        bSU D.flow.aj5,
      cH3 S hS hpost hdelta hh =
        (Classical.choice (C.transport S.1 hS
          (H.aEw S hS hpost) hdelta hh)).val
  x78 : ∀ (S : Set.Icc (0 : ℝ) T)
      (hS : S.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice S.1).carrier),
    letI := hpost
    ∀ hdelta : D.flow.parameters.delta S.1 <
        bST D.flow.aj5,
      ∀ hh : D.flow.parameters.h S.1 <
        bSU D.flow.aj5,
      ∀ alpha : HomotopyGroup.Pi 3
          (H.aEw S hS hpost).parent.carrier.carrier
          (H.aEw S hS hpost).parent.basepoint,
        alpha ≠ 1 →
        aBg (n := 3)
          (cH3 S hS hpost hdelta hh).comparison.map
          (cH3 S hS hpost hdelta hh).comparison.based alpha ≠ 1
  x79 : ∀ (a b : Set.Icc (0 : ℝ) T)
      (hab : a.1 < b.1)
      (hdisjoint : Disjoint D.flow.lG (Set.Ioc a.1 b.1)),
    ∀ alpha : HomotopyGroup.Pi 3
        (P.component a).carrier.carrier (P.component a).basepoint,
      alpha ≠ 1 →
      ∀ y : (P.component b).carrier.carrier,
        ∀ p : Path (bAt
            (P.bhi a b hab hdisjoint)
            (P.component a).basepoint) y,
          bfF.map (B.transport 3) p
            (aBg (n := 3)
              (bAt
                (P.bhi a b hab hdisjoint)) (rfl :
                  bAt
                    (P.bhi a b hab hdisjoint)
                    (P.component a).basepoint =
                  bAt
                    (P.bhi a b hab hdisjoint)
                    (P.component a).basepoint) alpha) ≠ 1
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.je
theorem xyA
    {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T3Space M]
    {g : RiemannianMetric 3 M} (N : nJ g)
    (e : OpenPartialHomeomorph M X)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source)
    (hi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hsource : N.carrier ⊆ e.source) :
    ∀ x ∈ e '' N.aa4, ∃ U : Set X, ∃ f : X → ℝ,
      IsOpen U ∧ x ∈ U ∧ U ⊆ e '' N.carrier ∧
      (∀ y ∈ U, y ∈ e '' N.vQ ↔ f y ≤ 0) ∧ f x = 0 ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U ∧
      ∃ d : TangentSpace (𝓡 3) x, d ≠ 0 ∧ mvfderiv (𝓡 3) f x d ≠ 0 := by
  rintro _ ⟨x, hx, rfl⟩
  have hclosed : N.vQ ⊆ e.source := by
    intro y hy
    rw [N.al8] at hy
    exact hsource hy.1
  apply e.lOw (by simp) hf hi hclosed N.rO
    hsource (N.aoY hx)
  obtain ⟨U, f, hU, hxU, _, fVD, hzero, hsmooth, d, _, hd⟩ :=
    N.bdR x hx
  exact ⟨U, f, hU, hxU, fVD, hzero, hsmooth, d, hd⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem pOh
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {C : l5.{u}}
    {base Q b c tau : ℝ} {U : Set C.carrier}
    (hbase : base ∈ H.generalized.interval) (kB : 0 < tau)
    (hb : b < -tau) (hU : IsOpen U)
    (E : rJ F C base Q (Icc b 0) U)
    (e0 : abI H.generalized C base Q (Icc c 0) U)
    (aMu : ∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc b 0), ∀ x ∈ U,
      E.forward s hs' x = H.history.forward (base + s / Q)
        ((H.generalized.aXf _).mp ⟨e0.forward s hs x⟩)
        (e0.forward s hs x)) :
    ∃ htime : ∀ s ∈ Icc (-tau) 0, base + s / Q ∈ H.generalized.interval,
      ∃ e : abI H.generalized C base Q (Icc (-tau) 0) U,
        (∀ s hs x, x ∈ U → H.history.forward (base + s / Q) (htime s hs)
          (e.forward s hs x) = E.forward s ⟨hb.le.trans hs.1, hs.2⟩ x) ∧
        (∀ s hs x, x ∈ U → ∀ v w : TangentSpace (𝓡 3) x,
          e.abL s hs x v w =
            E.abL s ⟨hb.le.trans hs.1, hs.2⟩ x v w) ∧
        (∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc (-tau) 0), ∀ x ∈ U,
          e.forward s hs' x = e0.forward s hs x) ∧
        (∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc (-tau) 0), ∀ x ∈ U,
          ∀ v w : TangentSpace (𝓡 3) x,
            e.abL s hs' x v w = e0.abL s hs x v w) := by
  have hsub : Icc (-tau) 0 ⊆ Icc b 0 := Icc_subset_Icc hb.le le_rfl
  let small := E.restrict hsub ordConnected_Icc (Subset.refl U)
  have htime (s : ℝ) (hs : s ∈ Icc (-tau) 0) :
      base + s / Q ∈ H.generalized.interval := by
    rw [H.aPg]
    apply W.aJd.out W.zero_mem (H.aPg ▸ hbase)
    exact ⟨F.ao7 (E.afN (mem_image_of_mem _ (hsub hs))),
      add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs.2 E.iO.le)⟩
  have l7 (s : ℝ) (hs : s ∈ Icc (-tau) 0) :
      small.forward s hs '' U ⊆ aUP F (base + s / Q) := by
    exact E.dds (hsub hs)
      ⟨b, ⟨le_rfl, (hb.trans (neg_neg_of_pos kB)).le⟩, hb.trans_le hs.1⟩
  obtain ⟨e, hmap, d7⟩ := H.cJP C base Q
    (Icc (-tau) 0) U hU htime small l7
  have hagree (s : ℝ) (hs : s ∈ Icc c 0) (hs' : s ∈ Icc (-tau) 0)
      (x : C.carrier) (hx : x ∈ U) : e.forward s hs' x = e0.forward s hs x := by
    apply (H.history.az5 (base + s / Q) (htime s hs')).injective
    exact (hmap s hs' x hx).trans (aMu s hs (hsub hs') x hx)
  refine ⟨htime, e, hmap, d7, hagree, ?_⟩
  intro s hs hs' x hx v w
  have heq : e.forward s hs' =ᶠ[𝓝 x] e0.forward s hs := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hagree s hs hs' y hy
  unfold abI.abL
  rw [heq.self_of_nhds, heq.mfderiv_eq]
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aKp
theorem xnj
    {F : kW.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} (U : TopologicalSpace.Opens C.carrier)
    (e : rJ F C origin scale I U)
    {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ F.vO)
    (hfree : Disjoint F.lG (Ioc a b))
    (r : ℝ) (hr : r ∈ I) (hr' : origin + r / scale ∈ Icc a b) :
    ∃ G : bY 3 U (Icc a b),
      ∀ (s : ℝ) (hs : s ∈ I) (_hs' : origin + s / scale ∈ Icc a b)
        (x : U) (v w : TangentSpace (𝓡 3) x),
        (F.metric (origin + s / scale)).inner (e.forward s hs x.val)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward s hs y.val) x v)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward s hs y.val) x w) =
            (G.metric (origin + s / scale)).inner x v w := by
  let S := F.am3 a b hab hJ hfree
  let phi : U → (F.slice a).carrier :=
    (S.identify ⟨origin + r / scale, hr'⟩).symm ∘ e.forward r hr ∘ Subtype.val
  have jw : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ phi := by
    intro x
    let d := (rH.aWD e U.isOpen r hr).trans
      (S.identify ⟨origin + r / scale, hr'⟩).symm.toPartialDiffeomorph
    exact (Poincare.auM (𝓡 3) U x).comp
      (𝓡 3) (F.slice a).carrier
      (d.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ⟨x.property, mem_univ _⟩)
  let G := S.flow.caM phi jw
    (fun t => ((S.flow.metric t).atF phi jw).abj)
  refine ⟨G, ?_⟩
  intro s hs hs' x v w
  have heq : (fun y : U => e.forward s hs y.val) =
      (S.identify ⟨origin + s / scale, hs'⟩) ∘ phi := by
    funext y
    exact (e.aNd a b hab hJ hfree r hr s hs hr' hs'
      y.val y.property).symm
  change (F.metric (origin + s / scale)).inner
      ((fun y : U => e.forward s hs y.val) x)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward s hs y.val) x v)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward s hs y.val) x w) =
    (S.flow.metric (origin + s / scale)).inner (phi x)
      (mfderiv (𝓡 3) (𝓡 3) phi x v) (mfderiv (𝓡 3) (𝓡 3) phi x w)
  rw [heq, mfderiv_comp x
    ((S.identify ⟨origin + s / scale, hs'⟩).contMDiff.mdifferentiable (by simp) (phi x))
    (jw.contMDiff.mdifferentiable (by simp) x)]
  exact S.amg ⟨origin + s / scale, hs'⟩ (phi x) _ _
end PoincareMT.aKp
end
section
open Set
universe u
namespace PoincareMT.Proofs.je
theorem xLI {F : kW.{u}}
    {t Q tau rho B : ℝ} (hQ : 0 < Q) (jD : 0 < rho)
    (htime : rho ^ 2 ≤ tau) (hbound : B ≤ rho⁻¹ ^ 2)
    (x : (F.slice t).carrier)
    (e : rJ F (F.slice t) t Q (Icc (-tau) 0)
      ((F.metric t).ball x (rho / Real.sqrt Q)))
    (hbase : ∀ h y, y ∈ (F.metric t).ball x (rho / Real.sqrt Q) →
      HEq (e.forward 0 h y) y)
    (kq : ∀ s hs y, y ∈ (F.metric t).ball x (rho / Real.sqrt Q) →
      (F.connection (t + s / Q)).iQ (e.forward s hs y) ≤ B * Q) :
    ∃ test : rJ F (F.slice t) t 1
        (Icc (-(rho / Real.sqrt Q) ^ 2) 0)
        ((F.metric t).ball x (rho / Real.sqrt Q)),
      (∀ h y, y ∈ (F.metric t).ball x (rho / Real.sqrt Q) →
        HEq (test.forward 0 h y) y) ∧
      (∀ s hs y, y ∈ (F.metric t).ball x (rho / Real.sqrt Q) →
        (F.connection (t + s / 1)).iQ (test.forward s hs y) ≤
          (rho / Real.sqrt Q)⁻¹ ^ 2) ∧
      (F.metric t).ball x (rho / Real.sqrt Q) ⊆ aUP F t := by
  have hmem : MapsTo (fun s : ℝ => Q * s)
      (Icc (-(rho / Real.sqrt Q) ^ 2) 0) (Icc (-tau) 0) := by
    intro s hs
    have h := PoincareMT.je.pNm hQ 0 rho hs
    constructor <;> dsimp only at h <;> simp only [zero_add, zero_sub] at h
    · exact (neg_le_neg htime).trans h.1
    · exact h.2
  have hmono : StrictMonoOn (fun s : ℝ => Q * s)
      (Icc (-(rho / Real.sqrt Q) ^ 2) 0) := fun _ _ _ _ h => mul_lt_mul_of_pos_left h hQ
  have lB : ∀ s ∈ Icc (-(rho / Real.sqrt Q) ^ 2) 0,
      t + s / 1 = t + (Q * s) / Q := by
    intro s _
    simp [hQ.ne']
  let test := bm9 e zero_lt_one ordConnected_Icc
    (fun s => Q * s) hmem hmono lB
  have af3 : ∀ h y, y ∈ (F.metric t).ball x (rho / Real.sqrt Q) →
      HEq (test.forward 0 h y) y := by
    intro h y hy
    have he := bo7 e zero_lt_one ordConnected_Icc
      (fun s => Q * s) hmem hmono lB 0 h y
    have hb : ∀ s (hs : s ∈ Icc (-tau) 0), s = 0 → HEq (e.forward s hs y) y := by
      intro s hs hz
      subst s
      exact hbase hs y hy
    exact he.trans (hb (Q * 0) (hmem h) (mul_zero Q))
  refine ⟨test, af3, ?_, test.l0r x
    (div_pos jD (Real.sqrt_pos.mpr hQ)) af3⟩
  intro s hs y hy
  have h := jUa e zero_lt_one ordConnected_Icc
    (fun s => Q * s) hmem hmono lB kq s hs y hy
  exact h.trans (by
    rw [← PoincareMT.je.pNn hQ]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hbound hQ.le)
end PoincareMT.Proofs.je
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.Proofs.je
theorem xLL
    (t Q : ℕ → ℝ) {a w T : ℝ} (hw : 0 < w) (_hT : 0 ≤ T)
    (ht : ∀ n, a ≤ t n) (hQ : Tendsto Q atTop atTop) :
    ∀ᶠ n in atTop, 0 < Q n ∧ ∀ s ∈ Icc (-T) 0,
      t n + s / Q n ∈ Icc (a - w) (t n) := by
  filter_upwards [hQ.eventually (eventually_ge_atTop (max 1 (T / w)))] with n hn
  have mo : 0 < Q n := zero_lt_one.trans_le ((le_max_left _ _).trans hn)
  have htime : T ≤ w * Q n := by
    have h := (div_le_iff₀ hw).mp ((le_max_right _ _).trans hn)
    simpa only [mul_comm] using h
  refine ⟨mo, ?_⟩
  intro s hs
  have jG : -w ≤ s / Q n := (le_div_iff₀ mo).mpr (by
    nlinarith only [htime, hs.1])
  have j4 : s / Q n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.2 mo.le
  constructor <;> linarith only [jG, j4, ht n]
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.je
open nD PoincareMT.Proofs.je
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem xpu (epsilon : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ D : abl,
      acF epsilon 0 D → ∀ (q : aZ) (z : ℝ),
      z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ → ∀ j ≤ Nat.floor epsilon⁻¹, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh D (chartAt E₂ q) y a b) (0, z)‖ ≤ L := by
  let m := Nat.floor epsilon⁻¹
  obtain ⟨A, _, yJ⟩ := irF m
  obtain ⟨G, _, a99⟩ := jPH 0 m
  let L0 := A * Real.sqrt (epsilon ^ 2 / (1 / 2 : ℝ) ^ (2 + m)) + G
  refine ⟨max 1 L0, le_max_left _ _, ?_⟩
  intro D hD q z hz j hj a b
  have hcenter : (0, z) ∈ (chartAt E₂ q).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    refine ⟨?_, hz⟩
    simpa only [aVm] using (chartAt E₂ q).map_source (mem_chart_source E₂ q)
  have hsD := (hD.1 q a b).contDiffAt
    (((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds hcenter)
  have hsG : ContDiffAt ℝ ∞ (fun y => ab6 0 (chartAt E₂ q) y a b) (0, z) :=
    (dT4 0 q a b).contDiffAt
  have h := yJ epsilon D hD le_rfl q z hz j hj a b
  rw [aVm, fun_iteratedFDeriv_sub_apply
    (hsD.of_le (by exact_mod_cast le_top)) (hsG.of_le (by exact_mod_cast le_top))] at h
  exact ((norm_le_norm_sub_add _ _).trans (add_le_add h (a99 q z j hj a b))).trans
    (le_max_right _ _)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace PoincareMT.je
theorem xrK
    {n : ℕ} {ι : Type*} {P : ι → Type*} {M N : Type*}
    [∀ i, TopologicalSpace (P i)] [TopologicalSpace M] [TopologicalSpace N]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (P i)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [∀ i, IsManifold (𝓡 n) ∞ (P i)]
    [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N]
    (g : ∀ i, RiemannianMetric n (P i))
    (h : RiemannianMetric n M) (gN : RiemannianMetric n N)
    (q : ∀ i, P i → N)
    (hq : ∀ i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (q i))
    (hcover : ∀ y, ∃ i x, q i x = y)
    (hpres : ∀ i (x : P i) (a b : TangentSpace (𝓡 n) x),
      (g i).inner x a b = gN.inner (q i x)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x b))
    (r : M → N)
    (hinv : ∀ i (y : M) (x : P i), r y = q i x →
      ∀ (a b : TangentSpace (𝓡 n) y) (c d : TangentSpace (𝓡 n) x),
        mfderiv (𝓡 n) (𝓡 n) r y a = mfderiv (𝓡 n) (𝓡 n) (q i) x c →
        mfderiv (𝓡 n) (𝓡 n) r y b = mfderiv (𝓡 n) (𝓡 n) (q i) x d →
        h.inner y a b = (g i).inner x c d)
    (y : M) (a b : TangentSpace (𝓡 n) y) :
    h.inner y a b = gN.inner (r y)
      (mfderiv (𝓡 n) (𝓡 n) r y a) (mfderiv (𝓡 n) (𝓡 n) r y b) := by
  obtain ⟨i, x, hx⟩ := hcover (r y)
  let L := (hq i).mfderivToContinuousLinearEquiv (by simp) x
  let c := L.symm (mfderiv (𝓡 n) (𝓡 n) r y a)
  let d := L.symm (mfderiv (𝓡 n) (𝓡 n) r y b)
  have hc : mfderiv (𝓡 n) (𝓡 n) (q i) x c =
      mfderiv (𝓡 n) (𝓡 n) r y a := L.apply_symm_apply _
  have hd : mfderiv (𝓡 n) (𝓡 n) (q i) x d =
      mfderiv (𝓡 n) (𝓡 n) r y b := L.apply_symm_apply _
  calc
    _ = (g i).inner x c d := hinv i y x hx.symm a b c d hc.symm hd.symm
    _ = gN.inner (q i x) _ _ := hpres i x c d
    _ = gN.inner (r y) _ _ := congrArg
      (fun z : N => gN.inner z (mfderiv (𝓡 n) (𝓡 n) (q i) x c)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x d)) hx
    _ = _ := congrArg₂ (fun v w : EuclideanSpace ℝ (Fin n) => gN.inner (r y) v w) hc hd
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace PoincareMT.je
theorem xr8
    {n : ℕ} {ι : Type*} {P : ι → Type*} {N : Type*}
    [∀ i, TopologicalSpace (P i)] [TopologicalSpace N]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (P i)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [∀ i, IsManifold (𝓡 n) ∞ (P i)] [IsManifold (𝓡 n) ∞ N]
    (q : ∀ i, P i → N)
    (hq : ∀ i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (q i))
    (V W : Opens N) (s : Finset ι)
    (hcover : ∀ y ∈ V, ∃ i ∈ s, ∃ x, q i x = y)
    (g : ∀ i, RiemannianMetric n (P i))
    (gV : RiemannianMetric n V) (gW : RiemannianMetric n W)
    (hV : ∀ i ∈ s, ∀ (x : P i) (hx : q i x ∈ V)
      (a b : TangentSpace (𝓡 n) x),
      (g i).inner x a b = gV.inner ⟨q i x, hx⟩
        (mfderiv (𝓡 n) (𝓡 n) (q i) x a) (mfderiv (𝓡 n) (𝓡 n) (q i) x b))
    (hW : ∀ i ∈ s, ∀ (x : P i) (hx : q i x ∈ W)
      (a b : TangentSpace (𝓡 n) x),
      (g i).inner x a b = gW.inner ⟨q i x, hx⟩
        (mfderiv (𝓡 n) (𝓡 n) (q i) x a) (mfderiv (𝓡 n) (𝓡 n) (q i) x b))
    (y : N) (hyV : y ∈ V) (hyW : y ∈ W)
    (v w : EuclideanSpace ℝ (Fin n)) :
    gV.inner ⟨y, hyV⟩ v w = gW.inner ⟨y, hyW⟩ v w := by
  obtain ⟨i, hi, x, hx⟩ := hcover y hyV
  have hxV : q i x ∈ V := by rw [hx]; exact hyV
  have hxW : q i x ∈ W := by rw [hx]; exact hyW
  let L := (hq i).mfderivToContinuousLinearEquiv (by simp) x
  let a := L.symm v
  let b := L.symm w
  have ha : mfderiv (𝓡 n) (𝓡 n) (q i) x a = v := L.apply_symm_apply _
  have hb : mfderiv (𝓡 n) (𝓡 n) (q i) x b = w := L.apply_symm_apply _
  have hV' : (g i).inner x a b = gV.inner ⟨y, hyV⟩ v w := by
    calc
      _ = gV.inner ⟨q i x, hxV⟩ _ _ := hV i hi x hxV a b
      _ = gV.inner ⟨y, hyV⟩ _ _ := congrArg
        (fun z : V => gV.inner z (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x b)) (Subtype.ext hx)
      _ = _ := congrArg₂ (fun v w : EuclideanSpace ℝ (Fin n) =>
        gV.inner ⟨y, hyV⟩ v w) ha hb
  have hW' : (g i).inner x a b = gW.inner ⟨y, hyW⟩ v w := by
    calc
      _ = gW.inner ⟨q i x, hxW⟩ _ _ := hW i hi x hxW a b
      _ = gW.inner ⟨y, hyW⟩ _ _ := congrArg
        (fun z : W => gW.inner z (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x b)) (Subtype.ext hx)
      _ = _ := congrArg₂ (fun v w : EuclideanSpace ℝ (Fin n) =>
        gW.inner ⟨y, hyW⟩ v w) ha hb
  exact hV'.symm.trans hW'
theorem xr9
    {n : ℕ} {ι : Type*} {P : ι → Type*} {N : Type*}
    [∀ i, TopologicalSpace (P i)] [TopologicalSpace N]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (P i)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [∀ i, IsManifold (𝓡 n) ∞ (P i)] [IsManifold (𝓡 n) ∞ N]
    (tau : ι → ℝ) (F : ∀ i, bY n (P i) (Icc (-tau i) 0))
    (q : ∀ i, P i → N)
    (hq : ∀ i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (q i))
    (V W : Opens N) (s : Finset ι)
    (hcover : ∀ y ∈ V, ∃ i ∈ s, ∃ x, q i x = y)
    (deltaV lWG : ℝ) (hdelta : ∀ i ∈ s, deltaV < tau i)
    (G : bY n V (Icc (-deltaV) 0))
    (H : bY n W (Icc (-lWG) 0))
    (hG : ∀ t ∈ Icc (-deltaV) 0, ∀ i, t ∈ Icc (-tau i) 0 →
      ∀ (x : P i) (hx : q i x ∈ V) (a b : TangentSpace (𝓡 n) x),
      ((F i).metric t).inner x a b = (G.metric t).inner ⟨q i x, hx⟩
        (mfderiv (𝓡 n) (𝓡 n) (q i) x a) (mfderiv (𝓡 n) (𝓡 n) (q i) x b))
    (hH : ∀ t ∈ Icc (-lWG) 0, ∀ i, t ∈ Icc (-tau i) 0 →
      ∀ (x : P i) (hx : q i x ∈ W) (a b : TangentSpace (𝓡 n) x),
      ((F i).metric t).inner x a b = (H.metric t).inner ⟨q i x, hx⟩
        (mfderiv (𝓡 n) (𝓡 n) (q i) x a) (mfderiv (𝓡 n) (𝓡 n) (q i) x b))
    (t : ℝ) (htV : t ∈ Icc (-deltaV) 0) (htW : t ∈ Icc (-lWG) 0)
    (y : N) (hyV : y ∈ V) (hyW : y ∈ W)
    (v w : EuclideanSpace ℝ (Fin n)) :
    (G.metric t).inner ⟨y, hyV⟩ v w = (H.metric t).inner ⟨y, hyW⟩ v w := by
  have kB (i : ι) (hi : i ∈ s) : t ∈ Icc (-tau i) 0 :=
    ⟨(neg_le_neg (hdelta i hi).le).trans htV.1, htV.2⟩
  exact xr8 q hq V W s hcover
    (fun i => (F i).metric t) (G.metric t) (H.metric t)
    (fun i hi => hG t htV i (kB i hi))
    (fun i hi => hH t htW i (kB i hi)) y hyV hyW v w
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.au6
section yuE
variable {g₀ : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
  (E : amG g₀ K P slice metric T)
theorem mbs (i : Fin E.w6)
    (C : aAY (slice T))
    (hi : ((E.caps i).carrier ∩ range C.inclusion).Nonempty) :
    (E.caps i).carrier ⊆ range C.inclusion := by
  apply yt8 E i C
  apply p1Z E i C
  obtain ⟨y, hy, hC⟩ := hi
  rw [← E.b6F i] at hy
  obtain ⟨z, _, rfl⟩ := hy
  exact ⟨z, hC⟩
theorem yuF (i : Fin E.w6)
    (C : aAY (slice T)) :
    IsPreconnected ((E.at5 ∩ range C.inclusion) ∩
      ((E.caps i).carrier ∩ range C.inclusion)) := by
  by_cases hi : ((E.caps i).carrier ∩ range C.inclusion).Nonempty
  · have hsub := mbs E i C hi
    have heq : (E.at5 ∩ range C.inclusion) ∩
        ((E.caps i).carrier ∩ range C.inclusion) = frontier (E.caps i).carrier := by
      rw [← E.bTK i]
      ext x
      exact ⟨fun hx => ⟨hx.1.1, hx.2.1⟩,
        fun hx => ⟨⟨hx.1, hsub hx.2⟩, ⟨hx.2, hsub hx.2⟩⟩⟩
    rw [heq]
    exact (p1X E i).isPreconnected
  · rw [Set.not_nonempty_iff_eq_empty.mp hi, inter_empty]
    exact isPreconnected_empty
theorem yuG
    (C : aAY (slice T)) :
    IsPreconnected (E.at5 ∩ range C.inclusion) := by
  classical
  let S := range C.inclusion
  let A := E.at5 ∩ S
  let B : Fin E.w6 → Set (slice T).carrier := fun i => (E.caps i).carrier ∩ S
  have hS : IsClosed S := by
    rw [show S = connectedComponent (C.inclusion C.basepoint) from C.cRh]
    exact isClosed_connectedComponent
  have b6w : IsPreconnected S := by
    rw [show S = connectedComponent (C.inclusion C.basepoint) from C.cRh]
    exact isPreconnected_connectedComponent
  have hA : IsClosed A := E.eaR.isClosed.inter hS
  have hB (i : Fin E.w6) : IsClosed (B i) :=
    (E.caps i).cBG.isClosed.inter hS
  have aph (i : Fin E.w6) : IsPreconnected (A ∩ B i) :=
    yuF E i C
  have hcover : S ⊆ A ∪ ⋃ i, B i := by
    intro x hx
    have hpost : x ∈ E.at5 ∪ ⋃ i, (E.caps i).carrier := by
      rw [E.b13]
      exact mem_univ x
    rcases hpost with ha | hb
    · exact Or.inl ⟨ha, hx⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hb
      exact Or.inr (mem_iUnion.mpr ⟨i, hi, hx⟩)
  change IsPreconnected A
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hA).mpr
  intro u v hu hv huv hdisj
  let J : Set (Fin E.w6) := {i | A ∩ B i ⊆ u}
  have hright (i : Fin E.w6) (hi : i ∉ J) : A ∩ B i ⊆ v := by
    exact ((isPreconnected_iff_subset_of_fully_disjoint_closed (hA.inter (hB i))).mp
      (aph i) u v hu hv (inter_subset_left.trans huv) hdisj).resolve_left hi
  let L := (A ∩ u) ∪ ⋃ i ∈ J, B i
  let R := (A ∩ v) ∪ ⋃ i ∈ Jᶜ, B i
  have hL : IsClosed L :=
    (hA.inter hu).union ((Set.toFinite J).isClosed_biUnion (fun i _ => hB i))
  have hR : IsClosed R :=
    (hA.inter hv).union ((Set.toFinite Jᶜ).isClosed_biUnion (fun i _ => hB i))
  have hLA : A ∩ L ⊆ u := by
    rintro x ⟨hxA, hx⟩
    rcases hx with hx | hx
    · exact hx.2
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨hi, hxi⟩ := mem_iUnion.mp hi
      exact hi ⟨hxA, hxi⟩
  have hRA : A ∩ R ⊆ v := by
    rintro x ⟨hxA, hx⟩
    rcases hx with hx | hx
    · exact hx.2
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨hi, hxi⟩ := mem_iUnion.mp hi
      exact hright i hi ⟨hxA, hxi⟩
  have hLR : Disjoint L R := by
    apply Set.disjoint_left.mpr
    intro x hxL hxR
    rcases hxL with hxu | hxi
    · exact Set.disjoint_left.mp hdisj hxu.2 (hRA ⟨hxu.1, hxR⟩)
    rcases hxR with hxv | hxj
    · exact Set.disjoint_left.mp hdisj (hLA ⟨hxv.1, Or.inr hxi⟩) hxv.2
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxi
    obtain ⟨hi, hxi⟩ := mem_iUnion.mp hi
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxj
    obtain ⟨hj, hxj⟩ := mem_iUnion.mp hj
    by_cases hij : i = j
    · subst j
      exact hj hi
    · exact Set.disjoint_left.mp (E.dTJ i j hij) hxi.1 hxj.1
  have yuH : S ⊆ L ∪ R := by
    intro x hx
    rcases hcover hx with ha | hb
    · rcases huv ha with hu | hv
      · exact Or.inl (Or.inl ⟨ha, hu⟩)
      · exact Or.inr (Or.inl ⟨ha, hv⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hb
      by_cases hj : i ∈ J
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hj, hi⟩⟩))
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hj, hi⟩⟩))
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed hS).mp b6w
    L R hL hR yuH hLR with hleft | hright
  · exact Or.inl (fun x hx => hLA ⟨hx, hleft hx.2⟩)
  · exact Or.inr (fun x hx => hRA ⟨hx, hright hx.2⟩)
theorem yuI
    (C : aAY (slice T)) :
    IsConnected (E.at5 ∩ range C.inclusion) := by
  refine ⟨?_, yuG E C⟩
  have hbase : C.inclusion C.basepoint ∈ E.at5 ∪ ⋃ i, (E.caps i).carrier := by
    rw [E.b13]
    exact mem_univ _
  rcases hbase with hbase | hbase
  · exact ⟨C.inclusion C.basepoint, hbase, mem_range_self _⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hbase
    have hsub := mbs E i C
      ⟨C.inclusion C.basepoint, hi, mem_range_self _⟩
    obtain ⟨x, hx⟩ := (p1X E i).nonempty
    rw [← E.bTK i] at hx
    exact ⟨x, hx.1, hsub hx.2⟩
def eWq (C : aAY (slice T)) :
    Set (slice E.kQ).carrier :=
  E.abT.inverse '' (E.at5 ∩ range C.inclusion)
theorem fpb (C : aAY (slice T))
    (x : (slice E.kQ).carrier) :
    x ∈ eWq E C ↔
      x ∈ E.acu ∧ E.abT.map x ∈ range C.inclusion := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    constructor
    · exact p1V E hy.1
    · simpa only [E.abT.z7 hy.1] using hy.2
  · rintro ⟨hx, hC⟩
    refine ⟨E.abT.map x, ⟨?_, hC⟩, E.abT.tA hx⟩
    exact jZj E hx
theorem p2j (C : aAY (slice T)) :
    IsConnected (eWq E C) := by
  exact (yuI E C).image E.abT.inverse
    (E.abT.yF.continuousOn.mono inter_subset_left)
theorem yuJ (C : aAY (slice T)) :
    IsCompact (eWq E C) := by
  have hclosed : IsClosed (range C.inclusion) := by
    rw [C.cRh]
    exact isClosed_connectedComponent
  exact (E.eaR.inter_right hclosed).image_of_continuousOn
    (E.abT.yF.continuousOn.mono inter_subset_left)
end yuE
section yuK
variable {g₀ : k5} {D : ayb.{u} g₀}
  {T : ℝ} {hT : T ∈ D.flow.lG}
  [Nonempty (D.flow.slice T).carrier]
  (I : dVw D T hT)
theorem p2k :
    eWq (D.flow.event T hT) I.child ⊆ range I.parent.inclusion := by
  obtain ⟨x, hx⟩ := I.inherited
  have cKq : I.parent.inclusion x ∈ eWq (D.flow.event T hT) I.child :=
    (fpb _ _ _).mpr
      ⟨interior_subset (I.bUc x hx), I.iz0 x hx⟩
  have hsub := (p2j (D.flow.event T hT) I.child).subset_connectedComponent
    cKq
  have bkd : I.parent.inclusion x ∈ connectedComponent
      (I.parent.inclusion I.parent.basepoint) := by
    rw [← I.parent.cRh]
    exact mem_range_self x
  rw [I.parent.cRh, connectedComponent_eq bkd]
  exact hsub
def ch8 : Set I.parent.carrier.carrier :=
  I.parent.inclusion ⁻¹' eWq (D.flow.event T hT) I.child
theorem p2e : IsConnected (ch8 I) := by
  exact (p2j (D.flow.event T hT) I.child).preimage_of_isOpenMap
    I.parent.bSV.injective
      I.parent.bSV.isOpenMap (p2k I)
theorem jZm : IsClosed (ch8 I) :=
  (yuJ (D.flow.event T hT) I.child).isClosed.preimage
    I.parent.bSV.continuous
theorem mbr : I.retained = interior (ch8 I) := by
  have hsub : I.retained ⊆ ch8 I := by
    intro x hx
    exact (fpb _ _ _).mpr
      ⟨interior_subset (I.bUc x hx), I.iz0 x hx⟩
  apply subset_antisymm (interior_maximal hsub I.dFA)
  intro x hx
  have cKq := (fpb (D.flow.event T hT) I.child
    (I.parent.inclusion x)).mp (show x ∈ ch8 I from interior_subset hx)
  have himage : I.parent.inclusion '' interior (ch8 I) ⊆
      (D.flow.event T hT).acu := by
    rintro _ ⟨y, hy, rfl⟩
    exact ((fpb (D.flow.event T hT) I.child
      (I.parent.inclusion y)).mp (show y ∈ ch8 I from interior_subset hy)).1
  have hopen := I.parent.bSV.isOpenMap _
    (isOpen_interior (s := ch8 I))
  rw [I.c2l]
  exact ⟨interior_maximal himage hopen ⟨x, hx, rfl⟩, cKq.2⟩
def fpa (i : Fin (D.flow.event T hT).w6) :
    Set I.parent.carrier.carrier :=
  I.parent.inclusion ⁻¹' ((D.flow.event T hT).aaA.inverse ''
    ((D.flow.event T hT).vP i).b9.lK)
def cKr : Set (Fin (D.flow.event T hT).w6) :=
  {i | (((D.flow.event T hT).caps i).carrier ∩ range I.child.inclusion).Nonempty}
theorem p2h (i : Fin (D.flow.event T hT).w6)
    (hi : i ∈ cKr I) :
    range ((D.flow.event T hT).atJ i) ⊆ range I.child.inclusion := by
  apply p1Z (D.flow.event T hT) i I.child
  obtain ⟨y, hy, aGe⟩ := hi
  rw [← (D.flow.event T hT).b6F i] at hy
  obtain ⟨z, _, rfl⟩ := hy
  exact ⟨z, aGe⟩
theorem yuu (i : Fin (D.flow.event T hT).w6)
    (hi : i ∈ cKr I) :
    (D.flow.event T hT).aaA.inverse ''
      ((D.flow.event T hT).vP i).b9.region
        (-((D.flow.event T hT).vP i).b9.epsilon⁻¹) 0 ⊆
      eWq (D.flow.event T hT) I.child := by
  rintro x ⟨z, hz, rfl⟩
  apply (fpb _ _ _).mpr
  constructor
  · obtain ⟨y, hy, hyz⟩ := (D.flow.event T hT).cSM i hz
    rw [← hyz, (D.flow.event T hT).aaA.tA
      ((D.flow.event T hT).bjp hy)]
    exact hy
  · rw [← (D.flow.event T hT).cJr i z hz]
    exact p2h I i hi (mem_range_self _)
theorem yuw (i : Fin (D.flow.event T hT).w6) :
    Disjoint ((D.flow.event T hT).aaA.inverse ''
      ((D.flow.event T hT).vP i).b9.region 0
        ((D.flow.event T hT).vP i).b9.epsilon⁻¹)
      (eWq (D.flow.event T hT) I.child) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨z, hz, rfl⟩ hx
  have hpre := ((fpb _ _ _).mp hx).1
  apply Set.disjoint_left.mp ((D.flow.event T hT).dD1 i) hz
  exact ⟨_, hpre, (D.flow.event T hT).aaA.z7 (mem_univ z)⟩
theorem mbq (i : Fin (D.flow.event T hT).w6)
    (hi : i ∈ cKr I) :
    (D.flow.event T hT).aaA.inverse ''
      ((D.flow.event T hT).vP i).b9.lK ⊆
        eWq (D.flow.event T hT) I.child := by
  intro x hx
  have hpre := mbi (D.flow.event T hT) i hx
  apply (fpb _ _ _).mpr
  exact ⟨hpre, mbs (D.flow.event T hT) i I.child hi
    ((p1Y (D.flow.event T hT) i hpre).mpr hx)⟩
theorem gKK (i : Fin (D.flow.event T hT).w6)
    (hi : i ∈ cKr I) : (fpa I i).Nonempty := by
  obtain ⟨x, hx⟩ := (p1W (D.flow.event T hT) i).nonempty
  obtain ⟨y, hy⟩ := p2k I (mbq I i hi hx)
  refine ⟨y, ?_⟩
  change I.parent.inclusion y ∈ (D.flow.event T hT).aaA.inverse ''
    ((D.flow.event T hT).vP i).b9.lK
  exact hy.symm ▸ hx
theorem yut (i : Fin (D.flow.event T hT).w6)
    (hi : i ∈ cKr I) : gJA (fpa I i) :=
  I.separating i (gKK I i hi)
theorem yuL (i : Fin (D.flow.event T hT).w6)
    (hi : i ∈ cKr I) : fpa I i ⊆ frontier (ch8 I) := by
  intro x hx
  have cKq : x ∈ ch8 I := mbq I i hi hx
  apply (mem_frontier_iff_notMem_interior cKq).mpr
  rw [← mbr I]
  intro hret
  have fq : I.parent.inclusion x ∈ frontier (D.flow.event T hT).acu := by
    rw [(D.flow.event T hT).bm0]
    exact mem_iUnion.mpr ⟨i, hx⟩
  exact (mem_frontier_iff_notMem_interior
    (interior_subset (I.bUc x hret))).mp fq (I.bUc x hret)
theorem yuB :
    frontier (ch8 I) = ⋃ i ∈ cKr I, fpa I i := by
  apply subset_antisymm
  · intro x hx
    have cKq := (jZm I).frontier_subset hx
    have fN0 := (fpb (D.flow.event T hT) I.child
      (I.parent.inclusion x)).mp cKq
    have yuM : x ∉ I.retained := by
      rw [mbr I]
      exact (mem_frontier_iff_notMem_interior cKq).mp hx
    have gKL : I.parent.inclusion x ∈
        frontier (D.flow.event T hT).acu := by
      apply (mem_frontier_iff_notMem_interior fN0.1).mpr
      intro hi
      apply yuM
      rw [I.c2l]
      exact ⟨hi, fN0.2⟩
    rw [(D.flow.event T hT).bm0] at gKL
    obtain ⟨i, hi⟩ := mem_iUnion.mp gKL
    have yuN : i ∈ cKr I :=
      ⟨(D.flow.event T hT).abT.map (I.parent.inclusion x),
        (p1Y (D.flow.event T hT) i fN0.1).mpr hi, fN0.2⟩
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨yuN, hi⟩⟩
  · rintro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨hi, hx⟩ := mem_iUnion.mp hi
    exact yuL I i hi hx
theorem yuz (i j : Fin (D.flow.event T hT).w6)
    (hij : i ≠ j) : Disjoint (fpa I i) (fpa I j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  obtain ⟨y, hy, hyx⟩ := hi
  obtain ⟨z, hz, hzx⟩ := hj
  have hyz := congrArg (D.flow.event T hT).aaA.map (hyx.trans hzx.symm)
  rw [(D.flow.event T hT).aaA.z7 (mem_univ y),
    (D.flow.event T hT).aaA.z7 (mem_univ z)] at hyz
  exact Set.disjoint_left.mp ((D.flow.event T hT).dD0 i j hij)
    (((D.flow.event T hT).vP i).b9.abQ hy)
    (hyz.symm ▸ ((D.flow.event T hT).vP j).b9.abQ hz)
end yuK
end PoincareMT.au6
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.au6
variable {g₀ : k5} {D : ayb.{u} g₀}
  {T : ℝ} {hT : T ∈ D.flow.lG}
  [Nonempty (D.flow.slice T).carrier]
  (I : dVw D T hT)
local notation "E" => D.flow.event T hT
theorem ytQ {x : I.parent.carrier.carrier}
    (hx : I.parent.inclusion x ∈ (E).aBF) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞
      ((E).aaA.map ∘ I.parent.inclusion) x := by
  exact (((E).aaA.agA _ hx).contMDiffAt
    ((E).aBF_open.mem_nhds hx)).comp x (I.parent.aBh x)
theorem ytR
    (t : Set.Ico (E).kQ T) {C : ℝ} {K : Set (D.flow.slice (E).kQ).carrier}
    (hK : K ⊆ (E).aBF)
    (d7 : ∀ z ∈ K, ∀ w : TangentSpace (𝓡 3) z,
      (E).ani.inner ((E).aaA.map z)
        (mfderiv (𝓡 3) (𝓡 3) (E).aaA.map z w)
        (mfderiv (𝓡 3) (𝓡 3) (E).aaA.map z w) ≤
        C ^ 2 * ((E).aiO.metric t.1).inner z w w)
    {x : I.parent.carrier.carrier} (hx : I.parent.inclusion x ∈ K)
    (v : TangentSpace (𝓡 3) x) :
    (E).ani.inner (((E).aaA.map ∘ I.parent.inclusion) x)
      (mfderiv (𝓡 3) (𝓡 3) ((E).aaA.map ∘ I.parent.inclusion) x v)
      (mfderiv (𝓡 3) (𝓡 3) ((E).aaA.map ∘ I.parent.inclusion) x v) ≤
      C ^ 2 * (I.cAu t.1).inner x v v := by
  have hreg := hK hx
  have hmap := ((E).aaA.agA _ hreg).contMDiffAt
    ((E).aBF_open.mem_nhds hreg)
  rw [mfderiv_comp x (hmap.mdifferentiableAt (by simp))
    (I.parent.aBh.mdifferentiable (by simp) x)]
  change (E).ani.inner ((E).aaA.map (I.parent.inclusion x))
    (mfderiv (𝓡 3) (𝓡 3) (E).aaA.map (I.parent.inclusion x)
      (mfderiv (𝓡 3) (𝓡 3) I.parent.inclusion x v))
    (mfderiv (𝓡 3) (𝓡 3) (E).aaA.map (I.parent.inclusion x)
      (mfderiv (𝓡 3) (𝓡 3) I.parent.inclusion x v)) ≤ _
  have hb := d7 _ hx (mfderiv (𝓡 3) (𝓡 3) I.parent.inclusion x v)
  rwa [I.jAk t] at hb
theorem ytS (G : jZh I)
    (t : Set.Ico (E).kQ T) {C : ℝ} (hC : 0 < C)
    (d7 : ∀ z ∈ G.control, ∀ w : TangentSpace (𝓡 3) z,
      (E).ani.inner ((E).aaA.map z)
        (mfderiv (𝓡 3) (𝓡 3) (E).aaA.map z w)
        (mfderiv (𝓡 3) (𝓡 3) (E).aaA.map z w) ≤
        C ^ 2 * ((E).aiO.metric t.1).inner z w w)
    (x y : I.parent.carrier.carrier) :
    I.bSW.edist (G.map x) (G.map y) ≤
      ENNReal.ofReal C * (I.cAu t.1).edist x y := by
  choose U hU hxU hlocal using G.p1Q
  apply mbg (I.cAu t.1) I.bSW
    U hU (fun z => ⟨z, hxU z⟩) G.map hC
  intro j γ a b hab hγ hγU
  rcases hlocal j with ⟨z, heq⟩ | ⟨adh, hret | ⟨i, aGe, ach, heq⟩⟩
  · rw [heq (hγU ⟨le_rfl, hab⟩), heq (hγU ⟨hab, le_rfl⟩),
      adY.baX]
    exact zero_le
  · apply p1R (I.cAu t.1) I.bSW hC
      (fun z hz => ((p1S I G.c3r) z
        (hret hz)).contMDiffAt (I.dFA.mem_nhds (hret hz)))
      (fun z hz v => ?_) hab hγ hγU
    rw [p1T I G.c3r z (hret hz)]
    have hb := d7 _ (adh hz)
      (mfderiv (𝓡 3) (𝓡 3) I.parent.inclusion z v)
    rwa [I.jAk t] at hb
  · rw [heq (hγU ⟨le_rfl, hab⟩), heq (hγU ⟨hab, le_rfl⟩)]
    exact ytT
      (I.cAu t.1) (E).ani I.bSW
      (f := (E).aaA.map ∘ I.parent.inclusion)
      (c := drj E i I.child ∘ ((E).ah7 i).collapse) hC
      (fun z hz => ytQ I (G.jZi (adh hz)))
      (fun z hz v => ytR I t G.jZi d7
        (adh hz) v) ach
      (fun z hz w hw => ytU E i I.child aGe
        I.bSW I.jAf z hz w hw) hab hγ hγU
theorem ytV (G : jZh I)
    (eta : ℝ) (jh : 0 < eta) :
    ∃ d : ℝ, 0 < d ∧ d ≤ T - (E).kQ ∧
      ∀ t : ℝ, T - d < t → t < T → ∀ x y,
        I.bSW.edist (G.map x) (G.map y) ≤
          ENNReal.ofReal (1 + eta) * (I.cAu t).edist x y := by
  have hC : 0 < 1 + eta := by linarith
  have hsq : 1 < (1 + eta) ^ 2 := by nlinarith [sq_nonneg eta]
  have hlim := ytW (E).aaA
    (E).aBF_open (E).cm7 G.p1U G.jZi hsq
  obtain ⟨s, hs, hbound⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hlim
  let d := min (T - s) (T - (E).kQ)
  have hd : 0 < d := lt_min (sub_pos.mpr hs) (sub_pos.mpr (E).ag9)
  have hds : d ≤ T - s := min_le_left _ _
  have hdt : d ≤ T - (E).kQ := min_le_right _ _
  refine ⟨d, hd, hdt, ?_⟩
  intro t ht htT x y
  have bJj : (E).kQ ≤ t := by linarith
  have hts : s < t := by linarith
  exact ytS I G ⟨t, bJj, htT⟩ hC (hbound ⟨hts, htT⟩) x y
noncomputable def ytX (G : jZh I) :
    fo6 I where
  map := G.map
  da0 := G.map I.parent.basepoint
  based := rfl
  c3r := G.c3r
  dFA := I.dFA
  p1O := ytY I G.c3r
  cCe := p1S I G.c3r
  bTJ := p1T I G.c3r
  jZg := T - (E).kQ
  ytM := sub_pos.mpr (E).ag9
  ytN := le_rfl
  iBT := G.iBT
  p1P := ytV I G
end PoincareMT.au6
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.au6
section Coordinates
variable {g₀ : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
  (E : amG g₀ K P slice metric T)
private def fo8 (i : Fin (E).w6)
    (C : aAY (slice (E).kQ)) (x : C.carrier.carrier) : ℝ :=
  (((E).vP i).b9.dD ((E).aaA.map (C.inclusion x))).2
private theorem drk (i : Fin (E).w6)
    (C : aAY (slice (E).kQ)) (a b : ℝ)
    (x : C.carrier.carrier) :
    x ∈ cCM E i C a b ↔
      C.inclusion x ∈ (E).aBF ∧
      (E).aaA.map (C.inclusion x) ∈ ((E).vP i).b9.carrier ∧
      a < fo8 E i C x ∧ fo8 E i C x < b := by
  change C.inclusion x ∈ (E).aaA.inverse '' ((E).vP i).b9.region a b ↔ _
  rw [iBW E]
  rfl
private theorem yue (i : Fin (E).w6)
    (C : aAY (slice (E).kQ)) (x : C.carrier.carrier) :
    x ∈ eyt E i C ↔
      C.inclusion x ∈ (E).aBF ∧
      (E).aaA.map (C.inclusion x) ∈ ((E).vP i).b9.carrier := by
  change C.inclusion x ∈ (E).aaA.inverse '' ((E).vP i).b9.carrier ↔ _
  rw [iBW E]
  rfl
private theorem mbk (i : Fin (E).w6)
    (C : aAY (slice (E).kQ)) (x : C.carrier.carrier) :
    x ∈ ch7 E i C ↔
      C.inclusion x ∈ (E).aBF ∧
      (E).aaA.map (C.inclusion x) ∈ ((E).vP i).b9.carrier ∧
      fo8 E i C x = 0 := by
  change C.inclusion x ∈ (E).aaA.inverse '' ((E).vP i).b9.lK ↔ _
  rw [iBW E]
  change (_ ∧ _ ∈ ((E).vP i).b9.lK) ↔ _
  rw [adY.b2a]
  rfl
end Coordinates
section Gluing
variable {g₀ : k5} {D : ayb.{u} g₀}
  {T : ℝ} {hT : T ∈ D.flow.lG}
  [Nonempty (D.flow.slice T).carrier]
  (I : dVw D T hT)
local notation "E" => D.flow.event T hT
theorem yuf (B : p10 I) :
    Nonempty (jZh I) := by
  classical
  choose b hb fo7 htail using yt7 E
  let c : Fin (E).w6 → ℝ := fun i => (b i + ((E).vP i).b9.epsilon⁻¹) / 2
  have hbc (i : Fin (E).w6) : b i < c i := by
    dsimp [c]
    linarith [fo7 i]
  have hc0 (i : Fin (E).w6) : 0 < c i := (hb i).trans (hbc i)
  have hcell (i : Fin (E).w6) : c i < ((E).vP i).b9.epsilon⁻¹ := by
    dsimp [c]
    linarith [fo7 i]
  have hell (i : Fin (E).w6) : 0 < ((E).vP i).b9.epsilon⁻¹ :=
    (hb i).trans (fo7 i)
  let b9 (i : B.caps) : Set I.parent.carrier.carrier :=
    cCM E i.1 I.parent (-((E).vP i.1).b9.epsilon⁻¹) (c i.1)
  let tail (i : B.caps) : Set I.parent.carrier.carrier :=
    B.outward i \ I.parent.inclusion ⁻¹' fo9 E i.1 (b i.1)
  have mbl : I.retained ⊆ B.root := by
    rw [B.c2l]
    exact interior_subset
  have p12 (i : B.caps) :
      ch7 E i.1 I.parent ⊆ frontier B.root := by
    intro x hx
    rw [B.mbm]
    exact mem_iUnion.mpr ⟨i, hx⟩
  have yug (i : B.caps) :
      cCM E i.1 I.parent (-((E).vP i.1).b9.epsilon⁻¹) 0 ⊆ I.retained := by
    rw [B.c2l]
    exact interior_maximal (B.jZk i)
      (p13 E i.1 I.parent _ _)
  have yuh (i : B.caps) : b9 i ⊆ eyt E i.1 I.parent :=
    preimage_mono (p14 E i.1 _ _)
  have yui (i : B.caps) (x : I.parent.carrier.carrier)
      (hx : x ∈ eyt E i.1 I.parent) : x ∈ B.root ∨ x ∈ B.outward i := by
    have hm := (yue E i.1 I.parent x).mp hx
    have ju := (((E).vP i.1).b9.aa3 _ hm.2).2
    rcases lt_trichotomy (fo8 E i.1 I.parent x) 0 with hneg | hzero | hpos
    · exact Or.inl (B.jZk i ((drk E i.1 I.parent _ _ x).mpr
        ⟨hm.1, hm.2, ju.1, hneg⟩))
    · exact Or.inl (B.p15.frontier_subset (p12 i
        ((mbk E i.1 I.parent x).mpr ⟨hm.1, hm.2, hzero⟩)))
    · exact Or.inr (B.mbn i ((drk E i.1 I.parent _ _ x).mpr
        ⟨hm.1, hm.2, hpos, ju.2⟩))
  have yuj (i j : B.caps) (x : I.parent.carrier.carrier)
      (hx : x ∈ b9 i) (hy : x ∈ B.outward j) : i = j := by
    by_contra hij
    rcases yui i x (yuh i hx) with cKq | hxi
    · exact Set.disjoint_left.mp (B.iBX j) hy cKq
    · exact Set.disjoint_left.mp (B.mbo hij) hxi hy
  have p16 (i : B.caps) (x : I.parent.carrier.carrier)
      (hr : x ∈ I.retained) (hn : x ∈ b9 i) :
      f0s E i.1 I.child (I.parent.inclusion x) = aRt I x := by
    have hm := (drk E i.1 I.parent _ _ x).mp hn
    have hneg : fo8 E i.1 I.parent x < 0 := by
      by_contra hnot
      rcases (le_of_not_gt hnot).eq_or_lt with hzero | hpos
      · have hf := p12 i ((mbk E i.1 I.parent x).mpr
          ⟨hm.1, hm.2.1, hzero.symm⟩)
        exact (mem_frontier_iff_notMem_interior (mbl hr)).mp hf (B.c2l ▸ hr)
      · have hout := B.mbn i ((drk E i.1 I.parent _ _ x).mpr
          ⟨hm.1, hm.2.1, hpos, (((E).vP i.1).b9.aa3 _ hm.2.1).2.2⟩)
        exact Set.disjoint_left.mp (B.iBX i) hout (mbl hr)
    exact yuc E i.1 I.child hm.1
      ⟨hm.2.1, hm.2.2.1, hneg⟩
  have p17 (i j : B.caps) (x : I.parent.carrier.carrier)
      (hn : x ∈ b9 i) (ht : x ∈ tail j) :
      f0s E i.1 I.child (I.parent.inclusion x) =
        I.child.inverse ((E).caps j.1).tip := by
    have hij := yuj i j x hn ht.1
    subst j
    have hm := (drk E i.1 I.parent _ _ x).mp hn
    have hzero : 0 ≤ fo8 E i.1 I.parent x := by
      by_contra hnot
      have hroot := B.jZk i ((drk E i.1 I.parent _ _ x).mpr
        ⟨hm.1, hm.2.1, hm.2.2.1, lt_of_not_ge hnot⟩)
      exact Set.disjoint_left.mp (B.iBX i) ht.1 hroot
    have aPA : b i.1 < fo8 E i.1 I.parent x := by
      by_contra hnot
      exact ht.2 ((p18 E i.1 (fo7 i.1)).mpr
        ⟨hm.1, hm.2.1, hzero, le_of_not_gt hnot⟩)
    exact congrArg I.child.inverse (htail i.1 (I.parent.inclusion x) hm.2.1 aPA.le)
  have p19 (i : B.caps) : Disjoint I.retained (tail i) :=
    (B.iBX i).symm.mono mbl sdiff_subset
  have yuk : Pairwise (fun i j : B.caps => Disjoint (b9 i) (b9 j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi := (drk E i.1 I.parent _ _ x).mp hxi
    have hj := (drk E j.1 I.parent _ _ x).mp hxj
    exact Set.disjoint_left.mp
      ((E).dD0 i.1 j.1 (fun heq => hij (Subtype.ext heq))) hi.2.1 hj.2.1
  have yul : Pairwise (fun i j : B.caps => Disjoint (tail i) (tail j)) :=
    fun _ _ hij => (B.mbo hij).mono sdiff_subset sdiff_subset
  let domains : Option (B.caps ⊕ B.caps) → Set I.parent.carrier.carrier
    | none => I.retained
    | some (.inl i) => b9 i
    | some (.inr i) => tail i
  let formulas : Option (B.caps ⊕ B.caps) →
      I.parent.carrier.carrier → I.child.carrier.carrier
    | none => aRt I
    | some (.inl i) => f0s E i.1 I.child ∘ I.parent.inclusion
    | some (.inr i) => fun _ => I.child.inverse ((E).caps i.1).tip
  have hopen : ∀ j, IsOpen (domains j) := by
    rintro (_ | (i | i))
    · exact I.dFA
    · exact p13 E i.1 I.parent _ _
    · exact (B.p2a i).sdiff
        ((mbp E i.1 (fo7 i.1)).isClosed.preimage
          I.parent.bSV.continuous)
  have afe : ∀ j, ContinuousOn (formulas j) (domains j) := by
    rintro (_ | (i | i))
    · exact (iAT I).continuousOn
    · apply (yub E i.1 I.child
        (B.iBY i)).comp I.parent.aBh.continuous.continuousOn
      intro x hx
      have hm := (drk E i.1 I.parent _ _ x).mp hx
      exact ⟨hm.1, hm.2.1⟩
    · exact continuousOn_const
  have gKI : ∀ i j x, x ∈ domains i → x ∈ domains j →
      formulas i x = formulas j x := by
    intro i j x hxi hxj
    rcases i with _ | (i | i) <;> rcases j with _ | (j | j)
    · rfl
    · exact (p16 j x hxi hxj).symm
    · exact (Set.disjoint_left.mp (p19 j) hxi hxj).elim
    · exact p16 i x hxj hxi
    · by_cases hij : i = j
      · subst j
        rfl
      · exact (Set.disjoint_left.mp (yuk hij) hxi hxj).elim
    · exact p17 i j x hxi hxj
    · exact (Set.disjoint_left.mp (p19 i) hxj hxi).elim
    · exact (p17 j i x hxj hxi).symm
    · by_cases hij : i = j
      · subst j
        rfl
      · exact (Set.disjoint_left.mp (yul hij) hxi hxj).elim
  have hcover : ∀ x, ∃ j, x ∈ domains j := by
    intro x
    by_cases hr : x ∈ I.retained
    · exact ⟨none, hr⟩
    have hx : x ∈ B.root ∪ ⋃ i, B.outward i := B.cover.symm ▸ mem_univ x
    rcases hx with cKq | atQ
    · have hf : x ∈ frontier B.root :=
        (mem_frontier_iff_notMem_interior cKq).mpr (by rwa [← B.c2l])
      rw [B.mbm] at hf
      obtain ⟨i, hi⟩ := mem_iUnion.mp hf
      have hm := (mbk E i.1 I.parent x).mp hi
      refine ⟨some (.inl i), (drk E i.1 I.parent _ _ x).mpr ?_⟩
      refine ⟨hm.1, hm.2.1, ?_, ?_⟩
      · rw [hm.2.2]
        exact neg_lt_zero.mpr (hell i.1)
      · rw [hm.2.2]
        exact hc0 i.1
    · obtain ⟨i, hi⟩ := mem_iUnion.mp atQ
      by_cases hs : I.parent.inclusion x ∈ fo9 E i.1 (b i.1)
      · have hm := (p18 E i.1 (fo7 i.1)).mp hs
        refine ⟨some (.inl i), (drk E i.1 I.parent _ _ x).mpr ?_⟩
        exact ⟨hm.1, hm.2.1, lt_of_lt_of_le (neg_lt_zero.mpr (hell i.1)) hm.2.2.1,
          lt_of_le_of_lt hm.2.2.2 (hbc i.1)⟩
      · exact ⟨some (.inr i), hi, hs⟩
  have p2b : ∀ x, ∃ j, domains j ∈ 𝓝 x := by
    intro x
    obtain ⟨j, hj⟩ := hcover x
    exact ⟨j, (hopen j).mem_nhds hj⟩
  let pieces (j : Option (B.caps ⊕ B.caps)) :
      ContinuousMap (domains j) I.child.carrier.carrier :=
    ⟨fun x => formulas j x, (afe j).domRestrict⟩
  have aiE : ∀ i j x (hi : x ∈ domains i) (hj : x ∈ domains j),
      pieces i ⟨x, hi⟩ = pieces j ⟨x, hj⟩ :=
    fun i j x hi hj => gKI i j x hi hj
  let f := ContinuousMap.liftCover domains pieces aiE p2b
  have hf : ∀ j x (hx : x ∈ domains j), f x = formulas j x := by
    intro j x hx
    exact ContinuousMap.liftCover_coe (S := domains) (φ := pieces)
      (hφ := aiE) (hS := p2b) ⟨x, hx⟩
  have htip (i : Fin (E).w6) : ((E).caps i).tip ∈ ((E).caps i).carrier := by
    rw [← ((E).caps i).image]
    refine ⟨0, ?_, ((E).caps i).cuI⟩
    rw [((E).caps i).domain_eq]
    change D.flow.n5.metric.edist 0 0 ≤ _
    rw [adY.baX]
    exact bot_le
  refine ⟨{
    map := f
    c3r := ?_
    iBT := ?_
    control := gKJ E c
    p1U := yum E c hcell
    jZi := yun E c
    p1Q := ?_ }⟩
  · intro x hx
    rw [hf none x hx]
    exact iBV I hx
  · intro x hx
    obtain ⟨j, hj⟩ := hcover x
    rcases j with _ | (i | i)
    · exact (hx hj).elim
    · refine ⟨i.1, ?_⟩
      rw [hf (some (.inl i)) x hj]
      change I.child.inclusion (f0s E i.1 I.child
        (I.parent.inclusion x)) ∈ ((E).caps i.1).carrier
      rw [yua E i.1 I.child (B.iBY i)]
      have hm := (drk E i.1 I.parent _ _ x).mp hj
      rcases lt_trichotomy (fo8 E i.1 I.parent x) 0 with hneg | hzero | hpos
      · exact (hx (yug i ((drk E i.1 I.parent _ _ x).mpr
          ⟨hm.1, hm.2.1, hm.2.2.1, hneg⟩))).elim
      · exact yt6 E i.1
          ((adY.b2a _).mpr ⟨hm.2.1, hzero⟩)
      · exact yt5 E i.1
          ⟨hm.2.1, hpos, (((E).vP i.1).b9.aa3 _ hm.2.1).2.2⟩
    · refine ⟨i.1, ?_⟩
      rw [hf (some (.inr i)) x hj]
      change I.child.inclusion (I.child.inverse ((E).caps i.1).tip) ∈ ((E).caps i.1).carrier
      obtain ⟨y, hy⟩ := yt9 E i.1 I.child (B.iBY i)
      rw [← hy, I.child.tA, hy]
      exact htip i.1
  · intro x
    obtain ⟨j, hj⟩ := hcover x
    refine ⟨domains j, hopen j, hj, ?_⟩
    rcases j with _ | (i | i)
    · right
      refine ⟨fun y hy => p2c E c
        (interior_subset (I.bUc y hy)), Or.inl subset_rfl⟩
    · right
      refine ⟨fun y hy => yuo E c i.1 hy, Or.inr ?_⟩
      refine ⟨i.1, B.iBY i, ?_, ?_⟩
      · intro y hy
        exact ((drk E i.1 I.parent _ _ y).mp hy).2.1
      · intro y hy
        exact hf (some (.inl i)) y hy
    · left
      exact ⟨I.child.inverse ((E).caps i.1).tip, fun y hy => hf (some (.inr i)) y hy⟩
end Gluing
end PoincareMT.au6
end
section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle ENNReal NNReal
namespace PoincareMT.au6.Transport
variable {M N : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [PreconnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
theorem yvk
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N) (f₀ : C(M, N))
    {L epsilon sigma : ℝ} (hL : 0 ≤ L) (hepsilon : 0 < epsilon) (oO : 0 < sigma)
    (hf₀ : ∀ x y, h.edist (f₀ x) (f₀ y) ≤ ENNReal.ofReal L * g.edist x y) :
    ∃ f : C(M, N), ContMDiff (𝓡 3) (𝓡 3) ∞ f ∧
      ContinuousMap.Homotopic f f₀ ∧
      (∀ x, h.edist (f x) (f₀ x) < ENNReal.ofReal epsilon) ∧
      (∀ x y, h.edist (f x) (f y) ≤ ENNReal.ofReal (L + sigma) * g.edist x y) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : N → Type _) :=
    ⟨⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : MetricSpace M := p2w g
  let : MetricSpace N := p2w h
  let : IsRiemannianManifold (𝓡 3) M := ⟨fun _ _ => rfl⟩
  let : IsRiemannianManifold (𝓡 3) N := ⟨fun _ _ => rfl⟩
  obtain ⟨n, c, rho, margin, aby, hsupp, hsmooth, hcover, hvalid⟩ :=
    g80 (E := EuclideanSpace ℝ (Fin 3))
      (F := EuclideanSpace ℝ (Fin 3)) f₀
  let tolerance : ℝ := min epsilon margin
  have a2B : 0 < tolerance := lt_min hepsilon aby
  let W : Fin n → Set M := fun i => {x | (rho i : M → ℝ) =ᶠ[𝓝 x] 1}
  have hstep : ∀ (i : Fin n) (f : C(M, N)) (B : ℝ), 0 ≤ B →
      (∀ x, h.edist (f x) (f₀ x) < ENNReal.ofReal tolerance) →
      (∀ x y, h.edist (f x) (f y) ≤ ENNReal.ofReal B * g.edist x y) →
      ∀ s e : ℝ, 0 < s → 0 < e →
        ∃ f' : C(M, N),
          (∀ x ∈ W i, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f' x) ∧
          (∀ x, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x →
            ContMDiffAt (𝓡 3) (𝓡 3) ∞ f' x) ∧
          ContinuousMap.Homotopic f' f ∧
          (∀ x, h.edist (f' x) (f x) < ENNReal.ofReal e) ∧
          (∀ x y, h.edist (f' x) (f' y) ≤ ENNReal.ofReal (B + s) * g.edist x y) := by
    intro i f B hB lZ hbound s e hs he
    have yvl : ∀ x, edist (f x) (f₀ x) < ENNReal.ofReal margin := fun x =>
      (lZ x).trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    have zO : LipschitzWith ⟨B, hB⟩ f := by
      intro x y
      have hb := hbound x y
      change edist (f x) (f y) ≤ ENNReal.ofReal B * edist x y at hb
      rw [ENNReal.ofReal_eq_coe_nnreal hB] at hb
      exact hb
    obtain ⟨f', hnew, bs7, hhom, aJy, hlocal⟩ :=
      yvm volume
        (chartAt (EuclideanSpace ℝ (Fin 3)) (c i))
        (chartAt (EuclideanSpace ℝ (Fin 3)) (f₀ (c i)))
        contMDiffOn_chart contMDiffOn_chart_symm
        contMDiffOn_chart contMDiffOn_chart_symm (rho i) (hsmooth i)
        (fun _ => (rho i).mem_Icc)
        (isClosed_tsupport (rho i)).isCompact (hsupp i)
        f (hvalid f yvl i) ⟨B, hB⟩ zO s e hs he
    refine ⟨f', hnew, bs7, hhom, ?_, ?_⟩
    · intro x
      change edist (f' x) (f x) < ENNReal.ofReal e
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff he).mpr (aJy x)
    · apply yvn g h f' (by linarith)
      intro x
      obtain ⟨V, hV, yvo⟩ := hlocal x
      refine ⟨V, hV, fun y hy z hz => ?_⟩
      change edist (f' y) (f' z) ≤ ENNReal.ofReal (B + s) * edist y z
      rw [ENNReal.ofReal_eq_coe_nnreal (add_nonneg hB hs.le)]
      exact yvo hy hz
  obtain ⟨f, hf, hhom, lZ, hbound⟩ :=
    yvp W hcover g.edist h.edist
      (fun y => by
        change edist y y = 0
        exact edist_self y) (fun x y z => by
        change edist x z ≤ edist x y + edist y z
        exact edist_triangle x y z)
      f₀ hL a2B oO hf₀ hstep
  exact ⟨f, hf, hhom, fun x => (lZ x).trans_le
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)), hbound⟩
end PoincareMT.au6.Transport
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def bLV : Prop :=
  ∀ {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M]
    [SimplyConnectedSpace M],
    Nonempty (gwZ (M := M))
def jzI
    (G39 : gwU.{u})
    {g₀ : k5}
    (D : ayb.{u} g₀)
    (K : aO9 D) : Prop :=
  let l8 := Classical.choose G39.comparison
  let izX := Classical.choose_spec G39.comparison
  ∃ cQ : anJ * D.flow.parameters.epsilon ≤ l8,
    K = Classical.choice (izX.2 D cQ)
structure d7E : Prop where
  homotopy : (P : bLV.{u}) →
    (G39 : gwU.{u}) →
    ∃ l8 : ℝ, 0 < l8 ∧
      ∀ {g₀ : k5},
        ∀ D : ayb.{u} g₀,
          anJ * D.flow.parameters.epsilon ≤ l8 →
          ∀ K : aO9 D,
            jzI G39 D K →
              Nonempty (aRf D K)
end PoincareMT
end
section
open Set
universe u
namespace PoincareMT.bPT
variable (F : kW.{u}) {a : ℝ} (ha : a ∈ F.vO)
    [IsEmpty (F.slice a).carrier]
include ha in
theorem maximality (p q : ℝ) (hp : 0 ≤ p)
    (hstart : p = 0 ∨ p ∈ F.lG) (hpq : p < q)
    (hfree : Disjoint F.lG (Ioo p q))
    [Nonempty (slice F a p).carrier]
    (j6 : q ∈ F.lG ∨ q ∉ Ici 0) :
    ∀ L s : ℝ, s < q → ∃ t ∈ Ioo (max p s) q,
      ∃ x : (slice F a t).carrier, L < (connection F a t).iQ x := by
  have hq : q ∈ F.lG := j6.resolve_right
    (fun h => h (hp.trans hpq.le))
  have hqa := F.eTm ha hq
  have hpa : p ≤ a := hpq.le.trans hqa
  have hpD : p ∈ F.vO :=
    F.aJc.out F.zero_mem ha ⟨hp, hpa⟩
  have aFd : Ico p q ⊆ F.vO := fun t ht =>
    F.aJc.out F.zero_mem ha ⟨hp.trans ht.1, ht.2.le.trans hqa⟩
  let : Nonempty (F.slice p).carrier := by
    simpa only [slice, min_eq_left hpa] using
      (inferInstance : Nonempty (slice F a p).carrier)
  intro L s hs
  obtain ⟨t, ht, x, hx⟩ := F.cSO p q hpD hstart hpq aFd hfree
    (Or.inl hq) L s hs
  refine ⟨t, ht, ?_⟩
  change ∃ x : (F.slice (min t a)).carrier,
    L < (F.connection (min t a)).iQ x
  rw [min_eq_left (ht.2.le.trans hqa)]
  exact ⟨x, hx⟩
end PoincareMT.bPT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure dcK {K : agd}
    (p : afC K) (F : kW.{u})
    (O : adG F) (Q : cbO.{u} p)
    (R : bMu p Q) : Prop where
  canonical : apl F (abg O) R.nO
  asd :
    lJ9 F (abg O)
  eTs : ∀ t ∈ bJm p.i, F.parameters.r t = R.nO
  gEv : ∀ t ∈ bJm p.i, F.parameters.kappa t = Q.bv7
  fUm : ∀ t ∈ bJm p.i,
    F.parameters.h t = p.setup.selector.h
      (F.parameters.delta t * F.parameters.r t) (F.parameters.delta t)
  gEw : ∀ t ∈ aOG p, F.parameters.delta t ≤ R.bo1
structure lKz
    (S : afB.{u})
    (N : aKm.{u} S)
    (C : a0R.{u} S N) where
  aflV : ∀ (p : afC S.constants)
    (hp : S.avL p),
    ∀ (F : kW.{u}) (O : adG F),
    wO p.i ≤ O.H →
    O.H < wO (p.i + 1) →
    F.vO = Set.Ico 0 O.H →
    aRq F O.H →
    apF p F O →
    aIo F (abg O) →
    dcK p F O
      (Classical.choice (N.induction p hp))
      (Classical.choice (C.induction p hp)) →
      ∃ E : aC8 F,
        ∃ _old_event_data : fUc E,
        ∃ _terminal_policy : aIo E.extended ({O.H} : Set ℝ),
        ∃ O' : adG E.extended,
          O.H < O'.H ∧
          O'.H ≤ wO (p.i + 1) ∧
          O.H ∈ E.extended.lG ∧
          Disjoint E.extended.lG (Set.Ioo O.H O'.H) ∧
          (O'.H < wO (p.i + 1) →
            E.extended.vO = Set.Ico 0 O'.H ∧
              ∃ next : aRq E.extended O'.H,
                next.start = O.H) ∧
          Set.Ico 0 O'.H ⊆ E.extended.vO ∧
          apF p E.extended O' ∧
          ayj E.extended ∧
          ai7 E.extended ∧
          HEq O'.anT p.setup.anT ∧
          (∀ t ∈ bJm p.i,
            E.extended.parameters.kappa t =
              (Classical.choice (N.induction p hp)).bv7) ∧
          apl E.extended (abg O')
            (Classical.choice (C.induction p hp)).nO ∧
          cBJ E.extended (abg O')
            (Classical.choice (N.induction p hp)).bv7 ∧
          (E.extended.vO = Set.Ico 0 O'.H →
            ∃ next : aRq E.extended O'.H,
              next.start = O.H)
end PoincareMT
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (ffX)
end PoincareMT.M04
end
