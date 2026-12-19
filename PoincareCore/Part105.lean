/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import PoincareCore.Part102
import PoincareCore.Part103
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => LocallyCompactSpace
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => MeasurableSpace
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => ContDiffOn
local notation:max "Qk" => IsCompact
local notation:max "Ql" => ContMDiff
local notation:max "Qm" => ContMDiffOn
local notation:max "Qn" => HasDerivAt
local notation:max "Qo" => BorelSpace
local notation:max "Qp" => HasDerivWithinAt
local notation:max "Qq" => NormedSpace
local notation:max "Qr" => OpenPartialHomeomorph
local notation:max "Qs" => HasCompactSupport
local notation:max "Qt" => RegularSpace
local notation:max "Qu" => Continuous
local notation:max "Qv" => ContMDiffAt
local notation:max "Qw" => MDifferentiableAt
local notation:max "Qx" => ConnectedSpace
local notation:max "Qy" => ContMDiffWithinAt
local notation:max "Qz" => ContDiffAt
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
set_option backward.isDefEq.respectTransparency false in
theorem aeR7
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (A : Compacts U) (B : Compacts V) (q : Nat) :
    arR
        (subset_union_left :
          (A.map (aMQ U V hU)
            (aMQ U V hU).continuous : Set ↥(U ∪ V)) ⊆
          (bim U V hU hV A B : Set ↥(U ∪ V))) q ≫
        cd1 U V hU hV A B q = 0 := by
  unfold cd1
  rw [← Category.assoc, aeRr, zero_comp]
set_option backward.isDefEq.respectTransparency false in
theorem aeR8
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (A : Compacts U) (B : Compacts V) (q : Nat) :
    arR
        (subset_union_right :
          (B.map (aMb U V hV)
            (aMb U V hV).continuous : Set ↥(U ∪ V)) ⊆
          (bim U V hU hV A B : Set ↥(U ∪ V))) q ≫
        cd1 U V hU hV A B q = 0 := by
  unfold cd1
  rw [← Category.assoc, aeRs, zero_comp]
set_option backward.isDefEq.respectTransparency false in
theorem aeR9
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat) :
    aMP (aMQ U V hU)
        (djl U V hU hV) q ≫
      cFQ U V hU hV q = 0 := by
  apply eGF q
  intro A
  rw [← Category.assoc, kEG,
    Category.assoc,
    gj6 U V hU hV q _ A ⊥ subset_union_left,
    ← Category.assoc, Category.assoc,
    aeR7, comp_zero, comp_zero]
set_option backward.isDefEq.respectTransparency false in
theorem aeSa
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat) :
    aMP (aMb U V hV)
        (dwM U V hU hV) q ≫
      cFQ U V hU hV q = 0 := by
  apply eGF q
  intro B
  rw [← Category.assoc, kEG,
    Category.assoc,
    gj6 U V hU hV q _ ⊥ B subset_union_right,
    ← Category.assoc, Category.assoc,
    aeR8, comp_zero, comp_zero]
@[reassoc]
theorem aeR2
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat) :
    b4c U V hU hV q ≫
      cFQ U V hU hV q = 0 := by
  apply biprod.hom_ext'
  · rw [← Category.assoc, b4c, biprod.inl_desc,
      aeR9, comp_zero]
  · rw [← Category.assoc, b4c, biprod.inr_desc,
      aeSa, comp_zero]
set_option backward.isDefEq.respectTransparency false in
theorem aeSb
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (A : Compacts U) (B : Compacts V) (q : Nat) :
    cd1 U V hU hV A B q ≫
      aMP (bZp U V hU)
        (dwL U V hU hV) (q + 1) = 0 := by
  unfold cd1
  rw [Category.assoc, nJI
    (bZp U V hU) (aMQ U V hU)
    (bKF U V hU) _
    (djl U V hU hV) _
    rfl _ _ A inter_subset_left,
    ← Category.assoc, aeRt, zero_comp]
set_option backward.isDefEq.respectTransparency false in
theorem aeSc
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (A : Compacts U) (B : Compacts V) (q : Nat) :
    cd1 U V hU hV A B q ≫
      aMP (bRG U V hV)
        (djk U V hU hV) (q + 1) = 0 := by
  have heq : bKF U V hU =
      (aMb U V hV).comp
        (bRG U V hV) := by
    ext x
    rfl
  unfold cd1
  rw [Category.assoc, nJI
    (bRG U V hV)
    (aMb U V hV)
    (bKF U V hU) _
    (dwM U V hU hV) _
    heq _ _ B inter_subset_right,
    ← Category.assoc, aeRu, zero_comp]
theorem aeSd
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (A : Compacts U) (B : Compacts V) (q : Nat) :
    cd1 U V hU hV A B q ≫
      cjW U V hU hV (q + 1) = 0 := by
  apply biprod.hom_ext
  · rw [Category.assoc, cjW, biprod.lift_fst,
      aeSb, zero_comp]
  · rw [Category.assoc, cjW, biprod.lift_snd,
      Preadditive.comp_neg, aeSc,
      neg_zero, zero_comp]
@[reassoc]
theorem aeRT
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat) :
    cFQ U V hU hV q ≫
      cjW U V hU hV (q + 1) = 0 := by
  apply eGF q
  intro P
  obtain ⟨AB, hAB⟩ := g5k U V hU hV P
  rw [← Category.assoc,
    gj6 U V hU hV q P AB.1 AB.2 hAB,
    Category.assoc, aeSd,
    comp_zero, comp_zero]
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {I Y W : Type u} [Qb I] [Qb Y] [Qb W]
theorem aeRR
    [T2Space W] (f : C(I, W)) (hf : _root_.Topology.IsOpenEmbedding f) (q : Nat)
    (z : a6e I q) :
    ∃ (S : Compacts I) (c : aRE (f '' (S : Set I)) q),
      cNQ f hf (S.map f f.continuous)
        (image_subset_range _ _) q c = z := by
  obtain ⟨S, a, ha⟩ := kEw q z
  let e := a45 f hf S q
  refine ⟨S, e.inv a, ?_⟩
  have he := congrArg (fun k => k.hom (e.inv a))
    (aeR3 f hf S (image_subset_range _ _) q)
  have hcancel : e.hom (e.inv a) = a :=
    congrArg (fun k => k.hom a) e.inv_hom_id
  exact he.trans ((congrArg (aJr S q).hom hcancel).trans ha)
theorem aeR4
    [T2Space W] (g : C(Y, W)) (hg : _root_.Topology.IsOpenEmbedding g)
    (R : Compacts W) (A : Compacts Y)
    (hRA : (R : Set W) ⊆ g '' (A : Set Y)) (q : Nat)
    (c : aRE (R : Set W) q)
    (hc : aJr A q
      ((a45 g hg A q).hom
        (arR hRA q c)) = 0) :
    ∃ (A' : Compacts Y) (hAA' : A ≤ A'),
      arR (hRA.trans (image_mono hAA')) q c = 0 := by
  obtain ⟨A', hAA', hzero⟩ := (nJr _).mp hc
  refine ⟨A', hAA', ?_⟩
  let e := a45 g hg A' q
  have hn := congrArg (fun k => k.hom (arR hRA q c))
    (jcW g hg hAA' q)
  have hcomp := congrArg (fun k => k.hom c)
    (c6T hRA (image_mono hAA') q)
  have hz : e.hom
      (arR (hRA.trans (image_mono hAA')) q c) = 0 :=
    (congrArg e.hom.hom hcomp.symm).trans (hn.trans hzero)
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  simpa only [map_zero] using hz
theorem sk2
    [T2Space Y] [T2Space W]
    (f : C(I, Y)) (g : C(Y, W)) (t : C(I, W))
    (hf : _root_.Topology.IsOpenEmbedding f) (hg : _root_.Topology.IsOpenEmbedding g)
    (ht : _root_.Topology.IsOpenEmbedding t) (heq : t = g.comp f)
    (R : Compacts W) (hR : (R : Set W) ⊆ Set.range t)
    (A : Compacts Y) (hRA : (R : Set W) ⊆ g '' (A : Set Y)) (q : Nat)
    (c : aRE (R : Set W) q)
    (hc : aMP f hf q
      (cNQ t ht R hR q c) = 0) :
    ∃ (A' : Compacts Y) (hAA' : A ≤ A'),
      arR (hRA.trans (image_mono hAA')) q c = 0 := by
  have he := congrArg (fun k => k.hom c)
    (nJI f g t hf hg ht heq R hR A hRA q)
  exact aeR4
    g hg R A hRA q c (he.symm.trans hc)
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u v
namespace Poincare.Topology
variable {Y : Type u} [Qb Y] [T2Space Y] [Qt Y]
  [Qc Y]
  (hDX : ∀ L : Set Y, Qk L → aTK L 3)
  (aln : ∀ x : Y, aiG ({x} : Set Y) 3)
  (avN : ∀ x : Y, ∃ B : Set Y, IsOpen B ∧ x ∈ B ∧
    ∃ c : aiG B 3, ∀ y : Y, ∀ hy : y ∈ B,
      ahH (singleton_subset_iff.mpr hy) 3 c = aln y)
private def cxS {A B : Set Y} (hAB : A ⊆ B) : C(A, B) :=
  ⟨fun x => ⟨x.1, hAB x.2⟩,
    continuous_subtype_val.subtype_mk (fun x => hAB x.property)⟩
private theorem emn
    {Y : Type u} [Qb Y] [T2Space Y] [Qt Y]
    [Qc Y]
    {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B) (hAB : A ⊆ B) :
    _root_.Topology.IsOpenEmbedding (cxS hAB) := by
  apply _root_.Topology.IsOpenEmbedding.of_comp (cxS hAB)
    (hB.isOpenEmbedding_subtypeVal)
  have hfun : (Subtype.val : B → Y) ∘ cxS hAB =
      (Subtype.val : A → Y) := by
    funext x
    rfl
  rw [hfun]
  exact hA.isOpenEmbedding_subtypeVal
private theorem nKi
    {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B) (hAB : A ⊆ B)
    [Qc A] [Qc B]
    (K : Compacts A) :
    homologyMap (aFZ (cxS hAB)
      (emn hA hB hAB).injective (K : Set A)) 3
        (aBO
          (an8 A hDX hA)
          (akm hA
            aln)
          K
          (an9 hA
            aln
            avN)) =
      aBO
        (an8 B hDX hB)
        (akm hB
          aln)
        (K.map (cxS hAB) (cxS hAB).continuous)
        (an9 hB
          aln
          avN) := by
  refine gkf
    (an8 A hDX hA)
    (an8 B hDX hB)
    (akm hA
      aln)
    (akm hB
      aln)
    (an9 hA
      aln
      avN)
    (an9 hB
      aln
      avN)
    (cxS hAB) (emn hA hB hAB) ?_ K
  intro x
  have hc := gkg
    (cxS hAB) (bsi B)
    (emn hA hB hAB)
    (d2g B hB)
    aln x
  have hval : (bsi B).comp (cxS hAB) =
      bsi A := by
    ext y
    simp [bsi, cxS]
  have aoV :
      akm hA
          aln x =
        bNV (cxS hAB)
          (emn hA hB hAB)
          (akm hB
            aln) x := by
    rw [akm, akm]
    simpa only [hval] using hc
  rw [aoV]
  simpa [akm] using
    (dKY (cxS hAB)
      (emn hA hB hAB)
      (akm hB
        aln) x)
private theorem aeTh
    {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B) (hAB : A ⊆ B)
    [Qc A] [Qc B] :
    a7q
        (an8 A hDX hA)
        (akm hA
          aln)
        (an9 hA
          aln
          avN) ≫
        homologyMap (aju.map
          (TopCat.ofHom (cxS hAB))) 1 =
      aMP (cxS hAB)
        (emn hA hB hAB) 2 ≫
        a7q
          (an8 B hDX hB)
          (akm hB
            aln)
          (an9 hB
            aln
            avN) :=
  fB4
    (an8 A hDX hA)
    (an8 B hDX hB)
    (akm hA
      aln)
    (akm hB
      aln)
    (an9 hA
      aln
      avN)
    (an9 hB
      aln
      avN)
    (cxS hAB) (emn hA hB hAB)
    (nKi hDX aln avN hA hB hAB)
private theorem aeTi
    {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B) (hAB : A ⊆ B)
    [Qc A] [Qc B] :
    beP
        (an8 A hDX hA)
        (akm hA
          aln)
        (an9 hA
          aln
          avN) ≫
        homologyMap (aju.map
          (TopCat.ofHom (cxS hAB))) 0 =
      aMP (cxS hAB)
        (emn hA hB hAB) 3 ≫
        beP
          (an8 B hDX hB)
          (akm hB
            aln)
          (an9 hB
            aln
            avN) :=
  fB3
    (an8 A hDX hA)
    (an8 B hDX hB)
    (akm hA
      aln)
    (akm hB
      aln)
    (an9 hA
      aln
      avN)
    (an9 hB
      aln
      avN)
    (cxS hAB) (emn hA hB hAB)
    (nKi hDX aln avN hA hB hAB)
private theorem eGN
    {Y : Type u} [Qb Y] [T2Space Y] [Qt Y]
    [Qc Y]
    {I : Type v} (U : I → Set Y) (i : I) (hU : ∀ j, IsOpen (U j)) :
    _root_.Topology.IsOpenEmbedding (cqB U i) := by
  let B : Set Y := ⋃ j, U j
  apply _root_.Topology.IsOpenEmbedding.of_comp
    (cqB U i) (isOpen_iUnion hU).isOpenEmbedding_subtypeVal
  change _root_.Topology.IsOpenEmbedding (bsi (U i))
  exact (hU i).isOpenEmbedding_subtypeVal
private theorem jdf
    {I : Type v} (U : I → Set Y) (i : I) (hU : ∀ j, IsOpen (U j))
    [Qc (U i)] [Qc (⋃ j, U j)]
    (K : Compacts (U i)) :
    homologyMap (aFZ (cqB U i)
      (eGN U i hU).injective (K : Set (U i))) 3
        (aBO
          (an8 (U i) hDX (hU i))
          (akm (hU i)
            aln) K
          (an9 (hU i)
            aln
            avN)) =
      aBO
        (an8 (⋃ j, U j) hDX
          (isOpen_iUnion hU))
        (akm (isOpen_iUnion hU)
          aln)
        (K.map (cqB U i)
          (cqB U i).continuous)
        (an9 (isOpen_iUnion hU)
          aln
          avN) := by
  exact nKi hDX aln avN (hU i) (isOpen_iUnion hU)
    (fun x hx => mem_iUnion.mpr ⟨i, hx⟩) K
set_option maxHeartbeats 800000 in
private theorem sl8
    {X : Type u} [Qb X] {I : Type v} [Nonempty I]
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hdir : Directed (fun A B : Set X => A ⊆ B) U)
    (i : I) (n : Nat) (b : ayQ (U i) n)
    (hb : g5n U i n b = 0) :
    ∃ (j : I) (hij : U i ⊆ U j),
      homologyMap (aCF hij) n b = 0 := by
  let B : Set X := ⋃ j, U j
  let hIB : U i ⊆ B := fun x hx => mem_iUnion.mpr ⟨i, hx⟩
  let F : zY (U i) ⟶ zY B := aCF hIB
  obtain ⟨z, hz⟩ :=
    (ModuleCat.epi_iff_surjective ((zY (U i)).homologyπ n)).mp inferInstance b
  have hzero : (zY B).homologyπ n
      (HomologicalComplex.cyclesMap F n z) = 0 := by
    have he := congrArg (fun f => f z)
      (HomologicalComplex.homologyπ_naturality (φ := F) (i := n))
    change homologyMap F n ((zY (U i)).homologyπ n z) =
      (zY B).homologyπ n (HomologicalComplex.cyclesMap F n z) at he
    rw [hz] at he
    rw [← aeSG U i n, hb] at he
    exact he.symm
  obtain ⟨e, he⟩ :=
    (slu (zY B) n
      (HomologicalComplex.cyclesMap F n z)).mp hzero
  have b52 : (zY B).d (n + 1) n e =
      F.f n ((zY (U i)).iCycles n z) := by
    have hi := congrArg (fun f => f z)
      (HomologicalComplex.cyclesMap_i F n)
    change (zY B).iCycles n (HomologicalComplex.cyclesMap F n z) =
      F.f n ((zY (U i)).iCycles n z) at hi
    exact he.trans hi
  let W : I → Set B := fun j => (Subtype.val : B → X) ⁻¹' U j
  have hW : ∀ j, IsOpen (W j) := by
    intro j
    exact (hU j).preimage continuous_subtype_val
  classical
  let E := (aCU B (n + 1) e).support
  let K : Set B := ⋃ s ∈ E, Set.range s
  have hKcompact : Qk K := by
    exact E.isCompact_biUnion (fun s _ => isCompact_range s.continuous)
  have eZd : K ⊆ ⋃ j, W j := by
    intro x hx
    obtain ⟨s, hs, y, rfl⟩ := Set.mem_iUnion₂.mp hx
    have hy : (s y : X) ∈ ⋃ j, U j := by
      exact (s y).property
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨j, hj⟩
  obtain ⟨j₀, hj₀⟩ := hKcompact.elim_directed_cover W hW eZd (by
    intro j k
    obtain ⟨l, hjl, hkl⟩ := hdir j k
    exact ⟨l, fun x hx => hjl hx, fun x hx => hkl hx⟩)
  obtain ⟨j, hij, hj₀j⟩ := hdir i j₀
  have hUj : U j₀ ⊆ U j := hj₀j
  have hKj : K ⊆ W j := by
    intro x hx
    exact hUj (hj₀ hx)
  let hJB : U j ⊆ B := fun x hx => mem_iUnion.mpr ⟨j, hx⟩
  have i5p : ∀ s ∈ (aCU B (n + 1) e).support,
      Set.range ((⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)).comp s) ⊆ U j := by
    intro s hs y hy
    obtain ⟨x, rfl⟩ := hy
    exact hKj (Set.mem_iUnion₂.mpr ⟨s, hs, ⟨x, rfl⟩⟩)
  obtain ⟨e', he'⟩ :=
    slr hJB (n + 1) e i5p
  have hdd : (zY (U j)).d (n + 1) n e' =
      (aCF hij).f n ((zY (U i)).iCycles n z) := by
    apply fBK hJB n
    have hcomm := congrArg (fun q => q e')
      ((aCF hJB).comm (n + 1) n)
    change (zY B).d (n + 1) n
        ((aCF hJB).f (n + 1) e') =
      (aCF hJB).f n
        ((zY (U j)).d (n + 1) n e') at hcomm
    have hcomp := congrArg (fun f => f.f (n + 1))
      (c6Q hJB)
    have hcomp' := congrArg (fun q => q e') hcomp
    change (ahU B).f (n + 1)
        ((aCF hJB).f (n + 1) e') =
      (ahU (U j)).f (n + 1) e' at hcomp'
    rw [he', b52] at hcomm
    have hchain : aCF hij ≫ aCF hJB = F := by
      change aju.map (cEg hij) ≫
          aju.map (cEg hJB) =
        aju.map (cEg hIB)
      rw [← aju.map_comp]
      congr 1
    have aeTk := congrArg (fun q => q.f n) hchain
    have iIG := congrArg
      (fun q => q ((zY (U i)).iCycles n z)) aeTk
    change (aCF hJB).f n
        ((aCF hij).f n
          ((zY (U i)).iCycles n z)) =
      F.f n ((zY (U i)).iCycles n z) at iIG
    exact hcomm.symm.trans iIG.symm
  let zj : (zY (U j)).cycles n :=
    HomologicalComplex.cyclesMap (aCF hij) n z
  have hzj : (zY B).homologyπ n
      (HomologicalComplex.cyclesMap (aCF hJB) n zj) = 0 := by
    have hchain : aCF hij ≫ aCF hJB = F := by
      change aju.map (cEg hij) ≫
          aju.map (cEg hJB) =
        aju.map (cEg hIB)
      rw [← aju.map_comp]
      congr 1
    have bap : HomologicalComplex.cyclesMap (aCF hJB) n zj =
        HomologicalComplex.cyclesMap F n z := by
      dsimp [zj]
      have hc := congrArg (fun q => q z)
        (HomologicalComplex.cyclesMap_comp
          (aCF hij) (aCF hJB) n)
      change (HomologicalComplex.cyclesMap
          (aCF hij ≫ aCF hJB) n) z =
        (HomologicalComplex.cyclesMap (aCF hJB) n)
          ((HomologicalComplex.cyclesMap (aCF hij) n) z) at hc
      rw [← hc]
      rw [hchain]
    rw [bap]
    exact hzero
  have hmap : homologyMap (aCF hij) n b =
      (zY (U j)).homologyπ n zj := by
    have heq := congrArg (fun f => f z)
      (HomologicalComplex.homologyπ_naturality
        (φ := aCF hij) (i := n))
    change homologyMap (aCF hij) n
        ((zY (U i)).homologyπ n z) =
      (zY (U j)).homologyπ n zj at heq
    rw [← hz]
    exact heq
  refine ⟨j, hij, ?_⟩
  rw [hmap]
  apply (slu (zY (U j)) n zj).mpr
  have aeTl : (zY (U j)).iCycles n zj =
      (aCF hij).f n ((zY (U i)).iCycles n z) := by
    exact congrArg (fun q => q z)
      (HomologicalComplex.cyclesMap_i (aCF hij) n)
  exact ⟨e', hdd.trans aeTl.symm⟩
theorem aeTm
    {I : Type v} [Nonempty I] (U : I → Set Y)
    (hU : ∀ i, IsOpen (U i))
    (hdir : Directed (fun A B : Set Y => A ⊆ B) U)
    (agz : ∀ i, cv5 hDX aln avN (U i) (hU i)) :
    cv5 hDX aln avN (⋃ i, U i) (isOpen_iUnion hU) := by
  let B : Set Y := ⋃ i, U i
  let hB : IsOpen B := isOpen_iUnion hU
  let : Qc B := hB.locallyCompactSpace
  dsimp [cv5] at agz ⊢
  let d1B := bJW
    (an8 B hDX hB)
    (akm hB
      aln)
    (an9 hB
      aln
      avN)
  let d2B := a7q
    (an8 B hDX hB)
    (akm hB
      aln)
    (an9 hB
      aln
      avN)
  let d3B := beP
    (an8 B hDX hB)
    (akm hB
      aln)
    (an9 hB
      aln
      avN)
  have hd1 : Function.Surjective d1B := by
    intro y
    obtain ⟨i, yi, hy⟩ := nJS U hU hdir 2 y
    let : Qc (U i) := (hU i).locallyCompactSpace
    obtain ⟨xi, hxi⟩ := (ModuleCat.epi_iff_surjective _).mp (agz i).1 yi
    let f := cqB U i
    let hf := eGN U i hU
    have hn := kES
      (an8 (U i) hDX (hU i))
      (an8 B hDX hB)
      (akm (hU i)
        aln)
      (akm hB
        aln)
      (an9 (hU i)
        aln
        avN)
      (an9 hB
        aln
        avN)
      f hf (jdf hDX aln avN U i hU)
    refine ⟨(aMP f hf 1).hom xi, ?_⟩
    have heval := congrArg (fun g => g xi) hn
    change homologyMap (aju.map (TopCat.ofHom f)) 2
        ((bJW
          (an8 (U i) hDX (hU i))
          (akm (hU i)
            aln)
          (an9 (hU i)
            aln
            avN)) xi) =
      d1B ((aMP f hf 1).hom xi) at heval
    rw [hxi] at heval
    exact heval.symm.trans hy
  have hd2 : IsIso d2B := by
    apply (ConcreteCategory.isIso_iff_bijective d2B).mpr
    constructor
    · intro x y hxy
      obtain ⟨i, zi, hzi⟩ :=
        kEF U hU hdir 2 (x - y)
      let : Qc (U i) := (hU i).locallyCompactSpace
      let d2i := a7q
        (an8 (U i) hDX (hU i))
        (akm (hU i)
          aln)
        (an9 (hU i)
          aln
          avN)
      let f := cqB U i
      let hf := eGN U i hU
      have hn := fB4
        (an8 (U i) hDX (hU i))
        (an8 B hDX hB)
        (akm (hU i)
          aln)
        (akm hB
          aln)
        (an9 (hU i)
          aln
          avN)
        (an9 hB
          aln
          avN)
        f hf (jdf hDX aln avN U i hU)
      have hz : d2B (x - y) = 0 := by
        rw [map_sub, hxy, sub_self]
      have heval := congrArg (fun g => g zi) hn
      change homologyMap (aju.map (TopCat.ofHom f)) 1
          (d2i zi) =
        d2B ((aMP f hf 2).hom zi) at heval
      rw [hzi] at heval
      have fY1 : g5n U i 1 (d2i zi) = 0 := by
        change homologyMap (aju.map (TopCat.ofHom f)) 1 (d2i zi) = 0
        exact heval.trans hz
      obtain ⟨j, hij, nKk⟩ :=
        sl8 U hU hdir i 1
          (d2i zi) fY1
      let : Qc (U j) := (hU j).locallyCompactSpace
      let d2j := a7q
        (an8 (U j) hDX (hU j))
        (akm (hU j)
          aln)
        (an9 (hU j)
          aln
          avN)
      let fij := cxS hij
      let hfij := emn (hU i) (hU j) hij
      have iPD := aeTh hDX aln avN (hU i) (hU j) hij
      let xj := (aMP fij hfij 2).hom zi
      have eg0 := congrArg (fun g => g zi) iPD
      change homologyMap (aju.map (TopCat.ofHom fij)) 1
          (d2i zi) = d2j xj at eg0
      have htop : TopCat.ofHom fij = cEg hij := by
        ext x
        rfl
      have nKl : aju.map (TopCat.ofHom fij) =
          aCF hij := by
        rw [aCF, htop]
      have nKm : d2j xj = 0 := by
        calc
          d2j xj = homologyMap (aju.map (TopCat.ofHom fij)) 1
              (d2i zi) := eg0.symm
          _ = 0 := by rw [nKl]; exact nKk
      let : IsIso d2j := (agz j).2.1
      have nKn : xj = 0 := by
        apply (ModuleCat.mono_iff_injective d2j).mp
        · infer_instance
        · simpa using nKm
      let fjB := cqB U j
      let gkh := eGN U j hU
      let fiB := cqB U i
      let jdj := eGN U i hU
      have nKo :
          aMP fij hfij 2 ≫
              aMP fjB gkh 2 =
            aMP fiB jdj 2 := by
        have hc := g5i fij fjB hfij gkh 2
        have hfun : fjB.comp fij = fiB := by
          ext x
          rfl
        simpa [hfun]
          using hc
      have cmk := congrArg (fun g => g zi) nKo
      change (aMP fjB gkh 2).hom xj =
          (aMP fiB jdj 2).hom zi at cmk
      rw [hzi] at cmk
      rw [nKn, map_zero] at cmk
      exact sub_eq_zero.mp cmk.symm
    · intro y
      obtain ⟨i, yi, hy⟩ := nJS U hU hdir 1 y
      let : Qc (U i) := (hU i).locallyCompactSpace
      let d2i := a7q
        (an8 (U i) hDX (hU i))
        (akm (hU i)
          aln)
        (an9 (hU i)
          aln
          avN)
      let : IsIso d2i := (agz i).2.1
      obtain ⟨xi, hxi⟩ :=
        (ModuleCat.epi_iff_surjective d2i).mp inferInstance yi
      let f := cqB U i
      let hf := eGN U i hU
      have hn := fB4
        (an8 (U i) hDX (hU i))
        (an8 B hDX hB)
        (akm (hU i)
          aln)
        (akm hB
          aln)
        (an9 (hU i)
          aln
          avN)
        (an9 hB
          aln
          avN)
        f hf (jdf hDX aln avN U i hU)
      refine ⟨(aMP f hf 2).hom xi, ?_⟩
      have heval := congrArg (fun g => g xi) hn
      change homologyMap (aju.map (TopCat.ofHom f)) 1
          (d2i xi) =
        d2B ((aMP f hf 2).hom xi) at heval
      rw [hxi] at heval
      exact heval.symm.trans hy
  have hd3 : IsIso d3B := by
    apply (ConcreteCategory.isIso_iff_bijective d3B).mpr
    constructor
    · intro x y hxy
      obtain ⟨i, zi, hzi⟩ :=
        kEF U hU hdir 3 (x - y)
      let : Qc (U i) := (hU i).locallyCompactSpace
      let d3i := beP
        (an8 (U i) hDX (hU i))
        (akm (hU i)
          aln)
        (an9 (hU i)
          aln
          avN)
      let f := cqB U i
      let hf := eGN U i hU
      have hn := fB3
        (an8 (U i) hDX (hU i))
        (an8 B hDX hB)
        (akm (hU i)
          aln)
        (akm hB
          aln)
        (an9 (hU i)
          aln
          avN)
        (an9 hB
          aln
          avN)
        f hf (jdf hDX aln avN U i hU)
      have hz : d3B (x - y) = 0 := by
        rw [map_sub, hxy, sub_self]
      have heval := congrArg (fun g => g zi) hn
      change homologyMap (aju.map (TopCat.ofHom f)) 0
          (d3i zi) =
        d3B ((aMP f hf 3).hom zi) at heval
      rw [hzi] at heval
      have fY1 : g5n U i 0 (d3i zi) = 0 := by
        change homologyMap (aju.map (TopCat.ofHom f)) 0 (d3i zi) = 0
        exact heval.trans hz
      obtain ⟨j, hij, nKk⟩ :=
        sl8 U hU hdir i 0
          (d3i zi) fY1
      let : Qc (U j) := (hU j).locallyCompactSpace
      let d3j := beP
        (an8 (U j) hDX (hU j))
        (akm (hU j)
          aln)
        (an9 (hU j)
          aln
          avN)
      let fij := cxS hij
      let hfij := emn (hU i) (hU j) hij
      have iPD := aeTi hDX aln avN (hU i) (hU j) hij
      let xj := (aMP fij hfij 3).hom zi
      have eg0 := congrArg (fun g => g zi) iPD
      change homologyMap (aju.map (TopCat.ofHom fij)) 0
          (d3i zi) = d3j xj at eg0
      have htop : TopCat.ofHom fij = cEg hij := by
        ext x
        rfl
      have nKl : aju.map (TopCat.ofHom fij) =
          aCF hij := by
        rw [aCF, htop]
      have nKm : d3j xj = 0 := by
        calc
          d3j xj = homologyMap (aju.map (TopCat.ofHom fij)) 0
              (d3i zi) := eg0.symm
          _ = 0 := by rw [nKl]; exact nKk
      let : IsIso d3j := (agz j).2.2.1
      have nKn : xj = 0 := by
        apply (ModuleCat.mono_iff_injective d3j).mp
        · infer_instance
        · simpa using nKm
      let fjB := cqB U j
      let gkh := eGN U j hU
      let fiB := cqB U i
      let jdj := eGN U i hU
      have nKo :
          aMP fij hfij 3 ≫
              aMP fjB gkh 3 =
            aMP fiB jdj 3 := by
        have hc := g5i fij fjB hfij gkh 3
        have hfun : fjB.comp fij = fiB := by
          ext x
          rfl
        simpa [hfun] using hc
      have cmk := congrArg (fun g => g zi) nKo
      change (aMP fjB gkh 3).hom xj =
          (aMP fiB jdj 3).hom zi at cmk
      rw [hzi] at cmk
      rw [nKn, map_zero] at cmk
      exact sub_eq_zero.mp cmk.symm
    · intro y
      obtain ⟨i, yi, hy⟩ := nJS U hU hdir 0 y
      let : Qc (U i) := (hU i).locallyCompactSpace
      let d3i := beP
        (an8 (U i) hDX (hU i))
        (akm (hU i)
          aln)
        (an9 (hU i)
          aln
          avN)
      let : IsIso d3i := (agz i).2.2.1
      obtain ⟨xi, hxi⟩ :=
        (ModuleCat.epi_iff_surjective d3i).mp inferInstance yi
      let f := cqB U i
      let hf := eGN U i hU
      have hn := fB3
        (an8 (U i) hDX (hU i))
        (an8 B hDX hB)
        (akm (hU i)
          aln)
        (akm hB
          aln)
        (an9 (hU i)
          aln
          avN)
        (an9 hB
          aln
          avN)
        f hf (jdf hDX aln avN U i hU)
      refine ⟨(aMP f hf 3).hom xi, ?_⟩
      have heval := congrArg (fun g => g xi) hn
      change homologyMap (aju.map (TopCat.ofHom f)) 0
          (d3i xi) =
        d3B ((aMP f hf 3).hom xi) at heval
      rw [hxi] at heval
      exact heval.symm.trans hy
  have hd4 : ∀ q, 4 ≤ q → IsZero (a6e B q) := by
    intro q hq
    let : Subsingleton (a6e B q) := by
      constructor
      intro a b
      obtain ⟨i, ai, hai⟩ :=
        kEF U hU hdir q a
      obtain ⟨j, bj, hbj⟩ :=
        kEF U hU hdir q b
      let : Qc (U i) := (hU i).locallyCompactSpace
      let : Qc (U j) := (hU j).locallyCompactSpace
      let : Subsingleton (a6e (U i) q) :=
        ModuleCat.subsingleton_of_isZero ((agz i).2.2.2 q hq)
      let : Subsingleton (a6e (U j) q) :=
        ModuleCat.subsingleton_of_isZero ((agz j).2.2.2 q hq)
      have m9A : ai = 0 := Subsingleton.elim _ _
      have hbj0 : bj = 0 := Subsingleton.elim _ _
      rw [← hai, ← hbj, m9A, hbj0, map_zero, map_zero]
    exact ModuleCat.isZero_of_subsingleton _
  exact ⟨(ModuleCat.epi_iff_surjective d1B).mpr hd1, hd2, hd3, hd4⟩
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory HomologicalComplex Limits TopologicalSpace Set
namespace Poincare.Topology
private theorem aeTF
    {X : Type} [Qb X] {K L : Set X} {n : Nat}
    (hKL : K ⊆ L) (hEq : K = L) :
    IsIso (ahH hKL n) := by
  subst L
  have hh : hKL = Set.Subset.refl K := Subsingleton.elim _ _
  rw [hh]
  change IsIso (homologyMap (aP0 (Set.Subset.refl K)) n)
  have hrest : aP0 (Set.Subset.refl K) = 𝟙 _ := by
    apply (cancel_epi (agk Kᶜ)).mp
    rw [bBa]
    rfl
  rw [hrest, homologyMap_id]
  infer_instance
private theorem aeTG
    {X : Type} [Qb X] [T2Space X] [Qt X]
    [Qc X]
    (aln : ∀ x : X, aiG ({x} : Set X) 3) (x : X) :
    bNV (ContinuousMap.id X)
      _root_.Topology.IsOpenEmbedding.id aln x = aln x := by
  have hf : Function.Injective (ContinuousMap.id X) := fun _ _ h => h
  have hIK : (ContinuousMap.id X) '' ({x} : Set X) ⊆ ({x} : Set X) := by
    rintro y ⟨z, hz, rfl⟩
    exact hz
  have hchain : aFZ (ContinuousMap.id X) hf
      ({x} : Set X) = aP0 hIK := by
    apply (cancel_epi (agk ({x} : Set X)ᶜ)).mp
    rw [eFr, bBa]
    change aju.map (𝟙 (TopCat.of X)) ≫ _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  let : IsIso (homologyMap (aFZ
      (ContinuousMap.id X) hf ({x} : Set X)) 3) :=
    e6N (ContinuousMap.id X)
      _root_.Topology.IsOpenEmbedding.id ⟨{x}, isCompact_singleton⟩ 3
  change inv (homologyMap (aFZ
    (ContinuousMap.id X) hf ({x} : Set X)) 3)
    (ahH hIK 3 (aln x)) = aln x
  have hm := congrArg (fun m => homologyMap m 3) hchain
  change inv (homologyMap (aFZ
    (ContinuousMap.id X) hf ({x} : Set X)) 3)
    (homologyMap (aP0 hIK) 3 (aln x)) = aln x
  rw [← hm]
  exact IsIso.hom_inv_id_apply
    (homologyMap (aFZ
      (ContinuousMap.id X) hf ({x} : Set X)) 3) (aln x)
private theorem aeTH
    {X Y : Type} [Qb X] [Qb Y]
    [T2Space X] [T2Space Y] [Qt X] [Qt Y]
    [Qc X] [Qc Y]
    (e : X ≃ₜ Y)
    (aln : ∀ x : X, aiG ({x} : Set X) 3) (x : X) :
    bNV e e.isOpenEmbedding
      (bNV (e.symm : C(Y, X)) e.symm.isOpenEmbedding aln)
      x = aln x := by
  have hc := gkg
    (e : C(X, Y)) (e.symm : C(Y, X)) e.isOpenEmbedding e.symm.isOpenEmbedding
    aln x
  have hcomp : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X := by
    ext y
    simp
  have hc' : bNV (ContinuousMap.id X)
      _root_.Topology.IsOpenEmbedding.id aln x =
      bNV e e.isOpenEmbedding
        (bNV (e.symm : C(Y, X)) e.symm.isOpenEmbedding aln) x := by
    simpa only [hcomp] using hc
  rw [aeTG] at hc'
  exact hc'.symm
private theorem smb
    {X Y : Type} [Qb X] [Qb Y]
    [T2Space X] [T2Space Y] [Qt X] [Qt Y]
    [Qc X]
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (aeTI : ∀ y : Y, ∃ g : Int ≃ₗ[Int]
      aiG ({y} : Set Y) 3, g 1 = ade y)
    (x : X) :
    ∃ g : Int ≃ₗ[Int] aiG ({x} : Set X) 3,
      g 1 = bNV f hf ade x := by
  let hval : f '' ({x} : Set X) ⊆ ({f x} : Set Y) := by
    rintro y ⟨z, hz, rfl⟩
    rw [mem_singleton_iff] at hz ⊢
    subst z
    rfl
  let himage : f '' ({x} : Set X) = ({f x} : Set Y) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_singleton_iff] at hz ⊢
      subst z
      rfl
    · intro hy
      rw [mem_singleton_iff] at hy
      subst y
      exact ⟨x, mem_singleton _, rfl⟩
  let r := ahH hval 3
  let : IsIso r := aeTF hval himage
  let m := homologyMap (aFZ f hf.injective
    ({x} : Set X)) 3
  let : IsIso m := e6N f hf
    ⟨{x}, isCompact_singleton⟩ 3
  obtain ⟨g, hg⟩ := aeTI (f x)
  refine ⟨g.trans (asIso r).toLinearEquiv |>.trans (asIso m).symm.toLinearEquiv, ?_⟩
  apply (ModuleCat.mono_iff_injective m).mp inferInstance
  dsimp
  rw [IsIso.inv_hom_id_apply]
  rw [dKY, hg]
private abbrev E := Qa Real (Fin 3)
set_option maxHeartbeats 3000000 in
theorem aeTJ
    {X : Type} [Qb X] [T2Space X] [Qt X]
    [Qc X]
    (hDX : ∀ L : Set X, Qk L → aTK L 3)
    (aln : ∀ x : X, aiG ({x} : Set X) 3)
    (avN : ∀ x : X, ∃ B : Set X, IsOpen B ∧ x ∈ B ∧
      ∃ c : aiG B 3, ∀ y : X, ∀ hy : y ∈ B,
        ahH (singleton_subset_iff.mpr hy) 3 c = aln y)
    (iJG : ∀ x : X, ∃ g : Int ≃ₗ[Int]
      aiG ({x} : Set X) 3, g 1 = aln x)
    (U : Set X) (hU : IsOpen U) (e : U ≃ₜ E) :
    cv5 hDX aln avN U hU := by
  let : Qc U := hU.locallyCompactSpace
  let ec : C(U, E) := e
  let hDU := an8 U hDX hU
  let cd3 := akm hU aln
  let csl := an9 hU aln avN
  let bHv := bNV (e.symm : C(E, U))
    e.symm.isOpenEmbedding cd3
  let bZH := ntG
    (e.symm : C(E, U)) e.symm.isOpenEmbedding cd3 csl
  have aeTK : ∀ x : U, ∃ g : Int ≃ₗ[Int]
      aiG ({x} : Set U) 3, g 1 = cd3 x := by
    intro x
    simpa [cd3, akm] using
      (smb (bsi U)
        (d2g U hU) aln iJG x)
  have aeTL : ∃ g : Int ≃ₗ[Int]
      aiG ({0} : Set E) 3, g 1 = bHv 0 := by
    obtain ⟨g, hg⟩ := smb
      (e.symm : C(E, U)) e.symm.isOpenEmbedding cd3 aeTK 0
    exact ⟨g, by simpa [bHv] using hg⟩
  have hpoint : ∀ x : U,
      homologyMap (aFZ ec e.injective ({x} : Set U)) 3
          (cd3 x) =
        ahH
          (show ec '' ({x} : Set U) ⊆ ({ec x} : Set E) from by
            rintro y ⟨z, hz, rfl⟩
            rw [mem_singleton_iff] at hz ⊢
            subst z
            rfl) 3 (bHv (ec x)) := by
    intro x
    have hp := dKY ec e.isOpenEmbedding bHv x
    have hr := aeTH e cd3 x
    change homologyMap (aFZ ec e.injective
      ({x} : Set U)) 3
        (bNV ec e.isOpenEmbedding bHv x) = _ at hp
    rw [hr] at hp
    exact hp
  have aAg : ∀ K : Compacts U,
      homologyMap (aFZ ec e.injective (K : Set U)) 3
        (aBO hDU cd3 K csl) =
      aBO eFq bHv
        (K.map ec ec.continuous) bZH := by
    intro K
    exact gkf hDU
      eFq cd3 bHv csl bZH ec
      e.isOpenEmbedding hpoint K
  change Epi (bJW hDU cd3 csl) ∧
    IsIso (a7q hDU cd3 csl) ∧
    IsIso (beP hDU cd3 csl) ∧
    ∀ q : Nat, 4 ≤ q → IsZero (a6e U q)
  constructor
  · exact aeTM e hDU cd3 csl
      eFq bHv bZH
      (aeTN eFq
        bHv bZH) aAg
  constructor
  · exact aeTO e hDU cd3 csl
      eFq bHv bZH
      (aeTP eFq
        bHv bZH) aAg
  constructor
  · exact aeTQ e hDU cd3 csl
      eFq bHv bZH
      (aeTR
        eFq bHv bZH aeTL) aAg
  · intro q hq
    let : IsIso (aMP ec
        e.isOpenEmbedding q) :=
      jc1 e q
    exact (skD q
      (by omega)).of_iso
      (asIso (aMP ec e.isOpenEmbedding q))
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {Y : Type u} [Qb Y] [T2Space Y] [Qt Y]
  [Qc Y]
theorem slT
    {Y : Type u} [Qb Y] [T2Space Y] [Qt Y]
    [Qc Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    [Qc ↥(U ∩ V)] [Qc U]
    (hDY : ∀ L : Set Y, Qk L → aTK L 3)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (alY : ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
      ∃ c : aiG B 3, ∀ z : Y, ∀ hz : z ∈ B,
        ahH (singleton_subset_iff.mpr hz) 3 c = ade z)
    (K : Compacts ↥(U ∩ V)) :
    homologyMap (aFZ
      (bZp U V hU)
      (dwL U V hU hV).injective
      (K : Set ↥(U ∩ V))) 3
        (aBO
          (an8 (U ∩ V) hDY (hU.inter hV))
          (akm (hU.inter hV) ade)
          K (an9 (hU.inter hV) ade alY)) =
      aBO
        (an8 U hDY hU)
        (akm hU ade)
        (K.map (bZp U V hU)
          (bZp U V hU).continuous)
        (an9 hU ade alY) := by
  refine gkf
    (an8 (U ∩ V) hDY (hU.inter hV))
    (an8 U hDY hU)
    (akm (hU.inter hV) ade)
    (akm hU ade)
    (an9 (hU.inter hV) ade alY)
    (an9 hU ade alY)
    (bZp U V hU)
    (dwL U V hU hV) ?_ K
  intro x
  have hval :
      (bsi U).comp
          (bZp U V hU) =
        bsi (U ∩ V) := by
    ext y
    rfl
  have hc := gkg
    (bZp U V hU)
    (bsi U)
    (dwL U V hU hV)
    (d2g U hU) ade x
  have hp := dKY
    (bZp U V hU)
    (dwL U V hU hV)
    (akm hU ade) x
  have aoV : akm (hU.inter hV) ade x =
      bNV (bZp U V hU)
        (dwL U V hU hV)
        (akm hU ade) x := by
    rw [akm, akm]
    simpa only [hval] using hc
  rw [aoV]
  simpa [akm] using hp
theorem slU
    {Y : Type u} [Qb Y] [T2Space Y] [Qt Y]
    [Qc Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    [Qc ↥(U ∩ V)] [Qc V]
    (hDY : ∀ L : Set Y, Qk L → aTK L 3)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (alY : ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
      ∃ c : aiG B 3, ∀ z : Y, ∀ hz : z ∈ B,
        ahH (singleton_subset_iff.mpr hz) 3 c = ade z)
    (K : Compacts ↥(U ∩ V)) :
    homologyMap (aFZ
      (bRG U V hV)
      (djk U V hU hV).injective
      (K : Set ↥(U ∩ V))) 3
        (aBO
          (an8 (U ∩ V) hDY (hU.inter hV))
          (akm (hU.inter hV) ade)
          K (an9 (hU.inter hV) ade alY)) =
      aBO
        (an8 V hDY hV)
        (akm hV ade)
        (K.map (bRG U V hV)
          (bRG U V hV).continuous)
        (an9 hV ade alY) := by
  refine gkf
    (an8 (U ∩ V) hDY (hU.inter hV))
    (an8 V hDY hV)
    (akm (hU.inter hV) ade)
    (akm hV ade)
    (an9 (hU.inter hV) ade alY)
    (an9 hV ade alY)
    (bRG U V hV)
    (djk U V hU hV) ?_ K
  intro x
  have hval :
      (bsi V).comp
          (bRG U V hV) =
        bsi (U ∩ V) := by
    ext y
    rfl
  have hc := gkg
    (bRG U V hV)
    (bsi V)
    (djk U V hU hV)
    (d2g V hV) ade x
  have hp := dKY
    (bRG U V hV)
    (djk U V hU hV)
    (akm hV ade) x
  have aoV : akm (hU.inter hV) ade x =
      bNV (bRG U V hV)
        (djk U V hU hV)
        (akm hV ade) x := by
    rw [akm, akm]
    simpa only [hval] using hc
  rw [aoV]
  simpa [akm] using hp
theorem nJ9
    {Y : Type u} [Qb Y] [T2Space Y] [Qt Y]
    [Qc Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    [Qc U] [Qc ↥(U ∪ V)]
    (hDY : ∀ L : Set Y, Qk L → aTK L 3)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (alY : ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
      ∃ c : aiG B 3, ∀ z : Y, ∀ hz : z ∈ B,
        ahH (singleton_subset_iff.mpr hz) 3 c = ade z)
    (K : Compacts U) :
    homologyMap (aFZ
      (aMQ U V hU)
      (djl U V hU hV).injective
      (K : Set U)) 3
        (aBO
          (an8 U hDY hU)
          (akm hU ade)
          K (an9 hU ade alY)) =
      aBO
        (an8 (U ∪ V) hDY (hU.union hV))
        (akm (hU.union hV) ade)
        (K.map (aMQ U V hU)
          (aMQ U V hU).continuous)
        (an9 (hU.union hV) ade alY) := by
  refine gkf
    (an8 U hDY hU)
    (an8 (U ∪ V) hDY (hU.union hV))
    (akm hU ade)
    (akm (hU.union hV) ade)
    (an9 hU ade alY)
    (an9 (hU.union hV) ade alY)
    (aMQ U V hU)
    (djl U V hU hV) ?_ K
  intro x
  have hval :
      (bsi (U ∪ V)).comp
          (aMQ U V hU) =
        bsi U := by
    rfl
  have hc := gkg
    (aMQ U V hU)
    (bsi (U ∪ V))
    (djl U V hU hV)
    (d2g (U ∪ V) (hU.union hV)) ade x
  have hp := dKY
    (aMQ U V hU)
    (djl U V hU hV)
    (akm (hU.union hV) ade) x
  have aoV : akm hU ade x =
      bNV (aMQ U V hU)
        (djl U V hU hV)
        (akm (hU.union hV) ade) x := by
    rw [akm, akm]
    simpa only [hval] using hc
  rw [aoV]
  simpa [akm] using hp
theorem nKa
    {Y : Type u} [Qb Y] [T2Space Y] [Qt Y]
    [Qc Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    [Qc V] [Qc ↥(U ∪ V)]
    (hDY : ∀ L : Set Y, Qk L → aTK L 3)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (alY : ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
      ∃ c : aiG B 3, ∀ z : Y, ∀ hz : z ∈ B,
        ahH (singleton_subset_iff.mpr hz) 3 c = ade z)
    (K : Compacts V) :
    homologyMap (aFZ
      (aMb U V hV)
      (dwM U V hU hV).injective
      (K : Set V)) 3
        (aBO
          (an8 V hDY hV)
          (akm hV ade)
          K (an9 hV ade alY)) =
      aBO
        (an8 (U ∪ V) hDY (hU.union hV))
        (akm (hU.union hV) ade)
        (K.map (aMb U V hV)
          (aMb U V hV).continuous)
        (an9 (hU.union hV) ade alY) := by
  refine gkf
    (an8 V hDY hV)
    (an8 (U ∪ V) hDY (hU.union hV))
    (akm hV ade)
    (akm (hU.union hV) ade)
    (an9 hV ade alY)
    (an9 (hU.union hV) ade alY)
    (aMb U V hV)
    (dwM U V hU hV) ?_ K
  intro x
  have hval :
      (bsi (U ∪ V)).comp
          (aMb U V hV) =
        bsi V := by
    rfl
  have hc := gkg
    (aMb U V hV)
    (bsi (U ∪ V))
    (dwM U V hU hV)
    (d2g (U ∪ V) (hU.union hV)) ade x
  have hp := dKY
    (aMb U V hV)
    (dwM U V hU hV)
    (akm (hU.union hV) ade) x
  have aoV : akm hV ade x =
      bNV (aMb U V hV)
        (dwM U V hU hV)
        (akm (hU.union hV) ade) x := by
    rw [akm, akm]
    simpa only [hval] using hc
  rw [aoV]
  simpa [akm] using hp
end Poincare.Topology
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Poincare.Analysis.Elliptic
variable {X : Type*} [Qh X] {μ : Measure X} [IsFiniteMeasure μ]
theorem aena {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, |f x| ∂μ) ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (μ.real univ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hf) (memLp_const (μ := μ) (1 : ℝ))
  simpa only [Real.norm_eq_abs, abs_one, mul_one, Real.rpow_two, sq_abs,
    one_pow, integral_const, smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow] using h
theorem nEA
    {f : ℕ → X → ℝ} (hf : ∀ᶠ k in atTop, MemLp (f k) 2 μ)
    (hlim : Tendsto (fun k => ∫ x, (f k x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, |f k x| ∂μ) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun k => integral_nonneg fun x => abs_nonneg _)
    (hf.mono fun k hk => aena hk)
  simpa only [Function.comp_def, Real.sqrt_zero, zero_mul] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp hlim).mul_const (Real.sqrt (μ.real univ))
theorem jLl {a b c d L : ℝ}
    (hb : |b| ≤ L) (hc : |c| ≤ L) :
    |a * b - c * d| ≤ L * (|a - c| + |b - d|) := by
  calc
    |a * b - c * d| = |(a - c) * b + c * (b - d)| := by congr 1; ring
    _ ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ ≤ |a - c| * L + L * |b - d| := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
    _ = _ := by ring
theorem aenb
    {f g : ℕ → X → ℝ} {f₀ g₀ : X → ℝ} {L : ℝ}
    (hf : ∀ᶠ k in atTop, MemLp (f k) 2 μ)
    (hg : ∀ᶠ k in atTop, MemLp (g k) 2 μ)
    (hf₀ : MemLp f₀ 2 μ) (hg₀ : MemLp g₀ 2 μ)
    (hgb : ∀ᶠ k in atTop, ∀ᵐ x ∂μ, |g k x| ≤ L)
    (hf₀b : ∀ᵐ x ∂μ, |f₀ x| ≤ L)
    (b5s : Tendsto (fun k => ∫ x, (f k x - f₀ x) ^ 2 ∂μ) atTop (𝓝 0))
    (d6i : Tendsto (fun k => ∫ x, (g k x - g₀ x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, |f k x * g k x - f₀ x * g₀ x| ∂μ) atTop (𝓝 0) := by
  have hfL1 := nEA (hf.mono fun k hk => hk.sub hf₀) b5s
  have hgL1 := nEA (hg.mono fun k hk => hk.sub hg₀) d6i
  have hbound : ∀ᶠ k in atTop,
      (∫ x, |f k x * g k x - f₀ x * g₀ x| ∂μ) ≤
        L * ((∫ x, |f k x - f₀ x| ∂μ) + ∫ x, |g k x - g₀ x| ∂μ) := by
    filter_upwards [hf, hg, hgb] with k hkf hkg hkb
    have hfi : Integrable (fun x => |f k x - f₀ x|) μ :=
      ((hkf.sub hf₀).integrable (by norm_num)).norm
    have hgi : Integrable (fun x => |g k x - g₀ x|) μ :=
      ((hkg.sub hg₀).integrable (by norm_num)).norm
    have hprod : Integrable (fun x => |f k x * g k x - f₀ x * g₀ x|) μ :=
      ((hkf.integrable_mul hkg).sub (hf₀.integrable_mul hg₀)).norm
    calc
      _ ≤ ∫ x, L * (|f k x - f₀ x| + |g k x - g₀ x|) ∂μ := by
        apply integral_mono_ae hprod ((hfi.add hgi).const_mul L)
        filter_upwards [hkb, hf₀b] with x hx hx₀
        exact jLl hx hx₀
      _ = _ := by rw [integral_const_mul, integral_add hfi hgi]
  apply squeeze_zero' (Eventually.of_forall fun k => integral_nonneg fun x => abs_nonneg _)
    hbound
  simpa only [Pi.sub_apply, zero_add, mul_zero] using (hfL1.add hgL1).const_mul L
omit [IsFiniteMeasure μ] in
theorem kCH
    {A f : ℕ → X → ℝ} {A₀ f₀ : X → ℝ} {C : ℝ}
    (hA : ∀ᶠ k in atTop, AEStronglyMeasurable (A k) μ)
    (hA₀ : AEStronglyMeasurable A₀ μ)
    (hAb : ∀ᶠ k in atTop, ∀ᵐ x ∂μ, |A k x| ≤ C)
    (sdv : ∀ᵐ x ∂μ, |A₀ x| ≤ C)
    (a0q : ∀ᵐ x ∂μ, Tendsto (fun k => A k x) atTop (𝓝 (A₀ x)))
    (hf : ∀ᶠ k in atTop, Integrable (f k) μ) (hf₀ : Integrable f₀ μ)
    (b5s : Tendsto (fun k => ∫ x, |f k x - f₀ x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, |A k x * f k x - A₀ x * f₀ x| ∂μ)
      atTop (𝓝 0) := by
  have sdw : ∀ᶠ k in atTop, ∀ᵐ x ∂μ, ‖A k x - A₀ x‖ ≤ 2 * C := by
    filter_upwards [hAb] with k hk
    filter_upwards [hk, sdv] with x hx hx₀
    simpa only [Real.norm_eq_abs, two_mul] using
      (abs_sub (A k x) (A₀ x)).trans (add_le_add hx hx₀)
  have awd : Tendsto (fun k => ∫ x, |(A k x - A₀ x) * f₀ x| ∂μ)
      atTop (𝓝 0) := by
    have hm : ∀ᶠ k in atTop,
        AEStronglyMeasurable (fun x => |(A k x - A₀ x) * f₀ x|) μ := by
      filter_upwards [hA] with k hk
      simpa only [Real.norm_eq_abs, Pi.mul_apply, Pi.sub_apply] using
        ((hk.sub hA₀).mul hf₀.aestronglyMeasurable).norm
    have h := tendsto_integral_filter_of_dominated_convergence
      (fun x => 2 * C * |f₀ x|) hm
      (sdw.mono fun k hk => hk.mono fun x hx => by
        simpa only [Real.norm_eq_abs, abs_abs, abs_mul] using
          mul_le_mul_of_nonneg_right hx (abs_nonneg (f₀ x)))
      (hf₀.norm.const_mul (2 * C)) (by
        filter_upwards [a0q] with x hx
        simpa only [sub_self, zero_mul, abs_zero] using
          (((hx.sub_const (A₀ x)).mul_const (f₀ x)).abs))
    simpa only [integral_zero] using h
  have hbound : ∀ᶠ k in atTop,
      (∫ x, |A k x * f k x - A₀ x * f₀ x| ∂μ) ≤
        C * (∫ x, |f k x - f₀ x| ∂μ) + ∫ x, |(A k x - A₀ x) * f₀ x| ∂μ := by
    filter_upwards [hA, hAb, hf, sdw] with k hkA hkb hkf fUZ
    have hdiff : Integrable (fun x => |f k x - f₀ x|) μ := (hkf.sub hf₀).norm
    have hr : Integrable (fun x => |(A k x - A₀ x) * f₀ x|) μ :=
      (hf₀.bdd_mul (hkA.sub hA₀) fUZ).norm
    have hi : Integrable (fun x => |A k x * f k x - A₀ x * f₀ x|) μ :=
      ((hkf.bdd_mul hkA (by simpa only [Real.norm_eq_abs] using hkb)).sub
        (hf₀.bdd_mul hA₀ (by simpa only [Real.norm_eq_abs] using sdv))).norm
    calc
      _ ≤ ∫ x, C * |f k x - f₀ x| + |(A k x - A₀ x) * f₀ x| ∂μ := by
        apply integral_mono_ae hi ((hdiff.const_mul C).add hr)
        filter_upwards [hkb] with x hx
        calc
          _ = |A k x * (f k x - f₀ x) + (A k x - A₀ x) * f₀ x| := by
            congr 1
            ring
          _ ≤ |A k x * (f k x - f₀ x)| + |(A k x - A₀ x) * f₀ x| :=
            abs_add_le _ _
          _ ≤ _ := by
            rw [abs_mul]
            exact add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) le_rfl
      _ = _ := by rw [integral_add (hdiff.const_mul C) hr, integral_const_mul]
  apply squeeze_zero' (Eventually.of_forall fun k => integral_nonneg fun x => abs_nonneg _)
    hbound
  simpa only [mul_zero, zero_add] using (b5s.const_mul C).add awd
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem jhu
    {O V K : Set E} (hO : IsOpen O) (hV : IsOpen V)
    (hVc : Qk (closure V)) (hVO : closure V ⊆ O)
    (hK : Qk K) (hKV : K ⊆ V)
    (a : E → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → E → ℝ)
    (ha : ∀ i j, Qj ℝ ∞ (fun x => a x i j) O)
    (hpos : ∀ x ∈ O, (a x).PosDef)
    (hb : ∀ i, Qj ℝ ∞ (b i) O) (m : ℕ) :
    ∃ q : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ}, Qj ℝ ∞ u O → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m u x‖ ≤ C * ∑ j ∈ Finset.range (q + 1),
        (eLpNorm ((a3V a b)^[j] u) 2 (volume.restrict V)).toReal := by
  obtain ⟨B, b', hb', hBa, hb'b⟩ :=
    aenn hO hVc hVO a b ha hpos hb
  obtain ⟨W, hW, hKW, hWV⟩ := hK.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hKV)
  have hWc : Qk (closure W) :=
    hVc.of_isClosed_subset isClosed_closure (hWV.trans subset_closure)
  obtain ⟨A, hA, nQ⟩ := aeno hK hW hWc hKW m
  obtain ⟨D, hD, aoK⟩ := aenp
    B b' hb' (m + 1 + d) hV hVc (subset_univ _) hW hWc hWV
  refine ⟨m + 1 + d, A * (D + 1), mul_pos hA (by positivity), ?_⟩
  intro u hu x hx
  obtain ⟨v, hv, hvu⟩ := kLc hO hVc hVO hu
  have heq (j : ℕ) : ((a3V B.a b')^[j] v) =ᵐ[volume.restrict V]
      ((a3V a b)^[j] u) := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
    exact aenq hV hBa hb'b hvu j hy
  have hfinite (j : ℕ) :
      eLpNorm ((a3V B.a b')^[j] v) 2 (volume.restrict V) ≠ ⊤ :=
    ((d1Y
      (sdC B.bxB hb' hv j).continuous hVc).mono_measure
        (Measure.restrict_mono subset_closure le_rfl)).eLpNorm_ne_top
  have hsum : (cND B.a b' V (m + 1 + d) v).toReal =
      ∑ j ∈ Finset.range (m + 1 + d + 1),
        (eLpNorm ((a3V a b)^[j] u) 2 (volume.restrict V)).toReal := by
    unfold cND
    simp only [elV]
    rw [ENNReal.toReal_sum (fun j _ => hfinite j)]
    exact Finset.sum_congr rfl (fun j _ => congrArg ENNReal.toReal (eLpNorm_congr_ae (heq j)))
  have aDT : (avl 2 W (m + 1 + d) v).toReal ≤
      D * (cND B.a b' V (m + 1 + d) v).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (aenr B.bxB hb' hVc hv (m + 1 + d))) (aoK hv)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD] using h
  have acP : v =ᶠ[𝓝 x] u :=
    Filter.mem_of_superset (hV.mem_nhds (hKV hx)) hvu
  have hderiv : iteratedFDeriv ℝ m v x = iteratedFDeriv ℝ m u x :=
    (acP.iteratedFDeriv ℝ m).self_of_nhds
  rw [← hderiv, ← hsum]
  calc
    ‖iteratedFDeriv ℝ m v x‖ ≤ A * (avl 2 W (m + 1 + d) v).toReal :=
      nQ hv x hx
    _ ≤ A * (D * (cND B.a b' V (m + 1 + d) v).toReal) :=
      mul_le_mul_of_nonneg_left aDT hA.le
    _ ≤ A * (D + 1) * (cND B.a b' V (m + 1 + d) v).toReal := by
      nlinarith [ENNReal.toReal_nonneg (a := cND B.a b' V (m + 1 + d) v)]
end Poincare.Analysis.Elliptic.aXR
end
end
section
noncomputable section
open Set Metric
open scoped ContDiff
namespace Poincare.ODE
variable {E : Type*} [Qg E] [Qq ℝ E]
  [FiniteDimensional ℝ E]
theorem sfY
    {F : E → E} (hF : ContDiff ℝ ∞ F) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, ‖F x‖ ≤ C) (x : E) :
    ∃ δ > 0, ∃ γ : ℝ → E, γ 0 = x ∧
      ∀ t ∈ Ioi (-δ), Qn γ (F (γ t)) t := by
  obtain ⟨δ, hδ, γ, hγ0, hγ, _⟩ :=
    aexZ (U := univ) (K := univ)
      isOpen_univ hF.contDiffOn (x := x) (by
        intro k
        obtain ⟨α, hα0, hα⟩ := aexG
          isOpen_univ hF.contDiffOn (p := x) (x := x) (R := C * ((k : ℝ) + 1))
          (T := (k : ℝ) + 1)
          (subset_univ _) hC (fun y _ => hbound y) (by positivity) (by simp)
        obtain ⟨ε, hε, β, hβ0, _, hβ⟩ := aexo
          isOpen_univ hF.contDiffOn (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
          (fun t ht => ⟨(hα t ht).1, (hα t ht).2.2⟩)
        exact ⟨ε, hε, β, hβ0.trans hα0, hβ, fun _ _ => mem_univ _⟩)
  exact ⟨δ, hδ, γ, hγ0, fun t ht => (hγ t ht).2⟩
theorem aex0
    {F : E → E} (hF : ContDiff ℝ ∞ F) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, ‖F x‖ ≤ C) (x : E) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, Qn γ (F (γ t)) t := by
  obtain ⟨δ, hδ, α, hα0, hα⟩ :=
    sfY hF hC hbound x
  obtain ⟨ε, hε, β, hβ0, hβ⟩ :=
    sfY hF.neg hC (by simpa using hbound) x
  have aex1 : ∀ t ∈ Iio ε, Qn (fun s => β (-s))
      (F (β (-t))) t := by
    intro t ht
    change t < ε at ht
    have hnt : -t ∈ Ioi (-ε) := by
      change -ε < -t
      exact neg_lt_neg ht
    have hd := (hβ (-t) hnt).scomp t
      (hasDerivAt_neg t)
    simpa only [Function.comp_def, neg_smul, one_smul, neg_neg] using hd
  obtain ⟨γ, hγα, hγβ, hγ⟩ := aex2 (U := univ)
    isOpen_univ hF.contDiffOn isOpen_Ioi isOpen_Iio (convex_Ioi _) (convex_Iio _)
    (fun t ht => ⟨mem_univ _, hα t ht⟩)
    (fun t ht => ⟨mem_univ _, aex1 t ht⟩)
    (a := 0) ⟨by change -δ < 0; linarith, hε⟩ (by simp [hα0, hβ0])
  refine ⟨γ, (hγα (by change -δ < 0; linarith)).trans hα0, fun t => ?_⟩
  apply (hγ t ?_).2
  change -δ < t ∨ t < ε
  rcases lt_or_ge (-δ) t with ht | ht
  · exact Or.inl ht
  · exact Or.inr (lt_of_le_of_lt ht (by linarith))
theorem nFZ
    {F : E → E} (hF : ContDiff ℝ ∞ F) {K : Set E} (hK : Qk K)
    {v : E} (hfix : ∀ x, x ∉ K → F x = v) (x : E) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, Qn γ (F (γ t)) t := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
  apply aex0 hF
    (C := max B ‖v‖) ((norm_nonneg v).trans (le_max_right _ _)) _ x
  intro y
  by_cases hy : y ∈ K
  · exact (hB y hy).trans (le_max_left _ _)
  · rw [hfix y hy]
    exact le_max_right _ _
end Poincare.ODE
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology
theorem PoincareMT.RiemannianMetric.ssr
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
          ∀ (K : afj f U v → ℝ), (∀ x, 0 ≤ K x) →
            ∀ s t : Set (afj f U v),
              ((∫ x in s, max 0 (a9L.abj.aF x)
                  ∂a9L.e6) /
                (1 + ∫ x in t, K x ∂a9L.e6)) ≤
              ((∫ y in e '' s, max 0 (bOa.abj.aF y)
                  ∂bOa.e6) /
                (1 + ∫ y in e '' t, a⁻¹ * K (e.symm y) ∂bOa.e6)) := by
  let F := fun x => Real.sqrt a • f x
  let w := Real.sqrt a • v
  obtain ⟨hF, bsm, z4⟩ :=
    g.nMV hf U hreg v (zero_lt_one.trans_le ha)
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
  obtain ⟨e, hinc, d7, hdist, hcomplete⟩ := z4
  refine ⟨e, hinc, d7, hdist, hcomplete, ?_⟩
  intro K hK s t
  exact a9L.abj.sss
    bOa.abj hm e ha d7 K hK s t
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma sqO (D : aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (hreg : 0 < g.inner x (D.gradient f x) (D.gradient f x)) :
    let q := fun y => g.inner y (D.gradient f y) (D.gradient f y)
    let u := (Real.sqrt (q x))⁻¹ • D.gradient f x
    let P := fun v : TangentSpace (𝓡 n) x => v - (g.inner x u v) • u
    let B := fun v w => D.k8 f x (P v) (P w) / Real.sqrt (q x)
    (∑ i, B (g.orthonormalBasis x i) (g.orthonormalBasis x i)) ^ 2 -
      (∑ i, ∑ j, (B (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) =
    ((D.laplacian f x) ^ 2 -
      (∑ i, ∑ j, (D.k8 f x
        (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2)) / q x -
      D.laplacian f x * g.inner x (D.gradient q x) (D.gradient f x) / (q x) ^ 2 +
      g.inner x (D.gradient q x) (D.gradient q x) / (2 * (q x) ^ 2) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A := D.connection (D.gradient f) x
  have hA (v w : TangentSpace (𝓡 n) x) : inner ℝ (A v) w = inner ℝ v (A w) := by
    change g.inner x (A v) w = g.inner x v (A w)
    rw [g.symm x v]
    exact (D.aHf (hf x) v w).symm.trans
      ((D.dL0 hf x v w).trans (D.aHf (hf x) w v))
  let q := fun y => g.inner y (D.gradient f y) (D.gradient f y)
  let r := Real.sqrt (q x)
  let v := D.gradient f x
  let u := r⁻¹ • v
  have hr : 0 < r := Real.sqrt_pos.2 hreg
  have hrq : r ^ 2 = q x := Real.sq_sqrt hreg.le
  have hu : inner ℝ u u = 1 := by
    change g.inner x (r⁻¹ • v) (r⁻¹ • v) = 1
    simp only [map_smul, smul_apply, smul_eq_mul]
    change r⁻¹ * (r⁻¹ * q x) = 1
    rw [← hrq]
    field_simp
  have oR : D.gradient q x = (2 : ℝ) • A v := by
    apply (g.akx x).injective
    ext w
    rw [D.aha]
    change mvfderiv (𝓡 n) (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x w = _
    rw [D.emE (hf x), D.dL0 hf x w,
      D.aHf (hf x)]
    simp only [map_smul, smul_apply, smul_eq_mul, A, v]
  have afr := Poincare.LinearAlgebra.jek
    (g.orthonormalBasis x) A hA u hu
  have hinner (v w : TangentSpace (𝓡 n) x) : inner ℝ v w = g.inner x v w := rfl
  simp only [hinner, A] at afr
  change
    (∑ i, D.k8 f x
      (g.orthonormalBasis x i - (g.inner x u (g.orthonormalBasis x i)) • u)
      (g.orthonormalBasis x i - (g.inner x u (g.orthonormalBasis x i)) • u) / r) ^ 2 -
      (∑ i, ∑ j, (D.k8 f x
        (g.orthonormalBasis x i - (g.inner x u (g.orthonormalBasis x i)) • u)
        (g.orthonormalBasis x j - (g.inner x u (g.orthonormalBasis x j)) • u) / r) ^ 2) =
    ((D.laplacian f x) ^ 2 -
      (∑ i, ∑ j, (D.k8 f x
        (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2)) / q x -
      D.laplacian f x * g.inner x (D.gradient q x) v / (q x) ^ 2 +
      g.inner x (D.gradient q x) (D.gradient q x) / (2 * (q x) ^ 2)
  simp_rw [div_pow, ← Finset.sum_div]
  rw [div_pow, ← sub_div]
  simp_rw [D.aHf (hf x)]
  rw [afr]
  have ab7 : D.laplacian f x = ∑ i, inner ℝ (A (g.orthonormalBasis x i))
      (g.orthonormalBasis x i) := D.g6h (hf x)
  simp only [hinner, A] at ab7
  rw [ab7, oR]
  simp only [u, map_smul, smul_apply, smul_eq_mul, A]
  rw [← hrq]
  field_simp
private lemma kGn (D : aO g)
    (x : M) (c : ℝ) (v : Qd (𝓡 n) x) :
    D.e4 x (c • v) (c • v) = c ^ 2 * D.e4 x v v := by
  unfold e4
  simp_rw [← D.bEt]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  ring
variable [Qh M] [Qo M] [T3Space M]
theorem sqN (D : aO g)
    {φ f : M → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hφc : HasCompactSupport φ)
    (hreg : ∀ x ∈ tsupport φ, 0 < g.inner x (D.gradient f x) (D.gradient f x)) :
    let q := fun x => g.inner x (D.gradient f x) (D.gradient f x)
    let u := fun x => (Real.sqrt (q x))⁻¹ • D.gradient f x
    let P := fun (x : M) (v : TangentSpace (𝓡 n) x) => v - (g.inner x (u x) v) • u x
    let B := fun (x : M) (v w : TangentSpace (𝓡 n) x) =>
      D.k8 f x (P x v) (P x w) / Real.sqrt (q x)
    let G := fun x => (∑ i, B x (g.orthonormalBasis x i) (g.orthonormalBasis x i)) ^ 2 -
      ∑ i, ∑ j, (B x (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2
    (∫ x, φ x * (G x - D.e4 x (u x) (u x)) ∂g.e6) =
      ∫ x, g.inner x (D.gradient φ x) (D.gradient q x) / (2 * q x) -
        D.laplacian f x * g.inner x (D.gradient φ x) (D.gradient f x) / q x
          ∂g.e6 := by
  dsimp only
  rw [← D.sqP hφ hf hφc (fun x hx => (hreg x hx).ne')]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ tsupport φ
  · rw [sqO D hf x (hreg x hx), kGn]
    have hs := Real.sq_sqrt (hreg x hx).le
    rw [inv_pow, hs]
    ring
  · have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp only [hφx, zero_mul]
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology Bundle
private theorem PoincareMT.sxI
    {n : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {a : ℝ} (ha : 0 < a) (p x : M) (r : ℝ) :
    (ac3 g a ha).edist p x ≤ ENNReal.ofReal (Real.sqrt a * r) ↔
      g.edist p x ≤ ENNReal.ofReal r := by
  rw [beT, ENNReal.ofReal_mul (Real.sqrt_nonneg a)]
  rw [mul_comm (ENNReal.ofReal (Real.sqrt a)) (g.edist p x),
    mul_comm (ENNReal.ofReal (Real.sqrt a)) (ENNReal.ofReal r)]
  exact ENNReal.mul_le_mul_iff_left (by positivity) ENNReal.ofReal_ne_top
private theorem PoincareMT.aO.sxJ
    {n : ℕ} (hn : 2 ≤ n) {M N : Type*}
    [Qb M] [Qb N] [T3Space M] [T3Space N]
    [Qh M] [Qo M] [Qh N] [Qo N]
    [Qe (Qa ℝ (Fin n)) M]
    [Qe (Qa ℝ (Fin n)) N]
    [Qf (𝓡 n) ∞ M] [Qf (𝓡 n) ∞ N]
    {g : PoincareMT.RiemannianMetric n M} {h : PoincareMT.RiemannianMetric n N}
    (D : PoincareMT.aO g) (D' : PoincareMT.aO h)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) {t C : ℝ} (ht : 0 < t)
    (d7 : ∀ (x : M) (v w : Qd (𝓡 n) x),
      h.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x w) = (t^2)⁻¹ * g.inner x v w)
    (K : M → ℝ)
    (hbound : (∫ y, max 0 (D'.aF y) ∂h.e6) ≤
      C*(1+∫ y, t^2*K (e.symm y) ∂h.e6)) :
    (∫ x, max 0 (D.aF x) ∂g.e6) ≤
      C*(t^(n-2)+∫ x, K x ∂g.e6) := by
  have ha : 0 < (t^2)⁻¹ := by positivity
  have yT : Real.sqrt ((t^2)⁻¹) = t⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_pos ht]
  have xg : (Real.sqrt ((t^2)⁻¹))^n / (t^2)⁻¹ = (t^(n-2))⁻¹ := by
    calc
      _ = (Real.sqrt ((t^2)⁻¹))^(n-2) := by
        rw [pow_sub₀ _ (Real.sqrt_pos.mpr ha).ne' hn, Real.sq_sqrt ha.le, div_eq_mul_inv]
      _ = _ := by rw [yT, inv_pow]
  have hSc := D.nMu D' e ha d7 univ
  have hK := g.nM9 h e ha d7 K univ
  have kHG : e '' (univ : Set M) = univ :=
    Set.image_univ.trans (Set.range_eq_univ.mpr e.surjective)
  simp only [kHG, MeasureTheory.setIntegral_univ, xg, inv_inv] at hSc hK
  rw [hSc, hK] at hbound
  have hp : 0 < t^(n-2) := by positivity
  have hm := mul_le_mul_of_nonneg_left hbound hp.le
  have hi : t^(n-2) * (t^(n-2))⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  calc
    (∫ x, max 0 (D.aF x) ∂g.e6) =
        t^(n-2)*((t^(n-2))⁻¹*(∫ x, max 0 (D.aF x) ∂g.e6)) := by
          rw [← mul_assoc, hi, one_mul]
    _ ≤ t^(n-2)*(C*(1+(t^(n-2))⁻¹*∫ x, K x ∂g.e6)) := hm
    _ = _ := by rw [mul_add, mul_one]; field_simp
theorem PoincareMT.RiemannianMetric.swW
    {m k : ℕ} (hm : 2 ≤ m) {M : Type*}
    [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m+k))) M]
    [IsManifold (𝓡 (m+k)) ∞ M]
    {δ H η Λ C₀ : ℝ} (_hδ : 0 ≤ δ) (_hsmall : δ ≤ 1/(256*((k:ℝ)+1)^2))
    (_hH : 0 ≤ H) (hη : 0 < η) (hΛ : 0 < Λ) (_hC₀ : 0 ≤ C₀)
    (hIH : ∀ (G : PoincareMT.RiemannianMetric (m+k) M)
      (DG : PoincareMT.aO G),
      PoincareMT.mC G →
      (∀ x (v w : TangentSpace (𝓡 (m+k)) x), -1 ≤ DG.oH x v w) →
      ∀ (f' h' : Fin k → M → ℝ)
        (hf' : ∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (f' i))
        (_hh' : ∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (h' i)) (V : Opens M),
      (∀ x ∈ V, ∀ i,
        G.cV x (DG.gradient (f' i) x) ≤ 1 ∧
        G.cV x (DG.gradient (h' i) x) ≤ 1) →
      (∀ x ∈ V, ∀ i,
        G.inner x (DG.gradient (f' i) x) (DG.gradient (h' i) x) ≤ -1+2*δ) →
      (∀ x ∈ V, ∀ i j, i ≠ j →
        |G.inner x (DG.gradient (f' i) x) (DG.gradient (f' j) x)| ≤ δ ∧
        |G.inner x (DG.gradient (f' i) x) (DG.gradient (h' j) x)| ≤ δ ∧
        |G.inner x (DG.gradient (h' i) x) (DG.gradient (f' j) x)| ≤ δ ∧
        |G.inner x (DG.gradient (h' i) x) (DG.gradient (h' j) x)| ≤ δ) →
      (∀ x ∈ V, ∀ i j, i ≠ j →
        G.inner x (DG.gradient (f' i) x) (DG.gradient (f' j) x) ≤ 0) →
      (∀ x ∈ V, ∀ i z,
        DG.k8 (f' i) x z z ≤ (Λ*H)*G.inner x z z ∧
        DG.k8 (h' i) x z z ≤ (Λ*H)*G.inner x z z) →
      let F' := fun x i => f' i x
      let hF' : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ F' := contMDiff_pi_space.mpr hf'
      ∀ (a2v : ∀ x ∈ V, Surjective (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) F' x))
        (c' : Fin k → ℝ),
      letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
        ⟨finrank_euclideanSpace_fin⟩
      letI := ajb (m := m) hF' V a2v c'
      letI := akU (m := m) hF' V a2v c'
      let L' := afj F' V c'
      let incl' := abe F' V c'
      let gL' := G.aoz hF' V a2v c'
      CompactSpace L' → ConnectedSpace L' → PoincareMT.mC gL' →
      (∀ x y : L', gL'.edist x y ≤ 1) →
      (∀ x : L', ∀ y : M, G.edist (incl' x) y ≤ ENNReal.ofReal (η/Λ) → y ∈ V) →
      ∀ K' : L' → ℝ, Continuous K' → (∀ x, 0 ≤ K' x) →
      (∀ x (v w : TangentSpace (𝓡 m) x),
        -K' x ≤ gL'.abj.oH x v w) →
      (∫ x, max 0 (gL'.abj.aF x) ∂gL'.e6) ≤
        C₀*(1+∫ x, K' x ∂gL'.e6))
    (g : PoincareMT.RiemannianMetric (m+k) M)
    (D : PoincareMT.aO g) (hc : PoincareMT.mC g)
    (hsec : ∀ x (v w : TangentSpace (𝓡 (m+k)) x), -1 ≤ D.oH x v w)
    (f h : Fin k → M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (h i))
    (U : Opens M) {r : ℝ} (hr : 0 < r) (jg : Λ*r ≤ 1)
    (hunit : ∀ x ∈ U, ∀ i,
      g.cV x (D.gradient (f i) x) ≤ 1 ∧
      g.cV x (D.gradient (h i) x) ≤ 1)
    (hpair : ∀ x ∈ U, ∀ i,
      g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1+2*δ)
    (mD : ∀ x ∈ U, ∀ i j, i ≠ j →
      |g.inner x (D.gradient (f i) x) (D.gradient (f j) x)| ≤ δ ∧
      |g.inner x (D.gradient (f i) x) (D.gradient (h j) x)| ≤ δ ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (f j) x)| ≤ δ ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (h j) x)| ≤ δ)
    (aJw : ∀ x ∈ U, ∀ i j, i ≠ j →
      g.inner x (D.gradient (f i) x) (D.gradient (f j) x) ≤ 0)
    (agQ : ∀ x ∈ U, ∀ i z,
      D.k8 (f i) x z z ≤ (H/r)*g.inner x z z ∧
      D.k8 (h i) x z z ≤ (H/r)*g.inner x z z) :
    let F := fun x i => f i x
    let hF : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ F := contMDiff_pi_space.mpr hf
    ∀ (hreg : ∀ x ∈ U, Surjective (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) F x))
      (c : Fin k → ℝ),
      letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
        ⟨finrank_euclideanSpace_fin⟩
      letI := ajb (m := m) hF U hreg c
      letI := akU (m := m) hF U hreg c
      let L := afj F U c
      let incl := abe F U c
      let gL := g.aoz hF U hreg c
      CompactSpace L → ConnectedSpace L →
      (∀ x y : L, gL.edist x y ≤ ENNReal.ofReal (Λ*r)) →
      (∀ x : L, ∀ y : M, g.edist (incl x) y ≤ ENNReal.ofReal (η*r) → y ∈ U) →
      ∀ K : L → ℝ, Continuous K → (∀ x, 0 ≤ K x) →
      (∀ x (v w : TangentSpace (𝓡 m) x),
        -K x ≤ gL.abj.oH x v w) →
      (∫ x, max 0 (gL.abj.aF x) ∂gL.e6) ≤
        C₀*((Λ*r)^(m-2)+∫ x, K x ∂gL.e6) := by
  classical
  dsimp only
  let F := fun x i => f i x
  let hF : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ F := contMDiff_pi_space.mpr hf
  intro hreg c
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hF U hreg c
  let := akU (m := m) hF U hreg c
  let L := afj F U c
  let incl := abe F U c
  let gL := g.aoz hF U hreg c
  intro hcompact hconnected hdiam adr K hK b4k cee
  let : CompactSpace L := hcompact
  let : ConnectedSpace L := hconnected
  let t := Λ*r
  let a := (t^2)⁻¹
  have ht : 0 < t := mul_pos hΛ hr
  have ha : 0 < a := by dsimp [a]; positivity
  have yT : Real.sqrt a = t⁻¹ := by
    dsimp [a]
    rw [Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_pos ht]
  have ha1 : 1 ≤ a := by
    apply (one_le_inv₀ (by positivity : 0 < t^2)).mpr
    have ht1 : t ≤ 1 := jg
    nlinarith [sq_nonneg (t-1)]
  let G := PoincareMT.ac3 g a ha
  let DG := PoincareMT.asA g D a ha
  let fs := fun i x => Real.sqrt a*f i x
  let hs := fun i x => Real.sqrt a*h i x
  let Fs := fun x => Real.sqrt a • F x
  let cs := Real.sqrt a • c
  obtain ⟨hFs, bKK, z4⟩ := g.nMV hF U hreg c ha
  let := ajb (m := m) hFs U bKK cs
  let := akU (m := m) hFs U bKK cs
  let LS := afj Fs U cs
  let kHH := abe Fs U cs
  let gS := G.aoz hFs U bKK cs
  obtain ⟨e, hincl, d7, hdist, _⟩ := z4
  let : CompactSpace LS := e.toHomeomorph.compactSpace
  let : ConnectedSpace LS := e.surjective.connectedSpace e.continuous
  have hcS : PoincareMT.mC gS := by
    unfold PoincareMT.mC
    infer_instance
  have hcG : PoincareMT.mC G :=
    PoincareMT.cj3 g a ha hc
  have cX2 : ∀ x (v w : TangentSpace (𝓡 (m+k)) x),
      -1 ≤ DG.oH x v w := by
    intro x v w
    change -1 ≤ (PoincareMT.asA g D a ha).oH x v w
    rw [PoincareMT.cN6]
    have hl := mul_le_mul_of_nonneg_left (hsec x v w) (inv_nonneg.mpr ha.le)
    have hi : a⁻¹ ≤ 1 := (inv_le_one₀ ha).mpr ha1
    nlinarith
  obtain ⟨hfs, hhs, g6C, eHg, d2G, g6D, gkW⟩ :=
    D.nNx f h hf hh hunit hpair mD aJw agQ ha
  have dw9 : (H/r)/Real.sqrt a = Λ*H := by
    rw [yT]
    dsimp [t]
    field_simp
  have hHs : ∀ x ∈ U, ∀ i z,
      DG.k8 (fs i) x z z ≤ (Λ*H)*G.inner x z z ∧
      DG.k8 (hs i) x z z ≤ (Λ*H)*G.inner x z z := by
    intro x hx i z
    have hz := gkW x hx i z
    rw [dw9] at hz
    exact hz
  have sxK : ∀ x y : LS, gS.edist x y ≤ 1 := by
    intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    change gS.edist (e x) (e y) ≤ 1
    rw [hdist]
    have hb : ENNReal.ofReal (Real.sqrt a)*gL.edist x y ≤
        ENNReal.ofReal (Real.sqrt a)*ENNReal.ofReal (Λ*r) := by
      gcongr
      exact hdiam x y
    apply hb.trans
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg a), yT]
    change ENNReal.ofReal (t⁻¹*t) ≤ 1
    rw [inv_mul_cancel₀ ht.ne']
    simp
  have oT : Real.sqrt a*(η*r) = η/Λ := by
    rw [yT]
    dsimp [t]
    field_simp
  have d2M : ∀ x : LS, ∀ y : M,
      G.edist (kHH x) y ≤ ENNReal.ofReal (η/Λ) → y ∈ U := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    change G.edist (kHH (e x)) y ≤ ENNReal.ofReal (η/Λ) at hxy
    have hinc : kHH (e x) = incl x := hincl x
    rw [hinc, ← oT] at hxy
    exact adr x y ((PoincareMT.sxI g ha (incl x) y (η*r)).mp hxy)
  let KS : LS → ℝ := fun y => t^2*K (e.symm y)
  have sxL : Continuous KS := continuous_const.mul (hK.comp e.symm.continuous)
  have sxM : ∀ y, 0 ≤ KS y := fun y => mul_nonneg (sq_nonneg t) (b4k (e.symm y))
  have sxN : ∀ x (v w : TangentSpace (𝓡 m) x),
      -KS x ≤ gS.abj.oH x v w := by
    simpa only [a, inv_inv] using
      gL.abj.g6E
        gS.abj e ha d7 cee
  have aiA := hIH G DG hcG cX2 fs hs hfs hhs U
    g6C eHg d2G g6D hHs bKK cs
    (inferInstance : CompactSpace LS) (inferInstance : ConnectedSpace LS) hcS
    sxK d2M KS sxL sxM sxN
  exact gL.abj.sxJ
    hm gS.abj e ht d7 K aiA
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology ContDiff Manifold BigOperators
namespace PoincareMT.ak2
open amO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
  {h : RiemannianMetric 2 aW}
def cfG (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (F : aW → Qa ℝ (Fin n)) (x : aW) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  b5k (g.jd (F x))
    (fderiv ℝ F x (EuclideanSpace.basisFun (Fin 2) ℝ 0))
    (fderiv ℝ F x (EuclideanSpace.basisFun (Fin 2) ℝ 1))
theorem ol4
    {F : aW → Qa ℝ (Fin n)} {x : aW} {c : ℝ}
    (hc : 0 < c) (abP : xZ g F x = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (v : aW) : cfG g F x (fderiv ℝ F x v) = fderiv ℝ F x v := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have he (i j : Fin 2) : g.inner (F x) (fderiv ℝ F x (e i)) (fderiv ℝ F x (e j)) =
      if i = j then c else 0 := by
    have hh := congrArg (fun G : Matrix (Fin 2) (Fin 2) ℝ => G i j) abP
    simpa +instances only [xZ, mfderiv_eq_fderiv, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, e] using! hh
  have h00 : g.inner (F x) (fderiv ℝ F x (e 0)) (fderiv ℝ F x (e 0)) = c := by
    simpa using he 0 0
  have h01 : g.inner (F x) (fderiv ℝ F x (e 0)) (fderiv ℝ F x (e 1)) = 0 := by
    simpa using he 0 1
  have h11 : g.inner (F x) (fderiv ℝ F x (e 1)) (fderiv ℝ F x (e 1)) = c := by
    simpa using he 1 1
  have hfix := tSm (g.jd (F x))
    (fun v w => g.symm (F x) v w)
    (a := fderiv ℝ F x (e 0)) (b := fderiv ℝ F x (e 1))
    (h00.trans_ne hc.ne') h01 (h11.trans h00.symm)
  have hcol (i : Fin 2) : cfG g F x (fderiv ℝ F x (e i)) =
      fderiv ℝ F x (e i) := by
    fin_cases i
    · exact hfix.1
    · exact hfix.2
  conv_lhs => rw [← e.sum_repr v]
  simp only [map_sum, map_smul, hcol]
  simpa only [map_sum, map_smul] using congrArg (fderiv ℝ F x) (e.sum_repr v)
theorem ol5
    {F : aW → Qa ℝ (Fin n)} {x : aW}
    (hF : Qz ℝ ∞ F x)
    (hne : g.inner (F x) (fderiv ℝ F x (EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (fderiv ℝ F x (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ≠ 0) :
    DifferentiableAt ℝ (cfG g F) x := by
  have hG : Qz ℝ ∞ (fun y => g.jd (F y)) x :=
    (g.afL (F x)).comp x hF
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ F) x := hF.fderiv_right (by simp)
  have ha := hD.clm_apply (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 2) ℝ 0))
  have hb := hD.clm_apply (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 2) ℝ 1))
  have hGa := hG.clm_apply ha
  have hGb := hG.clm_apply hb
  have hP := ((hGa.clm_apply ha).inv hne).smul
    ((hGa.smulRight ha).add (hGb.smulRight hb))
  exact hP.differentiableAt (by simp)
theorem tRM
    (D : aO g) (Ds : aO h)
    {F : aW → Qa ℝ (Fin n)} {x : aW}
    (hF : Qz ℝ ∞ F x)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    {c : ℝ} (hc : 0 < c)
    (abP : xZ g F x = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (u v : aW) :
    ayE D Ds F x u v = a5a D F x u v -
      cfG g F x (a5a D F x u v) := by
  let P := cfG g F x
  have hPB : P (ayE D Ds F x u v) = 0 := by
    have hn (w : aW) : g.jd (F x) (fderiv ℝ F x w)
        (ayE D Ds F x u v) = 0 := by
      exact (g.symm (F x) _ _).trans (c7o D Ds hF d7 u v w)
    dsimp only [P, cfG]
    rw [h4J]
    rw [hn, hn]
    simp only [zero_smul, add_zero, smul_zero]
  have hPT := ol4 hc abP (ajw Ds x u v)
  change P (fderiv ℝ F x (ajw Ds x u v)) = _ at hPT
  rw [ayE, map_sub, hPT] at hPB
  have he := sub_eq_zero.mp hPB
  change a5a D F x u v - fderiv ℝ F x (ajw Ds x u v) = _
  rw [← he]
end PoincareMT.ak2
end
end
section
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.amO
variable {n : ℕ}
def aM2 : (Fin n → ℂ) →L[ℝ] Qa ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun q => WithLp.toLp 2 (fun i => (q i).re)
    map_add' := by intro v w; ext i; exact add_re _ _
    map_smul' := by intro r v; ext i; exact smul_re _ _ }
def a7H : (Fin n → ℂ) →L[ℝ] Qa ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun q => WithLp.toLp 2 (fun i => -(q i).im)
    map_add' := by
      intro v w
      ext i
      change -(v i + w i).im = -(v i).im + -(w i).im
      rw [add_im, neg_add]
    map_smul' := by
      intro r v
      ext i
      change -(r • v i).im = r * -(v i).im
      rw [smul_im, smul_eq_mul, mul_neg] }
theorem ol1 (q : Fin n → ℂ) :
    aTt (aM2 q) -
      I • aTt (a7H q) = q := by
  ext i
  change ((q i).re : ℂ) - I * (-(q i).im : ℝ) = q i
  rw [ofReal_neg, mul_neg, sub_neg_eq_add]
  simpa only [mul_comm] using Complex.re_add_im (q i)
theorem b97 (H : ℂ → Qa ℝ (Fin n)) (z : ℂ) :
    aM2 (amD H z) = fderiv ℝ H z 1 ∧
      a7H (amD H z) = fderiv ℝ H z I := by
  constructor <;> ext i
  · change (((fderiv ℝ H z 1 i : ℝ) : ℂ) - I * ((fderiv ℝ H z I i : ℝ) : ℂ)).re = _
    simp
  · change -(((fderiv ℝ H z 1 i : ℝ) : ℂ) - I * ((fderiv ℝ H z I i : ℝ) : ℂ)).im = _
    simp
theorem fdH (s : ℂ) (q : Fin n → ℂ) :
    aM2 (s • q) = s.re • aM2 q + s.im • a7H q ∧
      a7H (s • q) =
        (-s.im) • aM2 q + s.re • a7H q := by
  constructor <;> ext i
  · change (s * q i).re = s.re * (q i).re + s.im * -(q i).im
    rw [mul_re]
    ring
  · change -(s * q i).im = -s.im * (q i).re + s.re * -(q i).im
    rw [mul_im]
    ring
theorem tR9
    {E : Type*} [Qg E] [Qq ℝ E]
    (G : E →L[ℝ] E →L[ℝ] ℝ) (hG : ∀ v w, G v w = G w v)
    {a b : E} (hab : G a b = 0) (hbb : G b b = G a a) (c d : ℝ) :
    G (c • a + d • b) ((-d) • a + c • b) = 0 ∧
      G ((-d) • a + c • b) ((-d) • a + c • b) =
        G (c • a + d • b) (c • a + d • b) := by
  have hba : G b a = 0 := (hG b a).trans hab
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hab, hba, hbb]
  constructor <;> ring
theorem h4G
    (G : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hG : ∀ v w, G v w = G w v) {s : ℂ} (hs : s ≠ 0) (q : Fin n → ℂ)
    (mD : G (aM2 (s • q)) (a7H (s • q)) = 0)
    (hdiag : G (a7H (s • q)) (a7H (s • q)) =
      G (aM2 (s • q)) (aM2 (s • q))) :
    G (aM2 q) (a7H q) = 0 ∧
      G (a7H q) (a7H q) =
        G (aM2 q) (aM2 q) := by
  have alH := tR9 G hG mD hdiag s⁻¹.re s⁻¹.im
  obtain ⟨ha, hb⟩ := fdH s⁻¹ (s • q)
  rw [smul_smul, inv_mul_cancel₀ hs, one_smul] at ha hb
  simpa only [← ha, ← hb] using alH
theorem eL0
    (G : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hpos : ∀ v : Qa ℝ (Fin n), v ≠ 0 → 0 < G v v)
    {q : Fin n → ℂ} (hq : q ≠ 0)
    (hdiag : G (a7H q) (a7H q) =
      G (aM2 q) (aM2 q)) :
    0 < G (aM2 q) (aM2 q) := by
  apply hpos
  intro hr
  have hi : a7H q = 0 := by
    by_contra hi
    have mo := hpos (a7H q) hi
    rw [hdiag, hr, map_zero] at mo
    exact (lt_irrefl 0) mo
  apply hq
  rw [← ol1 q, hr, hi, map_zero, smul_zero, sub_zero]
theorem tSa
    (G : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hG : ∀ v w, G v w = G w v)
    {H : ℂ → Qa ℝ (Fin n)} {z s : ℂ} {q : Fin n → ℂ}
    (hs : s ≠ 0) (xg : amD H z = s • q)
    (mD : G (fderiv ℝ H z 1) (fderiv ℝ H z I) = 0)
    (hdiag : G (fderiv ℝ H z I) (fderiv ℝ H z I) =
      G (fderiv ℝ H z 1) (fderiv ℝ H z 1)) :
    b5k G (aM2 q) (a7H q) =
      b5k G (fderiv ℝ H z 1) (fderiv ℝ H z I) := by
  obtain ⟨ha, hb⟩ := b97 H z
  rw [xg] at ha hb
  obtain ⟨hc, hd⟩ := h4G G hG hs q
    (by simpa only [ha, hb] using mD) (by simpa only [ha, hb] using hdiag)
  obtain ⟨hsa, hsb⟩ := fdH s q
  have hnorm : s.re ^ 2 + s.im ^ 2 ≠ 0 := by
    simpa only [Complex.normSq_apply, sq] using mt Complex.normSq_eq_zero.mp hs
  rw [← ha, ← hb, hsa, hsb]
  exact (tSb G hG hc hd s.re s.im hnorm).symm
theorem ol2
    {H : ℂ → EuclideanSpace ℝ (Fin n)} {q : ℂ → Fin n → ℂ}
    {G : ℂ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U)
    (hUK : U ⊆ K) (hKU : K ⊆ closure U)
    (hG : ContinuousOn G K) (hG1 : ContDiffOn ℝ 1 G U)
    (bK2 : ∀ z ∈ K, ∀ v w, G z v w = G z w v)
    (bbN : ∀ z ∈ K, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < G z v v)
    (hq : ContinuousOn q K) (hq1 : ContDiffOn ℝ 1 q U)
    (a7I : ∀ z ∈ K, q z ≠ 0)
    (xg : ∀ z ∈ U, ∃ s : ℂ, s ≠ 0 ∧ amD H z = s • q z)
    (abP : ∀ z ∈ U,
      G z (fderiv ℝ H z 1) (fderiv ℝ H z I) = 0 ∧
        G z (fderiv ℝ H z I) (fderiv ℝ H z I) = G z (fderiv ℝ H z 1) (fderiv ℝ H z 1))
    (v : ℂ)
    (hdG : MemLp (fun z => fderiv ℝ G z v) 2 (volume.restrict (K ∩ U)))
    (hdq : MemLp (fun z => fderiv ℝ q z v) 2 (volume.restrict (K ∩ U))) :
    let P := fun z => b5k (G z) (aM2 (q z))
      (a7H (q z))
    ContinuousOn P K ∧
      (∀ z ∈ U, P z = b5k (G z) (fderiv ℝ H z 1) (fderiv ℝ H z I)) ∧
      MemLp (fun z => fderiv ℝ P z v) 2 (volume.restrict (K ∩ U)) := by
  let a := fun z => aM2 (q z)
  let b := fun z => a7H (q z)
  have ha : ContinuousOn a K := aM2.continuous.comp_continuousOn hq
  have hb : ContinuousOn b K := a7H.continuous.comp_continuousOn hq
  have ha1 : ContDiffOn ℝ 1 a U := aM2.contDiff.comp_contDiffOn hq1
  have hb1 : ContDiffOn ℝ 1 b U := a7H.contDiff.comp_contDiffOn hq1
  have hc (z : ℂ) (hz : z ∈ U) : G z (a z) (b z) = 0 ∧
      G z (b z) (b z) = G z (a z) (a z) := by
    obtain ⟨s, hs, hf⟩ := xg z hz
    obtain ⟨hca, hcb⟩ := b97 H z
    rw [hf] at hca hcb
    exact h4G (G z) (bK2 z (hUK hz)) hs (q z)
      (by simpa only [hca, hcb] using (abP z hz).1)
      (by simpa only [hca, hcb] using (abP z hz).2)
  have mD : EqOn (fun z => G z (a z) (b z)) (fun _ => 0) K :=
    (show EqOn (fun z => G z (a z) (b z)) (fun _ => 0) U from
      fun z hz => (hc z hz).1).of_subset_closure
        ((hG.clm_apply ha).clm_apply hb) continuousOn_const hUK hKU
  have hdiag : EqOn (fun z => G z (b z) (b z)) (fun z => G z (a z) (a z)) K :=
    (show EqOn (fun z => G z (b z) (b z)) (fun z => G z (a z) (a z)) U from
      fun z hz => (hc z hz).2).of_subset_closure
        ((hG.clm_apply hb).clm_apply hb) ((hG.clm_apply ha).clm_apply ha) hUK hKU
  have hpos (z : ℂ) (hz : z ∈ K) : 0 < G z (a z) (a z) :=
    eL0 (G z) (bbN z hz) (a7I z hz) (hdiag hz)
  have hP : ContinuousOn (fun z => b5k (G z) (a z) (b z)) K := by
    let L := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))
    have hA : ContinuousOn (fun z => (G z (a z)).smulRight (a z)) K :=
      (L.continuous.comp_continuousOn (hG.clm_apply ha)).clm_apply ha
    have hB : ContinuousOn (fun z => (G z (b z)).smulRight (b z)) K :=
      (L.continuous.comp_continuousOn (hG.clm_apply hb)).clm_apply hb
    exact (((hG.clm_apply ha).clm_apply ha).inv₀ (fun z hz => (hpos z hz).ne')).smul
      (hA.add hB)
  have hpart (L : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      MemLp (fun z => fderiv ℝ (fun w => L (q w)) z v) 2 (volume.restrict (K ∩ U)) := by
    apply (L.comp_memLp' hdq).ae_eq
    filter_upwards [ae_restrict_mem (hK.measurableSet.inter hU.measurableSet)] with z hz
    have hh := L.hasFDerivAt.comp z
      ((hq1.contDiffAt (hU.mem_nhds hz.2)).differentiableAt one_ne_zero).hasFDerivAt
    exact (congrArg (fun D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n) => D v) hh.fderiv).symm
  refine ⟨hP, ?_, tSc hK hU hG ha hb hG1 ha1 hb1
    (fun z hz => (hpos z hz).ne') v hdG (hpart aM2) (hpart a7H)⟩
  intro z hz
  obtain ⟨s, hs, hf⟩ := xg z hz
  exact tSa (G z) (bK2 z (hUK hz)) hs hf
    (abP z hz).1 (abP z hz).2
end PoincareMT.amO
end
end
section
noncomputable section
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff
namespace PoincareMT.amO
theorem fI4
    {E : Type*} [Qg E] [Qq ℝ E]
    {q : ℂ → E} {K U : Set ℂ} (hK : Qk K) (hKU : UniqueDiffOn ℝ K)
    (hU : IsOpen U) (hUK : U ⊆ K) (hq : Qj ℝ 1 q K) (v : ℂ) :
    MemLp (fun z => fderiv ℝ q z v) 2 (volume.restrict (K ∩ U)) := by
  have hd : Qi (fun z => fderivWithin ℝ q K z v) K :=
    (hq.continuousOn_fderivWithin hKU le_rfl).clm_apply continuousOn_const
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd
  have hmeas : MeasurableSet (K ∩ U) := hK.measurableSet.inter hU.measurableSet
  let mu := volume.restrict (K ∩ U)
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    (lt_of_le_of_lt (measure_mono inter_subset_left) hK.measure_lt_top).ne
  have hmem : MemLp (fun z => fderivWithin ℝ q K z v) 2 mu :=
    MemLp.of_bound ((hd.mono inter_subset_left).aestronglyMeasurable hmeas) C
      ((ae_restrict_mem hmeas).mono fun z hz => hC z hz.1)
  apply hmem.ae_eq
  filter_upwards [ae_restrict_mem hmeas] with z hz
  rw [fderivWithin_of_mem_nhds (mem_of_superset (hU.mem_nhds hz.2) hUK)]
theorem tR6
    {E : Type*} [Qg E] [Qq ℂ E] [CompleteSpace E]
    {L : ℂ → E →L[ℂ] E} {q : ℂ → E} {K U : Set ℂ}
    (hK : Qk K) (hKU : UniqueDiffOn ℝ K) (hU : IsOpen U) (hUK : U ⊆ K)
    (hL : Qj ℝ 1 L K) (hunit : ∀ z ∈ K, IsUnit (L z))
    (hq : Qi q K) (hq1 : Qj ℝ 1 q U) (v : ℂ)
    (hdq : MemLp (fun z => fderiv ℝ q z v) 2 (volume.restrict (K ∩ U))) :
    MemLp (fun z => fderiv ℝ (fun w => Ring.inverse (L w) (q w)) z v)
      2 (volume.restrict (K ∩ U)) := by
  let T := (E →L[ℂ] E) × E
  let p : ℂ → T := fun z => (L z, q z)
  let V : Set T := {w | IsUnit w.1}
  let H : T → E := fun w => Ring.inverse w.1 w.2
  have hV : IsOpen V := Units.isOpen.preimage continuous_fst
  have hInv : Qj ℝ 1 (fun w : T => Ring.inverse w.1) V := by
    intro w hw
    obtain ⟨u, hu⟩ := hw
    have hh : Qz ℝ 1 Ring.inverse w.1 := by
      simpa only [hu] using contDiffAt_ringInverse ℝ (n := 1) u
    exact (hh.comp w contDiffAt_fst).contDiffWithinAt
  have hH : Qj ℝ 1 H V := by
    let R := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
    exact (R.contDiff.comp_contDiffOn hInv).clm_apply contDiffOn_snd
  have hL1 : Qj ℝ 1 L U := hL.mono hUK
  have hp : Qi p K := hL.continuousOn.prodMk hq
  have hp1 : Qj ℝ 1 p U := hL1.prodMk hq1
  have hdp : MemLp (fun z => fderiv ℝ p z v) 2 (volume.restrict (K ∩ U)) := by
    have hm : MemLp (fun z => (fderiv ℝ L z v, fderiv ℝ q z v)) 2
        (volume.restrict (K ∩ U)) :=
      memLp_prod_iff.mpr ⟨fI4 hK hKU hU hUK hL v, hdq⟩
    apply hm.ae_eq
    filter_upwards [ae_restrict_mem (hK.measurableSet.inter hU.measurableSet)] with z hz
    have hD := ((hL1.contDiffAt (hU.mem_nhds hz.2)).differentiableAt
      one_ne_zero).hasFDerivAt.prodMk
        ((hq1.contDiffAt (hU.mem_nhds hz.2)).differentiableAt one_ne_zero).hasFDerivAt
    exact (congrArg (fun D : ℂ →L[ℝ] T => D v) hD.fderiv).symm
  exact jsc hK hU hV hp hp1 (fun z hz => hunit z hz) hH v hdp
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
variable {n : ℕ}
def h4A (H : ℂ → Qa ℝ (Fin n))
    (L : Qa ℝ (Fin n) → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
    (r : ℝ) (z : ℂ) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  bfo ((fderiv ℝ L (H z)).comp
    (fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z))
def b92 (H : ℂ → Qa ℝ (Fin n))
    (L : Qa ℝ (Fin n) → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
    (r : ℝ) (z : ℂ) : Fin n → ℂ := L (H z) (aEQ H r z)
def gsJ {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (D : aO g) (H : ℂ → Qa ℝ (Fin n))
    (L : Qa ℝ (Fin n) → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
    (r : ℝ) (z : ℂ) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  (h4A H L r z + L (H z) * gsK D H r z) *
    Ring.inverse (L (H z))
theorem olA
    {H : ℂ → Qa ℝ (Fin n)}
    {L : Qa ℝ (Fin n) → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    {r : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) r ∩ {w | 0 < w.im})
    (hH : DifferentiableAt ℝ H z) (hL : DifferentiableAt ℝ L (H z)) :
    h4A H L r z = ahO (L ∘ H) z := by
  rw [h4A, fderivWithin_of_mem_nhds (dzH hz)]
  exact congrArg bfo (fderiv_comp z hL hH).symm
theorem k2r
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    {H : ℂ → Qa ℝ (Fin n)}
    {L : Qa ℝ (Fin n) → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    {r : ℝ} (hr : 0 < r) {V : Set (Qa ℝ (Fin n))}
    (hV : IsOpen V) (hL : Qj ℝ ∞ L V)
    (hH : Qj ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hHV : MapsTo H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) V)
    (hunit : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}, IsUnit (L (H z))) :
    Qi (b92 H L r)
        (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) ∧
      Qi (gsJ D H L r)
        (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) := by
  obtain ⟨hF, hA⟩ := olw D hr hH
  have hLc := hL.continuousOn.comp hH.continuousOn hHV
  have hLd := (hL.continuousOn_fderiv_of_isOpen hV (by simp)).comp
    hH.continuousOn hHV
  have hHd := hH.continuousOn_fderivWithin
    (bsY hr).2.2.1 le_rfl
  have hB : Qi (h4A H L r)
      (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) :=
    bfo.continuous.comp_continuousOn (hLd.clm_comp hHd)
  have hInv : Qi (fun z => Ring.inverse (L (H z)))
      (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) := by
    intro z hz
    obtain ⟨u, hu⟩ := hunit z hz
    have hi : Qz ℝ 1 Ring.inverse (L (H z)) := by
      simpa only [hu] using contDiffAt_ringInverse ℝ (n := 1) u
    exact hi.continuousAt.comp_continuousWithinAt (f := L ∘ H) (hLc z hz)
  exact ⟨hLc.clm_apply hF, (hB.add (hLc.mul hA)).mul hInv⟩
theorem k2s
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    {H : ℂ → Qa ℝ (Fin n)}
    {L : Qa ℝ (Fin n) → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    {r : ℝ} {V : Set (Qa ℝ (Fin n))}
    (hV : IsOpen V) (hL : Qj ℝ ∞ L V)
    (hH : Qj ℝ ∞ H (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (hHV : MapsTo H (ball (0 : ℂ) r ∩ {z | 0 < z.im}) V)
    (hunit : ∀ z ∈ ball (0 : ℂ) r ∩ {w | 0 < w.im}, IsUnit (L (H z)))
    (heq : ∀ z ∈ ball (0 : ℂ) r ∩ {w | 0 < w.im},
      ahO (amD H) z = bfp D H z (amD H z)) :
    Qj ℝ 1 (b92 H L r)
        (ball (0 : ℂ) r ∩ {z | 0 < z.im}) ∧
      Qj ℝ 1 (gsJ D H L r)
        (ball (0 : ℂ) r ∩ {z | 0 < z.im}) ∧
      ∀ z ∈ ball (0 : ℂ) r ∩ {w | 0 < w.im},
        ahO (b92 H L r) z =
          gsJ D H L r z (b92 H L r z) := by
  let U := ball (0 : ℂ) r ∩ {z | 0 < z.im}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  obtain ⟨hF, hA, hFeq⟩ := tQY D hH heq
  have hLc : Qj ℝ ∞ (L ∘ H) U := hL.comp hH hHV
  have hLc1 : ContDiffOn ℝ 1 (L ∘ H) U := hLc.of_le (by simp)
  have hB : Qj ℝ 1 (h4A H L r) U := by
    have hder : Qj ℝ 1 (fderiv ℝ (L ∘ H)) U :=
      hLc.fderiv_of_isOpen (m := 1) hU (by decide)
    apply (bfo.contDiff.comp_contDiffOn hder).congr
    intro z hz
    exact olA hz
      ((hH.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
      ((hL.contDiffAt (hV.mem_nhds (hHV hz))).differentiableAt (by simp))
  have hInv : Qj ℝ 1 (fun z => Ring.inverse (L (H z))) U := by
    intro z hz
    obtain ⟨u, hu⟩ := hunit z hz
    have hi : Qz ℝ 1 Ring.inverse (L (H z)) := by
      simpa only [hu] using contDiffAt_ringInverse ℝ (n := 1) u
    exact (hi.comp z (hLc1.contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
  let R := ContinuousLinearMap.restrictScalarsL ℂ (Fin n → ℂ) (Fin n → ℂ) ℝ ℝ
  refine ⟨(R.contDiff.comp_contDiffOn hLc1).clm_apply hF,
    (hB.add (hLc1.mul hA)).mul hInv, ?_⟩
  intro z hz
  have hHz := (hH.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hLz := (hL.contDiffAt (hV.mem_nhds (hHV hz))).differentiableAt (by simp)
  have hp := tQh
    ((hF.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    ((hLc1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    (hunit z hz) (hFeq z hz)
  change ahO (fun w => L (H w) (aEQ H r w)) z = _
  simpa only [b92, gsJ,
    olA hz hHz hLz, Function.comp_apply] using hp
end PoincareMT.atB
end
end
section
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
universe u
namespace PoincareMT.u9
theorem tC6
    {E : Type u} [Qg E] [Qq ℝ E]
    [FiniteDimensional ℝ E]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    {U : Set E} (hU : IsOpen U) (hB : Qj ℝ ∞ B U)
    (hinv : ∀ y ∈ U, (B y).IsInvertible)
    (hsymm : ∀ y ∈ U, ∀ v w, B y v w = B y w v)
    {x : E} (hx : x ∈ U) :
    ∃ epsilon r : ℝ,
      0 < epsilon ∧ 0 < r ∧ ball x epsilon ⊆ U ∧
      ∃ Gamma : (E × E) × ℝ → E × E,
        Qj ℝ ∞ Gamma
          ((ball x epsilon ×ˢ ball 0 r) ×ˢ Ioo (-2 : ℝ) 2) ∧
        (∀ y ∈ ball x epsilon, ∀ v ∈ ball 0 r,
          Gamma ((y, v), 0) = (y, v) ∧
          ∀ t ∈ Ioo (-2 : ℝ) 2,
            (Gamma ((y, v), t)).1 ∈ U ∧
            Qn (fun s => Gamma ((y, v), s))
              (aMY B (Gamma ((y, v), t))) t) ∧
        (∀ y ∈ ball x epsilon, ∀ t ∈ Ioo (-2 : ℝ) 2,
          Gamma ((y, 0), t) = (y, 0)) ∧
        (∀ y ∈ ball x epsilon,
          HasFDerivAt (fun v => (Gamma ((y, v), 1)).1)
            (ContinuousLinearMap.id ℝ E) 0) := by
  have aaL := eog
    (z := (x, (0 : E))) (hB.contDiffAt (hU.mem_nhds hx)) (hinv x hx)
  obtain ⟨K, Q, hQ, hK⟩ :=
    (aaL.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  have hQU : Q ∩ (U ×ˢ univ) ∈ 𝓝 (x, (0 : E)) :=
    inter_mem hQ ((hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)
  obtain ⟨R, hR, hRQ⟩ := Metric.mem_nhds_iff.mp hQU
  obtain ⟨V, delta, dQ, hV, hxV, hVU, hdelta, aaV, oC, hspec⟩ :=
    he9 hU hB hinv hsymm hx (0 : E)
  let W := (V ×ˢ Ioo (-delta) delta) ∩ dQ ⁻¹' ball (x, 0) (R / 4)
  have amu : IsOpen W := aaV.continuousOn.isOpen_inter_preimage
    (hV.prod isOpen_Ioo) isOpen_ball
  have bzG : ((x, (0 : E)), 0) ∈ W := by
    refine ⟨⟨hxV, ⟨by linarith, hdelta⟩⟩, ?_⟩
    change dQ ((x, 0), 0) ∈ ball (x, 0) (R / 4)
    rw [oC (x, 0) hxV]
    exact mem_ball_self (by linarith)
  obtain ⟨e, he, heW⟩ := Metric.isOpen_iff.mp amu _ bzG
  let d := min e (R / 4)
  have hd : 0 < d := lt_min he (by linarith)
  have hde : d ≤ e := min_le_left _ _
  have hdR : d ≤ R / 4 := min_le_right _ _
  have hsub (y : E) (hy : y ∈ ball x d) (v : E) (hv : v ∈ ball 0 d)
      (t : ℝ) (ht : t ∈ Ioo (-d) d) : ((y, v), t) ∈ W := by
    apply heW
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(mem_ball.mp hy).trans_le hde, (mem_ball.mp hv).trans_le hde⟩
    · rw [Real.dist_eq, sub_zero]
      exact (abs_lt.mpr ht).trans_le hde
  have hball : ball x d ⊆ U := by
    intro y hy
    exact (hVU (hsub y hy 0 (mem_ball_self hd) 0 ⟨by linarith, hd⟩).1.1).1
  have hcenter (y : E) (hy : y ∈ ball x d) :
      dist (y, (0 : E)) (x, 0) < R / 4 := by
    rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)]
    exact (mem_ball.mp hy).trans_le hdR
  have oew (y : E) (hy : y ∈ ball x d) :
      ball (y, (0 : E)) (R / 2) ⊆ ball (x, 0) R := by
    intro z hz
    have hy0 := hcenter y hy
    have hz0 := dist_triangle z (y, (0 : E)) (x, 0)
    rw [mem_ball] at hz ⊢
    linarith
  have b8U (y : E) (hy : y ∈ ball x d) (v : E) (hv : v ∈ ball 0 d)
      (t : ℝ) (ht : t ∈ Ioo (-d) d) :
      dQ ((y, v), t) ∈ ball (y, 0) (R / 2) := by
    have hz : dist (dQ ((y, v), t)) (x, 0) < R / 4 :=
      mem_ball.mp (hsub y hy v hv t ht).2
    have hy0 : dist (x, (0 : E)) (y, 0) < R / 4 := by
      rw [dist_comm]
      exact hcenter y hy
    have htri := dist_triangle (dQ ((y, v), t)) (x, (0 : E)) (y, 0)
    rw [mem_ball]
    linarith
  let D (y : E) (hy : y ∈ ball x d) :
      abq.cO1 B U y :=
    { radius := d
      radius_pos := hd
      fE4 := R / 2
      nYs := by linarith
      kOm := fun z hz => (hRQ (oew y hy hz)).2
      constant := K
      lipschitz := hK.mono (fun z hz => (hRQ (oew y hy hz)).1)
      flow := fun p => dQ ((y, p.1), p.2)
      smooth := aaV.comp
        ((contDiffOn_const.prodMk contDiffOn_fst).prodMk contDiffOn_snd)
        (fun p hp => (hsub y hy p.1 hp.1 p.2 hp.2).1)
      initial := fun v hv =>
        oC (y, v) (hsub y hy v hv 0 ⟨by linarith, hd⟩).1.1
      hasDerivAt := fun v hv t ht =>
        (hspec (y, v) (hsub y hy v hv t ht).1.1 t (hsub y hy v hv t ht).1.2).2.1
      stays := b8U y hy }
  let tau := d / 2
  have kB : 0 < tau := half_pos hd
  let r := tau * d
  have hr : 0 < r := mul_pos kB hd
  have aev (v : E) (hv : v ∈ ball 0 r) : tau⁻¹ • v ∈ ball 0 d := by
    have hvn : ‖v‖ < tau * d := by simpa only [mem_ball, dist_zero_right, r] using hv
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr kB)]
    calc
      tau⁻¹ * ‖v‖ < tau⁻¹ * (tau * d) :=
        mul_lt_mul_of_pos_left hvn (inv_pos.mpr kB)
      _ = d := by rw [← mul_assoc, inv_mul_cancel₀ kB.ne', one_mul]
  let Gamma : (E × E) × ℝ → E × E := fun z =>
    abq.b9k tau
      (dQ ((z.1.1, tau⁻¹ • z.1.2), tau * z.2))
  have anc : ContDiff ℝ ∞ (fun z : (E × E) × ℝ =>
      ((z.1.1, tau⁻¹ • z.1.2), tau * z.2)) := by fun_prop
  have hmaps : MapsTo (fun z : (E × E) × ℝ =>
      ((z.1.1, tau⁻¹ • z.1.2), tau * z.2))
      ((ball x d ×ˢ ball 0 r) ×ˢ Ioo (-2 : ℝ) 2) (V ×ˢ Ioo (-delta) delta) := by
    intro z hz
    have htime : tau * z.2 ∈ Ioo (-d) d :=
      (D z.1.1 hz.1.1).hf9 hz.2
    exact (hsub z.1.1 hz.1.1 (tau⁻¹ • z.1.2)
      (aev z.1.2 hz.1.2) (tau * z.2) htime).1
  have ahj : Qj ℝ ∞ Gamma
      ((ball x d ×ˢ ball 0 r) ×ˢ Ioo (-2 : ℝ) 2) :=
    (abq.b9k (E := E) tau).contDiff.contDiffOn.comp
      (aaV.comp anc.contDiffOn hmaps) (fun _ _ => mem_univ _)
  refine ⟨d, r, hd, hr, hball, Gamma, ahj, ?_, ?_, ?_⟩
  · intro y hy v hv
    have hvD : v ∈ (D y hy).domain := aev v hv
    refine ⟨(D y hy).gob hvD, ?_⟩
    intro t ht
    exact ⟨(D y hy).faW hvD ht, (D y hy).eJg hvD ht⟩
  · intro y hy t ht
    dsimp only [Gamma]
    rw [smul_zero]
    have hz : dQ ((y, 0), tau * t) = (y, 0) :=
      (D y hy).zero ((D y hy).hf9 ht)
    rw [hz]
    ext <;> simp only [abq.jjv,
      abq.sYc, smul_zero]
  · intro y hy
    have heq : (fun v => (Gamma ((y, v), 1)).1) = (D y hy).exponential := by
      funext v
      exact (D y hy).fE5 v
    rw [heq]
    exact (D y hy).hf8
end PoincareMT.u9
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold
variable {n : ℕ}
private theorem soz :
    IsProperMap (fun x : Qa ℝ (Fin n) => ‖x‖ ^ 2) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨by fun_prop, ?_⟩
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  apply (isCompact_closedBall (0 : Qa ℝ (Fin n)) (|R| + 1)).of_isClosed_subset
    (hK.isClosed.preimage (by fun_prop))
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ R := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖x‖))] using hR _ hx
  nlinarith [norm_nonneg x, abs_nonneg R, le_abs_self R]
theorem soA
    {J : Set ℝ} (hJ : IsOpen J) (hcJ : Convex ℝ J)
    {X : ℝ → (x : Qa ℝ (Fin n)) → Qd (𝓡 n) x}
    (hX : Qm (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun tx : ℝ × Qa ℝ (Fin n) =>
        (⟨tx.2, X tx.1 tx.2⟩ : TangentBundle (𝓡 n) (Qa ℝ (Fin n))))
      (J ×ˢ univ))
    (hsupport : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ J →
      ∃ K : Set (Qa ℝ (Fin n)), Qk K ∧
        ∀ t ∈ Icc a b, ∀ x ∉ K, X t x = 0) :
    ∃ E : ℝ → ℝ → Qa ℝ (Fin n) → Qa ℝ (Fin n),
      (∀ s ∈ J, ∀ x, E s s x = x) ∧
      (∀ s ∈ J, Qj ℝ ∞
        (fun p : ℝ × Qa ℝ (Fin n) => E s p.1 p.2) (J ×ˢ univ)) ∧
      (∀ s ∈ J, ∀ x, ∀ t ∈ J,
        Qn (fun r => E s r x) (X t (E s t x)) t) ∧
      (∀ s ∈ J, ∀ t ∈ J, ∀ r ∈ J, ∀ x, E t r (E s t x) = E s r x) ∧
      (∀ s ∈ J, ∀ t ∈ J, Function.LeftInverse (E t s) (E s t) ∧
        Function.RightInverse (E t s) (E s t)) := by
  have adh : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ J → ∃ A : ℝ, 0 ≤ A ∧
      ∀ t ∈ Icc a b, ∀ x : Qa ℝ (Fin n),
        |mvfderiv (𝓡 n) (fun y => ‖y‖ ^ 2) x (X t x)| ≤ A := by
    intro a b hab hsub
    obtain ⟨K, hK, hzero⟩ := hsupport a b hab hsub
    let g : ℝ × Qa ℝ (Fin n) → ℝ :=
      fun p => 2 * inner ℝ p.2 (X p.1 p.2)
    have hinner : Qu (fun v : TangentBundle (𝓡 n)
        (Qa ℝ (Fin n)) => inner ℝ v.1 v.2) := by
      exact (FiberBundle.continuous_proj _ _).inner
        (contMDiff_snd_tangentBundle_modelSpace
          (Qa ℝ (Fin n)) (𝓡 n) (n := ∞)).continuous
    have hg : Qi g (Icc a b ×ˢ K) := by
      apply continuousOn_const.mul
      exact hinner.comp_continuousOn
        (hX.continuousOn.mono (Set.prod_mono hsub (subset_univ K)))
    obtain ⟨A, hA⟩ := ((isCompact_Icc.prod hK).image_of_continuousOn hg).isBounded.exists_norm_le
    refine ⟨max A 0, le_max_right _ _, ?_⟩
    intro t ht x
    have he : mvfderiv (𝓡 n) (fun y : Qa ℝ (Fin n) => ‖y‖ ^ 2) x
        (X t x) = g (t, x) := by
      simp only [mvfderiv, NormedSpace.fromTangentSpace, mfderiv_eq_fderiv,
        fderiv_norm_sq_apply]
      change (2 • (innerSL ℝ) x) (X t x) = 2 * inner ℝ x (X t x)
      simp [innerSL_apply_apply]
    rw [he]
    by_cases hx : x ∈ K
    · have hgx : ‖g (t, x)‖ ≤ A := hA _ ⟨(t, x), ⟨ht, hx⟩, rfl⟩
      have hgx' : |g (t, x)| ≤ A := by simpa only [Real.norm_eq_abs] using hgx
      exact hgx'.trans (le_max_left _ _)
    · simp only [g, hzero t ht x hx, inner_zero_right, mul_zero, abs_zero]
      exact le_max_right _ _
  obtain ⟨E, hi, hs, ho, hc, hinv⟩ :=
    nLB hJ hcJ hX
      (contDiff_norm_sq ℝ).contMDiff soz adh
  refine ⟨E, hi, ?_, ?_, hc, hinv⟩
  · intro s hsJ
    have h := hs s hsJ
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffOn
  · intro s hsJ x t htJ
    exact hasDerivAt_iff_hasFDerivAt.mpr (ho s hsJ x t htJ).hasFDerivAt
end Poincare.Manifold
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
variable {M : Type} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qh M] [Qo M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qx M]
theorem yFe
    (P : auG) (K : oz 3 M)
    (p q : M) {r ν : ℝ} (hr : 0 < r) (hν : 0 ≤ ν)
    (hq : q ∈ (K.flow.metric 0).ball p (2 * r))
    (z9 : ENNReal.ofReal (ν * r ^ 3) ≤
      m7 (K.flow.metric 0) ((K.flow.metric 0).ball p r)) :
    ∀ a : ℝ, 0 < a → a ≤ 3 * r →
      ENNReal.ofReal ((ν / 27) * a ^ 3) ≤
        m7 (K.flow.metric 0) ((K.flow.metric 0).ball q a) := by
  let g := K.flow.metric 0
  let := g.toMetricSpace
  have b8Q : dist p q < 2 * r := by
    rw [← g.toMetricSpace_ball, Metric.mem_ball, dist_comm] at hq
    exact hq
  have hsubset : g.ball p r ⊆ g.ball q (3 * r) := by
    rw [← g.toMetricSpace_ball, ← g.toMetricSpace_ball]
    intro y hy
    have hpy : dist p y < r := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hy
    rw [Metric.mem_ball, dist_comm]
    linarith [dist_triangle q p y, dist_comm q p]
  have abo : ENNReal.ofReal (ν * r ^ 3) ≤
      m7 g (g.ball q (3 * r)) :=
    z9.trans (MeasureTheory.measure_mono hsubset)
  have hratio : ENNReal.ofReal (ν / 27) ≤
      cS7 g q ⟨3 * r, by positivity⟩ := by
    have h := ENNReal.div_le_div_right abo (ENNReal.ofReal (3 * r) ^ 3)
    have hcancel : ν * r ^ 3 / (3 * r) ^ 3 = ν / 27 := by
      field_simp
      ring
    rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 3 * r),
      ← ENNReal.ofReal_div_of_pos (by positivity : 0 < (3 * r) ^ 3), hcancel] at h
    simpa only [cS7, ENNReal.ofReal_pow (by positivity : 0 ≤ 3 * r)] using h
  intro a ha har
  have cQ : ENNReal.ofReal (ν / 27) ≤ cS7 g q ⟨a, ha⟩ :=
    hratio.trans (P.isz M K 0 le_rfl q
      (show (⟨a, ha⟩ : gFM) ≤ ⟨3 * r, by positivity⟩ from har))
  have hden0 : ENNReal.ofReal a ^ 3 ≠ 0 := pow_ne_zero _ (by positivity)
  have yFf : ENNReal.ofReal a ^ 3 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have h := (ENNReal.le_div_iff_mul_le (Or.inl hden0) (Or.inl yFf)).mp cQ
  rw [ENNReal.ofReal_mul (div_nonneg hν (by norm_num : (0 : ℝ) ≤ 27)),
    ENNReal.ofReal_pow ha.le]
  exact h
theorem yFg
    (P : auG) (K : oz 3 M)
    (p x : M) {r ν : ℝ} (hr : 0 < r) (hν : 0 ≤ ν)
    (hx : x ∈ (K.flow.metric 0).ball p r)
    (z9 : ENNReal.ofReal (ν * r ^ 3) ≤
      m7 (K.flow.metric 0) ((K.flow.metric 0).ball p r)) :
    ∃ q : M, ∃ s : ℝ, q ∈ (K.flow.metric 0).ball p (2 * r) ∧
      0 < s ∧ s ≤ r ∧
      (K.flow.connection 0).aF x ≤ (K.flow.connection 0).aF q ∧
      s * Real.sqrt ((K.flow.connection 0).aF q) =
        r * Real.sqrt ((K.flow.connection 0).aF x) / 2 ∧
      (∀ t : ℝ, t ≤ 0 → ∀ y ∈ (K.flow.metric 0).ball q s,
        |(K.flow.connection t).iQ y| ≤
          4 * (K.flow.connection 0).aF q) ∧
      ∀ a : ℝ, 0 < a → a ≤ 3 * r →
        ENNReal.ofReal ((ν / 27) * a ^ 3) ≤
          m7 (K.flow.metric 0) ((K.flow.metric 0).ball q a) := by
  obtain ⟨q, s, hq, hs, hsr, hR, jg, _, _, hbound⟩ :=
    yFb P K p x hr hx
  exact ⟨q, s, hq, hs, hsr, hR, jg, hbound,
    yFe P K p q hr hν hq z9⟩
end PoincareMT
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
namespace aGJ
noncomputable def dTr
    {kappa : ℝ} {source target : awl kappa}
    {U : Set target.carrier.carrier}
    (e : aGJ (source := source) (target := target) (Iic 0 ×ˢ U))
    (q : target.carrier.carrier) (z : Qa ℝ (Fin 3)) :
    Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ := by
  let c := extChartAt (𝓡 3) q
  let f := fun y ↦ (e.toFun (0, y)).2
  let : Qg (Qd (𝓡 3) (f (c.symm z))) := by
    unfold TangentSpace
    infer_instance
  let : Qq ℝ (Qd (𝓡 3) (f (c.symm z))) := by
    unfold TangentSpace
    infer_instance
  let A : Qa ℝ (Fin 3) →L[ℝ] Qd (𝓡 3) (f (c.symm z)) :=
    (mfderiv (𝓡 3) (𝓡 3) f (c.symm z)).comp
    (mfderiv (𝓡 3) (𝓡 3) c.symm z)
  exact ContinuousLinearMap.bilinearComp
    (E := Qd (𝓡 3) (f (c.symm z)))
    (F := Qd (𝓡 3) (f (c.symm z))) (G := ℝ)
    (E' := Qa ℝ (Fin 3)) (F' := Qa ℝ (Fin 3))
    ((source.flow.flow.metric 0).inner (f (c.symm z))) A A
end aGJ
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem pep
    (hconv : aqw G e)
    (q : G.limit.carrier.carrier) {K : Set (Qa ℝ (Fin 3))}
    (hK : Qk K) (lC : K ⊆ (extChartAt (𝓡 3) q).target) :
    TendstoUniformlyOn (fun k ↦ (e k).dTr q)
      ((G.limit.flow.flow.metric 0).c7 (extChartAt (𝓡 3) q).symm)
      atTop K := by
  let : Qg (Qa ℝ (Fin 3) →L[ℝ]
      Qa ℝ (Fin 3) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  obtain ⟨j, hj⟩ := G.aoZ
    (hK.image_of_continuousOn ((continuousOn_extChartAt_symm q).mono lC))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  obtain ⟨N, _, hN⟩ := hconv q j 0 ({0} ×ˢ K) (isCompact_singleton.prod hK)
    (by
      rintro ⟨t, z⟩ ⟨ht, hz⟩
      refine ⟨?_, lC hz, hj (mem_image_of_mem _ hz)⟩
      exact (mem_singleton_iff.mp ht).le)
    (epsilon / 10) (by positivity)
  filter_upwards [eventually_ge_atTop N] with k hk z hz
  rw [dist_eq_norm, norm_sub_rev]
  have hentry (a b : Fin 3) :
      |((e k).dTr q z -
          (G.limit.flow.flow.metric 0).c7 (extChartAt (𝓡 3) q).symm z)
        (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)| ≤ epsilon / 10 := by
    have h := hN k hk a b (0, z) ⟨mem_singleton 0, hz⟩
    dsimp only [cSr] at h
    rw [← dist_eq_norm, dist_iteratedFDerivWithin_zero, dist_eq_norm] at h
    exact h.le
  have hnorm := atf.fFz
    ((e k).dTr q z -
      (G.limit.flow.flow.metric 0).c7 (extChartAt (𝓡 3) q).symm z)
    (by positivity : 0 ≤ epsilon / 10) hentry
  exact hnorm.trans_lt (by norm_num; linarith)
theorem wgs
    (hconv : aqw G e) (p : G.limit.carrier.carrier) :
    ∃ V ∈ 𝓝 p, ∀ᶠ k in atTop, ∀ x ∈ V, ∀ v : Qd (𝓡 3) x,
      dDo (e k) 0 x v v ≤
        2 * (G.limit.flow.flow.metric 0).inner x v v := by
  let E := Qa ℝ (Fin 3)
  let : Qg (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let c := extChartAt (𝓡 3) p
  let g := G.limit.flow.flow.metric 0
  have hpc : p ∈ c.source := mem_extChartAt_source p
  obtain ⟨K, c79, hKt, hK⟩ := local_compact_nhds
    ((isOpen_extChartAt_target (I := 𝓡 3) p).mem_nhds (c.map_source hpc))
  have hcont : Qi (g.c7 c.symm) K := by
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
    (hconv.pep p hK hKt) a ha
  let V := c.source ∩ c ⁻¹' K
  have hV : V ∈ 𝓝 p := inter_mem
    ((isOpen_extChartAt_source (I := 𝓡 3) p).mem_nhds hpc)
    ((continuousAt_extChartAt (I := 𝓡 3) p).preimage_mem_nhds c79)
  refine ⟨V, hV, ?_⟩
  filter_upwards [hcoeff] with k hk x hx v
  let w := mfderiv (𝓡 3) (𝓡 3) c x v
  have hnorm : ‖(e k).dTr p (c x) -
      g.c7 c.symm (c x)‖ ≤ a := by
    simpa only [dist_eq_norm, norm_sub_rev] using (hk (c x) hx.2).le
  have zL : |(e k).dTr p (c x) w w -
      g.c7 c.symm (c x) w w| ≤ a * ‖w‖ ^ 2 := by
    calc
      _ ≤ ‖(e k).dTr p (c x) -
          g.c7 c.symm (c x)‖ * ‖w‖ * ‖w‖ := by
        simpa only [sub_apply, Real.norm_eq_abs] using
          ((e k).dTr p (c x) -
            g.c7 c.symm (c x)).le_opNorm₂ w w
      _ ≤ a * ‖w‖ ^ 2 := by
        simpa only [pow_two, mul_assoc] using
          mul_le_mul_of_nonneg_right hnorm (mul_nonneg (norm_nonneg w) (norm_nonneg w))
  have hbound : (e k).dTr p (c x) w w ≤
      2 * g.c7 c.symm (c x) w w := by
    have hh := (abs_le.mp zL).2
    linarith [jG (c x) hx.2 w]
  have hderiv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓡 3) hx.1
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hderiv
  have hv : mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w = v :=
    congrArg (fun L ↦ L v) hderiv
  have hcx : c.symm (c x) = x := c.left_inv hx.1
  change dDo (e k) 0 (c.symm (c x))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w)
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w) ≤
    2 * g.inner (c.symm (c x))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w)
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w) at hbound
  erw [hv, hcx] at hbound
  exact hbound
theorem peu
    (hconv : aqw G e)
    {K : Set G.limit.carrier.carrier} (hK : Qk K) :
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v : Qd (𝓡 3) x,
      dDo (e k) 0 x v v ≤
        2 * (G.limit.flow.flow.metric 0).inner x v v := by
  classical
  choose V hV hbound using hconv.wgs
  obtain ⟨s, _, hs⟩ := hK.elim_nhds_subcover V (fun x _ ↦ hV x)
  have hall := s.eventually_all.mpr (fun x _ ↦ hbound x)
  filter_upwards [hall] with k hk x hx v
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs hx)
  exact hk p hp x hxp v
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aGJ
variable {kappa : ℝ} {source target : awl kappa}
  {J : Set ℝ} {U : Set target.carrier.carrier}
  (e : aGJ (source := source) (target := target) (J ×ˢ U))
  {t : ℝ} (ht : t ∈ J)
theorem pem (ht : t ∈ J) :
    Qm (𝓡 3) (𝓡 3) ∞ (fun y ↦ (e.inverse (t, y)).2)
      ((fun x ↦ (e.toFun (t, x)).2) '' U) := by
  have hmaps : MapsTo (fun y : source.carrier.carrier ↦ (t, y))
      ((fun x ↦ (e.toFun (t, x)).2) '' U) (e.toFun '' (J ×ˢ U)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(t, x), ⟨ht, hx⟩, Prod.ext (e.bv0 t x) rfl⟩
  intro y hy
  exact ((e.cBr.comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn hmaps) y hy).snd
noncomputable def baT (hU : IsOpen U) :
    Qr target.carrier.carrier source.carrier.carrier := by
  let f := fun x ↦ (e.toFun (t, x)).2
  let g := fun y ↦ (e.inverse (t, y)).2
  have hleft (x : target.carrier.carrier) (hx : x ∈ U) : g (f x) = x := by
    have hp : e.toFun (t, x) = (t, f x) := Prod.ext (e.bv0 t x) rfl
    simpa only [hp] using congrArg Prod.snd (e.tA (t, x) ⟨ht, hx⟩)
  exact
    { toFun := f
      invFun := g
      source := U
      target := f '' U
      map_source' := fun x hx ↦ mem_image_of_mem f hx
      map_target' := by rintro _ ⟨x, hx, rfl⟩; simpa only [hleft x hx] using hx
      left_inv' := hleft
      right_inv' := by rintro _ ⟨x, hx, rfl⟩; rw [hleft x hx]
      open_source := hU
      open_target := e.peo hU ht
      continuousOn_toFun := fun x hx ↦
        (e.eSy hU ht hx).continuousAt.continuousWithinAt
      continuousOn_invFun := (e.pem ht).continuousOn }
@[simp] theorem wem (hU : IsOpen U)
    (x : target.carrier.carrier) :
    e.baT ht hU x = (e.toFun (t, x)).2 := rfl
@[simp] theorem ae6j (hU : IsOpen U)
    (y : source.carrier.carrier) :
    (e.baT ht hU).symm y = (e.inverse (t, y)).2 := rfl
@[simp] theorem ae6k (hU : IsOpen U) :
    (e.baT ht hU).source = U := rfl
@[simp] theorem ae6l (hU : IsOpen U) :
    (e.baT ht hU).target = ((fun x ↦ (e.toFun (t, x)).2) '' U) := rfl
theorem gCY (hU : IsOpen U) :
    Qm (𝓡 3) (𝓡 3) ∞ (e.baT ht hU) U :=
  fun _ hx ↦ (e.eSy hU ht hx).contMDiffWithinAt
theorem gCZ (hU : IsOpen U) :
    Qm (𝓡 3) (𝓡 3) ∞ (e.baT ht hU).symm
      (e.baT ht hU).target := e.pem ht
end aGJ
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
theorem fNQ (i : ι) (p : Piece U i) :
    letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    (extChartAt (𝓡 n) p).target = U i := by
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  rw [extChartAt_target, ModelWithCorners.range_eq_univ, inter_univ]
  simp only [modelWithCornersSelf_coe_symm, preimage_id]
  change ((hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph).target = U i
  rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact Subtype.range_val
theorem jBg
    {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (g : RiemannianMetric n N) {i : ι} (e : Piece U i → N)
    (he : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e) (p x : Piece U i) :
    letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    (g.atF e he).c7
      (extChartAt (𝓡 n) p).symm (x : EuclideanSpace ℝ (Fin n)) =
      g.c7 (aeT U hU e) x := by
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  rw [RiemannianMetric.dx3 (U i) (hU i)]
  have hd := cRn U hU x (he.contMDiff x)
  ext v w
  change g.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w) =
    g.inner (aeT U hU e x)
      (mfderiv (𝓡 n) (𝓡 n) (aeT U hU e) x v)
      (mfderiv (𝓡 n) (𝓡 n) (aeT U hU e) x w)
  rw [a6H, hd]
  rfl
theorem ivl
    {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    {J : Set ℝ} (hJ : IsOpen J) (aeN : ∀ k, bY n (M k) J)
    (i : ι) (e : ∀ k, Piece U i → M k)
    (he : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k))
    (g : ℝ → a7w U hU i)
    (hg : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      RiemannianMetric.ahF g J)
    (B : ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hcoeff : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      ∀ t ∈ J, ∀ (x : Piece U i) v w, (g t).inner x v w = B (t, x) v w)
    (nQ : ∀ m K, IsCompact K → K ⊆ J ×ˢ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        ((aeN k).metric p.1).c7 (aeT U hU (e k)) p.2))
      (iteratedFDeriv ℝ m B) atTop K) :
    letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∃ F : bY n (Piece U i) J, F.metric = g := by
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let aGh : ℕ → bY n (Piece U i) J := fun k =>
    (aeN k).cQ6 (U i) (hU i) (e k) (he k)
  apply bY.znA aGh g hJ hg
  intro x m K hK hKU
  rw [fNQ U hU] at hKU
  have hseq (k : ℕ) : EqOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        ((aeN k).metric p.1).c7 (aeT U hU (e k)) p.2)
      (fun p => ((aGh k).metric p.1).c7
        (extChartAt (𝓡 n) x).symm p.2) (J ×ˢ U i) := by
    intro p hp
    exact (jBg U hU ((aeN k).metric p.1)
      (e k) (he k) x ⟨p.2, hp.2⟩).symm
  have hlim : EqOn B (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      (g p.1).c7 (extChartAt (𝓡 n) x).symm p.2) (J ×ˢ U i) := by
    intro p hp
    have zF : B p = (g p.1).inner ⟨p.2, hp.2⟩ := by
      ext v w
      exact (hcoeff p.1 hp.1 ⟨p.2, hp.2⟩ v w).symm
    exact zF.trans (RiemannianMetric.dx3 (U i) (hU i)
      (g p.1) x ⟨p.2, hp.2⟩).symm
  exact ((nQ m K hK hKU).congr (Eventually.of_forall fun k =>
    (baA (hJ.prod (hU i)) (hseq k) m).mono hKU)).congr_right
      ((baA (hJ.prod (hU i)) hlim m).mono hKU)
end PoincareMT.adN
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def a7T {F : kW.{u}} {T : ℝ}
    {W : aFb F} (P : aMw F T W) :
    Set.Icc (0 : ℝ) T :=
  ⟨0, le_rfl, F.ao7 P.bhj⟩
structure bWU (S : aPQ.{u})
    {A : l5.{u}} (C : aAY A)
    (a8A : RiemannianMetric 3 A.carrier) where
  metric : RiemannianMetric 3 C.carrier.carrier
  amg : ∀ x v w,
    a8A.inner (C.inclusion x)
      (mfderiv (𝓡 3) (𝓡 3) C.inclusion x v)
      (mfderiv (𝓡 3) (𝓡 3) C.inclusion x w) = metric.inner x v w
  aRI : Subsingleton (HomotopyGroup.Pi 2 C.carrier.carrier C.basepoint)
  alpha : HomotopyGroup.Pi 2 (yW (M := C.carrier.carrier))
    (aky C.basepoint)
  nonzero : (S.core C.compact C.connected C.basepoint aRI).boE
    alpha ≠ 1
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle Topology ENNReal intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
def u0r {a b : ℝ} (P : bLt M a b)
    (t s : Set.Icc a b) (hts : t.1 < s.1) : bLt M t.1 s.1 where
  cPM := hts.le
  flow := {
    metric := P.flow.metric
    connection := P.flow.connection
    interval := Set.ordConnected_Icc
    nontrivial := ⟨t, ⟨le_rfl, hts.le⟩, s, ⟨hts.le, le_rfl⟩, ne_of_lt hts⟩
    smooth := P.flow.smooth.mono (Set.prod_mono (Set.Icc_subset_Icc t.2.1 s.2.2)
      (Set.Subset.refl _))
    equation := fun v hv x u w =>
      (P.flow.equation v ⟨t.2.1.trans hv.1, hv.2.trans s.2.2⟩ x u w).mono
        (Set.Icc_subset_Icc t.2.1 s.2.2) }
  compact := P.compact
  hausdorff := P.hausdorff
  eK6 := P.eK6
  family := P.family
  cQd := P.cQd
theorem u0s
    (ag7 : aVC.{u})
    (aPI : bR3.{u})
    {aoN : aLi.{u}}
    (ari : a1z ag7 aoN)
    {a b : ℝ} (P : bLt M a b) (C : eOA P)
    (t s : Set.Icc a b) (hts : t.1 < s.1) :
    bhh P s ≤
      Real.exp (-(∫ v in t.1..s.1, aSJ P.flow v / 2)) *
        (bhh P t - 2 * Real.pi *
          (∫ v in t.1..s.1, Real.exp
            (∫ x in t.1..v, aSJ P.flow x / 2))) :=
  u0t ag7 aPI ari
    (u0r P t s hts) C.connected C.basepoint
    C.ff4 C.oMc
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
noncomputable def u2c
    {g₀ : k5}
    {F : kW.{u}}
    {T : ℝ}
    {W : aFb F}
    (P : aMw F T W) :
    jzS (↑P.lG : Set ℝ) 0 T := by
  classical
  let E : Finset ℝ := P.lG.filter (fun x => x ∈ Set.Ioo (0 : ℝ) T)
  let L : List ℝ := E.sort
  let n : ℕ := E.card
  have hlen : L.length = n := by
    simpa [L, n] using
      (Finset.length_sort (s := E) (r := fun a b : ℝ => a ≤ b))
  have hmem (x : ℝ) : x ∈ L ↔ x ∈ E := by
    simpa [L] using
      (Finset.mem_sort (s := E) (r := fun a b : ℝ => a ≤ b) (a := x))
  refine
    { count := n
      time := fun i => L.get ⟨i.1, by simpa [hlen] using i.2⟩
      strict_mono := by
        intro i j hij
        let ii : Fin L.length := ⟨i.1, by simpa [hlen] using i.2⟩
        let jj : Fin L.length := ⟨j.1, by simpa [hlen] using j.2⟩
        have hij' : ii < jj := hij
        exact (Finset.sortedLT_sort E) hij'
      u0T := by
        intro i
        have hi : L.get ⟨i.1, by simpa [hlen] using i.2⟩ ∈ L :=
          List.get_mem            L ⟨i.1, by simpa [hlen] using i.2⟩
        have hiE : L.get ⟨i.1, by simpa [hlen] using i.2⟩ ∈ E :=
          (hmem                    _).mp hi
        exact (Finset.mem_filter.mp hiE).2
      complete := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩
          have hi : L.get ⟨i.1, by simpa [hlen] using i.2⟩ ∈ L :=
            List.get_mem            L ⟨i.1, by simpa [hlen] using i.2⟩
          have hiE := (hmem _).mp hi
          have hxi : L.get ⟨i.1, by simpa [hlen] using i.2⟩ ∈
              (↑P.lG : Set ℝ) := by
            exact (Finset.mem_filter.mp hiE).1
          have ahM : L.get ⟨i.1, by simpa [hlen] using i.2⟩ ∈
              Set.Ioo (0 : ℝ) T := (Finset.mem_filter.mp hiE).2
          exact ⟨hxi, ahM⟩
        · intro hx
          have hxE : x ∈ E := Finset.mem_filter.mpr ⟨hx.1, hx.2⟩
          have hxL : x ∈ L := (hmem _).mpr hxE
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp hxL
          refine ⟨⟨i, by simpa [hlen] using i.isLt⟩, ?_⟩
          exact hi }
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
noncomputable def jAg {U : l5.{u}}
    (C₁ C₂ : aAY U) (h : C₂ = C₁) :
    Diffeomorph (𝓡 3) (𝓡 3) C₁.carrier.carrier C₂.carrier.carrier ∞ := by
  subst C₂
  exact Diffeomorph.refl (𝓡 3) C₁.carrier.carrier ∞
theorem u2U {U : l5.{u}}
    (C₁ C₂ : aAY U) (h : C₂ = C₁) (x) :
    C₂.inclusion (jAg C₁ C₂ h x) = C₁.inclusion x := by
  subst C₂
  rfl
theorem u2V {U : l5.{u}}
    (C₁ C₂ : aAY U) (h : C₂ = C₁) :
    jAg C₁ C₂ h C₁.basepoint = C₂.basepoint := by
  subst C₂
  rfl
variable {g₀ : k5} {D : ayb.{u} g₀}
  {W : aFb D.flow} {T : ℝ}
  {P : aMw D.flow T W}
  {K : aO9 D} {C : aRf D K}
  (H : aUv D W P K C)
  (S : Set.Icc (0 : ℝ) T) (hS : S.1 ∈ D.flow.lG)
  (hpost : Nonempty (D.flow.slice S.1).carrier)
def b07 : Set.Icc (0 : ℝ) T :=
  ⟨(D.flow.event S.1 hS).kQ,
    (D.flow.event S.1 hS).ayz,
    (D.flow.event S.1 hS).ag9.le.trans S.2.2⟩
noncomputable def icQ :
    Diffeomorph (𝓡 3) (𝓡 3)
      (P.component (b07 S hS hpost)).carrier.carrier
      (H.aEw S hS hpost).parent.carrier.carrier ∞ :=
  jAg _ _ (eq_of_heq (H.jAh S hS hpost))
theorem oM7 (x) :
    (H.aEw S hS hpost).parent.inclusion
      (icQ H S hS hpost x) =
      (P.component (b07 S hS hpost)).inclusion x :=
  u2U _ _ _ x
theorem u2W :
    icQ H S hS hpost
      (P.component (b07 S hS hpost)).basepoint =
      (H.aEw S hS hpost).parent.basepoint :=
  u2V _ _ _
noncomputable def esI
    (s : Set.Icc (0 : ℝ) T)
    (hs : (D.flow.event S.1 hS).kQ < s.1)
    (hJ : Disjoint D.flow.lG (Set.Ioc (D.flow.event S.1 hS).kQ s.1)) :
    Diffeomorph (𝓡 3) (𝓡 3) (P.component s).carrier.carrier
      (H.aEw S hS hpost).parent.carrier.carrier ∞ :=
  (P.bhi (b07 S hS hpost) s hs hJ).symm.trans
    (icQ H S hS hpost)
theorem u2X
    (s : Set.Icc (0 : ℝ) T)
    (hs : (D.flow.event S.1 hS).kQ < s.1) (hsS : s.1 < S.1)
    (hJ : Disjoint D.flow.lG (Set.Ioc (D.flow.event S.1 hS).kQ s.1))
    (x : (P.component (b07 S hS hpost)).carrier.carrier) :
    (P.component s).inclusion
        (P.bhi (b07 S hS hpost) s hs hJ x) =
      (D.flow.event S.1 hS).abr ⟨s.1, hs.le, hsS⟩
        ((P.component (b07 S hS hpost)).inclusion x) := by
  rw [P.jAd]
  have lV := D.flow.cH5 S.1 hS
    (D.flow.event S.1 hS).kQ s.1 hs
    (fun t ht => P.afN ⟨(D.flow.event S.1 hS).ayz.trans ht.1,
      ht.2.trans s.2.2⟩) hJ
    (D.flow.event S.1 hS).kQ s.1 ⟨le_rfl, hs.le⟩ ⟨hs.le, le_rfl⟩
    ⟨le_rfl, (D.flow.event S.1 hS).ag9⟩ ⟨hs.le, hsS⟩
    ((P.component (b07 S hS hpost)).inclusion x)
  rw [(D.flow.event S.1 hS).clU] at lV
  exact lV
theorem u2Y
    (s : Set.Icc (0 : ℝ) T)
    (hs : (D.flow.event S.1 hS).kQ < s.1) (hsS : s.1 < S.1)
    (hJ : Disjoint D.flow.lG (Set.Ioc (D.flow.event S.1 hS).kQ s.1))
    (x : (P.component s).carrier.carrier) :
    (D.flow.event S.1 hS).abr ⟨s.1, hs.le, hsS⟩
      ((H.aEw S hS hpost).parent.inclusion
        (esI H S hS hpost s hs hJ x)) =
      (P.component s).inclusion x := by
  change (D.flow.event S.1 hS).abr _
    ((H.aEw S hS hpost).parent.inclusion
      (icQ H S hS hpost
        ((P.bhi (b07 S hS hpost) s hs hJ).symm x))) = _
  rw [oM7]
  rw [← u2X S hS hpost s hs hsS hJ]
  rw [Diffeomorph.apply_symm_apply]
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
noncomputable def fNh
    (S : aPQ.{u})
    {A : l5.{u}}
    (C : aAY A)
    (a8A : RiemannianMetric 3 A.carrier)
    (metric : RiemannianMetric 3 C.carrier.carrier)
    (connection : aO metric)
    (amg : ∀ x v w,
      a8A.inner (C.inclusion x)
        (mfderiv (𝓡 3) (𝓡 3) C.inclusion x v)
        (mfderiv (𝓡 3) (𝓡 3) C.inclusion x w) = metric.inner x v w)
    (aRI : Subsingleton
      (HomotopyGroup.Pi 2 C.carrier.carrier C.basepoint))
    (alpha : HomotopyGroup.Pi 2
      (yW (M := C.carrier.carrier))
      (aky C.basepoint))
    (hα : (S.core C.compact C.connected C.basepoint aRI).boE
      alpha ≠ 1) :
    b05 S.quotient C := by
  let core := S.core C.compact C.connected C.basepoint aRI
  let hrep := core.gw5 alpha
  let Gamma := Classical.choose hrep
  have ahj := Classical.choose_spec hrep
  refine
    { a8A := a8A
      metric := metric
      connection := connection
      amg := amg
      family := boF Gamma
      cQd := fun c => Gamma.eOE c
      alpha := alpha
      represents := ⟨Gamma, ahj.1, ahj.2, by rfl⟩
      aRI := aRI
      cH2 := core.boE
      jzU := hα }
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Set MeasureTheory
universe u
namespace PoincareMT
namespace alT
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point} {E : acB G T x}
  (H : alT G T τ x E)
def ida (U : Set (G.slices (T - τ)).Point) : Set (G.Horizontal x) :=
  H.carrier ∩ H.ahe ⁻¹' U
theorem u42 {U : Set (G.slices (T - τ)).Point} (hU : IsOpen U) :
    IsOpen (H.ida U) :=
  H.dQ8.isOpen_inter_preimage H.rO hU
theorem u43 (U : Set (G.slices (T - τ)).Point) :
    H.ida U ⊆ H.carrier := inter_subset_left
theorem u44 (U : Set (G.slices (T - τ)).Point) :
    H.ahe '' H.ida U =
      U ∩ (H.ahe '' H.carrier) := by
  ext q
  constructor
  · rintro ⟨Z, ⟨hZ, hU⟩, rfl⟩
    exact ⟨hU, Z, hZ, rfl⟩
  · rintro ⟨hU, Z, hZ, rfl⟩
    exact ⟨Z, ⟨hZ, hU⟩, rfl⟩
end alT
namespace asF
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T3Space M] [Qx M] [SecondCountableTopology M]
  [Qh M] [Qo M]
  {I : mO} (F : bY n M I.domain)
  (P : asF F.metric I)
  (h : a0G P.aIM)
  {T iE : ℝ} {hT : T ∈ I.domain}
  (out : eOR (P.toacL h) M I
    P.product.amx P.product.aGg F T iE
    (P.idb F h T iE hT))
include out
theorem u45
    {τ : ℝ} {x : (P.toacL h).Point}
    {E : acB (P.toacL h) T x}
    (H : alT (P.toacL h) T τ x E)
    (aaJ : τ ≤ iE) (Z : (P.toacL h).Horizontal x) (hZ : Z ∈ H.carrier) :
    E.bmG Z (Real.sqrt τ) =
      aat F T (P.aaF x) (P.aaF (H.ahe Z).val) τ := by
  have agR : 0 < Real.sqrt τ := Real.sqrt_pos.2 H.ai5
  have aek : (Real.sqrt τ) ^ 2 = τ := Real.sq_sqrt H.ai5.le
  obtain ⟨U, _, hZU, _, ajQ⟩ := H.lkJ Z hZ
  have lkK := ajQ Z hZU
  rw [← aek] at lkK
  simp_rw [caV, Real.sqrt_sq (Real.sqrt_nonneg τ)] at lkK
  obtain ⟨_, p, d7R, hpmin, _⟩ := lkK
  let q := E.path Z (Real.sqrt τ) (H.awG Z hZ) agR
  have hpq : EqOn p.curve q.curve (Icc 0 ((Real.sqrt τ) ^ 2)) := by
    intro s hs
    exact (d7R hs).trans (E.cH8 Z (Real.sqrt τ)
      (H.awG Z hZ) agR s hs).symm
  have aKC : ajV q := by
    have hbound : (Real.sqrt τ) ^ 2 ≤ iE := by rwa [aek]
    have hx : x ∈ range P.product.amx.tol9 := by
      rw [P.fgl]
      trivial
    let hpc := fun s (_hs : s ∈ Icc 0 ((Real.sqrt τ) ^ 2)) => P.lkL h p s
    let hqc := fun s (_hs : s ∈ Icc 0 ((Real.sqrt τ) ^ 2)) => P.lkL h q s
    have u46 := (out.gxm 0 ((Real.sqrt τ) ^ 2) x _
      hbound hx p hpc).mp hpmin
    apply (out.gxm 0 ((Real.sqrt τ) ^ 2) x _ hbound hx q hqc).mpr
    apply u46.congr
    intro s hs
    change P.aaF (p.curve s) = P.aaF (q.curve s)
    exact congrArg P.aaF (hpq hs)
  have ahv := E.fNx Z (Real.sqrt τ) (H.awG Z hZ)
    agR aKC
  rw [aek, ← H.cgc Z hZ] at ahv
  rw [ahv, out.gxn τ x (H.av4 Z)
    H.ai5 aaJ E.a0H (H.bhl Z hZ)
      (by rw [P.fgl]; trivial)
      (by rw [P.fgl]; trivial)]
  change aat F T (P.aaF x) (P.aaF (H.av4 Z)) τ = _
  rw [H.bPn Z hZ]
theorem u47
    {τ : ℝ} {x : (P.toacL h).Point}
    {E : acB (P.toacL h) T x}
    (H : alT (P.toacL h) T τ x E) (aaJ : τ < iE)
    (U : Set ((P.toacL h).slices (T - τ)).Point) :
    m7 ((P.toacL h).slices (T - τ)).abN
        (H.ahe '' H.ida U) =
      m7 ((P.toacL h).slices (T - τ)).abN U := by
  have hx : x ∈ range P.product.amx.tol9 := by
    rw [P.fgl]
    trivial
  have aag := out.idc τ x E H aaJ hx
  have d7D :
      m7 ((P.toacL h).slices (T - τ)).abN
        (H.ahe '' H.carrier)ᶜ = 0 := by
    simpa only [P.fgl, mem_univ, ofPred_true, compl_eq_univ_sdiff] using aag
  rw [H.u44 U]
  exact measure_inter_conull d7D
noncomputable def u48
    {τ auO l₀ V r : ℝ} {K : mO}
    {C : Type u} [Qb C]
    [Qe (Qa ℝ (Fin n)) C] [Qf (𝓡 n) ∞ C]
    [T2Space C] [SecondCountableTopology C]
    (x : ((P.toacL h).slices T).Point)
    (E : acB (P.toacL h) T x.val)
    (B : byh (P.toacL h) T x r K C)
    (H : alT (P.toacL h) T τ x.val E)
    (aaJ : τ < iE) (u49 : τ ≤ auO) (hrτ : r ^ 2 ≤ τ)
    (htime : T - τ ∈ I.domain)
    (hcompact : Qk (closure (((P.toacL h).slices T).abN.ball x r)))
    (U : Set ((P.toacL h).slices (T - τ)).Point) (hU : IsOpen U)
    (hvol : ENNReal.ofReal V ≤
      m7 ((P.toacL h).slices (T - τ)).abN U)
    (uj : ∀ q ∈ U,
      aat F T (P.aaF x.val) (P.aaF q.val) τ ≤ l₀) :
    dBu (P.toacL h) T x E auO l₀ V r K C B where
  caU := τ
  fgg := H.ai5
  fgi := u49
  fNv := hrτ
  bhj := htime
  dBv := hcompact
  stable := H
  W := H.ida U
  W_open := H.u42 hU
  fgj := H.u43 U
  fNw := by
    intro Z hZ
    rw [P.u45 F h out H aaJ.le Z hZ.1]
    exact uj (H.ahe Z) hZ.2
  fgk := by
    rw [P.u47 F h out H aaJ U]
    exact hvol
end asF
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Set MeasureTheory
universe u
namespace PoincareMT
namespace alT
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} (G : wN n X time I)
  {T τ : ℝ} {x : G.Point}
noncomputable def oXm
    (E : acB G T x) (hτ : 0 < τ)
    (q : (G.slices (T - τ)).Point)
    (hnone : ¬∃ Z : G.Horizontal x, (Z, Real.sqrt τ) ∈ E.domain) :
    alT G T τ x E where
  ai5 := hτ
  carrier := ∅
  rO := isOpen_empty
  awG := fun _ h => h.elim
  av4 := fun _ => q.val
  cgc := fun _ h => h.elim
  bhl := fun _ h => h.elim
  ahe := fun _ => q
  bPn := fun _ h => h.elim
  eQt := fun _ h => h.elim
  ltv := fun _ h => h.elim
  ltw := fun _ h => h.elim
  oXn := continuousOn_empty _
  dQ8 := continuousOn_empty _
  jEz := by
    unfold jEA
    intro Z hZ
    exact hZ.elim
  ihT := fun _ h => h.elim
  ltx := fun _ h _ => h.elim
  c0L := fun _ h => h.elim
  oXo := fun _ h => h.elim
  bAB := by
    intro Z
    constructor
    · exact fun h => h.elim
    · rintro ⟨hZ, _⟩
      exact (hnone ⟨Z, hZ⟩).elim
  lkJ := fun _ h => h.elim
end alT
namespace asF
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T3Space M] [Qx M] [SecondCountableTopology M]
  [Qh M] [Qo M]
  {I : mO} (F : bY n M I.domain)
  (P : asF F.metric I)
  (h : a0G P.aIM)
theorem vwc
    (O : b1b.{u} n)
    (gzu : fh0 (P.toacL h) O)
    {T iE τ : ℝ} (hT : T ∈ I.domain) (hmax : 0 < iE)
    (hI : Icc (T - iE) T ⊆ I.domain)
    (kq : azg F (Icc (T - iE) T))
    {x : (P.toacL h).Point}
    (E : acB (P.toacL h) T x)
    (hτ : 0 < τ) (aaJ : τ < iE) :
    ∃ Z : (P.toacL h).Horizontal x, (Z, Real.sqrt τ) ∈ E.domain := by
  classical
  by_contra hnone
  have htime : T - τ ∈ I.domain := hI ⟨by linarith, by linarith⟩
  let q : (P.product.slices (T - τ)).Point :=
    P.product.ag2 ⟨T - τ, htime⟩ (P.aaF x)
  let H := alT.oXm (P.toacL h) E hτ q hnone
  obtain ⟨out, _⟩ := gzu M I P.product.amx P.product.aGg
    F T iE hT hmax hI kq (P.idb F h T iE hT)
  have hx : x ∈ range P.product.amx.tol9 := by
    rw [P.fgl]
    trivial
  have aag := out.idc τ x E H aaJ hx
  have d7D : m7 (P.product.slices (T - τ)).abN univ = 0 := by
    simpa only [H, alT.oXm, image_empty,
      P.fgl, mem_univ, ofPred_true, sdiff_empty, toacL] using aag
  have mo := (P.product.slices (T - τ)).abN.d4J
    q (show (0 : ℝ) < 1 by norm_num)
  rw [← auP] at mo
  exact (ne_of_gt mo) (measure_mono_null (subset_univ _) d7D)
theorem vwd
    (O : b1b.{u} n)
    (gzu : fh0 (P.toacL h) O)
    (jEB : gzv (P.toacL h))
    {T iE τ : ℝ} (hT : T ∈ I.domain) (hmax : 0 < iE)
    (hI : Icc (T - iE) T ⊆ I.domain)
    (kq : azg F (Icc (T - iE) T))
    {x : (P.toacL h).Point}
    (E : acB (P.toacL h) T x)
    (hτ : 0 < τ) (aaJ : τ < iE) :
    Nonempty (alT (P.toacL h) T τ x E) :=
  jEB.stable T τ x E.a0H hτ E
    (P.vwc F h O gzu hT hmax hI kq E hτ aaJ)
end asF
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
noncomputable def o1d
    (S : ald n X time I) (D : a83)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    {C : Type v} [Qb C]
    [Qe (Qa ℝ (Fin n)) C] [Qf (𝓡 n) ∞ C]
    (K : mO) (E : auf S (D.interval K) C) :
    auf (M13.aLp S Q hQ a)
      (D.interval (alD Q hQ a K)) C := by
  let P := M13.bI2 D Q hQ a
  let F := P.diffeomorph K
  let d := F.symm.prodCongr (Diffeomorph.refl (𝓡 n) C ∞)
  have hd : Ql (gI n) (gI n) ∞ d := d.contMDiff
  refine {
    adn := cRX Q hQ a K I E.adn
    tol9 := fun p => E.tol9 (d p)
    embedding := E.embedding.comp d.toHomeomorph.isEmbedding
    asE := ?_
    bAu := fun x => (E.bAu x).comp F.symm.contMDiff
    bqJ := ?_
    smooth := E.smooth.comp hd
    b09 := ?_ }
  · intro p
    change afw Q a (S.rW (E.tol9 (d p))) = p.1.val
    rw [E.asE]
    change afw Q a (((P.diffeomorph K).symm p.1 : _).val) = p.1.val
    rw [P.inverse_eq]
    exact cgv Q hQ a p.1.val
  · intro t x
    change mfderiv (𝓡∂ 1) (gI n)
      ((fun s : (D.interval K).Point => E.tol9 (s, x)) ∘ F.symm) t
      ((D.interval (alD Q hQ a K)).apD t) = _
    rw [mfderiv_comp t ((E.bAu x).mdifferentiable (by simp) _)
      (F.symm.mdifferentiable (by simp) _)]
    change mfderiv (𝓡∂ 1) (gI n)
      (fun s : (D.interval K).Point => E.tol9 (s, x)) (F.symm t)
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) F.symm t
        ((D.interval (alD Q hQ a K)).apD t)) = _
    rw [P.ijG, map_smul, E.bqJ]
    rfl
  · intro p v w hvw
    apply (d.mfderivToContinuousLinearEquiv (by simp) p).injective
    apply E.b09 (d p)
    change mfderiv (gI n) (gI n) (E.tol9 ∘ d) p v =
      mfderiv (gI n) (gI n) (E.tol9 ∘ d) p w at hvw
    rw [mfderiv_comp p (E.smooth.mdifferentiable (by simp) _)
      (hd.mdifferentiable (by simp) _)] at hvw
    exact hvw
noncomputable def vHV
    (S : ald n X time I) (D : a83)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    {C : Type v} [Qb C]
    [Qe (Qa ℝ (Fin n)) C] [Qf (𝓡 n) ∞ C]
    (K : mO) (E : auf S (D.interval K) C)
    (g : aPa E) :
    aPa (o1d S D Q hQ a K E) := by
  let P := M13.bI2 D Q hQ a
  refine {
    metric := fun s => M13.ado (g.metric (am6 Q a s)) Q hQ
    smooth := M13.lxa K g.metric g.smooth Q hQ a
    abS := fun t x =>
      (g.abS ((P.diffeomorph K).symm t) x).trans
        (M13.aB1 S Q hQ a
          (E.tol9 ((P.diffeomorph K).symm t, x)))
    abS_eq := ?_
    ahN := ?_ }
  · intro t x v
    exact g.abS_eq ((P.diffeomorph K).symm t) x v
  · intro t x v w
    change (M13.ado (g.metric (am6 Q a (t : ℝ))) Q hQ).inner
        x v w =
      (M13.aLp S Q hQ a).q8.inner
        (E.tol9 ((P.diffeomorph K).symm t, x))
        (M13.aB1 S Q hQ a
          (E.tol9 ((P.diffeomorph K).symm t, x))
          (g.abS ((P.diffeomorph K).symm t) x v))
        (M13.aB1 S Q hQ a
          (E.tol9 ((P.diffeomorph K).symm t, x))
          (g.abS ((P.diffeomorph K).symm t) x w))
    rw [M13.bHZ, M13.dCC]
    exact congrArg (Q * ·) (g.ahN ((P.diffeomorph K).symm t) x v w)
noncomputable def o1e
    (S : ald n X time I) (D : a83)
    (B : b08 S D) (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    b08 (M13.aLp S Q hQ a) D := by
  let P := M13.bI2 D Q hQ a
  refine {
    index := B.index
    interval := fun b => alD Q hQ a (B.interval b)
    wA := B.wA
    cylinder := fun b => o1d S D Q hQ a (B.interval b) (B.cylinder b)
    metric := fun b =>
      vHV S D Q hQ a (B.interval b) (B.cylinder b) (B.metric b)
    aHq := ?_
    covers := ?_ }
  · intro b p
    change IsLocalDiffeomorphAt (gI n) (gI n) ∞
      ((B.cylinder b).tol9 ∘
        ((P.diffeomorph (B.interval b)).symm.prodCongr
          (Diffeomorph.refl (𝓡 n) (B.wA b) ∞))) p
    exact IsLocalDiffeomorphAt.comp
      (hf := ((P.diffeomorph (B.interval b)).symm.prodCongr
        (Diffeomorph.refl (𝓡 n) (B.wA b) ∞)).isLocalDiffeomorph p)
      (hg := B.aHq b _)
  · intro p
    obtain ⟨b, q, hq⟩ := B.covers p
    refine ⟨b, (P.diffeomorph (B.interval b) q.1, q.2), ?_⟩
    change (B.cylinder b).tol9
      (((P.diffeomorph (B.interval b)).symm
        (P.diffeomorph (B.interval b) q.1)), q.2) = p
    rw [Diffeomorph.symm_apply_apply]
    exact hq
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContMDiff ContDiff Bundle Topology intervalIntegral BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO}
structure bmH
    (G : wN n X time I) : Prop where
  fNE : d8V G
  exponential : gzv G
  vwe : oXp G
  k21 : oXq G
  vwf : oXr G
  vwg : oXs G
  vwh : oXt G
  cAZ : ltA G
  vwi : oXu G
  vwj : jEC G
  oOO : ∀ (T τ : ℝ) (x : G.Point),
    ∀ (E : acB G T x) (H : alT G T τ x E),
      Nonempty (bFL G T τ x E H)
  llh : Nonempty (esO G)
  vwk : oXv G
  d7W : ∀ O : b1b.{u} n, fh0 G O
structure cAx (n : ℕ) : Prop where
  conclusion : ∀ (X : Type u) [Qb X] (time : X → ℝ)
    (I : mO) (G : wN n X time I),
    Nonempty (bmH G)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.k6
variable {E H M : Type*} [Qg E] [Qq ℝ E]
  [Qb H] (IM : ModelWithCorners ℝ E H)
  [Qb M] [Qe H M]
  {I : mO} (D : ayA I)
theorem vBV {f : M → D.Point} {S : Set M} {x : M}
    (hf : Qy IM (𝓘(ℝ, ℝ)) ∞ (fun y => (f y : ℝ)) S x) :
    Qy IM (𝓡∂ 1) ∞ f S x := by
  have hc : ContinuousWithinAt f S x :=
    Topology.IsEmbedding.subtypeVal.isInducing.continuousWithinAt_iff.mpr hf.continuousWithinAt
  rw [contMDiffWithinAt_iff_target]
  refine ⟨hc, ?_⟩
  let e := extChartAt (𝓡∂ 1) (f x)
  have hU : f ⁻¹' e.source ∈ 𝓝[S] x :=
    hc.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (f x))
  have lC := (M13.lvs D (f x)).contMDiffOn
    (f x : ℝ) ⟨f x, mem_extChartAt_source (f x), rfl⟩
  have hcomp := lC.comp x (hf.mono inter_subset_left)
    (show MapsTo (fun y => (f y : ℝ)) (S ∩ f ⁻¹' e.source)
      ((Subtype.val : D.Point → ℝ) '' e.source) from fun y hy => ⟨f y, hy.2, rfl⟩)
  have hpoint := hcomp.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hU)
  simpa only [Function.comp_def, M13.fQo] using hpoint
theorem eQR {f : M → D.Point} {S : Set M}
    (hf : Qm IM (𝓘(ℝ, ℝ)) ∞ (fun y => (f y : ℝ)) S) :
    Qm IM (𝓡∂ 1) ∞ f S :=
  fun x hx => vBV IM D (hf x hx)
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
lemma wzP
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (k : ℝ) (x : M)
    (U : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    let R := fun a c d e => D.jW x (b a) (b c) (b d) (b e)
    let Ric := fun a c => D.e4 x (b a) (b c)
    let P := fun a c d => akR D x (b a) (b c) (b d)
    let V := fun e a c =>
      ((Ric e a + k * (if e = a then 1 else 0)) * W c -
        W a * (Ric e c + k * (if e = c then 1 else 0))) / 2
    2 * (∑ a, ∑ c, ∑ d,
      F.aIL (fun s y z => akR (F.connection s) y
        (z 0) (z 1) (z 2)) t x ![b a, b c, b d] * U a c * W d) +
      4 * k * (∑ a, ∑ c, ∑ d, P a c d * U a c * W d) -
      4 * (∑ e, ∑ a, ∑ c, ∑ d, ∑ f,
        D.j7 D.wX x ![b e, b a, b c, b d, b f] *
          V e a c * U d f) =
      4 * (∑ a, ∑ c, ∑ d, ∑ e, ∑ f,
        (R a e c f * P e f d + R a e d f * P e c f + R c e d f * P a e f) *
          U a c * W d) := by
  have hc := wAj (F.connection t)
    (hC.acO n M (F.metric t) (F.connection t)) k x U W
  dsimp only at hc ⊢
  rw [pmz hC F ht]
  simp only [fkT, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc, ← Finset.mul_sum] at hc ⊢
  linarith only [hc]
lemma wzO
    (hC : ai0.{u}) (F : bY n M J)
    (T₀ : ℝ) {t : ℝ} (ht : t ∈ interior J) (hτ : t - T₀ ≠ 0) (x : M)
    (W : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    let R := fun a c d e => D.jW x (b a) (b c) (b d) (b e)
    let Ric := fun a c => D.e4 x (b a) (b c)
    let P := fun a c d => akR D x (b a) (b c) (b d)
    let Q := fun a c => aLs D (t - T₀) x (b a) (b c)
    let dP := fun e a c d => D.j7
      (fun y z => akR D y (z 0) (z 1) (z 2)) x ![b e, b a, b c, b d]
    let k := (2 * (t - T₀))⁻¹
    let V := fun e a c =>
      ((Ric e a + k * (if e = a then 1 else 0)) * W c -
        W a * (Ric e c + k * (if e = c then 1 else 0))) / 2
    (∑ a, ∑ c, F.aIL (fun s y z =>
      aLs (F.connection s) (s - T₀) y (z 0) (z 1)) t x ![b a, b c] * W a * W c) +
      4 * k * (∑ a, ∑ c, Q a c * W a * W c) -
      4 * (∑ e, ∑ a, ∑ c, ∑ d, dP e a c d * V e a c * W d) -
      2 * (∑ e, ∑ a, ∑ c, ∑ d, ∑ f, R a c d f * V e a c * V e d f) =
      2 * (∑ a, ∑ c, ∑ b, ∑ d, R a c b d * Q c d * W a * W b) -
      2 * (∑ a, ∑ c, ∑ d, ∑ b, P a c d * P b d c * W a * W b) +
      (∑ a, ∑ b, ∑ c, ∑ d, P c d a * P c d b * W a * W b) := by
  let I := Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  let R := fun a c d e => D.jW x (b a) (b c) (b d) (b e)
  let Ric := fun a c => D.e4 x (b a) (b c)
  let P := fun a c d => akR D x (b a) (b c) (b d)
  let Q := fun a c => aLs D (t - T₀) x (b a) (b c)
  let dP := fun e a c d => D.j7
    (fun y z => akR D y (z 0) (z 1) (z 2)) x ![b e, b a, b c, b d]
  have hc := wAh D
    (hC.acO n M (F.metric t) D) (t - T₀) x W
  have alz := congrArg (fun A : I → I → ℝ => ∑ a, ∑ c, A a c * W a * W c)
    (funext fun a => funext fun c =>
      wAy hC F T₀ ht hτ x (b a) (b c))
  have hderiv :
      (∑ a, ∑ b, ∑ c, ∑ d, Ric c d * (dP c d a b + dP c d b a) * W a * W b) =
      ∑ e, ∑ a, ∑ c, ∑ d, Ric e a * (dP e a c d + dP e a d c) * W c * W d := by
    let σ : (I × I × I × I) ≃ (I × I × I × I) :=
      { toFun := fun (a, b, c, d) => (c, d, a, b)
        invFun := fun (a, b, c, d) => (c, d, a, b)
        left_inv := by rintro ⟨a, b, c, d⟩; rfl
        right_inv := by rintro ⟨a, b, c, d⟩; rfl }
    have he := Fintype.sum_equiv σ
      (fun (a, b, c, d) => Ric c d * (dP c d a b + dP c d b a) * W a * W b)
      (fun (e, a, c, d) => Ric e a * (dP e a c d + dP e a d c) * W c * W d)
      (by rintro ⟨a, b, c, d⟩; rfl)
    simpa only [Fintype.sum_prod_type] using he
  have bav :
      (∑ a, ∑ b, ∑ e, ∑ c, ∑ d, Ric e c * Ric e d * R a d b c * W a * W b) =
      ∑ e, ∑ a, ∑ c, ∑ d, ∑ f, R a c d f * Ric e a * W c * Ric e d * W f := by
    let σ : (I × I × I × I × I) ≃ (I × I × I × I × I) :=
      { toFun := fun (a, b, e, c, d) => (e, d, a, c, b)
        invFun := fun (e, a, c, d, f) => (c, f, e, d, a)
        left_inv := by rintro ⟨a, b, e, c, d⟩; rfl
        right_inv := by rintro ⟨e, a, c, d, f⟩; rfl }
    have hswap (a c d f) : R a c d f = R c a f d := by
      have hs := (hC.acO n M (F.metric t) D).2.2.2.1
      dsimp only [R]
      rw [(hs x _ _ _ _).2.1, (hs x _ _ _ _).1,
        (hs x _ _ _ _).2.1, (hs x _ _ _ _).1, neg_neg]
    have he := Fintype.sum_equiv σ
      (fun (a, b, e, c, d) => Ric e c * Ric e d * R a d b c * W a * W b)
      (fun (e, a, c, d, f) => R a c d f * Ric e a * W c * Ric e d * W f)
      (by rintro ⟨a, b, e, c, d⟩; dsimp [σ]; rw [hswap a d b c]; ring)
    simpa only [Fintype.sum_prod_type] using he
  have aj7 :
      (∑ a, ∑ b, ∑ c, ∑ d, R a c b d * Q c d * W a * W b) =
      ∑ a, ∑ c, ∑ b, ∑ d, R a c b d * Q c d * W a * W b := by
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have abH :
      (∑ a, ∑ b, ∑ c, ∑ d, P a c d * P b d c * W a * W b) =
      ∑ a, ∑ c, ∑ d, ∑ b, P a c d * P b d c * W a * W b := by
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    exact Finset.sum_comm
  have htime : (2 * (t - T₀) ^ 2)⁻¹ = 2 * ((2 * (t - T₀))⁻¹) ^ 2 := by
    field_simp
  have wAP (r w v : ℝ) : r / (2 * (t - T₀) ^ 2) * w * v =
      2 * ((2 * (t - T₀))⁻¹) ^ 2 * (r * w * v) := by
    rw [div_eq_mul_inv, htime]
    ring
  dsimp only [D, b, R, Ric, P, Q, dP] at hderiv bav aj7 abH hc alz
  dsimp only at hc alz ⊢
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    wAP, ← Finset.mul_sum] at alz
  simp only [div_eq_mul_inv, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
      at hc alz hderiv bav aj7 abH ⊢
  linarith only [hc, alz, hderiv, bav, aj7, abH]
end Poincare.bY.ad8
end
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
set_option synthInstance.maxHeartbeats 800000
private def vOT {n : ℕ}
    (gamma : Fin n → Fin n → Fin n → ℝ) (d : Fin n) :
    (Fin n → Fin n → Fin n → Fin n → ℝ) →ₗ[ℝ]
      Fin n → Fin n → Fin n → Fin n → ℝ where
  toFun T l j k m := ∑ p : Fin n, (
    gamma d p l * T p j k m - gamma d j p * T l p k m -
      gamma d k p * T l j p m - gamma d m p * T l j k p)
  map_add' T U := by
    ext l j k m
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  map_smul' r T := by
    ext l j k m
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    ring
private def o3G {n : ℕ}
    (gamma : Fin n → Fin n → Fin n → ℝ) :
    (Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) →ₗ[ℝ]
      Fin n → Fin n → Fin n → Fin n → ℝ where
  toFun T l j k m := ∑ i : Fin n, (
    vOT gamma i (T i) l j k m +
      ∑ p : Fin n, gamma i p i * T p l j k m)
  map_add' T U := by
    ext l j k m
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r T := by
    ext l j k m
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul,
      mul_add, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    ring
private def o3H {n dS : ℕ}
    (theta : Fin dS → Fin n → Fin n → Fin n → Fin n → ℝ) :
    (Fin n → Fin n → Fin n → Fin n → ℝ) →ₗ[ℝ] Fin dS → ℝ where
  toFun T alpha := ∑ l, ∑ j, ∑ k, ∑ m, theta alpha l j k m * T l j k m
  map_add' T U := by
    ext alpha
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r T := by
    ext alpha
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro m hm
    ring
set_option maxHeartbeats 2000000 in
theorem vNQ
    {n dH dA dS : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    let V := EuclideanSpace ℝ (Fin n)
    letI : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
    letI : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
    letI : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := inferInstance
    letI : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
    let FH := V →L[ℝ] V →L[ℝ] ℝ
    let FA := V →L[ℝ] V →L[ℝ] V
    let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
    let BH := fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ
    let BA := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x
    let BS := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x
    ∀ (qH : FH ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
      (qA : FA ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
      (qS : FS ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
      (s : Finset M) (Q : M → Set V),
      (∀ a ∈ s, IsCompact (Q a) ∧ Q a ⊆ (chartAt V a).target) →
      ∀ (J J' : Set ℝ) (F : bY n M J) (F' : bY n M J')
        (R R' : (t : ℝ) → (x : M) → BS x),
        (∀ t x u v w, R t x u v w = (F.connection t).curvature x u v w) →
        (∀ t x u v w, R' t x u v w = (F'.connection t).curvature x u v w) →
        ∀ (K : Set ℝ), IsCompact K → K ⊆ J ∩ J' →
          let c := chartAt V
          let eT := trivializationAt V (TangentSpace (𝓡 n))
          let eH := trivializationAt FH BH
          let eA := trivializationAt FA BA
          let eS := trivializationAt FS BS
          let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
          let frame := fun a i x => (eT a).symmL ℝ x (e i)
          let G := fun (g : ℝ → RiemannianMetric n M) a (p : ℝ × V) =>
            ((eH a) (TotalSpace.mk' FH ((c a).symm p.2)
              ((g p.1).inner ((c a).symm p.2)))).2
          let ai := fun g a p i d => ((G g a p).inverse (EuclideanSpace.proj d)) i
          let gamma := fun g (D : (t : ℝ) → aO (g t)) a (p : ℝ × V) i j l =>
            ((eT a).continuousLinearMapAt ℝ ((c a).symm p.2)
              ((D p.1).connection (frame a j) ((c a).symm p.2)
                (frame a i ((c a).symm p.2)))) l
          let aZz := fun a (p : ℝ × V) => ((eH a) (TotalSpace.mk' FH ((c a).symm p.2)
            ((F.metric p.1).inner ((c a).symm p.2) -
              (F'.metric p.1).inner ((c a).symm p.2)))).2
          let bI4 := fun a (p : ℝ × V) => ((eA a) (TotalSpace.mk' FA ((c a).symm p.2)
            (CovariantDerivative.difference (F.connection p.1).connection
              (F'.connection p.1).connection ((c a).symm p.2)))).2
          let bAI := fun a (p : ℝ × V) => ((eS a) (TotalSpace.mk' FS ((c a).symm p.2)
            (R p.1 ((c a).symm p.2) - R' p.1 ((c a).symm p.2)))).2
          let aPU := fun a (p : ℝ × V) => ((eS a) (TotalSpace.mk' FS ((c a).symm p.2)
            (R' p.1 ((c a).symm p.2)))).2
          let raw := fun (T : FS) l j k m => (EuclideanSpace.proj l) (T (e j) (e k) (e m))
          let ag := fun (A : FA) i j l => (EuclideanSpace.proj l) (A (e j) (e i))
          let act := fun (g : Fin n → Fin n → Fin n → ℝ)
            (T : Fin n → Fin n → Fin n → Fin n → ℝ) d l j k m =>
              ∑ p : Fin n, (g d p l * T p j k m - g d j p * T l p k m -
                g d k p * T l j p m - g d m p * T l j k p)
          let div := fun (g : Fin n → Fin n → Fin n → ℝ)
            (T : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) l j k m =>
              ∑ i : Fin n, (act g (T i) i l j k m + ∑ p, g i p i * T p l j k m)
          let kp := fun a (p : ℝ × V) d l j k m =>
            fderiv ℝ (fun z => raw (aPU a (p.1, z)) l j k m) p.2 (e d) +
              act (gamma F'.metric F'.connection a p) (raw (aPU a p)) d l j k m
          let vp := fun a p i l j k m => ∑ d, ai F'.metric a p i d * kp a p d l j k m
          let w := fun a p i l j k m => ∑ d : Fin n,
            (ai F.metric a p i d * act (gamma F.metric F.connection a p)
                (raw (bAI a p)) d l j k m +
              -((G F.metric a p).inverse
                (aZz a p ((G F'.metric a p).inverse (EuclideanSpace.proj d)))) i *
                  kp a p d l j k m +
              ai F.metric a p i d * act (ag (bI4 a p)) (raw (aPU a p)) d l j k m)
          let fH := fun a i p => qH (aZz a p) i
          let fA := fun a i p => qA (bI4 a p) i
          let fS := fun a i p => qS (bAI a p) i
          let principal := fun a (p : ℝ × V) i l j k m =>
            ∑ d, ai F.metric a p i d * ∑ β : Fin dS,
              raw (qS.symm (EuclideanSpace.single β 1)) l j k m *
                fderiv ℝ (fun z => fS a β (p.1, z)) p.2 (e d)
          let B := fun l j k m : Fin n => (EuclideanSpace.proj j).smulRight
            ((EuclideanSpace.proj k).smulRight ((EuclideanSpace.proj m).smulRight (e l)))
          let contract := fun (T : Fin n → Fin n → Fin n → Fin n → ℝ) α =>
            ∑ l, ∑ j, ∑ k, ∑ m, qS (B l j k m) α * T l j k m
          let U := fun a p α i => contract (w a p i) α
          let W := fun a p α => contract
            (div (gamma F.metric F.connection a p) (principal a p + w a p) +
              div (ag (bI4 a p)) (vp a p)) α
          let density := fun a p => (∑ i : Fin dH, (fH a i p) ^ 2) +
            (∑ i : Fin dA, (fA a i p) ^ 2) + (∑ i : Fin dS, (fS a i p) ^ 2)
          let gradient := fun a (p : ℝ × V) => ∑ β : Fin dS, ∑ d : Fin n,
            (fderiv ℝ (fun z => fS a β (p.1, z)) p.2 (e d)) ^ 2
          ∃ CU CR : ℝ, 0 ≤ CU ∧ 0 ≤ CR ∧ ∀ a ∈ s, ∀ t ∈ K, ∀ z ∈ Q a,
            (∑ α : Fin dS, ∑ i : Fin n, (U a (t, z) α i) ^ 2) ≤ CU * density a (t, z) ∧
            ∀ ε : ℝ, 0 < ε → (∑ α : Fin dS, 2 * fS a α (t, z) * W a (t, z) α) ≤
              ε * gradient a (t, z) + (CR / ε + CR) * density a (t, z) := by
  classical
  intro V FH FA FS BH BA BS qH qA qS s Q hQ J J' F F' R R' hR hR' K hK hKJ
  let : NormedAddCommGroup V := by dsimp only [V]; infer_instance
  let : NormedSpace ℝ V := by dsimp only [V]; infer_instance
  let : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
  let : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let : NormedAddCommGroup FH := by dsimp only [FH]; infer_instance
  let : NormedSpace ℝ FH := by dsimp only [FH]; infer_instance
  let : NormedAddCommGroup FA := by dsimp only [FA]; infer_instance
  let : NormedSpace ℝ FA := by dsimp only [FA]; infer_instance
  let : NormedAddCommGroup FS := by dsimp only [FS]; infer_instance
  let : NormedSpace ℝ FS := by dsimp only [FS]; infer_instance
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  intro c eT eH eA eS e frame G ai gamma aZz bI4 bAI aPU raw ag act div kp vp w
    fH fA fS principal B contract U W density gradient
  let Raw := Fin n → Fin n → Fin n → Fin n → ℝ
  let bdU := Fin n → Raw
  let contraction := o3H (fun α l j k m => qS (B l j k m) α)
  let lH (a : M) (p : ℝ × V) : FH →ₗ[ℝ] bdU :=
    { toFun T i l j k m := ∑ d : Fin n,
        -(EuclideanSpace.proj i) ((G F.metric a p).inverse
          (T ((G F'.metric a p).inverse (EuclideanSpace.proj d)))) * kp a p d l j k m
      map_add' T T' := by
        ext i l j k m
        simp only [bdU, Raw, ContinuousLinearMap.add_apply, map_add, PiLp.add_apply, Pi.add_apply, neg_add,
          add_mul, Finset.sum_add_distrib]
      map_smul' r T := by
        ext i l j k m
        simp only [bdU, Raw, ContinuousLinearMap.smul_apply, map_smul, PiLp.smul_apply, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        ring }
  let lA (a : M) (p : ℝ × V) : FA →ₗ[ℝ] bdU :=
    { toFun T i l j k m := ∑ d, ai F.metric a p i d *
        act (ag T) (raw (aPU a p)) d l j k m
      map_add' T T' := by
        ext i l j k m
        simp only [bdU, Raw, act, ag, ContinuousLinearMap.add_apply, map_add, PiLp.add_apply, Pi.add_apply, add_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
        ring
      map_smul' r T := by
        ext i l j k m
        simp only [bdU, Raw, act, ag, ContinuousLinearMap.smul_apply, map_smul, PiLp.smul_apply, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro b _
        ring }
  let lS (a : M) (p : ℝ × V) : FS →ₗ[ℝ] bdU :=
    { toFun T i l j k m := ∑ d, ai F.metric a p i d *
        act (gamma F.metric F.connection a p) (raw T) d l j k m
      map_add' T T' := by
        ext i l j k m
        simp only [bdU, Raw, act, raw, ContinuousLinearMap.add_apply, map_add, PiLp.add_apply, Pi.add_apply, mul_add,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub]
        ring
      map_smul' r T := by
        ext i l j k m
        simp only [bdU, Raw, act, raw, ContinuousLinearMap.smul_apply, map_smul, PiLp.smul_apply, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro b _
        ring }
  let lD (a : M) (p : ℝ × V) : (Fin dS × Fin n → ℝ) →ₗ[ℝ] bdU :=
    { toFun d i l j k m := ∑ b, ai F.metric a p i b * ∑ β : Fin dS,
        raw (qS.symm (EuclideanSpace.single β 1)) l j k m * d (β, b)
      map_add' d d' := by
        ext i l j k m
        simp only [bdU, Raw, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' r d := by
        ext i l j k m
        simp only [bdU, Raw, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro β _
        ring }
  let lE (a : M) (p : ℝ × V) : FA →ₗ[ℝ] Raw :=
    { toFun T := div (ag T) (vp a p)
      map_add' T T' := by
        ext l j k m
        simp only [bdU, Raw, div, act, ag, ContinuousLinearMap.add_apply, map_add, PiLp.add_apply, Pi.add_apply,
          add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      map_smul' r T := by
        ext l j k m
        simp only [bdU, Raw, div, act, ag, ContinuousLinearMap.smul_apply, map_smul, PiLp.smul_apply, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_add]
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        · apply Finset.sum_congr rfl
          intro b _
          ring
        · apply Finset.sum_congr rfl
          intro b _
          ring }
  let rd (a : M) (p : ℝ × V) : bdU →ₗ[ℝ] (Fin dS → ℝ) :=
    contraction.comp (o3G (gamma F.metric F.connection a p))
  let bH := fun β : Fin dH => qH.symm (EuclideanSpace.single β 1)
  let bA := fun β : Fin dA => qA.symm (EuclideanSpace.single β 1)
  let bS := fun β : Fin dS => qS.symm (EuclideanSpace.single β 1)
  let bD : (Fin dS × Fin n) → (Fin dS × Fin n → ℝ) := fun β => Pi.single β (1 : ℝ)
  let udH := fun a p (α : Fin dS × Fin n) β => contraction (lH a p (bH β) α.2) α.1
  let udA := fun a p (α : Fin dS × Fin n) β => contraction (lA a p (bA β) α.2) α.1
  let udS := fun a p (α : Fin dS × Fin n) β => contraction (lS a p (bS β) α.2) α.1
  let cd := fun a p α β => rd a p (lD a p (bD β)) α
  let ch := fun a p α β => rd a p (lH a p (bH β)) α
  let ca := fun a p α β => rd a p (lA a p (bA β)) α + contraction (lE a p (bA β)) α
  let cs := fun a p α β => rd a p (lS a p (bS β)) α
  have hF := F.smooth.mono (Set.prod_mono
    (show J ∩ J' ⊆ J from Set.inter_subset_left) subset_rfl)
  have hF' := F'.smooth.mono (Set.prod_mono
    (show J ∩ J' ⊆ J' from Set.inter_subset_right) subset_rfl)
  have btG (a : M) : (c a).source ⊆ (eS a).baseSet := by
    simp only [c, eS, V, FS, BS, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    exact fun x hx => ⟨hx, hx, hx, hx⟩
  have euw (a : M) {z : V} (hz : z ∈ (c a).target) :
      (c a).symm z ∈ (eT a).baseSet := by
    simpa only [eT, c, V, TangentBundle.trivializationAt_baseSet] using (c a).map_target hz
  have ikl (a : M) (ha : a ∈ s) : ContinuousOn
      (fun p : ℝ × V => (p.1, (c a).symm p.2)) (K ×ˢ Q a) :=
    continuousOn_fst.prodMk ((c a).continuousOn_symm.comp continuousOn_snd
      (fun p hp => (hQ a ha).2 hp.2))
  have hginv (g : ℝ → RiemannianMetric n M)
      (hg : RiemannianMetric.ahF g (J ∩ J')) (a : M) (ha : a ∈ s) :
      ContinuousOn (fun p => (G g a p).inverse) (K ×ˢ Q a) := by
    simpa only [G, eH, FH, BH, V, hom_trivializationAt_apply, Function.comp_def] using
      (bI5 hg a).2.2.continuousOn.comp
        (ikl a ha) (fun p hp => ⟨hKJ hp.1, euw a ((hQ a ha).2 hp.2)⟩)
  have hai (g : ℝ → RiemannianMetric n M)
      (hg : RiemannianMetric.ahF g (J ∩ J')) (a : M) (ha : a ∈ s) (i d) :
      ContinuousOn (fun p => ai g a p i d) (K ×ˢ Q a) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn
      ((hginv g hg a ha).clm_apply continuousOn_const)
  have hframe (a : M) (i : Fin n) : ContMDiffOn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (frame a i)) (eT a).baseSet := by
    rw [(eT a).contMDiffOn_section_baseSet_iff (IB := 𝓡 n) (n := ∞)]
    refine (contMDiffOn_const (c := e i)).congr ?_
    intro y hy
    simpa [frame, Trivialization.symmL_apply _ hy] using
      congrArg Prod.snd ((eT a).apply_mk_symm hy (e i))
  have kN (g : ℝ → RiemannianMetric n M)
      (D : (t : ℝ) → aO (g t))
      (hg : RiemannianMetric.ahF g (J ∩ J'))
      (a : M) (ha : a ∈ s) (i j l : Fin n) :
      ContinuousOn (fun p => gamma g D a p i j l) (K ×ˢ Q a) := by
    have hs := contMDiffOn_connection_family_apply hg D (eT a).open_baseSet
      (frame a j) (frame a i) (hframe a j) (hframe a i)
    have hmaps : MapsTo (fun p : ℝ × M => TotalSpace.mk' V p.2
        ((D p.1).connection (frame a j) p.2 (frame a i p.2)))
        ((J ∩ J') ×ˢ (eT a).baseSet) (eT a).source := by
      exact fun p hp => ((eT a).mem_source).mpr hp.2
    have hc := ((eT a).contMDiffOn_iff hmaps).mp hs
    have hh : ContinuousOn (fun p : ℝ × V =>
        (eT a).continuousLinearMapAt ℝ ((c a).symm p.2)
          ((D p.1).connection (frame a j) ((c a).symm p.2)
            (frame a i ((c a).symm p.2)))) (K ×ˢ Q a) := by
      apply (hc.2.continuousOn.comp (ikl a ha) (fun p hp =>
        ⟨hKJ hp.1, euw a ((hQ a ha).2 hp.2)⟩)).congr
      intro p hp
      exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ (eT a)
        (euw a ((hQ a ha).2 hp.2)) _
    exact (EuclideanSpace.proj l).continuous.comp_continuousOn hh
  obtain ⟨R1, hR1, bXj⟩ :=
    cRZ F'.smooth F'.connection
  have dCQ : R1 = R' := by
    funext t x
    ext u v w
    exact (hR1 t x u v w).trans (hR' t x u v w).symm
  rw [dCQ] at bXj
  have lyQ (a : M) : ContDiffOn ℝ ∞ (aPU a) (J' ×ˢ (c a).target) := by
    have hh := bvS (E := BS) qS R' bXj a (btG a)
    simpa only [Function.comp_def, aPU, ContinuousLinearEquiv.symm_apply_apply] using
      qS.symm.contDiff.comp_contDiffOn hh
  have o3L (a : M) (l j k m : Fin n) : ContDiffOn ℝ ∞
      (fun p => raw (aPU a p) l j k m) (J' ×ˢ (c a).target) := by
    change ContDiffOn ℝ ∞ ((EuclideanSpace.proj l) ∘
      (fun p => aPU a p (e j) (e k) (e m))) (J' ×ˢ (c a).target)
    exact ContDiffOn.continuousLinearMap_comp (EuclideanSpace.proj l)
      ((((lyQ a).clm_apply (contDiffOn_const (c := e j))).clm_apply
        (contDiffOn_const (c := e k))).clm_apply (contDiffOn_const (c := e m)))
  have hpartial (a : M) (d l j k m : Fin n) : ContinuousOn
      (fun p : ℝ × V => fderiv ℝ (fun z => raw (aPU a (p.1, z)) l j k m)
        p.2 (e d)) (J' ×ˢ (c a).target) := by
    let r := fun p : ℝ × V => raw (aPU a p) l j k m
    have hr : ContDiffOn ℝ ∞ r (J' ×ˢ (c a).target) := o3L a l j k m
    have hw : ContDiffOn ℝ ∞ (fun p : ℝ × V =>
        fderivWithin ℝ (fun z => r (p.1, z)) (c a).target p.2 (e d))
        (J' ×ˢ (c a).target) := by
      intro p hp
      have hh : ContDiffWithinAt ℝ ∞ (fun q : (ℝ × V) × V => r (q.1.1, q.2))
          ((J' ×ˢ (c a).target) ×ˢ (c a).target) (p, p.2) :=
        (hr p hp).comp (g := r) (f := fun q : (ℝ × V) × V => (q.1.1, q.2))
          (p, p.2) (contDiffWithinAt_fst.fst.prodMk contDiffWithinAt_snd)
          (fun (q : (ℝ × V) × V)
            (hq : q ∈ (J' ×ˢ (c a).target) ×ˢ (c a).target) => ⟨hq.1.1, hq.2⟩)
      exact hh.fderivWithin_apply contDiffWithinAt_snd contDiffWithinAt_const
        (c a).open_target.uniqueDiffOn (by simp) hp (fun q hq => hq.2)
    apply hw.continuousOn.congr
    intro p hp
    change fderiv ℝ (fun z => r (p.1, z)) p.2 _ =
      fderivWithin ℝ (fun z => r (p.1, z)) (c a).target p.2 _
    rw [fderivWithin_of_mem_nhds ((c a).open_target.mem_nhds hp.2)]
  have o3M (a : M) (ha : a ∈ s) (l j k m : Fin n) : ContinuousOn
      (fun p => raw (aPU a p) l j k m) (K ×ˢ Q a) :=
    (o3L a l j k m).continuousOn.mono
      (Set.prod_mono (fun t ht => (hKJ ht).2) (hQ a ha).2)
  have hact {X : Type} [TopologicalSpace X] {L : Set X}
      (g : X → Fin n → Fin n → Fin n → ℝ) (T : X → Raw)
      (hg : ∀ i j l, ContinuousOn (fun x => g x i j l) L)
      (hT : ∀ l j k m, ContinuousOn (fun x => T x l j k m) L) (d l j k m) :
      ContinuousOn (fun x => act (g x) (T x) d l j k m) L := by
    exact continuousOn_finsetSum _ (fun p _ =>
      ((((hg d p l).mul (hT p j k m)).sub ((hg d j p).mul (hT l p k m))).sub
        ((hg d k p).mul (hT l j p m))).sub ((hg d m p).mul (hT l j k p)))
  have hkp (a : M) (ha : a ∈ s) (d l j k m) :
      ContinuousOn (fun p => kp a p d l j k m) (K ×ˢ Q a) :=
    ((hpartial a d l j k m).mono
      (Set.prod_mono (fun t ht => (hKJ ht).2) (hQ a ha).2)).add
      (hact _ _ (kN F'.metric F'.connection hF' a ha) (o3M a ha) d l j k m)
  have hvp (a : M) (ha : a ∈ s) (i l j k m) :
      ContinuousOn (fun p => vp a p i l j k m) (K ×ˢ Q a) :=
    continuousOn_finsetSum _ (fun d _ => (hai F'.metric hF' a ha i d).mul (hkp a ha d l j k m))
  have hlH (a : M) (ha : a ∈ s) (T : FH) (i l j k m) :
      ContinuousOn (fun p => lH a p T i l j k m) (K ×ˢ Q a) := by
    dsimp only [lH, LinearMap.coe_mk, AddHom.coe_mk]
    apply continuousOn_finsetSum
    intro d _
    exact (((EuclideanSpace.proj i).continuous.comp_continuousOn
      ((hginv F.metric hF a ha).clm_apply
        (T.continuous.comp_continuousOn ((hginv F'.metric hF' a ha).clm_apply
          continuousOn_const)))).neg).mul (hkp a ha d l j k m)
  have hlA (a : M) (ha : a ∈ s) (T : FA) (i l j k m) :
      ContinuousOn (fun p => lA a p T i l j k m) (K ×ˢ Q a) := by
    dsimp only [lA, LinearMap.coe_mk, AddHom.coe_mk]
    exact continuousOn_finsetSum _ (fun d _ => (hai F.metric hF a ha i d).mul
      (hact (fun _ => ag T) (fun p => raw (aPU a p))
        (fun _ _ _ => continuousOn_const) (o3M a ha) d l j k m))
  have hlS (a : M) (ha : a ∈ s) (T : FS) (i l j k m) :
      ContinuousOn (fun p => lS a p T i l j k m) (K ×ˢ Q a) := by
    dsimp only [lS, LinearMap.coe_mk, AddHom.coe_mk]
    exact continuousOn_finsetSum _ (fun d _ => (hai F.metric hF a ha i d).mul
      (hact (gamma F.metric F.connection a) (fun _ => raw T)
        (kN F.metric F.connection hF a ha) (fun _ _ _ _ => continuousOn_const) d l j k m))
  have hlD (a : M) (ha : a ∈ s) (T : Fin dS × Fin n → ℝ) (i l j k m) :
      ContinuousOn (fun p => lD a p T i l j k m) (K ×ˢ Q a) := by
    dsimp only [lD, LinearMap.coe_mk, AddHom.coe_mk]
    exact continuousOn_finsetSum _ (fun d _ => (hai F.metric hF a ha i d).mul continuousOn_const)
  have hdiv {X : Type} [TopologicalSpace X] {L : Set X}
      (g : X → Fin n → Fin n → Fin n → ℝ) (T : X → bdU)
      (hg : ∀ i j l, ContinuousOn (fun x => g x i j l) L)
      (hT : ∀ i l j k m, ContinuousOn (fun x => T x i l j k m) L) (l j k m) :
      ContinuousOn (fun x => div (g x) (T x) l j k m) L :=
    continuousOn_finsetSum _ (fun i _ =>
      (hact _ _ hg (hT i) i l j k m).add
        (continuousOn_finsetSum _ (fun p _ => (hg i p i).mul (hT p l j k m))))
  have ate {X : Type} [TopologicalSpace X] {L : Set X} (T : X → Raw)
      (hT : ∀ l j k m, ContinuousOn (fun x => T x l j k m) L) (α) :
      ContinuousOn (fun x => contraction (T x) α) L := by
    dsimp only [contraction, o3H, LinearMap.coe_mk, AddHom.coe_mk]
    exact continuousOn_finsetSum _ (fun l _ => continuousOn_finsetSum _ (fun j _ =>
      continuousOn_finsetSum _ (fun k _ => continuousOn_finsetSum _ (fun m _ =>
        continuousOn_const.mul (hT l j k m)))))
  have hrd (a : M) (ha : a ∈ s) (T : (ℝ × V) → bdU)
      (hT : ∀ i l j k m, ContinuousOn (fun p => T p i l j k m) (K ×ˢ Q a)) (α) :
      ContinuousOn (fun p => rd a p (T p) α) (K ×ˢ Q a) := by
    change ContinuousOn (fun p => contraction
      (div (gamma F.metric F.connection a p) (T p)) α) (K ×ˢ Q a)
    exact ate (fun p => div (gamma F.metric F.connection a p) (T p))
      (hdiv (gamma F.metric F.connection a) T (kN F.metric F.connection hF a ha) hT) α
  let cU : M → (ℝ × V) → (Fin dS × Fin n) → (Fin dH ⊕ (Fin dA ⊕ Fin dS)) → ℝ :=
    fun a p α => Sum.elim (udH a p α) (Sum.elim (udA a p α) (udS a p α))
  have hcU (a : M) (ha : a ∈ s) (α) (β) :
      ContinuousOn (fun p => cU a p α β) (K ×ˢ Q a) := by
    rcases β with β | β | β
    · exact ate _ (hlH a ha (bH β) α.2) α.1
    · exact ate _ (hlA a ha (bA β) α.2) α.1
    · exact ate _ (hlS a ha (bS β) α.2) α.1
  obtain ⟨CU, hCU, vOU⟩ := o3j s
    (fun a => K ×ˢ Q a) (fun a ha => hK.prod (hQ a ha).1) cU hcU
  have hcd (a : M) (ha : a ∈ s) (α β) :
      ContinuousOn (fun p => cd a p α β) (K ×ˢ Q a) := hrd a ha _ (hlD a ha (bD β)) α
  have hch (a : M) (ha : a ∈ s) (α β) :
      ContinuousOn (fun p => ch a p α β) (K ×ˢ Q a) := hrd a ha _ (hlH a ha (bH β)) α
  have hca (a : M) (ha : a ∈ s) (α β) :
      ContinuousOn (fun p => ca a p α β) (K ×ˢ Q a) := by
    have kJ : ContinuousOn (fun p => contraction (lE a p (bA β)) α) (K ×ˢ Q a) := by
      apply ate
      intro l j k m
      change ContinuousOn (fun p => div (ag (bA β)) (vp a p) l j k m) (K ×ˢ Q a)
      exact hdiv (fun _ : ℝ × V => ag (bA β)) (vp a)
        (fun _ _ _ => continuousOn_const) (hvp a ha) l j k m
    exact (hrd a ha (fun p => lA a p (bA β)) (hlA a ha (bA β)) α).add kJ
  have hcs (a : M) (ha : a ∈ s) (α β) :
      ContinuousOn (fun p => cs a p α β) (K ×ˢ Q a) := hrd a ha _ (hlS a ha (bS β)) α
  obtain ⟨C, hC, bpU⟩ := vNE s
    (fun a => K ×ˢ Q a) (fun a ha => hK.prod (hQ a ha).1) cd ch ca cs hcd hch hca hcs
  have biv {d : ℕ} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
      (q : T ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (x : T) :
      x = ∑ β : Fin d, q x β • q.symm (EuclideanSpace.single β 1) := by
    let b := PiLp.basisFun 2 ℝ (Fin d)
    have hb : q x = ∑ β : Fin d, q x β • EuclideanSpace.single β 1 := by
      simpa [b, PiLp.basisFun_repr, PiLp.basisFun_apply] using (b.sum_repr (q x)).symm
    calc
      x = q.symm (q x) := (q.symm_apply_apply x).symm
      _ = q.symm (∑ β : Fin d, q x β • EuclideanSpace.single β 1) := congrArg q.symm hb
      _ = _ := by simp only [map_sum, map_smul]
  have gA0 {d : ℕ} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
      (q : T ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (L : T →ₗ[ℝ] ℝ) (x : T) :
      L x = ∑ β : Fin d, L (q.symm (EuclideanSpace.single β 1)) * q x β := by
    calc
      L x = L (∑ β : Fin d, q x β • q.symm (EuclideanSpace.single β 1)) :=
        congrArg L (biv q x)
      _ = ∑ β : Fin d, q x β * L (q.symm (EuclideanSpace.single β 1)) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = _ := Finset.sum_congr rfl (fun β _ => mul_comm _ _)
  have hw (a : M) (p : ℝ × V) :
      w a p = lH a p (aZz a p) + lA a p (bI4 a p) + lS a p (bAI a p) := by
    funext i l j k m
    change w a p i l j k m = lH a p (aZz a p) i l j k m +
      lA a p (bI4 a p) i l j k m + lS a p (bAI a p) i l j k m
    simp only [w, lH, lA, lS, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.add_apply, Finset.sum_add_distrib, EuclideanSpace.coe_proj]
    ring
  refine ⟨CU, C + 1, hCU, by positivity, ?_⟩
  intro a ha t ht z hz
  let p : ℝ × V := (t, z)
  let values : Fin dH ⊕ (Fin dA ⊕ Fin dS) → ℝ :=
    Sum.elim (fun β => fH a β p) (Sum.elim (fun β => fA a β p) (fun β => fS a β p))
  let d := fun β : Fin dS × Fin n =>
    fderiv ℝ (fun y => fS a β.1 (t, y)) z (e β.2)
  have nW (α : Fin dS × Fin n) : U a p α.1 α.2 = ∑ β, cU a p α β * values β := by
    let fQ4 : bdU →ₗ[ℝ] ℝ :=
      ((LinearMap.proj α.1).comp contraction).comp (LinearMap.proj α.2)
    have hh := gA0 qH (fQ4.comp (lH a p)) (aZz a p)
    have hh' := gA0 qA (fQ4.comp (lA a p)) (bI4 a p)
    have fQ5 := gA0 qS (fQ4.comp (lS a p)) (bAI a p)
    change fQ4 (lH a p (aZz a p)) = ∑ β, udH a p α β * fH a β p at hh
    change fQ4 (lA a p (bI4 a p)) = ∑ β, udA a p α β * fA a β p at hh'
    change fQ4 (lS a p (bAI a p)) = ∑ β, udS a p α β * fS a β p at fQ5
    change fQ4 (w a p) = _
    rw [hw, map_add, map_add, hh, hh', fQ5]
    simp only [cU, values, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc]
  have ae5 : (∑ β, (values β) ^ 2) = density a p := by
    simp only [values, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, density, add_assoc]
  constructor
  · have hh := (ikb (cU a p) values).trans
      (mul_le_mul_of_nonneg_right (vOU a ha p ⟨ht, hz⟩) (by positivity))
    rw [ae5] at hh
    simpa only [← nW, Fintype.sum_prod_type] using hh
  intro ε hε
  have vOV : d = ∑ β : Fin dS × Fin n, d β • bD β := by
    ext β
    simp [bD, Pi.single_apply]
  have aCM : principal a p = lD a p d := rfl
  have vOW : lD a p d = ∑ β : Fin dS × Fin n, d β • lD a p (bD β) := by
    conv_lhs => rw [vOV]
    simp only [map_sum, map_smul]
  have hW (α : Fin dS) : W a p α =
      (∑ β, cd a p α β * d β) + (∑ β, ch a p α β * fH a β p) +
        (∑ β, ca a p α β * fA a β p) + (∑ β, cs a p α β * fS a β p) := by
    let c0b : bdU →ₗ[ℝ] ℝ := (LinearMap.proj α).comp (rd a p)
    let ikm : Raw →ₗ[ℝ] ℝ := (LinearMap.proj α).comp contraction
    have hh := gA0 qH (c0b.comp (lH a p)) (aZz a p)
    have hh' := gA0 qA (c0b.comp (lA a p) + ikm.comp (lE a p)) (bI4 a p)
    have fQ5 := gA0 qS (c0b.comp (lS a p)) (bAI a p)
    change c0b (lH a p (aZz a p)) = ∑ β, ch a p α β * fH a β p at hh
    change c0b (lA a p (bI4 a p)) + ikm (lE a p (bI4 a p)) =
      ∑ β, ca a p α β * fA a β p at hh'
    change c0b (lS a p (bAI a p)) = ∑ β, cs a p α β * fS a β p at fQ5
    have hd' : c0b (lD a p d) = ∑ β, cd a p α β * d β := by
      rw [vOW, map_sum]
      apply Finset.sum_congr rfl
      intro β _
      rw [map_smul]
      change d β * c0b (lD a p (bD β)) = c0b (lD a p (bD β)) * d β
      exact mul_comm _ _
    have vOX (d h a s e : ℝ) : d + (h + a + s) + e = d + h + (a + e) + s := by
      ring
    calc
      W a p α = c0b (principal a p + w a p) + ikm (lE a p (bI4 a p)) := by
        change ikm (o3G (gamma F.metric F.connection a p)
          (principal a p + w a p) + lE a p (bI4 a p)) = _
        rw [map_add]
        rfl
      _ = c0b (lD a p d) + c0b (lH a p (aZz a p)) +
          (c0b (lA a p (bI4 a p)) + ikm (lE a p (bI4 a p))) +
            c0b (lS a p (bAI a p)) := by
        rw [aCM, hw, map_add, map_add, map_add]
        exact vOX _ _ _ _ _
      _ = _ := by rw [hd', hh, hh', fQ5]
  let cR := fun α : Fin dS => Sum.elim (ch a p α) (Sum.elim (ca a p α) (cs a p α))
  have hc := bpU a ha p ⟨ht, hz⟩
  have hcD : (∑ α, ∑ β, (cd a p α β) ^ 2) ≤ C := by
    have hH : 0 ≤ ∑ α, ∑ β, (ch a p α β) ^ 2 := by positivity
    have hA : 0 ≤ ∑ α, ∑ β, (ca a p α β) ^ 2 := by positivity
    have hS : 0 ≤ ∑ α, ∑ β, (cs a p α β) ^ 2 := by positivity
    linarith
  have hcR : (∑ α, ∑ β, (cR α β) ^ 2) ≤ C := by
    simp only [cR, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_add_distrib]
    have hD : 0 ≤ ∑ α, ∑ β, (cd a p α β) ^ 2 := by positivity
    linarith
  have hd := ikc (cd a p) (fun α => fS a α p) d hε hcD hC
  have hr := ikc cR (fun α => fS a α p) values
    (ε := 1) (by norm_num) hcR hC
  rw [ae5] at hr
  have oR : (∑ β, (d β) ^ 2) = gradient a p := by
    simp only [d, gradient, p, Fintype.sum_prod_type]
  rw [oR] at hd
  have hden : (∑ α : Fin dS, (fS a α p) ^ 2) ≤ density a p := by
    dsimp only [density]
    have hH : 0 ≤ ∑ β : Fin dH, (fH a β p) ^ 2 := by positivity
    have hA : 0 ≤ ∑ β : Fin dA, (fA a β p) ^ 2 := by positivity
    linarith
  have hden0 : 0 ≤ density a p := by dsimp only [density]; positivity
  have hdb := mul_le_mul_of_nonneg_left hden (div_nonneg hC (le_of_lt hε))
  have hrb := mul_le_mul_of_nonneg_left hden hC
  have hCb : C / ε ≤ (C + 1) / ε := div_le_div_of_nonneg_right (by linarith) (le_of_lt hε)
  have fQ6 := mul_le_mul_of_nonneg_right hCb hden0
  have apU : (∑ α, 2 * fS a α p * W a p α) =
      (∑ α, 2 * fS a α p * (∑ β, cd a p α β * d β)) +
        (∑ α, 2 * fS a α p * (∑ β, cR α β * values β)) := by
    simp only [hW, cR, values, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      mul_add, Finset.sum_add_distrib]
    ring
  change (∑ α, 2 * fS a α p * W a p α) ≤
    ε * gradient a p + ((C + 1) / ε + (C + 1)) * density a p
  rw [apU]
  simp only [one_mul, div_one] at hr
  nlinarith only [hd, hr, hdb, hrb, fQ6]
end PoincareMT.bY.Local
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology BigOperators
open Poincare.Geometry.avP.Operator Poincare.aPh
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem yU7 :
    vX (fun (x : M) (v : Fin 2 → Qd (𝓡 n) x) =>
      g.inner x (v 0) (v 1)) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡 n) ∞ (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  constructor
  · intro x
    refine ⟨aei.toMultilinear (aei.bOI
      (LinearMap.id : Qd (𝓡 n) x →ₗ[ℝ] Qd (𝓡 n) x)), ?_⟩
    intro v
    rfl
  · intro U hU X hX
    exact (hX 0).inner_bundle (hX 1)
private theorem qaW (D : aO g)
    {k : ℕ} {S : r6 n M k} (hS : vX S) :
    D.j7
        (tensorProduct S (fun x (v : Fin 2 → Qd (𝓡 n) x) =>
          g.inner x (v 0) (v 1))) =
      tensorProduct (D.j7 S)
        (fun x (v : Fin 2 → Qd (𝓡 n) x) => g.inner x (v 0) (v 1)) := by
  funext x v
  have hv : v = Fin.cons (v 0) (fun i => v i.succ) := by
    ext i
    cases i using Fin.cases <;> rfl
  rw [hv, D.cO7 hS (yU7 (g := g))]
  have hz := D.hk9 x (v 0)
    (v (Fin.natAdd k 0).succ) (v (Fin.natAdd k 1).succ)
  have aWX : Fin.cons (v 0) (fun j : Fin 2 => v (Fin.natAdd k j).succ) =
      ![v 0, v (Fin.natAdd k 0).succ, v (Fin.natAdd k 1).succ] := by
    ext j
    fin_cases j <;> rfl
  simp only [aWX, hz, mul_zero, add_zero, tensorProduct]
  congr 1
private theorem lJq (D : aO g)
    {f : M → ℝ} (hf : Ql (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f)
    (x : M) (u v : Qd (𝓡 n) x) :
    D.agS (fun y w => f y * g.inner y (w 0) (w 1)) x ![u, v] =
      D.laplacian f x * g.inner x u v := by
  let S : r6 n M 0 := fun y _ => f y
  have hS : vX S := by
    constructor
    · intro y
      exact ⟨MultilinearMap.constOfIsEmpty ℝ _ (f y), fun _ => rfl⟩
    · intro U hU X hX
      exact hf.contMDiffOn
  have fO := qaW D hS
  have kJ := qaW D
    (D.a3P hS)
  have heq : (fun y (w : Fin 2 → Qd (𝓡 n) y) =>
      f y * g.inner y (w 0) (w 1)) =
      tensorProduct S (fun y (w : Fin 2 → Qd (𝓡 n) y) =>
        g.inner y (w 0) (w 1)) := by
    funext y w
    rfl
  rw [heq]
  simp only [agS, aaC, fO, kJ]
  change (∑ i, D.j7 (D.j7 S) x
      ![g.orthonormalBasis x i, g.orthonormalBasis x i] * g.inner x u v) = _
  rw [← Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [j7, k8, axg, S]
private theorem yU8 (D : aO g)
    (hD : D.adt) (x : M) (u v : Qd (𝓡 n) x) :
    D.agS D.bed x ![u, v] =
      (D.laplacian D.aF x / 2) * g.inner x u v -
        D.agS D.v9 x ![u, v] := by
  have hscalar : Ql (𝓡 n) (𝓘(ℝ, ℝ)) ∞ D.aF := by
    change Ql (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun y => ∑ i, D.e4 y (g.orthonormalBasis y i) (g.orthonormalBasis y i))
    have hs := (hD.2.1.ak7 (g := g)).2 Set.univ isOpen_univ
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    simpa [contMDiffOn_univ, RiemannianMetric.ak7, aF,
      v9] using hs
  let S : r6 n M 2 := fun y w =>
    (D.aF y / 2) * g.inner y (w 0) (w 1)
  have hS : vX S := by
    have hh := (D.eWC hD).add hD.2.1
    convert hh using 1
    funext y w
    simp only [S, bed, v9, sub_add_cancel]
  change D.agS (fun y w => S y w - D.v9 y w) x ![u, v] = _
  rw [D.tAQ hS hD.2.1 (D.a3P hS)
    (D.a3P hD.2.1)]
  change D.agS S x ![u, v] - _ = _
  rw [lJq D (hscalar.div_const 2)]
  have hf : (fun y => D.aF y / 2) =
      fun y => (1 / 2 : ℝ) * D.aF y := by
    funext y
    ring
  rw [hf, D.beZ]
  ring
private theorem qaX
    (D : aO g) (hD : D.adt) (x : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) x))
      (u v : TangentSpace (𝓡 n) x),
      D.agS D.v9 x ![u, v] =
        ∑ i, D.agS D.wX x ![u, e i, v, e i] := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro e u v
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![2, 0, 3, 1] (by decide)
  let T : r6 n M 4 := fun y w => D.wX y (w ∘ σ)
  have hT : vX T := hD.1.perm σ
  have htrace : D.v9 = g.ak7 T := by
    funext y w
    rfl
  rw [htrace, D.odi hT (D.a3P hT)]
  have hperm (p q : TangentSpace (𝓡 n) x) :
      ![p, q, u, v] ∘ σ = ![u, p, v, q] := by
    ext i
    fin_cases i <;> rfl
  change (∑ i, D.agS T x
    ![g.orthonormalBasis x i, g.orthonormalBasis x i, u, v]) = _
  simp only [T, D.joE, hperm]
  obtain ⟨A, hA⟩ := D.joA hD.1 x
  let C := ((A.domDomCongr (Equiv.swap (1 : Fin 4) 2)).curryLeft u).curryLeft v
  have hC (p q : TangentSpace (𝓡 n) x) : C ![p, q] =
      D.agS D.wX x ![u, p, v, q] := by
    rw [hA]
    change A ((Fin.cons u (Fin.cons v ![p, q])) ∘ Equiv.swap 1 2) = _
    congr 1
    ext i
    fin_cases i <;> rfl
  simp_rw [← hC]
  exact bRM (c8T C) (g.orthonormalBasis x) e
private theorem qaY
    (D : aO g) (hD : D.adt) (x : M)
    (u v w z : Qd (𝓡 n) x) :
    D.agS D.wX x ![u, v, w, z] =
      -D.agS D.wX x ![u, v, z, w] := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have heq : (fun y r => D.wX y (r ∘ σ)) =
      (fun y r => (-1 : ℝ) * D.wX y r) := by
    funext y r
    simpa [wX, σ, Equiv.swap_apply_def] using
      (hD.2.2.2.1 y (r 0) (r 1) (r 3) (r 2)).1
  have h := congrArg (fun T => D.agS T x ![u, v, z, w]) heq
  rw [D.joE, D.joF hD.1
    (D.a3P hD.1)] at h
  have hv : ![u, v, z, w] ∘ σ = ![u, v, w, z] := by
    ext i
    fin_cases i <;> rfl
  simpa only [hv, neg_one_mul] using h
private theorem mhx
    (D : aO g) (hD : D.adt) (x : M)
    (u v w z : Qd (𝓡 n) x) :
    D.agS D.wX x ![u, v, w, z] =
      D.agS D.wX x ![w, z, u, v] := by
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![2, 3, 0, 1] (by decide)
  have heq : (fun y r => D.wX y (r ∘ σ)) = D.wX := by
    funext y r
    exact (hD.2.2.2.1 y (r 2) (r 3) (r 0) (r 1)).2.1
  have h := congrArg (fun T => D.agS T x ![w, z, u, v]) heq
  rw [D.joE] at h
  have hv : ![w, z, u, v] ∘ σ = ![u, v, w, z] := by
    ext i
    fin_cases i <;> rfl
  exact hv ▸ h
private theorem yU9
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (fO : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (hpair : ∀ i j k l, R i j k l = R k l i j) (i j : Fin 3) :
    ((∑ p, ∑ q, R p q p q) / 2) * (if i = j then 1 else 0) -
        ∑ p, R i p j p =
      R (aFG i) (aFH i) (aFG j) (aFH j) := by
  have mhp (i k l) : R i i k l = 0 := by linarith [fO i i k l]
  have mhq (i j k) : R i j k k = 0 := by linarith [hlast i j k k]
  have hswap (i j) : R i j i j = R j i j i := by
    rw [fO, hlast j i i j, neg_neg]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, aFG, aFH, mhp, mhq]
  · linarith [hswap 0 1, hswap 0 2, hswap 1 2]
  · linarith [fO 0 2 1 2, hpair 2 0 1 2]
  · linarith [hlast 0 1 2 1, hpair 0 1 1 2]
  · linarith [hlast 1 2 0 2, hpair 1 2 2 0]
  · linarith [hswap 0 1, hswap 0 2, hswap 1 2]
  · linarith [fO 1 0 2 0, hpair 0 1 2 0]
  · linarith [fO 2 1 0 1, hpair 1 2 0 1]
  · linarith [hlast 2 0 1 0, hpair 2 0 0 1]
  · linarith [hswap 0 1, hswap 0 2, hswap 1 2]
theorem p3x
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M}
    (D : aO g) (hD : D.adt) (x : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ (e : OrthonormalBasis (Fin 3) ℝ (TangentSpace (𝓡 3) x)) (i j : Fin 3),
      D.agS D.bed x ![e i, e j] =
        D.agS D.wX x
          ![e (aFG i), e (aFH i), e (aFG j), e (aFH j)] := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro e i j
  let R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun p q r s =>
    D.agS D.wX x ![e p, e q, e r, e s]
  have hscalar : D.laplacian D.aF x = ∑ p, ∑ q, R p q p q := by
    rw [← D.oc1 hD x]
    obtain ⟨A, hA⟩ := D.joA hD.2.1 x
    have h := bRM (c8T A)
      (g.orthonormalBasis x) e
    simp only [jot, ← hA] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro p _
    exact qaX D hD x e (e p) (e p)
  rw [yU8 D hD]
  change (_ / 2) * inner ℝ (e i) (e j) - _ = _
  rw [e.inner_eq_ite, hscalar,
    qaX D hD x e]
  apply yU9 R _ _ _ i j
  · intro p q r s
    change D.agS D.wX x ![e p, e q, e r, e s] = _
    rw [mhx D hD,
      qaY D hD,
      mhx D hD x (e r) (e s) (e q) (e p)]
  · intro p q r s
    exact qaY D hD x (e p) (e q) (e r) (e s)
  · intro p q r s
    exact mhx D hD x (e p) (e q) (e r) (e s)
end PoincareMT.aO
namespace PoincareMT.bY.Frame
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {a b : ℝ}
private theorem mhy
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
theorem yVa [T2Space M]
    (hC : kD.{u}) (F : bY 3 M (Ico a b))
    (hab : a < b) {t : ℝ} (ht : t ∈ Ico a b) (x : M)
    (e : Module.Basis (Fin 3) ℝ (Qd (𝓡 3) x))
    (he : ∀ i j, (F.metric a).inner x (e i) (e j) = if i = j then 1 else 0)
    (i j : Fin 3) :
    dew F t (F.connection t).bed x ![e i, e j] =
      (F.connection t).jW x
        (anK F t x (e (aFG i)))
        (anK F t x (e (aFH i)))
        (anK F t x (e (aFG j)))
        (anK F t x (e (aFH j))) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  obtain ⟨q, hq⟩ := mhy F hab ht x e he
  have h := (F.connection t).fW1
    (hC.acO 3 M (F.metric t) (F.connection t)) x q i j
  simp only [aO.cJR, bxm, hq] at h
  convert h using 1
  rfl
theorem yVb [T2Space M]
    (hC : kD.{u}) (F : bY 3 M (Ico a b))
    {t : ℝ} (ht : t ∈ Ioo a b) (x : M)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (he : ∀ i j, (F.metric a).inner x (e i) (e j) = if i = j then 1 else 0)
    (i j : Fin 3) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    HasDerivAt
      (fun s => dew F s (F.connection s).bed x
        ![e i, e j])
      (gL2 F ⟨ht.1.le, ht.2⟩
          (dew F t (F.connection t).wX) x
          ![e (aFG i), e (aFH i), e (aFG j), e (aFH j)] +
        byZ ((F.connection t).a4s
          (hC.acO 3 M (F.metric t) (F.connection t)) x)
          ![anK F t x (e i), anK F t x (e j)]) t := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  have hab : a < b := ht.1.trans ht.2
  obtain ⟨q, hq⟩ := mhy
    F hab ⟨ht.1.le, ht.2⟩ x e he
  have hr := (F.connection t).p3y
    (hC.acO 3 M (F.metric t) (F.connection t)) x q i j
  simp only [hq] at hr
  rw [hr]
  apply (yVc hC F ht x
    (e (aFG i)) (e (aFH i)) (e (aFG j))
    (e (aFH j))).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact yVa hC F hab ⟨hs.1.le, hs.2⟩ x e he i j
theorem yVd [T2Space M]
    (hC : kD.{u}) (F : bY 3 M (Ico a b))
    {t : ℝ} (ht : t ∈ Ioo a b) (x : M)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (he : ∀ i j, (F.metric a).inner x (e i) (e j) = if i = j then 1 else 0)
    (i j : Fin 3) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    HasDerivAt
      (fun s => dew F s (F.connection s).bed x
        ![e i, e j])
      (gL2 F ⟨ht.1.le, ht.2⟩
          (dew F t (F.connection t).bed) x ![e i, e j] +
        byZ ((F.connection t).a4s
          (hC.acO 3 M (F.metric t) (F.connection t)) x)
          ![anK F t x (e i), anK F t x (e j)]) t := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  have hab : a < b := ht.1.trans ht.2
  have hD := hC.acO 3 M (F.metric t) (F.connection t)
  obtain ⟨q, hq⟩ := mhy
    F hab ⟨ht.1.le, ht.2⟩ x e he
  have hl := (F.connection t).p3x
    hD x q i j
  simp only [hq] at hl
  have h := yVb hC F ht x e he i j
  rw [j1C F ⟨ht.1.le, ht.2⟩ hD.1] at h
  rw [j1C F ⟨ht.1.le, ht.2⟩
    ((F.connection t).eWC hD)]
  have hv2 : (fun l => anK F t x (![e i, e j] l)) =
      ![anK F t x (e i), anK F t x (e j)] := by
    ext l
    fin_cases l <;> rfl
  have hv4 : (fun l => anK F t x
      (![e (aFG i), e (aFH i), e (aFG j), e (aFH j)] l)) =
      ![anK F t x (e (aFG i)),
        anK F t x (e (aFH i)),
        anK F t x (e (aFG j)),
        anK F t x (e (aFH j))] := by
    ext l
    fin_cases l <;> rfl
  simp only [dew, hv2, hv4] at h ⊢
  rw [hl]
  exact h
end PoincareMT.bY.Frame
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology InnerProductSpace Classical
open Poincare.aPh
universe u
namespace PoincareMT.aei
private theorem yU4
    {X E : Type*} [Qb X] [Qg E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (e : Module.Basis ι ℝ E) {k : ℕ}
    {T : X → aei E k} {S : Set X}
    (h : ∀ v : Fin k → ι, Qi (fun x => T x (fun i => e (v i))) S) :
    Qi T S := by
  let C : aei E k →ₗ[ℝ] ((Fin k → ι) → ℝ) :=
    { toFun := fun R v => R (fun i => e (v i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hC : Function.Injective C := by
    intro A B heq
    apply toMultilinear.injective
    apply Module.Basis.ext_multilinear (fun _ => e)
    intro v
    exact congrFun heq v
  obtain ⟨L, hL⟩ := C.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hC)
  have hLC (R : aei E k) : L (C R) = R :=
    congrArg (fun f : aei E k →ₗ[ℝ] aei E k => f R) hL
  have hc : Qi (fun x => C (T x)) S := continuousOn_pi.mpr h
  have hd := L.toContinuousLinearMap.continuous.comp_continuousOn hc
  change Qi (fun x => L (C (T x))) S at hd
  simpa only [hLC] using hd
end PoincareMT.aei
namespace PoincareMT.bY.Frame
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {a b : ℝ}
local instance (x : M) : FiniteDimensional ℝ (Qd (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
private theorem yU5
    (F : bY 3 M (Ico a b)) (hC : kD.{u})
    {O : Set M} {t : ℝ} {x : M} (ht : t ∈ Ico a b) (hx : x ∈ O)
    (X Y : (p : ℝ × M) → Qd (𝓡 3) p.2)
    (hX : Qy (𝓘(ℝ, ℝ).prod (𝓡 3))
      ((𝓡 3).prod 𝓘(ℝ, Qa ℝ (Fin 3))) ∞
      (fun p => TotalSpace.mk' (Qa ℝ (Fin 3)) p.2 (X p))
      (Ico a b ×ˢ O) (t, x))
    (hY : Qy (𝓘(ℝ, ℝ).prod (𝓡 3))
      ((𝓡 3).prod 𝓘(ℝ, Qa ℝ (Fin 3))) ∞
      (fun p => TotalSpace.mk' (Qa ℝ (Fin 3)) p.2 (Y p))
      (Ico a b ×ˢ O) (t, x)) :
    Qy (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p => (F.connection p.1).bed p.2 ![X p, Y p])
      (Ico a b ×ˢ O) (t, x) := by
  have hsub : Ico a b ×ˢ O ⊆ Ico a b ×ˢ (univ : Set M) :=
    prod_mono Subset.rfl (subset_univ O)
  have hR := ((hC.azp 3 M (Ico a b) F) (t, x) ⟨ht, trivial⟩).mono hsub
  have hG := (F.smooth (t, x) ⟨ht, trivial⟩).mono hsub
  have hpair := (contMDiffWithinAt_totalSpace.mp
    (hG.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : M => ℝ) hX hY)).2
  exact ((hR.div_const 2).mul hpair).sub
    (p3e F ht hx X Y hX hY)
theorem yU6
    (F : bY 3 M (Ico a b)) (hC : kD.{u})
    (hn : ∀ x : M, Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3)
    {c : ℝ} (hc : c < b) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    ∃ (O : M → Set M), (∀ p, IsOpen (O p)) ∧ (∀ p, p ∈ O p) ∧
      ∃ e : ∀ p x, x ∈ O p →
          aei (TangentSpace (𝓡 3) p) 2 ≃ₗᵢ[ℝ]
            aei (TangentSpace (𝓡 3) x) 2,
        (∀ p x hx, e p x hx '' ba8 (hn p) 0 = ba8 (hn x) 0) ∧
        ∀ p, ContinuousOn (fun z : M × ℝ =>
          if hx : z.1 ∈ O p then
            (e p z.1 hx).symm ((1 + z.2) • cCT F hC z.2 z.1)
          else 0) (O p ×ˢ Icc a c) := by
  classical
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  choose r Y hr hrU hY oC hpar P hP using
    fun p : M => (F.connection a).odu p
  let O (p : M) := aO.cZg (n := 3) p (r p)
  let e (p x : M) (hx : x ∈ O p) := aei.transport (P p ⟨x, hx⟩) 2
  refine ⟨O, fun p => aO.fcm p (r p),
    fun p => aO.fco p (hr p), e, ?_, ?_⟩
  · intro p x hx
    exact mht (hn p) (hn x) (P p ⟨x, hx⟩) (by norm_num)
  · intro p
    apply aei.yU4 (stdOrthonormalBasis ℝ
      (TangentSpace (𝓡 3) p)).toBasis
    intro v
    let W (i : Fin 2) (x : M) := aO.aVB p
      (Y p (stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) p) (v i))) x
    have hW (i : Fin 2) (x : M) (hx : x ∈ O p) :
        ContMDiffAt (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% (W i)) x :=
      aO.dlC p
        (hY p _).contDiffAt hx.1
    let Z (i : Fin 2) (z : ℝ × M) := anK F z.1 z.2 (W i z.2)
    have hZ (i : Fin 2) (z : ℝ × M) (hz : z ∈ Ico a b ×ˢ O p) :
        ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
          (fun z => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) z.2 (Z i z))
          (Ico a b ×ˢ O p) z := by
      have htr := ((lGt F) z ⟨hz.1, trivial⟩).mono
        (prod_mono Subset.rfl (subset_univ (O p)))
      exact htr.clm_bundle_apply
        (((hW i z.2 hz.2).comp z contMDiffAt_snd).contMDiffWithinAt)
    have hcoeff : ContinuousOn (fun z : ℝ × M =>
        (F.connection z.1).bed z.2 ![Z 0 z, Z 1 z])
        (Ico a b ×ˢ O p) := by
      intro z hz
      exact (yU5 F hC hz.1 hz.2
        (Z 0) (Z 1) (hZ 0 z hz) (hZ 1 z hz)).continuousWithinAt
    have hswap := hcoeff.comp continuous_swap.continuousOn
      (show MapsTo Prod.swap (O p ×ˢ Icc a c) (Ico a b ×ˢ O p) from
        fun z hz => ⟨⟨hz.2.1, hz.2.2.trans_lt hc⟩, hz.1⟩)
    have abK := ((continuousOn_const (c := (1 : ℝ))).add
      continuous_snd.continuousOn).mul hswap
    apply abK.congr
    intro z hz
    dsimp only
    rw [dif_pos hz.1]
    change (1 + z.2) * cCT F hC z.2 z.1
      (fun i => P p ⟨z.1, hz.1⟩ (stdOrthonormalBasis ℝ
        (TangentSpace (𝓡 3) p) (v i))) = _
    simp only [mhv, hP]
    congr 2
    ext i
    fin_cases i <;> rfl
end PoincareMT.bY.Frame
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology InnerProductSpace
open Poincare.aPh
universe u
namespace PoincareMT.aO
variable {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private instance afpl (x : M) :
    FiniteDimensional ℝ (Qd (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
omit [T2Space M] in
private theorem iDY (x : M) :
    Module.finrank ℝ (Qd (𝓡 3) x) = 3 := by
  change Module.finrank ℝ (Qa ℝ (Fin 3)) = 3
  simp
theorem yVe
    {E : M → Type*} [∀ x, Qg (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] [∀ x, FiniteDimensional ℝ (E x)]
    (hn : ∀ x, Module.finrank ℝ (E x) = 3)
    (D : aO g)
    (e : ∀ x, E x ≃ₗ[ℝ] Qd (𝓡 3) x)
    (he : ∀ x v w, g.inner x (e x v) (e x w) = inner ℝ v w)
    (T : (x : M) → aei (Qd (𝓡 3) x) 2)
    (hT : vX (fun x v => T x v))
    (p : M) {s : ℝ} (hs : 0 ≤ s)
    (q : aei (E p) 2 × aei (E p) 2)
    (hq : q ∈ Poincare.acI.bV7 (ba8 (hn p) s))
    (aaD : ⟪q.2, aei.toMultilinear.symm
        ((aei.toMultilinear (T p)).compLinearMap (fun _ => (e p).toLinearMap)) -
          q.1⟫_ℝ = Metric.infDist
        (aei.toMultilinear.symm
          ((aei.toMultilinear (T p)).compLinearMap (fun _ => (e p).toLinearMap)))
        (ba8 (hn p) s))
    (hmax : IsLocalMax (fun x => Metric.infDist
        (aei.toMultilinear.symm
          ((aei.toMultilinear (T x)).compLinearMap (fun _ => (e x).toLinearMap)))
        (ba8 (hn x) s)) p) :
    ⟪q.2, aei.toMultilinear.symm
      ((aei.toMultilinear (D.dOl hT p)).compLinearMap
        (fun _ => (e p).toLinearMap))⟫_ℝ ≤ 0 := by
  letI : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let L (x : M) : E x ≃ₗᵢ[ℝ] Qd (𝓡 3) x := (e x).isometryOfInner (he x)
  let P (x : M) := aei.transport (L x) 2
  have hpull (x : M) : (P x).symm (T x) =
      aei.toMultilinear.symm
        ((aei.toMultilinear (T x)).compLinearMap (fun _ => (e x).toLinearMap)) := by
    apply aei.ext
    intro v
    change T x (fun i => L x (v i)) = T x (fun i => e x (v i))
    congr 1
  have hmap (x : M) : P x '' ba8 (hn x) s =
      ba8 (iDY x) s :=
    mht (hn x) (iDY x) (L x) hs
  have hdist (x : M) : Metric.infDist (T x) (ba8 (iDY x) s) =
      Metric.infDist ((P x).symm (T x)) (ba8 (hn x) s) :=
    Poincare.acI.mcc (P x) (hmap x) (T x)
  have hq' := Poincare.acI.iB7 (P p) hq
  rw [hmap] at hq'
  have mcd : ⟪P p q.2, T p - P p q.1⟫_ℝ =
      Metric.infDist (T p) (ba8 (iDY p) s) := by
    rw [Poincare.acI.jZM, hdist]
    exact aaD
  have cq8 : IsLocalMax
      (fun x => Metric.infDist (T x) (ba8 (iDY x) s)) p := by
    rw [show (fun x => Metric.infDist
        (aei.toMultilinear.symm
          ((aei.toMultilinear (T x)).compLinearMap (fun _ => (e x).toLinearMap)))
        (ba8 (hn x) s)) =
      (fun x => Metric.infDist ((P x).symm (T x)) (ba8 (hn x) s)) by
        funext x; rw [hpull]] at hmax
    simpa only [hdist] using hmax
  have h := D.yUK p hs T hT
    (P p q.1, P p q.2) hq' mcd cq8
  have hinner := (P p).inner_map_map q.2 ((P p).symm (D.dOl hT p))
  rw [(P p).apply_symm_apply] at hinner
  rw [hinner] at h
  exact h
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold Bundle
namespace PoincareMT.acL
section yYP
variable {E : Type*} [Qg E] [Qq ℝ E] [CompleteSpace E]
set_option maxHeartbeats 1000000 in
theorem yYG {U : Set ℝ} {V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (f : ℝ → E → E)
    (hf : Qj ℝ ∞ (Function.uncurry f) (U ×ˢ V))
    {t₀ : ℝ} {z₀ : E} (ht₀ : t₀ ∈ U) (hz₀ : z₀ ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ z : ℝ → E,
      z t₀ = z₀ ∧ Ioo (t₀ - 2 * ε) (t₀ + 2 * ε) ⊆ U ∧
      MapsTo z (Ioo (t₀ - 2 * ε) (t₀ + 2 * ε)) V ∧
      Qj ℝ ∞ z (Ioo (t₀ - 2 * ε) (t₀ + 2 * ε)) ∧
      ∀ t ∈ Ioo (t₀ - 2 * ε) (t₀ + 2 * ε), Qn z (f t (z t)) t := by
  let A : ℝ × E → ℝ × E := fun w ↦ (1, f w.1 w.2)
  have hA : Qz ℝ 1 A (t₀, z₀) :=
    (contDiffAt_const.prodMk ((hf _ ⟨ht₀, hz₀⟩).contDiffAt
      ((hU.prod hV).mem_nhds ⟨ht₀, hz₀⟩))).of_le (by simp)
  obtain ⟨γ, hγ₀, d, hd, hγd⟩ :=
    hA.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have qcA (r : ℝ) (hr : r ∈ Ioo (t₀ - d) (t₀ + d)) :
      Qn (fun t ↦ (γ t).1) 1 r := by
    exact (hγd r hr).fst
  have hγt (t : ℝ) (ht : t ∈ Ioo (t₀ - d) (t₀ + d)) : (γ t).1 = t := by
    have heq : EqOn (fun r ↦ (γ r).1) (fun r ↦ r) (Ioo (t₀ - d) (t₀ + d)) := by
      apply isOpen_Ioo.eqOn_of_deriv_eq (x := t₀) isPreconnected_Ioo
        (fun r hr ↦ (qcA r hr).differentiableAt.differentiableWithinAt)
        differentiableOn_id
      · intro r hr
        rw [(qcA r hr).deriv, deriv_id]
      · exact ⟨by linarith, by linarith⟩
      · exact congrArg Prod.fst hγ₀
    exact heq ht
  have hγc : ContinuousAt γ t₀ :=
    (hγd t₀ ⟨by linarith, by linarith⟩).continuousAt
  have iJ : ∀ᶠ t in 𝓝 t₀, γ t ∈ U ×ˢ V := by
    apply hγc (hU.prod hV |>.mem_nhds ?_)
    rw [hγ₀]
    exact ⟨ht₀, hz₀⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp iJ
  let e := min d r / 4
  have he : 0 < e := by dsimp only [e]; positivity
  have hsub : Icc (t₀ - 3 * e) (t₀ + 3 * e) ⊆ Ioo (t₀ - d) (t₀ + d) := by
    intro t ht
    have he' : 4 * e ≤ d := by dsimp only [e]; linarith [min_le_left d r]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmem (t : ℝ) (ht : t ∈ Icc (t₀ - 3 * e) (t₀ + 3 * e)) : γ t ∈ U ×ˢ V := by
    apply hball
    have he' : 4 * e ≤ r := by dsimp only [e]; linarith [min_le_right d r]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let z := fun t ↦ (γ t).2
  have hzd (t : ℝ) (ht : t ∈ Icc (t₀ - 3 * e) (t₀ + 3 * e)) :
      Qn z (f t (z t)) t := by
    have h := (hγd t (hsub ht)).snd
    change Qn z (f (γ t).1 (z t)) t at h
    rwa [hγt t (hsub ht)] at h
  have htime : Icc (t₀ - 3 * e) (t₀ + 3 * e) ⊆ U := by
    intro t ht
    simpa only [hγt t (hsub ht)] using (hmem t ht).1
  have htarget : MapsTo z (Icc (t₀ - 3 * e) (t₀ + 3 * e)) V :=
    fun t ht ↦ (hmem t ht).2
  have hzs : Qj ℝ ∞ z (Icc (t₀ - 3 * e) (t₀ + 3 * e)) :=
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤)
      (hf.mono (prod_mono htime subset_rfl))
      (fun t ht ↦ (hzd t ht).hasDerivWithinAt) htarget
  have cQ : Ioo (t₀ - 2 * e) (t₀ + 2 * e) ⊆ Icc (t₀ - 3 * e) (t₀ + 3 * e) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨e, he, z, congrArg Prod.snd hγ₀, cQ.trans htime,
    htarget.mono_left cQ, hzs.mono cQ, fun t ht ↦ hzd t (cQ ht)⟩
theorem yYI (f : ℝ → E → E) {z w : ℝ → E} {t₀ : ℝ}
    (hf : Qz ℝ 1 (Function.uncurry f) (t₀, z t₀))
    (hz : ∀ᶠ t in 𝓝 t₀, Qn z (f t (z t)) t)
    (hw : ∀ᶠ t in 𝓝 t₀, Qn w (f t (w t)) t)
    (heq : z t₀ = w t₀) : z =ᶠ[𝓝 t₀] w := by
  obtain ⟨K, S, hS, zO⟩ := hf.exists_lipschitzOnWith
  have hzc : ContinuousAt z t₀ := (hz.self_of_nhds).continuousAt
  have hwc : ContinuousAt w t₀ := (hw.self_of_nhds).continuousAt
  have hzS : ∀ᶠ t in 𝓝 t₀, (t, z t) ∈ S :=
    (continuousAt_id.prodMk hzc) hS
  have hwS : ∀ᶠ t in 𝓝 t₀, (t, w t) ∈ S := by
    apply (continuousAt_id.prodMk hwc)
    simpa only [heq, id_eq] using hS
  apply ODE_solution_unique_of_eventually (K := K) (s := fun t ↦ {y | (t, y) ∈ S})
    (Filter.Eventually.of_forall (fun t ↦ ?_)) (hz.and hzS) (hw.and hwS) heq
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy y' hy'
  simpa only [Function.uncurry_apply_pair, Prod.dist_eq, dist_self,
    max_eq_right dist_nonneg] using zO.dist_le_mul (x := (t, y)) (y := (t, y')) hy hy'
end yYP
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
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
noncomputable local instance afpr :
    Qg (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afps :
    Qq ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance afpt :
    Qg (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afpu :
    Qq ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option maxHeartbeats 1000000 in
theorem qbp {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (x : M) {a b : ℝ}
    (hab : a < b) (u d : ℝ → Qa ℝ (Fin n))
    (hu : Qi u (Icc a b))
    (hud : ∀ s ∈ Ioo a b, Qn u (d s) s)
    (hd : MemLp d 2 (volume.restrict (Icc a b)))
    (htarget : MapsTo u (Icc a b) (extChartAt (𝓡 n) x).target)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (boN : ∀ s ∈ Ioo a b,
      Qn (fun r ↦ aGl F T x (r, u r) (d r))
        (aQC
          (auF (Icc a b) (extChartAt (𝓡 n) x).target
            (ac9 F T x) (s, u s))
          (auF (Icc a b) (extChartAt (𝓡 n) x).target
            (ay9 F T x) (s, u s)) (d s)) s) :
    ∃ aGI : ℝ → Qa ℝ (Fin n),
      Qj ℝ ∞ (fun s ↦ (u s, aGI s)) (Icc a b) ∧
      EqOn aGI (fun s ↦ aGl F T x (s, u s) (d s)) (Ioo a b) ∧
      ∀ s ∈ Icc a b, Qp (fun r ↦ (u r, aGI r))
        (aSd F T x (Icc a b) s (u s, aGI s)) (Icc a b) s := by
  let G := fun s ↦ ac9 F T x (s, u s)
  let DG := fun s ↦ auF (Icc a b) (extChartAt (𝓡 n) x).target
    (ac9 F T x) (s, u s)
  let DV := fun s ↦ auF (Icc a b) (extChartAt (𝓡 n) x).target
    (ay9 F T x) (s, u s)
  let A := fun s ↦ aGl F T x (s, u s)
  let B := fun s ↦ Ring.inverse (A s)
  let P := fun s ↦ A s (d s)
  let Q := fun s ↦ aQC (DG s) (DV s) (d s)
  have hpair : Qi (fun s ↦ (s, u s)) (Icc a b) :=
    continuousOn_id.prodMk hu
  have hmap : MapsTo (fun s ↦ (s, u s)) (Icc a b)
      (Icc a b ×ˢ (extChartAt (𝓡 n) x).target) :=
    fun s hs ↦ ⟨hs, htarget hs⟩
  have hU := isOpen_extChartAt_target (I := 𝓡 n) x
  have hG : Qi G (Icc a b) :=
    (btE F T x htime).continuousOn.comp hpair hmap
  have hDG : Qi DG (Icc a b) :=
    (btF (uniqueDiffOn_Icc hab) hU _
      (btE F T x htime)).continuousOn.comp hpair hmap
  have hDV : Qi DV (Icc a b) :=
    (btF (uniqueDiffOn_Icc hab) hU _
      (cRW F jo T x htime)).continuousOn.comp hpair hmap
  have hB : Qi B (Icc a b) :=
    (j1K F T x htime).continuousOn.comp hpair hmap
  have hinv (s : ℝ) (hs : s ∈ Icc a b) (v : Qa ℝ (Fin n)) :
      B s (A s v) = v :=
    cyC _ (dbL F T x (htarget hs)) v
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hDG
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hDV
  let C := |C₀| + |C₁| + |C₂|
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hbound : ∀ s ∈ Icc a b, ‖G s‖ ≤ C ∧ ‖DG s‖ ≤ C ∧ ‖DV s‖ ≤ C := by
    intro s hs
    have h₀ := hC₀ s hs
    have h₁ := hC₁ s hs
    have h₂ := hC₂ s hs
    dsimp only [C]
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [le_abs_self C₀, le_abs_self C₁, le_abs_self C₂,
        abs_nonneg C₀, abs_nonneg C₁, abs_nonneg C₂]
  have hQ : IntervalIntegrable Q volume a b :=
    (eQV hab.le hC d hd G DG DV hG hDG hDV hbound).2
  obtain ⟨c, q, aGI, lvW, hq, hPc, hqc, aQg, hqeq, _, jFO, _⟩ :=
    lvX hab u d P Q hu hud hd A B hB hinv
      (fun _ _ ↦ rfl) hQ boN
  let cud := fun s ↦ aQC (DG s) (DV s) (q s)
  have ii6 : Qi cud (Icc a b) :=
    fQt hDG hDV hqc
  have aoW : EqOn cud Q (Ioo a b) := by
    intro s hs
    dsimp only [cud, Q]
    rw [hqeq hs]
  have jFP (s : ℝ) (hs : s ∈ Icc a b) :
      Qp aGI (cud s) (Icc a b) s := by
    rw [show aGI = (fun r ↦ c + ∫ t in a..r, Q t) from funext lvW]
    exact lvY hab c Q cud aoW ii6 s hs
  have iif (s : ℝ) :
      Ring.inverse (aGl F T x (s, u s)) (aGI s) = q s :=
    (hq s).symm
  have zW (s : ℝ) (hs : s ∈ Icc a b) :
      Qp (fun r ↦ (u r, aGI r))
        (aSd F T x (Icc a b) s (u s, aGI s)) (Icc a b) s := by
    simpa only [aSd, iif s, cud, DG, DV] using
      (jFO s hs).prodMk (jFP s hs)
  have iD0 : MapsTo (fun s ↦ (u s, aGI s)) (Icc a b)
      ((extChartAt (𝓡 n) x).target ×ˢ univ) :=
    fun s hs ↦ ⟨htarget hs, mem_univ _⟩
  have hsmooth := ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤)
    (eQW F jo T x (uniqueDiffOn_Icc hab) htime)
      zW iD0
  exact ⟨aGI, hsmooth, aQg, zW⟩
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
section Derivative
variable {E : Type*} [Qg E] [Qq ℝ E]
noncomputable local instance afpv : Qg (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afpw : Qq ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance afpx : Qg (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afpy : Qq ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem lwC (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    {C : Set ℝ} {Ω : Set (ℝ × E)} {u v : ℝ → E} {s : ℝ} {q a : E}
    {dG : (ℝ × E) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (hG : HasFDerivWithinAt G dG Ω (s, u s))
    (hu : Qp u q C s) (hv : Qp v a C s)
    (hmap : MapsTo (fun r ↦ (r, u r)) C Ω) (z : E) :
    Qp (fun r ↦ G (r, u r) (v r) z)
      (dG (1, 0) (v s) z + dG (0, q) (v s) z + G (s, u s) a z) C s := by
  have h := (((hG.comp_hasDerivWithinAt s
    (HasDerivWithinAt.prodMk (hasDerivWithinAt_id s C) hu) hmap).clm_apply hv).clm_apply
      (hasDerivWithinAt_const s C z))
  have hsplit : ((1 : ℝ), q) = (1, 0) + (0, q) := by ext <;> simp
  simpa only [Function.comp_def, id_eq, hsplit, map_add, add_apply,
    map_zero, add_zero, add_assoc] using h
end Derivative
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
noncomputable local instance afpz : Qg (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afpA : Qq ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance afpB :
    Qg (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afpC :
    Qq ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option maxHeartbeats 800000 in
theorem mhQ {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) {t : ℝ} (ht : t ∈ J) (y : M) :
    Qv (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (F.connection t).aF y := by
  rw [← contMDiffWithinAt_univ]
  have hi : Qy (𝓡 n) ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞
      (fun z : M ↦ (t, z)) univ y := contMDiffWithinAt_const.prodMk contMDiffWithinAt_id
  exact ((jo.azp n M J F) (t, y) ⟨ht, mem_univ y⟩).comp y hi
    (fun z _ ↦ ⟨ht, mem_univ z⟩)
set_option maxHeartbeats 800000 in
theorem f1n {J C : Set ℝ} (F : bY n M J)
    (T : ℝ) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (z v w : Qa ℝ (Fin n)) :
    auF C (extChartAt (𝓡 n) x).target (ac9 F T x)
        (s, extChartAt (𝓡 n) x y) z v w =
      mvfderiv (𝓡 n) (fun p ↦ (F.metric (T - s ^ 2)).inner p
        (oX x v p) (oX x w p)) y (oX x z y) := by
  let e := extChartAt (𝓡 n) x
  have hy' : y ∈ e.source := by simpa only [e, extChartAt_source] using hy
  have htarget : e y ∈ e.target := e.map_source hy'
  have hd := bdT (isOpen_extChartAt_target (I := 𝓡 n) x) _
    (btE F T x htime) hs htarget
  have heval := (hd.clm_apply (hasFDerivAt_const v (e y))).clm_apply
    (hasFDerivAt_const w (e y))
  have eea := congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] ℝ ↦ A z) heval.fderiv
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at eea
  let f : M → ℝ := fun p ↦ (F.metric (T - s ^ 2)).inner p
    (oX x v p) (oX x w p)
  have heq : (fun q ↦ ac9 F T x (s, q) v w) =ᶠ[𝓝 (e y)] f ∘ e.symm := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds htarget] with q hq
    have hq' : e.symm q ∈ (chartAt (Qa ℝ (Fin n)) x).source := by
      simpa only [e, extChartAt_source] using e.map_target hq
    exact cCW (F.metric (T - s ^ 2)) hq' v w
  calc
    _ = fderiv ℝ (fun q ↦ ac9 F T x (s, q) v w) (e y) z := eea.symm
    _ = fderiv ℝ (f ∘ e.symm) (e y) z :=
      congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] ℝ ↦ A z) (heq.fderiv_eq (𝕜 := ℝ))
    _ = _ := dGg hy f
      ((iD1 _ hy v w).mdifferentiableAt (by simp)) z
set_option maxHeartbeats 800000 in
theorem jFG {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (w : Qa ℝ (Fin n)) :
    auF C (extChartAt (𝓡 n) x).target (ay9 F T x)
        (s, extChartAt (𝓡 n) x y) w =
      2 * s ^ 2 * mvfderiv (𝓡 n) (F.connection (T - s ^ 2)).aF y
        (oX x w y) := by
  let e := extChartAt (𝓡 n) x
  let f := (F.connection (T - s ^ 2)).aF
  have hy' : y ∈ e.source := by simpa only [e, extChartAt_source] using hy
  have htarget : e y ∈ e.target := e.map_source hy'
  have hf : Qv (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f y :=
    mhQ F jo (htime s hs) y
  have hinv : Qv (𝓡 n) (𝓡 n) ∞ e.symm (e y) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x _ htarget).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds htarget)
  have hf' : Qv (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f (e.symm (e y)) := by
    rwa [e.left_inv hy']
  have hc : DifferentiableAt ℝ (f ∘ e.symm) (e y) :=
    (hf'.comp (e y) hinv).contDiffAt.differentiableAt (by simp)
  have hd := bdT (isOpen_extChartAt_target (I := 𝓡 n) x) _
    (cRW F jo T x htime) hs htarget
  have heq := hd.unique (hc.hasFDerivAt.const_mul (2 * s ^ 2))
  have h := congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] ℝ ↦ A w) heq
  calc
    _ = 2 * s ^ 2 * fderiv ℝ (f ∘ e.symm) (e y) w := by
      simpa only [smul_apply, smul_eq_mul] using h
    _ = _ := congrArg (fun a : ℝ ↦ 2 * s ^ 2 * a)
      (dGg hy f (hf.mdifferentiableAt (by simp)) w)
theorem lwB {J C : Set ℝ} (F : bY n M J)
    (T : ℝ) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (v w : Qa ℝ (Fin n)) :
    (F.metric (T - s ^ 2)).inner y
      ((F.connection (T - s ^ 2)).connection (oX x v) y (oX x v y))
      (oX x w y) =
      auF C (extChartAt (𝓡 n) x).target (ac9 F T x)
          (s, extChartAt (𝓡 n) x y) v v w -
        auF C (extChartAt (𝓡 n) x).target (ac9 F T x)
          (s, extChartAt (𝓡 n) x y) w v v / 2 := by
  rw [f1n F T htime hy hs,
    f1n F T htime hy hs,
    qbs _ _ hy]
  ring
theorem qbt {J C : Set ℝ} (F : bY n M J)
    (T : ℝ) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (v w : Qa ℝ (Fin n)) :
    Qp (fun r ↦ ac9 F T x (r, extChartAt (𝓡 n) x y) v w)
      (4 * s * (F.connection (T - s ^ 2)).e4 y (oX x v y) (oX x w y)) C s := by
  have heq : (fun r ↦ ac9 F T x (r, extChartAt (𝓡 n) x y) v w) =
      (fun r ↦ (F.metric (T - r ^ 2)).inner y (oX x v y) (oX x w y)) :=
    funext (fun r ↦ a5H F T hy r v w)
  rw [heq]
  have aoC := F.equation (T - s ^ 2) (htime s hs) y (oX x v y) (oX x w y)
  have yWf : Qn (fun r : ℝ ↦ T - r ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub T
  convert aoC.comp s yWf.hasDerivWithinAt htime using 1 <;> first | rfl | ring
set_option maxHeartbeats 800000 in
theorem yWg {J C : Set ℝ} (F : bY n M J)
    (T : ℝ) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (hCs : UniqueDiffWithinAt ℝ C s)
    {u : ℝ → Qa ℝ (Fin n)} {q a : Qa ℝ (Fin n)}
    (hu : Qn u q s) (hq : Qn (deriv u) a s)
    (hus : u s = extChartAt (𝓡 n) x y)
    (hmap : MapsTo u C (extChartAt (𝓡 n) x).target) (w : Qa ℝ (Fin n)) :
    Qp (fun r ↦ ac9 F T x (r, u r) (deriv u r) w)
      (4 * s * (F.connection (T - s ^ 2)).e4 y (oX x q y) (oX x w y) +
        auF C (extChartAt (𝓡 n) x).target (ac9 F T x)
          (s, extChartAt (𝓡 n) x y) q q w +
        ac9 F T x (s, extChartAt (𝓡 n) x y) a w) C s := by
  have hdG := (((btE F T x htime)
    (s, u s) ⟨hs, hmap hs⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  let dG := fderivWithin ℝ (ac9 F T x)
    (C ×ˢ (extChartAt (𝓡 n) x).target) (s, u s)
  have aak := lwC (ac9 F T x) hdG
    hu.hasDerivWithinAt hq.hasDerivWithinAt (fun r hr ↦ ⟨hr, hmap hr⟩) w
  have aI4 : Qp (fun r ↦ ac9 F T x (r, u s) q w)
      (dG (1, 0) q w) C s := by
    have hi : Qp (fun r : ℝ ↦ (r, u s)) (1, 0) C s :=
      (hasDerivWithinAt_id s C).prodMk (hasDerivWithinAt_const s C (u s))
    have yWh : MapsTo (fun r : ℝ ↦ (r, u s)) C
        (C ×ˢ (extChartAt (𝓡 n) x).target) := fun r hr ↦ ⟨hr, hmap hs⟩
    have aBC : Qp (fun r ↦ ac9 F T x (r, u s))
        (dG (1, 0)) C s := hdG.comp_hasDerivWithinAt (f := fun r : ℝ ↦ (r, u s)) s hi yWh
    have h := ((aBC.clm_apply (hasDerivWithinAt_const s C q)).clm_apply
          (hasDerivWithinAt_const s C w))
    simpa only [Function.comp_def, id_eq, map_zero, add_zero, add_apply] using h
  have nT := qbt F T htime hy hs q w
  rw [← hus] at nT
  have heq := (aI4.derivWithin hCs).symm.trans (nT.derivWithin hCs)
  have oD : dG (0, q) q w = auF C (extChartAt (𝓡 n) x).target
      (ac9 F T x) (s, u s) q q w := rfl
  change Qp (fun r ↦ ac9 F T x (r, u r) (deriv u r) w)
    (dG (1, 0) (deriv u s) w + dG (0, q) (deriv u s) w +
      ac9 F T x (s, u s) a w) C s at aak
  rw [hu.deriv, heq, oD] at aak
  simpa only [hus] using aak
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [ed5 : Qb M]
  [ed6 : Qe (Qa ℝ (Fin n)) M]
  [ed7 : Qf (𝓡 n) ∞ M] [ed8 : Qx M] [mT3 : T3Space M]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem qa8 {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (jo : kD.{u})
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (hτ₂ : τ₂ ≤ iE) (p : adA F T τ₁ τ₂)
    (hp : aEx F T τ₁ τ₂ p) : ccp F T τ₁ τ₂ p := by
  letI : MetricSpace M := byY (F.metric T)
  let α := aB2 p.curve
  have hloc : ∀ s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂), ∃ U : Set ℝ,
      IsOpen U ∧ s ∈ U ∧ U ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂) ∧
      ∃ E : agB U α (acy (n := n) α U),
        ∀ r ∈ U, aTN F T α U E r := by
    intro s hs
    obtain ⟨a, b, x, w, hAa, has, hsb, hbB, hsrc, hw, hmin⟩ :=
      @yV7 n M ed5 ed6 ed7 ed8 mT3
        J F T iE τ₁ τ₂ s jo ko acn hτ₂ p hp hs
    have hsub : Icc a b ⊆ Icc (Real.sqrt τ₁) (Real.sqrt τ₂) :=
      Icc_subset_Icc hAa.le hbB.le
    have htime (r : ℝ) (hr : r ∈ Icc a b) : T - r ^ 2 ∈ interior J :=
      eyZ ko p.nonnegative p.ordered hτ₂
        ⟨hAa.trans_le hr.1, hr.2.trans_lt hbB⟩
    obtain ⟨hsm, gpX⟩ := j1J F jo T (has.trans hsb) x α
      ((cug p).mono hsub) hsrc htime w hw hmin
    let e := extChartAt (𝓡 n) x
    have aG9 : MapsTo α (Icc a b) e.source := by
      simpa only [e, extChartAt_source] using hsrc
    have htarget : MapsTo (e ∘ α) (Icc a b) e.target :=
      fun r hr ↦ e.map_source (aG9 hr)
    have hcomp := (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).comp hsm.contMDiffOn htarget
    have yV8 : Qm (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α (Icc a b) :=
      hcomp.congr (fun r hr ↦ (e.left_inv (aG9 hr)).symm)
    have hα := yV8.mono Ioo_subset_Icc_self
    have ijS := hsrc.mono_left Ioo_subset_Icc_self
    refine ⟨Ioo a b, isOpen_Ioo, ⟨has, hsb⟩, Ioo_subset_Ioo hAa.le hbB.le,
      cKy isOpen_Ioo x α hα ijS, ?_⟩
    intro r hr
    exact mhM F jo T isOpen_Ioo x α hα ijS hr
      (htime r (Ioo_subset_Icc_self hr)) (gpX r hr)
  obtain ⟨E, heq⟩ := qbn F T isOpen_Ioo α hloc
  exact qbo jo p E heq
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem iD7 {a b : ℝ} (hab : a < b)
    (x : M) (α : ℝ → M) (hα : Qm (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α (Icc a b))
    (hsrc : MapsTo α (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source) :
    ∃ (β : ℝ → M) (U : Set ℝ), IsOpen U ∧ Icc a b ⊆ U ∧
      Qm (𝓘(ℝ, ℝ)) (𝓡 n) ∞ β U ∧ EqOn β α (Icc a b) := by
  let e := extChartAt (𝓡 n) x
  have hu : Qj ℝ ∞ (e ∘ α) (Icc a b) := dGe x α hα hsrc
  obtain ⟨v, hv, hvα⟩ := fic hab (e ∘ α) hu
  let U := v ⁻¹' e.target
  have hU : IsOpen U := (isOpen_extChartAt_target (I := 𝓡 n) x).preimage hv.continuous
  have aG9 : MapsTo α (Icc a b) e.source := by simpa only [e, extChartAt_source] using hsrc
  have hsub : Icc a b ⊆ U := by
    intro s hs
    change v s ∈ e.target
    rw [hvα hs]
    exact e.map_source (aG9 hs)
  refine ⟨e.symm ∘ v, U, hU, hsub, ?_, ?_⟩
  · exact (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).comp hv.contMDiff.contMDiffOn
      (fun s hs ↦ hs)
  · intro s hs
    change e.symm (v s) = α s
    rw [hvα hs]
    exact e.left_inv (aG9 hs)
theorem j1O {a b : ℝ} (hab : a < b) (α : ℝ → M)
    (hα : Qi α (Icc a b)) :
    ∃ c d : ℝ, a < c ∧ c < b ∧ a < d ∧ d < b ∧
      MapsTo α (Icc a c) (chartAt (Qa ℝ (Fin n)) (α a)).source ∧
      MapsTo α (Icc d b) (chartAt (Qa ℝ (Fin n)) (α b)).source := by
  let f : Icc a b → M := fun s ↦ α s
  have hf : Qu f := continuousOn_iff_continuous_domRestrict.mp hα
  let γ := f ∘ projIcc a b hab.le
  have hγ : Qu γ := hf.comp continuous_projIcc
  have hγα : EqOn γ α (Icc a b) := by
    intro s hs
    simp only [γ, Function.comp_apply, projIcc_of_mem hab.le hs, f]
  have hleft : γ ⁻¹' (chartAt (Qa ℝ (Fin n)) (α a)).source ∈ 𝓝 a := by
    apply hγ.continuousAt.preimage_mem_nhds
    apply (chartAt (Qa ℝ (Fin n)) (α a)).open_source.mem_nhds
    rw [hγα ⟨le_rfl, hab.le⟩]
    exact mem_chart_source _ _
  have hright : γ ⁻¹' (chartAt (Qa ℝ (Fin n)) (α b)).source ∈ 𝓝 b := by
    apply hγ.continuousAt.preimage_mem_nhds
    apply (chartAt (Qa ℝ (Fin n)) (α b)).open_source.mem_nhds
    rw [hγα ⟨hab.le, le_rfl⟩]
    exact mem_chart_source _ _
  obtain ⟨l, r, ⟨hla, har⟩, hL⟩ := mem_nhds_iff_exists_Ioo_subset.mp hleft
  obtain ⟨l', r', ⟨hlb, hbr⟩, hR⟩ := mem_nhds_iff_exists_Ioo_subset.mp hright
  obtain ⟨c, hac, hcm⟩ := exists_between (lt_min hab har)
  obtain ⟨d, hmd, hdb⟩ := exists_between (max_lt hab hlb)
  have hcb := hcm.trans_le (min_le_left b r)
  have had := (le_max_left a l').trans_lt hmd
  refine ⟨c, d, hac, hcb, had, hdb, ?_, ?_⟩
  · intro s hs
    have h := hL ⟨hla.trans_le hs.1, hs.2.trans_lt (hcm.trans_le (min_le_right b r))⟩
    change γ s ∈ (chartAt (Qa ℝ (Fin n)) (α a)).source at h
    rwa [hγα ⟨hs.1, hs.2.trans hcb.le⟩] at h
  · intro s hs
    have h := hR ⟨((le_max_right a l').trans_lt hmd).trans_le hs.1, hs.2.trans_lt hbr⟩
    change γ s ∈ (chartAt (Qa ℝ (Fin n)) (α b)).source at h
    rwa [hγα ⟨had.le.trans hs.1, hs.2⟩] at h
set_option maxHeartbeats 800000 in
theorem j1P {a b : ℝ} (hab : a < b)
    (α : ℝ → M) (hα : Qm (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α (Icc a b)) :
    ∃ (β : ℝ → M) (U : Set ℝ), IsOpen U ∧ Icc a b ⊆ U ∧
      Qm (𝓘(ℝ, ℝ)) (𝓡 n) ∞ β U ∧ EqOn β α (Icc a b) := by
  classical
  obtain ⟨c, d, hac, hcb, had, hdb, mhW, mhX⟩ :=
    j1O (n := n) hab α hα.continuousOn
  obtain ⟨L, UL, hUL, cqG, hL, iD9⟩ := iD7 hac (α a) α
    (hα.mono (Icc_subset_Icc le_rfl hcb.le)) mhW
  obtain ⟨R, UR, hUR, bZt, hR, iEa⟩ := iD7 hdb (α b) α
    (hα.mono (Icc_subset_Icc had.le le_rfl)) mhX
  let β : ℝ → M := fun s ↦ if s ≤ a then L s else if b ≤ s then R s else α s
  let U := ((Iio c ∩ UL) ∪ Ioo a b) ∪ (Ioi d ∩ UR)
  have hβL : EqOn β L (Iio c) := by
    intro s hs
    dsimp only [β]
    split_ifs with hsa hbs
    · rfl
    · exact False.elim ((lt_of_lt_of_le hs hcb.le).not_ge hbs)
    · exact (iD9 ⟨(lt_of_not_ge hsa).le, hs.le⟩).symm
  have hβR : EqOn β R (Ioi d) := by
    intro s hs
    have has : a < s := had.trans hs
    dsimp only [β]
    rw [if_neg has.not_ge]
    split_ifs with hbs
    · rfl
    · exact (iEa ⟨hs.le, (lt_of_not_ge hbs).le⟩).symm
  have hβα : EqOn β α (Ioo a b) := by
    intro s hs
    simp only [β, if_neg hs.1.not_ge, if_neg hs.2.not_ge]
  refine ⟨β, U, ((isOpen_Iio.inter hUL).union isOpen_Ioo).union
    (isOpen_Ioi.inter hUR), ?_, ?_, ?_⟩
  · intro s hs
    rcases eq_or_lt_of_le hs.1 with hsa | has
    · subst s
      exact Or.inl (Or.inl ⟨hac, cqG ⟨le_rfl, hac.le⟩⟩)
    · rcases eq_or_lt_of_le hs.2 with hsb | hsb
      · subst s
        exact Or.inr ⟨hdb, bZt ⟨hdb.le, le_rfl⟩⟩
      · exact Or.inl (Or.inr ⟨has, hsb⟩)
  · intro s hs
    rcases hs with (hs | hs) | hs
    · exact (((hL s hs.2).contMDiffAt (hUL.mem_nhds hs.2)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_Iio.mem_nhds hs.1) hβL)).contMDiffWithinAt
    · exact (((hα s (Ioo_subset_Icc_self hs)).contMDiffAt (Icc_mem_nhds hs.1 hs.2)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) hβα)).contMDiffWithinAt
    · exact (((hR s hs.2).contMDiffAt (hUR.mem_nhds hs.2)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs.1) hβR)).contMDiffWithinAt
  · intro s hs
    rcases eq_or_lt_of_le hs.1 with hsa | has
    · subst s
      exact (hβL hac).trans (iD9 ⟨le_rfl, hac.le⟩)
    · rcases eq_or_lt_of_le hs.2 with hsb | hsb
      · subst s
        exact (hβR hdb).trans (iEa ⟨hdb.le, le_rfl⟩)
      · exact hβα ⟨has, hsb⟩
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
namespace PoincareMT.acL
section yXH
variable {E H : Type*} [Qg E] [Qq ℝ E]
  [Qg H] [Qq ℝ H]
def aYK (C : Set ℝ) (U : Set E) (f : ℝ × E → H)
    (z : ℝ × E) : H := fderivWithin ℝ f (C ×ˢ U) z (1, 0)
theorem dOY {C : Set ℝ} {U : Set E}
    (hC : UniqueDiffOn ℝ C) (hU : IsOpen U) (f : ℝ × E → H)
    (hf : Qj ℝ ∞ f (C ×ˢ U)) :
    Qj ℝ ∞ (aYK C U f) (C ×ˢ U) :=
  (hf.fderivWithin (hC.prod hU.uniqueDiffOn) (by simp)).clm_apply contDiffOn_const
theorem dzp {C : Set ℝ} {U : Set E}
    (f : ℝ × E → H) (hf : Qj ℝ ∞ f (C ×ˢ U))
    {s : ℝ} {x : E} (hs : s ∈ C) (hx : x ∈ U) :
    Qp (fun r ↦ f (r, x)) (aYK C U f (s, x)) C s := by
  have hd := ((hf (s, x) ⟨hs, hx⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hi : Qp (fun r : ℝ ↦ (r, x)) (1, 0) C s :=
    (hasDerivWithinAt_id s C).prodMk (hasDerivWithinAt_const s C x)
  have hm : MapsTo (fun r : ℝ ↦ (r, x)) C (C ×ˢ U) := fun r hr ↦ ⟨hr, hx⟩
  exact hd.comp_hasDerivWithinAt s hi hm
theorem jFT {C : Set ℝ} {U : Set E}
    (hC : UniqueDiffOn ℝ C) (hU : IsOpen U) (f : ℝ × E → H)
    (hf : Qj ℝ ∞ f (C ×ˢ U)) {z : ℝ × E} (hz : z ∈ C ×ˢ U)
    (bxJ : z ∈ closure (interior (C ×ˢ U))) (v : E) :
    aYK C U (auF C U f) z v =
      auF C U (aYK C U f) z v := by
  let Ω := C ×ˢ U
  have hΩ : UniqueDiffOn ℝ Ω := hC.prod hU.uniqueDiffOn
  have hD := (((hf.fderivWithin hΩ (m := ∞) (by simp)) z hz).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have hsp := hD.clm_comp (hasFDerivWithinAt_const (ContinuousLinearMap.inr ℝ ℝ E) z Ω)
  have ht := hD.clm_apply (hasFDerivWithinAt_const ((1 : ℝ), (0 : E)) z Ω)
  have qb9 := hsp.fderivWithin (hΩ z hz)
  have cZp := ht.fderivWithin (hΩ z hz)
  change fderivWithin ℝ (auF C U f) Ω z = _ at qb9
  change fderivWithin ℝ (aYK C U f) Ω z = _ at cZp
  have htwo : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    change (↑(2 : ℕ∞) : ℕ∞ω) ≤ ↑(⊤ : ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  have hsym := (hf z hz).isSymmSndFDerivWithinAt htwo hΩ bxJ hz
  change fderivWithin ℝ (auF C U f) Ω z (1, 0) v =
    fderivWithin ℝ (aYK C U f) Ω z (0, v)
  rw [qb9, cZp]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.comp_zero, map_zero, zero_add, add_zero,
    ContinuousLinearMap.flip_apply]
  exact hsym (1, 0) (0, v)
theorem fim {a b s : ℝ} (hab : a < b)
    {U : Set E} (hU : IsOpen U) {x : E} (hs : s ∈ Icc a b) (hx : x ∈ U) :
    (s, x) ∈ closure (interior (Icc a b ×ˢ U)) := by
  rw [interior_prod_eq, interior_Icc, hU.interior_eq, closure_prod_eq,
    closure_Ioo hab.ne]
  exact ⟨hs, subset_closure hx⟩
end yXH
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
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
set_option maxHeartbeats 1000000 in
theorem miJ
    (g : RiemannianMetric n M) {C : Set ℝ} {α : ℝ → M}
    {Y : ∀ r, Qd (𝓡 n) (α r)}
    (E : agB C α Y) {s : ℝ} {y : M}
    (hE : (s, y) ∈ E.domain) (W : ∀ x : M, Qd (𝓡 n) x)
    (hW : Qv (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) x (W x)) y) :
    Qv ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M ↦ g.inner z.2 (E.extension z.1 z.2) (W z.2)) (s, y) := by
  have d7 : Qv ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      ((𝓡 n).prod (𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ))) ∞
      (fun z : ℝ × M ↦ Bundle.TotalSpace.mk'
        (E := fun p : M ↦ Qd (𝓡 n) p →L[ℝ] Qd (𝓡 n) p →L[ℝ] ℝ)
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
        z.2 (g.inner z.2)) (s, y) :=
    g.contMDiff.contMDiffAt.comp (s, y)
      (show ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) ∞
        (Prod.snd : ℝ × M → M) (s, y) from contMDiffAt_snd)
  have aaL := (E.smooth (s, y) hE).contMDiffAt (E.acq.mem_nhds hE)
  have af3 := hW.comp (s, y)
    (show ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) ∞
      (Prod.snd : ℝ × M → M) (s, y) from contMDiffAt_snd)
  have h : Qv ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞
      (fun z : ℝ × M ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) z.2
        (g.inner z.2 (E.extension z.1 z.2) (W z.2))) (s, y) := by
    apply ContMDiffAt.clm_bundle_apply₂
      (F₁ := Qa ℝ (Fin n)) (F₂ := Qa ℝ (Fin n))
    · exact d7
    · exact aaL
    · exact af3
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
    using (Bundle.contMDiffAt_totalSpace.mp h).2
set_option maxHeartbeats 1000000 in
theorem iEz {J C : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) {α : ℝ → M}
    {Y : ∀ r, Qd (𝓡 n) (α r)}
    (E : agB C α Y) {s : ℝ} (hs : s ∈ C)
    (hC : UniqueDiffWithinAt ℝ C s)
    (hα : Qw (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    (W : ∀ x : M, Qd (𝓡 n) x)
    (hW : Qv (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) x (W x)) (α s)) :
    Qn (fun r ↦ (F.metric (time s)).inner (α r)
        (E.extension r (α r)) (W (α r)))
      ((F.metric (time s)).inner (α s)
          (ajM F time α Y C E s) (W (α s)) +
        (F.metric (time s)).inner (α s) (Y s)
          ((F.connection (time s)).connection W (α s)
            (acy (n := n) α C s))) s := by
  let g := F.metric (time s)
  let D := F.connection (time s)
  have abx : acy (n := n) α C s = jV (n := n) α s := by
    unfold acy jV
    rw [mfderivWithin_eq_mfderiv hC.uniqueMDiffWithinAt hα]
  have hEs := (deA E (E.arY s hs)).mdifferentiableAt
    (by simp)
  have oD : mvfderiv (𝓡 n)
      (fun x ↦ g.inner x (E.extension s x) (W x)) (α s) (jV (n := n) α s) =
      g.inner (α s) (D.connection (E.extension s) (α s) (jV (n := n) α s))
        (W (α s)) + g.inner (α s) (E.extension s (α s))
          (D.connection W (α s) (jV (n := n) α s)) := by
    letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have h := D.a7t.mvfderiv_inner_eq
      (FiberBundle.extend (Qa ℝ (Fin n)) (jV (n := n) α s))
      hEs (hW.mdifferentiableAt (by simp))
    change mvfderiv (𝓡 n) (fun x ↦ g.inner x (E.extension s x) (W x)) (α s)
        (FiberBundle.extend (Qa ℝ (Fin n)) (jV (n := n) α s) (α s)) =
      g.inner (α s) (D.connection (E.extension s) (α s)
        (FiberBundle.extend (Qa ℝ (Fin n)) (jV (n := n) α s) (α s)))
        (W (α s)) + g.inner (α s) (E.extension s (α s))
        (D.connection W (α s)
          (FiberBundle.extend (Qa ℝ (Fin n)) (jV (n := n) α s) (α s))) at h
    simpa only [FiberBundle.extend_apply_self] using h
  let : Qg (Qd (𝓡 n) (α s)) :=
    inferInstanceAs (Qg (Qa ℝ (Fin n)))
  let : Qq ℝ (Qd (𝓡 n) (α s)) :=
    inferInstanceAs (Qq ℝ (Qa ℝ (Fin n)))
  have htime : Qn (fun r ↦ g.inner (α s) (E.extension r (α s)) (W (α s)))
      (g.inner (α s) (deriv (fun r ↦ E.extension r (α s)) s) (W (α s))) s :=
    ((g.inner (α s)).flip (W (α s))).hasFDerivAt.comp_hasDerivAt s
      (dVR E (E.arY s hs)).hasDerivAt
  have h := f1p _
    ((miJ g E (E.arY s hs) W hW).mdifferentiableAt
      (by simp)) hα
  rw [htime.deriv, oD, ← abx, E.agrees s hs] at h
  convert h using 1
  simp only [ajM, map_add, ContinuousLinearMap.add_apply]
  ring
set_option maxHeartbeats 1000000 in
theorem dp5 {J C : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) {α : ℝ → M}
    {Y : ∀ r, Qd (𝓡 n) (α r)}
    (E₁ E₂ : agB C α Y) {s : ℝ} (hs : s ∈ C)
    (hC : UniqueDiffWithinAt ℝ C s)
    (hα : Qw (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    ajM F time α Y C E₁ s =
      ajM F time α Y C E₂ s := by
  let g := F.metric (time s)
  let v := ajM F time α Y C E₁ s -
    ajM F time α Y C E₂ s
  let W := FiberBundle.extend (Qa ℝ (Fin n)) v
  have hW : Qv (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) x (W x)) (α s) :=
    FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) v
  have h₁ := iEz F time E₁ hs hC hα W hW
  have h₂ := iEz F time E₂ hs hC hα W hW
  have h₁' := h₁.hasDerivWithinAt.congr_of_mem
    (show ∀ r ∈ C, g.inner (α r) (E₂.extension r (α r)) (W (α r)) =
        g.inner (α r) (E₁.extension r (α r)) (W (α r)) from by
      intro r hr
      rw [E₁.agrees r hr, E₂.agrees r hr]) hs
  have heq := (h₁'.derivWithin hC).symm.trans (h₂.hasDerivWithinAt.derivWithin hC)
  have fKW : W (α s) = v := FiberBundle.extend_apply_self _ _
  rw [fKW] at heq
  have hz : g.inner (α s) v v = 0 := by
    calc
      _ = g.inner (α s) (ajM F time α Y C E₁ s) v -
          g.inner (α s) (ajM F time α Y C E₂ s) v :=
        congrArg (fun L : Qd (𝓡 n) (α s) →L[ℝ] ℝ ↦ L v)
          ((g.inner (α s)).map_sub _ _)
      _ = 0 := by dsimp only [g]; linarith
  by_contra hne
  exact (ne_of_gt (g.pos (α s) v (sub_ne_zero.mpr hne))) hz
theorem miB (g : RiemannianMetric n M) (D : aO g)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (u v w : Qa ℝ (Fin n)) :
    g.inner y (D.connection (oX x v) y (oX x u y)) (oX x w y) =
      (mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x v p) (oX x w p)) y
          (oX x u y) +
        mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x u p) (oX x w p)) y
          (oX x v y) -
        mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x u p) (oX x v p)) y
          (oX x w y)) / 2 := by
  letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hd (z : Qa ℝ (Fin n)) :=
    ((aXO x z y hy).contMDiffAt
      ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy)).mdifferentiableAt
        (by simp)
  have hswap (a b : Qa ℝ (Fin n)) :
      D.connection (oX x b) y (oX x a y) =
        D.connection (oX x a) y (oX x b y) := by
    have h := D.connection.torsion_eq_zero_iff.mp D.aTg (hd a) (hd b)
    rw [dbP hy a b] at h
    exact sub_eq_zero.mp h
  have h₁ := D.a7t.mvfderiv_inner_eq (oX x u) (hd v) (hd w)
  have h₂ := D.a7t.mvfderiv_inner_eq (oX x v) (hd u) (hd w)
  have h₃ := D.a7t.mvfderiv_inner_eq (oX x w) (hd u) (hd v)
  change mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x v p) (oX x w p)) y
      (oX x u y) =
    g.inner y (D.connection (oX x v) y (oX x u y)) (oX x w y) +
      g.inner y (oX x v y) (D.connection (oX x w) y (oX x u y)) at h₁
  change mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x u p) (oX x w p)) y
      (oX x v y) =
    g.inner y (D.connection (oX x u) y (oX x v y)) (oX x w y) +
      g.inner y (oX x u y) (D.connection (oX x w) y (oX x v y)) at h₂
  change mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x u p) (oX x v p)) y
      (oX x w y) =
    g.inner y (D.connection (oX x u) y (oX x w y)) (oX x v y) +
      g.inner y (oX x u y) (D.connection (oX x v) y (oX x w y)) at h₃
  rw [hswap v u] at h₂
  rw [hswap w u, hswap w v,
    g.symm y (D.connection (oX x w) y (oX x u y)) (oX x v y)] at h₃
  linarith
end PoincareMT.acL
end
end
section
set_option autoImplicit true
namespace PoincareMT.acL
export PoincareMT.aaE.Variation.Geometry
  (bkj bCn gqW j1T mh6)
end PoincareMT.acL
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T3Space M] [Qx M] [Qh M] [Qo M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
omit [Qh M] [Qo M] in
theorem mj3
    (hL : an6 F T iE) (akk : aKl F T iE)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    Qu (cbp F T p τ) := by
  have hc : Qu (fun q : M ↦ aat F T p q τ) :=
    (eXw hL akk p).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨mem_univ _, hτ, hmax⟩)
  have heq : cbp F T p τ =
      (fun q ↦ Real.rpow τ (-(n : ℝ) / 2) * Real.exp (-aat F T p q τ)) := by
    funext q
    exact if_pos hτ
  rw [heq]
  exact continuous_const.mul (Real.continuous_exp.comp hc.neg)
theorem qeo
    (hL : an6 F T iE) (akk : aKl F T iE)
    (ko : Icc (T - iE) T ⊆ J) (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    (∫⁻ q, ENNReal.ofReal (cbp F T p τ q)
      ∂m7 (F.metric (T - τ))) =
      ∫⁻ x, ENNReal.ofReal (bUr G τ x) := by
  classical
  let S := (aym G τ).source
  have hS : MeasurableSet S := (aym G τ).open_source.measurableSet
  have hf : AEMeasurable (fun q ↦ ENNReal.ofReal (cbp F T p τ q))
      (m7 (F.metric (T - τ))) := (ENNReal.continuous_ofReal.comp
    (mj3 hL akk hτ hmax)).measurable.aemeasurable
  calc
    _ = ∫⁻ x in S, ENNReal.ofReal (deI G τ x) *
        ENNReal.ofReal (cbp F T p τ (aym G τ x)) :=
      qek hL akk ko G hτ hmax hf
    _ = ∫⁻ x in S, ENNReal.ofReal (bQo G τ x) := by
      apply setLIntegral_congr_fun hS
      intro x hx
      have hreg : (apY (F.metric T) p x, τ) ∈
          G.toapa.ahS := by
        simpa only [S, dGi, mem_ofPred_eq] using hx
      dsimp only
      rw [qel hL G x hreg,
        ENNReal.ofReal_mul gMA]
      exact mul_comm _ _
    _ = _ := by
      rw [← lintegral_indicator hS]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ S
      · simp only [bUr, S, indicator_of_mem hx]
      · simp only [bUr, S, indicator_of_notMem hx, ENNReal.ofReal_zero]
theorem j2t
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {τ : ℝ} (hτ : 0 < τ) (aaJ : τ < iE) :
    Integrable (cbp F T p τ) (m7 (F.metric (T - τ))) := by
  have hsource := f1T hL akk G hmax hT ko
    acn hτ aaJ
  have hc := mj3 (p := p) hL akk hτ aaJ
  refine ⟨hc.measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ ↦ gMA))).mpr ?_⟩
  rw [qeo hL akk ko G hτ aaJ]
  exact (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ (gMz G hτ))).mp hsource.hasFiniteIntegral
theorem iFd
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {τ : ℝ} (hτ : 0 < τ) (aaJ : τ < iE) :
    bjB F T p τ = ∫ x, bUr G τ x := by
  have htarget := j2t hL akk G hmax hT ko
    acn hτ aaJ
  have hsource := f1T hL akk G hmax hT ko
    acn hτ aaJ
  calc
    _ = ENNReal.toReal (∫⁻ q, ENNReal.ofReal (cbp F T p τ q)
        ∂m7 (F.metric (T - τ))) :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ ↦ gMA))
        htarget.aestronglyMeasurable
    _ = ENNReal.toReal (∫⁻ x, ENNReal.ofReal (bUr G τ x)) :=
      congrArg ENNReal.toReal
        (qeo hL akk ko G hτ aaJ)
    _ = _ := (integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (gMz G hτ)) hsource.aestronglyMeasurable).symm
end PoincareMT.abG
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qh M] [Qo M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qx M]
structure byO : Prop where
  dpJ :
    ∀ (n : ℕ) (N : Type u) [Qb N] [T2Space N]
      [SecondCountableTopology N]
      [Qe (Qa ℝ (Fin n)) N]
      [Qf (𝓡 n) ∞ N] [CompactSpace N],
      a6O n N
  curvature : kD.{u}
  cY1 : b6A.{u}
  dEa :
    ∀ {n : ℕ} {T' T : ℝ}, T' < 0 → 0 < T →
      ∀ H : axa n T' T,
        Nonempty (b17 H)
  m18 : lPs.{u} 3
  jQc :
    ∀ {N : Type u} [Qb N]
      [Qe (Qa ℝ (Fin 2)) N]
      [Qf (𝓡 2) ∞ N] [Qh N] [Qo N]
      [T2Space N] [T3Space N] [SecondCountableTopology N]
      [Qx N],
      lPr (M := N)
structure mmz
    (K : oz 3 M) : Prop where
  classify :
    ∀ S : afq K,
      ∃ L : awI S,
        fSi S L
structure lPt : Prop where
  classify : ∀ S : akq 3 M,
    Nonempty (qh2 S)
  lPn : ∀ K : oz 3 M,
    Nonempty (mmz K)
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xBB
    {F : kW.{u}} {C : l5.{u}}
    {origin scale c : ℝ} {U : Set C.carrier}
    (e : rJ F C origin scale (Ico 0 c) U)
    (hU : IsOpen U) (hc : 0 < c) (O : adG F)
    (htH : origin + c / scale < O.H)
    (hnot : origin + c / scale ∉ F.lG) :
    ∃ d : ℝ, c < d ∧ origin + d / scale < O.H ∧
      ∃ e' : rJ F C origin scale (Ico 0 d) U,
        ∀ s (hs : s ∈ Ico 0 c) (hs' : s ∈ Ico 0 d) x,
          e'.forward s hs' x = e.forward s hs x := by
  have horigin : origin ∈ F.vO := by
    simpa only [zero_div, add_zero] using
      e.afN (mem_image_of_mem _ (show (0 : ℝ) ∈ Ico 0 c from ⟨le_rfl, hc⟩))
  have nW : origin < origin + c / scale := lt_add_of_pos_right _ (div_pos hc e.iO)
  have htime : origin + c / scale ∈ F.vO :=
    O.adn ⟨(F.ao7 horigin).trans nW.le, htH⟩
  obtain ⟨a, b, h0a, hat, htb, hbH, hfree⟩ :=
    rH.gEE F htime nW htH hnot
  let clock : ℝ ≃o ℝ :=
    (OrderIso.divRight₀ scale e.iO).trans (OrderIso.addLeft origin)
  change a < clock c at hat
  change clock c < b at htb
  let r := clock.symm a
  let d := clock.symm b
  have hr0 : 0 < r := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [r, OrderIso.apply_symm_apply, clock, OrderIso.trans_apply,
      OrderIso.divRight₀_apply, OrderIso.addLeft_apply, zero_div, add_zero] using h0a
  have hrc : r < c := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [r, OrderIso.apply_symm_apply] using hat
  have hcd : c < d := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [d, OrderIso.apply_symm_apply] using htb
  have hdH : origin + d / scale < O.H := by
    change clock d < O.H
    simpa only [d, OrderIso.apply_symm_apply] using hbH
  have hJ : Ico (clock r) (clock d) ⊆ F.vO := by
    rw [show clock r = a from clock.apply_symm_apply a,
      show clock d = b from clock.apply_symm_apply b]
    intro s hs
    exact O.adn
      ⟨(F.ao7 horigin).trans (h0a.le.trans hs.1), hs.2.trans hbH⟩
  have hNo : Disjoint F.lG (Ioo (clock r) (clock d)) := by
    simpa only [r, d, OrderIso.apply_symm_apply] using hfree.mono_right Ioo_subset_Icc_self
  obtain ⟨e', same⟩ := rH.poi e hU hcd
    r ⟨hr0.le, hrc⟩ hJ hNo
  exact ⟨d, hcd, hdH, e', same⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.aKp
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem lVS (D : aO g) {f : M → ℝ}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => g.inner x (D.gradient f x) (D.gradient f x)) := by
  have oR := D.bp1 hf
  intro x
  have h := ((g.contMDiff x).clm_bundle_apply (oR x)).clm_bundle_apply (oR x)
  exact (Bundle.contMDiffAt_totalSpace.mp h).2
theorem pEO
    (hC : kD.{u}) {J : Set ℝ} (F : bY n M J) :
    Qi (fun p : ℝ × M => (F.metric p.1).inner p.2
      ((F.connection p.1).gradient (F.connection p.1).aF p.2)
      ((F.connection p.1).gradient (F.connection p.1).aF p.2))
      (J ×ˢ univ) := by
  let T : (p : ℝ × M) →
      MultilinearMap ℝ (fun _ : Fin 2 => Qd (𝓡 n) p.2) ℝ := fun p =>
    { toFun := fun v => mvfderiv (𝓡 n) (F.connection p.1).aF p.2 (v 0) *
        mvfderiv (𝓡 n) (F.connection p.1).aF p.2 (v 1)
      map_update_add' := by
        intro _ v i a b
        fin_cases i <;> simp [map_add, add_mul, mul_add]
      map_update_smul' := by
        intro _ v i c a
        fin_cases i <;> simp [map_smul, mul_assoc, mul_left_comm] }
  have htrace := aaH.gwr F isOpen_univ T (by
    intro V hV _ X Y hX hY
    have hscalar := (hC.azp n M J F).mono
      (show J ×ˢ V ⊆ J ×ˢ univ from fun _ hp => ⟨hp.1, mem_univ _⟩)
    have hdx := aaH.cf2 hV hscalar hX
    have hdy := aaH.cf2 hV hscalar hY
    apply (hdx.mul hdy).continuousOn.congr
    intro p _
    rfl)
  have hid (p : ℝ × M) : (∑ i, T p
      ![(F.metric p.1).orthonormalBasis p.2 i, (F.metric p.1).orthonormalBasis p.2 i]) =
      (F.metric p.1).inner p.2
        ((F.connection p.1).gradient (F.connection p.1).aF p.2)
        ((F.connection p.1).gradient (F.connection p.1).aF p.2) := by
    simpa only [T, MultilinearMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      pow_two] using
      ((F.connection p.1).d3p
        (F.connection p.1).aF p.2).symm
  simpa only [hid] using htrace
theorem xm6 (D : aO g) {f : M → ℝ}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    g.inner x (D.gradient (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x)
      (D.gradient f x) = 2 * D.k8 f x (D.gradient f x) (D.gradient f x) := by
  rw [D.aha, D.jgJ
    ((D.bp1 hf x).mdifferentiableAt (by simp)),
    D.aHf (hf x)]
theorem lVT
    (hC : kD.{u}) {J : Set ℝ} (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M) :
    Qn (fun s => (F.metric s).inner x
      ((F.connection s).gradient (F.connection s).aF x)
      ((F.connection s).gradient (F.connection s).aF x))
      ((F.connection t).laplacian (fun y => (F.metric t).inner y
          ((F.connection t).gradient (F.connection t).aF y)
          ((F.connection t).gradient (F.connection t).aF y)) x -
        2 * (∑ i, ∑ j, ((F.connection t).k8 (F.connection t).aF x
          ((F.metric t).orthonormalBasis x i) ((F.metric t).orthonormalBasis x j)) ^ 2) +
        4 * (F.metric t).inner x
          ((F.connection t).gradient (F.connection t).aF x)
          ((F.connection t).gradient (F.connection t).z6 x)) t := by
  let D := F.connection t
  have hD := hC.acO n M (F.metric t) D
  have hRs := hD.atH
  have hSs := bY.eUM D hD
  have oD (s : ℝ) :=
    (hC.acO n M (F.metric s) (F.connection s)).atH
  have hreg (y : M) : Qv (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.connection p.1).aF p.2) (t, y) :=
    (hC.azp n M J F).contMDiffAt
      (prod_mem_nhds (mem_interior_iff_mem_nhds.mp ht) Filter.univ_mem)
  have hdf (y : M) := (hC.ay4 n M J F t (interior_subset ht) y).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  have htime := F.enr ht oD hreg hdf x
  apply htime.congr_deriv
  have hB := D.d2w hRs x
  have hLs := D.bBM hRs
  have h2S : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => (2 : ℝ) * D.z6 y) := by
    have hc : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (2 : ℝ)) := contMDiff_const
    exact hc.smul hSs
  rw [(F.metric t).symm x (D.gradient D.aF x), D.aha,
    mvfderiv_fun_add ((hLs x).mdifferentiableAt (by simp))
      ((h2S x).mdifferentiableAt (by simp))]
  simp only [add_apply, bsq]
  rw [(F.metric t).symm x (D.gradient D.aF x), D.aha]
  linarith only [hB]
end PoincareMT.aKp
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.je
variable {M A : Type*} [Qb M] [Qb A]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qe (Qa ℝ (Fin 2)) A]
theorem xpF
    (V : (x : M) → Qd (𝓡 3) x) (dQ : ℝ → M → M)
    (hzero : ∀ x, dQ 0 x = x)
    (aaV : Ql (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun tx : ℝ × M => dQ tx.1 tx.2))
    (aak : ∀ x, IsMIntegralCurve (fun t => dQ t x) V)
    (F : A → M) (hF : Ql (𝓡 2) (𝓡 3) ∞ F)
    (z : A) (s : ℝ) (a : Qd (𝓡 2) z) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3)
      (fun tz : ℝ × A => dQ tz.1 (F tz.2)) (0, z) (s, a) =
      s • V (F z) + mfderiv (𝓡 2) (𝓡 3) F z a := by
  let Q : ℝ × A → M := fun tz => dQ tz.1 (F tz.2)
  let DQ : (ℝ × Qa ℝ (Fin 2)) →L[ℝ] Qa ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) Q (0, z)
  have hQ : Ql (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ Q :=
    aaV.comp (contMDiff_fst.prodMk (hF.comp contMDiff_snd))
  have ht : DQ (s, 0) =
      s • V (F z) := by
    have hin : Qw 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2))
        (fun t : ℝ => (t, z)) 0 := mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have hd := mfderiv_comp (0 : ℝ) ((hQ (0, z)).mdifferentiableAt (by simp)) hin
    have hi := mfderiv_prodMk
      (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := (0 : ℝ)))
      (mdifferentiableAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (x := (0 : ℝ)) (c := z))
    rw [mfderiv_id, mfderiv_const] at hi
    simp only [id_eq] at hi
    rw [hi] at hd
    have hh := congrArg (fun L => L s) hd
    have hc := (aak (F z) 0).mfderiv
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => dQ t (F z)) 0 s = DQ (s, 0) at hh
    rw [hc] at hh
    change s • V (dQ 0 (F z)) = DQ (s, 0) at hh
    have hv := congrArg (fun x : M => (V x : Qa ℝ (Fin 3))) (hzero (F z))
    rw [hv] at hh
    exact hh.symm
  have hx : DQ (0, a) =
      mfderiv (𝓡 2) (𝓡 3) F z a := by
    have hin : Qw (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2))
        (fun y : A => ((0 : ℝ), y)) z :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have hd := mfderiv_comp z ((hQ (0, z)).mdifferentiableAt (by simp)) hin
    have hi := mfderiv_prodMk
      (mdifferentiableAt_const (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (x := z) (c := (0 : ℝ)))
      (mdifferentiableAt_id (I := 𝓡 2) (x := z))
    rw [mfderiv_const, mfderiv_id] at hi
    simp only [id_eq] at hi
    rw [hi] at hd
    have hh := congrArg (fun L => L a) hd
    change mfderiv (𝓡 2) (𝓡 3) (fun y => dQ 0 (F y)) z a = DQ (0, a) at hh
    have heq : (fun y : A => dQ 0 (F y)) = F := funext fun y => hzero (F y)
    rw [heq] at hh
    exact hh.symm
  have hsplit : (s, (a : Qa ℝ (Fin 2))) =
      (s, (0 : EuclideanSpace ℝ (Fin 2))) + (0, a) := by simp
  change DQ (s, a) = _
  rw [hsplit, map_add, ht, hx]
theorem xpx
    (V : (x : M) → Qd (𝓡 3) x) (dQ : ℝ → M → M)
    (hzero : ∀ x, dQ 0 x = x)
    (aaV : Ql (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun tx : ℝ × M => dQ tx.1 tx.2))
    (aak : ∀ x, IsMIntegralCurve (fun t => dQ t x) V)
    (F : A → M) (hF : Ql (𝓡 2) (𝓡 3) ∞ F)
    (z : A) (hinj : Function.Injective (mfderiv (𝓡 2) (𝓡 3) F z))
    (hout : V (F z) ∉ range (mfderiv (𝓡 2) (𝓡 3) F z)) :
    Function.Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3)
      (fun tz : ℝ × A => dQ tz.1 (F tz.2)) (0, z)) := by
  let L : (ℝ × Qa ℝ (Fin 2)) →L[ℝ] Qa ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3)
    (fun tz : ℝ × A => dQ tz.1 (F tz.2)) (0, z)
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_zero L.toLinearMap).mpr
    rintro ⟨s, a⟩ hsa
    change L (s, a) = 0 at hsa
    rw [show L (s, a) = s • V (F z) + mfderiv (𝓡 2) (𝓡 3) F z a from
      xpF V dQ hzero aaV aak F hF z s a] at hsa
    have hs : s = 0 := by
      by_contra hs
      apply hout
      refine ⟨(-s⁻¹) • a, ?_⟩
      have ha : mfderiv (𝓡 2) (𝓡 3) F z a = -(s • V (F z)) :=
        eq_neg_of_add_eq_zero_right hsa
      rw [map_smul, ha, smul_neg, smul_smul]
      simp only [neg_mul, inv_mul_cancel₀ hs, neg_one_smul, neg_neg]
    have ha : a = 0 := by
      apply hinj
      simpa only [hs, zero_smul, zero_add, map_zero] using hsa
    exact Prod.ext hs ha
  exact ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp [Module.finrank_prod])).mp hL⟩
end PoincareMT.je
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem yup : gwU.{u} := by
  refine ⟨⟨1, zero_lt_one, ?_⟩⟩
  intro g₀ D _hε
  refine ⟨{ comparison := ?_ }⟩
  intro T hT hNonempty I _hdelta _hheight
  obtain ⟨B⟩ := au6.yuq I
  obtain ⟨G⟩ := au6.yuf I B
  exact ⟨au6.ytX I G⟩
end PoincareMT
end
section
noncomputable section
open scoped Manifold ContDiff Topology ContinuousMap
universe u
namespace PoincareMT.au6.Transport
theorem ywT
    {X Y : Type u} [Qb X] [Qb Y]
    (eX : X ≃ₕ aBi) (eY : Y ≃ₕ aBi)
    (f : C(X, Y)) (hbij : Function.Bijective (dri f)) :
    ∃ e : X ≃ₕ Y, e.toFun = f := by
  let S := ULift.{u} aBi
  let eS : S ≃ₜ aBi := Homeomorph.ulift
  let EX : X ≃ₕ S := eX.trans eS.symm.toHomotopyEquiv
  let EY : Y ≃ₕ S := eY.trans eS.symm.toHomotopyEquiv
  apply au6.Topology.yu2 EX EY f
  apply au6.Topology.yuX
    eS (EY.toFun.comp (f.comp EX.invFun))
  exact au6.Topology.yu1 EX EY f hbij
variable {g₀ : k5} {D : ayb.{u} g₀}
  {T : ℝ} {hT : T ∈ D.flow.lG}
  [Nonempty (D.flow.slice T).carrier]
  {I : d7N D T hT}
  (Q : fo6 I.todVw)
theorem p2K (P : bLV.{u}) :
    ∃ e : I.parent.carrier.carrier ≃ₕ I.child.carrier.carrier, e.toFun = Q.map := by
  letI : CompactSpace I.parent.carrier.carrier :=
    isCompact_univ_iff.mp I.parent.compact
  letI : CompactSpace I.child.carrier.carrier :=
    isCompact_univ_iff.mp I.child.compact
  letI : SimplyConnectedSpace I.parent.carrier.carrier := I.gxa
  letI : SimplyConnectedSpace I.child.carrier.carrier := I.fNj
  obtain ⟨parent⟩ := P (M := I.parent.carrier.carrier)
  obtain ⟨child⟩ := P (M := I.child.carrier.carrier)
  obtain ⟨eX⟩ := parent.icN
  obtain ⟨eY⟩ := child.icN
  exact ywT eX eY Q.map
    (p2L Q)
end PoincareMT.au6.Transport
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bPT
variable (F : kW.{u}) {a : ℝ} (ha : a ∈ F.vO)
    [IsEmpty (F.slice a).carrier]
include ha in
theorem bo2 (T : ℝ) (hT : T ∈ F.lG) (t : ℝ) (ht : t ≤ T) :
    min t a = t := min_eq_left (ht.trans (F.eTm ha hT))
noncomputable def event (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (slice F a T).carrier] :
    amG F.n5 F.aj5 F.parameters
      (slice F a) (metric F a) T := by
  letI : Nonempty (F.slice T).carrier := by
    simpa only [slice, bo2 F ha T hT T le_rfl] using
      (inferInstance : Nonempty (slice F a T).carrier)
  exact (F.event T hT).bF9 (fun t => min t a) (bo2 F ha T hT)
noncomputable def bTM (T : ℝ) (hT : T ∈ F.lG)
    [IsEmpty (slice F a T).carrier] :
    aTG F.parameters (slice F a) (metric F a) T := by
  letI : IsEmpty (F.slice T).carrier := by
    simpa only [slice, bo2 F ha T hT T le_rfl] using
      (inferInstance : IsEmpty (slice F a T).carrier)
  exact (F.aPe T hT).bF9 (fun t => min t a) (bo2 F ha T hT)
@[simp] theorem ae7y (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] [Nonempty (slice F a T).carrier] :
    (event F ha T hT).kQ = (F.event T hT).kQ := rfl
@[simp] theorem pm4 (T : ℝ) (hT : T ∈ F.lG)
    [IsEmpty (F.slice T).carrier] [IsEmpty (slice F a T).carrier] :
    (bTM F ha T hT).kQ = (F.aPe T hT).kQ := rfl
theorem pm2 (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] [Nonempty (slice F a T).carrier]
    (t : Ico (F.event T hT).kQ T)
    {x : (F.slice (F.event T hT).kQ).carrier}
    {y : (slice F a (event F ha T hT).kQ).carrier} (hy : HEq y x) :
    HEq ((event F ha T hT).abr t y) ((F.event T hT).abr t x) := by
  let E := F.event T hT
  let tau := fun t => min t a
  let aC3 := bo2 F ha T hT
  have hy' : y = aIO.identify F.slice tau E.kQ
      (aC3 E.kQ E.ag9.le) x :=
    eq_of_heq (hy.trans (aIO.fT9 F.slice tau E.kQ
      (aC3 E.kQ E.ag9.le) x).symm)
  rw [hy']
  exact (heq_of_eq (E.fUa tau aC3 t x)).trans
    (aIO.fT9 F.slice tau t.1 (aC3 t.1 t.2.2.le) _)
theorem pm3 (T : ℝ) (hT : T ∈ F.lG)
    [IsEmpty (F.slice T).carrier] [IsEmpty (slice F a T).carrier]
    (t : Ico (F.aPe T hT).kQ T)
    {x : (F.slice (F.aPe T hT).kQ).carrier}
    {y : (slice F a (bTM F ha T hT).kQ).carrier} (hy : HEq y x) :
    HEq ((bTM F ha T hT).abr t y)
      ((F.aPe T hT).abr t x) := by
  let E := F.aPe T hT
  let tau := fun t => min t a
  let aC3 := bo2 F ha T hT
  have hy' : y = aIO.identify F.slice tau E.kQ
      (aC3 E.kQ E.ag9.le) x :=
    eq_of_heq (hy.trans (aIO.fT9 F.slice tau E.kQ
      (aC3 E.kQ E.ag9.le) x).symm)
  rw [hy']
  exact (heq_of_eq (E.fUa tau aC3 t x)).trans
    (aIO.fT9 F.slice tau t.1 (aC3 t.1 t.2.2.le) _)
end PoincareMT.bPT
end
section
universe u
namespace PoincareMT
namespace auj
variable (S : afB.{u})
    (N : aKm S)
    (C : a0R S N)
noncomputable def stages : ℕ → {p : afC S.constants // S.avL p}
  | 0 => ⟨S.dpC, S.wBM⟩
  | n + 1 =>
    let previous := stages n
    let Q := Classical.choice (N.induction previous.val previous.property)
    let R := Classical.choice (C.induction previous.val previous.property)
    ⟨previous.val.bJk Q R, previous.property.bJk Q R⟩
noncomputable def aFf (n : ℕ) : afC S.constants :=
  (stages S N C n).val
theorem compatible (n : ℕ) : S.avL (aFf S N C n) :=
  (stages S N C n).property
noncomputable def cnb (n : ℕ) : cbO (aFf S N C n) :=
  Classical.choice (N.induction _ (compatible S N C n))
noncomputable def canonical (n : ℕ) :
    bMu (aFf S N C n) (cnb S N C n) :=
  Classical.choice (C.induction _ (compatible S N C n))
@[simp] theorem lJL : aFf S N C 0 = S.dpC := rfl
theorem fkX (n : ℕ) :
    aFf S N C (n + 1) =
      (aFf S N C n).bJk (cnb S N C n) (canonical S N C n) := rfl
theorem bv6 (n : ℕ) : (aFf S N C n).i = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fkX, afC.wBN, ih]
theorem ipG (n : ℕ) : (aFf S N C n).setup = S.setup :=
  (compatible S N C n).ayk
noncomputable def rAt (n j : ℕ) (hj : j ≤ n + 1) : ℝ :=
  (aFf S N C n).r ⟨j, by rw [bv6]; omega⟩
noncomputable def gEe (n j : ℕ) (hj : j ≤ n + 1) : ℝ :=
  (aFf S N C n).kappa ⟨j, by rw [bv6]; omega⟩
noncomputable def eTi (n j : ℕ) (hj : j ≤ n + 1) : ℝ :=
  (aFf S N C n).Delta ⟨j, by rw [bv6]; omega⟩
theorem pmP (n j : ℕ) (hj : j ≤ n + 1) :
    rAt S N C (n + 1) j (by omega) = rAt S N C n j hj := by
  exact afC.lJM (aFf S N C n)
    (cnb S N C n) (canonical S N C n) ⟨j, by rw [bv6]; omega⟩
theorem pmQ (n j : ℕ) (hj : j ≤ n + 1) :
    gEe S N C (n + 1) j (by omega) = gEe S N C n j hj := by
  exact afC.lJN (aFf S N C n)
    (cnb S N C n) (canonical S N C n) ⟨j, by rw [bv6]; omega⟩
theorem wBO (n j : ℕ) (hj : j ≤ n) :
    eTi S N C (n + 1) j (by omega) = eTi S N C n j (by omega) := by
  exact afC.pmV (aFf S N C n)
    (cnb S N C n) (canonical S N C n) ⟨j, by rw [bv6]; omega⟩
    (by simpa only [bv6] using Nat.lt_succ_of_le hj)
theorem wBy (n j : ℕ) (hj : j ≤ n + 1) :
    eTi S N C (n + 1) j (by omega) ≤ eTi S N C n j hj := by
  exact afC.wBP (aFf S N C n)
    (cnb S N C n) (canonical S N C n) ⟨j, by rw [bv6]; omega⟩
theorem wBu (j n m : ℕ) (hj : j ≤ n + 1) (hnm : n ≤ m) :
    rAt S N C m j (by omega) = rAt S N C n j hj := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih => exact (pmP S N C m j (by omega)).trans ih
theorem wBv (j n m : ℕ) (hj : j ≤ n + 1) (hnm : n ≤ m) :
    gEe S N C m j (by omega) = gEe S N C n j hj := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih => exact (pmQ S N C m j (by omega)).trans ih
theorem wBw (j n m : ℕ) (hj : j ≤ n) (hnm : n ≤ m) :
    eTi S N C m j (by omega) = eTi S N C n j (by omega) := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih => exact (wBO S N C m j (by omega)).trans ih
end auj
end PoincareMT
end
section
universe u
namespace PoincareMT.bfZ
variable {S : afB.{u}} (A : bfZ S)
noncomputable def ch5 (r : ℝ) : ℝ := (3 / 4 : ℝ) * A.cCJ r
theorem iBH {r : ℝ} (hr : 0 < r) : 0 < A.ch5 r :=
  mul_pos (by norm_num) (A.gKy hr)
theorem maX {r : ℝ} (hr : 0 < r) : A.ch5 r < A.cCJ r := by
  unfold ch5
  nlinarith [A.gKy hr]
theorem p1n {r : ℝ} (hr : 0 < r) :
    (A.cCJ r)⁻¹ ^ 2 < (A.ch5 r)⁻¹ ^ 2 := by
  have hi : (A.cCJ r)⁻¹ < (A.ch5 r)⁻¹ :=
    (inv_lt_inv₀ (A.gKy hr) (A.iBH hr)).2 (A.maX hr)
  nlinarith [inv_pos.mpr (A.gKy hr), inv_pos.mpr (A.iBH hr)]
theorem ysq
    {p : afC S.constants} {F : kW.{u}}
    {O : adG F} (old : apF p F O)
    (hp : S.avL p) {r : ℝ} (hr : 0 < r) (hre : r ≤ S.setup.epsilon)
    (t : ℝ) (ht : 0 ≤ t) : F.parameters.delta t * r < A.ch5 r := by
  have hdelta := old.iBI hp t ht
  have maY := F.parameters.avI t ht
  have hD : S.bd7 < (1 : ℝ) / 200 := by
    rw [← hp.gJD]
    exact (p.fZz 0).trans_lt S.constants.eUB
  have jD : F.parameters.delta t * r ≤ S.bd7 * S.setup.epsilon :=
    (mul_le_mul_of_nonneg_left hre maY.le).trans
      (mul_le_mul_of_nonneg_right hdelta S.setup.epsilon_pos.le)
  have ha : 0 < (A.component.bo6 + 1)⁻¹ := by
    apply inv_pos.mpr
    linarith [A.component.fWU]
  have fO : F.parameters.delta t * r < (3 / 4 : ℝ) * r := by
    apply mul_lt_mul_of_pos_right (hdelta.trans_lt _) hr
    linarith
  have kJ : F.parameters.delta t * r <
      (3 / 4 : ℝ) * (A.component.bo6 + 1)⁻¹ := by
    nlinarith [A.iA1]
  unfold ch5 cCJ
  rcases le_total r (A.component.bo6 + 1)⁻¹ with h | h
  · simpa only [min_eq_left h] using fO
  · simpa only [min_eq_right h] using kJ
end PoincareMT.bfZ
end
section
set_option backward.isDefEq.respectTransparency false
open Set
universe u
namespace PoincareMT
namespace bfZ
variable {S : afB.{u}} (A : bfZ S)
  {p : afC S.constants} {F : kW.{u}}
  {O : adG F} (hp : S.avL p)
  (old : apF p F O)
include hp old
theorem pointwise {r : ℝ} (hr : 0 < r) (hre : r ≤ S.setup.epsilon)
    (canonical : apl F (abg O) r)
    (t : ℝ) (ht : t ∈ abg O) (x : (F.slice t).carrier)
    (hQ : (A.cCJ r)⁻¹ ^ 2 ≤ (F.connection t).aF x) :
    bhI (F.metric t) (F.connection t) x
      S.aiz.awW := by
  have hstd : F.n5 = S.setup.n5 :=
    old.alW.trans (congrArg a76.n5 hp.ayk)
  have hepsilon : F.parameters.epsilon = S.setup.epsilon :=
    old.aaX.trans (congrArg a76.epsilon hp.ayk)
  have hC : F.parameters.C = S.setup.C :=
    old.C_eq.trans (congrArg a76.C hp.ayk)
  have oQ : S.setup.epsilon ≤ (1 : ℝ) / 200 :=
    S.setup.a3g.trans (min_le_left _ _)
  have hinv : r⁻¹ ≤ (A.cCJ r)⁻¹ :=
    (inv_le_inv₀ hr (A.gKy hr)).2 (A.jZb r)
  have ap3 : r⁻¹ ^ 2 ≤ (A.cCJ r)⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hinv 2
  have ae8 : ajR F t x S.setup.epsilon S.setup.C := by
    simpa only [hepsilon, hC] using
      canonical t ht (O.adn ht) x (ap3.trans hQ)
  cases ae8 with
  | b9 N hcenter =>
    have h := S.aiz.cnL.b9 (F.metric t) (F.connection t) N.b9
      (N.aaX.trans_le oQ)
    rw [hcenter] at h
    exact h.mono A.jYo
  | cap N _ hconstant aeS lP =>
    have h := (N.ysI x lP).mono (hconstant.trans A.jYq)
    simpa only [aeS] using h
  | round N hx =>
    exact (S.aiz.cnL.round (F.metric t) (F.connection t)
      S.setup.epsilon N oQ x hx).mono A.jYp
  | component N hx =>
    have ko := A.ysY O hr hre ht x hQ
    have abo := (A.p1y hr hre hQ).1
    apply (A.component.estimate S.setup.n5 S.constants F hstd
      old.aZ0 hC (hepsilon.trans_le oQ) t
      ((F.connection t).aF x) x rfl abo
      (fun s hs => O.adn (ko hs))
      (fun s hs => old.amQ s (ko hs) (O.adn (ko hs)))
      ?_ ?_ (N.bkZ (by linarith [S.setup.C_pos])) hx).mono A.jYr
    · intro s hs y hy
      have hsO := ko ⟨hs.1, hs.2.le⟩
      simpa only [hC] using canonical s hsO (O.adn hsO) y
        (ap3.trans (hQ.trans hy))
    · intro s hs _
      exact (old.iBI hp s (ko hs).1).trans A.jYn
theorem observed {r : ℝ} (hr : 0 < r) (hre : r ≤ S.setup.epsilon)
    (canonical : apl F (abg O) r) :
    iz3 F (abg O)
      (A.cCJ r) S.aiz.awW := by
  intro t ht _ x hQ
  exact (A.pointwise hp old hr hre canonical t ht x hQ).2
theorem continuation
    {Q : cbO.{u} p} {R : bMu p Q}
    (controls : dcK p F O Q R) :
    iz3 F (abg O)
      (A.cCJ R.nO) S.aiz.awW := by
  apply A.observed hp old R.r_pos _ controls.canonical
  exact R.evT.trans ((p.bd5 _).trans_eq
    (congrArg a76.epsilon hp.ayk))
theorem ysp
    {Q : cbO.{u} p} {R : bMu p Q}
    (controls : dcK p F O Q R)
    (hstart : wO p.i ≤ O.H)
    (j6 : O.H < wO (p.i + 1)) :
    F.parameters.r O.H = R.nO ∧
      F.parameters.h O.H = S.setup.selector.h
        (F.parameters.delta O.H * R.nO) (F.parameters.delta O.H) ∧
      F.parameters.delta O.H * R.nO < A.cCJ R.nO := by
  have cJ0 : O.H ∈ bJm p.i := ⟨hstart, j6⟩
  have hr := controls.eTs O.H cJ0
  refine ⟨hr, ?_, ?_⟩
  · simpa only [hp.ayk, hr] using controls.fUm O.H cJ0
  · apply A.ysZ old hp R.r_pos _ O.H O.bMv.le
    exact R.evT.trans ((p.bd5 _).trans_eq
      (congrArg a76.epsilon hp.ayk))
end bfZ
end PoincareMT
end
section
open scoped Manifold ContDiff Topology
namespace PoincareMT.adY
noncomputable def eUI (g₀ : k5)
    (theta : aZ) : cZ :=
  auy g₀ g₀.s9.radius • theta.1
theorem pDE (g₀ : k5) (theta : aZ) :
    ‖eUI g₀ theta‖ = auy g₀ g₀.s9.radius := by
  have hr := (bPU g₀ _).mpr g₀.s9.radius_pos
  simp [eUI, norm_smul, abs_of_pos hr]
theorem pDF (g₀ : k5) (theta : aZ) :
    eUI g₀ theta ∈ g₀.s9.carrier := by
  rw [ewT, Set.mem_ofPred_eq, pDE,
    cS0]
theorem xjt (g₀ : k5) :
    Ql (𝓡 2) (𝓡 3) ∞ (eUI g₀) := by
  let : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp⟩
  have hs : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun _ : aZ => auy g₀ g₀.s9.radius) :=
    contMDiff_const
  exact hs.smul (contMDiff_coe_sphere (E := cZ) (n := 2))
theorem iuC (g₀ : k5) :
    Ql (𝓡 2) (𝓡 2) ∞ (cCf g₀) := by
  have hC : Ql (𝓡 2) (𝓡 3) ∞
      (fun theta : aZ => g₀.s9.coordinate (theta, 0)) :=
    g₀.s9.av5.comp_contMDiff
      (contMDiff_id.prodMk contMDiff_const)
      (fun _ => ⟨Set.mem_univ _, neg_lt_zero.mpr g₀.s9.bm3⟩)
  exact pCx.comp_contMDiff hC (fun theta =>
    ewS g₀ (theta, 0) le_rfl)
noncomputable def ewP (g₀ : k5)
    (theta : aZ) : aZ :=
  (g₀.s9.inverse (eUI g₀ theta)).1
theorem xhn (g₀ : k5) :
    Ql (𝓡 2) (𝓡 2) ∞ (ewP g₀) :=
  (g₀.s9.yF.comp_contMDiff
    (xjt g₀) (pDF g₀)).fst
theorem xju (g₀ : k5)
    (theta : aZ) :
    eUI g₀ (cCf g₀ theta) =
      g₀.s9.coordinate (theta, 0) := by
  have hx := ewS g₀ (theta, 0) le_rfl
  have hnorm : ‖g₀.s9.coordinate (theta, 0)‖ =
      auy g₀ g₀.s9.radius := by
    simpa only [add_zero] using pDD g₀ (theta, 0) le_rfl
  unfold eUI cCf
  rw [iuD _ hx, ← hnorm]
  simp [smul_smul, norm_ne_zero_iff.mpr hx]
theorem xhp (g₀ : k5) :
    Function.LeftInverse (ewP g₀) (cCf g₀) := by
  intro theta
  unfold ewP
  rw [xju]
  exact congrArg Prod.fst
    (g₀.s9.aZ1 (x := (theta, 0)) ⟨Set.mem_univ _, by simp⟩)
theorem xhq (g₀ : k5) :
    Function.RightInverse (ewP g₀) (cCf g₀) := by
  intro theta
  have hz : (g₀.s9.inverse (eUI g₀ theta)).2 = 0 :=
    pDG g₀ (by
      rw [pDE, cS0])
  have hC : g₀.s9.coordinate (ewP g₀ theta, 0) =
      eUI g₀ theta := by
    rw [ewP, ← hz]
    exact g₀.s9.aZ2 (pDF g₀ theta)
  unfold cCf
  rw [hC]
  exact pCu g₀ (theta, g₀.s9.radius)
    g₀.s9.radius_pos
end PoincareMT.adY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure c2Y : Prop where
  m04 : kD.{u}
  pOK : ∀ {N : Type u} [Qb N]
    [Qe (Qa ℝ (Fin 2)) N]
    [Qf (𝓡 2) ∞ N] [Qh N] [Qo N]
    [T2Space N] [T3Space N] [SecondCountableTopology N]
    [Qx N],
    ∀ K : oz 2 N,
      Nonempty (bC7 K)
  m29 : iyl.{u}
  m30 : isB.{u}
structure fnM : Prop where
  gIL : c2Y.{u}
  gIM : ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
    ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
      ∀ (r₀ C a1Z rho delta : ℝ),
        0 < r₀ → 0 < C → 0 < a1Z →
        0 < rho → rho < r₀ → 0 < delta →
        ∀ (A : aKf.{u}),
          anJ * epsilon ≤ A.l8 →
          ∃ h : ℝ, 0 < h ∧ h ≤ min (rho * delta) (rho / (2 * C)) ∧
            ∀ {F' : uO.{u}} {T' : ℝ}
              {N : Type u} [Qb N]
              [Qe (Qa ℝ (Fin 3)) N]
              [Qf (𝓡 3) ∞ N] [Qh N] [Qo N]
              [T2Space N] [T3Space N] [SecondCountableTopology N],
              ∀ H' : zX F' T' N,
                H'.r₀ = r₀ → H'.epsilon = epsilon → H'.constant = C →
                H'.awW = a1Z →
                ∀ Q : arM H',
                  ∀ horn : apt Q.extension (anJ * H'.epsilon),
                    cJ9 horn (rho / (2 * H'.constant)) →
                      Nonempty (fnN Q.extension
                        (anJ * H'.epsilon) H'.constant rho delta horn h)
  pOL : ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
    ∀ epsilon C a1Z : ℝ,
      0 < epsilon → epsilon ≤ l8 → 0 < C → 0 < a1Z →
      ∀ A : aKf.{u},
        anJ * epsilon ≤ A.l8 →
        Nonempty (c2Z.{u} epsilon C a1Z)
  selection : ∀ L31 : eVw.{u},
    ∀ {M : Type u} [Qb M]
      [Qe (Qa ℝ (Fin 3)) M]
      [Qf (𝓡 3) ∞ M] [Qh M] [Qo M]
      [T2Space M] [T3Space M] [SecondCountableTopology M]
      {F : uO.{u}} {T : ℝ},
      ∀ H : zX F T M,
        ∀ (A : aKf.{u}),
          H.epsilon ≤ Classical.choose (L31.limit A) →
          anJ * H.epsilon ≤ A.l8 →
        Nonempty (btY H)
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qh M] [Qo M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
omit [Qh M] [Qo M] [T2Space M] [SecondCountableTopology M] in
private theorem xZM (g : RiemannianMetric 3 M)
    {x : M} {U : Set M} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ g.ball x r ⊆ U ∧
      IsOpen (g.ball x (r / 2)) ∧ x ∈ g.ball x (r / 2) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qd (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := .ofRiemannianMetric (𝓡 3) M
  obtain ⟨e, he, heU⟩ := EMetric.mem_nhds_iff.mp (hU.mem_nhds hx)
  obtain ⟨r, hr, hre⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp he
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨r, hr', ?_, ?_, ?_⟩
  · intro y hy
    apply heU
    change g.edist y x < e
    change g.edist x y < ENNReal.ofReal (r : ℝ) at hy
    rw [show g.edist y x = g.edist x y from Manifold.riemannianEDist_comm]
    exact hy.trans (by simpa only [ENNReal.ofReal_coe_nnreal] using hre)
  · exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  · change g.edist x x < ENNReal.ofReal ((r : ℝ) / 2)
    rw [show g.edist x x = 0 from Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr (half_pos hr')
theorem pRL
    (H : zX F T M) (g9 : kD.{u})
    {x : M} (hx : x ∈ H.reference.anV) :
    ∃ (s : ℝ) (U : Set M), H.reference.kQ < s ∧ s < T ∧
      IsOpen U ∧ x ∈ U ∧ U ⊆ H.reference.anV ∧
        ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico s T, ∀ y ∈ U,
          (H.reference.flow.connection t).aah k y ≤ C := by
  let : CompactSpace M := H.pRM
  obtain ⟨a, K, V, ha, haT, hK, hV, hxV, eVN, hRm⟩ :=
    H.l4C g9 hx
  obtain ⟨r, hr, hrV, hball, apn⟩ :=
    xZM (H.reference.flow.metric a) hV hxV
  let s := (a + T) / 2
  have has : a < s := by dsimp [s]; linarith
  have hsT : s < T := by dsimp [s]; linarith
  have kF : (H.reference.flow.metric a).ball x (r / 2) ⊆
      (H.reference.flow.metric a).ball x r := by
    intro y hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith : r / 2 ≤ r))
  refine ⟨s, (H.reference.flow.metric a).ball x (r / 2), ha.trans has, hsT,
    hball, apn, fun y hy => eVN (hrV (kF hy)), ?_⟩
  intro k
  obtain ⟨C, hC, axL⟩ := g9.bfE 3 k K (K * (T - a)) r
    hK (mul_pos hK (sub_pos.mpr haT)) hr
  refine ⟨C / (s - a) ^ ((k : ℝ) / 2), by positivity, ?_⟩
  intro t ht y hy
  have hat : a < t := has.trans_le ht.1
  have hdom : (fun z : ℝ => z + a) '' Icc 0 (t - a) ⊆ Ico H.reference.kQ T := by
    rintro _ ⟨z, hz, rfl⟩
    constructor <;> linarith [hz.1, hz.2, ht.2]
  have hpos : 0 < t - a := sub_pos.mpr hat
  let G := H.reference.flow.translate a hdom ordConnected_Icc
    ⟨0, ⟨le_rfl, hpos.le⟩, t - a, ⟨hpos.le, le_rfl⟩, hpos.ne⟩
  have htime : t - a ≤ K * (T - a) / K := by
    rw [mul_div_cancel_left₀ _ hK.ne']
    linarith [ht.2]
  have hcompact : Qk (closure ((G.metric 0).ball x r)) := isClosed_closure.isCompact
  have hbound : ∀ z ∈ Icc 0 (t - a), ∀ w ∈ (G.metric 0).ball x r,
      (G.connection z).iQ w ≤ K := by
    intro z hz w hw
    change (H.reference.flow.connection (z + a)).iQ w ≤ K
    apply hRm (z + a) ⟨by linarith [hz.1], by linarith [hz.2, ht.2]⟩ w
    apply hrV
    simpa only [G, bY.translate, zero_add] using hw
  have hyG : y ∈ (G.metric 0).ball x (r / 2) := by
    simpa only [G, bY.translate, zero_add] using hy
  have hder := axL M (t - a) (sub_pos.mpr hat) htime G x hcompact hbound
    (t - a) ⟨sub_pos.mpr hat, le_rfl⟩ y hyG
  have dAi : (H.reference.flow.connection t).aah k y ≤
      C / (t - a) ^ ((k : ℝ) / 2) := by
    change (H.reference.flow.connection (t - a + a)).aah k y ≤ _ at hder
    rw [sub_add_cancel] at hder
    exact hder
  exact dAi.trans (div_le_div_of_nonneg_left hC.le (by positivity)
    (Real.rpow_le_rpow (sub_nonneg.mpr has.le) (by linarith [ht.1]) (by positivity)))
theorem pRN
    (H : zX F T M) (g9 : kD.{u})
    {A : Set M} (hA : Qk A) (hreg : A ⊆ H.reference.anV) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico s T, ∀ y ∈ A,
        (H.reference.flow.connection t).aah k y ≤ C := by
  apply hA.induction_on
    (p := fun B => ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico s T, ∀ y ∈ B,
        (H.reference.flow.connection t).aah k y ≤ C)
  · obtain ⟨s, hs, hsT⟩ := exists_between H.reference.ag9
    exact ⟨s, hs, hsT, fun _ => ⟨1, zero_lt_one, fun _ _ _ hy => False.elim hy⟩⟩
  · rintro B D hBD ⟨s, hs, hsT, hb⟩
    refine ⟨s, hs, hsT, fun k => ?_⟩
    obtain ⟨C, hC, hbound⟩ := hb k
    exact ⟨C, hC, fun t ht y hy => hbound t ht y (hBD hy)⟩
  · rintro B D ⟨s, hs, hsT, hb⟩ ⟨a, ha, haT, hd⟩
    refine ⟨max s a, hs.trans_le (le_max_left _ _), max_lt hsT haT, fun k => ?_⟩
    obtain ⟨C, hC, bpU⟩ := hb k
    obtain ⟨E, hE, b4C⟩ := hd k
    refine ⟨max C E, hC.trans_le (le_max_left _ _), ?_⟩
    intro t ht y hy
    rcases hy with hy | hy
    · exact (bpU t ⟨(le_max_left _ _).trans ht.1, ht.2⟩ y hy).trans
        (le_max_left _ _)
    · exact (b4C t ⟨(le_max_right _ _).trans ht.1, ht.2⟩ y hy).trans
        (le_max_right _ _)
  · intro x hx
    obtain ⟨s, U, hs, hsT, hU, hxU, _, hb⟩ :=
      H.pRL g9 (hreg hx)
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), s, hs, hsT, hb⟩
end PoincareMT.zX
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qh M] [Qo M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem xZZ (H : zX F T M)
    (g9 : kD.{u})
    {X : Type v} [Qb X] (i : X → M) (hi : Topology.IsEmbedding i)
    (hrange : range i = H.reference.anV)
    (S : X → ℝ) (hS : Qu S)
    (hlim : ∀ x : X, Tendsto (fun t => H.reference.scalar t (i x))
      (𝓝[<] T) (𝓝 (S x))) :
    (∃ L : ℝ, ∀ x : X, L ≤ S x) ∧
      ∀ K : Set ℝ, Qk K → Qk (S ⁻¹' K) := by
  have ko : ∀ᶠ t in 𝓝[<] T, t ∈ Ico H.reference.kQ T := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds H.reference.ag9).filter_mono nhdsWithin_le_nhds] with t ht hgt
    exact ⟨hgt.le, ht⟩
  constructor
  · obtain ⟨L, hL⟩ := H.pRK
    exact ⟨L, fun x => ge_of_tendsto (hlim x) (ko.mono fun t ht => hL t ht (i x))⟩
  · intro K hK
    obtain ⟨B, hB⟩ := hK.bddAbove
    obtain ⟨A, hA, b0A, bSo⟩ := H.pRX g9 (B + 1)
    have eVP : A ⊆ range i := by rwa [hrange]
    have hcompact : Qk (i ⁻¹' A) := hi.isInducing.isCompact_preimage' hA eVP
    apply hcompact.of_isClosed_subset (hK.isClosed.preimage hS)
    intro x hx
    apply bSo (i x)
    intro a ha
    have iJ : ∀ᶠ t in 𝓝[<] T, a < t :=
      (eventually_gt_nhds ha).filter_mono nhdsWithin_le_nhds
    have hscalar : ∀ᶠ t in 𝓝[<] T, H.reference.scalar t (i x) < B + 1 :=
      (hlim x).eventually (eventually_lt_nhds (by linarith [hB hx] : S x < B + 1))
    obtain ⟨t, ht, hta, htB⟩ := (ko.and (iJ.and hscalar)).exists
    exact ⟨t, hta, ht, htB.le⟩
end PoincareMT.zX
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nD
open M04
section General
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def gFH (D : aO g) (x : M)
    (u v : Qd (𝓡 n) x) : ℝ :=
  (D.agS D.wX x ![u, v, u, v] +
      D.aMV x u v u v) / aj1 g x u v -
    D.jW x u v u v *
      (-2 * D.e4 x u u * g.inner x v v - 2 * g.inner x u u * D.e4 x v v +
        4 * D.e4 x u v * g.inner x u v) / (aj1 g x u v) ^ 2
theorem ptw {J : Set ℝ}
    (F : bY n M J) (t : ℝ) (ht : t ∈ J) (x : M)
    (u v : Qd (𝓡 n) x) (acN : 0 < aj1 (F.metric t) x u v) :
    Qp (fun s => (F.connection s).jW x u v u v /
      aj1 (F.metric s) x u v)
      (gFH (F.connection t) x u v) J t :=
  ib9 F t ht x u v acN
end General
variable {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem ptx
    (D : aO g) {h : M → ℝ} (hh : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hmin : ∀ y ∈ U, ∀ a b : Qd (𝓡 3) y,
      h y * aj1 g y a b ≤ D.jW y a b a b)
    (u v : Qd (𝓡 3) x) (acN : 0 < aj1 g x u v)
    (aag : D.jW x u v u v = h x * aj1 g x u v) :
    D.laplacian h x + h x * (D.aF x - 2 * h x) ≤
      gFH D x u v := by
  have hdiff := wRh D hh hU hx
    hmin u v aag
  have a2z := icc D x (-h x)
    (fun a b => by
      have nW := hmin x hx a b
      change 0 ≤ D.jW x a b a b + (-h x) * aj1 g x a b
      linarith) u v (by
        change D.jW x u v u v + (-h x) * aj1 g x u v = 0
        rw [aag]
        ring)
  let V := -2 * D.e4 x u u * g.inner x v v - 2 * g.inner x u u * D.e4 x v v +
    4 * D.e4 x u v * g.inner x u v
  have hr : h x * (D.aF x - 2 * h x) * aj1 g x u v ≤
      D.aMV x u v u v - h x * V := by
    simpa only [neg_neg, mul_neg, neg_mul, ← sub_eq_add_neg, aj1, V] using a2z
  have hnum : (D.laplacian h x + h x * (D.aF x - 2 * h x)) *
      aj1 g x u v ≤ D.agS D.wX x ![u, v, u, v] +
        D.aMV x u v u v - h x * V := by
    nlinarith only [hdiff, hr]
  calc
    _ ≤ (D.agS D.wX x ![u, v, u, v] +
        D.aMV x u v u v - h x * V) / aj1 g x u v :=
      (le_div_iff₀ acN).mpr hnum
    _ = _ := by
      unfold gFH
      rw [aag]
      dsimp only [V]
      field_simp
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ} (e : ahQ g)
def dp8 (r : ℝ) : Set (aoG e) :=
  {x | amH e r x ∈ aoG e}
theorem wZq (r : ℝ) (hr : -3 < r) :
    IsOpen (dp8 e r) := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  exact (aj6 e).preimage
    (isP e hr).contMDiff.continuous
noncomputable def bd9 (p : aoG e) (r : ℝ) :
    aoG e → aoG e :=
  letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  fun x => (extChartAt (𝓡 3) p).symm (amH e r x)
theorem pvy (p : aoG e) (r : ℝ)
    {x : aoG e} (hx : x ∈ dp8 e r) :
    (bd9 e p r x : cZ) = amH e r x :=
  wYj (𝕜 := ℝ) (aj6 e)
    (amH e r) p x hx
theorem wZr (p : aoG e)
    (r : ℝ) (hr : -3 < r) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (bd9 e p r) (dp8 e r) := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  intro x hx
  have hf := (dcW e hr x x.property).contMDiffAt
    ((aj6 e).mem_nhds x.property)
  exact (wYk (aj6 e)
    (aj6 e) hf hx p).contMDiffWithinAt
theorem gFY (p : aoG e)
    (r : ℝ) (hr : -3 < r) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∀ x : aoG e, x ∈ dp8 e r →
      mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) x =
        mfderiv (𝓡 3) (𝓡 3) (amH e r) (x : cZ) := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  intro x hx
  have hf := ((dcW e hr x x.property).contMDiffAt
    ((aj6 e).mem_nhds x.property)).mdifferentiableAt (by simp)
  exact wYl (aj6 e)
    (aj6 e) hf hx p
theorem lPb {J : Set ℝ} (F : bY 3 cZ J)
    (p : aoG e) (r : ℝ) (hr : -3 < r) (s : ℝ) (hs : -3 < s)
    (hrs : -3 < r + s) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∀ (t : ℝ) (x : aoG e), x ∈ dp8 e r →
      ∀ u v : TangentSpace (𝓡 3) x,
        ((bhG e F (r + s) hrs).metric t).inner x u v =
          ((bhG e F s hs).metric t).inner (bd9 e p r x)
            (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) x u)
            (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) x v) := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  intro t x hx u v
  rw [ewv e F (r + s) hrs,
    ewv e F s hs, gFY e p r hr x hx]
  change (F.metric t).inner (amH e (r + s) x)
    (mfderiv (𝓡 3) (𝓡 3) (amH e (r + s)) x u)
    (mfderiv (𝓡 3) (𝓡 3) (amH e (r + s)) x v) =
      (F.metric t).inner (amH e s (bd9 e p r x))
        (mfderiv (𝓡 3) (𝓡 3) (amH e s) (bd9 e p r x)
          (mfderiv (𝓡 3) (𝓡 3) (amH e r) x u))
        (mfderiv (𝓡 3) (𝓡 3) (amH e s) (bd9 e p r x)
          (mfderiv (𝓡 3) (𝓡 3) (amH e r) x v))
  rw [pvy e p r hx,
    jQn e r hr s x.property,
    pwt e r hr s hs x.property hx]
  rfl
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ} (e : ahQ g)
def bo5 (a b : ℝ) : Set cZ :=
  e.coordinate '' (univ ×ˢ Icc a b)
theorem dT9 {a b : ℝ} (ha : 0 ≤ a) :
    Qk (bo5 e a b) := by
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply e.av5.continuousOn.mono
  intro z hz
  refine ⟨mem_univ _, ?_⟩
  change -e.collar < z.2
  have hh : a ≤ z.2 := hz.2.1
  linarith [e.bm3]
theorem fU5 {a b : ℝ} (ha : 3 < a) (hb : b < 5) :
    bo5 e a b ⊆ aoG e := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, ⟨mem_univ _, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩, rfl⟩
theorem isN {a b : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    amH e r '' bo5 e a b = bo5 e (a + r) (b + r) := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [bPY e r (ha.trans hz.2.1)]
    refine ⟨(z.1, z.2 + r), ⟨mem_univ _, ?_⟩, rfl⟩
    constructor <;> dsimp <;> linarith [hz.2.1, hz.2.2]
  · rintro _ ⟨z, hz, rfl⟩
    let w : amy := (z.1, z.2 - r)
    have hw : w ∈ univ ×ˢ Icc a b := by
      have hl : a + r ≤ z.2 := hz.2.1
      have hu : z.2 ≤ b + r := hz.2.2
      exact ⟨mem_univ _, by dsimp [w]; constructor <;> linarith⟩
    refine ⟨e.coordinate w, ⟨w, hw, rfl⟩, ?_⟩
    rw [bPY e r (ha.trans hw.2.1)]
    congr 1
    ext <;> simp [w]
theorem pwr (r : ℝ) (hr : -3 < r) :
    InjOn (amH e r) (aoG e) := by
  intro x hx y hy hxy
  have hinv (z : cZ) (hz : z ∈ aoG e) :
      amH e (-r) (amH e r z) = z := by
    rw [jQn e r hr (-r) hz, add_neg_cancel,
      jQo e hz]
  have hh := congrArg (amH e (-r)) hxy
  rwa [hinv x hx, hinv y hy] at hh
theorem wYZ :
    tsupport (aSU e) ⊆ bo5 e (31 / 10) (49 / 10) := by
  intro x hx
  have ju : ax0 e x ∈ Icc (41 / 10 : ℝ) (59 / 10) :=
    jQm e hx
  obtain ⟨z, hz, hzx, hvalue⟩ := fU4 e
    (show 3 < ax0 e x by have hh := ju.1; linarith)
  refine ⟨z, ⟨mem_univ _, ?_⟩, hzx⟩
  rw [hvalue] at ju
  constructor <;> linarith [ju.1, ju.2]
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem wZp
    {g : RiemannianMetric 3 cZ} (e : ahQ g)
    {K : Set cZ} (hK : Qk K) (hKU : K ⊆ aoG e) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ r : ℝ, (r = -1 ∨ r = 0 ∨ r = 1) → ∀ x ∈ K,
      norm (E := cZ →L[ℝ] cZ)
        (mfderiv (𝓡 3) (𝓡 3) (amH e r) x) ≤ M ∧
      (amH e r x ∈ K →
        norm (E := cZ →L[ℝ] cZ)
          (mfderiv (𝓡 3) (𝓡 3) (amH e r) x).inverse ≤ M) := by
  have hb (r : ℝ) (hr : -3 < r) :
      ∃ C : ℝ, ∀ x ∈ K, norm (E := cZ →L[ℝ] cZ)
        (mfderiv (𝓡 3) (𝓡 3) (amH e r) x) ≤ C := by
    have hc := (dcW e hr).contDiffOn.continuousOn_fderiv_of_isOpen
      (aj6 e) (by decide)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
    refine ⟨C, ?_⟩
    intro x hx
    simpa only [mfderiv_eq_fderiv] using hC x hx
  obtain ⟨Cn, hCn⟩ := hb (-1) (by norm_num)
  obtain ⟨Cz, hCz⟩ := hb 0 (by norm_num)
  obtain ⟨Cp, hCp⟩ := hb 1 (by norm_num)
  let M := max 1 (max Cn (max Cz Cp))
  have hbound (r : ℝ) (hr : r = -1 ∨ r = 0 ∨ r = 1) (x : cZ) (hx : x ∈ K) :
      norm (E := cZ →L[ℝ] cZ)
        (mfderiv (𝓡 3) (𝓡 3) (amH e r) x) ≤ M := by
    rcases hr with rfl | rfl | rfl
    · exact (hCn x hx).trans ((le_max_left Cn (max Cz Cp)).trans (le_max_right _ _))
    · exact (hCz x hx).trans ((le_max_left Cz Cp).trans
        ((le_max_right Cn _).trans (le_max_right _ _)))
    · exact (hCp x hx).trans ((le_max_right Cz Cp).trans
        ((le_max_right Cn _).trans (le_max_right _ _)))
  refine ⟨M, le_max_left _ _, ?_⟩
  intro r hr x hx
  refine ⟨hbound r hr x hx, ?_⟩
  intro hshift
  have hrpos : -3 < r := by rcases hr with rfl | rfl | rfl <;> norm_num
  have fl8 : -3 < -r := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hneg : -r = -1 ∨ -r = 0 ∨ -r = 1 := by
    rcases hr with rfl | rfl | rfl <;> norm_num
  rw [wZc e r hrpos fl8 (hKU hx) (hKU hshift)]
  exact hbound (-r) hneg _ hshift
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped ENNReal
universe u
namespace PoincareMT.ahq
theorem yJq
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (c : ℝ) (hc : 0 < c)
    (aLl : ∀ t ∈ Ico (F.event T hT).kQ T,
      aUJ (F.connection t) t)
    (hzero : (F.event T hT).w6 = 0 →
      ∃ x : (F.slice (F.event T hT).kQ).carrier,
        connectedComponent x ⊆ (F.event T hT).acuᶜ ∧
        0 < m7
          ((F.event T hT).aiO.metric (F.event T hT).kQ)
          (connectedComponent x))
    (hper : ∀ i : Fin (F.event T hT).w6,
      m7 (F.metric T) ((F.event T hT).caps i).carrier +
          ENNReal.ofReal (c * (F.parameters.h T ^ 3 / F.parameters.delta T)) ≤
        m7 (F.event T hT).ani
          (((F.event T hT).vP i).b9.region 0
            ((F.event T hT).vP i).b9.epsilon⁻¹))
    (ajC : m7 (F.metric T) univ +
        ((F.event T hT).w6 : ℝ≥0∞) *
          ENNReal.ofReal (c * (F.parameters.h T ^ 3 / F.parameters.delta T)) ≤
      m7 (F.event T hT).ani univ) :
    ∃ D : iAY F T hT,
      D.loss = if (F.event T hT).w6 = 0 then 0 else
        ENNReal.ofReal (c * (F.parameters.h T ^ 3 / F.parameters.delta T)) := by
  let E := F.event T hT
  let q := ENNReal.ofReal (c * (F.parameters.h T ^ 3 / F.parameters.delta T))
  let loss : ℝ≥0∞ := if E.w6 = 0 then 0 else q
  have hT0 : 0 ≤ T := E.ayz.trans E.ag9.le
  have hq : 0 < q := ENNReal.ofReal_pos.mpr
    (mul_pos hc (div_pos (pow_pos (F.parameters.h_pos T hT0) 3)
      (F.parameters.avI T hT0)))
  have aeG : loss ≤ (E.w6 : ℝ≥0∞) * q := by
    by_cases hn : E.w6 = 0
    · change (if E.w6 = 0 then 0 else q) ≤ _
      rw [if_pos hn]
      exact bot_le
    · have hn' : (1 : ℝ≥0∞) ≤ E.w6 := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      simpa only [loss, if_neg hn, one_mul] using mul_le_mul' hn' (le_refl q)
  obtain ⟨L, hL, hlim⟩ := p65 F T hT aLl
  refine ⟨{
    loss := loss
    bJi := L
    yhL := hL
    dcG := hlim
    aBF_volume_le_left_limit :=
      p66 F T hT hlim
    yhM := p7c E
    iAZ := (add_le_add le_rfl aeG).trans ajC
    pYm := ?_ }, rfl⟩
  by_cases hn : E.w6 = 0
  · exact Or.inr ⟨hn, by simp only [loss, if_pos hn], hzero hn⟩
  · let i : Fin E.w6 := ⟨0, Nat.pos_of_ne_zero hn⟩
    refine Or.inl ⟨i, ?_, ?_⟩
    · simpa only [loss, if_neg hn] using hq
    · simpa only [loss, if_neg hn] using hper i
end PoincareMT.ahq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
universe u
namespace PoincareMT.ahq
theorem yJH
    (F : kW.{u}) {b : ℝ} (hb : b ∈ F.vO)
    (aLl : ∀ t ∈ Icc 0 b, aUJ (F.connection t) t)
    (loss : ℝ → ℝ≥0∞)
    (d7l : ∀ T ∈ F.lG ∩ Icc 0 b,
      IsEmpty (F.slice T).carrier → loss T = 0)
    (bqZ : ∀ (T : ℝ) (hT : T ∈ F.lG), T ∈ Icc 0 b →
      ∀ [Nonempty (F.slice T).carrier],
        m7 (F.metric T) univ + loss T ≤
          m7 (F.event T hT).ani univ)
    (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ F.lG ∩ Icc 0 b) :
    ∑ T ∈ S, ENNReal.ofReal (Real.exp (-(6 * T))) * loss T ≤
      m7 (F.metric 0) univ := by
  classical
  have hb0 : 0 ≤ b := F.ao7 hb
  have hJ : Icc 0 b ⊆ F.vO := gLj F hb
  have hfinite : (F.lG ∩ Ioc 0 b).Finite :=
    (mey F F.zero_mem hb).subset
      (inter_subset_inter_right _ Ioc_subset_Icc_self)
  let A := hfinite.toFinset
  have hmem (t : ℝ) : t ∈ A ↔ t ∈ F.lG ∩ Ioc 0 b := hfinite.mem_toFinset
  have bqz := ENNReal.p69 6
    (V := fun t => m7 (F.metric t) univ) (loss := loss)
    A hb0 (fun t ht => ((hmem t).mp ht).2) (by
      intro x hx y hy hxy hdis
      have hno : Disjoint F.lG (Ioc x y) := by
        apply disjoint_left.mpr
        intro z hz hxy'
        exact disjoint_left.mp hdis
          ((hmem z).mpr ⟨hz, hx.1.trans_lt hxy'.1, hxy'.2.trans hy.2⟩) hxy'
      have hsub : Icc x y ⊆ Icc 0 b := fun t ht =>
        ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
      exact l8g F hxy (hsub.trans hJ) hno
        (fun t ht => aLl t (hsub ht))) (by
      intro T hTA
      have hT := (hmem T).mp hTA
      have hTI : T ∈ Icc 0 b := Ioc_subset_Icc_self hT.2
      rcases isEmpty_or_nonempty (F.slice T).carrier with bSz | hNonempty
      · let := bSz
        let E := F.aPe T hT.1
        refine ⟨E.bJi, E.dcG, ?_⟩
        rw [univ_eq_empty_iff.mpr bSz, measure_empty,
          d7l T ⟨hT.1, hTI⟩ bSz, zero_add]
        exact bot_le
      · let := hNonempty
        let E := F.event T hT.1
        obtain ⟨L, _hL, hlim⟩ := p65 F T hT.1
          (fun t ht => aLl t ⟨E.ayz.trans ht.1,
            ht.2.le.trans hTI.2⟩)
        have hleft : 𝓝[<] T ≤ 𝓝[F.vO ∩ Iio T] T := by
          rw [← nhdsWithin_Ico_eq_nhdsLT E.ag9]
          exact nhdsWithin_mono _ (fun t ht =>
            ⟨dpI F T hT.1 ht, ht.2⟩)
        exact ⟨L, hlim.mono_left hleft,
          (bqZ T hT.1 hTI).trans
            (p66 F T hT.1 hlim)⟩)
  have hA : ∑ T ∈ A, ENNReal.ofReal (Real.exp (-(6 * T))) * loss T ≤
      m7 (F.metric 0) univ := by
    simpa only [mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] using
      (le_add_of_nonneg_left (bot_le : (0 : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp (-(6 * b))) *
          m7 (F.metric b) univ)).trans bqz
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; exact bot_le)) hA
  intro T hTS
  have hT := hS hTS
  exact (hmem T).mpr ⟨hT.1, j0v F hT.1, hT.2.2⟩
end PoincareMT.ahq
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.abq
variable {E : Type*} [Qg E] [Qq ℝ E]
noncomputable def be2
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x u v w : E) : E :=
  fderiv ℝ (fun y => ajp B y v w) x u +
      ajp B x u (ajp B x v w) -
    (fderiv ℝ (fun y => ajp B y u w) x v +
      ajp B x v (ajp B x u w))
theorem fa4
    {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (D : aO g) (x u v w : Qa ℝ (Fin n)) :
    be2 g.jd x u v w = D.curvature x u v w := by
  have hconn (a b : Qa ℝ (Fin n)) :
      D.aeZ a b = fun y => ajp g.jd y a b := by
    funext y
    exact D.bbL y a b
  simp only [be2, D.bZJ, hconn]
structure crq
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (S I : Set ℝ) where
  phase : ℝ × ℝ → E × E
  smooth : Qj ℝ ∞ phase (S ×ˢ I)
  aKG : (0 : ℝ) ∈ S
  geodesic : ∀ s ∈ S, ∀ t ∈ I,
    Qn (fun τ => phase (s, τ))
      (aMY B (phase (s, t))) t
noncomputable def dkC
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (q X : ℝ → E) (t : ℝ) : E :=
  fderiv ℝ X t 1 +
    ajp B (q t) (fderiv ℝ q t 1) (X t)
noncomputable def aTj
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {S I : Set ℝ}
    (Γ : crq B S I) (t : ℝ) : E :=
  fderiv ℝ (fun s => (Γ.phase (s, t)).1) 0 1
end PoincareMT.abq
end
end
section
set_option autoImplicit true
noncomputable section
namespace PoincareMT.abq
open Set Metric Filter
open scoped ContDiff _root_.Topology
variable {E : Type*} [Qg E] [Qq ℝ E]
variable {B : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {x : E}
namespace cO1
theorem jjC [CompleteSpace E] (D : cO1 B U x) :
    ∃ e : Qr E E,
      (0 : E) ∈ e.source ∧ e.source ⊆ D.domain ∧ (e : E → E) = D.exponential ∧
      Qj ℝ ∞ e e.source ∧ Qj ℝ ∞ e.symm e.target := by
  have hf := D.hf7.contDiffAt (D.cyL.mem_nhds D.nYw)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hfd : ContinuousAt (fderiv ℝ D.exponential) 0 :=
    (hf.fderiv_right (m := 0) (by simp)).continuousAt
  have bEO : {v : E | ∃ A : E ≃L[ℝ] E,
      (A : E →L[ℝ] E) = fderiv ℝ D.exponential v} ∈ 𝓝 0 := by
    have h := (ContinuousLinearEquiv.refl ℝ E).nhds
    change Set.range (fun A : E ≃L[ℝ] E => (A : E →L[ℝ] E)) ∈
      𝓝 (ContinuousLinearMap.id ℝ E) at h
    rw [← D.hf8.fderiv] at h
    exact hfd.preimage_mem_nhds h
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (D.cyL.mem_nhds D.nYw) bEO)
  let H := hf.toOpenPartialHomeomorph D.exponential
    (f' := ContinuousLinearEquiv.refl ℝ E) D.hf8 hn
  let e := H.restrOpen (ball 0 r) isOpen_ball
  have hsource : e.source ⊆ D.domain := fun v hv => (hsub hv.2).1
  have heq : (e : E → E) = D.exponential := rfl
  refine ⟨e, ⟨hf.mem_toOpenPartialHomeomorph_source (f' := ContinuousLinearEquiv.refl ℝ E)
    D.hf8 hn, mem_ball_self hr⟩,
    hsource, heq, ?_, ?_⟩
  · exact D.hf7.mono hsource
  · intro y hy
    have hys := e.map_target hy
    obtain ⟨A, hA⟩ := (hsub hys.2).2
    have hsmooth : Qz ℝ ∞ e (e.symm y) :=
      D.hf7.contDiffAt (D.cyL.mem_nhds (hsource hys))
    have hderiv : HasFDerivAt e (A : E →L[ℝ] E) (e.symm y) := by
      rw [hA]
      exact (hsmooth.differentiableAt hn).hasFDerivAt
    exact (e.contDiffAt_symm hy hderiv hsmooth).contDiffWithinAt
end cO1
theorem sXx [FiniteDimensional ℝ E]
    (hU : IsOpen U) (hB : Qj ℝ ∞ B U)
    (hinv : ∀ y ∈ U, (B y).IsInvertible)
    (hsymm : ∀ y ∈ U, ∀ u v, B y u v = B y v u) (hx : x ∈ U) :
    ∃ e : Qr E E,
      (0 : E) ∈ e.source ∧ e 0 = x ∧ e.target ⊆ U ∧
      Qj ℝ ∞ e e.source ∧ Qj ℝ ∞ e.symm e.target ∧
      HasFDerivAt e (ContinuousLinearMap.id ℝ E) 0 ∧
      ∃ Γ : E × ℝ → E × E,
        Qj ℝ ∞ Γ (e.source ×ˢ Ioo (-2 : ℝ) 2) ∧
        ∀ v ∈ e.source,
          Γ (v, 0) = (x, v) ∧ (Γ (v, 1)).1 = e v ∧
          ∀ t ∈ Ioo (-2 : ℝ) 2,
            (Γ (v, t)).1 ∈ U ∧
            Qn (fun s => Γ (v, s))
              (aMY B (Γ (v, t))) t := by
  obtain ⟨D⟩ := nYt hU hB hinv hsymm hx
  obtain ⟨e, hzero, hsource, heq, hsmooth, yQ⟩ := D.jjC
  have as4 : e 0 = x := by rw [heq]; exact D.nYx
  have htarget : e.target ⊆ U := by
    intro y hy
    have h := D.faW (hsource (e.map_target hy)) (t := 1) (by norm_num)
    rw [D.fE5, ← heq, e.right_inv hy] at h
    exact h
  refine ⟨e, hzero, as4, htarget, hsmooth, yQ, ?_,
    (fun p => D.trajectory p.1 p.2), ?_, ?_⟩
  · rw [heq]
    exact D.hf8
  · exact D.kOn.mono (Set.prod_mono hsource Subset.rfl)
  · intro v hv
    refine ⟨D.gob (hsource hv), ?_, ?_⟩
    · rw [D.fE5, heq]
    · intro t ht
      exact ⟨D.faW (hsource hv) ht, D.eJg (hsource hv) ht⟩
end PoincareMT.abq
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [T2Space M] in
private theorem sYr
    {γ η : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hγ : g.og γ s) (ht : t ∈ s) (heq : η =ᶠ[𝓝 t] γ) :
    ∃ p : M, ∃ q w : ℝ → Qa ℝ (Fin n),
      ∀ᶠ u in 𝓝 t,
        η u = (extChartAt (𝓡 n) p).symm (q u) ∧
        q u ∈ (extChartAt (𝓡 n) p).target ∧ Qn q (w u) u ∧
        Qn w
          (-ajp (g.c7 (extChartAt (𝓡 n) p).symm)
            (q u) (w u) (w u)) u := by
  obtain ⟨p, q, w, h⟩ := hγ t ht
  refine ⟨p, q, w, ?_⟩
  filter_upwards [h, heq] with u hu hueq
  exact ⟨hueq.trans hu.1, hu.2⟩
theorem hg6
    (g : RiemannianMetric n M) (p : M) {R : ℝ} (hR : 0 < R)
    (hcompact : Qk (closure (g.ball p R)))
    (v : Qa ℝ (Fin n))
    (hv : Real.sqrt (g.c7 (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p p) v v) < R) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
      g.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = p ∧
      Qn (fun t => extChartAt (𝓡 n) p (γ t)) v 0 ∧
      g.edist p (γ 1) ≤ ENNReal.ofReal
        (Real.sqrt (g.c7 (extChartAt (𝓡 n) p).symm
          (extChartAt (𝓡 n) p p) v v)) := by
  classical
  obtain ⟨δ, hδ, hδ1, γ₀, hγ₀, hγ₀p, nYG⟩ := g.enw p v
  let T : Set ℝ := {b | δ ≤ b ∧ ∃ γ : ℝ → M,
    g.og γ (Ioo (-δ) b) ∧ γ =ᶠ[𝓝 0] γ₀}
  have hδT : δ ∈ T := ⟨le_rfl, γ₀, hγ₀, EventuallyEq.rfl⟩
  have sYs : ∃ b ∈ T, 1 < b := by
    by_contra hnot
    have j4 : ∀ b ∈ T, b ≤ 1 := by
      intro b hb
      by_contra h
      exact hnot ⟨b, hb, lt_of_not_ge h⟩
    have hbounded : BddAbove T := ⟨1, j4⟩
    let b := sSup T
    have hδb : δ ≤ b := le_csSup hbounded hδT
    have hb1 : b ≤ 1 := csSup_le ⟨δ, hδT⟩ j4
    choose f hf using fun t (ht : t ∈ T) => ht.2
    have lV (r : ℝ) (hr : r ∈ T) (s : ℝ) (hs : s ∈ T) :
        EqOn (f r hr) (f s hs) (Ioo (-δ) (min r s)) := by
      have hzero : (0 : ℝ) ∈ Ioo (-δ) (min r s) :=
        ⟨by linarith, lt_min (hδ.trans_le hr.1) (hδ.trans_le hs.1)⟩
      exact (show g.og (f r hr) (Ioo (-δ) (min r s)) from
        fun t ht => (hf r hr).1 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
        |>.sYk
          (fun t ht => (hf s hs).1 t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩)
          isOpen_Ioo (convex_Ioo _ _).isPreconnected hzero
          ((hf r hr).2.trans (hf s hs).2.symm)
    let Γ : ℝ → M := fun t =>
      if ht : ∃ r ∈ T, t < r then
        f ht.choose ht.choose_spec.1 t
      else γ₀ t
    have hg7 (r : ℝ) (hr : r ∈ T) : EqOn Γ (f r hr) (Ioo (-δ) r) := by
      intro t ht
      have hex : ∃ s ∈ T, t < s := ⟨r, hr, ht.2⟩
      change (if h : ∃ s ∈ T, t < s then f h.choose h.choose_spec.1 t else γ₀ t) = _
      rw [dif_pos hex]
      exact lV hex.choose hex.choose_spec.1 r hr
        ⟨ht.1, lt_min hex.choose_spec.2 ht.2⟩
    have nYH (r : ℝ) (hr : r ∈ T) {t : ℝ} (ht : t ∈ Ioo (-δ) r) :
        Γ =ᶠ[𝓝 t] f r hr := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact hg7 r hr hu
    have hΓ : g.og Γ (Ioo (-δ) b) := by
      intro t ht
      obtain ⟨r, hr, htr⟩ := exists_lt_of_lt_csSup ⟨δ, hδT⟩ ht.2
      exact sYr (hf r hr).1 ⟨ht.1, htr⟩
        (nYH r hr ⟨ht.1, htr⟩)
    have hzero : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
    have acP : Γ =ᶠ[𝓝 0] γ₀ := (nYH δ hδT hzero).trans (hf δ hδT).2
    have hΓp : Γ 0 = p := acP.self_of_nhds.trans hγ₀p
    have hΓv : Qn (fun t => extChartAt (𝓡 n) p (Γ t)) v 0 :=
      nYG.congr_of_eventuallyEq (acP.mono fun _ h => congrArg _ h)
    have hΓS : MapsTo Γ (Ioo (-δ) b) (closure (g.ball p R)) := by
      intro t ht
      apply subset_closure
      have hdist := hΓ.gmi ⟨by linarith, hδ.trans_le hδb⟩ hΓp hΓv ht
      have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le.trans hb1⟩
      have htE : ENNReal.ofReal |t| ≤ 1 := by
        simpa using ENNReal.ofReal_le_ofReal ht1
      change g.edist p (Γ t) < ENNReal.ofReal R
      apply lt_of_le_of_lt (hdist.trans (mul_le_of_le_one_right' htE))
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr hv
    obtain ⟨ε, hε, η, b8W, hη⟩ :=
      g.sXV
        (by linarith : -δ < b) hΓ hcompact hΓS
    have sYt : η =ᶠ[𝓝 0] γ₀ := by
      apply EventuallyEq.trans _ acP
      filter_upwards [isOpen_Ioo.mem_nhds
        (show (0 : ℝ) ∈ Ioo (-δ) b from ⟨by linarith, hδ.trans_le hδb⟩)] with t ht
      exact b8W ht
    have hnew : b + ε ∈ T := ⟨by linarith, η, hη, sYt⟩
    have hle := le_csSup hbounded hnew
    change b + ε ≤ b at hle
    linarith
  obtain ⟨b, hb, hb1⟩ := sYs
  obtain ⟨γ, hγ, acP⟩ := hb.2
  let ε := min δ ((b - 1) / 2)
  have hε : 0 < ε := lt_min hδ (by linarith)
  have hsub : Ioo (-ε) (1 + ε) ⊆ Ioo (-δ) b := by
    intro t ht
    have heδ : ε ≤ δ := min_le_left _ _
    have heb : ε ≤ (b - 1) / 2 := min_le_right _ _
    constructor <;> linarith [ht.1, ht.2]
  have hp : γ 0 = p := acP.self_of_nhds.trans hγ₀p
  have hd : Qn (fun t => extChartAt (𝓡 n) p (γ t)) v 0 :=
    nYG.congr_of_eventuallyEq (acP.mono fun _ h => congrArg _ h)
  refine ⟨ε, hε, γ, (fun t ht => hγ t (hsub ht)), hp, hd, ?_⟩
  simpa using hγ.gmi (by constructor <;> linarith) hp hd
    (t := 1) (by constructor <;> linarith)
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.atf
variable {n : ℕ} [NeZero n]
lemma sZ5 {R : ℝ} (hR : 0 < R)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {f : Qa ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : Function.support f ⊆ Metric.ball 0 R) :
    eLpNorm f p volume ≤ ENNReal.ofReal (2 * R) *
      eLpNorm (fun x => ‖fderiv ℝ f x‖) p volume := by
  let v := EuclideanSpace.basisFun (Fin n) ℝ (0 : Fin n)
  let a := (2 * R) • v
  have ha : ‖a‖ = 2 * R := by
    simp only [a, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * R),
      v, OrthonormalBasis.norm_eq_one, mul_one]
  have hzero (x : Qa ℝ (Fin n)) (hx : f x ≠ 0) : f (x - a) = 0 := by
    by_contra hne
    have hxR : ‖x‖ < R := by simpa using hs hx
    have hyR : ‖x - a‖ < R := by simpa using hs hne
    have ht : ‖a‖ ≤ ‖x‖ + ‖x - a‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le x (x - a)
    rw [ha] at ht
    linarith
  calc
    _ ≤ eLpNorm (fun x => f x - f (x - a)) p volume := by
      apply eLpNorm_mono
      intro x
      by_cases hx : f x = 0
      · simp only [hx, norm_zero, zero_sub, norm_neg, norm_nonneg]
      · rw [hzero x hx, sub_zero]
    _ ≤ ENNReal.ofReal ‖a‖ * eLpNorm (fun x => ‖fderiv ℝ f x‖) p volume :=
      Poincare.Analysis.Sobolev.ji4
        hp hptop (hf.of_le (by simp)) a
    _ = _ := by rw [ha]
lemma nZK {R : ℝ} (hR : 0 < R)
    {f : Qa ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : Qs f) (hs : Function.support f ⊆ Metric.ball 0 R) :
    (∫ x, f x ^ 2) ≤ (2 * R) ^ 2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2 := by
  have hfl : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hd : Qu (fun x => ‖fderiv ℝ f x‖) :=
    (hf.fderiv_right (m := ∞) (by simp)).continuous.norm
  have hdl : MemLp (fun x => ‖fderiv ℝ f x‖) 2 volume :=
    hd.memLp_of_hasCompactSupport (hc.fderiv ℝ).norm
  have he := sZ5 hR (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num) hf hs
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    hdl.eLpNorm_lt_top.ne) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * R)] at hreal
  have aek := (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mpr hreal
  simpa only [mul_pow, Poincare.Analysis.Sobolev.cYk hfl,
    Poincare.Analysis.Sobolev.cYk hdl] using aek
open aO.Dirichlet
lemma nZL
    (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g)
    {R : ℝ} (hR : 0 < R) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ f : aep D (Metric.ball 0 R),
      ‖aEN D (Metric.ball 0 R) f‖ ^ 2 ≤ P *
        ∫ x, g.inner x (D.gradient f x) (D.gradient f x) ∂g.e6 := by
  let E := Qa ℝ (Fin n)
  let e := OpenPartialHomeomorph.refl E
  let K := Metric.closedBall (0 : E) R
  let ρ := g.zR id
  have heq : (e : E → E) = id := rfl
  have hK : Qk K := isCompact_closedBall 0 R
  have hρ (x : E) : Qz ℝ ∞ ρ x ∧ 0 < ρ x :=
    g.aFq contMDiffAt_id (by simpa using Function.injective_id)
  have hρc : Qu ρ := continuous_iff_continuousAt.mpr (fun x => (hρ x).1.continuousAt)
  obtain ⟨c, hc, jG⟩ := hK.exists_forall_le'
    hρc.continuousOn (fun x _ => (hρ x).2)
  obtain ⟨B, hB⟩ := hK.bddAbove_image hρc.continuousOn
  let b := max B 0
  have hb : 0 ≤ b := le_max_right _ _
  have j4 (x : E) (hx : x ∈ K) : ρ x ≤ b :=
    (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  have hpull (f : E → ℝ) : azX e f = f := by
    funext x
    simp [azX, e]
    rfl
  obtain ⟨A, hA, hder⟩ := nZM (D := D) e contMDiffOn_id
    hK (by simp [e])
  have hdensity (f : E → ℝ) (hf : Qu f) :
      (∫ x, f x ∂g.e6) = ∫ x, f x * ρ x := by
    simpa only [hpull, heq] using fFm (g := g) e
      contMDiffOn_id contMDiffOn_id hf (by simp [e])
  refine ⟨b * (2 * R) ^ 2 * A / c, by positivity, ?_⟩
  intro f
  have hf : ContDiff ℝ ∞ (f : E → ℝ) := contMDiff_iff_contDiff.mp f.smooth
  have hs : tsupport (f : E → ℝ) ⊆ K :=
    f.support_subset.trans Metric.ball_subset_closedBall
  let G : E → ℝ := fun x => g.inner x (D.gradient f x) (D.gradient f x)
  have hG : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ G := D.bBL f.smooth f.smooth
  have hGc : Qs G := D.cXZ f.hasCompactSupport f
  have hGn (x : E) : 0 ≤ G x := by
    by_cases hz : D.gradient f x = 0
    · simp [G, hz]
    · exact (g.pos x _ hz).le
  have hGi : Integrable (fun x => G x * ρ x) volume :=
    (hG.continuous.mul hρc).integrable_of_hasCompactSupport hGc.mul_right
  have hfi : Integrable (fun x => f x ^ 2) volume :=
    (hf.continuous.pow 2).integrable_of_hasCompactSupport
      (by simpa only [pow_two] using
        (f.hasCompactSupport.mul_right : Qs (fun x => f x * f x)))
  have hpoint (x : E) : c * ‖fderiv ℝ (f : E → ℝ) x‖ ^ 2 ≤ A * (G x * ρ x) := by
    by_cases hx : x ∈ K
    · have hd : ‖fderiv ℝ (f : E → ℝ) x‖ ^ 2 ≤ A * G x := by
        have hd := hder f f.smooth x hx
        rw [hpull] at hd
        exact hd
      have hl := jG x hx
      nlinarith [mul_le_mul_of_nonneg_left hd hc.le,
        mul_le_mul_of_nonneg_left hl (mul_nonneg hA (hGn x))]
    · have hz : fderiv ℝ (f : E → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport
          (fun ht => hx (hs (tsupport_fderiv_subset ℝ ht)))
      rw [hz, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg hA (mul_nonneg (hGn x) (hρ x).2.le)
  have oR := integral_mono_of_nonneg
    (Eventually.of_forall fun x => mul_nonneg hc.le (sq_nonneg _))
    (hGi.const_mul A) (Eventually.of_forall hpoint)
  rw [integral_const_mul, integral_const_mul, ← hdensity G hG.continuous] at oR
  have ckC : (∫ x, ‖fderiv ℝ (f : E → ℝ) x‖ ^ 2) ≤
      A / c * ∫ x, G x ∂g.e6 := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using oR)
  have hvol : (∫ x, f x ^ 2 ∂g.e6) ≤ b * ∫ x, f x ^ 2 := by
    rw [hdensity (fun x => f x ^ 2) (by fun_prop)]
    have ckH (x : E) : f x ^ 2 * ρ x ≤ b * f x ^ 2 := by
      by_cases hx : x ∈ K
      · nlinarith [mul_le_mul_of_nonneg_left (j4 x hx) (sq_nonneg (f x))]
      · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))
        simp [hz]
    simpa only [integral_const_mul] using integral_mono_of_nonneg
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hρ x).2.le)
      (hfi.const_mul b) (Eventually.of_forall ckH)
  have hp := nZK hR hf f.hasCompactSupport
    ((subset_tsupport (f : E → ℝ)).trans f.support_subset)
  calc
    ‖aEN D (Metric.ball 0 R) f‖ ^ 2 = ∫ x, f x ^ 2 ∂g.e6 := by
      rw [← real_inner_self_eq_norm_sq, d3v]
      simp only [pow_two]
    _ ≤ b * ∫ x, f x ^ 2 := hvol
    _ ≤ b * ((2 * R) ^ 2 * ∫ x, ‖fderiv ℝ (f : E → ℝ) x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hp hb
    _ ≤ b * ((2 * R) ^ 2 * (A / c * ∫ x, G x ∂g.e6)) := by
      gcongr
    _ = _ := by dsimp [G]; ring
end PoincareMT.atf
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace Topology Bundle
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qh M] [Qo M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
theorem e9R {U V ψ : M → ℝ}
    (hΩ : IsOpen Ω) (hUV : U =ᵐ[g.e6.restrict Ω] V)
    (hψ : tsupport ψ ⊆ Ω) :
    (∫ x, ψ x * U x ∂g.e6) =
      ∫ x, ψ x * V x ∂g.e6 := by
  apply integral_congr_ae
  have h := (ae_restrict_iff' hΩ.measurableSet).mp hUV
  filter_upwards [h] with x hx
  by_cases hxΩ : x ∈ Ω
  · rw [hx hxΩ]
  · have hxψ : x ∉ tsupport ψ := fun h => hxΩ (hψ h)
    simp [image_eq_zero_of_notMem_tsupport hxψ]
theorem sIx
    (hΩ : IsOpen Ω) (u : aeI D Ω) (lambda : ℝ)
    (bxu : ∀ v : aeI D Ω,
      ⟪u, v⟫_ℝ = (1 + lambda) * ⟪toL2 D Ω u, toL2 D Ω v⟫_ℝ)
    {U : M → ℝ} (hU : U =ᵐ[g.e6.restrict Ω] (toL2 D Ω u : M → ℝ))
    (f : aep D Ω) :
    (∫ x, D.laplacian f x * U x ∂g.e6) =
      -lambda * ∫ x, f x * U x ∂g.e6 := by
  rw [e9R hΩ hU
    ((D.cyq f).trans f.support_subset),
    e9R hΩ hU f.support_subset]
  exact sIy u lambda bxu f
theorem g8A {f h : M → ℝ}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hh : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ h)
    (hfc : Qs f) (hhc : Qs h) :
    (∫ x, f x * D.laplacian h x ∂g.e6) =
      ∫ x, h x * D.laplacian f x ∂g.e6 := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [kKM hf hh hfc,
    kKM hh hf hhc]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  change inner ℝ (D.gradient f x) (D.gradient h x) =
    inner ℝ (D.gradient h x) (D.gradient f x)
  exact real_inner_comm _ _
omit [Qh M] [Qo M] in
theorem dMM (hΩ : IsOpen Ω) {U : M → ℝ}
    (hU : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ U Ω) {x : M} (hx : x ∈ Ω) :
    ∃ V : M → ℝ, Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ V ∧
      Qs V ∧ tsupport V ⊆ Ω ∧ V =ᶠ[𝓝 x] U := by
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.mp
    (hΩ.mem_nhds hx)
  refine ⟨fun y => b y * U y, ?_, b.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans hb, ?_⟩
  · apply contMDiff_of_tsupport
    intro y hy
    have hyΩ := hb (tsupport_mul_subset_left hy)
    exact b.contMDiffAt.mul (hU.contMDiffAt (hΩ.mem_nhds hyΩ))
  · filter_upwards [b.eventuallyEq_one] with y hy
    simp [hy]
theorem b9a : g.e6.IsOpenPosMeasure := by
  constructor
  intro W hW bxy hzero
  obtain ⟨x, hx⟩ := bxy
  let e := (chartAt (Qa ℝ (Fin n)) x).symm
  have he : Qm (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart_symm
  have hei : Qm (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart
  let S := e.source ∩ e ⁻¹' W
  have hS : IsOpen S := e.isOpen_inter_preimage hW
  have hSne : S.Nonempty := by
    refine ⟨e.symm x, e.map_target (mem_chart_source _ _), ?_⟩
    simpa only [mem_preimage, e.right_inv (mem_chart_source _ _)] using hx
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hd (y) (hy : y ∈ S) := g.aFq
    (he.contMDiffAt (e.open_source.mem_nhds hy.1)) (hD.mfderiv_injective hy.1)
  have hcont : Qi (fun y => ENNReal.ofReal (g.zR e y)) S :=
    fun y hy => (ENNReal.continuous_ofReal.continuousAt.comp (hd y hy).1.continuousAt).continuousWithinAt
  have hvol : g.e6 (e '' S) = 0 :=
    measure_mono_null (by rintro _ ⟨y, hy, rfl⟩; exact hy.2) hzero
  rw [g.cYg e he hei
    hS.measurableSet inter_subset_left] at hvol
  have hae := (setLIntegral_eq_zero_iff' hS.measurableSet
    (hcont.aemeasurable hS.measurableSet)).mp hvol
  have aag : volume S = 0 := by
    apply measure_mono_null (t := {y | ¬ (y ∈ S → ENNReal.ofReal
      (g.zR e y) = 0)}) ?_ (ae_iff.mp hae)
    intro y hy hz
    exact (ENNReal.ofReal_pos.mpr (hd y hy).2).ne' (hz hy)
  exact hS.measure_ne_zero volume hSne aag
theorem sIz
    (hΩ : IsOpen Ω) (u : aeI D Ω) (lambda : ℝ)
    (bxu : ∀ v : aeI D Ω,
      ⟪u, v⟫_ℝ = (1 + lambda) * ⟪toL2 D Ω u, toL2 D Ω v⟫_ℝ)
    {U : M → ℝ} (hUs : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ U Ω)
    (hU : U =ᵐ[g.e6.restrict Ω] (toL2 D Ω u : M → ℝ)) :
    ∀ x ∈ Ω, -D.laplacian U x = lambda * U x := by
  intro x hx
  obtain ⟨V, hVs, hVc, -, hVU⟩ := dMM hΩ hUs hx
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.mp
    (inter_mem (hΩ.mem_nhds hx) hVU)
  let R : M → ℝ := fun y => D.laplacian V y + lambda * V y
  have hRs : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ R :=
    (D.bBM hVs).add (contMDiff_const.mul hVs)
  let f : aep D Ω := ⟨fun y => b y * R y,
    b.contMDiff.mul hRs, b.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans (fun y hy => (hb hy).1)⟩
  have af3 (ψ : M → ℝ) (hψ : tsupport ψ ⊆ tsupport (f : M → ℝ)) :
      (∫ y, ψ y * U y ∂g.e6) = ∫ y, ψ y * V y ∂g.e6 := by
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ tsupport ψ
    · rw [(hb (tsupport_mul_subset_left (hψ hy))).2]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have aaj := sIx hΩ u lambda bxu hU f
  rw [af3 (D.laplacian f) (D.cyq f), af3 f subset_rfl] at aaj
  have alh := g8A (D := D)
    f.smooth hVs f.hasCompactSupport hVc
  have hzero : (∫ y, b y * (R y * R y) ∂g.e6) = 0 := by
    have hi : Integrable (fun y => f y * D.laplacian V y) g.e6 :=
      D.c67 f.smooth hVs f.hasCompactSupport
    have hj : Integrable (fun y => f y * V y) g.e6 :=
      (f.smooth.continuous.mul hVs.continuous).integrable_of_hasCompactSupport
        f.hasCompactSupport.mul_right
    calc
      _ = ∫ y, f y * D.laplacian V y + lambda * (f y * V y) ∂g.e6 := by
        congr 1
        funext y
        change b y * (R y * R y) = (b y * R y) * D.laplacian V y +
          lambda * ((b y * R y) * V y)
        dsimp only [R]
        ring
      _ = (∫ y, f y * D.laplacian V y ∂g.e6) +
          lambda * ∫ y, f y * V y ∂g.e6 := by
        rw [integral_add hi (hj.const_mul lambda), integral_const_mul]
      _ = 0 := by
        rw [alh]
        have hcomm : (∫ y, V y * D.laplacian f y ∂g.e6) =
            ∫ y, D.laplacian f y * V y ∂g.e6 := by
          congr 1
          funext y
          ring
        rw [hcomm, aaj]
        ring
  have hRx : R x = 0 := by
    by_contra hRx
    let : g.e6.IsOpenPosMeasure := b9a
    have hpos := integral_pos_of_integrable_nonneg_nonzero (μ := g.e6)
      (b.continuous.mul (hRs.continuous.mul hRs.continuous))
      ((b.continuous.mul (hRs.continuous.mul hRs.continuous)).integrable_of_hasCompactSupport
        b.hasCompactSupport.mul_right)
      (fun y => mul_nonneg b.nonneg (mul_self_nonneg (R y)))
      (x := x) (by simpa only [Pi.mul_apply, b.eq_one, one_mul] using mul_ne_zero hRx hRx)
    exact hpos.ne' hzero
  have bgJ := D.aUf hVU
  have sIA := hVU.eq_of_nhds
  dsimp only [R] at hRx
  rw [bgJ, sIA] at hRx
  linarith
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace ENNReal
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qb M]
  [Qh M] [Qo M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem kKU
    (g : RiemannianMetric n M)
    (e : Qr (Qa ℝ (Fin n)) M)
    (he : Qm (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qm (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {f : M → ℝ} (hf : Measurable f) :
    (∫ y in e.target, f y ∂g.e6) =
      ∫ x in e.source, f (e x) * g.zR e x := by
  have hmap := g.dxu e he hei
  have hm : AEStronglyMeasurable (fun x => f (e x))
      ((g.e6.restrict e.target).map e.symm) := by
    rw [hmap]
    exact (hf.comp_aemeasurable
      (e.continuousOn.aemeasurable e.open_source.measurableSet)).aestronglyMeasurable
  have hi := integral_map (e.symm.continuousOn.aemeasurable e.open_target.measurableSet) hm
  have hid : (∫ y in e.target, f (e (e.symm y)) ∂g.e6) =
      ∫ y in e.target, f y ∂g.e6 :=
    setIntegral_congr_fun e.open_target.measurableSet (fun y hy => congrArg f (e.right_inv hy))
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ : Qi (g.zR e) e.source := by
    intro x hx
    exact (g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds hx))
      (hD.mfderiv_injective hx)).1.continuousAt.continuousWithinAt
  change (∫ x, f (e x) ∂(g.e6.restrict e.target).map e.symm) =
    (∫ y in e.target, f (e (e.symm y)) ∂g.e6) at hi
  rw [hid, hmap] at hi
  rw [← hi]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (μ := volume) (f := fun x => ENNReal.ofReal (g.zR e x))
    (s := e.source)
    ((ENNReal.continuous_ofReal.comp_continuousOn hρ).aemeasurable
      e.open_source.measurableSet)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (fun x => f (e x)) e.open_source.measurableSet]
  apply setIntegral_congr_fun e.open_source.measurableSet
  intro x hx
  simp [zR, ENNReal.toReal_ofReal, Real.sqrt_nonneg,
    smul_eq_mul, mul_comm]
theorem sIP
    (g : RiemannianMetric n M)
    (e : Qr (Qa ℝ (Fin n)) M)
    (he : Qm (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qm (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (v : Lp ℝ 2 g.e6) :
    MemLp (fun x => v (e x)) 2
      ((volume.withDensity (fun x => ENNReal.ofReal (g.zR e x))).restrict
        e.source) := by
  rw [← g.dxu e he hei]
  have hm : AEStronglyMeasurable (fun x => v (e x))
      ((g.e6.restrict e.target).map e.symm) := by
    rw [g.dxu e he hei]
    exact ((Lp.stronglyMeasurable v).measurable.comp_aemeasurable
      (e.continuousOn.aemeasurable e.open_source.measurableSet)).aestronglyMeasurable
  apply (memLp_map_measure_iff hm
    (e.symm.continuousOn.aemeasurable e.open_target.measurableSet)).mpr
  apply MemLp.ae_eq (hf_Lp := (Lp.memLp v).restrict e.target)
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
  simp only [Function.comp_apply, e.right_inv hy]
theorem kKW
    (g : RiemannianMetric n M)
    (e : Qr (Qa ℝ (Fin n)) M)
    (he : Qm (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qm (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (v : Lp ℝ 2 g.e6)
    {K : Set (Qa ℝ (Fin n))} (hK : Qk K) (hKs : K ⊆ e.source) :
    MemLp (fun x => v (e x)) 2 (volume.restrict K) := by
  obtain hKe | hKne := K.eq_empty_or_nonempty
  · simp [hKe]
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ (x) (hx : x ∈ K) := g.aFq
    (he.contMDiffAt (e.open_source.mem_nhds (hKs hx))) (hD.mfderiv_injective (hKs hx))
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hKne
    (fun y hy => (hρ y hy).1.continuousAt.continuousWithinAt)
  let c := ENNReal.ofReal (g.zR e x)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (hρ x hx).2).ne'
  have hct : c ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have aE4 : c • volume.restrict K ≤
      (volume.withDensity (fun y => ENNReal.ofReal (g.zR e y))).restrict
        e.source := by
    calc
      _ = (volume.restrict K).withDensity (fun _ => c) := withDensity_const c |>.symm
      _ ≤ (volume.restrict K).withDensity
          (fun y => ENNReal.ofReal (g.zR e y)) := by
        apply withDensity_mono
        filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
        exact ENNReal.ofReal_le_ofReal (hmin hy)
      _ = (volume.withDensity
          (fun y => ENNReal.ofReal (g.zR e y))).restrict K :=
        (restrict_withDensity hK.measurableSet _).symm
      _ ≤ _ := Measure.restrict_mono hKs le_rfl
  have hbound := smul_le_smul_left c⁻¹ aE4
  rw [smul_smul, ENNReal.inv_mul_cancel hc hct, one_smul] at hbound
  exact (g.sIP e he hei v).of_measure_le_smul
    (ENNReal.inv_ne_top.mpr hc) hbound
end PoincareMT.RiemannianMetric
namespace PoincareMT.aO.Dirichlet
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
def dMt (g : RiemannianMetric n M)
    (X : (x : M) → Qd (𝓡 n) x) (x : M) : ℝ :=
  (1 + g.inner x (X x) (X x))⁻¹
theorem g7H (g : RiemannianMetric n M)
    (X : (x : M) → Qd (𝓡 n) x) (x : M) :
    0 < g.dMt X x := by
  have hinner : 0 ≤ g.inner x (X x) (X x) := by
    by_cases h : X x = 0
    · simp [h]
    · exact (g.pos x (X x) h).le
  exact inv_pos.mpr (by linarith)
theorem kIA (g : RiemannianMetric n M)
    {X : (x : M) → Qd (𝓡 n) x}
    (hX : Ql (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X)) :
    Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (g.dMt X) := by
  intro x
  have hi := ((g.contMDiff x).clm_bundle_apply (hX x)).clm_bundle_apply (hX x)
  have he : Qv (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (X y) (X y)) x := by
    simpa using (contMDiffAt_totalSpace.mp hi).2
  have hne : 1 + g.inner x (X x) (X x) ≠ 0 := by
    intro hz
    have hp := g.g7H X x
    simp only [dMt, hz, inv_zero, lt_self_iff_false] at hp
  exact ((contDiffAt_inv ℝ hne).contMDiffAt.comp x
    (contMDiffAt_const.add he))
theorem kIB (g : RiemannianMetric n M)
    (X : (x : M) → Qd (𝓡 n) x) (x : M) :
    g.cV x (g.dMt X x • X x) ≤ 1 := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change ‖g.dMt X x • X x‖ ≤ 1
  rw [norm_smul, Real.norm_of_nonneg (g.g7H X x).le]
  change (1 + inner ℝ (X x) (X x))⁻¹ * ‖X x‖ ≤ 1
  rw [real_inner_self_eq_norm_sq, ← div_eq_inv_mul]
  apply (div_le_one (by positivity : 0 < 1 + ‖X x‖ ^ 2)).mpr
  nlinarith [sq_nonneg (‖X x‖ - 1)]
theorem sB7 [T3Space M]
    (g : RiemannianMetric n M) (hc : mC g)
    {X : (x : M) → Qd (𝓡 n) x}
    (hX : Ql (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X)) :
    ∃ Φ : ℝ → M → M,
      (∀ x, Φ 0 x = x) ∧
      (∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x)
        (fun y => g.dMt X y • X y)) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      Ql (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ) := by
  apply g.kIC hc
    (fun x => ((g.kIA hX) x).smul_section (hX x))
    zero_le_one
  exact g.kIB X
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qh M] [Qo M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
theorem tnl
    (e : Qr (Qa ℝ (Fin n)) M)
    (he : Qm (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qm (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set M} (hK : Qk K) (hKs : K ⊆ e.target)
    (f : ℕ → aep D Ω) (hf : ∀ k, tsupport (f k : M → ℝ) ⊆ K)
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ k, ‖f k‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun k => aEN D Ω (f (φ k))) := by
  obtain ⟨A, hA, hAb⟩ := tnm (D := D) (Ω := Ω) e he hei hK hKs
  obtain ⟨B, hB, hBb⟩ := tnn
    (D := D) (Ω := Ω) e he hei hK hKs
  have hn (k : ℕ) : ‖f k‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR).mpr (hb k)
  obtain ⟨φ, hφ, hc⟩ := Poincare.Analysis.Sobolev.tno
    (hK.image_of_continuousOn (e.symm.continuousOn.mono hKs))
    (fun k => (eo5 e he (f k).smooth (f k).hasCompactSupport
      ((hf k).trans hKs)).of_le (by simp))
    (fun k => (fb0 e (f k).hasCompactSupport
      ((hf k).trans hKs)).trans (image_mono (hf k)))
    (fun k => (f k).dyM e he ((hf k).trans hKs))
    (fun k => (hAb (f k) (hf k)).trans (mul_le_mul_of_nonneg_left (hn k) hA))
    (fun k => (hBb (f k) (hf k)).trans (mul_le_mul_of_nonneg_left (hn k) hB))
  exact ⟨φ, hφ, tnp e he hei hK hKs
    (fun k => f (φ k)) (fun k => hf (φ k)) hc⟩
theorem tnj
    (e : Qr (Qa ℝ (Fin n)) M)
    (he : Qm (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qm (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (χ : M → ℝ) (hχ : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hc : Qs χ) (hs : tsupport χ ⊆ e.target) :
    IsCompactOperator ((d4M D Ω).comp (hD9 D Ω χ hχ hc)) := by
  apply Poincare.Analysis.Dirichlet.tnq
  intro f hf
  obtain ⟨C, hC, hbound⟩ := kTo (D := D) (Ω := Ω) χ hχ hc
  obtain ⟨φ, hφ, hlim⟩ := tnl e he hei hc hs
    (fun k => (f k).a2G χ hχ) (fun k => (f k).fGL χ hχ)
    hC (fun k => (hbound (f k)).trans (by nlinarith [hf k]))
  exact ⟨φ, hφ, hlim⟩
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory UniformSpace
open scoped Manifold ContDiff Bundle InnerProductSpace
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qh M] [Qo M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
omit [Qh M] [Qo M] in
set_option backward.isDefEq.respectTransparency false in
private theorem tl6 (g : RiemannianMetric n M)
    (hΩ : IsOpen Ω) (hcompact : Qk (closure Ω)) : IsSigmaCompact Ω := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Qc M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Qc Ω := hΩ.locallyCompactSpace
  let : SecondCountableTopology Ω :=
    (hcompact.isSeparable.mono subset_closure).secondCountableTopology
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
theorem tl7 (f : Lp ℝ 2 (g.e6.restrict Ω))
    (φ : aep D Ω) :
    ⟪f, toDomainL2 D Ω (φ : aeI D Ω)⟫_ℝ =
      ∫ x in Ω, φ x * f x ∂g.e6 := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hφ : (aEN D Ω φ : M → ℝ) =ᵐ[g.e6] φ := φ.memLp.coeFn_toLp
  filter_upwards [toDomainL2_ae (φ : aeI D Ω), ae_restrict_of_ae hφ]
    with x hx hy
  rw [toL2_coe] at hx
  change inner ℝ (f x) (toDomainL2 D Ω (φ : aeI D Ω) x) = φ x * f x
  rw [hx, hy]
  rfl
theorem tl0
    (hΩ : IsOpen Ω) (hcompact : Qk (closure Ω))
    (f : Lp ℝ 2 (g.e6.restrict Ω))
    (hf : ∀ φ : aep D Ω,
      ⟪f, toDomainL2 D Ω (φ : aeI D Ω)⟫_ℝ = 0) : f = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hloc : LocallyIntegrableOn (f : M → ℝ) Ω (g.e6.restrict Ω) :=
    ((Lp.memLp f).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  have hzero := hΩ.ae_eq_zero_of_integral_contMDiff_smul_eq_zero' (𝓡 n)
    (tl6 g hΩ hcompact) hloc
    (fun φ hφ hc hs => by
      let ψ : aep D Ω := ⟨φ, hφ, hc, hs⟩
      have ht := (tl7 f ψ).symm.trans (hf ψ)
      simpa only [smul_eq_mul] using ht)
  filter_upwards [hzero, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
  exact hx hxΩ
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory UniformSpace
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qh M] [Qo M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
theorem n8Z (hc : Qk (closure Ω))
    (χ : M → ℝ) (hχ : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) :
    ∃ C ≥ 0, ∀ f : aep D Ω, ‖f.a2G χ hχ‖ ≤ C * ‖f‖ := by
  classical
  obtain ⟨s, ρ, hρc, _⟩ := n80 (n := n) hc
  let A : aep D Ω →L[ℝ] aep D Ω :=
    ∑ i, hD9 D Ω (fun x => ρ i x * χ x)
      ((ρ i).contMDiff.mul hχ) ((hρc i).mul_right)
  have hA (f : aep D Ω) : A f = f.a2G χ hχ := by
    have h := (f.a2G χ hχ).n81 ρ subset_closure
    convert h using 1
    simp only [A, sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Subtype.ext
    funext x
    exact mul_assoc _ _ _
  exact ⟨‖A‖, norm_nonneg A, fun f => by rw [← hA]; exact A.le_opNorm f⟩
def n82 (D : aO g) (Ω : Set M)
    (hc : Qk (closure Ω)) (χ : M → ℝ)
    (hχ : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) :
    aep D Ω →L[ℝ] aep D Ω :=
  (n83 D Ω χ hχ).mkContinuous
    (n8Z (D := D) hc χ hχ).choose
    (n8Z (D := D) hc χ hχ).choose_spec.2
@[simp] theorem aeZF (hc : IsCompact (closure Ω))
    (χ : M → ℝ) (hχ : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (f : aep D Ω) :
    n82 D Ω hc χ hχ f = f.a2G χ hχ := rfl
def eo4 (D : aO g) (Ω : Set M)
    (hc : Qk (closure Ω)) (χ : M → ℝ)
    (hχ : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) : aeI D Ω →L[ℝ] aeI D Ω :=
  Poincare.Analysis.Dirichlet.completionMap
    (Completion.toComplL.comp (n82 D Ω hc χ hχ))
@[simp] theorem n8Y (hc : IsCompact (closure Ω))
    (χ : M → ℝ) (hχ : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (f : aep D Ω) :
    eo4 D Ω hc χ hχ (f : aeI D Ω) =
      (f.a2G χ hχ : aeI D Ω) := by
  simp [eo4]
private def gp6 {X : Type*} [Qh X] {μ : Measure X}
    (a : X → ℝ) (ha : AEStronglyMeasurable a μ) (C : ℝ)
    (hC : ∀ᵐ x ∂μ, ‖a x‖ ≤ C) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  have hm (f : Lp ℝ 2 μ) : MemLp (fun x => a x * f x) 2 μ :=
    (Lp.memLp f).of_le_mul (ha.mul (Lp.aestronglyMeasurable f))
      (hC.mono fun x hx => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  exact LinearMap.mkContinuous
    { toFun := fun f => (hm f).toLp _
      map_add' := by
        intro f g
        apply Lp.ext
        grw [MemLp.coeFn_toLp, Lp.coeFn_add, MemLp.coeFn_toLp, MemLp.coeFn_toLp]
        filter_upwards [Lp.coeFn_add f g] with x hx
        simp only [hx, Pi.add_apply, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        grw [MemLp.coeFn_toLp, Lp.coeFn_smul, MemLp.coeFn_toLp]
        filter_upwards [Lp.coeFn_smul c f] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    C (fun f => Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [(hm f).coeFn_toLp, hC] with x hx hax
      change ‖((hm f).toLp _) x‖ ≤ C * ‖f x‖
      rw [hx, norm_mul]
      exact mul_le_mul_of_nonneg_right hax (norm_nonneg _))
private theorem kTm {X : Type*} [Qh X] {μ : Measure X}
    (a : X → ℝ) (ha : AEStronglyMeasurable a μ) (C : ℝ)
    (hC : ∀ᵐ x ∂μ, ‖a x‖ ≤ C) (f : Lp ℝ 2 μ) :
    (gp6 a ha C hC f : X → ℝ) =ᵐ[μ] fun x => a x * f x := by
  have hm : MemLp (fun x => a x * f x) 2 μ :=
    (Lp.memLp f).of_le_mul (ha.mul (Lp.aestronglyMeasurable f))
      (hC.mono fun x hx => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  exact hm.coeFn_toLp
private theorem n84 (hΩ : IsOpen Ω) (hc : Qk (closure Ω))
    (χ : M → ℝ) (hχ : Qu χ) :
    ∃ C : ℝ, ∀ᵐ x ∂g.e6.restrict Ω, ‖χ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hχ.continuousOn
  exact ⟨C, (ae_restrict_mem hΩ.measurableSet).mono fun x hx => hC x (subset_closure hx)⟩
def eo3 (g : RiemannianMetric n M) (Ω : Set M)
    (hΩ : IsOpen Ω) (hc : Qk (closure Ω)) (χ : M → ℝ) (hχ : Qu χ) :
    Lp ℝ 2 (g.e6.restrict Ω) →L[ℝ] Lp ℝ 2 (g.e6.restrict Ω) :=
  gp6 χ hχ.aestronglyMeasurable
    (n84 (g := g) hΩ hc χ hχ).choose
    (n84 (g := g) hΩ hc χ hχ).choose_spec
theorem hEh (hΩ : IsOpen Ω) (hc : Qk (closure Ω))
    (χ : M → ℝ) (hχ : Qu χ) (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    (eo3 g Ω hΩ hc χ hχ f : M → ℝ) =ᵐ[g.e6.restrict Ω]
      fun x => χ x * f x :=
  kTm _ _ _ _ _
theorem tkV (hΩ : IsOpen Ω) (hc : Qk (closure Ω))
    (χ : M → ℝ) (hχ : Qu χ) (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    MemLp (fun x => χ x * f x) 2 (g.e6.restrict Ω) :=
  MemLp.ae_eq (hEh hΩ hc χ hχ f)
    (Lp.memLp (eo3 g Ω hΩ hc χ hχ f))
theorem tnb (hΩ : IsOpen Ω) (hc : Qk (closure Ω))
    (χ : M → ℝ) (hχ : Qu χ) (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    ‖eo3 g Ω hΩ hc χ hχ f‖ =
      (eLpNorm (fun x => χ x * f x) 2 (g.e6.restrict Ω)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (hEh hΩ hc χ hχ f)]
theorem tm9 (hΩ : IsOpen Ω) (hc : Qk (closure Ω))
    (χ : M → ℝ) (hχ : Qu χ) (f k : Lp ℝ 2 (g.e6.restrict Ω)) :
    ⟪eo3 g Ω hΩ hc χ hχ f, k⟫_ℝ =
      ⟪f, eo3 g Ω hΩ hc χ hχ k⟫_ℝ := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hEh hΩ hc χ hχ f, hEh hΩ hc χ hχ k]
    with x hf hk
  simp only [hf, hk, RCLike.inner_apply, conj_trivial]
  ring
theorem toDomainL2_energyMulSmooth (hΩ : IsOpen Ω) (hc : Qk (closure Ω))
    (χ : M → ℝ) (hχ : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (u : aeI D Ω) :
    toDomainL2 D Ω (eo4 D Ω hc χ hχ u) =
      eo3 g Ω hΩ hc χ hχ.continuous (toDomainL2 D Ω u) := by
  induction u using Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((toDomainL2 D Ω).continuous.comp (eo4 D Ω hc χ hχ).continuous)
      ((eo3 g Ω hΩ hc χ hχ.continuous).continuous.comp (toDomainL2 D Ω).continuous)
  | ih f =>
    rw [n8Y]
    apply Lp.ext
    filter_upwards [toDomainL2_ae (f.a2G χ hχ : aeI D Ω),
      toDomainL2_ae (f : aeI D Ω),
      hEh hΩ hc χ hχ.continuous (toDomainL2 D Ω f),
      ae_restrict_of_ae (f.a2G χ hχ).memLp.coeFn_toLp,
      ae_restrict_of_ae f.memLp.coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅
    rw [h₃, h₁, h₂, toL2_coe, toL2_coe]
    exact h₄.trans (congrArg (fun y : ℝ => χ x * y) h₅.symm)
end PoincareMT.aO.Dirichlet
end
end
section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qh M] [Qo M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [PreconnectedSpace M] {g : RiemannianMetric n M}
omit [PreconnectedSpace M] in
private lemma n7C {f : M → ℝ} {S : Set M}
    (hS : g.e6 S < ⊤) {B : ℝ}
    (hB : ∀ x ∈ S, ‖f x‖ ≤ B) (hout : ∀ x ∉ S, f x = 0) :
    (∫ x, f x ∂g.e6) ≤ B * (g.e6 S).toReal := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  exact (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const hS hB)
theorem thM (D : aO g)
    {F : ℝ × M → ℝ}
    (hF : Qm (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    (hFc : Qi F (Ici 0 ×ˢ univ))
    (alz : ∀ t, 0 < t → ∀ x, Qn (fun s ↦ F (s, x))
      (D.laplacian (fun y ↦ F (t, y)) x) t)
    {η : M → ℝ} (hη : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    (hηc : Qs η) (a1o : ∀ x, η x ∈ Icc 0 1)
    {S : Set M} (hS : g.e6 S < ⊤) (hηS : tsupport η ⊆ S)
    {L B b : ℝ} (hB : 0 ≤ B) (hb : 0 < b)
    (oR : ∀ x, g.inner x (D.gradient η x) (D.gradient η x) ≤ L)
    (hbound : ∀ t ∈ Icc 0 b, ∀ x ∈ S, |F (t, x)| ≤ B) :
    (∫ t in 0..b, ∫ x, η x ^ 2 * g.inner x
      (D.gradient (fun y ↦ F (t, y)) x) (D.gradient (fun y ↦ F (t, y)) x)
      ∂g.e6) ≤ B ^ 2 * (1 + 4 * b * L) * (g.e6 S).toReal := by
  let W : ℝ → ℝ := fun t ↦ ∫ x, F (t, x) ^ 2 *
    g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6
  have ckR (x : M) : 0 ≤ g.inner x (D.gradient η x) (D.gradient η x) := by
    by_cases h : D.gradient η x = 0
    · simp [h]
    · exact (g.pos x _ h).le
  have hsq (t : ℝ) (ht : t ∈ Icc 0 b) (x : M) (hx : x ∈ S) :
      F (t, x) ^ 2 ≤ B ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr (hbound t ht x hx)
  have hE : (∫ x, η x ^ 2 * F (0, x) ^ 2 ∂g.e6) ≤
      B ^ 2 * (g.e6 S).toReal := by
    apply n7C hS
    · intro x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have boi : η x ^ 2 ≤ 1 := by nlinarith [(a1o x).1, (a1o x).2]
      exact (mul_le_mul_of_nonneg_right boi (sq_nonneg _)).trans
        (by simpa using hsq 0 ⟨le_rfl, hb.le⟩ x hx)
    · intro x hx
      have hxs : x ∉ tsupport η := fun h ↦ hx (hηS h)
      simp [image_eq_zero_of_notMem_tsupport hxs]
  have hW (t : ℝ) (ht : t ∈ Icc 0 b) :
      W t ≤ (B ^ 2 * L) * (g.e6 S).toReal := by
    apply n7C hS
    · intro x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (ckR x))]
      exact mul_le_mul (hsq t ht x hx) (oR x) (ckR x) (sq_nonneg _)
    · intro x hx
      have hxs : x ∉ tsupport η := fun h ↦ hx (hηS h)
      simp [D.bVB hxs]
  have hWc : Qi W (Icc 0 b) := by
    apply (continuousOn_integral_of_compact_support hηc.isCompact ?_ ?_).mono
      (fun _ ht ↦ ht.1 : Icc (0 : ℝ) b ⊆ Ici 0)
    · exact (hFc.pow 2).mul
        ((D.bsj hη hη).comp continuous_snd).continuousOn
    · intro t x _ hx
      simp [D.bVB hx]
  have hWi : IntervalIntegrable W volume 0 b := hWc.intervalIntegrable_of_Icc hb.le
  have hi := intervalIntegral.integral_mono_on hb.le hWi intervalIntegrable_const hW
  rw [intervalIntegral.integral_const] at hi
  simp only [sub_zero, smul_eq_mul] at hi
  have he := (D.n7y hF hFc alz hη hηc hb).2
  change _ ≤ _ + 4 * ∫ t in 0..b, W t at he
  calc
    _ ≤ (∫ x, η x ^ 2 * F (0, x) ^ 2 ∂g.e6) + 4 * ∫ t in 0..b, W t := he
    _ ≤ B ^ 2 * (g.e6 S).toReal +
        4 * (b * ((B ^ 2 * L) * (g.e6 S).toReal)) := by linarith
    _ = _ := by ring
theorem thN (D : aO g)
    (hcomplete : mC g) (O : M)
    {F : ℝ × M → ℝ}
    (hF : Qm (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    (hFc : Qi F (Ici 0 ×ˢ univ))
    (alz : ∀ t, 0 < t → ∀ x, Qn (fun s ↦ F (s, x))
      (D.laplacian (fun y ↦ F (t, y)) x) t)
    {A b R : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hR : 1 ≤ R)
    (hbound : ∀ t ∈ Icc 0 b, ∀ x, |F (t, x)| ≤ (g.edist O x).toReal + A) :
    ∃ η : M → ℝ, Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ η ∧ Qs η ∧
      (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x, (g.edist O x).toReal ≤ R → η x = 1) ∧
      (∫ t in 0..b, ∫ x, η x ^ 2 * g.inner x
        (D.gradient (fun y ↦ F (t, y)) x) (D.gradient (fun y ↦ F (t, y)) x)
        ∂g.e6) ≤ (5 * R + A) ^ 2 *
          (1 + 4 * b * (bOC / R) ^ 2) *
          (g.e6 {x | (g.edist O x).toReal ≤ 5 * R}).toReal := by
  obtain ⟨η, hη, hc, hr, hone, hs, hg⟩ := D.hx7 hcomplete O hR
  refine ⟨η, hη, hc, hr, hone, ?_⟩
  have hball : {x | (g.edist O x).toReal ≤ 5 * R} =
      {x | g.edist O x ≤ ENNReal.ofReal (5 * R)} := by
    ext x
    constructor
    · intro hx
      change g.edist O x ≤ ENNReal.ofReal (5 * R)
      rw [← ENNReal.ofReal_toReal (g.edist_ne_top O x)]
      exact ENNReal.ofReal_le_ofReal hx
    · exact ENNReal.toReal_le_of_le_ofReal (by linarith : 0 ≤ 5 * R)
  apply D.thM hF hFc alz hη hc hr
    (by rw [hball]; exact (g.aEl hcomplete O (5 * R)).measure_lt_top)
    hs (by linarith) hb hg
  intro t ht x hx
  have := hbound t ht x
  change (g.edist O x).toReal ≤ 5 * R at hx
  linarith
theorem thv (D : aO g)
    (hcomplete : mC g) (O : M)
    {F : ℝ × M → ℝ}
    (hF : Qm (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    (hFc : Qi F (Ici 0 ×ˢ univ))
    (alz : ∀ t, 0 < t → ∀ x, Qn (fun s ↦ F (s, x))
      (D.laplacian (fun y ↦ F (t, y)) x) t)
    {b R : ℝ} (hb : 0 < b) (hR : 1 ≤ R) :
    IntegrableOn (fun p : ℝ × M ↦ g.inner p.2
      (D.gradient (fun y ↦ F (p.1, y)) p.2)
      (D.gradient (fun y ↦ F (p.1, y)) p.2))
      {p | (g.edist O p.2).toReal < R}
      ((volume.restrict (Ioc 0 b)).prod g.e6) := by
  obtain ⟨η, hη, hc, _, hone, _, _⟩ := D.hx7 hcomplete O hR
  have hs : MeasurableSet {p : ℝ × M | (g.edist O p.2).toReal < R} :=
    measurableSet_lt ((g.aSv O).comp continuous_snd).measurable
      measurable_const
  apply (D.kSr hF hFc alz hη hc hb).restrict.congr
  filter_upwards [ae_restrict_mem hs] with p hp
  simp [hone p.2 (le_of_lt hp)]
theorem thw (D : aO g)
    (hcomplete : mC g) (O : M)
    {F : ℝ × M → ℝ}
    (hF : Qm (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    (hFc : Qi F (Ici 0 ×ˢ univ))
    (alz : ∀ t, 0 < t → ∀ x, Qn (fun s ↦ F (s, x))
      (D.laplacian (fun y ↦ F (t, y)) x) t)
    {A b R : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hR : 1 ≤ R)
    (hbound : ∀ t ∈ Icc 0 b, ∀ x, |F (t, x)| ≤ (g.edist O x).toReal + A) :
    (∫ p : ℝ × M in {p | (g.edist O p.2).toReal < R}, g.inner p.2
      (D.gradient (fun y ↦ F (p.1, y)) p.2)
      (D.gradient (fun y ↦ F (p.1, y)) p.2)
      ∂((volume.restrict (Ioc 0 b)).prod g.e6)) ≤
      (5 * R + A) ^ 2 * (1 + 4 * b * (bOC / R) ^ 2) *
        (g.e6 {x | (g.edist O x).toReal ≤ 5 * R}).toReal := by
  obtain ⟨η, hη, hc, _, hone, zQ⟩ :=
    D.thN hcomplete O hF hFc alz hA hb hR hbound
  let q : ℝ × M → ℝ := fun p ↦ g.inner p.2
    (D.gradient (fun y ↦ F (p.1, y)) p.2)
    (D.gradient (fun y ↦ F (p.1, y)) p.2)
  have hs : MeasurableSet {p : ℝ × M | (g.edist O p.2).toReal < R} :=
    measurableSet_lt ((g.aSv O).comp continuous_snd).measurable
      measurable_const
  have heq : (fun p : ℝ × M ↦ q p) =ᵐ[
      (((volume.restrict (Ioc 0 b)).prod g.e6).restrict
        {p | (g.edist O p.2).toReal < R})] (fun p ↦ η p.2 ^ 2 * q p) := by
    filter_upwards [ae_restrict_mem hs] with p hp
    simp [hone p.2 (le_of_lt hp)]
  have hnonneg : ∀ p : ℝ × M, 0 ≤ η p.2 ^ 2 * q p := by
    intro p
    apply mul_nonneg (sq_nonneg _)
    by_cases hv : D.gradient (fun y ↦ F (p.1, y)) p.2 = 0
    · simp [q, hv]
    · exact (g.pos p.2 _ hv).le
  calc
    _ = ∫ p : ℝ × M in {p | (g.edist O p.2).toReal < R}, η p.2 ^ 2 * q p
        ∂((volume.restrict (Ioc 0 b)).prod g.e6) := integral_congr_ae heq
    _ ≤ ∫ p : ℝ × M, η p.2 ^ 2 * q p
        ∂((volume.restrict (Ioc 0 b)).prod g.e6) :=
      setIntegral_le_integral
        (D.kSr hF hFc alz hη hc hb)
        (Filter.Eventually.of_forall hnonneg)
    _ = ∫ t in 0..b, ∫ x, η x ^ 2 * g.inner x
        (D.gradient (fun y ↦ F (t, y)) x) (D.gradient (fun y ↦ F (t, y)) x)
        ∂g.e6 :=
      D.thJ hF hFc alz hη hc hb
    _ ≤ _ := zQ
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Analysis.bkf
theorem thF
    {α : Type*} [Qh α] {μ : Measure α}
    {q : α → ℝ} (hq : 0 ≤ᵐ[μ] q) (hqm : AEMeasurable q μ)
    {χ : ℕ → α → ℝ} (hχm : ∀ j, AEMeasurable (χ j) μ)
    (hχ0 : ∀ j, 0 ≤ᵐ[μ] χ j)
    (d3R : ∀ᵐ x ∂μ, Tendsto (fun j ↦ χ j x) atTop (𝓝 1))
    (hi : ∀ j, Integrable (fun x ↦ χ j x * q x) μ)
    (hz : Tendsto (fun j ↦ ∫ x, χ j x * q x ∂μ) atTop (𝓝 0)) :
    q =ᵐ[μ] 0 := by
  have hpoint : ∀ᵐ x ∂μ, ENNReal.ofReal (q x) =
      liminf (fun j ↦ ENNReal.ofReal (χ j x * q x)) atTop := by
    filter_upwards [d3R] with x hx
    have ht : Tendsto (fun j ↦ χ j x * q x) atTop (𝓝 (q x)) := by
      simpa using hx.mul_const (q x)
    exact ((ENNReal.continuous_ofReal.tendsto _).comp ht).liminf_eq.symm
  have kSo : (∫⁻ x, ENNReal.ofReal (q x) ∂μ) ≤
      liminf (fun j ↦ ∫⁻ x, ENNReal.ofReal (χ j x * q x) ∂μ) atTop := by
    rw [lintegral_congr_ae hpoint]
    exact lintegral_liminf_le' (fun j ↦ ((hχm j).mul hqm).ennreal_ofReal)
  have heq (j : ℕ) : (∫⁻ x, ENNReal.ofReal (χ j x * q x) ∂μ) =
      ENNReal.ofReal (∫ x, χ j x * q x ∂μ) := by
    apply (ofReal_integral_eq_lintegral_ofReal (hi j) ?_).symm
    filter_upwards [hχ0 j, hq] with x hx hqx
    exact mul_nonneg hx hqx
  simp_rw [heq] at kSo
  have ht := (ENNReal.continuous_ofReal.tendsto 0).comp hz
  simp only [Function.comp_def] at ht
  rw [ht.liminf_eq, ENNReal.ofReal_zero] at kSo
  have hzero := (lintegral_eq_zero_iff' hqm.ennreal_ofReal).mp (le_antisymm kSo bot_le)
  filter_upwards [hzero, hq] with x hx hqx
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) hqx
end Poincare.Analysis.bkf
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qh M] [Qo M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [PreconnectedSpace M]
  {g : RiemannianMetric n M}
theorem thG (D : aO g)
    {u ξ : ℝ × M → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (huc : Qi u (Icc a b ×ˢ univ))
    (hξc : Qi ξ (Icc a b ×ˢ univ))
    (hi : Integrable (fun p : ℝ × M ↦ Real.exp (ξ p) * u p ^ 2)
      ((volume.restrict (Ioc a b)).prod g.e6))
    {η : M → ℝ} (hη : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    (hηc : Qs η)
    (oR : ∀ x, g.inner x (D.gradient η x) (D.gradient η x) ≤ B) :
    (∫ t in a..b, ∫ x, Real.exp (ξ (t, x)) * u (t, x) ^ 2 *
      g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6) ≤
      B * ∫ p : ℝ × M, Real.exp (ξ p) * u p ^ 2
        ∂((volume.restrict (Ioc a b)).prod g.e6) := by
  let W : ℝ → ℝ := fun t ↦ ∫ x, Real.exp (ξ (t, x)) * u (t, x) ^ 2 *
    g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6
  have hWc : Qi W (Icc a b) := by
    apply continuousOn_integral_of_compact_support hηc.isCompact
    · exact ((Real.continuous_exp.comp_continuousOn hξc).mul (huc.pow 2)).mul
        ((D.bsj hη hη).comp continuous_snd).continuousOn
    · intro t x _ hx
      simp [D.bVB hx]
  rw [intervalIntegral.integral_of_le hab, integral_prod _ hi, ← integral_const_mul]
  apply integral_mono_ae (hWc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hi.integral_prod_left.const_mul B)
  filter_upwards [hi.prod_right_ae] with t ht
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg
  · filter_upwards [] with x
    apply mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    by_cases hv : D.gradient η x = 0
    · simp [hv]
    · exact (g.pos x _ hv).le
  · exact ht.const_mul B
  · filter_upwards [] with x
    exact (mul_le_mul_of_nonneg_left (oR x) (by positivity)).trans_eq (by ring)
theorem thp (D : aO g)
    (hcomplete : mC g) (O : M)
    {u ξ : ℝ × M → ℝ} {a b : ℝ} (hab : a ≤ b)
    {U : Set ℝ} (hU : IsOpen U) (fGz : Ioo a b ⊆ U)
    (hu : Qm (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ u (U ×ˢ univ))
    (hξ : Qm (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ ξ (U ×ˢ univ))
    (huc : Qi u (Icc a b ×ˢ univ))
    (hξc : Qi ξ (Icc a b ×ˢ univ))
    (hu0 : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ u (t, x))
    (hsub : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun s ↦ u (s, x)) t ≤ D.laplacian (fun y ↦ u (t, y)) x)
    (aiL : ∀ t ∈ Ioo a b, ∀ x, deriv (fun s ↦ ξ (s, x)) t +
      g.inner x (D.gradient (fun y ↦ ξ (t, y)) x)
        (D.gradient (fun y ↦ ξ (t, y)) x) ≤ 0)
    (hzero : ∀ x, u (a, x) = 0)
    (hi : Integrable (fun p : ℝ × M ↦ Real.exp (ξ p) * u p ^ 2)
      ((volume.restrict (Ioc a b)).prod g.e6)) :
    (fun x ↦ u (b, x)) =ᵐ[g.e6] 0 := by
  have he (j : ℕ) := D.hx7 hcomplete O
    (by linarith [Nat.cast_nonneg j (α := ℝ)] : 1 ≤ (j : ℝ) + 1)
  choose η hη hηc a1o bbM dN1 hx9 using he
  let q : M → ℝ := fun x ↦ Real.exp (ξ (b, x)) * u (b, x) ^ 2
  let E : ℕ → ℝ := fun j ↦ ∫ x, η j x ^ 2 * q x ∂g.e6
  let I : ℝ := ∫ p : ℝ × M, Real.exp (ξ p) * u p ^ 2
    ∂((volume.restrict (Ioc a b)).prod g.e6)
  have hbc : ∀ x : M, (b, x) ∈ Icc a b ×ˢ univ :=
    fun x ↦ ⟨⟨hab, le_rfl⟩, mem_univ x⟩
  have hqc : Qu q :=
    (Real.continuous_exp.comp (hξc.comp_continuous
      (continuous_const.prodMk continuous_id) hbc)).mul
      ((huc.comp_continuous (continuous_const.prodMk continuous_id) hbc).pow 2)
  have hq0 (x : M) : 0 ≤ q x := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hEi (j : ℕ) : Integrable (fun x ↦ η j x ^ 2 * q x) g.e6 :=
    (((hη j).continuous.pow 2).mul hqc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hηc j).isCompact (by
        intro x hx
        by_contra h
        exact hx (by simp [image_eq_zero_of_notMem_tsupport h])))
  have hE0 (j : ℕ) : 0 ≤ E j :=
    integral_nonneg (fun x ↦ mul_nonneg (sq_nonneg _) (hq0 x))
  have hEb (j : ℕ) : E j ≤ 4 * (bOC / ((j : ℝ) + 1)) ^ 2 * I := by
    have he := D.thb hab hU fGz
      hu hξ huc hξc hu0 hsub aiL (hη j) (hηc j)
    have hb := D.thG hab huc hξc hi
      (hη j) (hηc j) (hx9 j)
    simp only [mul_assoc] at hb
    simp only [hzero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero,
      integral_zero, zero_add, mul_assoc] at he
    change E j ≤ _ at he
    calc
      E j ≤ _ := he
      _ ≤ 4 * ((bOC / ((j : ℝ) + 1)) ^ 2 * I) :=
        mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = _ := by ring
  have hR : Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun j : ℕ ↦ bOC / ((j : ℝ) + 1))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hR
  have kSp : Tendsto E atTop (𝓝 0) := by
    apply squeeze_zero hE0 hEb
    simpa using ((hratio.pow 2).const_mul 4).mul_const I
  have dN2 (x : M) : Tendsto (fun j : ℕ ↦ η j x ^ 2) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hR.eventually (eventually_ge_atTop (g.edist O x).toReal)] with j hj
    simp [bbM j x hj]
  have hqa := Poincare.Analysis.bkf.thF
    (Eventually.of_forall hq0) hqc.measurable.aemeasurable
    (fun j ↦ ((hη j).continuous.pow 2).measurable.aemeasurable)
    (fun j ↦ Eventually.of_forall (fun x ↦ sq_nonneg (η j x)))
    (Eventually.of_forall dN2) hEi kSp
  filter_upwards [hqa] with x hx
  have hs : u (b, x) ^ 2 = 0 := (mul_eq_zero.mp hx).resolve_left (Real.exp_ne_zero _)
  exact (sq_eq_zero_iff).mp hs
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.RiemannianMetric
theorem sWN
    {n : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {f : M → ℝ} {x : M}
    (hf : Qw (𝓡 n) 𝓘(ℝ, ℝ) f x)
    {c : ℝ} (hc : 0 ≤ c) (oR : c < g.cV x (g.gradient f x)) :
    ∀ s : ℝ, 0 < s → ∃ z : M,
      g.edist x z < ENNReal.ofReal s ∧
        c * (g.edist x z).toReal < f z - f x := by
  classical
  obtain ⟨δ, hδ, _, γ, hγ, hp, hv⟩ :=
    g.enw x (g.gradient f x)
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := by constructor <;> linarith
  have hγd := (hγ.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds h0)).mdifferentiableAt
    (by norm_num : (1 : ℕ∞ω) ≠ 0)
  subst x
  let N : ℝ := g.cV (γ 0) (g.gradient f (γ 0))
  have hN : 0 < N := hc.trans_lt oR
  have lC := mdifferentiableAt_extChartAt (I := 𝓡 n) (mem_chart_source _ (γ 0))
  have heq := congrArg (fun L => L 1) (mfderiv_comp 0 lC hγd)
  rw [mfderiv_eq_fderiv] at heq
  change deriv (fun t => extChartAt (𝓡 n) (γ 0) (γ t)) 0 = _ at heq
  rw [hv.deriv, mfderiv_extChartAt_self] at heq
  change g.gradient f (γ 0) = mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ 0 1 at heq
  have hd := (hf.hasMFDerivAt.comp 0 hγd.hasMFDerivAt).hasFDerivAt.hasDerivAt
  change Qn (fun t => f (γ t))
    (mvfderiv (𝓡 n) f (γ 0) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ 0 1)) 0 at hd
  rw [← heq, ← g.aha] at hd
  have hnonneg : 0 ≤ g.inner (γ 0) (g.gradient f (γ 0)) (g.gradient f (γ 0)) := by
    by_cases hz : g.gradient f (γ 0) = 0
    · simp [hz]
    · exact (g.pos _ _ hz).le
  have hsq : N ^ 2 = g.inner (γ 0) (g.gradient f (γ 0)) (g.gradient f (γ 0)) :=
    Real.sq_sqrt hnonneg
  rw [← hsq] at hd
  have aby : c * N < N ^ 2 := by
    simpa only [pow_two] using mul_lt_mul_of_pos_right oR hN
  have eI5 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c * N < (f (γ t) - f (γ 0)) / t := by
    simpa only [zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hd.tendsto_slope_zero_right.eventually_const_lt aby
  have hnorm := (hγ.bVJ h0 rfl hv).symm
  rw [← heq] at hnorm
  intro s hs
  have cQ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < min δ (s / N) :=
    (eventually_lt_nhds (lt_min hδ (div_pos hs hN))).filter_mono nhdsWithin_le_nhds
  have mo : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, e9c, sWO⟩ := (mo.and (cQ.and eI5)).exists
  have htδ : t ∈ Ioo (-δ) δ :=
    ⟨by linarith, e9c.trans_le (min_le_left _ _)⟩
  have uj : N * t < s := by
    have h := (lt_div_iff₀ hN).mp (e9c.trans_le (min_le_right _ _))
    nlinarith only [h]
  have hdist := hγ.gmi h0 rfl hv htδ
  rw [hnorm, abs_of_pos ht] at hdist
  have be0 : g.edist (γ 0) (γ t) ≤ ENNReal.ofReal (N * t) := by
    rw [ENNReal.ofReal_mul hN.le]
    exact hdist
  refine ⟨γ t, be0.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hs).mpr uj), ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top be0
  rw [ENNReal.toReal_ofReal (mul_nonneg hN.le ht.le)] at hreal
  calc
    c * (g.edist (γ 0) (γ t)).toReal ≤ c * (N * t) :=
      mul_le_mul_of_nonneg_left hreal hc
    _ < f (γ t) - f (γ 0) := by
      simpa only [mul_assoc] using (lt_div_iff₀ ht).mp sWO
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sHS (D : aO g)
    {f : M → ℝ} {C : ℝ} {x : M} (hC : 0 ≤ C)
    (zO : ∀ᶠ y in 𝓝 x, |f x - f y| ≤ C * (g.edist x y).toReal)
    (hf : Qw (𝓡 n) 𝓘(ℝ, ℝ) f x) :
    g.cV x (D.gradient f x) ≤ C := by
  apply (D.cq9 f x hC).mpr
  intro v
  obtain ⟨δ, hδ, _, γ, hγ, hp, hv⟩ := g.enw x v
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := by constructor <;> linarith
  have hγd := (hγ.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds h0)).mdifferentiableAt
    (by norm_num : (1 : ℕ∞ω) ≠ 0)
  subst x
  have lC := (mdifferentiableAt_extChartAt (I := 𝓡 n)
    (mem_chart_source _ (γ 0)))
  have heq := congrArg (fun L => L 1) (mfderiv_comp 0 lC hγd)
  rw [mfderiv_eq_fderiv] at heq
  change deriv (fun t => extChartAt (𝓡 n) (γ 0) (γ t)) 0 = _ at heq
  rw [hv.deriv] at heq
  rw [mfderiv_extChartAt_self] at heq
  change v = mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ 0 1 at heq
  have hd := (hf.hasMFDerivAt.comp 0 hγd.hasMFDerivAt).hasFDerivAt.hasDerivAt
  change Qn (fun t => f (γ t))
    (mvfderiv (𝓡 n) f (γ 0) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ 0 1)) 0 at hd
  rw [← heq] at hd
  have hnorm := (hγ.bVJ h0 rfl hv).symm
  rw [← heq] at hnorm
  apply hd.le_of_lip' (C := C * g.cV (γ 0) v)
    (mul_nonneg hC (Real.sqrt_nonneg _))
  filter_upwards [isOpen_Ioo.mem_nhds h0, hγd.continuousAt.eventually zO]
    with t ht sHT
  have hdist := hγ.gmi h0 rfl hv ht
  rw [hnorm] at hdist
  have be0 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) hdist
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ g.cV (γ 0) v from
    Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (abs_nonneg _)] at be0
  simpa only [Real.norm_eq_abs, sub_zero, abs_sub_comm, mul_assoc] using
    sHT.trans (mul_le_mul_of_nonneg_left be0 hC)
theorem g8v (D : aO g)
    {f : M → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (zO : ∀ x y, |f x - f y| ≤ C * (g.edist x y).toReal)
    {x : M} (hf : Qw (𝓡 n) 𝓘(ℝ, ℝ) f x) :
    g.cV x (D.gradient f x) ≤ C :=
  D.sHS hC (Eventually.of_forall (zO x)) hf
end PoincareMT.aO
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qb X] [T2Space X] [SecondCountableTopology X]
noncomputable def ezj (A : apE n X) (b : A.alS) :
    auf (bYd A)
      (dV5.interval (A.box b).interval) (A.box b).wA where
  adn := (A.box b).adn
  tol9 := (A.box b).tol9
  embedding := (A.box b).cTR.isEmbedding
  asE := (A.box b).edC
  bAu := by
    intro x
    let := aAo (A.box b).interval
    let := aHZ A
    exact (deP A b).contMDiff.comp
      (contMDiff_id.prodMk contMDiff_const)
  bqJ := by
    intro t x
    let := aAo (A.box b).interval
    let := aHZ A
    have h := mfderiv_comp_apply t
      (((deP A b).contMDiff (t, x)).mdifferentiableAt (by simp))
      ((contMDiff_id.prodMk contMDiff_const : Ql (𝓡∂ 1) (gI n) ∞
        (fun s : (apO (A.box b).interval).Point ↦ (s, x))) t |>.mdifferentiableAt
        (by simp)) ((apO (A.box b).interval).apD t)
    simp only [id_eq] at h
    rw [mfderiv_prod_left] at h
    exact h.trans (j4H A b (t, x)).symm
  smooth := by
    let := aAo (A.box b).interval
    let := aHZ A
    exact (deP A b).contMDiff
  b09 := by
    let := aAo (A.box b).interval
    let := aHZ A
    exact fun p ↦ (drL A b p).injective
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
theorem zpY (A : apE n X) (K : mO)
    (γ : bwn (bYd A) (apO K))
    (b : A.alS) (hb : ∀ t, γ.curve t ∈ (arN (A.box b)).target) :
    letI := aAo (A.box b).interval
    ContMDiff (𝓡∂ 1) (gI n) ∞ ((arN (A.box b)).symm ∘ γ.curve) := by
  let := aAo K
  let := aAo (A.box b).interval
  let := aHZ A
  intro t
  exact ((ezl A b).contMDiffAt
    ((arN (A.box b)).open_target.mem_nhds (hb t))).comp t (γ.smooth t)
theorem zpZ (A : apE n X) (K : mO)
    (γ : bwn (bYd A) (apO K))
    (b : A.alS) (t : (apO K).Point)
    (ht : γ.curve t ∈ (arN (A.box b)).target) :
    letI := aAo (A.box b).interval
    mfderiv (𝓡∂ 1) (gI n) ((arN (A.box b)).symm ∘ γ.curve) t
      ((apO K).apD t) =
        dGA (A.box b) ((arN (A.box b)).symm (γ.curve t)) := by
  let := aAo K
  let := aAo (A.box b).interval
  let := aHZ A
  let q := (arN (A.box b)).symm (γ.curve t)
  have hi := (ezl A b).contMDiffAt
    ((arN (A.box b)).open_target.mem_nhds ht)
  rw [mfderiv_comp_apply t (hi.mdifferentiableAt (by simp))
    ((γ.smooth t).mdifferentiableAt (by simp)), γ.a5B,
    ← mnP A b (γ.curve t) ht]
  have hv := j4H A b q
  rw [drM (A.box b) ht] at hv
  change (drL A b q).symm (ezk A (γ.curve t)) = _
  rw [hv]
  exact (drL A b q).symm_apply_apply (dGA (A.box b) q)
theorem qlm (A : apE n X) (K : mO)
    (γ : bwn (bYd A) (apO K))
    (b : A.alS) (hb : ∀ t, γ.curve t ∈ (arN (A.box b)).target)
    (s t : (apO K).Point) :
    ((arN (A.box b)).symm (γ.curve s)).2 =
      ((arN (A.box b)).symm (γ.curve t)).2 := by
  let := aAo K
  let := aAo (A.box b).interval
  let := aHZ A
  let f := (arN (A.box b)).symm ∘ γ.curve
  have hf := zpY A K γ b hb
  apply Subtype.ext
  apply zp0 K ((eeu (A.box b)).comp hf)
  intro r
  rw [mfderiv_comp_apply r (((eeu (A.box b)) (f r)).mdifferentiableAt (by simp))
    ((hf r).mdifferentiableAt (by simp)), zpZ A K γ b r (hb r),
    gNh]
  rfl
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T2Space M] [SecondCountableTopology M] [Nonempty M]
theorem zqM (g : ℝ → RiemannianMetric n M)
    (I : mO) (hg : RiemannianMetric.ahF g I.domain) :
    ContMDiff (M := (apO I).Point × M)
      (M' := (bYd (bDF g I hg)).Point)
      (gI n) (gI n) ∞
      (fun p : (apO I).Point × M ↦
        (p : (bYd (bDF g I hg)).Point)) := by
  intro p
  let A := bDF g I hg
  let := aAo I
  let e := edq (n := n) p.2
  have hp : p.2 ∈ e.target := by
    rw [jYx]
    exact mem_chart_source _ p.2
  have hi := (l9l p.2).contMDiffAt
    (e.open_target.mem_nhds hp)
  have agg : ContMDiff (M := (apO I).Point × byu (n := n) p.2)
      (M' := (bYd A).Point) (gI n) (gI n) ∞
      (fun q ↦ (j4M g I hg p.2).tol9 q) := by
    let := aAo (A.box p.2).interval
    let := aHZ A
    exact (deP A p.2).contMDiff
  have hlocal := agg.contMDiffAt.comp p
    (contMDiffAt_fst.prodMk (hi.comp p contMDiffAt_snd))
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [(e.open_target.preimage continuous_snd).mem_nhds hp] with q hq
  apply Prod.ext
  · rfl
  · exact (e.right_inv hq).symm
theorem zqN (g : ℝ → RiemannianMetric n M)
    (I : mO) (hg : RiemannianMetric.ahF g I.domain) :
    ContMDiff (M := (bYd (bDF g I hg)).Point)
      (M' := (apO I).Point × M)
      (gI n) (gI n) ∞
      (fun p : (bYd (bDF g I hg)).Point ↦
        (p : (apO I).Point × M)) := by
  let A := bDF g I hg
  let := aAo I
  apply (j4D (J := gI n) (L := gI n)
    (N := (apO I).Point × M) (fun b ↦ arN (A.box b))
    (bUv A) (ezm A) _).mpr
  intro b
  change M at b
  change Qm (gI n) (gI n) ∞
    (fun q : (apO I).Point × byu (n := n) b ↦
      (q.1, aQI b q.2)) univ
  exact (contMDiff_fst.prodMk ((eym b).comp contMDiff_snd)).contMDiffOn
noncomputable def drN (g : ℝ → RiemannianMetric n M)
    (I : mO) (hg : RiemannianMetric.ahF g I.domain) :
    Diffeomorph (gI n) (gI n) ((apO I).Point × M)
      (bYd (bDF g I hg)).Point ∞ where
  toEquiv := Equiv.refl _
  contMDiff_toFun := zqM g I hg
  contMDiff_invFun := zqN g I hg
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Bundle
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qb X]
noncomputable def fqt (A : apE n X) (t : ℝ)
    (p : bes A.time t) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  (dGy A p.val).bilinearComp
    (c3F A t p).toContinuousLinearMap
    (c3F A t p).toContinuousLinearMap
theorem qlJ (A : apE n X) (t : ℝ)
    (p : bes A.time t) (v : Qa ℝ (Fin n)) (hv : v ≠ 0) :
    0 < fqt A t p v v := by
  apply mnM A p.val
  exact fun h ↦ hv ((c3F A t p).injective (h.trans (map_zero _).symm))
theorem zqV (A : apE n X) (t : ℝ) :
    letI := bhP A t
    letI : IsManifold (𝓡 n) ∞ (bes A.time t) := f2q A t
    ContMDiff (𝓡 n)
      ((𝓡 n).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun p : bes A.time t ↦
          TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ)
        p (fqt A t p)) := by
  let := aHZ A
  let : IsManifold (gI n) ∞ X := cKK A
  let := bhP A t
  let : IsManifold (𝓡 n) ∞ (bes A.time t) := f2q A t
  let := bUu A
  let := b7f A
  let := cvK A
  let := drK A
  intro p
  rw [← contMDiffWithinAt_univ]
  apply jEV (IB := 𝓡 n) (J := 𝓡 n)
    (F := EuclideanSpace ℝ (Fin n))
    (E := (TangentSpace (𝓡 n) : bes A.time t → Type _))
    (b := id) (g := fqt A t) contMDiffWithinAt_id
  intro v w
  have hg := (qkY A).contMDiffAt.comp p
    (fqs A t p)
  have hv := (qlI A t).contMDiffAt.comp p
    (fPV (IB := 𝓡 n)
      (E := (TangentSpace (𝓡 n) : bes A.time t → Type _)) p v)
  have hw := (qlI A t).contMDiffAt.comp p
    (fPV (IB := 𝓡 n)
      (E := (TangentSpace (𝓡 n) : bes A.time t → Type _)) p w)
  have h := ContMDiffAt.clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := fun _ : X ↦ ℝ)
    (b := (Subtype.val : bes A.time t → X))
    (ψ := fun x ↦ dGy A x.val) hg hv hw
  exact (contMDiffAt_totalSpace.mp h).2.contMDiffWithinAt
noncomputable def zqW (A : apE n X) (t : ℝ) :
    letI := bhP A t
    letI : IsManifold (𝓡 n) ∞ (bes A.time t) := f2q A t
    RiemannianMetric n (bes A.time t) :=
  letI := bhP A t
  letI : IsManifold (𝓡 n) ∞ (bes A.time t) := f2q A t
  {
    inner := fqt A t
    symm := fun p v w ↦ qkX A p.val
      (c3F A t p v) (c3F A t p w)
    pos := qlJ A t
    isVonNBounded := fun p ↦ iie (fqt A t p)
      (qlJ A t p)
    contMDiff := zqV A t
  }
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory HomologicalComplex Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Topology.Orientation.ProjectivePlane
open Poincare.Topology
private abbrev ekX (M : Type) [Qb M]
    (P : cMY M) :=
  {e : Qr M E3 // e ∈ P.charts.atlas}
private def ekY {M : Type} [Qb M]
    {P : cMY M} (i : ekX M P) : Set M := i.1.source
private def az9 {M : Type} [Qb M]
    {P : cMY M} (i : ekX M P) :
    C(ekY i, E3) :=
  ⟨fun z => i.1 z, by exact i.1.continuousOn.domRestrict⟩
private def d1e {M : Type} [Qb M]
    {P : cMY M} (i : ekX M P) :
    C(ekY i, M) :=
  ⟨Subtype.val, continuous_subtype_val⟩
private def e6O {M : Type} [Qb M]
    {P : cMY M} (i j : ekX M P) : Set M :=
  ekY i ∩ ekY j
private def ggZ {M : Type} [Qb M]
    {P : cMY M} (i j : ekX M P) :
    C(e6O i j, ekY i) :=
  ⟨fun z => ⟨z.1, z.2.1⟩,
    continuous_subtype_val.subtype_mk _⟩
private def gg0 {M : Type} [Qb M]
    {P : cMY M} (i j : ekX M P) :
    C(e6O i j, ekY j) :=
  ⟨fun z => ⟨z.1, z.2.2⟩,
    continuous_subtype_val.subtype_mk _⟩
private theorem gYP {M : Type} [Qb M]
    {P : cMY M} (i j : ekX M P) :
    IsOpen (e6O i j) :=
  i.1.open_source.inter j.1.open_source
private theorem ntI
    {M : Type} [Qb M] [T2Space M]
    {P : cMY M} (i j : ekX M P) :
    _root_.Topology.IsOpenEmbedding (ggZ i j) := by
  apply (i.1.open_source.isOpenEmbedding_subtypeVal).of_comp
    (ggZ i j)
  change _root_.Topology.IsOpenEmbedding
    ((d1e i).comp (ggZ i j))
  change _root_.Topology.IsOpenEmbedding
    ((e6O i j).domRestrict (fun z : M => z))
  exact (gYP i j).isOpenEmbedding_subtypeVal
private theorem ntJ
    {M : Type} [Qb M] [T2Space M]
    {P : cMY M} (i j : ekX M P) :
    _root_.Topology.IsOpenEmbedding (gg0 i j) := by
  apply (j.1.open_source.isOpenEmbedding_subtypeVal).of_comp
    (gg0 i j)
  change _root_.Topology.IsOpenEmbedding
    ((d1e j).comp (gg0 i j))
  change _root_.Topology.IsOpenEmbedding
    ((e6O i j).domRestrict (fun z : M => z))
  exact (gYP i j).isOpenEmbedding_subtypeVal
private theorem adwM
    {M : Type} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    {P : cMY M} (i j : ekX M P)
    [LocallyCompactSpace (ekY i)] [LocallyCompactSpace (ekY j)]
    [LocallyCompactSpace (e6O i j)]
    (x : M) (hi : x ∈ ekY i) (hj : x ∈ ekY j) :
    let W := e6O i j
    let z : W := ⟨x, hi, hj⟩
    ((bTC.pullback (az9 i)
      i.1.isOpenEmbedding_restrict).pullback (ggZ i j)
        (ntI i j)).aql z =
    ((bTC.pullback (az9 j)
        j.1.isOpenEmbedding_restrict).pullback (gg0 i j)
          (ntJ i j)).aql z := by
  let W := e6O i j
  let z : W := ⟨x, hi, hj⟩
  let wi := ggZ i j
  let wj := gg0 i j
  let ci := (az9 i).comp wi
  let cj := (az9 j).comp wj
  have hwi : _root_.Topology.IsOpenEmbedding wi :=
    ntI i j
  have hwj : _root_.Topology.IsOpenEmbedding wj :=
    ntJ i j
  have hci : _root_.Topology.IsOpenEmbedding ci := by
    change _root_.Topology.IsOpenEmbedding ((az9 i) ∘ wi)
    exact i.1.isOpenEmbedding_restrict.comp hwi
  have hcj : _root_.Topology.IsOpenEmbedding cj := by
    change _root_.Topology.IsOpenEmbedding ((az9 j) ∘ wj)
    exact j.1.isOpenEmbedding_restrict.comp hwj
  have hleft :
      ((bTC.pullback (az9 i)
        i.1.isOpenEmbedding_restrict).pullback wi hwi).aql z =
      (bTC.pullback ci hci).aql z := by
    simpa [ci] using
      (aqA.pullback_comp bTC wi (az9 i)
        hwi i.1.isOpenEmbedding_restrict z)
  let d : OpenPartialHomeomorph E3 E3 := j.1.symm.trans i.1
  let : LocallyCompactSpace d.source := d.open_source.locallyCompactSpace
  have adwN : j.1 x ∈ d.source := by
    change j.1 x ∈ j.1.target ∩ j.1.symm ⁻¹' i.1.source
    exact ⟨j.1.map_source hj, by
      change j.1.symm (j.1 x) ∈ i.1.source
      rw [j.1.left_inv hj]
      exact hi⟩
  let i7G : C(d.source, E3) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hqmem (w : W) : j.1 w.1 ∈ d.source := by
    change j.1 w.1 ∈ j.1.target ∩ j.1.symm ⁻¹' i.1.source
    exact ⟨j.1.map_source w.2.2, by
      change j.1.symm (j.1 w.1) ∈ i.1.source
      rw [j.1.left_inv w.2.2]
      exact w.2.1⟩
  let q : C(W, d.source) :=
    ⟨fun w => ⟨j.1 w.1, hqmem w⟩,
      ((az9 j).continuous.comp wj.continuous).subtype_mk hqmem⟩
  have hq : _root_.Topology.IsOpenEmbedding q := by
    apply d.open_source.isOpenEmbedding_subtypeVal.of_comp q
    change _root_.Topology.IsOpenEmbedding (i7G.comp q)
    change _root_.Topology.IsOpenEmbedding cj
    exact hcj
  let dmap : C(d.source, E3) :=
    ⟨d.source.domRestrict d, d.continuousOn.domRestrict⟩
  have cFU : _root_.Topology.IsOpenEmbedding dmap := d.isOpenEmbedding_restrict
  have xg : ci = dmap.comp q := by
    ext z : 1
    change i.1 z.1 = d (j.1 z.1)
    change i.1 z.1 = i.1 (j.1.symm (j.1 z.1))
    rw [j.1.left_inv z.2.2]
  have hsource : i7G.comp q = cj := by
    ext z
    rfl
  have adwO :
      ((bTC.pullback (az9 j)
        j.1.isOpenEmbedding_restrict).pullback wj hwj).aql z =
      ((bTC.pullback i7G
        d.open_source.isOpenEmbedding_subtypeVal).pullback q hq).aql z := by
    have h := aqA.pullback_comp bTC q i7G
      hq d.open_source.isOpenEmbedding_subtypeVal z
    exact (aqA.pullback_comp bTC wj (az9 j)
      hwj j.1.isOpenEmbedding_restrict z).trans h.symm
  have hdet : 0 < (fderiv Real (fun y : E3 => d y)
      (j.1 x)).toLinearMap.det := by
    simpa [d] using P.m8Z j.1 i.1 j.2 i.2 x ⟨hj, hi⟩
  have mo := ro8 bTC d
    ⟨j.1 x, adwN⟩ hdet
  have adwP :
      (bTC.pullback ci hci).aql z =
        ((bTC.pullback dmap cFU).pullback q hq).aql z :=
    (aqA.bsN bTC ci (dmap.comp q)
      hci (cFU.comp hq) xg z).trans
      (aqA.pullback_comp bTC q dmap hq cFU z).symm
  have adwQ :
      ((bTC.pullback dmap cFU).pullback q hq).aql z =
      ((bTC.pullback i7G
        d.open_source.isOpenEmbedding_subtypeVal).pullback q hq).aql z := by
    apply (bRi q hq z 3).injective
    change aJX q hq.injective z 3 _ = aJX q hq.injective z 3 _
    rw [aqA.map_pullback, aqA.map_pullback]
    exact mo
  have hlocal :
      ((bTC.pullback (az9 i)
        i.1.isOpenEmbedding_restrict).pullback wi hwi).aql z =
      ((bTC.pullback (az9 j)
        j.1.isOpenEmbedding_restrict).pullback wj hwj).aql z := by
    exact hleft.trans (adwP.trans
      (adwQ.trans adwO.symm))
  exact hlocal
theorem jVG
    {M : Type} [Qb M] [T2Space M]
    [SecondCountableTopology M] [Nonempty M]
    (P : cMY M) :
    Nonempty (aqA M) := by
  let : Qe (Qa Real (Fin 3)) M := P.charts
  let : Qc M :=
    ChartedSpace.locallyCompactSpace (Qa Real (Fin 3)) M
  let I := ekX M P
  let U : I → Set M := fun i => ekY i
  let O : ∀ i : I, aqA (U i) := fun i => by
    letI : Qc (U i) := i.1.open_source.locallyCompactSpace
    exact bTC.pullback (az9 i)
      i.1.isOpenEmbedding_restrict
  have hU : ∀ i : I, IsOpen (U i) := by
    intro i
    exact i.1.open_source
  have hcover : ∀ x : M, ∃ i : I, x ∈ U i := by
    intro x
    let e : I := ⟨P.charts.chartAt x, P.charts.chart_mem_atlas x⟩
    exact ⟨e, P.charts.mem_chart_source x⟩
  have lV : ∀ (i j : I) (x : M) (hi : x ∈ U i) (hj : x ∈ U j),
      (O i).b8p ⟨x, hi⟩ = (O j).b8p ⟨x, hj⟩ := by
    intro i j x hi hj
    let W := e6O i j
    let z : W := ⟨x, hi, hj⟩
    let : Qc (U i) := i.1.open_source.locallyCompactSpace
    let : Qc (U j) := j.1.open_source.locallyCompactSpace
    let : Qc W := (gYP i j).locallyCompactSpace
    let wi := ggZ i j
    let wj := gg0 i j
    let hwi : _root_.Topology.IsOpenEmbedding wi :=
      ntI i j
    let hwj : _root_.Topology.IsOpenEmbedding wj :=
      ntJ i j
    let bEo : C(W, M) := ⟨Subtype.val, continuous_subtype_val⟩
    let cXw : _root_.Topology.IsOpenEmbedding bEo :=
      (gYP i j).isOpenEmbedding_subtypeVal
    have rXu : Function.Injective (d1e i) := by
      intro a b hab
      exact Subtype.ext hab
    have rXv : Function.Injective (d1e j) := by
      intro a b hab
      exact Subtype.ext hab
    have loP : (d1e i).comp wi = bEo := by
      ext w
      rfl
    have adwR : (d1e j).comp wj = bEo := by
      ext w
      rfl
    have hli := congrArg
      (fun k => k (((O i).pullback wi hwi).aql z))
      (dKX wi (d1e i) hwi.injective rXu z 3)
    have hlj := congrArg
      (fun k => k (((O j).pullback wj hwj).aql z))
      (dKX wj (d1e j) hwj.injective rXv z 3)
    rw [ModuleCat.comp_apply, aqA.map_pullback] at hli
    rw [ModuleCat.comp_apply, aqA.map_pullback] at hlj
    have adwS : aJX ((d1e i).comp wi)
          (rXu.comp hwi.injective) z 3 (((O i).pullback wi hwi).aql z) =
        aJX bEo cXw.injective z 3 (((O i).pullback wi hwi).aql z) := by
      cases loP
      rfl
    have adwT : aJX ((d1e j).comp wj)
          (rXv.comp hwj.injective) z 3 (((O j).pullback wj hwj).aql z) =
        aJX bEo cXw.injective z 3 (((O j).pullback wj hwj).aql z) := by
      cases adwR
      rfl
    have hlocal := adwM i j x hi hj
    have hli' : (O i).b8p ⟨x, hi⟩ =
        aJX bEo cXw.injective z 3 (((O i).pullback wi hwi).aql z) := by
      simpa [aqA.b8p, bEo, d1e, wi,
        ggZ, z] using hli.trans adwS
    have i7F : (O j).b8p ⟨x, hj⟩ =
        aJX bEo cXw.injective z 3 (((O j).pullback wj hwj).aql z) := by
      simpa [aqA.b8p, bEo, d1e, wj,
        gg0, z] using hlj.trans adwT
    have hmaps := congrArg (fun q => aJX bEo cXw.injective z 3 q) hlocal
    exact hli'.trans (hmaps.trans i7F.symm)
  exact ⟨aqA.glue U hU O hcover lV⟩
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory HomologicalComplex Set
namespace Poincare.Topology.Orientation.ProjectivePlane
open PoincareMT
private def e6H : C(Shell, Shell) :=
  ⟨dvR, dvR.continuous⟩
private def g1H : aqA Shell :=
  bTC.pullback d1d ggW
private theorem adv0 (x : Shell) :
    (g1H.pullback e6H dvR.isOpenEmbedding).aql x =
      -g1H.aql x := by
  let O := bTC
  have hc : d1d.comp e6H = negation.comp d1d := by
    ext z : 1
    exact adv1 z
  calc
    _ = (O.pullback (d1d.comp e6H)
        (ggW.comp dvR.isOpenEmbedding)).aql x :=
      aqA.pullback_comp O e6H d1d
        dvR.isOpenEmbedding ggW x
    _ = (O.pullback (negation.comp d1d)
        ((Homeomorph.neg E3).isOpenEmbedding.comp ggW)).aql x :=
      aqA.bsN O _ _ _ _ hc x
    _ = ((O.pullback negation (Homeomorph.neg E3).isOpenEmbedding).pullback
        d1d ggW).aql x :=
      (aqA.pullback_comp O d1d negation ggW
        (Homeomorph.neg E3).isOpenEmbedding x).symm
    _ = -g1H.aql x := by
      simpa only [O, g1H, neg_one_zsmul] using aqA.dy2
        (O.pullback negation (Homeomorph.neg E3).isOpenEmbedding) O (-1)
        (fun y => by simpa only [neg_one_zsmul] using rpa O y)
        d1d ggW x
theorem lDF
    [T2Space (aSh × cJe)]
    [Qc (aSh × cJe)]
    (O : aqA (aSh × cJe)) : False := by
  obtain ⟨Q, hQ⟩ := adv2
    fYQ rXf O
  let x : Shell := Classical.choice inferInstance
  obtain ⟨a, ha⟩ := Q.adv3 g1H x
  have hinv : (Q.pullback e6H dvR.isOpenEmbedding).aql x =
      Q.aql x := by
    apply (bRi e6H dvR.isOpenEmbedding x 3).injective
    change aJX e6H dvR.injective x 3 _ =
      aJX e6H dvR.injective x 3 _
    rw [aqA.map_pullback]
    exact (adv4 fYQ
      rXf O Q hQ dvR
      (fun z => adv5 z.1 z.2) x).symm
  have hrev := aqA.dy2 Q g1H a ha
    e6H dvR.isOpenEmbedding x
  rw [hinv, adv0, zsmul_neg, ← ha x] at hrev
  exact Q.adv6 x hrev
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abtZ
    {X ι : Type*} [Qb X]
    {e : ι → Qr X V3} {L C R : Set X}
    (he : j3 e L) {h : X → ℝ} (hc : Qi h C) {beta : ℝ}
    (hR : R = (C \ interior L) ∩ {y | beta ≤ h y})
    {x : X} (hxL : x ∈ frontier L) (hxC : x ∈ interior C) (cfY : beta < h x) :
    ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (P : Qr X V3),
      ell.contLinear v = 1 ∧ x ∈ P.source ∧ ell (P x) = 0 ∧
      (∀ i, (e i).symm.trans P ∈ jz V3) ∧
      (∀ y ∈ P.source, y ∈ R ↔ 0 ≤ ell (P y)) ∧
      P.source ⊆ interior (L ∪ R) ∧
      ∀ y ∈ P.source, y ∈ frontier R ↔ y ∈ frontier L := by
  let O := interior C ∩ h ⁻¹' Ioi beta
  have hO : IsOpen O :=
    (hc.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_Ioi
  have xQ : x ∈ O := ⟨hxC, cfY⟩
  obtain ⟨a, u, B, hau, hxB, haB, hB, kF⟩ := he.halfspace x hxL
  let P := B.restrOpen O hO
  have cK9 : ∀ y ∈ P.source, y ∈ L ↔ 0 ≤ a (P y) :=
    fun y hy => kF y hy.1
  have hane : a.toAffineMap.linear ≠ 0 := by
    intro heq
    have hval : a.toAffineMap.linear u = 1 := hau
    rw [heq] at hval
    norm_num at hval
  have gFS : (-a).contLinear (-u) = 1 := by
    change -a.contLinear (-u) = 1
    rw [map_neg, neg_neg, hau]
  have iWk : (-a).toAffineMap.linear ≠ 0 := by
    change -a.toAffineMap.linear ≠ 0
    exact neg_ne_zero.mpr hane
  have hext := P.m01 (fun y hy => hy.2.1) a hane cK9
  have crt : ∀ y ∈ P.source, y ∈ R ↔ 0 ≤ (-a) (P y) := by
    intro y hy
    rw [hR]
    change (y ∈ C \ interior L ∧ beta ≤ h y) ↔ _
    exact (and_iff_left (show beta ≤ h y from le_of_lt hy.2.2)).trans (hext.1 y hy)
  have hOU : O ⊆ L ∪ R := by
    intro y hy
    by_cases hyL : y ∈ L
    · exact Or.inl hyL
    · apply Or.inr
      rw [hR]
      exact ⟨⟨interior_subset hy.1, fun hi => hyL (interior_subset hi)⟩,
        (show beta ≤ h y from le_of_lt hy.2)⟩
  have m16 : O ⊆ interior (L ∪ R) := interior_maximal hOU hO
  refine ⟨-a, -u, P, gFS, ⟨hxB, xQ⟩, ?_, ?_, crt,
    (fun y hy => m16 hy.2), ?_⟩
  · change -a (B x) = 0
    rw [haB, neg_zero]
  · intro i
    exact (e i).blG B (hB i) hO
  · intro y hy
    have hnew := (P.aN7 (-a) iWk crt).apply_mem_iff hy
    have hold := (P.aN7 a hane cK9).apply_mem_iff hy
    change -a (P y) = 0 ↔ y ∈ frontier R at hnew
    change a (P y) = 0 ↔ y ∈ frontier L at hold
    exact hnew.symm.trans (neg_eq_zero.trans hold)
end PoincareMT.aY
end
section
open Set Geometry
namespace Polygon
theorem c4B {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) (hPC : range P ⊆ C) :
    closure P.inside ⊆ C := by
  obtain ⟨K, hK⟩ := P.d7h hP hinj
  rw [← hK.aaN]
  intro x hx
  obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.mp hx
  apply convexHull_min (fun y hy => hPC (hK.c4S ?_)) hC hxt
  rw [SimplicialComplex.vertices_eq]
  exact subset_biUnion_of_mem ht hy
end Polygon
end
