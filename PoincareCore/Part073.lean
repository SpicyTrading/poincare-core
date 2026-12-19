/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Basic
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.Topology.Sets.Compacts
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Polygon.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import PoincareCore.Part066
import PoincareCore.Part067
import PoincareCore.Part061
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => ContinuousOn
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => TopologicalSpace
local notation:max "Qf" => ContDiffOn
local notation:max "Qg" => IsCompact
local notation:max "Qh" => HasCompactSupport
local notation:max "Qi" => ChartedSpace
local notation:max "Qj" => HasDerivAt
local notation:max "Qk" => ContMDiffOn
local notation:max "Ql" => ContDiff
local notation:max "Qm" => IsManifold
local notation:max "Qn" => TendstoUniformlyOn
local notation:max "Qo" => NormedAddCommGroup
local notation:max "Qp" => DifferentiableAt
local notation:max "Qq" => ContMDiff
local notation:max "Qr" => Continuous
local notation:max "Qs" => ContDiffAt
local notation:max "Qt" => NormedSpace
local notation:max "Qu" => IsLocalDiffeomorph
local notation:max "Qw" => MDifferentiableAt
local notation:max "Qx" => ContMDiffAt
local notation:max "Qy" => ContinuousAt
local notation:max "Qz" => HasFDerivAt
local notation:max "Ja" => EuclideanHalfSpace
local notation:max "Jb" => MeasurableSpace
local notation:max "Jc" => LipschitzWith
local notation:max "Jd" => CompleteSpace
local notation:max "Je" => HasDerivWithinAt
local notation:max "Jf" => ContinuousMap
local notation:max "Jg" => LipschitzOnWith
local notation:max "Jh" => IsLocalDiffeomorphOn
local notation:max "Ji" => MetricSpace
local notation:max "Jj" => LocallyCompactSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u
namespace Poincare.Topology
variable (C : ChainComplex (ModuleCat.{u} Int) Nat) (d : Nat)
  [CategoryTheory.Projective (C.homology d)]
def e8a : C.homology d ⟶ C.cycles d :=
  CategoryTheory.Projective.factorThru (𝟙 (C.homology d)) (C.homologyπ d)
@[reassoc (attr := simp)]
theorem skM :
    e8a C d ≫ C.homologyπ d = 𝟙 _ :=
  CategoryTheory.Projective.factorThru_comp _ _
def e79 :
    (HomologicalComplex.single (ModuleCat.{u} Int) (ComplexShape.down Nat) d).obj
      (C.homology d) ⟶ C :=
  mkHomFromSingle (e8a C d ≫ C.iCycles d) (by
    intro k hk
    rw [Category.assoc, C.iCycles_d, comp_zero])
theorem aeVv :
    cyclesMap (e79 C d) d =
      (singleObjCyclesSelfIso (ComplexShape.down Nat) d (C.homology d)).hom ≫
        e8a C d := by
  apply (cancel_mono (C.iCycles d)).mp
  rw [cyclesMap_i]
  change _ = (singleObjCyclesSelfIso (ComplexShape.down Nat) d (C.homology d)).hom ≫
    e8a C d ≫ C.iCycles d
  rw [e79, mkHomFromSingle_f,
    singleObjCyclesSelfIso_hom, Category.assoc]
theorem aeVw :
    homologyMap (e79 C d) d =
      (singleObjHomologySelfIso (ComplexShape.down Nat) d (C.homology d)).hom := by
  apply (cancel_epi (((HomologicalComplex.single (ModuleCat.{u} Int)
    (ComplexShape.down Nat) d).obj (C.homology d)).homologyπ d)).mp
  rw [homologyπ_naturality, aeVv,
    Category.assoc, skM, Category.comp_id,
    homologyπ_singleObjHomologySelfIso_hom]
theorem aeVx
    (hC : ∀ n : Nat, n ≠ d → IsZero (C.homology n)) :
    QuasiIso (e79 C d) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hn : n = d
  · subst n
    rw [aeVw]
    infer_instance
  · exact (isZero_single_obj_homology (ComplexShape.down Nat) d (C.homology d) n hn).isIso
      (hC n hn) _
theorem skK
    [∀ n, CategoryTheory.Projective (C.X n)]
    (hC : ∀ n : Nat, n ≠ d → IsZero (C.homology n)) :
    QuasiIso (ao1 (e79 C d)) :=
  nJw _ (aeVx C d hC)
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace
universe u
namespace Poincare.Topology
variable {X : Type u} [Qe X]
@[simp]
theorem aeRL (A : Set X) :
    aAK (Set.Subset.refl A) = 𝟙 (ahz A) := by
  apply (cancel_epi (agk A)).mp
  rw [bnO, Category.comp_id]
@[simp]
theorem jcY (K : Set X) (q : Nat) :
    arR (Set.Subset.refl K) q =
      𝟙 (aRE K q) := by
  change homologyMap (ao1 (aAK
    (Set.Subset.refl Kᶜ))) q = _
  rw [aeRL, kEA, homologyMap_id]
@[reassoc (attr := simp)]
theorem c6T {K L P : Set X}
    (hKL : K ⊆ L) (hLP : L ⊆ P) (q : Nat) :
    arR hKL q ≫
        arR hLP q =
      arR (hKL.trans hLP) q := by
  change homologyMap (ao1 (aP0 hKL)) q ≫
      homologyMap (ao1 (aP0 hLP)) q =
    homologyMap (ao1 (aP0 (hKL.trans hLP))) q
  rw [← homologyMap_comp, ← buJ, dwI]
def eGG (X : Type u) [Qe X] (q : Nat) :
    Compacts X ⥤ ModuleCat.{u} Int where
  obj K := aRE (K : Set X) q
  map f := arR (leOfHom f) q
  map_id K := jcY (K : Set X) q
  map_comp f g := (c6T (leOfHom f) (leOfHom g) q).symm
def a6e (X : Type u) [Qe X] (q : Nat) :
    ModuleCat.{u} Int :=
  colimit (eGG X q)
def aJr (K : Compacts X) (q : Nat) :
    aRE (K : Set X) q ⟶ a6e X q :=
  colimit.ι (eGG X q) K
@[reassoc (attr := simp)]
theorem emg
    {K L : Compacts X} (h : K ≤ L) (q : Nat) :
    arR h q ≫ aJr L q =
      aJr K q :=
  colimit.w (eGG X q) (homOfLE h)
theorem kEw (q : Nat)
    (a : a6e X q) :
    ∃ (K : Compacts X) (b : aRE (K : Set X) q),
      aJr K q b = a := by
  let F := eGG X q
  let h := ModuleCat.FilteredColimits.colimitCoconeIsColimit F
  let e := h.coconePointUniqueUpToIso (colimit.isColimit F)
  obtain ⟨K, b, hb⟩ := ModuleCat.FilteredColimits.M.mk_surjective F (e.inv a)
  refine ⟨K, b, ?_⟩
  have he := congrArg (fun f => f b)
    (IsColimit.comp_coconePointUniqueUpToIso_hom h (colimit.isColimit F) K)
  change e.hom (ModuleCat.FilteredColimits.M.mk F ⟨K, b⟩) =
    aJr K q b at he
  rw [hb] at he
  refine he.symm.trans ?_
  change (e.inv ≫ e.hom) a = a
  rw [e.inv_hom_id]
  rfl
theorem eGF (q : Nat) {V : ModuleCat.{u} Int}
    {f g : a6e X q ⟶ V}
    (h : ∀ K : Compacts X, aJr K q ≫ f =
      aJr K q ≫ g) : f = g :=
  colimit.hom_ext h
def g5g (q : Nat) (V : ModuleCat.{u} Int)
    (f : ∀ K : Compacts X, aRE (K : Set X) q ⟶ V)
    (hf : ∀ (K L : Compacts X) (h : K ≤ L), arR h q ≫
      f L = f K) : a6e X q ⟶ V :=
  colimit.desc (eGG X q)
    { pt := V
      ι := { app := f
             naturality := by
               intro K L h
               exact (hf K L (leOfHom h)).trans (Category.comp_id _).symm } }
@[reassoc (attr := simp)]
theorem jcX (q : Nat) (V : ModuleCat.{u} Int)
    (f : ∀ K : Compacts X, aRE (K : Set X) q ⟶ V)
    (hf : ∀ (K L : Compacts X) (h : K ≤ L), arR h q ≫
      f L = f K) (K : Compacts X) :
    aJr K q ≫ g5g q V f hf =
      f K :=
  colimit.ι_desc _ K
def sk1 [CompactSpace X] (q : Nat) :
    a6e X q ≅ aRE (Set.univ : Set X) q :=
  (colimit.isColimit (eGG X q)).coconePointUniqueUpToIso
    (colimitOfDiagramTerminal (isTerminalTop (α := Compacts X))
      (eGG X q))
@[reassoc (attr := simp)]
theorem afK8 [CompactSpace X]
    (q : Nat) (K : Compacts X) :
    aJr K q ≫ (sk1 q).hom =
      arR (Set.subset_univ (K : Set X)) q := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit (eGG X q))
    (colimitOfDiagramTerminal (isTerminalTop (α := Compacts X))
      (eGG X q)) K
def sk0 {C D : ChainComplex (ModuleCat.{u} Int) Nat} (e : C ≅ D) :
    bbE D ≅ bbE C where
  hom := ao1 e.hom
  inv := ao1 e.inv
  hom_inv_id := by rw [← buJ, e.inv_hom_id, kEA]
  inv_hom_id := by rw [← buJ, e.hom_inv_id, kEA]
def jcZ (K : Set X) (q : Nat) :
    aRE K q ⟶ jcT X q :=
  homologyMap (ao1 (agk Kᶜ)) q
@[reassoc (attr := simp)]
theorem afK9 {K L : Set X}
    (h : K ⊆ L) (q : Nat) :
    arR h q ≫ jcZ L q =
      jcZ K q := by
  change homologyMap (ao1 (aP0 h)) q ≫
      homologyMap (ao1 (agk Lᶜ)) q = _
  rw [← homologyMap_comp, ← buJ]
  change homologyMap (ao1
    (agk Lᶜ ≫ aAK
      (Set.compl_subset_compl.mpr h))) q = _
  rw [bnO]
  rfl
theorem aeRM (q : Nat) :
    IsIso (jcZ (Set.univ : Set X) q) := by
  let := eWv (X := X)
  change IsIso (homologyMap (ao1
    (agk (Set.univ : Set X)ᶜ)) q)
  rw [Set.compl_univ]
  let e := sk0 (asIso (agk (∅ : Set X)))
  change IsIso ((homologyFunctor (ModuleCat.{u} Int) (ComplexShape.up Nat) q).map e.hom)
  infer_instance
def kEE [CompactSpace X] (q : Nat) :
    a6e X q ≅ jcT X q :=
  letI := aeRM (X := X) q
  sk1 q ≪≫
    asIso (jcZ (Set.univ : Set X) q)
@[reassoc (attr := simp)]
theorem afLa [CompactSpace X]
    (q : Nat) (K : Compacts X) :
    aJr K q ≫ (kEE q).hom =
      jcZ (K : Set X) q := by
  simp [kEE]
theorem nJE
    {q : Nat} {K L : Compacts X} (a : aRE (K : Set X) q)
    (b : aRE (L : Set X) q) :
    aJr K q a =
        aJr L q b ↔
      ∃ (P : Compacts X) (hKP : K ≤ P) (hLP : L ≤ P),
        arR hKP q a =
          arR hLP q b := by
  let F := eGG X q
  let h := ModuleCat.FilteredColimits.colimitCoconeIsColimit F
  let e := h.coconePointUniqueUpToIso (colimit.isColimit F)
  change F.obj K at a
  change F.obj L at b
  have he (P : Compacts X) (c : F.obj P) :
      e.hom (ModuleCat.FilteredColimits.M.mk F ⟨P, c⟩) =
        aJr P q c :=
    congrArg (fun f => f c)
      (IsColimit.comp_coconePointUniqueUpToIso_hom h (colimit.isColimit F) P)
  have hinj := (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  have h1 :
      aJr K q a =
          aJr L q b ↔
        e.hom (ModuleCat.FilteredColimits.M.mk F ⟨K, a⟩) =
          e.hom (ModuleCat.FilteredColimits.M.mk F ⟨L, b⟩) := by
    constructor
    · intro hEq
      exact (he K a).trans (hEq.trans (he L b).symm)
    · intro hEq
      exact (he K a).symm.trans (hEq.trans (he L b))
  refine h1.trans (hinj.eq_iff.trans ?_)
  change (F ⋙ forget (ModuleCat.{u} Int)).ιColimitType K a =
      (F ⋙ forget (ModuleCat.{u} Int)).ιColimitType L b ↔ _
  rw [Functor.ιColimitType_eq_iff_of_isFiltered]
  constructor
  · rintro ⟨P, f, g, hfg⟩
    exact ⟨P, leOfHom f, leOfHom g, hfg⟩
  · rintro ⟨P, hKP, hLP, hfg⟩
    exact ⟨P, homOfLE hKP, homOfLE hLP, hfg⟩
@[simp] theorem aeRN (q : Nat) :
    aJr (⊥ : Compacts X) q 0 = 0 := by
  simp [aJr]
theorem nJr
    {q : Nat} {K : Compacts X} (a : aRE (K : Set X) q) :
    aJr K q a = 0 ↔
      ∃ (P : Compacts X) (hKP : K ≤ P),
        arR hKP q a = 0 := by
  rw [← aeRN (X := X) q]
  constructor
  · intro h
    obtain ⟨P, hKP, hbot, hEq⟩ :=
      (nJE a
        (0 : aRE ((⊥ : Compacts X) : Set X) q)).mp h
    exact ⟨P, hKP, by simpa using hEq⟩
  · rintro ⟨P, hKP, hzero⟩
    apply (nJE a
      (0 : aRE ((⊥ : Compacts X) : Set X) q)).mpr
    exact ⟨P, hKP, bot_le, by simpa using hzero⟩
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex Metric Set
universe u v
namespace Poincare.Topology
theorem skU
    {X : Type u} [PseudoMetricSpace X]
    (K U : Set X) (hK : Qg K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r : Real, 0 < r ∧ ∃ s : Finset K,
      K ⊆ interior (⋃ x ∈ s, closedBall (x : X) r) ∧
      (⋃ x ∈ s, closedBall (x : X) r) ⊆ U := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => ball (x : X) r)
    (fun _ => isOpen_ball) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hr⟩)
  refine ⟨r, hr, s, ?_, ?_⟩
  · apply hs.trans
    apply (isOpen_biUnion (fun x _ => isOpen_ball)).subset_interior_iff.mpr
    exact iUnion₂_mono (fun _ _ => ball_subset_closedBall)
  · exact iUnion₂_subset (fun x _ => (closedBall_subset_cthickening x.property r).trans hrU)
private theorem aeRC
    (K : Set (Qa Real (Fin 3))) (hK : Qg K)
    (hc : Convex Real K) (n : Nat) :
    IsZero (aiG K (n + 4)) := by
  rcases K.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]
    exact i5d (n + 4)
  · exact aeRD K hK hc x hx n
private theorem skV
    {ι : Type v} (s : Finset ι) (F : ι → Set (Qa Real (Fin 3)))
    (hs : s.Nonempty) (hF : ∀ i ∈ s, Qg (F i))
    (hc : ∀ i ∈ s, Convex Real (F i)) (n : Nat) :
    IsZero (aiG (⋂ i ∈ s, F i) (n + 4)) := by
  obtain ⟨j, hj⟩ := hs
  apply aeRC
  · exact (hF j hj).of_isClosed_subset
      (isClosed_iInter (fun i => isClosed_iInter (fun hi => (hF i hi).isClosed)))
      (fun x hx => mem_iInter.mp (mem_iInter.mp hx j) hj)
  · exact convex_iInter (fun i => convex_iInter (fun hi => hc i hi))
theorem aeRE
    {ι : Type v} (s : Finset ι) (F : ι → Set (Qa Real (Fin 3)))
    (hF : ∀ i ∈ s, Qg (F i)) (hc : ∀ i ∈ s, Convex Real (F i)) (n : Nat) :
    IsZero (aiG (⋃ i ∈ s, F i) (n + 4)) := by
  apply nJA s F 4 (fun i hi => (hF i hi).isClosed)
  intro t ht htn m
  exact skV t F htn
    (fun i hi => hF i (ht hi)) (fun i hi => hc i (ht hi)) m
theorem aeRF
    {ι : Type v} (s : Finset ι) (F : ι → Set (Qa Real (Fin 3)))
    (hF : ∀ i ∈ s, Qg (F i)) (hc : ∀ i ∈ s, Convex Real (F i))
    (a : aiG (⋃ i ∈ s, F i) 3)
    (ha : ∀ x, ∀ hx : x ∈ ⋃ i ∈ s, F i,
      ahH (singleton_subset_iff.mpr hx) 3 a = 0) :
    a = 0 := by
  apply skW s F 3
    (fun i hi => (hF i hi).isClosed) ?_ ?_ a ha
  · intro t ht htn n
    exact skV t F htn
      (fun i hi => hF i (ht hi)) (fun i hi => hc i (ht hi)) n
  · intro i hi b hb
    rcases (F i).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · have hz : IsZero (aiG (F i) 3) := by
        rw [h]
        exact i5d 3
      exact (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _
    · let := i5e
        (F i) (hF i hi) (hc i hi) x hx 3
      apply (ModuleCat.mono_iff_injective
        (ahH (singleton_subset_iff.mpr hx) 3)).mp inferInstance
      rw [map_zero]
      exact hb x hx
theorem aeRG
    (K : Set (Qa Real (Fin 3))) (hK : Qg K) (n : Nat) :
    IsZero (aiG K (n + 4)) := by
  have hz : ∀ a : aiG K (n + 4), a = 0 := by
    intro a
    obtain ⟨U, hU, hKU, hlift⟩ := aeRH K (n + 4) a
    obtain ⟨r, hr, s, hKs, hsU⟩ :=
      skU K U hK hU hKU
    let L := ⋃ x ∈ s, closedBall (x : Qa Real (Fin 3)) r
    have hKL : K ⊆ L := hKs.trans interior_subset
    obtain ⟨b, hb⟩ := hlift L hKL hsU
    have hb₀ : b = 0 :=
      (ModuleCat.isZero_iff_subsingleton.mp
        (aeRE s
          (fun x : K => closedBall (x : Qa Real (Fin 3)) r)
          (fun _ _ => isCompact_closedBall _ _) (fun _ _ => convex_closedBall _ _) n)).elim _ _
    rw [hb₀, map_zero] at hb
    exact hb.symm
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b => (hz a).trans (hz b).symm⟩
theorem skX
    (K : Set (Qa Real (Fin 3))) (hK : Qg K)
    (a : aiG K 3)
    (ha : ∀ x, ∀ hx : x ∈ K,
      ahH (singleton_subset_iff.mpr hx) 3 a = 0) :
    a = 0 := by
  obtain ⟨U, hU, hKU, b, hb⟩ := skY K 3 a
  change ahH hKU 3 b = a at hb
  have hlocal : ∀ x : K,
      ahH
        (singleton_subset_iff.mpr (hKU x.property)) 3 b = 0 := by
    intro x
    have he := congrArg (fun f => f b)
      (dwH
        (singleton_subset_iff.mpr x.property) hKU 3)
    change ahH (singleton_subset_iff.mpr x.property) 3
        (ahH hKU 3 b) =
      ahH
        (singleton_subset_iff.mpr (hKU x.property)) 3 b at he
    rw [hb] at he
    exact he.symm.trans (ha x x.property)
  have iJ : ∀ x : K, ∃ V : Set (Qa Real (Fin 3)),
      IsOpen V ∧ (x : Qa Real (Fin 3)) ∈ V ∧
        ahH (inter_subset_left : U ∩ V ⊆ U) 3 b = 0 := by
    intro x
    exact nJB
      U 3 b x (hKU x.property) (hlocal x)
  choose V hV hxV hbV using iJ
  let W := U ∩ ⋃ x : K, V x
  have hW : IsOpen W := hU.inter (isOpen_iUnion hV)
  have hKW : K ⊆ W := fun x hx => ⟨hKU hx, mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩⟩
  have l8V : ∀ y, ∀ hy : y ∈ W,
      ahH (singleton_subset_iff.mpr hy.1) 3 b = 0 := by
    intro y hy
    obtain ⟨x, hyV⟩ := mem_iUnion.mp hy.2
    have cQ : {y} ⊆ U ∩ V x := singleton_subset_iff.mpr ⟨hy.1, hyV⟩
    have he := congrArg (fun f => f b)
      (dwH cQ inter_subset_left 3)
    change ahH cQ 3
        (ahH inter_subset_left 3 b) =
      ahH (singleton_subset_iff.mpr hy.1) 3 b at he
    rw [hbV x, map_zero] at he
    exact he.symm
  obtain ⟨r, hr, s, hKs, hsW⟩ :=
    skU K W hK hW hKW
  let L := ⋃ x ∈ s, closedBall (x : Qa Real (Fin 3)) r
  have hKL : K ⊆ L := hKs.trans interior_subset
  have hLU : L ⊆ U := hsW.trans inter_subset_left
  let c : aiG L 3 := ahH hLU 3 b
  have hc : c = 0 := by
    apply aeRF s
      (fun x : K => closedBall (x : Qa Real (Fin 3)) r)
      (fun _ _ => isCompact_closedBall _ _) (fun _ _ => convex_closedBall _ _)
    intro y hy
    have he := congrArg (fun f => f b)
      (dwH (singleton_subset_iff.mpr hy) hLU 3)
    change ahH (singleton_subset_iff.mpr hy) 3 c =
      ahH (singleton_subset_iff.mpr (hLU hy)) 3 b at he
    exact he.trans (l8V y (hsW hy))
  have hca : ahH hKL 3 c = a := by
    dsimp only [c]
    rw [← ConcreteCategory.comp_apply, dwH]
    exact hb
  rw [hc, map_zero] at hca
  exact hca.symm
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory HomologicalComplex Set
universe u
namespace Poincare.Topology
variable {X : Type u} [Qe X]
theorem aeRn (A B : Set X) (n : Nat) :
    CategoryTheory.Projective ((cxO A B).X n) := by
  let := iOb X n
  let r : CategoryTheory.Retract ((cxO A B).X n)
      ((zY X).X n) :=
    { i := ModuleCat.ofHom (fBY A B n)
      r := (cdY A B).f n
      retract := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        exact skS A B n }
  exact r.projective
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory HomologicalComplex
universe u
namespace Poincare.Topology
variable {X Y : Type u} [Qe X] [Qe Y]
theorem aeTb
    (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B)
    (z : a2o A 3) (phi : emh B 1) :
    homologyMap (aju.map (TopCat.ofHom f)) 2
        (djn A z
          (homologyMap (ao1 (aqg f hf)) 1 phi)) =
      djn B
        (homologyMap (aqg f hf) 3 z) phi := by
  obtain ⟨cz, hcz⟩ := cNP
    (ahz A) 4 3 2 (by simp) (by simp) z
  obtain ⟨a3H, cFg⟩ := cNP
    (azc B) 0 1 2 (by simp) (by simp) phi
  let fr := aqg f hf
  let g := ao1 fr
  let F := aju.map (TopCat.ofHom f)
  rw [← hcz, ← cFg]
  have hres := b4b fr 4 3 2 (by simp) (by simp) cz
  have hpush := b4b g 0 1 2 (by simp) (by simp) a3H
  rw [hres, hpush]
  let c6Y := bN3
    ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.up Nat) 0 1 2).map g) a3H
  let zy := bN3
    ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.down Nat) 4 3 2).map fr) cz
  have jdq : (zY X).d 2 1 (aDe A 2 1 cz.val c6Y.val) = 0 := by
    have hb := kEX A cz.val c6Y.val
    have hz : (ahz A).d 3 2 cz.val = 0 := cz.property
    have hp : (azc A).d 1 2 c6Y.val = 0 := c6Y.property
    rw [hz, hp] at hb
    have hzero : aDe A 1 1
        (0 : (ahz A).X 2) c6Y.val = 0 := by
      rw [LinearMap.map_zero]
      exact LinearMap.zero_apply _
    rw [(aDe A 1 2 cz.val).map_zero, hzero] at hb
    simpa using hb
  have fXk : (zY Y).d 2 1 (aDe B 2 1 zy.val a3H.val) = 0 := by
    have hb := kEX B zy.val a3H.val
    have hz : (ahz B).d 3 2 zy.val = 0 := zy.property
    have hp : (azc B).d 1 2 a3H.val = 0 := a3H.property
    rw [hz, hp] at hb
    have hzero : aDe B 1 1
        (0 : (ahz B).X 2) a3H.val = 0 := by
      rw [LinearMap.map_zero]
      exact LinearMap.zero_apply _
    rw [(aDe B 1 2 zy.val).map_zero, hzero] at hb
    simpa using hb
  let jdr : LinearMap.ker (((zY X).sc' 3 2 1).g.hom) :=
    ⟨aDe A 2 1 cz.val c6Y.val, jdq⟩
  let jds : LinearMap.ker (((zY Y).sc' 3 2 1).g.hom) :=
    ⟨aDe B 2 1 zy.val a3H.val, fXk⟩
  simp only [aHe]
  rw [jdt, jdt]
  change homologyMap F 2
      (aHe (zY X) 3 2 1 (by simp) (by simp) jdr) =
    aHe (zY Y) 3 2 1 (by simp) (by simp) jds
  rw [b4b]
  apply congrArg ((zY Y).homologyIsoSc' 3 2 1 (by simp) (by simp)).inv
  apply congrArg (fun z => a8x ((zY Y).sc' 3 2 1) z)
  apply Subtype.ext
  exact gkl f hf 2 1 cz.val a3H.val
theorem slX
    (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B)
    (z : a2o A 3) (phi : emh B 2) :
    homologyMap (aju.map (TopCat.ofHom f)) 1
        (cqC A z
          (homologyMap (ao1 (aqg f hf)) 2 phi)) =
      cqC B
        (homologyMap (aqg f hf) 3 z) phi := by
  obtain ⟨cz, hcz⟩ := cNP
    (ahz A) 4 3 2 (by simp) (by simp) z
  obtain ⟨a3H, cFg⟩ := cNP
    (azc B) 1 2 3 (by simp) (by simp) phi
  let fr := aqg f hf
  let g := ao1 fr
  let F := aju.map (TopCat.ofHom f)
  rw [← hcz, ← cFg]
  have hres := b4b fr 4 3 2 (by simp) (by simp) cz
  have hpush := b4b g 1 2 3 (by simp) (by simp) a3H
  rw [hres, hpush]
  let c6Y := bN3
    ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.up Nat) 1 2 3).map g) a3H
  let zy := bN3
    ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.down Nat) 4 3 2).map fr) cz
  have jdq : (zY X).d 1 0 (aDe A 1 2 cz.val c6Y.val) = 0 := by
    have hz : (ahz A).d 3 2 cz.val = 0 := cz.property
    have hp : (azc A).d 2 3 c6Y.val = 0 := c6Y.property
    have hb := kEY A cz.val c6Y.val
    rw [hz, hp] at hb
    have hzero : aDe A 0 2
        (0 : (ahz A).X 2) c6Y.val = 0 := by
      rw [LinearMap.map_zero]
      exact LinearMap.zero_apply _
    rw [hzero, (aDe A 0 3 cz.val).map_zero] at hb
    simpa using hb
  have fXk : (zY Y).d 1 0 (aDe B 1 2 zy.val a3H.val) = 0 := by
    have hz : (ahz B).d 3 2 zy.val = 0 := zy.property
    have hp : (azc B).d 2 3 a3H.val = 0 := a3H.property
    have hb := kEY B zy.val a3H.val
    rw [hz, hp] at hb
    have hzero : aDe B 0 2
        (0 : (ahz B).X 2) a3H.val = 0 := by
      rw [LinearMap.map_zero]
      exact LinearMap.zero_apply _
    rw [hzero, (aDe B 0 3 zy.val).map_zero] at hb
    simpa using hb
  let jdr : LinearMap.ker (((zY X).sc' 2 1 0).g.hom) :=
    ⟨aDe A 1 2 cz.val c6Y.val, jdq⟩
  let jds : LinearMap.ker (((zY Y).sc' 2 1 0).g.hom) :=
    ⟨aDe B 1 2 zy.val a3H.val, fXk⟩
  simp only [aHe]
  rw [g5w, g5w]
  change homologyMap F 1
      (aHe (zY X) 2 1 0 (by simp) (by simp) jdr) =
    aHe (zY Y) 2 1 0 (by simp) (by simp) jds
  rw [b4b]
  apply congrArg ((zY Y).homologyIsoSc' 2 1 0 (by simp) (by simp)).inv
  apply congrArg (fun z => a8x ((zY Y).sc' 2 1 0) z)
  apply Subtype.ext
  exact gkl f hf 1 2 cz.val a3H.val
theorem slQ
    (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B)
    (z : a2o A 3) (phi : emh B 3) :
    homologyMap (aju.map (TopCat.ofHom f)) 0
        (cxQ A z
          (homologyMap (ao1 (aqg f hf)) 3 phi)) =
      cxQ B
        (homologyMap (aqg f hf) 3 z) phi := by
  obtain ⟨cz, hcz⟩ := cNP
    (ahz A) 4 3 2 (by simp) (by simp) z
  obtain ⟨a3H, cFg⟩ := cNP
    (azc B) 2 3 4 (by simp) (by simp) phi
  let fr := aqg f hf
  let g := ao1 fr
  let F := aju.map (TopCat.ofHom f)
  rw [← hcz, ← cFg]
  have hres := b4b fr 4 3 2 (by simp) (by simp) cz
  have hpush := b4b g 2 3 4 (by simp) (by simp) a3H
  rw [hres, hpush]
  let c6Y := bN3
    ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.up Nat) 2 3 4).map g) a3H
  let zy := bN3
    ((shortComplexFunctor' (ModuleCat.{u} Int) (ComplexShape.down Nat) 4 3 2).map fr) cz
  have jdq : (zY X).d 0 0 (aDe A 0 3 cz.val c6Y.val) = 0 := by
    rw [(zY X).shape 0 0 (by simp)]
    simp
  have fXk : (zY Y).d 0 0 (aDe B 0 3 zy.val a3H.val) = 0 := by
    rw [(zY Y).shape 0 0 (by simp)]
    simp
  let jdr : LinearMap.ker (((zY X).sc' 1 0 0).g.hom) :=
    ⟨aDe A 0 3 cz.val c6Y.val, jdq⟩
  let jds : LinearMap.ker (((zY Y).sc' 1 0 0).g.hom) :=
    ⟨aDe B 0 3 zy.val a3H.val, fXk⟩
  simp only [aHe]
  rw [g5x, g5x]
  change homologyMap F 0
      (aHe (zY X) 1 0 0 (by simp) (by simp) jdr) =
    aHe (zY Y) 1 0 0 (by simp) (by simp) jds
  rw [b4b]
  apply congrArg ((zY Y).homologyIsoSc' 1 0 0 (by simp) (by simp)).inv
  apply congrArg (fun z => a8x ((zY Y).sc' 1 0 0) z)
  apply Subtype.ext
  exact gkl f hf 0 3 cz.val a3H.val
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex Metric Set
open scoped ContinuousMap
universe u
namespace Poincare.Topology
theorem aeQ0
    {X Y : Type u} [Qe X] [Qe Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y)) :
    IsIso (homologyMap (aju.map (TopCat.ofHom f)) 0) := by
  let := dLJ X
  let := dLJ Y
  have he : homologyMap (aju.map (TopCat.ofHom f)) 0 =
      bjZ X ≫ inv (bjZ Y) := by
    apply (cancel_mono (bjZ Y)).mp
    rw [eGv, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  rw [he]
  infer_instance
theorem aeQ1 :
    IsZero (ayQ (sphere (0 : Qa Real (Fin 3)) 1) 1) := by
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    kAv 1
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  let AB : Set B := (Subtype.val : B → sphere (0 : Qa Real (Fin 3)) 1) ⁻¹' A
  let e : AB ≃ₕ sphere (0 : Qa Real (Fin 2)) 1 :=
    ((kEy A B).symm.toHomotopyEquiv).trans hAB
  let : PathConnectedSpace (sphere (0 : Qa Real (Fin 2)) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  let := dLJ
    (sphere (0 : Qa Real (Fin 2)) 1)
  let eH := cjH e 0
  have d2t : IsIso (bjZ AB) := by
    rw [← eGv e.toFun]
    change IsIso (eH.hom ≫ _)
    infer_instance
  let := d2t
  exact (isZero_kernel_of_mono (bjZ AB)).of_iso
    (skF A B hA hB hcover ≪≫
      gjF (⟨Subtype.val, continuous_subtype_val⟩ : C(AB, B)))
theorem aeQ2 (n : Nat) (hn : n < 3) :
    IsZero (a2o
      ({0}ᶜ : Set (Qa Real (Fin 3))) n) := by
  let E := Qa Real (Fin 3)
  let A : Set E := {0}ᶜ
  let : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (by simp [E])) (0 : E))
  let : IsIso (homologyMap (ahU A) 0) :=
    aeQ0 (⟨Subtype.val, continuous_subtype_val⟩ : C(A, E))
  let S := bRw A
  interval_cases n
  · apply (exactAt_iff_isZero_homology _ _).mp
    refine S.exactAt_X₃ 0 ?_ ?_
    · change Epi (homologyMap (ahU A) 0)
      infer_instance
    · intro j hj
      exact False.elim (by change j + 1 = 0 at hj; omega)
  · apply (exactAt_iff_isZero_homology _ _).mp
    refine S.exactAt_X₃ 1 ?_ ?_
    · exact (cJA E 1 (by decide)).epi _
    · intro j hj
      have hj0 : j = 0 := by change j + 1 = 1 at hj; omega
      subst j
      change Mono (homologyMap (ahU A) 0)
      infer_instance
  · exact aeQ1.of_iso
      (g1K A 0 ≪≫
        cjH (e6K E) 1)
theorem aeQ3 (n : Nat) (hn : n ≠ 3) :
    IsZero (a2o
      ({0}ᶜ : Set (Qa Real (Fin 3))) n) := by
  by_cases nW : n < 3
  · exact aeQ2 n nW
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 4 := ⟨n - 4, by omega⟩
    exact aeQ4 k
theorem nJt
    (r : Real) (hr : 0 ≤ r) (n : Nat) (hn : n ≠ 3) :
    IsZero (aiG
      (closedBall (0 : Qa Real (Fin 3)) r) n) := by
  let := aeQ5
    (0 : Qa Real (Fin 3)) r hr n
  exact (aeQ3 n hn).of_iso
    (asIso (homologyMap (kEz
      (0 : Qa Real (Fin 3)) r hr) n))
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u v
namespace Poincare.Topology
variable {X : Type u} {Y : Type v} [Qe X] [Qe Y]
def mxs (e : X ≃ₜ Y) (n : Nat) :
    ayQ X n ≃ₗ[Int] ayQ Y n :=
  jc7 (zY X) (zY Y)
    (cjX e) (slj e) n
def nJ2 (e : X ≃ₜ Y)
    (A : Set X) (B : Set Y) (h : ∀ x, x ∈ A ↔ e x ∈ B) (n : Nat) :
    a2o A n ≃ₗ[Int] a2o B n :=
  jc7 (ahz A) (ahz B)
    (gj7 e A B h)
    (aeSs e A B h) n
theorem aeSX (e : X ≃ₜ Y)
    {A A' : Set X} {B B' : Set Y}
    (h : ∀ x, x ∈ A ↔ e x ∈ B) (h' : ∀ x, x ∈ A' ↔ e x ∈ B')
    (hA : A ⊆ A') (hB : B ⊆ B') (n : Nat) (a : a2o A n) :
    nJ2 e A' B' h' n
        (homologyMap (aAK hA) n a) =
      homologyMap (aAK hB) n
        (nJ2 e A B h n a) :=
  aeSY _ _ _ _
    (aAK hA) (aAK hB)
    (fun n c => (aeSt e h h' hA hB n c).symm) n a
def jc8 (e : Qc X Y)
    (K : Set X) (hK : K ⊆ e.source) (n : Nat) :
    a2o ((Subtype.val : e.source → X) ⁻¹' Kᶜ) n ≃ₗ[Int]
      a2o ((Subtype.val : e.target → Y) ⁻¹' (e '' K)ᶜ) n :=
  nJ2 e.toHomeomorphSourceTarget _ _ (by
    intro p
    change p.val ∉ K ↔ e p.val ∉ e '' K
    constructor
    · intro hp he
      obtain ⟨k, hk, hkp⟩ := he
      exact hp ((e.injOn (hK hk) p.property hkp) ▸ hk)
    · intro hp hk
      exact hp ⟨p.val, hk, rfl⟩) n
theorem aeSZ (e : Qc X Y)
    {K L : Set X} (hK : K ⊆ e.source) (hL : L ⊆ e.source) (hLK : L ⊆ K)
    (n : Nat) (a : a2o ((Subtype.val : e.source → X) ⁻¹' Kᶜ) n) :
    jc8 e L hL n
        (homologyMap (aAK
          (Set.preimage_mono (Set.compl_subset_compl.mpr hLK))) n a) =
      homologyMap (aAK
        (Set.preimage_mono (Set.compl_subset_compl.mpr (Set.image_mono hLK)))) n
          (jc8 e K hK n a) :=
  aeSX _ _ _ _ _ n a
def gj9 [T2Space X] [T2Space Y]
    (e : Qc X Y) (K : Set X)
    (hK : Qg K) (hKs : K ⊆ e.source) (n : Nat) :
    aiG K n ≃ₗ[Int] aiG (e '' K) n :=
  (c6W K e.source hK.isClosed e.open_source hKs
    n).toLinearEquiv.symm.trans
    ((jc8 e K hKs n).trans
      (c6W (e '' K) e.target
        (hK.image_of_continuousOn (e.continuousOn.mono hKs)).isClosed e.open_target
        (by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hKs hx)) n).toLinearEquiv)
theorem kER [T2Space X] [T2Space Y]
    (e : Qc X Y) {K L : Set X}
    (hK : Qg K) (hL : Qg L) (hKs : K ⊆ e.source)
    (hLs : L ⊆ e.source) (hLK : L ⊆ K) (n : Nat) (a : aiG K n) :
    gj9 e L hL hLs n
        (ahH hLK n a) =
      ahH (Set.image_mono hLK) n
        (gj9 e K hK hKs n a) := by
  let SK := (c6W K e.source hK.isClosed e.open_source hKs
    n).toLinearEquiv
  let SL := (c6W L e.source hL.isClosed e.open_source hLs
    n).toLinearEquiv
  let TK := (c6W (e '' K) e.target
    (hK.image_of_continuousOn (e.continuousOn.mono hKs)).isClosed e.open_target
    (by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hKs hx)) n).toLinearEquiv
  let TL := (c6W (e '' L) e.target
    (hL.image_of_continuousOn (e.continuousOn.mono hLs)).isClosed e.open_target
    (by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hLs hx)) n).toLinearEquiv
  let r := homologyMap (aAK
    (Set.preimage_mono (f := (Subtype.val : e.source → X))
      (Set.compl_subset_compl.mpr hLK))) n
  let s := homologyMap (aAK
    (Set.preimage_mono (f := (Subtype.val : e.target → Y))
      (Set.compl_subset_compl.mpr (Set.image_mono (f := e) hLK)))) n
  have hS (z : a2o ((Subtype.val : e.source → X) ⁻¹' Kᶜ) n) :
      ahH hLK n (SK z) = SL (r z) := by
    have h := congrArg (fun f => homologyMap f n)
      (slO hLK e.source)
    rw [homologyMap_comp, homologyMap_comp] at h
    exact congrArg (fun f => f z) h
  have hT (z : a2o ((Subtype.val : e.target → Y) ⁻¹' (e '' K)ᶜ) n) :
      ahH (Set.image_mono hLK) n (TK z) = TL (s z) := by
    have h := congrArg (fun f => homologyMap f n)
      (slO (Set.image_mono (f := e) hLK) e.target)
    rw [homologyMap_comp, homologyMap_comp] at h
    exact congrArg (fun f => f z) h
  have aeS0 : SL.symm (ahH hLK n a) = r (SK.symm a) := by
    apply SL.injective
    rw [LinearEquiv.apply_symm_apply, ← hS, LinearEquiv.apply_symm_apply]
  change TL (jc8 e L hLs n
      (SL.symm (ahH hLK n a))) =
    ahH (Set.image_mono hLK) n
      (TK (jc8 e K hKs n (SK.symm a)))
  rw [aeS0, aeSZ e hKs hLs hLK n, hT]
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex Set
universe u v
namespace Poincare.Topology
variable {X : Type u} [Qe X]
def aTK (K : Set X) (d : Nat) : Prop :=
  ∀ a : aiG K d,
    (∀ x : X, ∀ hx : x ∈ K,
      ahH (singleton_subset_iff.mpr hx) d a = 0) → a = 0
theorem gjE [T2Space X] [RegularSpace X]
    (K : Set X) (hK : Qg K) (U : K → Set X)
    (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x : K, (x : X) ∈ U x) :
    ∃ s : Finset K, ∃ F : K → Set X,
      (∀ x, Qg (F x) ∧ F x ⊆ K ∩ U x) ∧ (⋃ x ∈ s, F x) = K := by
  have hN : ∀ x : K, ∃ N : Set X,
      N ∈ nhds (x : X) ∧ IsClosed N ∧ N ⊆ U x :=
    fun x => exists_mem_nhds_isClosed_subset ((hU x).mem_nhds (hxU x))
  choose N hxN czr hNU using hN
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => interior (N x))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr
      ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hxN ⟨x, hx⟩)⟩)
  refine ⟨s, fun x => K ∩ N x,
    (fun x => ⟨hK.inter_right (czr x), inter_subset_inter_right K (hNU x)⟩), ?_⟩
  apply subset_antisymm (iUnion₂_subset (fun _ _ => inter_subset_left))
  intro y hy
  obtain ⟨x, hxs, hyN⟩ := mem_iUnion₂.mp (hs hy)
  exact mem_iUnion₂.mpr ⟨x, hxs, hy, interior_subset hyN⟩
theorem g4F [T2Space X] [RegularSpace X]
    (K : Set X) (hK : Qg K) (d : Nat)
    (hlocal : ∀ x : X, x ∈ K → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ L : Set X, Qg L → L ⊆ U →
        (∀ n : Nat, IsZero (aiG L (n + (d + 1)))) ∧
          aTK L d) :
    (∀ n : Nat, IsZero (aiG K (n + (d + 1)))) ∧
      aTK K d := by
  classical
  choose U hU hxU aJ9 using fun x : K => hlocal x x.property
  obtain ⟨s, F, hF, hFK⟩ := gjE K hK U hU hxU
  have hclosed : ∀ x ∈ s, IsClosed (F x) := fun x _ => (hF x).1.isClosed
  have hI : ∀ t : Finset K, t ⊆ s → t.Nonempty → ∀ n : Nat,
      IsZero (aiG (⋂ x ∈ t, F x) (n + (d + 1))) := by
    intro t ht htn n
    obtain ⟨x, hxt⟩ := htn
    have hcompact : Qg (⋂ y ∈ t, F y) :=
      (hF x).1.of_isClosed_subset
        (isClosed_iInter (fun y => isClosed_iInter (fun _ => (hF y).1.isClosed)))
        (fun z hz => mem_iInter.mp (mem_iInter.mp hz x) hxt)
    have hsub : (⋂ y ∈ t, F y) ⊆ U x := fun z hz =>
      ((hF x).2 (mem_iInter.mp (mem_iInter.mp hz x) hxt)).2
    exact (aJ9 x _ hcompact hsub).1 n
  constructor
  · intro n
    simpa only [hFK] using
      nJA s F (d + 1) hclosed hI n
  · have hd : aTK (⋃ x ∈ s, F x) d := by
      intro a ha
      apply skW s F d hclosed hI ?_ a ha
      intro x hx
      exact (aJ9 x (F x) (hF x).1 (fun z hz => ((hF x).2 hz).2)).2
    simpa only [hFK] using hd
@[simp]
theorem bVv
    {K L D : Set X} (hKL : K ⊆ L) (hLD : L ⊆ D) (n : Nat)
    (a : aiG D n) :
    ahH hKL n (ahH hLD n a) =
      ahH (hKL.trans hLD) n a :=
  congrArg (fun f => f a) (dwH hKL hLD n)
theorem g4C [T2Space X]
    (d : Nat) (hD : ∀ L : Set X, Qg L → aTK L d)
    (omega : ∀ x : X, aiG ({x} : Set X) d)
    {ι : Type v} (s : Finset ι) (F : ι → Set X)
    (hF : ∀ i ∈ s, Qg (F i))
    (ctp : ∀ i ∈ s, ∃ a : aiG (F i) d,
      ∀ x : X, ∀ hx : x ∈ F i,
        ahH (singleton_subset_iff.mpr hx) d a = omega x) :
    ∃ a : aiG (⋃ i ∈ s, F i) d,
      ∀ x : X, ∀ hx : x ∈ ⋃ i ∈ s, F i,
        ahH (singleton_subset_iff.mpr hx) d a = omega x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, ?_⟩
      intro x hx
      simp at hx
  | @insert i s hi ih =>
      have hrest : ∀ j ∈ s, Qg (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
      obtain ⟨b, hb⟩ := ctp i (Finset.mem_insert_self i s)
      obtain ⟨c, hc⟩ := ih hrest (fun j hj => ctp j (Finset.mem_insert_of_mem hj))
      let L := ⋃ j ∈ s, F j
      have hL : Qg L := s.isCompact_biUnion hrest
      have lV : ahH (inter_subset_left : F i ∩ L ⊆ F i) d b =
          ahH (inter_subset_right : F i ∩ L ⊆ L) d c := by
        apply sub_eq_zero.mp
        apply hD (F i ∩ L) ((hF i (Finset.mem_insert_self i s)).inter_right hL.isClosed)
        intro x hx
        rw [map_sub, bVv,
          bVv, hb x hx.1, hc x hx.2, sub_self]
      obtain ⟨a, hab, hac⟩ := gfL (F i) L
        (hF i (Finset.mem_insert_self i s)).isClosed hL.isClosed d b c lV
      rw [Finset.set_biUnion_insert]
      refine ⟨a, ?_⟩
      intro x hx
      rcases hx with hx | hx
      · have he := bVv
          (singleton_subset_iff.mpr hx) (subset_union_left : F i ⊆ F i ∪ L) d a
        rw [hab] at he
        exact he.symm.trans (hb x hx)
      · have he := bVv
          (singleton_subset_iff.mpr hx) (subset_union_right : L ⊆ F i ∪ L) d a
        rw [hac] at he
        exact he.symm.trans (hc x hx)
theorem eWu [T2Space X] [RegularSpace X]
    (d : Nat) (hD : ∀ L : Set X, Qg L → aTK L d)
    (omega : ∀ x : X, aiG ({x} : Set X) d)
    (K : Set X) (hK : Qg K)
    (hlocal : ∀ x : X, x ∈ K → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ b : aiG U d,
        ∀ y : X, ∀ hy : y ∈ U,
          ahH (singleton_subset_iff.mpr hy) d b = omega y) :
    ∃! a : aiG K d,
      ∀ x : X, ∀ hx : x ∈ K,
        ahH (singleton_subset_iff.mpr hx) d a = omega x := by
  classical
  choose U hU hxU b hb using fun x : K => hlocal x x.property
  obtain ⟨s, F, hF, hFK⟩ := gjE K hK U hU hxU
  have ctp : ∀ x ∈ s, ∃ a : aiG (F x) d,
      ∀ y : X, ∀ hy : y ∈ F x,
        ahH (singleton_subset_iff.mpr hy) d a = omega y := by
    intro x hx
    have hsub : F x ⊆ U x := fun y hy => ((hF x).2 hy).2
    refine ⟨ahH hsub d (b x), ?_⟩
    intro y hy
    rw [bVv]
    exact hb x y (hsub hy)
  have hex : ∃ a : aiG K d,
      ∀ x : X, ∀ hx : x ∈ K,
        ahH (singleton_subset_iff.mpr hx) d a = omega x := by
    let P (L : Set X) : Prop := ∃ a : aiG L d,
      ∀ x : X, ∀ hx : x ∈ L,
        ahH (singleton_subset_iff.mpr hx) d a = omega x
    have h : P (⋃ x ∈ s, F x) := g4C d hD omega s F
      (fun x _ => (hF x).1) ctp
    exact hFK ▸ h
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ha, ?_⟩
  intro b hb
  apply sub_eq_zero.mp
  apply hD K hK
  intro x hx
  rw [map_sub, hb x hx, ha x hx, sub_self]
end Poincare.Topology
end
end
section
set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace Poincare.Analysis.Elliptic
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem ad69
    {O : Set E} {u φ : E → ℝ} {A B : ℝ≥0}
    (hu : Jg A u O) (huB : ∀ x ∈ O, |u x| ≤ B)
    (hφ : Ql ℝ (⊤ : ℕ∞) φ) (hφc : Qh φ)
    (hφO : tsupport φ ⊆ O) :
    ∃ C : ℝ≥0, Jc C (fun x => φ x * u x) := by
  obtain ⟨w, hw, heq⟩ := hu.extend_real
  let z : E → ℝ := fun x => max (-(B : ℝ)) (min (B : ℝ) (w x))
  have hz : Jc A z := (hw.const_min _).const_max _
  have hzB (x) : |z x| ≤ B := abs_le.mpr
    ⟨le_max_left _ _, max_le (neg_le_self B.coe_nonneg) (min_le_left _ _)⟩
  have hprod : (fun x => φ x * z x) = (fun x => φ x * u x) := by
    funext x
    by_cases hx : φ x = 0
    · simp only [hx, zero_mul]
    · have xQ := hφO (subset_tsupport _ hx)
      have hb := abs_le.mp (huB x xQ)
      simp only [z, ← heq xQ, min_eq_right hb.2, max_eq_right hb.1]
  rw [← hprod]
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ (by simp)
  obtain ⟨D, hD⟩ := hφc.exists_bound_of_continuous hφ.continuous
  let D' : ℝ≥0 := ⟨max D 0, le_max_right _ _⟩
  have hD' (x) : |φ x| ≤ D' := (hD x).trans (le_max_left _ _)
  refine ⟨D' * A + B * C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hp := hC.dist_le_mul x y
  have hq := hz.dist_le_mul x y
  simp only [Real.dist_eq] at hp hq ⊢
  calc
    |φ x * z x - φ y * z y| = |φ x * (z x - z y) + z y * (φ x - φ y)| := by ring_nf
    _ ≤ |φ x * (z x - z y)| + |z y * (φ x - φ y)| := abs_add_le _ _
    _ = |φ x| * |z x - z y| + |z y| * |φ x - φ y| := by rw [abs_mul, abs_mul]
    _ ≤ D' * (A * dist x y) + B * (C * dist x y) :=
      add_le_add (mul_le_mul (hD' x) hq (abs_nonneg _) D'.coe_nonneg)
        (mul_le_mul (hzB y) hp (abs_nonneg _) B.coe_nonneg)
    _ = ((D' * A + B * C : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
theorem ad68
    {O : Set E} (hOc : Qg (closure O)) {u φ : E → ℝ} {A : ℝ≥0}
    (hu : Jg A u (closure O))
    (hφ : Ql ℝ (⊤ : ℕ∞) φ) (hφc : Qh φ)
    (hφO : tsupport φ ⊆ O) :
    ∃ C : ℝ≥0, Jc C (fun x => φ x * Real.exp (-u x)) := by
  have hn := hu.neg
  have hcompact : Qg ((fun x => -u x) '' closure O) :=
    hOc.image_of_continuousOn hn.continuousOn
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn Real.continuous_exp.continuousOn
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcompact
    Real.contDiff_exp.locallyLipschitz.locallyLipschitzOn
  apply ad69 ((hL.comp hn (mapsTo_image _ _)).mono subset_closure)
    (B := ⟨max B 0, le_max_right _ _⟩) ?_ hφ hφc hφO
  intro x hx
  exact (hB _ (mem_image_of_mem _ (subset_closure hx))).trans (le_max_left _ _)
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators
open Poincare.Analysis.Sobolev.Weak
namespace Poincare.Analysis.Elliptic
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem saG
    {O : Set E} (hO : IsOpen O) {u v : E → ℝ} {A B ε : ℝ≥0}
    (hu : Jg A u O) (hv : Jg B v O)
    (zL : ∀ x ∈ O, |u x - v x| ≤ ε) :
    MemLp (fun x => v x - u x + ε) ∞ (volume.restrict O) := by
  apply memLp_top_of_bound
    (((hv.continuousOn.sub hu.continuousOn).add continuousOn_const).aestronglyMeasurable
      hO.measurableSet) (2 * (ε : ℝ))
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [Real.norm_eq_abs]
  have h := abs_le.mp (zL x hx)
  apply abs_le.mpr
  constructor <;> linarith [ε.coe_nonneg]
theorem ad7a
    {O : Set E} (hO : IsOpen O) {F G : Fin d → E → ℝ} {f g u v φ : E → ℝ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict O))
    (hG : ∀ i, MemLp (G i) 2 (volume.restrict O))
    (hf : MemLp f 2 (volume.restrict O)) (hg : MemLp g 2 (volume.restrict O))
    (nAU : ∀ ψ : E → ℝ, Ql ℝ (⊤ : ℕ∞) ψ → Qh ψ →
      tsupport ψ ⊆ O → (∀ x, 0 ≤ ψ x) →
      (∫ x in O, ∑ i, F i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) ≤
        ∫ x in O, f x * ψ x)
    (nAV : ∀ ψ : E → ℝ, Ql ℝ (⊤ : ℕ∞) ψ → Qh ψ →
      tsupport ψ ⊆ O → (∀ x, 0 ≤ ψ x) →
      (∫ x in O, ∑ i, G i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) ≤
        ∫ x in O, g x * ψ x)
    {A B ε : ℝ≥0} (hu : Jg A u O) (hv : Jg B v O)
    (zL : ∀ x ∈ O, |u x - v x| ≤ ε)
    (hφ : Ql ℝ (⊤ : ℕ∞) φ) (hφc : Qh φ)
    (hφO : tsupport φ ⊆ O) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) :
    (∫ x in O, φ x * ∑ i, (G i x - F i x) *
      (fderiv ℝ u x (EuclideanSpace.single i 1) - fderiv ℝ v x (EuclideanSpace.single i 1))) ≤
      (∫ x in O, f x * (φ x * (v x - u x + ε))) +
      (∫ x in O, g x * (φ x * (u x - v x + ε))) -
      ∫ x in O, ∑ i, ((v x - u x + ε) * F i x + (u x - v x + ε) * G i x) *
        fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  let du := fun i x => fderiv ℝ u x (EuclideanSpace.single i 1)
  let dv := fun i x => fderiv ℝ v x (EuclideanSpace.single i 1)
  let dφ := fun i x => fderiv ℝ φ x (EuclideanSpace.single i 1)
  let w := fun x => v x - u x + (ε : ℝ)
  let z := fun x => u x - v x + (ε : ℝ)
  have eo9 : ∀ x ∈ O, |v x - u x| ≤ ε := by simpa only [abs_sub_comm] using zL
  have hw := saG hO hu hv zL
  have hz := saG hO hv hu eo9
  have hdu (i) : MemLp (du i) ∞ (volume.restrict O) :=
    b0L hO hu _
  have hdv (i) : MemLp (dv i) ∞ (volume.restrict O) :=
    b0L hO hv _
  have hp : MemLp φ 2 (volume.restrict O) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict O
  have hdp (i) : MemLp (dφ i) 2 (volume.restrict O) := by
    have h := (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply
      (contDiff_const (c := EuclideanSpace.single i (1 : ℝ)))
    exact (h.continuous.memLp_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) _)).restrict O
  let L₁ := fun x => ∑ i, F i x * (φ x * (dv i x - du i x) + w x * dφ i x)
  let L₂ := fun x => ∑ i, G i x * (φ x * (du i x - dv i x) + z x * dφ i x)
  let energy := fun x => φ x * ∑ i, (G i x - F i x) * (du i x - dv i x)
  let boundary := fun x => ∑ i, (w x * F i x + z x * G i x) * dφ i x
  have ad7 {a b : E → ℝ} (ha : MemLp a ∞ (volume.restrict O))
      (hb : MemLp b 2 (volume.restrict O)) :
      MemLp (fun x => b x * a x) 2 (volume.restrict O) := ha.mul' hb
  have gYd {a b : E → ℝ} (ha : MemLp a ∞ (volume.restrict O))
      (hb : MemLp b 2 (volume.restrict O)) :
      MemLp (fun x => a x * b x) 2 (volume.restrict O) := hb.mul' ha
  have hL₁ : IntegrableOn L₁ O := by
    apply integrable_finsetSum
    intro i _
    exact (hF i).integrable_mul
      ((ad7 ((hdv i).sub (hdu i)) hp).add (gYd hw (hdp i)))
  have hL₂ : IntegrableOn L₂ O := by
    apply integrable_finsetSum
    intro i _
    exact (hG i).integrable_mul
      ((ad7 ((hdu i).sub (hdv i)) hp).add (gYd hz (hdp i)))
  have he : IntegrableOn energy O := by
    have hsum : IntegrableOn
        (fun x => ∑ i, (G i x - F i x) * (φ x * (du i x - dv i x))) O := by
      apply integrable_finsetSum
      intro i _
      exact ((hG i).sub (hF i)).integrable_mul (ad7 ((hdu i).sub (hdv i)) hp)
    convert hsum using 1
    funext x
    dsimp only [energy]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hb : IntegrableOn boundary O := by
    apply integrable_finsetSum
    intro i _
    have h := ((hF i).integrable_mul (gYd hw (hdp i))).add
      ((hG i).integrable_mul (gYd hz (hdp i)))
    convert h using 1
    funext x
    dsimp only [Pi.add_apply, Pi.mul_apply, w, z]
    ring
  have aro : (∫ x in O, energy x) + (∫ x in O, boundary x) =
      (∫ x in O, L₁ x) + ∫ x in O, L₂ x := by
    rw [← integral_add he hb, ← integral_add hL₁ hL₂]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [energy, boundary, L₁, L₂]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have fO := sar hO hF hf nAU hu hv zL hφ hφc hφO hφ0 hφ1
  have kJ := sar hO hG hg nAV hv hu eo9 hφ hφc hφO hφ0 hφ1
  change (∫ x in O, energy x) ≤ _ - ∫ x in O, boundary x
  change (∫ x in O, L₁ x) ≤ _ at fO
  change (∫ x in O, L₂ x) ≤ _ at kJ
  linarith
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal BigOperators
namespace Poincare.Analysis.Sobolev.kBJ
open aOi bR5 dM7
open kB0
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private theorem kB1
    {a v w : E → ℝ} (ha : Qr a) (hac : Qh a)
    (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    Integrable (fun x => a x * v x * w x) volume := by
  obtain ⟨C, _, hC⟩ := di5 ha hac
  have ham := fAW ha.aestronglyMeasurable hC hv
  simpa only [Pi.mul_def] using ham.integrable_mul hw
omit [NeZero d] in
private theorem aea5
    (A : E → Fin d → Fin d → ℝ) (p : Fin d → E → ℝ)
    (k j : Fin d) {h : ℝ} (hh : h ≠ 0) (x : E) :
    oI k h (fun y => ∑ i, A y i j * p i y) x =
      ∑ i, (translate k h (fun y => A y i j) x * oI k h (p i) x +
        oI k h (fun y => A y i j) x * p i x) := by
  simp only [a3Y k hh]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [translate]
  ring
theorem nBN
    {Ω : Set E} (B : apg d Ω)
    {u : E → ℝ} (hu : MemLp u 2 volume)
    {p : Fin d → E → ℝ} (hp : ∀ i, MemLp (p i) 2 volume)
    {η : E → ℝ} (hη : Ql ℝ (⊤ : ℕ∞) η) (hηc : Qh η)
    (k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    (∑ j : Fin d, ∫ x,
      oI k h (fun y => ∑ i : Fin d, B.a y i j * p i y) x *
        (η x ^ 2 * oI k h (p j) x +
          2 * η x * (fderiv ℝ η x) (EuclideanSpace.single j 1) * oI k h u x)) =
    (∫ x, ∑ i : Fin d, ∑ j : Fin d,
      translate k h (fun y => B.a y i j) x * η x ^ 2 *
        oI k h (p i) x * oI k h (p j) x) +
    (∑ i : Fin d, ∑ j : Fin d, ∫ x,
      2 * translate k h (fun y => B.a y i j) x * η x *
        (fderiv ℝ η x) (EuclideanSpace.single j 1) *
        oI k h (p i) x * oI k h u x) +
    (∑ i : Fin d, ∑ j : Fin d, ∫ x,
      oI k h (fun y => B.a y i j) x * η x ^ 2 * p i x *
        oI k h (p j) x) +
    (∑ i : Fin d, ∑ j : Fin d, ∫ x,
      2 * oI k h (fun y => B.a y i j) x * η x *
        (fderiv ℝ η x) (EuclideanSpace.single j 1) * p i x * oI k h u x) := by
  classical
  let P := fun (i j : Fin d) (x : E) =>
    translate k h (fun y => B.a y i j) x * η x ^ 2 *
      oI k h (p i) x * oI k h (p j) x
  let C1 := fun (i j : Fin d) (x : E) =>
    2 * translate k h (fun y => B.a y i j) x * η x *
      (fderiv ℝ η x) (EuclideanSpace.single j 1) *
      oI k h (p i) x * oI k h u x
  let C2 := fun (i j : Fin d) (x : E) =>
    oI k h (fun y => B.a y i j) x * η x ^ 2 * p i x * oI k h (p j) x
  let C3 := fun (i j : Fin d) (x : E) =>
    2 * oI k h (fun y => B.a y i j) x * η x *
      (fderiv ℝ η x) (EuclideanSpace.single j 1) * p i x * oI k h u x
  have b9m : Qh (fun x => η x ^ 2) := by
    simp only [pow_two]
    exact hηc.mul_right
  have hDη (j : Fin d) : Qr
      (fun x => (fderiv ℝ η x) (EuclideanSpace.single j 1)) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hτ (i j : Fin d) : Qr (translate k h (fun y => B.a y i j)) :=
    sbm k h (B.cYn i j)
  have hδ (i j : Fin d) : Qr (oI k h (fun y => B.a y i j)) :=
    faI k h (B.cYn i j)
  have hdp (i : Fin d) := b35 k h (hp i)
  have hdu := b35 k h hu
  have hP (i j : Fin d) : Integrable (P i j) volume :=
    kB1 ((hτ i j).mul (hη.continuous.pow 2))
      b9m.mul_left (hdp i) (hdp j)
  have hC1 (i j : Fin d) : Integrable (C1 i j) volume :=
    kB1
      (((continuous_const.mul (hτ i j)).mul hη.continuous).mul (hDη j))
      (hηc.mul_left.mul_right) (hdp i) hdu
  have hC2 (i j : Fin d) : Integrable (C2 i j) volume :=
    kB1 ((hδ i j).mul (hη.continuous.pow 2))
      b9m.mul_left (hp i) (hdp j)
  have hC3 (i j : Fin d) : Integrable (C3 i j) volume :=
    kB1
      (((continuous_const.mul (hδ i j)).mul hη.continuous).mul (hDη j))
      (hηc.mul_left.mul_right) (hp i) hdu
  have hrow (j : Fin d) :
      (fun x => oI k h (fun y => ∑ i : Fin d, B.a y i j * p i y) x *
        (η x ^ 2 * oI k h (p j) x +
          2 * η x * (fderiv ℝ η x) (EuclideanSpace.single j 1) * oI k h u x)) =
      fun x => ∑ i : Fin d, (P i j x + C1 i j x + C2 i j x + C3 i j x) := by
    funext x
    rw [aea5 B.a p k j hh x, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [P, C1, C2, C3]
    ring
  simp_rw [hrow]
  have ioB : (∫ x, ∑ i : Fin d, ∑ j : Fin d, P i j x) =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x, P i j x := by
    rw [integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hP i j))]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum _ (fun j _ => hP i j)
  change (∑ j : Fin d, ∫ x, ∑ i : Fin d, (P i j x + C1 i j x + C2 i j x + C3 i j x)) =
    (∫ x, ∑ i : Fin d, ∑ j : Fin d, P i j x) +
    (∑ i : Fin d, ∑ j : Fin d, ∫ x, C1 i j x) +
    (∑ i : Fin d, ∑ j : Fin d, ∫ x, C2 i j x) +
    (∑ i : Fin d, ∑ j : Fin d, ∫ x, C3 i j x)
  rw [ioB]
  have hsplit (j : Fin d) :
      (∫ x, ∑ i : Fin d, (P i j x + C1 i j x + C2 i j x + C3 i j x)) =
      ∑ i : Fin d, ((∫ x, P i j x) + (∫ x, C1 i j x) +
        (∫ x, C2 i j x) + (∫ x, C3 i j x)) := by
    have hint (i : Fin d) :
        Integrable (fun x => P i j x + C1 i j x + C2 i j x + C3 i j x) volume := by
      simpa only [Pi.add_def] using
        (((hP i j).add (hC1 i j)).add (hC2 i j)).add (hC3 i j)
    rw [integral_finsetSum _ (fun i _ => hint i)]
    apply Finset.sum_congr rfl
    intro i _
    have h01 : Integrable (fun x => P i j x + C1 i j x) volume :=
      (hP i j).add (hC1 i j)
    have h012 : Integrable (fun x => P i j x + C1 i j x + C2 i j x) volume :=
      h01.add (hC2 i j)
    rw [integral_add h012 (hC3 i j), integral_add h01 (hC2 i j),
      integral_add (hP i j) (hC1 i j)]
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib]
private theorem nBO {L P C1 C2 C3 R Q : ℝ}
    (bVM : L ≤ P) (hid : -(P + C1 + C2 + C3) = R) :
    L ≤ |C1| + |C2| + |C3| + |R| + |Q| := by
  linarith [neg_le_abs C1, neg_le_abs C2, neg_le_abs C3, neg_le_abs R, abs_nonneg Q]
theorem ad54
    {Ω V : Set E} (B : apg d Ω) (hV : IsOpen V)
    {u f : E → ℝ} {p : Fin d → E → ℝ}
    (hu : MemLp u 2 volume) (hf : MemLp f 2 volume)
    (hp : ∀ i, MemLp (p i) 2 volume)
    (hw : ∀ i, Weak.aaK i (p i) u univ)
    (hF : ∀ j, MemLp (fun x => ∑ i : Fin d, B.a x i j * p i x) 2 volume)
    (heq : ∀ φ : E → ℝ, Ql ℝ (⊤ : ℕ∞) φ → Qh φ →
      tsupport φ ⊆ V →
      (∫ x in V, ∑ j : Fin d,
        (∑ i : Fin d, B.a x i j * p i x) *
          fderiv ℝ φ x (EuclideanSpace.single j 1)) = ∫ x in V, f x * φ x)
    {η : E → ℝ} (hη : Ql ℝ (⊤ : ℕ∞) η) (hηc : Qh η)
    (a1o : range η ⊆ Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (hDη : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' Ω'' : Set E} (hΩ' : IsOpen Ω') (e7u : closure Ω' ⊆ Ω)
    (eGf : Qg (closure Ω')) (giK : Ω' ⊆ V)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hthick : ∀ {h : ℝ}, |h| ≤ R₀ → Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (bbM : ∀ x ∈ Ω'', η x = 1) (fA0 : MeasurableSet Ω'') (k : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      (B.lam / 2) * (∫ x in Ω'', ∑ i : Fin d, (oI k h (p i) x) ^ 2) ≤
        C * ((∫ x in Ω', ∑ i : Fin d, (p i x) ^ 2) +
          (∫ x in Ω', (u x) ^ 2) + (∫ x in Ω', (f x) ^ 2)) := by
  classical
  refine saB B hu (fun {_} _ => hf.restrict _) hp
    hη hηc a1o hN hDη hΩ' e7u eGf hthick bbM fA0 k ?_ ?_ ?_
  · intro h hh aS8
    have jay : Metric.cthickening R₀ (closure (tsupport η)) ⊆ Ω' := by
      simpa only [(isClosed_tsupport η).closure_eq, abs_of_pos hR₀] using
        hthick (h := R₀) (by rw [abs_of_pos hR₀])
    have hFK := kB2 hu (hp k) k
      (hw k) hΩ'.measurableSet (isClosed_tsupport η).measurableSet
      (by simpa only [(isClosed_tsupport η).closure_eq] using hηc.isCompact)
      hR₀ jay hh aS8
    refine hFK.trans (integral_mono ?_ ?_ ?_)
    · exact ((hp k).integrable_sq).restrict
    · exact integrable_finsetSum _ (fun i _ => (hp i).integrable_sq.restrict)
    · intro x
      exact Finset.single_le_sum (fun i _ => sq_nonneg (p i x)) (Finset.mem_univ k)
  · intro h hh _
    exact nBP hu (hp k) k (hw k)
      hη hηc a1o hDη hh
  · intro h hh aS8
    have bVM := nBQ B hp hη hηc
      e7u hthick k aS8
    have nBR : tsupport (bsE k h η u) ⊆ Ω' :=
      (beM.giC η u k h).trans
        (hthick aS8)
    have hzero (x : E) (hx : x ∉ Ω') : f x * bsE k h η u x = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (fun hmem => hx (nBR hmem)), mul_zero]
    have hR : (∫ x in V, f x * bsE k h η u x) =
        ∫ x in Ω, f x * beM.bpM k h η u x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => hzero x (fun hmem => hx (giK hmem)))]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => hzero x (fun hmem => hx (e7u (subset_closure hmem))))).symm
    have hid := Poincare.Analysis.Elliptic.sbl hV
      hF (hf.restrict V) hu hp hw heq hη hηc k hh ((hthick aS8).trans giK)
    simp only [Poincare.Analysis.Elliptic.d1O] at hid
    rw [nBN B hu hp hη hηc k hh, hR] at hid
    exact nBO bVM hid
end Poincare.Analysis.Sobolev.kBJ
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal ContDiff
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
theorem aeoe {V : Set E}
    (hVc : Qg (closure V)) (r : ℕ) {u : E → ℝ} (hu : Ql ℝ ∞ u) :
    avl 2 V r u ≠ ⊤ := by
  apply ENNReal.sum_ne_top.mpr
  intro j hj
  have hm : MemLp (fun x => ‖iteratedFDeriv ℝ j u x‖) 2 (volume.restrict V) :=
    (d1Y
      (hu.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm hVc).mono_measure
        (Measure.restrict_mono subset_closure le_rfl)
  exact hm.eLpNorm_ne_top
theorem aeno
    {K V : Set E} (hK : Qg K) (hV : IsOpen V)
    (hVc : Qg (closure V)) (hKV : K ⊆ V) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ}, Ql ℝ ∞ u → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m u x‖ ≤ C * (avl 2 V (m + 1 + d) u).toReal := by
  classical
  have ahJ : ∀ x : K, ∃ R : ℝ, 0 < R ∧ ball (x : E) R ⊆ V := by
    intro x
    exact Metric.isOpen_iff.mp hV x (hKV x.property)
  choose R hR hRV using ahJ
  choose A hA hbound using fun x : K =>
    aeof (d := d) (x₀ := (x : E)) (hR x) m
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => ball (x : E) (R x / 2))
    (fun _ => isOpen_ball) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hR ⟨x, hx⟩))⟩)
  have bz1 : 0 ≤ ∑ x ∈ s, A x := Finset.sum_nonneg (fun x _ => hA x)
  refine ⟨1 + ∑ x ∈ s, A x, add_pos_of_pos_of_nonneg zero_lt_one bz1, ?_⟩
  intro u hu x hx
  obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hs hx)
  have aDT : (avl 2 (ball (y : E) (R y)) (m + 1 + d) u).toReal ≤
      (avl 2 V (m + 1 + d) u).toReal :=
    ENNReal.toReal_mono (aeoe hVc _ hu)
      (jbi (hRV y) 2 _ u)
  apply (hbound y hu x hxy).trans
  apply mul_le_mul
  · exact (Finset.single_le_sum (fun z hz => hA z) hys).trans (le_add_of_nonneg_left zero_le_one)
  · exact aDT
  · exact ENNReal.toReal_nonneg
  · exact add_nonneg zero_le_one bz1
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
open Poincare.Analysis.Elliptic.Iteration
open Poincare.Analysis.Sobolev.aOi
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
def giY (a : E → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → E → ℝ) (j : Fin d) : E → ℝ := fun x =>
  b j x - ∑ i, aeK i (fun y => a y i j) x
theorem kCL
    {a : E → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → E → ℝ}
    (ha : ∀ i j, Ql ℝ ∞ (fun x => a x i j))
    (hb : ∀ i, Ql ℝ ∞ (b i)) (j : Fin d) :
    Ql ℝ ∞ (giY a b j) :=
  (hb j).sub (ContDiff.sum (fun i _ => aF7 (ha i j) i))
theorem aenO
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, Ql ℝ ∞ (fun x => a x i j))
    {u : E → ℝ} (hu : Ql ℝ ∞ u) :
    Ql ℝ ∞ (e7F a u) :=
  (ContDiff.sum (fun i _ => aF7
    (ContDiff.sum (fun j _ => (ha i j).mul (aF7 hu j))) i)).neg
theorem sdN (p : ℝ≥0∞) (V : Set E) (r : ℕ) (u : E → ℝ) :
    avl p V r (fun x => -u x) = avl p V r u := by
  change avl p V r (-u) = _
  simp only [avl, iteratedFDeriv_neg_apply, norm_neg]
theorem aenP [NeZero d]
    {V : Set E} (hV : IsOpen V) (hVc : Qg (closure V))
    (a : E → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → E → ℝ)
    (ha : ∀ i j, Ql ℝ ∞ (fun x => a x i j))
    (hb : ∀ i, Ql ℝ ∞ (b i)) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → ℝ}, Ql ℝ ∞ u →
      avl 2 V r (e7F a u) ≤ ENNReal.ofReal C *
        (avl 2 V r (a3V a b u) +
          avl 2 V (r + 1) u) := by
  choose A hA hbound using fun i => nEE
    hV hVc r (kCL ha hb i)
  let S : ℝ := ∑ i, A i
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => hA i)
  refine ⟨1 + S, by positivity, ?_⟩
  intro u hu
  have hL := kCK ha hb hu
  have hsum : Ql ℝ ∞ (fun x => ∑ i, giY a b i x * aeK i u x) :=
    ContDiff.sum (fun i _ => (kCL ha hb i).mul (aF7 hu i))
  have hid : e7F a u = fun x => -a3V a b u x +
      ∑ i, giY a b i x * aeK i u x := by
    funext x
    exact sdM b ha hu x
  have nzI : avl 2 V r
      (fun x => ∑ i, giY a b i x * aeK i u x) ≤
      ENNReal.ofReal S * avl 2 V (r + 1) u := by
    apply (nEG hV (by norm_num) r Finset.univ
      (fun i _ => (kCL ha hb i).mul (aF7 hu i))).trans
    rw [show ENNReal.ofReal S = ∑ i, ENNReal.ofReal (A i) from
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hA i), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    apply (hbound i (by norm_num : (1 : ℝ≥0∞) ≤ 2) (aF7 hu i)).trans
    gcongr
    exact g3Y r i hu
  rw [hid]
  apply (kCJ hV (by norm_num) r hL.neg hsum).trans
  rw [sdN]
  apply (add_le_add le_rfl nzI).trans
  rw [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) hS, ENNReal.ofReal_one, mul_add]
  apply add_le_add
  · exact le_mul_of_one_le_left' (by exact le_self_add)
  · gcongr
    exact le_add_self
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.aOi
open Poincare.Analysis.Elliptic.Iteration
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem aenS
    [NeZero d] {Ω V W : Set E} (B : apg d Ω)
    (hV : IsOpen V) (hVc : Qg (closure V)) (hVΩ : V ⊆ Ω) (hW : IsOpen W)
    (hWc : Qg (closure W)) (hWV : closure W ⊆ V)
    (c : Fin d → E → ℝ) (hc : ∀ i, Ql ℝ ∞ (c i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : E → ℝ}, Ql ℝ ∞ u →
      MemLp f 2 (volume.restrict V) →
      (∀ φ : E → ℝ, Ql ℝ ∞ φ → Qh φ → tsupport φ ⊆ V →
        (∫ x in V, B.aT5 u φ x) =
          ∫ x in V, (f x + ∑ i, c i x * aeK i u x) * φ x) →
      avl 2 W 1 u ≤ ENNReal.ofReal C *
        (avl 2 V 0 u + avl 2 V 0 f) := by
  obtain ⟨G, hG, a1t⟩ := aenB
    B hV hVΩ hW hWc hWV c hc
  refine ⟨1 + (d : ℝ) * Real.sqrt G, by positivity, ?_⟩
  intro u f hu hf heq
  have hum : MemLp u 2 (volume.restrict V) :=
    (d1Y hu.continuous hVc).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have hpW (i : Fin d) : MemLp (aeK i u) 2 (volume.restrict W) :=
    (d1Y (aF7 hu i).continuous hWc).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  let A : ℝ≥0∞ := avl 2 V 0 u + avl 2 V 0 f
  have c8K : avl 2 W 0 u ≤ A := by
    dsimp only [A]
    rw [elV, elV, elV]
    exact (eLpNorm_mono_measure u
      (Measure.restrict_mono (subset_closure.trans hWV) le_rfl)).trans le_self_add
  have hpartial (i : Fin d) : avl 2 W 0 (aeK i u) ≤
      ENNReal.ofReal (Real.sqrt G) * A := by
    dsimp only [A]
    rw [elV, elV, elV]
    apply kCN hum hf (hpW i) hG
    have h := a1t hu hum hf heq
    have hterm : (∫ x in W, (aeK i u x) ^ 2) ≤
        ∫ x in W, ∑ j : Fin d, (aeK j u x) ^ 2 := by
      apply integral_mono (hpW i).integrable_sq
        (integrable_finsetSum _ (fun j _ => (hpW j).integrable_sq))
      intro x
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin d => (aeK j u x) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    linarith
  calc
    avl 2 W 1 u ≤ avl 2 W 0 u +
        ∑ i : Fin d, avl 2 W 0 (aeK i u) :=
      kCM (by norm_num : (1 : ℝ≥0∞) ≤ 2) 0 hu
    _ ≤ A + ∑ _i : Fin d, (ENNReal.ofReal (Real.sqrt G) * A) :=
      add_le_add c8K (Finset.sum_le_sum (fun i _ => hpartial i))
    _ = ENNReal.ofReal (1 + (d : ℝ) * Real.sqrt G) * A := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
      ring
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal ContDiff
namespace Poincare.ODE.aOT
section aeAQ
variable {F G : Type*} [Qo F] [Qt ℝ F]
  [Qo G] [Qt ℝ G] [Jd G]
noncomputable local instance afJe :
    Qo (G →L[ℝ] G) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afJf :
    Qt ℝ (G →L[ℝ] G) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance afJg :
    Qo (F →L[ℝ] G →L[ℝ] G) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afJh :
    Qt ℝ (F →L[ℝ] G →L[ℝ] G) :=
  ContinuousLinearMap.toNormedSpace
noncomputable def cNF
    (A : F → ℝ → (G →L[ℝ] G)) (a b' h₀ : ℝ) (Z₀ : F → G)
    (x : F) (v : F) (t : ℝ) : G :=
  (fderiv ℝ (fun y => A y t) x) v (ayJ A a b' h₀ Z₀ x t)
noncomputable def beO
    (A : F → ℝ → (G →L[ℝ] G)) (a b' h₀ : ℝ) (Z₀ : F → G)
    (x : F) (v : F) : ℝ → G :=
  el4 A (fun y t => cNF A a b' h₀ Z₀ y v t)
    a b' h₀ (fun y => (fderiv ℝ Z₀ y) v) x
omit [Jd G] in
theorem gjj
    (A : F → ℝ → (G →L[ℝ] G)) (a b' h₀ : ℝ) (Z₀ : F → G) (x : F) (v : F) :
    beO A a b' h₀ Z₀ x v h₀ = (fderiv ℝ Z₀ x) v := by
  unfold beO
  exact aeAR _ _ _ _ _ _ _
theorem aeAS
    {A : F → ℝ → (G →L[ℝ] G)} {a b' h₀ : ℝ} {Z₀ : F → G}
    (aJq : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (arH : Qb (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (blZ : Qb
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (bdg : Qb Z₀ U) (v : F) :
    Qb (Function.uncurry (fun x t => cNF A a b' h₀ Z₀ x v t))
      (U ×ˢ Set.Ioo a b') := by
  have g4a : Qb (Function.uncurry (ayJ A a b' h₀ Z₀))
      (U ×ˢ Set.Ioo a b') :=
    jbM aJq hU arH bdg
  have happ : Qb
      (Function.uncurry fun x t => (fderiv ℝ (fun y => A y t) x) v)
      (U ×ˢ Set.Ioo a b') := by
    exact ContinuousOn.clm_apply blZ continuousOn_const
  have hgoal : Qb
      (fun p : F × ℝ =>
        ((fderiv ℝ (fun y => A y p.2) p.1) v)
          (ayJ A a b' h₀ Z₀ p.1 p.2))
      (U ×ˢ Set.Ioo a b') :=
    ContinuousOn.clm_apply happ g4a
  refine hgoal.congr ?_
  intro p _
  unfold cNF
  rfl
theorem gjk
    {A : F → ℝ → (G →L[ℝ] G)} {a b' h₀ : ℝ} {Z₀ : F → G}
    (aJq : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (arH : Qb (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (blZ : Qb
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (bdg : Qb Z₀ U)
    {x : F} (hx : x ∈ U) (v : F) {t : ℝ} (ht : t ∈ Set.Ioo a b') :
    Qj (beO A a b' h₀ Z₀ x v ·)
      ((fderiv ℝ (fun y => A y t) x) v (ayJ A a b' h₀ Z₀ x t)
        + A x t (beO A a b' h₀ Z₀ x v t)) t := by
  have fBm : Qb
      (Function.uncurry (fun x t => cNF A a b' h₀ Z₀ x v t))
      (U ×ˢ Set.Ioo a b') :=
    aeAS aJq hU arH blZ bdg v
  have hderiv : Qj
      (el4 A
        (fun y t => cNF A a b' h₀ Z₀ y v t) a b' h₀
        (fun y => (fderiv ℝ Z₀ y) v) x ·)
      (A x t (el4 A
          (fun y t => cNF A a b' h₀ Z₀ y v t) a b' h₀
          (fun y => (fderiv ℝ Z₀ y) v) x t)
        + cNF A a b' h₀ Z₀ x v t) t :=
    aeAT aJq arH fBm hx ht
  have hderiv' : Qj
      (el4 A
        (fun y t => cNF A a b' h₀ Z₀ y v t) a b' h₀
        (fun y => (fderiv ℝ Z₀ y) v) x ·)
      (cNF A a b' h₀ Z₀ x v t
        + A x t (el4 A
          (fun y t => cNF A a b' h₀ Z₀ y v t) a b' h₀
          (fun y => (fderiv ℝ Z₀ y) v) x t)) t := by
    have := hderiv
    rwa [add_comm] at this
  exact hderiv'
theorem sgB
    {G : Type*} [Qo G] [Qt ℝ G]
    {A : ℝ → (G →L[ℝ] G)} {b : ℝ → G} {a b' h₀ : ℝ}
    (ht₀ : h₀ ∈ Set.Ioo a b')
    (arH : Qb A (Set.Ioo a b'))
    {Z₁ Z₂ : ℝ → G}
    (hZ₁ : ∀ t ∈ Set.Ioo a b', Qj Z₁ (A t (Z₁ t) + b t) t)
    (hZ₂ : ∀ t ∈ Set.Ioo a b', Qj Z₂ (A t (Z₂ t) + b t) t)
    (heq : Z₁ h₀ = Z₂ h₀) :
    Set.EqOn Z₁ Z₂ (Set.Ioo a b') := by
  set D : ℝ → G := fun t => Z₁ t - Z₂ t with afJi
  have aeAU : ∀ t ∈ Set.Ioo a b', Qj D (A t (D t)) t := by
    intro t ht
    have h₁ : Qj Z₁ (A t (Z₁ t) + b t) t := hZ₁ t ht
    have h₂ : Qj Z₂ (A t (Z₂ t) + b t) t := hZ₂ t ht
    have hsub : Qj D ((A t (Z₁ t) + b t) - (A t (Z₂ t) + b t)) t := h₁.sub h₂
    have h_eq : (A t (Z₁ t) + b t) - (A t (Z₂ t) + b t) = A t (D t) := by
      have hD_t : D t = Z₁ t - Z₂ t := rfl
      rw [hD_t, ContinuousLinearMap.map_sub]
      abel
    rw [h_eq] at hsub
    exact hsub
  have aeAW : ∀ t ∈ Set.Ioo a b', Qj (fun _ : ℝ => (0 : G)) (A t ((fun _ => 0) t))
    t := by
    intro t _
    have h0 : Qj (fun _ : ℝ => (0 : G)) 0 t := hasDerivAt_const _ _
    have h_eq : (A t ((fun _ : ℝ => (0 : G)) t)) = 0 := by
      change A t 0 = 0
      rw [ContinuousLinearMap.map_zero]
    rw [h_eq]
    exact h0
  have aeAX : D h₀ = (fun _ : ℝ => (0 : G)) h₀ := by
    change Z₁ h₀ - Z₂ h₀ = 0
    rw [heq, sub_self]
  have aeAY : Set.EqOn D (fun _ : ℝ => (0 : G)) (Set.Ioo a b') :=
    fa9 ht₀ arH aeAU aeAW aeAX
  intro t ht
  have h : D t = 0 := aeAY ht
  have h' : Z₁ t - Z₂ t = 0 := h
  exact sub_eq_zero.mp h'
theorem aeAZ
    {A : F → ℝ → (G →L[ℝ] G)} {a b' h₀ : ℝ} {Z₀ : F → G}
    (aJq : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (arH : Qb (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (blZ : Qb
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (bdg : Qb Z₀ U)
    {x : F} (hx : x ∈ U) (v₁ v₂ : F) {t : ℝ} (ht : t ∈ Set.Ioo a b') :
    beO A a b' h₀ Z₀ x (v₁ + v₂) t =
      beO A a b' h₀ Z₀ x v₁ t + beO A a b' h₀ Z₀ x v₂ t := by
  set Z₁ : ℝ → G := fun s => beO A a b' h₀ Z₀ x (v₁ + v₂) s with aeA0
  set Z₂ : ℝ → G := fun s =>
    beO A a b' h₀ Z₀ x v₁ s + beO A a b' h₀ Z₀ x v₂ s with aeA1
  set b : F → ℝ → G := fun y s => cNF A a b' h₀ Z₀ y (v₁ + v₂) s with rYL
  have gjc : ∀ s ∈ Set.Ioo a b', Qj Z₁
      ((fderiv ℝ (fun y => A y s) x) (v₁ + v₂)
          (ayJ A a b' h₀ Z₀ x s)
        + A x s (Z₁ s)) s := by
    intro s hs
    have := gjk aJq hU arH blZ bdg
      hx (v₁ + v₂) hs
    exact this
  have gjd : ∀ s ∈ Set.Ioo a b', Qj Z₂
      ((fderiv ℝ (fun y => A y s) x) (v₁ + v₂)
          (ayJ A a b' h₀ Z₀ x s)
        + A x s (Z₂ s)) s := by
    intro s hs
    have h1 := gjk aJq hU arH blZ bdg
      hx v₁ hs
    have h2 := gjk aJq hU arH blZ bdg
      hx v₂ hs
    have hsum := h1.add h2
    have h_eq :
        (fderiv ℝ (fun y => A y s) x) v₁ (ayJ A a b' h₀ Z₀ x s)
            + A x s (beO A a b' h₀ Z₀ x v₁ s)
          + ((fderiv ℝ (fun y => A y s) x) v₂ (ayJ A a b' h₀ Z₀ x s)
            + A x s (beO A a b' h₀ Z₀ x v₂ s))
        = (fderiv ℝ (fun y => A y s) x) (v₁ + v₂)
            (ayJ A a b' h₀ Z₀ x s)
          + A x s (Z₂ s) := by
      have aeA2 :
          (fderiv ℝ (fun y => A y s) x) (v₁ + v₂)
            = (fderiv ℝ (fun y => A y s) x) v₁ + (fderiv ℝ (fun y => A y s) x) v₂ :=
        ContinuousLinearMap.map_add _ _ _
      rw [aeA2]
      change
        (fderiv ℝ (fun y => A y s) x) v₁ (ayJ A a b' h₀ Z₀ x s)
            + A x s (beO A a b' h₀ Z₀ x v₁ s)
          + ((fderiv ℝ (fun y => A y s) x) v₂ (ayJ A a b' h₀ Z₀ x s)
            + A x s (beO A a b' h₀ Z₀ x v₂ s))
        = ((fderiv ℝ (fun y => A y s) x) v₁ + (fderiv ℝ (fun y => A y s) x) v₂)
              (ayJ A a b' h₀ Z₀ x s)
          + A x s (beO A a b' h₀ Z₀ x v₁ s
              + beO A a b' h₀ Z₀ x v₂ s)
      rw [add_apply, ContinuousLinearMap.map_add]
      abel
    rw [← h_eq]
    exact hsum
  set Ax : ℝ → (G →L[ℝ] G) := fun s => A x s with aeA3
  have nGv : Qb Ax (Set.Ioo a b') := by
    intro s hs
    have h : Qy (fun p : F × ℝ => A p.1 p.2) (x, s) := by
      have : (x, s) ∈ U ×ˢ Set.Ioo a b' := ⟨hx, hs⟩
      have hopen : IsOpen (U ×ˢ Set.Ioo a b') := hU.prod isOpen_Ioo
      exact (arH.continuousAt (hopen.mem_nhds this))
    have nGw : Qy Ax s := by
      have aak : Qy (fun s' : ℝ => ((x, s') : F × ℝ)) s :=
        Continuous.continuousAt (by continuity)
      exact h.comp aak
    exact nGw.continuousWithinAt
  set bs : ℝ → G := fun s =>
    (fderiv ℝ (fun y => A y s) x) (v₁ + v₂) (ayJ A a b' h₀ Z₀ x s)
    with aeA4
  have aeA5 : ∀ s ∈ Set.Ioo a b', Qj Z₁ (Ax s (Z₁ s) + bs s) s := by
    intro s hs
    have h := gjc s hs
    have h_eq :
        (fderiv ℝ (fun y => A y s) x) (v₁ + v₂)
            (ayJ A a b' h₀ Z₀ x s)
          + A x s (Z₁ s)
        = Ax s (Z₁ s) + bs s := by
      change
        (fderiv ℝ (fun y => A y s) x) (v₁ + v₂)
            (ayJ A a b' h₀ Z₀ x s)
          + A x s (Z₁ s)
        = A x s (Z₁ s)
          + (fderiv ℝ (fun y => A y s) x) (v₁ + v₂)
              (ayJ A a b' h₀ Z₀ x s)
      abel
    rw [h_eq] at h
    exact h
  have aeA6 : ∀ s ∈ Set.Ioo a b', Qj Z₂ (Ax s (Z₂ s) + bs s) s := by
    intro s hs
    have h := gjd s hs
    have h_eq :
        (fderiv ℝ (fun y => A y s) x) (v₁ + v₂)
            (ayJ A a b' h₀ Z₀ x s)
          + A x s (Z₂ s)
        = Ax s (Z₂ s) + bs s := by
      change
        (fderiv ℝ (fun y => A y s) x) (v₁ + v₂)
            (ayJ A a b' h₀ Z₀ x s)
          + A x s (Z₂ s)
        = A x s (Z₂ s)
          + (fderiv ℝ (fun y => A y s) x) (v₁ + v₂)
              (ayJ A a b' h₀ Z₀ x s)
      abel
    rw [h_eq] at h
    exact h
  have nGx : Z₁ h₀ = (fderiv ℝ Z₀ x) (v₁ + v₂) :=
    gjj A a b' h₀ Z₀ x (v₁ + v₂)
  have nGy : Z₂ h₀ = (fderiv ℝ Z₀ x) v₁ + (fderiv ℝ Z₀ x) v₂ := by
    change beO A a b' h₀ Z₀ x v₁ h₀ + beO A a b' h₀ Z₀ x v₂ h₀
      = (fderiv ℝ Z₀ x) v₁ + (fderiv ℝ Z₀ x) v₂
    rw [gjj, gjj]
  have iCa : Z₁ h₀ = Z₂ h₀ := by
    rw [nGx, nGy, ContinuousLinearMap.map_add]
  have heq := sgB aJq nGv aeA5 aeA6 iCa
  exact heq ht
theorem aeA7
    {A : F → ℝ → (G →L[ℝ] G)} {a b' h₀ : ℝ} {Z₀ : F → G}
    (aJq : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (arH : Qb (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (blZ : Qb
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (bdg : Qb Z₀ U)
    {x : F} (hx : x ∈ U) (c : ℝ) (v : F) {t : ℝ} (ht : t ∈ Set.Ioo a b') :
    beO A a b' h₀ Z₀ x (c • v) t = c • beO A a b' h₀ Z₀ x v t := by
  set Z₁ : ℝ → G := fun s => beO A a b' h₀ Z₀ x (c • v) s with aeA0
  set Z₂ : ℝ → G := fun s => c • beO A a b' h₀ Z₀ x v s with aeA1
  set Ax : ℝ → (G →L[ℝ] G) := fun s => A x s with aeA3
  have nGv : Qb Ax (Set.Ioo a b') := by
    intro s hs
    have h : Qy (fun p : F × ℝ => A p.1 p.2) (x, s) := by
      have : (x, s) ∈ U ×ˢ Set.Ioo a b' := ⟨hx, hs⟩
      have hopen : IsOpen (U ×ˢ Set.Ioo a b') := hU.prod isOpen_Ioo
      exact (arH.continuousAt (hopen.mem_nhds this))
    have nGw : Qy Ax s := by
      have aak : Qy (fun s' : ℝ => ((x, s') : F × ℝ)) s :=
        Continuous.continuousAt (by continuity)
      exact h.comp aak
    exact nGw.continuousWithinAt
  set bs : ℝ → G := fun s =>
    (fderiv ℝ (fun y => A y s) x) (c • v) (ayJ A a b' h₀ Z₀ x s)
    with aeA4
  have gjc : ∀ s ∈ Set.Ioo a b', Qj Z₁ (Ax s (Z₁ s) + bs s) s := by
    intro s hs
    have h := gjk aJq hU arH blZ bdg
      hx (c • v) hs
    have h_eq :
        (fderiv ℝ (fun y => A y s) x) (c • v)
            (ayJ A a b' h₀ Z₀ x s)
          + A x s (Z₁ s)
        = Ax s (Z₁ s) + bs s := by
      change
        (fderiv ℝ (fun y => A y s) x) (c • v)
            (ayJ A a b' h₀ Z₀ x s)
          + A x s (Z₁ s)
        = A x s (Z₁ s)
          + (fderiv ℝ (fun y => A y s) x) (c • v)
              (ayJ A a b' h₀ Z₀ x s)
      abel
    rw [h_eq] at h
    exact h
  have gjd : ∀ s ∈ Set.Ioo a b', Qj Z₂ (Ax s (Z₂ s) + bs s) s := by
    intro s hs
    have h := gjk aJq hU arH blZ bdg
      hx v hs
    have hsmul : Qj (fun s' => c • beO A a b' h₀ Z₀ x v s')
        (c • ((fderiv ℝ (fun y => A y s) x) v (ayJ A a b' h₀ Z₀ x s)
          + A x s (beO A a b' h₀ Z₀ x v s))) s := h.const_smul c
    have h_eq :
        c • ((fderiv ℝ (fun y => A y s) x) v (ayJ A a b' h₀ Z₀ x s)
              + A x s (beO A a b' h₀ Z₀ x v s))
        = Ax s (Z₂ s) + bs s := by
      have hL :
          (fderiv ℝ (fun y => A y s) x) (c • v)
            = c • (fderiv ℝ (fun y => A y s) x) v :=
        ContinuousLinearMap.map_smul _ _ _
      change
        c • ((fderiv ℝ (fun y => A y s) x) v (ayJ A a b' h₀ Z₀ x s)
              + A x s (beO A a b' h₀ Z₀ x v s))
        = A x s (c • beO A a b' h₀ Z₀ x v s)
          + (fderiv ℝ (fun y => A y s) x) (c • v)
              (ayJ A a b' h₀ Z₀ x s)
      rw [hL, smul_apply, ContinuousLinearMap.map_smul, smul_add]
      abel
    rw [← h_eq]
    exact hsmul
  have nGx : Z₁ h₀ = (fderiv ℝ Z₀ x) (c • v) :=
    gjj A a b' h₀ Z₀ x (c • v)
  have nGy : Z₂ h₀ = c • (fderiv ℝ Z₀ x) v := by
    change c • beO A a b' h₀ Z₀ x v h₀ = c • (fderiv ℝ Z₀ x) v
    rw [gjj]
  have iCa : Z₁ h₀ = Z₂ h₀ := by
    rw [nGx, nGy, ContinuousLinearMap.map_smul]
  have heq := sgB aJq nGv gjc gjd iCa
  exact heq ht
private theorem aeA8
    {A : F → ℝ → (G →L[ℝ] G)} {a b' h₀ : ℝ} {Z₀ : F → G}
    (aJq : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (arH : Qb (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (blZ : Qb
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (bdg : Qb Z₀ U)
    {x : F} (hx : x ∈ U)
    {α β : ℝ} (_hαβ : α ≤ β) (fcg : a < α) (g39 : β < b')
    (dww : h₀ ∈ Set.Icc α β)
    (M P Q R : ℝ) (aRD : 0 ≤ M) (el5 : 0 ≤ P) (gjl : 0 ≤ Q) (aeA9 : 0 ≤ R)
    (aEJ : ∀ s ∈ Set.Icc α β, ‖A x s‖ ≤ M)
    (nGz : ∀ s ∈ Set.Icc α β, ‖fderiv ℝ (fun y => A y s) x‖ ≤ P)
    (nGA : ∀ s ∈ Set.Icc α β, ‖ayJ A a b' h₀ Z₀ x s‖ ≤ Q)
    (aeBa : ‖fderiv ℝ Z₀ x‖ ≤ R)
    (v : F) (t : ℝ) (ht : t ∈ Set.Icc α β) :
    ‖beO A a b' h₀ Z₀ x v t‖
      ≤ gronwallBound R M (P * Q) (β - α) * ‖v‖ := by
  set W : ℝ → G := beO A a b' h₀ Z₀ x v with aeyF
  have aeBb : Set.Icc α β ⊆ Set.Ioo a b' := fun s hs =>
    ⟨lt_of_lt_of_le fcg hs.1, lt_of_le_of_lt hs.2 g39⟩
  have gjb : ∀ s ∈ Set.Icc α β,
      Qj W
        ((fderiv ℝ (fun y => A y s) x) v (ayJ A a b' h₀ Z₀ x s)
          + A x s (W s)) s := fun s hs =>
    gjk aJq hU arH blZ bdg
      hx v (aeBb hs)
  have kDl : Qb W (Set.Icc α β) := fun s hs =>
    ((gjb s hs).continuousAt).continuousWithinAt
  have nF7 : W h₀ = (fderiv ℝ Z₀ x) v := gjj A a b' h₀ Z₀ x v
  set bv : ℝ → G := fun s =>
    (fderiv ℝ (fun y => A y s) x) v (ayJ A a b' h₀ Z₀ x s) with afJj
  have aeBc : ∀ s ∈ Set.Icc α β, ‖bv s‖ ≤ P * Q * ‖v‖ := by
    intro s hs
    have h1 : ‖(fderiv ℝ (fun y => A y s) x) v‖
        ≤ ‖fderiv ℝ (fun y => A y s) x‖ * ‖v‖ :=
      (fderiv ℝ (fun y => A y s) x).le_opNorm v
    have h2 : ‖(fderiv ℝ (fun y => A y s) x) v (ayJ A a b' h₀ Z₀ x s)‖
        ≤ ‖(fderiv ℝ (fun y => A y s) x) v‖ * ‖ayJ A a b' h₀ Z₀ x s‖ :=
      ((fderiv ℝ (fun y => A y s) x) v).le_opNorm _
    have h3 : ‖(fderiv ℝ (fun y => A y s) x) v‖ * ‖ayJ A a b' h₀ Z₀ x s‖
        ≤ (‖fderiv ℝ (fun y => A y s) x‖ * ‖v‖)
            * ‖ayJ A a b' h₀ Z₀ x s‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h4 : (‖fderiv ℝ (fun y => A y s) x‖ * ‖v‖)
            * ‖ayJ A a b' h₀ Z₀ x s‖
        ≤ (P * ‖v‖) * Q :=
      mul_le_mul (mul_le_mul_of_nonneg_right (nGz s hs) (norm_nonneg _))
        (nGA s hs) (norm_nonneg _) (by positivity)
    calc ‖bv s‖ ≤ ‖(fderiv ℝ (fun y => A y s) x) v‖
                  * ‖ayJ A a b' h₀ Z₀ x s‖ := h2
      _ ≤ (‖fderiv ℝ (fun y => A y s) x‖ * ‖v‖)
            * ‖ayJ A a b' h₀ Z₀ x s‖ := h3
      _ ≤ (P * ‖v‖) * Q := h4
      _ = P * Q * ‖v‖ := by ring
  have jbV : h₀ ≤ β := dww.2
  have jbW : α ≤ h₀ := dww.1
  have dwx : Set.Icc h₀ β ⊆ Set.Icc α β := fun s hs =>
    ⟨le_trans jbW hs.1, hs.2⟩
  have dwy : Set.Icc α h₀ ⊆ Set.Icc α β := fun s hs =>
    ⟨hs.1, le_trans hs.2 jbV⟩
  have kDm : ∀ s ∈ Set.Icc α β,
      ‖(fderiv ℝ (fun y => A y s) x) v (ayJ A a b' h₀ Z₀ x s)
        + A x s (W s)‖ ≤ M * ‖W s‖ + P * Q * ‖v‖ := by
    intro s hs
    have ha : ‖A x s (W s)‖ ≤ M * ‖W s‖ := by
      have h1 : ‖A x s (W s)‖ ≤ ‖A x s‖ * ‖W s‖ := (A x s).le_opNorm (W s)
      have h2 : ‖A x s‖ * ‖W s‖ ≤ M * ‖W s‖ :=
        mul_le_mul_of_nonneg_right (aEJ s hs) (norm_nonneg _)
      linarith
    have hb : ‖bv s‖ ≤ P * Q * ‖v‖ := aeBc s hs
    have dLk := norm_add_le (bv s) (A x s (W s))
    calc ‖bv s + A x s (W s)‖
        ≤ ‖bv s‖ + ‖A x s (W s)‖ := dLk
      _ ≤ P * Q * ‖v‖ + M * ‖W s‖ := by linarith
      _ = M * ‖W s‖ + P * Q * ‖v‖ := by ring
  have sgC : ‖W h₀‖ ≤ R * ‖v‖ := by
    rw [nF7]
    calc ‖(fderiv ℝ Z₀ x) v‖
        ≤ ‖fderiv ℝ Z₀ x‖ * ‖v‖ := (fderiv ℝ Z₀ x).le_opNorm v
      _ ≤ R * ‖v‖ := mul_le_mul_of_nonneg_right aeBa (norm_nonneg _)
  have sgD : 0 ≤ ‖v‖ := norm_nonneg _
  have nGB : 0 ≤ P * Q := mul_nonneg el5 gjl
  have kDu : ∀ y : ℝ,
      gronwallBound (R * ‖v‖) M (P * Q * ‖v‖) y
        = gronwallBound R M (P * Q) y * ‖v‖ := by
    intro y
    by_cases hM_eq : M = 0
    · simp only [gronwallBound_K0, hM_eq]
      ring
    · simp only [gronwallBound_of_K_ne_0 hM_eq]
      field_simp
  have kDq : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ →
      gronwallBound R M (P * Q) y₁ ≤ gronwallBound R M (P * Q) y₂ :=
    fun y₁ y₂ hy => gronwallBound_mono aeA9 nGB aRD hy
  rcases le_total h₀ t with hh₀t | hth₀
  · have ht' : t ∈ Set.Icc h₀ β := ⟨hh₀t, ht.2⟩
    have aeBf : Qb W (Set.Icc h₀ β) := kDl.mono dwx
    have aeBg : ∀ s ∈ Set.Ico h₀ β, Je W
        ((fderiv ℝ (fun y => A y s) x) v (ayJ A a b' h₀ Z₀ x s)
          + A x s (W s)) (Set.Ici s) s := fun s hs =>
      (gjb s (dwx (Set.Ico_subset_Icc_self hs))).hasDerivWithinAt
    have aeBh : ∀ s ∈ Set.Ico h₀ β,
        ‖(fderiv ℝ (fun y => A y s) x) v (ayJ A a b' h₀ Z₀ x s)
          + A x s (W s)‖ ≤ M * ‖W s‖ + P * Q * ‖v‖ := fun s hs =>
      kDm s (dwx (Set.Ico_subset_Icc_self hs))
    have hgw := norm_le_gronwallBound_of_norm_deriv_right_le
      aeBf aeBg sgC aeBh t ht'
    rw [kDu (t - h₀)] at hgw
    have nGC : t - h₀ ≤ β - α := by linarith [ht.2, jbW]
    have h_step : gronwallBound R M (P * Q) (t - h₀) ≤ gronwallBound R M (P * Q) (β - α) :=
      kDq _ _ nGC
    calc ‖W t‖
        ≤ gronwallBound R M (P * Q) (t - h₀) * ‖v‖ := hgw
      _ ≤ gronwallBound R M (P * Q) (β - α) * ‖v‖ :=
          mul_le_mul_of_nonneg_right h_step sgD
  · have ht' : t ∈ Set.Icc α h₀ := ⟨ht.1, hth₀⟩
    set Wb : ℝ → G := fun s => W (2 * h₀ - s) with afJk
    have aeBi : h₀ ≤ 2 * h₀ - t := by linarith
    have dwu : ∀ s ∈ Set.Icc h₀ (2 * h₀ - t), 2 * h₀ - s ∈ Set.Icc α h₀ := by
      intro s hs
      refine ⟨?_, ?_⟩
      · linarith [hs.2, ht'.1]
      · linarith [hs.1]
    have aeBj : Qb Wb (Set.Icc h₀ (2 * h₀ - t)) := by
      apply ContinuousOn.comp (kDl.mono dwy) (s := Set.Icc h₀ (2 * h₀ - t))
        (t := Set.Icc α h₀) (f := fun s => 2 * h₀ - s)
      · exact (continuous_const.sub continuous_id).continuousOn
      · exact dwu
    have aeBk : ∀ s ∈ Set.Icc h₀ (2 * h₀ - t),
        Qj Wb (-((fderiv ℝ (fun y => A y (2 * h₀ - s)) x) v
              (ayJ A a b' h₀ Z₀ x (2 * h₀ - s))
            + A x (2 * h₀ - s) (W (2 * h₀ - s)))) s := by
      intro s hs
      have hd : Qj W
          ((fderiv ℝ (fun y => A y (2 * h₀ - s)) x) v
            (ayJ A a b' h₀ Z₀ x (2 * h₀ - s))
          + A x (2 * h₀ - s) (W (2 * h₀ - s))) (2 * h₀ - s) :=
        gjb (2 * h₀ - s) (dwy (dwu s hs))
      have h_chain : Qj (fun r : ℝ => 2 * h₀ - r) (-1 : ℝ) s := by
        refine (((hasDerivAt_const s (2 * h₀)).sub (hasDerivAt_id s)).congr_of_eventuallyEq
          ?_).congr_deriv ?_
        · exact Filter.Eventually.of_forall fun r => by
            change 2 * h₀ - r = 2 * h₀ - r
            rfl
        · norm_num
      have hd' := hd.scomp s h_chain
      have cXD :
          (-1 : ℝ) • ((fderiv ℝ (fun y => A y (2 * h₀ - s)) x) v
              (ayJ A a b' h₀ Z₀ x (2 * h₀ - s))
            + A x (2 * h₀ - s) (W (2 * h₀ - s)))
          = -((fderiv ℝ (fun y => A y (2 * h₀ - s)) x) v
              (ayJ A a b' h₀ Z₀ x (2 * h₀ - s))
            + A x (2 * h₀ - s) (W (2 * h₀ - s))) :=
        neg_one_smul ℝ _
      rw [cXD] at hd'
      exact hd'
    have aeBl : Wb h₀ = W h₀ := by
      change W (2 * h₀ - h₀) = W h₀
      have : 2 * h₀ - h₀ = h₀ := by ring
      rw [this]
    have aeBm : ∀ s ∈ Set.Icc h₀ (2 * h₀ - t),
        ‖-((fderiv ℝ (fun y => A y (2 * h₀ - s)) x) v
              (ayJ A a b' h₀ Z₀ x (2 * h₀ - s))
            + A x (2 * h₀ - s) (W (2 * h₀ - s)))‖
          ≤ M * ‖Wb s‖ + P * Q * ‖v‖ := by
      intro s hs
      have h_in : 2 * h₀ - s ∈ Set.Icc α β := dwy (dwu s hs)
      have h := kDm (2 * h₀ - s) h_in
      have aeBn : Wb s = W (2 * h₀ - s) := rfl
      rw [norm_neg, aeBn]
      exact h
    have aeBo : ‖Wb h₀‖ ≤ R * ‖v‖ := by
      rw [aeBl]; exact sgC
    have aeBp : ∀ s ∈ Set.Ico h₀ (2 * h₀ - t),
        Je Wb (-((fderiv ℝ (fun y => A y (2 * h₀ - s)) x) v
            (ayJ A a b' h₀ Z₀ x (2 * h₀ - s))
          + A x (2 * h₀ - s) (W (2 * h₀ - s)))) (Set.Ici s) s := fun s hs =>
      (aeBk s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt
    have aeBq : ∀ s ∈ Set.Ico h₀ (2 * h₀ - t),
        ‖-((fderiv ℝ (fun y => A y (2 * h₀ - s)) x) v
              (ayJ A a b' h₀ Z₀ x (2 * h₀ - s))
            + A x (2 * h₀ - s) (W (2 * h₀ - s)))‖
          ≤ M * ‖Wb s‖ + P * Q * ‖v‖ := fun s hs =>
      aeBm s (Set.Ico_subset_Icc_self hs)
    have fBn := norm_le_gronwallBound_of_norm_deriv_right_le
      aeBj aeBp aeBo aeBq
      (2 * h₀ - t) (right_mem_Icc.mpr aeBi)
    have aeBr : Wb (2 * h₀ - t) = W t := by
      change W (2 * h₀ - (2 * h₀ - t)) = W t
      have : 2 * h₀ - (2 * h₀ - t) = t := by ring
      rw [this]
    rw [aeBr] at fBn
    have jbL : 2 * h₀ - t - h₀ = h₀ - t := by ring
    rw [jbL] at fBn
    rw [kDu (h₀ - t)] at fBn
    have aeBs : h₀ - t ≤ β - α := by linarith [ht.1, jbV]
    have h_step : gronwallBound R M (P * Q) (h₀ - t) ≤ gronwallBound R M (P * Q) (β - α) :=
      kDq _ _ aeBs
    calc ‖W t‖
        ≤ gronwallBound R M (P * Q) (h₀ - t) * ‖v‖ := fBn
      _ ≤ gronwallBound R M (P * Q) (β - α) * ‖v‖ :=
          mul_le_mul_of_nonneg_right h_step sgD
noncomputable def el6
    {A : F → ℝ → (G →L[ℝ] G)} {a b' : ℝ}
    {h₀ : ℝ} (aJq : h₀ ∈ Set.Ioo a b')
    {Z₀ : F → G}
    {U : Set F} (hU : IsOpen U)
    (arH : Qb (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (blZ : Qb
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (bdg : Qb Z₀ U)
    {x : F} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Set.Ioo a b') :
    F →L[ℝ] G :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun v => beO A a b' h₀ Z₀ x v t
      map_add' := fun v₁ v₂ =>
        aeAZ aJq hU arH blZ bdg hx v₁ v₂ ht
      map_smul' := fun c v => by
        have h := aeA7 aJq hU arH blZ bdg
          hx c v ht
        simpa using h }
    (by
      classical
      set α := (a + min t h₀) / 2 with cXK
      set β := (b' + max t h₀) / 2 with fBk
      have aeBt : a < min t h₀ := lt_min ht.1 aJq.1
      have aeBu : max t h₀ < b' := max_lt ht.2 aJq.2
      have g4f : min t h₀ ≤ t := min_le_left _ _
      have nGD : min t h₀ ≤ h₀ := min_le_right _ _
      have jbX : t ≤ max t h₀ := le_max_left _ _
      have nGE : h₀ ≤ max t h₀ := le_max_right _ _
      have e7I : α < min t h₀ := by rw [cXK]; linarith
      have gjm : a < α := by rw [cXK]; linarith
      have e7J : max t h₀ < β := by rw [fBk]; linarith
      have gjn : β < b' := by rw [fBk]; linarith
      have gje : α ≤ β := by linarith
      have dww : h₀ ∈ Set.Icc α β :=
        ⟨le_of_lt (lt_of_lt_of_le e7I nGD),
         le_of_lt (lt_of_le_of_lt nGE e7J)⟩
      have aeBv : t ∈ Set.Icc α β :=
        ⟨le_of_lt (lt_of_lt_of_le e7I g4f),
         le_of_lt (lt_of_le_of_lt jbX e7J)⟩
      have dLA : Set.Icc α β ⊆ Set.Ioo a b' := fun s hs =>
        ⟨lt_of_lt_of_le gjm hs.1, lt_of_le_of_lt hs.2 gjn⟩
      have jbY : Qg (Set.Icc α β) := isCompact_Icc
      have kDv : (Set.Icc α β).Nonempty := ⟨α, left_mem_Icc.mpr gje⟩
      have aeBw : Qb (fun s => A x s) (Set.Icc α β) := by
        intro s hs
        have h : Qy (fun p : F × ℝ => A p.1 p.2) (x, s) := by
          have hxs : (x, s) ∈ U ×ˢ Set.Ioo a b' := ⟨hx, dLA hs⟩
          have hopen : IsOpen (U ×ˢ Set.Ioo a b') := hU.prod isOpen_Ioo
          exact arH.continuousAt (hopen.mem_nhds hxs)
        have aak : Qy (fun s' : ℝ => ((x, s') : F × ℝ)) s :=
          Continuous.continuousAt (by continuity)
        exact (h.comp aak).continuousWithinAt
      have aeBx : Qb (fun s => ‖A x s‖) (Set.Icc α β) :=
        continuous_norm.comp_continuousOn aeBw
      obtain ⟨σM, _, g4g⟩ := jbY.exists_isMaxOn kDv aeBx
      let Mv : ℝ := ‖A x σM‖
      have aeBy : 0 ≤ Mv := norm_nonneg _
      have aeBz : ∀ s ∈ Set.Icc α β, ‖A x s‖ ≤ Mv := fun s hs => g4g hs
      have aeBA : Qb (fun s => fderiv ℝ (fun y => A y s) x)
          (Set.Icc α β) := by
        intro s hs
        have h : Qy (Function.uncurry fun x' t' => fderiv ℝ (fun y => A y t') x')
            (x, s) := by
          have hxs : (x, s) ∈ U ×ˢ Set.Ioo a b' := ⟨hx, dLA hs⟩
          have hopen : IsOpen (U ×ˢ Set.Ioo a b') := hU.prod isOpen_Ioo
          exact blZ.continuousAt (hopen.mem_nhds hxs)
        have aak : Qy (fun s' : ℝ => ((x, s') : F × ℝ)) s :=
          Continuous.continuousAt (by continuity)
        exact (h.comp aak).continuousWithinAt
      have aeBB : Qb (fun s => ‖fderiv ℝ (fun y => A y s) x‖)
          (Set.Icc α β) := by
        simpa only using aeBA.norm
      obtain ⟨σP, _, nGF⟩ := jbY.exists_isMaxOn kDv aeBB
      let Pv : ℝ := ‖fderiv ℝ (fun y => A y σP) x‖
      have aeBD : 0 ≤ Pv := norm_nonneg _
      have aeBE : ∀ s ∈ Set.Icc α β, ‖fderiv ℝ (fun y => A y s) x‖ ≤ Pv :=
        fun s hs => nGF hs
      have aeBF : Qb (Function.uncurry (ayJ A a b' h₀ Z₀))
          (U ×ˢ Set.Ioo a b') :=
        jbM aJq hU arH bdg
      have aeBG : Qb (ayJ A a b' h₀ Z₀ x) (Set.Icc α β) := by
        intro s hs
        have h : Qy (Function.uncurry (ayJ A a b' h₀ Z₀)) (x, s) := by
          have hxs : (x, s) ∈ U ×ˢ Set.Ioo a b' := ⟨hx, dLA hs⟩
          have hopen : IsOpen (U ×ˢ Set.Ioo a b') := hU.prod isOpen_Ioo
          exact aeBF.continuousAt (hopen.mem_nhds hxs)
        have aak : Qy (fun s' : ℝ => ((x, s') : F × ℝ)) s :=
          Continuous.continuousAt (by continuity)
        exact (h.comp aak).continuousWithinAt
      have aeBH : Qb (fun s => ‖ayJ A a b' h₀ Z₀ x s‖)
          (Set.Icc α β) := continuous_norm.comp_continuousOn aeBG
      obtain ⟨σQ, _, nGG⟩ := jbY.exists_isMaxOn kDv aeBH
      let Qv : ℝ := ‖ayJ A a b' h₀ Z₀ x σQ‖
      have aeBJ : 0 ≤ Qv := norm_nonneg _
      have aeBK : ∀ s ∈ Set.Icc α β, ‖ayJ A a b' h₀ Z₀ x s‖ ≤ Qv :=
        fun s hs => nGG hs
      let Rv : ℝ := ‖fderiv ℝ Z₀ x‖
      have aeBL : 0 ≤ Rv := norm_nonneg _
      refine ⟨gronwallBound Rv Mv (Pv * Qv) (β - α), fun v => ?_⟩
      have h := aeA8 aJq hU arH blZ bdg
        hx gje gjm gjn dww Mv Pv Qv Rv aeBy aeBD aeBJ aeBL
        aeBz aeBE aeBK le_rfl v t aeBv
      simpa using h)
@[simp]
theorem nGH
    {A : F → ℝ → (G →L[ℝ] G)} {a b' : ℝ}
    {h₀ : ℝ} (aJq : h₀ ∈ Set.Ioo a b')
    {Z₀ : F → G}
    {U : Set F} (hU : IsOpen U)
    (arH : Qb (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (blZ : Qb
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (bdg : Qb Z₀ U)
    {x : F} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Set.Ioo a b') (v : F) :
    el6 aJq hU arH blZ bdg hx ht v
      = beO A a b' h₀ Z₀ x v t := rfl
omit [Qt ℝ F] in
theorem aeBM
    {A : F → ℝ → (G →L[ℝ] G)} {a b' h₀ : ℝ} {Z₀ : F → G}
    (aJq : h₀ ∈ Set.Ioo a b')
    {U : Set F}
    (arH : Qb (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    {x₁ x₂ : F} (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U)
    {α β : ℝ} (fcg : a < α) (g39 : β < b')
    (dww : h₀ ∈ Set.Icc α β)
    {K η : ℝ} (dwt : 0 ≤ K)
    (dja : ∀ s ∈ Set.Icc α β, ‖A x₁ s‖ ≤ K)
    (g4b : ∀ s ∈ Set.Icc α β,
      ‖(A x₂ s - A x₁ s) (ayJ A a b' h₀ Z₀ x₂ s)‖ ≤ η)
    {t : ℝ} (ht : t ∈ Set.Icc α β) :
    ‖ayJ A a b' h₀ Z₀ x₁ t - ayJ A a b' h₀ Z₀ x₂ t‖
      ≤ gronwallBound ‖Z₀ x₁ - Z₀ x₂‖ K η |t - h₀| := by
  set Z : F → ℝ → G := ayJ A a b' h₀ Z₀ with el0
  have nGI : ∀ s ∈ Set.Ioo a b', Qj (Z x₁) (A x₁ s (Z x₁ s)) s :=
    fun s hs => eK0 aJq arH hx₁ hs
  have nGJ : ∀ s ∈ Set.Ioo a b', Qj (Z x₂) (A x₂ s (Z x₂ s)) s :=
    fun s hs => eK0 aJq arH hx₂ hs
  have sgE : Z x₁ h₀ = Z₀ x₁ := epp A a b' h₀ Z₀ x₁
  have sgF : Z x₂ h₀ = Z₀ x₂ := epp A a b' h₀ Z₀ x₂
  have c6J : Set.Icc α β ⊆ Set.Ioo a b' := fun s hs =>
    ⟨lt_of_lt_of_le fcg hs.1, lt_of_le_of_lt hs.2 g39⟩
  have sgG : Qb (Z x₁) (Set.Icc α β) := fun s hs =>
    ((nGI s (c6J hs)).continuousAt).continuousWithinAt
  have sgH : Qb (Z x₂) (Set.Icc α β) := fun s hs =>
    ((nGJ s (c6J hs)).continuousAt).continuousWithinAt
  have dwv : α ≤ h₀ := dww.1
  have d11 : h₀ ≤ β := dww.2
  rcases le_total h₀ t with hht | hth
  · have dwx : Set.Icc h₀ β ⊆ Set.Icc α β := fun s hs =>
      ⟨le_trans dwv hs.1, hs.2⟩
    have aeBN : Qb (Z x₁) (Set.Icc h₀ β) := sgG.mono dwx
    have aeBO : Qb (Z x₂) (Set.Icc h₀ β) := sgH.mono dwx
    have aeBP : ∀ s ∈ Set.Icc h₀ β, Qj (Z x₁) (A x₁ s (Z x₁ s)) s :=
      fun s hs => nGI s (c6J (dwx hs))
    have aeBQ : ∀ s ∈ Set.Icc h₀ β, Qj (Z x₂) (A x₂ s (Z x₂ s)) s :=
      fun s hs => nGJ s (c6J (dwx hs))
    have aeBR : ∀ s ∈ Set.Icc h₀ β, ‖A x₁ s‖ ≤ K := fun s hs =>
      dja s (dwx hs)
    have aeBS : ∀ s ∈ Set.Icc h₀ β,
        ‖(A x₂ s - A x₁ s) (Z x₂ s)‖ ≤ η := fun s hs =>
      g4b s (dwx hs)
    have hres := nF8 (A₁ := A x₁) (A₂ := A x₂)
      (Z₁ := Z x₁) (Z₂ := Z x₂) (h₀ := h₀) (β := β) (K := K) (η := η)
      dwt aeBN aeBO aeBP aeBQ
      aeBR aeBS t ⟨hht, ht.2⟩
    have gjg : ‖Z x₁ h₀ - Z x₂ h₀‖ = ‖Z₀ x₁ - Z₀ x₂‖ := by
      rw [sgE, sgF]
    rw [gjg] at hres
    have h_abs : |t - h₀| = t - h₀ := abs_of_nonneg (by linarith)
    rw [h_abs]
    exact hres
  · have dwy : Set.Icc α h₀ ⊆ Set.Icc α β := fun s hs =>
      ⟨hs.1, le_trans hs.2 d11⟩
    have aeBT : Qb (Z x₁) (Set.Icc α h₀) := sgG.mono dwy
    have aeBU : Qb (Z x₂) (Set.Icc α h₀) := sgH.mono dwy
    have aeBV : ∀ s ∈ Set.Icc α h₀, Qj (Z x₁) (A x₁ s (Z x₁ s)) s :=
      fun s hs => nGI s (c6J (dwy hs))
    have aeBW : ∀ s ∈ Set.Icc α h₀, Qj (Z x₂) (A x₂ s (Z x₂ s)) s :=
      fun s hs => nGJ s (c6J (dwy hs))
    have aeBX : ∀ s ∈ Set.Icc α h₀, ‖A x₁ s‖ ≤ K := fun s hs =>
      dja s (dwy hs)
    have aeBY : ∀ s ∈ Set.Icc α h₀,
        ‖(A x₂ s - A x₁ s) (Z x₂ s)‖ ≤ η := fun s hs =>
      g4b s (dwy hs)
    have hres := sf9 (A₁ := A x₁) (A₂ := A x₂)
      (Z₁ := Z x₁) (Z₂ := Z x₂) (α := α) (h₀ := h₀) (K := K) (η := η)
      dwv dwt aeBT aeBU aeBV aeBW
      aeBX aeBY t ⟨ht.1, hth⟩
    have gjg : ‖Z x₁ h₀ - Z x₂ h₀‖ = ‖Z₀ x₁ - Z₀ x₂‖ := by
      rw [sgE, sgF]
    rw [gjg] at hres
    have h_abs : |t - h₀| = h₀ - t := by
      rw [abs_of_nonpos (by linarith)]; ring
    rw [h_abs]
    exact hres
omit [Jd G] in
theorem aeBZ
    {R R' : ℝ → G} {α β h₀ t r₀ K η : ℝ}
    (dww : h₀ ∈ Set.Icc α β) (ht_mem : t ∈ Set.Icc α β)
    (fBo : 0 ≤ r₀) (dwt : 0 ≤ K) (kDp : 0 ≤ η)
    (kDy : Qb R (Set.Icc α β))
    (jbZ : ∀ s ∈ Set.Icc α β, Qj R (R' s) s)
    (kDz : ‖R h₀‖ ≤ r₀)
    (hR_bd : ∀ s ∈ Set.Icc α β, ‖R' s‖ ≤ K * ‖R s‖ + η) :
    ‖R t‖ ≤ gronwallBound r₀ K η (β - α) := by
  have jbW : α ≤ h₀ := dww.1
  have jbV : h₀ ≤ β := dww.2
  rcases le_total h₀ t with hht | hth
  · have aeB0 : t ∈ Set.Icc h₀ β := ⟨hht, ht_mem.2⟩
    have dwx : Set.Icc h₀ β ⊆ Set.Icc α β := fun s hs =>
      ⟨le_trans jbW hs.1, hs.2⟩
    have aeB1 : Qb R (Set.Icc h₀ β) :=
      kDy.mono dwx
    have aeB2 : ∀ s ∈ Set.Ico h₀ β,
        Je R (R' s) (Set.Ici s) s := fun s hs =>
      (jbZ s (dwx (Set.Ico_subset_Icc_self hs))).hasDerivWithinAt
    have aeB3 : ∀ s ∈ Set.Ico h₀ β,
        ‖R' s‖ ≤ K * ‖R s‖ + η := fun s hs =>
      hR_bd s (dwx (Set.Ico_subset_Icc_self hs))
    have hgw := norm_le_gronwallBound_of_norm_deriv_right_le
      aeB1 aeB2 kDz aeB3 t aeB0
    have nGC : t - h₀ ≤ β - α := by
      linarith [ht_mem.2, jbW]
    have h_mono :
        gronwallBound r₀ K η (t - h₀) ≤
          gronwallBound r₀ K η (β - α) :=
      gronwallBound_mono fBo kDp dwt nGC
    exact hgw.trans h_mono
  · have sgI : t ∈ Set.Icc α h₀ := ⟨ht_mem.1, hth⟩
    have dwy : Set.Icc α h₀ ⊆ Set.Icc α β := fun s hs =>
      ⟨hs.1, le_trans hs.2 jbV⟩
    let Rb : ℝ → G := fun s => R (2 * h₀ - s)
    have aeB4 : h₀ ≤ 2 * h₀ - t := by linarith
    have dwu :
        ∀ s ∈ Set.Icc h₀ (2 * h₀ - t), 2 * h₀ - s ∈ Set.Icc α h₀ := by
      intro s hs
      refine ⟨?_, ?_⟩ <;> linarith [hs.1, hs.2, sgI.1]
    have aeB5 : Qb Rb (Set.Icc h₀ (2 * h₀ - t)) := by
      apply ContinuousOn.comp (kDy.mono dwy)
        (s := Set.Icc h₀ (2 * h₀ - t)) (t := Set.Icc α h₀)
        (f := fun s => 2 * h₀ - s)
      · exact (continuous_const.sub continuous_id).continuousOn
      · exact dwu
    have aeB6 : ∀ s ∈ Set.Icc h₀ (2 * h₀ - t),
        Qj Rb (-(R' (2 * h₀ - s))) s := by
      intro s hs
      have hd := jbZ (2 * h₀ - s)
        (dwy (dwu s hs))
      have hchain : Qj (fun r : ℝ => 2 * h₀ - r) (-1 : ℝ) s := by
        refine (((hasDerivAt_const s (2 * h₀)).sub (hasDerivAt_id s)).congr_of_eventuallyEq
          ?_).congr_deriv ?_
        · exact Filter.Eventually.of_forall fun r => by
            change 2 * h₀ - r = 2 * h₀ - r
            rfl
        · norm_num
      have hd' := hd.scomp s hchain
      rw [show ((-1 : ℝ) • R' (2 * h₀ - s) : G) =
        -(R' (2 * h₀ - s)) by exact neg_one_smul ℝ _] at hd'
      exact hd'
    have aeB7 : ∀ s ∈ Set.Ico h₀ (2 * h₀ - t),
        Je Rb (-(R' (2 * h₀ - s))) (Set.Ici s) s :=
      fun s hs => (aeB6 s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt
    have aeB8 : Rb h₀ = R h₀ := by
      change R (2 * h₀ - h₀) = R h₀
      congr 1
      ring
    have aeB9 : ‖Rb h₀‖ ≤ r₀ := by
      rw [aeB8]
      exact kDz
    have aeCa : ∀ s ∈ Set.Ico h₀ (2 * h₀ - t),
        ‖-(R' (2 * h₀ - s))‖ ≤ K * ‖Rb s‖ + η := by
      intro s hs
      have hin : 2 * h₀ - s ∈ Set.Icc α β :=
        dwy (dwu s (Set.Ico_subset_Icc_self hs))
      have hbound := hR_bd (2 * h₀ - s) hin
      rw [norm_neg]
      exact hbound
    have fBn := norm_le_gronwallBound_of_norm_deriv_right_le
      aeB5 aeB7 aeB9 aeCa (2 * h₀ - t)
      (right_mem_Icc.mpr aeB4)
    have aeCb : Rb (2 * h₀ - t) = R t := by
      change R (2 * h₀ - (2 * h₀ - t)) = R t
      congr 1
      ring
    rw [aeCb] at fBn
    have jbL : 2 * h₀ - t - h₀ = h₀ - t := by ring
    rw [jbL] at fBn
    have aeCc : h₀ - t ≤ β - α := by
      linarith [sgI.1, jbV]
    have h_mono :
        gronwallBound r₀ K η (h₀ - t) ≤
          gronwallBound r₀ K η (β - α) :=
      gronwallBound_mono fBo kDp dwt aeCc
    exact fBn.trans h_mono
theorem aeCd
    {A : F → ℝ → (G →L[ℝ] G)} {Z₀ : F → G}
    {a b' : ℝ} {h₀ : ℝ} (aJq : h₀ ∈ Set.Ioo a b')
    {U : Set F}
    (arH : Qb (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (dLB : ∀ y ∈ U, ∀ s ∈ Set.Ioo a b',
      Qz (fun z => A z s) (fderiv ℝ (fun z => A z s) y) y)
    {x : F} {α β δ M P Q L : ℝ}
    (hx : x ∈ U)
    (gjm : a < α) (gjn : β < b')
    (dww : h₀ ∈ Set.Icc α β)
    (dLA : Set.Icc α β ⊆ Set.Ioo a b')
    (e7L : Metric.closedBall x δ ⊆ U)
    (kDo : 0 ≤ δ) (aRD : 0 ≤ M) (el5 : 0 ≤ P)
    (gjl : 0 ≤ Q) (e7G : 0 ≤ L)
    (jbP : ∀ s ∈ Set.Icc α β, ‖A x s‖ ≤ M)
    (nGz : ∀ y ∈ Metric.closedBall x δ, ∀ s ∈ Set.Icc α β,
      ‖fderiv ℝ (fun z => A z s) y‖ ≤ P)
    (nGA : ∀ y ∈ Metric.closedBall x δ, ∀ s ∈ Set.Icc α β,
      ‖ayJ A a b' h₀ Z₀ y s‖ ≤ Q)
    (aeCe : ∀ y ∈ Metric.closedBall x δ, ‖fderiv ℝ Z₀ y‖ ≤ L)
    (e7M : ∀ y ∈ U, Qz Z₀ (fderiv ℝ Z₀ y) y) :
    ∀ h : F, ‖h‖ ≤ δ → ∀ s ∈ Set.Icc α β,
      ‖ayJ A a b' h₀ Z₀ (x + h) s -
          ayJ A a b' h₀ Z₀ x s‖ ≤
        gronwallBound L M (P * Q) (β - α) * ‖h‖ := by
  intro h g30 s hs
  have nGK : dist (x + h) x = ‖h‖ := by
    rw [dist_eq_norm]
    congr 1
    abel
  have gjo : x + h ∈ Metric.closedBall x δ := by
    rw [Metric.mem_closedBall, nGK]
    exact g30
  have jb0 : x + h ∈ U := e7L gjo
  have sgJ : Convex ℝ (Metric.closedBall x δ) := convex_closedBall _ _
  have aeCf : ‖Z₀ (x + h) - Z₀ x‖ ≤ L * ‖h‖ := by
    have hdiff : ∀ y ∈ Metric.closedBall x δ, Qp ℝ Z₀ y :=
      fun y hy => (e7M y (e7L hy)).differentiableAt
    have hres := sgJ.norm_image_sub_le_of_norm_fderiv_le
      hdiff aeCe (Metric.mem_closedBall_self kDo) gjo
    have gi6 : x + h - x = h := by abel
    rw [gi6] at hres
    exact hres
  have aeCg : ∀ s' ∈ Set.Icc α β,
      ‖(A (x + h) s' - A x s')
          (ayJ A a b' h₀ Z₀ (x + h) s')‖ ≤
        (P * Q) * ‖h‖ := by
    intro s' hs'
    have nGL :
        ‖ayJ A a b' h₀ Z₀ (x + h) s'‖ ≤ Q :=
      nGA (x + h) gjo s' hs'
    have aeCh : ‖A (x + h) s' - A x s'‖ ≤ P * ‖h‖ := by
      have hbd : ∀ y ∈ Metric.closedBall x δ,
          ‖fderiv ℝ (fun z => A z s') y‖ ≤ P :=
        fun y hy => nGz y hy s' hs'
      have hdiff : ∀ y ∈ Metric.closedBall x δ,
          Qp ℝ (fun z => A z s') y := fun y hy =>
        (dLB y (e7L hy) s' (dLA hs')).differentiableAt
      have hres := sgJ.norm_image_sub_le_of_norm_fderiv_le
        hdiff hbd (Metric.mem_closedBall_self kDo) gjo
      have gi6 : x + h - x = h := by abel
      rw [gi6] at hres
      exact hres
    have h1 :
        ‖(A (x + h) s' - A x s')
            (ayJ A a b' h₀ Z₀ (x + h) s')‖ ≤
          ‖A (x + h) s' - A x s'‖ *
            ‖ayJ A a b' h₀ Z₀ (x + h) s'‖ :=
      (A (x + h) s' - A x s').le_opNorm _
    have h2 :
        ‖A (x + h) s' - A x s'‖ *
            ‖ayJ A a b' h₀ Z₀ (x + h) s'‖ ≤
          (P * ‖h‖) * Q :=
      mul_le_mul aeCh nGL (norm_nonneg _)
        (mul_nonneg el5 (norm_nonneg _))
    calc
      ‖(A (x + h) s' - A x s')
          (ayJ A a b' h₀ Z₀ (x + h) s')‖
          ≤ ‖A (x + h) s' - A x s'‖ *
              ‖ayJ A a b' h₀ Z₀ (x + h) s'‖ := h1
      _ ≤ (P * ‖h‖) * Q := h2
      _ = P * Q * ‖h‖ := by ring
  have hgw := aeBM (A := A) (Z₀ := Z₀)
    aJq arH hx jb0 gjm gjn dww
    aRD jbP aeCg hs
  have nGp : ‖Z₀ x - Z₀ (x + h)‖ ≤ L * ‖h‖ := by
    rw [show Z₀ x - Z₀ (x + h) = -(Z₀ (x + h) - Z₀ x) by abel, norm_neg]
    exact aeCf
  have h_abs_le : |s - h₀| ≤ β - α := by
    rcases le_total h₀ s with hle | hle
    · rw [abs_of_nonneg (by linarith)]
      linarith [dww.1, hs.2]
    · rw [abs_of_nonpos (by linarith)]
      linarith [hs.1, dww.2]
  rw [show ayJ A a b' h₀ Z₀ x s -
      ayJ A a b' h₀ Z₀ (x + h) s =
      -(ayJ A a b' h₀ Z₀ (x + h) s -
        ayJ A a b' h₀ Z₀ x s) by abel, norm_neg] at hgw
  have aeCi :
      gronwallBound ‖Z₀ x - Z₀ (x + h)‖ M (P * Q * ‖h‖) |s - h₀| ≤
        gronwallBound (L * ‖h‖) M (P * Q * ‖h‖) |s - h₀| := by
    by_cases cix : M = 0
    · simp only [gronwallBound_K0, cix]
      linarith
    · simp only [gronwallBound_of_K_ne_0 cix]
      have aeCj : 0 ≤ Real.exp (M * |s - h₀|) := (Real.exp_pos _).le
      have hmul : ‖Z₀ x - Z₀ (x + h)‖ * Real.exp (M * |s - h₀|) ≤
          (L * ‖h‖) * Real.exp (M * |s - h₀|) :=
        mul_le_mul_of_nonneg_right nGp aeCj
      linarith
  have aeCk :
      gronwallBound (L * ‖h‖) M (P * Q * ‖h‖) |s - h₀| ≤
        gronwallBound (L * ‖h‖) M (P * Q * ‖h‖) (β - α) :=
    gronwallBound_mono (mul_nonneg e7G (norm_nonneg _))
      (mul_nonneg (mul_nonneg el5 gjl) (norm_nonneg _))
      aRD h_abs_le
  have kDu :
      gronwallBound (L * ‖h‖) M (P * Q * ‖h‖) (β - α) =
        ‖h‖ * gronwallBound L M (P * Q) (β - α) := by
    by_cases cix : M = 0
    · rw [cix]
      simp only [gronwallBound_K0]
      ring
    · simp only [gronwallBound_of_K_ne_0 cix]
      field_simp
  calc
    ‖ayJ A a b' h₀ Z₀ (x + h) s -
        ayJ A a b' h₀ Z₀ x s‖
        ≤ gronwallBound ‖Z₀ x - Z₀ (x + h)‖ M
            (P * Q * ‖h‖) |s - h₀| := hgw
    _ ≤ gronwallBound (L * ‖h‖) M (P * Q * ‖h‖) |s - h₀| := aeCi
    _ ≤ gronwallBound (L * ‖h‖) M (P * Q * ‖h‖) (β - α) := aeCk
    _ = ‖h‖ * gronwallBound L M (P * Q) (β - α) := kDu
    _ = gronwallBound L M (P * Q) (β - α) * ‖h‖ := mul_comm _ _
theorem aeCl
    [FiniteDimensional ℝ F]
    {A : F → ℝ → (G →L[ℝ] G)} {Z₀ : F → G}
    {a b' : ℝ} {h₀ : ℝ} (aJq : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (arH : Qb (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (blZ : Qb
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (dLB : ∀ y ∈ U, ∀ s ∈ Set.Ioo a b',
      Qz (fun z => A z s) (fderiv ℝ (fun z => A z s) y) y)
    (bdg : Qb Z₀ U)
    (g4h : Qb (fun x => fderiv ℝ Z₀ x) U)
    (e7M : ∀ y ∈ U, Qz Z₀ (fderiv ℝ Z₀ y) y)
    {x : F} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Set.Ioo a b') :
    Qz (fun y => ayJ A a b' h₀ Z₀ y t)
      (el6 aJq hU arH blZ bdg hx ht) x := by
  classical
  set Z : F → ℝ → G := ayJ A a b' h₀ Z₀ with el0
  set α := (a + min t h₀) / 2 with cXK
  set β := (b' + max t h₀) / 2 with fBk
  have afJl : a < min t h₀ := lt_min ht.1 aJq.1
  have nGM : max t h₀ < b' := max_lt ht.2 aJq.2
  have g4f : min t h₀ ≤ t := min_le_left _ _
  have aeCm : min t h₀ ≤ h₀ := min_le_right _ _
  have jbX : t ≤ max t h₀ := le_max_left _ _
  have aeCn : h₀ ≤ max t h₀ := le_max_right _ _
  have e7I : α < min t h₀ := by rw [cXK]; linarith
  have gjm : a < α := by rw [cXK]; linarith
  have e7J : max t h₀ < β := by rw [fBk]; linarith
  have gjn : β < b' := by rw [fBk]; linarith
  have gje : α ≤ β := by linarith
  have gjf : h₀ ∈ Set.Icc α β :=
    ⟨le_of_lt (lt_of_lt_of_le e7I aeCm),
     le_of_lt (lt_of_le_of_lt aeCn e7J)⟩
  have aeCo : t ∈ Set.Icc α β :=
    ⟨le_of_lt (lt_of_lt_of_le e7I g4f),
     le_of_lt (lt_of_le_of_lt jbX e7J)⟩
  have dLA : Set.Icc α β ⊆ Set.Ioo a b' := fun s hs =>
    ⟨lt_of_lt_of_le gjm hs.1, lt_of_le_of_lt hs.2 gjn⟩
  have jbY : Qg (Set.Icc α β) := isCompact_Icc
  have kDv : (Set.Icc α β).Nonempty := ⟨α, left_mem_Icc.mpr gje⟩
  obtain ⟨sgK, afJm, aeCp⟩ :=
    Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  set δ₀ : ℝ := sgK / 2 with aeCq
  have g3H : 0 < δ₀ := by positivity
  have aeCr : δ₀ < sgK := by rw [aeCq]; linarith
  have e7L : Metric.closedBall x δ₀ ⊆ U := fun y hy =>
    aeCp (Metric.closedBall_subset_ball aeCr hy)
  have sgL : Qg (Metric.closedBall x δ₀) :=
    isCompact_closedBall x δ₀
  set K : Set (F × ℝ) := Metric.closedBall x δ₀ ×ˢ Set.Icc α β with giO
  have kDA : Qg K := sgL.prod jbY
  have dLv : K ⊆ U ×ˢ Set.Ioo a b' := fun p hp =>
    ⟨e7L hp.1, dLA hp.2⟩
  have e7N : x ∈ Metric.closedBall x δ₀ := Metric.mem_closedBall_self g3H.le
  have g4d : K.Nonempty :=
    ⟨(x, α), e7N, left_mem_Icc.mpr gje⟩
  have aeCs : Qb (Function.uncurry A) K := arH.mono dLv
  have aeCt : Qb (fun p : F × ℝ => ‖A p.1 p.2‖) K :=
    continuous_norm.comp_continuousOn aeCs
  obtain ⟨pM, _, g4g⟩ := kDA.exists_isMaxOn g4d aeCt
  set M : ℝ := ‖A pM.1 pM.2‖ with hM_def
  have aRD : 0 ≤ M := norm_nonneg _
  have aeCu : ∀ p ∈ K, ‖A p.1 p.2‖ ≤ M := fun p hp => g4g hp
  have sgM : Qb
      (Function.uncurry fun y s => fderiv ℝ (fun z => A z s) y) K :=
    blZ.mono dLv
  have aeCv : Qb
      (fun p : F × ℝ => ‖fderiv ℝ (fun z => A z p.2) p.1‖) K :=
    by
      refine sgM.norm.congr ?_
      intro p _
      rfl
  obtain ⟨pP, _, nGF⟩ := kDA.exists_isMaxOn g4d aeCv
  set P : ℝ := ‖fderiv ℝ (fun z => A z pP.2) pP.1‖ with afJn
  have el5 : 0 ≤ P := norm_nonneg _
  have sgN : ∀ p ∈ K, ‖fderiv ℝ (fun z => A z p.2) p.1‖ ≤ P :=
    fun p hp => nGF hp
  have aeCw : Qb (Function.uncurry Z) K :=
    (jbM aJq hU arH bdg).mono dLv
  have aeCx : Qb (fun p : F × ℝ => ‖Z p.1 p.2‖) K :=
    continuous_norm.comp_continuousOn aeCw
  obtain ⟨pQ, _, nGG⟩ := kDA.exists_isMaxOn g4d aeCx
  set Q : ℝ := ‖Z pQ.1 pQ.2‖ with afJo
  have gjl : 0 ≤ Q := norm_nonneg _
  have nGN : ∀ p ∈ K, ‖Z p.1 p.2‖ ≤ Q := fun p hp => nGG hp
  have aeCy : Qb (fun y => fderiv ℝ Z₀ y)
      (Metric.closedBall x δ₀) := g4h.mono e7L
  have aeCz : Qb (fun y => ‖fderiv ℝ Z₀ y‖)
      (Metric.closedBall x δ₀) :=
    continuous_norm.comp_continuousOn aeCy
  obtain ⟨pL, _, aeCA⟩ := sgL.exists_isMaxOn
    ⟨x, e7N⟩ aeCz
  set L : ℝ := ‖fderiv ℝ Z₀ pL‖ with afJp
  have e7G : 0 ≤ L := norm_nonneg _
  have sgP : ∀ y ∈ Metric.closedBall x δ₀, ‖fderiv ℝ Z₀ y‖ ≤ L :=
    fun y hy => aeCA hy
  have jbP : ∀ s ∈ Set.Icc α β, ‖A x s‖ ≤ M := fun s hs =>
    aeCu (x, s) ⟨e7N, hs⟩
  have aeCB : ∀ s ∈ Set.Icc α β, ‖fderiv ℝ (fun z => A z s) x‖ ≤ P :=
    fun s hs => sgN (x, s) ⟨e7N, hs⟩
  have afJq : ∀ s ∈ Set.Icc α β, ‖Z x s‖ ≤ Q := fun s hs =>
    nGN (x, s) ⟨e7N, hs⟩
  have afJr : ‖fderiv ℝ Z₀ x‖ ≤ L := sgP x e7N
  set bKB : ℝ := gronwallBound L M (P * Q) (β - α) with sgQ
  have nGB : 0 ≤ P * Q := mul_nonneg el5 gjl
  have sgR : 0 ≤ β - α := by linarith
  have nGO : 0 ≤ bKB := by
    rw [sgQ]
    have h0 : gronwallBound L M (P * Q) 0 = L := gronwallBound_x0 _ _ _
    have hmono : gronwallBound L M (P * Q) 0 ≤ gronwallBound L M (P * Q) (β - α) :=
      gronwallBound_mono e7G nGB aRD sgR
    linarith
  have aeCC : ∀ h : F, ‖h‖ ≤ δ₀ → ∀ s ∈ Set.Icc α β,
      ‖Z (x + h) s - Z x s‖ ≤ bKB * ‖h‖ := by
    simpa only [el0, sgQ] using
      (aeCd (A := A) (Z₀ := Z₀)
        aJq arH dLB (x := x) (α := α) (β := β)
        (δ := δ₀) (M := M) (P := P) (Q := Q) (L := L) hx
        gjm gjn gjf dLA e7L
        g3H.le aRD el5 gjl e7G jbP
        (fun y hy s hs => sgN (y, s) ⟨hy, hs⟩)
        (fun y hy s hs => by
          simpa only [el0] using nGN (y, s) ⟨hy, hs⟩)
        sgP e7M)
  have hUC : UniformContinuousOn
      (fun p : F × ℝ => fderiv ℝ (fun z => A z p.2) p.1) K :=
    kDA.uniformContinuousOn_of_continuous sgM
  have aeCD : ∀ ε > (0 : ℝ), ∃ δ_ε > (0 : ℝ), δ_ε ≤ δ₀ ∧
      ∀ h : F, ‖h‖ ≤ δ_ε → ∀ s ∈ Set.Icc α β,
        ‖A (x + h) s - A x s - (fderiv ℝ (fun z => A z s) x) h‖ ≤ ε * ‖h‖ := by
    intro ε hε
    rw [Metric.uniformContinuousOn_iff_le] at hUC
    obtain ⟨δ', sgT, aeCE⟩ := hUC ε hε
    refine ⟨min δ₀ δ', lt_min g3H sgT, min_le_left _ _, ?_⟩
    intro h g30 s hs
    have kDB : ‖h‖ ≤ δ₀ := le_trans g30 (min_le_left _ _)
    have aeCF : ‖h‖ ≤ δ' := le_trans g30 (min_le_right _ _)
    have sgU : ∀ y ∈ Metric.closedBall x ‖h‖, y ∈ Metric.closedBall x δ₀ :=
      fun y hy => Metric.closedBall_subset_closedBall kDB hy
    have aeCG : Convex ℝ (Metric.closedBall x ‖h‖) := convex_closedBall _ _
    have aeCH : x ∈ Metric.closedBall x ‖h‖ :=
      Metric.mem_closedBall_self (norm_nonneg _)
    have aeCI : x + h ∈ Metric.closedBall x ‖h‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : x + h - x = h := by abel
      rw [this]
    have nEL : ∀ y ∈ Metric.closedBall x ‖h‖,
        ‖fderiv ℝ (fun z => A z s) y - fderiv ℝ (fun z => A z s) x‖ ≤ ε := by
      intro y hy
      have hy_K : (y, s) ∈ K := ⟨sgU y hy, hs⟩
      have hx_K : (x, s) ∈ K := ⟨e7N, hs⟩
      have hdist_le : dist (y, s) (x, s) ≤ δ' := by
        rw [Prod.dist_eq]
        have : dist s s = 0 := dist_self _
        rw [this]
        have aeCL : dist y x ≤ ‖h‖ := hy
        exact max_le (le_trans aeCL aeCF) (le_of_lt sgT)
      have hunif := aeCE (y, s) hy_K (x, s) hx_K hdist_le
      rw [dist_eq_norm] at hunif
      exact hunif
    have aeCM : ∀ y ∈ Metric.closedBall x ‖h‖,
        HasFDerivWithinAt (fun z => A z s) (fderiv ℝ (fun z => A z s) y)
          (Metric.closedBall x ‖h‖) y := fun y hy =>
      (dLB y (e7L (sgU y hy)) s (dLA hs)).hasFDerivWithinAt
    have hres := aeCG.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      aeCM nEL aeCH aeCI
    have gi6 : x + h - x = h := by abel
    rw [gi6] at hres
    exact hres
  have gjb : ∀ h : F, ∀ s ∈ Set.Ioo a b',
      Qj (beO A a b' h₀ Z₀ x h ·)
        ((fderiv ℝ (fun y => A y s) x) h (Z x s)
          + A x s (beO A a b' h₀ Z₀ x h s)) s := fun h s hs =>
    gjk aJq hU arH blZ bdg hx h hs
  have aeCN : ∀ h : F,
      beO A a b' h₀ Z₀ x h h₀ = (fderiv ℝ Z₀ x) h := fun h =>
    gjj A a b' h₀ Z₀ x h
  have cXM : ∀ y ∈ U, ∀ s ∈ Set.Ioo a b',
      Qj (Z y ·) (A y s (Z y s)) s := fun y hy s hs =>
    eK0 aJq arH hy hs
  have sgV : ∀ y : F, Z y h₀ = Z₀ y := fun y =>
    epp A a b' h₀ Z₀ y
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set E_T : ℝ := if M = 0 then β - α else (Real.exp (M * (β - α)) - 1) / M
    with kDC
  set E_δ : ℝ := if M = 0 then 1 else Real.exp (M * (β - α)) with kDD
  have aeCO : ∀ δ ε : ℝ,
      gronwallBound δ M ε (β - α) = δ * E_δ + ε * E_T := by
    intro δ ε
    by_cases cix : M = 0
    · have nGP : E_δ = 1 := by rw [kDD, if_pos cix]
      have nGQ : E_T = β - α := by rw [kDC, if_pos cix]
      rw [cix, nGP, nGQ, gronwallBound_K0]; ring
    · have nGP : E_δ = Real.exp (M * (β - α)) := by
        rw [kDD, if_neg cix]
      have nGQ : E_T = (Real.exp (M * (β - α)) - 1) / M := by
        rw [kDC, if_neg cix]
      rw [nGP, nGQ, gronwallBound_of_K_ne_0 cix]
      field_simp
  have aeCP : 0 ≤ E_T := by
    by_cases cix : M = 0
    · have : E_T = β - α := by rw [kDC, if_pos cix]
      rw [this]; linarith
    · have : E_T = (Real.exp (M * (β - α)) - 1) / M := by
        rw [kDC, if_neg cix]
      rw [this]
      have afJs : 1 ≤ Real.exp (M * (β - α)) :=
        Real.one_le_exp (mul_nonneg aRD sgR)
      have : 0 ≤ Real.exp (M * (β - α)) - 1 := by linarith
      exact div_nonneg this aRD
  have sgW : 0 < E_δ := by
    by_cases cix : M = 0
    · have : E_δ = 1 := by rw [kDD, if_pos cix]
      rw [this]; norm_num
    · have : E_δ = Real.exp (M * (β - α)) := by rw [kDD, if_neg cix]
      rw [this]; exact Real.exp_pos _
  have afJt : 0 ≤ E_δ := sgW.le
  set c₁ : ℝ := c / (2 * E_δ) with sgX
  have hc₁_pos : 0 < c₁ := by
    rw [sgX]; positivity
  set c₂ : ℝ := c / (2 * (E_T + 1)) with sgY
  have aeCQ : 0 < E_T + 1 := by linarith
  have hc₂_pos : 0 < c₂ := by
    rw [sgY]; positivity
  have afJu : E_δ ≠ 0 := ne_of_gt sgW
  have afJv : (E_T + 1 : ℝ) ≠ 0 := ne_of_gt aeCQ
  have aeCR : c₁ * E_δ + c₂ * E_T ≤ c := by
    have h1 : c₁ * E_δ = c / 2 := by
      rw [sgX, div_mul_eq_mul_div, mul_div_assoc]
      have : E_δ / (2 * E_δ) = 1 / 2 := by
        rw [div_eq_iff (by positivity)]; ring
      rw [this]; ring
    have h2 : c₂ * E_T ≤ c / 2 := by
      rw [sgY]
      have aeCS : E_T ≤ E_T + 1 := by linarith
      have hstep : c / (2 * (E_T + 1)) * E_T ≤ c / (2 * (E_T + 1)) * (E_T + 1) :=
        mul_le_mul_of_nonneg_left aeCS (by positivity)
      have hfinal : c / (2 * (E_T + 1)) * (E_T + 1) = c / 2 := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        have : (E_T + 1) / (2 * (E_T + 1)) = 1 / 2 := by
          rw [div_eq_iff (by positivity)]; ring
        rw [this]; ring
      linarith
    linarith
  have aeCT : Qz Z₀ (fderiv ℝ Z₀ x) x := e7M x hx
  have aeCU : (fun h : F => Z₀ (x + h) - Z₀ x - (fderiv ℝ Z₀ x) h) =o[𝓝 0]
      (fun h : F => h) :=
    hasFDerivAt_iff_isLittleO_nhds_zero.mp aeCT
  have sgZ : ∀ᶠ h : F in 𝓝 0,
      ‖Z₀ (x + h) - Z₀ x - (fderiv ℝ Z₀ x) h‖ ≤ c₁ * ‖h‖ :=
    (Asymptotics.isLittleO_iff.mp aeCU) hc₁_pos
  set ε₁ : ℝ := c₂ / (2 * (Q + 1)) with sg0
  have aeCV : 0 < Q + 1 := by linarith
  have sg3 : 0 < ε₁ := by rw [sg0]; positivity
  obtain ⟨nGR, aeCW, aeCX, aeCY⟩ := aeCD ε₁ sg3
  set g4i : ℝ := c₂ / (2 * (P * bKB + 1)) with sg4
  have sg5 : 0 < P * bKB + 1 := by
    have : 0 ≤ P * bKB := mul_nonneg el5 nGO
    linarith
  have aeCZ : 0 < g4i := by rw [sg4]; positivity
  set g4j : ℝ := min nGR g4i with afJw
  have aeC0 : 0 < g4j :=
    lt_min aeCW aeCZ
  have sg6 : g4j ≤ nGR := min_le_left _ _
  have aeC1 : g4j ≤ g4i := min_le_right _ _
  have aeC2 : ∀ h : F, ‖h‖ ≤ g4j →
      ε₁ * Q + P * bKB * ‖h‖ ≤ c₂ := by
    intro h aS8
    have h1 : ε₁ * Q ≤ c₂ / 2 := by
      rw [sg0]
      have hQ_le : Q ≤ Q + 1 := by linarith
      have afJx : (0 : ℝ) < Q + 1 := aeCV
      have hstep : c₂ / (2 * (Q + 1)) * Q ≤ c₂ / (2 * (Q + 1)) * (Q + 1) :=
        mul_le_mul_of_nonneg_left hQ_le (by positivity)
      have hfinal : c₂ / (2 * (Q + 1)) * (Q + 1) = c₂ / 2 := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        field_simp
      linarith
    have h2 : P * bKB * ‖h‖ ≤ c₂ / 2 := by
      have aeC3 : ‖h‖ ≤ g4i := le_trans aS8 aeC1
      have aeC4 : 0 ≤ P * bKB := mul_nonneg el5 nGO
      have : P * bKB * ‖h‖ ≤ P * bKB * g4i :=
        mul_le_mul_of_nonneg_left aeC3 aeC4
      have bVs : P * bKB * g4i ≤ c₂ / 2 := by
        rw [sg4]
        have aeC5 : P * bKB ≤ P * bKB + 1 := by linarith
        have afJy : (0 : ℝ) < P * bKB + 1 := sg5
        have afJz : (P * bKB + 1 : ℝ) ≠ 0 := ne_of_gt sg5
        have scQ : P * bKB * (c₂ / (2 * (P * bKB + 1)))
            ≤ (P * bKB + 1) * (c₂ / (2 * (P * bKB + 1))) :=
          mul_le_mul_of_nonneg_right aeC5 (by positivity)
        have hfinal : (P * bKB + 1) * (c₂ / (2 * (P * bKB + 1))) = c₂ / 2 := by
          rw [mul_div_assoc']
          field_simp
        linarith
      linarith
    linarith
  rw [Metric.eventually_nhds_iff]
  rw [Metric.eventually_nhds_iff] at sgZ
  obtain ⟨sg7, aeC6, aeC7⟩ := sgZ
  set eGq : ℝ := min g4j sg7 with sgu
  have jbQ : 0 < eGq := lt_min aeC0 aeC6
  refine ⟨eGq, jbQ, ?_⟩
  intro h g4k
  rw [dist_zero_right] at g4k
  have nGS : ‖h‖ ≤ g4j := le_of_lt (lt_of_lt_of_le g4k (min_le_left _ _))
  have aeC8 : dist h 0 < sg7 :=
    lt_of_lt_of_le (by rw [dist_zero_right]; exact g4k) (min_le_right _ _)
  have kDB : ‖h‖ ≤ δ₀ :=
    le_trans (le_trans nGS sg6) aeCX
  have aeC9 : ‖h‖ ≤ nGR := le_trans nGS sg6
  have nGK : dist (x + h) x = ‖h‖ := by
    rw [dist_eq_norm]; congr 1; abel
  have gjo : x + h ∈ Metric.closedBall x δ₀ := by
    rw [Metric.mem_closedBall, nGK]; exact kDB
  have jb0 : x + h ∈ U := e7L gjo
  set R : ℝ → G := fun s => Z (x + h) s - Z x s - beO A a b' h₀ Z₀ x h s
    with nD1
  set Force : ℝ → G := fun s =>
    (A (x + h) s - A x s - (fderiv ℝ (fun z => A z s) x) h) (Z (x + h) s)
      + (fderiv ℝ (fun z => A z s) x) h (Z (x + h) s - Z x s)
    with afJA
  set kDE : ℝ → G := fun s => A x s (R s) + Force s with afJB
  have jbZ : ∀ s ∈ Set.Ioo a b', Qj R (kDE s) s := by
    intro s hs
    have h1 := cXM (x + h) jb0 s hs
    have h2 := cXM x hx s hs
    have h3 := gjb h s hs
    have gwG := (h1.sub h2).sub h3
    have h_eq :
        A (x + h) s (Z (x + h) s) - A x s (Z x s)
            - ((fderiv ℝ (fun y => A y s) x) h (Z x s)
              + A x s (beO A a b' h₀ Z₀ x h s))
        = kDE s := by
      change _ = A x s (R s) + Force s
      have hRs : R s = Z (x + h) s - Z x s - beO A a b' h₀ Z₀ x h s := rfl
      have aeDa : Force s
          = (A (x + h) s - A x s - (fderiv ℝ (fun z => A z s) x) h) (Z (x + h) s)
            + (fderiv ℝ (fun z => A z s) x) h (Z (x + h) s - Z x s) := rfl
      rw [hRs, aeDa]
      rw [show Z (x + h) s - Z x s - beO A a b' h₀ Z₀ x h s
          = (Z (x + h) s - Z x s) + (-beO A a b' h₀ Z₀ x h s) by abel,
        ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub,
        ContinuousLinearMap.map_neg]
      rw [sub_apply, sub_apply,
        ContinuousLinearMap.map_sub]
      abel
    rw [h_eq] at gwG
    exact gwG
  have kDz : R h₀ = Z₀ (x + h) - Z₀ x - (fderiv ℝ Z₀ x) h := by
    change Z (x + h) h₀ - Z x h₀ - beO A a b' h₀ Z₀ x h h₀ = _
    rw [sgV (x + h), sgV x, aeCN h]
  have aeDb : ‖R h₀‖ ≤ c₁ * ‖h‖ := by
    rw [kDz]; exact aeC7 aeC8
  have aeDc : ∀ s ∈ Set.Icc α β,
      ‖Force s‖ ≤ (ε₁ * Q + P * bKB * ‖h‖) * ‖h‖ := by
    intro s hs
    have aeDd := aeCY h aeC9 s hs
    have nGL : ‖Z (x + h) s‖ ≤ Q := nGN (x + h, s) ⟨gjo, hs⟩
    have aeDe := aeCC h kDB s hs
    have aeDf : ‖fderiv ℝ (fun z => A z s) x‖ ≤ P := aeCB s hs
    let fBp : G →L[ℝ] G :=
      A (x + h) s - A x s - (fderiv ℝ (fun z => A z s) x) h
    let dxA : F →L[ℝ] (G →L[ℝ] G) := fderiv ℝ (fun z => A z s) x
    let kDF : G := fBp (Z (x + h) s)
    let kDG : G := dxA h (Z (x + h) s - Z x s)
    have hp1 : ‖kDF‖ ≤ (ε₁ * Q) * ‖h‖ := by
      change ‖fBp (Z (x + h) s)‖ ≤ _
      have hop : ‖fBp (Z (x + h) s)‖ ≤ ‖fBp‖ * ‖Z (x + h) s‖ := fBp.le_opNorm _
      have hbd : ‖fBp‖ * ‖Z (x + h) s‖ ≤ (ε₁ * ‖h‖) * Q :=
        mul_le_mul aeDd nGL (norm_nonneg _) (by positivity)
      calc ‖fBp (Z (x + h) s)‖
          ≤ ‖fBp‖ * ‖Z (x + h) s‖ := hop
        _ ≤ (ε₁ * ‖h‖) * Q := hbd
        _ = (ε₁ * Q) * ‖h‖ := by ring
    have hp2 : ‖kDG‖ ≤ (P * bKB * ‖h‖) * ‖h‖ := by
      change ‖dxA h (Z (x + h) s - Z x s)‖ ≤ _
      have hop1 : ‖dxA h (Z (x + h) s - Z x s)‖
          ≤ ‖dxA h‖ * ‖Z (x + h) s - Z x s‖ := (dxA h).le_opNorm _
      have hop2 : ‖dxA h‖ ≤ ‖dxA‖ * ‖h‖ := dxA.le_opNorm h
      have h2 : ‖dxA h‖ ≤ P * ‖h‖ :=
        le_trans hop2 (mul_le_mul_of_nonneg_right aeDf (norm_nonneg _))
      have h3 : ‖dxA h‖ * ‖Z (x + h) s - Z x s‖ ≤ (P * ‖h‖) * (bKB * ‖h‖) :=
        mul_le_mul h2 aeDe (norm_nonneg _) (mul_nonneg el5 (norm_nonneg _))
      calc ‖dxA h (Z (x + h) s - Z x s)‖
          ≤ ‖dxA h‖ * ‖Z (x + h) s - Z x s‖ := hop1
        _ ≤ (P * ‖h‖) * (bKB * ‖h‖) := h3
        _ = (P * bKB * ‖h‖) * ‖h‖ := by ring
    change ‖kDF + kDG‖ ≤ _
    calc ‖kDF + kDG‖
        ≤ ‖kDF‖ + ‖kDG‖ := norm_add_le _ _
      _ ≤ (ε₁ * Q) * ‖h‖ + (P * bKB * ‖h‖) * ‖h‖ := add_le_add hp1 hp2
      _ = (ε₁ * Q + P * bKB * ‖h‖) * ‖h‖ := by ring
  set c6K : ℝ := ε₁ * Q + P * bKB * ‖h‖ with aeDg
  have aeDh : 0 ≤ c6K := by
    rw [aeDg]
    have h1 : 0 ≤ ε₁ * Q := mul_nonneg sg3.le gjl
    have h2 : 0 ≤ P * bKB * ‖h‖ :=
      mul_nonneg (mul_nonneg el5 nGO) (norm_nonneg _)
    linarith
  have aeDi : c6K ≤ c₂ := aeC2 h nGS
  have aeDj : ∀ s ∈ Set.Icc α β,
      ‖kDE s‖ ≤ M * ‖R s‖ + c6K * ‖h‖ := by
    intro s hs
    have hAR : ‖A x s (R s)‖ ≤ M * ‖R s‖ := by
      have h1 : ‖A x s (R s)‖ ≤ ‖A x s‖ * ‖R s‖ := (A x s).le_opNorm _
      have h2 : ‖A x s‖ * ‖R s‖ ≤ M * ‖R s‖ :=
        mul_le_mul_of_nonneg_right (jbP s hs) (norm_nonneg _)
      linarith
    have hFB : ‖Force s‖ ≤ c6K * ‖h‖ := aeDc s hs
    have aeDk : kDE s = A x s (R s) + Force s := rfl
    rw [aeDk]
    calc ‖A x s (R s) + Force s‖
        ≤ ‖A x s (R s)‖ + ‖Force s‖ := norm_add_le _ _
      _ ≤ M * ‖R s‖ + c6K * ‖h‖ := by linarith
  have kDy : Qb R (Set.Icc α β) := fun s hs =>
    ((jbZ s (dLA hs)).continuousAt).continuousWithinAt
  have aeDl :
      ‖R t‖ ≤ gronwallBound (c₁ * ‖h‖) M (c6K * ‖h‖) (β - α) :=
    aeBZ gjf aeCo
      (mul_nonneg hc₁_pos.le (norm_nonneg _)) aRD
      (mul_nonneg aeDh (norm_nonneg _)) kDy
      (fun s hs => jbZ s (dLA hs)) aeDb aeDj
  have h_final : ‖R t‖ ≤ c * ‖h‖ := by
    have aeDm : gronwallBound (c₁ * ‖h‖) M (c6K * ‖h‖) (β - α)
        = (c₁ * ‖h‖) * E_δ + (c6K * ‖h‖) * E_T := aeCO _ _
    have h_step :
        (c₁ * ‖h‖) * E_δ + (c6K * ‖h‖) * E_T
          = ‖h‖ * (c₁ * E_δ + c6K * E_T) := by ring
    have aeDn : c6K * E_T ≤ c₂ * E_T :=
      mul_le_mul_of_nonneg_right aeDi aeCP
    have aeDo :
        c₁ * E_δ + c6K * E_T ≤ c₁ * E_δ + c₂ * E_T :=
      add_le_add_right aeDn _
    have aeDp :
        ‖h‖ * (c₁ * E_δ + c6K * E_T) ≤ ‖h‖ * c := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact aeDo.trans aeCR
    calc ‖R t‖
        ≤ gronwallBound (c₁ * ‖h‖) M (c6K * ‖h‖) (β - α) := aeDl
      _ = (c₁ * ‖h‖) * E_δ + (c6K * ‖h‖) * E_T := aeDm
      _ = ‖h‖ * (c₁ * E_δ + c6K * E_T) := h_step
      _ ≤ ‖h‖ * c := aeDp
      _ = c * ‖h‖ := by ring
  have aeDq :
      (el6 aJq hU arH blZ bdg hx ht) h
        = beO A a b' h₀ Z₀ x h t :=
    nGH aJq hU arH blZ bdg hx ht h
  change ‖ayJ A a b' h₀ Z₀ (x + h) t
        - ayJ A a b' h₀ Z₀ x t
        - (el6 aJq hU arH blZ bdg hx ht) h‖
      ≤ c * ‖h‖
  rw [aeDq]
  change ‖R t‖ ≤ c * ‖h‖
  exact h_final
omit [Qt ℝ F] in
private theorem aeDr
    {A : F → ℝ → (G →L[ℝ] G)} {a b' h₀ : ℝ} {Z₀ : F → G}
    (aJq : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (arH : Qb (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (bdg : Qb Z₀ U) :
    Qb
      (fun p : F × ℝ => A p.1 p.2 (ayJ A a b' h₀ Z₀ p.1 p.2))
      (U ×ˢ Set.Ioo a b') := by
  have g4a : Qb
      (Function.uncurry (ayJ A a b' h₀ Z₀)) (U ×ˢ Set.Ioo a b') :=
    jbM aJq hU arH bdg
  have aeDs : Qr fun q : (G →L[ℝ] G) × G => q.1 q.2 :=
    isBoundedBilinearMap_apply.continuous
  have aeDt : Qb
      (fun p : F × ℝ => (A p.1 p.2, ayJ A a b' h₀ Z₀ p.1 p.2))
      (U ×ˢ Set.Ioo a b') :=
    ContinuousOn.prodMk arH g4a
  exact aeDs.comp_continuousOn aeDt
private theorem sg8
    [FiniteDimensional ℝ F]
    {A : F → ℝ → (G →L[ℝ] G)} {Z₀ : F → G}
    {a b' : ℝ} {h₀ : ℝ} (aJq : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (arH : Qb (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (blZ : Qb
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (dLB : ∀ y ∈ U, ∀ s ∈ Set.Ioo a b',
      Qz (fun z => A z s) (fderiv ℝ (fun z => A z s) y) y)
    (bdg : Qb Z₀ U)
    (g4h : Qb (fun x => fderiv ℝ Z₀ x) U)
    (e7M : ∀ y ∈ U, Qz Z₀ (fderiv ℝ Z₀ y) y)
    {x₀ : F} (hx₀ : x₀ ∈ U) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b') :
    Qz (Function.uncurry (ayJ A a b' h₀ Z₀))
      ((el6 aJq hU arH blZ bdg hx₀ ht₀).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ
          (A x₀ t₀ (ayJ A a b' h₀ Z₀ x₀ t₀))))
      (x₀, t₀) := by
  set Z := ayJ A a b' h₀ Z₀ with el0
  set v₀ := A x₀ t₀ (Z x₀ t₀) with aeDu
  set L_x := el6 aJq hU arH blZ bdg hx₀ ht₀
  set L := L_x.coprod (ContinuousLinearMap.toSpanSingleton ℝ v₀)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  have jbR := aeCl aJq hU arH blZ
    dLB bdg g4h e7M hx₀ ht₀
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at jbR
  have aeDv := jbR.bound (show (0 : ℝ) < c / 2 by linarith)
  obtain ⟨δ_x, aeDw, aeDx⟩ := Metric.eventually_nhds_iff.mp aeDv
  have aeDy :
      Qb (fun p : F × ℝ => A p.1 p.2 (Z p.1 p.2)) (U ×ˢ Set.Ioo a b') :=
    aeDr aJq hU arH bdg
  have dLy : IsOpen (U ×ˢ Set.Ioo a b' : Set (F × ℝ)) := hU.prod isOpen_Ioo
  have sg9 : (x₀, t₀) ∈ U ×ˢ Set.Ioo a b' := ⟨hx₀, ht₀⟩
  have shb : Qy
      (fun p : F × ℝ => A p.1 p.2 (Z p.1 p.2)) (x₀, t₀) :=
    (aeDy (x₀, t₀) sg9).continuousAt (dLy.mem_nhds sg9)
  rw [Metric.continuousAt_iff] at shb
  obtain ⟨δ_t, nGn, nGo⟩ := shb (c / 2) (by linarith)
  have aeDz : ∀ᶠ p : F × ℝ in 𝓝 (0, 0),
      x₀ + p.1 ∈ U ∧ t₀ + p.2 ∈ Set.Ioo a b' := by
    have h1 : ∀ᶠ q : F in 𝓝 0, x₀ + q ∈ U := by
      have : Qr (fun q : F => x₀ + q) := continuous_const.add continuous_id
      exact this.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx₀)
    have h2 : ∀ᶠ r : ℝ in 𝓝 0, t₀ + r ∈ Set.Ioo a b' := by
      have : Qr (fun r : ℝ => t₀ + r) := continuous_const.add continuous_id
      exact this.continuousAt.preimage_mem_nhds (by simpa using isOpen_Ioo.mem_nhds ht₀)
    rw [nhds_prod_eq]
    exact h1.prod_mk h2
  obtain ⟨δ₀, g3H, aeDA⟩ := Metric.eventually_nhds_iff.mp aeDz
  set δ := min δ₀ (min δ_x δ_t) with hδ_def
  have hδ_pos : 0 < δ := lt_min g3H (lt_min aeDw nGn)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun ⟨h, s⟩ h_dist => ?_⟩
  simp only [dist_zero_right] at h_dist
  have g4k : ‖h‖ < δ := lt_of_le_of_lt (le_max_left _ _) h_dist
  have nCr : ‖s‖ < δ := lt_of_le_of_lt (le_max_right _ _) h_dist
  have aeDB : ‖h‖ < δ₀ := lt_of_lt_of_le g4k (min_le_left _ _)
  have aeDC : ‖s‖ < δ₀ := lt_of_lt_of_le nCr (min_le_left _ _)
  have afJC : ‖h‖ < δ_x :=
    lt_of_lt_of_le g4k ((min_le_right _ _).trans (min_le_left _ _))
  have aeDD : max ‖h‖ ‖s‖ < δ_t :=
    lt_of_lt_of_le h_dist ((min_le_right _ _).trans (min_le_right _ _))
  have aeDE : x₀ + h ∈ U ∧ t₀ + s ∈ Set.Ioo a b' := by
    have aeDF : dist (h, s) (0, 0) < δ₀ := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt aeDB aeDC
    exact aeDA aeDF
  obtain ⟨jb0, shc⟩ := aeDE
  change ‖uncurry Z ((x₀, t₀) + (h, s)) - uncurry Z (x₀, t₀) - L (h, s)‖ ≤ c * ‖(h, s)‖
  simp only [uncurry, Prod.mk_add_mk]
  have aeDG : L (h, s) = L_x h + s • v₀ := by
    simp [L, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply]
  rw [aeDG]
  have h_split :
      Z (x₀ + h) (t₀ + s) - Z x₀ t₀ - (L_x h + s • v₀)
        = (Z (x₀ + h) (t₀ + s) - Z (x₀ + h) t₀ - s • v₀)
          + (Z (x₀ + h) t₀ - Z x₀ t₀ - L_x h) := by abel
  rw [h_split]
  calc ‖(Z (x₀ + h) (t₀ + s) - Z (x₀ + h) t₀ - s • v₀)
        + (Z (x₀ + h) t₀ - Z x₀ t₀ - L_x h)‖
      ≤ ‖Z (x₀ + h) (t₀ + s) - Z (x₀ + h) t₀ - s • v₀‖
        + ‖Z (x₀ + h) t₀ - Z x₀ t₀ - L_x h‖ := norm_add_le _ _
    _ ≤ c / 2 * ‖(h, s)‖ + c / 2 * ‖(h, s)‖ := by
        apply add_le_add
        · have shd : ∀ r ∈ Set.Ioo a b',
              Qj (Z (x₀ + h) ·) (A (x₀ + h) r (Z (x₀ + h) r)) r :=
            fun r hr => eK0 aJq arH jb0 hr
          set χ : ℝ → G := fun r => Z (x₀ + h) r - (r - t₀) • v₀ with aeDH
          have jaz : ∀ r ∈ Set.Ioo a b', Qp ℝ χ r := by
            intro r hr
            exact (shd r hr).differentiableAt.sub
              (((hasDerivAt_id r).sub (hasDerivAt_const r t₀)).smul_const v₀).differentiableAt
          have aeDI : ∀ r ∈ Set.Ioo a b',
              deriv χ r = A (x₀ + h) r (Z (x₀ + h) r) - v₀ := by
            intro r hr
            have hd : Qj χ (A (x₀ + h) r (Z (x₀ + h) r) - v₀) r := by
              have hd1 := shd r hr
              have hd2 : Qj (fun r => (r - t₀) • v₀) v₀ r := by
                have h_base := ((hasDerivAt_id r).sub (hasDerivAt_const r t₀)).smul_const v₀
                refine (h_base.congr_of_eventuallyEq ?_).congr_deriv ?_
                · exact Filter.Eventually.of_forall fun y => by
                    change (y - t₀) • v₀ = (y - t₀) • v₀
                    rfl
                · simp
              exact hd1.sub hd2
            exact hd.deriv
          have she : Set.uIcc t₀ (t₀ + s) ⊆ Set.Ioo a b' := by
            intro r hr
            rw [Set.mem_uIcc] at hr
            constructor
            · rcases hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [ht₀.1, shc.1]
            · rcases hr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [ht₀.2, shc.2]
          have aeDJ : ∀ r ∈ Set.uIcc t₀ (t₀ + s), ‖deriv χ r‖ ≤ c / 2 := by
            intro r hr
            rw [aeDI r (she hr)]
            have aeDK : ‖r - t₀‖ ≤ ‖s‖ := by
              rw [Set.mem_uIcc] at hr
              rw [Real.norm_eq_abs, Real.norm_eq_abs]
              rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
              · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
            have aeDL : dist (x₀ + h, r) (x₀, t₀) < δ_t := by
              rw [Prod.dist_eq, dist_eq_norm, show x₀ + h - x₀ = h from add_sub_cancel_left _ _,
                dist_eq_norm]
              exact lt_of_le_of_lt (max_le_max le_rfl aeDK) aeDD
            have := nGo aeDL
            rw [dist_eq_norm] at this
            exact le_of_lt this
          have aeDM : ∀ r ∈ Set.uIcc t₀ (t₀ + s),
              Qp ℝ χ r :=
            fun r hr => jaz r (she hr)
          have jb1 := Convex.norm_image_sub_le_of_norm_deriv_le
            (𝕜 := ℝ)
            aeDM
            aeDJ
            (convex_uIcc t₀ (t₀ + s))
            (Set.left_mem_uIcc) (Set.right_mem_uIcc)
          have aeDN :
              χ (t₀ + s) - χ t₀
                = Z (x₀ + h) (t₀ + s) - Z (x₀ + h) t₀ - s • v₀ := by
            simp [aeDH]; ring_nf; abel
          rw [← aeDN]
          have hs_eq : ‖t₀ + s - t₀‖ = ‖s‖ := by rw [add_sub_cancel_left]
          rw [hs_eq] at jb1
          calc ‖χ (t₀ + s) - χ t₀‖
              ≤ c / 2 * ‖s‖ := jb1
            _ ≤ c / 2 * ‖(h, s)‖ :=
                mul_le_mul_of_nonneg_left (norm_snd_le (h, s)) (by linarith)
        · have aeDO : ‖Z (x₀ + h) t₀ - Z x₀ t₀ - L_x h‖ ≤ c / 2 * ‖h‖ := by
            have := aeDx (show dist h 0 < δ_x by rwa [dist_zero_right])
            have hLx : L_x h = beO A a b' h₀ Z₀ x₀ h t₀ := by
              exact nGH aJq hU arH blZ bdg hx₀ ht₀ h
            rw [hLx]
            simpa [el0] using this
          calc ‖Z (x₀ + h) t₀ - Z x₀ t₀ - L_x h‖
              ≤ c / 2 * ‖h‖ := aeDO
            _ ≤ c / 2 * ‖(h, s)‖ :=
                mul_le_mul_of_nonneg_left (norm_fst_le (h, s)) (by linarith)
    _ = c * ‖(h, s)‖ := by ring
omit [Jd G] in
private theorem aeDP
    {n : ℕ∞}
    {A : F → ℝ → (G →L[ℝ] G)} {b : F → ℝ → G}
    {U : Set F} {a b' : ℝ}
    (hA : Qf ℝ n (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hb : Qf ℝ n (Function.uncurry b) (U ×ˢ Set.Ioo a b')) :
    Qf ℝ n (Function.uncurry (el7 A b))
      (U ×ˢ Set.Ioo a b') := by
  have h_first : Qf ℝ n
      (fun p : F × ℝ => (A p.1 p.2).comp (ContinuousLinearMap.fst ℝ G ℝ))
      (U ×ˢ Set.Ioo a b') :=
    hA.clm_comp contDiffOn_const
  have nGT : Qf ℝ n
      (fun p : F × ℝ =>
        (ContinuousLinearMap.snd ℝ G ℝ).smulRight (b p.1 p.2))
      (U ×ˢ Set.Ioo a b') := by
    have nGU : Ql ℝ n
        (fun y : G => (ContinuousLinearMap.snd ℝ G ℝ).smulRight y) :=
      (ContinuousLinearMap.smulRightL ℝ (G × ℝ) G
        (ContinuousLinearMap.snd ℝ G ℝ)).contDiff
    exact nGU.comp_contDiffOn hb
  have h_sum : Qf ℝ n
      (fun p : F × ℝ =>
        ((A p.1 p.2).comp (ContinuousLinearMap.fst ℝ G ℝ)) +
          ((ContinuousLinearMap.snd ℝ G ℝ).smulRight (b p.1 p.2)))
      (U ×ˢ Set.Ioo a b') := h_first.add nGT
  have aeDQ : Ql ℝ n
      (fun q : ((G × ℝ) →L[ℝ] G) × ((G × ℝ) →L[ℝ] ℝ) => q.1.prod q.2) :=
    (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := G × ℝ) (F := G) (G := ℝ) ℝ).contDiff
  have h_pair : Qf ℝ n
      (fun p : F × ℝ =>
        (((A p.1 p.2).comp (ContinuousLinearMap.fst ℝ G ℝ)) +
          ((ContinuousLinearMap.snd ℝ G ℝ).smulRight (b p.1 p.2)),
        (0 : (G × ℝ) →L[ℝ] ℝ)))
      (U ×ˢ Set.Ioo a b') := h_sum.prodMk contDiffOn_const
  exact aeDQ.comp_contDiffOn h_pair
omit [Jd G] in
private theorem aeDR
    {A : F → ℝ → (G →L[ℝ] G)} {Z₀ : F → G}
    {a b' : ℝ} {n : ℕ}
    {U : Set F} (hU : IsOpen U)
    (hA : Qf ℝ (↑(n + 1) : ℕ∞) (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hZ₀ : Qf ℝ (↑(n + 1) : ℕ∞) Z₀ U) :
    Qb (Function.uncurry A) (U ×ˢ Set.Ioo a b') ∧
    Qb
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b') ∧
    (∀ y ∈ U, ∀ s ∈ Set.Ioo a b',
      Qz (fun z => A z s) (fderiv ℝ (fun z => A z s) y) y) ∧
    Qb Z₀ U ∧
    Qb (fun x => fderiv ℝ Z₀ x) U ∧
    (∀ y ∈ U, Qz Z₀ (fderiv ℝ Z₀ y) y) := by
  have dLy : IsOpen (U ×ˢ Set.Ioo a b' : Set (F × ℝ)) := hU.prod isOpen_Ioo
  have g4l : Qf ℝ 1 (Function.uncurry A) (U ×ˢ Set.Ioo a b') :=
    hA.of_le (by norm_cast; omega)
  have nGV : ContDiffOn ℝ 1 Z₀ U := hZ₀.of_le (by norm_cast; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact g4l.continuousOn
  · have nAR : Qb (fderiv ℝ (Function.uncurry A))
        (U ×ˢ Set.Ioo a b') :=
      g4l.continuousOn_fderiv_of_isOpen dLy le_rfl
    have h_eq : ∀ p : F × ℝ, p ∈ U ×ˢ Set.Ioo a b' →
        fderiv ℝ (fun y => A y p.2) p.1
          = (fderiv ℝ (Function.uncurry A) p).comp (ContinuousLinearMap.inl ℝ F ℝ) := by
      intro ⟨x, t⟩ ⟨hx, ht⟩
      have nGW : (fun y => A y t) = Function.uncurry A ∘ (fun y => (y, t)) := by
        ext y; simp [Function.uncurry]
      have jb2 : Qp ℝ (Function.uncurry A) (x, t) := by
        apply (g4l.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
          (x, t) (Set.mem_prod.mpr ⟨hx, ht⟩)).differentiableAt
        exact dLy.mem_nhds (Set.mem_prod.mpr ⟨hx, ht⟩)
      rw [nGW]
      rw [fderiv_comp x jb2 (hasFDerivAt_prodMk_left x t).differentiableAt]
      simp [hasFDerivAt_prodMk_left x t |>.fderiv]
    refine (nAR.clm_comp continuousOn_const).congr h_eq
  · intro y hy s hs
    have jb2 : Qp ℝ (Function.uncurry A) (y, s) := by
      apply (g4l.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
        (y, s) (Set.mem_prod.mpr ⟨hy, hs⟩)).differentiableAt
      exact dLy.mem_nhds (Set.mem_prod.mpr ⟨hy, hs⟩)
    have aeDS : Qp ℝ (fun z => A z s) y := by
      have : (fun z => A z s) = Function.uncurry A ∘ (fun z => (z, s)) := by
        ext z; simp [Function.uncurry]
      rw [this]
      exact jb2.comp y (hasFDerivAt_prodMk_left y s).differentiableAt
    exact aeDS.hasFDerivAt
  · exact nGV.continuousOn
  · exact nGV.continuousOn_fderiv_of_isOpen hU le_rfl
  · intro y hy
    exact ((nGV.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0) y hy).differentiableAt
      (hU.mem_nhds hy)).hasFDerivAt
omit [Jd G] in
private theorem aeDT
    {n : ℕ∞}
    {A : F → ℝ → (G →L[ℝ] G)} {a b' : ℝ} {h₀ : ℝ} {Z₀ : F → G}
    {U : Set F} (hU : IsOpen U)
    (hA : Qf ℝ (n + 1) (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hZ : Qf ℝ n (Function.uncurry (ayJ A a b' h₀ Z₀))
      (U ×ˢ Set.Ioo a b'))
    (v : F) :
    Qf ℝ n
      (Function.uncurry (fun x t => cNF A a b' h₀ Z₀ x v t))
      (U ×ˢ Set.Ioo a b') := by
  have dLy : IsOpen (U ×ˢ Set.Ioo a b' : Set (F × ℝ)) := hU.prod isOpen_Ioo
  have aeDU : Qf ℝ n (fderiv ℝ (Function.uncurry A))
      (U ×ˢ Set.Ioo a b') :=
    hA.fderiv_of_isOpen dLy le_rfl
  have aeDV : Qf ℝ n
      (fun p : F × ℝ => (fderiv ℝ (Function.uncurry A) p).comp
        (ContinuousLinearMap.inl ℝ F ℝ))
      (U ×ˢ Set.Ioo a b') :=
    aeDU.clm_comp contDiffOn_const
  have aeDW : Qf ℝ n
      (fun p : F × ℝ =>
        ((fderiv ℝ (Function.uncurry A) p).comp (ContinuousLinearMap.inl ℝ F ℝ)) v)
      (U ×ˢ Set.Ioo a b') :=
    aeDV.clm_apply contDiffOn_const
  have h_agree : ∀ p : F × ℝ, p ∈ U ×ˢ Set.Ioo a b' →
      (fderiv ℝ (fun y => A y p.2) p.1)
        = (fderiv ℝ (Function.uncurry A) p).comp (ContinuousLinearMap.inl ℝ F ℝ) := by
    intro ⟨x, t⟩ ⟨hx, ht⟩
    have g4l : Qf ℝ 1 (Function.uncurry A) (U ×ˢ Set.Ioo a b') :=
      hA.of_le (by simp)
    have jb2 : Qp ℝ (Function.uncurry A) (x, t) := by
      exact ((g4l.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0))
        (x, t) (Set.mem_prod.mpr ⟨hx, ht⟩)).differentiableAt
        (dLy.mem_nhds (Set.mem_prod.mpr ⟨hx, ht⟩))
    have nGW : (fun y => A y t) = Function.uncurry A ∘ (fun y => (y, t)) := by
      ext y; simp [Function.uncurry]
    rw [nGW, fderiv_comp x jb2 (hasFDerivAt_prodMk_left x t).differentiableAt]
    simp [hasFDerivAt_prodMk_left x t |>.fderiv]
  have aeDX : ∀ p : F × ℝ, p ∈ U ×ˢ Set.Ioo a b' →
      Function.uncurry (fun x t => cNF A a b' h₀ Z₀ x v t) p
        = ((fderiv ℝ (Function.uncurry A) p).comp (ContinuousLinearMap.inl ℝ F ℝ)) v
            (ayJ A a b' h₀ Z₀ p.1 p.2) := by
    intro ⟨x, t⟩ hp
    simp only [Function.uncurry, cNF]
    rw [h_agree (x, t) hp]
  exact (aeDW.clm_apply hZ).congr aeDX
end aeAQ
theorem shf
    {F G : Type*} [Qo F] [Qt ℝ F]
    [Qo G] [Qt ℝ G] [Jd G]
    [FiniteDimensional ℝ F]
    {A : F → ℝ → (G →L[ℝ] G)} {Z₀ : F → G}
    {a b' : ℝ} {h₀ : ℝ} (aJq : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (n : ℕ)
    (hA : Qf ℝ (n : ℕ∞) (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hZ₀ : Qf ℝ (n : ℕ∞) Z₀ U) :
    Qf ℝ (n : ℕ∞)
      (Function.uncurry (ayJ A a b' h₀ Z₀))
      (U ×ˢ Set.Ioo a b') := by
  classical
  induction n generalizing G with
  | zero =>
    exact (contDiffOn_zero.mpr
      (jbM aJq hU hA.continuousOn hZ₀.continuousOn))
  | succ n ih =>
    have nGX : Qf ℝ (n : ℕ∞) (Function.uncurry A) (U ×ˢ Set.Ioo a b') :=
      hA.of_le (by norm_cast; omega)
    have aeDY : ContDiffOn ℝ (n : ℕ∞) Z₀ U := hZ₀.of_le (by norm_cast; omega)
    have shg : Qf ℝ (n : ℕ∞)
        (Function.uncurry (ayJ A a b' h₀ Z₀)) (U ×ˢ Set.Ioo a b') :=
      ih nGX aeDY
    have ⟨arH, blZ, dLB, bdg, g4h, e7M⟩ :=
      aeDR hU hA hZ₀
    set Z := ayJ A a b' h₀ Z₀ with el0
    set S := (U ×ˢ Set.Ioo a b' : Set (F × ℝ)) with g3C
    have dLy : IsOpen S := hU.prod isOpen_Ioo
    suffices aeDZ : Qf ℝ ((↑(↑n : ℕ∞) : WithTop ℕ∞) + 1) (Function.uncurry Z) S by
      exact_mod_cast aeDZ
    rw [contDiffOn_succ_iff_fderiv_of_isOpen dLy]
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨x, t⟩ ⟨hx, ht⟩
      exact (sg8 aJq hU arH blZ dLB
        bdg g4h e7M hx ht).differentiableAt.differentiableWithinAt
    · intro h_absurd
      exact absurd h_absurd WithTop.coe_ne_top
    · have aeD0 : Qf ℝ (↑n : ℕ∞)
          (fun p : F × ℝ => A p.1 p.2 (Z p.1 p.2)) S :=
        nGX.clm_apply shg
      have aeD1 : Qf ℝ (↑n : ℕ∞)
          (fun p : F × ℝ => ContinuousLinearMap.toSpanSingleton ℝ
            (A p.1 p.2 (Z p.1 p.2))) S :=
        (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := G)).contDiff.comp_contDiffOn
          aeD0
      have aeD2 : ∀ v : F, Qf ℝ (↑n : ℕ∞)
          (fun p : F × ℝ => beO A a b' h₀ Z₀ p.1 v p.2) S := by
        intro v
        have aeD3 : Qf ℝ (↑n : ℕ∞)
            (Function.uncurry (fun x t => cNF A a b' h₀ Z₀ x v t))
            S :=
          aeDT hU (by exact_mod_cast hA) shg v
        have aeD4 : Qf ℝ (↑n : ℕ∞) (fderiv ℝ Z₀) U :=
          hZ₀.fderiv_of_isOpen hU (by norm_cast)
        have aeD5 : Qf ℝ (↑n : ℕ∞)
            (fun y => ((fderiv ℝ Z₀ y) v, (1 : ℝ))) U :=
          (aeD4.clm_apply contDiffOn_const).prodMk contDiffOn_const
        have aeD6 : Qf ℝ (↑n : ℕ∞)
            (Function.uncurry (el7 A
              (fun y t => cNF A a b' h₀ Z₀ y v t))) S :=
          aeDP nGX aeD3
        have aeD7 : Qf ℝ (↑n : ℕ∞)
            (Function.uncurry (ayJ
              (el7 A (fun y t => cNF A a b' h₀ Z₀ y v t))
              a b' h₀ (fun y => ((fderiv ℝ Z₀ y) v, (1 : ℝ))))) S :=
          ih (G := G × ℝ) aeD6 aeD5
        have aeD8 : Qf ℝ (↑n : ℕ∞)
            (fun p : F × ℝ =>
              (ayJ
                (el7 A (fun y t => cNF A a b' h₀ Z₀ y v t))
                a b' h₀ (fun y => ((fderiv ℝ Z₀ y) v, (1 : ℝ))) p.1 p.2).1) S :=
          contDiff_fst.comp_contDiffOn aeD7
        exact aeD8.congr (fun _ _ => rfl)
      have aeD9 : Qf ℝ (↑n : ℕ∞)
          (fun p : F × ℝ =>
            if hx : p.1 ∈ U then
              if ht : p.2 ∈ Set.Ioo a b' then
                el6 aJq hU arH blZ bdg hx ht
              else 0
            else 0)
          S := by
        rw [contDiffOn_clm_apply]
        intro v'
        refine (aeD2 v').congr (fun p hp => ?_)
        obtain ⟨hx, ht⟩ := Set.mem_prod.mp hp
        simp only [dif_pos hx, dif_pos ht]
        exact (nGH aJq hU arH blZ bdg
          hx ht v').symm
      have aeEa : Qf ℝ (↑n : ℕ∞)
          (fun p : F × ℝ =>
            (if hx : p.1 ∈ U then
              if ht : p.2 ∈ Set.Ioo a b' then
                el6 aJq hU arH blZ bdg hx ht
              else 0
            else 0).coprod
              (ContinuousLinearMap.toSpanSingleton ℝ (A p.1 p.2 (Z p.1 p.2))))
          S := by
        exact (ContinuousLinearMap.coprodEquivL ℝ
          (E := F) (F := ℝ) (G := G)).contDiff.comp_contDiffOn
          (aeD9.prodMk aeD1)
      refine aeEa.congr (fun p hp => ?_)
      obtain ⟨hx, ht⟩ := Set.mem_prod.mp hp
      have h_eq : (if hx' : p.1 ∈ U then
          if ht' : p.2 ∈ Set.Ioo a b' then
            el6 aJq hU arH blZ bdg hx' ht'
          else 0
        else 0) = el6 aJq hU arH blZ bdg hx ht := by
        rw [dif_pos hx, dif_pos ht]
      change fderiv ℝ (Function.uncurry Z) p
          = ((if hx' : p.1 ∈ U then
                if ht' : p.2 ∈ Set.Ioo a b' then
                  el6 aJq hU arH blZ bdg hx' ht'
                else 0
              else 0).coprod
              (ContinuousLinearMap.toSpanSingleton ℝ (A p.1 p.2 (Z p.1 p.2))))
      rw [h_eq, el0]
      conv_lhs => rw [show p = (p.1, p.2) from Prod.mk.eta.symm]
      exact (sg8 aJq hU arH blZ
        dLB bdg g4h e7M hx ht).fderiv
section aeEb
variable {F G : Type*} [Qo F] [Qt ℝ F]
  [Qo G] [Qt ℝ G] [Jd G]
theorem kVX
    [FiniteDimensional ℝ F]
    {A : F → ℝ → (G →L[ℝ] G)} {Z₀ : F → G}
    {a b' : ℝ} {h₀ : ℝ} (aJq : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (hA : Qf ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hZ₀ : Qf ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Z₀ U) :
    Qf ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry (ayJ A a b' h₀ Z₀))
      (U ×ˢ Set.Ioo a b') := by
  rw [contDiffOn_infty]
  intro k
  exact shf aJq hU k
    (hA.of_le (by exact_mod_cast le_top)) (hZ₀.of_le (by exact_mod_cast le_top))
end aeEb
end Poincare.ODE.aOT
end
end
section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Manifold ContDiff ENNReal
universe u
namespace PoincareMT.c1L
open aUD fjf bOV
variable {n : ℕ} {M : Type u} [Qe M]
  [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
def bse (p : M) (f : M → ℝ) : E → ℝ :=
  (chartAt E p).target.indicator (f ∘ (chartAt E p).symm)
theorem cI1 (p : M) (f : M → ℝ) {z : E} (hz : z ∈ (chartAt E p).target) :
    bse p f z = f ((chartAt E p).symm z) := indicator_of_mem hz _
theorem elo (p : M) (f : M → ℝ) {z : E}
    (hz : z ∉ (chartAt E p).target) : bse p f z = 0 := indicator_of_notMem hz _
theorem nzM (p : M) (f : M → ℝ) {z : E}
    (hz : z ∈ (chartAt E p).target) :
    bse p f =ᶠ[𝓝 z] f ∘ (chartAt E p).symm := by
  filter_upwards [(chartAt E p).open_target.mem_nhds hz] with y hy
  exact cI1 p f hy
theorem ad0E (p : M) {f : M → ℝ} {K : Set M}
    (hfzero : ∀ x ∉ K, f x = 0) : Function.support (bse p f) ⊆ chartAt E p '' K := by
  intro z hz
  by_cases hzt : z ∈ (chartAt E p).target
  · have hnonzero : f ((chartAt E p).symm z) ≠ 0 := by
      rwa [Function.mem_support, cI1 p f hzt] at hz
    have hx : (chartAt E p).symm z ∈ K := by
      by_contra hx
      exact hnonzero (hfzero _ hx)
    exact ⟨(chartAt E p).symm z, hx, (chartAt E p).right_inv hzt⟩
  · exact False.elim (hz (elo p f hzt))
theorem fjg (p : M) {f : M → ℝ} {K : Set M}
    (hK : Qg K) (hKs : K ⊆ (chartAt E p).source)
    (hfzero : ∀ x ∉ K, f x = 0) : tsupport (bse p f) ⊆ chartAt E p '' K :=
  closure_minimal (ad0E p hfzero)
    (hK.image_of_continuousOn ((chartAt E p).continuousOn.mono hKs)).isClosed
theorem gh3 (p : M) {f : M → ℝ} {K : Set M}
    (hK : Qg K) (hKs : K ⊆ (chartAt E p).source)
    (hfzero : ∀ x ∉ K, f x = 0) : Qh (bse (n := n) p f) :=
  (hK.image_of_continuousOn ((chartAt E p).continuousOn.mono hKs)).of_isClosed_subset
    (isClosed_tsupport _) (fjg p hK hKs hfzero)
theorem gh7 (p : M) {f : M → ℝ}
    (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {K : Set M}
    (hK : Qg K) (hKs : K ⊆ (chartAt E p).source)
    (hfzero : ∀ x ∉ K, f x = 0) : Ql ℝ ∞ (bse (n := n) p f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hzt : z ∈ (chartAt E p).target
  · have hlocal : Qf ℝ ∞ (f ∘ (chartAt E p).symm) (chartAt E p).target :=
      (hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓡 n) (x := p))).contDiffOn
    exact (hlocal.contDiffAt ((chartAt E p).open_target.mem_nhds hzt)).congr_of_eventuallyEq
      (nzM p f hzt)
  · have c8x : z ∉ tsupport (bse p f) := by
      intro hz
      obtain ⟨x, hxK, rfl⟩ := fjg p hK hKs hfzero hz
      exact hzt ((chartAt E p).map_source (hKs hxK))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp c8x)
theorem ad0k (p : M) (f : M → ℝ) {z : E}
    (hz : z ∈ (chartAt E p).target) :
    fderiv ℝ (bse p f) z = fderiv ℝ (f ∘ (chartAt E p).symm) z :=
  (nzM p f hz).fderiv_eq
theorem r8w (p : M) {f : M → ℝ} {K : Set M}
    (hK : Qg K) (hKs : K ⊆ (chartAt E p).source)
    (hfzero : ∀ x ∉ K, f x = 0) {z : E} (hz : z ∉ chartAt E p '' K) :
    fderiv ℝ (bse p f) z = 0 :=
  fderiv_of_notMem_tsupport ℝ (fun h => hz (fjg p hK hKs hfzero h))
theorem nzt (p : M) {f : M → ℝ}
    (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {K : Set M}
    (hK : Qg K) (hKs : K ⊆ (chartAt E p).source)
    (hfzero : ∀ x ∉ K, f x = 0) : MemLp (bse (n := n) p f) 2 volume :=
  (gh7 p hf hK hKs hfzero).continuous.memLp_of_hasCompactSupport
    (gh3 p hK hKs hfzero)
theorem r73 (p : M) {f : M → ℝ}
    (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {K : Set M}
    (hK : Qg K) (hKs : K ⊆ (chartAt E p).source)
    (hfzero : ∀ x ∉ K, f x = 0) (i : Fin n) :
    MemLp (fun z => fderiv ℝ (bse p f) z (EuclideanSpace.single i 1)) 2 volume :=
  (((gh7 p hf hK hKs hfzero).continuous_fderiv (by simp)).clm_apply
    continuous_const).memLp_of_hasCompactSupport
      ((gh3 p hK hKs hfzero).fderiv_apply ℝ (EuclideanSpace.single i 1))
variable [Jb M] [BorelSpace M] [T2Space M]
theorem adZd (p : M) {f : M → ℝ}
    (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {K : Set M}
    (hK : Qg K) (hKs : K ⊆ (chartAt E p).source)
    (hfzero : ∀ x ∉ K, f x = 0) {μ : Measure M} (hfμ : MemLp f 2 μ)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hdom : μ.restrict K ≤ C • db4 (chartAt E p) K) :
    ilZ (chartAt E p) hK.measurableSet hKs hC hdom
      ((nzt p hf hK hKs hfzero).toLp (bse p f)) = hfμ.toLp f := by
  apply Lp.ext
  apply (jIk (chartAt E p) hK.measurableSet hKs hC hdom
    (nzt p hf hK hKs hfzero)).trans
  apply EventuallyEq.trans _ hfμ.coeFn_toLp.symm
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, cI1 p f ((chartAt E p).map_source (hKs hx)),
      (chartAt E p).left_inv (hKs hx)]
  · rw [indicator_of_notMem hx, hfzero x hx]
end PoincareMT.c1L
end
end
section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
namespace PoincareMT.b99
open bOV
variable {n : ℕ} {ε : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
def d1x (hε : 0 < ε) : ContDiffBump (0 : E) where
  rIn := ε / 3
  rOut := ε
  rIn_pos := div_pos hε (by norm_num)
  rIn_lt_rOut := by linarith
def aKO (hε : 0 < ε) : E → ℝ := (d1x (n := n) hε).normed volume
theorem d57 (hε : 0 < ε) (x : E) : 0 ≤ aKO hε x :=
  (d1x hε).nonneg_normed x
theorem gtb (hε : 0 < ε) : Ql ℝ ∞ (aKO (n := n) hε) :=
  (d1x hε).contDiff_normed
theorem fJg (hε : 0 < ε) : Qr (aKO (n := n) hε) :=
  (d1x hε).continuous_normed
theorem adWM (hε : 0 < ε) (x : E) : aKO hε (-x) = aKO hε x :=
  (d1x hε).normed_neg x
theorem fJh (hε : 0 < ε) : Qh (aKO (n := n) hε) :=
  (d1x hε).hasCompactSupport_normed
theorem d58 (hε : 0 < ε) : Integrable (aKO (n := n) hε) volume :=
  (d1x hε).integrable_normed
theorem eMf (hε : 0 < ε) : ∫ x, aKO (n := n) hε x = 1 :=
  (d1x hε).integral_normed
theorem eqx (hε : 0 < ε) : MemLp (aKO (n := n) hε) 2 volume :=
  (fJg hε).memLp_of_hasCompactSupport (fJh hε)
theorem h5A (hε : 0 < ε) {x : E}
    (hx : aKO hε x ≠ 0) : ‖x‖ ≤ ε := by
  have hmem : x ∈ Function.support (aKO hε) := hx
  rw [aKO, (d1x hε).support_normed_eq] at hmem
  exact (show ‖x‖ < ε by
    simpa only [Metric.mem_ball, dist_zero_right, d1x] using hmem).le
theorem jIg (F : ahl n) : Qr (fun h : E => bTu h F) := by
  let shift : C(E, C(E, E)) :=
    (⟨fun p : E × E => p.2 + p.1, continuous_snd.add continuous_fst⟩ : C(E × E, E)).curry
  exact continuous_const.compMeasurePreservingLp shift.continuous
    (fun h => measurePreserving_add_right volume h) (by norm_num)
def ny3 (hε : 0 < ε) (x : E) : ahl n :=
  bTu (-x) ((eqx hε).toLp (aKO hε))
theorem r7d (hε : 0 < ε) :
    Qr (ny3 (n := n) hε) :=
  (jIg ((eqx hε).toLp (aKO hε))).comp continuous_neg
def aW5 (hε : 0 < ε) (F : ahl n) (x : E) : ℝ :=
  inner ℝ (ny3 hε x) F
theorem o6u (hε : 0 < ε) (F : ahl n) : Qr (aW5 hε F) :=
  (r7d hε).inner continuous_const
theorem o6n (hε : 0 < ε) {f : E → ℝ}
    (hf : MemLp f 2 volume) (x : E) :
    aW5 hε (hf.toLp f) x = ∫ h, aKO hε h * f (x - h) := by
  have aXZ := (eqx (n := n) hε).comp_measurePreserving
    (measurePreserving_add_right volume (-x))
  change inner ℝ (Lp.compMeasurePreserving (fun y : E => y + -x)
    (measurePreserving_add_right volume (-x))
    ((eqx hε).toLp (aKO hε))) (hf.toLp f) = _
  rw [Lp.toLp_compMeasurePreserving, L2.inner_def]
  calc
    _ = ∫ y, aKO hε (y - x) * f y := by
      apply integral_congr_ae
      filter_upwards [aXZ.coeFn_toLp, hf.coeFn_toLp] with y hφ hf'
      rw [hφ, hf']
      simp only [Function.comp_apply, sub_eq_add_neg, RCLike.inner_apply,
        conj_trivial, mul_comm]
    _ = ∫ h, aKO hε ((x - h) - x) * f (x - h) :=
      (integral_sub_left_eq_self (fun y => aKO hε (y - x) * f y) volume x).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro h
      have heq : (x - h) - x = -h := by abel
      change aKO hε ((x - h) - x) * f (x - h) = aKO hε h * f (x - h)
      rw [heq, adWM]
theorem o6q {α : Type*} [Jb α] {μ : Measure α}
    {w q : α → ℝ} (hw : Integrable w μ) (hwq : Integrable (fun x => w x * q x) μ)
    (r7g : Integrable (fun x => w x * q x ^ 2) μ)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∫ x, w x ∂μ = 1) :
    (∫ x, w x * q x ∂μ) ^ 2 ≤ ∫ x, w x * q x ^ 2 ∂μ := by
  let a : ℝ := ∫ x, w x * q x ∂μ
  have hn : 0 ≤ ∫ x, w x * (q x - a) ^ 2 ∂μ :=
    integral_nonneg (fun x => mul_nonneg (hw0 x) (sq_nonneg _))
  have he : (∫ x, w x * (q x - a) ^ 2 ∂μ) =
      (∫ x, w x * q x ^ 2 ∂μ) - 2 * a * a + a ^ 2 := by
    calc
      _ = ∫ x, w x * q x ^ 2 - (2 * a) * (w x * q x) + a ^ 2 * w x ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun _ => by ring)
      _ = _ := by
        have hadd : (∫ x, w x * q x ^ 2 - (2 * a) * (w x * q x) + a ^ 2 * w x ∂μ) =
            (∫ x, w x * q x ^ 2 - (2 * a) * (w x * q x) ∂μ) +
              ∫ x, a ^ 2 * w x ∂μ :=
          integral_add (r7g.sub (hwq.const_mul (2 * a))) (hw.const_mul (a ^ 2))
        have hsub : (∫ x, w x * q x ^ 2 - (2 * a) * (w x * q x) ∂μ) =
            (∫ x, w x * q x ^ 2 ∂μ) - ∫ x, (2 * a) * (w x * q x) ∂μ :=
          integral_sub r7g (hwq.const_mul (2 * a))
        rw [hadd, hsub, integral_const_mul, integral_const_mul, hw1]
        dsimp only [a]
        ring
  rw [he] at hn
  change a ^ 2 ≤ _
  nlinarith
theorem gte (hε : 0 < ε) {q : E → ℝ}
    (hq : Qr q) : Integrable (fun x => aKO hε x * q x) volume :=
  ((fJg hε).mul hq).integrable_of_hasCompactSupport
    (fJh hε).mul_right
theorem ooM (hε : 0 < ε) {f : E → ℝ}
    (hf : Qr f) (aCX : MemLp f 2 volume) (x : E) :
    aW5 hε (aCX.toLp f) x - f x =
      ∫ h, aKO hε h * (f (x - h) - f x) := by
  rw [o6n]
  simp_rw [mul_sub]
  have hi : Integrable (fun h => aKO hε h * f (x - h)) volume :=
    gte hε
      (hf.comp (continuous_const.sub continuous_id))
  rw [integral_sub hi ((d58 hε).mul_const (f x)),
    integral_mul_const, eMf, one_mul]
theorem r7h (hε : 0 < ε) {f : E → ℝ}
    (hf : Qr f) (aCX : MemLp f 2 volume) (x : E) :
    (aW5 hε (aCX.toLp f) x - f x) ^ 2 ≤
      ∫ h, aKO hε h * (f (x - h) - f x) ^ 2 := by
  rw [ooM hε hf aCX x]
  have hq : Qr (fun h => f (x - h) - f x) :=
    (hf.comp (continuous_const.sub continuous_id)).sub continuous_const
  exact o6q (d58 hε)
    (gte hε hq)
    (gte hε (hq.pow 2))
    (d57 hε) (eMf hε)
def aIA (f : E → ℝ) : ℝ :=
  ∑ i, ∫ x, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2
theorem adWN (f : E → ℝ) : 0 ≤ aIA f :=
  Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
theorem adWO {f : E → ℝ}
    (hf : Ql ℝ 1 f) (aCX : MemLp f 2 volume)
    (jU : ∀ i : Fin n,
      MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2 volume) (h : E) :
    (∫ x, (f (x - h) - f x) ^ 2) ≤ ‖h‖ ^ 2 * aIA f := by
  have hdir := r7i hf aCX (-h)
    (r7j jU (-h))
  have he := hdir.trans (adWP jU (-h))
  simpa only [sub_eq_add_neg, norm_neg, aIA] using he
theorem r7k (hε : 0 < ε) {f : E → ℝ}
    (hf : Ql ℝ 1 f) (aCX : MemLp f 2 volume)
    (jU : ∀ i : Fin n,
      MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2 volume) (h : E) :
    aKO hε h * (∫ x, (f (x - h) - f x) ^ 2) ≤
      aKO hε h * (ε ^ 2 * aIA f) := by
  by_cases hz : aKO hε h = 0
  · simp only [hz, zero_mul, le_refl]
  · apply mul_le_mul_of_nonneg_left _ (d57 hε h)
    exact (adWO hf aCX jU h).trans
      (mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (norm_nonneg h) hε.le).mpr (h5A hε hz))
        (adWN f))
theorem r7l (hε : 0 < ε) {f : E → ℝ}
    (hf : Ql ℝ 1 f) (aCX : MemLp f 2 volume)
    (jU : ∀ i : Fin n,
      MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2 volume) :
    Integrable (fun p : E × E => aKO hε p.1 * (f (p.2 - p.1) - f p.2) ^ 2)
      (volume.prod volume) := by
  have hc : Qr
      (fun p : E × E => aKO hε p.1 * (f (p.2 - p.1) - f p.2) ^ 2) :=
    ((fJg hε).comp continuous_fst).mul
      (((hf.continuous.comp (continuous_snd.sub continuous_fst)).sub
        (hf.continuous.comp continuous_snd)).pow 2)
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  constructor
  · apply Eventually.of_forall
    intro h
    have hd := (aCX.comp_measurePreserving
      (measurePreserving_add_right volume (-h))).sub aCX
    simpa only [Function.comp_apply, Pi.sub_apply, sub_eq_add_neg] using
      hd.integrable_sq.const_mul (aKO hε h)
  · apply ((d58 (n := n) hε).mul_const
      (ε ^ 2 * aIA f)).mono' hc.aestronglyMeasurable.norm.integral_prod_right'
    apply Eventually.of_forall
    intro h
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs,
      abs_of_nonneg (d57 hε h), integral_const_mul]
    exact r7k hε hf aCX jU h
theorem r7f (hε : 0 < ε) {f : E → ℝ}
    (hf : Ql ℝ 1 f) (aCX : MemLp f 2 volume)
    (jU : ∀ i : Fin n,
      MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2 volume) :
    Integrable (fun x => (aW5 hε (aCX.toLp f) x - f x) ^ 2) volume := by
  apply (r7l hε hf aCX jU).integral_prod_right.mono'
    (((o6u hε (aCX.toLp f)).sub hf.continuous).pow 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖(aW5 hε (aCX.toLp f) x - f x) ^ 2‖ ≤
    ∫ h, aKO hε h * (f (x - h) - f x) ^ 2
  rw [Real.norm_eq_abs, abs_pow, sq_abs]
  exact r7h hε hf.continuous aCX x
theorem adWH (hε : 0 < ε) {f : E → ℝ}
    (hf : Ql ℝ 1 f) (aCX : MemLp f 2 volume)
    (jU : ∀ i : Fin n,
      MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2 volume) :
    (∫ x, (aW5 hε (aCX.toLp f) x - f x) ^ 2) ≤ ε ^ 2 * aIA f := by
  have hi := r7l hε hf aCX jU
  calc
    _ ≤ ∫ x, ∫ h, aKO hε h * (f (x - h) - f x) ^ 2 :=
      integral_mono (r7f hε hf aCX jU)
        hi.integral_prod_right (r7h hε hf.continuous aCX)
    _ = ∫ h, ∫ x, aKO hε h * (f (x - h) - f x) ^ 2 :=
      (integral_integral_swap hi).symm
    _ ≤ ∫ h, aKO hε h * (ε ^ 2 * aIA f) := by
      apply integral_mono hi.integral_prod_left ((d58 hε).mul_const _)
      intro h
      change (∫ x, aKO hε h * (f (x - h) - f x) ^ 2) ≤
        aKO hε h * (ε ^ 2 * aIA f)
      rw [integral_const_mul]
      exact r7k hε hf aCX jU h
    _ = _ := by rw [integral_mul_const, eMf, one_mul]
end PoincareMT.b99
end
end
section
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
namespace PoincareMT.amv
variable {iota : Type*} [Countable iota] {T : ℝ}
abbrev bLr (iota : Type*) (T : ℝ) := C(Icc (0 : ℝ) T, State iota)
def bMg (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : bLr iota T where
  toFun t := aD0 lambda F t
  continuous_toFun := (grX hT (Lp.memLp F) lambda).domRestrict
def tracePath (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : bLr iota T where
  toFun t := g3h.traceState lambda F t
  continuous_toFun :=
    (g3h.adZt hT (Lp.memLp F) lambda).domRestrict
@[simp] theorem o8u (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) (t : Icc (0 : ℝ) T) :
    bMg hT lambda F t = aD0 lambda F t := rfl
theorem g3k (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) (t : Icc (0 : ℝ) T) (i : iota) :
    tracePath hT lambda F t i = Real.sqrt (lambda i) * bMg hT lambda F t i := by
  change g3h.traceState lambda F t i =
    Real.sqrt (lambda i) * aD0 lambda F t i
  rw [g3h.i9u (Lp.memLp F) lambda t.property,
    e7j (Lp.memLp F) lambda t.property]
  rfl
theorem nzB (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F G : aiB iota T) :
    bMg hT lambda (F + G) = bMg hT lambda F + bMg hT lambda G := by
  apply ContinuousMap.ext
  intro t
  change aD0 lambda (F + G : aiB iota T) t =
    aD0 lambda F t + aD0 lambda G t
  calc
    _ = aD0 lambda (fun s => F s + G s) t :=
      nzC (Lp.memLp (F + G)) ((Lp.memLp F).add (Lp.memLp G))
        lambda (Lp.coeFn_add F G) t.property
    _ = _ := r8j (Lp.memLp F) (Lp.memLp G) lambda t.property
theorem nzD (hT : 0 ≤ T) (lambda : iota → NNReal)
    (a : ℝ) (F : aiB iota T) :
    bMg hT lambda (a • F) = a • bMg hT lambda F := by
  apply ContinuousMap.ext
  intro t
  change aD0 lambda (a • F : aiB iota T) t = a • aD0 lambda F t
  calc
    _ = aD0 lambda (fun s => a • F s) t :=
      nzC (Lp.memLp (a • F)) ((Lp.memLp F).const_smul a)
        lambda (Lp.coeFn_smul a F) t.property
    _ = _ := r8k (Lp.memLp F) lambda a t.property
theorem adZX (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F G : aiB iota T) :
    tracePath hT lambda (F + G) = tracePath hT lambda F + tracePath hT lambda G := by
  apply ContinuousMap.ext
  intro t
  apply lp.ext
  funext i
  change tracePath hT lambda (F + G) t i =
    tracePath hT lambda F t i + tracePath hT lambda G t i
  rw [g3k, g3k, g3k,
    nzB]
  change Real.sqrt (lambda i) * (bMg hT lambda F t i + bMg hT lambda G t i) = _
  ring
theorem adZY (hT : 0 ≤ T) (lambda : iota → NNReal)
    (a : ℝ) (F : aiB iota T) :
    tracePath hT lambda (a • F) = a • tracePath hT lambda F := by
  apply ContinuousMap.ext
  intro t
  apply lp.ext
  funext i
  change tracePath hT lambda (a • F) t i = a * tracePath hT lambda F t i
  rw [g3k, g3k, nzD]
  change Real.sqrt (lambda i) * (a * bMg hT lambda F t i) = _
  ring
theorem r8l (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : ‖bMg hT lambda F‖ ≤ Real.sqrt T * ‖F‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr
  intro t
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  calc
    _ ≤ t.val * ∫ s, ‖F s‖ ^ 2 ∂aeL T :=
      r8i (Lp.memLp F) lambda t.property
    _ ≤ T * ‖F‖ ^ 2 := by
      rw [← fc1]
      exact mul_le_mul_of_nonneg_right t.property.2 (sq_nonneg _)
    _ = _ := by rw [mul_pow, Real.sq_sqrt hT]
theorem r8m (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : ‖tracePath hT lambda F‖ ≤ ‖F‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [fc1]
  exact g3h.adZr (Lp.memLp F) lambda t.property
def adZZ (hT : 0 ≤ T) (lambda : iota → NNReal) :
    aiB iota T →ₗ[ℝ] bLr iota T where
  toFun := bMg hT lambda
  map_add' := nzB hT lambda
  map_smul' := nzD hT lambda
def adZ0 (hT : 0 ≤ T) (lambda : iota → NNReal) :
    aiB iota T →ₗ[ℝ] bLr iota T where
  toFun := tracePath hT lambda
  map_add' := adZX hT lambda
  map_smul' := adZY hT lambda
def jIa (hT : 0 ≤ T) (lambda : iota → NNReal) :
    aiB iota T →L[ℝ] bLr iota T :=
  (adZZ hT lambda).mkContinuous (Real.sqrt T)
    (fun F => by
      change ‖bMg hT lambda F‖ ≤ Real.sqrt T * ‖F‖
      exact r8l hT lambda F)
def o8X (hT : 0 ≤ T) (lambda : iota → NNReal) :
    aiB iota T →L[ℝ] bLr iota T :=
  (adZ0 hT lambda).mkContinuous 1
    (fun F => by
      change ‖tracePath hT lambda F‖ ≤ 1 * ‖F‖
      simpa only [one_mul] using r8m hT lambda F)
@[simp] theorem afFK (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : jIa hT lambda F = bMg hT lambda F := rfl
@[simp] theorem afFL (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : o8X hT lambda F = tracePath hT lambda F := rfl
end PoincareMT.amv
end
end
section
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
namespace PoincareMT.r7c
open bOV (ahl)
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
def extension (K : Set E) (f : K →ᵇ ℝ) : E → ℝ :=
  Function.extend Subtype.val f (fun _ => 0)
theorem kAQ (K : Set E) (f : K →ᵇ ℝ) {x : E} (hx : x ∈ K) :
    extension K f x = f ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply f (fun _ => 0) ⟨x, hx⟩
theorem kAR (K : Set E) (f : K →ᵇ ℝ) {x : E} (hx : x ∉ K) :
    extension K f x = 0 := by
  apply Function.extend_apply'
  rintro ⟨y, hy⟩
  exact hx (hy ▸ y.property)
theorem adYh {K : Set E} (hK : MeasurableSet K) (f : K →ᵇ ℝ) :
    Measurable (extension K f) :=
  (MeasurableEmbedding.subtype_coe hK).measurable_extend f.continuous.measurable measurable_const
theorem r7I (K : Set E) (f : K →ᵇ ℝ) (x : E) :
    ‖extension K f x‖ ≤ ‖K.indicator (fun _ => ‖f‖) x‖ := by
  by_cases hx : x ∈ K
  · rw [kAQ K f hx, indicator_of_mem hx]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg f)] using
      f.norm_coe_le_norm ⟨x, hx⟩
  · rw [kAR K f hx, indicator_of_notMem hx]
theorem r7J {K : Set E} (hK : Qg K) (f : K →ᵇ ℝ) :
    MemLp (extension K f) 2 volume := by
  have hi := memLp_indicator_const (μ := (volume : Measure E)) 2
    hK.isClosed.measurableSet ‖f‖ (Or.inr hK.measure_ne_top)
  exact hi.of_le (adYh hK.isClosed.measurableSet f).aestronglyMeasurable
    (Eventually.of_forall (r7I K f))
def dwc {K : Set E} (hK : Qg K) (f : K →ᵇ ℝ) : ahl n :=
  (r7J hK f).toLp (extension K f)
theorem r7e {K : Set E} (hK : Qg K) (f : K →ᵇ ℝ) :
    dwc hK f =ᵐ[volume] extension K f :=
  (r7J hK f).coeFn_toLp
theorem adYi {K : Set E} (hK : Qg K) (f : K →ᵇ ℝ) :
    ‖dwc hK f‖ ≤ (volume.real K) ^ (1 / (2 : ℝ)) * ‖f‖ := by
  have hnorm : ‖dwc hK f‖ ≤
      ‖indicatorConstLp (μ := (volume : Measure E)) 2 hK.isClosed.measurableSet
        hK.measure_ne_top ‖f‖‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [r7e hK f,
      indicatorConstLp_coeFn (μ := (volume : Measure E)) (p := 2)
        (hs := hK.isClosed.measurableSet) (hμs := hK.measure_ne_top) (c := ‖f‖)]
        with x hfx hix
    rw [hfx, hix]
    exact r7I K f x
  calc
    _ ≤ _ := hnorm
    _ = _ := by
      rw [norm_indicatorConstLp (by norm_num : (2 : ENNReal) ≠ 0)
        (by norm_num : (2 : ENNReal) ≠ ∞)]
      simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg f), ENNReal.toReal_ofNat]
      ring
theorem adYj (K : Set E) (f g : K →ᵇ ℝ) :
    extension K (f + g) = extension K f + extension K g := by
  funext x
  by_cases hx : x ∈ K
  · simp only [Pi.add_apply, kAQ K _ hx, BoundedContinuousFunction.add_apply]
  · simp only [Pi.add_apply, kAR K _ hx, add_zero]
theorem adYk (K : Set E) (a : ℝ) (f : K →ᵇ ℝ) :
    extension K (a • f) = a • extension K f := by
  funext x
  by_cases hx : x ∈ K
  · simp only [Pi.smul_apply, kAQ K _ hx, BoundedContinuousFunction.smul_apply]
  · simp only [Pi.smul_apply, kAR K _ hx, smul_zero]
theorem adYl {K : Set E} (hK : Qg K) (f g : K →ᵇ ℝ) :
    dwc hK (f + g) = dwc hK f + dwc hK g := by
  unfold dwc
  rw [← MemLp.toLp_add]
  apply MemLp.toLp_congr
  exact Eventually.of_forall (fun x => congrFun (adYj K f g) x)
theorem adYm {K : Set E} (hK : Qg K) (a : ℝ) (f : K →ᵇ ℝ) :
    dwc hK (a • f) = a • dwc hK f := by
  unfold dwc
  rw [← MemLp.toLp_const_smul]
  apply MemLp.toLp_congr
  exact Eventually.of_forall (fun x => congrFun (adYk K a f) x)
def adYn {K : Set E} (hK : Qg K) : (K →ᵇ ℝ) →ₗ[ℝ] ahl n where
  toFun := dwc hK
  map_add' := adYl hK
  map_smul' := adYm hK
def kAP {K : Set E} (hK : Qg K) : (K →ᵇ ℝ) →L[ℝ] ahl n :=
  (adYn hK).mkContinuous ((volume.real K) ^ (1 / (2 : ℝ)))
    (fun f => by
      change ‖dwc hK f‖ ≤ (volume.real K) ^ (1 / (2 : ℝ)) * ‖f‖
      exact adYi hK f)
@[simp] theorem afFD {K : Set E} (hK : IsCompact K) (f : K →ᵇ ℝ) :
    kAP hK f = dwc hK f := rfl
variable {H : Type*} [Qo H] [InnerProductSpace ℝ H]
theorem adWE {K : Set E} (hK : Qg K)
    [CompactSpace K] (k : C(K, H)) :
    IsCompactOperator ((kAP hK).comp (g29.i9f k)) :=
  (g29.adYo k).clm_comp (kAP hK)
end PoincareMT.r7c
end
end
section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff
namespace Poincare.acI
theorem n7n
    (n : ℕ) (hn : 1 ≤ n) {r lam Λ H : ℝ}
    (hr : 0 < r) (aq3 : 0 < lam) (cY2 : lam ≤ Λ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : Qa ℝ (Fin n) →
          Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)),
        Qf ℝ ∞ a (Metric.ball 0 (r * 2)) →
        (∀ x ∈ Metric.ball 0 (r * 2), ∀ v w,
          inner ℝ (a x v) w = inner ℝ v (a x w)) →
        (∀ x ∈ Metric.ball 0 (r * 2), ∀ v,
          lam * ‖v‖ ^ 2 ≤ inner ℝ v (a x v) ∧
          inner ℝ v (a x v) ≤ Λ * ‖v‖ ^ 2) →
        (∀ x ∈ Metric.ball 0 (r * 2), ∀ y ∈ Metric.ball 0 (r * 2),
          ‖a x - a y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ)) →
        ∀ B : ℝ, 0 ≤ B → ∀ f : Qa ℝ (Fin n) × ℝ → ℝ,
          Qf ℝ ∞ f (Metric.ball 0 (r * 2) ×ˢ Ioo 0 2) →
          (∀ x ∈ Metric.ball 0 (r * 2), ∀ t ∈ Ioc (0 : ℝ) 1,
            Qj (fun s ↦ f (x, s))
              (∑ i, ∑ j, inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
                (a x (EuclideanSpace.basisFun (Fin n) ℝ j)) *
                fderiv ℝ (fderiv ℝ (fun z ↦ f (z, t))) x
                  (EuclideanSpace.basisFun (Fin n) ℝ i)
                  (EuclideanSpace.basisFun (Fin n) ℝ j)) t) →
          (∀ x ∈ Metric.ball 0 (r * 2), ∀ t ∈ Ioc (0 : ℝ) 1, |f (x, t)| ≤ B) →
          ‖fderiv ℝ (fderiv ℝ (fun z ↦ f (z, 1))) 0‖ ≤ C * B := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  obtain ⟨C, hC, aWf⟩ := Interior.n7s
    n hn (lam / r ^ 2) (Λ / r ^ 2) (H * r ^ (1 / 2 : ℝ) / r ^ 2)
    (div_pos aq3 hr2) (div_le_div_of_nonneg_right cY2 hr2.le) (by positivity)
  refine ⟨C / r ^ 2, div_pos hC hr2, ?_⟩
  intro a ha hsymm hell aru B hB f hf alz hvalue
  let ar := fun x ↦ (r ^ 2)⁻¹ • a (r • x)
  have har : Qf ℝ ∞ ar (Metric.ball 0 2) :=
    (ha.comp (contDiffOn_id.const_smul r) (fun x hx ↦ fAy x hr hx)).const_smul _
  have hars : ∀ x ∈ Metric.ball 0 2, ∀ v w,
      inner ℝ (ar x v) w = inner ℝ v (ar x w) := by
    intro x hx v w
    simp only [ar, smul_apply, real_inner_smul_left,
      real_inner_smul_right, hsymm _ (fAy x hr hx)]
  have hare : ∀ x ∈ Metric.ball 0 2, ∀ v,
      (lam / r ^ 2) * ‖v‖ ^ 2 ≤ inner ℝ v (ar x v) ∧
      inner ℝ v (ar x v) ≤ (Λ / r ^ 2) * ‖v‖ ^ 2 := by
    intro x hx v
    have hv := hell _ (fAy x hr hx) v
    constructor
    · simpa [ar, real_inner_smul_right, div_eq_mul_inv, mul_assoc, mul_comm,
        mul_left_comm] using mul_le_mul_of_nonneg_left hv.1 (inv_nonneg.mpr hr2.le)
    · simpa [ar, real_inner_smul_right, div_eq_mul_inv, mul_assoc, mul_comm,
        mul_left_comm] using mul_le_mul_of_nonneg_left hv.2 (inv_nonneg.mpr hr2.le)
  have harh : ∀ x ∈ Metric.ball 0 2, ∀ y ∈ Metric.ball 0 2,
      ‖ar x - ar y‖ ≤ (H * r ^ (1 / 2 : ℝ) / r ^ 2) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    intro x hx y hy
    have h := mul_le_mul_of_nonneg_left
      (aru _ (fAy x hr hx) _ (fAy y hr hy))
      (inv_nonneg.mpr hr2.le)
    simpa [ar, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      abs_of_nonneg (inv_nonneg.mpr hr2.le), Real.mul_rpow hr.le (norm_nonneg _),
      div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  let fr := fun z : Qa ℝ (Fin n) × ℝ ↦ f (r • z.1, z.2)
  have hfr : Qf ℝ ∞ fr (Metric.ball 0 2 ×ˢ Ioo 0 2) :=
    hf.comp ((contDiffOn_fst.const_smul r).prodMk contDiffOn_snd)
      (fun z hz ↦ ⟨fAy z.1 hr hz.1, hz.2⟩)
  have hfre : ∀ x ∈ Metric.ball 0 2, ∀ t ∈ Ioc (0 : ℝ) 1,
      Qj (fun s ↦ fr (x, s))
        (∑ i, ∑ j, inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
          (ar x (EuclideanSpace.basisFun (Fin n) ℝ j)) *
          fderiv ℝ (fderiv ℝ (fun z ↦ fr (z, t))) x
            (EuclideanSpace.basisFun (Fin n) ℝ i)
            (EuclideanSpace.basisFun (Fin n) ℝ j)) t := by
    intro x hx t ht
    have h := adTT (fun z t ↦ f (z, t))
      (fun z i j ↦ inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (a z (EuclideanSpace.basisFun (Fin n) ℝ j))) hr.ne' x
      (alz _ (fAy x hr hx) t ht)
    simpa only [fr, ar, smul_apply, real_inner_smul_right, div_eq_mul_inv,
      mul_comm (r ^ 2)⁻¹] using h
  have hb := aWf ar har hars hare harh B hB fr hfr hfre
    (fun x hx t ht ↦ hvalue _ (fAy x hr hx) t ht)
  have hbop : ‖fderiv ℝ (fderiv ℝ (fun z ↦ fr (z, 1))) 0‖ ≤ C * B :=
    ContinuousLinearMap.opNorm_le_bound₂ _ (mul_nonneg hC.le hB) (by
      intro v w
      simpa only [Real.norm_eq_abs] using hb v w)
  have h := adTS (fun z ↦ f (z, 1)) hr hbop
  simpa only [div_mul_eq_mul_div] using h
end Poincare.acI
end
section
set_option autoImplicit true
open Set MeasureTheory Filter Metric
open Poincare.Analysis.Convolution
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Canonical
local instance {n : ℕ} : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
theorem ad4f
    {n : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {C : Coefficients n} (hC : C.bv3 Set.univ)
    (cFD : ∀ i j, Qh (C.principal i j))
    (c6z : ∀ i, Qh (C.drift i))
    (c6A : Qh C.zeroth)
    {u f : l9 n → ℝ} (hu : MemLp u 2 volume) (hf : MemLp f 2 volume)
    {g : Fin n → l9 n → ℝ} (hg : ∀ i, MemLp (g i) 2 volume)
    (ayH : ∀ φ : l9 n → ℝ, Ql ℝ ∞ φ → Qh φ →
      tsupport φ ⊆ U → (∫ y, u y * C.adjoint φ y) = ∫ y, φ y * f y)
    (aaj : ∀ i (φ : l9 n → ℝ), Ql ℝ ∞ φ →
      Qh φ → tsupport φ ⊆ U →
      (∫ y in U, φ y * g i y) = -(∫ y in U, wW i φ y * u y))
    {z : l9 n} (hz : z ∈ U) {κ : ℝ} (hκ : 0 < κ)
    (aZT : ∀ ξ : Euclid n, κ * ‖ξ‖ ^ 2 ≤
      ∑ i, ∑ j, C.principal i j z * ξ i * ξ j) :
    ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ U ∧
      ∃ (T : l9 n → ℝ) (H : Fin n → Fin n → l9 n → ℝ),
        MemLp T 2 volume ∧ (∀ i j, MemLp (H i j) 2 volume) ∧
        (∀ i (φ : l9 n → ℝ), Ql ℝ ∞ φ → Qh φ →
          tsupport φ ⊆ ball z r →
          (∫ y in ball z r, φ y * g i y) =
            -(∫ y in ball z r, wW i φ y * u y)) ∧
        (∀ φ : l9 n → ℝ, Ql ℝ ∞ φ → Qh φ →
          tsupport φ ⊆ ball z r →
          (∫ y in ball z r, φ y * T y) =
            -(∫ y in ball z r, ait φ y * u y)) ∧
        (∀ i j (φ : l9 n → ℝ), Ql ℝ ∞ φ → Qh φ →
          tsupport φ ⊆ ball z r →
          (∫ y in ball z r, φ y * H i j y) =
            -(∫ y in ball z r, wW i φ y * g j y)) := by
  let ρb : ContDiffBump (0 : l9 n) :=
    { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let ρ : l9 n → ℝ := ρb.normed volume
  have hρ : Ql ℝ ∞ ρ := ρb.contDiff_normed
  have hρc : Qh ρ := ρb.hasCompactSupport_normed
  have al5 : (∫ y, ρ y) = 1 := ρb.integral_normed
  obtain ⟨s, hs, hsU, ε, B, hε, hB, zQ⟩ :=
    ad31 hU hC cFD c6z c6A
      hu hf hg ayH aaj hz hκ aZT hρ hρc
  obtain ⟨δ, hδ, hsupport⟩ := i9R
    (isCompact_closedBall z s) hU hsU hρc
  let r : ℕ → ℝ := fun m => min ε δ / ((m : ℝ) + 1)
  have hr (m : ℕ) : 0 < r m := by dsimp only [r]; positivity
  have azm (m : ℕ) : r m ≤ min ε δ :=
    div_le_self (lt_min hε hδ).le (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
  have bOW : Tendsto r atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := min ε δ)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [r, div_eq_mul_inv, one_mul, mul_zero] using ht
  have hη (m : ℕ) : Ql ℝ ∞ (aqB ρ (r m)) :=
    contDiff_const.mul (hρ.comp (contDiff_id.const_smul (r m)⁻¹))
  have hηc (m : ℕ) : Qh (aqB ρ (r m)) :=
    (hρc.comp_homeomorph
      (Homeomorph.smul (Units.mk0 (r m)⁻¹ (inv_ne_zero (hr m).ne')))).mul_left
  have fO (m : ℕ) (j : Fin n) :
      EqOn (wW j (aBP u ρ (r m)))
        (aBP (g j) ρ (r m)) (ball z s) := by
    intro y hy
    exact i9T hU
      ((hu.locallyIntegrable (by norm_num)).locallyIntegrableOn U)
      (((hg j).locallyIntegrable (by norm_num)).locallyIntegrableOn U)
      (aaj j) (hη m) (hηc m)
      (hsupport (r m) (hr m) ((azm m).trans (min_le_right _ _))
        y (ball_subset_closedBall hy))
  have kJ (m : ℕ) (i j : Fin n) {y : l9 n} (hy : y ∈ ball z s) :
      wW i (aBP (g j) ρ (r m)) y =
        akD i j (aBP u ρ (r m)) y := by
    exact congrArg (fun A : l9 n →L[ℝ] ℝ => A (ajA i))
      ((fO m j).eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)).fderiv_eq.symm
  have hdm (m : ℕ) (i j : Fin n) :
      MemLp (wW i (aBP (g j) ρ (r m))) 2 volume :=
    r9K (hg j) hρ hρc (hr m) (ajA i)
  have hrow (j : Fin n) (m : ℕ) :
      (∫ y in ball z s, ∑ i, (wW i (aBP (g j) ρ (r m)) y) ^ 2) ≤ B := by
    have hi := integrable_finsetSum Finset.univ
      (fun i _ => integrable_finsetSum Finset.univ (fun j _ => (hdm m i j).integrable_sq))
    have hrw := integrable_finsetSum Finset.univ (fun i _ => (hdm m i j).integrable_sq)
    have hb := integral_mono (μ := volume.restrict (ball z s))
      hrw.integrableOn hi.integrableOn (fun y =>
      Finset.sum_le_sum (fun i _ => Finset.single_le_sum
        (fun k _ => sq_nonneg (wW i (aBP (g k) ρ (r m)) y))
        (Finset.mem_univ j)))
    have he : (∫ y in ball z s, ∑ i, ∑ j,
        (wW i (aBP (g j) ρ (r m)) y) ^ 2) =
        ∫ y in ball z s, ∑ i, ∑ j, (akD i j (aBP u ρ (r m)) y) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      simp_rw [kJ m _ _ hy]
    rw [he] at hb
    have hB' := zQ (r m) (hr m) ((azm m).trans (min_le_left _ _))
    have ht : 0 ≤ ∫ y in ball z s, (ait (aBP u ρ (r m)) y) ^ 2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    linarith
  have htime (m : ℕ) : (∫ y in ball z s,
      ∑ _ : Unit, (fderiv ℝ (aBP u ρ (r m)) y (0, 1)) ^ 2) ≤ B := by
    have he := zQ (r m) (hr m) ((azm m).trans (min_le_left _ _))
    have hh : 0 ≤ ∫ y in ball z s,
        ∑ i, ∑ j, (akD i j (aBP u ρ (r m)) y) ^ 2 :=
      integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    have ht : (∫ y in ball z s, (ait (aBP u ρ (r m)) y) ^ 2) ≤ B := by
      linarith only [he, hh]
    simpa only [Fintype.sum_unique, ait] using ht
  obtain ⟨T₀, ad4g, dlR⟩ := r9L
    isOpen_ball hu hρ hρc al5 hr bOW (fun _ : Unit => (0, 1)) htime
  have hW (j : Fin n) : ∃ W : Fin n → Lp ℝ 2 (volume.restrict (ball z s)),
      (∀ i (φ : l9 n → ℝ), Ql ℝ ∞ φ → Qh φ →
        tsupport φ ⊆ ball z s → (∫ y in ball z s, φ y • W i y) =
          -(∫ y in ball z s, wW i φ y • g j y)) ∧ (∑ i, ‖W i‖ ^ 2) ≤ B := by
    exact r9L isOpen_ball (hg j)
      hρ hρc al5 hr bOW ajA (hrow j)
  choose W hWd hWb using hW
  let T : l9 n → ℝ := (ball z s).indicator (fun y => T₀ () y)
  let H : Fin n → Fin n → l9 n → ℝ :=
    fun i j => (ball z s).indicator (fun y => W j i y)
  have hTm : MemLp T 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball).mpr (Lp.memLp (T₀ ()))
  have hHm (i j : Fin n) : MemLp (H i j) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball).mpr (Lp.memLp (W j i))
  refine ⟨s, hs, hsU, T, H, hTm, hHm, ?_, ?_, ?_⟩
  · intro i φ hφ hφc hφs
    have hpair {ψ : l9 n → ℝ} (hψ : tsupport ψ ⊆ ball z s)
        (a : l9 n → ℝ) :
        (∫ y in ball z s, ψ y * a y) = ∫ y in U, ψ y * a y := by
      calc
        _ = ∫ y, ψ y * a y := setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hψ h)), zero_mul])
        _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun y hy => by
            rw [image_eq_zero_of_notMem_tsupport
              (fun h => hy (hsU (ball_subset_closedBall (hψ h)))), zero_mul])).symm
    rw [hpair hφs, hpair (ψ := wW i φ)
      ((tsupport_fderiv_apply_subset ℝ (ajA i)).trans hφs)]
    exact aaj i φ hφ hφc (hφs.trans (ball_subset_closedBall.trans hsU))
  · intro φ hφ hφc hφs
    calc
      (∫ y in ball z s, φ y * T y) = ∫ y in ball z s, φ y * T₀ () y := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        rw [show T y = T₀ () y from indicator_of_mem hy _]
      _ = _ := by simpa only [smul_eq_mul, ait] using ad4g () φ hφ hφc hφs
  · intro i j φ hφ hφc hφs
    calc
      (∫ y in ball z s, φ y * H i j y) = ∫ y in ball z s, φ y * W j i y := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        rw [show H i j y = W j i y from indicator_of_mem hy _]
      _ = _ := by simpa only [smul_eq_mul] using hWd j i φ hφ hφc hφs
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
def eF3 {n : ℕ} (i : Fin (n + 1)) : l9 n :=
  if h : i.val < n then ajA ⟨i.val, h⟩ else (0, 1)
@[simp] theorem ad4l {n : ℕ} (i : Fin n) :
    eF3 i.castSucc = ajA i := by
  simp only [eF3, Fin.val_castSucc, dif_pos i.isLt]
@[simp] theorem ad4k {n : ℕ} :
    eF3 (Fin.last n) = (0, 1) := by
  simp only [eF3, Fin.val_last, lt_self_iff_false, dite_false]
def g3w {n : ℕ} (U : Set (l9 n)) :
    ℕ → (l9 n → ℝ) → Prop
  | 0, u => MemLp u 2 (volume.restrict U)
  | k + 1, u => MemLp u 2 (volume.restrict U) ∧
      ∃ g : Fin (n + 1) → l9 n → ℝ,
        (∀ i, g3w U k (g i)) ∧
        ∀ i (φ : l9 n → ℝ), Ql ℝ ∞ φ → Qh φ →
          tsupport φ ⊆ U →
          (∫ y in U, φ y * g i y) =
            -(∫ y in U, fderiv ℝ φ y (eF3 i) * u y)
theorem g3w.memLp
    {n k : ℕ} {U : Set (l9 n)} {u : l9 n → ℝ}
    (hu : g3w U k u) : MemLp u 2 (volume.restrict U) := by
  cases k with
  | zero => exact hu
  | succ k => exact hu.1
theorem aVb.canonical
    {n k : ℕ} {U : Set (l9 n)} {u : l9 n → ℝ}
    (hu : aVb U k k u) (hU : IsOpen U) :
    g3w U k u := by
  induction k generalizing u with
  | zero => exact hu.memLp
  | succ k ih =>
    obtain ⟨g, hg, hgw⟩ := hu.nAr hU
    obtain ⟨hus, T, hT, hTw⟩ := hu
    let G (i : Fin (n + 1)) : l9 n → ℝ :=
      if h : i.val < n then g ⟨i.val, h⟩ else T
    refine ⟨hus.memLp, G, ?_, ?_⟩
    · intro i
      dsimp only [G]
      split_ifs with hi
      · exact ih (hg ⟨i.val, hi⟩).r9R
      · exact ih hT.r9Q
    · intro i φ hφ hφc hφU
      dsimp only [G, eF3]
      split_ifs with hi
      · exact hgw ⟨i.val, hi⟩ φ hφ hφc hφU
      · exact hTw φ hφ hφc hφU
end Poincare.Analysis.acI.aq7.Interior
end
end
section
set_option autoImplicit true
open Set MeasureTheory Metric
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Poincare.Analysis.acI.aq7.Canonical
theorem ad4U
    {n : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {C : Coefficients n} (hC : C.bv3 U)
    (aZT : C.elq U)
    {u : l9 n → ℝ} (hu : Qb u U)
    (hw : cg6 C u U) {z : l9 n} (hz : z ∈ U) :
    ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ U ∧
      ∃ g : Fin n → l9 n → ℝ,
        (∀ i, MemLp (g i) 2 volume) ∧ (∀ i, Qh (g i)) ∧
        ∀ i (φ : l9 n → ℝ), Ql ℝ ∞ φ → Qh φ →
          tsupport φ ⊆ ball z r →
          (∫ y in ball z r, φ y * g i y) =
            -(∫ y in ball z r, wW i φ y * u y) := by
  obtain ⟨r, hr, hclosed, _, V, aaj⟩ :=
    ad4V hU hC aZT hu hw hz
  let g : Fin n → l9 n → ℝ := fun i => (ball z r).indicator (fun y => V i y)
  have hgm (i : Fin n) : MemLp (g i) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball).mpr (Lp.memLp (V i))
  have hgc (i : Fin n) : Qh (g i) := by
    apply (isCompact_closedBall z r).of_isClosed_subset (isClosed_tsupport (g i))
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    by_contra hn
    have hyb : y ∉ ball z r := fun h => hn (ball_subset_closedBall h)
    exact hy (indicator_of_notMem hyb _)
  refine ⟨r, hr, hclosed, g, hgm, hgc, ?_⟩
  intro i φ hφ hφc hφs
  calc
    (∫ y in ball z r, φ y * g i y) = ∫ y in ball z r, φ y * V i y := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [show g i y = V i y from indicator_of_mem hy _]
    _ = _ := aaj i φ hφ hφc hφs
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
theorem ad4p
    {n m k : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {C : Coefficients n} (hC : C.bv3 Set.univ)
    (cFD : ∀ i j, Qh (C.principal i j))
    (c6z : ∀ i, Qh (C.drift i))
    (c6A : Qh C.zeroth)
    {u f : l9 n → ℝ}
    (hu : aVb U m (k + 2) u)
    (hf : aVb U m k f)
    (ayH : ∀ φ : l9 n → ℝ, Ql ℝ ∞ φ → Qh φ →
      tsupport φ ⊆ U → (∫ y, u y * C.adjoint φ y) = ∫ y, φ y * f y) :
    ∃ T : l9 n → ℝ, aVb U m k T ∧
      ∀ φ : l9 n → ℝ, Ql ℝ ∞ φ → Qh φ →
        tsupport φ ⊆ U →
        (∫ y in U, φ y * T y) = -(∫ y in U, ait φ y * u y) := by
  obtain ⟨g, hg, hgw⟩ := hu.nAr hU
  choose A hA hAw using fun j => (hg j).nAr hU
  let H (i j : Fin n) := A j i
  have hHJ (i j : Fin n) : aVb U m k (H i j) := hA j i
  let T (y : l9 n) : ℝ := f y +
    (∑ i, ∑ j, C.principal i j y * H i j y) -
    (∑ i, C.drift i y * g i y) - C.zeroth y * u y
  have aCM (i j : Fin n) : aVb U m k
      (fun y => C.principal i j y * H i j y) :=
    (hHJ i j).bVZ hU (contDiffOn_univ.mp (hC.1 i j)) (cFD i j)
  have bFa (i : Fin n) : aVb U m k
      (fun y => C.drift i y * g i y) :=
    (hg i).r9Q.bVZ hU (contDiffOn_univ.mp (hC.2.1 i)) (c6z i)
  have hzero : aVb U m k (fun y => C.zeroth y * u y) :=
    (hu.ad4q (by omega : k ≤ k + 2)).bVZ hU
      (contDiffOn_univ.mp hC.2.2) c6A
  have hT : aVb U m k T :=
    ((hf.add (aVb.sum Finset.univ
      (fun i _ => aVb.sum Finset.univ (fun j _ => aCM i j)))).sub
        (aVb.sum Finset.univ (fun i _ => bFa i))).sub hzero
  refine ⟨T, hT, ?_⟩
  intro φ hφ hφc hφU
  have hCU : C.bv3 U :=
    ⟨fun i j => (hC.1 i j).mono (subset_univ U),
      fun i => (hC.2.1 i).mono (subset_univ U), hC.2.2.mono (subset_univ U)⟩
  exact ad4r hU hCU hu.locallyIntegrableOn hf.locallyIntegrableOn
    (fun i => (hg i).locallyIntegrableOn) (fun i j => (hHJ i j).locallyIntegrableOn)
    ayH hgw (fun i j => hAw j i) hφ hφc hφU
theorem ad4i
    {n m k : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {C : Coefficients n} (hC : C.bv3 Set.univ)
    (cFD : ∀ i j, Qh (C.principal i j))
    (c6z : ∀ i, Qh (C.drift i))
    (c6A : Qh C.zeroth)
    {u : l9 n → ℝ} (hu : aOS U (k + 2 * m) u)
    (ayH : ∀ φ : l9 n → ℝ, Ql ℝ ∞ φ → Qh φ →
      tsupport φ ⊆ U → (∫ y, u y * C.adjoint φ y) = 0) :
    aVb U m k u := by
  induction m generalizing k with
  | zero => simpa only [aVb, Nat.mul_zero, Nat.add_zero] using hu
  | succ m ih =>
    have hu' : aOS U ((k + 2) + 2 * m) u := by
      convert hu using 1 <;> omega
    have nAs : aVb U m (k + 2) u := ih hu'
    have ad4s (φ : l9 n → ℝ) (hφ : Ql ℝ ∞ φ)
        (hφc : Qh φ) (hφU : tsupport φ ⊆ U) :
        (∫ y, u y * C.adjoint φ y) = ∫ y, φ y * (0 : ℝ) := by
      simpa only [mul_zero, integral_zero] using ayH φ hφ hφc hφU
    obtain ⟨T, hT, hTw⟩ := ad4p
      hU hC cFD c6z c6A nAs (aVb.zero U m k) ad4s
    exact ⟨hu.of_le (by omega), T, hT, hTw⟩
end Poincare.Analysis.acI.aq7.Interior
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {m n : ℕ} {M : Type*} [Qe M]
  [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
def jwI (g : RiemannianMetric n M)
    (f : Qa ℝ (Fin m) → M) (x : Qa ℝ (Fin m)) :
    Qa ℝ (Fin m) →L[ℝ] Qa ℝ (Fin m) →L[ℝ] ℝ := by
  let : Qo (Qd (𝓡 n) (f x)) := by
    unfold TangentSpace
    infer_instance
  let : Qt ℝ (Qd (𝓡 n) (f x)) := by
    unfold TangentSpace
    infer_instance
  exact ContinuousLinearMap.bilinearComp (g.inner (f x))
    (mfderiv (𝓡 m) (𝓡 n) f x) (mfderiv (𝓡 m) (𝓡 n) f x)
theorem uAE (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin m) → M} {x : Qa ℝ (Fin m)}
    (hf : Qx (𝓡 m) (𝓡 n) ∞ f x) :
    Qs ℝ ∞ (jwI g f) x := by
  apply contMDiffAt_iff_contDiffAt.mp
  apply bkb
  intro v
  apply bkb
  intro w
  have hg := (g.contMDiff (f x)).comp x hf
  have h := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
    (RiemannianMetric.ceO hf v)
    (RiemannianMetric.ceO hf w)
  have hh := (Bundle.contMDiffAt_totalSpace.mp h).2
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.trivialization_apply] at hh
  convert! hh using 1
theorem oBU (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin m) → M} {S U : Set (Qa ℝ (Fin m))}
    (hS : IsClosed S) (hU : IsOpen U) (hSU : S ⊆ U)
    (hf : Qk (𝓡 m) (𝓡 n) ∞ f U)
    (hinj : ∀ x ∈ U, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) :
    ∃ (h : RiemannianMetric m (Qa ℝ (Fin m))) (_D : aO h),
      ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ∀ v w,
        h.inner y v w = g.inner (f y) (mfderiv (𝓡 m) (𝓡 n) f y v)
          (mfderiv (𝓡 m) (𝓡 n) f y w) := by
  have hB : Qf ℝ ∞ (jwI g f) U := by
    intro x hx
    exact (uAE g
      ((hf x hx).contMDiffAt (hU.mem_nhds hx))).contDiffWithinAt
  have hpos : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < jwI g f x v v := by
    intro x hx v hv
    have hAv : mfderiv (𝓡 m) (𝓡 n) f x v ≠ 0 := by
      intro hz
      exact hv ((hinj x hx) (by simpa using hz))
    exact g.pos (f x) _ hAv
  obtain ⟨h, D, heq⟩ := uAf hS hU hSU
    (jwI g f) hB
    (fun x _ v w => g.symm (f x) _ _) hpos
  refine ⟨h, D, ?_⟩
  intro x hx
  filter_upwards [heq x hx] with y hy
  intro v w
  exact congrArg (fun B => B v w) hy
end PoincareMT
end
end
section
noncomputable section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qe M]
  [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
  {E : Type*} [Qo E] [Qt ℝ E]
theorem uww (g : RiemannianMetric n M)
    {f : E → M} {K W : Set E} (hWK : W ⊆ K)
    (hf : Qk 𝓘(ℝ, E) (𝓡 n) 1 f K)
    (hi : Qk 𝓘(ℝ, E) (𝓡 n) ∞ f W) {x : E} (hx : x ∈ K) :
    let q := chartAt (Qa ℝ (Fin n)) (f x)
    let H := q ∘ f
    ∃ (gE : RiemannianMetric n (Qa ℝ (Fin n)))
      (_DE : aO gE) (O : Set E),
      IsOpen O ∧ x ∈ O ∧ MapsTo f (K ∩ O) q.source ∧
      Qf ℝ 1 H (K ∩ O) ∧ Qf ℝ ∞ H (W ∩ O) ∧
      ∀ z ∈ K ∩ O, gE.jd =ᶠ[𝓝 (H z)] g.c7 q.symm := by
  let q := chartAt (Qa ℝ (Fin n)) (f x)
  let H := q ∘ f
  obtain ⟨gE, DE, hE⟩ := fIT g (f x)
  have d7 : gE.jd =ᶠ[𝓝 (H x)] g.c7 q.symm := by
    have hE' : ∀ᶠ y in 𝓝 (H x), ∀ a b : Qa ℝ (Fin n),
        gE.inner y a b = g.inner (q.symm y)
          (mfderiv (𝓡 n) (𝓡 n) q.symm y a) (mfderiv (𝓡 n) (𝓡 n) q.symm y b) := by
      simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
        q, H, Function.comp_apply, id_eq] using hE
    filter_upwards [hE'] with y hy
    ext a b
    exact hy a b
  obtain ⟨V, asj, hVopen, hxV⟩ := mem_nhds_iff.mp d7
  have hsrc : f x ∈ q.source := mem_chart_source _ _
  have hq : Qx (𝓡 n) (𝓡 n) 1 q (f x) :=
    (contMDiffOn_chart (n := 1) _ hsrc).contMDiffAt (q.open_source.mem_nhds hsrc)
  have hHx : ContinuousWithinAt H K x :=
    (hq.comp_contMDiffWithinAt x (hf x hx)).continuousWithinAt
  have hsource : ∀ᶠ z in 𝓝[K] x, f z ∈ q.source :=
    (hf.continuousOn x hx) (q.open_source.mem_nhds hsrc)
  have htarget : ∀ᶠ z in 𝓝[K] x, H z ∈ V := hHx (hVopen.mem_nhds hxV)
  obtain ⟨T, hT, bfc⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hsource.and htarget)
  obtain ⟨O, hOT, hO, xQ⟩ := mem_nhds_iff.mp hT
  have hall (z : E) (hz : z ∈ K ∩ O) : f z ∈ q.source ∧ H z ∈ V :=
    bfc ⟨hOT hz.2, hz.1⟩
  have hmap : MapsTo f (K ∩ O) q.source := fun z hz => (hall z hz).1
  have uwx : MapsTo f (W ∩ O) q.source := fun z hz => hmap ⟨hWK hz.1, hz.2⟩
  refine ⟨gE, DE, O, hO, xQ, hmap,
    (contMDiffOn_chart.comp (hf.mono inter_subset_left) hmap).contDiffOn,
    (contMDiffOn_chart.comp (hi.mono inter_subset_left) uwx).contDiffOn, ?_⟩
  intro z hz
  exact mem_of_superset (hVopen.mem_nhds (hall z hz).2) asj
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Form" => Plane →L[ℝ] Plane →L[ℝ] ℝ
set_option maxHeartbeats 800000 in
theorem ukv
    (A : Plane → Form) (hA : Qr A) (hnonneg : ∀ x v, 0 ≤ A x v v)
    (delta : ℝ) (hdelta : 0 < delta) :
    ∃ q : RiemannianMetric 2 Plane, ∀ x v : Plane,
      A x v v + delta * ‖v‖ ^ 2 ≤ q.inner x v v ∧
      q.inner x v v ≤ A x v v + 2 * delta * ‖v‖ ^ 2 := by
  let : Qo Form := ContinuousLinearMap.toNormedAddCommGroup
  let : Qt ℝ Form := ContinuousLinearMap.toNormedSpace
  obtain ⟨B, hBs, umc, -⟩ := Continuous.exists_contDiff_approx
    (E := Plane) (F := Form) (f := A) (ε := fun _ => delta / 2)
    (⊤ : ℕ∞) hA continuous_const (fun _ => half_pos hdelta)
  let R : Form := innerSL ℝ
  let C : Plane → Form := fun x =>
    (1 / 2 : ℝ) • (B x + (B x).flip) + ((3 / 2 : ℝ) * delta) • R
  have umd : Ql ℝ ∞ (fun B : Form => B.flip) := by
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Form) (F := Form)
      (ContinuousLinearMap.flipₗᵢ ℝ Plane Plane ℝ).toContinuousLinearMap
  have aCw : Ql ℝ ∞ (fun x => (B x).flip) := umd.comp hBs
  have hCs : Ql ℝ ∞ C := by
    exact ((contDiff_const (c := (1 / 2 : ℝ))).smul (hBs.add aCw)).add
      (contDiff_const (c := ((3 / 2 : ℝ) * delta) • R))
  have fKo (x v w : Plane) : C x v w =
      (B x v w + B x w v) / 2 + (3 / 2 : ℝ) * delta * inner ℝ v w := by
    change (1 / 2 : ℝ) * (B x v w + B x w v) +
      ((3 / 2 : ℝ) * delta) * inner ℝ v w = _
    ring
  have ume (x v : Plane) : C x v v = B x v v + (3 / 2 : ℝ) * delta * ‖v‖ ^ 2 := by
    rw [fKo, real_inner_self_eq_norm_sq]
    ring
  have hbounds (x v : Plane) :
      A x v v + delta * ‖v‖ ^ 2 ≤ C x v v ∧
      C x v v ≤ A x v v + 2 * delta * ‖v‖ ^ 2 := by
    have zL := (B x - A x).le_opNorm₂ v v
    simp only [sub_apply, Real.norm_eq_abs] at zL
    have lZ : ‖B x - A x‖ ≤ delta / 2 := by
      simpa only [dist_eq_norm] using (umc x).le
    have hmul := mul_le_mul_of_nonneg_right lZ (sq_nonneg ‖v‖)
    have habs : |B x v v - A x v v| ≤ (delta / 2) * ‖v‖ ^ 2 := by
      nlinarith
    rw [ume]
    constructor <;> nlinarith [(abs_le.mp habs).1, (abs_le.mp habs).2]
  have hsymm (x v w : Plane) : C x v w = C x w v := by
    rw [fKo, fKo, real_inner_comm w v]
    ring
  have hpos (x v : Plane) (hv : v ≠ 0) : 0 < C x v v := by
    exact (add_pos_of_nonneg_of_pos (hnonneg x v)
      (mul_pos hdelta (sq_pos_of_pos (norm_pos_iff.mpr hv)))).trans_le (hbounds x v).1
  exact ⟨RiemannianMetric.cyF C hCs hsymm hpos, hbounds⟩
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Complex
open scoped Topology SchwartzMap ContDiff
namespace PoincareMT.amO
theorem tU0 {h : ℂ → ℂ} {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hh : MemLp h 2 volume)
    (hs : Function.support h ⊆ Metric.closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖h z‖ ≤ B) (φ : ℂ → ℂ)
    (hφd : Ql ℝ 1 φ) (hφ : Qh φ) :
    (∫ z, ahO φ z * av2 h z) = -∫ z, φ z * h z := by
  let u := hh.toLp h
  let D0 := u + bkn u
  let D1 := I • (bkn u - u)
  have h0 : (∫ z, φ z * D0 z) = -∫ z, fderiv ℝ φ z 1 * av2 h z :=
    (k2H hR hB hh hs hb φ hφd hφ).1
  have h1 : (∫ z, φ z * D1 z) = -∫ z, fderiv ℝ φ z I * av2 h z :=
    (k2H hR hB hh hs hb φ hφd hφ).2
  have jsq : MemLp φ 2 volume := hφd.continuous.memLp_of_hasCompactSupport hφ
  have hi0 : Integrable (fun z => φ z * D0 z) :=
    jsq.integrable_mul (Lp.memLp D0)
  have hi1 : Integrable (fun z => φ z * D1 z) :=
    jsq.integrable_mul (Lp.memLp D1)
  have hCi := jr5 hB hh.1 hs hb
  have hit (v : ℂ) : Integrable (fun z => fderiv ℝ φ z v * av2 h z) := by
    have hD : Qr (fun z => fderiv ℝ φ z v) :=
      (hφd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hD.mul hCi).integrable_of_hasCompactSupport (hφ.fderiv_apply ℝ v).mul_right
  have hsum : (∫ z, φ z * D0 z) + I * (∫ z, φ z * D1 z) =
      2 * ∫ z, φ z * h z := by
    rw [← integral_const_mul, ← integral_add hi0 (hi1.const_mul I), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u (bkn u),
      Lp.coeFn_smul I (bkn u - u), Lp.coeFn_sub (bkn u) u,
      hh.coeFn_toLp] with z ha hm hs hu
    dsimp only [D0, D1]
    rw [ha, hm, Pi.add_apply, Pi.smul_apply, hs, Pi.sub_apply, smul_eq_mul]
    change φ z * (u z + bkn u z) + I * (φ z * (I * (bkn u z - u z))) = _
    have hI := I_mul_I
    have huz : u z = h z := hu
    rw [huz]
    linear_combination (φ z * (bkn u z - h z)) * hI
  calc
    _ = (2 : ℂ)⁻¹ * ((∫ z, fderiv ℝ φ z 1 * av2 h z) +
        I * ∫ z, fderiv ℝ φ z I * av2 h z) := by
      simp only [ahO, bfo, smul_apply, add_apply, ContinuousLinearMap.apply_apply,
        smul_eq_mul]
      simp_rw [mul_assoc, add_mul, mul_assoc]
      rw [integral_const_mul, integral_add (hit 1) ((hit I).const_mul I), integral_const_mul]
    _ = -(2 : ℂ)⁻¹ * ((∫ z, φ z * D0 z) + I * ∫ z, φ z * D1 z) := by
      rw [h0, h1]
      ring
    _ = _ := by rw [hsum]; ring
end PoincareMT.amO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Topology ContDiff
namespace PoincareMT.amO
variable {E : Type*} [Qo E] [Qt ℂ E]
private theorem tUK {F : ℂ → E} {z0 z : ℂ}
    (hF : Qp ℝ F (z0 + z)) :
    ahO (fun w => F (z0 + w)) z = ahO F (z0 + z) := by
  have hd := hF.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).const_add z0)
  change Qz (fun w => F (z0 + w)) _ z at hd
  simp only [ahO, hd.fderiv, ContinuousLinearMap.comp_id]
variable [Jd E] [Nontrivial E]
theorem tUL
    {A : ℂ → E →L[ℂ] E} {F : ℂ → E} {s : Set ℂ}
    (hs : IsOpen s) (h0 : (0 : ℂ) ∈ s) (hA : Qf ℝ 1 A s)
    (hF : Qf ℝ 1 F s) (hFeq : ∀ z ∈ s, ahO F z = A z (F z))
    (hnot : ¬∀ᶠ z in 𝓝 0, F z = 0) :
    ∃ (n : ℕ) (G : ℂ → E), Qs ℝ 1 G 0 ∧ G 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, F z = z ^ n • G z := by
  obtain ⟨A0, R, B0, B1, δ, hR, hB0, hB1, hδ, hA0, hsupp, hval, hder, cQ, heq⟩ :=
    omO hs h0 hA
  have hP := omP hR hB0 hB1 hδ hA0 hsupp hval hder cQ
  obtain ⟨t, ht, htopen, h0t⟩ := _root_.mem_nhds_iff.mp heq
  have tUM (z : ℂ) (hz : z ∈ s ∩ t) : ahO F z = A0 z (F z) := by
    rw [ht hz.2]
    exact hFeq z hz.1
  simpa only [sub_zero] using tUN
    (hs.inter htopen) ⟨h0, h0t⟩ hP.1 hP.2.2.2 hP.2.1
      (hF.mono inter_subset_left) tUM hnot
theorem olg
    {A : ℂ → E →L[ℂ] E} {F : ℂ → E} {s : Set ℂ} {z0 : ℂ}
    (hs : IsOpen s) (hz0 : z0 ∈ s) (hA : Qf ℝ 1 A s)
    (hF : Qf ℝ 1 F s) (hFeq : ∀ z ∈ s, ahO F z = A z (F z))
    (hnot : ¬∀ᶠ z in 𝓝 z0, F z = 0) :
    ∃ (n : ℕ) (G : ℂ → E), Qs ℝ 1 G z0 ∧ G z0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 z0, F z = (z - z0) ^ n • G z := by
  let A' := fun z => A (z0 + z)
  let F' := fun z => F (z0 + z)
  let s' := (fun z => z0 + z) ⁻¹' s
  have hshift : Ql ℝ 1 (fun z : ℂ => z0 + z) := contDiff_const.add contDiff_id
  have hs' : IsOpen s' := hs.preimage hshift.continuous
  have h0 : (0 : ℂ) ∈ s' := by simpa only [s', mem_preimage, add_zero] using hz0
  have hA' : Qf ℝ 1 A' s' := hA.comp hshift.contDiffOn (fun _ hz => hz)
  have hF' : Qf ℝ 1 F' s' := hF.comp hshift.contDiffOn (fun _ hz => hz)
  have tUO (z : ℂ) (hz : z ∈ s') : ahO F' z = A' z (F' z) := by
    rw [tUK ((hF.contDiffAt (hs.mem_nhds hz)).differentiableAt one_ne_zero)]
    exact hFeq (z0 + z) hz
  have wL : Tendsto (fun z : ℂ => z - z0) (𝓝 z0) (𝓝 0) := by
    have hc : Qr (fun z : ℂ => z - z0) := continuous_id.sub continuous_const
    simpa only [sub_self] using hc.tendsto z0
  have hcancel (z : ℂ) : z0 + (z - z0) = z := by abel
  have cF2 : ¬∀ᶠ z in 𝓝 0, F' z = 0 := by
    intro hzero
    apply hnot
    filter_upwards [wL.eventually hzero] with z hz
    simpa only [F', hcancel] using hz
  obtain ⟨n, g, hg, hg0, xg⟩ :=
    tUL hs' h0 hA' hF' tUO cF2
  refine ⟨n, fun z => g (z - z0), ?_, ?_, ?_⟩
  · have hg' : ContDiffAt ℝ 1 g (z0 - z0) := by simpa only [sub_self] using hg
    have hc : Ql ℝ 1 (fun z : ℂ => z - z0) := contDiff_id.sub contDiff_const
    exact hg'.comp (f := fun z : ℂ => z - z0) z0 hc.contDiffAt
  · simpa only [sub_self] using hg0
  · filter_upwards [wL.eventually xg] with z hz
    simpa only [F', hcancel] using hz
end PoincareMT.amO
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qe M]
  [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
theorem h4B (g : RiemannianMetric n M)
    (f : aW → M) (z : aW) (c : ℝ)
    (abP : xZ g f z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    abV g f z = c := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdiag := congrArg (fun G : Matrix (Fin 2) (Fin 2) ℝ => G 0 0) abP
  have hc : 0 ≤ c := by
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
    rw [← hdiag]
    exact real_inner_self_nonneg (x :=
      mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
  have hdet : (xZ g f z).det = c ^ 2 := by
    simp only [abP, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  simp only [abV, hdet, max_eq_right (sq_nonneg c), Real.sqrt_sq hc]
variable {a b : ℝ} (F : bY n M (Icc a b))
theorem k2E
    (u : ℝ → aW → M) (t : ℝ) (z : aW) (c : ℝ)
    (abP : xZ (F.metric t) (u t) z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    fdC F u t z =
      ∑ i : Fin 2, (F.metric t).inner (u t z)
        (adf (F.connection t) (fun s => u s z)
          (fun s => mfderiv (𝓡 2) (𝓡 n) (u s) z
            (EuclideanSpace.basisFun (Fin 2) ℝ i)) t)
        (mfderiv (𝓡 2) (𝓡 n) (u t) z (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let e : Fin 2 → Qd (𝓡 n) (u t z) := fun i =>
    mfderiv (𝓡 2) (𝓡 n) (u t) z (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let A : Fin 2 → Qd (𝓡 n) (u t z) := fun i =>
    adf (F.connection t) (fun s => u s z)
      (fun s => mfderiv (𝓡 2) (𝓡 n) (u s) z
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) t
  let B : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
    (F.metric t).inner (u t z) (A i) (e j) + (F.metric t).inner (u t z) (e i) (A j)
  have hdet : (xZ (F.metric t) (u t) z).det = c ^ 2 := by
    simp only [abP, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hdensity := h4B (F.metric t) (u t) z c abP
  change (if (xZ (F.metric t) (u t) z).det = 0 then 0
    else (1 / 2 : ℝ) * Matrix.trace ((xZ (F.metric t) (u t) z)⁻¹ * B) *
      abV (F.metric t) (u t) z) = ∑ i, (F.metric t).inner (u t z) (A i) (e i)
  by_cases hc : c = 0
  · have he (i : Fin 2) : e i = 0 := by
      by_contra hne
      have hdiag := congrArg (fun G : Matrix (Fin 2) (Fin 2) ℝ => G i i) abP
      have hzero : (F.metric t).inner (u t z) (e i) (e i) = 0 := by
        simpa only [Matrix.smul_apply, hc, zero_smul, xZ, e] using hdiag
      exact ((F.metric t).pos (u t z) (e i) hne).ne' hzero
    simp only [hdet, hc, zero_pow two_ne_zero, if_true, he, map_zero,
      Finset.sum_const_zero]
  · let : Invertible c := invertibleOfNonzero hc
    have htrace : Matrix.trace B = 2 * ∑ i : Fin 2, (F.metric t).inner (u t z) (A i) (e i) := by
      have hsymm (i : Fin 2) :
          (F.metric t).inner (u t z) (e i) (A i) = (F.metric t).inner (u t z) (A i) (e i) :=
        real_inner_comm (A i) (e i)
      simp only [Matrix.trace, Fin.sum_univ_two]
      change B 0 0 + B 1 1 = 2 *
        ((F.metric t).inner (u t z) (A 0) (e 0) + (F.metric t).inner (u t z) (A 1) (e 1))
      dsimp only [B]
      rw [hsymm 0, hsymm 1]
      ring
    rw [if_neg (by rw [hdet]; exact pow_ne_zero 2 hc), hdensity, abP,
      Matrix.inv_smul (1 : Matrix (Fin 2) (Fin 2) ℝ) c (by simp),
      inv_one, smul_mul_assoc, Matrix.one_mul,
      Matrix.trace_smul, htrace, invOf_eq_inv, smul_eq_mul]
    field_simp
end PoincareMT
end
section
noncomputable section
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped ContDiff Manifold Bundle Topology
namespace PoincareMT.ak2
variable {E : Type*} [Qo E] [Qt ℝ E]
  {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
def awK (D : aO g)
    (F W : E → Qa ℝ (Fin n)) (x : E) (v : E) :
    Qa ℝ (Fin n) :=
  fderiv ℝ W x v + ajw D (F x) (fderiv ℝ F x v) (W x)
theorem d2S (D : aO g)
    {F V W : E → Qa ℝ (Fin n)} {x : E}
    (hF : Qp ℝ F x) (hV : Qp ℝ V x)
    (hW : Qp ℝ W x) (v : E) :
    fderiv ℝ (fun y => g.inner (F y) (V y) (W y)) x v =
      g.inner (F x) (awK D F V x v) (W x) +
        g.inner (F x) (V x) (awK D F W x v) := by
  have hG : Qp ℝ (fun y => g.jd (F y)) x :=
    ((g.afL (F x)).differentiableAt (by simp)).comp x hF
  change fderiv ℝ (fun y => g.jd (F y) (V y) (W y)) x v =
    g.jd (F x) (awK D F V x v) (W x) +
      g.jd (F x) (V x) (awK D F W x v)
  rw [fderiv_clm_apply (hG.clm_apply hV) hW, fderiv_clm_apply hG hV,
    fderiv_fun_comp x ((g.afL (F x)).differentiableAt
      (by simp)) hF]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [fC2 D]
  simp only [awK, RiemannianMetric.jd,
    map_add, add_apply]
  abel
def a5a (D : aO g)
    (F : E → Qa ℝ (Fin n)) (x u v : E) :
    Qa ℝ (Fin n) :=
  fderiv ℝ (fderiv ℝ F) x u v +
    ajw D (F x) (fderiv ℝ F x u) (fderiv ℝ F x v)
theorem emS (D : aO g)
    {F : E → Qa ℝ (Fin n)} {x : E}
    (hF : Qs ℝ ∞ F x) (u v : E) :
    a5a D F x u v = a5a D F x v u := by
  have hs := hF.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  rw [a5a, a5a, hs u v, e85]
theorem djL (D : aO g)
    {F : E → Qa ℝ (Fin n)} {x : E}
    (hF : Qs ℝ ∞ F x) (u v : E) :
    awK D F (fun y => fderiv ℝ F y v) x u =
      a5a D F x u v := by
  have hd : Qp ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  simp only [awK, a5a]
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp
variable {m : ℕ} {h : RiemannianMetric m (Qa ℝ (Fin m))}
def ayE (D : aO g) (D' : aO h)
    (F : Qa ℝ (Fin m) → Qa ℝ (Fin n))
    (x u v : Qa ℝ (Fin m)) : Qa ℝ (Fin n) :=
  a5a D F x u v -
    fderiv ℝ F x (ajw D' x u v)
theorem kHR
    (D : aO g) (D' : aO h)
    {F : Qa ℝ (Fin m) → Qa ℝ (Fin n)}
    {Y : Qa ℝ (Fin m) → Qa ℝ (Fin m)}
    {x : Qa ℝ (Fin m)} (hF : Qs ℝ ∞ F x)
    (hY : Qp ℝ Y x) (u : Qa ℝ (Fin m)) :
    ayE D D' F x u (Y x) =
      awK D F (fun y => fderiv ℝ F y (Y y)) x u -
        fderiv ℝ F x (D'.connection Y x u) := by
  have hd : Qp ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  rw [awK, fderiv_clm_apply hd hY,
    D'.buP hY]
  simp only [ayE, a5a, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add,
    e84]
  abel
theorem fC1 (D : aO g) (D' : aO h)
    {F : Qa ℝ (Fin m) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin m)} (hF : Qs ℝ ∞ F x)
    (u v : Qa ℝ (Fin m)) :
    ayE D D' F x u v = ayE D D' F x v u := by
  rw [ayE, ayE, emS D hF,
    e85 D']
theorem c7o (D : aO g) (D' : aO h)
    {F : Qa ℝ (Fin m) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin m)} (hF : Qs ℝ ∞ F x)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (u v w : Qa ℝ (Fin m)) :
    g.inner (F x) (ayE D D' F x u v) (fderiv ℝ F x w) = 0 := by
  have hd : Qp ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hp (a b c : Qa ℝ (Fin m)) :
      fderiv ℝ (fun y => h.inner y b c) x a =
        g.inner (F x) (a5a D F x a b) (fderiv ℝ F x c) +
        g.inner (F x) (fderiv ℝ F x b) (a5a D F x a c) := by
    have he : (fun y => h.inner y b c) =ᶠ[𝓝 x]
        (fun y => g.inner (F y) (fderiv ℝ F y b) (fderiv ℝ F y c)) :=
      d7.mono fun y hy => hy b c
    rw [he.fderiv_eq, d2S D
      (hF.differentiableAt (by simp)) (hd.clm_apply (differentiableAt_const b))
      (hd.clm_apply (differentiableAt_const c)),
      djL D hF,
      djL D hF]
  have hk := D'.bZK x u v w
  rw [hp, hp, hp, d7.self_of_nhds] at hk
  change 2 * g.inner (F x)
    (fderiv ℝ F x (ajw D' x u v)) (fderiv ℝ F x w) = _ at hk
  rw [emS D hF v u, emS D hF w v,
    emS D hF w u] at hk
  rw [g.symm (F x) (fderiv ℝ F x v), g.symm (F x) (fderiv ℝ F x w),
    g.symm (F x) (fderiv ℝ F x u)] at hk
  unfold ayE
  simp only [map_sub, sub_apply]
  linarith
end PoincareMT.ak2
end
end
section
open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace
namespace PoincareMT.ak2
variable {E : Type*} [Qo E] [InnerProductSpace ℝ E]
private theorem fI8 {f : ℝ → E} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, Qs ℝ 1 f t) :
    Qb f (Icc a b) ∧ Qb (deriv f) (Icc a b) := by
  constructor
  · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
  · intro t ht
    have hh := ((hf t ht).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
      (continuousAt_const (x := t) (y := (1 : ℝ)))
    simpa only [fderiv_apply_one_eq_deriv] using hh.continuousWithinAt
private theorem tS5 {T U N : ℝ → E} {a b : ℝ}
    (hab : a ≤ b)
    (hT : ∀ t ∈ Icc a b, Qs ℝ 1 T t)
    (hU : ∀ t ∈ Icc a b, Qs ℝ 1 U t)
    (hN : ∀ t ∈ Icc a b, Qs ℝ 1 N t) :
    (∫ t in a..b, ⟪deriv T t, N t⟫_ℝ) -
        (∫ t in a..b, ⟪deriv U t, N t⟫_ℝ) =
      ⟪T b - U b, N b⟫_ℝ - ⟪T a - U a, N a⟫_ℝ -
        ∫ t in a..b, ⟪T t - U t, deriv N t⟫_ℝ := by
  let f := fun t => T t - U t
  have hf : ∀ t ∈ Icc a b, Qs ℝ 1 f t := fun t ht => (hT t ht).sub (hU t ht)
  obtain ⟨hfc, tS6⟩ := fI8 hf
  obtain ⟨hNc, h4N⟩ := fI8 hN
  have hi1 := (hfc.inner (𝕜 := ℝ) h4N).intervalIntegrable_of_Icc (μ := volume) hab
  have hi2 := (tS6.inner (𝕜 := ℝ) hNc).intervalIntegrable_of_Icc (μ := volume) hab
  have avp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (fun t ht =>
      ((hf t ((uIcc_of_le hab) ▸ ht)).differentiableAt one_ne_zero).hasDerivAt.inner ℝ
        ((hN t ((uIcc_of_le hab) ▸ ht)).differentiableAt one_ne_zero).hasDerivAt)
    (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at avp
  have hiT := ((fI8 hT).2.inner (𝕜 := ℝ) hNc).intervalIntegrable_of_Icc
    (μ := volume) hab
  have hiU := ((fI8 hU).2.inner (𝕜 := ℝ) hNc).intervalIntegrable_of_Icc
    (μ := volume) hab
  have hdiff : (∫ t in a..b, ⟪deriv f t, N t⟫_ℝ) =
      (∫ t in a..b, ⟪deriv T t, N t⟫_ℝ) - (∫ t in a..b, ⟪deriv U t, N t⟫_ℝ) := by
    rw [← intervalIntegral.integral_sub hiT hiU]
    apply intervalIntegral.integral_congr
    intro t ht
    have htc : t ∈ Icc a b := (uIcc_of_le hab) ▸ ht
    dsimp only
    rw [show deriv f t = deriv T t - deriv U t from
      deriv_sub ((hT t htc).differentiableAt one_ne_zero)
        ((hU t htc).differentiableAt one_ne_zero), inner_sub_left]
  dsimp only [f] at avp hdiff
  linarith only [avp, hdiff]
theorem tS7 {T U N : ℝ → E} {a b C L delta : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (_hL : 0 ≤ L) (hd : 0 ≤ delta)
    (hT : ∀ t ∈ Icc a b, Qs ℝ 1 T t)
    (hU : ∀ t ∈ Icc a b, Qs ℝ 1 U t)
    (hN : ∀ t ∈ Icc a b, Qs ℝ 1 N t)
    (lZ : ∀ t ∈ Icc a b, ‖T t - U t‖ ≤ C * Real.sqrt delta)
    (hbound : ∀ t ∈ Icc a b, ‖N t‖ ≤ L) :
    ((∫ t in a..b, ⟪deriv T t, N t⟫_ℝ) -
      ∫ t in a..b, ⟪deriv U t, N t⟫_ℝ) ^ 2 ≤
        2 * C ^ 2 * delta * (4 * L ^ 2 + (b - a) * ∫ t in a..b, ‖deriv N t‖ ^ 2) := by
  let f := fun t => T t - U t
  let B := ⟪f b, N b⟫_ℝ - ⟪f a, N a⟫_ℝ
  let J := ∫ t in a..b, ⟪f t, deriv N t⟫_ℝ
  have jg : 0 ≤ C * Real.sqrt delta := mul_nonneg hC (Real.sqrt_nonneg _)
  obtain ⟨hNc, h4N⟩ := fI8 hN
  have hfc : Qb f (Icc a b) :=
    (fI8 hT).1.sub (fI8 hU).1
  have ao4 (t : ℝ) (ht : t ∈ Icc a b) :
      |⟪f t, N t⟫_ℝ| ≤ C * Real.sqrt delta * L := by
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (lZ t ht) (hbound t ht) (norm_nonneg _) jg)
  have tS8 : |B| ≤ 2 * (C * Real.sqrt delta * L) := by
    calc
      _ ≤ |⟪f b, N b⟫_ℝ| + |⟪f a, N a⟫_ℝ| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le ⟪f b, N b⟫_ℝ ⟪f a, N a⟫_ℝ
      _ ≤ _ := by linarith only [ao4 b ⟨hab, le_rfl⟩, ao4 a ⟨le_rfl, hab⟩]
  have b9g : B ^ 2 ≤ 4 * C ^ 2 * delta * L ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg B) tS8 2
    simp only [sq_abs, mul_pow, Real.sq_sqrt hd] at hh
    nlinarith only [hh]
  have hi : IntervalIntegrable (fun t => ‖deriv N t‖) volume a b :=
    h4N.norm.intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun t => ‖deriv N t‖ ^ 2) volume a b :=
    (h4N.norm.pow 2).intervalIntegrable_of_Icc hab
  have tS9 : |J| ≤ (C * Real.sqrt delta) * ∫ t in a..b, ‖deriv N t‖ := by
    calc
      _ ≤ ∫ t in a..b, ‖⟪f t, deriv N t⟫_ℝ‖ := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm
            (f := fun t => ⟪f t, deriv N t⟫_ℝ) hab
      _ ≤ ∫ t in a..b, (C * Real.sqrt delta) * ‖deriv N t‖ := by
        apply intervalIntegral.integral_mono_on hab
          ((hfc.inner (𝕜 := ℝ) h4N).norm.intervalIntegrable_of_Icc hab) (hi.const_mul _)
        intro t ht
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (lZ t ht) (norm_nonneg _))
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hCS := intervalIntegral.gsR (f := fun t => ‖deriv N t‖)
    (w := fun _ => (1 : ℝ)) hab (fun _ => zero_le_one) intervalIntegrable_const
    (by simpa only [mul_one] using hi) (by simpa only [mul_one] using hi2)
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at hCS
  have h4O : J ^ 2 ≤ C ^ 2 * delta * (b - a) * ∫ t in a..b, ‖deriv N t‖ ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg J) tS9 2
    simp only [sq_abs, mul_pow, Real.sq_sqrt hd] at hh
    have tTa := mul_le_mul_of_nonneg_left hCS (mul_nonneg (sq_nonneg C) hd)
    nlinarith only [hh, tTa]
  have heq := tS5 hab hT hU hN
  change (∫ t in a..b, ⟪deriv T t, N t⟫_ℝ) -
    (∫ t in a..b, ⟪deriv U t, N t⟫_ℝ) = B - J at heq
  rw [heq]
  nlinarith only [b9g, h4O, sq_nonneg (B + J)]
end PoincareMT.ak2
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qe M]
  [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
set_option maxHeartbeats 1000000 in
theorem olu (u : ℝ → aW → M)
    {t : ℝ} {z : aW}
    (hu : Qx ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) 2 (Function.uncurry u) (t, z)) :
    Qx (𝓡 2) ((𝓡 n).prod (𝓡 n)) 1
      (fun w => (⟨u t w, jV (fun s => u s w) t⟩ : TangentBundle (𝓡 n) M)) z := by
  have hswap : Qx ((𝓡 2).prod (𝓘(ℝ, ℝ))) (𝓡 n) 2
      (Function.uncurry (fun w s => u s w)) (z, t) :=
    hu.comp (z, t) (contMDiffAt_snd.prodMk contMDiffAt_fst)
  have hbase : Qx (𝓡 2) (𝓡 n) 1 (u t) z :=
    (hu.of_le (by norm_num)).comp z (contMDiffAt_const.prodMk contMDiffAt_id)
  have jU := hswap.mfderiv (fun w s => u s w) (fun _ : aW => t) (m := 1)
    contMDiffAt_const (by norm_num)
  have hv : Qx (𝓡 2) ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) 1
      (fun _ : aW => (⟨t, (1 : ℝ)⟩ : TangentBundle (𝓘(ℝ, ℝ)) ℝ)) z :=
    contMDiffAt_const
  exact ContMDiffAt.clm_apply_of_inCoordinates
    (IB₁ := 𝓘(ℝ, ℝ)) (IB₂ := 𝓡 n) (IM := 𝓡 2)
    (E₁ := Qd (𝓘(ℝ, ℝ))) (E₂ := Qd (𝓡 n))
    (b₁ := fun _ : aW => t) (b₂ := u t)
    (ϕ := fun w => mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun s => u s w) t)
    (v := fun _ => (1 : ℝ)) jU hv hbase
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qe M]
  [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
  {a b : ℝ}
structure bbY (F : bY n M (Set.Icc a b)) where
  K0 : ℝ
  K1 : ℝ
  K2 : ℝ
  nonnegative : 0 ≤ K0 ∧ 0 ≤ K1 ∧ 0 ≤ K2
  bounds : awg F K0 K1 K2
  product : ∀ circumference : ℝ, 0 < circumference →
    oY.ac5 F circumference
  joH : ∀ circumference (h : 0 < circumference),
    oY.kWf (product circumference h)
  cPJ : ∀ circumference (h : 0 < circumference),
    awg (product circumference h).flow K0 K1 K2
structure dlE (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (T K0 K1 K2 : ℝ) : Prop where
  gqO : Qb (aik F c) (Set.Icc a T)
  fcs : Qb (aDk F c) (Set.Icc a T)
  kWg : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Icc a T, ∀ x,
    0 < ati F c ε t x
  kWh : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Ioo a T, ∀ x,
    Qp ℝ (fun s => ati F c ε s x) t
  hOw : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Ioo a T, ∀ x,
    deriv (fun s => ati F c ε s x) t ≤
      am2 F c t (ati F c ε t) x +
        (ah2 F c t x) ^ 3 +
        aAS K0 K1 K2 * (ati F c ε t x + 1)
  joI : ∀ t ∈ Set.Ioo a T,
    Qj (aik F c)
      (-(∫ x in (0 : ℝ)..c9,
        (abB F c t x + ajm F c t x) *
          oc F c t x)) t
  joJ : ∀ s t : ℝ,
    s ∈ Set.Icc a T → t ∈ Set.Icc a T → s ≤ t →
      aDk F c t - aDk F c s ≤
        ∫ r in s..t, (aAS K0 K1 K2 + K2) * aDk F c r +
          aAS K0 K1 K2 * aik F c r
  joK : ∀ s t : ℝ,
    s ∈ Set.Icc a T → t ∈ Set.Icc a T → s ≤ t →
      aik F c t ≤ aik F c s * Real.exp (K2 * (t - s))
  kWi : ∀ s t : ℝ,
    s ∈ Set.Icc a T → t ∈ Set.Icc a T → s ≤ t →
      aDk F c t + aik F c t ≤
        (aDk F c s + aik F c s) *
          Real.exp ((aAS K0 K1 K2 + K2) * (t - s))
  boa : IntervalIntegrable
    (fun t => ∫ x in (0 : ℝ)..c9,
      abB F c t x * oc F c t x)
    MeasureTheory.volume a T
  jhp : (∫ t in a..T, ∫ x in (0 : ℝ)..c9,
      abB F c t x * oc F c t x) ≤
    aik F c a * Real.exp (K2 * (T - a))
noncomputable def bml {F : bY n M (Set.Icc a b)}
    {circumference : ℝ} (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (ε t x : ℝ) : ℝ :=
  ati P.flow c ε t x / aoD P c t x
structure kWj {F : bY n M (Set.Icc a b)} {circumference : ℝ}
    (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (T K2 : ℝ) : Prop where
  tA4 : ∀ t ∈ Set.Icc a T, ∀ x, |aoD P c t x| ≤ 1
  evolution : ∀ t ∈ Set.Ioo a T, ∀ x,
    Qj (fun s => aoD P c s x)
      (am2 P.flow c t (aoD P c t) x +
        (abB P.flow c t x + ajm P.flow c t x) *
          aoD P c t x) t
  joL : ∀ t ∈ Set.Ioo a T, ∀ x, 0 ≤ aoD P c t x →
    am2 P.flow c t (aoD P c t) x - K2 * aoD P c t x ≤
      deriv (fun s => aoD P c s x) t
structure odG {F : bY n M (Set.Icc a b)}
    {circumference : ℝ} (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (T K0 K1 K2 : ℝ) : Prop where
  positive : ∀ t ∈ Set.Icc a T, aKM P (fun x => c x t) t
  tA5 : ∀ m : ℝ, 0 < m → (∀ x, m ≤ aoD P c a x) →
    ∀ t ∈ Set.Icc a T, ∀ x,
      m * Real.exp (-K2 * (t - a)) ≤ aoD P c t x
  tA6 : ∀ L : cPI P (fun x => c x a),
    ∀ t ∈ Set.Icc a T,
      ∃ Lt : cPI P (fun x => c x t), Lt.degree = L.degree
  tA7 : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Ioo a T, ∀ x,
    Qp ℝ (fun s => bml P c ε s x) t
  tA8 : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Ioo a T, ∀ x,
    deriv (fun s => bml P c ε s x) t ≤
      am2 P.flow c t (bml P c ε t) x +
        2 * ab4 P.flow c t (aoD P c t) x / aoD P c t x *
          ab4 P.flow c t (bml P c ε t) x +
        (aAS K0 K1 K2 + K2) * bml P c ε t x +
        aAS K0 K1 K2 / aoD P c t x
  tA9 : ∀ m R0 : ℝ, 0 < m → 0 ≤ R0 →
    (∀ x, m ≤ aoD P c a x) → (∀ x, bml P c 1 a x ≤ R0) →
      ∀ t ∈ Set.Icc a T, ∀ x,
        bml P c 1 t x ≤
          (R0 + aAS K0 K1 K2 * Real.exp (K2 * (T - a)) / m * (t - a)) *
            Real.exp ((aAS K0 K1 K2 + K2) * (t - a))
  apC : ∀ m R0 : ℝ, 0 < m → 0 ≤ R0 →
    (∀ x, m ≤ aoD P c a x) → (∀ x, bml P c 1 a x ≤ R0) →
      ∀ t ∈ Set.Icc a T, ∀ x,
        ah2 P.flow c t x ≤
          (R0 + aAS K0 K1 K2 * Real.exp (K2 * (T - a)) / m * (t - a)) *
            Real.exp ((aAS K0 K1 K2 + K2) * (t - a))
def odH {F : bY n M (Set.Icc a b)} {circumference : ℝ}
    (P : oY.ac5 F circumference) : Prop :=
  ∀ gamma : ℝ → P.charts.Point,
    Function.Periodic gamma c9 →
    Qq 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 gamma →
    aKM P gamma a →
      ∃ c : ℝ → ℝ → P.charts.Point,
        akG P.flow c (Set.Icc a b) ∧
        (∀ x, c x a = gamma x) ∧
        bom P.flow c (Set.Icc a b) ∧
        ∀ t ∈ Set.Icc a b, aKM P (fun x => c x t) t
def odI {F : bY n M (Set.Icc a b)} {circumference : ℝ}
    (P : oY.ac5 F circumference) : Prop :=
  ∀ gamma : ℝ → P.charts.Point,
    Function.Periodic gamma c9 →
    Qq 𝓘(ℝ, ℝ) (𝓡 (n + 1)) ∞ gamma →
    aKM P gamma a →
      ∃ c : ℝ → ℝ → P.charts.Point,
        aeE P.flow c ∧ (∀ x, c x a = gamma x) ∧
        bom P.flow c (Set.Icc a b) ∧
        ∀ t ∈ Set.Icc a b, aKM P (fun x => c x t) t
structure joM {F : bY n M (Set.Icc a b)}
    (G : bbY F) (L0 czf : ℝ) where
  aeY : ℝ
  kWk : 0 < aeY
  tBa : aeY < 1
  b9H : ℝ
  odJ : 0 < b9H
  tBb : b9H ≤ 1
  constant : ℕ → ℝ
  joN : ∀ i, 0 ≤ constant i
  tBc : ∀ circumference (h : 0 < circumference), circumference < 1 →
    ∀ c : ℝ → ℝ → (G.product circumference h).charts.Point,
      akG (G.product circumference h).flow c (Set.Icc a b) →
      aik (G.product circumference h).flow c a ≤ L0 →
      aDk (G.product circumference h).flow c a ≤ czf →
      ∀ s r : ℝ, a ≤ s → 0 < r → r ≤ b9H → s + aeY * r ^ 2 ≤ b →
        r ≤ aik (G.product circumference h).flow c s →
        d43 (G.product circumference h).flow c s r aeY →
        ∀ t ∈ Set.Ioc s (s + aeY * r ^ 2), ∀ x,
          aiN (G.product circumference h).flow c 0 t x ≤
            2 / (t - s)
  odK : ∀ circumference (h : 0 < circumference), circumference < 1 →
    ∀ c : ℝ → ℝ → (G.product circumference h).charts.Point,
      akG (G.product circumference h).flow c (Set.Icc a b) →
      aik (G.product circumference h).flow c a ≤ L0 →
      aDk (G.product circumference h).flow c a ≤ czf →
      ∀ s r : ℝ, a ≤ s → 0 < r → r < 1 →
        s + (aeY * b9H ^ 2) * r ^ 2 < b →
        r ≤ aik (G.product circumference h).flow c s →
        d43 (G.product circumference h).flow c s r (aeY * b9H ^ 2) →
        ∀ t ∈ Set.Ioo s (s + (aeY * b9H ^ 2) * r ^ 2), ∀ i x,
          aiN (G.product circumference h).flow c i t x ≤
            constant i / (t - s) ^ (i + 1)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qe M]
  [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem b9I
    {F : bY n M (Icc a b)} {c : ℝ → ℝ → M} {J : Set ℝ}
    (hc : akG F c J) {e : M → W}
    (he : Qq (𝓡 n) 𝓘(ℝ, W) ∞ e) :
    (∀ t ∈ J, Ql ℝ 2 (fun x => e (c x t))) ∧
    (∀ t ∈ J, ∀ x, Qj (fun y => e (c y t))
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t)
        (jV (n := n) (fun y => c y t) x) : W) x) ∧
    Qb (fun z : ℝ × ℝ => e (c z.1 z.2)) (univ ×ˢ J) ∧
    Qb (fun z : ℝ × ℝ => deriv (fun y => e (c y z.2)) z.1)
      (univ ×ˢ J) ∧
    Qb (fun z : ℝ × ℝ =>
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c z.1 z.2)
        (adK F c z.2 z.1) : W)) (univ ×ˢ J) := by
  have oD (t : ℝ) (ht : t ∈ J) : Ql ℝ 2 (fun x => e (c x t)) :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp
      (hc.wA_regular t ht)).contDiff
  have hderiv (t : ℝ) (ht : t ∈ J) (x : ℝ) : Qj (fun y => e (c y t))
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t)
        (jV (n := n) (fun y => c y t) x) : W) x := by
    have hchain : fderiv ℝ (fun y => e (c y t)) x =
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun y => c y t) x) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp x (he.mdifferentiable (by simp)).mdifferentiableAt
        ((hc.wA_regular t ht x).mdifferentiableAt (by norm_num))
    have hd := ((oD t ht).differentiable (by norm_num) x).hasDerivAt
    have heq := congrArg (fun L : ℝ →L[ℝ] W => L 1) hchain
    exact hd.congr_deriv heq
  have hpush : Qr (fun p : TangentBundle (𝓡 n) M =>
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e p.1 p.2 : W)) :=
    (contMDiff_snd_tangentBundle_modelSpace (n := ∞) W 𝓘(ℝ, W)).continuous.comp
      (he.continuous_tangentMap (by simp))
  refine ⟨oD, hderiv, he.continuous.comp_continuousOn hc.continuous, ?_, ?_⟩
  · exact (hpush.comp_continuousOn hc.bbX).congr
      (fun z hz => (hderiv z.2 hz.2 z.1).deriv)
  · exact hpush.comp_continuousOn hc.bdC
theorem epw
    {F : bY n M (Icc a b)} {c : ℝ → ℝ → M} {J : Set ℝ}
    (hc : akG F c J) {e : M → W}
    (he : Qq (𝓡 n) 𝓘(ℝ, W) ∞ e) :
    Qf ℝ 1 (fun z : ℝ × ℝ => e (c z.1 z.2)) (univ ×ˢ interior J) ∧
    ∀ t ∈ interior J, ∀ x, Qj (fun s => e (c x s))
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x) : W) t := by
  have hC1 : Qf ℝ 1 (fun z : ℝ × ℝ => e (c z.1 z.2))
      (univ ×ˢ interior J) :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)).comp_contMDiffOn
      hc.bE3).contDiffOn
  refine ⟨hC1, ?_⟩
  intro t ht x
  have hmem : (x, t) ∈ univ ×ˢ interior J := ⟨mem_univ _, ht⟩
  have htime : Qw 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun s : ℝ => (x, s)) t :=
    ((differentiableAt_const x).prodMk differentiableAt_id).mdifferentiableAt
  have hct := (((hc.bE3 (x, t) hmem).contMDiffAt
    ((isOpen_univ.prod isOpen_interior).mem_nhds hmem)).mdifferentiableAt
      (by norm_num)).comp t htime
  have hqd : Qp ℝ (fun s => e (c x s)) t :=
    ((hC1.contDiffAt ((isOpen_univ.prod isOpen_interior).mem_nhds hmem)).differentiableAt
      (by norm_num)).comp t ((differentiableAt_const x).prodMk differentiableAt_id)
  have hchain : fderiv ℝ (fun s => e (c x s)) t =
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => c x s) t) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp t (he.mdifferentiable (by simp)).mdifferentiableAt hct
  have heq := congrArg (fun L : ℝ →L[ℝ] W => L 1) hchain
  change deriv (fun s => e (c x s)) t =
    mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (jV (fun s => c x s) t) at heq
  rw [hc.equation t ht x] at heq
  exact hqd.hasDerivAt.congr_deriv heq
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
noncomputable def agY (N : ℕ) : ℝ := c9 / (N : ℝ)
noncomputable def acv (N : ℕ) (j : Fin N) : ℝ :=
  (j.val : ℝ) * agY N
noncomputable def dlD (N : ℕ) (x : ℝ) : ℝ :=
  expNegInvGlue (1 - Real.cos ((N : ℝ) * x))
noncomputable def aPH (N : ℕ) (x : ℝ) : ℝ :=
  agY N * dlD N x /
    (∫ s in (0 : ℝ)..agY N, dlD N s)
noncomputable def aM1 (N : ℕ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, aPH N s
variable {n : ℕ} {M : Type u} [Qe M]
  [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
structure cfk (g : RiemannianMetric n M)
    (D : aO g) (ell : ℝ) (p q : M) where
  map : ℝ → M
  domain : Set ℝ
  aHN : IsOpen domain
  adn : Set.Icc 0 ell ⊆ domain
  smooth : Qk 𝓘(ℝ, ℝ) (𝓡 n) ∞ map domain
  start : map 0 = p
  finish : map ell = q
  speed : ℝ
  eK1 : 0 ≤ speed
  epr : ∀ s ∈ Set.Icc 0 ell,
    g.cV (map s) (jV (n := n) map s) = speed
  equation : ∀ s ∈ domain,
    adf D map
      (fun r => jV (n := n) map r) s = 0
  minimizing : g.pathELength map 0 ell = g.edist p q
structure aO2 (g : RiemannianMetric n M)
    (D : aO g) (N : ℕ) where
  vertices : Polygon M N
  side : ∀ j : Fin N, cfk g D (agY N)
    (vertices j) (vertices (finRotate N j))
  map : ℝ → M
  continuous : Qr map
  periodic : Function.Periodic map c9
  d42 : ∀ j : Fin N, ∀ s ∈ Set.Icc 0 (agY N),
    map (acv N j + s) = (side j).map s
noncomputable def aZx {g : RiemannianMetric n M}
    {D : aO g} {N : ℕ} (P : aO2 g D N)
    (x : ℝ) : M :=
  P.map (aM1 N x)
noncomputable def bsK (gamma : ℝ → M) (x : ℝ) :
    TangentBundle (𝓡 n) M :=
  ⟨gamma x, jV (n := n) gamma x⟩
noncomputable def dOm {g : RiemannianMetric n M}
    (D : aO g) (gamma : ℝ → M) (x : ℝ) :
    TangentBundle (𝓡 n) M :=
  ⟨gamma x, adf D gamma
    (fun y => jV (n := n) gamma y) x⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
noncomputable def bX5
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (q : G.f9.carrier) (k : ℕ) (t : ℝ) :
    Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  ((S.flow (G.subsequence k)).w9 t).c7
    (fun y ↦ ((G.embedding k).toFun (t, (extChartAt (𝓡 n) q).symm y)).2)
theorem p5k
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (q : G.f9.carrier) (k : ℕ) (t : ℝ)
    (ht : t ∈ Ioo a b) {y : Qa ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) q).target)
    (hys : (extChartAt (𝓡 n) q).symm y ∈ G.exhaustion k) :
    Qs ℝ ∞ (G.bX5 q k t) y := by
  exact ((S.flow (G.subsequence k)).w9 t).aii
    (((G.embedding k).aVQ (G.ae9 k) ht hys).comp y
      ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hy)))
theorem p5l
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (q : G.f9.carrier) (k : ℕ) (t : ℝ)
    (ht : t ∈ Ioo a b) {y : Qa ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) q).target)
    (hys : (extChartAt (𝓡 n) q).symm y ∈ G.exhaustion k)
    (v w : Qa ℝ (Fin n)) :
    G.bX5 q k t y v w =
      aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)
        t ((extChartAt (𝓡 n) q).symm y)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm y v)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm y w) := by
  let ψ := fun x ↦ ((G.embedding k).toFun (t, x)).2
  let c := (extChartAt (𝓡 n) q).symm
  have hψ := ((G.embedding k).aVQ (G.ae9 k) ht hys).mdifferentiableAt
    (by simp)
  have hc := ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hy)).mdifferentiableAt (by simp)
  have hd : mfderiv (𝓡 n) (𝓡 n) (ψ ∘ c) y =
      (mfderiv (𝓡 n) (𝓡 n) ψ (c y)).comp (mfderiv (𝓡 n) (𝓡 n) c y) :=
    mfderiv_comp y hψ hc
  change ((S.flow (G.subsequence k)).w9 t).inner (ψ (c y))
      (mfderiv (𝓡 n) (𝓡 n) (ψ ∘ c) y v)
      (mfderiv (𝓡 n) (𝓡 n) (ψ ∘ c) y w) = _
  rw [hd]
  rfl
theorem mdl
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (q : G.f9.carrier) (k : ℕ) (t : ℝ)
    (ht : t ∈ Ioo a b) {y : Qa ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) q).target)
    (hys : (extChartAt (𝓡 n) q).symm y ∈ G.exhaustion k)
    (i j : Fin n) :
    G.bX5 q k t y (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ j) =
      G.f9.ahT q
        (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)) i j (t, y) :=
  G.p5l q k t ht hy hys _ _
theorem p5g
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (q : G.f9.carrier) (t : ℝ)
    (ht : t ∈ Ioo a b) (K : Set (Qa ℝ (Fin n)))
    (hK : Qg K) (hKc : K ⊆ (extChartAt (𝓡 n) q).target) :
    ∀ᶠ k in atTop, ∀ y ∈ K, Qs ℝ ∞ (G.bX5 q k t) y := by
  have hc : Qb (extChartAt (𝓡 n) q).symm K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc
  obtain ⟨s, hs⟩ := G.aoZ (hK.image_of_continuousOn hc)
  filter_upwards [eventually_ge_atTop s] with k hk y hy
  exact G.p5k q k t ht (hKc hy)
    (G.auQ hk (hs (mem_image_of_mem _ hy)))
end PoincareMT.adL
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type u} [Qe M]
  [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
  [Jb M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
  {K : oz n M} {tau : ℝ} {R : aUH K tau}
namespace bMQ
variable {L : ccf n} {J : Set ℝ} {U : Set L.carrier.carrier}
theorem dF2 (e : bMQ (R := R) L (J ×ˢ U))
    (hU : IsOpen U) {t : ℝ} (ht : J ∈ 𝓝 t) {x : L.carrier.carrier} (hx : x ∈ U) :
    Qx (𝓡 n) (𝓡 n) ∞ (fun y ↦ (e.toFun (t, y)).2) x := by
  exact ((e.cuy.contMDiffAt (prod_mem_nhds ht (hU.mem_nhds hx))).comp x
    (contMDiffAt_const.prodMk contMDiffAt_id)).snd
theorem mc8
    (e : bMQ (R := R) L (J ×ˢ U))
    (hU : IsOpen U) {t : ℝ} (ht : J ∈ 𝓝 t) {x : L.carrier.carrier} (hx : x ∈ U) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) (fun y ↦ (e.toFun (t, y)).2) x) := by
  let f : L.carrier.carrier → M := fun y ↦ (e.toFun (t, y)).2
  let g : M → L.carrier.carrier := fun y ↦ (e.inverse (t, y)).2
  have hpair (y : L.carrier.carrier) : e.toFun (t, y) = (t, f y) :=
    Prod.ext (e.bv0 t y) rfl
  have hmaps : MapsTo (fun y : M ↦ (t, y)) (f '' U) (e.toFun '' (J ×ˢ U)) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(t, y), ⟨mem_of_mem_nhds ht, hy⟩, hpair y⟩
  have hinv : ContMDiffWithinAt (𝓡 n) (𝓡 n) ∞ g (f '' U) (f x) := by
    exact ((e.cBr (t, f x) (hmaps ⟨x, hx, rfl⟩)).comp (f x)
      (contMDiffWithinAt_const.prodMk contMDiffWithinAt_id) hmaps).snd
  have hleft : ∀ y ∈ U, (g ∘ f) y = id y := by
    intro y hy
    have h := congrArg Prod.snd (e.tA (t, y) ⟨mem_of_mem_nhds ht, hy⟩)
    simpa only [hpair, Function.comp_apply, id_eq, g] using h
  have hf : Qw (𝓡 n) (𝓡 n) f x :=
    (e.dF2 hU ht hx).mdifferentiableAt (by simp)
  have hu : UniqueMDiffWithinAt (𝓡 n) U x := hU.uniqueMDiffWithinAt hx
  have hcomp := mfderivWithin_comp x (hinv.mdifferentiableWithinAt (by simp))
    hf.mdifferentiableWithinAt (fun y hy ↦ ⟨y, hy, rfl⟩) hu
  rw [mfderivWithin_congr_of_mem hleft hx, mfderivWithin_id hu,
    mfderivWithin_eq_mfderiv hu hf] at hcomp
  intro v w hvw
  have h := congrArg (mfderivWithin (𝓡 n) (𝓡 n) g (f '' U) (f x)) hvw
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hcomp] at h
  exact h
theorem mc9
    (e : bMQ (R := R) L (J ×ˢ U))
    (hU : IsOpen U) (q : L.carrier.carrier) (a b : Fin n)
    (p : ℝ × Qa ℝ (Fin n)) (ht : J ∈ 𝓝 p.1) (ht0 : p.1 < 0)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm p.2 ∈ U) :
    Qs ℝ ∞ (bUk e q a b) p := by
  let c := extChartAt (𝓡 n) q
  let f : ℝ × Qa ℝ (Fin n) → M := fun z ↦ (e.toFun (z.1, c.symm z.2)).2
  have hc {y : Qa ℝ (Fin n)} (hy : y ∈ c.target) :
      Qx (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hf {z : ℝ × Qa ℝ (Fin n)}
      (hz : J ∈ 𝓝 z.1 ∧ z.2 ∈ c.target ∧ c.symm z.2 ∈ U) :
      Qx 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) ∞ f z := by
    exact ((e.cuy.contMDiffAt (prod_mem_nhds hz.1 (hU.mem_nhds hz.2.2))).comp z
      (contDiffAt_fst.contMDiffAt.prodMk
        ((hc hz.2.1).comp z contDiffAt_snd.contMDiffAt))).snd
  have hd {z : ℝ × Qa ℝ (Fin n)}
      (hz : J ∈ 𝓝 z.1 ∧ z.2 ∈ c.target ∧ c.symm z.2 ∈ U)
      (v : Qa ℝ (Fin n)) :
      mfderiv 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) f z (0, v) =
        mfderiv (𝓡 n) (𝓡 n) (fun x ↦ (e.toFun (z.1, x)).2) (c.symm z.2)
          (mfderiv (𝓡 n) (𝓡 n) c.symm z.2 v) := by
    rw [← RiemannianMetric.dNd ((hf hz).mdifferentiableAt (by simp))]
    exact congrArg (fun A ↦ A v) (mfderiv_comp z.2
      ((e.dF2 hU hz.1 hz.2.2).mdifferentiableAt (by simp))
      ((hc hz.2.1).mdifferentiableAt (by simp)))
  have hnhds : ∀ᶠ z : ℝ × Qa ℝ (Fin n) in 𝓝 p,
      J ∈ 𝓝 z.1 ∧ z.2 ∈ c.target ∧ c.symm z.2 ∈ U := by
    have h₁ := continuousAt_fst.preimage_mem_nhds (eventually_mem_nhds_iff.mpr ht)
    have h₂ := continuousAt_snd.preimage_mem_nhds (extChartAt_target_mem_nhds' hp.1)
    have h₃ := ((hc hp.1).continuousAt.comp continuousAt_snd).preimage_mem_nhds
      (hU.mem_nhds hp.2)
    exact inter_mem h₁ (inter_mem h₂ h₃)
  apply (R.flow.fSf (Iio_mem_nhds ht0)
    (hf ⟨ht, hp⟩) (0, EuclideanSpace.basisFun (Fin n) ℝ a)
      (0, EuclideanSpace.basisFun (Fin n) ℝ b)).congr_of_eventuallyEq
  filter_upwards [hnhds] with z hz
  dsimp [bUk, dFS]
  rw [hd hz, hd hz]
  rfl
theorem bDa
    (e : bMQ (R := R) L (J ×ˢ U))
    (hU : IsOpen U) (q : L.carrier.carrier)
    (p : ℝ × Qa ℝ (Fin n)) (ht : J ∈ 𝓝 p.1)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm p.2 ∈ U) :
    ∃ (g : RiemannianMetric n (Qa ℝ (Fin n))) (_D : aO g),
      ∀ᶠ y in 𝓝 p.2, ∀ a b : Fin n,
        g.jd y (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b) = bUk e q a b (p.1, y) := by
  let c := extChartAt (𝓡 n) q
  let f : L.carrier.carrier → M := fun y ↦ (e.toFun (p.1, y)).2
  let W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) hU
  have hc (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      Qx (𝓡 n) (𝓡 n) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx.1).contMDiffAt
      (extChartAt_target_mem_nhds' hx.1)
  have hf (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      Qx (𝓡 n) (𝓡 n) ∞ f (c.symm x) :=
    e.dF2 hU ht hx.2
  have hd (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x =
        (mfderiv (𝓡 n) (𝓡 n) f (c.symm x)).comp
          (mfderiv (𝓡 n) (𝓡 n) c.symm x) :=
    mfderiv_comp x ((hf x hx).mdifferentiableAt (by simp))
      ((hc x hx).mdifferentiableAt (by simp))
  have hi (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      Function.Injective (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x) := by
    rw [hd x hx]
    have lC : (mfderiv (𝓡 n) (𝓡 n) c.symm x).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm hx.1
    exact (e.mc8 hU ht hx.2).comp lC.injective
  have hsmooth : Qf ℝ ∞
      ((R.flow.metric p.1).c7 (f ∘ c.symm)) W := by
    intro x hx
    exact ((R.flow.metric p.1).aii
      ((hf x hx).comp x (hc x hx))).contDiffWithinAt
  have hsymm : ∀ x ∈ W, ∀ v w,
      (R.flow.metric p.1).c7 (f ∘ c.symm) x v w =
        (R.flow.metric p.1).c7 (f ∘ c.symm) x w v := by
    intro x hx v w
    exact (R.flow.metric p.1).symm _ _ _
  have hpos : ∀ x ∈ W, ∀ v, v ≠ 0 →
      0 < (R.flow.metric p.1).c7 (f ∘ c.symm) x v v := by
    intro x hx v hv
    change 0 < (R.flow.metric p.1).inner (f (c.symm x))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x v)
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x v)
    apply (R.flow.metric p.1).pos (f (c.symm x))
    intro hz
    apply hv
    apply hi x hx
    simpa only [map_zero] using hz
  obtain ⟨g, D, V, hVo, hpV, hV, heq⟩ :=
    RiemannianMetric.aIZ hW hp
      ((R.flow.metric p.1).c7 (f ∘ c.symm)) hsmooth hsymm hpos
  refine ⟨g, D, Filter.Eventually.mono (hVo.mem_nhds hpV) ?_⟩
  intro x hx a b
  rw [heq x hx]
  change (R.flow.metric p.1).inner (f (c.symm x))
    (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin n) ℝ a))
    (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin n) ℝ b)) = _
  rw [hd x (hV hx)]
  rfl
end bMQ
namespace ahf
variable {S : afq K} (G : ahf S)
theorem auQ : Monotone G.exhaustion :=
  monotone_nat_of_le_succ G.aM9
theorem f0E (x : G.limit.carrier.carrier) :
    ∀ᶠ k in atTop, x ∈ G.exhaustion k := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp (G.aR6.symm ▸ mem_univ x)
  exact (eventually_ge_atTop j).mono (fun k hk ↦ G.auQ hk hj)
theorem bq5 {t : ℝ} (ht : t < 0) :
    ∀ᶠ k : ℕ in atTop, a9r k ∈ 𝓝 t := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp
    (mcB.symm ▸ (show t ∈ Iio 0 from ht))
  have hb : t ∈ Ioo (-((j : ℝ) + 2)) (-((j : ℝ) + 2)⁻¹) := by
    refine ⟨by linarith [hj.1], lt_of_le_of_lt hj.2 ?_⟩
    apply neg_lt_neg
    exact (inv_lt_inv₀ (by positivity : 0 < (j : ℝ) + 2)
      (by positivity : 0 < (j : ℝ) + 1)).2 (by linarith)
  have hnhds : a9r (j + 1) ∈ 𝓝 t := by
    apply mem_of_superset (isOpen_Ioo.mem_nhds hb)
    simpa only [a9r, Nat.cast_add, Nat.cast_one, add_assoc,
      show (1 : ℝ) + 1 = 2 from by norm_num] using
      (Ioo_subset_Icc_self          : Ioo (-((j : ℝ) + 2)) (-((j : ℝ) + 2)⁻¹) ⊆
        Icc (-((j : ℝ) + 2)) (-((j : ℝ) + 2)⁻¹))
  exact (eventually_ge_atTop (j + 1)).mono (fun k hk ↦
    mem_of_superset hnhds (eWE hk))
theorem jZ5 (q : G.limit.carrier.carrier) (r : ℕ)
    (a b : Fin n) (p : ℝ × Qa ℝ (Fin n)) (ht : p.1 < 0)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Tendsto (fun k ↦ iteratedFDeriv ℝ r (bUk (G.embedding k) q a b) p)
      atTop (𝓝 (iteratedFDeriv ℝ r (G.limit.carrier.ahT q
        (fun t x v w ↦ (G.limit.flow.metric t).inner x v w) a b) p)) := by
  obtain ⟨j, hjt, hjx⟩ := ((bq5 ht).and
    (G.f0E ((extChartAt (𝓡 n) q).symm p.2))).exists
  have hdom : {p} ⊆ {z | z.1 ∈ a9r j ∧
      z.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion j} :=
    singleton_subset_iff.mpr ⟨mem_of_mem_nhds hjt, hp, hjx⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, _, hN⟩ := G.aWC q j r {p} isCompact_singleton hdom ε hε
  exact ⟨N, fun k hk ↦ by
    simpa only [dist_eq_norm, bUm] using hN k hk a b p (mem_singleton p)⟩
theorem iCx (q : G.limit.carrier.carrier)
    (a b : Fin n) (p : ℝ × Qa ℝ (Fin n)) (ht : p.1 < 0)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Qs ℝ ∞ (G.limit.carrier.ahT q
      (fun t x v w ↦ (G.limit.flow.metric t).inner x v w) a b) p := by
  let c := extChartAt (𝓡 n) q
  let f : ℝ × Qa ℝ (Fin n) → G.limit.carrier.carrier := fun z ↦ c.symm z.2
  have hf {z : ℝ × Qa ℝ (Fin n)} (hz : z.2 ∈ c.target) :
      Qx 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) ∞ f z := by
    exact ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hz).contMDiffAt
      (extChartAt_target_mem_nhds' hz)).comp z contDiffAt_snd.contMDiffAt
  apply (G.limit.flow.fSf (Iio_mem_nhds ht)
    (hf hp) (0, EuclideanSpace.basisFun (Fin n) ℝ a)
      (0, EuclideanSpace.basisFun (Fin n) ℝ b)).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.preimage_mem_nhds (extChartAt_target_mem_nhds' hp)]
    with z hz
  rw [← RiemannianMetric.dNd ((hf hz).mdifferentiableAt (by simp)),
    ← RiemannianMetric.dNd ((hf hz).mdifferentiableAt (by simp))]
  rfl
theorem gDx (q : G.limit.carrier.carrier) (r : ℕ)
    (a b : Fin n) (p : ℝ × Qa ℝ (Fin n)) (ht : p.1 < 0)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Tendsto (fun k ↦ iteratedFDeriv ℝ r
      (fun y ↦ bUk (G.embedding k) q a b (p.1, y)) p.2)
      atTop (𝓝 (iteratedFDeriv ℝ r (fun y ↦ G.limit.carrier.ahT q
        (fun t x v w ↦ (G.limit.flow.metric t).inner x v w) a b (p.1, y)) p.2)) := by
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := ℝ) (fun _ : Fin r ↦
      ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin n)))
  have h := P.continuous.continuousAt.tendsto.comp
    (G.jZ5 q r a b p ht hp)
  have hlim : iteratedFDeriv ℝ r (fun y ↦ G.limit.carrier.ahT q
      (fun t x v w ↦ (G.limit.flow.metric t).inner x v w) a b (p.1, y)) p.2 =
      P (iteratedFDeriv ℝ r (G.limit.carrier.ahT q
        (fun t x v w ↦ (G.limit.flow.metric t).inner x v w) a b) p) := by
    ext v
    exact Poincare.Analysis.bPq _
      (G.iCx q a b p ht hp) r v
  rw [← hlim] at h
  apply h.congr'
  filter_upwards [bq5 ht,
    G.f0E ((extChartAt (𝓡 n) q).symm p.2)] with k hkt hkx
  ext v
  exact (Poincare.Analysis.bPq _
    ((G.embedding k).mc9 (G.ae9 k)
      q a b p hkt ht ⟨hp, hkx⟩) r v).symm
end ahf
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
namespace Cylinder
variable {F : uO.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I J : Set ℝ} {U V : Set C.carrier}
noncomputable def restrict
    (e : abI F C origin scale I U)
    (hJI : J ⊆ I) (hVU : V ⊆ U) :
    abI F C origin scale J V :=
  e.restrict hJI hVU
@[simp] theorem afoR
    (e : abI F C origin scale I U)
    (hJI : J ⊆ I) (hVU : V ⊆ U) (s : ℝ) (hs : s ∈ J) (x : C.carrier) :
    (restrict e hJI hVU).aaF s hs x = e.aaF s (hJI hs) x := rfl
@[simp] theorem afoS
    (e : abI F C origin scale I U)
    (hJI : J ⊆ I) (hVU : V ⊆ U) (s : ℝ) (hs : s ∈ J) (x : C.carrier)
    (v w : Qd (𝓡 3) x) :
    (restrict e hJI hVU).abL s hs x v w =
      e.abL s (hJI hs) x v w := rfl
end Cylinder
theorem p78 {T' T : ℝ} (h : T' < T) :
    Set.Icc (-T') 0 ⊆ Set.Ioc (-T) 0 := by
  intro t ht
  exact ⟨(neg_lt_neg h).trans_le ht.1, ht.2⟩
namespace bDy
variable {S : aew.{u}} {k : ℕ} {A T kappa r₀ : ℝ}
noncomputable def bMU (e : bAW S k A T kappa r₀)
    {T' : ℝ} (h : T' < T) :
    abI (S.flow k) ((S.flow k).slice (S.base k).1)
      (S.base k).1 (S.scale k) (Set.Icc (-T') 0) (S.aj2 k A) :=
  Cylinder.restrict e.embedding (p78 h) Set.Subset.rfl
theorem mfU (e : bAW S k A T kappa r₀)
    {T' : ℝ} (h : T' < T) (h₀ : 0 ∈ Set.Icc (-T') 0)
    (x : ((S.flow k).slice (S.base k).1).carrier) (hx : x ∈ S.aj2 k A) :
    (bMU e h).aaF 0 h₀ x =
      (⟨(S.base k).1, x⟩ : (S.flow k).point) :=
  e.aL2 _ x hx
theorem yM3 (e : bAW S k A T kappa r₀)
    {T' : ℝ} (h : T' < T) (s : ℝ) (hs : s ∈ Set.Icc (-T') 0)
    (x : ((S.flow k).slice (S.base k).1).carrier) (hx : x ∈ S.aj2 k A) :
    chx (S.flow k)
      ((bMU e h).aaF s hs x) kappa r₀ :=
  e.asd s _ x hx
end bDy
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
noncomputable def yQZ
    {s' s : ℝ} {T0 : ℝ≥0∞} {yQ0 : ℕ → Set ℝ}
    {S : auw 3 s' s}
    (G : adL S)
    (axR : ∀ k, bY 3 (S.carrier k).carrier (yQ0 k))
    (F : bY 3 G.f9.carrier (acV T0))
    {bGu : ℝ} (iDF : bGu < 0)
    (j1b : bGu ∈ acV T0)
    (hcomplete : G.f9.aio (F.metric bGu))
    (kq : ∀ A : ℝ, 0 < A → ENNReal.ofReal A < T0 →
      ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc (-A) 0,
        ∀ x : (S.carrier k).carrier,
          ((axR k).connection t).iQ x ≤ B)
    (aiA : ∀ᶠ k : ℕ in atTop,
      ((axR k).connection 0).aF (S.flow k).base = 1)
    (a0E : ∀ t ∈ acV T0,
      ∀ x : G.f9.carrier,
      Tendsto (fun k => ((axR (G.subsequence k)).connection t).aF
        (((G.embedding k).toFun (0, x)).2)) atTop
        (𝓝 ((F.connection t).aF x)) ∧
      Tendsto (fun k => ((axR (G.subsequence k)).connection t).iQ
        (((G.embedding k).toFun (0, x)).2)) atTop
        (𝓝 ((F.connection t).iQ x)) ∧
      (F.connection t).aaO x) :
    akC.{0} (acV T0) := by
  have hbound (A : ℝ) (hA : 0 < A) (hAT : ENNReal.ofReal A < T0) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (-A) 0,
        ∀ x : G.f9.carrier,
          (F.connection t).iQ x ≤ K := by
    obtain ⟨B, hB⟩ := kq A hA hAT
    refine ⟨max B 0, le_max_right B 0, ?_⟩
    intro t ht x
    apply le_trans _ (le_max_left B 0)
    apply le_of_tendsto
      (a0E t (iDA hAT ht) x).2.1
    filter_upwards [G.ahP.tendsto_atTop.eventually hB] with k hk
    exact hk t ht (((G.embedding k).toFun (0, x)).2)
  have p9E : Icc bGu 0 ⊆ acV T0 := by
    simpa only [neg_neg] using iDA j1b.2
  have hzero : (0 : ℝ) ∈ acV T0 :=
    p9E ⟨iDF.le, le_rfl⟩
  have yQ1 (t : ℝ) (ht : t ∈ acV T0)
      (ht0 : t < 0) : G.f9.aio (F.metric t) := by
    let O : Set ℝ := {z | ENNReal.ofReal (-z) < T0}
    have hO : IsOpen O :=
      isOpen_Iio.preimage (ENNReal.continuous_ofReal.comp continuous_neg)
    have hmO : min bGu t ∈ O := by
      change ENNReal.ofReal (-(min bGu t)) < T0
      rcases le_total bGu t with h | h
      · rw [min_eq_left h]
        exact j1b.2
      · rw [min_eq_right h]
        exact ht.2
    obtain ⟨l, hl, hlO⟩ := Filter.Eventually.exists_lt (hO.mem_nhds hmO)
    have yQ4 : l < bGu := hl.trans_le (min_le_left bGu t)
    have hlt : l < t := hl.trans_le (min_le_right bGu t)
    have hl0 : l < 0 := yQ4.trans iDF
    have hlT : ENNReal.ofReal (-l) < T0 := hlO
    let r : ℝ := max bGu t / 2
    have cbd : max bGu t < 0 := max_lt iDF ht0
    have gIt : max bGu t < r := by dsimp only [r]; linarith
    have hr0 : r < 0 := by dsimp only [r]; linarith
    have afo8 : bGu < r := (le_max_left bGu t).trans_lt gIt
    have htr : t < r := (le_max_right bGu t).trans_lt gIt
    let a : ℝ := l - bGu
    let b : ℝ := r - bGu
    have ha : a < 0 := by dsimp only [a]; linarith
    have hb : 0 < b := by dsimp only [b]; linarith
    have hab : a < b := ha.trans hb
    have aar (z : ℝ) (hz : z ∈ Ioo a b) : z + bGu ∈ Icc l 0 := by
      constructor
      · dsimp only [a] at hz
        linarith [hz.1]
      · dsimp only [b] at hz
        linarith [hz.2]
    have abC : Icc l 0 ⊆ acV T0 := by
      simpa only [neg_neg] using iDA hlT
    have a5l : (fun z : ℝ => z + bGu) '' Ioo a b ⊆
        acV T0 := by
      rintro _ ⟨z, hz, rfl⟩
      exact abC (aar z hz)
    have yQ5 : (Ioo a b).Nontrivial := by
      refine ⟨(2 * a + b) / 3, ⟨?_, ?_⟩,
        (a + 2 * b) / 3, ⟨?_, ?_⟩, ?_⟩ <;> linarith
    let gLJ : bY 3 G.f9.carrier (Ioo a b) :=
      F.translate bGu a5l ordConnected_Ioo yQ5
    let mgV : anZ 3 a b G.f9 :=
      G.f9.beo gLJ G.m4.base (Subset.refl _) hab
    have jRJ (z : ℝ) : mgV.w9 z = F.metric (z + bGu) := rfl
    have yQ6 : G.f9.aio (mgV.w9 0) := by
      rw [jRJ, zero_add]
      exact hcomplete
    obtain ⟨K, hK, hKl⟩ := hbound (-l) (by linarith) hlT
    simp only [neg_neg] at hKl
    have akj := mgV.jyC ⟨ha, hb⟩
      yQ6 (fun _ _ => ⟨K, hK, by
        intro _ _ z hz x _
        change (F.connection (z + bGu)).iQ x ≤ K
        exact hKl (z + bGu) (aar z hz) x⟩)
      (t - bGu) (show t - bGu ∈ Ioo a b from ⟨by
        dsimp only [a]
        linarith, by
        dsimp only [b]
        linarith⟩)
    simpa only [jRJ, sub_add_cancel] using akj
  have yP : G.f9.aio (F.metric 0) := by
    obtain ⟨K, hK, p9F⟩ := hbound (-bGu) (by linarith) j1b.2
    simp only [neg_neg] at p9F
    exact p70
      G.f9 F G.m4.base iDF.le p9E hcomplete
      (fun _ _ => ⟨K, hK, fun t ht x _ => p9F t ht x⟩)
  have hbase (k : ℕ) : ((G.embedding k).toFun (0, G.m4.base)).2 =
      (S.flow (G.subsequence k)).base := congrArg Prod.snd (G.ay7 k)
  have hone : Tendsto
      (fun k => ((axR (G.subsequence k)).connection 0).aF
        (((G.embedding k).toFun (0, G.m4.base)).2)) atTop (𝓝 (1 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [G.ahP.tendsto_atTop.eventually aiA] with k hk
    rw [hbase]
    exact hk.symm
  have mgB : (F.connection 0).aF G.m4.base = 1 :=
    tendsto_nhds_unique (a0E 0 hzero G.m4.base).1 hone
  exact {
    carrier := G.f9
    connectedSpace := connectedSpace_iff_univ.mpr G.f9.connected
    base := G.m4.base
    flow := F
    zero_mem := hzero
    bC9 := mgB
    complete := by
      intro t ht
      by_cases ht0 : t = 0
      · subst t
        exact yP
      · exact yQ1 t ht (lt_of_le_of_ne ht.1 ht0)
    au2 := fun t ht x => (a0E t ht x).2.2
    c2X := by
      intro I hI hIJ
      obtain ⟨l, hl⟩ := (hI.insert bGu).exists_isLeast (insert_nonempty bGu I)
      have hl0 : l < 0 := (hl.2 (mem_insert bGu I)).trans_lt iDF
      have hlJ : l ∈ acV T0 := by
        rcases hl.1 with rfl | hlI
        · exact j1b
        · exact hIJ hlI
      obtain ⟨K, hK, hKl⟩ := hbound (-l) (by linarith) hlJ.2
      simp only [neg_neg] at hKl
      refine ⟨K, hK, fun t ht x => ?_⟩
      rw [abs_of_nonneg (show 0 ≤ (F.connection t).iQ x from
        Real.sqrt_nonneg _)]
      exact hKl t ⟨hl.2 (mem_insert_of_mem bGu ht), (hIJ ht).1⟩ x }
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
noncomputable def yO0
    {T tau B : ℝ} (kB : 0 < tau) (b5j : tau < T)
    {S : auw 3 (-T / 2) (T / 2)}
    (G : adL S)
    (axR : ∀ k, bY 3 (S.carrier k).carrier (Icc (-T) 0))
    (F : bY 3 G.f9.carrier (Icc (-tau) 0))
    (aya : ∀ t ∈ Ico (-tau) 0,
      F.metric t = G.m4.flow.metric (t + T / 2))
    (hcomplete : ∀ s ∈ Ioo (-T / 2) (T / 2),
      G.f9.aio (G.m4.w9 s))
    (kq : ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc (-tau) 0,
      ∀ x : (S.carrier k).carrier,
        ((axR k).connection t).iQ x ≤ B)
    (aiA : ∀ᶠ k : ℕ in atTop,
      ((axR k).connection 0).aF (S.flow k).base = 1)
    (a0E : ∀ t ∈ Icc (-tau) 0, ∀ x : G.f9.carrier,
      Tendsto (fun k => ((axR (G.subsequence k)).connection t).aF
        (((G.embedding k).toFun (0, x)).2)) atTop
        (𝓝 ((F.connection t).aF x)) ∧
      Tendsto (fun k => ((axR (G.subsequence k)).connection t).iQ
        (((G.embedding k).toFun (0, x)).2)) atTop
        (𝓝 ((F.connection t).iQ x)) ∧
      (F.connection t).aaO x) :
    akC.{0} (Icc (-tau) 0) := by
  let K : ℝ := max B 0
  have hK : 0 ≤ K := le_max_right B 0
  have hbound (t : ℝ) (ht : t ∈ Icc (-tau) 0) (x : G.f9.carrier) :
      (F.connection t).iQ x ≤ K := by
    apply le_trans _ (le_max_left B 0)
    apply le_of_tendsto (a0E t ht x).2.1
    filter_upwards [G.ahP.tendsto_atTop.eventually kq] with k hk
    exact hk t ht (((G.embedding k).toFun (0, x)).2)
  have hzero : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨by linarith, le_rfl⟩
  have hbase (k : ℕ) : ((G.embedding k).toFun (0, G.m4.base)).2 =
      (S.flow (G.subsequence k)).base := congrArg Prod.snd (G.ay7 k)
  have hone : Tendsto
      (fun k => ((axR (G.subsequence k)).connection 0).aF
        (((G.embedding k).toFun (0, G.m4.base)).2)) atTop (𝓝 (1 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [G.ahP.tendsto_atTop.eventually aiA] with k hk
    rw [hbase]
    exact hk.symm
  have mgB : (F.connection 0).aF G.m4.base = 1 :=
    tendsto_nhds_unique (a0E 0 hzero G.m4.base).1 hone
  have p8V (t : ℝ) (ht : t ∈ Ico (-tau) 0) :
      G.f9.aio (F.metric t) := by
    rw [aya t ht]
    exact hcomplete (t + T / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have yP : G.f9.aio (F.metric 0) :=
    p70 G.f9 F G.m4.base
      (show -tau ≤ 0 by linarith) (Subset.refl _)
      (p8V (-tau) ⟨le_rfl, by linarith⟩)
      (fun _ _ => ⟨K, hK, fun t ht x _ => hbound t ht x⟩)
  exact {
    carrier := G.f9
    connectedSpace := connectedSpace_iff_univ.mpr G.f9.connected
    base := G.m4.base
    flow := F
    zero_mem := hzero
    bC9 := mgB
    complete := by
      intro t ht
      by_cases ht0 : t = 0
      · subst t
        exact yP
      · exact p8V t ⟨ht.1, lt_of_le_of_ne ht.2 ht0⟩
    au2 := fun t ht x => (a0E t ht x).2.2
    c2X := by
      intro I _hI hIJ
      refine ⟨K, hK, fun t ht x => ?_⟩
      rw [abs_of_nonneg (show 0 ≤ (F.connection t).iQ x from
        Real.sqrt_nonneg _)]
      exact hbound t (hIJ ht) x }
end PoincareMT.M30
end
section
universe u
namespace PoincareMT
structure b6R : Prop where
  m04 : kD.{u}
  m06 : b6A.{u}
  m07 : ∀ {T' T : ℝ} (H : axa 3 T' T),
    Nonempty (b17 H)
  m29 : iyl.{u}
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure iyZ
    (S : aew.{u}) where
  ccl : ℝ
  ccl_pos : 0 < ccl
  convergence : Nonempty (ab9 S
    (Set.Icc (-ccl) 0))
structure ewi
    (S : aew.{u})
    (kappa r₀ : ℝ) (T₀ : ℝ≥0∞) where
  convergence : ab9 S (acV T₀)
  asd : gLq convergence.limit kappa r₀
  fU1 : ∀ h : T₀ = ⊤,
    Nonempty (cS4 (h ▸ convergence.limit) kappa)
def mfd (l8 : ℝ) : Prop :=
  ∀ (S : aew.{u})
    (epsilon C kappa r₀ mu : ℝ),
    epsilon ≤ l8 →
    bf6 S epsilon C kappa r₀ mu →
    Nonempty (iyZ S)
def eTw (l8 : ℝ) : Prop :=
  ∀ (S : aew.{u})
    (epsilon C kappa r₀ mu : ℝ) (T₀ : ℝ≥0∞),
    epsilon ≤ l8 →
    cS5 S epsilon C kappa r₀ mu T₀ →
    Nonempty (ewi S kappa r₀ T₀)
structure isB : Prop where
  lVl : ∀ (S : aew.{u}) (T₀ : ℝ≥0∞),
    ddw S T₀ →
    Nonempty (ab9 S (acV T₀))
  limits : ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
    mfd.{u} l8 ∧ eTw.{u} l8
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qe M]
  [Qi (Qa ℝ (Fin 3)) M]
  [Qm (𝓡 3) ∞ M] [Jb M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
omit [T2Space M] in
theorem nJ.gCC (cap : nJ g) :
    1 < cap.aan := by
  obtain ⟨p, hp⟩ := cap.aA1
  have hmem := cap.aWy hp
  have hpos := cap.ahx p hmem
  have hlt := cap.cSp hmem hmem
  nlinarith
namespace aFB
omit [Jb M] [BorelSpace M] [T2Space M] [T3Space M] in
private theorem o93 (D D' : aO g) :
    D.aF = D'.aF :=
  funext (D.aMm D')
omit [Jb M] [BorelSpace M] [T2Space M] [T3Space M] in
private theorem v6q (D D' : aO g) (x : M) :
    D.laplacian D.aF x + 2 * D.z6 x =
      D'.laplacian D'.aF x + 2 * D'.z6 x := by
  rw [o93 D D', D.kKl D']
  simp only [aO.z6, aO.e4, D.bHY D']
noncomputable def o94 (N : d9 g) (D : aO g) :
    d9 g :=
  { N with
    connection := D
    aiy := by rw [← N.connection.aMm D]; exact N.aiy
    aye := by rw [← N.connection.aMm D]; exact N.aye }
noncomputable def d96 (cap : nJ g) (D : aO g) :
    nJ g := by
  have hscalar := o93 cap.connection D
  have hsup (X : Set M) : aem g cap.connection X =
      aem g D X := by simp only [aem, hscalar]
  refine { cap with
    connection := D
    j9 := o94 cap.j9 D
    baK := rfl
    tZ := o94 cap.tZ D
    bq1 := rfl
    ahx := ?_
    aPT := ?_
    aKj := ?_
    aUB := ?_
    a28 := ?_
    aND := ?_
    aUC := ?_ }
  · simpa only [hscalar] using cap.ahx
  · simpa only [hsup] using cap.aPT
  · simpa only [hscalar] using cap.aKj
  · simpa only [hsup] using cap.aUB
  · simpa only [hsup] using cap.a28
  · simpa only [aje, hscalar] using cap.aND
  · obtain ⟨b, hb, hbound⟩ := cap.aUC
    refine ⟨b, hb, fun x hx => ?_⟩
    have h := hbound x hx
    rw [v6q cap.connection D] at h
    simpa only [hscalar] using h
variable [SecondCountableTopology M] [ConnectedSpace M]
noncomputable def jJS (K : oz 3 M) {t epsilon C : ℝ}
    (ht : t ≤ 0) (cap : nJ (K.flow.metric t))
    (hepsilon : cap.epsilon = epsilon) (hconstant : cap.aan ≤ C) :
    dcn K t epsilon C := by
  let cbA := d96 cap (K.flow.connection t)
  have hC : 0 < C := cap.axN.trans_le hconstant
  let p := cbA.aA1.choose
  have hp : p ∈ cbA.core := cbA.aA1.choose_spec
  refine {
    agF := ht
    epsilon_pos := hepsilon ▸ cap.epsilon_pos
    an2 := hC
    cap := cbA
    aPS := hepsilon
    aan := hconstant
    center := p
    eu0 := hp
    ahx := cbA.ahx
    jJK := ?_
    aKj := ?_
    aUB := ?_
    aND := ?_
    aUC := ?_
    lCe := ?_ }
  · exact cbA.aPT.trans_le (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hconstant
        (Real.rpow_nonneg cbA.c1T.le _)))
  · intro x hx y hy
    exact (cbA.cSp hx hy).le.trans
      (mul_le_mul_of_nonneg_right hconstant (cbA.ahx x hx).le)
  · apply cbA.aUB.le.trans
    rw [← ENNReal.ofReal_rpow_of_pos cbA.c1T]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hconstant) le_rfl
  · obtain ⟨b, hb, hbound⟩ := cbA.aND
    intro x hx
    exact (hbound x hx).trans (mul_le_mul_of_nonneg_right
      (hb.le.trans hconstant) (Real.rpow_nonneg (cbA.ahx x hx).le _))
  · obtain ⟨b, hb, hbound⟩ := cbA.aUC
    intro x hx
    exact (hbound x hx).trans
      (mul_le_mul_of_nonneg_right (hb.le.trans hconstant) (sq_nonneg _))
  · intro y hy
    refine ⟨cbA.ajj y, cbA.aOC y hy,
      cbA.a28 y hy,
      Set.Subset.trans subset_closure (cbA.aZP y hy),
      cbA.boL y hy, ?_⟩
    obtain ⟨b, hb, hbound⟩ := cbA.bkV
    apply le_trans (b := ENNReal.ofReal (b * cbA.ajj y ^ 3)) ?_ (hbound y hy)
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (cbA.aOC y hy).le _)
    exact ((inv_le_inv₀ hC cbA.axN).2 hconstant).trans hb.le
noncomputable def jJT (K : oz 3 M)
    {t epsilon C : ℝ} (ht : t ≤ 0)
    (iG : aKh (K.flow.metric t))
    (hcap : iG.cap.epsilon = epsilon) (ajU : iG.iG.epsilon = epsilon)
    (hconstant : iG.cap.aan ≤ C)
    (awx : ∀ x ∈ iG.iG.carrier,
      ∃ N : amh K t epsilon, N.center = x)
    (oL : iG.carrier = Set.univ) :
    do6 K t epsilon C :=
  { agF := ht
    epsilon_pos := hcap ▸ iG.cap.epsilon_pos
    an2 := iG.cap.axN.trans_le hconstant
    carrier := iG.carrier
    cap := jJS K ht iG.cap hcap hconstant
    iG := iG.iG
    v5S := iG.dbn
    iG_carrier := iG.iG_subset
    aCZ_union := iG.aCZ_union
    connected := iG.connected
    aJb_side := iG.aJb_side
    aJb := {
      b1q := iG.aJb.b1q
      iG_tail := iG.aJb.iG_tail
      cl8 := iG.aJb.cl8 }
    iG_epsilon := ajU
    fjL := awx
    lCl := rfl
    aCZ_univ := oL }
end aFB
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure bvZ where
  metric : ℝ → RiemannianMetric 2 aZ
  connection : ∀ t, aO (metric t)
  round : ∀ t, t ≤ 0 → aC7 (metric t) (connection t)
  v54 : ∀ t, t ≤ 0 → ∀ x : aZ,
    ∀ v w : Qd (𝓡 2) x,
      (metric t).inner (-x)
        (mfderiv (𝓡 2) (𝓡 2) (fun y : aZ => -y) x v)
        (mfderiv (𝓡 2) (𝓡 2) (fun y : aZ => -y) x w) =
        (metric t).inner x v w
noncomputable def bvZ.bmR (F : bvZ)
    (t : ℝ) (p : aZ × ℝ)
    (v w : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) p) : ℝ :=
  (F.metric t).inner p.1 v.1 w.1 + v.2 * w.2
variable {M : Type u} [Qe M]
  [Qi (Qa ℝ (Fin 3)) M]
  [Qm (𝓡 3) ∞ M] [Jb M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
structure bfV (K : oz 3 M) where
  sphere : bvZ
  identification : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
    (aZ × ℝ) M ∞
  bTz : ∀ t, t ≤ 0 → ∀ p : aZ × ℝ,
    ∀ v w : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) p,
      (K.flow.metric t).inner (identification p)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) identification p v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) identification p w) =
        sphere.bmR t p v w
structure bvY (K : oz 3 M) where
  sphere : bvZ
  cover : aZ × ℝ → M
  a5J : Function.Surjective cover
  aY4 : Qu ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ cover
  bTA : ∀ p q, cover p = cover q ↔ q = p ∨ q = (-p.1, p.2)
  do8 : M ≃ₜ (aSh × ℝ)
  jJN : ∀ p, do8 (cover p) = (Quotient.mk' p.1, p.2)
  bTz : ∀ t, t ≤ 0 → ∀ p : aZ × ℝ,
    ∀ v w : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) p,
      (K.flow.metric t).inner (cover p)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) cover p v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) cover p w) =
        sphere.bmR t p v w
noncomputable def a0N (p : aZ × ℝ) : aZ × ℝ :=
  (-p.1, -p.2)
structure ais (K : oz 3 M) where
  sphere : bvZ
  cmR : Qq ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
    ∞ a0N
  fSp : ∀ p, a0N p ≠ p
  fSq : ∀ t, t ≤ 0 → ∀ p : aZ × ℝ,
    ∀ v w : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) p,
      sphere.bmR t (a0N p)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
          a0N p v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
          a0N p w) = sphere.bmR t p v w
  cover : aZ × ℝ → M
  a5J : Function.Surjective cover
  aY4 : Qu ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ cover
  bTA : ∀ p q,
    cover p = cover q ↔ q = p ∨ q = a0N p
  bTz : ∀ t, t ≤ 0 → ∀ p : aZ × ℝ,
    ∀ v w : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) p,
      (K.flow.metric t).inner (cover p)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) cover p v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) cover p w) =
        sphere.bmR t p v w
  puncture : akp
  jJO : M ≃ₜ byA puncture
  eR4 : ata M puncture Set.univ
structure o9I (K : oz 3 M) where
  group : Type u
  imt : Fintype group
  imu : Group group
  representation : group → Matrix (Fin 4) (Fin 4) ℝ
  v55 : representation 1 = 1
  v56 : ∀ a b, representation (a * b) = representation a * representation b
  lCp : ∀ a,
    (representation a).transpose * representation a = 1
  lCq : ∀ a, (representation a).det = 1
  action : group → vG → vG
  lCr : ∀ a x, (action a x).1 = Matrix.mulVec (representation a) x.1
  v57 : ∀ x, action 1 x = x
  v58 : ∀ a b x, action (a * b) x = action a (action b x)
  imv : ∀ a x, action a x = x → a = 1
  cSo : ∀ a, Qq (𝓡 3) (𝓡 3) ∞ (action a)
  cover : vG → M
  a5J : Function.Surjective cover
  aY4 : Qu (𝓡 3) (𝓡 3) ∞ cover
  bTA : ∀ x y, cover x = cover y ↔ ∃ a, action a x = y
  metric : ℝ → RiemannianMetric 3 vG
  connection : ∀ t, aO (metric t)
  round : ∀ t, t ≤ 0 → aC7 (metric t) (connection t)
  v59 : ∀ t, t ≤ 0 → ∀ a, ∀ x : vG,
    ∀ v w : Qd (𝓡 3) x,
      (metric t).inner (action a x)
        (mfderiv (𝓡 3) (𝓡 3) (action a) x v)
        (mfderiv (𝓡 3) (𝓡 3) (action a) x w) = (metric t).inner x v w
  bTz : ∀ t, t ≤ 0 → ∀ x : vG,
    ∀ v w : Qd (𝓡 3) x,
      (K.flow.metric t).inner (cover x)
        (mfderiv (𝓡 3) (𝓡 3) cover x v)
        (mfderiv (𝓡 3) (𝓡 3) cover x w) = (metric t).inner x v w
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
variable {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type*} [∀ k, Ji (M k)]
    [∀ k, Qi (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qm (𝓡 n) ∞ (M k)]
    {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
      (𝓝 (D i j (x, y))))
    (L : ι → ℝ≥0) (he : ∀ k i, Jc (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, Qi (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, Qu (𝓡 n) (𝓡 n) ∞ (e k i))
include hD he hc jG hopen hconn hsmooth in
theorem mfv
    {J : Set ℝ} (t₀ : ℝ) (ht₀ : t₀ ∈ J)
    (g : ∀ k, ℝ → RiemannianMetric n (M k))
    (B : ι → ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : ∀ t ∈ J, ∀ i, TendstoLocallyUniformlyOn
      (fun k => (g k t).c7 (aeT U hU (e k i)))
      (fun x => B i (t, x)) atTop (U i))
    (aHj : ∀ i, Qf ℝ ∞ (B i) (J ×ˢ U i))
    (daA : ∀ t ∈ J, ∀ i x, x ∈ U i → ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop,
      ∀ v, a * ‖v‖ ^ 2 ≤
        (g k t).c7 (aeT U hU (e k i)) x v v)
    (hbound : ∀ i j, ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x)))) :
    letI : ∀ i, Qi (Qa ℝ (Fin n)) (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ i, Qm (𝓡 n) ∞ (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
    letI : ∀ i, Jj (Piece U i) := fun i => (hU i).locallyCompactSpace
    let O := a7W hD L he c hc jG hopen hconn
    let hO := cIh U hU hD L he c hc jG hopen hconn hsmooth hbound
    letI := atE U hU O
    letI := aQU U hU O hO
    ∃ (ayB : ℝ → ∀ i, a7w U hU i)
      (lV : ∀ t, bK7 U hU O (ayB t)),
      (∀ t ∈ J, ∀ i (x : Piece U i) v w, (ayB t i).inner x v w = B i (t, x) v w) ∧
      (∀ i, RiemannianMetric.ahF (fun t => ayB t i) J) ∧
      RiemannianMetric.ahF
        (fun t => bof U hU O hO (ayB t) (lV t)) J := by
  classical
  let : ∀ i, Qi (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, Qm (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, Jj (Piece U i) := fun i => (hU i).locallyCompactSpace
  let O := a7W hD L he c hc jG hopen hconn
  let hO := cIh U hU hD L he c hc jG hopen hconn hsmooth hbound
  let := atE U hU O
  let := aQU U hU O hO
  have hex : ∀ t : J, ∃ cRp : ∀ i, a7w U hU i,
      (∀ i (x : Piece U i) v w, (cRp i).inner x v w = B i (t, x) v w) ∧
      bK7 U hU O cRp := by
    intro t
    apply jBk U hU hD L he c hc jG hopen hconn
      hsmooth (fun k => g k t) (fun i x => B i (t, x)) (hB t t.property) ?_
      (daA t t.property) hbound
    intro i
    have hmap : Ql ℝ ∞
        (fun x : Qa ℝ (Fin n) => ((t : ℝ), x)) :=
      contDiff_const.prodMk contDiff_id
    have hmaps : MapsTo (fun x : Qa ℝ (Fin n) => ((t : ℝ), x))
        (U i) (J ×ˢ U i) := fun _ hx => ⟨t.property, hx⟩
    exact (aHj i).comp hmap.contDiffOn hmaps
  choose cRp znE qkz using hex
  let ayB : ℝ → ∀ i, a7w U hU i := fun t =>
    if ht : t ∈ J then cRp ⟨t, ht⟩ else cRp ⟨t₀, ht₀⟩
  have hcoeff : ∀ t ∈ J, ∀ i (x : Piece U i) v w,
      (ayB t i).inner x v w = B i (t, x) v w := by
    intro t ht i x v w
    simpa only [ayB, dif_pos ht] using znE ⟨t, ht⟩ i x v w
  have lV : ∀ t, bK7 U hU O (ayB t) := by
    intro t
    by_cases ht : t ∈ J
    · simpa only [ayB, dif_pos ht] using qkz ⟨t, ht⟩
    · simpa only [ayB, dif_neg ht] using qkz ⟨t₀, ht₀⟩
  have acg : ∀ i, RiemannianMetric.ahF (fun t => ayB t i) J := by
    intro i
    exact idO U hU i
      (fun t => ayB t i) (B i) (aHj i) (fun t ht => hcoeff t ht i)
  refine ⟨ayB, lV, hcoeff, acg, ?_⟩
  exact qkq U hU O hO (fun i t => ayB t i) acg lV
end PoincareMT.adN
end
section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal ContDiff Manifold
namespace PoincareMT.adN
theorem zos
    {d : ℕ} {Q : Type*} [Ji Q]
    {U : Set (Qa ℝ (Fin d))} (hU : IsOpen U) [Nonempty U]
    {q : U → Q} (hq : Topology.IsOpenEmbedding q)
    {M : ℕ → Type*} [∀ k, Ji (M k)]
    {e : ∀ k, U → M k} (he : ∀ k, Topology.IsOpenEmbedding (e k))
    {L : ℝ≥0} (hL : ∀ k, Jc L (e k))
    {c : ℝ} (hc : 0 < c)
    (jG : ∀ k x y, c * dist x y ≤ dist (e k x) (e k y))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    {V A A' : Set Q} (hV : IsOpen V) (hA : Qg A) (hA' : Qg A')
    (hAA' : A ⊆ interior A') (ezi : A' ⊆ V)
    {C : Set U} (hC : Qg C) {F : ∀ k, Q → M k}
    (hF : ∀ᶠ k in atTop, Topology.IsOpenEmbedding (fun x : V => F k x))
    (hdist : Qn
      (fun k (p : Q × U) => dist (F k p.1) (e k p.2))
      (fun p => dist p.1 (q p.2)) atTop (A' ×ˢ C))
    (hlocal : let u := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      let r := fun k y => Subtype.val (Function.invFun (e k) (F k (q (u.symm y))))
      ∀ x ∈ Subtype.val '' (q ⁻¹' V), ∃ W : Set (Qa ℝ (Fin d)),
        IsOpen W ∧ x ∈ W ∧ ∀ᶠ k in atTop, Qf ℝ ∞ (r k) W)
    (nQ : let u := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      let r := fun k y => Subtype.val (Function.invFun (e k) (F k (q (u.symm y))))
      ∀ m B, Qg B → B ⊆ Subtype.val '' (q ⁻¹' V) → Qn
        (fun k => iteratedFDeriv ℝ m (r k)) (iteratedFDeriv ℝ m id) atTop B) :
    ∃ a : ℕ → Qa ℝ (Fin d) ≃ₜ Qa ℝ (Fin d),
      (∀ m B, Qg B → Qn
        (fun k => iteratedFDeriv ℝ m (a k)) (iteratedFDeriv ℝ m id) atTop B) ∧
      ∀ᶠ k in atTop, Ql ℝ ∞ (a k) ∧ Ql ℝ ∞ (a k).symm ∧
        (a k) '' U = U ∧ ∃ G : Q → M k,
          Topology.IsOpenEmbedding (fun x : (interior A ∪ q '' interior C : Set Q) => G x) ∧
          EqOn G (F k) (interior A) ∧
          ∀ y ∈ interior C, G (q y) = e k
            (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm (a k y)) := by
  classical
  let : Jj U := hU.locallyCompactSpace
  let u := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  let r := fun k y => Subtype.val (Function.invFun (e k) (F k (q (u.symm y))))
  let W : Set (Qa ℝ (Fin d)) := Subtype.val '' (q ⁻¹' V)
  have hW : IsOpen W := hU.isOpenEmbedding_subtypeVal.isOpenMap _ (hV.preimage hq.continuous)
  let K := C ∩ q ⁻¹' A'
  have hK : Qg K := hC.inter_right (hA'.isClosed.preimage hq.continuous)
  have akM : Qn (fun k y => dist (F k (q y)) (e k y))
      (fun _ => 0) atTop K := by
    have h := (hdist.comp (fun y : U => (q y, y))).mono
      (show K ⊆ (fun y : U => (q y, y)) ⁻¹' (A' ×ˢ C) from fun _ hy => ⟨hy.2, hy.1⟩)
    simpa only [Function.comp_def, dist_self] using h
  have hreach := llR
    hL hc jG he hconn hK akM
  have hKW : Subtype.val '' K ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_image_of_mem Subtype.val (ezi hy.2)
  obtain ⟨W', S, _, eXW, _, _, hSW, a, ha, bDe⟩ :=
    zoy hW (hK.image continuous_subtype_val) hKW hlocal nQ
  have hSU : S ⊆ U := hSW.trans (by rintro _ ⟨y, _, rfl⟩; exact y.property)
  have hau : ∀ᶠ k in atTop, (a k) '' U = U := ha.mono fun _ hk => hk.2.2.2.2.2 U hSU
  let b : ℕ → U → U := fun k y => u.symm (a k y)
  have atC : ∀ᶠ k in atTop, ∀ y : U,
      (b k y : Qa ℝ (Fin d)) = a k y := by
    filter_upwards [hau] with k hk y
    have hay : a k y ∈ U := hk.subset ⟨y, y.property, rfl⟩
    exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_right_inv
      (f := (Subtype.val : U → Qa ℝ (Fin d)))
      (h := hU.isOpenEmbedding_subtypeVal) ⟨⟨a k y, hay⟩, rfl⟩
  have hb : Qn b id atTop C := by
    have hzero : Qn (fun k => (a k : _ → _)) id atTop (Subtype.val '' C) := by
      simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
        (ContinuousMultilinearMap.uniformContinuous_eval_const
          (0 : Fin 0 → Qa ℝ (Fin d))).comp_tendstoUniformlyOn
          (bDe 0 _ (hC.image continuous_subtype_val))
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [atC, Metric.tendstoUniformlyOn_iff.mp hzero ε hε] with k hk cQ y hy
    change dist (y : Qa ℝ (Fin d)) (b k y : Qa ℝ (Fin d)) < ε
    rw [hk y]
    exact cQ y (mem_image_of_mem Subtype.val hy)
  have hagree : ∀ᶠ k in atTop, ∀ y ∈ C, q y ∈ A' → e k (b k y) = F k (q y) := by
    filter_upwards [ha, atC, hreach] with k hk hbv hr y hy iGd
    have hay : a k (y : Qa ℝ (Fin d)) = r k y :=
      hk.2.2.1 (eXW (mem_image_of_mem Subtype.val ⟨hy, iGd⟩))
    have huy : u.symm (y : Qa ℝ (Fin d)) = y :=
      u.left_inv (mem_univ y)
    have hby : b k y = Function.invFun (e k) (F k (q y)) := by
      apply Subtype.ext
      rw [hbv y, hay]
      simp only [r, huy]
    rw [hby]
    exact Function.invFun_eq (hr y ⟨hy, iGd⟩)
  have hinj : ∀ᶠ k in atTop, InjOn (F k) V := hF.mono fun k hk x hx y hy hxy =>
    congrArg Subtype.val (hk.injective (show F k (⟨x, hx⟩ : V) = F k (⟨y, hy⟩ : V) from hxy))
  have hident := zn6 hq.continuous hA hC hAA' ezi
    hinj (zn3 hL
      (hdist.mono (prod_mono (hAA'.trans interior_subset) Subset.rfl)) hb) hagree
  refine ⟨a, bDe, ?_⟩
  filter_upwards [ha, hau, atC, hF, hident] with k hk qkH hbv hFk hi
  let bk : U ≃ₜ U := ((a k).image U).trans (Homeomorph.setCongr qkH)
  have hbk : (bk : U → U) = b k := by
    funext y
    exact Subtype.ext (hbv y).symm
  have hAV : interior A ⊆ V := interior_subset.trans (hAA'.trans (interior_subset.trans ezi))
  have hFi : Topology.IsOpenEmbedding (fun x : interior A => F k x) :=
    hFk.comp (.inclusion hAV (isOpen_interior.preimage continuous_subtype_val))
  have hei : Topology.IsOpenEmbedding (fun y : interior C => e k (b k y)) := by
    rw [← hbk]
    exact ((he k).comp bk.isOpenEmbedding).comp isOpen_interior.isOpenEmbedding_subtypeVal
  obtain ⟨G, hG, hleft, hright⟩ := zoz
    (isOpen_interior (s := A)).isOpenEmbedding_subtypeVal
    (hq.comp (isOpen_interior (s := C)).isOpenEmbedding_subtypeVal) hFi hei
    (fun x y => hi x (interior_subset x.property) y (interior_subset y.property))
  let Z := range (Subtype.val : interior A → Q) ∪ range (fun y : interior C => q y)
  let G' : Q → M k := Function.extend (Subtype.val : Z → Q) G (F k)
  have hG' (x : Z) : G' x = G x := Subtype.val_injective.extend_apply G _ x
  have hZ : Z = interior A ∪ q '' interior C := by
    simp only [Z, Subtype.range_coe_subtype, ofPred_mem_eq]
    congr 1
    ext z
    simp only [mem_range, mem_image, Subtype.exists, exists_prop]
  refine ⟨hk.1, hk.2.1, qkH, G', ?_, ?_, ?_⟩
  · have hemb : Topology.IsOpenEmbedding (fun x : Z => G' x) := (funext hG').symm ▸ hG
    exact hemb.comp (Homeomorph.setCongr hZ.symm).isOpenEmbedding
  · intro x hx
    exact (hG' ⟨x, Or.inl (mem_range_self (⟨x, hx⟩ : interior A))⟩).trans (hleft ⟨x, hx⟩)
  · intro y hy
    exact (hG' ⟨q y, Or.inr (mem_range_self (⟨y, hy⟩ : interior C))⟩).trans (hright ⟨y, hy⟩)
theorem zot
    {d : ℕ} {Q M : Type*} [Qe Q] [Qe M]
    [Qi (Qa ℝ (Fin d)) Q]
    [Qi (Qa ℝ (Fin d)) M]
    {U : Set (Qa ℝ (Fin d))} (hU : IsOpen U) [Nonempty U]
    {q : U → Q} {e : U → M}
    (hq : letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
      Qu (𝓡 d) (𝓡 d) ∞ q)
    (he : letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
      Qu (𝓡 d) (𝓡 d) ∞ e)
    {V A : Set Q} {C : Set U} (hA : IsOpen A) (hC : IsOpen C) (hAV : A ⊆ V)
    {F G : Q → M} (hF : Jh (𝓡 d) (𝓡 d) ∞ F V)
    (a : Qa ℝ (Fin d) ≃ₜ Qa ℝ (Fin d))
    (ha : Ql ℝ ∞ a) (hai : Ql ℝ ∞ a.symm) (haU : a '' U = U)
    (hleft : EqOn G F A)
    (hright : ∀ y ∈ C, G (q y) = e
      (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm (a y))) :
    Jh (𝓡 d) (𝓡 d) ∞ G (A ∪ q '' C) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let b : U ≃ₜ U := (a.image U).trans (Homeomorph.setCongr haU)
  have hb (y : U) : hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm (a y) = b y := by
    have hv : (b y : Qa ℝ (Fin d)) = a y := rfl
    rw [← hv]
    exact hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.left_inv (mem_univ (b y))
  let ad : Diffeomorph (𝓡 d) (𝓡 d)
      (Qa ℝ (Fin d)) (Qa ℝ (Fin d)) ∞ :=
    { toEquiv := a.toEquiv
      contMDiff_toFun := ha.contMDiff
      contMDiff_invFun := hai.contMDiff }
  have zoA : Qu (𝓡 d) (𝓡 d) ∞ b := by
    intro y
    have hy := Poincare.bHw (𝓡 d) U hU ∞ y
    have hby := Poincare.bHw (𝓡 d) U hU ∞ (b y)
    have hac := hy.comp (𝓡 d) (Qa ℝ (Fin d))
      (ad.isLocalDiffeomorph (y : Qa ℝ (Fin d)))
    have hinv : IsLocalDiffeomorphAt (𝓡 d) (𝓡 d) ∞ hby.localInverse (ad y) :=
      hby.localInverse_isLocalDiffeomorphAt
    apply (hac.comp (𝓡 d) U hinv).congr_of_eventuallyEq
    filter_upwards [b.continuous.continuousAt.preimage_mem_nhds
      (hby.localInverse.open_target.mem_nhds hby.localInverse_mem_target)] with z hz
    exact (hby.localInverse_left_inv hz).symm
  rintro ⟨x, hx | ⟨y, hy, rfl⟩⟩
  · apply (hF ⟨x, hAV hx⟩).congr_of_eventuallyEq
    filter_upwards [hA.mem_nhds hx] with z hz
    exact hleft hz
  · apply (hq y).of_comp
    apply ((zoA y).comp (𝓡 d) M (he (b y))).congr_of_eventuallyEq
    filter_upwards [hC.mem_nhds hy] with z hz
    exact (hright z hz).trans (congrArg e (hb z))
end PoincareMT.adN
end
section
open Set Filter Metric Poincare.Gluing
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
variable {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i))
    {M : ℕ → Type*} (e : ∀ k i, Piece U i → M k)
def bv5 (F : ∀ k, Quotient O.setoid → M k)
    (V : Set (Quotient O.setoid)) : Prop :=
  ∀ q ∈ V, ∃ i, ∃ B : Set (Piece U i), IsOpen B ∧ q ∈ O.include i '' B ∧
    O.include i '' B ⊆ V ∧
    ∃ a : ℕ → Qa ℝ (Fin n) → Qa ℝ (Fin n),
      (∀ᶠ k in atTop, Ql ℝ ∞ (a k)) ∧
      (∀ m K, Qg K → Qn
        (fun k => iteratedFDeriv ℝ m (a k)) (iteratedFDeriv ℝ m id) atTop K) ∧
      ∀ᶠ k in atTop, ∀ y ∈ B,
        F k (O.include i y) = aeT U hU (e k i) (a k y)
variable {U hU O e}
theorem bv5.restrict
    {F : ∀ k, Quotient O.setoid → M k} {V W : Set (Quotient O.setoid)}
    (h : bv5 U hU O e F V) (hW : IsOpen W) (hWV : W ⊆ V) :
    bv5 U hU O e F W := by
  intro q hq
  obtain ⟨i, B, hB, ⟨x, hx, rfl⟩, _, a, ha, haj, hf⟩ := h q (hWV hq)
  refine ⟨i, B ∩ O.include i ⁻¹' W,
    hB.inter (hW.preimage (O.buM i).continuous),
    ⟨x, ⟨hx, hq⟩, rfl⟩, ?_, a, ha, haj, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hy.2
  · exact hf.mono fun k hk y hy => hk y hy.1
theorem bv5.extend
    {F G : ∀ k, Quotient O.setoid → M k} {V A : Set (Quotient O.setoid)}
    (h : bv5 U hU O e F V) (hA : IsOpen A) (hAV : A ⊆ V)
    {j : ι} {C : Set (Piece U j)} (hC : IsOpen C)
    {a : ℕ → Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (ha : ∀ᶠ k in atTop, Ql ℝ ∞ (a k))
    (haj : ∀ m K, Qg K → Qn
      (fun k => iteratedFDeriv ℝ m (a k)) (iteratedFDeriv ℝ m id) atTop K)
    (hleft : ∀ᶠ k in atTop, EqOn (G k) (F k) A)
    (hright : ∀ᶠ k in atTop, ∀ y ∈ C,
      G k (O.include j y) = aeT U hU (e k j) (a k y)) :
    bv5 U hU O e G (A ∪ O.include j '' C) := by
  intro q hq
  rcases hq with hq | hq
  · obtain ⟨i, B, hB, hqB, hBA, b, hb, hbj, hf⟩ := h.restrict hA hAV q hq
    refine ⟨i, B, hB, hqB, hBA.trans subset_union_left, b, hb, hbj, ?_⟩
    filter_upwards [hleft, hf] with k hk hfk y hy
    exact (hk (hBA (mem_image_of_mem _ hy))).trans (hfk y hy)
  · exact ⟨j, C, hC, hq, subset_union_right, a, ha, haj, hright⟩
theorem bv5.ipr
    [∀ k, Ji (M k)]
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j, TendstoLocallyUniformly
      (fun k (p : Piece U i × Piece U j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
    (hrel : ∀ i j (x : Piece U i) (y : Piece U j),
      O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0)
    (L : ι → ℝ≥0) (he : ∀ k i, Jc (L i) (e k i))
    {F : ∀ k, Quotient O.setoid → M k} {V : Set (Quotient O.setoid)}
    (h : bv5 U hU O e F V) (hV : IsOpen V)
    (i : ι) {K : Set (Piece U i)} (hK : Qg K) (hKV : O.include i '' K ⊆ V) :
    Qn (fun k x => dist (F k (O.include i x)) (e k i x))
      (fun _ => 0) atTop K := by
  let : ∀ i, Jj (Piece U i) := fun i => (hU i).locallyCompactSpace
  apply zoC hD O hrel hV ?_ i hK hKV
  intro q hq
  obtain ⟨j, B, hB, hqB, _, a, _, haj, hf⟩ := h q hq
  refine ⟨j, B, hB, hqB, ?_⟩
  intro C hC hCB
  have hzero : Qn a id atTop (Subtype.val '' C) := by
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → Qa ℝ (Fin n))).comp_tendstoUniformlyOn
          (haj 0 _ (hC.image continuous_subtype_val))
  apply (zn5 U hU L he hC hzero).congr
  exact hf.mono fun k hk y hy => congrArg (fun z => dist z (e k j y)) (hk y (hCB hy)).symm
end PoincareMT.adN
end
section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
theorem gLx
    {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : Type*} [Qe M]
    [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
    {i : ι} {e : Piece U i → M}
    (he : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      Qq (𝓡 n) (𝓡 n) ∞ e)
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J) (hJ : IsOpen J) :
    Qf ℝ ∞
      (fun y : ℝ × Qa ℝ (Fin n) =>
        (g y.1).c7 (aeT U hU e) y.2) (J ×ˢ U i) := by
  intro z hz
  exact (hg.cbK hJ
    ((caY U hU he).contMDiffAt ((hU i).mem_nhds hz.2))
    hz.1).contDiffWithinAt
theorem zou
    {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type*} [∀ k, Ji (M k)]
    [∀ k, Qi (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qm (𝓡 n) ∞ (M k)]
    {i : ι} {e : ∀ k, Piece U i → M k}
    {f : ∀ k, Qa ℝ (Fin n) → M k}
    {L : ℝ≥0} (he : ∀ k, Jc L (e k))
    {c : ℝ} (hc : 0 < c)
    (jG : ∀ k x y, c * dist x y ≤ dist (e k x) (e k y))
    (hopen : ∀ k, Topology.IsOpenEmbedding (e k))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (akM : ∀ C, Qg C → Qn
      (fun k (x : Piece U i) => dist (f k x) (e k x)) (fun _ => 0) atTop C)
    (bmT : ∀ x ∈ U i, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U i ∧
      ∀ᶠ k in atTop, Qk (𝓡 n) (𝓡 n) ∞ (f k) V)
    (hsmooth : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, Qu (𝓡 n) (𝓡 n) ∞ (e k))
    (J : Set ℝ) (hJ : IsOpen J)
    (g : ∀ k, ℝ → RiemannianMetric n (M k))
    (B : ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qf ℝ ∞ B (J ×ˢ U i))
    (bfK : ∀ z ∈ J ×ˢ U i, ∃ W, IsOpen W ∧ z ∈ W ∧
      ∀ᶠ k in atTop, Qf ℝ ∞
        (fun y => (g k y.1).c7 (aeT U hU (e k)) y.2) W)
    (bfW : ∀ m K, Qg K → K ⊆ J ×ˢ U i → Qn
      (fun k => iteratedFDeriv ℝ m
        (fun y => (g k y.1).c7 (aeT U hU (e k)) y.2))
      (iteratedFDeriv ℝ m B) atTop K)
    (bDe : ∀ m K, Qg K → K ⊆ U i → Qn
      (fun k => iteratedFDeriv ℝ m (fun y => (Function.invFun (e k) (f k y)).val))
      (iteratedFDeriv ℝ m id) atTop K) :
    ∀ m K, Qg K → K ⊆ J ×ˢ U i → Qn
      (fun k => iteratedFDeriv ℝ m (fun y => (g k y.1).c7 (f k) y.2))
      (iteratedFDeriv ℝ m B) atTop K := by
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let a := fun k (y : Qa ℝ (Fin n)) => (Function.invFun (e k) (f k y)).val
  have hlocal := fun x hx => qkE U hU
    he hc jG hopen hconn akM bmT (x := x) hx
  have cC4 : ∀ x ∈ U i, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qf ℝ ∞ (a k) W := by
    intro x hx
    obtain ⟨W, hW, hxW, _, hs⟩ := hlocal x hx
    refine ⟨W, hW, hxW, hs.mono fun k hk y hy => ?_⟩
    exact (jBn U hU (hsmooth k) (hopen k).injective
      (hopen k).isOpen_range (hk y hy).1 (hk y hy).2).contDiffWithinAt
  obtain ⟨_, b0y⟩ := zov hJ (hU i)
    hB cC4 bfK bDe bfW
  intro m K hK hKU
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact (hJ.prod (hU i))).mp ?_ K hKU hK
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z hz
  obtain ⟨W, hW, hzW, hWU, hs⟩ := hlocal z.2 hz.2
  have zow : z ∈ J ×ˢ W := ⟨hz.1, hzW⟩
  obtain ⟨C, ⟨hCn, hC⟩, mnF⟩ :=
    (compact_basis_nhds z).mem_iff.mp ((hJ.prod hW).mem_nhds zow)
  have zox : C ⊆ J ×ˢ U i := fun y hy => ⟨(mnF hy).1, hWU (mnF hy).2⟩
  refine ⟨C, nhdsWithin_le_nhds hCn, (b0y m C hC zox).congr ?_⟩
  filter_upwards [hs] with k hk
  have heq : EqOn
      (fun y : ℝ × Qa ℝ (Fin n) =>
        ((g k y.1).c7 (aeT U hU (e k)) (a k y.2)).bilinearComp
          (fderiv ℝ (a k) y.2) (fderiv ℝ (a k) y.2))
      (fun y => (g k y.1).c7 (f k) y.2) (J ×ˢ W) := by
    intro y hy
    exact qkF U hU (g k y.1) (hsmooth k)
      (hopen k).injective (hopen k).isOpen_range (hk y.2 hy.2).1 (hk y.2 hy.2).2
  exact (baA (hJ.prod hW) heq m).mono mnF
theorem mfK
    {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i)) (hO : buN U hU O)
    {E : ℕ → Set (Quotient O.setoid)}
    (hE : ∀ k, IsOpen (E k)) (a4k : Monotone E) (a1g : (⋃ k, E k) = univ)
    {M : ℕ → Type*} [∀ k, Ji (M k)]
    [∀ k, Qi (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qm (𝓡 n) ∞ (M k)]
    (F : ∀ k, Quotient O.setoid → M k)
    (hF : letI := atE U hU O
      ∀ k, Jh (𝓡 n) (𝓡 n) ∞ (F k) (E k))
    {e : ∀ k i, Piece U i → M k}
    (L : ι → ℝ≥0) (he : ∀ k i, Jc (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, Qi (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, Qu (𝓡 n) (𝓡 n) ∞ (e k i))
    (akM : ∀ i C, Qg C → Qn
      (fun k x => dist (F k (O.include i x)) (e k i x)) (fun _ => 0) atTop C)
    (a0E : ∀ i m K, Qg K → K ⊆ U i → Qn
      (fun k => iteratedFDeriv ℝ m
        (azr U hU
          (fun x => Function.invFun (e k i) (F k (O.include i x)))))
      (iteratedFDeriv ℝ m id) atTop K)
    (J : Set ℝ) (hJ : IsOpen J)
    (g : ∀ k, ℝ → RiemannianMetric n (M k))
    (B : ι → ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : ∀ i, Qf ℝ ∞ (B i) (J ×ˢ U i))
    (bfK : ∀ i z, z ∈ J ×ˢ U i → ∃ W, IsOpen W ∧ z ∈ W ∧
      ∀ᶠ k in atTop, Qf ℝ ∞
        (fun y => (g k y.1).c7 (aeT U hU (e k i)) y.2) W)
    (bfW : ∀ i m K, Qg K → K ⊆ J ×ˢ U i → Qn
      (fun k => iteratedFDeriv ℝ m
        (fun y => (g k y.1).c7 (aeT U hU (e k i)) y.2))
      (iteratedFDeriv ℝ m (B i)) atTop K) :
    ∀ i m K, Qg K → K ⊆ J ×ˢ U i → Qn
      (fun k => iteratedFDeriv ℝ m
        (fun y => (g k y.1).c7
          (aeT U hU (F k ∘ O.include i)) y.2))
      (iteratedFDeriv ℝ m (B i)) atTop K := by
  intro i
  apply zou U hU
    (fun k => he k i) (hc i) (fun k => jG k i) (fun k => hopen k i)
    hconn ?_ ?_ (fun k => hsmooth k i) J hJ g (B i) (hB i) (bfK i) (bfW i) ?_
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
theorem zm3
    {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i)) (hO : buN U hU O)
    {E : ℕ → Set (Quotient O.setoid)}
    (hE : ∀ k, IsOpen (E k)) (a4k : Monotone E) (a1g : (⋃ k, E k) = univ)
    {M : ℕ → Type*} [∀ k, Ji (M k)]
    [∀ k, Qi (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qm (𝓡 n) ∞ (M k)]
    (F : ∀ k, Quotient O.setoid → M k)
    (hF : letI := atE U hU O
      ∀ k, Jh (𝓡 n) (𝓡 n) ∞ (F k) (E k))
    {e : ∀ k i, Piece U i → M k}
    (L : ι → ℝ≥0) (he : ∀ k i, Jc (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, Qi (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, Qu (𝓡 n) (𝓡 n) ∞ (e k i))
    (akM : ∀ i C, Qg C → Qn
      (fun k x => dist (F k (O.include i x)) (e k i x)) (fun _ => 0) atTop C)
    (a0E : ∀ i m K, Qg K → K ⊆ U i → Qn
      (fun k => iteratedFDeriv ℝ m
        (azr U hU
          (fun x => Function.invFun (e k i) (F k (O.include i x)))))
      (iteratedFDeriv ℝ m id) atTop K)
    (J : Set ℝ) (hJ : IsOpen J)
    (g : ∀ k, ℝ → RiemannianMetric n (M k))
    (hg : ∀ k, RiemannianMetric.ahF (g k) J)
    (B : ι → ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : ∀ i, Qf ℝ ∞ (B i) (J ×ˢ U i))
    (bfW : ∀ i m K, Qg K → K ⊆ J ×ˢ U i → Qn
      (fun k => iteratedFDeriv ℝ m
        (fun y => (g k y.1).c7 (aeT U hU (e k i)) y.2))
      (iteratedFDeriv ℝ m (B i)) atTop K) :
    ∀ i m K, Qg K → K ⊆ J ×ˢ U i → Qn
      (fun k => iteratedFDeriv ℝ m
        (fun y => (g k y.1).c7
          (aeT U hU (F k ∘ O.include i)) y.2))
      (iteratedFDeriv ℝ m (B i)) atTop K := by
  apply mfK U hU O hO
    hE a4k a1g F hF L he c hc jG hopen hconn hsmooth akM a0E
    J hJ g B hB ?_ bfW
  intro i z hz
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  exact ⟨J ×ˢ U i, hJ.prod (hU i), hz, Eventually.of_forall fun k =>
    gLx U hU
      (hsmooth k i).contMDiff (hg k) hJ⟩
end PoincareMT.adN
end
section
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.axa
open Set
theorem zlM
    {n : ℕ} {T' T : ℝ}
    (H : axa n T' T)
    (axL : bvE.{0})
    {I : Set ℝ} (bF6 : Qg I) (hI : I ⊆ Ioo T' T)
    (A : ℝ) (hA : 0 < A) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in Filter.atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : Qe C.carrier := C.topologicalSpace
      letI : Qi (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qm (𝓡 n) ∞ C.carrier := C.isManifold
      ∀ t ∈ I, ∀ x ∈ F.azx A,
        (F.flow.connection t).aah m x ≤ D := by
  rcases eq_empty_or_nonempty I with rfl | iCI
  · refine ⟨1, by norm_num, Filter.Eventually.of_forall ?_⟩
    intro k
    dsimp
    intro t ht
    exact False.elim ht
  obtain ⟨tmin, htmin, hmin⟩ :=
    bF6.exists_isMinOn iCI continuousOn_id
  obtain ⟨tmax, htmax, hmax⟩ :=
    bF6.exists_isMaxOn iCI continuousOn_id
  let a : ℝ := (T' + tmin) / 2
  let b : ℝ := (T + tmax) / 2
  have ha : T' < a := by
    dsimp [a]
    linarith [(hI htmin).1, H.aTF.1]
  have hb : b < T := by
    dsimp [b]
    linarith [(hI htmax).2, H.aTF.2]
  have hIcc : I ⊆ Icc a b := by
    intro t ht
    have hleft : tmin ≤ t := by simpa using hmin ht
    have hright : t ≤ tmax := by simpa using hmax ht
    dsimp [a, b]
    constructor <;> linarith [(hI ht).1, (hI ht).2, (hI htmin).1, (hI htmax).2]
  obtain ⟨D, hD, hbound⟩ :=
    H.zlN
      axL a b ha hb A hA m
  refine ⟨D, hD, ?_⟩
  filter_upwards [hbound] with k hk
  dsimp only at hk ⊢
  intro t ht x hx
  exact hk 0 ⟨H.aTF.1, H.aTF.2⟩ t
    (hIcc ht) x hx
end PoincareMT.axa
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qe M]
  [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem uUL {k : ℕ} {S T : r6 n M k}
    (hS : vX S) (hT : vX T) :
    vX (fun y v ↦ S y v + T y v) := by
  constructor
  · intro x
    obtain ⟨A, hA⟩ := hS.1 x
    obtain ⟨B, hB⟩ := hT.1 x
    exact ⟨A + B, fun v ↦ congrArg₂ (· + ·) (hA v) (hB v)⟩
  · intro U hU X hX
    exact (hS.2 U hU X hX).add (hT.2 U hU X hX)
set_option backward.isDefEq.respectTransparency false in
private theorem oKj (D : aO g) {k : ℕ}
    {S T : r6 n M k}
    (hS : vX S) (hT : vX T)
    (x : M) (v : Fin (k + 1) → Qd (𝓡 n) x) :
    D.j7 (fun y w ↦ S y w + T y w) x v =
      D.j7 S x v + D.j7 T x v := by
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qd (𝓡 n) : M → Type _) x
  let X (i : Fin k) := FiberBundle.extend E (v i.succ)
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hX (i : Fin k) : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E))
      ∞ (T% (X i)) e.baseSet := avC (v i.succ)
  have hSE : Qw (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y ↦ S y (fun i ↦ X i y)) x :=
    ((hS.2 e.baseSet e.open_baseSet X hX).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hTE : Qw (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y ↦ T y (fun i ↦ X i y)) x :=
    ((hT.2 e.baseSet e.open_baseSet X hX).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  simp only [aO.j7]
  rw [mvfderiv_fun_add hSE hTE]
  simp only [add_apply, Finset.sum_add_distrib]
  ring
private theorem ibI (D : aO g) {k : ℕ}
    (T : r6 n M k)
    (x : M) (v : Fin (k + 1) → Qd (𝓡 n) x) :
    D.j7 (fun y w ↦ -T y w) x v =
      -D.j7 T x v := by
  simp only [aO.j7, mvfderiv_fun_neg,
    neg_apply, Finset.sum_neg_distrib]
  ring
private theorem oKk (D : aO g) {k : ℕ}
    (T : r6 n M k)
    (x : M) (v : Fin (k + 2) → Qd (𝓡 n) x) :
    D.aaC (fun y w ↦ -T y w) 2 x v =
      -D.aaC T 2 x v := by
  have he : D.j7 (fun y w ↦ -T y w) =
      fun y w ↦ -D.j7 T y w := by
    funext y w
    exact ibI D T y w
  simp only [aO.aaC, he]
  exact ibI D (D.j7 T) x v
private theorem uUM {α : Type*} (p a b c d e : α) :
    Fin.cons p ![a, b, c, d, e] = ![p, a, b, c, d, e] := by
  funext i
  fin_cases i <;> rfl
private theorem fMr {α : Type*} (p q a b c d : α) :
    Fin.cons p (Fin.cons q ![a, b, c, d]) = ![p, q, a, b, c, d] := by
  funext i
  fin_cases i <;> rfl
theorem oJW (D : aO g) (x : M)
    (p q a b c d : Qd (𝓡 n) x) :
    D.aaC D.wX 2 x ![p, q, a, b, c, d] =
      -D.aaC D.wX 2 x ![p, q, b, a, c, d] := by
  classical
  let s := Equiv.swap (0 : Fin 4) 1
  have he : b5N D.wX s = fun y w ↦ -D.wX y w := by
    funext y w
    change D.jW y (w (s 0)) (w (s 1)) (w (s 2)) (w (s 3)) = _
    have hs : s 0 = 1 ∧ s 1 = 0 ∧ s 2 = 2 ∧ s 3 = 3 := by decide
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
    exact awa D y (w 0) (w 1) (w 2) (w 3)
  have hv : ![a, b, c, d] ∘ s = ![b, a, c, d] := by
    funext i
    fin_cases i <;> simp [s, Equiv.swap_apply_def]
  have hp := ibH D
    (isSmoothCovariantTensor_riemannEvaluation D) s x p q ![a, b, c, d]
  rw [he, oKk, hv] at hp
  simpa only [fMr, neg_neg] using congrArg Neg.neg hp
theorem oKl (D : aO g) (x : M)
    (p q a b c d : Qd (𝓡 n) x) :
    D.aaC D.wX 2 x ![p, q, a, b, c, d] =
      -D.aaC D.wX 2 x ![p, q, a, b, d, c] := by
  classical
  let s := Equiv.swap (2 : Fin 4) 3
  have he : b5N D.wX s = fun y w ↦ -D.wX y w := by
    funext y w
    change D.jW y (w (s 0)) (w (s 1)) (w (s 2)) (w (s 3)) = _
    have hs : s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 3 ∧ s 3 = 2 := by decide
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
    exact ayW D y (w 0) (w 1) (w 3) (w 2)
  have hv : ![a, b, c, d] ∘ s = ![a, b, d, c] := by
    funext i
    fin_cases i <;> simp [s, Equiv.swap_apply_def]
  have hp := ibH D
    (isSmoothCovariantTensor_riemannEvaluation D) s x p q ![a, b, c, d]
  rw [he, oKk, hv] at hp
  simpa only [fMr, neg_neg] using congrArg Neg.neg hp
theorem uUN (D : aO g) (x : M)
    (p q a b c d : Qd (𝓡 n) x) :
    D.aaC D.wX 2 x ![p, q, a, b, c, d] =
      D.aaC D.wX 2 x ![p, q, c, d, a, b] := by
  classical
  let s := (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (1 : Fin 4) 3)
  have he : b5N D.wX s = D.wX := by
    funext y w
    change D.jW y (w (s 0)) (w (s 1)) (w (s 2)) (w (s 3)) = _
    have hs : s 0 = 2 ∧ s 1 = 3 ∧ s 2 = 0 ∧ s 3 = 1 := by decide
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
    exact cf3 D y (w 2) (w 3) (w 0) (w 1)
  have hv : ![a, b, c, d] ∘ s = ![c, d, a, b] := by
    funext i
    fin_cases i <;> simp [s, Equiv.swap_apply_def]
  have hp := ibH D
    (isSmoothCovariantTensor_riemannEvaluation D) s x p q ![a, b, c, d]
  rw [he, hv] at hp
  exact hp
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem oJV (D : aO g) (x : M)
    (p q a b c d : Qd (𝓡 n) x) :
    D.aaC D.wX 2 x ![p, q, a, b, c, d] +
      D.aaC D.wX 2 x ![p, a, b, q, c, d] +
      D.aaC D.wX 2 x ![p, b, q, a, c, d] = 0 := by
  classical
  let K := D.j7 D.wX
  have hK : vX K :=
    aBA D
      (isSmoothCovariantTensor_riemannEvaluation D)
  let s := (Equiv.swap (1 : Fin 5) 2).trans (Equiv.swap (0 : Fin 5) 1)
  let r := s.trans s
  have hs (y : M) (a b c d e : Qd (𝓡 n) y) :
      ![a, b, c, d, e] ∘ s = ![b, c, a, d, e] := by
    funext i
    fin_cases i <;> simp [s, Equiv.swap_apply_def]
  have hr (y : M) (a b c d e : Qd (𝓡 n) y) :
      ![a, b, c, d, e] ∘ r = ![c, a, b, d, e] := by
    funext i
    fin_cases i <;> simp [r, s, Equiv.swap_apply_def]
  have hS := fMt hK s
  have hR := fMt hK r
  have he : (fun y w ↦ K y w + b5N K s y w + b5N K r y w) =
      (fun (y : M) (_ : Fin 5 → Qd (𝓡 n) y) ↦ (0 : ℝ)) := by
    funext y w
    have hw : w = ![w 0, w 1, w 2, w 3, w 4] := by
      funext i
      fin_cases i <;> rfl
    change K y w + K y (w ∘ s) + K y (w ∘ r) = 0
    rw [hw, hs y, hr y]
    exact jy4 D y (w 0) (w 1) (w 2) (w 3) (w 4)
  have hd := congrArg (fun T : r6 n M 5 ↦
    D.j7 T x ![p, q, a, b, c, d]) he
  rw [oKj D (uUL hK hS) hR,
    oKj D hK hS] at hd
  have hs' := esb D hK s x p ![q, a, b, c, d]
  have hr' := esb D hK r x p ![q, a, b, c, d]
  rw [hs x] at hs'
  rw [hr x] at hr'
  simp only [uUM] at hs' hr'
  rw [hs', hr'] at hd
  have hz : D.j7
      (fun (y : M) (_ : Fin 5 → Qd (𝓡 n) y) ↦ (0 : ℝ))
      x ![p, q, a, b, c, d] = 0 := by
    simp [aO.j7, mvfderiv_const]
  rw [hz] at hd
  simpa only [K, aO.aaC] using hd
private theorem ibG {α : Type*} (v : Fin 2 → α) (a b : α) :
    Fin.append v ![a, b] = ![v 0, v 1, a, b] := by
  funext i
  fin_cases i <;> rfl
private theorem uUO {α : Type*} (v : Fin 4 → α) (a b : α) :
    Fin.append v ![a, b] = ![v 0, v 1, v 2, v 3, a, b] := by
  funext i
  fin_cases i <;> rfl
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem uUP (D : aO g) (x : M)
    (p q a c : Qd (𝓡 n) x) :
    D.aaC D.v9 2 x ![p, q, a, c] =
      ∑ i, D.aaC D.wX 2 x
        ![p, q, a, g.orthonormalBasis x i, c, g.orthonormalBasis x i] := by
  classical
  let s := Equiv.swap (1 : Fin 4) 2
  let R := b5N D.wX s
  have hR : vX R :=
    fMt (isSmoothCovariantTensor_riemannEvaluation D) s
  have he : a2W g R = D.v9 := by
    funext y w
    simp [R, a2W, b5N, ibG, s, Equiv.swap_apply_def,
      aO.wX, aO.v9, aO.e4]
  have fO : D.j7 (a2W g R) =
      a2W g (D.j7 R) := by
    funext y w
    exact d7p D hR y w
  have ht := d7p D
    (aBA D hR) x ![p, q, a, c]
  rw [← fO, he] at ht
  have hv (v w : Qd (𝓡 n) x) : ![a, c, v, w] ∘ s = ![a, v, c, w] := by
    funext i
    fin_cases i <;> simp [s, Equiv.swap_apply_def]
  calc
    _ = a2W g (D.j7 (D.j7 R))
        x ![p, q, a, c] := ht
    _ = _ := by
      unfold a2W
      apply Finset.sum_congr rfl
      intro i hi
      have hp := ibH D
        (isSmoothCovariantTensor_riemannEvaluation D) s x p q
        ![a, c, g.orthonormalBasis x i, g.orthonormalBasis x i]
      rw [hv] at hp
      simpa only [R, uUO, fMr,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        aO.aaC] using hp
set_option maxHeartbeats 1200000 in
theorem uUe (D : aO g) (x : M)
    (p b c d : Qd (𝓡 n) x) :
    (∑ i, D.aaC D.wX 2 x
      ![p, g.orthonormalBasis x i, g.orthonormalBasis x i, b, c, d]) =
      D.aaC D.v9 2 x ![p, c, d, b] -
        D.aaC D.v9 2 x ![p, d, c, b] := by
  classical
  let e := g.orthonormalBasis x
  let T := D.aaC D.wX 2 x
  let H := D.aaC D.v9 2 x
  have htrace (a b c d : Qd (𝓡 n) x) :
      H ![a, b, c, d] = ∑ i, T ![a, b, c, e i, d, e i] :=
    uUP D x a b c d
  have h0 : (∑ i, (T ![p, e i, c, d, e i, b] +
      T ![p, c, d, e i, e i, b] + T ![p, d, e i, c, e i, b])) = 0 := by
    have hi (i) : T ![p, e i, c, d, e i, b] +
        T ![p, c, d, e i, e i, b] + T ![p, d, e i, c, e i, b] = 0 :=
      oJV D x p (e i) c d (e i) b
    simp only [hi, Finset.sum_const_zero]
  have h1 : (∑ i, T ![p, e i, c, d, e i, b]) =
      ∑ i, T ![p, e i, e i, b, c, d] := by
    apply Finset.sum_congr rfl
    intro i hi
    exact uUN D x p (e i) c d (e i) b
  have h2 : (∑ i, T ![p, c, d, e i, e i, b]) = -H ![p, c, d, b] := by
    rw [htrace, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact oKl D x p c d (e i) (e i) b
  have h3 : (∑ i, T ![p, d, e i, c, e i, b]) = H ![p, d, c, b] := by
    rw [htrace]
    apply Finset.sum_congr rfl
    intro i hi
    have hs : T ![p, d, e i, c, e i, b] = -T ![p, d, c, e i, e i, b] :=
      oJW D x p d (e i) c (e i) b
    have hl : T ![p, d, c, e i, e i, b] = -T ![p, d, c, e i, b, e i] :=
      oKl D x p d c (e i) (e i) b
    rw [hs, hl, neg_neg]
  simp only [Finset.sum_add_distrib, h1, h2, h3] at h0
  change (∑ i, T ![p, e i, e i, b, c, d]) = H ![p, c, d, b] - H ![p, d, c, b]
  linarith only [h0]
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qe M]
  [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private def jy3 (k : ℕ) : Equiv.Perm (Fin (k + 2)) :=
  (finCongr (Nat.add_comm k 2)).trans (finAddFlip (m := 2) (n := k))
private theorem oJ7 {α : Type*} {k : ℕ}
    (v : Fin k → α) (a b : α) :
    Fin.append v ![a, b] ∘ jy3 k =
      Fin.cons a (Fin.cons b v) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change Fin.append v ![a, b]
      (finAddFlip (Fin.cast (Nat.add_comm k 2) (0 : Fin (k + 2)))) = a
    rw [show Fin.cast (Nat.add_comm k 2) (0 : Fin (k + 2)) =
      Fin.castAdd k (0 : Fin 2) from rfl,
      finAddFlip_apply_castAdd, Fin.append_right]
    rfl
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      change Fin.append v ![a, b]
        (finAddFlip (Fin.cast (Nat.add_comm k 2) (1 : Fin (k + 2)))) = b
      rw [show Fin.cast (Nat.add_comm k 2) (1 : Fin (k + 2)) =
        Fin.castAdd k (1 : Fin 2) from rfl,
        finAddFlip_apply_castAdd, Fin.append_right]
      rfl
    | succ i =>
      change Fin.append v ![a, b]
        (finAddFlip (Fin.cast (Nat.add_comm k 2) i.succ.succ)) = v i
      have hi : Fin.cast (Nat.add_comm k 2) i.succ.succ = Fin.natAdd 2 i := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_succ, Fin.val_natAdd]
        omega
      rw [hi, finAddFlip_apply_natAdd, Fin.append_left]
private theorem oJ8 (D : aO g)
    {k : ℕ} (T : r6 n M k) :
    D.agS T =
      a2W g
        (b5N (D.aaC T 2)
          (jy3 k)) := by
  funext x v
  simp only [aO.agS, a2W, b5N,
    oJ7]
theorem uSu (D : aO g)
    {k : ℕ} {T : r6 n M k}
    (hT : vX T) :
    vX (D.agS T) := by
  rw [oJ8 D T]
  exact ffE g
    (fMt
      (aBA D
        (aBA D hT))
      (jy3 k))
set_option backward.isDefEq.respectTransparency false in
theorem jos (D : aO g)
    {k : ℕ} {T : r6 n M k}
    (hT : vX T) (x : M)
    (a : Qd (𝓡 n) x) (v : Fin k → Qd (𝓡 n) x) :
    D.j7 (D.agS T) x (Fin.cons a v) =
      ∑ i, D.aaC T 3 x
        (Fin.cons a (Fin.cons (g.orthonormalBasis x i)
          (Fin.cons (g.orthonormalBasis x i) v))) := by
  classical
  have hK : vX (D.aaC T 2) :=
    aBA D
      (aBA D hT)
  rw [oJ8 D T,
    d7p D
      (fMt hK (jy3 k))]
  unfold a2W
  apply Finset.sum_congr rfl
  intro i _
  have hAppend :
      Fin.append (Fin.cons a v) ![g.orthonormalBasis x i, g.orthonormalBasis x i] =
        Fin.cons a (Fin.append v ![g.orthonormalBasis x i, g.orthonormalBasis x i]) := by
    simpa only [Fin.cast_refl, Function.comp_id] using
      Fin.append_cons a v ![g.orthonormalBasis x i, g.orthonormalBasis x i]
  rw [hAppend, esb D hK,
    oJ7]
  rfl
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qe M]
  [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private def cAm (q : M → ℝ) :
    r6 n M 0 := fun x _ => q x
private theorem oJc (g : RiemannianMetric n M) {r : ℕ}
    (T : r6 n M r) (x : M) :
    c0w g T T x = (g.acp T x) ^ 2 := by
  classical
  unfold c0w RiemannianMetric.acp
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [pow_two]
private theorem oJd {r : ℕ} {V : Type*}
    (a : Fin r → V) (k : Fin 2) :
    (fun i => bSQ a (finProdFinEquiv (i, k))) = a := by
  funext i
  simp only [bSQ, Equiv.symm_apply_apply]
private theorem oJe {k : ℕ} {V : Type*}
    (v : Fin 0 → V) (w : Fin k → V) (h : k = 0 + k) :
    (fun i => Fin.append v w (Fin.cast h i)) = w := by
  funext i
  have hi : Fin.cast h i = Fin.natAdd 0 i := by
    apply Fin.ext
    simp
  rw [hi, Fin.append_right]
private theorem oJf {k l : ℕ} (h : k = l)
    {T : r6 n M k} (hT : vX T) :
    vX (b0W h T) := by
  cases h
  exact hT
private theorem uRO (D : aO g)
    {k l : ℕ} (h : k = l) (T : r6 n M k)
    (x : M) (u v : Qd (𝓡 n) x)
    (w : Fin l → Qd (𝓡 n) x) :
    D.aaC (b0W h T) 2 x
        (Fin.cons u (Fin.cons v w)) =
      D.aaC T 2 x
        (Fin.cons u (Fin.cons v (fun i => w (Fin.cast h i)))) := by
  cases h
  rfl
set_option backward.isDefEq.respectTransparency false in
private theorem oJg (g : RiemannianMetric n M)
    {r : ℕ} (S T : r6 n M r) :
    caN (p := 0) (r := r) g
        (b0W (Nat.zero_add (r * 2)).symm (bkC S T)) =
      cAm (c0w g S T) := by
  classical
  funext x v
  change (∑ a : Fin r → Fin (Module.finrank ℝ (Qd (𝓡 n) x)),
      bkC S T x
        (fun j => Fin.append v
          (bSQ (fun i => g.orthonormalBasis x (a i)))
          (Fin.cast (Nat.zero_add (r * 2)).symm j))) =
    ∑ a : Fin r → Fin (Module.finrank ℝ (Qd (𝓡 n) x)),
      S x (fun i => g.orthonormalBasis x (a i)) *
        T x (fun i => g.orthonormalBasis x (a i))
  apply Finset.sum_congr rfl
  intro a _
  rw [oJe]
  simp only [bkC, oJd]
private theorem ibp (D : aO g)
    (q : M → ℝ) (x : M) (v : Fin 1 → Qd (𝓡 n) x) :
    D.j7 (cAm q) x v =
      mvfderiv (𝓡 n) q x (v 0) := by
  simp [aO.j7, cAm]
private theorem jyF (D : aO g)
    (q : M → ℝ) (x : M) (v : Fin 2 → Qd (𝓡 n) x) :
    D.aaC (cAm q) 2 x v =
      D.k8 q x (v 0) (v 1) := by
  change D.j7
    (D.j7 (cAm q)) x v = _
  have h01 : (Fin.succ 0 : Fin 2) = 1 := by decide
  rw [aO.j7]
  simp only [ibp, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Function.update_self, aO.k8, aO.axg,
    FiberBundle.extend_apply_self, add_zero, h01]
private theorem uRP {q : M → ℝ}
    (hq : vX (cAm (n := n) q)) :
    Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ q := by
  let X : Fin 0 → (x : M) → Qd (𝓡 n) x := fun i => Fin.elim0 i
  have hX (i : Fin 0) : Qk (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (X i)) univ :=
    Fin.elim0 i
  have h := hq.2 univ isOpen_univ X hX
  change Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ q univ at h
  exact contMDiffOn_univ.mp h
set_option backward.isDefEq.respectTransparency false in
theorem contMDiff_tensorNorm_sq (g : RiemannianMetric n M) {r : ℕ}
    {T : r6 n M r} (hT : vX T) :
    Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => (g.acp T y) ^ 2) := by
  let A : r6 n M (0 + r * 2) :=
    b0W (Nat.zero_add (r * 2)).symm (bkC T T)
  have hA : vX A :=
    oJf _ (jyG hT hT)
  have bau : caN (p := 0) (r := r) g A =
      cAm (fun y => (g.acp T y) ^ 2) := by
    change caN (p := 0) (r := r) g
      (b0W (Nat.zero_add (r * 2)).symm (bkC T T)) = _
    rw [oJg]
    exact congrArg (cAm (n := n))
      (funext fun y => oJc g T y)
  have h := uRQ (p := 0) (r := r) g hA
  rw [bau] at h
  exact uRP h
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem uRR (D : aO g) {r : ℕ}
    {T : r6 n M r} (hT : vX T)
    (x : M) (u v : Qd (𝓡 n) x) :
    let b := g.orthonormalBasis x
    let d := Module.finrank ℝ (Qd (𝓡 n) x)
    D.k8 (fun y => (g.acp T y) ^ 2) x u v =
      2 * (∑ a : Fin r → Fin d,
        T x (fun i => b (a i)) *
          D.aaC T 2 x
            (Fin.cons u (Fin.cons v (fun i => b (a i))))) +
      2 * (∑ a : Fin r → Fin d,
        D.j7 T x (Fin.cons u (fun i => b (a i))) *
          D.j7 T x (Fin.cons v (fun i => b (a i)))) := by
  classical
  let b := g.orthonormalBasis x
  let d := Module.finrank ℝ (Qd (𝓡 n) x)
  let w (a : Fin r → Fin d) : Fin r → Qd (𝓡 n) x := fun i => b (a i)
  let w0 : Fin 0 → Qd (𝓡 n) x := ![]
  let A : r6 n M (0 + r * 2) :=
    b0W (Nat.zero_add (r * 2)).symm (bkC T T)
  have hA : vX A :=
    oJf _ (jyG hT hT)
  have bau : caN (p := 0) (r := r) g A =
      cAm (fun y => (g.acp T y) ^ 2) := by
    change caN (p := 0) (r := r) g
      (b0W (Nat.zero_add (r * 2)).symm (bkC T T)) = _
    rw [oJg]
    exact congrArg (cAm (n := n))
      (funext fun y => oJc g T y)
  change D.k8 (fun y => (g.acp T y) ^ 2) x u v =
    2 * (∑ a : Fin r → Fin d,
      T x (w a) * D.aaC T 2 x
        (Fin.cons u (Fin.cons v (w a)))) +
    2 * (∑ a : Fin r → Fin d,
      D.j7 T x (Fin.cons u (w a)) *
        D.j7 T x (Fin.cons v (w a)))
  calc
    _ = ∑ a : Fin r → Fin d,
        D.aaC A 2 x
          (Fin.cons u (Fin.cons v (Fin.append w0 (bSQ (w a))))) := by
      have h := uRS
        (p := 0) (r := r) D hA x u v w0
      rw [bau, jyF] at h
      exact h
    _ = ∑ a : Fin r → Fin d,
        (2 * (T x (w a) * D.aaC T 2 x
          (Fin.cons u (Fin.cons v (w a)))) +
        2 * (D.j7 T x (Fin.cons u (w a)) *
          D.j7 T x (Fin.cons v (w a)))) := by
      apply Finset.sum_congr rfl
      intro a _
      dsimp only [A]
      rw [uRO, oJe,
        uRT D hT hT]
      simp only [oJd]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
private theorem uRU (g : RiemannianMetric n M) {r : ℕ}
    (A : r6 n M (r + 1)) (x : M) :
    let b := g.orthonormalBasis x
    let d := Module.finrank ℝ (Qd (𝓡 n) x)
    (g.acp A x) ^ 2 =
      ∑ i : Fin d, ∑ a : Fin r → Fin d,
        (A x (Fin.cons (b i) (fun j => b (a j)))) ^ 2 := by
  classical
  let b := g.orthonormalBasis x
  let d := Module.finrank ℝ (Qd (𝓡 n) x)
  let f (a : Fin (r + 1) → Fin d) := (A x (fun j => b (a j))) ^ 2
  change (Real.sqrt (∑ a : Fin (r + 1) → Fin d, f a)) ^ 2 = _
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  let e := Fin.consEquiv (fun _ : Fin (r + 1) => Fin d)
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  change (A x (fun j => b ((Fin.cons i a : Fin (r + 1) → Fin d) j))) ^ 2 = _
  have he : (fun j => b ((Fin.cons i a : Fin (r + 1) → Fin d) j)) =
      (Fin.cons (b i) (fun j => b (a j)) : Fin (r + 1) → Qd (𝓡 n) x) :=
    Fin.comp_cons b i a
  rw [he]
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem lhp (D : aO g) {r : ℕ}
    {T : r6 n M r} (hT : vX T)
    (x : M) :
    D.laplacian (fun y => (g.acp T y) ^ 2) x =
      2 * c0w g T (D.agS T) x +
      2 * (g.acp (D.j7 T) x) ^ 2 := by
  classical
  let b := g.orthonormalBasis x
  let d := Module.finrank ℝ (Qd (𝓡 n) x)
  let w (a : Fin r → Fin d) : Fin r → Qd (𝓡 n) x := fun j => b (a j)
  change (∑ i : Fin d, D.k8 (fun y => (g.acp T y) ^ 2) x (b i) (b i)) = _
  calc
    _ = ∑ i : Fin d,
        (2 * (∑ a : Fin r → Fin d,
          T x (w a) * D.aaC T 2 x
            (Fin.cons (b i) (Fin.cons (b i) (w a)))) +
        2 * (∑ a : Fin r → Fin d,
          (D.j7 T x (Fin.cons (b i) (w a))) ^ 2)) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [pow_two] using uRR D hT x (b i) (b i)
    _ = 2 * (∑ a : Fin r → Fin d,
        T x (w a) * (∑ i : Fin d, D.aaC T 2 x
          (Fin.cons (b i) (Fin.cons (b i) (w a))))) +
        2 * (∑ i : Fin d, ∑ a : Fin r → Fin d,
          (D.j7 T x (Fin.cons (b i) (w a))) ^ 2) := by
      rw [Finset.sum_add_distrib]
      simp only [← Finset.mul_sum]
      have fO : (∑ i : Fin d, ∑ a : Fin r → Fin d,
          T x (w a) * D.aaC T 2 x
            (Fin.cons (b i) (Fin.cons (b i) (w a)))) =
          ∑ a : Fin r → Fin d,
            T x (w a) * (∑ i : Fin d, D.aaC T 2 x
              (Fin.cons (b i) (Fin.cons (b i) (w a)))) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
      rw [fO]
    _ = _ := by
      have hnorm := uRU g (D.j7 T) x
      change (g.acp (D.j7 T) x) ^ 2 =
        ∑ i : Fin d, ∑ a : Fin r → Fin d,
          (D.j7 T x (Fin.cons (b i) (w a))) ^ 2 at hnorm
      rw [← hnorm]
      rfl
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qe M]
  [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option backward.isDefEq.respectTransparency false in
theorem uS7 {r : ℕ}
    (S T : r6 n M r) (x : M) :
    |c0w g S T x| ≤ g.acp S x * g.acp T x := by
  classical
  let b := g.orthonormalBasis x
  let d := Module.finrank ℝ (Qd (𝓡 n) x)
  let f : (Fin r → Fin d) → ℝ := fun a ↦ S x (fun i ↦ b (a i))
  let q : (Fin r → Fin d) → ℝ := fun a ↦ T x (fun i ↦ b (a i))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f q
  have hS : (∑ a : Fin r → Fin d, f a ^ 2) = (g.acp S x) ^ 2 := by
    change (∑ a : Fin r → Fin d,
      (S x (fun i ↦ b (a i))) ^ 2) = _
    exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  have hT : (∑ a : Fin r → Fin d, q a ^ 2) = (g.acp T x) ^ 2 := by
    change (∑ a : Fin r → Fin d,
      (T x (fun i ↦ b (a i))) ^ 2) = _
    exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  have hsq : |∑ a : Fin r → Fin d, f a * q a| ^ 2 ≤
      (g.acp S x * g.acp T x) ^ 2 := by
    rw [sq_abs, mul_pow]
    simpa only [hS, hT] using hcs
  have uVg : 0 ≤ g.acp S x := Real.sqrt_nonneg _
  have uVh : 0 ≤ g.acp T x := Real.sqrt_nonneg _
  have hprod : 0 ≤ g.acp S x * g.acp T x :=
    mul_nonneg uVg uVh
  change |∑ a : Fin r → Fin d, f a * q a| ≤ _
  nlinarith [hsq, abs_nonneg (∑ a : Fin r → Fin d, f a * q a)]
end PoincareMT.aaH
end
section
open Set Filter Function
open scoped Topology Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qe M]
  [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {m N : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "End" => E →L[ℝ] E
local notation "Data" => ℝ × ((E × (E × End)) × ((E × End) × (E × End)))
noncomputable def ant (N k : ℕ) : ℝ := (k : ℝ) / (N : ℝ)
@[simp] theorem liH (N : ℕ) : ant N 0 = 0 := by
  simp [ant]
@[simp] theorem fMH (hN : 0 < N) : ant N N = 1 := by
  exact div_self (by exact_mod_cast (ne_of_gt hN))
theorem dBd (hN : 0 < N) (k : ℕ) :
    ant N k < ant N (k + 1) := by
  apply div_lt_div_of_pos_right _ (by exact_mod_cast hN)
  exact_mod_cast Nat.lt_succ_self k
def c0B (c : Fin m → Qc M E)
    (cstar : Qc M E) : Sum (Fin m) Unit → Qc M E :=
  Sum.elim c (fun _ => cstar)
def fMD (K : Fin m → Set M) (q : M) : Sum (Fin m) Unit → Set M :=
  Sum.elim K (fun _ => {q})
def cf4 (label : Fin N → Fin m) (k : Fin (N + 1)) : Sum (Fin m) Unit :=
  if h : k.val < N then Sum.inl (label ⟨k.val, h⟩) else Sum.inr ()
def aLU (c : Fin m → Qc M E)
    (cstar : Qc M E) (label : Fin N → Fin m) (k : Fin (N + 1)) :
    Qc M E :=
  c0B c cstar (cf4 label k)
noncomputable def b02 (P : Fin N → ℝ → End) (k : Fin (N + 1)) : End :=
  if h : k.val < N then P ⟨k.val, h⟩ (ant N k.val)
    else ContinuousLinearMap.id ℝ E
noncomputable def cAp (c : Fin m → Qc M E)
    (cstar : Qc M E) (label : Fin N → Fin m)
    (γ : ℝ → M) (k : Fin (N + 1)) : E :=
  aLU c cstar label k (γ (ant N k.val))
noncomputable def bSR (c : Fin m → Qc M E)
    (cstar : Qc M E) (label : Fin N → Fin m)
    (γ : ℝ → M) (P : Fin N → ℝ → End) (j : Fin N) (t : ℝ) : Data :=
  (t, ((c (label j) (γ t), (deriv ((c (label j)) ∘ γ) t, P j t)),
    ((cAp c cstar label γ j.castSucc, b02 P j.castSucc),
      (cAp c cstar label γ j.succ, b02 P j.succ))))
noncomputable def dBe (D : aO g)
    (c : Fin m → Qc M E) (cstar : Qc M E)
    (label : Fin N → Fin m) (γ : ℝ → M) (P : Fin N → ℝ → End)
    (k : Fin (N + 1)) (z : E) : M :=
  (aLU c cstar label k).symm
    (ctl D (aLU c cstar label k)
      (ant N k.val) (cAp c cstar label γ k)
      (b02 P k) z)
noncomputable def b0Z (D : aO g)
    (c : Fin m → Qc M E) (cstar : Qc M E)
    (label : Fin N → Fin m) (γ : ℝ → M) (P : Fin N → ℝ → End)
    (j : Fin N) (k : Fin (N + 1)) (z : E) : E :=
  c (label j) (dBe D c cstar label γ P k z)
noncomputable def cHX (D : aO g)
    (c : Fin m → Qc M E) (cstar : Qc M E)
    (label : Fin N → Fin m) (γ : ℝ → M) (P : Fin N → ℝ → End)
    (j : Fin N) : ℝ → E → E :=
  daQ (ant N j.val) (ant N (j.val + 1))
    ((c (label j)) ∘ γ) (fun t => t • P j t)
    (fun t => -(axl D (c (label j)) (c (label j) (γ t))).bilinearComp
      (t • P j t) (t • P j t))
    (b0Z D c cstar label γ P j j.castSucc)
    (b0Z D c cstar label γ P j j.succ)
noncomputable def gwB (D : aO g)
    (c : Fin m → Qc M E) (cstar : Qc M E)
    (label : Fin N → Fin m) (γ : ℝ → M) (P : Fin N → ℝ → End)
    (j : Fin N) (z : E) (t : ℝ) : M :=
  (c (label j)).symm (cHX D c cstar label γ P j t z)
theorem oKO [T2Space M]
    (c : Fin m → Qc M E) (cstar : Qc M E)
    (K : Fin m → Set M) (q : M)
    (hK : ∀ i, Qg (K i)) (hKs : ∀ i, K i ⊆ (c i).source)
    (hc : ∀ i, Qk (𝓡 n) 𝓘(ℝ, E) ∞ (c i) (c i).source)
    (hi : ∀ i, Qk 𝓘(ℝ, E) (𝓡 n) ∞ (c i).symm (c i).target)
    (hq : q ∈ cstar.source)
    (ab8 : Qk (𝓡 n) 𝓘(ℝ, E) ∞ cstar cstar.source)
    (ctm : Qk 𝓘(ℝ, E) (𝓡 n) ∞ cstar.symm cstar.target)
    (i : Sum (Fin m) Unit) :
    Qg (fMD K q i) ∧
      fMD K q i ⊆ (c0B c cstar i).source ∧
      Qk (𝓡 n) 𝓘(ℝ, E) ∞ (c0B c cstar i)
        (c0B c cstar i).source ∧
      Qk 𝓘(ℝ, E) (𝓡 n) ∞ (c0B c cstar i).symm
        (c0B c cstar i).target := by
  rcases i with i | i
  · exact ⟨hK i, hKs i, hc i, hi i⟩
  · exact ⟨isCompact_singleton, singleton_subset_iff.mpr hq, ab8, ctm⟩
theorem uX9
    (hN : 0 < N) (K : Fin m → Set M) (q : M) (label : Fin N → Fin m)
    (γ : ℝ → M) (P : Fin N → ℝ → End) (hγ1 : γ 1 = q)
    (lU : ∀ j : Fin N, MapsTo γ
      (Icc (ant N j.val) (ant N (j.val + 1))) (interior (K (label j))))
    {L : ℝ} (hL : 1 ≤ L)
    (hP : ∀ j t, t ∈ Icc (ant N j.val) (ant N (j.val + 1)) →
      ‖P j t‖ ≤ L) (k : Fin (N + 1)) :
    γ (ant N k.val) ∈ fMD K q (cf4 label k) ∧
      ‖b02 P k‖ ≤ L := by
  by_cases hk : k.val < N
  · simp only [cf4, b02, dif_pos hk]
    exact ⟨interior_subset (lU ⟨k.val, hk⟩
      ⟨le_rfl, (dBd hN k.val).le⟩),
      hP ⟨k.val, hk⟩ _ ⟨le_rfl, (dBd hN k.val).le⟩⟩
  · have hkN : k.val = N := by omega
    simp only [cf4, b02, dif_neg hk]
    constructor
    · simpa only [fMD, Sum.elim_inr, hkN, fMH hN, hγ1]
        using (mem_singleton q)
    · exact ContinuousLinearMap.norm_id_le.trans hL
theorem liB
    (hN : 0 < N) (c : Fin m → Qc M E)
    (cstar : Qc M E) (label : Fin N → Fin m) (γ : ℝ → M)
    (lU : ∀ j : Fin N, MapsTo γ
      (Icc (ant N j.val) (ant N (j.val + 1))) (c (label j)).source)
    (ab8 : γ 1 ∈ cstar.source) (k : Fin (N + 1)) :
    γ (ant N k.val) ∈ (aLU c cstar label k).source := by
  by_cases hk : k.val < N
  · simp only [aLU, cf4, dif_pos hk,
      c0B, Sum.elim_inl]
    exact lU ⟨k.val, hk⟩ ⟨le_rfl, (dBd hN k.val).le⟩
  · have hkN : k.val = N := by omega
    have hk' : k = Fin.last N := Fin.ext hkN
    subst k
    simpa only [aLU, cf4, dif_neg (Nat.lt_irrefl N),
      Fin.val_last, c0B, Sum.elim_inr, fMH hN] using ab8
theorem ljb
    (c : Fin m → Qc M E) (cstar : Qc M E)
    (label : Fin N → Fin m)
    (hc : ∀ i, Qk (𝓡 n) 𝓘(ℝ, E) ∞ (c i) (c i).source)
    (hi : ∀ i, Qk 𝓘(ℝ, E) (𝓡 n) ∞ (c i).symm (c i).target)
    (ab8 : Qk (𝓡 n) 𝓘(ℝ, E) ∞ cstar cstar.source)
    (ctm : Qk 𝓘(ℝ, E) (𝓡 n) ∞ cstar.symm cstar.target)
    (k : Fin (N + 1)) :
    Qk (𝓡 n) 𝓘(ℝ, E) ∞ (aLU c cstar label k)
      (aLU c cstar label k).source ∧
    Qk 𝓘(ℝ, E) (𝓡 n) ∞ (aLU c cstar label k).symm
      (aLU c cstar label k).target := by
  by_cases hk : k.val < N
  · simpa only [aLU, cf4, dif_pos hk,
      c0B, Sum.elim_inl] using
      And.intro (hc (label ⟨k.val, hk⟩)) (hi (label ⟨k.val, hk⟩))
  · simpa only [aLU, cf4, dif_neg hk,
      c0B, Sum.elim_inr] using And.intro ab8 ctm
theorem jzb
    {c : Qc M E}
    (hc : Qk (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    {γ : ℝ → M} (hγ : Qq 𝓘(ℝ, ℝ) (𝓡 n) 1 γ)
    {a b : ℝ} (hab : a < b) (lU : MapsTo γ (Icc a b) c.source) :
    Qf ℝ 1 (c ∘ γ) (Icc a b) ∧
      Qb (deriv (c ∘ γ)) (Icc a b) ∧
      ∀ t ∈ Icc a b, derivWithin (c ∘ γ) (Icc a b) t = deriv (c ∘ γ) t := by
  let U : Set ℝ := γ ⁻¹' c.source
  have hU : IsOpen U := c.open_source.preimage hγ.continuous
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hx : Qf ℝ 1 (c ∘ γ) U :=
    ((hc.of_le h1).comp hγ.contMDiffOn (fun _ ht => ht)).contDiffOn
  refine ⟨hx.mono lU, (hx.continuousOn_deriv_of_isOpen hU le_rfl).mono lU, ?_⟩
  intro t ht
  exact (((hx.contDiffAt (hU.mem_nhds (lU ht))).differentiableAt
    (by norm_num)).hasDerivAt.hasDerivWithinAt).derivWithin
      ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt ht)
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem uWp [T2Space M]
    (hN : 0 < N) (c : Fin m → Qc M E)
    (cstar : Qc M E) (K : Fin m → Set M)
    (hK : ∀ i, Qg (K i)) (hKs : ∀ i, K i ⊆ (c i).source)
    (hc : ∀ i, Qk (𝓡 n) 𝓘(ℝ, E) ∞ (c i) (c i).source)
    (hi : ∀ i, Qk 𝓘(ℝ, E) (𝓡 n) ∞ (c i).symm (c i).target)
    (q : M) (hq : q ∈ cstar.source)
    (ab8 : Qk (𝓡 n) 𝓘(ℝ, E) ∞ cstar cstar.source)
    (ctm : Qk 𝓘(ℝ, E) (𝓡 n) ∞ cstar.symm cstar.target)
    (label : Fin N → Fin m) (γ : ℝ → M) (P : Fin N → ℝ → End)
    (hγ : Qq 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) (hγ1 : γ 1 = q)
    (lU : ∀ j : Fin N, MapsTo γ
      (Icc (ant N j.val) (ant N (j.val + 1))) (interior (K (label j))))
    (hPC : ∀ j, Qf ℝ 1 (P j)
      (Icc (ant N j.val) (ant N (j.val + 1))))
    {L R : ℝ} (hL : 1 ≤ L)
    (hP : ∀ j t, t ∈ Icc (ant N j.val) (ant N (j.val + 1)) →
      ‖P j t‖ ≤ L)
    (hT : ∀ j t, t ∈ Icc (ant N j.val) (ant N (j.val + 1)) →
      ‖deriv ((c (label j)) ∘ γ) t‖ ≤ L * R)
    (j : Fin N) :
    let cL := aLU c cstar label j.castSucc
    let cR := aLU c cstar label j.succ
    let H := c (label j) '' K (label j)
    let HL := cL '' (K (label j) ∩ fMD K q (cf4 label j.castSucc))
    let HR := cR '' (K (label j) ∩ fMD K q (cf4 label j.succ))
    Qg H ∧ Qg HL ∧ Qg HR ∧ H ⊆ (c (label j)).target ∧
      HL ⊆ cL.target ∩ cL.symm ⁻¹' (c (label j)).source ∧
      HR ⊆ cR.target ∩ cR.symm ⁻¹' (c (label j)).source ∧
      Qb (bSR c cstar label γ P j)
        (Icc (ant N j.val) (ant N (j.val + 1))) ∧
      MapsTo (bSR c cstar label γ P j)
        (Icc (ant N j.val) (ant N (j.val + 1)))
        (fMM (ant N j.val) (ant N (j.val + 1))
          L R H HL HR) := by
  have hv (k : Fin (N + 1)) := uX9 hN K q label γ P hγ1 lU hL hP k
  have he (k : Fin (N + 1)) := oKO c cstar K q hK hKs hc hi hq ab8 ctm
    (cf4 label k)
  have aKF := oLq (c (label j))
    (aLU c cstar label j.castSucc) (aLU c cstar label j.succ)
    (hK (label j)) (he j.castSucc).1 (he j.succ).1
    (hKs (label j)) (he j.castSucc).2.1 (he j.succ).2.1
  refine ⟨aKF.1, aKF.2.1, aKF.2.2.1, aKF.2.2.2.1,
    aKF.2.2.2.2.1, aKF.2.2.2.2.2, ?_, ?_⟩
  · have jU := jzb (hc (label j)) hγ (dBd hN j.val)
      (fun t ht => hKs (label j) (interior_subset (lU j ht)))
    have hleft : Qb
        (fun _ : ℝ =>
          (cAp c cstar label γ j.castSucc,
            b02 P j.castSucc))
        (Icc (ant N j.val) (ant N (j.val + 1))) :=
      continuousOn_const.prodMk continuousOn_const
    have hright : Qb
        (fun _ : ℝ =>
          (cAp c cstar label γ j.succ,
            b02 P j.succ))
        (Icc (ant N j.val) (ant N (j.val + 1))) :=
      continuousOn_const.prodMk continuousOn_const
    exact continuousOn_id.prodMk
      ((jU.1.continuousOn.prodMk (jU.2.1.prodMk (hPC j).continuousOn)).prodMk
        (hleft.prodMk hright))
  · intro t ht
    have hl : γ (ant N j.val) ∈ K (label j) :=
      interior_subset (lU j ⟨le_rfl, (dBd hN j.val).le⟩)
    have hr : γ (ant N (j.val + 1)) ∈ K (label j) :=
      interior_subset (lU j ⟨(dBd hN j.val).le, le_rfl⟩)
    refine ⟨ht, ⟨mem_image_of_mem _ (interior_subset (lU j ht)),
      ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa only [bSR, Metric.mem_closedBall, dist_zero_right] using hT j t ht
    · simpa only [bSR, Metric.mem_closedBall, dist_zero_right] using hP j t ht
    · exact mem_image_of_mem _ ⟨hl, (hv j.castSucc).1⟩
    · simpa only [bSR, Metric.mem_closedBall, dist_zero_right] using (hv j.castSucc).2
    · exact mem_image_of_mem _ ⟨hr, (hv j.succ).1⟩
    · simpa only [bSR, Metric.mem_closedBall, dist_zero_right] using (hv j.succ).2
set_option backward.isDefEq.respectTransparency false in
theorem uYa
    (hN : 0 < N) (c : Fin m → Qc M E)
    (cstar : Qc M E) (label : Fin N → Fin m)
    (γ : ℝ → M) (P : Fin N → ℝ → End)
    (ab8 : Qk (𝓡 n) 𝓘(ℝ, E) ∞ cstar cstar.source)
    (ctm : Qk 𝓘(ℝ, E) (𝓡 n) ∞ cstar.symm cstar.target)
    (hq : γ 1 ∈ cstar.source) (J : E ≃L[ℝ] Qd (𝓡 n) (γ 1))
    (hd : mvfderiv (𝓡 n) cstar (γ 1) = (J.symm : Qd (𝓡 n) (γ 1) →L[ℝ] E))
    (hjoin : ∀ (j : ℕ) (hj : j + 1 < N) (v : E),
      ayx (c (label ⟨j, (Nat.lt_succ_self j).trans hj⟩))
          (P ⟨j, (Nat.lt_succ_self j).trans hj⟩ (ant N (j + 1)) v)
          (γ (ant N (j + 1))) =
        ayx (c (label ⟨j + 1, hj⟩))
          (P ⟨j + 1, hj⟩ (ant N (j + 1)) v) (γ (ant N (j + 1))))
    (j6 : ∀ j : Fin N, j.val + 1 = N → ∀ v,
      ayx (c (label j)) (P j 1 v) (γ 1) = J v)
    (j : Fin N) :
    (∀ v, ayx (c (label j)) (P j (ant N j.val) v)
      (γ (ant N j.val)) =
        ayx (aLU c cstar label j.castSucc)
          (b02 P j.castSucc v) (γ (ant N j.val))) ∧
    (∀ v, ayx (c (label j)) (P j (ant N (j.val + 1)) v)
      (γ (ant N (j.val + 1))) =
        ayx (aLU c cstar label j.succ)
          (b02 P j.succ v) (γ (ant N (j.val + 1)))) := by
  constructor
  · intro v
    simp [aLU, cf4, c0B,
      b02, j.isLt]
  · intro v
    by_cases hj : j.val + 1 < N
    · simpa [aLU, cf4, c0B,
        b02, hj] using hjoin j.val hj v
    · have hjN : j.val + 1 = N := by omega
      have he := (j6 j hjN v).trans
        (li3 ab8 ctm hq J hd v).symm
      have htime : ant N (j.val + 1) = 1 := by
        rw [hjN, fMH hN]
      rw [htime]
      simpa [aLU, cf4, c0B,
        b02, hj, hjN, fMH hN] using he
private theorem uYb
    (hN : 0 < N) (c : Fin m → Qc M E)
    (cstar : Qc M E) (label : Fin N → Fin m) (γ : ℝ → M)
    (lU : ∀ j : Fin N, MapsTo γ
      (Icc (ant N j.val) (ant N (j.val + 1))) (c (label j)).source)
    (ab8 : γ 1 ∈ cstar.source) (j : Fin N) (k : Fin (N + 1))
    (hk : k = j.castSucc ∨ k = j.succ) :
    γ (ant N k.val) ∈ (c (label j)).source ∧
      γ (ant N k.val) ∈ (aLU c cstar label k).source := by
  refine ⟨?_, liB hN c cstar label γ lU ab8 k⟩
  rcases hk with rfl | rfl
  · exact lU j ⟨le_rfl, (dBd hN j.val).le⟩
  · exact lU j ⟨(dBd hN j.val).le, le_rfl⟩
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
theorem oKQ [T2Space M] (D : aO g)
    (hN : 0 < N) (c : Fin m → Qc M E)
    (cstar : Qc M E) (label : Fin N → Fin m)
    (γ : ℝ → M) (P : Fin N → ℝ → End)
    (hc : ∀ i, Qk (𝓡 n) 𝓘(ℝ, E) ∞ (c i) (c i).source)
    (hi : ∀ i, Qk 𝓘(ℝ, E) (𝓡 n) ∞ (c i).symm (c i).target)
    (lU : ∀ j : Fin N, MapsTo γ
      (Icc (ant N j.val) (ant N (j.val + 1))) (c (label j)).source)
    (ab8 : Qk (𝓡 n) 𝓘(ℝ, E) ∞ cstar cstar.source)
    (ctm : Qk 𝓘(ℝ, E) (𝓡 n) ∞ cstar.symm cstar.target)
    (hq : γ 1 ∈ cstar.source) (J : E ≃L[ℝ] Qd (𝓡 n) (γ 1))
    (hd : mvfderiv (𝓡 n) cstar (γ 1) = (J.symm : Qd (𝓡 n) (γ 1) →L[ℝ] E))
    (hjoin : ∀ (j : ℕ) (hj : j + 1 < N) (v : E),
      ayx (c (label ⟨j, (Nat.lt_succ_self j).trans hj⟩))
          (P ⟨j, (Nat.lt_succ_self j).trans hj⟩ (ant N (j + 1)) v)
          (γ (ant N (j + 1))) =
        ayx (c (label ⟨j + 1, hj⟩))
          (P ⟨j + 1, hj⟩ (ant N (j + 1)) v) (γ (ant N (j + 1))))
    (j6 : ∀ j : Fin N, j.val + 1 = N → ∀ v,
      ayx (c (label j)) (P j 1 v) (γ 1) = J v)
    (j : Fin N) (k : Fin (N + 1)) (hk : k = j.castSucc ∨ k = j.succ) :
    let s := ant N k.val
    let Y := cAp c cstar label γ k
    let A := s • P j s
    let B := -(axl D (c (label j)) (c (label j) (γ s))).bilinearComp A A
    P j s = (fderiv ℝ ((c (label j)) ∘ (aLU c cstar label k).symm) Y).comp
      (b02 P k) ∧
      Qs ℝ ∞ (b0Z D c cstar label γ P j k) 0 ∧
      b0Z D c cstar label γ P j k 0 = c (label j) (γ s) ∧
      fderiv ℝ (b0Z D c cstar label γ P j k) 0 = A ∧
      fderiv ℝ (fderiv ℝ (b0Z D c cstar label γ P j k)) 0 = B := by
  have hsrc := uYb hN c cstar label γ lU hq j k hk
  have hvc := ljb c cstar label hc hi ab8 ctm k
  have hInv : (aLU c cstar label k).symm
      (cAp c cstar label γ k) = γ (ant N k.val) :=
    (aLU c cstar label k).left_inv hsrc.2
  have hmatch : ∀ v, ayx (c (label j)) (P j (ant N k.val) v)
      (γ (ant N k.val)) =
        ayx (aLU c cstar label k)
          (b02 P k v) (γ (ant N k.val)) := by
    have hm := uYa hN c cstar label γ P ab8 ctm hq J hd hjoin j6 j
    rcases hk with rfl | rfl
    · exact hm.1
    · exact hm.2
  have hy : cAp c cstar label γ k ∈
      (aLU c cstar label k).target :=
    (aLU c cstar label k).map_source hsrc.2
  have hnew : (aLU c cstar label k).symm
      (cAp c cstar label γ k) ∈ (c (label j)).source := by
    rw [hInv]
    exact hsrc.1
  have hP := uXr hvc.1 hvc.2 (hc (label j)) (hi (label j)) hy hnew
    (bFI := b02 P k) (bi7 := P j (ant N k.val))
    (by intro v; rw [hInv]; exact hmatch v)
  have qO := uXu D hvc.1 hvc.2 (hc (label j)) (hi (label j))
    hy hnew (ant N k.val) (b02 P k) (P j (ant N k.val)) hP
  refine ⟨hP, qO.1, ?_, qO.2.2.1, ?_⟩
  · exact qO.2.1.trans (congrArg (c (label j)) hInv)
  · simpa +instances only [Function.comp_apply, hInv] using! qO.2.2.2.1
private theorem uYc (D : aO g)
    (c : Qc M E) (s : ℝ) (x : E) (P : End) (z : E) :
    bdM x (s • P)
      (-(axl D c x).bilinearComp (s • P) (s • P)) z =
        ctl D c s x P z := by
  simp only [bdM, ctl, neg_apply,
    ContinuousLinearMap.bilinearComp_apply, smul_apply, smul_neg, sub_eq_add_neg]
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem oKM (D : aO g)
    (hN : 0 < N) (c : Fin m → Qc M E)
    (cstar : Qc M E) (label : Fin N → Fin m)
    (γ : ℝ → M) (P : Fin N → ℝ → End)
    (lU : ∀ j : Fin N, MapsTo γ
      (Icc (ant N j.val) (ant N (j.val + 1))) (c (label j)).source)
    (hq : γ 1 ∈ cstar.source) (j : Fin N)
    (hPL : P j (ant N j.val) =
      (fderiv ℝ ((c (label j)) ∘ (aLU c cstar label j.castSucc).symm)
        (cAp c cstar label γ j.castSucc)).comp
        (b02 P j.castSucc))
    (hPR : P j (ant N (j.val + 1)) =
      (fderiv ℝ ((c (label j)) ∘ (aLU c cstar label j.succ).symm)
        (cAp c cstar label γ j.succ)).comp
        (b02 P j.succ)) (t : ℝ) (z : E) :
    cHX D c cstar label γ P j t z =
      dQO D (c (label j)) (aLU c cstar label j.castSucc)
        (aLU c cstar label j.succ)
        (ant N j.val) (ant N (j.val + 1))
        (bSR c cstar label γ P j t) z := by
  have hInv (k : Fin (N + 1)) : (aLU c cstar label k).symm
      (cAp c cstar label γ k) = γ (ant N k.val) :=
    (aLU c cstar label k).left_inv
      (liB hN c cstar label γ lU hq k)
  simp only [cHX, daQ, uYc,
    dQO, dQQ, ibS, ibT,
    bSR, dQR, daS, esh, dBf, d7y, dBg, d7z,
    b0Z, dBe, Function.comp_apply, Fin.val_castSucc,
    Fin.val_succ, hInv, ← hPL, ← hPR]
theorem uYd (D : aO g)
    (hN : 0 < N) (c : Fin m → Qc M E)
    (cstar : Qc M E) (label : Fin N → Fin m)
    (γ : ℝ → M) (P : Fin N → ℝ → End) (j : Fin N) :
    cHX D c cstar label γ P j (ant N j.val) =
        b0Z D c cstar label γ P j j.castSucc ∧
      cHX D c cstar label γ P j (ant N (j.val + 1)) =
        b0Z D c cstar label γ P j j.succ := by
  have hba : ant N (j.val + 1) - ant N j.val ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (dBd hN j.val))
  constructor <;> funext z
  · simp only [cHX, daQ, sub_self,
      div_self hba, one_smul, zero_div, zero_smul]
    abel
  · simp only [cHX, daQ, sub_self,
      div_self hba, one_smul, zero_div, zero_smul]
    abel
set_option backward.isDefEq.respectTransparency false in
theorem oKR (D : aO g)
    (hN : 0 < N) (c : Fin m → Qc M E)
    (cstar : Qc M E) (label : Fin N → Fin m)
    (γ : ℝ → M) (P : Fin N → ℝ → End) (j : Fin N) (z : E)
    (hdom : (bSR c cstar label γ P j (ant N j.val), z) ∈
      dnc D (c (label j)) (aLU c cstar label j.castSucc)
        (aLU c cstar label j.succ)
        (ant N j.val) (ant N (j.val + 1))) :
    gwB D c cstar label γ P j z (ant N j.val) =
        dBe D c cstar label γ P j.castSucc z ∧
      gwB D c cstar label γ P j z (ant N (j.val + 1)) =
        dBe D c cstar label γ P j.succ z := by
  have he := uYd D hN c cstar label γ P j
  constructor
  · unfold gwB
    rw [he.1]
    exact (c (label j)).left_inv hdom.2.1.2
  · unfold gwB
    rw [he.2]
    exact (c (label j)).left_inv hdom.2.2.1.2
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
theorem oKS [T2Space M] (D : aO g)
    (c : Fin m → Qc M E) (cstar : Qc M E)
    (label : Fin N → Fin m) (γ : ℝ → M) (P : Fin N → ℝ → End)
    (hc : ∀ i, Qk (𝓡 n) 𝓘(ℝ, E) ∞ (c i) (c i).source)
    (hi : ∀ i, Qk 𝓘(ℝ, E) (𝓡 n) ∞ (c i).symm (c i).target)
    (hγ : Qq 𝓘(ℝ, ℝ) (𝓡 n) 1 γ)
    (lU : ∀ j : Fin N, MapsTo γ
      (Icc (ant N j.val) (ant N (j.val + 1))) (c (label j)).source)
    (hP : ∀ j, Qf ℝ 1 (P j)
      (Icc (ant N j.val) (ant N (j.val + 1))))
    (j : Fin N) (z : E) :
    Qf ℝ 1 (fun t => cHX D c cstar label γ P j t z)
      (Icc (ant N j.val) (ant N (j.val + 1))) := by
  let a := ant N j.val
  let b := ant N (j.val + 1)
  let x : ℝ → E := (c (label j)) ∘ γ
  let A : ℝ → End := fun t => t • P j t
  let B : ℝ → E →L[ℝ] E →L[ℝ] E := fun t =>
    -(axl D (c (label j)) (x t)).bilinearComp (A t) (A t)
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hx : Qf ℝ 1 x (Icc a b) :=
    (((hc (label j)).of_le h1).comp hγ.contMDiffOn (lU j)).contDiffOn
  have hAz : Qf ℝ 1 (fun t => A t z) (Icc a b) :=
    contDiffOn_id.smul ((hP j).clm_apply contDiffOn_const)
  have hG : Qf ℝ 1
      (fun t => axl D (c (label j)) (x t)) (Icc a b) :=
    ((d5L D (hc (label j)) (hi (label j))).of_le h1).comp hx
      (fun t ht => (c (label j)).map_source (lU j ht))
  have z8 : Qf ℝ 1 (fun t => bdM (x t) (A t) (B t) z) (Icc a b) := by
    simpa only [bdM, B, neg_apply, ContinuousLinearMap.bilinearComp_apply,
      smul_neg, sub_eq_add_neg] using
      (hx.add hAz).sub (((hG.clm_apply hAz).clm_apply hAz).const_smul (1 / 2 : ℝ))
  have hwl : Ql ℝ 1 (fun t : ℝ => (b - t) / (b - a)) :=
    (contDiff_const.sub contDiff_id).div_const (b - a)
  have hwr : Ql ℝ 1 (fun t : ℝ => (t - a) / (b - a)) :=
    (contDiff_id.sub contDiff_const).div_const (b - a)
  exact (z8.add (hwl.contDiffOn.smul contDiffOn_const)).add
    (hwr.contDiffOn.smul contDiffOn_const)
theorem uWv [T2Space M] (D : aO g)
    (c : Fin m → Qc M E) (cstar : Qc M E)
    (label : Fin N → Fin m) (γ : ℝ → M) (P : Fin N → ℝ → End)
    (hc : ∀ i, Qk (𝓡 n) 𝓘(ℝ, E) ∞ (c i) (c i).source)
    (hi : ∀ i, Qk 𝓘(ℝ, E) (𝓡 n) ∞ (c i).symm (c i).target)
    (hγ : Qq 𝓘(ℝ, ℝ) (𝓡 n) 1 γ)
    (lU : ∀ j : Fin N, MapsTo γ
      (Icc (ant N j.val) (ant N (j.val + 1))) (c (label j)).source)
    (hP : ∀ j, Qf ℝ 1 (P j)
      (Icc (ant N j.val) (ant N (j.val + 1))))
    (j : Fin N) (z : E)
    (htarget : MapsTo (fun t => cHX D c cstar label γ P j t z)
      (Icc (ant N j.val) (ant N (j.val + 1))) (c (label j)).target) :
    Qk 𝓘(ℝ, ℝ) (𝓡 n) 1 (gwB D c cstar label γ P j z)
      (Icc (ant N j.val) (ant N (j.val + 1))) := by
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  exact ((hi (label j)).of_le h1).comp
    (oKS D c cstar label γ P hc hi hγ lU hP j z).contMDiffOn
    htarget
theorem uYe (D : aO g)
    (c : Qc M E) (q : M) (hq : q ∈ c.source) (h0 : c q = 0)
    (hH : ∀ i a b, D.k8 (bWS c i) q a b = 0) :
    axl D c 0 = 0 := by
  have hinv : c.symm 0 = q := by rw [← h0]; exact c.left_inv hq
  have hHz : ∀ i a b, D.k8 (bWS c i) (c.symm 0) a b = 0 := by
    intro i a b
    rw [hinv]
    exact hH i a b
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  simp only [axl, sum_apply, smul_apply, hHz, neg_zero,
    zero_smul, zero_apply, Finset.sum_const_zero]
theorem uWs (D : aO g)
    (hN : 0 < N) (c : Fin m → Qc M E)
    (cstar : Qc M E) (label : Fin N → Fin m)
    (γ : ℝ → M) (P : Fin N → ℝ → End)
    (hsrc : γ 0 ∈ (c (label ⟨0, hN⟩)).source) (z : E) :
    dBe D c cstar label γ P 0 z = γ 0 := by
  simpa [dBe, aLU, cf4, c0B,
    cAp, b02, ant, ctl, hN]
    using (c (label ⟨0, hN⟩)).left_inv hsrc
theorem uWt (D : aO g)
    (hN : 0 < N) (c : Fin m → Qc M E)
    (cstar : Qc M E) (label : Fin N → Fin m)
    (γ : ℝ → M) (P : Fin N → ℝ → End)
    (hq : γ 1 ∈ cstar.source) (h0 : cstar (γ 1) = 0)
    (hH : ∀ i a b, D.k8 (bWS cstar i) (γ 1) a b = 0) (z : E) :
    dBe D c cstar label γ P (Fin.last N) z = cstar.symm z := by
  have hG := uYe D cstar (γ 1) hq h0 hH
  simp [dBe, aLU, cf4, c0B,
    cAp, b02, ctl,
    fMH hN, h0, hG]
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
theorem uWq [T2Space M] (D : aO g)
    (c : Fin m → Qc M E) (cstar : Qc M E)
    (label : Fin N → Fin m) (γ : ℝ → M) (P : Fin N → ℝ → End)
    (hc : ∀ i, Qk (𝓡 n) 𝓘(ℝ, E) ∞ (c i) (c i).source)
    (hi : ∀ i, Qk 𝓘(ℝ, E) (𝓡 n) ∞ (c i).symm (c i).target)
    (ab8 : Qk (𝓡 n) 𝓘(ℝ, E) ∞ cstar cstar.source)
    (ctm : Qk 𝓘(ℝ, E) (𝓡 n) ∞ cstar.symm cstar.target)
    (j : Fin N) (ρ : ℝ)
    (aWX : Qb (bSR c cstar label γ P j)
      (Icc (ant N j.val) (ant N (j.val + 1))))
    (hbase : MapsTo (bSR c cstar label γ P j)
      (Icc (ant N j.val) (ant N (j.val + 1)))
      (gwL (c (label j)) (aLU c cstar label j.castSucc)
        (aLU c cstar label j.succ)))
    (hdom : ∀ z : E, ‖z‖ < ρ →
      MapsTo (fun t => (bSR c cstar label γ P j t, z))
        (Icc (ant N j.val) (ant N (j.val + 1)))
        (dnc D (c (label j)) (aLU c cstar label j.castSucc)
          (aLU c cstar label j.succ)
          (ant N j.val) (ant N (j.val + 1)))) :
    let e : ℝ → E → ℝ := fun t =>
      clS g D (c (label j)) (aLU c cstar label j.castSucc)
        (aLU c cstar label j.succ)
        (ant N j.val) (ant N (j.val + 1)) (bSR c cstar label γ P j t)
    (∀ z, ‖z‖ < ρ → Qb (fun t => e t z)
      (Icc (ant N j.val) (ant N (j.val + 1)))) ∧
    Qb (fun t => fderiv ℝ (e t) 0)
      (Icc (ant N j.val) (ant N (j.val + 1))) ∧
    Qb (fun t => fderiv ℝ (fderiv ℝ (e t)) 0)
      (Icc (ant N j.val) (ant N (j.val + 1))) := by
  have hl := ljb c cstar label hc hi ab8 ctm j.castSucc
  have hr := ljb c cstar label hc hi ab8 ctm j.succ
  have qO := uYf D (hc (label j)) (hi (label j))
    hl.1 hl.2 hr.1 hr.2 (ant N j.val) (ant N (j.val + 1))
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hc' := (ljc D (hc (label j)) (hi (label j))
      hl.1 hl.2 hr.1 hr.2 (ant N j.val) (ant N (j.val + 1))).continuousOn
    have hpair : Qb
        (fun t => (bSR c cstar label γ P j t, z))
        (Icc (ant N j.val) (ant N (j.val + 1))) :=
      aWX.prodMk continuousOn_const
    simpa +instances only [Function.comp_def] using! hc'.comp hpair (hdom z hz)
  · simpa +instances only [Function.comp_def] using! qO.1.comp aWX hbase
  · simpa +instances only [Function.comp_def] using! qO.2.comp aWX hbase
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter
universe u
namespace PoincareMT.aaH
set_option backward.isDefEq.respectTransparency false in
private theorem uTB
    {E : Type*} [Qo E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {k : ℕ} (A : ℝ → MultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ)
    {S : (Fin k → E) → ℝ} {t : ℝ}
    (hA : ∀ w, Qj (fun s ↦ A s w) (S w) t)
    {c : ℝ → E} {c' : E} (hc : Qj c c' t)
    (v : Fin k → E) (i : Fin k) :
    Qj (fun s ↦ A s (Function.update v i (c s)))
      (S (Function.update v i (c t)) +
        A t (Function.update v i c')) t := by
  classical
  have caO (s : ℝ) (z : E) :
      A s (Function.update v i z) =
        ∑ q, inner ℝ (b q) z * A s (Function.update v i (b q)) := by
    conv_lhs => rw [← b.sum_repr' z]
    rw [(A s).map_update_sum]
    simp only [MultilinearMap.map_update_smul, smul_eq_mul]
  have uTC := HasDerivAt.fun_sum (u := Finset.univ)
    (fun q _ ↦ (hA (Function.update v i (b q))).const_mul (inner ℝ (b q) (c t)))
  have hS : S (Function.update v i (c t)) =
      ∑ q, inner ℝ (b q) (c t) * S (Function.update v i (b q)) :=
    (hA (Function.update v i (c t))).unique
      (uTC.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ caO s (c t)))
  have hInner (q : ι) :
      Qj (fun s ↦ inner ℝ (b q) (c s)) (inner ℝ (b q) c') t := by
    simpa only [Function.comp_def, innerSL_apply_apply] using!
      (innerSL ℝ (b q)).hasFDerivAt.comp_hasDerivAt t hc
  have uTD := HasDerivAt.fun_sum (u := Finset.univ)
    (fun q _ ↦ (hInner q).mul (hA (Function.update v i (b q))))
  have dQI :
      (∑ q, (inner ℝ (b q) c' * A t (Function.update v i (b q)) +
        inner ℝ (b q) (c t) * S (Function.update v i (b q)))) =
      S (Function.update v i (c t)) + A t (Function.update v i c') := by
    rw [Finset.sum_add_distrib, ← caO t c', ← hS, add_comm]
  exact (uTD.congr_deriv dQI).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ caO s (c s))
variable {n : ℕ} {M : Type u} [Qe M]
  [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
  {J : Set ℝ}
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem uSw (F : bY n M J)
    {k : ℕ} {T : ℝ → r6 n M k}
    (hT : ∀ s, vX (T s))
    (caP : ∀ (U : Set M), IsOpen U →
      ∀ (X : Fin k → (y : M) → Qd (𝓡 n) y),
        (∀ i, Qk (𝓡 n)
          ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (X i)) U) →
        Qk (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M ↦ T p.1 p.2 (fun i ↦ X i p.2))
          (J ×ˢ U))
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (a : Qd (𝓡 n) x)
    (v : Fin k → Qd (𝓡 n) x) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    let S : r6 n M k :=
      fun y w ↦ deriv (fun s ↦ T s y w) t
    Qj
      (fun s ↦ (F.connection s).j7 (T s)
        x (Fin.cons a v))
      (D.j7 S x (Fin.cons a v) +
        ∑ i, ∑ q,
          (D.j7 D.v9 x ![a, v i, b q] +
            D.j7 D.v9 x ![v i, a, b q] -
            D.j7 D.v9 x ![b q, a, v i]) *
          T t x (Function.update v i (b q))) t := by
  classical
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  let S : r6 n M k :=
    fun y w ↦ deriv (fun s ↦ T s y w) t
  let B (i : Fin k) (q : Fin (Module.finrank ℝ (Qd (𝓡 n) x))) :=
    D.j7 D.v9 x ![a, v i, b q] +
      D.j7 D.v9 x ![v i, a, b q] -
      D.j7 D.v9 x ![b q, a, v i]
  change Qj
    (fun s ↦ (F.connection s).j7 (T s) x (Fin.cons a v))
    (D.j7 S x (Fin.cons a v) +
      ∑ i, ∑ q, B i q * T t x (Function.update v i (b q))) t
  have aLS (y : M) (w : Fin k → Qd (𝓡 n) y) :
      Qj (fun s ↦ T s y w) (S y w) t := by
    let e := trivializationAt (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) y
    let W := fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (w i)
    have hW (i : Fin k) : Qk (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (W i)) e.baseSet :=
      avC (w i)
    have uTE : Qk 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun s : ℝ ↦ (s, y)) J := contMDiffOn_id.prodMk contMDiffOn_const
    have bFE := (caP e.baseSet e.open_baseSet W hW).comp uTE
      (show MapsTo (fun s : ℝ ↦ (s, y)) J (J ×ˢ e.baseSet) from
        fun _ hs ↦ ⟨hs, FiberBundle.mem_baseSet_trivializationAt' y⟩)
    have bnV : Qk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s ↦ T s y w) J := by
      apply bFE.congr
      intro s _
      change T s y w = T s y (fun i ↦ W i y)
      simp only [W, FiberBundle.extend_apply_self]
    exact ((bnV.contMDiffAt (mem_interior_iff_mem_nhds.mp ht)).contDiffAt
      |>.differentiableAt (by simp)).hasDerivAt
  let e := trivializationAt (Qa ℝ (Fin n))
    (Qd (𝓡 n) : M → Type _) x
  let X := FiberBundle.extend (Qa ℝ (Fin n)) a
  let V := fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (v i)
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hX : Qk (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) e.baseSet :=
    avC a
  have hV (i : Fin k) : Qk (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (V i)) e.baseSet :=
    avC (v i)
  have uTF := c64 e.open_baseSet
    (caP e.baseSet e.open_baseSet V hV) ht hx
    (fun y _ ↦ aLS y (fun i ↦ V i y)) a
  let C (i : Fin k) (s : ℝ) := (F.connection s).connection (V i) x a
  let C' (i : Fin k) := ∑ q, (-B i q) • b q
  have uTG (i : Fin k) : Qj (C i) (C' i) t := by
    have h := uTv F e.open_baseSet hX (hV i) ht hx
    simp only [X, V, FiberBundle.extend_apply_self] at h
    apply h.congr_deriv
    apply Finset.sum_congr rfl
    intro q _
    congr 1
    dsimp only [B, D, b]
    ring
  choose A hA using fun s ↦ (hT s).1 x
  have uTH (w : Fin k → Qd (𝓡 n) x) :
      Qj (fun s ↦ A s w) (S x w) t :=
    (aLS x w).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (hA s w).symm)
  have ibu (i : Fin k) :
      Qj (fun s ↦ T s x (Function.update v i (C i s)))
        (S x (Function.update v i (C i t)) +
          T t x (Function.update v i (C' i))) t := by
    have h := uTB b A uTH (uTG i) v i
    simpa only [← hA] using h
  have uTI (i : Fin k) :
      T t x (Function.update v i (C' i)) =
        -(∑ q, B i q * T t x (Function.update v i (b q))) := by
    rw [hA, show C' i = ∑ q, (-B i q) • b q from rfl,
      (A t).map_update_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [(A t).map_update_smul, hA]
    simp only [smul_eq_mul, neg_mul]
  have cti :
      (∑ i, T t x (Function.update v i (C' i))) =
        -(∑ i, ∑ q, B i q * T t x (Function.update v i (b q))) := by
    simp_rw [uTI]
    rw [Finset.sum_neg_distrib]
  have dQI :
      mvfderiv (𝓡 n) (fun y ↦ S y (fun i ↦ V i y)) x a -
        ∑ i, (S x (Function.update v i (C i t)) +
          T t x (Function.update v i (C' i))) =
      D.j7 S x (Fin.cons a v) +
        ∑ i, ∑ q, B i q * T t x (Function.update v i (b q)) := by
    rw [Finset.sum_add_distrib, cti]
    simp only [aO.j7, Fin.cons_zero, Fin.cons_succ]
    dsimp only [C, V, D]
    ring
  have h := uTF.sub (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ ↦ ibu i))
  exact h.congr_deriv dQI
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qe M]
  [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
  {J : Set ℝ}
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem uUi (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (u v : Qd (𝓡 n) x) :
    Qj (fun s ↦ (F.connection s).e4 x u v)
      ((F.connection t).agS (F.connection t).v9 x ![u, v] +
        (F.connection t).bhf x u v) t := by
  classical
  let g := F.metric t
  let D := F.connection t
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E := Qd (𝓡 n) x
  let e := g.orthonormalBasis x
  let H := D.aaC D.v9 2 x
  let V (a b c d : E) :=
    -2 * D.e4 x (D.curvature x a b d) c - H ![a, b, d, c] - H ![a, d, b, c] +
      H ![a, c, b, d] + H ![b, a, d, c] + H ![b, d, a, c] - H ![b, c, a, d]
  let S (a c : E) := ∑ i, ∑ j, D.jW x a (e i) c (e j) * D.e4 x (e i) (e j)
  let Q (a c : E) := ∑ i, D.e4 x a (e i) * D.e4 x (e i) c
  let C (a c : E) := ∑ i, H ![e i, a, e i, c]
  let L (a c : E) := ∑ i, H ![e i, e i, a, c]
  let r (a c : E) := (∑ i, V a (e i) c (e i)) + 2 * S a c
  have hr (a c : E) : Qj (fun s ↦ (F.connection s).e4 x a c) (r a c) t := by
    have hd := uT9 F x a c
      (fun b d ↦ V a b c d) ht
      (fun b d ↦ oJJ F ht x a b c d)
    apply hd.congr_deriv
    change (∑ i, V a (e i) c (e i)) +
      2 * (∑ i, ∑ j, D.e4 x (e i) (e j) * D.jW x a (e i) c (e j)) = r a c
    dsimp only [r, S]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact mul_comm _ _
  have uUj (a c : E) :
      D.e4 x a c = ∑ j, g.inner x (e j) a * D.e4 x (e j) c := by
    obtain ⟨P, hP⟩ := (isSmoothCovariantTensor_ricciEvaluation D).1 x
    let R := P.toLinearMap ![0, c] 0
    have hR (a : E) : R a = D.e4 x a c := by
      have hu : Function.update ![0, c] 0 a = ![a, c] := by
        funext i
        fin_cases i <;> simp [Function.update]
      change P (Function.update ![0, c] 0 a) = D.e4 x a c
      rw [hu]
      exact (hP ![a, c]).symm
    calc
      D.e4 x a c = R a := (hR a).symm
      _ = R (∑ j, inner ℝ (e j) a • e j) := congrArg R (e.sum_repr' a).symm
      _ = ∑ j, inner ℝ (e j) a * D.e4 x (e j) c := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [map_smul, hR]
        rfl
      _ = _ := rfl
  have d7 (a c : E) :
      (∑ i, D.e4 x (D.curvature x a (e i) (e i)) c) = Q a c := by
    calc
      _ = ∑ i, ∑ j, D.jW x a (e i) (e j) (e i) * D.e4 x (e j) c := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [uUj]
        apply Finset.sum_congr rfl
        intro j hj
        rw [g.symm]
        rfl
      _ = Q a c := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.sum_mul]
        rfl
  have hdiv (a c : E) :
      (∑ i, H ![a, e i, e i, c]) = (1 / 2 : ℝ) * D.k8 D.aF x a c :=
    uUk D x a c
  have htrace (a c : E) :
      (∑ i, H ![a, c, e i, e i]) = D.k8 D.aF x a c :=
    uUl D x a c
  have hV (a c : E) (i) :
      V a (e i) c (e i) = -2 * D.e4 x (D.curvature x a (e i) (e i)) c -
        2 * H ![a, e i, e i, c] + H ![a, c, e i, e i] +
          H ![e i, a, e i, c] + H ![e i, e i, a, c] - H ![e i, c, e i, a] := by
    have hs : H ![e i, c, a, e i] = H ![e i, c, e i, a] :=
      jyZ D x (e i) c a (e i)
    dsimp only [V]
    rw [hs]
    ring
  have zF (a c : E) : r a c = D.bhf x a c + L a c + C a c - C c a := by
    have hsum : (∑ i, V a (e i) c (e i)) = -2 * Q a c + C a c + L a c - C c a := by
      simp only [hV, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [d7, hdiv, htrace]
      dsimp only [C, L]
      ring
    have aQ9 : D.bhf x a c = 2 * S a c - 2 * Q a c := rfl
    dsimp only [r]
    rw [hsum, aQ9]
    ring
  have uUm (a c : E) : L a c = L c a := by
    apply Finset.sum_congr rfl
    intro i hi
    exact jyZ D x (e i) (e i) a c
  have uUn (a c : E) : r a c = r c a := by
    have heq : (fun s ↦ (F.connection s).e4 x c a) =
        (fun s ↦ (F.connection s).e4 x a c) := by
      funext s
      exact ricci_symm (F.connection s) x c a
    have hd := hr c a
    rw [heq] at hd
    exact (hr a c).unique hd
  have aoC : r u v = D.bhf x u v + L u v := by
    have h1 := zF u v
    have h2 := zF v u
    rw [uUn v u, uUo D x v u, uUm v u] at h2
    linarith only [h1, h2]
  have hL : L u v = D.agS D.v9 x ![u, v] := by
    rfl
  apply (hr u v).congr_deriv
  rw [aoC, hL, add_comm]
end PoincareMT.aaH
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oY.aRX
variable {n : ℕ} {M : Type*} [Qe M]
  [Qi (Qa ℝ (Fin n)) M] [Qm (𝓡 n) ∞ M]
  {a b : ℝ}
theorem yT2 {F : bY n M (Set.Icc a b)}
    (G : aRX F) (c : ℝ → ℝ → M) (hc : aeE F c) :
    Qq ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ (G.aSI c) := by
  let := G.charts.chartedSpace
  let : Qi (ℝ × ℝ) (ℝ × ℝ) := prodChartedSpace ℝ ℝ ℝ ℝ
  have aak := hc.aoa
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at aak
  have hj : Qq ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × aQq a b => (z.1, (z.2 : ℝ))) :=
    contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
  have hbase : Qq ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞
      (fun z : ℝ × aQq a b => c z.1 z.2) := by
    rw [← contMDiffOn_univ]
    exact aak.comp hj.contMDiffOn (fun z _ => ⟨mem_univ _, z.2.property⟩)
  exact G.charts.bvg.comp (hbase.prodMk contMDiff_snd)
theorem jrH {F : bY n M (Set.Icc a b)}
    (G : aRX F) (c : ℝ → ℝ → M) (hc : aeE F c)
    (t : aQq a b) (x : ℝ) :
    G.jry c (x, t) =
      fdz G c t x + G.charts.ajt (G.aSI c (x, t)) := by
  let := G.charts.chartedSpace
  let : Qi (ℝ × ℝ) (ℝ × ℝ) := prodChartedSpace ℝ ℝ ℝ ℝ
  let I := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)
  let j := fun z : ℝ × aQq a b => (z.1, (z.2 : ℝ))
  have aak := hc.aoa
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at aak
  have hcd := (aak.contMDiffAt (x := (x, (t : ℝ)))
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x, t.property⟩)).mdifferentiableAt
    (by simp)
  have qaE : Qw I 𝓘(ℝ, ℝ)
      (fun z : ℝ × aQq a b => (z.2 : ℝ)) (x, t) :=
    (contMDiff_subtype_val.comp contMDiff_snd).mdifferentiableAt (n := ∞) (by simp)
  have lB : mfderiv I 𝓘(ℝ, ℝ)
      (fun z : ℝ × aQq a b => (z.2 : ℝ)) (x, t) (0, 1) = 1 := by
    have h := mfderiv_comp_apply
      (I := I) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
      (f := (Prod.snd : ℝ × aQq a b → aQq a b))
      (g := (Subtype.val : aQq a b → ℝ)) (x, t)
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      mdifferentiableAt_snd (0, 1)
    rw [Poincare.l9.Realization.cIN, mfderiv_snd] at h
    exact h
  have hj : mfderiv I I j (x, t) (0, 1) = (0, 1) := by
    erw [mfderiv_prodMk mdifferentiableAt_fst qaE]
    rw [mfderiv_fst]
    change (0, mfderiv I 𝓘(ℝ, ℝ)
      (fun z : ℝ × aQq a b => (z.2 : ℝ)) (x, t) (0, 1)) = (0, 1)
    rw [lB]
  have ag1 : mfderiv I (𝓡 n)
      (fun z : ℝ × aQq a b => c z.1 z.2) (x, t) (0, 1) =
        adK F c t x := by
    have h := mfderiv_comp_apply (I := I) (I' := I) (I'' := 𝓡 n)
      (f := j) (g := fun z : ℝ × ℝ => c z.1 z.2) (x, t) hcd
      (mdifferentiableAt_fst.prodMk qaE) (0, 1)
    rw [hj, ← aaE.Variation.Geometry.j1s _ hcd] at h
    exact h.trans (hc.equation t t.property x)
  have hb : Qw I (𝓡 n)
      (fun z : ℝ × aQq a b => c z.1 z.2) (x, t) :=
    ((G.charts.bT9.comp (G.yT2 c hc)).mdifferentiableAt (by simp))
  have h := mfderiv_comp_apply
    (I := I) (I' := (𝓡 n).prod 𝓘(ℝ, ℝ)) (I'' := 𝓡 (n + 1))
    (f := fun z : ℝ × aQq a b => ((c z.1 z.2, z.2) : a97 M a b))
    (g := (id : a97 M a b → G.charts.Point)) (x, t)
    (G.charts.bvg.mdifferentiableAt (by simp))
    (hb.prodMk mdifferentiableAt_snd) (0, 1)
  apply (G.charts.split (G.aSI c (x, t))).injective
  change G.charts.split (G.aSI c (x, t))
    (mfderiv I (𝓡 (n + 1)) (id ∘ fun z : ℝ × aQq a b =>
      ((c z.1 z.2, z.2) : a97 M a b)) (x, t) (0, 1)) = _
  rw [h]
  erw [G.charts.gLZ]
  erw [mfderiv_prodMk hb mdifferentiableAt_snd]
  change (mfderiv I (𝓡 n) (fun z : ℝ × aQq a b => c z.1 z.2)
      (x, t) (0, 1),
    mfderiv I 𝓘(ℝ, ℝ) (Prod.snd : ℝ × aQq a b → aQq a b)
      (x, t) (0, 1)) = _
  rw [ag1, mfderiv_snd]
  simp [fdz, aJa.horizontal, aJa.ajt]
  rfl
end PoincareMT.oY.aRX
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qe M]
  [Qi lQ M] [Qm (𝓡 3) ∞ M]
theorem u01 (g : RiemannianMetric 3 M)
    {F G : Jf abk (yW (M := M))}
    (hFG : F.Homotopic G) :
    esA g F = esA g G := by
  ext w
  constructor
  · rintro ⟨H, aag, hFH, oT⟩
    exact ⟨H, aag, hFG.symm.trans hFH, oT⟩
  · rintro ⟨H, aag, hGH, oT⟩
    exact ⟨H, aag, hFG.trans hGH, oT⟩
theorem u02 (g : RiemannianMetric 3 M)
    (P60 : g8o g)
    (F : Jf abk (yW (M := M)))
    (aag : a0w F) : icI g F := by
  have hnonempty : (esA g F).Nonempty :=
    ⟨bCs g F, F, aag, ContinuousMap.Homotopic.refl F, rfl⟩
  have hzero : ∀ w ∈ esA g F, 0 ≤ w := by
    rintro _ ⟨G, esC, _, rfl⟩
    exact (oMy g P60 G esC).nonnegative
  have hbounded : BddBelow (esA g F) := ⟨0, hzero⟩
  refine
    { nonempty := hnonempty
      bounded_below := hbounded
      nonnegative := le_csInf hnonempty hzero
      jzJ := ?_
      e9E := ?_
      oMz := ?_ }
  · intro G esC hFG
    exact csInf_le hbounded ⟨G, esC, hFG, rfl⟩
  · intro epsilon hepsilon
    obtain ⟨w, ⟨G, esC, hFG, rfl⟩, hw⟩ :=
      exists_lt_of_csInf_lt hnonempty (lt_add_of_pos_right
        (b04 g F) hepsilon)
    exact ⟨G, esC, hFG, hw⟩
  · intro G _ hFG
    exact congrArg sInf (u01 g hFG)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {M N : Type u}
  [Qe M] [Qi lQ M] [Qm (𝓡 3) ∞ M]
  [Qe N] [Qi lQ N] [Qm (𝓡 3) ∞ N]
noncomputable def jAj [T2Space M] [T2Space N]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (f : Jf M N) (hf : Qq (𝓡 3) (𝓡 3) ∞ f)
    (post : bto f)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ x y, h.edist (f x) (f y) ≤ ENNReal.ofReal L * g.edist x y)
    {gamma : yW (M := M)} (D : aok g gamma) :
    aok h (post.map gamma) := by
  have zO : ∀ x y : c7y,
      h.edist ((f ∘ D.map) x) ((f ∘ D.map) y) ≤
        ENNReal.ofReal (L * D.axD) *
          ENNReal.ofReal ‖(x : aW) - y‖ := by
    intro x y
    calc
      _ ≤ ENNReal.ofReal L * g.edist (D.map x) (D.map y) := hbound _ _
      _ ≤ ENNReal.ofReal L *
          (ENNReal.ofReal D.axD * ENNReal.ofReal ‖(x : aW) - y‖) :=
        mul_le_mul_right (D.bZR x y) _
      _ = _ := by rw [ENNReal.ofReal_mul hL, mul_assoc]
  exact {
    map := f ∘ D.map
    b4t := f.continuous.comp_continuousOn D.b4t
    beY := by
      filter_upwards [D.beY] with z hz
      intro hzd
      exact (hf.mdifferentiable (by simp) (D.map z)).comp z (hz hzd)
    reparameterization := D.reparameterization
    aBy := by
      intro z
      change f (D.map z) = (post.map gamma) (D.reparameterization.map z)
      rw [D.aBy, ← (post.map gamma).boundary, post.dQ0,
        gamma.boundary]
    axD := L * D.axD
    aLK := mul_nonneg hL D.aLK
    bZR := zO
    a2y := nRO h
      (mul_nonneg hL D.aLK) zO
    bKV := integral_nonneg (fun _ => Real.sqrt_nonneg _) }
theorem oM8 [T2Space M] [T2Space N]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (f : Jf M N) (hf : Qq (𝓡 3) (𝓡 3) ∞ f)
    (post : bto f)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ x y, h.edist (f x) (f y) ≤ ENNReal.ofReal L * g.edist x y)
    {gamma : yW (M := M)} (D : aok g gamma) :
    (jAj g h f hf post hL hbound D).area ≤ L ^ 2 * D.area := by
  change (∫ z in n7, bxx h (f ∘ D.map) z) ≤
    L ^ 2 * ∫ z in n7, bxx g D.map z
  rw [← integral_const_mul]
  apply integral_mono_ae (jAj g h f hf post hL hbound D).a2y
    (D.a2y.const_mul (L ^ 2))
  filter_upwards [ae_restrict_of_ae D.beY,
    ae_restrict_mem (show MeasurableSet n7 from Metric.isClosed_closedBall.measurableSet)] with z hz hzd
  exact u20 g h (hf.mdifferentiable (by simp)) hL hbound (hz hzd)
theorem u2u [T2Space M] [T2Space N]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (f : Jf M N) (hf : Qq (𝓡 3) (𝓡 3) ∞ f)
    (post : bto f)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ x y, h.edist (f x) (f y) ≤ ENNReal.ofReal L * g.edist x y)
    (gamma : yW (M := M)) (D : aok g gamma) :
    ∃ E : aok h (post.map gamma), E.area ≤ L ^ 2 * D.area :=
  ⟨jAj g h f hf post hL hbound D,
    oM8 g h f hf post hL hbound D⟩
theorem u21 [T2Space M] [T2Space N]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (f : Jf M N) (hf : Qq (𝓡 3) (𝓡 3) ∞ f)
    (post : bto f)
    {eta : ℝ} (jh : 0 < eta)
    (hbound : ∀ x y, h.edist (f x) (f y) ≤
      ENNReal.ofReal (1 + eta) * g.edist x y)
    (gamma : yW (M := M)) (D : aok g gamma) :
    ∃ E : aok h (post.map gamma), E.area ≤ (1 + eta) ^ 2 * D.area := by
  have hL : 0 ≤ 1 + eta := by linarith
  exact ⟨jAj g h f hf post hL hbound D,
    oM8 g h f hf post hL hbound D⟩
theorem oM2
    (f : Jf M N) (post : bto f)
    (gamma : yW (M := M)) (kN : a9Q gamma) :
    a9Q (post.map gamma) := by
  obtain ⟨d, hd, fq⟩ := kN
  refine ⟨f ∘ d, f.continuous.comp hd, ?_⟩
  intro z
  change f (d z) = (post.map gamma) z
  rw [fq, ← (post.map gamma).boundary, post.dQ0, gamma.boundary]
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Set Filter Bundle
universe u v w
namespace PoincareMT
theorem ayA.oNY
    {K : mO} (T : ayA K)
    {E : Type w} [Qo E] [Qt ℝ E]
    {f : T.Point → E} (t : T.Point)
    (hf : Qw (𝓡∂ 1) 𝓘(ℝ, E) f t) :
    Je (fun s => f (T.aD4 s))
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, E) f t (T.apD t)) K.domain t.val := by
  let : Qi (Ja 1) T.Point := T.chartedSpace
  let : Qm (𝓡∂ 1) ∞ T.Point := T.isManifold
  have hp := T.dBt.mdifferentiableOn (by simp) t.val t.property
  have hf' : Qw (𝓡∂ 1) 𝓘(ℝ, E) f (T.aD4 t.val) := by
    simpa only [T.eOO] using hf
  have hd := hf'.comp_mdifferentiableWithinAt t.val hp
  have hc := mfderiv_comp_mfderivWithin t.val hf' hp
    (gxf K t).uniqueMDiffWithinAt
  have hc1 := congrArg (fun L : ℝ →L[ℝ] E => L 1) hc
  change mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) (f ∘ T.aD4) K.domain t.val 1 =
    mfderiv (𝓡∂ 1) 𝓘(ℝ, E) f (T.aD4 t.val)
      (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) T.aD4 K.domain t.val 1) at hc1
  rw [T.oNZ,
    T.eOO, mfderivWithin_eq_fderivWithin] at hc1
  exact hd.differentiableWithinAt.hasFDerivWithinAt.hasDerivWithinAt.congr_deriv hc1
variable {n : ℕ} {X : Type u} [Qe X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {T : ayA K} {C : Type v} [Qe C]
  [Qi (Qa ℝ (Fin n)) C] [Qm (𝓡 n) ∞ C]
theorem lkE
    (e : aFv F T C) {f : F.Point → ℝ}
    (t : T.Point) (x : C)
    (hf : Qw (gI n) 𝓘(ℝ) f (e.tol9 (t, x))) :
    Je (fun s => f (e.tol9 (T.aD4 s, x)))
      (mvfderiv (gI n) f (e.tol9 (t, x))
        (clX e t x)) K.domain t.val := by
  let : Qi (Ja 1) T.Point := T.chartedSpace
  let : Qm (𝓡∂ 1) ∞ T.Point := T.isManifold
  let : Qi (ModelProd (Ja 1)
      (Qa ℝ (Fin n))) F.Point := F.chartedSpace
  let : Qm (gI n) ∞ F.Point := F.isManifold
  have hi : Qw (𝓡∂ 1) (gI n)
      (fun s : T.Point => (s, x)) t :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have he := e.smooth.mdifferentiableAt (x := (t, x)) (by simp)
  have hd := T.oNY t (hf.comp t (he.comp t hi))
  apply hd.congr_deriv
  rw [mfderiv_comp_apply t hf (he.comp t hi), mfderiv_comp_apply t he hi]
  change mvfderiv (gI n) f (e.tol9 (t, x))
      (mfderiv (gI n) (gI n) e.tol9 (t, x)
        (mfderiv (𝓡∂ 1) (gI n) (fun s : T.Point => (s, x)) t
          (T.apD t))) = _
  congr 2
  change mfderiv (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡 n))
    (fun s : T.Point => (id s, (fun _ : T.Point => x) s)) t
    (T.apD t) = (T.apD t, 0)
  rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const]
  rw [mfderiv_id, mfderiv_const]
  rfl
theorem oNU
    (e : aFv F T C) (G : aX3 e)
    (V : as6 F) (O : Set F.Point) (hO : IsOpen O)
    (hV : aBV F V O) (t : T.Point) (x : C)
    (hp : e.tol9 (t, x) ∈ O) :
    Je
      (fun s => (show EuclideanSpace ℝ (Fin n) from
        aQw G V (T.aD4 s) x))
      (show EuclideanSpace ℝ (Fin n) from eOM G V t x)
      K.domain t.val := by
  let : Qi (Ja 1) T.Point := T.chartedSpace
  let : Qm (𝓡∂ 1) ∞ T.Point := T.isManifold
  have hs := (gxl e G V O hO hV (t, x) hp).comp t
    (contMDiffAt_id.prodMk contMDiffAt_const)
  have hc := (Bundle.contMDiffAt_totalSpace.mp hs).2
  have z8 : Qx (𝓡∂ 1) (𝓡 n) ∞
      (fun s : T.Point => (show EuclideanSpace ℝ (Fin n) from
        aQw G V s x)) t := by
    change Qx (𝓡∂ 1) (𝓡 n) ∞
      (fun s => (trivializationAt (Qa ℝ (Fin n))
        (Qd (𝓡 n)) x ⟨x, aQw G V s x⟩).2) t at hc
    have heq (w : Qd (𝓡 n) x) :
        (trivializationAt (Qa ℝ (Fin n))
          (Qd (𝓡 n)) x ⟨x, w⟩).2 = w := by
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _
        (mem_baseSet_trivializationAt _ _ x) w]
      rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source _ x),
        mfderiv_extChartAt_self]
      rfl
    simpa only [heq] using hc
  rw [lkG e G V O hO hV t x hp]
  exact T.oNY t (z8.mdifferentiableAt (by simp))
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qe X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {S : ∀ s : ℝ, aFQ F s}
  {T : ayA K} {C : Type v} [Qe C]
  [Qi (Qa ℝ (Fin n)) C] [Qm (𝓡 n) ∞ C]
  {e : aFv F T C}
structure u4K
    (D : arj F S)
    (G : aX3 e)
    (c : a82 G.metric) : Prop where
  lky : Qq (gI n)
    ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
    (fun p : T.Point × C ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
      (E := (Qd (𝓡 n) : C → Type _)) p.2 (aRh G p.1 p.2))
  ic1 : ∀ (V : as6 F) (O : Set F.Point),
    IsOpen O → aBV F V O →
    ∀ (t : T.Point) (x : C), e.tol9 (t, x) ∈ O →
    ∀ u : Qd (𝓡 n) x,
      aUw D V (e.tol9 (t, x))
        (G.abS t x u) =
      G.abS t x
        ((c t.val).connection (aQw G V t) x u)
  fNm : ∀ (V : as6 F) (O : Set F.Point),
    IsOpen O → aBV F V O →
    ∀ (t : T.Point) (x : C), e.tol9 (t, x) ∈ O →
    ∀ (a : ℝ) (u : Qd (𝓡 n) x),
      aYW D V (e.tol9 (t, x))
        (mfderiv (gI n) (gI n) e.tol9 (t, x)
          (a • T.apD t, u)) =
      G.abS t x
        (a • eOM G V t x +
          (c t.val).connection (aQw G V t) x u -
          a • (c t.val).connection (aRh G t) x
            (aQw G V t x))
private theorem oNR
    (G : aX3 e) :
    Qq (gI n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : T.Point × C ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := (Qd (𝓡 n) : C → Type _)) p.2 (aRh G p.1 p.2)) := by
  let : Qi (Ja 1) T.Point := T.chartedSpace
  let : Qm (𝓡∂ 1) ∞ T.Point := T.isManifold
  have r8 := (contMDiff_equivTangentBundleProd
    (I := 𝓡∂ 1) (M := T.Point) (I' := 𝓡 n) (M' := C) (n := ∞)).snd
  exact r8.comp (oNS e G)
private theorem u4L
    (D : arj F S) (V : as6 F)
    (p : F.Point) {s : ℝ} (hs : F.rW p = s) (w : F.Horizontal p) :
    aUw D V p w =
      (S s).aoE ⟨p, hs⟩
        ((D.at1 s).connection (bqK S s V) ⟨p, hs⟩
          (((S s).aoE ⟨p, hs⟩).symm w)) := by
  subst s
  rfl
private theorem oNT
    (D : arj F S)
    (G : aX3 e)
    (c : a82 G.metric)
    (V : as6 F) (O : Set F.Point)
    (hO : IsOpen O) (hV : aBV F V O)
    (t : T.Point) (x : C) (hx : e.tol9 (t, x) ∈ O)
    (u : Qd (𝓡 n) x) :
    aUw D V (e.tol9 (t, x))
        (G.abS t x u) =
      G.abS t x
        ((c t.val).connection (aQw G V t) x u) := by
  let f := aFR e S t
  have hlocal := dnm e S G t
  have hinv (y : C) : (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible := by
    change (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) y).IsInvertible
    rw [← hlocal.mfderivToContinuousLinearEquiv_coe (by simp) y]
    exact ContinuousLinearMap.isInvertible_equiv
  have hpull : VectorField.mpullback (𝓡 n) (𝓡 n) f
      (bqK S t.val V) = aQw G V t := by
    funext y
    apply (G.abS t y).injective
    rw [← eOL e S G t y]
    change (S t.val).aoE (f y)
      (mfderiv (𝓡 n) (𝓡 n) f y
        ((mfderiv (𝓡 n) (𝓡 n) f y).inverse
          (bqK S t.val V (f y)))) = _
    rw [(hinv y).self_apply_inverse]
    simp only [bqK, aQw,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have d7 : ∀ᶠ y in 𝓝 x, ∀ a b : Qd (𝓡 n) y,
      (G.metric t.val).inner y a b =
        (S t.val).abN.inner (f y)
          (mfderiv (𝓡 n) (𝓡 n) f y a) (mfderiv (𝓡 n) (𝓡 n) f y b) := by
    exact Filter.Eventually.of_forall fun y a b =>
      ((lkx (S := S) e G).dnl t y a b).symm
  have hY := (S t.val).fNt V (f x)
    ((hV.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp))
  have hconn := (c t.val).bZP
    (D.at1 t.val) (hlocal.contMDiff x)
    (Filter.Eventually.of_forall hinv) d7 hY u
  change (c t.val).connection
      (VectorField.mpullback (𝓡 n) (𝓡 n) f (bqK S t.val V)) x u =
    (mfderiv (𝓡 n) (𝓡 n) f x).inverse
      ((D.at1 t.val).connection (bqK S t.val V) (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x u)) at hconn
  rw [hpull] at hconn
  rw [u4L D V _ (e.asE (t, x))]
  rw [hconn, ← eOL e S G t x]
  change (S t.val).aoE (f x)
      ((D.at1 t.val).connection (bqK S t.val V) (f x)
        (((S t.val).aoE (f x)).symm
          ((S t.val).aoE (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [← eOL e S G t x]
  exact congrArg ((S t.val).aoE (f x))
    ((hinv x).self_apply_inverse _).symm
private theorem u4M
    (e : aFv F T C) (t : T.Point) (x : C)
    (a : ℝ) (u : Qd (𝓡 n) x) :
    (mfderiv (gI n) 𝓘(ℝ) F.rW (e.tol9 (t, x)))
      (mfderiv (gI n) (gI n) e.tol9 (t, x)
        (a • T.apD t, u)) = a := by
  let : Qi (ModelProd (Ja 1)
      (Qa ℝ (Fin n))) F.Point := F.chartedSpace
  let : Qm (gI n) ∞ F.Point := F.isManifold
  let : Qi (Ja 1) T.Point := T.chartedSpace
  let : Qm (𝓡∂ 1) ∞ T.Point := T.isManifold
  change (mfderiv (gI n) 𝓘(ℝ) time (e.tol9 (t, x)))
    (mfderiv (gI n) (gI n) e.tol9 (t, x)
      (a • T.apD t, u)) = a
  have hcomp := mfderiv_comp_apply (x := (t, x))
    (F.bdJ.mdifferentiableAt (by simp))
    (e.smooth.mdifferentiableAt (by simp)) (a • T.apD t, u)
  have heq : time ∘ e.tol9 =
      (Subtype.val : T.Point → ℝ) ∘ Prod.fst := funext e.asE
  rw [heq] at hcomp
  rw [← hcomp, mfderiv_comp_apply (x := (t, x))
    (T.aBh.mdifferentiableAt (by simp))
    (mdifferentiableAt_fst (I := 𝓡∂ 1) (I' := 𝓡 n))]
  simp only [mfderiv_fst]
  change (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : T.Point → ℝ) t)
    (a • T.apD t) = a
  rw [map_smul]
  rw [← T.dQ3]
  change a • ((T.aWs t) ((T.aWs t).symm 1)) = a
  rw [ContinuousLinearEquiv.apply_symm_apply]
  simp
theorem jAx
    (D : arj F S)
    (e : aFv F T C)
    (G : aX3 e)
    (c : a82 G.metric) :
    u4K D G c := by
  refine ⟨oNR G,
    oNT D G c, ?_⟩
  intro V O hO hV t x hx a u
  have a3X := u4N e G c
    (oNR G) V O hO hV t x hx
  change aUw D V (e.tol9 (t, x))
      (F.aou (e.tol9 (t, x))
        (mfderiv (gI n) (gI n) e.tol9 (t, x)
          (a • T.apD t, u))) +
      (show ℝ from mfderiv (gI n) 𝓘(ℝ) F.rW
        (e.tol9 (t, x))
        (mfderiv (gI n) (gI n) e.tol9 (t, x)
          (a • T.apD t, u))) •
          bqL F V (e.tol9 (t, x)) = _
  rw [jAw e G, u4M e,
    oNT D G c V O hO hV t x hx, a3X]
  rw [← map_smul, ← map_add]
  apply (G.abS t x).congr_arg
  rw [map_sub, map_smul, smul_sub, smul_add]
  abel
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.Generalized.asS
theorem u6E
    {n : ℕ} {X : Type u} [Qe X]
    {time : X → ℝ} {I K : mO}
    (G : wN n X time I)
    (D : ayA K)
    {C : Type v} [Qe C]
    [Qi (Qa ℝ (Fin n)) C]
    [Qm (𝓡 n) ∞ C]
    (e : auf G.e9 D C)
    (g : aPa e) (q : D.Point × C) :
    ∃ O : Set G.Point, IsOpen O ∧ e.tol9 q ∈ O ∧
      ∃ k : G.Point → C,
        Qk (gI n) (𝓡 n) ∞ k O ∧
        ∀ q' : D.Point × C, e.tol9 q' ∈ O →
          k (e.tol9 q') = q'.2 := by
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
  let eT := aFR e.toaFv G.slices q.1
  let nT := dnm e.toaFv
    G.slices g.toaX3 q.1 q.2
  let psi := nT.localInverse
  let gT : G.jN.wA i → (G.slices q.1.val).Point :=
    fun c => ⟨e0.tol9 (z.1, c), (e0.asE _).trans lB⟩
  have hgT : Qq (𝓡 n) (𝓡 n) ∞ gT := by
    have h := (dnm e0.toaFv G.slices
      (G.jN.metric i).toaX3 z.1).contMDiff
    have aeF (s : ℝ) (hs : z.1.val = s) :
        Qq (𝓡 n) (𝓡 n) ∞
          (show G.jN.wA i → (G.slices s).Point from
            fun c => ⟨e0.tol9 (z.1, c), (e0.asE _).trans hs⟩) := by
      subst s
      exact h
    exact aeF q.1.val lB
  let j := fun p : G.Point => gT (phi p).2
  have hj : Qk (gI n) (𝓡 n) ∞ j phi.source :=
    (hgT.comp contMDiff_snd).comp_contMDiffOn phi.contMDiffOn_toFun
  have u6F : j (e.tol9 q) = eT q.2 := by
    dsimp only [j]
    rw [hbase]
    apply Subtype.ext
    exact hz
  let O1 := phi.source ∩ j ⁻¹' psi.source
  have hO1 : IsOpen O1 := hj.continuousOn.isOpen_inter_preimage
    phi.open_source psi.open_source
  have jAT : e.tol9 q ∈ O1 := by
    refine ⟨hp0, ?_⟩
    change j (e.tol9 q) ∈ psi.source
    rw [u6F]
    exact nT.localInverse_mem_source
  have hk : Qk (gI n) (𝓡 n) ∞ (psi ∘ j) O1 :=
    psi.contMDiffOn_toFun.comp (hj.mono inter_subset_left) (fun _ hp => hp.2)
  obtain ⟨U, V, hU, hqU, hV, hqV, hprod⟩ := mem_nhds_prod_iff'.mp
    (e.embedding.continuous.continuousAt (phi.open_source.mem_nhds hp0))
  obtain ⟨delta, hdelta, fNJ⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hqU)
  have bOP (t : D.Point) (ht : |t.val - q.1.val| < delta)
      (c : C) (hc : c ∈ V) : e.tol9 (t, c) ∈ phi.source := by
    apply hprod
    exact ⟨fNJ (by simpa only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht), hc⟩
  let N := Metric.ball q.1 delta ×ˢ (V ∩ psi.target)
  have hN : IsOpen N := Metric.isOpen_ball.prod (hV.inter psi.open_target)
  have hqN : q ∈ N :=
    ⟨Metric.mem_ball_self hdelta, hqV, nT.localInverse_mem_target⟩
  obtain ⟨H, hH, hHN⟩ := e.embedding.isInducing.isOpen_iff.mp hN
  let O := H ∩ O1
  have hpH : e.tol9 q ∈ H := by
    change q ∈ e.tol9 ⁻¹' H
    rw [hHN]
    exact hqN
  refine ⟨O, hH.inter hO1, ⟨hpH, jAT⟩, psi ∘ j,
    hk.mono inter_subset_right, ?_⟩
  intro q' hq'
  have llc : q' ∈ N := by
    rw [← hHN]
    exact hq'.1
  have csb : |q'.1.val - q.1.val| < delta := by
    simpa only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using llc.1
  have hc : q'.2 ∈ V := llc.2.1
  have hstart : e.tol9 (q.1, q'.2) ∈ phi.source :=
    bOP q.1 (by simpa only [sub_self, abs_zero] using hdelta) q'.2 hc
  have hconstant : (phi (e.tol9 (q.1, q'.2))).2 =
      (phi (e.tol9 q')).2 := by
    rcases le_total q.1.val q'.1.val with hle | hle
    · apply jAU e0 z hlocal
        e.toa7V q'.2 q.1 q'.1 hle
      intro s nW tW
      apply bOP s ?_ q'.2 hc
      rw [abs_of_nonneg (sub_nonneg.mpr nW)]
      exact (sub_le_sub_right tW q.1.val).trans_lt
        ((le_abs_self (q'.1.val - q.1.val)).trans_lt csb)
    · symm
      apply jAU e0 z hlocal
        e.toa7V q'.2 q'.1 q.1 hle
      intro s nW tW
      apply bOP s ?_ q'.2 hc
      rw [abs_of_nonpos (sub_nonpos.mpr tW)]
      have hbound := (neg_le_abs (q'.1.val - q.1.val)).trans_lt csb
      linarith
  have ht : (phi (e.tol9 (q.1, q'.2))).1 = z.1 := by
    apply Subtype.ext
    rw [← e0.asE (phi (e.tol9 (q.1, q'.2))),
      hlocal.localInverse_right_inv hstart, e.asE, lB]
  have u6G : j (e.tol9 q') = eT q'.2 := by
    apply Subtype.ext
    change e0.tol9 (z.1, (phi (e.tol9 q')).2) = e.tol9 (q.1, q'.2)
    rw [← hconstant, ← ht]
    exact hlocal.localInverse_right_inv hstart
  change psi (j (e.tol9 q')) = q'.2
  rw [u6G]
  exact nT.localInverse_left_inv llc.2.2
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qe X] {time : X → ℝ}
  {I : mO}
def u5c
    (G : wN n X time I)
    (p : G.Point) (r₀ κ : ℝ) : Prop :=
  ∀ (r : ℝ), 0 < r → r ≤ r₀ →
    ∀ (x : (G.slices (G.e9.rW p)).Point), x.val = p →
    ∀ (K : mO)
      (C : Type u) [Qe C]
      [Qi (Qa ℝ (Fin n)) C]
      [Qm (𝓡 n) ∞ C] [T2Space C] [SecondCountableTopology C]
      (_B : byh G (G.e9.rW p) x r K C),
      ENNReal.ofReal (κ * r ^ n) ≤
        m7
          (G.slices (G.e9.rW p)).abN
          ((G.slices (G.e9.rW p)).abN.ball x r)
structure u5d
    (G : wN n X time I)
    (Omega : Set G.Point)
    (auO l₀ V r₀ : ℝ) : Prop where
  provide : ∀ (p : G.Point), p ∈ Omega →
    ∀ (r : ℝ), 0 < r → r ≤ r₀ →
    ∀ (x : (G.slices (G.e9.rW p)).Point), x.val = p →
    ∀ (K : mO)
      (C : Type u) [Qe C]
      [Qi (Qa ℝ (Fin n)) C]
      [Qm (𝓡 n) ∞ C] [T2Space C] [SecondCountableTopology C]
      (B : byh G (G.e9.rW p) x r K C),
      ∃ E : acB G (G.e9.rW p) x.val,
        Nonempty (dBu G
          (G.e9.rW p) x E auO l₀ V r K C B)
def oN4
    (G : wN n X time I)
    (Omega : Set G.Point)
    (auO l₀ V r₀ κ : ℝ)
    (U : bvJ.{u} n auO l₀ V) : Prop :=
  u5d G Omega auO l₀ V r₀ →
    (κ = U.kappa ∧
      ∀ (p : G.Point) (_hp : p ∈ Omega),
        u5c G p r₀ κ)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qe X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point} {E : acB G T x}
  {H : alT G T τ x E}
private theorem vFH {p q : G.Point} (h : p = q)
    (A : G.Horizontal x →L[ℝ] G.Horizontal p) (v : G.Horizontal x) :
    ((h ▸ A : G.Horizontal x →L[ℝ] G.Horizontal q) v).val = (A v).val := by
  cases h
  rfl
private theorem lwv {p q : G.Point} (h : p = q)
    (v : Qd (gI n) p) :
    (show ahC n from
      (h ▸ v : Qd (gI n) q)) = v := by
  cases h
  rfl
theorem vFI
    (Z : G.Horizontal x) (hZ : Z ∈ H.carrier) :
    cIO G Z hZ =
      ltL G H.ahe Z := by
  ext v
  apply ((G.slices (T - τ)).aoE (H.ahe Z)).injective
  simp only [cIO, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [vFH]
  have hd := H.ltx Z hZ v
  have oq := congrArg
    (fun w : Qd (gI n) (H.av4 Z) =>
      (show ahC n from w)) hd
  have heq := oq.symm
  simp only [lwv] at heq
  exact heq
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qe X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ σ : ℝ} {x y : G.Point} {Z : G.Horizontal x}
def ijj (P : aIj G T τ x y Z)
    (hσ : 0 < σ) (hστ : σ ≤ τ) :
    aIj G T σ x (P.path.curve σ) Z := by
  let q : zH G T 0 σ x (P.path.curve σ) :=
    { iij P.path 0 σ le_rfl hσ hστ with
      a0H := P.path.a0H
      aTy := P.path.aTy }
  have hsub : nU 0 σ ⊆ nU 0 τ :=
    Icc_subset_Icc le_rfl (Real.sqrt_le_sqrt hστ)
  have hC : UniqueDiffOn ℝ (nU 0 σ) :=
    uniqueDiffOn_Icc (Real.sqrt_lt_sqrt (le_refl (0 : ℝ)) hσ)
  have hR := P.adZ.smooth.mono P.adZ.adn
  let R : agU G q := {
    curve := P.adZ.curve
    domain := P.adZ.domain
    adn := hsub.trans P.adZ.adn
    smooth := P.adZ.smooth
    agrees := fun s hs => P.adZ.agrees s (hsub hs)
    ay6 := fun s hs => P.adZ.ay6 s (hsub hs)
    zP := P.adZ.zP
    doh := fun s hs => P.adZ.doh s
      ⟨hs.1, hs.2.trans_le (Real.sqrt_le_sqrt hστ)⟩
    a5B := fun s hs => by
      rw [mfderivWithin_subset hsub (hC s hs).uniqueMDiffWithinAt
        ((hR s (hsub hs)).mdifferentiableWithinAt (by simp))]
      exact P.adZ.a5B s (hsub hs) }
  refine {
    path := q
    adZ := R
    extension := bXg P.extension hsub
    euler := ?_
    bSZ := P.bSZ }
  intro s hs W
  have hD := cRV P.extension hsub (hC s hs)
    ((hR s (hsub hs)).mdifferentiableWithinAt (by simp))
  unfold aCy cAy
  dsimp only [R]
  rw [← hD]
  exact P.euler s (hsub hs) W
theorem vGs
    (P : aIj G T τ x y Z) (hσ : 0 < σ) (hστ : σ ≤ τ) :
    ∃ z : G.Point, Nonempty (aIj G T σ x z Z) :=
  ⟨P.path.curve σ, ⟨ijj P hσ hστ⟩⟩
end PoincareMT.k6
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qe M]
  [Qi (Qa ℝ (Fin 3)) M]
  [Qm (𝓡 3) ∞ M] [Jb M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
structure jJH
    {S : akq 3 M}
    {G : apL S}
    (input : eR1 G) : Prop where
  certificate : ∃ c : gMV G,
    qhE input c
end PoincareMT
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (ljH)
end PoincareMT.M04
end
