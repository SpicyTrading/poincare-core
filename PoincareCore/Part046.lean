/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright 2026 The DifferentialGeometry contributors -/
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.ENNReal.Lemmas
import PoincareCore.Part041
import PoincareCore.Part043
import PoincareCore.Part042
local notation:max "Qa" => HasCompactSupport
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => ContDiff
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => Continuous
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => NormedAddCommGroup
local notation:max "Qi" => IsManifold
local notation:max "Qj" => MeasurableSet
local notation:max "Qk" => IsCompact
local notation:max "Ql" => ContinuousOn
local notation:max "Qm" => HasDerivAt
local notation:max "Qn" => ContMDiff
local notation:max "Qo" => ContinuousMultilinearMap
local notation:max "Qp" => NormedSpace
local notation:max "Qq" => AddCircle
local notation:max "Qr" => TendstoUniformlyOn
local notation:max "Qs" => ContractibleSpace
local notation:max "Qt" => IsLocalDiffeomorphOn
local notation:max "Qu" => HasFDerivAt
local notation:max "Qv" => Measurable
local notation:max "Qw" => MeasurableSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
namespace VanKampen
variable {X G : Type*} [Qd X] [Group G]
theorem rWf
    (U C : Set X) (hU : IsOpen U) (hC : IsOpen C)
    (abf : IsPathConnected C) (adq : IsSimplyConnected (U ∩ C))
    (k : G) (xg : ∀ b : U, ∃ f : FundamentalGroup U b →* G, k ∈ f.range)
    (b : (U ∪ C : Set X)) (hb : b.1 ∈ C) :
    ∃ f : FundamentalGroup (U ∪ C : Set X) b →* G, k ∈ f.range := by
  let W : Set X := U ∪ C
  let U' : Set W := Subtype.val ⁻¹' U
  let C' : Set W := Subtype.val ⁻¹' C
  have hU' : IsOpen U' := hU.preimage continuous_subtype_val
  have hC' : IsOpen C' := hC.preimage continuous_subtype_val
  have hcover : U' ∪ C' = univ := by
    ext x
    exact iff_true_intro x.property
  have hinter : IsSimplyConnected (U' ∩ C') := by
    have he : (Subtype.val : W → X) '' (U' ∩ C') = U ∩ C := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, Or.inl hx.1⟩, hx, rfl⟩
    exact (Topology.IsEmbedding.subtypeVal.isSimplyConnected_image).mp (he ▸ adq)
  obtain ⟨x, hxU, hxC⟩ := adq.nonempty
  let a : W := ⟨x, Or.inl hxU⟩
  let a' : U' := ⟨a, hxU⟩
  let e : U' ≃ₜ U := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (show U ⊆ range (Subtype.val : W → X) from fun y hy => ⟨⟨y, Or.inl hy⟩, rfl⟩)
  obtain ⟨f, z, hz⟩ := xg (e a')
  let E := e.bjn a'
  obtain ⟨r, hr⟩ := myo U' C' a' hU' hC' hcover hinter
  have fMJ : Joined a b :=
    ((abf.preimage_coe subset_union_right).joinedIn a hxC b hb).joined
  let B := FundamentalGroup.fundamentalGroupMulEquivOfPath fMJ.somePath
  refine ⟨(f.comp E.toMonoidHom).comp (r.comp B.symm.toMonoidHom),
    B (FundamentalGroup.map (inclusion U') a' (E.symm z)), ?_⟩
  change f (E (r (B.symm (B (FundamentalGroup.map (inclusion U') a' (E.symm z)))))) = k
  have hr' : r (FundamentalGroup.map (inclusion U') a' (E.symm z)) = E.symm z :=
    DFunLike.congr_fun hr (E.symm z)
  rw [B.symm_apply_apply, hr', E.apply_symm_apply]
  exact hz
end VanKampen
end
end
section
open CategoryTheory
universe u
namespace Poincare.Topology
noncomputable section
variable {X : Type u} [Qd X]
private theorem g5u (A : Set X) (i j : Nat) (c : (zY X).X i) :
    (ahz A).d i j ((agk A).f i c) =
      (agk A).f j ((zY X).d i j c) :=
  congrArg (fun f => f c) ((agk A).comm i j)
private theorem g5v (A : Set X) (i j : Nat)
    (phi : (azc A).X i) :
    (ao1 (agk A)).f j
      ((azc A).d i j phi) =
    (aWQ X).d i j
      ((ao1 (agk A)).f i phi) :=
  (congrArg (fun f => f phi) ((ao1 (agk A)).comm i j)).symm
theorem aeTs (A : Set X)
    (c : (ahz A).X 3) (phi : (azc A).X 0) :
    (zY X).d 3 2 (aDe A 3 0 c phi) =
      aDe A 2 0 ((ahz A).d 3 2 c) phi -
        aDe A 2 1 c ((azc A).d 0 1 phi) := by
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((agk A).f 3)).mp inferInstance c
  rw [g5u, cd2, cd2,
    cd2, g5v]
  exact aeTt b _
theorem kEX (A : Set X)
    (c : (ahz A).X 3) (phi : (azc A).X 1) :
    (zY X).d 2 1 (aDe A 2 1 c phi) =
      aDe A 1 2 c ((azc A).d 1 2 phi) -
        aDe A 1 1 ((ahz A).d 3 2 c) phi := by
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((agk A).f 3)).mp inferInstance c
  rw [g5u, cd2, cd2,
    cd2, g5v]
  exact sl5 b _
theorem kEY (A : Set X)
    (c : (ahz A).X 3) (phi : (azc A).X 2) :
    (zY X).d 1 0 (aDe A 1 2 c phi) =
      aDe A 0 2 ((ahz A).d 3 2 c) phi -
        aDe A 0 3 c ((azc A).d 2 3 phi) := by
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((agk A).f 3)).mp inferInstance c
  rw [g5u, cd2, cd2,
    cd2, g5v]
  exact nKh b _
theorem aeTu (A : Set X)
    (c : (ahz A).X 4) (phi : (azc A).X 1) :
    (zY X).d 3 2 (aDe A 3 1 c phi) =
      aDe A 2 2 c ((azc A).d 1 2 phi) -
        aDe A 2 1 ((ahz A).d 4 3 c) phi := by
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((agk A).f 4)).mp inferInstance c
  rw [g5u, cd2, cd2,
    cd2, g5v]
  exact aeTv b _
theorem aeTw (A : Set X)
    (c : (ahz A).X 4) (phi : (azc A).X 2) :
    (zY X).d 2 1 (aDe A 2 2 c phi) =
      aDe A 1 2 ((ahz A).d 4 3 c) phi -
        aDe A 1 3 c ((azc A).d 2 3 phi) := by
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((agk A).f 4)).mp inferInstance c
  rw [g5u, cd2, cd2,
    cd2, g5v]
  exact aeTx b _
theorem aeTy (A : Set X)
    (c : (ahz A).X 4) (phi : (azc A).X 3) :
    (zY X).d 1 0 (aDe A 1 3 c phi) =
      aDe A 0 4 c ((azc A).d 3 4 phi) -
        aDe A 0 3 ((ahz A).d 4 3 c) phi := by
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((agk A).f 4)).mp inferInstance c
  rw [g5u, cd2, cd2,
    cd2, g5v]
  exact aeTz b _
end
end Poincare.Topology
end
section
noncomputable section
open CategoryTheory Limits
universe u
namespace Poincare.Topology
variable {X : Type u} [Qd X]
theorem aeSW
    (A : Set X) [Qs A] (n : Nat) :
    Mono (HomologicalComplex.homologyMap (ahU A) n) := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic A
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q : TopCat.of X ⟶ TopCat.of A := TopCat.ofHom (ContinuousMap.const X a)
  let HT : TopCat.Homotopy (𝟙 (TopCat.of A)) (i ≫ q) := H
  have he := HT.congr_homologyMap_singularChainComplexFunctor akY n
  change HomologicalComplex.homologyMap (aju.map (𝟙 _)) n =
    HomologicalComplex.homologyMap (aju.map (i ≫ q)) n at he
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp] at he
  exact mono_of_mono_fac he.symm
theorem nmT
    (A : Set X) [Qs A] (n : Nat) :
    IsIso (a9o A (n + 1)) := by
  let S := bRw A
  have hA := cJA A (n + 1) (by omega)
  let : Mono (a9o A (n + 1)) :=
    (S.homology_exact₂ (n + 1)).mono_g (hA.eq_of_src _ _)
  let : Mono (HomologicalComplex.homologyMap (ahU A) n) :=
    aeSW A n
  have hδ : S.δ (n + 1) n rfl = 0 := by
    apply (cancel_mono (HomologicalComplex.homologyMap (ahU A) n)).mp
    exact (S.δ_comp (n + 1) n rfl).trans zero_comp.symm
  let : Epi (a9o A (n + 1)) :=
    (S.homology_exact₃ (n + 1) n rfl).epi_f hδ
  exact isIso_of_mono_of_epi _
def slN
    (A B : Set X) [Qs A] [Qs B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    ayQ X (n + 2) ≅
      ayQ ((Subtype.val : B → X) ⁻¹' A) (n + 1) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := aqg (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (a9o A (n + 2)) :=
    nmT A (n + 1)
  let : IsIso (HomologicalComplex.homologyMap e (n + 2)) :=
    eWw A B hA hB hcover (n + 2)
  exact asIso (a9o A (n + 2)) ≪≫
    (asIso (HomologicalComplex.homologyMap e (n + 2))).symm ≪≫
    (bRw AB).δIso (n + 2) (n + 1) rfl
      (cJA B (n + 2) (by omega))
      (cJA B (n + 1) (by omega))
def skF
    (A B : Set X) [Qs A] [Qs B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    ayQ X 1 ≅ kernel (HomologicalComplex.homologyMap
      (ahU ((Subtype.val : B → X) ⁻¹' A)) 0) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := aqg (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (a9o A 1) :=
    nmT A 0
  let : IsIso (HomologicalComplex.homologyMap e 1) :=
    eWw A B hA hB hcover 1
  let S := bRw AB
  let : Mono (S.δ 1 0 rfl) :=
    S.mono_δ 1 0 rfl (cJA B 1 (by omega))
  exact asIso (a9o A 1) ≪≫
    (asIso (HomologicalComplex.homologyMap e 1)).symm ≪≫
    (S.homology_exact₁ 1 0 rfl).fIsKernel.conePointUniqueUpToIso (limit.isLimit _)
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u
namespace Poincare.Topology
variable {X : Type u} [Qd X]
def cEg {A B : Set X} (h : A ⊆ B) :
    TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun a => ⟨a.val, h a.property⟩,
    continuous_subtype_val.subtype_mk _⟩
def aCF {A B : Set X} (h : A ⊆ B) :
    zY A ⟶ zY B :=
  aju.map (cEg h)
@[reassoc (attr := simp)]
theorem c6Q {A B : Set X} (h : A ⊆ B) :
    aCF h ≫ ahU B = ahU A := by
  rw [aCF, ahU, ← aju.map_comp]
  rfl
abbrev g4H {A B : Set X} (h : A ⊆ B) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (aCF h)
def g4I {A B : Set X} (h : A ⊆ B) :
    g4H h ⟶ ahz A :=
  cokernel.desc (aCF h)
    (ahU B ≫ agk A) (by
      rw [← Category.assoc, c6Q,
        cokernel.condition])
@[reassoc (attr := simp)]
theorem jcK {A B : Set X} (h : A ⊆ B) :
    cokernel.π (aCF h) ≫ g4I h =
      ahU B ≫ agk A :=
  cokernel.π_desc _ _ _
def aAK {A B : Set X} (h : A ⊆ B) :
    ahz A ⟶ ahz B :=
  aqg (ContinuousMap.id X) (show Set.MapsTo (ContinuousMap.id X) A B from
    fun ⦃x⦄ hx => by rw [ContinuousMap.id_apply]; exact h hx)
@[reassoc (attr := simp)]
theorem bnO {A B : Set X} (h : A ⊆ B) :
    agk A ≫ aAK h =
      agk B := by
  change agk A ≫
    aqg (ContinuousMap.id X) _ = agk B
  have hm := bjA (ContinuousMap.id X)
    (A := A) (B := B)
    (show Set.MapsTo (ContinuousMap.id X) A B from
      fun ⦃x⦄ hx => by rw [ContinuousMap.id_apply]; exact h hx)
  rw [hm]
  change aju.map (𝟙 (TopCat.of X)) ≫ agk B = _
  simp
def bbD (A B : Set X) :
    ahz ((Subtype.val : B → X) ⁻¹' A) ⟶
      ahz A :=
  aqg (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := (Subtype.val : B → X) ⁻¹' A) (B := A)
      (show Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
        ((Subtype.val : B → X) ⁻¹' A) A from fun ⦃x⦄ hx => by exact hx)
@[reassoc (attr := simp)]
theorem bRv (A B : Set X) :
    agk ((Subtype.val : B → X) ⁻¹' A) ≫
        bbD A B =
      ahU B ≫ agk A := by
  change agk ((Subtype.val : B → X) ⁻¹' A) ≫
    aqg (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) _ = _
  have hm := bjA
    (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := (Subtype.val : B → X) ⁻¹' A) (B := A)
    (show Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      ((Subtype.val : B → X) ⁻¹' A) A from fun ⦃x⦄ hx => by exact hx)
  rw [hm]
  rfl
abbrev cxO (A B : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (bbD A B)
abbrev c6R (A B : Set X) :
    ahz A ⟶ cxO A B :=
  cokernel.π (bbD A B)
def cdY (A B : Set X) :
    zY X ⟶ cxO A B :=
  agk A ≫ c6R A B
@[reassoc (attr := simp)]
theorem gjN (A B : Set X) :
    ahU A ≫ cdY A B = 0 := by
  simp [cdY, ← Category.assoc]
@[reassoc (attr := simp)]
theorem fBR (A B : Set X) :
    ahU B ≫ cdY A B = 0 := by
  rw [cdY, ← Category.assoc,
    ← bRv, Category.assoc,
    cokernel.condition, comp_zero]
theorem cdX {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    (f : C ⟶ D) (n : Nat) :
    Function.Surjective ((cokernel.π f).f n) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance
theorem cdW
    {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    (f : C ⟶ D) (n : Nat) (x : D.X n) :
    (cokernel.π f).f n x = 0 ↔ ∃ y, f.f n y = x := by
  have h := (ShortComplex.cokernelSequence_exact f).map
    (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) n)
  constructor
  · exact (ShortComplex.moduleCat_exact_iff _).mp h x
  · rintro ⟨y, rfl⟩
    exact congrArg (fun q => q.f n y) (cokernel.condition f)
theorem fBO (A B : Set X) (n : Nat) :
    Function.Injective ((bbD A B).f n) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨b, rfl⟩ := cdX
    (ahU ((Subtype.val : B → X) ⁻¹' A)) n x
  have hn := congrArg (fun f => f.f n b) (bRv A B)
  change (bbD A B).f n
      ((agk ((Subtype.val : B → X) ⁻¹' A)).f n b) =
    (agk A).f n ((ahU B).f n b) at hn
  rw [hn] at hx
  obtain ⟨a, ha⟩ := (cdW
    (ahU A) n _).mp hx
  have hb : (ahU B).f n b ∈
      LinearMap.range ((ahU A).f n).hom := ⟨a, ha⟩
  have hb' : b ∈ LinearMap.range
      ((ahU ((Subtype.val : B → X) ⁻¹' A)).f n).hom :=
    (slE A B n b).mp hb
  exact (cdW
    (ahU ((Subtype.val : B → X) ⁻¹' A)) n _).mpr hb'
instance gjM (A B : Set X) :
    Mono (bbD A B) :=
  HomologicalComplex.mono_of_mono_f _ (fun n =>
    (ModuleCat.mono_iff_injective _).mpr (fBO A B n))
theorem gjO (A B : Set X) (n : Nat)
    (x : (zY X).X n) :
    (cdY A B).f n x = 0 ↔
      ∃ a : (zY A).X n, ∃ b : (zY B).X n,
        x = (ahU A).f n a +
          (ahU B).f n b := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (cdW
      (bbD A B) n _).mp hx
    obtain ⟨b, rfl⟩ := cdX
      (ahU ((Subtype.val : B → X) ⁻¹' A)) n y
    have hn := congrArg (fun f => f.f n b) (bRv A B)
    change (bbD A B).f n
        ((agk ((Subtype.val : B → X) ⁻¹' A)).f n b) =
      (agk A).f n ((ahU B).f n b) at hn
    rw [hn] at hy
    have hz : (agk A).f n
        (x - (ahU B).f n b) = 0 := by
      rw [map_sub, hy]
      exact sub_self _
    obtain ⟨a, ha⟩ := (cdW
      (ahU A) n _).mp hz
    exact ⟨a, b, (sub_eq_iff_eq_add.mp ha.symm)⟩
  · rintro ⟨a, b, rfl⟩
    rw [map_add]
    have ha := congrArg (fun f => f.f n a)
      (gjN A B)
    have hb := congrArg (fun f => f.f n b)
      (fBR A B)
    exact (congrArg₂ (· + ·) ha hb).trans (zero_add 0)
def d2c (A B : Set X) :
    ahz B ⟶ cxO A B :=
  cokernel.desc (ahU B) (cdY A B)
    (fBR A B)
@[reassoc (attr := simp)]
theorem e74 (A B : Set X) :
    agk B ≫ d2c A B =
      cdY A B :=
  cokernel.π_desc _ _ _
def cjU (A B : Set X) :
    ahz (A ∩ B) ⟶
      ahz A ⊞ ahz B :=
  biprod.lift
    (aAK (Set.inter_subset_left : A ∩ B ⊆ A))
    (aAK (Set.inter_subset_right : A ∩ B ⊆ B))
def bZo (A B : Set X) :
    ahz A ⊞ ahz B ⟶
      cxO A B :=
  biprod.desc (c6R A B) (-d2c A B)
theorem g45 (A B : Set X) :
    cjU A B ≫ bZo A B = 0 := by
  rw [cjU, bZo, biprod.lift_desc,
    Preadditive.comp_neg, ← sub_eq_add_neg]
  apply sub_eq_zero.mpr
  apply (cancel_epi (agk (A ∩ B))).mp
  simp only [← Category.assoc, bnO,
    e74]
  rfl
def fBQ (A B : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.mk (cjU A B) (bZo A B)
    (g45 A B)
theorem e70 {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    {n : Nat} {x y : (C ⊞ D).X n}
    (h₁ : (biprod.fst : C ⊞ D ⟶ C).f n x =
      (biprod.fst : C ⊞ D ⟶ C).f n y)
    (h₂ : (biprod.snd : C ⊞ D ⟶ D).f n x =
      (biprod.snd : C ⊞ D ⟶ D).f n y) :
    x = y := by
  have ht (z : (C ⊞ D).X n) := congrArg (fun f => f z) (biprod_total_f C D n)
  exact (ht x).symm.trans ((congrArg₂ (· + ·)
    (congrArg ((biprod.inl : C ⟶ C ⊞ D).f n) h₁)
    (congrArg ((biprod.inr : D ⟶ C ⊞ D).f n) h₂)).trans (ht y))
theorem g4V (A B : Set X) (n : Nat)
    (y : (ahz A ⊞ ahz B).X n) :
    (bZo A B).f n y =
      (c6R A B).f n
        ((biprod.fst : ahz A ⊞ ahz B ⟶
          ahz A).f n y) -
      (d2c A B).f n
        ((biprod.snd : ahz A ⊞ ahz B ⟶
          ahz B).f n y) := by
  have h : bZo A B =
      biprod.fst ≫ c6R A B -
        biprod.snd ≫ d2c A B := by
    apply biprod.hom_ext' <;> simp [bZo, Preadditive.comp_sub]
  exact congrArg (fun f => f.f n y) h
theorem g44 (A B : Set X) (n : Nat) :
    Function.Injective ((cjU A B).f n) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨c, rfl⟩ := cdX
    (ahU (A ∩ B)) n x
  have hA : (agk A).f n c = 0 := by
    have h := congrArg (fun f => f.f n c)
      (show agk (A ∩ B) ≫ cjU A B ≫
        biprod.fst = agk A by
        rw [cjU, biprod.lift_fst,
          bnO])
    exact h.symm.trans ((congrArg
      ((biprod.fst : ahz A ⊞ ahz B ⟶
        ahz A).f n) hx).trans (map_zero _))
  have hB : (agk B).f n c = 0 := by
    have h := congrArg (fun f => f.f n c)
      (show agk (A ∩ B) ≫ cjU A B ≫
        biprod.snd = agk B by
        rw [cjU, biprod.lift_snd,
          bnO])
    exact h.symm.trans ((congrArg
      ((biprod.snd : ahz A ⊞ ahz B ⟶
        ahz B).f n) hx).trans (map_zero _))
  obtain ⟨a, ha⟩ := (cdW
    (ahU A) n _).mp hA
  obtain ⟨b, hb⟩ := (cdW
    (ahU B) n _).mp hB
  have hc : c ∈ LinearMap.range ((ahU A).f n).hom ⊓
      LinearMap.range ((ahU B).f n).hom :=
    ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rw [slF] at hc
  exact (cdW
    (ahU (A ∩ B)) n c).mpr hc
theorem g4R (A B : Set X) :
    (fBQ A B).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro y hy
    let y' : (ahz A ⊞ ahz B).X n := y
    obtain ⟨u, hu⟩ := cdX
      (ahU A) n
      ((biprod.fst : ahz A ⊞ ahz B ⟶
        ahz A).f n y')
    obtain ⟨v, hv⟩ := cdX
      (ahU B) n
      ((biprod.snd : ahz A ⊞ ahz B ⟶
        ahz B).f n y')
    have hdiff : (cdY A B).f n (u - v) = 0 := by
      change (bZo A B).f n y' = 0 at hy
      have bdo := g4V A B n y'
      rw [bdo, ← hu, ← hv] at hy
      have hA : (c6R A B).f n
          ((agk A).f n u) =
          (cdY A B).f n u := rfl
      have hB := congrArg (fun f => f.f n v)
        (e74 A B)
      change (d2c A B).f n
          ((agk B).f n v) =
        (cdY A B).f n v at hB
      rw [map_sub, ← hA, ← hB]
      exact hy
    obtain ⟨a, b, hab⟩ :=
      (gjO A B n (u - v)).mp hdiff
    let w := u - (ahU A).f n a
    have hw : w = v + (ahU B).f n b := by
      dsimp [w]
      rw [sub_eq_iff_eq_add.mp hab]
      abel
    refine ⟨(agk (A ∩ B)).f n w, ?_⟩
    apply e70
    · have h := congrArg (fun f => f.f n w)
        (show agk (A ∩ B) ≫ cjU A B ≫
          biprod.fst = agk A by
          rw [cjU, biprod.lift_fst,
            bnO])
      change (biprod.fst : ahz A ⊞ ahz B ⟶
        ahz A).f n
        ((cjU A B).f n
          ((agk (A ∩ B)).f n w)) = _
      refine h.trans ?_
      change (agk A).f n
        (u - (ahU A).f n a) = _
      rw [map_sub,
        (cdW (ahU A) n _).mpr ⟨a, rfl⟩,
        sub_zero, hu]
    · have h := congrArg (fun f => f.f n w)
        (show agk (A ∩ B) ≫ cjU A B ≫
          biprod.snd = agk B by
          rw [cjU, biprod.lift_snd,
            bnO])
      change (biprod.snd : ahz A ⊞ ahz B ⟶
        ahz B).f n
        ((cjU A B).f n
          ((agk (A ∩ B)).f n w)) = _
      refine h.trans ?_
      rw [hw, map_add,
        (cdW (ahU B) n _).mpr ⟨b, rfl⟩,
        add_zero, hv]
  · exact (ModuleCat.mono_iff_injective _).mpr
      (g44 A B n)
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    obtain ⟨a, rfl⟩ := cdX (bbD A B) n z
    refine ⟨(biprod.inl : ahz A ⟶ _).f n a, ?_⟩
    exact congrArg (fun f => f.f n a)
      (show biprod.inl ≫ bZo A B = c6R A B by
        simp [bZo])
def djj (A B : Set X) :
    cxO A B ⟶ ahz (A ∪ B) :=
  cokernel.desc (bbD A B)
    (aAK (Set.subset_union_left : A ⊆ A ∪ B)) (by
      apply (cancel_epi
        (agk ((Subtype.val : B → X) ⁻¹' A))).mp
      rw [← Category.assoc, bRv, Category.assoc,
        bnO,
        ← c6Q
          (Set.subset_union_right : B ⊆ A ∪ B), Category.assoc,
        cokernel.condition]
      simp
    )
@[reassoc (attr := simp)]
theorem gjP (A B : Set X) :
    c6R A B ≫ djj A B =
      aAK (Set.subset_union_left : A ⊆ A ∪ B) :=
  cokernel.π_desc _ _ _
end Poincare.Topology
end
end
section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
theorem snt
    {X Y : Type*} [Qh X] [Qp ℝ X]
    [FiniteDimensional ℝ X] [Qh Y] [Qp ℝ Y]
    [FiniteDimensional ℝ Y]
    {Ω : Set X} (hΩ : IsOpen Ω) {f : ℕ → X → Y} {F : X → Y}
    (hpoint : ∀ x ∈ Ω, Tendsto (fun k => f k x) atTop (𝓝 (F x)))
    (hsmooth : a2s Ω f)
    (hbound : ∀ K, Qk K → K ⊆ Ω →
      ∀ m : ℕ, ∃ B : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (f k) x‖ ≤ B)
    (m : ℕ) {K : Set X} (hK : Qk K) (hKΩ : K ⊆ Ω) :
    Qr (fun k => iteratedFDeriv ℝ m (f k))
      (iteratedFDeriv ℝ m F) atTop K := by
  let fs := fun k => UniformFun.ofFun (fun x : K => iteratedFDeriv ℝ m (f k) x)
  let Fs := UniformFun.ofFun (fun x : K => iteratedFDeriv ℝ m F x)
  have ht : Tendsto fs atTop (𝓝 Fs) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨σ, hσ, G, hG, nQ⟩ :=
      aeLq
        hΩ (fun k => f (ns k))
        (fun A hA hAΩ => hns.eventually (hsmooth A hA hAΩ))
        (fun A hA hAΩ l => by
          obtain ⟨B, hB⟩ := hbound A hA hAΩ l
          exact ⟨B, hns.eventually hB⟩)
    have heq : EqOn G F Ω := by
      intro x hx
      have hz := (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → X)).comp_tendstoUniformlyOn
          (nQ 0 {x} isCompact_singleton (singleton_subset_iff.mpr hx))
      have hp : Tendsto (fun k => f (ns (σ k)) x) atTop (𝓝 (G x)) := by
        simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
          hz.tendsto_at (mem_singleton x)
      exact tendsto_nhds_unique hp ((hpoint x hx).comp (hns.comp hσ.tendsto_atTop))
    have cZt : EqOn (iteratedFDeriv ℝ m G) (iteratedFDeriv ℝ m F) K := by
      intro x hx
      have iJ : G =ᶠ[𝓝 x] F :=
        Filter.eventuallyEq_of_mem (hΩ.mem_nhds (hKΩ hx)) (fun y hy => heq hy)
      exact (iJ.iteratedFDeriv ℝ m).self_of_nhds
    refine ⟨σ, UniformFun.tendsto_iff_tendstoUniformly.mpr ?_⟩
    exact tendstoUniformlyOn_iff_restrict.mp ((nQ m K hK hKΩ).congr_right cZt)
  exact tendstoUniformlyOn_iff_restrict.mpr (UniformFun.tendsto_iff_tendstoUniformly.mp ht)
end Poincare.Analysis.Calculus
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.dMN
open scoped ENNReal NNReal Convolution Pointwise BigOperators
namespace Poincare.Analysis.Sobolev
variable {d : ℕ} [NeZero d]
local notation "EuclN" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private lemma aeo1
    {v : EuclN → ℝ} (hv : Qc ℝ 1 v) (k : Fin d) {h : ℝ} (hh : h ≠ 0)
    {Ω' Ω'' : Set EuclN}
    (hΩ' : Qj Ω') (fA0 : Qj Ω'')
    (nEN : ∀ x ∈ Ω'', ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      x + (s * h) • EuclideanSpace.single k 1 ∈ Ω') :
    ∫⁻ x in Ω'',
      (‖oI k h v x‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure EuclN) ≤
    ∫⁻ y in Ω',
      (‖(fderiv ℝ v y) (EuclideanSpace.single k 1)‖ₑ : ℝ≥0∞) ^ 2
      ∂(volume : Measure EuclN) := by
  classical
  set e : EuclN := EuclideanSpace.single k (1 : ℝ) with he
  have giu : Qe (fun y : EuclN => fderiv ℝ v y) :=
    hv.continuous_fderiv one_ne_zero
  have kCR : Qe (fun y : EuclN => (fderiv ℝ v y) e) :=
    giu.clm_apply continuous_const
  set FF : EuclN → ℝ≥0∞ := fun y =>
    (‖(fderiv ℝ v y) e‖ₑ : ℝ≥0∞) ^ 2 with sdZ
  have aeo2 : Qv FF := by
    rw [sdZ]
    exact kCR.measurable.enorm.pow_const 2
  have sd0 : Qv (Ω'.indicator FF) :=
    aeo2.indicator hΩ'
  have aeo3 : ∀ x ∈ Ω'',
      (‖oI k h v x‖ₑ : ℝ≥0∞) ^ 2 ≤
        ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          Ω'.indicator FF (x + (s * h) • e) := by
    intro x hx
    have hreal :
        (oI k h v x) ^ 2 ≤
          ∫ s in Set.Ioc (0 : ℝ) 1,
            ((fderiv ℝ v (x + (s * h) • e)) e) ^ 2 :=
      aeo4 (d := d) hv k hh x
    have jaA :
        (‖oI k h v x‖ₑ : ℝ≥0∞) ^ 2 =
          ENNReal.ofReal ((oI k h v x) ^ 2) := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
        sq_abs]
    have aeo5 : Qe (fun s : ℝ => x + (s * h) • e) :=
      continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const)
    have aeo6 :
        Integrable (fun s : ℝ =>
          ((fderiv ℝ v (x + (s * h) • e)) e) ^ 2)
          ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
      have aeo7 : Qe (fun s : ℝ =>
          ((fderiv ℝ v (x + (s * h) • e)) e) ^ 2) :=
        ((kCR.comp aeo5)).pow 2
      exact aeo7.integrableOn_Ioc (a := 0) (b := 1)
    have aeo8 :
        ENNReal.ofReal (∫ s in Set.Ioc (0 : ℝ) 1,
          ((fderiv ℝ v (x + (s * h) • e)) e) ^ 2) =
        ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          (‖((fderiv ℝ v (x + (s * h) • e)) e)‖ₑ : ℝ≥0∞) ^ 2 := by
      rw [ofReal_integral_eq_lintegral_ofReal aeo6
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards with s
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
        sq_abs]
    have i93 :
        ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          (‖((fderiv ℝ v (x + (s * h) • e)) e)‖ₑ : ℝ≥0∞) ^ 2 =
        ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          Ω'.indicator FF (x + (s * h) • e) := by
      refine lintegral_congr_ae ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
      refine Filter.Eventually.of_forall ?_
      intro s hs
      have hin : x + (s * h) • e ∈ Ω' := nEN x hx s hs
      simp only [Set.indicator_of_mem hin, sdZ]
    calc (‖oI k h v x‖ₑ : ℝ≥0∞) ^ 2
        = ENNReal.ofReal ((oI k h v x) ^ 2) := jaA
      _ ≤ ENNReal.ofReal (∫ s in Set.Ioc (0 : ℝ) 1,
            ((fderiv ℝ v (x + (s * h) • e)) e) ^ 2) :=
            ENNReal.ofReal_le_ofReal hreal
      _ = ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            (‖((fderiv ℝ v (x + (s * h) • e)) e)‖ₑ : ℝ≥0∞) ^ 2 :=
            aeo8
      _ = ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            Ω'.indicator FF (x + (s * h) • e) := i93
  have bpN :
      ∫⁻ x in Ω'', (‖oI k h v x‖ₑ : ℝ≥0∞) ^ 2
        ∂(volume : Measure EuclN) ≤
        ∫⁻ x in Ω'',
          (∫⁻ s in Set.Ioc (0 : ℝ) 1,
            Ω'.indicator FF (x + (s * h) • e))
          ∂(volume : Measure EuclN) := by
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff' fA0]
    refine Filter.Eventually.of_forall ?_
    intro x hx
    exact aeo3 x hx
  have bVs :
      ∫⁻ x in Ω'',
          (∫⁻ s in Set.Ioc (0 : ℝ) 1,
            Ω'.indicator FF (x + (s * h) • e))
          ∂(volume : Measure EuclN) ≤
        ∫⁻ x : EuclN,
          (∫⁻ s in Set.Ioc (0 : ℝ) 1,
            Ω'.indicator FF (x + (s * h) • e))
          ∂(volume : Measure EuclN) :=
    lintegral_mono' Measure.restrict_le_self (le_refl _)
  have aeo9 : Qv (fun p : EuclN × ℝ =>
      Ω'.indicator FF (p.1 + (p.2 * h) • e)) := by
    have hpt : Qv (fun p : EuclN × ℝ => p.1 + (p.2 * h) • e) := by
      have h1 : Qv (fun p : EuclN × ℝ => p.1) := measurable_fst
      have h2 : Qv (fun p : EuclN × ℝ => p.2) := measurable_snd
      have h3 : Qv (fun p : EuclN × ℝ => p.2 * h) :=
        h2.mul measurable_const
      have h4 : Qv (fun p : EuclN × ℝ => (p.2 * h) • e) :=
        h3.smul measurable_const
      exact h1.add h4
    exact sd0.comp hpt
  have e7t :
      ∫⁻ x : EuclN,
          (∫⁻ s in Set.Ioc (0 : ℝ) 1,
            Ω'.indicator FF (x + (s * h) • e))
          ∂(volume : Measure EuclN) =
        ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          (∫⁻ x : EuclN, Ω'.indicator FF (x + (s * h) • e)
            ∂(volume : Measure EuclN)) := by
    change ∫⁻ x : EuclN,
          (∫⁻ s in Set.Ioc (0 : ℝ) 1,
            (Function.uncurry (fun (x : EuclN) (s : ℝ) =>
              Ω'.indicator FF (x + (s * h) • e))) (x, s)) =
          ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            (∫⁻ x : EuclN,
              (Function.uncurry (fun (x : EuclN) (s : ℝ) =>
                Ω'.indicator FF (x + (s * h) • e))) (x, s))
    exact lintegral_lintegral_swap aeo9.aemeasurable
  have h_trans : ∀ s : ℝ,
      ∫⁻ x : EuclN, Ω'.indicator FF (x + (s * h) • e)
          ∂(volume : Measure EuclN) =
        ∫⁻ y : EuclN, Ω'.indicator FF y ∂(volume : Measure EuclN) := by
    intro s
    have hMP : MeasurePreserving (fun x : EuclN => x + (s * h) • e)
        (volume : Measure EuclN) (volume : Measure EuclN) :=
      measurePreserving_add_right (volume : Measure EuclN) _
    exact hMP.lintegral_comp sd0
  have aepa : (fun s : ℝ =>
        ∫⁻ x : EuclN, Ω'.indicator FF (x + (s * h) • e)
          ∂(volume : Measure EuclN)) =
      fun _ : ℝ => ∫⁻ y : EuclN, Ω'.indicator FF y
        ∂(volume : Measure EuclN) := by
    funext s; exact h_trans s
  have aepb :
      ((volume : Measure ℝ)) (Set.Ioc (0 : ℝ) 1) = 1 := by
    simp [Real.volume_Ioc]
  have aepc :
      ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          ∫⁻ x : EuclN, Ω'.indicator FF (x + (s * h) • e)
            ∂(volume : Measure EuclN) =
        ∫⁻ y : EuclN, Ω'.indicator FF y ∂(volume : Measure EuclN) := by
    rw [aepa, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ]
    simp [aepb]
  have aepd :
      ∫⁻ y : EuclN, Ω'.indicator FF y ∂(volume : Measure EuclN) =
        ∫⁻ y in Ω', FF y ∂(volume : Measure EuclN) := by
    rw [lintegral_indicator hΩ']
  calc ∫⁻ x in Ω'', (‖oI k h v x‖ₑ : ℝ≥0∞) ^ 2
          ∂(volume : Measure EuclN)
      ≤ ∫⁻ x in Ω'',
            (∫⁻ s in Set.Ioc (0 : ℝ) 1,
              Ω'.indicator FF (x + (s * h) • e))
            ∂(volume : Measure EuclN) := bpN
    _ ≤ ∫⁻ x : EuclN,
            (∫⁻ s in Set.Ioc (0 : ℝ) 1,
              Ω'.indicator FF (x + (s * h) • e))
            ∂(volume : Measure EuclN) := bVs
    _ = ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            ∫⁻ x : EuclN, Ω'.indicator FF (x + (s * h) • e)
              ∂(volume : Measure EuclN) := e7t
    _ = ∫⁻ y : EuclN, Ω'.indicator FF y
            ∂(volume : Measure EuclN) := aepc
    _ = ∫⁻ y in Ω', FF y ∂(volume : Measure EuclN) := aepd
omit [NeZero d] in
private lemma aepe
    {K : Set EuclN} (hK_meas : Qj K)
    {f : EuclN → ℝ} {C : ℝ} (hf : ∀ x ∈ K, ‖f x‖ ≤ C) :
    eLpNorm f 2 ((volume : Measure EuclN).restrict K) ≤
      ((volume : Measure EuclN) K) ^ (1 / 2 : ℝ) * ENNReal.ofReal C := by
  classical
  have hae : ∀ᵐ x ∂((volume : Measure EuclN).restrict K), ‖f x‖ ≤ C := by
    rw [ae_restrict_iff' hK_meas]
    exact Filter.Eventually.of_forall fun x hx => hf x hx
  have h_bound : eLpNorm f 2 ((volume : Measure EuclN).restrict K) ≤
      (((volume : Measure EuclN).restrict K) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
        ENNReal.ofReal C :=
    eLpNorm_le_of_ae_bound (μ := (volume : Measure EuclN).restrict K) (p := 2) hae
  have aepf : ((volume : Measure EuclN).restrict K) Set.univ =
      (volume : Measure EuclN) K := by
    rw [Measure.restrict_apply MeasurableSet.univ]
    simp
  rw [aepf] at h_bound
  have cFF : ((2 : ℝ≥0∞).toReal)⁻¹ = (1/2 : ℝ) := by
    have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by
      show ENNReal.toReal 2 = 2; rfl
    rw [h2]; norm_num
  rw [cFF] at h_bound
  exact h_bound
omit [NeZero d] in
private lemma aepg
    {ι : Type*} {l : Filter ι}
    {K : Set EuclN} (hK_meas : Qj K)
    (nEO : (volume : Measure EuclN) K < ∞)
    {jbm : ι → EuclN → ℝ} {f : EuclN → ℝ}
    (nEP : Qr jbm f l K) :
    Tendsto (fun i => eLpNorm (fun x => jbm i x - f x) 2
      ((volume : Measure EuclN).restrict K)) l (𝓝 0) := by
  classical
  have aeph : (volume : Measure EuclN) K ≠ ∞ := nEO.ne
  have aepi : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ x ∈ K, dist (f x) (jbm i x) < ε :=
    Metric.tendstoUniformlyOn_iff.mp nEP
  have aepj : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ x ∈ K, ‖jbm i x - f x‖ ≤ ε := by
    intro ε hε
    have := aepi ε hε
    filter_upwards [this] with i hi
    intro x hx
    have h := hi x hx
    rw [dist_comm, Real.dist_eq] at h
    rw [Real.norm_eq_abs]
    exact h.le
  set V : ℝ≥0∞ := ((volume : Measure EuclN) K) ^ (1/2 : ℝ) with nBT
  have aepk : V < ∞ := by
    rw [nBT]
    refine ENNReal.rpow_lt_top_of_nonneg ?_ aeph
    norm_num
  have sd1 : V ≠ ∞ := aepk.ne
  have aepl : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, eLpNorm (fun x => jbm i x - f x) 2
        ((volume : Measure EuclN).restrict K) ≤ V * ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [aepj ε hε] with i hi
    exact aepe hK_meas hi
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ_pos
  by_cases hδ_top : δ = ∞
  · refine Filter.Eventually.of_forall fun i => ?_
    rw [hδ_top]; exact le_top
  have sd2 : δ.toReal > 0 := ENNReal.toReal_pos hδ_pos.ne' hδ_top
  have aepm : ∃ ε₀ : ℝ, 0 < ε₀ ∧ V * ENNReal.ofReal ε₀ ≤ δ := by
    by_cases hV_zero : V = 0
    · refine ⟨1, by norm_num, ?_⟩
      rw [hV_zero]; simp
    · have afH4 : 0 < V := pos_iff_ne_zero.mpr hV_zero
      have aepn : 0 < V.toReal := ENNReal.toReal_pos hV_zero sd1
      set ε₀ : ℝ := δ.toReal / (V.toReal + 1) with sd3
      have nEQ : 0 < ε₀ := by
        rw [sd3]; apply div_pos sd2; linarith
      refine ⟨ε₀, nEQ, ?_⟩
      have aepo : V = ENNReal.ofReal V.toReal := (ENNReal.ofReal_toReal sd1).symm
      rw [aepo, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      rw [show δ = ENNReal.ofReal δ.toReal from (ENNReal.ofReal_toReal hδ_top).symm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sd3, mul_div_assoc']
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < V.toReal + 1)]
      nlinarith [aepn.le, sd2.le]
  rcases aepm with ⟨ε₀, nEQ, aepp⟩
  filter_upwards [aepl ε₀ nEQ] with i hi
  exact hi.trans aepp
omit [NeZero d] in
private lemma aepq
    {ι : Type*} {l : Filter ι}
    {εFn : ι → ℝ} (hε_pos : ∀ i, 0 < εFn i) (dwr : Tendsto εFn l (𝓝 0))
    {φ : EuclN → ℝ} (hφ_cont : Qe φ) (kCS : UniformContinuous φ)
    {K : Set EuclN} :
    Qr (fun i => aI1 (d := d) (hε_pos i) φ) φ l K := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro α hα
  rw [Metric.uniformContinuous_iff] at kCS
  have aepr : 0 < α / 2 := by linarith
  obtain ⟨δ, hδ_pos, aeps⟩ := kCS (α / 2) aepr
  have aept : ∀ᶠ i in l, εFn i < δ := by
    rw [Metric.tendsto_nhds] at dwr
    have := dwr δ hδ_pos
    filter_upwards [this] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos i)] at hi
    exact hi
  filter_upwards [aept] with i aepu
  intro x _
  have h_bound :
      dist
        ((((bxz (d := d) (hε_pos i)).normed (volume : Measure EuclN)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure EuclN)] φ : EuclN → ℝ) x))
        (φ x) ≤ α / 2 := by
    refine ContDiffBump.dist_normed_convolution_le hφ_cont.aestronglyMeasurable
      (fun y hy => ?_)
    have h_mem : y ∈ Metric.ball x (εFn i) := hy
    have aepv : dist y x < εFn i := h_mem
    have aepw : dist y x < δ := lt_trans aepv aepu
    exact (aeps aepw).le
  have h_eq :
      ((bxz (d := d) (hε_pos i)).normed (volume : Measure EuclN)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure EuclN)] φ : EuclN → ℝ) x =
        aI1 (d := d) (hε_pos i) φ x := rfl
  rw [h_eq] at h_bound
  have aepx : α / 2 < α := by linarith
  rw [dist_comm]
  exact lt_of_le_of_lt h_bound aepx
omit [NeZero d] in
private lemma aepy
    {ι : Type*} {l : Filter ι}
    {εFn : ι → ℝ} (hε_pos : ∀ i, 0 < εFn i) (dwr : Tendsto εFn l (𝓝 0))
    {K : Set EuclN} (hK_compact : Qk K)
    {φ : EuclN → ℝ} (hφ_cont : Qe φ)
    (nER : Qa φ) :
    Tendsto (fun i => eLpNorm
      (fun x => aI1 (d := d) (hε_pos i) φ x - φ x) 2
      ((volume : Measure EuclN).restrict K)) l (𝓝 0) := by
  classical
  have hK_meas : Qj K := hK_compact.isClosed.measurableSet
  have nEO : (volume : Measure EuclN) K < ∞ :=
    hK_compact.measure_lt_top
  have kCS : UniformContinuous φ := by
    refine hφ_cont.uniformContinuous_of_tendsto_cocompact (x := 0) ?_
    rw [tendsto_def]
    intro s hs
    rcases _root_.mem_nhds_iff.mp hs with ⟨t, hts, ht_open, aepz⟩
    refine mem_cocompact.mpr ⟨tsupport φ, nER, ?_⟩
    intro x hx
    have aepA : x ∉ tsupport φ := hx
    have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport aepA
    rw [Set.mem_preimage, hφx]
    exact hts aepz
  have nEP : Qr
      (fun i => aI1 (d := d) (hε_pos i) φ) φ l K :=
    aepq hε_pos dwr
      hφ_cont kCS
  exact aepg hK_meas nEO nEP
omit [NeZero d] in
private lemma sd4
    {ε : ℝ} (hε : 0 < ε) {f g : EuclN → ℝ}
    (g3V : LocallyIntegrable f (volume : Measure EuclN))
    (di7 : LocallyIntegrable g (volume : Measure EuclN)) :
    aI1 (d := d) hε f - aI1 (d := d) hε g =
      aI1 (d := d) hε (f - g) := by
  funext x
  rw [Pi.sub_apply, kCE hε f x, kCE hε g x,
    kCE hε (f - g) x]
  have c6D : Qa (azq (d := d) hε) :=
    bOg hε
  have hψ_cont : Qe (azq (d := d) hε) :=
    eIj hε
  have aepB : Integrable (fun t : EuclN =>
    azq (d := d) hε t * f (x - t)) (volume : Measure EuclN) := by
    have nES : ConvolutionExistsAt (azq (d := d) hε) f x
        (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure EuclN) :=
      c6D.convolutionExists_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) hψ_cont g3V x
    refine nES.integrable.congr ?_
    filter_upwards with t
    simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have aepC : Integrable (fun t : EuclN =>
    azq (d := d) hε t * g (x - t)) (volume : Measure EuclN) := by
    have nES : ConvolutionExistsAt (azq (d := d) hε) g x
        (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure EuclN) :=
      c6D.convolutionExists_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) hψ_cont di7 x
    refine nES.integrable.congr ?_
    filter_upwards with t
    simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub aepB aepC]
  refine integral_congr_ae ?_
  filter_upwards with t
  simp [Pi.sub_apply]
  ring
omit [NeZero d] in
private lemma aepD
    {ι : Type*} {l : Filter ι}
    {εFn : ι → ℝ} (hε_pos : ∀ i, 0 < εFn i) (dwr : Tendsto εFn l (𝓝 0))
    {K : Set EuclN} (hK_compact : Qk K)
    {g : EuclN → ℝ} (hg : MemLp g 2 (volume : Measure EuclN)) :
    Tendsto (fun i => eLpNorm
      (fun x => aI1 (d := d) (hε_pos i) g x - g x) 2
      ((volume : Measure EuclN).restrict K)) l (𝓝 0) := by
  classical
  have hK_meas : Qj K := hK_compact.isClosed.measurableSet
  have di7 : LocallyIntegrable g (volume : Measure EuclN) :=
    hg.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ_pos
  by_cases hδ_top : δ = ∞
  · refine Filter.Eventually.of_forall fun i => ?_
    rw [hδ_top]; exact le_top
  set δ3 : ℝ≥0∞ := δ / 3 with nET
  have sd5 : 0 < δ3 := by
    rw [nET]; exact ENNReal.div_pos hδ_pos.ne' (by norm_num)
  have afH5 : δ3 ≠ ∞ := by
    rw [nET]
    exact ENNReal.div_ne_top hδ_top (by norm_num)
  obtain ⟨φ, nER, h_approx, hφ_cont, elR⟩ :=
    hg.exists_hasCompactSupport_eLpNorm_sub_le (p := 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) sd5.ne'
  set gd : EuclN → ℝ := fun x => g x - φ x with nEU
  have sd6 : MemLp gd 2 (volume : Measure EuclN) := hg.sub elR
  have aepE : LocallyIntegrable gd (volume : Measure EuclN) :=
    sd6.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have nEV : LocallyIntegrable φ (volume : Measure EuclN) :=
    elR.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have sd7 : eLpNorm gd 2 (volume : Measure EuclN) ≤ δ3 := by
    rw [nEU]
    have h_eq : (fun x => g x - φ x) = g - φ := by funext x; rfl
    rw [h_eq]
    exact h_approx
  have sd8 : Tendsto (fun i => eLpNorm
      (fun x => aI1 (d := d) (hε_pos i) φ x - φ x) 2
      ((volume : Measure EuclN).restrict K)) l (𝓝 0) :=
    aepy
      hε_pos dwr hK_compact hφ_cont nER
  rw [ENNReal.tendsto_nhds_zero] at sd8
  filter_upwards [sd8 δ3 sd5] with i aepF
  have afH6 : Qe (aI1 (d := d) (hε_pos i) g) :=
    kCO (hε_pos i) di7
  have aepG : Qe (aI1 (d := d) (hε_pos i) φ) :=
    kCO (hε_pos i) nEV
  have aepH : Qe (aI1 (d := d) (hε_pos i) gd) :=
    kCO (hε_pos i) aepE
  set f1 : EuclN → ℝ := aI1 (d := d) (hε_pos i) gd with aepI
  set f2 : EuclN → ℝ := fun x => aI1 (d := d) (hε_pos i) φ x - φ x with afH7
  set f3 : EuclN → ℝ := fun x => φ x - g x with aepJ
  have sd9 : AEStronglyMeasurable f1
      ((volume : Measure EuclN).restrict K) :=
    aepH.aestronglyMeasurable.restrict
  have seb : AEStronglyMeasurable f2
      ((volume : Measure EuclN).restrict K) :=
    (aepG.sub hφ_cont).aestronglyMeasurable.restrict
  have aepK : AEStronglyMeasurable f3
      ((volume : Measure EuclN).restrict K) := by
    refine (elR.sub hg).aestronglyMeasurable.restrict
  have h_decomp : (fun x => aI1 (d := d) (hε_pos i) g x - g x) =
      f1 + f2 + f3 := by
    funext x
    change aI1 (d := d) (hε_pos i) g x - g x =
      aI1 (d := d) (hε_pos i) gd x +
      (aI1 (d := d) (hε_pos i) φ x - φ x) + (φ x - g x)
    have h_lin : aI1 (d := d) (hε_pos i) gd =
        aI1 (d := d) (hε_pos i) g - aI1 (d := d) (hε_pos i) φ := by
      rw [nEU]
      have cXI : (fun y => g y - φ y) = g - φ := by funext y; rfl
      rw [cXI]
      have := sd4 (hε_pos i) di7 nEV
      have kCP : (g - φ) = (fun y => g y - φ y) := by funext y; rfl
      rw [show g - φ = (fun y => g y - φ y) from rfl]
      symm
      have := sd4 (hε_pos i) di7 nEV
      have aepL : (fun y => g y - φ y) = g - φ := by funext y; rfl
      rw [aepL]
      exact this
    rw [h_lin, Pi.sub_apply]
    ring
  rw [h_decomp]
  have dLk : eLpNorm (f1 + f2 + f3) 2 ((volume : Measure EuclN).restrict K) ≤
      eLpNorm f1 2 ((volume : Measure EuclN).restrict K) +
      eLpNorm f2 2 ((volume : Measure EuclN).restrict K) +
      eLpNorm f3 2 ((volume : Measure EuclN).restrict K) := by
    have bpN : eLpNorm (f1 + f2 + f3) 2
        ((volume : Measure EuclN).restrict K) ≤
        eLpNorm (f1 + f2) 2 ((volume : Measure EuclN).restrict K) +
        eLpNorm f3 2 ((volume : Measure EuclN).restrict K) := by
      exact eLpNorm_add_le (sd9.add seb) aepK
        (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have bVs : eLpNorm (f1 + f2) 2
        ((volume : Measure EuclN).restrict K) ≤
        eLpNorm f1 2 ((volume : Measure EuclN).restrict K) +
        eLpNorm f2 2 ((volume : Measure EuclN).restrict K) :=
      eLpNorm_add_le sd9 seb (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    refine bpN.trans ?_
    exact add_le_add bVs le_rfl
  refine dLk.trans ?_
  have aepM : eLpNorm f1 2 ((volume : Measure EuclN).restrict K) ≤ δ3 := by
    rw [aepI]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    exact (nEW (hε_pos i) sd6).trans sd7
  have aepN : eLpNorm f2 2 ((volume : Measure EuclN).restrict K) ≤ δ3 := aepF
  have aepO : eLpNorm f3 2 ((volume : Measure EuclN).restrict K) ≤ δ3 := by
    rw [aepJ]
    have h_eq : (fun x => φ x - g x) = -gd := by
      funext x; rw [nEU]; simp [neg_sub]
    rw [h_eq, eLpNorm_neg]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    exact sd7
  have h_sum : δ3 + δ3 + δ3 = δ := by
    rw [nET]
    rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same]
    rw [show δ + δ + δ = δ * 3 from by ring]
    rw [ENNReal.mul_div_cancel_right (by norm_num : (3 : ℝ≥0∞) ≠ 0)
      (by norm_num : (3 : ℝ≥0∞) ≠ ∞)]
  refine (add_le_add (add_le_add aepM aepN) aepO).trans ?_
  rw [h_sum]
omit [NeZero d] in
private lemma aepP
    {μ : Measure EuclN} {f g : EuclN → ℝ}
    (nEX : AEStronglyMeasurable f μ)
    (kCT : AEStronglyMeasurable g μ)
    {δ : ℝ≥0∞}
    (h_le : eLpNorm (fun x => f x - g x) 2 μ ≤ δ) :
    eLpNorm f 2 μ ≤ eLpNorm g 2 μ + δ := by
  have h_eq : f = (fun x => f x - g x) + g := by funext x; rw [Pi.add_apply]; ring
  rw [h_eq]
  refine (eLpNorm_add_le (nEX.sub kCT) kCT
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  rw [add_comm]
  exact add_le_add le_rfl h_le
omit [NeZero d] in
private lemma aepQ
    {μ : Measure EuclN} {f g : EuclN → ℝ}
    (nEX : AEStronglyMeasurable f μ)
    (kCT : AEStronglyMeasurable g μ)
    {δ : ℝ≥0∞}
    (h_le : eLpNorm (fun x => f x - g x) 2 μ ≤ δ) :
    eLpNorm f 2 μ ^ 2 ≤ (eLpNorm g 2 μ + δ) ^ 2 :=
  pow_le_pow_left' (aepP nEX kCT h_le) 2
omit [NeZero d] in
private lemma jbn
    {μ : Measure EuclN} (f : EuclN → ℝ) :
    ∫⁻ x, (‖f x‖ₑ : ℝ≥0∞) ^ 2 ∂μ = (eLpNorm f 2 μ) ^ 2 := by
  classical
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ)
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by show ENNReal.toReal 2 = 2; rfl
  rw [h2]
  have nEY : ∫⁻ x, (‖f x‖ₑ : ℝ≥0∞) ^ (2 : ℝ) ∂μ =
      ∫⁻ x, (‖f x‖ₑ : ℝ≥0∞) ^ 2 ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards with x
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast]
  rw [nEY]
  rw [← ENNReal.rpow_natCast _ 2]
  rw [← ENNReal.rpow_mul]
  norm_num
omit [NeZero d] in
private theorem sed
    {u g_k : EuclN → ℝ}
    (a9J : MemLp u 2 (volume : Measure EuclN))
    (eGk : MemLp g_k 2 (volume : Measure EuclN))
    (k : Fin d) (hwp : Weak.aaK (d := d) k g_k u Set.univ)
    {Ω' Ω'' : Set EuclN}
    (_hΩ'_meas : Qj Ω') (dwl : Qj Ω'')
    (cqs : Qk (closure Ω''))
    {h₀ : ℝ} (_hh₀_pos : 0 < h₀)
    (jbo : Metric.cthickening h₀ (closure Ω'') ⊆ Ω')
    {h : ℝ} (hh : h ≠ 0) (aS8 : |h| ≤ h₀) :
    ∫⁻ x in Ω'', (‖oI k h u x‖ₑ : ℝ≥0∞) ^ 2
        ∂(volume : Measure EuclN) ≤
      ∫⁻ y in Ω', (‖g_k y‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure EuclN) := by
  classical
  set K : Set EuclN := Metric.cthickening h₀ (closure Ω'') with giO
  have hK_compact : Qk K := cqs.cthickening
  have hK_subset : K ⊆ Ω' := jbo
  have hK_meas : Qj K := hK_compact.isClosed.measurableSet
  set εFn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with g3Z
  have hε_pos : ∀ n, 0 < εFn n := fun n => by
    rw [g3Z]; positivity
  have dwr : Tendsto εFn Filter.atTop (𝓝 0) := by
    rw [g3Z]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  set u_n : ℕ → EuclN → ℝ := fun n => aI1 (d := d) (hε_pos n) u with afH8
  have a8w : LocallyIntegrable u (volume : Measure EuclN) :=
    a9J.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have aepR : LocallyIntegrable g_k (volume : Measure EuclN) :=
    eGk.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have aepS : ∀ n, Qc ℝ (⊤ : ℕ∞) (u_n n) := fun n =>
    fER (hε_pos n) a8w
  have seh : ∀ n, Qc ℝ 1 (u_n n) := fun n =>
    (aepS n).of_le (by norm_cast)
  have aepT : ∀ n,
      (fun y => (fderiv ℝ (u_n n) y) (EuclideanSpace.single k 1)) =
        aI1 (d := d) (hε_pos n) g_k := by
    intro n
    funext y
    exact nEf (hε_pos n) a8w hwp y
  have nEN : ∀ x ∈ Ω'', ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      x + (s * h) • EuclideanSpace.single k 1 ∈ K := by
    intro x hx s hs
    have h_dist : dist (x + (s * h) • EuclideanSpace.single k 1) x ≤ h₀ := by
      have e7x :
          ‖(s * h) • EuclideanSpace.single k (1 : ℝ)‖ = |s * h| := by
        rw [norm_smul]
        have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
        rw [hsing, mul_one, Real.norm_eq_abs]
      rw [show dist (x + (s * h) • EuclideanSpace.single k 1) x =
        ‖x + (s * h) • EuclideanSpace.single k 1 - x‖ from (dist_eq_norm _ _)]
      rw [add_sub_cancel_left, e7x]
      have hs_le : s ≤ 1 := hs.2
      have e7q : 0 ≤ s := hs.1.le
      have aepU : 0 ≤ |h| := abs_nonneg _
      calc |s * h| = |s| * |h| := abs_mul s h
        _ = s * |h| := by rw [abs_of_nonneg e7q]
        _ ≤ 1 * |h| := mul_le_mul_of_nonneg_right hs_le aepU
        _ = |h| := one_mul _
        _ ≤ h₀ := aS8
    rw [giO]
    have nEZ : x ∈ closure Ω'' := subset_closure hx
    exact Metric.mem_cthickening_of_dist_le
      (x + (s * h) • EuclideanSpace.single k 1) x h₀ (closure Ω'')
      nEZ h_dist
  have aepV : ∀ n,
      ∫⁻ x in Ω'',
        (‖oI k h (u_n n) x‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure EuclN) ≤
      ∫⁻ y in K,
        (‖(fderiv ℝ (u_n n) y) (EuclideanSpace.single k 1)‖ₑ : ℝ≥0∞) ^ 2
        ∂(volume : Measure EuclN) := fun n =>
    aeo1
      (seh n) k hh hK_meas dwl nEN
  have aepW : ∀ n,
      ∫⁻ y in K,
        (‖(fderiv ℝ (u_n n) y) (EuclideanSpace.single k 1)‖ₑ : ℝ≥0∞) ^ 2
        ∂(volume : Measure EuclN) =
      ∫⁻ y in K,
        (‖aI1 (d := d) (hε_pos n) g_k y‖ₑ : ℝ≥0∞) ^ 2
        ∂(volume : Measure EuclN) := by
    intro n
    refine lintegral_congr_ae ?_
    refine Filter.Eventually.of_forall fun y => ?_
    have aepX : (fderiv ℝ (u_n n) y) (EuclideanSpace.single k 1) =
        aI1 (d := d) (hε_pos n) g_k y :=
      congr_fun (aepT n) y
    change (‖(fderiv ℝ (u_n n) y) (EuclideanSpace.single k 1)‖ₑ : ℝ≥0∞) ^ 2 =
      (‖aI1 (d := d) (hε_pos n) g_k y‖ₑ : ℝ≥0∞) ^ 2
    rw [aepX]
  have fA3 : ∀ n,
      ∫⁻ x in Ω'', (‖oI k h (u_n n) x‖ₑ : ℝ≥0∞) ^ 2
        ∂(volume : Measure EuclN) ≤
      ∫⁻ y in K, (‖aI1 (d := d) (hε_pos n) g_k y‖ₑ : ℝ≥0∞) ^ 2
        ∂(volume : Measure EuclN) := fun n =>
    (aepV n).trans (le_of_eq (aepW n))
  have sei : ∀ᵐ x ∂(volume : Measure EuclN),
      Tendsto (fun n => u_n n x) Filter.atTop (𝓝 (u x)) :=
    aeok hε_pos dwr a8w
  have aepY : ∀ᵐ x ∂(volume : Measure EuclN),
      Tendsto (fun n => u_n n (x + h • EuclideanSpace.single k 1))
        Filter.atTop (𝓝 (u (x + h • EuclideanSpace.single k 1))) := by
    have hMP : MeasurePreserving
        (fun x : EuclN => x + h • EuclideanSpace.single k 1)
        (volume : Measure EuclN) (volume : Measure EuclN) :=
      measurePreserving_add_right (volume : Measure EuclN) _
    have h_qmp : MeasureTheory.Measure.QuasiMeasurePreserving
        (fun x : EuclN => x + h • EuclideanSpace.single k 1)
        (volume : Measure EuclN) (volume : Measure EuclN) :=
      hMP.quasiMeasurePreserving
    exact h_qmp.ae sei
  have aepZ : ∀ᵐ x ∂(volume : Measure EuclN),
      Tendsto (fun n => oI k h (u_n n) x) Filter.atTop
        (𝓝 (oI k h u x)) := by
    filter_upwards [sei, aepY] with x hx hx_t
    rw [a3Y (d := d) k hh u x]
    have cXI : ∀ n,
        oI k h (u_n n) x =
          (u_n n (x + h • EuclideanSpace.single k 1) - u_n n x) / h := by
      intro n
      exact a3Y (d := d) k hh (u_n n) x
    have kCP :
        (fun n => oI k h (u_n n) x) =
          (fun n => (u_n n (x + h • EuclideanSpace.single k 1) - u_n n x) / h) := by
      funext n; exact cXI n
    rw [kCP]
    exact ((hx_t.sub hx).div_const h)
  have aep0 : ∀ᵐ x ∂(volume : Measure EuclN),
      Tendsto (fun n => (‖oI k h (u_n n) x‖ₑ : ℝ≥0∞) ^ 2)
        Filter.atTop (𝓝 ((‖oI k h u x‖ₑ : ℝ≥0∞) ^ 2)) := by
    filter_upwards [aepZ] with x hx
    have nCf : Tendsto (fun n => ‖oI k h (u_n n) x‖ₑ)
        Filter.atTop (𝓝 ‖oI k h u x‖ₑ) := hx.enorm
    have aep1 : ContinuousAt (fun y : ℝ≥0∞ => y ^ 2) ‖oI k h u x‖ₑ :=
      (ENNReal.continuous_pow 2).continuousAt
    exact aep1.tendsto.comp nCf
  have sej : ∀ᵐ x ∂((volume : Measure EuclN).restrict Ω''),
      Tendsto (fun n => (‖oI k h (u_n n) x‖ₑ : ℝ≥0∞) ^ 2)
        Filter.atTop (𝓝 ((‖oI k h u x‖ₑ : ℝ≥0∞) ^ 2)) :=
    ae_restrict_of_ae aep0
  have nDr : ∫⁻ x in Ω'',
      (‖oI k h u x‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure EuclN) ≤
      Filter.atTop.liminf (fun n =>
        ∫⁻ x in Ω'', (‖oI k h (u_n n) x‖ₑ : ℝ≥0∞) ^ 2
          ∂(volume : Measure EuclN)) := by
    have h_meas : ∀ n, AEMeasurable
        (fun x => (‖oI k h (u_n n) x‖ₑ : ℝ≥0∞) ^ 2)
        ((volume : Measure EuclN).restrict Ω'') := by
      intro n
      have h_cont : Qe (oI k h (u_n n)) :=
        faI (d := d) k h (seh n).continuous
      exact (h_cont.measurable.enorm.pow_const 2).aemeasurable
    have h_lim_meas := sej
    refine (lintegral_liminf_le' h_meas).trans_eq' ?_
    refine lintegral_congr_ae ?_
    filter_upwards [sej] with x hx
    exact hx.liminf_eq
  have aep2 : Filter.atTop.liminf (fun n =>
        ∫⁻ x in Ω'', (‖oI k h (u_n n) x‖ₑ : ℝ≥0∞) ^ 2
          ∂(volume : Measure EuclN)) ≤
      Filter.atTop.liminf (fun n =>
        ∫⁻ y in K, (‖aI1 (d := d) (hε_pos n) g_k y‖ₑ : ℝ≥0∞) ^ 2
          ∂(volume : Measure EuclN)) := by
    refine Filter.liminf_le_liminf ?_
    refine Filter.Eventually.of_forall fun n => ?_
    exact fA3 n
  have sek : Tendsto (fun n => eLpNorm
      (fun x => aI1 (d := d) (hε_pos n) g_k x - g_k x) 2
      ((volume : Measure EuclN).restrict K)) Filter.atTop (𝓝 0) :=
    aepD hε_pos dwr
      hK_compact eGk
  have sen : eLpNorm g_k 2 ((volume : Measure EuclN).restrict K) < ∞ := by
    have h_le : eLpNorm g_k 2 ((volume : Measure EuclN).restrict K) ≤
        eLpNorm g_k 2 (volume : Measure EuclN) :=
      eLpNorm_mono_measure g_k Measure.restrict_le_self
    exact lt_of_le_of_lt h_le eGk.eLpNorm_lt_top
  have afH9 : eLpNorm g_k 2
      ((volume : Measure EuclN).restrict K) ≠ ∞ := sen.ne
  have aep3 : ∀ n,
      ∫⁻ y in K, (‖aI1 (d := d) (hε_pos n) g_k y‖ₑ : ℝ≥0∞) ^ 2
        ∂(volume : Measure EuclN) =
      (eLpNorm (aI1 (d := d) (hε_pos n) g_k) 2
        ((volume : Measure EuclN).restrict K)) ^ 2 := by
    intro n
    rw [← jbn (aI1 (d := d) (hε_pos n) g_k)
      (μ := (volume : Measure EuclN).restrict K)]
  have aep4 : ∫⁻ y in K, (‖g_k y‖ₑ : ℝ≥0∞) ^ 2
        ∂(volume : Measure EuclN) =
      (eLpNorm g_k 2 ((volume : Measure EuclN).restrict K)) ^ 2 := by
    rw [← jbn g_k
      (μ := (volume : Measure EuclN).restrict K)]
  have aep5 : ∀ δ : ℝ≥0∞, 0 < δ →
      ∀ᶠ n in Filter.atTop,
        (eLpNorm (aI1 (d := d) (hε_pos n) g_k) 2
          ((volume : Measure EuclN).restrict K)) ^ 2 ≤
        (eLpNorm g_k 2 ((volume : Measure EuclN).restrict K) + δ) ^ 2 := by
    intro δ hδ_pos
    rw [ENNReal.tendsto_nhds_zero] at sek
    filter_upwards [sek δ hδ_pos] with n hn
    have aep6 : AEStronglyMeasurable (aI1 (d := d) (hε_pos n) g_k)
        ((volume : Measure EuclN).restrict K) :=
      (kCO (hε_pos n) aepR).aestronglyMeasurable.restrict
    have aep7 : AEStronglyMeasurable g_k
        ((volume : Measure EuclN).restrict K) := eGk.aestronglyMeasurable.restrict
    exact aepQ aep6 aep7 hn
  have aep8 : ∀ δ : ℝ≥0∞, 0 < δ →
      ∀ᶠ n in Filter.atTop,
        ∫⁻ y in K, (‖aI1 (d := d) (hε_pos n) g_k y‖ₑ : ℝ≥0∞) ^ 2
          ∂(volume : Measure EuclN) ≤
        (eLpNorm g_k 2 ((volume : Measure EuclN).restrict K) + δ) ^ 2 := by
    intro δ hδ_pos
    filter_upwards [aep5 δ hδ_pos] with n hn
    rw [aep3 n]
    exact hn
  have aep9 : ∀ δ : ℝ≥0∞, 0 < δ →
      Filter.atTop.liminf (fun n =>
        ∫⁻ y in K, (‖aI1 (d := d) (hε_pos n) g_k y‖ₑ : ℝ≥0∞) ^ 2
          ∂(volume : Measure EuclN)) ≤
        (eLpNorm g_k 2 ((volume : Measure EuclN).restrict K) + δ) ^ 2 := by
    intro δ hδ_pos
    have kCd := aep8 δ hδ_pos
    exact Filter.liminf_le_of_frequently_le' (kCd.frequently)
  have aeqa : Filter.atTop.liminf (fun n =>
        ∫⁻ y in K, (‖aI1 (d := d) (hε_pos n) g_k y‖ₑ : ℝ≥0∞) ^ 2
          ∂(volume : Measure EuclN)) ≤
      (eLpNorm g_k 2 ((volume : Measure EuclN).restrict K)) ^ 2 := by
    set N : ℝ≥0∞ := eLpNorm g_k 2 ((volume : Measure EuclN).restrict K) with dK1
    have afIa : N ≠ ∞ := sen.ne
    have aeqc : Tendsto (fun m : ℕ => (N + (1 : ℝ≥0∞) / (m + 1)) ^ 2)
        Filter.atTop (𝓝 (N ^ 2)) := by
      have aeqd : Tendsto (fun m : ℕ => (1 : ℝ≥0∞) / (m + 1))
          Filter.atTop (𝓝 0) := by
        have := ENNReal.tendsto_inv_nat_nhds_zero
        have h_eq : (fun m : ℕ => (1 : ℝ≥0∞) / (m + 1)) =
            (fun m : ℕ => ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
          funext m
          push_cast
          rw [ENNReal.div_eq_inv_mul, mul_one]
        rw [h_eq]
        exact ENNReal.tendsto_inv_nat_nhds_zero.comp
          (Filter.tendsto_atTop_atTop.mpr fun n => ⟨n, fun m hm => by omega⟩)
      have h_add : Tendsto (fun m : ℕ => N + (1 : ℝ≥0∞) / (m + 1))
          Filter.atTop (𝓝 (N + 0)) := tendsto_const_nhds.add aeqd
      have h_pow : Tendsto (fun m : ℕ => (N + (1 : ℝ≥0∞) / (m + 1)) ^ 2)
          Filter.atTop (𝓝 ((N + 0) ^ 2)) := by
        exact (ENNReal.continuous_pow 2).continuousAt.tendsto.comp h_add
      simpa using h_pow
    have aeqe : ∀ m : ℕ,
        Filter.atTop.liminf (fun n =>
          ∫⁻ y in K, (‖aI1 (d := d) (hε_pos n) g_k y‖ₑ : ℝ≥0∞) ^ 2
            ∂(volume : Measure EuclN)) ≤ (N + (1 : ℝ≥0∞) / (m + 1)) ^ 2 := by
      intro m
      have h_pos : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / (m + 1) := by
        rw [ENNReal.div_pos_iff]
        refine ⟨by norm_num, ?_⟩
        exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, by norm_num⟩
      have := aep9 ((1 : ℝ≥0∞) / (m + 1)) h_pos
      rw [dK1]; exact this
    have seo : Filter.atTop.liminf (fun n =>
          ∫⁻ y in K, (‖aI1 (d := d) (hε_pos n) g_k y‖ₑ : ℝ≥0∞) ^ 2
            ∂(volume : Measure EuclN)) ≤ N ^ 2 := by
      refine ge_of_tendsto aeqc ?_
      exact Filter.Eventually.of_forall aeqe
    rw [dK1] at seo ⊢
    exact seo
  have aeqf : ∫⁻ y in K, (‖g_k y‖ₑ : ℝ≥0∞) ^ 2
        ∂(volume : Measure EuclN) ≤
      ∫⁻ y in Ω', (‖g_k y‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure EuclN) :=
    lintegral_mono' (Measure.restrict_mono hK_subset le_rfl) le_rfl
  calc ∫⁻ x in Ω'', (‖oI k h u x‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure EuclN)
      ≤ Filter.atTop.liminf (fun n =>
            ∫⁻ x in Ω'', (‖oI k h (u_n n) x‖ₑ : ℝ≥0∞) ^ 2
              ∂(volume : Measure EuclN)) := nDr
    _ ≤ Filter.atTop.liminf (fun n =>
            ∫⁻ y in K, (‖aI1 (d := d) (hε_pos n) g_k y‖ₑ : ℝ≥0∞) ^ 2
              ∂(volume : Measure EuclN)) := aep2
    _ ≤ (eLpNorm g_k 2 ((volume : Measure EuclN).restrict K)) ^ 2 :=
            aeqa
    _ = ∫⁻ y in K, (‖g_k y‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure EuclN) :=
            aep4.symm
    _ ≤ ∫⁻ y in Ω', (‖g_k y‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure EuclN) := aeqf
omit [NeZero d] in
theorem aeqg
    {u g_k : EuclN → ℝ}
    (a9J : MemLp u 2 (volume : Measure EuclN))
    (eGk : MemLp g_k 2 (volume : Measure EuclN))
    (k : Fin d) (hwp : Weak.aaK (d := d) k g_k u Set.univ)
    {Ω' Ω'' : Set EuclN}
    (aeqh : IsOpen Ω') (cqr : IsOpen Ω'')
    (cqs : Qk (closure Ω''))
    {h₀ : ℝ} (nE0 : 0 < h₀)
    (jbo : Metric.cthickening h₀ (closure Ω'') ⊆ Ω')
    {h : ℝ} (hh : h ≠ 0) (aS8 : |h| ≤ h₀) :
    eLpNorm (oI k h u) 2 ((volume : Measure EuclN).restrict Ω'') ≤
      eLpNorm g_k 2 ((volume : Measure EuclN).restrict Ω') := by
  classical
  have g3U :=
    sed
      a9J eGk k hwp aeqh.measurableSet cqr.measurableSet
      cqs nE0 jbo hh aS8
  have aeqi : (eLpNorm (oI k h u) 2
      ((volume : Measure EuclN).restrict Ω''))^2 =
        ∫⁻ x in Ω'', (‖oI k h u x‖ₑ : ℝ≥0∞) ^ 2
          ∂(volume : Measure EuclN) := by
    rw [jbn (oI k h u)
      (μ := (volume : Measure EuclN).restrict Ω'')]
  have aeqj : (eLpNorm g_k 2
      ((volume : Measure EuclN).restrict Ω'))^2 =
        ∫⁻ y in Ω', (‖g_k y‖ₑ : ℝ≥0∞) ^ 2
          ∂(volume : Measure EuclN) := by
    rw [jbn g_k
      (μ := (volume : Measure EuclN).restrict Ω')]
  have aeqk : (eLpNorm (oI k h u) 2
      ((volume : Measure EuclN).restrict Ω''))^2 ≤
        (eLpNorm g_k 2 ((volume : Measure EuclN).restrict Ω'))^2 := by
    rw [aeqi, aeqj]; exact g3U
  exact (ENNReal.pow_le_pow_left_iff (by norm_num : 2 ≠ 0)).mp aeqk
omit [NeZero d] in
theorem kB2
    {u g_k : EuclN → ℝ}
    (a9J : MemLp u 2 (volume : Measure EuclN))
    (eGk : MemLp g_k 2 (volume : Measure EuclN))
    (k : Fin d) (hwp : Weak.aaK (d := d) k g_k u Set.univ)
    {Ω' Ω'' : Set EuclN}
    (aeql : Qj Ω') (dwl : Qj Ω'')
    (cqs : Qk (closure Ω''))
    {h₀ : ℝ} (nE0 : 0 < h₀)
    (jbo : Metric.cthickening h₀ (closure Ω'') ⊆ Ω')
    {h : ℝ} (hh : h ≠ 0) (aS8 : |h| ≤ h₀) :
    ∫ x in Ω'', (oI k h u x)^2 ∂(volume : Measure EuclN) ≤
      ∫ x in Ω', (g_k x)^2 ∂(volume : Measure EuclN) := by
  classical
  have g3U :=
    sed
      a9J eGk k hwp aeql dwl
      cqs nE0 jbo hh aS8
  have ser :
      ∫⁻ y in Ω', (‖g_k y‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure EuclN) < ∞ := by
    rw [jbn g_k
      (μ := (volume : Measure EuclN).restrict Ω')]
    have h_lt_top : eLpNorm g_k 2 ((volume : Measure EuclN).restrict Ω') < ∞ :=
      lt_of_le_of_lt (eLpNorm_mono_measure g_k Measure.restrict_le_self)
        eGk.eLpNorm_lt_top
    exact ENNReal.pow_lt_top h_lt_top
  have afIb :
      ∫⁻ x in Ω'', (‖oI k h u x‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure EuclN) < ∞ :=
    lt_of_le_of_lt g3U ser
  have aeqm : AEStronglyMeasurable u (volume : Measure EuclN) :=
    a9J.aestronglyMeasurable
  have aeqn : AEStronglyMeasurable g_k (volume : Measure EuclN) :=
    eGk.aestronglyMeasurable
  have aeqo : AEStronglyMeasurable (oI k h u) (volume : Measure EuclN) :=
    elw (d := d) k h aeqm
  have aeqp :
      AEStronglyMeasurable (fun x => (oI k h u x) ^ 2)
        ((volume : Measure EuclN).restrict Ω'') := by
    refine ((aeqo.pow 2)).restrict
  have aeqq :
      AEStronglyMeasurable (fun x => (g_k x) ^ 2)
        ((volume : Measure EuclN).restrict Ω') := by
    refine ((aeqn.pow 2)).restrict
  have dLl :
      ∫ x in Ω'', (oI k h u x) ^ 2 ∂(volume : Measure EuclN) =
        (∫⁻ x in Ω'', (‖oI k h u x‖ₑ : ℝ≥0∞) ^ 2
          ∂(volume : Measure EuclN)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => sq_nonneg _) aeqp]
    refine congrArg ENNReal.toReal ?_
    refine lintegral_congr_ae ?_
    filter_upwards with x
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  have aeqr :
      ∫ x in Ω', (g_k x) ^ 2 ∂(volume : Measure EuclN) =
        (∫⁻ y in Ω', (‖g_k y‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure EuclN)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => sq_nonneg _) aeqq]
    refine congrArg ENNReal.toReal ?_
    refine lintegral_congr_ae ?_
    filter_upwards with y
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  rw [dLl, aeqr]
  exact ENNReal.toReal_mono ser.ne g3U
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
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
namespace Poincare.Analysis.Sobolev.bR5
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private lemma ad9m (a b ε : ℝ) (hε : 0 < ε) :
    2 * |a| * |b| ≤ ε * a^2 + (1/ε) * b^2 := by
  have giv : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have nAX : Real.sqrt ε ≠ 0 := ne_of_gt giv
  set u : ℝ := Real.sqrt ε * |a|
  set v : ℝ := |b| / Real.sqrt ε
  have huv : 2 * u * v = 2 * |a| * |b| := by
    change 2 * (Real.sqrt ε * |a|) * (|b| / Real.sqrt ε) = 2 * |a| * |b|
    field_simp
  have giw : u^2 = ε * a^2 := by
    change (Real.sqrt ε * |a|)^2 = ε * a^2
    rw [mul_pow, Real.sq_sqrt hε.le, sq_abs]
  have gix : v^2 = (1/ε) * b^2 := by
    change (|b| / Real.sqrt ε)^2 = (1/ε) * b^2
    rw [div_pow, Real.sq_sqrt hε.le, sq_abs]
    field_simp
  calc 2 * |a| * |b| = 2 * u * v := huv.symm
    _ ≤ u^2 + v^2 := two_mul_le_add_sq u v
    _ = ε * a^2 + (1/ε) * b^2 := by rw [giw, gix]
private theorem ad9n
    {Ω : Set E} (B : apg d Ω)
    (g : Fin d → E → ℝ)
    {η : E → ℝ} (_hη : Qc ℝ (⊤ : ℕ∞) η)
    (blX : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    (i j k : Fin d)
    {Ω' : Set E} {M : ℝ} (aRD : 0 ≤ M)
    (h_M : ∀ i j : Fin d, ∀ x ∈ closure Ω',
      |(fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single k 1)| ≤ M)
    {h : ℝ}
    (bxe : Metric.cthickening |h| (tsupport η) ⊆ Ω')
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    |oI k h (fun y => B.a y i j) x * (η x)^2 *
        ((g i) x) *
        oI k h (g j) x| ≤
      ε * (η x)^2 *
        (oI k h (g j) x)^2 +
      (M^2 / (4 * ε)) * (η x)^2 *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2 := by
  classical
  by_cases hx : x ∈ tsupport η
  · have saX : |oI k h (fun y => B.a y i j) x| ≤ M :=
      saJ (d := d)
        (B.i94 i j |>.of_le (by norm_cast)) k h
        (h_M i j) ((saK (d := d) η bxe (le_refl _) hx).trans
          subset_closure)
    have eGa : η x ∈ Set.Icc (0 : ℝ) 1 := blX ⟨x, rfl⟩
    have e7r : 0 ≤ η x := eGa.1
    have kBR : η x ≤ 1 := eGa.2
    have kBS : 0 ≤ (η x)^2 := sq_nonneg _
    set A : ℝ := η x * oI k h (g j) x with giy
    set B' : ℝ := M * η x * (g i) x with ad7s
    have ad9o : 0 < 2 * ε := by linarith
    have nAZ := ad9m A B' (2 * ε) ad9o
    have ad9p : |A * B'| ≤ ε * A^2 + (1/(4*ε)) * B'^2 := by
      have h1 : |A * B'| = |A| * |B'| := abs_mul A B'
      have ad9q : 2 * (ε * A^2 + (1/(4*ε)) * B'^2) =
          2 * ε * A^2 + (1/(2*ε)) * B'^2 := by
        field_simp
        ring
      have afGB : ε ≠ 0 := ne_of_gt hε
      linarith [nAZ, ad9q]
    have nBs :
        |oI k h (fun y => B.a y i j) x * (η x)^2 *
            ((g i) x) *
            oI k h (g j) x| ≤
          |A * B'| := by
      have ad9r : |oI k h (fun y => B.a y i j) x * (η x)^2 *
            ((g i) x) *
            oI k h (g j) x| =
          |oI k h (fun y => B.a y i j) x| * (η x)^2 *
            |(g i) x| *
            |oI k h (g j) x| := by
        rw [abs_mul, abs_mul, abs_mul]
        rw [show |(η x)^2| = (η x)^2 from abs_of_nonneg kBS]
      have ad9s : |A * B'| =
          M * (η x)^2 * |(g i) x| *
          |oI k h (g j) x| := by
        change |(η x * _) * (M * η x * _)| = _
        rw [show η x * oI k h (g j) x *
            (M * η x * (g i) x) =
          M * (η x)^2 * (g i) x *
            oI k h (g j) x from by
              rw [sq]; ring]
        rw [abs_mul, abs_mul, abs_mul]
        rw [abs_of_nonneg aRD, abs_of_nonneg kBS]
      rw [ad9r, ad9s]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right saX kBS
    refine nBs.trans ?_
    refine ad9p.trans ?_
    have dwm : Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x = 1 := by
      rw [Set.indicator_of_mem hx]
    rw [dwm]
    have nA0 : A^2 = (η x)^2 *
        (oI k h (g j) x)^2 := by
      change (η x * _)^2 = _; ring
    have nA1 : B'^2 ≤ M^2 * (η x)^2 *
        ((g i) x)^2 := by
      change (M * η x * _)^2 ≤ _; nlinarith
    have ad9t : 0 < 4 * ε := by linarith
    have afGC : (4 * ε) ≠ 0 := ne_of_gt ad9t
    have ad9u : 0 ≤ 1 / (4 * ε) :=
      one_div_nonneg.mpr (by linarith)
    have h_step :
        (1/(4*ε)) * B'^2 ≤ (1/(4*ε)) * (M^2 * (η x)^2 *
          ((g i) x)^2) :=
      mul_le_mul_of_nonneg_left nA1 ad9u
    calc ε * A^2 + (1/(4*ε)) * B'^2
        ≤ ε * A^2 + (1/(4*ε)) *
            (M^2 * (η x)^2 *
              ((g i) x)^2) := by linarith
      _ = ε * (η x)^2 *
              (oI k h (g j) x)^2 +
          (M^2 / (4 * ε)) * (η x)^2 * 1 *
            ((g i) x)^2 := by
            rw [nA0]
            have jat : 1 / (4 * ε) * (M^2 * (η x)^2 *
                ((g i) x)^2) =
                M^2 / (4 * ε) * (η x)^2 * 1 *
                  ((g i) x)^2 := by
              field_simp
            linarith [jat]
  · have giz : η x = 0 := image_eq_zero_of_notMem_tsupport hx
    have dwm : Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x = 0 :=
      Set.indicator_of_notMem hx _
    rw [dwm]
    have giD : oI k h (fun y => B.a y i j) x * (η x)^2 *
        ((g i) x) *
        oI k h (g j) x = 0 := by
      rw [giz]; ring
    rw [giD, abs_zero]
    have ad7C : 0 ≤ ε * (η x)^2 *
        (oI k h (g j) x)^2 := by
      apply mul_nonneg
      · apply mul_nonneg hε.le (sq_nonneg _)
      · exact sq_nonneg _
    have ad7D : (M^2 / (4 * ε)) * (η x)^2 * 0 *
        ((g i) x)^2 = 0 := by ring
    linarith
private lemma ad9v
    {Ω : Set E} (B : apg d Ω)
    {g : Fin d → E → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qc ℝ (⊤ : ℕ∞) η) (aLB : Qa η)
    (i j k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    Integrable (fun x : E =>
      oI k h (fun y => B.a y i j) x * (η x)^2 *
        ((g i) x) *
        oI k h (g j) x) volume := by
  classical
  have nBn : Qe (Poincare.Analysis.Sobolev.oI k h
      (fun y : E => B.a y i j)) :=
    saH (d := d) (B.i94 i j) k hh
  have b36 : Qe (fun x : E => (η x)^2) := hη.continuous.pow 2
  have dwn : Qa (fun y : E => η y ^ 2) := by
    have heq : (fun y : E => η y ^ 2) = (fun y : E => η y * η y) := by
      funext y; ring
    rw [heq]; exact aLB.mul_right
  set f₂ : E → ℝ := fun x =>
    Poincare.Analysis.Sobolev.oI k h
      (fun y : E => B.a y i j) x * (η x)^2 with ad9w
  have sa2 : Qe f₂ := nBn.mul b36
  have ad9x : Qa f₂ := dwn.mul_left
  obtain ⟨M, aRD, hM⟩ :=
    di5 sa2 ad9x
  have e7s : MemLp (oI k h (g j)) 2 (volume : Measure E) :=
    b35 k h (aVc j)
  have ad9y : MemLp (fun x => f₂ x * (g i) x) 2
      (volume : Measure E) :=
    fAW sa2.aestronglyMeasurable hM (aVc i)
  have jaa :
      (fun x : E =>
        Poincare.Analysis.Sobolev.oI k h
          (fun y : E => B.a y i j) x * (η x)^2 *
          ((g i) x) *
          Poincare.Analysis.Sobolev.oI k h (g j) x) =
      (fun x => f₂ x * (g i) x) *
        (Poincare.Analysis.Sobolev.oI k h (g j)) := by
    funext x
    change Poincare.Analysis.Sobolev.oI k h
        (fun y : E => B.a y i j) x * (η x)^2 *
        ((g i) x) *
        Poincare.Analysis.Sobolev.oI k h (g j) x =
      (f₂ x * (g i) x) *
        Poincare.Analysis.Sobolev.oI k h (g j) x
    simp only [ad9w]
  rw [jaa]
  exact MemLp.integrable_mul (p := 2) (q := 2) ad9y e7s
omit [NeZero d] in
private lemma nBt
    {g : Fin d → E → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qc ℝ (⊤ : ℕ∞) η) (aLB : Qa η)
    (i : Fin d) (c : ℝ) :
    Integrable (fun x : E => c * (η x)^2 *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2)
      (volume : Measure E) := by
  classical
  have b36 : Qe (fun x : E => η x ^ 2) := hη.continuous.pow 2
  have dwn : Qa (fun x : E => η x ^ 2) := by
    have heq : (fun y : E => η y ^ 2) = (fun y : E => η y * η y) := by
      funext y; ring
    rw [heq]; exact aLB.mul_right
  obtain ⟨M, aRD, hM⟩ :=
    di5 b36 dwn
  have giG : Integrable (fun x : E => ((g i) x)^2)
      (volume : Measure E) := by
    have giH : Integrable
        (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) (volume : Measure E) := by
      have hh := (aVc i).integrable_norm_rpow
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      have cFF : (2 : ℝ≥0∞).toReal = 2 := by
        show ENNReal.toReal 2 = 2; rfl
      rw [cFF] at hh
      have heq : (fun x : E => ‖(g i) x‖ ^ (2 : ℝ)) =
          (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) := by
        funext x
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_cast,
          Real.rpow_natCast]
      rw [heq] at hh
      exact hh
    have heq2 : (fun x : E => ((g i) x)^2) =
        (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) := by
      funext x
      rw [Real.norm_eq_abs, sq_abs]
    rw [heq2]
    exact giH
  have jah : Qj (tsupport η) :=
    isClosed_tsupport η |>.measurableSet
  have cXE : AEStronglyMeasurable
      (fun x : E => c * (η x)^2 *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2) (volume : Measure E) := by
    have h1 : AEStronglyMeasurable (fun x : E => c * (η x)^2)
        (volume : Measure E) :=
      (continuous_const.mul b36).aestronglyMeasurable
    have jai :
        AEStronglyMeasurable (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)))
          (volume : Measure E) := by
      refine (aestronglyMeasurable_indicator_iff jah).mpr ?_
      exact aestronglyMeasurable_const
    have jar : AEStronglyMeasurable (g i) (volume : Measure E) :=
      (aVc i).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x : E => ((g i) x)^2)
        (volume : Measure E) := jar.pow 2
    exact (h1.mul jai).mul h2
  have jad : Integrable
      (fun x : E => |c| * M * ((g i) x)^2)
      (volume : Measure E) := giG.const_mul (|c| * M)
  refine jad.mono' cXE ?_
  refine Filter.Eventually.of_forall ?_
  intro x
  have fAX : 0 ≤ (η x)^2 := sq_nonneg _
  have giI : 0 ≤ ((g i) x)^2 := sq_nonneg _
  have jae : (η x)^2 ≤ M := by
    have fAY := hM x
    rw [abs_of_nonneg fAX] at fAY
    exact fAY
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ tsupport η
  · rw [Set.indicator_of_mem hx, mul_one]
    have dLl : |c * (η x)^2 * ((g i) x)^2| =
        |c| * (η x)^2 * ((g i) x)^2 := by
      rw [show c * (η x)^2 * ((g i) x)^2 =
        c * ((η x)^2 * ((g i) x)^2) from by ring]
      rw [abs_mul, abs_mul]
      rw [abs_of_nonneg fAX, abs_of_nonneg giI]
      ring
    rw [dLl]
    have jaf : 0 ≤ |c| := abs_nonneg _
    have jag : |c| * (η x)^2 ≤ |c| * M :=
      mul_le_mul_of_nonneg_left jae jaf
    exact mul_le_mul_of_nonneg_right jag giI
  · rw [Set.indicator_of_notMem hx, mul_zero, zero_mul, abs_zero]
    refine mul_nonneg (mul_nonneg (abs_nonneg _) aRD) giI
omit [NeZero d] in
private lemma sa3
    {g : Fin d → E → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qc ℝ (⊤ : ℕ∞) η) (aLB : Qa η)
    (j k : Fin d) (h : ℝ) (c : ℝ) :
    Integrable (fun x : E => c * (η x)^2 *
      (oI k h (g j) x)^2)
      (volume : Measure E) := by
  classical
  have b36 : Qe (fun x : E => η x ^ 2) := hη.continuous.pow 2
  have dwn : Qa (fun x : E => η x ^ 2) := by
    have heq : (fun y : E => η y ^ 2) = (fun y : E => η y * η y) := by
      funext y; ring
    rw [heq]; exact aLB.mul_right
  obtain ⟨M, aRD, hM⟩ :=
    di5 b36 dwn
  have e7s : MemLp (oI k h (g j)) 2 (volume : Measure E) :=
    b35 k h (aVc j)
  have g3A : Integrable (fun x : E => (oI k h (g j) x)^2)
      (volume : Measure E) := by
    have giA : Integrable
        (fun x : E => ‖oI k h (g j) x‖ ^ (2 : ℕ)) (volume : Measure E) := by
      have hh := e7s.integrable_norm_rpow
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      have cFF : (2 : ℝ≥0∞).toReal = 2 := by
        show ENNReal.toReal 2 = 2; rfl
      rw [cFF] at hh
      have heq : (fun x : E => ‖oI k h (g j) x‖ ^ (2 : ℝ)) =
          (fun x : E => ‖oI k h (g j) x‖ ^ (2 : ℕ)) := by
        funext x
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_cast,
          Real.rpow_natCast]
      rw [heq] at hh
      exact hh
    have heq2 : (fun x : E => (oI k h (g j) x)^2) =
        (fun x : E => ‖oI k h (g j) x‖ ^ (2 : ℕ)) := by
      funext x
      rw [Real.norm_eq_abs, sq_abs]
    rw [heq2]
    exact giA
  have cXE : AEStronglyMeasurable
      (fun x : E => c * (η x)^2 * (oI k h (g j) x)^2)
      (volume : Measure E) := by
    have h1 : AEStronglyMeasurable (fun x : E => c * (η x)^2)
        (volume : Measure E) :=
      (continuous_const.mul b36).aestronglyMeasurable
    have jab : AEStronglyMeasurable (oI k h (g j))
        (volume : Measure E) :=
      elw (d := d) k h (aVc j).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x : E => (oI k h (g j) x)^2)
        (volume : Measure E) := jab.pow 2
    exact h1.mul h2
  have jad : Integrable
      (fun x : E => |c| * M * (oI k h (g j) x)^2)
      (volume : Measure E) := g3A.const_mul (|c| * M)
  refine jad.mono' cXE ?_
  refine Filter.Eventually.of_forall ?_
  intro x
  have fAX : 0 ≤ (η x)^2 := sq_nonneg _
  have elA : 0 ≤ (oI k h (g j) x)^2 := sq_nonneg _
  have jae : (η x)^2 ≤ M := by
    have fAY := hM x
    rw [abs_of_nonneg fAX] at fAY
    exact fAY
  rw [Real.norm_eq_abs]
  have dLl : |c * (η x)^2 * (oI k h (g j) x)^2| =
      |c| * (η x)^2 * (oI k h (g j) x)^2 := by
    rw [show c * (η x)^2 * (oI k h (g j) x)^2 =
      c * ((η x)^2 * (oI k h (g j) x)^2) from by ring]
    rw [abs_mul, abs_mul]
    rw [abs_of_nonneg fAX, abs_of_nonneg elA]
    ring
  rw [dLl]
  have jaf : 0 ≤ |c| := abs_nonneg _
  have jag : |c| * (η x)^2 ≤ |c| * M :=
    mul_le_mul_of_nonneg_left jae jaf
  exact mul_le_mul_of_nonneg_right jag elA
omit [NeZero d] in
private lemma ad9z
    {g : Fin d → E → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qc ℝ (⊤ : ℕ∞) η) (aLB : Qa η)
    (j k : Fin d) (h : ℝ) :
    Integrable (fun x : E => (η x)^2 *
      (oI k h (g j) x)^2)
      (volume : Measure E) := by
  have hint := sa3 (d := d)
    aVc hη aLB j k h 1
  have h_eq : (fun x : E => (η x)^2 * (oI k h (g j) x)^2) =
      fun x : E => 1 * (η x)^2 * (oI k h (g j) x)^2 := by
    funext x; ring
  rw [h_eq]
  exact hint
theorem ad6j
    {Ω : Set E} (B : apg d Ω)
    {g : Fin d → E → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qc ℝ (⊤ : ℕ∞) η) (aLB : Qa η)
    (blX : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {Ω' : Set E} (hΩ' : IsOpen Ω')
    (a1c : Qk (closure Ω'))
    {R₀ : ℝ}
    (bxe : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d) (ε : ℝ) (hε : 0 < ε) :
  ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
    |- ∑ i : Fin d, ∑ j : Fin d, ∫ x,
          (Poincare.Analysis.Sobolev.oI k h
            (fun y : E => B.a y i j)) x *
          (η x)^2 *
          ((g i) x) *
          Poincare.Analysis.Sobolev.oI k h (g j) x
        ∂(volume : Measure E)| ≤
      ε * ∫ x, (η x)^2 *
          ∑ j : Fin d,
            Poincare.Analysis.Sobolev.oI k h (g j) x ^ 2
        ∂(volume : Measure E) +
      (((Classical.choose
            (apg.dLh
              (d := d) B k a1c))^2
          / (4 * (ε / (Fintype.card (Fin d) : ℝ))))
          * (Fintype.card (Fin d) : ℝ)^2) * ∫ x in Ω',
          ∑ i : Fin d, ((g i) x) ^ 2
        ∂(volume : Measure E) := by
  classical
  set M : ℝ := Classical.choose
    (apg.dLh (d := d) B k a1c)
    with hM_eq
  have aRD : 0 ≤ M :=
    (Classical.choose_spec
      (apg.dLh
        (d := d) B k a1c)).1
  have h_M : ∀ i j : Fin d, ∀ x ∈ closure Ω',
      |(fderiv ℝ (fun x : E => B.a x i j) x) (EuclideanSpace.single k 1)| ≤ M :=
    (Classical.choose_spec
      (apg.dLh
        (d := d) B k a1c)).2
  set an0 : ℝ := (Fintype.card (Fin d) : ℝ) with eF8
  have hd_pos : 0 < an0 := by
    rw [eF8]; exact_mod_cast Fintype.card_pos
  have g3B : 0 ≤ an0 := hd_pos.le
  have cxG : 0 < ε / an0 := div_pos hε hd_pos
  set C : ℝ := (M^2 / (4 * (ε / an0))) * an0^2 with hC_def
  have cxH : 0 ≤ C := by
    rw [hC_def]
    refine mul_nonneg ?_ (sq_nonneg _)
    refine mul_nonneg (sq_nonneg _) ?_
    refine inv_nonneg.mpr (by linarith [cxG])
  intro h hh aS8
  have eGc : Metric.cthickening |h| (tsupport η) ⊆ Ω' := bxe aS8
  have jaj := fun (i j : Fin d) (x : E) =>
    ad9n (d := d) B g hη blX i j k aRD h_M
      eGc cxG x
  set S : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x,
        oI k h (fun y : E => B.a y i j) x * (η x)^2 *
        ((g i) x) *
        oI k h (g j) x
      ∂(volume : Measure E) with g3C
  rw [abs_neg]
  have jak : |S| ≤
      ∑ i : Fin d, ∑ j : Fin d, |∫ x,
          oI k h (fun y : E => B.a y i j) x * (η x)^2 *
          ((g i) x) *
          oI k h (g j) x
        ∂(volume : Measure E)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
  refine jak.trans ?_
  have jal : ∀ i j : Fin d, Integrable (fun x : E =>
      oI k h (fun y => B.a y i j) x * (η x)^2 *
        ((g i) x) *
        oI k h (g j) x) volume :=
    fun i j => ad9v (d := d) B aVc hη aLB
      i j k hh
  have jam : ∀ j : Fin d, Integrable (fun x : E =>
      (ε / an0) * (η x)^2 *
        (oI k h (g j) x)^2) volume :=
    fun j => sa3 (d := d) aVc hη aLB
      j k h (ε / an0)
  have sa4 : ∀ i : Fin d, Integrable (fun x : E =>
      (M^2 / (4 * (ε / an0))) * (η x)^2 *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2) volume :=
    fun i => nBt (d := d) aVc hη aLB i
      (M^2 / (4 * (ε / an0)))
  have jan : ∀ i j : Fin d, Integrable (fun x : E =>
      (ε / an0) * (η x)^2 *
        (oI k h (g j) x)^2 +
      (M^2 / (4 * (ε / an0))) * (η x)^2 *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2) volume :=
    fun i j => (jam j).add (sa4 i)
  have jao : ∀ i j : Fin d,
      |∫ x, oI k h (fun y => B.a y i j) x * (η x)^2 *
          ((g i) x) *
          oI k h (g j) x ∂(volume : Measure E)| ≤
      ∫ x, ((ε / an0) * (η x)^2 *
          (oI k h (g j) x)^2 +
        (M^2 / (4 * (ε / an0))) * (η x)^2 *
          (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          ((g i) x)^2) ∂(volume : Measure E) := by
    intro i j
    have dLk := abs_integral_le_integral_abs (μ := (volume : Measure E))
      (f := fun x : E => oI k h (fun y => B.a y i j) x * (η x)^2 *
          ((g i) x) *
          oI k h (g j) x)
    refine dLk.trans ?_
    refine integral_mono_ae ((jal i j).abs) (jan i j) ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    exact jaj i j x
  have jap :
      ∑ i : Fin d, ∑ j : Fin d, |∫ x,
          oI k h (fun y => B.a y i j) x * (η x)^2 *
          ((g i) x) *
          oI k h (g j) x ∂(volume : Measure E)| ≤
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ x, ((ε / an0) * (η x)^2 *
            (oI k h (g j) x)^2 +
          (M^2 / (4 * (ε / an0))) * (η x)^2 *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2) ∂(volume : Measure E) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
      (fun j _ => jao i j))
  refine jap.trans ?_
  have h_total_eq :
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ x, ((ε / an0) * (η x)^2 *
            (oI k h (g j) x)^2 +
          (M^2 / (4 * (ε / an0))) * (η x)^2 *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2) ∂(volume : Measure E) =
      ε * ∫ x, (η x)^2 *
          ∑ j : Fin d, (oI k h (g j) x)^2
        ∂(volume : Measure E) +
      an0 * ((M^2 / (4 * (ε / an0))) *
        ∫ x, (η x)^2 *
            ∑ i : Fin d, (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2
          ∂(volume : Measure E)) := by
    have nA4 : ∀ i j : Fin d,
        ∫ x, ((ε / an0) * (η x)^2 *
            (oI k h (g j) x)^2 +
          (M^2 / (4 * (ε / an0))) * (η x)^2 *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2) ∂(volume : Measure E) =
        ∫ x, (ε / an0) * (η x)^2 *
            (oI k h (g j) x)^2 ∂(volume : Measure E) +
        ∫ x, (M^2 / (4 * (ε / an0))) * (η x)^2 *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 ∂(volume : Measure E) := by
      intro i j
      rw [integral_add (jam j) (sa4 i)]
    rw [show (∑ i : Fin d, ∑ j : Fin d,
          ∫ x, ((ε / an0) * (η x)^2 *
              (oI k h (g j) x)^2 +
            (M^2 / (4 * (ε / an0))) * (η x)^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2) ∂(volume : Measure E)) =
        ∑ i : Fin d, ∑ j : Fin d,
          (∫ x, (ε / an0) * (η x)^2 *
              (oI k h (g j) x)^2 ∂(volume : Measure E) +
          ∫ x, (M^2 / (4 * (ε / an0))) * (η x)^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E)) from
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
            (fun j _ => nA4 i j))]
    have ad9A : ∀ i : Fin d, ∑ j : Fin d,
          (∫ x, (ε / an0) * (η x)^2 *
              (oI k h (g j) x)^2 ∂(volume : Measure E) +
          ∫ x, (M^2 / (4 * (ε / an0))) * (η x)^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E)) =
        (∑ j : Fin d, ∫ x, (ε / an0) * (η x)^2 *
              (oI k h (g j) x)^2 ∂(volume : Measure E)) +
        an0 * ∫ x, (M^2 / (4 * (ε / an0))) * (η x)^2 *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 ∂(volume : Measure E) := by
      intro i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (∑ i : Fin d, ∑ j : Fin d,
            (∫ x, (ε / an0) * (η x)^2 *
                (oI k h (g j) x)^2 ∂(volume : Measure E) +
            ∫ x, (M^2 / (4 * (ε / an0))) * (η x)^2 *
                (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
                ((g i) x)^2 ∂(volume : Measure E))) =
        ∑ i : Fin d,
          ((∑ j : Fin d, ∫ x, (ε / an0) * (η x)^2 *
                (oI k h (g j) x)^2 ∂(volume : Measure E)) +
          an0 * ∫ x, (M^2 / (4 * (ε / an0))) * (η x)^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E)) from
        Finset.sum_congr rfl (fun i _ => ad9A i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have nBu : an0 * (∑ j : Fin d, ∫ x, (ε / an0) * (η x)^2 *
              (oI k h (g j) x)^2 ∂(volume : Measure E)) =
        ε * ∫ x, (η x)^2 *
            ∑ j : Fin d, (oI k h (g j) x)^2
          ∂(volume : Measure E) := by
      have ad9B : ∀ j : Fin d,
          ∫ x, (ε / an0) * (η x)^2 *
              (oI k h (g j) x)^2 ∂(volume : Measure E) =
          (ε / an0) * ∫ x, (η x)^2 *
              (oI k h (g j) x)^2 ∂(volume : Measure E) := by
        intro j
        rw [show (fun x : E => (ε / an0) * (η x)^2 *
              (oI k h (g j) x)^2) =
            fun x : E => (ε / an0) * ((η x)^2 *
              (oI k h (g j) x)^2) from
            by funext x; ring]
        rw [integral_const_mul]
      rw [show (∑ j : Fin d, ∫ x, (ε / an0) * (η x)^2 *
              (oI k h (g j) x)^2 ∂(volume : Measure E)) =
          ∑ j : Fin d, (ε / an0) * ∫ x, (η x)^2 *
              (oI k h (g j) x)^2 ∂(volume : Measure E) from
          Finset.sum_congr rfl (fun j _ => ad9B j)]
      rw [← Finset.mul_sum]
      have nA5 : ∀ j : Fin d, Integrable (fun x : E =>
          (η x)^2 * (oI k h (g j) x)^2) volume :=
        fun j => ad9z (d := d) aVc hη aLB j k h
      rw [show (∑ j : Fin d, ∫ x, (η x)^2 *
              (oI k h (g j) x)^2 ∂(volume : Measure E)) =
          ∫ x, ∑ j : Fin d, ((η x)^2 *
              (oI k h (g j) x)^2) ∂(volume : Measure E)
          from (integral_finsetSum _ (fun j _ => nA5 j)).symm]
      have e7t : (fun x : E => ∑ j : Fin d, ((η x)^2 *
              (oI k h (g j) x)^2)) =
          fun x : E => (η x)^2 *
              ∑ j : Fin d, (oI k h (g j) x)^2 := by
        funext x; rw [Finset.mul_sum]
      rw [e7t, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hd_pos)]
    rw [nBu]
    have ad9C :
        (∑ i : Fin d, an0 * ∫ x, (M^2 / (4 * (ε / an0))) * (η x)^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E)) =
        an0 * (∑ i : Fin d, ∫ x, (M^2 / (4 * (ε / an0))) * (η x)^2 *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 ∂(volume : Measure E)) :=
      (Finset.mul_sum _ _ _).symm
    rw [ad9C]
    have ad9D : ∀ i : Fin d, ∫ x, (M^2 / (4 * (ε / an0))) * (η x)^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E) =
        (M^2 / (4 * (ε / an0))) * ∫ x, (η x)^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E) := by
      intro i
      rw [show (fun x : E => (M^2 / (4 * (ε / an0))) * (η x)^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2) =
          fun x : E => (M^2 / (4 * (ε / an0))) * ((η x)^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2) from by funext x; ring]
      rw [integral_const_mul]
    rw [show (∑ i : Fin d, ∫ x, (M^2 / (4 * (ε / an0))) * (η x)^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E)) =
        ∑ i : Fin d, (M^2 / (4 * (ε / an0))) * ∫ x, (η x)^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E) from
        Finset.sum_congr rfl (fun i _ => ad9D i)]
    rw [← Finset.mul_sum]
    have ad9E : ∀ i : Fin d, Integrable (fun x : E =>
        (η x)^2 * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2) volume := by
      intro i
      have h := nBt (d := d) aVc hη aLB i 1
      have h_eq : (fun x : E => (1 : ℝ) * (η x)^2 *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2) =
          (fun x : E => (η x)^2 *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2) := by
        funext x; ring
      rw [h_eq] at h; exact h
    rw [show (∑ i : Fin d, ∫ x, (η x)^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E)) =
        ∫ x, ∑ i : Fin d, ((η x)^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2) ∂(volume : Measure E) from
        (integral_finsetSum _ (fun i _ => ad9E i)).symm]
    have e7t : (fun x : E => ∑ i : Fin d, ((η x)^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2)) =
        fun x : E => (η x)^2 *
            ∑ i : Fin d, ((Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2) := by
      funext x; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _; ring
    rw [e7t]
  rw [h_total_eq]
  have sa5 : 0 ≤ M^2 / (4 * (ε / an0)) := by
    refine div_nonneg (sq_nonneg _) (by linarith)
  have ad9F : 1 ≤ an0 := by
    rw [eF8]
    have ad9G : 0 < Fintype.card (Fin d) := Fintype.card_pos
    exact_mod_cast ad9G
  have ad9H :
      ∫ x, (η x)^2 *
        ∑ i : Fin d, (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          ((g i) x)^2 ∂(volume : Measure E) ≤
      ∫ x in Ω', ∑ i : Fin d, ((g i) x)^2
        ∂(volume : Measure E) := by
    have d1L : ∀ x : E,
        (η x)^2 * ∑ i : Fin d, (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          ((g i) x)^2 ≤
        (Set.indicator Ω' (fun y : E => ∑ i : Fin d,
          ((g i) y)^2)) x := by
      intro x
      by_cases hx : x ∈ tsupport η
      · have kBT : x ∈ Ω' :=
          eGc (self_subset_cthickening _ hx)
        rw [Set.indicator_of_mem kBT]
        have eGa : η x ∈ Set.Icc (0 : ℝ) 1 := blX ⟨x, rfl⟩
        have ad9I : (η x)^2 ≤ 1 := by
          have kBR : η x ≤ 1 := eGa.2
          have e7r : 0 ≤ η x := eGa.1
          calc (η x)^2 ≤ (1 : ℝ)^2 := by
                  refine pow_le_pow_left₀ e7r kBR 2
            _ = 1 := one_pow _
        have kBS : 0 ≤ (η x)^2 := sq_nonneg _
        have ad9J : ∀ y : E,
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) y) ≤ 1 := by
          intro y
          by_cases hy : y ∈ tsupport η
          · rw [Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy]; norm_num
        have elB : ∑ i : Fin d, (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ≤
            ∑ i : Fin d, ((g i) x)^2 := by
          refine Finset.sum_le_sum ?_
          intro i _
          have h_le := ad9J x
          have ad9K : 0 ≤ ((g i) x)^2 := sq_nonneg _
          have h_step : (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
                ((g i) x)^2 ≤
              1 * ((g i) x)^2 :=
            mul_le_mul_of_nonneg_right h_le ad9K
          linarith
        have ad9L : 0 ≤ ∑ i : Fin d,
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 := by
          refine Finset.sum_nonneg ?_
          intro i _
          have ad9M : 0 ≤ Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x := by
            by_cases hxx : x ∈ tsupport η
            · rw [Set.indicator_of_mem hxx]; norm_num
            · rw [Set.indicator_of_notMem hxx]
          exact mul_nonneg ad9M (sq_nonneg _)
        calc (η x)^2 * (∑ i : Fin d,
                (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
                  ((g i) x)^2) ≤
            1 * (∑ i : Fin d,
                (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
                  ((g i) x)^2) :=
              mul_le_mul_of_nonneg_right ad9I ad9L
          _ = ∑ i : Fin d,
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
                ((g i) x)^2 := by ring
          _ ≤ ∑ i : Fin d, ((g i) x)^2 := elB
      · have giz : η x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [giz]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, ge_iff_le]
        by_cases kBT : x ∈ Ω'
        · rw [Set.indicator_of_mem kBT]
          exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
        · rw [Set.indicator_of_notMem kBT]
    have nBv : Integrable (fun x : E =>
        (η x)^2 * ∑ i : Fin d, (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          ((g i) x)^2) volume := by
      have ad9N : ∀ i : Fin d, Integrable (fun x : E =>
          (η x)^2 * ((Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2)) volume := by
        intro i
        have h := nBt (d := d) aVc hη aLB i 1
        have h_eq : (fun x : E => (1 : ℝ) * (η x)^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2) =
            (fun x : E => (η x)^2 *
              ((Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2)) := by
          funext x; ring
        rw [h_eq] at h; exact h
      have elv : Integrable (fun x : E => ∑ i : Fin d, (η x)^2 *
            ((Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2)) volume :=
        integrable_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ => ad9N i)
      have h_eq : (fun x : E => ∑ i : Fin d, (η x)^2 *
            ((Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2)) =
          (fun x : E => (η x)^2 * ∑ i : Fin d,
            ((Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2)) := by
        funext x; rw [Finset.mul_sum]
      rw [h_eq] at elv; exact elv
    have giG : ∀ i : Fin d, Integrable (fun x : E => ((g i) x)^2)
        (volume : Measure E) := by
      intro i
      have giH : Integrable
          (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) (volume : Measure E) := by
        have hh' := (aVc i).integrable_norm_rpow
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        have cFF : (2 : ℝ≥0∞).toReal = 2 := by
          show ENNReal.toReal 2 = 2; rfl
        rw [cFF] at hh'
        have heq : (fun x : E => ‖(g i) x‖ ^ (2 : ℝ)) =
            (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) := by
          funext x
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_cast,
            Real.rpow_natCast]
        rw [heq] at hh'
        exact hh'
      have heq2 : (fun x : E => ((g i) x)^2) =
          (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) := by
        funext x
        rw [Real.norm_eq_abs, sq_abs]
      rw [heq2]
      exact giH
    have ad9O : Integrable (fun x : E =>
        ∑ i : Fin d, ((g i) x)^2) (volume : Measure E) :=
      integrable_finsetSum (Finset.univ : Finset (Fin d))
        (fun i _ => giG i)
    have ad9P : IntegrableOn (fun x : E =>
        ∑ i : Fin d, ((g i) x)^2) Ω' (volume : Measure E) :=
      ad9O.integrableOn
    have jau : Integrable (fun y : E =>
        Set.indicator Ω' (fun z : E => ∑ i : Fin d,
          ((g i) z)^2) y) volume :=
      ad9P.integrable_indicator hΩ'.measurableSet
    have eF7 := integral_mono nBv jau d1L
    refine eF7.trans ?_
    rw [show (fun y : E => Set.indicator Ω' (fun z : E => ∑ i : Fin d,
            ((g i) z)^2) y) =
        Set.indicator Ω' (fun z : E => ∑ i : Fin d,
          ((g i) z)^2) from rfl]
    rw [MeasureTheory.integral_indicator hΩ'.measurableSet]
  have d1M :
      an0 * ((M^2 / (4 * (ε / an0))) *
        ∫ x, (η x)^2 *
            ∑ i : Fin d, (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E)) ≤
      C * ∫ x in Ω',
          ∑ i : Fin d, ((g i) x) ^ 2
        ∂(volume : Measure E) := by
    have bpN : an0 * ((M^2 / (4 * (ε / an0))) *
        ∫ x, (η x)^2 *
            ∑ i : Fin d, (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E)) ≤
        an0 * ((M^2 / (4 * (ε / an0))) *
          ∫ x in Ω', ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) := by
      refine mul_le_mul_of_nonneg_left ?_ g3B
      exact mul_le_mul_of_nonneg_left ad9H sa5
    refine bpN.trans ?_
    have nBq : 0 ≤ ∫ x in Ω',
        ∑ i : Fin d, ((g i) x)^2
          ∂(volume : Measure E) := by
      refine integral_nonneg ?_
      intro x
      exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have bVs :
        an0 * ((M^2 / (4 * (ε / an0))) *
          ∫ x in Ω', ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) ≤
        an0^2 * ((M^2 / (4 * (ε / an0))) *
          ∫ x in Ω', ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) := by
      have nA6 :
          0 ≤ (M^2 / (4 * (ε / an0))) *
            ∫ x in Ω', ∑ i : Fin d, ((g i) x)^2
              ∂(volume : Measure E) :=
        mul_nonneg sa5 nBq
      have nBp : an0 ≤ an0^2 := by
        have h := ad9F
        nlinarith
      exact mul_le_mul_of_nonneg_right nBp nA6
    refine bVs.trans ?_
    have g3D : C = an0^2 * (M^2 / (4 * (ε / an0))) := by
      rw [hC_def]; ring
    rw [show an0^2 * ((M^2 / (4 * (ε / an0))) *
        ∫ x in Ω', ∑ i : Fin d, ((g i) x)^2
          ∂(volume : Measure E)) =
      (an0^2 * (M^2 / (4 * (ε / an0)))) *
        ∫ x in Ω', ∑ i : Fin d, ((g i) x)^2
          ∂(volume : Measure E) from by ring]
    rw [← g3D]
  linarith
end Poincare.Analysis.Sobolev.bR5
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.aOi
open Poincare.Analysis.Sobolev.eF5
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
namespace Poincare.Analysis.Sobolev.bR5
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem ad8U
    {Ω : Set E} (B : apg d Ω)
    (u : E → ℝ) (g : Fin d → E → ℝ)
    {η : E → ℝ} (blX : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (cNy : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    (i j k : Fin d)
    {Ω' : Set E} {M : ℝ} (aRD : 0 ≤ M)
    (h_M : ∀ i j : Fin d, ∀ x ∈ closure Ω',
      |(fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single k 1)| ≤ M)
    {h : ℝ}
    (bxe : Metric.cthickening |h| (tsupport η) ⊆ Ω') (x : E) :
    |2 * oI k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) *
        oI k h u x| ≤
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2 +
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (oI k h u x)^2 := by
  classical
  by_cases hx : x ∈ tsupport η
  · have saX : |oI k h (fun y => B.a y i j) x| ≤ M := by
      have hCD : Qc ℝ 1 (fun y : E => B.a y i j) :=
        (B.i94 i j).of_le (by norm_cast)
      exact saJ (d := d) hCD k h
        (h_M i j) ((saK (d := d) η bxe (le_refl _) hx).trans
          subset_closure)
    have nAY : |(fderiv ℝ η x) (EuclideanSpace.single j 1)| ≤ N := by
      have dLj :
          ‖(EuclideanSpace.single j (1 : ℝ) : E)‖ = 1 := by simp
      have h_apply :
          ‖(fderiv ℝ η x) (EuclideanSpace.single j 1)‖ ≤
            ‖fderiv ℝ η x‖ * ‖(EuclideanSpace.single j (1 : ℝ) : E)‖ :=
        (fderiv ℝ η x).le_opNorm _
      rw [dLj, mul_one] at h_apply
      have h2 := h_apply.trans (cNy x)
      rw [Real.norm_eq_abs] at h2
      exact h2
    have eGa : η x ∈ Set.Icc (0 : ℝ) 1 := blX ⟨x, rfl⟩
    have e7r : 0 ≤ η x := eGa.1
    have kBR : η x ≤ 1 := eGa.2
    have elz : 0 ≤ N := le_trans (norm_nonneg _) (cNy x)
    have cXF :
        |2 * oI k h (fun y => B.a y i j) x * (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            ((g i) x) *
            oI k h u x| =
          2 * |oI k h (fun y => B.a y i j) x| * (η x) *
            |(fderiv ℝ η x) (EuclideanSpace.single j 1)| *
            |(g i) x| *
            |oI k h u x| := by
      rw [show (2 * oI k h (fun y => B.a y i j) x * (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            ((g i) x) *
            oI k h u x) =
          2 * (oI k h (fun y => B.a y i j) x *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            ((g i) x) *
            oI k h u x * η x) from by ring]
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      rw [abs_of_nonneg e7r]
      ring
    rw [cXF]
    have bpN :
        2 * |oI k h (fun y => B.a y i j) x| * (η x) *
            |(fderiv ℝ η x) (EuclideanSpace.single j 1)| *
            |(g i) x| *
            |oI k h u x| ≤
          2 * M * (η x) * N *
            |(g i) x| *
            |oI k h u x| := by
      have ad8V :
          2 * |oI k h (fun y => B.a y i j) x| ≤ 2 * M := by
        linarith
      have ad8W :
          2 * |oI k h (fun y => B.a y i j) x| * (η x) ≤ 2 * M * (η x) :=
        mul_le_mul_of_nonneg_right ad8V e7r
      have ad8X :
          2 * |oI k h (fun y => B.a y i j) x| * (η x) *
              |(fderiv ℝ η x) (EuclideanSpace.single j 1)| ≤
            2 * M * (η x) * N := by
        have saY : 0 ≤ 2 * M * (η x) :=
          mul_nonneg (mul_nonneg (by linarith) aRD) e7r
        calc 2 * |oI k h (fun y => B.a y i j) x| * (η x) *
              |(fderiv ℝ η x) (EuclideanSpace.single j 1)| ≤
            2 * M * (η x) *
              |(fderiv ℝ η x) (EuclideanSpace.single j 1)| := by
              exact mul_le_mul_of_nonneg_right ad8W (abs_nonneg _)
          _ ≤ 2 * M * (η x) * N :=
              mul_le_mul_of_nonneg_left nAY saY
      have saY : 0 ≤ 2 * M * (η x) * N :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) aRD) e7r) elz
      have ad8Y : 2 * |oI k h (fun y => B.a y i j) x| * (η x) *
              |(fderiv ℝ η x) (EuclideanSpace.single j 1)| *
              |(g i) x| ≤
            2 * M * (η x) * N *
              |(g i) x| :=
        mul_le_mul_of_nonneg_right ad8X (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right ad8Y (abs_nonneg _)
    refine bpN.trans ?_
    have ad8Z : 2 *
        |(g i) x| *
        |oI k h u x| ≤
        ((g i) x)^2 + (oI k h u x)^2 := by
      have ad80 : 0 ≤ (|(g i) x| - |oI k h u x|)^2 := sq_nonneg _
      have ad81 : |(g i) x|^2 = ((g i) x)^2 := sq_abs _
      have ad82 : |oI k h u x|^2 = (oI k h u x)^2 := sq_abs _
      nlinarith [ad80, ad81, ad82]
    have ad83 : 0 ≤ M * (η x) * N :=
      mul_nonneg (mul_nonneg aRD e7r) elz
    have bVs :
        2 * M * (η x) * N *
          |(g i) x| *
          |oI k h u x| ≤
        M * (η x) * N *
          (((g i) x)^2 + (oI k h u x)^2) := by
      have h_eq : 2 * M * (η x) * N *
          |(g i) x| *
          |oI k h u x| =
          M * (η x) * N *
          (2 * |(g i) x| *
            |oI k h u x|) := by ring
      rw [h_eq]
      exact mul_le_mul_of_nonneg_left ad8Z ad83
    refine bVs.trans ?_
    have i92 :
        M * (η x) * N *
          (((g i) x)^2 + (oI k h u x)^2) ≤
        M * N *
          (((g i) x)^2 + (oI k h u x)^2) := by
      have ad84 : M * (η x) * N ≤ M * 1 * N := by
        refine mul_le_mul_of_nonneg_right ?_ elz
        exact mul_le_mul_of_nonneg_left kBR aRD
      have ad85 : M * 1 * N = M * N := by ring
      have ad86 : 0 ≤ ((g i) x)^2 +
          (oI k h u x)^2 := by
        exact add_nonneg (sq_nonneg _) (sq_nonneg _)
      calc M * (η x) * N *
              (((g i) x)^2 + (oI k h u x)^2) ≤
          M * 1 * N *
            (((g i) x)^2 + (oI k h u x)^2) :=
            mul_le_mul_of_nonneg_right ad84 ad86
        _ = M * N *
            (((g i) x)^2 + (oI k h u x)^2) := by
            rw [ad85]
    refine i92.trans ?_
    have dwm : Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x = 1 := by
      rw [Set.indicator_of_mem hx]
    rw [dwm]
    ring_nf
    rfl
  · have giz : η x = 0 := image_eq_zero_of_notMem_tsupport hx
    have dwm : Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x = 0 :=
      Set.indicator_of_notMem hx _
    have giD : 2 * oI k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) *
        oI k h u x = 0 := by
      rw [giz]; ring
    rw [giD, abs_zero, dwm]
    have h_t1 : M * N * 0 *
        ((g i) x)^2 = 0 := by ring
    have h_t2 : M * N * 0 * (oI k h u x)^2 = 0 := by ring
    linarith
private lemma ad87
    {Ω : Set E} (B : apg d Ω)
    (i j k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    Qe (fun x : E =>
      Poincare.Analysis.Sobolev.oI k h
        (fun y : E => B.a y i j) x) :=
  saH (d := d) (B.i94 i j) k hh
private lemma ad88
    {Ω : Set E} (B : apg d Ω)
    {u : E → ℝ} (a9J : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qc ℝ (⊤ : ℕ∞) η) (aLB : Qa η)
    (i j k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    Integrable (fun x : E =>
      2 * oI k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) *
        oI k h u x) volume := by
  classical
  have nBn : Qe (Poincare.Analysis.Sobolev.oI k h
      (fun y : E => B.a y i j)) :=
    ad87 (d := d) B i j k hh
  have eGb : ContDiff ℝ 1 η := hη.of_le (by norm_cast)
  have nA3 : Qe
      (fun x : E => (fderiv ℝ η x) (EuclideanSpace.single j 1)) :=
    ((eGb.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  set f₃ : E → ℝ := fun x =>
    2 * Poincare.Analysis.Sobolev.oI k h
      (fun y : E => B.a y i j) x * (η x) *
      ((fderiv ℝ η x) (EuclideanSpace.single j 1)) with ad89
  have saZ : Qe f₃ :=
    ((continuous_const.mul nBn).mul hη.continuous).mul nA3
  have ad9a : Qa f₃ := by
    have bpN : Qa (fun x : E =>
        2 * Poincare.Analysis.Sobolev.oI k h
          (fun y : E => B.a y i j) x * (η x)) := by
      exact aLB.mul_left
    exact bpN.mul_right
  obtain ⟨M, aRD, hM⟩ :=
    di5 saZ ad9a
  have i99 : MemLp (oI k h u) 2 (volume : Measure E) :=
    b35 k h a9J
  have ad9b : MemLp (fun x => f₃ x * (g i) x) 2
      (volume : Measure E) :=
    fAW saZ.aestronglyMeasurable hM (aVc i)
  have jaa :
      (fun x : E =>
        2 * Poincare.Analysis.Sobolev.oI k h
          (fun y : E => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((g i) x) *
          Poincare.Analysis.Sobolev.oI k h u x) =
      (fun x => f₃ x * (g i) x) *
        (Poincare.Analysis.Sobolev.oI k h u) := by
    funext x
    change 2 * Poincare.Analysis.Sobolev.oI k h
        (fun y : E => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) *
        Poincare.Analysis.Sobolev.oI k h u x =
      (f₃ x * (g i) x) *
        Poincare.Analysis.Sobolev.oI k h u x
    simp only [ad89]
  rw [jaa]
  exact MemLp.integrable_mul (p := 2) (q := 2) ad9b i99
omit [NeZero d] in
private lemma ad9c
    {g : Fin d → E → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure E))
    (η : E → ℝ)
    (i : Fin d) (c : ℝ) :
    Integrable (fun x : E => c *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2)
      (volume : Measure E) := by
  classical
  have jah : Qj (tsupport η) :=
    isClosed_tsupport η |>.measurableSet
  have giG : Integrable (fun x : E => ((g i) x)^2)
      (volume : Measure E) := by
    have giH : Integrable
        (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) (volume : Measure E) := by
      have hh := (aVc i).integrable_norm_rpow
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      have cFF : (2 : ℝ≥0∞).toReal = 2 := by
        show ENNReal.toReal 2 = 2; rfl
      rw [cFF] at hh
      have heq : (fun x : E => ‖(g i) x‖ ^ (2 : ℝ)) =
          (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) := by
        funext x
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_cast,
          Real.rpow_natCast]
      rw [heq] at hh
      exact hh
    have heq2 : (fun x : E => ((g i) x)^2) =
        (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) := by
      funext x
      rw [Real.norm_eq_abs, sq_abs]
    rw [heq2]
    exact giH
  have cXE : AEStronglyMeasurable
      (fun x : E => c *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2) (volume : Measure E) := by
    have jai :
        AEStronglyMeasurable (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)))
          (volume : Measure E) := by
      refine (aestronglyMeasurable_indicator_iff jah).mpr ?_
      exact aestronglyMeasurable_const
    have jar : AEStronglyMeasurable (g i) (volume : Measure E) :=
      (aVc i).aestronglyMeasurable
    have ad9d : AEStronglyMeasurable
        (fun x : E => ((g i) x)^2) (volume : Measure E) :=
      jar.pow 2
    exact ((aestronglyMeasurable_const.mul jai).mul ad9d)
  refine (giG.const_mul |c|).mono' cXE ?_
  refine Filter.Eventually.of_forall ?_
  intro x
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ tsupport η
  · rw [Set.indicator_of_mem hx, mul_one]
    have giI : 0 ≤ ((g i) x)^2 := sq_nonneg _
    rw [abs_mul, abs_of_nonneg giI]
  · rw [Set.indicator_of_notMem hx, mul_zero, zero_mul]
    rw [abs_zero]
    have giI : 0 ≤ ((g i) x)^2 := sq_nonneg _
    refine mul_nonneg (abs_nonneg _) giI
omit [NeZero d] in
private lemma ad9e
    {g : Fin d → E → ℝ} (η : E → ℝ) (i : Fin d) (c : ℝ) :
    ∫ x, c * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2 ∂(volume : Measure E) =
      c * ∫ x in tsupport η, ((g i) x)^2 ∂(volume : Measure E) := by
  have h_eq : (fun x : E => c *
      (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
      ((g i) x)^2) =
      (fun x : E => c * ((Set.indicator (tsupport η)
        (fun _ : E => (1 : ℝ)) x) * ((g i) x)^2)) := by
    funext x; ring
  rw [h_eq, integral_const_mul]
  congr 1
  rw [show (fun x : E => (Set.indicator (tsupport η)
        (fun _ : E => (1 : ℝ)) x) * ((g i) x)^2) =
      (fun x : E => Set.indicator (tsupport η)
        (fun y : E => ((g i) y)^2) x) from by
    funext x
    by_cases hx : x ∈ tsupport η
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ring]
  rw [MeasureTheory.integral_indicator (isClosed_tsupport η).measurableSet]
theorem ad6k
    {Ω : Set E} (B : apg d Ω)
    {u : E → ℝ}
    (a9J : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qc ℝ (⊤ : ℕ∞) η) (aLB : Qa η)
    (blX : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (cNy : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E}
    (a1c : Qk (closure Ω'))
    {R₀ : ℝ}
    (bxe : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (cNz : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η, (oI k h u x)^2 ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E)) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      |- ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
            (Poincare.Analysis.Sobolev.oI k h
              (fun y : E => B.a y i j)) x *
            (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            ((g i) x) *
            Poincare.Analysis.Sobolev.oI k h u x
          ∂(volume : Measure E)| ≤
        (2 * (Classical.choose
              (apg.dLh
                (d := d) B k a1c))
            * N * (Fintype.card (Fin d) : ℝ)^2) * ∫ x in Ω',
            ∑ i : Fin d, ((g i) x) ^ 2
          ∂(volume : Measure E) := by
  classical
  set M : ℝ := Classical.choose
    (apg.dLh (d := d) B k a1c)
    with hM_eq
  have aRD : 0 ≤ M :=
    (Classical.choose_spec
      (apg.dLh
        (d := d) B k a1c)).1
  have h_M : ∀ i j : Fin d, ∀ x ∈ closure Ω',
      |(fderiv ℝ (fun x : E => B.a x i j) x) (EuclideanSpace.single k 1)| ≤ M :=
    (Classical.choose_spec
      (apg.dLh
        (d := d) B k a1c)).2
  set an0 : ℝ := (Fintype.card (Fin d) : ℝ) with eF8
  have hd_pos : 0 < an0 := by
    rw [eF8]; exact_mod_cast Fintype.card_pos
  have afGy : 1 ≤ an0 := by
    rw [eF8]; exact_mod_cast Fintype.card_pos
  have g3B : 0 ≤ an0 := hd_pos.le
  set C : ℝ := 2 * M * N * an0^2 with hC_def
  have cxH : 0 ≤ C := by
    rw [hC_def]
    refine mul_nonneg ?_ (sq_nonneg _)
    refine mul_nonneg ?_ hN
    exact mul_nonneg (by linarith) aRD
  intro h hh aS8
  have eGc : Metric.cthickening |h| (tsupport η) ⊆ Ω' := bxe aS8
  have jaj := fun (i j : Fin d) (x : E) =>
    ad8U (d := d) B u g blX cNy i
      j k aRD h_M
      eGc x
  set S : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
        oI k h (fun y : E => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) *
        oI k h u x
      ∂(volume : Measure E) with g3C
  rw [abs_neg]
  have jak : |S| ≤
      ∑ i : Fin d, ∑ j : Fin d, |∫ x, 2 *
          oI k h (fun y : E => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((g i) x) *
          oI k h u x ∂(volume : Measure E)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
  refine jak.trans ?_
  have jal : ∀ i j : Fin d, Integrable (fun x : E =>
      2 * oI k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) *
        oI k h u x) volume :=
    fun i j => ad88 (d := d) B a9J aVc hη aLB
      i j k hh
  have sa0 : ∀ i : Fin d, Integrable (fun x : E =>
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2) volume :=
    fun i => ad9c (d := d) aVc η i (M * N)
  have sa1 : Integrable (fun x : E =>
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (oI k h u x)^2) volume :=
    saN (d := d) a9J aLB k h (M * N)
  have jan : ∀ i j : Fin d, Integrable (fun x : E =>
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2 +
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (oI k h u x)^2) volume :=
    fun i j => (sa0 i).add sa1
  have jao : ∀ i j : Fin d,
      |∫ x, 2 * oI k h (fun y => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((g i) x) *
          oI k h u x ∂(volume : Measure E)| ≤
      ∫ x, (M * N *
          (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          ((g i) x)^2 +
        M * N *
          (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          (oI k h u x)^2) ∂(volume : Measure E) := by
    intro i j
    have dLk := abs_integral_le_integral_abs (μ := (volume : Measure E))
      (f := fun x : E => 2 * oI k h (fun y => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((g i) x) *
          oI k h u x)
    refine dLk.trans ?_
    refine integral_mono_ae ((jal i j).abs) (jan i j) ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    exact jaj i j x
  have jap :
      ∑ i : Fin d, ∑ j : Fin d, |∫ x, 2 *
          oI k h (fun y => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((g i) x) *
          oI k h u x ∂(volume : Measure E)| ≤
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ x, (M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 +
          M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (oI k h u x)^2) ∂(volume : Measure E) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => jao i j))
  refine jap.trans ?_
  have ad9f :
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ x, (M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 +
          M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (oI k h u x)^2) ∂(volume : Measure E) ≤
      C * ∫ x in Ω',
          ∑ i : Fin d, ((g i) x) ^ 2
        ∂(volume : Measure E) := by
    have ad9g : ∀ i j : Fin d,
        ∫ x, (M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 +
          M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (oI k h u x)^2) ∂(volume : Measure E) =
        ∫ x, M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 ∂(volume : Measure E) +
        ∫ x, M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (oI k h u x)^2 ∂(volume : Measure E) := by
      intro i j
      rw [integral_add (sa0 i) sa1]
    have ad9h : ∀ i : Fin d,
        ∫ x, M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 ∂(volume : Measure E) =
        M * N * ∫ x in tsupport η,
          ((g i) x)^2 ∂(volume : Measure E) := by
      intro i
      exact ad9e (d := d) η i (M * N)
    have ad9i :
        ∫ x, M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (oI k h u x)^2 ∂(volume : Measure E) =
        M * N * ∫ x in tsupport η,
          (oI k h u x)^2 ∂(volume : Measure E) :=
      saO (d := d) k h η (M * N) (u := u)
    rw [show (∑ i : Fin d, ∑ j : Fin d, ∫ x, (M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 +
          M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (oI k h u x)^2) ∂(volume : Measure E)) =
        ∑ i : Fin d, ∑ j : Fin d,
          (∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E) +
          ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (oI k h u x)^2 ∂(volume : Measure E)) from
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ad9g i j))]
    rw [show (∑ i : Fin d, ∑ j : Fin d,
          (∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E) +
          ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (oI k h u x)^2 ∂(volume : Measure E))) =
        ∑ i : Fin d, (∑ j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E)) +
        ∑ i : Fin d, (∑ j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (oI k h u x)^2 ∂(volume : Measure E)) from by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.sum_add_distrib]]
    have bpN : (∑ i : Fin d, (∑ _j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E))) =
        an0 * ∑ i : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E) := by
      rw [show (∑ i : Fin d, (∑ _j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E))) =
          ∑ i : Fin d, an0 * ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E) from
            Finset.sum_congr rfl (fun i _ => by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])]
      rw [← Finset.mul_sum]
    have bVs : (∑ _i : Fin d, (∑ _j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (oI k h u x)^2 ∂(volume : Measure E))) =
        an0^2 * ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (oI k h u x)^2 ∂(volume : Measure E) := by
      have h_inner : ∀ _i : Fin d, (∑ _j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (oI k h u x)^2 ∂(volume : Measure E)) =
            an0 * ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (oI k h u x)^2 ∂(volume : Measure E) := by
        intro _i
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [show (∑ _i : Fin d, (∑ _j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (oI k h u x)^2 ∂(volume : Measure E))) =
          ∑ _i : Fin d, an0 * ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (oI k h u x)^2 ∂(volume : Measure E) from
            Finset.sum_congr rfl (fun i _ => h_inner i)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, ← eF8]
      ring
    rw [bpN, bVs]
    rw [show (∑ i : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E)) =
        ∑ i : Fin d, M * N * ∫ x in tsupport η,
          ((g i) x)^2 ∂(volume : Measure E) from
        Finset.sum_congr rfl (fun i _ => ad9h i)]
    rw [ad9i]
    have nBo : 0 ≤ M * N := mul_nonneg aRD hN
    have nBp : an0 ≤ an0^2 := by nlinarith
    have nBq : 0 ≤ ∫ x in Ω',
        ∑ i : Fin d, ((g i) x)^2
          ∂(volume : Measure E) :=
      integral_nonneg (fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _))
    have giG : ∀ i : Fin d, Integrable (fun x : E => ((g i) x)^2)
        (volume : Measure E) := by
      intro i
      have giH : Integrable
          (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) (volume : Measure E) := by
        have hh' := (aVc i).integrable_norm_rpow
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        have cFF : (2 : ℝ≥0∞).toReal = 2 := by
          show ENNReal.toReal 2 = 2; rfl
        rw [cFF] at hh'
        have heq : (fun x : E => ‖(g i) x‖ ^ (2 : ℝ)) =
            (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) := by
          funext x
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_cast,
            Real.rpow_natCast]
        rw [heq] at hh'
        exact hh'
      have heq2 : (fun x : E => ((g i) x)^2) =
          (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) := by
        funext x
        rw [Real.norm_eq_abs, sq_abs]
      rw [heq2]
      exact giH
    have kBQ : ∀ i : Fin d, IntegrableOn
        (fun x : E => ((g i) x)^2) Ω' (volume : Measure E) :=
      fun i => (giG i).integrableOn
    have ad9j : tsupport η ⊆ Ω' :=
      fun x hx => eGc (self_subset_cthickening _ hx)
    have ad9k : ∀ i : Fin d,
        ∫ x in tsupport η, ((g i) x)^2 ∂(volume : Measure E) ≤
        ∫ x in Ω', ((g i) x)^2 ∂(volume : Measure E) := by
      intro i
      refine setIntegral_mono_set (kBQ i) ?_ ?_
      · exact Filter.Eventually.of_forall (fun x => sq_nonneg _)
      · exact Filter.Eventually.of_forall ad9j
    have ad9l :
        ∑ i : Fin d, ∫ x in tsupport η,
          ((g i) x)^2 ∂(volume : Measure E) ≤
        ∫ x in Ω',
          ∑ i : Fin d, ((g i) x)^2 ∂(volume : Measure E) := by
      have nBr :
          ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E) =
          ∑ i : Fin d, ∫ x in Ω',
              ((g i) x)^2 ∂(volume : Measure E) := by
        exact integral_finsetSum (Finset.univ : Finset (Fin d))
          (fun i _ => kBQ i)
      rw [nBr]
      exact Finset.sum_le_sum (fun i _ => ad9k i)
    have giE :
        ∫ x in tsupport η, (oI k h u x)^2 ∂(volume : Measure E) ≤
        ∫ x in Ω',
          ∑ i : Fin d, ((g i) x)^2 ∂(volume : Measure E) :=
      cNz hh aS8
    have afGz :
        an0 * ∑ i : Fin d, M * N *
            ∫ x in tsupport η,
              ((g i) x)^2 ∂(volume : Measure E) ≤
        an0^2 * (M * N * ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) := by
      rw [show (an0 * ∑ i : Fin d, M * N *
            ∫ x in tsupport η,
              ((g i) x)^2 ∂(volume : Measure E)) =
          (an0 * (M * N)) * (∑ i : Fin d, ∫ x in tsupport η,
              ((g i) x)^2 ∂(volume : Measure E)) from by
        rw [← Finset.mul_sum]; ring]
      have nBi : (an0 * (M * N)) * (∑ i : Fin d, ∫ x in tsupport η,
              ((g i) x)^2 ∂(volume : Measure E)) ≤
          (an0 * (M * N)) * (∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) := by
        refine mul_le_mul_of_nonneg_left ad9l ?_
        exact mul_nonneg g3B nBo
      refine nBi.trans ?_
      rw [show an0^2 * (M * N * ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) =
          (an0^2 * (M * N)) * (∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) from by ring]
      refine mul_le_mul_of_nonneg_right ?_ nBq
      exact mul_le_mul_of_nonneg_right nBp nBo
    have afGA :
        an0^2 * (M * N * ∫ x in tsupport η, (oI k h u x)^2 ∂(volume : Measure E)) ≤
        an0^2 * (M * N * ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left giE nBo
    have elB : an0 * ∑ i : Fin d, M * N *
            ∫ x in tsupport η,
              ((g i) x)^2 ∂(volume : Measure E) +
        an0^2 * (M * N * ∫ x in tsupport η, (oI k h u x)^2 ∂(volume : Measure E)) ≤
        2 * (an0^2 * (M * N * ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E))) := by linarith
    refine elB.trans ?_
    have g3D : C = 2 * an0^2 * M * N := by
      rw [hC_def]; ring
    rw [show 2 * (an0^2 * (M * N * ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E))) =
        (2 * an0^2 * M * N) *
          ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E) from by ring]
    rw [← g3D]
  exact ad9f
end Poincare.Analysis.Sobolev.bR5
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.aOi
open Poincare.Analysis.Sobolev.eF5
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
namespace Poincare.Analysis.Sobolev.bR5
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private lemma ad7V (a b ε : ℝ) (hε : 0 < ε) :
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
private lemma ad7W
    {u : E → ℝ} (a9J : MemLp u 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qc ℝ (⊤ : ℕ∞) η) (aLB : Qa η)
    (k : Fin d) (h : ℝ) :
    MemLp (Poincare.Analysis.Sobolev.beM.bpM
        k h η u) 2 (volume : Measure E) := by
  classical
  set saP : E → ℝ := fun y : E => (η y) ^ 2 *
    Poincare.Analysis.Sobolev.oI k h u y with afGs
  have b36 : Qe (fun x : E => (η x) ^ 2) := hη.continuous.pow 2
  have dwn : Qa (fun x : E => (η x) ^ 2) := by
    have heq : (fun y : E => η y ^ 2) = (fun y : E => η y * η y) := by
      funext y; ring
    rw [heq]; exact aLB.mul_right
  obtain ⟨Mη, afGu, hMη⟩ :=
    di5 b36 dwn
  have ad7Y : MemLp (Poincare.Analysis.Sobolev.oI k h u) 2
      (volume : Measure E) := b35 k h a9J
  have ad7Z : MemLp saP 2 (volume : Measure E) :=
    fAW b36.aestronglyMeasurable hMη ad7Y
  have giB : Poincare.Analysis.Sobolev.beM.bpM
      k h η u =
      Poincare.Analysis.Sobolev.oI k (-h) saP := rfl
  rw [giB]
  exact b35 k (-h) ad7Z
omit [NeZero d] in
private lemma ad70
    {u : E → ℝ} (a9J : MemLp u 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qc ℝ (⊤ : ℕ∞) η)
    (k : Fin d) (h : ℝ) :
    AEStronglyMeasurable
      (Poincare.Analysis.Sobolev.beM.bpM
        k h η u) (volume : Measure E) := by
  have b36 : Qe (fun x : E => (η x) ^ 2) := hη.continuous.pow 2
  have ad71 : AEStronglyMeasurable
      (Poincare.Analysis.Sobolev.oI k h u)
      (volume : Measure E) :=
    elw (d := d) k h a9J.aestronglyMeasurable
  have jar : AEStronglyMeasurable
      (fun y : E => (η y) ^ 2 *
        Poincare.Analysis.Sobolev.oI k h u y)
      (volume : Measure E) :=
    b36.aestronglyMeasurable.mul ad71
  exact elw (d := d) k (-h) jar
theorem ad6l
    {Ω : Set E} (B : apg d Ω)
    {u : E → ℝ}
    (a9J : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qc ℝ (⊤ : ℕ∞) η) (aLB : Qa η)
    {N : ℝ}
    {Ω' : Set E} (hΩ' : IsOpen Ω') (d1K : closure Ω' ⊆ Ω)
    (a1c : Qk (closure Ω'))
    {R₀ : ℝ}
    (bxe : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d) (ε : ℝ) (hε : 0 < ε)
    (eF6 : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (Poincare.Analysis.Sobolev.beM.bpM
          k h η u x) ^ 2 ∂(volume : Measure E) ≤
        8 * N ^ 2 *
          ∫ x in tsupport η, (Poincare.Analysis.Sobolev.oI k h u x) ^ 2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x) ^ 2 *
            (Poincare.Analysis.Sobolev.oI k h (g k) x) ^ 2
          ∂(volume : Measure E))
    (cNz : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η, (Poincare.Analysis.Sobolev.oI k h u x) ^ 2
          ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E)) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      |∫ x in Ω, B.c x * u x *
          Poincare.Analysis.Sobolev.beM.bpM
            k h η u x ∂(volume : Measure E)| ≤
        ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, Poincare.Analysis.Sobolev.oI k h (g i) x ^ 2
          ∂(volume : Measure E) +
        (max (4 * ε * N ^ 2)
            ((Classical.choose
                (apg.fAS
                  (d := d) B a1c)) ^ 2 / (2 * ε)))
          * (∫ x in Ω',
              ∑ i : Fin d, ((g i) x) ^ 2
            ∂(volume : Measure E) +
          ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E)) := by
  classical
  set Mc : ℝ := Classical.choose
    (apg.fAS (d := d) B a1c)
    with ad6u
  have sau : 0 ≤ Mc :=
    (Classical.choose_spec
      (apg.fAS (d := d) B a1c)).1
  have saQ : ∀ x ∈ closure Ω', |B.c x| ≤ Mc :=
    (Classical.choose_spec
      (apg.fAS (d := d) B a1c)).2
  set C : ℝ := max (4 * ε * N ^ 2) (Mc^2 / (2 * ε)) with hC_def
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
    (beM.giC
      (d := d) η u k h).trans eGc
  have ad73 : tsupport azC ⊆ Ω := fun x hx =>
    d1K (subset_closure (jas hx))
  have saR : Qe B.c := B.saC
  have ad74 : AEStronglyMeasurable azC (volume : Measure E) :=
    ad70 (d := d) a9J hη k h
  have saS : MemLp azC 2 (volume : Measure E) :=
    ad7W (d := d) a9J hη aLB k h
  have nA7 : ∀ x ∉ Ω, azC x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hy => hx (ad73 hy))
  have g3E : ∀ x ∉ Ω', azC x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hy => hx (jas hy))
  have ad75 : Integrable (fun x : E => u x * azC x) (volume : Measure E) :=
    MemLp.integrable_mul (p := 2) (q := 2) a9J saS
  have ad76 :
      ∀ x : E, |B.c x * u x * azC x| ≤ Mc * |u x * azC x| := by
    intro x
    by_cases hx : x ∈ Ω'
    · have ad77 : x ∈ closure Ω' := subset_closure hx
      have nA8 : |B.c x| ≤ Mc := saQ x ad77
      have ad78 : 0 ≤ |u x * azC x| := abs_nonneg _
      calc |B.c x * u x * azC x|
          = |B.c x| * |u x * azC x| := by
            rw [show B.c x * u x * azC x = B.c x * (u x * azC x) from by ring,
              abs_mul]
        _ ≤ Mc * |u x * azC x| :=
              mul_le_mul_of_nonneg_right nA8 ad78
    · have ad79 : azC x = 0 := g3E x hx
      have giD : B.c x * u x * azC x = 0 := by rw [ad79]; ring
      rw [giD, abs_zero]
      have ad8a : 0 ≤ Mc * |u x * azC x| :=
        mul_nonneg sau (abs_nonneg _)
      exact ad8a
  have ad8b : AEStronglyMeasurable (fun x : E => B.c x * u x * azC x)
      (volume : Measure E) := by
    have h1 : AEStronglyMeasurable B.c (volume : Measure E) :=
      saR.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x : E => B.c x * u x) (volume : Measure E) :=
      h1.mul a9J.aestronglyMeasurable
    exact h2.mul ad74
  have ad8c : Integrable (fun x : E => B.c x * u x * azC x)
      (volume : Measure E) := by
    have ad8d : Integrable (fun x : E => |u x * azC x|)
        (volume : Measure E) := ad75.abs
    refine (ad8d.const_mul Mc).mono' ad8b ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    rw [Real.norm_eq_abs]
    exact ad76 x
  have nA9 : ∫ x in Ω, B.c x * u x * azC x ∂(volume : Measure E) =
      ∫ x, B.c x * u x * azC x ∂(volume : Measure E) := by
    have h_eq_zero : ∀ x, x ∉ Ω → B.c x * u x * azC x = 0 := by
      intro x hx
      rw [nA7 x hx]; ring
    exact setIntegral_eq_integral_of_forall_compl_eq_zero h_eq_zero
  rw [nA9]
  have kBQ : ∫ x, B.c x * u x * azC x ∂(volume : Measure E) =
      ∫ x in Ω', B.c x * u x * azC x ∂(volume : Measure E) := by
    have h_eq_zero : ∀ x, x ∉ Ω' → B.c x * u x * azC x = 0 := by
      intro x hx
      rw [g3E x hx]; ring
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero h_eq_zero).symm
  rw [kBQ]
  have ad8e : ∀ x : E,
      |B.c x * u x * azC x| ≤ (ε/2) * (azC x) ^ 2 + (1/(2*ε)) * (B.c x * u x) ^ 2 := by
    intro x
    have h_y := ad7V (azC x) (B.c x * u x) ε hε
    have nBa : |B.c x * u x * azC x| = |azC x| * |B.c x * u x| := by
      rw [show (B.c x * u x * azC x) = azC x * (B.c x * u x) from by ring,
        abs_mul]
    rw [nBa]
    have jat : (1 / ε) * (B.c x * u x) ^ 2 = 2 * ((1 / (2 * ε)) * (B.c x * u x) ^ 2) := by
      have ad8f : ε ≠ 0 := ne_of_gt hε
      field_simp
    have nBb : ε * (azC x) ^ 2 = 2 * ((ε / 2) * (azC x) ^ 2) := by ring
    linarith [h_y, jat, nBb]
  have ad8g : Integrable (fun x : E => (azC x) ^ 2)
      (volume : Measure E) := saS.integrable_sq
  have g3F : IntegrableOn (fun x : E => (azC x) ^ 2) Ω' volume :=
    ad8g.integrableOn
  have saT : IntegrableOn (fun x : E => (u x) ^ 2) Ω' volume := by
    have ad8h : Integrable (fun x : E => (u x) ^ 2) (volume : Measure E) :=
      a9J.integrable_sq
    exact ad8h.integrableOn
  have saU : ∀ x ∈ Ω', (B.c x * u x) ^ 2 ≤ Mc^2 * (u x) ^ 2 := by
    intro x hx
    have ad8i : x ∈ closure Ω' := subset_closure hx
    have nA8 : |B.c x| ≤ Mc := saQ x ad8i
    have ad8j : (B.c x) ^ 2 ≤ Mc^2 := by
      rw [← sq_abs (B.c x)]; exact pow_le_pow_left₀ (abs_nonneg _) nA8 2
    have ad8k : 0 ≤ (u x) ^ 2 := sq_nonneg _
    calc (B.c x * u x) ^ 2 = (B.c x) ^ 2 * (u x) ^ 2 := by ring
      _ ≤ Mc^2 * (u x) ^ 2 := mul_le_mul_of_nonneg_right ad8j ad8k
  have nBc : IntegrableOn (fun x : E => (B.c x * u x) ^ 2) Ω' volume := by
    have ad8l : AEStronglyMeasurable
        (fun x : E => (B.c x * u x) ^ 2) ((volume : Measure E).restrict Ω') :=
      ((saR.aestronglyMeasurable.mul a9J.aestronglyMeasurable).pow 2).restrict
    have i98 : IntegrableOn (fun x : E => Mc^2 * (u x) ^ 2) Ω' volume :=
      saT.const_mul (Mc^2)
    refine ⟨ad8l, ?_⟩
    refine HasFiniteIntegral.mono' i98.hasFiniteIntegral ?_
    refine (ae_restrict_iff' hΩ'.measurableSet).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro x hx
    rw [Real.norm_eq_abs]
    have ad8m : 0 ≤ (B.c x * u x) ^ 2 := sq_nonneg _
    rw [abs_of_nonneg ad8m]
    exact saU x hx
  have ad8n : IntegrableOn (fun x : E => B.c x * u x * azC x) Ω' volume :=
    ad8c.integrableOn
  have nBd : IntegrableOn (fun x : E =>
      (ε/2) * (azC x) ^ 2 + (1/(2*ε)) * (B.c x * u x) ^ 2) Ω' volume := by
    refine (g3F.const_mul (ε/2)).add (nBc.const_mul (1/(2*ε)))
  have bpN : |∫ x in Ω', B.c x * u x * azC x ∂(volume : Measure E)| ≤
      ∫ x in Ω', |B.c x * u x * azC x| ∂(volume : Measure E) :=
    abs_integral_le_integral_abs (μ := (volume : Measure E).restrict Ω')
  have bVs : ∫ x in Ω', |B.c x * u x * azC x| ∂(volume : Measure E) ≤
      ∫ x in Ω',
        ((ε/2) * (azC x) ^ 2 + (1/(2*ε)) * (B.c x * u x) ^ 2)
        ∂(volume : Measure E) := by
    refine integral_mono_ae ad8n.abs nBd ?_
    refine Filter.Eventually.of_forall ?_
    intro x; exact ad8e x
  refine (bpN.trans bVs).trans ?_
  rw [integral_add (g3F.const_mul (ε/2))
      (nBc.const_mul (1/(2*ε)))]
  rw [integral_const_mul, integral_const_mul]
  have nBe :
      ∫ x in Ω', (azC x) ^ 2 ∂(volume : Measure E) ≤
      ∫ x, (azC x) ^ 2 ∂(volume : Measure E) := by
    have h_eq : ∫ x, (azC x) ^ 2 ∂(volume : Measure E) =
        ∫ x in Ω', (azC x) ^ 2 ∂(volume : Measure E) := by
      have h_eq_zero : ∀ x, x ∉ Ω' → (azC x) ^ 2 = 0 := by
        intro x hx; rw [g3E x hx]; ring
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero h_eq_zero).symm
    rw [h_eq]
  have nBf := eF6 hh aS8
  have ad8o : ∫ x in Ω', (B.c x * u x) ^ 2 ∂(volume : Measure E) ≤
      Mc^2 * ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) := by
    have i98 : IntegrableOn (fun x : E => Mc^2 * (u x) ^ 2) Ω' volume :=
      saT.const_mul (Mc^2)
    have h_step :
        ∫ x in Ω', (B.c x * u x) ^ 2 ∂(volume : Measure E) ≤
        ∫ x in Ω', Mc^2 * (u x) ^ 2 ∂(volume : Measure E) :=
      setIntegral_mono_on nBc i98 hΩ'.measurableSet saU
    rw [integral_const_mul] at h_step
    exact h_step
  have nBg :
      ∫ x in Ω', (azC x) ^ 2 ∂(volume : Measure E) ≤
        8 * N ^ 2 *
          ∫ x in tsupport η, (Poincare.Analysis.Sobolev.oI k h u x) ^ 2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x) ^ 2 *
            (Poincare.Analysis.Sobolev.oI k h (g k) x) ^ 2
          ∂(volume : Measure E) :=
    nBe.trans nBf
  have giE :
      ∫ x in tsupport η, (Poincare.Analysis.Sobolev.oI k h u x) ^ 2
          ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) :=
    cNz hh aS8
  have ad8p : ∀ x : E,
      (η x) ^ 2 *
        (Poincare.Analysis.Sobolev.oI k h (g k) x) ^ 2 ≤
      (η x) ^ 2 *
        ∑ i : Fin d,
          (Poincare.Analysis.Sobolev.oI k h (g i) x) ^ 2 := by
    intro x
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact Finset.single_le_sum
      (f := fun i => (Poincare.Analysis.Sobolev.oI k h (g i) x) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  have ad8q : Integrable (fun x : E =>
      (η x) ^ 2 *
        (Poincare.Analysis.Sobolev.oI k h (g k) x) ^ 2) volume := by
    have hint := fAT (d := d) aVc hη aLB k k h 1
    have h_eq : (fun x : E => (η x) ^ 2 *
            (Poincare.Analysis.Sobolev.oI k h (g k) x) ^ 2) =
        fun x : E => 1 * (η x) ^ 2 *
            (Poincare.Analysis.Sobolev.oI k h (g k) x) ^ 2 := by
      funext x; ring
    rw [h_eq]; exact hint
  have ad8r : Integrable (fun x : E =>
      (η x) ^ 2 *
        ∑ i : Fin d,
          (Poincare.Analysis.Sobolev.oI k h (g i) x) ^ 2) volume := by
    have giq : ∀ i : Fin d, Integrable (fun x : E =>
        (η x) ^ 2 *
          (Poincare.Analysis.Sobolev.oI k h (g i) x) ^ 2) volume := by
      intro i
      have hint := fAT (d := d) aVc hη aLB i k h 1
      have h_eq : (fun x : E => (η x) ^ 2 *
              (Poincare.Analysis.Sobolev.oI k h (g i) x) ^ 2) =
          fun x : E => 1 * (η x) ^ 2 *
              (Poincare.Analysis.Sobolev.oI k h (g i) x) ^ 2 := by
        funext x; ring
      rw [h_eq]; exact hint
    have elv : Integrable (fun x : E =>
        ∑ i : Fin d, (η x) ^ 2 *
          (Poincare.Analysis.Sobolev.oI k h (g i) x) ^ 2) volume :=
      integrable_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ => giq i)
    have h_eq : (fun x : E => ∑ i : Fin d, (η x) ^ 2 *
            (Poincare.Analysis.Sobolev.oI k h (g i) x) ^ 2) =
        (fun x : E => (η x) ^ 2 *
            ∑ i : Fin d,
              (Poincare.Analysis.Sobolev.oI k h (g i) x) ^ 2) := by
      funext x; rw [Finset.mul_sum]
    rw [h_eq] at elv; exact elv
  have ad8s :
      ∫ x, (η x) ^ 2 *
          (Poincare.Analysis.Sobolev.oI k h (g k) x) ^ 2
        ∂(volume : Measure E) ≤
      ∫ x, (η x) ^ 2 *
          ∑ i : Fin d,
            (Poincare.Analysis.Sobolev.oI k h (g i) x) ^ 2
        ∂(volume : Measure E) :=
    integral_mono ad8q ad8r ad8p
  have nBh : 0 ≤ ∫ x in Ω',
        ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) :=
    integral_nonneg (fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have ad8t : 0 ≤ ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) :=
    integral_nonneg (fun x => sq_nonneg _)
  have ad8u :
      (ε/2) * ∫ x in Ω', (azC x) ^ 2 ∂(volume : Measure E) ≤
      4 * ε * N ^ 2 *
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) +
      ε * ∫ x, (η x) ^ 2 *
          ∑ i : Fin d,
            (Poincare.Analysis.Sobolev.oI k h (g i) x) ^ 2
        ∂(volume : Measure E) := by
    have nBi := mul_le_mul_of_nonneg_left nBg (by linarith : 0 ≤ ε/2)
    have jaq : (ε/2) * (8 * N ^ 2 *
            ∫ x in tsupport η, (Poincare.Analysis.Sobolev.oI k h u x) ^ 2
              ∂(volume : Measure E) +
          2 * ∫ x, (η x) ^ 2 *
            (Poincare.Analysis.Sobolev.oI k h (g k) x) ^ 2
            ∂(volume : Measure E)) ≤
        4 * ε * N ^ 2 *
            ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) +
        ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d,
              (Poincare.Analysis.Sobolev.oI k h (g i) x) ^ 2
            ∂(volume : Measure E) := by
      have h1 : (ε/2) * (8 * N ^ 2 *
            ∫ x in tsupport η, (Poincare.Analysis.Sobolev.oI k h u x) ^ 2
              ∂(volume : Measure E)) =
          4 * ε * N ^ 2 *
            ∫ x in tsupport η, (Poincare.Analysis.Sobolev.oI k h u x) ^ 2
              ∂(volume : Measure E) := by ring
      have h2 : (ε/2) * (2 * ∫ x, (η x) ^ 2 *
            (Poincare.Analysis.Sobolev.oI k h (g k) x) ^ 2
            ∂(volume : Measure E)) =
          ε * ∫ x, (η x) ^ 2 *
            (Poincare.Analysis.Sobolev.oI k h (g k) x) ^ 2
            ∂(volume : Measure E) := by ring
      have nBj : 0 ≤ 4 * ε * N ^ 2 := by
        refine mul_nonneg ?_ (sq_nonneg _)
        exact mul_nonneg (by linarith) hε.le
      have ad8v : 4 * ε * N ^ 2 *
            ∫ x in tsupport η, (Poincare.Analysis.Sobolev.oI k h u x) ^ 2
              ∂(volume : Measure E) ≤
          4 * ε * N ^ 2 *
            ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) :=
        mul_le_mul_of_nonneg_left giE nBj
      have afGv : ε * ∫ x, (η x) ^ 2 *
            (Poincare.Analysis.Sobolev.oI k h (g k) x) ^ 2
            ∂(volume : Measure E) ≤
          ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d,
              (Poincare.Analysis.Sobolev.oI k h (g i) x) ^ 2
            ∂(volume : Measure E) :=
        mul_le_mul_of_nonneg_left ad8s hε.le
      linarith
    linarith
  have afGw :
      (1/(2*ε)) * ∫ x in Ω', (B.c x * u x) ^ 2 ∂(volume : Measure E) ≤
      (Mc^2 / (2 * ε)) * ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) := by
    have ad8w : 0 < 1/(2*ε) := by
      refine one_div_pos.mpr ?_; linarith
    have h_step := mul_le_mul_of_nonneg_left ad8o ad8w.le
    have h_eq : (1 / (2 * ε)) * (Mc ^ 2 * ∫ x in Ω', u x ^ 2 ∂(volume : Measure E)) =
        Mc^2 / (2*ε) * ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) := by ring
    linarith [h_step, h_eq]
  have nBk : 4 * ε * N ^ 2 ≤ C := le_max_left _ _
  have ad8x : Mc^2 / (2*ε) ≤ C := le_max_right _ _
  have d1M :
      4 * ε * N ^ 2 *
          ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) +
      (Mc^2 / (2 * ε)) * ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) ≤
      C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) +
          ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E)) := by
    have nBl := mul_le_mul_of_nonneg_right nBk nBh
    have ad8y := mul_le_mul_of_nonneg_right ad8x ad8t
    have sav : C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) +
          ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E)) =
        C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E)) +
        C * ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) := by ring
    linarith
  linarith
end Poincare.Analysis.Sobolev.bR5
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Sobolev.bR5
open Poincare.Analysis.Sobolev.dM7
namespace Poincare.Analysis.Elliptic
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
theorem fAZ
    {a v : E → ℝ} (ha : Qe a) (hac : Qa a)
    (hv : MemLp v 2 volume) : MemLp (fun x => a x * v x) 2 volume := by
  obtain ⟨C, _, hC⟩ := di5 ha hac
  exact fAW ha.aestronglyMeasurable hC hv
omit [NeZero d] in
theorem aea2
    {K : Set E} {v : E → ℝ} (hv : ∀ x ∉ K, v x = 0)
    (k : Fin d) (h : ℝ) {x : E} (hx : x ∉ Metric.cthickening |h| K) :
    oI k h v x = 0 := by
  have hxK : x ∉ K := fun hmem => hx (Metric.self_subset_cthickening K hmem)
  have guh : x + h • EuclideanSpace.single k 1 ∉ K := by
    intro hmem
    apply hx
    apply Metric.mem_cthickening_of_dist_le _ (x + h • EuclideanSpace.single k 1) _ K hmem
    simp [dist_eq_norm, norm_smul, Real.norm_eq_abs]
  by_cases hh : h = 0
  · simp [hh]
  · rw [a3Y k hh, hv x hxK, hv _ guh]
    simp
def d1O (k i : Fin d) (h : ℝ) (η u : E → ℝ)
    (p : Fin d → E → ℝ) : E → ℝ := fun x =>
  η x ^ 2 * oI k h (p i) x +
    2 * η x * fderiv ℝ η x (EuclideanSpace.single i 1) * oI k h u x
omit [NeZero d] in
theorem sbk
    {u : E → ℝ} {p : Fin d → E → ℝ}
    (hu : MemLp u 2 volume) (hp : ∀ i, MemLp (p i) 2 volume)
    {η : E → ℝ} (hη : Qc ℝ (⊤ : ℕ∞) η) (hηc : Qa η)
    (k i : Fin d) (h : ℝ) : MemLp (d1O k i h η u p) 2 volume := by
  have b9m : Qa (fun x => η x ^ 2) := by
    simp only [pow_two]
    exact hηc.mul_right
  have hterm : Qe (fun x => 2 * η x *
      fderiv ℝ η x (EuclideanSpace.single i 1)) :=
    (continuous_const.mul hη.continuous).mul
      ((hη.continuous_fderiv (by simp)).clm_apply continuous_const)
  have aea3 : Qa (fun x => 2 * η x *
      fderiv ℝ η x (EuclideanSpace.single i 1)) :=
    (hηc.mul_left : Qa (fun x => 2 * η x)).mul_right
  exact (fAZ (hη.continuous.pow 2) b9m
    (b35 k h (hp i))).add
      (fAZ hterm aea3 (b35 k h hu))
omit [NeZero d] in
theorem aea4 {η u : E → ℝ} {p : Fin d → E → ℝ}
    (k i : Fin d) (h : ℝ) {x : E} (hx : x ∉ tsupport η) :
    d1O k i h η u p x = 0 := by
  simp [d1O, image_eq_zero_of_notMem_tsupport hx]
theorem sbl
    {O : Set E} (hO : IsOpen O) {F p : Fin d → E → ℝ} {f u : E → ℝ}
    (hF : ∀ i, MemLp (F i) 2 volume) (hf : MemLp f 2 (volume.restrict O))
    (hu : MemLp u 2 volume) (hp : ∀ i, MemLp (p i) 2 volume)
    (hw : ∀ i, aaK i (p i) u univ)
    (heq : ∀ φ : E → ℝ, Qc ℝ (⊤ : ℕ∞) φ → Qa φ →
      tsupport φ ⊆ O →
      (∫ x in O, ∑ i, F i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in O, f x * φ x)
    {η : E → ℝ} (hη : Qc ℝ (⊤ : ℕ∞) η) (hηc : Qa η)
    (k : Fin d) {h : ℝ} (hh : h ≠ 0)
    (hsupp : Metric.cthickening |h| (tsupport η) ⊆ O) :
    -(∑ i, ∫ x, oI k h (F i) x * d1O k i h η u p x) =
      ∫ x in O, f x * bsE k h η u x := by
  let v := bsE k h η u
  let q : Fin d → E → ℝ := fun i => oI k (-h) (d1O k i h η u p)
  have hr (i : Fin d) := sbk hu hp hη hηc k i h
  have hq (i : Fin d) : MemLp (q i) 2 volume := b35 k (-h) (hr i)
  have hv : MemLp v 2 volume := by
    have b9m : Qa (fun x => η x ^ 2) := by
      simp only [pow_two]
      exact hηc.mul_right
    exact b35 k (-h)
      (fAZ (hη.continuous.pow 2) b9m
        (b35 k h hu))
  have hwq (i : Fin d) : aaK i (q i) v O := by
    apply aaK.restrict hO (subset_univ O)
    exact kNx k i h hη
      (by simpa using hu.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      (by simpa using (hp i).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)) (hw i)
  have hvc := ji3 k h hηc u
  have hvO : tsupport v ⊆ O :=
    (beM.giC η u k h).trans hsupp
  have cYi := ad6f hO (fun i => (hF i).restrict O) hf
    heq (hv.restrict O) (fun i => (hq i).restrict O) hwq hvc hvO
  have ajO (i : Fin d) (x : E) (hx : x ∉ O) : q i x = 0 := by
    apply aea2
      (fun y hy => aea4 k i h hy) k (-h)
    simpa only [abs_neg] using (fun hmem => hx (hsupp hmem))
  have ibf (x : E) (hx : x ∉ O) : (∑ i, F i x * q i x) = 0 := by
    simp [ajO _ x hx]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero ibf] at cYi
  have hsum : (∫ x, ∑ i, F i x * q i x) = ∑ i, ∫ x, F i x * q i x := by
    simpa using integral_finsetSum Finset.univ (fun i _ => (hF i).integrable_mul (hq i))
  rw [hsum] at cYi
  have b96 (i : Fin d) : (∫ x, F i x * q i x) =
      -(∫ x, oI k h (F i) x * d1O k i h η u p x) := by
    have hi := nBM k hh (hF i) (hr i)
    dsimp [q]
    linarith
  simpa only [b96, Finset.sum_neg_distrib] using cYi
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Set
open scoped ContDiff
open Poincare.Analysis.Sobolev.aOi
open Poincare.Analysis.Sobolev.bR5
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem sdD {Ω : Set E}
    (B : apg d Ω) {η u : E → ℝ}
    (hη : Qc ℝ ∞ η) (hu : Qc ℝ ∞ u) (x : E) :
    B.aT5 (fun y => η y * u y) (fun y => η y * u y) x =
      B.aT5 u (fun y => (η y * η y) * u y) x +
        u x ^ 2 * B.aT5 η η x := by
  have hηd := (hη.differentiable (by simp)).differentiableAt (x := x)
  have hud := (hu.differentiable (by simp)).differentiableAt (x := x)
  have af3 : fderiv ℝ (fun y => (η y * η y) * u y) x =
      (η x * η x) • fderiv ℝ u x +
        u x • (η x • fderiv ℝ η x + η x • fderiv ℝ η x) := by
    rw [fderiv_fun_mul (c := fun y => η y * η y) (hηd.mul hηd) hud,
      fderiv_fun_mul hηd hηd]
  have hsym := B.ad65 u η x
  calc
    _ = B.aT5 u (fun y => (η y * η y) * u y) x +
        u x ^ 2 * B.aT5 η η x +
          (η x * u x) * (B.aT5 η u x - B.aT5 u η x) := by
      unfold apg.aT5
      simp only [fderiv_fun_mul hηd hud, af3, add_apply, smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [hsym, sub_self, mul_zero, add_zero]
theorem fBd {Ω : Set E}
    (B : apg d Ω) (u : E → ℝ)
    {v : E → ℝ} (hv : Qa v) :
    Qa (B.aT5 u v) := by
  apply HasCompactSupport.of_support_subset_isCompact hv
  intro x hx
  by_contra hnot
  apply hx
  simp [apg.aT5,
    fderiv_of_notMem_tsupport ℝ hnot]
theorem aens
    {Ω V W : Set E} (B : apg d Ω)
    (hV : IsOpen V) (hVΩ : V ⊆ Ω) (hW : IsOpen W) (hWV : W ⊆ V)
    {η u : E → ℝ} (hη : Qc ℝ ∞ η) (hηc : Qa η)
    (bbM : ∀ x ∈ W, η x = 1) (hu : Qc ℝ ∞ u) :
    B.lam * (∫ x in W,
      ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2) ≤
      ∫ x in V, B.aT5 (fun y => η y * u y) (fun y => η y * u y) x := by
  let v : E → ℝ := fun x => η x * u x
  have hv : Qc ℝ ∞ v := hη.mul hu
  have hvc : Qa v := hηc.mul_right
  have zQ : Integrable (B.aT5 v v) volume :=
    (B.fAU (hv.of_le (by simp))
      (hv.of_le (by simp))).integrable_of_hasCompactSupport
        (fBd B v hvc)
  have oR : Integrable (fun x =>
      ∑ i : Fin d, (fderiv ℝ v x (EuclideanSpace.single i 1)) ^ 2) volume := by
    apply integrable_finsetSum
    intro i hi
    have hdm : MemLp (fun x => fderiv ℝ v x (EuclideanSpace.single i 1))
        2 (volume : Measure E) :=
      ((hv.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hvc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1))
    exact hdm.integrable_sq
  have hderiv (x : E) (hx : x ∈ W) : fderiv ℝ v x = fderiv ℝ u x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hW.mem_nhds hx] with y hy
    simp [v, bbM y hy]
  have nEC : (∫ x in W,
      ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2) =
      ∫ x in W, ∑ i : Fin d, (fderiv ℝ v x (EuclideanSpace.single i 1)) ^ 2 := by
    apply setIntegral_congr_fun hW.measurableSet
    intro x hx
    dsimp only
    rw [hderiv x hx]
  rw [nEC, ← integral_const_mul]
  apply (setIntegral_mono_on (oR.restrict.const_mul B.lam) zQ.restrict
    hW.measurableSet (fun x hx => ?_)).trans
  · exact setIntegral_mono_set zQ.restrict
      ((ae_restrict_mem hV.measurableSet).mono fun x hx =>
        (mul_nonneg B.kBO (sq_nonneg _)).trans
          (B.kBP v (hVΩ hx)))
      (Filter.Eventually.of_forall hWV)
  · simpa only [apg.saF] using
      B.kBP v (hVΩ (hWV hx))
theorem aent
    {Ω V W : Set E} (B : apg d Ω)
    (hV : IsOpen V) (hVΩ : V ⊆ Ω) (hW : IsOpen W) (hWV : W ⊆ V)
    {η : E → ℝ} (hη : Qc ℝ ∞ η) (hηc : Qa η)
    (hηV : tsupport η ⊆ V) (a1o : range η ⊆ Icc (0 : ℝ) 1)
    (bbM : ∀ x ∈ W, η x = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : E → ℝ}, Qc ℝ ∞ u →
      MemLp u 2 (volume.restrict V) → MemLp f 2 (volume.restrict V) →
      (∀ φ : E → ℝ, Qc ℝ ∞ φ → Qa φ → tsupport φ ⊆ V →
        (∫ x in V, B.aT5 u φ x) = ∫ x in V, f x * φ x) →
      (∫ x in W, ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2) ≤
        C * ((∫ x in V, u x ^ 2) + ∫ x in V, f x ^ 2) := by
  obtain ⟨Q, hQ, bsX⟩ := di5
    (B.fAU (hη.of_le (by simp)) (hη.of_le (by simp)))
    (fBd B η hηc)
  refine ⟨(1 + Q) / B.lam, div_nonneg (by positivity) B.kBO, ?_⟩
  intro u f hu hum hfm heq
  let v : E → ℝ := fun x => η x * u x
  let φ : E → ℝ := fun x => (η x * η x) * u x
  have hv : Qc ℝ ∞ v := hη.mul hu
  have hφ : Qc ℝ ∞ φ := (hη.mul hη).mul hu
  have hvc : Qa v := hηc.mul_right
  have hφc : Qa φ := hηc.mul_right.mul_right
  have hφV : tsupport φ ⊆ V :=
    (tsupport_mul_subset_left.trans tsupport_mul_subset_left).trans hηV
  have zQ : Integrable (B.aT5 v v) volume :=
    (B.fAU (hv.of_le (by simp)) (hv.of_le (by simp))).integrable_of_hasCompactSupport
      (fBd B v hvc)
  have af3 : Integrable (B.aT5 u φ) volume :=
    (B.fAU (hu.of_le (by simp)) (hφ.of_le (by simp))).integrable_of_hasCompactSupport
      (fBd B u hφc)
  have j8 : Integrable (fun x => u x ^ 2 * B.aT5 η η x) volume :=
    ((hu.continuous.pow 2).mul
      (B.fAU (hη.of_le (by simp)) (hη.of_le (by simp)))).integrable_of_hasCompactSupport
        (fBd B η hηc).mul_left
  have hfφ : Integrable (fun x => f x * φ x) (volume.restrict V) :=
    hfm.integrable_mul ((hφ.continuous.memLp_of_hasCompactSupport
      (p := 2) hφc).restrict V)
  have j4 : (∫ x in V, B.aT5 v v x) ≤
      (1 + Q) * ((∫ x in V, u x ^ 2) + ∫ x in V, f x ^ 2) := by
    have hid := heq φ hφ hφc hφV
    have hident : (∫ x in V, B.aT5 v v x) =
        (∫ x in V, f x * φ x) + ∫ x in V, u x ^ 2 * B.aT5 η η x := by
      simp_rw [show ∀ x, B.aT5 v v x =
          B.aT5 u φ x + u x ^ 2 * B.aT5 η η x from
        sdD B hη hu]
      rw [integral_add af3.restrict j8.restrict, hid]
    rw [hident, ← integral_add hfφ j8.restrict,
      ← integral_add hum.integrable_sq hfm.integrable_sq, ← integral_const_mul]
    apply integral_mono (hfφ.add j8.restrict)
      ((hum.integrable_sq.add hfm.integrable_sq).const_mul (1 + Q))
    intro x
    have hηx := a1o (mem_range_self x)
    have boi : (η x) ^ 2 ≤ 1 := by nlinarith [hηx.1, hηx.2]
    have habs : |f x * φ x| ≤ |f x * u x| := by
      dsimp only [φ]
      rw [show f x * (η x * η x * u x) = (η x)^2 * (f x * u x) by ring,
        abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) boi
    have hfu : |f x * u x| ≤ (f x)^2 + (u x)^2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|f x| - |u x|), sq_abs (f x), sq_abs (u x)]
    have afHV : u x ^ 2 * B.aT5 η η x ≤ u x ^ 2 * Q :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bsX x)) (sq_nonneg _)
    have hsource := (le_abs_self (f x * φ x)).trans (habs.trans hfu)
    dsimp only [Pi.add_apply]
    nlinarith [mul_nonneg hQ (sq_nonneg (f x))]
  have oR : Integrable (fun x =>
      ∑ i : Fin d, (fderiv ℝ v x (EuclideanSpace.single i 1)) ^ 2) volume := by
    apply integrable_finsetSum
    intro i hi
    have hdc := hvc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
    have hdm : MemLp (fun x => fderiv ℝ v x (EuclideanSpace.single i 1))
        2 (volume : Measure E) :=
      ((hv.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport hdc
    exact hdm.integrable_sq
  have hderiv (x : E) (hx : x ∈ W) : fderiv ℝ v x = fderiv ℝ u x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hW.mem_nhds hx] with y hy
    simp [v, bbM y hy]
  have nW : B.lam * (∫ x in W,
      ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2) ≤
      ∫ x in V, B.aT5 v v x := by
    have nEC : (∫ x in W,
        ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2) =
        ∫ x in W, ∑ i : Fin d, (fderiv ℝ v x (EuclideanSpace.single i 1)) ^ 2 := by
      apply setIntegral_congr_fun hW.measurableSet
      intro x hx
      dsimp only
      rw [hderiv x hx]
    rw [nEC, ← integral_const_mul]
    apply (setIntegral_mono_on (oR.restrict.const_mul B.lam) zQ.restrict
      hW.measurableSet (fun x hx => ?_)).trans
    · exact setIntegral_mono_set zQ.restrict
        ((ae_restrict_mem hV.measurableSet).mono fun x hx =>
          (mul_nonneg B.kBO (sq_nonneg _)).trans
            (B.kBP v (hVΩ hx)))
        (Filter.Eventually.of_forall hWV)
    · simpa only [apg.saF] using
        B.kBP v (hVΩ (hWV hx))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ B.cOD).mpr
  simpa only [mul_comm B.lam] using nW.trans j4
theorem sdE
    {Ω V W : Set E} (B : apg d Ω)
    (hV : IsOpen V) (hVΩ : V ⊆ Ω) (hW : IsOpen W)
    (hWc : Qk (closure W)) (hWV : closure W ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : E → ℝ}, Qc ℝ ∞ u →
      MemLp u 2 (volume.restrict V) → MemLp f 2 (volume.restrict V) →
      (∀ φ : E → ℝ, Qc ℝ ∞ φ → Qa φ → tsupport φ ⊆ V →
        (∫ x in V, B.aT5 u φ x) = ∫ x in V, f x * φ x) →
      (∫ x in W, ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2) ≤
        C * ((∫ x in V, u x ^ 2) + ∫ x in V, f x ^ 2) := by
  obtain ⟨η, hη, hηc, a1o, bbM, hηV⟩ :=
    apg.bzR hWc hV hWV
  exact aent B hV hVΩ hW
    (subset_closure.trans hWV) hη hηc hηV a1o
    (fun x hx => bbM x (subset_closure hx))
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Function Filter Topology
open scoped ENNReal ContDiff
namespace Poincare.Analysis.Elliptic.Iteration
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
def b9e (A : E → Matrix (Fin n) (Fin n) ℝ) (p : Fin n → E → ℝ) :
    Fin n → E → ℝ := fun i x => ∑ j, A x i j * p j x
theorem aesL {O : Set E} (A : E → Matrix (Fin n) (Fin n) ℝ)
    {p q : Fin n → E → ℝ} (hpq : ∀ i, p i =ᵐ[volume.restrict O] q i) (i : Fin n) :
    b9e A p i =ᵐ[volume.restrict O] b9e A q i := by
  filter_upwards [ae_all_iff.mpr hpq] with x hx
  exact Finset.sum_congr rfl (fun j _ => by rw [hx j])
def euN (A : E → Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → E → ℝ) (q : Fin n → Fin n → E → ℝ)
    (g : E → ℝ) (k : Fin n) : E → ℝ := fun x =>
  g x + ∑ i, ∑ j, (
    (aeK k (fun y => A y i j) x) * q i j x +
      (aeK i (aeK k (fun y => A y i j)) x) * p j x)
theorem seO
    {O : Set E} {A : E → Matrix (Fin n) (Fin n) ℝ} {p : Fin n → E → ℝ}
    (hA : ∀ i j, Qe (fun x => A x i j))
    (hp : ∀ j, LocallyIntegrable (p j) (volume.restrict O)) (i : Fin n) :
    LocallyIntegrable (b9e A p i) (volume.restrict O) :=
  locallyIntegrable_finset_sum Finset.univ (fun j _ =>
    LocallyIntegrable.continuous_mul (hA i j) (hp j))
theorem sdO
    {O : Set E} (hO : IsOpen O)
    {A : E → Matrix (Fin n) (Fin n) ℝ} {p : Fin n → E → ℝ}
    {q : Fin n → Fin n → E → ℝ} {f g : E → ℝ} (k : Fin n)
    (hA : ∀ i j, Qc ℝ ∞ (fun x => A x i j))
    (hp : ∀ j, LocallyIntegrable (p j) (volume.restrict O))
    (hq : ∀ i j, LocallyIntegrable (q i j) (volume.restrict O))
    (hg : LocallyIntegrable g (volume.restrict O))
    (hpq : ∀ i j, Sobolev.Weak.aaK i (q i j) (p j) O)
    (hfg : Sobolev.Weak.aaK k g f O)
    (heq : bBZ O (b9e A p) f) :
    bBZ O (b9e A (q k)) (euN A p q g k) := by
  let F := b9e A (q k)
  let H : Fin n → E → ℝ := fun i x =>
    ∑ j, aeK k (fun y => A y i j) x * p j x
  let S : Fin n → E → ℝ := fun i x =>
    ∑ j, (aeK k (fun y => A y i j) x * q i j x +
      aeK i (aeK k (fun y => A y i j)) x * p j x)
  have hF i : LocallyIntegrable (F i) (volume.restrict O) :=
    seO (fun i j => (hA i j).continuous) (hq k) i
  have hH i : LocallyIntegrable (H i) (volume.restrict O) :=
    locallyIntegrable_finset_sum Finset.univ (fun j _ =>
      LocallyIntegrable.continuous_mul (aF7 (hA i j) k).continuous (hp j))
  have hS i : LocallyIntegrable (S i) (volume.restrict O) :=
    locallyIntegrable_finset_sum Finset.univ (fun j _ =>
      (LocallyIntegrable.continuous_mul (aF7 (hA i j) k).continuous
        (hq i j)).add
      (LocallyIntegrable.continuous_mul
        (aF7 (aF7 (hA i j) k) i).continuous (hp j)))
  have hdiff : bBZ O (fun i x => F i x + H i x) g := by
    apply heq.differentiate
      (fun i => seO (fun i j => (hA i j).continuous) hp i)
      (fun i => (hF i).add (hH i)) _ hfg
    intro i
    have hw := seP Finset.univ
      (fun j _ => LocallyIntegrable.continuous_mul (hA i j).continuous (hp j))
      (fun j _ => (LocallyIntegrable.continuous_mul (hA i j).continuous (hq k j)).add
        (LocallyIntegrable.continuous_mul (aF7 (hA i j) k).continuous (hp j)))
      (fun j _ => (hpq k j).bVZ hO (hA i j) (hp j) (hq k j))
    change Sobolev.Weak.aaK k
      (fun x => (∑ j, A x i j * q k j x) +
        (∑ j, aeK k (fun y => A y i j) x * p j x))
      (fun x => ∑ j, A x i j * p j x) O
    simpa only [Pi.add_apply, Finset.sum_add_distrib, aeK] using hw
  apply hdiff.aesM hF hH hS hg
  intro i
  exact seP Finset.univ
    (fun j _ => LocallyIntegrable.continuous_mul (aF7 (hA i j) k).continuous (hp j))
    (fun j _ => (LocallyIntegrable.continuous_mul (aF7 (hA i j) k).continuous
      (hq i j)).add (LocallyIntegrable.continuous_mul
      (aF7 (aF7 (hA i j) k) i).continuous (hp j)))
    (fun j _ => (hpq i j).bVZ hO (aF7 (hA i j) k) (hp j) (hq i j))
theorem aesN
    {O : Set E} (hO : IsOpen O) {u : E → ℝ} {p : Fin n → E → ℝ}
    {q : Fin n → Fin n → E → ℝ}
    (hp : ∀ i, Sobolev.Weak.aaK i (p i) u O)
    (hq : ∀ i j, Sobolev.Weak.aaK i (q i j) (p j) O)
    (aEo : ∀ i j, LocallyIntegrable (q i j) (volume.restrict O)) (k j : Fin n) :
    Sobolev.Weak.aaK j (q k j) (p k) O := by
  have heq := nW3 hO (hp j) (hp k) (hq k j) (hq j k)
    (aEo k j) (aEo j k)
  intro φ hφ hφc hφO
  rw [hq j k φ hφ hφc hφO]
  congr 1
  apply integral_congr_ae
  filter_upwards [heq] with x hx
  rw [hx]
end Poincare.Analysis.Elliptic.Iteration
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
namespace Poincare.Analysis.Elliptic
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem ad6d
    {V : Set E} (hV : IsOpen V) (hVc : Qk (closure V))
    {p : Fin d → E → ℝ} (hp : ∀ i, MemLp (p i) 2 volume)
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hbound : ∀ k : Fin d, ∃ C : ℝ, ∀ h : ℝ, h ≠ 0 → |h| ≤ h₀ →
      (∫ x in V, ∑ i, oI k h (p i) x ^ 2) ≤ C) :
    ∀ i, awB 2 (p i) V := by
  intro i
  refine ⟨(hp i).restrict V, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hbound k
  have hb (h : ℝ) (hh : 0 < |h|) (hle : |h| ≤ h₀) :
      eLpNorm (oI k h (p i)) 2 (volume.restrict V) ≤
        ENNReal.ofReal (Real.sqrt C) := by
    have hq (j : Fin d) := (b35 k h (hp j)).restrict V
    have hsq (j : Fin d) : Integrable (fun x => oI k h (p j) x ^ 2)
        (volume.restrict V) := by
      simpa only [pow_two, Pi.mul_def] using (hq j).integrable_mul (hq j)
    apply i9Z (hq i)
    apply le_trans _ (hC h (abs_pos.mp hh) hle)
    apply integral_mono (hsq i)
      (integrable_finsetSum _ (fun j _ => hsq j))
    intro x
    exact Finset.single_le_sum (fun j _ => sq_nonneg (oI k h (p j) x))
      (Finset.mem_univ i)
  obtain ⟨q, hq, aaj, _⟩ := nAN
    isOpen_univ hV hVc hh₀ (subset_univ _) (by simpa using hp i)
    k (Real.sqrt_nonneg C) hb
  exact ⟨q, hq, aaj⟩
theorem ad53
    [NeZero d] {V : Set E} (hV : IsOpen V) (hVc : Qk (closure V))
    {u : E → ℝ} {p : Fin d → E → ℝ}
    (hu : MemLp u 2 volume) (hp : ∀ i, MemLp (p i) 2 volume)
    (hw : ∀ i, aaK i (p i) u univ)
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hbound : ∀ k : Fin d, ∃ C : ℝ, ∀ h : ℝ, h ≠ 0 → |h| ≤ h₀ →
      (∫ x in V, ∑ i, oI k h (p i) x ^ 2) ≤ C) :
    ac4 2 2 u V := by
  apply i90 hV (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (hu.restrict V) (g := p)
  · intro i
    exact ac4.cOY.mpr
      (ad6d hV hVc hp hh₀ hbound i)
  · intro i
    exact (hw i).restrict hV (subset_univ V)
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal ContDiff
namespace Poincare.Analysis.Sobolev.cYz
namespace jaS
variable {d : ℕ}
local notation "EuN" => EuclideanSpace ℝ (Fin d)
theorem kCq
    {j k : ℕ} (hjk : j ≤ k) {p : ℝ≥0∞} {f : EuN → ℝ} {Ω : Set EuN} :
    Poincare.Analysis.Sobolev.Euclidean.avz
        (d := d) j p f Ω ≤
      Poincare.Analysis.Sobolev.Euclidean.avz
        (d := d) k p f Ω := by
  classical
  unfold Poincare.Analysis.Sobolev.Euclidean.avz
  refine Finset.sum_le_sum_of_subset ?_
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Finset.mem_range]
  omega
theorem kCr
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {Ω : Set EuN}
    (asU : IsOpen Ω) {f : EuN → ℝ}
    (hfp : Poincare.Analysis.Sobolev.Weak.awB p f Ω) (hfq : Poincare.Analysis.Sobolev.Weak.awB q f Ω) (i : Fin d) :
    Poincare.Analysis.Sobolev.Euclidean.afg (d := d)
        p i f Ω
      =ᵐ[volume.restrict Ω]
      Poincare.Analysis.Sobolev.Euclidean.afg (d := d)
        q i f Ω := by
  classical
  have aegh :=
    Poincare.Analysis.Sobolev.Euclidean.aMo
      (d := d) hfp i
  have aegi :=
    Poincare.Analysis.Sobolev.Euclidean.aMo
      (d := d) hfq i
  have aegj : LocallyIntegrable
      (Poincare.Analysis.Sobolev.Euclidean.afg p i f Ω)
      (volume.restrict Ω) :=
    (Poincare.Analysis.Sobolev.Euclidean.aXW
      (d := d) hfp i).locallyIntegrable hp
  have aegk : LocallyIntegrable
      (Poincare.Analysis.Sobolev.Euclidean.afg q i f Ω)
      (volume.restrict Ω) :=
    (Poincare.Analysis.Sobolev.Euclidean.aXW
      (d := d) hfq i).locallyIntegrable hq
  exact Poincare.Analysis.Sobolev.Weak.aaK.ae_eq asU aegh aegi
    aegj aegk
open Poincare.Analysis.Sobolev.Euclidean in
theorem scq
    (k : ℕ) (p : ℝ≥0∞) (u : EuN → ℝ) (Ω : Set EuN) :
    avz (d := d) (k + 1) p u Ω =
      eLpNorm u p (volume.restrict Ω) +
        ∑ i : Fin d,
          avz (d := d) k p (afg p i u Ω) Ω := by
  classical
  unfold avz
  rw [Finset.sum_range_succ' (n := k + 1)
      (f := fun j =>
        ∑ α : Fin j → Fin d,
          eLpNorm (aNp (d := d) p j α u Ω) p (volume.restrict Ω))]
  have aegl :
      (∑ α : Fin 0 → Fin d,
          eLpNorm (aNp (d := d) p 0 α u Ω) p (volume.restrict Ω)) =
        eLpNorm u p (volume.restrict Ω) := by
    have nCS : ∀ α : Fin 0 → Fin d, α = (fun i : Fin 0 => i.elim0) := fun α => by
      funext i; exact i.elim0
    have : Unique (Fin 0 → Fin d) :=
      { default := fun i : Fin 0 => i.elim0
        uniq := fun α => (nCS α).symm ▸ rfl }
    rw [Fintype.sum_unique
          (f := fun α : Fin 0 → Fin d =>
            eLpNorm (aNp (d := d) p 0 α u Ω) p (volume.restrict Ω))]
    simp [dmB]
  rw [aegl, add_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  have kCs : ∀ α : Fin (j + 1) → Fin d,
      aNp (d := d) p (j + 1) α u Ω =
        aNp (d := d) p j (fun i : Fin j => α i.succ)
          (afg p (α 0) u Ω) Ω :=
    fun α => cQx p j α u Ω
  let e : Fin d × (Fin j → Fin d) ≃ (Fin (j + 1) → Fin d) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun α => (α 0, fun i : Fin j => α i.succ)
      left_inv := fun p => by
        refine Prod.ext ?_ ?_
        · simp
        · funext i
          change (Fin.cons p.1 p.2 : Fin (j + 1) → Fin d) i.succ = p.2 i
          rw [Fin.cons_succ]
      right_inv := fun α => by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro k
          change (Fin.cons (α 0) (fun i : Fin j => α i.succ) : Fin (j + 1) → Fin d) k.succ
            = α k.succ
          rw [Fin.cons_succ] }
  rw [show
      ∑ α : Fin (j + 1) → Fin d,
        eLpNorm (aNp (d := d) p (j + 1) α u Ω) p (volume.restrict Ω) =
      ∑ p' : Fin d × (Fin j → Fin d),
        eLpNorm (aNp (d := d) p (j + 1) (e p') u Ω) p (volume.restrict Ω) from
    (Fintype.sum_equiv e
      (fun p' => eLpNorm (aNp (d := d) p (j + 1) (e p') u Ω) p
        (volume.restrict Ω))
      (fun α => eLpNorm (aNp (d := d) p (j + 1) α u Ω) p
        (volume.restrict Ω))
      (fun _ => rfl)).symm]
  rw [show
      ∑ p' : Fin d × (Fin j → Fin d),
        eLpNorm (aNp (d := d) p (j + 1) (e p') u Ω) p (volume.restrict Ω) =
      ∑ i : Fin d, ∑ α' : Fin j → Fin d,
        eLpNorm (aNp (d := d) p (j + 1) (e (i, α')) u Ω) p (volume.restrict Ω) from
    Fintype.sum_prod_type _]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro α' _
  have aegm : (Fin.cons i α' : Fin (j + 1) → Fin d) 0 = i := Fin.cons_zero _ _
  have aegn : ∀ k : Fin j, (Fin.cons i α' : Fin (j + 1) → Fin d) k.succ = α' k :=
    fun k => Fin.cons_succ _ _ _
  have aego :
      aNp (d := d) p (j + 1) (e (i, α')) u Ω =
        aNp (d := d) p j α' (afg p i u Ω) Ω := by
    change aNp (d := d) p (j + 1) (Fin.cons i α') u Ω =
      aNp (d := d) p j α' (afg p i u Ω) Ω
    rw [cQx]
    have h_tail : (fun k : Fin j => (Fin.cons i α' : Fin (j + 1) → Fin d) k.succ) = α' := by
      funext k; exact aegn k
    rw [h_tail, aegm]
  rw [aego]
open Poincare.Analysis.Sobolev.Euclidean in
theorem aegp
    (k : ℕ) (p : ℝ≥0∞) (u : EuN → ℝ) (Ω : Set EuN) (i : Fin d) :
    avz (d := d) k p (afg p i u Ω) Ω ≤
      avz (d := d) (k + 1) p u Ω := by
  classical
  rw [scq (d := d) k p u Ω]
  have kBL : avz (d := d) k p (afg p i u Ω) Ω ≤
      ∑ i : Fin d, avz (d := d) k p (afg p i u Ω) Ω :=
    Finset.single_le_sum
      (f := fun i : Fin d =>
        avz (d := d) k p (afg p i u Ω) Ω)
      (s := (Finset.univ : Finset (Fin d)))
      (fun _ _ => zero_le)
      (Finset.mem_univ i)
  exact le_trans kBL (le_add_self)
end jaS
namespace dAw
variable {d : ℕ} [NeZero d]
def cZZ (d : ℕ) (p : ℝ) : ℝ := (d : ℝ) * p / ((d : ℝ) - p)
lemma aegq {p : ℝ} (hp_one : 1 ≤ p) (cNA : p < (d : ℝ)) :
    0 < cZZ d p := by
  unfold cZZ
  have hp_pos : 0 < p := by linarith
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have g3M : 0 < (d : ℝ) - p := by linarith
  exact div_pos (mul_pos hd_pos hp_pos) g3M
lemma aegr {p : ℝ} (hp_one : 1 ≤ p) (cNA : p < (d : ℝ)) :
    p ≤ cZZ d p := by
  unfold cZZ
  have hp_pos : 0 < p := by linarith
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have g3M : 0 < (d : ℝ) - p := by linarith
  rw [le_div_iff₀ g3M]
  nlinarith [hp_pos]
lemma kCt {p : ℝ} (hp_one : 1 ≤ p) (cNA : p < (d : ℝ)) :
    1 ≤ cZZ d p :=
  le_trans hp_one (aegr hp_one cNA)
noncomputable def dLq (d : ℕ) [NeZero d] (p : ℝ) : ℝ :=
  Poincare.Analysis.Sobolev.Weak.cxK d p * (d : ℝ)
lemma nCT (d : ℕ) [NeZero d] (p : ℝ) :
    0 ≤ dLq d p := by
  unfold dLq
  exact mul_nonneg (Poincare.Analysis.Sobolev.Weak.nCU d p) (Nat.cast_nonneg _)
noncomputable def cXJ : ∀ (_k : ℕ) (d : ℕ) [NeZero d] (_p : ℝ), ℝ
  | 0,     d, _, p => dLq d p
  | k + 1, d, _, p => dLq d p + (d : ℝ) * cXJ k d p
lemma nCV (d : ℕ) [NeZero d] (p : ℝ) :
    cXJ 0 d p = dLq d p := rfl
lemma scr (k d : ℕ) [NeZero d] (p : ℝ) :
    cXJ (k + 1) d p =
      dLq d p + (d : ℝ) * cXJ k d p := rfl
lemma scs (k d : ℕ) [NeZero d] (p : ℝ) :
    0 ≤ cXJ k d p := by
  induction k with
  | zero => exact nCT d p
  | succ k ih =>
      rw [scr]
      exact add_nonneg (nCT d p)
        (mul_nonneg (Nat.cast_nonneg _) ih)
local notation "EuN" => EuclideanSpace ℝ (Fin d)
open Poincare.Analysis.Sobolev.Euclidean
  jiU jaS
theorem lal
    (k : ℕ) {p : ℝ} (hp_one : 1 ≤ p) (cNA : p < (d : ℝ))
    {Ω : Set EuN} (asU : IsOpen Ω) :
    ∀ {f : EuN → ℝ},
      Qa f → tsupport f ⊆ Ω →
      ac4 (d := d) (k + 1) (ENNReal.ofReal p) f Ω →
      ac4 (d := d) k (ENNReal.ofReal (cZZ d p)) f Ω ∧
        avz (d := d) k (ENNReal.ofReal (cZZ d p)) f Ω ≤
          ENNReal.ofReal (cXJ k d p) *
            avz (d := d) (k + 1) (ENNReal.ofReal p) f Ω := by
  classical
  set aGV : ℝ≥0∞ := ENNReal.ofReal p with jaT
  set bN1 : ℝ≥0∞ := ENNReal.ofReal (cZZ d p) with nCW
  have hp_pos : 0 < p := by linarith
  have afHw : 0 < cZZ d p := aegq hp_one cNA
  have nCX : 1 ≤ cZZ d p := kCt hp_one cNA
  have dLr : (1 : ℝ≥0∞) ≤ aGV := by
    rw [jaT, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp_one
  have g3N : (1 : ℝ≥0∞) ≤ bN1 := by
    rw [nCW, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal nCX
  induction k with
  | zero =>
      intro f hf_compact buG hf
      have jaU :
          eLpNorm f bN1 (volume.restrict Ω) ≤
            ENNReal.ofReal (Poincare.Analysis.Sobolev.Weak.cxK d p) * (d : ℝ≥0∞) *
              avz (d := d) 1 aGV f Ω := by
        have h := jiW (d := d)
          hp_one cNA asU (f := f) hf hf_compact buG
        change eLpNorm f (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)))
          (volume.restrict Ω) ≤ _ at h
        have nCY : cZZ d p = (d : ℝ) * p / ((d : ℝ) - p) := rfl
        rw [show bN1 = ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)) from by
          rw [nCW, nCY]]
        exact h
      have c6F : Poincare.Analysis.Sobolev.Weak.awB aGV f Ω := ac4.cOY.mp hf
      have giN : AEStronglyMeasurable f (volume.restrict Ω) := hf.memLp.aestronglyMeasurable
      have nCZ : eLpNorm f bN1 (volume.restrict Ω) < ⊤ := by
        refine lt_of_le_of_lt jaU ?_
        have nC0 : avz (d := d) 1 aGV f Ω < ⊤ :=
          g9V hf
        have h_first : (ENNReal.ofReal (Poincare.Analysis.Sobolev.Weak.cxK d p) : ℝ≥0∞) ≠ ⊤ := ENNReal.ofReal_ne_top
        have aegs : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        refine ENNReal.mul_lt_top ?_ nC0
        exact ENNReal.mul_lt_top h_first.lt_top aegs.lt_top
      have aegt : MemLp f bN1 (volume.restrict Ω) :=
        ⟨giN, nCZ⟩
      refine ⟨?_, ?_⟩
      · rw [elE]
        exact aegt
      · rw [kCu]
        rw [nCV]
        unfold dLq
        have cxH : 0 ≤ Poincare.Analysis.Sobolev.Weak.cxK d p := Poincare.Analysis.Sobolev.Weak.nCU d p
        have g3B : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
        rw [show ENNReal.ofReal (Poincare.Analysis.Sobolev.Weak.cxK d p * (d : ℝ)) =
            ENNReal.ofReal (Poincare.Analysis.Sobolev.Weak.cxK d p) * (d : ℝ≥0∞) from by
          rw [ENNReal.ofReal_mul cxH, ENNReal.ofReal_natCast]]
        exact jaU
  | succ k ih =>
      intro f hf_compact buG hf
      set K : Set EuN := tsupport f with giO
      have hK_compact : Qk K := hf_compact
      have hK_closed : IsClosed K := isClosed_tsupport f
      have hKΩ : K ⊆ Ω := buG
      have c6F : Poincare.Analysis.Sobolev.Weak.awB aGV f Ω := hf.aDZ
      have h_base :
          ac4 (d := d) 0 bN1 f Ω ∧
            avz (d := d) 0 bN1 f Ω ≤
              ENNReal.ofReal (cXJ 0 d p) *
                avz (d := d) 1 aGV f Ω := by
        have hf1 : ac4 (d := d) 1 aGV f Ω :=
          ac4.le_of_le (Nat.succ_le_succ (Nat.zero_le _)) hf
        have jaU :
            eLpNorm f bN1 (volume.restrict Ω) ≤
              ENNReal.ofReal (Poincare.Analysis.Sobolev.Weak.cxK d p) * (d : ℝ≥0∞) *
                avz (d := d) 1 aGV f Ω := by
          have h := jiW (d := d)
            hp_one cNA asU (f := f) hf1 hf_compact buG
          change eLpNorm f (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)))
            (volume.restrict Ω) ≤ _ at h
          have nCY : cZZ d p = (d : ℝ) * p / ((d : ℝ) - p) := rfl
          rw [show bN1 = ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)) from by
            rw [nCW, nCY]]
          exact h
        have giN : AEStronglyMeasurable f (volume.restrict Ω) :=
          hf.memLp.aestronglyMeasurable
        have nCZ : eLpNorm f bN1 (volume.restrict Ω) < ⊤ := by
          refine lt_of_le_of_lt jaU ?_
          have nC0 : avz (d := d) 1 aGV f Ω < ⊤ :=
            g9V hf1
          refine ENNReal.mul_lt_top ?_ nC0
          exact ENNReal.mul_lt_top
            (ENNReal.ofReal_lt_top) (ENNReal.natCast_lt_top _)
        refine ⟨?_, ?_⟩
        · rw [elE]; exact ⟨giN, nCZ⟩
        · rw [kCu, nCV]
          unfold dLq
          have cxH : 0 ≤ Poincare.Analysis.Sobolev.Weak.cxK d p := Poincare.Analysis.Sobolev.Weak.nCU d p
          rw [show ENNReal.ofReal (Poincare.Analysis.Sobolev.Weak.cxK d p * (d : ℝ)) =
              ENNReal.ofReal (Poincare.Analysis.Sobolev.Weak.cxK d p) * (d : ℝ≥0∞) from by
            rw [ENNReal.ofReal_mul cxH, ENNReal.ofReal_natCast]]
          exact jaU
      let g : Fin d → EuN → ℝ :=
        fun i => K.indicator (afg aGV i f Ω)
      have sct : ∀ i,
          g i = bx3 (d := d) aGV Ω K 1 (fun _ : Fin 1 => i) f := by
        intro i
        change K.indicator (afg aGV i f Ω) = _
        rw [aecm]
      have hg_supp : ∀ i, tsupport (g i) ⊆ K := by
        intro i
        rw [sct i]
        exact nB5 (d := d) hK_closed
          (subset_refl K) 1 (fun _ : Fin 1 => i)
      have aegu : ∀ i, Qa (g i) := by
        intro i
        exact hK_compact.of_isClosed_subset (isClosed_tsupport _) (hg_supp i)
      have aegv : ∀ i, tsupport (g i) ⊆ Ω := fun i => (hg_supp i).trans hKΩ
      have aegw : ∀ i,
          ac4 (d := d) (k + 1) aGV (afg aGV i f Ω) Ω :=
        fun i => hf.bO8 i
      have aegx : ∀ i,
          aNp (d := d) aGV 1 (fun _ : Fin 1 => i) f Ω
            = afg aGV i f Ω := by
        intro i
        rw [cQx]
        simp [dmB]
      have hg_ae : ∀ i,
          g i =ᵐ[volume.restrict Ω] afg aGV i f Ω := by
        intro i
        rw [sct i]
        have h := h7B (d := d) dLr
          asU hK_closed 1 (k + 1 + 1) (by omega : 1 ≤ k + 1 + 1)
          (fun _ : Fin 1 => i) (u := f) hf (subset_refl _)
        rw [aegx] at h
        exact h
      have aegy : ∀ i,
          ac4 (d := d) (k + 1) aGV (g i) Ω := by
        intro i
        exact (bu0 (d := d) dLr asU (hg_ae i)).mpr (aegw i)
      have scu : ∀ i,
          ac4 (d := d) k bN1 (g i) Ω ∧
            avz (d := d) k bN1 (g i) Ω ≤
              ENNReal.ofReal (cXJ k d p) *
                avz (d := d) (k + 1) aGV (g i) Ω :=
        fun i => ih (aegu i) (aegv i) (aegy i)
      have scv : ∀ i,
          ac4 (d := d) k bN1 (afg aGV i f Ω) Ω := by
        intro i
        exact (bu0 (d := d) g3N asU (hg_ae i)).mp (scu i).1
      have aegz : ∀ i,
          avz (d := d) k bN1 (afg aGV i f Ω) Ω =
            avz (d := d) k bN1 (g i) Ω := fun i =>
        (nC1 (d := d) g3N asU (hg_ae i)).symm
      have aegA : ∀ i,
          avz (d := d) (k + 1) aGV (afg aGV i f Ω) Ω =
            avz (d := d) (k + 1) aGV (g i) Ω := fun i =>
        (nC1 (d := d) dLr asU (hg_ae i)).symm
      have nC2 : Poincare.Analysis.Sobolev.Weak.awB bN1 f Ω := by
        refine ⟨?_, ?_⟩
        · exact h_base.1
        · intro i
          refine ⟨afg aGV i f Ω, ?_, ?_⟩
          · exact (scv i).memLp
          · exact aMo c6F i
      have aegB : ac4 (d := d) (k + 1) bN1 f Ω := by
        rw [dwp]
        refine ⟨nC2, ?_⟩
        intro i
        have nC3 : afg bN1 i f Ω
            =ᵐ[volume.restrict Ω] afg aGV i f Ω :=
          kCr (d := d)
            g3N dLr asU nC2 c6F i
        exact (bu0 (d := d) g3N asU nC3).mpr (scv i)
      refine ⟨aegB, ?_⟩
      rw [scq (d := d) k bN1 f Ω]
      have aegC :
          eLpNorm f bN1 (volume.restrict Ω) ≤
            ENNReal.ofReal (dLq d p) *
              avz (d := d) 1 aGV f Ω := by
        have h := h_base.2
        rw [kCu, nCV] at h
        exact h
      have aegD : ∀ i,
          avz (d := d) k bN1 (afg bN1 i f Ω) Ω ≤
            ENNReal.ofReal (cXJ k d p) *
              avz (d := d) (k + 1 + 1) aGV f Ω := by
        intro i
        have nC3 : afg bN1 i f Ω
            =ᵐ[volume.restrict Ω] afg aGV i f Ω :=
          kCr (d := d)
            g3N dLr asU nC2 c6F i
        rw [nC1 (d := d) g3N asU nC3]
        rw [aegz i]
        refine le_trans (scu i).2 ?_
        rw [← aegA i]
        gcongr
        exact aegp (d := d)
          (k + 1) aGV f Ω i
      have nAP :
          ∑ i : Fin d,
            avz (d := d) k bN1 (afg bN1 i f Ω) Ω ≤
          ∑ _i : Fin d,
            ENNReal.ofReal (cXJ k d p) *
              avz (d := d) (k + 1 + 1) aGV f Ω :=
        Finset.sum_le_sum (fun i _ => aegD i)
      have aegE :
          ∑ _i : Fin d,
            ENNReal.ofReal (cXJ k d p) *
              avz (d := d) (k + 1 + 1) aGV f Ω =
            (d : ℝ≥0∞) *
              (ENNReal.ofReal (cXJ k d p) *
                avz (d := d) (k + 1 + 1) aGV f Ω) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [nsmul_eq_mul]
      have aegF : eLpNorm f bN1 (volume.restrict Ω) ≤
          ENNReal.ofReal (dLq d p) *
            avz (d := d) (k + 1 + 1) aGV f Ω := by
        refine le_trans aegC ?_
        gcongr
        exact kCq (d := d) (by omega : 1 ≤ k + 1 + 1)
          (p := aGV) (f := f) (Ω := Ω)
      calc
        eLpNorm f bN1 (volume.restrict Ω) +
            ∑ i : Fin d, avz (d := d) k bN1
              (afg bN1 i f Ω) Ω
          ≤ ENNReal.ofReal (dLq d p) *
              avz (d := d) (k + 1 + 1) aGV f Ω +
              ∑ _i : Fin d,
                ENNReal.ofReal (cXJ k d p) *
                  avz (d := d) (k + 1 + 1) aGV f Ω :=
            add_le_add aegF nAP
        _ = ENNReal.ofReal (dLq d p) *
              avz (d := d) (k + 1 + 1) aGV f Ω +
              (d : ℝ≥0∞) *
                (ENNReal.ofReal (cXJ k d p) *
                  avz (d := d) (k + 1 + 1) aGV f Ω) := by
              rw [aegE]
        _ = (ENNReal.ofReal (dLq d p) +
              (d : ℝ≥0∞) * ENNReal.ofReal (cXJ k d p)) *
            avz (d := d) (k + 1 + 1) aGV f Ω := by
              rw [add_mul, mul_assoc]
        _ = ENNReal.ofReal (cXJ (k + 1) d p) *
            avz (d := d) (k + 1 + 1) aGV f Ω := by
              rw [scr]
              rw [ENNReal.ofReal_add (nCT d p)
                (mul_nonneg (Nat.cast_nonneg _) (scs k d p))]
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              rw [ENNReal.ofReal_natCast]
end dAw
namespace kCv
private lemma aegG
    (n : ℝ) (k : ℕ) (p : ℝ) (hp_pos : 0 < p) (cNA : p < n)
    (hkp : n < (k + 1 : ℝ) * p) :
    n < (k : ℝ) * (n * p / (n - p)) := by
  have hn_pos : 0 < n := lt_of_lt_of_le hp_pos cNA.le
  have aegH : 0 < n - p := by linarith
  have aegI : (k : ℝ) * p > n - p := by
    have : (k + 1 : ℝ) * p = (k : ℝ) * p + p := by ring
    linarith [hkp]
  have h_eq : (k : ℝ) * (n * p / (n - p)) = n * ((k : ℝ) * p) / (n - p) := by
    field_simp
  rw [h_eq]
  rw [lt_div_iff₀ aegH]
  have jaR : n * ((k : ℝ) * p) - n * (n - p) = n * ((k : ℝ) * p - (n - p)) := by
    ring
  nlinarith [aegI, hn_pos]
lemma nC4
    (d : ℕ) (k : ℕ) (p : ℝ) (hp_pos : 0 < p) (cNA : p < (d : ℝ))
    (hkp : (d : ℝ) < (k + 1 : ℝ) * p) :
    (d : ℝ) < (k : ℝ) * ((d : ℝ) * p / ((d : ℝ) - p)) :=
  aegG (d : ℝ) k p hp_pos cNA hkp
end kCv
namespace d1R
def IsRegular (n : ℝ) (p : ℝ) (k : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ k → ((m : ℝ) * p ≠ n)
lemma IsRegular.nC5 {n p : ℝ} {k : ℕ}
    (h : IsRegular n p k) (hk : 1 ≤ k) : p ≠ n := by
  intro hp_eq
  have h1 : ((1 : ℕ) : ℝ) * p ≠ n := h 1 (le_refl 1) hk
  have : (1 : ℝ) * p = p := by ring
  rw [Nat.cast_one] at h1
  rw [this] at h1
  exact h1 hp_eq
lemma IsRegular.nC6
    {n p : ℝ} {k : ℕ}
    (hp_one : 1 ≤ p) (f4A : p < n) (h : IsRegular n p (k + 1)) :
    IsRegular n (n * p / (n - p)) k := by
  intro m hm i7R
  have hp_pos : 0 < p := by linarith
  have hd_pos : 0 < n := lt_of_lt_of_le hp_pos f4A.le
  have g3M : 0 < n - p := by linarith
  have h_succ : ((m + 1 : ℕ) : ℝ) * p ≠ n := h (m + 1) (by omega) (by omega)
  intro h_eq
  have h_eq' : (m : ℝ) * (n * p) = n * (n - p) := by
    have : (m : ℝ) * (n * p / (n - p)) * (n - p) = n * (n - p) := by
      rw [h_eq]
    rw [show (m : ℝ) * (n * p / (n - p)) * (n - p) =
        (m : ℝ) * (n * p) by
      field_simp] at this
    exact this
  have h_eq2 : ((m + 1 : ℕ) : ℝ) * p = n := by
    have h_mul : (m : ℝ) * (n * p) = n * (n - p) := h_eq'
    have hn_ne : n ≠ 0 := hd_pos.ne'
    push_cast
    have : (m : ℝ) * (n * p) + n * p = n * (n - p) + n * p := by rw [h_mul]
    nlinarith [hn_ne]
  exact h_succ h_eq2
end d1R
namespace d1R
private noncomputable def nC7 (n : ℝ) (k : ℕ) : Finset ℝ :=
  (Finset.Icc 1 k).image (fun m : ℕ => n / (m : ℝ))
private lemma aegJ
    {n p : ℝ} {k : ℕ} :
    IsRegular n p k ↔ p ∉ nC7 n k := by
  classical
  unfold IsRegular nC7
  refine ⟨fun h hmem => ?_, fun hnot m nC8 i7R aegK => ?_⟩
  · rw [Finset.mem_image] at hmem
    obtain ⟨m, hm_mem, hm_eq⟩ := hmem
    rw [Finset.mem_Icc] at hm_mem
    obtain ⟨nC8, i7R⟩ := hm_mem
    have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hjp : (m : ℝ) * p = n := by
      have hp_eq : p = n / (m : ℝ) := hm_eq.symm
      rw [hp_eq]; field_simp
    exact h m nC8 i7R hjp
  · apply hnot
    rw [Finset.mem_image]
    refine ⟨m, ?_, ?_⟩
    · rw [Finset.mem_Icc]; exact ⟨nC8, i7R⟩
    · have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      field_simp
      linarith [aegK]
private lemma aegL
    {lb p : ℝ} (scw : lb < p) (S : Finset ℝ) :
    ∃ p' : ℝ, lb < p' ∧ p' < p ∧ p' ∉ S := by
  classical
  set T : Finset ℝ := S.filter (fun x => lb < x ∧ x < p) with fA8
  by_cases hT : T = ∅
  · refine ⟨(lb + p) / 2, by linarith, by linarith, ?_⟩
    intro hmem
    have : (lb + p) / 2 ∈ T := by
      rw [fA8, Finset.mem_filter]
      exact ⟨hmem, by linarith, by linarith⟩
    rw [hT] at this
    exact (Finset.notMem_empty _) this
  · have scx : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
    set M : ℝ := T.max' scx with hM_def
    have scy : M ∈ T := T.max'_mem scx
    have afHx : M < p := (Finset.mem_filter.mp scy).2.2
    have afHy : lb < M := (Finset.mem_filter.mp scy).2.1
    refine ⟨(M + p) / 2, by linarith, by linarith, ?_⟩
    intro hmem
    have aegM : (M + p) / 2 ∈ T := by
      rw [fA8, Finset.mem_filter]
      exact ⟨hmem, by linarith, by linarith⟩
    have h_le : (M + p) / 2 ≤ M := T.le_max' _ aegM
    linarith
lemma nC9
    (n : ℝ) (k : ℕ) (hk : 1 ≤ k) {p : ℝ} (hp_one : 1 < p)
    (hkp : n < (k : ℝ) * p) :
    ∃ p' : ℝ, 1 ≤ p' ∧ p' < p ∧ n < (k : ℝ) * p' ∧
      IsRegular n p' k := by
  classical
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set lb : ℝ := max 1 (n / (k : ℝ)) with nDa
  have aegN : n / (k : ℝ) < p := by
    rw [div_lt_iff₀ hk_pos]; linarith
  have scw : lb < p := by
    rw [nDa, max_lt_iff]; exact ⟨hp_one, aegN⟩
  obtain ⟨p', aegO, aegP, aegQ⟩ :=
    aegL scw (nC7 n k)
  refine ⟨p', ?_, aegP, ?_, ?_⟩
  · have afHz : (1 : ℝ) ≤ lb := by rw [nDa]; exact le_max_left _ _
    linarith
  · have aegR : n / (k : ℝ) ≤ lb := by rw [nDa]; exact le_max_right _ _
    have aegS : n / (k : ℝ) < p' := lt_of_le_of_lt aegR aegO
    rw [div_lt_iff₀ hk_pos] at aegS; linarith
  · exact (aegJ (n := n) (p := p') (k := k)).mpr
      aegQ
end d1R
namespace gus
variable {d : ℕ} [NeZero d]
local notation "EuN" => EuclideanSpace ℝ (Fin d)
open Poincare.Analysis.Sobolev.Euclidean
omit [NeZero d] in
private lemma aegT
    {S K Ω : Set EuN} (hSK : S ⊆ K) :
    Ω \ K ⊆ Ω \ S := fun _ ⟨fA9, aegU⟩ =>
  ⟨fA9, fun h => aegU (hSK h)⟩
omit [NeZero d] in
private lemma aegV
    {Ω : Set EuN} (asU : IsOpen Ω) {S K : Set EuN} (hSK : S ⊆ K)
    (hK_meas : Qj K)
    {g : EuN → ℝ}
    (aegW : g =ᵐ[(MeasureTheory.volume :
        MeasureTheory.Measure EuN).restrict (Ω \ S)] (fun _ : EuN => (0 : ℝ))) :
    g =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure EuN).restrict Ω]
      K.indicator g := by
  classical
  have cxJ : Qj Ω := asU.measurableSet
  have aegX : Qj (Ω \ K) := cxJ.diff hK_meas
  have scz : ∀ᵐ x ∂((MeasureTheory.volume :
      MeasureTheory.Measure EuN).restrict (Ω \ K)), g x = 0 := by
    have h := MeasureTheory.ae_restrict_of_ae_restrict_of_subset
      (s := Ω \ K) (t := Ω \ S)
      (aegT (Ω := Ω) hSK) aegW
    exact h
  rw [MeasureTheory.ae_restrict_iff' aegX] at scz
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' cxJ]
  filter_upwards [scz] with x hx fA9
  by_cases giQ : x ∈ K
  · simp [Set.indicator_of_mem giQ]
  · have aegY : x ∈ Ω \ K := ⟨fA9, giQ⟩
    have : g x = 0 := hx aegY
    simp [Set.indicator_of_notMem giQ, this]
omit [NeZero d] in
private lemma scA
    {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {Ω : Set EuN} (asU : IsOpen Ω)
    {K : Set EuN} (hK_meas : Qj K)
    {f : EuN → ℝ}
    (c6F : Poincare.Analysis.Sobolev.Weak.awB p f Ω)
    (buG : tsupport f ⊆ K) (i : Fin d) :
    afg (d := d) p i f Ω
      =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure EuN).restrict Ω]
      K.indicator (afg (d := d) p i f Ω) := by
  have aegZ :
      afg (d := d) p i f Ω
        =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure EuN).restrict
          (Ω \ tsupport f)] (fun _ : EuN => (0 : ℝ)) :=
    kB5 (d := d) hp_one asU
      c6F i
  exact aegV (Ω := Ω) asU
    (S := tsupport f) (K := K) buG hK_meas aegZ
omit [NeZero d] in
theorem h7A
    (k : ℕ) {Ω : Set EuN} (asU : IsOpen Ω)
    {K : Set EuN} (hK_closed : IsClosed K)
    (aeg0 : MeasureTheory.volume K ≠ ⊤)
    {p p' : ℝ≥0∞} (kCw : 1 ≤ p') (kCx : p' ≤ p)
    {f : EuN → ℝ}
    (buG : tsupport f ⊆ K)
    (hfp : ac4 (d := d) k p f Ω) :
    ac4 (d := d) k p' f Ω := by
  have hp_one : (1 : ℝ≥0∞) ≤ p := le_trans kCw kCx
  have hK_meas : Qj K := hK_closed.measurableSet
  have aeg1 :
      ((MeasureTheory.volume : MeasureTheory.Measure EuN).restrict Ω) K ≠ ⊤ :=
    ne_top_of_le_ne_top aeg0
      (MeasureTheory.Measure.restrict_apply_le _ _)
  have nDb : ∀ {q q' : ℝ≥0∞} (_hq_le : q' ≤ q) {h : EuN → ℝ},
      h =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure EuN).restrict Ω]
        K.indicator h →
      MeasureTheory.MemLp h q
        ((MeasureTheory.volume : MeasureTheory.Measure EuN).restrict Ω) →
      MeasureTheory.MemLp h q'
        ((MeasureTheory.volume : MeasureTheory.Measure EuN).restrict Ω) := by
    intro q q' hq_le h h_eq h_memLp
    have e7w : ∀ x, x ∉ K → K.indicator h x = 0 := fun x hx =>
      Set.indicator_of_notMem hx _
    have aeg2 : MeasureTheory.MemLp (K.indicator h) q
        ((MeasureTheory.volume : MeasureTheory.Measure EuN).restrict Ω) :=
      (MeasureTheory.memLp_congr_ae h_eq).mp h_memLp
    have aeg3 : MeasureTheory.MemLp (K.indicator h) q'
        ((MeasureTheory.volume : MeasureTheory.Measure EuN).restrict Ω) :=
      aeg2.mono_exponent_of_measure_support_ne_top e7w
        aeg1 hq_le
    exact (MeasureTheory.memLp_congr_ae h_eq).mpr aeg3
  have aeg4 : ∀ (g : EuN → ℝ),
      tsupport (K.indicator g) ⊆ K := by
    intro g
    have aeg5 : Function.support (K.indicator g) ⊆ K := by
      intro x hx
      by_contra hxK
      have h_zero : K.indicator g x = 0 := Set.indicator_of_notMem hxK _
      exact (Function.mem_support.mp hx) h_zero
    calc tsupport (K.indicator g)
        = closure (Function.support (K.indicator g)) := rfl
      _ ⊆ closure K := closure_mono aeg5
      _ = K := hK_closed.closure_eq
  have scB : ∀ {h : EuN → ℝ}, tsupport h ⊆ K →
      h =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure EuN).restrict Ω]
        K.indicator h := by
    intro h kCh
    refine MeasureTheory.ae_of_all _ ?_
    intro x
    by_cases giQ : x ∈ K
    · rw [Set.indicator_of_mem giQ]
    · have aeg6 : x ∉ tsupport h := fun hsx => giQ (kCh hsx)
      have aeg7 : h x = 0 := image_eq_zero_of_notMem_tsupport aeg6
      rw [Set.indicator_of_notMem giQ, aeg7]
  induction k generalizing f with
  | zero =>
      rw [elE] at hfp ⊢
      exact nDb kCx (scB buG) hfp
  | succ k ih =>
      rw [dwp] at hfp ⊢
      obtain ⟨c6F, aeg8⟩ := hfp
      have aeg9 := scB buG
      have scC : Poincare.Analysis.Sobolev.Weak.awB p' f Ω := by
        refine ⟨nDb kCx aeg9 c6F.1, ?_⟩
        intro i
        set g : EuN → ℝ := afg (d := d) p i f Ω with hg_def
        have aeha : MeasureTheory.MemLp g p
            ((MeasureTheory.volume : MeasureTheory.Measure EuN).restrict Ω) :=
          aXW (d := d) c6F i
        have cXG : Poincare.Analysis.Sobolev.Weak.aaK i g f Ω :=
          aMo (d := d) c6F i
        have aehb : g =ᵐ[(MeasureTheory.volume :
            MeasureTheory.Measure EuN).restrict Ω] K.indicator g :=
          scA
            (d := d) hp_one asU hK_meas c6F buG i
        exact ⟨g, nDb kCx aehb aeha, cXG⟩
      refine ⟨scC, ?_⟩
      intro i
      set g_p : EuN → ℝ := afg (d := d) p i f Ω with afHA
      have aehc : ac4 (d := d) k p g_p Ω := aeg8 i
      have scD : g_p =ᵐ[(MeasureTheory.volume :
          MeasureTheory.Measure EuN).restrict Ω] K.indicator g_p :=
        scA
          (d := d) hp_one asU hK_meas c6F buG i
      have aehd : tsupport (K.indicator g_p) ⊆ K :=
        aeg4 g_p
      have aehe : ac4 (d := d) k p (K.indicator g_p) Ω :=
        (bu0 (d := d) hp_one asU scD).mp aehc
      have aehf : ac4 (d := d) k p' (K.indicator g_p) Ω :=
        ih aehd aehe
      have aehg : ac4 (d := d) k p' g_p Ω :=
        (bu0 (d := d) kCw asU scD).mpr
          aehf
      have aehh : afg (d := d) p' i f Ω
          =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure EuN).restrict Ω] g_p :=
        Analysis.Sobolev.cYz.jaS.kCr
          (d := d) kCw hp_one asU scC c6F i
      exact (bu0 (d := d) kCw asU aehh).mpr aehg
end gus
end Poincare.Analysis.Sobolev.cYz
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal
namespace Poincare
namespace Analysis
namespace Sobolev
open Poincare.Analysis.Sobolev.Euclidean
namespace dM4
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private lemma aeds (v : E) (i : Fin d) :
    |v i| ≤ ‖v‖ := by
  classical
  have h_sq : (v i) ^ 2 ≤ ∑ j : Fin d, (v j) ^ 2 := by
    have nCx : ∀ j : Fin d, 0 ≤ (v j) ^ 2 := fun j => sq_nonneg _
    have kBL : (v i) ^ 2 = ∑ j ∈ ({i} : Finset (Fin d)), (v j) ^ 2 := by simp
    rw [kBL]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => nCx j)
  have aedt : Real.sqrt ((v i) ^ 2) ≤ Real.sqrt (∑ j : Fin d, (v j) ^ 2) :=
    Real.sqrt_le_sqrt h_sq
  have aedu : Real.sqrt ((v i) ^ 2) = |v i| := Real.sqrt_sq_eq_abs _
  have e7x : ‖v‖ = Real.sqrt (∑ j : Fin d, (v j) ^ 2) := by
    rw [EuclideanSpace.norm_eq v]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Real.norm_eq_abs, sq_abs]
  rw [e7x, ← aedu]
  exact aedt
private def b8B {m : ℕ} (α : Fin m → Fin d) : Fin m → E :=
  fun i => EuclideanSpace.single (α i) 1
omit [NeZero d] in
private lemma aedv {m : ℕ} (α : Fin m → Fin d) (i : Fin m) :
    ‖b8B α i‖ = 1 := by
  simp [b8B]
omit [NeZero d] in
private lemma sbL {m : ℕ} (α : Fin m → Fin d) :
    (∏ i : Fin m, ‖b8B α i‖) = 1 := by
  apply Finset.prod_eq_one
  intros i _; exact aedv α i
omit [NeZero d] in
private lemma aedw (v : E) :
    v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
  classical
  have aedx : (fun i : Fin d => v i) =
      ∑ j : Fin d, (v j) • ((Pi.single j (1 : ℝ)) : Fin d → ℝ) := by
    funext i
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [smul_eq_mul]
    · intro j _ hj
      rw [Pi.smul_apply, Pi.single_apply, if_neg hj.symm, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have aedy : v = WithLp.toLp 2 (fun i : Fin d => v i) := by rfl
  have h_rhs :
      (∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) : E) =
        ∑ j : Fin d, v j • WithLp.toLp 2 ((Pi.single j (1 : ℝ)) : Fin d → ℝ) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rfl
  rw [h_rhs]
  conv_lhs => rw [aedy, aedx]
  rw [show (WithLp.toLp 2 : (Fin d → ℝ) → E) =
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm from rfl]
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [LinearEquiv.map_smul]
omit [NeZero d] in
private theorem aedz
    {m : ℕ} (f : Qo ℝ (fun _ : Fin m => E) ℝ) :
    ‖f‖ ≤ ∑ α : Fin m → Fin d, |f (b8B α)| := by
  classical
  set S : ℝ := ∑ α : Fin m → Fin d, |f (b8B α)| with g3C
  have sbM : 0 ≤ S := Finset.sum_nonneg (fun α _ => abs_nonneg _)
  refine ContinuousMultilinearMap.opNorm_le_bound sbM (fun v => ?_)
  have giB : v = fun i : Fin m => ∑ j : Fin d, (v i j) • EuclideanSpace.single j (1 : ℝ) := by
    funext i; exact aedw (v i)
  conv_lhs => rw [giB]
  have aedA :
      f (fun i : Fin m => ∑ j : Fin d, (v i j) • EuclideanSpace.single j (1 : ℝ)) =
        ∑ α : Fin m → Fin d, f (fun i => (v i (α i)) • EuclideanSpace.single (α i) (1 : ℝ)) := by
    change f.toMultilinearMap (fun i : Fin m => ∑ j : Fin d,
        (v i j) • EuclideanSpace.single j (1 : ℝ)) =
      ∑ α : Fin m → Fin d,
        f.toMultilinearMap (fun i => (v i (α i)) • EuclideanSpace.single (α i) (1 : ℝ))
    exact f.toMultilinearMap.map_sum
      (g := fun (i : Fin m) (j : Fin d) => (v i j) • EuclideanSpace.single j (1 : ℝ))
  rw [aedA]
  refine (norm_sum_le _ _).trans ?_
  have e7x : ∀ α : Fin m → Fin d,
      ‖f (fun i => (v i (α i)) • EuclideanSpace.single (α i) (1 : ℝ))‖ =
        |f (fun i => (v i (α i)) • EuclideanSpace.single (α i) (1 : ℝ))| := by
    intro α; rfl
  rw [Finset.sum_congr rfl (fun α _ => e7x α)]
  have aedB : ∀ (α : Fin m → Fin d),
      f (fun i => (v i (α i)) • EuclideanSpace.single (α i) (1 : ℝ)) =
        (∏ i : Fin m, v i (α i)) • f (b8B α) := by
    intro α
    classical
    have h := f.toMultilinearMap.map_smul_univ
      (fun i : Fin m => v i (α i))
      (fun i : Fin m => EuclideanSpace.single (α i) (1 : ℝ))
    have hb : (fun i : Fin m => EuclideanSpace.single (α i) (1 : ℝ)) = b8B α := rfl
    rw [hb] at h
    change f.toMultilinearMap (fun i => (v i (α i)) • EuclideanSpace.single (α i) (1 : ℝ)) =
      (∏ i : Fin m, v i (α i)) • f.toMultilinearMap (b8B α)
    exact h
  have di4 : ∀ α : Fin m → Fin d,
      |f (fun i => (v i (α i)) • EuclideanSpace.single (α i) (1 : ℝ))| ≤
        |f (b8B α)| * ∏ i : Fin m, ‖v i‖ := by
    intro α
    rw [aedB α, smul_eq_mul, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [Finset.abs_prod]
    apply Finset.prod_le_prod
    · intros; exact abs_nonneg _
    · intros i _
      exact aeds (v i) (α i)
  refine le_trans (Finset.sum_le_sum (fun α _ => di4 α)) ?_
  rw [← Finset.sum_mul]
omit [NeZero d] in
private lemma aedC
    {m : ℕ} (f : Qo ℝ (fun _ : Fin m => E) ℝ)
    (α : Fin m → Fin d) :
    |f (b8B α)| ≤ ‖f‖ := by
  have h := f.le_opNorm (b8B α)
  rw [sbL α, mul_one] at h
  exact h
omit [NeZero d] in
private theorem aedD
    {u : E → ℝ} (hu : Qc ℝ (⊤ : ℕ∞) u) {m : ℕ} (α : Fin m → Fin d) :
    Qc ℝ (⊤ : ℕ∞) (fun y : E => (iteratedFDeriv ℝ m u y) (b8B α)) := by
  classical
  have aedE : Qc ℝ (⊤ : ℕ∞) (fun y : E => iteratedFDeriv ℝ m u y) := by
    have h := hu.iteratedFDeriv_right' (m := (⊤ : ℕ∞)) (i := m)
    simpa using h
  let app : Qo ℝ (fun _ : Fin m => E) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) ℝ (b8B α)
  exact app.contDiff.comp aedE
omit [NeZero d] in
private lemma aedF
    (u : E → ℝ) {m : ℕ} (α : Fin m → Fin d) (y : E) :
    |(iteratedFDeriv ℝ m u y) (b8B α)| ≤ ‖iteratedFDeriv ℝ m u y‖ :=
  aedC _ α
omit [NeZero d] in
private theorem aedG
    {u : E → ℝ} (hu : Qc ℝ (⊤ : ℕ∞) u) {m : ℕ} (α : Fin m → Fin d) (y : E) :
    ‖fderiv ℝ (fun z : E => (iteratedFDeriv ℝ m u z) (b8B α)) y‖ ≤
      ‖iteratedFDeriv ℝ (m + 1) u y‖ := by
  classical
  have aedH :
      Qc ℝ (⊤ : ℕ∞) (fun y : E => iteratedFDeriv ℝ m u y) := by
    have h := hu.iteratedFDeriv_right' (m := (⊤ : ℕ∞)) (i := m)
    simpa using h
  have aedI : DifferentiableAt ℝ
      (fun y : E => iteratedFDeriv ℝ m u y) y :=
    (aedH.differentiable (by simp)).differentiableAt
  set app : Qo ℝ (fun _ : Fin m => E) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) ℝ (b8B α)
  have aedJ :
      (fun z : E => (iteratedFDeriv ℝ m u z) (b8B α)) =
        fun z => app (iteratedFDeriv ℝ m u z) := by
    funext z; rfl
  rw [aedJ]
  have aedK : Qu app app (iteratedFDeriv ℝ m u y) :=
    app.hasFDerivAt
  have aedL :
      Qu (fun z : E => iteratedFDeriv ℝ m u z)
        (fderiv ℝ (fun z : E => iteratedFDeriv ℝ m u z) y) y :=
    aedI.hasFDerivAt
  have h_chain : Qu (fun z : E => app (iteratedFDeriv ℝ m u z))
      (app.comp (fderiv ℝ (fun z : E => iteratedFDeriv ℝ m u z) y)) y :=
    aedK.comp y aedL
  rw [h_chain.fderiv]
  refine (app.opNorm_comp_le _).trans ?_
  have aedM : ‖app‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun c => ?_)
    have h_eval : app c = c (b8B α) := rfl
    rw [h_eval]
    have h := c.le_opNorm (b8B α)
    rw [sbL α, mul_one] at h
    rw [one_mul]
    exact h
  have aedN :
      ‖fderiv ℝ (fun z : E => iteratedFDeriv ℝ m u z) y‖ =
        ‖iteratedFDeriv ℝ (m + 1) u y‖ := norm_fderiv_iteratedFDeriv
  rw [aedN]
  calc ‖app‖ * ‖iteratedFDeriv ℝ (m + 1) u y‖
      ≤ 1 * ‖iteratedFDeriv ℝ (m + 1) u y‖ :=
        mul_le_mul_of_nonneg_right aedM (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ (m + 1) u y‖ := one_mul _
omit [NeZero d] in
private lemma aedO
    (u : E → ℝ) (m : ℕ) {p_e : ℝ≥0∞} {μ : Measure E} (α : Fin m → Fin d) :
    eLpNorm (fun y : E => (iteratedFDeriv ℝ m u y) (b8B α)) p_e μ ≤
      eLpNorm (fun y : E => ‖iteratedFDeriv ℝ m u y‖) p_e μ := by
  apply eLpNorm_mono
  intro y
  rw [Real.norm_eq_abs]
  rw [show ‖‖iteratedFDeriv ℝ m u y‖‖ = ‖iteratedFDeriv ℝ m u y‖ from
    Real.norm_of_nonneg (norm_nonneg _)]
  exact aedF _ _ _
omit [NeZero d] in
private lemma aedP
    {u : E → ℝ} (hu : Qc ℝ (⊤ : ℕ∞) u) (m : ℕ) {p_e : ℝ≥0∞} {μ : Measure E}
    (α : Fin m → Fin d) :
    eLpNorm
      (fun y : E => ‖fderiv ℝ (fun z => (iteratedFDeriv ℝ m u z) (b8B α)) y‖)
      p_e μ ≤
      eLpNorm (fun y : E => ‖iteratedFDeriv ℝ (m + 1) u y‖) p_e μ := by
  apply eLpNorm_mono
  intro y
  rw [show ‖‖fderiv ℝ (fun z => (iteratedFDeriv ℝ m u z) (b8B α)) y‖‖ =
    ‖fderiv ℝ (fun z => (iteratedFDeriv ℝ m u z) (b8B α)) y‖ from
    Real.norm_of_nonneg (norm_nonneg _)]
  rw [show ‖‖iteratedFDeriv ℝ (m + 1) u y‖‖ = ‖iteratedFDeriv ℝ (m + 1) u y‖ from
    Real.norm_of_nonneg (norm_nonneg _)]
  exact aedG hu α y
omit [NeZero d] in
private lemma aedQ
    {p : ℝ} (_hp_pos : 0 < p) {x₀ : E} {R : ℝ} (_hR : 0 < R) (j : ℕ)
    {u : E → ℝ} (hu : Qc ℝ (⊤ : ℕ∞) u) :
    MemLp (fun y : E => ‖iteratedFDeriv ℝ j u y‖) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x₀ R)) := by
  have aedR : Qe (fun y : E => iteratedFDeriv ℝ j u y) := by
    have h := hu.iteratedFDeriv_right' (m := (⊤ : ℕ∞)) (i := j)
    simpa using h.continuous
  have hcont : Qe (fun y : E => ‖iteratedFDeriv ℝ j u y‖) :=
    continuous_norm.comp aedR
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall x₀ R) hcont.continuousOn
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ R)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top
  refine MemLp.of_le_mul (g := fun _ : E => (1 : ℝ)) (c := M) ?_ ?_ ?_
  · exact memLp_const (1 : ℝ)
  · exact hcont.aestronglyMeasurable.restrict
  · refine ae_restrict_iff' measurableSet_ball |>.mpr ?_
    filter_upwards with y hy
    have hy' : y ∈ Metric.closedBall x₀ R := Metric.ball_subset_closedBall hy
    rw [norm_one, mul_one]
    exact hM y hy'
omit [NeZero d] in
private lemma nCy
    {p : ℝ} (hp_pos : 0 < p) {x₀ : E} {R : ℝ} (hR : 0 < R) (j : ℕ)
    {u : E → ℝ} (hu : Qc ℝ (⊤ : ℕ∞) u) :
    eLpNorm (fun y : E => ‖iteratedFDeriv ℝ j u y‖) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x₀ R)) ≠ ⊤ :=
  (aedQ hp_pos hR j hu).eLpNorm_ne_top
theorem sbN
    {p : ℝ} (hp : (d : ℝ) < p)
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : E → ℝ}, Qc ℝ (⊤ : ℕ∞) u →
        ∀ x ∈ Metric.ball x₀ (R / 2),
          ‖iteratedFDeriv ℝ m u x‖ ≤ C *
            ((Finset.range (m + 2)).sum fun j =>
              (eLpNorm (fun z => ‖iteratedFDeriv ℝ j u z‖) (ENNReal.ofReal p)
                (volume.restrict (Metric.ball x₀ R))).toReal) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hp_pos : 0 < p := lt_trans hd_pos hp
  obtain ⟨C₀, e7y, aedS⟩ :=
    aedT (d := d) hp (x₀ := x₀) (R := R) hR
  set N : ℕ := Fintype.card (Fin m → Fin d) with dK1
  refine ⟨(N : ℝ) * C₀, mul_nonneg (Nat.cast_nonneg _) e7y, ?_⟩
  intro u hu x hx
  set g : (Fin m → Fin d) → (E → ℝ) :=
    fun α y => (iteratedFDeriv ℝ m u y) (b8B α) with hg_def
  have aedU : ∀ α, Qc ℝ (⊤ : ℕ∞) (g α) := fun α =>
    aedD hu α
  have aedV : ∀ α : Fin m → Fin d,
      ‖g α x‖ ≤ C₀ * (
        (eLpNorm (g α) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x₀ R))).toReal +
        (eLpNorm (fun z => ‖fderiv ℝ (g α) z‖) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x₀ R))).toReal) := fun α =>
    aedS (aedU α) x hx
  set Nm : ℝ := (eLpNorm (fun z => ‖iteratedFDeriv ℝ m u z‖) (ENNReal.ofReal p)
    (volume.restrict (Metric.ball x₀ R))).toReal with aedW
  set Nm1 : ℝ := (eLpNorm (fun z => ‖iteratedFDeriv ℝ (m + 1) u z‖) (ENNReal.ofReal p)
    (volume.restrict (Metric.ball x₀ R))).toReal with aedX
  have afG3 : 0 ≤ Nm := ENNReal.toReal_nonneg
  have afG4 : 0 ≤ Nm1 := ENNReal.toReal_nonneg
  have aedY : eLpNorm (fun z => ‖iteratedFDeriv ℝ m u z‖) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x₀ R)) ≠ ⊤ :=
    nCy hp_pos hR m hu
  have aedZ : eLpNorm (fun z => ‖iteratedFDeriv ℝ (m + 1) u z‖) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x₀ R)) ≠ ⊤ :=
    nCy hp_pos hR (m + 1) hu
  have aed0 : ∀ α : Fin m → Fin d, ‖g α x‖ ≤ C₀ * (Nm + Nm1) := by
    intro α
    refine (aedV α).trans ?_
    apply mul_le_mul_of_nonneg_left _ e7y
    have h1 :
        (eLpNorm (g α) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x₀ R))).toReal ≤ Nm := by
      apply ENNReal.toReal_mono aedY
      exact aedO u m α
    have h2 :
        (eLpNorm (fun z => ‖fderiv ℝ (g α) z‖) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x₀ R))).toReal ≤ Nm1 := by
      apply ENNReal.toReal_mono aedZ
      exact aedP hu m α
    linarith
  have d1L : ‖iteratedFDeriv ℝ m u x‖ ≤ ∑ α : Fin m → Fin d, |g α x| :=
    aedz (iteratedFDeriv ℝ m u x)
  have sbO :
      ∑ α : Fin m → Fin d, ‖g α x‖ ≤ (N : ℝ) * (C₀ * (Nm + Nm1)) := by
    have aed1 : ∀ α : Fin m → Fin d, ‖g α x‖ ≤ C₀ * (Nm + Nm1) :=
      aed0
    have elB : ∑ α : Fin m → Fin d, ‖g α x‖ ≤
        ∑ _α : Fin m → Fin d, C₀ * (Nm + Nm1) :=
      Finset.sum_le_sum (fun α _ => aed1 α)
    have nCz : ∑ _α : Fin m → Fin d, C₀ * (Nm + Nm1) =
        (N : ℝ) * (C₀ * (Nm + Nm1)) := by
      rw [Finset.sum_const, dK1, Finset.card_univ]
      ring
    rw [nCz] at elB
    exact elB
  have nBr : ∑ α : Fin m → Fin d, |g α x| = ∑ α : Fin m → Fin d, ‖g α x‖ := by
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rfl
  rw [← nBr] at sbO
  have bpN : ‖iteratedFDeriv ℝ m u x‖ ≤ (N : ℝ) * (C₀ * (Nm + Nm1)) :=
    le_trans d1L sbO
  set total : ℝ :=
    (Finset.range (m + 2)).sum fun j =>
      (eLpNorm (fun z => ‖iteratedFDeriv ℝ j u z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball x₀ R))).toReal with aed2
  have afG5 : 0 ≤ total :=
    Finset.sum_nonneg (fun j _ => ENNReal.toReal_nonneg)
  have aed3 : Nm + Nm1 ≤ total := by
    have aed4 :
        Nm + Nm1 =
          ((eLpNorm (fun z => ‖iteratedFDeriv ℝ m u z‖) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x₀ R))).toReal +
           (eLpNorm (fun z => ‖iteratedFDeriv ℝ (m + 1) u z‖) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x₀ R))).toReal) := by
      rw [aedW, aedX]
    rw [aed4]
    set f : ℕ → ℝ := fun j => (eLpNorm (fun z => ‖iteratedFDeriv ℝ j u z‖)
      (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R))).toReal with aed5
    have h_split : (Finset.range (m + 2)).sum f =
        f m + f (m + 1) +
          (((Finset.range (m + 2)).erase m).erase (m + 1)).sum f := by
      have hm_mem : m ∈ Finset.range (m + 2) := by
        rw [Finset.mem_range]; omega
      have aed6 : m + 1 ∈ Finset.range (m + 2) := by
        rw [Finset.mem_range]; omega
      have aed7 : m + 1 ∈ ((Finset.range (m + 2)).erase m) := by
        rw [Finset.mem_erase]; exact ⟨by omega, aed6⟩
      rw [← Finset.sum_erase_add _ _ hm_mem]
      rw [← Finset.sum_erase_add _ _ aed7]
      ring
    rw [aed2]
    have aed8 :
        (Finset.range (m + 2)).sum (fun j =>
          (eLpNorm (fun z => ‖iteratedFDeriv ℝ j u z‖) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x₀ R))).toReal) = (Finset.range (m + 2)).sum f := rfl
    rw [aed8, h_split]
    have aed9 : 0 ≤
        (((Finset.range (m + 2)).erase m).erase (m + 1)).sum f :=
      Finset.sum_nonneg (fun j _ => ENNReal.toReal_nonneg)
    have hf_m : f m = Nm := rfl
    have afG6 : f (m + 1) = Nm1 := rfl
    linarith [aed9]
  have aeea : 0 ≤ (N : ℝ) * C₀ := mul_nonneg (Nat.cast_nonneg _) e7y
  have bVs :
      (N : ℝ) * (C₀ * (Nm + Nm1)) ≤ ((N : ℝ) * C₀) * total := by
    have aeeb : (N : ℝ) * (C₀ * (Nm + Nm1)) = ((N : ℝ) * C₀) * (Nm + Nm1) := by ring
    rw [aeeb]
    exact mul_le_mul_of_nonneg_left aed3 aeea
  exact le_trans bpN bVs
omit [NeZero d] in
private theorem aeec
    {x₀ : E} {R : ℝ} (hR : 0 < R) :
    ∃ η : E → ℝ,
      Qc ℝ (⊤ : ℕ∞) η ∧
      Qa η ∧
      Set.range η ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ Metric.closedBall x₀ (3 * R / 4), η x = 1) ∧
      tsupport η ⊆ Metric.closedBall x₀ (7 * R / 8) := by
  classical
  have hδ_pos : (0 : ℝ) < R / 16 := by linarith
  have aeed : IsClosed (Metric.closedBall x₀ (3 * R / 4)) :=
    Metric.isClosed_closedBall
  have aeee : IsOpen (Metric.thickening (R / 16) (Metric.closedBall x₀ (3 * R / 4))) :=
    isOpen_thickening
  have aJ4 : Metric.closedBall x₀ (3 * R / 4) ⊆
      Metric.thickening (R / 16) (Metric.closedBall x₀ (3 * R / 4)) :=
    Metric.self_subset_thickening hδ_pos _
  rcases exists_contMDiff_support_eq_eq_one_iff
      (I := modelWithCornersSelf ℝ E)
      (s := Metric.thickening (R / 16) (Metric.closedBall x₀ (3 * R / 4)))
      (t := Metric.closedBall x₀ (3 * R / 4))
      aeee aeed aJ4 with
    ⟨η, bBH, blX, dLi, e7o⟩
  have sbP :
      tsupport η ⊆ Metric.closedBall x₀ (7 * R / 8) := by
    have afG7 : 3 * R / 4 + R / 16 ≤ 7 * R / 8 := by linarith
    have h_closed : IsClosed (Metric.closedBall x₀ (7 * R / 8)) :=
      Metric.isClosed_closedBall
    rw [tsupport, dLi]
    refine closure_minimal ?_ h_closed
    intro y hy
    rw [Metric.mem_thickening_iff] at hy
    rcases hy with ⟨z, hz_mem, hyz⟩
    rw [Metric.mem_closedBall] at hz_mem ⊢
    calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle _ _ _
      _ ≤ R / 16 + 3 * R / 4 := by
          have sbQ : dist y z ≤ R / 16 := le_of_lt hyz
          linarith
      _ ≤ 7 * R / 8 := by linarith
  refine ⟨η, contMDiff_iff_contDiff.mp bBH, ?_, blX, ?_, sbP⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (x := x₀) (7 * R / 8)) ?_
    exact (subset_tsupport _).trans sbP
  · intro x hx
    exact (e7o x).1 hx
omit [NeZero d] in
private theorem aeef
    {x₀ : E} {R : ℝ} (hR : 0 < R) :
    ∃ ψ : E → ℝ,
      Qc ℝ (⊤ : ℕ∞) ψ ∧
      Qa ψ ∧
      Set.range ψ ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ Metric.closedBall x₀ (R / 4), ψ x = 1) ∧
      tsupport ψ ⊆ Metric.closedBall x₀ (R / 3) := by
  classical
  have hδ_pos : (0 : ℝ) < R / 24 := by linarith
  have hclosed : IsClosed (Metric.closedBall x₀ (R / 4)) := Metric.isClosed_closedBall
  have nCA : IsOpen (Metric.thickening (R / 24) (Metric.closedBall x₀ (R / 4))) :=
    isOpen_thickening
  have hsub : Metric.closedBall x₀ (R / 4) ⊆
      Metric.thickening (R / 24) (Metric.closedBall x₀ (R / 4)) :=
    Metric.self_subset_thickening hδ_pos _
  rcases exists_contMDiff_support_eq_eq_one_iff
      (I := modelWithCornersSelf ℝ E)
      (s := Metric.thickening (R / 24) (Metric.closedBall x₀ (R / 4)))
      (t := Metric.closedBall x₀ (R / 4))
      nCA hclosed hsub with
    ⟨ψ, bsg, aeeg, aeeh, aeei⟩
  have jaH :
      tsupport ψ ⊆ Metric.closedBall x₀ (R / 3) := by
    have aeej : IsClosed (Metric.closedBall x₀ (R / 3)) := Metric.isClosed_closedBall
    rw [tsupport, aeeh]
    refine closure_minimal ?_ aeej
    intro y hy
    rw [Metric.mem_thickening_iff] at hy
    rcases hy with ⟨z, hz_mem, hyz⟩
    rw [Metric.mem_closedBall] at hz_mem ⊢
    calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle _ _ _
      _ ≤ R / 24 + R / 4 := by
          have sbQ : dist y z ≤ R / 24 := le_of_lt hyz
          linarith
      _ ≤ R / 3 := by linarith
  refine ⟨ψ, contMDiff_iff_contDiff.mp bsg, ?_, aeeg, ?_, jaH⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (x := x₀) (R / 3)) ?_
    exact (subset_tsupport _).trans jaH
  · intro x hx
    exact (aeei x).1 hx
omit [NeZero d] in
private lemma sbR
    {η : E → ℝ} (hη : Qc ℝ (⊤ : ℕ∞) η) (beN : Qa η)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ∀ j ≤ m, ‖iteratedFDeriv ℝ j η x‖ ≤ C := by
  classical
  have elG : ∀ j, ∃ Cj : ℝ, 0 ≤ Cj ∧
      ∀ x : E, ‖iteratedFDeriv ℝ j η x‖ ≤ Cj := by
    intro j
    have h_smooth : Qc ℝ (⊤ : ℕ∞) (fun x => iteratedFDeriv ℝ j η x) := by
      have h := hη.iteratedFDeriv_right' (m := (⊤ : ℕ∞)) (i := j)
      simpa using h
    have h_supp : Qa (fun x => iteratedFDeriv ℝ j η x) :=
      beN.iteratedFDeriv (𝕜 := ℝ) j
    obtain ⟨M, hM⟩ := h_supp.exists_bound_of_continuous h_smooth.continuous
    refine ⟨max 0 M, le_max_left _ _, ?_⟩
    intro x
    exact (hM x).trans (le_max_right _ _)
  let Cj : ℕ → ℝ := fun j => Classical.choose (elG j)
  have nCB : ∀ j, 0 ≤ Cj j := fun j => (Classical.choose_spec (elG j)).1
  have nCC : ∀ j, ∀ x : E, ‖iteratedFDeriv ℝ j η x‖ ≤ Cj j := fun j =>
    (Classical.choose_spec (elG j)).2
  have h_nonempty : (Finset.range (m + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  let C : ℝ := (Finset.range (m + 1)).sup' h_nonempty Cj
  have fA4 : ∀ j ∈ Finset.range (m + 1), Cj j ≤ C := fun j hj =>
    Finset.le_sup' Cj hj
  have cxH : 0 ≤ C :=
    le_trans (nCB 0) (fA4 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  refine ⟨C, cxH, ?_⟩
  intro x j hj
  have hj_mem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact le_trans (nCC j x) (fA4 j hj_mem)
private theorem aeek
    {p : ℝ} (hp : (d : ℝ) < p)
    {x₀ : E} {R : ℝ} (hR : 0 < R) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f g : E → ℝ}, Qc ℝ (⊤ : ℕ∞) f → Qa f →
        tsupport f ⊆ Metric.ball x₀ R →
        Qc ℝ (⊤ : ℕ∞) g → Qa g →
        tsupport g ⊆ Metric.ball x₀ R →
        ∀ x ∈ Metric.ball x₀ (R / 2),
          ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j (fun y => f y - g y) x‖ ≤ C *
            (avz (d := d) (m + 1) (ENNReal.ofReal p) (fun y => f y - g y)
              (Metric.ball x₀ R)).toReal := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hp_pos : 0 < p := lt_trans hd_pos hp
  have hp_one : 1 ≤ p := by
    have dLo : (1 : ℝ) ≤ d :=
      by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
    linarith
  have dLp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp_one
  have asU : IsOpen (Metric.ball x₀ R) := Metric.isOpen_ball
  have elG : ∀ j, ∃ Cj : ℝ, 0 ≤ Cj ∧
      ∀ {h : E → ℝ}, Qc ℝ (⊤ : ℕ∞) h →
        ∀ x ∈ Metric.ball x₀ (R / 2),
          ‖iteratedFDeriv ℝ j h x‖ ≤ Cj *
            ((Finset.range (j + 2)).sum fun i =>
              (eLpNorm (fun z => ‖iteratedFDeriv ℝ i h z‖) (ENNReal.ofReal p)
                (volume.restrict (Metric.ball x₀ R))).toReal) := fun j =>
    sbN (d := d) hp (x₀ := x₀) hR j
  let elH : ℕ → ℝ := fun j => Classical.choose (elG j)
  have sbS : ∀ j, 0 ≤ elH j := fun j => (Classical.choose_spec (elG j)).1
  have aeel : ∀ j {h : E → ℝ}, Qc ℝ (⊤ : ℕ∞) h →
      ∀ x ∈ Metric.ball x₀ (R / 2),
        ‖iteratedFDeriv ℝ j h x‖ ≤ elH j *
          ((Finset.range (j + 2)).sum fun i =>
            (eLpNorm (fun z => ‖iteratedFDeriv ℝ i h z‖) (ENNReal.ofReal p)
              (volume.restrict (Metric.ball x₀ R))).toReal) := fun j _ hh =>
    (Classical.choose_spec (elG j)).2 hh
  have h_nonempty : (Finset.range (m + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  let C : ℝ := (Finset.range (m + 1)).sup' h_nonempty elH
  have fA4 : ∀ j ∈ Finset.range (m + 1), elH j ≤ C := fun j hj =>
    Finset.le_sup' elH hj
  have cxH : 0 ≤ C :=
    le_trans (sbS 0) (fA4 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  refine ⟨C, cxH, ?_⟩
  intro f g bMa g3J buG buL jaE hg_supp x hx j hj
  set h : E → ℝ := fun y => f y - g y with aeem
  have kCg : Qc ℝ (⊤ : ℕ∞) h := bMa.sub buL
  have sbT : Qa h := g3J.sub jaE
  have kCh : tsupport h ⊆ Metric.ball x₀ R := by
    have aeen : tsupport h ⊆ tsupport f ∪ tsupport g := by
      refine closure_minimal ?_ (isClosed_tsupport _ |>.union (isClosed_tsupport _))
      intro y hy
      simp only [Function.mem_support, ne_eq] at hy
      by_contra hyne
      rw [Set.mem_union] at hyne
      push Not at hyne
      obtain ⟨hyf', hyg'⟩ := hyne
      have hf_zero : f y = 0 := image_eq_zero_of_notMem_tsupport hyf'
      have hg_zero : g y = 0 := image_eq_zero_of_notMem_tsupport hyg'
      apply hy
      change f y - g y = 0
      rw [hf_zero, hg_zero]; ring
    exact aeen.trans (Set.union_subset buG hg_supp)
  have hj_mem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have aeer := aeel j kCg x hx
  set S : ℝ := (Finset.range (j + 2)).sum fun i =>
    (eLpNorm (fun z => ‖iteratedFDeriv ℝ i h z‖) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x₀ R))).toReal with g3C
  have sbM : 0 ≤ S := Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hh_W : ac4 (d := d) (m + 1) (ENNReal.ofReal p) h (Metric.ball x₀ R) :=
    enY (d := d) asU kCg sbT
      kCh dLp (m + 1)
  have aeet : avz (d := d) (m + 1) (ENNReal.ofReal p) h
      (Metric.ball x₀ R) < ⊤ := g9V hh_W
  set N : ℝ := (avz (d := d) (m + 1) (ENNReal.ofReal p) h
    (Metric.ball x₀ R)).toReal with dK1
  have elz : 0 ≤ N := ENNReal.toReal_nonneg
  have h_bridge :=
    sbU (d := d) asU dLp (m + 1)
      kCg sbT kCh
  have afG8 : j + 2 ≤ m + 2 := by omega
  have aeeu :
      S ≤ ((Finset.range (m + 2)).sum fun i =>
        (eLpNorm (fun z => ‖iteratedFDeriv ℝ i h z‖) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x₀ R))).toReal) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk ⊢
      omega
    · intros; exact ENNReal.toReal_nonneg
  have aeev : ∀ i ∈ Finset.range (m + 2),
      eLpNorm (fun z => ‖iteratedFDeriv ℝ i h z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball x₀ R)) ≠ ⊤ := fun i _ =>
    nCy hp_pos hR i kCg
  have aeew :
      ((Finset.range (m + 2)).sum fun i =>
        (eLpNorm (fun z => ‖iteratedFDeriv ℝ i h z‖) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x₀ R))).toReal) =
      ((Finset.range (m + 2)).sum fun i =>
        eLpNorm (fun z => ‖iteratedFDeriv ℝ i h z‖) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x₀ R))).toReal := by
    rw [← ENNReal.toReal_sum aeev]
  have aeex :
      ((Finset.range (m + 2)).sum fun i =>
        (eLpNorm (fun z => ‖iteratedFDeriv ℝ i h z‖) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x₀ R))).toReal) ≤ N := by
    rw [aeew]
    exact ENNReal.toReal_mono aeet.ne h_bridge
  have sbV : 0 ≤ elH j := sbS j
  have bpN : ‖iteratedFDeriv ℝ j h x‖ ≤ elH j * S := aeer
  have bVs : elH j * S ≤ C * N := by
    calc elH j * S
        ≤ elH j * ((Finset.range (m + 2)).sum fun i =>
          (eLpNorm (fun z => ‖iteratedFDeriv ℝ i h z‖) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x₀ R))).toReal) := by
          exact mul_le_mul_of_nonneg_left aeeu sbV
      _ ≤ elH j * N := mul_le_mul_of_nonneg_left aeex sbV
      _ ≤ C * N := mul_le_mul_of_nonneg_right (fA4 j hj_mem) elz
  exact le_trans bpN bVs
private theorem aeey
    {p : ℝ} (hp : (d : ℝ) < p)
    {x₀ : E} {R : ℝ} (hR : 0 < R) (m : ℕ)
    {u : E → ℝ}
    (hu : ac4 (d := d) (m + 1) (ENNReal.ofReal p) u (Metric.ball x₀ R)) :
    ∃ (χ : E → ℝ) (φ : ℕ → E → ℝ),
      Qc ℝ (⊤ : ℕ∞) χ ∧
      Qa χ ∧
      Set.range χ ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ Metric.closedBall x₀ (3 * R / 4), χ x = 1) ∧
      tsupport χ ⊆ Metric.closedBall x₀ (7 * R / 8) ∧
      ac4 (d := d) (m + 1) (ENNReal.ofReal p) (fun x => χ x * u x)
        (Metric.ball x₀ R) ∧
      tsupport (fun x => χ x * u x) ⊆ Metric.closedBall x₀ (7 * R / 8) ∧
      Qa (fun x => χ x * u x) ∧
      (∀ n, Qc ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, Qa (φ n)) ∧
      (∀ n, tsupport (φ n) ⊆ Metric.ball x₀ R) ∧
      (∀ n, avz (d := d) (m + 1) (ENNReal.ofReal p)
        (fun x => χ x * u x - φ n x) (Metric.ball x₀ R) ≤
          ENNReal.ofReal (1 / (n + 1 : ℝ))) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hp_pos : 0 < p := lt_trans hd_pos hp
  have hp_one : 1 ≤ p := by
    have dLo : (1 : ℝ) ≤ d :=
      by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
    linarith
  have dLp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp_one
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have asU : IsOpen (Metric.ball x₀ R) := Metric.isOpen_ball
  obtain ⟨χ, dwo, eGg, kCi, dLn, jaI⟩ :=
    aeec (x₀ := x₀) hR
  obtain ⟨Cχ, afG9, aeeA⟩ :=
    sbR dwo eGg (m + 1)
  have e7v : ac4 (d := d) (m + 1) (ENNReal.ofReal p) (fun x => χ x * u x)
      (Metric.ball x₀ R) :=
    ac4.nCD (d := d) (m + 1) dLp asU dwo
      (C := Cχ) (fun j hj x _ => aeeA x j hj) hu
  have elD : tsupport (fun x => χ x * u x) ⊆ Metric.closedBall x₀ (7 * R / 8) := by
    have aeeB : tsupport (fun x => χ x * u x) ⊆ tsupport χ := by
      refine closure_mono ?_
      intro y hy
      simp only [Function.mem_support, ne_eq] at hy ⊢
      intro hyne
      apply hy
      rw [hyne, zero_mul]
    exact aeeB.trans jaI
  have aeeC : Metric.closedBall x₀ (7 * R / 8) ⊆ Metric.ball x₀ R := by
    intro z hz; rw [Metric.mem_closedBall] at hz; rw [Metric.mem_ball]; linarith
  have aeeD : tsupport (fun x => χ x * u x) ⊆ Metric.ball x₀ R :=
    elD.trans aeeC
  have kCj : Qa (fun x => χ x * u x) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (x := x₀) (7 * R / 8)) ?_
    exact (subset_tsupport _).trans elD
  have di8 : ∀ n : ℕ, ∃ φₙ : E → ℝ,
      Qc ℝ (⊤ : ℕ∞) φₙ ∧
      Qa φₙ ∧
      tsupport φₙ ⊆ Metric.ball x₀ R ∧
      avz (d := d) (m + 1) (ENNReal.ofReal p)
        (fun x => χ x * u x - φₙ x) (Metric.ball x₀ R) ≤
          ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
    intro n
    have hε_pos : 0 < (1 / (n + 1 : ℝ)) := by
      apply div_pos
      · norm_num
      · exact_mod_cast Nat.zero_lt_succ n
    obtain ⟨φn, aeeF, aeeG, aeeH, aeeI⟩ :=
      ac4.sbK (d := d) asU (m + 1) (ENNReal.ofReal p)
        dLp hp_top e7v kCj aeeD _ hε_pos
    exact ⟨φn, aeeF, aeeG, aeeH, aeeI⟩
  let φ : ℕ → E → ℝ := fun n => Classical.choose (di8 n)
  have aBv : ∀ n, Qc ℝ (⊤ : ℕ∞) (φ n) := fun n =>
    (Classical.choose_spec (di8 n)).1
  have giP : ∀ n, Qa (φ n) := fun n =>
    (Classical.choose_spec (di8 n)).2.1
  have aBu : ∀ n, tsupport (φ n) ⊆ Metric.ball x₀ R := fun n =>
    (Classical.choose_spec (di8 n)).2.2.1
  have fA5 : ∀ n, avz (d := d) (m + 1) (ENNReal.ofReal p)
      (fun x => χ x * u x - φ n x) (Metric.ball x₀ R) ≤
        ENNReal.ofReal (1 / (n + 1 : ℝ)) := fun n =>
    (Classical.choose_spec (di8 n)).2.2.2
  exact ⟨χ, φ, dwo, eGg, kCi, dLn, jaI,
    e7v, elD, kCj,
    aBv, giP, aBu, fA5⟩
omit [NeZero d] in
private lemma aeeJ
    {ψ : E → ℝ} (bsg : Qc ℝ (⊤ : ℕ∞) ψ)
    (cXH : Qa ψ)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : E → ℝ}, Qc ℝ (⊤ : ℕ∞) f →
        ∀ x : E, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j (fun y => ψ y * f y) x‖ ≤
            C * ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i f x‖ := by
  classical
  obtain ⟨Cψ, sbW, aeeK⟩ :=
    sbR bsg cXH m
  have aeeL : ∀ n i : ℕ, ((n.choose i : ℕ) : ℝ) ≤ 2 ^ n := by
    intro n i
    exact_mod_cast Nat.choose_le_two_pow n i
  refine ⟨Cψ * 2 ^ m, mul_nonneg sbW (by positivity), ?_⟩
  intro f hf x j hj
  have aeeM : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := by simpa using bsg
  have hf_top : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by simpa using hf
  have aeeN : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    have h : (j : ℕ∞) ≤ (⊤ : ℕ∞) := le_top
    exact_mod_cast h
  have nCE : ‖iteratedFDeriv ℝ j (fun y => ψ y * f y) x‖ ≤
      ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ x‖ * ‖iteratedFDeriv ℝ (j - i) f x‖ :=
    norm_iteratedFDeriv_mul_le (𝕜 := ℝ)
      (n := j) (f := ψ) (g := f) (x := x) (N := ((⊤ : ℕ∞) : WithTop ℕ∞))
      aeeM hf_top aeeN
  refine nCE.trans ?_
  have di4 : ∀ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ x‖ * ‖iteratedFDeriv ℝ (j - i) f x‖ ≤
      (2 ^ m * Cψ) * ‖iteratedFDeriv ℝ (j - i) f x‖ := by
    intro i hi
    rw [Finset.mem_range] at hi
    have aeeO : i ≤ j := Nat.lt_succ_iff.mp hi
    have aeeP : ‖iteratedFDeriv ℝ i ψ x‖ ≤ Cψ :=
      aeeK x i (le_trans aeeO hj)
    have aeeQ : ((j.choose i : ℕ) : ℝ) ≤ 2 ^ m := by
      have h1 : ((j.choose i : ℕ) : ℝ) ≤ 2 ^ j := aeeL j i
      have h2 : (2 : ℝ) ^ j ≤ 2 ^ m :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
      exact le_trans h1 h2
    have cFG : ((j.choose i : ℕ) : ℝ) * ‖iteratedFDeriv ℝ i ψ x‖ ≤ 2 ^ m * Cψ := by
      have h1 : ((j.choose i : ℕ) : ℝ) * ‖iteratedFDeriv ℝ i ψ x‖ ≤
          ((j.choose i : ℕ) : ℝ) * Cψ :=
        mul_le_mul_of_nonneg_left aeeP (by positivity)
      have h2 : ((j.choose i : ℕ) : ℝ) * Cψ ≤ 2 ^ m * Cψ :=
        mul_le_mul_of_nonneg_right aeeQ sbW
      exact le_trans h1 h2
    exact mul_le_mul_of_nonneg_right cFG (norm_nonneg _)
  have aeeR : ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ (j - i) f x‖ =
      ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i f x‖ := by
    refine Finset.sum_nbij' (fun i : ℕ => j - i) (fun i : ℕ => j - i)
      (fun i hi => by simp only [Finset.mem_range] at hi ⊢; omega)
      (fun i hi => by simp only [Finset.mem_range] at hi ⊢; omega)
      (fun i hi => by simp only [Finset.mem_range] at hi; omega)
      (fun i hi => by simp only [Finset.mem_range] at hi; omega)
      (fun _ _ => rfl)
  have afHa : 0 ≤ (2 : ℝ) ^ m * Cψ := by positivity
  calc ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ x‖ * ‖iteratedFDeriv ℝ (j - i) f x‖
      ≤ ∑ i ∈ Finset.range (j + 1),
          (2 ^ m * Cψ) * ‖iteratedFDeriv ℝ (j - i) f x‖ := Finset.sum_le_sum di4
    _ = (2 ^ m * Cψ) *
          ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ (j - i) f x‖ := by
        rw [Finset.mul_sum]
    _ = (2 ^ m * Cψ) *
          ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i f x‖ := by
        rw [aeeR]
    _ = (Cψ * 2 ^ m) *
          ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i f x‖ := by ring
private theorem aeeS
    {p : ℝ} (hp : (d : ℝ) < p)
    {x₀ : E} {R : ℝ} (hR : 0 < R) (m : ℕ)
    {ψ : E → ℝ} (bsg : Qc ℝ (⊤ : ℕ∞) ψ)
    (cXH : Qa ψ)
    (nCF : tsupport ψ ⊆ Metric.ball x₀ (R / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f g : E → ℝ}, Qc ℝ (⊤ : ℕ∞) f → Qa f →
        tsupport f ⊆ Metric.ball x₀ R →
        Qc ℝ (⊤ : ℕ∞) g → Qa g →
        tsupport g ⊆ Metric.ball x₀ R →
        ∀ x : E, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j (fun y => ψ y * (f y - g y)) x‖ ≤ C *
            (avz (d := d) (m + 1) (ENNReal.ofReal p) (fun y => f y - g y)
              (Metric.ball x₀ R)).toReal := by
  classical
  obtain ⟨elI, aeeT, aeeU⟩ :=
    aeek (d := d) hp hR m
  obtain ⟨fA6, sbX, aeeV⟩ :=
    aeeJ (d := d) bsg cXH m
  refine ⟨fA6 * (m + 1 : ℕ) * elI,
    by positivity, ?_⟩
  intro f g bMa g3J buG buL jaE hg_supp x j hj
  by_cases sbY : x ∈ tsupport ψ
  · have kCk : x ∈ Metric.ball x₀ (R / 2) := nCF sbY
    have aeeW : Qc ℝ (⊤ : ℕ∞) (fun y => f y - g y) := bMa.sub buL
    have nCE := aeeV aeeW x j hj
    refine nCE.trans ?_
    have di4 : ∀ i ∈ Finset.range (j + 1),
        ‖iteratedFDeriv ℝ i (fun y => f y - g y) x‖ ≤ elI *
          (avz (d := d) (m + 1) (ENNReal.ofReal p) (fun y => f y - g y)
            (Metric.ball x₀ R)).toReal := by
      intro i hi
      rw [Finset.mem_range] at hi
      have aeeX : i ≤ m := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le hi (Nat.succ_le_succ hj))
      exact aeeU bMa g3J buG buL jaE hg_supp x kCk i aeeX
    set e7z : ℝ :=
      (avz (d := d) (m + 1) (ENNReal.ofReal p) (fun y => f y - g y)
        (Metric.ball x₀ R)).toReal with afHb
    have aeeY : 0 ≤ e7z := ENNReal.toReal_nonneg
    have elB : ∑ i ∈ Finset.range (j + 1),
        ‖iteratedFDeriv ℝ i (fun y => f y - g y) x‖ ≤
        ∑ _i ∈ Finset.range (j + 1), elI * e7z :=
      Finset.sum_le_sum di4
    have nCz : ∑ _i ∈ Finset.range (j + 1), elI * e7z =
        ((j + 1 : ℕ) : ℝ) * (elI * e7z) := by
      rw [Finset.sum_const, Finset.card_range]
      push_cast
      ring
    calc fA6 * ∑ i ∈ Finset.range (j + 1),
            ‖iteratedFDeriv ℝ i (fun y => f y - g y) x‖
        ≤ fA6 * (∑ _i ∈ Finset.range (j + 1), elI * e7z) :=
          mul_le_mul_of_nonneg_left elB sbX
      _ = fA6 * (((j + 1 : ℕ) : ℝ) * (elI * e7z)) := by rw [nCz]
      _ = (fA6 * ((j + 1 : ℕ) : ℝ)) * (elI * e7z) := by ring
      _ ≤ (fA6 * ((m + 1 : ℕ) : ℝ)) * (elI * e7z) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg aeeT aeeY)
          exact mul_le_mul_of_nonneg_left
            (by exact_mod_cast Nat.succ_le_succ hj) sbX
      _ = (fA6 * ((m + 1 : ℕ) : ℝ) * elI) * e7z := by ring
  · have aeeZ : ∀ᶠ y in 𝓝 x, ψ y = 0 := by
      have h_open : IsOpen (tsupport ψ)ᶜ := isClosed_tsupport ψ |>.isOpen_compl
      have h_eq : ∀ y ∈ (tsupport ψ)ᶜ, ψ y = 0 := fun y hy =>
        image_eq_zero_of_notMem_tsupport hy
      exact Filter.eventually_of_mem (h_open.mem_nhds sbY) h_eq
    have aee0 : ∀ᶠ y in 𝓝 x, ψ y * (f y - g y) = 0 := by
      filter_upwards [aeeZ] with y hy
      rw [hy, zero_mul]
    have aee1 : iteratedFDeriv ℝ j (fun y => ψ y * (f y - g y)) x = 0 := by
      have h_eq : (fun y => ψ y * (f y - g y)) =ᶠ[𝓝 x] (fun _ : E => (0 : ℝ)) :=
        aee0
      have nCG := Filter.EventuallyEq.iteratedFDeriv ℝ h_eq j
      have jaJ := nCG.self_of_nhds
      rw [jaJ, iteratedFDeriv_fun_zero, Pi.zero_apply]
    rw [aee1, norm_zero]
    have elz : 0 ≤ (avz (d := d) (m + 1) (ENNReal.ofReal p)
      (fun y => f y - g y)
      (Metric.ball x₀ R)).toReal := ENNReal.toReal_nonneg
    have cxH : 0 ≤ fA6 * ↑(m + 1) * elI := by positivity
    exact mul_nonneg cxH elz
private noncomputable def kCl
    (j : ℕ) (g : ℕ → E → ℝ)
    (h_cauchy : ∀ x : E, CauchySeq (fun n => iteratedFDeriv ℝ j (g n) x)) :
    E → Qo ℝ (fun _ : Fin j => E) ℝ :=
  fun x => Classical.choose (cauchySeq_tendsto_of_complete (h_cauchy x))
omit [NeZero d] in
private lemma sbZ
    {j : ℕ} {g : ℕ → E → ℝ}
    (h_cauchy : ∀ x : E, CauchySeq (fun n => iteratedFDeriv ℝ j (g n) x))
    (x : E) :
    Filter.Tendsto (fun n => iteratedFDeriv ℝ j (g n) x) Filter.atTop
      (𝓝 (kCl j g h_cauchy x)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (h_cauchy x))
omit [NeZero d] in
private lemma kCm
    {j : ℕ} {g : ℕ → E → ℝ}
    (dwq : ∀ ε > 0, ∃ N : ℕ, ∀ n n', N ≤ n → N ≤ n' → ∀ x : E,
      ‖iteratedFDeriv ℝ j (g n) x - iteratedFDeriv ℝ j (g n') x‖ ≤ ε)
    (x : E) :
    CauchySeq (fun n => iteratedFDeriv ℝ j (g n) x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := dwq (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn n' hn' => ?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hN n n' hn hn' x) (by linarith)
omit [NeZero d] in
private lemma aee2
    {j : ℕ} {g : ℕ → E → ℝ}
    (dwq : ∀ ε > 0, ∃ N : ℕ, ∀ n n', N ≤ n → N ≤ n' → ∀ x : E,
      ‖iteratedFDeriv ℝ j (g n) x - iteratedFDeriv ℝ j (g n') x‖ ≤ ε) :
    TendstoUniformly (fun n x => iteratedFDeriv ℝ j (g n) x)
      (kCl j g (kCm dwq)) Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := dwq (ε / 2) (half_pos hε)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩
  set Lx := kCl j g (kCm dwq) x with afHc
  have aee3 :
      Filter.Tendsto
        (fun n' => ‖iteratedFDeriv ℝ j (g n) x - iteratedFDeriv ℝ j (g n') x‖)
        Filter.atTop
        (𝓝 ‖iteratedFDeriv ℝ j (g n) x - Lx‖) :=
    (continuous_norm.tendsto _).comp
      (tendsto_const_nhds.sub
        (sbZ (kCm dwq) x))
  have nCg : ∀ᶠ n' in Filter.atTop,
      ‖iteratedFDeriv ℝ j (g n) x - iteratedFDeriv ℝ j (g n') x‖ ≤ ε / 2 :=
    Filter.eventually_atTop.mpr ⟨N, fun n' hn' => hN n n' hn hn' x⟩
  have kCn : ‖iteratedFDeriv ℝ j (g n) x - Lx‖ ≤ ε / 2 :=
    le_of_tendsto aee3 nCg
  rw [dist_eq_norm]
  have nCH : ‖Lx - iteratedFDeriv ℝ j (g n) x‖ =
      ‖iteratedFDeriv ℝ j (g n) x - Lx‖ := by
    rw [norm_sub_rev]
  rw [nCH]
  linarith
noncomputable def g3K
    (g : ℕ → E → ℝ)
    (dwq : ∀ ε > 0, ∃ N : ℕ, ∀ n n', N ≤ n → N ≤ n' → ∀ x : E,
      ‖g n x - g n' x‖ ≤ ε) : E → ℝ :=
  fun x => Classical.choose
    (cauchySeq_tendsto_of_complete (u := fun n => g n x) (by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := dwq (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn n' hn' => ?_⟩
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (hN n n' hn hn' x) (by linarith)))
omit [NeZero d] in
lemma sb0
    {g : ℕ → E → ℝ}
    (dwq : ∀ ε > 0, ∃ N : ℕ, ∀ n n', N ≤ n → N ≤ n' → ∀ x : E,
      ‖g n x - g n' x‖ ≤ ε)
    (x : E) :
    Filter.Tendsto (fun n => g n x) Filter.atTop
      (𝓝 (g3K g dwq x)) := by
  have h_cauchy : CauchySeq (fun n => g n x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := dwq (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn n' hn' => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hN n n' hn hn' x) (by linarith)
  have h_spec := Classical.choose_spec (cauchySeq_tendsto_of_complete h_cauchy)
  unfold g3K
  exact h_spec
omit [NeZero d] in
theorem aee4
    (m : ℕ) {g : ℕ → E → ℝ} (buL : ∀ n, Qc ℝ (⊤ : ℕ∞) (g n))
    (kCo : ∀ ε > 0, ∃ N : ℕ, ∀ n n', N ≤ n → N ≤ n' → ∀ x : E,
      ‖g n x - g n' x‖ ≤ ε)
    (dwq : ∀ j ≤ m, ∀ ε > 0, ∃ N : ℕ, ∀ n n', N ≤ n → N ≤ n' → ∀ x : E,
      ‖iteratedFDeriv ℝ j (g n) x - iteratedFDeriv ℝ j (g n') x‖ ≤ ε) :
    Qc ℝ m (g3K g kCo) ∧
    ∀ j, j ≤ m → ∀ x : E,
      Filter.Tendsto (fun n => iteratedFDeriv ℝ j (g n) x) Filter.atTop
        (𝓝 (iteratedFDeriv ℝ j (g3K g kCo) x)) := by
  classical
  set u_smooth := g3K g kCo with aee5
  have hu_tendsto : ∀ x, Filter.Tendsto (fun n => g n x) Filter.atTop (𝓝 (u_smooth x)) :=
    sb0 kCo
  have sb2 : ∀ j ≤ m, ∀ x : E,
      CauchySeq (fun n => iteratedFDeriv ℝ j (g n) x) := fun j hj =>
    kCm (dwq j hj)
  let D : ∀ (j : ℕ), j ≤ m → E → Qo ℝ (fun _ : Fin j => E) ℝ :=
    fun j hj => kCl j g (sb2 j hj)
  have nCI : ∀ j (hj : j ≤ m), ∀ x : E,
      Filter.Tendsto (fun n => iteratedFDeriv ℝ j (g n) x) Filter.atTop (𝓝 (D j hj x)) :=
    fun j hj x => sbZ (sb2 j hj) x
  have sb3 : ∀ j (hj : j ≤ m),
      TendstoUniformly (fun n x => iteratedFDeriv ℝ j (g n) x) (D j hj) Filter.atTop :=
    fun j hj => aee2 (dwq j hj)
  have aee6 : ∀ j (hj : j ≤ m), Qe (D j hj) := by
    intro j hj
    have aee7 : ∀ n, Qe (fun x => iteratedFDeriv ℝ j (g n) x) := fun n => by
      have h_smooth : Qc ℝ (⊤ : ℕ∞) (fun x => iteratedFDeriv ℝ j (g n) x) := by
        have h := (buL n).iteratedFDeriv_right' (m := (⊤ : ℕ∞)) (i := j)
        simpa using h
      exact h_smooth.continuous
    exact (sb3 j hj).continuous
      ((Filter.Eventually.of_forall aee7).frequently)
  have sb4 : ∀ j (e7A : j + 1 ≤ m), ∀ x : E,
      Qu (D j (le_of_lt e7A))
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) ℝ)
          (D (j + 1) e7A x)) x := by
    intro j e7A x
    set LC := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) ℝ with afHd
    have aee8 : ∀ n y, DifferentiableAt ℝ
        (fun z => iteratedFDeriv ℝ j (g n) z) y := fun n y => by
      have h_smooth : Qc ℝ (⊤ : ℕ∞) (fun z => iteratedFDeriv ℝ j (g n) z) := by
        have h := (buL n).iteratedFDeriv_right' (m := (⊤ : ℕ∞)) (i := j)
        simpa using h
      exact h_smooth.differentiable (by simp) |>.differentiableAt
    have jaK : ∀ n y, fderiv ℝ (iteratedFDeriv ℝ j (g n)) y =
        LC (iteratedFDeriv ℝ (j + 1) (g n) y) := fun n y => rfl
    have aee9 :
        TendstoUniformly (fun n y => LC (iteratedFDeriv ℝ (j + 1) (g n) y))
          (fun y => LC (D (j + 1) e7A y)) Filter.atTop := by
      exact LC.toContinuousLinearEquiv.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformly
        (sb3 (j + 1) e7A)
    have aefa :
        TendstoUniformly (fun n y => fderiv ℝ (iteratedFDeriv ℝ j (g n)) y)
          (fun y => LC (D (j + 1) e7A y)) Filter.atTop := by
      simpa only [jaK] using aee9
    refine hasFDerivAt_of_tendstoUniformly (f := fun n y => iteratedFDeriv ℝ j (g n) y)
      aefa ?_ ?_ x
    · intro n y'
      exact (aee8 n y').hasFDerivAt
    · intro y'
      exact nCI j (le_of_lt e7A) y'
  have nCJ : ∀ j (hj : j ≤ m), ∀ x : E,
      iteratedFDeriv ℝ j u_smooth x = D j hj x := by
    intro j hj
    induction j with
    | zero =>
        intro x
        apply ContinuousMultilinearMap.ext
        intro jaL
        rw [iteratedFDeriv_zero_apply]
        have sb5 : Filter.Tendsto
            (fun n => iteratedFDeriv ℝ 0 (g n) x jaL) Filter.atTop (𝓝 (D 0 hj x jaL)) := by
          let eval0 : Qo ℝ (fun _ : Fin 0 => E) ℝ →L[ℝ] ℝ :=
            ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℝ jaL
          exact (eval0.continuous.tendsto _).comp (nCI 0 hj x)
        have h_eq_g : ∀ n, iteratedFDeriv ℝ 0 (g n) x jaL = g n x := fun n =>
          iteratedFDeriv_zero_apply jaL
        simp_rw [h_eq_g] at sb5
        exact tendsto_nhds_unique (hu_tendsto x) sb5
    | succ k ih =>
        intro x
        have hk_lt : k + 1 ≤ m := hj
        have jaM : k ≤ m := le_of_lt (Nat.lt_of_succ_le hk_lt)
        have ih' : ∀ y, iteratedFDeriv ℝ k u_smooth y = D k jaM y := ih jaM
        set LC := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ
        have aefb := sb4 k hk_lt x
        have elJ : (fun y => iteratedFDeriv ℝ k u_smooth y) = D k jaM :=
          funext ih'
        have aefc : Qu (fun y => iteratedFDeriv ℝ k u_smooth y)
            (LC (D (k + 1) hk_lt x)) x := by
          rw [elJ]; exact aefb
        have h_fderiv : fderiv ℝ (fun y => iteratedFDeriv ℝ k u_smooth y) x =
            LC (D (k + 1) hk_lt x) := aefc.fderiv
        have aefd :
            fderiv ℝ (fun y => iteratedFDeriv ℝ k u_smooth y) x =
              LC (iteratedFDeriv ℝ (k + 1) u_smooth x) := rfl
        have aefe : LC (iteratedFDeriv ℝ (k + 1) u_smooth x) = LC (D (k + 1) hk_lt x) := by
          rw [← aefd]; exact h_fderiv
        exact LC.injective aefe
  refine ⟨?_, ?_⟩
  · rw [contDiff_nat_iff_continuous_differentiable]
    refine ⟨?_, ?_⟩
    · intro j hj
      have elJ : (fun x => iteratedFDeriv ℝ j u_smooth x) = D j hj :=
        funext (nCJ j hj)
      rw [elJ]
      exact aee6 j hj
    · intro j hj_lt y
      have e7A : j + 1 ≤ m := hj_lt
      have elJ : (fun z => iteratedFDeriv ℝ j u_smooth z) = D j (le_of_lt hj_lt) :=
        funext (nCJ j (le_of_lt hj_lt))
      rw [elJ]
      exact (sb4 j e7A y).differentiableAt
  · intro j hj x
    rw [nCJ j hj]
    exact nCI j hj x
theorem k8z
    {p : ℝ} (hp : (d : ℝ) < p)
    {x₀ : E} {R : ℝ} (hR : 0 < R) (m : ℕ)
    {u : E → ℝ}
    (hu : ac4 (d := d) (m + 1) (ENNReal.ofReal p) u (Metric.ball x₀ R)) :
    ∃ u_smooth : E → ℝ,
      Qc ℝ m u_smooth ∧
      u =ᵐ[volume.restrict (Metric.ball x₀ (R / 4))] u_smooth := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hp_pos : 0 < p := lt_trans hd_pos hp
  have hp_one : 1 ≤ p := by
    have dLo : (1 : ℝ) ≤ d :=
      by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
    linarith
  have dLp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp_one
  have asU : IsOpen (Metric.ball x₀ R) := Metric.isOpen_ball
  obtain ⟨χ, φ, dwo, eGg, kCi, dLn, jaI,
    e7v, _hv_supp_closed, _hv_cpt,
    aBv, giP, aBu, fA5⟩ :=
    aeey (d := d) hp hR m hu
  obtain ⟨ψ, bsg, c6D, _hψ_range, aeff, fA1⟩ :=
    aeef (x₀ := x₀) hR
  have nCF : tsupport ψ ⊆ Metric.ball x₀ (R / 2) := by
    refine fA1.trans ?_
    intro z hz; rw [Metric.mem_closedBall] at hz; rw [Metric.mem_ball]; linarith
  obtain ⟨fA7, sb6, sb7⟩ :=
    aeeS (d := d) hp hR m
      bsg c6D nCF
  let g : ℕ → E → ℝ := fun n y => ψ y * φ n y
  have buL : ∀ n, Qc ℝ (⊤ : ℕ∞) (g n) := fun n =>
    bsg.mul (aBv n)
  have g3I : ∀ n, ac4 (d := d) (m + 1) (ENNReal.ofReal p) (φ n)
      (Metric.ball x₀ R) := fun n =>
    enY (d := d) asU (aBv n) (giP n)
      (aBu n) dLp (m + 1)
  have aefg : ∀ ε > 0, ∃ N : ℕ, ∀ n n', N ≤ n → N ≤ n' →
      avz (d := d) (m + 1) (ENNReal.ofReal p)
        (fun y => φ n y - φ n' y) (Metric.ball x₀ R) ≤ ENNReal.ofReal ε := by
    intro ε hε
    have nCK : 0 < ε / 2 := half_pos hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt nCK
    refine ⟨N₀, fun n n' hn hn' => ?_⟩
    have h_decomp : (fun y => φ n y - φ n' y) =
        fun y => -(χ y * u y - φ n y) + (χ y * u y - φ n' y) := by
      funext y; ring
    rw [h_decomp]
    have aefh : ac4 (d := d) (m + 1) (ENNReal.ofReal p)
        (fun y => -(χ y * u y - φ n y)) (Metric.ball x₀ R) :=
      ac4.neg (d := d) dLp asU
        (ac4.sub (d := d) dLp asU e7v (g3I n))
    have aefi : ac4 (d := d) (m + 1) (ENNReal.ofReal p)
        (fun y => χ y * u y - φ n' y) (Metric.ball x₀ R) :=
      ac4.sub (d := d) dLp asU e7v (g3I n')
    have h_triangle :=
      sb8 (d := d) dLp asU aefh aefi
    have nCH : avz (d := d) (m + 1) (ENNReal.ofReal p)
        (fun y => -(χ y * u y - φ n y)) (Metric.ball x₀ R) =
        avz (d := d) (m + 1) (ENNReal.ofReal p)
          (fun y => χ y * u y - φ n y) (Metric.ball x₀ R) := by
      have jaN : (fun y => -(χ y * u y - φ n y)) =
          fun y => (-1 : ℝ) * (χ y * u y - φ n y) := by
        funext y; ring
      rw [jaN, sb9 (d := d) dLp asU
        (ac4.sub (d := d) dLp asU e7v (g3I n)) (-1)]
      simp
    rw [nCH] at h_triangle
    refine le_trans h_triangle ?_
    have aefj : (1 / (n + 1 : ℝ)) ≤ ε / 2 := by
      have jaO : 0 < (N₀ + 1 : ℝ) := by positivity
      have afHe : 0 < (n + 1 : ℝ) := by positivity
      have nCL : ((N₀ : ℝ) + 1) ≤ (n + 1 : ℝ) := by
        have : N₀ + 1 ≤ n + 1 := Nat.succ_le_succ hn
        exact_mod_cast this
      have nCM : (1 / (n + 1 : ℝ)) ≤ 1 / ((N₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le jaO nCL
      exact le_trans nCM (le_of_lt hN₀)
    have aefk : (1 / (n' + 1 : ℝ)) ≤ ε / 2 := by
      have jaO : 0 < (N₀ + 1 : ℝ) := by positivity
      have afHf : 0 < (n' + 1 : ℝ) := by positivity
      have nCL : ((N₀ : ℝ) + 1) ≤ (n' + 1 : ℝ) := by
        have : N₀ + 1 ≤ n' + 1 := Nat.succ_le_succ hn'
        exact_mod_cast this
      have nCM : (1 / (n' + 1 : ℝ)) ≤ 1 / ((N₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le jaO nCL
      exact le_trans nCM (le_of_lt hN₀)
    have aefl : ENNReal.ofReal (1 / (n + 1 : ℝ)) ≤ ENNReal.ofReal (ε / 2) :=
      ENNReal.ofReal_le_ofReal aefj
    have aefm : ENNReal.ofReal (1 / (n' + 1 : ℝ)) ≤ ENNReal.ofReal (ε / 2) :=
      ENNReal.ofReal_le_ofReal aefk
    have fA3 :
        avz (d := d) (m + 1) (ENNReal.ofReal p) (fun y => χ y * u y - φ n y)
          (Metric.ball x₀ R) +
        avz (d := d) (m + 1) (ENNReal.ofReal p) (fun y => χ y * u y - φ n' y)
          (Metric.ball x₀ R) ≤
        ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      add_le_add (le_trans (fA5 n) aefl) (le_trans (fA5 n') aefm)
    refine le_trans fA3 ?_
    rw [← ENNReal.ofReal_add (le_of_lt nCK) (le_of_lt nCK)]
    rw [show ε / 2 + ε / 2 = ε from by ring]
  have sca : ∀ j ≤ m, ∀ ε > 0, ∃ N : ℕ, ∀ n n', N ≤ n → N ≤ n' → ∀ x : E,
      ‖iteratedFDeriv ℝ j (g n) x - iteratedFDeriv ℝ j (g n') x‖ ≤ ε := by
    intro j hj ε hε
    by_cases nCN : fA7 = 0
    · refine ⟨0, fun n n' _ _ x => ?_⟩
      have nCO :
          iteratedFDeriv ℝ j (g n) x - iteratedFDeriv ℝ j (g n') x =
            iteratedFDeriv ℝ j (fun y => g n y - g n' y) x := by
        have elJ : (fun y => g n y - g n' y) = g n - g n' := rfl
        rw [elJ, iteratedFDeriv_sub_apply
          ((buL n).of_le (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤
                                     ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt
          ((buL n').of_le (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤
                                      ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt]
      have cXI : (fun y => g n y - g n' y) = fun y => ψ y * (φ n y - φ n' y) := by
        funext y; simp [g]; ring
      rw [nCO, cXI]
      have h_pair := sb7 (aBv n) (giP n) (aBu n)
        (aBv n') (giP n') (aBu n') x j hj
      rw [nCN, zero_mul] at h_pair
      exact le_trans h_pair (le_of_lt hε)
    · push Not at nCN
      have aefn : 0 < fA7 := lt_of_le_of_ne sb6 (Ne.symm nCN)
      have scb : 0 < ε / fA7 := div_pos hε aefn
      obtain ⟨N, hN⟩ := aefg (ε / fA7) scb
      refine ⟨N, fun n n' hn hn' x => ?_⟩
      have nCO :
          iteratedFDeriv ℝ j (g n) x - iteratedFDeriv ℝ j (g n') x =
            iteratedFDeriv ℝ j (fun y => g n y - g n' y) x := by
        have elJ : (fun y => g n y - g n' y) = g n - g n' := rfl
        rw [elJ, iteratedFDeriv_sub_apply
          ((buL n).of_le (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤
                                     ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt
          ((buL n').of_le (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤
                                      ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt]
      have cXI : (fun y => g n y - g n' y) = fun y => ψ y * (φ n y - φ n' y) := by
        funext y; simp [g]; ring
      rw [nCO, cXI]
      have h_pair := sb7 (aBv n) (giP n) (aBu n)
        (aBv n') (giP n') (aBu n') x j hj
      have aefo := hN n n' hn hn'
      have aefp :
          (avz (d := d) (m + 1) (ENNReal.ofReal p) (fun y => φ n y - φ n' y)
            (Metric.ball x₀ R)).toReal ≤ ε / fA7 := by
        have scd := ENNReal.toReal_mono ENNReal.ofReal_ne_top aefo
        rw [ENNReal.toReal_ofReal scb.le] at scd
        exact scd
      calc ‖iteratedFDeriv ℝ j (fun y => ψ y * (φ n y - φ n' y)) x‖
          ≤ fA7 * (avz (d := d) (m + 1) (ENNReal.ofReal p)
              (fun y => φ n y - φ n' y) (Metric.ball x₀ R)).toReal := h_pair
        _ ≤ fA7 * (ε / fA7) :=
            mul_le_mul_of_nonneg_left aefp sb6
        _ = ε := by field_simp
  have nCP : ∀ ε > 0, ∃ N : ℕ, ∀ n n', N ≤ n → N ≤ n' → ∀ x : E,
      ‖g n x - g n' x‖ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := sca 0 (Nat.zero_le _) ε hε
    refine ⟨N, fun n n' hn hn' x => ?_⟩
    have := hN n n' hn hn' x
    have h_sub : iteratedFDeriv ℝ 0 (g n) x - iteratedFDeriv ℝ 0 (g n') x =
        iteratedFDeriv ℝ 0 (fun y => g n y - g n' y) x := by
      have elJ : (fun y => g n y - g n' y) = g n - g n' := rfl
      rw [elJ, iteratedFDeriv_sub_apply
        ((buL n).of_le (by exact_mod_cast le_top : (0 : WithTop ℕ∞) ≤
                                   ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt
        ((buL n').of_le (by exact_mod_cast le_top : (0 : WithTop ℕ∞) ≤
                                    ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt]
    rw [h_sub, norm_iteratedFDeriv_zero] at this
    exact this
  set u_smooth := g3K g nCP with aee5
  have hu_tendsto : ∀ x, Filter.Tendsto (fun n => g n x) Filter.atTop (𝓝 (u_smooth x)) :=
    sb0 nCP
  obtain ⟨aefq, afHg⟩ :=
    aee4 m buL nCP sca
  refine ⟨u_smooth, aefq, ?_⟩
  have aefr : AEStronglyMeasurable (fun y => χ y * u y)
      (volume.restrict (Metric.ball x₀ R)) := e7v.memLp.aestronglyMeasurable
  have aefs : ∀ n, AEStronglyMeasurable (φ n)
      (volume.restrict (Metric.ball x₀ R)) := fun n =>
    (aBv n).continuous.aestronglyMeasurable
  have aeft : ∀ n,
      eLpNorm (fun y => χ y * u y - φ n y)
        (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R)) ≤
      avz (d := d) (m + 1) (ENNReal.ofReal p)
        (fun y => χ y * u y - φ n y) (Metric.ball x₀ R) := fun n => by
    unfold avz
    have aefu :
        ∑ α : Fin 0 → Fin d,
          eLpNorm (aNp (d := d) (ENNReal.ofReal p) 0 α
            (fun y => χ y * u y - φ n y) (Metric.ball x₀ R))
            (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R)) =
        eLpNorm (fun y => χ y * u y - φ n y)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R)) := by
      have h_uniq : ∀ α : Fin 0 → Fin d, α = (fun i => i.elim0) := fun α => by
        funext i; exact i.elim0
      have : Unique (Fin 0 → Fin d) :=
        { default := fun i : Fin 0 => i.elim0
          uniq := fun α => (h_uniq α).symm ▸ rfl }
      rw [Fintype.sum_unique
        (f := fun α : Fin 0 → Fin d =>
          eLpNorm (aNp (d := d) (ENNReal.ofReal p) 0 α
            (fun y => χ y * u y - φ n y) (Metric.ball x₀ R))
            (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R)))]
      simp [dmB]
    have aefv : 0 ∈ Finset.range (m + 1 + 1) := by
      rw [Finset.mem_range]; omega
    rw [← aefu, ← Finset.sum_erase_add _ _ aefv]
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => zero_le))
  have aefw : Filter.Tendsto
      (fun n => eLpNorm (fun y => χ y * u y - φ n y)
        (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R))) Filter.atTop (𝓝 0) := by
    have aefx : Filter.Tendsto
        (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) Filter.atTop (𝓝 0) := by
      rw [ENNReal.tendsto_atTop_zero]
      intro ε hε
      by_cases hε_top : ε = ⊤
      · exact ⟨0, fun n _ => by rw [hε_top]; exact le_top⟩
      have aefy : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt aefy
      refine ⟨N, fun n hn => ?_⟩
      have afHh : 0 ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le (n := n)
      have h_pos : 0 < ((n : ℝ) + 1) := by linarith
      have afHi : 0 ≤ (N : ℝ) := by exact_mod_cast Nat.zero_le (n := N)
      have jaO : 0 < ((N : ℝ) + 1) := by linarith
      have afHj : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h_inc : ((N : ℝ) + 1) ≤ ((n : ℝ) + 1) := by linarith
      have aefz : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le jaO h_inc
      have aefA : (1 / ((n : ℝ) + 1)) < ε.toReal := lt_of_le_of_lt aefz hN
      have sce : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ENNReal.ofReal ε.toReal :=
        ENNReal.ofReal_le_ofReal aefA.le
      rw [ENNReal.ofReal_toReal hε_top] at sce
      exact sce
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (a := (0 : ℝ≥0∞))
      (f := fun n : ℕ => eLpNorm (fun y => χ y * u y - φ n y)
        (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R)))
      (g := fun _ : ℕ => (0 : ℝ≥0∞))
      (h := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      tendsto_const_nhds aefx
      (fun _ => zero_le) (fun n => le_trans (aeft n) (fA5 n))
  have aefB : Filter.Tendsto
      (fun n => eLpNorm (φ n - fun y => χ y * u y)
        (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R))) Filter.atTop (𝓝 0) := by
    have h_eq : ∀ n, eLpNorm (φ n - fun y => χ y * u y)
        (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R)) =
        eLpNorm (fun y => χ y * u y - φ n y)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R)) := fun n => by
      rw [← eLpNorm_neg]
      apply eLpNorm_congr_ae
      filter_upwards with y
      change -(φ n y - (χ y * u y)) = χ y * u y - φ n y
      ring
    simp_rw [h_eq]
    exact aefw
  have aefC : MeasureTheory.TendstoInMeasure
      (volume.restrict (Metric.ball x₀ R)) φ Filter.atTop
      (fun y => χ y * u y) :=
    MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm
      (p := ENNReal.ofReal p) (l := Filter.atTop)
      (by simp [ENNReal.ofReal_eq_zero, not_le.mpr hp_pos])
      aefs aefr aefB
  obtain ⟨ns, _hns_strict, scg⟩ := aefC.exists_seq_tendsto_ae
  have aefD : ∀ x ∈ Metric.ball x₀ (R / 4), ψ x = 1 := fun x hx =>
    aeff x (Metric.ball_subset_closedBall hx)
  have aefE : ∀ x ∈ Metric.ball x₀ (R / 4), χ x = 1 := fun x hx => by
    apply dLn
    rw [Metric.mem_ball] at hx; rw [Metric.mem_closedBall]; linarith
  have aefF : Metric.ball x₀ (R / 4) ⊆ Metric.ball x₀ R := by
    intro z hz; rw [Metric.mem_ball] at hz ⊢; linarith
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
  rw [ae_restrict_iff' measurableSet_ball] at scg
  filter_upwards [scg] with y aefG nCQ
  have aefH : y ∈ Metric.ball x₀ R := aefF nCQ
  have sch := aefG aefH
  have aefI := hu_tendsto y
  have aefJ : ∀ n, g n y = φ n y := fun n => by
    simp [g, aefD y nCQ]
  have sci : Filter.Tendsto (fun k => g (ns k) y) Filter.atTop (𝓝 (u_smooth y)) :=
    aefI.comp (Filter.tendsto_atTop_atTop_of_monotone
      (fun a b hab => _hns_strict.le_iff_le.mpr hab) (fun n => ⟨n, _hns_strict.id_le n⟩))
  simp_rw [aefJ] at sci
  have aefK : χ y * u y = u y := by rw [aefE y nCQ, one_mul]
  rw [aefK] at sch
  exact tendsto_nhds_unique sch sci
end dM4
end Sobolev
end Analysis
end Poincare
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal Convolution
namespace Poincare.Analysis.Sobolev.dMN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem aelP {ε : ℝ} (hε : 0 < ε) {u : E → ℝ}
    (hu : ∀ x, 0 ≤ u x) (x : E) : 0 ≤ aI1 hε u x := by
  rw [kCE]
  exact integral_nonneg fun y => mul_nonneg (gmP hε y) (hu (x - y))
private theorem sdm {ε : ℝ} (hε : 0 < ε) (u : E → ℝ) :
    aI1 hε u = u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] azq hε := by
  funext x
  rw [aI1, convolution_lsmul, convolution_lsmul_swap]
  exact integral_congr_ae <| Filter.Eventually.of_forall fun y => by
    simp only [smul_eq_mul, mul_comm]
theorem jhl {ι : Type*} {l : Filter ι}
    {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (bEN : Tendsto ε l (𝓝 0))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (bHW : p ≠ ∞) {u : E → ℝ}
    (hu : MemLp u p volume) :
    Tendsto (fun i => eLpNorm (fun x => aI1 (hε i) u x - u x) p volume)
      l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨δ, hδ, hbound⟩ :=
    Euclidean.nCn hp bHW hu hη
  filter_upwards [bEN.eventually (gt_mem_nhds hδ)] with i hi
  simpa only [sdm] using hbound (ε i) (hε i) hi.le
theorem ji2 {ι : Type*} {l : Filter ι}
    {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (bEN : Tendsto ε l (𝓝 0))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (bHW : p ≠ ∞) {u g : E → ℝ} {j : Fin d}
    (hu : LocallyIntegrable u volume) (hg : MemLp g p volume)
    (aaj : Weak.aaK j g u univ) :
    Tendsto (fun i => eLpNorm
      (fun x => fderiv ℝ (aI1 (hε i) u) x (EuclideanSpace.single j 1) - g x)
      p volume) l (𝓝 0) := by
  simpa only [nEf _ hu aaj] using
    jhl hε bEN hp bHW hg
end Poincare.Analysis.Sobolev.dMN
namespace Poincare.Analysis.Sobolev.Weak
open dMN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem ad6a
    {p : ℝ≥0∞} (hp : 1 ≤ p) (bHW : p ≠ ∞)
    {u : E → ℝ} {g : Fin d → E → ℝ} {Ω : Set E}
    (hu : MemLp u p volume) (hg : ∀ j, MemLp (g j) p volume)
    (aaj : ∀ j, aaK j (g j) u univ)
    (hu0 : ∀ x, 0 ≤ u x) (huc : Qa u)
    (hΩ : IsOpen Ω) (hsupp : tsupport u ⊆ Ω) :
    ∃ (K : Set E) (φ : ℕ → E → ℝ),
      Qk K ∧ K ⊆ Ω ∧ tsupport u ⊆ K ∧
      (∀ k, Qc ℝ (⊤ : ℕ∞) (φ k)) ∧
      (∀ k, tsupport (φ k) ⊆ K) ∧ (∀ k x, 0 ≤ φ k x) ∧
      Tendsto (fun k => eLpNorm (fun x => φ k x - u x) p volume) atTop (𝓝 0) ∧
      ∀ j, Tendsto (fun k => eLpNorm
        (fun x => fderiv ℝ (φ k) x (EuclideanSpace.single j 1) - g j x)
        p volume) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hδΩ⟩ := huc.isCompact.exists_cthickening_subset_open hΩ hsupp
  let ε : ℕ → ℝ := fun k => min δ (1 / (k + 1 : ℝ))
  have hε : ∀ k, 0 < ε k := fun k => lt_min hδ (by positivity)
  have bEN : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := δ)).min
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [min_eq_right hδ.le] using h
  let K := cthickening δ (tsupport u)
  let φ : ℕ → E → ℝ := fun k => aI1 (hε k) u
  refine ⟨K, φ, huc.isCompact.cthickening, hδΩ,
    self_subset_cthickening (tsupport u), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun k => fER (hε k) (hu.locallyIntegrable hp)
  · intro k
    rw [show φ k = u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      azq (hε k) from sdm (hε k) u]
    exact (Euclidean.kNu (hε k)).trans
      (cthickening_mono (min_le_left _ _) _)
  · exact fun k x => aelP (hε k) hu0 x
  · exact jhl hε bEN hp bHW hu
  · exact fun j => ji2 hε bEN hp bHW
      (hu.locallyIntegrable hp) (hg j) (aaj j)
end Poincare.Analysis.Sobolev.Weak
end
end
section
set_option autoImplicit true
noncomputable section
open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal ContDiff
namespace Poincare.ODE.aOT
section aeEf
variable {G : Type*} [Qh G] [Qp ℝ G] [CompleteSpace G]
theorem aeEg
    {A : ℝ → (G →L[ℝ] G)} {h₀ : ℝ} {T M : ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (arH : Ql A (Icc (h₀ - T) (h₀ + T)))
    (aEJ : ∀ t ∈ Icc (h₀ - T) (h₀ + T), ‖A t‖ ≤ M)
    (Z₀ : G) :
    ∃ Z : ℝ → G, Z h₀ = Z₀ ∧
      ∀ t ∈ Icc (h₀ - T) (h₀ + T), HasDerivWithinAt Z (A t (Z t))
        (Icc (h₀ - T) (h₀ + T)) t := by
  set v : ℝ → G → G := fun t y => A t y with eFu
  set r₀ : ℝ := ‖Z₀‖ with aeEh
  have fBo : 0 ≤ r₀ := norm_nonneg _
  have nGY : 0 < 1 - M * T := by linarith
  set a₀ : ℝ := (r₀ + 1) / (1 - M * T) with jbT
  have gjh : 0 < a₀ := div_pos (by linarith [fBo]) nGY
  have gji : 0 ≤ a₀ := le_of_lt gjh
  have nGZ : M * a₀ * T ≤ a₀ - r₀ := by
    have hkey : a₀ * (1 - M * T) = r₀ + 1 := by
      rw [jbT]; field_simp
    have h1 : a₀ - M * a₀ * T = r₀ + 1 := by
      have : a₀ - M * a₀ * T = a₀ * (1 - M * T) := by ring
      rw [this, hkey]
    linarith
  let tmin : ℝ := h₀ - T
  let tmax : ℝ := h₀ + T
  have nG0 : tmin ≤ h₀ := by change h₀ - T ≤ h₀; linarith
  have nG1 : h₀ ≤ tmax := by change h₀ ≤ h₀ + T; linarith
  let nG2 : Icc tmin tmax := ⟨h₀, ⟨nG0, nG1⟩⟩
  let aN : ℝ≥0 := NNReal.mk a₀ gji
  let rN : ℝ≥0 := NNReal.mk r₀ fBo
  let LN : ℝ≥0 := NNReal.mk (M * a₀) (mul_nonneg hM gji)
  let KN : ℝ≥0 := NNReal.mk M hM
  have hpl : IsPicardLindelof v nG2 (0 : G) aN rN LN KN := by
    refine
    { lipschitzOnWith := ?_,
      continuousOn := ?_,
      norm_le := ?_,
      mul_max_le := ?_ }
    · intro t ht
      have nG3 : ‖A t‖ ≤ M := aEJ t ht
      have hlip : LipschitzWith KN (A t) := (A t).lipschitzWith_of_opNorm_le nG3
      exact hlip.lipschitzOnWith (s := closedBall (0 : G) aN)
    · intro y _
      have bdo : Qe (fun B : G →L[ℝ] G => B y) :=
        (ContinuousLinearMap.apply ℝ G y).continuous
      exact bdo.comp_continuousOn arH
    · intro t ht y hy
      have nG4 : ‖A t‖ ≤ M := aEJ t ht
      have hy_norm : ‖y‖ ≤ a₀ := by
        have hy' : ‖y‖ ≤ (aN : ℝ) := by
          simpa only [mem_closedBall_zero_iff] using hy
        simpa only [aN, NNReal.coe_mk] using hy'
      change ‖v t y‖ ≤ (LN : ℝ)
      calc ‖v t y‖ = ‖A t y‖ := rfl
        _ ≤ ‖A t‖ * ‖y‖ := (A t).le_opNorm y
        _ ≤ M * a₀ := mul_le_mul nG4 hy_norm (norm_nonneg _) hM
    · change (LN : ℝ) * max (tmax - h₀) (h₀ - tmin) ≤ (aN : ℝ) - (rN : ℝ)
      have nG5 : max (tmax - h₀) (h₀ - tmin) = T := by
        have h1 : tmax - h₀ = T := by change (h₀ + T) - h₀ = T; ring
        have h2 : h₀ - tmin = T := by change h₀ - (h₀ - T) = T; ring
        rw [h1, h2]; exact max_self _
      rw [nG5]
      change M * a₀ * T ≤ a₀ - r₀
      exact nGZ
  have aeEi : Z₀ ∈ closedBall (0 : G) rN := by
    rw [mem_closedBall_zero_iff]; change ‖Z₀‖ ≤ r₀; rfl
  obtain ⟨Z, dLx, cXM⟩ :=
    hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt aeEi
  exact ⟨Z, dLx, cXM⟩
end aeEf
section Uniqueness
variable {G : Type*} [Qh G] [Qp ℝ G]
theorem fa9
    {A : ℝ → (G →L[ℝ] G)} {a b h₀ : ℝ}
    (ht₀ : h₀ ∈ Ioo a b)
    (arH : Ql A (Ioo a b))
    {Z₁ Z₂ : ℝ → G}
    (hZ₁ : ∀ t ∈ Ioo a b, Qm Z₁ (A t (Z₁ t)) t)
    (hZ₂ : ∀ t ∈ Ioo a b, Qm Z₂ (A t (Z₂ t)) t)
    (heq : Z₁ h₀ = Z₂ h₀) :
    EqOn Z₁ Z₂ (Ioo a b) := by
  intro t ht
  let v : ℝ → G → G := fun t y => A t y
  set a' := (a + min t h₀) / 2 with ha'
  set b' := (b + max t h₀) / 2 with hb'
  have aeBt : a < min t h₀ := lt_min ht.1 ht₀.1
  have aeBu : max t h₀ < b := max_lt ht.2 ht₀.2
  have g4f : min t h₀ ≤ t := min_le_left _ _
  have nGD : min t h₀ ≤ h₀ := min_le_right _ _
  have jbX : t ≤ max t h₀ := le_max_left _ _
  have nGE : h₀ ≤ max t h₀ := le_max_right _ _
  have nG6 : a' < min t h₀ := by rw [ha']; linarith
  have shh : a < a' := by rw [ha']; linarith
  have nGM : max t h₀ < b' := by rw [hb']; linarith
  have shi : b' < b := by rw [hb']; linarith
  have hsub : Ioo a' b' ⊆ Ioo a b := fun s hs =>
    ⟨lt_trans shh hs.1, lt_trans hs.2 shi⟩
  have shj : t ∈ Ioo a' b' :=
    ⟨lt_of_lt_of_le nG6 g4f, lt_of_le_of_lt jbX nGM⟩
  have aeEj : h₀ ∈ Ioo a' b' :=
    ⟨lt_of_lt_of_le nG6 nGD, lt_of_le_of_lt nGE nGM⟩
  have aeEk : a' ≤ b' := le_of_lt (lt_trans nG6 (lt_of_le_of_lt g4f
    (lt_of_lt_of_le shj.2 (le_refl _))))
  have dLA : Icc a' b' ⊆ Ioo a b := fun s hs =>
    ⟨lt_of_lt_of_le shh hs.1, lt_of_le_of_lt hs.2 shi⟩
  have hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Icc a' b', ‖A τ‖ ≤ M := by
    have hcont' : Ql A (Icc a' b') := arH.mono dLA
    have jb3 : Ql (fun τ => ‖A τ‖) (Icc a' b') :=
      continuous_norm.comp_continuousOn hcont'
    have bxj : Qk (Icc a' b') := isCompact_Icc
    have hne : (Icc a' b').Nonempty := ⟨a', left_mem_Icc.mpr aeEk⟩
    rcases bxj.exists_isMaxOn hne jb3 with ⟨τ₁, _, nG7⟩
    exact ⟨‖A τ₁‖, norm_nonneg _, fun τ hτ => nG7 hτ⟩
  obtain ⟨M, aRD, nG8⟩ := hbd
  let K : ℝ≥0 := ⟨M, aRD⟩
  have jbK : ∀ τ ∈ Ioo a' b', LipschitzOnWith K (v τ) univ := by
    intro τ hτ
    have hlip : LipschitzWith K (A τ) :=
      (A τ).lipschitzWith_of_opNorm_le (nG8 τ (Ioo_subset_Icc_self hτ))
    exact (LipschitzWith.lipschitzOnWith (s := (univ : Set G)) hlip)
  exact (ODE_solution_unique_of_mem_Ioo (v := v) (s := fun _ => univ) (K := K)
    jbK aeEj
    (fun τ hτ => ⟨hZ₁ τ (hsub hτ), mem_univ _⟩)
    (fun τ hτ => ⟨hZ₂ τ (hsub hτ), mem_univ _⟩)
    heq) shj
end Uniqueness
section aeEl
variable {F G : Type*} [Qh F] [Qp ℝ F]
  [Qh G] [Qp ℝ G] [CompleteSpace G]
def g4c
    (A : F → ℝ → (G →L[ℝ] G)) (a b h₀ : ℝ) (Z₀ : F → G) (x : F) : Prop :=
  ∃ Z : ℝ → G, Z h₀ = Z₀ x ∧ ∀ t ∈ Ioo a b, Qm Z (A x t (Z t)) t
noncomputable def ayJ
    (A : F → ℝ → (G →L[ℝ] G)) (a b h₀ : ℝ) (Z₀ : F → G) :
    F → ℝ → G := by
  classical
  exact fun x =>
    if h : g4c A a b h₀ Z₀ x then
      Classical.choose h
    else
      fun _ => Z₀ x
omit [Qh F] [Qp ℝ F] [CompleteSpace G] in
@[simp]
theorem epp
    (A : F → ℝ → (G →L[ℝ] G)) (a b h₀ : ℝ) (Z₀ : F → G) (x : F) :
    ayJ A a b h₀ Z₀ x h₀ = Z₀ x := by
  unfold ayJ
  by_cases h : g4c A a b h₀ Z₀ x
  · simp only [dif_pos h]
    exact (Classical.choose_spec h).1
  · simp only [dif_neg h]
omit [Qh F] [Qp ℝ F] [CompleteSpace G] in
theorem nGd
    (A : F → ℝ → (G →L[ℝ] G)) (a b h₀ : ℝ) (Z₀ : F → G)
    {x : F} (hx : g4c A a b h₀ Z₀ x) {t : ℝ} (ht : t ∈ Ioo a b) :
    Qm (ayJ A a b h₀ Z₀ x ·)
      (A x t (ayJ A a b h₀ Z₀ x t)) t := by
  have nF6 : ayJ A a b h₀ Z₀ x = Classical.choose hx := by
    unfold ayJ
    simp only [dif_pos hx]
  rw [nF6]
  exact (Classical.choose_spec hx).2 t ht
end aeEl
end Poincare.ODE.aOT
end
end
section
noncomputable section
set_option maxSynthPendingDepth 3
open Set
open scoped ContDiff RealInnerProductSpace BigOperators Topology
namespace Poincare.acI.Interior
variable {ι F : Type*} [Fintype ι] [DecidableEq ι]
  [Qh F] [Qp ℝ F]
theorem adUh (A : Matrix ι ι ℝ)
    (D E : Qb ℝ ι →L[ℝ] Qb ℝ ι →L[ℝ] F) :
    Kernel.a0t A (D - E) = Kernel.a0t A D - Kernel.a0t A E := by
  simp [Kernel.a0t, smul_sub, Finset.sum_sub_distrib]
omit [DecidableEq ι] in
theorem adUi (A : Matrix ι ι ℝ) (c : ℝ)
    (D : Qb ℝ ι →L[ℝ] Qb ℝ ι →L[ℝ] F) :
    Kernel.a0t A (c • D) = c • Kernel.a0t A D := by
  simp only [Kernel.a0t, _root_.smul_apply, Finset.smul_sum]
  congr 1
  funext i
  congr 1
  funext j
  exact smul_comm _ _ _
theorem adUj (A : Matrix ι ι ℝ) {L : ℝ}
    (hL : 0 ≤ L) (hA : ∀ i j, ‖A i j‖ ≤ L)
    (D : Qb ℝ ι →L[ℝ] Qb ℝ ι →L[ℝ] F) :
    ‖Kernel.a0t A D‖ ≤ (Fintype.card ι : ℝ) ^ 2 * L * ‖D‖ := by
  calc
    _ ≤ ∑ i : ι, ∑ j : ι, ‖A i j • D (EuclideanSpace.basisFun ι ℝ i)
        (EuclideanSpace.basisFun ι ℝ j)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : ι, ∑ _j : ι, L * ‖D‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      apply mul_le_mul (hA i j) _ (norm_nonneg _) hL
      simpa using ContinuousLinearMap.le_opNorm₂ D
        (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
theorem adUk
    (A : Matrix ι ι ℝ) {χ : Qb ℝ ι × ℝ → ℝ}
    {f : Qb ℝ ι × ℝ → F}
    (hχ : Qc ℝ ∞ χ) (hf : Qc ℝ ∞ f) (p : Qb ℝ ι × ℝ) :
    cNu A (fun q => χ q • f q) p =
      χ p • cNu A f p + azY χ p • f p -
        Kernel.a0t A (ajI (ajI (fun q => χ q • f q)) p -
          χ p • ajI (ajI f) p) := by
  rw [adUh, adUi]
  simp only [cNu, adUl hχ hf, smul_sub]
  abel
omit [DecidableEq ι] in
theorem r6j {f : Qb ℝ ι × ℝ → F}
    {p : Qb ℝ ι × ℝ} (hp : p ∉ tsupport f) : ajI f p = 0 := by
  simp [ajI, fderiv_of_notMem_tsupport ℝ hp]
omit [DecidableEq ι] in
theorem adUm (f : Qb ℝ ι × ℝ → F) :
    tsupport (ajI f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro p hp
  by_contra h
  exact hp (r6j h)
theorem adUn (A : Matrix ι ι ℝ)
    {f : Qb ℝ ι × ℝ → F} {p : Qb ℝ ι × ℝ}
    (hp : p ∉ tsupport f) : cNu A f p = 0 := by
  have hd : p ∉ tsupport (ajI f) :=
    fun h => hp (adUm f h)
  simp [cNu, azY, fderiv_of_notMem_tsupport ℝ hp,
    r6j hd, Kernel.a0t]
omit [DecidableEq ι] in
theorem adUo
    {χ : Qb ℝ ι × ℝ → ℝ} {f : Qb ℝ ι × ℝ → F}
    (hχ : Qc ℝ ∞ χ) (hf : Qc ℝ ∞ f) (p : Qb ℝ ι × ℝ)
    (hc : (fun y => χ (y, p.2)) =ᶠ[nhds p.1] fun _ => χ p) :
    ajI (ajI (fun q => χ q • f q)) p -
      χ p • ajI (ajI f) p = 0 := by
  have h₁ : ajI χ p = 0 := by
    rw [← b4S hχ, hc.fderiv_eq]
    simp
  have h₂ : ajI (ajI χ) p = 0 := by
    rw [← cY3 hχ, hc.fderiv.fderiv_eq]
    simp
  have h := r6k
    (χ := fun y => χ (y, p.2)) (f := fun y => f (y, p.2))
    (hχ.comp (contDiff_id.prodMk contDiff_const))
    (hf.comp (contDiff_id.prodMk contDiff_const)) p.1
  have hsmooth : Qc ℝ ∞ (fun q => χ q • f q) := hχ.smul hf
  rw [cY3 hsmooth, cY3 hf,
    b4S hχ, b4S hf, cY3 hχ] at h
  simpa [h₁, h₂] using h
theorem r6l
    (A : Matrix ι ι ℝ) {L K B G c₁ c₂ Q ρ : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hQ : 0 ≤ Q) (hρ : 0 < ρ)
    (hA : ∀ i j, ‖A i j‖ ≤ L)
    {χ : Qb ℝ ι × ℝ → ℝ} {f : Qb ℝ ι × ℝ → F}
    (hχ : Qc ℝ ∞ χ) (hf : Qc ℝ ∞ f)
    (x : Qb ℝ ι) (p : Qb ℝ ι × ℝ)
    (c7Y : ‖χ p‖ ≤ 1)
    (hχ₁ : ‖ajI χ p‖ ≤ c₁)
    (hχ₂ : ‖ajI (ajI χ) p‖ ≤ c₂)
    (iJ : ‖p.1 - x‖ < ρ →
      (fun y => χ (y, p.2)) =ᶠ[nhds p.1] fun _ => χ p)
    (hb : p ∈ tsupport χ → ‖f p‖ ≤ B)
    (hg : p ∈ tsupport χ → ‖ajI f p‖ ≤ G)
    (hr : p ∈ tsupport χ → ‖cNu A f p‖ ≤ K * ‖p.1 - x‖ ^ (1 / 2 : ℝ))
    (hdt : p ∈ tsupport χ → ‖azY χ p‖ * ‖f p‖ ≤ Q) :
    ‖cNu A (fun q => χ q • f q) p‖ ≤
      (K + (Fintype.card ι : ℝ) ^ 2 * L * (2 * c₁ * G + c₂ * B) /
        ρ ^ (1 / 2 : ℝ)) * ‖p.1 - x‖ ^ (1 / 2 : ℝ) + Q := by
  by_cases hp : p ∈ tsupport χ
  · have hmain : ‖χ p‖ * ‖cNu A f p‖ ≤ K * ‖p.1 - x‖ ^ (1 / 2 : ℝ) := by
      calc
        _ ≤ 1 * (K * ‖p.1 - x‖ ^ (1 / 2 : ℝ)) := by gcongr; exact hr hp
        _ = _ := one_mul _
    have hcomm : ‖Kernel.a0t A
        (ajI (ajI (fun q => χ q • f q)) p -
          χ p • ajI (ajI f) p)‖ ≤
        ((Fintype.card ι : ℝ) ^ 2 * L * (2 * c₁ * G + c₂ * B) /
          ρ ^ (1 / 2 : ℝ)) * ‖p.1 - x‖ ^ (1 / 2 : ℝ) := by
      by_cases hn : ‖p.1 - x‖ < ρ
      · rw [adUo hχ hf p (iJ hn)]
        simp only [Kernel.a0t, _root_.zero_apply, smul_zero,
          Finset.sum_const_zero, norm_zero]
        positivity
      · have hh := r6k
          (χ := fun y => χ (y, p.2)) (f := fun y => f (y, p.2))
          (hχ.comp (contDiff_id.prodMk contDiff_const))
          (hf.comp (contDiff_id.prodMk contDiff_const)) p.1
        have hsmooth : Qc ℝ ∞ (fun q => χ q • f q) := hχ.smul hf
        rw [cY3 hsmooth, cY3 hf,
          b4S hχ, b4S hf, cY3 hχ] at hh
        have aq1 : ‖Kernel.a0t A
            (ajI (ajI (fun q => χ q • f q)) p -
              χ p • ajI (ajI f) p)‖ ≤
            (Fintype.card ι : ℝ) ^ 2 * L * (2 * c₁ * G + c₂ * B) := by
          refine (adUj A hL hA _).trans ?_
          refine mul_le_mul_of_nonneg_left hh (by positivity) |>.trans ?_
          gcongr
          · exact hg hp
          · exact hb hp
        refine aq1.trans ?_
        have hpow : ρ ^ (1 / 2 : ℝ) ≤ ‖p.1 - x‖ ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hρ.le (le_of_not_gt hn) (by norm_num)
        have hpos : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ _
        calc
          _ = ((Fintype.card ι : ℝ) ^ 2 * L * (2 * c₁ * G + c₂ * B) /
              ρ ^ (1 / 2 : ℝ)) * ρ ^ (1 / 2 : ℝ) := (div_mul_cancel₀ _ hpos.ne').symm
          _ ≤ _ := by gcongr
    rw [adUk A hχ hf]
    refine (norm_sub_le _ _).trans ?_
    have htri := norm_add_le (χ p • cNu A f p) (azY χ p • f p)
    simp only [norm_smul] at htri
    nlinarith [hdt hp]
  · rw [adUn A
      (fun h => hp (tsupport_smul_subset_left χ f h))]
    rw [norm_zero]
    positivity
theorem adUp
    {a : Qb ℝ ι → Qb ℝ ι →L[ℝ] Qb ℝ ι}
    {f : Qb ℝ ι × ℝ → F} {H M : ℝ} (hH : 0 ≤ H)
    (x y : Qb ℝ ι) (s : ℝ)
    (ha : ‖a y - a x‖ ≤ H * ‖y - x‖ ^ (1 / 2 : ℝ))
    (hD : ‖ajI (ajI f) (y, s)‖ ≤ M)
    (aXY : azY f (y, s) =
      Kernel.a0t (a8R (a y)) (ajI (ajI f) (y, s))) :
    ‖cNu (a8R (a x)) f (y, s)‖ ≤
      ((Fintype.card ι : ℝ) ^ 2 * H * M) * ‖y - x‖ ^ (1 / 2 : ℝ) := by
  have hid (A B : Matrix ι ι ℝ)
      (D : Qb ℝ ι →L[ℝ] Qb ℝ ι →L[ℝ] F) :
      Kernel.a0t A D - Kernel.a0t B D = Kernel.a0t (A - B) D := by
    simp [Kernel.a0t, sub_smul, Finset.sum_sub_distrib]
  rw [cNu, aXY, hid]
  exact adUq hH ha hD
end Poincare.acI.Interior
end
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaH
theorem fMP
    {M : Type u} [Qd M] [CompactSpace M]
    {T K : ℝ} (hT : 0 < T) (f v : ℝ → M → ℝ)
    (hf : Ql (Function.uncurry f) (Icc 0 T ×ˢ (univ : Set M)))
    (hderiv : ∀ t ∈ Icc 0 T, ∀ x : M,
      HasDerivWithinAt (fun s ↦ f s x) (v t x) (Icc 0 T) t)
    (hmin : ∀ t ∈ Ioc 0 T, ∀ x : M,
      (∀ y : M, f t x ≤ f t y) → f t x ≤ 0 → -K * f t x ≤ v t x)
    (oC : ∀ x : M, 0 ≤ f 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x : M, 0 ≤ f t x := by
  have hcont : Ql (fun p : M × ℝ ↦ -f p.2 p.1)
      (univ ×ˢ Icc 0 T) :=
    hf.neg.comp continuous_swap.continuousOn (fun _ hp ↦ ⟨hp.2, hp.1⟩)
  have h := Poincare.acI.dyL
    (F := fun x t ↦ -f t x) (F' := fun x t ↦ -v t x) (K := -K) hcont
    (fun x t ht ↦ (hderiv t ⟨ht.1.le, ht.2⟩ x).neg)
    (fun x t ht hneg oD ↦ by
      have hv := hmin t ht x (fun y ↦ neg_le_neg_iff.mp (oD y)) (by linarith)
      linarith)
    (fun x ↦ neg_nonpos.mpr (oC x))
  exact fun t ht x ↦ neg_nonpos.mp (h x t ht)
end PoincareMT.aaH
end
section
open MeasureTheory Set
noncomputable section
namespace PoincareMT
theorem oho
    {lambda c T t : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (ht : t ∈ uIcc (0 : ℝ) T) :
    aTq lambda c f t = c +
      ∫ s in (0 : ℝ)..t, f s - lambda * aTq lambda c f s := by
  have hft : IntervalIntegrable f volume 0 t := hf.mono_set (uIcc_subset_uIcc_left ht)
  have hu := i9v
    (lambda := lambda) (c := c) hft
  have anz :
      (∫ s in (0 : ℝ)..t, f s - lambda * aTq lambda c f s) =
        aTq lambda c f t - c := by
    calc
      _ = ∫ s in (0 : ℝ)..t, deriv (aTq lambda c f) s := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [r75 (lambda := lambda) (c := c) hft]
          with s hs hmem
        exact (hs (uIoc_subset_uIcc hmem)).deriv.symm
      _ = aTq lambda c f t - aTq lambda c f 0 :=
        hu.integral_deriv_eq_sub
      _ = _ := by rw [nzx]
  linarith
theorem adZu
    {lambda c T t : ℝ} {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (uIoc (0 : ℝ) T)] g)
    (ht : t ∈ uIcc (0 : ℝ) T) :
    aTq lambda c f t = aTq lambda c g t := by
  have hsub : uIoc (0 : ℝ) t ⊆ uIoc (0 : ℝ) T :=
    uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc_left ht)
  have hfg' := ae_restrict_of_ae_restrict_of_subset hsub hfg
  unfold aTq
  apply congrArg (fun z : ℝ => Real.exp (-lambda * t) * (c + z))
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [hfg'] with s hs
  rw [hs]
theorem adZv
    {lambda c T t : ℝ} {f : ℝ → ℝ} (aaY : 0 ≤ lambda)
    (hf : IntervalIntegrable f volume 0 T)
    (hf2 : IntervalIntegrable (fun s => f s ^ 2) volume 0 T)
    (ht : t ∈ Icc (0 : ℝ) T) :
    lambda * aTq lambda c f t ^ 2 ≤
      (∫ s in (0 : ℝ)..t, f s ^ 2) + lambda * c ^ 2 := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc le_rfl ht.2
  have he := r76
    (lambda := lambda) (c := c) (hf.mono_set hsub) (hf2.mono_set hsub)
  have hD : 0 ≤ ∫ s in (0 : ℝ)..t,
      (f s - lambda * aTq lambda c f s) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall ht.1 (fun _ => sq_nonneg _)
  have hA : 0 ≤ ∫ s in (0 : ℝ)..t,
      (lambda * aTq lambda c f s) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall ht.1 (fun _ => sq_nonneg _)
  linarith
theorem adZp
    {lambda c T t : ℝ} {f : ℝ → ℝ} (aaY : 0 ≤ lambda)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T)))
    (ht : t ∈ Icc (0 : ℝ) T) :
    lambda * aTq lambda c f t ^ 2 ≤
      (∫ s in (0 : ℝ)..t, f s ^ 2) + lambda * c ^ 2 := by
  obtain ⟨hfi, hfi2⟩ := e7i (ht.1.trans ht.2) hf
  exact adZv aaY hfi hfi2 ht
end PoincareMT
end
end
section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace PoincareMT.amv
variable {iota : Type*}
def aD0 (lambda : iota → NNReal) (F : ℝ → State iota) (t : ℝ) : State iota :=
  ∫ s in (0 : ℝ)..t, a2M lambda F s
@[simp] theorem kZf (lambda : iota → NNReal) (F : ℝ → State iota) :
    aD0 lambda F 0 = 0 := by
  simp [aD0]
end PoincareMT.amv
end
end
section
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PoincareMT.gry
open amv (aeL)
variable {E F G : Type*} [Qh E] [Qp ℝ E]
  [Qh F] [Qp ℝ F]
  [Qh G] [Qp ℝ G] {T : ℝ}
abbrev b9O (E : Type*) [Qd E] (T : ℝ) := C(Icc (0 : ℝ) T, E)
abbrev cI8 (E : Type*) [Qh E] (T : ℝ) := Lp E 2 (aeL T)
def gh2 (hT : 0 ≤ T) (A : b9O E T) : ℝ → E :=
  IccExtend hT A
theorem adXG (hT : 0 ≤ T) (A : b9O E T) :
    Qe (gh2 hT A) := A.continuous.Icc_extend'
theorem adXH (hT : 0 ≤ T) (A : b9O E T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : gh2 hT A t = A ⟨t, ht⟩ :=
  IccExtend_of_mem hT A ht
theorem adXI (hT : 0 ≤ T) (A : b9O E T) (t : ℝ) :
    ‖gh2 hT A t‖ ≤ ‖A‖ :=
  A.norm_coe_le_norm (projIcc 0 T hT t)
theorem r7B (hT : 0 ≤ T) (B : E →L[ℝ] F →L[ℝ] G)
    (A : b9O E T) (V : ℝ → F) (t : ℝ) :
    ‖B (gh2 hT A t) (V t)‖ ≤ ‖B‖ * ‖A‖ * ‖V t‖ := by
  exact (B.le_opNorm₂ _ _).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (adXI hT A t) (norm_nonneg B))
      (norm_nonneg (V t)))
theorem r7C (hT : 0 ≤ T) (B : E →L[ℝ] F →L[ℝ] G)
    (A : b9O E T) {V : ℝ → F} (hV : MemLp V 2 (aeL T)) :
    MemLp (fun t => B (gh2 hT A t) (V t)) 2 (aeL T) := by
  apply hV.of_le_mul
    (B.aestronglyMeasurable_comp₂
      (adXG hT A).aestronglyMeasurable hV.aestronglyMeasurable)
  exact Eventually.of_forall (r7B hT B A V)
def product (hT : 0 ≤ T) (B : E →L[ℝ] F →L[ℝ] G)
    (A : b9O E T) (V : cI8 F T) : cI8 G T :=
  (r7C hT B A (Lp.memLp V)).toLp
    (fun t => B (gh2 hT A t) (V t))
theorem d1z (hT : 0 ≤ T) (B : E →L[ℝ] F →L[ℝ] G)
    (A : b9O E T) (V : cI8 F T) :
    product hT B A V =ᵐ[aeL T]
      (fun t => B (gh2 hT A t) (V t)) :=
  (r7C hT B A (Lp.memLp V)).coeFn_toLp
theorem jpO (hT : 0 ≤ T) (B : E →L[ℝ] F →L[ℝ] G)
    (A : b9O E T) (V : cI8 F T) :
    ∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
      product hT B A V t = B (A ⟨t, ht⟩) (V t) := by
  filter_upwards [d1z hT B A V] with t ht
  intro htmem
  rw [ht, adXH hT A htmem]
theorem adXJ (hT : 0 ≤ T) (B : E →L[ℝ] F →L[ℝ] G)
    (A : b9O E T) (V : cI8 F T) :
    ‖product hT B A V‖ ≤ ‖B‖ * ‖A‖ * ‖V‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [d1z hT B A V] with t ht
  rw [ht]
  exact r7B hT B A V t
theorem adXK (hT : 0 ≤ T) (B : E →L[ℝ] F →L[ℝ] G)
    (A C : b9O E T) (V : cI8 F T) :
    product hT B (A + C) V = product hT B A V + product hT B C V := by
  apply Lp.ext
  filter_upwards [d1z hT B (A + C) V, d1z hT B A V,
    d1z hT B C V, Lp.coeFn_add (product hT B A V) (product hT B C V)]
      with t hAC hA hC hadd
  simp only [hAC, hadd, Pi.add_apply, hA, hC]
  change B (A (projIcc 0 T hT t) + C (projIcc 0 T hT t)) (V t) =
    B (A (projIcc 0 T hT t)) (V t) + B (C (projIcc 0 T hT t)) (V t)
  rw [map_add, ContinuousLinearMap.add_apply]
theorem adXL (hT : 0 ≤ T) (B : E →L[ℝ] F →L[ℝ] G)
    (a : ℝ) (A : b9O E T) (V : cI8 F T) :
    product hT B (a • A) V = a • product hT B A V := by
  apply Lp.ext
  filter_upwards [d1z hT B (a • A) V, d1z hT B A V,
    Lp.coeFn_smul a (product hT B A V)] with t haA hA hsmul
  simp only [haA, hsmul, Pi.smul_apply, hA]
  change B (a • A (projIcc 0 T hT t)) (V t) =
    a • B (A (projIcc 0 T hT t)) (V t)
  rw [map_smul, ContinuousLinearMap.smul_apply]
theorem adXM (hT : 0 ≤ T) (B : E →L[ℝ] F →L[ℝ] G)
    (A : b9O E T) (V W : cI8 F T) :
    product hT B A (V + W) = product hT B A V + product hT B A W := by
  apply Lp.ext
  filter_upwards [d1z hT B A (V + W), d1z hT B A V,
    d1z hT B A W, Lp.coeFn_add V W,
    Lp.coeFn_add (product hT B A V) (product hT B A W)] with t hVW hV hW hin hout
  simp only [hVW, hout, Pi.add_apply, hV, hW, hin, map_add]
theorem adXN (hT : 0 ≤ T) (B : E →L[ℝ] F →L[ℝ] G)
    (a : ℝ) (A : b9O E T) (V : cI8 F T) :
    product hT B A (a • V) = a • product hT B A V := by
  apply Lp.ext
  filter_upwards [d1z hT B A (a • V), d1z hT B A V,
    Lp.coeFn_smul a V, Lp.coeFn_smul a (product hT B A V)] with t haV hV hin hout
  simp only [haV, hout, Pi.smul_apply, hV, hin, map_smul]
def adXO (hT : 0 ≤ T) (B : E →L[ℝ] F →L[ℝ] G) :
    b9O E T →ₗ[ℝ] cI8 F T →ₗ[ℝ] cI8 G T :=
  LinearMap.mk₂ ℝ (product hT B) (adXK hT B)
    (adXL hT B) (adXM hT B) (adXN hT B)
def eLr (hT : 0 ≤ T) (B : E →L[ℝ] F →L[ℝ] G) :
    b9O E T →L[ℝ] cI8 F T →L[ℝ] cI8 G T :=
  (adXO hT B).mkContinuous₂ ‖B‖ (fun A V => by
    change ‖product hT B A V‖ ≤ ‖B‖ * ‖A‖ * ‖V‖
    exact adXJ hT B A V)
@[simp] theorem afFC (hT : 0 ≤ T) (B : E →L[ℝ] F →L[ℝ] G)
    (A : b9O E T) (V : cI8 F T) :
    eLr hT B A V = product hT B A V := rfl
end PoincareMT.gry
end
end
section
set_option autoImplicit true
open Set Filter MeasureTheory ContinuousLinearMap
open Poincare.Analysis.Convolution
open scoped ContDiff Topology Convolution ENNReal
noncomputable section
set_option synthInstance.maxSize 256
namespace Poincare.Analysis.acI.aq7.Canonical
local instance {n : ℕ} : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
theorem ad37
    {n : ℕ} (u : Lp ℝ 2 (volume : Measure (l9 n)))
    {ρ : l9 n → ℝ} (hρ : Qc ℝ ∞ ρ) (hρc : Qa ρ)
    (al5 : (∫ y, ρ y) = 1) {r : ℕ → ℝ} (hr : ∀ m, 0 < r m)
    (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun m => ∫ y : l9 n,
      aqB ρ (r m) y • (DomAddAct.mk (-y) +ᵥ u)) atTop (𝓝 u) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : ContinuousVAdd (l9 n)ᵈᵃᵃ
      (Lp ℝ 2 (volume : Measure (l9 n))) :=
    MeasureTheory.Lp.instContinuousVAddDomAddAct
  let T : l9 n → Lp ℝ 2 (volume : Measure (l9 n)) :=
    fun y => DomAddAct.mk y +ᵥ u
  have hT : Qe T := DomAddAct.continuous_mk.vadd continuous_const
  let M : ℝ := ∫ y, ‖ρ y‖
  have hM : 0 ≤ M := integral_nonneg (fun y => norm_nonneg _)
  obtain ⟨R, aja, hR⟩ := hρc.isBounded.exists_pos_norm_lt
  rw [Metric.tendsto_nhds]
  intro ε hε
  have gil : 0 < ε / (2 * (M + 1)) := by positivity
  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.continuousAt_iff.mp hT.continuousAt (ε / (2 * (M + 1))) gil
  filter_upwards [hlim.eventually_lt_const (div_pos hδ aja)] with m hm
  have jg : Qc ℝ ∞ (aqB ρ (r m)) :=
    contDiff_const.mul (hρ.comp (contDiff_id.const_smul (r m)⁻¹))
  have hcompact : Qa (aqB ρ (r m)) :=
    (hρc.comp_homeomorph
      (Homeomorph.smul (Units.mk0 (r m)⁻¹ (inv_ne_zero (hr m).ne')))).mul_left
  have hsupport : Function.support (aqB ρ (r m)) ⊆
      Metric.ball (0 : l9 n) (r m * R) := by
    intro y hy
    have hρy : ρ ((r m)⁻¹ • y) ≠ 0 := by
      intro he
      exact hy (by simp [aqB, he])
    have hb := hR _ (subset_tsupport ρ hρy)
    have hn : ‖(r m)⁻¹ • y‖ = (r m)⁻¹ * ‖y‖ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos (hr m)]
    rw [hn] at hb
    have hb' := mul_lt_mul_of_pos_left hb (hr m)
    simpa [mem_ball_zero_iff, ← mul_assoc, (hr m).ne'] using hb'
  have habs : (∫ y, ‖aqB ρ (r m) y‖) = M := by
    have he : (fun y => ‖aqB ρ (r m) y‖) =
        aqB (fun y => ‖ρ y‖) (r m) := by
      funext y
      simp only [aqB, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow,
        abs_of_pos (hr m)]
    rw [he, fAN volume _ (hr m)]
  have hd := dist_convolution_le' (μ := volume) (lsmul ℝ ℝ) gil.le
    (jg.continuous.integrable_of_hasCompactSupport hcompact) hsupport
    hT.aestronglyMeasurable (x₀ := 0) (z₀ := u)
    (fun y hy => by
      have he := (hmod ((Metric.mem_ball.mp hy).trans
        ((lt_div_iff₀ aja).mp hm))).le
      simpa [T] using he)
  simp only [lsmul_apply, integral_smul_const,
    fAN volume ρ (hr m), al5, one_smul, habs] at hd
  have hb : (‖(lsmul ℝ ℝ : ℝ →L[ℝ]
      (Lp ℝ 2 (volume : Measure (l9 n))) →L[ℝ]
      (Lp ℝ 2 (volume : Measure (l9 n))))‖ * M) *
      (ε / (2 * (M + 1))) ≤ M * (ε / (2 * (M + 1))) := by
    apply mul_le_mul_of_nonneg_right _ gil.le
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (opNorm_lsmul_le (𝕜 := ℝ) (R := ℝ)
        (E := Lp ℝ 2 (volume : Measure (l9 n)))) hM
  have cQ : M * (ε / (2 * (M + 1))) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2 * (M + 1))]
    nlinarith
  simpa only [convolution, lsmul_apply, zero_sub, T] using
    hd.trans_lt (hb.trans_lt cQ)
private theorem ad38
    {n : ℕ} (u : Lp ℝ 2 (volume : Measure (l9 n)))
    {η φ : l9 n → ℝ} (hη : Qe η) (hηc : Qa η)
    (hφ : Qe φ) (hφc : Qa φ) :
    Integrable (fun p : l9 n × l9 n =>
      η p.1 * (φ p.2 * u (p.2 - p.1))) (volume.prod volume) := by
  have hφ2 : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport hφc
  have hut (y : l9 n) : MemLp (fun x => u (x - y)) 2 volume := by
    exact (Lp.memLp u).comp_measurePreserving (measurePreserving_sub_right volume y)
  have hsec (y : l9 n) : Integrable (fun x => φ x * u (x - y)) volume :=
    hφ2.integrable_mul (hut y)
  have hmeas : StronglyMeasurable (fun p : l9 n × l9 n =>
      η p.1 * (φ p.2 * u (p.2 - p.1))) :=
    (hη.stronglyMeasurable.comp_measurable measurable_fst).mul
      ((hφ.stronglyMeasurable.comp_measurable measurable_snd).mul
        ((Lp.stronglyMeasurable u).comp_measurable (measurable_snd.sub measurable_fst)))
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨Eventually.of_forall (fun y => (hsec y).const_mul (η y)), ?_⟩
  let C : ℝ := ((∫ x, φ x ^ 2) + ∫ x, (u x) ^ 2) / 2
  have hbound (y : l9 n) : (∫ x, ‖φ x * u (x - y)‖) ≤ C := by
    have hi := integral_mono (hsec y).norm
      ((hφ2.integrable_sq.add (hut y).integrable_sq).div_const 2)
      (fun x => by
        simp only [Pi.add_apply]
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        nlinarith [sq_nonneg (|φ x| - |u (x-y)|), sq_abs (φ x), sq_abs (u (x-y))])
    have he : (∫ x, (u (x-y)) ^ 2) = ∫ x, (u x) ^ 2 :=
      integral_sub_right_eq_self (fun x => (u x) ^ 2) y
    simpa only [Pi.add_apply, integral_div, integral_add hφ2.integrable_sq (hut y).integrable_sq,
      he, C] using hi
  apply ((hη.integrable_of_hasCompactSupport hηc).norm.mul_const C).mono'
    hmeas.aestronglyMeasurable.norm.integral_prod_right'
  filter_upwards [] with y
  rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
  simp only [norm_mul, integral_const_mul]
  simpa only [norm_mul] using mul_le_mul_of_nonneg_left (hbound y) (norm_nonneg (η y))
theorem ad39
    {n : ℕ} (u : Lp ℝ 2 (volume : Measure (l9 n)))
    {η : l9 n → ℝ} (hη : Qe η) (hηc : Qa η) :
    ((∫ y : l9 n, η y • (DomAddAct.mk (-y) +ᵥ u)) :
      Lp ℝ 2 (volume : Measure (l9 n))) =ᵐ[volume]
      asz η u := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : ContinuousVAdd (l9 n)ᵈᵃᵃ
      (Lp ℝ 2 (volume : Measure (l9 n))) :=
    MeasureTheory.Lp.instContinuousVAddDomAddAct
  let T : l9 n → Lp ℝ 2 (volume : Measure (l9 n)) :=
    fun y => η y • (DomAddAct.mk (-y) +ᵥ u)
  have hT : Qe T := hη.smul
    ((DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const)
  have hTc : Qa T := hηc.smul_right
  have hTi : Integrable T volume := hT.integrable_of_hasCompactSupport hTc
  have hconv : Qe (asz η u) := by
    rw [gij]
    exact hηc.continuous_convolution_left (lsmul ℝ ℝ) hη
      ((Lp.memLp u).locallyIntegrable (by norm_num))
  apply ae_eq_of_integral_contDiff_smul_eq
    (Lp.memLp _ |>.locallyIntegrable (by norm_num)) hconv.locallyIntegrable
  intro φ hφ hφc
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  let v : Lp ℝ 2 (volume : Measure (l9 n)) := hφ2.toLp φ
  have hv : v =ᵐ[volume] φ := hφ2.coeFn_toLp
  have hinner (w : Lp ℝ 2 (volume : Measure (l9 n))) :
      inner ℝ v w = ∫ x, φ x * w x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    simp [hx, mul_comm]
  calc
    (∫ x, φ x • (∫ y, T y) x) = inner ℝ v (∫ y, T y) := by
      rw [hinner]
      rfl
    _ = ∫ y, inner ℝ v (T y) := (integral_inner (𝕜 := ℝ) hTi v).symm
    _ = ∫ y, ∫ x, η y * (φ x * u (x-y)) := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [hinner]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul (η y) (DomAddAct.mk (-y) +ᵥ u),
        DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-y)) u] with x hx ht
      change φ x * (η y • (DomAddAct.mk (-y) +ᵥ u)) x = _
      rw [hx]
      change φ x * (η y * (DomAddAct.mk (-y) +ᵥ u) x) = _
      rw [ht]
      simp [sub_eq_add_neg, add_comm, mul_left_comm]
    _ = ∫ x, ∫ y, η y * (φ x * u (x-y)) :=
      integral_integral_swap (ad38 u
        hη hηc hφ.continuous hφc)
    _ = ∫ x, φ x • asz η u x := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [gij]
      simp only [convolution, lsmul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      ring
private theorem nAg
    {n : ℕ} {u η : l9 n → ℝ} (hu : MemLp u 2 volume)
    (hη : Qe η) (hηc : Qa η) :
    ((∫ y : l9 n, η y • (DomAddAct.mk (-y) +ᵥ hu.toLp u)) :
      Lp ℝ 2 (volume : Measure (l9 n))) =ᵐ[volume]
      asz η u := by
  refine (ad39 (hu.toLp u) hη hηc).trans ?_
  filter_upwards [] with x
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with y hy
  rw [hy]
theorem d1J
    {n : ℕ} {u η : l9 n → ℝ} (hu : MemLp u 2 volume)
    (hη : Qe η) (hηc : Qa η) :
    MemLp (asz η u) 2 volume :=
  MemLp.ae_eq (nAg hu hη hηc) (Lp.memLp _)
theorem r9H
    {n : ℕ} {u η : l9 n → ℝ} (hu : MemLp u 2 volume)
    (hη : Qe η) (hηc : Qa η) :
    ‖(d1J hu hη hηc).toLp (asz η u)‖ ≤
      (∫ y, ‖η y‖) * ‖hu.toLp u‖ := by
  have he : (d1J hu hη hηc).toLp (asz η u) =
      ∫ y : l9 n, η y • (DomAddAct.mk (-y) +ᵥ hu.toLp u) :=
    Lp.ext ((d1J hu hη hηc).coeFn_toLp.trans
      (nAg hu hη hηc).symm)
  rw [he]
  simpa only [norm_smul, DomAddAct.norm_vadd_Lp, integral_mul_const] using
    norm_integral_le_integral_norm
      (fun y : l9 n => η y • (DomAddAct.mk (-y) +ᵥ hu.toLp u))
theorem ad4a
    {n : ℕ} {u ρ : l9 n → ℝ} (hu : MemLp u 2 volume)
    (hρ : Qc ℝ ∞ ρ) (hρc : Qa ρ)
    (al5 : (∫ y, ρ y) = 1) {r : ℕ → ℝ} (hr : ∀ m, 0 < r m)
    (hlim : Tendsto r atTop (𝓝 0)) :
    ∃ hm : ∀ m, MemLp (aBP u ρ (r m)) 2 volume,
      Tendsto (fun m => (hm m).toLp (aBP u ρ (r m))) atTop
        (𝓝 (hu.toLp u)) := by
  let A (m : ℕ) : Lp ℝ 2 (volume : Measure (l9 n)) :=
    ∫ y, aqB ρ (r m) y • (DomAddAct.mk (-y) +ᵥ hu.toLp u)
  have he (m : ℕ) : A m =ᵐ[volume] aBP u ρ (r m) := by
    have jg : Qc ℝ ∞ (aqB ρ (r m)) :=
      contDiff_const.mul (hρ.comp (contDiff_id.const_smul (r m)⁻¹))
    have hcompact : Qa (aqB ρ (r m)) :=
      (hρc.comp_homeomorph
        (Homeomorph.smul (Units.mk0 (r m)⁻¹ (inv_ne_zero (hr m).ne')))).mul_left
    exact nAg hu jg.continuous hcompact
  have hm (m : ℕ) : MemLp (aBP u ρ (r m)) 2 volume :=
    MemLp.ae_eq (he m) (Lp.memLp (A m))
  refine ⟨hm, ?_⟩
  have hrep (m : ℕ) : (hm m).toLp (aBP u ρ (r m)) = A m :=
    Lp.ext ((hm m).coeFn_toLp.trans (he m).symm)
  simpa only [hrep] using
    ad37 (hu.toLp u) hρ hρc al5 hr hlim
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
private theorem ad3B
    {U : Set (l9 n)} (hU : IsOpen U)
    {q : l9 n → ℝ} (hq : ContDiffOn ℝ ∞ q U)
    {z : l9 n} (χ : ContDiffBump z) (hχU : tsupport χ ⊆ U) :
    Qc ℝ ∞ (fun y => χ y * q y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport (fun w => χ w * q w)
  · have hyU := hχU (tsupport_mul_subset_left hy)
    exact χ.contDiff.contDiffAt.mul ((hq y hyU).contDiffAt (hU.mem_nhds hyU))
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy)
theorem ad3C
    {U : Set (l9 n)} (hU : IsOpen U)
    {a : Fin n → Fin n → l9 n → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    {z : l9 n} (hz : z ∈ U) {κ : ℝ} (hκ : 0 < κ)
    (aZT : ∀ ξ : Euclid n, κ * ‖ξ‖ ^ 2 ≤
      ∑ i, ∑ j, a i j z * ξ i * ξ j) :
    ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ U ∧
      ∀ (v : l9 n → ℝ), Qc ℝ ∞ v → Qa v →
        tsupport v ⊆ ball z r →
        (∫ y, (ait v y) ^ 2) + (κ ^ 2 / 2) *
            (∫ y, ∑ i, ∑ j, (akD i j v y) ^ 2) ≤
          2 * (∫ y, (ait v y - ∑ i, ∑ j, a i j y * akD i j v y) ^ 2) := by
  let osc : l9 n → ℝ := fun y => ∑ i, ∑ j, (a i j y - a i j z) ^ 2
  have hc : ContinuousAt osc z := by
    have hcOn : Ql osc U := by
      apply continuousOn_finsetSum
      intro i hi
      apply continuousOn_finsetSum
      intro j hj
      exact ((ha i j).continuousOn.sub continuousOn_const).pow 2
    exact hcOn.continuousAt (hU.mem_nhds hz)
  have ho : osc z = 0 := by simp [osc]
  have cQ : ∀ᶠ y in 𝓝 z, osc y < (κ / 2) ^ 2 := by
    exact hc.eventually (gt_mem_nhds (by rw [ho]; positivity))
  obtain ⟨δ, hδ, eMs⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds hz) cQ)
  let χ : ContDiffBump z :=
    { rIn := δ / 4
      rOut := δ / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hχU : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    intro y hy
    exact (eMs ((mem_closedBall.mp hy).trans_lt (by change δ / 2 < δ; linarith))).1
  let a' : Fin n → Fin n → l9 n → ℝ := fun i j y => χ y * a i j y
  have ha' (i j : Fin n) : Qe (a' i j) :=
    (ad3B hU (ha i j) χ hχU).continuous
  have heq (i j : Fin n) {y : l9 n} (hy : y ∈ ball z (δ / 4)) :
      a' i j y = a i j y := by
    change χ y * a i j y = a i j y
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
  refine ⟨δ / 4, by positivity, ?_, ?_⟩
  · intro y hy
    exact (eMs ((mem_closedBall.mp hy).trans_lt (by linarith))).1
  intro v hv hvc hvs
  have aE5 : ∀ y ∈ tsupport v,
      (∑ i, ∑ j, (a' i j y - a i j z) ^ 2) ≤ (κ / 2) ^ 2 := by
    intro y hy
    simp_rw [heq _ _ (hvs hy)]
    exact le_of_lt (eMs ((mem_ball.mp (hvs hy)).trans (by linarith))).2
  have hbound := ad3m hκ
    (show 2 * (κ / 2) ^ 2 < κ ^ 2 by nlinarith [sq_pos_of_pos hκ])
    aZT ha' hv hvc aE5
  have aiL : κ ^ 2 - 2 * (κ / 2) ^ 2 = κ ^ 2 / 2 := by ring
  rw [aiL] at hbound
  convert hbound using 1
  congr 2
  funext y
  by_cases hy : y ∈ tsupport v
  · simp_rw [heq _ _ (hvs hy)]
  · have hzero (i j : Fin n) : akD i j v y = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact hy (((tsupport_fderiv_apply_subset ℝ (ajA i)).trans
        (tsupport_fderiv_apply_subset ℝ (ajA j))) h)
    simp only [hzero, mul_zero, Finset.sum_const_zero]
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ}
theorem ad3N
    {a : Fin n → Fin n → l9 n → ℝ} {χ : l9 n → ℝ} {κ M : ℝ}
    (hκ : 0 < κ) (hM : 0 ≤ M) (ha : ∀ i j, Qc ℝ ∞ (a i j))
    (hχ : Qc ℝ ∞ χ) (hχc : Qa χ)
    (aZT : ∀ z ∈ tsupport χ, ∀ ξ : Euclid n,
      κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j z * ξ i * ξ j) :
    ∃ B : ℝ, 0 < B ∧ ∀ {u f : l9 n → ℝ} {F : Fin n → l9 n → ℝ},
      Qc ℝ ∞ u → Qc ℝ ∞ f → (∀ i, Qc ℝ ∞ (F i)) →
      (∀ z ∈ tsupport χ, |u z| ≤ M) → (∀ z ∈ tsupport χ, |f z| ≤ M) →
      (∀ i z, z ∈ tsupport χ → |F i z| ≤ M) →
      (∀ z ∈ tsupport χ, ait u z -
        ∑ i, wW i (fun y => ∑ j, a i j y * wW j u y) z =
        f z + ∑ i, wW i (F i) z) →
      (∫ z, ∑ i, (χ z * wW i u z) ^ 2) ≤ B := by
  let S : l9 n → ℝ := fun z => χ z ^ 2
  let T : l9 n → ℝ := fun z => |χ z * ait χ z|
  let C : l9 n → ℝ := fun z => ∑ i, |χ z * wW i χ z|
  let P : l9 n → ℝ := fun z => ∑ i,
    (|χ z| + 2 * ∑ j, |wW j χ z * a j i z|) ^ 2
  have hzero {z : l9 n} (hz : z ∉ tsupport χ) :
      χ z = 0 ∧ ∀ i, wW i χ z = 0 := by
    refine ⟨image_eq_zero_of_notMem_tsupport hz, fun i => ?_⟩
    exact image_eq_zero_of_notMem_tsupport
      (fun h => hz (tsupport_fderiv_apply_subset ℝ (ajA i) h))
  have hint {g : l9 n → ℝ} (hg : Qe g)
      (hg0 : ∀ z, z ∉ tsupport χ → g z = 0) : Integrable g :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.intro hχc hg0)
  have hS : Integrable S := hint (hχ.continuous.pow 2) (fun z hz => by simp [S, (hzero hz).1])
  have hT : Integrable T := hint
    ((hχ.continuous.mul (dwj hχ).continuous).abs)
    (fun z hz => by simp [T, (hzero hz).1])
  have hC : Integrable C := hint
    (continuous_finsetSum _ (fun i _ =>
      (hχ.continuous.mul (aVa hχ i).continuous).abs))
    (fun z hz => by simp [C, (hzero hz).1])
  have hP : Integrable P := hint
    (continuous_finsetSum _ (fun i _ =>
      (hχ.continuous.abs.add (continuous_const.mul (continuous_finsetSum _ (fun j _ =>
        ((aVa hχ j).continuous.mul (ha j i).continuous).abs)))).pow 2))
    (fun z hz => by simp [P, (hzero hz).1, (hzero hz).2])
  let A : ℝ := M ^ 2 * (∫ z, S z) + M ^ 2 * (∫ z, T z) +
    2 * (M ^ 2 * (∫ z, C z)) + (1 / (2 * κ)) * (M ^ 2 * (∫ z, P z))
  refine ⟨|2 * A / κ| + 1, by positivity, ?_⟩
  intro u f F hu hf hF huB hfB hFB heq
  have hmul {v w : ℝ} (hv : |v| ≤ M) (hw : |w| ≤ M) : |v * w| ≤ M ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul hv hw (abs_nonneg _) hM
  have hsq {v : ℝ} (hv : |v| ≤ M) : v ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg v) hv 2
  have hSb : |∫ z, χ z ^ 2 * f z * u z| ≤ M ^ 2 * (∫ z, S z) := by
    have h := norm_integral_le_of_norm_le (hS.const_mul (M ^ 2))
      (Eventually.of_forall (fun z => show ‖χ z ^ 2 * f z * u z‖ ≤ M ^ 2 * S z from by
        by_cases hz : z ∈ tsupport χ
        · have hb := mul_le_mul_of_nonneg_left (hmul (hfB z hz) (huB z hz)) (sq_nonneg (χ z))
          simpa only [S, Real.norm_eq_abs, abs_mul, abs_sq, mul_assoc, mul_comm (M ^ 2)] using hb
        · simp [S, (hzero hz).1]))
    simpa only [Real.norm_eq_abs, integral_const_mul] using h
  have hTb : |∫ z, χ z * ait χ z * u z ^ 2| ≤ M ^ 2 * (∫ z, T z) := by
    have h := norm_integral_le_of_norm_le (hT.const_mul (M ^ 2))
      (Eventually.of_forall (fun z => show ‖χ z * ait χ z * u z ^ 2‖ ≤ M ^ 2 * T z from by
        by_cases hz : z ∈ tsupport χ
        · have hb := mul_le_mul_of_nonneg_left (hsq (huB z hz)) (abs_nonneg (χ z * ait χ z))
          simpa only [T, Real.norm_eq_abs, abs_mul, abs_sq, mul_comm (M ^ 2)] using hb
        · simp [T, (hzero hz).1]))
    simpa only [Real.norm_eq_abs, integral_const_mul] using h
  have hCb : |∫ z, ∑ i, χ z * u z * F i z * wW i χ z| ≤
      M ^ 2 * (∫ z, C z) := by
    have h := norm_integral_le_of_norm_le (hC.const_mul (M ^ 2))
      (Eventually.of_forall (fun z => show ‖∑ i, χ z * u z * F i z * wW i χ z‖ ≤ M ^ 2 * C z from by
        rw [Real.norm_eq_abs]
        by_cases hz : z ∈ tsupport χ
        · calc
            |∑ i, χ z * u z * F i z * wW i χ z| ≤
                ∑ i, |χ z * u z * F i z * wW i χ z| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i, M ^ 2 * |χ z * wW i χ z| := by
              apply Finset.sum_le_sum
              intro i hi
              have hb := mul_le_mul_of_nonneg_left (hmul (huB z hz) (hFB i z hz))
                (abs_nonneg (χ z * wW i χ z))
              simpa only [abs_mul, mul_assoc, mul_left_comm, mul_comm] using hb
            _ = _ := by simp only [C, Finset.mul_sum]
        · simp [C, (hzero hz).1]))
    simpa only [Real.norm_eq_abs, integral_const_mul] using h
  have hPb : (∫ z, ∑ i,
      (χ z * F i z + 2 * u z * ∑ j, wW j χ z * a j i z) ^ 2) ≤
      M ^ 2 * (∫ z, P z) := by
    have hpoint (z : l9 n) :
        ‖∑ i, (χ z * F i z + 2 * u z * ∑ j, wW j χ z * a j i z) ^ 2‖ ≤ M ^ 2 * P z := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
      by_cases hz : z ∈ tsupport χ
      · rw [show M ^ 2 * P z = ∑ i, M ^ 2 *
          (|χ z| + 2 * ∑ j, |wW j χ z * a j i z|) ^ 2 by simp only [P, Finset.mul_sum]]
        apply Finset.sum_le_sum
        intro i hi
        have hb : |χ z * F i z + 2 * u z * ∑ j, wW j χ z * a j i z| ≤
            M * (|χ z| + 2 * ∑ j, |wW j χ z * a j i z|) := by
          calc
            _ ≤ |χ z * F i z| + |2 * u z * ∑ j, wW j χ z * a j i z| := abs_add_le _ _
            _ ≤ |χ z| * M + 2 * M * ∑ j, |wW j χ z * a j i z| := by
              simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have habs : |∑ j, wW j χ z * a j i z| ≤
                  ∑ j, |wW j χ z * a j i z| :=
                Finset.abs_sum_le_sum_abs _ _
              gcongr
              · exact hFB i z hz
              · exact huB z hz
              · simpa only [abs_mul] using habs
            _ = _ := by ring
        have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
        simpa only [sq_abs, mul_pow] using hs
      · simp [P, (hzero hz).1, (hzero hz).2]
    have h := norm_integral_le_of_norm_le (hP.const_mul (M ^ 2)) (Eventually.of_forall hpoint)
    rw [integral_const_mul] at h
    exact (le_abs_self _).trans h
  have he := ad3O hκ ha hF hu hf hχ hχc aZT heq
  have hbound : (κ / 2) * (∫ z, ∑ i, (χ z * wW i u z) ^ 2) ≤ A := by
    have hPf := mul_le_mul_of_nonneg_left hPb (by positivity : 0 ≤ 1 / (2 * κ))
    dsimp only [A]
    linarith [le_abs_self (∫ z, χ z ^ 2 * f z * u z),
      le_abs_self (∫ z, χ z * ait χ z * u z ^ 2),
      neg_le_abs (∫ z, ∑ i, χ z * u z * F i z * wW i χ z)]
  have aWT : (∫ z, ∑ i, (χ z * wW i u z) ^ 2) ≤ 2 * A / κ := by
    apply (le_div_iff₀ hκ).2
    linarith
  exact aWT.trans ((le_abs_self _).trans (by linarith))
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal ContDiff
namespace Poincare.Analysis.Sobolev.eM0
open Weak aPG
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
def cFL (i : Fin d) : ℝ := if i = 0 then -1 else 1
def reflect : E ≃ₗᵢ[ℝ] E where
  toFun x := WithLp.toLp 2 (fun i => cFL i * x i)
  invFun x := WithLp.toLp 2 (fun i => cFL i * x i)
  left_inv x := by
    ext i
    by_cases hi : i = 0 <;> simp [cFL, hi]
  right_inv x := by
    ext i
    by_cases hi : i = 0 <;> simp [cFL, hi]
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp [mul_left_comm]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = 0 <;> simp [cFL, hi]
@[simp] theorem aewU (x : E) : reflect x 0 = -x 0 := by
  simp [reflect, cFL]
@[simp] theorem aewV (x : E) (i : Fin d) (hi : i ≠ 0) : reflect x i = x i := by
  simp [reflect, cFL, hi]
@[simp] theorem reflect_reflect (x : E) : reflect (reflect x) = x := reflect.left_inv x
theorem kC9 : MeasurePreserving (reflect (d := d)) volume volume :=
  reflect.measurePreserving
private theorem aewW (i : Fin d) :
    reflect (EuclideanSpace.single i 1) = cFL i • EuclideanSpace.single i 1 := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [reflect]
  · simp [reflect, hj]
def dPY (u : E → ℝ) (x : E) : ℝ :=
  (acT d).indicator u x + (acT d).indicator u (reflect x)
def kDa (i : Fin d) (g : E → ℝ) (x : E) : ℝ :=
  (acT d).indicator g x + cFL i * (acT d).indicator g (reflect x)
theorem oxA (u : E → ℝ) : EqOn (dPY u) u (acT d) := by
  intro x hx
  have hRx : reflect x ∉ acT d := by
    change ¬ 0 < reflect x 0
    rw [aewU]
    exact not_lt.mpr (neg_nonpos.mpr (le_of_lt hx))
  simp [dPY, hx, hRx]
theorem oxz {u : E → ℝ} (hu : Qa u) :
    Qa (dPY u) := by
  have hi : Qa ((acT d).indicator u) := by
    apply hu.mono
    intro x hx
    by_cases h : x ∈ acT d
    · simpa [h] using hx
    · simp [h] at hx
  exact hi.add (hi.comp_homeomorph reflect.toHomeomorph)
theorem aewX {p : ℝ≥0∞} {u : E → ℝ}
    (hu : MemLp u p (volume.restrict (acT d))) :
    MemLp (dPY u) p volume := by
  have hi := (memLp_indicator_iff_restrict ayw.measurableSet).mpr hu
  exact hi.add (hi.comp_measurePreserving kC9)
private theorem aewY {p : ℝ≥0∞} {g : E → ℝ}
    (hg : MemLp g p (volume.restrict (acT d))) (i : Fin d) :
    MemLp (kDa i g) p volume := by
  have hi := (memLp_indicator_iff_restrict ayw.measurableSet).mpr hg
  exact hi.add ((hi.comp_measurePreserving kC9).const_mul (cFL i))
private theorem sfO (u q : E → ℝ) :
    (∫ x, (acT d).indicator u x * q x) =
      ∫ x in acT d, u x * q x := by
  rw [← integral_indicator ayw.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ acT d <;> simp [hx]
private theorem sfP {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u q : E → ℝ} (hu : MemLp u p (volume.restrict (acT d)))
    (hq : Qe q) (hc : Qa q) (c : ℝ) :
    (∫ x, ((acT d).indicator u x + c * (acT d).indicator u (reflect x)) * q x) =
      ∫ x in acT d, u x * (q x + c * q (reflect x)) := by
  have hi := (memLp_indicator_iff_restrict ayw.measurableSet).mpr hu
  have hqR : Qe (q ∘ reflect) := hq.comp reflect.continuous
  have hcR : Qa (q ∘ reflect) := hc.comp_homeomorph reflect.toHomeomorph
  have hI : Integrable (fun x => (acT d).indicator u x * q x) :=
    hi.locallyIntegrable hp |>.integrable_smul_right_of_hasCompactSupport hq hc
  have hIR : Integrable (fun x => (acT d).indicator u x * q (reflect x)) :=
    hi.locallyIntegrable hp |>.integrable_smul_right_of_hasCompactSupport hqR hcR
  have hRI : Integrable (fun x => (acT d).indicator u (reflect x) * q x) := by
    simpa only [Function.comp_def, reflect_reflect] using
      kC9.integrable_comp_of_integrable hIR
  have apo : (∫ x, (acT d).indicator u (reflect x) * q x) =
      ∫ x in acT d, u x * q (reflect x) := by
    rw [← sfO u (fun x => q (reflect x))]
    simpa only [Function.comp_def, reflect_reflect] using
      kC9.integral_comp reflect.toHomeomorph.measurableEmbedding
        (fun x => (acT d).indicator u x * q (reflect x))
  have hUH : Integrable (fun x => u x * q x) (volume.restrict (acT d)) :=
    hu.locallyIntegrable hp |>.integrable_smul_right_of_hasCompactSupport hq hc
  have hUR : Integrable (fun x => u x * q (reflect x)) (volume.restrict (acT d)) :=
    hu.locallyIntegrable hp |>.integrable_smul_right_of_hasCompactSupport hqR hcR
  calc
    _ = (∫ x, (acT d).indicator u x * q x) +
        c * ∫ x, (acT d).indicator u (reflect x) * q x := by
      rw [← integral_const_mul, ← integral_add hI (hRI.const_mul c)]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring
    _ = (∫ x in acT d, u x * q x) + c * ∫ x in acT d, u x * q (reflect x) := by
      rw [sfO, apo]
    _ = _ := by
      rw [← integral_const_mul, ← integral_add hUH (hUR.const_mul c)]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring
private theorem aewZ {φ : E → ℝ}
    (hφ : Qc ℝ (⊤ : ℕ∞) φ) (i : Fin d) (x : E) :
    fderiv ℝ (fun y => φ y + cFL i * φ (reflect y)) x
      (EuclideanSpace.single i 1) =
      fderiv ℝ φ x (EuclideanSpace.single i 1) +
        fderiv ℝ φ (reflect x) (EuclideanSpace.single i 1) := by
  have hd := ((hφ.differentiable (by simp) x).hasFDerivAt.add
    (((hφ.differentiable (by simp) (reflect x)).hasFDerivAt.comp x
      reflect.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).const_mul
        (cFL i))).fderiv
  have h := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hd
  change fderiv ℝ (fun y => φ y + cFL i * φ (reflect y)) x
      (EuclideanSpace.single i 1) =
    fderiv ℝ φ x (EuclideanSpace.single i 1) + cFL i *
      fderiv ℝ φ (reflect x) (reflect (EuclideanSpace.single i 1)) at h
  rw [aewW, map_smul, smul_eq_mul] at h
  convert h using 1
  by_cases hi : i = 0 <;> simp [cFL, hi]
private theorem aew0 (φ : E → ℝ) {x : E} (hx : x 0 = 0) :
    φ x + cFL (0 : Fin d) * φ (reflect x) = 0 := by
  have hRx : reflect x = x := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp [hx]
    · exact aewV x i hi
  simp [cFL, hRx]
private theorem aew1
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u g ψ : E → ℝ} (i : Fin d)
    (hu : MemLp u p (volume.restrict (acT d)))
    (hg : MemLp g p (volume.restrict (acT d)))
    (hw : aaK i g u (acT d))
    (hψ : Qc ℝ (⊤ : ℕ∞) ψ) (hc : Qa ψ)
    (θ : ℕ → E → ℝ) (hs : ∀ n, Qc ℝ (⊤ : ℕ∞) (θ n))
    (hθc : ∀ n, tsupport (θ n) ⊆ acT d)
    (hnorm : ∀ n x, ‖θ n x‖ ≤ 1)
    (hlim : ∀ x ∈ acT d, Tendsto (fun n => θ n x) atTop (𝓝 1))
    (zL : Tendsto (fun n => ∫ x in acT d,
      u x * ψ x * fderiv ℝ (θ n) x (EuclideanSpace.single i 1)) atTop (𝓝 0)) :
    (∫ x in acT d, u x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) =
      -(∫ x in acT d, g x * ψ x) := by
  let dψ : E → ℝ := fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)
  have hdc : Continuous dψ := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hds : Qa dψ := hc.fderiv_apply (𝕜 := ℝ) _
  have b9S : Integrable (fun x => u x * dψ x) (volume.restrict (acT d)) :=
    hu.locallyIntegrable hp |>.integrable_smul_right_of_hasCompactSupport hdc hds
  have hgint : Integrable (fun x => g x * ψ x) (volume.restrict (acT d)) :=
    hg.locallyIntegrable hp |>.integrable_smul_right_of_hasCompactSupport hψ.continuous hc
  have abE {a : E → ℝ} (ha : Integrable a (volume.restrict (acT d))) :
      Tendsto (fun n => ∫ x in acT d, θ n x * a x) atTop
        (𝓝 (∫ x in acT d, a x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖a x‖)
    · intro n
      exact ((hs n).continuous.aestronglyMeasurable.restrict).mul ha.aestronglyMeasurable
    · exact ha.norm
    · intro n
      exact Eventually.of_forall fun x => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hnorm n x) (norm_nonneg _)).trans_eq (one_mul _)
    · filter_upwards [ae_restrict_mem ayw.measurableSet] with x hx
      simpa using (hlim x hx).mul_const (a x)
  have heq (n : ℕ) :
      (∫ x in acT d, θ n x * (u x * dψ x)) +
        (∫ x in acT d, u x * ψ x * fderiv ℝ (θ n) x (EuclideanSpace.single i 1)) =
      -(∫ x in acT d, θ n x * (g x * ψ x)) := by
    have ha : Integrable (fun x => θ n x * (u x * dψ x))
        (volume.restrict (acT d)) := by
      convert hu.locallyIntegrable hp |>.integrable_smul_right_of_hasCompactSupport
        ((hs n).continuous.mul hdc) hds.mul_left using 1
      ext x
      simp only [smul_eq_mul, Pi.mul_apply]
      ring
    have hb : Integrable
        (fun x => u x * ψ x * fderiv ℝ (θ n) x (EuclideanSpace.single i 1))
        (volume.restrict (acT d)) := by
      convert hu.locallyIntegrable hp |>.integrable_smul_right_of_hasCompactSupport
        (hψ.continuous.mul ((hs n).continuous_fderiv (by simp) |>.clm_apply
          (continuous_const (y := EuclideanSpace.single i 1))))
        hc.mul_right using 1
      ext x
      simp only [smul_eq_mul, Pi.mul_apply]
      ring
    rw [← integral_add ha hb]
    have hprod (x : E) :
        fderiv ℝ (fun y => θ n y * ψ y) x (EuclideanSpace.single i 1) =
          θ n x * dψ x + ψ x * fderiv ℝ (θ n) x (EuclideanSpace.single i 1) := by
      have hd := (((hs n).differentiable (by simp) x).hasFDerivAt.mul
        (hψ.differentiable (by simp) x).hasFDerivAt).fderiv
      have h := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hd
      simpa [dψ, Pi.mul_def] using h
    calc
      _ = ∫ x in acT d, u x * fderiv ℝ (fun y => θ n y * ψ y) x
          (EuclideanSpace.single i 1) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by dsimp only; rw [hprod]; ring
      _ = _ := hw _ ((hs n).mul hψ) hc.mul_left (tsupport_mul_subset_left.trans (hθc n))
      _ = _ := by
        congr 1
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by ring
  have hh := (abE b9S).add zL
  simpa only [add_zero] using tendsto_nhds_unique hh
    ((abE hgint).neg.congr' (Eventually.of_forall fun n => (heq n).symm))
private theorem aew2 {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u ψ : E → ℝ} (hu : MemLp u p (volume.restrict (acT d)))
    (hψ : Qc ℝ (⊤ : ℕ∞) ψ) (hc : Qa ψ)
    (n8 : ∀ x : E, x 0 = 0 → ψ x = 0) :
    Tendsto (fun n => ∫ x in acT d,
      u x * ψ x * fderiv ℝ (aZK n) x (EuclideanSpace.single 0 1)) atTop (𝓝 0) := by
  obtain ⟨C, hC, dOb⟩ := aew3 hψ hc n8
  obtain ⟨D, hD, lPP⟩ := oAf (d := d)
  have hI : Integrable ((tsupport ψ).indicator (fun x => ‖u x‖))
      (volume.restrict (acT d)) :=
    (integrable_indicator_iff (isClosed_tsupport ψ).measurableSet).mpr
      ((hu.locallyIntegrable hp).integrableOn_isCompact hc).norm
  have h := tendsto_integral_of_dominated_convergence
    (fun x => C * D * (tsupport ψ).indicator (fun y => ‖u y‖) x)
    (μ := volume.restrict (acT d))
    (F := fun n x => u x * ψ x *
      fderiv ℝ (aZK n) x (EuclideanSpace.single 0 1))
    (f := fun _ => (0 : ℝ)) ?_ (hI.const_mul (C * D)) ?_ ?_
  · simpa using h
  · intro n
    exact (hu.1.mul hψ.continuous.aestronglyMeasurable.restrict).mul
      (((d6E n).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable.restrict
  · intro n
    filter_upwards [ae_restrict_mem ayw.measurableSet] with x hx
    by_cases hs : x ∈ tsupport ψ
    · rw [indicator_of_mem hs, norm_mul, norm_mul]
      have hxb : ‖ψ x‖ * ‖fderiv ℝ (aZK n) x (EuclideanSpace.single 0 1)‖ ≤ C * D := by
        calc
          _ ≤ (C * x 0) * ‖fderiv ℝ (aZK n) x (EuclideanSpace.single 0 1)‖ :=
            mul_le_mul_of_nonneg_right (dOb x hx.le) (norm_nonneg _)
          _ = C * (x 0 * ‖fderiv ℝ (aZK n) x (EuclideanSpace.single 0 1)‖) := by ring
          _ ≤ C * D := mul_le_mul_of_nonneg_left (lPP n x hx.le) hC
      nlinarith [norm_nonneg (u x)]
    · simp [indicator_of_notMem hs, image_eq_zero_of_notMem_tsupport hs]
  · filter_upwards [ae_restrict_mem ayw.measurableSet] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [aewT hx] with n hn
    simp [hn]
private theorem aew4
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u g ψ : E → ℝ} (i : Fin d)
    (hu : MemLp u p (volume.restrict (acT d)))
    (hg : MemLp g p (volume.restrict (acT d)))
    (hw : aaK i g u (acT d))
    (hψ : Qc ℝ (⊤ : ℕ∞) ψ) (hc : Qa ψ)
    (n8 : i = 0 → ∀ x : E, x 0 = 0 → ψ x = 0) :
    (∫ x in acT d, u x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) =
      -(∫ x in acT d, g x * ψ x) := by
  apply aew1 hp i hu hg hw hψ hc aZK d6E
    jvZ jvW (fun _ hx => jvX hx)
  by_cases hi : i = 0
  · subst i
    exact aew2 hp hu hψ hc (n8 rfl)
  · simp [jvY _ _ hi]
theorem aew5 {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u g : E → ℝ} (i : Fin d)
    (hu : MemLp u p (volume.restrict (acT d)))
    (hg : MemLp g p (volume.restrict (acT d)))
    (hw : aaK i g u (acT d)) :
    aaK i (kDa i g) (dPY u) Set.univ := by
  intro φ hφ hc _
  let ψ : E → ℝ := fun x => φ x + cFL i * φ (reflect x)
  have hs : Qc ℝ (⊤ : ℕ∞) ψ :=
    hφ.add (contDiff_const.mul (hφ.comp reflect.toContinuousLinearEquiv.contDiff))
  have hcs : Qa ψ :=
    hc.add (hc.comp_homeomorph reflect.toHomeomorph).mul_left
  have n8 : i = 0 → ∀ x : E, x 0 = 0 → ψ x = 0 := by
    intro hi x hx
    subst i
    exact aew0 φ hx
  have ht := aew4 hp i hu hg hw hs hcs n8
  simp only [Measure.restrict_univ]
  have hleft := sfP hp hu
    ((hφ.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := EuclideanSpace.single i 1)))
    (hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)) 1
  have hright := sfP hp hg hφ.continuous hc (cFL i)
  simp only [one_mul] at hleft
  change (∫ x, ((acT d).indicator u x + (acT d).indicator u (reflect x)) *
    fderiv ℝ φ x (EuclideanSpace.single i 1)) = _
  simp only [kDa]
  rw [hleft, hright]
  convert ht using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only [ψ]
    rw [aewZ hφ]
noncomputable def aew6 {p : ℝ≥0∞} (hp : 1 ≤ p) (_hp_top : p ≠ ⊤)
    {u : E → ℝ} (hw : aLN p u (acT d)) :
    aLN p (dPY u) Set.univ where
  memLp := by simpa using aewX hw.memLp
  ak8 x := WithLp.toLp 2 (fun i => kDa i (fun y => hw.ak8 y i) x)
  aJC i := by
    simpa using aewY (hw.aJC i) i
  aWg i := aew5 hp i hw.memLp
    (hw.aJC i) (hw.aWg i)
theorem oxy {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {u : E → ℝ} (hu : awB p u (acT d)) :
    awB p (dPY u) Set.univ :=
  (aew6 hp hp_top hu.h8E).aDZ
end Poincare.Analysis.Sobolev.eM0
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Poincare.GromovHausdorff
universe u
namespace Poincare.Alexandrov
private theorem szZ
    {X : Type*} [MetricSpace X] {p q : X}
    (γ : ℝ → X) (hγ0 : γ 0 = p) (hγ1 : γ 1 = q)
    (c7q : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist p q)
    {r : ℝ} (hr : 0 < r) (hrq : r ≤ dist p q) :
    ∃ z : X, dist p z = r ∧ dist p q = dist p z + dist z q := by
  have hpq : 0 < dist p q := hr.trans_le hrq
  have apA : r / dist p q ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos hr hpq).le, (div_le_one hpq).mpr hrq⟩
  have hleft := c7q 0 ⟨le_rfl, zero_le_one⟩ _ apA
  simp only [hγ0, zero_sub, abs_neg, abs_of_nonneg apA.1,
    div_mul_cancel₀ _ hpq.ne'] at hleft
  have hright := c7q _ apA 1 ⟨zero_le_one, le_rfl⟩
  rw [hγ1, abs_of_nonpos (sub_nonpos.mpr apA.2), neg_sub] at hright
  refine ⟨γ (r / dist p q), hleft, ?_⟩
  rw [hleft, hright]
  field_simp
  ring
private theorem sz0
    {X : Type*} [MetricSpace X] (hX : bsn X)
    (ow : ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = |s - t| * dist x y)
    {k : ℕ} (p : X) (q : Fin k → X) {r β : ℝ} (hr : 0 < r)
    (hq : ∀ i, r ≤ dist p (q i))
    (hangle : ∀ i l, i ≠ l →
      β < aLG (dist p (q i)) (dist p (q l)) (dist (q i) (q l))) :
    ∃ z : Fin k → X, (∀ i, dist p (z i) = r) ∧ ∀ i l, i ≠ l →
      β < aLG (dist p (z i)) (dist p (z l)) (dist (z i) (z l)) := by
  have tO (i : Fin k) : ∃ z : X,
      dist p z = r ∧ dist p (q i) = dist p z + dist z (q i) := by
    obtain ⟨γ, hγ0, hγ1, c7q⟩ := ow p (q i)
    exact szZ γ hγ0 hγ1 c7q hr (hq i)
  choose z hrad aAb using tO
  refine ⟨z, hrad, ?_⟩
  intro i l hil
  exact (hangle i l hil).trans_le (hX.sz1
    (by rw [hrad]; exact hr) (by rw [hrad]; exact hr) (aAb i) (aAb l))
theorem sz2
    {X : ℕ → axe.{u}}
    (hX : ∀ j, bsn (X j).carrier)
    (ow : ∀ j, ∀ x y : (X j).carrier,
      ∃ γ : ℝ → (X j).carrier, γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y)
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht0 : Tendsto t atTop (𝓝 0))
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
    ∃ β : ℝ, θ < β ∧ β < Real.pi / 2 ∧
      ∀ R : ℝ, 0 < R → R < ε →
        ∀ᶠ j in atTop, ∃ w : Fin (k + 1) → (X j).carrier,
          (∀ i, dist (X j).base (w i) = t j * R) ∧
          ∀ i l, i ≠ l → β < aLG
            (dist (X j).base (w i)) (dist (X j).base (w l)) (dist (w i) (w l)) := by
  classical
  have hcos : ContinuousAt (fun a : ℝ => Real.cos (2 * a)) θ := by fun_prop
  have aqI : ∀ᶠ β in 𝓝 θ, ∀ i l : Fin k, i ≠ l →
      β < aLG (b i) (b l) (d i l) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro l
    by_cases hil : i = l
    · exact Eventually.of_forall (fun _ hne => (hne hil).elim)
    · exact (eventually_lt_nhds (hangle i l hil)).mono (fun _ h _ => h)
  have aby : ∀ᶠ β in 𝓝 θ,
      β < Real.pi / 2 ∧ c < Real.cos (2 * β) ∧
        ∀ i l : Fin k, i ≠ l → β < aLG (b i) (b l) (d i l) :=
    (eventually_lt_nhds bN7).and ((hcos.eventually_const_lt hcθ).and aqI)
  have hright : ∀ᶠ β in 𝓝[>] θ, θ < β := self_mem_nhdsWithin
  obtain ⟨β, hθβ, glp, hcβ, sz3⟩ :=
    (hright.and (aby.filter_mono nhdsWithin_le_nhds)).exists
  have hβ : 0 < β := hθ.trans hθβ
  have hypos : ∀ᶠ j in atTop, 0 < dist (X j).base (y j) := by
    filter_upwards [dMk] with j hj
    exact (mul_pos hε (ht j)).trans_le hj
  have hnew (i : Fin k) : ∀ᶠ j in atTop,
      β < aLG (dist (X j).base (y j)) (dist (X j).base (q j i))
        (dist (y j) (q j i)) :=
    sz4 hX ow (fun j => (X j).base)
      y (fun j => q j i) hy0 (hqb i) (hb i) hβ glp hc hcβ hypos bZA
  have hold (i l : Fin k) : ∀ᶠ j in atTop, i ≠ l →
      β < aLG (dist (X j).base (q j i)) (dist (X j).base (q j l))
        (dist (q j i) (q j l)) := by
    by_cases hil : i = l
    · exact Eventually.of_forall (fun _ hne => (hne hil).elim)
    · have hlim := g7i (hqb i) (hqb l) (hqd i l) (hb i) (hb l)
      exact (hlim.eventually_const_lt (sz3 i l hil)).mono (fun _ h _ => h)
  refine ⟨β, hθβ, glp, ?_⟩
  intro R hR hRε
  have fC7 (i : Fin k) : ∀ᶠ j in atTop, t j * R ≤ dist (X j).base (q j i) := by
    have htr : Tendsto (fun j => t j * R) atTop (𝓝 0) := by
      simpa only [zero_mul] using ht0.mul_const R
    exact (htr.eventually_lt (hqb i) (hb i)).mono (fun _ h => h.le)
  let v : ∀ j, Fin (k + 1) → (X j).carrier := fun j => Fin.cons (y j) (q j)
  filter_upwards [dMk, Filter.eventually_all.mpr fC7,
    Filter.eventually_all.mpr hnew,
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hold i))]
    with j sz5 sz6 e88 djN
  apply sz0 (hX j) (ow j) (X j).base (v j)
    (mul_pos (ht j) hR)
  · intro i
    refine Fin.cases ?_ (fun i => sz6 i) i
    change t j * R ≤ dist (X j).base (y j)
    nlinarith only [sz5, ht j, hRε]
  · intro i l
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun l _ => e88 l) l
      exact fun hne => (hne rfl).elim
    · refine Fin.cases ?_ (fun l hne => djN i l (fun hil => hne (congrArg Fin.succ hil))) l
      intro _
      simpa only [v, Fin.cons_zero, Fin.cons_succ, jfy,
        dist_comm (q j i) (y j)] using e88 i
end Poincare.Alexandrov
end
end
section
noncomputable section
open Set
namespace Poincare.apI
theorem stf
    {X : Type*} [MetricSpace X] (p : X) (P : X → Prop)
    {R : ℝ} (hR : 0 < R)
    (cQ : ∃ s : ℝ, 0 < s ∧ ∀ y : X, 0 < dist p y → dist p y < s → P y) :
    ∃ b : ℝ, 0 < b ∧ 2 * b ≤ R ∧
      (∀ y : X, 0 < dist p y → dist p y < 2 * b → P y) ∧
      ∀ a : ℝ, 0 ≤ a → 2 * a ≤ R →
        (∀ y : X, 0 < dist p y → dist p y < 2 * a → P y) → a ≤ b := by
  let S : Set ℝ := {a | 0 ≤ a ∧ 2 * a ≤ R ∧
    ∀ y : X, 0 < dist p y → dist p y < 2 * a → P y}
  have hzero : 0 ∈ S := by
    refine ⟨le_rfl, by linarith, ?_⟩
    intro y hy hy'
    linarith
  have hbounded : BddAbove S := ⟨R / 2, fun a ha => by linarith [ha.2.1]⟩
  have hnonempty : S.Nonempty := ⟨0, hzero⟩
  have hpos : 0 < sSup S := by
    obtain ⟨s, hs, hp⟩ := cQ
    have hr : 0 < min s R / 2 := half_pos (lt_min hs hR)
    apply hr.trans_le (le_csSup hbounded ?_)
    refine ⟨hr.le, by linarith [min_le_right s R], ?_⟩
    intro y hy hy'
    exact hp y hy (by linarith [min_le_left s R])
  refine ⟨sSup S, hpos, ?_, ?_, ?_⟩
  · have hsup : sSup S ≤ R / 2 := csSup_le hnonempty (fun a ha => by linarith [ha.2.1])
    linarith
  · intro y hy hy'
    obtain ⟨a, ha, hya⟩ := exists_lt_of_lt_csSup hnonempty
      (show dist p y / 2 < sSup S by linarith)
    exact ha.2.2 y hy (by linarith)
  · intro a ha haR hP
    exact le_csSup hbounded ⟨ha, haR, hP⟩
theorem jeI
    {X : Type*} [MetricSpace X]
    (hX : Poincare.Alexandrov.bsn X)
    (ow : ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = |s - t| * dist x y)
    (djE : ∀ α : ℝ, 0 < α → ∃ N : ℕ,
      Poincare.Alexandrov.bdk X α N)
    {c R : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hR : 0 < R) :
    ∃ b : X → ℝ, (∀ p, 0 < b p ∧ 2 * b p ≤ R) ∧
      (∀ p y : X, 0 < dist p y → dist p y < 2 * b p →
        ∀ s : ℝ, 0 < s → ∃ z : X,
          dist y z < s ∧ c * dist y z < dist p z - dist p y) ∧
      ∀ p : X, ∀ a : ℝ, 0 ≤ a → 2 * a ≤ R →
        (∀ y : X, 0 < dist p y → dist p y < 2 * a →
          ∀ s : ℝ, 0 < s → ∃ z : X,
            dist y z < s ∧ c * dist y z < dist p z - dist p y) → a ≤ b p := by
  have hp (p : X) := stf p
    (fun y => ∀ s : ℝ, 0 < s → ∃ z : X,
      dist y z < s ∧ c * dist y z < dist p z - dist p y) hR
    (Poincare.Alexandrov.stg
      hX ow djE hc0 hc1 p)
  choose b hb hcap aLC hmax using hp
  exact ⟨b, fun p => ⟨hb p, hcap p⟩, aLC, hmax⟩
end Poincare.apI
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
theorem sw1
    {n : ℕ} {M : Type*} [Qd M] [T3Space M]
    [Qw M] [BorelSpace M]
    [Qg (Qb ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {f : M → Fin 0 → ℝ}
    (hf : Qn (𝓡 n) 𝓘(ℝ, Fin 0 → ℝ) ∞ f)
    (U : Opens M)
    (hreg : ∀ x ∈ U, Surjective (mfderiv (𝓡 n) 𝓘(ℝ, Fin 0 → ℝ) f x))
    (c : Fin 0 → ℝ) {S : Set M} (hS : Qk S) (hSU : S ⊆ U) :
    let : Fact (Module.finrank ℝ (Qb ℝ (Fin n)) = n + 0) :=
      ⟨by simp⟩
    let := ajb (m := n) hf U hreg c
    let := akU (m := n) hf U hreg c
    (g.aoz (m := n) (k := 0) hf U hreg c).e6
      {z | abe f U c z ∈ S} = g.e6 S := by
  classical
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n + 0) := ⟨by simp⟩
  let := ajb (m := n) hf U hreg c
  let := akU (m := n) hf U hreg c
  let incl := abe f U c
  let gL := g.aoz (m := n) (k := 0) hf U hreg c
  change gL.e6 (incl ⁻¹' S) = g.e6 S
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x₀, hx₀⟩ := hne
  let z₀ : afj f U c := ⟨⟨x₀, hSU hx₀⟩, Subsingleton.elim _ _⟩
  let lift : M → afj f U c := fun x =>
    if hx : x ∈ U then ⟨⟨x, hx⟩, Subsingleton.elim _ _⟩ else z₀
  have hlift (x : M) (hx : x ∈ U) : incl (lift x) = x := by
    simp [lift, hx, incl, abe]
  have hincl : Qn (𝓡 n) (𝓡 n) ∞ incl :=
    aF1 (m := n) hf U hreg c
  have kHv : ContMDiffOn (𝓡 n) (𝓡 n) ∞ lift U := by
    apply (nMj (m := n) hf c U hreg lift U.isOpen).mpr
    exact contMDiffOn_id.congr (fun x hx => hlift x hx)
  have himage : lift '' S = incl ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [mem_preimage, hlift x (hSU hx)] using hx
    · intro hz
      refine ⟨incl z, hz, ?_⟩
      apply (b8O f U c).injective
      exact hlift (incl z) (hSU hz)
  have hcompact : Qk (incl ⁻¹' S) := by
    rw [← himage]
    exact hS.image_of_continuousOn (kHv.continuousOn.mono hSU)
  have sw2 : incl '' (incl ⁻¹' S) = S := by
    apply Subset.antisymm (image_preimage_subset _ _)
    intro x hx
    exact ⟨lift x, by simpa only [mem_preimage, hlift x (hSU hx)], hlift x (hSU hx)⟩
  have hnorm (z : afj f U c) (v : Qf (𝓡 n) z) :
      gL.cV z v = g.cV (incl z) (mfderiv (𝓡 n) (𝓡 n) incl z v) :=
    g.je5 (m := n) (k := 0) hf U hreg c z v
  have sw3 (x : M) (hx : x ∈ U) (v : Qf (𝓡 n) x) :
      gL.cV (lift x) (mfderiv (𝓡 n) (𝓡 n) lift x v) = g.cV x v := by
    rw [hnorm]
    have ae3 : incl ∘ lift =ᶠ[𝓝 x] id :=
      Filter.mem_of_superset (U.isOpen.mem_nhds hx) (fun y hy => hlift y hy)
    have hder := mfderiv_comp x (hincl.mdifferentiable (by simp) (lift x))
      ((kHv.contMDiffAt (U.isOpen.mem_nhds hx)).mdifferentiableAt (by simp))
    have hid : mfderiv (𝓡 n) (𝓡 n) (incl ∘ lift) x = ContinuousLinearMap.id ℝ _ := by
      rw [ae3.mfderiv_eq, mfderiv_id]
    have hcomp := congrArg (fun A => A v) (hder.symm.trans hid)
    change mfderiv (𝓡 n) (𝓡 n) incl (lift x) (mfderiv (𝓡 n) (𝓡 n) lift x v) = v at hcomp
    rw [hcomp]
    exact congrArg (fun z => g.cV z v) (hlift x hx)
  apply le_antisymm
  · have h := g.g6Y gL U.isOpen hS hSU
      (kHv.of_le (by simp)) (by norm_num : (0 : ℝ) < 1)
      (fun x hx v => by rw [sw3 x hx v]; simp)
    simpa only [himage, ENNReal.ofReal_one, one_pow, one_mul] using h
  · have h := gL.g6Y g isOpen_univ
      hcompact (subset_univ _) (hincl.of_le (by simp)).contMDiffOn
      (by norm_num : (0 : ℝ) < 1) (fun z _ v => by rw [← hnorm]; simp)
    simpa only [sw2, ENNReal.ofReal_one, one_pow, one_mul] using h
theorem svm
    {n : ℕ} {M : Type*} [Qd M] [T3Space M]
    [Qw M] [BorelSpace M]
    [Qg (Qb ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {f : M → Fin 0 → ℝ}
    (hf : Qn (𝓡 n) 𝓘(ℝ, Fin 0 → ℝ) ∞ f)
    (U : Opens M)
    (hreg : ∀ x ∈ U, Surjective (mfderiv (𝓡 n) 𝓘(ℝ, Fin 0 → ℝ) f x))
    (c : Fin 0 → ℝ) {S : Set M} (hS : Qk S) (hSU : S ⊆ U) :
    let : Fact (Module.finrank ℝ (Qb ℝ (Fin n)) = n + 0) :=
      ⟨by simp⟩
    let := ajb (m := n) hf U hreg c
    let := akU (m := n) hf U hreg c
    (g.aoz (m := n) (k := 0) hf U hreg c).e6.real
      {z | abe f U c z ∈ S} = g.e6.real S := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n + 0) := ⟨by simp⟩
  let := ajb (m := n) hf U hreg c
  let := akU (m := n) hf U hreg c
  exact congrArg ENNReal.toReal (g.sw1 hf U hreg c hS hSU)
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open scoped Manifold ContDiff Bundle BigOperators
theorem PoincareMT.aO.swG
    {n k : ℕ} {M : Type*} [Qd M]
    [Qg (Qb ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    (f h : Fin k → M → ℝ) (u v : M → ℝ)
    (hf : ∀ i, Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h i))
    (hu : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ v)
    {S : Set M} {δ H : ℝ} (hδ : 0 < δ)
    (cQ : δ ≤ 1 / (16 * ((k : ℝ) + 1))) (hH : 0 ≤ H)
    (hunit : ∀ x ∈ S,
      g.cV x (D.gradient u x) ≤ 1 ∧
      g.cV x (D.gradient v x) ≤ 1 ∧
      ∀ i, g.cV x (D.gradient (f i) x) ≤ 1 ∧
        g.cV x (D.gradient (h i) x) ≤ 1)
    (aJw : ∀ x ∈ S, ∀ i j, i ≠ j →
      g.inner x (D.gradient (f i) x) (D.gradient (f j) x) ≤ 0)
    (agQ : ∀ x ∈ S, ∀ w : Qf (𝓡 n) x,
      D.k8 u x w w ≤ H * g.inner x w w ∧
      D.k8 v x w w ≤ H * g.inner x w w ∧
      ∀ i, D.k8 (f i) x w w ≤ H * g.inner x w w ∧
        D.k8 (h i) x w w ≤ H * g.inner x w w) :
    let ε := δ / (8 * ((k : ℝ) + 1))
    (∀ x ∈ S,
      g.inner x (D.gradient u x) (D.gradient v x) ≤ -1 + ε ^ 2 / 8 ∧
      ∀ i, g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1 + 2 * ε) →
    (∀ x ∈ S, ∀ i j, i ≠ j →
      |g.inner x (D.gradient (f i) x) (D.gradient (f j) x)| ≤ ε ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (f j) x)| ≤ ε) →
    (∀ x ∈ S, ∀ i j, i ≠ j →
      |g.inner x (D.gradient (h i) x) (D.gradient (h j) x)| ≤ ε) →
    (∀ x ∈ S, ∀ i,
      |g.inner x (D.gradient u x) (D.gradient (f i) x)| ≤ ε / 2 ∧
      |g.inner x (D.gradient u x) (D.gradient (h i) x)| ≤ ε / 2) →
    let a := δ / 4
    let β := a / ((k : ℝ) + 1)
    let F := fun x => (1 - a) * u x + β * ∑ i, h i x
    let G := fun x => (1 - a) * v x + β * ∑ i, h i x
    let f' := Fin.cons F f
    let h' := Fin.cons G h
    (∀ i, Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f' i)) ∧
      (∀ i, Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h' i)) ∧
      (∀ x ∈ S,
        (∀ i,
          (1 - 2 * δ ≤ g.cV x (D.gradient (f' i) x) ∧
            g.cV x (D.gradient (f' i) x) ≤ 1) ∧
          (1 - 2 * δ ≤ g.cV x (D.gradient (h' i) x) ∧
            g.cV x (D.gradient (h' i) x) ≤ 1) ∧
          g.inner x (D.gradient (f' i) x) (D.gradient (h' i) x) ≤ -1 + 2 * δ) ∧
        (∀ i j, i ≠ j →
          |g.inner x (D.gradient (f' i) x) (D.gradient (f' j) x)| ≤ δ ∧
          |g.inner x (D.gradient (h' i) x) (D.gradient (f' j) x)| ≤ δ ∧
          |g.inner x (D.gradient (h' i) x) (D.gradient (h' j) x)| ≤ δ ∧
          g.inner x (D.gradient (f' i) x) (D.gradient (f' j) x) ≤ 0) ∧
        (∀ i : Fin k,
          g.inner x (D.gradient (f' 0) x) (D.gradient (f' i.succ) x) < 0) ∧
        ∀ w : Qf (𝓡 n) x, ∀ i,
          D.k8 (f' i) x w w ≤ H * g.inner x w w ∧
          D.k8 (h' i) x w w ≤ H * g.inner x w w) ∧
      ∀ x ∈ S, Function.Surjective
        (mfderiv (𝓡 n) 𝓘(ℝ, Fin (k + 1) → ℝ) (fun y i => f' i y) x) := by
  dsimp only
  let ε := δ / (8 * ((k : ℝ) + 1))
  intro hpair cF5 fCU ads
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have g6S : δ ≤ 1 / 16 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 16 * ((k : ℝ) + 1))).mp cQ
    nlinarith [mul_nonneg hk hδ.le]
  have hεδ : ε ≤ δ := by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity : 0 < 8 * ((k : ℝ) + 1))).mpr
    nlinarith [mul_nonneg hk hδ.le]
  have hε1 : ε ≤ 1 := by linarith
  have aqI : ∀ x ∈ S,
      g.inner x (D.gradient u x) (D.gradient v x) ≤ -1 + 2 * ε ∧
      ∀ i, g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1 + 2 * ε := by
    intro x hx
    refine ⟨?_, (hpair x hx).2⟩
    have he2 : ε ^ 2 ≤ ε := by nlinarith
    linarith [(hpair x hx).1]
  have mD : ∀ x ∈ S, ∀ i,
      |g.inner x (D.gradient u x) (D.gradient (f i) x)| ≤ ε ∧
      |g.inner x (D.gradient u x) (D.gradient (h i) x)| ≤ ε ∧
      |g.inner x (D.gradient v x) (D.gradient (f i) x)| ≤ ε ∧
      |g.inner x (D.gradient v x) (D.gradient (h i) x)| ≤ ε := by
    intro x hx i
    let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    obtain ⟨hu', hv', hold⟩ := hunit x hx
    obtain ⟨hf', hh'⟩ := hold i
    obtain ⟨hur, nOg⟩ := ads x hx i
    refine ⟨hur.trans (by linarith), nOg.trans (by linarith), ?_, ?_⟩
    · exact Poincare.apI.nOh
        (D.gradient u x) (D.gradient v x) (D.gradient (f i) x)
        hε hu' hv' hf' (hpair x hx).1 hur
    · exact Poincare.apI.nOh
        (D.gradient u x) (D.gradient v x) (D.gradient (h i) x)
        hε hu' hv' hh' (hpair x hx).1 nOg
  exact D.svF f h u v hf hh hu hv
    hδ cQ hH hunit aJw agQ aqI cF5 fCU mD
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle InnerProductSpace
namespace PoincareMT.RiemannianMetric
variable {m k : ℕ} {M : Type*} [Qd M]
  [Qg (Qb ℝ (Fin (m + k))) M]
  [Qi (𝓡 (m + k)) ∞ M]
local instance aeWE :
    Fact (Module.finrank ℝ (Qb ℝ (Fin (m + k))) = m + k) :=
  ⟨finrank_euclideanSpace_fin⟩
theorem kHm
    {f : M → Fin k → ℝ}
    (hf : Qn (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f) (U : Opens M)
    (hreg : ∀ y ∈ U, Surjective (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) f y))
    (c : Fin k → ℝ) (g : RiemannianMetric (m + k) M)
    {φ : M → ℝ} (hφ : Qn (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ φ)
    (x : afj f U c)
    (w : Fin k → Qf (𝓡 (m + k)) (abe f U c x))
    (wφ : Qf (𝓡 (m + k)) (abe f U c x))
    {δ : ℝ} (hδ : 0 ≤ δ) (cQ : δ ≤ 1 / (8 * ((k : ℝ) + 1)))
    (hw : ∀ i, g.cV (abe f U c x) (w i) ≤ 1)
    (atY : ∀ i, g.inner (abe f U c x)
      (g.gradient (fun y => f y i) (abe f U c x)) (w i) ≤ -1 + 2 * δ)
    (mD : ∀ i j, i ≠ j → |g.inner (abe f U c x)
      (g.gradient (fun y => f y i) (abe f U c x))
      (g.gradient (fun y => f y j) (abe f U c x))| ≤ δ)
    (hφw : g.cV (abe f U c x) wφ ≤ 1)
    (swZ : g.inner (abe f U c x)
      (g.gradient φ (abe f U c x)) wφ ≤ -1 + 2 * δ)
    (kHj : ∀ i, |g.inner (abe f U c x)
      (g.gradient φ (abe f U c x))
      (g.gradient (fun y => f y i) (abe f U c x))| ≤ δ) :
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    1 / 2 ≤ (aoz hf U hreg c g).cV x
      ((aoz hf U hreg c g).gradient (φ ∘ abe f U c) x) := by
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let : Bundle.RiemannianBundle (Qf (𝓡 (m + k)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qf (𝓡 (m + k)) (abe f U c x)) := by
    unfold TangentSpace
    infer_instance
  rw [nOp hf U hreg c g hφ x]
  exact Poincare.apI.sw0
    (fun i => g.gradient (fun y => f y i) (abe f U c x)) w
    (g.gradient φ (abe f U c x)) wφ hδ (by simpa using cQ)
    hw atY mD hφw swZ kHj
end PoincareMT.RiemannianMetric
end
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal intervalIntegral
universe u
namespace PoincareMT
abbrev d6 := Qb ℝ (Fin 2)
noncomputable def g8 (x s : ℝ) : d6 := !₂[x, s]
def uca : Set d6 :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ acA ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}
def ap4 : Set d6 :=
  {p | 1 ≤ ‖p‖ ∧ ‖p‖ ≤ 2}
variable {n : ℕ} {M : Type u} [Qd M]
  [Qg (Qb ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
variable {t₀ t₁ : ℝ}
noncomputable def k6t
    (f : d6 → M × ℝ) (p : d6)
    (i : Fin 2) : odO n M (f p).1 :=
  (mfderiv (𝓡 2) (𝓡 n) (fun q => (f q).1) p
      (EuclideanSpace.basisFun (Fin 2) ℝ i),
    fderiv ℝ (fun q : d6 => (f q).2) p
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
noncomputable def ucb
    (A : joO (n := n) (M := M) (t₀ := t₀) (t₁ := t₁))
    (f : d6 → M × ℝ) (t : ℝ) (p : d6) : ℝ :=
  Real.sqrt (max 0 (Matrix.det (fun i j : Fin 2 =>
    tBC A t (f p).1 (k6t f p i)
      (k6t f p j))))
noncomputable def ae0P
    (A : joO (n := n) (M := M) (t₀ := t₀) (t₁ := t₁))
    (f : d6 → M × ℝ) (t : ℝ) : ℝ :=
  ∫ p in uca, ucb A f t p
noncomputable def ae0Q
    (A : joO (n := n) (M := M) (t₀ := t₀) (t₁ := t₁))
    (f : d6 → M × ℝ) (t : ℝ) (p : d6) : ℝ :=
  let v := k6t f p
  Real.sqrt (max 0 (Matrix.det (fun i j : Fin 2 =>
    (A.flow.metric t).inner (f p).1 (v i).1 (v j).1)))
def czQ (f : ℝ → ℝ) (b t : ℝ) : Prop :=
  ∀ eta : ℝ, 0 < eta → ∀ᶠ h : ℝ in 𝓝[>] 0,
    (f (t + h) - f t) / h ≤ b + eta
noncomputable def r9 (radius x : ℝ) : d6 :=
  !₂[radius * Real.cos x, radius * Real.sin x]
noncomputable def aot
    (g : RiemannianMetric 2 d6) (radius x : ℝ) : ℝ :=
  g.cV (r9 radius x)
    (jV (n := 2) (r9 radius) x)
noncomputable def aki
    (g : RiemannianMetric 2 d6) (radius a b : ℝ) : ℝ :=
  ∫ x in a..b, aot g radius x
noncomputable def bFq
    (g : RiemannianMetric 2 d6) (radius x : ℝ) :
    Qf (𝓡 2) (r9 radius x) :=
  (aot g radius x)⁻¹ •
    jV (n := 2) (r9 radius) x
noncomputable def aD1
    (g : RiemannianMetric 2 d6) (D : aO g)
    (radius x : ℝ) : ℝ :=
  g.cV (r9 radius x)
    ((aot g radius x)⁻¹ •
      adf D (r9 radius)
        (fun y => bFq g radius y) x)
noncomputable def aMs
    (g : RiemannianMetric 2 d6) (D : aO g)
    (radius a b : ℝ) : ℝ :=
  ∫ x in a..b, aD1 g D radius x *
    aot g radius x
noncomputable def aAU
    (g : RiemannianMetric 2 d6) : ℝ :=
  ∫ p in ap4,
    Real.sqrt (max 0 (Matrix.det (fun i j : Fin 2 =>
      g.inner p (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ j))))
structure ajz where
  metric : RiemannianMetric 2 d6
  connection : aO metric
def ajz.aW9 (N : ajz) (K : ℝ) : Prop :=
  ∀ p ∈ ap4, N.connection.aF p / 2 ≤ K
def ajz.bdL (N : ajz) (delta r : ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → b ≤ a + acA →
    aki N.metric 1 a b ≤ r →
      aMs N.metric N.connection 1 a b < delta
end PoincareMT
namespace PoincareMT
variable {M : Type u} [Qd M]
  [Qg lQ M] [Qi (𝓡 3) ∞ M]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped Topology ContDiff
namespace PoincareMT.amO
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
def aAT (A : ℂ → B) (z : ℂ) : B := ∑' n, a8V A n z
theorem omP [CompleteSpace B] [NormOneClass B]
    {A : ℂ → B} {R B0 B1 δ : ℝ}
    (hR : 0 < R) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hδ : 0 < δ)
    (hA : Qc ℝ 1 A) (hsupport : tsupport A ⊆ closedBall (0 : ℂ) R)
    (hvalue : ∀ z, ‖A z‖ ≤ B0) (hderiv : ∀ z, ‖fderiv ℝ A z‖ ≤ B1)
    (cQ : 8 * R * (B0 + δ * B1) < 1 / 2) :
    Qc ℝ 1 (aAT A) ∧
      (∀ z, ahO (aAT A) z = A z * aAT A z) ∧
      (∀ z, ‖aAT A z - 1‖ < 1) ∧
      (∀ z, IsUnit (aAT A z)) := by
  let q := 8 * R * (B0 + δ * B1)
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have gsW : q < 1 / 2 := cQ
  have hq1 : q < 1 := lt_trans gsW (by norm_num)
  have hs : Qa A :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure hsupport
  have hT (n : ℕ) := k25 hA hs n
  have hbound (n : ℕ) (z : ℂ) :
      ‖a8V A n z‖ ≤ q ^ n ∧ ‖fderiv ℝ (a8V A n) z‖ ≤ δ⁻¹ * q ^ n :=
    tUU hR hB0 hB1 hδ hA hsupport hvalue hderiv n z
  have ad5 : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq0 hq1
  have k26 : Summable (fun n : ℕ => δ⁻¹ * q ^ n) := Summable.mul_left _ ad5
  have hsum (z : ℂ) : Summable (fun n => a8V A n z) :=
    ad5.of_norm_bounded (fun n => (hbound n z).1)
  have dPq (z : ℂ) : Summable (fun n => fderiv ℝ (a8V A n) z) :=
    k26.of_norm_bounded (fun n => (hbound n z).2)
  have hD (z : ℂ) : Qu (aAT A)
      (∑' n, fderiv ℝ (a8V A n) z) z :=
    hasFDerivAt_tsum k26
      (fun n w => ((hT n).differentiable one_ne_zero w).hasFDerivAt)
      (fun n w => (hbound n w).2) (hsum 0) z
  have hC1 : Qc ℝ 1 (aAT A) :=
    contDiff_one_iff_hasFDerivAt.mpr ⟨_,
      continuous_tsum (fun n => (hT n).continuous_fderiv one_ne_zero)
        k26 (fun n w => (hbound n w).2), hD⟩
  have heq (z : ℂ) : ahO (aAT A) z = A z * aAT A z := by
    have tUV : Summable (fun n => ahO (a8V A n) z) :=
      (bfo.hasSum (dPq z).hasSum).summable
    have hzero : ahO (a8V A 0) z = 0 := by
      change bfo (fderiv ℝ (fun _ : ℂ => (1 : B)) z) = 0
      rw [(hasFDerivAt_const (𝕜 := ℝ) (1 : B) z).fderiv, map_zero]
    change bfo (fderiv ℝ (aAT A) z) = _
    rw [(hD z).fderiv, bfo.map_tsum (dPq z)]
    change (∑' n, ahO (a8V A n) z) = _
    rw [tUV.tsum_eq_zero_add]
    simp only [hzero, tUW hA hs, zero_add]
    exact Summable.tsum_mul_left (A z) (hsum z)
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
      exact tsum_of_norm_bounded hsucc (fun n => (hbound (n + 1) z).1)
    exact hle.trans_lt ((div_lt_one (sub_pos.mpr hq1)).mpr (by linarith))
  refine ⟨hC1, heq, lZ, ?_⟩
  intro z
  have hrev : ‖1 - aAT A z‖ < 1 := by rw [norm_sub_rev]; exact lZ z
  simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hrev
end PoincareMT.amO
end
end
section
open Set Metric MeasureTheory
open scoped Topology SchwartzMap LineDeriv
namespace PoincareMT.aqW
private theorem onV {E : Type*} [Qh E]
    {f g : aW → E} {K D : Set aW} [DecidablePred (· ∈ D)]
    (hD : Qj D)
    (hf : MemLp f 2 (volume.restrict D)) (hg : MemLp g 2 (volume.restrict K)) :
    MemLp (D.piecewise f g) 2 (volume.restrict K) := by
  classical
  apply MemLp.piecewise hD _ (hg.restrict Dᶜ)
  apply hf.mono_measure
  rw [Measure.restrict_restrict hD]
  exact Measure.restrict_mono_set volume inter_subset_left
private theorem onW {f g : aW → ℝ}
    {U D : Set aW} [DecidablePred (· ∈ D)]
    (hD : Qj D) (hDU : D ⊆ U)
    (hf : IntegrableOn f D) (hg : IntegrableOn g U) :
    (∫ z in U, D.piecewise f g z) =
      (∫ z in D, f z) + (∫ z in U, g z) - ∫ z in D, g z := by
  classical
  have h := integral_piecewise (μ := volume.restrict U) hD
    (hf.restrict (t := U)) (hg.integrableOn (s := Dᶜ))
  rw [Measure.restrict_restrict_of_subset hDU, Measure.restrict_restrict hD.compl,
    inter_comm Dᶜ U, ← Set.sdiff_eq U D, setIntegral_sdiff hD hg hDU] at h
  rw [h]
  ring
end PoincareMT.aqW
namespace PoincareMT.atO
open aqW
theorem onX {M : Type*} {N : ℕ}
    {e : M → Qb ℝ (Fin N)} {U : Set aW}
    (F : atO e U) (x : aW) (r : ℝ)
    (hDU : closedBall x r ⊆ U) (q : aW → M)
    (d : Fin 2 → aW → Qb ℝ (Fin N))
    (hq : MemLp (fun z => e (q z)) 2 (volume.restrict (closedBall x r)))
    (hd : ∀ i, MemLp (d i) 2 (volume.restrict (closedBall x r)))
    (alh : ∀ (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N),
      (∫ z in closedBall x r,
        test z * d i z j + fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) * e (q z) j) =
      ∫ z in closedBall x r, test z * F.derivative i z j +
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) * e (F.value z) j) :
    ∃ G : atO e U,
      (∀ z ∈ closedBall x r, G.value z = q z ∧ ∀ i, G.derivative i z = d i z) ∧
      ∀ z ∉ closedBall x r, G.value z = F.value z ∧
        ∀ i, G.derivative i z = F.derivative i z := by
  classical
  let D := closedBall x r
  have hD : Qj D := isClosed_closedBall.measurableSet
  let q' := D.piecewise q F.value
  let d' (i : Fin 2) := D.piecewise (d i) (F.derivative i)
  have hvalue (K : Set aW) (hc : Qk K) (hs : K ⊆ U) :
      MemLp (fun z => e (q' z)) 2 (volume.restrict K) := by
    have heq : (fun z => e (q' z)) = D.piecewise (fun z => e (q z))
        (fun z => e (F.value z)) := by
      funext z
      by_cases hz : z ∈ D <;> simp [q', hz]
    rw [heq]
    exact onV hD hq (F.bmw K hc hs)
  have aYO (i : Fin 2) (K : Set aW) (hc : Qk K) (hs : K ⊆ U) :
      MemLp (d' i) 2 (volume.restrict K) :=
    onV hD (hd i) (F.a0B i K hc hs)
  have aaj (test : 𝓢(aW, ℝ)) (hc : Qa test)
      (hs : tsupport test ⊆ U) (i : Fin 2) (j : Fin N) :
      (∫ z in U, test z * d' i z j) =
        -(∫ z in U,
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) * e (q' z) j) := by
    let dt := ∂_{EuclideanSpace.basisFun (Fin 2) ℝ i} test
    have hnD : IntegrableOn (fun z => test z * d i z j) D :=
      ((test.memLp 2 volume).restrict D).integrable_mul ((hd i).eval_piLp j)
    have hnV : IntegrableOn (fun z =>
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) * e (q z) j) D :=
      ((dt.memLp 2 volume).restrict D).integrable_mul (hq.eval_piLp j)
    have hoD := F.eL6 test hc hs i j
    have hoV := F.fJd test hc hs i j
    have fD2 : (fun z => test z * d' i z j) =
        D.piecewise (fun z => test z * d i z j)
          (fun z => test z * F.derivative i z j) := by
      funext z
      by_cases hz : z ∈ D <;> simp [d', hz]
    have dkm : (fun z =>
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) * e (q' z) j) =
        D.piecewise
          (fun z => fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) * e (q z) j)
          (fun z => fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) *
            e (F.value z) j) := by
      funext z
      by_cases hz : z ∈ D <;> simp [q', hz]
    rw [fD2, dkm, onW hD hDU hnD hoD,
      onW hD hDU hnV hoV]
    have hmatch := alh test i j
    rw [integral_add hnD hnV, integral_add (hoD.mono_set hDU) (hoV.mono_set hDU)] at hmatch
    have hold := F.aUg test hc hs i j
    linarith
  let G : atO e U :=
    { value := q'
      derivative := d'
      bmw := hvalue
      a0B := aYO
      aUg := aaj }
  refine ⟨G, ?_, ?_⟩
  · intro z hz
    exact ⟨by simp [G, q', D, hz], fun i => by simp [G, d', D, hz]⟩
  · intro z hz
    exact ⟨by simp [G, q', D, hz], fun i => by simp [G, d', D, hz]⟩
end PoincareMT.atO
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.oY
def aQq (a b : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioo a b, isOpen_Ioo⟩
abbrev a97 (M : Type u) (a b : ℝ) := M × aQq a b
variable {n : ℕ} {M : Type u} [Qd M]
  [Qg (Qb ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ}
structure aJa (n : ℕ) (M : Type u) [Qd M]
    [Qg (Qb ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    (a b : ℝ) where
  chartedSpace : Qg (Qb ℝ (Fin (n + 1)))
    (a97 M a b)
  isManifold : Qi (𝓡 (n + 1)) ∞ (a97 M a b)
  bvg : Qn ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞
    (id : a97 M a b → a97 M a b)
  aI7 : Qn (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
    (id : a97 M a b → a97 M a b)
  split : ∀ q : a97 M a b,
    Qf (𝓡 (n + 1)) q ≃L[ℝ] Qf (𝓡 n) q.1 × ℝ
  bmo : ∀ q V,
    (split q V).1 = mfderiv (𝓡 (n + 1)) (𝓡 n)
      (Prod.fst : a97 M a b → M) q V
  gsB : ∀ q V,
    (split q V).2 = mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ)
      (fun p : a97 M a b => (p.2 : ℝ)) q V
namespace aJa
abbrev Point (_C : aJa n M a b) := a97 M a b
instance aaR (C : aJa n M a b) :
    Qg (Qb ℝ (Fin (n + 1))) C.Point := C.chartedSpace
instance (C : aJa n M a b) :
    Qi (𝓡 (n + 1)) ∞ C.Point := C.isManifold
noncomputable def horizontal (C : aJa n M a b) (q : C.Point)
    (V : Qf (𝓡 n) q.1) : Qf (𝓡 (n + 1)) q :=
  (C.split q).symm (V, 0)
noncomputable def ajt (C : aJa n M a b) (q : C.Point) :
    Qf (𝓡 (n + 1)) q := (C.split q).symm (0, 1)
noncomputable def a1y (C : aJa n M a b)
    (B : ℝ → (p : M) → Qf (𝓡 n) p) (q : C.Point) :
    Qf (𝓡 (n + 1)) q := C.horizontal q (B q.2 q.1)
def d5T (C : aJa n M a b)
    (V : (q : C.Point) → Qf (𝓡 (n + 1)) q) : Prop :=
  Qn (𝓡 (n + 1))
    ((𝓡 (n + 1)).prod 𝓘(ℝ, Qb ℝ (Fin (n + 1)))) ∞
    (fun q : C.Point => (⟨q, V q⟩ : TangentBundle (𝓡 (n + 1)) C.Point))
end aJa
structure aRX (F : bY n M (Set.Icc a b)) where
  charts : aJa n M a b
  metric : RiemannianMetric (n + 1) charts.Point
  connection : aO metric
  ahN : ∀ (q : charts.Point) (V W : Qf (𝓡 (n + 1)) q),
    metric.inner q V W =
      (F.metric q.2).inner q.1 (charts.split q V).1 (charts.split q W).1 +
        (charts.split q V).2 * (charts.split q W).2
noncomputable def fdx
    (B : ℝ → (p : M) → Qf (𝓡 n) p) (p : M) (t : ℝ) :
    Qf (𝓡 n) p :=
  let e := trivializationAt (Qb ℝ (Fin n))
    (Qf (𝓡 n) : M → Type _) p
  e.symmL ℝ p (deriv (fun r => (e ⟨p, B r p⟩).2) t)
namespace aRX
variable {F : bY n M (Set.Icc a b)}
noncomputable def jrx (G : aRX F)
    (gamma : ℝ → G.charts.Point)
    (Y : (s : ℝ) → Qf (𝓡 (n + 1)) (gamma s)) (s : ℝ) :
    Qf (𝓡 (n + 1)) (gamma s) :=
  adf G.connection gamma Y s
def aSI (G : aRX F) (c : ℝ → ℝ → M) :
    ℝ × aQq a b → G.charts.Point := fun z => (c z.1 z.2, z.2)
noncomputable def jry (G : aRX F)
    (c : ℝ → ℝ → M) (z : ℝ × aQq a b) :
    Qf (𝓡 (n + 1)) (G.aSI c z) :=
  mfderiv ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
    (G.aSI c) z (0, 1)
end aRX
structure a37 (circumference : ℝ) where
  positive : 0 < circumference
  chartedSpace : Qg (Qb ℝ (Fin 1)) (Qq circumference)
  isManifold : Qi (𝓡 1) ∞ (Qq circumference)
  cr3 : Qn 𝓘(ℝ, ℝ) (𝓡 1) ∞
    (fun s : ℝ => (s : Qq circumference))
  eLM : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞
    (fun s : ℝ => (s : Qq circumference))
  metric : RiemannianMetric 1 (Qq circumference)
  connection : aO metric
  epV : ∀ (s v w : ℝ),
    metric.inner (s : Qq circumference)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun r : ℝ => (r : Qq circumference)) s v)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun r : ℝ => (r : Qq circumference)) s w) = v * w
  frame : ∀ q : Qq circumference, Qf (𝓡 1) q
  fcD : ∀ s : ℝ,
    frame (s : Qq circumference) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun r : ℝ => (r : Qq circumference)) s 1
namespace a37
variable {circumference : ℝ}
abbrev Point (_C : a37 circumference) := Qq circumference
instance aa0 (C : a37 circumference) :
    Qg (Qb ℝ (Fin 1)) C.Point := C.chartedSpace
instance (C : a37 circumference) : Qi (𝓡 1) ∞ C.Point := C.isManifold
def quotient (C : a37 circumference) : ℝ → C.Point := fun s => (s : Qq _)
abbrev abN (C : a37 circumference) : RiemannianMetric 1 C.Point := C.metric
abbrev fdy (C : a37 circumference) : aO C.abN :=
  C.connection
end a37
structure bqh {circumference : ℝ} (C : a37 circumference)
    (n : ℕ) (M : Type u) [Qd M]
    [Qg (Qb ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M] where
  chartedSpace : Qg (Qb ℝ (Fin (n + 1))) (M × C.Point)
  isManifold : Qi (𝓡 (n + 1)) ∞ (M × C.Point)
  bvg : Qn ((𝓡 n).prod (𝓡 1)) (𝓡 (n + 1)) ∞
    (id : M × C.Point → M × C.Point)
  aI7 : Qn (𝓡 (n + 1)) ((𝓡 n).prod (𝓡 1)) ∞
    (id : M × C.Point → M × C.Point)
  split : ∀ q : M × C.Point, Qf (𝓡 (n + 1)) q ≃L[ℝ]
    Qf (𝓡 n) q.1 × Qf (𝓡 1) q.2
  bmo : ∀ q V,
    (split q V).1 = mfderiv (𝓡 (n + 1)) (𝓡 n) (Prod.fst : M × C.Point → M) q V
  cG2 : ∀ q V,
    (split q V).2 = mfderiv (𝓡 (n + 1)) (𝓡 1) (Prod.snd : M × C.Point → C.Point) q V
namespace bqh
variable {circumference : ℝ} {C : a37 circumference}
abbrev Point (_P : bqh C n M) := M × C.Point
instance aaR (P : bqh C n M) :
    Qg (Qb ℝ (Fin (n + 1))) P.Point := P.chartedSpace
instance (P : bqh C n M) : Qi (𝓡 (n + 1)) ∞ P.Point := P.isManifold
noncomputable def aWi (P : bqh C n M) (q : P.Point) :
    Qf (𝓡 (n + 1)) q := (P.split q).symm (0, C.frame q.2)
end bqh
structure ac5 (F : bY n M (Set.Icc a b)) (circumference : ℝ) where
  circle : a37 circumference
  charts : bqh circle n M
  flow : bY (n + 1) charts.Point (Set.Icc a b)
  ahN : ∀ (t : ℝ) (q : charts.Point) (V W : Qf (𝓡 (n + 1)) q),
    (flow.metric t).inner q V W =
      (F.metric t).inner q.1 (charts.split q V).1 (charts.split q W).1 +
        circle.abN.inner q.2 (charts.split q V).2 (charts.split q W).2
end PoincareMT.oY
end
attribute [-instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
section
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qg (Qb ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ}
noncomputable def arh (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (t : ℝ)
    (Y : ∀ x, Qf (𝓡 n) (c x t)) (x : ℝ) :
    Qf (𝓡 n) (c x t) :=
  (oc F c t x)⁻¹ •
    adf (F.connection t) (fun y ↦ c y t) Y x
noncomputable def adK (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (t x : ℝ) : Qf (𝓡 n) (c x t) :=
  arh F c t (afv F c t) x
noncomputable def abB (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (t x : ℝ) : ℝ :=
  (F.metric t).inner (c x t) (adK F c t x)
    (adK F c t x)
noncomputable def ah2 (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (t x : ℝ) : ℝ :=
  Real.sqrt (abB F c t x)
noncomputable def bxT (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (t x : ℝ) : Qf (𝓡 n) (c x t) :=
  let A := arh F c t (adK F c t) x
  let S := afv F c t x
  A - (F.metric t).inner (c x t) A S • S
noncomputable def ab4 (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (oc F c t x)⁻¹ * deriv f x
noncomputable def am2 (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ab4 F c t (ab4 F c t f) x
noncomputable def ati (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (ε t x : ℝ) : ℝ :=
  Real.sqrt (abB F c t x + ε ^ 2)
noncomputable def aik (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..c9, oc F c t x
noncomputable def aDk (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..c9, ah2 F c t x * oc F c t x
noncomputable def cfE (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (ε t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..c9,
    ati F c ε t x * oc F c t x
noncomputable def ajm (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (t x : ℝ) : ℝ :=
  (F.connection t).e4 (c x t) (afv F c t x)
    (afv F c t x)
structure aeE (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) : Prop where
  periodic : ∀ t ∈ Set.Icc a b, ∀ x, c (x + c9) t = c x t
  wA_regular : ∀ t ∈ Set.Icc a b,
    Qn (𝓘(ℝ, ℝ)) (𝓡 n) 2 (fun x ↦ c x t)
  aoa : ContMDiffOn (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞
    (fun z : ℝ × ℝ ↦ c z.1 z.2) (Set.univ ×ˢ Set.Ioo a b)
  immersed : ∀ t ∈ Set.Icc a b, ∀ x,
    jV (n := n) (fun y ↦ c y t) x ≠ 0
  continuous : Ql (fun z : ℝ × ℝ ↦ c z.1 z.2)
    (Set.univ ×ˢ Set.Icc a b)
  bbX : Ql
    (fun z : ℝ × ℝ ↦ (⟨c z.1 z.2,
      jV (n := n) (fun y ↦ c y z.2) z.1⟩ : TangentBundle (𝓡 n) M))
    (Set.univ ×ˢ Set.Icc a b)
  bdC : Ql
    (fun z : ℝ × ℝ ↦ (⟨c z.1 z.2, adK F c z.2 z.1⟩ :
      TangentBundle (𝓡 n) M)) (Set.univ ×ˢ Set.Icc a b)
  equation : ∀ t ∈ Set.Ioo a b, ∀ x,
    jV (n := n) (fun s ↦ c x s) t = adK F c t x
def aPK (K0 K1 K2 : ℝ) : ℝ :=
  2 * K0 + 6 * K2 + 2 * K2 ^ 2 + 6 * K1
noncomputable def aAS (K0 K1 K2 : ℝ) : ℝ := aPK K0 K1 K2 / 2
end PoincareMT
end
section
open AddCircle Set
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
theorem tL9 {ι : Type*} [Fintype ι]
    (Φ : (ι → ℂ) → ℂ) (Φ1 : (ι → ℂ) → (ι → ℂ) →L[ℝ] ℂ)
    (hΦ : ∀ z, Qu Φ (Φ1 z) z) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z, ‖Φ1 z‖ ≤ A)
    (zO : ∀ z w, ‖Φ1 z - Φ1 w‖ ≤ B * ‖z - w‖) :
    ∃ F : (ι → lp (fun _ : ℤ => ℂ) 2) → lp (fun _ : ℤ => ℂ) 2,
      Qe F ∧
      (∀ u x, aAw (L := L) 0 0 (by omega) (F u) x =
        Φ (cP2 (L := L) ι u x)) ∧
      ∀ u v, ‖F u - F v‖ ≤ 4 * (1 + (Fintype.card ι : ℝ)) *
        (A * ‖u - v‖ + B * ‖cP2 (L := L) ι (u - v)‖ * ‖v‖) := by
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
  obtain ⟨f, aWj, hest⟩ := tMa (L := L)
    Φ Φ1 hΦ hA hB hbound zO
  have hf : ∀ R : ℝ, 0 < R → ∃ K : NNReal,
      LipschitzOnWith K f {u : s | ‖(u : X)‖ ≤ R} := by
    intro R hR
    refine ⟨⟨c * (A + B * d * R), by positivity⟩, ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro u _ v hv
    simp only [Subtype.dist_eq, dist_eq_norm]
    have hDX : ‖DX (u.val - v.val)‖ ≤ d * ‖u.val - v.val‖ :=
      kYG _
    calc
      ‖f u - f v‖ ≤ c * (A * ‖u.val - v.val‖ + B * ‖DX (u.val - v.val)‖ * ‖v.val‖) := hest u v
      _ ≤ c * (A * ‖u.val - v.val‖ + B * (d * ‖u.val - v.val‖) * R) := by
        gcongr
        exact hv
      _ = (c * (A + B * d * R)) * ‖u.val - v.val‖ := by ring
  obtain ⟨F, hF, lP⟩ := tLC s hs f hf
  have dOO : Qe Φ := continuous_iff_continuousAt.mpr (fun z => (hΦ z).continuousAt)
  have hsd : DenseRange (Subtype.val : s → X) := hs.denseRange_val
  refine ⟨F, hF, ?_, ?_⟩
  · intro u x
    refine hsd.induction_on u ?_ ?_
    · exact isClosed_eq
        ((ContinuousMap.evalCLM ℂ x).continuous.comp (D.continuous.comp hF))
        (dOO.comp ((ContinuousMap.evalCLM ℂ x).continuous.comp DX.continuous))
    · intro v
      rw [lP]
      exact aWj v x
  · intro u v
    refine hsd.induction_on₂ (p := fun a b => ‖F a - F b‖ ≤
      c * (A * ‖a - b‖ + B * ‖DX (a - b)‖ * ‖b‖)) ?_ ?_ u v
    · apply isClosed_le
      · exact ((hF.comp continuous_fst).sub (hF.comp continuous_snd)).norm
      · fun_prop
    · intro a b
      rw [lP, lP]
      exact hest a b
end PoincareMT.u9
end
section
open Set
namespace PoincareMT.u9
theorem tKD
    {E : Type*} [Qh E] [Qp ℝ E]
    {u₁ u₂ p₁ p₂ q₁ q₂ v₁ v₂ B₁ B₂ : E} {A₁ A₂ L R : ℝ}
    (hL : 0 ≤ L) (_hR : 0 ≤ R)
    (hv₁ : v₁ = A₁ • q₁ + B₁) (hv₂ : v₂ = A₂ • q₂ + B₂)
    (hA : |A₁ - A₂| ≤ L * (‖u₁ - u₂‖ + ‖p₁ - p₂‖))
    (hB : ‖B₁ - B₂‖ ≤ L * (‖u₁ - u₂‖ + ‖p₁ - p₂‖))
    (hq₂ : ‖q₂‖ ≤ R) :
    ‖(v₁ - v₂) - A₁ • (q₁ - q₂)‖ ≤
      (L * R + L) * (‖u₁ - u₂‖ + ‖p₁ - p₂‖) := by
  have heq : (v₁ - v₂) - A₁ • (q₁ - q₂) =
      (A₁ - A₂) • q₂ + (B₁ - B₂) := by
    rw [hv₁, hv₂, smul_sub, sub_smul]
    abel
  rw [heq]
  calc
    _ ≤ ‖(A₁ - A₂) • q₂‖ + ‖B₁ - B₂‖ := norm_add_le _ _
    _ = |A₁ - A₂| * ‖q₂‖ + ‖B₁ - B₂‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (L * (‖u₁ - u₂‖ + ‖p₁ - p₂‖)) * R +
        L * (‖u₁ - u₂‖ + ‖p₁ - p₂‖) :=
      add_le_add (mul_le_mul hA hq₂ (norm_nonneg _) (by positivity)) hB
    _ = _ := by ring
theorem tKC
    {E : Type*} [Qh E] [InnerProductSpace ℝ E]
    {w₁ w₂ wx₁ wx₂ jqz jqA wt₁ wt₂ : ℝ → ℝ → E}
    {A : ℝ → ℝ → ℝ} {p a b alpha C : ℝ}
    (hp : 0 < p) (hab : a < b) (aal : 0 < alpha) (hC : 0 ≤ C)
    (hw₁ : Ql (Function.uncurry w₁) (univ ×ˢ Icc a b))
    (hw₂ : Ql (Function.uncurry w₂) (univ ×ˢ Icc a b))
    (tMc : ∀ t ∈ Icc a b, Function.Periodic (fun x => w₁ x t) p)
    (tMd : ∀ t ∈ Icc a b, Function.Periodic (fun x => w₂ x t) p)
    (hx₁ : ∀ x t, t ∈ Ioo a b → Qm (fun y => w₁ y t) (wx₁ x t) x)
    (hx₂ : ∀ x t, t ∈ Ioo a b → Qm (fun y => w₂ y t) (wx₂ x t) x)
    (hxx₁ : ∀ x t, t ∈ Ioo a b → Qm (fun y => wx₁ y t) (jqz x t) x)
    (hxx₂ : ∀ x t, t ∈ Ioo a b → Qm (fun y => wx₂ y t) (jqA x t) x)
    (tMe : ∀ x t, t ∈ Ioo a b → Qm (w₁ x) (wt₁ x t) t)
    (k0s : ∀ x t, t ∈ Ioo a b → Qm (w₂ x) (wt₂ x t) t)
    (hA : ∀ x t, t ∈ Ioo a b → alpha ≤ A x t)
    (yJ : ∀ x t, t ∈ Ioo a b →
      ‖(wt₁ x t - wt₂ x t) - A x t • (jqz x t - jqA x t)‖ ≤
        C * (‖w₁ x t - w₂ x t‖ + ‖wx₁ x t - wx₂ x t‖))
    (oC : ∀ x, w₁ x a = w₂ x a) :
    ∀ x t, t ∈ Icc a b → w₁ x t = w₂ x t := by
  have hzero := oiZ
    (w := fun x t => w₁ x t - w₂ x t)
    (wx := fun x t => wx₁ x t - wx₂ x t)
    (wxx := fun x t => jqz x t - jqA x t)
    (wt := fun x t => wt₁ x t - wt₂ x t)
    hp hab aal hC (hw₁.sub hw₂)
    (fun t ht => (tMc t ht).sub (tMd t ht))
    (fun x t ht => (hx₁ x t ht).sub (hx₂ x t ht))
    (fun x t ht => (hxx₁ x t ht).sub (hxx₂ x t ht))
    (fun x t ht => (tMe x t ht).sub (k0s x t ht))
    hA yJ (fun x => sub_eq_zero.mpr (oC x))
  exact fun x t ht => sub_eq_zero.mp (hzero x t ht)
end PoincareMT.u9
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.u9
section Normed
variable {E : Type*} [Qh E] [Qp ℝ E]
noncomputable def epE (r : E → E)
    (A : ℝ → E → E → ℝ) (B : ℝ → E → E → E) (t : ℝ) (z v : E) : E :=
  A t z v • fderiv ℝ (fderiv ℝ r) z v v + B t z v - fderiv ℝ r z (B t z v)
end Normed
variable {E : Type*} [Qh E] [InnerProductSpace ℝ E]
theorem tJg
    {r : E → E} {U : Set E} {S : Set (E × E)}
    {A : ℝ → E → E → ℝ} {B : ℝ → E → E → E}
    {q qx qxx qt : ℝ → ℝ → E} {p a b alpha : ℝ} {K : NNReal}
    (hp : 0 < p) (hab : a < b) (aal : 0 < alpha)
    (hU : IsOpen U) (hr : ContDiffOn ℝ 2 r U) (_hrmap : MapsTo r U U)
    (hq : Ql (Function.uncurry q) (univ ×ˢ Icc a b))
    (hqU : ∀ x t, t ∈ Icc a b → q x t ∈ U)
    (hper : ∀ t ∈ Icc a b, Function.Periodic (fun x => q x t) p)
    (hx : ∀ x t, t ∈ Ioo a b → Qm (fun y => q y t) (qx x t) x)
    (hxx : ∀ x t, t ∈ Ioo a b → Qm (fun y => qx y t) (qxx x t) x)
    (htime : ∀ x t, t ∈ Ioo a b → Qm (q x) (qt x t) t)
    (hA : ∀ x t, t ∈ Ioo a b → alpha ≤ A t (q x t) (qx x t))
    (aXY : ∀ x t, t ∈ Ioo a b →
      qt x t = A t (q x t) (qx x t) • qxx x t + B t (q x t) (qx x t))
    (hS : ∀ x t, t ∈ Ioo a b → (q x t, qx x t) ∈ S)
    (r8 : ∀ x t, t ∈ Ioo a b → (r (q x t), fderiv ℝ r (q x t) (qx x t)) ∈ S)
    (zO : ∀ t ∈ Ioo a b,
      LipschitzOnWith K (fun z : E × E => epE r A B t z.1 z.2) S)
    (lV : ∀ x t, t ∈ Ioo a b →
      epE r A B t (r (q x t)) (fderiv ℝ r (q x t) (qx x t)) = 0)
    (oC : ∀ x, q x a = r (q x a)) :
    ∀ x t, t ∈ Icc a b → q x t = r (q x t) := by
  let w (x t : ℝ) := q x t - r (q x t)
  let wx (x t : ℝ) := qx x t - fderiv ℝ r (q x t) (qx x t)
  let wxx (x t : ℝ) := qxx x t - (fderiv ℝ r (q x t) (qxx x t) +
    fderiv ℝ (fderiv ℝ r) (q x t) (qx x t) (qx x t))
  let wt (x t : ℝ) := qt x t - fderiv ℝ r (q x t) (qt x t)
  have d5D (x t : ℝ) (ht : t ∈ Ioo a b) : ContDiffAt ℝ 2 r (q x t) :=
    hr.contDiffAt (hU.mem_nhds (hqU x t (Ioo_subset_Icc_self ht)))
  have hrd (x t : ℝ) (ht : t ∈ Ioo a b) :
      Qu r (fderiv ℝ r (q x t)) (q x t) :=
    ((d5D x t ht).differentiableAt (by norm_num)).hasFDerivAt
  have hw : Ql (Function.uncurry w) (univ ×ˢ Icc a b) :=
    hq.sub (hr.continuousOn.comp hq (fun z hz => hqU z.1 z.2 hz.2))
  have hwx (x t : ℝ) (ht : t ∈ Ioo a b) : Qm (fun y => w y t) (wx x t) x :=
    (hx x t ht).sub ((hrd x t ht).comp_hasDerivAt x (hx x t ht))
  have tLK (x t : ℝ) (ht : t ∈ Ioo a b) :
      Qm (fun y => wx y t) (wxx x t) x := by
    have hd : Qu (fderiv ℝ r) (fderiv ℝ (fderiv ℝ r) (q x t)) (q x t) :=
      (((d5D x t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt
    have hcomp : Qm (fun y => fderiv ℝ r (q y t))
        (fderiv ℝ (fderiv ℝ r) (q x t) (qx x t)) x :=
      hd.comp_hasDerivAt x (hx x t ht)
    have happ : Qm (fun y => fderiv ℝ r (q y t) (qx y t))
        (fderiv ℝ (fderiv ℝ r) (q x t) (qx x t) (qx x t) +
          fderiv ℝ r (q x t) (qxx x t)) x := hcomp.clm_apply (hxx x t ht)
    convert! (hxx x t ht).sub happ using 1
    simp only [wxx, add_comm]
  have hwt (x t : ℝ) (ht : t ∈ Ioo a b) : Qm (w x) (wt x t) t :=
    (htime x t ht).sub ((hrd x t ht).comp_hasDerivAt t (htime x t ht))
  have yJ (x t : ℝ) (ht : t ∈ Ioo a b) :
      ‖wt x t - A t (q x t) (qx x t) • wxx x t‖ ≤
        K * (‖w x t‖ + ‖wx x t‖) := by
    have heq : wt x t - A t (q x t) (qx x t) • wxx x t =
        epE r A B t (q x t) (qx x t) := by
      dsimp only [wt, wxx, epE]
      rw [aXY x t ht]
      simp only [map_add, map_smul, smul_sub, smul_add]
      abel
    rw [heq]
    have hl := (zO t ht).dist_le_mul _ (hS x t ht) _ (r8 x t ht)
    rw [lV x t ht, dist_zero_right] at hl
    have hd : dist (q x t, qx x t) (r (q x t), fderiv ℝ r (q x t) (qx x t)) ≤
        ‖w x t‖ + ‖wx x t‖ := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    exact hl.trans (mul_le_mul_of_nonneg_left hd K.2)
  have hz := oiZ hp hab aal K.2 hw
    (fun t ht x => congrArg (fun z : E => z - r z) (hper t ht x)) hwx tLK hwt hA yJ
    (fun x => sub_eq_zero.mpr (oC x))
  exact fun x t ht => sub_eq_zero.mp (hz x t ht)
end PoincareMT.u9
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qg (Qb ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M] [Qw M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
structure afq (K : oz n M) where
  reference : M
  scale : ℕ → ℝ
  iO : ∀ k, 0 < scale k
  fkc : Filter.Tendsto scale Filter.atTop Filter.atTop
  rescaling : ∀ k, aUH K (scale k)
  base : ℕ → M
  p21 : ∀ k, ∀ y : M,
    aat K.flow 0 reference (base k) (scale k) ≤
      aat K.flow 0 reference y (scale k)
  f0y : ∀ k,
    aat K.flow 0 reference (base k) (scale k) ≤ (n : ℝ) / 2
structure ccf (n : ℕ) where
  carrier : d5 n
  base : carrier.carrier
  flow : @bY n carrier.carrier carrier.topologicalSpace carrier.chartedSpace
    carrier.isManifold (Set.Iio 0)
  complete : ∀ t : ℝ, t < 0 →
    letI : Qd carrier.carrier := carrier.topologicalSpace
    letI : Qg (Qb ℝ (Fin n)) carrier.carrier := carrier.chartedSpace
    letI : Qi (𝓡 n) ∞ carrier.carrier := carrier.isManifold
    letI : T3Space carrier.carrier := carrier.t3Space
    @d5.aio n carrier (flow.metric t)
  au2 : ∀ t : ℝ, t < 0 →
    letI : Qd carrier.carrier := carrier.topologicalSpace
    letI : Qg (Qb ℝ (Fin n)) carrier.carrier := carrier.chartedSpace
    letI : Qi (𝓡 n) ∞ carrier.carrier := carrier.isManifold
    ∀ x : carrier.carrier,
      aO.aaO (flow.connection t) x
structure bMQ {K : oz n M}
    {tau : ℝ} {R : aUH K tau} (L : ccf n)
    (domain : Set (ℝ × L.carrier.carrier)) where
  toFun : ℝ × L.carrier.carrier → ℝ × M
  bv0 : ∀ t x, (toFun (t, x)).1 = t
  dDu : Set.InjOn toFun domain
  inverse : ℝ × M → ℝ × L.carrier.carrier
  tA : ∀ p ∈ domain, inverse (toFun p) = p
  z7 : ∀ q ∈ toFun '' domain, toFun (inverse q) = q
  cuy :
    letI : Qd L.carrier.carrier := L.carrier.topologicalSpace
    letI : Qg (Qb ℝ (Fin n)) L.carrier.carrier :=
      L.carrier.chartedSpace
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      toFun domain
  cBr :
    letI : Qd L.carrier.carrier := L.carrier.topologicalSpace
    letI : Qg (Qb ℝ (Fin n)) L.carrier.carrier :=
      L.carrier.chartedSpace
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      inverse (toFun '' domain)
noncomputable def dFS {K : oz n M}
    {tau : ℝ} {R : aUH K tau} {L : ccf n}
    {domain : Set (ℝ × L.carrier.carrier)}
    (e : bMQ (K := K) (R := R) L domain)
    (t : ℝ) (x : L.carrier.carrier)
    (v w : L.carrier.tangent x) : ℝ :=
  letI : Qd L.carrier.carrier := L.carrier.topologicalSpace
  letI : Qg (Qb ℝ (Fin n)) L.carrier.carrier :=
    L.carrier.chartedSpace
  letI : Qi (𝓡 n) ∞ L.carrier.carrier := L.carrier.isManifold
  let ψ : L.carrier.carrier → M := fun y ↦ (e.toFun (t, y)).2
  (R.flow.metric t).inner (ψ x)
    (mfderiv (𝓡 n) (𝓡 n) ψ x v)
    (mfderiv (𝓡 n) (𝓡 n) ψ x w)
noncomputable def bUk {K : oz n M}
    {tau : ℝ} {R : aUH K tau} {L : ccf n}
    {domain : Set (ℝ × L.carrier.carrier)}
    (e : bMQ (K := K) (R := R) L domain)
      (q : L.carrier.carrier)
    (a b : Fin n) (p : ℝ × Qb ℝ (Fin n)) : ℝ :=
  letI : Qd L.carrier.carrier := L.carrier.topologicalSpace
  letI : Qg (Qb ℝ (Fin n)) L.carrier.carrier :=
    L.carrier.chartedSpace
  letI : Qi (𝓡 n) ∞ L.carrier.carrier := L.carrier.isManifold
  let c := extChartAt (𝓡 n) q
  let A := mfderiv (𝓡 n) (𝓡 n) c.symm p.2
  dFS e p.1 (c.symm p.2)
    (A (EuclideanSpace.basisFun (Fin n) ℝ a))
    (A (EuclideanSpace.basisFun (Fin n) ℝ b))
def mb0 (L : ccf n) (κ : ℝ) : Prop :=
  let C := L.carrier
  letI : Qd C.carrier := C.topologicalSpace
  letI : Qw C.carrier := C.measurableSpace
  letI : BorelSpace C.carrier := C.borelSpace
  letI : Qg (Qb ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qi (𝓡 n) ∞ C.carrier := C.isManifold
  letI : T3Space C.carrier := C.t3Space
  ∀ r₀ : ℝ, 0 < r₀ → ∀ t : ℝ, t < 0 → ∀ p : C.carrier,
    ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (∀ s ∈ Set.Ioc (t - r ^ 2) t, ∀ q ∈ (L.flow.metric t).ball p r,
        |(L.flow.connection s).iQ q| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ m7 (L.flow.metric t)
        ((L.flow.metric t).ball p r)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.bcx
variable {n : ℕ} {M N : Type*} [Qd M] [Qd N]
  [Qg (Qb ℝ (Fin n)) M]
  [Qg (Qb ℝ (Fin n)) N]
  [Qi (𝓡 n) ∞ M] [Qi (𝓡 n) ∞ N] [Nonempty M]
noncomputable def eTJ
    {U : Set M} (hU : IsOpen U) (f : M → N) (hinj : InjOn f U)
    (hf : Qt (𝓡 n) (𝓡 n) ∞ f U) :
    PartialDiffeomorph (𝓡 n) (𝓡 n) M N ∞ := by
  classical
  let e := hinj.toPartialEquiv f U
  have hopen : IsOpen (f '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨d, hxd, hfd⟩ := hf.isLocalHomeomorphOn x hx
    have fIm : IsOpen (d '' (d.source ∩ U)) :=
      d.isOpen_image_of_subset_source (d.open_source.inter hU) inter_subset_left
    rw [hfd]
    exact mem_of_superset (fIm.mem_nhds (mem_image_of_mem d ⟨hxd, hx⟩))
      (image_mono inter_subset_right)
  refine
    { toPartialEquiv := e
      open_source := hU
      open_target := hopen
      contMDiffOn_toFun := hf.contMDiffOn
      contMDiffOn_invFun := ?_ }
  rintro _ ⟨x, hx, rfl⟩
  apply ContMDiffAt.contMDiffWithinAt
  apply Poincare.cxZ (hf ⟨x, hx⟩).contMDiffAt
    ((hf ⟨x, hx⟩).mfderivToContinuousLinearEquiv (by simp)).bijective
  filter_upwards [hU.mem_nhds hx] with z hz
  exact e.left_inv hz
@[simp] theorem afog
    {U : Set M} (hU : IsOpen U) (f : M → N) (hinj : InjOn f U)
    (hf : Qt (𝓡 n) (𝓡 n) ∞ f U) :
    (eTJ hU f hinj hf).source = U := rfl
@[simp] theorem afoh
    {U : Set M} (hU : IsOpen U) (f : M → N) (hinj : InjOn f U)
    (hf : Qt (𝓡 n) (𝓡 n) ∞ f U) :
    (eTJ hU f hinj hf : M → N) = f := rfl
@[simp] theorem afoi
    {U : Set M} (hU : IsOpen U) (f : M → N) (hinj : InjOn f U)
    (hf : Qt (𝓡 n) (𝓡 n) ∞ f U) :
    (eTJ hU f hinj hf).target = f '' U := rfl
end PoincareMT.bcx
namespace PoincareMT.al3
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space
variable {n : ℕ} {C : ℕ → d5.{0} n}
  {g : ∀ k, ℝ → (C k).metric} {p : ∀ k, (C k).carrier} {T : ℝ}
  (G : al3 C g p T)
def j0i (q : G.f9.carrier) (k : ℕ) :
    Set (Qb ℝ (Fin n)) :=
  (extChartAt (𝓡 n) q).target ∩ (extChartAt (𝓡 n) q).symm ⁻¹' G.exhaustion k
theorem yFR (q : G.f9.carrier) (k : ℕ) :
    IsOpen (G.j0i q k) :=
  (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 n) q) (G.ae9 k)
private theorem p5Q
    (q : G.f9.carrier) {x : Qb ℝ (Fin n)}
    (hx : x ∈ (extChartAt (𝓡 n) q).target) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) q).symm x := by
  let d : PartialDiffeomorph (𝓡 n) (𝓡 n) G.f9.carrier
      (Qb ℝ (Fin n)) ∞ :=
    { toPartialEquiv := (chartAt (Qb ℝ (Fin n)) q).toPartialEquiv
      open_source := (chartAt (EuclideanSpace ℝ (Fin n)) q).open_source
      open_target := (chartAt (EuclideanSpace ℝ (Fin n)) q).open_target
      contMDiffOn_toFun := contMDiffOn_chart
      contMDiffOn_invFun := contMDiffOn_chart_symm }
  have hx' : x ∈ (chartAt (Qb ℝ (Fin n)) q).target := by
    simpa only [extChartAt_target, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, preimage_id, range_id, inter_univ] using hx
  exact d.symm.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ hx'
theorem yFS (q : G.f9.carrier) (k : ℕ) :
    InjOn (G.embedding k ∘ (extChartAt (𝓡 n) q).symm) (G.j0i q k) := by
  intro x hx y hy hxy
  apply (extChartAt (𝓡 n) q).symm.injOn hx.1 hy.1
  have hsub : (⟨(extChartAt (𝓡 n) q).symm x, hx.2⟩ : G.exhaustion k) =
      ⟨(extChartAt (𝓡 n) q).symm y, hy.2⟩ := (G.bCJ k).injective hxy
  exact congrArg Subtype.val hsub
theorem yFT (q : G.f9.carrier) (k : ℕ) :
    Qt (𝓡 n) (𝓡 n) ∞
      (G.embedding k ∘ (extChartAt (𝓡 n) q).symm) (G.j0i q k) := by
  intro x
  exact (G.p5Q q x.property.1).comp
    (𝓡 n) (C (G.subsequence k)).carrier (G.aRj k ⟨_, x.property.2⟩)
noncomputable def j0j (q : G.f9.carrier) (k : ℕ) :
    PartialDiffeomorph (𝓡 n) (𝓡 n) (Qb ℝ (Fin n))
      (C (G.subsequence k)).carrier ∞ :=
  bcx.eTJ (G.yFR q k)
    (G.embedding k ∘ (extChartAt (𝓡 n) q).symm)
    (G.yFS q k) (G.yFT q k)
@[simp] theorem afoj (q : G.f9.carrier) (k : ℕ) :
    (G.j0j q k).source = G.j0i q k := rfl
@[simp] theorem afok (q : G.f9.carrier) (k : ℕ) :
    (G.j0j q k :
      Qb ℝ (Fin n) → (C (G.subsequence k)).carrier) =
      G.embedding k ∘ (extChartAt (𝓡 n) q).symm := rfl
theorem yFU
    (q : G.f9.carrier) {K : Set (Qb ℝ (Fin n))}
    (hK : Qk K) (hKc : K ⊆ (extChartAt (𝓡 n) q).target) :
    ∀ᶠ k : ℕ in atTop, K ⊆ (G.j0j q k).source := by
  have hc : Ql (extChartAt (𝓡 n) q).symm K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc
  obtain ⟨j, hj⟩ := G.aoZ (hK.image_of_continuousOn hc)
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  filter_upwards [eventually_ge_atTop j] with k hk x hx
  exact ⟨hKc hx, hmono hk (hj (mem_image_of_mem _ hx))⟩
def gLd (q : G.f9.carrier) (r : ℝ) :
    TopologicalSpace.Opens (Qb ℝ (Fin n)) :=
  ⟨Metric.ball (extChartAt (𝓡 n) q q) r, Metric.isOpen_ball⟩
noncomputable def gLe (q : G.f9.carrier) (r : ℝ) :
    G.gLd q r → G.f9.carrier :=
  fun x => (extChartAt (𝓡 n) q).symm x
theorem mdK (q : G.f9.carrier) :
    ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (extChartAt (𝓡 n) q q) (2 * r) ⊆ (extChartAt (𝓡 n) q).target := by
  obtain ⟨ε, hε, hεc⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds (mem_extChartAt_target q))
  refine ⟨ε / 4, by positivity, ?_⟩
  exact (Metric.closedBall_subset_ball (by linarith : 2 * (ε / 4) < ε)).trans hεc
theorem yFV
    (q : G.f9.carrier) (r : ℝ)
    (hsource : Metric.ball (extChartAt (𝓡 n) q q) r ⊆ (extChartAt (𝓡 n) q).target) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (G.gLe q r) := by
  intro x
  exact (Poincare.auM
    (𝓡 n) (G.gLd q r) x).comp (𝓡 n) G.f9.carrier
      (G.p5Q q (hsource x.property))
theorem yFW
    (r : G.f9.carrier → ℝ) (hr : ∀ q, 0 < r q) :
    ∀ y : G.f9.carrier, ∃ q : G.f9.carrier,
      ∃ x : G.gLd q (r q),
      G.gLe q (r q) x = y := by
  intro y
  refine ⟨y, ⟨extChartAt (𝓡 n) y y, Metric.mem_ball_self (hr y)⟩, ?_⟩
  exact (extChartAt (𝓡 n) y).left_inv (mem_extChartAt_source y)
end PoincareMT.al3
end
section
open Set Filter
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qd M]
  [Qg (Qb ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M] [Qw M] [BorelSpace M] [T3Space M]
theorem p3E (g : RiemannianMetric n M)
    (p : M)
    (hfinite : ∀ r : ℝ, 0 < r → g.e6 (g.ball p r) ≠ ⊤)
    (abE : Tendsto (fun r : ℝ => (g.e6 (g.ball p r)).toReal / r ^ n)
      atTop (𝓝 0)) :
    PoincareMT.aEt g p = 0 := by
  unfold PoincareMT.aEt cS7
  apply le_antisymm _ bot_le
  have fTc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp abE
  simp only [ENNReal.ofReal_zero] at fTc
  apply ge_of_tendsto fTc
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hratio : m7 g (g.ball p r) / ENNReal.ofReal r ^ n =
      ENNReal.ofReal ((g.e6 (g.ball p r)).toReal / r ^ n) := by
    rw [auP, ENNReal.ofReal_div_of_pos (pow_pos hr n),
      ENNReal.ofReal_pow hr.le, ENNReal.ofReal_toReal (hfinite r hr)]
  simp only [Function.comp_apply]
  rw [← hratio]
  apply sInf_le
  exact ⟨⟨r, hr⟩, rfl⟩
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem yQW
    {n : ℕ} {M : Type u} [Qd M]
    [Qg (Qb ℝ (Fin n)) M]
    [Qi (𝓡 n) ∞ M]
    {T0 : ℝ≥0∞} {τ : ℝ} (hτ : 0 < τ)
    (iDE : ENNReal.ofReal τ < T0)
    (dem : bY n M
      {t : ℝ | t < 0 ∧ ENNReal.ofReal (-t) < T0})
    (Fclosed : bY n M (Icc (-τ) 0))
    (lV : ∀ t ∈ Ico (-τ) 0,
      dem.metric t = Fclosed.metric t) :
    ∃ F : bY n M (acV T0),
      EqOn F.metric dem.metric
        {t : ℝ | t < 0 ∧ ENNReal.ofReal (-t) < T0} ∧
      EqOn F.metric Fclosed.metric (Icc (-τ) 0) := by
  classical
  let W : Set ℝ := {t : ℝ | t < 0 ∧ ENNReal.ofReal (-t) < T0}
  let J := acV T0
  let C := Icc (-τ) 0
  have hCJ : C ⊆ J := iDA iDE
  have yQ7 : J.OrdConnected := by
    refine ⟨?_⟩
    intro x hx y hy z hz
    exact ⟨hz.2.trans hy.1,
      (ENNReal.ofReal_le_ofReal (neg_le_neg hz.1)).trans_lt hx.2⟩
  let slice (t : ℝ) : Sigma (fun g : RiemannianMetric n M => aO g) :=
    if t < 0 then ⟨dem.metric t, dem.connection t⟩
    else ⟨Fclosed.metric t, Fclosed.connection t⟩
  let g (t : ℝ) := (slice t).1
  have abH (t : ℝ) (ht : t < 0) : g t = dem.metric t := by
    simp only [g, slice, if_pos ht]
  have hclosed : EqOn g Fclosed.metric C := by
    intro t ht
    by_cases ht0 : t < 0
    · exact (abH t ht0).trans (lV t ⟨ht.1, ht0⟩)
    · simp only [g, slice, if_neg ht0]
  have hWJ (t : ℝ) (ht : t < 0) : W =ᶠ[𝓝 t] J := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    apply propext
    exact ⟨fun h => ⟨h.1.le, h.2⟩, fun h => ⟨hs, h.2⟩⟩
  have mgW : C =ᶠ[𝓝 (0 : ℝ)] J := by
    filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hτ)] with s hs
    apply propext
    exact ⟨fun h => hCJ h, fun h => ⟨hs.le, h.1⟩⟩
  have hg : RiemannianMetric.ahF g J := by
    intro p hp
    by_cases ht : p.1 < 0
    · have hdom : W ×ˢ (univ : Set M) =ᶠ[𝓝 p] J ×ˢ univ := by
        filter_upwards [(hWJ p.1 ht).comp_tendsto (continuous_fst.tendsto p)] with q hq
        exact congrArg (fun a : Prop => a ∧ q.2 ∈ (univ : Set M)) hq
      have hs := (dem.smooth p ⟨⟨ht, hp.1.2⟩, hp.2⟩).congr_set hdom
      apply hs.congr_of_eventuallyEq_of_mem ?_ hp
      filter_upwards [((continuous_fst.tendsto p).eventually
        (Iio_mem_nhds ht)).filter_mono nhdsWithin_le_nhds] with q hq
      rw [abH q.1 hq]
    · have ht0 : p.1 = 0 := le_antisymm hp.1.1 (le_of_not_gt ht)
      have hpc : p.1 ∈ C := by
        change -τ ≤ p.1 ∧ p.1 ≤ 0
        rw [ht0]
        exact ⟨neg_nonpos.mpr hτ.le, le_rfl⟩
      have htime : C =ᶠ[𝓝 p.1] J := by
        rw [ht0]
        exact mgW
      have hdom : C ×ˢ (univ : Set M) =ᶠ[𝓝 p] J ×ˢ univ := by
        filter_upwards [htime.comp_tendsto (continuous_fst.tendsto p)] with q hq
        exact congrArg (fun a : Prop => a ∧ q.2 ∈ (univ : Set M)) hq
      have hs := (Fclosed.smooth p ⟨hpc, hp.2⟩).congr_set hdom
      apply hs.congr_of_eventuallyEq_of_mem ?_ hp
      filter_upwards [(htime.comp_tendsto (continuous_fst.tendsto p)).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hqJ
      rw [hclosed (Eq.mpr hq hqJ.1)]
  refine ⟨{
    metric := g
    connection := fun t => (slice t).2
    interval := yQ7
    nontrivial := Fclosed.nontrivial.mono hCJ
    smooth := hg
    equation := ?_ }, ?_, hclosed⟩
  · intro t ht x v w
    by_cases ht0 : t < 0
    · have hd := (dem.equation t ⟨ht0, ht.2⟩ x v w).congr_set (hWJ t ht0)
      have d7 : (fun s => (g s).inner x v w) =ᶠ[𝓝[J] t]
          (fun s => (dem.metric s).inner x v w) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht0)] with s hs
        rw [abH s hs]
      have hderiv := hd.congr_of_eventuallyEq_of_mem d7 ht
      have hs : slice t = ⟨dem.metric t, dem.connection t⟩ := by
        simp only [slice, if_pos ht0]
      have hr := congrArg (fun q : Sigma (fun g : RiemannianMetric n M =>
        aO g) => q.2.e4 x v w) hs
      change HasDerivWithinAt (fun s => (g s).inner x v w)
        (-2 * (slice t).2.e4 x v w) J t
      rw [hr]
      exact hderiv
    · have aBR : t = 0 := le_antisymm ht.1 (le_of_not_gt ht0)
      subst t
      have hmem : (0 : ℝ) ∈ C := ⟨neg_nonpos.mpr hτ.le, le_rfl⟩
      have hd := (Fclosed.equation 0 hmem x v w).congr_set mgW
      have d7 : (fun s => (g s).inner x v w) =ᶠ[𝓝[J] (0 : ℝ)]
          (fun s => (Fclosed.metric s).inner x v w) := by
        filter_upwards [mgW.filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with s hs hsJ
        rw [hclosed (Eq.mpr hs hsJ)]
      have hderiv := hd.congr_of_eventuallyEq_of_mem d7 ht
      have hs : slice 0 = ⟨Fclosed.metric 0, Fclosed.connection 0⟩ := by
        simp only [slice, if_neg (lt_irrefl (0 : ℝ))]
      have hr := congrArg (fun q : Sigma (fun g : RiemannianMetric n M =>
        aO g) => q.2.e4 x v w) hs
      change HasDerivWithinAt (fun s => (g s).inner x v w)
        (-2 * (slice 0).2.e4 x v w) J 0
      rw [hr]
      exact hderiv
  · intro t ht
    exact abH t ht.1
end PoincareMT.M30
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30.bep
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
variable {n : ℕ} {M : ℕ → Type u} [∀ k, Qd (M k)]
  [∀ k, Qg (Qb ℝ (Fin n)) (M k)]
  [∀ k, Qi (𝓡 n) ∞ (M k)]
  {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k} {A : ℝ}
  (G : bep g p A)
theorem yMs {r : ℝ}
    (hcompact : Qk (closure (G.adP.ball G.base r))) :
    ∀ᶠ k in atTop,
      G.embedding k '' G.adP.ball G.base r ⊆
        (g (G.subsequence k)).ball (p (G.subsequence k)) (2 * r) := by
  let : Bundle.RiemannianBundle
      (Qf (𝓡 n) : G.f9.carrier → Type _) :=
    ⟨G.adP.toRiemannianMetric⟩
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  have yT : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  filter_upwards [G.p7D hcompact,
    eventually_ge_atTop j] with k hk hjk
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨γ, hγ0, hγ1, hγ, uj, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hx zero_lt_one
  have abf : MapsTo γ (Icc (0 : ℝ) 1) (G.adP.ball G.base r) := by
    intro t ht
    exact ((Manifold.riemannianEDist_le_pathELength
      (hγ.contMDiffOn.mono (Icc_subset_Icc_right ht.2)) hγ0 rfl ht.1).trans
        (Manifold.pathELength_mono le_rfl ht.2)).trans_lt uj
  have hmap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContMDiffAt (𝓡 n) (𝓡 n) 1 (G.embedding k) (γ t) :=
    ((G.aRj k
      ⟨γ t, G.auQ hjk (hj (subset_closure (abf ht)))⟩).contMDiffAt).of_le
        (by simp)
  have eOV := G.adP.gIz
    (g (G.subsequence k)) (by norm_num : (0 : ℝ) ≤ 2) hγ hmap (by
      intro t ht v
      change Real.sqrt _ ≤ 2 * Real.sqrt _
      calc
        _ ≤ Real.sqrt (2 * G.adP.inner (γ t) v v) :=
          Real.sqrt_le_sqrt (hk (γ t) (subset_closure (abf ht)) v)
        _ = Real.sqrt 2 * Real.sqrt (G.adP.inner (γ t) v v) :=
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _
        _ ≤ _ := mul_le_mul_of_nonneg_right yT (Real.sqrt_nonneg _))
  let : Bundle.RiemannianBundle
      (Qf (𝓡 n) : M (G.subsequence k) → Type _) :=
    ⟨(g (G.subsequence k)).toRiemannianMetric⟩
  have hreg : ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 (G.embedding k ∘ γ) (Icc 0 1) :=
    fun t ht => ((hmap t ht).comp t hγ.contMDiffAt).contMDiffWithinAt
  have hd : (g (G.subsequence k)).edist (p (G.subsequence k)) (G.embedding k x) ≤
      (g (G.subsequence k)).pathELength (G.embedding k ∘ γ) 0 1 :=
    Manifold.riemannianEDist_le_pathELength hreg
      (by simpa only [Function.comp_apply, hγ0] using G.ay7 k)
      (by simp only [Function.comp_apply, hγ1]) zero_le_one
  change _ < ENNReal.ofReal (2 * r)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact (hd.trans eOV).trans_lt
    (ENNReal.mul_lt_mul_right (by norm_num : ENNReal.ofReal (2 : ℝ) ≠ 0)
      ENNReal.ofReal_ne_top uj)
theorem yMt
    (hcomplete : G.f9.aio G.adP)
    {K : Set G.f9.carrier} (hK : Qk K) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ k in atTop,
      G.embedding k '' K ⊆ (g (G.subsequence k)).ball (p (G.subsequence k)) R := by
  let : MetricSpace G.f9.carrier := G.f9.aTE G.adP
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 0 G.base
  have iCE : K ⊆ G.adP.ball G.base r := by
    simpa only [d5.dDV, d5.bXB] using hKr
  have hcompact : Qk (closure (G.adP.ball G.base r)) := by
    apply IsCompact.of_isClosed_subset
      (G.adP.aEl hcomplete G.base r) isClosed_closure
    apply closure_minimal
      (fun x (hx : G.adP.edist G.base x < ENNReal.ofReal r) => hx.le)
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  exact ⟨2 * r, by positivity, (G.yMs hcompact).mono
    fun _ hk => (image_mono iCE).trans hk⟩
end PoincareMT.M30.bep
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30.bep
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
variable {n : ℕ} {M : ℕ → Type u} [∀ k, Qd (M k)]
  [∀ k, Qg (Qb ℝ (Fin n)) (M k)]
  [∀ k, Qi (𝓡 n) ∞ (M k)]
  {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k} {A : ℝ}
  (G : bep g p A)
theorem mfj (j N : ℕ) :
    let Y : TopologicalSpace.Opens G.f9.carrier :=
      ⟨G.exhaustion j, G.ae9 j⟩
    ∀ h : ℕ → RiemannianMetric n Y,
      (∀ (k : ℕ) (x : Y) (v w : Qf (𝓡 n) x),
        (h k).inner x v w = (g (G.subsequence (k + N))).inner
          (G.embedding (k + N) x.val)
          (mfderiv (𝓡 n) (𝓡 n) (fun y : Y => G.embedding (k + N) y.val) x v)
          (mfderiv (𝓡 n) (𝓡 n) (fun y : Y => G.embedding (k + N) y.val) x w)) →
      ∀ (q : G.f9.carrier) (V : Set (Qb ℝ (Fin n))),
        IsOpen V → V ⊆ (extChartAt (𝓡 n) q).target →
        ∀ ψ : Qb ℝ (Fin n) → Y,
          ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψ V →
          (∀ z ∈ V, (ψ z).val = (extChartAt (𝓡 n) q).symm z) →
          ∀ m K, Qk K → K ⊆ V → Qr
            (fun k => iteratedFDeriv ℝ m ((h k).c7 ψ))
            (iteratedFDeriv ℝ m (G.adP.c7
              (extChartAt (𝓡 n) q).symm)) atTop K := by
  intro Y h d7 q V hV hVc ψ hψ mfk m K hK hKV
  let c := extChartAt (𝓡 n) q
  have hcoeff : ∀ᶠ k in atTop, EqOn ((h k).c7 ψ)
      ((g (G.subsequence (k + N))).c7
        (G.embedding (k + N) ∘ c.symm)) V := by
    filter_upwards [eventually_ge_atTop j] with k hk
    let f : Y → M (G.subsequence (k + N)) := fun x => G.embedding (k + N) x.val
    have hf : Qn (𝓡 n) (𝓡 n) ∞ f := by
      intro x
      exact ((Poincare.auM (𝓡 n) Y x).comp (𝓡 n)
        (M (G.subsequence (k + N)))
        (G.aRj (k + N)
          ⟨x.val, G.auQ (by omega) x.property⟩)).contMDiffAt
    intro z hz
    have hψz := (hψ z hz).contMDiffAt (hV.mem_nhds hz)
    have heq : f ∘ ψ =ᶠ[𝓝 z] G.embedding (k + N) ∘ c.symm := by
      filter_upwards [hV.mem_nhds hz] with y hy
      exact congrArg (G.embedding (k + N)) (mfk y hy)
    have hd := (mfderiv_comp z ((hf (ψ z)).mdifferentiableAt (by simp))
      (hψz.mdifferentiableAt (by simp))).symm.trans heq.mfderiv_eq
    ext v w
    change (h k).inner (ψ z) (mfderiv (𝓡 n) (𝓡 n) ψ z v)
      (mfderiv (𝓡 n) (𝓡 n) ψ z w) = _
    rw [d7]
    change (g (G.subsequence (k + N))).inner (f (ψ z))
        (mfderiv (𝓡 n) (𝓡 n) f (ψ z) (mfderiv (𝓡 n) (𝓡 n) ψ z v))
        (mfderiv (𝓡 n) (𝓡 n) f (ψ z) (mfderiv (𝓡 n) (𝓡 n) ψ z w)) = _
    have hp : f (ψ z) = G.embedding (k + N) (c.symm z) := heq.self_of_nhds
    erw [congrArg (fun L => L v) hd, congrArg (fun L => L w) hd, hp]
    rfl
  have hconv := G.cRq q m K hK (hKV.trans hVc)
  have hshift : Qr
      (fun k => iteratedFDeriv ℝ m ((g (G.subsequence (k + N))).c7
        (G.embedding (k + N) ∘ c.symm)))
      (iteratedFDeriv ℝ m (G.adP.c7 c.symm)) atTop K :=
    fun E hE => (tendsto_add_atTop_nat N).eventually (hconv E hE)
  apply hshift.congr
  filter_upwards [hcoeff] with k hk z hz
  have heq : (h k).c7 ψ =ᶠ[𝓝 z]
      (g (G.subsequence (k + N))).c7
        (G.embedding (k + N) ∘ c.symm) := by
    filter_upwards [hV.mem_nhds (hKV hz)] with y hy
    exact hk hy
  exact ((heq.iteratedFDeriv ℝ m).self_of_nhds).symm
end PoincareMT.M30.bep
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure bR3 : Prop where
  d3k : sFL.{u}
end PoincareMT
end
