/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Connected.Clopen
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PoincareCore.Part073
import PoincareCore.Part075
import PoincareCore.Part074
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => NormedAddCommGroup
local notation:max "Qg" => HasCompactSupport
local notation:max "Qh" => ContDiffOn
local notation:max "Qi" => IsCompact
local notation:max "Qj" => ContMDiff
local notation:max "Qk" => ContDiff
local notation:max "Ql" => MeasurableSpace
local notation:max "Qm" => Continuous
local notation:max "Qn" => DifferentiableAt
local notation:max "Qo" => ContinuousOn
local notation:max "Qp" => NormedSpace
local notation:max "Qq" => TendstoUniformlyOn
local notation:max "Qr" => MDifferentiableAt
local notation:max "Qs" => BorelSpace
local notation:max "Qt" => ContMDiffOn
local notation:max "Qu" => HasDerivAt
local notation:max "Qv" => HasDerivWithinAt
local notation:max "Qw" => InnerProductSpace
local notation:max "Qx" => ConnectedSpace
local notation:max "Qy" => CompleteSpace
local notation:max "Qz" => ContinuousMap
local notation:max "Ja" => LocallyCompactSpace
local notation:max "Jb" => ContMDiffAt
local notation:max "Jc" => OpenPartialHomeomorph
local notation:max "Jd" => ContDiffAt
local notation:max "Je" => TendstoLocallyUniformly
local notation:max "Jf" => MeasurableSet
local notation:max "Jg" => StrictMono
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open CategoryTheory Limits Set
universe u
namespace Poincare.Topology
theorem fpc
    {X : Type u} [Qb X] [T2Space X] (d : Nat)
    (omega : ∀ x : X, aiG ({x} : Set X) d)
    (basis : ∀ x : X, Int ≃ₗ[Int] aiG ({x} : Set X) d)
    (hbasis : ∀ x, basis x 1 = omega x)
    (hlocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ b : aiG U d,
        ∀ y : X, ∀ hy : y ∈ U,
          ahH (singleton_subset_iff.mpr hy) d b = omega y)
    (a : aiG (univ : Set X) d) :
    IsLocallyConstant (fun x : X => (basis x).symm
      (ahH (subset_univ ({x} : Set X)) d a)) := by
  let coefficient (x : X) : Int := (basis x).symm
    (ahH (subset_univ ({x} : Set X)) d a)
  have hvalue (x : X) (z : Int) : basis x z = z • omega x := by
    simpa only [zsmul_eq_mul, Int.cast_id, mul_one, hbasis] using map_zsmul (basis x) z 1
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  obtain ⟨U, hU, hxU, b, hb⟩ := hlocal x
  let c : aiG U d :=
    ahH (subset_univ U) d a - coefficient x • b
  have hc : ahH (singleton_subset_iff.mpr hxU) d c = 0 := by
    dsimp only [c]
    rw [map_sub, map_zsmul, bVv, hb x hxU]
    rw [← hvalue]
    exact sub_eq_zero.mpr ((basis x).apply_symm_apply _).symm
  obtain ⟨V, hV, hxV, hcV⟩ :=
    nJB U d c x hxU hc
  change ahH (inter_subset_left : U ∩ V ⊆ U) d c = 0 at hcV
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, ?_⟩
  intro y hy
  have hyc : ahH (singleton_subset_iff.mpr hy.1) d c = 0 := by
    have h := congrArg (fun z => ahH
      (singleton_subset_iff.mpr hy) d z) hcV
    rw [map_zero, bVv] at h
    exact h
  dsimp only [c] at hyc
  rw [map_sub, map_zsmul, bVv, hb y hy.1,
    sub_eq_zero] at hyc
  apply (basis y).injective
  rw [(basis y).apply_symm_apply, hvalue]
  exact hyc
theorem gO7
    {X : Type u} [Qb X] [T2Space X] [RegularSpace X]
    [CompactSpace X] [PreconnectedSpace X] (x0 : X) (d : Nat)
    (hD : ∀ L : Set X, Qi L → aTK L d)
    (omega : ∀ x : X, aiG ({x} : Set X) d)
    (hgen : ∀ x : X, ∃ b : Int ≃ₗ[Int] aiG ({x} : Set X) d,
      b 1 = omega x)
    (hlocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ b : aiG U d,
        ∀ y : X, ∀ hy : y ∈ U,
          ahH (singleton_subset_iff.mpr hy) d b = omega y) :
    Nonempty (aiG (univ : Set X) d ≃ₗ[Int] Int) := by
  classical
  choose basis hbasis using hgen
  let coefficient (a : aiG (univ : Set X) d) (x : X) : Int :=
    (basis x).symm (ahH (subset_univ ({x} : Set X)) d a)
  have hconstant (a : aiG (univ : Set X) d) (x y : X) :
      coefficient a x = coefficient a y :=
    (fpc d omega basis hbasis hlocal
      a).apply_eq_of_preconnectedSpace x y
  let F : aiG (univ : Set X) d →ₗ[Int] Int :=
    (basis x0).symm.toLinearMap.comp
      (ahH (subset_univ ({x0} : Set X)) d).hom
  have hF (a : aiG (univ : Set X) d) : F a = coefficient a x0 := rfl
  have hinj : Function.Injective F := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hD univ isCompact_univ
    intro x hx
    have hzero : F (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hc : coefficient (a - b) x = 0 :=
      (hconstant (a - b) x x0).trans hzero
    apply (basis x).symm.injective
    rw [map_zero]
    exact hc
  obtain ⟨fundamental, aeSC, _⟩ :=
    eWu d hD omega univ isCompact_univ
      (fun x _ => hlocal x)
  have aeSD : F fundamental = 1 := by
    change (basis x0).symm
      (ahH (subset_univ ({x0} : Set X)) d fundamental) = 1
    rw [aeSC x0 (mem_univ x0), ← hbasis x0, LinearEquiv.symm_apply_apply]
  have hsurj : Function.Surjective F := by
    intro z
    refine ⟨z • fundamental, ?_⟩
    rw [map_zsmul, aeSD, zsmul_eq_mul, mul_one, Int.cast_id]
  exact ⟨LinearEquiv.ofBijective F ⟨hinj, hsurj⟩⟩
end Poincare.Topology
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {X Y Z : Type u} [Qb X] [Qb Y] [Qb Z]
@[reassoc]
theorem diD (f : C(X, Y)) (g : C(Y, Z))
    {A : Set X} {B : Set Y} {D : Set Z}
    (hf : MapsTo f A B) (hg : MapsTo g B D) :
    aqg f hf ≫ aqg g hg =
      aqg (g.comp f) (hg.comp hf) := by
  apply (cancel_epi (agk A)).mp
  rw [← Category.assoc, bjA, Category.assoc,
    bjA, ← Category.assoc, ← Functor.map_comp,
    bjA]
  rfl
def aFZ (f : C(X, Y)) (hf : Function.Injective f) (K : Set X) :
    bpK K ⟶ bpK (f '' K) :=
  aqg f (by
    intro x hx
    rintro ⟨y, hy, hxy⟩
    exact hx (hf hxy ▸ hy))
@[reassoc (attr := simp)]
theorem eFr
    (f : C(X, Y)) (hf : Function.Injective f) (K : Set X) :
    agk Kᶜ ≫ aFZ f hf K =
      aju.map (TopCat.ofHom f) ≫ agk (f '' K)ᶜ :=
  bjA _ _
theorem jcV
    (f : C(X, Y)) (hf : Function.Injective f) {K L : Set X} (hKL : K ⊆ L) :
    aFZ f hf L ≫ aP0 (image_mono hKL) =
      aP0 hKL ≫ aFZ f hf K := by
  apply (cancel_epi (agk Lᶜ)).mp
  rw [← Category.assoc, eFr, Category.assoc,
    bBa, ← Category.assoc,
    bBa, eFr]
theorem aeRK [T2Space Y]
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (K : Compacts X) (q : Nat) :
    IsIso (homologyMap (ao1
      (aFZ f hf.injective (K : Set X))) q) := by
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
  have hi : IsIso (homologyMap (ao1 i) q) := by
    apply aeRh (f '' (K : Set X))ᶜ R
      (K.isCompact.image f.continuous).isClosed.isOpen_compl hf.isOpen_range ?_ q
    apply Set.eq_univ_iff_forall.mpr
    intro y
    by_cases hy : y ∈ f '' (K : Set X)
    · exact Or.inr (Set.image_subset_range _ _ hy)
    · exact Or.inl hy
  let := hi
  rw [heq, buJ, homologyMap_comp]
  have : IsIso (homologyMap (ao1 E.hom) q) := by
    change IsIso ((homologyFunctor (ModuleCat.{u} Int) (ComplexShape.up Nat) q).map
      (sk0 E).hom)
    infer_instance
  infer_instance
def a45 [T2Space Y]
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (K : Compacts X) (q : Nat) :
    aRE (f '' (K : Set X)) q ≅
      aRE (K : Set X) q :=
  letI := aeRK f hf K q
  asIso (homologyMap (ao1
    (aFZ f hf.injective (K : Set X))) q)
@[reassoc]
theorem jcW [T2Space Y]
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    {K L : Compacts X} (hKL : K ≤ L) (q : Nat) :
    arR (image_mono hKL) q ≫
        (a45 f hf L q).hom =
      (a45 f hf K q).hom ≫
        arR hKL q := by
  change homologyMap (ao1 (aP0 (image_mono hKL))) q ≫
      homologyMap (ao1 (aFZ f hf.injective L)) q =
    homologyMap (ao1 (aFZ f hf.injective K)) q ≫
      homologyMap (ao1 (aP0 hKL)) q
  rw [← homologyMap_comp, ← homologyMap_comp, ← buJ,
    ← buJ, jcV f hf.injective hKL]
def aMP [T2Space Y]
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f) (q : Nat) :
    a6e X q ⟶ a6e Y q :=
  g5g q _
    (fun K => (a45 f hf K q).inv ≫
      aJr (K.map f f.continuous) q) (by
        intro K L hKL
        apply (cancel_epi (a45 f hf K q).hom).mp
        rw [← Category.assoc, ← jcW]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        exact emg
          (show K.map f f.continuous ≤ L.map f f.continuous from image_mono hKL) q)
@[reassoc (attr := simp)]
theorem kEG [T2Space Y]
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (K : Compacts X) (q : Nat) :
    aJr K q ≫ aMP f hf q =
      (a45 f hf K q).inv ≫
        aJr (K.map f f.continuous) q :=
  jcX _ _ _ _ _
@[reassoc (attr := simp)]
theorem g5h [T2Space Y]
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (K : Compacts X) (q : Nat) :
    (a45 f hf K q).hom ≫
        aJr K q ≫
          aMP f hf q =
      aJr (K.map f f.continuous) q := by
  rw [kEG, Iso.hom_inv_id_assoc]
theorem nJC
    (f : C(X, Y)) (g : C(Y, Z)) (hf : Function.Injective f) (hg : Function.Injective g)
    (K : Set X) (himage : g '' (f '' K) ⊆ (g.comp f) '' K) :
    aFZ f hf K ≫ aFZ g hg (f '' K) =
      aFZ (g.comp f) (hg.comp hf) K ≫
        aP0 himage := by
  apply (cancel_epi (agk Kᶜ)).mp
  simp only [eFr_assoc,
    eFr, bBa]
  rw [← Category.assoc, ← Functor.map_comp]
  rfl
@[reassoc]
theorem g5i [T2Space Y] [T2Space Z]
    (f : C(X, Y)) (g : C(Y, Z))
    (hf : _root_.Topology.IsOpenEmbedding f) (hg : _root_.Topology.IsOpenEmbedding g)
    (q : Nat) :
    aMP f hf q ≫
        aMP g hg q =
      aMP (g.comp f) (hg.comp hf) q := by
  apply eGF q
  intro K
  let L := K.map f f.continuous
  let P := L.map g g.continuous
  let Q := K.map (g.comp f) (g.comp f).continuous
  have hPQ : P ≤ Q := by
    rintro _ ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  let ef := a45 f hf K q
  let eg := a45 g hg L q
  let ec := a45 (g.comp f) (hg.comp hf) K q
  have hc : arR hPQ q ≫ ec.hom = eg.hom ≫ ef.hom := by
    change homologyMap (ao1 (aP0 hPQ)) q ≫
        homologyMap (ao1
          (aFZ (g.comp f) (hg.injective.comp hf.injective) K)) q =
      homologyMap (ao1 (aFZ g hg.injective (f '' (K :
        Set X)))) q ≫
        homologyMap (ao1 (aFZ f hf.injective K)) q
    rw [← homologyMap_comp, ← homologyMap_comp, ← buJ,
      ← buJ, nJC f g hf.injective
        hg.injective K hPQ]
  apply (cancel_epi (eg.hom ≫ ef.hom)).mp
  dsimp only [ef, eg, L]
  simp only [Category.assoc, g5h_assoc,
    g5h]
  change aJr P q =
    eg.hom ≫ ef.hom ≫ aJr K q ≫
      aMP (g.comp f) (hg.comp hf) q
  rw [← Category.assoc eg.hom, ← hc, Category.assoc,
    g5h]
  exact (emg hPQ q).symm
@[simp]
theorem afK7 [T2Space X] (q : Nat) :
    aMP (ContinuousMap.id X)
      _root_.Topology.IsOpenEmbedding.id q = 𝟙 (a6e X q) := by
  apply eGF q
  intro K
  let f := ContinuousMap.id X
  have hIK : f '' (K : Set X) ⊆ K := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hchain : aFZ f Function.injective_id (K : Set X) =
      aP0 hIK := by
    apply (cancel_epi (agk (K : Set X)ᶜ)).mp
    rw [eFr, bBa]
    change aju.map (𝟙 (TopCat.of X)) ≫ _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  let e := a45 f _root_.Topology.IsOpenEmbedding.id K q
  have he : e.hom = arR hIK q := by
    change homologyMap (ao1
      (aFZ f Function.injective_id (K : Set X))) q = _
    rw [hchain]
    rfl
  apply (cancel_epi e.hom).mp
  rw [g5h, Category.comp_id, he]
  exact (emg
    (show K.map f f.continuous ≤ K from hIK) q).symm
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {X : Type u} [Qb X]
theorem nJz (q : Nat) :
    IsZero (ayQ (∅ : Set X) q) := by
  have hchain (n : Nat) (a : (zY (∅ : Set X)).X n) : a = 0 := by
    apply (aCU (∅ : Set X) n).injective
    ext s
    exact (s ⟨Pi.single (0 : Fin (n + 1)) 1, single_mem_stdSimplex Real 0⟩).property.elim
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff]
  exact ShortComplex.exact_of_isZero_X₂ _
    (ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b =>
      (hchain q a).trans (hchain q b).symm⟩)
theorem aeRA (q : Nat) :
    IsZero (jcT (∅ : Set (Qa Real (Fin 3))) q) := by
  let X := (∅ : Set (Qa Real (Fin 3)))
  have hchain (n : Nat) (a : (zY X).X n) : a = 0 := by
    apply (aCU X n).injective
    ext s
    exact (s ⟨Pi.single (0 : Fin (n + 1)) 1, single_mem_stdSimplex Real 0⟩).property.elim
  let : Subsingleton ((zY X).X q) :=
    ⟨fun a b => (hchain q a).trans (hchain q b).symm⟩
  let : Subsingleton ((aWQ X).X q) := ⟨by
    intro phi psi
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rw [hchain q a, map_zero, map_zero]⟩
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff]
  exact ShortComplex.exact_of_isZero_X₂ _
    (ModuleCat.isZero_of_subsingleton ((aWQ X).X q))
theorem aeRB (q : Nat) :
    IsZero (a6e (∅ : Set (Qa Real (Fin 3))) q) := by
  let X := (∅ : Set (Qa Real (Fin 3)))
  let : CompactSpace X := ⟨by simp⟩
  exact (aeRA q).of_iso
    (kEE q)
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits
universe u
namespace Poincare.Topology
theorem zYk
    (X : Type u) [Qb X] [CompactSpace X]
    [SimplyConnectedSpace X] :
    IsZero (a6e X 1) := by
  let e := kEE (X := X) 1
  have hz : IsZero (jcT X 1) := aeQ8 X
  exact hz.of_iso e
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
variable (A : ModuleCat.{u} Int) (d : Nat)
theorem skI (i j : Nat) :
    (bbE ((single (ModuleCat.{u} Int) (ComplexShape.down Nat) d).obj A)).d
      i j = 0 := by
  ext phi
  change ((single (ModuleCat.{u} Int) (ComplexShape.down Nat) d).obj A).X i ⟶
    akY at phi
  change ((single (ModuleCat.{u} Int) (ComplexShape.down Nat) d).obj A).d j i ≫ phi = 0
  rw [single_obj_d, zero_comp]
def skJ :
    (((single (ModuleCat.{u} Int) (ComplexShape.down Nat) d).obj A).X d ⟶ akY.{u})
      ≃ₗ[Int] (A ⟶ akY.{u}) where
  toFun phi := (singleObjXSelf (ComplexShape.down Nat) d A).inv ≫ phi
  invFun psi := (singleObjXSelf (ComplexShape.down Nat) d A).hom ≫ psi
  left_inv phi := by simp
  right_inv psi := by simp
  map_add' phi psi := by simp
  map_smul' n phi := by simp only [Linear.comp_smul, RingHom.id_apply]
def nJv :
    (bbE ((single (ModuleCat.{u} Int) (ComplexShape.down Nat) d).obj A)).homology d
      ≅ ModuleCat.of Int (A ⟶ akY.{u}) :=
  let D := bbE ((single (ModuleCat.{u} Int) (ComplexShape.down Nat) d).obj A)
  (D.isoHomologyπ _ d rfl (skI A d _ _)).symm ≪≫
    D.iCyclesIso d _ rfl (skI A d _ _) ≪≫
      (skJ A d).toModuleIso
@[reassoc]
theorem aeRe :
    (bbE ((single (ModuleCat.{u} Int) (ComplexShape.down Nat) d).obj
      A)).homologyπ d ≫
      (nJv A d).hom =
    (bbE ((single (ModuleCat.{u} Int) (ComplexShape.down Nat) d).obj A)).iCycles d ≫
      ModuleCat.ofHom (skJ A d).toLinearMap := by
  simp [nJv]
theorem aeRf (n : Nat) (hn : n ≠ d) :
    IsZero ((bbE
      ((single (ModuleCat.{u} Int) (ComplexShape.down Nat) d).obj A)).homology n) := by
  rw [← exactAt_iff_isZero_homology, exactAt_iff]
  apply ShortComplex.exact_of_isZero_X₂
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun phi psi => ?_⟩
  exact (isZero_single_obj_X (ComplexShape.down Nat) d A n hn).eq_of_src phi psi
variable (C : ChainComplex (ModuleCat.{u} Int) Nat)
  [CategoryTheory.Projective (C.homology d)]
  [∀ n, CategoryTheory.Projective (C.X n)]
  (hC : ∀ n : Nat, n ≠ d → IsZero (C.homology n))
def jcU :
    (bbE C).homology d ≅
      ModuleCat.of Int (C.homology d ⟶ akY.{u}) := by
  let := skK C d hC
  exact asIso (homologyMap (ao1 (e79 C d)) d) ≪≫
    nJv (C.homology d) d
include hC in
theorem aeQX (n : Nat) (hn : n ≠ d) :
    IsZero ((bbE C).homology n) := by
  let := skK C d hC
  exact (aeRf (C.homology d) d n hn).of_iso
    (asIso (homologyMap (ao1 (e79 C d)) n))
@[reassoc]
theorem aeRg :
    (bbE C).homologyπ d ≫ (jcU d C hC).hom =
      (bbE C).iCycles d ≫ ModuleCat.ofHom
        (Linear.leftComp Int akY
          (e8a C d ≫ C.iCycles d)) := by
  dsimp only [jcU, Iso.trans_hom, asIso_hom]
  rw [homologyπ_naturality_assoc, aeRe,
    ← Category.assoc, cyclesMap_i, Category.assoc]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro phi
  change (singleObjXSelf (ComplexShape.down Nat) d (C.homology d)).inv ≫
      (e79 C d).f d ≫ phi =
    (e8a C d ≫ C.iCycles d) ≫ phi
  rw [e79, mkHomFromSingle_f]
  simp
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
abbrev atd (K : Set X) := azc Kᶜ
def bN4 {K L : Set X} (h : K ⊆ L) :
    atd K ⟶ atd L :=
  ao1 (aP0 h)
def bRF (K L : Set X) :
    atd (K ∩ L) ⟶ atd K ⊞ atd L :=
  biprod.lift (bN4 inter_subset_left)
    (-bN4 inter_subset_right)
def bVw (K L : Set X) :
    atd K ⊞ atd L ⟶ atd (K ∪ L) :=
  biprod.desc (bN4 subset_union_left)
    (bN4 subset_union_right)
@[reassoc (attr := simp)]
theorem afK4 (K L : Set X) :
    bRF K L ≫ bVw K L = 0 := by
  rw [bRF, bVw, biprod.lift_desc,
    Preadditive.neg_comp]
  dsimp only [bN4]
  rw [← buJ, ← buJ,
    dwI, dwI, add_neg_cancel]
def cXO (K L : Set X) :
    ShortComplex (CochainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.mk
    (ao1 (bZo Kᶜ Lᶜ) ≫
      (gj4 (bpK K) (bpK L)).hom)
    ((gj4 (bpK K) (bpK L)).inv ≫
      ao1 (b8H K L)) (by
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← buJ]
        exact congrArg ao1 (cdZ K L).zero |>.trans
          aeQ9)
def nJy (K L : Set X) :
    fBX (cdZ K L) ≅
      cXO K L :=
  ShortComplex.isoMk (Iso.refl _)
    (gj4 (bpK K) (bpK L))
    (Iso.refl _) (by
      simp [cXO, fBX, cdZ])
      (by
        simp [cXO, fBX,
          cdZ])
theorem emi (K L : Set X) :
    (cXO K L).ShortExact :=
  ShortComplex.shortExact_of_iso (nJy K L)
    (aeRm K L)
theorem kEB (K L : Set X) :
    (cXO K L).g = bVw K L := by
  apply biprod.hom_ext'
  · dsimp only [cXO, gj4,
      bVw, bN4]
    rw [← Category.assoc, biprod.inl_desc, ← buJ,
      b8H, biprod.lift_fst, biprod.inl_desc]
  · dsimp only [cXO, gj4,
      bVw, bN4]
    rw [← Category.assoc, biprod.inr_desc, ← buJ,
      b8H, biprod.lift_snd, biprod.inr_desc]
@[reassoc (attr := simp)]
theorem nJx (K L : Set X) :
    ao1 (b4a K L) ≫ (cXO K L).f =
      bRF K L := by
  apply biprod.hom_ext
  · dsimp only [cXO]
    rw [Category.assoc, Category.assoc, aeRc,
      ← buJ, ← buJ]
    rw [bZo, biprod.inl_desc, gjS]
    simp only [bRF, biprod.lift_fst]
    rfl
  · dsimp only [cXO]
    rw [Category.assoc, Category.assoc, aeRd,
      ← buJ, ← buJ]
    rw [bZo, biprod.inr_desc, Preadditive.neg_comp,
      g4W, aeRb]
    simp only [bRF, biprod.lift_snd]
    rfl
theorem skQ
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) :
    QuasiIso (ao1 (b4a K L)) := by
  let : ∀ n, CategoryTheory.Projective ((cxO Kᶜ Lᶜ).X n) :=
    aeRn Kᶜ Lᶜ
  let : ∀ n, CategoryTheory.Projective ((bpK (K ∩ L)).X n) :=
    g5f (K ∩ L)ᶜ
  apply nJw
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact gjR K L hK hL n
def eGE
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (q : Nat) :
    aRE (K ∩ L) q ≅
      (bbE (cxO Kᶜ Lᶜ)).homology q := by
  let := skQ K L hK hL
  exact asIso (homologyMap (ao1 (b4a K L)) q)
def bN5
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (q : Nat) :
    aRE (K ∪ L) q ⟶ aRE (K ∩ L) (q + 1) :=
  (emi K L).δ q (q + 1) rfl ≫
    (eGE K L hK hL (q + 1)).inv
@[reassoc (attr := simp)]
theorem aeRo
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (q : Nat) :
    (eGE K L hK hL q).hom ≫
        homologyMap (cXO K L).f q =
      homologyMap (bRF K L) q := by
  change homologyMap (ao1 (b4a K L)) q ≫ _ = _
  exact (homologyMap_comp (ao1 (b4a K L))
    (cXO K L).f q).symm.trans
      (congrArg (fun f => homologyMap f q) (nJx K L))
@[reassoc (attr := simp)]
theorem skR
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (q : Nat) :
    (eGE K L hK hL q).inv ≫
        homologyMap (bRF K L) q =
      homologyMap (cXO K L).f q := by
  rw [← aeRo K L hK hL q, Iso.inv_hom_id_assoc]
@[reassoc (attr := simp)]
theorem kEC
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (q : Nat) :
    homologyMap (bVw K L) q ≫
      bN5 K L hK hL q = 0 := by
  let hS := emi K L
  change homologyMap (bVw K L) q ≫
    (hS.δ q (q + 1) (show (ComplexShape.up Nat).Rel q (q + 1) from rfl) ≫
      (eGE K L hK hL (q + 1)).inv) = 0
  rw [← Category.assoc, ← kEB, hS.comp_δ, zero_comp]
@[reassoc (attr := simp)]
theorem kED
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (q : Nat) :
    bN5 K L hK hL q ≫
      homologyMap (bRF K L) (q + 1) = 0 := by
  let hS := emi K L
  change (hS.δ q (q + 1) (show (ComplexShape.up Nat).Rel q (q + 1) from rfl) ≫
    (eGE K L hK hL (q + 1)).inv) ≫
      homologyMap (bRF K L) (q + 1) = 0
  rw [Category.assoc, skR, hS.δ_comp]
theorem aeRp
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (q : Nat) :
    (ShortComplex.mk (homologyMap (bVw K L) q)
      (bN5 K L hK hL q)
      (kEC K L hK hL q)).Exact := by
  let hS := emi K L
  let e := ShortComplex.isoMk (Iso.refl _ ) (Iso.refl _)
    (eGE K L hK hL (q + 1)).symm
    (S₁ := ShortComplex.mk _ _ (hS.comp_δ q (q + 1) rfl))
    (S₂ := ShortComplex.mk _ _ (kEC K L hK hL q))
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
        exact congrArg (fun f => homologyMap f q) (kEB K L).symm)
    (by simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
        rfl)
  exact ShortComplex.exact_of_iso e (hS.homology_exact₃ q (q + 1) rfl)
theorem aeRq
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (q : Nat) :
    (ShortComplex.mk (bN5 K L hK hL q)
      (homologyMap (bRF K L) (q + 1))
      (kED K L hK hL q)).Exact := by
  let hS := emi K L
  let e := ShortComplex.isoMk (Iso.refl _)
    (eGE K L hK hL (q + 1)).symm (Iso.refl _)
    (S₁ := ShortComplex.mk _ _ (hS.δ_comp q (q + 1) rfl))
    (S₂ := ShortComplex.mk _ _ (kED K L hK hL q))
    (by simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
        rfl)
    (by simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
        exact skR K L hK hL (q + 1))
  exact ShortComplex.exact_of_iso e (hS.homology_exact₁ q (q + 1) rfl)
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex Set Filter
open scoped Topology
universe u
namespace Poincare.Topology
variable {X : Type u} [Qb X]
theorem nmW [T2Space X]
    (K L : Set X) (d : Nat) (a : aiG K d)
    (b : aiG L d) (x : X) (hxK : x ∈ K) (hxL : x ∈ L)
    (hab : ahH (singleton_subset_iff.mpr hxK) d a =
      ahH (singleton_subset_iff.mpr hxL) d b) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ y : X, ∀ hy : y ∈ K ∩ L ∩ V,
        ahH (singleton_subset_iff.mpr hy.1.1) d a =
          ahH (singleton_subset_iff.mpr hy.1.2) d b := by
  let c : aiG (K ∩ L) d :=
    ahH inter_subset_left d a -
      ahH inter_subset_right d b
  have hc : ahH
      (singleton_subset_iff.mpr (show x ∈ K ∩ L from ⟨hxK, hxL⟩)) d c = 0 := by
    dsimp only [c]
    rw [map_sub, bVv,
      bVv, hab, sub_self]
  obtain ⟨V, hV, hxV, hcV⟩ :=
    nJB (K ∩ L) d c x ⟨hxK, hxL⟩ hc
  change ahH (inter_subset_left : K ∩ L ∩ V ⊆ K ∩ L) d c = 0
    at hcV
  refine ⟨V, hV, hxV, ?_⟩
  intro y hy
  have he : ahH (singleton_subset_iff.mpr hy) d
      (ahH inter_subset_left d c) = 0 := by
    rw [hcV, map_zero]
  rw [bVv] at he
  dsimp only [c] at he
  rw [map_sub, bVv,
    bVv, sub_eq_zero] at he
  exact he
structure g0L (X : Type u) [Qb X] (d : Nat) where
  support : X → Set X
  baseSet : X → Set X
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  diE : ∀ i, i ∈ baseSet i
  d03 : ∀ i, baseSet i ⊆ support i
  basis : ∀ i, Int ≃ₗ[Int] aiG (support i) d
  smU : ∀ i x (hx : x ∈ baseSet i),
    IsIso (ahH
      (singleton_subset_iff.mpr (d03 i hx)) d)
@[ext]
structure cqE where
  equiv : Int ≃ₗ[Int] Int
instance : Coe cqE (Int ≃ₗ[Int] Int) := ⟨cqE.equiv⟩
instance : Qb cqE := ⊥
instance : DiscreteTopology cqE := ⟨rfl⟩
instance : Inhabited cqE := ⟨⟨LinearEquiv.refl Int Int⟩⟩
namespace g0L
variable {d : Nat} (A : g0L X d)
def localFrame (i x : X) (hx : x ∈ A.baseSet i) :
    Int ≃ₗ[Int] aiG ({x} : Set X) d := by
  let := A.smU i x hx
  exact (A.basis i).trans (asIso (ahH
    (singleton_subset_iff.mpr (A.d03 i hx)) d)).toLinearEquiv
@[simp]
theorem aeU8 (i x : X) (hx : x ∈ A.baseSet i) (z : Int) :
    A.localFrame i x hx z = ahH
      (singleton_subset_iff.mpr (A.d03 i hx)) d (A.basis i z) := rfl
def frame (i x : X) : Int ≃ₗ[Int] aiG ({x} : Set X) d := by
  classical
  exact if hx : x ∈ A.baseSet i then A.localFrame i x hx else A.localFrame x x (A.diE x)
theorem jdx (i x : X) (hx : x ∈ A.baseSet i) (z : Int) :
    A.frame i x z = ahH
      (singleton_subset_iff.mpr (A.d03 i hx)) d (A.basis i z) := by
  simp only [frame, dif_pos hx, aeU8]
def coordChange (i j x : X) (a : cqE) : cqE :=
  ⟨((a : Int ≃ₗ[Int] Int).trans (A.frame i x)).trans (A.frame j x).symm⟩
@[simp]
theorem coordChange_apply (i j x : X) (a : cqE) (z : Int) :
    (A.coordChange i j x a : Int ≃ₗ[Int] Int) z =
      (A.frame j x).symm (A.frame i x ((a : Int ≃ₗ[Int] Int) z)) := rfl
theorem coordChange_self (i x : X) (a : cqE) :
    A.coordChange i i x a = a := by
  apply cqE.ext
  apply LinearEquiv.ext
  intro z
  simp only [coordChange_apply, LinearEquiv.symm_apply_apply]
theorem coordChange_comp (i j k x : X) (a : cqE) :
    A.coordChange j k x (A.coordChange i j x a) = A.coordChange i k x a := by
  apply cqE.ext
  apply LinearEquiv.ext
  intro z
  simp only [coordChange_apply, LinearEquiv.apply_symm_apply]
private theorem aeU9 {a b : cqE}
    (h : (a : Int ≃ₗ[Int] Int) 1 = (b : Int ≃ₗ[Int] Int) 1) : a = b := by
  apply cqE.ext
  apply LinearEquiv.ext
  intro z
  have ha : (a : Int ≃ₗ[Int] Int) z = z • (a : Int ≃ₗ[Int] Int) 1 := by
    simpa only [smul_eq_mul, mul_one] using (a : Int ≃ₗ[Int] Int).map_smul z 1
  have hb : (b : Int ≃ₗ[Int] Int) z = z • (b : Int ≃ₗ[Int] Int) 1 := by
    simpa only [smul_eq_mul, mul_one] using (b : Int ≃ₗ[Int] Int).map_smul z 1
  rw [ha, hb, h]
theorem aeVa [T2Space X]
    (i j x : X) (hx : x ∈ A.baseSet i ∩ A.baseSet j) (a : cqE) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ A.baseSet i ∩ A.baseSet j ∩ V,
        A.coordChange i j y a = A.coordChange i j x a := by
  let b := A.coordChange i j x a
  have hab : A.frame i x ((a : Int ≃ₗ[Int] Int) 1) =
      A.frame j x ((b : Int ≃ₗ[Int] Int) 1) := by
    simp only [b, coordChange_apply, LinearEquiv.apply_symm_apply]
  rw [A.jdx i x hx.1, A.jdx j x hx.2] at hab
  obtain ⟨V, hV, hxV, heq⟩ := nmW
    (A.support i) (A.support j) d (A.basis i ((a : Int ≃ₗ[Int] Int) 1))
    (A.basis j ((b : Int ≃ₗ[Int] Int) 1)) x
    (A.d03 i hx.1) (A.d03 j hx.2) hab
  refine ⟨V, hV, hxV, ?_⟩
  intro y hy
  apply aeU9
  apply (A.frame j y).injective
  rw [coordChange_apply, LinearEquiv.apply_symm_apply,
    A.jdx i y hy.1.1, A.jdx j y hy.1.2]
  exact heq y ⟨⟨A.d03 i hy.1.1,
    A.d03 j hy.1.2⟩, hy.2⟩
theorem continuousOn_coordChange [T2Space X] (i j : X) :
    Qo (fun p : X × cqE => A.coordChange i j p.1 p.2)
      ((A.baseSet i ∩ A.baseSet j) ×ˢ univ) := by
  rw [continuousOn_prod_of_discrete_right]
  intro a x hx
  have hx' : x ∈ A.baseSet i ∩ A.baseSet j := hx.1
  obtain ⟨V, hV, hxV, heq⟩ := A.aeVa i j x hx' a
  have hc : ContinuousWithinAt (fun _ : X => A.coordChange i j x a)
      {y : X | (y, a) ∈ (A.baseSet i ∩ A.baseSet j) ×ˢ univ} x :=
    continuousWithinAt_const
  apply hc.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), self_mem_nhdsWithin]
    with y hyV hy
  exact heq y ⟨hy.1, hyV⟩
def nKU [T2Space X] : FiberBundleCore X X cqE where
  baseSet := A.baseSet
  isOpen_baseSet := A.isOpen_baseSet
  indexAt := id
  mem_baseSet_at := A.diE
  coordChange := A.coordChange
  coordChange_self i x _ a := A.coordChange_self i x a
  continuousOn_coordChange := A.continuousOn_coordChange
  coordChange_comp i j k x _ a := A.coordChange_comp i j k x a
theorem aeVb [T2Space X] :
    IsCoveringMap A.nKU.proj :=
  IsFiberBundle.isCoveringMap (fun x =>
    ⟨A.nKU.localTriv x, A.diE x⟩)
include A in
theorem aeU7 [T2Space X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (x0 : X) :
    ∃ omega : ∀ x : X, aiG ({x} : Set X) d,
      (∀ x : X, ∃ e : Int ≃ₗ[Int] aiG ({x} : Set X) d,
        e 1 = omega x) ∧
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∃ b : aiG U d,
          ∀ y : X, ∀ hy : y ∈ U,
            ahH (singleton_subset_iff.mpr hy) d b = omega y := by
  classical
  let Z := A.nKU
  obtain ⟨s, hs, _⟩ := A.aeVb.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) x0
    (show Z.TotalSpace from ⟨x0, (show Z.Fiber x0 from (default : cqE))⟩) rfl
  have r8 : ∀ x : X, (s x).1 = x := fun x => congrFun hs.2 x
  let a : X → cqE := fun x => (s x).2
  let omega : ∀ x : X, aiG ({x} : Set X) d :=
    fun x => A.frame x x ((a x).equiv 1)
  refine ⟨omega, ?_, ?_⟩
  · intro x
    exact ⟨(a x).equiv.trans (A.frame x x), rfl⟩
  · intro x
    let c : X → cqE := fun y => (Z.localTriv x (s y)).2
    have hsource : s x ∈ (Z.localTriv x).source := by
      change (s x).1 ∈ A.baseSet x
      rw [r8 x]
      exact A.diE x
    have hc : ContinuousAt c x :=
      (((Z.localTriv x).toOpenPartialHomeomorph.continuousAt hsource).comp
        s.continuous.continuousAt).snd
    have hcx : {y : X | c y = c x} ∈ nhds x :=
      hc.preimage_mem_nhds ((isOpen_discrete ({c x} : Set cqE)).mem_nhds
        (mem_singleton (c x)))
    obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp
      (inter_mem hcx ((A.isOpen_baseSet x).mem_nhds (A.diE x)))
    have aeVc : U ⊆ A.support x := fun y hy =>
      A.d03 x (hUsub hy).2
    refine ⟨U, hU, hxU,
      ahH aeVc d (A.basis x ((c x).equiv 1)), ?_⟩
    intro y hy
    rw [bVv,
      ← A.jdx x y (hUsub hy).2]
    have hcy : c y = c x := (hUsub hy).1
    rw [← hcy]
    have oA : c y = A.coordChange y x y (a y) := by
      dsimp only [c]
      rw [FiberBundleCore.localTriv_apply]
      change A.coordChange (s y).1 x (s y).1 (a y) = _
      rw [r8 y]
    rw [oA]
    change A.frame x y ((A.coordChange y x y (a y) : Int ≃ₗ[Int] Int) 1) = omega y
    rw [coordChange_apply, LinearEquiv.apply_symm_apply]
end g0L
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits
open Set
universe u
namespace Poincare.Topology
theorem edE
    {M : Type u} [Qb M] [T2Space M] [RegularSpace M]
    [Qd (Qa Real (Fin 3)) M]
    (K : Set M) (hK : Qi K) :
    (∀ n : Nat, IsZero (aiG K (n + 4))) ∧
      aTK K 3 := by
  apply g4F K hK 3
  intro x hx
  let e := chartAt (Qa Real (Fin 3)) x
  refine ⟨e.source, e.open_source, mem_chart_source _ x, ?_⟩
  intro L hL hLs
  have himage : Qi (e '' L) :=
    hL.image_of_continuousOn (e.continuousOn.mono hLs)
  constructor
  · intro n
    let E := gj9 e L hL hLs (n + 4)
    have hz := ModuleCat.isZero_iff_subsingleton.mp
      (aeRG (e '' L) himage n)
    exact ModuleCat.isZero_iff_subsingleton.mpr
      ⟨fun a b => E.injective (hz.elim (E a) (E b))⟩
  · intro a ha
    let E := gj9 e L hL hLs 3
    apply E.injective
    rw [map_zero]
    apply skX (e '' L) himage (E a)
    rintro y ⟨z, hz, rfl⟩
    have he := kER e hL isCompact_singleton hLs
      (singleton_subset_iff.mpr (hLs hz)) (singleton_subset_iff.mpr hz) 3 a
    rw [ha z hz, map_zero] at he
    have himg : e '' ({z} : Set M) = ({e z} : Set (Qa Real (Fin 3))) :=
      Set.image_singleton
    have hs : ({e z} : Set (Qa Real (Fin 3))) ⊆ e '' ({z} : Set M) := by
      rw [himg]
    have hm := congrArg (fun f => f (E a))
      (dwH hs
        (Set.image_mono (f := e) (singleton_subset_iff.mpr hz)) 3)
    change ahH hs 3
        (ahH
          (Set.image_mono (f := e) (singleton_subset_iff.mpr hz)) 3 (E a)) =
      ahH
        (hs.trans (Set.image_mono (f := e) (singleton_subset_iff.mpr hz))) 3 (E a) at hm
    rw [← he, map_zero] at hm
    exact hm.symm
end Poincare.Topology
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff
namespace Poincare.Analysis.Elliptic
open Poincare.Analysis.Sobolev.Weak
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem yCo
    {O : Set E} (hO : IsOpen O) (hOc : Qi (closure O))
    {u : E → ℝ} {A : ℝ≥0} (hu : LipschitzOnWith A u (closure O))
    {F : Fin d → E → ℝ} {f : E → ℝ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict O))
    (hf : MemLp f 2 (volume.restrict O))
    (aaj : ∀ φ : E → ℝ, Qk ℝ ∞ φ → Qg φ →
      tsupport φ ⊆ O → (∀ x, 0 ≤ φ x) →
      (∫ x in O, ∑ i, F i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) ≤
        ∫ x in O, f x * φ x)
    {φ : E → ℝ} (hφ : Qk ℝ ∞ φ) (hφc : Qg φ)
    (hφO : tsupport φ ⊆ O) (hφ0 : ∀ x, 0 ≤ φ x) :
    let B := fun x => Real.exp (-u x) *
      ((∑ i, F i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) -
        φ x * ((∑ i, F i x * fderiv ℝ u x (EuclideanSpace.single i 1)) + f x))
    IntegrableOn B O ∧ (∫ x in O, B x) ≤ 0 := by
  let v := fun x => φ x * Real.exp (-u x)
  obtain ⟨C, hC⟩ := ad68 hOc hu hφ hφc hφO
  have hv0 (x) : 0 ≤ v x := mul_nonneg (hφ0 x) (Real.exp_pos _).le
  have hvc : Qg v := hφc.mul_right
  have hvO : tsupport v ⊆ O := tsupport_mul_subset_left.trans hφO
  have hw := sap
    hO hF hf aaj hC hv0 hvc hvO
  let : IsFiniteMeasure (volume.restrict O) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hOc.measure_lt_top⟩
  have hv : MemLp v 2 (volume.restrict O) :=
    (hC.continuous.memLp_of_hasCompactSupport hvc).restrict O
  have hdv (i : Fin d) : MemLp
      (fun x => fderiv ℝ v x (EuclideanSpace.single i 1)) 2 (volume.restrict O) :=
    (b0L hO hC.lipschitzOnWith _).mono_exponent le_top
  have hleft : IntegrableOn
      (fun x => ∑ i, F i x * fderiv ℝ v x (EuclideanSpace.single i 1)) O :=
    integrable_finsetSum Finset.univ (fun i _ => (hF i).integrable_mul (hdv i))
  have hright : IntegrableOn (fun x => f x * v x) O := hf.integrable_mul hv
  have heq : (fun x => (∑ i, F i x * fderiv ℝ v x (EuclideanSpace.single i 1)) -
      f x * v x) =ᵐ[volume.restrict O]
      (fun x => Real.exp (-u x) *
        ((∑ i, F i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) -
          φ x * ((∑ i, F i x * fderiv ℝ u x (EuclideanSpace.single i 1)) + f x))) := by
    filter_upwards [ae_restrict_mem hO.measurableSet,
      ae_restrict_of_ae ((hu.mono subset_closure).ae_differentiableWithinAt_of_mem
        (μ := volume))] with x hx hdx
    have du : Qn ℝ u x := (hdx hx).differentiableAt (hO.mem_nhds hx)
    have dv : fderiv ℝ v x = Real.exp (-u x) • fderiv ℝ φ x -
        (φ x * Real.exp (-u x)) • fderiv ℝ u x := by
      change fderiv ℝ (φ * fun y => Real.exp ((-u) y)) x = _
      rw [((hφ.differentiable (by simp) x).hasFDerivAt.mul
        du.hasFDerivAt.neg.exp).fderiv]
      ext w
      simp only [Pi.neg_apply, add_apply, smul_apply, neg_apply, smul_eq_mul, sub_apply]
      ring
    rw [dv]
    simp only [sub_apply, smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    simp_rw [show ∀ i, F i x * (Real.exp (-u x) *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      Real.exp (-u x) * (F i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) by
        intro i; ring,
      show ∀ i, F i x * (φ x * Real.exp (-u x) *
        fderiv ℝ u x (EuclideanSpace.single i 1)) =
      (φ x * Real.exp (-u x)) * (F i x * fderiv ℝ u x (EuclideanSpace.single i 1)) by
        intro i; ring]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [v]
    ring
  refine ⟨(hleft.sub hright).congr heq, ?_⟩
  rw [← integral_congr_ae heq, integral_sub hleft hright]
  exact sub_nonpos.mpr hw
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators
namespace Poincare.Analysis.Elliptic
variable {d : ℕ}
theorem fpp
    {O : Set (Qa ℝ (Fin d))} (hO : IsOpen O)
    {u : Qa ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hu : LipschitzOnWith L u O) {x} (hx : x ∈ O) (i : Fin d) :
    |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ L := by
  have h := (fderiv ℝ u x).le_opNorm (EuclideanSpace.single i 1)
  simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
  exact h.trans (norm_fderiv_le_of_lipschitzOn ℝ (hO.mem_nhds hx) hu)
theorem aem3
    {A B : Fin d → Fin d → ℝ} {a b : Fin d → ℝ} {c L δ : ℝ}
    (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hell : ∀ w : Fin d → ℝ,
      c * ∑ i, (w i) ^ 2 ≤ ∑ i, ∑ j, A i j * w j * w i)
    (ha : ∀ i, |a i| ≤ L) (hb : ∀ i, |b i| ≤ L)
    (hAB : ∀ i j, |A i j - B i j| ≤ δ) :
    c * ∑ i, (a i - b i) ^ 2 ≤
      (∑ i, ((∑ j, A i j * a j) - ∑ j, B i j * b j) * (a i - b i)) +
        (d : ℝ) ^ 2 * δ * (2 * L ^ 2) := by
  have hdiff (i) : |a i - b i| ≤ 2 * L :=
    (abs_sub (a i) (b i)).trans (by linarith [ha i, hb i])
  have hterm (i j) : -((A i j - B i j) * b j * (a i - b i)) ≤
      δ * (2 * L ^ 2) := by
    calc
      _ ≤ |(A i j - B i j) * b j * (a i - b i)| := neg_le_abs _
      _ = |A i j - B i j| * |b j| * |a i - b i| := by simp only [abs_mul]
      _ ≤ δ * L * (2 * L) :=
        mul_le_mul (mul_le_mul (hAB i j) (hb j) (abs_nonneg _) hδ)
          (hdiff i) (abs_nonneg _) (mul_nonneg hδ hL)
      _ = δ * (2 * L ^ 2) := by ring
  have hsum : -(∑ i, ∑ j, (A i j - B i j) * b j * (a i - b i)) ≤
      (d : ℝ) ^ 2 * δ * (2 * L ^ 2) := by
    calc
      _ = ∑ i, ∑ j, -((A i j - B i j) * b j * (a i - b i)) := by
        simp only [Finset.sum_neg_distrib]
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, δ * (2 * L ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = _ := by simp; ring
  have hid :
      (∑ i, ((∑ j, A i j * a j) - ∑ j, B i j * b j) * (a i - b i)) =
      (∑ i, ∑ j, A i j * (a j - b j) * (a i - b i)) +
      ∑ i, ∑ j, (A i j - B i j) * b j * (a i - b i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h := hell (fun i => a i - b i)
  linarith
theorem aem5
    {F G p : Fin d → ℝ} {f g φ w z ε C D : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hf : |f| ≤ C) (hg : |g| ≤ C)
    (hF : ∀ i, |F i| ≤ C) (hG : ∀ i, |G i| ≤ C)
    (hp : ∀ i, |p i| ≤ D) (hφ : |φ| ≤ 1)
    (hw : |w| ≤ 2 * ε) (hz : |z| ≤ 2 * ε) :
    f * (φ * w) + g * (φ * z) - ∑ i, (w * F i + z * G i) * p i ≤
      4 * ε * C * (1 + (d : ℝ) * D) := by
  have fO : f * (φ * w) ≤ 2 * ε * C := by
    calc
      _ ≤ |f * (φ * w)| := le_abs_self _
      _ = |f| * (|φ| * |w|) := by simp only [abs_mul]
      _ ≤ C * (1 * (2 * ε)) := by gcongr
      _ = _ := by ring
  have kJ : g * (φ * z) ≤ 2 * ε * C := by
    calc
      _ ≤ |g * (φ * z)| := le_abs_self _
      _ = |g| * (|φ| * |z|) := by simp only [abs_mul]
      _ ≤ C * (1 * (2 * ε)) := by gcongr
      _ = _ := by ring
  have hterm (i) : -((w * F i + z * G i) * p i) ≤ 4 * ε * C * D := by
    calc
      _ ≤ |(w * F i + z * G i) * p i| := neg_le_abs _
      _ = |w * F i + z * G i| * |p i| := abs_mul _ _
      _ ≤ (|w * F i| + |z * G i|) * |p i| :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
      _ = (|w| * |F i| + |z| * |G i|) * |p i| := by simp only [abs_mul]
      _ ≤ ((2 * ε) * C + (2 * ε) * C) * D := by
        gcongr
        · exact hF i
        · exact hG i
        · exact hp i
      _ = _ := by ring
  have hsum : -(∑ i, (w * F i + z * G i) * p i) ≤
      (d : ℝ) * (4 * ε * C * D) := by
    calc
      _ = ∑ i, -((w * F i + z * G i) * p i) := by
        rw [Finset.sum_neg_distrib]
      _ ≤ ∑ _i : Fin d, 4 * ε * C * D := Finset.sum_le_sum fun i _ => hterm i
      _ = _ := by simp
  nlinarith
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal BigOperators
namespace Poincare.Analysis.Elliptic.aXR
open Poincare.Analysis.Sobolev
open aOi bR5 dM7
open kB0 kBJ
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem nBO {L P C1 C2 C3 R Q : ℝ}
    (bVM : L ≤ P) (hid : -(P + C1 + C2 + C3) = R) :
    L ≤ |C1| + |C2| + |C3| + |R| + |Q| := by
  linarith [neg_le_abs C1, neg_le_abs C2, neg_le_abs C3, neg_le_abs R, abs_nonneg Q]
theorem nUk
    {Ω V : Set E} (B : apg d Ω) (hV : IsOpen V)
    {u f : E → ℝ} {p : Fin d → E → ℝ}
    (hu : MemLp u 2 volume) (hf : MemLp f 2 volume)
    (hp : ∀ i, MemLp (p i) 2 volume)
    (hw : ∀ i, Weak.aaK i (p i) u univ)
    (hF : ∀ j, MemLp (fun x => ∑ i : Fin d, B.a x i j * p i x) 2 volume)
    (heq : ∀ φ : E → ℝ, Qk ℝ (⊤ : ℕ∞) φ → Qg φ →
      tsupport φ ⊆ V →
      (∫ x in V, ∑ j : Fin d,
        (∑ i : Fin d, B.a x i j * p i x) *
          fderiv ℝ φ x (EuclideanSpace.single j 1)) = ∫ x in V, f x * φ x)
    {η : E → ℝ} (hη : Qk ℝ (⊤ : ℕ∞) η) (hηc : Qg η)
    (a1o : range η ⊆ Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (hDη : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' Ω'' : Set E} (hΩ' : IsOpen Ω') (e7u : closure Ω' ⊆ Ω)
    (eGf : Qi (closure Ω')) (giK : Ω' ⊆ V)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hthick : ∀ {h : ℝ}, |h| ≤ R₀ → Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (bbM : ∀ x ∈ Ω'', η x = 1) (fA0 : Jf Ω'') (k : Fin d) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      (B.lam / 2) * (∫ x in Ω'', ∑ i : Fin d, (oI k h (p i) x) ^ 2) ≤
        dkf B N eGf k *
          ((∫ x in Ω', ∑ i : Fin d, (p i x) ^ 2) +
            (∫ x in Ω', (u x) ^ 2) + (∫ x in Ω', (f x) ^ 2)) := by
  classical
  refine sax B hu
    (fun {_} _ => hf.restrict _) hp hη hηc a1o hN hDη hΩ' e7u
    eGf hthick bbM fA0 k ?_ ?_ ?_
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
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal ContDiff
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Sobolev.Euclidean
open Poincare.Analysis.Sobolev.aOi
open Poincare.Analysis.Sobolev.kBJ
namespace Poincare.Analysis.Elliptic
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem ad52
    (B : apg d univ)
    {V : Set E} (hV : IsOpen V) (hVc : Qi (closure V))
    {u f : E → ℝ} {p : Fin d → E → ℝ}
    (hu : MemLp u 2 volume) (hf : MemLp f 2 volume)
    (hp : ∀ i, MemLp (p i) 2 volume)
    (hw : ∀ i, aaK i (p i) u univ)
    (hF : ∀ j, MemLp (fun x => ∑ i, B.a x i j * p i x) 2 volume)
    (heq : ∀ φ : E → ℝ, Qk ℝ ∞ φ → Qg φ → tsupport φ ⊆ V →
      (∫ x in V, ∑ j, (∑ i, B.a x i j * p i x) *
        fderiv ℝ φ x (EuclideanSpace.single j 1)) = ∫ x in V, f x * φ x)
    {x : E} (hx : x ∈ V) :
    ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ ac4 2 2 u W := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV x hx
  have hr : 0 < ε / 2 := by positivity
  have hKV : closedBall x (ε / 2) ⊆ V :=
    (closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hball
  obtain ⟨η, hη, hηc, a1o, bbM, hηV, N, hN, hDη⟩ :=
    apg.jhJ
      (isCompact_closedBall x (ε / 2)) hV hKV
  obtain ⟨R, hR, hRV⟩ := hηc.isCompact.exists_cthickening_subset_open hV hηV
  have hWc : Qi (closure (ball x (ε / 2))) := by
    rw [closure_ball x hr.ne']
    exact isCompact_closedBall _ _
  refine ⟨ball x (ε / 2), isOpen_ball, mem_ball_self hr,
    ball_subset_closedBall.trans hKV, ?_⟩
  apply ad53 isOpen_ball hWc hu hp hw hR
  intro k
  obtain ⟨C, _, hC⟩ := ad54 B hV hu hf hp hw hF heq
    hη hηc a1o hN hDη hV (subset_univ _) hVc (Subset.rfl) hR
    (fun {h} hh => (Metric.cthickening_mono hh _).trans hRV)
    (fun y hy => bbM y (ball_subset_closedBall hy)) measurableSet_ball k
  refine ⟨(C * ((∫ y in V, ∑ i, p i y ^ 2) +
    (∫ y in V, u y ^ 2) + (∫ y in V, f y ^ 2))) / (B.lam / 2), ?_⟩
  intro h hh hle
  exact (le_div_iff₀ (div_pos B.cOD (by norm_num))).mpr (by
    simpa only [mul_comm] using hC hh hle)
theorem ad55
    {O : Set E} (hO : IsOpen O) (A : E → Matrix (Fin d) (Fin d) ℝ)
    (u f : E → ℝ) (p : Fin d → E → ℝ)
    (hA : ∀ i j, Qh ℝ ∞ (fun x => A x i j) O)
    (hpos : ∀ x ∈ O, (A x).PosDef)
    (hu : ∀ K, Qi K → K ⊆ O → MemLp u 2 (volume.restrict K))
    (hp : ∀ i K, Qi K → K ⊆ O → MemLp (p i) 2 (volume.restrict K))
    (hf : ∀ K, Qi K → K ⊆ O → MemLp f 2 (volume.restrict K))
    (hpartial : ∀ i φ, Qk ℝ ∞ φ → Qg φ → tsupport φ ⊆ O →
      (∫ x in O, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        -(∫ x in O, p i x * φ x))
    (heq : ∀ φ, Qk ℝ ∞ φ → Qg φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i, ∑ j, A x i j * p j x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, f x * φ x)
    {x : E} (hx : x ∈ O) :
    ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ W ⊆ O ∧ ac4 2 2 u W := by
  obtain ⟨V, B, u₀, p₀, hV, hxV, hVc, hVO, _, cyu, _, _, _, hu₀, hp₀,
    hw₀, hF, hfV, d3H⟩ :=
    ad56 hO A u f p hA hpos hu hp hf hpartial heq hx
  let f₀ := V.indicator f
  have hf₀ : MemLp f₀ 2 volume :=
    (memLp_indicator_iff_restrict hV.measurableSet).mpr hfV
  have hF' (j : Fin d) : MemLp (fun y => ∑ i, B.a y i j * p₀ i y) 2 volume := by
    simpa only [B.symm] using hF j
  have heq' : ∀ φ : E → ℝ, Qk ℝ ∞ φ → Qg φ → tsupport φ ⊆ V →
      (∫ y in V, ∑ j, (∑ i, B.a y i j * p₀ i y) *
        fderiv ℝ φ y (EuclideanSpace.single j 1)) = ∫ y in V, f₀ y * φ y := by
    intro φ hφ hφc hφV
    calc
      _ = ∫ y in V, f y * φ y := by
        simpa only [B.symm] using d3H φ hφ hφc hφV
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
        simp [f₀, hy]
  obtain ⟨W, hW, hxW, hWV, huW⟩ := ad52 B
    hV hVc hu₀ hf₀ hp₀ hw₀ hF' heq' hxV
  refine ⟨W, hW, hxW, hWV.trans (subset_closure.trans hVO), ?_⟩
  apply (bu0 (by norm_num : (1 : ℝ≥0∞) ≤ 2) hW (u := u₀) (v := u) ?_).mp huW
  filter_upwards [ae_restrict_mem hW.measurableSet] with y hy
  exact cyu (hWV hy)
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
namespace Poincare.ODE.aOT
open Set Metric Function
open scoped ContDiff NNReal
theorem aeJC
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [Qf E] [Qp 𝕜 E]
    [Qf F] [Qp 𝕜 F]
    {f : E → F} {S : Set E}
    (h : ∀ k : ℕ, Qh 𝕜 (k : ℕ∞) f S) :
    Qh 𝕜 (∞ : WithTop ℕ∞) f S :=
  contDiffOn_infty.mpr h
section aeJD
variable {E : Type*} [Qf E] [Qp ℝ E] [Qy E]
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {Φ : E × ℝ → E}
omit [Qy E] in
private theorem aeJE
    {n : ℕ} {T : ℝ} {ρ : ℝ≥0}
    (kDZ : Qh ℝ ((n : ℕ∞) + 1) (uncurry f) (univ : Set (ℝ × E)))
    (aeJF : Qh ℝ (n : ℕ∞) Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T))) :
    Qh ℝ (n : ℕ∞)
      (fun q : E × ℝ => fderiv ℝ (f q.2) (Φ q))
      ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  set pfD : ℝ × E → (E →L[ℝ] E) := fun p => fderiv ℝ (f p.1) p.2
  set iM : E × ℝ → ℝ × E := fun q => (q.2, Φ q)
  set U := (ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)
  suffices h : Qh ℝ (n : ℕ∞) (pfD ∘ iM) U by exact h.congr (fun _ _ => rfl)
  have hpfd : Qh ℝ (n : ℕ∞) pfD (univ : Set (ℝ × E)) :=
    aeJH kDZ
  have hiM : Qh ℝ (n : ℕ∞) iM U :=
    (contDiff_snd.contDiffOn : Qh ℝ (n : ℕ∞) Prod.snd U).prodMk aeJF
  exact hpfd.comp hiM (fun _ _ => mem_univ _)
end aeJD
section aeJI
variable {E : Type*} [Qf E] [Qp ℝ E] [Qy E]
  [FiniteDimensional ℝ E]
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
theorem bZm.aeFM
    (hΦ : bZm f t₀ x₀ r tmin tmax Φ)
    (hf_top : Qk ℝ ∞ (uncurry f))
    {bsh aH6 T M : ℝ} (hT : 0 < T) (d14 : T < aH6)
      (el9 : aH6 < bsh) (hM : 0 ≤ M)
      (cqy : M * aH6 < 1)
      (hsub : Icc (t₀ - bsh) (t₀ + bsh) ⊆ Icc tmin tmax)
    {cxN bEr ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
      (c6N : (ρ : ℝ) < (bEr : ℝ))
      (djb : (bEr : ℝ) < (cxN : ℝ))
      (djc : (bEr : ℝ) + (r' : ℝ) ≤ (r : ℝ))
      (d15 : (cxN : ℝ) ≤ (r : ℝ))
    (aEJ : ∀ x ∈ closedBall x₀ (cxN : ℝ),
       ∀ τ ∈ Icc (t₀ - bsh) (t₀ + bsh),
       ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M) :
    Qh ℝ ∞ Φ
      ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  apply aeJC
  intro n
  set U := (ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)
  have emc : ∀ k : ℕ, Qh ℝ (k : ℕ∞) (uncurry f) (univ : Set (ℝ × E)) :=
    fun k => (hf_top.contDiffOn : Qh ℝ ∞ (uncurry f) univ).of_le
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  have bl0 : ContDiffOn ℝ 1 (uncurry f) (univ : Set (ℝ × E)) := by simpa using emc 1
  have nIr : Qh ℝ 1 Φ U :=
    sh9 hΦ bl0 hT d14 el9 hM cqy hsub hr'
      c6N djb djc d15 aEJ
  have cNJ : 0 < aH6 := lt_trans hT d14
  have fBu : Icc (t₀ - aH6) (t₀ + aH6) ⊆ Icc (t₀ - bsh) (t₀ + bsh) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have ema : Icc (t₀ - aH6) (t₀ + aH6) ⊆ Icc tmin tmax := fBu.trans hsub
  have dwB : ∀ x ∈ closedBall x₀ (bEr : ℝ),
      ∀ τ ∈ Icc (t₀ - aH6) (t₀ + aH6), ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M :=
    fun x hx τ hτ =>
      aEJ x (closedBall_subset_closedBall (le_of_lt djb) hx) τ (fBu hτ)
  have hab : t₀ - T < t₀ + T := by linarith
  have nIs : t₀ ∈ Ioo (t₀ - T) (t₀ + T) := ⟨by linarith, by linarith⟩
  induction n with
  | zero => exact nIr.of_le (by decide)
  | succ n ih =>
    have kD0 : Qh ℝ ((n : ℕ∞) + 1) (uncurry f) (univ : Set (ℝ × E)) := by
      simpa using emc (n + 1)
    have siM : Qh ℝ (n : ℕ∞) (fun q : E × ℝ => fderiv ℝ (f q.2) (Φ q)) U :=
      aeJE kD0 ih
    set A : E → ℝ → (E →L[ℝ] E) := fun x t => fderiv ℝ (f t) (Φ ⟨x, t⟩)
    have aeJJ : ∀ δ : E, Qh ℝ (n : ℕ∞)
        (uncurry (ayJ A (t₀ - T) (t₀ + T) t₀ (fun _ => δ)))
        (ball x₀ (ρ : ℝ) ×ˢ Ioo (t₀ - T) (t₀ + T)) :=
      fun δ => shf nIs isOpen_ball n
        (siM : Qh ℝ (n : ℕ∞) (uncurry A) _)
        (contDiffOn_const : Qh ℝ (n : ℕ∞) (fun (_ : E) => δ) (ball x₀ (ρ : ℝ)))
    set Lsp : E × ℝ → E →L[ℝ] E :=
      fun q => (fderiv ℝ Φ q).comp (ContinuousLinearMap.inl ℝ E ℝ)
    have aeJK : ∀ q ∈ U, fderiv ℝ Φ q = (Lsp q).coprod (emd f Φ q) := by
      intro ⟨x, t⟩ ⟨hx, ht⟩
      have hx' : dist x x₀ < ↑ρ := mem_ball.mp hx
      have dLF : x ∈ closedBall x₀ (bEr : ℝ) :=
        mem_closedBall.mpr (le_of_lt (lt_trans hx' c6N))
      have kD1 : t ∈ Ioo (t₀ - aH6) (t₀ + aH6) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hfd := jcj hΦ bl0 cNJ hM cqy ema
        hr' djc dwB dLF kD1
      rw [hfd.fderiv]
      change (cFM cNJ hM cqy _ _ _).coprod
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (f t (Φ (x, t))))
        = (Lsp (x, t)).coprod (emd f Φ (x, t))
      congr 1
      · change _ = (fderiv ℝ Φ (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)
        rw [hfd.fderiv]
        exact (ContinuousLinearMap.coprod_comp_inl _ _).symm
    have aeJL : Qh ℝ (n : ℕ∞) Lsp U := by
      rw [contDiffOn_clm_apply]
      intro δ
      refine (aeJJ δ).congr (fun q hq => ?_)
      obtain ⟨e7N, nIt⟩ := hq
      have hx' : dist q.1 x₀ < ↑ρ := mem_ball.mp e7N
      have dLF : q.1 ∈ closedBall x₀ (bEr : ℝ) :=
        mem_closedBall.mpr (le_of_lt (lt_trans hx' c6N))
      have kD1 : q.2 ∈ Ioo (t₀ - aH6) (t₀ + aH6) :=
        ⟨by linarith [nIt.1], by linarith [nIt.2]⟩
      have aeJM := hΦ.nHJ (x₁ := q.1) (r' := r') (by
        rw [mem_closedBall] at dLF; linarith)
      have gjt := ((aeJM.fBl bl0 q.1
        (mem_closedBall_self (by exact_mod_cast (le_of_lt hr')))).mono ema)
      have nIu := fun τ hτ => dwB q.1 dLF τ hτ
      have eGr : q.2 ∈ Icc (t₀ - aH6) (t₀ + aH6) := Ioo_subset_Icc_self kD1
      have hfd := jcj hΦ bl0 cNJ hM cqy ema
        hr' djc dwB dLF kD1
      have aeJN : Lsp q =
          cFM cNJ hM cqy gjt nIu eGr := by
        change (fderiv ℝ Φ q).comp (ContinuousLinearMap.inl ℝ E ℝ) = _
        conv_lhs => rw [show q = (q.1, q.2) from Prod.mk.eta.symm]
        rw [hfd.fderiv]
        exact ContinuousLinearMap.coprod_comp_inl _ _
      have aeJO := jco cNJ hM cqy gjt nIu
        eGr δ
      have siN := e7P cNJ hM cqy gjt nIu δ
      have aeJP : Qo (A q.1) (Ioo (t₀ - T) (t₀ + T)) :=
        gjt.mono (fun s hs => Ioo_subset_Icc_self
          (⟨by linarith [hs.1], by linarith [hs.2]⟩ : s ∈ Ioo (t₀ - aH6) (t₀ + aH6)))
      have aeJQ : Qo (uncurry A)
          (ball x₀ (ρ : ℝ) ×ˢ Ioo (t₀ - T) (t₀ + T)) := siM.continuousOn
      have h_exists : g4c A (t₀ - T) (t₀ + T) t₀ (fun _ => δ) q.1 :=
        nGc nIs aeJQ
          (mem_ball.mpr hx')
      have h_uniq := fa9 (G := E) nIs aeJP
        (fun s hs => by
          have siO : s ∈ Ioo (t₀ - aH6) (t₀ + aH6) :=
            ⟨by linarith [hs.1], by linarith [hs.2]⟩
          exact (siN.2 s (Ioo_subset_Icc_self siO)).hasDerivAt (Icc_mem_nhds_iff.mpr siO))
        (fun s hs => nGd A (t₀ - T) (t₀ + T) t₀
          (fun _ => δ) h_exists hs)
        (by rw [siN.1, epp])
      simp only [aeJN, aeJO, uncurry]
      have h_eq := h_uniq nIt
      dsimp at h_eq
      exact h_eq
    exact aeJR hΦ hT d14 el9 hM cqy hsub
      hr' c6N djb djc d15 aEJ
      (by simpa using emc (n + 1)) ih aeJL aeJK
end aeJI
end Poincare.ODE.aOT
end
end
section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology SchwartzMap ENNReal
noncomputable section
universe u
namespace PoincareMT.aUD.a6P
open aw8 bIl c1L
  fjf
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Ql M] [Qs M]
local notation "E" => EuclideanSpace ℝ (Fin n)
variable (d : a6P (n := n) (M := M))
theorem nzg (p : M) {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {K : Set M}
    (hK : Qi K) (hKs : K ⊆ (chartAt E p).source)
    (hfzero : ∀ x ∉ K, f x = 0) :
    (∫ x, f x ∂d.measure) = ∫ z, d.bBG p z * bse (n := n) p f z := by
  let e : Jc M E := chartAt E p
  have hq : Qm (bse (n := n) p f) :=
    (gh7 p hf hK hKs hfzero).continuous
  have hρ : AEMeasurable (fun z => ENNReal.ofReal (d.bBG p z))
      (volume.restrict e.target) :=
    ((d.i9l p).continuousOn.aemeasurable e.open_target.measurableSet).ennreal_ofReal
  calc
    _ = ∫ x in e.source, f x ∂d.measure :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => hfzero x (fun hxK => hx (hKs hxK)))).symm
    _ = ∫ x in e.source, bse p f (cuu e x) ∂d.measure := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem e.open_source.measurableSet] with x hx
      rw [fRZ e hx, cI1 p f (e.map_source hx), e.left_inv hx]
    _ = ∫ z, bse p f z ∂((d.measure.restrict e.source).map (cuu e)) :=
      (integral_map_of_stronglyMeasurable (dSP e) hq.stronglyMeasurable).symm
    _ = ∫ z in e.target, d.bBG p z * bse p f z := by
      rw [d.ad0O p,
        integral_withDensity_eq_integral_toReal_smul₀ hρ
          (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
      simp only [ENNReal.toReal_ofReal (d.ad0N p _), smul_eq_mul]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [elo p f hz, mul_zero])
theorem ad0P (p : M) (V : akQ (n := n) (M := M))
    {η θ : E → ℝ} {z : E} (h : η =ᶠ[𝓝 z] θ) :
    d.d1E p V η z = d.d1E p V θ z := by
  unfold d1E gh1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun L : E →L[ℝ] ℝ => L ((PiLp.basisFun 2 ℝ (Fin n)) i))
    ((h.mul (EventuallyEq.rfl (f := fun y => d.bBG p y * af5 p V y i))).fderiv_eq)
theorem ad0Q (p : M) (V : akQ (n := n) (M := M))
    {η : E → ℝ} {z : E} (hz : z ∉ tsupport η) : d.d1E p V η z = 0 := by
  unfold d1E gh1
  have hsum : (∑ i : Fin n, fderiv ℝ
      (fun y => η y * (d.bBG p y * af5 p V y i)) z
        ((PiLp.basisFun 2 ℝ (Fin n)) i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hsub : tsupport (fun y => η y * (d.bBG p y * af5 p V y i)) ⊆
        tsupport η := tsupport_mul_subset_left
    rw [fderiv_of_notMem_tsupport ℝ (fun hs => hz (hsub hs)), ContinuousLinearMap.zero_apply]
  rw [hsum, mul_zero]
theorem ad0R (V : akQ (n := n) (M := M))
    {f : M → ℝ} {x : M} (hx : x ∉ tsupport f) : ae1 V f x = 0 := by
  have hzero : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hx
  unfold ae1
  rw [hzero.mfderiv_eq, mfderiv_const, ContinuousLinearMap.zero_apply]
variable [CompactSpace M]
def gib (i : d.centers) {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) : 𝓢(E, ℝ) :=
  (gh3 i.val (f := fun x => d.weight i x * f x)
    (d.bI7 i) (d.cR6 i)
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])).toSchwartzMap
      (gh7 i.val ((d.b1L i).mul hf) (d.bI7 i)
        (d.cR6 i)
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]))
@[simp] theorem ad0S (i : d.centers) {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (z : E) :
    d.gib i hf z = bse i.val (fun x => d.weight i x * f x) z := rfl
theorem r8H (i : d.centers) {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    tsupport (d.gib i hf) ⊆ (d.chart i).target :=
  (fjg i.val (f := fun x => d.weight i x * f x)
    (d.bI7 i) (d.cR6 i)
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])).trans
      (by rintro _ ⟨x, hx, rfl⟩; exact (d.chart i).map_source (d.cR6 i hx))
theorem ad0T (i : d.centers) {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) : Qg (d.gib i hf) :=
  gh3 i.val (f := fun x => d.weight i x * f x)
    (d.bI7 i) (d.cR6 i)
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
def cXC (i : d.centers) (V : akQ (n := n) (M := M))
    (f : M → ℝ) (x : M) : ℝ :=
  -ae1 V (fun y => d.weight i y * f y) x -
    (d.weight i x * d.fAJ i.val V (d.chart i x)) * f x
theorem r8I (i : d.centers) (V : akQ (n := n) (M := M))
    {f : M → ℝ} (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (d.cXC i V f) :=
  (bPK ((d.b1L i).mul hf) V).neg.sub
    ((d.ad0p i V).mul hf)
theorem ad0U (i : d.centers)
    (V : akQ (n := n) (M := M)) (f : M → ℝ) {x : M}
    (hx : x ∉ tsupport (d.weight i)) : d.cXC i V f x = 0 := by
  have ad7 : x ∉ tsupport (fun y => d.weight i y * f y) :=
    fun hs => hx (tsupport_mul_subset_left hs)
  unfold cXC
  rw [ad0R V ad7,
    image_eq_zero_of_notMem_tsupport hx]
  ring
theorem ad0V (i : d.centers)
    (V : akQ (n := n) (M := M)) {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {z : E}
    (hz : z ∈ (d.chart i).target) :
    d.d1E i.val V (d.gib i hf) z =
      d.cXC i V f ((d.chart i).symm z) := by
  change d.d1E i.val V
    (bse i.val (fun x => d.weight i x * f x)) z = _
  rw [d.ad0P i.val V
    (nzM i.val (fun x => d.weight i x * f x) hz)]
  have hwf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => d.weight i x * f x) :=
    (d.b1L i).mul hf
  rw [d.ad0q i.val V hwf hz]
  unfold cXC
  rw [(d.chart i).right_inv hz]
  dsimp only [a6P.chart]
  ring
theorem ad0W (i : d.centers)
    (V : akQ (n := n) (M := M)) {f η : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hη : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ η) :
    (∫ x, d.weight i x * ae1 V f x * η x ∂d.measure) =
      ∫ x, f x * d.cXC i V η x ∂d.measure := by
  let e : Jc M E := d.chart i
  have hleft : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => d.weight i x * ae1 V f x * η x) :=
    ((d.b1L i).mul (bPK hf V)).mul hη
  have hright : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => f x * d.cXC i V η x) :=
    hf.mul (d.r8I i V hη)
  have ad0X : ∀ x ∉ tsupport (d.weight i),
      d.weight i x * ae1 V f x * η x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have ad0Y : ∀ x ∉ tsupport (d.weight i),
      f x * d.cXC i V η x = 0 := by
    intro x hx
    rw [d.ad0U i V η hx, mul_zero]
  calc
    _ = ∫ z, d.bBG i.val z *
        bse i.val (fun x => d.weight i x * ae1 V f x * η x) z :=
      d.nzg i.val hleft (d.bI7 i)
        (d.cR6 i) ad0X
    _ = ∫ z, d.bBG i.val z * ae1 V f (e.symm z) *
        d.gib i hη z := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      dsimp only
      rw [d.ad0S]
      by_cases hz : z ∈ e.target
      · rw [cI1 i.val _ hz, cI1 i.val _ hz]
        change d.bBG i.val z *
          (d.weight i (e.symm z) * ae1 V f (e.symm z) * η (e.symm z)) =
          d.bBG i.val z * ae1 V f (e.symm z) *
            (d.weight i (e.symm z) * η (e.symm z))
        ring
      · rw [elo i.val _ hz, elo i.val _ hz,
          mul_zero, mul_zero]
    _ = ∫ z, d.bBG i.val z * f (e.symm z) *
        d.d1E i.val V (d.gib i hη) z :=
      d.ad0r i.val V (d.gib i hη)
        (d.ad0T i hη) (d.r8H i hη) hf
    _ = ∫ z, d.bBG i.val z *
        bse i.val (fun x => f x * d.cXC i V η x) z := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      dsimp only
      by_cases hz : z ∈ e.target
      · rw [d.ad0V i V hη hz, cI1 i.val _ hz]
        change d.bBG i.val z * f (e.symm z) * d.cXC i V η (e.symm z) =
          d.bBG i.val z * (f (e.symm z) * d.cXC i V η (e.symm z))
        ring
      · rw [d.ad0Q i.val V
          (fun hs => hz (d.r8H i hη hs)),
          elo i.val _ hz, mul_zero, mul_zero]
    _ = _ := (d.nzg i.val hright (d.bI7 i)
      (d.cR6 i) ad0Y).symm
theorem ad0Z (V : akQ (n := n) (M := M)) (x : M) :
    (∑ i : d.centers, ae1 V (d.weight i) x) = 0 := by
  classical
  have hsum : (fun y => ∑ i : d.centers, d.weight i y) = fun _ => (1 : ℝ) :=
    funext d.weight_sum
  calc
    _ = ae1 V (fun y => ∑ i : d.centers, d.weight i y) x :=
      (o8j Finset.univ V
        (fun i : d.centers => (d.weight i : M → ℝ)) (fun i _ => d.b1L i) x).symm
    _ = 0 := by rw [hsum]; simp only [ae1, mfderiv_const, ContinuousLinearMap.zero_apply]
theorem ad00 (V : akQ (n := n) (M := M)) {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    (∑ i : d.centers, d.cXC i V f x) = d.dcf V f x := by
  classical
  have hpoint (i : d.centers) : d.cXC i V f x =
      -(d.weight i x * ae1 V f x) -
        f x * ae1 V (d.weight i) x -
        (d.weight i x * d.fAJ i.val V (d.chart i x)) * f x := by
    unfold cXC
    rw [d9U V ((d.b1L i).mdifferentiable (by simp) x)
      (hf.mdifferentiable (by simp) x)]
    ring
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    d.weight_sum, d.ad0Z]
  simp only [one_mul, mul_zero, sub_zero, dcf, d9V]
theorem ad01 (V : akQ (n := n) (M := M))
    {f η : M → ℝ} (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hη : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ η) :
    (∫ x, ae1 V f x * η x ∂d.measure) =
      ∫ x, f x * d.dcf V η x ∂d.measure := by
  classical
  have hleft (i : d.centers) : Integrable
      (fun x => d.weight i x * ae1 V f x * η x) d.measure :=
    (((d.weight i).continuous.mul (bPK hf V).continuous).mul
      hη.continuous).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hright (i : d.centers) : Integrable
      (fun x => f x * d.cXC i V η x) d.measure :=
    (hf.continuous.mul (d.r8I i V hη).continuous).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  calc
    _ = ∫ x, ∑ i : d.centers, d.weight i x * ae1 V f x * η x ∂d.measure := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      dsimp only
      rw [← Finset.sum_mul, ← Finset.sum_mul, d.weight_sum, one_mul]
    _ = ∑ i : d.centers,
        ∫ x, d.weight i x * ae1 V f x * η x ∂d.measure :=
      integral_finsetSum Finset.univ (fun i _ => hleft i)
    _ = ∑ i : d.centers, ∫ x, f x * d.cXC i V η x ∂d.measure :=
      Finset.sum_congr rfl (fun i _ => d.ad0W i V hf hη)
    _ = ∫ x, ∑ i : d.centers, f x * d.cXC i V η x ∂d.measure :=
      (integral_finsetSum Finset.univ (fun i _ => hright i)).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      dsimp only
      rw [← Finset.mul_sum, d.ad00 V hη]
end PoincareMT.aUD.a6P
end
end
section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace PoincareMT.jtN
open bOV b99 r7c
variable {n : ℕ} {ε : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
def kAO (K : Set E) (hε : 0 < ε) : C(K, ahl n) :=
  ⟨fun x => ny3 hε x, (r7d hε).comp continuous_subtype_val⟩
def gh0 {K : Set E} (hK : Qi K) (hε : 0 < ε) :
    ahl n →L[ℝ] ahl n := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact (kAP hK).comp
    (g29.i9f (kAO K hε))
theorem adWD {K : Set E} (hK : Qi K) (hε : 0 < ε) :
    IsCompactOperator (gh0 hK hε) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact adWE hK (kAO K hε)
theorem adWF {K : Set E} (hK : Qi K) (hε : 0 < ε)
    (F : ahl n) :
    gh0 hK hε F =ᵐ[volume] K.indicator (aW5 hε F) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  change dwc hK (g29.dwd (kAO K hε) F)
    =ᵐ[volume] _
  filter_upwards [r7e hK
    (g29.dwd (kAO K hε) F)] with x hx
  rw [hx]
  by_cases hxK : x ∈ K
  · rw [kAQ K _ hxK, indicator_of_mem hxK]
    rfl
  · rw [kAR K _ hxK, indicator_of_notMem hxK]
theorem adWG {K : Set E} (hK : Qi K) (hε : 0 < ε)
    {f : E → ℝ} (hf : Qk ℝ 1 f) (aCX : MemLp f 2 volume)
    (jU : ∀ i : Fin n,
      MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2 volume)
    (hsupport : ∀ x ∉ K, f x = 0) :
    ‖gh0 hK hε (aCX.toLp f) - aCX.toLp f‖ ^ 2 ≤
      ε ^ 2 * aIA f := by
  calc
    _ = ∫ x, ((gh0 hK hε (aCX.toLp f) - aCX.toLp f) x) ^ 2 :=
      fJE _
    _ ≤ ∫ x, (aW5 hε (aCX.toLp f) x - f x) ^ 2 := by
      apply integral_mono_ae (Lp.memLp _).integrable_sq
        (r7f hε hf aCX jU)
      filter_upwards [Lp.coeFn_sub (gh0 hK hε (aCX.toLp f)) (aCX.toLp f),
        adWF hK hε (aCX.toLp f), aCX.coeFn_toLp] with x hsub hA hfx
      rw [hsub, Pi.sub_apply, hA, hfx]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hsupport x hx, sub_self, zero_pow (by norm_num)]
        exact sq_nonneg _
    _ ≤ _ := adWH hε hf aCX jU
theorem adWI {K : Set E} (hK : Qi K) (hε : 0 < ε)
    {f : E → ℝ} (hf : Qk ℝ 1 f) (aCX : MemLp f 2 volume)
    (jU : ∀ i : Fin n,
      MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2 volume)
    (hsupport : ∀ x ∉ K, f x = 0) {D : ℝ} (hD : 0 ≤ D)
    (zQ : aIA f ≤ D ^ 2) :
    ‖gh0 hK hε (aCX.toLp f) - aCX.toLp f‖ ≤ ε * D := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε.le hD)).mp
  calc
    _ ≤ ε ^ 2 * aIA f :=
      adWG hK hε hf aCX jU hsupport
    _ ≤ ε ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_left zQ (sq_nonneg ε)
    _ = _ := (mul_pow ε D 2).symm
theorem adWJ {H : Type*}
    [Qf H] [Qp ℝ H] {S : Set H} {R : ℝ}
    (hR : ∀ u ∈ S, ‖u‖ ≤ R)
    (akM : ∀ δ > 0, ∃ A : H →L[ℝ] H,
      IsCompactOperator A ∧ ∀ u ∈ S, ‖A u - u‖ < δ) :
    TotallyBounded S := by
  apply Metric.totallyBounded_iff.mpr
  intro δ hδ
  obtain ⟨A, hA, zL⟩ := akM (δ / 2) (half_pos hδ)
  have hc : Qi (closure (A '' Metric.closedBall (0 : H) R)) :=
    hA.isCompact_closure_image_closedBall (f := A.toLinearMap) R
  obtain ⟨C, emO, hC⟩ := Metric.totallyBounded_iff.mp hc.totallyBounded
    (δ / 2) (half_pos hδ)
  refine ⟨C, emO, ?_⟩
  intro u hu
  have hAu : A u ∈ closure (A '' Metric.closedBall (0 : H) R) :=
    subset_closure ⟨u, by simpa only [Metric.mem_closedBall, dist_zero_right] using hR u hu, rfl⟩
  obtain ⟨c, hAc⟩ := mem_iUnion.mp (hC hAu)
  obtain ⟨hcC, hAc⟩ := mem_iUnion.mp hAc
  apply mem_iUnion.mpr
  refine ⟨c, mem_iUnion.mpr ⟨hcC, ?_⟩⟩
  rw [Metric.mem_ball] at hAc ⊢
  have hua : dist u (A u) < δ / 2 := by
    rw [dist_comm, dist_eq_norm]
    exact zL u hu
  exact (dist_triangle u (A u) c).trans_lt (by linarith)
theorem ori {K : Set E} (hK : Qi K)
    {S : Set (ahl n)} {R D : ℝ} (hD : 0 ≤ D)
    (hR : ∀ u ∈ S, ‖u‖ ≤ R)
    (hS : ∀ u ∈ S, ∃ f : E → ℝ, ∃ hf : Qk ℝ 1 f,
      ∃ aCX : MemLp f 2 volume,
      (∀ i : Fin n, MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2 volume) ∧
      (∀ x ∉ K, f x = 0) ∧ u = aCX.toLp f ∧ aIA f ≤ D ^ 2) :
    TotallyBounded S := by
  apply adWJ hR
  intro δ hδ
  let ε : ℝ := δ / (D + 1)
  have hε : 0 < ε := div_pos hδ (by linarith)
  refine ⟨gh0 hK hε, adWD hK hε, ?_⟩
  intro u hu
  obtain ⟨f, hf, aCX, jU, hsupp, rfl, zQ⟩ := hS u hu
  apply (adWI hK hε hf aCX jU hsupp hD zQ).trans_lt
  have heq : ε * (D + 1) = δ := div_mul_cancel₀ δ (by linarith : D + 1 ≠ 0)
  nlinarith
section adWK
variable {V H : Type*} [Qf V] [Qf H]
theorem adWL (p : V → H) (hp : Qm p)
    {S : Set V} {x : V} (hx : x ∈ closure S) {R : ℝ} (hxR : ‖x‖ ≤ R) :
    p x ∈ closure (p '' (S ∩ Metric.ball 0 (R + 1))) := by
  have hxb : x ∈ Metric.ball 0 (R + 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hxi : x ∈ closure (S ∩ Metric.ball 0 (R + 1)) :=
    Metric.isOpen_ball.closure_inter ⟨hx, hxb⟩
  exact image_closure_subset_closure_image hp ⟨x, hxi, rfl⟩
theorem orj (p : V → H) (hp : Qm p)
    {S : Set V} {R : ℝ}
    (hS : TotallyBounded (p '' (S ∩ Metric.ball 0 (R + 1)))) :
    TotallyBounded (p '' (closure S ∩ Metric.closedBall 0 R)) := by
  apply hS.closure.subset
  rintro _ ⟨x, ⟨hx, hxR⟩, rfl⟩
  exact adWL p hp hx
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hxR)
end adWK
end PoincareMT.jtN
end
end
section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace PoincareMT.amv
variable {iota : Type*} {T r : ℝ} {K : NNReal}
theorem ohR
    (R : aiB iota T → aiB iota T)
    (hr : 0 ≤ r) (hK : K < 1)
    (hzero : ‖R 0‖ ≤ (1 - (K : ℝ)) * r)
    (zO : ∀ F G : aiB iota T, ‖F‖ ≤ r → ‖G‖ ≤ r →
      ‖R F - R G‖ ≤ (K : ℝ) * ‖F - G‖) :
    ∃ F : aiB iota T, ‖F‖ ≤ r ∧ R F = F ∧
      Tendsto (fun m : ℕ => R^[m] 0) atTop (𝓝 F) ∧
      ∀ m : ℕ, edist (R^[m] 0) F ≤
        edist 0 (R 0) * (K : ℝ≥0∞) ^ m / (1 - K) := by
  have hmaps : MapsTo R (Metric.closedBall 0 r) (Metric.closedBall 0 r) := by
    intro F hF
    have hFn : ‖F‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hF
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖R F‖ = ‖R F - R 0 + R 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖R F - R 0‖ + ‖R 0‖ := norm_add_le _ _
      _ ≤ (K : ℝ) * ‖F‖ + (1 - (K : ℝ)) * r := by
        apply add_le_add _ hzero
        simpa only [sub_zero] using zO F 0 hFn (by simpa only [norm_zero] using hr)
      _ ≤ (K : ℝ) * r + (1 - (K : ℝ)) * r :=
        add_le_add (mul_le_mul_of_nonneg_left hFn K.coe_nonneg) le_rfl
      _ = r := by ring
  have ate : ContractingWith K
      (hmaps.restrict R (Metric.closedBall 0 r) (Metric.closedBall 0 r)) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul ?_⟩
    intro F G
    change dist (R (F : aiB iota T)) (R (G : aiB iota T)) ≤
      (K : ℝ) * dist (F : aiB iota T) (G : aiB iota T)
    rw [dist_eq_norm, dist_eq_norm]
    apply zO
    · simpa only [Metric.mem_closedBall, dist_zero_right] using F.property
    · simpa only [Metric.mem_closedBall, dist_zero_right] using G.property
  obtain ⟨F, hF, hfix, hiter, yJ⟩ :=
    PoincareMT.adYp 0 hr R hmaps ate
  exact ⟨F, by simpa only [Metric.mem_closedBall, dist_zero_right] using hF,
    hfix, hiter, yJ⟩
def gia (s : Finset iota) : State iota →L[ℝ] State iota := by
  classical
  exact multiplier (fun i => if i ∈ s then 1 else 0) 1 zero_le_one
    (fun i => by split <;> norm_num)
@[simp] theorem adZ1 (s : Finset iota) (u : State iota) (i : iota) :
    gia s u i = if i ∈ s then u i else 0 := by
  classical
  change (if i ∈ s then (1 : ℝ) else 0) * u i = _
  split <;> simp_all only [one_mul, zero_mul]
@[simp] theorem adZ2 (s : Finset iota) (u : State iota) :
    gia s (gia s u) = gia s u := by
  classical
  apply lp.ext
  funext i
  simp only [adZ1]
  split <;> rfl
def i9w (s : Finset iota) : aiB iota T →L[ℝ] aiB iota T :=
  (gia s).compLpL 2 (aeL T)
theorem r8n (s : Finset iota) (F : aiB iota T) :
    i9w s F =ᵐ[aeL T] fun t => gia s (F t) :=
  (gia s).coeFn_compLpL F
@[simp] theorem afFM (s : Finset iota) (F : aiB iota T) :
    i9w s (i9w s F) = i9w s F := by
  apply Lp.ext
  filter_upwards [r8n s (i9w s F), r8n s F]
    with t ht hF
  rw [ht, hF, adZ2]
end PoincareMT.amv
end
end
section
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
namespace PoincareMT.amv
variable {iota : Type*} [Countable iota] {T : ℝ}
def cPT (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : aiB iota T :=
  (kA6 hT (Lp.memLp F) lambda).toLp (aD0 lambda F)
theorem ofd (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : cPT hT lambda F =ᵐ[aeL T] aD0 lambda F :=
  (kA6 hT (Lp.memLp F) lambda).coeFn_toLp
theorem adZ9 (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F G : aiB iota T) :
    cPT hT lambda (F + G) = cPT hT lambda F + cPT hT lambda G := by
  unfold cPT
  rw [← MemLp.toLp_add]
  apply MemLp.toLp_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact congrArg (fun p : bLr iota T => p ⟨t, Ioc_subset_Icc_self ht⟩)
    (nzB hT lambda F G)
theorem ad0a (hT : 0 ≤ T) (lambda : iota → NNReal)
    (a : ℝ) (F : aiB iota T) :
    cPT hT lambda (a • F) = a • cPT hT lambda F := by
  unfold cPT
  rw [← MemLp.toLp_const_smul]
  apply MemLp.toLp_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact congrArg (fun p : bLr iota T => p ⟨t, Ioc_subset_Icc_self ht⟩)
    (nzD hT lambda a F)
theorem ad0b (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : ‖cPT hT lambda F‖ ≤ T * ‖F‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hT (norm_nonneg _))).mp
  change ‖(kA6 hT (Lp.memLp F) lambda).toLp
    (aD0 lambda F)‖ ^ 2 ≤ (T * ‖F‖) ^ 2
  rw [eLu, mul_pow, fc1]
  exact adZW hT (Lp.memLp F) lambda
def r8r (hT : 0 ≤ T) (lambda : iota → NNReal) :
    aiB iota T →ₗ[ℝ] aiB iota T where
  toFun := cPT hT lambda
  map_add' := adZ9 hT lambda
  map_smul' := ad0a hT lambda
def nzH (hT : 0 ≤ T) (lambda : iota → NNReal) :
    aiB iota T →L[ℝ] aiB iota T :=
  (r8r hT lambda).mkContinuous T (fun F => by
    change ‖cPT hT lambda F‖ ≤ T * ‖F‖
    exact ad0b hT lambda F)
@[simp] theorem afFO (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : nzH hT lambda F = cPT hT lambda F := rfl
theorem ad0c (hT : 0 ≤ T) (lambda : iota → NNReal) :
    ‖nzH hT lambda‖ ≤ T := by
  exact (r8r hT lambda).mkContinuous_norm_le hT _
def awD (hT : 0 ≤ T) (lambda : iota → NNReal) :
    aiB iota T →L[ℝ] aiB iota T :=
  nzH hT lambda + nzz hT lambda
theorem jqg (hT : 0 ≤ T) (lambda : iota → NNReal) :
    ‖awD hT lambda‖ ≤ T + 1 :=
  (norm_add_le _ _).trans
    (add_le_add (ad0c hT lambda) (adZN hT lambda))
theorem kZB (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) :
    ∀ᵐ t ∂aeL T, ∀ i,
      awD hT lambda F t i =
        (1 + (lambda i : ℝ)) * aD0 lambda F t i := by
  have hG : ck5 hT lambda F =ᵐ[aeL T] bsP lambda F :=
    (jpo hT (Lp.memLp F) lambda).coeFn_toLp
  filter_upwards [Lp.coeFn_add (cPT hT lambda F) (ck5 hT lambda F),
    ofd hT lambda F, hG,
    dOV hT (Lp.memLp F) lambda] with t hsum hu hg ha
  intro i
  change (cPT hT lambda F + ck5 hT lambda F) t i = _
  rw [hsum]
  change cPT hT lambda F t i + ck5 hT lambda F t i = _
  rw [hu, hg, ha]
  ring
private theorem r8s (lambda : iota → NNReal) (i : iota) :
    |1 / Real.sqrt (1 + (lambda i : ℝ))| ≤ 1 := by
  have hpos : 0 < 1 + (lambda i : ℝ) := by positivity
  have hroot : 1 ≤ Real.sqrt (1 + (lambda i : ℝ)) := by
    have hs := Real.sq_sqrt hpos.le
    nlinarith [Real.sqrt_nonneg (1 + (lambda i : ℝ)), (lambda i).coe_nonneg]
  rw [abs_of_nonneg (by positivity)]
  exact (div_le_one (Real.sqrt_pos.mpr hpos)).mpr hroot
private theorem r8t (lambda : iota → NNReal) (i : iota) :
    |Real.sqrt (lambda i) / Real.sqrt (1 + (lambda i : ℝ))| ≤ 1 := by
  have hpos : 0 < 1 + (lambda i : ℝ) := by positivity
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_one (Real.sqrt_pos.mpr hpos)).mpr
  exact Real.sqrt_le_sqrt (by linarith)
def aea (lambda : iota → NNReal) : State iota →L[ℝ] State iota :=
  multiplier (fun i => 1 / Real.sqrt (1 + (lambda i : ℝ))) 1 zero_le_one
    (r8s lambda)
def imd (lambda : iota → NNReal) : State iota →L[ℝ] State iota :=
  multiplier (fun i => Real.sqrt (lambda i) / Real.sqrt (1 + (lambda i : ℝ))) 1 zero_le_one
    (r8t lambda)
theorem grN (lambda : iota → NNReal) (x : State iota) :
    ‖aea lambda x‖ ≤ ‖x‖ := by
  simpa only [aea, one_mul] using
    nzE _ 1 zero_le_one (r8s lambda) x
theorem ad0d (lambda : iota → NNReal) (x : State iota) :
    ‖imd lambda x‖ ≤ ‖x‖ := by
  simpa only [imd, one_mul] using
    nzE _ 1 zero_le_one (r8t lambda) x
def bSt (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : bLr iota T where
  toFun t := aea lambda (bMg hT lambda F t) +
    imd lambda (tracePath hT lambda F t)
  continuous_toFun :=
    ((aea lambda).continuous.comp (bMg hT lambda F).continuous).add
      ((imd lambda).continuous.comp (tracePath hT lambda F).continuous)
theorem jp5 (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) (t : Icc (0 : ℝ) T) (i : iota) :
    bSt hT lambda F t i =
      Real.sqrt (1 + (lambda i : ℝ)) * aD0 lambda F t i := by
  change 1 / Real.sqrt (1 + (lambda i : ℝ)) * bMg hT lambda F t i +
    (Real.sqrt (lambda i) / Real.sqrt (1 + (lambda i : ℝ))) * tracePath hT lambda F t i = _
  rw [g3k]
  have hpos : 0 < 1 + (lambda i : ℝ) := by positivity
  have hden : Real.sqrt (1 + (lambda i : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hc : 1 / Real.sqrt (1 + (lambda i : ℝ)) +
      (Real.sqrt (lambda i) / Real.sqrt (1 + (lambda i : ℝ))) * Real.sqrt (lambda i) =
        Real.sqrt (1 + (lambda i : ℝ)) := by
    field_simp
    nlinarith [Real.sq_sqrt hpos.le, Real.sq_sqrt (lambda i).coe_nonneg]
  calc
    _ = (1 / Real.sqrt (1 + (lambda i : ℝ)) +
        (Real.sqrt (lambda i) / Real.sqrt (1 + (lambda i : ℝ))) * Real.sqrt (lambda i)) *
          bMg hT lambda F t i := by ring
    _ = _ := by rw [hc, o8u]
theorem jp6 (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) : ‖bSt hT lambda F‖ ≤ (Real.sqrt T + 1) * ‖F‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  calc
    _ ≤ ‖bMg hT lambda F t‖ + ‖tracePath hT lambda F t‖ :=
      (norm_add_le _ _).trans (add_le_add (grN _ _)
        (ad0d _ _))
    _ ≤ ‖bMg hT lambda F‖ + ‖tracePath hT lambda F‖ :=
      add_le_add (ContinuousMap.norm_coe_le_norm _ _) (ContinuousMap.norm_coe_le_norm _ _)
    _ ≤ Real.sqrt T * ‖F‖ + ‖F‖ :=
      add_le_add (r8l hT lambda F) (r8m hT lambda F)
    _ = _ := by ring
end PoincareMT.amv
end
end
section
set_option autoImplicit true
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Canonical
private theorem ad4L {n : ℕ} (C : Coefficients n)
    (φ : l9 n → ℝ) {y : l9 n} (hy : y ∉ tsupport φ) :
    C.adjoint φ y = 0 := by
  have hD {a : l9 n → ℝ} (ha : tsupport a ⊆ tsupport φ) (v : l9 n) :
      fderiv ℝ a y v = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ a x v)
      (fun h => hy (((tsupport_fderiv_apply_subset ℝ v).trans ha) h))
  have ht : ait φ y = 0 := hD Subset.rfl (0, 1)
  have hss (i j : Fin n) :
      wW j (wW i (fun x => C.principal i j x * φ x)) y = 0 :=
    hD ((tsupport_fderiv_apply_subset ℝ (ajA i)).trans
      tsupport_mul_subset_right) (ajA j)
  have hd (i : Fin n) : wW i (fun x => C.drift i x * φ x) y = 0 :=
    hD tsupport_mul_subset_right (ajA i)
  simp only [Coefficients.adjoint, ht, hss, hd, image_eq_zero_of_notMem_tsupport hy,
    Finset.sum_const_zero, neg_zero, sub_zero, mul_zero, add_zero]
theorem ad4C
    {n : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {C : Coefficients n} (hC : C.bv3 Set.univ)
    (cFD : ∀ i j, Qg (C.principal i j))
    (c6z : ∀ i, Qg (C.drift i))
    (c6A : Qg C.zeroth)
    {u f : l9 n → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) (hf : MemLp f 2 (volume.restrict U))
    {g : Fin n → l9 n → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict U))
    (ayH : ∀ φ : l9 n → ℝ, Qk ℝ ∞ φ → Qg φ →
      tsupport φ ⊆ U → (∫ y, u y * C.adjoint φ y) = ∫ y, φ y * f y)
    (aaj : ∀ i (φ : l9 n → ℝ), Qk ℝ ∞ φ →
      Qg φ → tsupport φ ⊆ U →
      (∫ y in U, φ y * g i y) = -(∫ y in U, wW i φ y * u y))
    {z : l9 n} (hz : z ∈ U) {κ : ℝ} (hκ : 0 < κ)
    (aZT : ∀ ξ : Euclid n, κ * ‖ξ‖ ^ 2 ≤
      ∑ i, ∑ j, C.principal i j z * ξ i * ξ j) :
    ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ U ∧
      ∃ (T : l9 n → ℝ) (H : Fin n → Fin n → l9 n → ℝ),
        MemLp T 2 volume ∧ (∀ i j, MemLp (H i j) 2 volume) ∧
        (∀ i (φ : l9 n → ℝ), Qk ℝ ∞ φ → Qg φ →
          tsupport φ ⊆ ball z r →
          (∫ y in ball z r, φ y * g i y) =
            -(∫ y in ball z r, wW i φ y * u y)) ∧
        (∀ φ : l9 n → ℝ, Qk ℝ ∞ φ → Qg φ →
          tsupport φ ⊆ ball z r →
          (∫ y in ball z r, φ y * T y) =
            -(∫ y in ball z r, ait φ y * u y)) ∧
        (∀ i j (φ : l9 n → ℝ), Qk ℝ ∞ φ → Qg φ →
          tsupport φ ⊆ ball z r →
          (∫ y in ball z r, φ y * H i j y) =
            -(∫ y in ball z r, wW i φ y * g j y)) := by
  classical
  let u' := U.indicator u
  let f' := U.indicator f
  let g' (i : Fin n) := U.indicator (g i)
  have hu' : MemLp u' 2 volume := (memLp_indicator_iff_restrict hU.measurableSet).mpr hu
  have hf' : MemLp f' 2 volume := (memLp_indicator_iff_restrict hU.measurableSet).mpr hf
  have hg' (i : Fin n) : MemLp (g' i) 2 volume :=
    (memLp_indicator_iff_restrict hU.measurableSet).mpr (hg i)
  have hpair {A : Set (l9 n)} (hA : Jf A) (hAU : A ⊆ U)
      (ψ v : l9 n → ℝ) :
      (∫ y in A, ψ y * U.indicator v y) = ∫ y in A, ψ y * v y := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hA] with y hy
    rw [indicator_of_mem (hAU hy)]
  have hlV (φ : l9 n → ℝ) (hφ : Qk ℝ ∞ φ)
      (hφc : Qg φ) (hφs : tsupport φ ⊆ U) :
      (∫ y, u' y * C.adjoint φ y) = ∫ y, φ y * f' y := by
    calc
      (∫ y, u' y * C.adjoint φ y) = ∫ y, u y * C.adjoint φ y := by
        apply integral_congr_ae
        filter_upwards [] with y
        by_cases hy : y ∈ U
        · rw [show u' y = u y from indicator_of_mem hy _]
        · rw [ad4L C φ (fun h => hy (hφs h)), mul_zero, mul_zero]
      _ = ∫ y, φ y * f y := ayH φ hφ hφc hφs
      _ = ∫ y, φ y * f' y := by
        apply integral_congr_ae
        filter_upwards [] with y
        by_cases hy : y ∈ U
        · rw [show f' y = f y from indicator_of_mem hy _]
        · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hφs h)), zero_mul, zero_mul]
  have ad4M (i : Fin n) (φ : l9 n → ℝ) (hφ : Qk ℝ ∞ φ)
      (hφc : Qg φ) (hφs : tsupport φ ⊆ U) :
      (∫ y in U, φ y * g' i y) = -(∫ y in U, wW i φ y * u' y) := by
    change (∫ y in U, φ y * U.indicator (g i) y) =
      -(∫ y in U, wW i φ y * U.indicator u y)
    rw [hpair hU.measurableSet Subset.rfl, hpair hU.measurableSet Subset.rfl]
    exact aaj i φ hφ hφc hφs
  obtain ⟨r, hr, hrU, T, H, hT, hH, hgw, hTw, hHw⟩ :=
    ad4f hU hC cFD c6z c6A
      hu' hf' hg' hlV ad4M hz hκ aZT
  have b5u : ball z r ⊆ U := ball_subset_closedBall.trans hrU
  refine ⟨r, hr, hrU, T, H, hT, hH, ?_, ?_, ?_⟩
  · intro i φ hφ hφc hφs
    have he := hgw i φ hφ hφc hφs
    change (∫ y in ball z r, φ y * U.indicator (g i) y) =
      -(∫ y in ball z r, wW i φ y * U.indicator u y) at he
    rwa [hpair measurableSet_ball b5u, hpair measurableSet_ball b5u] at he
  · intro φ hφ hφc hφs
    have he := hTw φ hφ hφc hφs
    change (∫ y in ball z r, φ y * T y) =
      -(∫ y in ball z r, ait φ y * U.indicator u y) at he
    rwa [hpair measurableSet_ball b5u] at he
  · intro i j φ hφ hφc hφs
    have he := hHw i j φ hφ hφc hφs
    change (∫ y in ball z r, φ y * H i j y) =
      -(∫ y in ball z r, wW i φ y * U.indicator (g j) y) at he
    rwa [hpair measurableSet_ball b5u] at he
end Poincare.Analysis.acI.aq7.Interior
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology
namespace Poincare.Analysis.acI.aq7.Interior
open Canonical Sobolev.nz0 Sobolev.Euclidean Sobolev.Weak
variable {n : ℕ}
private def eF2 (i : Fin (n + 1)) : Fin (n + 1) :=
  Fin.cases (Fin.last n) Fin.castSucc i
private theorem ad4j (i : Fin (n + 1)) :
    split n (EuclideanSpace.single i 1) = eF3 (eF2 i) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [eF2, Fin.cases_zero, ad4k]
    apply Prod.ext
    · ext j
      simp [EuclideanSpace.single_apply]
    · simp [EuclideanSpace.single_apply]
  · simp only [eF2, Fin.cases_succ, ad4l, ajA]
    apply Prod.ext
    · ext j
      simp [EuclideanSpace.single_apply]
    · simp [EuclideanSpace.single_apply]
private theorem ad4m
    {U : Set (l9 n)} (hU : IsOpen U) {u g : l9 n → ℝ}
    (i : Fin (n + 1))
    (hg : ∀ φ : l9 n → ℝ, Qk ℝ ∞ φ → Qg φ →
      tsupport φ ⊆ U → (∫ y in U, φ y * g y) =
        -(∫ y in U, fderiv ℝ φ y (eF3 (eF2 i)) * u y)) :
    aaK i (g ∘ split n) (u ∘ split n) ((split n) ⁻¹' U) := by
  intro ψ hψ hψc hψU
  let φ : l9 n → ℝ := ψ ∘ (split n).symm
  have hφ : Qk ℝ ∞ φ := hψ.comp (split n).symm.contDiff
  have hφc : Qg φ := hψc.comp_homeomorph (split n).symm.toHomeomorph
  have hφU : tsupport φ ⊆ U := by
    intro y hy
    have hy' : (split n).symm y ∈ tsupport ψ := by
      exact (tsupport_comp_subset_preimage ψ (split n).symm.continuous) hy
    simpa using hψU hy'
  have hd (x : Qa ℝ (Fin (n + 1))) :
      fderiv ℝ φ (split n x) (eF3 (eF2 i)) =
        fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
    rw [← ad4j]
    have hh := ((hψ.differentiable (by simp) ((split n).symm (split n x))).hasFDerivAt.comp
      (split n x) (split n).symm.hasFDerivAt)
    simpa [φ, Function.comp_def, ContinuousLinearMap.comp_apply] using
      congrArg (fun L => L (split n (EuclideanSpace.single i 1))) hh.fderiv
  have hmp : MeasurePreserving (split n) (volume.restrict ((split n) ⁻¹' U))
      (volume.restrict U) :=
    (r9M n).restrict_preimage hU.measurableSet
  have he := hg φ hφ hφc hφU
  rw [← hmp.integral_comp (split n).toHomeomorph.measurableEmbedding
      (fun y => φ y * g y),
    ← hmp.integral_comp (split n).toHomeomorph.measurableEmbedding
      (fun y => fderiv ℝ φ y (eF3 (eF2 i)) * u y)] at he
  simp only [φ, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, hd] at he
  simp only [Function.comp_apply, mul_comm] at he ⊢
  linarith
theorem g3w.ad2M
    {U : Set (l9 n)} (hU : IsOpen U) {k : ℕ} {u : l9 n → ℝ}
    (hu : g3w U k u) :
    ac4 k 2 (u ∘ split n) ((split n) ⁻¹' U) := by
  have hV : IsOpen ((split n) ⁻¹' U) := hU.preimage (split n).continuous
  have hmp := (r9M n).restrict_preimage hU.measurableSet
  induction k generalizing u with
  | zero => exact hu.comp_measurePreserving hmp
  | succ k ih =>
    obtain ⟨hum, g, hg, hgw⟩ := hu
    have hpartial (i : Fin (n + 1)) := ad4m hU i (hgw (eF2 i))
    have hgLp (i : Fin (n + 1)) :
        MemLp (g (eF2 i) ∘ split n) 2 (volume.restrict ((split n) ⁻¹' U)) :=
      (hg (eF2 i)).memLp.comp_measurePreserving hmp
    have hW : awB 2 (u ∘ split n) ((split n) ⁻¹' U) :=
      ⟨hum.comp_measurePreserving hmp, fun i => ⟨_, hgLp i, hpartial i⟩⟩
    refine ⟨hW, fun i => ?_⟩
    have heq := aaK.ae_eq hV
      (aMo hW i) (hpartial i)
      ((aXW hW i).locallyIntegrable (by norm_num))
      ((hgLp i).locallyIntegrable (by norm_num))
    exact (bu0 (by norm_num) hV heq).mpr (ih (hg (eF2 i)))
end Poincare.Analysis.acI.aq7.Interior
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Poincare.Analysis.Sobolev.aPG
open Weak dM7 aOi kBJ
open bR5 kB0
open Poincare.Analysis.Elliptic
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem nFJ (u : E → ℝ)
    (k : Fin d) (hk : k ≠ 0) (h : ℝ) :
    oI k h ((acT d).indicator u) =
      (acT d).indicator (oI k h u) := by
  funext x
  by_cases hh : h = 0
  · simp [hh]
  have hs : x + h • EuclideanSpace.single k 1 ∈ acT d ↔ x ∈ acT d := by
    simp [acT, PiLp.add_apply, PiLp.smul_apply, hk.symm]
  by_cases hx : x ∈ acT d <;>
    simp [a3Y k hh, hs, hx]
private theorem aewl (u η : E → ℝ)
    (k : Fin d) (hk : k ≠ 0) (h : ℝ) :
    bsE k h η ((acT d).indicator u) =
      (acT d).indicator (bsE k h η u) := by
  unfold bsE
  have hm : (fun x => η x ^ 2 * oI k h ((acT d).indicator u) x) =
      (acT d).indicator (fun x => η x ^ 2 * oI k h u x) := by
    rw [nFJ u k hk h]
    funext x
    by_cases hx : x ∈ acT d <;> simp [hx]
  rw [hm, nFJ _ k hk (-h)]
private theorem sfw (V : Set E) (u : E → ℝ) :
    (∫ x in V, ((acT d).indicator u x) ^ 2) =
      ∫ x in V ∩ acT d, (u x) ^ 2 := by
  rw [← setIntegral_indicator ayw.measurableSet]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ acT d <;> simp [hx]
private theorem aewm (V : Set E) (p : Fin d → E → ℝ) :
    (∫ x in V, ∑ i : Fin d, ((acT d).indicator (p i) x) ^ 2) =
      ∫ x in V ∩ acT d, ∑ i : Fin d, (p i x) ^ 2 := by
  rw [← setIntegral_indicator ayw.measurableSet]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ acT d <;> simp [hx]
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
private theorem aewn {L P C1 C2 C3 R Q : ℝ}
    (bVM : L ≤ P) (hid : -(P + C1 + C2 + C3) = R) :
    L ≤ |C1| + |C2| + |C3| + |R| + |Q| := by
  linarith [neg_le_abs C1, neg_le_abs C2, neg_le_abs C3, neg_le_abs R, abs_nonneg Q]
theorem aewk
    {O W : Set E} (B : apg d O)
    (hW : IsOpen W) {u f : E → ℝ} {p : Fin d → E → ℝ}
    (hu : aLR 2 u (acT d))
    (hf : MemLp f 2 (volume.restrict (W ∩ acT d)))
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict (acT d)))
    (hw : ∀ i, aaK i (p i) u (acT d))
    (hF : ∀ j, MemLp (fun x => ∑ i : Fin d, B.a x i j * p i x)
      2 (volume.restrict (W ∩ acT d)))
    (heq : ∀ φ : E → ℝ, Qk ℝ (⊤ : ℕ∞) φ → Qg φ →
      tsupport φ ⊆ W ∩ acT d →
      (∫ x in W ∩ acT d, ∑ j : Fin d,
        (∑ i : Fin d, B.a x i j * p i x) *
          fderiv ℝ φ x (EuclideanSpace.single j 1)) =
        ∫ x in W ∩ acT d, f x * φ x)
    {η : E → ℝ} (hη : Qk ℝ (⊤ : ℕ∞) η) (hηc : Qg η)
    (a1o : range η ⊆ Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (hDη : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {O' O'' : Set E} (hO' : IsOpen O') (nFL : closure O' ⊆ O)
    (hO'c : Qi (closure O')) (sfy : O' ⊆ W)
    {R : ℝ} (hR : 0 < R)
    (hthick : ∀ {h : ℝ}, |h| ≤ R → Metric.cthickening |h| (tsupport η) ⊆ O')
    (bbM : ∀ x ∈ O'', η x = 1) (m7p : Jf O'')
    (k : Fin d) (hk : k ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R →
      (B.lam / 2) * (∫ x in O'' ∩ acT d,
        ∑ i : Fin d, (oI k h (p i) x) ^ 2) ≤
      C * ((∫ x in O' ∩ acT d, ∑ i : Fin d, (p i x) ^ 2) +
        (∫ x in O' ∩ acT d, (u x) ^ 2) +
        (∫ x in O' ∩ acT d, (f x) ^ 2)) := by
  classical
  let u₀ := (acT d).indicator u
  let f₀ := (W ∩ acT d).indicator f
  let p₀ : Fin d → E → ℝ := fun i => (acT d).indicator (p i)
  have hu₀ : MemLp u₀ 2 volume :=
    (memLp_indicator_iff_restrict ayw.measurableSet).mpr hu.1.1
  have hWH : IsOpen (W ∩ acT d) := hW.inter ayw
  have hf₀ : MemLp f₀ 2 volume :=
    (memLp_indicator_iff_restrict hWH.measurableSet).mpr hf
  have hp₀ (i : Fin d) : MemLp (p₀ i) 2 volume :=
    (memLp_indicator_iff_restrict ayw.measurableSet).mpr (hp i)
  have hw₀ (i : Fin d) : aaK i (p₀ i) u₀ univ :=
    nFK hu hp hw i
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R →
      (B.lam / 2) * (∫ x in O'', ∑ i : Fin d, (oI k h (p₀ i) x) ^ 2) ≤
      C * ((∫ x in O', ∑ i : Fin d, (p₀ i x) ^ 2) +
        (∫ x in O', (u₀ x) ^ 2) + (∫ x in O', (f₀ x) ^ 2)) := by
    refine saB B hu₀ (fun {_} _ => hf₀.restrict _) hp₀
      hη hηc a1o hN hDη hO' nFL hO'c hthick bbM m7p k ?_ ?_ ?_
    · intro h hh aS8
      have jay : Metric.cthickening R (closure (tsupport η)) ⊆ O' := by
        simpa only [(isClosed_tsupport η).closure_eq, abs_of_pos hR] using
          hthick (h := R) (by rw [abs_of_pos hR])
      have hFK := kB2 hu₀ (hp₀ k) k
        (hw₀ k) hO'.measurableSet (isClosed_tsupport η).measurableSet
        (by simpa only [(isClosed_tsupport η).closure_eq] using hηc.isCompact)
        hR jay hh aS8
      refine hFK.trans (integral_mono ?_ ?_ ?_)
      · exact ((hp₀ k).integrable_sq).restrict
      · exact integrable_finsetSum _ (fun i _ => (hp₀ i).integrable_sq.restrict)
      · intro x
        exact Finset.single_le_sum (fun i _ => sq_nonneg (p₀ i x)) (Finset.mem_univ k)
    · intro h hh _
      exact nBP hu₀ (hp₀ k) k (hw₀ k)
        hη hηc a1o hDη hh
    · intro h hh aS8
      have bVM := nBQ B hp₀ hη hηc nFL hthick k aS8
      have aqc (j : Fin d) :
          (acT d).indicator (fun x => ∑ i : Fin d, B.a x i j * p i x) =
          fun x => ∑ i : Fin d, B.a x i j * p₀ i x := by
        funext x
        by_cases hx : x ∈ acT d <;> simp [p₀, hx]
      have aewp : tsupport (bsE k h η u₀) ⊆ O :=
        (beM.giC η u₀ k h).trans
          ((hthick aS8).trans (subset_closure.trans nFL))
      have liJ : (∫ x in W ∩ acT d, f x * bsE k h η u x) =
          ∫ x in O, f₀ x * beM.bpM k h η u₀ x := by
        have hm : (W ∩ acT d).indicator (fun x => f x * bsE k h η u x) =
            fun x => f₀ x * bsE k h η u₀ x := by
          funext x
          dsimp [f₀, u₀]
          rw [aewl u η k hk h]
          by_cases hxW : x ∈ W <;> by_cases hxH : x ∈ acT d <;> simp [hxW, hxH]
        rw [← integral_indicator hWH.measurableSet, hm]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun hmem => hx (aewp hmem)), mul_zero])).symm
      have hid := aewq hW hu hp hw hF hf heq hη hηc k hk hh
        ((hthick aS8).trans sfy)
      simp only [aqc, d1O] at hid
      rw [nBN B hu₀ hp₀ hη hηc k hh, liJ] at hid
      exact aewn bVM hid
  have aewr : (∫ x in O', f₀ x ^ 2) = ∫ x in O' ∩ acT d, f x ^ 2 := by
    calc
      _ = ∫ x in O', ((acT d).indicator f x) ^ 2 := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hO'.measurableSet] with x hx
        by_cases hxH : x ∈ acT d <;> simp [f₀, sfy hx, hxH]
      _ = _ := sfw O' f
  obtain ⟨C, hC, hbound⟩ := hbound
  refine ⟨C, hC, fun {h} hh aS8 => ?_⟩
  have hb := hbound hh aS8
  rw [aewr] at hb
  dsimp [u₀, p₀] at hb
  simp_rw [nFJ _ k hk h,
    aewm, sfw] at hb
  exact hb
end Poincare.Analysis.Sobolev.aPG
end
end
section
noncomputable section
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency false
open PoincareMT
open scoped ContDiff Manifold Bundle Topology
open Filter
namespace Poincare.Geometry.avP.aIX
variable {E : Type*} [Qf E] [Qp ℝ E]
  {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
def awK (D : aO g)
    (F W : E → Qa ℝ (Fin n)) (x : E) (v : E) :
    Qa ℝ (Fin n) :=
  fderiv ℝ W x v + D.ajw (F x) (fderiv ℝ F x v) (W x)
theorem d2S (D : aO g)
    {F V W : E → Qa ℝ (Fin n)} {x : E}
    (hF : Qn ℝ F x) (hV : Qn ℝ V x)
    (hW : Qn ℝ W x) (v : E) :
    fderiv ℝ (fun y => g.inner (F y) (V y) (W y)) x v =
      g.inner (F x) (awK D F V x v) (W x) +
        g.inner (F x) (V x) (awK D F W x v) := by
  have hG : Qn ℝ (fun y => g.jd (F y)) x :=
    ((g.afL (F x)).differentiableAt (by simp)).comp x hF
  change fderiv ℝ (fun y => g.jd (F y) (V y) (W y)) x v =
    g.jd (F x) (awK D F V x v) (W x) +
      g.jd (F x) (V x) (awK D F W x v)
  rw [fderiv_clm_apply (hG.clm_apply hV) hW, fderiv_clm_apply hG hV,
    fderiv_fun_comp x ((g.afL (F x)).differentiableAt
      (by simp)) hF]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  have lV : fderiv ℝ g.jd (F x) (fderiv ℝ F x v)
      (V x) (W x) =
      g.jd (F x)
        (D.ajw (F x) (fderiv ℝ F x v) (V x)) (W x) +
      g.jd (F x) (V x)
        (D.ajw (F x) (fderiv ℝ F x v) (W x)) :=
    D.fC2 (F x) (fderiv ℝ F x v) (V x) (W x)
  rw [lV]
  simp only [awK, map_add, add_apply]
  abel
theorem e85 (D : aO g)
    (x u v : Qa ℝ (Fin n)) :
    D.ajw x u v = D.ajw x v u := by
  have hc (w : Qa ℝ (Fin n)) :
      Qr (𝓡 n) ((𝓡 n).prod (𝓡 n))
        (fun y => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) y
          (E := Qc (𝓡 n)) w) x := by
    rw [mdifferentiableAt_totalSpace]
    exact ⟨mdifferentiableAt_id, by simpa using
      (mdifferentiableAt_const       (I := 𝓡 n) (I' := 𝓡 n) (c := w) (x := x))⟩
  have ht := D.cqV (hc u) (hc v)
  change D.ajw x u v - D.ajw x v u = _ at ht
  simp only [VectorField.mlieBracket, VectorField.mlieBracketWithin_eq_lieBracketWithin,
    VectorField.lieBracketWithin, fderivWithin_univ, fderiv_const_apply, zero_apply,
    sub_self] at ht
  exact sub_eq_zero.mp ht
def a5a (D : aO g)
    (F : E → Qa ℝ (Fin n)) (x u v : E) :
    Qa ℝ (Fin n) :=
  fderiv ℝ (fderiv ℝ F) x u v +
    D.ajw (F x) (fderiv ℝ F x u) (fderiv ℝ F x v)
theorem emS (D : aO g)
    {F : E → Qa ℝ (Fin n)} {x : E}
    (hF : Jd ℝ ∞ F x) (u v : E) :
    a5a D F x u v = a5a D F x v u := by
  have hs := hF.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  rw [a5a, a5a, hs u v, e85]
theorem djL (D : aO g)
    {F : E → Qa ℝ (Fin n)} {x : E}
    (hF : Jd ℝ ∞ F x) (u v : E) :
    awK D F (fun y => fderiv ℝ F y v) x u =
      a5a D F x u v := by
  have hd : Qn ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  simp only [awK, a5a]
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp
variable {m : ℕ} {h : RiemannianMetric m (Qa ℝ (Fin m))}
def ayE (D : aO g) (D' : aO h)
    (F : Qa ℝ (Fin m) → Qa ℝ (Fin n))
    (x u v : Qa ℝ (Fin m)) : Qa ℝ (Fin n) :=
  a5a D F x u v - fderiv ℝ F x (D'.ajw x u v)
theorem kHR
    (D : aO g) (D' : aO h)
    {F : Qa ℝ (Fin m) → Qa ℝ (Fin n)}
    {Y : Qa ℝ (Fin m) → Qa ℝ (Fin m)}
    {x : Qa ℝ (Fin m)} (hF : Jd ℝ ∞ F x)
    (hY : Qn ℝ Y x) (u : Qa ℝ (Fin m)) :
    ayE D D' F x u (Y x) =
      awK D F (fun y => fderiv ℝ F y (Y y)) x u -
        fderiv ℝ F x (D'.connection Y x u) := by
  have hd : Qn ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  rw [awK, fderiv_clm_apply hd hY,
    D'.buP hY]
  simp only [ayE, a5a, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add,
    aO.e84]
  abel
theorem fC1 (D : aO g) (D' : aO h)
    {F : Qa ℝ (Fin m) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin m)} (hF : Jd ℝ ∞ F x)
    (u v : Qa ℝ (Fin m)) :
    ayE D D' F x u v = ayE D D' F x v u := by
  rw [ayE, ayE, emS D hF,
    e85 D']
theorem c7o (D : aO g) (D' : aO h)
    {F : Qa ℝ (Fin m) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin m)} (hF : Jd ℝ ∞ F x)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (u v w : Qa ℝ (Fin m)) :
    g.inner (F x) (ayE D D' F x u v) (fderiv ℝ F x w) = 0 := by
  have hd : Qn ℝ (fderiv ℝ F) x :=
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
    (fderiv ℝ F x (D'.ajw x u v)) (fderiv ℝ F x w) = _ at hk
  rw [emS D hF v u, emS D hF w v,
    emS D hF w u] at hk
  rw [g.symm (F x) (fderiv ℝ F x v), g.symm (F x) (fderiv ℝ F x w),
    g.symm (F x) (fderiv ℝ F x u)] at hk
  unfold ayE
  simp only [map_sub, sub_apply]
  linarith
end Poincare.Geometry.avP.aIX
end
end
section
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology Bundle
set_option backward.isDefEq.respectTransparency false
def PoincareMT.dxd
    (n m k : ℕ) (hdim : n = m + k) (M : Type*)
    [Qb M] [T3Space M] [Ql M] [Qs M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (δ H η C : ℝ) : Prop :=
  ∀ (g : PoincareMT.RiemannianMetric n M) (D : PoincareMT.aO g),
    PoincareMT.mC g →
    (∀ x (v w : Qc (𝓡 n) x), -1 ≤ D.oH x v w) →
    ∀ (f h : Fin k → M → ℝ)
      (hf : ∀ i, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
      (_hh : ∀ i, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h i)) (U : Opens M),
    (∀ x ∈ U, ∀ i,
      g.cV x (D.gradient (f i) x) ≤ 1 ∧
      g.cV x (D.gradient (h i) x) ≤ 1) →
    (∀ x ∈ U, ∀ i,
      g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1 + 2 * δ) →
    (∀ x ∈ U, ∀ i j, i ≠ j →
      |g.inner x (D.gradient (f i) x) (D.gradient (f j) x)| ≤ δ ∧
      |g.inner x (D.gradient (f i) x) (D.gradient (h j) x)| ≤ δ ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (f j) x)| ≤ δ ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (h j) x)| ≤ δ) →
    (∀ x ∈ U, ∀ i j, i ≠ j →
      g.inner x (D.gradient (f i) x) (D.gradient (f j) x) ≤ 0) →
    (∀ x ∈ U, ∀ i z,
      D.k8 (f i) x z z ≤ H * g.inner x z z ∧
      D.k8 (h i) x z z ≤ H * g.inner x z z) →
    let F := fun x i => f i x
    let hF : Qj (𝓡 n) 𝓘(ℝ, Fin k → ℝ) ∞ F := contMDiff_pi_space.mpr hf
    ∀ (hreg : ∀ x ∈ U, Surjective (mfderiv (𝓡 n) 𝓘(ℝ, Fin k → ℝ) F x))
      (c : Fin k → ℝ),
      letI : Fact (Module.finrank ℝ (Qa ℝ (Fin n)) = m + k) :=
        ⟨by rw [finrank_euclideanSpace_fin]; exact hdim⟩
      letI := ajb (m := m) hF U hreg c
      letI := akU (m := m) hF U hreg c
      let L := afj F U c
      let incl := abe F U c
      let gL : PoincareMT.RiemannianMetric m L :=
        PoincareMT.RiemannianMetric.Induced.aOU g incl
          (aF1 (m := m) hF U hreg c)
          (bRL (m := m) hF U hreg c)
      CompactSpace L → Qx L → PoincareMT.mC gL →
      (∀ x y : L, gL.edist x y ≤ 1) →
      (∀ x : L, ∀ y : M, g.edist (incl x) y ≤ ENNReal.ofReal η → y ∈ U) →
      ∀ K : L → ℝ, Qm K → (∀ x, 0 ≤ K x) →
      (∀ x (v w : Qc (𝓡 m) x),
        -K x ≤ gL.abj.oH x v w) →
      (∫ x, max 0 (gL.abj.aF x) ∂gL.e6) ≤
        C * (1 + ∫ x, K x ∂gL.e6)
end
section
noncomputable section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem jv6 {c : ℝ → M}
    (hc : Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ c) (p : M) {s : ℝ}
    (hs : c s ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    (hv : jV (n := n) c s ≠ 0) :
    let q := chartAt (Qa ℝ (Fin n)) p
    let I := c ⁻¹' q.source
    IsOpen I ∧ s ∈ I ∧ Qh ℝ ∞ (q ∘ c) I ∧ deriv (q ∘ c) s ≠ 0 := by
  let q := chartAt (Qa ℝ (Fin n)) p
  have hI : IsOpen (c ⁻¹' q.source) := q.open_source.preimage hc.continuous
  have lC : Qh ℝ ∞ (q ∘ c) (c ⁻¹' q.source) :=
    (contMDiffOn_chart.comp hc.contMDiffOn (fun _ ht => ht)).contDiffOn
  refine ⟨hI, hs, lC, ?_⟩
  have hqd := (mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt hs
  have hcd := (hc s).mdifferentiableAt (by simp)
  have hchain := congrArg (fun T : ℝ →L[ℝ] Qa ℝ (Fin n) => T 1)
    (mfderiv_comp s hqd hcd)
  have hder : deriv (q ∘ c) s = mfderiv (𝓡 n) (𝓡 n) q (c s) (jV c s) := by
    simpa +instances only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      fderiv_apply_one_eq_deriv, jV, q] using! hchain
  intro hz
  apply hv
  apply ((mdifferentiable_chart (I := 𝓡 n) p).mfderiv hs).injective
  change mfderiv (𝓡 n) (𝓡 n) q (c s) (jV c s) =
    mfderiv (𝓡 n) (𝓡 n) q (c s) 0
  rw [← hder, hz, map_zero]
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
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem uks
    (g : RiemannianMetric n M) (f : Plane → M)
    {K U : Set Plane} (hK : Qi K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContMDiffOn (𝓡 2) (𝓡 n) 1 f U) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ q : RiemannianMetric 2 Plane, ∀ x ∈ K, ∀ v : Plane,
      g.inner (f x) (mfderiv (𝓡 2) (𝓡 n) f x v) (mfderiv (𝓡 2) (𝓡 n) f x v) +
          delta * ‖v‖ ^ 2 ≤ q.inner x v v ∧
      q.inner x v v ≤
        g.inner (f x) (mfderiv (𝓡 2) (𝓡 n) f x v) (mfderiv (𝓡 2) (𝓡 n) f x v) +
          2 * delta * ‖v‖ ^ 2 := by
  obtain ⟨V, hV, hKV, hVU⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨oF, alb, ukt, uku, dMX⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (I := 𝓡 2) (n := (⊤ : ℕ∞)) hV hK.isClosed hKV
  let A : Plane → Form := fun x => q6.aGB (n := 2) g f x
  let B : Plane → Form := fun x => oF x • A x
  have hB : Qm B := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport oF
    · have hxU : x ∈ U := hVU (by simpa only [tsupport, uku] using hx)
      exact alb.continuous.continuousAt.smul
        (owY g (hf.contMDiffAt (hU.mem_nhds hxU)))
    · apply (continuousAt_const (y := (0 : Form))).congr
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change oF y = 0 at hy
      ext v w
      change (0 : ℝ) = oF y * A y v w
      rw [hy, zero_mul]
  have hnonneg (x v : Plane) : 0 ≤ B x v v := by
    have ha : 0 ≤ A x v v := by
      change 0 ≤ g.inner (f x) (mfderiv (𝓡 2) (𝓡 n) f x v) (mfderiv (𝓡 2) (𝓡 n) f x v)
      by_cases hv : mfderiv (𝓡 2) (𝓡 n) f x v = 0
      · simp [hv]
      · exact (g.pos _ _ hv).le
    exact mul_nonneg (ukt (mem_range_self x)).1 ha
  obtain ⟨q, hq⟩ := ukv B hB hnonneg delta hdelta
  refine ⟨q, ?_⟩
  intro x hx v
  have heq : B x = A x := by simp only [B, (dMX x).mp hx, one_smul]
  simpa only [heq, A, q6.bEG] using! hq x v
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle ENNReal
open MeasureTheory
universe u
namespace PoincareMT
def pJ : Set aW :=
  {p | 0 <= p 0 ∧ p 0 <= c9 ∧ 0 <= p 1 ∧ p 1 <= 1}
section Annuli
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable def cfH (g : RiemannianMetric n M)
    (f : aW → M) : ℝ :=
  ∫ p in pJ, abV g f p
structure agw (g : RiemannianMetric n M) (c0 c1 : ℝ → M) where
  map : aW → M
  d54 : Qo map pJ
  periodic : ∀ x s : ℝ,
    map (g8 (x + c9) s) = map (g8 x s)
  bFl : ∀ x : ℝ, map (g8 x 0) = c0 x
  bLx : ∀ x : ℝ, map (g8 x 1) = c1 x
  axD : ℝ
  aLK : 0 <= axD
  dme : ∀ x y : pJ,
    g.edist (map x) (map y) <=
      ENNReal.ofReal axD * ENNReal.ofReal ‖(x : aW) - y‖
  beY : ∀ᵐ z ∂volume,
    z ∈ pJ → Qr (𝓡 2) (𝓡 n) map z
  a2y : IntegrableOn (abV g map) pJ volume
noncomputable def agw.area {g : RiemannianMetric n M}
    {c0 c1 : ℝ → M} (A : agw g c0 c1) : ℝ :=
  cfH g A.map
def eqN (g : RiemannianMetric n M) (c0 c1 : ℝ → M) : Set ℝ :=
  Set.range (fun A : agw g c0 c1 => A.area)
noncomputable def aMt (g : RiemannianMetric n M)
    (c0 c1 : ℝ → M) : ℝ :=
  sInf (eqN g c0 c1)
def eqT {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
    (A : agw g c0 c1) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ cut : Fin (k + 1) → ℝ,
    Jg cut ∧ cut 0 = 0 ∧ cut (Fin.last k) = c9 ∧
      ∀ j : Fin k, Qt (𝓡 2) (𝓡 n) 1 A.map
        {p | cut j.castSucc <= p 0 ∧ p 0 <= cut j.succ ∧ 0 <= p 1 ∧ p 1 <= 1}
def eqU {g : RiemannianMetric n M} (D : aO g)
    {c0 c1 : ℝ → M} (A : agw g c0 c1) : Prop :=
  ∀ x : ℝ, ∃ side : cfk g D 1 (c0 x) (c1 x),
    ∀ s ∈ Set.Icc (0 : ℝ) 1, A.map (g8 x s) = side.map s
end Annuli
section Product
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Set.Icc a b)} {circumference : ℝ}
noncomputable def fec
    (P : oY.ac5 F circumference) (t : ℝ)
    {c0 c1 : ℝ → P.charts.Point} (A : agw (P.flow.metric t) c0 c1) : ℝ :=
  cfH (F.metric t) (fun z => (A.map z).1)
noncomputable def dPH (F : bY n M (Set.Icc a b))
    (t : ℝ) : ℝ :=
  sSup (Set.range (fun x : M => (F.connection t).iQ x))
end Product
section k6u
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
def otq (gamma : Qz q9 M) : Prop :=
  ∃ f : aW → M, Qm f ∧ ∀ z : q9, f z = gamma z
structure eMH (g : RiemannianMetric 3 M)
    (gamma : Qz q9 M) where
  map : aW → M
  b4t : Qo map n7
  beY : ∀ᵐ z ∂volume,
    z ∈ n7 → Qr (𝓡 2) (𝓡 3) map z
  reparameterization : b4v
  aBy : ∀ z : q9, map z = gamma (reparameterization.map z)
  axD : ℝ
  aLK : 0 <= axD
  bZR : ∀ x y : c7y,
    g.edist (map x) (map y) <=
      ENNReal.ofReal axD * ENNReal.ofReal ‖(x : aW) - y‖
  a2y : IntegrableOn (bxx g map) n7 volume
  bKV : 0 <= dxr g map
noncomputable def eMH.area {g : RiemannianMetric 3 M}
    {gamma : Qz q9 M} (D : eMH g gamma) : ℝ :=
  dxr g D.map
def h6F (g : RiemannianMetric 3 M)
    (gamma : Qz q9 M) : Set ℝ :=
  Set.range (fun D : eMH g gamma => D.area)
noncomputable def gtT (g : RiemannianMetric 3 M)
    (gamma : Qz q9 M) : ℝ :=
  sInf (h6F g gamma)
end k6u
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem ux8
    (g : RiemannianMetric n M)
    (h H : RiemannianMetric 2 (Qa ℝ (Fin 2)))
    {F f : Qa ℝ (Fin 2) → M}
    {k : Qa ℝ (Fin 2) → Qa ℝ (Fin 2)}
    {p : Qa ℝ (Fin 2)}
    (hk : Jd ℝ 1 k p)
    (hf : ∀ᶠ q in 𝓝 (k p), Qr (𝓡 2) (𝓡 n) f q)
    (hcomp : F =ᶠ[𝓝 p] f ∘ k)
    (uyu : ∀ᶠ q in 𝓝 p, ∀ u v : Qa ℝ (Fin 2),
      h.inner q u v = g.inner (F q) (mfderiv (𝓡 2) (𝓡 n) F q u)
        (mfderiv (𝓡 2) (𝓡 n) F q v))
    (cOe : ∀ᶠ q in 𝓝 (k p), ∀ u v : Qa ℝ (Fin 2),
      H.inner q u v = g.inner (f q) (mfderiv (𝓡 2) (𝓡 n) f q u)
        (mfderiv (𝓡 2) (𝓡 n) f q v)) :
    ∀ᶠ q in 𝓝 p, ∀ u v : Qa ℝ (Fin 2), h.inner q u v =
      H.inner (k q) (fderiv ℝ k q u) (fderiv ℝ k q v) := by
  filter_upwards [uyu, hk.continuousAt.eventually cOe,
    hk.continuousAt.eventually hf, hk.eventually (by simp), hcomp.eventually_nhds]
    with q hFq hfq uyv uyw hq u v
  change F =ᶠ[𝓝 q] f ∘ k at hq
  have hdk : Qr (𝓡 2) (𝓡 2) k q :=
    mdifferentiableAt_iff_differentiableAt.mpr (uyw.differentiableAt (by simp))
  have hd := hq.mfderiv_eq (I := 𝓡 2) (I' := 𝓡 n)
  rw [mfderiv_comp q uyv hdk] at hd
  have hdv (w : Qa ℝ (Fin 2)) :
      mfderiv (𝓡 2) (𝓡 n) F q w =
        mfderiv (𝓡 2) (𝓡 n) f (k q) (fderiv ℝ k q w) := by
    have he := congrArg (fun L => L w) hd
    simp only [mfderiv_eq_fderiv] at he
    convert! he using 1
  have hpoint : F q = f (k q) := hq.self_of_nhds
  rw [hFq, hfq, hpoint]
  exact congrArg₂ (fun a b : Qa ℝ (Fin n) => g.inner (f (k q)) a b)
    (hdv u) (hdv v)
end PoincareMT
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Complex
open scoped Topology ContDiff
namespace PoincareMT.amO
variable {n : ℕ}
def aTt : Qa ℝ (Fin n) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (EuclideanSpace.proj i)
def amD (H : ℂ → Qa ℝ (Fin n)) (z : ℂ) : Fin n → ℂ :=
  aTt (fderiv ℝ H z 1) -
    I • aTt (fderiv ℝ H z I)
theorem h4m {H : ℂ → Qa ℝ (Fin n)}
    {s : Set ℂ} (hs : IsOpen s) (hH : Qh ℝ ∞ H s) :
    Qh ℝ 1 (amD H) s := by
  have hD : Qh ℝ 1 (fderiv ℝ H) s :=
    hH.fderiv_of_isOpen hs (WithTop.coe_le_coe.mpr le_top)
  exact (aTt.contDiff.comp_contDiffOn
    (hD.clm_apply contDiffOn_const)).sub
      ((aTt.contDiff.comp_contDiffOn
        (hD.clm_apply contDiffOn_const)).const_smul I)
theorem jse {H : ℂ → Qa ℝ (Fin n)} {z : ℂ}
    (hH : Jd ℝ ∞ H z) :
    ahO (amD H) z = (2 : ℂ)⁻¹ • aTt
      (fderiv ℝ (fderiv ℝ H) z 1 1 + fderiv ℝ (fderiv ℝ H) z I I) := by
  have hd : Qn ℝ (fderiv ℝ H) z :=
    (hH.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hsym := hH.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  have hc (v : ℂ) := aTt.hasFDerivAt.comp z
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z))
  have hder := (hc 1).sub ((hc I).const_smul I)
  change HasFDerivAt (amD H) _ z at hder
  have adD (v : ℂ) : fderiv ℝ (amD H) z v =
      aTt (fderiv ℝ (fderiv ℝ H) z v 1) -
        I • aTt (fderiv ℝ (fderiv ℝ H) z v I) := by
    simp only [hder.fderiv, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
      add_apply, ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add]
  change (2 : ℂ)⁻¹ • (fderiv ℝ (amD H) z 1 +
    I • fderiv ℝ (amD H) z I) = _
  rw [adD, adD]
  rw [hsym I 1]
  simp only [smul_sub, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, map_add]
  module
theorem g9e (H : ℂ → Qa ℝ (Fin n)) (z : ℂ) :
    amD H z = 0 ↔ fderiv ℝ H z = 0 := by
  constructor
  · intro h
    have hcols (i : Fin n) : (fderiv ℝ H z 1) i = 0 ∧ (fderiv ℝ H z I) i = 0 := by
      have hi := congrFun h i
      change ((fderiv ℝ H z 1) i : ℂ) - I * ((fderiv ℝ H z I) i : ℂ) = 0 at hi
      have hre := congrArg Complex.re hi
      have him := congrArg Complex.im hi
      simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
        zero_mul, one_mul, mul_zero, zero_sub, sub_zero, zero_add, zero_re, zero_im] at hre him
      exact ⟨hre, neg_eq_zero.mp him⟩
    have h1 : fderiv ℝ H z 1 = 0 := by ext i; exact (hcols i).1
    have hI : fderiv ℝ H z I = 0 := by ext i; exact (hcols i).2
    apply ContinuousLinearMap.ext
    intro w
    have hw : w = w.re • (1 : ℂ) + w.im • I := by
      simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im w).symm
    rw [hw]
    simp only [map_add, map_smul, h1, hI, smul_zero, add_zero, zero_apply]
  · intro h
    simp only [amD, h, zero_apply, map_zero,
      smul_zero, sub_zero]
end PoincareMT.amO
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Complex
open scoped Topology ContDiff
namespace PoincareMT.amO
theorem olG {E G : Type*}
    [Qf E] [Qp ℂ E] [Qy E]
    [Qf G] [Qp ℂ G] [Qy G]
    (L : E →L[ℂ] G) {h : ℂ → E} {R B : ℝ}
    (hh : AEStronglyMeasurable h volume)
    (hs : Function.support h ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ w, ‖h w‖ ≤ B) (z : ℂ) :
    L (av2 h z) = av2 (fun w => L (h w)) z := by
  rw [av2, av2, map_smul,
    ← L.integral_comp_comm (ep6 hh hs hb z)]
  simp only [map_smul]
theorem tUX {φ : ℂ → ℂ} (hφ : Qk ℝ 1 φ)
    (hs : Qg φ) : (∫ z, ahO φ z) = 0 := by
  have hdi (v : ℂ) : Integrable (fun z => fderiv ℝ φ z v) := by
    have hc : Qm (fun z => fderiv ℝ φ z v) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact hc.integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v)
  have hz (v : ℂ) : (∫ z, fderiv ℝ φ z v) = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := φ) (g := fun _ : ℂ => (1 : ℂ)) (v := v)
      (by simpa only [mul_one] using hdi v)
      (by simp)
      (by simpa only [mul_one] using hφ.continuous.integrable_of_hasCompactSupport hs)
      (fun z _ => hφ.differentiable one_ne_zero z)
      (fun _ _ => differentiableAt_const _)
    simpa only [fderiv_const_apply, zero_apply, mul_zero, integral_zero, mul_one,
      eq_neg_iff_add_eq_zero, zero_add] using h
  simp only [ahO, bfo, smul_apply, add_apply, ContinuousLinearMap.apply_apply,
    smul_eq_mul]
  rw [integral_const_mul, integral_add (hdi 1) ((hdi I).const_mul I),
    integral_const_mul, hz 1, hz I]
  ring
theorem tUY {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [Qy B] [NormOneClass B]
    {A : ℂ → B} {R B0 : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B0) (hA : AEStronglyMeasurable A volume)
    (hs : Function.support A ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖A z‖ ≤ B0) (cQ : 8 * R * B0 < 1 / 2)
    (L : B →L[ℂ] ℂ) (φ : ℂ → ℂ) (hφ : Qk ℝ 1 φ)
    (hφs : Qg φ) :
    (∫ z, ahO φ z * L (aAT A z)) =
      -∫ z, φ z * L (A z * aAT A z) := by
  have hP := d5U hR hB hA hs hb cQ
  have hPb (z : ℂ) : ‖aAT A z‖ ≤ 2 := by
    have h := norm_le_norm_sub_add (aAT A z) (1 : B)
    rw [norm_one] at h
    linarith [hP.2.2.1 z]
  let G (z : ℂ) := A z * aAT A z
  have hG : AEStronglyMeasurable G volume := hA.mul hP.1.aestronglyMeasurable
  have hGs : Function.support G ⊆ closedBall (0 : ℂ) R :=
    (Function.support_mul_subset_left _ _).trans hs
  have hGb (z : ℂ) : ‖G z‖ ≤ B0 * 2 :=
    (norm_mul_le _ _).trans (mul_le_mul (hb z) (hPb z) (norm_nonneg _) hB)
  let g (z : ℂ) := L (G z)
  have hg : AEStronglyMeasurable g volume := L.continuous.comp_aestronglyMeasurable hG
  have hgs : Function.support g ⊆ closedBall (0 : ℂ) R :=
    (Function.support_comp_subset (map_zero L) G).trans hGs
  have hgb (z : ℂ) : ‖g z‖ ≤ ‖L‖ * (B0 * 2) :=
    (L.le_opNorm (G z)).trans (mul_le_mul_of_nonneg_left (hGb z) (norm_nonneg L))
  have tUZ : MemLp g 2 volume := k2G hg hgs hgb 2
  have heq (z : ℂ) : L (aAT A z) = L 1 + av2 g z := by
    rw [hP.2.1 z, map_add, olG L hG hGs hGb]
  have hd : Qm (ahO φ) := eL5 hφ
  have hds : Qg (ahO φ) := h4Y hφs
  have hi0 : Integrable (fun z => ahO φ z * L 1) :=
    (hd.integrable_of_hasCompactSupport hds).mul_const _
  have hi1 : Integrable (fun z => ahO φ z * av2 g z) := by
    have hc := jr5 (by positivity) hg hgs hgb
    exact (hd.mul hc).integrable_of_hasCompactSupport hds.mul_right
  simp_rw [heq, mul_add]
  rw [integral_add hi0 hi1, integral_mul_const, tUX hφ hφs,
    zero_mul, zero_add]
  exact tU0 hR (by positivity) tUZ hgs hgb φ hφ hφs
end PoincareMT.amO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap Convolution
namespace PoincareMT.amO
theorem tVf {k F : ℂ → ℂ}
    (hk : Qk ℝ 1 k) (hs : Qg k)
    (hF : LocallyIntegrable F volume) (x : ℂ) :
    ahO (k ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] F) x =
      ∫ w, ahO k (x - w) * F w := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  have hd (v : ℂ) :
      fderiv ℝ (k ⋆[L, volume] F) x v = ∫ w, fderiv ℝ k (x - w) v * F w := by
    rw [← convolution_flip]
    have h := hs.hasFDerivAt_convolution_right L.flip hF hk x
    rw [h.fderiv, convolution_precompR_apply L.flip hF (hs.fderiv ℝ)
      (hk.continuous_fderiv one_ne_zero)]
    rfl
  have hi (v : ℂ) : Integrable (fun w => fderiv ℝ k (x - w) v * F w) :=
    (hs.fderiv_apply ℝ v).convolutionExists_right L.flip hF
      ((hk.continuous_fderiv one_ne_zero).clm_apply continuous_const) x
  change ahO (k ⋆[L, volume] F) x = _
  simp only [ahO, bfo, smul_apply, add_apply, ContinuousLinearMap.apply_apply,
    smul_eq_mul, hd]
  rw [← integral_const_mul, ← integral_add (hi 1) ((hi I).const_mul I),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with w
  ring
theorem om6 {k F : ℂ → ℂ} {U : Set ℂ}
    (hk : Qk ℝ ∞ k) (hs : Qg k)
    (hF : LocallyIntegrable F volume)
    (aaj : ∀ φ : 𝓢(ℂ, ℂ), Qg (φ : ℂ → ℂ) →
      tsupport (φ : ℂ → ℂ) ⊆ U → (∫ w, ahO φ w * F w) = 0)
    (x : ℂ) (hU : ∀ w, x - w ∈ tsupport k → w ∈ U) :
    ahO (k ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] F) x = 0 := by
  let ψ (w : ℂ) := k (x - w)
  have hψ : Qk ℝ ∞ ψ := hk.comp (contDiff_const.sub contDiff_id)
  have hψs : Qg ψ := hs.comp_homeomorph (Homeomorph.subLeft x)
  have hψU : tsupport ψ ⊆ U := by
    change tsupport (k ∘ Homeomorph.subLeft x) ⊆ U
    rw [tsupport_comp_eq_preimage]
    exact fun w hw => hU w hw
  have hbar (w : ℂ) : ahO ψ w = -ahO k (x - w) := by
    have hd := ((hk.differentiable (by simp)) (x - w)).hasFDerivAt.comp w
      ((hasFDerivAt_const x w).sub (hasFDerivAt_id w))
    change HasFDerivAt ψ _ w at hd
    simp only [ahO, hd.fderiv, bfo, smul_apply, add_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
      zero_sub, neg_apply, ContinuousLinearMap.id_apply, map_neg, smul_eq_mul]
    ring
  have af3 := aaj (hψs.toSchwartzMap hψ) hψs hψU
  change (∫ w, ahO ψ w * F w) = 0 at af3
  simp_rw [hbar, neg_mul] at af3
  rw [integral_neg, neg_eq_zero] at af3
  rw [tVf (hk.of_le (by simp)) hs hF]
  exact af3
end PoincareMT.amO
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Complex
open scoped Topology ContDiff
namespace PoincareMT.amO
theorem om7 {p q : ℂ → ℂ} {z : ℂ}
    (hp : Qn ℝ p z) (hq : Qn ℝ q z) :
    ahO (fun w => p w * q w) z = ahO p z * q z + p z * ahO q z := by
  have hd := hp.hasFDerivAt.mul hq.hasFDerivAt
  change HasFDerivAt (fun w => p w * q w) _ z at hd
  simp only [ahO, hd.fderiv, bfo, smul_apply, add_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  ring
theorem tU3 {F G q : ℂ → ℂ} {U : Set ℂ}
    (hF : LocallyIntegrable F volume) (hG : LocallyIntegrable G volume)
    (hq : Qk ℝ 1 q)
    (aaj : ∀ φ : ℂ → ℂ, Qk ℝ 1 φ → Qg φ →
      tsupport φ ⊆ U → (∫ z, ahO φ z * F z) = -∫ z, φ z * G z)
    (φ : ℂ → ℂ) (hφ : Qk ℝ 1 φ) (hs : Qg φ)
    (hU : tsupport φ ⊆ U) :
    (∫ z, ahO φ z * (q z * F z)) =
      -∫ z, φ z * (ahO q z * F z + q z * G z) := by
  have hqd := eL5 hq
  have hφd := eL5 hφ
  have tVe : Qg (ahO φ) := by
    apply hs.of_isClosed_subset (isClosed_tsupport _)
    exact (tsupport_comp_subset (map_zero bfo) (fderiv ℝ φ)).trans
      (tsupport_fderiv_subset ℝ)
  have hi (f : ℂ → ℂ) (hc : Qm f) (hf : Qg f) :
      Integrable (fun z => f z * F z) := by
    simpa only [smul_eq_mul] using hF.integrable_smul_left_of_hasCompactSupport hc hf
  have hiA : Integrable (fun z => (ahO φ z * q z) * F z) :=
    hi _ (hφd.mul hq.continuous) tVe.mul_right
  have hiB : Integrable (fun z => (φ z * ahO q z) * F z) :=
    hi _ (hφ.continuous.mul hqd) hs.mul_right
  have hiC : Integrable (fun z => (φ z * q z) * G z) := by
    simpa only [smul_eq_mul, Pi.mul_apply] using hG.integrable_smul_left_of_hasCompactSupport
      (hφ.continuous.mul hq.continuous) hs.mul_right
  have af3 := aaj (fun z => φ z * q z) (hφ.mul hq) hs.mul_right
    (tsupport_mul_subset_left.trans hU)
  have hprod (z : ℂ) : ahO (fun w => φ w * q w) z =
      ahO φ z * q z + φ z * ahO q z :=
    om7 (hφ.differentiable one_ne_zero z) (hq.differentiable one_ne_zero z)
  simp_rw [hprod, add_mul] at af3
  rw [integral_add hiA hiB] at af3
  have heq : (∫ z, (ahO φ z * q z) * F z) =
      -((∫ z, (φ z * ahO q z) * F z) + ∫ z, (φ z * q z) * G z) := by
    linear_combination af3
  calc
    _ = ∫ z, (ahO φ z * q z) * F z := by simp_rw [mul_assoc]
    _ = _ := heq
    _ = _ := by
      rw [← integral_add hiB hiC]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with z
      ring
end PoincareMT.amO
end
section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.ak2
theorem tRe
    {h : RiemannianMetric 2 aW} (D : aO h)
    {x : aW} {c : aW → ℝ}
    (abP : ∀ᶠ y in 𝓝 x, ∀ i j : Fin 2,
      h.inner y (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ j) = if i = j then c y else 0) :
    (∑ i : Fin 2, ajw D x
      (EuclideanSpace.basisFun (Fin 2) ℝ i)
      (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let S : aW := ajw D x (e 0) (e 0) +
    ajw D x (e 1) (e 1)
  have hp (i j k : Fin 2) :
      fderiv ℝ (fun y => h.inner y (e i) (e j)) x (e k) =
        if i = j then fderiv ℝ c x (e k) else 0 := by
    have he : (fun y => h.inner y (e i) (e j)) =ᶠ[𝓝 x]
        (fun y => if i = j then c y else 0) := abP.mono fun y hy => hy i j
    rw [he.fderiv_eq]
    split_ifs <;> simp
  have hpair (k : Fin 2) : h.inner x S (e k) = 0 := by
    have h0 := D.bZK x (e 0) (e 0) (e k)
    have h1 := D.bZK x (e 1) (e 1) (e k)
    change 2 * h.inner x (ajw D x (e 0) (e 0)) (e k) = _ at h0
    change 2 * h.inner x (ajw D x (e 1) (e 1)) (e k) = _ at h1
    rw [hp, hp, hp] at h0 h1
    dsimp only [S]
    simp only [map_add, add_apply]
    fin_cases k <;> norm_num at h0 h1 ⊢ <;> linarith
  have hnorm : h.inner x S S = 0 := by
    have he : S = ∑ i : Fin 2, e.repr S i • e i := (e.sum_repr S).symm
    nth_rw 2 [he]
    simp only [map_sum, map_smul, hpair, smul_zero, Finset.sum_const_zero]
  have hS : S = 0 := by
    by_contra hn
    exact (h.pos x S hn).ne' hnorm
  simpa only [Fin.sum_univ_two, e, S] using hS
end PoincareMT.ak2
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem k2F
    {g : RiemannianMetric n M} (D : aO g)
    (f : aW → M) (z : aW) (c : ℝ)
    (abP : xZ g f z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    c9x D f z = ∑ i : Fin 2, D.e4 (f z)
      (mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  let e : Fin 2 → Qc (𝓡 n) (f z) := fun i =>
    mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let R : Matrix (Fin 2) (Fin 2) ℝ := fun i j => D.e4 (f z) (e i) (e j)
  have hdet : (xZ g f z).det = c ^ 2 := by
    simp only [abP, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hdensity := h4B g f z c abP
  change (if (xZ g f z).det = 0 then 0
    else Matrix.trace ((xZ g f z)⁻¹ * R) * abV g f z) =
      ∑ i, D.e4 (f z) (e i) (e i)
  by_cases hc : c = 0
  · have he (i : Fin 2) : e i = 0 := by
      by_contra hne
      have hdiag := congrArg (fun G : Matrix (Fin 2) (Fin 2) ℝ => G i i) abP
      have hzero : g.inner (f z) (e i) (e i) = 0 := by
        simpa only [Matrix.smul_apply, hc, zero_smul, xZ, e] using hdiag
      exact (g.pos (f z) (e i) hne).ne' hzero
    simp only [hdet, hc, zero_pow two_ne_zero, if_true, he, aO.e4,
      aO.jW, map_zero, Finset.sum_const_zero]
  · let : Invertible c := invertibleOfNonzero hc
    have htrace : Matrix.trace R = ∑ i : Fin 2, D.e4 (f z) (e i) (e i) := rfl
    rw [if_neg (by rw [hdet]; exact pow_ne_zero 2 hc), hdensity, abP,
      Matrix.inv_smul (1 : Matrix (Fin 2) (Fin 2) ℝ) c (by simp), inv_one,
      smul_mul_assoc, Matrix.one_mul, Matrix.trace_smul, htrace, invOf_eq_inv, smul_eq_mul]
    field_simp
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace PoincareMT.ak2
variable {E : Type*} [Qf E] [Qp ℝ E]
  {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem kHS (D : aO g)
    {F W : E → Qa ℝ (Fin n)} {x : E}
    (hF : Jd ℝ ∞ F x) (hW : Jd ℝ ∞ W x) (u v : E) :
    awK D F (fun y => awK D F W y v) x u -
      awK D F (fun y => awK D F W y u) x v =
    D.curvature (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) (W x) := by
  have hFd : DifferentiableAt ℝ F x := hF.differentiableAt (by simp)
  have hWd : DifferentiableAt ℝ W x := hW.differentiableAt (by simp)
  have hdF : Qn ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hdW : Qn ℝ (fderiv ℝ W) x :=
    (hW.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hΓ := (bEz D).differentiable (by simp)
  have hΓF : Qn ℝ (fun y => ajw D (F y)) x :=
    (hΓ (F x)).comp x hFd
  have hiter (a b : E) :
      awK D F (fun y => awK D F W y b) x a =
        fderiv ℝ (fderiv ℝ W) x a b +
        (fderiv ℝ (ajw D) (F x) (fderiv ℝ F x a)
          (fderiv ℝ F x b) (W x) +
        ajw D (F x) (fderiv ℝ (fderiv ℝ F) x a b) (W x) +
        ajw D (F x) (fderiv ℝ F x b) (fderiv ℝ W x a)) +
        ajw D (F x) (fderiv ℝ F x a)
          (fderiv ℝ W x b + ajw D (F x) (fderiv ℝ F x b) (W x)) := by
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
        fderiv ℝ (ajw D) (F x) a b c := by
    change fderiv ℝ (fun y => ajw D y b c) (F x) a = _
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
  simp only [map_add, ← e84]
  abel
end PoincareMT.ak2
end
end
section
noncomputable section
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff
namespace PoincareMT.ak2
variable {E : Type*} [Qf E] [Qp ℝ E]
omit [Qp ℝ E] in
private theorem tSY
    {D : ℂ → E} {a b delta : ℝ}
    (hD : MemLp D 2 (volume.restrict
      (measurableEquivRealProd ⁻¹' (Icc a b ×ˢ Ioo (0 : ℝ) delta)))) :
    IntegrableOn (fun h : ℝ => ∫ t in Icc a b, ‖D ((t : ℂ) + (h : ℂ) * I)‖ ^ 2)
      (Ioo (0 : ℝ) delta) := by
  let p := measurableEquivRealProd
  have hs : MeasurableSet (p ⁻¹' (Icc a b ×ˢ Ioo (0 : ℝ) delta)) :=
    p.measurable (measurableSet_Icc.prod measurableSet_Ioo)
  have hpre : p.symm ⁻¹' (p ⁻¹' (Icc a b ×ˢ Ioo (0 : ℝ) delta)) =
      Icc a b ×ˢ Ioo (0 : ℝ) delta := by
    ext z
    simp only [mem_preimage, p.apply_symm_apply]
  have hmp := (volume_preserving_equiv_real_prod.symm).restrict_preimage hs
  have hi := hmp.integrable_comp_of_integrable hD.norm.integrable_sq
  have hp : Integrable (fun z : ℝ × ℝ => ‖D (p.symm z)‖ ^ 2)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Ioo (0 : ℝ) delta))) := by
    change Integrable (fun z : ℝ × ℝ => ‖D (p.symm z)‖ ^ 2)
      (volume.restrict (p.symm ⁻¹' (p ⁻¹' (Icc a b ×ˢ Ioo (0 : ℝ) delta)))) at hi
    rw [hpre] at hi
    simpa +instances only [Measure.prod_restrict, Measure.volume_eq_prod] using! hi
  have heq (t h : ℝ) : p.symm (t, h) = (t : ℂ) + (h : ℂ) * I := by
    apply Complex.ext <;> simp [p]
  simpa only [heq, IntegrableOn] using hp.integral_prod_right
theorem tSZ
    {N : ℂ → E} {a b delta : ℝ} (hab : a ≤ b)
    (hN : ∀ h ∈ Ioo (0 : ℝ) delta, ∀ t ∈ Icc a b,
      Qn ℝ N ((t : ℂ) + (h : ℂ) * I))
    (hD : MemLp (fun z => fderiv ℝ N z 1) 2 (volume.restrict
      (measurableEquivRealProd ⁻¹' (Icc a b ×ˢ Ioo (0 : ℝ) delta)))) :
    IntegrableOn (fun h : ℝ => ∫ t in a..b,
      ‖deriv (fun s : ℝ => N ((s : ℂ) + (h : ℂ) * I)) t‖ ^ 2)
      (Ioo (0 : ℝ) delta) := by
  apply (tSY hD).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hs : Qu (fun s : ℝ => (s : ℂ) + (h : ℂ) * I) 1 t :=
    ofRealCLM.hasDerivAt.add_const _
  dsimp only
  have hd := ((hN h hh t ht).hasFDerivAt.comp_hasDerivAt t hs).deriv
  change deriv (fun s : ℝ => N ((s : ℂ) + (h : ℂ) * I)) t = _ at hd
  rw [hd]
theorem tS0 {ι : Type*} [Finite ι]
    (N : ι → ℂ → E) (a b : ι → ℝ) {delta : ℝ} (hd : 0 < delta)
    (hab : ∀ i, a i ≤ b i)
    (hN : ∀ i, ∀ h ∈ Ioo (0 : ℝ) delta, ∀ t ∈ Icc (a i) (b i),
      Qn ℝ (N i) ((t : ℂ) + (h : ℂ) * I))
    (hD : ∀ i, MemLp (fun z => fderiv ℝ (N i) z 1) 2 (volume.restrict
      (measurableEquivRealProd ⁻¹' (Icc (a i) (b i) ×ˢ Ioo (0 : ℝ) delta))))
    {Good : ℝ → Prop} (adX : ∀ᵐ h ∂volume.restrict (Ioo (0 : ℝ) delta), Good h) :
    ∃ h : ℕ → ℝ, (∀ n, h n ∈ Ioo (0 : ℝ) delta ∧ Good (h n)) ∧
      Tendsto h atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => h n * ∫ t in (a i)..(b i),
        ‖deriv (fun s : ℝ => N i ((s : ℂ) + (h n : ℂ) * I)) t‖ ^ 2)
        atTop (𝓝 0) := by
  classical
  let := Fintype.ofFinite ι
  let Ei := fun (i : ι) (h : ℝ) => ∫ t in (a i)..(b i),
    ‖deriv (fun s : ℝ => N i ((s : ℂ) + (h : ℂ) * I)) t‖ ^ 2
  let E0 := fun h => ∑ i, Ei i h
  have hEi (i : ι) : IntegrableOn (Ei i) (Ioo (0 : ℝ) delta) :=
    tSZ (hab i) (hN i) (hD i)
  have hE : IntegrableOn E0 (Ioo (0 : ℝ) delta) :=
    integrable_finsetSum _ (fun i _ => hEi i)
  have hn (i : ι) (h : ℝ) : 0 ≤ Ei i h :=
    intervalIntegral.integral_nonneg (hab i) (fun _ _ => sq_nonneg _)
  have hnE (h : ℝ) : 0 ≤ E0 h := Finset.sum_nonneg (fun i _ => hn i h)
  have hpre : (fun r : ℝ => 1 - r) ⁻¹' Ioo (0 : ℝ) delta = Ioo (1 - delta) 1 := by
    ext r
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hp := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := delta))
  have hEr : IntegrableOn (fun r => E0 (1 - r)) (Ioo (1 - delta) 1) := by
    simpa only [hpre, Function.comp_def, IntegrableOn] using hp.integrable_comp_of_integrable hE
  have hGr : ∀ᵐ r ∂volume.restrict (Ioo (1 - delta) 1),
      0 ≤ E0 (1 - r) ∧ Good (1 - r) := by
    have hg : ∀ᵐ r ∂volume.restrict ((fun r : ℝ => 1 - r) ⁻¹' Ioo (0 : ℝ) delta),
        Good (1 - r) := ae_of_ae_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ adX)
    rw [hpre] at hg
    exact hg.mono fun r hr => ⟨hnE _, hr⟩
  obtain ⟨r, hr, hrt, hEt⟩ := tS1 (show 1 - delta < 1 by linarith) hEr hGr
  let h := fun n => 1 - r n
  have hh (n : ℕ) : h n ∈ Ioo (0 : ℝ) delta := by
    obtain ⟨hl, hu⟩ := (hr n).1
    exact ⟨by dsimp only [h]; linarith, by dsimp only [h]; linarith⟩
  refine ⟨h, fun n => ⟨hh n, (hr n).2.2⟩, ?_, ?_⟩
  · simpa only [sub_self, h] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hrt
  · intro i
    apply squeeze_zero
      (fun n => mul_nonneg (hh n).1.le (hn i _))
      (fun n => mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => hn j (h n)) (Finset.mem_univ i)) (hh n).1.le)
    exact hEt
end PoincareMT.ak2
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Set.Icc a b)}
noncomputable def jrv.tobbY (E : jrv F) :
    bbY F where
  K0 := E.K0
  K1 := E.K1
  K2 := E.K2
  nonnegative := E.nonnegative
  bounds := E.bounds
  product := fun circumference h => (Classical.choice (E.jrw circumference h)).product
  joH := fun circumference h =>
    (Classical.choice (E.jrw circumference h)).joH
  cPJ := fun circumference h =>
    (Classical.choice (E.jrw circumference h)).bounds
theorem tBT [T2Space M] [SecondCountableTopology M]
    (cZh : dOo.{u}) (hcompact : Qi (Set.univ : Set M)) :
    Nonempty (bbY F) := by
  obtain ⟨E⟩ := cZh n M a b F hcompact
  exact ⟨E.tobbY⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) {c d : ℝ → ℝ → M} {t x : ℝ}
theorem d5e (h : ∀ y, c y t = d y t) :
    oc F c t x = oc F d t x :=
  congrArg (fun gamma : ℝ → M => oc F (fun y _ => gamma y) t x) (funext h)
theorem fH7 (h : ∀ y, c y t = d y t) :
    abB F c t x = abB F d t x :=
  congrArg (fun gamma : ℝ → M => abB F (fun y _ => gamma y) t x)
    (funext h)
theorem oeM (h : ∀ y, c y t = d y t) :
    ah2 F c t x = ah2 F d t x :=
  congrArg (fun gamma : ℝ → M => ah2 F (fun y _ => gamma y) t x) (funext h)
theorem tPM (h : ∀ y, c y t = d y t) (epsilon : ℝ) :
    ati F c epsilon t x = ati F d epsilon t x :=
  congrArg (fun gamma : ℝ → M =>
    ati F (fun y _ => gamma y) epsilon t x) (funext h)
theorem k0F (h : ∀ y, c y t = d y t) :
    ajm F c t x = ajm F d t x :=
  congrArg (fun gamma : ℝ → M => ajm F (fun y _ => gamma y) t x) (funext h)
theorem ojC (h : ∀ y, c y t = d y t) (f : ℝ → ℝ) :
    am2 F c t f x = am2 F d t f x :=
  congrArg (fun gamma : ℝ → M => am2 F (fun y _ => gamma y) t f x)
    (funext h)
theorem oeB (h : ∀ y, c y t = d y t) : aik F c t = aik F d t :=
  congrArg (fun gamma : ℝ → M => aik F (fun y _ => gamma y) t) (funext h)
theorem oeC (h : ∀ y, c y t = d y t) :
    aDk F c t = aDk F d t :=
  congrArg (fun gamma : ℝ → M => aDk F (fun y _ => gamma y) t) (funext h)
section h4b
variable {F' : bY n M (Set.Icc a b)} {circumference : ℝ}
  (P : oY.ac5 F' circumference) {c d : ℝ → ℝ → P.charts.Point}
theorem kXn (h : ∀ y, c y t = d y t) :
    aoD P c t x = aoD P d t x :=
  congrArg (fun gamma : ℝ → P.charts.Point => aoD P (fun y _ => gamma y) t x)
    (funext h)
theorem oeE (h : ∀ y, c y t = d y t) (epsilon : ℝ) :
    bml P c epsilon t x = bml P d epsilon t x :=
  congrArg (fun gamma : ℝ → P.charts.Point =>
    bml P (fun y _ => gamma y) epsilon t x) (funext h)
end h4b
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
  {a b : ℝ}
structure cGY (F : bY 3 M (Set.Icc a b))
    (Gamma : Qz abk (yW (M := M)))
    (zeta : ℝ) where
  count : ℕ
  gqK : 0 < count
  polygon : abk →
    aO2 (F.metric a) (F.connection a) count
  odE : ∀ z (j : Fin count),
    (polygon z).vertices j = qo (Gamma z) (acv count j)
  family : Qz abk (yW (M := M))
  eK3 : a0w family
  homotopic : Gamma.Homotopic family
  eK4 : ∀ z x,
    qo (family z) x = aZx (polygon z) x
  dOn : ∀ z,
    Qj 𝓘(ℝ, ℝ) (𝓡 3) ∞ (qo (family z))
  gqL : Qm (fun z : abk × ℝ =>
    bsK (n := 3) (qo (family z.1)) z.2)
  gqM : Qm (fun z : abk × ℝ =>
    dOm (F.connection a) (qo (family z.1)) z.2)
  gqN : ∀ z,
    0 ≤ ayZ (F.metric a) (Gamma z) - ayZ (F.metric a) (family z) ∧
      ayZ (F.metric a) (Gamma z) - ayZ (F.metric a) (family z) < zeta
  eK5 : ∀ z,
    |als (F.metric a) (family z) - als (F.metric a) (Gamma z)| < zeta
structure ept
    {F : bY 3 M (Set.Icc a b)}
    {Gamma : Qz abk (yW (M := M))}
    {zeta circumference : ℝ}
    (P : oY.ac5 F circumference)
    (approximation : cGY F Gamma zeta) where
  curve : abk → ℝ → ℝ → P.charts.Point
  shrinking : ∀ z, aeE P.flow (curve z)
  odF : ∀ z,
    bom P.flow (curve z) (Set.Icc a b)
  cGZ : ∀ z x,
    curve z x a = aOo P (qo (approximation.family z)) x
  ckY : ∀ z t, t ∈ Set.Icc a b → aKM P (fun x => curve z x t) t
  degree_one : ∀ z t, t ∈ Set.Icc a b →
    ∃ lift : cPI P (fun x => curve z x t), lift.degree = 1
  tA3 : Qm (fun p : abk × ℝ × Set.Icc a b =>
    curve p.1 p.2.1 p.2.2.1)
  bbX : Qm (fun p : abk × ℝ × Set.Icc a b =>
    bsK (n := 3 + 1) (fun x => curve p.1 x p.2.2.1) p.2.1)
  projected : Set.Icc a b → Qz abk (yW (M := M))
  joG : Qm (fun p : Set.Icc a b × abk =>
    projected p.1 p.2)
  fHl : ∀ (t : Set.Icc a b) z x,
    qo (projected t z) x = (curve z x t.1).1
  fHm : ∀ ha : a ∈ Set.Icc a b,
    projected ⟨a, ha⟩ = approximation.family
  hOl : ∀ t, a0w (projected t)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem tF2
    (F : bY n M (Icc a b))
    {e : M → W} (he : Qj (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qt 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {J : Set ℝ} {s : ℝ} (hs : s ∈ J) {c d : ℝ → ℝ → M}
    (hc : akG F c J) (hd : bxP F d J)
    (hcs : Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun x => c x s))
    (hds : Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun x => d x s))
    {phi : ℝ → ℝ} (jw : Qm phi)
    (hrel : ∀ t ∈ J, ∀ x, c x t = d (phi x) t) :
    Qk ℝ ∞ phi ∧ bxP F c J := by
  let f : ℝ → W := fun y => e (d y s)
  have hf : Qk ℝ ∞ f := (he.comp hds).contDiff
  have z4 := (b9I hd.1 he).2.1
  have hleft := (boq he hU heU hρ hρe).2.2
  have hne (y : ℝ) : deriv f y ≠ 0 := by
    have hder : Qu f
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (d y s)
          (jV (n := n) (fun z => d z s) y)) y := z4 s hs y
    rw [hder.deriv]
    intro hz
    have h := hleft (d y s) (jV (n := n) (fun z => d z s) y)
    erw [hz, map_zero] at h
    exact hd.1.immersed s hs y h.symm
  have hfc : Qk ℝ ∞ (f ∘ phi) := by
    have heq : f ∘ phi = fun x => e (c x s) :=
      funext fun x => congrArg e (hrel s hs x).symm
    rw [heq]
    exact (he.comp hcs).contDiff
  have bK0 : Qk ℝ ∞ phi := contDiff_iff_contDiffAt.mpr fun x =>
    ogm (by simp) (jw.continuousAt)
      hf.contDiffAt (hne (phi x)) hfc.contDiffAt
  have hmap : Qj 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : ℝ × ℝ => (phi z.1, z.2)) :=
    ((bK0.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  refine ⟨bK0, hc, ?_⟩
  apply (hd.2.comp hmap.contMDiffOn (fun z hz => ⟨mem_univ _, hz.2⟩)).congr
  intro z hz
  exact hrel z.2 (interior_subset hz.2) z.1
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem tKp
    {F : bY n M (Icc a b)} {c : ℝ → ℝ → M} {J : Set ℝ}
    (hc : akG F c J) {e : M → W}
    (he : Qj (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {r : ℝ → W} (hr : Qk ℝ 1 r) (b5d : Function.Periodic r c9)
    {s T : ℝ} (hsT : s < T) (hJ : Icc s T ⊆ J)
    {eps eta : ℝ} (_heps : 0 < eps) (_heta : 0 < eta)
    (lZ : ∀ x, ‖e (c x s) - r x‖ < eps)
    (fO : ∀ x, ‖deriv (fun y => e (c y s)) x - deriv r x‖ < eta) :
    ∃ tau : ℝ, s < tau ∧ tau ≤ T ∧ ∀ t ∈ Icc s tau, ∀ x,
      ‖e (c x t) - r x‖ < eps ∧
      ‖deriv (fun y => e (c y t)) x - deriv r x‖ < eta := by
  obtain ⟨h0E, _, hq, hq₁, _⟩ := b9I hc he
  let K := Icc (0 : ℝ) c9
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let S := Icc s T
  let s₀ : S := ⟨s, le_rfl, hsT.le⟩
  let f : S × K → W × W := fun p =>
    (e (c p.2.1 p.1.1) - r p.2.1,
      deriv (fun y => e (c y p.1.1)) p.2.1 - deriv r p.2.1)
  have hswap : Qm (fun p : S × K => (p.2.1, p.1.1)) :=
    (continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst)
  have hmap (p : S × K) : (p.2.1, p.1.1) ∈ univ ×ˢ J :=
    ⟨mem_univ _, hJ p.1.2⟩
  have hf : Qm f :=
    ((hq.comp_continuous hswap hmap).sub
      (hr.continuous.comp (continuous_subtype_val.comp continuous_snd))).prodMk
      ((hq₁.comp_continuous hswap hmap).sub
        (hr.continuous_deriv_one.comp (continuous_subtype_val.comp continuous_snd)))
  have z5 (x : K) : f (s₀, x) ∈ Metric.ball (0 : W) eps ×ˢ Metric.ball (0 : W) eta := by
    simpa only [f, s₀, mem_prod, Metric.mem_ball, dist_zero_right] using
      And.intro (lZ x.1) (fO x.1)
  obtain ⟨δ, hδ, iJ⟩ := jp7 hf
    (Metric.isOpen_ball.prod Metric.isOpen_ball) z5
  let tau := min T (s + δ / 2)
  have gr2 : s < tau := lt_min hsT (by linarith)
  have b5j : tau ≤ T := min_le_left _ _
  have hper (t : ℝ) (ht : t ∈ Icc s T) :
      Function.Periodic (fun x =>
        (e (c x t) - r x, deriv (fun y => e (c y t)) x - deriv r x)) c9 := by
    have hp : Function.Periodic (fun x => e (c x t)) c9 :=
      fun x => congrArg e (hc.periodic t (hJ ht) x)
    have hp₁ := hp.a2J
      ((h0E t (hJ ht)).differentiable (by norm_num))
    have hr₁ := b5d.a2J (hr.differentiable (by norm_num))
    intro x
    exact Prod.ext (congrArg₂ (fun u v : W => u - v) (hp x) (b5d x))
      (congrArg₂ (fun u v : W => u - v) (hp₁ x) (hr₁ x))
  have hP : 0 < c9 := by unfold c9; positivity
  refine ⟨tau, gr2, b5j, fun t ht x => ?_⟩
  have htS : t ∈ S := ⟨ht.1, ht.2.trans b5j⟩
  have htδ : dist (⟨t, htS⟩ : S) s₀ < δ := by
    have j4 : t ≤ s + δ / 2 := ht.2.trans (min_le_right _ _)
    change dist t s < δ
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith
  obtain ⟨y, hy, heq⟩ := (hper t htS).exists_mem_Ico₀ hP x
  have hyK : y ∈ K := ⟨hy.1, hy.2.le⟩
  have bgC := iJ ⟨t, htS⟩ htδ ⟨y, hyK⟩
  change (e (c y t) - r y, deriv (fun z => e (c z t)) y - deriv r y) ∈
    Metric.ball (0 : W) eps ×ˢ Metric.ball (0 : W) eta at bgC
  rw [← heq] at bgC
  simpa only [mem_prod, Metric.mem_ball, dist_zero_right] using bgC
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
structure b46 (F : bY n M (Set.Icc a b)) : Prop where
  kWd : ∀ gamma : ℝ → M,
    Function.Periodic gamma c9 →
    Qj 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma →
    (∀ x, jV (n := n) gamma x ≠ 0) →
      ∃ T : ℝ, a < T ∧ T ≤ b ∧ ∃ c : ℝ → ℝ → M,
        akG F c (Set.Icc a T) ∧
        (∀ x, c x a = gamma x) ∧
        bom F c (Set.Icc a T)
  tA1 : ∀ gamma : ℝ → M,
    Function.Periodic gamma c9 →
    Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ gamma →
    (∀ x, jV (n := n) gamma x ≠ 0) →
      ∃ T : ℝ, a < T ∧ T ≤ b ∧ ∃ c : ℝ → ℝ → M,
        bxP F c (Set.Icc a T) ∧
        (∀ x, c x a = gamma x) ∧
        bom F c (Set.Icc a T)
  kWe : ∀ (T : ℝ), a < T → T ≤ b →
    ∀ c d : ℝ → ℝ → M,
      akG F c (Set.Icc a T) →
      akG F d (Set.Icc a T) →
      (∀ x, c x a = d x a) →
        ∀ t ∈ Set.Icc a T, ∀ x, c x t = d x t
  tA2 : ∀ (T : ℝ), a < T → T ≤ b →
    ∀ c d : ℝ → ℝ → M,
      akG F c (Set.Ico a T) →
      akG F d (Set.Ico a T) →
      (∀ x, c x a = d x a) →
        ∀ t ∈ Set.Ico a T, ∀ x, c x t = d x t
  odB : ∀ (T : ℝ), a < T → T ≤ b →
    ∀ (J : Set ℝ), (J = Set.Icc a T ∨ J = Set.Ico a T) →
      ∀ c : ℝ → ℝ → M, akG F c J →
        bom F c J
  odC : ∀ (T : ℝ), a < T → T ≤ b →
    ∀ (J : Set ℝ), (J = Set.Icc a T ∨ J = Set.Ico a T) →
      ∀ c : ℝ → ℝ → M, akG F c J →
        Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun x => c x a) →
          bxP F c J
  continuation : ∀ (T : ℝ), a < T → T ≤ b →
    ∀ (c : ℝ → ℝ → M), akG F c (Set.Ico a T) →
      ∀ (K : ℝ), 0 ≤ K →
        (∀ t ∈ Set.Ico a T, ∀ x, ah2 F c t x ≤ K) →
          ∃ T' : ℝ, T ≤ T' ∧ T' ≤ b ∧ (T < b → T < T') ∧
            ∃ d : ℝ → ℝ → M,
              akG F d (Set.Icc a T') ∧
              ∀ t ∈ Set.Ico a T, ∀ x, d x t = c x t
  odD : ∀ (Z : Type u) [Qb Z] [CompactSpace Z]
    (gamma : Z → ℝ → M),
    Qm (fun z : Z × ℝ => gamma z.1 z.2) →
    Qm (fun z : Z × ℝ => bsK (n := n) (gamma z.1) z.2) →
    Qm (fun z : Z × ℝ =>
      dOm (F.connection a) (gamma z.1) z.2) →
    (∀ z, Function.Periodic (gamma z) c9) →
    (∀ z, Qj 𝓘(ℝ, ℝ) (𝓡 n) 2 (gamma z)) →
    (∀ z x, jV (n := n) (gamma z) x ≠ 0) →
      ∃ T : ℝ, a < T ∧ T ≤ b ∧ ∃ c : Z → ℝ → ℝ → M,
        (∀ z, akG F (c z) (Set.Icc a T)) ∧
        (∀ z x, c z x a = gamma z x) ∧
        (∀ z, bom F (c z) (Set.Icc a T)) ∧
        Qm (fun z : (Z × ℝ) × Set.Icc a T => c z.1.1 z.1.2 z.2) ∧
        Qm (fun z : (Z × ℝ) × Set.Icc a T =>
          bsK (n := n) (fun x => c z.1.1 x z.2) z.1.2) ∧
        Qm (fun z : (Z × ℝ) × Set.Icc a T =>
          dOm (F.connection z.2)
            (fun x => c z.1.1 x z.2) z.1.2)
  eK2 : ∀ (T : ℝ), a < T → T ≤ b →
    ∀ (J : Set ℝ), (J = Set.Icc a T ∨ J = Set.Ico a T) →
      ∀ (c : ℝ → ℝ → M), akG F c J →
        ∀ (tau s : ℝ), a < tau → tau < s → s ≤ T → Set.Icc tau s ⊆ J →
          ∃ (phi : ℝ → ℝ) (d : ℝ → ℝ → M),
            Qk ℝ 2 phi ∧ Function.Bijective phi ∧
            (∀ x, 0 < deriv phi x) ∧
            (∀ x, phi (x + c9) = phi x + c9) ∧
            bxP F d (Set.Icc tau s) ∧
            (∀ t ∈ Set.Icc tau s,
              Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun x => d x t)) ∧
            ∀ t ∈ Set.Icc tau s, ∀ x, c x t = d (phi x) t
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
structure odL (N : ℕ) : Prop where
  tBh :
    0 < ∫ x in (0 : ℝ)..agY N, dlD N x
  smooth : Qk ℝ ∞ (aPH N)
  periodic : Function.Periodic (aPH N) (agY N)
  nonnegative : ∀ x, 0 ≤ aPH N x
  positive : ∀ x ∈ Set.Ioo 0 (agY N), 0 < aPH N x
  symmetric : ∀ x, aPH N (agY N - x) = aPH N x
  tBi : MonotoneOn (aPH N) (Set.Icc 0 (agY N / 2))
  flat : ∀ (i : ℕ) (j : ℤ),
    iteratedDeriv i (aPH N) ((j : ℝ) * agY N) = 0
  tBj : (∫ x in (0 : ℝ)..agY N, aPH N x) =
    agY N
  tBk : Qk ℝ ∞ (aM1 N)
  tBl : ∀ x, Qu (aM1 N) (aPH N x) x
  tBm : Jg (aM1 N)
  tBn : aM1 N 0 = 0
  tBo : ∀ x,
    aM1 N (x + agY N) = aM1 N x + agY N
  tBp : ∀ x,
    aM1 N (x + c9) = aM1 N x + c9
  tBq : ∃ e : AddCircle c9 ≃ₜ AddCircle c9,
    ∀ x : ℝ, e (x : AddCircle c9) = (aM1 N x : AddCircle c9)
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
structure odM {F : bY n M (Set.Icc a b)}
    {circumference : ℝ} (P : oY.ac5 F circumference)
    (t : ℝ) (N : ℕ)
    (polygon : aO2 (F.metric t) (F.connection t) N) : Prop where
  tBr : Function.Periodic (aZx polygon) c9
  tBs : Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ (aZx polygon)
  kWm : aik F (fun x _ => aZx polygon x) t =
    ∑ j : Fin N, agY N * (polygon.side j).speed
  tBt : ∀ (j : Fin N) s, s ∈ Set.Icc 0 (agY N) →
    let x := acv N j + s
    let y := aM1 N x - acv N j
    bsK (aZx polygon) x =
      (⟨(polygon.side j).map y,
        aPH N x • jV (n := n) (polygon.side j).map y⟩ :
          TangentBundle (𝓡 n) M)
  tBu : ∀ (j : Fin N) s, s ∈ Set.Icc 0 (agY N) →
    let x := acv N j + s
    (F.metric t).cV (aZx polygon x)
      (jV (n := n) (aZx polygon) x) =
        (polygon.side j).speed * aPH N x
  tBv : Function.Periodic
    (aOo P (aZx polygon)) c9
  tBw : Qj 𝓘(ℝ, ℝ) (𝓡 (n + 1)) ∞
    (aOo P (aZx polygon))
  tBx : aKM P (aOo P (aZx polygon)) t
  tBy : ∀ x,
    let gamma := aOo P (aZx polygon)
    P.charts.split (gamma x) (jV (n := n + 1) gamma x) =
      (jV (n := n) (aZx polygon) x,
        (circumference / c9) • P.circle.frame (gamma x).2)
  tBz :
    ∃ L : cPI P (aOo P (aZx polygon)),
      L.degree = 1
  tBA :
    aik P.flow (fun x _ => aOo P (aZx polygon) x) t ≤
      aik F (fun x _ => aZx polygon x) t + circumference
  tBB : aDk P.flow
    (fun x _ => aOo P (aZx polygon) x) t ≤ (N : ℝ) * Real.pi
def odN (F : bY n M (Set.Icc a b)) : Prop :=
  ∀ t ∈ Set.Icc a b, ∀ N : ℕ, 0 < N →
    ∀ polygon : aO2 (F.metric t) (F.connection t) N,
    ∀ gamma : ℝ → M, Function.Periodic gamma c9 →
      Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma →
      (∀ j : Fin N, polygon.vertices j = gamma (acv N j)) →
        (∑ j : Fin N, agY N * (polygon.side j).speed) ≤
          aik F (fun x _ => gamma x) t
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Analysis.Calculus
theorem jVM
    {n : ℕ} {X : Type*} {K : Set X}
    {A : ℕ → X → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ}
    {B : X → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ}
    (hentry : ∀ i j : Fin n, Qq
      (fun k x ↦ A k x (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j))
      (fun x ↦ B x (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j))
      atTop K) : Qq A B atTop K := by
  apply (Metric.tendstoUniformlyOn_iff (F := A) (f := B)).mpr
  intro ε hε
  let δ := ε / ((n : ℝ) ^ 2 + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hfinite : ∀ᶠ k in atTop, ∀ i j : Fin n, ∀ x ∈ K,
      dist (B x (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j))
        (A k x (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) < δ :=
    eventually_all.mpr (fun i ↦ eventually_all.mpr (fun j ↦
      Metric.tendstoUniformlyOn_iff.mp (hentry i j) δ hδ))
  filter_upwards [hfinite] with k hk x hx
  rw [dist_eq_norm (B x) (A k x)]
  have hb := PoincareMT.atf.fFz
    (B x - A k x) hδ.le (fun i j ↦ ?_)
  · apply hb.trans_lt
    have hden : 0 < (n : ℝ) ^ 2 + 1 := by positivity
    calc (n : ℝ) ^ 2 * δ < ((n : ℝ) ^ 2 + 1) * δ :=
          mul_lt_mul_of_pos_right (by linarith) hδ
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hden)
  · simpa only [ContinuousLinearMap.sub_apply, dist_eq_norm, Real.norm_eq_abs] using (hk i j x hx).le
end Poincare.Analysis.Calculus
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem p5j
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (q : G.f9.carrier)
    (t : ℝ) (ht : t ∈ Ioo a b)
    {K : Set (Qa ℝ (Fin n))} (hK : Qi K)
    (hKc : K ⊆ (extChartAt (𝓡 n) q).target) :
    Qq (fun k ↦ G.bX5 q k t)
      ((G.m4.w9 t).c7 (extChartAt (𝓡 n) q).symm) atTop K := by
  have hc := (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc
  obtain ⟨j, hj⟩ := G.aoZ (hK.image_of_continuousOn hc)
  have hentry (i l : Fin n) : Qq
      (fun k y ↦ G.bX5 q k t y
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ l))
      (fun y ↦ (G.m4.w9 t).c7 (extChartAt (𝓡 n) q).symm y
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ l)) atTop K := by
    have nQ := G.j0c q 0 i l t ht K hK hKc
    have hev := ContinuousMultilinearMap.uniformContinuous_eval_const
      (𝕜 := ℝ) (F := ℝ) (0 : Fin 0 → Qa ℝ (Fin n))
    have hval := hev.comp_tendstoUniformlyOn nQ
    simp only [Function.comp_def, iteratedFDeriv_zero_apply] at hval
    apply hval.congr
    filter_upwards [eventually_ge_atTop j] with k hk y hy
    exact (G.mdl q k t ht (hKc hy)
      (G.auQ hk (hj (mem_image_of_mem _ hy))) i l).symm
  exact Poincare.Analysis.Calculus.jVM hentry
theorem yD6
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (q : G.f9.carrier)
    (t : ℝ) (ht : t ∈ Ioo a b) :
    TendstoLocallyUniformlyOn (fun k ↦ G.bX5 q k t)
      ((G.m4.w9 t).c7 (extChartAt (𝓡 n) q).symm)
      atTop (extChartAt (𝓡 n) q).target := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact
    (isOpen_extChartAt_target (I := 𝓡 n) q)).mpr
  intro K hKc hK
  exact G.p5j q t ht hK hKc
end PoincareMT.adL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem yEb
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (q : G.f9.carrier)
    (t : ℝ) (ht : t ∈ Ioo a b) (m : ℕ) (i j : Fin n)
    (K : Set (Qa ℝ (Fin n))) (hK : Qi K)
    (hKc : K ⊆ (extChartAt (𝓡 n) q).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ m (fun z ↦ G.f9.ahT q
        (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k))
          i j (t, z)) y‖ ≤ C := by
  let A := fun y ↦ G.f9.ahT q
    (fun s x v w ↦ G.f9.aGK (G.m4.w9 s) x v w) i j (t, y)
  have hA : Qo (iteratedFDeriv ℝ m A) K := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    exact (G.f9.eyJ (G.m4.w9 t)
      q i j t y (hKc hy)).continuousAt_iteratedFDeriv
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hA
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  have hc := Metric.tendstoUniformlyOn_iff.mp
    (G.j0c q m i j t ht K hK hKc) 1 zero_lt_one
  filter_upwards [hc] with k hk y hy
  have hh := hk y hy
  rw [dist_eq_norm, norm_sub_rev] at hh
  calc
    _ ≤ ‖iteratedFDeriv ℝ m A y‖ + ‖iteratedFDeriv ℝ m
        (fun z ↦ G.f9.ahT q
          (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)) i j (t, z)) y -
        iteratedFDeriv ℝ m A y‖ := norm_le_insert' _ _
    _ ≤ B + 1 := add_le_add (hB y hy) hh.le
    _ ≤ max B 0 + 1 := by linarith [le_max_left B 0]
theorem p5h
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (q : G.f9.carrier)
    (t : ℝ) (ht : t ∈ Ioo a b) :
    ax4 (extChartAt (𝓡 n) q).target
      (fun k ↦ G.bX5 q k t) := by
  intro K hK hKc m
  choose B hB hbound using fun i j ↦
    G.yEb q t ht m i j K hK hKc
  let C := ∑ i : Fin n, ∑ j : Fin n, B i j
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hB i j
  have hBC (i j : Fin n) : B i j ≤ C :=
    (Finset.single_le_sum (fun j _ ↦ hB i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hB i j) (Finset.mem_univ i))
  have hc : Qo (extChartAt (𝓡 n) q).symm K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc
  obtain ⟨s, hs⟩ := G.aoZ (hK.image_of_continuousOn hc)
  refine ⟨(n : ℝ) ^ 2 * C, ?_⟩
  filter_upwards [eventually_ge_atTop s,
    eventually_all.mpr (fun i ↦ eventually_all.mpr (hbound i))] with k hk hb y hy
  have hys := G.auQ hk (hs (mem_image_of_mem _ hy))
  apply p5e
    (G.p5k q k t ht (hKc hy) hys) m hC
  intro i j
  have iJ :
      (fun z ↦ G.bX5 q k t z (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)) =ᶠ[𝓝 y]
      (fun z ↦ G.f9.ahT q
        (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)) i j (t, z)) := by
    have hsmooth := (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.continuousAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds (hKc hy))
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds (hKc hy),
      hsmooth.preimage_mem_nhds ((G.ae9 k).mem_nhds hys)] with z hzc hzs
    exact G.mdl q k t ht hzc hzs i j
  rw [(iJ.iteratedFDeriv ℝ m).self_of_nhds]
  exact (hb i j y hy).trans (hBC i j)
end PoincareMT.adL
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem p5i
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (q : G.f9.carrier)
    (t : ℝ) (ht : t ∈ Ioo a b) (K : Set (Qa ℝ (Fin n)))
    (hK : Qi K) (hKc : K ⊆ (extChartAt (𝓡 n) q).target) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ y ∈ K, ∀ v,
      c * ‖v‖ ^ 2 ≤ G.bX5 q k t y v v := by
  let g := G.m4.w9 t
  let c := (extChartAt (𝓡 n) q).symm
  have hpos : ∀ y ∈ K, ∀ v : Qa ℝ (Fin n), v ≠ 0 →
      0 < g.c7 c y v v := by
    intro y hy v hv
    have hi : (mfderiv (𝓡 n) (𝓡 n) c y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) (hKc hy)
    apply g.pos
    intro hzero
    apply hv
    apply hi.injective
    rw [map_zero]
    exact hzero
  obtain ⟨d, hd, nW⟩ := bVW hK
    ((g.apf q).continuousOn.mono hKc) hpos
  have hc : Qo c K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc
  have himage := hK.image_of_continuousOn hc
  obtain ⟨s, hs⟩ := G.aoZ himage
  refine ⟨d / 2, by positivity, ?_⟩
  filter_upwards [G.gK9 himage ht
    (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop s] with k hk hsk y hy v
  have hys := G.auQ hsk (hs (mem_image_of_mem c hy))
  rw [G.p5l q k t ht (hKc hy) hys]
  have hb := (hk (c y) (mem_image_of_mem c hy) (mfderiv (𝓡 n) (𝓡 n) c y v)).1
  have hl := nW y hy v
  change d * ‖v‖ ^ 2 ≤ g.inner (c y) (mfderiv (𝓡 n) (𝓡 n) c y v)
    (mfderiv (𝓡 n) (𝓡 n) c y v) at hl
  change (1 - (1 : ℝ) / 2) * g.inner (c y) (mfderiv (𝓡 n) (𝓡 n) c y v)
    (mfderiv (𝓡 n) (𝓡 n) c y v) ≤ _ at hb
  nlinarith
end PoincareMT.adL
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
theorem esS
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {f h : Qa ℝ (Fin n) → M}
    {x : Qa ℝ (Fin n)} (heq : f =ᶠ[𝓝 x] h) :
    g.c7 f x = g.c7 h x := by
  ext v w
  change g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) =
    g.inner (h x) (mfderiv (𝓡 n) (𝓡 n) h x v) (mfderiv (𝓡 n) (𝓡 n) h x w)
  rw [heq.mfderiv_eq, heq.self_of_nhds]
end PoincareMT.RiemannianMetric
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
noncomputable def fpv
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (q : G.f9.carrier) (k : ℕ) :
    ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  fun z => ((S.flow (G.subsequence k)).w9 z.1).c7
    (fun y => ((G.embedding k).toFun (0, (extChartAt (𝓡 n) q).symm y)).2) z.2
theorem yEe
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    (q : G.f9.carrier) (k : ℕ) {z : ℝ × Qa ℝ (Fin n)}
    (ht : z.1 ∈ Ioo a b) (hy : z.2 ∈ (extChartAt (𝓡 n) q).target)
    (hs : (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion k) :
    G.fpv q k z = G.bX5 q k z.1 z.2 := by
  apply RiemannianMetric.esS
  have hc := ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hy)).continuousAt
  filter_upwards [hc.preimage_mem_nhds ((G.ae9 k).mem_nhds hs)] with y hys
  exact (G.embedding k).f0N hzero ht hys
theorem p5s
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    (q : G.f9.carrier) (k : ℕ) {z : ℝ × Qa ℝ (Fin n)}
    (ht : z.1 ∈ Ioo a b) (hy : z.2 ∈ (extChartAt (𝓡 n) q).target)
    (hs : (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion k) :
    Jd ℝ ∞ (G.fpv q k) z := by
  exact (S.flow (G.subsequence k)).flow.smooth.cbK
    isOpen_Ioo
    (((G.embedding k).aVQ (G.ae9 k) hzero hs).comp z.2
      ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hy))) ht
theorem yEf
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    (q : G.f9.carrier) (k r : ℕ) (i j : Fin n)
    {z : ℝ × Qa ℝ (Fin n)}
    (ht : z.1 ∈ Ioo a b) (hy : z.2 ∈ (extChartAt (𝓡 n) q).target)
    (hs : (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion k) :
    iteratedFDeriv ℝ r (fun y => G.fpv q k y
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) z =
    iteratedFDeriv ℝ r (G.f9.ahT q
      (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)) i j) z := by
  have hc := ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hy)).continuousAt
  apply Filter.EventuallyEq.eq_of_nhds
  apply Filter.EventuallyEq.iteratedFDeriv
  filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht),
    continuousAt_snd.preimage_mem_nhds ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hy),
    (hc.comp continuousAt_snd).preimage_mem_nhds ((G.ae9 k).mem_nhds hs)]
      with p hpt hpy hps
  rw [G.yEe hzero q k hpt hpy hps]
  exact G.mdl q k p.1 hpt hpy hps i j
theorem p5n
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    (q : G.f9.carrier) :
    ∀ z ∈ Ioo a b ×ˢ (extChartAt (𝓡 n) q).target, ∃ W, IsOpen W ∧ z ∈ W ∧
      ∀ᶠ k in atTop, Qh ℝ ∞ (G.fpv q k) W := by
  intro z hz
  obtain ⟨s, hs⟩ := G.aoZ (isCompact_singleton
    (x := (extChartAt (𝓡 n) q).symm z.2))
  let V := (extChartAt (𝓡 n) q).target ∩
    (extChartAt (𝓡 n) q).symm ⁻¹' G.exhaustion s
  have hV : IsOpen V := (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 n) q) (G.ae9 s)
  refine ⟨Ioo a b ×ˢ V, isOpen_Ioo.prod hV, ⟨hz.1, hz.2, hs (mem_singleton _)⟩, ?_⟩
  filter_upwards [eventually_ge_atTop s] with k hk p hp
  exact (G.p5s hzero q k hp.1 hp.2.1
    (G.auQ hk hp.2.2)).contDiffWithinAt
theorem p5o
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    (q : G.f9.carrier) (r : ℕ)
    {K : Set (ℝ × Qa ℝ (Fin n))} (hK : Qi K)
    (hKU : K ⊆ Ioo a b ×ˢ (extChartAt (𝓡 n) q).target) :
    Qq (fun k => iteratedFDeriv ℝ r (G.fpv q k))
      (iteratedFDeriv ℝ r (fun z : ℝ × Qa ℝ (Fin n) =>
        (G.m4.w9 z.1).c7 (extChartAt (𝓡 n) q).symm z.2)) atTop K := by
  let c := extChartAt (𝓡 n) q
  have hc : Qo (fun z : ℝ × Qa ℝ (Fin n) => c.symm z.2) K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.comp continuous_snd.continuousOn
      (fun z hz => (hKU hz).2)
  obtain ⟨s, hs⟩ := G.aoZ (hK.image_of_continuousOn hc)
  apply Poincare.Analysis.Calculus.pbQ
  · filter_upwards [eventually_ge_atTop s] with k hk z hz
    exact G.p5s hzero q k (hKU hz).1 (hKU hz).2
      (G.auQ hk (hs (mem_image_of_mem _ hz)))
  · intro z hz
    exact G.m4.flow.smooth.cbK isOpen_Ioo
      ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds (hKU hz).2)) (hKU hz).1
  · intro i j
    apply (G.j0e q r i j K hK
      (fun z hz => (hKU hz).1) (fun z hz => (hKU hz).2)).congr
    filter_upwards [eventually_ge_atTop s] with k hk z hz
    exact (G.yEf hzero q k r i j (hKU hz).1 (hKU hz).2
      (G.auQ hk (hs (mem_image_of_mem _ hz)))).symm
end PoincareMT.adL
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Ql M] [Qs M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qx M]
  {K : oz n M} {S : afq K}
namespace ahf
variable (G : ahf S)
def eWJ (k : ℕ) (q : G.limit.carrier.carrier) (t : ℝ)
    (y : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ := by
  let c := extChartAt (𝓡 n) q
  let f : G.limit.carrier.carrier → M := fun x ↦ ((G.embedding k).toFun (t, x)).2
  let : Qf (Qc (𝓡 n) (f (c.symm y))) := by
    unfold TangentSpace
    infer_instance
  let : Qp ℝ (Qc (𝓡 n) (f (c.symm y))) := by
    unfold TangentSpace
    infer_instance
  let A : Qa ℝ (Fin n) →L[ℝ] Qc (𝓡 n) (f (c.symm y)) :=
    (mfderiv (𝓡 n) (𝓡 n) f (c.symm y)).comp (mfderiv (𝓡 n) (𝓡 n) c.symm y)
  exact ContinuousLinearMap.bilinearComp
    (E := Qc (𝓡 n) (f (c.symm y))) (F := Qc (𝓡 n) (f (c.symm y)))
    (G := ℝ) (E' := Qa ℝ (Fin n)) (F' := Qa ℝ (Fin n))
    (((S.rescaling (G.subsequence k)).flow.metric t).inner (f (c.symm y))) A A
theorem p4u (q : G.limit.carrier.carrier)
    {t : ℝ} (ht : t < 0) {A : Set (Qa ℝ (Fin n))}
    (hA : Qi A) (hAt : A ⊆ (extChartAt (𝓡 n) q).target) :
    Qq (fun k ↦ G.eWJ k q t)
      ((G.limit.flow.metric t).c7 (extChartAt (𝓡 n) q).symm) atTop A := by
  let : Qf (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  have hc : Qi ((extChartAt (𝓡 n) q).symm '' A) :=
    hA.image_of_continuousOn ((contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hAt)
  obtain ⟨j, hj⟩ := G.aoZ hc
  obtain ⟨l, hlt⟩ := (bq5 ht).exists
  let i := max j l
  have hdom : {t} ×ˢ A ⊆ {z | z.1 ∈ a9r i ∧
      z.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion i} := by
    rintro ⟨s, y⟩ ⟨rfl, hy⟩
    exact ⟨eWE (le_max_right j l) (mem_of_mem_nhds hlt),
      hAt hy, G.auQ (le_max_left j l) (hj (mem_image_of_mem _ hy))⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ := ε / ((n : ℝ) ^ 2 + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N, _, hN⟩ := G.aWC q i 0 ({t} ×ˢ A)
    (isCompact_singleton.prod hA) hdom δ hδ
  filter_upwards [eventually_ge_atTop N] with k hk y hy
  have hentry (a b : Fin n) :
      |(G.eWJ k q t y -
        (G.limit.flow.metric t).c7 (extChartAt (𝓡 n) q).symm y)
          (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)| ≤ δ := by
    have hh := (hN k hk a b (t, y) ⟨rfl, hy⟩).le
    change |bUk (G.embedding k) q a b (t, y) -
      G.limit.carrier.ahT q
        (fun t x v w ↦ (G.limit.flow.metric t).inner x v w) a b (t, y)| ≤ δ
    simpa only [bUm, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs] using hh
  have hh := atf.fFz _ hδ.le hentry
  have cQ : (n : ℝ) ^ 2 * δ < ε := by
    dsimp [δ]
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ (by positivity : 0 < (n : ℝ) ^ 2 + 1)).mpr (by nlinarith)
  simpa only [dist_eq_norm, norm_sub_rev] using hh.trans_lt cQ
private theorem yC8
    {t ε : ℝ} (ht : t < 0) (hε : 0 < ε) (p : G.limit.carrier.carrier) :
    ∃ N ∈ 𝓝 p, ∀ᶠ k in atTop, ∀ x ∈ N, ∀ v : Qc (𝓡 n) x,
      |dFS (G.embedding k) t x v v -
        (G.limit.flow.metric t).inner x v v| ≤ ε * (G.limit.flow.metric t).inner x v v := by
  let : Qf (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let c := extChartAt (𝓡 n) p
  let g := G.limit.flow.metric t
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hcp : c p ∈ c.target := c.map_source hp
  obtain ⟨C, hC, hpC, hCt⟩ := exists_compact_between isCompact_singleton
    (isOpen_extChartAt_target p) (singleton_subset_iff.mpr hcp)
  have hc (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      Jb (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) p hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hi (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  have hcont : Qo (g.c7 c.symm) C :=
    fun y hy ↦ (g.aii (hc y (hCt hy))).continuousAt.continuousWithinAt
  have hpos : ∀ y ∈ C, ∀ v, v ≠ 0 → 0 < g.c7 c.symm y v v := by
    intro y hy v hv
    apply g.pos (c.symm y)
    intro hz
    apply hv
    apply (hi y (hCt hy)).injective
    rw [map_zero]
    convert! hz using 1
  obtain ⟨a, ha, jG⟩ := b4G hC hcont hpos
  have hconv := Metric.tendstoUniformlyOn_iff.mp
    (G.p4u p ht hC hCt) (ε * a) (mul_pos hε ha)
  let N := c.source ∩ c ⁻¹' interior C
  have hN : N ∈ 𝓝 p := inter_mem (extChartAt_source_mem_nhds p)
    ((continuousAt_extChartAt p).preimage_mem_nhds
      (isOpen_interior.mem_nhds (hpC (mem_singleton _))))
  refine ⟨N, hN, ?_⟩
  filter_upwards [hconv] with k hk x hx v
  have hxC : c x ∈ C := interior_subset hx.2
  have hxi := hi (c x) (hCt hxC)
  let w := (mfderiv (𝓡 n) (𝓡 n) c.symm (c x)).inverse v
  have zL : |G.eWJ k p t (c x) w w - g.c7 c.symm (c x) w w| ≤
      ε * g.c7 c.symm (c x) w w := by
    have hd : ‖G.eWJ k p t (c x) - g.c7 c.symm (c x)‖ ≤ ε * a := by
      simpa only [dist_eq_norm, norm_sub_rev] using (hk (c x) hxC).le
    calc
      _ ≤ ‖G.eWJ k p t (c x) - g.c7 c.symm (c x)‖ * ‖w‖ * ‖w‖ := by
        simpa only [sub_apply, Real.norm_eq_abs] using
          (G.eWJ k p t (c x) - g.c7 c.symm (c x)).le_opNorm₂ w w
      _ ≤ ε * (a * ‖w‖ ^ 2) := by
        simpa only [pow_two, mul_assoc] using
          mul_le_mul_of_nonneg_right hd (mul_nonneg (norm_nonneg w) (norm_nonneg w))
      _ ≤ _ := mul_le_mul_of_nonneg_left (jG (c x) hxC w) hε.le
  have hv : mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w = v := hxi.self_apply_inverse v
  change |dFS (G.embedding k) t (c.symm (c x))
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w) (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w) -
    g.inner (c.symm (c x)) (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w)
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w)| ≤
    ε * g.inner (c.symm (c x)) (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w)
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w) at zL
  have aeF := congrArg (fun z : G.limit.carrier.carrier ↦
    |dFS (G.embedding k) t z v v - g.inner z v v| ≤
      ε * g.inner z v v) (c.left_inv hx.1)
  apply aeF.mp
  simpa only [hv] using zL
theorem yC9 {A : Set G.limit.carrier.carrier}
    (hA : Qi A) {t ε : ℝ} (ht : t < 0) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ A, ∀ v : Qc (𝓡 n) x,
      |dFS (G.embedding k) t x v v -
        (G.limit.flow.metric t).inner x v v| ≤ ε * (G.limit.flow.metric t).inner x v v := by
  classical
  choose N hN hbound using G.yC8 ht hε
  obtain ⟨s, hs⟩ := hA.elim_nhds_subcover' (fun p _ ↦ N p) (fun p _ ↦ hN p)
  filter_upwards [s.eventually_all.mpr (fun p _ ↦ hbound p)] with k hk x hx v
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs hx)
  exact hk p hp x hxp v
theorem dF3 {A : Set G.limit.carrier.carrier}
    (hA : Qi A) {t C : ℝ} (ht : t < 0) (hC : 1 < C) :
    ∀ᶠ k in atTop, ∀ x ∈ A, ∀ v : Qc (𝓡 n) x,
      Real.sqrt (dFS (G.embedding k) t x v v) ≤
        C * (G.limit.flow.metric t).cV x v ∧
      (G.limit.flow.metric t).cV x v ≤
        C * Real.sqrt (dFS (G.embedding k) t x v v) := by
  have hCp : 0 < C := zero_lt_one.trans hC
  have hu : 0 < C ^ 2 - 1 := by nlinarith
  have hl : 0 < 1 - C⁻¹ ^ 2 := by
    have h0 := inv_pos.mpr hCp
    have h1 := (inv_lt_one₀ hCp).mpr hC
    nlinarith
  let ε := min (C ^ 2 - 1) (1 - C⁻¹ ^ 2)
  filter_upwards [G.yC9 hA ht (lt_min hu hl)] with k hk x hx v
  let a := (G.limit.flow.metric t).inner x v v
  let b := dFS (G.embedding k) t x v v
  have ha : 0 ≤ a := by
    by_cases hv : v = 0
    · simp [a, hv]
    · exact ((G.limit.flow.metric t).pos x v hv).le
  have hh := abs_le.mp (hk x hx v)
  change -(ε * a) ≤ b - a ∧ b - a ≤ ε * a at hh
  have he1 : ε ≤ C ^ 2 - 1 := min_le_left _ _
  have he2 : ε ≤ 1 - C⁻¹ ^ 2 := min_le_right _ _
  have hab : b ≤ C ^ 2 * a := by nlinarith
  have hba : a ≤ C ^ 2 * b := by
    have hh' : C⁻¹ ^ 2 * a ≤ b := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hh' (sq_nonneg C)
    have hi : C ^ 2 * C⁻¹ ^ 2 = 1 := by field_simp
    simpa only [← mul_assoc, hi, one_mul] using hm
  change Real.sqrt b ≤ C * Real.sqrt a ∧ Real.sqrt a ≤ C * Real.sqrt b
  constructor
  · rw [← Real.sqrt_sq hCp.le, ← Real.sqrt_mul (sq_nonneg C)]
    exact Real.sqrt_le_sqrt hab
  · rw [← Real.sqrt_sq hCp.le, ← Real.sqrt_mul (sq_nonneg C)]
    exact Real.sqrt_le_sqrt hba
end ahf
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Ql M] [Qs M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qx M]
  {K : oz n M} {S : afq K}
  (G : ahf S)
theorem fpr (q : G.limit.carrier.carrier)
    (p : ℝ × Qa ℝ (Fin n)) (ht : p.1 < 0)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    ∃ j, ∃ U : Set (ℝ × Qa ℝ (Fin n)), IsOpen U ∧ p ∈ U ∧
      ∀ z ∈ U, a9r j ∈ 𝓝 z.1 ∧
        z.2 ∈ (extChartAt (𝓡 n) q).target ∧
        (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion j := by
  let c := extChartAt (𝓡 n) q
  obtain ⟨j, hjt, hjx⟩ := ((bq5 ht).and
    (G.f0E (c.symm p.2))).exists
  have hc : ContinuousAt c.symm p.2 :=
    ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hp).contMDiffAt
      (extChartAt_target_mem_nhds' hp)).continuousAt
  have hU : ∀ᶠ z : ℝ × Qa ℝ (Fin n) in 𝓝 p,
      a9r j ∈ 𝓝 z.1 ∧ z.2 ∈ c.target ∧ c.symm z.2 ∈ G.exhaustion j :=
    inter_mem
      (continuousAt_fst.preimage_mem_nhds (eventually_mem_nhds_iff.mpr hjt))
      (inter_mem (continuousAt_snd.preimage_mem_nhds (extChartAt_target_mem_nhds' hp))
        ((hc.comp continuousAt_snd).preimage_mem_nhds ((G.ae9 j).mem_nhds hjx)))
  obtain ⟨U, hUsub, hUo, hpU⟩ := mem_nhds_iff.mp hU
  exact ⟨j, U, hUo, hpU, hUsub⟩
theorem eWN (q : G.limit.carrier.carrier)
    (p : ℝ × Qa ℝ (Fin n)) (ht : p.1 < 0)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    ∀ᶠ z : ℕ × (ℝ × Qa ℝ (Fin n)) in atTop ×ˢ 𝓝 p,
      a9r z.1 ∈ 𝓝 z.2.1 ∧
        z.2.2 ∈ (extChartAt (𝓡 n) q).target ∧
        (extChartAt (𝓡 n) q).symm z.2.2 ∈ G.exhaustion z.1 := by
  obtain ⟨j, U, hUo, hpU, hU⟩ := G.fpr q p ht hp
  filter_upwards [(eventually_ge_atTop j).prod_mk (hUo.mem_nhds hpU)] with z hz
  exact ⟨mem_of_superset (hU z.2 hz.2).1 (eWE hz.1),
    (hU z.2 hz.2).2.1, G.auQ hz.1 (hU z.2 hz.2).2.2⟩
theorem iCy (q : G.limit.carrier.carrier) (r : ℕ)
    (a b : Fin n) (p : ℝ × Qa ℝ (Fin n)) (ht : p.1 < 0)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Tendsto (fun z : ℕ × (ℝ × Qa ℝ (Fin n)) ↦
      iteratedFDeriv ℝ r (bUk (G.embedding z.1) q a b) z.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (iteratedFDeriv ℝ r (G.limit.carrier.ahT q
        (fun t x v w ↦ (G.limit.flow.metric t).inner x v w) a b) p)) := by
  obtain ⟨j, U, hUo, hpU, hU⟩ := G.fpr q p ht hp
  obtain ⟨C, hC, hpC, hCU⟩ := exists_compact_between isCompact_singleton hUo
    (singleton_subset_iff.mpr hpU)
  have hCn : C ∈ 𝓝 p := mem_of_superset
    (isOpen_interior.mem_nhds (hpC (mem_singleton p))) interior_subset
  have hdom : C ⊆ {z | z.1 ∈ a9r j ∧
      z.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion j} := fun z hz ↦
    ⟨mem_of_mem_nhds (hU z (hCU hz)).1, (hU z (hCU hz)).2⟩
  have hunif : Qq
      (fun k ↦ iteratedFDeriv ℝ r (bUk (G.embedding k) q a b))
      (iteratedFDeriv ℝ r (G.limit.carrier.ahT q
        (fun t x v w ↦ (G.limit.flow.metric t).inner x v w) a b)) atTop C := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N, _, hN⟩ := G.aWC q j r C hC hdom ε hε
    exact (eventually_ge_atTop N).mono (fun k hk z hz ↦ by
      simpa only [dist_eq_norm, norm_sub_rev, bUm] using hN k hk a b z hz)
  have f0J : Qq
      (fun z : ℕ × (ℝ × Qa ℝ (Fin n)) ↦
        iteratedFDeriv ℝ r (bUk (G.embedding z.1) q a b))
      (iteratedFDeriv ℝ r (G.limit.carrier.ahT q
        (fun t x v w ↦ (G.limit.flow.metric t).inner x v w) a b)) (atTop ×ˢ 𝓝 p) C :=
    fun V hV ↦ tendsto_fst.eventually (hunif V hV)
  apply f0J.tendsto_comp
    ((G.iCx q a b p ht hp).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top : (r : ℕ∞ω) ≤ ∞)).continuousWithinAt
  rw [nhdsWithin_eq_nhds.mpr hCn]
  exact tendsto_snd
theorem gK5 (q : G.limit.carrier.carrier) (r : ℕ)
    (a b : Fin n) (p : ℝ × Qa ℝ (Fin n)) (ht : p.1 < 0)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Tendsto (fun z : ℕ × (ℝ × Qa ℝ (Fin n)) ↦ iteratedFDeriv ℝ r
      (fun y ↦ bUk (G.embedding z.1) q a b (z.2.1, y)) z.2.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (iteratedFDeriv ℝ r (fun y ↦ G.limit.carrier.ahT q
        (fun t x v w ↦ (G.limit.flow.metric t).inner x v w) a b (p.1, y)) p.2)) := by
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := ℝ) (fun _ : Fin r ↦
      ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin n)))
  have h := P.continuous.continuousAt.tendsto.comp
    (G.iCy q r a b p ht hp)
  have hlim : iteratedFDeriv ℝ r (fun y ↦ G.limit.carrier.ahT q
      (fun t x v w ↦ (G.limit.flow.metric t).inner x v w) a b (p.1, y)) p.2 =
      P (iteratedFDeriv ℝ r (G.limit.carrier.ahT q
        (fun t x v w ↦ (G.limit.flow.metric t).inner x v w) a b) p) := by
    ext v
    exact Poincare.Analysis.bPq _
      (G.iCx q a b p ht hp) r v
  rw [← hlim] at h
  apply h.congr'
  filter_upwards [G.eWN q p ht hp] with z hz
  ext v
  exact (Poincare.Analysis.bPq _
    ((G.embedding z.1).mc9 (G.ae9 z.1)
      q a b z.2 hz.1 (f0D z.1 (mem_of_mem_nhds hz.1)) hz.2) r v).symm
end PoincareMT.ahf
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Ql M] [Qs M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qx M]
  {K : oz n M} {tau : ℝ} {R : aUH K tau}
namespace bMQ
variable {L : ccf n} {J : Set ℝ} {U : Set L.carrier.carrier}
theorem yDd
    (e : bMQ (R := R) L (J ×ˢ U))
    (hU : IsOpen U) {t : ℝ} (ht : J ∈ 𝓝 t) {x : L.carrier.carrier} (hx : x ∈ U) :
    Function.Bijective (mfderiv (𝓡 n) (𝓡 n) (fun y ↦ (e.toFun (t, y)).2) x) := by
  have hi := e.mc8 hU ht hx
  have hfin : Module.finrank ℝ (Qc (𝓡 n) x) =
      Module.finrank ℝ (Qc (𝓡 n) ((e.toFun (t, x)).2)) := by
    unfold TangentSpace
    rfl
  let : FiniteDimensional ℝ (Qc (𝓡 n) x) := by
    unfold TangentSpace
    exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.finiteDimensional_of_finite
  let : FiniteDimensional ℝ (Qc (𝓡 n) ((e.toFun (t, x)).2)) := by
    unfold TangentSpace
    exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.finiteDimensional_of_finite
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hi⟩
theorem iCz
    (e : bMQ (R := R) L (J ×ˢ U))
    (hU : IsOpen U) {t : ℝ} (ht : J ∈ 𝓝 t) :
    IsOpen ((fun y ↦ (e.toFun (t, y)).2) '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x, hx, rfl⟩
  rw [← Poincare.bVy
    (e.dF2 hU ht hx)
    (e.yDd hU ht hx)]
  exact image_mem_map (hU.mem_nhds hx)
theorem cBx
    (e : bMQ (R := R) L (J ×ˢ U))
    (hU : IsOpen U) {t : ℝ} (ht : J ∈ 𝓝 t) {x : L.carrier.carrier} (hx : x ∈ U) :
    Jb (𝓡 n) (𝓡 n) ∞ (fun y ↦ (e.inverse (t, y)).2) (e.toFun (t, x)).2 := by
  let f : L.carrier.carrier → M := fun y ↦ (e.toFun (t, y)).2
  have hmaps : MapsTo (fun y : M ↦ (t, y)) (f '' U) (e.toFun '' (J ×ˢ U)) := by
    rintro y ⟨z, hz, rfl⟩
    exact ⟨(t, z), ⟨mem_of_mem_nhds ht, hz⟩, Prod.ext (e.bv0 t z) rfl⟩
  have hs := e.cBr.comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn hmaps
  exact (hs (f x) (mem_image_of_mem f hx)).snd.contMDiffAt
    ((e.iCz hU ht).mem_nhds (mem_image_of_mem f hx))
def baT (e : bMQ (R := R) L (J ×ˢ U))
    (hU : IsOpen U) {t : ℝ} (ht : J ∈ 𝓝 t) :
    Jc L.carrier.carrier M := by
  let f := fun x ↦ (e.toFun (t, x)).2
  let f' := fun y ↦ (e.inverse (t, y)).2
  have hleft (x : L.carrier.carrier) (hx : x ∈ U) : f' (f x) = x := by
    have hp : e.toFun (t, x) = (t, f x) := Prod.ext (e.bv0 t x) rfl
    simpa only [hp] using congrArg Prod.snd
      (e.tA (t, x) ⟨mem_of_mem_nhds ht, hx⟩)
  exact {
    toFun := f
    invFun := f'
    source := U
    target := f '' U
    map_source' := fun x hx ↦ mem_image_of_mem f hx
    map_target' := by rintro _ ⟨x, hx, rfl⟩; simpa only [hleft x hx] using hx
    left_inv' := hleft
    right_inv' := by rintro _ ⟨x, hx, rfl⟩; rw [hleft x hx]
    open_source := hU
    open_target := e.iCz hU ht
    continuousOn_toFun := fun x hx ↦
      (e.dF2 hU ht hx).continuousAt.continuousWithinAt
    continuousOn_invFun := by
      rintro _ ⟨x, hx, rfl⟩
      exact (e.cBx hU ht hx).continuousAt.continuousWithinAt }
theorem p4Y
    (e : bMQ (R := R) L (J ×ˢ U))
    (hU : IsOpen U) {t : ℝ} (ht : J ∈ 𝓝 t) :
    (e.baT hU ht).MDifferentiable (𝓡 n) (𝓡 n) := by
  constructor
  · intro x hx
    exact (e.dF2 hU ht hx).mdifferentiableAt (by simp)
      |>.mdifferentiableWithinAt
  · rintro _ ⟨x, hx, rfl⟩
    exact (e.cBx hU ht hx).mdifferentiableAt (by simp)
      |>.mdifferentiableWithinAt
end bMQ
end PoincareMT
end
end
section
noncomputable section
open Set PoincareMT aei
open Poincare.aPh
open scoped InnerProductSpace NNReal
namespace PoincareMT.bfX
variable {E : Type*} [Qf E] [Qw ℝ E]
  [FiniteDimensional ℝ E]
def a1Q (c : ℝ) : Set (aei E 2) :=
  a7F.symm ⁻¹' cn3 c
@[simp] theorem mck (c : ℝ) (A : E →ₗ[ℝ] E) :
    bOI A ∈ a1Q c ↔ A.toContinuousLinearMap ∈ cn3 c := by
  change a7F.symm (bOI A) ∈ cn3 c ↔ _
  have hA := kVO A.toContinuousLinearMap
  simp only [LinearMap.coe_toContinuousLinearMap] at hA
  rw [hA]
theorem p3t (c : ℝ) : (a1Q (E := E) c).Nonempty := by
  refine ⟨0, ?_⟩
  change a7F.symm 0 ∈ cn3 c
  simpa using yzf (E := E) c
theorem p3u (c : ℝ) : IsClosed (a1Q (E := E) c) :=
  (yzg c).preimage a7F.symm.continuous
theorem p3v (c : ℝ) : Convex ℝ (a1Q (E := E) c) :=
  (yzh c).linear_preimage a7F.symm.toLinearMap
theorem jZN
    {F : Type*} [Qf F] [Qw ℝ F]
    [FiniteDimensional ℝ F] (e : E ≃ₗᵢ[ℝ] F) (c : ℝ) (T : aei E 2) :
    transport e 2 T ∈ a1Q c ↔ T ∈ a1Q c := by
  obtain ⟨A, rfl⟩ := a7F.surjective T
  rw [fHj, joy,
    mck, mck]
  exact yzi e c A.toLinearMap
theorem mb8
    {F : Type*} [Qf F] [Qw ℝ F]
    [FiniteDimensional ℝ F] (e : E ≃ₗᵢ[ℝ] F) (c : ℝ) :
    transport e 2 '' a1Q c = a1Q c := by
  ext T
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact (jZN e c S).mpr hS
  · intro hT
    obtain ⟨S, rfl⟩ := (transport e 2).surjective T
    exact ⟨S, (jZN e c S).mp hT, rfl⟩
theorem mcl (hn : Module.finrank ℝ E = 3)
    {c : ℝ} (hc : 1 ≤ c) {T : aei E 2} (hT : T ∈ a1Q c)
    (l : aei E 2 →L[ℝ] ℝ)
    (hsupport : ∀ S ∈ a1Q c, l (S - T) ≤ 0) :
    l (byZ T) ≤ 0 := by
  let A : E →L[ℝ] E := a7F.symm T
  let l' : (E →L[ℝ] E) →L[ℝ] ℝ := l.comp a7F.toContinuousLinearMap
  have hsupport' : ∀ B ∈ cn3 c, l' (B - A) ≤ 0 := by
    intro B hB
    have hmem : a7F B ∈ a1Q c := by
      change a7F.symm (a7F B) ∈ cn3 c
      simpa using hB
    change l (a7F (B - A)) ≤ 0
    rw [map_sub]
    simpa only [A, ContinuousLinearEquiv.apply_symm_apply] using hsupport _ hmem
  exact yzv hn hc hT l' hsupport'
theorem yzo (hn : Module.finrank ℝ E = 3)
    {c : ℝ} (hc : 1 ≤ c) {q : aei E 2 × aei E 2}
    (hq : q ∈ Poincare.acI.bV7 (a1Q c)) :
    ⟪q.2, byZ q.1⟫_ℝ ≤ 0 :=
  mcl hn hc hq.1 (innerSL ℝ q.2) hq.2.2
end PoincareMT.bfX
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
noncomputable section
namespace PoincareMT
private noncomputable def p2W : RiemannianMetric 3 lQ :=
  { riemannianMetricVectorSpace lQ with
    contMDiff := (riemannianMetricVectorSpace lQ).contMDiff.of_le le_top }
local instance (p : aZ) : Qf (Qc (𝓡 2) p) :=
  inferInstanceAs (Qf aW)
local instance (p : aZ) : Qw ℝ (Qc (𝓡 2) p) :=
  inferInstanceAs (Qw ℝ aW)
noncomputable def auC : RiemannianMetric 2 aZ where
  inner := q6.aGB (n := 2) p2W (fun p : aZ => p.1)
  symm p v w := by
    change cys p v w = cys p w v
    rw [eIh, eIh]
    exact real_inner_comm _ _
  pos p v hv := by
    change 0 < cys p v v
    rw [eIh]
    exact real_inner_self_pos.mpr hv
  isVonNBounded p := by
    change Bornology.IsVonNBounded ℝ {v : Qc (𝓡 2) p |
      cys p v v < 1}
    simp_rw [eIh]
    exact (riemannianMetricVectorSpace aW).isVonNBounded 0
  contMDiff p := by
    let : Fact (Module.finrank ℝ lQ = 2 + 1) := ⟨by simp [lQ]⟩
    exact q6.eIA p2W
      ((contMDiff_coe_sphere (n := 2) (m := ∞)) p)
theorem d3L (p : aZ)
    (v w : Qc (𝓡 2) p) :
    auC.inner p v w = cys p v w := rfl
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
noncomputable def fpg (b : M) (f : aZ → M)
    (V : aW → Qa ℝ (Fin n)) : ℝ × aZ → M :=
  let c := chartAt (Qa ℝ (Fin n)) b
  q6.fay c (f ⁻¹' c.source) f
    (q6.crg arU V)
theorem mbV (V : aW → Qa ℝ (Fin n))
    (z : aW) :
    q6.crg arU V (aeJ z) = V z := by
  have hz : z ∈ arU.target := by simp [arU]
  change q6.crg arU V (arU.symm z) = V z
  rw [q6.gm0 arU V (arU.map_target hz)]
  exact congrArg V (arU.right_inv hz)
theorem yxR (b : M) (f : aZ → M)
    (V : aW → Qa ℝ (Fin n)) (p : aZ) :
    fpg b f V (0, p) = f p :=
  q6.nVa _ _ f _ (fun _ hp => hp) p
theorem yxS (b : M) (f : aZ → M)
    (V : aW → Qa ℝ (Fin n)) (s : ℝ) (z : aW)
    (hz : f (aeJ z) ∈ (chartAt (Qa ℝ (Fin n)) b).source) :
    fpg b f V (s, aeJ z) =
      (chartAt (Qa ℝ (Fin n)) b).symm
        (chartAt (Qa ℝ (Fin n)) b (f (aeJ z)) + s • V z) := by
  rw [fpg, q6.nVb _ _ f _ s hz,
    mbV]
theorem p2U (b : M)
    (f : aZ → M) (V : aW → Qa ℝ (Fin n))
    (s : ℝ) {z : aW} (hz : z ∉ tsupport V) :
    fpg b f V (s, aeJ z) = f (aeJ z) := by
  exact M40.eIE (chartAt (Qa ℝ (Fin n)) b)
    (Prod.snd ⁻¹' (f ⁻¹' (chartAt (Qa ℝ (Fin n)) b).source)) (f ∘ Prod.snd)
    (fun q : ℝ × aZ => q.1 • q6.crg arU V q.2)
    (fun _ hp => hp) (by
      change s • q6.crg arU V (aeJ z) = 0
      rw [mbV, image_eq_zero_of_notMem_tsupport hz, smul_zero])
variable [Qe (𝓡 n) ∞ M]
theorem yxT (b : M) (f : aZ → M)
    (hf : Qj (𝓡 2) (𝓡 n) ∞ f)
    (V : aW → Qa ℝ (Fin n)) (hV : Qk ℝ ∞ V)
    (hcompact : Qg V)
    (hsupport : ∀ z ∈ tsupport V,
      f (aeJ z) ∈ (chartAt (Qa ℝ (Fin n)) b).source) :
    ∃ ε : ℝ, 0 < ε ∧
      Qt ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ (fpg b f V)
        (Ioo (-ε) ε ×ˢ (univ : Set aZ)) ∧
      ∀ s ∈ Ioo (-ε) ε, ∀ z : aW,
        f (aeJ z) ∈ (chartAt (Qa ℝ (Fin n)) b).source →
        fpg b f V (s, aeJ z) ∈
            (chartAt (Qa ℝ (Fin n)) b).source ∧
          chartAt (Qa ℝ (Fin n)) b
            (fpg b f V (s, aeJ z)) =
              chartAt (Qa ℝ (Fin n)) b (f (aeJ z)) + s • V z := by
  let c := chartAt (Qa ℝ (Fin n)) b
  let W := q6.crg arU V
  let U := f ⁻¹' c.source
  have hU : IsOpen U := c.open_source.preimage hf.continuous
  have htarget : tsupport V ⊆ arU.target := by simp [arU]
  have lC : Qt (𝓡 2) (𝓡 2) ∞ arU arU.source := by
    rw [cOB]
    exact contMDiffOn_chart
  have hW := q6.nUA arU lC hV hcompact htarget
  have biE := q6.sPj arU hcompact htarget
  have jZy : tsupport W ⊆ U := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := q6.jhO
      arU hcompact htarget hp
    exact hsupport z hz
  obtain ⟨ε, hε, hrange⟩ := q6.nVc c hU
    hf.continuous.continuousOn hW.continuous biE jZy (fun _ hp => hp)
  refine ⟨ε, hε, q6.sPi c hU hf hW
    contMDiffOn_chart contMDiffOn_chart_symm jZy (fun _ hp => hp) hrange, ?_⟩
  intro s hs z hz
  rw [yxS b f V s z hz]
  have hr : c (f (aeJ z)) + s • V z ∈ c.target := by
    simpa only [W, mbV] using hrange s hs (aeJ z) hz
  exact ⟨c.map_target hr, c.right_inv hr⟩
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
def bGt (S : aew.{u})
    (phi : ℕ → ℕ) (jw : Jg phi) : aew.{u} where
  flow := fun k => S.flow (phi k)
  base := fun k => S.base (phi k)
  aez := fun k => S.aez (phi k)
  bts := S.bts.comp jw.tendsto_atTop
def gLz {S : aew.{u}}
    {epsilon C kappa r₀ mu : ℝ}
    (H : bf6 S epsilon C kappa r₀ mu)
    (phi : ℕ → ℕ) (jw : Jg phi) :
    bf6 (bGt S phi jw)
      epsilon C kappa r₀ mu where
  epsilon_pos := H.epsilon_pos
  C_pos := H.C_pos
  aqS := H.aqS
  radius_pos := H.radius_pos
  branch := fun k => H.branch (phi k)
  canonical := fun k => H.canonical (phi k)
  awW := H.awW
  bGd := H.bGd
  lM6_bound := fun k => H.lM6_bound (phi k)
  dp1 := fun k => H.dp1 (phi k)
  bXL := fun A hA => jw.tendsto_atTop.eventually (H.bXL A hA)
  asd_at_zero := fun A hA =>
    jw.tendsto_atTop.eventually (H.asd_at_zero A hA)
  cJD := H.cJD
  eTU := fun A hA =>
    jw.tendsto_atTop.eventually (H.eTU A hA)
def p79 {S : aew.{u}}
    {epsilon C kappa r₀ mu : ℝ} {T₀ : ℝ≥0∞}
    (H : cS5 S epsilon C kappa r₀ mu T₀)
    (phi : ℕ → ℕ) (jw : Jg phi) :
    cS5 (bGt S phi jw)
      epsilon C kappa r₀ mu T₀ where
  tobf6 := gLz H.tobf6 phi jw
  cSP := H.cSP
  aHW := by
    intro T hT hTT A hA
    filter_upwards [jw.tendsto_atTop.eventually (H.aHW T hT hTT A hA)] with k hk
    obtain ⟨E⟩ := hk
    exact ⟨{
      embedding := E.embedding
      aL2 := E.aL2
      asd := E.asd }⟩
theorem j0Q {S : aew.{u}}
    (hbound : bDu S)
    (phi : ℕ → ℕ) (jw : Jg phi) :
    bDu (bGt S phi jw) := by
  intro A hA
  obtain ⟨D, hD, ae3⟩ := hbound A hA
  exact ⟨D, hD, jw.tendsto_atTop.eventually ae3⟩
def iDe {S : aew.{u}}
    {phi : ℕ → ℕ} {jw : Jg phi} {J : Set ℝ}
    (G : ab9 (bGt S phi jw) J) :
    ab9 S J where
  limit := G.limit
  subsequence := phi ∘ G.subsequence
  ahP := jw.comp G.ahP
  exhaustion := G.exhaustion
  embedding := G.embedding
  ay7 := G.ay7
  ebA := G.ebA
  aWC := G.aWC
theorem yM6 {S : aew.{u}}
    {phi : ℕ → ℕ} {jw : Jg phi}
    (h : Nonempty (iyZ
      (bGt S phi jw))) :
    Nonempty (iyZ S) := by
  obtain ⟨H⟩ := h
  obtain ⟨G⟩ := H.convergence
  exact ⟨{
    ccl := H.ccl
    ccl_pos := H.ccl_pos
    convergence := ⟨iDe G⟩ }⟩
def yM7 {S : aew.{u}}
    {phi : ℕ → ℕ} {jw : Jg phi} {kappa r₀ : ℝ} {T₀ : ℝ≥0∞}
    (H : ewi
      (bGt S phi jw) kappa r₀ T₀) :
    ewi S kappa r₀ T₀ where
  convergence := iDe H.convergence
  asd := H.asd
  fU1 := H.fU1
end PoincareMT.M30
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30.Cylinder
variable {F : uO.{u}} {C D : l5.{u}}
  {origin scale : ℝ} {I J : Set ℝ} {U : Set C.carrier} {V : Set D.carrier}
theorem j0O
    (e : abI F C origin scale I U)
    (e' : abI F D origin scale I V)
    (hI : I.OrdConnected) {x : C.carrier} (hx : x ∈ U)
    {y : D.carrier} (hy : y ∈ V) {s : ℝ} (hs : s ∈ I)
    (nZ : e.aaF s hs x = e'.aaF s hs y) :
    ∀ t (ht : t ∈ I), e.aaF t ht x = e'.aaF t ht y := by
  let f : I → F.point := fun t => e.aaF t.1 t.2 x
  let g : I → F.point := fun t => e'.aaF t.1 t.2 y
  have hf : Qm f := e.embedding.continuous.comp
    (continuous_id.prodMk (continuous_const (y := (⟨x, hx⟩ : U))))
  have hg : Qm g := e'.embedding.continuous.comp
    (continuous_id.prodMk (continuous_const (y := (⟨y, hy⟩ : V))))
  have hopen : IsOpen {t : I | f t = g t} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨b, z, delta, hdelta, hb⟩ := e.aAZ t.1 t.2 x hx
    obtain ⟨c, w, eta, jh, hc⟩ := e'.aAZ t.1 t.2 y hy
    obtain ⟨htb, heq⟩ := hb t.1 t.2 (by simpa using hdelta)
    obtain ⟨htc, heq'⟩ := hc t.1 t.2 (by simpa using jh)
    have hvalue : e.forward t.1 t.2 x = e'.forward t.1 t.2 y :=
      eq_of_heq (Sigma.mk.inj_iff.mp ht).2
    have agg : (F.box b).forward _ htb z = (F.box c).forward _ htc w :=
      heq.symm.trans (hvalue.trans heq')
    have iJ : {v : I | |v.1 - t.1| < min delta eta} ∈ 𝓝 t := by
      apply (isOpen_lt (continuous_subtype_val.sub continuous_const).abs
        continuous_const).mem_nhds
      simpa using lt_min hdelta jh
    filter_upwards [iJ] with v hv
    obtain ⟨hvb, yM4⟩ := hb v.1 v.2 (lt_min_iff.mp hv).1
    obtain ⟨hvc, yM5⟩ := hc v.1 v.2 (lt_min_iff.mp hv).2
    exact congrArg (fun z => (⟨origin + v.1 / scale, z⟩ : F.point))
      (yM4.trans ((F.aAZ b c _ htb htc z w agg
        _ hvb hvc).trans yM5.symm))
  let : PreconnectedSpace I := Subtype.preconnectedSpace hI.isPreconnected
  let : T2Space F.point := F.dni
  have hall : {t : I | f t = g t} = univ :=
    (show IsClopen {t : I | f t = g t} from ⟨isClosed_eq hf hg, hopen⟩).eq_univ
      ⟨⟨s, hs⟩, nZ⟩
  intro t ht
  have hmem : (⟨t, ht⟩ : I) ∈ {t : I | f t = g t} := by
    rw [hall]
    exact mem_univ _
  exact hmem
theorem j0P
    (e : abI F C origin scale I U)
    (e' : abI F D origin scale J V)
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    {x : C.carrier} (hx : x ∈ U) {y : D.carrier} (hy : y ∈ V)
    {s : ℝ} (hs : s ∈ I) (hs' : s ∈ J)
    (nZ : e.aaF s hs x = e'.aaF s hs' y) :
    ∀ t (ht : t ∈ I) (ht' : t ∈ J), e.aaF t ht x = e'.aaF t ht' y := by
  have h := j0O
    (restrict e inter_subset_left Subset.rfl)
    (restrict e' inter_subset_right Subset.rfl)
    (hI.inter hJ) hx hy (s := s) ⟨hs, hs'⟩ nZ
  intro t ht ht'
  exact h t ⟨ht, ht'⟩
end PoincareMT.M30.Cylinder
end
section
open Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem p9B (P : b6R.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      ∀ (S : aew.{u}) (epsilon C kappa r₀ mu : ℝ),
        epsilon ≤ l8 → bf6 S epsilon C kappa r₀ mu →
        bDu S := by
  obtain ⟨fnW, iDB, _, hbound⟩ := P.m29.constants
  refine ⟨min fnW (1 / 400), lt_min iDB (by norm_num),
    min_le_right _ _, ?_⟩
  intro S epsilon C kappa r₀ mu hle H
  exact hbound epsilon H.epsilon_pos (hle.trans (min_le_left _ _)) C H.C_pos S
    ⟨H.branch, H.canonical⟩
variable {S : aew.{u}} {k : ℕ}
  {x : ((S.flow k).slice (S.base k).1).carrier} {mu D : ℝ}
theorem ySj :
    0 < max (S.scale k) ((S.flow k).scalar ⟨(S.base k).1, x⟩) :=
  (S.aez k).trans_le (le_max_left _ _)
theorem p94 (hmu : 0 ≤ mu) (hD : 1 ≤ D)
    (hR : (S.flow k).scalar ⟨(S.base k).1, x⟩ ≤ D * S.scale k) :
    mu / D ≤ irA S k x mu := by
  have aNG : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hmax : max (S.scale k) ((S.flow k).scalar ⟨(S.base k).1, x⟩) ≤
      D * S.scale k := by
    refine max_le ?_ hR
    exact le_mul_of_one_le_left (S.aez k).le hD
  apply (le_div_iff₀ ySj).mpr
  calc
    mu / D * max (S.scale k) ((S.flow k).scalar ⟨(S.base k).1, x⟩) ≤
        mu / D * (D * S.scale k) :=
      mul_le_mul_of_nonneg_left hmax (div_nonneg hmu aNG.le)
    _ = mu * S.scale k := by rw [← mul_assoc, div_mul_cancel₀ _ aNG.ne']
theorem yR5
    (hbound : bDu S)
    (hmu : 0 < mu) (iqs : irz S mu)
    (A : ℝ) (hA : 0 < A) :
    ∃ tau : ℝ, 0 < tau ∧ ∀ᶠ k : ℕ in atTop,
      ∀ x ∈ S.aj2 k A,
        ∃ e : abI (S.flow k) ((S.flow k).slice (S.base k).1)
          (S.base k).1 (S.scale k) (Set.Icc (-tau) 0) ({x} : Set _),
          ∀ h₀, e.aaF 0 h₀ x = (⟨(S.base k).1, x⟩ : (S.flow k).point) := by
  obtain ⟨D, _, hD⟩ := hbound A hA
  have hmax : 0 < max 1 D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨mu / max 1 D, div_pos hmu hmax, ?_⟩
  filter_upwards [hD, iqs A hA] with k hk akt
  intro x hx
  obtain ⟨line⟩ := akt x hx
  have hR : (S.flow k).scalar ⟨(S.base k).1, x⟩ ≤ max 1 D * S.scale k :=
    (hk x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (S.aez k).le)
  have htime : Set.Icc (-(mu / max 1 D)) 0 ⊆ line.dEo := by
    apply Set.Subset.trans _ line.irj
    intro t ht
    exact ⟨(neg_le_neg (p94 hmu.le (le_max_left 1 D) hR)).trans ht.1, ht.2⟩
  refine ⟨Cylinder.restrict line.embedding htime Set.Subset.rfl, ?_⟩
  intro h₀
  exact line.aL2
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal Topology
noncomputable section
universe u
namespace PoincareMT.eva
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  (q : aZ × ℝ → M)
  (hq : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q)
  (d : (aZ × ℝ) ≃ₜ (aZ × ℝ))
  (av3 : q ∘ d = q)
include hq av3 in
theorem lD2 :
    Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ d := by
  intro p
  let hl := hq (d p)
  have hc : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (q ∘ d) := by
    rw [av3]
    exact hq.contMDiff
  have hs := hl.localInverse_contMDiffAt.comp p (hc p)
  apply hs.congr_of_eventuallyEq
  filter_upwards [d.continuous.continuousAt.preimage_mem_nhds
    (hl.localInverse.open_target.mem_nhds hl.localInverse_mem_target)] with z hz
  exact (hl.localInverse_left_inv hz).symm
include av3 in
theorem wbv : q ∘ d.symm = q := by
  funext p
  have h := congrFun av3 (d.symm p)
  simpa only [Function.comp_apply, d.apply_symm_apply] using h.symm
def lDJ :
    Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (aZ × ℝ) (aZ × ℝ) ∞ where
  toEquiv := d.toEquiv
  contMDiff_toFun := lD2 q hq d av3
  contMDiff_invFun := lD2 q hq d.symm (wbv q d av3)
@[simp] theorem ae5u (p : aZ × ℝ) :
    lDJ q hq d av3 p = d p := rfl
@[simp] theorem ae5v (p : aZ × ℝ) :
    (lDJ q hq d av3).symm p = d.symm p := rfl
variable [Qe (𝓡 3) ∞ M] [Ql M] [Qs M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qx M]
  {K : oz 3 M}
include hq av3 in
theorem waR (F : bvZ)
    (d7 : ∀ t, t ≤ 0 → ∀ p : aZ × ℝ,
      ∀ v w : Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) p,
        (K.flow.metric t).inner (q p)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) q p v)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) q p w) =
          F.bmR t p v w)
    (t : ℝ) (ht : t ≤ 0) (p : aZ × ℝ)
    (v w : Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) p) :
    F.bmR t (d p)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d p v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d p w) =
      F.bmR t p v w := by
  have hd := lD2 q hq d av3
  have hder (a : Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) p) :
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) q (d p)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d p a) =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) q p a := by
    rw [← mfderiv_comp_apply p (hq.mdifferentiable (by simp) _)
      (hd.mdifferentiable (by simp) _), av3]
  rw [← d7 t ht, hder v, hder w]
  have hp := congrFun av3 p
  change q (d p) = q p at hp
  rw [hp]
  exact d7 t ht p v w
end PoincareMT.eva
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal Topology
open Poincare.Topology
noncomputable section
universe u
namespace PoincareMT.eva
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
  (q : aZ × ℝ → M) (hq : Function.Surjective q)
  (hd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q)
include hq hd
omit [Qe (𝓡 3) ∞ M] in
theorem lDT
    (abD : ∀ p p', q p = q p' ↔ p' = p ∨ p' = (-p.1, p.2)) :
    ∃ e : M ≃ₜ (aSh × ℝ),
      ∀ p, e (q p) = (Quotient.mk' p.1, p.2) := by
  let proj : aZ × ℝ → aSh × ℝ :=
    Prod.map Quotient.mk' id
  have hp : IsOpenQuotientMap proj :=
    (fj6 _ Neg.neg continuous_neg
      (fun _ _ => Iff.rfl)).prodMap IsOpenQuotientMap.id
  let f : C(aZ × ℝ, M) := ⟨q, hd.contMDiff.continuous⟩
  let g : C(aZ × ℝ, aSh × ℝ) := ⟨proj, hp.continuous⟩
  have hf : Topology.IsQuotientMap f :=
    (show IsOpenQuotientMap q from ⟨hq, hd.contMDiff.continuous, hd.isOpenMap⟩).isQuotientMap
  have hfg : ∀ p p', f p = f p' ↔ g p = g p' := by
    intro p p'
    change q p = q p' ↔
      (Quotient.mk' p.1, p.2) = (Quotient.mk' p'.1, p'.2)
    rw [abD]
    constructor
    · rintro (rfl | rfl)
      · rfl
      · apply Prod.ext
        · exact Quotient.sound (Or.inr (by simp))
        · rfl
    · intro h
      have hs := Quotient.exact (congrArg Prod.fst h)
      have hl := congrArg Prod.snd h
      rcases hs with hs | hs
      · exact Or.inl (Prod.ext hs.symm hl.symm)
      · exact Or.inr (Prod.ext (by rw [hs]; simp) hl.symm)
  refine ⟨hf.fj7 hp.isQuotientMap hfg, ?_⟩
  exact hf.fSQ hp.isQuotientMap hfg
omit [Qe (𝓡 3) ∞ M] in
theorem lDV
    (abD : ∀ p p', q p = q p' ↔ p' = p ∨ p' = a0N p) :
    ∃ e : M ≃ₜ byA cBu,
      ∀ p, e (q p) = dTj p := by
  let f : C(aZ × ℝ, M) := ⟨q, hd.contMDiff.continuous⟩
  let g : C(aZ × ℝ,
      byA cBu) :=
    ⟨dTj, jKL.continuous⟩
  have hf : Topology.IsQuotientMap f :=
    (show IsOpenQuotientMap q from ⟨hq, hd.contMDiff.continuous, hd.isOpenMap⟩).isQuotientMap
  have hg : Topology.IsQuotientMap g := jKL.isQuotientMap
  have hfg : ∀ p p', f p = f p' ↔ g p = g p' := by
    intro p p'
    change q p = q p' ↔ dTj p = dTj p'
    rw [abD, pcA]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by simp [a0N])
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h]; simp [a0N])
  exact ⟨hf.fj7 hg hfg, hf.fSQ hg hfg⟩
theorem lDU
    (abD : ∀ p p', q p = q p' ↔ p' = p ∨ p' = a0N p) :
    ∃ e : M ≃ₜ byA cBu,
      ∃ C : ata M cBu Set.univ,
        ∀ (x : vG) (hx : Quotient.mk' x ≠ cBu),
          e (C.cover x) = ⟨Quotient.mk' x, hx⟩ := by
  obtain ⟨e, he⟩ := lDV q hq hd abD
  let cover : vG → M := fun x => q (dpb 2 x)
  have jU (x : vG) (hx : Quotient.mk' x ≠ cBu) :
      e (cover x) = ⟨Quotient.mk' x, hx⟩ := by
    have hx' := (gC5 x).mpr hx
    change e (q (dpb 2 x)) = _
    rw [he]
    apply Subtype.ext
    change Quotient.mk cby
      (aOF (dpb 2 x)) = Quotient.mk' x
    have h := inA (⟨x, hx'⟩ : cg3 2)
    rw [lDW ⟨x, hx'⟩, h]
    rfl
  refine ⟨e, ⟨cover, ?_, ?_, ?_⟩, jU⟩
  · apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x, hx⟩ := Quotient.mk'_surjective (e y).val
    have hp : Quotient.mk' x ≠ cBu := by
      rw [hx]
      exact (e y).property
    refine ⟨x, hp, e.injective ?_⟩
    rw [jU x hp]
    exact Subtype.ext hx
  · intro x y hx hy
    constructor
    · intro h
      have heq := congrArg e h
      rw [jU x hx, jU y hy] at heq
      exact Quotient.exact (congrArg Subtype.val heq)
    · intro h
      apply e.injective
      rw [jU x hx, jU y hy]
      exact Subtype.ext (Quotient.sound h)
  · intro x
    have hx := (gC5 x.val).mpr x.property
    have hp := (jKM 2).symm.isLocalDiffeomorphAt
      (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ hx
    exact hp.comp (𝓡 3) M (hd _)
end PoincareMT.eva
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Ql M] [Qs M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qx M]
def wcC
    (K : oz 3 M) {t epsilon C : ℝ} (ht : t ≤ 0)
    (T : cgx (K.flow.metric t))
    (pdG : T.as9.epsilon = epsilon) (wcD : T.azi.epsilon = epsilon)
    (ajU : T.iG.epsilon = epsilon)
    (pdH : T.as9.aan ≤ C) (wcE : T.azi.aan ≤ C)
    (awx : ∀ x ∈ T.iG.carrier,
      ∃ N : amh K t epsilon, N.center = x)
    (oL : T.carrier = Set.univ) :
    dcm K t epsilon C := {
  agF := ht
  epsilon_pos := pdG ▸ T.as9.epsilon_pos
  an2 := T.as9.axN.trans_le pdH
  carrier := T.carrier
  as9 := aFB.jJS K ht T.as9 pdG pdH
  azi := aFB.jJS K ht T.azi wcD wcE
  iG := T.iG
  fSl := T.fSl
  fSm := T.fSm
  iG_subset := T.iG_subset
  aCZ_union := T.aCZ_union
  fSn := T.fSn
  connected := T.connected
  compact := T.compact
  eu1 := {
    b1q := T.eu1.b1q
    iG_tail := T.eu1.iG_tail
    cl8 := T.eu1.cl8
  }
  eR2 := {
    b1q := T.eR2.b1q
    iG_tail := T.eR2.iG_tail
    cl8 := T.eR2.cl8
  }
  iG_epsilon := ajU
  fjL := awx
  o9N := rfl
  o9O := rfl
  aCZ_univ := oL
}
end PoincareMT
end
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Ql M] [Qs M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qx M]
  {K : oz 3 M}
theorem aRm.o9S
    (h : aRm K)
    (e : M ≃ₜ (aSh × ℝ)) : False := by
  apply h
  refine ⟨fun p => e.symm (p.1, p.2.val), ?_⟩
  exact e.symm.isOpenEmbedding.comp
    (Topology.IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
theorem aRm.imB
    (h : aRm K) :
    ¬ Nonempty (bvY K) := by
  rintro ⟨model⟩
  exact h.o9S model.do8
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Ql M] [Qs M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qx M]
  {K : oz 3 M}
def au5 (C : ais K) (r : ℝ) : Set M :=
  C.cover '' (univ ×ˢ Icc (-r) r)
theorem do9 (C : ais K) (r : ℝ) :
    Qi (C.au5 r) :=
  (isCompact_univ.prod isCompact_Icc).image C.aY4.isLocalHomeomorph.continuous
theorem dco (C : ais K)
    (r : ℝ) (p : aZ × ℝ) :
    C.cover p ∈ C.au5 r ↔ |p.2| ≤ r := by
  constructor
  · rintro ⟨q, hq, heq⟩
    rcases (C.bTA q p).mp heq with rfl | hp
    · exact abs_le.mpr hq.2
    · rw [hp]
      simpa only [a0N, abs_neg] using abs_le.mpr hq.2
  · intro hp
    exact ⟨p, ⟨mem_univ _, abs_le.mp hp⟩, rfl⟩
theorem lCs (C : ais K)
    {r : ℝ} (hr : 0 ≤ r) :
    (C.au5 r)ᶜ =
      Set.range (fun p : aZ × Ioi r => C.cover (p.1, p.2.1)) := by
  ext x
  obtain ⟨p, rfl⟩ := C.a5J x
  rw [mem_compl_iff, C.dco, not_le]
  constructor
  · intro hp
    by_cases hsign : 0 ≤ p.2
    · rw [abs_of_nonneg hsign] at hp
      exact ⟨(p.1, ⟨p.2, hp⟩), rfl⟩
    · rw [abs_of_neg (lt_of_not_ge hsign)] at hp
      refine ⟨(-p.1, ⟨-p.2, hp⟩), ?_⟩
      exact ((C.bTA p (a0N p)).mpr (Or.inr rfl)).symm
  · rintro ⟨q, hq⟩
    change C.cover (q.1, q.2.1) = C.cover p at hq
    have hpos : r < |(q.1, q.2.1).2| := by
      rw [abs_of_pos (lt_of_le_of_lt hr q.2.2)]
      exact q.2.2
    have hnot : C.cover (q.1, q.2.1) ∉ C.au5 r := by
      rw [C.dco]
      exact not_le_of_gt hpos
    rw [hq, C.dco] at hnot
    exact lt_of_not_ge hnot
end PoincareMT.ais
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u v
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Ql M] [Qs M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qx M]
def bTx (K : oz 3 M) (t : ℝ) : Prop :=
  ∀ x : M, ∀ a b : Qc (𝓡 3) x,
    (K.flow.metric t).inner x a a = 1 →
    (K.flow.metric t).inner x b b = 1 →
    (K.flow.metric t).inner x a b = 0 →
      0 < (K.flow.connection t).oH x a b
structure d93 (K : oz 3 M)
    (t : ℝ) (x : M) (epsilon C : ℝ) where
  agF : t ≤ 0
  cap : nJ (K.flow.metric t)
  aaX : cap.epsilon = epsilon
  eOI : cap.aan ≤ C
  a9U : cap.connection = K.flow.connection t
  contains : x ∈ cap.core
structure d94 (K : oz 3 M) (t C : ℝ) where
  agF : t ≤ 0
  an2 : 0 < C
  compact : Qi (Set.univ : Set M)
  topology :
    Nonempty (aDp .bFK (Set.univ : Set M)) ∨
      Nonempty (aDp .boG (Set.univ : Set M))
  positive : bTx K t
  c1T : 0 < fjK (K.flow.metric t) (K.flow.connection t)
  gCx : ∃ B : ℝ, C⁻¹ < B ∧
    ∀ x : M, ∀ a b : Qc (𝓡 3) x,
      (K.flow.metric t).inner x a a = 1 →
      (K.flow.metric t).inner x b b = 1 →
      (K.flow.metric t).inner x a b = 0 →
        B * fjK (K.flow.metric t) (K.flow.connection t) ≤
          (K.flow.connection t).oH x a b
  bIJ :
    C⁻¹ * sSup (Set.range (fun x : M =>
      (K.flow.connection t).aF x ^ (-1 / 2 : ℝ))) <
      au4 (K.flow.metric t) Set.univ
  bvH :
    au4 (K.flow.metric t) Set.univ <
      C * sInf (Set.range (fun x : M =>
        (K.flow.connection t).aF x ^ (-1 / 2 : ℝ)))
noncomputable def fSo
    {Z : Type v} [Qb Z]
    [Qd (Qa ℝ (Fin 3)) Z] [Qe (𝓡 3) ∞ Z]
    (g : RiemannianMetric 3 M) (scale : ℝ)
    (f : Diffeomorph (𝓡 3) (𝓡 3) Z M ∞) : r6 3 Z 2 :=
  fun z a => scale * g.inner (f z)
    (mfderiv (𝓡 3) (𝓡 3) f z (a 0)) (mfderiv (𝓡 3) (𝓡 3) f z (a 1))
structure gCy (K : oz 3 M)
    (t epsilon : ℝ) where
  agF : t ≤ 0
  epsilon_pos : 0 < epsilon
  compact : Qi (Set.univ : Set M)
  reference : Type u
  imx : Qb reference
  imy : Qd (Qa ℝ (Fin 3)) reference
  imA : Qe (𝓡 3) ∞ reference
  lCm : Qi (Set.univ : Set reference)
  o9Q : Qx reference
  dS2 : RiemannianMetric 3 reference
  fjN : aO dS2
  o9R : ∀ z : reference, ∀ a b : Qc (𝓡 3) z,
    dS2.inner z a a = 1 → dS2.inner z b b = 1 →
      dS2.inner z a b = 0 →
        fjN.oH z a b = 1
  scale : ℝ
  iO : 0 < scale
  identification : Diffeomorph (𝓡 3) (𝓡 3) reference M ∞
  comparison : ∃ B : ℝ, B < epsilon ^ 2 ∧ ∀ z : reference,
    dS2.acp
        (fun y a => fSo (K.flow.metric t) scale identification y a -
          dS2.inner y (a 0) (a 1)) z ^ 2 +
      (∑ j ∈ Finset.range (Nat.floor epsilon⁻¹),
        dS2.acp
          (fjN.aaC
            (fSo (K.flow.metric t) scale identification) (j + 1)) z ^ 2)
      ≤ B
inductive c1U (K : oz 3 M)
    (t : ℝ) (x : M) (epsilon C : ℝ) : Prop where
  | b9 (N : amh K t epsilon) (bfG : N.center = x)
  | cap (N : d93 K t x epsilon C)
  | component (N : d94 K t C)
  | round (N : gCy K t epsilon)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.cBs
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem wcl
    (g : RiemannianMetric 3 M) (D : aO g)
    (hD : D.adt) (x : M) :
    aje g D x ≤ 9 * D.aah 1 x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hdim : Module.finrank ℝ (Qc (𝓡 3) x) = 3 :=
    finrank_euclideanSpace_fin
  have hb (i) : g.cV x (b i) = 1 := by
    change Real.sqrt (inner ℝ (b i) (b i)) = 1
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one]
    norm_num
  have hn : Nonempty {v : Qc (𝓡 3) x // g.inner x v v = 1} := by
    let i : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)) := ⟨0, by omega⟩
    refine ⟨b i, ?_⟩
    change inner ℝ (b i) (b i) = 1
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one]
    norm_num
  unfold aje
  apply csSup_le (Set.range_nonempty (f := fun v :
    {v : Qc (𝓡 3) x // g.inner x v v = 1} =>
      |mvfderiv (𝓡 3) D.aF x v.1|))
  rintro _ ⟨v, rfl⟩
  have hv : g.cV x v.1 = 1 := by
    simp only [RiemannianMetric.cV, v.2, Real.sqrt_one]
  change |mvfderiv (𝓡 3) D.aF x v.1| ≤ _
  rw [← D.e9n hD x v.1]
  calc
    _ ≤ ∑ i, |D.j7 D.v9 x ![v.1, b i, b i]| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qc (𝓡 3) x)),
        3 * D.aah 1 x := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [hb, hv, mul_one, Nat.cast_ofNat] using
        D.fkb hD x v.1 (b i) (b i)
    _ = _ := by simp [hdim]; ring
end PoincareMT.cBs
end
section
open Set Filter Metric Poincare.Gluing
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
theorem zon
    {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i)) (hO : buN U hU O)
    [T2Space (Quotient O.setoid)]
    (i₀ : ι) {C₀ : Set (Piece U i₀)} (hC₀ : Qi C₀)
    {M : ℕ → Type*} [∀ k, Qb (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qe (𝓡 n) ∞ (M k)]
    {e : ∀ k i, Piece U i → M k}
    (hopen : ∀ k, Topology.IsOpenEmbedding (e k i₀))
    (hsmooth : letI := (hU i₀).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i₀)) :
    letI := atE U hU O
    ∃ V : Set (Quotient O.setoid), IsOpen V ∧ Qi (closure V) ∧
      O.include i₀ '' C₀ ⊆ V ∧
      ∃ F : ∀ k, Quotient O.setoid → M k,
        bv5 U hU O e F V ∧
        ∀ k, Topology.IsOpenEmbedding (fun x : V => F k x) ∧
          IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (F k) V ∧
          ∀ y : Piece U i₀, y ∈ C₀ → F k (O.include i₀ y) = e k i₀ y := by
  classical
  let : Ja (Piece U i₀) := (hU i₀).locallyCompactSpace
  let : Qd (Qa ℝ (Fin n)) (Piece U i₀) :=
    (hU i₀).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := atE U hU O
  let q := O.include i₀
  have hq := O.buM i₀
  obtain ⟨C, hC, zoD⟩ := exists_compact_superset hC₀
  let V := q '' interior C
  have hV : IsOpen V := hq.isOpenMap _ isOpen_interior
  have hVc : Qi (closure V) :=
    (hC.image hq.continuous).of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono interior_subset) (hC.image hq.continuous).isClosed)
  let F : ∀ k, Quotient O.setoid → M k :=
    fun k z => e k i₀ (Function.invFun q z)
  have hFq (k : ℕ) (x : Piece U i₀) : F k (q x) = e k i₀ x := by
    exact congrArg (e k i₀)
      (Function.leftInverse_invFun (show Function.Injective q from hq.injective) x)
  refine ⟨V, hV, hVc, image_mono zoD, F, ?_, ?_⟩
  · rintro z ⟨x, hx, rfl⟩
    refine ⟨i₀, interior C, isOpen_interior, ⟨x, hx, rfl⟩,
      subset_rfl, (fun _ => id), Eventually.of_forall (fun _ => contDiff_id), ?_, ?_⟩
    · intro m K _
      exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
        Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε
    · exact Eventually.of_forall fun k y _ => by
        simpa only [id_eq, a6H] using hFq k y
  · intro k
    refine ⟨?_, ?_, fun y _ => hFq k y⟩
    · let H := hq.isEmbedding.toHomeomorph
      have hVr : V ⊆ range q := image_subset_range _ _
      let incl : V → range q := inclusion hVr
      have hincl : Topology.IsOpenEmbedding incl :=
        .inclusion hVr (hV.preimage continuous_subtype_val)
      have hH (z : range q) : q (H.symm z) = z :=
        congrArg Subtype.val (H.apply_symm_apply z)
      have hF : (fun z : V => F k z) = e k i₀ ∘ (H.symm ∘ incl) := by
        funext z
        change F k z = e k i₀ (H.symm (incl z))
        rw [← hFq k (H.symm (incl z))]
        exact congrArg (F k) (hH (incl z)).symm
      rw [hF]
      exact (hopen k).comp (H.symm.isOpenEmbedding.comp hincl)
    · rintro ⟨z, hz⟩
      obtain ⟨x, _, rfl⟩ := hz
      apply (cxX U hU O hO i₀ x).of_comp
      exact (hsmooth k x).congr_of_eventuallyEq (Eventually.of_forall (hFq k))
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
    (hD : ∀ i j, Je
      (fun k (p : Piece U i × Piece U j) => dist (e k i p.1) (e k j p.2))
      (D i j) atTop)
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
include hD he hc jG hopen hconn hsmooth in
theorem qkD
    (hbound : ∀ i j, ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x)))) :
    letI : ∀ l, Ja (Piece U l) := fun l => (hU l).locallyCompactSpace
    let O := a7W (fun l q x y =>
      (hD l q).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y)))
      L he c hc jG hopen hconn
    ∀ {F : ∀ k, Quotient O.setoid → M k} {V : Set (Quotient O.setoid)},
      IsOpen V → bv5 U hU O e F V → ∀ i,
      let Ω := Subtype.val '' (O.include i ⁻¹' V)
      let r := fun k => azr U hU
        (fun x => Function.invFun (e k i) (F k (O.include i x)))
      (∀ x ∈ Ω, ∃ W : Set (Qa ℝ (Fin n)),
        IsOpen W ∧ x ∈ W ∧ W ⊆ Ω ∧
        ∀ᶠ k in atTop, Qh ℝ ∞ (r k) W) ∧
      ∀ m K, Qi K → K ⊆ Ω →
        Qq (fun k => iteratedFDeriv ℝ m (r k))
          (iteratedFDeriv ℝ m id) atTop K := by
  let : ∀ l, Ja (Piece U l) := fun l => (hU l).locallyCompactSpace
  let hp := fun l q x y => (hD l q).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  let O := a7W hp L he c hc jG hopen hconn
  dsimp only
  intro F V hV ayf i
  let Ω := Subtype.val '' (O.include i ⁻¹' V)
  let r := fun k => azr U hU
    (fun x => Function.invFun (e k i) (F k (O.include i x)))
  have hΩ : IsOpen Ω := (hU i).isOpenEmbedding_subtypeVal.isOpenMap _
    (hV.preimage (O.buM i).continuous)
  have hlocal : ∀ x ∈ Ω, ∃ W : Set (Qa ℝ (Fin n)),
      IsOpen W ∧ x ∈ W ∧ W ⊆ Ω ∧
      ∃ g : ℕ → Qa ℝ (Fin n) → Qa ℝ (Fin n),
        (∀ᶠ k in atTop, EqOn (r k) (g k) W) ∧
        (∀ᶠ k in atTop, Qh ℝ ∞ (g k) W) ∧
        ∀ m K, Qi K → K ⊆ W →
          Qq (fun k => iteratedFDeriv ℝ m (g k))
            (iteratedFDeriv ℝ m id) atTop K := by
    rintro _ ⟨x, hxV, rfl⟩
    obtain ⟨j, B, hB, hqB, _, a, ha, haj, oA⟩ :=
      ayf (O.include i x) hxV
    obtain ⟨y, hyB, hyx⟩ := hqB
    have hxy := (O.bZv i j x y).mp hyx.symm
    obtain ⟨W₀, hW₀, k2m, zoa, heq⟩ :=
      zn7 U hU (O.transition i j)
        (O.include i) (O.include j)
        (fun z hz => (O.bZv i j z _).mpr ⟨hz, rfl⟩)
        hB hxy.1 (hxy.2.symm ▸ hyB) oA
    obtain ⟨bR6, bq4⟩ := zn8
      U hU hD L he c hc jG hopen hconn hsmooth hbound i j ha haj
    obtain ⟨W₁, hW₁, mnD, _, zob⟩ :=
      bR6 x (mem_image_of_mem Subtype.val hxy.1)
    let W := (W₀ ∩ W₁) ∩ Ω
    let g := fun k => azr U hU
      (fun y => Function.invFun (e k i) (e k j y)) ∘
        (a k ∘ azr U hU (transition (fun l q => D l q) i j))
    refine ⟨W, (hW₀.inter hW₁).inter hΩ,
      ⟨⟨k2m, mnD⟩, mem_image_of_mem Subtype.val hxV⟩,
      inter_subset_right, g, ?_, ?_, ?_⟩
    · exact heq.mono fun k hk => hk.mono (fun _ hz => hz.1.1)
    · exact zob.mono fun k hk => hk.mono (fun _ hz => hz.1.2)
    · intro m K hK hKW
      exact bq4 m K hK (fun z hz => zoa (hKW hz).1.1)
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨W, hW, hxW, hWΩ, g, heq, hsmooth, _⟩ := hlocal x hx
    refine ⟨W, hW, hxW, hWΩ, ?_⟩
    filter_upwards [heq, hsmooth] with k hk hks
    exact hks.congr hk
  · intro m K hK hKΩ
    apply jMF hΩ ?_ m hK hKΩ
    intro x hx
    obtain ⟨W, hW, hxW, hWΩ, g, heq, _, bq4⟩ := hlocal x hx
    exact ⟨W, hW, hxW, hWΩ, g, id, heq, fun _ _ => rfl, bq4⟩
end PoincareMT.adN
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Poincare.Gluing
open scoped Manifold ContDiff Topology
namespace PoincareMT.adN
variable {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i)) (hs : buN U hU O)
include hs in
theorem zod
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (f : Quotient O.setoid → M) (i : ι) (x : Piece U i) :
    letI := atE U hU O
    letI := aQU U hU O hs
    letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    Jb (𝓡 n) (𝓡 n) ∞ f (O.include i x) →
      let A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
        bZ0 (I := 𝓡 n) (J := 𝓡 n) g f (O.include i x)
      let D : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
        mfderiv (𝓡 n) (𝓡 n) (O.include i) x
      A.bilinearComp D D =
        g.c7 (aeT U hU (f ∘ O.include i)) x := by
  let := atE U hU O
  let := aQU U hU O hs
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro hf
  have hi := (cxX U hU O hs i).contMDiff x
  have hd := cRn U hU x (hf.comp x hi)
  rw [mfderiv_comp x (hf.mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp))] at hd
  ext v w
  change g.inner (f (O.include i x))
      (mfderiv (𝓡 n) (𝓡 n) f (O.include i x)
        (mfderiv (𝓡 n) (𝓡 n) (O.include i) x v))
      (mfderiv (𝓡 n) (𝓡 n) f (O.include i x)
        (mfderiv (𝓡 n) (𝓡 n) (O.include i) x w)) =
    g.inner (aeT U hU (f ∘ O.include i) x)
      (mfderiv (𝓡 n) (𝓡 n) (aeT U hU (f ∘ O.include i)) x v)
      (mfderiv (𝓡 n) (𝓡 n) (aeT U hU (f ∘ O.include i)) x w)
  rw [a6H, hd]
  rfl
theorem pGj
    [T2Space (Quotient O.setoid)]
    {E : ℕ → Set (Quotient O.setoid)}
    (hE : ∀ k, IsOpen (E k)) (a4k : Monotone E) (a1g : (⋃ k, E k) = univ)
    {M : ℕ → Type*} [∀ k, Qb (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qe (𝓡 n) ∞ (M k)]
    (F : ∀ k, Quotient O.setoid → M k)
    (hF : letI := atE U hU O
      ∀ k, IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (F k) (E k))
    (gSource : ∀ k, ℝ → RiemannianMetric n (M k))
    (g : ∀ i, ℝ → a7w U hU i)
    (hg : ∀ t, bK7 U hU O (fun i => g i t))
    {J : Set ℝ}
    (B : ι → ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : ∀ i, Qo (B i) (J ×ˢ U i))
    (hcoeff : letI : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI : ∀ i, Qe (𝓡 n) ∞ (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
      ∀ i t, t ∈ J → ∀ (x : Piece U i) v w, (g i t).inner x v w = B i (t, x) v w)
    (hconv : ∀ i C, Qi C → C ⊆ J ×ˢ U i → Qq
      (fun k p => (gSource k p.1).c7
        (aeT U hU (F k ∘ O.include i)) p.2) (B i) atTop C) :
    letI := atE U hU O
    letI := aQU U hU O hs
    ∀ K I, Qi K → Qi I → I ⊆ J → ∀ ε > 0,
      ∀ᶠ k in atTop, ∀ t ∈ I, ∀ x ∈ K, ∀ v w : Qc (𝓡 n) x,
        Real.sqrt ((bof U hU O hs (fun i => g i t) (hg t)).inner x v v) ≤ 1 →
        Real.sqrt ((bof U hU O hs (fun i => g i t) (hg t)).inner x w w) ≤ 1 →
        |(gSource k t).inner (F k x) (mfderiv (𝓡 n) (𝓡 n) (F k) x v)
            (mfderiv (𝓡 n) (𝓡 n) (F k) x w) -
          (bof U hU O hs (fun i => g i t) (hg t)).inner x v w| < ε := by
  let := atE U hU O
  let := aQU U hU O hs
  let : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, Qe (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  apply znh U hU O hs g hg
    (A := fun k t => bZ0 (I := 𝓡 n) (J := 𝓡 n) (gSource k t) (F k))
  · intro i
    have h := (hB i).comp (s := J ×ˢ (univ : Set (Piece U i))) (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1, p.2.property⟩)
    apply h.congr
    intro p hp
    ext v w
    exact hcoeff i p.1 hp.1 p.2 v w
  · intro i I C hI hIJ hC
    let a : ℝ × Piece U i → ℝ × Qa ℝ (Fin n) := fun p => (p.1, p.2)
    have ha : Qm a := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have hIC : Qi (a '' (I ×ˢ C)) := (hI.prod hC).image ha
    have zoe : a '' (I ×ˢ C) ⊆ J ×ˢ U i := by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨hIJ hp.1, p.2.property⟩
    have ht := ((hconv i _ hIC zoe).comp a).mono (subset_preimage_image a _)
    have htarget : EqOn (B i ∘ a)
        (fun p : ℝ × Piece U i => (g i p.1).inner p.2) (I ×ˢ C) := by
      intro p hp
      ext v w
      exact (hcoeff i p.1 (hIJ hp.1) p.2 v w).symm
    apply (ht.congr_right htarget).congr
    have hCQ : Qi (O.include i '' C) :=
      hC.image (O.buM i).continuous
    obtain ⟨N, hN⟩ := hCQ.elim_directed_cover E hE
      (by rw [a1g]; exact subset_univ _) a4k.directed_le
    filter_upwards [eventually_ge_atTop N] with k hk p hp
    exact (zod U hU O hs (gSource k p.1) (F k) i p.2
      ((hF k ⟨O.include i p.2, a4k hk (hN (mem_image_of_mem _ hp.2))⟩).contMDiffAt)).symm
end PoincareMT.adN
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem uUE (D : aO g)
    {k : ℕ} (x : M)
    (A : MultilinearMap ℝ (fun _ : Fin k ↦ Qc (𝓡 n) x) ℝ)
    (a d : Qc (𝓡 n) x)
    (v : Fin k → Qc (𝓡 n) x) (r : Fin k) :
    let b := g.orthonormalBasis x
    A (Function.update v r (D.curvature x a d (v r))) =
      ∑ q, D.jW x a d (b q) (v r) *
        A (Function.update v r (b q)) := by
  classical
  dsimp only
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hb : (∑ q, D.jW x a d (b q) (v r) • b q) =
      D.curvature x a d (v r) := by
    change (∑ q, inner ℝ (D.curvature x a d (v r)) (b q) • b q) = _
    simpa only [real_inner_comm] using b.sum_repr' (D.curvature x a d (v r))
  conv_lhs => rw [← hb]
  simp only [A.map_update_sum, A.map_update_smul, smul_eq_mul, b]
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem uSv
    (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    (x : M) (a : Qc (𝓡 n) x)
    (v : Fin k → Qc (𝓡 n) x) :
    let b := g.orthonormalBasis x
    let K := D.j7 T
    D.j7 (D.agS T) x (Fin.cons a v) -
      D.agS K x (Fin.cons a v) =
      -(∑ p, ∑ q,
        D.jW x a (b p) (b q) (b p) *
          K x (Fin.cons (b q) v)) -
      2 * (∑ p, ∑ r, ∑ q,
        D.jW x a (b p) (b q) (v r) *
          K x (Fin.cons (b p) (Function.update v r (b q)))) -
      (∑ p, ∑ r, ∑ q,
        D.j7 D.wX x
          ![b p, a, b p, b q, v r] *
          T x (Function.update v r (b q))) := by
  classical
  dsimp only
  let b := g.orthonormalBasis x
  let K := D.j7 T
  let C := D.aaC T 3 x
  have hK : vX K :=
    aBA D hT
  obtain ⟨L, hL⟩ := hK.1 x
  have hpoint (p : Fin (Module.finrank ℝ (Qc (𝓡 n) x))) :
      C (Fin.cons a (Fin.cons (b p) (Fin.cons (b p) v))) -
        C (Fin.cons (b p) (Fin.cons (b p) (Fin.cons a v))) =
        -(∑ q, D.jW x a (b p) (b q) (b p) *
          K x (Fin.cons (b q) v)) -
        2 * (∑ r, ∑ q, D.jW x a (b p) (b q) (v r) *
          K x (Fin.cons (b p) (Function.update v r (b q)))) -
        (∑ r, ∑ q,
          D.j7 D.wX x
            ![b p, a, b p, b q, v r] *
            T x (Function.update v r (b q))) := by
    have fO := d40 D hK x a (b p)
      (Fin.cons (b p) v)
    have uUF (r : Fin (k + 1)) :
        K x (Function.update (Fin.cons (b p) v) r
          (D.curvature x a (b p)
            ((Fin.cons (b p) v : Fin (k + 1) → Qc (𝓡 n) x) r))) =
          ∑ q, D.jW x a (b p) (b q)
            ((Fin.cons (b p) v : Fin (k + 1) → Qc (𝓡 n) x) r) *
            K x (Function.update (Fin.cons (b p) v) r (b q)) := by
      simpa only [hL] using
        uUE D x L a (b p) (Fin.cons (b p) v) r
    simp only [uUF] at fO
    rw [Fin.sum_univ_succ] at fO
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
      ← Fin.cons_update] at fO
    change C (Fin.cons a (Fin.cons (b p) (Fin.cons (b p) v))) -
      C (Fin.cons (b p) (Fin.cons a (Fin.cons (b p) v))) = _ at fO
    have kJ := uUG D hT x (b p) a (b p) v
    simp only [Finset.sum_add_distrib] at kJ
    change C (Fin.cons (b p) (Fin.cons a (Fin.cons (b p) v))) -
      C (Fin.cons (b p) (Fin.cons (b p) (Fin.cons a v))) = _ at kJ
    linarith only [fO, kJ]
  rw [jos D hT]
  change (∑ p, C (Fin.cons a (Fin.cons (b p) (Fin.cons (b p) v)))) -
    (∑ p, C (Fin.cons (b p) (Fin.cons (b p) (Fin.cons a v)))) = _
  rw [← Finset.sum_sub_distrib]
  simp_rw [hpoint]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, b, K]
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
noncomputable def caQ (g : RiemannianMetric n M)
    (f h : M → ℝ) (x : M) : ℝ :=
  ∑ i, mvfderiv (𝓡 n) f x (g.orthonormalBasis x i) *
    mvfderiv (𝓡 n) h x (g.orthonormalBasis x i)
theorem uVE (g : RiemannianMetric n M)
    (f h : M → ℝ) (x : M) :
    caQ g f h x ^ 2 ≤
      aOX g f x * aOX g h x := by
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
private theorem oKH {k : ℕ} {V : Type*}
    (v : Fin 0 → V) (w : Fin k → V) :
    (fun i => Fin.append v w (Fin.cast (Nat.zero_add k).symm i)) = w := by
  rw [Fin.append_left_nil v w rfl]
  funext i
  apply congrArg w
  apply Fin.ext
  rfl
private theorem uVF (D : aO g)
    {k l : ℕ} (h : k = l) (T : r6 n M k)
    (x : M) (v : Qc (𝓡 n) x)
    (w : Fin l → Qc (𝓡 n) x) :
    D.j7 (b0W h T) x (Fin.cons v w) =
      D.j7 T x
        (Fin.cons v (fun i => w (Fin.cast h i))) := by
  cases h
  rfl
private theorem uVG (D : aO g) (f : M → ℝ)
    (x : M) (v : Qc (𝓡 n) x)
    (w : Fin 0 → Qc (𝓡 n) x) :
    D.j7 (fun y (_ : Fin 0 → Qc (𝓡 n) y) => f y)
      x (Fin.cons v w) = mvfderiv (𝓡 n) f x v := by
  simp [aO.j7]
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem uVH (D : aO g) {r : ℕ}
    {T : r6 n M r} (hT : vX T)
    (x : M) (v : Qc (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => (g.acp T y) ^ 2) x v =
      2 * (∑ a : Fin r → Fin (Module.finrank ℝ (Qc (𝓡 n) x)),
        T x (fun i => g.orthonormalBasis x (a i)) *
          D.j7 T x
            (Fin.cons v (fun i => g.orthonormalBasis x (a i)))) := by
  classical
  let A : r6 n M (0 + r * 2) :=
    b0W (Nat.zero_add (r * 2)).symm (bkC T T)
  have hcast {k l : ℕ} (h : k = l) {S : r6 n M k}
      (hS : vX S) : vX (b0W h S) := by
    cases h
    exact hS
  have hA : vX A :=
    hcast _ (jyG hT hT)
  have htrace : caN (p := 0) (r := r) g A =
      (fun y (_ : Fin 0 → Qc (𝓡 n) y) => (g.acp T y) ^ 2) := by
    funext y w
    unfold RiemannianMetric.acp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    change (∑ a : Fin r → Fin (Module.finrank ℝ (Qc (𝓡 n) y)),
      bkC T T y
      (fun j => Fin.append w
        (bSQ (fun i => g.orthonormalBasis y (a i)))
        (Fin.cast (Nat.zero_add (r * 2)).symm j))) = _
    apply Finset.sum_congr rfl
    intro a _
    rw [oKH]
    simp only [bkC, bSQ, Equiv.symm_apply_apply, pow_two]
  have hd := uSf D hA x v
    (fun i : Fin 0 => Fin.elim0 i)
  rw [htrace, uVG] at hd
  rw [hd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [A]
  rw [uVF, oKH,
    jyI D hT hT]
  simp only [bSQ, Equiv.symm_apply_apply]
  ring
private theorem uVI (g : RiemannianMetric n M) {r : ℕ}
    (S : r6 n M (r + 1)) (x : M) :
    (g.acp S x) ^ 2 =
      ∑ i, ∑ a : Fin r → Fin (Module.finrank ℝ (Qc (𝓡 n) x)),
        (S x (Fin.cons (g.orthonormalBasis x i)
          (fun j => g.orthonormalBasis x (a j)))) ^ 2 := by
  classical
  let d := Module.finrank ℝ (Qc (𝓡 n) x)
  let b := g.orthonormalBasis x
  let q (a : Fin (r + 1) → Fin d) := (S x (fun j => b (a j))) ^ 2
  change (Real.sqrt (∑ a, q a)) ^ 2 = _
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => Fin d)).sum_comp q,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  change (S x (fun j => b ((Fin.cons i a : Fin (r + 1) → Fin d) j))) ^ 2 = _
  have he : (fun j => b ((Fin.cons i a : Fin (r + 1) → Fin d) j)) =
      (Fin.cons (b i) (fun j => b (a j)) : Fin (r + 1) → Qc (𝓡 n) x) :=
    Fin.comp_cons b i a
  rw [he]
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem uVJ (D : aO g) {r : ℕ}
    {T : r6 n M r} (hT : vX T) (x : M) :
    aOX g (fun y => (g.acp T y) ^ 2) x ≤
      4 * (g.acp T x) ^ 2 *
        (g.acp (D.j7 T) x) ^ 2 := by
  classical
  let d := Module.finrank ℝ (Qc (𝓡 n) x)
  let b := g.orthonormalBasis x
  let f (a : Fin r → Fin d) := T x (fun j => b (a j))
  let q (i : Fin d) (a : Fin r → Fin d) :=
    D.j7 T x (Fin.cons (b i) (fun j => b (a j)))
  have hnorm : (g.acp T x) ^ 2 = ∑ a, f a ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hnext : (g.acp (D.j7 T) x) ^ 2 =
      ∑ i, ∑ a, q i a ^ 2 := uVI g _ x
  unfold aOX
  simp_rw [uVH D hT]
  change (∑ i : Fin d, (2 * ∑ a, f a * q i a) ^ 2) ≤ _
  rw [hnorm, hnext, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (q i)
  nlinarith only [h]
private theorem uVK (D : aO g) (m : ℕ) :
    vX
      (D.aaC D.wX m) := by
  induction m with
  | zero => exact isSmoothCovariantTensor_riemannEvaluation D
  | succ m ih => exact aBA D ih
theorem oKI
    (D : aO g) (m : ℕ) (x : M) :
    aOX g (fun y => (D.aah m y) ^ 2) x ≤
      4 * (D.aah m x) ^ 2 *
        (D.aah (m + 1) x) ^ 2 := by
  exact uVJ D (uVK D m) x
theorem uVC
    (D : aO g) (m : ℕ) (x : M) :
    -2 * caQ g
      (fun y => (D.aah m y) ^ 2)
      (fun y => (D.aah (m + 1) y) ^ 2) x ≤
      ((D.aah (m + 1) x) ^ 2) ^ 2 +
        16 * (D.aah m x) ^ 2 *
          (D.aah (m + 2) x) ^ 2 := by
  let f := fun y => (D.aah m y) ^ 2
  let h := fun y => (D.aah (m + 1) y) ^ 2
  let u := f x
  let v := h x
  let w := (D.aah (m + 2) x) ^ 2
  let p := caQ g f h x
  have hu : 0 ≤ u := sq_nonneg _
  have hv : 0 ≤ v := sq_nonneg _
  have hw : 0 ≤ w := sq_nonneg _
  have hcs : p ^ 2 ≤ aOX g f x * aOX g h x :=
    uVE g f h x
  have hf := oKI D m x
  have hh := oKI D (m + 1) x
  have ad7 : aOX g f x * aOX g h x ≤
      (4 * u * v) * (4 * v * w) :=
    mul_le_mul hf hh (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hbound : p ^ 2 ≤ 16 * u * v ^ 2 * w := by
    nlinarith only [hcs.trans ad7]
  have hrhs : 0 ≤ v ^ 2 + 16 * u * w := by positivity
  change -2 * p ≤ v ^ 2 + 16 * u * w
  nlinarith [sq_nonneg (v ^ 2 - 16 * u * w),
    sq_nonneg (v ^ 2 + 16 * u * w + 2 * p)]
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem oKF (D : aO g) (A : ℝ)
    {f h : M → ℝ} (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hh : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) (x : M) :
    D.laplacian (fun y => (A + f y) * h y) x =
      (A + f x) * D.laplacian h x + h x * D.laplacian f x +
        2 * caQ g f h x := by
  have hfd (y : M) := (hf y).mdifferentiableAt (by simp)
  have hhd (y : M) := (hh y).mdifferentiableAt (by simp)
  have liq (y : M) : Qr (𝓡 n) 𝓘(ℝ, ℝ) (fun z => A + f z) y :=
    mdifferentiableAt_const.add (hfd y)
  have hprod (y : M) (v : Qc (𝓡 n) y) :
      mvfderiv (𝓡 n) (fun z => (A + f z) * h z) y v =
        (A + f y) * mvfderiv (𝓡 n) h y v +
          h y * mvfderiv (𝓡 n) f y v := by
    simp only [mvfderiv_fun_mul (liq y) (hhd y),
      mvfderiv_fun_add mdifferentiableAt_const (hfd y), mvfderiv_const,
      zero_add, add_apply, smul_apply, smul_eq_mul]
  have hH (u v : Qc (𝓡 n) x) :
      D.k8 (fun y => (A + f y) * h y) x u v =
        (A + f x) * D.k8 h x u v + h x * D.k8 f x u v +
          mvfderiv (𝓡 n) f x u * mvfderiv (𝓡 n) h x v +
          mvfderiv (𝓡 n) h x u * mvfderiv (𝓡 n) f x v := by
    let Y := FiberBundle.extend (Qa ℝ (Fin n)) v
    let df := fun y => mvfderiv (𝓡 n) f y (Y y)
    let dh := fun y => mvfderiv (𝓡 n) h y (Y y)
    have hdf : Qr (𝓡 n) 𝓘(ℝ, ℝ) df x :=
      (cON (hf x)
        (FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n)
          (EuclideanSpace ℝ (Fin n)) v)).mdifferentiableAt (by simp)
    have hdh : Qr (𝓡 n) 𝓘(ℝ, ℝ) dh x :=
      (cON (hh x)
        (FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n)
          (EuclideanSpace ℝ (Fin n)) v)).mdifferentiableAt (by simp)
    have he : (fun y => mvfderiv (𝓡 n) (fun z => (A + f z) * h z) y (Y y)) =
        (fun y => (A + f y) * dh y + h y * df y) := funext fun y => hprod y (Y y)
    have hd : mvfderiv (𝓡 n)
        (fun y => mvfderiv (𝓡 n) (fun z => (A + f z) * h z) y (Y y)) x u =
        (A + f x) * mvfderiv (𝓡 n) dh x u +
          mvfderiv (𝓡 n) h x v * mvfderiv (𝓡 n) f x u +
          (h x * mvfderiv (𝓡 n) df x u +
            mvfderiv (𝓡 n) f x v * mvfderiv (𝓡 n) h x u) := by
      rw [he]
      erw [mvfderiv_fun_add ((liq x).mul hdh) ((hhd x).mul hdf),
        mvfderiv_fun_mul (liq x) hdh, mvfderiv_fun_mul (hhd x) hdf,
        mvfderiv_fun_add mdifferentiableAt_const (hfd x), mvfderiv_const]
      simp only [zero_add, add_apply, smul_apply, smul_eq_mul,
        df, dh, Y, FiberBundle.extend_apply_self]
    change mvfderiv (𝓡 n)
      (fun y => mvfderiv (𝓡 n) (fun z => (A + f z) * h z) y (Y y)) x
        (FiberBundle.extend (Qa ℝ (Fin n)) u x) -
      mvfderiv (𝓡 n) (fun z => (A + f z) * h z) x
        (D.connection Y x (FiberBundle.extend (Qa ℝ (Fin n)) u x)) = _
    simp only [FiberBundle.extend_apply_self]
    rw [hd, hprod]
    simp only [aO.k8, aO.axg,
      FiberBundle.extend_apply_self]
    change _ = (A + f x) *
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
end PoincareMT.aaH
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
private theorem oJS (D : aO g) (x : M)
    (a b c d : Qc (𝓡 n) x) :
    D.jW x a b c d =
      ∑ i, g.inner x (g.orthonormalBasis x i) a *
        D.jW x (g.orthonormalBasis x i) b c d := by
  classical
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let e := g.orthonormalBasis x
  obtain ⟨P, hP⟩ := (isSmoothCovariantTensor_riemannEvaluation D).1 x
  let L := P.toLinearMap ![0, b, c, d] 0
  have hL (a : Qc (𝓡 n) x) : L a = D.jW x a b c d := by
    have hu : Function.update ![0, b, c, d] 0 a = ![a, b, c, d] := by
      funext i
      fin_cases i <;> simp [Function.update]
    change P (Function.update ![0, b, c, d] 0 a) = D.jW x a b c d
    rw [hu]
    exact (hP ![a, b, c, d]).symm
  calc
    _ = L a := (hL a).symm
    _ = L (∑ i, inner ℝ (e i) a • e i) := congrArg L (e.sum_repr' a).symm
    _ = ∑ i, inner ℝ (e i) a * D.jW x (e i) b c d := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul, hL]
      rfl
    _ = _ := rfl
set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uUc (D : aO g) (x : M)
    (a b c d : Qc (𝓡 n) x) :
    let e := g.orthonormalBasis x
    (∑ i, (D.jW x (D.curvature x a (e i) (e i)) b c d +
      D.jW x (e i) (D.curvature x a (e i) b) c d +
      D.jW x (e i) b (D.curvature x a (e i) c) d +
      D.jW x (e i) b c (D.curvature x a (e i) d))) -
      (∑ i, (D.jW x (D.curvature x b (e i) (e i)) a c d +
        D.jW x (e i) (D.curvature x b (e i) a) c d +
        D.jW x (e i) a (D.curvature x b (e i) c) d +
        D.jW x (e i) a c (D.curvature x b (e i) d))) =
      (∑ i, (D.e4 x a (e i) * D.jW x (e i) b c d +
        D.e4 x b (e i) * D.jW x a (e i) c d)) -
      2 * (D.aua x a b c d - D.aua x a b d c -
        D.aua x a d b c + D.aua x a c b d) := by
  classical
  let e := g.orthonormalBasis x
  let E := Qc (𝓡 n) x
  let R := D.jW x
  let K := D.curvature x
  let B := D.aua x
  have hswap (a b c d : E) : R a b c d = -R b a c d :=
    awa D x b a c d
  have hlast (a b c d : E) : R a b c d = -R a b d c :=
    ayW D x a b c d
  have hpair (a b c d : E) : R a b c d = R c d a b :=
    cf3 D x a b c d
  have jyW (a b c d : E) : R a b c d = R a c b d - R a d b c := by
    have h := cqY D x a b c d
    change R a b c d + R b c a d + R c a b d = 0 at h
    rw [hpair b c a d, hswap c a b d] at h
    linarith only [h]
  have hcoeff (a b c : E) (i) : g.inner x (e i) (K a b c) = R a b (e i) c := by
    rw [g.symm]
    rfl
  have hR1 (v a c d : E) : R v a c d = ∑ i, g.inner x (e i) v * R (e i) a c d :=
    oJS D x v a c d
  have hR2 (v a c d : E) : R a v c d = ∑ i, g.inner x (e i) v * R a (e i) c d := by
    calc
      _ = -R v a c d := hswap a v c d
      _ = -(∑ i, g.inner x (e i) v * R (e i) a c d) := congrArg Neg.neg (hR1 v a c d)
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hswap (e i) a c d]
        ring
  have hR3 (v a b d : E) : R a b v d = ∑ i, g.inner x (e i) v * R a b (e i) d := by
    rw [hpair a b v d, hR1 v d a b]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hpair (e i) d a b]
  have hR4 (v a b c : E) : R a b c v = ∑ i, g.inner x (e i) v * R a b c (e i) := by
    rw [hpair a b c v, hR2 v c a b]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hpair c (e i) a b]
  have jyX (a b c d : E) : B a b c d = B c d a b := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact mul_comm _ _
  have oJT (a b c d : E) : B b a c d = B a b d c := by
    change (∑ i, ∑ j, R b (e i) a (e j) * R c (e i) d (e j)) =
      ∑ i, ∑ j, R a (e i) b (e j) * R d (e i) c (e j)
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hpair b (e j) a (e i), hpair c (e j) d (e i)]
  have h0 (a b c d : E) :
      (∑ i, R (K a (e i) (e i)) b c d) =
        ∑ i, D.e4 x a (e i) * R (e i) b c d := by
    calc
      _ = ∑ i, ∑ j, R a (e i) (e j) (e i) * R (e j) b c d := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hR1 (K a (e i) (e i)) b c d]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hcoeff]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_mul]
        rfl
  have h1 (a b c d : E) :
      (∑ i, R (e i) (K a (e i) b) c d) = -(B a b c d - B a b d c) := by
    change (∑ i, R (e i) (K a (e i) b) c d) =
      -((∑ i, ∑ j, R a (e i) b (e j) * R c (e i) d (e j)) -
        ∑ i, ∑ j, R a (e i) b (e j) * R d (e i) c (e j))
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hR2 (K a (e i) b) (e i) c d,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hcoeff, hlast a (e i) (e j) b, hpair (e i) (e j) c d,
      jyW c d (e i) (e j), hpair c (e j) d (e i)]
    ring
  have h2 (a b c d : E) :
      (∑ i, R (e i) b (K a (e i) c) d) = -B a c b d := by
    change (∑ i, R (e i) b (K a (e i) c) d) =
      -(∑ i, ∑ j, R a (e i) c (e j) * R b (e i) d (e j))
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hR3 (K a (e i) c) (e i) b d, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hcoeff, hlast a (e i) (e j) c, hswap (e i) b (e j) d,
      hlast b (e i) (e j) d]
    ring
  have h3 (a b c d : E) :
      (∑ i, R (e i) b c (K a (e i) d)) = B a d b c := by
    change (∑ i, R (e i) b c (K a (e i) d)) =
      ∑ i, ∑ j, R a (e i) d (e j) * R b (e i) c (e j)
    apply Finset.sum_congr rfl
    intro i hi
    rw [hR4 (K a (e i) d) (e i) b c]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hcoeff, hlast a (e i) (e j) d, hswap (e i) b c (e j)]
    ring
  have h0b : (∑ i, D.e4 x b (e i) * R (e i) a c d) =
      -(∑ i, D.e4 x b (e i) * R a (e i) c d) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hswap (e i) a c d]
    ring
  change (∑ i, (R (K a (e i) (e i)) b c d + R (e i) (K a (e i) b) c d +
      R (e i) b (K a (e i) c) d + R (e i) b c (K a (e i) d))) -
    (∑ i, (R (K b (e i) (e i)) a c d + R (e i) (K b (e i) a) c d +
      R (e i) a (K b (e i) c) d + R (e i) a c (K b (e i) d))) =
    (∑ i, (D.e4 x a (e i) * R (e i) b c d + D.e4 x b (e i) * R a (e i) c d)) -
      2 * (B a b c d - B a b d c - B a d b c + B a c b d)
  simp only [Finset.sum_add_distrib, h0, h1, h2, h3]
  rw [h0b, oJT a b c d, oJT a b d c,
    jyX b c a d, jyX b d a c]
  ring
private theorem fMr {α : Type*} (p q a b c d : α) :
    Fin.cons p (Fin.cons q ![a, b, c, d]) = ![p, q, a, b, c, d] := by
  funext i
  fin_cases i <;> rfl
private theorem oJU {α : Type*} (p q a b : α) :
    Fin.cons p (Fin.cons q ![a, b]) = ![p, q, a, b] := by
  funext i
  fin_cases i <;> rfl
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem oJQ (D : aO g) (x : M)
    (a b c d : Qc (𝓡 n) x) :
    -2 * D.e4 x (D.curvature x a b d) c -
      D.aaC D.v9 2 x ![a, b, d, c] -
      D.aaC D.v9 2 x ![a, d, b, c] +
      D.aaC D.v9 2 x ![a, c, b, d] +
      D.aaC D.v9 2 x ![b, a, d, c] +
      D.aaC D.v9 2 x ![b, d, a, c] -
      D.aaC D.v9 2 x ![b, c, a, d] =
      D.agS D.wX x ![a, b, c, d] + D.aMV x a b c d := by
  classical
  let E := Qc (𝓡 n) x
  let e := g.orthonormalBasis x
  let R := D.jW x
  let K := D.curvature x
  let H := D.aaC D.v9 2 x
  let T := D.aaC D.wX 2 x
  let L := D.agS D.wX x ![a, b, c, d]
  let A (p q u v w z : E) := R (K p q u) v w z + R u (K p q v) w z +
    R u v (K p q w) z + R u v w (K p q z)
  let C := (∑ i, A a (e i) (e i) b c d) - ∑ i, A b (e i) (e i) a c d
  let F4 := H ![a, c, b, d] - H ![a, d, b, c] - H ![b, c, a, d] + H ![b, d, a, c]
  have lhX (p q u v w z : E) :
      T ![p, q, u, v, w, z] - T ![q, p, u, v, w, z] = -A p q u v w z := by
    have hc := d40 D
      (isSmoothCovariantTensor_riemannEvaluation D) x p q ![u, v, w, z]
    rw [fMr, fMr, Fin.sum_univ_four] at hc
    simpa [A, R, K, aO.wX, Function.update] using hc
  have jyY (p q c d : E) :
      (∑ i, T ![p, e i, e i, q, c, d]) - (∑ i, T ![e i, p, e i, q, c, d]) =
        -(∑ i, A p (e i) (e i) q c d) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact lhX p (e i) (e i) q c d
  have hdiv (p q c d : E) :
      (∑ i, T ![p, e i, e i, q, c, d]) = H ![p, c, q, d] - H ![p, d, q, c] := by
    have hd := uUe D x p q c d
    rw [jyZ D x p c d q,
      jyZ D x p d c q] at hd
    exact hd
  have uUf : L = ∑ i, T ![e i, e i, a, b, c, d] := by
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (D.aaC D.wX 2 x)
      (fMr (e i) (e i) a b c d)
  have jyW : (∑ i, T ![e i, e i, a, b, c, d]) -
      (∑ i, T ![e i, a, e i, b, c, d]) + (∑ i, T ![e i, b, e i, a, c, d]) = 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i hi
    have hb := oJV D x (e i) (e i) a b c d
    rw [oJW D x (e i) a b (e i) c d] at hb
    exact hb
  have bgJ : L = F4 + C := by
    have hca := jyY a b c d
    have hcb := jyY b a c d
    rw [hdiv] at hca hcb
    rw [← uUf] at jyW
    dsimp only [F4, C]
    linarith only [jyW, hca, hcb]
  have fMs : H ![a, b, d, c] - H ![b, a, d, c] =
      -(D.e4 x (K a b d) c + D.e4 x d (K a b c)) := by
    have hc := d40 D
      (isSmoothCovariantTensor_ricciEvaluation D) x a b ![d, c]
    rw [oJU, oJU, Fin.sum_univ_two] at hc
    simpa [K, aO.v9, Function.update] using hc
  have hcoeff (u v w : E) (i) : g.inner x (e i) (K u v w) = R u v (e i) w := by
    rw [g.symm]
    rfl
  have oJX (u v w z : E) :
      D.e4 x (K u v w) z = ∑ i, R u v (e i) w * D.e4 x (e i) z := by
    change (∑ j, R (K u v w) (e j) z (e j)) = _
    calc
      _ = ∑ j, ∑ i, R u v (e i) w * R (e i) (e j) z (e j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have he := oJS D x (K u v w) (e j) z (e j)
        change R (K u v w) (e j) z (e j) =
          ∑ i, g.inner x (e i) (K u v w) * R (e i) (e j) z (e j) at he
        rw [he]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcoeff]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.mul_sum]
        rfl
  have lhY : D.e4 x (K a b d) c =
      ∑ i, D.e4 x c (e i) * R a b (e i) d := by
    rw [oJX]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ricci_symm D x (e i) c]
    exact mul_comm _ _
  have lhZ : D.e4 x d (K a b c) =
      -(∑ i, D.e4 x d (e i) * R a b c (e i)) := by
    rw [ricci_symm D x d (K a b c), oJX, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ricci_symm D x (e i) d]
    have hs : R a b (e i) c = -R a b c (e i) :=
      ayW D x a b (e i) c
    rw [hs]
    ring
  have hC : C = (∑ i, (D.e4 x a (e i) * R (e i) b c d +
      D.e4 x b (e i) * R a (e i) c d)) -
      2 * (D.aua x a b c d - D.aua x a b d c -
        D.aua x a d b c + D.aua x a c b d) :=
    uUc D x a b c d
  have eOk : -C - D.e4 x (K a b d) c + D.e4 x d (K a b c) =
      D.aMV x a b c d := by
    rw [hC, lhY, lhZ]
    simp only [aO.aMV, Finset.sum_add_distrib]
    ring
  change -2 * D.e4 x (K a b d) c - H ![a, b, d, c] - H ![a, d, b, c] +
    H ![a, c, b, d] + H ![b, a, d, c] + H ![b, d, a, c] - H ![b, c, a, d] =
      L + D.aMV x a b c d
  dsimp only [F4] at bgJ
  linarith only [bgJ, fMs, eOk]
theorem oJt (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (u v w z : Qc (𝓡 n) x) :
    Qu (fun s ↦ (F.connection s).jW x u v w z)
      ((F.connection t).agS (F.connection t).wX x ![u, v, w, z] +
        (F.connection t).aMV x u v w z) t := by
  exact (oJJ F ht x u v w z).congr_deriv
    (oJQ (F.connection t) x u v w z)
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {M P N : Type u}
  [Qb M] [Qd lQ M] [Qe (𝓡 3) ∞ M]
  [Qb P] [Qd lQ P] [Qe (𝓡 3) ∞ P]
  [Qb N] [Qd lQ N] [Qe (𝓡 3) ∞ N]
theorem u2T
    (g : RiemannianMetric 3 M) (p : RiemannianMetric 3 P) (h : RiemannianMetric 3 N)
    (e : Qz M P) (he : Qj (𝓡 3) (𝓡 3) ∞ e)
    (d7 : ∀ x v w, p.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)
      (mfderiv (𝓡 3) (𝓡 3) e x w) = g.inner x v w)
    (f : Qz P N) {L : ℝ}
    (hbound : ∀ x y, h.edist (f x) (f y) ≤ ENNReal.ofReal L * p.edist x y)
    (x y : M) :
    h.edist ((f.comp e) x) ((f.comp e) y) ≤ ENNReal.ofReal L * g.edist x y := by
  exact (hbound (e x) (e y)).trans
    (mul_le_mul_right (g.cN9 p he
      (fun x v w => (d7 x v w).symm) x y) _)
end PoincareMT
end
section
set_option maxHeartbeats 800000
open Set
open scoped ContDiff NNReal
noncomputable section
namespace PoincareMT.bY.Frame
variable {P V : Type*}
  [Qf P] [Qp ℝ P] [FiniteDimensional ℝ P]
  [Qf V] [Qw ℝ V]
  [Qy V] [FiniteDimensional ℝ V]
noncomputable local instance ae6M :
    Qf (V →L[ℝ] V) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae6N :
    Qp ℝ (V →L[ℝ] V) := ContinuousLinearMap.toNormedSpace
noncomputable local instance transportEndoEndoNormedAddCommGroup :
    Qf ((V →L[ℝ] V) →L[ℝ] V →L[ℝ] V) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae6O :
    Qp ℝ ((V →L[ℝ] V) →L[ℝ] V →L[ℝ] V) :=
  ContinuousLinearMap.toNormedSpace
private def bXz (a b s : ℝ) : ℝ := a + (b - a) * (1 - Real.cos s) / 2
private theorem lGy {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    bXz a b s ∈ Icc a b := by
  have hc₁ := Real.neg_one_le_cos s
  have hc₂ := Real.cos_le_one s
  dsimp [bXz]
  constructor <;> nlinarith
private theorem wlg (a b s : ℝ) :
    Qu (bXz a b) ((b - a) * Real.sin s / 2) s := by
  have hd : Qu (fun r => a + (b - a) * (1 - Real.cos r) / 2)
      ((b - a) * (0 - -Real.sin s) / 2) s :=
    (((((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)).const_mul
      (b - a)).div_const 2).const_add a)
  convert hd using 1 <;> first | rfl | ring
private theorem wlh (a b : ℝ) : Qk ℝ ∞ (bXz a b) := by
  exact contDiff_const.add
    ((contDiff_const.mul (contDiff_const.sub Real.contDiff_cos)).div_const 2)
private def cJi (a b t : ℝ) : ℝ :=
  Real.arccos (1 - 2 * (t - a) / (b - a))
private theorem pgQ (a b : ℝ) : Qm (cJi a b) := by
  exact Real.continuous_arccos.comp
    (continuous_const.sub ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _))
private theorem iou (a b t : ℝ) :
    cJi a b t ∈ Ioo (-1) (Real.pi + 1) := by
  constructor <;> dsimp [cJi] <;>
    linarith [Real.arccos_nonneg (1 - 2 * (t - a) / (b - a)),
      Real.arccos_le_pi (1 - 2 * (t - a) / (b - a))]
private theorem jLG {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    bXz a b (cJi a b t) = t := by
  have hr₁ : -1 ≤ 1 - 2 * (t - a) / (b - a) := by
    have hdiv : 2 * (t - a) / (b - a) ≤ 2 :=
      (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith [ht.2])
    linarith
  have hr₂ : 1 - 2 * (t - a) / (b - a) ≤ 1 := by
    have := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (sub_nonneg.mpr ht.1)) (sub_nonneg.mpr hab.le)
    linarith
  dsimp [bXz, cJi]
  rw [Real.cos_arccos hr₁ hr₂]
  field_simp [ne_of_gt (sub_pos.mpr hab)]
  ring
private theorem wli (a b : ℝ) :
    Qh ℝ ∞ (cJi a b) (Ioo a b) := by
  intro t ht
  have hab : 0 < b - a := sub_pos.mpr (ht.1.trans ht.2)
  have h₁ : -1 < 1 - 2 * (t - a) / (b - a) := by
    have hdiv : 2 * (t - a) / (b - a) < 2 :=
      (div_lt_iff₀ hab).mpr (by linarith [ht.2])
    linarith
  have h₂ : 1 - 2 * (t - a) / (b - a) < 1 := by
    have hdiv := div_pos (mul_pos (by norm_num : (0 : ℝ) < 2)
      (sub_pos.mpr ht.1)) hab
    linarith
  have aWW : Qk ℝ ∞ (fun t : ℝ => 1 - 2 * (t - a) / (b - a)) :=
    contDiff_const.sub ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _)
  exact ((Real.contDiffAt_arccos (ne_of_gt h₁) (ne_of_lt h₂)).comp t
    aWW.contDiffAt).contDiffWithinAt
private theorem jLH
    {G : Type*} [Qf G] [Qp ℝ G] [Qy G]
    (A : P → ℝ → G →L[ℝ] G) {a b : ℝ} (hab : a ≤ b)
    {U : Set P} (hU : IsOpen U)
    (hA : Qh ℝ ∞ (Function.uncurry A) (U ×ˢ Icc a b))
    (Φ : P → ℝ → G) (oC : Qh ℝ ∞ (fun p => Φ p a) U)
    (adR : ∀ p ∈ U, ∀ t ∈ Icc a b,
      Qv (Φ p) (A p t (Φ p t)) (Icc a b) t) :
    Qh ℝ ∞
      (fun q : P × ℝ => Φ q.1 (bXz a b q.2))
      (U ×ˢ Ioo (-1) (Real.pi + 1)) := by
  let : Qf (G →L[ℝ] G) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qp ℝ (G →L[ℝ] G) := ContinuousLinearMap.toNormedSpace
  let B : P → ℝ → G →L[ℝ] G := fun p s =>
    ((b - a) * Real.sin s / 2) • A p (bXz a b s)
  let Ψ := Poincare.ODE.aOT.ayJ B (-1) (Real.pi + 1) 0
    (fun p => Φ p a)
  have hzero : (0 : ℝ) ∈ Ioo (-1) (Real.pi + 1) := by
    constructor <;> linarith [Real.pi_pos]
  have harg : Qk ℝ ∞ (fun q : P × ℝ => (q.1, bXz a b q.2)) :=
    contDiff_fst.prodMk ((wlh a b).comp contDiff_snd)
  have hcoeff : Qh ℝ ∞ (fun q : P × ℝ => A q.1 (bXz a b q.2))
      (U ×ˢ Ioo (-1) (Real.pi + 1)) :=
    hA.comp harg.contDiffOn (fun q hq => ⟨hq.1, lGy hab q.2⟩)
  have hB : Qh ℝ ∞ (Function.uncurry B)
      (U ×ˢ Ioo (-1) (Real.pi + 1)) :=
    ((contDiffOn_const.mul (Real.contDiff_sin.comp contDiff_snd).contDiffOn).div_const 2).smul
      hcoeff
  have hΨ : Qh ℝ ∞ (Function.uncurry Ψ)
      (U ×ˢ Ioo (-1) (Real.pi + 1)) :=
    Poincare.ODE.aOT.kVX hzero hU hB oC
  apply hΨ.congr
  intro q hq
  have hBc : Qo (B q.1) (Ioo (-1) (Real.pi + 1)) := by
    change Qo (Function.uncurry B ∘ (fun s : ℝ => (q.1, s))) _
    exact hB.continuousOn.comp
      ((continuous_const.prodMk continuous_id).continuousOn)
      (fun _ hs => ⟨hq.1, hs⟩)
  have hΦ : ∀ s ∈ Ioo (-1) (Real.pi + 1),
      Qu (fun r => Φ q.1 (bXz a b r))
        (B q.1 s (Φ q.1 (bXz a b s))) s := by
    intro s _
    change Qu (fun r => Φ q.1 (bXz a b r))
      (((b - a) * Real.sin s / 2) •
        (A q.1 (bXz a b s) (Φ q.1 (bXz a b s)))) s
    exact (adR q.1 hq.1 _ (lGy hab s)).scomp_hasDerivAt s
        (wlg a b s) (lGy hab)
  have heq := Poincare.ODE.aOT.fa9 hzero hBc hΦ
    (fun s hs => Poincare.ODE.aOT.eK0
      hzero hB.continuousOn hq.1 hs)
    (by
      change Φ q.1 (bXz a b 0) = Ψ q.1 0
      rw [show bXz a b 0 = a by simp [bXz]]
      exact (Poincare.ODE.aOT.epp B (-1) (Real.pi + 1) 0
          (fun p => Φ p a) q.1).symm)
  exact heq hq.2
theorem pgO
    {G : Type*} [Qf G] [Qp ℝ G] [Qy G]
    (A : P → ℝ → G →L[ℝ] G) {a b : ℝ} (hab : a ≤ b)
    {U : Set P} (hU : IsOpen U)
    (hA : Qh ℝ ∞ (Function.uncurry A) (U ×ˢ Icc a b))
    (Φ : P → ℝ → G) (oC : Qh ℝ ∞ (fun p => Φ p a) U)
    (adR : ∀ p ∈ U, ∀ t ∈ Icc a b,
      Qv (Φ p) (A p t (Φ p t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Qh ℝ ∞ (fun p => Φ p t) U := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · have hta : t = a := by obtain ⟨ht₁, ht₂⟩ := ht; linarith
    simpa only [hta] using oC
  let s := cJi a b t
  have hs : s ∈ Ioo (-1) (Real.pi + 1) := iou a b t
  have lB : bXz a b s = t := jLG hlt ht
  have harg : Qh ℝ ∞ (fun p : P => (p, s)) U :=
    contDiffOn_id.prodMk contDiffOn_const
  have hh : Qh ℝ ∞
      (fun p => Φ p (bXz a b s)) U :=
    (jLH A hab hU hA Φ oC adR).comp
      harg (fun _ hp => ⟨hp, hs⟩)
  simpa only [lB] using hh
theorem lGx
    {G : Type*} [Qf G] [Qp ℝ G] [Qy G]
    (A : P → ℝ → G →L[ℝ] G) {a b : ℝ} (hab : a ≤ b)
    {U : Set P} (hU : IsOpen U)
    (hA : Qh ℝ ∞ (Function.uncurry A) (U ×ˢ Icc a b))
    (Φ : P → ℝ → G) (oC : Qh ℝ ∞ (fun p => Φ p a) U)
    (adR : ∀ p ∈ U, ∀ t ∈ Icc a b,
      Qv (Φ p) (A p t (Φ p t)) (Icc a b) t) :
    Qo (Function.uncurry Φ) (U ×ˢ Icc a b) := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · have h0 : Qo (fun q : P × ℝ => Φ q.1 a) (U ×ˢ Icc a b) :=
      oC.continuousOn.comp continuousOn_fst (fun q hq => hq.1)
    apply h0.congr
    intro q hq
    have ht : q.2 = a := by obtain ⟨ht₁, ht₂⟩ := hq.2; linarith
    simp only [Function.uncurry, ht]
  have harg : Qm (fun q : P × ℝ => (q.1, cJi a b q.2)) :=
    continuous_fst.prodMk ((pgQ a b).comp continuous_snd)
  have hc : Qo
      (fun q : P × ℝ => Φ q.1 (bXz a b (cJi a b q.2)))
      (U ×ˢ Icc a b) :=
    (jLH A hab hU hA Φ oC adR).continuousOn.comp
      harg.continuousOn (fun q hq => ⟨hq.1, iou a b q.2⟩)
  exact hc.congr (fun q hq => by
    change Φ q.1 q.2 = Φ q.1 (bXz a b (cJi a b q.2))
    rw [jLG hlt hq.2])
theorem wlj
    {G : Type*} [Qf G] [Qp ℝ G] [Qy G]
    (A : P → ℝ → G →L[ℝ] G) {a b : ℝ} (hab : a ≤ b)
    {U : Set P} (hU : IsOpen U)
    (hA : Qh ℝ ∞ (Function.uncurry A) (U ×ˢ Icc a b))
    (Φ : P → ℝ → G) (oC : Qh ℝ ∞ (fun p => Φ p a) U)
    (adR : ∀ p ∈ U, ∀ t ∈ Icc a b,
      Qv (Φ p) (A p t (Φ p t)) (Icc a b) t) :
    Qo (fun q : P × ℝ => fderiv ℝ (fun p => Φ p q.2) q.1) (U ×ˢ Icc a b) := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · have h0 : Qo (fun q : P × ℝ => fderiv ℝ (fun p => Φ p a) q.1)
        (U ×ˢ Icc a b) :=
      (oC.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn.comp
        continuousOn_fst (fun q hq => hq.1)
    apply h0.congr
    intro q hq
    have ht : q.2 = a := by obtain ⟨ht₁, ht₂⟩ := hq.2; linarith
    change fderiv ℝ (fun p => Φ p q.2) q.1 = fderiv ℝ (fun p => Φ p a) q.1
    rw [ht]
  let Ψ : P × ℝ → G := fun q => Φ q.1 (bXz a b q.2)
  have hΨ : Qh ℝ ∞ Ψ (U ×ˢ Ioo (-1) (Real.pi + 1)) :=
    jLH A hab hU hA Φ oC adR
  have hopen : IsOpen (U ×ˢ Ioo (-1) (Real.pi + 1)) := hU.prod isOpen_Ioo
  have hD : Qo
      (fun q => (fderiv ℝ Ψ q).comp (ContinuousLinearMap.inl ℝ P ℝ))
      (U ×ˢ Ioo (-1) (Real.pi + 1)) :=
    (hΨ.fderiv_of_isOpen hopen (m := 0) (by simp)).continuousOn.clm_comp
      continuousOn_const
  have harg : Qm (fun q : P × ℝ => (q.1, cJi a b q.2)) :=
    continuous_fst.prodMk ((pgQ a b).comp continuous_snd)
  apply (hD.comp harg.continuousOn
    (fun q hq => ⟨hq.1, iou a b q.2⟩)).congr
  intro q hq
  have hpt : (q.1, cJi a b q.2) ∈ U ×ˢ Ioo (-1) (Real.pi + 1) :=
    ⟨hq.1, iou a b q.2⟩
  have hd := ((hΨ _ hpt).contDiffAt (hopen.mem_nhds hpt)).differentiableAt
    (by simp)
  have hc := hd.hasFDerivAt.comp q.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 (cJi a b q.2))
  have heq : Ψ ∘ (fun p : P => (p, cJi a b q.2)) = fun p => Φ p q.2 := by
    funext p
    change Φ p (bXz a b (cJi a b q.2)) = Φ p q.2
    rw [jLG hlt hq.2]
  rw [heq] at hc
  exact hc.fderiv
theorem wlk
    {G : Type*} [Qf G] [Qp ℝ G] [Qy G]
    (A : P → ℝ → G →L[ℝ] G) {a b : ℝ} (hab : a ≤ b)
    {U : Set P} (hU : IsOpen U)
    (hA : Qh ℝ ∞ (Function.uncurry A) (U ×ˢ Icc a b))
    (Φ : P → ℝ → G) (oC : Qh ℝ ∞ (fun p => Φ p a) U)
    (adR : ∀ p ∈ U, ∀ t ∈ Icc a b,
      Qv (Φ p) (A p t (Φ p t)) (Icc a b) t) :
    Qh ℝ ∞ (Function.uncurry Φ) (U ×ˢ Ioo a b) := by
  have harg : Qh ℝ ∞
      (fun q : P × ℝ => (q.1, cJi a b q.2)) (U ×ˢ Ioo a b) :=
    contDiffOn_fst.prodMk ((wli a b).comp contDiffOn_snd
      (fun _ hq => hq.2))
  have hc : Qh ℝ ∞
      (fun q : P × ℝ => Φ q.1 (bXz a b (cJi a b q.2)))
      (U ×ˢ Ioo a b) :=
    (jLH A hab hU hA Φ oC adR).comp harg
      (fun q hq => ⟨hq.1, iou a b q.2⟩)
  apply hc.congr
  intro q hq
  change Φ q.1 q.2 = Φ q.1 (bXz a b (cJi a b q.2))
  rw [jLG (hq.2.1.trans hq.2.2) ⟨hq.2.1.le, hq.2.2.le⟩]
omit [FiniteDimensional ℝ P] in
theorem pgN
    {G : Type*} [Qf G] [Qp ℝ G]
    {a b : ℝ} (hab : a < b) {U : Set P} (hU : IsOpen U)
    {f : P × ℝ → G} (hf : Qh ℝ ∞ f (U ×ˢ Icc a b)) :
    Qh ℝ ∞ (fun q : P × ℝ => fderiv ℝ (fun p => f (p, q.2)) q.1)
      (U ×ˢ Icc a b) := by
  have hud : UniqueDiffOn ℝ (U ×ˢ Icc a b) := hU.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)
  have hD : Qh ℝ ∞
      (fun q => (fderivWithin ℝ f (U ×ˢ Icc a b) q).comp (ContinuousLinearMap.inl ℝ P ℝ))
      (U ×ˢ Icc a b) :=
    (hf.fderivWithin hud (m := ∞) (by simp)).clm_comp contDiffOn_const
  apply hD.congr
  intro q hq
  have hprod := (hf.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have hp := hprod.comp q.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2).hasFDerivWithinAt
    (fun p hp => (show (p, q.2) ∈ U ×ˢ Icc a b from ⟨hp, hq.2⟩))
  exact (hp.hasFDerivAt (hU.mem_nhds hq.1)).fderiv
end PoincareMT.bY.Frame
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
structure asF {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : ℝ → RiemannianMetric n M) (I : mO) where
  product : aYX g I
  cover : b08 product.e9 product.oZ
  aIM : arj product.e9 product.slices
  equation_iff : ∀ c : a82 g,
    a0G aIM ↔ eOK g c I
  u4y : a0G aIM →
    Nonempty (aZN aIM product.amx product.aGg)
structure aaM (n : ℕ) : Prop where
  a1E : ∀ (X : Type u) [Qb X] (time : X → ℝ)
    (I : mO) (F : ald n X time I)
    (S : ∀ t : ℝ, aFQ F t) (T : a83)
    (_cover : b08 F T),
    Nonempty (arj F S) ∧
      ∀ D : arj F S, dnn D
  gauges : ∀ (X : Type u) [Qb X] (time : X → ℝ)
    (I : mO) (F : ald n X time I)
    (S : ∀ t : ℝ, aFQ F t) (T : a83)
    (_cover : b08 F T) (D : arj F S),
    aR5.{u, u} D T
  bjb : ∀ (X : Type u) [Qb X] (time : X → ℝ)
    (I : mO) (F : ald n X time I)
    (S : ∀ t : ℝ, aFQ F t) (T : a83)
    (_cover : b08 F T) (D : arj F S),
    aR5.{u, 0} D T
  u4A : ∀ (X : Type u) [Qb X] (time : X → ℝ)
    (I : mO) (F : ald n X time I)
    (S : ∀ t : ℝ, aFQ F t) (T : a83)
    (cover : b08 F T) (D : arj F S),
    a0G D ↔
      ∀ b, ∀ c : a82 (cover.metric b).metric,
        eOK (cover.metric b).metric c (cover.interval b)
  dno : ∀ (M : Type u) [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [T2Space M] [SecondCountableTopology M] [Nonempty M]
    (g : ℝ → RiemannianMetric n M) (I : mO),
    RiemannianMetric.ahF g I.domain →
      Nonempty (asF g I)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
open scoped Manifold ContDiff Bundle Topology
open Set Filter Bundle
universe u v
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {S : ∀ s : ℝ, aFQ F s}
  {T : ayA K} {C : Type v} [Qb C]
  [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
  {e : aFv F T C}
private theorem u4O
    (e : aFv F T C) (t : T.Point) (x : C) :
    (show ℝ from mfderiv (gI n) 𝓘(ℝ) F.rW
      (e.tol9 (t, x)) (clX e t x)) = 1 := by
  let : Qd (ModelProd (EuclideanHalfSpace 1)
      (Qa ℝ (Fin n))) F.Point := F.chartedSpace
  let : Qe (gI n) ∞ F.Point := F.isManifold
  have hd := lkE e (f := F.rW) t x
    (F.bdJ.mdifferentiableAt (by simp))
  have heq (s : ℝ) (hs : s ∈ K.domain) :
      s = F.rW (e.tol9 (T.aD4 s, x)) := by
    rw [e.asE, T.cgb hs]
  have h := hd.congr heq (heq t.val t.property)
  exact (gxf K t).eq_deriv K.domain h
    (hasDerivWithinAt_id t.val K.domain)
private theorem u4P
    (D : arj F S) (G : aX3 e)
    (c : a82 G.metric)
    (V W : as6 F) (O : Set F.Point) (hO : IsOpen O)
    (hV : aBV F V O)
    (hW : aBV F W O)
    (t : T.Point) (x : C) (hp : e.tol9 (t, x) ∈ O) :
    Qv
      (fun s => (G.metric s).inner x
        (aQw G V t x) (aQw G W t x))
      (byf F (e.tol9 (t, x))
        (V (e.tol9 (t, x))) (W (e.tol9 (t, x))) -
        esM (G.metric t.val) (c t.val) (aRh G t) x
          (aQw G V t x) (aQw G W t x))
      K.domain t.val := by
  let : Qd (ModelProd (EuclideanHalfSpace 1)
      (Qa ℝ (Fin n))) F.Point := F.chartedSpace
  let : Qe (gI n) ∞ F.Point := F.isManifold
  have hVd := (hV.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)
  have hWd := (hW.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)
  have hpair := (F.q8.contMDiff _).mdifferentiableAt (by simp)
    |>.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : F.Point => ℝ) hVd hWd
  rw [mdifferentiableAt_totalSpace] at hpair
  have aT8 : Qr (gI n) 𝓘(ℝ)
      (fun q => F.q8.inner q (V q) (W q)) (e.tol9 (t, x)) := hpair.2
  have grs := lkE e t x aT8
  have hunique := gxf K t
  have ha := oNU e G V O hO hV t x hp
  have hb := oNU e G W O hO hW t x hp
  have hprod := u4Q G.smooth t.property hunique x ha hb
  have heq (s : ℝ) (hs : s ∈ K.domain) :
      (G.metric s).inner x (aQw G V (T.aD4 s) x)
        (aQw G W (T.aD4 s) x) =
      F.q8.inner (e.tol9 (T.aD4 s, x))
        (V (e.tol9 (T.aD4 s, x)))
        (W (e.tol9 (T.aD4 s, x))) := by
    have hm := G.ahN (T.aD4 s) x
      (aQw G V (T.aD4 s) x)
      (aQw G W (T.aD4 s) x)
    rw [T.cgb hs] at hm
    simpa only [aQw, ContinuousLinearEquiv.apply_symm_apply] using hm
  have u4R := grs.congr heq (heq t.val t.property)
  have heval := hunique.eq_deriv K.domain u4R hprod
  simp only [T.eOO] at heval
  have aDz := jAC D hVd hWd
    (clX e t x)
  rw [u4O e t x, one_mul] at aDz
  have aeF := jAx D e G c
  have lkF := aeF.fNm V O hO hV t x hp 1 0
  have eOP := aeF.fNm W O hO hW t x hp 1 0
  simp only [one_smul, map_zero, add_zero] at lkF eOP
  change aYW D V (e.tol9 (t, x))
    (clX e t x) = _ at lkF
  change aYW D W (e.tol9 (t, x))
    (clX e t x) = _ at eOP
  rw [lkF, eOP] at aDz
  have bWd : V (e.tol9 (t, x)) =
      G.abS t x (aQw G V t x) := by
    simp only [aQw, ContinuousLinearEquiv.apply_symm_apply]
  have dnq : W (e.tol9 (t, x)) =
      G.abS t x (aQw G W t x) := by
    simp only [aQw, ContinuousLinearEquiv.apply_symm_apply]
  rw [dnq, ← G.ahN, bWd, ← G.ahN] at aDz
  rw [← bWd, ← dnq] at aDz
  simp only [map_sub, sub_apply] at aDz
  have hs := G.smooth.dQ6 t.property x
    (aQw G V t x) (aQw G W t x)
  have hd := (hs.differentiableWithinAt (by simp)).hasDerivWithinAt
  apply hd.congr_deriv
  unfold esM
  linarith
theorem u4c
    (D : arj F S) (G : aX3 e)
    (c : a82 G.metric)
    (t : T.Point) (x : C) (u v : Qc (𝓡 n) x) :
    Qv (fun s => (G.metric s).inner x u v)
      (byf F (e.tol9 (t, x))
        (G.abS t x u) (G.abS t x v) -
          esM (G.metric t.val) (c t.val)
            (aRh G t) x u v) K.domain t.val := by
  let : Qd (ModelProd (EuclideanHalfSpace 1)
      (Qa ℝ (Fin n))) F.Point := F.chartedSpace
  let : Qe (gI n) ∞ F.Point := F.isManifold
  let V := FiberBundle.extend (Qa ℝ (Fin n)) (G.abS t x u)
  let W := FiberBundle.extend (Qa ℝ (Fin n)) (G.abS t x v)
  obtain ⟨U, hU, hV⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞)
    (gI n) (Qa ℝ (Fin n)) (G.abS t x u)
  obtain ⟨U', hU', hW⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞)
    (gI n) (Qa ℝ (Fin n)) (G.abS t x v)
  obtain ⟨O, b0w, hO, hp⟩ := mem_nhds_iff.mp (inter_mem hU hU')
  have hd := u4P D G c V W O hO
    (hV.mono fun _ h => (b0w h).1) (hW.mono fun _ h => (b0w h).2) t x hp
  simpa only [V, W, aQw, FiberBundle.extend_apply_self,
    ContinuousLinearEquiv.symm_apply_apply] using hd
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology intervalIntegral
universe u
namespace PoincareMT
structure gxp
    (M : Type u) [Qb M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [T3Space M]
    [SecondCountableTopology M] [Ql M] [Qs M]
    (T : ℝ) (F : bY 3 M (Set.Icc 0 T))
    (omega T₀ : ℝ) where
  T_pos : 0 < T
  lkT : T ≤ T₀
  omega_pos : 0 < omega
  jAL : 0 < T₀
  jAO : ∀ q : M,
    |(F.connection 0).iQ q| ≤ 1
  jAP : ∀ q : M,
    ENNReal.ofReal omega ≤
      m7 (F.metric 0) ((F.metric 0).ball q 1)
  t₀ : ℝ
  fNC : t₀ ∈ Set.Icc 0 T
  lkS : 0 ≤ t₀
  fNB : t₀ ≤ T
  p : M
  r : ℝ
  radius_pos : 0 < r
  jAN : r ^ 2 ≤ t₀
  cRl : Set.Icc (t₀ - r ^ 2) t₀ ⊆ Set.Icc 0 T
  apC : ∀ s ∈ Set.Icc (t₀ - r ^ 2) t₀,
    ∀ q ∈ (F.metric t₀).ball p r,
      |(F.connection s).iQ q| ≤ r⁻¹ ^ 2
def jAQ
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [T3Space M]
    [SecondCountableTopology M] [Ql M] [Qs M]
    {T : ℝ} {F : bY 3 M (Set.Icc 0 T)} {omega T₀ : ℝ}
    (D : gxp M T F omega T₀) (κ : ℝ) : Prop :=
  ENNReal.ofReal (κ * D.r ^ 3) ≤
    m7 (F.metric D.t₀)
      ((F.metric D.t₀).ball D.p D.r)
structure u5Y (omega T₀ : ℝ) where
  omega_pos : 0 < omega
  jAL : 0 < T₀
  kappa : ℝ
  aqS : 0 < kappa
  estimate : ∀ (M : Type u) [Qb M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [T3Space M]
    [SecondCountableTopology M] [Ql M] [Qs M]
    [CompactSpace M]
    (T : ℝ) (F : bY 3 M (Set.Icc 0 T)),
    (D : gxp M T F omega T₀) →
      jAQ D kappa
def oN8 : Prop :=
  ∀ (omega T₀ : ℝ), 0 < omega → 0 < T₀ →
    Nonempty (u5Y.{u} omega T₀)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.Generalized.asS
theorem oOI
    {n : ℕ} {X : Type u} [Qb X]
    {time : X → ℝ} {I K : mO}
    (G : wN n X time I)
    (D : ayA K)
    {C : Type v} [Qb C]
    [Qd (Qa ℝ (Fin n)) C]
    [Qe (𝓡 n) ∞ C]
    (e : auf G.e9 D C)
    (g : aPa e)
    {J : Set ℝ} {gamma : ℝ → G.Point}
    (kN : Qt 𝓘(ℝ) (gI n) ∞ gamma J)
    (L : ℝ → D.Point × C)
    (hL : ∀ s ∈ J, e.tol9 (L s) = gamma s) :
    Qt 𝓘(ℝ) (𝓡 n) ∞ (fun s => (L s).2) J := by
  intro s hs
  obtain ⟨O, hO, hpO, k, hk, aMW⟩ :=
    u6E G D e g (L s)
  rw [hL s hs] at hpO
  have hcomp := ((hk _ hpO).contMDiffAt (hO.mem_nhds hpO)).comp_contMDiffWithinAt s
    (kN s hs)
  apply hcomp.congr_of_eventuallyEq_of_mem _ hs
  have hn : ∀ᶠ t in 𝓝[J] s, gamma t ∈ O :=
    (kN s hs).continuousWithinAt (hO.mem_nhds hpO)
  filter_upwards [hn, self_mem_nhdsWithin] with t htO htJ
  change (L t).2 = k (gamma t)
  rw [← hL t htJ]
  exact (aMW (L t) (by rwa [hL t htJ])).symm
theorem oOK
    {n : ℕ} {X : Type u} [Qb X]
    {time : X → ℝ} {I K : mO}
    (G : wN n X time I)
    (D : ayA K)
    {C : Type v} [Qb C]
    [Qd (Qa ℝ (Fin n)) C]
    [Qe (𝓡 n) ∞ C]
    (e : auf G.e9 D C)
    (g : aPa e)
    {J : Set ℝ} {gamma : ℝ → G.Point}
    (kN : Qt 𝓘(ℝ) (gI n) ∞ gamma J)
    (L : ℝ → D.Point × C)
    (hL : ∀ s ∈ J, e.tol9 (L s) = gamma s) :
    Qt 𝓘(ℝ) (gI n) ∞ L J := by
  have htime : Qt 𝓘(ℝ) 𝓘(ℝ) ∞
      (G.e9.rW ∘ gamma) J :=
    (show ContMDiff (gI n) 𝓘(ℝ) ∞ G.e9.rW from
      G.e9.bdJ).comp_contMDiffOn kN
  have hvalid : MapsTo (G.e9.rW ∘ gamma) J K.domain := by
    intro s hs
    change G.e9.rW (gamma s) ∈ K.domain
    rw [← hL s hs, e.asE]
    exact (L s).1.property
  have fO := D.dBt.comp htime hvalid
  have ag1 := oOI G D e g kN L hL
  apply (fO.prodMk ag1).congr
  intro s hs
  have hval : D.aD4 (G.e9.rW (gamma s)) = (L s).1 := by
    rw [← hL s hs, e.asE, D.eOO]
  change L s = (D.aD4 (G.e9.rW (gamma s)), (L s).2)
  rw [hval]
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem u6A
    {γ : ℝ → G.Point} {J : Set ℝ} {Y : ∀ s, G.Horizontal (γ s)}
    (E : ahK G γ J Y) (hγ : Qo γ J) :
    Qo (fun s => G.e9.q8.inner (γ s) (Y s) (Y s)) J := by
  obtain ⟨U, _hU, r7, aox⟩ := E.aoa
  let f : ℝ × G.Point → ℝ := fun z =>
    G.e9.q8.inner z.2 (E.extension z.1 z.2) (E.extension z.1 z.2)
  have hf : Qt ((𝓘(ℝ, ℝ)).prod (gI n)) 𝓘(ℝ) ∞ f U := by
    intro z hz
    have d7 := (G.e9.q8.contMDiff z.2).comp_contMDiffWithinAt
      z (contMDiffWithinAt_snd (I := 𝓘(ℝ, ℝ)) (J := gI n) (s := U))
    exact (contMDiffWithinAt_totalSpace.mp
      (d7.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : G.Point => ℝ)
        (aox z hz) (aox z hz))).2
  have hcomp := hf.continuousOn.comp (continuousOn_id.prodMk hγ) r7
  exact hcomp.congr fun s hs => by
    simp only [Function.comp_apply, id_eq, f, E.agrees s hs]
theorem u6C
    (D : fgt G.wC)
    {γ : ℝ → G.Point} {J : Set ℝ} {Y : ∀ s, G.Horizontal (γ s)}
    (E : ahK G γ J Y) {s : ℝ} (hs : s ∈ interior J)
    (hγ : Qr 𝓘(ℝ, ℝ) (gI n) γ s) :
    Qu (fun r => G.e9.q8.inner (γ r) (Y r) (Y r))
      (2 * G.e9.q8.inner (γ s)
          (as7 G γ J Y E s) (Y s) +
        (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW (γ s)
          (mfderiv 𝓘(ℝ, ℝ) (gI n) γ s 1)) *
          byf G.e9 (γ s) (Y s) (Y s)) s := by
  have hsJ : s ∈ J := interior_subset hs
  have hJ : J ∈ 𝓝 s := mem_interior_iff_mem_nhds.mp hs
  obtain ⟨U, hU, r7, aox⟩ := E.aoa
  let f : ℝ × G.Point → ℝ := fun z =>
    G.e9.q8.inner z.2 (E.extension z.1 z.2) (E.extension z.1 z.2)
  have hf : Jb ((𝓘(ℝ, ℝ)).prod (gI n)) 𝓘(ℝ) ∞ f (s, γ s) := by
    have he := (aox (s, γ s) (r7 s hsJ)).contMDiffAt
      (hU.mem_nhds (r7 s hsJ))
    have d7 := (G.e9.q8.contMDiff (γ s)).comp
      (s, γ s) (contMDiffAt_snd (I := 𝓘(ℝ, ℝ)) (J := gI n))
    exact (contMDiffAt_totalSpace.mp
      (d7.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : G.Point => ℝ) he he)).2
  obtain ⟨d, hd⟩ := E.b5X s hsJ
  have u7 : Qu (fun r => f (r, γ s))
      (2 * G.e9.q8.inner (γ s) d (Y s)) s ∧
      deriv (fun r => E.extension r (γ s)) s = d := by
    let g := G.e9.q8.toRiemannianMetric
    let : Qf (G.Horizontal (γ s)) :=
      (g.toCore (γ s)).toNormedAddCommGroupOfTopology
        (g.continuousAt (γ s)) (g.isVonNBounded (γ s))
    let : Qp ℝ (G.Horizontal (γ s)) :=
      (g.toCore (γ s)).toNormedSpaceOfTopology
        (g.continuousAt (γ s)) (g.isVonNBounded (γ s))
    refine ⟨?_, hd.deriv⟩
    have hp := ContinuousLinearMap.hasDerivAt_of_bilinear
      (B := G.e9.q8.inner (γ s))
      (u := fun r => E.extension r (γ s)) (v := fun r => E.extension r (γ s))
      (u' := d) (v' := d) (x := s) (fun _ => hd) (fun _ => hd)
    have hp' : Qu (fun r => f (r, γ s))
        (G.e9.q8.inner (γ s) (Y s) d +
          G.e9.q8.inner (γ s) d (Y s)) s := by
      simpa only [f, E.agrees s hsJ] using hp
    rw [G.e9.q8.symm (γ s) (Y s) d] at hp'
    convert hp' using 1
    ring
  obtain ⟨u7, aSG⟩ := u7
  have hDf : Qr ((𝓘(ℝ, ℝ)).prod (gI n))
      𝓘(ℝ, ℝ) f (s, γ s) := hf.mdifferentiableAt (by simp)
  have hmap := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) s).prodMk hγ.hasMFDerivAt
  have hcomp := (hDf.hasMFDerivAt.comp s hmap).hasFDerivAt.hasDerivAt
  have hsplit := mfderiv_prod_eq_add_apply
    (I := 𝓘(ℝ, ℝ)) (I' := gI n) (I'' := 𝓘(ℝ, ℝ))
    (v := (1, mfderiv 𝓘(ℝ, ℝ) (gI n) γ s 1)) hDf
  have hscalar : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => f (r, γ s)) s 1 =
      2 * G.e9.q8.inner (γ s) d (Y s) := by
    exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1)
      (mfderiv_eq_fderiv (f := fun r => f (r, γ s)) (x := s))).trans u7.deriv
  have ajC : Qu (fun r => f (r, γ r))
      (2 * G.e9.q8.inner (γ s) d (Y s) +
        mvfderiv (gI n) (fun p => f (s, p)) (γ s)
          (mfderiv 𝓘(ℝ, ℝ) (gI n) γ s 1)) s := by
    have hvalue := hsplit.trans (congrArg (· +
      mvfderiv (gI n) (fun p => f (s, p)) (γ s)
        (mfderiv 𝓘(ℝ, ℝ) (gI n) γ s 1)) hscalar)
    convert! hcomp using 1
    exact hvalue.symm
  have ag1 := D.oOJ E.domain E.aHN (E.extension s) (E.extension s)
    (E.wA_smooth s) (E.wA_smooth s) (γ s) (E.arY s hsJ)
    (mfderiv 𝓘(ℝ, ℝ) (gI n) γ s 1)
  rw [D.llb E.domain E.aHN (E.extension s) (E.wA_smooth s)
    (γ s) (E.arY s hsJ), E.agrees s hsJ] at ag1
  rw [G.e9.q8.symm (γ s) (Y s)] at ag1
  have hD : Qu (fun r => f (r, γ r))
      (2 * G.e9.q8.inner (γ s)
          (as7 G γ J Y E s) (Y s) +
        (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW (γ s)
          (mfderiv 𝓘(ℝ, ℝ) (gI n) γ s 1)) *
          byf G.e9 (γ s) (Y s) (Y s)) s := by
    convert ajC using 1
    dsimp only [as7]
    rw [mfderivWithin_of_mem_nhds hJ, aSG, map_add, add_apply]
    change _ = 2 * G.e9.q8.inner (γ s) d (Y s) +
      mvfderiv (gI n)
        (fun p => G.e9.q8.inner p (E.extension s p) (E.extension s p))
        (γ s) (mfderiv 𝓘(ℝ, ℝ) (gI n) γ s 1)
    linarith only [ag1]
  apply hD.congr_of_eventuallyEq
  filter_upwards [hJ] with r hr
  simp only [f, E.agrees r hr]
theorem u6B
    (D : fgt G.wC)
    {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
    (R : agU G p)
    (E : ahK G R.curve (nU τ₁ τ₂)
      R.zP) {s : ℝ}
    (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (aCz : aCy G R E s (R.zP s) = 0) :
    Qu (fun r => G.e9.q8.inner (R.curve r)
      (R.zP r) (R.zP r))
      (4 * s ^ 2 * aKR G (R.curve s)
          (R.zP s).val -
        4 * s * arB G.wC (R.curve s)
          (R.zP s) (R.zP s)) s := by
  have hsJ : s ∈ interior (nU τ₁ τ₂) := by
    simpa only [nU, interior_Icc] using hs
  have hJ : nU τ₁ τ₂ ∈ 𝓝 s := mem_interior_iff_mem_nhds.mp hsJ
  have hR : Qr 𝓘(ℝ, ℝ) (gI n) R.curve s :=
    (R.smooth.contMDiffAt (mem_of_superset hJ R.adn)).mdifferentiableAt (by simp)
  have hD := u6C D E hsJ hR
  have aev := R.a5B s (interior_subset hsJ)
  rw [mfderivWithin_of_mem_nhds hJ] at aev
  have aPC : mfderiv (gI n) 𝓘(ℝ) G.e9.rW (R.curve s)
      (R.zP s).val = 0 := (R.zP s).property
  have htime : (show ℝ from
      mfderiv (gI n) 𝓘(ℝ) G.e9.rW (R.curve s)
        (mfderiv 𝓘(ℝ, ℝ) (gI n) R.curve s 1)) = -(2 * s) := by
    erw [aev, map_add, map_smul, G.e9.ajt_normalized, aPC]
    simp only [smul_eq_mul, mul_one, add_zero]
  rw [htime, G.d7S] at hD
  dsimp only [aCy, cAy] at aCz
  convert hD using 1
  nlinarith only [aCz]
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.Generalized.asS
theorem u41 {n : ℕ} {X : Type u} [Qb X]
    {time : X → ℝ} {I : mO}
    (G : wN n X time I) (Omega : Set G.Point)
    (auO l₀ V r₀ : ℝ) (U : bvJ.{u} n auO l₀ V) :
    oN4 G Omega auO l₀ V r₀ U.kappa U := by
  intro provider
  refine ⟨rfl, ?_⟩
  intro p hp r hr hr₀ x hx K C _ _ _ _ _ B
  obtain ⟨E, ⟨D⟩⟩ := provider.provide p hp r hr hr₀ x hx K C B
  exact U.estimate X time I G (G.e9.rW p) x E r K C B D
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators intervalIntegral
universe u
namespace PoincareMT
structure fM2 (n : ℕ) : Prop where
  uniform : fNu.{u} n
  u40 :
    ∀ (X : Type u) [Qb X] (time : X → ℝ)
      (I : mO)
      (G : wN n X time I)
      (Omega : Set G.Point)
      (auO l₀ V r₀ : ℝ)
      (U : bvJ.{u} n auO l₀ V),
      oN4 G Omega auO l₀ V r₀ U.kappa U
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem lwX (E : acB G T x) :
    fPL G E ⊆ E.domain := by
  rintro z ⟨τ, H, _, hZ, hs⟩
  change (z.1, z.2) ∈ E.domain
  rw [hs]
  exact H.awG z.1 hZ
theorem dRZ (E : acB G T x) :
    aFx G E ⊆ E.domain :=
  fun _ hz => lwX E hz.1
theorem lwW (E : acB G T x) :
    Set.InjOn (fun z : G.Horizontal x × ℝ => E.gamma z.1 z.2)
      (fPL G E) := by
  intro z hz w hw heq
  have lB := congrArg G.e9.rW heq
  rw [E.clock z.1 z.2 (lwX E hz),
    E.clock w.1 w.2 (lwX E hw)] at lB
  obtain ⟨τ, H, hτ, hZ, hs⟩ := hz
  obtain ⟨σ, K, hσ, hW, ht⟩ := hw
  rw [hs, ht, Real.sq_sqrt hτ.le, Real.sq_sqrt hσ.le] at lB
  have htime : τ = σ := by linarith only [lB]
  subst σ
  have hWH : w.1 ∈ H.carrier :=
    (H.bAB w.1).mpr ((K.bAB w.1).mp hW)
  have hv : z.1 = w.1 := o0P H hZ hWH (by
    calc
      H.av4 z.1 = E.gamma z.1 (Real.sqrt τ) := H.cgc z.1 hZ
      _ = E.gamma z.1 z.2 := congrArg (E.gamma z.1) hs.symm
      _ = E.gamma w.1 w.2 := heq
      _ = E.gamma w.1 (Real.sqrt τ) := congrArg (E.gamma w.1) ht
      _ = H.av4 w.1 := (H.cgc w.1 hWH).symm)
  exact Prod.ext hv (hs.trans ht.symm)
theorem vGT (E : acB G T x) :
    Function.Injective (fun z : aFx G E => E.gamma z.1.1 z.1.2) := by
  intro z w heq
  exact Subtype.ext (lwW E z.2.1 w.2.1 heq)
theorem vGU (E : acB G T x) :
    Qm (fun z : aFx G E => E.gamma z.1.1 z.1.2) :=
  (E.fPN.mono (dRZ E)).domRestrict
theorem vGW (E : acB G T x) (z : aFx G E) :
    G.e9.rW (E.gamma z.1.1 z.1.2) = T - z.1.2 ^ 2 :=
  E.clock z.1.1 z.1.2 (dRZ E z.2)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO}
def eQX (G : wN n X time I)
    (T : ℝ) (x : G.Point) (Z : G.Horizontal x) (s : ℝ) : Prop :=
  0 < s ∧ ∃ y : G.Point, Nonempty (aIj G T (s ^ 2) x y Z)
def aXj (G : wN n X time I)
    (T : ℝ) (x : G.Point) : Set (G.Horizontal x × ℝ) :=
  {z | z.2 = 0 ∨ eQX G T x z.1 z.2}
noncomputable def aNV (G : wN n X time I)
    (T : ℝ) (x : G.Point) (Z : G.Horizontal x) (s : ℝ) : G.Point := by
  classical
  exact if h : eQX G T x Z s then Classical.choose h.2 else x
variable {G : wN n X time I}
  {T : ℝ} {x : G.Point} {Z : G.Horizontal x} {r s : ℝ}
noncomputable def gAn (hs : eQX G T x Z s) :
    aIj G T (s ^ 2) x (aNV G T x Z s) Z := by
  classical
  simpa only [aNV, dif_pos hs] using Classical.choice (Classical.choose_spec hs.2)
theorem lwK (Z : G.Horizontal x) :
    (Z, 0) ∈ aXj G T x := Or.inl rfl
theorem fiz (Z : G.Horizontal x) :
    aNV G T x Z 0 = x := by
  unfold aNV
  rw [dif_neg (show ¬ eQX G T x Z 0 from fun h => (lt_irrefl 0) h.1)]
theorem doE (hs : 0 < s) :
    (Z, s) ∈ aXj G T x ↔
      ∃ y : G.Point, Nonempty (aIj G T (s ^ 2) x y Z) := by
  simp only [aXj, mem_ofPred_eq, eQX, ne_of_gt hs, false_or,
    hs, true_and]
theorem euk (hs : (Z, s) ∈ aXj G T x) : 0 ≤ s := by
  rcases hs with hs | hs
  · exact hs ▸ le_rfl
  · exact hs.1.le
theorem gAp (hbase : G.e9.rW x = T)
    (hs : (Z, s) ∈ aXj G T x) :
    G.e9.rW (aNV G T x Z s) = T - s ^ 2 := by
  rcases hs with hs | hs
  · change s = 0 at hs
    subst s
    simp only [fiz, hbase, zero_pow (by decide : 2 ≠ 0), sub_zero]
  · exact (gAn hs).path.bhl
theorem fQB (hbase : G.e9.rW x = T) :
    aXj G T x ⊆ b1B G T x := by
  intro z hz
  refine ⟨euk hz, ?_⟩
  rw [← G.e9.ct9]
  exact ⟨aNV G T x z.1 z.2, gAp hbase hz⟩
theorem fiy (hs : (Z, s) ∈ aXj G T x)
    (hr : 0 ≤ r) (hrs : r ≤ s) : (Z, r) ∈ aXj G T x := by
  rcases eq_or_lt_of_le hr with hr | hr
  · exact Or.inl hr.symm
  · have hpos : 0 < s := hr.trans_le hrs
    obtain ⟨y, ⟨P⟩⟩ := (doE hpos).mp hs
    exact Or.inr ⟨hr, vGs P (sq_pos_of_pos hr)
      ((sq_le_sq₀ hr.le hpos.le).mpr hrs)⟩
theorem vGQ (Z : G.Horizontal x) :
    OrdConnected {s | (Z, s) ∈ aXj G T x} := by
  constructor
  intro a ha b hb r hr
  exact fiy hb ((euk ha).trans hr.1) hr.2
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
theorem vGK (H : alT G T τ x E) :
    IsLocalHomeomorphOn H.ahe H.carrier := by
  intro Z hZ
  obtain ⟨U, V, inv, hU, hV, hZU, _, hUc, hUV, hcont, _, hmap,
    _, _, hleft, hright⟩ := H.ihT Z hZ
  let e : Jc (G.Horizontal x) (G.slices (T - τ)).Point :=
    { toFun := H.ahe
      invFun := inv
      source := U
      target := V
      map_source' := fun W hW => hUV ▸ (show H.ahe W ∈
        H.ahe '' U from ⟨W, hW, rfl⟩)
      map_target' := hmap
      left_inv' := hleft
      right_inv' := hright
      continuousOn_toFun := H.dQ8.mono hUc
      continuousOn_invFun := hcont
      open_source := hU
      open_target := hV }
  exact ⟨e, hZU, rfl⟩
theorem vGL (H : alT G T τ x E) :
    IsOpenMap (H.carrier.domRestrict H.ahe) := by
  apply IsOpenMap.of_nhds_le
  intro Z
  have hsub := H.rO.isOpenEmbedding_subtypeVal.map_nhds_eq Z
  have hmap : Filter.map (H.carrier.domRestrict H.ahe) (𝓝 Z) =
      𝓝 (H.ahe Z) := by
    rw [show H.carrier.domRestrict H.ahe =
      H.ahe ∘ Subtype.val from rfl, ← Filter.map_map, hsub]
    exact (vGK H).map_nhds_eq Z.property
  exact hmap.ge
noncomputable def d9f (H : alT G T τ x E) :
    Jc (G.Horizontal x) (G.slices (T - τ)).Point :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((ijr H).toPartialEquiv H.ahe H.carrier)
    H.dQ8 (vGL H) H.rO
theorem o0L (H : alT G T τ x E) :
    ltK G (d9f H).symm (d9f H).target := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  let e := d9f H
  change Qt (𝓡 n) (𝓘(ℝ, G.Horizontal x)) ∞ e.symm e.target
  intro q hq
  have hZ : e.symm q ∈ H.carrier := e.map_target hq
  obtain ⟨U, V, inv, _, hV, _, hqV, hUc, _, _, _, hmap,
    _, hsmooth, _, hright⟩ := H.ihT (e.symm q) hZ
  change Qt (𝓡 n) (𝓘(ℝ, G.Horizontal x)) ∞ inv V at hsmooth
  have heq : H.ahe (e.symm q) = q := e.right_inv hq
  rw [heq] at hqV
  have hagree : (e.symm : (G.slices (T - τ)).Point → G.Horizontal x) =ᶠ[𝓝 q] inv := by
    filter_upwards [e.open_target.mem_nhds hq, hV.mem_nhds hqV] with w hw hVw
    apply ijr H (e.map_target hw) (hUc (hmap w hVw))
    exact (e.right_inv hw).trans (hright w hVw).symm
  exact ((hsmooth.contMDiffAt (hV.mem_nhds hqV)).congr_of_eventuallyEq
    hagree).contMDiffWithinAt
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I K : mO} {G : wN n X time I}
  {T : ayA K} {U : TopologicalSpace.Opens (Qa ℝ (Fin n))}
  (e : aFv G.e9 T U) (g : aX3 e)
  {b : ℝ → T.Point × U} {J : Set ℝ}
  {Y : ∀ r, G.Horizontal (e.tol9 (b r))}
theorem vCn
    (E : ahK G (fun r => e.tol9 (b r)) J Y)
    {s : ℝ} (hs : s ∈ J) :
    Jb ((𝓘(ℝ, ℝ)).prod (gI n)) (𝓡 n) ∞
      (fun z : ℝ × (T.Point × U) =>
        (show EuclideanSpace ℝ (Fin n) from
          aQw g (E.extension z.1) z.2.1 z.2.2)) (s, b s) := by
  obtain ⟨O, hO, r7, hE⟩ := E.aoa
  have aaL := (hE _ (r7 s hs)).contMDiffAt (hO.mem_nhds (r7 s hs))
  have hmap : Jb ((𝓘(ℝ, ℝ)).prod (gI n))
      ((𝓘(ℝ, ℝ)).prod (gI n)) ∞
      (fun z : ℝ × (T.Point × U) => (z.1, e.tol9 z.2)) (s, b s) :=
    contMDiffAt_fst.prodMk ((e.smooth (b s)).comp (s, b s) contMDiffAt_snd)
  have hpull := lvq e g
    (b := fun z : ℝ × (T.Point × U) => z.2)
    (Y := fun z => E.extension z.1 (e.tol9 z.2))
    (S := univ) contMDiffWithinAt_snd
    (aaL.comp (s, b s) hmap).contMDiffWithinAt
  exact (U.lvF.contMDiffAt.comp_contMDiffWithinAt
    (s, b s) hpull).contMDiffAt univ_mem
theorem vBQ
    {c : a82 g.metric} (H : c0J G.wC g c)
    (hzero : ∀ t x, aRh g t x = 0)
    (E : ahK G (fun r => e.tol9 (b r)) J Y)
    {s : ℝ} (hs : s ∈ J) (hJ : UniqueDiffWithinAt ℝ J s)
    (hb : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n) b J s) :
    (show EuclideanSpace ℝ (Fin n) from
      (g.abS (b s).1 (b s).2).symm
        (as7 G (fun r => e.tol9 (b r)) J Y E s)) =
      derivWithin (fun r => (show EuclideanSpace ℝ (Fin n) from
        (g.abS (b r).1 (b r).2).symm (Y r))) J s +
      (show EuclideanSpace ℝ (Fin n) from
        (c (b s).1.val).connection
          (fun _ : U => (show EuclideanSpace ℝ (Fin n) from
            (g.abS (b s).1 (b s).2).symm (Y s))) (b s).2
          (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) b J s (1 : ℝ)).2) := by
  let f : ℝ × (T.Point × U) → Qa ℝ (Fin n) := fun z =>
    aQw g (E.extension z.1) z.2.1 z.2.2
  let v := mfderivWithin (𝓘(ℝ, ℝ)) (gI n) b J s (1 : ℝ)
  let a := T.aWs (b s).1 v.1
  have hvt : v.1 = a • T.apD (b s).1 := by
    apply (T.aWs (b s).1).injective
    simp only [a, map_smul, ayA.apD,
      ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hf := vCn e g E hs
  have r7 := oZF f (hf.mdifferentiableAt (by simp)) hb hJ
  have aFy := r7.congr_of_mem
    (f₁ := fun r => (show EuclideanSpace ℝ (Fin n) from
      (g.abS (b r).1 (b r).2).symm (Y r)))
    (fun r hr => by
      dsimp only [f, aQw]
      rw [E.agrees r hr]) hs
  have hderiv := aFy.derivWithin hJ
  have hsp : Qr (gI n) (𝓡 n)
      (fun q : T.Point × U => f (s, q)) (b s) :=
    (hf.comp (b s) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hpart : mvfderiv (gI n) (fun q => f (s, q)) (b s) v =
      a • (show EuclideanSpace ℝ (Fin n) from
        eOM g (E.extension s) (b s).1 (b s).2) +
      mvfderiv (𝓡 n) (fun x : U => f (s, ((b s).1, x))) (b s).2 v.2 := by
    rw [lkG e g (E.extension s) E.domain
      E.aHN (E.wA_smooth s) (b s).1 (b s).2 (E.arY s hs)]
    change mfderiv (gI n) (𝓡 n) (fun q => f (s, q)) (b s) (v.1, v.2) = _
    rw [mfderiv_prod_eq_add_apply hsp, hvt, map_smul]
    rfl
  let metric := G.e9.q8.toRiemannianMetric
  let : Qf (G.Horizontal (e.tol9 (b s))) :=
    (metric.toCore (e.tol9 (b s))).toNormedAddCommGroupOfTopology
      (metric.continuousAt (e.tol9 (b s)))
      (metric.isVonNBounded (e.tol9 (b s)))
  let : Qw ℝ (G.Horizontal (e.tol9 (b s))) :=
    .ofCoreOfTopology (metric.toCore (e.tol9 (b s)))
      (metric.continuousAt (e.tol9 (b s)))
      (metric.isVonNBounded (e.tol9 (b s)))
  obtain ⟨d, hd⟩ := E.b5X s hs
  let L : G.Horizontal (e.tol9 (b s)) →L[ℝ] Qa ℝ (Fin n) :=
    (g.abS (b s).1 (b s).2).symm.toContinuousLinearMap
  have u7 := L.hasFDerivAt.comp_hasDerivAt s hd.differentiableAt.hasDerivAt
  have vCo : deriv (fun r => f (r, b s)) s =
      (g.abS (b s).1 (b s).2).symm
        (deriv (fun r => E.extension r (e.tol9 (b s))) s) := u7.deriv
  have abx := congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp_mfderivWithin s ((e.smooth (b s)).mdifferentiableAt (by simp))
      hb hJ.uniqueMDiffWithinAt)
  dsimp only [Function.comp_def, ContinuousLinearMap.comp_apply] at abx
  have hconn := H.fNm (E.extension s) E.domain E.aHN
    (E.wA_smooth s) (b s).1 (b s).2 (E.arY s hs) a v.2
  have hW : aRh g (b s).1 = 0 := funext (hzero (b s).1)
  rw [hW, CovariantDerivative.zero, Pi.zero_apply, zero_apply, smul_zero, sub_zero] at hconn
  have aaL := gxl e g
    (E.extension s) E.domain E.aHN (E.wA_smooth s) (b s) (E.arY s hs)
  have vCp := (aaL.comp (b s).2
    (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have oD := U.vCq
    (c (b s).1.val).connection.isCovariantDerivativeOn vCp v.2
  dsimp only [Function.comp_def, Prod.fst, Prod.snd, id_eq] at oD
  have vCr : aQw g (E.extension s) (b s).1 (b s).2 =
      (g.abS (b s).1 (b s).2).symm (Y s) := by
    unfold aQw
    exact congrArg _ (E.agrees s hs)
  rw [vCr] at oD
  dsimp only [Prod.fst, Prod.snd] at hderiv
  rw [vCo, hpart] at hderiv
  dsimp only [as7]
  rw [map_add]
  change _ + (g.abS (b s).1 (b s).2).symm
    (aYW G.wC (E.extension s) (e.tol9 (b s))
      (mfderivWithin (𝓘(ℝ, ℝ)) (gI n)
        (fun r => e.tol9 (b r)) J s (1 : ℝ))) = _
  erw [abx]
  change _ + (g.abS (b s).1 (b s).2).symm
    (aYW G.wC (E.extension s) (e.tol9 (b s))
      (mfderiv (gI n) (gI n) e.tol9 (b s) (v.1, v.2))) = _
  rw [hvt, hconn, ContinuousLinearEquiv.symm_apply_apply, oD, hderiv]
  abel
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {γ : ℝ → G.Point} {J : Set ℝ} {Y Z : ∀ s, G.Horizontal (γ s)}
set_option maxHeartbeats 1000000 in
theorem lvj
    (E : ahK G γ J Y) (F : ahK G γ J Z)
    {s : ℝ} (hs : s ∈ J) :
    Jb ((𝓘(ℝ, ℝ)).prod (gI n)) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × G.Point => G.e9.q8.inner z.2
        (E.extension z.1 z.2) (F.extension z.1 z.2)) (s, γ s) := by
  have d7 : Jb ((𝓘(ℝ, ℝ)).prod (gI n))
      ((gI n).prod
        𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun z : ℝ × G.Point => Bundle.TotalSpace.mk'
        (E := fun p : G.Point => G.Horizontal p →L[ℝ] G.Horizontal p →L[ℝ] ℝ)
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
        z.2 (G.e9.q8.inner z.2)) (s, γ s) :=
    G.e9.q8.contMDiff.contMDiffAt.comp (s, γ s)
      (show ContMDiffAt ((𝓘(ℝ, ℝ)).prod (gI n)) (gI n) ∞
        (Prod.snd : ℝ × G.Point → G.Point) (s, γ s) from contMDiffAt_snd)
  obtain ⟨U, hU, r7, hE⟩ := E.aoa
  obtain ⟨V, hV, oZt, hF⟩ := F.aoa
  have h : Jb ((𝓘(ℝ, ℝ)).prod (gI n))
      ((gI n).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × G.Point => Bundle.TotalSpace.mk' ℝ
        (E := Bundle.Trivial G.Point ℝ) z.2
        (G.e9.q8.inner z.2
          (E.extension z.1 z.2) (F.extension z.1 z.2))) (s, γ s) := by
    apply ContMDiffAt.clm_bundle_apply₂
      (F₁ := Qa ℝ (Fin n)) (F₂ := Qa ℝ (Fin n))
    · exact d7
    · exact (hE _ (r7 s hs)).contMDiffAt (hU.mem_nhds (r7 s hs))
    · exact (hF _ (oZt s hs)).contMDiffAt (hV.mem_nhds (oZt s hs))
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
    using (Bundle.contMDiffAt_totalSpace.mp h).2
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem iiA
    (E : ahK G γ J Y) (F : ahK G γ J Z)
    {s : ℝ} (hs : s ∈ J) (hJ : UniqueDiffWithinAt ℝ J s)
    (hγ : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n) γ J s) :
    Qv (fun r => G.e9.q8.inner (γ r) (Y r) (Z r))
      (G.e9.q8.inner (γ s)
          (as7 G γ J Y E s) (Z s) +
        G.e9.q8.inner (γ s) (Y s)
          (as7 G γ J Z F s) -
        2 * (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW (γ s)
          (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ))) *
          arB G.wC (γ s) (Y s) (Z s)) J s := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qf (G.Horizontal (γ s)) :=
    (metric.toCore (γ s)).toNormedAddCommGroupOfTopology
      (metric.continuousAt (γ s)) (metric.isVonNBounded (γ s))
  let : Qw ℝ (G.Horizontal (γ s)) :=
    .ofCoreOfTopology (metric.toCore (γ s))
      (metric.continuousAt (γ s)) (metric.isVonNBounded (γ s))
  have hEs := ((E.wA_smooth s (γ s) (E.arY s hs)).contMDiffAt
    (E.aHN.mem_nhds (E.arY s hs))).mdifferentiableAt (by simp)
  have hFs := ((F.wA_smooth s (γ s) (F.arY s hs)).contMDiffAt
    (F.aHN.mem_nhds (F.arY s hs))).mdifferentiableAt (by simp)
  have oD := jAC G.wC hEs hFs
    (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ))
  rw [G.d7S, E.agrees s hs, F.agrees s hs] at oD
  let clock : ℝ := mfderiv (gI n) 𝓘(ℝ) G.e9.rW (γ s)
    (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ))
  change _ = clock * (-2 * arB G.wC (γ s) (Y s) (Z s)) at oD
  obtain ⟨dE, hdE⟩ := E.b5X s hs
  obtain ⟨dF, hdF⟩ := F.b5X s hs
  let g : G.Horizontal (γ s) →L[ℝ] G.Horizontal (γ s) →L[ℝ] ℝ :=
    G.e9.q8.inner (γ s)
  have vBS : Qu (fun r => E.extension r (γ s))
      (deriv (fun r => E.extension r (γ s)) s) s := hdE.differentiableAt.hasDerivAt
  have vBT : Qu (fun r => F.extension r (γ s))
      (deriv (fun r => F.extension r (γ s)) s) s := hdF.differentiableAt.hasDerivAt
  have htime : Qu (fun r => G.e9.q8.inner (γ s)
      (E.extension r (γ s)) (F.extension r (γ s)))
    (G.e9.q8.inner (γ s)
        (deriv (fun r => E.extension r (γ s)) s) (F.extension s (γ s)) +
      G.e9.q8.inner (γ s) (E.extension s (γ s))
        (deriv (fun r => F.extension r (γ s)) s)) s := by
    simpa only [add_comm] using g.hasDerivAt_of_bilinear (fun _ => vBS) (fun _ => vBT)
  have h := oZu _
    ((lvj E F hs).mdifferentiableAt (by simp)) hγ hJ
  rw [htime.deriv, E.agrees s hs, F.agrees s hs] at h
  have hvalue : G.e9.q8.inner (γ s)
          (as7 G γ J Y E s) (Z s) +
        G.e9.q8.inner (γ s) (Y s)
          (as7 G γ J Z F s) -
        2 * clock * arB G.wC (γ s) (Y s) (Z s) =
      (G.e9.q8.inner (γ s)
          (deriv (fun r => E.extension r (γ s)) s) (Z s) +
        G.e9.q8.inner (γ s) (Y s)
          (deriv (fun r => F.extension r (γ s)) s)) +
      mvfderiv (gI n)
        (fun q => G.e9.q8.inner q (E.extension s q) (F.extension s q))
        (γ s) (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ)) := by
    simp only [as7, map_add, add_apply]
    linear_combination -oD
  rw [← hvalue] at h
  exact h.congr_of_mem (fun r hr => by rw [E.agrees r hr, F.agrees r hr]) hs
variable {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
set_option backward.isDefEq.respectTransparency false in
theorem jET (R : agU G p)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW (R.curve s)
      (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) R.curve
        (nU τ₁ τ₂) s (1 : ℝ))) = -(2 * s) := by
  let dt : Qc (gI n) (R.curve s) →L[ℝ] ℝ :=
    mfderiv (gI n) 𝓘(ℝ) G.e9.rW (R.curve s)
  have htime : dt (G.e9.ajt (R.curve s)) = 1 :=
    G.e9.ajt_normalized (R.curve s)
  have aPC : dt (R.zP s).val = 0 :=
    (R.zP s).property
  change dt (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) R.curve
    (nU τ₁ τ₂) s (1 : ℝ)) = _
  rw [R.a5B s hs, map_add, map_smul, htime, aPC,
    smul_eq_mul, mul_one, add_zero]
theorem jFB (R : agU G p)
    {Y Z : ∀ s, G.Horizontal (R.curve s)}
    (E : ahK G R.curve (nU τ₁ τ₂) Y)
    (F : ahK G R.curve (nU τ₁ τ₂) Z)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    Qv (fun r => G.e9.q8.inner (R.curve r) (Y r) (Z r))
      (G.e9.q8.inner (R.curve s)
          (as7 G R.curve
            (nU τ₁ τ₂) Y E s) (Z s) +
        G.e9.q8.inner (R.curve s) (Y s)
          (as7 G R.curve
            (nU τ₁ τ₂) Z F s) +
        4 * s * arB G.wC (R.curve s) (Y s) (Z s))
      (nU τ₁ τ₂) s := by
  have h := iiA E F hs
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4) s hs)
    ((R.smooth.mono R.adn s hs).mdifferentiableWithinAt (by simp))
  rw [jET R hs] at h
  convert h using 1
  ring
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b c : ℝ} {x y : G.Point} {p : zH G T a b x y}
  {R : agU G p}
def iit (V : aoo G p R) (hac : a < c) (hcb : c ≤ b) :
    aoo G (cmv p c hac hcb) (fPY R hac hcb) := by
  have hsub : nU a c ⊆ nU a b :=
    Icc_subset_Icc le_rfl (Real.sqrt_le_sqrt hcb)
  refine {
    family := V.family
    dbK := V.dbK
    gzL := V.gzL
    radius := V.radius
    radius_pos := V.radius_pos
    afZ := V.afZ
    afZ_eq := V.afZ_eq
    afZ_nonempty := V.afZ_nonempty
    fh9 := fun u hu s hs => V.fh9 u hu s ⟨hs.1, hs.2.trans hcb⟩
    fP4 := fun u hu s hs => V.fP4 u hu s
      ⟨hs.1, hs.2.trans_le hcb⟩
    wJ := V.wJ
    awH := V.awH
    aA2 := fun z hz => V.aA2 ⟨hsub hz.1, hz.2⟩
    azM := V.azM
    azL := fun s hs u hu => V.azL s (hsub hs) u hu
    a0M := V.a0M
    jE1 := V.jE1
    lux := fun s hs u hu => V.lux s (hsub hs) u hu
    cms := V.cms
    dbI := V.dbI
    iip := ∀ u ∈ V.afZ, V.family c u = p.curve c
    fia := Iff.rfl
    a7U := ?_ }
  intro u hu
  apply (V.a7U u hu).mono_set
  rw [uIcc_of_le hac.le, uIcc_of_le p.ad4.le]
  exact Icc_subset_Icc le_rfl hcb
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  {R : agU G p}
def vzw (V : aoo G p R) {u : ℝ}
    (hu : u ∈ V.afZ) {x' y' : G.Point}
    (hx : V.family a u = x') (hy : V.family b u = y') :
    zH G T a b x' y' := by
  have hmaps : MapsTo (fun τ : ℝ => (Real.sqrt τ, u)) (Icc a b) V.awH :=
    fun _ hτ => V.aA2 ⟨⟨Real.sqrt_le_sqrt hτ.1, Real.sqrt_le_sqrt hτ.2⟩, hu⟩
  have aFy (τ : ℝ) (hτ : τ ∈ Icc a b) :
      V.wJ (Real.sqrt τ) u = V.family τ u := by
    simpa only [Real.sq_sqrt (p.akW.trans hτ.1)] using V.azL (Real.sqrt τ)
      ⟨Real.sqrt_le_sqrt hτ.1, Real.sqrt_le_sqrt hτ.2⟩ u hu
  refine {
    akW := p.akW
    ad4 := p.ad4
    a0H := hx ▸ V.fh9 u hu a ⟨le_rfl, p.ad4.le⟩
    bhl := hy ▸ V.fh9 u hu b ⟨p.ad4.le, le_rfl⟩
    curve := fun τ => V.family τ u
    aTy := hx
    aQy := hy
    ay6 := V.fh9 u hu
    bqM := ?_
    a2Y := ?_
    zP := V.dbK u
    a5B := V.fP4 u hu
    a7U := V.a7U u hu }
  · exact (V.azM.continuousOn.comp
      (Real.continuous_sqrt.prodMk continuous_const).continuousOn hmaps).congr
        (fun τ hτ => (aFy τ hτ).symm)
  · have yT : Qt (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) 1 Real.sqrt (Ioo a b) := by
      intro τ hτ
      exact (Real.contDiffAt_sqrt
        (ne_of_gt (p.akW.trans_lt hτ.1))).contMDiffAt.contMDiffWithinAt
    exact ((V.azM.of_le (by simp)).comp
      (yT.prodMk contMDiffOn_const) (hmaps.mono_left Ioo_subset_Icc_self)).congr
        (fun τ hτ => (aFy τ (Ioo_subset_Icc_self hτ)).symm)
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
theorem dR1 {γ : ℝ → G.Point} {J : Set ℝ}
    {Y : ∀ s, G.Horizontal (γ s)} (E : ahK G γ J Y)
    (hγ : Qt (𝓘(ℝ, ℝ)) (gI n) ∞ γ J) :
    Qt (𝓘(ℝ, ℝ)) ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (γ s) (Y s)) J := by
  obtain ⟨U, hU, r7, hE⟩ := E.aoa
  have h := hE.comp (contMDiffOn_id.prodMk hγ) r7
  apply h.congr
  intro s hs
  dsimp only [Function.comp_def, id_eq]
  rw [E.agrees s hs]
variable {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p)
noncomputable def dCq (s : ℝ)
    (Y P DP W : G.Horizontal (R.curve s)) : ℝ :=
  let q := R.curve s
  let A := cAy R s
  G.e9.q8.inner q DP W +
    byg G.wC q Y A W A -
    2 * s * dRX G q A Y W -
    2 * s ^ 2 * dRY G q Y W +
    4 * s * cA0 G q Y A W +
    4 * s * arB G.wC q P W
structure bC1 (a b : ℝ)
    (z : ∀ s, G.Horizontal (R.curve s) × G.Horizontal (R.curve s)) : Prop where
  ordered : a < b
  adn : Icc a b ⊆ nU τ₁ τ₂
  bWC : Qt (𝓘(ℝ, ℝ))
    ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
    (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (z s).1) (Icc a b)
  caB : Qt (𝓘(ℝ, ℝ))
    ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
    (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (z s).2) (Icc a b)
  equations : ∃ EY : ahK G R.curve (Icc a b) (fun s => (z s).1),
    ∃ EP : ahK G R.curve (Icc a b) (fun s => (z s).2),
      (∀ s ∈ Icc a b, as7 G R.curve (Icc a b)
        (fun r => (z r).1) EY s = (z s).2) ∧
      ∀ s ∈ Icc a b, ∀ W : G.Horizontal (R.curve s),
        dCq R s (z s).1 (z s).2
          (as7 G R.curve (Icc a b) (fun r => (z r).2) EP s) W = 0
variable {R} {a b : ℝ}
  {z w : ∀ s, G.Horizontal (R.curve s) × G.Horizontal (R.curve s)}
theorem bC1.congr (h : bC1 R a b z)
    (hzw : ∀ s ∈ Icc a b, z s = w s) : bC1 R a b w := by
  obtain ⟨EY, EP, hY, hP⟩ := h.equations
  have fO := fun s hs => congrArg Prod.fst (hzw s hs)
  have kJ := fun s hs => congrArg Prod.snd (hzw s hs)
  let EY' := eQN EY rfl (fun s hs => heq_of_eq (fO s hs))
  let EP' := eQN EP rfl (fun s hs => heq_of_eq (kJ s hs))
  refine ⟨h.ordered, h.adn, ?_, ?_, EY', EP', ?_, ?_⟩
  · exact h.bWC.congr (fun s hs => by rw [← hzw s hs])
  · exact h.caB.congr (fun s hs => by rw [← hzw s hs])
  · intro s hs
    exact (hY s hs).trans (kJ s hs)
  · intro s hs W
    change dCq R s (w s).1 (w s).2
      (as7 G R.curve (Icc a b) (fun r => (z r).2) EP s) W = 0
    rw [← hzw s hs]
    exact hP s hs W
theorem bC1.lvM
    (h : bC1 R a b z)
    (EY : ahK G R.curve (Icc a b) (fun s => (z s).1))
    (EP : ahK G R.curve (Icc a b) (fun s => (z s).2)) :
    (∀ s ∈ Icc a b, as7 G R.curve (Icc a b)
      (fun r => (z r).1) EY s = (z s).2) ∧
    ∀ s ∈ Icc a b, ∀ W : G.Horizontal (R.curve s),
      dCq R s (z s).1 (z s).2
        (as7 G R.curve (Icc a b) (fun r => (z r).2) EP s) W = 0 := by
  obtain ⟨EY₀, EP₀, hY, hP⟩ := h.equations
  have hR := R.smooth.mono (h.adn.trans R.adn)
  constructor
  · intro s hs
    rw [← eub EY₀ EY hs
      (uniqueDiffOn_Icc h.ordered s hs) ((hR s hs).mdifferentiableWithinAt (by simp))]
    exact hY s hs
  · intro s hs W
    rw [← eub EP₀ EP hs
      (uniqueDiffOn_Icc h.ordered s hs) ((hR s hs).mdifferentiableWithinAt (by simp))]
    exact hP s hs W
theorem bC1.restrict (h : bC1 R a b z)
    {c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    bC1 R c d z := by
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  have hR := R.smooth.mono (h.adn.trans R.adn)
  obtain ⟨EY, EP, hY, hP⟩ := h.equations
  refine ⟨hcd, hsub.trans h.adn, h.bWC.mono hsub,
    h.caB.mono hsub, bXg EY hsub,
    bXg EP hsub, ?_, ?_⟩
  · intro s hs
    rw [← cRV EY hsub
      (uniqueDiffOn_Icc hcd s hs) ((hR s (hsub hs)).mdifferentiableWithinAt (by simp))]
    exact hY s (hsub hs)
  · intro s hs W
    rw [← cRV EP hsub
      (uniqueDiffOn_Icc hcd s hs) ((hR s (hsub hs)).mdifferentiableWithinAt (by simp))]
    exact hP s (hsub hs) W
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {γ : ℝ → G.Point} {J : Set ℝ} {Y : ∀ s, G.Horizontal (γ s)}
variable (e : Trivialization (Qa ℝ (Fin n))
    (TotalSpace.proj : TotalSpace (Qa ℝ (Fin n)) G.Horizontal → G.Point))
  [MemTrivializationAtlas e]
noncomputable def lvE (p : G.Point) :
    G.Horizontal p →L[ℝ] Qc (gI n) p →L[ℝ] G.Horizontal p :=
  ((fQl G.wC).mono
    (subset_univ e.baseSet)).difference e.lvJ p
theorem vDa
    (E : ahK G γ J Y) {s : ℝ} (hs : s ∈ J)
    (he : γ s ∈ e.baseSet) :
    Jb ((𝓘(ℝ, ℝ)).prod (gI n)) (𝓡 n) ∞
      (fun z : ℝ × G.Point => e.continuousLinearMapAt ℝ z.2 (E.extension z.1 z.2))
      (s, γ s) := by
  obtain ⟨U, hU, r7, hE⟩ := E.aoa
  have aaL := (hE _ (r7 s hs)).contMDiffAt (hU.mem_nhds (r7 s hs))
  have jU := (e.contMDiffAt_iff (f := fun z : ℝ × G.Point =>
    TotalSpace.mk' (Qa ℝ (Fin n)) (E := G.Horizontal) z.2
      (E.extension z.1 z.2)) (e.mem_source.mpr he)).mp aaL
  apply jU.2.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt (e.open_baseSet.mem_nhds he)] with z hz
  exact e.continuousLinearMapAt_apply_of_mem ℝ hz _
set_option maxHeartbeats 1000000 in
theorem oZT
    (E : ahK G γ J Y) {s : ℝ} (hs : s ∈ J)
    (he : γ s ∈ e.baseSet) (hJ : UniqueDiffWithinAt ℝ J s)
    (hγ : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n) γ J s) :
    e.continuousLinearMapAt ℝ (γ s) (as7 G γ J Y E s) =
      derivWithin (fun r => e.continuousLinearMapAt ℝ (γ r) (Y r)) J s +
        e.continuousLinearMapAt ℝ (γ s)
          (lvE e (γ s) (Y s)
            (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ))) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qf (G.Horizontal (γ s)) :=
    (metric.toCore (γ s)).toNormedAddCommGroupOfTopology
      (metric.continuousAt (γ s)) (metric.isVonNBounded (γ s))
  let : Qw ℝ (G.Horizontal (γ s)) :=
    .ofCoreOfTopology (metric.toCore (γ s))
      (metric.continuousAt (γ s)) (metric.isVonNBounded (γ s))
  obtain ⟨d, hd⟩ := E.b5X s hs
  have u7 := (e.continuousLinearMapAt ℝ (γ s)).hasFDerivAt.comp_hasDerivAt s
    hd.differentiableAt.hasDerivAt
  simp only [Function.comp_def] at u7
  have r7 := oZF _
    ((vDa e E hs he).mdifferentiableAt (by simp)) hγ hJ
  dsimp only [Prod.fst, Prod.snd] at r7
  rw [u7.deriv] at r7
  have aFy := r7.congr_of_mem (fun r hr => by rw [E.agrees r hr]) hs
  have hderiv := aFy.derivWithin hJ
  have hEs := ((E.wA_smooth s (γ s) (E.arY s hs)).contMDiffAt
    (E.aHN.mem_nhds (E.arY s hs))).mdifferentiableAt (by simp)
  have oD := e.jFF
    ((fQl G.wC).mono
      (subset_univ e.baseSet)) he hEs
    (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ))
  rw [hderiv]
  simp only [as7, map_add]
  rw [oD, map_add, e.continuousLinearMapAt_symmL he, E.agrees s hs]
  exact (add_assoc _ _ _).symm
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
  {γ : ℝ → G.Point} {J K : Set ℝ} {Y : ∀ s, G.Horizontal (γ s)}
noncomputable def jFA (E : ahK G γ J Y)
    (f c : ℝ → ℝ) (hf : Qk ℝ ∞ f) (hc : Qk ℝ ∞ c) (hmap : MapsTo f K J) :
    ahK G (γ ∘ f) K (fun s => c s • Y (f s)) := by
  let W : ℝ → as6 G.e9 := fun s q => c s • E.extension (f s) q
  let U := E.aoa.choose
  have hU := E.aoa.choose_spec.1
  have r7 := E.aoa.choose_spec.2.1
  have hE := E.aoa.choose_spec.2.2
  let k := fun z : ℝ × G.Point => (f z.1, z.2)
  let N := k ⁻¹' U
  have hk : Qj ((𝓘(ℝ, ℝ)).prod (gI n))
      ((𝓘(ℝ, ℝ)).prod (gI n)) ∞ k :=
    (hf.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hN : IsOpen N := hU.preimage hk.continuous
  have aaL := hE.comp hk.contMDiffOn (fun _ hz => hz)
  let base : ContMDiffMap ((𝓘(ℝ, ℝ)).prod (gI n))
      (gI n) (ℝ × G.Point) G.Point ∞ := ⟨Prod.snd, contMDiff_snd⟩
  let : ∀ z, AddCommGroup (((base : ℝ × G.Point → G.Point) *ᵖ G.Horizontal) z) :=
    fun z => inferInstanceAs (AddCommGroup (G.Horizontal (base z)))
  let : ∀ z, Module ℝ (((base : ℝ × G.Point → G.Point) *ᵖ G.Horizontal) z) :=
    fun z => inferInstanceAs (Module ℝ (G.Horizontal (base z)))
  let V : ∀ z, ((base : ℝ × G.Point → G.Point) *ᵖ G.Horizontal) z :=
    fun z => E.extension (f z.1) z.2
  have hV : Qt ((𝓘(ℝ, ℝ)).prod (gI n))
      (((𝓘(ℝ, ℝ)).prod (gI n)).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun z => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) z (V z)) N := by
    intro z hz
    exact (Bundle.dR4 base V N z).mpr (aaL z hz)
  have hscalar : Qj ((𝓘(ℝ, ℝ)).prod (gI n)) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × G.Point => c z.1) := hc.contMDiff.comp contMDiff_fst
  have abK := hscalar.contMDiffOn.smul_section hV
  have hW : Qt ((𝓘(ℝ, ℝ)).prod (gI n))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun z : ℝ × G.Point => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.Horizontal) z.2 (W z.1 z.2)) N := by
    intro z hz
    exact (Bundle.dR4 base
      (fun z => c z.1 • V z) N z).mp (abK z hz)
  refine {
    extension := W
    domain := E.domain
    aHN := E.aHN
    arY := fun s hs => E.arY (f s) (hmap hs)
    wA_smooth := ?_
    aoa := ⟨N, hN, fun s hs => r7 (f s) (hmap hs), hW⟩
    agrees := ?_
    b5X := ?_ }
  · intro s
    exact (E.wA_smooth (f s)).const_smul_section
  · intro s hs
    exact congrArg (fun v : G.Horizontal (γ (f s)) => c s • v) (E.agrees (f s) (hmap hs))
  · intro s hs
    exact jE9 W s (γ (f s))
      ((hW _ (r7 (f s) (hmap hs))).contMDiffAt (hN.mem_nhds (r7 (f s) (hmap hs))))
theorem oZS
    (E : ahK G γ J Y) (f c : ℝ → ℝ)
    (hf : Qk ℝ ∞ f) (hc : Qk ℝ ∞ c) (hmap : MapsTo f K J)
    {s : ℝ} (hs : s ∈ K) (hK : K ∈ 𝓝 s) (hJ : J ∈ 𝓝 (f s))
    (hγ : Qr (𝓘(ℝ, ℝ)) (gI n) γ (f s)) :
    as7 G (γ ∘ f) K (fun r => c r • Y (f r))
        (jFA E f c hf hc hmap) s =
      deriv c s • Y (f s) + (c s * deriv f s) •
        as7 G γ J Y E (f s) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qf (G.Horizontal (γ (f s))) :=
    (metric.toCore (γ (f s))).toNormedAddCommGroupOfTopology
      (metric.continuousAt (γ (f s))) (metric.isVonNBounded (γ (f s)))
  let : Qw ℝ (G.Horizontal (γ (f s))) :=
    .ofCoreOfTopology (metric.toCore (γ (f s)))
      (metric.continuousAt (γ (f s))) (metric.isVonNBounded (γ (f s)))
  have hf' := (hf.differentiable (by simp) s).hasDerivAt
  have hc' := (hc.differentiable (by simp) s).hasDerivAt
  obtain ⟨d, hd⟩ := E.b5X (f s) (hmap hs)
  have ht := (hc'.smul (hd.differentiableAt.hasDerivAt.scomp s hf')).deriv
  have u7 : deriv (fun r => c r • E.extension (f r) (γ (f s))) s =
      c s • (deriv f s • deriv (fun r => E.extension r (γ (f s))) (f s)) +
        deriv c s • Y (f s) := by
    simpa only [Pi.smul_def', Function.comp_def, E.agrees (f s) (hmap hs)] using ht
  have oD := ((E.wA_smooth (f s) (γ (f s))
    (E.arY (f s) (hmap hs))).contMDiffAt
      (E.aHN.mem_nhds (E.arY (f s) (hmap hs)))).mdifferentiableAt (by simp)
  have hcov := (fQl G.wC).smul_const
    (c s) oD
  have hfderiv : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) f s (1 : ℝ) =
      deriv f s • (1 : Qc (𝓘(ℝ, ℝ)) (f s)) := by
    have hv := congrArg (fun L : Qc (𝓘(ℝ, ℝ)) s →L[ℝ]
      Qc (𝓘(ℝ, ℝ)) (f s) => L 1) hf'.hasFDerivAt.hasMFDerivAt.mfderiv
    change mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) f s (1 : ℝ) =
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv f s)) (1 : ℝ) at hv
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, smul_eq_mul,
      mul_one, one_mul] using hv
  have hchain := mfderiv_comp_apply s hγ hf'.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [hfderiv, map_smul] at hchain
  change deriv (fun r => c r • E.extension (f r) (γ (f s))) s +
      aYW G.wC (c s • E.extension (f s)) (γ (f s))
        (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) (γ ∘ f) K s (1 : ℝ)) = _
  rw [mfderivWithin_of_mem_nhds hK, hchain, hcov]
  rw [u7]
  simp only [as7, mfderivWithin_of_mem_nhds hJ,
    smul_apply, map_smul, smul_smul, smul_add, mul_comm (deriv f s) (c s)]
  abel
end PoincareMT.k6
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
def dpm
    {T₀ T₁ : ℝ} (F : bY n M (Ioo T₀ T₁)) (t : ℝ) (x : M)
    (τ : ℝ) : Prop :=
  let eb := (F.metric t).orthonormalBasis x
  (Matrix.fromBlocks
    (fun ac bd : (Fin (Module.finrank ℝ (Qc (𝓡 n) x)) ×
        Fin (Module.finrank ℝ (Qc (𝓡 n) x))) =>
      (F.connection t).jW x (eb ac.1) (eb ac.2)
        (eb bd.1) (eb bd.2))
    (fun (ac : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) ×
        Fin (Module.finrank ℝ (Qc (𝓡 n) x))) d =>
      akR (F.connection t) x (eb ac.1) (eb ac.2) (eb d))
    (fun c (bd : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) ×
        Fin (Module.finrank ℝ (Qc (𝓡 n) x))) =>
      akR (F.connection t) x (eb bd.1) (eb bd.2) (eb c))
    (fun a b => aLs (F.connection t) τ x (eb a) (eb b))).PosSemidef
theorem wml
    (hC : ai0.{u})
    (T₀ T₁ : ℝ) (F : bY n M (Ioo T₀ T₁))
    (hdiag : ∀ t ∈ Ioo T₀ T₁, ∀ x : M,
      ∀ v : Qc (𝓡 n) x, ∀ i,
      0 ≤ aLs (F.connection t) (t - T₀) x
          ((F.metric t).orthonormalBasis x i)
          ((F.metric t).orthonormalBasis x i) +
        2 * akR (F.connection t) x v
          ((F.metric t).orthonormalBasis x i)
          ((F.metric t).orthonormalBasis x i) +
        (F.connection t).jW x v
          ((F.metric t).orthonormalBasis x i) v
          ((F.metric t).orthonormalBasis x i)) :
    ∀ t ∈ Ioo T₀ T₁, ∀ x : M, ∀ v : Qc (𝓡 n) x,
      ∃ dR : ℝ,
        Qv (fun s ↦ (F.connection s).aF x) dR
          (Ioo T₀ T₁) t ∧
        0 ≤ dR + (F.connection t).aF x / (t - T₀) +
          2 * mvfderiv (𝓡 n)
            (fun y ↦ (F.connection t).aF y) x v +
          2 * (F.connection t).e4 x v v := by
  intro t ht x v
  apply wmm hC T₀ T₁ F t ht x v
  exact hdiag t ht x v
theorem wmn
    (hC : ai0.{u})
    (T₀ T₁ : ℝ) (F : bY n M (Ioo T₀ T₁))
    (aPN : ∀ t ∈ Ioo T₀ T₁, ∀ x : M,
      dpm F t x (t - T₀)) :
    ∀ t ∈ Ioo T₀ T₁, ∀ x : M, ∀ v : Qc (𝓡 n) x,
      ∃ dR : ℝ,
        Qv (fun s ↦ (F.connection s).aF x) dR
          (Ioo T₀ T₁) t ∧
        0 ≤ dR + (F.connection t).aF x / (t - T₀) +
          2 * mvfderiv (𝓡 n)
            (fun y ↦ (F.connection t).aF y) x v +
          2 * (F.connection t).e4 x v v := by
  apply wml hC T₀ T₁ F
  intro t ht x v
  have ht' : t ∈ interior (Ioo T₀ T₁) := by
    simpa only [interior_Ioo] using ht
  let g := F.metric t
  let D := F.connection t
  let b := g.orthonormalBasis x
  have hD := hC.acO n M g D
  intro a
  have hP : akR D x v (b a) (b a) =
      ∑ i, akR D x (b i) (b a) (b a) * g.inner x v (b i) := by
    simpa [Function.update, b, mul_comm] using
      (dDD D hD).dkJ g x ![v, b a, b a] 0 v
  have c7p : D.jW x v (b a) v (b a) =
      ∑ i, g.inner x v (b i) * D.jW x (b i) (b a) v (b a) := by
    simpa [aO.wX, Function.update, b] using
      hD.1.dkJ g x ![v, b a, v, b a] 0 v
  have wmo (i) : D.jW x (b i) (b a) v (b a) =
      ∑ k, g.inner x v (b k) * D.jW x (b i) (b a) (b k) (b a) := by
    simpa [aO.wX, Function.update, b] using
      hD.1.dkJ g x ![b i, b a, v, b a] 2 v
  have hR : D.jW x v (b a) v (b a) =
      ∑ i, ∑ k, D.jW x (b i) (b a) (b k) (b a) *
        g.inner x v (b i) * g.inner x v (b k) := by
    rw [c7p]
    apply Finset.sum_congr rfl
    intro i hi
    rw [wmo, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  change 0 ≤ aLs D (t - T₀) x (b a) (b a) +
    2 * akR D x v (b a) (b a) + D.jW x v (b a) v (b a)
  rw [hP, hR]
  exact wmp hC F
    ht' (t - T₀) x v (aPN t ht x) a
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Manifold ContDiff Bundle
namespace Poincare.bY.ad8
variable {I : Type*} [Fintype I]
lemma wz7 (A W : I → ℝ) :
    (∑ a, ∑ b, ((A a * W b - W a * A b) / 2) ^ 2) ≤
      (∑ a, (A a) ^ 2) * ∑ b, (W b) ^ 2 := by
  calc
    _ ≤ ∑ a : I, ∑ b : I, ((A a) ^ 2 * (W b) ^ 2 + (W a) ^ 2 * (A b) ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      nlinarith only [sq_nonneg (A a * W b + W a * A b)]
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
variable [DecidableEq I]
lemma wz8
    (Ric : I → I → ℝ) (W : I → ℝ) (C k : ℝ)
    (hC : 0 ≤ C) (m5 : ∀ e a, |Ric e a| ≤ C) :
    (∑ e, ∑ a, ∑ b,
      (((Ric e a + k * (if e = a then 1 else 0)) * W b -
        W a * (Ric e b + k * (if e = b then 1 else 0))) / 2) ^ 2) ≤
      (2 * (Fintype.card I : ℝ) ^ 2 * C ^ 2 +
        2 * Fintype.card I * k ^ 2) * ∑ a, (W a) ^ 2 := by
  have hW : 0 ≤ ∑ a, (W a) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hentry (e a : I) :
      (Ric e a + k * (if e = a then 1 else 0)) ^ 2 ≤
        2 * C ^ 2 + 2 * k ^ 2 * (if e = a then 1 else 0) := by
    have hsq : (Ric e a) ^ 2 ≤ C ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).2 (m5 e a)
    by_cases h : e = a
    · subst a
      simp only [if_true, mul_one]
      nlinarith only [hsq, sq_nonneg (Ric e e - k)]
    · simp only [h, if_false, mul_zero, add_zero]
      nlinarith only [hsq, sq_nonneg C]
  calc
    _ ≤ ∑ e, (∑ a, (Ric e a + k * (if e = a then 1 else 0)) ^ 2) *
        ∑ a, (W a) ^ 2 := by
      exact Finset.sum_le_sum (fun e _ =>
        wz7 (fun a => Ric e a + k * (if e = a then 1 else 0)) W)
    _ = (∑ e, ∑ a, (Ric e a + k * (if e = a then 1 else 0)) ^ 2) *
        ∑ a, (W a) ^ 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ e : I, ∑ a : I, (2 * C ^ 2 + 2 * k ^ 2 * (if e = a then 1 else 0))) *
        ∑ a, (W a) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ hW
      exact Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun a _ => hentry e a))
    _ = _ := by
      simp only [Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring
universe u
open PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma wz9
    (D : aO g) (hD : D.adt)
    (x : M) (K k : ℝ) (hK : 0 ≤ K) (kq : D.aah 0 x ≤ K)
    (W : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) → ℝ) :
    let b := g.orthonormalBasis x
    let Ric := fun e a => D.e4 x (b e) (b a)
    (∑ e, ∑ a, ∑ b,
      (((Ric e a + k * (if e = a then 1 else 0)) * W b -
        W a * (Ric e b + k * (if e = b then 1 else 0))) / 2) ^ 2) ≤
      (2 * (n : ℝ) ^ 4 * K ^ 2 + 2 * n * k ^ 2) * ∑ a, (W a) ^ 2 := by
  classical
  let b := g.orthonormalBasis x
  have hdim : Module.finrank ℝ (Qc (𝓡 n) x) = n := by
    unfold TangentSpace
    simp
  have hb (i : Fin (Module.finrank ℝ (Qc (𝓡 n) x))) :
      g.cV x (b i) = 1 := by
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change Real.sqrt (inner ℝ (b i) (b i)) = 1
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one]
    norm_num
  have m5 (e a : Fin (Module.finrank ℝ (Qc (𝓡 n) x))) :
      |D.e4 x (b e) (b a)| ≤ (n : ℝ) * K := by
    have h := D.fkP hD x (b e) (b a)
    simp only [hb, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left kq (Nat.cast_nonneg n))
  have h := wz8 (fun e a => D.e4 x (b e) (b a))
    W ((n : ℝ) * K) k (mul_nonneg (Nat.cast_nonneg n) hK) m5
  simp only [Fintype.card_fin, hdim] at h
  convert h using 1
  ring
lemma wyT
    (D : aO g) (hD : D.adt)
    (x : M) (K k ψ : ℝ) (hK : 0 ≤ K) (kq : D.aah 0 x ≤ K)
    (hψ : 0 ≤ ψ)
    (W : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) → ℝ) :
    let b := g.orthonormalBasis x
    let Ric := fun e a => D.e4 x (b e) (b a);
    -(4 * (n : ℝ) ^ 4 * K ^ 2 + 4 * n * k ^ 2) * ψ * (∑ a, (W a) ^ 2) ≤
      -2 * ψ * (∑ e, ∑ a, ∑ b,
        (((Ric e a + k * (if e = a then 1 else 0)) * W b -
          W a * (Ric e b + k * (if e = b then 1 else 0))) / 2) ^ 2) := by
  dsimp only
  have h := mul_le_mul_of_nonpos_left
    (wz9 D hD x K k hK kq W)
    (show -2 * ψ ≤ 0 by linarith)
  convert h using 1
  · rfl
  · ring
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle BigOperators
namespace Poincare.bY.ad8
private lemma pmp
    {I : Type*} [Fintype I] (W : I → ℝ) :
    (∑ i, |W i|) ≤ Fintype.card I * Real.sqrt (∑ i, (W i) ^ 2) := by
  classical
  calc
    _ ≤ ∑ _i : I, Real.sqrt (∑ i, (W i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [sq_abs, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (W j)) (Finset.mem_univ i)
    _ = _ := by simp
private lemma pmq
    {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (U : I → ℝ) (W : J → ℝ) (C : ℝ)
    (hA : ∀ i j, |A i j| ≤ C) :
    |∑ i, ∑ j, A i j * U i * W j| ≤ C * (∑ i, |U i|) * ∑ j, |W j| := by
  calc
    _ ≤ ∑ i, |∑ j, A i j * U i * W j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j * U i * W j| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, C * |U i| * |W j| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul]
universe u
open PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem wAa
    (D : aO g) (hD : D.adt)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : M) (kq : D.aaO x)
    (U : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) →
      Fin (Module.finrank ℝ (Qc (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) → ℝ)
    (hU : ∀ i j, U i j = -U j i) :
    let b := g.orthonormalBasis x
    let C := 2 * (n : ℝ) ^ 4 * D.aah 2 x +
      3 * (n : ℝ) ^ 5 * (D.aah 0 x) ^ 2 +
      4 * (n : ℝ) ^ 4 * D.aah 1 x;
    -C * (Real.sqrt (∑ i, (W i) ^ 2)) ^ 2 -
      C * Real.sqrt (∑ i, ∑ j, (U i j) ^ 2) * Real.sqrt (∑ i, (W i) ^ 2) ≤
        (∑ i, ∑ j, aLs D τ x (b i) (b j) * W i * W j) +
        2 * (∑ i, ∑ j, ∑ k, akR D x (b i) (b j) (b k) * U i j * W k) +
        (∑ i, ∑ j, ∑ k, ∑ l, D.jW x (b i) (b j) (b k) (b l) *
          U i j * U k l) := by
  classical
  let I := Fin (Module.finrank ℝ (Qc (𝓡 n) x))
  let b := g.orthonormalBasis x
  let CM := 2 * (n : ℝ) ^ 2 * D.aah 2 x +
    3 * (n : ℝ) ^ 3 * (D.aah 0 x) ^ 2
  let CP := 2 * (n : ℝ) * D.aah 1 x
  let B : I → I → ℝ := fun i j => aLs D τ x (b i) (b j) -
    D.e4 x (b i) (b j) / (2 * τ)
  let u := Real.sqrt (∑ i, ∑ j, (U i j) ^ 2)
  let w := Real.sqrt (∑ i, (W i) ^ 2)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have h₁ : 0 ≤ D.aah 1 x := Real.sqrt_nonneg _
  have h₂ : 0 ≤ D.aah 2 x := Real.sqrt_nonneg _
  have hCM : 0 ≤ CM := by dsimp [CM]; positivity
  have hCP : 0 ≤ CP := by dsimp [CP]; positivity
  have hdim : Module.finrank ℝ (Qc (𝓡 n) x) = n := by
    unfold TangentSpace
    simp
  have hb (i : I) : g.cV x (b i) = 1 := by
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change Real.sqrt (inner ℝ (b i) (b i)) = 1
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one]
    norm_num
  have hB (i j : I) : |B i j| ≤ CM := by
    simpa only [B, CM, hb, mul_one] using
      plS D hD τ x (b i) (b j)
  have hP (i j k : I) : |akR D x (b i) (b j) (b k)| ≤ CP := by
    simpa only [CP, hb, mul_one] using
      plR D hD x (b i) (b j) (b k)
  have hW : (∑ i, |W i|) ≤ (n : ℝ) * w := by
    simpa only [Fintype.card_fin, hdim, w] using pmp W
  have hUs : (∑ i, ∑ j, |U i j|) ≤ (n : ℝ) ^ 2 * u := by
    simpa only [Fintype.sum_prod_type, Fintype.card_prod, I, Fintype.card_fin,
      hdim, Nat.cast_mul, ← pow_two, Nat.cast_pow, u] using
      pmp (fun ij : I × I => U ij.1 ij.2)
  have jtX : |∑ i, ∑ j, B i j * W i * W j| ≤ CM * (n : ℝ) ^ 2 * w ^ 2 := by
    have h := pmq B W W CM hB
    have hprod := mul_le_mul hW hW (Finset.sum_nonneg (fun i _ => abs_nonneg _))
      (by positivity)
    have hc := mul_le_mul_of_nonneg_left hprod hCM
    nlinarith only [h, hc]
  have wAb : |∑ i, ∑ j, ∑ k, akR D x (b i) (b j) (b k) * U i j * W k| ≤
      CP * (n : ℝ) ^ 3 * u * w := by
    have h := pmq
      (fun ij : I × I => fun k => akR D x (b ij.1) (b ij.2) (b k))
      (fun ij => U ij.1 ij.2) W CP (fun ij k => hP ij.1 ij.2 k)
    simp only [Fintype.sum_prod_type] at h
    have hprod := mul_le_mul hUs hW (Finset.sum_nonneg (fun i _ => abs_nonneg _))
      (by positivity)
    have hc := mul_le_mul_of_nonneg_left hprod hCP
    nlinarith only [h, hc]
  let R : I → I → I → I → ℝ := fun i j k l => D.jW x (b i) (b j) (b k) (b l)
  have hlast : ∀ i j k l, R i j k l = -R i j l k :=
    fun i j k l => (hD.2.2.2.1 x (b i) (b j) (b k) (b l)).1
  have hpair : ∀ i j k l, R i j k l = R k l i j :=
    fun i j k l => (hD.2.2.2.1 x (b i) (b j) (b k) (b l)).2.1
  have fO : ∀ i j k l, R i j k l = -R j i k l := by
    intro i j k l
    rw [hpair, hlast, hpair k l j i]
  have hop : ∀ A : I → I → ℝ, (∀ i j, A i j = -A j i) →
      0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * A i j * A k l := by
    intro A hA
    simpa only [aO.bVG, R, b,
      mul_comm, mul_left_comm, mul_assoc] using kq A hA
  have m5 := Poincare.Geometry.avP.Operator.kHY R
    (fun i j => D.e4 x (b i) (b j)) fO hlast (fun _ _ => rfl) W hop
  have wAc : 0 ≤ (∑ i, ∑ j, D.e4 x (b i) (b j) * W i * W j) / (2 * τ) :=
    div_nonneg m5 (by positivity)
  have wAd : (∑ i, ∑ j, aLs D τ x (b i) (b j) * W i * W j) =
      (∑ i, ∑ j, B i j * W i * W j) +
        (∑ i, ∑ j, D.e4 x (b i) (b j) * W i * W j) / (2 * τ) := by
    simp only [B, sub_mul, Finset.sum_sub_distrib, Finset.sum_div,
      div_mul_eq_mul_div]
    ring
  have hR := hop U hU
  have daA := (abs_le.mp jtX).1
  have jBE := (abs_le.mp wAb).1
  have pmr : 0 ≤ CM * (n : ℝ) ^ 2 * u * w := by positivity
  have pms : 0 ≤ 2 * CP * (n : ℝ) ^ 3 * w ^ 2 := by positivity
  dsimp only
  change _ ≤ (∑ i, ∑ j, aLs D τ x (b i) (b j) * W i * W j) + _ + _
  rw [wAd]
  dsimp only [CM, CP, u, w, R] at daA jBE pmr pms hR
  nlinarith only [daA, jBE, pmr, pms, wAc, hR]
theorem wzE
    (D : aO g) (hD : D.adt)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : M) (kq : D.aaO x)
    {K : ℝ} (hK : ∀ j ≤ 2, D.aah j x ≤ K)
    (U : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) →
      Fin (Module.finrank ℝ (Qc (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) → ℝ)
    (hU : ∀ i j, U i j = -U j i) :
    let b := g.orthonormalBasis x
    let C := 6 * (n : ℝ) ^ 4 * K + 3 * (n : ℝ) ^ 5 * K ^ 2;
    -C * (Real.sqrt (∑ i, (W i) ^ 2)) ^ 2 -
      C * Real.sqrt (∑ i, ∑ j, (U i j) ^ 2) * Real.sqrt (∑ i, (W i) ^ 2) ≤
        (∑ i, ∑ j, aLs D τ x (b i) (b j) * W i * W j) +
        2 * (∑ i, ∑ j, ∑ k, akR D x (b i) (b j) (b k) * U i j * W k) +
        (∑ i, ∑ j, ∑ k, ∑ l, D.jW x (b i) (b j) (b k) (b l) *
          U i j * U k l) := by
  have hK₀ := hK 0 (by decide)
  have hK₁ := hK 1 (by decide)
  have hK₂ := hK 2 (by decide)
  have hnonneg : 0 ≤ D.aah 0 x := Real.sqrt_nonneg _
  have b4k : 0 ≤ K := hnonneg.trans hK₀
  have hC : 2 * (n : ℝ) ^ 4 * D.aah 2 x +
      3 * (n : ℝ) ^ 5 * (D.aah 0 x) ^ 2 +
      4 * (n : ℝ) ^ 4 * D.aah 1 x ≤
        6 * (n : ℝ) ^ 4 * K + 3 * (n : ℝ) ^ 5 * K ^ 2 := by
    calc
      _ ≤ 2 * (n : ℝ) ^ 4 * K + 3 * (n : ℝ) ^ 5 * K ^ 2 +
          4 * (n : ℝ) ^ 4 * K := by gcongr
      _ = _ := by ring
  have h := wAa D hD hτ x kq U W hU
  dsimp only at h ⊢
  apply le_trans _ h
  apply sub_le_sub
  · exact mul_le_mul_of_nonneg_right (neg_le_neg hC) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma wyw
    (D : aO g) (hD : D.adt)
    (x : M) (v : Qc (𝓡 n) x) :
    (∑ i, D.j7 D.v9 x
      ![g.orthonormalBasis x i, v, g.orthonormalBasis x i]) =
      mvfderiv (𝓡 n) D.aF x v / 2 := by
  rw [← D.e9n hD x v]
  simp_rw [D.fDj hD]
  exact kIT
    (fun a b c d e => D.j7 D.wX x ![a, b, c, d, e])
    (g.orthonormalBasis x)
    (D.dMu hD x)
    (D.eHH hD x)
    (D.glE hD x) v
lemma wyx
    (D : aO g) (hD : D.adt)
    (x : M) (u v : Qc (𝓡 n) x) :
    (∑ i, D.j7 (D.j7 D.v9) x
      ![u, g.orthonormalBasis x i, g.orthonormalBasis x i, v]) =
      D.k8 D.aF x u v / 2 := by
  let A := D.j7 D.v9
  have hA := hD.2.2.1 2 D.v9 hD.2.1
  have htrace : g.ak7 A =
      fun y z => mvfderiv (𝓡 n) D.aF y (z 0) / 2 := by
    funext y z
    have hz : z = ![z 0] := by ext i; fin_cases i; rfl
    rw [hz]
    change (∑ i, A y ![g.orthonormalBasis y i, g.orthonormalBasis y i, z 0]) = _
    calc
      _ = ∑ i, D.j7 D.v9 y
          ![g.orthonormalBasis y i, z 0, g.orthonormalBasis y i] :=
        Finset.sum_congr rfl fun i _ =>
          D.cPG hD y _ _ _
      _ = _ := D.wyw hD y (z 0)
  have h := D.cq1 hA x u ![v]
  change D.j7 (g.ak7 A) x ![u, v] = _ at h
  rw [htrace] at h
  simp only [Matrix.Fin.cons_vecCons] at h
  rw [← h]
  simp [j7, k8, axg,
    bsq, div_eq_mul_inv, mul_comm, mul_sub]
lemma wyy
    (D : aO g) (hD : D.adt)
    (x : M) (u v : Qc (𝓡 n) x) :
    let b := g.orthonormalBasis x
    (∑ i, D.j7 (D.j7 D.v9) x
      ![b i, u, b i, v]) =
      D.k8 D.aF x u v / 2 +
        (∑ i, D.e4 x u (b i) * D.e4 x (b i) v) -
        ∑ i, ∑ j, D.jW x (b i) u (b j) v * D.e4 x (b i) (b j) := by
  let b := g.orthonormalBasis x
  have fO (a c d e : Qc (𝓡 n) x) :
      D.jW x a c d e = -D.jW x c a d e := by
    rw [(hD.2.2.2.1 x a c d e).2.1, (hD.2.2.2.1 x d e a c).1,
      (hD.2.2.2.1 x d e c a).2.1]
  have hleft (i) : D.e4 x (D.curvature x (b i) u (b i)) v =
      ∑ j, D.jW x (b i) u (b j) (b i) * D.e4 x (b j) v := by
    have h := D.epn hD.2.1 x ![b i, v] 0 (b i) u (b i)
    have hu (w : Qc (𝓡 n) x) : Function.update ![b i, v] 0 w = ![w, v] := by
      ext k; fin_cases k <;> simp
    simpa only [hu, v9, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hright (i) : D.e4 x (b i) (D.curvature x (b i) u v) =
      ∑ j, D.jW x (b i) u (b j) v * D.e4 x (b i) (b j) := by
    have h := D.epn hD.2.1 x ![b i, v] 1 (b i) u v
    have hu (w : Qc (𝓡 n) x) : Function.update ![b i, v] 1 w = ![b i, w] := by
      ext k; fin_cases k <;> simp
    simpa only [hu, v9, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have wyz : (∑ i, D.e4 x (D.curvature x (b i) u (b i)) v) =
      -(∑ j, D.e4 x u (b j) * D.e4 x (b j) v) := by
    simp_rw [hleft]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul]
    have hc : (∑ i, D.jW x (b i) u (b j) (b i)) = -D.e4 x u (b j) := by
      simp_rw [fO (b _) u]
      rw [Finset.sum_neg_distrib]
      rfl
    rw [hc, neg_mul]
  have hcomm := congrArg (fun f : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) → ℝ =>
    ∑ i, f i) (funext fun i =>
      D.kPF hD.2.1 x (b i) u (b i) v)
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, v9,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hcomm
  rw [wyz] at hcomm
  simp_rw [hright] at hcomm
  have hdiv := D.wyx hD x u v
  dsimp only at ⊢
  dsimp only [b] at hcomm
  linarith only [hcomm, hdiv]
end PoincareMT.aO
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem jMR
    (D : aO g) (hD : D.adt)
    (τ : ℝ) (x : M) (u v : Qc (𝓡 n) x) :
    let b := g.orthonormalBasis x
    aLs D τ x u v =
      (∑ i, D.j7
        (fun y z => akR D y (z 0) (z 1) (z 2)) x ![b i, b i, u, v]) +
        (∑ i, ∑ j, D.jW x (b i) u (b j) v * D.e4 x (b i) (b j)) +
        D.e4 x u v / (2 * τ) := by
  dsimp only
  simp_rw [jMQ D hD]
  rw [Finset.sum_sub_distrib, D.wyy hD]
  simp only [aLs, aO.agS,
    aO.aaC, Matrix.Fin.cons_vecCons]
  ring
end Poincare.bY.ad8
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
lemma wz6
    (D : aO g) (hD : D.adt)
    (x : M) (p a b c : Qc (𝓡 n) x) :
    let e := g.orthonormalBasis x
    let P : r6 n M 3 := fun y z => akR D y (z 0) (z 1) (z 2)
    D.j7 (fkT D) x ![p, a, b, c] =
      2 * (∑ i, ∑ j, (D.j7 D.wX x ![p, a, e i, b, e j] *
        akR D x (e i) (e j) c + D.jW x a (e i) b (e j) *
        D.j7 P x ![p, e i, e j, c])) +
      2 * (∑ i, ∑ j, (D.j7 D.wX x ![p, a, e i, c, e j] *
        akR D x (e i) b (e j) + D.jW x a (e i) c (e j) *
        D.j7 P x ![p, e i, b, e j])) +
      2 * (∑ i, ∑ j, (D.j7 D.wX x ![p, b, e i, c, e j] *
        akR D x a (e i) (e j) + D.jW x b (e i) c (e j) *
        D.j7 P x ![p, a, e i, e j])) -
      2 * (∑ i, ∑ j, (D.j7 D.v9 x ![p, e i, e j] *
        D.j7 D.wX x ![e i, a, b, c, e j] +
        D.e4 x (e i) (e j) * D.j7
          (D.j7 D.wX) x ![p, e i, a, b, c, e j])) := by
  let P : r6 n M 3 := fun y z => akR D y (z 0) (z 1) (z 2)
  let A : r6 n M 3 := fun y z =>
    ∑ i, ∑ j, D.jW y (z 0) (g.orthonormalBasis y i) (z 1)
      (g.orthonormalBasis y j) * P y ![g.orthonormalBasis y i, g.orthonormalBasis y j, z 2]
  let B : r6 n M 3 := fun y z =>
    ∑ i, ∑ j, D.jW y (z 0) (g.orthonormalBasis y i) (z 2)
      (g.orthonormalBasis y j) * P y ![g.orthonormalBasis y i, z 1, g.orthonormalBasis y j]
  let C : r6 n M 3 := fun y z =>
    ∑ i, ∑ j, D.jW y (z 1) (g.orthonormalBasis y i) (z 2)
      (g.orthonormalBasis y j) * P y ![z 0, g.orthonormalBasis y i, g.orthonormalBasis y j]
  let Q : r6 n M 3 := fun y z =>
    ∑ i, ∑ j, D.v9 y ![g.orthonormalBasis y i, g.orthonormalBasis y j] *
      D.j7 D.wX y
        ![g.orthonormalBasis y i, z 0, z 1, z 2, g.orthonormalBasis y j]
  have hP := dDD D hD
  have hA : vX A := D.kWb hD hP
  have hB : vX B := D.tAX hD hP
  have hC : vX C := D.tAZ hD hP
  have hQ : vX Q :=
    D.tAR hD.2.1 (hD.2.2.1 _ _ hD.1)
  have heq : fkT D = fun y z => 2 * A y z + 2 * B y z + 2 * C y z - 2 * Q y z := rfl
  rw [heq, D.cYN
    (((hA.const_mul 2).add (hB.const_mul 2)).add (hC.const_mul 2)) (hQ.const_mul 2),
    D.crw ((hA.const_mul 2).add (hB.const_mul 2)) (hC.const_mul 2),
    D.crw (hA.const_mul 2) (hB.const_mul 2),
    D.d41 hA, D.d41 hB,
    D.d41 hC, D.d41 hQ]
  dsimp only [A, B, C, Q]
  rw [D.kWc hD hP,
    D.tAY hD hP,
    D.tA0 hD hP,
    D.tAW hD.2.1 (hD.2.2.1 _ _ hD.1)]
  rfl
end Poincare.bY.ad8
end
section
open Set Filter Metric Poincare.Gluing
open scoped Topology NNReal
namespace PoincareMT.adN
theorem bv5.wvY
    {ι : Type*} {n : ℕ}
    {U : ι → Set (Qa ℝ (Fin n))} {hU : ∀ i, IsOpen (U i)}
    [∀ i, Nonempty (Piece U i)]
    {O : avO (fun i => Piece U i)}
    {M : ℕ → Type*} [∀ k, MetricSpace (M k)]
    {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j, Je
      (fun k (p : Piece U i × Piece U j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
    (hrel : ∀ i j (x : Piece U i) (y : Piece U j),
      O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0)
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    {F : ∀ k, Quotient O.setoid → M k} {V : Set (Quotient O.setoid)}
    (h : bv5 U hU O e F V) (hV : IsOpen V)
    (hF : ∀ᶠ k in atTop, Topology.IsOpenEmbedding (fun z : V => F k z))
    {i : ι} {x : Piece U i} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hcompact : Qi (closedBall x r))
    (hKV : O.include i '' closedBall x r ⊆ V)
    (jG : ∀ k y, y ∈ closedBall x r → c * dist y x ≤ dist (e k i y) (e k i x))
    (hconn : ∀ k, IsPreconnected (ball (e k i x) (c * r / 2))) :
    ∀ᶠ k in atTop, ball (e k i x) (c * r / 2) ⊆
      (F k ∘ O.include i) '' ball x r := by
  have hcont : ∀ᶠ k in atTop, Qo (F k ∘ O.include i) (closedBall x r) := by
    filter_upwards [hF] with k hk
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hk.continuous.comp
      (((O.buM i).continuous.comp continuous_subtype_val).subtype_mk
        (fun y : closedBall x r => hKV (mem_image_of_mem _ y.property)))
  have hopen : ∀ᶠ k in atTop, IsOpen ((F k ∘ O.include i) '' ball x r) := by
    filter_upwards [hF] with k hk
    let j : ball x r → V := fun y =>
      ⟨O.include i y, hKV (mem_image_of_mem _ (ball_subset_closedBall y.property))⟩
    have hj : IsOpenMap j :=
      ((O.buM i).isOpenMap.domRestrict isOpen_ball).subtype_mk _
    have heq : range ((fun z : V => F k z) ∘ j) = (F k ∘ O.include i) '' ball x r := by
      ext z
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y, y.property, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, rfl⟩
    rw [← heq]
    exact (hk.isOpenMap.comp hj).isOpen_range
  exact wvW hr hc hcompact hcont hopen
    jG (h.ipr hD hrel L he hV i hcompact hKV) hconn
end PoincareMT.adN
end
section
open Set Filter Metric Poincare.Gluing
open scoped Topology NNReal
namespace PoincareMT.adN
theorem bv5.wvU
    {ι : Type*} {n : ℕ}
    {U : ι → Set (Qa ℝ (Fin n))} {hU : ∀ i, IsOpen (U i)}
    [∀ i, Nonempty (Piece U i)]
    {O : avO (fun i => Piece U i)}
    {M : ℕ → Type*} [∀ k, MetricSpace (M k)]
    {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j, Je
      (fun k (p : Piece U i × Piece U j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
    (hrel : ∀ i j (x : Piece U i) (y : Piece U j),
      O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0)
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    {F : ∀ k, Quotient O.setoid → M k} {V : Set (Quotient O.setoid)}
    (h : bv5 U hU O e F V) (hV : IsOpen V)
    {Y : Type*} [MetricSpace Y]
    (f : Quotient O.setoid → Y) (hf : Topology.IsOpenEmbedding f)
    (hreal : ∀ i j (x : Piece U i) (y : Piece U j),
      dist (f (O.include i x)) (f (O.include j y)) = D i j (x, y))
    {K : Set (Quotient O.setoid)} (hK : Qi K) (hKV : K ⊆ V) :
    Qq
      (fun k (p : Quotient O.setoid × Quotient O.setoid) => dist (F k p.1) (F k p.2))
      (fun p => dist (f p.1) (f p.2)) atTop (K ×ˢ K) := by
  let : T2Space (Quotient O.setoid) := hf.isEmbedding.t2Space
  let : ∀ i, Ja (Piece U i) := fun i => (hU i).locallyCompactSpace
  obtain ⟨s, C, hC, hcover⟩ := gD0 O hK hK.isClosed
  have hCV (a : Σ i, Piece U i) (ha : a ∈ s) : O.include a.1 '' C a ⊆ V := by
    intro x hx
    apply hKV
    rw [← hcover]
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, hx⟩⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have yJ := s.eventually_all.mpr fun a ha => Metric.tendstoUniformlyOn_iff.mp
    (h.ipr hD hrel L he hV a.1 (hC a ha) (hCV a ha))
      (ε / 3) (by positivity)
  have hdist := s.eventually_all.mpr fun a ha => s.eventually_all.mpr fun b hb =>
    ips hD (C a ×ˢ C b)
      ((hC a ha).prod (hC b hb)) (show 0 < ε / 3 by positivity)
  filter_upwards [yJ, hdist] with k d8x fkL p hp
  obtain ⟨a, ha, x, hx, hpx⟩ := by
    simpa only [← hcover, mem_iUnion, exists_prop, mem_image] using hp.1
  obtain ⟨b, hb, y, hy, hpy⟩ := by
    simpa only [← hcover, mem_iUnion, exists_prop, mem_image] using hp.2
  have iJ (a : Σ i, Piece U i) (ha : a ∈ s) (x : Piece U a.1) (hx : x ∈ C a) :
      dist (F k (O.include a.1 x)) (e k a.1 x) < ε / 3 := by
    simpa only [dist_zero_left, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using
      d8x a ha x hx
  have mD : dist (D a.1 b.1 (x, y)) (dist (e k a.1 x) (e k b.1 y)) < ε / 3 := by
    simpa only [Real.dist_eq, abs_sub_comm] using fkL a ha b hb (x, y) ⟨hx, hy⟩
  rw [← hpx, ← hpy, hreal]
  calc
    dist (D a.1 b.1 (x, y)) (dist (F k (O.include a.1 x)) (F k (O.include b.1 y))) ≤
        dist (D a.1 b.1 (x, y)) (dist (e k a.1 x) (e k b.1 y)) +
        dist (dist (e k a.1 x) (e k b.1 y))
          (dist (F k (O.include a.1 x)) (F k (O.include b.1 y))) := dist_triangle _ _ _
    _ ≤ dist (D a.1 b.1 (x, y)) (dist (e k a.1 x) (e k b.1 y)) +
        (dist (F k (O.include a.1 x)) (e k a.1 x) +
          dist (F k (O.include b.1 y)) (e k b.1 y)) := by
      gcongr
      simpa only [dist_comm] using dist_dist_dist_le
        (e k a.1 x) (e k b.1 y) (F k (O.include a.1 x)) (F k (O.include b.1 y))
    _ < ε := by linarith [iJ a ha x hx, iJ b hb y hy]
end PoincareMT.adN
end
section
open Set Filter Metric Poincare.Gluing
open scoped Topology NNReal
namespace PoincareMT.adN
theorem bv5.wvZ
    {ι : Type*} {n : ℕ}
    {U : ι → Set (Qa ℝ (Fin n))} {hU : ∀ i, IsOpen (U i)}
    [∀ i, Nonempty (Piece U i)]
    {O : avO (fun i => Piece U i)}
    {M : ℕ → Type*} [∀ k, MetricSpace (M k)]
    {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j, Je
      (fun k (p : Piece U i × Piece U j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
    (hrel : ∀ i j (x : Piece U i) (y : Piece U j),
      O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0)
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    {F : ∀ k, Quotient O.setoid → M k} {V : Set (Quotient O.setoid)}
    (h : bv5 U hU O e F V) (hV : IsOpen V)
    (p : ∀ k, M k) (ρ : Quotient O.setoid → ℝ)
    (ads : ∀ i C, Qi C → O.include i '' C ⊆ V →
      Qq (fun k x => dist (p k) (e k i x))
        (fun x => ρ (O.include i x)) atTop C)
    {K : Set (Quotient O.setoid)} (hK : Qi K) (aB9 : IsClosed K)
    (hKV : K ⊆ V) :
    Qq (fun k x => dist (p k) (F k x)) ρ atTop K := by
  let : ∀ i, Ja (Piece U i) := fun i => (hU i).locallyCompactSpace
  obtain ⟨s, C, hC, hcover⟩ := gD0 O hK aB9
  have hCV (a : Σ i, Piece U i) (ha : a ∈ s) : O.include a.1 '' C a ⊆ V := by
    intro x hx
    apply hKV
    rw [← hcover]
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, hx⟩⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have yJ := s.eventually_all.mpr fun a ha => Metric.tendstoUniformlyOn_iff.mp
    (h.ipr hD hrel L he hV a.1 (hC a ha) (hCV a ha))
      (ε / 2) (by positivity)
  have hrad := s.eventually_all.mpr fun a ha => Metric.tendstoUniformlyOn_iff.mp
    (ads a.1 (C a) (hC a ha) (hCV a ha)) (ε / 2) (by positivity)
  filter_upwards [yJ, hrad] with k d8x wv0 x hx
  obtain ⟨a, ha, y, hy, hxy⟩ := by
    simpa only [← hcover, mem_iUnion, exists_prop, mem_image] using hx
  rw [← hxy]
  have iJ : dist (F k (O.include a.1 y)) (e k a.1 y) < ε / 2 := by
    simpa only [dist_zero_left, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using
      d8x a ha y hy
  calc
    dist (ρ (O.include a.1 y)) (dist (p k) (F k (O.include a.1 y))) ≤
        dist (ρ (O.include a.1 y)) (dist (p k) (e k a.1 y)) +
        dist (dist (p k) (e k a.1 y)) (dist (p k) (F k (O.include a.1 y))) :=
      dist_triangle _ _ _
    _ ≤ dist (ρ (O.include a.1 y)) (dist (p k) (e k a.1 y)) +
        dist (F k (O.include a.1 y)) (e k a.1 y) := by
      gcongr
      simpa only [dist_self, zero_add, dist_comm] using
        dist_dist_dist_le (p k) (e k a.1 y) (p k) (F k (O.include a.1 y))
    _ < ε := by linarith [wv0 a ha y hy]
end PoincareMT.adN
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.al3
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem lJd
    {n : ℕ} {C : ℕ → d5.{0} n} {J : ℕ → Set ℝ}
    (F : ∀ k, bY n (C k).carrier (J k)) {p : ∀ k, (C k).carrier} {T : ℝ}
    (G : al3 C (fun k => (F k).metric) p T)
    (hT : 0 < T)
    (htime : ∀ a b : ℝ, b < T → ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (arc : ∀ k, ℝ → (C k).carrier) (hbase : ∀ k, arc k 0 = p k)
    (hdist : ∀ s t : ℝ, Tendsto (fun k =>
      (((F k).metric 0).edist (arc k s) (arc k t)).toReal) atTop (𝓝 |s - t|)) :
    letI := G.f9.aTE (G.m4.metric 0)
    ∃ gamma : ℝ → G.f9.carrier, Isometry gamma ∧ gamma 0 = G.base := by
  obtain ⟨a, b, ha, hb, hbT, _⟩ := cmY hT
    isCompact_singleton (singleton_subset_iff.mpr hT)
  obtain ⟨N, hN⟩ := dpi
    (G.ahP.tendsto_atTop.eventually (htime a b hbT))
  let W := G.window F (ha.trans hb) hbT.le N hN
  have hcover := W.lI8 ⟨ha, hb⟩ hcomplete
  obtain ⟨gamma, hi, hzero, _⟩ := W.lJd
    ⟨ha, hb⟩ hcover (fun k => arc (G.subsequence (k + N)))
    (fun k => hbase (G.subsequence (k + N)))
    (fun s t => (hdist s t).comp
      (G.ahP.tendsto_atTop.comp (tendsto_add_atTop_nat N)))
  exact ⟨gamma, hi, hzero⟩
end PoincareMT.al3
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle ENNReal
private theorem wyf
    {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    [Ql X] [Qs X] [Ql Y] [Qs Y]
    {f : X → Y} {C : NNReal} (hf : AntilipschitzWith C f) (n : ℕ) (s : Set X) :
    Measure.euclideanHausdorffMeasure n s ≤
      (C : ℝ≥0∞) ^ n * Measure.euclideanHausdorffMeasure n (f '' s) := by
  have h := hf.le_hausdorffMeasure_image (Nat.cast_nonneg n : (0 : ℝ) ≤ n) s
  rw [ENNReal.rpow_natCast] at h
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul]
  exact (mul_le_mul_right h _).trans_eq (by ac_rfl)
private theorem wyg
    {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    [Ql X] [Qs X] [Ql Y] [Qs Y]
    (n : ℕ) (f : X → Y) (p : X) (q : Y) {A C : ℝ}
    (hA : 0 < A) (hC : 0 < C) (hp : f p = q)
    (hbound : ∀ x ∈ Metric.eball p (ENNReal.ofReal A),
      ∀ y ∈ Metric.eball p (ENNReal.ofReal A),
      edist (f x) (f y) ≤ ENNReal.ofReal C * edist x y ∧
        edist x y ≤ ENNReal.ofReal C * edist (f x) (f y)) :
    Measure.euclideanHausdorffMeasure n (Metric.eball p (ENNReal.ofReal A)) ≤
      ENNReal.ofReal C ^ n *
        Measure.euclideanHausdorffMeasure n (Metric.eball q (ENNReal.ofReal (C * A))) := by
  let B := Metric.eball p (ENNReal.ofReal A)
  let F : B → Y := fun x => f x.val
  let Cn : NNReal := ⟨C, hC.le⟩
  have hcoe : (Cn : ℝ≥0∞) = ENNReal.ofReal C := ENNReal.coe_nnreal_eq Cn
  have hanti : AntilipschitzWith Cn F := by
    intro x y
    change edist x.val y.val ≤ (Cn : ℝ≥0∞) *
      edist (f x.val) (f y.val)
    rw [hcoe]
    exact (hbound x.val x.property y.val y.property).2
  have himage : F '' (univ : Set B) ⊆ Metric.eball q (ENNReal.ofReal (C * A)) := by
    rintro z ⟨x, _, rfl⟩
    have hmem : p ∈ B := Metric.mem_eball_self (ENNReal.ofReal_pos.mpr hA)
    have h := (hbound x.val x.property p hmem).1
    rw [hp] at h
    apply h.trans_lt
    rw [ENNReal.ofReal_mul hC.le]
    exact (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hC).ne'
      ENNReal.ofReal_ne_top) x.property
  have h := wyf hanti n univ
  have hsource : Measure.euclideanHausdorffMeasure n (univ : Set B) =
      Measure.euclideanHausdorffMeasure n B := by
    simpa only [Subtype.range_coe, image_univ] using
      (isometry_subtype_coe.euclideanHausdorffMeasure_image (univ : Set B)).symm
  rw [hsource] at h
  rw [hcoe] at h
  exact h.trans (mul_le_mul_right (measure_mono himage) _)
namespace PoincareMT.d5
noncomputable def dTG {n : ℕ} (C : d5 n) (g : C.metric) :
    @Measure C.carrier C.measurableSpace :=
  letI : Qb C.carrier := C.topologicalSpace
  letI : Ql C.carrier := C.measurableSpace
  letI : Qs C.carrier := C.borelSpace
  letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  letI : T3Space C.carrier := C.t3Space
  g.e6
end PoincareMT.d5
namespace PoincareMT.adL
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
theorem plH
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    (hcomplete : G.f9.aio (G.m4.w9 0))
    {A C : ℝ} (hA : 0 < A) (hC : 1 < C) (hC2 : C < 2) :
    ∀ᶠ k in atTop,
      (S.carrier (G.subsequence k)).dTG
          ((S.flow (G.subsequence k)).w9 0) ((S.flow (G.subsequence k)).azx A) ≤
        ENNReal.ofReal C ^ n * G.f9.dTG
          (G.m4.w9 0) (G.m4.azx (C * A)) := by
  have hcover := G.lI8 hT hcomplete
  filter_upwards [G.lI3
    hT hcover hA hC hC2] with k hk
  let : Qb G.f9.carrier := G.f9.topologicalSpace
  let : Ql G.f9.carrier := G.f9.measurableSpace
  let : Qs G.f9.carrier := G.f9.borelSpace
  let : Qd (Qa ℝ (Fin n)) G.f9.carrier := G.f9.chartedSpace
  let : Qe (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  let : EMetricSpace G.f9.carrier :=
    G.f9.bck (G.m4.w9 0)
  let : Qs G.f9.carrier := G.f9.borelSpace
  let Q := S.carrier (G.subsequence k)
  let : Qb Q.carrier := Q.topologicalSpace
  let : Ql Q.carrier := Q.measurableSpace
  let : Qs Q.carrier := Q.borelSpace
  let : Qd (Qa ℝ (Fin n)) Q.carrier := Q.chartedSpace
  let : Qe (𝓡 n) ∞ Q.carrier := Q.isManifold
  let : EMetricSpace Q.carrier := Q.bck ((S.flow (G.subsequence k)).w9 0)
  let : Qs Q.carrier := Q.borelSpace
  let inv := fun z => ((G.embedding k).inverse (0, z)).2
  have hbase : inv (S.flow (G.subsequence k)).base = G.m4.base := by
    rw [show (S.flow (G.subsequence k)).base =
      ((G.embedding k).toFun (0, G.m4.base)).2 from
        (congrArg Prod.snd (G.ay7 k)).symm]
    exact (G.embedding k).gD3 hT (G.a1H k)
  have in6 : (S.flow (G.subsequence k)).azx A =
      Metric.eball (S.flow (G.subsequence k)).base (ENNReal.ofReal A) := by
    ext x
    change edist (S.flow (G.subsequence k)).base x < ENNReal.ofReal A ↔
      edist x (S.flow (G.subsequence k)).base < ENNReal.ofReal A
    rw [edist_comm]
  have fkG : G.m4.azx (C * A) =
      Metric.eball G.m4.base (ENNReal.ofReal (C * A)) := by
    ext x
    change edist G.m4.base x < ENNReal.ofReal (C * A) ↔
      edist x G.m4.base < ENNReal.ofReal (C * A)
    rw [edist_comm]
  change Measure.euclideanHausdorffMeasure n ((S.flow (G.subsequence k)).azx A) ≤
    ENNReal.ofReal C ^ n * Measure.euclideanHausdorffMeasure n (G.m4.azx (C * A))
  rw [in6, fkG]
  apply wyg n inv _ _ hA
    (zero_lt_one.trans hC) hbase
  simpa only [in6] using hk
theorem ioO
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    (hcomplete : G.f9.aio (G.m4.w9 0))
    (v : ℝ)
    (z9 : ∀ A : ℝ, 0 < A → ∀ᶠ k in atTop,
      ENNReal.ofReal (v * A ^ n) ≤
        (S.carrier (G.subsequence k)).dTG
          ((S.flow (G.subsequence k)).w9 0) ((S.flow (G.subsequence k)).azx A)) :
    ∀ R : ℝ, 0 < R → ENNReal.ofReal (v * R ^ n) ≤
      G.f9.dTG
        (G.m4.w9 0) (G.m4.azx R) := by
  intro R hR
  let V := G.f9.dTG
    (G.m4.w9 0) (G.m4.azx R)
  have hbound (C : ℝ) (hC : 1 < C) (hC2 : C < 2) :
      ENNReal.ofReal (v * (R / C) ^ n) ≤ ENNReal.ofReal C ^ n * V := by
    have hC0 := zero_lt_one.trans hC
    have hA : 0 < R / C := div_pos hR hC0
    obtain ⟨k, fTB, bV5⟩ :=
      ((z9 (R / C) hA).and
        (G.plH hT hcomplete hA hC hC2)).exists
    have heq : C * (R / C) = R := mul_div_cancel₀ R hC0.ne'
    exact fTB.trans (by simpa only [heq] using bV5)
  have hleft : Tendsto (fun C : ℝ => ENNReal.ofReal (v * (R / C) ^ n))
      (𝓝[>] (1 : ℝ)) (𝓝 (ENNReal.ofReal (v * R ^ n))) := by
    have hreal : Tendsto (fun C : ℝ => v * (R / C) ^ n)
        (𝓝[>] (1 : ℝ)) (𝓝 (v * R ^ n)) := by
      have hid : Tendsto (fun C : ℝ => C) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [div_one, Pi.div_apply] using (tendsto_const_nhds (x := v)).mul
        (((tendsto_const_nhds (x := R)).div hid (one_ne_zero : (1 : ℝ) ≠ 0)).pow n)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  have xg : Tendsto (fun C : ℝ => ENNReal.ofReal C ^ n)
      (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_one, one_pow] using
      ENNReal.Tendsto.pow (n := n)
        ((ENNReal.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds)
  have hright : Tendsto (fun C : ℝ => ENNReal.ofReal C ^ n * V)
      (𝓝[>] (1 : ℝ)) (𝓝 V) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul xg (Or.inl one_ne_zero)
      tendsto_const_nhds (Or.inr ENNReal.one_ne_top)
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds]
    with C hC hC2
  exact hbound C hC hC2
end PoincareMT.adL
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qb M]
  [Ql M] [Qs M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem phU
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (hD : (F.connection t).adt)
    {S K : Set M} (hS : Jf S) (hK : Qi K) (hSK : S ⊆ K) :
    Qu (fun s => ((F.metric s).e6 S).toReal)
      (-(∫ y in S, (F.connection t).aF y
        ∂(F.metric t).e6)) t := by
  classical
  let : Ja M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  have hfinite (s : ℝ) {A : Set M} (hAK : A ⊆ K) :
      (F.metric s).e6 A ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hAK)
      ((F.metric s).cy3 hK)).ne
  have hint : IntegrableOn (F.connection t).aF K
      (F.metric t).e6 :=
    hD.atH.continuous.continuousOn.integrableOn_compact hK
  let P : Set M → Prop := fun U => ∃ V : Set M, Jf V ∧ U ⊆ V ∧
    ∀ A : Set M, Jf A → A ⊆ V ∩ K →
      Qu (fun s => ((F.metric s).e6 A).toReal)
        (-(∫ y in A, (F.connection t).aF y
          ∂(F.metric t).e6)) t
  have hp : P K := by
    apply hK.induction_on (p := P)
    · refine ⟨∅, MeasurableSet.empty, Subset.rfl, ?_⟩
      intro A hA hAK
      have hAe : A = ∅ := subset_empty_iff.mp (hAK.trans inter_subset_left)
      simp only [hAe, measure_empty, ENNReal.toReal_zero, setIntegral_empty, neg_zero]
      exact hasDerivAt_const t 0
    · rintro U V hUV ⟨W, hW, hVW, hd⟩
      exact ⟨W, hW, hUV.trans hVW, hd⟩
    · rintro U W ⟨V, hV, hUV, hdV⟩ ⟨Z, hZ, hWZ, hdZ⟩
      refine ⟨V ∪ Z, hV.union hZ, union_subset_union hUV hWZ, ?_⟩
      intro A hA hAK
      have evu : A ⊆ K := hAK.trans inter_subset_right
      have hd₁ := hdV (A ∩ V) (hA.inter hV)
        (fun _ hx => ⟨hx.2, evu hx.1⟩)
      have hd₂ := hdZ (A \ V) (hA.diff hV)
        (fun _ hx => ⟨(hAK hx.1).1.resolve_left hx.2, evu hx.1⟩)
      have hfun : (fun s => ((F.metric s).e6 A).toReal) =
          (fun s => ((F.metric s).e6 (A ∩ V)).toReal +
            ((F.metric s).e6 (A \ V)).toReal) := by
        funext s
        rw [← measure_inter_add_sdiff A hV,
          ENNReal.toReal_add (hfinite s (inter_subset_left.trans evu))
            (hfinite s (sdiff_subset.trans evu))]
      rw [hfun]
      apply (hd₁.add hd₂).congr_deriv
      have heq := integral_inter_add_sdiff hV (hint.mono_set evu)
      linarith
    · intro x hx
      let e := (chartAt (Qa ℝ (Fin n)) x).symm
      obtain ⟨L, hL, hxL, hLe⟩ :=
        exists_compact_subset e.open_target (mem_chart_source _ x)
      refine ⟨interior L, mem_nhdsWithin_of_mem_nhds
        (isOpen_interior.mem_nhds hxL), interior L, isOpen_interior.measurableSet,
        Subset.rfl, ?_⟩
      intro A hA hAL
      have phW : A ⊆ L := (hAL.trans inter_subset_left).trans interior_subset
      have hAe : A ⊆ e.target := phW.trans hLe
      have hpre : Jf (e.symm '' A) := by
        rw [e.symm_image_eq_source_inter_preimage hAe]
        have hm := e.continuousOn.measurable_piecewise
          (g := fun _ => x) continuousOn_const e.open_source.measurableSet
        have h := e.open_source.measurableSet.inter (hA.preimage hm)
        convert h using 1
        ext z
        by_cases hz : z ∈ e.source <;> simp [hz]
      have hLc : Qi (e.symm '' L) :=
        hL.image_of_continuousOn (e.symm.continuousOn.mono hLe)
      have wnM : e.symm '' L ⊆ e.source := image_subset_iff.mpr
        (fun y hy => e.map_target (hLe hy))
      have hd := F.wny ht hD e
        contMDiffOn_chart_symm contMDiffOn_chart hpre hLc (image_mono phW) wnM
      have heA : e '' (e.symm '' A) = A := e.image_symm_image_of_subset_target hAe
      rwa [heA] at hd
  obtain ⟨V, hV, hKV, hd⟩ := hp
  exact hd S hS (fun _ hx => ⟨hKV (hSK hx), hSK hx⟩)
end PoincareMT.bY
end
section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Convolution
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lz5
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
section v4Q
open aw8
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {iota : Type*} [Fintype iota]
def dSU : List iota → List (List iota × List iota)
  | [] => [([], [])]
  | i :: w =>
      (dSU w).map (fun p => (i :: p.1, p.2)) ++
        (dSU w).map (fun p => (p.1, i :: p.2))
theorem v2o (w : List iota) (p : List iota × List iota)
    (hp : p ∈ dSU w) : p.1.length + p.2.length = w.length := by
  induction w generalizing p with
  | nil =>
    simp only [dSU, List.mem_singleton] at hp
    subst p
    rfl
  | cons i w ih =>
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have h := ih q hq
      simp only [List.length_cons]
      omega
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have h := ih q hq
      simp only [List.length_cons]
      omega
private theorem v4R {aXm : Type*} (l : List aXm) (f : aXm → M → ℝ)
    (hf : ∀ j ∈ l, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j)) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => (l.map (fun j => f j x)).sum) := by
  induction l with
  | nil => simpa only [List.map_nil, List.sum_nil] using (contMDiff_const (c := (0 : ℝ)))
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf j (List.mem_cons_self)).add (ih (fun k hk => hf k (List.mem_cons_of_mem j hk)))
private theorem v4S {aXm : Type*} (l : List aXm)
    (V : akQ (n := n) (M := M)) (f : aXm → M → ℝ)
    (hf : ∀ j ∈ l, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j)) (x : M) :
    ae1 V (fun y => (l.map (fun j => f j y)).sum) x =
      (l.map (fun j => ae1 V (f j) x)).sum := by
  induction l with
  | nil =>
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun _ : M => (0 : ℝ)) x (V x) = 0
    rw [mfderiv_const, ContinuousLinearMap.zero_apply]
  | cons j l ih =>
    have hj := (hf j List.mem_cons_self).mdifferentiable (by simp) x
    have htail := v4R l f (fun k hk => hf k (List.mem_cons_of_mem j hk))
    have hd := congrArg (fun A : Qc (𝓡 n) x →L[ℝ] ℝ => A (V x))
      (mfderiv_add hj (htail.mdifferentiable (by simp) x))
    simp only [List.map_cons, List.sum_cons]
    change ae1 V (fun y => f j y + (l.map (fun k => f k y)).sum) x = _
    change ae1 V (fun y => f j y + (l.map (fun k => f k y)).sum) x =
      ae1 V (f j) x + ae1 V
        (fun y => (l.map (fun k => f k y)).sum) x at hd
    rw [hd, ih (fun k hk => hf k (List.mem_cons_of_mem j hk))]
theorem v2p (F : iota → akQ (n := n) (M := M))
    (w : List iota) {f g : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hg : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) (x : M) :
    aiC F w (fun y => f y * g y) x =
      ((dSU w).map
        (fun p => aiC F p.1 f x * aiC F p.2 g x)).sum := by
  induction w generalizing x with
  | nil => simp [dSU]
  | cons i w ih =>
    have heq : aiC F w (fun y => f y * g y) =
        fun y => ((dSU w).map
          (fun p => aiC F p.1 f y * aiC F p.2 g y)).sum :=
      funext ih
    rw [doR, heq, v4S]
    · simp only [dSU, List.map_append, List.sum_append,
        List.map_map, Function.comp_def, doR, ← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro p _
      rw [d9U (F i)
        ((cbt F p.1 hf).mdifferentiable (by simp) x)
        ((cbt F p.2 hg).mdifferentiable (by simp) x)]
      ring
    · intro p _
      exact (cbt F p.1 hf).mul (cbt F p.2 hg)
end v4Q
end PoincareMT.lz5
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
open Poincare.Geometry.avP.Operator Poincare.aPh
namespace PoincareMT.aO
private theorem yUw
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    byZ (aei.bOI (bBQ R))
        ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ j] =
      Poincare.Geometry.avP.Operator.aMV (bxm R) i j := by
  rw [iDW, aei.hN7]
  have h := toMatrix_endomorphismReaction_eq_curvatureReaction
    (EuclideanSpace.basisFun (Fin 3) ℝ) (bBQ R)
  have a7E : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (bBQ R) =
      bxm R := by
    rw [bBQ, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  rw [a7E] at h
  simpa only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis] using
      congrFun (congrFun h i) j
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private instance afpg (x : M) :
    FiniteDimensional ℝ (Qc (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
theorem yUx [T2Space M]
    (D : aO g) (hD : D.adt) (x : M) :
    letI : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ (b : OrthonormalBasis (Fin 3) ℝ (Qc (𝓡 3) x)) (i j : Fin 3),
      byZ (D.a4s hD x) ![b i, b j] =
        Poincare.Geometry.avP.Operator.aMV
          (bxm (fun i j k l =>
            D.jW x (b i) (b j) (b k) (b l))) i j := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b i j
  rw [D.mcr hD x b,
    iB9, aei.jox]
  convert yUw
    (fun p q r s => D.jW x (b p) (b q) (b r) (b s)) i j using 1
  congr 1
  ext k
  fin_cases k <;> simp [OrthonormalBasis.repr_self, EuclideanSpace.basisFun_apply]
theorem p3y [T2Space M]
    (D : aO g) (hD : D.adt) (x : M) :
    letI : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ (b : OrthonormalBasis (Fin 3) ℝ (Qc (𝓡 3) x)) (i j : Fin 3),
      byZ (D.a4s hD x) ![b i, b j] =
        2 * (D.aua x (b (aFG i)) (b (aFH i))
            (b (aFG j)) (b (aFH j)) -
          D.aua x (b (aFG i)) (b (aFH i))
            (b (aFH j)) (b (aFG j)) -
          D.aua x (b (aFG i)) (b (aFH j))
            (b (aFH i)) (b (aFG j)) +
          D.aua x (b (aFG i)) (b (aFG j))
            (b (aFH i)) (b (aFH j))) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b i j
  rw [D.yUx hD x b]
  exact (D.nP2 hD x b i j).symm
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def mjv {J : Set ℝ} (F : bY n M J)
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Icc (T - iE) T ⊆ J) :
    bY n M (Icc 0 iE) where
  metric t := F.metric (T - iE + t)
  connection t := F.connection (T - iE + t)
  interval := ordConnected_Icc
  nontrivial := ⟨0, ⟨le_rfl, aaJ.le⟩, iE, ⟨aaJ.le, le_rfl⟩, ne_of_lt aaJ⟩
  smooth := by
    have hm : MapsTo (fun z : ℝ × M ↦ (T - iE + z.1, z.2))
        (Icc 0 iE ×ˢ univ) (J ×ˢ univ) := by
      intro z hz
      exact ⟨ko ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, mem_univ _⟩
    exact F.smooth.comp
      ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd).contMDiffOn hm
  equation t ht x v w := by
    have hm : MapsTo (fun r : ℝ ↦ T - iE + r) (Icc 0 iE) J := by
      intro r hr
      exact ko ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h := (F.equation (T - iE + t) (hm ht) x v w).comp t
      ((hasDerivAt_id t).const_add (T - iE)).hasDerivWithinAt hm
    simpa only [mul_one, Function.comp_def] using h
set_option maxHeartbeats 1000000 in
theorem mjw {J : Set ℝ}
    [Qx M] [T3Space M] [SecondCountableTopology M]
    (F : bY n M J) (jo : kD.{u})
    (T iE τ₁ : ℝ) (aaJ : 0 < iE) (hτ₁ : τ₁ < iE)
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T)) :
    ∃ B : ℝ, 0 < B ∧ ∀ τ ∈ Icc 0 τ₁, ∀ x : M,
      (F.connection (T - τ)).aah 1 x ≤ B := by
  obtain ⟨K, hK, hRm⟩ := acn.2
  let G := mjv F T iE aaJ ko
  have hK' : 0 < K + 1 := by linarith
  obtain ⟨C, hC, btx⟩ := jo.bfE n 1 (K + 1)
    ((K + 1) * iE) 1 hK' (mul_pos hK' aaJ) zero_lt_one
  have hratio : iE ≤ ((K + 1) * iE) / (K + 1) := by
    rw [mul_div_cancel_left₀ _ (ne_of_gt hK')]
  have hbase : mC (F.metric (T - iE)) :=
    acn.1 _ ⟨le_rfl, sub_le_self T aaJ.le⟩
  have hcompact (x : M) : Qi (closure ((G.metric 0).ball x 1)) := by
    simpa only [G, mjv, add_zero] using
      yVW (F.metric (T - iE)) hbase x zero_lt_one
  have hbound (t : ℝ) (ht : t ∈ Icc 0 iE) (x : M) :
      (G.connection t).iQ x ≤ K + 1 := by
    have hm : T - iE + t ∈ Icc (T - iE) T :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ((le_abs_self _).trans (hRm _ hm x)).trans (by linarith)
  refine ⟨C / Real.sqrt (iE - τ₁), div_pos hC (Real.sqrt_pos.mpr (sub_pos.mpr hτ₁)), ?_⟩
  intro τ hτ x
  have ht : iE - τ ∈ Ioc 0 iE := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hcenter : x ∈ (G.metric 0).ball x ((1 : ℝ) / 2) := by
    change (G.metric 0).edist x x < ENNReal.ofReal ((1 : ℝ) / 2)
    have hself : (G.metric 0).edist x x = 0 := by
      letI : MetricSpace M := byY (G.metric 0)
      change edist x x = 0
      exact edist_self x
    rw [hself]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have h := btx M iE aaJ hratio G x (hcompact x)
    (fun t ht y _ ↦ hbound t ht y) (iE - τ) ht x hcenter
  have heq : T - iE + (iE - τ) = T - τ := by ring
  have h' : (F.connection (T - τ)).aah 1 x ≤
      C / Real.sqrt (iE - τ) := by
    dsimp only [G, mjv] at h
    simp only [Nat.cast_one, ← Real.sqrt_eq_rpow] at h
    have hnorm := congrArg (fun t : ℝ ↦ (F.connection t).aah 1 x) heq
    exact hnorm ▸ h
  exact h'.trans (div_le_div_of_nonneg_left hC.le
    (Real.sqrt_pos.mpr (sub_pos.mpr hτ₁)) (Real.sqrt_le_sqrt (by linarith [hτ.2])))
end PoincareMT.acL
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qx M] {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem lx0
    (ko : Icc (T - iE) T ⊆ J) (hL : an6 F T iE)
    (G : alj F T iE p) (x : Qa ℝ (Fin n)) {τ : ℝ}
    (hreg : (apY (F.metric T) p x, τ) ∈ G.toapa.ahS) :
    Qu (fun s ↦ asc (F.metric (T - s)) (aym G s) x)
      (asc (F.metric (T - τ)) (aym G τ) x *
        ((F.connection (T - τ)).aF (aym G τ x) +
          (F.connection (T - τ)).laplacian (fun y ↦ aat F T p y τ)
            (aym G τ x))) τ := by
  obtain ⟨C, hC⟩ := y2t G x hreg
  let q := G.gamma (apY (F.metric T) p x) τ
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ (fun i j : Fin n ↦
    axQ (F.metric (T - s)) (aym G s) x
      (C (EuclideanSpace.basisFun (Fin n) ℝ i))
      (C (EuclideanSpace.basisFun (Fin n) ℝ j)))
  let j := fun s ↦ asc (F.metric (T - s)) (aym G s) x
  obtain ⟨D, hA, hdiag⟩ := y2A ko hL G x hreg C.toContinuousLinearMap
  have hAt : A τ = 1 := by
    ext i j
    change (F.metric (T - τ)).inner (aym G τ x)
      (mfderiv (𝓡 n) (𝓡 n) (aym G τ) x
        (C (EuclideanSpace.basisFun (Fin n) ℝ i)))
      (mfderiv (𝓡 n) (𝓡 n) (aym G τ) x
        (C (EuclideanSpace.basisFun (Fin n) ℝ j))) = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    obtain ⟨hτ, hmax, _, _⟩ := hreg.1
    rw [ey4 G hτ hmax,
      ey4 G hτ hmax, drE,
      hC, hC, gLl, Matrix.one_apply]
  have jg : (fun s ↦ C.toLinearMap.normDet * j s) =ᶠ[𝓝 τ]
      (fun s ↦ Real.sqrt ((A s).det)) := by
    apply Filter.Eventually.of_forall
    intro s
    simpa only [A, j, mul_comm] using!
      (gLm (F.metric (T - s))
        (aym G s) x C.toLinearMap).symm
  have fQS (i : Fin n) : D i i =
      2 * (F.connection (T - τ)).e4 q
        (apY (F.metric (T - τ)) q (EuclideanSpace.basisFun (Fin n) ℝ i))
        (apY (F.metric (T - τ)) q (EuclideanSpace.basisFun (Fin n) ℝ i)) +
      2 * (F.connection (T - τ)).k8 (fun y ↦ aat F T p y τ) q
        (apY (F.metric (T - τ)) q (EuclideanSpace.basisFun (Fin n) ℝ i))
        (apY (F.metric (T - τ)) q (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
    have hh := hdiag i
    change D i i =
      2 * (F.connection (T - τ)).e4 q
        (G.toapa.aGm (apY (F.metric T) p x) τ
          (apY (F.metric T) p (C (EuclideanSpace.basisFun (Fin n) ℝ i))))
        (G.toapa.aGm (apY (F.metric T) p x) τ
          (apY (F.metric T) p (C (EuclideanSpace.basisFun (Fin n) ℝ i)))) +
      2 * (F.connection (T - τ)).k8 (fun y ↦ aat F T p y τ) q
        (G.toapa.aGm (apY (F.metric T) p x) τ
          (apY (F.metric T) p (C (EuclideanSpace.basisFun (Fin n) ℝ i))))
        (G.toapa.aGm (apY (F.metric T) p x) τ
          (apY (F.metric T) p (C (EuclideanSpace.basisFun (Fin n) ℝ i)))) at hh
    rw [hC] at hh
    exact hh
  have htrace : D.trace / 2 = (F.connection (T - τ)).aF q +
      (F.connection (T - τ)).laplacian (fun y ↦ aat F T p y τ) q := by
    change (∑ i : Fin n, D i i) / 2 = _
    simp_rw [fQS]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      meB, qdv]
    ring
  have hd := gAt
    (ne_of_gt (iCT C)) jg hA hAt
  rw [htrace] at hd
  simpa only [drE] using hd
end PoincareMT.abG
end
section
namespace PoincareMT
theorem lKd {t : ℝ} (ht : 0 ≤ t) :
    ∃ j : ℕ, t ∈ auk j := by
  by_cases cQ : t < 1 / 32
  · exact ⟨0, by simpa [auk, wO] using And.intro ht cQ⟩
  · have abo : 1 ≤ 32 * t := by linarith
    obtain ⟨j, hlo, hhi⟩ := exists_nat_pow_near abo (by norm_num : (1 : ℝ) < 2)
    refine ⟨j + 1, ?_⟩
    simp only [auk, Nat.add_one_ne_zero, if_false,
      Nat.add_sub_cancel, wO, Set.mem_Ico]
    constructor <;> linarith
end PoincareMT
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (contMDiff_tensorNorm_sq)
end PoincareMT.M04
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (lyV)
end PoincareMT.Proofs.M03
end
