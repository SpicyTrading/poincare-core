/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Data.List.FinRange
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PoincareCore.Part156
import PoincareCore.Part157
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => ContMDiff
local notation:max "Qh" => MeasurableSpace
local notation:max "Qi" => BorelSpace
local notation:max "Qj" => ContinuousOn
local notation:max "Qk" => ContMDiffWithinAt
local notation:max "Ql" => NormedAddCommGroup
local notation:max "Qm" => ContMDiffAt
local notation:max "Qn" => IsCompact
local notation:max "Qo" => ConnectedSpace
local notation:max "Qp" => TangentBundle
local notation:max "Qq" => HasCompactSupport
local notation:max "Qr" => ContDiffAt
local notation:max "Qs" => Diffeomorph
local notation:max "Qt" => Continuous
local notation:max "Qu" => DifferentiableAt
local notation:max "Qv" => IsContinuousRiemannianBundle
local notation:max "Qw" => MDifferentiableAt
local notation:max "Qx" => NormedSpace
local notation:max "Qy" => ContDiffOn
local notation:max "Qz" => HasDerivAt
local notation:max "Ja" => TendstoUniformlyOn
local notation:max "Jb" => HasMFDerivAt
local notation:max "Jc" => OpenPartialHomeomorph
local notation:max "Jd" => SimplyConnectedSpace
local notation:max "Je" => OrthonormalBasis
local notation:max "Jf" => ContinuousMap
local notation:max "Jg" => LipschitzOnWith
local notation:max "Jh" => HasDerivWithinAt
local notation:max "Ji" => LocallyCompactSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency true
open scoped Topology unitInterval
noncomputable section
namespace GenLoop
variable {N X Y : Type*} [Finite N] [Qc X] [Qc Y]
  {x y z : X}
structure aYv (p : Path x y) (a : GenLoop N X x) (b : GenLoop N X y)
    extends a.val.Homotopy b.val where
  bHs : ∀ (t : I) (v : Cube.boundary N), toHomotopy (t, v) = p t
namespace aYv
variable {p : Path x y} {q : Path y z}
  {a : GenLoop N X x} {b : GenLoop N X y} {c : GenLoop N X z}
def refl (a : GenLoop N X x) : aYv (Path.refl x) a a where
  toHomotopy := ContinuousMap.Homotopy.refl a.val
  bHs _ v := GenLoop.boundary a v v.property
def symm (H : aYv p a b) : aYv p.symm b a where
  toHomotopy := H.toHomotopy.symm
  bHs _ v := H.bHs _ v
def trans (H : aYv p a b) (G : aYv q b c) :
    aYv (p.trans q) a c where
  toHomotopy := H.toHomotopy.trans G.toHomotopy
  bHs t v := by
    rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
    split_ifs
    · exact H.bHs _ v
    · exact G.bHs _ v
def ofRel {a b : GenLoop N X x} (H : a.val.HomotopyRel b.val (Cube.boundary N)) :
    aYv (Path.refl x) a b where
  toHomotopy := H.toHomotopy
  bHs t v := (H.eq_fst t v.property).trans (GenLoop.boundary a v v.property)
theorem nIY (H : aYv p a b) {q : Path x y}
    (P : p.Homotopic q) : Nonempty (aYv q a b) := by
  obtain ⟨P⟩ := P
  let K : C(I × (I × Cube.boundary N), X) :=
    ⟨fun v => P (v.1, v.2.1),
      P.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))⟩
  obtain ⟨H', hH'⟩ :=
    PoincareMT.Proofs.M02.e7a
      a.val b.val H.toHomotopy K
      (fun t v => (P.apply_zero t).trans (H.bHs t v).symm)
      (fun s v => (P.source s).trans (GenLoop.boundary a v v.property).symm)
      (fun s v => (P.target s).trans (GenLoop.boundary b v v.property).symm)
  exact ⟨{
    toHomotopy := H'
    bHs := fun t v => (hH' t v).trans (P.apply_one t) }⟩
theorem ska {c : GenLoop N X y}
    (H : aYv p a b) (G : aYv p a c) : Homotopic b c :=
  PoincareMT.Proofs.M02.g2W
    a.val b.val c.val H.toHomotopy G.toHomotopy
    (fun t v => (H.bHs t v).trans (G.bHs t v).symm)
def map (H : aYv p a b) (f : C(X, Y)) :
    aYv (p.map f.continuous)
      (PoincareMT.Proofs.M02.a2q f rfl a)
      (PoincareMT.Proofs.M02.a2q f rfl b) where
  toHomotopy := (ContinuousMap.Homotopy.refl f).comp H.toHomotopy
  bHs t v := congrArg f (H.bHs t v)
def const (p : Path x y) :
    aYv p (GenLoop.const : GenLoop N X x) GenLoop.const where
  toFun v := p v.1
  continuous_toFun := p.continuous.comp continuous_fst
  map_zero_left _ := p.source
  map_one_left _ := p.target
  bHs _ _ := rfl
end aYv
theorem skb (p : Path x y) (a : GenLoop N X x) :
    ∃ b : GenLoop N X y, Nonempty (aYv p a b) := by
  let h : C(I × Cube.boundary N, X) :=
    ⟨fun v => p v.1, p.continuous.comp continuous_fst⟩
  obtain ⟨F, hF0, hFB⟩ := PoincareMT.Proofs.M02.d7O
    a.val h (fun v => p.source.trans (GenLoop.boundary a v v.property).symm)
  let b : GenLoop N X y :=
    ⟨⟨fun v => F (1, v), F.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun v hv => (hFB 1 ⟨v, hv⟩).trans p.target⟩
  exact ⟨b, ⟨{ toContinuousMap := F
               map_zero_left := hF0
               map_one_left := fun _ => rfl
               bHs := hFB }⟩⟩
def cdU (p : Path x y) (a : GenLoop N X x) : GenLoop N X y :=
  Classical.choose (skb p a)
def d19 (p : Path x y) (a : GenLoop N X x) :
    aYv p a (cdU p a) :=
  Classical.choice (Classical.choose_spec (skb p a))
theorem e7Z
    {p : Path x y} {a : GenLoop N X x} {b : GenLoop N X y}
    (H : aYv p a b) : Homotopic (cdU p a) b :=
  (d19 p a).ska H
theorem aeOs (a : GenLoop N X x) :
    Homotopic (cdU (Path.refl x) a) a :=
  e7Z (aYv.refl a)
theorem aeOt (p : Path x y) (q : Path y z) (a : GenLoop N X x) :
    Homotopic (cdU (p.trans q) a)
      (cdU q (cdU p a)) :=
  e7Z
    ((d19 p a).trans
      (d19 q (cdU p a)))
theorem aeOu (p : Path x y) (a : GenLoop N X x) :
    Homotopic (cdU p.symm (cdU p a)) a :=
  e7Z (d19 p a).symm
theorem aeOr (p : Path x y) {a b : GenLoop N X x}
    (h : Homotopic a b) : Homotopic (cdU p a) (cdU p b) := by
  obtain ⟨H⟩ := h
  obtain ⟨G⟩ := ((aYv.ofRel H).trans (d19 p b)).nIY
    (Path.Homotopic.refl_trans p)
  exact e7Z G
theorem aeOv (p : Path x y) :
    Homotopic (cdU p (GenLoop.const : GenLoop N X x)) GenLoop.const :=
  e7Z (aYv.const p)
theorem aeOq (p : Path x y) (a : GenLoop N X x) (f : C(X, Y)) :
    Homotopic
      (cdU (p.map f.continuous) (PoincareMT.Proofs.M02.a2q f rfl a))
      (PoincareMT.Proofs.M02.a2q f rfl (cdU p a)) :=
  e7Z ((d19 p a).map f)
end GenLoop
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Topology unitInterval
namespace PoincareMT.Proofs.M59
open PoincareMT.Proofs.M02
variable {N X Y : Type*} [DecidableEq N] [Qc X] [Qc Y]
  {x : X} {y : Y}
theorem aePi (f : C(X, Y)) (h : f x = y) (i : N)
    (a b : GenLoop N X x) :
    a2q f h (GenLoop.transAt i a b) =
      GenLoop.transAt i (a2q f h a) (a2q f h b) := by
  ext v
  change f ((GenLoop.transAt i a b) v) = _
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl
noncomputable def nIN [Nonempty N] (f : C(X, Y)) (h : f x = y) :
    HomotopyGroup N X x →* HomotopyGroup N Y y where
  toFun := beL N f h
  map_one' := by
    change (⟦a2q f h GenLoop.const⟧ : HomotopyGroup N Y y) = ⟦GenLoop.const⟧
    exact congrArg (fun a => (⟦a⟧ : HomotopyGroup N Y y)) (by ext v; exact h)
  map_mul' a b := Quotient.inductionOn₂ a b fun a b => by
    let i : N := Classical.choice inferInstance
    exact (congrArg (beL N f h)
      (HomotopyGroup.mul_spec (i := i) (p := a) (q := b))).trans
      ((congrArg (fun a => (⟦a⟧ : HomotopyGroup N Y y))
        (aePi f h i b a)).trans (HomotopyGroup.mul_spec (i := i)).symm)
end PoincareMT.Proofs.M59
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory Limits HomologicalComplex Set
universe u
namespace PoincareMT.Proofs.M59
open M02.Topology
variable {X : Type u} [Qc X]
theorem aeOC
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (n : Nat) (hzero : IsZero (a2o (V ∪ U) (n + 1))) :
    Mono (homologyMap (ahU U ≫ agk V) n) := by
  have hempty : (Subtype.val : U → X) ⁻¹' V = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact Set.disjoint_left.mp hUV x.property hx
  let : IsIso (agk ((Subtype.val : U → X) ⁻¹' V)) := by
    rw [hempty]
    exact eWv
  let := fBS V U hV hU (n + 1)
  have hQ : IsZero ((cxO V U).homology (n + 1)) :=
    hzero.of_iso (asIso (homologyMap (djj V U) (n + 1)))
  have hS : (ShortComplex.cokernelSequence (bbD V U)).ShortExact := {
    exact := ShortComplex.cokernelSequence_exact _
    mono_f := gjM V U }
  let : Mono (homologyMap (bbD V U) n) :=
    (hS.homology_exact₁ (n + 1) n rfl).mono_g (hQ.eq_zero_of_src _)
  rw [← bRv, homologyMap_comp]
  infer_instance
theorem aeOD (U : Set X) (n : Nat)
    (z : (zY X).cycles n)
    (hz : (zY X).iCycles n z ∈
      LinearMap.range ((ahU U).f n).hom) :
    ∃ b : ayQ U n,
      homologyMap (ahU U) n b = (zY X).homologyπ n z := by
  let C := zY X
  let D := zY U
  let f := ahU U
  obtain ⟨c, hc⟩ := hz
  let : Mono f := cNN U
  have hd : (D.sc n).g c = 0 := by
    apply (ModuleCat.mono_iff_injective (f.f ((ComplexShape.down Nat).next n))).mp
      inferInstance
    change (f.f _).hom ((D.d n _).hom c) = (f.f _).hom 0
    rw [map_zero]
    change f.f _ (D.d n _ c) = 0
    rw [← ConcreteCategory.comp_apply, ← f.comm, ConcreteCategory.comp_apply]
    rw [hc]
    exact congrArg (fun k => k.hom z) (C.iCycles_d n ((ComplexShape.down Nat).next n))
  let w : D.cycles n := (D.sc n).moduleCatCyclesIso.inv ⟨c, hd⟩
  have hw : D.iCycles n w = c :=
    congrArg (fun k => k ⟨c, hd⟩) (D.sc n).moduleCatCyclesIso_inv_iCycles
  have hcycles : cyclesMap f n w = z := by
    apply (ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance
    rw [← ConcreteCategory.comp_apply, cyclesMap_i, ConcreteCategory.comp_apply, hw]
    exact hc
  refine ⟨D.homologyπ n w, ?_⟩
  rw [← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply,
    hcycles]
theorem aeOE [T2Space X] [Ji X]
    (n : Nat) (a : ayQ X n) :
    ∃ U : Set X, IsOpen U ∧ Qn (closure U) ∧
      ∃ b : ayQ U n, homologyMap (ahU U) n b = a := by
  classical
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective ((zY X).homologyπ n)).mp
    inferInstance a
  let c := (zY X).iCycles n z
  let F := (aCU X n c).support
  let K : Set X := ⋃ s ∈ F, Set.range s
  have hK : Qn K := F.isCompact_biUnion (fun s _ => isCompact_range s.continuous)
  obtain ⟨L, hL, hKL, _⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  have hclosure : Qn (closure (interior L)) :=
    hL.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hL.isClosed)
  have hc : c ∈ LinearMap.range ((ahU (interior L)).f n).hom := by
    apply (cd0 (interior L) n c).mpr
    intro s hs x hx
    exact hKL (mem_iUnion₂.mpr ⟨s, hs, hx⟩)
  obtain ⟨b, hb⟩ := aeOD (interior L) n z hc
  exact ⟨interior L, isOpen_interior, hclosure, b, hb.trans hz⟩
theorem sjO {A B : Set X} (hAB : A ⊆ B)
    (n : Nat) (a : ayQ X n) :
    homologyMap (aAK hAB) n (a9o A n a) =
      a9o B n a := by
  rw [← ConcreteCategory.comp_apply, ← homologyMap_comp,
    bnO]
theorem aeNx [T2Space X] [Ji X]
    (n : Nat)
    (j4 : ∀ K : Set X, Qn K → IsZero (aiG K (n + 1)))
    (hdet : ∀ K : Set X, Qn K → aTK K n)
    (a : ayQ X n)
    (ha : ∀ x : X, a9o ({x}ᶜ : Set X) n a = 0) : a = 0 := by
  obtain ⟨U, hU, hclosure, b, hb⟩ := aeOE n a
  let V := (closure U)ᶜ
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have hUV : Disjoint U V := Set.disjoint_left.mpr fun _ hx hy => hy (subset_closure hx)
  have hcompact : Qn (V ∪ U)ᶜ :=
    hclosure.of_isClosed_subset (hV.union hU).isClosed_compl (by
      intro x hx
      by_contra h
      exact hx (Or.inl h))
  have hzero : IsZero (a2o (V ∪ U) (n + 1)) := by
    simpa only [aiG, compl_compl] using j4 (V ∪ U)ᶜ hcompact
  let := aeOC U V hU hV hUV n hzero
  have bkK : a9o V n a = 0 := by
    apply hdet (closure U) hclosure
    intro x hx
    exact (sjO
      (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) n a).trans (ha x)
  have aDA : b = 0 := by
    apply (ModuleCat.mono_iff_injective
      (homologyMap (ahU U ≫ agk V) n)).mp
      inferInstance
    rw [map_zero, homologyMap_comp, ConcreteCategory.comp_apply, hb]
    exact bkK
  rw [← hb, aDA, map_zero]
theorem aeNw
    (amp : ¬Qn (univ : Set X)) (n : Nat) (a : ayQ X n) :
    ∃ x : X, a9o ({x}ᶜ : Set X) n a = 0 := by
  classical
  let C := zY X
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance a
  let c := C.iCycles n z
  let F := (aCU X n c).support
  let K : Set X := ⋃ s ∈ F, Set.range s
  have hK : Qn K := F.isCompact_biUnion (fun s _ => isCompact_range s.continuous)
  have kZ : K ≠ univ := fun h => amp (h ▸ hK)
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem K).mp kZ
  let P := agk ({x}ᶜ : Set X)
  have hc : P.f n c = 0 := by
    apply (cdW (ahU ({x}ᶜ : Set X)) n c).mpr
    apply (cd0 ({x}ᶜ : Set X) n c).mpr
    intro s hs y hy hyx
    exact hx (hyx ▸ mem_iUnion₂.mpr ⟨s, hs, hy⟩)
  have hcycles : cyclesMap P n z = 0 := by
    apply (ModuleCat.mono_iff_injective ((ahz ({x}ᶜ : Set X)).iCycles n)).mp
      inferInstance
    rw [map_zero, ← ConcreteCategory.comp_apply, cyclesMap_i, ConcreteCategory.comp_apply]
    exact hc
  refine ⟨x, ?_⟩
  rw [← hz]
  change homologyMap P n (C.homologyπ n z) = 0
  rw [← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply,
    hcycles, map_zero]
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u v w
namespace PoincareMT.Proofs.M59
open M02.Topology
set_option backward.isDefEq.respectTransparency false in
private theorem aeQk
    {C : Type v} [Category.{w} C] [Abelian C]
    {K₁ K₂ L₁ L₂ : ChainComplex C ℕ} (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂)
    [QuasiIso f] [QuasiIso g] : QuasiIso (biprod.map f g) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := homologyFunctor C (ComplexShape.down ℕ) n
  let : H.Additive := by dsimp [H]; infer_instance
  let : PreservesFiniteBiproducts H := Functor.preservesFiniteBiproductsOfAdditive H
  let : PreservesBinaryBiproducts H := preservesBinaryBiproducts_of_preservesBiproducts H
  have heq : H.map (biprod.map f g) =
      (H.mapBiprod K₁ K₂).hom ≫ biprod.map (H.map f) (H.map g) ≫
        (H.mapBiprod L₁ L₂).inv := by
    apply (cancel_mono (H.mapBiprod L₁ L₂).hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply biprod.hom_ext <;>
      simp only [Functor.mapBiprod_hom, Category.assoc, biprod.lift_fst,
        biprod.lift_snd, biprod.map_fst, biprod.map_snd,
        biprod.lift_fst_assoc, biprod.lift_snd_assoc, ← H.map_comp]
  change IsIso (H.map (biprod.map f g))
  rw [heq]
  let : IsIso (H.map f) := inferInstanceAs (IsIso (homologyMap f n))
  let : IsIso (H.map g) := inferInstanceAs (IsIso (homologyMap g n))
  let : IsIso (biprod.map (H.map f) (H.map g)) :=
    inferInstanceAs (IsIso (biprod.mapIso (asIso (H.map f)) (asIso (H.map g))).hom)
  infer_instance
set_option backward.isDefEq.respectTransparency false in
theorem aePQ
    {X : Type u} [Qc X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    {D : SSet.{u}} {D₁ D₂ D₃ D₄ : D.Subcomplex}
    (sq : SSet.Subcomplex.BicartSq D₁ D₂ D₃ D₄)
    (χ₁ : D₁.toSSet ⟶ TopCat.toSSet.obj (TopCat.of ↥(U ∩ V)))
    (χ₂ : D₂.toSSet ⟶ TopCat.toSSet.obj (TopCat.of U))
    (χ₃ : D₃.toSSet ⟶ TopCat.toSSet.obj (TopCat.of V))
    (χ₄ : D₄.toSSet ⟶ TopCat.toSSet.obj (TopCat.of X))
    (h₁₂ : SSet.Subcomplex.homOfLE sq.le₁₂ ≫ χ₂ =
      χ₁ ≫ TopCat.toSSet.map (cEg (Set.inter_subset_left : U ∩ V ⊆ U)))
    (h₁₃ : SSet.Subcomplex.homOfLE sq.le₁₃ ≫ χ₃ =
      χ₁ ≫ TopCat.toSSet.map (cEg (Set.inter_subset_right : U ∩ V ⊆ V)))
    (h₂₄ : SSet.Subcomplex.homOfLE sq.le₂₄ ≫ χ₄ =
      χ₂ ≫ TopCat.toSSet.map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))))
    (h₃₄ : SSet.Subcomplex.homOfLE sq.le₃₄ ≫ χ₄ =
      χ₃ ≫ TopCat.toSSet.map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))))
    (hχ₁ : QuasiIso (SSet.chainComplexMap χ₁ akY.{u}))
    (hχ₂ : QuasiIso (SSet.chainComplexMap χ₂ akY.{u}))
    (hχ₃ : QuasiIso (SSet.chainComplexMap χ₃ akY.{u})) :
    QuasiIso (SSet.chainComplexMap χ₄ akY.{u}) := by
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} Int)).obj akY
  let j₁₂ := F.map (SSet.Subcomplex.homOfLE sq.le₁₂)
  let j₁₃ := F.map (SSet.Subcomplex.homOfLE sq.le₁₃)
  let j₂₄ := F.map (SSet.Subcomplex.homOfLE sq.le₂₄)
  let j₃₄ := F.map (SSet.Subcomplex.homOfLE sq.le₃₄)
  let f₁ := F.map χ₁
  let f₂ := F.map χ₂
  let f₃ := F.map χ₃
  let f₄ := F.map χ₄
  have H₁₂ : j₁₂ ≫ f₂ = f₁ ≫
      aCF (Set.inter_subset_left : U ∩ V ⊆ U) := by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, h₁₂]
  have H₁₃ : j₁₃ ≫ f₃ = f₁ ≫
      aCF (Set.inter_subset_right : U ∩ V ⊆ V) := by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, h₁₃]
  have H₂₄ : j₂₄ ≫ f₄ = f₂ ≫ ahU U := by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, h₂₄]
  have H₃₄ : j₃₄ ≫ f₄ = f₃ ≫ ahU V := by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, h₃₄]
  let m₂ := eGw (aPl U V) U true (fun _ h => h)
  let m₃ := eGw (aPl U V) V false (fun _ h => h)
  let ι := a8l (aPl U V)
  let : Mono ι := e6L (aPl U V)
  have nJm : j₁₂ ≫ (f₂ ≫ m₂) = j₁₃ ≫ (f₃ ≫ m₃) := by
    apply (cancel_mono ι).mp
    simp only [Category.assoc, fBJ, m₂, m₃, ι]
    rw [← Category.assoc, H₁₂, ← Category.assoc, H₁₃]
    simp only [Category.assoc, c6Q]
  let hp := SSet.nJc akY sq
  let t := hp.desc (f₂ ≫ m₂) (f₃ ≫ m₃) nJm
  have ht₂ : j₂₄ ≫ t = f₂ ≫ m₂ := hp.inl_desc _ _ nJm
  have ht₃ : j₃₄ ≫ t = f₃ ≫ m₃ := hp.inr_desc _ _ nJm
  let φ : hp.shortComplex ⟶ dgs U V :=
    { τ₁ := f₁
      τ₂ := biprod.map f₂ f₃
      τ₃ := t
      comm₁₂ := by
        symm
        change biprod.lift j₁₂ (-j₁₃) ≫ biprod.map f₂ f₃ = f₁ ≫ bjL U V
        apply biprod.hom_ext
        · simp only [bjL, Category.assoc, biprod.map_fst,
            biprod.lift_fst_assoc]
          erw [biprod.lift_fst]
          exact H₁₂
        · simp only [bjL, Category.assoc, biprod.map_snd,
            biprod.lift_snd_assoc]
          erw [biprod.lift_snd]
          simpa only [Preadditive.neg_comp, Preadditive.comp_neg] using
            congrArg Neg.neg H₁₃
      comm₂₃ := by
        symm
        change biprod.desc j₂₄ j₃₄ ≫ t = biprod.map f₂ f₃ ≫ bwN U V
        apply biprod.hom_ext'
        · simpa [bwN, Category.assoc, m₂] using ht₂
        · simpa [bwN, Category.assoc, m₃] using ht₃ }
  let : QuasiIso f₂ := hχ₂
  let : QuasiIso f₃ := hχ₃
  have ht : QuasiIso t := HomologySequence.quasiIso_τ₃ φ
    (SSet.aeP5 akY sq)
    (dH5 U V) hχ₁ (aeQk f₂ f₃)
  have hti : t ≫ ι = f₄ := by
    apply hp.hom_ext
    · change j₂₄ ≫ (t ≫ ι) = j₂₄ ≫ f₄
      rw [← Category.assoc, ht₂, H₂₄]
      simp only [Category.assoc, fBJ, m₂, ι]
    · change j₃₄ ≫ (t ≫ ι) = j₃₄ ≫ f₄
      rw [← Category.assoc, ht₃, H₃₄]
      simp only [Category.assoc, fBJ, m₃, ι]
  let : QuasiIso ι := ftq U V hU hV hcover
  change QuasiIso f₄
  rw [← hti]
  infer_instance
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory Limits
open scoped Simplicial
universe u
namespace PoincareMT.Proofs.M59
open M02.Topology
def jcN (X : SSet.{u}) (n : ℕ) :
    (X.normalizedChainComplex akY).X n ≃ₗ[ℤ]
      (X.nonDegenerate n →₀ ℤ) :=
  let e := (X.isColimitCofanNormalizedChainComplex akY n).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{u} ℤ) (X.nonDegenerate n))
  e.toLinearEquiv.trans (Finsupp.mapRange.linearEquiv ULift.moduleEquiv)
theorem ski (X : SSet.{u}) (n : ℕ)
    (s : X.nonDegenerate n) (a : ℤ) :
    jcN X n
      (X.ιNormalizedChainComplex (R := akY) s.val (ULift.up a)) =
        Finsupp.single s a := by
  let e := (X.isColimitCofanNormalizedChainComplex akY n).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{u} ℤ) (X.nonDegenerate n))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (X.isColimitCofanNormalizedChainComplex akY n)
    (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{u} ℤ) (X.nonDegenerate n))
    (Discrete.mk s)
  have he : e.hom (X.ιNormalizedChainComplex (R := akY) s.val (ULift.up a)) =
      Finsupp.single s (ULift.up a) := congrArg (fun f => f (ULift.up a)) hι
  change Finsupp.mapRange.linearEquiv ULift.moduleEquiv
    (e.hom (X.ιNormalizedChainComplex (R := akY) s.val (ULift.up a))) =
      Finsupp.single s a
  rw [he]
  simp only [Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single]
  rfl
def fBU (X : SSet.{u}) (n : ℕ) :
    Module.Basis (X.nonDegenerate n) ℤ
      ((X.normalizedChainComplex akY).X n) :=
  Finsupp.basisSingleOne.map (jcN X n).symm
theorem aeP0 (X : SSet.{u}) (n : ℕ)
    (s : X.nonDegenerate n) :
    fBU X n s =
      X.ιNormalizedChainComplex (R := akY) s.val (ULift.up 1) := by
  apply (jcN X n).injective
  rw [ski]
  simp only [fBU, Module.Basis.map_apply,
    LinearEquiv.apply_symm_apply, Finsupp.coe_basisSingleOne]
theorem aeNV (X : SSet.{u}) (n : ℕ)
    [Finite (X.nonDegenerate n)] :
    Module.Finite ℤ ((X.normalizedChainComplex akY.{u}).X n) := by
  let := Fintype.ofFinite (X.nonDegenerate n)
  exact Module.Finite.of_basis (fBU X n)
theorem aeNU (X : SSet.{u}) (n : ℕ) :
    Module.Free ℤ ((X.normalizedChainComplex akY.{u}).X n) :=
  Module.Free.of_basis (fBU X n)
theorem aeQb (J : Type u) [PartialOrder J] [Fintype J]
    {n : ℕ} (s : (nerve J).nonDegenerate n) : n < Fintype.card J := by
  have hi := (PartialOrder.mem_nerve_nonDegenerate_iff_injective s.val).mp s.property
  have h := Fintype.card_le_of_injective s.val.obj hi
  simpa only [Fintype.card_fin, Nat.succ_le_iff] using h
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory HomologicalComplex
universe u
namespace PoincareMT.Proofs.M59
open M02.Topology
variable {X : Type u} [Qc X]
def skg (S T : Set X) (h : T ⊆ S) :
    T ≃ₜ (Subtype.val ⁻¹' T : Set S) where
  toFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
def aePK (S A B L : Set X) (hA : A ⊆ S)
    (hL : A ∩ B = L) :
    L ≃ₜ ↥((Subtype.val ⁻¹' A : Set S) ∩ (Subtype.val ⁻¹' B : Set S)) where
  toFun x := ⟨⟨x.val, hA (show x.val ∈ A ∩ B from hL.symm ▸ x.property).1⟩,
    show x.val ∈ A ∩ B from hL.symm ▸ x.property⟩
  invFun x := ⟨x.val.val,
    show x.val.val ∈ L from hL ▸ (show x.val.val ∈ A ∩ B from x.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
set_option backward.isDefEq.respectTransparency false in
theorem kEs
    {Y : Type u} [Qc Y] (e : X ≃ₜ Y) :
    QuasiIso (SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.ofHom (⟨e, e.continuous⟩ : C(X, Y)))) akY.{u}) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (cjH e.toHomotopyEquiv n).hom
  infer_instance
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open scoped BigOperators
universe u
namespace PoincareMT.Proofs.M59
open M02.Topology
variable {J : Type u} [PartialOrder J] [Fintype J]
def aeQG (s : Finset J) : Set (J → ℝ) :=
  {z | z ∈ (aJm J).space ∧ ∀ i ∈ s, 0 < z i}
open scoped Classical in
theorem aeP6 (s : Finset J) (hne : s.Nonempty)
    (hchain : ∀ i ∈ s, ∀ j ∈ s, i ≤ j ∨ j ≤ i) :
    (fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0) ∈ aeQG s := by
  classical
  have hcard : 0 < (s.card : ℝ) := by exact_mod_cast hne.card_pos
  constructor
  · apply (bQB J _).mpr
    refine ⟨fun i => ?_, ?_, ?_⟩
    · split_ifs
      · exact le_of_lt (inv_pos.mpr hcard)
      · exact le_rfl
    · simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (ne_of_gt hcard)
    · intro i j hi hj
      have his : i ∈ s := by by_contra h; simp [h] at hi
      have hjs : j ∈ s := by by_contra h; simp [h] at hj
      exact hchain i his j hjs
  · intro i hi
    simpa only [if_pos hi] using inv_pos.mpr hcard
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped BigOperators
universe u v w
namespace PoincareMT.Proofs.M59
open M02.Topology
variable {J : Type u} {K : Type v} [PartialOrder J] [PartialOrder K]
  [Fintype J] [Fintype K]
theorem sky (e : J ≃o K) {z : J → ℝ}
    (hz : z ∈ (aJm J).space) :
    (fun k => z (e.symm k)) ∈ (aJm K).space := by
  have h := (bQB J z).mp hz
  apply (bQB K _).mpr
  refine ⟨fun k => h.1 (e.symm k), ?_, ?_⟩
  · exact (e.symm.toEquiv.sum_comp z).trans h.2.1
  · intro i j hi hj
    rcases h.2.2 (e.symm i) (e.symm j) hi hj with hij | hji
    · exact Or.inl (e.symm.le_iff_le.mp hij)
    · exact Or.inr (e.symm.le_iff_le.mp hji)
noncomputable def skz (e : J ≃o K) :
    (aJm J).space ≃ₜ (aJm K).space where
  toFun z := ⟨fun k => z.val (e.symm k), sky e z.property⟩
  invFun z := ⟨fun j => z.val (e j), sky e.symm z.property⟩
  left_inv z := by ext j; simp
  right_inv z := by ext k; simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun k => (continuous_apply (e.symm k)).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun j => (continuous_apply (e j)).comp continuous_subtype_val
@[simp] theorem afK3 (e : J ≃o K)
    (z : (aJm J).space) (k : K) :
    (skz e z).val k = z.val (e.symm k) := rfl
noncomputable def aeNI (J : Type u) [PartialOrder J] [Fintype J] :
    (aJm (ULift.{w} J)).space ≃ₜ (aJm J).space :=
  skz ULift.orderIso
end PoincareMT.Proofs.M59
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Metric Set
namespace PoincareMT.Proofs.M59
variable {E : Type*} [Ql E] [Qx ℝ E]
def kEp : C(E, closedBall (0 : E) 1) where
  toFun z := ⟨(max 1 ‖z‖)⁻¹ • z, by
    have hpos : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hpos, ← div_eq_inv_mul]
    exact (div_le_one hpos).mpr (le_max_right _ _)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_const.max continuous_norm).inv₀
      (fun z => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖)))).smul continuous_id
theorem aeO5 (z : sphere (0 : E) 1) :
    kEp z.val = ⟨z.val, sphere_subset_closedBall z.property⟩ := by
  apply Subtype.ext
  simp [kEp, mem_sphere_zero_iff_norm.mp z.property]
theorem oCY [FiniteDimensional ℝ E] [Nontrivial E]
    {Y : Type*} [Qc Y] (f : C(sphere (0 : E) 1, Y))
    (hf : f.Nullhomotopic) :
    ∃ F : C(E, Y), ∀ z : sphere (0 : E) 1, F z.val = f z := by
  obtain ⟨F, hF⟩ := M02.Topology.fwJ f hf
  refine ⟨F.comp kEp, ?_⟩
  intro z
  change F (kEp z.val) = f z
  rw [aeO5]
  exact hF z
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory Limits HomologicalComplex
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M59
open M02 M02.Topology
theorem aeN4
    (P02 : bLV.{u})
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [Jd M] :
    IsZero (ayQ M 2) := by
  obtain ⟨T⟩ := P02 (M := M)
  apply ghO
    (TopCat.of M) T.basepoint 1
  intro k hk hkn
  have hcases : k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl
  · exact HomotopyGroup.pi1EquivFundamentalGroup.injective.subsingleton
  · exact T.ff4
theorem aeN5
    {M : Type u} [Qc M] [T2Space M] [CompactSpace M]
    [Qd (Qa ℝ (Fin 3)) M] (n : ℕ) :
    IsZero (ayQ M (n + 4)) := by
  exact ((edE (Set.univ : Set M)
    isCompact_univ).1 n).of_iso (f4h M (n + 4))
theorem nIV
    (P02 : bLV.{u})
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [Jd M]
    (n : ℕ) (hzero : n ≠ 0) (aGy : n ≠ 3) :
    IsZero (ayQ M n) := by
  rcases n with _ | n
  · exact (hzero rfl).elim
  rcases n with _ | n
  · exact g2U (TopCat.of M)
  rcases n with _ | n
  · exact aeN4 P02
  rcases n with _ | n
  · exact (aGy rfl).elim
  · exact aeN5 n
theorem aeN6
    (P02 : bLV.{u})
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [Jd M] (n : ℕ) :
    Module.Free ℤ (ayQ M n) := by
  classical
  by_cases hzero : n = 0
  · subst n
    let := dLJ M
    exact Module.Free.of_equiv (asIso (bjZ M)).toLinearEquiv.symm
  by_cases aGy : n = 3
  · subst n
    obtain ⟨e⟩ := eya
      (Classical.choice (inferInstance : Nonempty M))
    exact Module.Free.of_equiv e.symm
  · let := ModuleCat.isZero_iff_subsingleton.mp
      (nIV P02 (M := M) n hzero aGy)
    exact Module.Free.of_subsingleton ℤ (ayQ M n)
theorem aeN7
    (P02 : bLV.{u})
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [Jd M] (n : ℕ) :
    Module.Finite ℤ (ayQ M n) := by
  classical
  by_cases hzero : n = 0
  · subst n
    let := dLJ M
    exact Module.Finite.of_surjective
      (asIso (bjZ M)).inv.hom
      (asIso (bjZ M)).toLinearEquiv.symm.surjective
  by_cases aGy : n = 3
  · subst n
    obtain ⟨e⟩ := eya
      (Classical.choice (inferInstance : Nonempty M))
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  · let := ModuleCat.isZero_iff_subsingleton.mp
      (nIV P02 (M := M) n hzero aGy)
    infer_instance
theorem aeN8
    {X : Type u} [Qc X] [PathConnectedSpace X] (f : C(X, X)) :
    LinearMap.trace ℤ (ayQ X 0)
      (homologyMap (aju.map (TopCat.ofHom f)) 0).hom = 1 := by
  let := dLJ X
  let e := asIso (bjZ X)
  let := Module.Free.of_equiv e.toLinearEquiv.symm
  let := Module.Finite.of_surjective e.inv.hom e.toLinearEquiv.symm.surjective
  rw [ModuleCat.kEn e _ (𝟙 _) (by
    rw [Category.comp_id]
    change _ ≫ bjZ X = bjZ X
    exact eGv f)]
  change LinearMap.trace ℤ (ULift.{u} ℤ) LinearMap.id = 1
  simp only [LinearMap.trace_id, finrank_ulift, Module.finrank_self, Nat.cast_one]
set_option backward.isDefEq.respectTransparency false in
theorem aeN9
    {M : Type u} [Qc M] [T2Space M] [CompactSpace M]
    [Qd (Qa ℝ (Fin 3)) M] [Jd M]
    (f : C(M, M))
    (h : LinearMap.trace ℤ (ayQ M 3)
      (homologyMap (aju.map (TopCat.ofHom f)) 3).hom = 1) :
    dri f = LinearMap.id := by
  obtain ⟨e⟩ := eya
    (Classical.choice (inferInstance : Nonempty M))
  let := Module.Free.of_equiv e.symm
  let := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hrank : Module.finrank ℤ (ayQ M 3) = 1 := by
    rw [e.finrank_eq, Module.finrank_self]
  let F := (homologyMap (aju.map (TopCat.ofHom f)) 3).hom
  obtain ⟨c, hc, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hrank F
  have hc1 : c = 1 := by
    change LinearMap.trace ℤ (ayQ M 3) F = 1 at h
    simpa only [hc, map_smul, LinearMap.trace_id, hrank, Nat.cast_one, smul_eq_mul,
      mul_one] using h
  change F = LinearMap.id
  rw [hc, hc1]
  ext z
  simp only [LinearMap.smul_apply, LinearMap.id_apply, one_smul]
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Bundle
open scoped Manifold ContDiff Topology
noncomputable section
universe u v
namespace PoincareMT
open Proofs.lT
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem aeMN (C : ℝ × (M × M) → M) (t : ℝ)
    (delta gamma : yW (M := M))
    (hC : ∀ z : q9,
      Qm (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (t, delta z, gamma z)) :
    Qf (𝓡 2) (𝓡 3) 1
      (fun w => C (t, delta.extension (aCW w),
        gamma.extension (aCW w))) b84 := by
  intro w hw
  have hw0 : w ≠ 0 := by
    intro hzero
    have hp := hw.1
    norm_num [hzero] at hp
  let z : q9 := ⟨aCW w, dj2 hw0⟩
  have hd : ContMDiffAt (𝓡 2) (𝓡 3) 1 (delta.extension ∘ aCW) w :=
    (eIM delta w hw).contMDiffAt (fEm.mem_nhds hw)
  have hg : Qm (𝓡 2) (𝓡 3) 1 (gamma.extension ∘ aCW) w :=
    (eIM gamma w hw).contMDiffAt (fEm.mem_nhds hw)
  exact ((hC z).comp_of_eq (contMDiffAt_const.prodMk (hd.prodMk hg)) (by
    change (t, delta.extension z.val, gamma.extension z.val) = (t, delta z, gamma z)
    rw [delta.boundary, gamma.boundary])).contMDiffWithinAt
def g4y (C : ℝ × (M × M) → M) (t : ℝ)
    (delta gamma : yW (M := M))
    (hC : ∀ z : q9,
      Qm (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (t, delta z, gamma z)) : yW (M := M) :=
  eIL (fun w => C (t, delta.extension (aCW w),
    gamma.extension (aCW w))) (aeMN C t delta gamma hC)
theorem kEg (C : ℝ × (M × M) → M) (t : ℝ)
    (delta gamma : yW (M := M))
    (hC : ∀ z : q9,
      Qm (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (t, delta z, gamma z)) (z : q9) :
    g4y C t delta gamma hC z = C (t, delta z, gamma z) := by
  change C (t, delta.extension (aCW z.val),
    gamma.extension (aCW z.val)) = _
  rw [cYc z.property, delta.boundary, gamma.boundary]
theorem aeMO (C : ℝ × (M × M) → M) (t : ℝ)
    (delta gamma : yW (M := M))
    (hC : ∀ z : q9,
      Qm (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (t, delta z, gamma z)) (z : q9) :
    aSw (g4y C t delta gamma hC) z =
      tangentMap (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
        ⟨(t, delta z, gamma z), (0, (aSw delta z).2, (aSw gamma z).2)⟩ := by
  apply TotalSpace.ext
  · exact kEg C t delta gamma hC z
  · apply heq_of_eq
    have hd : Qw (𝓡 2) (𝓡 3)
        (delta.extension ∘ aCW) z.val :=
      (dxP (eIM delta) z).mdifferentiableAt
        one_ne_zero
    have hg : Qw (𝓡 2) (𝓡 3)
        (gamma.extension ∘ aCW) z.val :=
      (dxP (eIM gamma) z).mdifferentiableAt
        one_ne_zero
    have anc : Qw (𝓡 2) (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3)))
        (fun w => (t, delta.extension (aCW w),
          gamma.extension (aCW w))) z.val :=
      mdifferentiableAt_const.prodMk (hd.prodMk hg)
    have heq : (t, delta.extension (aCW z.val),
        gamma.extension (aCW z.val)) = (t, delta z, gamma z) := by
      rw [cYc z.property, delta.boundary, gamma.boundary]
    have hchain := mfderiv_comp_apply_of_eq z.val ((hC z).mdifferentiableAt one_ne_zero)
      anc heq (bdp z)
    erw [mfderiv_prodMk mdifferentiableAt_const (hd.prodMk hg), mfderiv_prodMk hd hg] at hchain
    simp only [mfderiv_const] at hchain
    change mfderiv (𝓡 2) (𝓡 3)
        (fun w => C (t, delta.extension (aCW w),
          gamma.extension (aCW w))) z.val (bdp z) =
      mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C (t, delta z, gamma z)
        (0, mfderiv (𝓡 2) (𝓡 3) (delta.extension ∘ aCW) z.val (bdp z),
          mfderiv (𝓡 2) (𝓡 3) (gamma.extension ∘ aCW) z.val (bdp z))
      at hchain
    erw [gnc delta z, gnc gamma z] at hchain
    exact hchain
theorem aeMP :
    Qt (fun v : ℝ × (Qp (𝓡 3) M × Qp (𝓡 3) M) =>
      (⟨(v.1, v.2.1.proj, v.2.2.proj), (0, v.2.1.2, v.2.2.2)⟩ :
        Qp (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (ℝ × (M × M)))) := by
  have ht : Qt (fun v : ℝ × (Qp (𝓡 3) M × Qp (𝓡 3) M) =>
      (⟨v.1, 0⟩ : Qp 𝓘(ℝ, ℝ) ℝ)) :=
    (Bundle.Trivialization.continuous_zeroSection ℝ).comp continuous_fst
  have hpair : Qt (fun v : ℝ × (Qp (𝓡 3) M × Qp (𝓡 3) M) =>
      (⟨(v.2.1.proj, v.2.2.proj), (v.2.1.2, v.2.2.2)⟩ :
        Qp ((𝓡 3).prod (𝓡 3)) (M × M))) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓡 3) (I' := 𝓡 3)
      (M := M) (M' := M) (n := 0)).continuous.comp continuous_snd
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ))
    (I' := (𝓡 3).prod (𝓡 3)) (M := ℝ) (M' := M × M) (n := 0)).continuous.comp
      (ht.prodMk hpair)
theorem aeMQ {X : Type v} [Qc X]
    (C : ℝ × (M × M) → M) (t : X → ℝ)
    (delta gamma : X → yW (M := M))
    (hC : ∀ x (z : q9),
      Qm (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (t x, delta x z, gamma x z))
    (ht : Continuous t) (hd : Continuous delta) (hg : Continuous gamma) :
    Continuous (fun x => g4y C (t x) (delta x) (gamma x) (hC x)) := by
  have hdv : Continuous (fun v : X × q9 => delta v.1 v.2) :=
    d3m.comp (hd.prodMap continuous_id)
  have hgv : Qt (fun v : X × q9 => gamma v.1 v.2) :=
    d3m.comp (hg.prodMap continuous_id)
  have anc : Qt (fun v : X × q9 =>
      (t v.1, delta v.1 v.2, gamma v.1 v.2)) :=
    (ht.comp continuous_fst).prodMk (hdv.prodMk hgv)
  have ae5 : Qt (fun v : X × q9 =>
      C (t v.1, delta v.1 v.2, gamma v.1 v.2)) :=
    continuous_iff_continuousAt.mpr fun v => (hC v.1 v.2).continuousAt.comp
      (f := fun w : X × q9 => (t w.1, delta w.1 w.2, gamma w.1 w.2))
      anc.continuousAt
  have hdt : Continuous (fun v : X × q9 => aSw (delta v.1) v.2) :=
    e9G.comp (hd.prodMap continuous_id)
  have hgt : Qt (fun v : X × q9 => aSw (gamma v.1) v.2) :=
    e9G.comp (hg.prodMap continuous_id)
  have fHt : Qt (fun v : X × q9 =>
      (⟨(t v.1, delta v.1 v.2, gamma v.1 v.2),
        (0, (aSw (delta v.1) v.2).2, (aSw (gamma v.1) v.2).2)⟩ :
        Qp (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (ℝ × (M × M)))) :=
    aeMP.comp
      ((ht.comp continuous_fst).prodMk (hdt.prodMk hgt))
  have d5d : Qt (fun v : X × q9 =>
      tangentMap (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
        ⟨(t v.1, delta v.1 v.2, gamma v.1 v.2),
          (0, (aSw (delta v.1) v.2).2, (aSw (gamma v.1) v.2).2)⟩) :=
    continuous_iff_continuousAt.mpr fun v =>
      (c7z (hC v.1 v.2)).comp fHt.continuousAt
  apply (c7O _).mpr
  constructor
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun v : X × q9 =>
      g4y C (t v.1) (delta v.1) (gamma v.1) (hC v.1) v.2)
    simpa only [kEg] using ae5
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun v : X × q9 =>
      aSw (g4y C (t v.1) (delta v.1) (gamma v.1) (hC v.1)) v.2)
    simpa only [aeMO] using d5d
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology unitInterval
noncomputable section
universe u v
namespace PoincareMT
open Proofs.lT
theorem sjM {z : aW} (hz : z ∈ b84) : z ≠ 0 := by
  intro h
  have hpos := hz.1
  norm_num [h] at hpos
def kEj : C(b84, q9) where
  toFun z := ⟨aCW z.val, dj2 (sjM z.property)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (faC (sjM z.property)).continuousAt.comp
      continuous_subtype_val.continuousAt
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem aeNf {B : Type v} [Qc B]
    (F : B → yW (M := M)) (hF : Qt F) :
    ∃ extension : B × aW → M,
      Qj extension (univ ×ˢ b84) ∧
      (∀ c (z : q9), extension (c, z.val) = dje (F c) z) ∧
      ∀ c, Qf (𝓡 2) (𝓡 3) 1 (fun z => extension (c, z)) b84 := by
  refine ⟨fun p => (F p.1).extension (aCW p.2), ?_, fun _ _ => rfl,
    fun c => eIM (F c)⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  let D := (univ : Set B) ×ˢ b84
  have u7 : Qt (fun p : D => (F p.val.1,
      kEj ⟨p.val.2, p.property.2⟩)) :=
    (hF.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (kEj.continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  have h := d3m.comp u7
  have heq : (fun p : D => (F p.val.1).extension (aCW p.val.2)) =
      (fun p : D => F p.val.1 (kEj ⟨p.val.2, p.property.2⟩)) :=
    funext fun p => (F p.val.1).boundary (kEj ⟨p.val.2, p.property.2⟩)
  change Continuous (fun p : D => (F p.val.1).extension (aCW p.val.2))
  rw [heq]
  exact h
theorem aeNg {gamma : yW (M := M)}
    (kN : a9Q gamma) : a9Q (dje gamma) := by
  obtain ⟨F, hF, fq⟩ := kN
  exact ⟨F, hF, fun z => (fq z).trans (fBE gamma z).symm⟩
def kD8 (q : aGf) (x : M)
    (F : C(abk, yW (M := M)))
    (hbase : F q.pole = aky x) (aag : ∀ c, a9Q (F c)) :
    beX (M := M) := by
  let g : GenLoop (Fin 2) (yW (M := M)) (aky x) :=
    ⟨kD9.comp (F.comp q.map), fun z hz => by
      change dje (F (q.map z)) = aky x
      rw [q.cf7 z hz, hbase, kEa]⟩
  exact {
    basepoint := x
    family := fun c => dje (F c)
    cYb := Quotient.mk' g
    bCG := {
      daX := g.val
      d7K := g.property
      b5U := q.map
      jz4 := q.surjective
      jz5 := ⟨q.pole, q.cf7⟩
      jz6 := q.dQZ
      esE := fun _ => rfl
      class_eq := rfl }
    continuous := sjJ.comp F.continuous
    jz7 := aeNh F F.continuous
    eOE := fun c => aeNg (aag c)
    jz8 := aeNf F F.continuous }
theorem sjE (q : aGf) (x : M)
    (F : C(abk, yW (M := M)))
    (hbase : F q.pole = aky x) (aag : ∀ c, a9Q (F c)) :
    bvG q x (kD8 q x F hbase aag) :=
  ⟨rfl, rfl⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Topology unitInterval
noncomputable section
universe u
namespace PoincareMT
theorem nIO (z : Fin 2 → I) :
    z ∈ Cube.boundary (Fin 2) ↔
      z 0 = 0 ∨ z 0 = 1 ∨ z 1 = 0 ∨ z 1 = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · rcases hi with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h | h)
    · exact ⟨0, Or.inl h⟩
    · exact ⟨0, Or.inr h⟩
    · exact ⟨1, Or.inl h⟩
    · exact ⟨1, Or.inr h⟩
def dwF : C(I × (Fin 2 → I), Fin 2 → I) :=
  ⟨fun p i => if i = 0 then unitInterval.symm p.1 * p.2 0 else p.2 i, by
    apply continuous_pi
    intro i
    by_cases hi : i = 0
    · simp only [hi]
      exact (unitInterval.continuous_symm.comp continuous_fst).mul
        ((continuous_apply 0).comp continuous_snd)
    · simp only [hi, if_false]
      exact (continuous_apply i).comp continuous_snd⟩
theorem aeMX (z : Fin 2 → I) :
    dwF (0, z) = z := by
  ext i
  by_cases hi : i = 0 <;> simp [dwF, hi]
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem aeMY {x : M}
    {F : C((Fin 2 → I), yW (M := M))}
    (hF : daW x F) (z : Cube.boundary (Fin 2)) :
    ∃ p : M, F z = aky p := by
  rcases (nIO z).mp z.property with h | h | h | h
  · exact ⟨x, hF.1 z (Or.inl h)⟩
  · exact hF.2 z h
  · exact ⟨x, hF.1 z (Or.inr (Or.inl h))⟩
  · exact ⟨x, hF.1 z (Or.inr (Or.inr h))⟩
theorem aeMZ (z0 : q9) (x : M)
    (F : C((Fin 2 → I), yW (M := M)))
    (hF : daW x F) :
    ∃ gamma : GenLoop (Fin 2) (yW (M := M)) (aky x),
      ContinuousMap.HomotopicWith F gamma.val (daW x) := by
  let K : C(I × Cube.boundary (Fin 2), yW (M := M)) :=
    (Proofs.lT.eIK.comp ((Proofs.lT.e9D z0).comp
      (F.comp dwF))).comp
      ⟨fun p => (p.1, p.2.val), continuous_fst.prodMk continuous_snd.subtype_val⟩
  have hK0 (z : Cube.boundary (Fin 2)) : K (0, z) = F z := by
    change aky (F (dwF (0, z.val)) z0) = F z
    rw [aeMX]
    obtain ⟨p, hp⟩ := aeMY hF z
    rw [hp]
    rfl
  have aeM0 (t : I) (z : Cube.boundary (Fin 2))
      (hz : z.val 0 = 0 ∨ z.val 1 = 0 ∨ z.val 1 = 1) :
      K (t, z) = aky x := by
    change aky (F (dwF (t, z.val)) z0) = _
    have cri : (dwF (t, z.val)) 0 = 0 ∨
        (dwF (t, z.val)) 1 = 0 ∨
        (dwF (t, z.val)) 1 = 1 := by
      rcases hz with hz | hz | hz
      · exact Or.inl (by simp [dwF, hz])
      · exact Or.inr (Or.inl (by simpa [dwF] using hz))
      · exact Or.inr (Or.inr (by simpa [dwF] using hz))
    rw [hF.1 _ cri]
    rfl
  have hK1 (z : Cube.boundary (Fin 2)) : K (1, z) = aky x := by
    change aky (F (dwF (1, z.val)) z0) = _
    rw [hF.1 _ (Or.inl (by simp [dwF]))]
    rfl
  obtain ⟨G, hG0, hGB⟩ := Proofs.M02.d7O F K hK0
  let gamma : GenLoop (Fin 2) (yW (M := M)) (aky x) :=
    ⟨⟨fun z => G (1, z), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun z hz => (hGB 1 ⟨z, hz⟩).trans (hK1 ⟨z, hz⟩)⟩
  refine ⟨gamma, ⟨{
    toContinuousMap := G
    map_zero_left := hG0
    map_one_left := fun _ => rfl
    prop' := ?_ }⟩⟩
  intro t
  constructor
  · intro z hz
    have hzB : z ∈ Cube.boundary (Fin 2) := by
      rcases hz with h | h | h
      · exact ⟨0, Or.inl h⟩
      · exact ⟨1, Or.inl h⟩
      · exact ⟨1, Or.inr h⟩
    exact (hGB t ⟨z, hzB⟩).trans (aeM0 t ⟨z, hzB⟩ hz)
  · intro z hz
    refine ⟨F (dwF (t, z)) z0, ?_⟩
    exact hGB t ⟨z, ⟨0, Or.inr hz⟩⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Bundle
open scoped Manifold ContDiff Topology
noncomputable section
universe u v w
namespace PoincareMT
open Proofs.lT
variable {E : Type v} [Ql E] [Qx ℝ E]
  {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
omit [Qe (𝓡 3) ∞ M] in
theorem aeNA (G : E × aW → M) (a : E)
    (hG : ∀ z : q9, Qm 𝓘(ℝ, E × aW) (𝓡 3) 1 G (a, z.val)) :
    Qf (𝓡 2) (𝓡 3) 1
      (fun w => G (a, aCW w)) b84 := by
  intro w hw
  have hw0 : w ≠ 0 := by
    intro hzero
    have hp := hw.1
    norm_num [hzero] at hp
  let z : q9 := ⟨aCW w, dj2 hw0⟩
  have anc : Qr ℝ 1 (fun w : aW => (a, aCW w)) w :=
    contDiffAt_const.prodMk ((faC hw0).of_le (by simp))
  exact ((hG z).comp w anc.contMDiffAt).contMDiffWithinAt
def g4z (G : E × aW → M) (a : E)
    (hG : ∀ z : q9, Qm 𝓘(ℝ, E × aW) (𝓡 3) 1 G (a, z.val)) :
    yW (M := M) :=
  eIL (fun w => G (a, aCW w)) (aeNA G a hG)
theorem nIT (G : E × aW → M) (a : E)
    (hG : ∀ z : q9, Qm 𝓘(ℝ, E × aW) (𝓡 3) 1 G (a, z.val))
    (z : q9) : g4z G a hG z = G (a, z.val) := by
  change G (a, aCW z.val) = _
  rw [cYc z.property]
theorem aeNB (G : E × aW → M) (a : E)
    (hG : ∀ z : q9, Qm 𝓘(ℝ, E × aW) (𝓡 3) 1 G (a, z.val))
    (z : q9) :
    aSw (g4z G a hG) z =
      tangentMap 𝓘(ℝ, E × aW) (𝓡 3) G ⟨(a, z.val), (0, bdp z)⟩ := by
  apply TotalSpace.ext
  · exact nIT G a hG z
  · apply heq_of_eq
    have hz0 : z.val ≠ 0 := by
      intro hzero
      simpa only [hzero, norm_zero, zero_ne_one] using z.property
    have hr : Qu ℝ (aCW : aW → aW) z.val :=
      (faC hz0).differentiableAt (by simp)
    have hi : Qw (𝓡 2) 𝓘(ℝ, E × aW)
        (fun w => (a, aCW w)) z.val :=
      ((differentiableAt_const a).prodMk hr).mdifferentiableAt
    have heq : (a, aCW z.val) = (a, z.val) := by
      rw [cYc z.property]
    have hd : mfderiv (𝓡 2) 𝓘(ℝ, E × aW)
        (fun w => (a, aCW w)) z.val (bdp z) =
        (0, bdp z) := by
      have h := (differentiableAt_const a).fderiv_prodMk hr
      have ht := congrArg (fun L => L (bdp z)) h
      simpa +instances only [mfderiv_eq_fderiv, fderiv_fun_const, ContinuousLinearMap.prod_apply,
        Pi.zero_apply, zero_apply,
        kMs z.property (kMr z)] using! ht
    have h := mfderiv_comp_apply_of_eq z.val ((hG z).mdifferentiableAt one_ne_zero)
      hi heq (bdp z)
    rw [hd] at h
    exact h
theorem aeNC {B : Type w} [Qc B]
    (G : E × aW → M) (a : B → E) (ha : Qt a)
    (hG : ∀ b (z : q9), Qm 𝓘(ℝ, E × aW) (𝓡 3) 1 G (a b, z.val)) :
    Qt (fun b => g4z G (a b) (hG b)) := by
  have anc : Qt (fun p : B × q9 => (a p.1, p.2.val)) :=
    (ha.comp continuous_fst).prodMk continuous_snd.subtype_val
  have ae5 : Qt (fun p : B × q9 => G (a p.1, p.2.val)) :=
    continuous_iff_continuousAt.mpr fun p => (hG p.1 p.2).continuousAt.comp
      (f := fun q : B × q9 => (a q.1, q.2.val)) anc.continuousAt
  have fHt : Qt (fun p : B × q9 =>
      (⟨(a p.1, p.2.val), (0, bdp p.2)⟩ :
        Qp 𝓘(ℝ, E × aW) (E × aW))) := by
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E × aW)).symm.continuous.comp
      (anc.prodMk (continuous_const.prodMk (jih.comp continuous_snd)))
  have d5d : Qt (fun p : B × q9 =>
      tangentMap 𝓘(ℝ, E × aW) (𝓡 3) G
        ⟨(a p.1, p.2.val), (0, bdp p.2)⟩) :=
    continuous_iff_continuousAt.mpr fun p =>
      (c7z (hG p.1 p.2)).comp fHt.continuousAt
  apply (c7O _).mpr
  constructor
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : B × q9 => g4z G (a p.1) (hG p.1) p.2)
    simpa only [nIT] using ae5
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : B × q9 =>
      aSw (g4z G (a p.1) (hG p.1)) p.2)
    simpa only [aeNB] using d5d
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Topology unitInterval
namespace PoincareMT
theorem aeNe : Nonempty aGf := by
  obtain ⟨q, hq, aiS⟩ := Proofs.M02.e67
    (N := Fin 2) (ι := Fin 3) (by simp)
  have aaW : Metric.sphere (0 : lQ) 1 = {z : lQ | ‖z‖ = 1} := by
    ext z
    simp only [Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq]
  let e : Metric.sphere (0 : lQ) 1 ≃ₜ abk :=
    Homeomorph.setCongr aaW
  let Q : C((Fin 2 → I), abk) :=
    ⟨fun t => e (q t), e.continuous.comp q.continuous⟩
  have hzero : (fun _ : Fin 2 => (0 : I)) ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
  refine ⟨{
    map := Q
    pole := Q (fun _ => 0)
    surjective := e.surjective.comp hq.surjective
    cf7 := ?_
    dQZ := ?_ }⟩
  · intro t ht
    exact congrArg e ((aiS t (fun _ => 0)).mpr (Or.inr ⟨ht, hzero⟩))
  · intro t s
    exact e.injective.eq_iff.trans (aiS t s)
noncomputable def jcD : aGf :=
  Classical.choice aeNe
end PoincareMT
end
section
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology SchwartzMap LineDeriv
universe u
namespace PoincareMT.jIs
open aw8 aUD byw
  c1L bIl
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [Qh M] [Qi M]
  {g : RiemannianMetric n M} (d : byw.Data g)
  (L : aXl d.charts) (a : L.patches)
local notation "E" => EuclideanSpace ℝ (Fin n)
def d1A (φ : 𝓢(E, ℝ)) (x : M) : ℝ :=
  L.weight a x * (φ (L.chart a x) / d.charts.bBG a.val.1.val (L.chart a x))
theorem g3d (φ : 𝓢(E, ℝ)) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (d1A d L a φ) := by
  have h := a6P.ils a.val.1.val
    (L.b1L a) (L.bvT a)
    (b := fun z => φ z / d.charts.bBG a.val.1.val z)
    ((φ.smooth ⊤).contDiffOn.div (d.charts.i9l a.val.1.val)
      (fun x hx => (d.charts.i9m a.val.1.val hx).ne'))
  change ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
    (fun x => L.weight a x * (φ (chartAt E a.val.1.val x) /
      d.charts.bBG a.val.1.val (chartAt E a.val.1.val x)))
  exact h
theorem adXP (φ : 𝓢(E, ℝ)) {x : M}
    (hx : x ∉ tsupport (L.weight a)) : d1A d L a φ x = 0 := by
  rw [d1A, image_eq_zero_of_notMem_tsupport hx, zero_mul]
theorem adXQ (ab : d.agP) (φ : 𝓢(E, ℝ))
    (h : alv (n := n) (M := M)) :
    inner ℝ (d.i9n (d1A d L a φ) (g3d d L a φ))
      (d.aTD ab (a9c d.fields d.charts.measure h)) =
    inner ℝ (L.aVO a
      (d.aTD ab (a9c d.fields d.charts.measure h))) (φ.toLp 2 volume) := by
  let p : M := a.val.1.val
  let e : Jc M E := chartAt E p
  have hprod : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => d1A d L a φ x * aps d.fields h ab x) :=
    (g3d d L a φ).mul (bC3 d.fields h ab)
  have hzero : ∀ x ∉ tsupport (L.weight a),
      d1A d L a φ x * aps d.fields h ab x = 0 := by
    intro x hx
    rw [adXP d L a φ hx, zero_mul]
  have hloc := d.jIh L a ab h
  change L.aVO a
    (d.aTD ab (a9c d.fields d.charts.measure h)) =
      (d.byx L a ab h).toLp 2 volume at hloc
  rw [hloc, L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, d1A d L a φ x * aps d.fields h ab x ∂d.charts.measure := by
      apply integral_congr_ae
      filter_upwards [d.r7D (d1A d L a φ) (g3d d L a φ),
        d.jJm ab h] with x af3 hq
      rw [af3, hq, Real.inner_apply]
    _ = ∫ z, d.charts.bBG p z *
        bse p (fun x => d1A d L a φ x * aps d.fields h ab x) z :=
      d.charts.nzg p hprod (L.bI7 a)
        (L.bvT a) hzero
    _ = ∫ z, d.byx L a ab h z * φ z := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      dsimp only
      rw [d.lAy]
      by_cases hz : z ∈ e.target
      · rw [cI1 p _ hz, cI1 p _ hz]
        change d.charts.bBG p z *
          ((L.weight a (e.symm z) * (φ (e (e.symm z)) /
            d.charts.bBG p (e (e.symm z)))) * aps d.fields h ab (e.symm z)) = _
        rw [e.right_inv hz]
        field_simp [(d.charts.i9m p hz).ne']
        dsimp only [e]
        ring
      · rw [elo p _ hz, elo p _ hz, mul_zero, zero_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(d.byx L a ab h).coeFn_toLp 2 volume,
        φ.coeFn_toLp 2 volume] with x hr jw
      rw [hr, jw, Real.inner_apply]
theorem adXR (ab : d.agP) (φ : 𝓢(E, ℝ)) (v : d.Value) :
    inner ℝ (d.i9n (d1A d L a φ) (g3d d L a φ))
      (d.aTD ab v) =
    inner ℝ (L.aVO a (d.aTD ab v)) (φ.toLp 2 volume) := by
  have heq :
      (fun v : d.Value =>
        inner ℝ (d.i9n (d1A d L a φ) (g3d d L a φ))
          (d.aTD ab v)) =
      (fun v : d.Value =>
        inner ℝ (L.aVO a (d.aTD ab v)) (φ.toLp 2 volume)) := by
    apply (nzh d.fields d.charts.measure).equalizer
      (continuous_const.inner (d.aTD ab).continuous)
      (((L.aVO a).continuous.comp (d.aTD ab).continuous).inner continuous_const)
    funext h
    exact adXQ d L a ab φ h
  exact congrFun heq v
def d1C (ab : d.agP) (φ : 𝓢(E, ℝ)) :
    alv (n := n) (M := M) :=
  d.i9o ab (d1A d L a φ) (g3d d L a φ)
theorem kAU (ab : d.agP) (φ : 𝓢(E, ℝ)) (v : d.Value) :
    inner ℝ (a9c d.fields d.charts.measure (d1C d L a ab φ)) v =
      inner ℝ (L.aVO a (d.aTD ab v)) (φ.toLp 2 volume) := by
  rw [d1C, d.adXS, adXR]
def bvW (g : RiemannianMetric n M) (p : M) (i j : Fin n) (z : E) : ℝ :=
  (anS.bTv g p z)⁻¹ i j
theorem doW (g : RiemannianMetric n M) (p : M) (i j : Fin n) :
    Qy ℝ ∞ (bvW g p i j) (chartAt E p).target := by
  have hG : Qy ℝ ∞
      (fun z i j => anS.bTv g p z i j) (chartAt E p).target := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    simpa using anS.il6 g p i j
  intro z hz
  have hpos : (anS.bTv g p z).PosDef :=
    anS.lBo g p (by simpa using hz)
  have hdet := ((anS.bTv g p z).isUnit_iff_isUnit_det.mp
    hpos.isUnit).ne_zero
  have hinv := (anS.fRs
    (fun i j => anS.bTv g p z i j) hdet).comp z
      (hG.contDiffAt ((chartAt E p).open_target.mem_nhds hz))
  have hentry := ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i)) j).contDiffWithinAt
    (s := (chartAt E p).target)
  change ContDiffWithinAt ℝ ∞ (bvW g p i j) (chartAt E p).target z at hentry
  exact hentry
def cgY (p : M) (j : Fin n) (z : E) : ℝ :=
  ∑ r : Fin d.ai1,
    ((fderiv ℝ (af5 p (d.fields r)) z (af5 p (d.fields r) z)) j +
      d.charts.d9V (d.fields r) ((chartAt E p).symm z) * af5 p (d.fields r) z j)
theorem adXT (p : M) (j : Fin n) :
    Qy ℝ ∞ (cgY d p j) (chartAt E p).target := by
  apply ContDiffOn.sum
  intro r _
  have hV := i9p p (d.fields r)
  have hDV := (hV.fderiv_of_isOpen (m := ∞) (chartAt E p).open_target (by simp)).clm_apply hV
  exact ((contDiffOn_piLp 2).mp hDV j).add
    ((euL p (d.charts.il4 (d.fields r))).mul
      (dSG p (d.fields r) j))
private theorem r7E (A : E →L[ℝ] ℝ) (v : E) :
    A v = ∑ j : Fin n, v j * A ((PiLp.basisFun 2 ℝ (Fin n)) j) := by
  have hv : (∑ j : Fin n, v j • (PiLp.basisFun 2 ℝ (Fin n)) j) = v := by
    simpa only [PiLp.basisFun_repr] using (PiLp.basisFun 2 ℝ (Fin n)).sum_repr v
  have h := congrArg A hv
  simpa only [map_sum, map_smul, smul_eq_mul] using h.symm
theorem adXU (p : M) (f : M → ℝ) (z : E) :
    kAV d.fields d.charts p f z =
      ∑ j : Fin n, cgY d p j z *
        fderiv ℝ (f ∘ (chartAt E p).symm) z ((PiLp.basisFun 2 ℝ (Fin n)) j) := by
  let A : E →L[ℝ] ℝ := fderiv ℝ (f ∘ (chartAt E p).symm) z
  let V (r : Fin d.ai1) : E := af5 p (d.fields r) z
  let Q (r : Fin d.ai1) : E := fderiv ℝ (af5 p (d.fields r)) z (V r)
  let B (r : Fin d.ai1) : ℝ :=
    d.charts.d9V (d.fields r) ((chartAt E p).symm z)
  change (∑ r : Fin d.ai1, (A (Q r) + B r * A (V r))) =
    ∑ j : Fin n, (∑ r : Fin d.ai1, ((Q r) j + B r * V r j)) *
      A ((PiLp.basisFun 2 ℝ (Fin n)) j)
  calc
    _ = ∑ r : Fin d.ai1, ∑ j : Fin n,
        ((Q r) j + B r * V r j) * A ((PiLp.basisFun 2 ℝ (Fin n)) j) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [r7E A (Q r), r7E A (V r),
        Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
theorem jIz : Qq (L.aHt a) :=
  gh3 a.val.1.val (L.bI7 a)
    (L.bvT a) (L.eRG a)
theorem ily :
    tsupport (L.aHt a) ⊆ (chartAt E a.val.1.val).target :=
  (L.fjj a).trans (L.db3 a)
def cI2 (θ : 𝓢(E, ℝ))
    (hθ : tsupport θ ⊆ tsupport (L.aHt a)) (b : E → ℝ)
    (hb : Qy ℝ ∞ b (chartAt E a.val.1.val).target) : 𝓢(E, ℝ) :=
  cbw θ ((jIz d L a).of_isClosed_subset (isClosed_tsupport θ) hθ)
    (chartAt E a.val.1.val).open_target (hθ.trans (ily d L a)) b hb
@[simp] theorem gBK (θ : 𝓢(E, ℝ))
    (hθ : tsupport θ ⊆ tsupport (L.aHt a)) (b : E → ℝ)
    (hb : Qy ℝ ∞ b (chartAt E a.val.1.val).target) (x : E) :
    cI2 d L a θ hθ b hb x = θ x * b x := rfl
theorem gBL (θ : 𝓢(E, ℝ))
    (hθ : tsupport θ ⊆ tsupport (L.aHt a)) (b : E → ℝ)
    (hb : Qy ℝ ∞ b (chartAt E a.val.1.val).target) :
    tsupport (cI2 d L a θ hθ b hb) ⊆ tsupport (L.aHt a) :=
  tsupport_mul_subset_left.trans hθ
def d9P : 𝓢(E, ℝ) :=
  -∑ i : Fin n, ∑ j : Fin n,
    cI2 d L a
      (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j}
        (∂_{(PiLp.basisFun 2 ℝ (Fin n)) i} (L.aHt a)))
      ((SchwartzMap.tsupport_lineDerivOp_subset _ _).trans
        (SchwartzMap.tsupport_lineDerivOp_subset _ _))
      (bvW g a.val.1.val i j) (doW g a.val.1.val i j)
def dSK (r : Fin d.ai1) : 𝓢(E, ℝ) :=
  (∑ j : Fin n, cI2 d L a (L.aHt a) (Subset.refl _)
    (fun z => cgY d a.val.1.val j z *
      c6x g d.fields a.val.1.val j r z)
    ((adXT d a.val.1.val j).mul
      (kAW g d.fields a.val.1.val j r))) -
  ∑ i : Fin n, ∑ j : Fin n,
    (cI2 d L a (∂_{(PiLp.basisFun 2 ℝ (Fin n)) i} (L.aHt a))
      (SchwartzMap.tsupport_lineDerivOp_subset _ _)
      (fun z => bvW g a.val.1.val i j z *
        c6x g d.fields a.val.1.val j r z)
      ((doW g a.val.1.val i j).mul
        (kAW g d.fields a.val.1.val j r)) +
    cI2 d L a (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j} (L.aHt a))
      (SchwartzMap.tsupport_lineDerivOp_subset _ _)
      (fun z => bvW g a.val.1.val i j z *
        c6x g d.fields a.val.1.val i r z)
      ((doW g a.val.1.val i j).mul
        (kAW g d.fields a.val.1.val i r)))
private theorem nzi {ι : Type*} [Fintype ι]
    (f : ι → 𝓢(E, ℝ)) {K : Set E} (hK : IsClosed K)
    (hf : ∀ i, tsupport (f i) ⊆ K) : tsupport ((∑ i, f i : 𝓢(E, ℝ)) : E → ℝ) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hxK
  apply hx
  simp only [sum_apply]
  exact Finset.sum_eq_zero (fun i _ => image_eq_zero_of_notMem_tsupport (fun hi => hxK (hf i hi)))
theorem jIw :
    tsupport (d9P d L a) ⊆ tsupport (L.aHt a) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hxK
  apply hx
  have hz (i j : Fin n) :
      (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j}
        (∂_{(PiLp.basisFun 2 ℝ (Fin n)) i} (L.aHt a))) x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ht => hxK
      (SchwartzMap.tsupport_lineDerivOp_subset _ _
        (SchwartzMap.tsupport_lineDerivOp_subset _ _ ht)))
  simp only [d9P, neg_apply, sum_apply, gBK,
    hz, zero_mul, Finset.sum_const_zero, neg_zero]
theorem gBN (r : Fin d.ai1) :
    tsupport (dSK d L a r) ⊆ tsupport (L.aHt a) := by
  unfold dSK
  apply (tsupport_sub _ _).trans
  apply union_subset
  · apply nzi _ (isClosed_tsupport _)
    intro j
    exact gBL d L a _ _ _ _
  · apply nzi _ (isClosed_tsupport _)
    intro i
    apply nzi _ (isClosed_tsupport _)
    intro j
    exact (tsupport_add _ _).trans (union_subset
      (gBL d L a _ _ _ _) (gBL d L a _ _ _ _))
theorem adXV (x : E) :
    d9P d L a x =
      -(∑ i : Fin n, ∑ j : Fin n, bvW g a.val.1.val i j x *
        (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j}
          (∂_{(PiLp.basisFun 2 ℝ (Fin n)) i} (L.aHt a))) x) := by
  simp only [d9P, SchwartzMap.neg_apply, SchwartzMap.sum_apply,
    gBK]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
theorem adXW (r : Fin d.ai1) (x : E) :
    dSK d L a r x =
      L.aHt a x * (∑ j : Fin n, cgY d a.val.1.val j x *
        c6x g d.fields a.val.1.val j r x) -
      ∑ i : Fin n, ∑ j : Fin n, bvW g a.val.1.val i j x *
        ((∂_{(PiLp.basisFun 2 ℝ (Fin n)) i} (L.aHt a)) x *
          c6x g d.fields a.val.1.val j r x +
        (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j} (L.aHt a)) x *
          c6x g d.fields a.val.1.val i r x) := by
  simp only [dSK, SchwartzMap.sub_apply, SchwartzMap.sum_apply,
    SchwartzMap.add_apply, gBK, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem r7F (ab : d.agP)
    (h : alv (n := n) (M := M)) :
    d.byx L a ab h =
      cI2 d L a (L.aHt a) (Subset.refl _)
        (aps d.fields h ab ∘ (L.chart a).symm)
        (euL a.val.1.val (bC3 d.fields h ab)) := by
  ext x
  exact (L.lBd a (aps d.fields h ab) x).symm
theorem adXX (ab : d.agP)
    (h : alv (n := n) (M := M)) :
    tsupport (d.byx L a ab h) ⊆ tsupport (L.aHt a) := by
  rw [r7F]
  exact gBL d L a _ _ _ _
theorem adXY (θ : 𝓢(E, ℝ))
    (hθ : tsupport θ ⊆ tsupport (L.aHt a)) (f : E → ℝ)
    (hf : Qy ℝ ∞ f (L.chart a).target) (x v : E) :
    (∂_{v} (cI2 d L a θ hθ f hf)) x =
      θ x * fderiv ℝ f x v + f x * (∂_{v} θ) x := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact ny9 θ (L.chart a).open_target
    (hθ.trans (ily d L a)) hf x v
theorem adXZ (θ : 𝓢(E, ℝ))
    (hθ : tsupport θ ⊆ tsupport (L.aHt a)) (f : E → ℝ)
    (hf : Qy ℝ ∞ f (L.chart a).target) {x : E}
    (hx : x ∈ (L.chart a).target) (v w : E) :
    (∂_{w} (∂_{v} (cI2 d L a θ hθ f hf))) x =
      θ x * fderiv ℝ (fderiv ℝ f) x v w +
        (∂_{v} θ) x * fderiv ℝ f x w +
        (∂_{w} θ) x * fderiv ℝ f x v + f x * (∂_{w} (∂_{v} θ)) x := by
  have hfc := hf.contDiffAt ((L.chart a).open_target.mem_nhds hx)
  have hdf := ((hf.fderiv_of_isOpen (m := ∞) (L.chart a).open_target (by simp)).contDiffAt
    ((L.chart a).open_target.mem_nhds hx)).differentiableAt (by simp)
  have fO : ((∂_{v} (cI2 d L a θ hθ f hf) : 𝓢(E, ℝ)) : E → ℝ) =
      fun y => θ y * fderiv ℝ f y v + f y * (∂_{v} θ) y := by
    funext y
    exact adXY d L a θ hθ f hf y v
  have hθv : Qu ℝ ((∂_{v} θ : 𝓢(E, ℝ)) : E → ℝ) x :=
    (∂_{v} θ : 𝓢(E, ℝ)).differentiableAt
  have hleft : Qu ℝ (fun y => θ y * fderiv ℝ f y v) x :=
    θ.differentiableAt.mul (hdf.clm_apply (differentiableAt_const v))
  have hright : Qu ℝ (fun y => f y * (∂_{v} θ) y) x :=
    (hfc.differentiableAt (by simp)).mul hθv
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fO,
    fderiv_fun_add hleft hright,
    ContinuousLinearMap.add_apply,
    fderiv_fun_mul (c := (θ : E → ℝ)) (d := fun y => fderiv ℝ f y v)
      θ.differentiableAt (hdf.clm_apply (differentiableAt_const v)),
    fderiv_fun_mul (c := f) (d := ((∂_{v} θ : 𝓢(E, ℝ)) : E → ℝ))
      (hfc.differentiableAt (by simp)) hθv,
    fderiv_clm_apply hdf (differentiableAt_const v)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, fderiv_const_apply, ContinuousLinearMap.zero_apply,
    map_zero, zero_add, smul_eq_mul]
  rw [(hfc.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)).eq w v]
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  ring
def cBj (θ : 𝓢(E, ℝ)) : Lp ℝ 2 d.charts.measure →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  (dwe θ (L.aKS a).measurableSet).comp
    (bg2.dCV (L.chart a) (L.aKS a).measurableSet
      (L.db3 a) (L.doQ a) (L.d9F a))
theorem lAF (θ : 𝓢(E, ℝ))
    (hθ : tsupport θ ⊆ tsupport (L.aHt a))
    {f : M → ℝ} (hf : MemLp f 2 d.charts.measure) :
    cBj d L a θ (hf.toLp f) =ᵐ[volume]
      fun x => θ x * f ((L.chart a).symm x) := by
  have hp := bg2.gBe (L.chart a)
    (L.aKS a).measurableSet (L.db3 a)
    (L.doQ a) (L.d9F a) hf
  filter_upwards [i9h θ (L.aKS a).measurableSet
    (hθ.trans (L.fjj a))
    (bg2.dCV (L.chart a) (L.aKS a).measurableSet
      (L.db3 a) (L.doQ a) (L.d9F a) (hf.toLp f)),
    (ae_restrict_iff' (L.aKS a).measurableSet).mp hp] with x j8 hpx
  apply j8.trans
  by_cases hx : x ∈ L.region a
  · exact congrArg (fun q : ℝ => θ x * q) (hpx hx)
  · have hz : θ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht => hx (L.fjj a (hθ ht)))
    simp only [hz, zero_mul]
theorem lAJ (θ : 𝓢(E, ℝ))
    (hθ : tsupport θ ⊆ tsupport (L.aHt a)) (ab : d.agP)
    (h : alv (n := n) (M := M)) :
    cBj d L a θ (d.aTD ab (a9c d.fields d.charts.measure h))
      =ᵐ[volume] fun x => θ x * aps d.fields h ab ((L.chart a).symm x) := by
  let hf := kAX d.fields d.charts.measure h ab.1 ab.2
  have heq : d.aTD ab (a9c d.fields d.charts.measure h) =
      hf.toLp (aps d.fields h ab) := by
    apply Lp.ext
    exact (d.jJm ab h).trans hf.coeFn_toLp.symm
  rw [heq]
  exact lAF d L a θ hθ hf
theorem lAG (θ : 𝓢(E, ℝ))
    (hθ : tsupport θ ⊆ tsupport (L.aHt a)) (r : Fin d.ai1)
    (ab : d.agP) (h : alv (n := n) (M := M)) :
    cBj d L a θ
      (d.dC3 r ab (bkY d.fields d.charts.measure h))
      =ᵐ[volume] fun x => θ x *
        ae1 (d.fields r) (aps d.fields h ab) ((L.chart a).symm x) := by
  let hf := nzj d.fields d.charts.measure h r ab.1 ab.2
  have heq : d.dC3 r ab (bkY d.fields d.charts.measure h) =
      hf.toLp (ae1 (d.fields r) (aps d.fields h ab)) := by
    apply Lp.ext
    exact (d.adX0 r ab h).trans hf.coeFn_toLp.symm
  rw [heq]
  exact lAF d L a θ hθ hf
theorem adX1 {f : M → ℝ}
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {x : E} (hx : x ∈ (L.chart a).target) :
    (∑ r : Fin d.ai1, dSK d L a r x *
      ae1 (d.fields r) f ((L.chart a).symm x)) =
    L.aHt a x * (∑ j : Fin n, cgY d a.val.1.val j x *
      fderiv ℝ (f ∘ (L.chart a).symm) x ((PiLp.basisFun 2 ℝ (Fin n)) j)) -
    ∑ i : Fin n, ∑ j : Fin n, bvW g a.val.1.val i j x *
      ((∂_{(PiLp.basisFun 2 ℝ (Fin n)) i} (L.aHt a)) x *
        fderiv ℝ (f ∘ (L.chart a).symm) x ((PiLp.basisFun 2 ℝ (Fin n)) j) +
      (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j} (L.aHt a)) x *
        fderiv ℝ (f ∘ (L.chart a).symm) x ((PiLp.basisFun 2 ℝ (Fin n)) i)) := by
  let D (r : Fin d.ai1) := ae1 (d.fields r) f ((L.chart a).symm x)
  let C (j : Fin n) (r : Fin d.ai1) :=
    c6x g d.fields a.val.1.val j r x
  have jU (j : Fin n) :
      fderiv ℝ (f ∘ (L.chart a).symm) x ((PiLp.basisFun 2 ℝ (Fin n)) j) =
        ∑ r, C j r * D r :=
    r7G g d.fields d.bXm a.val.1.val hf hx j
  have hrow (b : Fin n → ℝ) :
      (∑ r, (∑ j, b j * C j r) * D r) = ∑ j, b j * (∑ r, C j r * D r) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, mul_assoc]
  simp_rw [adXW, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · calc
      _ = L.aHt a x *
          ∑ r, (∑ j, cgY d a.val.1.val j x * C j r) * D r := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
      _ = _ := by rw [hrow]; simp_rw [jU]
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [jU, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    dsimp only [C, D]
    ring
theorem adX2 (ab : d.agP)
    (h : alv (n := n) (M := M)) (x : E) :
    -(∑ i : Fin n, ∑ j : Fin n, bvW g a.val.1.val i j x *
      (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j}
        (∂_{(PiLp.basisFun 2 ℝ (Fin n)) i} (d.byx L a ab h))) x) =
    L.aHt a x *
      a3c d.fields d.charts (aps d.fields h ab) ((L.chart a).symm x) +
    d9P d L a x * aps d.fields h ab ((L.chart a).symm x) +
    ∑ r : Fin d.ai1, dSK d L a r x *
      ae1 (d.fields r) (aps d.fields h ab) ((L.chart a).symm x) := by
  by_cases hx : x ∈ (L.chart a).target
  · have hq := bC3 d.fields h ab
    have gef := euL a.val.1.val hq
    have aCM := adX3 d.fields d.charts g d.bXm
      a.val.1.val hq.contMDiffOn hx
    change a3c d.fields d.charts (aps d.fields h ab)
        ((chartAt E a.val.1.val).symm x) =
      -(∑ i : Fin n, ∑ j : Fin n, bvW g a.val.1.val i j x *
        fderiv ℝ (fderiv ℝ (aps d.fields h ab ∘ (chartAt E a.val.1.val).symm)) x
          ((PiLp.basisFun 2 ℝ (Fin n)) i) ((PiLp.basisFun 2 ℝ (Fin n)) j)) -
        kAV d.fields d.charts a.val.1.val (aps d.fields h ab) x
      at aCM
    have fO := adX1 d L a hq hx
    have hlocal := r7F d L a ab h
    dsimp only [aXl.chart, a6P.chart] at fO hlocal ⊢
    rw [aCM, adXU, adXV,
      fO, hlocal]
    simp_rw [adXZ d L a _ _ _ gef hx]
    simp only [Function.comp_apply, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul, mul_assoc, mul_comm, mul_left_comm]
    ring
  · have hxs : x ∉ tsupport (L.aHt a) :=
      fun ht => hx (ily d L a ht)
    have hz := image_eq_zero_of_notMem_tsupport hxs
    have hzero := image_eq_zero_of_notMem_tsupport
      (fun ht => hxs (jIw d L a ht))
    have fO (r : Fin d.ai1) := image_eq_zero_of_notMem_tsupport
      (fun ht => hxs (gBN d L a r ht))
    have kJ (i j : Fin n) :
        (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j}
          (∂_{(PiLp.basisFun 2 ℝ (Fin n)) i} (d.byx L a ab h))) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hxs
        (adXX d L a ab h
          (SchwartzMap.tsupport_lineDerivOp_subset _ _
            (SchwartzMap.tsupport_lineDerivOp_subset _ _ ht))))
    simp only [hz, hzero, fO, kJ, mul_zero, zero_mul, Finset.sum_const_zero,
      neg_zero, add_zero, zero_add]
def bvV (ab : d.agP) : d.Form →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  (L.aVO a).comp (d.bvV ab) +
    (cBj d L a (d9P d L a)).comp ((d.aTD ab).comp d.inclusion) +
    ∑ r : Fin d.ai1,
      (cBj d L a (dSK d L a r)).comp (d.dC3 r ab)
theorem gBM (ab : d.agP)
    (h : alv (n := n) (M := M)) :
    bvV d L a ab (bkY d.fields d.charts.measure h) =ᵐ[volume]
      fun x => L.aHt a x *
        d9O d.fields d.charts g ((L.chart a).symm x)
          (probes d.fields h ((L.chart a).symm x))
          (cSd d.fields h ((L.chart a).symm x)) ab +
        d9P d L a x * aps d.fields h ab ((L.chart a).symm x) +
        ∑ r : Fin d.ai1, dSK d L a r x *
          ae1 (d.fields r) (aps d.fields h ab) ((L.chart a).symm x) := by
  let z := bkY d.fields d.charts.measure h
  let p : M → ℝ := fun x => d9O d.fields d.charts g x
    (probes d.fields h x) (cSd d.fields h x) ab
  have hp : MemLp p 2 d.charts.measure :=
    (Lp.memLp (d.bvV ab z)).ae_eq (d.gBM ab h)
  have bHP : d.bvV ab z = hp.toLp p := by
    apply Lp.ext
    exact (d.gBM ab h).trans hp.coeFn_toLp.symm
  have hloc := L.lAI a hp
  rw [← bHP] at hloc
  let V := cBj d L a (d9P d L a)
    (d.aTD ab (a9c d.fields d.charts.measure h))
  let D (r : Fin d.ai1) := cBj d L a (dSK d L a r)
    (d.dC3 r ab z)
  simp only [bvV, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, byw.Data.inclusion, nzk]
  change (L.aVO a (d.bvV ab z) + V + ∑ r, D r) =ᵐ[volume] _
  filter_upwards [hloc,
    lAJ d L a (d9P d L a)
      (jIw d L a) ab h,
    ae_all_iff.mpr (fun r => lAG d L a
      (dSK d L a r) (gBN d L a r) r ab h),
    Lp.coeFn_add (L.aVO a (d.bvV ab z)) V,
    Lp.coeFn_add (L.aVO a (d.bvV ab z) + V) (∑ r, D r),
    Lp.coeFn_fun_finsetSum Finset.univ D] with x hpv hv hd hadd hadd' hsum
  rw [hadd', Pi.add_apply, hadd, Pi.add_apply, hsum, hpv, hv]
  congr 1
  exact Finset.sum_congr rfl (fun r _ => hd r)
theorem adX4 (ab : d.agP)
    (h : alv (n := n) (M := M)) :
    (L.aVO a (d.aTD ab
      (a9c d.fields d.charts.measure (bdV d.fields d.charts g h))) +
      bvV d L a ab (bkY d.fields d.charts.measure h)) =ᵐ[volume]
      fun x => -(∑ i : Fin n, ∑ j : Fin n, bvW g a.val.1.val i j x *
        (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j}
          (∂_{(PiLp.basisFun 2 ℝ (Fin n)) i} (d.byx L a ab h))) x) := by
  have hloc := lAJ d L a (L.aHt a)
    (Subset.refl _) ab (bdV d.fields d.charts g h)
  change L.aVO a (d.aTD ab
    (a9c d.fields d.charts.measure (bdV d.fields d.charts g h)))
      =ᵐ[volume] _ at hloc
  filter_upwards [hloc, gBM d L a ab h,
    Lp.coeFn_add
      (L.aVO a (d.aTD ab
        (a9c d.fields d.charts.measure (bdV d.fields d.charts g h))))
      (bvV d L a ab (bkY d.fields d.charts.measure h))]
      with x hl hs hadd
  rw [hadd, Pi.add_apply, hl, hs, adX2,
    adX5 d.fields d.charts g d.bXm h ab]
  change _ = L.aHt a x * (aps d.fields
    (bdV d.fields d.charts g h) ab ((L.chart a).symm x) + _) + _ + _
  ring
def g3e (φ : 𝓢(E, ℝ)) (hφ : Qq φ)
    (hφU : tsupport φ ⊆ (L.chart a).target) : 𝓢(E, ℝ) :=
  -∑ i : Fin n, ∑ j : Fin n,
    ∂_{(PiLp.basisFun 2 ℝ (Fin n)) i}
      (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j}
        (cbw φ hφ (L.chart a).open_target hφU
          (bvW g a.val.1.val i j)
          (doW g a.val.1.val i j)))
theorem adX6 (f φ : 𝓢(E, ℝ)) (hφ : Qq φ)
    (hφU : tsupport φ ⊆ (L.chart a).target) :
    inner ℝ (f.toLp 2 volume) ((g3e d L a φ hφ hφU).toLp 2 volume) =
      ∫ x, -(∑ i : Fin n, ∑ j : Fin n, bvW g a.val.1.val i j x *
        (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j}
          (∂_{(PiLp.basisFun 2 ℝ (Fin n)) i} f)) x) * φ x := by
  let b (i j : Fin n) : 𝓢(E, ℝ) :=
    cbw φ hφ (L.chart a).open_target hφU
      (bvW g a.val.1.val i j)
      (doW g a.val.1.val i j)
  let D (i j : Fin n) : 𝓢(E, ℝ) :=
    ∂_{(PiLp.basisFun 2 ℝ (Fin n)) j}
      (∂_{(PiLp.basisFun 2 ℝ (Fin n)) i} f)
  have hi (i j : Fin n) : Integrable (fun x => D i j x * b i j x) :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) (D i j) (b i j)).integrable
  have b96 (i j : Fin n) :
      inner ℝ (f.toLp 2 volume)
        ((∂_{(PiLp.basisFun 2 ℝ (Fin n)) i}
          (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j} (b i j))).toLp 2 volume) =
      ∫ x, D i j x * b i j x := by
    rw [jIj, jIj, neg_neg,
      i9j]
  calc
    _ = -(∑ i : Fin n, ∑ j : Fin n, ∫ x, D i j x * b i j x) := by
      change inner ℝ (SchwartzMap.toLpCLM ℝ ℝ 2 volume f)
        (SchwartzMap.toLpCLM ℝ ℝ 2 volume
          (-∑ i : Fin n, ∑ j : Fin n,
            ∂_{(PiLp.basisFun 2 ℝ (Fin n)) i}
              (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j} (b i j)))) = _
      simp only [map_neg, map_sum, inner_neg_right, inner_sum,
        SchwartzMap.toLpCLM_apply, b96]
    _ = -(∫ x, ∑ i : Fin n, ∑ j : Fin n, D i j x * b i j x) := by
      rw [integral_finsetSum Finset.univ
        (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      simp_rw [integral_finsetSum Finset.univ (fun j _ => hi _ j)]
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      simp only [b, lAO, D, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
theorem adX7 (ab : d.agP)
    (h : alv (n := n) (M := M)) (φ : 𝓢(E, ℝ))
    (hφ : Qq φ) (hφU : tsupport φ ⊆ (L.chart a).target) :
    inner ℝ (d.bOF L a ab (bkY d.fields d.charts.measure h))
      ((g3e d L a φ hφ hφU).toLp 2 volume) =
    inner ℝ
      (L.aVO a (d.aTD ab
        (a9c d.fields d.charts.measure (bdV d.fields d.charts g h))) +
        bvV d L a ab (bkY d.fields d.charts.measure h))
      (φ.toLp 2 volume) := by
  rw [d.jIh, adX6, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [adX4 d L a ab h, φ.coeFn_toLp 2 volume]
    with x hsource af3
  rw [hsource, af3, Real.inner_apply]
theorem adX8 (ab : d.agP) (z : d.Form)
    (φ : 𝓢(E, ℝ)) (hφ : Qq φ)
    (hφU : tsupport φ ⊆ (L.chart a).target) :
    inner ℝ (d.bOF L a ab z)
      ((g3e d L a φ hφ hφU).toLp 2 volume) =
    inner ℝ (bkY d.fields d.charts.measure (d1C d L a ab φ)) z -
      inner ℝ (a9c d.fields d.charts.measure (d1C d L a ab φ))
        (d.inclusion z) +
      inner ℝ (bvV d L a ab z) (φ.toLp 2 volume) := by
  have heq :
      (fun z : d.Form => inner ℝ (d.bOF L a ab z)
        ((g3e d L a φ hφ hφU).toLp 2 volume)) =
      (fun z : d.Form =>
        inner ℝ (bkY d.fields d.charts.measure (d1C d L a ab φ)) z -
          inner ℝ (a9c d.fields d.charts.measure (d1C d L a ab φ))
            (d.inclusion z) +
          inner ℝ (bvV d L a ab z) (φ.toLp 2 volume)) := by
    apply (fRE d.fields d.charts.measure).equalizer
      ((d.bOF L a ab).continuous.inner continuous_const)
      (((continuous_const.inner continuous_id).sub
        (continuous_const.inner d.inclusion.continuous)).add
          ((bvV d L a ab).continuous.inner continuous_const))
    funext h
    dsimp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, id_eq]
    rw [adX7, inner_add_left]
    have zF := r7H d.fields d.charts g d.bXm h
      (bkY d.fields d.charts.measure (d1C d L a ab φ))
    rw [nzk, inner_add_right,
      kAU d L a ab φ] at zF
    change _ = inner ℝ
      (bkY d.fields d.charts.measure (d1C d L a ab φ))
      (bkY d.fields d.charts.measure h) -
      inner ℝ (a9c d.fields d.charts.measure (d1C d L a ab φ))
        (a9c d.fields d.charts.measure h) + _
    rw [kAU d L a ab φ]
    rw [kAU d L a ab φ] at zF
    linarith only [zF]
  exact congrFun heq z
theorem adX9 {u b : d.Value} (hb : d.euM u b) :
    ∃ z : d.Form, d.inclusion z = u ∧ ‖z‖ ≤ ‖u‖ + ‖b‖ ∧
      ∀ (ab : d.agP) (φ : 𝓢(E, ℝ)) (hφ : Qq φ)
        (hφU : tsupport φ ⊆ (L.chart a).target),
        inner ℝ (L.aVO a (d.aTD ab u))
          ((g3e d L a φ hφ hφU).toLp 2 volume) =
        inner ℝ (L.aVO a (d.aTD ab b) + bvV d L a ab z)
          (φ.toLp 2 volume) := by
  obtain ⟨z, hz, zF⟩ := (d.adYa u b).mp hb
  refine ⟨z, hz, d.adYb hz zF, ?_⟩
  intro ab φ hφ hφU
  have hid := adX8 d L a ab z φ hφ hφU
  have af3 := zF (bkY d.fields d.charts.measure
    (d1C d L a ab φ))
  change inner ℝ (bkY d.fields d.charts.measure
    (d1C d L a ab φ)) z =
      inner ℝ (a9c d.fields d.charts.measure (d1C d L a ab φ)) (u + b)
    at af3
  rw [inner_add_right] at af3
  change inner ℝ (L.aVO a (d.aTD ab (d.inclusion z))) _ = _ at hid
  rw [hz, af3, add_sub_cancel_left, kAU d L a ab φ,
    ← inner_add_left] at hid
  exact hid
theorem o6L (ab : d.agP) (z : d.Form)
    (i : Fin n) (φ : 𝓢(E, ℝ)) :
    inner ℝ (d.bOF L a ab z)
      ((∂_{(PiLp.basisFun 2 ℝ (Fin n)) i} φ).toLp 2 volume) =
      -inner ℝ (d.bOG L a ab i z) (φ.toLp 2 volume) := by
  have heq :
      (fun z : d.Form => inner ℝ (d.bOF L a ab z)
        ((∂_{(PiLp.basisFun 2 ℝ (Fin n)) i} φ).toLp 2 volume)) =
      (fun z : d.Form => -inner ℝ (d.bOG L a ab i z) (φ.toLp 2 volume)) := by
    apply (fRE d.fields d.charts.measure).equalizer
      ((d.bOF L a ab).continuous.inner continuous_const)
      (((d.bOG L a ab i).continuous.inner continuous_const).neg)
    funext h
    dsimp only [Function.comp_apply, Pi.neg_apply]
    rw [d.jIh, d.o6I]
    simpa only [PiLp.basisFun_apply] using
      jIj (d.byx L a ab h) φ (EuclideanSpace.single i 1)
  exact congrFun heq z
theorem adYc (ab : d.agP) (z : d.Form)
    (φ : 𝓢(E, ℝ)) (hφ : Qq φ)
    (hφU : tsupport φ ⊆ (L.chart a).target) :
    inner ℝ (d.bOF L a ab z)
      ((g3e d L a φ hφ hφU).toLp 2 volume) =
      ∑ i : Fin n, ∑ j : Fin n, inner ℝ (d.bOG L a ab i z)
        ((∂_{(PiLp.basisFun 2 ℝ (Fin n)) j}
          (cbw φ hφ (L.chart a).open_target hφU
            (bvW g a.val.1.val i j)
            (doW g a.val.1.val i j))).toLp 2 volume) := by
  change inner ℝ (d.bOF L a ab z)
    (SchwartzMap.toLpCLM ℝ ℝ 2 volume
      (-∑ i : Fin n, ∑ j : Fin n,
        ∂_{(PiLp.basisFun 2 ℝ (Fin n)) i}
          (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j}
            (cbw φ hφ (L.chart a).open_target hφU
              (bvW g a.val.1.val i j)
              (doW g a.val.1.val i j))))) = _
  simp only [map_neg, map_sum, inner_neg_right, inner_sum,
    SchwartzMap.toLpCLM_apply, o6L,
    Finset.sum_neg_distrib, neg_neg]
theorem adYd {u b : d.Value} (hb : d.euM u b) :
    ∃ z : d.Form, d.inclusion z = u ∧ ‖z‖ ≤ ‖u‖ + ‖b‖ ∧
      ∀ (ab : d.agP) (φ : 𝓢(E, ℝ)) (hφ : Qq φ)
        (hφU : tsupport φ ⊆ (L.chart a).target),
        (∑ i : Fin n, ∑ j : Fin n, inner ℝ (d.bOG L a ab i z)
          ((∂_{(PiLp.basisFun 2 ℝ (Fin n)) j}
            (cbw φ hφ (L.chart a).open_target hφU
              (bvW g a.val.1.val i j)
              (doW g a.val.1.val i j))).toLp 2 volume)) =
          inner ℝ (L.aVO a (d.aTD ab b) + bvV d L a ab z)
            (φ.toLp 2 volume) := by
  obtain ⟨z, hz, hnorm, heq⟩ := adX9 d L a hb
  refine ⟨z, hz, hnorm, ?_⟩
  intro ab φ hφ hφU
  rw [← adYc]
  change inner ℝ (L.aVO a (d.aTD ab (d.inclusion z))) _ = _
  rw [hz]
  exact heq ab φ hφ hφU
theorem adYe (i j : Fin n) :
    Qy ℝ ∞
      (fun x => fderiv ℝ (bvW g a.val.1.val i j) x
        ((PiLp.basisFun 2 ℝ (Fin n)) j)) (L.chart a).target :=
  ((doW g a.val.1.val i j).fderiv_of_isOpen
    (L.chart a).open_target (by simp)).clm_apply contDiffOn_const
def ilE (φ : 𝓢(E, ℝ)) (hφ : Qq φ)
    (hφU : tsupport φ ⊆ (L.chart a).target) (i j : Fin n) : 𝓢(E, ℝ) :=
  cbw (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j} φ)
    (hφ.of_isClosed_subset (isClosed_tsupport _)
      (SchwartzMap.tsupport_lineDerivOp_subset _ _))
    (L.chart a).open_target ((SchwartzMap.tsupport_lineDerivOp_subset _ _).trans hφU)
    (bvW g a.val.1.val i j) (doW g a.val.1.val i j)
def ilF (φ : 𝓢(E, ℝ)) (hφ : Qq φ)
    (hφU : tsupport φ ⊆ (L.chart a).target) (i j : Fin n) : 𝓢(E, ℝ) :=
  cbw φ hφ (L.chart a).open_target hφU
    (fun x => fderiv ℝ (bvW g a.val.1.val i j) x
      ((PiLp.basisFun 2 ℝ (Fin n)) j))
    (adYe d L a i j)
theorem adYf (φ : 𝓢(E, ℝ)) (hφ : Qq φ)
    (hφU : tsupport φ ⊆ (L.chart a).target) (i j : Fin n) :
    (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j}
      (cbw φ hφ (L.chart a).open_target hφU
        (bvW g a.val.1.val i j)
        (doW g a.val.1.val i j))) =
      ilE d L a φ hφ hφU i j + ilF d L a φ hφ hφU i j := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (fun y => φ y * bvW g a.val.1.val i j y) x
      ((PiLp.basisFun 2 ℝ (Fin n)) j) =
    (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j} φ) x * bvW g a.val.1.val i j x +
      φ x * fderiv ℝ (bvW g a.val.1.val i j) x
        ((PiLp.basisFun 2 ℝ (Fin n)) j)
  rw [ny9 φ (L.chart a).open_target hφU
    (doW g a.val.1.val i j),
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  ring
theorem adYg (φ : 𝓢(E, ℝ)) (hφ : Qq φ)
    (hφU : tsupport φ ⊆ (L.chart a).target) (i j : Fin n) :
    (∂_{(PiLp.basisFun 2 ℝ (Fin n)) j}
      (cbw φ hφ (L.chart a).open_target hφU
        (bvW g a.val.1.val i j)
        (doW g a.val.1.val i j))).toLp 2 volume =
      (ilE d L a φ hφ hφU i j).toLp 2 volume +
        (ilF d L a φ hφ hφU i j).toLp 2 volume := by
  change SchwartzMap.toLpCLM ℝ ℝ 2 volume _ = _
  rw [adYf, map_add]
  rfl
theorem vXY {u b : d.Value} (hb : d.euM u b) :
    ∃ z : d.Form, d.inclusion z = u ∧ ‖z‖ ≤ ‖u‖ + ‖b‖ ∧
      ∀ (ab : d.agP) (φ : 𝓢(E, ℝ)) (hφ : Qq φ)
        (hφU : tsupport φ ⊆ (L.chart a).target),
        (∑ i : Fin n, ∑ j : Fin n, inner ℝ (d.bOG L a ab i z)
          ((ilE d L a φ hφ hφU i j).toLp 2 volume)) =
          inner ℝ (L.aVO a (d.aTD ab b) + bvV d L a ab z)
            (φ.toLp 2 volume) -
            ∑ i : Fin n, ∑ j : Fin n, inner ℝ (d.bOG L a ab i z)
              ((ilF d L a φ hφ hφU i j).toLp 2 volume) := by
  obtain ⟨z, hz, hnorm, heq⟩ := adYd d L a hb
  refine ⟨z, hz, hnorm, ?_⟩
  intro ab φ hφ hφU
  have h := heq ab φ hφ hφU
  simp only [adYg, inner_add_right, Finset.sum_add_distrib] at h
  exact eq_sub_iff_add_eq.mpr h
end PoincareMT.jIs
end
end
section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 800000
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.byw
open aw8 cgR c1P
section ad1Z
variable {X E : Type*} [Qh X]
  [Ql E] [Qx ℝ E] (μ : Measure X)
private def i9C (e : E ≃ₗᵢ[ℝ] E) : Lp E 2 μ ≃ₗᵢ[ℝ] Lp E 2 μ := by
  let A := e.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ
  let B := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ
  refine {
    toFun := A
    invFun := B
    left_inv := ?_
    right_inv := ?_
    map_add' := map_add A
    map_smul' := fun c f => map_smul A c f
    norm_map' := ?_
  }
  · intro f
    apply Lp.ext
    filter_upwards [e.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (A f),
      e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL f] with x hx hy
    rw [hx, hy]
    exact e.symm_apply_apply (f x)
  · intro f
    apply Lp.ext
    filter_upwards [e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (B f),
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL f] with x hx hy
    rw [hx, hy]
    exact e.apply_symm_apply (f x)
  · intro f
    change ‖A f‖ = ‖f‖
    apply le_antisymm <;> apply Lp.norm_le_norm_of_ae_le
    · filter_upwards [e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL f] with x hx
      rw [hx]
      exact (e.norm_map (f x)).le
    · filter_upwards [e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL f] with x hx
      rw [hx]
      exact (e.norm_map (f x)).ge
private theorem kBj (e : E ≃ₗᵢ[ℝ] E) (f : Lp E 2 μ) :
    i9C μ e f =ᵐ[μ] fun x => e (f x) :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL f
private theorem r81 (e : E ≃ₗᵢ[ℝ] E)
    (he : Function.Involutive e) : Function.Involutive (i9C μ e) := by
  intro f
  apply Lp.ext
  filter_upwards [kBj μ e (i9C μ e f), kBj μ e f]
    with x hx hy
  rw [hx, hy]
  exact he (f x)
end ad1Z
section ad10
variable (iota : Type v) [Fintype iota]
def fAL : Coefficients iota ≃ₗᵢ[ℝ] Coefficients iota :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodComm iota iota)
@[simp] theorem afFZ (c : Coefficients iota) (a b : iota) :
    fAL iota c (a, b) = c (b, a) := rfl
theorem ad11 : Function.Involutive (fAL iota) := by
  intro c
  apply PiLp.ext
  rintro ⟨a, b⟩
  rfl
def i9D : bZk iota ≃ₗᵢ[ℝ] bZk iota :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.prodCongr (Equiv.refl iota) (Equiv.prodComm iota iota))
@[simp] theorem afF0 (c : bZk iota) (i a b : iota) :
    i9D iota c (i, a, b) = c (i, b, a) := rfl
theorem ad12 : Function.Involutive (i9D iota) := by
  intro c
  apply PiLp.ext
  rintro ⟨i, a, b⟩
  rfl
variable {X : Type*} [Qh X] (μ : Measure X)
def elp : Lp (Coefficients iota) 2 μ ≃ₗᵢ[ℝ] Lp (Coefficients iota) 2 μ :=
  i9C μ (fAL iota)
theorem ad13 (f : Lp (Coefficients iota) 2 μ) :
    elp iota μ f =ᵐ[μ] fun x => fAL iota (f x) :=
  kBj μ (fAL iota) f
theorem r82 : Function.Involutive (elp iota μ) :=
  r81 μ _ (ad11 iota)
def kBk :
    Lp (bZk iota) 2 μ ≃ₗᵢ[ℝ] Lp (bZk iota) 2 μ :=
  i9C μ (i9D iota)
theorem ad14 (f : Lp (bZk iota) 2 μ) :
    kBk iota μ f =ᵐ[μ] fun x => i9D iota (f x) :=
  kBj μ (i9D iota) f
theorem ad15 : Function.Involutive (kBk iota μ) :=
  r81 μ _ (ad12 iota)
end ad10
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [Qh M] [Qi M]
namespace Data
variable {g : RiemannianMetric n M} (d : Data g)
def dce (h : alv (n := n) (M := M)) :
    alv (n := n) (M := M) :=
  fi0 g d.fields
    (fun x => fAL (Fin d.ai1) (probes d.fields h x))
    (fun ab => cmL h (d.fields ab.2) (d.fields ab.1))
@[simp] theorem gB9 (h : alv (n := n) (M := M))
    (x : M) (v w : Qb (𝓡 n) x) :
    d.dce h x v w = h x w v := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have heq : fAL (Fin d.ai1) (probes d.fields h x) =
      encode (fun a => d.fields a x) (h x).flip := by
    apply PiLp.ext
    rintro ⟨a, b⟩
    rfl
  change decode (fun a => d.fields a x)
    (fAL (Fin d.ai1) (probes d.fields h x)) v w = _
  rw [heq, decode_encode (fun a => d.fields a x) (d.bXm x)]
  rfl
theorem r83 (h : alv (n := n) (M := M)) :
    elp (Fin d.ai1) d.charts.measure
        (bjl d.fields d.charts.measure h) =
      bjl d.fields d.charts.measure (d.dce h) := by
  apply Lp.ext
  filter_upwards [ad13 (Fin d.ai1) d.charts.measure
      (bjl d.fields d.charts.measure h), dSS d.fields d.charts.measure h,
    dSS d.fields d.charts.measure (d.dce h)] with x ht hh eHG
  rw [ht, hh, eHG]
  apply PiLp.ext
  rintro ⟨a, b⟩
  exact (d.gB9 h x (d.fields a x) (d.fields b x)).symm
theorem ad16 (h : alv (n := n) (M := M)) :
    kBk (Fin d.ai1) d.charts.measure
        (b8y d.fields d.charts.measure h) =
      b8y d.fields d.charts.measure (d.dce h) := by
  apply Lp.ext
  filter_upwards [ad14 (Fin d.ai1) d.charts.measure
      (b8y d.fields d.charts.measure h), fAK d.fields d.charts.measure h,
    fAK d.fields d.charts.measure (d.dce h)] with x ht hh eHG
  rw [ht, hh, eHG]
  apply PiLp.ext
  rintro ⟨i, a, b⟩
  have hfun : (fun y => h y (d.fields b y) (d.fields a y)) =
      (fun y => d.dce h y (d.fields a y) (d.fields b y)) := by
    funext y
    exact (d.gB9 h y (d.fields a y) (d.fields b y)).symm
  exact congrArg (fun q : M → ℝ =>
    (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q x (d.fields i x) : ℝ)) hfun
theorem r84 (v : d.Value) :
    elp (Fin d.ai1) d.charts.measure
      (v : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure) ∈
        bjm d.fields d.charts.measure := by
  refine (nzh d.fields d.charts.measure).induction_on v ?_ ?_
  · exact (bjl d.fields d.charts.measure).range.isClosed_topologicalClosure.preimage
      ((elp (Fin d.ai1) d.charts.measure).continuous.comp
        continuous_subtype_val)
  · intro h
    change elp (Fin d.ai1) d.charts.measure
        (bjl d.fields d.charts.measure h) ∈ _
    rw [d.r83 h]
    exact (a9c d.fields d.charts.measure (d.dce h)).property
def cjR : d.Value ≃ₗᵢ[ℝ] d.Value where
  toFun v := ⟨elp (Fin d.ai1) d.charts.measure v,
    d.r84 v⟩
  invFun v := ⟨elp (Fin d.ai1) d.charts.measure v,
    d.r84 v⟩
  left_inv v := Subtype.ext (r82 (Fin d.ai1) d.charts.measure v)
  right_inv v := Subtype.ext (r82 (Fin d.ai1) d.charts.measure v)
  map_add' v w := Subtype.ext (map_add (elp (Fin d.ai1) d.charts.measure)
    (v : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure)
    (w : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure))
  map_smul' c v := Subtype.ext (map_smul (elp (Fin d.ai1) d.charts.measure)
    c (v : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure))
  norm_map' v := (elp (Fin d.ai1) d.charts.measure).norm_map v
theorem nzW : Function.Involutive d.cjR :=
  d.cjR.left_inv
@[simp] theorem lBk (h : alv (n := n) (M := M)) :
    d.cjR (a9c d.fields d.charts.measure h) =
      a9c d.fields d.charts.measure (d.dce h) :=
  Subtype.ext (d.r83 h)
def eF1 : b8A d.fields d.charts.measure ≃ₗᵢ[ℝ]
    b8A d.fields d.charts.measure :=
  d.cjR.withLpProdCongr 2
    (kBk (Fin d.ai1) d.charts.measure)
theorem r85 : Function.Involutive d.eF1 := by
  intro z
  apply (WithLp.equiv 2 (d.Value × Lp (bZk (Fin d.ai1)) 2
    d.charts.measure)).injective
  apply Prod.ext
  · exact d.nzW z.fst
  · exact ad15 (Fin d.ai1) d.charts.measure z.snd
@[simp] theorem ad17 (h : alv (n := n) (M := M)) :
    d.eF1 (cqq d.fields d.charts.measure h) =
      cqq d.fields d.charts.measure (d.dce h) := by
  apply (WithLp.equiv 2 (d.Value × Lp (bZk (Fin d.ai1)) 2
    d.charts.measure)).injective
  apply Prod.ext
  · exact d.lBk h
  · exact d.ad16 h
theorem r86 (v : d.Form) :
    d.eF1 (v : b8A d.fields d.charts.measure) ∈
      bsf d.fields d.charts.measure := by
  refine (fRE d.fields d.charts.measure).induction_on v ?_ ?_
  · exact (cqq d.fields d.charts.measure).range.isClosed_topologicalClosure.preimage
      (d.eF1.continuous.comp continuous_subtype_val)
  · intro h
    change d.eF1 (cqq d.fields d.charts.measure h) ∈ _
    rw [d.ad17 h]
    exact (bkY d.fields d.charts.measure (d.dce h)).property
def cFC : d.Form ≃ₗᵢ[ℝ] d.Form where
  toFun v := ⟨d.eF1 v, d.r86 v⟩
  invFun v := ⟨d.eF1 v, d.r86 v⟩
  left_inv v := Subtype.ext (d.r85 v)
  right_inv v := Subtype.ext (d.r85 v)
  map_add' v w := Subtype.ext (map_add d.eF1
    (v : b8A d.fields d.charts.measure) (w : b8A d.fields d.charts.measure))
  map_smul' c v := Subtype.ext (map_smul d.eF1 c
    (v : b8A d.fields d.charts.measure))
  norm_map' v := d.eF1.norm_map v
theorem r87 : Function.Involutive d.cFC := d.cFC.left_inv
@[simp] theorem nzX (v : d.Form) :
    d.inclusion (d.cFC v) = d.cjR (d.inclusion v) := rfl
theorem ad18 (v w : d.Value) :
    inner ℝ (d.cjR v) w = inner ℝ v (d.cjR w) := by
  have h := d.cjR.inner_map_map v (d.cjR w)
  rwa [d.nzW] at h
theorem ad19 (v w : d.Form) :
    inner ℝ (d.cFC v) w = inner ℝ v (d.cFC w) := by
  have h := LinearIsometryEquiv.inner_map_map (𝕜 := ℝ)
    (E := bsf d.fields d.charts.measure)
    (E' := bsf d.fields d.charts.measure) d.cFC v (d.cFC w)
  rwa [d.r87] at h
theorem ad2a (f : d.Value) :
    d.cFC (solution d.inclusion f) = solution d.inclusion (d.cjR f) := by
  apply nzV (V := bsf d.fields d.charts.measure)
    (H := bjm d.fields d.charts.measure) (b8z d.fields d.charts.measure)
    (d.cjR f)
  intro z
  have eHG := d.ad19 z
    (solution (V := bsf d.fields d.charts.measure)
      (H := bjm d.fields d.charts.measure) (b8z d.fields d.charts.measure) f)
  have msR := kBi (V := bsf d.fields d.charts.measure)
    (H := bjm d.fields d.charts.measure) (b8z d.fields d.charts.measure)
    f (d.cFC z)
  change inner ℝ z (d.cFC
      (solution (V := bsf d.fields d.charts.measure)
        (H := bjm d.fields d.charts.measure) (b8z d.fields d.charts.measure) f)) =
    inner ℝ (b8z d.fields d.charts.measure z) (d.cjR f)
  rw [← eHG, msR]
  change inner ℝ (d.inclusion (d.cFC z)) f =
    inner ℝ (d.inclusion z) (d.cjR f)
  rw [d.nzX]
  exact d.ad18 _ _
end Data
section ad2b
variable {E : Type*} [Ql E] [InnerProductSpace ℝ E]
private def g3p (e : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E + e.toContinuousLinearEquiv.toContinuousLinearMap)
private theorem nzY (e : E ≃ₗᵢ[ℝ] E) (x : E) :
    g3p e x = (1 / 2 : ℝ) • (x + e x) := rfl
private theorem r88 (e : E ≃ₗᵢ[ℝ] E)
    (he : Function.Involutive e) (x : E) : e (g3p e x) = g3p e x := by
  rw [nzY, map_smul, map_add, he, add_comm]
private theorem ad2c (e : E ≃ₗᵢ[ℝ] E)
    (x : E) : g3p e x = x ↔ e x = x := by
  constructor
  · intro hx
    have h := congrArg (fun z : E => (2 : ℝ) • z) hx
    rw [nzY, smul_smul] at h
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, two_smul] at h
    exact add_left_cancel h
  · intro hx
    rw [nzY, hx, ← two_smul ℝ x, smul_smul]
    norm_num
end ad2b
namespace Data
variable {g : RiemannianMetric n M} (d : Data g)
def dSR : d.Value →L[ℝ] d.Value := g3p d.cjR
def kBl : d.Form →L[ℝ] d.Form :=
  g3p (E := bsf d.fields d.charts.measure) d.cFC
@[simp] theorem o7P (x : d.Value) :
    d.dSR x = (1 / 2 : ℝ) • (x + d.cjR x) := rfl
@[simp] theorem ad2d (x : d.Form) :
    d.kBl x = (1 / 2 : ℝ) • (x + d.cFC x) := rfl
def bC4 : Submodule ℝ d.Value :=
  (d.cjR.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ d.Value).ker
theorem i9E (x : d.Value) : x ∈ d.bC4 ↔ d.cjR x = x := by
  change d.cjR x - x = 0 ↔ d.cjR x = x
  exact sub_eq_zero
theorem r89 : IsClosed (d.bC4 : Set d.Value) := by
  exact (d.cjR.toContinuousLinearEquiv.toContinuousLinearMap -
    ContinuousLinearMap.id ℝ d.Value).isClosed_ker
theorem il1 (x : d.Value) : d.dSR x ∈ d.bC4 :=
  (d.i9E _).mpr
    (r88 d.cjR d.nzW x)
theorem lBj {x : d.Value} (hx : x ∈ d.bC4) :
    d.dSR x = x :=
  (ad2c d.cjR x).mpr ((d.i9E x).mp hx)
theorem ad2e (x : d.Form) :
    d.inclusion (d.kBl x) = d.dSR (d.inclusion x) := by
  rw [ad2d, map_smul, map_add, d.nzX, o7P]
def bXn : Submodule ℝ d.Form :=
  (d.cFC.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ d.Form).ker
theorem nzZ (x : d.Form) : x ∈ d.bXn ↔ d.cFC x = x := by
  change d.cFC x - x = 0 ↔ d.cFC x = x
  exact sub_eq_zero
theorem ad2f : IsClosed (d.bXn : Set d.Form) :=
  (d.cFC.toContinuousLinearEquiv.toContinuousLinearMap -
    ContinuousLinearMap.id ℝ d.Form).isClosed_ker
abbrev cI3 := ↥d.bC4
abbrev d9Q := ↥d.bXn
instance afF1 : InnerProductSpace ℝ d.d9Q :=
  Submodule.innerProductSpace (𝕜 := ℝ)
    (E := bsf d.fields d.charts.measure) d.bXn
instance afF2 : CompleteSpace d.cI3 :=
  d.r89.isComplete.completeSpace_coe
instance afF3 : CompleteSpace d.d9Q :=
  d.ad2f.isComplete.completeSpace_coe
theorem ad2g (x : d.Form) : d.kBl x ∈ d.bXn :=
  (d.nzZ _).mpr
    (r88 (E := bsf d.fields d.charts.measure)
      d.cFC d.r87 x)
theorem r9a (x : d.d9Q) :
    d.inclusion (x : d.Form) ∈ d.bC4 := by
  apply (d.i9E _).mpr
  rw [← d.nzX, (d.nzZ _).mp x.property]
def bXo : d.d9Q →L[ℝ] d.cI3 :=
  (d.inclusion.comp d.bXn.subtypeL).codRestrict d.bC4
    d.r9a
@[simp] theorem afF4 (x : d.d9Q) :
    (d.bXo x : d.Value) = d.inclusion (x : d.Form) := rfl
theorem o6N : Function.Injective d.bXo := by
  intro x y hxy
  apply Subtype.ext
  apply d.inclusion_injective
  exact congrArg (fun z : d.cI3 => (z : d.Value)) hxy
theorem eRH : IsCompactOperator d.bXo :=
  (d.ad2h.comp_clm d.bXn.subtypeL).codRestrict
    d.r9a d.r89
theorem gBR : ‖d.bXo‖ ≤ 1 := by
  apply d.bXo.opNorm_le_bound zero_le_one
  intro x
  change ‖d.inclusion (x : d.Form)‖ ≤ 1 * ‖(x : d.Form)‖
  rw [one_mul]
  exact ad2i d.fields d.charts.measure (x : d.Form)
theorem fjk : DenseRange d.bXo := by
  let P : d.Value →L[ℝ] d.cI3 :=
    d.dSR.codRestrict d.bC4 d.il1
  have hP : Function.Surjective P := by
    intro x
    exact ⟨(x : d.Value), Subtype.ext (d.lBj x.property)⟩
  have hPJ : DenseRange (fun x : d.Form => P (d.inclusion x)) :=
    hP.denseRange.comp d.ad2j P.continuous
  apply hPJ.mono
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨d.kBl x, d.ad2g x⟩,
    Subtype.ext (d.ad2e x)⟩
def fRJ : d.cI3 →L[ℝ] d.cI3 :=
  operator (V := ↥d.bXn) (H := ↥d.bC4) d.bXo
theorem ad2k (f : d.cI3) :
    ((solution (V := ↥d.bXn) (H := ↥d.bC4)
      d.bXo f : d.d9Q) : d.Form) =
        solution (V := bsf d.fields d.charts.measure)
          (H := bjm d.fields d.charts.measure) d.inclusion (f : d.Value) := by
  have nT : solution (V := bsf d.fields d.charts.measure)
      (H := bjm d.fields d.charts.measure) d.inclusion (f : d.Value) ∈ d.bXn := by
    apply (d.nzZ _).mpr
    rw [d.ad2a, (d.i9E _).mp f.property]
  let u : d.d9Q := ⟨solution (V := bsf d.fields d.charts.measure)
    (H := bjm d.fields d.charts.measure) d.inclusion (f : d.Value), nT⟩
  have hu : u = solution (V := ↥d.bXn) (H := ↥d.bC4) d.bXo f := by
    apply nzV (V := ↥d.bXn) (H := ↥d.bC4) d.bXo f u
    intro z
    have hpair := kBi (V := bsf d.fields d.charts.measure)
      (H := bjm d.fields d.charts.measure) d.inclusion (f : d.Value) (z : d.Form)
    change inner ℝ (z : d.Form) (u : d.Form) =
      inner ℝ (d.inclusion (z : d.Form)) (f : d.Value)
    exact hpair
  exact congrArg (fun z : d.d9Q => (z : d.Form)) hu.symm
theorem r9b (f : d.cI3) :
    (d.fRJ f : d.Value) = d.resolvent (f : d.Value) := by
  change d.inclusion ((solution (V := ↥d.bXn) (H := ↥d.bC4)
      d.bXo f : d.d9Q) : d.Form) =
    d.inclusion (solution (V := bsf d.fields d.charts.measure)
      (H := bjm d.fields d.charts.measure) d.inclusion (f : d.Value))
  rw [d.ad2k]
def ilD (x a : d.cI3) : Prop :=
  fSb (V := ↥d.bXn) (H := ↥d.bC4) d.bXo x a
theorem o6O (x a : d.cI3) :
    d.ilD x a ↔ d.euM (x : d.Value) (a : d.Value) := by
  constructor
  · intro h
    change d.fRJ (x + a) = x at h
    have hc := congrArg (fun z : d.cI3 => (z : d.Value)) h
    change (d.fRJ (x + a) : d.Value) = (x : d.Value) at hc
    rw [d.r9b] at hc
    exact hc
  · intro h
    change d.fRJ (x + a) = x
    apply Subtype.ext
    change (d.fRJ (x + a) : d.Value) = (x : d.Value)
    rw [d.r9b]
    exact h
abbrev awV :=
  a5g (V := ↥d.bXn) (H := ↥d.bC4) d.bXo
def bfT : HilbertBasis d.awV ℝ d.cI3 := by
  apply aWc (V := ↥d.bXn) (H := ↥d.bC4) d.bXo
  · exact d.eRH
  · exact d.fjk
def ale : d.awV → NNReal := by
  apply d1F (V := ↥d.bXn) (H := ↥d.bC4) d.bXo
  · exact d.eRH
  · exact d.fjk
  · exact d.gBR
def baR (k : ℕ) : amv.State d.awV →L[ℝ] d.cI3 := by
  apply i9A (V := ↥d.bXn) (H := ↥d.bC4) d.bXo (k := k)
  · exact d.eRH
  · exact d.fjk
  · exact d.gBR
theorem o7Q (k : ℕ) : Function.Injective (d.baR k) := by
  intro x y hxy
  change d.bfT.repr.symm (amv.aIe d.ale k x) =
    d.bfT.repr.symm (amv.aIe d.ale k y) at hxy
  apply amv.fRo d.ale k
  exact d.bfT.repr.symm.injective hxy
def aZS (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v) :
    d.cI3 := by
  refine ⟨a9c d.fields d.charts.measure h, ?_⟩
  apply (d.i9E _).mpr
  rw [d.lBk]
  have ht : d.dce h = h := by
    apply ContMDiffSection.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [d.gB9, hsymm x w v]
  rw [ht]
theorem o9e
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v) :
    d.ilD (d.aZS h hsymm)
      (d.aZS (bdV d.fields d.charts g h)
        (doS d.fields d.charts g h hsymm)) := by
  apply (d.o6O _ _).mpr
  exact ad1x d.fields d.charts g d.bXm h
def fR4 (h : alv (n := n) (M := M)) :
    alv (n := n) (M := M) :=
  h + bdV d.fields d.charts g h
theorem kBm (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v)
    (x : M) (v w : Qb (𝓡 n) x) :
    d.fR4 h x v w = d.fR4 h x w v := by
  change h x v w + bdV d.fields d.charts g h x v w =
    h x w v + bdV d.fields d.charts g h x w v
  rw [hsymm x v w, doS d.fields d.charts g h hsymm x v w]
def b6r : ℕ → alv (n := n) (M := M) →
    alv (n := n) (M := M)
  | 0, h => h
  | k + 1, h => d.fR4 (b6r k h)
theorem fjt (k : ℕ) (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v) :
    ∀ (x : M) (v w : Qb (𝓡 n) x),
      d.b6r k h x v w = d.b6r k h x w v := by
  induction k with
  | zero => exact hsymm
  | succ k ih => exact d.kBm (d.b6r k h) ih
theorem ad2l (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v)
    (i : d.awV) :
    d.bfT.repr
        (d.aZS (d.fR4 h) (d.kBm h hsymm)) i =
      (1 + (d.ale i : ℝ)) *
        d.bfT.repr (d.aZS h hsymm) i := by
  have r7 := d.o9e h hsymm
  dsimp only [ilD] at r7
  have hcoeff : fSb (V := ↥d.bXn) (H := ↥d.bC4)
      d.bXo (d.aZS h hsymm)
      (d.aZS (bdV d.fields d.charts g h)
        (doS d.fields d.charts g h hsymm)) ↔
      ∀ j : d.awV,
        d.bfT.repr
            (d.aZS (bdV d.fields d.charts g h)
              (doS d.fields d.charts g h hsymm)) j =
          (d.ale j : ℝ) *
            d.bfT.repr (d.aZS h hsymm) j := by
    dsimp only [bfT, ale]
    apply o9f (V := ↥d.bXn) (H := ↥d.bC4)
      d.bXo
    all_goals first
      | exact d.eRH
      | exact d.fjk
      | exact d.gBR
  have ab7 := hcoeff.mp r7 i
  change d.bfT.repr
      (d.aZS (bdV d.fields d.charts g h)
        (doS d.fields d.charts g h hsymm)) i =
    (d.ale i : ℝ) * d.bfT.repr (d.aZS h hsymm) i
    at ab7
  have hshift :
      d.aZS (d.fR4 h) (d.kBm h hsymm) =
      d.aZS h hsymm +
        d.aZS (bdV d.fields d.charts g h)
          (doS d.fields d.charts g h hsymm) := by
    apply Subtype.ext
    exact map_add (a9c d.fields d.charts.measure) h
      (bdV d.fields d.charts g h)
  rw [hshift, map_add]
  change d.bfT.repr (d.aZS h hsymm) i +
    d.bfT.repr
      (d.aZS (bdV d.fields d.charts g h)
        (doS d.fields d.charts g h hsymm)) i = _
  rw [ab7]
  ring
theorem ad2m (k : ℕ) (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v)
    (i : d.awV) :
    d.bfT.repr
        (d.aZS (d.b6r k h) (d.fjt k h hsymm)) i =
      (1 + (d.ale i : ℝ)) ^ k *
        d.bfT.repr (d.aZS h hsymm) i := by
  induction k with
  | zero => simp only [b6r, pow_zero, one_mul]
  | succ k ih =>
    change d.bfT.repr
      (d.aZS (d.fR4 (d.b6r k h))
        (d.kBm _ (d.fjt k h hsymm))) i = _
    rw [d.ad2l (d.b6r k h)
      (d.fjt k h hsymm) i, ih, pow_succ]
    ring
theorem r9c (k : ℕ) (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v) :
    amv.aIe d.ale (2 * k)
      (d.bfT.repr
        (d.aZS (d.b6r k h) (d.fjt k h hsymm))) =
      d.bfT.repr (d.aZS h hsymm) := by
  apply lp.ext
  funext i
  rw [amv.c80, d.ad2m]
  have aiL : amv.bqk d.ale (2 * k) i =
      (1 + (d.ale i : ℝ)) ^ k := by
    rw [amv.bqk, pow_mul,
      Real.sq_sqrt (by positivity : 0 ≤ 1 + (d.ale i : ℝ))]
  rw [aiL, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
theorem r9d (k : ℕ) (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v) :
    amv.eFU d.ale (2 * k)
      (d.bfT.repr (d.aZS h hsymm)) := by
  rw [amv.r8v]
  exact ⟨d.bfT.repr
    (d.aZS (d.b6r k h) (d.fjt k h hsymm)),
      d.r9c k h hsymm⟩
theorem ad2n (k : ℕ) (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v) :
    amv.eFU d.ale k
      (d.bfT.repr (d.aZS h hsymm)) :=
  amv.ad0h d.ale (by omega : k ≤ 2 * k)
    (d.r9d k h hsymm)
theorem v0F (k : ℕ) (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v) :
    amv.g3m d.ale (2 * k)
        (d.bfT.repr (d.aZS h hsymm))
        (d.r9d k h hsymm) =
      d.bfT.repr
        (d.aZS (d.b6r k h) (d.fjt k h hsymm)) := by
  apply amv.fRo d.ale (2 * k)
  rw [amv.fi6, d.r9c]
def aqv (m : ℕ) (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v) :
    amv.State d.awV :=
  amv.g3m d.ale m
    (d.bfT.repr (d.aZS h hsymm)) (d.ad2n m h hsymm)
theorem lAx (m : ℕ)
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v) :
    d.baR m (d.aqv m h hsymm) =
      d.aZS h hsymm := by
  change d.bfT.repr.symm
    (amv.aIe d.ale m
      (d.aqv m h hsymm)) = _
  rw [aqv, amv.fi6,
    LinearIsometryEquiv.symm_apply_apply]
def jJz (m : ℕ) {g' : RiemannianMetric n M}
    (D : aO g') (B : aO g)
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v) :
    amv.State d.awV :=
  d.aqv m (fjw d.fields d.charts D B h)
    (o9o d.fields d.charts D B h hsymm)
variable [SecondCountableTopology M]
instance afF5 : TopologicalSpace.SeparableSpace d.cI3 := inferInstance
instance afF6 : Countable d.awV := by
  apply r8X (V := ↥d.bXn) (H := ↥d.bC4) d.bXo
  exact d.eRH
end Data
end PoincareMT.byw
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.RiemannianMetric.Alexandrov
open ah8 aOe abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
set_option maxHeartbeats 1200000 in
theorem sAB
    (g : RiemannianMetric n M) (D : aO g)
    (hsec : ∀ x u v, -1 ≤ D.oH x u v)
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.c7 e 0 a b = inner ℝ a b)
    (ads : ∀ v ∈ Metric.ball 0 R,
      g.og (fun r : ℝ => e (r • v))
        {r : ℝ | r • v ∈ Metric.ball 0 R})
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hv0 : v ≠ 0)
    (hi : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e v))
    (hmin : g.edist (e 0) (e v) = ENNReal.ofReal ‖v‖)
    (w : Qa ℝ (Fin n)) :
    g.c7 e v
        (w + ajp (g.c7 e) v v w) w ≤
      (‖v‖ * Real.cosh ‖v‖ / Real.sinh ‖v‖) * g.c7 e v w w := by
  obtain ⟨S, a, _, h0, ha, _, hdom⟩ := glr hv w
  let q : ℝ → M := fun r => e (r • v)
  let J : (r : ℝ) → Qb (𝓡 n) (q r) := fun r =>
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (r • (v + s • w))) 0 1
  have htime (r : ℝ) (hr : r ∈ Ioo (-a) a) : r • v ∈ Metric.ball 0 R := by
    simpa only [zero_smul, add_zero] using hdom 0 h0 r hr
  have bzO : g.og q (Ioo (-a) a) :=
    fun r hr => ads v hv r (htime r hr)
  have hJ : ∀ r ∈ Ioo (-a) a, Qr ℝ ∞ (af5 q (q r) J) r :=
    fun r hr => fC9 he v w (htime r hr)
  have hzero : (0 : ℝ) ∈ Ioo (-a) a := by constructor <;> linarith
  have bHF :
      g.cV (q 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) = ‖v‖ := by
    have abx := eHD v
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds (htime 0 hzero))).mdifferentiableAt
        (by simp))
    change g.cV (e ((0 : ℝ) • v))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) = ‖v‖
    rw [abx]
    change Real.sqrt (g.c7 e ((0 : ℝ) • v) v v) = ‖v‖
    rw [zero_smul, hnorm, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
  have oM : ∀ r ∈ Icc (0 : ℝ) 1,
      g.cV (q r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1) = ‖v‖ := by
    intro r hr
    have ht : r ∈ Ioo (-a) a := by constructor <;> linarith [hr.1, hr.2]
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-a) a).isPreconnected
      (fun s hs => (bzO.b8X hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (bzO.b8X hs).deriv) ht hzero
    exact hconst.trans bHF
  have hjac : ∀ r ∈ Icc (0 : ℝ) 1,
      afs g q (afs g q J 1) 1 r =
        -D.curvature (q r) (J r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1) := by
    intro r hr
    exact eq_neg_of_add_eq_zero_left (g.g7q D he ads hv w hr)
  have hsub : Icc (-a / 2) ((a + 1) / 2) ⊆ Ioo (-a) a := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hbound := Conjugate.sAC D
    (by linarith : -a / 2 < 0) (by linarith : 1 < (a + 1) / 2)
    isOpen_Ioo bzO hsub hJ hjac
    (dMn e v w) (norm_pos_iff.mpr hv0) oM
    (by simpa only [q, zero_smul, one_smul] using hmin)
    (fun t _ u w => hsec (q t) u w)
  rw [g7r.jfA g he hv hi w] at hbound
  have aaL := d2X v w
    ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp))
  change J 1 = mfderiv (𝓡 n) (𝓡 n) e v w at aaL
  rw [aaL] at hbound
  have hpair := congrArg (fun z : Qa ℝ (Fin n) => g.inner (e z)
    (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e v w)
    (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e v w))
      (one_smul ℝ v)
  rw [hpair] at hbound
  exact hbound
theorem sAD
    (g : RiemannianMetric n M) (D : aO g)
    (hsec : ∀ x u v, -1 ≤ D.oH x u v)
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.c7 e 0 a b = inner ℝ a b)
    (ads : ∀ v ∈ Metric.ball 0 R,
      g.og (fun r : ℝ => e (r • v))
        {r : ℝ | r • v ∈ Metric.ball 0 R})
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hv0 : v ≠ 0)
    (hi : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e v))
    (hmin : g.edist (e 0) (e v) = ENNReal.ofReal ‖v‖)
    (w : Qa ℝ (Fin n)) :
    g.c7 e v
        (w + ajp (g.c7 e) v v w) w ≤
      (‖v‖ * Real.cosh ‖v‖ / Real.sinh ‖v‖) * g.c7 e v w w +
        (1 - ‖v‖ * Real.cosh ‖v‖ / Real.sinh ‖v‖) *
          (inner ℝ v w) ^ 2 / ‖v‖ ^ 2 := by
  have hat := he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)
  have hB := (g.aii hat).differentiableAt (by simp)
  have hsymm : ∀ᶠ y in 𝓝 v, ∀ a b,
      g.c7 e y a b = g.c7 e y b a :=
    Eventually.of_forall fun y a b => g.symm _ _ _
  have afr : ∀ᶠ y in 𝓝 v, ∀ w,
      g.c7 e y y w = inner ℝ y w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv] with y hy w
    exact g.djP D he hnorm ads y hy w
  obtain ⟨hzero, horth⟩ := abq.Alexandrov.sAt
    hB (g.aVi hi.1) hsymm afr
  exact abq.Alexandrov.sAu
    (g.c7 e v) (aaZ (g.c7 e) v v)
    hv0 (hsymm.self_of_nhds) (afr.self_of_nhds) hzero horth
    (sAB g D hsec he hnorm ads hv hv0 hi hmin) w
private theorem jfB {r : ℝ → ℝ} {t : ℝ}
    (hr : Qr ℝ 2 r t) :
    deriv (deriv (fun s => r s ^ 2)) t =
      2 * deriv r t ^ 2 + 2 * r t * deriv (deriv r) t := by
  have fO : deriv (fun s => r s ^ 2) =ᶠ[𝓝 t]
      (fun s => 2 * r s * deriv r s) := by
    filter_upwards [hr.eventually (by norm_num)] with s hs
    convert! ((hs.differentiableAt (by norm_num)).hasDerivAt.pow 2).deriv using 1
    simp
  have hrd : Qu ℝ (deriv r) t :=
    (hr.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd := (((hr.differentiableAt (by norm_num)).hasDerivAt.const_mul 2).mul
    hrd.hasDerivAt).deriv
  change deriv (fun s => 2 * r s * deriv r s) t =
    2 * deriv r t * deriv r t + 2 * r t * deriv (deriv r) t at hd
  rw [fO.deriv_eq, hd]
  ring
theorem sAE
    (g : RiemannianMetric n M) (D : aO g)
    (hsec : ∀ x u v, -1 ≤ D.oH x u v)
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.c7 e 0 a b = inner ℝ a b)
    (ads : ∀ v ∈ Metric.ball 0 R,
      g.og (fun r : ℝ => e (r • v))
        {r : ℝ | r • v ∈ Metric.ball 0 R})
    {u : ℝ → Qa ℝ (Fin n)} {t : ℝ}
    (hut : u t ∈ Metric.ball 0 R) (g7s : u t ≠ 0)
    (hi : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e (u t)))
    (hmin : g.edist (e 0) (e (u t)) = ENNReal.ofReal ‖u t‖)
    (hu : Qr ℝ 2 u t)
    (ow : deriv (deriv u) t =
      -ajp (g.c7 e) (u t) (deriv u t) (deriv u t)) :
    deriv (deriv (fun s => ‖u s‖)) t ≤
      (Real.cosh ‖u t‖ / Real.sinh ‖u t‖) *
        (g.c7 e (u t) (deriv u t) (deriv u t) -
          deriv (fun s => ‖u s‖) t ^ 2) := by
  let r : ℝ → ℝ := fun s => ‖u s‖
  have hr : Qr ℝ 2 r t := (contDiffAt_norm ℝ g7s).comp t hu
  have hrpos : 0 < r t := norm_pos_iff.mpr g7s
  have heq := g.nPp D he hnorm ads
    hut hi hu ow
  have hb := sAD g D hsec he hnorm ads
    hut g7s hi hmin (deriv u t)
  have hd₁ := ((hu.differentiableAt (by norm_num)).hasDerivAt.norm_sq)
  have hd₂ := ((hr.differentiableAt (by norm_num)).hasDerivAt.pow 2)
  have hdr : r t * deriv r t = inner ℝ (u t) (deriv u t) := by
    have h := hd₁.unique hd₂
    norm_num at h
    linarith
  have hrad : (inner ℝ (u t) (deriv u t)) ^ 2 / ‖u t‖ ^ 2 = deriv r t ^ 2 := by
    rw [← hdr]
    change (r t * deriv r t) ^ 2 / r t ^ 2 = _
    field_simp [ne_of_gt hrpos]
  have kJ := jfB hr
  change deriv (deriv (fun s => r s ^ 2)) t = _ at heq
  rw [kJ] at heq
  simp only [mul_div_assoc] at hb
  rw [hrad] at hb
  apply (mul_le_mul_iff_of_pos_left hrpos).mp
  change r t * deriv (deriv r) t ≤ _
  nlinarith only [heq, hb]
theorem sAF
    (g : RiemannianMetric n M) (D : aO g)
    (hsec : ∀ x u v, -1 ≤ D.oH x u v)
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.c7 e 0 a b = inner ℝ a b)
    (ads : ∀ v ∈ Metric.ball 0 R,
      g.og (fun r : ℝ => e (r • v)) {r : ℝ | r • v ∈ Metric.ball 0 R})
    (B : Jc (Qa ℝ (Fin n)) M)
    (heB : EqOn e B B.source)
    (hBi : Qf (𝓡 n) (𝓡 n) ∞ B.symm B.target)
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hvB : v ∈ B.source)
    (hv0 : v ≠ 0) (hi : (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible)
    (hmin : g.edist (e 0) (e v) = ENNReal.ofReal ‖v‖)
    {γ : ℝ → M} {I : Set ℝ} {t : ℝ}
    (hγ : g.og γ I) (ht : t ∈ I) (hx : e v = γ t) :
    deriv (deriv (fun s => ‖B.symm (γ s)‖)) t ≤
      (Real.cosh ‖v‖ / Real.sinh ‖v‖) *
        (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) -
            deriv (fun s => ‖B.symm (γ s)‖) t ^ 2) := by
  let u := B.symm ∘ γ
  have hxB : B v = γ t := (heB hvB).symm.trans hx
  have htB : γ t ∈ B.target := hxB ▸ B.map_source hvB
  have hut : u t = v := by dsimp [u]; rw [← hxB, B.left_inv hvB]
  have hγt := Conjugate.Realization.aVh hγ ht
  have hu : Qr ℝ ∞ u t := contMDiffAt_iff_contDiffAt.mp
    ((hBi.contMDiffAt (B.open_target.mem_nhds htB)).comp t hγt)
  have r8 : (e ∘ u) =ᶠ[𝓝 t] γ := by
    filter_upwards [hγt.continuousAt.preimage_mem_nhds (B.open_target.mem_nhds htB)] with s hs
    change e (B.symm (γ s)) = γ s
    rw [heB (B.map_target hs), B.right_inv hs]
  have het : Qm (𝓡 n) (𝓡 n) ∞ e (u t) := by
    rw [hut]
    exact he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)
  have hit : (mfderiv (𝓡 n) (𝓡 n) e (u t)).IsInvertible := hut ▸ hi
  have azn := g.nPq het hit.bijective hu hγ ht r8
  have hbound := sAE g D hsec he hnorm ads
    (hut ▸ hv) (hut ▸ hv0) hit.bijective (hut ▸ hmin)
    (hu.of_le (by norm_cast)) azn
  rw [g.nPr (het.mdifferentiableAt (by simp))
    (hu.differentiableAt (by simp)) r8, hut] at hbound
  exact hbound
end PoincareMT.RiemannianMetric.Alexandrov
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology InnerProductSpace BigOperators
namespace PoincareMT.aO
theorem swi
    {n : ℕ} {M : Type*} [Qc M] [T3Space M] [Qo M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    (hc : PoincareMT.mC g) {f h : M → ℝ}
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hh : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ h)
    (p x : M) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpair : ∀ z, g.edist p z ≤ g.edist p x →
      g.cV z (D.gradient f z) ≤ 1 ∧
      g.cV z (D.gradient h z) ≤ 1 ∧
      g.inner z (D.gradient f z) (D.gradient h z) ≤ -1 + 2 * δ) :
    |(f x + h x) - (f p + h p)| ≤ 2 * Real.sqrt δ * (g.edist p x).toReal := by
  let := g.toMetricSpace
  apply g.e8V hc
    (hf.add hh) p x (L := ⟨2 * Real.sqrt δ, by positivity⟩)
  intro z hz
  have hz' : g.edist p z ≤ g.edist p x := by
    rw [← ENNReal.ofReal_toReal (g.edist_ne_top p z),
      ← ENNReal.ofReal_toReal (g.edist_ne_top p x)]
    apply ENNReal.ofReal_le_ofReal
    change dist p z ≤ (g.edist p x).toReal
    simpa only [Metric.mem_closedBall, dist_comm z p] using hz
  obtain ⟨hfn, hhn, hop⟩ := hpair z hz'
  change g.cV z (D.gradient (fun y => f y + h y) z) ≤ _
  rw [D.e8U ((hf z).mdifferentiableAt (by simp))
    ((hh z).mdifferentiableAt (by simp))]
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact Poincare.apI.swj
    (D.gradient f z) (D.gradient h z) hδ hfn hhn hop
theorem swk
    {n : ℕ} {M : Type*} [Qc M] [T3Space M] [Qo M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    (hc : PoincareMT.mC g) {f h : M → ℝ}
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hh : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ h)
    (p x : M) {δ q : ℝ} (hδ : 0 ≤ δ)
    (hpair : ∀ z, g.edist p z ≤ g.edist p x →
      g.cV z (D.gradient f z) ≤ 1 ∧
      g.cV z (D.gradient h z) ≤ 1 ∧
      g.inner z (D.gradient f z) (D.gradient h z) ≤ -1 + 2 * δ)
    (o8 : |f x - f p| ≤ q) :
    |h x - h p| ≤ 2 * Real.sqrt δ * (g.edist p x).toReal + q := by
  have hsum := D.swi hc hf hh p x hδ hpair
  calc
    |h x - h p| = |((f x + h x) - (f p + h p)) - (f x - f p)| := by congr 1; ring
    _ ≤ |(f x + h x) - (f p + h p)| + |f x - f p| := abs_sub _ _
    _ ≤ _ := add_le_add hsum o8
theorem nN5
    {n k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    (hc : PoincareMT.mC g) (f h : Fin k → M → ℝ) (u : M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h i))
    (p x : M) {δ q a : ℝ} (hδ : 0 ≤ δ) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hpair : ∀ i z, g.edist p z ≤ g.edist p x →
      g.cV z (D.gradient (f i) z) ≤ 1 ∧
      g.cV z (D.gradient (h i) z) ≤ 1 ∧
      g.inner z (D.gradient (f i) z) (D.gradient (h i) z) ≤ -1 + 2 * δ)
    (o8 : ∀ i, |f i x - f i p| ≤ q) :
    let β := a / ((k : ℝ) + 1)
    let F := fun y => (1 - a) * u y + β * ∑ i, h i y
    |F x - (1 - a) * u x - β * ∑ i, h i p| ≤
      a * (2 * Real.sqrt δ * (g.edist p x).toReal + q) := by
  dsimp only
  let β := a / ((k : ℝ) + 1)
  let B := 2 * Real.sqrt δ * (g.edist p x).toReal + q
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have e8T : β * ((k : ℝ) + 1) = a := by
    dsimp only [β]
    exact div_mul_cancel₀ a (by positivity)
  have hβk : β * (k : ℝ) ≤ a := by nlinarith
  have hsum : |∑ i, (h i x - h i p)| ≤ (k : ℝ) * B := by
    calc
      _ ≤ ∑ i : Fin k, |h i x - h i p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, B := Finset.sum_le_sum (fun i _ =>
        D.swk
          hc (hf i) (hh i) p x hδ (hpair i) (o8 i))
      _ = _ := by simp
  change |(1 - a) * u x + β * ∑ i, h i x - (1 - a) * u x -
    β * ∑ i, h i p| ≤ a * B
  calc
    _ = |β * ∑ i, (h i x - h i p)| := by
      congr 1
      rw [Finset.sum_sub_distrib]
      ring
    _ = β * |∑ i, (h i x - h i p)| := by rw [abs_mul, abs_of_nonneg hβ]
    _ ≤ β * ((k : ℝ) * B) := mul_le_mul_of_nonneg_left hsum hβ
    _ ≤ a * B := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hβk hB
end PoincareMT.aO
end
section
noncomputable section
open Set Function TopologicalSpace
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle InnerProductSpace BigOperators
namespace Poincare.apI
private theorem svq (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (cQ : δ ≤ 1 / (256 * ((k : ℝ) + 1) ^ 2)) :
    let a := 2 * ((k : ℝ) + 1) * δ
    0 ≤ a ∧ a ≤ 1 ∧ δ ≤ δ + 2 * a ∧
      δ + 2 * a ≤ 1 / (16 * ((k : ℝ) + 1)) := by
  dsimp only
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hK : 1 ≤ (k : ℝ) + 1 := by linarith
  have hmul := (le_div_iff₀ (by positivity : 0 < 256 * ((k : ℝ) + 1) ^ 2)).mp cQ
  have ha : 0 ≤ 2 * ((k : ℝ) + 1) * δ := by positivity
  have aj7 : 256 * ((k : ℝ) + 1) * δ ≤ 1 := by
    have hx := mul_nonneg (show 0 ≤ (k : ℝ) * ((k : ℝ) + 1) by positivity) hδ
    nlinarith
  refine ⟨ha, by nlinarith, by linarith, ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith
end Poincare.apI
theorem PoincareMT.RiemannianMetric.svr
    {m k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + k))) M]
    [IsManifold (𝓡 (m + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m + k) M) (D : PoincareMT.aO g)
    (f h : Fin (k + 1) → M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ (h i))
    (U : Opens M) {δ C : ℝ} (hδ : 0 ≤ δ)
    (cQ : δ ≤ 1 / (256 * ((k : ℝ) + 1) ^ 2)) (hC : 0 ≤ C)
    (hunit : ∀ x ∈ U, ∀ i,
      g.cV x (g.gradient (f i) x) ≤ 1 ∧
      g.cV x (g.gradient (h i) x) ≤ 1)
    (atY : ∀ x ∈ U, ∀ i,
      g.inner x (g.gradient (f i) x) (g.gradient (h i) x) ≤ -1 + 2 * δ)
    (mD : ∀ x ∈ U, ∀ i j, i ≠ j →
      |g.inner x (g.gradient (f i) x) (g.gradient (f j) x)| ≤ δ ∧
      |g.inner x (g.gradient (h i) x) (g.gradient (f j) x)| ≤ δ)
    (aJw : ∀ x ∈ U, ∀ i j, i ≠ j →
      g.inner x (g.gradient (f i) x) (g.gradient (f j) x) ≤ 0)
    (hH : ∀ x ∈ U, ∀ i w,
      D.k8 (f i) x w w ≤ C * g.inner x w w ∧
      D.k8 (h i) x w w ≤ C * g.inner x w w) :
    let a := 2 * ((k : ℝ) + 1) * δ
    let β := a / ((k : ℝ) + 1)
    let G := fun x => (1 - a) * h (Fin.last k) x + β * ∑ i : Fin k, h i.castSucc x
    let F := fun x (i : Fin k) => f i.castSucc x
    ContMDiff (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ G ∧
      ∃ hF : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ F,
        ∃ hreg : ∀ x ∈ U, Surjective
          (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) F x),
          ∀ v : Fin k → ℝ,
            letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + k))) = m + k) :=
              ⟨finrank_euclideanSpace_fin⟩
            letI := ajb (m := m) hF U hreg v
            letI := akU (m := m) hF U hreg v
            let incl := abe F U v
            let gL := g.aoz hF U hreg v
            let φ := f (Fin.last k) ∘ incl
            let ψ := G ∘ incl
            ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ φ ∧
              ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ ψ ∧
              ∀ x : afj F U v,
                (1 / 2 ≤ gL.cV x (gL.gradient φ x) ∧
                  gL.cV x (gL.gradient φ x) ≤ 1) ∧
                (1 / 2 ≤ gL.cV x (gL.gradient ψ x) ∧
                  gL.cV x (gL.gradient ψ x) ≤ 1) ∧
                gL.inner x (gL.gradient φ x) (gL.gradient ψ x) ≤ -1 / 8 ∧
                ∀ w : TangentSpace (𝓡 m) x,
                  gL.abj.k8 φ x w w ≤ 2 * C * gL.inner x w w ∧
                  gL.abj.k8 ψ x w w ≤ 2 * C * gL.inner x w w := by
  classical
  dsimp only
  let a := 2 * ((k : ℝ) + 1) * δ
  let β := a / ((k : ℝ) + 1)
  let G := fun x => (1 - a) * h (Fin.last k) x + β * ∑ i : Fin k, h i.castSucc x
  let F := fun x (i : Fin k) => f i.castSucc x
  let e := δ + 2 * a
  have hnum := Poincare.apI.svq k hδ cQ
  have ha : 0 ≤ a := hnum.1
  have ha1 : a ≤ 1 := hnum.2.1
  have hδe : δ ≤ e := hnum.2.2.1
  have nNU : e ≤ 1 / (16 * ((k : ℝ) + 1)) := hnum.2.2.2
  have he : 0 ≤ e := hδ.trans hδe
  have he8 : e ≤ 1 / (8 * ((k : ℝ) + 1)) :=
    nNU.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
  have svt : e ≤ 1 / 16 := nNU.trans
    (one_div_le_one_div_of_le (by norm_num) (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
  obtain ⟨hG, dMb, jeY⟩ := D.gk7
    (h (Fin.last k)) (fun i : Fin k => h i.castSucc) (hh _) (fun i => hh _) a
  simp only [Fintype.card_fin] at hG dMb jeY
  simp only [PoincareMT.aO.c7j] at dMb
  change ContMDiff (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ G at hG
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m + k)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have g6Q (x : M) (hx : x ∈ U) :
      g.cV x (g.gradient G x) ≤ 1 ∧
      g.cV x (g.gradient G x - g.gradient (h (Fin.last k)) x) ≤ 2 * a := by
    change ‖g.gradient G x‖ ≤ 1 ∧ ‖g.gradient G x - g.gradient (h (Fin.last k)) x‖ ≤ 2 * a
    rw [dMb]
    simpa only [Fintype.card_fin] using
      Poincare.apI.gk8
        (g.gradient (h (Fin.last k)) x) (fun i : Fin k => g.gradient (h i.castSucc) x)
        ha ha1 (hunit x hx _).2 (fun i => (hunit x hx _).2)
  have e8R (x : M) (hx : x ∈ U) (i : Fin k) :
      |g.inner x (g.gradient G x) (g.gradient (f i.castSucc) x)| ≤ e :=
    Poincare.apI.fCS
      (g.gradient (h (Fin.last k)) x) (g.gradient G x) (g.gradient (f i.castSucc) x)
      (hunit x hx _).1 (g6Q x hx).2
      (mD x hx _ _ (Fin.castSucc_ne_last i).symm).2
  have svu (x : M) (hx : x ∈ U) (i : Fin k) :
      g.inner x (g.gradient G x) (g.gradient (f i.castSucc) x) ≤ 0 := by
    have hi := Poincare.apI.nNV
      (g.gradient (h (Fin.last k)) x) (fun i : Fin k => g.gradient (f i.castSucc) x)
      (fun i : Fin k => g.gradient (h i.castSucc) x) ha ha1
      (fun i => atY x hx i.castSucc)
      (fun i j hij => (le_abs_self _).trans
        (mD x hx _ _ (fun he => hij (Fin.castSucc_inj.mp he))).2)
      (fun i => (le_abs_self _).trans (mD x hx _ _ (Fin.castSucc_ne_last i).symm).2) i
    simp only [Fintype.card_fin] at hi
    change ⟪g.gradient G x, g.gradient (f i.castSucc) x⟫_ℝ ≤ 0
    rw [dMb]
    refine hi.trans ?_
    dsimp only [a]
    have hcoef : 2 * ((k : ℝ) + 1) * δ / ((k : ℝ) + 1) = 2 * δ := by field_simp
    rw [hcoef]
    linarith
  have jeZ (x : M) (hx : x ∈ U) :
      g.inner x (g.gradient (f (Fin.last k)) x) (g.gradient G x) ≤ -1 + 2 * e := by
    have hcs := abs_real_inner_le_norm (g.gradient (f (Fin.last k)) x)
      (g.gradient G x - g.gradient (h (Fin.last k)) x)
    have hbound := mul_le_mul (hunit x hx (Fin.last k)).1 (g6Q x hx).2
      (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have heq : ⟪g.gradient (f (Fin.last k)) x, g.gradient G x⟫_ℝ =
        ⟪g.gradient (f (Fin.last k)) x, g.gradient (h (Fin.last k)) x⟫_ℝ +
        ⟪g.gradient (f (Fin.last k)) x,
          g.gradient G x - g.gradient (h (Fin.last k)) x⟫_ℝ := by
      rw [inner_sub_right]; ring
    change ⟪g.gradient (f (Fin.last k)) x, g.gradient G x⟫_ℝ ≤ -1 + 2 * e
    rw [heq]
    have hop := atY x hx (Fin.last k)
    change ⟪g.gradient (f (Fin.last k)) x, g.gradient (h (Fin.last k)) x⟫_ℝ ≤
      -1 + 2 * δ at hop
    have habs := (le_abs_self _).trans (hcs.trans hbound)
    dsimp only [e]
    nlinarith
  have hGh (x : M) (hx : x ∈ U) (w : TangentSpace (𝓡 (m + k)) x) :
      D.k8 G x w w ≤ C * g.inner x w w := by
    rw [jeY]
    have hq : 0 ≤ C * g.inner x w w := mul_nonneg hC (by
      change 0 ≤ ⟪w, w⟫_ℝ
      exact real_inner_self_nonneg)
    have hβ : 0 ≤ β := by dsimp only [β]; positivity
    have hsum : (∑ i : Fin k, D.k8 (h i.castSucc) x w w) ≤
        (k : ℝ) * (C * g.inner x w w) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin k) _ => (hH x hx i.castSucc w).2)
    have hcoef : β * ((k : ℝ) + 1) = a := by dsimp only [β]; field_simp
    have h1 := mul_le_mul_of_nonneg_left (hH x hx (Fin.last k) w).2 (sub_nonneg.mpr ha1)
    have h2 := mul_le_mul_of_nonneg_left hsum hβ
    change (1-a) * D.k8 (h (Fin.last k)) x w w +
      β * (∑ i : Fin k, D.k8 (h i.castSucc) x w w) ≤ C * g.inner x w w
    nlinarith [mul_nonneg hβ hq]
  have nNW (x : M) (hx : x ∈ U) (i j : Fin k) (hij : i ≠ j) :
      |g.inner x (g.gradient (f i.castSucc) x) (g.gradient (f j.castSucc) x)| ≤ e :=
    (mD x hx _ _ (fun he => hij (Fin.castSucc_inj.mp he))).1.trans hδe
  obtain ⟨hreg, svv⟩ := g.svw
    (fun i : Fin k => f i.castSucc) (fun i => hf _) U
    (fun x (i : Fin k) => g.gradient (h i.castSucc) x) he he8
    (fun x hx i => (hunit x hx _).2)
    (fun x hx i => (atY x hx _).trans (by linarith)) nNW
    (hf (Fin.last k)) hG (fun x hx => (hunit x hx _).1)
    (fun x hx => (g6Q x hx).1) jeZ
    (fun x hx i => (mD x hx _ _ (Fin.castSucc_ne_last i).symm).1.trans hδe) e8R
  let hF : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ F :=
    contMDiff_pi_space.mpr (fun i => hf i.castSucc)
  refine ⟨hG, hF, hreg, ?_⟩
  intro v
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + k))) = m + k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hF U hreg v
  let := akU (m := m) hF U hreg v
  let gL := g.aoz hF U hreg v
  let incl := abe F U v
  let φ := f (Fin.last k) ∘ incl
  let ψ := G ∘ incl
  have hincl := aF1 (m := m) hF U hreg v
  refine ⟨(hf _).comp hincl, hG.comp hincl, ?_⟩
  intro x
  have hb := svv v x
  have hp : incl x ∈ U := x.1.2
  have hn := Poincare.apI.g6R k he he8
  have agQ (χ : M → ℝ) (hχ : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ χ)
      (svx : ∀ i : Fin k, -e ≤ g.inner (incl x) (g.gradient χ (incl x))
        (g.gradient (f i.castSucc) (incl x)) ∧
        g.inner (incl x) (g.gradient χ (incl x)) (g.gradient (f i.castSucc) (incl x)) ≤ 0)
      (svy : ∀ w, D.k8 χ (incl x) w w ≤ C * g.inner (incl x) w w) :
      ∀ w : TangentSpace (𝓡 m) x,
        gL.abj.k8 (χ ∘ incl) x w w ≤ 2 * C * gL.inner x w w := by
    have hs := g.nNX hF U hreg v D hχ x
      (fun i => g.gradient (h i.castSucc) (incl x)) he hn.1 hn.2 he hC
      (fun i => (hunit _ hp _).2)
      (fun i => (atY _ hp _).trans (by linarith))
      (nNW _ hp)
      (fun i j hij => aJw _ hp _ _ (fun he => hij (Fin.castSucc_inj.mp he)))
      svx (fun i w => (hH _ hp _ w).1) svy
    intro w
    have hq : 0 ≤ gL.inner x w w := by
      by_cases hw : w = 0
      · simp [hw]
      · exact (gL.pos x w hw).le
    exact (hs w).trans (mul_le_mul_of_nonneg_right
      (Poincare.apI.nNY k he he8 hC) hq)
  have hφh := agQ (f (Fin.last k)) (hf _)
    (fun i => ⟨(abs_le.mp ((mD _ hp _ _ (Fin.castSucc_ne_last i).symm).1.trans hδe)).1,
      aJw _ hp _ _ (Fin.castSucc_ne_last i).symm⟩)
    (fun w => (hH _ hp _ w).1)
  have hψh := agQ G hG (fun i => ⟨(abs_le.mp (e8R _ hp i)).1, svu _ hp i⟩)
    (hGh _ hp)
  refine ⟨hb.1, hb.2.1, ?_, fun w => ⟨hφh w, hψh w⟩⟩
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 m) : afj F U v → Type _) :=
    ⟨gL.toRiemannianMetric⟩
  have hi (u z : TangentSpace (𝓡 m) x) : ⟪u, z⟫_ℝ = gL.inner x u z := rfl
  change gL.inner x (gL.gradient φ x) (gL.gradient ψ x) ≤ -1 / 8
  simpa only [hi, neg_div] using Poincare.InnerProductSpace.svB
    (gL.gradient φ x) (gL.gradient ψ x) hb.1.1 hb.2.1.1 hb.2.2 svt
end
end
section
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
theorem PoincareMT.RiemannianMetric.svn
    {d k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin ((d + 1) + k))) M]
    [IsManifold (𝓡 ((d + 1) + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric ((d + 1) + k) M)
    (D : PoincareMT.aO g) (hc : PoincareMT.mC g)
    (f : Fin (k + 1) → M → ℝ)
    (w : ∀ x : M, Fin (k + 1) → TangentSpace (𝓡 ((d + 1) + k)) x)
    (hf : ∀ i, ContMDiff (𝓡 ((d + 1) + k)) 𝓘(ℝ, ℝ) ∞ (f i))
    (U : Opens M) {δ C : ℝ} (hδ : 0 ≤ δ)
    (cQ : δ ≤ 1 / (8 * ((k : ℝ) + 1))) (hC : 0 ≤ C)
    (hunit : ∀ x ∈ U, ∀ i, g.cV x (g.gradient (f i) x) ≤ 1 ∧
      g.cV x (w x i) ≤ 1)
    (atY : ∀ x ∈ U, ∀ i,
      g.inner x (g.gradient (f i) x) (w x i) ≤ -1 + 2 * δ)
    (mD : ∀ x ∈ U, ∀ i j, i ≠ j →
      |g.inner x (g.gradient (f i) x) (g.gradient (f j) x)| ≤ δ)
    (aJw : ∀ x ∈ U, ∀ i j, i ≠ j →
      g.inner x (g.gradient (f i) x) (g.gradient (f j) x) ≤ 0)
    (hH : ∀ x ∈ U, ∀ i v, D.k8 (f i) x v v ≤ C * g.inner x v v)
    (p : M) {r R T : ℝ} (hr : 0 ≤ r) (hT : 0 < T)
    (aMU : r + 4 * T ≤ R)
    (hball : ∀ y, g.edist p y ≤ ENNReal.ofReal R → y ∈ U) :
    let P := fun y (i : Fin k) => f i.castSucc y
    let hP : ContMDiff (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin k → ℝ) ∞ P :=
      contMDiff_pi_space.mpr (fun i => hf i.castSucc)
    let F := fun y i => f i y
    let hF : ContMDiff (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ F :=
      contMDiff_pi_space.mpr hf
    ∃ hprefix : ∀ x ∈ U, Surjective
        (mfderiv (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin k → ℝ) P x),
      ∃ kL : ∀ x ∈ U, Surjective
          (mfderiv (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) F x),
        ∀ c : Fin (k + 1) → ℝ,
          let cP := fun i : Fin k => c i.castSucc
          letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((d + 1) + k))) =
            (d + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
          letI := ajb (m := d + 1) hP U hprefix cP
          letI := akU (m := d + 1) hP U hprefix cP
          let gP := g.aoz hP U hprefix cP
          letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((d + 1) + k))) =
            d + (k + 1)) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
          letI := ajb (m := d) hF U kL c
          letI := akU (m := d) hF U kL c
          let c7l := PoincareMT.RiemannianMetric.Induced.aOU g
            (abe F U c)
            (aF1 (m := d) hF U kL c)
            (bRL (m := d) hF U kL c)
          (PoincareMT.RiemannianMetric.e6 c7l).real
              {y | g.edist p (abe F U c y) ≤ ENNReal.ofReal r} ≤
            Real.exp (8 * (d : ℝ) * C * T) / T *
              gP.e6.real
                {y | g.edist p (abe P U cP y) ≤ ENNReal.ofReal (r + 2 * T)} := by
  classical
  let P := fun y (i : Fin k) => f i.castSucc y
  let hP : ContMDiff (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin k → ℝ) ∞ P :=
    contMDiff_pi_space.mpr (fun i => hf i.castSucc)
  let F := fun y i => f i y
  let hF : ContMDiff (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ F :=
    contMDiff_pi_space.mpr hf
  obtain ⟨_, hprefix, hbounds⟩ := g.nOq D f w hf U
    hδ cQ hC hunit atY mD aJw hH
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((d + 1) + k))) =
    (d + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
  let (c : Fin k → ℝ) := ajb (m := d + 1) hP U hprefix c
  let (c : Fin k → ℝ) := akU (m := d + 1) hP U hprefix c
  have hlast : ∀ c : Fin k → ℝ, ∀ x : afj P U c,
      mfderiv (𝓡 (d + 1)) 𝓘(ℝ, ℝ)
        (f (Fin.last k) ∘ abe P U c) x ≠ 0 := by
    intro c x hx
    let gP := g.aoz hP U hprefix c
    have hz := (gP.dw2 _ x).mpr hx
    have hb := ((hbounds c).2 x).1.1
    rw [hz] at hb
    simp only [PoincareMT.RiemannianMetric.cV, map_zero, Real.sqrt_zero] at hb
    norm_num at hb
  obtain ⟨kL, hvol⟩ := g.nN1 f hf U hprefix hlast
  refine ⟨hprefix, kL, ?_⟩
  intro c
  let cP := fun i : Fin k => c i.castSucc
  let gP := g.aoz hP U hprefix cP
  let φP := f (Fin.last k) ∘ abe P U cP
  let hφP := (hf (Fin.last k)).comp
    (aF1 (m := d + 1) hP U hprefix cP)
  obtain ⟨oW, kHF⟩ := hvol c
  obtain ⟨eHl, sO⟩ :=
    g.svR hc hP (hf (Fin.last k))
      U hprefix cP p (l := 1 / 2) (H := 2 * C) (by norm_num)
      (by positivity) hr hT (by norm_num; linarith) hball
      (fun x => ((hbounds cP).2 x).1)
      (fun x v _ => ((hbounds cP).2 x).2 v)
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((d + 1) + k))) =
    d + (k + 1)) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let := ajb (m := d) hF U kL c
  let := akU (m := d) hF U kL c
  dsimp only
  refine (le_of_eq (kHF {y | g.edist p y ≤ ENNReal.ofReal r}).symm).trans ?_
  have hnum : (d : ℝ) * (2 * C) * T / (1 / 2) ^ 2 = 8 * (d : ℝ) * C * T := by ring
  have hrad : r + T / (1 / 2) = r + 2 * T := by ring
  simpa only [hnum, hrad, Set.mem_ofPred_eq, P, cP] using sO (c (Fin.last k))
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
theorem PoincareMT.RiemannianMetric.nOa
    {n : ℕ} {M : Type*} [Qc M] [T3Space M] [Qo M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M) (hc : PoincareMT.mC g)
    {ι : Type*} (f : ι → M → ℝ)
    (hf : ∀ i, Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (p x : M) {q R : ℝ} (hq : 0 ≤ q)
    (oW : ∀ i, f i x = f i p)
    (aMU : (g.edist p x).toReal + q ≤ R)
    (oR : ∀ i z, g.edist p z ≤ ENNReal.ofReal R →
      g.cV z (g.gradient (f i) z) ≤ 1) :
    ∀ y, g.edist x y ≤ ENNReal.ofReal q → ∀ i, |f i y - f i p| ≤ q := by
  let := g.toMetricSpace
  intro y hy i
  have hxy : dist x y ≤ q := by
    change (g.edist x y).toReal ≤ q
    simpa only [ENNReal.toReal_ofReal hq] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
  have hb := g.e8V
    hc (hf i) x y (L := 1) (by
      intro z hz
      apply oR i z
      have hxz : dist x z ≤ (g.edist x y).toReal := by
        simpa only [Metric.mem_closedBall, dist_comm z x] using hz
      change (g.edist x y).toReal ≤ q at hxy
      have hpz : dist p z ≤ R := (dist_triangle p x z).trans
        (by change dist p x + dist x z ≤ R; change dist p x + q ≤ R at aMU
            linarith)
      rw [← ENNReal.ofReal_toReal (g.edist_ne_top p z)]
      exact ENNReal.ofReal_le_ofReal hpz)
  simp only [NNReal.coe_one, one_mul, oW i] at hb
  exact hb.trans hxy
end
section
noncomputable section
open Set MeasureTheory Filter TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology InnerProductSpace BigOperators
namespace PoincareMT.aO
section Pointwise
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qe (𝓡 (n + 1)) ∞ M]
  {g : RiemannianMetric (n + 1) M}
def bVD (D : aO g) (f K : M → ℝ) (β : ℝ) (x : M) : ℝ :=
  K x + (max 0 (-D.a3M f x) + (n : ℝ) * β) * β
theorem kGV (D : aO g)
    (f K : M → ℝ) {β : ℝ} (hβ : 0 ≤ β) {x : M} (hK : 0 ≤ K x) :
    0 ≤ D.bVD f K β x :=
  add_nonneg hK (mul_nonneg
    (add_nonneg (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg n) hβ)) hβ)
theorem kG0 (D : aO g)
    {f : M → ℝ} (hf : Qg (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    {K : M → ℝ} (hK : Qj K (g.ahS hf)) (β : ℝ) :
    Qj (D.bVD f K β) (g.ahS hf) := by
  apply hK.add
  exact (((continuousOn_const (c := (0 : ℝ))).sup
    (D.emL hf).neg).add
      continuousOn_const).mul continuousOn_const
theorem jeU (D : aO g)
    {f : M → ℝ} {x : M} (hreg : 0 < D.aiZ f x) (β : ℝ)
    (agQ : ∀ v : Qb (𝓡 (n + 1)) x,
      g.inner x (D.gradient f x) v = 0 →
      D.k8 f x v v / Real.sqrt (D.aiZ f x) ≤ β * g.inner x v v) :
    D.a3M f x ≤ (n : ℝ) * β := by
  let : Bundle.RiemannianBundle (Qb (𝓡 (n + 1)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let N := D.aGW f x
  let b := g.orthonormalBasis x
  have hN : g.inner x N N = 1 := by
    have hs := Real.sq_sqrt hreg.le
    have hr := (Real.sqrt_pos.2 hreg).ne'
    change g.inner x ((Real.sqrt (D.aiZ f x))⁻¹ • D.gradient f x)
      ((Real.sqrt (D.aiZ f x))⁻¹ • D.gradient f x) = 1
    simp only [map_smul, smul_apply, smul_eq_mul]
    change (Real.sqrt (D.aiZ f x))⁻¹ *
      ((Real.sqrt (D.aiZ f x))⁻¹ * D.aiZ f x) = 1
    field_simp
    exact hs.symm
  have hinner (v w : Qb (𝓡 (n + 1)) x) :
      ⟪v, w⟫_ℝ = g.inner x v w := rfl
  have r8 : (∑ i, g.inner x (D.dL8 f x (b i))
      (D.dL8 f x (b i))) = (n : ℝ) := by
    have ht := Poincare.LinearAlgebra.kGk b
      (ContinuousLinearMap.id ℝ (Qb (𝓡 (n + 1)) x))
      (fun _ _ => rfl) N hN
    simp only [ContinuousLinearMap.id_apply, hinner, hN] at ht
    change (∑ i, g.inner x (D.dL8 f x (b i))
      (D.dL8 f x (b i))) = (∑ i, g.inner x (b i) (b i)) - 1 at ht
    have hdiag (i) : g.inner x (b i) (b i) = 1 := by
      change ⟪b i, b i⟫_ℝ = 1
      simpa only [ite_true] using b.inner_eq_ite i i
    have hdim : Module.finrank ℝ (Qb (𝓡 (n + 1)) x) = n + 1 := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1
      simp
    simpa only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hdim, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right] using ht
  calc
    D.a3M f x ≤
        ∑ i, β * g.inner x (D.dL8 f x (b i))
          (D.dL8 f x (b i)) :=
      Finset.sum_le_sum fun i _ => agQ _ (D.suX hreg _)
    _ = β * ∑ i, g.inner x (D.dL8 f x (b i))
        (D.dL8 f x (b i)) := (Finset.mul_sum _ _ _).symm
    _ = (n : ℝ) * β := by rw [r8]; ring
variable [Qh M] [Qi M] [T3Space M]
theorem kG3
    (D : aO g)
    {f : M → ℝ} (hf : Qg (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    {I : Set ℝ} (hI : IsOpen I)
    (kZ : IsProperMap (I.restrictPreimage f))
    (hreg : ∀ x, f x ∈ I → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
    {t : ℝ} (ht : t ∈ I) {K : M → ℝ}
    (hKc : Qj K (g.ahS hf)) (β : ℝ) :
    (∫ z, D.bVD f K β (aai f (g.ahS hf) t z)
      ∂g.awL hf (g.ahS hf) (g.atu hf) t) =
      (∫ z, K (aai f (g.ahS hf) t z)
        ∂g.awL hf (g.ahS hf) (g.atu hf) t) +
      ((∫ z, max 0 (-D.a3M f (aai f (g.ahS hf) t z))
        ∂g.awL hf (g.ahS hf) (g.atu hf) t) +
        (n : ℝ) * β * g.aTd hf t) * β := by
  let := g6M (g := g) hf hI kZ hreg ht
  have hiK := d2J hf hI kZ hreg ht hKc
  have hiH := d2J hf hI kZ hreg ht
    ((continuousOn_const (c := (0 : ℝ))).sup
      (D.emL hf).neg)
  dsimp only [Function.comp_def, Pi.neg_apply] at hiK hiH
  have hiC := integrable_const ((n : ℝ) * β)
    (μ := g.awL hf (g.ahS hf) (g.atu hf) t)
  unfold bVD
  have hsplit := integral_add hiK ((hiH.add hiC).mul_const β)
  dsimp only [Pi.add_apply] at hsplit
  rw [hsplit, integral_mul_const, integral_add hiH hiC, integral_const]
  simp only [RiemannianMetric.aTd, smul_eq_mul,
    mul_comm _ ((n : ℝ) * β)]
theorem suY
    (D : aO g)
    {f : M → ℝ} (hf : Qg (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    {I : Set ℝ} (hI : IsOpen I)
    (kZ : IsProperMap (I.restrictPreimage f))
    (hreg : ∀ x, f x ∈ I → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
    {t α β : ℝ} (ht : t ∈ I) (hα : 0 < α) (hβ : 0 ≤ β)
    {K : M → ℝ} (hKc : Qj K (g.ahS hf))
    (agQ : ∀ x, f x = t → ∀ v : Qb (𝓡 (n + 1)) x,
      g.inner x (D.gradient f x) v = 0 →
      D.k8 f x v v / Real.sqrt (D.aiZ f x) ≤ β * g.inner x v v)
    (oM : ∀ x, f x = t →
      1 / α ≤ g.cV x (g.gradient f x) ∧
        g.cV x (g.gradient f x) ≤ 1) :
    (∫ z, D.bVD f K β (aai f (g.ahS hf) t z)
      ∂g.awL hf (g.ahS hf) (g.atu hf) t) ≤
      (∫ z, K (aai f (g.ahS hf) t z)
        ∂g.awL hf (g.ahS hf) (g.atu hf) t) +
      (n : ℝ) * (1 + α) * β ^ 2 * g.aTd hf t -
        β * deriv (g.aTd hf) t := by
  have hH : ∀ x, f x = t → D.a3M f x ≤ (n : ℝ) * β := by
    intro x hx
    have hq : 0 < D.aiZ f x :=
      Real.sqrt_pos.mp ((g.b8S f x).mpr
        (hreg x (by simpa only [hx] using ht)))
    exact D.jeU hq β (agQ x hx)
  have hb := mul_le_mul_of_nonneg_right
    (D.nNO hf hI kZ hreg ht hα hβ
      hH oM) hβ
  rw [D.kG3 hf hI kZ hreg ht hKc β]
  nlinarith
end Pointwise
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Bundle
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
def eMR (P : oY.ac5 F circumference)
    (x : M) : ℝ → P.charts.Point := fun s => (x, P.circle.quotient s)
theorem ovO
    (P : oY.ac5 F circumference) (x : M) :
    Qg 𝓘(ℝ, ℝ) (𝓡 (n + 1)) ∞ (eMR P x) := by
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  exact P.charts.bvg.comp
    (contMDiff_const.prodMk P.circle.cr3)
theorem uht
    (P : oY.ac5 F circumference) (x : M) (s : ℝ) :
    P.charts.split (eMR P x s)
      (jV (eMR P x) s) =
        (0, jV P.circle.quotient s) := by
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  have hF := (ovO P x).mdifferentiableAt (x := s) (by simp)
  apply Prod.ext
  · rw [P.charts.bmo]
    have h := mfderiv_comp_apply (f := eMR P x)
      (g := (Prod.fst : P.charts.Point → M)) s
      ((contMDiff_fst.comp P.charts.aI7).mdifferentiableAt (by simp)) hF 1
    have hc : (Prod.fst : P.charts.Point → M) ∘ eMR P x =
        fun _ => x := rfl
    rw [hc, mfderiv_const] at h
    exact h.symm
  · rw [P.charts.cG2]
    have h := mfderiv_comp_apply (f := eMR P x)
      (g := (Prod.snd : P.charts.Point → P.circle.Point)) s
      ((contMDiff_snd.comp P.charts.aI7).mdifferentiableAt (by simp)) hF 1
    exact h.symm
theorem uhu
    (P : oY.ac5 F circumference) (time : ℝ) (x : M) (s : ℝ) :
    (P.flow.metric time).cV (eMR P x s)
      (jV (eMR P x) s) = 1 := by
  let := P.circle.chartedSpace
  unfold RiemannianMetric.cV
  rw [P.ahN, uht]
  simp only [map_zero, zero_add]
  change Real.sqrt (P.circle.metric.inner (s : AddCircle circumference)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun r : ℝ => (r : AddCircle circumference)) s 1)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun r : ℝ => (r : AddCircle circumference)) s 1)) = 1
  rw [P.circle.epV]
  norm_num
theorem uhv
    (P : oY.ac5 F circumference) (time : ℝ) (x : M) (s t : ℝ) :
    (P.flow.metric time).edist (x, P.circle.quotient s) (x, P.circle.quotient t) ≤
      ENNReal.ofReal |s - t| := by
  have h := kKh (P.flow.metric time)
    ((ovO P x).of_le (by simp)) (by norm_num : (0 : ℝ) ≤ 1)
    (fun r => (uhu P time x r).le) s t
  simpa only [eMR, ENNReal.ofReal_one, one_mul] using h
theorem ugo
    (P : oY.ac5 F circumference) (time : ℝ) (x y : M) (s t : ℝ) :
    (P.flow.metric time).edist (x, P.circle.quotient s) (y, P.circle.quotient t) ≤
      (F.metric time).edist x y + ENNReal.ofReal |s - t| := by
  let : Bundle.RiemannianBundle (Qb (𝓡 (n + 1)) : P.charts.Point → Type _) :=
    ⟨(P.flow.metric time).toRiemannianMetric⟩
  calc
    (P.flow.metric time).edist (x, P.circle.quotient s) (y, P.circle.quotient t) ≤
        (P.flow.metric time).edist (x, P.circle.quotient s) (y, P.circle.quotient s) +
          (P.flow.metric time).edist (y, P.circle.quotient s) (y, P.circle.quotient t) :=
      Manifold.riemannianEDist_triangle
    _ ≤ (F.metric time).edist x y + ENNReal.ofReal |s - t| := by
      rw [ugN]
      exact add_le_add le_rfl (uhv P time y s t)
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
theorem otK (g : RiemannianMetric n M)
    (f : aW → M) (z : aW) :
    abV g (fun w => f (bg4 w)) z =
      abV g f (bg4 z) := by
  have hd := ucW (n := n) f z
  have h0 : mfderiv (𝓡 2) (𝓡 n) (fun w => f (bg4 w)) z
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      mfderiv (𝓡 2) (𝓡 n) f (bg4 z)
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
    erw [hd]
    change mfderiv (𝓡 2) (𝓡 n) f (bg4 z)
      (aPu (EuclideanSpace.basisFun (Fin 2) ℝ 0)) = _
    rw [nRH]
  have h1 : mfderiv (𝓡 2) (𝓡 n) (fun w => f (bg4 w)) z
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      -mfderiv (𝓡 2) (𝓡 n) f (bg4 z)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
    erw [hd]
    change mfderiv (𝓡 2) (𝓡 n) f (bg4 z)
      (aPu (EuclideanSpace.basisFun (Fin 2) ℝ 1)) = _
    rw [nRI, map_neg]
  simp only [abV, Matrix.det_fin_two, xZ, h0, h1, map_neg,
    neg_apply, neg_neg, neg_mul_neg]
theorem ucX (g : RiemannianMetric n M)
    (f : aW → M) (hf : IntegrableOn (abV g f) pJ volume) :
    IntegrableOn (abV g (fun w => f (bg4 w)))
      pJ volume := by
  have hi := (k6G.integrableOn_comp_preimage
    bg4.toMeasurableEquiv.measurableEmbedding).mpr hf
  rw [otJ] at hi
  change IntegrableOn (fun z => abV g (fun w => f (bg4 w)) z)
    pJ volume
  simp_rw [otK]
  exact hi
theorem ucY (g : RiemannianMetric n M)
    (f : aW → M) :
    cfH g (fun w => f (bg4 w)) = cfH g f := by
  unfold cfH
  simp_rw [otK]
  have h := k6G.setIntegral_preimage_emb
    bg4.toMeasurableEquiv.measurableEmbedding (abV g f) pJ
  rwa [otJ] at h
noncomputable def fJ0 {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
    (A : agw g c0 c1) : agw g c1 c0 where
  map := fun z => A.map (bg4 z)
  d54 := A.d54.comp bg4.continuous.continuousOn
    (fun z hz => (h6I z).mpr hz)
  periodic := by
    intro x s
    simp only [k6F]
    exact A.periodic x (1 - s)
  bFl := by
    intro x
    simp only [k6F, sub_zero]
    exact A.bLx x
  bLx := by
    intro x
    simp only [k6F, sub_self]
    exact A.bFl x
  axD := A.axD
  aLK := A.aLK
  dme := by
    intro x y
    have h := A.dme
      ⟨bg4 x, (h6I x).mpr x.property⟩
      ⟨bg4 y, (h6I y).mpr y.property⟩
    have hn : ‖bg4 x - bg4 y‖ = ‖(x : aW) - y‖ := by
      simpa only [dist_eq_norm] using ucV.dist_eq x y
    simpa only [hn] using h
  beY := by
    filter_upwards [k6G.quasiMeasurePreserving.ae
      A.beY] with z hz
    intro aVF
    exact (hz ((h6I z).mpr aVF)).comp z
      (k6H z).hasMFDerivAt.mdifferentiableAt
  a2y := ucX g A.map A.a2y
theorem gtW {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
    (A : agw g c0 c1) : (fJ0 A).area = A.area :=
  ucY g A.map
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT
theorem oHY
    {R : ℝ} (hR : 0 < R) {J J' J'' M M' M'' : ℝ → ℝ}
    (hJ : ∀ t ∈ Icc (0 : ℝ) R, Qz J (J' t) t)
    (hJ' : Qj J' (Icc (0 : ℝ) R))
    (hJ'' : ∀ t ∈ Ioo (0 : ℝ) R, Qz J' (J'' t) t)
    (hM : ∀ t ∈ Icc (0 : ℝ) R, Qz M (M' t) t)
    (hM' : Qj M' (Icc (0 : ℝ) R))
    (jyf : ∀ t ∈ Ioo (0 : ℝ) R, Qz M' (M'' t) t)
    (hpos : ∀ t ∈ Icc (0 : ℝ) R, 0 < M t)
    (z5 : 0 ≤ J' 0 * M 0 - J 0 * M' 0)
    (hineq : ∀ t ∈ Ioo (0 : ℝ) R, 0 ≤ J'' t * M t - J t * M'' t) :
    MonotoneOn (fun t => J t / M t) (Icc (0 : ℝ) R) := by
  have hJc : Qj J (Icc (0 : ℝ) R) :=
    fun t ht => (hJ t ht).continuousAt.continuousWithinAt
  have hMc : Qj M (Icc (0 : ℝ) R) :=
    fun t ht => (hM t ht).continuousAt.continuousWithinAt
  have hWd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) R) :
      Qz (fun s => J' s * M s - J s * M' s)
        (J'' t * M t - J t * M'' t) t := by
    convert! ((hJ'' t ht).mul (hM t ⟨ht.1.le, ht.2.le⟩)).sub
      ((hJ t ⟨ht.1.le, ht.2.le⟩).mul (jyf t ht)) using 1
    ring
  have ia5 : MonotoneOn (fun t => J' t * M t - J t * M' t)
      (Icc (0 : ℝ) R) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((hJ'.mul hMc).sub (hJc.mul hM'))
      (fun t ht => (hWd t (by simpa only [interior_Icc] using ht)).hasDerivWithinAt)
    intro t ht
    exact hineq t (by simpa only [interior_Icc] using ht)
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (hJc.div hMc (fun t ht => (hpos t ht).ne'))
    (fun t ht => ((hJ t (interior_subset ht)).div
      (hM t (interior_subset ht)) (hpos t (interior_subset ht)).ne').hasDerivWithinAt)
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) R := interior_subset ht
  exact div_nonneg (z5.trans (ia5 ⟨le_rfl, hR.le⟩ ht' ht'.1)) (sq_nonneg _)
theorem uOe
    {R kappa : ℝ} (hR : 0 < R) {J J' J'' M M' M'' k : ℝ → ℝ}
    (hJ : ∀ t ∈ Icc (0 : ℝ) R, Qz J (J' t) t)
    (hJ' : Qj J' (Icc (0 : ℝ) R))
    (hJ'' : ∀ t ∈ Ioo (0 : ℝ) R, Qz J' (J'' t) t)
    (hM : ∀ t ∈ Icc (0 : ℝ) R, Qz M (M' t) t)
    (hM' : Qj M' (Icc (0 : ℝ) R))
    (jyf : ∀ t ∈ Ioo (0 : ℝ) R, Qz M' (M'' t) t)
    (hpos : ∀ t ∈ Icc (0 : ℝ) R, 0 < M t)
    (hzero : J 0 = M 0) (z5 : M' 0 ≤ J' 0)
    (hjac : ∀ t ∈ Ioo (0 : ℝ) R, J'' t + k t * J t = 0)
    (oq : ∀ t ∈ Ioo (0 : ℝ) R, M'' t + kappa ^ 2 * M t = 0)
    (hk : ∀ t ∈ Ioo (0 : ℝ) R, k t ≤ kappa ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) R, M t ≤ J t := by
  have hM0 := hpos 0 ⟨le_rfl, hR.le⟩
  have hJc : Qj J (Icc (0 : ℝ) R) :=
    fun t ht => (hJ t ht).continuousAt.continuousWithinAt
  have hW0 : 0 ≤ J' 0 * M 0 - J 0 * M' 0 := by
    rw [hzero]
    nlinarith [mul_le_mul_of_nonneg_right z5 hM0.le]
  have hineq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) R) (hjt : 0 ≤ J t) :
      0 ≤ J'' t * M t - J t * M'' t := by
    have aPL : J'' t = -k t * J t := by linarith [hjac t ht]
    have c0r : M'' t = -kappa ^ 2 * M t := by linarith [oq t ht]
    rw [aPL, c0r]
    have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hk t ht)) hjt)
      (hpos t ⟨ht.1.le, ht.2.le⟩).le
    nlinarith
  have mo : ∀ t ∈ Icc (0 : ℝ) R, 0 < J t := by
    intro t ht
    by_contra hnot
    let S : Set ℝ := Icc 0 t ∩ J ⁻¹' Iic 0
    have hSc : Qn S := by
      apply (isCompact_Icc : Qn (Icc (0 : ℝ) t)).of_isClosed_subset
      · exact (hJc.mono (Icc_subset_Icc le_rfl ht.2)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic
      · exact inter_subset_left
    have hSne : S.Nonempty := ⟨t, ⟨⟨ht.1, le_rfl⟩, le_of_not_gt hnot⟩⟩
    obtain ⟨c, hc, hmin⟩ := hSc.exists_isLeast hSne
    have hcpos : 0 < c := by
      refine lt_of_le_of_ne hc.1.1 ?_
      intro heq
      have hbad := hc.2
      change J c ≤ 0 at hbad
      rw [← heq, hzero] at hbad
      exact hM0.not_ge hbad
    have hcR : c ≤ R := hc.1.2.trans ht.2
    have aeP (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) c) : 0 < J s := by
      by_contra hnot
      have hsS : s ∈ S := ⟨⟨hs.1.le, hs.2.le.trans hc.1.2⟩, le_of_not_gt hnot⟩
      exact hs.2.not_ge (hmin hsS)
    have hratio := oHY hcpos
      (fun s hs => hJ s ⟨hs.1, hs.2.trans hcR⟩)
      (hJ'.mono (Icc_subset_Icc le_rfl hcR))
      (fun s hs => hJ'' s ⟨hs.1, hs.2.trans_le hcR⟩)
      (fun s hs => hM s ⟨hs.1, hs.2.trans hcR⟩)
      (hM'.mono (Icc_subset_Icc le_rfl hcR))
      (fun s hs => jyf s ⟨hs.1, hs.2.trans_le hcR⟩)
      (fun s hs => hpos s ⟨hs.1, hs.2.trans hcR⟩) hW0
      (fun s hs => hineq s ⟨hs.1, hs.2.trans_le hcR⟩ (aeP s hs).le)
    have hquot := hratio ⟨le_rfl, hcpos.le⟩ ⟨hcpos.le, le_rfl⟩ hcpos.le
    change J 0 / M 0 ≤ J c / M c at hquot
    rw [hzero, div_self hM0.ne'] at hquot
    have atw := div_nonpos_of_nonpos_of_nonneg hc.2 (hpos c ⟨hcpos.le, hcR⟩).le
    linarith
  have hratio := oHY hR hJ hJ' hJ'' hM hM' jyf hpos
    hW0 (fun t ht => hineq t ht (mo t ⟨ht.1.le, ht.2.le⟩).le)
  intro t ht
  have hquot := hratio ⟨le_rfl, hR.le⟩ ht ht.1
  change J 0 / M 0 ≤ J t / M t at hquot
  rw [hzero, div_self hM0.ne'] at hquot
  exact (one_le_div (hpos t ht)).mp hquot
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uFQ
    (N : ajz) (e : d6 → d6)
    (x : d6) (b : Je (Fin 2) ℝ d6) :
    N.metric.zR e x =
      Real.sqrt (Matrix.of (fun i j : Fin 2 =>
        N.metric.c7 e x (b i) (b j))).det := by
  let c := EuclideanSpace.basisFun (Fin 2) ℝ
  let B := (N.metric.c7 e x).toBilinForm
  have apo := congrArg Matrix.det
    (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix c.toBasis b.toBasis B)
  simp only [Matrix.det_mul, Matrix.det_transpose, b.coe_toBasis] at apo
  have hdet : (c.toBasis.toMatrix b).det ^ 2 = 1 := by
    rcases c.det_to_matrix_orthonormalBasis_real b with h | h
    · rw [Module.Basis.det_apply] at h
      rw [h]
      norm_num
    · rw [Module.Basis.det_apply] at h
      rw [h]
      norm_num
  have acN : (LinearMap.BilinForm.toMatrix c.toBasis B).det =
      (LinearMap.BilinForm.toMatrix b.toBasis B).det := by
    calc
      _ = (c.toBasis.toMatrix b).det ^ 2 *
          (LinearMap.BilinForm.toMatrix c.toBasis B).det := by rw [hdet, one_mul]
      _ = (c.toBasis.toMatrix b).det *
          (LinearMap.BilinForm.toMatrix c.toBasis B).det *
            (c.toBasis.toMatrix b).det := by ring
      _ = _ := apo
  calc
    _ = Real.sqrt (LinearMap.BilinForm.toMatrix c.toBasis B).det := by
      unfold RiemannianMetric.zR
      congr 2
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply]
      rfl
    _ = Real.sqrt (LinearMap.BilinForm.toMatrix b.toBasis B).det := by rw [acN]
    _ = _ := by
      congr 2
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply]
      rfl
theorem ldn
    (N : ajz) (e : d6 → d6)
    (b : Je (Fin 2) ℝ d6)
    {r : ℝ} (hr : 0 < r)
    (afr : ∀ w : d6,
      N.metric.c7 e (r • b 0) (r • b 0) w = inner ℝ (r • b 0) w)
    (w : d6) :
    N.metric.c7 e (r • b 0) (b 0) w = inner ℝ (b 0) w := by
  have h := afr w
  simp only [map_smul, smul_apply, smul_eq_mul,
    real_inner_smul_left] at h
  exact mul_left_cancel₀ hr.ne' h
theorem uFR
    (N : ajz) (e : d6 → d6)
    (b : Je (Fin 2) ℝ d6)
    {r : ℝ} (hr : 0 < r)
    (afr : ∀ w : d6,
      N.metric.c7 e (r • b 0) (r • b 0) w = inner ℝ (r • b 0) w) :
    N.metric.c7 e (r • b 0) (b 1) (b 1) =
      N.metric.zR e (r • b 0) ^ 2 := by
  have hrow := ldn N e b hr afr
  have h00 : N.metric.c7 e (r • b 0) (b 0) (b 0) = 1 := by
    rw [hrow]
    simp
  have h01 : N.metric.c7 e (r • b 0) (b 0) (b 1) = 0 := by
    rw [hrow]
    simp
  have hnonneg : 0 ≤ N.metric.c7 e (r • b 0) (b 1) (b 1) := by
    let v := mfderiv (𝓡 2) (𝓡 2) e (r • b 0) (b 1)
    change 0 ≤ N.metric.inner (e (r • b 0)) v v
    by_cases hv : v = 0
    · simp only [hv, map_zero, le_refl]
    · exact (N.metric.pos _ _ hv).le
  rw [uFQ N e _ b,
    Matrix.det_fin_two, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply,
    Matrix.of_apply, h00, h01, one_mul, zero_mul, sub_zero, Real.sq_sqrt hnonneg]
theorem ldo
    (N : ajz) (e : d6 → d6)
    (b : Je (Fin 2) ℝ d6)
    {r : ℝ} (hr : 0 < r)
    (afr : ∀ w : d6,
      N.metric.c7 e (r • b 0) (r • b 0) w = inner ℝ (r • b 0) w)
    (w : d6) :
    N.metric.c7 e (r • b 0) w w =
      inner ℝ (b 0) w ^ 2 +
        N.metric.zR e (r • b 0) ^ 2 * inner ℝ (b 1) w ^ 2 := by
  have hrow := ldn N e b hr afr
  have hcol : N.metric.c7 e (r • b 0) (b 1) (b 0) = 0 := by
    change N.metric.inner (e (r • b 0))
      (mfderiv (𝓡 2) (𝓡 2) e (r • b 0) (b 1))
      (mfderiv (𝓡 2) (𝓡 2) e (r • b 0) (b 0)) = 0
    rw [N.metric.symm]
    change N.metric.c7 e (r • b 0) (b 0) (b 1) = 0
    rw [hrow]
    simp
  have hw : inner ℝ (b 0) w • b 0 + inner ℝ (b 1) w • b 1 = w := by
    simpa only [Fin.sum_univ_two] using b.sum_repr' w
  conv_lhs => rw [← hw]
  simp only [map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul, hrow, b.inner_eq_ite,
    Fin.zero_ne_one, if_false, if_true, hcol,
    uFR N e b hr afr]
  ring
theorem uFS
    (N : ajz) {e : d6 → d6}
    (b : OrthonormalBasis (Fin 2) ℝ d6)
    {r : ℝ} (hr : 0 < r)
    (he : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e (r • b 0))
    (hi : Function.Injective (mfderiv (𝓡 2) (𝓡 2) e (r • b 0)))
    (afr : ∀ᶠ s in 𝓝 r, ∀ w : d6,
      N.metric.c7 e (s • b 0) (s • b 0) w = inner ℝ (s • b 0) w)
    (w : d6) :
    let ρ : ℝ → ℝ := fun s => N.metric.zR e (s • b 0)
    N.metric.c7 e (r • b 0)
      (ajp (N.metric.c7 e)
        (r • b 0) (r • b 0) w) w =
      r * ρ r * deriv ρ r * inner ℝ (b 1) w ^ 2 := by
  let B : d6 → d6 →L[ℝ] d6 →L[ℝ] ℝ :=
    N.metric.c7 e
  let ρ : ℝ → ℝ := fun s => N.metric.zR e (s • b 0)
  have hB : DifferentiableAt ℝ B (r • b 0) :=
    (N.metric.aii he).differentiableAt (by simp)
  have hρ : DifferentiableAt ℝ ρ r := by
    exact ((N.metric.aFq he hi).1.comp
      (f := fun s : ℝ => s • b 0) r (by fun_prop)).differentiableAt (by simp)
  have w8 : HasDerivAt (fun s : ℝ => s • b 0) (b 0) r := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id r).smul_const (b 0)
  have hpair : HasDerivAt (fun s => B (s • b 0) w w)
      (fderiv ℝ B (r • b 0) (b 0) w w) r := by
    have hBd : HasDerivAt (fun s => B (s • b 0))
        (fderiv ℝ B (r • b 0) (b 0)) r := by
      exact HasFDerivAt.comp_hasDerivAt (l := B) (f := fun s : ℝ => s • b 0)
        r hB.hasFDerivAt w8
    simpa only [map_zero, add_zero] using
      (hBd.clm_apply (hasDerivAt_const r w)).clm_apply (hasDerivAt_const r w)
  have hscalar : HasDerivAt
      (fun s => inner ℝ (b 0) w ^ 2 + ρ s ^ 2 * inner ℝ (b 1) w ^ 2)
      (2 * ρ r * deriv ρ r * inner ℝ (b 1) w ^ 2) r := by
    convert! ((hρ.hasDerivAt.pow 2).mul_const (inner ℝ (b 1) w ^ 2)).const_add
      (inner ℝ (b 0) w ^ 2) using 1
    norm_num
  have heq : (fun s => B (s • b 0) w w) =ᶠ[𝓝 r]
      (fun s => inner ℝ (b 0) w ^ 2 + ρ s ^ 2 * inner ℝ (b 1) w ^ 2) := by
    filter_upwards [afr, Ioi_mem_nhds hr] with s hgs hs
    exact ldo N e b hs hgs w
  have hd : fderiv ℝ B (r • b 0) (b 0) w w =
      2 * ρ r * deriv ρ r * inner ℝ (b 1) w ^ 2 :=
    hpair.deriv.symm.trans (heq.deriv_eq.trans hscalar.deriv)
  have hsymm : ∀ᶠ x in 𝓝 (r • b 0), ∀ u v, B x u v = B x v u :=
    Eventually.of_forall fun _ _ _ => N.metric.symm _ _ _
  have hm := abq.djO hB
    (N.metric.aVi hi) hsymm w w (r • b 0)
  rw [hsymm.self_of_nhds w (ajp B (r • b 0) (r • b 0) w)] at hm
  simp only [map_smul, smul_apply, smul_eq_mul, hd] at hm
  change B (r • b 0)
    (ajp B (r • b 0) (r • b 0) w) w =
      r * ρ r * deriv ρ r * inner ℝ (b 1) w ^ 2
  nlinarith [hm]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology
namespace PoincareMT.afq
def cia (j : ℕ) : Set ℝ :=
  Ioo (ccg j + 1) (bUl j + 1)
theorem jZ6 : Monotone cia := by
  intro i j hij
  apply Ioo_subset_Ioo
  · dsimp [ccg]
    exact_mod_cast (show -((j : ℤ) + 2) + 1 ≤ -((i : ℤ) + 2) + 1 by omega)
  · have hcast : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    have hi := (inv_le_inv₀ (by positivity : (0 : ℝ) < (j : ℝ) + 2)
      (by positivity : (0 : ℝ) < (i : ℝ) + 2)).2
      (by linarith)
    dsimp [bUl]
    linarith
theorem p5d (j : ℕ) : cia j ⊆ Iio 1 := by
  intro t ht
  exact ht.2.trans (by linarith [jZP j])
theorem mdi (t : ℝ) (ht : t < 1) :
    ∃ j, t ∈ cia j := by
  obtain ⟨j, hj⟩ := exists_nat_gt (max (-t) (1 / (1 - t)))
  have hjt : -t < (j : ℝ) := (le_max_left _ _).trans_lt hj
  have hjr : 1 / (1 - t) < (j : ℝ) := (le_max_right _ _).trans_lt hj
  have hprod : 1 < (j : ℝ) * (1 - t) := (div_lt_iff₀ (by linarith)).mp hjr
  refine ⟨j, ?_, ?_⟩
  · change -((j : ℝ) + 2) + 1 < t
    linarith
  · have hinv : ((j : ℝ) + 2)⁻¹ < 1 - t :=
      (by
        rw [inv_eq_one_div]
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 2)).2 (by nlinarith))
    change t < -((j : ℝ) + 2)⁻¹ + 1
    linarith
theorem yD2 : (⋃ j, cia j) = Iio 1 := by
  apply Subset.antisymm
  · exact iUnion_subset p5d
  · intro t ht
    exact mem_iUnion.mpr (mdi t ht)
theorem yDU {K : Set ℝ} (hK : Qn K)
    (hKU : K ⊆ Iio 1) : ∃ j, K ⊆ cia j := by
  apply hK.elim_directed_cover cia (fun _ => isOpen_Ioo)
  · simpa only [yD2] using hKU
  · exact jZ6.directed_le
end PoincareMT.afq
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem yEv
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (hab : a < 0 ∧ 0 < b)
    {t r C : ℝ} (ht : t ∈ Ioo a b)
    (hcomplete : G.f9.aio (G.m4.w9 t))
    (hC : 1 < C) :
    ∀ᶠ k in atTop,
      (fun x ↦ ((G.embedding k).toFun (t, x)).2) '' G.m4.awj t r ⊆
        (S.flow (G.subsequence k)).awj t (C * r) := by
  let g := G.m4.w9 t
  let p := G.m4.base
  have hcompact : Qn (closure (g.ball p r)) :=
    g.aLd hcomplete p r
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  filter_upwards [G.dF3 hcompact ht hC,
    eventually_ge_atTop j] with k hk hjk
  let h := (S.flow (G.subsequence k)).w9 t
  let e := (G.embedding k).baT (G.ae9 k) ht
  have hsource : g.ball p r ⊆ e.source :=
    subset_closure.trans (hj.trans (G.auQ hjk))
  have he : ∀ x ∈ e.source, Qm (𝓡 n) (𝓡 n) 1 e x :=
    fun x hx ↦ ((G.embedding k).aVQ
      (G.ae9 k) ht hx).of_le (by simp)
  have hbound : ∀ x ∈ g.ball p r, ∀ v : Qb (𝓡 n) x,
      h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ C * g.cV x v :=
    fun x hx v ↦ (hk x (subset_closure hx) v).1
  have hbase : e p = (S.flow (G.subsequence k)).base :=
    congrArg Prod.snd (G.iCF hab k ht)
  change e '' g.ball p r ⊆ h.ball (S.flow (G.subsequence k)).base (C * r)
  simpa only [hbase] using g.evj h e p
    (zero_lt_one.trans hC) hsource he hbound
theorem p5t
    {n : ℕ} (C : d5.{0} n) {a b c d : ℝ}
    (F : ℕ → anZ n a b C) (H : ℕ → anZ n c d C)
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    (aBC : a < 0 ∧ 0 < b) (aET : c < 0 ∧ 0 < d)
    (azO : G.f9.aio (G.m4.w9 0))
    (aHw : L.f9.aio (L.m4.w9 0))
    (hsource : ∀ k r, (F (G.subsequence k)).awj 0 r =
      (H (L.subsequence k)).awj 0 r)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in atTop, ∀ x ∈ G.m4.awj 0 r,
      ∃ y ∈ L.m4.awj 0 (4 * r),
        ((L.embedding k).toFun (0, y)).2 = ((G.embedding k).toFun (0, x)).2 ∧
        ((L.embedding k).inverse (0, ((G.embedding k).toFun (0, x)).2)).2 = y := by
  have eyK : Qn (closure (L.m4.awj 0 (4 * r))) :=
    (L.m4.w9 0).aLd aHw
      L.m4.base (4 * r)
  obtain ⟨j, hj⟩ := L.aoZ eyK
  filter_upwards [G.yEv aBC aBC azO
      (by norm_num : (1 : ℝ) < 2),
    L.evg aET aET aHw
      (mul_pos (by norm_num : (0 : ℝ) < 2) hr) (by norm_num : (1 : ℝ) < 2),
    eventually_ge_atTop j] with k hG hL hjk x hx
  have ax7 := hG (mem_image_of_mem _ hx)
  rw [hsource k (2 * r)] at ax7
  obtain ⟨y, hy, hxy⟩ := hL ax7
  have hy' : y ∈ L.m4.awj 0 (4 * r) := by
    simpa only [show (2 : ℝ) * (2 * r) = 4 * r by ring] using hy
  refine ⟨y, hy', hxy, ?_⟩
  have hyE : y ∈ L.exhaustion k :=
    L.auQ hjk (hj (subset_closure hy'))
  have heq : (L.embedding k).toFun (0, y) =
      (0, ((G.embedding k).toFun (0, x)).2) :=
    Prod.ext ((L.embedding k).bv0 0 y) hxy
  simpa only [heq] using congrArg Prod.snd
    ((L.embedding k).tA (0, y) ⟨aET, hyE⟩)
theorem eyI
    {n : ℕ} (C : d5.{0} n) {a b c d : ℝ}
    (F : ℕ → anZ n a b C) (H : ℕ → anZ n c d C)
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    (aBC : a < 0 ∧ 0 < b) (aET : c < 0 ∧ 0 < d)
    (azO : G.f9.aio (G.m4.w9 0))
    (aHw : L.f9.aio (L.m4.w9 0))
    (hsource : ∀ k r, (F (G.subsequence k)).awj 0 r =
      (H (L.subsequence k)).awj 0 r)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in atTop,
      let f := fun x ↦ ((L.embedding k).inverse
        (0, ((G.embedding k).toFun (0, x)).2)).2
      MapsTo f (G.m4.awj 0 r) (L.m4.awj 0 (4 * r)) ∧
      (∀ x ∈ G.m4.awj 0 r, ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x) ∧
      (∀ x ∈ G.m4.awj 0 r,
        ((L.embedding k).toFun (0, f x)).2 = ((G.embedding k).toFun (0, x)).2) := by
  obtain ⟨i, hi⟩ := G.aoZ
    ((G.m4.w9 0).aLd azO
      G.m4.base r)
  obtain ⟨j, hj⟩ := L.aoZ
    ((L.m4.w9 0).aLd aHw
      L.m4.base (4 * r))
  filter_upwards [p5t C F H G L aBC aET
    azO aHw hsource hr, eventually_ge_atTop i, eventually_ge_atTop j]
    with k hk hik hjk
  let f := fun x ↦ ((L.embedding k).inverse
    (0, ((G.embedding k).toFun (0, x)).2)).2
  have hf (x) (hx : x ∈ G.m4.awj 0 r) : f x ∈ L.m4.awj 0 (4 * r) := by
    obtain ⟨y, hy, _, hfy⟩ := hk x hx
    simpa only [f, hfy] using hy
  have heq (x) (hx : x ∈ G.m4.awj 0 r) :
      ((L.embedding k).toFun (0, f x)).2 = ((G.embedding k).toFun (0, x)).2 := by
    obtain ⟨y, hy, hxy, hfy⟩ := hk x hx
    simpa only [f, hfy] using hxy
  refine ⟨hf, ?_, heq⟩
  intro x hx
  have hxE : x ∈ G.exhaustion k := G.auQ hik (hi (subset_closure hx))
  have hyE : f x ∈ L.exhaustion k := L.auQ hjk
    (hj (subset_closure (hf x hx)))
  have o9 := (L.embedding k).cBx (L.ae9 k) aET hyE
  rw [heq x hx] at o9
  exact o9.comp x (f := fun z ↦ ((G.embedding k).toFun (0, z)).2)
    ((G.embedding k).aVQ (G.ae9 k) aBC hxE)
end PoincareMT.adL
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Topology
namespace PoincareMT.adL
def eWL {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    adL S where
  f9 := G.f9
  m4 := G.m4
  subsequence := G.subsequence ∘ φ
  ahP := G.ahP.comp hφ
  exhaustion := G.exhaustion ∘ φ
  ae9 k := G.ae9 (φ k)
  bhm k := G.bhm (φ k)
  aWt k := G.aWt (φ k)
  aM9 k := G.auQ (hφ.monotone (Nat.le_succ k))
  aR6 := by
    apply Subset.antisymm (subset_univ _)
    intro x _
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show x ∈ ⋃ j, G.exhaustion j by
      rw [G.aR6]; exact mem_univ x)
    exact mem_iUnion.mpr ⟨j, G.auQ (hφ.id_le j) hj⟩
  embedding := fun k ↦ G.embedding (φ k)
  a1H k := G.a1H (φ k)
  ay7 k := G.ay7 (φ k)
  b12 := by
    intro j K I hK hKj hI hIt ε hε
    obtain ⟨N, _, hN⟩ := G.b12 (φ j) K I hK hKj hI hIt ε hε
    refine ⟨max j N, le_max_left _ _, ?_⟩
    intro k hk t ht x hx v w hv hw
    exact hN (φ k) ((le_max_right j N).trans (hk.trans (hφ.id_le k))) t ht x hx v w hv hw
  aWC := by
    intro q j r K hK hKj ε hε
    obtain ⟨N, _, hN⟩ := G.aWC q (φ j) r K hK hKj ε hε
    refine ⟨max j N, le_max_left _ _, ?_⟩
    intro k hk i l z hz
    exact hN (φ k) ((le_max_right j N).trans (hk.trans (hφ.id_le k))) i l z hz
end PoincareMT.adL
namespace PoincareMT.b17
def eWL {n : ℕ} {a b : ℝ} {H : axa n a b}
    (G : b17 H) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    b17 H where
  apv := G.apv.eWL φ hφ
  drp := G.drp
end PoincareMT.b17
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.afq
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9 bY.bsl bY.bZx
  bY.bZy
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qh M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qo M]
  {K : oz n M}
noncomputable def a4G : d5.{0} n where
  carrier := Shrink.{0} M
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := (Poincare.Topology.SecondCountable.bBI M).t2Space
  t3Space := (Poincare.Topology.SecondCountable.bBI M).t3Space
  abd :=
    (Poincare.Topology.SecondCountable.bBI M).symm.isEmbedding.secondCountableTopology
  connected := by
    simpa only [image_univ, EquivLike.range_eq_univ] using
      isConnected_univ.image (Poincare.Topology.SecondCountable.bBI M)
        (Poincare.Topology.SecondCountable.bBI M).continuous.continuousOn
noncomputable def mda (S : afq K) (j k : ℕ) :
    bY n (Shrink.{0} M)
      (Ioo (ccg j + 1) (bUl j + 1)) :=
  (S.rescaling k).flow.shrink.translate (-1)
    (by
      rintro t ⟨s, hs, rfl⟩
      have := jZP j
      change s + -1 < 0
      linarith [hs.2])
    ordConnected_Ioo
    (by
      refine ⟨0, ⟨?_, ?_⟩, (bUl j + 1) / 2, ⟨?_, ?_⟩, ?_⟩
      all_goals have := iCA j
      all_goals have := gKZ j
      all_goals linarith)
noncomputable def cTV (S : afq K) (j k : ℕ) :
    anZ n (ccg j + 1) (bUl j + 1)
      (a4G (M := M)) where
  base := equivShrink M (S.base k)
  flow := S.mda j k
  e6 := (a4G (M := M)).cg9
    ((S.mda j k).metric 0)
  dDG := fun _ _ ↦ (1, 0)
  eSJ := fun _ _ ↦ rfl
  dpn := fun _ _ ↦ rfl
noncomputable def yDk (S : afq K) (j : ℕ) :
    auw n (ccg j + 1) (bUl j + 1) where
  carrier := fun _ ↦ a4G (M := M)
  flow := S.cTV j
theorem yDl (S : afq K) (j k : ℕ) :
    (S.cTV j k).mdb := rfl
theorem p42 (S : afq K) (j k : ℕ)
    (t r : ℝ) (x : Shrink.{0} M) :
    x ∈ (S.cTV j k).awj t r ↔
      (equivShrink M).symm x ∈
        ((S.rescaling k).flow.metric (t - 1)).ball (S.base k) r := by
  change ((S.rescaling k).flow.shrink.metric (t - 1)).edist
    (equivShrink M (S.base k)) x < _ ↔ _
  rw [bY.cj6, Equiv.symm_apply_apply]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem yDm (S : afq K) (j : ℕ)
    (kq : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      ∀ t ∈ Icc (ccg j) (bUl j),
      ∀ x ∈ ((S.rescaling k).flow.metric (-1)).ball (S.base k) 1,
        ((S.rescaling k).flow.connection t).iQ x ≤ C) :
    ∃ r κ : ℝ, 0 < r ∧ 0 < κ ∧ ∀ᶠ k in atTop,
      ENNReal.ofReal (κ * r ^ n) ≤ (S.cTV j k).c2e r := by
  obtain ⟨C, hC, hbound⟩ := kq
  let r : ℝ := (C + 1)⁻¹
  have hCp : 0 < C + 1 := by linarith
  have hr : 0 < r := inv_pos.mpr hCp
  have hr1 : r ≤ 1 := (inv_le_one₀ hCp).2 (by linarith)
  have hrC : C ≤ r⁻¹ ^ 2 := by
    dsimp [r]
    rw [inv_inv]
    nlinarith
  have atI := ENNReal.toReal_pos (edN n).ne'
    (f0K n)
  refine ⟨r, K.kappa / (aO1 n).toReal, hr,
    div_pos K.aqS atI, ?_⟩
  filter_upwards [hbound] with k hk
  have hnc := (S.rescaling k).asd (-1) (by norm_num) (S.base k) r hr
    (by
      intro t ht x hx
      have htime : t ∈ Icc (ccg j) (bUl j) := by
        constructor
        · have := iCA j
          nlinarith [ht.1]
        · exact ht.2.trans (gKZ j).le
      have hx1 : x ∈ ((S.rescaling k).flow.metric (-1)).ball (S.base k) 1 :=
        lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal hr1)
      rw [abs_of_nonneg (show 0 ≤ ((S.rescaling k).flow.connection t).iQ x
        from Real.sqrt_nonneg _)]
      exact (hk t htime x hx1).trans hrC)
  have cQ : ENNReal.ofReal (K.kappa * r ^ n) ≤
      m7 ((S.rescaling k).flow.shrink.metric (-1))
        (((S.rescaling k).flow.shrink.metric (-1)).ball (equivShrink M (S.base k)) r) := by
    rw [auP, bY.eOf,
      Equiv.symm_apply_apply, ← auP]
    exact hnc
  have hvol := gK6 (a4G (M := M))
    ((S.rescaling k).flow.shrink.metric (-1))
    (((S.rescaling k).flow.shrink.metric (-1)).ball (equivShrink M (S.base k)) r)
    K.aqS hr cQ
  simpa only [anZ.c2e, anZ.azx, d5.bXB,
    cTV, mda, bY.translate, zero_add,
    a4G] using hvol
set_option maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
noncomputable def gK0 (S : afq K) (j : ℕ)
    (kq : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      ∀ t₀ ∈ Icc (ccg j) (bUl j),
      ∀ t ∈ Icc (ccg j) (bUl j),
      ∀ x ∈ ((S.rescaling k).flow.metric t₀).ball (S.base k) A,
        ((S.rescaling k).flow.connection t).iQ x ≤ C) :
    axa n
      (ccg j + 1) (bUl j + 1) where
  aTF := by
    have := iCA j
    have := gKZ j
    constructor <;> linarith
  sequence := S.yDk j
  dTu := by
    change ∀ k, (S.cTV j k).mdb
    exact S.yDl j
  dpo := by
    intro A _
    apply Filter.Eventually.of_forall
    intro k
    change IsCompact (closure
      (((S.rescaling k).flow.shrink.metric (0 + -1)).ball (equivShrink M (S.base k)) A))
    rw [zero_add]
    have hcomplete : mC ((S.rescaling k).flow.shrink.metric (-1)) :=
      ((S.rescaling k).flow.e8C (-1)).2
        ((S.rescaling k).complete (-1) (by norm_num))
    exact ((S.rescaling k).flow.shrink.metric (-1)).aLd
      hcomplete (equivShrink M (S.base k)) A
  evx := by
    intro A hA I _ _ _ hI
    obtain ⟨C, hC, hbound⟩ := kq A hA
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound] with k hk
    refine ⟨aNa.refl (S.cTV j k)
      (I ×ˢ (S.cTV j k).azx A), fun _ _ ↦ rfl, hC, ?_⟩
    intro t ht x hx
    change ((S.rescaling k).flow.shrink.connection (t - 1)).iQ x ≤ C
    rw [bY.cQ5]
    apply hk (-1)
    · exact ⟨(iCA j).trans (by norm_num), (gKZ j).le⟩
    · have ht' := hI ht
      constructor <;> linarith [ht'.1, ht'.2]
    · simpa only [zero_sub] using (S.p42 j k 0 A x).mp hx
  cmZ := by
    intro A hA
    obtain ⟨C, hC, hbound⟩ := kq A hA
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound] with k hk
    dsimp only
    intro t₀ ht₀ t ht x hx
    change ((S.rescaling k).flow.shrink.connection (t - 1)).iQ x ≤ C
    rw [bY.cQ5]
    exact hk (t₀ - 1) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
      (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩ ((equivShrink M).symm x)
      ((S.p42 j k t₀ A x).mp hx)
  cSE := by
    apply S.yDm j
    obtain ⟨C, hC, hbound⟩ := kq 1 (by norm_num)
    refine ⟨C, hC, hbound.mono fun k hk ↦ ?_⟩
    exact hk (-1) ⟨(iCA j).trans (by norm_num),
      (gKZ j).le⟩
theorem yzZ (S : afq K)
    (P : agf K) (j : ℕ)
    (kq : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      ∀ t₀ ∈ Icc (ccg j) (bUl j),
      ∀ t ∈ Icc (ccg j) (bUl j),
      ∀ x ∈ ((S.rescaling k).flow.metric t₀).ball (S.base k) A,
        ((S.rescaling k).flow.connection t).iQ x ≤ C) :
    Nonempty (b17 (S.gK0 j kq)) :=
  P.dEa (S.gK0 j kq).aTF.1
    (S.gK0 j kq).aTF.2 (S.gK0 j kq)
end PoincareMT.afq
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.afq
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qo M]
theorem yzX {K : oz n M}
    (S : afq K) (P : agf K)
    (a r : ℝ) (ha : -2 ≤ a) (ha0 : a < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ s ≤ a, ∀ t ≤ a,
      ∀ x ∈ ((S.rescaling k).flow.metric s).ball (S.base k) r,
        |((S.rescaling k).flow.connection t).iQ x| ≤ C := by
  let σ := -a / 2
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hσ1 : σ ≤ 1 := by dsimp [σ]; linarith
  let B := 3 * (n : ℝ) / (2 * σ ^ 3)
  let E := Real.exp (r ^ 2 / (2 * (-σ - a)))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 < E := Real.exp_pos _
  refine ⟨B * E + 1, by positivity, ?_⟩
  intro k s hs t ht x hx
  have hbound := (S.rescaling k).mcw P
    hs ht (show a < -σ by dsimp [σ]; linarith) (neg_neg_of_pos hσ) (S.base k) x hx
  have hscalar := S.yz4 P k σ hσ hσ1
  rw [abs_of_nonneg (show 0 ≤ ((S.rescaling k).flow.connection t).iQ x
    from Real.sqrt_nonneg _)]
  exact (hbound.trans (mul_le_mul_of_nonneg_right hscalar hE.le)).trans (by linarith)
end PoincareMT.afq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.agf
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qo M]
  {K : oz n M}
theorem yAl (P : agf K)
    {R τ : ℝ} {p q : M} (r : aZQ K.flow 0 R p q τ) :
    2 * deriv (fun s => aat K.flow 0 p q s) τ +
      aTL K.flow 0 (fun z => aat K.flow 0 p z.1 z.2) τ q -
      (K.flow.connection (0 - τ)).aF q + aat K.flow 0 p q τ / τ = 0 := by
  obtain ⟨Q⟩ := P.bmG R (r.ai5.trans r.ad4)
  have ht := (Q.dFZ p q τ r).1
  have hg := (Q.dFZ p q τ r).2.1
  have htime : (fun s => aat K.flow 0 p q s) =ᶠ[𝓝 τ]
      (fun s => r.representative (q, s)) := by
    have hnb := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (r.a5x.mem_nhds r.aCc)
    filter_upwards [hnb] with s hs
    exact (r.cbo (q, s) hs).symm
  have oR : aTL K.flow 0
      (fun z => aat K.flow 0 p z.1 z.2) τ q =
      aTL K.flow 0 r.representative τ q := by
    unfold aTL
    simp only [mvfderiv, (iCf r).mfderiv_eq]
    rfl
  rw [r.cbo (q, τ) r.aCc] at ht hg
  rw [htime.deriv_eq, oR, ht, hg]
  ring
end PoincareMT.agf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qh M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qo M]
namespace agf
theorem p3N
    {K : oz n M} (P : agf K)
    (p : M) {c τ : ℝ} (R : aUH K c) (hτ : 0 < τ)
    (e : Jc (Qa ℝ (Fin n)) M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {a : Qa ℝ (Fin n)} {r : ℝ}
    (hball : Metric.closedBall a r ⊆ e.source)
    {B : ℝ≥0} (hB : ∀ x ∈ Metric.closedBall a r, ∀ v : Qa ℝ (Fin n),
      (R.flow.metric (-τ)).cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ B * ‖v‖)
    {x y : Qa ℝ (Fin n)} (hx : x ∈ Metric.ball a r) (hy : y ∈ Metric.ball a r) :
    |Real.sqrt (aat K.flow 0 p (e x) (c * τ)) -
      Real.sqrt (aat K.flow 0 p (e y) (c * τ))| ≤
      (Real.sqrt (3 / τ) / 2 * B) * dist x y := by
  have hc := R.ai5
  have d7 (q : M) (v : Qb (𝓡 n) q) :
      (K.flow.metric (0 - c * τ)).cV q v =
        Real.sqrt c * (R.flow.metric (-τ)).cV q v := by
    have hi : (K.flow.metric (0 - c * τ)).inner q v v =
        c * (R.flow.metric (-τ)).inner q v v := by
      rw [R.dVx (-τ) (by linarith)]
      rw [show c * (-τ) = 0 - c * τ by ring]
      field_simp
    unfold RiemannianMetric.cV
    rw [hi, Real.sqrt_mul hc.le]
  let B' : ℝ≥0 := Real.toNNReal (Real.sqrt c) * B
  have hB' : ∀ x ∈ Metric.closedBall a r, ∀ v : Qa ℝ (Fin n),
      (K.flow.metric (0 - c * τ)).cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ B' * ‖v‖ := by
    intro z hz v
    rw [d7]
    simpa only [B', NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _), mul_assoc] using
      mul_le_mul_of_nonneg_left (hB z hz v) (Real.sqrt_nonneg c)
  have h := (P.p3O p (mul_pos hc hτ)
    e he hei hball hB').dist_le_mul x hx y hy
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
  have hcancel : Real.sqrt (3 / (c * τ)) * Real.sqrt c = Real.sqrt (3 / τ) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 3 / (c * τ))]
    congr 1
    field_simp
  have hconst : Real.sqrt (3 / (c * τ)) / 2 * (B' : ℝ) = Real.sqrt (3 / τ) / 2 * B := by
    simp only [B', NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    nlinarith [congrArg (fun z : ℝ => z * B / 2) hcancel]
  simpa only [hconst] using h
theorem mcC
    {K : oz n M} (P : agf K)
    (p q : M) {c α β τ A : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hτ : τ ∈ Icc α β) (hA : aat K.flow 0 p q (c * β) ≤ A) :
    aat K.flow 0 p q (c * τ) ≤ A * β ^ 2 / α ^ 2 := by
  have ht := hα.trans_le hτ.1
  have hb := ht.trans_le hτ.2
  have h := P.mcD p q (mul_pos hc ht)
    (mul_le_mul_of_nonneg_left hτ.2 hc.le)
  have aqO : aat K.flow 0 p q (c * τ) * τ ^ 2 ≤
      aat K.flow 0 p q (c * β) * β ^ 2 := by
    apply (mul_le_mul_iff_right₀ (pow_pos hc 2)).mp
    nlinarith
  apply (le_div_iff₀ (pow_pos hα 2)).mpr
  have hpow : α ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hα.le hτ.1 2
  have hnonneg := (P.cTU p q (c * τ) (mul_pos hc ht)).le
  exact (mul_le_mul_of_nonneg_left hpow hnonneg).trans
    (aqO.trans (mul_le_mul_of_nonneg_right hA (sq_nonneg β)))
private theorem yAa {u v A C d : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huA : u ≤ A) (hvA : v ≤ A)
    (hbound : |Real.sqrt u - Real.sqrt v| ≤ C * d) :
    |u - v| ≤ 2 * Real.sqrt A * C * d := by
  have hs : Real.sqrt u + Real.sqrt v ≤ 2 * Real.sqrt A := by
    linarith [Real.sqrt_le_sqrt huA, Real.sqrt_le_sqrt hvA]
  have heq : |u - v| = |Real.sqrt u - Real.sqrt v| * (Real.sqrt u + Real.sqrt v) := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)), ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
  rw [heq]
  have hC : 0 ≤ C * d := (abs_nonneg _).trans hbound
  have hm := mul_le_mul hbound hs
    (add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)) hC
  nlinarith
theorem yAb
    {K : oz n M} (P : agf K)
    (p : M) {c α β : ℝ} (R : aUH K c) (hα : 0 < α)
    (e : Jc (Qa ℝ (Fin n)) M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {a : Qa ℝ (Fin n)} {r A : ℝ}
    (hball : Metric.closedBall a r ⊆ e.source)
    {B : ℝ≥0} (hB : ∀ τ ∈ Icc α β, ∀ x ∈ Metric.closedBall a r,
      ∀ v : Qa ℝ (Fin n),
        (R.flow.metric (-τ)).cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ B * ‖v‖)
    (hA : ∀ x ∈ Metric.ball a r, aat K.flow 0 p (e x) (c * β) ≤ A)
    {x y : Qa ℝ (Fin n)} (hx : x ∈ Metric.ball a r) (hy : y ∈ Metric.ball a r)
    {s t : ℝ} (hs : s ∈ Icc α β) (ht : t ∈ Icc α β) :
    |aat K.flow 0 p (e x) (c * s) - aat K.flow 0 p (e y) (c * t)| ≤
      (2 * Real.sqrt (A * β ^ 2 / α ^ 2) * (Real.sqrt (3 / α) / 2 * B)) * dist x y +
        (2 * A * β ^ 2 / α ^ 3) * |s - t| := by
  have hc := R.ai5
  have agR := hα.trans_le hs.1
  have htpos := hα.trans_le ht.1
  have hsp := P.p3N p R agR e he hei hball
    (hB s hs) hx hy
  have hratio : Real.sqrt (3 / s) ≤ Real.sqrt (3 / α) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) hα hs.1)
  have hsp' : |Real.sqrt (aat K.flow 0 p (e x) (c * s)) -
      Real.sqrt (aat K.flow 0 p (e y) (c * s))| ≤
      (Real.sqrt (3 / α) / 2 * B) * dist x y := by
    apply hsp.trans
    gcongr
  have oD := yAa
    (P.cTU p (e x) (c * s) (mul_pos hc agR)).le
    (P.cTU p (e y) (c * s) (mul_pos hc agR)).le
    (P.mcC p (e x) hc hα hs (hA x hx))
    (P.mcC p (e y) hc hα hs (hA y hy)) hsp'
  have htime := P.yAc p (e y) hc hα ht hs
  have aI4 : |aat K.flow 0 p (e y) (c * s) -
      aat K.flow 0 p (e y) (c * t)| ≤ (2 * A * β ^ 2 / α ^ 3) * |s - t| := by
    apply htime.trans
    gcongr
    exact hA y hy
  calc
    _ ≤ |aat K.flow 0 p (e x) (c * s) - aat K.flow 0 p (e y) (c * s)| +
        |aat K.flow 0 p (e y) (c * s) - aat K.flow 0 p (e y) (c * t)| :=
      abs_sub_le _ _ _
    _ ≤ _ := by nlinarith [oD, aI4]
theorem yAd
    {K : oz n M} (P : agf K)
    (p : M) {c α β : ℝ} (R : aUH K c) (hα : 0 < α)
    (e : Jc (Qa ℝ (Fin n)) M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {a : Qa ℝ (Fin n)} {r A : ℝ} (oRB : 0 ≤ A)
    (hball : Metric.closedBall a r ⊆ e.source)
    {B : ℝ≥0} (hB : ∀ τ ∈ Icc α β, ∀ x ∈ Metric.closedBall a r,
      ∀ v : Qa ℝ (Fin n),
        (R.flow.metric (-τ)).cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ B * ‖v‖)
    (hA : ∀ x ∈ Metric.ball a r, aat K.flow 0 p (e x) (c * β) ≤ A) :
    Jg (Real.toNNReal
      (2 * Real.sqrt (A * β ^ 2 / α ^ 2) * (Real.sqrt (3 / α) / 2 * B) +
        2 * A * β ^ 2 / α ^ 3))
      (fun z : Qa ℝ (Fin n) × ℝ => aat K.flow 0 p (e z.1) (c * z.2))
      (Metric.ball a r ×ˢ Icc α β) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  apply (P.yAb p R hα e he hei hball hB hA
    hz.1 hw.1 hz.2 hw.2).trans
  have hsp : dist z.1 w.1 ≤ dist z w := by rw [Prod.dist_eq]; exact le_max_left _ _
  have htm : |z.2 - w.2| ≤ dist z w := by
    rw [Prod.dist_eq, ← Real.dist_eq]
    exact le_max_right _ _
  calc
    _ ≤ (2 * Real.sqrt (A * β ^ 2 / α ^ 2) * (Real.sqrt (3 / α) / 2 * B)) * dist z w +
        (2 * A * β ^ 2 / α ^ 3) * dist z w := by gcongr
    _ = _ := by ring
end agf
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
private theorem yAr {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv f t ≤ 2 * f t / t) :
    f b / b ^ 2 ≤ f a / a ^ 2 := by
  let w := fun t : ℝ => (t ^ 2)⁻¹
  have hw : AbsolutelyContinuousOnInterval w a b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    apply (contDiffOn_id.pow 2).inv
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact pow_ne_zero 2 (ha.trans_le ht.1).ne'
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc a b)]
      (fun t => -(deriv f t * w t + f t * deriv w t)) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with t ht htab
    have htpos := ha.trans htab.1
    have gK2 : deriv w t = -2 / t ^ 3 := by
      have h := ((hasDerivAt_id t).pow 2).inv (pow_ne_zero 2 htpos.ne')
      have hfun : ((id : ℝ → ℝ) ^ 2)⁻¹ = w := by funext s; rfl
      rw [hfun] at h
      have heq : deriv w t = -(2 * t) / (t ^ 2) ^ 2 := by
        simpa only [w, id_eq, Pi.pow_apply, Pi.inv_apply, Nat.cast_ofNat,
          Nat.reduceSub, pow_one, mul_one] using h.deriv
      rw [heq]
      field_simp
    rw [gK2]
    have hmul := mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr (sq_nonneg t))
    have heq : (2 * f t / t) * (t ^ 2)⁻¹ = f t * (2 / t ^ 3) := by field_simp
    rw [heq] at hmul
    dsimp only [w, Pi.zero_apply]
    rw [neg_div, mul_neg]
    nlinarith
  have hi := intervalIntegral.integral_nonneg_of_ae_restrict hab hnonneg
  rw [intervalIntegral.integral_neg, hf.integral_deriv_mul_eq_sub hw] at hi
  simpa only [w, div_eq_mul_inv] using (neg_nonneg.mp hi |> sub_nonpos.mp)
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qh M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qo M]
namespace agf
theorem yAs
    {K : oz n M} (P : agf K)
    (p q : M) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    aat K.flow 0 p q b / b ^ 2 ≤ aat K.flow 0 p q a / a ^ 2 := by
  have hb := ha.trans_le hab
  obtain ⟨V⟩ := P.cAZ (b + 1) (by linarith)
  obtain ⟨D⟩ := V.dVC p
  have hae : ∀ᵐ x ∂m7 (K.flow.metric 0),
      aat K.flow 0 p x b / b ^ 2 ≤ aat K.flow 0 p x a / a ^ 2 := by
    filter_upwards [P.mcJ D] with x hx
    have hsub : Ioo a b ⊆ Ioo 0 (b + 1) := fun t ht => ⟨ha.trans ht.1, by linarith [ht.2]⟩
    have hreg : ∀ᵐ t ∂volume.restrict (Ioo a b), (x, t) ∈ D.ahS :=
      hx.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    apply yAr ha hab
      (mcI D x ha hab (by linarith))
    filter_upwards [hreg] with t ht
    obtain ⟨reg⟩ := D.dFY (x, t) ht
    exact (le_abs_self _).trans (P.p3S reg)
  have hclosed : IsClosed {x : M | aat K.flow 0 p x b / b ^ 2 ≤
      aat K.flow 0 p x a / a ^ 2} :=
    isClosed_le ((P.cvt p b hb).div_const _)
      ((P.cvt p a ha).div_const _)
  exact hclosed.closure_subset ((m7 (K.flow.metric 0)).dense_of_ae hae q)
theorem yAt
    {K : oz n M} (P : agf K)
    (p q : M) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    aat K.flow 0 p q b ≤ aat K.flow 0 p q a * b ^ 2 / a ^ 2 := by
  have h := (div_le_iff₀ (pow_pos (ha.trans_le hab) 2)).mp
    (P.yAs p q ha hab)
  simpa only [div_mul_eq_mul_div] using h
end agf
namespace afq
theorem p3T
    {K : oz n M} (S : afq K)
    (P : agf K) (k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    aat K.flow 0 S.reference (S.base k) (S.scale k * τ) ≤
      (n : ℝ) / 2 * max (τ ^ 2) (τ ^ 2)⁻¹ := by
  have hc := S.iO k
  rcases le_total τ 1 with ht | ht
  · have h := P.p3R S.reference (S.base k) (mul_pos hc hτ)
      (by nlinarith : S.scale k * τ ≤ S.scale k)
    have heq : aat K.flow 0 S.reference (S.base k) (S.scale k) * S.scale k ^ 2 /
        (S.scale k * τ) ^ 2 = aat K.flow 0 S.reference (S.base k) (S.scale k) / τ ^ 2 := by
      field_simp
    rw [heq] at h
    apply h.trans
    calc
      _ ≤ ((n : ℝ) / 2) / τ ^ 2 := div_le_div_of_nonneg_right
        (S.f0y k) (sq_nonneg τ)
      _ ≤ _ := by rw [div_eq_mul_inv]; gcongr; exact le_max_right _ _
  · have h := P.yAt S.reference (S.base k) hc
      (by nlinarith : S.scale k ≤ S.scale k * τ)
    have heq : aat K.flow 0 S.reference (S.base k) (S.scale k) *
        (S.scale k * τ) ^ 2 / S.scale k ^ 2 =
        aat K.flow 0 S.reference (S.base k) (S.scale k) * τ ^ 2 := by field_simp
    rw [heq] at h
    apply h.trans
    exact (mul_le_mul_of_nonneg_right (S.f0y k) (sq_nonneg τ)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
end afq
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT.agf
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qo M]
  {K : oz n M}
theorem yAx
    {R τ : ℝ} {p : M} (D : fpl K.flow 0 R p)
    (hτ : 0 < τ) (hτR : τ < R)
    {e : Qa ℝ (Fin n) → M} {V : Set (Qa ℝ (Fin n))}
    (he : ∀ x ∈ V, ContinuousAt e x) {B : ℝ≥0}
    (zO : ∀ x ∈ V, ∀ y ∈ V,
      (K.flow.metric 0).edist (e x) (e y) ≤ (B : ℝ≥0∞) * EDist.edist x y) :
    LocallyLipschitzOn V (fun x ↦ aat K.flow 0 p (e x) τ) := by
  let g := K.flow.metric 0
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qv (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have mcG : Jg B e V := zO
  have mcH : Jg B (fun x ↦ (e x, τ)) V := by
    simpa using mcG.prodMk (LipschitzWith.const τ).lipschitzOnWith
  have iCh : LocallyLipschitzOn (univ ×ˢ Ioo 0 R)
      (fun z : M × ℝ ↦ aat K.flow 0 p z.1 z.2) := D.jZS
  intro x hx
  obtain ⟨L, W, hW, hWL⟩ := iCh (x := (e x, τ)) ⟨mem_univ _, hτ, hτR⟩
  have hW' : W ∈ 𝓝 (e x, τ) := by
    rwa [nhdsWithin_eq_nhds.mpr ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ _, hτ, hτR⟩)] at hW
  refine ⟨L * B, V ∩ (fun y ↦ (e y, τ)) ⁻¹' W, ?_, ?_⟩
  · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (((he x hx).prodMk continuousAt_const).preimage_mem_nhds hW'))
  · exact hWL.comp (mcH.mono inter_subset_left) (fun _ hy ↦ hy.2)
theorem p3X
    (P : agf K) (p : M) {τ : ℝ} (hτ : 0 < τ) :
    ∀ a : M, ∃ U : Set (Qa ℝ (Fin n)),
      IsOpen U ∧ (chartAt (Qa ℝ (Fin n)) a) a ∈ U ∧
      U ⊆ (chartAt (Qa ℝ (Fin n)) a).target ∧
      ∃ C : ℝ≥0, Jg C
        ((fun q ↦ aat K.flow 0 p q τ) ∘
          (chartAt (Qa ℝ (Fin n)) a).symm) U := by
  obtain ⟨V⟩ := P.cAZ (τ + 1) (by linarith)
  obtain ⟨D⟩ := V.dVC p
  intro a
  obtain ⟨B, r, hr, hball, hdist⟩ := (K.flow.metric 0).kVn a
  have hloc := yAx D hτ (by linarith)
    (fun x hx ↦ ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) a (hball hx)).contMDiffAt
      (extChartAt_target_mem_nhds' (hball hx))).continuousAt) hdist
  obtain ⟨C, W, hW, hWL⟩ := hloc (Metric.mem_ball_self hr)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hr)] at hW
  obtain ⟨U, hU, hUo, haU⟩ := mem_nhds_iff.mp (inter_mem hW (Metric.ball_mem_nhds _ hr))
  refine ⟨U, hUo, ?_, ?_, C, ?_⟩
  · simpa using haU
  · intro x hx
    simpa using hball (hU hx).2
  · simpa [Function.comp_def] using hWL.mono (fun x hx ↦ (hU hx).1)
end PoincareMT.agf
end
section
open Set
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem yHT
    (g : RiemannianMetric 3 M) {u : M → ℝ}
    (hu : Qg (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    {A : aZ → M} (hA : Qg (𝓡 2) (𝓡 3) ∞ A)
    {c : ℝ} (oW : ∀ q, u (A q) = c)
    {V : Set M} (hV : IsOpen V) {Q : M → M}
    (hQ : Qf (𝓡 3) (𝓡 3) ∞ Q V) (hAV : ∀ q, A q ∈ V)
    {L C : ℝ} (hL : 0 < L) (hC : 0 < C)
    (aeF : ∀ q, ∀ v : Qb (𝓡 3) (A q), mvfderiv (𝓡 3) u (A q) v = 0 →
      g.cV (Q (A q)) (mfderiv (𝓡 3) (𝓡 3) Q (A q) v) ≤
        L * g.cV (A q) v)
    (u7 : ∀ q, ∀ v : Qb (𝓡 2) q,
      g.cV (A q) (mfderiv (𝓡 2) (𝓡 3) A q v) ≤
        C * (ady 2).cV q v)
    (q r : aZ) :
    g.edist (Q (A q)) (Q (A r)) ≤ ENNReal.ofReal (L * C * Real.pi) := by
  have hQs (q : aZ) := hQ.contMDiffAt (hV.mem_nhds (hAV q))
  have hsmooth : Qg (𝓡 2) (𝓡 3) ∞ (Q ∘ A) := fun q => (hQs q).comp q (hA q)
  have azZ (q : aZ) (v : Qb (𝓡 2) q) :
      mvfderiv (𝓡 3) u (A q) (mfderiv (𝓡 2) (𝓡 3) A q v) = 0 := by
    have heq : u ∘ A = fun _ => c := funext oW
    have hderiv := congrArg (fun T => T v)
      (mfderiv_comp q ((hu (A q)).mdifferentiableAt (by simp))
        ((hA q).mdifferentiableAt (by simp)))
    rw [heq, mfderiv_const, zero_apply] at hderiv
    change 0 = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (A q)
      (mfderiv (𝓡 2) (𝓡 3) A q v) at hderiv
    change (NormedSpace.fromTangentSpace (u (A q)))
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (A q)
        (mfderiv (𝓡 2) (𝓡 3) A q v)) = 0
    rw [← hderiv, map_zero]
  have hbound (q : aZ) (v : Qb (𝓡 2) q) :
      g.cV ((Q ∘ A) q) (mfderiv (𝓡 2) (𝓡 3) (Q ∘ A) q v) ≤
        (L * C) * (ady 2).cV q v := by
    rw [mfderiv_comp q ((hQs q).mdifferentiableAt (by simp))
      ((hA q).mdifferentiableAt (by simp))]
    exact (aeF q _ (azZ q v)).trans
      ((mul_le_mul_of_nonneg_left (u7 q v) hL.le).trans_eq (mul_assoc _ _ _).symm)
  have hd := (ady 2).d36
    g (hsmooth.of_le (by simp)) (mul_pos hL hC) hbound q r
  have hpi : (ady 2).edist q r ≤ ENNReal.ofReal Real.pi := by
    rw [Poincare.Geometry.Riemannian.akh.cGd (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (Real.arccos_le_pi _)
  apply hd.trans
  rw [ENNReal.ofReal_mul (mul_pos hL hC).le]
  exact mul_le_mul' le_rfl hpi
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT
private theorem yIS
    {ε : ℝ} {B : abl} (hB : acF ε 0 B)
    {z : e8} (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹) :
    akP 0 (chartAt (Qa ℝ (Fin 2)) z.1)
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
      (abt 0 (chartAt (Qa ℝ (Fin 2)) z.1)
        B 0 (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)) < ε ^ 2 := by
  obtain ⟨_, bound, hbound, nQ⟩ := hB
  have hterm : akP 0 (chartAt (Qa ℝ (Fin 2)) z.1)
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
      (abt 0 (chartAt (Qa ℝ (Fin 2)) z.1)
        B 0 (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)) ≤
      ah1 0 B ⌊ε⁻¹⌋₊ z := by
    dsimp only [ah1]
    apply Finset.single_le_sum (f := fun k =>
      akP 0 (chartAt (Qa ℝ (Fin 2)) z.1)
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
        (abt 0 (chartAt (Qa ℝ (Fin 2)) z.1)
          B k (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)))
    · intro k _
      exact cl6 z.1 _ _
    · simp
  exact hterm.trans_lt ((nQ z hz).trans_lt hbound)
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
theorem gLh
    (g : RiemannianMetric 3 M) (f : e8 → M)
    {ε Q : ℝ} (hε : 0 ≤ ε)
    (lZ : acF ε 0 (fun z v w => Q * oP g f z v w))
    {z : e8} (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹)
    (v : aiK z) :
    |Q * oP g f z v v - ada 0 z v v| ≤
      ε * ada 0 z v v := by
  let : Bundle.RiemannianBundle (aiK : e8 → Type _) :=
    ⟨a6J.toRiemannianMetric⟩
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let p : n6 := (c z.1, z.2)
  let x : e8 := (c.symm p.1, p.2)
  let b := ctJ z.1 p
  let : FiniteDimensional ℝ (aiK x) := Module.Finite.of_basis b
  let D := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f x
  let A : aiK x →ₗ[ℝ] aiK x →ₗ[ℝ] ℝ :=
    Q • (g.inner (f x)).toBilinForm.comp D.toLinearMap D.toLinearMap -
      (a6J.inner x).toBilinForm
  have a99 : Matrix.of (fun i j => inner ℝ (b i) (b j)) = ab6 0 c p := by
    ext i j
    simp only [Matrix.of_apply, b, cgj]
    exact dRn z.1 p i j
  have hcoef (i j : Fin 3) : A (b i) (b j) =
      vh (fun z v w => Q * oP g f z v w)
        c p i j - ab6 0 c p i j := by
    change Q * oP g f x (b i) (b j) -
      a6J.inner x (b i) (b j) = _
    rw [b6z]
    simp only [b, cgj]
    rfl
  have hA : (∑ i : Fin 2 → Fin 3, ∑ j : Fin 2 → Fin 3,
      (∏ r, (Matrix.of (fun i j => inner ℝ (b i) (b j)))⁻¹ (i r) (j r)) *
        A (b (i 0)) (b (i 1)) * A (b (j 0)) (b (j 1))) ≤ ε ^ 2 := by
    simp only [a99, hcoef]
    exact (yIS lZ hz).le
  have hx : x = z := Prod.ext (c.left_inv (mem_chart_source _ z.1)) rfl
  have hbound : ∀ w : aiK x,
      |Q * oP g f x w w - ada 0 x w w| ≤
        ε * ada 0 x w w := by
    intro w
    have h := pfN A b hε hA w
    change |Q * oP g f x w w - a6J.inner x w w| ≤
      ε * a6J.inner x w w at h
    simpa only [b6z] using h
  exact Eq.mp (congrArg (fun y : e8 =>
    ∀ w : aiK y,
      |Q * oP g f y w w - ada 0 y w w| ≤
        ε * ada 0 y w w) hx) hbound v
theorem yIE
    (g : RiemannianMetric 3 M) (f : e8 → M)
    {ε Q : ℝ} (hε : 0 < ε) (hQ : 0 < Q)
    (hf : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (lZ : acF ε 0 (fun z v w => Q * oP g f z v w))
    (q r : aZ) {a : ℝ} (ha : a ∈ Ioo (-ε⁻¹) ε⁻¹) :
    g.edist (f (q, a)) (f (r, a)) ≤
      ENNReal.ofReal (Real.sqrt ((1 + ε) * 2 / Q) * Real.pi) := by
  have jU (q : aZ) :
      Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f (q, a) :=
    hf.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ q, ha⟩)
  let F : aZ → M := fun q => f (q, a)
  have hF : Qg (𝓡 2) (𝓡 3) 1 F := by
    intro q
    exact ((jU q).comp q (contMDiffAt_id.prodMk contMDiffAt_const)).of_le (by simp)
  have hderiv (q : aZ) (v : Qb (𝓡 2) q) :
      mfderiv (𝓡 2) (𝓡 3) F q v =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (q, a) (v, 0) := by
    dsimp only [TangentSpace] at v ⊢
    change mfderiv (𝓡 2) (𝓡 3) (f ∘ fun q : aZ => (q, a)) q v = _
    have h := mfderiv_comp_apply q ((jU q).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const) v
    simp only [id_eq, mfderiv_prod_left] at h
    exact h
  have hC : 0 < Real.sqrt ((1 + ε) * 2 / Q) := Real.sqrt_pos.mpr (by positivity)
  have hbound (q : aZ) (v : Qb (𝓡 2) q) :
      g.inner (F q) (mfderiv (𝓡 2) (𝓡 3) F q v)
        (mfderiv (𝓡 2) (𝓡 3) F q v) ≤
        (Real.sqrt ((1 + ε) * 2 / Q)) ^ 2 * (ady 2).inner q v v := by
    have h := (abs_le.mp (gLh
      g f hε.le lZ (z := (q, a)) ha (v, 0))).2
    rw [hderiv, Real.sq_sqrt (by positivity : 0 ≤ (1 + ε) * 2 / Q)]
    simp only [oP, ada, sub_zero, mul_one,
      zero_mul, add_zero, buU, RiemannianMetric.a8E] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hQ]
    simp only [buU, RiemannianMetric.a8E]
    nlinarith
  have hdist := (ady 2).bSm g hF hC hbound q r
  have hpi : (ady 2).edist q r ≤ ENNReal.ofReal Real.pi := by
    rw [cGd (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (Real.arccos_le_pi _)
  exact hdist.trans (by
    rw [ENNReal.ofReal_mul hC.le]
    exact mul_le_mul' le_rfl hpi)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.ami
variable {kappa : ℝ} (S : ami kappa)
local instance (k : ℕ) : Qc (S.term k).carrier.carrier :=
  (S.term k).carrier.topologicalSpace
local instance (k : ℕ) : Qh (S.term k).carrier.carrier :=
  (S.term k).carrier.measurableSpace
local instance (k : ℕ) : Qi (S.term k).carrier.carrier :=
  (S.term k).carrier.borelSpace
local instance (k : ℕ) : Qd (Qa ℝ (Fin 3))
    (S.term k).carrier.carrier := (S.term k).carrier.chartedSpace
local instance (k : ℕ) : Qe (𝓡 3) ∞ (S.term k).carrier.carrier :=
  (S.term k).carrier.isManifold
local instance (k : ℕ) : T2Space (S.term k).carrier.carrier := (S.term k).carrier.t2Space
local instance (k : ℕ) : T3Space (S.term k).carrier.carrier := (S.term k).carrier.t3Space
local instance (k : ℕ) : SecondCountableTopology (S.term k).carrier.carrier :=
  (S.term k).carrier.abd
local instance afnL (k : ℕ) : Qo (S.term k).carrier.carrier :=
  (S.term k).connectedSpace
theorem p5D
    (P : auG)
    (adh : bwv S)
    (r : ℝ) (hr : 0 < r) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, ∀ t : ℝ, t ≤ 0 →
      ∀ x ∈ ((S.term k).flow.flow.metric 0).ball (S.term k).base r,
        ((S.term k).flow.flow.connection t).aah m x ≤ D := by
  obtain ⟨C, hC, hbound⟩ := adh (r + 1) (by linarith)
  let K := C + 1
  have hK : 0 < K := by dsimp [K]; linarith
  obtain ⟨D, hD, axL⟩ := P.bfE m K K 1 hK hK (by norm_num)
  refine ⟨D, hD, ?_⟩
  intro k t ht x hx
  let B := S.term k
  change x ∈ (B.flow.flow.metric 0).ball B.base r at hx
  have hshift : (fun s : ℝ ↦ s + (t - 1)) '' Icc 0 1 ⊆ Iic 0 := by
    rintro _ ⟨s, hs, rfl⟩
    change s + (t - 1) ≤ 0
    linarith [hs.2]
  have hnontrivial : (Icc (0 : ℝ) 1).Nontrivial := by
    exact ⟨0, by norm_num, 1, by norm_num, by norm_num⟩
  let Ft := B.flow.flow.translate (t - 1) hshift ordConnected_Icc hnontrivial
  have hcompact : Qn (closure ((Ft.metric 0).ball x 1)) := by
    change IsCompact (closure ((B.flow.flow.metric (0 + (t - 1))).ball x 1))
    exact (B.flow.flow.metric (0 + (t - 1))).aLd
      (B.flow.complete _ (by linarith)) x 1
  have kq : ∀ s ∈ Icc 0 1, ∀ y ∈ (Ft.metric 0).ball x 1,
      (Ft.connection s).iQ y ≤ K := by
    intro s hs y hy
    have aZ5 : y ∈ (B.flow.flow.metric (t - 1)).ball x 1 := by
      simpa only [Ft, bY.translate, zero_add] using hy
    have hy0 := P.dp9 B.carrier.carrier B.flow (t - 1) 0
      (by linarith) le_rfl x 1 aZ5
    have bOe : y ∈ (B.flow.flow.metric 0).ball B.base (r + 1) := by
      let := (B.flow.flow.metric 0).toMetricSpace
      have hx' : dist x B.base < r := by
        simpa only [← (B.flow.flow.metric 0).toMetricSpace_ball, Metric.mem_ball] using hx
      have hy' : dist y x < 1 := by
        simpa only [← (B.flow.flow.metric 0).toMetricSpace_ball, Metric.mem_ball] using hy0
      rw [← (B.flow.flow.metric 0).toMetricSpace_ball, Metric.mem_ball]
      linarith [dist_triangle y x B.base]
    have hle := hbound k (s + (t - 1)) (by linarith [hs.2]) y bOe
    exact (le_abs_self _).trans (hle.trans (by dsimp [K]; linarith))
  have clC : x ∈ (Ft.metric 0).ball x (1 / 2) := by
    change (Ft.metric 0).edist x x < ENNReal.ofReal (1 / 2)
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
    positivity
  have hder := axL B.carrier.carrier 1 (by norm_num)
    (by rw [div_self hK.ne']) Ft x hcompact kq 1 (by norm_num) x clC
  change (B.flow.flow.connection (1 + (t - 1))).aah m x ≤
    D / (1 : ℝ) ^ ((m : ℝ) / 2) at hder
  rw [show 1 + (t - 1) = t by ring, Real.one_rpow, div_one] at hder
  exact hder
end PoincareMT.ami
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qo M]
  {S : akq 3 M} {G : apL S}
theorem dFU.jZE
    (C : dFU G) (p : M) :
    (G.flow.metric (-1)).e6 ((G.flow.metric (-1)).ball p (1 / 4)) =
      ENNReal.ofReal fpi := by
  let := C.aFT
  let := C.aUV
  let := C.aZ7
  let : Qh (C.surface × ℝ) := borel _
  let : Qi (C.surface × ℝ) := ⟨rfl⟩
  let : T3Space (C.surface × ℝ) := C.cTS.toHomeomorph.t3Space
  have h := RiemannianMetric.fEX
    (G.flow.metric (-1)) (C.bMR (-1)) C.cTS
    (C.jZF (-1) (by norm_num)) p (1 / 4)
  exact h.trans (C.tobMS.jZE (C.cTS p))
theorem a3l.yyE
    (q : a3l G) (p : M) :
    ENNReal.ofReal fpi ≤
      (G.flow.metric (-1)).e6 ((G.flow.metric (-1)).ball p (1 / 4)) := by
  let := q.a4E
  let := q.a61
  let := q.a62
  let := q.product.aFT
  let := q.product.a0Z
  let := q.product.a4F
  let := q.product.aUV
  let := q.product.aZ7
  let := q.bAN
  let := q.bF1
  let := q.bTy
  let : Qh (q.product.surface × ℝ) := borel _
  let : Qi (q.product.surface × ℝ) := ⟨rfl⟩
  let : Qh q.aQD := borel _
  let : Qi q.aQD := ⟨rfl⟩
  let : T3Space q.product.surface := q.product.aEC.toHomeomorph.isEmbedding.t3Space
  obtain ⟨e, he⟩ := q.f0z
  let : T3Space q.aQD := e.toHomeomorph.t3Space
  obtain ⟨z, hz⟩ := q.eR3 (e p)
  have hvol := q.yyF z
  rw [q.product.jZE z, hz] at hvol
  have h := RiemannianMetric.fEX
    (G.flow.metric (-1)) (q.cgZ (-1)) e
    (he (-1) (by norm_num)) p (1 / 4)
  exact hvol.trans_eq h.symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bfX
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qo M]
local instance (x : M) : FiniteDimensional ℝ (Qb (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
theorem yzu
    {d : ℕ} (H : b2k.{u} d)
    (K : oz 3 M)
    (abH : ∀ t < 0, ∀ x, ∀ v w : Qb (𝓡 3) x,
      (K.flow.connection t).e4 x v w =
        ((K.flow.connection t).aF x / 3) * (K.flow.metric t).inner x v w) :
    ∀ x, ∀ v w : Qb (𝓡 3) x,
      (K.flow.connection 0).e4 x v w =
        ((K.flow.connection 0).aF x / 3) * (K.flow.metric 0).inner x v w := by
  intro x v w
  have hR : Qj (fun t => (K.flow.connection t).aF x) (Iic 0) :=
    ((H.azp 3 M (Iic 0) K.flow).comp
      (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun t ht => ⟨ht, mem_univ x⟩)).continuousOn
  have m5 : Qj (fun t => (K.flow.connection t).e4 x v w) (Iic 0) :=
    fun t ht => (H.e4_evolution 3 M (Iic 0) K.flow t ht x v w).continuousWithinAt
  have hg : Qj (fun t => (K.flow.metric t).inner x v w) (Iic 0) :=
    fun t ht => (K.flow.equation t ht x v w).continuousWithinAt
  have heq : EqOn (fun t => (K.flow.connection t).e4 x v w)
      (fun t => ((K.flow.connection t).aF x / 3) *
        (K.flow.metric t).inner x v w) (Iio 0) := fun t ht => abH t ht x v w
  exact heq.of_subset_closure m5 ((hR.div_const 3).mul hg) Iio_subset_Iic_self
    (by rw [closure_Iio]) (by simp)
theorem p3k [CompactSpace M]
    {d : ℕ} (H : b2k.{u} d)
    (K : oz 3 M)
    (aBW : ∀ c : ℝ, 1 < c → ∀ t : ℝ, t < 0 → ∃ a : ℝ, a < t ∧
      (letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
        ⟨(K.flow.metric a).toRiemannianMetric⟩
      ∀ x : M, (K.flow.connection a).a4s
        (H.acO 3 M (K.flow.metric a) (K.flow.connection a)) x ∈
          a1Q c)) :
    aWx K := by
  let aDO (s : ℝ) := H.acO 3 M (K.flow.metric s) (K.flow.connection s)
  have abH (t : ℝ) (ht : t < 0) :
      ∀ x, ∀ v w : TangentSpace (𝓡 3) x,
        (K.flow.connection t).e4 x v w =
          ((K.flow.connection t).aF x / 3) * (K.flow.metric t).inner x v w := by
    apply (K.flow.connection t).pdR (aDO t)
    intro c hc x
    obtain ⟨a, hat, ha⟩ := aBW c hc t ht
    have ha0 := hat.trans ht
    let F := Poincare.Geometry.bY.ad8.asr K.flow
      (show Ico a 0 ⊆ Iic 0 from fun _ hs => hs.2.le)
      ordConnected_Ico
      (show (Ico a 0).Nontrivial from
        ⟨a, ⟨le_rfl, ha0⟩, a / 2, ⟨by linarith, by linarith⟩, by linarith⟩)
    exact lEU F aDO
      (H.azp 3 M (Ico a 0) F)
      (fun s hs => H.bSP 3 M (Ico a 0) F s hs)
      hc.le ha ⟨hat.le, ht⟩ x
  have hzero := yzu H K abH
  intro t ht
  apply (K.flow.connection t).pdS (aDO t)
    (K.au2 t ht) (K.a6N t ht)
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact abH t hlt
  · exact hzero
end PoincareMT.bfX
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def f0x (D : aO g)
    (f : aZ → M) (p : aZ) : ℝ :=
  auC.ak7
    (q6.jh1 (n := 2) f D.v9) p (fun i => Fin.elim0 i)
theorem p2T (D : aO g)
    (hD : D.adt) (f : aZ → M)
    (hf : Qg (𝓡 2) (𝓡 n) ∞ f) :
    Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f0x D f) := by
  have hp := q6.sOL hD.2.1 hf
  have h := (hp.ak7 (g := auC)).2 Set.univ isOpen_univ
    (fun i _ => Fin.elim0 i) (fun i => Fin.elim0 i)
  change ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p => ∑ i, D.e4 (f p)
    (mfderiv (𝓡 2) (𝓡 n) f p (auC.orthonormalBasis p i))
    (mfderiv (𝓡 2) (𝓡 n) f p (auC.orthonormalBasis p i)))
  simpa [contMDiffOn_univ, RiemannianMetric.ak7,
    q6.jh1, aO.v9] using h
theorem k2J (D : aO g)
    (hD : D.adt) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ D.aF := by
  change ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
    (fun x => ∑ i, D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x i))
  have h := (hD.2.1.ak7 (g := g)).2 Set.univ isOpen_univ
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  simpa [contMDiffOn_univ, RiemannianMetric.ak7, aO.aF,
    aO.v9] using h
noncomputable def dea (D : aO g)
    (f : aZ → M) (p : aZ) : ℝ :=
  f0x D f p -
    (D.aF (f p) / 2) * bpe g f p
theorem p2O (D : aO g)
    (hD : D.adt) (f : aZ → M)
    (hf : Qg (𝓡 2) (𝓡 n) ∞ f) (hc : bEF g f) :
    Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ (dea D f) :=
  (p2T D hD f hf).sub
    (((k2J D hD).comp hf).div_const 2 |>.mul
      (fpf g f hf hc))
theorem p2P (D : aO g)
    (hD : D.adt) (f : aZ → M)
    (hf : Qg (𝓡 2) (𝓡 n) ∞ f) (hc : bEF g f) :
    Integrable (dea D f) auC.e6 :=
  (p2O D hD f hf hc).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
end PoincareMT
end
section
open scoped ContDiff BigOperators
namespace PoincareMT
theorem yxP :
    ContDiff ℝ ∞ (fun z : aW => Real.log (16 / (‖z‖ ^ 2 + 4) ^ 2)) := by
  apply ContDiff.log
  · exact contDiff_const.div (((contDiff_norm_sq ℝ).add contDiff_const).pow 2)
      (by intro z; positivity)
  · intro z
    positivity
theorem yxQ (z : aW) :
    (∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ
      (fun x : aW => Real.log (16 / (‖x‖ ^ 2 + 4) ^ 2)) y
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) z
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      -2 * (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
  let q : aW → ℝ := fun x => Real.log (‖x‖ ^ 2 + 4)
  have hq : ContDiff ℝ ∞ q :=
    ((contDiff_norm_sq ℝ).add contDiff_const).log (by intro x; positivity)
  have heq : (fun x : aW => Real.log (16 / (‖x‖ ^ 2 + 4) ^ 2)) =
      (fun x => Real.log 16 - 2 * q x) := by
    funext x
    rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]
    rfl
  have fO (x v : aW) :
      fderiv ℝ (fun x : aW => Real.log (16 / (‖x‖ ^ 2 + 4) ^ 2)) x v =
      -2 * fderiv ℝ q x v := by
    rw [heq, fderiv_const_sub, fderiv_const_mul (hq.differentiable (by simp) x)]
    simp only [neg_apply, smul_apply, smul_eq_mul]
    ring
  have kJ (v : aW) :
      fderiv ℝ (fun y => fderiv ℝ
        (fun x : aW => Real.log (16 / (‖x‖ ^ 2 + 4) ^ 2)) y v) z v =
      -2 * (2 * ‖v‖ ^ 2 / (‖z‖ ^ 2 + 4) -
        4 * (inner ℝ z v) ^ 2 / (‖z‖ ^ 2 + 4) ^ 2) := by
    simp_rw [fO]
    have hd : Qu ℝ (fun y => fderiv ℝ q y v) z :=
      ((hq.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
        (by simp)
    rw [fderiv_const_mul hd]
    simp only [smul_apply, smul_eq_mul]
    rw [q6.sP3 4 (by norm_num)]
  rw [Fin.sum_univ_two, kJ, kJ]
  simp only [OrthonormalBasis.norm_eq_one, one_pow]
  have hs : (inner ℝ z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ^ 2 +
      (inner ℝ z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ^ 2 = ‖z‖ ^ 2 := by
    simpa only [Fin.sum_univ_two, real_inner_comm] using
      (EuclideanSpace.basisFun (Fin 2) ℝ).sum_sq_inner_right z
  have hden : ‖z‖ ^ 2 + 4 ≠ 0 := by positivity
  field_simp
  nlinarith
end PoincareMT
end
section
open Set Filter
open scoped ContDiff Topology
theorem yNr
    {ι A E V : Type*} [Ql E] [Qx ℝ E]
    [Ql V] [InnerProductSpace ℝ V]
    {l : Filter ι} {n : ℕ} (b : Je (Fin n) ℝ V)
    {f : ι → A → E → V →L[ℝ] V →L[ℝ] ℝ}
    {g : A → E → V →L[ℝ] V →L[ℝ] ℝ} {K : Set (A × E)} (m : ℕ)
    (hf : ∀ᶠ k in l, ∀ p ∈ K, Qr ℝ ∞ (f k p.1) p.2)
    (hg : ∀ p ∈ K, Qr ℝ ∞ (g p.1) p.2)
    (nQ : ∀ i j : Fin n, Ja
      (fun k p => iteratedFDeriv ℝ m (fun y => f k p.1 y (b i) (b j)) p.2)
      (fun p => iteratedFDeriv ℝ m (fun y => g p.1 y (b i) (b j)) p.2) l K) :
    Ja
      (fun k p => iteratedFDeriv ℝ m (f k p.1) p.2)
      (fun p => iteratedFDeriv ℝ m (g p.1) p.2) l K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro delta hdelta
  let d : ℝ := 2 * ((n : ℝ) * n + 1)
  have hd : 0 < d := by dsimp only [d]; positivity
  have bgT : 0 < delta / d := div_pos hdelta hd
  have hall := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
    Metric.tendstoUniformlyOn_iff.mp (nQ i j) (delta / d) bgT
  filter_upwards [hf, hall] with k hk hkj p hp
  have hm : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hdiff := (hg p hp).sub (hk p hp)
  have hbound : ‖iteratedFDeriv ℝ m (g p.1 - f k p.1) p.2‖ ≤
      (n : ℝ) * n * (delta / d) := by
    apply PoincareMT.aaI.es5
      b hdiff m
    intro i j
    have hgi : Qr ℝ ∞ (fun y => g p.1 y (b i) (b j)) p.2 :=
      ((hg p hp).clm_apply contDiffAt_const).clm_apply contDiffAt_const
    have hfi : Qr ℝ ∞ (fun y => f k p.1 y (b i) (b j)) p.2 :=
      ((hk p hp).clm_apply contDiffAt_const).clm_apply contDiffAt_const
    change ‖iteratedFDeriv ℝ m
      ((fun y => g p.1 y (b i) (b j)) - (fun y => f k p.1 y (b i) (b j))) p.2‖ ≤ _
    rw [iteratedFDeriv_sub_apply (hgi.of_le hm) (hfi.of_le hm)]
    simpa only [dist_eq_norm] using (hkj i j p hp).le
  rw [dist_eq_norm, ← iteratedFDeriv_sub_apply ((hg p hp).of_le hm)
    ((hk p hp).of_le hm)]
  apply hbound.trans_lt
  rw [← mul_div_assoc, div_lt_iff₀ hd]
  dsimp only [d]
  nlinarith [sq_nonneg (n : ℝ)]
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
theorem yLx
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    (q : G.f9.carrier) {t : ℝ} (ht : t ∈ Ioo a b)
    {x : Qa ℝ (Fin n)} (hx : x ∈ (extChartAt (𝓡 n) q).target) :
    Tendsto
      (fun k => ((S.flow (G.subsequence k)).flow.metric t).c7
        ((fun y => ((G.embedding k).toFun (0, y)).2) ∘
          (extChartAt (𝓡 n) q).symm) x)
      atTop (𝓝 ((G.m4.flow.metric t).c7
        (extChartAt (𝓡 n) q).symm x)) := by
  classical
  let c := extChartAt (𝓡 n) q
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let ψ (k : ℕ) : G.f9.carrier → (S.carrier (G.subsequence k)).carrier :=
    fun y => ((G.embedding k).toFun (0, y)).2
  let A (k : ℕ) :=
    ((S.flow (G.subsequence k)).flow.metric t).c7 (ψ k ∘ c.symm) x
  let B := (G.m4.flow.metric t).c7 c.symm x
  let f (k : ℕ) (i j : Fin n) := G.f9.ahT q
    (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)) i j (t, x)
  obtain ⟨N, hN⟩ := G.aoZ (isCompact_singleton (x := c.symm x))
  have dbG (i j : Fin n) : Tendsto (fun k => A k (e i) (e j)) atTop
      (𝓝 (B (e i) (e j))) := by
    have href : G.f9.ahT q
        (fun s y v w => G.f9.aGK (G.m4.w9 s) y v w)
        i j (t, x) = B (e i) (e j) := rfl
    have hscalar : Tendsto (fun k => f k i j) atTop (𝓝 (B (e i) (e j))) := by
      simpa only [iteratedFDeriv_zero_apply, href] using
        G.yMa q 0 i j (t, x) ht hx
          (0 : Fin 0 → ℝ × Qa ℝ (Fin n))
    apply hscalar.congr'
    filter_upwards [eventually_ge_atTop N] with k hk
    have agz := G.auQ hk (hN (mem_singleton _))
    let ψt : G.f9.carrier → (S.carrier (G.subsequence k)).carrier :=
      fun y => ((G.embedding k).toFun (t, y)).2
    have hmap : ψt =ᶠ[𝓝 (c.symm x)] ψ k := by
      filter_upwards [(G.ae9 k).mem_nhds agz] with y hy
      exact (G.embedding k).f0N ht hzero hy
    have hvalue : ψt (c.symm x) = ψ k (c.symm x) := hmap.self_of_nhds
    have hderiv : mfderiv (𝓡 n) (𝓡 n) ψt (c.symm x) =
        mfderiv (𝓡 n) (𝓡 n) (ψ k) (c.symm x) := hmap.mfderiv_eq
    have hψ := (G.embedding k).aVQ (G.ae9 k) hzero agz
    have hc := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx).contMDiffAt
      (extChartAt_target_mem_nhds' hx)
    have hcomp : mfderiv (𝓡 n) (𝓡 n) (ψ k ∘ c.symm) x =
        (mfderiv (𝓡 n) (𝓡 n) (ψ k) (c.symm x)).comp
          (mfderiv (𝓡 n) (𝓡 n) c.symm x) :=
      mfderiv_comp x (hψ.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
    change ((S.flow (G.subsequence k)).flow.metric t).inner (ψt (c.symm x))
        (mfderiv (𝓡 n) (𝓡 n) ψt (c.symm x) (mfderiv (𝓡 n) (𝓡 n) c.symm x (e i)))
        (mfderiv (𝓡 n) (𝓡 n) ψt (c.symm x) (mfderiv (𝓡 n) (𝓡 n) c.symm x (e j))) =
      ((S.flow (G.subsequence k)).flow.metric t).inner (ψ k (c.symm x))
        (mfderiv (𝓡 n) (𝓡 n) (ψ k ∘ c.symm) x (e i))
        (mfderiv (𝓡 n) (𝓡 n) (ψ k ∘ c.symm) x (e j))
    rw [hcomp, hderiv, hvalue]
    rfl
  have hsum := tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_finsetSum Finset.univ (fun j _ =>
      (dbG i j).smul_const ((innerSL ℝ (e i)).smulRight (innerSL ℝ (e j)))))
  have hA (k : ℕ) := aaI.eTD e (A k)
  have hB := aaI.eTD e B
  simpa only [← hA, ← hB] using hsum
end PoincareMT.M30
end
section
open Set Manifold
open scoped Manifold ContDiff Bundle
universe u v w
namespace PoincareMT.M30
theorem yR0
    {n : ℕ} {S : Type u} {Q : Type v} {M : Type w}
    [Qc S] [Qc Q] [Qc M]
    [Qd (Qa ℝ (Fin n)) S]
    [Qd (Qa ℝ (Fin (n + 1))) Q]
    [Qd (Qa ℝ (Fin (n + 1))) M]
    [Qe (𝓡 n) ∞ S] [Qe (𝓡 (n + 1)) ∞ Q]
    [Qe (𝓡 (n + 1)) ∞ M]
    [T3Space S] [CompactSpace S] [Nonempty S] [T3Space M] [PreconnectedSpace M]
    (gQ : RiemannianMetric (n + 1) Q) (gM : RiemannianMetric (n + 1) M)
    (D : aO gM) (hcomplete : mC gM)
    (pi : Q → M) (hpi : Qg (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ pi)
    (p91 : ∀ x, ∀ a b : Qb (𝓡 (n + 1)) x,
      gM.inner (pi x) (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) pi x a)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) pi x b) = gQ.inner x a b)
    (j : S → Q) (hj : Qg (𝓡 n) (𝓡 (n + 1)) ∞ j)
    (iDG : ∀ q, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) j q))
    (X : (x : Q) → Qb (𝓡 (n + 1)) x) (dQ : ℝ → Q → Q)
    (hs : Qg (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞
      (Function.uncurry dQ))
    (aak : ∀ x, IsMIntegralCurve (I := 𝓡 (n + 1)) (fun t => dQ t x) X)
    (h0 : ∀ x, dQ 0 x = x)
    (hact : ∀ s t x, dQ (s + t) x = dQ s (dQ t x))
    (d7 : ∀ (t : ℝ) (x : Q) (a b : Qb (𝓡 (n + 1)) x),
      gQ.inner (dQ t x) (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (dQ t) x a)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (dQ t) x b) = gQ.inner x a b)
    (adx : ∀ q, ¬ ∃ a : Qb (𝓡 n) q,
      mfderiv (𝓡 n) (𝓡 (n + 1)) j q a = X (j q)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : M, |D.aF x| ≤ B := by
  let : Qd (Qa ℝ (Fin n) × ℝ) (S × ℝ) :=
    prodChartedSpace (Qa ℝ (Fin n)) S ℝ ℝ
  let := RiemannianMetric.aAN (n := n) (M := S)
  let := RiemannianMetric.aKB (n := n) (M := S)
  let Xi : S × ℝ → Q := fun z => dQ z.2 (j z.1)
  have hXi : IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ Xi :=
    yRW hj iDG hs aak h0 hact adx
  have aaV (t : ℝ) : Qg (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (dQ t) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  let G := gQ.atF Xi hXi
  have hG : mC G :=
    yR1 gQ dQ j aaV hact d7 hXi
  let E : S × ℝ → M := pi ∘ Xi
  have hE : Qg (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ E :=
    hpi.comp hXi.contMDiff
  have yR2 (z : S × ℝ) (a b : Qb (𝓡 (n + 1)) z) :
      gM.inner (E z) (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) E z a)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) E z b) = G.inner z a b := by
    dsimp only [E, G]
    rw [RiemannianMetric.eod,
      mfderiv_comp z (hpi.mdifferentiable (by simp) (Xi z))
        (hXi.contMDiff.mdifferentiable (by simp) z)]
    exact p91 (Xi z) _ _
  have hsurj : Function.Surjective E :=
    yRM G gM hG hcomplete E hE yR2
  let DQ := gQ.abj
  have p92 (y : Q) : DQ.aF y = D.aF (pi y) :=
    DQ.av9₉₉ D isOpen_univ hpi.contMDiffOn
      (fun y _ a b => (p91 y a b).symm) (mem_univ y)
  have gLR (t : ℝ) (y : Q) :
      DQ.aF y = DQ.aF (dQ t y) :=
    DQ.av9₉₉ DQ isOpen_univ (aaV t).contMDiffOn
      (fun y _ a b => (d7 t y a b).symm) (mem_univ y)
  have hscalar (z : S × ℝ) :
      D.aF (E z) = D.aF (pi (j z.1)) :=
    (p92 (Xi z)).symm.trans ((gLR z.2 (j z.1)).symm.trans (p92 (j z.1)))
  have afe : Qt (fun q : S => |D.aF (pi (j q))|) :=
    (D.ayr.comp (hpi.continuous.comp hj.continuous)).abs
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image afe.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), ?_⟩
  intro x
  obtain ⟨z, rfl⟩ := hsurj x
  rw [hscalar]
  exact (hC ⟨z.1, mem_univ _, rfl⟩).trans (le_max_left C 1)
end PoincareMT.M30
end
section
open Set Manifold PoincareMT.bY.Splitting
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.M30
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem ySD
    {n : ℕ} {N : Type u} {M : Type v}
    [Qc N] [Qc M]
    [Qd (Qa ℝ (Fin n)) N]
    [Qd (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ N] [Qe (𝓡 n) ∞ M]
    {gN : RiemannianMetric n N} {gM : RiemannianMetric n M}
    (DN : aO gN) (DM : aO gM)
    {f : N → M} (hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f)
    (d7 : ∀ y : N, ∀ v1 v2 : Qb (𝓡 n) y,
      gN.inner y v1 v2 = gM.inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y v1) (mfderiv (𝓡 n) (𝓡 n) f y v2))
    (x : N) : at3 DN x = at3 DM (f x) := by
  let L := ((hf x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  have awc (v w : Qb (𝓡 n) x) :
      DN.e4 x v w = DM.e4 (f x) (L v) (L w) :=
    DN.bgB DM isOpen_univ hf.contMDiff.contMDiffOn
      (fun y _ v1 v2 => d7 y v1 v2) (mem_univ x) v w
  have hker : bcv DM (f x) = (bcv DN x).map L.toLinearMap := by
    ext v
    rw [Submodule.mem_map_equiv, a9b, a9b]
    constructor
    · intro hv w
      rw [awc, L.apply_symm_apply]
      exact hv _
    · intro hv w
      obtain ⟨z, rfl⟩ := L.surjective w
      have hz := hv z
      rw [awc, L.apply_symm_apply] at hz
      exact hz
  unfold at3
  rw [hker, LinearEquiv.finrank_map_eq]
end PoincareMT.M30
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
noncomputable def yTf {J : Set ℝ} (L : akC.{0} J)
    (F : uO.{u}) (origin scale : ℝ) (I : Set ℝ)
    (U : Set L.rS.carrier) (jg : 0 < scale)
    (f : ∀ s : ℝ, s ∈ I →
      L.rS.carrier → (F.slice (origin + s / scale)).carrier)
    (g : ∀ s : ℝ, s ∈ I →
      (F.slice (origin + s / scale)).carrier → L.rS.carrier)
    (hf : ∀ s hs, Qf (𝓡 3) (𝓡 3) ∞ (f s hs) U)
    (hg : ∀ s hs, Qf (𝓡 3) (𝓡 3) ∞ (g s hs) (f s hs '' U))
    (hleft : ∀ s hs, LeftInvOn (g s hs) (f s hs) U)
    (hright : ∀ s hs, LeftInvOn (f s hs) (g s hs) (f s hs '' U))
    (hemb : Topology.IsEmbedding (fun p : I × U =>
      (⟨origin + p.1.val / scale, f p.1.val p.1.property p.2.val⟩ : F.point)))
    (aJ1 : ∀ s, s ∈ I → ∀ x, x ∈ U →
      ∃ b, ∃ y : (F.box b).carrier.carrier, ∃ δ : ℝ, 0 < δ ∧
        ∀ s' hs', |s' - s| < δ →
          ∃ hb : origin + s' / scale ∈ (F.box b).interval,
            f s' hs' x = (F.box b).forward (origin + s' / scale) hb y) :
    abI F (ber.{u} L).rS origin scale I
      ((ULift.down : ULift.{u} L.rS.carrier → L.rS.carrier) ⁻¹' U) := by
  let : Qc (ULift.{u} L.rS.carrier) :=
    (ber.{u} L).carrier.topologicalSpace
  let : Qd (Qa ℝ (Fin 3)) (ULift.{u} L.rS.carrier) :=
    (ber.{u} L).carrier.chartedSpace
  let : Qe (𝓡 3) ∞ (ULift.{u} L.rS.carrier) :=
    (ber.{u} L).carrier.isManifold
  have hd : Qg (𝓡 3) (𝓡 3) ∞
      (ULift.down : ULift.{u} L.rS.carrier → L.rS.carrier) :=
    (Poincare.Manifold.bdh (𝓡 3) L.rS.carrier).contMDiff
  have hu : Qg (𝓡 3) (𝓡 3) ∞
      (ULift.up : L.rS.carrier → ULift.{u} L.rS.carrier) :=
    (Poincare.Manifold.bdh (𝓡 3) L.rS.carrier).symm.contMDiff
  refine {
    iO := jg
    forward := fun s hs x => f s hs x.down
    inverse := fun s hs y => ULift.up (g s hs y)
    aa6 := fun s hs => (hf s hs).comp hd.contMDiffOn (fun _ hx => hx)
    yF := ?_
    tA := ?_
    z7 := ?_
    embedding := ?_
    aAZ := fun s hs x hx => aJ1 s hs x.down hx }
  · intro s hs
    apply hu.comp_contMDiffOn
    apply (hg s hs).mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.down, hx, rfl⟩
  · intro s hs x hx
    change ULift.up (g s hs (f s hs x.down)) = x
    rw [hleft s hs hx]
    exact ULift.up_down x
  · intro s hs y hy
    change f s hs (g s hs y) = y
    apply hright s hs
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x.down, hx, rfl⟩
  · let hsub :
        ((ULift.down : ULift.{u} L.rS.carrier → L.rS.carrier) ⁻¹' U)
          ≃ₜ U :=
      (Homeomorph.ulift : ULift.{u} L.rS.carrier ≃ₜ L.rS.carrier).subtype
        (fun _ => Iff.rfl)
    exact hemb.comp (Topology.IsEmbedding.id.prodMap hsub.isEmbedding)
private noncomputable def iDL
    {F : uO.{u}} {C : l5.{0}}
    {origin scale : ℝ} {I : Set ℝ}
    (f : ∀ s : ℝ, s ∈ I → C.carrier → (F.slice (origin + s / scale)).carrier)
    (s : ℝ) (x : C.carrier) (v w : Qb (𝓡 3) x) : ℝ := by
  classical
  exact if hs : s ∈ I then
    scale * (F.metric (origin + s / scale)).inner (f s hs x)
      (mfderiv (𝓡 3) (𝓡 3) (f s hs) x v)
      (mfderiv (𝓡 3) (𝓡 3) (f s hs) x w)
  else 0
private theorem qak {J : Set ℝ} (L : akC.{0} J)
    {F : uO.{u}} {origin scale : ℝ} {I : Set ℝ}
    {U : Set L.rS.carrier} (hU : IsOpen U)
    (f : ∀ s : ℝ, s ∈ I →
      L.rS.carrier → (F.slice (origin + s / scale)).carrier)
    (hf : ∀ s hs, Qf (𝓡 3) (𝓡 3) ∞ (f s hs) U)
    (e : abI F (ber.{u} L).rS origin scale I
      ((ULift.down : ULift.{u} L.rS.carrier → L.rS.carrier) ⁻¹' U))
    (yI : ∀ s hs x, e.forward s hs x = f s hs x.down)
    (q : L.rS.carrier) (a b : Fin 3)
    (p : ℝ × Qa ℝ (Fin 3))
    (hp : p ∈ I ×ˢ (extChartAt (𝓡 3) q).target)
    (hx : (extChartAt (𝓡 3) q).symm p.2 ∈ U) :
    azQ e (ULift.up q) a b p =
      L.carrier.ahT q (iDL f) a b p := by
  let : Qc (ULift.{u} L.rS.carrier) :=
    (ber.{u} L).carrier.topologicalSpace
  let : Qd (Qa ℝ (Fin 3)) (ULift.{u} L.rS.carrier) :=
    (ber.{u} L).carrier.chartedSpace
  let : Qe (𝓡 3) ∞ (ULift.{u} L.rS.carrier) :=
    (ber.{u} L).carrier.isManifold
  let y := (extChartAt (𝓡 3) (ULift.up.{u} q)).symm p.2
  have hy : y.down ∈ U := by
    change (extChartAt (𝓡 3) q).symm p.2 ∈ U
    exact hx
  have hd : MDifferentiable (𝓡 3) (𝓡 3)
      (ULift.down : ULift.{u} L.rS.carrier → L.rS.carrier) :=
    (Poincare.Manifold.bdh (𝓡 3) L.rS.carrier).contMDiff.mdifferentiable
      (by simp)
  have hf' := ((hf p.1 hp.1).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hfun : e.forward p.1 hp.1 =
      f p.1 hp.1 ∘ (ULift.down : ULift.{u} L.rS.carrier → L.rS.carrier) :=
    funext (yI p.1 hp.1)
  have hderiv : mfderiv (𝓡 3) (𝓡 3) (e.forward p.1 hp.1) y =
      (mfderiv (𝓡 3) (𝓡 3) (f p.1 hp.1) y.down).comp
        (mfderiv (𝓡 3) (𝓡 3)
          (ULift.down : ULift.{u} L.rS.carrier → L.rS.carrier) y) := by
    rw [hfun]
    exact mfderiv_comp y hf' (hd y)
  have hcoef := qal.{u} L.carrier q
    (iDL f) I a b hp
  apply Eq.trans ?_ hcoef
  dsimp only [azQ]
  rw [dif_pos hp.1]
  dsimp only [abI.abL, d5.ahT]
  rw [iDL, dif_pos hp.1, hderiv, yI]
  rfl
theorem yTg
    {J : Set ℝ} (L : akC.{0} J)
    {F : uO.{u}} {origin scale : ℝ} {I : Set ℝ}
    {U : Set L.rS.carrier} (hU : IsOpen U)
    (f : ∀ s : ℝ, s ∈ I →
      L.rS.carrier → (F.slice (origin + s / scale)).carrier)
    (hf : ∀ s hs, ContMDiffOn (𝓡 3) (𝓡 3) ∞ (f s hs) U)
    (e : abI F (ber.{u} L).rS origin scale I
      ((ULift.down : ULift.{u} L.rS.carrier → L.rS.carrier) ⁻¹' U))
    (yI : ∀ s hs x, e.forward s hs x = f s hs x.down)
    (q : L.rS.carrier) (a b : Fin 3) (r : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ I ×ˢ (extChartAt (𝓡 3) q).target)
    (hx : (extChartAt (𝓡 3) q).symm p.2 ∈ U) :
    letI : TopologicalSpace (ULift.{u} L.rS.carrier) :=
      (ber.{u} L).carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (ULift.{u} L.rS.carrier) :=
      (ber.{u} L).carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ (ULift.{u} L.rS.carrier) :=
      (ber.{u} L).carrier.isManifold
    letI : DecidablePred (fun s : ℝ => s ∈ I) := Classical.decPred _
    iteratedFDerivWithin ℝ r (azQ e (ULift.up q) a b)
        (I ×ˢ (extChartAt (𝓡 3) (ULift.up.{u} q)).target) p =
      iteratedFDerivWithin ℝ r
        (L.carrier.ahT q
          (fun s x v w => if hs : s ∈ I then
            scale * (F.metric (origin + s / scale)).inner (f s hs x)
              (mfderiv (𝓡 3) (𝓡 3) (f s hs) x v)
              (mfderiv (𝓡 3) (𝓡 3) (f s hs) x w)
            else 0) a b)
        (I ×ˢ (extChartAt (𝓡 3) q).target) p := by
  let : TopologicalSpace (ULift.{u} L.rS.carrier) :=
    (ber.{u} L).carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (ULift.{u} L.rS.carrier) :=
    (ber.{u} L).carrier.chartedSpace
  let : IsManifold (𝓡 3) ∞ (ULift.{u} L.rS.carrier) :=
    (ber.{u} L).carrier.isManifold
  have htarget : (extChartAt (𝓡 3) (ULift.up.{u} q)).target =
      (extChartAt (𝓡 3) q).target := by
    ext y
    have h := Set.ext_iff.mp (iDt.{u} L q) (0, y)
    simpa only [aXr, mem_prod, L.zero_mem, true_and] using h
  rw [htarget]
  change iteratedFDerivWithin ℝ r (azQ e (ULift.up q) a b)
      (I ×ˢ (extChartAt (𝓡 3) q).target) p =
    iteratedFDerivWithin ℝ r
      (L.carrier.ahT q (iDL f) a b)
      (I ×ˢ (extChartAt (𝓡 3) q).target) p
  have hc := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hp.2).contMDiffAt
    (extChartAt_target_mem_nhds' hp.2)
  have agz : ∀ᶠ z : ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝 p,
      (extChartAt (𝓡 3) q).symm z.2 ∈ U :=
    (hc.continuousAt.comp continuousAt_snd).preimage_mem_nhds (hU.mem_nhds hx)
  have heq : azQ e (ULift.up q) a b
      =ᶠ[𝓝[I ×ˢ (extChartAt (𝓡 3) q).target] p]
        L.carrier.ahT q (iDL f) a b := by
    filter_upwards [agz.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hDz
    exact qak L hU f hf e yI q a b z hDz hz
  exact heq.iteratedFDerivWithin_eq
    (qak L hU f hf e yI q a b p hp hx) r
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [T3Space M] [Qo M]
theorem wdj
    (g : RiemannianMetric 3 M) (D : aO g)
    (hcomplete : mC g)
    (aeV : aC7 g D) (p : M) :
    au4 g Set.univ * Real.sqrt (D.aF p) ≤ 10 := by
  obtain ⟨c, hc, hsec⟩ := aeV
  have m5 (x : M) (v : Qb (𝓡 3) x) :
      2 * c * g.inner x v v ≤ D.e4 x v v := by
    rw [D.eHF x c
      (D.cOk x c (hsec x))]
    norm_num
  have hscalar : D.aF p = 6 * c := by
    rw [D.e9d p c
      (D.cOk p c (hsec p))]
    norm_num
  have hs : 0 < Real.sqrt (D.aF p) :=
    Real.sqrt_pos.mpr (by rw [hscalar]; positivity)
  have hsq : (Real.sqrt (D.aF p)) ^ 2 = 6 * c := by
    rw [Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mp hs)), hscalar]
  have hdist (x y : M) :
      (g.edist x y).toReal ≤ 10 / Real.sqrt (D.aF p) := by
    apply (le_div_iff₀ hs).mpr
    have wgr := g.oaq D hcomplete m5 x y
    norm_num at wgr
    have hprod : ((g.edist x y).toReal * Real.sqrt (D.aF p)) ^ 2 ≤ 90 := by
      rw [mul_pow, hsq]
      nlinarith
    nlinarith [sq_nonneg ((g.edist x y).toReal * Real.sqrt (D.aF p) - 10)]
  apply (le_div_iff₀ hs).mp
  apply csSup_le
  · exact ⟨(g.edist p p).toReal, ⟨(⟨p, Set.mem_univ p⟩,
      ⟨p, Set.mem_univ p⟩), rfl⟩⟩
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    exact hdist x y
end PoincareMT
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.adY
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qc M] [Qd E₃ M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem wfV
    (N : d9 g) (cQ : N.epsilon < 1 / 200)
    (z : e8) (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : E₃) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      (aZW N).aiY (aku N z.1 z.2)
        0 v v := by
  rw [peL N z.1 z.2
    (bmU N hz)]
  simp only [add_apply]
  let F := aVP (fun z v w => byE N z v w) z.1 z.2 0
  have hb : ‖F‖ ≤ 18 * N.epsilon :=
    (in8 N.epsilon_pos N.aj0.close
      N.fkh z hz).1
  have he : |F v v| ≤ (18 * N.epsilon) * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖F‖ * ‖v‖ * ‖v‖ := F.le_opNorm₂ v v
      _ ≤ (18 * N.epsilon) * ‖v‖ ^ 2 := by
        simpa only [pow_two, mul_assoc] using
          mul_le_mul_of_nonneg_right hb (mul_nonneg (norm_nonneg v) (norm_nonneg v))
  have jG := fTf v
  have hnonneg : 0 ≤ (1 / 2 - 18 * N.epsilon) * ‖v‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have he' := (abs_le.mp he).1
  change (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ asv 0 v v + F v v
  nlinarith
def gDn (N : d9 g) (q : M) (z : e8) :
    Set E₃ :=
  aL0 N z.2 ∩
    aku N z.1 z.2 ⁻¹' (extChartAt (𝓡 3) q).source
def eav (N : d9 g) (q : M) (z : e8) :
    E₃ → E₃ :=
  extChartAt (𝓡 3) q ∘ aku N z.1 z.2
theorem lFn
    (N : d9 g) (q : M) (z : e8) :
    IsOpen (gDn N q z) := by
  apply ContinuousOn.isOpen_inter_preimage
    (fun p hp => (a9g N z.1 z.2 hp).continuousAt.continuousWithinAt)
    (bjo N z.2)
  simpa only [extChartAt_source] using (chartAt E₃ q).open_source
theorem wfW
    (N : d9 g) (q : M) (z : e8)
    (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hq : N.cO z ∈ (extChartAt (𝓡 3) q).source) :
    0 ∈ gDn N q z := by
  refine ⟨bmU N hz, ?_⟩
  simpa only [mem_preimage, cJg] using hq
@[simp] theorem wfX
    (N : d9 g) (q : M) (z : e8) :
    eav N q z 0 = extChartAt (𝓡 3) q (N.cO z) := by
  simp only [eav, Function.comp_apply, cJg]
theorem peO
    (N : d9 g) (q : M) (z : e8)
    {p : E₃} (hp : p ∈ gDn N q z) :
    Qr ℝ ∞ (eav N q z) p := by
  apply contMDiffAt_iff_contDiffAt.mp
  exact (contMDiffAt_extChartAt' (by simpa only [extChartAt_source, mem_preimage]
    using hp.2)).comp p
    (a9g N z.1 z.2 hp.1)
theorem wfY
    (N : d9 g) (q : M) (z : e8)
    {p : E₃} (hp : p ∈ gDn N q z) :
    eav N q z p ∈ (extChartAt (𝓡 3) q).target :=
  (extChartAt (𝓡 3) q).map_source hp.2
theorem wfZ
    (N : d9 g) (q : M) (z : e8)
    {p : E₃} (hp : p ∈ gDn N q z) (v w : E₃) :
    (aZW N).aiY
        (aku N z.1 z.2) p v w =
      (aZW N).aiY (extChartAt (𝓡 3) q).symm
        (eav N q z p)
        (fderiv ℝ (eav N q z) p v)
        (fderiv ℝ (eav N q z) p w) := by
  have ht := wfY N q z hp
  have hi := (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds ht)
  have heq : (extChartAt (𝓡 3) q).symm ∘ eav N q z
      =ᶠ[𝓝 p] aku N z.1 z.2 := by
    filter_upwards [(lFn N q z).mem_nhds hp] with y hy
    exact (extChartAt (𝓡 3) q).left_inv hy.2
  exact (congrArg (fun B : E₃ →L[ℝ] E₃ →L[ℝ] ℝ => B v w)
    ((aZW N).d37
      (hi.mdifferentiableAt (by simp))
      ((peO N q z hp).differentiableAt (by simp))
      heq)).symm
theorem lFl
    (N : d9 g) (cQ : N.epsilon < 1 / 200) (q : M)
    {K : Set M} (hK : Qn K) (hKq : K ⊆ (extChartAt (𝓡 3) q).source)
    (r : ℕ) (hr : 1 ≤ r) (horder : r ≤ ⌊N.epsilon⁻¹⌋₊) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ z : e8, z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
        N.cO z ∈ K →
        ∀ j : ℕ, j ≤ r + 1 →
          ‖iteratedFDeriv ℝ j (eav N q z) 0‖ ≤ C := by
  let c := extChartAt (𝓡 3) q
  let gN := aZW N
  let T : Set E₃ := c '' K
  have hT : Qn T :=
    hK.image_of_continuousOn ((continuousOn_extChartAt q).mono hKq)
  have hTq : T ⊆ c.target := by
    rintro y ⟨p, hp, rfl⟩
    exact c.map_source (hKq hp)
  let B₀ := gN.aiY c.symm
  have hBs (y : E₃) (hy : y ∈ c.target) : Qr ℝ ∞ B₀ y :=
    gN.b4O
      ((contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hy))
  have am1 (y : E₃) (hy : y ∈ T) (v : E₃) (hv : v ≠ 0) : 0 < B₀ y v v := by
    change 0 < gN.inner (c.symm y) (mfderiv (𝓡 3) (𝓡 3) c.symm y v)
      (mfderiv (𝓡 3) (𝓡 3) c.symm y v)
    apply gN.pos
    intro hz
    apply hv
    apply (gN.aDh q (hTq hy)).injective
    ext w
    change gN.inner (c.symm y) (mfderiv (𝓡 3) (𝓡 3) c.symm y v)
      (mfderiv (𝓡 3) (𝓡 3) c.symm y w) =
      gN.inner (c.symm y) (mfderiv (𝓡 3) (𝓡 3) c.symm y 0)
        (mfderiv (𝓡 3) (𝓡 3) c.symm y w)
    simp only [hz, map_zero]
  obtain ⟨b, hb, daA⟩ := bVW hT
    (fun y hy => (hBs y (hTq hy)).continuousAt.continuousWithinAt) am1
  obtain ⟨CB, _, hCB⟩ := eSA hT
    (fun y hy => hBs y (hTq hy)) r
  obtain ⟨CA, _, hCA⟩ := peM.{u} r
  obtain ⟨C₀, hC₀⟩ := hT.exists_bound_of_continuousOn continuousOn_id
  let Z := {z : e8 //
    z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧ N.cO z ∈ K}
  let f := fun z : Z => eav N q z
  let A := fun z : Z => gN.aiY (aku N z.1.1 z.1.2)
  let B := fun _z : Z => B₀
  have hmem (z : Z) : 0 ∈ gDn N q z :=
    wfW N q z z.2.1 (hKq z.2.2)
  have hmap (z : Z) : f z 0 ∈ T := by
    change eav N q z 0 ∈ T
    rw [wfX]
    exact mem_image_of_mem c z.2.2
  have hf (z : Z) : ∀ᶠ y in 𝓝 (0 : E₃), Qr ℝ ∞ (f z) y := by
    filter_upwards [(lFn N q z).mem_nhds (hmem z)] with y hy
    exact peO N q z hy
  have hA (z : Z) : ∀ᶠ y in 𝓝 (0 : E₃), Qr ℝ ∞ (A z) y := by
    filter_upwards [(bjo N z.1.2).mem_nhds
      (bmU N z.2.1)] with y hy
    exact gN.b4O (a9g N z.1.1 z.1.2 hy)
  have hB (z : Z) : ∀ᶠ y in 𝓝 (f z 0), Qr ℝ ∞ (B z) y := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds
      (hTq (hmap z))] with y hy
    exact hBs y hy
  have hsymm (z : Z) : ∀ᶠ y in 𝓝 (f z 0), ∀ v w, B z y v w = B z y w v :=
    Eventually.of_forall fun y v w => gN.symm (c.symm y) _ _
  have d7 (z : Z) : ∀ᶠ y in 𝓝 (0 : E₃), ∀ v w,
      A z y v w = B z (f z y) (fderiv ℝ (f z) y v) (fderiv ℝ (f z) y w) := by
    filter_upwards [(lFn N q z).mem_nhds (hmem z)] with y hy
    exact wfZ N q z hy
  obtain ⟨C, hC, hbound⟩ := aF4.wf0
    (A := A) (B := B) (f := f) (fun _z : Z => (0 : E₃)) hf hA hB r hr
    ⟨CA, fun z j hj => hCA N j hj (hj.trans horder) z z.2.1⟩
    ⟨CB, fun z j hj => hCB j hj (f z 0) (hmap z)⟩
    (by norm_num : (0 : ℝ) < 1 / 2) hb
    (fun z v => wfV N cQ z z.2.1 v)
    (fun z v => daA (f z 0) (hmap z) v)
    ⟨C₀, fun z => hC₀ (f z 0) (hmap z)⟩ hsymm d7
  exact ⟨C, hC, fun z hz hKz j hj => hbound ⟨z, hz, hKz⟩ j hj⟩
end PoincareMT.adY
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology Pointwise
universe u
namespace PoincareMT.aFS
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qo M]
  {K : oz 3 M} {p : M} {b C : ℝ}
private theorem o9V (A : aFS K p b) :
    ame (K.flow.metric b) (A.target.flow.metric 0)
      (Diffeomorph.refl (𝓡 3) M ∞) A.scale := by
  intro x v w
  simpa [Diffeomorph.coe_refl, mfderiv_id] using A.ahN 0 x v w
theorem jJP (A : aFS K p b) (X : Set M) :
    au4 (A.target.flow.metric 0) X =
      Real.sqrt A.scale * au4 (K.flow.metric b) X := by
  have hdist (x y : M) : ((A.target.flow.metric 0).edist x y).toReal =
      Real.sqrt A.scale * ((K.flow.metric b).edist x y).toReal := by
    have h := Homothety.b0d (K.flow.metric b) (A.target.flow.metric 0)
      (Diffeomorph.refl (𝓡 3) M ∞) A.scale A.iO A.o9V x y
    change (A.target.flow.metric 0).edist x y = _ at h
    rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  simp only [au4, hdist]
  simpa only [Set.smul_set_range, smul_eq_mul] using
    Real.sSup_smul_of_nonneg (Real.sqrt_nonneg A.scale)
      (Set.range (fun q : X × X => ((K.flow.metric b).edist q.1 q.2).toReal))
theorem o9W (A : aFS K p b) :
    fjK (A.target.flow.metric 0) (A.target.flow.connection 0) =
      A.scale⁻¹ * fjK (K.flow.metric b) (K.flow.connection b) := by
  have heq : (A.target.flow.connection 0).aF =
      fun x => A.scale⁻¹ * (K.flow.connection b).aF x := by
    funext x
    have h := A.scalar_eq 0 le_rfl x
    rw [zero_div, add_zero] at h
    simpa only [div_eq_mul_inv, mul_comm] using h
  simp only [fjK, heq]
  simpa only [Set.smul_set_range, smul_eq_mul, mul_comm] using
    Real.sSup_smul_of_nonneg (inv_nonneg.mpr A.iO.le)
      (Set.range (K.flow.connection b).aF)
theorem dS4 (A : aFS K p b)
    (x : M) (v w : Qb (𝓡 3) x) :
    (A.target.flow.metric 0).inner x
        ((Real.sqrt A.scale)⁻¹ • v) ((Real.sqrt A.scale)⁻¹ • w) =
      (K.flow.metric b).inner x v w := by
  rw [A.ahN, zero_div, add_zero]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have hs := Real.sq_sqrt A.iO.le
  field_simp [(Real.sqrt_pos.mpr A.iO).ne']
  rw [hs]
theorem jJQ (A : aFS K p b)
    (x : M) (v w : Qb (𝓡 3) x) :
    (A.target.flow.connection 0).oH x
        ((Real.sqrt A.scale)⁻¹ • v) ((Real.sqrt A.scale)⁻¹ • w) =
      (K.flow.connection b).oH x v w / A.scale := by
  rw [adY.eu2 _ _ _ _
    (inv_ne_zero (Real.sqrt_pos.mpr A.iO).ne')
    (inv_ne_zero (Real.sqrt_pos.mpr A.iO).ne')]
  simpa [Diffeomorph.coe_refl, mfderiv_id] using
    Homothety.dkO (K.flow.metric b) (A.target.flow.metric 0)
      (Diffeomorph.refl (𝓡 3) M ∞) A.scale A.iO A.o9V
      (K.flow.connection b) (A.target.flow.connection 0) x v w
private theorem o9X (A : aFS K p b)
    (hb : b ≤ 0) (x : M) :
    (A.target.flow.connection 0).aF x ^ (-1 / 2 : ℝ) =
      Real.sqrt A.scale * (K.flow.connection b).aF x ^ (-1 / 2 : ℝ) := by
  have hR : 0 ≤ (K.flow.connection b).aF x := by
    unfold aO.aF aO.e4
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      (K.flow.connection b).aLF x
        (K.au2 b hb x) _ _
  rw [A.scalar_eq 0 le_rfl, zero_div, add_zero, Real.div_rpow hR A.iO.le,
    neg_div, Real.rpow_neg A.iO.le, div_inv_eq_mul, Real.sqrt_eq_rpow, mul_comm]
theorem v6g (A : aFS K p b) (hb : b ≤ 0)
    (N : d94 A.target 0 C) : d94 K b C := by
  have hs : 0 < Real.sqrt A.scale := Real.sqrt_pos.mpr A.iO
  have hsup : sSup (Set.range (fun x : M =>
      (A.target.flow.connection 0).aF x ^ (-1 / 2 : ℝ))) =
      Real.sqrt A.scale * sSup (Set.range (fun x : M =>
        (K.flow.connection b).aF x ^ (-1 / 2 : ℝ))) := by
    simp only [A.o9X hb]
    simpa only [Set.smul_set_range, smul_eq_mul] using
      Real.sSup_smul_of_nonneg hs.le (Set.range (fun x : M =>
        (K.flow.connection b).aF x ^ (-1 / 2 : ℝ)))
  have hinf : sInf (Set.range (fun x : M =>
      (A.target.flow.connection 0).aF x ^ (-1 / 2 : ℝ))) =
      Real.sqrt A.scale * sInf (Set.range (fun x : M =>
        (K.flow.connection b).aF x ^ (-1 / 2 : ℝ))) := by
    simp only [A.o9X hb]
    simpa only [Set.smul_set_range, smul_eq_mul] using
      Real.sInf_smul_of_nonneg hs.le (Set.range (fun x : M =>
        (K.flow.connection b).aF x ^ (-1 / 2 : ℝ)))
  refine { N with
    agF := hb
    positive := ?_
    c1T := ?_
    gCx := ?_
    bIJ := ?_
    bvH := ?_ }
  · intro x v w hv hw hvw
    have h := N.positive x ((Real.sqrt A.scale)⁻¹ • v) ((Real.sqrt A.scale)⁻¹ • w)
      (by simpa only [A.dS4] using hv)
      (by simpa only [A.dS4] using hw)
      (by simpa only [A.dS4] using hvw)
    rw [A.jJQ] at h
    exact (div_pos_iff_of_pos_right A.iO).mp h
  · have h := N.c1T
    rw [A.o9W] at h
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr A.iO)).mp h
  · obtain ⟨B, hB, hbound⟩ := N.gCx
    refine ⟨B, hB, ?_⟩
    intro x v w hv hw hvw
    have h := hbound x ((Real.sqrt A.scale)⁻¹ • v) ((Real.sqrt A.scale)⁻¹ • w)
      (by simpa only [A.dS4] using hv)
      (by simpa only [A.dS4] using hw)
      (by simpa only [A.dS4] using hvw)
    rw [A.jJQ, A.o9W] at h
    apply (div_le_div_iff_of_pos_right A.iO).mp
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  · have h := N.bIJ
    rw [hsup, A.jJP] at h
    apply (mul_lt_mul_iff_right₀ hs).mp
    simpa only [mul_left_comm] using h
  · have h := N.bvH
    rw [hinf, A.jJP] at h
    apply (mul_lt_mul_iff_right₀ hs).mp
    simpa only [mul_left_comm] using h
end PoincareMT.aFS
end
end
section
noncomputable section
open Set Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.d9
private theorem wkm (x y : aZ) :
    ∃ σ : ℝ → aZ, σ 0 = x ∧ σ 1 = y ∧
      Qf 𝓘(ℝ, ℝ) (𝓡 2) 1 σ (Icc (0 : ℝ) 1) ∧
      (ady 2).pathELength σ 0 1 ≤ ENNReal.ofReal (Real.pi + 1) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : aZ → Type _) :=
    ⟨(ady 2).toRiemannianMetric⟩
  have hdist : (ady 2).edist x y < ENNReal.ofReal (Real.pi + 1) := by
    rw [cGd (by norm_num : 1 ≤ 2)]
    apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
    exact (Real.arccos_le_pi _).trans_lt (by linarith)
  obtain ⟨σ, h0, h1, hσ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hdist
  exact ⟨σ, h0, h1, hσ, hlen.le⟩
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
omit [Qh M] [Qi M] [T2Space M] [T3Space M] in
theorem wkn (N : d9 g)
    {z w : e8} (hz : z ∈ N.acG) (hw : w ∈ N.acG) :
    N.fTk z w ≤
      ENNReal.ofReal (|w.2 - z.2| + Real.sqrt 2 * (Real.pi + 1)) := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  obtain ⟨σ, h0, h1, hσ, hlen⟩ := wkm z.1 w.1
  let η : ℝ → e8 := fun t => (σ t, z.2 + t * (w.2 - z.2))
  let e := aLm
  have hη := imM (z := z) (w := w) hσ
  have abf : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 (e ∘ η) (Icc (0 : ℝ) 1) :=
    (e.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp_contMDiffOn hη
  have ceR : (e ∘ η) 0 = z := by
    change (σ 0, z.2 + 0 * (w.2 - z.2)) = z
    simp [h0]
  have c13 : (e ∘ η) 1 = w := by
    change (σ 1, z.2 + 1 * (w.2 - z.2)) = w
    simp [h1]
  apply aHr.gCI abf ceR c13
  · exact image_subset_iff.mpr (lC4 hz.2 hw.2)
  · have hh := jJ5 (z := z) (w := w) hσ hlen
    rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
    simpa only [abs_sub_comm, add_comm] using hh
theorem cma (N : d9 g) {x y : M}
    (hx : x ∈ N.carrier) (hy : y ∈ N.carrier) :
    adk g N.carrier x y ≤ ENNReal.ofReal
      (N.scale * Real.sqrt (1 + N.epsilon) *
        (|(N.dD y).2 - (N.dD x).2| +
          Real.sqrt 2 * (Real.pi + 1))) := by
  have hx' := N.aa3 x hx
  have hy' := N.aa3 y hy
  have h := (N.wik hx' hy').2
  rw [N.aif hx, N.aif hy] at h
  exact (h.trans (mul_le_mul_of_nonneg_left
    (N.wkn hx' hy') zero_le)).trans_eq
      (ENNReal.ofReal_mul (mul_nonneg N.iO.le (Real.sqrt_nonneg _))).symm
end PoincareMT.d9
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
local instance centeredEllipticityProductCharts :
    Qd n6 e8 :=
  prodChartedSpace (Qa ℝ (Fin 2)) aZ ℝ ℝ
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem wkA
    (N : d9 g) {z : e8}
    (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : aiK z) :
    (1 - N.epsilon) * ada 0 z v v ≤
      N.azh z v v := by
  have h := N.bAA hz v
  have jg : 0 ≤ N.scale⁻¹ ^ 2 := sq_nonneg _
  calc
    (1 - N.epsilon) * ada 0 z v v =
        N.scale⁻¹ ^ 2 * ((1 - N.epsilon) * N.scale ^ 2 *
          ada 0 z v v) := by
      field_simp [N.iO.ne']
    _ ≤ N.scale⁻¹ ^ 2 * oP g N.cO z v v :=
      mul_le_mul_of_nonneg_left h.1 jg
    _ = N.azh z v v := rfl
omit [Qh M] [Qi M] [T2Space M] [T3Space M] in
private theorem lGg
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v w : n6) :
    N.bmK q (0, s) v w =
      N.azh (q, s)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0 v.1, v.2)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0 w.1, w.2) := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let T : n6 →L[ℝ] aiK (q, s) :=
    ((mfderiv (𝓡 2) (𝓡 2) c.symm 0).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  let P := (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
    N.cO (q, s)).comp T
  let : Ql (Qb (𝓡 3) (N.cO (q, s))) := by
    unfold TangentSpace
    infer_instance
  let : Qx ℝ (Qb (𝓡 3) (N.cO (q, s))) := by
    unfold TangentSpace
    infer_instance
  let B := N.scale⁻¹ ^ 2 • (g.inner (N.cO (q, s))).bilinearComp P P
  have hb (i j : Fin 3) :
      N.bmK q (0, s)
          (oK i) (oK j) =
        B (oK i) (oK j) := by
    have h := (N.fgQ q
      (y := (0, s)) hs i j).self_of_nhds
    have h' := h.symm
    dsimp only [vh] at h'
    erw [a9O] at h'
    exact h'
  change N.bmK q (0, s) v w = B v w
  rw [fOc v, fOc w]
  simp only [map_add, map_smul, add_apply, smul_apply, hb]
theorem ieF
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : n6) :
    (1 - N.epsilon) * ‖v‖ ^ 2 ≤
      N.bmK q (0, s) v v := by
  rw [lGg N q hs v v]
  let u : aiK (q, s) :=
    (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0 v.1, v.2)
  have h := N.wkA (z := (q, s)) hs u
  have oq : ‖v‖ ^ 2 ≤ ada 0 (q, s) u u := by
    have hinner := cOo q 0 v.1 v.1
    rw [a9O] at hinner
    change ‖v‖ ^ 2 ≤ 2 * (1 - 0) * (ady 2).inner q
      (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0 v.1)
      (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0 v.1) + v.2 * v.2
    erw [hinner]
    simpa only [ctI, sub_zero, mul_one, mul_assoc] using
      (jLB s v).1
  exact (mul_le_mul_of_nonneg_left oq
    (by linarith [N.aiJ])).trans h
end PoincareMT.d9
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
theorem lFT
    {E F : Type*} [Ql E] [Qx ℝ E]
    [Ql F] [Qx ℝ F]
    (e : E ≃L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] ℝ) {r : ℝ}
    (hB : ∀ w, (r ^ 2 / 2) * ‖w‖ ^ 2 ≤ B w w) (v : F) :
    ((2 * (max 1 ‖e.toContinuousLinearMap‖) ^ 2)⁻¹ * r ^ 2) * ‖v‖ ^ 2 ≤
      B.bilinearComp e.symm.toContinuousLinearMap e.symm.toContinuousLinearMap v v := by
  let A := max 1 ‖e.toContinuousLinearMap‖
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hv : ‖v‖ ≤ A * ‖e.symm v‖ := by
    calc
      ‖v‖ = ‖e (e.symm v)‖ := by rw [e.apply_symm_apply]
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm v‖ := e.toContinuousLinearMap.le_opNorm _
      _ ≤ A * ‖e.symm v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have dyC := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA.le (norm_nonneg _))).mpr hv
  calc
    _ ≤ ((2 * A ^ 2)⁻¹ * r ^ 2) * (A * ‖e.symm v‖) ^ 2 :=
      mul_le_mul_of_nonneg_left dyC (by positivity)
    _ = (r ^ 2 / 2) * ‖e.symm v‖ ^ 2 := by field_simp
    _ ≤ B (e.symm v) (e.symm v) := hB _
theorem RiemannianMetric.jLE
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {E F : Type*} [Ql E] [Qx ℝ E]
    [Ql F] [Qx ℝ F]
    (g : RiemannianMetric n M) {f : E → M} (T : F →L[ℝ] E) {x : F}
    (hf : Qw 𝓘(ℝ, E) (𝓡 n) f (T x)) :
    g.aiY (f ∘ T) x =
      (g.aiY f (T x)).bilinearComp T T := by
  ext v w
  simp only [RiemannianMetric.cGz,
    ContinuousLinearMap.bilinearComp_apply, Function.comp_apply]
  rw [mfderiv_comp x hf T.mdifferentiableAt, T.mfderiv_eq]
  rfl
namespace d9
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem lGh
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    {E : Type*} [Ql E] [Qx ℝ E]
    [FiniteDimensional ℝ E] (e : n6 ≃L[ℝ] E) :
    ‖fderiv ℝ (g.aiY
      (N.bym q ∘ e.symm)) (e (0, s))‖ ≤
      216 * N.epsilon * N.scale ^ 2 * ‖e.symm.toContinuousLinearMap‖ ^ 3 := by
  let T : E →L[ℝ] n6 := e.symm.toContinuousLinearMap
  let p := e (0, s)
  let B := g.aiY (N.bym q ∘ T)
  let A := fun y => (N.bmK q (T y)).bilinearComp T T
  have hp : T p = (0, s) := e.symm_apply_apply _
  have hB : Qu ℝ B p := by
    apply (g.b4O ?_).differentiableAt (by simp)
    apply (N.dBM q (y := T p) ?_).comp p T.contMDiff.contMDiffAt
    simpa only [hp] using hs
  have heq : (fun y => N.scale⁻¹ ^ 2 • B y) =ᶠ[𝓝 p] A := by
    have iJ : ∀ᶠ y in 𝓝 p, (T y).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      (continuous_snd.comp T.continuous).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by simpa only [Function.comp_apply, hp] using hs))
    filter_upwards [iJ] with y hy
    dsimp only [B, A]
    rw [g.jLE T
      ((N.dBM q hy).mdifferentiableAt (by simp))]
    ext v w
    rfl
  have hA : ‖fderiv ℝ A p‖ ≤ 216 * N.epsilon * ‖T‖ ^ 3 := by
    have hdiff : Qu ℝ (N.bmK q) (T p) := by
      rw [hp]
      exact (N.fgR q (y := (0, s)) hs).differentiableAt (by simp)
    have h := pgx T hdiff
    rw [hp] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (N.lGf q hs) (by positivity))
  have hd : N.scale⁻¹ ^ 2 • fderiv ℝ B p = fderiv ℝ A p := by
    rw [← fderiv_const_smul hB]
    exact heq.fderiv_eq
  have hnorm : N.scale⁻¹ ^ 2 * ‖fderiv ℝ B p‖ ≤ 216 * N.epsilon * ‖T‖ ^ 3 := by
    have h := congrArg norm hd
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
    exact h.le.trans hA
  change ‖fderiv ℝ B p‖ ≤ _
  calc
    _ = N.scale ^ 2 * (N.scale⁻¹ ^ 2 * ‖fderiv ℝ B p‖) := by
      field_simp [N.iO.ne']
    _ ≤ N.scale ^ 2 * (216 * N.epsilon * ‖T‖ ^ 3) :=
      mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
    _ = _ := by ring
end d9
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.d9
section d78
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qi M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem lFy
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a : Fin 4 → Fin 3) :
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
    let E := fun (b : Fin 2 → Fin 3) p =>
      abt 0 c N.azh 0 p b
    abt 0 c N.azh 2 (0, s) a =
      fderiv ℝ (fun p => fderiv ℝ (E (fun j => a j.succ.succ)) p
        (oK (a 1))) (0, s)
        (oK (a 0)) -
      ∑ i : Fin 2, ∑ d : Fin 3,
        fderiv ℝ (fun p => akc 0 c p d (a 1)
          (a i.succ.succ)) (0, s) (oK (a 0)) *
            E (Function.update (fun j => a j.succ.succ) i d) (0, s) := by
  classical
  dsimp only
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
  let E := fun (b : Fin 2 → Fin 3) p =>
    abt 0 c N.azh 0 p b
  have hE (b : Fin 2 → Fin 3) : ContDiffAt ℝ ∞ (E b) (0, s) := by
    apply ((N.esV.1 q (b 0) (b 1)).contDiffAt ?_).sub
      (a22 0 q (b 0) (b 1)).contDiffAt
    rw [bfL]
    exact (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hs⟩
  let F := fun p => fderiv ℝ (E (fun j => a j.succ.succ)) p
    (oK (a 1))
  have hF : DifferentiableAt ℝ F (0, s) :=
    (((hE _).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  let G := fun (i : Fin 2) (d : Fin 3) p =>
    akc 0 c p d (a 1) (a i.succ.succ)
  let B := fun (i : Fin 2) (d : Fin 3) =>
    E (Function.update (fun j => a j.succ.succ) i d)
  have hG (i : Fin 2) (d : Fin 3) : DifferentiableAt ℝ (G i d) (0, s) :=
    (bqS (by norm_num) q d (a 1)
      (a i.succ.succ)).differentiable (by simp) (0, s)
  have hB (i : Fin 2) (d : Fin 3) : DifferentiableAt ℝ (B i d) (0, s) :=
    (hE _).differentiableAt (by simp)
  have hsum : DifferentiableAt ℝ (fun p => ∑ i : Fin 2, ∑ d : Fin 3,
      G i d p * B i d p) (0, s) :=
    DifferentiableAt.fun_sum fun i _ =>
      DifferentiableAt.fun_sum fun d _ => (hG i d).mul (hB i d)
  have hd (i : Fin 2) (d : Fin 3) :
      fderiv ℝ (fun p => G i d p * B i d p) (0, s) =
        B i d (0, s) • fderiv ℝ (G i d) (0, s) := by
    rw [fderiv_fun_mul (hG i d) (hB i d)]
    simp only [G, c, dBL, zero_smul, zero_add]
  change fderiv ℝ (fun p => F p - ∑ i : Fin 2, ∑ d : Fin 3,
      G i d p * B i d p) (0, s) (oK (a 0)) -
      ∑ i : Fin 3, ∑ d : Fin 3,
        akc 0 c (0, s) d (a 0) (a i.succ) *
          abt 0 c N.azh 1 (0, s)
            (Function.update (fun j => a j.succ) i d) = _
  simp only [c, dBL, zero_mul, Finset.sum_const_zero,
    sub_zero]
  rw [fderiv_fun_sub hF hsum]
  simp only [sub_apply]
  congr 1
  rw [fderiv_fun_sum (u := Finset.univ)
    (A := fun (i : Fin 2) p => ∑ d : Fin 3, G i d p * B i d p)
    (fun i _ => DifferentiableAt.fun_sum fun d _ => (hG i d).mul (hB i d))]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_sum (u := Finset.univ)
    (A := fun (d : Fin 3) p => G i d p * B i d p)
    (fun d _ => (hG i d).mul (hB i d))]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro d _
  rw [hd]
  simp only [smul_apply, smul_eq_mul, G, B, E, c, mul_comm]
private theorem lm6
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (D : ℝ) (hD : 0 ≤ D)
    (hDb : ∀ b d j i : Fin 3,
      |fderiv ℝ (fun p => akc 0
        (chartAt (EuclideanSpace ℝ (Fin 2)) q) p b d j) (0, s)
        (oK i)| ≤ D) (a : Fin 4 → Fin 3) :
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
    let E := fun (b : Fin 2 → Fin 3) p =>
      abt 0 c N.azh 0 p b
    |fderiv ℝ (fun p => fderiv ℝ (E (fun j => a j.succ.succ)) p
      (oK (a 1))) (0, s)
      (oK (a 0))| ≤ (16 + 24 * D) * N.epsilon := by
  classical
  dsimp only
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
  let E := fun (b : Fin 2 → Fin 3) p =>
    abt 0 c N.azh 0 p b
  let J := fderiv ℝ (fun p => fderiv ℝ (E (fun j => a j.succ.succ)) p
    (oK (a 1))) (0, s)
    (oK (a 0))
  let R := fun (i : Fin 2) (d : Fin 3) =>
    fderiv ℝ (fun p => akc 0 c p d (a 1)
      (a i.succ.succ)) (0, s) (oK (a 0)) *
        E (Function.update (fun j => a j.succ.succ) i d) (0, s)
  have hzero (b : Fin 2 → Fin 3) : |E b (0, s)| ≤ 4 * N.epsilon := by
    simpa only [E, c, Nat.add_zero, pow_succ, pow_zero, one_mul, mul_one,
      show (2 : ℝ) * 2 = 4 by norm_num] using
      N.fTg                    q hs
        (k := 0) (Nat.zero_le _) b
  have htwo :
      |abt 0 c N.azh 2 (0, s) a| ≤
        16 * N.epsilon := by
    have h := N.fTg q hs
      N.fkh a
    norm_num only [show (2 : ℝ) ^ (2 + 2) = 16 by norm_num] at h
    exact h
  have hR (i : Fin 2) (d : Fin 3) : |R i d| ≤ D * (4 * N.epsilon) := by
    dsimp only [R]
    rw [abs_mul]
    exact mul_le_mul (hDb _ _ _ _) (hzero _) (abs_nonneg _) hD
  have hsum : |∑ i : Fin 2, ∑ d : Fin 3, R i d| ≤ 24 * D * N.epsilon := by
    calc
      _ ≤ ∑ i : Fin 2, |∑ d : Fin 3, R i d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 2, ∑ d : Fin 3, |R i d| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 2, ∑ _d : Fin 3, D * (4 * N.epsilon) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ => hR i d
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul]; ring
  have heq := N.lFy q hs a
  change abt 0 c N.azh 2 (0, s) a =
    J - ∑ i : Fin 2, ∑ d : Fin 3, R i d at heq
  have hJ : J = abt 0 c N.azh 2
      (0, s) a + ∑ i : Fin 2, ∑ d : Fin 3, R i d := by linarith
  change |J| ≤ _
  rw [hJ]
  exact (abs_add_le _ _).trans ((add_le_add htwo hsum).trans_eq (by ring))
end d78
theorem wis :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g) (q : aZ) {s : ℝ},
      s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → ∀ a : Fin 4 → Fin 3,
      let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
      let E := fun (b : Fin 2 → Fin 3) p =>
        abt 0 c N.azh 0 p b
      |fderiv ℝ (fun p => fderiv ℝ (E (fun j => a j.succ.succ)) p
        (oK (a 1))) (0, s)
        (oK (a 0))| ≤ C * N.epsilon := by
  obtain ⟨D, hD, hDb⟩ := wip
  refine ⟨16 + 24 * D, by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ g N q s hs a
  exact lm6 N q hs D hD.le (hDb q s) a
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Function
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
namespace PoincareMT
private theorem whl :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
        support φ ⊆ Icc (-(3 / 4) * ε⁻¹) ((3 / 4) * ε⁻¹) ∧
        (∀ s, |s| ≤ ε⁻¹ / 2 → φ s = 1) ∧
        ∀ s, |deriv φ s| ≤ C * ε := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hf : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contDiff
  obtain ⟨B, hB⟩ := (hf.continuous_deriv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    f.hasCompactSupport.deriv.norm
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro ε hε
  let φ : ℝ → ℝ := fun s => f (ε * s)
  refine ⟨φ, hf.comp (by fun_prop), ?_, ?_, ?_⟩
  · intro s hs
    have hsf : ε * s ∈ support (f : ℝ → ℝ) := hs
    rw [f.support_eq] at hsf
    have cQ : |ε * s| < 3 / 4 := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hsf
    rw [abs_mul, abs_of_pos hε] at cQ
    have hsa : |s| ≤ (3 / 4) * ε⁻¹ := by
      apply (le_div_iff₀ hε).mpr
      simpa only [mul_comm] using cQ.le
    exact ⟨by linarith [neg_abs_le s], (le_abs_self s).trans hsa⟩
  · intro s hs
    apply f.one_of_mem_closedBall
    change dist (ε * s) 0 ≤ 1 / 2
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hε]
    have := mul_le_mul_of_nonneg_left hs hε.le
    field_simp at this
    linarith
  · intro s
    have hd : deriv φ s = deriv (f : ℝ → ℝ) (ε * s) * ε := by
      simpa only [φ, Function.comp_def, mul_one, id_eq] using
        ((hf.differentiable (by simp) _).hasDerivAt.comp s
          ((hasDerivAt_id s).const_mul ε)).deriv
    rw [hd, abs_mul, abs_of_pos hε]
    apply mul_le_mul_of_nonneg_right _ hε.le
    exact (show |deriv (f : ℝ → ℝ) (ε * s)| ≤ B from
      hB (mem_range_self _)).trans (le_max_left _ _)
namespace d9
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem whm (N : d9 g)
    {φ : ℝ → ℝ} {a b C : ℝ}
    (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹)
    (hφ : ContDiff ℝ ∞ φ) (hs : support φ ⊆ Icc a b)
    (hC : 0 < C) (hbound : ∀ s, |deriv φ s| ≤ C)
    (x y : M) (hxy : g.edist x y ≠ ⊤) :
    |N.boK φ x - N.boK φ y| ≤
      (C / (N.scale * Real.sqrt (1 - N.epsilon))) * (g.edist x y).toReal := by
  have xg : 0 < N.scale * Real.sqrt (1 - N.epsilon) :=
    mul_pos N.iO (Real.sqrt_pos.mpr (by linarith [N.aiJ]))
  let K : ℝ≥0 := ⟨C / (N.scale * Real.sqrt (1 - N.epsilon)), (div_pos hC xg).le⟩
  have he := g.dxK
    ((N.jBQ ha hb hφ hs).of_le (by simp))
    (K := K) (div_pos hC xg)
    (N.jBR ha hb hφ hs hC.le hbound) x y
  have hfin : (K : ℝ≥0∞) * g.edist x y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hxy
  have hreal := ENNReal.toReal_mono hfin he
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, edist_dist, Real.dist_eq,
    ENNReal.toReal_ofReal (abs_nonneg _)] at hreal
  exact hreal
end d9
universe u
theorem d9.whn :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qc M]
        [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qh M] [Qi M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (N N' : d9 g),
        N.epsilon ≤ ε₀ → N'.scale ≤ 2 * N.scale →
        N'.center ∈ N.region (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2) →
        N'.lK ⊆ N.carrier := by
  obtain ⟨C, hC, aDT⟩ := whl
  refine ⟨min (1 / 200) (1 / (16 * Real.pi * C)), by positivity, min_le_left _ _, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hε jg hcenter x hx
  by_contra hout
  have hNε := N.epsilon_pos
  have hNs := N.iO
  have fko := N'.iO
  have hinv := inv_pos.mpr hNε
  obtain ⟨φ, hφ, hsupp, hone, hderiv⟩ := aDT N.epsilon hNε
  have ha : -N.epsilon⁻¹ < -(3 / 4) * N.epsilon⁻¹ := by linarith
  have hb : (3 / 4) * N.epsilon⁻¹ < N.epsilon⁻¹ := by linarith
  have hvalue : N.boK φ N'.center = 1 := by
    rw [N.es1 φ hcenter.1]
    exact hone _ (abs_le.mpr ⟨by linarith [hcenter.2.1], hcenter.2.2.le⟩)
  have hzero : N.boK φ x = 0 := N.jBS φ hout
  have hdist := N'.bR1
    N'.aay hx
  have hfinite : g.edist N'.center x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist
  have hG7 : (g.edist N'.center x).toReal ≤ (2 * Real.pi) * N'.scale := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * Real.pi) * N'.scale)] using
      ENNReal.toReal_mono                  ENNReal.ofReal_ne_top hdist
  have ahb := N.whm ha hb hφ hsupp
    (mul_pos hC hNε) hderiv N'.center x hfinite
  rw [hvalue, hzero, sub_zero, abs_one] at ahb
  have hroot : (1 / 2 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith [N.aiJ])
    nlinarith [Real.sqrt_nonneg (1 - N.epsilon), N.aiJ]
  have xg : 0 < N.scale * Real.sqrt (1 - N.epsilon) := by positivity
  have hnum : N.scale * Real.sqrt (1 - N.epsilon) ≤
      C * N.epsilon * (g.edist N'.center x).toReal := by
    have := (le_div_iff₀ xg).mp (show 1 ≤
      (C * N.epsilon * (g.edist N'.center x).toReal) /
        (N.scale * Real.sqrt (1 - N.epsilon)) by
      simpa only [div_mul_eq_mul_div] using ahb)
    simpa using this
  have cQ : N.epsilon * (16 * Real.pi * C) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (hε.trans (min_le_right _ _))
  have whp : (g.edist N'.center x).toReal ≤ (4 * Real.pi) * N.scale :=
    hG7.trans (by nlinarith [mul_le_mul_of_nonneg_left jg (show 0 ≤ 2 * Real.pi by positivity)])
  have j4 := mul_le_mul_of_nonneg_left whp (mul_pos hC hNε).le
  have aiw : C * N.epsilon * (4 * Real.pi) ≤ 1 / 4 := by nlinarith
  have jDT := mul_le_mul_of_nonneg_right aiw hNs.le
  have jG := mul_le_mul_of_nonneg_left hroot hNs.le
  nlinarith
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Function
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qc M] [PreconnectedSpace M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qi M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem lFJ (N : d9 g)
    {x : M} (hx : x ∈ N.carrier) {σ : ℝ} (hσ : |σ| = 1)
    (mJ : (N.dD x).2 = σ / (2 * N.epsilon))
    {y : M} (hy : y ∈ N.lK) :
    N.scale * Real.sqrt (1 - N.epsilon) / (a7X * N.epsilon) ≤
      (g.edist x y).toReal := by
  have hC : 0 < a7X := dnA
  have hε := N.epsilon_pos
  have hinv := inv_pos.mpr hε
  have xg : 0 < N.scale * Real.sqrt (1 - N.epsilon) :=
    mul_pos N.iO (Real.sqrt_pos.mpr (by linarith [N.aiJ]))
  obtain ⟨φ, hφ, hsupp, hzero, hone, hderiv⟩ :=
    jBP.choose_spec.2 N.epsilon hε σ hσ
  have ha : -N.epsilon⁻¹ < -(3 / 4) * N.epsilon⁻¹ := by linarith
  have hb : (3 / 4) * N.epsilon⁻¹ < N.epsilon⁻¹ := by linarith
  have hy' := (N.aDr y).mp hy
  have bTG : N.boK φ x = 1 := by
    rw [N.es1 φ hx, mJ]
    exact hone
  have hyzero : N.boK φ y = 0 := by
    rw [N.es1 φ hy'.1, hy'.2, hzero]
  have hdist := N.whC ha hb hφ hsupp (mul_pos hC hε) hderiv x y
  rw [bTG, hyzero, sub_zero, abs_one] at hdist
  apply (div_le_iff₀ (mul_pos hC hε)).mpr
  have h := (le_div_iff₀ xg).mp (show 1 ≤
      (a7X * N.epsilon * (g.edist x y).toReal) /
        (N.scale * Real.sqrt (1 - N.epsilon)) by
    simpa only [div_mul_eq_mul_div] using hdist)
  nlinarith
theorem nQB (N : d9 g)
    (hN : N.epsilon ≤ buV) (σ : ℝ) (hσ : |σ| = 1) :
      ∃ x ∈ N.carrier,
        (N.dD x).2 = σ / (2 * N.epsilon) ∧
        ∀ y ∈ N.lK, (2 * Real.pi) * N.scale < (g.edist x y).toReal := by
  let C := a7X
  have hC : 0 < C := dnA
  have hε := N.epsilon_pos
  have hs := N.iO
  have hinv := inv_pos.mpr hε
  have hroot : (1 / 2 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith [N.aiJ])
    nlinarith [Real.sqrt_nonneg (1 - N.epsilon), N.aiJ]
  have hεbound : N.epsilon * (8 * Real.pi * C) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (hN.trans (min_le_right _ _))
  have ahb : (2 * Real.pi) * N.scale <
      N.scale * Real.sqrt (1 - N.epsilon) / (C * N.epsilon) := by
    apply (lt_div_iff₀ (mul_pos hC hε)).mpr
    have hnum : C * N.epsilon * (2 * Real.pi) ≤ 1 / 4 := by nlinarith
    have h := mul_le_mul_of_nonneg_right hnum hs.le
    have hr := mul_le_mul_of_nonneg_left hroot hs.le
    nlinarith
  let q : aZ := (N.dD N.center).1
  let t := σ / (2 * N.epsilon)
  have ht : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    have habs : |t| = N.epsilon⁻¹ / 2 := by
      dsimp [t]
      rw [abs_div, hσ, abs_of_pos (by positivity)]
      field_simp
    exact abs_lt.mp (by rw [habs]; linarith)
  let x := N.cO (q, t)
  have hx : x ∈ N.carrier := N.acj ⟨mem_univ _, ht⟩
  have jU : N.dD x = (q, t) :=
    N.aib ⟨mem_univ _, ht⟩
  refine ⟨x, hx, congrArg Prod.snd jU, ?_⟩
  intro y hy
  exact ahb.trans_le (N.lFJ hx hσ (congrArg Prod.snd jU) hy)
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qi M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem pfE
    (D : aO g) {ι : Type*} {l : Filter ι}
    (N : ι → d9 g) {ε : ℝ} (hε : ∀ i, (N i).epsilon = ε)
    (jg : Tendsto (fun i => (N i).scale) l (𝓝 0))
    {K : Set M} (hK : Qn K) :
    ∀ᶠ i in l, Disjoint (N i).carrier K := by
  let : Ji M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin 3)) M
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qv (Qa ℝ (Fin 3))
      (Qb (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  obtain ⟨δ, hδ, hcompact⟩ := hK.exists_isCompact_cthickening
  have cQ : ∀ᶠ i in l, (2 * Real.pi + 2 * ε⁻¹) * (N i).scale < δ := by
    have h : Tendsto (fun i => (2 * Real.pi + 2 * ε⁻¹) * (N i).scale)
        l (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul jg
    exact h.eventually_lt_const hδ
  filter_upwards [pfF D N jg
    hcompact, cQ] with i hi hdiam
  refine Set.disjoint_left.mpr ?_
  intro x hx hxK
  apply hi
  apply Metric.mem_cthickening_of_edist_le (N i).center x δ K hxK
  have hbound := (N i).eSf hx
  rw [hε i] at hbound
  exact hbound.trans (ENNReal.ofReal_le_ofReal hdiam.le)
theorem djY (N : d9 g)
    (hcomplete : mC g) :
    Qn (closure N.carrier) := by
  have hball := g.aEl hcomplete N.center
    ((2 * Real.pi + 2 * N.epsilon⁻¹) * N.scale)
  exact hball.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ hx => N.eSf hx) hball.isClosed)
theorem sDv
    (D : aO g) (ε : ℝ)
    (cQ : ¬ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ N : d9 g, N.epsilon = ε → ρ ≤ N.scale)
    {K : Set M} (hK : Qn K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : d9 g, N.epsilon = ε ∧ N.scale < δ ∧
      Disjoint N.carrier K := by
  obtain ⟨N, hε, jg, _⟩ :=
    whK D ε cQ
  obtain ⟨i, hi, hdisj⟩ := ((jg.eventually_lt_const hδ).and
    (pfE D N hε jg hK)).exists
  exact ⟨N i, hε i, hi, hdisj⟩
end PoincareMT.d9
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
def anZ.gNa {n : ℕ} {T' T : ℝ} {C : d5 n}
    (F : anZ n T' T C) (t r : ℝ) : ℝ≥0∞ :=
  (F.w9 t).e6 (F.awj t r)
namespace adL
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
theorem gKX
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    {t r C : ℝ} (ht : t ∈ Ioo T' T)
    (hcomplete : G.f9.aio (G.m4.w9 t))
    (hr : 0 < r) (hC : 1 < C) :
    ∀ᶠ k : ℕ in atTop,
      (S.flow (G.subsequence k)).gNa t r ≤
          ENNReal.ofReal C ^ n * G.m4.gNa t (C * r) ∧
      G.m4.gNa t (r / C) ≤
          ENNReal.ofReal C ^ n * (S.flow (G.subsequence k)).gNa t r := by
  let g := G.m4.w9 t
  let : EMetricSpace G.f9.carrier := G.f9.bck g
  let p := G.m4.base
  let R := C * r + 1
  let V := g.ball p R
  have hCpos : 0 < C := zero_lt_one.trans hC
  have hcompact : Qn (closure V) :=
    g.aLd hcomplete p R
  have hball (s : ℝ) : IsOpen (g.ball p s) :=
    isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hV : IsOpen V := hball R
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  filter_upwards [G.dF3 hcompact ht hC,
    G.evg hT ht hcomplete hr hC,
    eventually_ge_atTop j] with k hk hcover hjk
  let h := (S.flow (G.subsequence k)).w9 t
  let e := (G.embedding k).baT (G.ae9 k) ht
  have hVe : V ⊆ e.source := subset_closure.trans (hj.trans (G.auQ hjk))
  have he : ∀ x ∈ e.source, Qm (𝓡 n) (𝓡 n) ∞ e x :=
    fun x hx => (G.embedding k).aVQ (G.ae9 k) ht hx
  have hei : ∀ y ∈ e.target, Qm (𝓡 n) (𝓡 n) ∞ e.symm y := by
    rintro _ ⟨x, hx, rfl⟩
    exact (G.embedding k).cBx (G.ae9 k) ht hx
  have hed : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨fun x hx => (he x hx).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt,
      fun y hy => (hei y hy).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt⟩
  have hf : ∀ x ∈ V, ∀ v : Qb (𝓡 n) x,
      h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ C * g.cV x v :=
    fun x hx v => (hk x (subset_closure hx) v).1
  have hb : ∀ x ∈ V, ∀ v : Qb (𝓡 n) x,
      g.cV x v ≤ C * h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) :=
    fun x hx v => (hk x (subset_closure hx) v).2
  have abo : g.ball p (C * r) ⊆ V := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (by dsimp [R]; linarith))
  have cQ : g.ball p (r / C) ⊆ V := by
    intro x hx
    apply hx.trans_le (ENNReal.ofReal_le_ofReal ?_)
    have hdiv : r / C ≤ r := (div_le_self hr.le hC.le)
    have hmul : r ≤ C * r := by nlinarith
    dsimp [R]
    linarith
  have hbase : e p = (S.flow (G.subsequence k)).base :=
    congrArg Prod.snd (G.iCF hT k ht)
  change h.e6 (h.ball (S.flow (G.subsequence k)).base r) ≤
      ENNReal.ofReal C ^ n * g.e6 (g.ball p (C * r)) ∧
    g.e6 (g.ball p (r / C)) ≤
      ENNReal.ofReal C ^ n * h.e6 (h.ball (S.flow (G.subsequence k)).base r)
  constructor
  · apply (measure_mono hcover).trans
    exact g.ckW h e hV hVe
      (fun x hx => (he x hx).of_le (by simp) |>.contMDiffWithinAt) hCpos hf
      (hball (C * r)).measurableSet abo
  · have himage : IsOpen (e '' g.ball p (r / C)) :=
      e.isOpen_image_of_subset_source (hball (r / C)) (cQ.trans hVe)
    have hinv := g.cGW h e hed hVe hb
    have hvol := h.ckW g e.symm
      (e.isOpen_image_of_subset_source hV hVe)
      (by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hVe hx))
      (fun y hy => (hei y hy).of_le (by simp) |>.contMDiffWithinAt) hCpos hinv
      himage.measurableSet (image_mono cQ)
    have wL : e.symm '' (e '' g.ball p (r / C)) = g.ball p (r / C) := by
      rw [image_image]
      exact Set.EqOn.image_eq_self (fun x hx => e.left_inv (hVe (cQ hx)))
    rw [wL] at hvol
    apply hvol.trans (mul_le_mul' le_rfl (measure_mono ?_))
    have hi := g.evj h e p hCpos
      (cQ.trans hVe) (fun x hx => (he x hx).of_le (by simp))
      (fun x hx => hf x (cQ hx))
    simpa only [hbase, mul_div_cancel₀ _ hCpos.ne'] using hi
end adL
end PoincareMT
end
end
section
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aaI
open abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem qkh
    (n q l : ℕ) (c : ℝ) (hc : 0 ≤ c) (K B : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g)
        (b : Je (Fin n) ℝ (Qa ℝ (Fin n)))
        (x : Qa ℝ (Fin n)),
        (∀ v, g.cV x v ≤ c * ‖v‖) →
        (∀ s ≤ l + q, D.aah s x ≤ K s) →
        (∀ j < q, ∀ i a u, ‖iteratedFDeriv ℝ j
          (fun y => b.repr (aaZ g.jd y u (b i)) a) x‖ ≤
            B j * ‖u‖) →
        ∀ j ≤ q, ∀ J : Fin (4 + l) → Fin n,
          ‖iteratedFDeriv ℝ j (bTU D l (fun i => b (J i))) x‖ ≤ C := by
  induction q generalizing l with
  | zero =>
      refine ⟨K l * c ^ (4 + l), mul_nonneg (hK l) (pow_nonneg hc _), ?_⟩
      intro g D b x d7 kq _ j hj J
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
        zmv D b l J x hc (hK l) d7
          (kq l (by omega))
  | succ q ih =>
      obtain ⟨C, hC, hbound⟩ := ih l
      obtain ⟨C', _, aWT⟩ := ih (l + 1)
      let E : ℝ := n * |C'| + n * (4 + l) * bB8 q B (fun _ => C)
      refine ⟨max C E, le_max_of_le_left hC, ?_⟩
      intro g D b x d7 kq hΓ j hj J
      have nW := hbound g D b x d7
        (fun s hs => kq s (by omega)) (fun s hs => hΓ s (by omega))
      have hnext := aWT g D b x d7
        (fun s hs => kq s (by omega)) (fun s hs => hΓ s (by omega))
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · apply le_trans _ (le_max_right C E)
        exact qkg D b l q
          B (fun _ => C) (fun _ => C') x
          (fun s hs => hΓ s (by omega)) nW (hnext q le_rfl) J
      · exact (nW j (by omega) J).trans (le_max_left C E)
end PoincareMT.aaI
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
theorem zmS
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    {t r C : ℝ} (ht : t ∈ Ioo T' T)
    (hcomplete : G.f9.aio (G.m4.w9 t))
    (hC : 1 < C) :
    ∀ᶠ k : ℕ in atTop,
      (fun x => ((G.embedding k).toFun (t, x)).2) '' G.m4.awj t r ⊆
        (S.flow (G.subsequence k)).awj t (C * r) := by
  let g := G.m4.w9 t
  have hcompact : Qn (closure (g.ball G.m4.base r)) :=
    g.aLd hcomplete G.m4.base r
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  filter_upwards [G.dF3 hcompact ht hC,
    eventually_ge_atTop j] with k hk hjk
  let h := (S.flow (G.subsequence k)).w9 t
  let e := (G.embedding k).baT (G.ae9 k) ht
  have hsource : g.ball G.m4.base r ⊆ e.source :=
    subset_closure.trans (hj.trans (G.auQ hjk))
  have he : ∀ x ∈ e.source, Qm (𝓡 n) (𝓡 n) 1 e x :=
    fun x hx => ((G.embedding k).aVQ
      (G.ae9 k) ht hx).of_le (by simp)
  have hbound : ∀ x ∈ g.ball G.m4.base r, ∀ v : Qb (𝓡 n) x,
      h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ C * g.cV x v :=
    fun x hx v => (hk x (subset_closure hx) v).1
  have hbase : e G.m4.base = (S.flow (G.subsequence k)).base :=
    congrArg Prod.snd (G.iCF hT k ht)
  have himage := g.evj h e G.m4.base
    (zero_lt_one.trans hC) hsource he hbound
  rw [hbase] at himage
  exact himage
theorem iCJ
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    {t : ℝ} (ht : t ∈ Ioo T' T)
    (hcomplete : G.f9.aio (G.m4.w9 t))
    {K : Set G.f9.carrier} (hK : Qn K) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ k : ℕ in atTop,
      (fun x => ((G.embedding k).toFun (t, x)).2) '' K ⊆
        (S.flow (G.subsequence k)).awj t R := by
  let g := G.m4.w9 t
  let : MetricSpace G.f9.carrier := G.f9.aTE g
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 0 G.m4.base
  have hball : K ⊆ G.m4.awj t r := by
    change K ⊆ G.f9.bXB g G.m4.base r
    simpa only [G.f9.dDV g] using hKr
  refine ⟨2 * r, mul_pos (by norm_num) hr, ?_⟩
  filter_upwards [G.zmS hT ht hcomplete
    (r := r) (C := 2) (by norm_num)] with k hk
  exact (image_mono hball).trans hk
end PoincareMT.adL
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem uVr
    {T : ℝ} (F : bY n M (Icc 0 T)) (m : ℕ)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : M) :
    derivWithin
      (fun s ↦ ((F.connection s).aah m x) ^ 2)
        (Icc 0 T) t ≤
      (F.connection t).laplacian
        (fun y ↦ ((F.connection t).aah m y) ^ 2) x -
      2 * ((F.connection t).aah (m + 1) x) ^ 2 +
      2 * (Module.finrank ℝ (Qb (𝓡 n) x) : ℝ) *
        (cHU m : ℝ) *
        (F.connection t).aah m x *
          (∑ i ∈ Finset.range (m + 1),
            (F.connection t).aah i x *
              (F.connection t).aah (m - i) x) +
      2 * ((m + 4 : ℕ) : ℝ) * (n : ℝ) ^ (m + 6) *
        (F.connection t).aah 0 x *
        ((F.connection t).aah m x) ^ 2 := by
  exact uTf F m
    ⟨ht.1.le, ht.2⟩ x
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
open Topology Filter
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem bAa :
    Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ (F.connection p.1).aF p.2)
      (J ×ˢ Set.univ) := by
  classical
  let I := 𝓘(ℝ, ℝ).prod (𝓡 n)
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_convex F.interval.convex
    (F.interval.convex.nontrivial_iff_nonempty_interior.mp F.nontrivial)
  have b4T {E' G : Type} [Ql E'] [Qx ℝ E']
      [FiniteDimensional ℝ E'] [Ql G] [Qx ℝ G]
      {L : ℝ × M → E' →L[ℝ] G} {V : Set (ℝ × M)} {p : ℝ × M}
      (hL : ∀ v : E', Qk I 𝓘(ℝ, G) ∞ (fun q ↦ L q v) V p) :
      Qk I 𝓘(ℝ, E' →L[ℝ] G) ∞ L V p := by
    let d := Module.finrank ℝ E'
    have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
    let e1 := ContinuousLinearEquiv.ofFinrankEq hd
    let e2 := (e1.arrowCongr (1 : G ≃L[ℝ] G)).trans (ContinuousLinearEquiv.piRing (Fin d))
    have hc : Qk I 𝓘(ℝ, Fin d → G) ∞ (fun q ↦ e2 (L q)) V p := by
      apply contMDiffWithinAt_pi_space.mpr
      intro i
      exact hL _
    have h := e2.symm.toContinuousLinearMap.contMDiffAt.comp_contMDiffWithinAt p hc
    have heq : (fun q ↦ e2.symm (e2 (L q))) = L := by
      funext q
      exact e2.symm_apply_apply (L q)
    have h' : Qk I 𝓘(ℝ, E' →L[ℝ] G) ∞
        (fun q ↦ e2.symm (e2 (L q))) V p := by
      simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe] using! h
    rwa [heq] at h'
  intro p0 hp0
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric p0.1).toRiemannianMetric⟩
  let E := Qa ℝ (Fin n)
  let t := trivializationAt E (Qb (𝓡 n) : M → Type _) p0.2
  let V := J ×ˢ t.baseSet
  have hxT : p0.2 ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' p0.2
  have hpV : p0 ∈ V := ⟨hp0.1, hxT⟩
  let S := fun y ↦ t.symmL ℝ y
  have b5K (v : E) {y : M} (hy : y ∈ t.baseSet) :
      FiberBundle.extend E (S p0.2 v) y = S y v := by
    change t.symm y (t ⟨p0.2, t.symmL ℝ p0.2 v⟩).2 = t.symmL ℝ y v
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) t hxT,
      t.continuousLinearMapAt_symmL hxT, t.symmL_apply hy]
  have hS (v : E) :
      Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (fun y ↦ S y v)) t.baseSet := by
    apply (aaH.avC (S p0.2 v)).congr
    intro y hy
    exact congrArg (Bundle.TotalSpace.mk y) (b5K v hy).symm
  have hSP (v : E) : Qf I ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' E p.2 (S p.2 v)) V :=
    (hS v).comp contMDiffOn_snd (fun _ h ↦ h.2)
  let B : ℝ × M → E →L[ℝ] E →L[ℝ] ℝ := fun p ↦
    ((F.metric p.1).inner p.2).bilinearComp (S p.2) (S p.2)
  have hBs (v w : E) : Qf I 𝓘(ℝ, ℝ) ∞ (fun p ↦ B p v w) V := by
    intro p hp
    have hg := (F.smooth p ⟨hp.1, Set.mem_univ p.2⟩).mono
      (show V ⊆ J ×ˢ Set.univ from fun q hq ↦ ⟨hq.1, Set.mem_univ q.2⟩)
    have happ : Qk I ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
        (fun q ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
          q.2 (B q v w)) V p := by
      exact hg.clm_bundle_apply₂ (hSP v p hp) (hSP w p hp)
    simp only [Bundle.contMDiffWithinAt_totalSpace] at happ
    exact happ.2
  have ibC {f : ℝ × M → ℝ} (hf : Qf I 𝓘(ℝ, ℝ) ∞ f V) :
      Qf I 𝓘(ℝ, ℝ) ∞
        (fun p ↦ derivWithin (fun τ ↦ f (τ, p.2)) J p.1) V := by
    intro p hp
    have hmap : Qg (I.prod 𝓘(ℝ, ℝ)) I ∞
        (fun q : (ℝ × M) × ℝ ↦ (q.2, q.1.2)) :=
      contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)
    have hc : Qk (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : (ℝ × M) × ℝ ↦ f (q.2, q.1.2)) (V ×ˢ J) (p, p.1) :=
      (hf p hp).comp (p, p.1) (hmap (p, p.1)).contMDiffWithinAt
        (show Set.MapsTo (fun q : (ℝ × M) × ℝ ↦ (q.2, q.1.2)) (V ×ˢ J) V from
          fun _ hq ↦ ⟨hq.2, hq.1.2⟩)
    have hd := ContMDiffWithinAt.mfderivWithin
      (f := fun (q : ℝ × M) (τ : ℝ) ↦ f (τ, q.2)) (g := Prod.fst)
      hc contMDiffWithinAt_fst hp (fun q hq ↦ hq.1) (m := ∞) (by simp)
      hJ.uniqueMDiffOn
    have ha := hd.clm_apply (contMDiffWithinAt_const (c := (1 : ℝ)))
    simpa only [inTangentCoordinates_model_space, mfderivWithin_eq_fderivWithin,
      derivWithin] using! ha
  choose R hR using fun p : ℝ × M ↦
    (aaH.isSmoothCovariantTensor_ricciEvaluation (F.connection p.1)).1 p.2
  have hRC (p : ℝ × M) (a b : Qb (𝓡 n) p.2) :
      (F.connection p.1).e4 p.2 a b = R p ![a, b] := hR p ![a, b]
  have hu0 {p : ℝ × M} (a b z : Qb (𝓡 n) p.2) :
      Function.update ![a, b] 0 z = ![z, b] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have hu1 {p : ℝ × M} (a b z : Qb (𝓡 n) p.2) :
      Function.update ![a, b] 1 z = ![a, z] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have ha1 (p : ℝ × M) (a b z : Qb (𝓡 n) p.2) :
      (F.connection p.1).e4 p.2 (a + b) z =
        (F.connection p.1).e4 p.2 a z + (F.connection p.1).e4 p.2 b z := by
    simp only [hRC]
    simpa only [hu0] using (R p).map_update_add ![a, z] 0 a b
  have ha2 (p : ℝ × M) (a b z : Qb (𝓡 n) p.2) :
      (F.connection p.1).e4 p.2 z (a + b) =
        (F.connection p.1).e4 p.2 z a + (F.connection p.1).e4 p.2 z b := by
    simp only [hRC]
    simpa only [hu1] using (R p).map_update_add ![z, a] 1 a b
  have hs1 (p : ℝ × M) (c : ℝ) (a b : Qb (𝓡 n) p.2) :
      (F.connection p.1).e4 p.2 (c • a) b =
        c • (F.connection p.1).e4 p.2 a b := by
    simp only [hRC]
    simpa only [hu0] using (R p).map_update_smul ![a, b] 0 c a
  have hs2 (p : ℝ × M) (c : ℝ) (a b : Qb (𝓡 n) p.2) :
      (F.connection p.1).e4 p.2 a (c • b) =
        c • (F.connection p.1).e4 p.2 a b := by
    simp only [hRC]
    simpa only [hu1] using (R p).map_update_smul ![a, b] 1 c b
  let C : ℝ × M → E →L[ℝ] E →L[ℝ] ℝ := fun p ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ LinearMap.toContinuousLinearMap
          { toFun := fun w ↦ (F.connection p.1).e4 p.2 (S p.2 v) (S p.2 w)
            map_add' := by intro a b; rw [map_add, ha2]
            map_smul' := by intro c a; rw [map_smul, hs2]; rfl }
        map_add' := by
          intro a b
          ext w
          change (F.connection p.1).e4 p.2 (S p.2 (a + b)) (S p.2 w) = _
          rw [map_add, ha1]
          rfl
        map_smul' := by
          intro c a
          ext w
          change (F.connection p.1).e4 p.2 (S p.2 (c • a)) (S p.2 w) = _
          rw [map_smul, hs1]
          rfl }
  have hCs (v w : E) : Qf I 𝓘(ℝ, ℝ) ∞ (fun p ↦ C p v w) V := by
    apply ((ibC (hBs v w)).mul (contMDiffOn_const (c := (-1 / 2 : ℝ)))).congr
    intro p hp
    have he := (F.equation p.1 hp.1 p.2 (S p.2 v) (S p.2 w)).derivWithin (hJ p.1 hp.1)
    change (F.connection p.1).e4 p.2 (S p.2 v) (S p.2 w) =
      derivWithin (fun τ ↦ (F.metric τ).inner p.2 (S p.2 v) (S p.2 w)) J p.1 * (-1 / 2)
    rw [he]
    ring
  have hB : Qk I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B V p0 :=
    b4T fun v ↦ b4T fun w ↦ hBs v w p0 hpV
  have hC : Qk I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ C V p0 :=
    b4T fun v ↦ b4T fun w ↦ hCs v w p0 hpV
  let Q := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  let A : ℝ × M → E →L[ℝ] E := fun p ↦ Q.toContinuousLinearMap.comp (B p)
  let H : ℝ × M → E →L[ℝ] E := fun p ↦ Q.toContinuousLinearMap.comp (C p)
  have hA : Qk I 𝓘(ℝ, E →L[ℝ] E) ∞ A V p0 :=
    contMDiffWithinAt_const.clm_comp hB
  have hH : Qk I 𝓘(ℝ, E →L[ℝ] E) ∞ H V p0 :=
    contMDiffWithinAt_const.clm_comp hC
  have hInv {p : ℝ × M} (hp : p.2 ∈ t.baseSet) : (A p).IsInvertible := by
    have hz (v : E) (hv : A p v = 0) : v = 0 := by
      have hBv : B p v = 0 := Q.injective (by simpa [A] using hv)
      have hi : (F.metric p.1).inner p.2 (S p.2 v) (S p.2 v) = 0 := by
        simpa [B] using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hBv
      have hSv : S p.2 v = 0 := by
        by_contra hne
        exact (ne_of_gt ((F.metric p.1).pos p.2 _ hne)) hi
      have hv' := congrArg (t.continuousLinearMapAt ℝ p.2) hSv
      simpa only [S, t.continuousLinearMapAt_symmL hp, map_zero] using hv'
    have hinj : Function.Injective (A p) := by
      intro v w h
      apply sub_eq_zero.mp
      apply hz
      rw [map_sub, h, sub_self]
    have hsurj : Function.Surjective (A p) := (LinearMap.injective_iff_surjective).mp hinj
    exact ⟨(LinearEquiv.ofBijective (A p).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
      by ext v; rfl⟩
  let L := fun p ↦ (A p).inverse.comp (H p)
  have hL : Qk I 𝓘(ℝ, E →L[ℝ] E) ∞ L V p0 :=
    ((hInv hxT).contDiffAt_map_inverse.contMDiffAt.comp_contMDiffWithinAt p0 hA).clm_comp hH
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let tr := fun p ↦ ∑ i, b.repr (L p (b i)) i
  have htr : Qk I 𝓘(ℝ, ℝ) ∞ tr V p0 := by
    apply ContMDiffWithinAt.sum
    intro i _
    exact (b.coord i).toContinuousLinearMap.contMDiffAt.comp_contMDiffWithinAt p0
      (hL.clm_apply contMDiffWithinAt_const)
  have er8 (p : ℝ × M) : LinearMap.trace ℝ E (L p).toLinearMap = tr p := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, tr]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  have heq {p : ℝ × M} (hp : p.2 ∈ t.baseSet) :
      tr p = (F.connection p.1).aF p.2 := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric p.1).toRiemannianMetric⟩
    let e := (t.continuousLinearEquivAt ℝ p.2 hp).symm
    let K := e.toLinearEquiv.conj (L p).toLinearMap
    have hrec (v : E) : B p (L p v) = C p v := by
      apply Q.injective
      change A p ((A p).inverse (H p v)) = H p v
      exact (hInv hp).self_apply_inverse _
    have hK (a b : Qb (𝓡 n) p.2) :
        (F.metric p.1).inner p.2 (K a) b = (F.connection p.1).e4 p.2 a b := by
      have h := congrArg (fun f : E →L[ℝ] ℝ ↦ f (e.symm b)) (hrec (e.symm a))
      have hSe (v : E) : S p.2 v = e v :=
        (congrFun (t.symm_continuousLinearEquivAt_eq hp) v).symm
      change (F.metric p.1).inner p.2 (S p.2 (L p (e.symm a))) (S p.2 (e.symm b)) =
        (F.connection p.1).e4 p.2 (S p.2 (e.symm a)) (S p.2 (e.symm b)) at h
      simp only [hSe, e.apply_symm_apply] at h
      exact h
    calc
      tr p = LinearMap.trace ℝ E (L p).toLinearMap := (er8 p).symm
      _ = LinearMap.trace ℝ (Qb (𝓡 n) p.2) K :=
        (LinearMap.trace_conj' (L p).toLinearMap e.toLinearEquiv).symm
      _ = ∑ i, inner ℝ ((F.metric p.1).orthonormalBasis p.2 i)
          (K ((F.metric p.1).orthonormalBasis p.2 i)) := by
        rw [LinearMap.trace_eq_matrix_trace ℝ ((F.metric p.1).orthonormalBasis p.2).toBasis]
        simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        change (F.metric p.1).inner p.2 ((F.metric p.1).orthonormalBasis p.2 i)
          (K ((F.metric p.1).orthonormalBasis p.2 i)) =
            (F.connection p.1).e4 p.2 ((F.metric p.1).orthonormalBasis p.2 i)
              ((F.metric p.1).orthonormalBasis p.2 i)
        rw [(F.metric p.1).symm, hK]
  have bau : Qk I 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ (F.connection p.1).aF p.2) V p0 := by
    apply htr.congr_of_eventuallyEq_of_mem ?_ hpV
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (heq hp.2).symm
  apply bau.mono_of_mem_nhdsWithin
  have hO : (Prod.snd ⁻¹' t.baseSet : Set (ℝ × M)) ∈ 𝓝 p0 :=
    continuous_snd.continuousAt.preimage_mem_nhds (t.open_baseSet.mem_nhds hxT)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with p hp hpt
  exact ⟨hp.1, hpt⟩
theorem atH (t : ℝ) (ht : t ∈ J) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F.connection t).aF := by
  have hc : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun _ : M ↦ t) := contMDiff_const
  have hi : Qg (𝓡 n) (𝓡 n) ∞ (fun x : M ↦ x) := contMDiff_id
  have sO : Qg (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun x : M ↦ (t, x)) := hc.prodMk hi
  exact ContMDiffOn.comp_contMDiff (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ).prod (𝓡 n))
    (I'' := 𝓘(ℝ, ℝ)) (f := fun x : M ↦ (t, x))
    (g := fun p : ℝ × M ↦ (F.connection p.1).aF p.2)
    F.bAa sO
    fun x ↦ ⟨ht, Set.mem_univ x⟩
theorem gws (x : M) :
    Qy ℝ ∞ (fun t ↦ (F.connection t).aF x) J := by
  have sO : Qg 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun t : ℝ ↦ (t, x)) := contMDiff_id.prodMk contMDiff_const
  have h := F.bAa.comp sO.contMDiffOn
    (show Set.MapsTo (fun t : ℝ ↦ (t, x)) J (J ×ˢ Set.univ) from
      fun _ ht ↦ ⟨ht, Set.mem_univ x⟩)
  exact h.contDiffOn
theorem uTX (x : M) (v : ℝ → ℝ)
    (hv : Qj v J)
    (hi : ∀ t ∈ interior J,
      Qz (fun s ↦ (F.connection s).aF x) (v t) t) :
    ∀ t ∈ J, Jh (fun s ↦ (F.connection s).aF x) (v t) J t := by
  let f := fun t ↦ (F.connection t).aF x
  have hf : Qy ℝ ∞ f J := F.gws x
  have hconv : Convex ℝ J := F.interval.convex
  have hne : (interior J).Nonempty := hconv.nontrivial_iff_nonempty_interior.mp F.nontrivial
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_convex hconv hne
  have hdense : J ⊆ closure (interior J) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  have lU : Set.EqOn (derivWithin f J) v (interior J) := by
    intro t ht
    exact (hi t ht).hasDerivWithinAt.derivWithin (hJ t (interior_subset ht))
  have heq : Set.EqOn (derivWithin f J) v J := lU.of_subset_closure
    (hf.continuousOn_derivWithin hJ (by simp)) hv interior_subset hdense
  intro t ht
  exact ((hf t ht).differentiableWithinAt (by simp)).hasDerivWithinAt.congr_deriv (heq ht)
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem dQG (t : ℝ) (ht : t ∈ J) (x : M) :
    Jh (fun s : ℝ ↦ (F.connection s).aF x)
      ((F.connection t).laplacian (F.connection t).aF x +
        2 * (F.connection t).z6 x) J t := by
  have hc : Qj
      (fun p : ℝ × M ↦ (F.connection p.1).laplacian (F.connection p.1).aF p.2 +
        2 * (F.connection p.1).z6 p.2) (J ×ˢ Set.univ) :=
    (aaH.eOj F
      (q := fun p : ℝ × M ↦ (F.connection p.1).aF p.2)
      F.bAa).add
      (continuousOn_const.mul (aaH.dMY F))
  have hv : Qj
      (fun s : ℝ ↦ (F.connection s).laplacian (F.connection s).aF x +
        2 * (F.connection s).z6 x) J :=
    hc.comp (f := fun s : ℝ ↦ (s, x))
      (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs ↦ ⟨hs, Set.mem_univ x⟩)
  exact F.uTX x _ hv
    (fun s hs ↦ F.gwk hs x) t ht
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology ENNReal unitInterval
universe u
namespace PoincareMT
theorem oML : bLV.{u} := by
  intro M _ _ _ _ _ _ _
  exact lj3
theorem u1o
    (S : aPQ.{u}) : oMJ S := by
  intro A C aRI xi
  obtain ⟨Gamma, aiA, alR⟩ :=
    (S.core C.compact C.connected C.basepoint aRI).gw5
      ((S.core C.compact C.connected C.basepoint aRI).boE.symm xi)
  exact ⟨{ family := Gamma
           u1p := aiA.2
           class_eq := alR }⟩
theorem u1q (P58 : bR3.{u})
    (S : aPQ.{u}) : oMK S := by
  intro M _ _ _ _ _ g compact connected x aRI
  let e := (S.core compact connected x aRI).boE
  obtain ⟨zeta, axi, tO⟩ :=
    P58.d3k.jgr g compact x aRI
  refine ⟨zeta, axi, ?_⟩
  intro xi Gamma alR uj
  have hbase : Gamma.basepoint = x := congrArg Sigma.fst alR
  have hzero := tO Gamma hbase uj
  cases hbase
  have hvalue : Gamma.cYb = e.symm xi :=
    eq_of_heq (Sigma.mk.inj alR).2
  apply e.symm.injective
  simpa only [map_one] using hvalue.symm.trans hzero
theorem oL4
    (bWT : eOq.{u}) :
    Nonempty aGH.{u} := by
  obtain ⟨_S, _representative, _short_loop, ff0⟩ := bWT
  exact ff0
theorem jz2
    {X : Type u} [Qc X] {n : ℕ}
    (B : bfF X n)
    {x y : X} (p : Path x y) :
    Function.Bijective (bfF.map B p) := by
  constructor
  · intro a b hab
    have h := congrArg (bfF.map B p.symm) hab
    have ha := B.esy p a
    have hb := B.esy p b
    exact ha.symm.trans (h.trans hb)
  · intro b
    refine ⟨bfF.map B p.symm b, ?_⟩
    have h := B.esy p.symm b
    simpa using h
theorem oMM
    {X : Type u} [Qc X] {n : ℕ}
    (B : bfF X n)
    {x y : X} (p : Path x y) [Nonempty (Fin n)]
    {a : HomotopyGroup.Pi n X x} (ha : a ≠ 1) :
    bfF.map B p a ≠ 1 := by
  intro h
  apply ha
  apply (jz2 B p).1
  exact h.trans (B.map_one p).symm
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem oMS
    {M N : Type u}
    [Qc M] [Qd lQ M]
    [Qe (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    [Qc N] [Qd lQ N]
    [Qe (𝓡 3) ∞ N]
    [T2Space N] [SecondCountableTopology N]
    (q : aGf)
    (g₀ : RiemannianMetric 3 M) (g₁ : RiemannianMetric 3 N)
    (x : M) (y : N)
    (alpha : HomotopyGroup.Pi 2 (yW (M := M))
      (aky x))
    (beta : HomotopyGroup.Pi 2 (yW (M := N))
      (aky y))
    (f : Jf M N) (L : bto f)
    (hpre : ff9 q g₀ x alpha)
    (hpost : ff9 q g₁ y beta)
    (acg : ∀ F : Jf abk
        (yW (M := M)),
      a0w F → fNe g₀ F)
    (lj4 : ∀ F : Jf abk
        (yW (M := M)), a0w F →
      icI g₁ (L.map.comp F))
    (u1G : ∀ F : Jf abk
        (yW (M := M)), a0w F →
      a0w (L.map.comp F))
    (fCN : ∀ (F : Jf abk
        (yW (M := M))), a0w F →
      bLY q x alpha F →
      ∃ G : Jf abk
        (yW (M := N)),
        a0w G ∧ bLY q y beta G ∧
          G.Homotopic (L.map.comp F))
    (eta : ℝ) (jh : 0 < eta)
    (aeF : ∀ (F : Jf abk
        (yW (M := M))), a0w F →
      ∀ γ (Dγ : aok g₀ γ),
        ∃ Eγ : aok g₁ (L.map γ),
          Eγ.area ≤ (1 + eta) ^ 2 * Dγ.area) :
    bdN q g₁ y beta ≤
      (1 + eta) ^ 2 * bdN q g₀ x alpha := by
  have xg : 0 < (1 + eta) ^ 2 := sq_pos_of_pos (by linarith)
  apply le_of_forall_pos_le_add
  intro epsilon hepsilon
  let delta : ℝ := epsilon / (1 + eta) ^ 2
  have hdelta : 0 < delta := div_pos hepsilon xg
  obtain ⟨F, fga, lj5, u1H⟩ := hpre.e9E delta hdelta
  obtain ⟨G, esC, cfa, u1I⟩ := fCN F fga lj5
  have u1J : a0w (L.map.comp F) := u1G F fga
  have hfree := lj4 F fga
  have u1K := u1L g₀ g₁ F f L
    fga eta jh (aeF F fga) (acg F fga)
  have u1M : b04 g₁ G =
      b04 g₁ (L.map.comp F) := by
    exact (hfree.oMz G esC u1I.symm).symm
  have u1N : b04 g₁ (L.map.comp F) ≤
      bCs g₁ (L.map.comp F) := by
    exact hfree.jzJ (L.map.comp F) u1J
      (ContinuousMap.Homotopic.refl (L.map.comp F))
  have u1O : bdN q g₁ y beta ≤
      bCs g₁ (L.map.comp F) := by
    rw [hpost.jzZ G esC cfa, u1M]
    exact u1N
  have u1P : bCs g₀ F ≤
      bdN q g₀ x alpha + delta := u1H.le
  have hbound : bdN q g₁ y beta ≤
      (1 + eta) ^ 2 *
        (bdN q g₀ x alpha + delta) := by
    calc
      bdN q g₁ y beta ≤
          bCs g₁ (L.map.comp F) := u1O
      _ ≤ (1 + eta) ^ 2 * bCs g₀ F :=
        u1K
      _ ≤ (1 + eta) ^ 2 *
          (bdN q g₀ x alpha + delta) := by
        exact mul_le_mul_of_nonneg_left u1P xg.le
  calc
    bdN q g₁ y beta ≤
        (1 + eta) ^ 2 *
          (bdN q g₀ x alpha + delta) := hbound
    _ = (1 + eta) ^ 2 * bdN q g₀ x alpha + epsilon := by
      dsimp [delta]
      rw [mul_add]
      field_simp
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
namespace PoincareMT
theorem u1F {v w : ℝ} (hw : 0 ≤ w)
    (h : ∀ eta : ℝ, 0 < eta → v ≤ (1 + eta) ^ 2 * w) :
    v ≤ w := by
  apply le_of_forall_pos_le_add
  intro epsilon hepsilon
  by_cases aPA : 4 * (w + 1) ≤ epsilon
  · have h1 := h 1 zero_lt_one
    nlinarith
  · have cQ : epsilon < 4 * (w + 1) := lt_of_not_ge aPA
    have hden : 0 < 4 * (w + 1) := by nlinarith
    let eta : ℝ := epsilon / (4 * (w + 1))
    have jh : 0 < eta := by
      dsimp [eta]
      exact div_pos hepsilon hden
    have ae1Z : eta ≤ 1 := by
      dsimp [eta]
      apply (div_le_iff₀ hden).2
      simpa using cQ.le
    have boi : eta ^ 2 ≤ eta := by nlinarith [sq_nonneg (eta - 1)]
    have heq : 4 * eta * (w + 1) = epsilon := by
      dsimp [eta]
      field_simp
    have hηw : 0 ≤ eta * w := mul_nonneg jh.le hw
    have hbound := h eta jh
    nlinarith
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
namespace PoincareMT.M04
export PoincareMT.aaH
  (ib6 ffX cqY cf3 awa ayW aBA isSmoothCovariantTensor_ricciEvaluation aj1 b5P jAY c0D ljd dQT tangentNorm_comparison_at_of_curvature_bound)
end PoincareMT.M04
namespace PoincareMT.M08
export PoincareMT.acL
  (lli)
end PoincareMT.M08
namespace PoincareMT.M10
export PoincareMT.ahq.Measure
  (d7Z eO1 fNM)
end PoincareMT.M10
namespace PoincareMT.M13
export PoincareMT.Homothety
  (crx dNB cyQ hnY homothety_ball_image d4j b0d n2b dkN cGE bgV homothety_volume_image a9V aol ado bHZ)
end PoincareMT.M13
namespace PoincareMT.M13
export PoincareMT.aNR
  (fNN c0Q dns aNS)
end PoincareMT.M13
namespace PoincareMT.Proofs.M12
export PoincareMT.aDq.l9
  (boH bdP bCH ap5 eO2 dBz eO3 eO4 clZ)
end PoincareMT.Proofs.M12
namespace PoincareMT.aO
alias eO5 := bHY
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.Generalized.asS
theorem u6t
    (jo : kD.{u}) (n : ℕ)
    (j5 : aaM.{u} n)
    (acC : avd.{u} n) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 2 ∧
      ∀ (X : Type u) [Qc X] (time : X → ℝ)
        (I : mO) (G : wN n X time I)
        (T : ℝ) (x : (G.slices T).Point) (r : ℝ) (K : mO)
        (C : Type u) [Qc C]
        [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
        [T2Space C] [SecondCountableTopology C]
        (B : byh G T x r K C),
        Qn (closure ((G.slices T).abN.ball x r)) →
        ∀ (_D : fgt G.wC)
          (tau : ℝ) (y : G.Point) (p : zH G T 0 tau x.val y)
          (R : agU G p)
          (E : ahK G R.curve (nU 0 tau)
            R.zP)
          (epsilon : ℝ), 0 < epsilon → epsilon ≤ oB →
          ∀ S : ℝ, 0 < S → S ≤ Real.sqrt tau →
          S ≤ Real.sqrt epsilon * r →
          Real.sqrt (G.e9.q8.inner (R.curve 0)
            (R.zP 0) (R.zP 0)) ≤
              1 / (4 * Real.sqrt epsilon) →
          (∀ s ∈ Set.Ioo 0 S,
            aCy G R E s (R.zP s) = 0) →
          ∀ L : ℝ → (G.oZ.interval K).Point × C,
          (∀ s ∈ Set.Icc 0 S, B.embedding.tol9 (L s) = R.curve s) →
          (∀ s ∈ Set.Icc 0 S,
            B.aSP (L s).2 ∈ (G.slices T).abN.ball x (r / 2)) →
          (G.slices T).abN.edist x (B.aSP (L S).2) ≤
            ENNReal.ofReal (5 * r / 12) := by
  obtain ⟨A, hA, oM⟩ :=
    u6u jo n j5 acC
  obtain ⟨oB, aQs, dQ9, bsQ⟩ :=
    oOs n A
  refine ⟨oB, aQs, dQ9, ?_⟩
  intro X _ time I G T x r K C _ _ _ _ _ B hcompact D tau y p R E epsilon
    hepsilon bIr S hS cRm hSr hq aCz L hL kF
  have hr := B.radius_pos
  have hw := Real.sqrt_pos.mpr hepsilon
  have nZO : S ^ 2 ≤ epsilon * r ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt hepsilon.le] using pow_le_pow_left₀ hS.le hSr 2
  have u6v : S ^ 2 ≤ r ^ 2 / 2 := by
    have h := mul_le_mul_of_nonneg_right (bIr.trans dQ9) (sq_nonneg r)
    linarith
  obtain ⟨hexp, c7T⟩ := bsQ epsilon hepsilon bIr
  have hbound (s : ℝ) (hs : s ∈ Icc 0 S) :
      (B.metric.metric T).cV (L s).2
        (mfderivWithin 𝓘(ℝ) (𝓡 n) (fun t => (L t).2) (Icc 0 S) s 1) ≤
      5 / (12 * Real.sqrt epsilon) :=
    (oM X time I G T x r K C B hcompact D tau y p R E S hS cRm u6v
      aCz L hL kF s hs).trans
        (u6w n hA.le hr hepsilon (Real.sqrt_nonneg _) hq
          hs.1 (hs.2.trans hSr) hexp c7T)
  have hsub : Icc 0 S ⊆ nU 0 tau := by
    intro s hs
    exact ⟨by simpa only [Real.sqrt_zero] using hs.1, hs.2.trans cRm⟩
  have hsmooth := oOI G (G.oZ.interval K)
    B.embedding B.metric (R.smooth.mono (hsub.trans R.adn)) L hL
  have hdist := u6x (B.metric.metric T)
    hS.le (by positivity : 0 ≤ 5 / (12 * Real.sqrt epsilon))
    (hsmooth.of_le (by simp)) hbound
  have uj : 5 / (12 * Real.sqrt epsilon) * S ≤ 5 * r / 12 := by
    calc
      _ ≤ 5 / (12 * Real.sqrt epsilon) * (Real.sqrt epsilon * r) :=
        mul_le_mul_of_nonneg_left hSr (by positivity)
      _ = _ := by field_simp
  have be0 : (B.metric.metric T).edist (L 0).2 (L S).2 ≤
      ENNReal.ofReal (5 * r / 12) := by
    apply hdist.trans
    simpa only [sub_zero] using ENNReal.ofReal_le_ofReal uj
  obtain ⟨F, d7, hRm, _⟩ := idg j5 B
  have hsource := oOh j5 B F d7 hRm
    B.aKG (L 0).2 (L S).2
  simp only [sub_self, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul, d7] at hsource
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hR0 : R.curve 0 = x.val := by
    simpa only [zero_pow (by decide : 2 ≠ 0), p.aTy] using R.agrees 0 (hsub h0)
  have ht0 : (L 0).1 = ⟨T, B.aKG⟩ := by
    apply Subtype.ext
    have h := B.embedding.asE (L 0)
    rw [hL 0 h0, hR0] at h
    exact h.symm.trans x.property
  have agZ : B.embedding.tol9 (L 0) = (B.aSP (L 0).2).val := by
    calc
      _ = B.embedding.tol9 (⟨T, B.aKG⟩, (L 0).2) :=
        congrArg B.embedding.tol9 (Prod.ext ht0 rfl)
      _ = _ := B.based (L 0).2
  have hstart : B.aSP (L 0).2 = x :=
    Subtype.ext (agZ.symm.trans ((hL 0 h0).trans hR0))
  calc
    _ = (G.slices T).abN.edist (B.aSP (L 0).2)
        (B.aSP (L S).2) :=
      congrArg (fun z => (G.slices T).abN.edist z (B.aSP (L S).2)) hstart.symm
    _ ≤ _ := hsource.trans be0
end PoincareMT.Generalized.asS
end
section
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [PreconnectedSpace M]
theorem wqY
    (g : RiemannianMetric n M) (hc : mC g) (p x : M)
    {r : ℝ} (hr : 0 < r) (hrd : r < (g.edist p x).toReal) :
    ∃ y : M, (g.edist x y).toReal = r ∧
      (g.edist p y).toReal = (g.edist p x).toReal - r := by
  let d := (g.edist p x).toReal
  have hd : 0 < d := hr.trans hrd
  have hsym : (g.edist x p).toReal = d := by
    let := g.toMetricSpace
    exact dist_comm x p
  obtain ⟨γ, hγ0, hγd, hγ⟩ :=
    g.fTH hc x p (by rw [hsym]; exact hd)
  rw [hsym] at hγd hγ
  refine ⟨γ r, ?_, ?_⟩
  · have h := hγ 0 ⟨le_rfl, hd.le⟩ r ⟨hr.le, hrd.le⟩
    simpa only [hγ0, zero_sub, abs_neg, abs_of_pos hr] using h
  · have h := hγ d ⟨hd.le, le_rfl⟩ r ⟨hr.le, hrd.le⟩
    rw [hγd, abs_of_pos (show 0 < d - r from sub_pos.mpr hrd)] at h
    exact h
theorem wqX
    (g : ℕ → RiemannianMetric n M) (hc : ∀ k, mC (g k))
    (h : RiemannianMetric n (Qa ℝ (Fin n))) (p : M) (q : ℕ → M)
    (Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {S R : ℝ} (hRS : R < S)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (htarget : ∀ k, (Φ k).target = (g k).ball (q k) S)
    (ads : ∀ k x, x ∈ Metric.ball 0 S →
      (g k).edist (q k) (Φ k x) = ENNReal.ofReal ‖x‖)
    {W : Set (Qa ℝ (Fin n))}
    (hRW : Metric.closedBall 0 R ⊆ W)
    (hdist : Ja
      (fun k (z : Qa ℝ (Fin n) × Qa ℝ (Fin n)) =>
        ((g k).edist (Φ k z.1) (Φ k z.2)).toReal)
      (fun z => (h.edist z.1 z.2).toReal) atTop (W ×ˢ W))
    (f : Qa ℝ (Fin n) → ℝ) (hf : Qj f W)
    (aoS : Ja
      (fun k x => ((g k).edist p (Φ k x)).toReal ^ 2 / 2) f atTop W)
    {z : Qa ℝ (Fin n)} (hz : z ∈ Metric.ball 0 (R / 4))
    {r : ℝ} (hr : 0 < r) (hrR : r < R / 4)
    (hrf : r < Real.sqrt (2 * f z)) :
    ∃ w ∈ Metric.closedBall (0 : Qa ℝ (Fin n)) R,
      (h.edist z w).toReal = r ∧
        f w = (Real.sqrt (2 * f z) - r) ^ 2 / 2 ∧
        ∀ a : ℝ, r = (1 - a) * Real.sqrt (2 * f z) → f w = a ^ 2 * f z := by
  have hzR : z ∈ Metric.closedBall (0 : Qa ℝ (Fin n)) R :=
    ball_subset_closedBall ((Metric.ball_subset_ball (by linarith)) hz)
  have hzW := hRW hzR
  have hzS : z ∈ Metric.ball (0 : Qa ℝ (Fin n)) S :=
    (Metric.ball_subset_ball (by linarith)) hz
  let d : ℕ → ℝ := fun k => ((g k).edist p (Φ k z)).toReal
  have hd : Tendsto d atTop (𝓝 (Real.sqrt (2 * f z))) := by
    have aek : Tendsto (fun k => d k ^ 2) atTop (𝓝 (2 * f z)) := by
      convert (aoS.tendsto_at hzW).const_mul 2 using 1
      funext k
      dsimp [d]
      ring
    apply aek.sqrt.congr
    intro k
    exact Real.sqrt_sq ENNReal.toReal_nonneg
  have abo : ∀ᶠ k in atTop, r < d k := hd.eventually (eventually_gt_nhds hrf)
  obtain ⟨N, hN⟩ := eventually_atTop.mp abo
  have aAW (k : ℕ) : ∃ y : M,
      ((g (k + N)).edist (Φ (k + N) z) y).toReal = r ∧
        ((g (k + N)).edist p y).toReal = d (k + N) - r :=
    (g (k + N)).wqY (hc _) p _ hr
      (hN (k + N) (Nat.le_add_left _ _))
  choose y lHP wqZ using aAW
  have bgC (k : ℕ) : ((g (k + N)).edist (q (k + N)) (y k)).toReal < R := by
    let := (g (k + N)).toMetricSpace
    have htri := dist_triangle (q (k + N)) (Φ (k + N) z) (y k)
    change ((g (k + N)).edist (q (k + N)) (y k)).toReal ≤
      ((g (k + N)).edist (q (k + N)) (Φ (k + N) z)).toReal +
        ((g (k + N)).edist (Φ (k + N) z) (y k)).toReal at htri
    rw [ads _ _ hzS, ENNReal.toReal_ofReal (norm_nonneg _), lHP] at htri
    have jte : ‖z‖ < R / 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    linarith
  have fTI (k : ℕ) : y k ∈ (Φ (k + N)).target := by
    rw [htarget]
    exact (ENNReal.lt_ofReal_iff_toReal_lt ((g (k + N)).edist_ne_top _ _)).mpr
      ((bgC k).trans hRS)
  let v : ℕ → Qa ℝ (Fin n) := fun k => (Φ (k + N)).symm (y k)
  have lHQ (k : ℕ) : Φ (k + N) (v k) = y k :=
    (Φ (k + N)).right_inv (fTI k)
  have hvR (k : ℕ) : v k ∈ Metric.closedBall (0 : Qa ℝ (Fin n)) R := by
    have h := ads (k + N) (v k) (by
      rw [← hsource]
      exact (Φ (k + N)).map_target (fTI k))
    rw [lHQ] at h
    have hh := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hh
    have hb := bgC k
    rw [hh] at hb
    simpa only [Metric.mem_closedBall, dist_zero_right] using hb.le
  obtain ⟨w, hw, τ, hτ, bOj⟩ :=
    (isCompact_closedBall (0 : Qa ℝ (Fin n)) R).tendsto_subseq hvR
  let σ : ℕ → ℕ := fun k => τ k + N
  have hσ : StrictMono σ := fun i j hij => Nat.add_lt_add_right (hτ hij) N
  have gpW : Tendsto (v ∘ τ) atTop (𝓝[W] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨bOj, Eventually.of_forall (fun k => hRW (hvR (τ k)))⟩
  have lHR : Ja
      (fun k y => ((g (σ k)).edist (Φ (σ k) z) (Φ (σ k) y)).toReal)
      (fun y => (h.edist z y).toReal) atTop W := by
    have hh := (hdist.comp (fun y : Qa ℝ (Fin n) => (z, y))).mono
      (show W ⊆ (fun y => (z, y)) ⁻¹' (W ×ˢ W) from fun _ hy => ⟨hzW, hy⟩)
    intro A hA
    exact hσ.tendsto_atTop.eventually (hh A hA)
  have wq0 := lHR.tendsto_comp
    (h.aSv z).continuousAt.continuousWithinAt gpW
  have wq1 : Tendsto
      (fun k => ((g (σ k)).edist (Φ (σ k) z) (Φ (σ k) (v (τ k)))).toReal)
      atTop (𝓝 r) := by
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => r) atTop (𝓝 r)) using 1
    funext k
    change ((g (τ k + N)).edist (Φ (τ k + N) z) (Φ (τ k + N) (v (τ k)))).toReal = r
    rw [lHQ, lHP]
  have wq2 : Ja
      (fun k x => ((g (σ k)).edist p (Φ (σ k) x)).toReal ^ 2 / 2) f atTop W := by
    intro A hA
    exact hσ.tendsto_atTop.eventually (aoS A hA)
  have wq3 := wq2.tendsto_comp (hf w (hRW hw)) gpW
  have wq4 : Tendsto
      (fun k => ((g (σ k)).edist p (Φ (σ k) (v (τ k)))).toReal ^ 2 / 2)
      atTop (𝓝 ((Real.sqrt (2 * f z) - r) ^ 2 / 2)) := by
    apply (((hd.comp hσ.tendsto_atTop).sub_const r).pow 2 |>.div_const 2).congr
    intro k
    change (d (τ k + N) - r) ^ 2 / 2 =
      ((g (τ k + N)).edist p (Φ (τ k + N) (v (τ k)))).toReal ^ 2 / 2
    rw [lHQ, wqZ]
  have hvalue := tendsto_nhds_unique wq3 wq4
  refine ⟨w, hw, tendsto_nhds_unique wq0 wq1, hvalue, ?_⟩
  intro a ha
  have hnonneg : 0 ≤ 2 * f z := (Real.sqrt_pos.mp (hr.trans hrf)).le
  rw [hvalue, ha, show Real.sqrt (2 * f z) - (1 - a) * Real.sqrt (2 * f z) =
    a * Real.sqrt (2 * f z) by ring, mul_pow, Real.sq_sqrt hnonneg]
  ring
theorem wqW
    (g : ℕ → RiemannianMetric n M)
    (h : RiemannianMetric n (Qa ℝ (Fin n))) (p : M)
    (Φ : ℕ → Qa ℝ (Fin n) → M)
    {W : Set (Qa ℝ (Fin n))} (f : Qa ℝ (Fin n) → ℝ)
    (hdist : ∀ x ∈ W, ∀ y ∈ W, Tendsto
      (fun k => ((g k).edist (Φ k x) (Φ k y)).toReal)
      atTop (𝓝 ((h.edist x y).toReal)))
    (aoS : ∀ x ∈ W, Tendsto
      (fun k => ((g k).edist p (Φ k x)).toReal ^ 2 / 2) atTop (𝓝 (f x))) :
    ∀ x ∈ W, ∀ y ∈ W,
      |Real.sqrt (2 * f x) - Real.sqrt (2 * f y)| ≤ (h.edist x y).toReal := by
  have hrad (x) (hx : x ∈ W) : Tendsto
      (fun k => ((g k).edist p (Φ k x)).toReal) atTop (𝓝 (Real.sqrt (2 * f x))) := by
    have hs : Tendsto (fun k => ((g k).edist p (Φ k x)).toReal ^ 2)
        atTop (𝓝 (2 * f x)) := by
      convert (aoS x hx).const_mul 2 using 1
      funext k
      ring
    apply hs.sqrt.congr
    intro k
    exact Real.sqrt_sq ENNReal.toReal_nonneg
  intro x hx y hy
  apply le_of_tendsto_of_tendsto ((hrad x hx).sub (hrad y hy) |>.abs) (hdist x hx y hy)
  exact Eventually.of_forall fun k => by
    let := (g k).toMetricSpace
    change |dist p (Φ k x) - dist p (Φ k y)| ≤ dist (Φ k x) (Φ k y)
    simpa only [dist_comm] using abs_dist_sub_le (Φ k x) (Φ k y) p
end PoincareMT.RiemannianMetric
end
end
section
open Filter Metric Set
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace Poincare.air.alU
private theorem wrV
    {X : Type*} [MetricSpace X] [ProperSpace X] (p : X) (x : ℕ → X)
    (alQ : Tendsto (fun i => dist p (x i)) atTop atTop)
    (γ : ℕ → ℝ → X) (hγ0 : ∀ i, γ i 0 = p) (hγ1 : ∀ i, γ i 1 = x i)
    (hγ : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ i s) (γ i t) = |s - t| * dist p (x i))
    (mK : ∀ a : ℝ, 0 < a → ∀ α β : ℝ → X,
      α 0 = p → β 0 = p →
      (∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a,
        dist (α s) (α t) = |s - t|) →
      (∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a,
        dist (β s) (β t) = |s - t|) →
      ∀ s ∈ Icc (0 : ℝ) a,
        (s / a) ^ 2 * dist (α a) (β a) ^ 2 ≤ dist (α s) (β s) ^ 2) :
    ∃ ray : ℝ → X, ray 0 = p ∧
      (∀ s, 0 ≤ s → ∀ t, 0 ≤ t → dist (ray s) (ray t) = |s - t|) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun i => dist (x (σ i)) (ray (dist p (x (σ i)))) /
          dist p (x (σ i))) atTop (𝓝 0) := by
  classical
  let radius : ℕ → ℝ := fun i => dist p (x i)
  let arc : ℕ → ℝ → X := fun i t => γ i (t / radius i)
  have hbase (i : ℕ) : arc i 0 = p := by simp only [arc, zero_div, hγ0]
  have hunit (i : ℕ) (hi : 0 < radius i) :
      ∀ s ∈ Icc (0 : ℝ) (radius i), ∀ t ∈ Icc (0 : ℝ) (radius i),
        dist (arc i s) (arc i t) = |s - t| := by
    intro s hs t ht
    change dist (γ i (s / radius i)) (γ i (t / radius i)) = _
    rw [hγ i (s / radius i)
      ⟨div_nonneg hs.1 hi.le, (div_le_one hi).mpr hs.2⟩ (t / radius i)
      ⟨div_nonneg ht.1 hi.le, (div_le_one hi).mpr ht.2⟩,
      ← sub_div, abs_div, abs_of_pos hi]
    exact div_mul_cancel₀ _ hi.ne'
  have hdist : ∀ s t : Ici (0 : ℝ),
      Tendsto (fun i => dist (arc i s) (arc i t)) atTop (𝓝 |s.val - t.val|) := by
    intro s t
    apply tendsto_const_nhds.congr'
    filter_upwards [alQ.eventually_ge_atTop s.val,
      alQ.eventually_ge_atTop t.val, alQ.eventually_ge_atTop 1] with i hs ht hi
    exact (hunit i (zero_lt_one.trans_le hi) s ⟨s.property, hs⟩ t ⟨t.property, ht⟩).symm
  have hbounded : ∀ t : Ici (0 : ℝ), ∀ᶠ i in (hyperfilter ℕ : Filter ℕ),
      arc i t ∈ closedBall p (t.val + 1) := by
    intro t
    have hlim : Tendsto (fun i => dist (arc i t) p) atTop (𝓝 t.val) := by
      simpa only [hbase, sub_zero, abs_of_nonneg (show 0 ≤ t.val from t.property)] using
        hdist t ⟨0, by simp⟩
    have hbound := hlim.eventually (eventually_lt_nhds (by linarith : t.val < t.val + 1))
    filter_upwards [hbound.filter_mono Nat.hyperfilter_le_atTop] with i hi
    exact hi.le
  have abE : ∀ t : Ici (0 : ℝ), ∃ q : X,
      Tendsto (fun i => arc i t) (hyperfilter ℕ : Filter ℕ) (𝓝 q) := by
    intro t
    obtain ⟨q, _, hq⟩ := (isCompact_closedBall p (t.val + 1)).ultrafilter_le_nhds'
      ((hyperfilter ℕ).map fun i => arc i t) (hbounded t)
    rw [Ultrafilter.coe_map] at hq
    exact ⟨q, hq⟩
  choose limit abE using abE
  have lHW (s t : Ici (0 : ℝ)) : dist (limit s) (limit t) = |s.val - t.val| :=
    tendsto_nhds_unique ((abE s).dist (abE t))
      ((hdist s t).mono_left Nat.hyperfilter_le_atTop)
  have lHX : limit ⟨0, by simp⟩ = p := by
    have hconst : Tendsto (fun i => arc i 0) (hyperfilter ℕ : Filter ℕ) (𝓝 p) := by
      simpa only [hbase] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => p)
          (hyperfilter ℕ : Filter ℕ) (𝓝 p))
    exact tendsto_nhds_unique (abE ⟨0, by simp⟩) hconst
  let ray : ℝ → X := fun t => limit ⟨max t 0, by exact le_max_right t (0 : ℝ)⟩
  have aUc : ray 0 = p := by simpa only [ray, max_self] using lHX
  have acX : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → dist (ray s) (ray t) = |s - t| := by
    intro s hs t ht
    simpa only [ray, max_eq_left hs, max_eq_left ht] using lHW ⟨s, hs⟩ ⟨t, ht⟩
  have hone : MapClusterPt (ray 1) atTop (fun i => arc i 1) := by
    have h := (abE ⟨1, by norm_num⟩).mapClusterPt.mono Nat.hyperfilter_le_atTop
    simpa only [ray, max_eq_left zero_le_one] using h
  obtain ⟨σ, hσ, evE⟩ := hone.tendsto_subseq
  refine ⟨ray, aUc, acX, σ, hσ, ?_⟩
  have yJ : Tendsto (fun i => dist (arc (σ i) 1) (ray 1)) atTop (𝓝 0) := by
    simpa only [dist_self, Function.comp_apply] using
      evE.dist (tendsto_const_nhds (x := ray 1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds yJ
  · exact Eventually.of_forall (fun i => div_nonneg dist_nonneg dist_nonneg)
  · filter_upwards [(alQ.comp hσ.tendsto_atTop).eventually_ge_atTop 1] with i hi
    have hpos : 0 < radius (σ i) := zero_lt_one.trans_le hi
    have h := mK (radius (σ i)) hpos (arc (σ i)) ray (hbase _) aUc
      (hunit _ hpos) (fun s hs t ht => acX s hs.1 t ht.1) 1 ⟨zero_le_one, hi⟩
    have j6 : arc (σ i) (radius (σ i)) = x (σ i) := by
      simp only [arc, div_self hpos.ne', hγ1]
    rw [j6] at h
    have aek : (dist (x (σ i)) (ray (radius (σ i))) / radius (σ i)) ^ 2 ≤
        dist (arc (σ i) 1) (ray 1) ^ 2 := by
      convert h using 1; ring
    exact (sq_le_sq₀ (div_nonneg dist_nonneg hpos.le) dist_nonneg).mp aek
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
theorem pjd
    {n : ℕ} {M : Type*} [Qc M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [Qo M]
    (g : RiemannianMetric n M) (hc : mC g) (p : M) (x : ℕ → M)
    (alQ : Tendsto (fun i => (g.edist p (x i)).toReal) atTop atTop)
    (mK : ∀ a : ℝ, 0 < a → ∀ α β : ℝ → M,
      α 0 = p → β 0 = p →
      (∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a,
        g.edist (α s) (α t) = ENNReal.ofReal |s - t|) →
      (∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a,
        g.edist (β s) (β t) = ENNReal.ofReal |s - t|) →
      ∀ s ∈ Icc (0 : ℝ) a,
        (s / a) ^ 2 * (g.edist (α a) (β a)).toReal ^ 2 ≤
          (g.edist (α s) (β s)).toReal ^ 2) :
    ∃ ray : ℝ → M, ray 0 = p ∧
      (∀ s, 0 ≤ s → ∀ t, 0 ≤ t →
        g.edist (ray s) (ray t) = ENNReal.ofReal |s - t|) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun i => (g.edist (x (σ i))
          (ray ((g.edist p (x (σ i))).toReal))).toReal /
            (g.edist p (x (σ i))).toReal) atTop (𝓝 0) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qv (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : MetricSpace M := EMetricSpace.toMetricSpace g.edist_ne_top
  let : ProperSpace M := ProperSpace.of_isCompact_closedBall_of_le 0 (fun y r hr => by
    have hset : closedBall y r = {z | g.edist y z ≤ ENNReal.ofReal r} := by
      ext z
      change dist z y ≤ r ↔ g.edist y z ≤ ENNReal.ofReal r
      rw [dist_comm]
      exact (edist_le_ofReal hr).symm
    rw [hset]
    exact g.aEl hc y r)
  have aDQ : ∀ i : ℕ, ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = x i ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = |s - t| * dist p (x i) := by
    intro i
    obtain ⟨ε, _, γ, _, hγ0, hγ1, hγ⟩ :=
      g.bzJ hc p (x i)
    refine ⟨γ, hγ0, hγ1, ?_⟩
    intro s hs t ht
    change (g.edist (γ s) (γ t)).toReal = |s - t| * (g.edist p (x i)).toReal
    rw [hγ s hs t ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  choose γ hγ0 hγ1 hγ using aDQ
  obtain ⟨ray, aUc, acX, σ, hσ, hlim⟩ :=
    Poincare.air.alU.wrV
      p x alQ γ hγ0 hγ1 hγ (by
        intro a ha α β hα0 hβ0 hα hβ s hs
        apply mK a ha α β hα0 hβ0
        · intro u hu v hv
          change EDist.edist (α u) (α v) = _
          rw [edist_dist, hα u hu v hv]
        · intro u hu v hv
          change EDist.edist (β u) (β v) = _
          rw [edist_dist, hβ u hu v hv]
        · exact hs)
  refine ⟨ray, aUc, ?_, σ, hσ, hlim⟩
  intro s hs t ht
  change EDist.edist (ray s) (ray t) = _
  rw [edist_dist, acX s hs t ht]
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal
namespace PoincareMT.RiemannianMetric
theorem wuq
    {n m : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (h : RiemannianMetric m (Qa ℝ (Fin m)))
    {f : Qa ℝ (Fin n) → Qa ℝ (Fin m)}
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {C : ℝ≥0} (zO : Jg C f U)
    (hdist : ∀ x ∈ U, ∀ y ∈ U, h.edist (f x) (f y) = g.edist x y) :
    Qy ℝ ∞ f U := by
  intro p hp
  suffices Qr ℝ ∞ f p from this.contDiffWithinAt
  let E := Qa ℝ (Fin n)
  let F := Qa ℝ (Fin m)
  obtain ⟨W, Γ, G, hW, _, _, hΓ, hGW, hGt, a6r, apS⟩ :=
    g.wur hU hp
  have hΓ' : ∀ z ∈ W, g.og (Γ z) (Ioo (-2 : ℝ) 2) ∧
      Γ z 0 = z.1 ∧ Qz (Γ z) z.2 0 ∧ MapsTo (Γ z) (Ioo (-2 : ℝ) 2) U := by
    simpa using hΓ
  have wus : (p, p) ∈ G.target := by simpa using hGt
  have pkz : ∀ z ∈ G.source, G z = (z.1, Γ z 1) := by simpa using a6r
  have iJ : {q : E | (q, p) ∈ G.target} ∈ 𝓝 p :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (G.open_target.mem_nhds wus)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hp) iJ)
  have fef : Jg C f (Metric.ball p r) :=
    zO.mono (fun q hq => (hsub hq).1)
  obtain ⟨q, aV6, fCz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (ne_of_gt (Metric.isOpen_ball.measure_pos (volume : Measure E) ⟨p, Metric.mem_ball_self hr⟩))
    ((ae_restrict_iff' measurableSet_ball).mpr
      (fef.ae_differentiableWithinAt_of_mem (μ := volume)))
  have hqf : Qu ℝ f q := fCz.differentiableAt
    (Metric.isOpen_ball.mem_nhds aV6)
  have hqt : (q, p) ∈ G.target := (hsub aV6).2
  have fO (y : E) (hy : (q, y) ∈ G.target) : (G.symm (q, y)).1 = q := by
    exact congrArg Prod.fst ((pkz _ (G.map_target hy)).symm.trans (G.right_inv hy))
  have j6 (y : E) (hy : (q, y) ∈ G.target) : Γ (q, (G.symm (q, y)).2) 1 = y := by
    have hh := congrArg Prod.snd ((pkz _ (G.map_target hy)).symm.trans (G.right_inv hy))
    have hz : G.symm (q, y) = (q, (G.symm (q, y)).2) := Prod.ext (fO y hy) rfl
    change Γ (G.symm (q, y)) 1 = y at hh
    rw [hz] at hh
    exact hh
  let v₀ : E := (G.symm (q, p)).2
  have hv₀ : (q, v₀) ∈ W := by
    have hh := hGW (G.map_target hqt)
    have hz : G.symm (q, p) = (q, v₀) := Prod.ext (fO p hqt) rfl
    rwa [hz] at hh
  have dlt : ∀ᶠ v : E in 𝓝 v₀, (q, v) ∈ W :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hW.mem_nhds hv₀)
  let H : E → ℝ → F := fun v t => f (Γ (q, v) t)
  have ow : ∀ᶠ v : E in 𝓝 v₀, h.og (H v) (Ioo (-2 : ℝ) 2) := by
    filter_upwards [dlt] with v hv
    exact ((hΓ' _ hv).1.pkA h hdist isOpen_Ioo (hΓ' _ hv).2.2.2).1
  have hzero : (fun v => H v 0) =ᶠ[𝓝 v₀] fun _ => f q := by
    filter_upwards [dlt] with v hv
    simp only [H, (hΓ' _ hv).2.1]
  have abx : (fun v => deriv (H v) 0) =ᶠ[𝓝 v₀] fun v => fderiv ℝ f q v := by
    filter_upwards [dlt] with v hv
    have hdf : HasFDerivAt f (fderiv ℝ f q) (Γ (q, v) 0) := by
      rw [(hΓ' _ hv).2.1]
      exact hqf.hasFDerivAt
    exact (hdf.comp_hasDerivAt 0 (hΓ' _ hv).2.2.1).deriv
  have hHs : Qm (𝓡 n) (𝓡 m) ∞ (fun v => H v 1) v₀ := by
    apply gnS ow (convex_Ioo _ _)
      (by norm_num : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2) (by norm_num : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2)
    · exact contMDiffAt_const.congr_of_eventuallyEq hzero
    · simpa using (fderiv ℝ f q).contDiff.contDiffAt.congr_of_eventuallyEq abx
  let Z : E → E := fun y => (G.symm (q, y)).2
  have hZ : Qr ℝ ∞ Z p :=
    ((apS.contDiffAt (G.open_target.mem_nhds hqt)).comp p
      (contDiffAt_const.prodMk contDiffAt_id)).snd
  have dyZ : Qr ℝ ∞ ((fun v => H v 1) ∘ Z) p := by
    apply ContDiffAt.comp (f := Z) (g := fun v => H v 1) p
    · exact contMDiffAt_iff_contDiffAt.mp hHs
    · exact hZ
  have heq : f =ᶠ[𝓝 p] fun y => H (Z y) 1 := by
    have htarget : ∀ᶠ y : E in 𝓝 p, (q, y) ∈ G.target :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (G.open_target.mem_nhds hqt)
    filter_upwards [htarget] with y hy
    exact congrArg f (j6 y hy).symm
  exact dyZ.congr_of_eventuallyEq heq
theorem ipg
    {n m : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (h : RiemannianMetric m (Qa ℝ (Fin m)))
    {f : Qa ℝ (Fin n) → Qa ℝ (Fin m)}
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (hdist : ∀ x ∈ U, ∀ y ∈ U, h.edist (f x) (f y) = g.edist x y) :
    Qy ℝ ∞ f U := by
  intro p hp
  obtain ⟨V, hV, hpV, hVU, C, zO⟩ := g.wut h hU hdist hp
  exact ((g.wuq h hV zO
    (fun x hx y hy => hdist x (hVU hx) y (hVU hy))).contDiffAt
      (hV.mem_nhds hpV)).contDiffWithinAt
end PoincareMT.RiemannianMetric
end
end
section
set_option maxHeartbeats 800000
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
private theorem woA
    (hC : ai0.{u}) (F : bY n M J)
    (q : ℝ × Qp (𝓡 n) M) (hq : q.1 ∈ interior J) :
    ContinuousAt (fun z : ℝ × Qp (𝓡 n) M =>
      (F.connection z.1).e4 z.2.1 z.2.2 z.2.2) q := by
  apply Poincare.bY.ad8.lG1
    (q := q) (t := Prod.fst) (x := fun z => z.2.1)
    (T := fun t => (F.connection t).v9)
    (fun t => (hC.acO n M (F.metric t) (F.connection t)).2.1)
    (X := fun z (_ : Fin 2) => z.2.2)
  · intro O hO hx X hX
    exact (F.er5 hq
      ((hX 0).contMDiffAt (hO.mem_nhds hx))
      ((hX 1).contMDiffAt (hO.mem_nhds hx))).continuousAt
  · exact continuousAt_fst
  · exact (FiberBundle.continuous_proj (Qa ℝ (Fin n))
      (Qb (𝓡 n))).continuousAt.comp continuousAt_snd
  · intro i
    exact continuousAt_snd
private theorem pil
    [T3Space M] (hC : ai0.{u}) (F : bY n M J)
    (g : RiemannianMetric n M) {a b : ℝ} (hJ : Icc a b ⊆ interior J)
    {K : Set M} (hK : Qn K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x ∈ K,
      ∀ v : Qb (𝓡 n) x,
        |(F.connection t).e4 x v v| ≤ C * g.inner x v v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qv (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Ji M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  let S : Set (Qp (𝓡 n) M) := {q | q.1 ∈ K ∧ ‖q.2‖ = 1}
  have hS : Qn S := Poincare.VectorBundle.kME hK 1
  have hcont : Qj (fun z : ℝ × Qp (𝓡 n) M =>
      (F.connection z.1).e4 z.2.1 z.2.2 z.2.2) (Icc a b ×ˢ S) :=
    fun q hq =>
      (woA hC F q (hJ hq.1)).continuousWithinAt
  obtain ⟨C, bpU⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht x hx v
  obtain ⟨R, hR⟩ := (hC.acO n M (F.metric t) (F.connection t)).2.1.1 x
  have jg (c : ℝ) (w : Qb (𝓡 n) x) :
      (F.connection t).e4 x (c • w) (c • w) =
        c ^ 2 * (F.connection t).e4 x w w := by
    have h := R.map_smul_univ (fun _ : Fin 2 => c) (fun _ => w)
    simp_rw [← hR] at h
    simpa [aO.v9, Fin.prod_univ_two, pow_two] using h
  by_cases hv : v = 0
  · subst v
    have hz := jg 0 (0 : Qb (𝓡 n) x)
    simpa using hz
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    simp [w, norm_smul, norm_inv, inv_mul_cancel₀ hn]
  have hbound := bpU (t, ⟨x, w⟩) ⟨ht, hx, hw⟩
  have aWT : |(F.connection t).e4 x w w| ≤ C := by
    simpa only [Real.norm_eq_abs] using hbound
  have hvw : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hn]
  have hnorm : ‖v‖ ^ 2 = g.inner x v v := (real_inner_self_eq_norm_sq v).symm
  calc
    |(F.connection t).e4 x v v| =
        ‖v‖ ^ 2 * |(F.connection t).e4 x w w| := by
      conv_lhs => rw [hvw, jg]
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ ‖v‖ ^ 2 * max C 0 := mul_le_mul_of_nonneg_left
      (aWT.trans (le_max_left C 0)) (sq_nonneg _)
    _ = max C 0 * g.inner x v v := by rw [hnorm]; ring
private theorem woB
    [T3Space M] (hC : ai0.{u}) (F : bY n M J)
    {a b : ℝ} (hJ : Icc a b ⊆ interior J)
    (hcomplete : mC (F.metric b))
    (m5 : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    (O : M) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ∀ y ∈ (F.metric a).ball O r,
        ((F.metric t).edist O y).toReal ≤ Real.exp (C * |t - s|) *
          ((F.metric s).edist O y).toReal := by
  obtain ⟨C, bdI, hbound⟩ := pil hC F
    (F.metric b) hJ
    ((F.metric b).aEl hcomplete O (3 * r))
  refine ⟨C, bdI, ?_⟩
  intro s hs t ht y hy
  have hab : a ≤ b := hs.1.trans hs.2
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hy' : y ∈ (F.metric s).ball O r :=
    F.c2c hJ O r ha hs hs.1
      (fun τ hτ z _ v => m5 τ hτ z v) hy
  have hO : O ∈ (F.metric s).ball O r := by
    simpa only [RiemannianMetric.ball, mem_ofPred_eq, RiemannianMetric.edist,
      Manifold.riemannianEDist_self] using ENNReal.ofReal_pos.mpr hr
  have hdist := F.er3 (convex_Icc a b)
    (hJ.trans interior_subset) O r C hr hs ht (fun τ hτ z hz v => by
      have hz' : (F.metric b).edist O z ≤ ENNReal.ofReal (3 * r) :=
        (F.c2c hJ O (3 * r) hs hb hs.2
          (fun q hq w _ u => m5 q hq w u) hz).le
      exact (hbound τ hτ z hz' v).trans (mul_le_mul_of_nonneg_left
        (F.jLQ hJ z v
          (fun q hq => m5 q hq z v) hτ hb hτ.2) bdI)) hO hy'
  have woC : (F.metric s).edist O y ≠ ⊤ :=
    ne_top_of_lt (hy'.trans ENNReal.ofReal_lt_top)
  have hfinite : ENNReal.ofReal (Real.exp (C * |t - s|)) *
      (F.metric s).edist O y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top woC
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
    ENNReal.toReal_mono hfinite hdist
theorem pie
    [T3Space M] (hC : ai0.{u}) (F : bY n M J)
    {a b : ℝ} (hJ : Icc a b ⊆ interior J)
    (hcomplete : mC (F.metric b))
    (m5 : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    (O : M) {p : ℝ × M} (hp : p.1 ∈ Icc a b)
    (hfinite : (F.metric a).edist O p.2 ≠ ⊤) :
    ContinuousWithinAt
      (fun q : ℝ × M => ((F.metric q.1).edist O q.2).toReal)
      (Icc a b ×ˢ univ) p := by
  let r := ((F.metric a).edist O p.2).toReal + 1
  have hr : 0 < r := by dsimp only [r]; positivity
  have a5s : ((F.metric a).edist O p.2).toReal < r := lt_add_one _
  obtain ⟨C, _, acM⟩ := woB hC F hJ
    hcomplete m5 O hr
  have iJ : ∀ᶠ q : ℝ × M in 𝓝 p, q.2 ∈ (F.metric a).ball O r := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    let : Qv (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) :=
      ⟨⟨(F.metric a).inner, (F.metric a).toContinuousRiemannianMetric.continuous,
        fun _ _ _ => rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    have hbase : (F.metric a).edist O p.2 < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal hfinite]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr a5s
    have hcont : ContinuousAt
        (fun q : ℝ × M => (F.metric a).edist O q.2) p :=
      (continuous_const.edist continuous_snd).continuousAt
    exact hcont.eventually_lt_const hbase
  let D : ℝ × M → ℝ := fun q => ((F.metric p.1).edist O q.2).toReal
  let E : ℝ × M → ℝ := fun q => Real.exp (C * |q.1 - p.1|)
  have lbj : (F.metric p.1).edist O p.2 ≠ ⊤ := by
    have hbase : p.2 ∈ (F.metric a).ball O r := by
      change (F.metric a).edist O p.2 < ENNReal.ofReal r
      rw [← ENNReal.ofReal_toReal hfinite]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr a5s
    have hball := F.c2c hJ O r
      (show a ∈ Icc a b from ⟨le_rfl, hp.1.trans hp.2⟩) hp hp.1
      (fun τ hτ z _ v => m5 τ hτ z v) hbase
    exact ne_top_of_lt (hball.trans ENNReal.ofReal_lt_top)
  have hD : ContinuousAt D p :=
    (PoincareMT.RiemannianMetric.ph1
      (F.metric p.1) O p.2 lbj).comp continuousAt_snd
  have hE : Continuous E := by dsimp only [E]; fun_prop
  have j4 : Tendsto (fun q => E q * D q) (𝓝[Icc a b ×ˢ univ] p)
      (𝓝 (((F.metric p.1).edist O p.2).toReal)) := by
    convert (hE.continuousAt.mul hD).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[Icc a b ×ˢ univ] p ≤ 𝓝 p) using 1 <;>
      first | rfl | simp [E, D]
  have jG : Tendsto (fun q => (E q)⁻¹ * D q) (𝓝[Icc a b ×ˢ univ] p)
      (𝓝 (((F.metric p.1).edist O p.2).toReal)) := by
    convert ((hE.continuousAt.inv₀ (Real.exp_ne_zero _)).mul hD).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[Icc a b ×ˢ univ] p ≤ 𝓝 p) using 1 <;>
      first | rfl | simp [E, D]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' jG j4
  · filter_upwards [self_mem_nhdsWithin, iJ.filter_mono nhdsWithin_le_nhds] with q hq hqy
    apply (inv_mul_le_iff₀ (Real.exp_pos _)).mpr
    simpa only [E, D, abs_sub_comm p.1 q.1] using
      acM q.1 hq.1 p.1 hp q.2 hqy
  · filter_upwards [self_mem_nhdsWithin, iJ.filter_mono nhdsWithin_le_nhds] with q hq hqy
    exact acM p.1 hp q.1 hq.1 q.2 hqy
theorem woD
    [T3Space M] (hC : kD.{u}) (F : bY n M J)
    {a b : ℝ} (hJ : Icc a b ⊆ interior J)
    (hcomplete : mC (F.metric b))
    (m5 : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    (O : M) {K : Set M}
    (hfinite : ∀ y ∈ K, (F.metric a).edist O y ≠ ⊤) :
    Qj
      (fun p : ℝ × M => ((F.metric p.1).edist O p.2).toReal)
      (Icc a b ×ˢ K) := by
  intro p hp
  exact (pie hC F hJ
    hcomplete m5 O hp.1 (hfinite p.2 hp.2)).mono
    (Set.prod_mono (fun _ h => h) (fun _ _ => mem_univ _))
theorem lG6
    [T3Space M] (hC : ai0.{u}) (F : bY n M J)
    {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ interior J)
    (hcomplete : mC (F.metric b))
    (m5 : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    (O q : M) (hq : (F.metric b).edist O q ≠ ⊤)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (F.metric t).edist O q ≠ ⊤ := by
  let R := ((F.metric b).edist O q).toReal + 1
  have hR : 0 < R := by
    dsimp only [R]
    positivity
  have aV6 : q ∈ (F.metric b).ball O R := by
    change (F.metric b).edist O q < ENNReal.ofReal R
    rw [← ENNReal.ofReal_toReal hq]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr (by dsimp [R]; linarith)
  have fTy : O ∈ (F.metric b).ball O R := by
    simpa only [RiemannianMetric.ball, mem_ofPred_eq, RiemannianMetric.edist,
      Manifold.riemannianEDist_self] using ENNReal.ofReal_pos.mpr hR
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  obtain ⟨C, bdI, hbound⟩ := pil
    hC F (F.metric b) hJ
      ((F.metric b).aEl hcomplete O (3 * R))
  have hdist := F.er3 (convex_Icc a b)
    (hJ.trans interior_subset) O R C hR hb ht (fun τ hτ z hz v => by
      have hz' : (F.metric b).edist O z ≤ ENNReal.ofReal (3 * R) := hz.le
      exact (hbound τ hτ z hz' v).trans (mul_le_mul_of_nonneg_left
        (F.jLQ hJ z v
          (fun σ hσ => m5 σ hσ z v) hτ hb hτ.2) bdI)) fTy aV6
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq) hdist
theorem wnN
    [T3Space M] (hC : kD.{u}) (F : bY n M J)
    {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ interior J)
    (hcomplete : mC (F.metric b))
    (m5 : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    (O : M) {r : ℝ} (_hr : 0 < r) :
    Qj
      (fun p : ℝ × M => ((F.metric p.1).edist O p.2).toReal)
      (Icc a b ×ˢ {q | (F.metric b).edist O q ≤ ENNReal.ofReal r}) := by
  apply woD hC F hJ
    hcomplete m5 O
  intro y hy
  have hy' : (F.metric b).edist O y ≤ ENNReal.ofReal r := hy
  have dld : (F.metric b).edist O y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy'
  exact lG6 hC F hab hJ hcomplete m5 O y
    dld ⟨le_rfl, hab⟩
end PoincareMT.bY
end
section
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Bundle
namespace PoincareMT.o6h
open gr4
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "I" => 𝓡 n
theorem v4l
    (V : (x : M) → Qb I x)
    (hV : Qg I ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, V x⟩ : Qp I M))) :
    ∃ T : ℝ, 0 < T ∧ ∃ dQ : ℝ → Qs I I M M ∞,
      dQ 0 = Diffeomorph.refl I M ∞ ∧
      (∀ t ∈ Ioo (-T) T, dQ (-t) = (dQ t).symm) ∧
      Qf (𝓘(ℝ, ℝ).prod I) I ∞
        (fun q : ℝ × M => dQ q.1 q.2) (Ioo (-T) T ×ˢ univ) ∧
      ∀ t ∈ Ioo (-T) T, ∀ x : M,
        Jb 𝓘(ℝ, ℝ) I (fun s => dQ s x) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (dQ t x))) := by
  classical
  obtain ⟨U, _, hU, eps, oQ, alpha, hzero, aak, hsmooth⟩ :=
    vRw V hV (isCompact_univ : Qn (univ : Set M))
  have hall (x : M) : x ∈ U := hU (mem_univ x)
  let T : ℝ := eps / 2
  have hT : 0 < T := by dsimp only [T]; positivity
  have kL : Ioo (-T) T ⊆ Ioo (-eps) eps :=
    Ioo_subset_Ioo (by dsimp only [T]; linarith) (by dsimp only [T]; linarith)
  have hneg {t : ℝ} (ht : t ∈ Ioo (-T) T) : -t ∈ Ioo (-T) T :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hV1 : Qg I ((𝓡 n).prod 𝓘(ℝ, E)) 1
      (fun x => (⟨x, V x⟩ : TangentBundle I M)) := hV.of_le (by simp)
  have nT (t : ℝ) (ht : t ∈ Ioo (-eps) eps) :
      Qg I I ∞ (fun x => alpha (x, t)) := by
    rw [← contMDiffOn_univ]
    exact hsmooth.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun x _ => ⟨hall x, ht⟩)
  let family (t : ℝ) (ht : t ∈ Ioo (-T) T) : Qs I I M M ∞ :=
    { toEquiv :=
        { toFun := fun x => alpha (x, t)
          invFun := fun x => alpha (x, -t)
          left_inv := fun x => jHH hV1 oQ hzero aak
            (hall x) ht (hall _)
          right_inv := fun x => by
            simpa only [neg_neg] using
              jHH hV1 oQ hzero aak (hall x) (hneg ht) (hall _) }
      contMDiff_toFun := nT t (kL ht)
      contMDiff_invFun := nT (-t) (kL (hneg ht)) }
  let dQ : ℝ → Qs I I M M ∞ := fun t =>
    if ht : t ∈ Ioo (-T) T then family t ht else Diffeomorph.refl I M ∞
  have aaV (t : ℝ) (ht : t ∈ Ioo (-T) T) (x : M) : dQ t x = alpha (x, t) := by
    simp only [dQ, dif_pos ht]
    rfl
  have dmJ (t : ℝ) (ht : t ∈ Ioo (-T) T) (x : M) :
      (dQ t).symm x = alpha (x, -t) := by
    simp only [dQ, dif_pos ht]
    rfl
  refine ⟨T, hT, dQ, ?_, ?_, ?_, ?_⟩
  · apply Diffeomorph.ext
    intro x
    rw [aaV 0 ⟨neg_lt_zero.mpr hT, hT⟩]
    exact hzero x (hall x)
  · intro t ht
    apply Diffeomorph.ext
    intro x
    rw [aaV (-t) (hneg ht), dmJ t ht]
  · have hsm : Qf (𝓘(ℝ, ℝ).prod I) I ∞
        (fun q : ℝ × M => alpha (q.2, q.1)) (Ioo (-T) T ×ˢ univ) :=
      hsmooth.comp (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn
        (fun q hq => ⟨hall q.2, kL hq.1⟩)
    exact hsm.congr (fun q hq => aaV q.1 hq.1 q.2)
  · intro t ht x
    have htf := kL ht
    have hd := ((aak x (hall x)) t htf).hasMFDerivAt
      (Ioo_mem_nhds htf.1 htf.2)
    have heq : (fun s => dQ s x) =ᶠ[𝓝 t] (fun s => alpha (x, s)) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) (fun s hs => aaV s hs x)
    dsimp only at hd
    rw [← aaV t ht x] at hd
    exact hd.congr_of_eventuallyEq heq
section v4m
variable {iota : Type*} [Fintype iota]
def d90 (dQ : iota → ℝ → Qs I I M M ∞) :
    List iota → (iota → ℝ) → Qs I I M M ∞
  | [], _ => Diffeomorph.refl I M ∞
  | i :: is, p => (dQ i (p i)).trans (d90 dQ is p)
theorem v4n (dQ : iota → ℝ → Qs I I M M ∞)
    (hzero : ∀ i, dQ i 0 = Diffeomorph.refl I M ∞) (is : List iota) :
    d90 dQ is 0 = Diffeomorph.refl I M ∞ := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [d90, Pi.zero_apply, hzero, ih, Diffeomorph.refl_trans]
theorem v4o [DecidableEq iota]
    (dQ : iota → ℝ → Qs I I M M ∞)
    (hzero : ∀ i, dQ i 0 = Diffeomorph.refl I M ∞)
    (is : List iota) (i : iota) (hi : i ∉ is) (t : ℝ) :
    d90 dQ is (Pi.single i t) = Diffeomorph.refl I M ∞ := by
  induction is with
  | nil => rfl
  | cons j is ih =>
    have hji : j ≠ i := fun h => hi (by simp [h])
    have hnot : i ∉ is := fun h => hi (List.mem_cons_of_mem _ h)
    simp only [d90, Pi.single_eq_of_ne hji, hzero, ih hnot, Diffeomorph.refl_trans]
theorem v4p [DecidableEq iota]
    (dQ : iota → ℝ → Qs I I M M ∞)
    (hzero : ∀ i, dQ i 0 = Diffeomorph.refl I M ∞)
    (is : List iota) (hnodup : is.Nodup) (i : iota) (hi : i ∈ is) (t : ℝ) :
    d90 dQ is (Pi.single i t) = dQ i t := by
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    obtain ⟨hj, htail⟩ := List.nodup_cons.mp hnodup
    by_cases hji : j = i
    · subst j
      simp only [d90, Pi.single_eq_same,
        v4o dQ hzero is i hj t, Diffeomorph.trans_refl]
    · have hmem : i ∈ is := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      simp only [d90, Pi.single_eq_of_ne hji, hzero,
        ih htail hmem, Diffeomorph.refl_trans]
theorem v4q
    (dQ : iota → ℝ → Qs I I M M ∞) (S : Set (iota → ℝ))
    (aaV : ∀ i, Qf (𝓘(ℝ, iota → ℝ).prod I) I ∞
      (fun q : (iota → ℝ) × M => dQ i (q.1 i) q.2) (S ×ˢ univ))
    (is : List iota) :
    Qf (𝓘(ℝ, iota → ℝ).prod I) I ∞
      (fun q : (iota → ℝ) × M => d90 dQ is q.1 q.2) (S ×ˢ univ) := by
  induction is with
  | nil => exact contMDiff_snd.contMDiffOn
  | cons i is ih =>
    exact ih.comp (contMDiff_fst.contMDiffOn.prodMk (aaV i))
      (fun q hq => ⟨hq.1, mem_univ _⟩)
theorem v4r
    (dQ : iota → ℝ → Qs I I M M ∞) (S : Set (iota → ℝ))
    (aaV : ∀ i, Qf (𝓘(ℝ, iota → ℝ).prod I) I ∞
      (fun q : (iota → ℝ) × M => (dQ i (q.1 i)).symm q.2) (S ×ˢ univ))
    (is : List iota) :
    Qf (𝓘(ℝ, iota → ℝ).prod I) I ∞
      (fun q : (iota → ℝ) × M => (d90 dQ is q.1).symm q.2) (S ×ˢ univ) := by
  induction is with
  | nil => exact contMDiff_snd.contMDiffOn
  | cons i is ih =>
    exact (aaV i).comp (contMDiff_fst.contMDiffOn.prodMk ih)
      (fun q hq => ⟨hq.1, mem_univ _⟩)
def gCn (T : iota → ℝ) : Set (iota → ℝ) :=
  {p | ∀ i, p i ∈ Ioo (-T i) (T i)}
theorem v4s (T : iota → ℝ) : IsOpen (gCn T) := by
  have heq : gCn T = ⋂ i, (fun p : iota → ℝ => p i) ⁻¹' Ioo (-T i) (T i) := by
    ext p
    simp only [gCn, mem_setOf_eq, mem_iInter, mem_preimage]
  rw [heq]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))
theorem v4t {T : iota → ℝ} (hT : ∀ i, 0 < T i) :
    0 ∈ gCn T := fun i => ⟨neg_lt_zero.mpr (hT i), hT i⟩
theorem o9j
    (dQ : iota → ℝ → Qs I I M M ∞) (T : iota → ℝ)
    (aaV : ∀ i, Qf (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => dQ i q.1 q.2) (Ioo (-T i) (T i) ×ˢ univ)) (i : iota) :
    Qf (𝓘(ℝ, iota → ℝ).prod I) I ∞
      (fun q : (iota → ℝ) × M => dQ i (q.1 i) q.2) (gCn T ×ˢ univ) := by
  have heval : Qg (𝓘(ℝ, iota → ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : (iota → ℝ) × M => q.1 i) :=
    (contDiff_apply ℝ ℝ i).contMDiff.comp contMDiff_fst
  exact (aaV i).comp (heval.prodMk contMDiff_snd).contMDiffOn
    (fun q hq => ⟨hq.1 i, mem_univ _⟩)
end v4m
theorem v4u (k : ℕ)
    (V : Fin k → (x : M) → Qb I x)
    (hV : ∀ i, Qg I ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, V i x⟩ : Qp I M))) :
    ∃ U : Set (Fin k → ℝ), IsOpen U ∧ 0 ∈ U ∧
      ∃ dQ : (Fin k → ℝ) → Qs I I M M ∞,
        dQ 0 = Diffeomorph.refl I M ∞ ∧
        Qf (𝓘(ℝ, Fin k → ℝ).prod I) I ∞
          (fun q : (Fin k → ℝ) × M => dQ q.1 q.2) (U ×ˢ univ) ∧
        Qf (𝓘(ℝ, Fin k → ℝ).prod I) I ∞
          (fun q : (Fin k → ℝ) × M => (dQ q.1).symm q.2) (U ×ˢ univ) ∧
        ∀ (i : Fin k) (x : M), Jb 𝓘(ℝ, ℝ) I
          (fun t => dQ (Pi.single i t) x) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V i x)) := by
  classical
  choose T hT psi hzero hinv hsmooth hderiv using
    fun i => v4l (V i) (hV i)
  have jqE (i : Fin k) : Qf (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (psi i q.1).symm q.2) (Ioo (-T i) (T i) ×ˢ univ) := by
    have hneg : Qg (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => -q.1) := contDiff_neg.contMDiff.comp contMDiff_fst
    have hh := (hsmooth i).comp (hneg.prodMk contMDiff_snd).contMDiffOn
      (fun q (hq : q ∈ Ioo (-T i) (T i) ×ˢ (univ : Set M)) =>
        ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, mem_univ _⟩)
    exact hh.congr (fun q hq => congrArg (fun f : Qs I I M M ∞ => f q.2)
      (hinv i q.1 hq.1).symm)
  let dQ := d90 psi (List.finRange k)
  refine ⟨gCn T, v4s T, v4t hT,
    dQ, v4n psi hzero _,
    v4q psi _ (o9j psi T hsmooth) _,
    v4r psi _
      (o9j (fun i t => (psi i t).symm) T jqE) _, ?_⟩
  intro i x
  have heq : (fun t => dQ (Pi.single i t) x) = fun t => psi i t x := by
    funext t
    rw [show dQ (Pi.single i t) = psi i t from
      v4p psi hzero _ (List.nodup_finRange k) i (List.mem_finRange i) t]
  rw [heq]
  have hd := hderiv i 0 ⟨neg_lt_zero.mpr (hT i), hT i⟩ x
  rw [hzero i] at hd
  exact hd
theorem v4v {k : ℕ} (f : (Fin k → ℝ) → M)
    (e : (Fin k → ℝ) →L[ℝ] E)
    (hf : Qw 𝓘(ℝ, Fin k → ℝ) I f 0)
    (mJ : ∀ i : Fin k, Jb 𝓘(ℝ, ℝ) I
      (fun t => f (Pi.single i t)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (e (Pi.single i 1)))) :
    Jb 𝓘(ℝ, Fin k → ℝ) I f 0 e := by
  have heq : mfderiv 𝓘(ℝ, Fin k → ℝ) I f 0 = e := by
    have hlin : (mfderiv 𝓘(ℝ, Fin k → ℝ) I f 0).toLinearMap = e.toLinearMap := by
      apply (Pi.basisFun ℝ (Fin k)).ext
      intro i
      let L : ℝ →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.single ℝ (fun _ => ℝ) i
      have af9 : Jb 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin k → ℝ)
          (fun t => Pi.single i t) 0 L := L.hasFDerivAt.hasMFDerivAt
      have hchain : Jb 𝓘(ℝ, ℝ) I (fun t => f (Pi.single i t)) 0
          ((mfderiv 𝓘(ℝ, Fin k → ℝ) I f 0).comp L) := by
        have h0 : Pi.single i (0 : ℝ) = (0 : Fin k → ℝ) := by simp
        have hd : Jb 𝓘(ℝ, Fin k → ℝ) I f (Pi.single i 0)
            (mfderiv 𝓘(ℝ, Fin k → ℝ) I f 0) := by
          rw [h0]
          exact hf.hasMFDerivAt
        exact hd.comp 0 af9
      have hcomp := hchain.mfderiv.symm.trans (mJ i).mfderiv
      have hv := congrArg (fun A : ℝ →L[ℝ] E => A 1) hcomp
      change mfderiv 𝓘(ℝ, Fin k → ℝ) I f 0 (Pi.single i 1) =
        (1 : ℝ) • e (Pi.single i 1) at hv
      rw [Pi.basisFun_apply]
      change mfderiv 𝓘(ℝ, Fin k → ℝ) I f 0 (Pi.single i 1) = e (Pi.single i 1)
      exact hv.trans (one_smul ℝ _)
    ext p
    exact congrArg (fun L : (Fin k → ℝ) →ₗ[ℝ] Qb I (f 0) => L p) hlin
  rw [← heq]
  exact hf.hasMFDerivAt
theorem v4w (x : M) :
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ 0 ∈ U ∧
      ∃ dQ : (Fin n → ℝ) → Qs I I M M ∞,
        dQ 0 = Diffeomorph.refl I M ∞ ∧
        Qf (𝓘(ℝ, Fin n → ℝ).prod I) I ∞
          (fun q : (Fin n → ℝ) × M => dQ q.1 q.2) (U ×ˢ univ) ∧
        Qf (𝓘(ℝ, Fin n → ℝ).prod I) I ∞
          (fun q : (Fin n → ℝ) × M => (dQ q.1).symm q.2) (U ×ˢ univ) ∧
        Jb 𝓘(ℝ, Fin n → ℝ) I (fun p => dQ p x) 0
          ((anS.boQ x x (mem_chart_source E x)).equivFunL.symm :
            (Fin n → ℝ) →L[ℝ] Qb I x) := by
  classical
  let C : doU.cbu (n := n) x ({x} : Set M) :=
    Classical.choice (doU.lAv x isCompact_singleton
      (by intro y hy; simpa only [mem_singleton_iff.mp hy] using mem_chart_source E x))
  have jh : C.eta x = 1 := (C.dSH x (mem_singleton x)).eq_of_nhds
  have hx : x ∈ tsupport C.eta := subset_tsupport C.eta (by simp [Function.mem_support, jh])
  have aaL (i : Fin n) : C.field i x =
      anS.boQ x x (mem_chart_source E x) i :=
    ((C.cSb (C.cSc x hx) i).eq_of_nhds).trans
      (anS.bMh x x (mem_chart_source E x) i)
  obtain ⟨U, hU, h0, dQ, bi2, aaV, dmJ, mJ⟩ :=
    v4u n (fun i => C.field i) (fun i => (C.field i).contMDiff)
  refine ⟨U, hU, h0, dQ, bi2, aaV, dmJ, ?_⟩
  have sO : Qf 𝓘(ℝ, Fin n → ℝ) I ∞ (fun p => dQ p x) U :=
    aaV.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun p hp => ⟨hp, mem_univ x⟩)
  apply v4v (fun p => dQ p x)
    ((anS.boQ x x (mem_chart_source E x)).equivFunL.symm :
      (Fin n → ℝ) →L[ℝ] Qb I x)
    ((sO.contMDiffAt (hU.mem_nhds h0)).mdifferentiableAt (by simp))
  intro i
  have hb : ((anS.boQ x x (mem_chart_source E x)).equivFunL.symm :
        (Fin n → ℝ) →L[ℝ] Qb I x) (Pi.single i 1) =
      anS.boQ x x (mem_chart_source E x) i := by
    change (anS.boQ x x (mem_chart_source E x)).equivFun.symm
      (Pi.single i 1) = _
    simp [Module.Basis.equivFun_symm_apply, Pi.single_apply]
  convert! mJ i x using 1
  congr 1
  exact hb.trans (aaL i).symm
theorem vWr (x : M) :
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ 0 ∈ U ∧
      ∃ dQ : (Fin n → ℝ) → Qs I I M M ∞,
        dQ 0 = Diffeomorph.refl I M ∞ ∧
        Qf (𝓘(ℝ, Fin n → ℝ).prod I) I ∞
          (fun q : (Fin n → ℝ) × M => dQ q.1 q.2) (U ×ˢ univ) ∧
        Qf (𝓘(ℝ, Fin n → ℝ).prod I) I ∞
          (fun q : (Fin n → ℝ) × M => (dQ q.1).symm q.2) (U ×ˢ univ) ∧
        ∃ inv : E → (Fin n → ℝ),
          Qr ℝ ∞ inv (extChartAt I x x) ∧
          inv (extChartAt I x x) = 0 ∧
          ∀ᶠ y in 𝓝 (extChartAt I x x),
            inv y ∈ U ∧ dQ (inv y) x = (extChartAt I x).symm y := by
  obtain ⟨U, hU, h0, dQ, bi2, aaV, dmJ, hder⟩ :=
    v4w (n := n) x
  let e := extChartAt I x
  let A := (anS.boQ x x (mem_chart_source E x)).equivFunL.symm.trans
    (anS.doV x x (mem_chart_source E x))
  let f : (Fin n → ℝ) → E := fun p => e (dQ p x)
  have jJB : dQ 0 x = x := by rw [bi2]; rfl
  have sO : Qm 𝓘(ℝ, Fin n → ℝ) I ∞ (fun p => dQ p x) 0 :=
    (aaV.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun p hp => ⟨hp, mem_univ x⟩)).contMDiffAt (hU.mem_nhds h0)
  have lC : Qm I 𝓘(ℝ, E) ∞ e (dQ 0 x) := by
    rw [jJB]
    exact contMDiffAt_extChartAt
  have hf : Qr ℝ ∞ f 0 := (lC.comp 0 sO).contDiffAt
  have v4x : Jb I 𝓘(ℝ, E) e (dQ 0 x)
      (anS.doV x x (mem_chart_source E x) :
        Qb I x →L[ℝ] E) := by
    rw [jJB, anS.gBG]
    have hm : Qw I 𝓘(ℝ, E) e x :=
      mdifferentiableAt_extChartAt (mem_chart_source E x)
    exact hm.hasMFDerivAt
  have hf' : HasFDerivAt f (A : (Fin n → ℝ) →L[ℝ] E) 0 := by
    exact (v4x.comp 0 hder).hasFDerivAt
  have hf0 : f 0 = e x := by dsimp only [f]; rw [jJB]
  let inv := hf.localInverse hf' (by simp)
  have hinv : Qr ℝ ∞ inv (e x) := by
    rw [← hf0]
    exact hf.to_localInverse hf' (by simp)
  have eRC : inv (e x) = 0 := by
    rw [← hf0]
    exact hf.localInverse_apply_image hf' (by simp)
  have htend : Tendsto inv (𝓝 (e x)) (𝓝 0) := by
    simpa only [eRC] using hinv.continuousAt.tendsto
  have hpoint : Tendsto (fun y => dQ (inv y) x) (𝓝 (e x)) (𝓝 x) := by
    simpa only [jJB, Function.comp_def] using sO.continuousAt.tendsto.comp htend
  have hright : ∀ᶠ y in 𝓝 (e x), f (inv y) = y := by
    rw [← hf0]
    exact (hf.hasStrictFDerivAt' hf' (by simp)).eventually_right_inverse
  refine ⟨U, hU, h0, dQ, bi2, aaV, dmJ, inv, hinv, eRC, ?_⟩
  filter_upwards [htend (hU.mem_nhds h0),
    hpoint (show e.source ∈ 𝓝 x from extChartAt_source_mem_nhds x), hright]
      with y hyU lBX hy
  refine ⟨hyU, ?_⟩
  calc
    dQ (inv y) x = e.symm (e (dQ (inv y) x)) := (e.left_inv lBX).symm
    _ = e.symm y := congrArg e.symm hy
end PoincareMT.o6h
end
end
section
set_option maxHeartbeats 1200000
noncomputable section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bI6
open aw8 doU anS
  dCZ
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {iota aXm : Type*} [Fintype iota]
def fi7 (c : M → ℝ) (hc : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ c)
    (terms : List (baP (n := n) (M := M) (iota := iota))) :
    List (baP (n := n) (M := M) (iota := iota)) :=
  terms.map (fun t => {
    coefficient := fun x => c x * t.coefficient x
    smooth := by
      exact hc.mul (g := t.coefficient) t.smooth
    word := t.word })
theorem vYV (F : iota → akQ (n := n) (M := M))
    (c : M → ℝ) (hc : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ c)
    (terms : List (baP (n := n) (M := M) (iota := iota)))
    (f : M → ℝ) (x : M) :
    aUE F (fi7 c hc terms) f x = c x * aUE F terms f x := by
  induction terms with
  | nil => simp [fi7]
  | cons t terms ih =>
    change (c x * t.coefficient x) * aiC F t.word f x +
      aUE F (fi7 c hc terms) f x =
        c x * (t.coefficient x * aiC F t.word f x + aUE F terms f x)
    rw [ih]
    ring
theorem lAZ {α : Type*}
    (F : iota → akQ (n := n) (M := M)) (l : List α)
    (terms : α → List (baP (n := n) (M := M) (iota := iota)))
    (f : M → ℝ) (x : M) :
    aUE F (l.flatMap terms) f x =
      (l.map (fun a => aUE F (terms a) f x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ilN, ih]
    rfl
variable (F : iota → akQ (n := n) (M := M))
  (coefficient : aXm → iota → M → ℝ)
  (aB6 : ∀ a i, Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (coefficient a i))
def fRt (a : aXm)
    (terms : List (baP (n := n) (M := M) (iota := iota))) :
    List (baP (n := n) (M := M) (iota := iota)) :=
  Finset.univ.toList.flatMap (fun i => fi7 (coefficient a i) (aB6 a i)
    (cR8 F i terms))
theorem o7d (a : aXm)
    (terms : List (baP (n := n) (M := M) (iota := iota)))
    {k : ℕ} (h : ∀ t ∈ terms, t.word.length ≤ k) :
    ∀ t ∈ fRt F coefficient aB6 a terms, t.word.length ≤ k + 1 := by
  intro t ht
  obtain ⟨i, _, ht⟩ := List.mem_flatMap.mp ht
  dsimp only [fi7] at ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact jIG F i terms h s hs
theorem o7e
    (V : aXm → akQ (n := n) (M := M))
    (hV : ∀ a x, V a x = ∑ i, coefficient a i x • F i x)
    (a : aXm) (terms : List (baP (n := n) (M := M) (iota := iota)))
    {f : M → ℝ} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    aUE F (fRt F coefficient aB6 a terms) f x =
      ae1 (V a) (aUE F terms f) x := by
  simp only [fRt, lAZ, vYV,
    jIH F _ _ hf, Finset.sum_map_toList]
  change (∑ i, coefficient a i x * ae1 (F i) (aUE F terms f) x) =
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (aUE F terms f) x (V a x)
  rw [hV a x, map_sum]
  simp only [map_smul, ae1]
  rfl
def fRA : List aXm → List (baP (n := n) (M := M) (iota := iota))
  | [] => [⟨fun _ => 1, contMDiff_const, []⟩]
  | a :: w => fRt F coefficient aB6 a
      (fRA w)
theorem vWU (w : List aXm) :
    ∀ t ∈ fRA F coefficient aB6 w, t.word.length ≤ w.length := by
  induction w with
  | nil =>
    intro t ht
    have ht' : t = ⟨fun _ => 1, contMDiff_const, []⟩ := List.mem_singleton.mp ht
    subst t
    exact le_rfl
  | cons a w ih => exact o7d F coefficient aB6 a _ ih
theorem vWV
    (V : aXm → akQ (n := n) (M := M))
    (hV : ∀ a x, V a x = ∑ i, coefficient a i x • F i x)
    (w : List aXm) {f : M → ℝ} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    aUE F (fRA F coefficient aB6 w) f x =
      aiC V w f x := by
  induction w generalizing x with
  | nil => simp [fRA]
  | cons a w ih =>
    rw [fRA, o7e F coefficient aB6 V hV _ _ hf]
    exact congrArg (fun g : M → ℝ => ae1 (V a) g x) (funext ih)
section Compatible
variable [T2Space M] [CompactSpace M] {p : M} {K : Set M} (C : cbu (n := n) p K)
def aYa : Fin n ⊕ iota → akQ (n := n) (M := M) :=
  Sum.elim C.field F
def gB1 (g0 : RiemannianMetric n M) : (Fin n ⊕ iota) → iota → M → ℝ := by
  classical
  exact Sum.elim (C.fRO g0 F) (fun a i _ => if a = i then 1 else 0)
theorem lA0 (g0 : RiemannianMetric n M)
    (a : Fin n ⊕ iota) (i : iota) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (gB1 F C g0 a i) := by
  cases a with
  | inl a => exact C.lAS g0 F a i
  | inr a => exact contMDiff_const
theorem vYW (g0 : RiemannianMetric n M)
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x),
      (∑ i, g0.inner x (F i x) v • F i x) = v) (a : Fin n ⊕ iota) (x : M) :
    aYa F C a x = ∑ i, gB1 F C g0 a i x • F i x := by
  classical
  cases a with
  | inl a => exact C.lAT g0 F hF a x
  | inr a => simp [aYa, gB1]
end Compatible
section vYX
variable [T2Space M] [CompactSpace M] {p : M} {K : Set M} (C : cbu (n := n) p K)
def b6p (g0 : RiemannianMetric n M) (V : akQ (n := n) (M := M))
    (i : Fin n) (x : M) : ℝ :=
  ∑ k, (C.matrix g0 x)⁻¹ i k * g0.inner x (C.field k x) (V x)
theorem jII (g0 : RiemannianMetric n M)
    (V : akQ (n := n) (M := M)) (i : Fin n) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (b6p C g0 V i) := by
  apply contMDiff_finsetSum
  intro k _
  exact (lz6 (C.matrix g0) (C.gBU g0)
    (fun x => ((C.matrix g0 x).isUnit_iff_isUnit_det.mp
      (C.fjl g0 x).isUnit).ne_zero) i k).mul
    (cmL (cIX g0) (C.field k) V)
theorem lA1 (g0 : RiemannianMetric n M)
    (V : akQ (n := n) (M := M)) {x : M} (hx : x ∈ K) (i : Fin n) :
    b6p C g0 V i x =
      (boQ p x (C.b6n (C.cSe hx))).repr (V x) i := by
  let b := boQ p x (C.b6n (C.cSe hx))
  have aaL (k : Fin n) : C.field k x = b k := by
    rw [(C.cSb (C.cSc x (C.cSe hx)) k).eq_of_nhds]
    exact bMh p x _ k
  have a7E (k j : Fin n) : C.matrix g0 x k j = g0.inner x (b k) (b j) := by
    rw [(C.gBW g0 (C.dSH x hx)).eq_of_nhds]
    change g0.inner x (oX p k x) (oX p j x) = _
    rw [bMh p x _ k, bMh p x _ j]
  have hpair : (fun k => g0.inner x (C.field k x) (V x)) =
      (C.matrix g0 x).mulVec (fun j => b.repr (V x) j) := by
    funext k
    change g0.inner x (C.field k x) (V x) = ∑ j, C.matrix g0 x k j * b.repr (V x) j
    calc
      _ = g0.inner x (b k) (∑ j, b.repr (V x) j • b j) := by
        rw [b.sum_repr, aaL]
      _ = _ := by
        simp only [map_sum, map_smul, smul_eq_mul, a7E]
        apply Finset.sum_congr rfl
        intro j _
        exact mul_comm _ _
  have hinv := (C.matrix g0 x).nonsing_inv_mul
    ((C.matrix g0 x).isUnit_iff_isUnit_det.mp (C.fjl g0 x).isUnit)
  change ((C.matrix g0 x)⁻¹.mulVec (fun k => g0.inner x (C.field k x) (V x))) i = _
  rw [hpair, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
theorem o7f (g0 : RiemannianMetric n M)
    (V : akQ (n := n) (M := M)) {x : M} (hx : x ∈ K) :
    (∑ i, b6p C g0 V i x • C.field i x) = V x := by
  let b := boQ p x (C.b6n (C.cSe hx))
  calc
    _ = ∑ i, b.repr (V x) i • b i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [lA1 C g0 V hx i,
        (C.cSb (C.cSc x (C.cSe hx)) i).eq_of_nhds,
        bMh p x _ i]
    _ = _ := b.sum_repr (V x)
def doX (g0 : RiemannianMetric n M) (oF : M → ℝ)
    (V W : akQ (n := n) (M := M)) (i j : Fin n) (x : M) : ℝ :=
  oF x * b6p C g0 V i x * b6p C g0 W j x
theorem jIJ (g0 : RiemannianMetric n M) {oF : M → ℝ}
    (alb : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ oF)
    (V W : akQ (n := n) (M := M)) (i j : Fin n) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (doX C g0 oF V W i j) :=
  (alb.mul (jII C g0 V i)).mul
    (jII C g0 W j)
theorem vYY (g0 : RiemannianMetric n M) (oF : M → ℝ)
    (alb : Function.support oF ⊆ K) (V W : akQ (n := n) (M := M))
    (B : (x : M) → Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)
    (x : M) :
    oF x * B x (V x) (W x) =
      ∑ i, ∑ j, doX C g0 oF V W i j x *
        B x (C.field i x) (C.field j x) := by
  by_cases hx : x ∈ K
  · conv_lhs =>
      arg 2
      rw [← o7f C g0 V hx, ← o7f C g0 W hx]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, doX]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · have hz : oF x = 0 := by
      by_contra h
      exact hx (alb h)
    simp only [hz, doX, zero_mul, Finset.sum_const_zero]
theorem o7g (g0 : RiemannianMetric n M) (oF : M → ℝ)
    (alb : Function.support oF ⊆ K) (V W : akQ (n := n) (M := M))
    (B : (x : M) → Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)
    (S : M → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ x ∈ K, ∀ i j, S x i j = B x (C.field i x) (C.field j x)) (x : M) :
    oF x * B x (V x) (W x) =
      ∑ i, ∑ j, doX C g0 oF V W i j x * S x i j := by
  rw [vYY C g0 oF alb V W B x]
  by_cases hx : x ∈ K
  · simp only [hS x hx]
  · have hz : oF x = 0 := by
      by_contra h
      exact hx (alb h)
    simp only [doX, hz, zero_mul, Finset.sum_const_zero]
end vYX
section lA2
variable [T2Space M] [CompactSpace M]
structure eRL where
  centers : Finset M
  partition : SmoothPartitionOfUnity centers (𝓡 n) M Set.univ
  aA4 : ∀ a : centers, cbu (n := n) a.val (tsupport (partition a))
theorem vYZ : Nonempty (eRL (n := n) (M := M)) := by
  classical
  let U : M → Set M := fun p => (chartAt (Qa ℝ (Fin n)) p).source
  have hcover : Set.univ ⊆ ⋃ p : M, U p := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun p => (chartAt (Qa ℝ (Fin n)) p).open_source) hcover
  have eKX : Set.univ ⊆ ⋃ a : s, U a.val := by
    intro x hx
    have hxs := hs hx
    simp only [Set.mem_iUnion] at hxs
    obtain ⟨p, hp, hxp⟩ := hxs
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩
  obtain ⟨rho, jD⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n)
    isClosed_univ (fun a : s => U a.val)
    (fun a => (chartAt (Qa ℝ (Fin n)) a.val).open_source) eKX
  exact ⟨{
    centers := s
    partition := rho
    aA4 := fun a => Classical.choice
      (lAv a.val (isClosed_tsupport (rho a)).isCompact (jD a)) }⟩
namespace eRL
variable (A : eRL (n := n) (M := M))
theorem weight_sum (x : M) : (∑ a : A.centers, A.partition a x) = 1 := by
  simpa only [finsum_eq_sum_of_fintype] using A.partition.sum_eq_one (Set.mem_univ x)
end eRL
end lA2
section vY0
open MeasureTheory Filter
variable [T2Space M] [CompactSpace M] [Qh M] [Qi M]
  (μ : Measure M) [IsFiniteMeasure μ]
abbrev aTB (iota : Type*) (k : ℕ) := Σ l : Fin (k + 1), Fin l.val → iota
def aui (w : List iota) {k : ℕ} (hw : w.length ≤ k) : aTB iota k :=
  ⟨⟨w.length, by omega⟩, w.get⟩
theorem cgT (w : List iota) {k : ℕ} (hw : w.length ≤ k) :
    List.ofFn (aui w hw).2 = w := by
  exact List.ofFn_get w
def bs1 (c : M → ℝ) (hc : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ c) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ (⊤ : ENNReal) 2 2
    (ContinuousMap.toLp (⊤ : ENNReal) μ ℝ ⟨c, hc.continuous⟩)
theorem d9M (c : M → ℝ) (hc : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ c)
    (q : Lp ℝ 2 μ) : bs1 μ c hc q =ᵐ[μ] fun x => c x * q x := by
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := (2 : ENNReal))
    (ContinuousMap.toLp (⊤ : ENNReal) μ ℝ ⟨c, hc.continuous⟩) q,
    ContinuousMap.coeFn_toLp (p := (⊤ : ENNReal)) (μ := μ) (𝕜 := ℝ)
      (⟨c, hc.continuous⟩ : C(M, ℝ))] with x hx hc'
  change bs1 μ c hc q x =
    (ContinuousMap.toLp (⊤ : ENNReal) μ ℝ ⟨c, hc.continuous⟩) x * q x at hx
  rw [hc'] at hx
  exact hx
def bPM {k : ℕ} :
    (terms : List (baP (n := n) (M := M) (iota := iota))) →
    (∀ t ∈ terms, t.word.length ≤ k) →
    (aTB iota k → Lp ℝ 2 μ) →L[ℝ] Lp ℝ 2 μ
  | [], _ => 0
  | t :: terms, h =>
      (bs1 μ t.coefficient t.smooth).comp
        (ContinuousLinearMap.proj (aui t.word (h t List.mem_cons_self))) +
      bPM terms (fun s hs => h s (List.mem_cons_of_mem t hs))
theorem fi4 {k : ℕ}
    (terms : List (baP (n := n) (M := M) (iota := iota)))
    (h : ∀ t ∈ terms, t.word.length ≤ k)
    (Q : aTB iota k → Lp ℝ 2 μ) (f : M → ℝ)
    (hQ : ∀ w (hw : w.length ≤ k),
      Q (aui w hw) =ᵐ[μ] aiC F w f) :
    bPM μ terms h Q =ᵐ[μ] aUE F terms f := by
  induction terms with
  | nil =>
    change (0 : Lp ℝ 2 μ) =ᵐ[μ] (0 : M → ℝ)
    exact Lp.coeFn_zero ℝ 2 μ
  | cons t terms ih =>
    let q := Q (aui t.word (h t List.mem_cons_self))
    let rest := bPM μ terms (fun s hs => h s (List.mem_cons_of_mem t hs)) Q
    have hrest : rest =ᵐ[μ] aUE F terms f := ih _
    filter_upwards [d9M μ t.coefficient t.smooth q,
      hQ t.word (h t List.mem_cons_self), hrest,
      Lp.coeFn_add (bs1 μ t.coefficient t.smooth q) rest]
      with x hx hqx hrx hadd
    change (bs1 μ t.coefficient t.smooth q + rest) x = _
    rw [hadd, Pi.add_apply, hx, hqx, hrx]
    rfl
variable {p : M} {K : Set M} (C : cbu (n := n) p K)
def fjh {k : ℕ} :
    (terms : List (baP (n := n) (M := M) (iota := iota))) →
    (∀ t ∈ terms, t.word.length ≤ k) →
    (aTB iota k → C(M, ℝ)) →L[ℝ] C(M, ℝ)
  | [], _ => 0
  | t :: terms, h =>
      (ContinuousLinearMap.mul ℝ C(M, ℝ) ⟨t.coefficient, t.smooth.continuous⟩).comp
        (ContinuousLinearMap.proj (aui t.word (h t List.mem_cons_self))) +
      fjh terms (fun s hs => h s (List.mem_cons_of_mem t hs))
theorem vY1 {k : ℕ}
    (terms : List (baP (n := n) (M := M) (iota := iota)))
    (h : ∀ t ∈ terms, t.word.length ≤ k)
    (Q : aTB iota k → C(M, ℝ)) (f : M → ℝ)
    (hQ : ∀ w (hw : w.length ≤ k) x,
      Q (aui w hw) x = aiC F w f x) (x : M) :
    fjh terms h Q x = aUE F terms f x := by
  induction terms with
  | nil => rfl
  | cons t terms ih =>
    change t.coefficient x * Q (aui t.word (h t List.mem_cons_self)) x +
      fjh terms (fun s hs => h s (List.mem_cons_of_mem t hs)) Q x =
        t.coefficient x * aiC F t.word f x + aUE F terms f x
    rw [hQ, ih]
variable {A : Type*} [Fintype A]
def fRS : (A → Lp ℝ 2 μ) →L[ℝ] Lp (A → ℝ) 2 μ := by
  classical
  exact ∑ a : A, ((ContinuousLinearMap.single ℝ (fun _ : A => ℝ) a).compLpL 2 μ).comp
    (ContinuousLinearMap.proj a)
theorem vY2 (Q : A → Lp ℝ 2 μ) :
    fRS μ Q =ᵐ[μ] fun x a => Q a x := by
  classical
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun a : A => (ContinuousLinearMap.single ℝ (fun _ : A => ℝ) a).compLpL 2 μ (Q a)),
    ae_all_iff.mpr (fun a : A =>
      (ContinuousLinearMap.single ℝ (fun _ : A => ℝ) a).coeFn_compLpL (Q a))]
    with x hsum af9
  simp only [fRS, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  rw [hsum]
  ext a
  simp [af9, ContinuousLinearMap.single_apply]
theorem o7h (Q : A → Lp ℝ 2 μ) (f : A → M → ℝ)
    (hQ : ∀ a, Q a =ᵐ[μ] f a) :
    fRS μ Q =ᵐ[μ] fun x a => f a x := by
  filter_upwards [vY2 μ Q, ae_all_iff.mpr hQ] with x hx h
  exact hx.trans (funext h)
def dca : (A → C(M, ℝ)) →L[ℝ] C(M, A → ℝ) := by
  classical
  exact ∑ a : A,
    ((ContinuousLinearMap.single ℝ (fun _ : A => ℝ) a).compLeftContinuous ℝ M).comp
      (ContinuousLinearMap.proj a)
theorem jIK (Q : A → C(M, ℝ)) (x : M) (a : A) :
    dca Q x a = Q a x := by
  classical
  simp [dca, ContinuousLinearMap.single_apply]
end vY0
end PoincareMT.bI6
end
end
section
set_option maxHeartbeats 2400000
open scoped Manifold ContDiff Bundle Topology
noncomputable section
universe u
namespace PoincareMT.fiT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem jHM
    (Φ : Qs (𝓡 n) (𝓡 n) M M ∞) (p q : M) {x : M}
    (hp : x ∈ (chartAt E p).source) (hq : Φ x ∈ (chartAt E q).source)
    (u : Qb (𝓡 n) x) :
    fderiv ℝ (fun z => chartAt E q (Φ ((chartAt E p).symm z)))
        (chartAt E p x) (mfderiv (𝓡 n) 𝓘(ℝ, E) (chartAt E p) x u) =
      mfderiv (𝓡 n) 𝓘(ℝ, E) (chartAt E q) (Φ x)
        (mfderiv (𝓡 n) (𝓡 n) Φ x u) := by
  have wL := (chartAt E p).left_inv hp
  have hi := (mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt_symm
    ((chartAt E p).map_source hp)
  have aaV := Φ.mdifferentiable (by simp) x
  have vSr : Qw 𝓘(ℝ, E) (𝓡 n)
      (Φ ∘ (chartAt E p).symm) (chartAt E p x) := by
    exact aaV.comp_of_eq (chartAt E p x) hi wL
  have o9 := mfderiv_comp_apply_of_eq (chartAt E p x)
    ((mdifferentiable_chart (I := 𝓡 n) q).mdifferentiableAt hq) vSr
    (show (Φ ∘ (chartAt E p).symm) (chartAt E p x) = Φ x by simp only [Function.comp_apply, wL])
    (mfderiv (𝓡 n) 𝓘(ℝ, E) (chartAt E p) x u)
  have hinner := mfderiv_comp_apply_of_eq (chartAt E p x) aaV hi wL
    (mfderiv (𝓡 n) 𝓘(ℝ, E) (chartAt E p) x u)
  have hinv := congrArg (fun L : Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x => L u)
    ((mdifferentiable_chart (I := 𝓡 n) p).symm_comp_deriv hp)
  have hinv' :
      mfderiv 𝓘(ℝ, E) (𝓡 n) (chartAt E p).symm (chartAt E p x)
        (mfderiv (𝓡 n) 𝓘(ℝ, E) (chartAt E p) x u) = u := hinv
  rw [hinv'] at hinner
  rw [hinner, mfderiv_eq_fderiv] at o9
  exact o9
theorem vSs
    (g : RiemannianMetric n M) (Φ : Qs (𝓡 n) (𝓡 n) M M ∞)
    (p q : M) {x : M} (hp : x ∈ (chartAt E p).source)
    (hq : Φ x ∈ (chartAt E q).source) (u v : Qb (𝓡 n) x) :
    dSx g q (chartAt E q (Φ x))
        (fderiv ℝ (fun z => chartAt E q (Φ ((chartAt E p).symm z)))
          (chartAt E p x) (mfderiv (𝓡 n) 𝓘(ℝ, E) (chartAt E p) x u))
        (fderiv ℝ (fun z => chartAt E q (Φ ((chartAt E p).symm z)))
          (chartAt E p x) (mfderiv (𝓡 n) 𝓘(ℝ, E) (chartAt E p) x v)) =
      g.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x u) (mfderiv (𝓡 n) (𝓡 n) Φ x v) := by
  rw [gBb, (chartAt E q).left_inv hq,
    jHM Φ p q hp hq u,
    jHM Φ p q hp hq v]
  have hinv := (mdifferentiable_chart (I := 𝓡 n) q).symm_comp_deriv hq
  have hu := congrArg (fun L : Qb (𝓡 n) (Φ x) →L[ℝ]
      Qb (𝓡 n) (Φ x) => L (mfderiv (𝓡 n) (𝓡 n) Φ x u)) hinv
  have hv := congrArg (fun L : Qb (𝓡 n) (Φ x) →L[ℝ]
      Qb (𝓡 n) (Φ x) => L (mfderiv (𝓡 n) (𝓡 n) Φ x v)) hinv
  exact congrArg₂ (fun a b => g.inner (Φ x) a b) hu hv
theorem vSt
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Ico 0 T)
    {g : RiemannianMetric n M} (D : aO g)
    (Φ : ℝ → Qs (𝓡 n) (𝓡 n) M M ∞)
    (W : (y : M) → Qb (𝓡 n) y)
    (hΦ : Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun q : ℝ × M => Φ q.1 q.2) (Set.Ico 0 T ×ˢ Set.univ))
    (hW : ∀ y, Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% W) y)
    (hgen : ∀ y : M, HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 n)
      (fun s => Φ s y) (Set.Ico 0 T) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-W (Φ t y))))
    (x : M) (u v : Qb (𝓡 n) x) :
    Jh
      (fun s => g.inner (Φ s x)
        (mfderiv (𝓡 n) (𝓡 n) (Φ s) x u)
        (mfderiv (𝓡 n) (𝓡 n) (Φ s) x v))
      (-anS.cun D W (Φ t x)
        (mfderiv (𝓡 n) (𝓡 n) (Φ t) x u)
        (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v)) (Set.Ico 0 T) t := by
  let p := x
  let q := Φ t x
  let z₀ := chartAt E p x
  let F : ℝ × E → E := fun a => chartAt E q (Φ a.1 ((chartAt E p).symm a.2))
  let U := (chartAt E p).target
  let J := Set.Ico 0 T
  let V : E → E := fun z => -bPI q W z
  have hp : x ∈ (chartAt E p).source := mem_chart_source E x
  have hq : Φ t x ∈ (chartAt E q).source := mem_chart_source E (Φ t x)
  have hz₀ : z₀ ∈ U := (chartAt E p).map_source hp
  have wL : (chartAt E p).symm z₀ = x := (chartAt E p).left_inv hp
  have aos : F (t, z₀) = chartAt E q (Φ t x) := by simp only [F, wL]
  have lzC : F (t, z₀) ∈ (chartAt E q).target := by
    rw [aos]
    exact (chartAt E q).map_source hq
  have lzD : (chartAt E q).symm (F (t, z₀)) = Φ t x := by
    rw [aos, (chartAt E q).left_inv hq]
  have jU : ContDiffWithinAt ℝ 2 F (J ×ˢ U) (t, z₀) := by
    have yQ : Qk 𝓘(ℝ, E) (𝓡 n) ∞
        (chartAt E p).symm U z₀ := contMDiffOn_chart_symm (I := 𝓡 n) (x := p) z₀ hz₀
    have u7 : Qk (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun a : ℝ × E => (a.1, (chartAt E p).symm a.2)) (J ×ˢ U) (t, z₀) := by
      exact contMDiffWithinAt_fst.prodMk
        (yQ.comp (t, z₀) contMDiffWithinAt_snd (fun _ ha => ha.2))
    have an1 := (hΦ (t, x) ⟨ht, Set.mem_univ x⟩).comp_of_eq u7
      (fun _ ha => ⟨ha.1, Set.mem_univ _⟩) (by simp only [wL])
    have lC : Qm (𝓡 n) 𝓘(ℝ, E) ∞ (chartAt E q) (Φ t x) :=
      (contMDiffOn_chart (I := 𝓡 n) (x := q) (Φ t x) hq).contMDiffAt
        ((chartAt E q).open_source.mem_nhds hq)
    have hc := lC.comp_contMDiffWithinAt_of_eq an1
      (by simp only [Function.comp_apply, wL])
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hc
    exact hc.contDiffWithinAt.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hV : Qu ℝ V (F (t, z₀)) := by
    have h := (vSc q lzC (by rw [lzD]; exact hW _)).differentiableAt (by simp)
    exact h.neg
  have hG : Qu ℝ (dSx g q) (F (t, z₀)) :=
    ((euD g q).contDiffAt
      ((chartAt E q).open_target.mem_nhds lzC)).differentiableAt (by simp)
  have htarget : ∀ᶠ z in 𝓝 z₀,
      Φ t ((chartAt E p).symm z) ∈ (chartAt E q).source := by
    have hc : ContinuousAt (fun z => Φ t ((chartAt E p).symm z)) z₀ :=
      (Φ t).continuous.continuousAt.comp
        ((chartAt E p).continuousOn_symm.continuousAt ((chartAt E p).open_target.mem_nhds hz₀))
    exact hc (by simpa only [wL] using (chartAt E q).open_source.mem_nhds hq)
  have amZ : ∀ᶠ z in 𝓝 z₀,
      Jh (fun s => F (s, z)) (V (F (t, z))) J t := by
    filter_upwards [htarget] with z hz
    have hc := HasMFDerivAt.comp_hasMFDerivWithinAt t
      (f := fun s => Φ s ((chartAt E p).symm z))
      ((mdifferentiable_chart (I := 𝓡 n) q).mdifferentiableAt hz).hasMFDerivAt
      (hgen ((chartAt E p).symm z))
    have hd := hc.hasFDerivWithinAt.hasDerivWithinAt
    have hv : V (F (t, z)) =
        -mfderiv (𝓡 n) 𝓘(ℝ, E) (chartAt E q) (Φ t ((chartAt E p).symm z))
          (W (Φ t ((chartAt E p).symm z))) := by
      dsimp only [V, F]
      rw [vSb q W hz]
    rw [hv]
    have z8 : Jh (fun s => F (s, z))
        (mfderiv (𝓡 n) 𝓘(ℝ, E) (chartAt E q) (Φ t ((chartAt E p).symm z))
          ((1 : ℝ) • (-W (Φ t ((chartAt E p).symm z))))) J t := hd
    simpa only [one_smul, map_neg] using z8
  let cu := mfderiv (𝓡 n) 𝓘(ℝ, E) (chartAt E p) x u
  let cv := mfderiv (𝓡 n) 𝓘(ℝ, E) (chartAt E p) x v
  have aJ9 := vR1
    (chartAt E p).open_target (uniqueDiffOn_Ico 0 T) ht hz₀
    (vRZ (chartAt E p).open_target hT ht hz₀)
    jU hV hG amZ cu cv
  have vSu : ∀ᶠ s in 𝓝[J] t, Φ s x ∈ (chartAt E q).source := by
    exact (hgen x).continuousWithinAt ((chartAt E q).open_source.mem_nhds hq)
  have heq :
      (fun s => g.inner (Φ s x)
        (mfderiv (𝓡 n) (𝓡 n) (Φ s) x u)
        (mfderiv (𝓡 n) (𝓡 n) (Φ s) x v)) =ᶠ[𝓝[J] t]
      (fun s => dSx g q (F (s, z₀))
        (fderiv ℝ (fun z => F (s, z)) z₀ cu)
        (fderiv ℝ (fun z => F (s, z)) z₀ cv)) := by
    filter_upwards [vSu] with s hs
    simpa only [F, wL] using (vSs g (Φ s) p q hp hs u v).symm
  have aeF := aJ9.congr_of_eventuallyEq_of_mem heq ht
  apply aeF.congr_deriv
  rw [vQ6]
  congr 1
  rw [vSe D q lzC (by rw [lzD]; exact hW _), lzD]
  have hu := jHM (Φ t) p q hp hq u
  have hv := jHM (Φ t) p q hp hq v
  change fderiv ℝ (fun z => F (t, z)) z₀ cu = _ at hu
  change fderiv ℝ (fun z => F (t, z)) z₀ cv = _ at hv
  rw [hu, hv, aos]
  have hinv := (mdifferentiable_chart (I := 𝓡 n) q).symm_comp_deriv hq
  exact congrArg₂ (fun a b => anS.cun D W (Φ t x) a b)
    (congrArg (fun L : Qb (𝓡 n) (Φ t x) →L[ℝ]
      Qb (𝓡 n) (Φ t x) => L (mfderiv (𝓡 n) (𝓡 n) (Φ t) x u)) hinv)
    (congrArg (fun L : Qb (𝓡 n) (Φ t x) →L[ℝ]
      Qb (𝓡 n) (Φ t x) => L (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v)) hinv)
end PoincareMT.fiT
end
end
section
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.akq
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qo M]
theorem zc2
    (S : akq n M)
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ S.potential) {Φ : ℝ → M → M}
    (hs : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun z : ℝ × M => Φ z.1 z.2))
    (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) (S.connection.gradient S.potential))
    (x : M) (v w : Qb (𝓡 n) x) (t : ℝ) (ht : t < 0) :
    Qz (fun s => (-s) * S.metric.inner (Φ (-Real.log (-s)) x)
      (mfderiv (𝓡 n) (𝓡 n) (Φ (-Real.log (-s))) x v)
      (mfderiv (𝓡 n) (𝓡 n) (Φ (-Real.log (-s))) x w))
      (-2 * S.connection.e4 (Φ (-Real.log (-t)) x)
        (mfderiv (𝓡 n) (𝓡 n) (Φ (-Real.log (-t))) x v)
        (mfderiv (𝓡 n) (𝓡 n) (Φ (-Real.log (-t))) x w)) t := by
  have htime : Qz (fun s : ℝ => -Real.log (-s)) (-t)⁻¹ t := by
    convert! (((hasDerivAt_id t).neg).log (neg_ne_zero.mpr ht.ne)).neg using 1
    simp [div_eq_mul_inv]
  have hpair := RiemannianMetric.zc3
    hf hs hΦ x v w (-Real.log (-t))
  have hcomp := hpair.comp t htime
  have hmul := ((hasDerivAt_id t).neg).mul hcomp
  apply hmul.congr_deriv
  have adR := S.bMT (Φ (-Real.log (-t)) x)
    (mfderiv (𝓡 n) (𝓡 n) (Φ (-Real.log (-t))) x v)
    (mfderiv (𝓡 n) (𝓡 n) (Φ (-Real.log (-t))) x w)
  simp only [Function.comp_apply, Pi.neg_apply, id_eq]
  rw [mul_left_comm (-t), mul_inv_cancel₀ (neg_ne_zero.mpr ht.ne), mul_one]
  linarith
end PoincareMT.akq
end
