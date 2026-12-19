/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import PoincareCore.Part162
import PoincareCore.Part163
import PoincareCore.Part164
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => ContMDiffOn
local notation:max "Qf" => IsManifold
local notation:max "Qg" => HasDerivAt
local notation:max "Qh" => MeasurableSpace
local notation:max "Qi" => BorelSpace
local notation:max "Qj" => ConnectedSpace
local notation:max "Qk" => ContMDiffAt
local notation:max "Ql" => ContMDiff
local notation:max "Qm" => ContinuousOn
local notation:max "Qn" => ContDiffOn
local notation:max "Qo" => IsCompact
local notation:max "Qp" => HasDerivWithinAt
local notation:max "Qq" => Continuous
local notation:max "Qr" => TangentBundle
local notation:max "Qs" => PreconnectedSpace
local notation:max "Qt" => OpenPartialHomeomorph
local notation:max "Qu" => IsCoveringMap
local notation:max "Qv" => HasCompactSupport
local notation:max "Qw" => Diffeomorph
local notation:max "Qx" => HasFDerivAt
local notation:max "Qy" => ContMDiffWithinAt
local notation:max "Qz" => ContDiff
local notation:max "Ja" => DifferentiableAt
local notation:max "Jb" => HomotopyGroup
local notation:max "Jc" => ContinuousMap
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Topology unitInterval
universe u v w
namespace IsCoveringMap
open PoincareMT.Proofs.M02 PoincareMT.Proofs.M59
variable {E : Type u} {X : Type v} {N : Type w}
  [Qb E] [Qb X] {p : E → X}
theorem aeOS [Finite N] [Nontrivial N] (hp : Qu p)
    (e : E) (f : GenLoop N X (p e)) :
    ∃ g : GenLoop N E e, a2q ⟨p, hp.continuous⟩ rfl g = f := by
  let : ContractibleSpace (I^N) := Cube.contractibleSpace N
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let z : I^N := fun _ => 0
  have hz : z ∈ Cube.boundary N :=
    ⟨Classical.choice (inferInstance : Nonempty N), Or.inl rfl⟩
  obtain ⟨F, hF, _⟩ := hp.existsUnique_continuousMap_lifts f.val z e
    (GenLoop.boundary f z hz).symm
  have r8 (v : I^N) : p (F v) = f v := congrFun hF.2 v
  have fq (v : I^N) (hv : v ∈ Cube.boundary N) : F v = e := by
    let : Qs (Cube.boundary N) :=
      isPreconnected_iff_preconnectedSpace.mp
        (Cube.sj8 (N := N)).isConnected.isPreconnected
    have h := hp.const_of_comp (F.continuous.comp continuous_subtype_val)
      (fun a b : Cube.boundary N =>
        ((r8 a).trans (GenLoop.boundary f a a.2)).trans
          ((r8 b).trans (GenLoop.boundary f b b.2)).symm)
      (⟨v, hv⟩ : Cube.boundary N) ⟨z, hz⟩
    exact h.trans hF.1
  refine ⟨⟨F, fq⟩, ?_⟩
  apply Subtype.ext
  exact ContinuousMap.ext r8
theorem aeOT [Nonempty N] (hp : Qu p) (e : E) :
    Function.Injective (beL N ⟨p, hp.continuous⟩ (rfl : p e = p e)) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro f g h
  apply Quotient.sound
  let z : I^N := fun _ => 0
  have hz : z ∈ Cube.boundary N :=
    ⟨Classical.choice (inferInstance : Nonempty N), Or.inl rfl⟩
  apply (hp.homotopicRel_iff_comp
    ⟨z, hz, (GenLoop.boundary f z hz).trans (GenLoop.boundary g z hz).symm⟩).mpr
  exact Quotient.exact h
theorem aeOU [Finite N] [Nontrivial N]
    (hp : Qu p) (e : E) :
    Function.Surjective (beL N ⟨p, hp.continuous⟩ (rfl : p e = p e)) := by
  intro a
  refine Quotient.inductionOn a ?_
  intro f
  obtain ⟨g, hg⟩ := hp.aeOS e f
  exact ⟨⟦g⟧, congrArg (fun k => (⟦k⟧ : Jb N X (p e))) hg⟩
noncomputable def kEc [Finite N] [Nontrivial N] [DecidableEq N]
    (hp : Qu p) (e : E) : Jb N E e ≃* Jb N X (p e) :=
  MulEquiv.ofBijective (nIN ⟨p, hp.continuous⟩ rfl)
    ⟨hp.aeOT e, hp.aeOU e⟩
@[simp] theorem afK0 [Finite N] [Nontrivial N] [DecidableEq N]
    (hp : Qu p) (e : E) (a : Jb N E e) :
    hp.kEc e a = beL N ⟨p, hp.continuous⟩ rfl a := rfl
end IsCoveringMap
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Topology unitInterval
open Topology
namespace GenLoop.aYv
noncomputable def skc
    {N S X : Type*} [Finite N] [Qb S] [T2Space S] [Qb X]
    (q : C((N → I), S)) (hq : Function.Surjective q)
    (aiS : ∀ v w, q v = q w ↔ v = w ∨
      (v ∈ Cube.boundary N ∧ w ∈ Cube.boundary N))
    {x y : X} {p : Path x y} {a : GenLoop N X x} {b : GenLoop N X y}
    (H : aYv p a b) (f g : C(S, X))
    (ha : ∀ v, a v = f (q v)) (hb : ∀ v, b v = g (q v)) :
    {K : f.Homotopy g // ∀ t v, K (t, q v) = H.toHomotopy (t, v)} := by
  let Q : C(I × (N → I), I × S) :=
    ⟨fun v => (v.1, q v.2), continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩
  have hQ : IsQuotientMap Q := by
    apply IsQuotientMap.of_surjective_continuous _ Q.continuous
    rintro ⟨t, s⟩
    obtain ⟨v, rfl⟩ := hq s
    exact ⟨(t, v), rfl⟩
  have xg : Function.FactorsThrough H.toHomotopy.toContinuousMap Q := by
    rintro ⟨t, v⟩ ⟨s, w⟩ heq
    have ht : t = s := congrArg Prod.fst heq
    have hvw : q v = q w := congrArg Prod.snd heq
    subst s
    rcases (aiS v w).mp hvw with rfl | ⟨hv, hw⟩
    · rfl
    · exact (H.bHs t ⟨v, hv⟩).trans (H.bHs t ⟨w, hw⟩).symm
  let F := hQ.lift H.toHomotopy.toContinuousMap xg
  have hF (t : I) (v : N → I) : F (t, q v) = H.toHomotopy (t, v) :=
    ContinuousMap.congr_fun (hQ.lift_comp H.toHomotopy.toContinuousMap xg) (t, v)
  refine ⟨{ toContinuousMap := F, map_zero_left := ?_, map_one_left := ?_ }, hF⟩
  · intro s
    obtain ⟨v, rfl⟩ := hq s
    exact (hF 0 v).trans ((H.toHomotopy.apply_zero v).trans (ha v))
  · intro s
    obtain ⟨v, rfl⟩ := hq s
    exact (hF 1 v).trans ((H.toHomotopy.apply_one v).trans (hb v))
noncomputable def nIQ
    {N S X : Type*} [Finite N] [Qb S] [T2Space S] [Qb X]
    (q : C((N → I), S)) (hq : Function.Surjective q)
    (aiS : ∀ v w, q v = q w ↔ v = w ∨
      (v ∈ Cube.boundary N ∧ w ∈ Cube.boundary N))
    {x y : X} {p : Path x y} {a : GenLoop N X x} {b : GenLoop N X y}
    (H : aYv p a b) (f g : C(S, X))
    (ha : ∀ v, a v = f (q v)) (hb : ∀ v, b v = g (q v)) : f.Homotopy g :=
  (H.skc q hq aiS f g ha hb).val
theorem aeNn
    {N S X : Type*} [Finite N] [Qb S] [T2Space S] [Qb X]
    (q : C((N → I), S)) (hq : Function.Surjective q)
    (aiS : ∀ v w, q v = q w ↔ v = w ∨
      (v ∈ Cube.boundary N ∧ w ∈ Cube.boundary N))
    {x y : X} {p : Path x y} {a : GenLoop N X x} {b : GenLoop N X y}
    (H : aYv p a b) (f g : C(S, X))
    (ha : ∀ v, a v = f (q v)) (hb : ∀ v, b v = g (q v)) (t : I) (v : N → I) :
    H.nIQ q hq aiS f g ha hb (t, q v) = H.toHomotopy (t, v) :=
  (H.skc q hq aiS f g ha hb).property t v
theorem sjT
    {N S X : Type*} [Finite N] [Qb S] [T2Space S] [Qb X]
    (q : C((N → I), S)) (hq : Function.Surjective q)
    (aiS : ∀ v w, q v = q w ↔ v = w ∨
      (v ∈ Cube.boundary N ∧ w ∈ Cube.boundary N))
    {x y : X} {p : Path x y} {a : GenLoop N X x} {b : GenLoop N X y}
    (H : aYv p a b) (f g : C(S, X))
    (ha : ∀ v, a v = f (q v)) (hb : ∀ v, b v = g (q v)) : f.Homotopic g :=
  ⟨H.nIQ q hq aiS f g ha hb⟩
end GenLoop.aYv
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Topology unitInterval
noncomputable section
namespace GenLoop
variable {N X : Type*} [Finite N] [DecidableEq N] [Qb X]
  {x y : X} {p : Path x y}
  {a c : GenLoop N X x} {b d : GenLoop N X y}
namespace aYv
def slice (H : aYv p a b) (t : I) : GenLoop N X (p t) :=
  ⟨⟨fun v => H.toHomotopy (t, v),
    H.toHomotopy.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun v hv => H.bHs t ⟨v, hv⟩⟩
def transAt (i : N) (H : aYv p a b) (G : aYv p c d) :
    aYv p (GenLoop.transAt i a c) (GenLoop.transAt i b d) where
  toFun v := GenLoop.transAt i (H.slice v.1) (G.slice v.1) v.2
  continuous_toFun := by
    change Continuous (fun v : I × (N → I) =>
      if (v.2 i : ℝ) ≤ 1 / 2 then
        H.toHomotopy (v.1, Function.update v.2 i (Set.projIcc 0 1 zero_le_one (2 * v.2 i)))
      else
        G.toHomotopy (v.1,
          Function.update v.2 i (Set.projIcc 0 1 zero_le_one (2 * v.2 i - 1))))
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const ?_
    · exact H.toHomotopy.continuous.comp (continuous_fst.prodMk (by fun_prop))
    · exact G.toHomotopy.continuous.comp (continuous_fst.prodMk (by fun_prop))
    · intro v hv
      have hleft : Function.update v.2 i (Set.projIcc 0 1 zero_le_one (2 * v.2 i)) ∈
          Cube.boundary N := by
        refine ⟨i, Or.inr ?_⟩
        norm_num [hv]
      have hright : Function.update v.2 i (Set.projIcc 0 1 zero_le_one (2 * v.2 i - 1)) ∈
          Cube.boundary N := by
        refine ⟨i, Or.inl ?_⟩
        norm_num [hv]
      exact (H.bHs v.1 ⟨_, hleft⟩).trans (G.bHs v.1 ⟨_, hright⟩).symm
  map_zero_left v := by
    change GenLoop.transAt i (H.slice 0) (G.slice 0) v = GenLoop.transAt i a c v
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs
    · exact H.toHomotopy.apply_zero _
    · exact G.toHomotopy.apply_zero _
  map_one_left v := by
    change GenLoop.transAt i (H.slice 1) (G.slice 1) v = GenLoop.transAt i b d v
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs
    · exact H.toHomotopy.apply_one _
    · exact G.toHomotopy.apply_one _
  bHs t v :=
    GenLoop.boundary (GenLoop.transAt i (H.slice t) (G.slice t)) v v.property
end aYv
theorem aeOw (i : N) (p : Path x y) (a b : GenLoop N X x) :
    Homotopic (cdU p (GenLoop.transAt i a b))
      (GenLoop.transAt i (cdU p a) (cdU p b)) :=
  e7Z
    ((d19 p a).transAt i (d19 p b))
end GenLoop
end
end
section
set_option backward.isDefEq.respectTransparency true
open CategoryTheory Limits
open scoped Simplicial Topology unitInterval
universe w v u
namespace PoincareMT.Proofs.M59
open M02
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [CategoryWithHomology C]
theorem aeQx (R : C)
    {A X : TopCat.{w}} {f g p q : A ⟶ X}
    (H : TopCat.Homotopy f g) (K : TopCat.Homotopy p q) {n : ℕ}
    (s : (TopCat.toSSet.obj A) _⦋n + 1⦌)
    (hleft : ∀ i : Fin (n + 2),
      (TopCat.toSSet.obj X).δ i ((TopCat.toSSet.map f).app _ s) =
        (TopCat.toSSet.obj X).δ i ((TopCat.toSSet.map p).app _ s))
    (hright : ∀ i : Fin (n + 2),
      (TopCat.toSSet.obj X).δ i ((TopCat.toSSet.map g).app _ s) =
        (TopCat.toSSet.obj X).δ i ((TopCat.toSSet.map q).app _ s))
    (fq : ∀ (i : Fin (n + 2)) (t : unitInterval)
      (z : stdSimplex ℝ (Fin (n + 1))),
      H (t, A.toSSetObjEquiv _ ((TopCat.toSSet.obj A).δ i s) z) =
        K (t, A.toSSetObjEquiv _ ((TopCat.toSSet.obj A).δ i s) z)) :
    dwJ R (TopCat.toSSet.obj X)
      ((TopCat.toSSet.map f).app _ s) ((TopCat.toSSet.map p).app _ s) hleft =
    dwJ R (TopCat.toSSet.obj X)
      ((TopCat.toSSet.map g).app _ s) ((TopCat.toSSet.map q).app _ s) hright := by
  let b := (TopCat.toSSet.obj A).ιChainComplex s ≫
      (H.toSSet.toSimplicialObjectHomotopy.sSetChainComplexMap R).hom (n + 1) (n + 2) -
    (TopCat.toSSet.obj A).ιChainComplex s ≫
      (K.toSSet.toSimplicialObjectHomotopy.sSetChainComplexMap R).hom (n + 1) (n + 2)
  have hb := fAu R
    H.toSSet.toSimplicialObjectHomotopy K.toSSet.toSimplicialObjectHomotopy s
    (fun i j => fAv H K
      ((TopCat.toSSet.obj A).δ i s) (fq i) j)
  apply gjX R _ _ _ _ _ _ _ b
  rw [hb]
  abel
theorem aeQy (R : C) (X : TopCat.{w})
    {n : ℕ} {x y : X} {a : GenLoop (Fin (n + 1)) X x}
    {b : GenLoop (Fin (n + 1)) X y} {p : Path x y}
    (H : GenLoop.aYv p a b) :
    b34 R X a = b34 R X b := by
  let D : TopCat.{w} := SimplexCategory.toTop.obj ⦋n + 1⦌
  let s : (TopCat.toSSet.obj D) _⦋n + 1⦌ := ⟨𝟙 D⟩
  let e := Classical.choose (cFz (n + 1))
  let eD : C(D, I^(Fin (n + 1))) :=
    ⟨fun z => e z.down, e.continuous.comp Homeomorph.ulift.continuous⟩
  let lift {z : X} (c : GenLoop (Fin (n + 1)) X z) : D ⟶ X :=
    (bzB X c).down
  let H' : TopCat.Homotopy (lift a) (lift b) := H.toHomotopy.compContinuousMap eD
  let K' : TopCat.Homotopy
      (lift (GenLoop.const : GenLoop (Fin (n + 1)) X x))
      (lift (GenLoop.const : GenLoop (Fin (n + 1)) X y)) :=
    (GenLoop.aYv.const (N := Fin (n + 1)) p).toHomotopy.compContinuousMap eD
  have himage {z : X} (c : GenLoop (Fin (n + 1)) X z) :
      (TopCat.toSSet.map (lift c)).app _ s = bzB X c :=
    ULift.ext _ _ (Category.id_comp (lift c))
  have q7 {z : X} (c : GenLoop (Fin (n + 1)) X z) (j : Fin (n + 2)) :
      (TopCat.toSSet.obj X).δ j ((TopCat.toSSet.map (lift c)).app _ s) =
        (TopCat.toSSet.obj X).δ j
          ((TopCat.toSSet.map (lift (GenLoop.const : GenLoop (Fin (n + 1)) X z))).app _ s) := by
    rw [himage, himage, cFA, cFA]
  have htrace (j : Fin (n + 2)) (time : unitInterval)
      (z : stdSimplex ℝ (Fin (n + 1))) :
      H' (time, D.toSSetObjEquiv _ ((TopCat.toSSet.obj D).δ j s) z) =
        K' (time, D.toSSetObjEquiv _ ((TopCat.toSSet.obj D).δ j s) z) := by
    change H.toHomotopy (time, e (stdSimplex.map j.succAbove z)) = p time
    apply H.bHs time
      ⟨e (stdSimplex.map j.succAbove z), ?_⟩
    apply (Classical.choose_spec (cFz (n + 1)) _).mp
    refine ⟨j, ?_⟩
    change FunOnFinite.linearMap ℝ ℝ j.succAbove (z : Fin (n + 1) → ℝ) j = 0
    simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
  have heq := aeQx R
    H' K' s (q7 a) (q7 b) htrace
  simpa only [himage, fAs,
    b34, bRy] using heq
theorem aeOb (R : C) (X : TopCat.{w})
    {n : ℕ} {x y : X} (p : Path x y) (a : GenLoop (Fin (n + 1)) X x) :
    b34 R X (GenLoop.cdU p a) =
      b34 R X a :=
  (aeQy R X
    (GenLoop.d19 p a)).symm
end PoincareMT.Proofs.M59
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory HomologicalComplex
universe u
namespace PoincareMT.Proofs.M59
open M02.Topology
theorem aePR {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.normalizedChainComplexMap f akY ≫
      B.fromNormalizedChainComplex akY =
    A.fromNormalizedChainComplex akY ≫
      SSet.chainComplexMap f akY := by
  apply (cancel_epi (A.toNormalizedChainComplex akY)).mp
  simp only [← Category.assoc, SSet.toNormalizedChainComplex_normalizedChainComplexMap]
  rw [Category.assoc, SSet.toNormalizedChainComplex_fromNormalizedChainComplex,
    SSet.toNormalizedChainComplex_fromNormalizedChainComplex]
  exact SSet.chainComplexMap_PInfty f akY
variable {X Y : Type u} [Qb X] [Qb Y]
def jcI {A : SSet.{u}}
    (χ : A ⟶ TopCat.toSSet.obj (TopCat.of X)) :
    A.normalizedChainComplex akY.{u} ⟶ zY X :=
  A.fromNormalizedChainComplex akY ≫
    SSet.chainComplexMap χ akY
set_option backward.isDefEq.respectTransparency false in
theorem aeNX {A B : SSet.{u}}
    (χ : A ⟶ TopCat.toSSet.obj (TopCat.of X))
    (ψ : B ⟶ TopCat.toSSet.obj (TopCat.of Y))
    (a : A ⟶ B) (f : C(X, Y))
    (h : a ≫ ψ = χ ≫ TopCat.toSSet.map (TopCat.ofHom f)) :
    SSet.normalizedChainComplexMap a akY ≫
      jcI ψ =
    jcI χ ≫ aju.map (TopCat.ofHom f) := by
  dsimp only [jcI]
  rw [← Category.assoc, aePR, Category.assoc]
  change _ = _ ≫ SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) _
  have hm := ((SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj
    akY).congr_map h
  simp only [Functor.map_comp] at hm
  simpa only [Category.assoc] using
    congrArg (fun k => A.fromNormalizedChainComplex akY ≫ k) hm
theorem aeNW {A : SSet.{u}}
    (χ : A ⟶ TopCat.toSSet.obj (TopCat.of X)) :
    QuasiIso (jcI χ) ↔
      QuasiIso (SSet.chainComplexMap χ akY.{u}) := by
  exact quasiIso_iff_comp_left (A.fromNormalizedChainComplex akY)
    (SSet.chainComplexMap χ akY)
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory
open scoped Simplicial
universe u
namespace PoincareMT.Proofs.M59
open M02.Topology
theorem aePZ {X : SSet.{u}}
    (f : X ⟶ X) (n : ℕ)
    (hfree : ∀ s : X.nonDegenerate n, f.app _ s.val ≠ s.val)
    (s : X.nonDegenerate n) :
    (fBU X n).repr
      ((SSet.normalizedChainComplexMap f akY).f n
        (fBU X n s)) s = 0 := by
  classical
  change jcN X n
    ((SSet.normalizedChainComplexMap f akY).f n
      (fBU X n s)) s = 0
  rw [aeP0]
  have hm := congrArg (fun g => g (ULift.up (1 : ℤ)))
    (SSet.ι_normalizedChainComplexMap_f f akY s.val)
  change (SSet.normalizedChainComplexMap f akY).f n
      (X.ιNormalizedChainComplex (R := akY) s.val (ULift.up 1)) =
    X.ιNormalizedChainComplex (R := akY) (f.app _ s.val) (ULift.up 1) at hm
  rw [hm]
  by_cases hs : f.app _ s.val ∈ X.nonDegenerate n
  · have hc := ski X n ⟨f.app _ s.val, hs⟩ 1
    rw [hc]
    apply Finsupp.single_eq_of_ne
    intro h
    exact hfree s (congrArg Subtype.val h).symm
  · rw [X.ιNormalizedChainComplex_eq_zero (f.app _ s.val)
      ((X.mem_degenerate_iff_notMem_nonDegenerate _).mpr hs)]
    change (jcN X n 0) s = 0
    simp only [map_zero, Finsupp.zero_apply]
theorem aeP1 {X : SSet.{u}}
    (f : X ⟶ X) (N : ℕ) [∀ i, Finite (X.nonDegenerate i)]
    (hfree : ∀ i ≤ N, ∀ s : X.nonDegenerate i, f.app _ s.val ≠ s.val) :
    ChainComplex.fBI
      (SSet.normalizedChainComplexMap f akY.{u}) N = 0 := by
  apply ChainComplex.aePG _ N
    (fun i => X.nonDegenerate i) (fBU X)
  intro i hi s
  exact aePZ f i (hfree i hi) s
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open scoped BigOperators unitInterval
universe u
namespace PoincareMT.Proofs.M59
open M02.Topology
variable {J : Type u} [PartialOrder J] [Fintype J]
def dLO (s : Finset J) (z : J → ℝ) : ℝ :=
  ∑ i ∈ s, z i
def bpO (s : Finset J) : Set (aJm J).space :=
  {z | 0 < dLO s z.val}
theorem skf (s : Finset J) :
    IsOpen (bpO s) := by
  apply isOpen_lt continuous_const
  exact continuous_finsetSum s (fun i _ =>
    (continuous_apply i).comp continuous_subtype_val)
open scoped Classical in
def bKE (s : Finset J) (z : J → ℝ) (i : J) : ℝ :=
  if i ∈ s then z i / dLO s z else 0
omit [PartialOrder J] [Fintype J] in
theorem skp (s : Finset J) (z : J → ℝ)
    (hz : dLO s z ≠ 0) :
    dLO s (bKE s z) = 1 := by
  classical
  simp only [dLO, bKE,
    Finset.sum_ite_mem, Finset.inter_self]
  rw [← Finset.sum_div]
  exact div_self hz
theorem nJd (s : Finset J)
    (z : bpO s) :
    bKE s z.val.val ∈ (aJm J).space := by
  classical
  have hz := (bQB J z.val.val).mp z.val.property
  have hpos : 0 < dLO s z.val.val := z.property
  apply (bQB J _).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [bKE]
    split_ifs
    · exact div_nonneg (hz.1 i) hpos.le
    · exact le_rfl
  · simp only [bKE, Finset.sum_ite_mem, Finset.univ_inter]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hpos)
  · intro i j hi hj
    apply hz.2.2 i j
    · intro h
      simp only [bKE, h, zero_div, ite_self] at hi
      exact hi rfl
    · intro h
      simp only [bKE, h, zero_div, ite_self] at hj
      exact hj rfl
theorem nJf (s : Finset J) :
    Qq (fun z : bpO s =>
      bKE s z.val.val) := by
  classical
  apply continuous_pi
  intro i
  dsimp only [bKE]
  split_ifs
  · exact ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_subtype_val)).div
      (continuous_finsetSum s (fun j _ => (continuous_apply j).comp
        (continuous_subtype_val.comp continuous_subtype_val)))
      (fun z => ne_of_gt z.property)
  · exact continuous_const
def skl (s : Finset J) :
    C(bpO s, bpO s) := by
  classical
  refine ⟨fun z => ⟨⟨bKE s z.val.val,
    nJd s z⟩, ?_⟩, ?_⟩
  · change 0 < dLO s (bKE s z.val.val)
    rw [skp s _ (ne_of_gt z.property)]
    exact zero_lt_one
  · exact ((nJf s).subtype_mk _).subtype_mk _
theorem nJe (s : Finset J)
    (z : (aJm J).space) (hz : ∀ i ∉ s, z.val i = 0) :
    dLO s z.val = 1 := by
  classical
  rw [dLO,
    Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hz i hi)]
  exact ((bQB J z.val).mp z.property).2.1
theorem skm (s : Finset J)
    (z : (aJm J).space) (hz : ∀ i ∉ s, z.val i = 0) :
    bKE s z.val = z.val := by
  classical
  funext i
  simp only [bKE, nJe s z hz,
    div_one]
  split_ifs with hi
  · rfl
  · exact (hz i hi).symm
theorem skq (s : Finset J)
    (z : bpO s) (t : I) :
    (fun i => (1 - (t : ℝ)) * z.val.val i +
      (t : ℝ) * bKE s z.val.val i) ∈
        (aJm J).space ∧
    0 < dLO s (fun i => (1 - (t : ℝ)) * z.val.val i +
      (t : ℝ) * bKE s z.val.val i) := by
  classical
  let r := bKE s z.val.val
  have hz := (bQB J z.val.val).mp z.val.property
  have hr := (bQB J r).mp (nJd s z)
  have hsupp (i : J) (hi : (1 - (t : ℝ)) * z.val.val i + (t : ℝ) * r i ≠ 0) :
      z.val.val i ≠ 0 := by
    intro h
    have hri : r i = 0 := by
      simp only [r, bKE, h, zero_div, ite_self]
    simp only [h, hri, mul_zero, add_zero] at hi
    exact hi rfl
  constructor
  · apply (bQB J _).mpr
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (hz.1 i))
        (mul_nonneg t.property.1 (hr.1 i))
    · change (∑ i : J, ((1 - (t : ℝ)) * z.val.val i + (t : ℝ) * r i)) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hz.2.1, hr.2.1]
      ring
    · intro i j hi hj
      exact hz.2.2 i j (hsupp i hi) (hsupp j hj)
  · change 0 < ∑ i ∈ s, ((1 - (t : ℝ)) * z.val.val i + (t : ℝ) * r i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show (∑ i ∈ s, r i) = 1 from
        skp s _ (ne_of_gt z.property), mul_one]
    rcases lt_or_eq_of_le t.property.2 with ht | ht
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) z.property) t.property.1
    · rw [ht]
      norm_num
def nJg (s : Finset J) :
    (ContinuousMap.id (bpO s)).Homotopy (skl s) where
  toFun q := ⟨⟨fun i => (1 - (q.1 : ℝ)) * q.2.val.val i +
    (q.1 : ℝ) * bKE s q.2.val.val i,
    (skq s q.2 q.1).1⟩,
    (skq s q.2 q.1).2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).add
      ((continuous_subtype_val.comp continuous_fst).mul ((continuous_apply i).comp
        ((nJf s).comp continuous_snd)))
  map_zero_left z := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change (1 - (0 : ℝ)) * z.val.val i +
      0 * bKE s z.val.val i = z.val.val i
    ring
  map_one_left z := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change (1 - (1 : ℝ)) * z.val.val i +
      1 * bKE s z.val.val i =
        bKE s z.val.val i
    ring
theorem aeP7 (s : Finset J)
    (z : bpO s) (hz : ∀ i ∉ s, z.val.val i = 0) (t : I) :
    nJg s (t, z) = z := by
  apply Subtype.ext
  apply Subtype.ext
  change (fun i => (1 - (t : ℝ)) * z.val.val i +
    (t : ℝ) * bKE s z.val.val i) = z.val.val
  rw [skm s z.val hz]
  funext i
  ring
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory
open scoped Simplicial
universe u
namespace PoincareMT.Proofs.M59
open M02.Topology
variable {J : Type u} [PartialOrder J] [Fintype J]
theorem aeQn {n : ℕ} (s : (nerve J) _⦋n⦌)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    (stdSimplex.map s.obj t).val ∈ (aJm J).space := by
  classical
  have hrange (j : J) (hj : (stdSimplex.map s.obj t).val j ≠ 0) :
      ∃ i, s.obj i = j := by
    by_contra! h
    apply hj
    change FunOnFinite.linearMap ℝ ℝ s.obj t.val j = 0
    simp only [FunOnFinite.linearMap_apply_apply]
    apply Finset.sum_eq_zero
    intro i hi
    exact ((h i) (Finset.mem_filter.mp hi).2).elim
  apply (bQB J _).mpr
  refine ⟨(stdSimplex.map s.obj t).property.1,
    (stdSimplex.map s.obj t).property.2, ?_⟩
  intro i j hi hj
  obtain ⟨a, rfl⟩ := hrange i hi
  obtain ⟨b, rfl⟩ := hrange j hj
  exact (le_total a b).imp (fun h => s.monotone h) (fun h => s.monotone h)
def fBV {n : ℕ} (s : (nerve J) _⦋n⦌) :
    C(stdSimplex ℝ (Fin (n + 1)), (aJm J).space) where
  toFun t := ⟨(stdSimplex.map s.obj t).val, aeQn s t⟩
  continuous_toFun := (continuous_subtype_val.comp
    (stdSimplex.continuous_map s.obj)).subtype_mk _
theorem skn {n m : SimplexCategory} (f : n ⟶ m)
    (s : (nerve J).obj (Opposite.op m)) :
    (fBV s).comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩ =
      fBV ((nerve J).map f.op s) := by
  ext t : 1
  apply Subtype.ext
  change (stdSimplex.map s.obj (stdSimplex.map f t)).val = _
  rw [stdSimplex.map_comp_apply]
  rfl
def nJn (A : SSet.{u}) (X : TopCat.{u})
    (F : ∀ n : SimplexCategory, A.obj (Opposite.op n) →
      C(stdSimplex ℝ (Fin (n.len + 1)), X))
    (hF : ∀ {n m : SimplexCategory} (f : n ⟶ m) (s : A.obj (Opposite.op m)),
      (F m s).comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩ =
        F n (A.map f.op s)) : A ⟶ TopCat.toSSet.obj X where
  app n := ↾fun s => (X.toSSetObjEquiv n).symm (F n.unop s)
  naturality {n m} f := by
    apply ConcreteCategory.hom_ext
    intro s
    change (X.toSSetObjEquiv m).symm (F m.unop (A.map f s)) =
      (TopCat.toSSet.obj X).map f ((X.toSSetObjEquiv n).symm (F n.unop s))
    exact (congrArg (X.toSSetObjEquiv m).symm (hF f.unop s).symm).trans
      (TopCat.toSSetObjEquiv_symm_naturality f.unop (F n.unop s)).symm
def cVi (J : Type u) [PartialOrder J] [Fintype J] :
    nerve J ⟶ TopCat.toSSet.obj (TopCat.of (aJm J).space) :=
  nJn (nerve J) (TopCat.of (aJm J).space)
    (fun _ s => fBV s) (fun f s => skn f s)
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
variable {E X : Type u} [Qb E] [Qb X]
  (p : C(E, X)) (A : SSet.{u}) (χ : A ⟶ TopCat.toSSet.obj (TopCat.of X))
def co8 : SSet.{u} where
  obj n := {z : A.obj n × (TopCat.toSSet.obj (TopCat.of E)).obj n //
    (TopCat.toSSet.map (TopCat.ofHom p)).app n z.2 = χ.app n z.1}
  map {n m} f := ↾fun z => ⟨(A.map f z.val.1,
      (TopCat.toSSet.obj (TopCat.of E)).map f z.val.2), by
    dsimp only
    rw [NatTrans.naturality_apply, z.property, ← NatTrans.naturality_apply]⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    exact Prod.ext (by simp) (by simp)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    exact Prod.ext (by simp) (by simp)
def nI8 : co8 p A χ ⟶ A where
  app _ := ↾fun z => z.val.1
def dH7 : co8 p A χ ⟶
    TopCat.toSSet.obj (TopCat.of E) where
  app _ := ↾fun z => z.val.2
theorem aeQh [CompactSpace E] [T2Space X]
    (hp : Qu p) (x : X) : Finite (p ⁻¹' {x}) := by
  let := (hp x).discreteTopology_fiber
  let : CompactSpace (p ⁻¹' {x}) := isCompact_iff_compactSpace.mp
    (isClosed_singleton.preimage p.continuous).isCompact
  exact finite_of_compact_of_discrete
def aeQi (n : ℕ) : (co8 p A χ) _⦋n⦌ →
    Σ s : A _⦋n⦌,
      p ⁻¹' {(TopCat.of X).toSSetObjEquiv _ (χ.app _ s) (stdSimplex.vertex 0)} :=
  fun z => ⟨z.val.1, ⟨(TopCat.of E).toSSetObjEquiv _ z.val.2 (stdSimplex.vertex 0), by
    have h := congrArg (fun s => (TopCat.of X).toSSetObjEquiv _ s (stdSimplex.vertex 0))
      z.property
    exact h⟩⟩
theorem aeQj (hp : Qu p) (n : ℕ) :
    Function.Injective (aeQi p A χ n) := by
  intro z w h
  have hbase : z.val.1 = w.val.1 := congrArg Sigma.fst h
  have hpoint : (TopCat.of E).toSSetObjEquiv _ z.val.2 (stdSimplex.vertex 0) =
      (TopCat.of E).toSSetObjEquiv _ w.val.2 (stdSimplex.vertex 0) :=
    congrArg (fun z => z.2.val) h
  apply Subtype.ext
  apply Prod.ext hbase
  apply ((TopCat.of E).toSSetObjEquiv _).injective
  apply ContinuousMap.coe_injective
  apply hp.eq_of_comp_eq ((TopCat.of E).toSSetObjEquiv _ z.val.2).continuous
    ((TopCat.of E).toSSetObjEquiv _ w.val.2).continuous _ (stdSimplex.vertex 0) hpoint
  have hz := z.property
  have hw := w.property
  rw [hbase] at hz
  have heq := hz.trans hw.symm
  exact congrArg (fun s => ((TopCat.of X).toSSetObjEquiv _ s).toFun) heq
theorem qRa [CompactSpace E] [T2Space X]
    (hp : Qu p) (n : ℕ) [Finite (A _⦋n⦌)] :
    Finite ((co8 p A χ) _⦋n⦌) := by
  let hfinite (s : A _⦋n⦌) := aeQh p hp
    ((TopCat.of X).toSSetObjEquiv _ (χ.app _ s) (stdSimplex.vertex 0))
  exact Finite.of_injective _ (aeQj p A χ hp n)
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Topology unitInterval
universe u v w
namespace GenLoop.aYv
open PoincareMT.Proofs.M02
variable {N : Type w} [Finite N] {X : Type u} {Y : Type v}
  [Qb X] [Qb Y]
def gKN {f g : C(X, Y)} (H : f.Homotopy g) {x : X} (a : GenLoop N X x) :
    aYv (H.evalAt x) (a2q f rfl a) (a2q g rfl a) where
  toHomotopy := H.comp (ContinuousMap.Homotopy.refl a.val)
  bHs t z := congrArg (fun x => H (t, x)) (GenLoop.boundary a z z.2)
theorem aePo {x y : X} {p : Path x y}
    {a c : GenLoop N X x} {b d : GenLoop N X y}
    (H : aYv p a b) (G : aYv p c d) (h : GenLoop.Homotopic a c) :
    GenLoop.Homotopic b d := by
  obtain ⟨K⟩ := h
  obtain ⟨L⟩ := ((ofRel K).trans G).nIY (Path.Homotopic.refl_trans p)
  exact H.ska L
end GenLoop.aYv
namespace PoincareMT.Proofs.M59
open PoincareMT.Proofs.M02
theorem aePp
    {N : Type w} [Finite N] {X : Type u} {Y : Type v}
    [Qb X] [Qb Y] (f : C(X, Y)) (g : C(Y, X))
    (H : (g.comp f).Homotopy (ContinuousMap.id X)) (x : X) :
    Function.Injective (beL N f (rfl : f x = f x)) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro a b h
  apply Quotient.sound
  exact (GenLoop.aYv.gKN H a).aePo
    (GenLoop.aYv.gKN H b)
    (e66 g rfl (Quotient.exact h))
def cNO {X : Type u} [Qb X] (t : I) : C(C(I, X), X) :=
  ⟨fun f => f t, by fun_prop⟩
def nI5 {X : Type u} [Qb X] : C(X, C(I, X)) :=
  ⟨ContinuousMap.const I, ContinuousMap.continuous_const'⟩
private def g5c : C(I × I, I) :=
  ⟨fun v => unitInterval.symm v.1 * v.2, by
    apply Continuous.subtype_mk
    change Continuous (fun v : I × I => (1 - (v.1 : ℝ)) * (v.2 : ℝ))
    fun_prop⟩
def aePq {X : Type u} [Qb X] :
    (ContinuousMap.id C(I, X)).Homotopy
      (nI5.comp (cNO 0)) where
  toFun v := ⟨fun s => v.2 (g5c (v.1, s)),
    v.2.continuous.comp (g5c.continuous.comp (continuous_const.prodMk continuous_id))⟩
  continuous_toFun := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun v : (I × C(I, X)) × I => v.1.2 (g5c (v.1.1, v.2)))
    exact (continuous_snd.comp continuous_fst).eval
      (g5c.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  map_zero_left f := by ext s; simp [g5c]
  map_one_left f := by ext s; simp [g5c, nI5, cNO]
theorem aePr
    {N : Type w} [Finite N] {X : Type u} [Qb X] (r : C(I, X)) :
    Function.Injective (beL N (cNO 0) (rfl : r 0 = r 0)) :=
  aePp
    (cNO 0) nI5 aePq.symm r
theorem aeOJ
    {N : Type w} [Finite N] {X : Type u} [Qb X] (r : C(I, X))
    (h : Subsingleton (Jb N X (r 0))) :
    Subsingleton (Jb N C(I, X) r) :=
  ⟨fun _a _b => aePr r (h.elim _ _)⟩
end PoincareMT.Proofs.M59
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology unitInterval
noncomputable section
namespace PoincareMT
def fBF (n : Nat) : TopologicalSpace.Opens ((Fin n → ℝ) × aW) :=
  ⟨{p | p.2 ≠ 0}, isClosed_singleton.isOpen_compl.preimage continuous_snd⟩
def fBG (n : Nat) : C((Fin n → I) × q9, fBF n) :=
  ⟨fun p => ⟨(fun i => (p.1 i : ℝ), p.2.val), by
      change p.2.val ≠ 0
      intro hz
      simpa only [hz, norm_zero, zero_ne_one] using p.2.property⟩, by
    exact ((continuous_pi fun i => continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_fst)).prodMk continuous_snd.subtype_val).subtype_mk _⟩
def nIR (n : Nat) : C(fBF n, (Fin n → I) × q9) :=
  ⟨fun p => (fun i => projIcc 0 1 zero_le_one (p.val.1 i),
    ⟨Proofs.lT.aCW p.val.2, Proofs.lT.dj2 p.property⟩), by
    apply Continuous.prodMk
    · exact continuous_pi fun i => continuous_projIcc.comp
        ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val))
    · apply Continuous.subtype_mk
      apply continuous_iff_continuousAt.mpr
      intro p
      exact (Proofs.lT.faC p.property).continuousAt.comp
        (f := fun q : fBF n => q.val.2)
        (continuous_snd.comp continuous_subtype_val).continuousAt⟩
theorem aeNo (n : Nat) (p : (Fin n → I) × q9) :
    nIR n (fBG n p) = p := by
  apply Prod.ext
  · funext i
    exact projIcc_val zero_le_one (p.1 i)
  · apply Subtype.ext
    exact Proofs.lT.cYc p.2.property
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory Limits HomologicalComplex Set
universe u
namespace PoincareMT.Proofs.M59
open M02.Topology
variable {X : Type u} [Qb X] [T2Space X]
  [Qd (Qa Real (Fin 3)) X] [SimplyConnectedSpace X]
theorem aeNv
    (x0 : X) (amp : ¬Qo (univ : Set X)) :
    IsZero (ayQ X 3) := by
  classical
  let : LocallyCompactSpace X :=
    ChartedSpace.locallyCompactSpace (Qa Real (Fin 3)) X
  obtain ⟨omega, hgen, hlocal⟩ := eyw x0
  choose basis hbasis using hgen
  have hzero (a : ayQ X 3) : a = 0 := by
    obtain ⟨x, hx⟩ := aeNw amp 3 a
    let A : aiG (univ : Set X) 3 :=
      a9o (univ : Set X)ᶜ 3 a
    have cFZ (y : X) :
        ahH (subset_univ ({y} : Set X)) 3 A =
          a9o ({y}ᶜ : Set X) 3 a :=
      sjO _ 3 a
    have hconstant := fpc 3
      omega basis hbasis hlocal A
    apply aeNx 3
      (fun K hK => (edE K hK).1 0)
      (fun K hK => (edE K hK).2) a
    intro y
    have he := hconstant.apply_eq_of_preconnectedSpace y x
    rw [cFZ y, cFZ x, hx, map_zero] at he
    apply (basis y).symm.injective
    rw [map_zero]
    exact he
  exact ModuleCat.isZero_iff_subsingleton.mpr
    ⟨fun a b => (hzero a).trans (hzero b).symm⟩
theorem aeMA
    (x : X) (amp : ¬Qo (univ : Set X))
    (nIS : Subsingleton (HomotopyGroup.Pi 2 X x)) :
    Subsingleton (HomotopyGroup.Pi 3 X x) := by
  have hzero := aeNv x amp
  have nW (k : Nat) (hk : 1 ≤ k) (hk' : k ≤ 2) :
      Subsingleton (HomotopyGroup.Pi k X x) := by
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · exact HomotopyGroup.pi1EquivFundamentalGroup.injective.subsingleton
    · exact nIS
  constructor
  intro a b
  apply M02.edF (TopCat.of X) x 1 nW
  exact hzero.eq_of_tgt _ _
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology unitInterval
noncomputable section
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qf (𝓡 3) ∞ M]
def eru (gamma : yW (M := M)) :
    C(Metric.sphere (0 : aW) 1, M) :=
  ⟨fun z => gamma ⟨z.val, mem_sphere_zero_iff_norm.mp z.property⟩,
    gamma.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
theorem lbI (gamma : yW (M := M)) :
    a9Q gamma ↔ (eru gamma).Nullhomotopic := by
  constructor
  · rintro ⟨F, hF, fq⟩
    refine ⟨F 0, ⟨{
      toFun := fun p => F ((1 - (p.1 : ℝ)) • p.2.val)
      continuous_toFun := hF.comp
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd))
      map_zero_left := ?_
      map_one_left := ?_ }⟩⟩
    · intro z
      simpa [eru] using fq ⟨z.val, mem_sphere_zero_iff_norm.mp z.property⟩
    · intro z
      simp
  · intro h
    obtain ⟨F, hF⟩ := Proofs.M59.oCY (eru gamma) h
    refine ⟨F, F.continuous, ?_⟩
    intro z
    exact hF ⟨z.val, mem_sphere_zero_iff_norm.mpr z.property⟩
def aeNa {gamma delta : yW (M := M)} (p : Path gamma delta) :
    (eru gamma).Homotopy (eru delta) where
  toFun q := p q.1 ⟨q.2.val, mem_sphere_zero_iff_norm.mp q.2.property⟩
  continuous_toFun := Proofs.lT.d3m.comp
    ((p.continuous.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  map_zero_left _ := congrArg (fun g : yW (M := M) => g _) p.source
  map_one_left _ := congrArg (fun g : yW (M := M) => g _) p.target
theorem joW {gamma delta : yW (M := M)}
    (p : Path gamma delta) (hdelta : a9Q delta) : a9Q gamma := by
  apply (lbI gamma).mpr
  obtain ⟨y, hy⟩ := (lbI delta).mp hdelta
  exact ⟨y, (show (eru gamma).Homotopic (eru delta) from
    ⟨aeNa p⟩).trans hy⟩
theorem aeNb (x : M) (gamma : yW (M := M))
    (h : jz0 x gamma) : a9Q gamma := by
  obtain ⟨H, hH, h0, h1⟩ := h
  exact joW ⟨⟨H, hH⟩, h0, h1⟩ ⟨fun _ => x, continuous_const, fun _ => rfl⟩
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
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qf (𝓡 3) ∞ M]
def e7Y (C : ℝ × (M × M) → M) (t : I)
    (delta gamma : yW (M := M))
    (hC : ∀ z : q9,
      Qk (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (t, delta z, gamma z)) : yW (M := M) := by
  classical
  exact if t = 0 then gamma else if t = 1 then delta
    else g4y C t delta gamma hC
theorem aeNM (C : ℝ × (M × M) → M)
    (h0 : ∀ p q, C (0, p, q) = q) (t : I)
    (delta gamma : yW (M := M))
    (h1 : ∀ z, C (1, delta z, gamma z) = delta z)
    (hC : ∀ z : q9,
      Qk (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (t, delta z, gamma z)) (z : q9) :
    e7Y C t delta gamma hC z = C (t, delta z, gamma z) := by
  classical
  unfold e7Y
  split_ifs with ht ht
  · subst t
    exact (h0 _ _).symm
  · subst t
    exact (h1 z).symm
  · exact kEg C t delta gamma hC z
theorem aeNN (C : ℝ × (M × M) → M)
    (hdiag : ∀ t p, C (t, p, p) = p) (t : I) (p : M)
    (hC : ∀ z : q9,
      Qk (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (t, aky p z, aky p z)) :
    e7Y C t (aky p) (aky p) hC = aky p := by
  classical
  unfold e7Y
  split_ifs
  · rfl
  · rfl
  · exact Proofs.lT.gnd (funext fun _ => hdiag t p)
      (funext fun _ => hdiag t p)
theorem aeNO {X : Type v} [Qb X]
    (C : ℝ × (M × M) → M) (h0 : ∀ p q, C (0, p, q) = q)
    (t : X → I) (delta gamma : X → yW (M := M))
    (h1 : ∀ x z, C (1, delta x z, gamma x z) = delta x z)
    (hC : ∀ x (z : q9),
      Qk (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (t x, delta x z, gamma x z))
    (ht : Continuous t) (hd : Continuous delta) (hg : Continuous gamma) :
    Continuous (fun x => e7Y C (t x) (delta x) (gamma x) (hC x)) :=
  sjH
    (aeMQ C (fun x => (t x : ℝ)) delta gamma hC
      (continuous_subtype_val.comp ht) hd hg)
    (fun x z => (aeNM C h0 (t x) (delta x) (gamma x) (h1 x) (hC x) z).trans
      (kEg C (t x) (delta x) (gamma x) (hC x) z).symm)
def aeNP {X : Type v} [Qb X]
    (C : ℝ × (M × M) → M) (h0 : ∀ p q, C (0, p, q) = q)
    (F G : C(X, yW (M := M)))
    (h1 : ∀ x z, C (1, G x z, F x z) = G x z)
    (hC : ∀ (t : I) x (z : q9),
      Qk (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (t, G x z, F x z)) : F.Homotopy G := by
  classical
  exact {
    toFun := fun p => e7Y C p.1 (G p.2) (F p.2) (hC p.1 p.2)
    continuous_toFun := aeNO C h0 Prod.fst
      (fun p : I × X => G p.2) (fun p : I × X => F p.2)
      (fun p => h1 p.2) (fun p => hC p.1 p.2)
      continuous_fst (G.continuous.comp continuous_snd) (F.continuous.comp continuous_snd)
    map_zero_left := fun _ => by simp [e7Y]
    map_one_left := fun _ => by simp [e7Y] }
theorem aeNj [T2Space M]
    (hcompact : Qo (univ : Set M)) :
    ∃ U : Set (M × M), IsOpen U ∧ diagonal M ⊆ U ∧
      ∀ {X : Type v} [Qb X] (F G : C(X, yW (M := M))),
        (∀ x z, (G x z, F x z) ∈ U) →
        ∃ H : F.Homotopy G, ∀ t x p,
          F x = aky p → G x = aky p → H (t, x) = aky p := by
  obtain ⟨C, U, hU, hdiag, h0, h1, hfix, hC⟩ :=
    Proofs.lT.eHW (𝓡 3) hcompact 1
  refine ⟨U, hU, hdiag, ?_⟩
  intro X _ F G hFG
  let H := aeNP C h0 F G (fun x z => h1 _ (hFG x z))
    (fun t x z => hC _ ⟨t.property, hFG x z⟩)
  refine ⟨H, ?_⟩
  intro t x p hF hG
  change e7Y C t (G x) (F x) _ = _
  have hh : ∀ z : q9,
      Qk (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (t, aky p z, aky p z) := by
    intro z
    simpa only [hF, hG, Nat.cast_one] using hC (t, G x z, F x z) ⟨t.property, hFG x z⟩
  simpa only [hF, hG] using aeNN C hfix t p hh
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Topology unitInterval
noncomputable section
universe u
namespace PoincareMT
def d18 : C(I, Fin 2 → I) :=
  ⟨fun t i => if i = 0 then 1 else t, by
    apply continuous_pi
    intro i
    by_cases hi : i = 0 <;> simp only [hi, if_true, if_false]
    · exact continuous_const
    · exact continuous_id⟩
theorem aeNy
    {M : Type u} [Qb M] [Qd lQ M]
    [Qf (𝓡 3) ∞ M] {x : M}
    (gamma : GenLoop (Fin 2) (yW (M := M)) (aky x)) :
    daW x gamma.val := by
  constructor
  · intro z hz
    apply GenLoop.boundary gamma z
    rcases hz with h | h | h
    · exact ⟨0, Or.inl h⟩
    · exact ⟨1, Or.inl h⟩
    · exact ⟨1, Or.inr h⟩
  · intro z hz
    exact ⟨x, GenLoop.boundary gamma z ⟨0, Or.inr hz⟩⟩
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qf (𝓡 3) ∞ M]
theorem aeNz {x : M}
    {gamma delta : GenLoop (Fin 2) (yW (M := M)) (aky x)}
    (h : GenLoop.Homotopic gamma delta) :
    ContinuousMap.HomotopicWith gamma.val delta.val (daW x) := by
  obtain ⟨H⟩ := h
  refine ⟨{ toHomotopy := H.toHomotopy, prop' := ?_ }⟩
  intro t
  exact aeNy
    ⟨H.toHomotopy.curry t, fun z hz => (H.eq_fst t hz).trans (GenLoop.boundary gamma z hz)⟩
theorem aeM5 (z0 : q9) (x : M)
    (hpi : Subsingleton (HomotopyGroup.Pi 2 M x))
    (gamma delta : GenLoop (Fin 2) (yW (M := M)) (aky x)) :
    ContinuousMap.HomotopicWith gamma.val delta.val (daW x) ↔
      GenLoop.Homotopic gamma delta := by
  refine ⟨?_, aeNz⟩
  rintro ⟨H⟩
  let B : C((Fin 2 → I), M) := (Proofs.lT.e9D z0).comp
    (H.toContinuousMap.comp
      ⟨fun z => (z 0, d18 (z 1)), by fun_prop⟩)
  have hB (z : Fin 2 → I) (hz : z ∈ Cube.boundary (Fin 2)) : B z = x := by
    change H (z 0, d18 (z 1)) z0 = x
    rcases (nIO z).mp hz with h | h | h | h
    · rw [h, H.apply_zero]
      exact congrArg (fun g : yW (M := M) => g z0)
        (GenLoop.boundary gamma (d18 (z 1)) ⟨0, Or.inr rfl⟩)
    · rw [h, H.apply_one]
      exact congrArg (fun g : yW (M := M) => g z0)
        (GenLoop.boundary delta (d18 (z 1)) ⟨0, Or.inr rfl⟩)
    · have he := (H.prop (z 0)).1 (d18 (z 1))
        (Or.inr (Or.inl (by simpa [d18] using h)))
      change H (z 0, d18 (z 1)) = _ at he
      rw [he]
      rfl
    · have he := (H.prop (z 0)).1 (d18 (z 1))
        (Or.inr (Or.inr (by simpa [d18] using h)))
      change H (z 0, d18 (z 1)) = _ at he
      rw [he]
      rfl
  let b : GenLoop (Fin 2) M x := ⟨B, hB⟩
  obtain ⟨J⟩ : GenLoop.Homotopic b GenLoop.const :=
    Quotient.exact (hpi.elim (⟦b⟧ : HomotopyGroup.Pi 2 M x) ⟦GenLoop.const⟧)
  let pair : C(I × I, Fin 2 → I) :=
    ⟨fun p i => if i = 0 then p.1 else p.2, by
      apply continuous_pi
      intro i
      by_cases hi : i = 0 <;> simp only [hi, if_true, if_false]
      · exact continuous_fst
      · exact continuous_snd⟩
  have kEl (s : I) (v : Fin 2 → I) (hv : v ∈ Cube.boundary (Fin 2)) :
      J (s, v) = x := (J.eq_fst s hv).trans (GenLoop.boundary b v hv)
  let K : C(I × (I × Cube.boundary (Fin 2)), yW (M := M)) :=
    Proofs.lT.eIK.comp (J.toContinuousMap.comp
      ⟨fun p => (unitInterval.symm (p.2.2.val 0 * unitInterval.symm p.1),
        pair (p.2.1, p.2.2.val 1)), by
        exact (unitInterval.continuous_symm.comp
          (((continuous_apply 0).comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).mul
            (unitInterval.continuous_symm.comp continuous_fst))).prodMk
          (pair.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
            ((continuous_apply 1).comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))))⟩)
  have hK0 (t : I) (z : Cube.boundary (Fin 2)) : K (0, (t, z)) = H (t, z) := by
    change aky (J (unitInterval.symm (z.val 0 * unitInterval.symm 0),
      pair (t, z.val 1))) = H (t, z)
    rcases (nIO z).mp z.property with h | h | h | h
    · simp only [h, zero_mul, unitInterval.symm_zero, J.apply_one]
      exact ((H.prop t).1 z (Or.inl h)).symm
    · simp only [h, one_mul, unitInterval.symm_symm, J.apply_zero]
      change aky (H (t, d18 (z.val 1)) z0) = H (t, z)
      have hz : d18 (z.val 1) = z.val := by
        funext i
        fin_cases i
        · exact h.symm
        · rfl
      rw [hz]
      obtain ⟨p, hp⟩ := (H.prop t).2 z h
      change H (t, z) = aky p at hp
      rw [hp]
      rfl
    · rw [kEl _ _ ⟨1, Or.inl (by simpa [pair] using h)⟩]
      exact ((H.prop t).1 z (Or.inr (Or.inl h))).symm
    · rw [kEl _ _ ⟨1, Or.inr (by simpa [pair] using h)⟩]
      exact ((H.prop t).1 z (Or.inr (Or.inr h))).symm
  have hKL (s : I) (z : Cube.boundary (Fin 2)) : K (s, (0, z)) = gamma.val z := by
    change aky (J (_, pair (0, z.val 1))) = gamma.val z
    rw [kEl _ _ ⟨0, Or.inl (by simp [pair])⟩]
    exact (GenLoop.boundary gamma z z.property).symm
  have hKR (s : I) (z : Cube.boundary (Fin 2)) : K (s, (1, z)) = delta.val z := by
    change aky (J (_, pair (1, z.val 1))) = delta.val z
    rw [kEl _ _ ⟨0, Or.inr (by simp [pair])⟩]
    exact (GenLoop.boundary delta z z.property).symm
  have hK1 (t : I) (z : Cube.boundary (Fin 2)) : K (1, (t, z)) = aky x := by
    change aky (J (unitInterval.symm (z.val 0 * unitInterval.symm 1), _)) = _
    simp only [unitInterval.symm_one, mul_zero, unitInterval.symm_zero, J.apply_one]
    rfl
  obtain ⟨H', hH'⟩ := Proofs.M02.e7a
    gamma.val delta.val H.toHomotopy K hK0 hKL hKR
  exact ⟨{ toHomotopy := H', prop' := fun t z hz =>
    (hH' t ⟨z, hz⟩).trans ((hK1 t ⟨z, hz⟩).trans (GenLoop.boundary gamma z hz).symm) }⟩
end PoincareMT
end
end
section
open Set MeasureTheory
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qf (𝓡 (n + 1)) ∞ M]
  {g : RiemannianMetric (n + 1) M}
theorem suS
    (D : aO g) {f : M → ℝ} {x : M} {l H : ℝ}
    (hl : 0 < l) (hH : 0 ≤ H)
    (oM : l ≤ g.cV x (g.gradient f x))
    (agQ : ∀ v : Qc (𝓡 (n + 1)) x,
      D.k8 f x v v ≤ H * g.inner x v v) :
    D.a3M f x / g.cV x (g.gradient f x) ≤
      (n : ℝ) * H / l ^ 2 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 (n + 1)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hs : l ≤ Real.sqrt (D.aiZ f x) := oM
  have agR : 0 < Real.sqrt (D.aiZ f x) := hl.trans_le hs
  have hq : 0 < D.aiZ f x := Real.sqrt_pos.mp agR
  have aJx : D.a3M f x ≤ (n : ℝ) * (H / l) := by
    apply D.jeU hq (H / l)
    intro v _
    have hv : 0 ≤ g.inner x v v := by
      change 0 ≤ inner ℝ v v
      exact real_inner_self_nonneg
    calc
      D.k8 f x v v / Real.sqrt (D.aiZ f x) ≤
          (H * g.inner x v v) / Real.sqrt (D.aiZ f x) :=
        div_le_div_of_nonneg_right (agQ v) agR.le
      _ ≤ (H * g.inner x v v) / l :=
        div_le_div_of_nonneg_left (mul_nonneg hH hv) hl hs
      _ = H / l * g.inner x v v := by ring
  change D.a3M f x / Real.sqrt (D.aiZ f x) ≤ _
  calc
    D.a3M f x / Real.sqrt (D.aiZ f x) ≤
        ((n : ℝ) * (H / l)) / Real.sqrt (D.aiZ f x) :=
      div_le_div_of_nonneg_right aJx agR.le
    _ ≤ ((n : ℝ) * (H / l)) / l :=
      div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg n) (div_nonneg hH hl.le)) hl hs
    _ = (n : ℝ) * H / l ^ 2 := by ring
variable [Qh M] [Qi M] [T3Space M]
theorem suH
    (D : aO g) {f : M → ℝ}
    (hf : Ql (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    {I : Set ℝ} (hI : IsOpen I) (kZ : IsProperMap (I.restrictPreimage f))
    {l H : ℝ} (hl : 0 < l) (hH : 0 ≤ H)
    (oM : ∀ x : M, f x ∈ I → l ≤ g.cV x (g.gradient f x))
    (agQ : ∀ x : M, f x ∈ I → ∀ v : Qc (𝓡 (n + 1)) x,
      D.k8 f x v v ≤ H * g.inner x v v)
    {t : ℝ} (ht : t ∈ I) :
    Qg (g.aTd hf) (deriv (g.aTd hf) t) t ∧
      deriv (g.aTd hf) t ≤
        ((n : ℝ) * H / l ^ 2) * g.aTd hf t := by
  have hreg (x : M) (hx : f x ∈ I) : mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0 :=
    (g.b8S f x).mp (hl.trans_le (oM x hx))
  have hd := (D.fCQ hf hI kZ hreg).2 t ht
  refine ⟨by rw [hd.deriv]; exact hd, ?_⟩
  rw [hd.deriv]
  let := g6M (g := g) hf hI kZ hreg ht
  have hi := d2J hf hI kZ hreg ht
    ((D.emL hf).div
      (g.cqP hf).continuousOn (fun _ hx => ne_of_gt hx))
  have hbound (z : akZ f (g.ahS hf) t) :
      D.a3M f (aai f (g.ahS hf) t z) /
        g.cV (aai f (g.ahS hf) t z)
          (g.gradient f (aai f (g.ahS hf) t z)) ≤ (n : ℝ) * H / l ^ 2 := by
    have hz : f (aai f (g.ahS hf) t z) ∈ I := by
      rw [show f (aai f (g.ahS hf) t z) = t from z.2]
      exact ht
    exact D.suS hl hH
      (oM _ hz) (agQ _ hz)
  have hint := integral_mono hi (integrable_const ((n : ℝ) * H / l ^ 2)) hbound
  simpa only [Function.comp_def, Pi.div_apply, integral_const, smul_eq_mul,
    RiemannianMetric.aTd, mul_comm _ ((n : ℝ) * H / l ^ 2)] using hint
end PoincareMT.aO
end
section
open Set MeasureTheory
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {m : ℕ} {M : Type*} [Qb M]
  [Qh M] [Qi M] [T3Space M]
  [Qd (Qa ℝ (Fin (m + 2))) M]
  [Qf (𝓡 (m + 2)) ∞ M]
  {g : RiemannianMetric (m + 2) M}
theorem suF
    (D : aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ f)
    {I : Set ℝ} (hI : IsOpen I)
    (kZ : IsProperMap (I.restrictPreimage f))
    (hreg : ∀ x, f x ∈ I → mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x ≠ 0)
    {a b α βa βb : ℝ} (hab : a < b) (abC : Icc a b ⊆ I)
    (hα : 0 < α) (hβa : 0 ≤ βa) (hβb : 0 ≤ βb)
    {K : M → ℝ} (hKc : ContinuousOn K (f ⁻¹' Icc a b))
    (hK : ∀ x ∈ f ⁻¹' Icc a b, 0 ≤ K x)
    (hsec : ∀ x ∈ f ⁻¹' Icc a b, ∀ v w : TangentSpace (𝓡 (m + 2)) x,
      -K x ≤ D.oH x v w)
    (hha : ∀ x, f x = a → ∀ v : TangentSpace (𝓡 (m + 2)) x,
      g.inner x (D.gradient f x) v = 0 →
      D.k8 f x v v / Real.sqrt (D.aiZ f x) ≤ βa * g.inner x v v)
    (hhb : ∀ x, f x = b → ∀ v : TangentSpace (𝓡 (m + 2)) x,
      g.inner x (D.gradient f x) v = 0 →
      D.k8 f x v v / Real.sqrt (D.aiZ f x) ≤ βb * g.inner x v v)
    (oM : ∀ x, f x = b →
      1 / α ≤ g.cV x (g.gradient f x) ∧
        g.cV x (g.gradient f x) ≤ 1) :
    let U := g.ahS hf
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI (c : ℝ) := ahu hf U (g.atu hf) (m + 1) c
    letI (c : ℝ) := alx hf U (g.atu hf) (m + 1) c
    let DL := fun c => (RiemannianMetric.arI
      hf U (g.atu hf) c g).abj
    (∫ x in f ⁻¹' Icc a b, max 0 (D.aF x) ∂g.e6) ≤
      2 * (∫ c in Icc a b, ∫ z,
        max 0 ((DL c).aF z) /
          g.cV (aai f U c z)
            (g.gradient f (aai f U c z))
        ∂g.awL hf U (g.atu hf) c) +
      2 * ((m + 2 : ℕ) : ℝ) ^ 2 * (∫ x in f ⁻¹' Icc a b, K x ∂g.e6) +
      2 * ((m + 1 : ℕ) : ℝ) * βa * g.aTd hf a +
      2 * ((m + 1 : ℕ) : ℝ) * α * βb * g.aTd hf b -
      2 * deriv (g.aTd hf) b := by
  have ha : a ∈ I := abC ⟨le_rfl, hab.le⟩
  have hb : b ∈ I := abC ⟨hab.le, le_rfl⟩
  have hc := Poincare.bRN.dxc kZ abC
  have l7 : ∀ x ∈ f ⁻¹' Icc a b,
      mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x ≠ 0 :=
    fun x hx => hreg x (abC hx)
  have hq {x : M} (hx : f x ∈ I) : 0 < D.aiZ f x :=
    Real.sqrt_pos.mp ((g.b8S f x).mpr (hreg x hx))
  have hHa : ∀ x, f x = a → D.a3M f x ≤ ((m + 1 : ℕ) : ℝ) * βa := by
    intro x hx
    exact D.jeU (hq (by rwa [hx])) βa (hha x hx)
  have hHb : ∀ x, f x = b → D.a3M f x ≤ ((m + 1 : ℕ) : ℝ) * βb := by
    intro x hx
    exact D.jeU (hq (by rwa [hx])) βb (hhb x hx)
  let U := g.ahS hf
  let μ := fun t => g.awL hf U (g.atu hf) t
  let H := fun t z => D.a3M f (aai f U t z)
  have hHi {t : ℝ} (ht : t ∈ I) :=
    d2J (g := g) hf hI kZ hreg ht
      (D.emL hf)
  have hPa :=
    d2J (g := g) hf hI kZ hreg ha
      ((continuousOn_const (c := (0 : ℝ))).sup
        (D.emL hf))
  have hNb :=
    d2J (g := g) hf hI kZ hreg hb
      ((continuousOn_const (c := (0 : ℝ))).sup
        (D.emL hf).neg)
  have hleft : (∫ z, H a z ∂μ a) ≤
      ((m + 1 : ℕ) : ℝ) * βa * g.aTd hf a :=
    (integral_mono (hHi ha) hPa (fun z => le_max_right _ _)).trans
      (D.suV hf hI kZ hreg ha hβa hHa)
  have hright : -(∫ z, H b z ∂μ b) ≤
      ((m + 1 : ℕ) : ℝ) * α * βb * g.aTd hf b -
        deriv (g.aTd hf) b := by
    rw [← integral_neg]
    exact (integral_mono (hHi hb).neg hNb (fun z => le_max_right _ _)).trans
      (D.nNO hf hI kZ hreg hb hα hβb
        hHb oM)
  have hbound := D.suW
    hf hab hc l7 hKc hK hsec
  dsimp only at hbound ⊢
  dsimp only [H, μ, U] at hleft hright
  linarith only [hbound, hleft, hright]
end PoincareMT.aO
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology BigOperators
open Poincare.Geometry.Manifold.ahV
theorem PoincareMT.aO.swY
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M] [IsManifold (𝓡 (n+1)) ∞ M]
    {g : PoincareMT.RiemannianMetric (n+1) M} (D : PoincareMT.aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ f)
    (t : ℝ) (hcompact : IsCompact (f ⁻¹' {t}))
    (hreg : ∀ x, f x=t → mfderiv (𝓡 (n+1)) 𝓘(ℝ,ℝ) f x≠0)
    {K : M → ℝ} (hK : ContinuousOn K (g.ahS hf)) (β : ℝ)
    {A C : ℝ} (hA : 0≤A) (hC : 0≤C) (N : ℕ) :
    let U := g.ahS hf
    let hr := g.atu hf
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1)))=n+1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf U hr n t
    letI := alx hf U hr n t
    let L := akZ f U t
    let gL := g.arI hf U hr t
    let E := fun x:L => D.bVD f K β (aai f U t x)
    Nat.card (ConnectedComponents L)≤N →
    (∀ p:L,
      (∫ x, max 0 ((gL.aFF p).abj.aF x)
        ∂(gL.aFF p).e6) ≤
      C*(A+∫ x, E x ∂(gL.aFF p).e6)) →
    (∫ x, max 0 (gL.abj.aF x) ∂g.awL hf U hr t) ≤
      C*((N:ℝ)*A+∫ x, E x ∂g.awL hf U hr t) := by
  let U := g.ahS hf
  let hr := g.atu hf
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1)))=n+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf U hr n t
  let := alx hf U hr n t
  let L := akZ f U t
  let gL := g.arI hf U hr t
  let incl := aai f U t
  let E := fun x:L => D.bVD f K β (incl x)
  have hsub : f ⁻¹' {t}⊆(U:Set M) :=
    fun x hx => (g.cx4 hf x).mpr (hreg x hx)
  have hLc : IsCompact (univ:Set L) := by
    apply (bHy f U t).isCompact_iff.mpr
    rw [image_univ,emw,inter_eq_right.mpr hsub]
    exact hcompact
  let : CompactSpace L := isCompact_univ_iff.mp hLc
  have hEc : Continuous E :=
    (D.kG0 hf hK β).comp_continuous
      (aTb hf U hr n t).continuous (fun x => x.1.2)
  have hEi : Integrable E gL.e6 :=
    hEc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace E)
  dsimp only
  intro hcount hbound
  exact gL.nMM gL.abj
    E hEi hA hC N hcount hbound
end
end
section
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology
set_option maxHeartbeats 800000 in
private theorem PoincareMT.RiemannianMetric.svl
    {n m k : ℕ} (hdim : n = m + k) {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M)
    (D : PoincareMT.aO g) (hc : PoincareMT.mC g)
    (f : Fin k → M → ℝ)
    (w : ∀ x : M, Fin k → TangentSpace (𝓡 n) x)
    (hf : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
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
    (aMU : r + 2 * T * ((k : ℝ) + 1) ≤ R)
    (hball : ∀ y, g.edist p y ≤ ENNReal.ofReal R → y ∈ U) :
    let F := fun y i => f i y
    let hF : ContMDiff (𝓡 n) 𝓘(ℝ, Fin k → ℝ) ∞ F :=
      contMDiff_pi_space.mpr hf
    ∃ hreg : ∀ x ∈ U, Surjective
        (mfderiv (𝓡 n) 𝓘(ℝ, Fin k → ℝ) F x),
      ∀ c : Fin k → ℝ,
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = m + k) :=
          ⟨by rw [finrank_euclideanSpace_fin, hdim]⟩
        letI := ajb (m := m) hF U hreg c
        letI := akU (m := m) hF U hreg c
        let gL := PoincareMT.RiemannianMetric.Induced.aOU g
          (abe F U c) (aF1 (m := m) hF U hreg c)
          (bRL (m := m) hF U hreg c)
        (PoincareMT.RiemannianMetric.e6 gL).real
            {y | g.edist p (abe F U c y) ≤ ENNReal.ofReal r} ≤
          (1 / T) ^ k * Real.exp (8 * (n : ℝ) * C * T * k) *
            g.e6.real {y | g.edist p y ≤ ENNReal.ofReal (r + 2 * T * k)} := by
  classical
  induction k generalizing n m r with
  | zero =>
    have bsr : m = n := by omega
    subst bsr
    let F := fun y (i : Fin 0) => f i y
    let hF : ContMDiff (𝓡 m) 𝓘(ℝ, Fin 0 → ℝ) ∞ F :=
      contMDiff_pi_space.mpr hf
    have hreg : ∀ x ∈ U, Surjective (mfderiv (𝓡 m) 𝓘(ℝ, Fin 0 → ℝ) F x) := by
      intro x hx a
      refine ⟨0, ?_⟩
      apply funext
      intro i
      exact Fin.elim0 i
    refine ⟨hreg, ?_⟩
    intro c
    have hrR : r ≤ R := by push_cast at aMU; linarith
    have hSU : {y | g.edist p y ≤ ENNReal.ofReal r} ⊆ U := by
      intro y hy
      exact hball y (hy.trans (ENNReal.ofReal_le_ofReal hrR))
    have heq := g.svm hF U hreg c
      (g.aEl hc p r) hSU
    simpa only [Nat.cast_zero, pow_zero, mul_zero, add_zero, Real.exp_zero, one_mul,
      Set.mem_ofPred_eq, F, PoincareMT.RiemannianMetric.aoz] using heq.le
  | succ k ih =>
    have bsr : n = (m + 1) + k := by omega
    subst bsr
    have aEn : δ ≤ 1 / (8 * ((k : ℝ) + 1)) := cQ.trans
      (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
    have gkR : r + 4 * T ≤ R := by
      push_cast at aMU
      nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    obtain ⟨hprefix, kL, hstep⟩ :=
      g.svn (d := m) (k := k) D hc f w hf U
        hδ aEn hC hunit atY mD aJw hH p hr hT gkR hball
    obtain ⟨svo, aeH⟩ := ih (m := m + 1) rfl g D hc
      (fun i : Fin k => f i.castSucc) (fun x i => w x i.castSucc)
      (fun i => hf i.castSucc) aEn
      (fun x hx i => hunit x hx i.castSucc)
      (fun x hx i => atY x hx i.castSucc)
      (fun x hx i j hij => mD x hx _ _ (fun h => hij (Fin.castSucc_inj.mp h)))
      (fun x hx i j hij => aJw x hx _ _ (fun h => hij (Fin.castSucc_inj.mp h)))
      (fun x hx i v => hH x hx i.castSucc v)
      (r := r + 2 * T) (by positivity)
      (by push_cast at aMU; nlinarith) hball
    refine ⟨kL, ?_⟩
    intro c
    let P := fun y (i : Fin k) => f i.castSucc y
    let hP : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin k → ℝ) ∞ P :=
      contMDiff_pi_space.mpr (fun i => hf i.castSucc)
    let cP := fun i : Fin k => c i.castSucc
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
      (m + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
    let := ajb (m := m + 1) hP U hprefix cP
    let := akU (m := m + 1) hP U hprefix cP
    let gP := g.aoz hP U hprefix cP
    have hi : gP.e6.real
        {y | g.edist p (abe P U cP y) ≤ ENNReal.ofReal (r + 2 * T)} ≤
        (1 / T) ^ k * Real.exp (8 * (((m + 1) + k : ℕ) : ℝ) * C * T * k) *
          g.e6.real
            {y | g.edist p y ≤ ENNReal.ofReal (r + 2 * T + 2 * T * k)} := aeH cP
    have hm := mul_le_mul_of_nonneg_left hi
      (show 0 ≤ Real.exp (8 * (m : ℝ) * C * T) / T by positivity)
    refine (hstep c).trans (hm.trans ?_)
    have hrad : r + 2 * T + 2 * T * k = r + 2 * T * ((k + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hrad]
    have hexp : 8 * (m : ℝ) * C * T +
        8 * (((m + 1) + k : ℕ) : ℝ) * C * T * k ≤
        8 * (((m + 1) + k : ℕ) : ℝ) * C * T * ((k + 1 : ℕ) : ℝ) := by
      have hn : (m : ℝ) ≤ ((m + 1 + k : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 1 + k)
      have hh := mul_le_mul_of_nonneg_right hn (show 0 ≤ 8 * C * T by positivity)
      push_cast at *
      nlinarith only [hh]
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
        (show 0 ≤ (1 / T) ^ (k + 1) by positivity))
      (show 0 ≤ g.e6.real
        {y | g.edist p y ≤ ENNReal.ofReal (r + 2 * T * ((k + 1 : ℕ) : ℝ))} from
        ENNReal.toReal_nonneg)
    convert he using 1
    rw [Real.exp_add, pow_succ]
    ring
theorem PoincareMT.RiemannianMetric.svp
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + k))) M]
    [IsManifold (𝓡 (m + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m + k) M)
    (D : PoincareMT.aO g) (hc : PoincareMT.mC g)
    (f : Fin k → M → ℝ)
    (w : ∀ x : M, Fin k → TangentSpace (𝓡 (m + k)) x)
    (hf : ∀ i, ContMDiff (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ (f i))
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
    (p : M) {r : ℝ} (hr : 0 < r)
    (hball : ∀ y, g.edist p y ≤ ENNReal.ofReal (3 * r / 2) → y ∈ U) :
    let F := fun y i => f i y
    let hF : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ F :=
      contMDiff_pi_space.mpr hf
    ∃ hreg : ∀ x ∈ U, Surjective
        (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) F x),
      ∀ c : Fin k → ℝ,
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + k))) = m + k) :=
          ⟨finrank_euclideanSpace_fin⟩
        letI := ajb (m := m) hF U hreg c
        letI := akU (m := m) hF U hreg c
        let gL := g.aoz hF U hreg c
        gL.e6.real
            {y | g.edist p (abe F U c y) ≤ ENNReal.ofReal r} ≤
          (4 * ((k : ℝ) + 1) / r) ^ k *
            Real.exp (2 * ((m + k : ℕ) : ℝ) * C * r) *
            g.e6.real {y | g.edist p y ≤ ENNReal.ofReal (3 * r / 2)} := by
  classical
  let T := r / (4 * ((k : ℝ) + 1))
  have hT : 0 < T := by dsimp [T]; positivity
  have hTr : 4 * ((k : ℝ) + 1) * T = r := by
    dsimp [T]
    field_simp
  have aMU : r + 2 * T * ((k : ℝ) + 1) ≤ 3 * r / 2 := by nlinarith only [hTr]
  obtain ⟨hreg, hvol⟩ := PoincareMT.RiemannianMetric.svl
    (m := m) rfl g D hc f w hf U hδ cQ hC hunit atY mD aJw hH
    p hr.le hT aMU hball
  refine ⟨hreg, ?_⟩
  intro c
  refine (hvol c).trans ?_
  have hbase : 1 / T = 4 * ((k : ℝ) + 1) / r := by
    dsimp [T]
    field_simp
  have hrad : r + 2 * T * k ≤ 3 * r / 2 := by nlinarith only [hTr, hT]
  have aE4 : g.e6.real
      {y | g.edist p y ≤ ENNReal.ofReal (r + 2 * T * k)} ≤
      g.e6.real {y | g.edist p y ≤ ENNReal.ofReal (3 * r / 2)} := by
    apply ENNReal.toReal_mono
      (g.aEl hc p (3 * r / 2)).measure_ne_top
    apply measure_mono
    intro y hy
    exact hy.trans (ENNReal.ofReal_le_ofReal hrad)
  have he : 8 * ((m + k : ℕ) : ℝ) * C * T * k ≤
      2 * ((m + k : ℕ) : ℝ) * C * r := by
    have hh := mul_le_mul_of_nonneg_left
      (show 4 * T * k ≤ r by nlinarith only [hTr, hT])
      (show 0 ≤ 2 * ((m + k : ℕ) : ℝ) * C by positivity)
    nlinarith only [hh]
  rw [hbase]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity))
    aE4 ENNReal.toReal_nonneg (by positivity)
end
section
noncomputable section
open Set Function TopologicalSpace
open Poincare.Geometry.Manifold.aEk Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology Bundle
set_option maxHeartbeats 600000 in
theorem PoincareMT.RiemannianMetric.svI
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin ((m + 1) + k))) M]
    [IsManifold (𝓡 ((m + 1) + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric ((m + 1) + k) M) (D : PoincareMT.aO g) (hc : PoincareMT.mC g)
    (f h : Fin (k + 1) → M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ (h i))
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
      D.k8 (h i) x w w ≤ C * g.inner x w w) {r : ℝ} (hr : 0 < r) :
    let P := fun y (i : Fin k) => f i.castSucc y
    let hP : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin k → ℝ) ∞ P :=
      contMDiff_pi_space.mpr (fun i => hf i.castSucc)
    let F := fun y i => f i y
    let hF : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ F :=
      contMDiff_pi_space.mpr hf
    ∃ hprefix : ∀ x ∈ U, Surjective
        (mfderiv (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin k → ℝ) P x),
      ∃ kL : ∀ x ∈ U, Surjective
          (mfderiv (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) F x),
        ∀ c : Fin (k + 1) → ℝ,
          let cP := fun i : Fin k => c i.castSucc
          letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
            (m + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
          letI := ajb (m := m + 1) hP U hprefix cP
          letI := akU (m := m + 1) hP U hprefix cP
          let gP := g.aoz hP U hprefix cP
          letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
            m + (k + 1)) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
          letI := ajb (m := m) hF U kL c
          letI := akU (m := m) hF U kL c
          let c7l := PoincareMT.RiemannianMetric.Induced.aOU g
            (abe F U c) (aF1 (m := m) hF U kL c)
            (bRL (m := m) hF U kL c)
          let proj : afj F U c → afj P U cP :=
            fun x => ⟨x.1, funext (fun i => congrFun x.2 i.castSucc)⟩
          ∀ x y : afj F U c,
            (∀ z, g.edist (abe F U c x) z ≤ ENNReal.ofReal (40*r) → z ∈ U) →
            gP.edist (proj x) (proj y) < ENNReal.ofReal r →
            PoincareMT.RiemannianMetric.edist c7l x y ≤
              ENNReal.ofReal (9 * Real.exp (128*C*r)) * gP.edist (proj x) (proj y) ∧
              Joined x y := by
  classical
  let P := fun y (i : Fin k) => f i.castSucc y
  let hP : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin k → ℝ) ∞ P :=
    contMDiff_pi_space.mpr (fun i => hf i.castSucc)
  let F := fun y i => f i y
  let hF : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ F :=
    contMDiff_pi_space.mpr hf
  obtain ⟨hG, _, hprefix, hbounds⟩ := g.svr
    D f h hf hh U hδ cQ hC hunit atY mD aJw hH
  let a := 2 * ((k : ℝ) + 1) * δ
  let G := fun x => (1-a)*h (Fin.last k) x +
    (a/((k:ℝ)+1))*∑ i : Fin k, h i.castSucc x
  have aEn : δ ≤ 1 / (8 * (((k+1:ℕ):ℝ)+1)) := cQ.trans
    (one_div_le_one_div_of_le (by positivity) (by
      have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
      push_cast
      nlinarith [sq_nonneg (k:ℝ)]))
  have hnum := Poincare.apI.g6R (k+1) hδ aEn
  have kL : ∀ x ∈ U, Surjective
      (mfderiv (𝓡 ((m+1)+k)) 𝓘(ℝ, Fin (k+1) → ℝ) F x) := by
    intro x hx b
    have hs := (g.kHf f x (fun i => g.gradient (h i) x)
      hδ hnum.1 (by simpa using hnum.2) (fun i => (hunit x hx i).2)
      (atY x hx) (fun i j hij => (mD x hx i j hij).1)).2
    obtain ⟨v, hv⟩ := hs b
    refine ⟨v, ?_⟩
    apply funext
    intro i
    rw [Poincare.Geometry.Manifold.dwU f hf]
    exact congrFun hv i
  refine ⟨hprefix, kL, ?_⟩
  intro c
  let cP := fun i : Fin k => c i.castSucc
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m+1)+k))) = (m+1)+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let (v : Fin k → ℝ) := ajb (m := m+1) hP U hprefix v
  let (v : Fin k → ℝ) := akU (m := m+1) hP U hprefix v
  have hlast : ∀ v : Fin k → ℝ, ∀ x : afj P U v,
      mfderiv (𝓡 (m+1)) 𝓘(ℝ,ℝ) (f (Fin.last k) ∘ abe P U v) x ≠ 0 := by
    intro v x
    apply ((g.aoz hP U hprefix v).b8S _ x).mp
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) ((hbounds v).2.2 x).1.1
  let gP := g.aoz hP U hprefix cP
  let φ := f (Fin.last k) ∘ abe P U cP
  let ψ := G ∘ abe P U cP
  have hφ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ φ := (hbounds cP).1
  have hψ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ ψ := (hbounds cP).2.1
  have g61 := (hbounds cP).2.2
  obtain ⟨oW, e, aEL, a49⟩ :=
    g.sxm f hf U hprefix kL hlast c
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m+1)+k))) = m+(k+1)) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let := ajb (m := m) hF U kL c
  let := akU (m := m) hF U kL c
  let c7l := PoincareMT.RiemannianMetric.Induced.aOU g
    (abe F U c) (aF1 (m := m) hF U kL c)
    (bRL (m := m) hF U kL c)
  let proj : afj F U c → afj P U cP :=
    fun x => ⟨x.1, funext (fun i => congrFun x.2 i.castSucc)⟩
  dsimp only
  intro x y hball hxy
  have hincl : ContMDiff (𝓡 (m+1)) (𝓡 ((m+1)+k)) ∞ (abe P U cP) :=
    aF1 (m := m+1) hP U hprefix cP
  have hdist (v w : afj P U cP) :
      g.edist (abe P U cP v) (abe P U cP w) ≤ gP.edist v w :=
    PoincareMT.RiemannianMetric.cN9 gP g hincl
      (PoincareMT.RiemannianMetric.dMc hP U hprefix cP g) v w
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : afj P U cP → Type _) :=
    ⟨gP.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m+1)))
      (TangentSpace (𝓡 (m+1)) : afj P U cP → Type _) :=
    ⟨⟨gP.inner, gP.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace (afj P U cP) :=
    EMetricSpace.ofRiemannianMetric (𝓡 (m+1)) (afj P U cP)
  have hcompact : IsCompact {z | gP.edist (proj x) z ≤ ENNReal.ofReal (40*r)} := by
    apply (g.e8D hc hP.continuous U cP
      (abe F U c x) (40*r) hball).of_isClosed_subset
      (isClosed_le (continuous_const.edist continuous_id) continuous_const)
    intro z hz
    exact (hdist (proj x) z).trans hz
  obtain ⟨aeWI, hlocal⟩ :=
    gP.abj.sxn
      hφ hψ ⊤ (by positivity : 0≤2*C) hr
      (fun z _ => (g61 z).1) (fun z _ => (g61 z).2.1)
      (fun z _ => by
        simpa only [PoincareMT.aO.c7j, neg_div]
          using (g61 z).2.2.1)
      (fun z _ v _ => ((g61 z).2.2.2 v).1)
      (fun z _ v _ => ((g61 z).2.2.2 v).2)
      (proj x) hcompact (subset_univ _)
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+1))) = m+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hφ ⊤ (fun x _ => oW x) m (c (Fin.last k))
  let := alx hφ ⊤ (fun x _ => oW x) m (c (Fin.last k))
  have jfe (z : afj F U c) :
      aai φ ⊤ (c (Fin.last k)) (e.symm z) = proj z := by
    apply (b8O P U cP).injective
    rw [← aEL, e.apply_symm_apply]
    rfl
  have apn : aai φ ⊤ (c (Fin.last k)) (e.symm x) ∈ gP.ball (proj x) r := by
    rw [jfe]
    change gP.edist (proj x) (proj x) < ENNReal.ofReal r
    rw [show gP.edist (proj x) (proj x) = 0 from Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr hr
  have azk : aai φ ⊤ (c (Fin.last k)) (e.symm y) ∈ gP.ball (proj x) r := by
    rw [jfe]
    exact hxy
  have he := hlocal (c (Fin.last k)) (e.symm x) (e.symm y) apn azk
  constructor
  · rw [← a49, e.apply_symm_apply, e.apply_symm_apply, jfe, jfe] at he
    simpa only [show 64 * (2*C) * r = 128*C*r by ring] using he.1
  · simpa only [e.apply_symm_apply] using he.2.map e.continuous
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aO
theorem syu
    {n k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    (hc : PoincareMT.mC g) (f h : Fin k → M → ℝ) (u : M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h i))
    (p x : M) {Δ δ r z : ℝ} (hΔ : 0 < Δ)
    (cqQ : Δ ≤ 1 / (16 * ((k : ℝ) + 1)))
    (hδ : 0 ≤ δ)
    (aqC : δ ≤ ((Δ / (8 * ((k : ℝ) + 1))) / 256) ^ 2)
    (hr : 0 < r) (hx : (g.edist p x).toReal ≤ 2 * r)
    (hpair : ∀ i y, g.edist p y ≤ g.edist p x →
      g.cV y (D.gradient (f i) y) ≤ 1 ∧
      g.cV y (D.gradient (h i) y) ≤ 1 ∧
      g.inner y (D.gradient (f i) y) (D.gradient (h i) y) ≤ -1 + 2 * δ)
    (oW : ∀ i, f i x = f i p) :
    let ε := Δ / (8 * ((k : ℝ) + 1))
    let σ := ε ^ 2 / 2048
    let τ := 1 / (1 + σ ^ 2 / 8)
    let s := τ * r / 1024
    let a := Δ / 4
    let β := a / ((k : ℝ) + 1)
    let F := fun y => (1 - a) * u y + β * ∑ i, h i y
    let b := (1 - a) * z + β * ∑ i, h i p
    |u x - z| ≤ s / 128 →
      F x - b + s / 16 ∈ Icc (3 * s / 64) (5 * s / 64) := by
  dsimp only
  let ε := Δ / (8 * ((k : ℝ) + 1))
  let σ := ε ^ 2 / 2048
  let τ := 1 / (1 + σ ^ 2 / 8)
  let s := τ * r / 1024
  let a := Δ / 4
  let β := a / ((k : ℝ) + 1)
  let F := fun y => (1 - a) * u y + β * ∑ i, h i y
  let b := (1 - a) * z + β * ∑ i, h i p
  change |u x - z| ≤ s / 128 → F x - b + s / 16 ∈ Icc (3 * s / 64) (5 * s / 64)
  intro iJ
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hh := (le_div_iff₀ (by positivity : 0 < 16 * ((k : ℝ) + 1))).mp cqQ
    dsimp [a]
    nlinarith [mul_nonneg hk hΔ.le]
  have hs : 0 < s := by dsimp [s, τ]; positivity
  have he := D.nN5 hc f h u hf hh p x hδ
    (q := 0) le_rfl ha hpair (fun i => by rw [oW i]; simp)
  change |F x - (1 - a) * u x - β * ∑ i, h i p| ≤ _ at he
  have kHL : 4 * a * Real.sqrt δ * r ≤ s / 256 :=
    Poincare.apI.nOH
      hΔ cqQ hδ aqC hr
  have yJ : |F x - (1 - a) * u x - β * ∑ i, h i p| ≤ s / 256 := by
    apply he.trans
    have hhx := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ a * (2 * Real.sqrt δ))
    nlinarith
  have bpW : |(1 - a) * (u x - z)| ≤ s / 128 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - a)]
    exact (mul_le_mul_of_nonneg_left iJ (by linarith)).trans (by nlinarith)
  have ajC : |F x - b| ≤ s / 256 + s / 128 := by
    calc
      |F x - b| = |(F x - (1 - a) * u x - β * ∑ i, h i p) +
        (1 - a) * (u x - z)| := by congr 1; dsimp [b]; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add yJ bpW)
  rcases abs_le.mp ajC with ⟨hl, hu⟩
  constructor <;> linarith
theorem syi
    {n k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    (hc : PoincareMT.mC g) (f h : Fin k → M → ℝ) (u : M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h i))
    (p x : M) {Δ δ r : ℝ} (hΔ : 0 < Δ)
    (cqQ : Δ ≤ 1 / (16 * ((k : ℝ) + 1)))
    (hδ : 0 ≤ δ)
    (aqC : δ ≤ ((Δ / (8 * ((k : ℝ) + 1))) / 256) ^ 2)
    (hr : 0 < r)
    (hx : (g.edist p x).toReal ∈ Icc (113 * r / 96) (19 * r / 16))
    (hpair : ∀ i y, g.edist p y ≤ g.edist p x →
      g.cV y (D.gradient (f i) y) ≤ 1 ∧
      g.cV y (D.gradient (h i) y) ≤ 1 ∧
      g.inner y (D.gradient (f i) y) (D.gradient (h i) y) ≤ -1 + 2 * δ)
    (oW : ∀ i, f i x = f i p) :
    let ε := Δ / (8 * ((k : ℝ) + 1))
    let σ := ε ^ 2 / 2048
    let τ := 1 / (1 + σ ^ 2 / 8)
    let s := τ * r / 1024
    let a := Δ / 4
    let β := a / ((k : ℝ) + 1)
    let F := fun y => (1 - a) * u y + β * ∑ i, h i y
    |u x - τ * (g.edist p x).toReal| ≤ τ * (r / 65536) →
      ∃ t ∈ Poincare.apI.gli,
        (t : ℝ) * r ∈ Icc (7 * r / 12) (9 * r / 10) ∧
        u x ∈ Ioo (2 * τ * ((t : ℝ) * r) - s / 4)
          (2 * τ * ((t : ℝ) * r) + s / 4) ∧
        F x - ((1 - a) * (2 * τ * ((t : ℝ) * r)) + β * ∑ i, h i p) + s / 16 ∈
          Icc (3 * s / 64) (5 * s / 64) := by
  dsimp only
  let ε := Δ / (8 * ((k : ℝ) + 1))
  let σ := ε ^ 2 / 2048
  let τ := 1 / (1 + σ ^ 2 / 8)
  let s := τ * r / 1024
  let a := Δ / 4
  let β := a / ((k : ℝ) + 1)
  let F := fun y => (1 - a) * u y + β * ∑ i, h i y
  change |u x - τ * (g.edist p x).toReal| ≤ τ * (r / 65536) → _
  intro hu
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨t, ht, iJ⟩ :=
    Poincare.apI.sx6 τ r (u x) hτ hr
      (Poincare.apI.sx7 hτ hr hx hu)
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · have hlo := mul_le_mul_of_nonneg_right t.property.1 hr.le
    have hhi := mul_le_mul_of_nonneg_right t.property.2 hr.le
    constructor <;> nlinarith
  · change u x ∈ Ioo (2 * τ * ((t : ℝ) * r) - s / 4)
      (2 * τ * ((t : ℝ) * r) + s / 4)
    change |u x - 2 * τ * ((t : ℝ) * r)| ≤ s / 128 at iJ
    rcases abs_le.mp iJ with ⟨hl, hu⟩
    constructor <;> linarith
  · exact D.syu hc f h u hf hh p x
      hΔ cqQ hδ aqC hr (by linarith [hx.2]) hpair oW iJ
end PoincareMT.aO
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
theorem sxt
    {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qj M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M) (hc : PoincareMT.mC g)
    {ι : Type*} (f : ι → M → ℝ) {u : M → ℝ}
    (hf : ∀ i, Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (hu : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (p x : M) {r s q z : ℝ} (hs : 0 < s)
    (hsr : s ≤ r / 1024) (hq : 0 < q)
    (cOc : 9 * r / 8 < (g.edist p x).toReal ∧
      (g.edist p x).toReal < 15 * r / 8)
    (bEx : ∀ i, f i x = f i p)
    (cX5 : u x ∈ Ioo (z - s / 6) (z + s / 6))
    (kHD : ∀ i y, g.edist p y ≤ ENNReal.ofReal (4 * r) →
      g.cV y (g.gradient (f i) y) ≤ 1)
    (sxu : ∀ y, r < (g.edist p y).toReal →
      (g.edist p y).toReal < 2 * r →
      g.cV y (g.gradient u y) ≤ 1) :
    ∀ y, g.edist x y ≤ ENNReal.ofReal (min (s / 96) (q / 2)) →
      u y ∈ Ioo (z - s / 4) (z + s / 4) ∧
        ∀ i, |f i y - f i p| < q := by
  let := g.toMetricSpace
  let d := min (s / 96) (q / 2)
  have hd0 : 0 ≤ d := le_min (by positivity) (by positivity)
  have hds : d ≤ s / 96 := min_le_left _ _
  have hdq : d ≤ q / 2 := min_le_right _ _
  intro y hy
  change g.edist x y ≤ ENNReal.ofReal d at hy
  have hxy : dist x y ≤ d := by
    change (g.edist x y).toReal ≤ d
    simpa only [ENNReal.toReal_ofReal hd0] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
  have hvalue := g.e8V hc hu x y
    (L := 1) (by
      intro w hw
      have hxw : dist x w ≤ (g.edist x y).toReal := by
        simpa only [Metric.mem_closedBall, dist_comm w x] using hw
      apply sxu
      · change r < dist p w
        change 9 * r / 8 < dist p x ∧ dist p x < 15 * r / 8 at cOc
        have htri := dist_triangle p w x
        rw [dist_comm w x] at htri
        change dist x w ≤ dist x y at hxw
        linarith [cOc.1]
      · change dist p w < 2 * r
        change 9 * r / 8 < dist p x ∧ dist p x < 15 * r / 8 at cOc
        have htri := dist_triangle p x w
        change dist x w ≤ dist x y at hxw
        linarith [cOc.2])
  simp only [NNReal.coe_one, one_mul] at hvalue
  have hdiff : |u y - u x| ≤ s / 96 := hvalue.trans (hxy.trans hds)
  have sxv := g.nOa hc f hf p x hd0
    bEx (R := 4 * r) (by linarith [cOc.2]) kHD y hy
  refine ⟨?_, fun i => (sxv i).trans_lt (by linarith)⟩
  obtain ⟨hlo, hhi⟩ := abs_le.mp hdiff
  constructor <;> linarith [cX5.1, cX5.2]
theorem sxw
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M) (hc : PoincareMT.mC g)
    {ι : Type*} (f : ι → M → ℝ) {u : M → ℝ}
    (hf : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (p : M) {r τ ε q t : ℝ} (hr : 0 < r) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hε : ε ≤ r / 65536) (hq : 0 < q)
    (ht : t ∈ Icc (7 * r / 12) (9 * r / 10))
    (sW : ∀ y, u y ∈ Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8)) →
      r < (g.edist p y).toReal ∧ (g.edist p y).toReal < 2 * r)
    (lP : ∀ y, r < (g.edist p y).toReal → (g.edist p y).toReal < 2 * r →
      |u y - τ * (g.edist p y).toReal| ≤ τ * ε ∧
      g.cV y (g.gradient u y) ≤ 1)
    (kHD : ∀ i y, g.edist p y ≤ ENNReal.ofReal (4 * r) →
      g.cV y (g.gradient (f i) y) ≤ 1) :
    let s := τ * r / 1024
    ∀ x : M, (∀ i, f i x = f i p) →
      u x ∈ Ioo (2 * τ * t - s / 6) (2 * τ * t + s / 6) →
      ∀ y, g.edist x y ≤ ENNReal.ofReal (min (s / 96) (q / 2)) →
        u y ∈ Ioo (2 * τ * t - s / 4) (2 * τ * t + s / 4) ∧
          ∀ i, |f i y - f i p| < q := by
  dsimp only
  let s := τ * r / 1024
  have hs : 0 < s := by dsimp [s]; positivity
  have hsr : s ≤ r / 1024 := by
    have h := mul_le_mul_of_nonneg_right hτ1 hr.le
    dsimp [s]
    linarith
  intro x bEx cX5
  have hτr := mul_pos hτ hr
  have hlo := mul_le_mul_of_nonneg_left ht.1 hτ.le
  have hhi := mul_le_mul_of_nonneg_left ht.2 hτ.le
  have hxI : u x ∈ Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8)) := by
    change 2 * τ * t - (τ * r / 1024) / 6 < u x ∧
      u x < 2 * τ * t + (τ * r / 1024) / 6 at cX5
    constructor <;> nlinarith only [cX5.1, cX5.2, hlo, hhi, hτr]
  have aj8 := sW x hxI
  obtain ⟨cOb, emN⟩ := abs_le.mp (lP x aj8.1 aj8.2).1
  have he := mul_le_mul_of_nonneg_left hε hτ.le
  have cOc : 9 * r / 8 < (g.edist p x).toReal ∧
      (g.edist p x).toReal < 15 * r / 8 := by
    change 2 * τ * t - (τ * r / 1024) / 6 < u x ∧
      u x < 2 * τ * t + (τ * r / 1024) / 6 at cX5
    constructor
    · apply (mul_lt_mul_iff_right₀ hτ).mp
      nlinarith only [cX5.1, hlo, emN, he, hτr]
    · apply (mul_lt_mul_iff_right₀ hτ).mp
      nlinarith only [cX5.2, hhi, cOb, he, hτr]
  exact g.sxt
    hc f hf hu p x hs hsr hq cOc bEx cX5 kHD
    (fun y hy hy' => (lP y hy hy').2)
end PoincareMT.RiemannianMetric
end
section
open Set Function TopologicalSpace
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology BigOperators
namespace Poincare.apI
theorem swo {k : ℕ} {Δ δ C q r : ℝ}
    (hΔ : 0 < Δ) (cQ : Δ ≤ 1 / (16 * ((k : ℝ) + 1)))
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hr : 0 < r) :
    let ε := Δ / (8 * ((k : ℝ) + 1))
    let σ := ε ^ 2 / 2048
    let τ := 1 / (1 + σ ^ 2 / 8)
    4 * Real.sqrt δ + 3 * q / r + 2 * C * r + σ ^ 2 / 8 ≤ ε / 2 →
      0 ≤ Δ / 4 ∧ Δ / 4 ≤ 1 / 64 ∧ 0 < τ * r / 1024 ∧
      4 * (Δ / 4) * Real.sqrt δ * r ≤ (τ * r / 1024) / 12 := by
  let ε := Δ / (8 * ((k : ℝ) + 1))
  let σ := ε ^ 2 / 2048
  let τ := 1 / (1 + σ ^ 2 / 8)
  change 4 * Real.sqrt δ + 3 * q / r + 2 * C * r + σ ^ 2 / 8 ≤ ε / 2 → _
  intro aed
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have g60 : Δ ≤ 1 / 16 := by
    have hm := (le_div_iff₀ (by positivity : 0 < 16 * ((k : ℝ) + 1))).mp cQ
    nlinarith [mul_nonneg hk hΔ.le]
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have cyd : ε * (8 * ((k : ℝ) + 1)) = Δ := by
    dsimp [ε]
    exact div_mul_cancel₀ _ (by positivity)
  have nOs : ε ≤ 1 / 128 := by nlinarith [mul_nonneg hε hk]
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  have hσ1 : σ ≤ 1 := by
    dsimp [σ]
    nlinarith
  have hτ : 3 / 4 ≤ τ := by
    change 3 / 4 ≤ 1 / (1 + σ ^ 2 / 8)
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have nOt : 0 ≤ 3 * q / r := by positivity
  have aeWH : 0 ≤ 2 * C * r := by positivity
  have hroot : Real.sqrt δ ≤ 1 / 1024 := by
    nlinarith [sq_nonneg σ]
  have hprod : Δ * Real.sqrt δ ≤ 1 / 16384 := by
    nlinarith [mul_le_mul g60 hroot (Real.sqrt_nonneg δ) (by norm_num : (0 : ℝ) ≤ 1 / 16)]
  refine ⟨by positivity, by linarith, by nlinarith, ?_⟩
  have hp := mul_le_mul_of_nonneg_right hprod hr.le
  have ht := mul_le_mul_of_nonneg_right hτ hr.le
  nlinarith
end Poincare.apI
namespace Poincare.apI
theorem nN9 {r τ t : ℝ}
    (hr : 0 < r) (hτ : 0 < τ)
    (ht : t ∈ Icc (7 * r / 12) (9 * r / 10)) :
    Icc (2 * τ * t - (τ * r / 1024) / 4)
      (2 * τ * t + (τ * r / 1024) / 4) ⊆
      Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8)) := by
  intro z hz
  have hlo := mul_le_mul_of_nonneg_left ht.1 hτ.le
  have hhi := mul_le_mul_of_nonneg_left ht.2 hτ.le
  have hτr := mul_pos hτ hr
  constructor <;> nlinarith [hz.1, hz.2]
end Poincare.apI
theorem PoincareMT.aO.swq
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin ((m + 1) + k))) M]
    [IsManifold (𝓡 ((m + 1) + k)) ∞ M]
    {g : PoincareMT.RiemannianMetric ((m + 1) + k) M}
    (D : PoincareMT.aO g) (hc : PoincareMT.mC g)
    (f h : Fin k → M → ℝ) (u : M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ (h i))
    (hu : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ u)
    (p : M) {r s q a δ z : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hq : 0 < q)
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 64) (hδ : 0 ≤ δ)
    (yJ : 4 * a * Real.sqrt δ * r ≤ s / 12)
    (hcompact : IsCompact (u ⁻¹' Icc (z - s / 4) (z + s / 4)))
    (hball : ∀ x, u x ∈ Icc (z - s / 4) (z + s / 4) →
      (g.edist p x).toReal < 2 * r)
    (hpair : ∀ i x, g.edist p x ≤ ENNReal.ofReal (2 * r) →
      g.cV x (D.gradient (f i) x) ≤ 1 ∧
      g.cV x (D.gradient (h i) x) ≤ 1 ∧
      g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1 + 2 * δ)
    (d2t : ∀ x, u x ∈ Ioo (z - s / 4) (z + s / 4) →
      (∀ i, |f i x - f i p| < q) →
      Function.Surjective (mfderiv (𝓡 ((m + 1) + k))
        𝓘(ℝ, Fin (k + 1) → ℝ)
        (fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ)
          ((1 - a) * u y + (a / ((k : ℝ) + 1)) * ∑ i, h i y)
          (fun i => f i y)) x)) :
    let β := a / ((k : ℝ) + 1)
    let F := fun y => (1 - a) * u y + β * ∑ i, h i y
    let b := (1 - a) * z + β * ∑ i, h i p
    let J := Ioo (b - s / 16) (b + s / 16)
    let S := {x | u x ∈ Ioo (z - s / 4) (z + s / 4) ∧
      ∀ i, |f i x - f i p| < q}
    ∃ (hS : IsOpen S)
      (hreg : ∀ x ∈ S, Function.Surjective (mfderiv (𝓡 ((m + 1) + k))
        𝓘(ℝ, Fin k → ℝ) (fun y i => f i y) x)),
      let U : TopologicalSpace.Opens M := ⟨S, hS⟩
      letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
        (m + 1) + k) := ⟨by simp⟩
      letI := Poincare.Geometry.Manifold.aEk.ajb
        (m := m + 1) (contMDiff_pi_space.mpr hf) U hreg (fun i => f i p)
      let incl := Poincare.Geometry.Manifold.aEk.abe
        (fun y i => f i y) U (fun i => f i p)
      ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (F ∘ incl) ∧
      IsProperMap (J.restrictPreimage (F ∘ incl)) ∧
      (∀ x, mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (F ∘ incl) x ≠ 0) ∧
      ∀ x, F (incl x) ∈ J →
        z - s / 6 < u (incl x) ∧ u (incl x) < z + s / 6 := by
  classical
  let β := a / ((k : ℝ) + 1)
  let F := fun y => (1 - a) * u y + β * ∑ i, h i y
  let b := (1 - a) * z + β * ∑ i, h i p
  let J := Ioo (b - s / 16) (b + s / 16)
  let S := {x | u x ∈ Ioo (z - s / 4) (z + s / 4) ∧
    ∀ i, |f i x - f i p| < q}
  let f₀ := fun y i => f i y
  have hf₀ : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f₀ :=
    contMDiff_pi_space.mpr hf
  have hF : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ F :=
    (contMDiff_const.mul hu).add (contMDiff_const.mul (ContMDiff.sum (fun i _ => hh i)))
  have hS : IsOpen S := by
    apply (isOpen_Ioo.preimage hu.continuous).inter
    have ht : IsOpen (⋂ i, {x | |f i x - f i p| < q}) :=
      isOpen_iInter_of_finite (fun i =>
        isOpen_lt (((hf i).continuous.sub continuous_const).abs) continuous_const)
    convert ht using 1
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  have hreg : ∀ x ∈ S, Surjective
      (mfderiv (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin k → ℝ) f₀ x) := by
    intro x hx
    exact sqi hf₀ hF x (d2t x hx.1 hx.2)
  refine ⟨hS, hreg, ?_⟩
  let U : Opens M := ⟨S, hS⟩
  let c := fun i => f i p
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
      (m + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m + 1) hf₀ U hreg c
  let L := afj f₀ U c
  let incl : L → M := abe f₀ U c
  change ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (F ∘ incl) ∧
    IsProperMap (J.restrictPreimage (F ∘ incl)) ∧
    (∀ x : L, mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (F ∘ incl) x ≠ 0) ∧
    ∀ x : L, F (incl x) ∈ J → z - s / 6 < u (incl x) ∧ u (incl x) < z + s / 6
  have hincl : ContMDiff (𝓡 (m + 1)) (𝓡 ((m + 1) + k)) ∞ incl :=
    aF1 hf₀ U hreg c
  have o8 (x : L) (i : Fin k) : f i (incl x) = f i p := by
    exact congrFun x.2 i
  have kHy (x : L) : incl x ∈ S := (x : U).2
  have sxi (x : L) :
      |F (incl x) - (1 - a) * u (incl x) - β * ∑ i, h i p| ≤ s / 12 := by
    have biw := (kHy x).1
    have apn := hball (incl x) ⟨biw.1.le, biw.2.le⟩
    have he := D.nN5 hc f h u hf hh p (incl x)
      hδ (q := 0) (by norm_num) ha (fun i y hy => ?_) (fun i => by simp [o8 x i])
    · change |F (incl x) - (1 - a) * u (incl x) - β * ∑ i, h i p| ≤ _ at he
      calc
        _ ≤ a * (2 * Real.sqrt δ * (g.edist p (incl x)).toReal + 0) := he
        _ ≤ 4 * a * Real.sqrt δ * r := by
          nlinarith [mul_nonneg ha (Real.sqrt_nonneg δ),
            mul_le_mul_of_nonneg_left apn.le (mul_nonneg ha (Real.sqrt_nonneg δ))]
        _ ≤ s / 12 := yJ
    · apply hpair i y
      apply hy.trans
      apply (ENNReal.toReal_le_toReal (g.edist_ne_top p (incl x)) ENNReal.ofReal_ne_top).mp
      rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * r)]
      exact apn.le
  have hinner (x : L) (hx : F (incl x) ∈ J) :
      z - s / 6 < u (incl x) ∧ u (incl x) < z + s / 6 := by
    obtain ⟨he₁, he₂⟩ := abs_le.mp (sxi x)
    have hx₁ : b - s / 16 < F (incl x) := hx.1
    have hx₂ : F (incl x) < b + s / 16 := hx.2
    dsimp only [b] at hx₁ hx₂
    have ha1 : 0 < 1 - a := by linarith
    have has : a * s ≤ s / 64 := by nlinarith
    constructor
    · by_contra! hn
      have hm := mul_le_mul_of_nonneg_left hn ha1.le
      nlinarith
    · by_contra! hn
      have hm := mul_le_mul_of_nonneg_left hn ha1.le
      nlinarith
  let K := {x : M | u x ∈ Icc (z - s / 6) (z + s / 6) ∧ f₀ x = c}
  have hK : IsCompact K := by
    apply hcompact.of_isClosed_subset
      ((isClosed_Icc.preimage hu.continuous).inter
        (isClosed_eq hf₀.continuous continuous_const))
    intro x hx
    exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  have hKS : K ⊆ S := by
    intro x hx
    refine ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ?_⟩
    intro i
    have hi : f i x = f i p := congrFun hx.2 i
    simpa [hi] using hq
  have bn3 : incl '' (incl ⁻¹' K) = K := by
    apply Set.Subset.antisymm (image_preimage_subset _ _)
    intro x hx
    refine ⟨⟨⟨x, hKS hx⟩, hx.2⟩, hx, rfl⟩
  have hKL : IsCompact (incl ⁻¹' K) := by
    apply (b8O f₀ U c).isCompact_iff.mpr
    rwa [bn3]
  refine ⟨hF.comp hincl, ?_, ?_, hinner⟩
  · apply Poincare.kF2
      (hF.continuous.comp hincl.continuous) J hKL
    intro x hx
    exact ⟨⟨(hinner x hx).1.le, (hinner x hx).2.le⟩, x.2⟩
  · intro x
    exact nMl hf₀ hF U hreg c x
      (d2t (incl x) (kHy x).1 (kHy x).2)
end
section
open Set MeasureTheory
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {m : ℕ} {M : Type*} [Qb M]
  [Qh M] [Qi M] [T3Space M]
  [Qd (Qa ℝ (Fin (m + 2))) M]
  [Qf (𝓡 (m + 2)) ∞ M]
  {g : RiemannianMetric (m + 2) M}
theorem suC
    (D : aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ f)
    {I : Set ℝ} (hI : IsOpen I)
    (kZ : IsProperMap (I.restrictPreimage f))
    (hreg : ∀ x, f x ∈ I → mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x ≠ 0)
    {t α : ℝ} (ht : t ∈ I) (hα : 0 < α)
    (oM : ∀ x, f x = t → 1 / α ≤ g.cV x (g.gradient f x)) :
    let U := g.ahS hf
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf U (g.atu hf) (m + 1) t
    letI := alx hf U (g.atu hf) (m + 1) t
    let DL := (RiemannianMetric.arI
      hf U (g.atu hf) t g).abj
    (∫ z, max 0 (DL.aF z) /
      g.cV (aai f U t z) (g.gradient f (aai f U t z))
      ∂g.awL hf U (g.atu hf) t) ≤
      α * (∫ z, max 0 (DL.aF z)
        ∂g.awL hf U (g.atu hf) t) := by
  let U := g.ahS hf
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  letI := ahu hf U (g.atu hf) (m + 1) t
  letI := alx hf U (g.atu hf) (m + 1) t
  let DL := (RiemannianMetric.arI
    hf U (g.atu hf) t g).abj
  let S := fun x => D.aF x -
    2 * D.e4 x (D.aGW f x) (D.aGW f x) + D.cFX f x
  have hUq : (U : Set M) ⊆ {x | 0 < D.aiZ f x} := by
    intro x hx
    exact Real.sqrt_pos.mp hx
  have hSc : ContinuousOn S U :=
    (D.ayr.continuousOn.sub
      ((D.g6I hf).mono hUq |>.const_mul 2)).add
      ((D.jeQ hf).mono hUq)
  have aAO : ContinuousOn (fun x => max 0 (S x)) U :=
    (continuousOn_const (c := (0 : ℝ))).sup hSc
  have kG2 : ContinuousOn
      (fun x => max 0 (S x) / g.cV x (g.gradient f x)) U :=
    aAO.div (g.cqP hf).continuousOn
      (fun _ hx => ne_of_gt hx)
  have hiS := d2J hf hI kZ hreg ht aAO
  have hiW := d2J hf hI kZ hreg ht kG2
  dsimp only [Function.comp_def] at hiS hiW
  have hbound := integral_mono hiW (hiS.const_mul α) (fun z => by
    have hs : 0 < g.cV (aai f U t z)
        (g.gradient f (aai f U t z)) := z.1.2
    have dL9 := (div_le_iff₀ hα).mp (oM (aai f U t z) z.2)
    have hinv : 1 / g.cV (aai f U t z)
        (g.gradient f (aai f U t z)) ≤ α :=
      (div_le_iff₀ hs).mpr (by nlinarith only [dL9])
    calc
      _ = max 0 (S (aai f U t z)) *
          (1 / g.cV (aai f U t z)
            (g.gradient f (aai f U t z))) := by ring
      _ ≤ max 0 (S (aai f U t z)) * α :=
        mul_le_mul_of_nonneg_left hinv (le_max_left _ _)
      _ = _ := mul_comm _ _)
  rw [integral_const_mul] at hbound
  have hscalar (z : akZ f U t) : DL.aF z = S (aai f U t z) :=
    D.jer g hf U (g.atu hf) t DL z
  change (∫ z, max 0 (DL.aF z) /
      g.cV (aai f U t z) (g.gradient f (aai f U t z))
      ∂g.awL hf U (g.atu hf) t) ≤
    α * (∫ z, max 0 (DL.aF z)
      ∂g.awL hf U (g.atu hf) t)
  simp_rw [hscalar]
  exact hbound
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
theorem PoincareMT.aO.suq
    {m : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) M]
    [IsManifold (𝓡 (m + 2)) ∞ M]
    {g : PoincareMT.RiemannianMetric (m + 2) M}
    (D : PoincareMT.aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ f)
    (t : ℝ) {K : M → ℝ} (hKc : ContinuousOn K (g.ahS hf))
    (hK : ∀ x, f x = t → 0 ≤ K x)
    (hsec : ∀ x, f x = t → ∀ v w : TangentSpace (𝓡 (m + 2)) x,
      -K x ≤ D.oH x v w)
    {β : ℝ} (hβ : 0 ≤ β)
    (agQ : ∀ x, f x = t → ∀ v : TangentSpace (𝓡 (m + 2)) x,
      g.inner x (D.gradient f x) v = 0 →
      D.k8 f x v v / Real.sqrt (D.aiZ f x) ≤ β * g.inner x v v) :
    let U := g.ahS hf
    let hreg := g.atu hf
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf U hreg (m + 1) t
    letI := alx hf U hreg (m + 1) t
    let gL := PoincareMT.RiemannianMetric.arI hf U hreg t g
    let E := D.bVD f K β ∘ aai f U t
    Continuous E ∧ ∀ z : akZ f U t, 0 ≤ E z ∧
      ∀ v w : TangentSpace (𝓡 (m + 1)) z,
        -E z ≤ gL.abj.oH z v w := by
  let U := g.ahS hf
  let hreg := g.atu hf
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf U hreg (m + 1) t
  let := alx hf U hreg (m + 1) t
  let gL := PoincareMT.RiemannianMetric.arI hf U hreg t g
  let incl := aai f U t
  let E := D.bVD f K β ∘ incl
  refine ⟨(D.kG0 hf hKc β).comp_continuous
    (aTb hf U hreg (m + 1) t).continuous (fun z => z.1.2), ?_⟩
  intro z
  have hEn : 0 ≤ E z := D.kGV f K hβ (hK (incl z) z.2)
  refine ⟨hEn, ?_⟩
  apply gL.abj.kG1 z (neg_nonpos.mpr hEn)
  intro u v hu hv huv
  have aks (w : TangentSpace (𝓡 (m + 1)) z) :
      g.inner (incl z) (D.gradient f (incl z))
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) incl z w) = 0 := by
    have hk : mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f (incl z)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) incl z w) = 0 := by
      change mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) incl z w ∈
        (mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f (incl z)).ker
      rw [← e8w hf U hreg (m + 1) t z]
      exact ⟨w, rfl⟩
    rw [D.aha]
    have hk' := congrArg (fun q => NormedSpace.fromTangentSpace (f (incl z)) q) hk
    convert hk' using 1 <;>
      simp only [mvfderiv, ContinuousLinearMap.coe_comp,
        Function.comp_apply, map_zero]; rfl
  have hs := D.nNG
    hf U hreg t (K (incl z)) β hβ gL.abj z
    (fun a b _ _ _ => hsec (incl z) z.2 a b)
    (fun w => agQ (incl z) z.2 _ (aks w)) u v hu hv huv
  simpa only [E, Function.comp_apply, PoincareMT.aO.bVD,
    neg_add_rev, sub_eq_add_neg, add_comm] using hs
end
section
open Set MeasureTheory
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qh M] [Qi M] [T3Space M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qf (𝓡 (n + 1)) ∞ M]
  {g : RiemannianMetric (n + 1) M}
theorem suD
    (D : aO g)
    {f : M → ℝ} (hf : Ql (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    {I : Set ℝ} (hI : IsOpen I)
    (kZ : IsProperMap (I.restrictPreimage f))
    (hreg : ∀ x, f x ∈ I → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
    {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hn : 2 ≤ n) (hα : 0 < α) (abC : Icc a b ⊆ I)
    {K : M → ℝ} (hKc : Qm K (g.ahS hf))
    (hK : ∀ x ∈ f ⁻¹' Icc a b, 0 ≤ K x)
    (aeW : ∀ t ∈ Icc a b, g.aTd hf t ≤ α * t ^ n)
    (agQ : ∀ t ∈ Icc a b, ∀ x, f x = t →
      ∀ v : Qc (𝓡 (n + 1)) x,
        g.inner x (D.gradient f x) v = 0 →
        D.k8 f x v v / Real.sqrt (D.aiZ f x) ≤ (α / t) * g.inner x v v)
    (oM : ∀ x ∈ f ⁻¹' Icc a b,
      1 / α ≤ g.cV x (g.gradient f x) ∧
        g.cV x (g.gradient f x) ≤ 1) :
    (∫ t in Icc a b, 1 + ∫ z,
      D.bVD f K (α / t) (aai f (g.ahS hf) t z)
      ∂g.awL hf (g.ahS hf) (g.atu hf) t) ≤
      (∫ x in f ⁻¹' Icc a b, K x ∂g.e6) +
        ((b - a) + ((n : ℝ) * (1 + α) * α ^ 3 + α ^ 2) * b ^ (n - 1)) := by
  let U := g.ahS hf
  let A := g.aTd hf
  let J := fun t => ∫ z, K (aai f U t z)
    ∂g.awL hf U (g.atu hf) t
  let N := fun t => ∫ z, max 0 (-D.a3M f (aai f U t z))
    ∂g.awL hf U (g.atu hf) t
  let E := fun t => ∫ z, D.bVD f K (α / t) (aai f U t z)
    ∂g.awL hf U (g.atu hf) t
  have hc := Poincare.bRN.dxc kZ abC
  have hU : f ⁻¹' Icc a b ⊆ U := fun x hx =>
    (g.cx4 hf x).mpr (hreg x (abC hx))
  have hJc : Qm J (Icc a b) :=
    g.g6J hf U
      (g.atu hf) hc hU hKc
  have hNc : Qm N (Icc a b) :=
    g.g6J hf U
      (g.atu hf) hc hU
      ((continuousOn_const (c := (0 : ℝ))).sup
        (D.emL hf).neg)
  have hAs := (D.fCQ hf hI kZ hreg).1
  have hAc : Qm A (Icc a b) := hAs.continuousOn.mono abC
  have hDc : Qm (deriv A) (Icc a b) :=
    (hAs.continuousOn_deriv_of_isOpen hI (by simp)).mono abC
  have hβc : Qm (fun t : ℝ => α / t) (Icc a b) :=
    continuousOn_const.div continuousOn_id (fun t ht => (ha.trans_le ht.1).ne')
  have hEc : Qm E (Icc a b) := by
    apply (hJc.add ((hNc.add ((hβc.const_mul n).mul hAc)).mul hβc)).congr
    intro t ht
    exact D.kG3 hf hI kZ hreg (abC ht) hKc (α / t)
  have hWi := (hAc.mul (hβc.pow 2)).integrableOn_compact isCompact_Icc
    (μ := volume)
  have hDi := (hDc.mul hβc).integrableOn_compact isCompact_Icc (μ := volume)
  have hJi := hJc.integrableOn_compact isCompact_Icc (μ := volume)
  have hEi := hEc.integrableOn_compact isCompact_Icc (μ := volume)
  have hi1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc a b) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) :
      1 + E t ≤ J t + (1 + (n : ℝ) * (1 + α) * (A t * (α / t) ^ 2) -
        deriv A t * (α / t)) := by
    have h := D.suY hf hI kZ hreg (abC ht)
      hα (div_nonneg hα.le (ha.trans_le ht.1).le) hKc (agQ t ht)
      (fun x hx => oM x (by change f x ∈ Icc a b; rwa [hx]))
    change E t ≤ J t + (n : ℝ) * (1 + α) * (α / t) ^ 2 * A t -
      (α / t) * deriv A t at h
    nlinarith only [h]
  have hbound := setIntegral_mono_on (hi1.add hEi)
    (hJi.add ((hi1.add (hWi.const_mul ((n : ℝ) * (1 + α)))).sub hDi))
    measurableSet_Icc hpoint
  have nNQ := Poincare.apI.sqW
    ha hab hn hα.le hAc
    ((hAs.differentiableOn (by simp)).mono (Ioo_subset_Icc_self.trans abC))
    (by apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hab])
    (fun t ht => ⟨g.jeR hf t, aeW t ht⟩)
  simp only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at nNQ
  have bKL : (∫ t in Icc a b, J t) ≤ ∫ x in f ⁻¹' Icc a b, K x ∂g.e6 := by
    let s := fun x => g.cV x (g.gradient f x)
    have hsc : Qq s := g.cqP hf
    have heq := g.kG4 hf U (g.atu hf)
      hc hU (hKc.mul hsc.continuousOn)
    dsimp only [Pi.mul_apply] at heq
    have hEq : (∫ x in f ⁻¹' Icc a b, K x * s x ∂g.e6) = ∫ t in Icc a b, J t := by
      rw [heq]
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      apply integral_congr_ae
      filter_upwards [] with z
      exact mul_div_cancel_right₀ _ (ne_of_gt z.1.2)
    rw [← hEq]
    exact setIntegral_mono_on ((hKc.mul hsc.continuousOn).mono hU |>.integrableOn_compact hc)
      ((hKc.mono hU).integrableOn_compact hc)
      (isClosed_Icc.preimage hf.continuous).measurableSet
      (fun x hx => by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (oM x hx).2 (hK x hx))
  change (∫ t in Icc a b, 1 + E t) ≤ _ at hbound ⊢
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at hbound
  change IntegrableOn (fun t => A t * (α / t) ^ 2) (Icc a b) volume at hWi
  change IntegrableOn (fun t => deriv A t * (α / t)) (Icc a b) volume at hDi
  have hiP : IntegrableOn (fun t => 1 + (n : ℝ) * (1 + α) *
      (A t * (α / t) ^ 2)) (Icc a b) volume :=
    hi1.add (hWi.const_mul ((n : ℝ) * (1 + α)))
  have hiR : IntegrableOn (fun t => 1 + (n : ℝ) * (1 + α) *
      (A t * (α / t) ^ 2) - deriv A t * (α / t)) (Icc a b) volume := hiP.sub hDi
  rw [integral_add hJi hiR, integral_sub hiP hDi,
    integral_add hi1 (hWi.const_mul ((n : ℝ) * (1 + α))), integral_const_mul,
    integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ,
    ← Measure.real, Real.volume_real_Icc_of_le hab] at hbound
  linarith only [hbound, nNQ, bKL]
end PoincareMT.aO
end
section
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oHv
    (G : RiemannianMetric 2 d6) {K : Set d6}
    (hK : Qo K) {a b : ℝ} (hab : a < b) {q : ℝ → d6}
    (ow : G.og q (Ioo a b)) (hmap : MapsTo q (Ioo a b) K) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∃ eta : ℝ → d6,
      EqOn eta q (Ioo a b) ∧ eta b ∈ K ∧ G.og eta (Ioo a (b + epsilon)) := by
  let p : d6 := 0
  have nT := ow.c73 isOpen_Ioo p (fun _ _ => by simp)
  have hq (t : ℝ) (ht : t ∈ Ioo a b) : Qg q (deriv q t) t := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using
      (nT t ht).1
  have hw (t : ℝ) (ht : t ∈ Ioo a b) : Qg (deriv q)
      (-ajp (G.c7 (extChartAt (𝓡 2) p).symm)
        (q t) (deriv q t) (deriv q t)) t := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using
      (nT t ht).2
  obtain ⟨epsilon, hepsilon, eta, v, heq, _, j6, an1⟩ :=
    G.nYn p hK (fun _ _ => by simp) hab
      (fun t ht => hmap ht) hq hw
  refine ⟨epsilon, hepsilon, eta, heq, j6, ?_⟩
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, id_eq] using!
    G.dx6 p isOpen_Ioo an1
theorem jwZ
    (G : RiemannianMetric 2 d6) {K : Set d6}
    (hK : Qo K) {a b : ℝ} (hab : a < b) {q : ℝ → d6}
    (ow : G.og q (Ioo a b)) (hmap : MapsTo q (Ioo a b) K)
    (hc : ContinuousWithinAt q (Ici a) a) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∃ eta : ℝ → d6,
      EqOn eta q (Ico a b) ∧ G.og eta (Ioo (a - epsilon) b) := by
  have hrev : G.og (fun t => q (-t)) (Ioo (-b) (-a)) := by
    have hh := ow.bip (-1) 0
    simp only [neg_one_mul, add_zero] at hh
    intro t ht
    exact hh t ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨epsilon, hepsilon, eta, heq, _, jh⟩ :=
    oHv G hK (neg_lt_neg hab) hrev
      (fun t ht => hmap ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  let zeta := fun t => eta (-t)
  have axi : G.og zeta (Ioo (a - epsilon) b) := by
    have hh := jh.bip (-1) 0
    simp only [neg_one_mul, add_zero] at hh
    intro t ht
    exact hh t ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hza : ContinuousAt zeta a :=
    (axi.contMDiffAt (show a ∈ Ioo (a - epsilon) b from ⟨by linarith, hab⟩)).continuousAt
  have iJ : zeta =ᶠ[𝓝[>] a] q := by
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    have h := heq (show -t ∈ Ioo (-b) (-a) from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    simpa only [zeta, neg_neg] using h
  have hpoint : zeta a = q a :=
    tendsto_nhds_unique ((hza.tendsto.mono_left nhdsWithin_le_nhds).congr' iJ)
      (hc.mono Ioi_subset_Ici_self)
  refine ⟨epsilon, hepsilon, zeta, ?_, axi⟩
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · simpa only [← h] using hpoint
  · have hh := heq (show -t ∈ Ioo (-b) (-a) from ⟨by linarith [ht.2], by linarith⟩)
    simpa only [zeta, neg_neg] using hh
theorem uM3
    (G : RiemannianMetric 2 d6) {K : Set d6}
    (hK : Qo K) {a b : ℝ} (hab : a < b) {q : ℝ → d6}
    (ow : G.og q (Ioo a b)) (hmap : MapsTo q (Ioo a b) K)
    (hc : ContinuousWithinAt q (Ici a) a) :
    ∃ v : d6, Qp q v (Ioi a) a := by
  obtain ⟨epsilon, hepsilon, eta, heq, jh⟩ :=
    jwZ G hK hab ow hmap hc
  have hd : Qg eta (deriv eta a) a :=
    (contMDiffAt_iff_contDiffAt.mp (jh.contMDiffAt
      (show a ∈ Ioo (a - epsilon) b from ⟨by linarith, hab⟩))).differentiableAt
        (by simp) |>.hasDerivAt
  refine ⟨deriv eta a, hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    exact (heq ⟨ht.1.le, ht.2⟩).symm
  · exact (heq ⟨le_rfl, hab⟩).symm
theorem uM4
    (G : RiemannianMetric 2 d6) {K : Set d6}
    (hK : Qo K) {a b : ℝ} (hab : a < b) {q : ℝ → d6}
    (ow : G.og q (Ioo a b)) (hmap : MapsTo q (Ioo a b) K)
    (hc : ContinuousWithinAt q (Ici a) a) {c : ℝ} (hcab : c ∈ Ioo a b)
    (hne : q a ≠ q c) {v : d6}
    (hv : Qp q v (Ioi a) a) : v ≠ 0 := by
  obtain ⟨epsilon, hepsilon, eta, heq, jh⟩ :=
    jwZ G hK hab ow hmap hc
  have hd : Qg eta (deriv eta a) a :=
    (contMDiffAt_iff_contDiffAt.mp (jh.contMDiffAt
      (show a ∈ Ioo (a - epsilon) b from ⟨by linarith, hab⟩))).differentiableAt
        (by simp) |>.hasDerivAt
  have hdq : Qp q (deriv eta a) (Ioi a) a := by
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      exact (heq ⟨ht.1.le, ht.2⟩).symm
    · exact (heq ⟨le_rfl, hab⟩).symm
  have biB : v = deriv eta a :=
    (hv.derivWithin (uniqueDiffWithinAt_Ioi a)).symm.trans
      (hdq.derivWithin (uniqueDiffWithinAt_Ioi a))
  rw [biB]
  apply jh.oay isOpen_Ioo hcab.1.le
    (show Icc a c ⊆ Ioo (a - epsilon) b from fun t ht =>
      ⟨by linarith [ht.1], ht.2.trans_lt hcab.2⟩)
    (show eta a ≠ eta c from by rw [heq ⟨le_rfl, hab⟩, heq ⟨hcab.1.le, hcab.2⟩]; exact hne)
  exact ⟨le_rfl, hcab.1.le⟩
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
theorem uOG
    (theta : d6) (lX : ‖theta‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    Qx (fun x : d6 => ‖x‖) (innerSL ℝ theta) (r • theta) := by
  have hnorm : ‖r • theta‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, lX, mul_one]
  have yT := Real.hasDerivAt_sqrt (show ‖r • theta‖ ^ 2 ≠ 0 by rw [hnorm]; positivity)
  have h := yT.comp_hasFDerivAt (r • theta)
    (hasStrictFDerivAt_norm_sq (r • theta)).hasFDerivAt
  convert! h using 1
  · funext x
    exact (Real.sqrt_sq (norm_nonneg x)).symm
  · ext w
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left,
      hnorm, Real.sqrt_sq hr.le]
    field_simp
    ring
theorem uOH
    (N : ajz) {e : d6 → d6}
    (b : OrthonormalBasis (Fin 2) ℝ d6)
    {r : ℝ} (hr : 0 < r)
    (he : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e (r • b 0))
    (hi : Function.Injective (mfderiv (𝓡 2) (𝓡 2) e (r • b 0)))
    (afr : ∀ᶠ s in 𝓝 r, ∀ w : d6,
      N.metric.c7 e (s • b 0) (s • b 0) w = inner ℝ (s • b 0) w)
    {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' r)
    (w : d6) :
    let ρ : ℝ → ℝ := fun s => N.metric.zR e (s • b 0)
    let B := N.metric.c7 e
    let Y : d6 → d6 := fun x => f ‖x‖ • x
    B (r • b 0) (fderiv ℝ Y (r • b 0) w +
      ajp B (r • b 0) w (Y (r • b 0))) w =
      (f r + r * f') * inner ℝ (b 0) w ^ 2 +
        f r * (ρ r ^ 2 + r * ρ r * deriv ρ r) * inner ℝ (b 1) w ^ 2 := by
  let B : d6 → d6 →L[ℝ] d6 →L[ℝ] ℝ :=
    N.metric.c7 e
  let ρ : ℝ → ℝ := fun s => N.metric.zR e (s • b 0)
  let Y : d6 → d6 := fun x => f ‖x‖ • x
  have hnorm : ‖r • b 0‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, b.norm_eq_one, mul_one]
  have lgM := uOG (b 0) (b.norm_eq_one 0) hr
  have hfD : HasFDerivAt (fun x : d6 => f ‖x‖)
      (f' • innerSL ℝ (b 0)) (r • b 0) := by
    have hf' : HasDerivAt f f' ‖r • b 0‖ := by simpa only [hnorm] using hf
    exact hf'.comp_hasFDerivAt _ lgM
  have hY := hfD.smul (hasFDerivAt_id (r • b 0))
  have hDY : fderiv ℝ Y (r • b 0) w =
      (f' * inner ℝ (b 0) w) • (r • b 0) + f r • w := by
    change fderiv ℝ ((fun x : d6 => f ‖x‖) • id) (r • b 0) w = _
    rw [hY.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul, hnorm, id_eq, add_comm]
  have hB : DifferentiableAt ℝ B (r • b 0) :=
    (N.metric.aii he).differentiableAt (by simp)
  have hsymm : ∀ᶠ x in 𝓝 (r • b 0), ∀ u v, B x u v = B x v u :=
    Eventually.of_forall fun _ _ _ => N.metric.symm _ _ _
  have hΓ : ajp B (r • b 0) w (Y (r • b 0)) =
      f r • ajp B (r • b 0) (r • b 0) w := by
    change abq.aaZ B (r • b 0) w
      (f ‖r • b 0‖ • (r • b 0)) = _
    rw [hnorm, map_smul, abq.cqW hB hsymm]
    rfl
  have d7 := ldo N e b hr afr.self_of_nhds w
  have hconn := uFS N b hr he hi afr w
  change B (r • b 0) (ajp B (r • b 0) (r • b 0) w) w =
    r * ρ r * deriv ρ r * inner ℝ (b 1) w ^ 2 at hconn
  change B (r • b 0) w w = inner ℝ (b 0) w ^ 2 +
    ρ r ^ 2 * inner ℝ (b 1) w ^ 2 at d7
  have hrow := ldn N e b hr afr.self_of_nhds w
  change B (r • b 0) (b 0) w = inner ℝ (b 0) w at hrow
  change B (r • b 0) (fderiv ℝ Y (r • b 0) w +
    ajp B (r • b 0) w (Y (r • b 0))) w =
      (f r + r * f') * inner ℝ (b 0) w ^ 2 +
        f r * (ρ r ^ 2 + r * ρ r * deriv ρ r) * inner ℝ (b 1) w ^ 2
  rw [hDY, hΓ]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    d7, hconn, hrow]
  ring
theorem uIC
    (N : ajz) {e : d6 → d6}
    (b : OrthonormalBasis (Fin 2) ℝ d6)
    {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) (fMg : κ * r < Real.pi)
    (he : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e (r • b 0))
    (hi : Function.Injective (mfderiv (𝓡 2) (𝓡 2) e (r • b 0)))
    (afr : ∀ᶠ s in 𝓝 r, ∀ w : d6,
      N.metric.c7 e (s • b 0) (s • b 0) w = inner ℝ (s • b 0) w)
    (hlog : let y : ℝ → ℝ := fun s => s * N.metric.zR e (s • b 0)
      κ * Real.cos (κ * r) / Real.sin (κ * r) ≤ deriv y r / y r)
    (w : d6) :
    let B := N.metric.c7 e
    let Y : d6 → d6 :=
      fun x => (Real.sin (κ * ‖x‖) / (κ * ‖x‖)) • x
    Real.cos (κ * r) * B (r • b 0) w w ≤
      B (r • b 0) (fderiv ℝ Y (r • b 0) w +
        ajp B (r • b 0) w (Y (r • b 0))) w := by
  let ρ : ℝ → ℝ := fun s => N.metric.zR e (s • b 0)
  let y : ℝ → ℝ := fun s => s * ρ s
  have hρ : DifferentiableAt ℝ ρ r := by
    exact ((N.metric.aFq he hi).1.comp
      (f := fun s : ℝ => s • b 0) r (by fun_prop)).differentiableAt (by simp)
  have aLe : 0 < ρ r := (N.metric.aFq he hi).2
  have hyd : deriv y r = ρ r + r * deriv ρ r := by
    convert! ((hasDerivAt_id r).mul hρ.hasDerivAt).deriv using 1
    simp only [id_eq, one_mul]
  have hsin : 0 < Real.sin (κ * r) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hκ hr) fMg
  have hlin : HasDerivAt (fun s : ℝ => κ * s) κ r := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id r).const_mul κ
  have lgN : HasDerivAt (fun s : ℝ => Real.sin (κ * s))
      (κ * Real.cos (κ * r)) r := by
    simpa only [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (κ * r)).comp r hlin
  have hf := lgN.div hlin (mul_pos hκ hr).ne'
  have hp := uOH N b hr he hi afr hf w
  have ads : Real.sin (κ * r) / (κ * r) + r *
      ((κ * Real.cos (κ * r) * (κ * r) - Real.sin (κ * r) * κ) / (κ * r) ^ 2) =
        Real.cos (κ * r) := by
    field_simp
    ring
  have a95 : (Real.sin (κ * r) / (κ * r)) *
      (ρ r ^ 2 + r * ρ r * deriv ρ r) =
        (Real.sin (κ * r) / κ) * (deriv y r / y r) * ρ r ^ 2 := by
    rw [hyd]
    dsimp only [y]
    field_simp
  change κ * Real.cos (κ * r) / Real.sin (κ * r) ≤ deriv y r / y r at hlog
  have hcomp : Real.cos (κ * r) ≤ (Real.sin (κ * r) / κ) * (deriv y r / y r) := by
    have h := mul_le_mul_of_nonneg_left hlog (div_pos hsin hκ).le
    have hcancel : Real.sin (κ * r) / κ *
        (κ * Real.cos (κ * r) / Real.sin (κ * r)) = Real.cos (κ * r) := by
      field_simp
    rwa [hcancel] at h
  change N.metric.c7 e (r • b 0)
    (fderiv ℝ (fun x : d6 => (Real.sin (κ * ‖x‖) / (κ * ‖x‖)) • x)
      (r • b 0) w + ajp (N.metric.c7 e)
        (r • b 0) w ((Real.sin (κ * ‖r • b 0‖) / (κ * ‖r • b 0‖)) • (r • b 0))) w =
    (Real.sin (κ * r) / (κ * r) + r *
      ((κ * Real.cos (κ * r) * (κ * r) - Real.sin (κ * r) * κ) / (κ * r) ^ 2)) *
        inner ℝ (b 0) w ^ 2 +
      Real.sin (κ * r) / (κ * r) * (ρ r ^ 2 + r * ρ r * deriv ρ r) *
        inner ℝ (b 1) w ^ 2 at hp
  rw [ads, a95] at hp
  dsimp only
  rw [hp, ldo N e b hr afr.self_of_nhds w, mul_add]
  apply add_le_add le_rfl
  have h := mul_le_mul_of_nonneg_right hcomp
    (mul_nonneg (sq_nonneg (ρ r)) (sq_nonneg (inner ℝ (b 1) w)))
  simpa only [ρ, mul_assoc] using h
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT
theorem uOk
    {R kappa alpha : ℝ} (hR : 0 < R) (aaS : 0 < kappa)
    {J J' J'' k : ℝ → ℝ}
    (hJ : ∀ t ∈ Icc (0 : ℝ) R, Qg J (J' t) t)
    (hJ' : Qm J' (Icc (0 : ℝ) R))
    (hJ'' : ∀ t ∈ Ioo (0 : ℝ) R, Qg J' (J'' t) t)
    (hzero : J 0 = 1) (z5 : -alpha ≤ J' 0)
    (hjac : ∀ t ∈ Ioo (0 : ℝ) R, J'' t + k t * J t = 0)
    (hk : ∀ t ∈ Ioo (0 : ℝ) R, k t ≤ kappa ^ 2)
    (hpos : ∀ t ∈ Icc (0 : ℝ) R,
      0 < Real.cos (kappa * t) - alpha / kappa * Real.sin (kappa * t)) :
    ∀ t ∈ Icc (0 : ℝ) R,
      Real.cos (kappa * t) - alpha / kappa * Real.sin (kappa * t) ≤ J t := by
  let M : ℝ → ℝ := fun t => Real.cos (kappa * t) -
    alpha / kappa * Real.sin (kappa * t)
  let M' : ℝ → ℝ := fun t => -kappa * Real.sin (kappa * t) -
    alpha * Real.cos (kappa * t)
  let M'' : ℝ → ℝ := fun t => -kappa ^ 2 * Real.cos (kappa * t) +
    alpha * kappa * Real.sin (kappa * t)
  have hsin (t : ℝ) : Qg (fun s => Real.sin (kappa * s))
      (kappa * Real.cos (kappa * t)) t := by
    simpa only [Function.comp_def, id_eq, mul_one, mul_comm] using
      (Real.hasDerivAt_sin (kappa * t)).comp t ((hasDerivAt_id t).const_mul kappa)
  have hcos (t : ℝ) : Qg (fun s => Real.cos (kappa * s))
      (-kappa * Real.sin (kappa * t)) t := by
    simpa only [Function.comp_def, id_eq, mul_one, mul_comm, neg_mul, mul_neg] using
      (Real.hasDerivAt_cos (kappa * t)).comp t ((hasDerivAt_id t).const_mul kappa)
  have hM (t : ℝ) : Qg M (M' t) t := by
    convert! (hcos t).sub ((hsin t).const_mul (alpha / kappa)) using 1
    dsimp only [M']
    field_simp
  have hM' (t : ℝ) : Qg M' (M'' t) t := by
    convert! ((hsin t).const_mul (-kappa)).sub ((hcos t).const_mul alpha) using 1
    dsimp only [M'']
    ring
  apply uOe (kappa := kappa) hR hJ hJ' hJ''
    (fun t _ => hM t) (by dsimp only [M']; fun_prop) (fun t _ => hM' t) hpos
  · simpa only [M, mul_zero, Real.cos_zero, Real.sin_zero, mul_zero, sub_zero] using hzero
  · simpa only [M', mul_zero, Real.sin_zero, Real.cos_zero, mul_one,
      zero_sub] using z5
  · exact hjac
  · intro t _
    dsimp only [M, M'']
    field_simp
    ring
  · exact hk
theorem uOl
    {delta kappa alpha : ℝ} (hdelta : 0 < delta)
    (aaS : 0 < kappa) (aal : 0 ≤ alpha) :
    ∃ R : ℝ, 0 < R ∧ R < 1 / 10 ∧
      ∀ t ∈ Icc (0 : ℝ) R,
        1 - delta ≤ Real.cos (kappa * t) - alpha / kappa * Real.sin (kappa * t) := by
  let D := 1 + alpha + kappa ^ 2
  let R := min (1 / 20 : ℝ) (delta / (2 * D))
  have hD : 0 < D := by dsimp only [D]; positivity
  have hR : 0 < R := lt_min (by norm_num) (div_pos hdelta (mul_pos (by norm_num) hD))
  refine ⟨R, hR, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro t ht
  have ht1 : t ≤ 1 := ht.2.trans ((min_le_left _ _).trans (by norm_num))
  have htD : t * (2 * D) ≤ delta :=
    (le_div_iff₀ (mul_pos (by norm_num) hD)).mp (ht.2.trans (min_le_right _ _))
  have hsq : t ^ 2 ≤ t := by nlinarith [ht.1]
  have aUe := Real.one_sub_sq_div_two_le_cos (x := kappa * t)
  have hsin := mul_le_mul_of_nonneg_left (Real.sin_le (mul_nonneg aaS.le ht.1))
    (div_nonneg aal aaS.le)
  have hcancel : alpha / kappa * (kappa * t) = alpha * t := by field_simp
  rw [hcancel] at hsin
  have afR : kappa ^ 2 * t ^ 2 ≤ kappa ^ 2 * t :=
    mul_le_mul_of_nonneg_left hsq (sq_nonneg kappa)
  dsimp only [D] at htD
  nlinarith [mul_nonneg aal ht.1, mul_nonneg (sq_nonneg kappa) ht.1]
theorem uOb
    {delta kappa alpha : ℝ} (hdelta : 0 < delta) (bov : delta < 1)
    (aaS : 0 < kappa) (aal : 0 ≤ alpha) :
    ∃ R : ℝ, 0 < R ∧ R < 1 / 10 ∧
      ∀ b : ℝ, 0 < b → b ≤ R → ∀ J J' J'' k : ℝ → ℝ,
        (∀ t ∈ Icc (0 : ℝ) b, Qg J (J' t) t) →
        Qm J' (Icc (0 : ℝ) b) →
        (∀ t ∈ Ioo (0 : ℝ) b, Qg J' (J'' t) t) →
        J 0 = 1 → -alpha ≤ J' 0 →
        (∀ t ∈ Ioo (0 : ℝ) b, J'' t + k t * J t = 0) →
        (∀ t ∈ Ioo (0 : ℝ) b, k t ≤ kappa ^ 2) →
        ∀ t ∈ Icc (0 : ℝ) b, 1 - delta ≤ J t := by
  obtain ⟨R, hR, a2H, oq⟩ :=
    uOl hdelta aaS aal
  refine ⟨R, hR, a2H, ?_⟩
  intro b hb hbR J J' J'' k hJ hJ' hJ'' hzero z5 hjac hk
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) := oq t ⟨ht.1, ht.2.trans hbR⟩
  have hcomp := uOk hb aaS hJ hJ' hJ'' hzero z5
    hjac hk (fun t ht => (sub_pos.mpr bov).trans_le (hm t ht))
  exact fun t ht => (hm t ht).trans (hcomp t ht)
end PoincareMT
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin 1)) M] [Qf (𝓡 1) ∞ M]
omit [T3Space M] in
theorem kF3 (g : RiemannianMetric 1 M)
    {γ : ℝ → M} (hγ : g.og γ univ) {p : M} (hp : γ 0 = p)
    {v : Qa ℝ (Fin 1)} (hv0 : v ≠ 0)
    (hv : Qg (fun t => extChartAt (𝓡 1) p (γ t)) v 0) (t : ℝ) :
    deriv (fun u => extChartAt (𝓡 1) (γ t) (γ u)) t ≠ 0 := by
  have oM : 0 < g.cV p v := Real.sqrt_pos.mpr (g.pos p v hv0)
  have hnorm := (jd5 g hγ
    (hγ.aQV (mem_univ t) (γ t) (mem_extChartAt_source _)).1).trans
    (g58 g hγ hp hv t)
  intro hz
  simp only [hz, cV, map_zero, Real.sqrt_zero] at hnorm
  exact oM.ne' hnorm.symm
omit [T3Space M] in
theorem spC (g : RiemannianMetric 1 M)
    {γ : ℝ → M} (hγ : g.og γ univ) {p : M} (hp : γ 0 = p)
    {v : Qa ℝ (Fin 1)} (hv0 : v ≠ 0)
    (hv : Qg (fun t => extChartAt (𝓡 1) p (γ t)) v 0) (t : ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t) := by
  let L : ℝ →L[ℝ] Qa ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t
  have hne : L 1 ≠ 0 := by
    intro hz
    have hn := g58 g hγ hp hv t
    change L 1 = 0 at hz
    change g.cV (γ t) (L 1) = g.cV p v at hn
    simp only [hz, cV, map_zero, Real.sqrt_zero] at hn
    exact (Real.sqrt_pos.mpr (g.pos p v hv0)).ne' hn.symm
  have hL (r : ℝ) : L r = r • L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul r (1 : ℝ)
  change Function.Bijective L
  constructor
  · intro a b hab
    have hz : (a - b) • L 1 = 0 := by rw [← hL, map_sub, hab, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hne)
  · intro w
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one
      (finrank_euclideanSpace_fin : Module.finrank ℝ (Qa ℝ (Fin 1)) = 1)
      hne w
    exact ⟨a, (hL a).trans ha⟩
theorem kF4 (g : RiemannianMetric 1 M)
    {γ : ℝ → M} (hγ : g.og γ univ) {p : M} (hp : γ 0 = p)
    {v : Qa ℝ (Fin 1)} (hv0 : v ≠ 0)
    (hv : Qg (fun t => extChartAt (𝓡 1) p (γ t)) v 0)
    {a b : ℝ} (hab : γ a = γ b) : Function.Periodic γ (b - a) := by
  have oM : 0 < g.cV p v := Real.sqrt_pos.mpr (g.pos p v hv0)
  have hnorm (t : ℝ) :
      g.cV (γ t) (deriv (fun u => extChartAt (𝓡 1) (γ t) (γ u)) t) =
        g.cV p v :=
    (jd5 g hγ
      (hγ.aQV (mem_univ t) (γ t) (mem_extChartAt_source _)).1).trans
      (g58 g hγ hp hv t)
  have hne := kF3 g hγ hp hv0 hv
  let va := deriv (fun t => extChartAt (𝓡 1) (γ a) (γ t)) a
  let vb := deriv (fun t => extChartAt (𝓡 1) (γ a) (γ t)) b
  have hva := (hγ.aQV (mem_univ a) (γ a) (mem_extChartAt_source _)).1
  have hvb := (hγ.aQV (mem_univ b) (γ a)
    (by rw [hab]; exact mem_extChartAt_source _)).1
  obtain ⟨c, hcv⟩ := exists_smul_eq_of_finrank_eq_one
    (finrank_euclideanSpace_fin : Module.finrank ℝ (Qa ℝ (Fin 1)) = 1)
    (hne a) vb
  have cxY : |c| = 1 := by
    have hna : g.cV (γ a) va = g.cV p v := hnorm a
    have hnb : g.cV (γ a) vb = g.cV p v := by
      change Real.sqrt (g.inner (γ a) vb vb) = _
      dsimp only [vb]
      rw [hab]
      exact hnorm b
    rw [← hcv] at hnb
    have hsmul : g.cV (γ a) (c • va) = |c| * g.cV (γ a) va := by
      simp only [cV, map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    rw [hsmul, hna] at hnb
    exact mul_right_cancel₀ oM.ne' (hnb.trans (one_mul _).symm)
  have hleft : g.og (fun t => γ (c * t + a)) univ :=
    fun t _ => hγ.bip c a t (mem_univ _)
  have hright : g.og (fun t => γ (t + b)) univ :=
    fun t _ => hγ.comp_add b t (mem_univ _)
  have cNY : Qg (fun t => extChartAt (𝓡 1) (γ a) (γ (c * t + a)))
      (c • va) 0 := by
    have hd : Qg (fun t => extChartAt (𝓡 1) (γ a) (γ t)) va (c * 0 + a) := by
      simpa only [mul_zero, zero_add] using hva
    simpa only [Function.comp_def, id_eq, mul_one] using!
      hd.scomp 0 (((hasDerivAt_id (0 : ℝ)).const_mul c).add_const a)
  have cqI : Qg (fun t => extChartAt (𝓡 1) (γ a) (γ (t + b))) vb 0 := by
    have hd : Qg (fun t => extChartAt (𝓡 1) (γ a) (γ t)) vb (0 + b) := by
      simpa only [zero_add] using hvb
    simpa only [Function.comp_def, id_eq, one_smul] using!
      hd.scomp 0 ((hasDerivAt_id (0 : ℝ)).add_const b)
  have hall (t : ℝ) : γ (c * t + a) = γ (t + b) :=
    (hleft.b4f hright
      (convex_univ : Convex ℝ (univ : Set ℝ)).isPreconnected (mem_univ 0) (γ a)
      (by simpa only [mul_zero, zero_add] using mem_extChartAt_source (I := 𝓡 1) (γ a))
      (by simpa only [mul_zero, zero_add] using hab)
      (cNY.deriv.trans (hcv.trans cqI.deriv.symm)) t (mem_univ t)).self_of_nhds
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp cxY with hc1 | hcm
  · intro t
    have hh := hall (t - a)
    rw [hc1, one_mul] at hh
    convert hh.symm using 1 <;> congr 1 <;> ring
  · exfalso
    let t := (a - b) / 2
    let s := (a + b) / 2
    have hts : c * t + a = s := by dsimp [t, s]; rw [hcm]; ring
    have hts' : t + b = s := by dsimp [t, s]; ring
    let w := deriv (fun u => extChartAt (𝓡 1) (γ s) (γ u)) s
    have hd := (hγ.aQV (mem_univ s) (γ s) (mem_extChartAt_source _)).1
    have hdL : Qg (fun u => extChartAt (𝓡 1) (γ s) (γ (c * u + a)))
        (c • w) t := by
      have hd' : Qg (fun u => extChartAt (𝓡 1) (γ s) (γ u)) w (c * t + a) := by
        simpa only [hts] using hd
      simpa only [Function.comp_def, id_eq, mul_one] using!
        hd'.scomp t (((hasDerivAt_id t).const_mul c).add_const a)
    have hdR : Qg (fun u => extChartAt (𝓡 1) (γ s) (γ (u + b))) w t := by
      have hd' : Qg (fun u => extChartAt (𝓡 1) (γ s) (γ u)) w (t + b) := by
        simpa only [hts'] using hd
      simpa only [Function.comp_def, id_eq, one_smul] using!
        hd'.scomp t ((hasDerivAt_id t).add_const b)
    have hzero : c • w = w := hdL.unique
      (hdR.congr_of_eventuallyEq (Eventually.of_forall (fun u => congrArg _ (hall u))))
    rw [hcm, neg_one_smul] at hzero
    have hzero' : w + w = 0 := by
      calc
        w + w = (-w) + w := by rw [hzero]
        _ = 0 := neg_add_cancel w
    have htwo : (2 : ℝ) • w = 0 := by simpa only [two_smul] using hzero'
    exact hne s ((smul_eq_zero.mp htwo).resolve_left (by norm_num))
theorem spD [CompactSpace M] [Qs M]
    (g : RiemannianMetric 1 M) (hc : mC g)
    {γ : ℝ → M} (hγ : g.og γ univ) {p : M} (hp : γ 0 = p)
    {v : Qa ℝ (Fin 1)} (hv0 : v ≠ 0)
    (hv : Qg (fun t => extChartAt (𝓡 1) p (γ t)) v 0) :
    ∃ T : ℝ, 0 < T ∧ Function.Periodic γ T := by
  have hsurj := g.jd6 hc hγ hp hv0 hv
  have kF5 : ¬ Function.Injective γ := by
    intro hi
    let e := Equiv.ofBijective γ ⟨hi, hsurj⟩
    have he : Ql 𝓘(ℝ, ℝ) (𝓡 1) ∞ e := jd7 hγ
    have hei := nL3 e he
      (kF3 g hγ hp hv0 hv)
    have hcompact := isCompact_univ.image hei.continuous
    rw [image_univ, range_eq_univ.mpr e.symm.surjective] at hcompact
    exact noncompact_univ ℝ hcompact
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp kF5
  have hper := kF4 g hγ hp hv0 hv hab
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr (Ne.symm hne)) with hneg | hpos
  · exact ⟨-(b - a), neg_pos.mpr hneg, hper.neg⟩
  · exact ⟨b - a, hpos, hper⟩
private def spE (γ : ℝ → M) : AddSubgroup ℝ where
  carrier := {T | Function.Periodic γ T}
  zero_mem' := Function.periodic_with_period_zero γ
  add_mem' := fun h₁ h₂ => h₁.add_period h₂
  neg_mem' := fun h => h.neg
theorem spF [CompactSpace M] [Qs M]
    (g : RiemannianMetric 1 M) (hc : mC g)
    {γ : ℝ → M} (hγ : g.og γ univ) {p : M} (hp : γ 0 = p)
    {v : Qa ℝ (Fin 1)} (hv0 : v ≠ 0)
    (hv : Qg (fun t => extChartAt (𝓡 1) p (γ t)) v 0) :
    ∃ T : ℝ, 0 < T ∧ Function.Periodic γ T ∧
      (∀ a b : ℝ, γ a = γ b ↔ a - b ∈ AddSubgroup.zmultiples T) ∧
      ∀ S : ℝ, 0 < S → Function.Periodic γ S → T ≤ S := by
  let P := spE γ
  have hmem (t : ℝ) : t ∈ P ↔ γ t = γ 0 := by
    constructor
    · exact Function.Periodic.eq
    · intro ht
      change Function.Periodic γ t
      simpa only [sub_zero] using kF4 g hγ hp hv0 hv ht.symm
  have hclosed : IsClosed (P : Set ℝ) := by
    convert isClosed_eq (jd7 hγ).continuous continuous_const using 1
    ext t
    exact hmem t
  have spG : ¬ Dense (P : Set ℝ) := by
    intro hd
    have htop : (P : Set ℝ) = univ := hclosed.closure_eq.symm.trans hd.closure_eq
    have heq : γ = fun _ => γ 0 := funext fun t => (hmem t).mp (by
      change t ∈ (P : Set ℝ)
      rw [htop]
      trivial)
    have hne := kF3 g hγ hp hv0 hv 0
    apply hne
    rw [heq]
    exact deriv_const _ _
  obtain ⟨a, ha⟩ := P.dense_or_cyclic.resolve_left spG
  rw [← AddSubgroup.zmultiples_eq_closure] at ha
  obtain ⟨S, hS, spH⟩ := spD g hc hγ hp hv0 hv
  have hane : a ≠ 0 := by
    intro hz
    have bRJ : S ∈ AddSubgroup.zmultiples a := ha ▸ spH
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp bRJ
    rw [hz, smul_zero] at hk
    exact hS.ne' hk.symm
  obtain ⟨T, hT, hPT⟩ : ∃ T : ℝ, 0 < T ∧ P = AddSubgroup.zmultiples T := by
    rcases lt_or_gt_of_ne hane with hneg | hpos
    · exact ⟨-a, neg_pos.mpr hneg, ha.trans AddSubgroup.zmultiples_neg.symm⟩
    · exact ⟨a, hpos, ha⟩
  have hper : Function.Periodic γ T := by
    show T ∈ P
    rw [hPT]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_smul ℤ T⟩
  refine ⟨T, hT, hper, ?_, ?_⟩
  · intro a b
    constructor
    · intro hab
      rw [← hPT]
      exact kF4 g hγ hp hv0 hv hab.symm
    · intro hab
      have p8 : Function.Periodic γ (a - b) := by rwa [← hPT] at hab
      simpa only [add_sub_cancel] using p8 b
  · intro S hS p8
    have bRJ : S ∈ AddSubgroup.zmultiples T := hPT ▸ p8
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp bRJ
    have hkpos : (0 : ℤ) < k := by
      by_contra h
      have spI : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt h
      have : k • T ≤ 0 := by simpa only [zsmul_eq_mul] using mul_nonpos_of_nonpos_of_nonneg spI hT.le
      linarith
    have djw : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
    rw [← hk, zsmul_eq_mul]
    nlinarith
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
noncomputable def bwu
    {n : ℕ} {C : d5.{0} n} {a b c d : ℝ}
    {F : ℕ → anZ n a b C} {H : ℕ → anZ n c d C}
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    (qG : G.f9.carrier) (qL : L.f9.carrier) (k : ℕ) :
    Qa ℝ (Fin n) → Qa ℝ (Fin n) :=
  fun y ↦ extChartAt (𝓡 n) qL
    (((L.embedding k).inverse
      (0, ((G.embedding k).toFun (0, (extChartAt (𝓡 n) qG).symm y)).2)).2)
theorem yD4
    {n : ℕ} {C : d5.{0} n} {a b c d : ℝ}
    {F : ℕ → anZ n a b C} {H : ℕ → anZ n c d C}
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    (qG : G.f9.carrier) (qL : L.f9.carrier) (k : ℕ)
    (aET : c < 0 ∧ 0 < d)
    (d7 : (F (G.subsequence k)).w9 0 = (H (L.subsequence k)).w9 0)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hUc : U ⊆ (extChartAt (𝓡 n) qG).target)
    (hrel : ∀ y ∈ U,
      let f := fun x ↦ ((L.embedding k).inverse
        (0, ((G.embedding k).toFun (0, x)).2)).2
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ f ((extChartAt (𝓡 n) qG).symm y) ∧
      f ((extChartAt (𝓡 n) qG).symm y) ∈ L.exhaustion k ∧
      f ((extChartAt (𝓡 n) qG).symm y) ∈ (extChartAt (𝓡 n) qL).source ∧
      ((L.embedding k).toFun (0, f ((extChartAt (𝓡 n) qG).symm y))).2 =
        ((G.embedding k).toFun (0, (extChartAt (𝓡 n) qG).symm y)).2) :
    ContDiffOn ℝ ∞ (G.bwu L qG qL k) U ∧
      ∀ y ∈ U, ∀ v w,
        L.bX5 qL k 0 (G.bwu L qG qL k y)
          (fderiv ℝ (G.bwu L qG qL k) y v)
          (fderiv ℝ (G.bwu L qG qL k) y w) =
        G.bX5 qG k 0 y v w := by
  let f := fun x ↦ ((L.embedding k).inverse
    (0, ((G.embedding k).toFun (0, x)).2)).2
  let cg := extChartAt (𝓡 n) qG
  let cl := extChartAt (𝓡 n) qL
  have hsmooth (y) (hy : y ∈ U) :
      ContDiffAt ℝ ∞ (G.bwu L qG qL k) y := by
    have hc := (contMDiffOn_extChartAt_symm (n := ∞) qG).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) qG).mem_nhds (hUc hy))
    have hl := (contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := qL)).contMDiffAt
      (by simpa only [extChartAt_source] using
        (isOpen_extChartAt_source (I := 𝓡 n) qL).mem_nhds (hrel y hy).2.2.1)
    exact contMDiffAt_iff_contDiffAt.mp (hl.comp y ((hrel y hy).1.comp y hc))
  refine ⟨fun y hy ↦ (hsmooth y hy).contDiffWithinAt, ?_⟩
  intro y hy v w
  let p := fun z ↦ ((G.embedding k).toFun (0, cg.symm z)).2
  let q := fun z ↦ ((L.embedding k).toFun (0, cl.symm z)).2
  have lC : cl.symm (G.bwu L qG qL k y) = f (cg.symm y) :=
    cl.left_inv (hrel y hy).2.2.1
  have hq : MDifferentiableAt (𝓡 n) (𝓡 n) q
      (G.bwu L qG qL k y) := by
    have hc := (contMDiffOn_extChartAt_symm (n := ∞) qL).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) qL).mem_nhds
        (cl.map_source (hrel y hy).2.2.1))
    have he := (L.embedding k).aVQ (L.ae9 k) aET
      (hrel y hy).2.1
    change ContMDiffAt (𝓡 n) (𝓡 n) ∞
      (fun x ↦ ((L.embedding k).toFun (0, x)).2) (f (cg.symm y)) at he
    rw [← lC] at he
    exact (he.comp _ hc).mdifferentiableAt (by simp)
  have heq : q ∘ G.bwu L qG qL k =ᶠ[𝓝 y] p := by
    filter_upwards [hU.mem_nhds hy] with z hz
    change ((L.embedding k).toFun (0, cl.symm (cl (f (cg.symm z))))).2 = _
    rw [cl.left_inv (hrel z hz).2.2.1]
    exact (hrel z hz).2.2.2
  have hid := ((H (L.subsequence k)).w9 0).c7r
    hq ((hsmooth y hy).differentiableAt (by simp)) heq v w
  change ((H (L.subsequence k)).w9 0).c7 q
      (G.bwu L qG qL k y)
      (fderiv ℝ (G.bwu L qG qL k) y v)
      (fderiv ℝ (G.bwu L qG qL k) y w) =
    ((F (G.subsequence k)).w9 0).c7 p y v w
  rw [d7]
  exact hid
end PoincareMT.adL
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem yEj
    {n : ℕ} (C : d5.{0} n) {a b c d : ℝ}
    (F : ℕ → anZ n a b C) (H : ℕ → anZ n c d C)
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    (k : ℕ) {t : ℝ} (ht : t ∈ Ioo c d)
    (d7 : (F (G.subsequence k)).w9 t = (H (L.subsequence k)).w9 t)
    {U : Set G.f9.carrier} (hU : IsOpen U)
    (f : G.f9.carrier → L.f9.carrier)
    (hf : ∀ x ∈ U, Qk (𝓡 n) (𝓡 n) ∞ f x)
    (hfU : MapsTo f U (L.exhaustion k))
    (heq : ∀ x ∈ U,
      ((L.embedding k).toFun (t, f x)).2 = ((G.embedding k).toFun (t, x)).2)
    (x : G.f9.carrier) (hx : x ∈ U) (v w : G.f9.tangent x) :
    aL1 L.m4 (H (L.subsequence k)) (L.embedding k) t (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) =
        aL1 G.m4 (F (G.subsequence k)) (G.embedding k) t x v w := by
  let p := fun y ↦ ((L.embedding k).toFun (t, y)).2
  let q := fun y ↦ ((G.embedding k).toFun (t, y)).2
  have hlocal : p ∘ f =ᶠ[𝓝 x] q := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact heq y hy
  have hderiv := mfderiv_comp x
    (((L.embedding k).aVQ (L.ae9 k) ht
      (hfU hx)).mdifferentiableAt (by simp))
    ((hf x hx).mdifferentiableAt (by simp))
  have hchain : (mfderiv (𝓡 n) (𝓡 n) p (f x)).comp
      (mfderiv (𝓡 n) (𝓡 n) f x) = mfderiv (𝓡 n) (𝓡 n) q x :=
    hderiv.symm.trans hlocal.mfderiv_eq
  have hv := congrArg (fun A ↦ A v) hchain
  have hw := congrArg (fun A ↦ A w) hchain
  change ((H (L.subsequence k)).w9 t).inner (p (f x))
      (mfderiv (𝓡 n) (𝓡 n) p (f x) (mfderiv (𝓡 n) (𝓡 n) f x v))
      (mfderiv (𝓡 n) (𝓡 n) p (f x) (mfderiv (𝓡 n) (𝓡 n) f x w)) =
    ((F (G.subsequence k)).w9 t).inner (q x)
      (mfderiv (𝓡 n) (𝓡 n) q x v) (mfderiv (𝓡 n) (𝓡 n) q x w)
  simp only [ContinuousLinearMap.comp_apply] at hv hw
  rw [hv, hw, show p (f x) = q x from heq x hx, d7]
theorem yEk
    {n : ℕ} (C : d5.{0} n) {a b c d : ℝ}
    (F : ℕ → anZ n a b C) (H : ℕ → anZ n c d C)
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    (aBC : a < 0 ∧ 0 < b) (aET : c < 0 ∧ 0 < d)
    (azO : G.f9.aio (G.m4.w9 0))
    (aHw : L.f9.aio (L.m4.w9 0))
    (hsource : ∀ k r, (F (G.subsequence k)).awj 0 r =
      (H (L.subsequence k)).awj 0 r)
    (d7 : ∀ k,
      (F (G.subsequence k)).w9 0 = (H (L.subsequence k)).w9 0)
    {r D : ℝ} (hr : 0 < r) (hD : 1 < D) :
    ∀ᶠ k in atTop,
      let f := fun x ↦ ((L.embedding k).inverse
        (0, ((G.embedding k).toFun (0, x)).2)).2
      ∀ x ∈ G.m4.awj 0 r, ∀ v : G.f9.tangent x,
        L.f9.bJH (L.m4.w9 0) (f x)
            (mfderiv (𝓡 n) (𝓡 n) f x v) ≤
          D ^ 2 * G.f9.bJH (G.m4.w9 0) x v ∧
        G.f9.bJH (G.m4.w9 0) x v ≤
          D ^ 2 * L.f9.bJH (L.m4.w9 0) (f x)
            (mfderiv (𝓡 n) (𝓡 n) f x v) := by
  have hGK : IsCompact (closure (G.m4.awj 0 r)) :=
    (G.m4.w9 0).aLd azO
      G.m4.base r
  have hLK : IsCompact (closure (L.m4.awj 0 (4 * r))) :=
    (L.m4.w9 0).aLd aHw
      L.m4.base (4 * r)
  have hU : IsOpen (G.m4.awj 0 r) := by
    let := G.f9.bck (G.m4.w9 0)
    change IsOpen {x | edist G.m4.base x < ENNReal.ofReal r}
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  obtain ⟨j, hj⟩ := L.aoZ hLK
  filter_upwards [eyI C F H G L aBC aET
      azO aHw hsource hr,
    G.dF3 hGK aBC hD,
    L.dF3 hLK aET hD,
    eventually_ge_atTop j] with k hk hG hL hjk
  let f := fun x ↦ ((L.embedding k).inverse
    (0, ((G.embedding k).toFun (0, x)).2)).2
  have hfE : MapsTo f (G.m4.awj 0 r) (L.exhaustion k) :=
    fun x hx ↦ L.auQ hjk (hj (subset_closure (hk.1 hx)))
  dsimp only
  intro x hx v
  have hid := yEj C F H G L k aET (d7 k)
    hU f hk.2.1 hfE hk.2.2 x hx v v
  have hG' := hG x (subset_closure hx) v
  have hL' := hL (f x) (subset_closure (hk.1 hx)) (mfderiv (𝓡 n) (𝓡 n) f x v)
  rw [hid] at hL'
  have hDp : 0 ≤ D := (zero_lt_one.trans hD).le
  constructor
  · calc
      _ ≤ D * Real.sqrt (aL1 G.m4 (F (G.subsequence k))
          (G.embedding k) 0 x v v) := hL'.2
      _ ≤ D * (D * G.f9.bJH (G.m4.w9 0) x v) :=
        mul_le_mul_of_nonneg_left hG'.1 hDp
      _ = _ := by ring
  · calc
      _ ≤ D * Real.sqrt (aL1 G.m4 (F (G.subsequence k))
          (G.embedding k) 0 x v v) := hG'.2
      _ ≤ D * (D * L.f9.bJH (L.m4.w9 0) (f x)
          (mfderiv (𝓡 n) (𝓡 n) f x v)) := mul_le_mul_of_nonneg_left hL'.1 hDp
      _ = _ := by ring
end PoincareMT.adL
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.afq
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
  {K : oz n M}
theorem mcy (S : afq K)
    (P : agf K) (j : ℕ) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      ∀ t₀ ∈ Icc (ccg j) (bUl j),
      ∀ t ∈ Icc (ccg j) (bUl j),
      ∀ x ∈ ((S.rescaling k).flow.metric t₀).ball (S.base k) A,
        ((S.rescaling k).flow.connection t).iQ x ≤ C := by
  intro A _
  obtain ⟨C, hC, hbound⟩ := S.yzX P
    (bUl j) A (by linarith [gKZ j]) (jZP j)
  refine ⟨C, hC.le, Filter.Eventually.of_forall fun k t₀ ht₀ t ht x hx ↦ ?_⟩
  exact (le_abs_self _).trans (hbound k t₀ ht₀.2 t ht.2 x hx)
theorem yzY (S : afq K)
    (P : agf K) (j : ℕ) :
    Nonempty (b17
      (S.gK0 j (S.mcy P j))) := by
  exact S.yzZ P j (S.mcy P j)
end PoincareMT.afq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
  {K : oz n M} {S : afq K}
noncomputable def bUo (G : ahf S) (k : ℕ)
    (x : G.limit.carrier.carrier) : M := ((G.embedding k).toFun (-1, x)).2
noncomputable def aA5 (G : ahf S)
    (k : ℕ) (x : G.limit.carrier.carrier) (τ : ℝ) : ℝ :=
  aat K.flow 0 S.reference (G.bUo k x) (S.scale (G.subsequence k) * τ)
theorem p4H (G : ahf S) (k : ℕ) :
    G.bUo k G.limit.base = S.base (G.subsequence k) :=
  congrArg Prod.snd (G.ay7 k)
theorem fpn (G : ahf S) (k : ℕ)
    {t : ℝ} (ht : t ∈ a9r k) {x : G.limit.carrier.carrier}
    (hx : x ∈ G.exhaustion k) : G.bUo k x = ((G.embedding k).toFun (t, x)).2 :=
  G.wA_time_independent k (-1) t x (G.fpk k) ht hx
noncomputable def aBJ (G : ahf S)
    (k : ℕ) (q : G.limit.carrier.carrier) :
    Qt (Qa ℝ (Fin n)) M := by
  classical
  exact if h : a9r k ∈ 𝓝 (-1 : ℝ) then
    (chartAt (Qa ℝ (Fin n)) q).symm.trans
      ((G.embedding k).baT (G.ae9 k) h)
    else (chartAt (Qa ℝ (Fin n)) S.reference).symm
theorem eWH (G : ahf S)
    (k : ℕ) (q : G.limit.carrier.carrier)
    (hk : a9r k ∈ 𝓝 (-1 : ℝ)) (x : Qa ℝ (Fin n)) :
    G.aBJ k q x =
      G.bUo k ((chartAt (Qa ℝ (Fin n)) q).symm x) := by
  simp only [aBJ, dif_pos hk]
  rfl
theorem drm (G : ahf S)
    (k : ℕ) (q : G.limit.carrier.carrier) :
    Qe (𝓡 n) (𝓡 n) ∞ (G.aBJ k q)
        (G.aBJ k q).source ∧
      Qe (𝓡 n) (𝓡 n) ∞ (G.aBJ k q).symm
        (G.aBJ k q).target := by
  classical
  by_cases hk : a9r k ∈ 𝓝 (-1 : ℝ)
  · have hf : Qe (𝓡 n) (𝓡 n) ∞
        ((G.embedding k).baT (G.ae9 k) hk)
        ((G.embedding k).baT (G.ae9 k) hk).source :=
      fun x hx => ((G.embedding k).dF2
        (G.ae9 k) hk hx).contMDiffWithinAt
    have hi : Qe (𝓡 n) (𝓡 n) ∞
        ((G.embedding k).baT (G.ae9 k) hk).symm
        ((G.embedding k).baT (G.ae9 k) hk).target := by
      rintro _ ⟨x, hx, rfl⟩
      exact ((G.embedding k).cBx (G.ae9 k) hk hx).contMDiffWithinAt
    simp only [aBJ, dif_pos hk]
    exact ⟨hf.comp (contMDiffOn_chart_symm.mono inter_subset_left) inter_subset_right,
      contMDiffOn_chart.comp (hi.mono inter_subset_left) inter_subset_right⟩
  · simp only [aBJ, dif_neg hk]
    exact ⟨contMDiffOn_chart_symm, contMDiffOn_chart⟩
theorem eWG (G : ahf S)
    (q : G.limit.carrier.carrier) {A : Set (Qa ℝ (Fin n))}
    (hA : Qo A) (lC : A ⊆ (chartAt (Qa ℝ (Fin n)) q).target) :
    ∀ᶠ k in atTop, A ⊆ (G.aBJ k q).source := by
  have hc : Qo ((chartAt (Qa ℝ (Fin n)) q).symm '' A) :=
    hA.image_of_continuousOn ((chartAt (Qa ℝ (Fin n)) q).symm.continuousOn.mono lC)
  obtain ⟨j, hj⟩ := G.aoZ hc
  filter_upwards [bq5 (by norm_num : (-1 : ℝ) < 0),
    eventually_ge_atTop j] with k hk hjk x hx
  simp only [aBJ, dif_pos hk]
  exact ⟨lC hx, G.auQ hjk (hj (mem_image_of_mem _ hx))⟩
theorem yCz (G : ahf S)
    (k : ℕ) (q : G.limit.carrier.carrier)
    (hk : a9r k ∈ 𝓝 (-1 : ℝ))
    {t : ℝ} (ht : a9r k ∈ 𝓝 t)
    {x : Qa ℝ (Fin n)} (hx : x ∈ (G.aBJ k q).source)
    (v : Qa ℝ (Fin n)) :
    ((S.rescaling (G.subsequence k)).flow.metric t).cV (G.aBJ k q x)
        (mfderiv (𝓡 n) (𝓡 n) (G.aBJ k q) x v) =
      Real.sqrt (dFS (G.embedding k) t
        ((chartAt (Qa ℝ (Fin n)) q).symm x)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) q).symm x v)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) q).symm x v)) := by
  let c := (chartAt (Qa ℝ (Fin n)) q).symm
  let ψ : G.limit.carrier.carrier → M := fun y => ((G.embedding k).toFun (t, y)).2
  have hx' : x ∈ c.source ∧ c x ∈ G.exhaustion k := by
    rw [aBJ, dif_pos hk] at hx
    exact hx
  have heq : (G.aBJ k q : _ → _) =ᶠ[𝓝 x] ψ ∘ c := by
    filter_upwards [(G.aBJ k q).open_source.mem_nhds hx] with y hy
    have hy' : y ∈ c.source ∧ c y ∈ G.exhaustion k := by
      rw [aBJ, dif_pos hk] at hy
      exact hy
    rw [G.eWH k q hk]
    exact G.fpn k (mem_of_mem_nhds ht) hy'.2
  have hc : Qk (𝓡 n) (𝓡 n) ∞ c x :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_source.mem_nhds hx'.1)
  have hψ : Qk (𝓡 n) (𝓡 n) ∞ ψ (c x) :=
    (G.embedding k).dF2 (G.ae9 k) ht hx'.2
  rw [RiemannianMetric.cV, heq.eq_of_nhds, heq.mfderiv_eq,
    mfderiv_comp x (hψ.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))]
  rfl
end PoincareMT.ahf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory VectorField
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
namespace agf
variable {K : oz n M}
theorem yAH
    (P : agf K) (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : Qt (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source) :
    LocallyLipschitzOn e.source (fun x ↦ aat K.flow 0 p (e x) τ) := by
  intro x hx
  obtain ⟨U, hU, haU, hUt, C, hCL⟩ := P.p3X p hτ (e x)
  let c := chartAt (Qa ℝ (Fin n)) (e x)
  have cd9 := he.contMDiffAt (e.open_source.mem_nhds hx)
  have bsL : Qk (𝓡 n) (𝓡 n) ∞ c (e x) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (mem_chart_source _ _))
  have hce : ContDiffAt ℝ ∞ (c ∘ e) x := (bsL.comp x cd9).contDiffAt
  obtain ⟨L, W, hW, hWL⟩ := (hce.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).exists_lipschitzOnWith
  let T := W ∩ (c ∘ e) ⁻¹' U ∩ e ⁻¹' c.source
  have hT : T ∈ 𝓝 x := inter_mem
    (inter_mem hW (hce.continuousAt.preimage_mem_nhds (hU.mem_nhds haU)))
    (cd9.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds (mem_chart_source _ _)))
  refine ⟨C * L, T, mem_nhdsWithin_of_mem_nhds hT, ?_⟩
  intro y hy z hz
  have h := (hCL.comp (hWL.mono (fun _ hw ↦ hw.1.1)) (fun _ hw ↦ hw.1.2)) hy hz
  change edist (aat K.flow 0 p (c.symm (c (e y))) τ)
    (aat K.flow 0 p (c.symm (c (e z))) τ) ≤ _ at h
  simpa only [Function.comp_apply, c.left_inv hy.2, c.left_inv hz.2] using h
theorem p3Z
    (P : agf K) (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : Qt (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    {A : Set (Qa ℝ (Fin n))} (hA : Qo A) (hAs : A ⊆ e.source) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun x ↦ aat K.flow 0 p (e x) τ) A :=
  ((P.yAH p hτ e he).mono hAs).exists_lipschitzOnWith_of_compact hA
end agf
namespace aO
omit [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M] in
theorem p32
    {g : RiemannianMetric n M} (D : aO g)
    (e : Qt (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {φ : M → ℝ} (hφ : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) :
    mpullback (𝓡 n) (𝓡 n) e (D.gradient φ) x =
      (g.c7 e x).inverse (fderiv ℝ (φ ∘ e) x) := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hi : (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible := ⟨hD.mfderiv hx, rfl⟩
  symm
  apply (g.aVi (hD.mfderiv_injective hx)).inverse_apply_eq.mpr
  ext v
  have hh := congrArg (fun A ↦ A v) (mvfderiv_comp x
    ((hφ (e x)).mdifferentiableAt (by simp)) (hD.mdifferentiableAt hx))
  simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace,
    ContinuousLinearMap.comp_apply] at hh
  change fderiv ℝ (φ ∘ e) x v = g.inner (e x)
    (mfderiv (𝓡 n) (𝓡 n) e x (mpullback (𝓡 n) (𝓡 n) e (D.gradient φ) x))
      (mfderiv (𝓡 n) (𝓡 n) e x v)
  simp only [mpullback, hi.self_apply_inverse, D.aha]
  convert! hh using 1
omit [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M] in
theorem p33
    (g : RiemannianMetric n M)
    {e : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (he : Function.Injective (mfderiv (𝓡 n) (𝓡 n) e x))
    (a b : Qa ℝ (Fin n) →L[ℝ] ℝ) :
    a ((g.c7 e x).inverse b) =
      b ((g.c7 e x).inverse a) := by
  have hi := g.aVi he
  have h := g.symm (e x)
    (mfderiv (𝓡 n) (𝓡 n) e x ((g.c7 e x).inverse a))
    (mfderiv (𝓡 n) (𝓡 n) e x ((g.c7 e x).inverse b))
  change g.c7 e x ((g.c7 e x).inverse a)
    ((g.c7 e x).inverse b) =
    g.c7 e x ((g.c7 e x).inverse b)
      ((g.c7 e x).inverse a) at h
  simpa only [hi.self_apply_inverse] using h
end aO
namespace agf
open aO.Dirichlet
private theorem joe
    (L : Qa ℝ (Fin n) →L[ℝ] ℝ) (v : Qa ℝ (Fin n)) :
    L v = ∑ i, L (EuclideanSpace.basisFun (Fin n) ℝ i) * v i := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr v)
  simpa only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    mul_comm] using h.symm
theorem yAI
    {K : oz n M} (P : agf K)
    (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    (hOc : IsCompact (closure O)) (hOs : closure O ⊆ e.source)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O) (hφ0 : ∀ x, 0 ≤ φ x) :
    let g := K.flow.metric (0 - τ)
    let l := fun x ↦ aat K.flow 0 p (e x) τ
    IntegrableOn (fun x ↦ g.zR e x *
      fderiv ℝ φ x ((g.c7 e x).inverse (fderiv ℝ l x))) O ∧
    -(∫ x in O, g.zR e x *
      fderiv ℝ φ x ((g.c7 e x).inverse (fderiv ℝ l x))) ≤
      ∫ x in O, ((l x + (n : ℝ) / 2) / τ) * g.zR e x * φ x := by
  classical
  let g := K.flow.metric (0 - τ)
  let D := K.flow.connection (0 - τ)
  let l := fun x ↦ aat K.flow 0 p (e x) τ
  let ψ := c7D e φ
  have bE5 : O ⊆ e.source := subset_closure.trans hOs
  have hφs : tsupport φ ⊆ e.source := hφO.trans bE5
  have hψ := g8F e hei hφ hφc hφs
  have hψc := jha e hφc hφs
  have hψs : tsupport ψ ⊆ e.target := by
    rintro y hy
    obtain ⟨x, hx, rfl⟩ := dj8 e hφc hφs hy
    exact e.map_source (hφs hx)
  have hψφ {x} (hx : x ∈ e.source) : (ψ ∘ e) =ᶠ[𝓝 x] φ := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact gms e φ hy
  let V : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦
    g.zR e x * WithLp.ofLp (mpullback (𝓡 n) (𝓡 n) e (D.gradient ψ) x) i
  let W : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i ↦ e.source.indicator (V i)
  have hM7 (i) (x) (hx : x ∈ e.source) : W i =ᶠ[𝓝 x] V i := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  have hWs (i : Fin n) : tsupport (W i) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_cases hxs : x ∈ e.source
    · by_contra hxφ
      have hxψ : e x ∉ tsupport ψ := by
        intro h
        obtain ⟨y, hy, hyx⟩ := dj8 e hφc hφs h
        exact hxφ ((e.injOn (hφs hy) hxs hyx) ▸ hy)
      exact hx (by simp [W, indicator_of_mem hxs, V, mpullback,
        D.bVB hxψ])
    · exact False.elim (hx (indicator_of_notMem hxs _))
  have hW (i : Fin n) : ContDiff ℝ ∞ (W i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ e.source
    · exact (D.nSH e he hei hx (hψ (e x)) i).congr_of_eventuallyEq
        (hM7 i x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun ht ↦ hx (hφs (hWs i ht))))
  have hWc (i : Fin n) : HasCompactSupport (W i) :=
    hφc.isCompact.of_isClosed_subset (isClosed_tsupport _) (hWs i)
  obtain ⟨C, zO⟩ := P.p3Z p hτ e he hOc hOs
  have hp := Poincare.Analysis.crZ.kVt
    volume hO (zO.mono subset_closure) (EuclideanSpace.basisFun (Fin n) ℝ) W hW hWc
    (fun i ↦ (hWs i).trans hφO)
  let H := fun x ↦ ∑ i, fderiv ℝ l x (EuclideanSpace.basisFun (Fin n) ℝ i) * W i x
  let Q := fun x ↦ g.zR e x *
    fderiv ℝ φ x ((g.c7 e x).inverse (fderiv ℝ l x))
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hHQ : H = O.indicator Q := by
    funext x
    by_cases hx : x ∈ O
    · rw [indicator_of_mem hx]
      calc
        H x = fderiv ℝ l x (mpullback (𝓡 n) (𝓡 n) e (D.gradient ψ) x) *
            g.zR e x := by
          rw [joe, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          simp only [W, indicator_of_mem (bE5 hx), V]
          ring
        _ = Q x := by
          rw [D.p32 e he hei hψ (bE5 hx),
            (hψφ (bE5 hx)).fderiv_eq,
            aO.p33 g (hD.mfderiv_injective (bE5 hx))]
          ring
    · rw [indicator_of_notMem hx]
      apply Finset.sum_eq_zero
      intro i _
      rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (hφO (hWs i ht))), mul_zero]
  have hleft : (∫ x, l x * ∑ i, fderiv ℝ (W i) x (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      ∫ q, aat K.flow 0 p q τ * D.laplacian ψ q ∂g.e6 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.source) (fun x hx ↦ ?_)]
    · calc
        _ = ∫ x in e.source, (l x * D.laplacian ψ (e x)) * g.zR e x := by
          apply setIntegral_congr_fun e.open_source.measurableSet
          intro x hx
          have heq (i : Fin n) : fderiv ℝ (W i) x = fderiv ℝ (V i) x :=
            (hM7 i x hx).fderiv_eq
          simp_rw [heq]
          rw [← D.e9Q e he hei hx (hψ (e x))]
          ring
        _ = ∫ q in e.target, aat K.flow 0 p q τ * D.laplacian ψ q ∂g.e6 :=
          (g.dki e he hei
            ((P.cvt p τ hτ).mul (D.bir hψ)).continuousOn).symm
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq ↦ by
          rw [D.dML (fun ht ↦ hq (hψs ht)), mul_zero])
    · have hz (i) : fderiv ℝ (W i) x = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht ↦ hx (hφs (hWs i (tsupport_fderiv_subset ℝ ht))))
      simp [hz]
  have hright : (∫ q, ψ q * ((aat K.flow 0 p q τ + (n : ℝ) / 2) / τ) ∂g.e6) =
      ∫ x in O, ((l x + (n : ℝ) / 2) / τ) * g.zR e x * φ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target)
      (fun q hq ↦ by rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hq (hψs ht)), zero_mul])]
    have hcont : Continuous (fun q ↦ ψ q * ((aat K.flow 0 p q τ + (n : ℝ) / 2) / τ)) :=
      hψ.continuous.mul (((P.cvt p τ hτ).add continuous_const).div_const τ)
    rw [g.dki e he hei hcont.continuousOn]
    calc
      _ = ∫ x in e.source, ((l x + (n : ℝ) / 2) / τ) * g.zR e x * φ x := by
        apply setIntegral_congr_fun e.open_source.measurableSet
        intro x hx
        dsimp only [ψ]
        rw [gms e φ hx]
        ring
      _ = _ := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_source.measurableSet bE5
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hx.2 (hφO ht)), mul_zero]
  have hw := P.yAq p hτ hψ hψc (fun q ↦ by
    dsimp [ψ, c7D]
    by_cases hq : q ∈ e.target
    · simpa [indicator_of_mem hq] using hφ0 (e.symm q)
    · simp [indicator_of_notMem hq])
  simp_rw [auP] at hw
  rw [← hleft, hp.2.2, hright] at hw
  change -(∫ x, H x) ≤ _ at hw
  rw [hHQ, integral_indicator hO.measurableSet] at hw
  have hHi : Integrable H := hp.1
  rw [hHQ] at hHi
  exact ⟨(integrable_indicator_iff hO.measurableSet).mp hHi, hw⟩
theorem mcM
    {K : oz n M} (P : agf K)
    (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    (hOc : IsCompact (closure O)) (hOs : closure O ⊆ e.source)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O) (hφ0 : ∀ x, 0 ≤ φ x) :
    let g := K.flow.metric (0 - τ)
    let l := fun x ↦ aat K.flow 0 p (e x) τ
    (∫ x in O, ∑ i : Fin n,
      (-g.zR e x *
        WithLp.ofLp ((g.c7 e x).inverse (fderiv ℝ l x)) i) *
          fderiv ℝ φ x (EuclideanSpace.single i 1)) ≤
      ∫ x in O, ((l x + (n : ℝ) / 2) / τ) * g.zR e x * φ x := by
  have h := (P.yAI p hτ e he hei hO hOc hOs
    hφ hφc hφO hφ0).2
  dsimp only at h ⊢
  rw [← integral_neg] at h
  convert h using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ by
    dsimp only
    conv_rhs => rw [joe]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [EuclideanSpace.basisFun_apply]
    ring
end agf
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.agf
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
  {K : oz n M}
theorem yAy
    (P : agf K) (p : M) {τ : ℝ} (hτ : 0 < τ)
    {φ : M → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : HasCompactSupport φ) (hφ0 : ∀ q, 0 ≤ φ q) :
    let μ := m7 (K.flow.metric (0 - τ))
    let B := fun q => φ q * (-aTL K.flow 0
      (fun z => aat K.flow 0 p z.1 z.2) τ q +
      (K.flow.connection (0 - τ)).aF q +
      (aat K.flow 0 p q τ - (n : ℝ)) / τ)
    let D := fun q => mvfderiv (𝓡 n) (fun x => aat K.flow 0 p x τ) q
      ((K.flow.connection (0 - τ)).gradient φ q)
    Integrable B μ ∧ Integrable D μ ∧ (∫ q, B q ∂μ) - 2 * (∫ q, D q ∂μ) ≤ 0 := by
  dsimp only
  let μ := m7 (K.flow.metric (0 - τ))
  let A := fun q => aat K.flow 0 p q τ *
    (K.flow.connection (0 - τ)).laplacian φ q
  let B := fun q => φ q * (-aTL K.flow 0
    (fun z => aat K.flow 0 p z.1 z.2) τ q +
    (K.flow.connection (0 - τ)).aF q +
    (aat K.flow 0 p q τ - (n : ℝ)) / τ)
  let D := fun q => mvfderiv (𝓡 n) (fun x => aat K.flow 0 p x τ) q
    ((K.flow.connection (0 - τ)).gradient φ q)
  obtain ⟨X⟩ := (K.flow.metric 0).fbY
  let : SigmaCompactSpace M :=
    SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨X, X.isCompact, X.iUnion_eq⟩
  have alh := (K.flow.connection (0 - τ)).kVs
    (P.cvt p τ hτ)
    (P.p3X p hτ) hφ hφc
  have hA : Integrable A μ := by
    rw [show μ = (K.flow.metric (0 - τ)).e6 from
      auP _]
    exact (K.flow.connection (0 - τ)).glM
      (P.cvt p τ hτ) hφ hφc
  obtain ⟨V⟩ := P.cAZ (τ + 1) (by linarith)
  have hw := V.mcK p τ hτ (by linarith) φ hφ hφc hφ0
  have hB : Integrable B μ := by
    convert hw.2.1.sub (hA.const_mul 2) using 1
    funext q
    dsimp only [B, A, dVD, Pi.sub_apply]
    ring
  have hD : Integrable D μ := by
    simpa only [μ, D, auP] using alh.1
  refine ⟨hB, hD, ?_⟩
  have heq : dVD K.flow 0 p τ φ =
      fun q => B q + 2 * A q := by
    funext q
    dsimp only [B, A, dVD]
    ring
  have hi := hw.2.2.2
  rw [heq, integral_add hB (hA.const_mul 2), integral_const_mul] at hi
  have hAD : (∫ q, A q ∂μ) = -(∫ q, D q ∂μ) := by
    simpa only [A, D, μ, auP] using alh.2
  rw [hAD] at hi
  change (∫ q, B q ∂μ) - 2 * (∫ q, D q ∂μ) ≤ 0
  linarith
end PoincareMT.agf
end
section
open Set
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
theorem p6r
    (g : RiemannianMetric 3 M) {u : M → ℝ}
    (hu : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    {A B V : Set M} (hA : Qo A) (hV : IsOpen V) (hAV : A ⊆ V)
    {Q : M → M} (hQ : Qe (𝓡 3) (𝓡 3) ∞ Q V)
    (hbij : BijOn Q A B) {x : M} (hx : x ∈ A)
    {P : aZ → M} (hP : Ql (𝓡 2) (𝓡 3) ∞ P)
    (himage : range P = connectedComponentIn A x)
    {c : ℝ} (oW : ∀ q, u (P q) = c)
    {L C : ℝ} (hL : 0 < L) (hC : 0 < C)
    (aeF : ∀ z ∈ A, ∀ v : Qc (𝓡 3) z,
      mvfderiv (𝓡 3) u z v = 0 →
      g.cV (Q z) (mfderiv (𝓡 3) (𝓡 3) Q z v) ≤ L * g.cV z v)
    (u7 : ∀ q, ∀ v : Qc (𝓡 2) q,
      g.cV (P q) (mfderiv (𝓡 2) (𝓡 3) P q v) ≤
        C * (ady 2).cV q v)
    {y z : M} (hy : y ∈ connectedComponentIn B (Q x))
    (hz : z ∈ connectedComponentIn B (Q x)) :
    g.edist y z ≤ ENNReal.ofReal (L * C * Real.pi) := by
  have hPA (q : aZ) : P q ∈ A :=
    connectedComponentIn_subset A x (himage ▸ mem_range_self q)
  have aqt := bcx.yHS
    hA (hQ.continuousOn.mono hAV) hbij hx
  rw [← aqt] at hy hz
  rcases hy with ⟨y₀, hy₀, rfl⟩
  rcases hz with ⟨z₀, hz₀, rfl⟩
  rw [← himage] at hy₀ hz₀
  rcases hy₀ with ⟨q, rfl⟩
  rcases hz₀ with ⟨r, rfl⟩
  exact g.yHT hu hP oW hV hQ
    (fun q => hAV (hPA q)) hL hC (fun q => aeF (P q) (hPA q)) u7 q r
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open Poincare.Geometry.Riemannian.akh
open scoped Topology Manifold ContDiff Bundle BigOperators
namespace PoincareMT.cvx
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
def bym (f : e8 → M) (q : aZ)
    (y : n6) : M :=
  f ((chartAt (Qa ℝ (Fin 2)) q).symm y.1, y.2)
def bmK (g : RiemannianMetric 3 M)
    (f : e8 → M) (Q : ℝ) (q : aZ)
    (y : n6) :
    n6 →L[ℝ] n6 →L[ℝ] ℝ :=
  Q • g.aiY (bym f q) y
omit [Qf (𝓡 3) ∞ M] in
theorem dBM
    {f : e8 → M} {ε : ℝ}
    (hf : Qe ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (q : aZ) {y : n6}
    (hy : y.2 ∈ Ioo (-ε⁻¹) ε⁻¹) :
    Qk 𝓘(ℝ, n6) (𝓡 3) ∞
      (bym f q) y := by
  exact (hf.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    ⟨mem_univ _, hy⟩)).comp y (byl q y)
theorem fgR
    (g : RiemannianMetric 3 M) {f : e8 → M} {ε : ℝ}
    (hf : Qe ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (Q : ℝ) (q : aZ) {y : n6}
    (hy : y.2 ∈ Ioo (-ε⁻¹) ε⁻¹) :
    ContDiffAt ℝ ∞ (bmK g f Q q) y :=
  (g.b4O
    (dBM hf q hy)).const_smul _
theorem fgQ
    (g : RiemannianMetric 3 M) {f : e8 → M} {ε : ℝ}
    (hf : Qe ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (Q : ℝ) (q : aZ) {y : n6}
    (hy : y.2 ∈ Ioo (-ε⁻¹) ε⁻¹) (i j : Fin 3) :
    (fun p => vh
      (fun z v w => Q * oP g f z v w)
      (chartAt (Qa ℝ (Fin 2)) q) p i j) =ᶠ[𝓝 y]
    (fun p => bmK g f Q q p
      (oK i) (oK j)) := by
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds hy)] with p hp
  change Q * vh (oP g f)
    (chartAt (Qa ℝ (Fin 2)) q) p i j = _
  have hp' : ((chartAt (Qa ℝ (Fin 2)) q).symm p.1, p.2) ∈
      univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ := ⟨mem_univ _, hp⟩
  rw [dRk g q f p
    ((hf.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hp')).mdifferentiableAt (by simp))]
  rfl
theorem lGf
    (g : RiemannianMetric 3 M) {f : e8 → M} {ε Q : ℝ}
    (hε : 0 < ε) (a1J : ε ≤ 1)
    (hf : Qe ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (lZ : acF ε 0 (fun z v w => Q * oP g f z v w))
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-ε⁻¹) ε⁻¹) :
    ‖fderiv ℝ (bmK g f Q q) (0, s)‖ ≤ 216 * ε := by
  have hB := (fgR g hf Q q (y := (0, s)) hs).differentiableAt (by simp)
  have xO (i j k : Fin 3) :
      ‖fderiv ℝ (bmK g f Q q) (0, s)
        (oK i) (oK j)
        (oK k)‖ ≤ 8 * ε := by
    have h := yI2 hε a1J lZ q hs i j k
    rw [(fgQ g hf Q q
      (y := (0, s)) hs j k).fderiv_eq, jLD hB] at h
    exact h
  have h₁ (i j : Fin 3) :
      ‖fderiv ℝ (bmK g f Q q) (0, s)
        (oK i) (oK j)‖ ≤ 24 * ε := by
    convert cAB _ (show 0 ≤ 8 * ε from by positivity)
      (xO i j) using 1
    ring
  have h₂ (i : Fin 3) :
      ‖fderiv ℝ (bmK g f Q q) (0, s)
        (oK i)‖ ≤ 72 * ε := by
    convert cAB _ (show 0 ≤ 24 * ε from by positivity)
      (h₁ i) using 1
    ring
  convert cAB _ (show 0 ≤ 72 * ε from by positivity) h₂ using 1
  ring
theorem lGg
    (g : RiemannianMetric 3 M) {f : e8 → M} {ε : ℝ}
    (hf : Qe ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (Q : ℝ) (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-ε⁻¹) ε⁻¹)
    (v w : n6) :
    bmK g f Q q (0, s) v w =
      Q * oP g f (q, s)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0 v.1, v.2)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0 w.1, w.2) := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let T : n6 →L[ℝ] aiK (q, s) :=
    ((mfderiv (𝓡 2) (𝓡 2) c.symm 0).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  let P := (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (q, s)).comp T
  let : NormedAddCommGroup (Qc (𝓡 3) (f (q, s))) := by
    unfold TangentSpace
    infer_instance
  let : NormedSpace ℝ (Qc (𝓡 3) (f (q, s))) := by
    unfold TangentSpace
    infer_instance
  let B := Q • (g.inner (f (q, s))).bilinearComp P P
  have hb (i j : Fin 3) :
      bmK g f Q q (0, s)
          (oK i) (oK j) =
        B (oK i) (oK j) := by
    have h := (fgQ g hf Q q
      (y := (0, s)) hs i j).self_of_nhds
    have h' := h.symm
    dsimp only [vh] at h'
    erw [a9O] at h'
    exact h'
  change bmK g f Q q (0, s) v w = B v w
  rw [fOc v, fOc w]
  simp only [map_add, map_smul, add_apply, smul_apply, hb]
variable [Qh M] [Qi M] [T2Space M] [T3Space M]
theorem ieF
    (g : RiemannianMetric 3 M) {f : e8 → M} {ε Q : ℝ}
    (hε : 0 ≤ ε) (a1J : ε ≤ 1)
    (hf : Qe ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (lZ : acF ε 0 (fun z v w => Q * oP g f z v w))
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-ε⁻¹) ε⁻¹)
    (v : n6) :
    (1 - ε) * ‖v‖ ^ 2 ≤ bmK g f Q q (0, s) v v := by
  rw [lGg g hf Q q hs v v]
  let u : aiK (q, s) :=
    (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0 v.1, v.2)
  have h := (abs_le.mp (gLh
    g f hε lZ (z := (q, s)) hs u)).1
  have oq : ‖v‖ ^ 2 ≤ ada 0 (q, s) u u := by
    have hinner := cOo q 0 v.1 v.1
    rw [a9O] at hinner
    change ‖v‖ ^ 2 ≤ 2 * (1 - 0) * (ady 2).inner q
      (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0 v.1)
      (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0 v.1) + v.2 * v.2
    erw [hinner]
    simpa only [ctI, sub_zero, mul_one, mul_assoc] using
      (jLB s v).1
  have hm := mul_le_mul_of_nonneg_left oq (sub_nonneg.mpr a1J)
  nlinarith
end PoincareMT.cvx
end
end
section
noncomputable section
open Set
open Poincare.Geometry.Riemannian.akh
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace PoincareMT
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
theorem md4
    (g : RiemannianMetric 3 M) (f : e8 → M)
    {ε Q : ℝ} (hε : 0 < ε) (hQ : 0 < Q)
    (hf : Qe ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (lZ : acF ε 0
      (fun z v w => Q * oP g f z v w))
    {z w : e8}
    (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹) (hw : w.2 ∈ Ioo (-ε⁻¹) ε⁻¹) :
    adk g (f '' (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)) (f z) (f w) ≤
      ENNReal.ofReal (Real.sqrt ((1 + ε) / Q) *
        (|w.2 - z.2| + Real.sqrt 2 * (Real.pi + 1))) := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  let e := aLm
  let U : Set e8 := univ ×ˢ Ioo (-ε⁻¹) ε⁻¹
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hflat : Qe (𝓡 3) (𝓡 3) ∞ f U := by
    have he : (e.symm : e8 → e8) = id := rfl
    have h := hf.comp e.symm.contMDiff.contMDiffOn
      (show MapsTo e.symm U U from by rw [he]; exact mapsTo_id _)
    simpa only [he, Function.comp_id] using h
  have hpull (x : e8) (hx : x ∈ U)
      (v : Qc (𝓡 3) x) :
      g.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
          (mfderiv (𝓡 3) (𝓡 3) f x v) =
        oP g f x
          (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.symm x v)
          (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.symm x v) := by
    have hh := mfderiv_comp x
      ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (e.symm.contMDiff.mdifferentiable (by simp) x)
    change mfderiv (𝓡 3) (𝓡 3) f x = _ at hh
    change g.inner _ _ _ = g.inner _ _ _
    rw [hh]
    rfl
  let C := Real.sqrt ((1 + ε) / Q)
  have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have hnorm (x : e8) (hx : x ∈ U)
      (v : Qc (𝓡 3) x) :
      g.cV (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤
        C * aHr.cV x v := by
    have hb := gLh g f hε.le lZ hx.2
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.symm x v)
    rw [← lFP x v v, ← hpull x hx v] at hb
    have hinner : g.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
          (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ C ^ 2 * aHr.inner x v v := by
      rw [show C ^ 2 = (1 + ε) / Q from Real.sq_sqrt (by positivity),
        div_mul_eq_mul_div, le_div_iff₀ hQ]
      have h := (abs_le.mp hb).2
      nlinarith
    simpa only [RiemannianMetric.cV, Real.sqrt_mul (sq_nonneg C),
      Real.sqrt_sq hC.le] using Real.sqrt_le_sqrt hinner
  have aeF := aHr.imN g
    hU (hflat.of_le (by simp)) (mapsTo_image f U) hC hnorm z w
  have oq : adk aHr U z w ≤
      ENNReal.ofReal (|w.2 - z.2| + Real.sqrt 2 * (Real.pi + 1)) := by
    let : Bundle.RiemannianBundle (Qc (𝓡 2) : aZ → Type _) :=
      ⟨(ady 2).toRiemannianMetric⟩
    have hdist : (ady 2).edist z.1 w.1 < ENNReal.ofReal (Real.pi + 1) := by
      rw [cGd (by norm_num : 1 ≤ 2)]
      apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
      exact (Real.arccos_le_pi _).trans_lt (by linarith)
    obtain ⟨σ, h0, h1, hσ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hdist
    let η : ℝ → e8 := fun t => (σ t, z.2 + t * (w.2 - z.2))
    have hη := d9.imM (z := z) (w := w) hσ
    have abf : Qe 𝓘(ℝ, ℝ) (𝓡 3) 1 (e ∘ η) (Icc (0 : ℝ) 1) :=
      (e.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp_contMDiffOn hη
    have ceR : (e ∘ η) 0 = z := by
      change (σ 0, z.2 + 0 * (w.2 - z.2)) = z
      simp [h0]
    have c13 : (e ∘ η) 1 = w := by
      change (σ 1, z.2 + 1 * (w.2 - z.2)) = w
      simp [h1]
    apply aHr.gCI abf ceR c13
    · exact image_subset_iff.mpr (d9.lC4 hz hw)
    · have hh := d9.jJ5 (z := z) (w := w) hσ hlen.le
      rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
      simpa only [abs_sub_comm, add_comm] using hh
  exact (aeF.trans (mul_le_mul_right oq _)).trans_eq
    (ENNReal.ofReal_mul hC.le).symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 800000
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
private theorem yE9
    (P : auG)
    {M : Type} [Qb M] [T2Space M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    (F : bY 3 M (Iic 0)) (p : M) {C : ℝ}
    (hderiv : ∀ s ≤ 0, (F.connection s).aah 2 p ≤ C)
    (hscalar : ∀ s ≤ 0, 0 ≤ (F.connection s).aF p ∧
      (F.connection s).aF p ≤ 1)
    (yZ : ∀ s ≤ 0, (F.connection s).aaO p)
    {t : ℝ} (ht : t ≤ 0) :
    (F.connection 0).aF p - (F.connection t).aF p ≤
      (3 ^ 3 * C + 2) * (0 - t) := by
  have hreg : Qm (fun s => (F.connection s).aF p) (Icc t 0) :=
    (P.azp M (Iic 0) F).continuousOn.comp (f := fun s : ℝ => (s, p))
      (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs.2, mem_univ p⟩)
  have aoC (s : ℝ) (hs : s ∈ interior (Icc t 0)) :
      Qg (fun u => (F.connection u).aF p)
        ((F.connection s).laplacian (F.connection s).aF p +
          2 * (F.connection s).z6 p) s := by
    have hs0 : s < 0 := (show s ∈ Ioo t 0 from by simpa only [interior_Icc] using hs).2
    exact (P.ay4 M (Iic 0) F s hs0.le p).hasDerivAt (Iic_mem_nhds hs0)
  have hslope (s : ℝ) (hs : s ∈ interior (Icc t 0)) :
      deriv (fun u => (F.connection u).aF p) s ≤ 3 ^ 3 * C + 2 := by
    have hs0 : s ≤ 0 := (interior_subset hs).2
    have aJ9 := P.acO 3 M (F.metric s) (F.connection s)
    have hnonneg := (hscalar s hs0).1
    have j4 := (hscalar s hs0).2
    have m5 : ∀ v, 0 ≤ (F.connection s).e4 p v v := fun v =>
      ((F.connection s).aH9 aJ9 p
        (yZ s hs0) v).1
    have aQ9 := (F.connection s).dDg
      aJ9 p m5
    have ab7 := ((F.connection s).fS2
      aJ9 p).trans (mul_le_mul_of_nonneg_left (hderiv s hs0) (by positivity))
    have hsq : (F.connection s).aF p ^ 2 ≤ (1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnonneg j4 2
    rw [(aoC s hs).deriv]
    norm_num at ab7 hsq ⊢
    nlinarith [le_abs_self ((F.connection s).laplacian (F.connection s).aF p)]
  exact (convex_Icc t 0).image_sub_le_mul_sub_of_deriv_le hreg
    (fun s hs => (aoC s hs).differentiableAt.differentiableWithinAt)
    hslope t ⟨le_rfl, ht⟩ 0 ⟨ht, le_rfl⟩ ht
namespace ami
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable {kappa : ℝ} (S : ami kappa)
local instance afnW (k : ℕ) : Qj (S.term k).carrier.carrier :=
  (S.term k).connectedSpace
theorem p5I
    (P : auG)
    (adh : bwv S) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, ∀ t : ℝ, t ≤ 0 →
      1 - ((S.term k).flow.flow.connection t).aF (S.term k).base ≤
        D * (0 - t) := by
  obtain ⟨C, hC, hderiv⟩ := S.p5D P adh
    1 (by norm_num) 2
  refine ⟨3 ^ 3 * C + 2, by positivity, ?_⟩
  intro k t ht
  let B := S.term k
  let F := B.flow.flow
  let p := B.base
  have hp : p ∈ (F.metric 0).ball p 1 := by
    change (F.metric 0).edist p p < ENNReal.ofReal 1
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
    positivity
  have hscalar (s : ℝ) (hs : s ≤ 0) :
      0 ≤ (F.connection s).aF p ∧ (F.connection s).aF p ≤ 1 := by
    refine ⟨(P.ahx B.carrier.carrier B.flow s hs p).le, ?_⟩
    have h := P.cS9 B.carrier.carrier B.flow s 0 hs le_rfl p
    rwa [B.bC9] at h
  have h := yE9 P F p
    (fun s hs => hderiv k s hs p hp) hscalar
    (fun s hs => B.flow.au2 s hs p) ht
  simpa only [F, p, B.bC9] using h
theorem j0g
    (P : auG)
    (adh : bwv S) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ k : ℕ, ∀ t ∈ Icc (-δ) 0,
      (1 : ℝ) / 2 ≤ ((S.term k).flow.flow.connection t).aF (S.term k).base := by
  obtain ⟨D, hD, htime⟩ := S.p5I P adh
  let δ := min (1 / 2 : ℝ) (1 / (2 * D))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have aqE : δ ≤ 1 / 2 := min_le_left _ _
  have hδD : D * δ ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * D)).mp
      (show δ ≤ 1 / (2 * D) from min_le_right _ _)
    nlinarith
  refine ⟨δ, hδ, by linarith, ?_⟩
  intro k t ht
  have h := htime k t ht.2
  have aI4 : D * (0 - t) ≤ D * δ :=
    mul_le_mul_of_nonneg_left (by linarith [ht.1]) hD.le
  linarith
end ami
end PoincareMT
end
section
open Set Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
private theorem yyM (t : ℝ) (ht : t < 0) (x : aZ) :
    (bY.Splitting.brv.gKT t).aF x =
      -1 / t := by
  have aeV : (ady 2).abj.aF x = 2 := by
    have h := (ady 2).abj.e9d
      x 1 (emZ x)
    norm_num at h ⊢
    exact h
  rw [bY.Splitting.brv.gKT,
    bnW, aeV,
    bY.Splitting.brv.scale, if_pos ht]
  field_simp
namespace bMS
variable {P : Type u} [Qb P]
  [Qd (Qa ℝ (Fin 3)) P] [Qf (𝓡 3) ∞ P]
  (B : bMS (P := P))
local instance afnx : Qb B.surface := B.aFT
local instance afny :
    Qd (Qa ℝ (Fin 2)) B.surface := B.a0Z
local instance afnz : Qf (𝓡 2) ∞ B.surface := B.a4F
local instance afnA :
    Qd (Qa ℝ (Fin 3)) (B.surface × ℝ) := B.aUV
local instance afnB : Qf (𝓡 3) ∞ (B.surface × ℝ) :=
  B.aZ7
theorem p3b (t : ℝ) (ht : t < 0) (p : B.surface × ℝ) :
    (B.f0B t).aF p = -1 / t := by
  let : Qd (Qa ℝ (Fin (2 + 1))) (B.surface × ℝ) := B.aUV
  let : Qf (𝓡 (2 + 1)) ∞ (B.surface × ℝ) := B.aZ7
  let g := bY.Splitting.brv.jZI t
  let D := bY.Splitting.brv.gKT t
  let e := B.eyA
  have d7 (z : aZ × ℝ)
      (v w : Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
      (B.bMR t).inner (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
        g.inner z.1 v.1 w.1 + v.2 * w.2 := by
    rw [B.jZH t ht]
    change _ = (ac3 (ady 2)
      (bY.Splitting.brv.scale t)
      (bY.Splitting.brv.iO t)).inner z.1 v.1 w.1 + _
    rw [a0l, bY.Splitting.brv.scale, if_pos ht,
      buU, RiemannianMetric.a8E]
  have h := g.d34 (B.bMR t) D
    (B.f0B t) e d7 (e.symm p)
  rw [e.apply_symm_apply] at h
  exact h.trans (yyM t ht (e.symm p).1)
end bMS
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
  {S : akq 3 M} {G : apL S}
theorem dFU.aF
    (C : dFU G) (t : ℝ) (ht : t < 0) (p : M) :
    (G.flow.connection t).aF p = -1 / t := by
  let := C.aFT
  let := C.aUV
  let := C.aZ7
  have h := (G.flow.connection t).av9
    (C.f0B t) isOpen_univ C.cTS.contMDiff.contMDiffOn
    (fun x _ => C.jZF t ht x) (mem_univ p)
  exact h.trans (C.tobMS.p3b t ht _)
theorem a3l.aF
    (q : a3l G) (t : ℝ) (ht : t < 0) (p : M) :
    (G.flow.connection t).aF p = -1 / t := by
  let := q.a4E
  let := q.a61
  let := q.a62
  let := q.product.aFT
  let := q.product.aUV
  let := q.product.aZ7
  let := q.bAN
  let := q.bF1
  let := q.bTy
  obtain ⟨e, he⟩ := q.f0z
  have an1 := (G.flow.connection t).av9
    (q.dDe t) isOpen_univ e.contMDiff.contMDiffOn
    (fun x _ => he t ht x) (mem_univ p)
  obtain ⟨z, hz⟩ := q.eR3 (e p)
  have hprod := (q.product.f0B t).av9
    (q.dDe t) isOpen_univ q.do7.contMDiffOn
    (fun x _ => q.eWA t ht x) (mem_univ z)
  rw [hz] at hprod
  exact an1.trans (hprod.symm.trans (q.product.p3b t ht z))
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bfX
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
private theorem p3n
    {g : RiemannianMetric 3 M} (D : aO g) (aeV : cSt D) :
    ∃ r : ℝ, 0 < r ∧ (∀ x, D.aF x = 6 * r) ∧
      ∀ x, ∀ v w : Qc (𝓡 3) x, D.e4 x v w = 2 * r * g.inner x v w := by
  obtain ⟨r, hr, kq⟩ := aeV
  have hsec (x : M) (v w : Qc (𝓡 3) x)
      (acN : g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 ≠ 0) :
      D.oH x v w = r := by
    unfold aO.oH
    rw [kq]
    exact mul_div_cancel_right₀ r acN
  refine ⟨r, hr, fun x => ?_, fun x v w => ?_⟩
  · convert D.e9d x r (hsec x) using 1 <;> norm_num
  · convert D.eHF x r (hsec x) v w using 1 <;> norm_num
theorem yzc
    {g : RiemannianMetric 3 M} (D : aO g)
    (hD : D.adt) (aeV : cSt D)
    {c : ℝ} (hc : 1 ≤ c) (x : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    D.a4s hD x ∈ a1Q c := by
  obtain ⟨r, hr, hscalar, awc⟩ := p3n D aeV
  rw [p3m]
  have heval (v : TangentSpace (𝓡 3) x) (hv : g.inner x v v = 1) :
      D.bed x ![v, v] = r := by
    change (D.aF x / 2) * g.inner x v v - D.e4 x v v = r
    rw [hscalar, awc, hv]
    ring
  constructor
  · intro v hv
    rw [heval v hv]
    exact hr.le
  · intro v w hv hw
    rw [heval v hv, heval w hw]
    nlinarith
theorem jKu [T3Space M] [Qs M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (hcomplete : mC g) (aeV : cSt D) : CompactSpace M := by
  obtain ⟨r, hr, _, awc⟩ := p3n D aeV
  apply g.jnv D hcomplete (show 0 < 2 * r by positivity)
  intro x v
  rw [awc]
private theorem yzd
    {g h : RiemannianMetric 3 M} (D : aO g) (D' : aO h)
    (heq : g = h) (aeV : cSt D) : cSt D' := by
  subst h
  simpa only [cSt, D.bHY D'] using aeV
variable [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
theorem yyv
    {d : ℕ} (H : b2k.{u} d)
    (K : oz 3 M) (b : ℝ) (hb : b ≤ 0)
    (R : bIN (I := bDx) K.flow 1 zero_lt_one b)
    (aeV : aWx (K.c3s b hb R)) :
    aWx K := by
  let : CompactSpace M := jKu
    ((K.c3s b hb R).flow.connection 0)
    ((K.c3s b hb R).complete 0 le_rfl) (aeV 0 le_rfl)
  apply p3k H K
  intro c hc t ht
  let a := min (t - 1) b
  have hab : a ≤ b := min_le_right _ _
  have hat : a < t := (min_le_left _ _).trans_lt (by linarith)
  have hshift : cSt ((K.c3s b hb R).flow.connection (a - b)) :=
    aeV (a - b) (sub_nonpos.mpr hab)
  have fNz : cSt (K.flow.connection a) := by
    have h := yzd
      ((K.c3s b hb R).flow.connection (a - b))
      (K.flow.connection ((a - b) + b)) (K.mb4 b hb R (a - b)) hshift
    rw [show a - b + b = a by ring] at h
    exact h
  refine ⟨a, hat, fun x => ?_⟩
  exact yzc (K.flow.connection a)
    (H.acO 3 M _ _) fNz hc.le x
end PoincareMT.bfX
end
section
open Filter
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem p2Q (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Ql (𝓡 2) (𝓡 n) ∞ f)
    (hc : bEF g f) : Qz ℝ ∞ (a3S g f) := by
  have heq : a3S g f = fun z =>
      bpe g f (aeJ z) *
        (16 / (‖z‖ ^ 2 + 4) ^ 2) :=
    funext (f0w g f (hf.of_le (by simp)) hc)
  rw [heq]
  have hq : Qz ℝ ∞ (bpe g f ∘ aeJ) :=
    contMDiff_iff_contDiff.mp
      ((fpf g f hf hc).comp bds)
  exact hq.mul (contDiff_const.div (((contDiff_norm_sq ℝ).add contDiff_const).pow 2)
    (by intro z; positivity))
theorem yxn
    (D : aO auC) (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Ql (𝓡 2) (𝓡 n) ∞ f)
    (hc : bEF g f) (z : aW)
    (hz : 0 < bpe g f (aeJ z)) :
    (16 / (‖z‖ ^ 2 + 4) ^ 2) * D.laplacian
        (fun p => Real.log (bpe g f p)) (aeJ z) =
      (∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ
        (fun x => Real.log (a3S g f x)) y
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) z
            (EuclideanSpace.basisFun (Fin 2) ℝ i)) + 2 * (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
  have hq := fpf g f hf hc
  have ha := p2Q g f hf hc
  have haz : 0 < a3S g f z := by
    rw [f0w g f (hf.of_le (by simp)) hc]
    exact mul_pos hz (by positivity)
  have hlog : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun p => Real.log (bpe g f p)) (aeJ z) :=
    (Real.contDiffAt_log.mpr hz.ne').contMDiffAt.comp _ (hq _)
  have heq : ((fun p => Real.log (bpe g f p)) ∘ aeJ)
      =ᶠ[𝓝 z] (fun x => Real.log (a3S g f x) -
        Real.log (16 / (‖x‖ ^ 2 + 4) ^ 2)) := by
    have hcont := hq.continuous.comp bds.continuous
    filter_upwards [hcont.continuousAt.eventually_ne hz.ne'] with y hy
    dsimp only [Function.comp_apply] at hy ⊢
    rw [f0w g f (hf.of_le (by simp)) hc,
      Real.log_mul hy (by positivity)]
    simp only [add_sub_cancel_right]
  rw [yxO D z hlog]
  have kJ (i : Fin 2) := q6.sPd heq
    (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)
  simp_rw [kJ, q6.sPe
    ((ha.contDiffAt.log haz.ne').of_le (WithTop.coe_le_coe.mpr le_top))
    (yxP.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  rw [Finset.sum_sub_distrib, yxQ]
  ring
end PoincareMT
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem p2R (D : aO g)
    (hD : D.adt) (f : aZ → M)
    (hf : Ql (𝓡 2) (𝓡 n) 1 f) (hc : bEF g f)
    (z : aW) :
    bKW D f z =
      f0x D f (aeJ z) *
        (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 2) : aZ → Type _) :=
    ⟨auC.toRiemannianMetric⟩
  let p := aeJ z
  let w := fun i : Fin 2 => mfderiv (𝓡 2) (𝓡 2) aeJ z
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  obtain ⟨R, hR⟩ := jZw D hD (f p)
  let B := R.compl₁₂ (mfderiv (𝓡 2) (𝓡 n) f p).toLinearMap
    (mfderiv (𝓡 2) (𝓡 n) f p).toLinearMap
  let : FiniteDimensional ℝ (Qc (𝓡 2) p) := by
    unfold TangentSpace
    infer_instance
  have hw (i j : Fin 2) : inner ℝ (w i) (w j) =
      (16 / (‖z‖ ^ 2 + 4) ^ 2) * (if i = j then 1 else 0) := by
    change cys p (w i) (w j) = _
    rw [d3w, (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_ite]
  have ht := q6.e9Y B
    (auC.orthonormalBasis p) w
    (by change 2 = Module.finrank ℝ aW; simp)
    (by positivity) hw
  have hleft : bKW D f z = ∑ i, B (w i) (w i) := by
    rw [p2S D hD f hf hc]
    rw [mfderiv_comp z (hf.mdifferentiable (by simp) _)
      (bds.mdifferentiable (by simp) _)]
    simp only [B, LinearMap.compl₁₂_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, hR, w, p, Function.comp_apply]
  have hright : (∑ i, B (auC.orthonormalBasis p i)
      (auC.orthonormalBasis p i)) = f0x D f p := by
    simp only [f0x, RiemannianMetric.ak7,
      q6.jh1, aO.v9,
      B, LinearMap.compl₁₂_apply, ContinuousLinearMap.coe_coe, hR, Fin.cons_zero, Fin.cons_one]
  rw [hleft, ht, hright, mul_comm]
theorem yxv (D : aO g)
    (hD : D.adt) (f : aZ → M)
    (hf : Ql (𝓡 2) (𝓡 n) ∞ f) (hc : bEF g f) :
    (∫ z : aW, bKW D f z) =
      ∫ p, f0x D f p ∂auC.e6 := by
  rw [g8I _
    (p2T D hD f hf).continuous]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z =>
    p2R D hD f (hf.of_le (by simp)) hc z
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
  d5.abd
set_option maxHeartbeats 600000 in
theorem yLs
    (axL : bvE.{0})
    {n : ℕ} {T bcO B : ℝ} (hT : 0 < T) (hTT : T < bcO)
    {S : auw n (-T / 2) (T / 2)}
    (G : adL S)
    (hcomplete : G.f9.aio (G.m4.w9 0))
    (a63 : ∀ k, bY n (S.carrier k).carrier (Icc (-bcO) 0))
    (d7 : ∀ k, (a63 k).metric (-T / 2) = (S.flow k).w9 0)
    (kq : ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc (-bcO) 0,
      ∀ x : (S.carrier k).carrier,
        ((a63 k).connection t).iQ x ≤ B)
    (hcompact : ∀ R : ℝ, 0 < R → ∀ᶠ k : ℕ in atTop,
      Qo (closure (((a63 k).metric 0).ball (S.flow k).base R)))
    {K : Set G.f9.carrier} (hK : Qo K) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop,
      ∀ t ∈ Icc (-T) 0, ∀ x ∈ K,
        ((a63 (G.subsequence k)).connection t).aah m
          (((G.embedding k).toFun (0, x)).2) ≤ D := by
  have f02 : 0 < bcO := hT.trans hTT
  have hzero : -T / 2 < 0 ∧ 0 < T / 2 := ⟨by linarith, by linarith⟩
  obtain ⟨R, hR, w7⟩ :=
    G.iCJ hzero hzero hcomplete hK
  let L : ℝ := (n : ℝ) ^ 3 * max B 1
  let E : ℝ := Real.exp (L * bcO)
  let rho : ℝ := E * (R + 1)
  have hL : 0 ≤ L := mul_nonneg (by positivity)
    (zero_le_one.trans (le_max_right B 1))
  have hE : 0 < E := Real.exp_pos _
  have jD : 0 < rho := mul_pos hE (by linarith)
  have href : -T / 2 ∈ Icc (-bcO) (0 : ℝ) := ⟨by linarith, by linarith⟩
  have yP : (0 : ℝ) ∈ Icc (-bcO) 0 := ⟨by linarith, le_rfl⟩
  have z5 : -bcO ∈ Icc (-bcO) (0 : ℝ) := ⟨le_rfl, by linarith⟩
  obtain ⟨D, hD, yMy⟩ :=
    j0L
      axL n m B bcO 1 (bcO - T) f02 zero_lt_one (sub_pos.mpr hTT)
  refine ⟨D, hD, ?_⟩
  filter_upwards [w7,
    G.ahP.tendsto_atTop.eventually kq,
    G.ahP.tendsto_atTop.eventually (hcompact rho jD)]
    with k hk hck yMz
  let F := a63 (G.subsequence k)
  let p := (S.flow (G.subsequence k)).base
  let ψ : G.f9.carrier → (S.carrier (G.subsequence k)).carrier :=
    fun x => ((G.embedding k).toFun (0, x)).2
  have m5 (s : ℝ) (hs : s ∈ Icc (-bcO) 0)
      (y : (S.carrier (G.subsequence k)).carrier) (v : Qc (𝓡 n) y) :
      |(F.connection s).e4 y v v| ≤ L * (F.metric s).inner y v v := by
    have hQ : 0 ≤ (F.metric s).inner y v v := by
      by_cases hv : v = 0
      · subst v
        simp
      · exact ((F.metric s).pos y v hv).le
    have hnorm := (F.connection s).bxt y v
    have hdim : Module.finrank ℝ (Qc (𝓡 n) y) = n :=
      finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hck s hs y).trans (le_max_left B 1))
        (by positivity)) hQ)
  have a1K (x : G.f9.carrier) (hx : x ∈ K) :
      ψ x ∈ (F.metric 0).ball p (E * R) := by
    have hsource := hk (mem_image_of_mem ψ hx)
    change ψ x ∈ ((S.flow (G.subsequence k)).w9 0).ball p R at hsource
    rw [← d7] at hsource
    have hball := F.d7o (convex_Icc (-bcO) 0)
      (Subset.refl _) p R L href yP (fun s hs y _ v => m5 s hs y v)
    have bWB : |(0 : ℝ) - (-T / 2)| ≤ bcO := by
      rw [zero_sub, abs_neg, abs_of_neg (by linarith : -T / 2 < 0)]
      linarith
    have hexp : Real.exp (L * |(0 : ℝ) - (-T / 2)|) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left bWB hL)
    exact (hball hsource).trans_le (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hexp hR.le))
  have yMA (y : (S.carrier (G.subsequence k)).carrier)
      (hy : y ∈ ψ '' K) : Qo (closure ((F.metric (-bcO)).ball y 1)) := by
    obtain ⟨x, hx, rfl⟩ := hy
    apply yMz.of_isClosed_subset isClosed_closure
    apply closure_mono
    have hball : (F.metric (-bcO)).ball (ψ x) 1 ⊆ (F.metric 0).ball (ψ x) E := by
      have h := F.d7o (convex_Icc (-bcO) 0)
        (Subset.refl _) (ψ x) 1 L z5 yP
        (fun s hs y _ v => m5 s hs y v)
      simpa only [zero_sub, neg_neg, abs_of_nonneg f02.le, mul_one] using h
    let : Bundle.RiemannianBundle
        (Qc (𝓡 n) : (S.carrier (G.subsequence k)).carrier → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    intro z hz
    change (F.metric 0).edist p z < ENNReal.ofReal rho
    calc
      (F.metric 0).edist p z ≤
          (F.metric 0).edist p (ψ x) + (F.metric 0).edist (ψ x) z :=
        Manifold.riemannianEDist_triangle
      _ < ENNReal.ofReal (E * R) + ENNReal.ofReal E :=
        ENNReal.add_lt_add (a1K x hx) (hball hz)
      _ = ENNReal.ofReal rho := by
        rw [← ENNReal.ofReal_add (mul_pos hE hR).le hE.le]
        congr 1
        dsimp only [rho]
        ring
  intro t ht x hx
  exact yMy (S.carrier (G.subsequence k)).carrier F (ψ '' K)
    yMA hck t ⟨by linarith [ht.1], ht.2⟩ (ψ x) (mem_image_of_mem ψ hx)
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
namespace PoincareMT.M13
export PoincareMT.Homothety
  (aUb eJL dkM b4W)
end PoincareMT.M13
namespace PoincareMT.Proofs.M12
export PoincareMT.aDq.l9
  (ma8)
end PoincareMT.Proofs.M12
namespace PoincareMT.M04
export PoincareMT.aaH
  (fMP)
end PoincareMT.M04
namespace PoincareMT.Proofs.M11
export Poincare.l9.Realization (exE)
end PoincareMT.Proofs.M11
namespace PoincareMT.aO
alias yLn := aXU
end PoincareMT.aO
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
private noncomputable def mg8
    {F : uO.{u}} {C : l5.{0}}
    {aMJ : l5.{u}} {origin scale : ℝ} {I : Set ℝ}
    (V : TopologicalSpace.Opens aMJ.carrier)
    (bwx : abI F aMJ origin scale I V) (a0 : C.carrier → V)
    (s : ℝ) (x : C.carrier) (v w : Qc (𝓡 3) x) : ℝ := by
  classical
  exact if hs : s ∈ I then
    scale * (F.metric (origin + s / scale)).inner (bwx.forward s hs (a0 x).val)
      (mfderiv (𝓡 3) (𝓡 3) (fun y => bwx.forward s hs (a0 y).val) x v)
      (mfderiv (𝓡 3) (𝓡 3) (fun y => bwx.forward s hs (a0 y).val) x w)
  else 0
private theorem qap
    {J : Set ℝ} (L : akC.{0} J)
    {F : uO.{u}} {aMJ : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} (V : TopologicalSpace.Opens aMJ.carrier)
    (bwx : abI F aMJ origin scale I V) (G : bY 3 V I)
    (d7 : ∀ s (hs : s ∈ I) (z : V) (v w : Qc (𝓡 3) z),
      (G.metric s).inner z v w = bwx.abL s hs z.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → aMJ.carrier) z v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → aMJ.carrier) z w))
    {U : Set L.rS.carrier} (hU : IsOpen U) (a0 : L.rS.carrier → V)
    (ha0 : Qe (𝓡 3) (𝓡 3) ∞ a0 U)
    (q : L.rS.carrier) (a b : Fin 3) (p : ℝ × Qa ℝ (Fin 3))
    (hp : p ∈ I ×ˢ (extChartAt (𝓡 3) q).target)
    (hx : (extChartAt (𝓡 3) q).symm p.2 ∈ U) :
    L.carrier.ahT q (mg8 V bwx a0) a b p =
      ((G.metric p.1).c7 (a0 ∘ (extChartAt (𝓡 3) q).symm) p.2)
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) := by
  let x := (extChartAt (𝓡 3) q).symm p.2
  let inc : V → aMJ.carrier := Subtype.val
  let f : L.rS.carrier → (F.slice (origin + p.1 / scale)).carrier :=
    fun y => bwx.forward p.1 hp.1 (a0 y).val
  have ha : Qk (𝓡 3) (𝓡 3) ∞ a0 x := ha0.contMDiffAt (hU.mem_nhds hx)
  have hi : Ql (𝓡 3) (𝓡 3) ∞ inc := contMDiff_subtype_val
  have hia : Qk (𝓡 3) (𝓡 3) ∞ (inc ∘ a0) x := (hi (a0 x)).comp x ha
  have he : Qk (𝓡 3) (𝓡 3) ∞ (bwx.forward p.1 hp.1) (a0 x).val :=
    (bwx.aa6 p.1 hp.1).contMDiffAt (V.isOpen.mem_nhds (a0 x).property)
  have hdf : mfderiv (𝓡 3) (𝓡 3) f x =
      (mfderiv (𝓡 3) (𝓡 3) (bwx.forward p.1 hp.1) (a0 x).val).comp
        ((mfderiv (𝓡 3) (𝓡 3) inc (a0 x)).comp (mfderiv (𝓡 3) (𝓡 3) a0 x)) := by
    change mfderiv (𝓡 3) (𝓡 3) (bwx.forward p.1 hp.1 ∘ (inc ∘ a0)) x = _
    rw [mfderiv_comp x (he.mdifferentiableAt (by simp)) (hia.mdifferentiableAt (by simp)),
      mfderiv_comp x ((hi (a0 x)).mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp))]
    rfl
  have hc := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hp.2).contMDiffAt
    (extChartAt_target_mem_nhds' hp.2)
  have hdc : mfderiv (𝓡 3) (𝓡 3) (a0 ∘ (extChartAt (𝓡 3) q).symm) p.2 =
      (mfderiv (𝓡 3) (𝓡 3) a0 x).comp
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm p.2) :=
    mfderiv_comp p.2 (ha.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  dsimp only [d5.ahT, mg8]
  rw [dif_pos hp.1]
  change scale * (F.metric (origin + p.1 / scale)).inner (bwx.forward p.1 hp.1 (a0 x).val)
      (mfderiv (𝓡 3) (𝓡 3) f x
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm p.2
          (EuclideanSpace.basisFun (Fin 3) ℝ a)))
      (mfderiv (𝓡 3) (𝓡 3) f x
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm p.2
          (EuclideanSpace.basisFun (Fin 3) ℝ b))) =
    (G.metric p.1).inner (a0 x)
      (mfderiv (𝓡 3) (𝓡 3) (a0 ∘ (extChartAt (𝓡 3) q).symm) p.2
        (EuclideanSpace.basisFun (Fin 3) ℝ a))
      (mfderiv (𝓡 3) (𝓡 3) (a0 ∘ (extChartAt (𝓡 3) q).symm) p.2
        (EuclideanSpace.basisFun (Fin 3) ℝ b))
  rw [hdf, hdc, d7 p.1 hp.1 (a0 x)]
  rfl
theorem p9k
    {J : Set ℝ} (L : akC.{0} J)
    {F : uO.{u}} {aMJ : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} (V : TopologicalSpace.Opens aMJ.carrier)
    (bwx : abI F aMJ origin scale I V) (G : bY 3 V I)
    (d7 : ∀ s (hs : s ∈ I) (z : V) (v w : TangentSpace (𝓡 3) z),
      (G.metric s).inner z v w = bwx.abL s hs z.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → aMJ.carrier) z v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → aMJ.carrier) z w))
    {U : Set L.rS.carrier} (hU : IsOpen U) (a0 : L.rS.carrier → V)
    (ha0 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ a0 U)
    (e : abI F (ber.{u} L).rS origin scale I
      ((ULift.down : ULift.{u} L.rS.carrier → L.rS.carrier) ⁻¹' U))
    (yI : ∀ s hs x, e.forward s hs x = bwx.forward s hs (a0 x.down).val)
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
    iteratedFDerivWithin ℝ r (azQ e (ULift.up q) a b)
        (I ×ˢ (extChartAt (𝓡 3) (ULift.up.{u} q)).target) p =
      iteratedFDerivWithin ℝ r
        (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
          ((G.metric z.1).c7 (a0 ∘ (extChartAt (𝓡 3) q).symm) z.2)
            (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b))
        (I ×ˢ (extChartAt (𝓡 3) q).target) p := by
  classical
  let : TopologicalSpace (ULift.{u} L.rS.carrier) :=
    (ber.{u} L).carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (ULift.{u} L.rS.carrier) :=
    (ber.{u} L).carrier.chartedSpace
  let : IsManifold (𝓡 3) ∞ (ULift.{u} L.rS.carrier) :=
    (ber.{u} L).carrier.isManifold
  let f := fun s (hs : s ∈ I) (x : L.rS.carrier) =>
    bwx.forward s hs (a0 x).val
  have hi : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : V → aMJ.carrier) :=
    contMDiff_subtype_val
  have hf (s : ℝ) (hs : s ∈ I) : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (f s hs) U :=
    (bwx.aa6 s hs).comp (hi.comp_contMDiffOn ha0) (fun x _ => (a0 x).property)
  let Ψ := L.carrier.ahT q (mg8 V bwx a0) a b
  let Φ := fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
    ((G.metric z.1).c7 (a0 ∘ (extChartAt (𝓡 3) q).symm) z.2)
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)
  have z8 : iteratedFDerivWithin ℝ r (azQ e (ULift.up q) a b)
        (I ×ˢ (extChartAt (𝓡 3) (ULift.up.{u} q)).target) p =
      iteratedFDerivWithin ℝ r Ψ (I ×ˢ (extChartAt (𝓡 3) q).target) p :=
    yTg L hU f hf e yI q a b r p hp hx
  refine z8.trans ?_
  have hc := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hp.2).contMDiffAt
    (extChartAt_target_mem_nhds' hp.2)
  have agz : ∀ᶠ z : ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝 p,
      (extChartAt (𝓡 3) q).symm z.2 ∈ U :=
    (hc.continuousAt.comp continuousAt_snd).preimage_mem_nhds (hU.mem_nhds hx)
  have heq : Ψ =ᶠ[𝓝[I ×ˢ (extChartAt (𝓡 3) q).target] p] Φ := by
    filter_upwards [agz.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hDz
    exact qap L V bwx G d7 hU a0 ha0 q a b z hDz hz
  exact heq.iteratedFDerivWithin_eq
    (qap L V bwx G d7 hU a0 ha0 q a b p hp hx) r
end PoincareMT.M30
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30
noncomputable def p9h
    {J : Set ℝ} (L : akC.{0} J)
    {F : uO.{u}} {aMJ : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} (W : TopologicalSpace.Opens aMJ.carrier)
    (bwx : abI F aMJ origin scale I W)
    (V : Set L.rS.carrier) (hV : IsOpen V)
    (a0 : L.rS.carrier → W)
    (hemb : Topology.IsOpenEmbedding (fun x : V => a0 x.val))
    (ha0 : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ a0 V) :
    abI F (ber.{u} L).rS origin scale I
      ((ULift.down : ULift.{u} L.rS.carrier → L.rS.carrier) ⁻¹' V) := by
  classical
  let : Nonempty L.rS.carrier := ⟨L.base⟩
  let a : L.rS.carrier → aMJ.carrier := fun x => (a0 x).val
  have ha : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ a V := by
    intro x
    exact (ha0 x).comp (𝓡 3) aMJ.carrier
      (Poincare.auM (𝓡 3) W (a0 x.val))
  have hinj : InjOn a V := by
    intro x hx y hy hxy
    have hxy' : a0 x = a0 y := Subtype.ext hxy
    exact congrArg Subtype.val (hemb.injective
      (show (fun z : V => a0 z.val) ⟨x, hx⟩ =
        (fun z : V => a0 z.val) ⟨y, hy⟩ from hxy'))
  let b : aMJ.carrier → L.rS.carrier :=
    fun y => if y ∈ a '' V then Function.invFunOn a V y else L.base
  have qaq : LeftInvOn b a V := by
    intro x hx
    dsimp only [b]
    rw [if_pos (mem_image_of_mem a hx)]
    exact hinj.leftInvOn_invFunOn hx
  have hb : Qe (𝓡 3) (𝓡 3) ∞ b (a '' V) := by
    rintro _ ⟨x, hx, rfl⟩
    have hlocal : ∀ᶠ z in 𝓝 x, b (a z) = z := by
      filter_upwards [hV.mem_nhds hx] with z hz
      exact qaq hz
    exact (Poincare.cxZ (ha ⟨x, hx⟩).contMDiffAt
      ((ha ⟨x, hx⟩).mfderivToContinuousLinearEquiv (by simp)).bijective
      hlocal).contMDiffWithinAt
  let f := fun s (hs : s ∈ I) (x : L.rS.carrier) => bwx.forward s hs (a x)
  let g := fun s (hs : s ∈ I) (y : (F.slice (origin + s / scale)).carrier) =>
    b (bwx.inverse s hs y)
  have hf (s : ℝ) (hs : s ∈ I) : Qe (𝓡 3) (𝓡 3) ∞ (f s hs) V :=
    (bwx.aa6 s hs).comp ha.contMDiffOn (fun x _ => (a0 x).property)
  have hleft (s : ℝ) (hs : s ∈ I) : LeftInvOn (g s hs) (f s hs) V := by
    intro x hx
    change b (bwx.inverse s hs (bwx.forward s hs (a x))) = x
    rw [bwx.tA s hs (a0 x).property]
    exact qaq hx
  have hg (s : ℝ) (hs : s ∈ I) :
      Qe (𝓡 3) (𝓡 3) ∞ (g s hs) (f s hs '' V) := by
    have hsub : f s hs '' V ⊆ bwx.forward s hs '' (W : Set aMJ.carrier) := by
      rintro _ ⟨x, _, rfl⟩
      exact ⟨a x, (a0 x).property, rfl⟩
    apply hb.comp ((bwx.yF s hs).mono hsub)
    rintro _ ⟨x, hx, rfl⟩
    change bwx.inverse s hs (bwx.forward s hs (a x)) ∈ a '' V
    rw [bwx.tA s hs (a0 x).property]
    exact mem_image_of_mem a hx
  refine yTf L F origin scale I V bwx.iO f g hf hg hleft ?_ ?_ ?_
  · intro s hs
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg (f s hs) (hleft s hs hx)
  · exact bwx.embedding.comp (Topology.IsEmbedding.id.prodMap hemb.isEmbedding)
  · intro s hs x _
    exact bwx.aAZ s hs (a x) (a0 x).property
end PoincareMT.M30
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qf (𝓡 2) ∞ M]
private theorem pdz
    (F : bY 2 M (Iic 0))
    (aeV : ∀ t ≤ 0, aC7 (F.metric t) (F.connection t))
    {s : ℝ} (hs : s < 0) (x : M) :
    Qg (fun t => (F.connection t).aF x)
      (((F.connection s).aF x) ^ 2) s := by
  have he := F.gDa
    (show s ∈ interior (Iic (0 : ℝ)) by simpa only [interior_Iic, mem_Iio] using hs) x
  obtain ⟨c, _, hc⟩ := (bXu _).mp
    (aeV s hs.le)
  have hfun : (F.connection s).aF = fun _ => c := funext hc
  have ab7 : (F.connection s).laplacian (F.connection s).aF x = 0 := by
    rw [hfun]
    simp [aO.laplacian, aO.k8,
      aO.axg, mvfderiv_const]
  simpa only [ab7, zero_add] using he
private theorem pdA {f : ℝ → ℝ}
    (hderiv : ∀ s < 0, Qg f 0 s)
    (hcont : Qm f (Iic 0)) {t : ℝ} (ht : t ≤ 0) : f t = f 0 := by
  have hconst : EqOn f (fun _ => f (-1)) (Iio 0) := by
    intro s hs
    exact isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio (0 : ℝ)).isPreconnected
      (fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hderiv z hz).deriv) hs (by norm_num)
  have hext := hconst.of_subset_closure hcont continuousOn_const
    Iio_subset_Iic_self (by rw [closure_Iio])
  exact (hext ht).trans (hext (show (0 : ℝ) ∈ Iic 0 by simp)).symm
theorem pcQ
    (F : bY 2 M (Iic 0))
    (aeV : ∀ t ≤ 0, aC7 (F.metric t) (F.connection t))
    (t : ℝ) (ht : t ≤ 0) (x : M) :
    ((F.connection t).aF x)⁻¹ =
      ((F.connection 0).aF x)⁻¹ - t := by
  let R : ℝ → ℝ := fun s => (F.connection s).aF x
  have hne (s : ℝ) (hs : s ≤ 0) : R s ≠ 0 := by
    obtain ⟨c, hc, he⟩ := (bXu _).mp
      (aeV s hs)
    exact ne_of_gt (show 0 < R s by change 0 < (F.connection s).aF x; rw [he x]; exact hc)
  have hd (s : ℝ) (hs : s < 0) : Qg (fun z => (R z)⁻¹ + z) 0 s := by
    have he := ((pdz F aeV hs x).inv (hne s hs.le)).add
      (hasDerivAt_id s)
    change HasDerivAt (fun z => (R z)⁻¹ + z) (-(R s) ^ 2 / (R s) ^ 2 + 1) s at he
    simpa only [neg_div, div_self (pow_ne_zero 2 (hne s hs.le)), neg_add_cancel] using he
  have hc : Qm (fun z => (R z)⁻¹ + z) (Iic 0) :=
    ((F.evc x).inv₀ hne).add continuousOn_id
  have he := pdA hd hc ht
  simpa only [add_zero] using eq_sub_iff_add_eq.mpr he
theorem pcP
    (F : bY 2 M (Iic 0))
    (aeV : ∀ t ≤ 0, aC7 (F.metric t) (F.connection t))
    (t : ℝ) (ht : t ≤ 0) (x : M) (v w : Qc (𝓡 2) x) :
    (F.metric t).inner x v w =
      (1 - (F.connection 0).aF x * t) * (F.metric 0).inner x v w := by
  let R : ℝ → ℝ := fun s => (F.connection s).aF x
  let f : ℝ → ℝ := fun s => (F.metric s).inner x v w
  have hd (s : ℝ) (hs : s < 0) : Qg (fun z => R z * f z) 0 s := by
    have he := (pdz F aeV hs x).mul
      ((F.equation s hs.le x v w).hasDerivAt (Iic_mem_nhds hs))
    rw [(F.connection s).dcv] at he
    convert he using 1 <;> first | rfl | ring
  have hc : Qm (fun z => R z * f z) (Iic 0) :=
    (F.evc x).mul
      (Poincare.Geometry.bY.ad8.inV F x v w).continuousOn
  have he := pdA hd hc ht
  obtain ⟨r, hr, hzero⟩ := (bXu _).mp
    (aeV 0 le_rfl)
  obtain ⟨s, hs, htime⟩ := (bXu _).mp
    (aeV t ht)
  have hi := F.pcQ aeV t ht x
  change (F.connection t).aF x * f t =
    (F.connection 0).aF x * f 0 at he
  rw [hzero x, htime x] at hi he
  rw [hzero x]
  change f t = (1 - r * t) * f 0
  calc
    f t = s⁻¹ * (s * f t) := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    _ = (r⁻¹ - t) * (r * f 0) := by rw [he, hi]
    _ = (1 - r * t) * f 0 := by field_simp
end PoincareMT.bY
end
section
noncomputable section
open Set Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.d9
private theorem v70 (x y : aZ) :
    ∃ σ : ℝ → aZ, σ 0 = x ∧ σ 1 = y ∧
      Qe 𝓘(ℝ, ℝ) (𝓡 2) 1 σ (Icc (0 : ℝ) 1) ∧
      (ady 2).pathELength σ 0 1 ≤ ENNReal.ofReal (Real.pi + 1) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 2) : aZ → Type _) :=
    ⟨(ady 2).toRiemannianMetric⟩
  have hdist : (ady 2).edist x y < ENNReal.ofReal (Real.pi + 1) := by
    rw [cGd (by norm_num : 1 ≤ 2)]
    apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
    exact (Real.arccos_le_pi _).trans_lt (by linarith)
  obtain ⟨σ, h0, h1, hσ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hdist
  exact ⟨σ, h0, h1, hσ, hlen.le⟩
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem v71 (N : d9 g) {a b : ℝ} {x y : M}
    (hx : x ∈ N.region a b) (hy : y ∈ N.region a b) :
    adk g (N.region a b) x y ≤ ENNReal.ofReal
      (N.scale * Real.sqrt (1 + N.epsilon) *
        (|(N.dD y).2 - (N.dD x).2| +
          Real.sqrt 2 * (Real.pi + 1))) := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  let z := N.dD x
  let w := N.dD y
  have hz := N.aa3 x hx.1
  have hw := N.aa3 y hy.1
  obtain ⟨σ, h0, h1, hσ, hlen⟩ := v70 z.1 w.1
  let η : ℝ → e8 := fun t => (σ t, z.2 + t * (w.2 - z.2))
  let e := aLm
  have abf : Qe 𝓘(ℝ, ℝ) (𝓡 3) 1 (e ∘ η) (Icc (0 : ℝ) 1) :=
    (e.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp_contMDiffOn
      (imM (z := z) (w := w) hσ)
  have hmap : MapsTo (e ∘ η) (Icc (0 : ℝ) 1) N.acG :=
    lC4 hz.2 hw.2
  have wD : MapsTo (N.cO ∘ (e ∘ η)) (Icc (0 : ℝ) 1)
      (N.region a b) := by
    intro t ht
    refine ⟨N.acj (hmap ht), ?_⟩
    change a < (N.dD (N.cO ((e ∘ η) t))).2 ∧
      (N.dD (N.cO ((e ∘ η) t))).2 < b
    rw [N.aib (hmap ht)]
    have acW : z.2 + t • (w.2 - z.2) ∈ Ioo a b := by
      apply (convex_Ioo (𝕜 := ℝ) a b).segment_subset hx.2 hy.2
      rw [segment_eq_image' (𝕜 := ℝ) z.2 w.2]
      exact ⟨t, ht, rfl⟩
    change a < z.2 + t * (w.2 - z.2) ∧ z.2 + t * (w.2 - z.2) < b
    simpa only [smul_eq_mul, mem_Ioo] using acW
  have afR : ∀ p ∈ N.acG, ∀ v : aiK p,
      (N.scale * Real.sqrt (1 - N.epsilon)) ^ 2 * ada 0 p v v ≤
          oP g N.cO p v v ∧
        oP g N.cO p v v ≤
          (N.scale * Real.sqrt (1 + N.epsilon)) ^ 2 * ada 0 p v v := by
    intro p hp v
    have hlo : (N.scale * Real.sqrt (1 - N.epsilon)) ^ 2 =
        (1 - N.epsilon) * N.scale ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [N.aiJ])]
      ring
    have hhi : (N.scale * Real.sqrt (1 + N.epsilon)) ^ 2 =
        (1 + N.epsilon) * N.scale ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [N.epsilon_pos])]
      ring
    simpa only [hlo, hhi] using N.bAA hp.2 v
  have azZ := N.lC5
    (mul_nonneg N.iO.le (Real.sqrt_nonneg _))
    (mul_nonneg N.iO.le (Real.sqrt_nonneg _)) afR
  have uj := aHr.pa7 g
    N.aJf (N.fSE.of_le (by simp))
    (mul_nonneg N.iO.le (Real.sqrt_nonneg _))
    (fun p hp v => (azZ p hp v).2) abf hmap
  have ceR : (e ∘ η) 0 = z := by
    change (σ 0, z.2 + 0 * (w.2 - z.2)) = z
    simp [h0]
  have c13 : (e ∘ η) 1 = w := by
    change (σ 1, z.2 + 1 * (w.2 - z.2)) = w
    simp [h1]
  apply g.gCI (U := N.region a b)
    ((N.fSE.of_le (by simp)).comp abf hmap)
    (by
      change N.cO ((e ∘ η) 0) = x
      rw [ceR]
      exact N.aif hx.1)
    (by
      change N.cO ((e ∘ η) 1) = y
      rw [c13]
      exact N.aif hy.1)
    (image_subset_iff.mpr wD)
  apply uj.trans
  have oq := jJ5 (z := z) (w := w) hσ hlen
  have gCQ : aHr.pathELength (e ∘ η) 0 1 ≤
      ENNReal.ofReal (|w.2 - z.2| + Real.sqrt 2 * (Real.pi + 1)) := by
    rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
    simpa only [abs_sub_comm, add_comm] using oq
  exact (mul_le_mul_of_nonneg_left gCQ zero_le).trans_eq
    (ENNReal.ofReal_mul (mul_nonneg N.iO.le (Real.sqrt_nonneg _))).symm
end PoincareMT.d9
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bfV
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qh M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qj M]
  {K : oz 3 M} (C : bfV K)
theorem wav {t : ℝ} (ht : t ≤ 0) (p : aZ × ℝ)
    (v w : Qc (𝓡 2) p.1) :
    (K.flow.connection t).e4 (C.identification p)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) C.identification p (v, 0))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) C.identification p (w, 0)) =
        (C.sphere.connection t).e4 p.1 v w :=
  (C.sphere.metric t).nX4 (K.flow.metric t)
    (C.sphere.connection t) (K.flow.connection t) C.identification
    (C.bTz t ht) p v w
theorem waw {t : ℝ} (ht : t ≤ 0) (x : aZ)
    (v w : Qc (𝓡 2) x) :
    Qp (fun s => (C.sphere.metric s).inner x v w)
      (-2 * (C.sphere.connection t).e4 x v w) (Iic 0) t := by
  have he := K.flow.equation t ht (C.identification (x, 0))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) C.identification (x, 0) (v, 0))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) C.identification (x, 0) (w, 0))
  rw [C.wav ht] at he
  apply he.congr
  · intro s hs
    simpa only [bvZ.bmR, mul_zero, add_zero] using
      (C.bTz s hs (x, 0) (v, 0) (w, 0)).symm
  · simpa only [bvZ.bmR, mul_zero, add_zero] using
      (C.bTz t ht (x, 0) (v, 0) (w, 0)).symm
theorem inx : RiemannianMetric.ahF C.sphere.metric (Iic 0) := by
  let i : aZ → M := fun x => C.identification (x, 0)
  have hi : Ql (𝓡 2) (𝓡 3) ∞ i :=
    C.identification.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hid (x : aZ) (v : Qc (𝓡 2) x) :
      mfderiv (𝓡 2) (𝓡 3) i x v =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) C.identification (x, 0) (v, 0) := by
    change mfderiv (𝓡 2) (𝓡 3) (C.identification ∘ fun x => (x, 0)) x v = _
    erw [mfderiv_comp_apply _ (C.identification.contMDiff.mdifferentiable (by simp) _)
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const), mfderiv_prod_left]
    rfl
  have ajq (x : aZ) : Function.Injective (mfderiv (𝓡 2) (𝓡 3) i x) := by
    intro v w hvw
    rw [hid, hid] at hvw
    have he := (C.identification.mfderivToContinuousLinearEquiv (by simp) (x, 0)).injective hvw
    exact congrArg Prod.fst he
  have hs := K.flow.smooth.lDG i hi ajq
  apply hs.congr
  rintro ⟨t, x⟩ ht
  congr 1
  ext v w
  change (C.sphere.metric t).inner x v w =
    (K.flow.metric t).inner (i x)
      (mfderiv (𝓡 2) (𝓡 3) i x v) (mfderiv (𝓡 2) (𝓡 3) i x w)
  rw [hid, hid]
  simpa only [bvZ.bmR, mul_zero, add_zero] using
    (C.bTz t ht.1 (x, 0) (v, 0) (w, 0)).symm
def jKF : bY 2 aZ (Iic 0) where
  metric := C.sphere.metric
  connection := C.sphere.connection
  interval := K.flow.interval
  nontrivial := K.flow.nontrivial
  smooth := C.inx
  equation := fun _ ht x v w => C.waw ht x v w
end PoincareMT.bfV
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.d9
theorem wir :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [Qb M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qf (𝓡 3) ∞ M] [Qh M] [Qi M]
      [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g) (q : aZ) {s : ℝ},
      s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → ∀ r : ℕ, r ≤ 2 → ∀ i j : Fin 3,
      ‖iteratedFDeriv ℝ r (fun p =>
        vh N.azh
          (chartAt (Qa ℝ (Fin 2)) q) p i j -
        ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p i j)
        (0, s)‖ ≤ C * N.epsilon := by
  obtain ⟨C₂, hC₂, kJ⟩ :=
    wis.{u}
  refine ⟨4 + 24 + 9 * C₂, by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ g N q s hs r hr i j
  have hε := N.epsilon_pos
  let c := chartAt (Qa ℝ (Fin 2)) q
  let E := fun p => vh N.azh c p i j -
    ab6 0 c p i j
  have hN : ContDiffAt ℝ ∞ (fun p =>
      vh N.azh c p i j) (0, s) := by
    apply (N.esV.1 q i j).contDiffAt
    rw [bfL]
    exact (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hs⟩
  have hE : ContDiffAt ℝ ∞ E (0, s) :=
    hN.sub (a22 0 q i j).contDiffAt
  have hzero : ‖iteratedFDeriv ℝ 0 E (0, s)‖ ≤ 4 * N.epsilon := by
    rw [norm_iteratedFDeriv_zero]
    have h := N.fTg q hs
      (k := 0) (Nat.zero_le _) ![i, j]
    norm_num only [Nat.add_zero, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
    exact h
  have id3 (k : Fin 3) :
      ‖fderiv ℝ E (0, s) (oK k)‖ ≤ 8 * N.epsilon := by
    dsimp only [E]
    rw [fderiv_fun_sub (hN.differentiableAt (by simp))
      ((a22 0 q i j).differentiable (by simp) (0, s)),
      esW, sub_zero]
    exact N.jBF q hs k i j
  have hone : ‖iteratedFDeriv ℝ 1 E (0, s)‖ ≤ 24 * N.epsilon := by
    rw [norm_iteratedFDeriv_one]
    have h := cAB (fderiv ℝ E (0, s))
      (show 0 ≤ 8 * N.epsilon by positivity) id3
    nlinarith
  have hEd : Ja ℝ (fderiv ℝ E) (0, s) :=
    (hE.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have id4 (k l : Fin 3) :
      ‖fderiv ℝ (fderiv ℝ E) (0, s) (oK k)
        (oK l)‖ ≤ C₂ * N.epsilon := by
    have h := kJ N q hs ![k, l, i, j]
    change |fderiv ℝ (fun p => fderiv ℝ E p
      (oK l)) (0, s) (oK k)| ≤
        C₂ * N.epsilon at h
    rw [fderiv_clm_apply hEd (differentiableAt_const _)] at h
    simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply, Real.norm_eq_abs] using h
  have id5 (k : Fin 3) :
      ‖fderiv ℝ (fderiv ℝ E) (0, s) (oK k)‖ ≤
        3 * (C₂ * N.epsilon) :=
    cAB _ (by positivity) (id4 k)
  have htwo : ‖iteratedFDeriv ℝ 2 E (0, s)‖ ≤ 9 * C₂ * N.epsilon := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    have h := cAB
      (fderiv ℝ (fderiv ℝ E) (0, s))
      (show 0 ≤ 3 * (C₂ * N.epsilon) by positivity) id5
    nlinarith
  change ‖iteratedFDeriv ℝ r E (0, s)‖ ≤ _
  interval_cases r <;> nlinarith
end PoincareMT.d9
end
section
open Set Manifold
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem lFa {r : ℝ}
    (hr : 0 < r) (hrN : r < N.epsilon⁻¹) {x : M} (hx : x ∉ N.bTF r) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * r) ≤
      g.edist N.center x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hcenter := (N.aDr N.center).mp N.aay
  by_contra h
  have hdist : Manifold.riemannianEDist (𝓡 3) N.center x <
      ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * r) := lt_of_not_ge h
  obtain ⟨γ, hγ0, hγ1, hγ, uj, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hdist (show (0 : ℝ) < 1 by norm_num)
  have hleft : -N.epsilon⁻¹ < -r := neg_lt_neg hrN
  have hstart : γ 0 ∈ N.region (-r) r := by
    rw [hγ0]
    exact ⟨hcenter.1, hcenter.2 ▸ neg_lt_zero.mpr hr, hcenter.2 ▸ hr⟩
  have hout : γ 1 ∉ N.cO '' (univ ×ˢ Icc (-r) r) := by
    rw [hγ1]
    exact hx
  obtain ⟨t, ht, o7, fq, -⟩ := N.dCd
    (show (0 : ℝ) ≤ 1 by norm_num) hleft hrN hγ.continuous.continuousOn hstart hout
  have hax := N.fTj ht.1.le hγ o7
  have hvalue : |(N.dD (γ t)).2 -
      (N.dD (γ 0)).2| = r := by
    rw [hγ0, hcenter.2, sub_zero]
    rcases fq with hneg | hpos
    · rw [hneg, abs_neg, abs_of_pos hr]
    · rw [hpos, abs_of_pos hr]
  rw [hvalue] at hax
  have hmono : g.pathELength γ 0 t ≤ g.pathELength γ 0 1 :=
    Manifold.pathELength_mono le_rfl ht.2
  exact (not_lt_of_ge (hax.trans hmono)) uj
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
open Poincare.Riemannian.ayY
namespace PoincareMT.d9
variable {M : Type*} [MetricSpace M] [Qj M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qh M] [Qi M] {g : RiemannianMetric 3 M}
theorem whM (N : d9 g)
    (hN : N.epsilon ≤ 1 / (4 * a7X * (2 * Real.pi + 2)))
    {x : M} (hx : x ∈ N.carrier) {σ : ℝ} (hσ : |σ| = 1)
    (mJ : (N.dD x).2 = σ / (2 * N.epsilon))
    {y : M} (hy : y ∈ N.lK) :
    (2 * Real.pi + 2) * N.scale < (g.edist x y).toReal := by
  have hC : 0 < a7X := dnA
  have hε := N.epsilon_pos
  have hr := N.iO
  have hroot : (1 / 2 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith [N.aiJ])
    nlinarith [Real.sqrt_nonneg (1 - N.epsilon), N.aiJ]
  have hεbound := (le_div_iff₀ (show 0 <
    4 * a7X * (2 * Real.pi + 2) by positivity)).mp hN
  have hnum : a7X * N.epsilon * (2 * Real.pi + 2) ≤ 1 / 4 := by
    nlinarith
  have abK := mul_le_mul_of_nonneg_right hnum hr.le
  have ae6C := mul_le_mul_of_nonneg_left hroot hr.le
  have hstrict : (2 * Real.pi + 2) * N.scale <
      N.scale * Real.sqrt (1 - N.epsilon) / (a7X * N.epsilon) := by
    apply (lt_div_iff₀ (mul_pos hC hε)).mpr
    nlinarith
  exact hstrict.trans_le (N.lFJ hx hσ mJ hy)
theorem jLp (N : d9 g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    (hN : N.epsilon ≤ 1 / (4 * a7X * (2 * Real.pi + 2)))
    {A : Set M} (hA : IsOpen A) (cW : frontier A = N.lK)
    {γ : ℝ → M} {L : ℝ} (hγ : ces γ (Icc 0 L))
    (hout : γ L ∉ A) (hstart : γ 0 ∈ N.carrier)
    (cg5 : |(N.dD (γ 0)).2| ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 L) (hmem : γ t ∈ N.carrier)
    {σ : ℝ} (hσ : |σ| = 1)
    (mJ : (N.dD (γ t)).2 = σ / (2 * N.epsilon)) : γ t ∉ A := by
  intro lU
  have hbound : ∀ y ∈ frontier A, dist (γ 0) y ≤ (2 * Real.pi + 2) * N.scale := by
    intro y hy
    rw [hdist]
    exact N.toReal_edist_central_sphere_le_of_abs_axis_le_one hstart (cW ▸ hy) cg5
  obtain ⟨y, hy, hdy⟩ := hγ.sDs hA hout hbound ht lU
  rw [cW] at hy
  have cGh := N.whM hN hmem hσ mJ hy
  rw [← hdist] at cGh
  linarith [ht.1]
theorem whG (N : d9 g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    (hN : N.epsilon ≤ 1 / (4 * a7X * (2 * Real.pi + 2)))
    {A B : Set M} (hA : IsOpen A) (cW : frontier A = N.lK)
    (kF :
      (N.region (-N.epsilon⁻¹) 0 ⊆ A ∧ N.region 0 N.epsilon⁻¹ ⊆ B) ∨
      (N.region (-N.epsilon⁻¹) 0 ⊆ B ∧ N.region 0 N.epsilon⁻¹ ⊆ A))
    {γ : ℝ → M} {L : ℝ} (hγ : ces γ (Icc 0 L))
    (hout : γ L ∉ A) (hstart : γ 0 ∈ N.carrier)
    (cg5 : |(N.dD (γ 0)).2| ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 L) (hmem : γ t ∈ N.carrier)
    {σ : ℝ} (hσ : |σ| = 1)
    (mJ : (N.dD (γ t)).2 = σ / (2 * N.epsilon)) :
    (N.region (-N.epsilon⁻¹) 0 ⊆ A ∧ N.region 0 N.epsilon⁻¹ ⊆ B ∧ σ = 1) ∨
    (N.region (-N.epsilon⁻¹) 0 ⊆ B ∧ N.region 0 N.epsilon⁻¹ ⊆ A ∧ σ = -1) := by
  have abY := N.jLp hdist hN hA cW
    hγ hout hstart cg5 ht hmem hσ mJ
  have hε := N.epsilon_pos
  have hpos : 0 < 1 / (2 * N.epsilon) := by positivity
  have hsign : σ = 1 ∨ σ = -1 := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hσ
  have jU := (N.aa3 _ hmem).2
  rcases kF with ⟨hneg, jLq⟩ | ⟨hneg, jLq⟩
  · refine Or.inl ⟨hneg, jLq, ?_⟩
    rcases hsign with hsign | hsign
    · exact hsign
    · exfalso
      apply abY (hneg ⟨hmem, jU.1, ?_⟩)
      rw [mJ, hsign]
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  · refine Or.inr ⟨hneg, jLq, ?_⟩
    rcases hsign with hsign | hsign
    · exfalso
      apply abY (jLq ⟨hmem, ?_, jU.2⟩)
      simpa only [mJ, hsign] using hpos
    · exact hsign
end PoincareMT.d9
end
section
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aaI
open abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem mnt
    (n q l : ℕ) (c : ℝ) (hc : 0 ≤ c) (K : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j)
    {a : ℝ} (ha : 0 < a) (b A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g)
        (e : OrthonormalBasis (Fin n) ℝ (Qa ℝ (Fin n)))
        (x : Qa ℝ (Fin n)),
        ‖g.jd x‖ ≤ b →
        (∀ v, a * ‖v‖ ^ 2 ≤ g.jd x v v) →
        (∀ v, g.cV x v ≤ c * ‖v‖) →
        (∀ s ≤ l + q, D.aah s x ≤ K s) →
        (∀ j, 1 ≤ j → j ≤ q → ‖iteratedFDeriv ℝ j g.jd x‖ ≤ A ^ j) →
        ∀ j ≤ q, ∀ J : Fin (4 + l) → Fin n,
          ‖iteratedFDeriv ℝ j (bTU D l (fun i => e (J i))) x‖ ≤ C := by
  cases q with
  | zero =>
      obtain ⟨C, hC, hbound⟩ := qkh
        n 0 l c hc K (fun _ => 0) hK
      exact ⟨C, hC, fun g D e x _ _ hm kq _ =>
        hbound g D e x hm kq (fun j hj => by omega)⟩
  | succ q =>
      obtain ⟨G, hG, hΓ⟩ := ppz
        (E := Qa ℝ (Fin n)) q ha b A hA
      obtain ⟨C, hC, hbound⟩ := qkh
        n (q + 1) l c hc K (fun _ => G) hK
      refine ⟨C, hC, ?_⟩
      intro g D e x hnorm hell hm kq qO
      apply hbound g D e x hm kq
      intro j hj i k u
      have h := (qki
        (g.afL x) (g.akx x) e k j u (e i)).trans
        (hΓ g.jd x (g.afL x)
          hnorm hell qO j (by omega) u (e i))
      simpa only [e.norm_eq_one, mul_one] using h
theorem zmw
    (n q l : ℕ) (c : ℝ) (hc : 0 ≤ c) (K : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j)
    {a : ℝ} (ha : 0 < a) (b A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g)
        (e : OrthonormalBasis (Fin n) ℝ (Qa ℝ (Fin n)))
        (x : Qa ℝ (Fin n)),
        ‖g.jd x‖ ≤ b →
        (∀ v, a * ‖v‖ ^ 2 ≤ g.jd x v v) →
        (∀ v, g.cV x v ≤ c * ‖v‖) →
        (∀ s ≤ l + (q + 1), D.aah s x ≤ K s) →
        (∀ j, 1 ≤ j → j ≤ q → ‖iteratedFDeriv ℝ j g.jd x‖ ≤ A ^ j) →
        ∀ J : Fin (4 + l) → Fin n,
          ‖iteratedFDeriv ℝ (q + 1) (bTU D l (fun i => e (J i))) x‖ ≤
            C * (1 + ‖iteratedFDeriv ℝ (q + 1) g.jd x‖) := by
  obtain ⟨C, hC, kq⟩ := mnt
    n q l c hc K hK ha b A hA
  obtain ⟨C', hC', bl8⟩ := mnt
    n q (l + 1) c hc K hK ha b A hA
  obtain ⟨G, hG, hΓ⟩ := zmx
    (E := Qa ℝ (Fin n)) q ha b A hA
  let S : ℝ := ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  refine ⟨n * C' + n * (4 + l) * (G * C * S), by positivity, ?_⟩
  intro g D e x hnorm hell hm hKx qO J
  let T : ℝ := 1 + ‖iteratedFDeriv ℝ (q + 1) g.jd x‖
  have hT : 1 ≤ T := le_add_of_nonneg_right (norm_nonneg _)
  have hT0 : 0 ≤ T := le_trans zero_le_one hT
  have nW := kq g D e x hnorm hell hm (fun s hs => hKx s (by omega)) qO
  have hnext := bl8 g D e x hnorm hell hm (fun s hs => hKx s (by omega)) qO
  have hΓx (j : ℕ) (hj : j ≤ q) (i k : Fin n) (u : Qa ℝ (Fin n)) :
      ‖iteratedFDeriv ℝ j (fun y =>
        e.repr (aaZ g.jd y u (e i)) k) x‖ ≤
          (G * T) * ‖u‖ := by
    have h := (qki
      (g.afL x) (g.akx x) e k j u (e i)).trans
      (hΓ g.jd x (g.afL x)
        hnorm hell qO j hj u (e i))
    simpa only [e.norm_eq_one, mul_one] using h
  have h := qkg D e l q
    (fun _ => G * T) (fun _ => C) (fun _ => C') x hΓx nW (hnext q le_rfl) J
  have ad7 : bB8 q (fun _ => G * T) (fun _ => C) =
      (G * C * S) * T := by
    simp only [bB8, abs_of_nonneg (mul_nonneg hG hT0),
      abs_of_nonneg hC, ← Finset.sum_mul, S]
    ring
  rw [ad7, abs_of_nonneg hC'] at h
  apply h.trans
  change (n : ℝ) * C' + n * (4 + l) * (G * C * S * T) ≤
    (n * C' + n * (4 + l) * (G * C * S)) * T
  have : 0 ≤ (n : ℝ) * C' := mul_nonneg (Nat.cast_nonneg _) hC'
  nlinarith
end PoincareMT.aaI
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
variable {n : ℕ} {a b : ℝ} {S : auw n a b}
theorem wj4
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    (hcomplete : G.f9.aio (G.m4.w9 0))
    {K : Set G.f9.carrier} (hK : Qo K)
    (C : ℕ → d5.{u} n) {J : ℕ → Set ℝ}
    (F : ∀ k, bY n (C k).carrier (J k))
    (e : ∀ k, (S.carrier k).carrier ≃ₘ⟮𝓡 n, 𝓡 n⟯ (C k).carrier)
    {s t : ℝ} (hst : s ≤ t)
    (d7 : ∀ᶠ k in atTop, ∀ (x : (S.carrier k).carrier)
      (v w : Qc (𝓡 n) x),
        ((S.flow k).w9 0).inner x v w = ((F k).metric s).inner (e k x)
          (mfderiv (𝓡 n) (𝓡 n) (e k) x v) (mfderiv (𝓡 n) (𝓡 n) (e k) x w))
    (htime : ∀ᶠ k in atTop, Icc s t ⊆ interior (J k))
    (m5 : ∀ᶠ k in atTop, ∀ u ∈ Icc s t, ∀ x : (C k).carrier,
      ∀ v : Qc (𝓡 n) x, 0 ≤ ((F k).connection u).e4 x v v) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
      ((F (G.subsequence k)).metric t).edist
        (e (G.subsequence k) (S.flow (G.subsequence k)).base)
        (e (G.subsequence k) (((G.embedding k).toFun (0, x)).2)) ≤ ENNReal.ofReal R := by
  obtain ⟨R, hR, hbound⟩ :=
    G.iCJ hzero hzero hcomplete hK
  refine ⟨R, hR, ?_⟩
  filter_upwards [hbound,
    G.ahP.tendsto_atTop.eventually d7,
    G.ahP.tendsto_atTop.eventually htime,
    G.ahP.tendsto_atTop.eventually m5] with k hk hm ht m5
  intro x hx
  have hsource := hk (mem_image_of_mem (fun y => ((G.embedding k).toFun (0, y)).2) hx)
  change ((S.flow (G.subsequence k)).w9 0).edist
    (S.flow (G.subsequence k)).base (((G.embedding k).toFun (0, x)).2) <
      ENNReal.ofReal R at hsource
  rw [RiemannianMetric.cN0 _ _ (e (G.subsequence k)) hm] at hsource
  exact ((F (G.subsequence k)).c2c ht
    (e (G.subsequence k) (S.flow (G.subsequence k)).base) R
    ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
    (fun u hu y _ v => m5 u hu y v) hsource).le
end PoincareMT.adL
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
section ibw
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem uTs {J : Set ℝ} (F : bY n M J)
    (hn : 0 < n) (t : ℝ) (ht : t ∈ J) (x : M)
    (hmin : ∀ y : M,
      (F.connection t).aF x ≤ (F.connection t).aF y) :
    (2 / (n : ℝ)) * ((F.connection t).aF x) ^ 2 ≤
      (F.connection t).laplacian (F.connection t).aF x +
        2 * (F.connection t).z6 x := by
  have hL := (F.connection t).eIN
    ((F.atH t ht).contMDiffAt (x := x))
    (Filter.Eventually.of_forall hmin)
  have hR := (F.connection t).ibx x
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv : ((F.connection t).aF x) ^ 2 / (n : ℝ) ≤
      (F.connection t).z6 x := (div_le_iff₀ hnR).mpr (by nlinarith)
  calc
    (2 / (n : ℝ)) * ((F.connection t).aF x) ^ 2 =
        2 * (((F.connection t).aF x) ^ 2 / (n : ℝ)) := by ring
    _ ≤ _ := by linarith
theorem oI7 [CompactSpace M] {a b : ℝ}
    (F : bY n M (Set.Ico a b)) (hab : a < b) (hn : 0 < n)
    (r0 : ℝ) (hr0 : r0 < 0)
    (oC : ∀ x : M, r0 ≤ (F.connection a).aF x) :
    ∀ t ∈ Set.Ico a b, ∀ x : M,
      r0 / (1 - 2 * r0 * (t - a) / (n : ℝ)) ≤
        (F.connection t).aF x := by
  exact uTt hab hn hr0
    (fun t x ↦ (F.connection t).aF x)
    (fun t x ↦ (F.connection t).laplacian (F.connection t).aF x +
      2 * (F.connection t).z6 x)
    F.bAa.continuousOn
    F.dQG
    (F.uTs hn) oC
end ibw
theorem uRt
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    [CompactSpace M] {a b : ℝ}
    (F : bY 3 M (Set.Ico a b)) (ha : 0 ≤ a) (hab : a < b)
    (oC : ∀ x : M, -6 / (1 + 4 * a) ≤ (F.connection a).aF x) :
    ∀ t ∈ Set.Ico a b, ∀ x : M,
      -6 / (1 + 4 * t) ≤ (F.connection t).aF x := by
  have hda : 0 < 1 + 4 * a := by positivity
  have hr0 : -6 / (1 + 4 * a) < 0 := div_neg_of_neg_of_pos (by norm_num) hda
  have h := F.oI7 hab (by norm_num) _ hr0 oC
  intro t ht x
  have hdt : 0 < 1 + 4 * t := by linarith [ht.1]
  have oA : (-6 / (1 + 4 * a)) /
      (1 - 2 * (-6 / (1 + 4 * a)) * (t - a) / (3 : ℝ)) = -6 / (1 + 4 * t) := by
    have hden : 1 - 2 * (-6 / (1 + 4 * a)) * (t - a) / (3 : ℝ) =
        (1 + 4 * t) / (1 + 4 * a) := by
      field_simp
      ring
    rw [hden]
    field_simp [ne_of_gt hda, ne_of_gt hdt]
  simpa only [Nat.cast_ofNat, oA] using h t ht x
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
noncomputable def clR (n m : ℕ) : ℝ :=
  2 * (n : ℝ) * (cHU m : ℝ) * (m + 1 : ℕ) +
    2 * (m + 4 : ℕ) * (n : ℝ) ^ (m + 6)
theorem uVs (n m : ℕ) :
    0 ≤ clR n m := by
  unfold clR
  positivity
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency true
namespace PoincareMT
theorem u29 {v epsilon : ℝ} (hv : 0 ≤ v) (hepsilon : 0 < epsilon) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ w : ℝ, v ≤ (1 + eta) ^ 2 * w → v ≤ w + epsilon := by
  let eta := min 1 (epsilon / (4 * (v + 1)))
  have hden : 0 < 4 * (v + 1) := by positivity
  have jh : 0 < eta := lt_min zero_lt_one (div_pos hepsilon hden)
  have cQ : eta ≤ 1 := min_le_left _ _
  have aed : 4 * eta * (v + 1) ≤ epsilon := by
    have := (le_div_iff₀ hden).mp (min_le_right 1 (epsilon / (4 * (v + 1))))
    dsimp [eta]
    nlinarith
  refine ⟨eta, jh, fun w hbound => ?_⟩
  by_cases abo : v ≤ w
  · linarith
  have hwv : w ≤ v := (lt_of_not_ge abo).le
  have xg : 0 < (1 + eta) ^ 2 := sq_pos_of_pos (by linarith)
  have hw : 0 ≤ w := by nlinarith
  have aek : eta ^ 2 ≤ eta := by nlinarith
  have hsqw : eta ^ 2 * w ≤ eta * w := mul_le_mul_of_nonneg_right aek hw
  have hmul : eta * w ≤ eta * v := mul_le_mul_of_nonneg_left hwv jh.le
  nlinarith
theorem u3a
    {T : ℝ} (width : Set.Icc (0 : ℝ) T → ℝ) (s : Set.Icc (0 : ℝ) T)
    (hs : 0 ≤ width s)
    (xg : ∀ eta : ℝ, 0 < eta → ∃ delta : ℝ, 0 < delta ∧
      ∀ t : Set.Icc (0 : ℝ) T, s.1 - delta < t.1 → t.1 < s.1 →
        width s ≤ (1 + eta) ^ 2 * width t) :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ t : Set.Icc (0 : ℝ) T, s.1 - delta < t.1 → t.1 < s.1 →
        width s ≤ width t + epsilon := by
  intro epsilon hepsilon
  obtain ⟨eta, jh, bgT⟩ := u29 hs hepsilon
  obtain ⟨delta, hdelta, hbound⟩ := xg eta jh
  exact ⟨delta, hdelta, fun t ht hts => bgT (width t) (hbound t ht hts)⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem u1X
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    (B : aGH)
    (A : baw D W P K C H B)
    {q : aGf}
    {S : Set.Icc (0 : ℝ) T}
    {s : Set.Icc (0 : ℝ) T}
    {hS : S.1 ∈ D.flow.lG}
    {hpost : Nonempty (D.flow.slice S.1).carrier}
    {hdelta : D.flow.parameters.delta S.1 <
      bST D.flow.aj5}
    {hh : D.flow.parameters.h S.1 <
      bSU D.flow.aj5}
    {eta : ℝ} (jh : 0 < eta)
    (E : gw3 B A q S s hS hpost hdelta hh eta jh)
    (ag7 : b5R.{u} q)
    (fCN : ∀ (F : Jc abk
        (yW (M := (P.component s).carrier.carrier))),
      a0w F →
      bLY q (P.component s).basepoint E.pre.alpha F →
      ∃ G : Jc abk
        (yW (M := (H.aEw S hS hpost).child.carrier.carrier)),
        a0w G ∧
          bLY q (H.aEw S hS hpost).child.basepoint
            E.post.alpha G ∧
          G.Homotopic (E.loop.map.comp F)) :
    bdN q E.post.metric
        (H.aEw S hS hpost).child.basepoint E.post.alpha ≤
      (1 + eta) ^ 2 *
        bdN q E.pre.metric (P.component s).basepoint E.pre.alpha := by
  let u1Y : ff9 q E.pre.metric
      (P.component s).basepoint E.pre.alpha :=
    ag7.esq (M := (P.component s).carrier.carrier) E.pre.metric
      (P.component s).compact
      (P.component s).connected (P.component s).basepoint
      E.pre.aRI E.pre.alpha
  let u1Z : ff9 q E.post.metric
      (H.aEw S hS hpost).child.basepoint E.post.alpha :=
    ag7.esq
      (M := (H.aEw S hS hpost).child.carrier.carrier) E.post.metric
      (H.aEw S hS hpost).child.compact
      (H.aEw S hS hpost).child.connected
      (H.aEw S hS hpost).child.basepoint E.post.aRI
      E.post.alpha
  let acg : ∀ F : Jc abk
      (yW (M := (P.component s).carrier.carrier)),
      a0w F → fNe E.pre.metric F := by
    intro F hF
    exact ag7.toaVC.family E.pre.metric
      (P.component s).compact F hF
  let lj4 : ∀ F : Jc abk
      (yW (M := (P.component s).carrier.carrier)),
      a0w F →
      icI E.post.metric (E.loop.map.comp F) := by
    intro F hF
    exact ag7.toaVC.ff5 E.post.metric
      (H.aEw S hS hpost).child.compact (E.loop.map.comp F) (by
        intro c
        exact E.ljZ (F c) (hF c))
  exact oMS
    (q := q) E.pre.metric E.post.metric (P.component s).basepoint
      (H.aEw S hS hpost).child.basepoint
    E.pre.alpha E.post.alpha E.f E.loop u1Y u1Z acg lj4
    (fun F hF => by
      intro c
      exact E.ljZ (F c) (hF c))
    fCN eta jh (fun _F _hF => E.oMu)
theorem u10
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    (B : aGH)
    (A : baw D W P K C H B)
    (aVL : aPQ.{u})
    {S : Set.Icc (0 : ℝ) T}
    {s : Set.Icc (0 : ℝ) T}
    {hS : S.1 ∈ D.flow.lG}
    {hpost : Nonempty (D.flow.slice S.1).carrier}
    {hdelta : D.flow.parameters.delta S.1 <
      bST D.flow.aj5}
    {hh : D.flow.parameters.h S.1 <
      bSU D.flow.aj5}
    {eta : ℝ} (jh : 0 < eta)
    (E : gw3 B A aVL.quotient S s hS hpost hdelta hh eta jh)
    (ag7 : b5R.{u} aVL.quotient)
    (u11 : ∀ (F : Jc abk
        (yW (M := (P.component s).carrier.carrier))),
      a0w F →
      bLY aVL.quotient (P.component s).basepoint E.pre.alpha F →
      bLY aVL.quotient
        (H.aEw S hS hpost).child.basepoint E.post.alpha
        (E.loop.map.comp F)) :
    bdN aVL.quotient E.post.metric
        (H.aEw S hS hpost).child.basepoint E.post.alpha ≤
      (1 + eta) ^ 2 *
        bdN aVL.quotient E.pre.metric
          (P.component s).basepoint E.pre.alpha := by
  apply u1X B A jh E ag7
  intro F hF lj5
  refine ⟨E.post.family, E.post.cQd, E.post.represents, ?_⟩
  exact (jz1
    (aVL.core (H.aEw S hS hpost).child.compact
      (H.aEw S hS hpost).child.connected
      (H.aEw S hS hpost).child.basepoint E.post.aRI)
    E.post.represents (E.loop.map.comp F)).mp (u11 F hF lj5)
theorem u12
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    (B : aGH)
    (A : baw D W P K C H B)
    (aVL : aPQ.{u})
    {S : Set.Icc (0 : ℝ) T}
    {s : Set.Icc (0 : ℝ) T}
    {hS : S.1 ∈ D.flow.lG}
    {hpost : Nonempty (D.flow.slice S.1).carrier}
    {hdelta : D.flow.parameters.delta S.1 <
      bST D.flow.aj5}
    {hh : D.flow.parameters.h S.1 <
      bSU D.flow.aj5}
    {eta : ℝ} (jh : 0 < eta)
    (E : gw3 B A aVL.quotient S s hS hpost hdelta hh eta jh)
    (ag7 : b5R.{u} aVL.quotient) :
    bdN aVL.quotient E.post.metric
        (H.aEw S hS hpost).child.basepoint E.post.alpha ≤
      (1 + eta) ^ 2 *
        bdN aVL.quotient E.pre.metric
          (P.component s).basepoint E.pre.alpha := by
  exact u10 B A aVL jh E
    ag7 E.oMv
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology unitInterval
universe u
namespace PoincareMT
theorem u1U
    (S : aPQ.{u})
    (B : aGH.{u})
    {M N : Type u}
    [Qb M] [Qd lQ M]
    [Qf (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    [Qb N] [Qd lQ N]
    [Qf (𝓡 3) ∞ N]
    [T2Space N] [SecondCountableTopology N]
    (dQY : Qo (Set.univ : Set M))
    (esD : IsConnected (Set.univ : Set M))
    (dBq : Qo (Set.univ : Set N))
    (d7J : IsConnected (Set.univ : Set N))
    (x : M) (z : N)
    (dBr : Subsingleton (HomotopyGroup.Pi 2 M x))
    (dnh : Subsingleton (HomotopyGroup.Pi 2 N z))
    (f : Jc M N)
    (smooth : Ql (𝓡 3) (𝓡 3) ∞ f)
    (L : bto f)
    (p : Path (f x) z)
    (lp : fNb p)
    (alpha : HomotopyGroup.Pi 2 (yW (M := M))
      (aky x))
    (beta : HomotopyGroup.Pi 2 (yW (M := N))
      (aky z))
    (aal : (S.core dQY esD x dBr).boE alpha ≠ 1)
    (hbij : Function.Bijective
      (aBg (n := 3) f (rfl : f x = f x)))
    (aam : bfF.map (B.transport 2) lp.loop
        (aBg (n := 2) L.map
          (L.caT (rfl : f x = f x)) alpha) = beta) :
    (S.core dBq d7J z dnh).boE beta ≠ 1 := by
  let lj6 : Subsingleton (HomotopyGroup.Pi 2 N (f x)) :=
    ⟨fun a b => by
      apply (jz2 (B.transport 2) p).1
      exact dnh.elim _ _⟩
  letI : Subsingleton (HomotopyGroup.Pi 2 N (f x)) := lj6
  let CM := S.core dQY esD x dBr
  let CN := S.core dBq d7J (f x) lj6
  let CNz := S.core dBq d7J z dnh
  have hα : alpha ≠ 1 := by
    intro h
    apply aal
    rw [h]
    exact CM.boE.map_one
  have u1V : aBg (n := 3) f (rfl : f x = f x)
      (1 : HomotopyGroup.Pi 3 M x) = 1 := by
    rw [au6.Topology.oMV 2 f x]
    exact (Poincare.Topology.daY 2 f x).map_one
  have u1W : aBg (n := 3) f (rfl : f x = f x)
      (CM.boE 1) = 1 := by
    rw [CM.boE.map_one]
    exact u1V
  have himage : aBg (n := 2) L.map
      (L.caT (rfl : f x = f x)) alpha ≠ 1 := by
    intro h
    have htarget : CN.boE
        (aBg (n := 2) L.map
          (L.caT (rfl : f x = f x)) alpha) = 1 := by
      rw [h]
      exact CN.boE.map_one
    have hnat := S.naturality dQY esD dBq d7J x (f x)
      dBr lj6 f smooth (rfl : f x = f x) L alpha
    have hzero : aBg (n := 3) f (rfl : f x = f x)
        (CM.boE alpha) = 1 := by
      rw [← hnat]
      exact htarget
    apply hα
    apply CM.boE.injective
    apply hbij.1
    exact hzero.trans u1W.symm
  have fCN : beta ≠ 1 := by
    intro h
    apply oMM (B.transport 2) lp.loop himage
    rw [aam, h]
  intro h
  apply fCN
  apply CNz.boE.injective
  rw [h]
  exact CNz.boE.map_one.symm
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qf (𝓡 3) ∞ M]
  {a b : ℝ}
theorem u2o
    (F : bY 3 M (Set.Icc a b))
    (hcompact : Qo (Set.univ : Set M)) (x₀ : M)
    (t : Set.Icc a b) : ∃ x : M,
    (F.connection t.1).aF x = aSJ F t.1 := by
  obtain ⟨x, _, hx⟩ := hcompact.exists_sInf_image_eq ⟨x₀, Set.mem_univ x₀⟩
    (F.atH t.1 t.2).continuous.continuousOn
  exact ⟨x, by simpa [aSJ] using hx.symm⟩
theorem u2p
    (F : bY 3 M (Set.Icc a b))
    (hcompact : Qo (Set.univ : Set M)) :
    Qq (fun t : Set.Icc a b => aSJ F t.1) := by
  have hscalar : Qm (fun p : ℝ × M =>
      (F.connection p.1).aF p.2) (Set.Icc a b ×ˢ Set.univ) :=
    F.bAa.continuousOn
  have hc : Qq (fun p : Set.Icc a b × M =>
      (F.connection p.1.1).aF p.2) :=
    hscalar.comp_continuous (f := fun p : Set.Icc a b × M => (p.1.1, p.2))
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.2, Set.mem_univ p.2⟩)
  change Continuous (fun t : Set.Icc a b =>
    sInf (Set.range (F.connection t.1).aF))
  simpa only [Set.image_univ] using
    (hcompact.continuous_sInf (f := fun t : Set.Icc a b =>
      (F.connection t.1).aF) hc)
noncomputable def lkb
    {A : l5.{u}} (C : aAY A)
    {q : aGf} (slice : b05 q C)
    (hab : a < b) (F : bY 3 C.carrier.carrier (Set.Icc a b)) :
    bLt C.carrier.carrier a b where
  cPM := hab.le
  flow := F
  compact := C.compact
  hausdorff := inferInstance
  eK6 := inferInstance
  family := slice.family
  cQd := slice.cQd
theorem u2q
    {A : l5.{u}} (C : aAY A)
    (S : aPQ.{u}) (slice : b05 S.quotient C)
    {T : ℝ}
    (ag7 : aVC.{u}) {aoN : aLi.{u}}
    (ari : a1z ag7 aoN)
    (aPI : bR3.{u})
    (bAs : daU ag7 aPI ari)
    (F : bY 3 C.carrier.carrier (Set.Icc a b))
    (width : Set.Icc (0 : ℝ) T → ℝ) (events : Set ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hJ : Disjoint events (Set.Ioc a b))
    (oT : ∀ s : Set.Icc a b,
      width ⟨s.1, ⟨ha.trans s.2.1, s.2.2.trans hb⟩⟩ =
        bhh (lkb C slice hab F) s) :
    Nonempty (jzR ag7 ari F width events
      (a := a) (b := b) (T := T)) :=
  u2h C S slice ag7 ari aPI bAs F width events
    ha hab hb hJ (lkb C slice hab F) rfl rfl
    (u2o F C.compact C.basepoint)
    (u2p F C.compact) oT
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Generalized.asS
theorem u6R
    (jo : kD.{u}) (n : ℕ)
    (j5 : aaM.{u} n)
    (acC : avd.{u} n) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 2 ∧
      ∀ (X : Type u) [Qb X] (time : X → ℝ)
        (I : mO) (G : wN n X time I)
        (T : ℝ) (x : (G.slices T).Point) (r : ℝ) (K : mO)
        (C : Type u) [Qb C]
        [Qd (Qa ℝ (Fin n)) C] [Qf (𝓡 n) ∞ C]
        [T2Space C] [SecondCountableTopology C]
        (B : byh G T x r K C),
        Qo (closure ((G.slices T).abN.ball x r)) →
        ∀ (_D : fgt G.wC)
          (tau : ℝ) (y : G.Point) (p : zH G T 0 tau x.val y)
          (R : agU G p)
          (E : ahK G R.curve (nU 0 tau)
            R.zP)
          (epsilon : ℝ), 0 < epsilon → epsilon ≤ oB →
          ∀ S : ℝ, 0 ≤ S → S ≤ Real.sqrt tau →
          S ≤ Real.sqrt epsilon * r →
          Real.sqrt (G.e9.q8.inner (R.curve 0)
            (R.zP 0) (R.zP 0)) ≤
              1 / (4 * Real.sqrt epsilon) →
          (∀ s ∈ Set.Ioo 0 S,
            aCy G R E s (R.zP s) = 0) →
          ∃ L : ℝ → (G.oZ.interval K).Point × C,
            Qe 𝓘(ℝ) (gI n) ∞ L (Set.Icc 0 S) ∧
            ∀ s ∈ Set.Icc 0 S,
              B.embedding.tol9 (L s) = R.curve s ∧
              (G.slices T).abN.edist x (B.aSP (L s).2) ≤
                ENNReal.ofReal (5 * r / 12) ∧
              B.aSP (L s).2 ∈ (G.slices T).abN.ball x (r / 2) := by
  obtain ⟨oB, aQs, dQ9, bWB⟩ :=
    u6t jo n j5 acC
  refine ⟨oB, aQs, dQ9, ?_⟩
  intro X _ time I G T x r K C _ _ _ _ _ B hcompact D tau y p R E epsilon
    hepsilon bIr S hS cRm hSr hq aCz
  have hr := B.radius_pos
  let : Bundle.RiemannianBundle
      (Qc (𝓡 n) : (G.slices T).Point → Type _) :=
    ⟨(G.slices T).abN.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qc (𝓡 n) : (G.slices T).Point → Type _) :=
    ⟨⟨(G.slices T).abN.inner,
      (G.slices T).abN.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : PseudoEMetricSpace (G.slices T).Point :=
    .ofRiemannianMetric (𝓡 n) (G.slices T).Point
  have hball (a : ℝ) : (G.slices T).abN.ball x a =
      Metric.eball x (ENNReal.ofReal a) := by
    ext z
    change edist x z < _ ↔ edist z x < _
    rw [edist_comm x z]
  let U := B.aSP ⁻¹' (G.slices T).abN.ball x (r / 2)
  let A := B.aSP ⁻¹' Metric.closedEBall x (ENNReal.ofReal (5 * r / 12))
  have hU : IsOpen U := by
    dsimp only [U]
    rw [hball]
    exact Metric.isOpen_eball.preimage B.d7Q.continuous
  have cQ : ENNReal.ofReal (5 * r / 12) < ENNReal.ofReal (r / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have kL : Metric.closedEBall x (ENNReal.ofReal (5 * r / 12)) ⊆
      (G.slices T).abN.ball x r := by
    rw [hball]
    intro z hz
    exact (Metric.mem_closedEBall.mp hz).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))
  have hAcompact : Qo A :=
    B.d7Q.isInducing.isCompact_preimage'
      (hcompact.of_isClosed_subset Metric.isClosed_closedEBall (kL.trans subset_closure))
      (by rw [B.da4]; exact kL)
  have hAU : A ⊆ U := by
    intro c hc
    change B.aSP c ∈ (G.slices T).abN.ball x (r / 2)
    rw [hball]
    exact (Metric.mem_closedEBall.mp hc).trans_lt cQ
  have apn : x ∈ (G.slices T).abN.ball x r := by
    rw [hball]
    exact Metric.mem_eball_self (ENNReal.ofReal_pos.mpr hr)
  obtain ⟨c, hc⟩ := B.da4.symm ▸ apn
  let q : (G.oZ.interval K).Point × C := (⟨T, B.aKG⟩, c)
  have hcA : c ∈ A := by
    change edist (B.aSP c) x ≤ _
    rw [hc, edist_self]
    exact bot_le
  have hsub : Icc 0 S ⊆ nU 0 tau := by
    intro s hs
    exact ⟨by simpa only [Real.sqrt_zero] using hs.1, hs.2.trans cRm⟩
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS⟩
  have hR0 : R.curve 0 = x.val := by
    simpa only [zero_pow (by decide : 2 ≠ 0), p.aTy] using R.agrees 0 (hsub h0)
  have hzero : R.curve 0 = B.embedding.tol9 q := by
    rw [hR0, B.based c, hc]
  have htime (s : ℝ) (hs : s ∈ Icc 0 S) :
      G.e9.rW (R.curve s) ∈ K.domain := by
    rw [R.ay6 s (hsub hs), B.dQ7]
    have aek : s ^ 2 ≤ epsilon * r ^ 2 := by
      simpa only [mul_pow, Real.sq_sqrt hepsilon.le] using
        pow_le_pow_left₀ hs.1 (hs.2.trans hSr) 2
    have he := mul_le_mul_of_nonneg_right (bIr.trans dQ9) (sq_nonneg r)
    constructor <;> nlinarith [sq_nonneg s, sq_nonneg r]
  have crW (b : ℝ) (hb : b ∈ Ioc 0 S)
      (hprefix : ∀ s ∈ Icc 0 b,
        R.curve s ∈ B.embedding.tol9 '' (univ ×ˢ U)) :
      R.curve b ∈ B.embedding.tol9 '' (univ ×ˢ A) := by
    let : Nonempty ((G.oZ.interval K).Point × C) := ⟨q⟩
    let L := fun s => Function.invFun B.embedding.tol9 (R.curve s)
    have hL (s : ℝ) (hs : s ∈ Icc 0 b) : B.embedding.tol9 (L s) = R.curve s := by
      apply Function.invFun_eq
      obtain ⟨z, _, hz⟩ := hprefix s hs
      exact ⟨z, hz⟩
    have kF (s : ℝ) (hs : s ∈ Icc 0 b) :
        B.aSP (L s).2 ∈ (G.slices T).abN.ball x (r / 2) := by
      obtain ⟨z, hz, hez⟩ := hprefix s hs
      have hLz : L s = z := B.embedding.embedding.injective ((hL s hs).trans hez.symm)
      rw [hLz]
      exact hz.2
    have hd := bWB X time I G T x r K C B hcompact D tau y p R E epsilon
      hepsilon bIr b hb.1 (hb.2.trans cRm) (hb.2.trans hSr) hq
      (fun s hs => aCz s ⟨hs.1, hs.2.trans_le hb.2⟩) L hL kF
    refine ⟨L b, ⟨mem_univ _, ?_⟩, hL b ⟨hb.1.le, le_rfl⟩⟩
    change edist (B.aSP (L b).2) x ≤ _
    rw [edist_comm]
    exact hd
  have hK : IsCompact K.domain := by rw [B.dQ7]; exact isCompact_Icc
  obtain ⟨L, _, hLs, hL⟩ := u6P G
    (G.oZ.interval K) B.embedding B.metric hK hU hAcompact hAU q hcA hS R.curve
    (R.smooth.mono (hsub.trans R.adn)) hzero htime crW
  refine ⟨L, hLs, ?_⟩
  intro s hs
  refine ⟨(hL s hs).1, ?_, hAU (hL s hs).2⟩
  change edist x (B.aSP (L s).2) ≤ _
  rw [edist_comm]
  exact (hL s hs).2
end PoincareMT.Generalized.asS
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
theorem wrd
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    [Qj M]
    (g : RiemannianMetric n M) (hc : mC g) (p : M)
    (mK : ∀ a : ℝ, 0 < a → ∀ α β : ℝ → M,
      α 0 = p → β 0 = p →
      (∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a,
        g.edist (α s) (α t) = ENNReal.ofReal |s - t|) →
      (∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a,
        g.edist (β s) (β t) = ENNReal.ofReal |s - t|) →
      ∀ s ∈ Icc (0 : ℝ) a,
        (s / a) ^ 2 * (g.edist (α a) (β a)).toReal ^ 2 ≤
          (g.edist (α s) (β s)).toReal ^ 2)
    (m : ℕ) (x : Fin m → ℕ → M)
    (alQ : ∀ j, Tendsto (fun i => (g.edist p (x j i)).toReal) atTop atTop) :
    ∃ ray : Fin m → ℝ → M, (∀ j, ray j 0 = p) ∧
      (∀ j s, 0 ≤ s → ∀ t, 0 ≤ t →
        g.edist (ray j s) (ray j t) = ENNReal.ofReal |s - t|) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j,
        Tendsto (fun i => (g.edist (x j (σ i))
          (ray j ((g.edist p (x j (σ i))).toReal))).toReal /
            (g.edist p (x j (σ i))).toReal) atTop (𝓝 0) := by
  induction m with
  | zero =>
    refine ⟨fun j => Fin.elim0 j, ?_, ?_, id, strictMono_id, ?_⟩ <;> intro j <;> exact Fin.elim0 j
  | succ m ih =>
    obtain ⟨wre, cAQ, jfc, σ₀, hσ₀, g6K⟩ :=
      g.pjd hc p (x 0)
        (alQ 0) mK
    obtain ⟨rays, aUI, dTz, σ₁, hσ₁, h3B⟩ :=
      ih (fun j i => x j.succ (σ₀ i))
        (fun j => (alQ j.succ).comp hσ₀.tendsto_atTop)
    refine ⟨Fin.cases wre rays, ?_, ?_, σ₀ ∘ σ₁, hσ₀.comp hσ₁, ?_⟩
    · intro j
      exact Fin.cases cAQ aUI j
    · intro j
      exact Fin.cases jfc dTz j
    · intro j
      refine Fin.cases ?_ (fun k => h3B k) j
      exact g6K.comp hσ₁.tendsto_atTop
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qs M]
  {g : RiemannianMetric n M}
omit [T3Space M] [Qs M] in
theorem wqP (D : aO g)
    {f : M → ℝ} {x : M} {W : Set M} (hW : W ∈ 𝓝 x)
    (zO : ∀ y ∈ W, |f x - f y| ≤ (g.edist x y).toReal)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x) :
    g.cV x (D.gradient f x) ≤ 1 := by
  apply (D.cq9 f x zero_le_one).mpr
  intro v
  obtain ⟨δ, hδ, _, γ, hγ, hp, hv⟩ := g.enw x v
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := by constructor <;> linarith
  have hγd := (hγ.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds h0)).mdifferentiableAt
    (by norm_num : (1 : ℕ∞ω) ≠ 0)
  subst x
  have lC := mdifferentiableAt_extChartAt (I := 𝓡 n) (mem_chart_source _ (γ 0))
  have heq := congrArg (fun L => L 1) (mfderiv_comp 0 lC hγd)
  rw [mfderiv_eq_fderiv] at heq
  change deriv (fun t => extChartAt (𝓡 n) (γ 0) (γ t)) 0 = _ at heq
  rw [hv.deriv, mfderiv_extChartAt_self] at heq
  change v = mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ 0 1 at heq
  have hd := (hf.hasMFDerivAt.comp 0 hγd.hasMFDerivAt).hasFDerivAt.hasDerivAt
  change HasDerivAt (fun t => f (γ t))
    (mvfderiv (𝓡 n) f (γ 0) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ 0 1)) 0 at hd
  rw [← heq] at hd
  have hnorm := (hγ.bVJ h0 rfl hv).symm
  rw [← heq] at hnorm
  simp only [one_mul]
  apply hd.le_of_lip' (C := g.cV (γ 0) v) (Real.sqrt_nonneg _)
  filter_upwards [isOpen_Ioo.mem_nhds h0, hγd.continuousAt.preimage_mem_nhds hW] with t ht htW
  have hdist := hγ.gmi h0 rfl hv ht
  rw [hnorm] at hdist
  have be0 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hdist
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (show 0 ≤ g.cV (γ 0) v from Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (abs_nonneg _)] at be0
  simpa only [Real.norm_eq_abs, sub_zero, abs_sub_comm] using (zO (γ t) htW).trans be0
theorem wqQ (D : aO g)
    {f : M → ℝ} {x : M} {W : Set M} (hW : W ∈ 𝓝 x)
    (hf : ∀ y ∈ W, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f y)
    {δ : ℝ} (hδ : 0 < δ)
    (atI : ∀ r : ℝ, 0 < r → r < δ → ∃ y : M,
      (g.edist x y).toReal = r ∧ f y = f x - r) :
    1 ≤ g.cV x (D.gradient f x) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  by_contra h
  obtain ⟨C, ckB, hC1⟩ := exists_between (lt_of_not_ge h)
  have hC0 : 0 < C := (Real.sqrt_nonneg _).trans_lt ckB
  let K : ℝ≥0 := ⟨C, hC0.le⟩
  have hxW := mem_of_mem_nhds hW
  have oR := D.aH7 (hf x hxW)
  have hpair := ((g.contMDiff x).clm_bundle_apply oR).clm_bundle_apply oR
  have hcont : ContinuousAt (fun z => g.cV z (D.gradient f z)) x := by
    exact (Bundle.contMDiffAt_totalSpace.mp hpair).2.continuousAt.sqrt
  let s : Set M := W ∩ {z | g.cV z (D.gradient f z) < C}
  have hs : s ∈ 𝓝 x := inter_mem hW (hcont.eventually_lt_const ckB)
  have hbound (z : M) (hz : z ∈ s) : ‖mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f z‖ₑ ≤ K := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    apply ContinuousLinearMap.opNorm_le_bound _ hC0.le
    intro v
    change ‖mvfderiv (𝓡 n) f z v‖ ≤ C * g.cV z v
    rw [Real.norm_eq_abs]
    exact (D.b4x f z v).trans
      (mul_le_mul_of_nonneg_right hz.2.le (Real.sqrt_nonneg _))
  obtain ⟨V, hV, _, zO⟩ :=
    Poincare.kNA
      (I := 𝓡 n) hs (fun z hz => (hf z hz.1).of_le (by simp))
      (show 0 < K from hC0) hbound
  obtain ⟨r, hr, hrV⟩ := setOfPred_riemannianEDist_lt_subset_nhds (𝓡 n) hV
  let a := min (r : ℝ) δ / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have haδ : a < δ := by dsimp [a]; linarith [min_le_right (r : ℝ) δ]
  have har : a < r := by dsimp [a]; linarith [min_le_left (r : ℝ) δ]
  obtain ⟨y, hxy, hfy⟩ := atI a ha haδ
  have hxy' : g.edist x y = ENNReal.ofReal a := by
    rw [← hxy, ENNReal.ofReal_toReal]
    exact g.edist_ne_top x y
  have hyV : y ∈ V := by
    apply hrV
    change g.edist x y < (r : ℝ≥0∞)
    rw [hxy', ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hr)).mpr har
  have hdist := zO x (mem_of_mem_nhds hV) y hyV
  change EDist.edist (f x) (f y) ≤ (K : ℝ≥0∞) * g.edist x y at hdist
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (g.edist_ne_top _ _)) hdist
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hxy, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq, hfy,
    sub_sub_cancel, abs_of_pos ha] at hreal
  change a ≤ C * a at hreal
  nlinarith
theorem wqR (D : aO g)
    {f : M → ℝ} {x : M} {W : Set M} (hW : W ∈ 𝓝 x)
    (hf : ∀ y ∈ W, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f y)
    (hpos : ∀ y ∈ W, 0 < f y)
    (zO : ∀ y ∈ W,
      |Real.sqrt (2 * f x) - Real.sqrt (2 * f y)| ≤ (g.edist x y).toReal)
    {δ : ℝ} (hδ : 0 < δ) (hδf : δ ≤ Real.sqrt (2 * f x))
    (atI : ∀ r : ℝ, 0 < r → r < δ → ∃ y : M,
      (g.edist x y).toReal = r ∧ f y = (Real.sqrt (2 * f x) - r) ^ 2 / 2) :
    g.inner x (D.gradient f x) (D.gradient f x) = 2 * f x := by
  let ρ : M → ℝ := fun y => Real.sqrt (2 * f y)
  have hρ (y) (hy : y ∈ W) : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ y := by
    exact (Real.contDiffAt_sqrt (ne_of_gt (mul_pos zero_lt_two (hpos y hy)))).contMDiffAt.comp y
      (contMDiffAt_const.mul (hf y hy))
  have hxW := mem_of_mem_nhds hW
  have hle := D.wqP hW zO
    ((hρ x hxW).mdifferentiableAt (by simp))
  have hge := D.wqQ hW hρ hδ
    (fun r hr hrδ => by
      obtain ⟨y, hxy, hfy⟩ := atI r hr hrδ
      refine ⟨y, hxy, ?_⟩
      dsimp only [ρ]
      rw [hfy, show 2 * ((Real.sqrt (2 * f x) - r) ^ 2 / 2) =
        (Real.sqrt (2 * f x) - r) ^ 2 by ring,
        Real.sqrt_sq (sub_nonneg.mpr (hrδ.le.trans hδf))])
  have hnorm : g.cV x (D.gradient ρ x) = 1 := le_antisymm hle hge
  have wqS : g.inner x (D.gradient ρ x) (D.gradient ρ x) = 1 := by
    have hnonneg : 0 ≤ g.inner x (D.gradient ρ x) (D.gradient ρ x) := by
      by_cases hz : D.gradient ρ x = 0
      · simp [hz]
      · exact (g.pos x _ hz).le
    have hs := Real.sq_sqrt hnonneg
    change Real.sqrt (g.inner x (D.gradient ρ x) (D.gradient ρ x)) = 1 at hnorm
    rw [hnorm, one_pow] at hs
    exact hs.symm
  have hF : Qg (fun s : ℝ => s ^ 2 / 2) (ρ x) (ρ x) := by
    simpa using ((hasDerivAt_id (ρ x)).pow 2).div_const 2
  have oR := D.cx0 ((hρ x hxW).mdifferentiableAt (by simp)) hF.differentiableAt
  rw [hF.deriv] at oR
  have heq : (fun s : ℝ => s ^ 2 / 2) ∘ ρ =ᶠ[𝓝 x] f := by
    filter_upwards [hW] with y hy
    dsimp [ρ]
    rw [Real.sq_sqrt (mul_nonneg zero_le_two (hpos y hy).le)]
    ring
  have wqT : D.gradient ((fun s : ℝ => s ^ 2 / 2) ∘ ρ) x = D.gradient f x := by
    unfold gradient
    rw [Poincare.aMc heq]
  rw [wqT] at oR
  rw [oR]
  simp only [map_smul, smul_apply, smul_eq_mul, wqS, mul_one]
  change ρ x * ρ x = 2 * f x
  rw [← sq]
  exact Real.sq_sqrt (mul_nonneg zero_le_two (hpos x hxW).le)
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qs M]
theorem wqU
    (g : ℕ → RiemannianMetric n M) (hc : ∀ k, mC (g k))
    (h : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO h)
    (p : M) (q : ℕ → M)
    (Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {S : ℝ} (hS : 0 < S)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (htarget : ∀ k, (Φ k).target = (g k).ball (q k) S)
    (ads : ∀ k x, x ∈ Metric.ball 0 S →
      (g k).edist (q k) (Φ k x) = ENNReal.ofReal ‖x‖)
    {V : Set (Qa ℝ (Fin n))} (hV : IsOpen V) (aNU : 0 ∈ V)
    (hconv : ∀ K : Set (Qa ℝ (Fin n)), Qo K → K ⊆ V →
      TendstoUniformlyOn (fun k => (g k).c7 (Φ k))
        h.jd atTop K)
    (f : Qa ℝ (Fin n) → ℝ) (hfzero : 0 < f 0)
    (hf : ∀ x ∈ V, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (aoS : TendstoUniformlyOn
      (fun k x => ((g k).edist p (Φ k x)).toReal ^ 2 / 2) f atTop V) :
    ∃ U : Set (Qa ℝ (Fin n)), IsOpen U ∧ 0 ∈ U ∧ U ⊆ V ∧
      ∀ x ∈ U, 0 < f x ∧ h.inner x (D.gradient f x) (D.gradient f x) = 2 * f x := by
  obtain ⟨W, hWo, hW0, hWV, _, hdist⟩ :=
    lHN g h q Φ hS
      hsource htarget ads hV aNU hconv
  have hcont : Qm f W := fun x hx => (hf x (hWV hx)).continuousAt.continuousWithinAt
  have lHO : {x : Qa ℝ (Fin n) | 0 < f x} ∈ 𝓝 0 :=
    (hf 0 aNU).continuousAt.eventually (eventually_gt_nhds hfzero)
  obtain ⟨ρ, hρ, czd⟩ := Metric.mem_nhds_iff.mp (inter_mem (hWo.mem_nhds hW0) lHO)
  let R := min ρ S / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hRρ : R < ρ := by dsimp [R]; linarith [min_le_left ρ S]
  have hRS : R < S := by dsimp [R]; linarith [min_le_right ρ S]
  have hRW : Metric.closedBall (0 : Qa ℝ (Fin n)) R ⊆ W :=
    fun x hx => (czd (Metric.closedBall_subset_ball hRρ hx)).1
  have hpos (x) (hx : x ∈ Metric.closedBall (0 : Qa ℝ (Fin n)) R) : 0 < f x :=
    (czd (Metric.closedBall_subset_ball hRρ hx)).2
  have hUR : Metric.ball (0 : Qa ℝ (Fin n)) (R / 4) ⊆ Metric.closedBall 0 R :=
    fun x hx => Metric.ball_subset_closedBall ((Metric.ball_subset_ball (by linarith)) hx)
  have ckz (x : Qa ℝ (Fin n)) (hx : x ∈ W)
      (y : Qa ℝ (Fin n)) (hy : y ∈ W) : Tendsto
      (fun k => ((g k).edist (Φ k x) (Φ k y)).toReal) atTop (𝓝 ((h.edist x y).toReal)) :=
    hdist.tendsto_at (show (x, y) ∈ W ×ˢ W from ⟨hx, hy⟩)
  have wqV (x : Qa ℝ (Fin n)) (hx : x ∈ W) : Tendsto
      (fun k => ((g k).edist p (Φ k x)).toReal ^ 2 / 2) atTop (𝓝 (f x)) :=
    aoS.tendsto_at (hWV hx)
  have zO : ∀ x ∈ W, ∀ y ∈ W,
      |Real.sqrt (2 * f x) - Real.sqrt (2 * f y)| ≤ (h.edist x y).toReal :=
    wqW g h p (fun k => Φ k) f ckz wqV
  refine ⟨Metric.ball 0 (R / 4), Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
    hUR.trans (hRW.trans hWV), ?_⟩
  intro x hx
  have hxR := hUR hx
  refine ⟨hpos x hxR, ?_⟩
  let δ := min (R / 4) (Real.sqrt (2 * f x))
  have hδ : 0 < δ := lt_min (by positivity)
    (Real.sqrt_pos.mpr (mul_pos zero_lt_two (hpos x hxR)))
  apply D.wqR
    (W := Metric.closedBall 0 R) ?_ (fun y hy => hf y (hWV (hRW hy))) hpos
    (fun y hy => zO x (hRW hxR) y (hRW hy)) hδ (min_le_right _ _) ?_
  · exact mem_of_superset (Metric.isOpen_ball.mem_nhds hx) hUR
  · intro r hr hrδ
    obtain ⟨w, _, hd, hw, _⟩ := wqX g hc h p q Φ hRS
      hsource htarget ads hRW hdist f hcont (aoS.mono hWV) hx hr
      (hrδ.trans_le (min_le_left _ _)) (hrδ.trans_le (min_le_right _ _))
    exact ⟨w, hd, hw⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.RiemannianMetric
private theorem eKq
    {n : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (p v : Qa ℝ (Fin n)) {a : ℝ} (ha : 0 ≤ a) :
    g.cV p (a • v) = a * g.cV p v := by
  simp only [cV, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
private theorem pkD
    {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
    {γ : ℝ → Qa ℝ (Fin n)}
    (hγ : g.og γ (Ioo (-1 : ℝ) 2))
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (γ 1))
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    g.cV (γ t) (deriv γ t) = (g.edist (γ 0) (γ 1)).toReal := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have hd (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 2) :
      Qg (fun s => extChartAt (𝓡 n) (γ u) (γ s)) (deriv γ u) u := by
    simpa using (hγ.aQV hu (γ u) (mem_extChartAt_source _)).1
  have hγ' : g.og γ (Ioo (-1 : ℝ) (1 + 1)) := by norm_num; exact hγ
  have hs := hγ'.bxn (ε := 1)
    (by norm_num) rfl (hd 0 h0) hmin
  obtain ⟨C, hC⟩ := hγ.bxo (by norm_num)
  have hnorm (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 2) :
      g.cV (γ u) (deriv γ u) = C := by
    convert! hC u hu using 1; simp only [mfderiv_eq_fderiv, deriv]
    rfl
  have hs' := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_ofReal (show 0 ≤ g.cV (γ 0) (deriv γ 0) from
    Real.sqrt_nonneg _)] at hs'
  exact (hnorm t ht).trans ((hnorm 0 h0).symm.trans hs')
theorem wuB
    {n m : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (h : RiemannianMetric m (Qa ℝ (Fin m)))
    {f : Qa ℝ (Fin n) → Qa ℝ (Fin m)}
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (hdist : ∀ x ∈ U, ∀ y ∈ U, h.edist (f x) (f y) = g.edist x y)
    {p : Qa ℝ (Fin n)} (hp : p ∈ U)
    (v : Qa ℝ (Fin n)) :
    h.cV (f p) (fderiv ℝ f p v) = g.cV p v := by
  obtain ⟨ε, hε, _, γ, hγ, hγ0, hγv⟩ := g.enw p v
  have hv : HasDerivAt γ v 0 := by simpa using hγv
  have hJ : IsOpen (Ioo (-ε) ε ∩ γ ⁻¹' U) :=
    (hγ.contMDiffOn.continuousOn).isOpen_inter_preimage isOpen_Ioo hU
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε ∩ γ ⁻¹' U :=
    ⟨⟨by linarith, hε⟩, by simpa only [mem_preimage, hγ0] using hp⟩
  have hγ' : g.og γ (Ioo (-ε) ε ∩ γ ⁻¹' U) := fun t ht => hγ t ht.1
  obtain ⟨δ, hδ, hsub, hη, hmin⟩ := hγ'.iaW hJ h0
  let η := fun t => γ (2 * δ * t + (0 - δ))
  have hηU : MapsTo η (Ioo (-1 : ℝ) 2) U := by
    intro t ht
    apply (hsub (show 2 * δ * t + (0 - δ) ∈ Ioo (0 - 3 * δ) (0 + 3 * δ) from ?_)).2
    constructor <;> nlinarith [ht.1, ht.2]
  have hη' : h.og (f ∘ η) (Ioo (-1 : ℝ) 2) :=
    (hη.pkA h hdist isOpen_Ioo hηU).1
  have hmin' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      h.edist ((f ∘ η) s) ((f ∘ η) t) = ENNReal.ofReal |s - t| *
        h.edist ((f ∘ η) 0) ((f ∘ η) 1) := by
    intro s hs t ht
    simp only [Function.comp_apply]
    rw [hdist _ (hηU ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      _ (hηU ⟨by linarith [ht.1], by linarith [ht.2]⟩),
      hdist _ (hηU (by norm_num)) _ (hηU (by norm_num))]
    exact hmin s hs t ht
  have cP6 : η (1 / 2) = p := by dsimp [η]; convert hγ0 using 1; congr 1; ring
  have hdη : Qg η ((2 * δ) • v) (1 / 2) := by
    have hv' : Qg γ v (2 * δ * (1 / 2) + (0 - δ)) := by
      convert hv using 1; ring
    have hh := hv'.scomp (1 / 2)
      (((hasDerivAt_id (1 / 2)).const_mul (2 * δ)).add_const (0 - δ))
    convert! hh using 1; simp only [mul_one]
  have hf := ((g.ipg h hU hdist).contDiffAt
    (hU.mem_nhds hp)).differentiableAt (by simp)
  have feI : Qg (f ∘ η) ((2 * δ) • fderiv ℝ f p v) (1 / 2) := by
    have hf' : Qx f (fderiv ℝ f p) (η (1 / 2)) := by
      rw [cP6]; exact hf.hasFDerivAt
    have hh := (hf'.comp_hasDerivAt (1 / 2) hdη)
    simpa only [cP6, map_smul] using hh
  have hs := pkD (γ := η) hη (by exact hmin) (t := 1 / 2) (by norm_num)
  have hs' := pkD hη' hmin' (t := 1 / 2) (by norm_num)
  simp only [cV] at hs hs'
  rw [hdη.deriv, cP6] at hs
  change g.cV p ((2 * δ) • v) = _ at hs
  rw [eKq g p v (by positivity)] at hs
  rw [feI.deriv, Function.comp_apply, cP6] at hs'
  change h.cV (f p) ((2 * δ) • fderiv ℝ f p v) = _ at hs'
  rw [
    eKq h (f p) _ (by positivity),
    Function.comp_apply, Function.comp_apply,
    hdist _ (hηU (by norm_num)) _ (hηU (by norm_num))] at hs'
  exact (mul_left_cancel₀ (by positivity : (2 * δ : ℝ) ≠ 0)) (hs'.trans hs.symm)
theorem wuC
    {n m : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (h : RiemannianMetric m (Qa ℝ (Fin m)))
    {f : Qa ℝ (Fin n) → Qa ℝ (Fin m)}
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (hdist : ∀ x ∈ U, ∀ y ∈ U, h.edist (f x) (f y) = g.edist x y)
    {p : Qa ℝ (Fin n)} (hp : p ∈ U)
    (v w : Qa ℝ (Fin n)) :
    h.inner (f p) (fderiv ℝ f p v) (fderiv ℝ f p w) = g.inner p v w := by
  have hnonneg {d : ℕ} (a : RiemannianMetric d (Qa ℝ (Fin d)))
      (x z : Qa ℝ (Fin d)) : 0 ≤ a.inner x z z := by
    by_cases hz : z = 0
    · simp [hz]
    · exact (a.pos x z hz).le
  have hdiag (z : Qa ℝ (Fin n)) :
      h.inner (f p) (fderiv ℝ f p z) (fderiv ℝ f p z) = g.inner p z z := by
    have hh := congrArg (fun a : ℝ => a ^ 2)
      (g.wuB h hU hdist hp z)
    simpa only [cV, Real.sq_sqrt (hnonneg h _ _),
      Real.sq_sqrt (hnonneg g _ _)] using hh
  have hh := hdiag (v + w)
  simp only [map_add, add_apply] at hh
  rw [h.symm (f p) (fderiv ℝ f p w) (fderiv ℝ f p v), g.symm p w v] at hh
  linarith [hdiag v, hdiag w]
theorem ipd
    {n m : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (h : RiemannianMetric m (Qa ℝ (Fin m)))
    (e : Qt (Qa ℝ (Fin n)) (Qa ℝ (Fin m)))
    (hdist : ∀ x ∈ e.source, ∀ y ∈ e.source, h.edist (e x) (e y) = g.edist x y) :
    Qe (𝓡 n) (𝓡 m) ∞ e e.source ∧
      Qe (𝓡 m) (𝓡 n) ∞ e.symm e.target ∧
      ∀ p ∈ e.source, ∀ v w : Qa ℝ (Fin n),
        h.inner (e p) (mfderiv (𝓡 n) (𝓡 m) e p v)
          (mfderiv (𝓡 n) (𝓡 m) e p w) = g.inner p v w := by
  refine ⟨(g.ipg h e.open_source hdist).contMDiffOn, ?_, ?_⟩
  · apply ContDiffOn.contMDiffOn
    apply h.ipg g e.open_target
    intro x hx y hy
    simpa only [e.right_inv hx, e.right_inv hy] using
      (hdist (e.symm x) (e.map_target hx) (e.symm y) (e.map_target hy)).symm
  · intro p hp v w
    convert! g.wuC h e.open_source hdist hp v w using 1
    simp only [mfderiv_eq_fderiv]
    rfl
end PoincareMT.RiemannianMetric
end
end
section
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.eRw
open aw8 cgR aUD
  byw bI6 caw
variable {n : ℕ} {M iota : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [CompactSpace M] [Fintype iota]
def fR3 (c : M → ℝ) (hc : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ c)
    (terms : List (baP (n := n) (M := M) (iota := iota))) :
    List (baP (n := n) (M := M) (iota := iota)) :=
  terms.map (fun t => ⟨fun x => c x * t.coefficient x,
    by exact (hc.mul t.smooth).congr (fun x => rfl), t.word⟩)
theorem lBl
    (F : iota → akQ (n := n) (M := M))
    (c : M → ℝ) (hc : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ c)
    (terms : List (baP (n := n) (M := M) (iota := iota)))
    (f : M → ℝ) (x : M) :
    aUE F (fR3 c hc terms) f x = c x * aUE F terms f x := by
  induction terms with
  | nil => simp only [fR3, List.map_nil, o7R, mul_zero]
  | cons t terms ih =>
    simp only [fR3, List.map_cons, o7S] at ih ⊢
    rw [ih]
    ring
theorem lBm
    (c : M → ℝ) (hc : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ c)
    (terms : List (baP (n := n) (M := M) (iota := iota)))
    {k : ℕ} (h : ∀ t ∈ terms, t.word.length ≤ k) :
    ∀ t ∈ fR3 c hc terms, t.word.length ≤ k := by
  intro t ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
  exact h q hq
def il3 {α : Type*} [Fintype α]
    (terms : α → List (baP (n := n) (M := M) (iota := iota))) :
    List (baP (n := n) (M := M) (iota := iota)) := by
  classical
  exact Finset.univ.toList.flatMap terms
private theorem lAZ {α : Type*}
    (F : iota → akQ (n := n) (M := M)) (s : List α)
    (terms : α → List (baP (n := n) (M := M) (iota := iota)))
    (f : M → ℝ) (x : M) :
    aUE F (s.flatMap terms) f x =
      (s.map (fun a => aUE F (terms a) f x)).sum := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.flatMap_cons, ilN, List.map_cons, List.sum_cons, ih]
theorem o7T
    {α : Type*} [Fintype α] (F : iota → akQ (n := n) (M := M))
    (terms : α → List (baP (n := n) (M := M) (iota := iota)))
    (f : M → ℝ) (x : M) :
    aUE F (il3 terms) f x = ∑ a, aUE F (terms a) f x := by
  classical
  rw [il3, lAZ, Finset.sum_map_toList]
theorem o7U {α : Type*} [Fintype α]
    (terms : α → List (baP (n := n) (M := M) (iota := iota)))
    {k : ℕ} (h : ∀ a t, t ∈ terms a → t.word.length ≤ k) :
    ∀ t ∈ il3 terms, t.word.length ≤ k := by
  classical
  intro t ht
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp ht
  exact h a t ha
def jI9 (F : iota → akQ (n := n) (M := M))
    (charts : a6P (n := n) (M := M))
    (terms : List (baP (n := n) (M := M) (iota := iota))) :
    List (baP (n := n) (M := M) (iota := iota)) :=
  il3 (fun i : iota =>
    fR3 (fun _ : M => (-1 : ℝ)) contMDiff_const
      (cR8 F i (cR8 F i terms)) ++
    fR3 (fun x => -charts.d9V (F i) x)
      (charts.il4 (F i)).neg
      (cR8 F i terms))
theorem v0y
    (F : iota → akQ (n := n) (M := M))
    (charts : a6P (n := n) (M := M))
    (terms : List (baP (n := n) (M := M) (iota := iota)))
    {f : M → ℝ} (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    aUE F (jI9 F charts terms) f x =
      a3c F charts (aUE F terms f) x := by
  classical
  rw [jI9, o7T]
  unfold a3c
  apply Finset.sum_congr rfl
  intro i _
  have fO : aUE F (cR8 F i terms) f =
      ae1 (F i) (aUE F terms f) :=
    funext (jIH F i terms hf)
  have kJ := jIH F i
    (cR8 F i terms) hf x
  rw [fO] at kJ
  rw [ilN, lBl,
    lBl, kJ, fO]
  simp only [a6P.dcf]
  ring
theorem v0z
    (F : iota → akQ (n := n) (M := M))
    (charts : a6P (n := n) (M := M))
    (terms : List (baP (n := n) (M := M) (iota := iota)))
    {k : ℕ} (h : ∀ t ∈ terms, t.word.length ≤ k) :
    ∀ t ∈ jI9 F charts terms, t.word.length ≤ k + 2 := by
  apply o7U
  intro i t ht
  have fO := jIG F i terms h
  have kJ := jIG F i
    (cR8 F i terms) fO
  rcases List.mem_append.mp ht with ht | ht
  · have hbound := lBm (fun _ : M => (-1 : ℝ)) contMDiff_const
      (cR8 F i (cR8 F i terms))
      kJ t ht
    omega
  · have hbound := lBm (fun x => -charts.d9V (F i) x)
      (charts.il4 (F i)).neg
      (cR8 F i terms) fO t ht
    omega
variable {g0 : RiemannianMetric n M} (d : byw.Data g0)
  [Qh M] [Qi M]
def do2 : ℕ → d.agP → d.agP →
    List (baP (n := n) (M := M) (iota := Fin d.ai1))
  | 0, a, b => if a = b then [⟨fun _ => 1, contMDiff_const, []⟩] else []
  | r + 1, a, b => do2 r a b ++ il3 (fun c : d.agP =>
      fR3 (fun x => cus g0 d.fields x a c)
        (fRG d.fields g0 a c)
        (jI9 d.fields d.charts (do2 r c b)))
theorem lBn (r : ℕ) (a b : d.agP) :
    ∀ t ∈ do2 d r a b, t.word.length ≤ 2 * r := by
  induction r generalizing a b with
  | zero =>
    intro t ht
    by_cases hab : a = b
    · simp only [do2, if_pos hab, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      subst t
      exact Nat.zero_le _
    · simp only [do2, if_neg hab, List.not_mem_nil] at ht
  | succ r ih =>
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · have hbound := ih a b t ht
      omega
    · have hbound : t.word.length ≤ 2 * r + 2 := by
        apply o7U _ (fun c =>
          lBm _ _ _
            (v0z d.fields d.charts _ (ih c b))) t ht
      omega
theorem v0A
    (h : alv (n := n) (M := M)) (a : d.agP) (x : M) :
    aps d.fields (d.fR4 h) a x =
      aps d.fields h a x + ∑ c : d.agP,
        cus g0 d.fields x a c *
          a3c d.fields d.charts (aps d.fields h c) x := by
  classical
  change aps d.fields h a x +
    probes d.fields (bdV d.fields d.charts g0 h) x a = _
  rw [o7V, lBe]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  exact mul_comm _ _
theorem v0B (r : ℕ)
    (h : alv (n := n) (M := M)) (a : d.agP) (x : M) :
    aps d.fields (d.b6r r h) a x =
      ∑ b : d.agP,
        aUE d.fields (do2 d r a b) (aps d.fields h b) x := by
  classical
  induction r generalizing a x with
  | zero =>
    have hz (b : d.agP) :
        aUE d.fields (do2 d 0 a b) (aps d.fields h b) x =
          if a = b then aps d.fields h b x else 0 := by
      by_cases hab : a = b <;>
        simp [do2, hab, aUE, aiC]
    simp only [byw.Data.b6r]
    simp_rw [hz]
    simp
  | succ r ih =>
    rw [byw.Data.b6r, v0A, ih]
    simp only [do2, ilN, o7T,
      lBl,
      v0y d.fields d.charts _ (bC3 d.fields h _)]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [← Finset.mul_sum]
    congr 1
    have heq : aps d.fields (d.b6r r h) c =
        fun y => ∑ b : d.agP,
          aUE d.fields (do2 d r c b) (aps d.fields h b) y :=
      funext (ih c)
    rw [heq]
    exact o7W d.fields d.charts Finset.univ isOpen_univ _
      (fun b _ => (o7X d.fields _
        (bC3 d.fields h b)).contMDiffOn) (mem_univ x)
abbrev bPL (k : ℕ) :=
  d.agP → aTB (Fin d.ai1) k → Lp ℝ 2 d.charts.measure
def il5 (r : ℕ) (a : d.agP) :
    bPL d (2 * r) →L[ℝ] Lp ℝ 2 d.charts.measure :=
  ∑ b : d.agP,
    (bPM d.charts.measure (do2 d r a b)
      (lBn d r a b)).comp (ContinuousLinearMap.proj b)
theorem v0C (r : ℕ) (a : d.agP)
    (Q : bPL d (2 * r)) (h : alv (n := n) (M := M))
    (hQ : ∀ b w (hw : w.length ≤ 2 * r),
      Q b (aui w hw) =ᵐ[d.charts.measure]
        aiC d.fields w (aps d.fields h b)) :
    il5 d r a Q =ᵐ[d.charts.measure]
      aps d.fields (d.b6r r h) a := by
  let q (b : d.agP) : Lp ℝ 2 d.charts.measure :=
    bPM d.charts.measure (do2 d r a b)
      (lBn d r a b) (Q b)
  have hq (b : d.agP) : q b =ᵐ[d.charts.measure]
      aUE d.fields (do2 d r a b) (aps d.fields h b) :=
    fi4 d.fields d.charts.measure (do2 d r a b)
      (lBn d r a b) (Q b) (aps d.fields h b) (hQ b)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ q, ae_all_iff.mpr hq]
    with x hsum bFe
  simp only [il5, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  change (∑ b : d.agP, q b) x = _
  rw [hsum]
  simp only [bFe]
  exact (v0B d r h a x).symm
def fR5 (r : ℕ) :
    bPL d (2 * r) →L[ℝ] Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure :=
  ∑ a : d.agP, (d6x d.charts.measure a).comp (il5 d r a)
theorem v0D (r : ℕ) (Q : bPL d (2 * r))
    (h : alv (n := n) (M := M))
    (hQ : ∀ b w (hw : w.length ≤ 2 * r),
      Q b (aui w hw) =ᵐ[d.charts.measure]
        aiC d.fields w (aps d.fields h b)) :
    fR5 d r Q = bjl d.fields d.charts.measure (d.b6r r h) := by
  let q (a : d.agP) := il5 d r a Q
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun a : d.agP => d6x d.charts.measure a (q a)),
    ae_all_iff.mpr (fun a : d.agP => lBh d.charts.measure a (q a)),
    ae_all_iff.mpr (fun a : d.agP => v0C d r a Q h hQ),
    dSS d.fields d.charts.measure (d.b6r r h)]
    with x hsum bVI doP bb3
  simp only [fR5, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  change (∑ a : d.agP, d6x d.charts.measure a (q a)) x = _
  rw [hsum, bb3]
  calc
    _ = ∑ a : d.agP, aps d.fields (d.b6r r h) a x •
        EuclideanSpace.basisFun d.agP ℝ a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [bVI a]
      change il5 d r a Q x • _ = _
      rw [doP a]
    _ = _ := lBi (probes d.fields (d.b6r r h) x)
def bIf :
    Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure →L[ℝ] d.Value :=
  (bjm d.fields d.charts.measure).orthogonalProjectionOnto
@[simp] theorem o7O (v : d.Value) :
    bIf d (v : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure) = v :=
  (bjm d.fields d.charts.measure).orthogonalProjectionOnto_mem_subspace_eq_self v
theorem v0x
    (f : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure) (v : d.Value)
    (hf : euW g0 d.fields d.bXm d.charts.measure f =
      (v : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure)) :
    bIf d f = v := by
  apply Subtype.ext
  change (bjm d.fields d.charts.measure).starProjection f = (v : Lp _ 2 _)
  apply (bjm d.fields d.charts.measure).eq_starProjection_of_mem_of_inner_eq_zero
    v.property
  intro w hw
  rw [inner_sub_left, ← hf, v0E,
    o7Y g0 d.fields d.bXm d.charts.measure hw,
    sub_self]
def b6m (r : ℕ) :
    bPL d (2 * r) →L[ℝ] amv.State d.awV :=
  d.bfT.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((d.dSR.codRestrict d.bC4 d.il1).comp
      ((bIf d).comp (fR5 d r)))
theorem jI8 (r : ℕ) (Q : bPL d (2 * r))
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v)
    (hQ : ∀ b w (hw : w.length ≤ 2 * r),
      Q b (aui w hw) =ᵐ[d.charts.measure]
        aiC d.fields w (aps d.fields h b)) :
    b6m d r Q = d.aqv (2 * r) h hsymm := by
  have hvalue : bIf d (fR5 d r Q) =
      a9c d.fields d.charts.measure (d.b6r r h) := by
    rw [v0D d r Q h hQ]
    exact o7O d
      (a9c d.fields d.charts.measure (d.b6r r h))
  have hsym : (d.dSR.codRestrict d.bC4 d.il1)
      (bIf d (fR5 d r Q)) =
      d.aZS (d.b6r r h) (d.fjt r h hsymm) := by
    apply Subtype.ext
    change d.dSR (bIf d (fR5 d r Q)) = _
    rw [hvalue]
    exact d.lBj
      (d.aZS (d.b6r r h)
        (d.fjt r h hsymm)).property
  change d.bfT.repr
    ((d.dSR.codRestrict d.bC4 d.il1)
      (bIf d (fR5 d r Q))) = _
  rw [hsym]
  exact (d.v0F r h hsymm).symm
def dSE (k : ℕ) (h : alv (n := n) (M := M)) : bPL d k :=
  fun b w => ContinuousMap.toLp 2 d.charts.measure ℝ
    ⟨aiC d.fields (List.ofFn w.2) (aps d.fields h b),
      (cbt d.fields (List.ofFn w.2)
        (bC3 d.fields h b)).continuous⟩
theorem lz2 (k : ℕ) (h : alv (n := n) (M := M))
    (b : d.agP) (w : List (Fin d.ai1)) (hw : w.length ≤ k) :
    dSE d k h b (aui w hw) =ᵐ[d.charts.measure]
      aiC d.fields w (aps d.fields h b) := by
  simpa only [dSE, cgT, ContinuousMap.coe_mk] using
    ContinuousMap.coeFn_toLp (p := (2 : ENNReal)) (μ := d.charts.measure) (𝕜 := ℝ)
      (⟨aiC d.fields w (aps d.fields h b),
        (cbt d.fields w (bC3 d.fields h b)).continuous⟩ :
          C(M, ℝ))
theorem lz3 (r : ℕ) (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v) :
    b6m d r (dSE d (2 * r) h) =
      d.aqv (2 * r) h hsymm :=
  jI8 d r _ h hsymm (lz2 d (2 * r) h)
end PoincareMT.eRw
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.o7G
open bI6 jqJ
variable {d : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "P" => Fin d → ℝ
local notation "Jet" k:max => (aTB (Fin d) k → Z)
def bC5 (k : ℕ) (u : List (Fin d) → Z) : Jet k := fun w => u (List.ofFn w.2)
def ilX (k : ℕ) : Jet (k + 1) →L[ℝ] Jet k :=
  ContinuousLinearMap.pi fun w => ContinuousLinearMap.proj
    (aui (List.ofFn w.2) (by simp only [List.length_ofFn]; omega))
def ilY (k : ℕ) (i : Fin d) : Jet (k + 1) →L[ℝ] Jet k :=
  ContinuousLinearMap.pi fun w => ContinuousLinearMap.proj
    (aui (i :: List.ofFn w.2) (by simp only [List.length_cons, List.length_ofFn]; omega))
theorem vZK (k : ℕ) (u : List (Fin d) → Z) :
    ilX k (bC5 (k + 1) u) = bC5 k u := by
  ext w
  simp only [ilX, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    bC5, cgT]
theorem vZL (k : ℕ) (i : Fin d) (u : List (Fin d) → Z) :
    ilY k i (bC5 (k + 1) u) = bC5 k (fun w => u (i :: w)) := by
  ext w
  simp only [ilY, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    bC5, cgT]
def jIX {k : ℕ} (R : (P × Jet k) → Z) (i : Fin d) : (P × Jet (k + 1)) → Z :=
  fun q => fderiv ℝ R (q.1, ilX k q.2) (Pi.single i 1, ilY k i q.2)
theorem vZM {k : ℕ} {R : (P × Jet k) → Z}
    (hR : Qz ℝ ∞ R) (i : Fin d) : Qz ℝ ∞ (jIX R i) := by
  have hder : Qz ℝ ∞ (fderiv ℝ R) := (contDiff_infty_iff_fderiv.mp hR).2
  exact (hder.comp (contDiff_fst.prodMk ((ilX k).contDiff.comp contDiff_snd))).clm_apply
    (contDiff_const.prodMk ((ilY k i).contDiff.comp contDiff_snd))
def eRS {k : ℕ} (R : (P × Jet k) → Z) :
    (w : List (Fin d)) → (P × Jet (k + w.length)) → Z
  | [] => R
  | i :: w => jIX (eRS R w) i
theorem o7H {k : ℕ} {R : (P × Jet k) → Z}
    (hR : Qz ℝ ∞ R) (w : List (Fin d)) :
    Qz ℝ ∞ (eRS R w) := by
  induction w with
  | nil => exact hR
  | cons i w ih => exact vZM ih i
def aWw : List (Fin d) → (P → Z) → P → Z
  | [], f => f
  | i :: w, f => fun p => fderiv ℝ (aWw w f) p (Pi.single i 1)
theorem gB7 {Omega : Set P} (aoV : IsOpen Omega)
    {f : P → Z} (hf : Qn ℝ ∞ f Omega) (w : List (Fin d)) :
    Qn ℝ ∞ (aWw w f) Omega := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    exact (ih.fderiv_of_isOpen aoV (by simp)).clm_apply contDiffOn_const
theorem o7I {f g : P → Z} {p : P}
    (hfg : f =ᶠ[𝓝 p] g) (w : List (Fin d)) :
    aWw w f =ᶠ[𝓝 p] aWw w g := by
  induction w with
  | nil => exact hfg
  | cons i w ih =>
    exact ih.fderiv.mono (fun q hq => congrArg (fun L : P →L[ℝ] Z => L (Pi.single i 1)) hq)
theorem vZN {Omega : Set P} (aoV : IsOpen Omega)
    {f g : P → Z} (hf : Qn ℝ ∞ f Omega) (hg : Qn ℝ ∞ g Omega)
    (w : List (Fin d)) {p : P} (hp : p ∈ Omega) :
    aWw w (fun q => f q + g q) p = aWw w f p + aWw w g p := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    have heq : aWw w (fun q => f q + g q) =ᶠ[𝓝 p]
        (fun q => aWw w f q + aWw w g q) := by
      filter_upwards [aoV.mem_nhds hp] with q hq
      exact ih hq
    have hdf := ((gB7 aoV hf w).contDiffAt
      (aoV.mem_nhds hp)).differentiableAt (by simp)
    have hdg := ((gB7 aoV hg w).contDiffAt
      (aoV.mem_nhds hp)).differentiableAt (by simp)
    have hd : Qx (fun q => aWw w f q + aWw w g q)
        (fderiv ℝ (aWw w f) p + fderiv ℝ (aWw w g) p) p :=
      hdf.hasFDerivAt.add hdg.hasFDerivAt
    change fderiv ℝ _ p (Pi.single i 1) = _
    rw [heq.fderiv_eq, hd.fderiv]
    rfl
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem jIY (L : Z →L[ℝ] Y)
    {Omega : Set P} (aoV : IsOpen Omega) {f : P → Z}
    (hf : Qn ℝ ∞ f Omega) (w : List (Fin d)) {p : P} (hp : p ∈ Omega) :
    aWw w (fun q => L (f q)) p = L (aWw w f p) := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    have heq : aWw w (fun q => L (f q)) =ᶠ[𝓝 p]
        (fun q => L (aWw w f q)) := by
      filter_upwards [aoV.mem_nhds hp] with q hq
      exact ih hq
    have hdf := ((gB7 aoV hf w).contDiffAt
      (aoV.mem_nhds hp)).differentiableAt (by simp)
    have hd : Qx (fun q => L (aWw w f q))
        (L.comp (fderiv ℝ (aWw w f) p)) p :=
      L.hasFDerivAt.comp p hdf.hasFDerivAt
    change fderiv ℝ _ p (Pi.single i 1) = _
    rw [heq.fderiv_eq, hd.fderiv]
    rfl
theorem vZO {k : ℕ} (R : (P × Jet k) → Z)
    (u : List (Fin d) → P → Z) {p : P}
    (hR : Ja ℝ R (p, bC5 k (fun w => u w p)))
    (hu : ∀ w, Ja ℝ (u w) p)
    (hshift : ∀ w i, fderiv ℝ (u w) p (Pi.single i 1) = u (i :: w) p)
    (i : Fin d) :
    jIX R i (p, bC5 (k + 1) (fun w => u w p)) =
      fderiv ℝ (fun q => R (q, bC5 k (fun w => u w q))) p (Pi.single i 1) := by
  let A : P →L[ℝ] Jet k := ContinuousLinearMap.pi
    (fun w => fderiv ℝ (u (List.ofFn w.2)) p)
  have nQ : Qx (fun q => bC5 k (fun w => u w q)) A p :=
    hasFDerivAt_pi.mpr (fun w => (hu (List.ofFn w.2)).hasFDerivAt)
  have hd : Qx (fun q => R (q, bC5 k (fun w => u w q)))
      ((fderiv ℝ R (p, bC5 k (fun w => u w p))).comp
        ((ContinuousLinearMap.id ℝ P).prod A)) p := by
    simpa only [Function.comp_def, id_eq] using
      hR.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk nQ)
  rw [hd.fderiv]
  change fderiv ℝ R (p, ilX k (bC5 (k + 1) (fun w => u w p)))
      (Pi.single i 1, ilY k i (bC5 (k + 1) (fun w => u w p))) =
    fderiv ℝ R (p, bC5 k (fun w => u w p)) (Pi.single i 1, A (Pi.single i 1))
  rw [vZK, vZL]
  congr 2
  funext w
  exact (hshift (List.ofFn w.2) i).symm
theorem vZP {k : ℕ} {R : (P × Jet k) → Z}
    (hR : Qz ℝ ∞ R) {Omega : Set P} (aoV : IsOpen Omega)
    (u : List (Fin d) → P → Z)
    (hu : ∀ w p, p ∈ Omega → Ja ℝ (u w) p)
    (hshift : ∀ w p, p ∈ Omega → ∀ i,
      fderiv ℝ (u w) p (Pi.single i 1) = u (i :: w) p)
    (w : List (Fin d)) {p : P} (hp : p ∈ Omega) :
    eRS R w (p, bC5 (k + w.length) (fun a => u a p)) =
      aWw w (fun q => R (q, bC5 k (fun a => u a q))) p := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    have heq :
        (fun q => eRS R w (q, bC5 (k + w.length) (fun a => u a q)))
          =ᶠ[𝓝 p] aWw w (fun q => R (q, bC5 k (fun a => u a q))) := by
      filter_upwards [aoV.mem_nhds hp] with q hq
      exact ih hq
    change jIX (eRS R w) i
        (p, bC5 (k + w.length + 1) (fun a => u a p)) = _
    rw [vZO (eRS R w) u
      ((o7H hR w).differentiable (by simp) _)
      (fun a => hu a p hp) (fun a j => hshift a p hp j) i]
    exact congrArg (fun L : P →L[ℝ] Z => L (Pi.single i 1)) heq.fderiv_eq
section vZQ
variable [CompleteSpace Z] {T : ℝ} (hT : 0 ≤ T)
theorem vZR
    {Omega : Set P} (aoV : IsOpen Omega)
    (U S : P → C(Icc (0 : ℝ) T, Z)) (initial : P → Z)
    (hS : Qn ℝ ∞ S Omega) (z5 : Qn ℝ ∞ initial Omega)
    (heq : ∀ p ∈ Omega, U p = ContinuousMap.const _ (initial p) + dC8 hT (S p))
    (w : List (Fin d)) {p : P} (hp : p ∈ Omega) :
    aWw w U p = ContinuousMap.const _ (aWw w initial p) +
      dC8 hT (aWw w S p) := by
  let C : Z →L[ℝ] C(Icc (0 : ℝ) T, Z) := ContinuousLinearMap.const ℝ _
  have hlocal : U =ᶠ[𝓝 p] (fun q => C (initial q) + dC8 hT (S q)) := by
    filter_upwards [aoV.mem_nhds hp] with q hq
    exact heq q hq
  have hci : Qn ℝ ∞ (fun q => C (initial q)) Omega :=
    C.contDiff.comp_contDiffOn z5
  have hjs : Qn ℝ ∞ (fun q => dC8 hT (S q)) Omega :=
    (dC8 (Z := Z) hT).contDiff.comp_contDiffOn hS
  rw [(o7I hlocal w).eq_of_nhds,
    vZN aoV hci hjs w hp,
    jIY C aoV z5 w hp,
    jIY (dC8 hT) aoV hS w hp]
  rfl
theorem vZS
    {Omega : Set P} (aoV : IsOpen Omega)
    (U S : P → C(Icc (0 : ℝ) T, Z)) (initial : P → Z)
    (hS : Qn ℝ ∞ S Omega) (z5 : Qn ℝ ∞ initial Omega)
    (heq : ∀ p ∈ Omega, U p = ContinuousMap.const _ (initial p) + dC8 hT (S p))
    (w : List (Fin d)) {p : P} (hp : p ∈ Omega) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Qp (fun s => aWw w U p (projIcc 0 T hT s))
      (aWw w S p (projIcc 0 T hT t)) (Icc (0 : ℝ) T) t := by
  have c1Q := vZR hT aoV U S initial hS z5 heq w hp
  have hd := (oiP hT (aWw w S p) ht).const_add
    (aWw w initial p)
  have r8 : projIcc 0 T hT t = ⟨t, ht⟩ := projIcc_of_mem hT ht
  rw [r8]
  convert hd using 1
  funext s
  rw [c1Q]
  rfl
theorem vZT
    {Omega : Set P} (aoV : IsOpen Omega)
    (U : P → C(Icc (0 : ℝ) T, Z)) (hU : Qn ℝ ∞ U Omega)
    (w : List (Fin d)) {p : P} (hp : p ∈ Omega) :
    Qx (aWw w U)
      (euV (fun i => aWw (i :: w) U p)) p := by
  have hd := ((gB7 aoV hU w).contDiffAt
    (aoV.mem_nhds hp)).differentiableAt (by simp)
  have heq : fderiv ℝ (aWw w U) p =
      euV (fun i => aWw (i :: w) U p) := by
    have hlin : (fderiv ℝ (aWw w U) p).toLinearMap =
        (euV (fun i => aWw (i :: w) U p)).toLinearMap := by
      apply (Pi.basisFun ℝ (Fin d)).ext
      intro i
      rw [Pi.basisFun_apply]
      ext t
      change fderiv ℝ (aWw w U) p (Pi.single i 1) t =
        euV (fun j => aWw (j :: w) U p) (Pi.single i 1) t
      rw [o7J]
      simp [Pi.single_apply, aWw]
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L : P →ₗ[ℝ] C(Icc (0 : ℝ) T, Z) => L v) hlin
  rw [← heq]
  exact hd.hasFDerivAt
theorem vZU {k : ℕ} {R : (P × Jet k) → Z} (hR : Qz ℝ ∞ R)
    {Omega : Set P} (aoV : IsOpen Omega)
    (U S : P → C(Icc (0 : ℝ) T, Z))
    (hU : Qn ℝ ∞ U Omega) (hS : Qn ℝ ∞ S Omega)
    (hsource : ∀ p ∈ Omega, ∀ t : Icc (0 : ℝ) T,
      S p t = R (p, bC5 k (fun a => aWw a U p t)))
    (w : List (Fin d)) {p : P} (hp : p ∈ Omega) (t : Icc (0 : ℝ) T) :
    aWw w S p t =
      eRS R w (p, bC5 (k + w.length) (fun a => aWw a U p t)) := by
  let E : C(Icc (0 : ℝ) T, Z) →L[ℝ] Z := ContinuousMap.evalCLM ℝ t
  let u : List (Fin d) → P → Z := fun a q => aWw a U q t
  have hdu (a : List (Fin d)) (q : P) (hq : q ∈ Omega) :
      Qx (u a) (E.comp (fderiv ℝ (aWw a U) q)) q :=
    E.hasFDerivAt.comp q (((gB7 aoV hU a).contDiffAt
      (aoV.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hshift (a : List (Fin d)) (q : P) (hq : q ∈ Omega) (i : Fin d) :
      fderiv ℝ (u a) q (Pi.single i 1) = u (i :: a) q := by
    rw [(hdu a q hq).fderiv]
    rfl
  have hlocal : (fun q => S q t) =ᶠ[𝓝 p]
      (fun q => R (q, bC5 k (fun a => u a q))) := by
    filter_upwards [aoV.mem_nhds hp] with q hq
    exact hsource q hq t
  calc
    aWw w S p t = aWw w (fun q => S q t) p :=
      (jIY E aoV hS w hp).symm
    _ = aWw w (fun q => R (q, bC5 k (fun a => u a q))) p :=
      (o7I hlocal w).eq_of_nhds
    _ = _ := (vZP hR aoV u
      (fun a q hq => (hdu a q hq).differentiableAt) hshift w hp).symm
theorem vZV {k : ℕ} {R : (P × Jet k) → Z}
    (hR : Qz ℝ ∞ R) (aIi : 0 < T)
    {Omega : Set P} (aoV : IsOpen Omega)
    (U S : P → C(Icc (0 : ℝ) T, Z)) (initial : P → Z)
    (hU : Qn ℝ ∞ U Omega) (hS : Qn ℝ ∞ S Omega)
    (z5 : Qn ℝ ∞ initial Omega)
    (heq : ∀ p ∈ Omega,
      U p = ContinuousMap.const _ (initial p) + dC8 hT (S p))
    (hsource : ∀ p ∈ Omega, ∀ t : Icc (0 : ℝ) T,
      S p t = R (p, bC5 k (fun a => aWw a U p t))) :
    Qn ℝ ∞ (fun q : ℝ × P => U q.2 (projIcc 0 T hT q.1))
      (Icc (0 : ℝ) T ×ˢ Omega) := by
  have vZW := vZX
    (fun w : List (Fin d) => aTB (Fin d) (k + w.length)) aIi aoV
    (fun w => aWw w U) (fun w i => i :: w)
    (fun _ j => List.ofFn j.2) (eRS R) (o7H hR)
    (fun w p hp => vZT aoV U hU w hp)
    (fun w p hp t ht => ?_)
  · exact vZW []
  · change HasDerivWithinAt (fun s => aWw w U p (projIcc 0 T aIi.le s))
      (eRS R w
        (p, bC5 (k + w.length) (fun a => aWw a U p (projIcc 0 T aIi.le t))))
      (Icc (0 : ℝ) T) t
    rw [← vZU hR aoV U S hU hS hsource w hp (projIcc 0 T aIi.le t)]
    exact vZS hT aoV U S initial hS z5 heq w hp ht
end vZQ
end PoincareMT.o7G
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000
noncomputable section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.fjo
open anS fjn aw8
universe u v
variable {iota : Type u} {n : ℕ}
private def subExpr (p q : Expr iota n) : Expr iota n := .add p (.neg q)
def eRM (b : Bool) (i j : Fin n) : Expr iota n :=
  .atom (.metric b [] i j)
def cgW (b : Bool) (i j : Fin n) : Expr iota n :=
  .atom (.inverse b i j)
def b1M (e : Fin n → iota) (b : Bool) (a i j : Fin n) : Expr iota n :=
  .atom (.metric b [e a] i j)
def euR (e : Fin n → iota) (aAC b : Bool)
    (a c i j : Fin n) : Expr iota n :=
  if aAC && !b then .constant 0 else .atom (.metric b [e a, e c] i j)
def dSO (e : Fin n → iota) (b : Bool) (k i j : Fin n) : Expr iota n :=
  .mul (.constant (1 / 2)) (Expr.sumFin (fun l =>
    .mul (cgW b k l)
      (subExpr (.add (b1M e b i l j) (b1M e b j l i))
        (b1M e b l i j))))
def ilO (e : Fin n → iota) (b : Bool) (a k l : Fin n) : Expr iota n :=
  .neg (Expr.sumFin (fun s => Expr.sumFin (fun t =>
    .mul (.mul (cgW b k s) (b1M e b a s t)) (cgW b t l))))
def eRN (e : Fin n → iota) (aAC b : Bool)
    (a k i j : Fin n) : Expr iota n :=
  .mul (.constant (1 / 2)) (Expr.sumFin (fun l =>
    .add
      (.mul (ilO e b a k l)
        (subExpr (.add (b1M e b i l j) (b1M e b j l i))
          (b1M e b l i j)))
      (.mul (cgW b k l)
        (subExpr (.add (euR e aAC b a i l j)
          (euR e aAC b a j l i))
          (euR e aAC b a l i j)))))
def ilP (e : Fin n → iota) (aAC b : Bool)
    (i j k l : Fin n) : Expr iota n :=
  .add (subExpr (eRN e aAC b i l j k)
    (eRN e aAC b j l i k))
    (Expr.sumFin (fun m => subExpr
      (.mul (dSO e b m j k) (dSO e b l i m))
      (.mul (dSO e b m i k) (dSO e b l j m))))
def ilQ (e : Fin n → iota) (aAC b : Bool)
    (i j : Fin n) : Expr iota n :=
  Expr.sumFin (fun k => ilP e aAC b k i j k)
def jIL (e : Fin n → iota) (k : Fin n) : Expr iota n :=
  Expr.sumFin (fun a => Expr.sumFin (fun b =>
    .mul (cgW false a b)
      (subExpr (dSO e false k a b) (dSO e true k a b))))
def gB2 (e : Fin n → iota) (aAC : Bool)
    (a k : Fin n) : Expr iota n :=
  Expr.sumFin (fun s => Expr.sumFin (fun t =>
    .add
      (.mul (ilO e false a s t)
        (subExpr (dSO e false k s t) (dSO e true k s t)))
      (.mul (cgW false s t)
        (subExpr (eRN e aAC false a k s t)
          (eRN e aAC true a k s t)))))
def ilR (e : Fin n → iota) (aAC : Bool) (i j : Fin n) : Expr iota n :=
  Expr.sumFin (fun k => .add
    (.add (.mul (jIL e k) (b1M e false k i j))
      (.mul (eRM false k j) (gB2 e aAC i k)))
    (.mul (eRM false i k) (gB2 e aAC j k)))
def dcb (e : Fin n → iota) (aAC : Bool) (i j : Fin n) : Expr iota n :=
  .add (.mul (.constant (-2)) (ilQ e aAC false i j))
    (ilR e aAC i j)
def ilS (e : Fin n → iota) (i j : Fin n) : Expr iota n :=
  Expr.sumFin (fun a => Expr.sumFin (fun b =>
    .mul (cgW false a b) (euR e false true a b i j)))
def d9S (e : Fin n → iota) (i j : Fin n) : Expr iota n :=
  .add (ilS e i j) (dcb e true i j)
section Evaluation
variable {M : Type v} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M] [Fintype iota]
  (F : iota → akQ (n := n) (M := M))
  (G : Bool → M → Matrix (Fin n) (Fin n) ℝ) (e : Fin n → iota)
def byy (aAC b : Bool) (x : M) : boS (n := n) where
  value := G b x
  first a i j := aiC F [e a] (fun y => G b y i j) x
  second a c i j := if aAC && !b then 0 else
    aiC F [e a, e c] (fun y => G b y i j) x
@[simp] theorem vY3 (aAC : Bool) (x : M) :
    byy F G e aAC true x = byy F G e false true x := by
  cases aAC <;> rfl
@[simp] theorem o7i (x : M) :
    byy F G e true false x = cgX (byy F G e false false x) := rfl
theorem lA3 (aAC b : Bool) (k i j : Fin n) (x : M) :
    (dSO e b k i j).eval (aJK F G x) =
      bI8 (byy F G e aAC b x) k i j := by
  simp only [dSO, subExpr, cgW, b1M, Expr.eval, Expr.dC6,
    aJK, byy, bI8, sub_eq_add_neg]
theorem o7j (aAC b : Bool) (a k l : Fin n) (x : M) :
    (ilO e b a k l).eval (aJK F G x) =
      doY (byy F G e aAC b x) a k l := by
  simp only [ilO, cgW, b1M, Expr.eval, Expr.dC6,
    aJK, byy, doY]
theorem o7k (aAC b : Bool) (a c i j : Fin n) (x : M) :
    (euR e aAC b a c i j).eval (aJK F G x) =
      (byy F G e aAC b x).second a c i j := by
  cases aAC <;> cases b <;> rfl
theorem o7l (aAC b : Bool)
    (a k i j : Fin n) (x : M) :
    (eRN e aAC b a k i j).eval (aJK F G x) =
      cBl (byy F G e aAC b x) a k i j := by
  simp only [eRN, subExpr, Expr.eval, Expr.dC6,
    o7j F G e aAC, o7k F G e aAC,
    cgW, b1M, aJK, byy, cBl, sub_eq_add_neg]
theorem vY4 (aAC b : Bool) (i j k l : Fin n) (x : M) :
    (ilP e aAC b i j k l).eval (aJK F G x) =
      euS (byy F G e aAC b x) i j k l := by
  simp only [ilP, subExpr, Expr.eval, Expr.dC6,
    o7l F G e aAC,
    lA3 F G e aAC, euS, sub_eq_add_neg]
theorem vY5 (aAC b : Bool) (i j : Fin n) (x : M) :
    (ilQ e aAC b i j).eval (aJK F G x) =
      doZ (byy F G e aAC b x) i j := by
  simp only [ilQ, Expr.dC6, vY4 F G e aAC, doZ]
theorem vY6 (aAC : Bool) (k : Fin n) (x : M) :
    (jIL e k).eval (aJK F G x) =
      cSg (byy F G e aAC true x)
        (byy F G e aAC false x) k := by
  simp only [jIL, subExpr, Expr.dC6, Expr.eval,
    lA3 F G e aAC, cgW, aJK,
    byy, cSg, sub_eq_add_neg]
theorem vY7 (aAC : Bool) (a k : Fin n) (x : M) :
    (gB2 e aAC a k).eval (aJK F G x) =
      dcc (byy F G e aAC true x)
        (byy F G e aAC false x) a k := by
  simp only [gB2, subExpr, Expr.dC6, Expr.eval,
    o7j F G e aAC, lA3 F G e aAC,
    o7l F G e aAC, cgW, aJK,
    byy, dcc, sub_eq_add_neg]
theorem vY8 (aAC : Bool) (i j : Fin n) (x : M) :
    (ilR e aAC i j).eval (aJK F G x) =
      gB3 (byy F G e aAC true x)
        (byy F G e aAC false x) i j := by
  simp only [ilR, Expr.dC6, Expr.eval, vY6 F G e aAC,
    vY7 F G e aAC, eRM, b1M, aJK,
    fRL, byy, gB3]
theorem o7m (aAC : Bool) (i j : Fin n) (x : M) :
    (dcb e aAC i j).eval (aJK F G x) =
      bXp (byy F G e false true x)
        (byy F G e aAC false x) i j := by
  simp only [dcb, Expr.eval, vY5 F G e aAC,
    vY8 F G e aAC, vY3, bXp]
theorem o7n (i j : Fin n) (x : M) :
    (dcb e true i j).eval (aJK F G x) =
      bXp (byy F G e false true x)
        (cgX (byy F G e false false x)) i j := by
  rw [o7m, o7i]
theorem vY9 (i j : Fin n) (x : M) :
    (ilS e i j).eval (aJK F G x) =
      jIM (G false x) (byy F G e false true x).second i j := by
  simp only [ilS, Expr.dC6, Expr.eval,
    cgW, aJK, o7k F G e false, jIM]
theorem vZa (i j : Fin n) (x : M) :
    (d9S e i j).eval (aJK F G x) =
      jIM (G false x) (byy F G e false true x).second i j +
        bXp (byy F G e false true x)
          (cgX (byy F G e false false x)) i j := by
  rw [d9S, Expr.eval, vY9, o7n]
theorem vZb
    (hG : ∀ b, Ql (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞
      (fun x i j => G b x i j))
    (hdet : ∀ b x, (G b x).det ≠ 0) (aAC : Bool)
    (i j : Fin n) (w : List iota) (x : M) :
    ((dcb e aAC i j).bmP w).eval (aJK F G x) =
      aiC F w (fun y => bXp (byy F G e false true y)
        (byy F G e aAC false y) i j) x := by
  rw [Expr.ilM _ F G hG hdet]
  exact congrArg (fun f : M → ℝ => aiC F w f x)
    (funext (o7m F G e aAC i j))
end Evaluation
section Degree
variable (e : Fin n → iota)
private theorem degree_add_le {p q : Expr iota n} {k : ℕ}
    (hp : p.degree ≤ k) (hq : q.degree ≤ k) : (Expr.add p q).degree ≤ k :=
  max_le hp hq
private theorem degree_sub_le {p q : Expr iota n} {k : ℕ}
    (hp : p.degree ≤ k) (hq : q.degree ≤ k) : (subExpr p q).degree ≤ k :=
  max_le hp hq
private theorem degree_mul_le {p q : Expr iota n} {a b : ℕ}
    (hp : p.degree ≤ a) (hq : q.degree ≤ b) : (Expr.mul p q).degree ≤ a + b :=
  Nat.add_le_add hp hq
theorem jIN (aAC b : Bool) (a c i j : Fin n) :
    (euR e aAC b a c i j).degree ≤ 2 := by
  cases aAC <;> cases b <;> simp [euR, Expr.degree, Atom.weight]
theorem do0 (b : Bool) (k i j : Fin n) :
    (dSO e b k i j).degree ≤ 1 := by
  simp only [dSO, Expr.degree, Nat.zero_add]
  apply Expr.cSf
  intro l
  simp [cgW, b1M, subExpr, Expr.degree, Atom.weight]
theorem jIO (b : Bool) (a k l : Fin n) :
    (ilO e b a k l).degree ≤ 1 := by
  apply Expr.cSf
  intro s
  apply Expr.cSf
  intro t
  simp [cgW, b1M, Expr.degree, Atom.weight]
theorem jIP (aAC b : Bool) (a k i j : Fin n) :
    (eRN e aAC b a k i j).degree ≤ 2 := by
  simp only [eRN, Expr.degree, Nat.zero_add]
  apply Expr.cSf
  intro l
  apply degree_add_le
  · exact degree_mul_le (jIO e b a k l)
      (show (subExpr (.add (b1M e b i l j) (b1M e b j l i))
        (b1M e b l i j)).degree ≤ 1 by
        simp [b1M, subExpr, Expr.degree, Atom.weight])
  · exact degree_mul_le (show (cgW b k l : Expr iota n).degree ≤ 0 from le_rfl)
      (degree_sub_le (degree_add_le (jIN e aAC b a i l j)
        (jIN e aAC b a j l i))
        (jIN e aAC b a l i j))
theorem vZc (aAC b : Bool) (i j k l : Fin n) :
    (ilP e aAC b i j k l).degree ≤ 2 := by
  apply degree_add_le
  · exact degree_sub_le (jIP e aAC b i l j k)
      (jIP e aAC b j l i k)
  · apply Expr.cSf
    intro m
    exact degree_sub_le
      (degree_mul_le (do0 e b m j k) (do0 e b l i m))
      (degree_mul_le (do0 e b m i k) (do0 e b l j m))
theorem vZd (aAC b : Bool) (i j : Fin n) :
    (ilQ e aAC b i j).degree ≤ 2 :=
  Expr.cSf _ _ (fun k => vZc e aAC b k i j k)
theorem o7o (k : Fin n) : (jIL e k).degree ≤ 1 := by
  apply Expr.cSf
  intro a
  apply Expr.cSf
  intro b
  exact degree_mul_le (show (cgW false a b : Expr iota n).degree ≤ 0 from le_rfl)
    (degree_sub_le (do0 e false k a b)
      (do0 e true k a b))
theorem o7p (aAC : Bool) (a k : Fin n) :
    (gB2 e aAC a k).degree ≤ 2 := by
  apply Expr.cSf
  intro s
  apply Expr.cSf
  intro t
  apply degree_add_le
  · exact degree_mul_le (jIO e false a s t)
      (degree_sub_le (do0 e false k s t)
        (do0 e true k s t))
  · exact degree_mul_le (show (cgW false s t : Expr iota n).degree ≤ 0 from le_rfl)
      (degree_sub_le (jIP e aAC false a k s t)
        (jIP e aAC true a k s t))
theorem vZe (aAC : Bool) (i j : Fin n) :
    (ilR e aAC i j).degree ≤ 2 := by
  apply Expr.cSf
  intro k
  apply degree_add_le
  · apply degree_add_le
    · exact degree_mul_le (o7o e k)
        (show (b1M e false k i j).degree ≤ 1 from le_rfl)
    · exact degree_mul_le (show (eRM false k j : Expr iota n).degree ≤ 0 from le_rfl)
        (o7p e aAC i k)
  · exact degree_mul_le (show (eRM false i k : Expr iota n).degree ≤ 0 from le_rfl)
      (o7p e aAC j k)
theorem o7q (aAC : Bool) (i j : Fin n) :
    (dcb e aAC i j).degree ≤ 2 :=
  degree_add_le
    (degree_mul_le (show (Expr.constant (-2) : Expr iota n).degree ≤ 0 from le_rfl)
      (vZd e aAC false i j))
    (vZe e aAC i j)
theorem vZf (aAC : Bool) (i j : Fin n) (w : List iota) :
    ((dcb e aAC i j).bmP w).degree ≤ 2 + w.length :=
  (Expr.lAW w _).trans
    (Nat.add_le_add_right (o7q e aAC i j) w.length)
theorem vZg (i j : Fin n) :
    (ilS e i j).degree ≤ 2 := by
  apply Expr.cSf
  intro a
  apply Expr.cSf
  intro b
  exact degree_mul_le (show (cgW false a b : Expr iota n).degree ≤ 0 from le_rfl)
    (jIN e false true a b i j)
theorem vZh (i j : Fin n) :
    (d9S e i j).degree ≤ 2 :=
  degree_add_le (vZg e i j) (o7q e true i j)
theorem vYC (i j : Fin n) (w : List iota) :
    ((d9S e i j).bmP w).degree ≤ 2 + w.length :=
  (Expr.lAW w _).trans
    (Nat.add_le_add_right (vZh e i j) w.length)
end Degree
section vZi
private theorem euT (p : Expr iota n) (b : Bool) :
    p.aA3 b ≤ p.degree := by
  induction p with
  | constant c => exact le_rfl
  | atom a =>
    cases a with
    | metric c w i j =>
      by_cases h : c = b <;> simp [Expr.aA3, Expr.degree, Atom.weight, h]
    | inverse c i j => exact le_rfl
  | add p q hp hq => exact max_le_max hp hq
  | mul p q hp hq =>
    change max (p.aA3 b) (q.aA3 b) ≤ p.degree + q.degree
    omega
  | neg p hp => exact hp
private theorem fjr {p q : Expr iota n} {k : ℕ}
    (hp : p.aA3 false ≤ k) (hq : q.aA3 false ≤ k) :
    (Expr.add p q).aA3 false ≤ k := max_le hp hq
private theorem ilT {p q : Expr iota n} {k : ℕ}
    (hp : p.aA3 false ≤ k) (hq : q.aA3 false ≤ k) :
    (subExpr p q).aA3 false ≤ k := max_le hp hq
private theorem d9T {p q : Expr iota n} {k : ℕ}
    (hp : p.aA3 false ≤ k) (hq : q.aA3 false ≤ k) :
    (Expr.mul p q).aA3 false ≤ k := max_le hp hq
variable (e : Fin n → iota)
theorem o7r (b : Bool) (a c i j : Fin n) :
    (euR e true b a c i j).aA3 false = 0 := by
  cases b <;> simp [euR, Expr.aA3]
theorem jIQ (b : Bool) (a k i j : Fin n) :
    (eRN e true b a k i j).aA3 false ≤ 1 := by
  apply d9T (show (Expr.constant (1 / 2) : Expr iota n).aA3 false ≤ 1 by
    simp [Expr.aA3])
  apply Expr.dSN
  intro l
  apply fjr
  · apply d9T
    · exact (euT _ false).trans (jIO e b a k l)
    · exact (euT _ false).trans
        (show (subExpr (.add (b1M e b i l j) (b1M e b j l i))
          (b1M e b l i j)).degree ≤ 1 by
          simp [b1M, subExpr, Expr.degree, Atom.weight])
  · apply d9T
    · simp [cgW, Expr.aA3]
    · apply ilT
      · apply fjr <;> rw [o7r] <;> omega
      · rw [o7r]
        omega
theorem vZj (b : Bool) (i j k l : Fin n) :
    (ilP e true b i j k l).aA3 false ≤ 1 := by
  apply fjr
  · exact ilT (jIQ e b i l j k)
      (jIQ e b j l i k)
  · apply Expr.dSN
    intro m
    apply ilT
    · exact d9T
        ((euT _ false).trans (do0 e b m j k))
        ((euT _ false).trans (do0 e b l i m))
    · exact d9T
        ((euT _ false).trans (do0 e b m i k))
        ((euT _ false).trans (do0 e b l j m))
theorem vZk (i j : Fin n) :
    (ilQ e true false i j).aA3 false ≤ 1 :=
  Expr.dSN _ _ _ (fun k => vZj e false k i j k)
theorem o7s (a k : Fin n) :
    (gB2 e true a k).aA3 false ≤ 1 := by
  apply Expr.dSN
  intro s
  apply Expr.dSN
  intro t
  apply fjr
  · apply d9T
    · exact (euT _ false).trans (jIO e false a s t)
    · exact ilT
        ((euT _ false).trans (do0 e false k s t))
        ((euT _ false).trans (do0 e true k s t))
  · apply d9T
    · simp [cgW, Expr.aA3]
    · exact ilT (jIQ e false a k s t)
        (jIQ e true a k s t)
theorem vZl (i j : Fin n) :
    (ilR e true i j).aA3 false ≤ 1 := by
  apply Expr.dSN
  intro k
  apply fjr
  · apply fjr
    · exact d9T
        ((euT _ false).trans (o7o e k))
        (show (b1M e false k i j).aA3 false ≤ 1 by
          simp [b1M, Expr.aA3])
    · exact d9T
        (show (eRM false k j : Expr iota n).aA3 false ≤ 1 by
          simp [eRM, Expr.aA3]) (o7s e i k)
  · exact d9T
      (show (eRM false i k : Expr iota n).aA3 false ≤ 1 by
        simp [eRM, Expr.aA3]) (o7s e j k)
theorem o7t (i j : Fin n) :
    (dcb e true i j).aA3 false ≤ 1 :=
  fjr
    (d9T
      (show (Expr.constant (-2) : Expr iota n).aA3 false ≤ 1 by
        simp [Expr.aA3]) (vZk e i j))
    (vZl e i j)
theorem vZm (i j : Fin n) (w : List iota) :
    ((dcb e true i j).bmP w).aA3 false ≤ 1 + w.length :=
  (Expr.lAX w _ false).trans
    (Nat.add_le_add_right (o7t e i j) w.length)
theorem vZn (i j : Fin n) :
    (ilS e i j).aA3 false = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Expr.dSN
  intro a
  apply Expr.dSN
  intro b
  simp [cgW, euR, Expr.aA3]
theorem vZo (i j : Fin n) :
    (d9S e i j).aA3 false ≤ 1 :=
  fjr (by rw [vZn]; omega)
    (o7t e i j)
theorem vYE (i j : Fin n) (w : List iota) :
    ((d9S e i j).bmP w).aA3 false ≤ 1 + w.length :=
  (Expr.lAX w _ false).trans
    (Nat.add_le_add_right (vZo e i j) w.length)
end vZi
section Compatible
open doU bI6
variable {M : Type v} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [CompactSpace M] [Fintype iota] {p : M} {K : Set M}
  (F : iota → akQ (n := n) (M := M)) (C : cbu (n := n) p K)
  (g0 g : RiemannianMetric n M)
def boT : Bool → M → Matrix (Fin n) (Fin n) ℝ
  | true => C.matrix g0
  | false => C.matrix g
theorem gBZ (b : Bool) :
    Ql (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞
      (fun x i j => boT C g0 g b x i j) := by
  cases b with
  | false => exact C.gBU g
  | true => exact C.gBU g0
theorem gB0 (b : Bool) (x : M) :
    (boT C g0 g b x).det ≠ 0 := by
  cases b with
  | false =>
    exact ((C.matrix g x).isUnit_iff_isUnit_det.mp (C.fjl g x).isUnit).ne_zero
  | true =>
    exact ((C.matrix g0 x).isUnit_iff_isUnit_det.mp (C.fjl g0 x).isUnit).ne_zero
theorem lA4 (x : M) :
    byy (aYa F C) (boT C g0 g) Sum.inl false true x =
      C.jet g0 x := rfl
theorem lA5 (x : M) :
    byy (aYa F C) (boT C g0 g) Sum.inl false false x =
      C.jet g x := rfl
theorem o7c (w : List iota) (f : M → ℝ) :
    aiC (aYa F C) (w.map Sum.inr) f = aiC F w f := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change ae1 (F a)
        (aiC (aYa F C) (w.map Sum.inr) f) =
      ae1 (F a) (aiC F w f)
    rw [ih]
theorem vZp (i j : Fin n) (x : M) :
    (dcb Sum.inl true i j).eval
        (aJK (aYa F C) (boT C g0 g) x) =
      do1 (C.jet g0 x) (cgV (C.jet g x)) i j := by
  change _ = bXp (C.jet g0 x) (cgX (C.jet g x)) i j
  simpa only [lA4, lA5] using
    o7n (aYa F C) (boT C g0 g) Sum.inl i j x
theorem vYR (i j : Fin n) (x : M) :
    (d9S Sum.inl i j).eval
        (aJK (aYa F C) (boT C g0 g) x) =
      bPN (C.matrix g x)⁻¹ (C.jet g0 x).second i j +
        do1 (C.jet g0 x) (cgV (C.jet g x)) i j := by
  change _ = jIM (C.matrix g x) (C.jet g0 x).second i j +
    bXp (C.jet g0 x) (cgX (C.jet g x)) i j
  simpa only [lA4, lA5, boT] using
    vZa (aYa F C) (boT C g0 g) Sum.inl i j x
theorem o7u (i j : Fin n) (w : List iota) (x : M) :
    ((dcb Sum.inl true i j).bmP (w.map Sum.inr)).eval
        (aJK (aYa F C) (boT C g0 g) x) =
      aiC F w (fun y =>
        do1 (C.jet g0 y) (cgV (C.jet g y)) i j) x := by
  change _ = aiC F w (fun y =>
    bXp (C.jet g0 y) (cgX (C.jet g y)) i j) x
  simpa only [o7i, lA4,
    lA5, o7c] using
      vZb (aYa F C) (boT C g0 g) Sum.inl
        (gBZ C g0 g) (gB0 C g0 g)
        true i j (w.map Sum.inr) x
end Compatible
end PoincareMT.fjo
end
end
section
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter Metric
open scoped Topology SchwartzMap ContDiff LineDeriv Manifold
noncomputable section
universe u
namespace PoincareMT.fRI
open bOV bIl bFo
  fJC jIs
  aw8 byw aUD c1L
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem vXS {K U : Set E}
    (hK : Qo K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ cthickening (r + r) K ⊆ U ∧
      ∃ η : 𝓢(E, ℝ), Qv η ∧ tsupport η ⊆ U ∧
        ∀ x ∈ cthickening (4 * r) K, η x = 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  let r : ℝ := δ / 8
  have hr : 0 < r := div_pos hδ (by norm_num)
  have h4δ : 4 * r < δ := by dsimp only [r]; linarith
  obtain ⟨η, bxM, a1o, dN1, bbM⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (𝓘(ℝ, E)) (n := (⊤ : ℕ∞))
      (s := thickening δ K) (t := cthickening (4 * r) K)
      isOpen_thickening isClosed_cthickening
      (cthickening_subset_thickening' hδ h4δ K)
  have jIB : Qv η :=
    HasCompactSupport.of_support_subset_isCompact (hK.cthickening (r := δ))
      (dN1.subset.trans (thickening_subset_cthickening δ K))
  have hηU : tsupport η ⊆ U := by
    apply (closure_minimal _ isClosed_cthickening).trans hδU
    exact dN1.subset.trans (thickening_subset_cthickening δ K)
  refine ⟨r, hr, (cthickening_mono (by dsimp only [r]; linarith) K).trans hδU,
    jIB.toSchwartzMap bxM.contDiff, jIB, hηU, ?_⟩
  intro x hx
  exact (bbM x).mp hx
theorem o6U (φ : 𝓢(E, ℝ)) (hφ : Qv φ)
    {U : Set E} (hU : IsOpen U) (hφU : tsupport φ ⊆ U)
    (f : E → ℝ) (hf : Qn ℝ ∞ f U) (A : 𝓢(E, ℝ))
    (hA : ∀ x ∈ tsupport φ, A x = f x) :
    (cbw φ hφ hU hφU f hf).toLp 2 volume =
      axn A (φ.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(cbw φ hφ hU hφU f hf).coeFn_toLp 2 volume,
    bqu A (φ.toLp 2 volume), φ.coeFn_toLp 2 volume] with x hc hm hφx
  rw [hc, hm, hφx, lAO]
  by_cases hx : x ∈ tsupport φ
  · rw [hA x hx, mul_comm]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero]
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M] [CompactSpace M]
  [Qh M] [Qi M]
  {g : RiemannianMetric n M} (d : byw.Data g)
  (L : aXl d.charts) (a : L.patches)
theorem vXB :
    ∃ r : ℝ, 0 < r ∧ cthickening (r + r) (tsupport (L.aHt a)) ⊆ (L.chart a).target ∧
      ∃ ell : ℝ, 0 < ell ∧ ∃ A : Fin n → Fin n → 𝓢(E, ℝ),
        (∀ i j x, x ∈ thickening (4 * r) (tsupport (L.aHt a)) →
          A i j x = bvW g a.val.1.val i j x) ∧
        ∀ x ∈ cthickening (r + r) (tsupport (L.aHt a)), ∀ ξ : Fin n → ℝ,
          ell * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, A i j x * ξ i * ξ j := by
  obtain ⟨r, hr, h2U, η, hη, hηU, bbM⟩ := vXS
    (jIz d L a) (L.chart a).open_target (ily d L a)
  let A : Fin n → Fin n → 𝓢(E, ℝ) := fun i j =>
    cbw η hη (L.chart a).open_target hηU
      (bvW g a.val.1.val i j)
      (doW g a.val.1.val i j)
  have hA (i j : Fin n) (x : E)
      (hx : x ∈ cthickening (4 * r) (tsupport (L.aHt a))) :
      A i j x = bvW g a.val.1.val i j x := by
    change η x * bvW g a.val.1.val i j x = _
    rw [bbM x hx, one_mul]
  obtain ⟨c, hc, fKn⟩ := anS.vXU
    g a.val.1.val ((jIz d L a).cthickening (r := r + r))
      (by simpa [aXl.chart, a6P.chart] using h2U)
  refine ⟨r, hr, h2U, c / ((n : ℝ) + 1), by positivity, A, ?_, ?_⟩
  · intro i j x hx
    exact hA i j x (thickening_subset_cthickening _ _ hx)
  · intro x hx ξ
    have hx4 : x ∈ cthickening (4 * r) (tsupport (L.aHt a)) :=
      cthickening_mono (by linarith) _ hx
    calc
      _ ≤ ∑ i, ∑ j, bvW g a.val.1.val i j x * ξ i * ξ j := by
        simpa only [anS.quadratic, bvW] using
          vXV hc (anS.bTv g a.val.1.val x)⁻¹
            (fKn x hx) ξ
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hA i j x hx4]
theorem vXW (φ : 𝓢(E, ℝ)) (hφ : Qv φ)
    (hφU : tsupport φ ⊆ (L.chart a).target)
    (A : Fin n → Fin n → 𝓢(E, ℝ))
    (hA : ∀ i j x, x ∈ tsupport φ → A i j x = bvW g a.val.1.val i j x)
    (i j : Fin n) :
    (ilE d L a φ hφ hφU i j).toLp 2 volume =
      axn (A i j) ((∂_{EuclideanSpace.single j (1 : ℝ)} φ).toLp 2 volume) := by
  unfold ilE
  simp only [PiLp.basisFun_apply]
  apply o6U
  intro x hx
  exact hA i j x (SchwartzMap.tsupport_lineDerivOp_subset _ _ hx)
theorem vXX (φ : 𝓢(E, ℝ)) (hφ : Qv φ)
    (hφU : tsupport φ ⊆ (L.chart a).target)
    (A : Fin n → Fin n → 𝓢(E, ℝ)) {V : Set E} (hV : IsOpen V) (hφV : tsupport φ ⊆ V)
    (hA : ∀ i j x, x ∈ V → A i j x = bvW g a.val.1.val i j x)
    (i j : Fin n) :
    (ilF d L a φ hφ hφU i j).toLp 2 volume =
      axn (∂_{EuclideanSpace.single j (1 : ℝ)} (A i j)) (φ.toLp 2 volume) := by
  unfold ilF
  apply o6U
  intro x hx
  have hlocal : (A i j : E → ℝ) =ᶠ[𝓝 x] bvW g a.val.1.val i j := by
    filter_upwards [hV.mem_nhds (hφV hx)] with y hy
    exact hA i j y hy
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hlocal.fderiv_eq]
  simp only [PiLp.basisFun_apply]
def gBO (A : Fin n → Fin n → 𝓢(E, ℝ)) (ab : d.agP)
    (b : d.Value) (z : d.Form) : ahl n :=
  L.aVO a (d.aTD ab b) + bvV d L a ab z -
    ∑ i : Fin n, ∑ j : Fin n,
      axn (∂_{EuclideanSpace.single j (1 : ℝ)} (A i j)) (d.bOG L a ab i z)
theorem vXD
    {r : ℝ} (hr : 0 < r)
    (h2U : cthickening (r + r) (tsupport (L.aHt a)) ⊆ (L.chart a).target)
    (A : Fin n → Fin n → 𝓢(E, ℝ))
    (hA : ∀ i j x, x ∈ thickening (4 * r) (tsupport (L.aHt a)) →
      A i j x = bvW g a.val.1.val i j x)
    {u b : d.Value} (hb : d.euM u b) :
    ∃ z : d.Form, d.inclusion z = u ∧ ‖z‖ ≤ ‖u‖ + ‖b‖ ∧
      ∀ (ab : d.agP) (φ : 𝓢(E, ℝ)) (hφ : Qv φ),
        tsupport φ ⊆ cthickening (r + r) (tsupport (L.aHt a)) →
        (∑ i, ∑ j, inner ℝ (axn (A i j) (d.bOG L a ab i z))
          ((∂_{EuclideanSpace.single j (1 : ℝ)} φ).toLp 2 volume)) =
          inner ℝ (gBO d L a A ab b z) (φ.toLp 2 volume) := by
  obtain ⟨z, hz, hnorm, heq⟩ := vXY d L a hb
  refine ⟨z, hz, hnorm, ?_⟩
  intro ab φ hφ hφK
  have hφU := hφK.trans h2U
  have hφV : tsupport φ ⊆ thickening (4 * r) (tsupport (L.aHt a)) :=
    hφK.trans (cthickening_subset_thickening' (by positivity) (by linarith) _)
  have h := heq ab φ hφ hφU
  simp_rw [vXW d L a φ hφ hφU A
    (fun i j x hx => hA i j x (hφV hx)),
    vXX d L a φ hφ hφU A isOpen_thickening hφV hA,
    ← gtA] at h
  simpa only [gBO, inner_sub_left, sum_inner] using h
end PoincareMT.fRI
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology
open Bundle
noncomputable section
universe u
namespace PoincareMT.cuq
variable {n : ℕ} {M : Type u}
  [Qb M] [T2Space M] [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [CompactSpace M]
def connection (g : RiemannianMetric n M) : aO g :=
  Classical.choice (ctC g)
def eRV (g0 g : RiemannianMetric n M)
    (x : M) : Qc (𝓡 n) x :=
  anS.btI (connection g) (connection g0) x
theorem vVd {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (g0 : RiemannianMetric n M) (hg : RiemannianMetric.ahF g J) :
    Qe (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q : ℝ × M => (⟨q.2, eRV g0 (g q.1) q.2⟩ :
        Qr (𝓡 n) M)) (J ×ˢ Set.univ) := by
  classical
  intro p hp
  let F := anS.oX (n := n) p.2
  let U := (chartAt (Qa ℝ (Fin n)) p.2).source
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) p.2
  have hU : IsOpen U := (chartAt (Qa ℝ (Fin n)) p.2).open_source
  have hpU : p.2 ∈ U := mem_chart_source (Qa ℝ (Fin n)) p.2
  have hF (a : Fin n) : Qe (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (F a)) U :=
    anS.aXO p.2 a
  have cQ : J ×ˢ U ∈ 𝓝[J ×ˢ Set.univ] p := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds (hU.mem_nhds hpU))] with q hq hqU
    exact ⟨hq.1, hqU⟩
  have hbase : ∀ᶠ q in 𝓝[J ×ˢ U] p, q.2 ∈ e.baseSet :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds
        (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p.2)))
  have hG : Qe (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, Fin n → Fin n → ℝ) ∞
      (fun q : ℝ × M => fun a c => (g q.1).inner q.2 (F a q.2) (F c q.2))
      (J ×ˢ U) := by
    apply contMDiffOn_pi_space.mpr
    intro a
    apply contMDiffOn_pi_space.mpr
    intro c
    exact bY.Local.contMDiffOn_family_metric_pair hg (F a) (F c) (hF a) (hF c)
  have hdet : (anS.aq6 (g p.1) F p.2).value.det ≠ 0 :=
    ne_of_gt (anS.euQ (g p.1) F p.2
      (anS.boQ p.2 p.2 hpU)
      (anS.bMh p.2 p.2 hpU)).det_pos
  have hI :=
    (anS.fRs
      (fun a c => (g p.1).inner p.2 (F a p.2) (F c p.2)) hdet).contMDiffAt
      |>.comp_contMDiffWithinAt p (hG p ⟨hp.1, hpU⟩)
  have jU {g' : ℝ → RiemannianMetric n M}
      (h : RiemannianMetric.ahF g' J)
      (D : (t : ℝ) → aO (g' t)) (a c : Fin n) :
      Qy (𝓘(ℝ, ℝ).prod (𝓡 n))
        𝓘(ℝ, Qa ℝ (Fin n)) ∞
        (fun q : ℝ × M =>
          (e (⟨q.2, (D q.1).connection (F c) q.2 (F a q.2)⟩ :
            Qr (𝓡 n) M)).2) (J ×ˢ U) p := by
    have hconn := bY.Local.lzg h D hU (F c) (hF c)
    have aaL : Qe (𝓘(ℝ, ℝ).prod (𝓡 n))
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (fun q : ℝ × M => (⟨q.2, F a q.2⟩ : Qr (𝓡 n) M))
        (J ×ˢ U) :=
      (hF a).comp contMDiffOn_snd (fun _ hq => hq.2)
    have heval := ContMDiffOn.clm_bundle_apply
      (F₁ := Qa ℝ (Fin n)) (F₂ := Qa ℝ (Fin n))
      (E₁ := Qc (𝓡 n)) (E₂ := Qc (𝓡 n))
      (b := fun q : ℝ × M => q.2)
      (ϕ := fun q : ℝ × M => (D q.1).connection (F c) q.2) hconn aaL
    exact (Bundle.contMDiffWithinAt_totalSpace.mp (heval p ⟨hp.1, hpU⟩)).2
  have dSX : RiemannianMetric.ahF (fun _ : ℝ => g0) J :=
    (g0.contMDiff.comp contMDiff_snd).contMDiffOn
  have hterm (a c : Fin n) :=
    (contMDiffWithinAt_pi_space.mp (contMDiffWithinAt_pi_space.mp hI a) c).smul
      ((jU hg (fun t => connection (g t)) a c).sub
        (jU dSX (fun _ => connection g0) a c))
  have hsum := contMDiffWithinAt_finsetSum fun a (_ : a ∈ Finset.univ) =>
    contMDiffWithinAt_finsetSum fun c (_ : c ∈ Finset.univ) => hterm a c
  have hlocal : Qy (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q : ℝ × M => (⟨q.2, eRV g0 (g q.1) q.2⟩ :
        Qr (𝓡 n) M)) (J ×ˢ U) p := by
    apply Bundle.contMDiffWithinAt_totalSpace.mpr
    refine ⟨contMDiffWithinAt_snd, ?_⟩
    apply hsum.congr_of_eventuallyEq_of_mem _ ⟨hp.1, hpU⟩
    filter_upwards [self_mem_nhdsWithin, hbase] with q hq hqe
    change (e (⟨q.2, eRV g0 (g q.1) q.2⟩ : TangentBundle (𝓡 n) M)).2 = _
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hqe]
    unfold eRV
    rw [anS.jH6
      (connection (g q.1)) (connection g0) F q.2
      (anS.boQ p.2 q.2 hq.2)
      (anS.bMh p.2 q.2 hq.2)]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    rw [anS.jH5
      (connection (g q.1)) (connection g0)
      (((hF c q.2 hq.2).contMDiffAt (hU.mem_nhds hq.2)).mdifferentiableAt (by simp)),
      map_sub, e.continuousLinearMapAt_apply_of_mem ℝ hqe,
      e.continuousLinearMapAt_apply_of_mem ℝ hqe]
    rfl
  exact hlocal.mono_of_mem_nhdsWithin cQ
def lBE (g0 g : RiemannianMetric n M) (x : M)
    (u v : Qc (𝓡 n) x) : ℝ :=
  anS.cun (connection g) (eRV g0 g) x u v
def db6 (g0 g : RiemannianMetric n M) (x : M)
    (u v : Qc (𝓡 n) x) : ℝ :=
  -2 * (connection g).e4 x u v + lBE g0 g x u v
def fSd {g0 : RiemannianMetric n M} {J : Set ℝ}
    (P : fRg J g0) (t : ℝ) (x : M)
    (u v : Qc (𝓡 n) x) : ℝ :=
  db6 g0 (P.c1G t) (P.bPJ t x)
    (mfderiv (𝓡 n) (𝓡 n) (P.bPJ t) x u)
    (mfderiv (𝓡 n) (𝓡 n) (P.bPJ t) x v)
def fSe {g0 : RiemannianMetric n M} {J : Set ℝ}
    (P : fRg J g0) (t : ℝ) (x : M)
    (u v : Qc (𝓡 n) x) : ℝ :=
  lBE g0 (P.c1G t) (P.bPJ t x)
    (mfderiv (𝓡 n) (𝓡 n) (P.bPJ t) x u)
    (mfderiv (𝓡 n) (𝓡 n) (P.bPJ t) x v)
theorem v5p {g : ℝ → RiemannianMetric n M}
    {J : Set ℝ} (hg : RiemannianMetric.ahF g J)
    (x : M) (u v : Qc (𝓡 n) x) :
    Qn ℝ ∞ (fun t => (g t).inner x u v) J := by
  have adi := hg.comp
    (contMDiffOn_id.prodMk (contMDiffOn_const (c := x)))
    (show Set.MapsTo (fun t : ℝ => (t, x)) J (J ×ˢ Set.univ) from
      fun _ ht => ⟨ht, Set.mem_univ x⟩)
  have hpair := ContMDiffOn.clm_bundle_apply₂
    (F₁ := Qa ℝ (Fin n)) (F₂ := Qa ℝ (Fin n))
    (F₃ := ℝ) (E₁ := Qc (𝓡 n)) (E₂ := Qc (𝓡 n))
    (E₃ := fun _ : M => ℝ) (b := fun _ : ℝ => x)
    (ψ := fun t => (g t).inner x) adi
    (contMDiffOn_const (c := (⟨x, u⟩ : Qr (𝓡 n) M)))
    (contMDiffOn_const (c := (⟨x, v⟩ : Qr (𝓡 n) M)))
  apply ContMDiffOn.contDiffOn
  intro t ht
  exact (Bundle.contMDiffWithinAt_totalSpace.mp (hpair t ht)).2
theorem o9w {J : Set ℝ}
    (dQ : ℝ → Qw (𝓡 n) (𝓡 n) M M ∞)
    (aaV : Qe (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : ℝ × M => dQ p.1 p.2) (J ×ˢ Set.univ))
    (x : M) (u : Qc (𝓡 n) x) :
    Qe 𝓘(ℝ, ℝ) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun t => (⟨dQ t x, mfderiv (𝓡 n) (𝓡 n) (dQ t) x u⟩ :
        Qr (𝓡 n) M)) J := by
  intro t ht
  have gu7 := aaV (t, x) ⟨ht, Set.mem_univ x⟩
  have hd := ContMDiffWithinAt.mfderivWithin
    (n := ∞) (m := ∞) (f := fun s (y : M) => dQ s y) (g := fun _ : ℝ => x)
    gu7 contMDiffWithinAt_const ht (fun _ _ => Set.mem_univ x)
    (by simp) uniqueMDiffOn_univ
  have amZ : Qy 𝓘(ℝ, ℝ) (𝓡 n) ∞
      (fun s => dQ s x) J t :=
    gu7.comp t (f := fun s : ℝ => (s, x))
      (contMDiffWithinAt_id.prodMk contMDiffWithinAt_const)
      (fun _ hs => ⟨hs, Set.mem_univ x⟩)
  have hu := ContMDiffWithinAt.clm_apply_of_inCoordinates
    (IB₁ := 𝓡 n) (IB₂ := 𝓡 n) (IM := 𝓘(ℝ, ℝ))
    (b₁ := fun _ : ℝ => x) (b₂ := fun s => dQ s x) hd
    (contMDiffWithinAt_const (c := (⟨x, u⟩ : Qr (𝓡 n) M))) amZ
  simpa only [mfderivWithin_univ] using hu
theorem v5q {J : Set ℝ}
    (g : ℝ → RiemannianMetric n M)
    (dQ : ℝ → Qw (𝓡 n) (𝓡 n) M M ∞)
    (hg : RiemannianMetric.ahF g J)
    (aaV : Qe (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : ℝ × M => dQ p.1 p.2) (J ×ˢ Set.univ))
    (x : M) (u v : Qc (𝓡 n) x) :
    Qn ℝ ∞
      (fun q : ℝ × ℝ => (g q.1).inner (dQ q.2 x)
        (mfderiv (𝓡 n) (𝓡 n) (dQ q.2) x u)
        (mfderiv (𝓡 n) (𝓡 n) (dQ q.2) x v)) (J ×ˢ J) := by
  have amZ : Qe 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun t => dQ t x) J :=
    aaV.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ ht => ⟨ht, Set.mem_univ x⟩)
  have hfst : Qe 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      Prod.fst (J ×ˢ J) := contDiff_fst.contMDiff.contMDiffOn
  have hsnd : Qe 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      Prod.snd (J ×ˢ J) := contDiff_snd.contMDiff.contMDiffOn
  have hmap : Qe 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun q : ℝ × ℝ => (q.1, dQ q.2 x)) (J ×ˢ J) :=
    hfst.prodMk (amZ.comp hsnd (fun _ hq => hq.2))
  have d7 := hg.comp hmap (fun _ hq => ⟨hq.1, Set.mem_univ _⟩)
  have hu := (o9w dQ aaV x u).comp
    hsnd (fun _ hq => hq.2)
  have hv := (o9w dQ aaV x v).comp
    hsnd (fun _ hq => hq.2)
  have hp := ContMDiffOn.clm_bundle_apply₂
    (F₁ := Qa ℝ (Fin n)) (F₂ := Qa ℝ (Fin n))
    (F₃ := ℝ) (E₁ := Qc (𝓡 n)) (E₂ := Qc (𝓡 n))
    (E₃ := fun _ : M => ℝ) (b := fun q : ℝ × ℝ => dQ q.2 x)
    (ψ := fun q => (g q.1).inner (dQ q.2 x)) d7 hu hv
  apply ContMDiffOn.contDiffOn
  intro q hq
  exact (Bundle.contMDiffWithinAt_totalSpace.mp (hp q hq)).2
theorem o9x {J : Set ℝ} {U : Set M}
    (dQ : ℝ → Qw (𝓡 n) (𝓡 n) M M ∞)
    (aaV : Qe (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : ℝ × M => dQ p.1 p.2) (J ×ˢ Set.univ))
    (X : (x : M) → Qc (𝓡 n) x)
    (hX : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% X) U) :
    Qe (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => (⟨dQ p.1 p.2,
        mfderiv (𝓡 n) (𝓡 n) (dQ p.1) p.2 (X p.2)⟩ :
          Qr (𝓡 n) M)) (J ×ˢ U) := by
  intro p hp
  have hf : Qy
      ((𝓘(ℝ, ℝ).prod (𝓡 n)).prod (𝓡 n)) (𝓡 n) ∞
      (fun q : (ℝ × M) × M => dQ q.1.1 q.2)
      ((J ×ˢ U) ×ˢ Set.univ) (p, p.2) :=
    (aaV (p.1, p.2) ⟨hp.1, Set.mem_univ _⟩).comp (p, p.2)
      (f := fun q : (ℝ × M) × M => (q.1.1, q.2))
      (contMDiffWithinAt_fst.fst.prodMk contMDiffWithinAt_snd)
      (fun _ hq => ⟨hq.1.1, hq.2⟩)
  have hd := ContMDiffWithinAt.mfderivWithin
    (n := ∞) (m := ∞) (f := fun q : ℝ × M => (dQ q.1 : M → M))
    (g := Prod.snd) hf contMDiffWithinAt_snd hp
    (fun _ _ => Set.mem_univ _) (by simp) uniqueMDiffOn_univ
  have aaL : Qy (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q : ℝ × M => (⟨q.2, X q.2⟩ : Qr (𝓡 n) M)) (J ×ˢ U) p :=
    (hX p.2 hp.2).comp p (f := Prod.snd) contMDiffWithinAt_snd
      (fun (q : ℝ × M) (hq : q ∈ J ×ˢ U) => hq.2)
  have hbase := (aaV.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ U))) p hp
  have happ := ContMDiffWithinAt.clm_apply_of_inCoordinates
    (IB₁ := 𝓡 n) (IB₂ := 𝓡 n) (IM := 𝓘(ℝ, ℝ).prod (𝓡 n))
    (b₁ := Prod.snd) (b₂ := fun q : ℝ × M => dQ q.1 q.2) hd aaL hbase
  simpa only [mfderivWithin_univ] using happ
theorem v5r {J : Set ℝ} {U : Set M}
    (g : ℝ → RiemannianMetric n M)
    (dQ : ℝ → Qw (𝓡 n) (𝓡 n) M M ∞)
    (hg : RiemannianMetric.ahF g J)
    (aaV : Qe (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : ℝ × M => dQ p.1 p.2) (J ×ˢ Set.univ))
    (X Y : (x : M) → Qc (𝓡 n) x)
    (hX : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% X) U)
    (hY : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% Y) U) :
    Qe (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => cgQ (g p.1) (dQ p.1) p.2 (X p.2) (Y p.2))
      (J ×ˢ U) := by
  have hbase := aaV.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ U))
  have d7 := hg.comp (contMDiffOn_fst.prodMk hbase)
    (fun _ hp => ⟨hp.1, Set.mem_univ _⟩)
  have hp := ContMDiffOn.clm_bundle_apply₂
    (F₁ := Qa ℝ (Fin n)) (F₂ := Qa ℝ (Fin n))
    (F₃ := ℝ) (E₁ := Qc (𝓡 n)) (E₂ := Qc (𝓡 n))
    (E₃ := fun _ : M => ℝ) (b := fun p : ℝ × M => dQ p.1 p.2)
    (ψ := fun p => (g p.1).inner (dQ p.1 p.2)) d7
    (o9x dQ aaV X hX)
    (o9x dQ aaV Y hY)
  intro p hpU
  have hs := (Bundle.contMDiffWithinAt_totalSpace.mp (hp p hpU)).2
  change ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
    (fun q : ℝ × M => (g q.1).inner (dQ q.1 q.2)
      (mfderiv (𝓡 n) (𝓡 n) (dQ q.1) q.2 (X q.2))
      (mfderiv (𝓡 n) (𝓡 n) (dQ q.1) q.2 (Y q.2))) (J ×ˢ U) p at hs
  simpa only [ikW] using hs
theorem o9y {J : Set ℝ}
    (g : ℝ → RiemannianMetric n M)
    (dQ : ℝ → Qw (𝓡 n) (𝓡 n) M M ∞)
    (hg : RiemannianMetric.ahF g J)
    (aaV : Qe (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : ℝ × M => dQ p.1 p.2) (J ×ˢ Set.univ)) :
    Qe (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)) →L[ℝ]
        (Qa ℝ (Fin n)) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, cgQ (g p.1) (dQ p.1) p.2⟩ :
        Bundle.TotalSpace ((Qa ℝ (Fin n)) →L[ℝ]
          (Qa ℝ (Fin n)) →L[ℝ] ℝ)
          (fun x : M => Qc (𝓡 n) x →L[ℝ] Qc (𝓡 n) x →L[ℝ] ℝ)))
      (J ×ˢ Set.univ) := by
  intro p hp
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) p.2
  have he : p.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p.2
  let F (a : Qa ℝ (Fin n)) (y : M) : Qc (𝓡 n) y :=
    e.symmL ℝ y a
  have hF (a : Qa ℝ (Fin n)) : Qe (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (F a)) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff (IB := (𝓡 n)) (n := ∞)]
    refine (contMDiffOn_const (c := a)).congr ?_
    intro y hy
    simpa [F, Trivialization.symmL_apply _ hy] using
      congrArg Prod.snd (e.apply_mk_symm hy a)
  have cQ : J ×ˢ e.baseSet ∈ 𝓝[J ×ˢ Set.univ] p := by
    have hpre := continuous_snd.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hpre] with q hq hqe
    exact ⟨hq.1, hqe⟩
  apply (contMDiffWithinAt_hom_bundle _).mpr
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  apply bY.Local.dSw.mpr
  intro a
  apply bY.Local.dSw.mpr
  intro b
  have hpair := v5r g dQ hg aaV (F a) (F b) (hF a) (hF b)
  apply ((hpair p ⟨hp.1, he⟩).mono_of_mem_nhdsWithin cQ).congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [cQ] with q hq
  rw [inCoordinates_apply_eq₂
    (F₁ := EuclideanSpace ℝ (Fin n)) (F₂ := EuclideanSpace ℝ (Fin n)) (F₃ := ℝ)
    (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n)) (E₃ := fun _ : M => ℝ)
    hq.2 hq.2 (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  simp only [F, Trivialization.symmL_apply _ hq.2, e]
theorem fi8 (g : RiemannianMetric n M)
    (dQ : Qw (𝓡 n) (𝓡 n) M M ∞) :
    Ql (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)) →L[ℝ]
        (Qa ℝ (Fin n)) →L[ℝ] ℝ)) ∞
      (fun x : M => (⟨x, cgQ g dQ x⟩ :
        Bundle.TotalSpace ((Qa ℝ (Fin n)) →L[ℝ]
          (Qa ℝ (Fin n)) →L[ℝ] ℝ)
          (fun y : M => Qc (𝓡 n) y →L[ℝ] Qc (𝓡 n) y →L[ℝ] ℝ))) := by
  have hg : RiemannianMetric.ahF (fun _ : ℝ => g) Set.univ :=
    (g.contMDiff.comp contMDiff_snd).contMDiffOn
  have aaV : Qe (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : ℝ × M => dQ p.2) (Set.univ ×ˢ Set.univ) :=
    (dQ.contMDiff.comp contMDiff_snd).contMDiffOn
  have h := o9y (fun _ : ℝ => g) (fun _ : ℝ => dQ) hg aaV
  rw [Set.univ_prod_univ, contMDiffOn_univ] at h
  exact h.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)
def v5s {J : Set ℝ} {g0 : RiemannianMetric n M}
    (g : ℝ → RiemannianMetric n M)
    (dQ : ℝ → Qw (𝓡 n) (𝓡 n) M M ∞)
    (hg : RiemannianMetric.ahF g J)
    (aaV : Qe (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : ℝ × M => dQ p.1 p.2) (J ×ˢ Set.univ))
    (hg0 : g 0 = g0) (bi2 : dQ 0 = Diffeomorph.refl (𝓡 n) M ∞) :
    fRg J g0 where
  c1G := g
  bPJ := dQ
  ikZ := fun t => fi8 (g t) (dQ t)
  o40 := o9y g dQ hg aaV
  lzH := hg0
  lzI := bi2
structure gBu (g0 : RiemannianMetric n M) where
  T : ℝ
  hT : 0 < T
  pullback : fRg (Set.Ico 0 T) g0
  v5t :
    RiemannianMetric.ahF pullback.c1G (Set.Ico 0 T)
  o9z : ∀ t ∈ Set.Ico 0 T, ∀ (x : M)
    (u v : Qc (𝓡 n) x),
    Qp (fun s => (pullback.c1G s).inner x u v)
      (db6 g0 (pullback.c1G t) x u v) (Set.Ico 0 T) t
  v5u : ∀ t ∈ Set.Ico 0 T, ∀ x : M,
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 n)
      (fun s => pullback.bPJ s x) (Set.Ico 0 T) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-eRV g0 (pullback.c1G t) (pullback.bPJ t x)))
  imq : ∀ (t : ℝ) (x : M)
    (u v : Qc (𝓡 n) x), (ℝ × ℝ) →L[ℝ] ℝ
  lB5 : ∀ t ∈ Set.Ico 0 T, ∀ (x : M)
    (u v : Qc (𝓡 n) x),
    HasFDerivWithinAt
      (fun q : ℝ × ℝ =>
        (pullback.c1G q.1).inner (pullback.bPJ q.2 x)
          (mfderiv (𝓡 n) (𝓡 n) (pullback.bPJ q.2) x u)
          (mfderiv (𝓡 n) (𝓡 n) (pullback.bPJ q.2) x v))
      (imq t x u v)
      (Set.Ico 0 T ×ˢ Set.Ico 0 T) (t, t)
  o9A : ∀ t ∈ Set.Ico 0 T, ∀ (x : M)
    (u v : Qc (𝓡 n) x),
    imq t x u v (0, 1) = -fSe pullback t x u v
namespace gBu
def vVf {g0 : RiemannianMetric n M} {T : ℝ} (hT : 0 < T)
    (g : ℝ → RiemannianMetric n M)
    (dQ : ℝ → Qw (𝓡 n) (𝓡 n) M M ∞)
    (hg : RiemannianMetric.ahF g (Set.Ico 0 T))
    (aaV : Qe (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : ℝ × M => dQ p.1 p.2) (Set.Ico 0 T ×ˢ Set.univ))
    (hg0 : g 0 = g0) (bi2 : dQ 0 = Diffeomorph.refl (𝓡 n) M ∞)
    (aXY : ∀ t ∈ Set.Ico 0 T, ∀ (x : M) (u v : Qc (𝓡 n) x),
      Qp (fun s => (g s).inner x u v)
        (db6 g0 (g t) x u v) (Set.Ico 0 T) t)
    (hgen : ∀ t ∈ Set.Ico 0 T, ∀ x : M,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 n) (fun s => dQ s x) (Set.Ico 0 T) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-eRV g0 (g t) (dQ t x)))) :
    gBu g0 := by
  let F (x : M) (u v : Qc (𝓡 n) x) (q : ℝ × ℝ) : ℝ :=
    (g q.1).inner (dQ q.2 x)
      (mfderiv (𝓡 n) (𝓡 n) (dQ q.2) x u)
      (mfderiv (𝓡 n) (𝓡 n) (dQ q.2) x v)
  have hF (t : ℝ) (ht : t ∈ Set.Ico 0 T) (x : M)
      (u v : Qc (𝓡 n) x) :
      HasFDerivWithinAt (F x u v)
        (fderivWithin ℝ (F x u v) (Set.Ico 0 T ×ˢ Set.Ico 0 T) (t, t))
        (Set.Ico 0 T ×ˢ Set.Ico 0 T) (t, t) :=
    ((v5q g dQ hg aaV x u v).differentiableOn
      (by simp) (t, t) ⟨ht, ht⟩).hasFDerivWithinAt
  refine {
    T := T
    hT := hT
    pullback := v5s g dQ hg aaV hg0 bi2
    v5t := hg
    o9z := aXY
    v5u := hgen
    imq := fun t x u v =>
      fderivWithin ℝ (F x u v) (Set.Ico 0 T ×ˢ Set.Ico 0 T) (t, t)
    lB5 := hF
    o9A := ?_ }
  intro t ht x u v
  have sO : Qp (fun s : ℝ => (t, s)) (0, 1)
      (Set.Ico 0 T) t := by
    simpa using (hasDerivWithinAt_const t (Set.Ico 0 T) t).prodMk
      (hasDerivWithinAt_id t (Set.Ico 0 T))
  have hmaps : Set.MapsTo (fun s : ℝ => (t, s))
      (Set.Ico 0 T) (Set.Ico 0 T ×ˢ Set.Ico 0 T) := fun _ hs => ⟨ht, hs⟩
  have hpartial := HasFDerivWithinAt.comp_hasDerivWithinAt t
    (f := fun s : ℝ => (t, s)) (hF t ht x u v) sO hmaps
  have aeF := fiT.vSt
    hT ht (connection (g t)) dQ (eRV g0 (g t)) aaV
    (anS.jJo (connection (g t)) (connection g0))
    (hgen t ht) x u v
  exact (uniqueDiffOn_Ico 0 T t ht).eq_deriv _ hpartial aeF
variable {g0 : RiemannianMetric n M} (A : gBu g0)
theorem v5v (t : ℝ) (ht : t ∈ Set.Ico 0 A.T)
    (x : M) (u v : Qc (𝓡 n) x) :
    A.imq t x u v (1, 0) = fSd A.pullback t x u v := by
  have sO : Qp (fun s : ℝ => (s, t)) (1, 0)
      (Set.Ico 0 A.T) t := by
    simpa using (hasDerivWithinAt_id t (Set.Ico 0 A.T)).prodMk
      (hasDerivWithinAt_const t (Set.Ico 0 A.T) t)
  have hmaps : Set.MapsTo (fun s : ℝ => (s, t))
      (Set.Ico 0 A.T) (Set.Ico 0 A.T ×ˢ Set.Ico 0 A.T) :=
    fun _ hs => ⟨hs, ht⟩
  have hpartial := HasFDerivWithinAt.comp_hasDerivWithinAt t
    (f := fun s : ℝ => (s, t)) (A.lB5 t ht x u v) sO hmaps
  have aXY := A.o9z t ht (A.pullback.bPJ t x)
    (mfderiv (𝓡 n) (𝓡 n) (A.pullback.bPJ t) x u)
    (mfderiv (𝓡 n) (𝓡 n) (A.pullback.bPJ t) x v)
  exact (uniqueDiffOn_Ico 0 A.T t ht).eq_deriv _ hpartial aXY
theorem v5w (t : ℝ) (ht : t ∈ Set.Ico 0 A.T)
    (x : M) (u v : Qc (𝓡 n) x) :
    A.imq t x u v (1, 1) =
      fSd A.pullback t x u v - fSe A.pullback t x u v := by
  have hsplit : ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) := by ext <;> simp
  rw [hsplit, map_add, A.v5v t ht x u v,
    A.o9A t ht x u v, sub_eq_add_neg]
theorem ikX (t : ℝ) (ht : t ∈ Set.Ico 0 A.T)
    (x : M) (u v : Qc (𝓡 n) x) :
    Qp (fun s => (A.pullback.metric s).inner x u v)
      (fSd A.pullback t x u v - fSe A.pullback t x u v)
      (Set.Ico 0 A.T) t := by
  have h := vSA
    A.pullback.c1G A.pullback.bPJ A.pullback.ikZ
    (A.lB5 t ht x u v)
  exact h.congr_deriv (A.v5w t ht x u v)
theorem en7 (x : M) (u v : Qc (𝓡 n) x) :
    Qm
      (fun t => fSd A.pullback t x u v - fSe A.pullback t x u v)
      (Set.Ico 0 A.T) := by
  have hsm := v5p A.pullback.o41 x u v
  have hcont := hsm.continuousOn_derivWithin (uniqueDiffOn_Ico 0 A.T) (by simp)
  apply hcont.congr
  intro t ht
  exact ((A.ikX t ht x u v).derivWithin
    (uniqueDiffOn_Ico 0 A.T t ht)).symm
theorem v5x (t : ℝ) (x : M)
    (u v : Qc (𝓡 n) x) :
    fSd A.pullback t x u v - fSe A.pullback t x u v =
      -2 * (connection (A.pullback.c1G t)).e4 (A.pullback.bPJ t x)
        (mfderiv (𝓡 n) (𝓡 n) (A.pullback.bPJ t) x u)
        (mfderiv (𝓡 n) (𝓡 n) (A.pullback.bPJ t) x v) := by
  exact add_sub_cancel_right _ _
theorem cancellation (t : ℝ) (P : aO (A.pullback.metric t))
    (x : M) (u v : Qc (𝓡 n) x) :
    fSd A.pullback t x u v - fSe A.pullback t x u v =
      -2 * P.e4 x u v := by
  classical
  let D := connection (A.pullback.c1G t)
  let e := (A.pullback.bPJ t).mfderivToContinuousLinearEquiv (by simp) x
  letI : FiniteDimensional ℝ (Qc (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) x
  let b := Module.finBasis ℝ (Qc (𝓡 n) x)
  have asq : P.e4 x u v = D.e4 (A.pullback.bPJ t x) (e u) (e v) := by
    rw [bY.Local.cPb P x u v b,
      bY.Local.cPb D _ (e u) (e v) (b.map e.toLinearEquiv)]
    apply Finset.sum_congr rfl
    intro i _
    have kq := dSz.o4V
      (A.pullback.c1G t) (A.pullback.bPJ t) (A.pullback.ikZ t)
      D P x (b i) u v
    change e (P.curvature x (b i) u v) =
      D.curvature (A.pullback.bPJ t x) (e (b i)) (e u) (e v) at kq
    change b.repr (P.curvature x (b i) u v) i =
      (b.map e.toLinearEquiv).repr
        (D.curvature (A.pullback.bPJ t x) (e (b i)) (e u) (e v)) i
    rw [← kq]
    simp
  rw [A.v5x]
  exact congrArg (fun r : ℝ => -2 * r) asq.symm
def certificate : gBf.Certificate g0 where
  T := A.T
  hT := A.hT
  metric := A.pullback.metric
  connection := fun t => connection (A.pullback.metric t)
  smooth := A.pullback.o41
  initial := A.pullback.lzJ
  source := fSd A.pullback
  dCW := fSe A.pullback
  ikX := A.ikX
  cancellation := fun t _ P x u v => A.cancellation t P x u v
def vVg : jHN.Certificate g0 :=
  A.certificate.toIntegral A.en7
end gBu
end PoincareMT.cuq
end
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J) (hJ : IsOpen J)
  {f : ℝ × M → ℝ} {Φ : ℝ → M → M}
  (hf : Qe (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ univ))
  (hs : Qe (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
    (fun z : ℝ × M => Φ z.1 z.2) (J ×ˢ univ))
  (hΦ : ∀ s ∈ J, ∀ y, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun r => Φ r y) s
    ((1 : ℝ →L[ℝ] ℝ).smulRight
      (-((F.connection s).gradient (fun z => f (s, z)) (Φ s y)))))
include hJ hf hs hΦ
theorem v5K {t : ℝ} (ht : t ∈ J)
    (adR : ∀ y (a b : Qc (𝓡 n) y),
      (F.connection t).e4 y a b + (F.connection t).k8 (fun z => f (t, z)) y a b +
        (1 / (2 * t)) * (F.metric t).inner y a b = 0)
    (x : M) (v w : Qc (𝓡 n) x) :
    Qg (fun s => (F.metric s).inner (Φ s x)
      (mfderiv (𝓡 n) (𝓡 n) (Φ s) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ s) x w))
      ((1 / t) * (F.metric t).inner (Φ t x)
        (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ t) x w)) t := by
  apply (F.v5H hJ hf hs hΦ ht x v w).congr_deriv
  have h := adR (Φ t x)
    (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ t) x w)
  have hcoef : (2 : ℝ) * (1 / (2 * t)) = 1 / t := by
    simp only [one_div, mul_inv_rev]
    ring
  rw [← hcoef]
  linear_combination -2 * h
theorem v5L
    (hzero : ∀ s ∈ J, s ≠ 0)
    (adR : ∀ s ∈ J, ∀ y (a b : Qc (𝓡 n) y),
      (F.connection s).e4 y a b + (F.connection s).k8 (fun z => f (s, z)) y a b +
        (1 / (2 * s)) * (F.metric s).inner y a b = 0)
    {s t : ℝ} (hsJ : s ∈ J) (htJ : t ∈ J) (x : M) (v w : Qc (𝓡 n) x) :
    (F.metric t).inner (Φ t x)
      (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ t) x w) =
      (t / s) * (F.metric s).inner (Φ s x)
        (mfderiv (𝓡 n) (𝓡 n) (Φ s) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ s) x w) := by
  let m : ℝ → ℝ := fun r => (F.metric r).inner (Φ r x)
    (mfderiv (𝓡 n) (𝓡 n) (Φ r) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ r) x w)
  have hd (r : ℝ) (hr : r ∈ J) : Qg m ((1 / r) * m r) r :=
    F.v5K hJ hf hs hΦ hr (adR r hr) x v w
  have hz (r : ℝ) (hr : r ∈ J) : Qg (fun u => m u / u) 0 r := by
    apply ((hd r hr).div (hasDerivAt_id r) (hzero r hr)).congr_deriv
    dsimp only [id_eq]
    field_simp [hzero r hr]
    ring
  have heq : m t / t = m s / s := hJ.is_const_of_deriv_eq_zero F.interval.isPreconnected
    (fun r hr => (hz r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hz r hr).deriv) htJ hsJ
  change m t = (t / s) * m s
  calc
    m t = (m t / t) * t := (div_mul_cancel₀ (m t) (hzero t htJ)).symm
    _ = (m s / s) * t := by rw [heq]
    _ = (t / s) * m s := by ring
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
open Set Topology
universe u
namespace PoincareMT.aaH
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
theorem uY0
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {T : ℝ} (hT : 0 < T) (F : bY 3 M (Icc 0 T))
    (oC : (F.connection 0).bKS) :
    ∀ t ∈ Icc 0 T, (F.connection t).bKS := by
  classical
  let E := Qa ℝ (Fin 3)
  let e := fun c : M ↦ trivializationAt E (Qc (𝓡 3) : M → Type _) c
  obtain ⟨s, K, hK, hKe, hcover⟩ := ljs (n := 3) (M := M)
  let Sphere := Metric.sphere (0 : E) 1
  let C := (i : s) × (K i.1) × Sphere
  let (c : M) : CompactSpace (K c) := isCompact_iff_compactSpace.mp (hK c)
  let : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  let : CompactSpace C := inferInstance
  let X : C → M := fun z ↦ z.2.1.1
  let V : (z : C) → Qc (𝓡 3) (X z) :=
    fun z ↦ (e z.1.1).symmL ℝ (X z) z.2.2.1
  have aaW {w : E} (hw : w ∈ Sphere) : w ≠ 0 := by
    intro hw0
    simp [Sphere, Metric.mem_sphere, hw0] at hw
  have hV (z : C) : V z ≠ 0 := by
    intro hz
    have hw := congrArg ((e z.1.1).continuousLinearMapAt ℝ (X z)) hz
    have he : z.2.2.1 = 0 := by
      have hy : X z ∈ (e z.1.1).baseSet := hKe z.1.1 z.2.1.2
      change (e z.1.1).continuousLinearMapAt ℝ (X z)
        ((e z.1.1).symmL ℝ (X z) z.2.2.1) =
          (e z.1.1).continuousLinearMapAt ℝ (X z) 0 at hw
      rw [(e z.1.1).continuousLinearMapAt_symmL hy, map_zero] at hw
      exact hw
    exact aaW z.2.2.2 he
  let R : ℝ → C → ℝ := fun t z ↦ (F.connection t).e4 (X z) (V z) (V z)
  let G : ℝ → C → ℝ := fun t z ↦ (F.metric t).inner (X z) (V z) (V z)
  let q : ℝ → C → ℝ := fun t z ↦ R t z / G t z
  have hG (t : ℝ) (z : C) : 0 < G t z := (F.metric t).pos (X z) (V z) (hV z)
  have hX : Qq X := by
    apply continuous_sigma
    intro i
    exact continuous_subtype_val.comp continuous_fst
  have hqc : Qq (fun p : (Icc (0 : ℝ) T) × C ↦ q p.1 p.2) := by
    let D := (i : s) × ((K i.1) × Sphere) × Icc (0 : ℝ) T
    let d : C × Icc (0 : ℝ) T ≃ₜ D := Homeomorph.sigmaProdDistrib
    have h : Qq (fun z : D ↦ q z.2.2 ⟨z.1, z.2.1⟩) := by
      apply continuous_sigma
      intro i
      have hp : Qq (fun p : ((K i.1) × Sphere) × Icc (0 : ℝ) T ↦
          (((p.2 : ℝ), (p.1.1 : M)), (p.1.2 : E))) := by fun_prop
      exact (kYh F i.1).comp_continuous hp
        (fun p ↦ ⟨⟨p.2.2, hKe i.1 p.1.1.2⟩, aaW p.1.2.2⟩)
    have hs : Qq (fun p : C × Icc (0 : ℝ) T ↦ q p.2 p.1) :=
      h.comp d.continuous
    exact hs.comp continuous_swap
  have hq : Qm (Function.uncurry q) (Icc 0 T ×ˢ (univ : Set C)) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hmap : Qq (fun p : Icc 0 T ×ˢ (univ : Set C) ↦
        ((⟨p.1.1, p.2.1⟩ : Icc (0 : ℝ) T), p.1.2)) := by fun_prop
    exact hqc.comp hmap
  have oLM (t : ℝ) (y : M) (v : Qc (𝓡 3) y) (r : ℝ) :
      (F.connection t).e4 y (r • v) (r • v) = r ^ 2 * (F.connection t).e4 y v v := by
    obtain ⟨A, hA⟩ := (isSmoothCovariantTensor_ricciEvaluation (F.connection t)).1 y
    have ha := A.map_smul_univ (fun _ ↦ r) ![v, v]
    have daN : (fun i : Fin 2 ↦ r • (![v, v] : Fin 2 → Qc (𝓡 3) y) i) =
        ![r • v, r • v] := by funext i; fin_cases i <;> rfl
    simpa only [daN, ← hA, aO.v9, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, smul_eq_mul, pow_two]
      using ha
  have uY5 (t : ℝ) (y : M) (v : Qc (𝓡 3) y) (r : ℝ) :
      (F.metric t).inner y (r • v) (r • v) = r ^ 2 * (F.metric t).inner y v v := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hcomplete (t m : ℝ) (h : ∀ z : C, m ≤ q t z) :
      ∀ (y : M) (v : Qc (𝓡 3) y),
        m * (F.metric t).inner y v v ≤ (F.connection t).e4 y v v := by
    intro y u
    by_cases hu : u = 0
    · subst u
      have hzero : (F.connection t).e4 y 0 0 = 0 := by
        simpa only [zero_smul, zero_pow (by decide : 2 ≠ 0), zero_mul]
          using oLM t y 0 0
      rw [hzero]
      have aLD : (F.metric t).inner y 0 0 = 0 := by simp
      rw [aLD, mul_zero]
    have caS : y ∈ ⋃ c ∈ s, K c := hcover ▸ mem_univ y
    obtain ⟨c, hc, hyK⟩ := mem_iUnion₂.mp caS
    have hy : y ∈ (e c).baseSet := hKe c hyK
    let a := (e c).continuousLinearMapAt ℝ y u
    have ha : a ≠ 0 := by
      intro ha0
      have hz := congrArg ((e c).symmL ℝ y) ha0
      apply hu
      simpa only [a, (e c).symmL_continuousLinearMapAt hy, map_zero] using hz
    let r := ‖a‖
    have hr : 0 < r := norm_pos_iff.mpr ha
    let w := r⁻¹ • a
    have hw : w ∈ Sphere := by
      change dist w 0 = 1
      rw [dist_zero_right]
      exact norm_smul_inv_norm ha
    let z : C := ⟨⟨c, hc⟩, ⟨⟨y, hyK⟩, ⟨w, hw⟩⟩⟩
    have hzV : V z = r⁻¹ • u := by
      change (e c).symmL ℝ y (r⁻¹ • a) = _
      rw [map_smul, (e c).symmL_continuousLinearMapAt hy]
    have huV : u = r • V z := by
      rw [hzV, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hi : m * (F.metric t).inner y (V z) (V z) ≤
        (F.connection t).e4 y (V z) (V z) := (le_div_iff₀ (hG t z)).mp (h z)
    have d7 : (F.metric t).inner y u u =
        r ^ 2 * (F.metric t).inner y (V z) (V z) :=
      (congrArg (fun w ↦ (F.metric t).inner y w w) huV).trans (uY5 t y (V z) r)
    have asQ : (F.connection t).e4 y u u =
        r ^ 2 * (F.connection t).e4 y (V z) (V z) :=
      (congrArg (fun w ↦ (F.connection t).e4 y w w) huV).trans (oLM t y (V z) r)
    calc
      m * (F.metric t).inner y u u =
          r ^ 2 * (m * (F.metric t).inner y (V z) (V z)) := by
            rw [d7]
            ring
      _ ≤ r ^ 2 * (F.connection t).e4 y (V z) (V z) :=
        mul_le_mul_of_nonneg_left hi (sq_nonneg r)
      _ = (F.connection t).e4 y u u := asQ.symm
  have hscalar : Qq (fun p : (Icc (0 : ℝ) T) × C ↦
      (F.connection p.1).aF (X p.2)) :=
    F.bAa.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk (hX.comp continuous_snd))
      (fun p ↦ ⟨p.1.2, mem_univ (X p.2)⟩)
  obtain ⟨A, hA⟩ := isCompact_univ.bddAbove_image (hscalar.sub hqc).continuousOn
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) (z : C) :
      (F.connection t).aF (X z) - q t z ≤ A :=
    hA ⟨(⟨t, ht⟩, z), mem_univ _, rfl⟩
  let L : ℝ → C → ℝ := fun t z ↦
    (F.connection t).agS (F.connection t).v9 (X z) ![V z, V z]
  let Q : ℝ → C → ℝ := fun t z ↦ (F.connection t).bhf (X z) (V z) (V z)
  let velocity : ℝ → C → ℝ := fun t z ↦ (L t z + Q t z) / G t z + 2 * (q t z) ^ 2
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) (z : C) :
      Qp (fun s ↦ q s z) (velocity t z) (Icc 0 T) t :=
    uY3 F t ht (X z) (V z) (hV z)
  have ai4 (t : ℝ) (ht : t ∈ Ioc 0 T) (z : C)
      (oD : ∀ y : C, q t z ≤ q t y) (atw : q t z ≤ 0) :
      -(-A) * q t z ≤ velocity t z := by
    let m := q t z
    have jG := hcomplete t m oD
    have aag : (F.connection t).e4 (X z) (V z) (V z) =
        m * (F.metric t).inner (X z) (V z) (V z) := by
      exact (div_mul_cancel₀ (R t z) (hG t z).ne').symm
    have ab7 : 0 ≤ L t z :=
      uY4 (F.connection t) m jG (X z) (V z) aag
    have hshift : ∀ v : Qc (𝓡 3) (X z),
        0 ≤ (F.connection t).e4 (X z) v v + (-m) * (F.metric t).inner (X z) v v := by
      intro v
      have h := jG (X z) v
      linarith
    have fMO : (F.connection t).e4 (X z) (V z) (V z) +
        (-m) * (F.metric t).inner (X z) (V z) (V z) = 0 := by rw [aag]; ring
    have a2z : m * ((F.connection t).aF (X z) - m) * G t z ≤
        Q t z + 2 * m * R t z := by
      have h := uY6
        (F.connection t) (X z) (-m) hshift (V z) fMO
      convert! h using 1 <;> ring
    have aev : velocity t z * G t z = L t z + Q t z + 2 * m * R t z := by
      change ((L t z + Q t z) / G t z + 2 * m ^ 2) * G t z = _
      have hr : R t z = m * G t z := aag
      rw [hr]
      field_simp [(hG t z).ne']
    have aQ9 : m * ((F.connection t).aF (X z) - m) ≤ velocity t z := by
      apply (mul_le_mul_iff_left₀ (hG t z)).mp
      nlinarith only [a2z, ab7, aev]
    have hb := hbound t ⟨ht.1.le, ht.2⟩ z
    change (F.connection t).aF (X z) - m ≤ A at hb
    change m ≤ 0 at atw
    change -(-A) * m ≤ velocity t z
    simp only [neg_neg]
    nlinarith only [aQ9, hb, atw]
  have lju (z : C) : 0 ≤ q 0 z := div_nonneg (oC (X z) (V z)) (hG 0 z).le
  have hpres := fMP (K := -A) hT q velocity hq hd ai4 lju
  intro t ht
  change ∀ (y : M) (v : TangentSpace (𝓡 3) y), 0 ≤ (F.connection t).e4 y v v
  simpa only [zero_mul] using hcomplete t 0 (hpres t ht)
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
open Set Topology
universe u
namespace PoincareMT.aaH
section Algebra
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private theorem icb
    (A : MultilinearMap ℝ (fun _ : Fin 4 ↦ E) ℝ)
    (fO : ∀ a b c d, A ![a, b, c, d] = -A ![b, a, c, d])
    (hlast : ∀ a b c d, A ![a, b, c, d] = -A ![a, b, d, c])
    (p q : E) (r d s : ℝ) :
    A ![r • p, d • p + s • q, r • p, d • p + s • q] =
      r ^ 2 * s ^ 2 * A ![p, q, p, q] := by
  have hs0 (a b c f : E) (z : ℝ) :
      A ![z • a, b, c, f] = z * A ![a, b, c, f] := by
    simpa only [Matrix.vecCons, smul_eq_mul] using A.cons_smul ![b, c, f] z a
  have hs1 (a b c f : E) (z : ℝ) :
      A ![a, z • b, c, f] = z * A ![a, b, c, f] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons, smul_eq_mul] using
      (A.curryLeft a).cons_smul ![c, f] z b
  have hs2 (a b c f : E) (z : ℝ) :
      A ![a, b, z • c, f] = z * A ![a, b, c, f] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons, smul_eq_mul] using
      ((A.curryLeft a).curryLeft b).cons_smul ![f] z c
  have hs3 (a b c f : E) (z : ℝ) :
      A ![a, b, c, z • f] = z * A ![a, b, c, f] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons, smul_eq_mul] using
      (((A.curryLeft a).curryLeft b).curryLeft c).cons_smul ![] z f
  have ha1 (a b c f z : E) :
      A ![a, b + c, f, z] = A ![a, b, f, z] + A ![a, c, f, z] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons] using
      (A.curryLeft a).cons_add ![f, z] b c
  have ha3 (a b c f z : E) :
      A ![a, b, c, f + z] = A ![a, b, c, f] + A ![a, b, c, z] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons] using
      (((A.curryLeft a).curryLeft b).curryLeft c).cons_add ![] f z
  have hf (a b c : E) : A ![a, a, b, c] = 0 := by
    linarith only [fO a a b c]
  have hl (a b c : E) : A ![a, b, c, c] = 0 := by
    linarith only [hlast a b c c]
  simp only [hs0, hs2, ha1, ha3, hs1, hs3, hf, hl]
  ring
private theorem ljI
    (A : MultilinearMap ℝ (fun _ : Fin 4 ↦ E) ℝ)
    (fO : ∀ a b c d, A ![a, b, c, d] = -A ![b, a, c, d])
    (hlast : ∀ a b c d, A ![a, b, c, d] = -A ![a, b, d, c])
    (hunit : ∀ p q : E, ‖p‖ = 1 → ‖q‖ = 1 → inner ℝ p q = 0 →
      0 ≤ A ![p, q, p, q]) (u v : E) : 0 ≤ A ![u, v, u, v] := by
  by_cases hu : u = 0
  · subst u
    rw [A.map_coord_zero (0 : Fin 4) rfl]
  let r := ‖u‖
  let p := r⁻¹ • u
  have hp : ‖p‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hu
  have hup : u = r • p := by
    simp [p, r, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu)]
  let d := inner ℝ p v
  let w := v - d • p
  have hvw : v = d • p + w := by dsimp only [w]; abel
  have hpw : inner ℝ p w = 0 := by
    simp [w, d, inner_sub_right, inner_smul_right, hp]
  by_cases hw : w = 0
  · have hv0 : v = d • p + (0 : ℝ) • (0 : E) := by simpa [hw] using hvw
    rw [congrArg₂ (fun a b ↦ A ![a, b, a, b]) hup hv0,
      icb A fO hlast p 0 r d 0]
    simp
  let s := ‖w‖
  let q := s⁻¹ • w
  have hq : ‖q‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hw
  have hpq : inner ℝ p q = 0 := by simp [q, inner_smul_right, hpw]
  have hwq : w = s • q := by
    simp [q, s, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hvq : v = d • p + s • q := by rw [← hwq]; exact hvw
  rw [congrArg₂ (fun a b ↦ A ![a, b, a, b]) hup hvq,
    icb A fO hlast p q r d s]
  exact mul_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg s)) (hunit p q hp hq hpq)
end Algebra
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem gwP (D : aO g) (c y : M)
    (hy : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) c).baseSet) (m : ℝ)
    (hmin : ∀ p ∈ a7S n,
      let e := trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _) c
      m * aj1 g y (e.symmL ℝ y p.1) (e.symmL ℝ y p.2) ≤
        D.jW y (e.symmL ℝ y p.1) (e.symmL ℝ y p.2)
          (e.symmL ℝ y p.1) (e.symmL ℝ y p.2))
    (u v : TangentSpace (𝓡 n) y) : m * aj1 g y u v ≤ D.jW y u v u v := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt E (TangentSpace (𝓡 n) : M → Type _) c
  let f := e.symmL ℝ y
  obtain ⟨R, hR⟩ := (isSmoothCovariantTensor_riemannEvaluation D).1 y
  obtain ⟨G, hG⟩ := (eso g).1 y
  let A : MultilinearMap ℝ (fun _ : Fin 4 ↦ E) ℝ :=
    (R - m • G).compLinearMap (fun _ ↦ f.toLinearMap)
  have hA (a b c d : E) : A ![a, b, c, d] =
      D.jW y (f a) (f b) (f c) (f d) -
        m * (g.inner y (f a) (f c) * g.inner y (f b) (f d) -
          g.inner y (f a) (f d) * g.inner y (f b) (f c)) := by
    simp only [A, MultilinearMap.compLinearMap_apply, ContinuousLinearMap.coe_coe,
      sub_apply, smul_apply,
      smul_eq_mul, ← hR, ← hG, aO.wX, b5P,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have fO (a b c d : E) : A ![a, b, c, d] = -A ![b, a, c, d] := by
    rw [hA, hA, awa D]
    ring
  have hlast (a b c d : E) : A ![a, b, c, d] = -A ![a, b, d, c] := by
    rw [hA, hA, ayW D]
    ring
  have hdiag (a b : E) : A ![a, b, a, b] =
      D.jW y (f a) (f b) (f a) (f b) - m * aj1 g y (f a) (f b) := by
    rw [hA, g.symm y (f b) (f a)]
    simp only [aj1, pow_two]
  have hall (a b : E) : 0 ≤ A ![a, b, a, b] :=
    ljI A fO hlast
      (fun p q hp hq hpq ↦ by
        rw [hdiag]
        exact sub_nonneg.mpr (hmin (p, q) ⟨hp, hq, hpq⟩)) a b
  have h := hall (e.continuousLinearMapAt ℝ y u) (e.continuousLinearMapAt ℝ y v)
  rw [hdiag] at h
  simpa only [f, e.symmL_continuousLinearMapAt hy] using sub_nonneg.mp h
end PoincareMT.aaH
namespace PoincareMT.aaH
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
theorem uYY
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {T : ℝ} (hT : 0 < T) (F : bY 3 M (Icc 0 T))
    (oC : (F.connection 0).ahW) :
    ∀ t ∈ Icc 0 T, (F.connection t).ahW := by
  classical
  let E := Qa ℝ (Fin 3)
  let e := fun c : M ↦ trivializationAt E (Qc (𝓡 3) : M → Type _) c
  obtain ⟨s, K, hK, hKe, hcover⟩ := ljs (n := 3) (M := M)
  let P := a7S 3
  let C := (i : s) × (K i.1) × P
  let (c : M) : CompactSpace (K c) := isCompact_iff_compactSpace.mp (hK c)
  let : CompactSpace P := isCompact_iff_compactSpace.mp (d7C 3)
  let : CompactSpace C := inferInstance
  let X : C → M := fun z ↦ z.2.1.1
  let U : (z : C) → Qc (𝓡 3) (X z) :=
    fun z ↦ (e z.1.1).symmL ℝ (X z) z.2.2.1.1
  let V : (z : C) → Qc (𝓡 3) (X z) :=
    fun z ↦ (e z.1.1).symmL ℝ (X z) z.2.2.1.2
  have hlin (z : C) : LinearIndependent ℝ ![U z, V z] := by
    have hp := z.2.2.2
    have horth : Orthonormal ℝ (![z.2.2.1.1, z.2.2.1.2] : Fin 2 → E) := by
      constructor
      · intro i
        fin_cases i
        · exact hp.1
        · exact hp.2.1
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hp.2.2
        · change inner ℝ z.2.2.1.2 z.2.2.1.1 = 0
          rw [real_inner_comm]
          exact hp.2.2
        · exact (hij rfl).elim
    have hy : X z ∈ (e z.1.1).baseSet := hKe z.1.1 z.2.1.2
    have hinj : Function.Injective ((e z.1.1).symmL ℝ (X z)) := by
      intro a b hab
      have h := congrArg ((e z.1.1).continuousLinearMapAt ℝ (X z)) hab
      simpa only [(e z.1.1).continuousLinearMapAt_symmL hy] using h
    have h := horth.linearIndependent.map' ((e z.1.1).symmL ℝ (X z)).toLinearMap
      (LinearMap.ker_eq_bot.mpr hinj)
    convert! h using 1
    funext i
    fin_cases i <;> rfl
  let R : ℝ → C → ℝ := fun t z ↦ (F.connection t).jW (X z) (U z) (V z) (U z) (V z)
  let G : ℝ → C → ℝ := fun t z ↦ aj1 (F.metric t) (X z) (U z) (V z)
  let q : ℝ → C → ℝ := fun t z ↦ R t z / G t z
  have hG (t : ℝ) (z : C) : 0 < G t z :=
    cAr (F.metric t) (X z) (U z) (V z) (hlin z)
  have hX : Qq X := by
    apply continuous_sigma
    intro i
    exact continuous_subtype_val.comp continuous_fst
  have hqc : Qq (fun p : (Icc (0 : ℝ) T) × C ↦ q p.1 p.2) := by
    let D := (i : s) × ((K i.1) × P) × Icc (0 : ℝ) T
    let d : C × Icc (0 : ℝ) T ≃ₜ D := Homeomorph.sigmaProdDistrib
    have h : Qq (fun z : D ↦ q z.2.2 ⟨z.1, z.2.1⟩) := by
      apply continuous_sigma
      intro i
      have hp : Qq (fun p : ((K i.1) × P) × Icc (0 : ℝ) T ↦
          (((p.2 : ℝ), (p.1.1 : M)), (p.1.2 : E × E))) := by fun_prop
      exact (fMS F i.1).comp_continuous hp
        (fun p ↦ ⟨⟨p.2.2, hKe i.1 p.1.1.2⟩, p.1.2.2⟩)
    have hs : Qq (fun p : C × Icc (0 : ℝ) T ↦ q p.2 p.1) :=
      h.comp d.continuous
    exact hs.comp continuous_swap
  have hq : Qm (Function.uncurry q) (Icc 0 T ×ˢ (univ : Set C)) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hmap : Qq (fun p : Icc 0 T ×ˢ (univ : Set C) ↦
        ((⟨p.1.1, p.2.1⟩ : Icc (0 : ℝ) T), p.1.2)) := by fun_prop
    exact hqc.comp hmap
  have hcomplete (t m : ℝ) (h : ∀ z : C, m ≤ q t z) :
      ∀ (y : M) (a b : Qc (𝓡 3) y),
        m * aj1 (F.metric t) y a b ≤ (F.connection t).jW y a b a b := by
    intro y a b
    have caS : y ∈ ⋃ c ∈ s, K c := hcover ▸ mem_univ y
    obtain ⟨c, hc, hyK⟩ := mem_iUnion₂.mp caS
    apply gwP (F.connection t) c y (hKe c hyK) m _ a b
    intro p hp
    let z : C := ⟨⟨c, hc⟩, ⟨⟨y, hyK⟩, ⟨p, hp⟩⟩⟩
    exact (le_div_iff₀ (hG t z)).mp (h z)
  have hscalar : Qq (fun p : (Icc (0 : ℝ) T) × C ↦
      (F.connection p.1).aF (X p.2)) :=
    F.bAa.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk (hX.comp continuous_snd))
      (fun p ↦ ⟨p.1.2, mem_univ (X p.2)⟩)
  obtain ⟨A, hA⟩ := isCompact_univ.bddAbove_image
    (hscalar.sub (continuous_const.mul hqc)).continuousOn
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) (z : C) :
      (F.connection t).aF (X z) - 2 * q t z ≤ A :=
    hA ⟨(⟨t, ht⟩, z), mem_univ _, rfl⟩
  let L : ℝ → C → ℝ := fun t z ↦
    (F.connection t).agS (F.connection t).wX
      (X z) ![U z, V z, U z, V z]
  let Q : ℝ → C → ℝ := fun t z ↦
    (F.connection t).aMV (X z) (U z) (V z) (U z) (V z)
  let H : ℝ → C → ℝ := fun t z ↦
    -2 * (F.connection t).e4 (X z) (U z) (U z) * (F.metric t).inner (X z) (V z) (V z) -
      2 * (F.metric t).inner (X z) (U z) (U z) * (F.connection t).e4 (X z) (V z) (V z) +
      4 * (F.connection t).e4 (X z) (U z) (V z) * (F.metric t).inner (X z) (U z) (V z)
  let velocity : ℝ → C → ℝ := fun t z ↦
    (L t z + Q t z) / G t z - R t z * H t z / (G t z) ^ 2
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) (z : C) :
      Qp (fun s ↦ q s z) (velocity t z) (Icc 0 T) t :=
    ib9 F t ht (X z) (U z) (V z) (hG t z)
  have ai4 (t : ℝ) (ht : t ∈ Ioc 0 T) (z : C)
      (oD : ∀ y : C, q t z ≤ q t y) (atw : q t z ≤ 0) :
      -(-A) * q t z ≤ velocity t z := by
    let m := q t z
    have jG := hcomplete t m oD
    have aag : (F.connection t).jW (X z) (U z) (V z) (U z) (V z) =
        m * aj1 (F.metric t) (X z) (U z) (V z) :=
      (div_mul_cancel₀ (R t z) (hG t z).ne').symm
    have ab7 : 0 ≤ L t z :=
      uZs (F.connection t)
        m jG (X z) (U z) (V z) aag
    have hshift : ∀ a b : Qc (𝓡 3) (X z),
        0 ≤ (F.connection t).jW (X z) a b a b +
          (-m) * aj1 (F.metric t) (X z) a b := by
      intro a b
      have h := jG (X z) a b
      linarith
    have fMO : (F.connection t).jW (X z) (U z) (V z) (U z) (V z) +
        (-m) * aj1 (F.metric t) (X z) (U z) (V z) = 0 := by rw [aag]; ring
    have a2z : m * ((F.connection t).aF (X z) - 2 * m) * G t z ≤
        Q t z - m * H t z := by
      have h := icc
        (F.connection t) (X z) (-m) hshift (U z) (V z) fMO
      change -(-m) * ((F.connection t).aF (X z) + 2 * (-m)) * G t z ≤
        Q t z + (-m) * H t z at h
      convert! h using 1 <;> ring
    have aev : velocity t z * G t z = L t z + Q t z - m * H t z := by
      change ((L t z + Q t z) / G t z - R t z * H t z / (G t z) ^ 2) * G t z = _
      have hr : R t z = m * G t z := aag
      rw [hr]
      field_simp [(hG t z).ne']
    have aQ9 : m * ((F.connection t).aF (X z) - 2 * m) ≤ velocity t z := by
      apply (mul_le_mul_iff_left₀ (hG t z)).mp
      nlinarith only [a2z, ab7, aev]
    have hb := hbound t ⟨ht.1.le, ht.2⟩ z
    change (F.connection t).aF (X z) - 2 * m ≤ A at hb
    change m ≤ 0 at atw
    change -(-A) * m ≤ velocity t z
    simp only [neg_neg]
    nlinarith only [aQ9, hb, atw]
  have lju (z : C) : 0 ≤ q 0 z := div_nonneg (oC (X z) (U z) (V z)) (hG 0 z).le
  have hpres := fMP (K := -A) hT q velocity hq hd ai4 lju
  intro t ht
  change ∀ (y : M) (a b : TangentSpace (𝓡 3) y),
    0 ≤ (F.connection t).jW y a b a b
  simpa only [zero_mul] using hcomplete t 0 (hpres t ht)
end PoincareMT.aaH
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem p3L {l : M × ℝ → ℝ}
    (hl : Qe ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ l (univ ×ˢ Ioi (0 : ℝ))) :
    Qe ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : M × ℝ => l (z.1, -z.2)) (univ ×ˢ Iio (0 : ℝ)) :=
  hl.comp (contMDiffOn_fst.prodMk contMDiffOn_snd.neg)
    (fun z hz => ⟨mem_univ _, show 0 < -z.2 from neg_pos.mpr hz.2⟩)
theorem zjJ {l : M × ℝ → ℝ}
    (hl : Qe ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ l (univ ×ˢ Ioi (0 : ℝ)))
    (x : M) {t : ℝ} (ht : t < 0) :
    deriv (fun s => l (x, -s)) t = -deriv (fun τ => l (x, τ)) (-t) := by
  have hpoint := hl.contMDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds
    (show (x, -t) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ _, neg_pos.mpr ht⟩))
  have hd : Ja ℝ (fun τ => l (x, τ)) (-t) :=
    (hpoint.comp (-t) (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt.differentiableAt
      (by simp)
  simpa [Function.comp_def] using (hd.hasDerivAt.comp t (hasDerivAt_neg t)).deriv
theorem yB9
    (F : bY n M (Iio (0 : ℝ))) {l : M × ℝ → ℝ}
    (hl : Qe ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ l (univ ×ˢ Ioi (0 : ℝ)))
    (alz : ∀ τ > 0, ∀ x,
      deriv (fun s => l (x, s)) τ - (F.connection (-τ)).laplacian (fun y => l (y, τ)) x +
        (F.metric (-τ)).inner x ((F.connection (-τ)).gradient (fun y => l (y, τ)) x)
          ((F.connection (-τ)).gradient (fun y => l (y, τ)) x) -
        (F.connection (-τ)).aF x + (n : ℝ) / (2 * τ) = 0)
    (hhj : ∀ τ > 0, ∀ x,
      2 * deriv (fun s => l (x, s)) τ +
        (F.metric (-τ)).inner x ((F.connection (-τ)).gradient (fun y => l (y, τ)) x)
          ((F.connection (-τ)).gradient (fun y => l (y, τ)) x) -
        (F.connection (-τ)).aF x + l (x, τ) / τ = 0) :
    ∀ t < 0, ∀ x : M, ∀ v w : Qc (𝓡 n) x,
      (F.connection t).e4 x v w +
        (F.connection t).k8 (fun y => l (y, -t)) x v w +
        (1 / (2 * t)) * (F.metric t).inner x v w = 0 := by
  apply F.zjI (p3L hl)
  · intro t ht x
    have hh := alz (-t) (neg_pos.mpr ht) x
    generalize hs : - -t = s at hh
    have hst : s = t := hs.symm.trans (neg_neg t)
    clear hs
    subst s
    simp only [eSG, zjJ hl x ht]
    linarith
  · intro t ht x
    have hh := alz (-t) (neg_pos.mpr ht) x
    have hj := hhj (-t) (neg_pos.mpr ht) x
    generalize hs : - -t = s at hh hj
    have hst : s = t := hs.symm.trans (neg_neg t)
    clear hs
    subst s
    change -t * (2 * (F.connection t).laplacian (fun y => l (y, -t)) x -
      (F.metric t).inner x ((F.connection t).gradient (fun y => l (y, -t)) x)
        ((F.connection t).gradient (fun y => l (y, -t)) x) +
      (F.connection t).aF x) + l (x, -t) - n = 0
    field_simp [ne_of_lt ht] at hh hj
    nlinarith
end PoincareMT.bY
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem zdV
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hflat : ∀ x, D.iQ x = 0) (p : M)
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w) :
    let e := fun v => g.a91 hc p (L v)
    ContMDiff (𝓡 n) (𝓡 n) ∞ e ∧
      ∀ v, g.c7 e v = innerSL ℝ := by
  dsimp only
  let e := fun v => g.a91 hc p (L v)
  have hlocal (x : EuclideanSpace ℝ (Fin n)) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ e x ∧
        g.c7 e x = innerSL ℝ := by
    let R := ‖x‖ + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hx : x ∈ Metric.ball 0 R := by simp [Metric.mem_ball, R]
    obtain ⟨K, q, hK, hq, hq0, hqd, ow⟩ :=
      g.fGW hc p hR
    let A := L.trans K.symm
    have fDh (u w : EuclideanSpace ℝ (Fin n)) :
        inner ℝ (A u) (A w) = inner ℝ u w := by
      rw [← hK]
      simpa only [A, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.apply_symm_apply] using hL u w
    have bBT (u : EuclideanSpace ℝ (Fin n)) : ‖A u‖ = ‖u‖ := by
      have h := g.d4S p K hK (A u)
      have h' : g.cV p (L u) = ‖A u‖ := by
        simpa only [A, ContinuousLinearEquiv.trans_apply,
          ContinuousLinearEquiv.apply_symm_apply] using h
      exact h'.symm.trans (g.d4S p L hL u)
    have hAx : A x ∈ Metric.ball 0 R := by
      simpa only [Metric.mem_ball, dist_zero_right, bBT] using hx
    have heq : q ∘ A =ᶠ[𝓝 x] e := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      have hAy : A y ∈ Metric.ball 0 R := by
        simpa only [Metric.mem_ball, dist_zero_right, bBT] using hy
      have h := g.eKD hc p hR K q hq0 hqd
        (fun v hv => (ow v hv).1) hAy
      simpa only [Function.comp_apply, A, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.apply_symm_apply, e] using h.symm
    have cXU := hq.contMDiffAt (Metric.isOpen_ball.mem_nhds hAx)
    have zdW : ContMDiffAt (𝓡 n) (𝓡 n) ∞ A x :=
      contMDiffAt_iff_contDiffAt.mpr A.contDiff.contDiffAt
    refine ⟨(cXU.comp x zdW).congr_of_eventuallyEq heq.symm, ?_⟩
    have hzero : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 R := by
      simpa only [Metric.mem_ball, dist_self] using hR
    have hnorm : ∀ u w, g.c7 q 0 u w = inner ℝ u w :=
      g.bZM p
        (hq.contMDiffAt (Metric.isOpen_ball.mem_nhds hzero)) hq0 hqd hK
    have hpull := g.nYI D hq hnorm
      (fun v hv => (ow v hv).1) hAx
      (fun t _ => hflat (q (t • A x)))
      (fun t ht => ((ow (A x) hAx).2 t ht).1)
    ext u w
    have hcomp := g.c7r
      (cXU.mdifferentiableAt (by simp)) A.differentiableAt heq u w
    rw [A.hasFDerivAt.fderiv, hpull] at hcomp
    exact hcomp.symm.trans (fDh u w)
  exact ⟨fun x => (hlocal x).1, fun x => (hlocal x).2⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.eXO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  (Φ : ℝ → M → M) (h0 : ∀ x, Φ 0 x = x)
  (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
  (hs : Ql (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ))
def c1E (t : ℝ) : Qw (𝓡 n) (𝓡 n) M M ∞ where
  toFun := Φ t
  invFun := Φ (-t)
  left_inv x := by rw [← hadd, neg_add_cancel, h0]
  right_inv x := by rw [← hadd, add_neg_cancel, h0]
  contMDiff_toFun := hs.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := hs.comp (contMDiff_const.prodMk contMDiff_id)
variable (g : RiemannianMetric n M)
def metric (t : ℝ) : RiemannianMetric n M :=
  if ht : t < 0 then
    (ac3 g (-t) (neg_pos.mpr ht)).atF
      (c1E Φ h0 hadd hs (-Real.log (-t)))
      (c1E Φ h0 hadd hs (-Real.log (-t))).isLocalDiffeomorph
  else g
theorem do4 {t : ℝ} (ht : t < 0) (x : M)
    (u v : Qc (𝓡 n) x) :
    (metric Φ h0 hadd hs g t).inner x u v =
      (-t) * g.inner (Φ (-Real.log (-t)) x)
        (mfderiv (𝓡 n) (𝓡 n) (Φ (-Real.log (-t))) x u)
        (mfderiv (𝓡 n) (𝓡 n) (Φ (-Real.log (-t))) x v) := by
  rw [metric, dif_pos ht]
  rfl
theorem zcZ : metric Φ h0 hadd hs g (-1) = g := by
  have he : (metric Φ h0 hadd hs g (-1)).inner = g.inner := by
    funext x
    ext u v
    rw [do4 Φ h0 hadd hs g (by norm_num)]
    have hzero : Φ 0 = id := funext h0
    rw [show -Real.log (-(-1 : ℝ)) = 0 by norm_num, hzero]
    simp
  generalize metric Φ h0 hadd hs g (-1) = g' at he ⊢
  cases g'
  cases g
  cases he
  rfl
theorem dDa : RiemannianMetric.ahF
    (metric Φ h0 hadd hs g) (Iio 0) := by
  rintro ⟨t, x⟩ ⟨ht, _⟩
  have hr : Qk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun s : ℝ => -Real.log (-s)) t := by
    apply ContDiffAt.contMDiffAt
    exact ((contDiffAt_id.neg).log (neg_ne_zero.mpr (ne_of_lt ht))).neg
  have hF : Qk (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : ℝ × M => Φ (-Real.log (-p.1)) p.2) (t, x) :=
    (hs _).comp (t, x) ((hr.comp (t, x) contMDiffAt_fst).prodMk contMDiffAt_snd)
  have h := g.zc0
    (F := fun t => Φ (-Real.log (-t))) hF
    (show ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => -p.1) (t, x) from contMDiffAt_fst.neg)
  apply (h.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hneg : ∀ᶠ p : ℝ × M in 𝓝 (t, x), p.1 < 0 :=
    continuousAt_fst (Iio_mem_nhds ht)
  filter_upwards [hneg] with p hp
  congr 1
  ext u v
  exact do4 Φ h0 hadd hs g hp p.2 u v
theorem zc1 (D : aO g) {t : ℝ} (ht : t < 0) (x : M)
    (u v : Qc (𝓡 n) x) :
    (metric Φ h0 hadd hs g t).abj.e4 x u v =
      D.e4 (Φ (-Real.log (-t)) x)
        (mfderiv (𝓡 n) (𝓡 n) (Φ (-Real.log (-t))) x u)
        (mfderiv (𝓡 n) (𝓡 n) (Φ (-Real.log (-t))) x v) := by
  let e := c1E Φ h0 hadd hs (-Real.log (-t))
  have he := (metric Φ h0 hadd hs g t).abj.bgB
    (asA g D (-t) (neg_pos.mpr ht)) isOpen_univ
    e.contMDiff.contMDiffOn
    (fun y _ a b => do4 Φ h0 hadd hs g ht y a b) (mem_univ x) u v
  rw [dj1] at he
  exact he
end PoincareMT.eXO
namespace PoincareMT.akq
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
def zcV (S : akq n M)
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ S.potential)
    (Φ : ℝ → M → M) (h0 : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hs : Ql (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ))
    (hΦ : ∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x)
      (S.connection.gradient S.potential)) : apL S where
  flow :=
    { metric := eXO.metric Φ h0 hadd hs S.metric
      connection t := (eXO.metric Φ h0 hadd hs S.metric t).abj
      interval := ordConnected_Iio
      nontrivial := ⟨-2, by norm_num, -1, by norm_num, by norm_num⟩
      smooth := eXO.dDa Φ h0 hadd hs S.metric
      equation := by
        intro t ht x u v
        rw [eXO.zc1 Φ h0 hadd hs S.metric S.connection ht]
        have hd := S.zc2 hf hs hΦ x u v t ht
        apply (hd.congr_of_eventuallyEq ?_).hasDerivWithinAt
        filter_upwards [Iio_mem_nhds ht] with s hs'
        exact eXO.do4 Φ h0 hadd hs S.metric hs' x u v }
  drH := eXO.zcZ Φ h0 hadd hs S.metric
  ccu t ht := by
    refine ⟨⟨eXO.c1E Φ h0 hadd hs (-Real.log (-t)), ?_⟩⟩
    intro x u v
    rw [abs_of_neg ht]
    exact eXO.do4 Φ h0 hadd hs S.metric ht x u v
end PoincareMT.akq
end
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
  {S : akq 3 M}
theorem apL.qii
    (G : apL S) {t : ℝ} (ht : t < 0) :
    (G.flow.connection t).ahW := by
  obtain ⟨E⟩ := G.ccu t ht
  intro x v w
  rw [(G.flow.connection t).bdj
    (asA S.metric S.connection |t| (abs_pos.mpr ht.ne))
    isOpen_univ E.map.contMDiff.contMDiffOn
    (fun y _ a b => E.inner_eq y a b) (mem_univ x), c7x]
  exact mul_nonneg (abs_nonneg t)
    (S.connection.aLF
      _ (S.cUe _) _ _)
omit [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M] in
private theorem dUb {g h : RiemannianMetric 3 M}
    (D : aO g) (D' : aO h) (heq : g = h)
    (x : M) (v w : Qc (𝓡 3) x) : D.e4 x v w = D'.e4 x v w := by
  subst h
  simp only [aO.e4, D.bHY D']
theorem apL.zjw [CompactSpace M]
    (hC : kD.{u}) (G : apL S)
    (x : M) (v : Qc (𝓡 3) x) (hv : v ≠ 0) :
    0 < S.connection.e4 x v v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨S.metric.toRiemannianMetric⟩
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    S.b2G.continuous.continuousOn
  have zjy (z : Qc (𝓡 3) p) (hz : z ≠ 0) :
      0 < S.connection.e4 p z z := by
    have hmax := S.connection.kKI S.b2G
      (hp.isLocalMax (by simp)) z
    have hs := S.bMT p z z
    have hnorm : 0 < S.metric.inner p z z := real_inner_self_pos.mpr hz
    linarith
  have aap (y : M) (a b : Qc (𝓡 3) y) :
      (G.flow.connection (-1)).e4 y a b = S.connection.e4 y a b :=
    dUb _ _ G.drH y a b
  have hker : bY.Splitting.bcv (G.flow.connection (-1)) p = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    change z = 0
    by_contra hzero
    have hz' := (bY.Splitting.a9b _ _ _).mp hz z
    rw [aap] at hz'
    exact (zjy z hzero).ne' hz'
  have zjz : bY.Splitting.at3 (G.flow.connection (-1)) p = 0 := by
    simp [bY.Splitting.at3, hker]
  let F := Poincare.Geometry.bY.ad8.asr G.flow
    (show Icc (-2 : ℝ) (-1) ⊆ Iio 0 from fun _ hs => lt_of_le_of_lt hs.2 (by norm_num))
    ordConnected_Icc ⟨-2, by simp, -1, by simp, by norm_num⟩
  have hdim := bY.Splitting.eus hC
    (by norm_num : (-2 : ℝ) < -1) F
    (fun t ht => G.qii (lt_of_le_of_lt ht.2 (by norm_num)))
    (show (-1 : ℝ) ∈ Ioc (-2) (-1) by norm_num) x p
  change bY.Splitting.at3 (G.flow.connection (-1)) x =
    bY.Splitting.at3 (G.flow.connection (-1)) p at hdim
  rw [zjz] at hdim
  have hD := hC.acO 3 M S.metric S.connection
  have hnonneg (z : Qc (𝓡 3) x) : 0 ≤ S.connection.e4 x z z :=
    (S.connection.aH9 hD x
      (S.cUe x) z).1
  by_contra hpos
  have hzero : S.connection.e4 x v v = 0 :=
    le_antisymm (le_of_not_gt hpos) (hnonneg v)
  have jef : v ∈ bY.Splitting.bcv (G.flow.connection (-1)) x := by
    apply (bY.Splitting.a9b _ _ _).mpr
    intro w
    rw [aap]
    exact bY.Splitting.dSn
      S.connection hD x hnonneg hzero w
  have qjG : 0 < bY.Splitting.at3 (G.flow.connection (-1)) x := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨v, jef⟩, fun h => hv (congrArg Subtype.val h)⟩
  omega
end PoincareMT
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY
variable {N : Type*} [Qb N]
  [Qd (Qa ℝ (Fin 2)) N] [Qf (𝓡 2) ∞ N]
theorem zeT
    {R : ℝ → ℝ} (mo : ∀ t < 1, 0 < R t)
    (aYO : ∀ t < 1, Qg R (R t ^ 2) t)
    {c : ℝ} (hc : 0 < c) (jG : ∀ t < 1, c / (1 - t) ≤ R t) :
    ∀ t < 1, R t = 1 / (1 - t) := by
  have hinv (s : ℝ) (hs : s < 1) :
      Qg (fun t ↦ (R t)⁻¹) (-1) s := by
    have h := (aYO s hs).inv (mo s hs).ne'
    convert! h using 1
    simp [(mo s hs).ne']
  have hsum (s : ℝ) (hs : s < 1) :
      Qg (fun t ↦ (R t)⁻¹ + t) 0 s := by
    convert! (hinv s hs).add (hasDerivAt_id s) using 1
    norm_num
  let A := (R 0)⁻¹
  have hconstant (s : ℝ) (hs : s < 1) : (R s)⁻¹ + s = A := by
    have h := isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio (1 : ℝ)).isPreconnected
      (fun t ht ↦ (hsum t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hsum t ht).deriv) hs (show (0 : ℝ) ∈ Iio 1 by norm_num)
    simpa only [add_zero] using h
  have yQ (s : ℝ) (hs : s < 1) : (R s)⁻¹ = A - s := by
    linarith [hconstant s hs]
  have qij : 1 ≤ A := by
    by_contra h
    have hA : A < 1 := lt_of_not_ge h
    have hs : (A + 1) / 2 < 1 := by linarith
    have hp := inv_pos.mpr (mo ((A + 1) / 2) hs)
    rw [yQ _ hs] at hp
    linarith
  have hbound (s : ℝ) (hs : s < 1) : c * (A - s) ≤ 1 - s := by
    have h := (div_le_iff₀ (sub_pos.mpr hs)).mp (jG s hs)
    have h' : c / R s ≤ 1 - s :=
      (div_le_iff₀ (mo s hs)).mpr (by nlinarith)
    simpa only [div_eq_mul_inv, yQ s hs] using h'
  have hlim : Tendsto (fun s : ℝ ↦ c * (A - s) - (1 - s))
      (𝓝[<] (1 : ℝ)) (𝓝 (c * (A - 1))) := by
    have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self, sub_zero] using
      ((tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := A)).sub hid)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hid)
  have hprod : c * (A - 1) ≤ 0 := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_nonpos.mpr (hbound s hs)
  have hA : A = 1 := by nlinarith
  intro t ht
  have h := yQ t ht
  rw [hA] at h
  have hi := congrArg Inv.inv h
  simpa only [inv_inv, one_div] using hi
section Ambient
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem zeU
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (hconst : ∀ x y : M,
      (F.connection t).aF x = (F.connection t).aF y)
    (hnorm : ∀ x : M, (F.connection t).z6 x =
      (1 / 2 : ℝ) * (F.connection t).aF x ^ 2)
    (x : M) :
    Qg (fun s ↦ (F.connection s).aF x)
      ((F.connection t).aF x ^ 2) t := by
  have hscalar : (F.connection t).aF =
      fun _ ↦ (F.connection t).aF x := funext fun y ↦ hconst y x
  have ab7 : (F.connection t).laplacian (F.connection t).aF x = 0 := by
    rw [hscalar]
    simp only [aO.laplacian, aO.k8,
      aO.axg, mvfderiv_const,
      zero_apply, sub_self, Finset.sum_const_zero]
  have h := F.gwk ht x
  rw [ab7, hnorm x] at h
  convert! h using 1
  ring
theorem zeN
    (F : bY n M (Iio 1))
    (hconst : ∀ t < 1, ∀ x y : M,
      (F.connection t).aF x = (F.connection t).aF y)
    (hnorm : ∀ t < 1, ∀ x : M, (F.connection t).z6 x =
      (1 / 2 : ℝ) * (F.connection t).aF x ^ 2)
    {c : ℝ} (hc : 0 < c)
    (jG : ∀ t < 1, ∀ x : M, c / (1 - t) ≤ (F.connection t).aF x) :
    ∀ t < 1, ∀ x : M, (F.connection t).aF x = 1 / (1 - t) := by
  intro t ht x
  apply zeT
    (R := fun s ↦ (F.connection s).aF x) ?_ ?_ hc
    (fun s hs ↦ jG s hs x) t ht
  · intro s hs
    exact (div_pos hc (sub_pos.mpr hs)).trans_le (jG s hs x)
  · intro s hs
    exact F.zeU
      (by simpa only [interior_Iio, mem_Iio] using hs) (hconst s hs) (hnorm s hs) x
end Ambient
end PoincareMT.bY
end
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.akq
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
theorem zeA
    (S : akq 3 M) (hD : S.connection.adt) :
    ∃ A : ℝ, ∀ x : M, S.potential x - A ≤
      S.metric.inner x (S.connection.gradient S.potential x)
        (S.connection.gradient S.potential x) := by
  obtain ⟨K, -, hK⟩ := S.a72
  obtain ⟨H, hH⟩ := S.qh7 hD
  refine ⟨3 * K - H, ?_⟩
  intro x
  have hR : S.connection.aF x ≤ 3 * K :=
    (S.connection.b82 x).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hK x)) (by norm_num))
  linarith [hH x]
theorem j3K
    (S : akq 3 M) (hD : S.connection.adt)
    (B : ℝ) :
    ∃ a : ℝ, ∀ x : M, a ≤ S.potential x → B <
      S.metric.inner x (S.connection.gradient S.potential x)
        (S.connection.gradient S.potential x) := by
  obtain ⟨A, hA⟩ := S.zeA hD
  refine ⟨A + B + 1, ?_⟩
  intro x hx
  linarith [hA x]
theorem zel (S : akq 3 M) :
    ∃ p : M, ∀ x : M, S.potential p ≤ S.potential x := by
  let q : M := Classical.choice (inferInstance : Nonempty M)
  obtain ⟨p, hp, hmin⟩ := (S.mmA (S.potential q)).exists_isMinOn
    ⟨q, show S.potential q ≤ S.potential q from le_rfl⟩
    S.b2G.continuous.continuousOn
  refine ⟨p, ?_⟩
  intro x
  by_cases hx : S.potential x ≤ S.potential q
  · exact hmin hx
  · exact hp.trans (le_of_not_ge hx)
theorem zeq
    (S : akq 3 M) (hM : ¬ CompactSpace M) (a : ℝ) :
    ∃ x : M, a < S.potential x := by
  by_contra h
  push Not at h
  apply hM
  have heq : {x : M | S.potential x ≤ a} = univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact h x
  exact isCompact_univ_iff.mp (heq ▸ S.mmA a)
end PoincareMT.akq
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.je
theorem xot
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    [Qh M] [Qi M] [T2Space M] [T3Space M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    {H : ℝ} (hH : 0 < H) (hscalar : H ≤ N.connection.aF N.center) :
    N.carrier ⊆ g.ball N.center
      (H ^ (-1 / 2 : ℝ) * Real.sqrt (1 + N.epsilon) *
        (2 * N.epsilon⁻¹ + Real.sqrt 2 * (Real.pi + 1)) + 1) := by
  have hepsilon := N.epsilon_pos
  have hcenter := N.abQ N.aay
  have jg : N.scale ≤ H ^ (-1 / 2 : ℝ) := by
    rw [N.aye]
    exact Real.rpow_le_rpow_of_nonpos hH hscalar (by norm_num)
  have iu1 := (N.aa3 N.center hcenter).2
  have xg : 0 ≤ 2 * N.epsilon⁻¹ + Real.sqrt 2 * (Real.pi + 1) := by
    positivity
  intro y hy
  have ju := (N.aa3 y hy).2
  have hdiff : |(N.dD y).2 - (N.dD N.center).2| ≤
      2 * N.epsilon⁻¹ := by
    apply abs_le.mpr
    constructor <;> linarith [ju.1, ju.2, iu1.1, iu1.2]
  have hbound := (N.cma hcenter hy).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (add_le_add hdiff le_rfl) (mul_nonneg N.iO.le (Real.sqrt_nonneg _))))
  have afdN := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right jg (Real.sqrt_nonneg (1 + N.epsilon))) xg
  apply ((bqQ N.carrier N.center y).trans hbound).trans_lt
  apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
  linarith
end PoincareMT.je
end
