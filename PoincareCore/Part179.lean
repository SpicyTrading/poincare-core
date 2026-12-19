/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Order.Zorn
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PoincareCore.Part175
import PoincareCore.Part176
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => MeasurableSpace
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => ConnectedSpace
local notation:max "Qi" => IsCompact
local notation:max "Qj" => ContMDiff
local notation:max "Qk" => BorelSpace
local notation:max "Ql" => NormedAddCommGroup
local notation:max "Qm" => OpenPartialHomeomorph
local notation:max "Qn" => ContinuousOn
local notation:max "Qo" => IsContinuousRiemannianBundle
local notation:max "Qp" => ContDiffAt
local notation:max "Qq" => NormedSpace
local notation:max "Qr" => Continuous
local notation:max "Qs" => HasDerivAt
local notation:max "Qt" => ContMDiffAt
local notation:max "Qu" => PreconnectedSpace
local notation:max "Qv" => EMetricSpace
local notation:max "Qw" => ContDiffOn
local notation:max "Qx" => IsMIntegralCurve
local notation:max "Qy" => MeasurableSet
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency true
open scoped Topology unitInterval
noncomputable section
namespace PoincareMT.Proofs.M59.b38
open PoincareMT.Proofs.M02
variable {N S X : Type*} [DecidableEq N] [Nonempty N]
  [Qb S] [T2Space S] [LocallyCompactSpace S] [Qb X]
  (q : b38 (Fin 1) S) (x : X)
omit [DecidableEq N] [Nonempty N] in
theorem nI2
    (F : GenLoop N (GenLoop (Fin 1) X x) GenLoop.const) :
    GenLoop.transpose (a2q q.eGB q.eGC F) =
      q.descend (GenLoop.fBT F) := by
  ext z v
  obtain ⟨w, rfl⟩ := q.surjective z
  change q.descend (F v) (q.map w) = q.descend (GenLoop.fBT F) (q.map w) v
  rw [q.dwE, q.dwE]
  rfl
omit [DecidableEq N] in
theorem aeOK :
    Function.Injective (beL N q.eGB
      (q.eGC (x := x))) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro F G h
  have hFG : GenLoop.Homotopic (a2q q.eGB q.eGC F)
      (a2q q.eGB q.eGC G) := Quotient.exact h
  have ht := GenLoop.sj6 hFG
  rw [q.nI2 x, q.nI2 x] at ht
  have hs := q.aeOL
    (HomotopyGroup.aeOM x) ht
  have hh : GenLoop.Homotopic F G := by
    simpa only [GenLoop.sj7] using GenLoop.aeON hs
  exact Quotient.sound hh
omit [DecidableEq N] [Nonempty N] in
theorem aeOO
    (hpi : Subsingleton (HomotopyGroup N X x)) :
    Function.Surjective (beL N q.eGB
      (q.eGC (x := x))) := by
  let : PathConnectedSpace (GenLoop N X x) := GenLoop.aeOP hpi
  intro a
  refine Quotient.inductionOn a ?_
  intro F
  obtain ⟨b, hb⟩ := q.aeOQ (GenLoop.transpose F)
    (PathConnectedSpace.somePath _ GenLoop.const)
  let G := GenLoop.fBT b
  have ht : (GenLoop.transpose F).Homotopic
      (GenLoop.transpose (a2q q.eGB q.eGC G)) := by
    rw [q.nI2 x, GenLoop.sj7]
    exact hb
  exact ⟨⟦G⟧, Quotient.sound (GenLoop.aeOR.mpr ht).symm⟩
def g4A (hpi : Subsingleton (HomotopyGroup N X x)) :
    HomotopyGroup N (GenLoop (Fin 1) X x) GenLoop.const ≃*
      HomotopyGroup N C(S, X) (ContinuousMap.const S x) :=
  MulEquiv.ofBijective (nIN (N := N) q.eGB q.eGC)
    ⟨q.aeOK x, q.aeOO x hpi⟩
end PoincareMT.Proofs.M59.b38
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Topology unitInterval
open Topology
namespace IsCoveringMap
open PoincareMT.Proofs.M02 PoincareMT.Proofs.M59
variable {E X S N : Type*} [Qb E] [Qb X]
  [Qb S] [T2Space S] [LocallyCompactSpace S]
  [Finite N] [Nontrivial N] {p : E → X}
omit [Finite N] in
theorem aeOg (hp : IsCoveringMap p)
    (q : b38 (Fin 1) S) (c : E)
    (a : GenLoop N C(S, X) (ContinuousMap.const S (p c))) :
    ∃ A : GenLoop N C(S, E) (ContinuousMap.const S c),
      a2q (cFO S ⟨p, hp.continuous⟩) rfl A = a := by
  classical
  let : ContractibleSpace (N → I) := Cube.contractibleSpace N
  let : ContractibleSpace (Fin 1 → I) := Cube.contractibleSpace (Fin 1)
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let z : N → I := fun _ => 0
  let w : Fin 1 → I := fun _ => 0
  have hz : z ∈ Cube.boundary N := ⟨Classical.choice inferInstance, Or.inl rfl⟩
  let f : C((N → I) × (Fin 1 → I), X) :=
    ⟨fun v => a v.1 (q.map v.2), by fun_prop⟩
  have hfzero : p c = f (z, w) :=
    (congrArg (fun g : C(S, X) => g (q.map w)) (GenLoop.boundary a z hz)).symm
  obtain ⟨F, hF, _⟩ := hp.existsUnique_continuousMap_lifts f (z, w) c hfzero
  have r8 (v : N → I) (s : Fin 1 → I) : p (F (v, s)) = a v (q.map s) :=
    congrFun hF.2 (v, s)
  let : Qu (Cube.boundary N) :=
    isPreconnected_iff_preconnectedSpace.mp
      (Cube.sj8 (N := N)).isConnected.isPreconnected
  have fq (v : N → I) (hv : v ∈ Cube.boundary N) (s : Fin 1 → I) :
      F (v, s) = c := by
    have he (b : Cube.boundary N × (Fin 1 → I)) : p (F (b.1, b.2)) = p c :=
      (r8 b.1 b.2).trans
        (congrArg (fun g : C(S, X) => g (q.map b.2))
          (GenLoop.boundary a b.1 b.1.2))
    exact (hp.const_of_comp
      (F.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (fun b b' => (he b).trans (he b').symm)
      (⟨v, hv⟩, s) (⟨z, hz⟩, w)).trans hF.1
  have aiS (v : N → I) (s t : Fin 1 → I) (hst : q.map s = q.map t) :
      F (v, s) = F (v, t) := by
    apply congrFun (hp.eq_of_comp_eq
      (F.continuous.comp (continuous_id.prodMk continuous_const))
      (F.continuous.comp (continuous_id.prodMk continuous_const)) ?_ z
      ((fq z hz s).trans (fq z hz t).symm)) v
    funext u
    exact (r8 u s).trans ((congrArg (a u) hst).trans (r8 u t).symm)
  let Q : C((N → I) × (Fin 1 → I), (N → I) × S) :=
    ⟨fun v => (v.1, q.map v.2), continuous_fst.prodMk (q.map.continuous.comp continuous_snd)⟩
  have hQ : IsQuotientMap Q := by
    apply IsQuotientMap.of_surjective_continuous _ Q.continuous
    rintro ⟨v, s⟩
    obtain ⟨t, rfl⟩ := q.surjective s
    exact ⟨(v, t), rfl⟩
  have xg : Function.FactorsThrough F Q := by
    rintro ⟨v, s⟩ ⟨u, t⟩ h
    have hvu : v = u := congrArg Prod.fst h
    subst u
    exact aiS v s t (congrArg Prod.snd h)
  let G := hQ.lift F xg
  have hG (v : N → I) (s : Fin 1 → I) : G (v, q.map s) = F (v, s) :=
    ContinuousMap.congr_fun (hQ.lift_comp F xg) (v, s)
  let A : GenLoop N C(S, E) (ContinuousMap.const S c) :=
    ⟨⟨fun v => ⟨fun s => G (v, s), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      ContinuousMap.continuous_of_continuous_uncurry _ G.continuous⟩,
      fun v hv => by
        ext s
        obtain ⟨t, rfl⟩ := q.surjective s
        exact (hG v t).trans (fq v hv t)⟩
  refine ⟨A, ?_⟩
  ext v s
  obtain ⟨t, rfl⟩ := q.surjective s
  exact (congrArg p (hG v t)).trans (r8 v t)
omit [Nontrivial N] [T2Space S] [Finite N] in
theorem aeOh [Nonempty N] (hp : IsCoveringMap p)
    (q : b38 (Fin 1) S) (c : E)
    {a b : GenLoop N C(S, X) (ContinuousMap.const S (p c))}
    {l : Path (ContinuousMap.const S (p c)) (ContinuousMap.const S (p c))}
    (H : GenLoop.aYv l a b)
    (A : GenLoop N C(S, E) (ContinuousMap.const S c))
    (hA : a2q (cFO S ⟨p, hp.continuous⟩) rfl A = a) :
    ∃ (c' : E) (hc' : p c' = p c)
      (B : GenLoop N C(S, E) (ContinuousMap.const S c'))
      (L : Path (ContinuousMap.const S c) (ContinuousMap.const S c')),
      Nonempty (GenLoop.aYv L A B) ∧
        a2q (cFO S ⟨p, hp.continuous⟩)
          (djf S ⟨p, hp.continuous⟩ hc') B = b ∧
        ∀ t s, p (L t s) = l t s := by
  classical
  let : Qh S := q.surjective.connectedSpace q.map.continuous
  let z : N → I := fun _ => 0
  have hz : z ∈ Cube.boundary N := ⟨Classical.choice inferInstance, Or.inl rfl⟩
  let F : C((N → I) × S, E) := ⟨fun v => A v.1 v.2, by fun_prop⟩
  let h : C(I × ((N → I) × S), X) :=
    ⟨fun v => H.toHomotopy (v.1, v.2.1) v.2.2, by fun_prop⟩
  have hzero (v : (N → I) × S) : h (0, v) = p (F v) :=
    (congrArg (fun g : C(S, X) => g v.2) (H.toHomotopy.apply_zero v.1)).trans
      (congrArg (fun g : GenLoop N C(S, X) (ContinuousMap.const S (p c)) =>
        g v.1 v.2) hA).symm
  let K := hp.liftHomotopy h F hzero
  have r8 (t : I) (v : N → I) (s : S) :
      p (K (t, (v, s))) = H.toHomotopy (t, v) s :=
    congrFun (hp.liftHomotopy_lifts h F hzero) (t, (v, s))
  have hstart (v : N → I) (s : S) : K (0, (v, s)) = A v s :=
    hp.liftHomotopy_zero h F hzero (v, s)
  have kH (t : I) (v : N → I) (hv : v ∈ Cube.boundary N) (s : S) :
      K (t, (v, s)) = K (t, (z, s)) := by
    apply congrFun (hp.eq_of_comp_eq
      (K.continuous.comp (continuous_id.prodMk continuous_const))
      (K.continuous.comp (continuous_id.prodMk continuous_const)) ?_ 0 ?_) t
    · funext u
      exact (r8 u v s).trans
        ((congrArg (fun g : C(S, X) => g s) (H.bHs u ⟨v, hv⟩)).trans
          ((congrArg (fun g : C(S, X) => g s) (H.bHs u ⟨z, hz⟩)).symm.trans
            (r8 u z s).symm))
    · exact (hstart v s).trans
        ((congrArg (fun g : C(S, E) => g s) (GenLoop.boundary A v hv)).trans
          ((congrArg (fun g : C(S, E) => g s) (GenLoop.boundary A z hz)).symm.trans
            (hstart z s).symm))
  let c' := K (1, (z, q.pole))
  have nI4 (s : S) : p (K (1, (z, s))) = p c :=
    (r8 1 z s).trans
      ((congrArg (fun g : C(S, X) => g s) (H.toHomotopy.apply_one z)).trans
        (congrArg (fun g : C(S, X) => g s) (GenLoop.boundary b z hz)))
  have hc' : p c' = p c := nI4 q.pole
  have j6 (s : S) : K (1, (z, s)) = c' :=
    hp.const_of_comp
      (K.continuous.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id)))
      (fun s t => (nI4 s).trans (nI4 t).symm) s q.pole
  let B : GenLoop N C(S, E) (ContinuousMap.const S c') :=
    ⟨⟨fun v => ⟨fun s => K (1, (v, s)), by fun_prop⟩,
      ContinuousMap.continuous_of_continuous_uncurry _ (by
        change Continuous (fun v : (N → I) × S => K (1, (v.1, v.2)))
        fun_prop)⟩,
      fun v hv => by ext s; exact (kH 1 v hv s).trans (j6 s)⟩
  let L : Path (ContinuousMap.const S c) (ContinuousMap.const S c') :=
    { toFun := fun t => ⟨fun s => K (t, (z, s)), by fun_prop⟩
      continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _ (by
        change Continuous (fun v : I × S => K (v.1, (z, v.2)))
        fun_prop)
      source' := by
        ext s
        exact (hstart z s).trans
          (congrArg (fun g : C(S, E) => g s) (GenLoop.boundary A z hz))
      target' := by ext s; exact j6 s }
  refine ⟨c', hc', B, L, ?_, ?_, ?_⟩
  · exact ⟨{
      toFun := fun v => ⟨fun s => K (v.1, (v.2, s)), by fun_prop⟩
      continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _ (by
        change Continuous (fun v : (I × (N → I)) × S => K (v.1.1, (v.1.2, v.2)))
        fun_prop)
      map_zero_left := by intro v; ext s; exact hstart v s
      map_one_left := by intro v; rfl
      bHs := by intro t v; ext s; exact kH t v v.2 s }⟩
  · ext v s
    exact (r8 1 v s).trans
      (congrArg (fun g : C(S, X) => g s) (H.toHomotopy.apply_one v))
  · intro t s
    exact (r8 t z s).trans
      (congrArg (fun g : C(S, X) => g s) (H.bHs t ⟨z, hz⟩))
end IsCoveringMap
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory HomologicalComplex
universe u
namespace PoincareMT.Proofs.M59
open M02.Topology
variable {J : Type u} [PartialOrder J] [Fintype J]
  {E : Type u} [Qb E] (p : C(E, (aJm J).space))
open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem aePH
    (s : Finset J) (v : J) (aFM : ∀ j ∈ s, j ≤ v → j = v)
    (ha : QuasiIso (SSet.chainComplexMap
      (cXN p (s.erase v)) akY.{u}))
    (hb : QuasiIso (SSet.chainComplexMap
      (cXN p (s.filter (v ≤ ·))) akY.{u}))
    (hl : QuasiIso (SSet.chainComplexMap
      (cXN p (s.filter (v < ·))) akY.{u})) :
    QuasiIso (SSet.chainComplexMap (cXN p s)
      akY.{u}) := by
  classical
  let a := s.erase v
  let b := s.filter (v ≤ ·)
  let l := s.filter (v < ·)
  let D := fun t => eGD p (cVi J) t
  let W := fun t => emf p t
  have hA : W a ⊆ W s := fun _ hx =>
    ske (Finset.erase_subset v s) hx
  have hB : W b ⊆ W s := fun _ hx =>
    ske (Finset.filter_subset _ _) hx
  have hUnion : W a ∪ W b = W s := by
    change p ⁻¹' bpO a ∪ p ⁻¹' bpO b = _
    rw [← Set.preimage_union, aePI]
    rfl
  have aDG : W a ∩ W b = W l := by
    change p ⁻¹' bpO a ∩ p ⁻¹' bpO b = _
    rw [← Set.preimage_inter, aePJ s v aFM]
    rfl
  let U : Set (W s) := Subtype.val ⁻¹' W a
  let V : Set (W s) := Subtype.val ⁻¹' W b
  have hU : IsOpen U := (skf a).preimage
    (p.continuous.comp continuous_subtype_val)
  have hV : IsOpen V := (skf b).preimage
    (p.continuous.comp continuous_subtype_val)
  have hcover : U ∪ V = Set.univ :=
    Set.eq_univ_of_forall (fun x => show x.val ∈ W a ∪ W b from hUnion.symm ▸ x.property)
  let eA := skg (W s) (W a) hA
  let eB := skg (W s) (W b) hB
  let eL := aePK (W s) (W a) (W b) (W l) hA aDG
  let χA := cXN p a ≫ TopCat.toSSet.map
    (TopCat.ofHom (⟨eA, eA.continuous⟩ : C(W a, U)))
  let χB := cXN p b ≫ TopCat.toSSet.map
    (TopCat.ofHom (⟨eB, eB.continuous⟩ : C(W b, V)))
  let χL := cXN p l ≫ TopCat.toSSet.map
    (TopCat.ofHom (⟨eL, eL.continuous⟩ : C(W l, ↥(U ∩ V))))
  let sq : SSet.Subcomplex.BicartSq (D l) (D a) (D b) (D s) := {
    sup_eq := aePO p (cVi J) s v aFM
    inf_eq := by
      have h := congrArg (fun A : (nerve J).Subcomplex =>
        A.preimage (nI8 p (nerve J) (cVi J)))
          (aePP s v)
      exact h }
  apply aePQ U V hU hV hcover sq
    χL χA χB (cXN p s)
  · ext n : 1
    apply ConcreteCategory.hom_ext
    intro z
    apply ((TopCat.of U).toSSetObjEquiv n).injective
    rfl
  · ext n : 1
    apply ConcreteCategory.hom_ext
    intro z
    apply ((TopCat.of V).toSSetObjEquiv n).injective
    rfl
  · ext n : 1
    apply ConcreteCategory.hom_ext
    intro z
    apply ((TopCat.of (W s)).toSSetObjEquiv n).injective
    rfl
  · ext n : 1
    apply ConcreteCategory.hom_ext
    intro z
    apply ((TopCat.of (W s)).toSSetObjEquiv n).injective
    rfl
  · let := hl
    let := kEs eL
    change QuasiIso (((SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj
      akY).map (_ ≫ _))
    rw [Functor.map_comp]
    infer_instance
  · let := ha
    let := kEs eA
    change QuasiIso (((SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj
      akY).map (_ ≫ _))
    rw [Functor.map_comp]
    infer_instance
  · let := hb
    let := kEs eB
    change QuasiIso (((SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj
      akY).map (_ ≫ _))
    rw [Functor.map_comp]
    infer_instance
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
variable {J : Type u} [PartialOrder J] [Fintype J]
  {E : Type u} [Qb E] (p : C(E, (aJm J).space))
theorem aeQD :
    IsEmpty (emf p (∅ : Finset J)) := by
  refine ⟨fun x => ?_⟩
  have h := (d2f (∅ : Finset J) (p x.val)).mp x.property
  obtain ⟨i, hi, _⟩ := h
  exact Finset.notMem_empty i hi
theorem aeQE :
    IsIso (cXN p (∅ : Finset J)) := by
  let := aeQD p
  have (n : SimplexCategoryᵒᵖ) :
      IsIso ((cXN p (∅ : Finset J)).app n) := by
    apply (isIso_iff_bijective _).mpr
    constructor
    · intro a _ _
      exact (Finset.notMem_empty _ (a.property 0)).elim
    · intro y
      exact isEmptyElim
        ((TopCat.of (emf p (∅ : Finset J))).toSSetObjEquiv n y
          (stdSimplex.vertex 0))
  exact NatIso.isIso_of_isIso_app _
theorem aeQt :
    QuasiIso (SSet.chainComplexMap (cXN p (∅ : Finset J))
      akY.{u}) := by
  let := aeQE p
  infer_instance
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
  {E : Type u} [Qb E]
  (p : C(E, (aJm J).space)) (s : Finset J)
def nI9 :
    C(emf p s, bpO s) :=
  ⟨(bpO s).restrictPreimage p,
    (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
def nJb : (buI s).toSSet ⟶
    TopCat.toSSet.obj (TopCat.of (bpO s)) :=
  nJn _ _
    (fun _ z => ⟨fun t => ⟨fBV z.val t,
      sko s z t⟩,
      (fBV z.val).continuous.subtype_mk _⟩) (by
    intro n m f z
    ext t : 1
    apply Subtype.ext
    exact congrArg (fun g => g t) (skn f z.val))
set_option maxHeartbeats 1000000 in
def aeQw :
    (eGD p (cVi J) s).toSSet ≅
      co8 (nI9 p s)
        (buI s).toSSet (nJb s) where
  hom := {
    app n := ↾fun z => ⟨(⟨z.val.val.1, z.property⟩,
      (cXN p s).app n z), by
        apply ((TopCat.of (bpO s)).toSSetObjEquiv n).injective
        ext t : 1
        apply Subtype.ext
        exact congrArg (fun a =>
          (TopCat.of (aJm J).space).toSSetObjEquiv n a t) z.val.property⟩
    naturality {n m} f := by
      apply ConcreteCategory.hom_ext
      intro z
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        rfl
      · apply ((TopCat.of (emf p s)).toSSetObjEquiv m).injective
        rfl }
  inv := {
    app n := ↾fun z => ⟨⟨(z.val.1.val,
      (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
        C(emf p s, E)))).app n z.val.2), by
          apply ((TopCat.of (aJm J).space).toSSetObjEquiv n).injective
          ext t : 1
          exact congrArg (fun a =>
            ((TopCat.of (bpO s)).toSSetObjEquiv n a t).val)
              z.property⟩, z.val.1.property⟩
    naturality {n m} f := by
      apply ConcreteCategory.hom_ext
      intro z
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext rfl
      apply ((TopCat.of E).toSSetObjEquiv m).injective
      rfl }
  hom_inv_id := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext rfl
    apply ((TopCat.of E).toSSetObjEquiv n).injective
    rfl
  inv_hom_id := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Prod.ext rfl
    apply ((TopCat.of (emf p s)).toSSetObjEquiv n).injective
    rfl
theorem aePY :
    (aeQw p s).hom ≫
      dH7 (nI9 p s)
        (buI s).toSSet (nJb s) =
      cXN p s := rfl
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory HomologicalComplex
open scoped Simplicial MonoidalCategory
universe u
namespace PoincareMT.Proofs.M59
open M02.Topology
variable {J : Type u} [PartialOrder J]
  (s : Finset J) (v : J) (hv : v ∈ s) (hmin : ∀ j ∈ s, v ≤ j)
  {E X F : Type u} [Qb E] [Qb X]
  [Qb F] [DiscreteTopology F]
  (p : C(E, X))
  (χ : (buI s).toSSet ⟶ TopCat.toSSet.obj (TopCat.of X))
  (e : E ≃ₜ X × F) (he : ∀ z, p z = (e z).1)
def nJa : C(E, F) :=
  ⟨fun z => (e z).2, continuous_snd.comp e.continuous⟩
theorem aeQd :
    (nJj p (buI s).toSSet χ e he).hom ≫
        (g5e s F).hom =
      dH7 p (buI s).toSSet χ ≫
        TopCat.toSSet.map (TopCat.ofHom (nJa e)) ≫
          (aeQe F).hom := rfl
include hv hmin he in
set_option backward.isDefEq.respectTransparency false in
theorem aePX
    (hret : QuasiIso (SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom (nJa e)))
        akY.{u})) :
    QuasiIso (SSet.chainComplexMap
      (dH7 p (buI s).toSSet χ) akY.{u}) := by
  let T := (SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj akY
  let iso := nJj p (buI s).toSSet χ e he
  let := hret
  let : QuasiIso (T.map (g5e s F).hom) :=
    SSet.aeQf (g5e s F)
      (aeQg s v hv hmin F) akY
  have oL : QuasiIso (T.map (iso.hom ≫ (g5e s F).hom)) := by
    rw [Functor.map_comp]
    infer_instance
  have hcomm := aeQd s p χ e he
  change QuasiIso (T.map ((nJj p
    (buI s).toSSet χ e he).hom ≫ (g5e s F).hom)) at oL
  rw [hcomm, Functor.map_comp, Functor.map_comp] at oL
  exact (quasiIso_iff_comp_right _ _).mp oL
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology unitInterval
universe u
namespace PoincareMT
open Proofs.M02 Proofs.M59
variable {M : Type u} [MetricSpace M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem aeMI
    (hcompact : Qi (univ : Set M)) (n : Nat) (x : M)
    (F : GenLoop (Fin n) C(q9, M) (ContinuousMap.const q9 x)) :
    ∃ G : GenLoop (Fin n) (yW (M := M)) (aky x),
      GenLoop.Homotopic F (a2q Proofs.lT.ceG rfl G) := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  obtain ⟨C, U, hU, hdiag, h0, h1, hfix, hC⟩ :=
    Proofs.lT.eHW (𝓡 3) hcompact 1
  obtain ⟨epsilon, he, iJ⟩ := isCompact_diagonal.exists_thickening_subset_open hU hdiag
  obtain ⟨G, hG, hGc⟩ := sjI n F.val.uncurry x he
  have hGF (v : Fin n → I) (z : q9) : (G v z, F v z) ∈ U := by
    apply iJ
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(F v z, F v z), rfl, ?_⟩
    have hh : dist (G v z) (F v z) < epsilon := hG v z
    simpa only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)] using hh
  have hGb (v : Fin n → I) (hv : v ∈ Cube.boundary (Fin n)) :
      G v = aky x := by
    apply hGc
    intro z
    change F v z = x
    rw [GenLoop.boundary F v hv]
    rfl
  let G' : GenLoop (Fin n) (yW (M := M)) (aky x) := ⟨G, hGb⟩
  let D : C((I × (Fin n → I)) × q9, ℝ × (M × M)) :=
    ⟨fun v => (v.1.1, G v.1.2 v.2, F v.1.2 v.2),
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        ((Proofs.lT.d3m.comp
          ((G.continuous.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)).prodMk
          (by fun_prop))⟩
  have hCD : Qr (fun v => C (D v)) := continuous_iff_continuousAt.mpr fun v =>
    (hC (D v) ⟨v.1.1.property, hGF v.1.2 v.2⟩).continuousAt.comp D.continuous.continuousAt
  let J : C(I × (Fin n → I), C(q9, M)) := (⟨fun v => C (D v), hCD⟩ : C(_, M)).curry
  refine ⟨G', ⟨{ toContinuousMap := J, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩⟩
  · intro v
    ext z
    exact h0 _ _
  · intro v
    ext z
    exact h1 _ (hGF v z)
  · intro t v hv
    ext z
    change C (t, G v z, F v z) = F v z
    rw [hGb v hv, GenLoop.boundary F v hv]
    exact hfix t x
theorem aeMJ
    (hcompact : Qi (univ : Set M)) (n : Nat) (x : M) :
    Function.Injective (beL (Fin n) Proofs.lT.ceG
      (rfl : Proofs.lT.ceG (aky x) = ContinuousMap.const q9 x)) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro F G h
  have hFG : GenLoop.Homotopic (a2q Proofs.lT.ceG rfl F)
      (a2q Proofs.lT.ceG rfl G) := Quotient.exact h
  obtain ⟨H⟩ := hFG
  let J : C(I × ((Fin n → I) × q9), M) :=
    ⟨fun v => H (v.1, v.2.1) v.2.2, by fun_prop⟩
  apply Quotient.sound
  exact aeMK hcompact n x F G J
    (fun v z => congrArg (fun f : C(q9, M) => f z) (H.apply_zero v))
    (fun v z => congrArg (fun f : C(q9, M) => f z) (H.apply_one v))
    (fun t v hv z =>
      (congrArg (fun f : C(q9, M) => f z) (H.eq_fst t hv)).trans
        (congrArg (fun gamma : yW (M := M) => gamma z) (GenLoop.boundary F v hv)))
theorem aeML
    (hcompact : Qi (univ : Set M)) (n : Nat) (x : M) :
    Function.Surjective (beL (Fin n) Proofs.lT.ceG
      (rfl : Proofs.lT.ceG (aky x) = ContinuousMap.const q9 x)) := by
  intro a
  refine Quotient.inductionOn a ?_
  intro F
  obtain ⟨G, h⟩ := aeMI hcompact n x F
  exact ⟨⟦G⟧, Quotient.sound h.symm⟩
noncomputable def aeMM
    (hcompact : Qi (univ : Set M)) (n : Nat) [Nonempty (Fin n)] (x : M) :
    HomotopyGroup.Pi n (yW (M := M)) (aky x) ≃*
      HomotopyGroup.Pi n C(q9, M) (ContinuousMap.const q9 x) :=
  MulEquiv.ofBijective (nIN (N := Fin n) Proofs.lT.ceG rfl)
    ⟨aeMJ hcompact n x,
      aeML hcompact n x⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory Limits HomologicalComplex
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace PoincareMT.Proofs.M59
open M02.Topology
variable (P02 : bLV.{u})
  {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M] [SimplyConnectedSpace M]
include P02
theorem aeOd (f : C(M, M)) (N : ℕ) (hN : 3 ≤ N) :
    (∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i *
      LinearMap.trace ℤ (ayQ M i)
        (homologyMap (aju.map (TopCat.ofHom f)) i).hom) =
      1 - LinearMap.trace ℤ (ayQ M 3)
        (homologyMap (aju.map (TopCat.ofHom f)) 3).hom := by
  classical
  let T (i : ℕ) := LinearMap.trace ℤ (ayQ M i)
    (homologyMap (aju.map (TopCat.ofHom f)) i).hom
  have ht (i : ℕ) : (-1 : ℤ) ^ i * T i =
      (if i = 0 then 1 else 0) + (if i = 3 then -T 3 else 0) := by
    by_cases hi : i = 0
    · subst i
      simp [T, aeN8]
    by_cases hi3 : i = 3
    · subst i
      norm_num
    · have hz := nIV P02 (M := M) i hi hi3
      have hm : homologyMap (aju.map (TopCat.ofHom f)) i = 0 :=
        hz.eq_of_tgt _ _
      simp only [T, hm, ModuleCat.hom_zero, map_zero, mul_zero, hi, hi3,
        ↓reduceIte, add_zero]
  change (∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * T i) = 1 - T 3
  simp_rw [ht]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_add_one_iff,
    Nat.zero_le, hN, ↓reduceIte, sub_eq_add_neg]
theorem aeN0
    (f : C(M, M)) (C : ChainComplex (ModuleCat.{u} ℤ) ℕ)
    [∀ i, Module.Free ℤ (C.X i)] [∀ i, Module.Finite ℤ (C.X i)]
    (F : C ⟶ C) (e : ∀ i, C.homology i ≅ ayQ M i)
    (he : ∀ i, homologyMap F i ≫ (e i).hom = (e i).hom ≫
      homologyMap (aju.map (TopCat.ofHom f)) i)
    (N : ℕ) (hN : 3 ≤ N) (htop : C.d (N + 1) N = 0)
    (htrace : C.fBI F N = 0) :
    dri f = LinearMap.id := by
  let hfree (i : ℕ) := aeN6 P02 (M := M) i
  let hfinite (i : ℕ) := aeN7 P02 (M := M) i
  let afKY (i : ℕ) := Module.Free.of_equiv (e i).toLinearEquiv.symm
  let afKZ (i : ℕ) := ChainComplex.kd5 (C := C) i
  have hsum := ChainComplex.aeOe F N htop
  have heq (i : ℕ) := ModuleCat.kEn (e i) (homologyMap F i)
    (homologyMap (aju.map (TopCat.ofHom f)) i) (he i)
  simp_rw [heq] at hsum
  rw [aeOd P02 f N hN, htrace] at hsum
  apply aeN9 f
  exact (sub_eq_zero.mp hsum.symm).symm
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology unitInterval
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
  [T2Space M]
theorem aeNt
    (hcompact : Qi (univ : Set M)) (gamma : yW (M := M))
    (kN : a9Q gamma) :
    ∃ p : M, Nonempty (Path gamma (aky p)) := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 3) M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨f, hf, hb⟩ := kN
  let F : C((Fin 0 → I), yW (M := M)) := ContinuousMap.const _ gamma
  let G : C((Fin 0 → I), yW (M := M)) := ContinuousMap.const _ (aky (f 0))
  let H : C(I × ((Fin 0 → I) × q9), M) :=
    ⟨fun q => f ((1 - (q.1 : ℝ)) • q.2.2.val), hf.comp
      ((continuous_const.sub continuous_fst.subtype_val).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))⟩
  have h0 (v : Fin 0 → I) (z : q9) : H (0, (v, z)) = F v z := by
    change f ((1 - (0 : ℝ)) • z.val) = gamma z
    simpa only [sub_zero, one_smul] using hb z
  have h1 (v : Fin 0 → I) (z : q9) : H (1, (v, z)) = G v z := by
    change f ((1 - (1 : ℝ)) • z.val) = f 0
    rw [sub_self, zero_smul]
  obtain ⟨K, _⟩ := sjL hcompact 0 (f 0) F G H h0 h1
  let v : Fin 0 → I := Fin.elim0
  exact ⟨f 0, ⟨{
    toFun := fun t => K (t, v)
    continuous_toFun := K.continuous.comp (continuous_id.prodMk continuous_const)
    source' := K.apply_zero v
    target' := K.apply_one v }⟩⟩
theorem sjN
    (hcompact : Qi (univ : Set M)) (hconnected : IsConnected (univ : Set M))
    (x : M) (gamma : yW (M := M)) (kN : a9Q gamma) :
    jz0 x gamma := by
  let : Qh M := connectedSpace_iff_univ.mpr hconnected
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace lQ M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨p, ⟨P⟩⟩ := aeNt hcompact gamma kN
  let Q := (PathConnectedSpace.somePath p x).map Proofs.lT.jig
  let R := P.trans Q
  exact ⟨R, R.continuous, R.source, R.target⟩
theorem aeM2
    (hcompact : Qi (univ : Set M)) (hconnected : IsConnected (univ : Set M))
    (x : M) (gamma : yW (M := M)) :
    jz0 x gamma ↔ a9Q gamma :=
  ⟨aeNb x gamma,
    sjN hcompact hconnected x gamma⟩
theorem aeM3
    (hcompact : Qi (univ : Set M)) (hconnected : IsConnected (univ : Set M))
    (q : aGf) (x : M)
    (F : C(abk, yW (M := M)))
    (hF : ∀ c, a9Q (F c)) :
    ∃ Gamma : beX (M := M),
      bvG q x Gamma ∧ F.Homotopic (boF Gamma) := by
  obtain ⟨P, hP, h0, h1⟩ :=
    sjN hcompact hconnected x (F q.pole) (hF q.pole)
  exact aeNu q x F ⟨⟨P, hP⟩, h0, h1⟩
end PoincareMT
end
section
noncomputable section
open Set Filter Topology
open Poincare.GromovHausdorff
universe u
namespace Poincare.apI
theorem nM5
    {X : ℕ → axe.{u}} {Y : axe.{u}}
    [∀ j, ProperSpace (X j).carrier] [ProperSpace Y.carrier]
    {L : ℝ} (hL : 0 < L) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hpos : ∀ j, 0 < L + δ j)
    (S : beS
      (fun j => (asB (X j) (L + δ j) (hpos j)).toaxe)
      (asB Y L hL).toaxe)
    (u : ∀ j, (asB (X j) (L + δ j) (hpos j)).carrier)
    (u₀ : (asB Y L hL).carrier) (hu : S.bj2 u u₀)
    {b c c' : ℝ} (hc : 0 ≤ c) (hcc' : c' < c)
    (aMU : dist Y.base u₀.val + b < L)
    (ha : Tendsto (fun j => aoR c b (u j).val) atTop (𝓝 0)) :
    ∀ y : Y.carrier, 0 < dist u₀.val y → dist u₀.val y < b →
      aNs c' u₀.val y := by
  classical
  let A : ℕ → aIy.{u} := fun j =>
    asB (X j) (L + δ j) (hpos j)
  let B : aIy.{u} := asB Y L hL
  have eHd : Qi (Metric.closedBall B.base (L / 2)) :=
    g6s Y hL B.base (by change dist Y.base Y.base + L / 2 < L; simp; linarith)
  obtain ⟨f, hf, _⟩ := e8I S
    (show (0 : ℝ) < L / 2 by positivity) eHd
    (fun j => (A j).base) (fun j => by change dist (A j).base (A j).base ≤ 0; simp)
  intro y hypos hyb
  have hyL : y ∈ Metric.ball Y.base L := by
    rw [Metric.mem_ball, dist_comm]
    have ht := dist_triangle Y.base u₀.val y
    linarith
  let y₀ : B.carrier := ⟨y, hyL⟩
  let x : ∀ j, (A j).carrier := fun j => f j y₀
  have hx : S.bj2 x y₀ := hf y₀
  let d := dist Y.base y
  let τ := (L - d) / 8
  let ρ := d + τ
  let σ := d + 4 * τ
  have hdL : d < L := by
    change dist Y.base y < L
    rw [dist_comm]
    exact hyL
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have gkR : ρ + τ < σ := by dsimp [ρ, σ]; linarith
  have hσL : σ < L := by dsimp [σ, τ]; linarith
  have hcompact : Qi (Metric.closedBall B.base σ) :=
    g6s Y hL B.base
      (by change dist Y.base Y.base + σ < L; simpa only [dist_self, zero_add] using hσL)
  have nNa : ∀ᶠ j in atTop, dist (A j).base (x j) < ρ :=
    (S.e8G x y₀ hx).eventually_lt_const (by change d < ρ; dsimp [ρ]; linarith)
  have ssL : ∀ᶠ j in atTop, ρ + τ < L + δ j := by
    have ht : Tendsto (fun j => L + δ j) atTop (𝓝 L) := by
      simpa using hδ.const_add L
    exact ht.eventually_const_lt (gkR.trans hσL)
  have hsource : ∀ᶠ j in atTop, Qi (Metric.closedBall (x j) τ) := by
    filter_upwards [nNa, ssL] with j hj hL'
    apply g6s (X j) (hpos j) (x j)
    change dist (A j).base (x j) + τ < L + δ j
    linarith
  let a := dist u₀.val y / 2
  have hapos : 0 < a := half_pos hypos
  have aLC : ∀ᶠ j in atTop, ∀ z : (A j).carrier,
      a < dist (u j) z → dist (u j) z < b →
      aNs c (u j) z := by
    filter_upwards [ha.eventually_lt_const hapos] with j hj z hz hzb
    apply (ssK (X j) (hpos j) c (u j) z).mpr
    exact kGF (hj.trans hz) hzb.le
  have akj := S.ssM hu hx hτ
    gkR hc hcc' hcompact hsource (nNa.mono (fun _ hj => hj.le)) aLC
    (show a < dist u₀ y₀ from half_lt_self hypos) (show dist u₀ y₀ < b from hyb)
  exact aNs.of_subtype akj
end Poincare.apI
end
end
section
open Set Filter Topology Poincare.apI
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
theorem sua
    {n : ℕ} {M : ℕ → Type*} [∀ j, TopologicalSpace (M j)]
    [∀ j, T3Space (M j)] [∀ j, PreconnectedSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M j)]
    [∀ j, IsManifold (𝓡 n) ∞ (M j)]
    (g : ∀ j, RiemannianMetric n (M j))
    (hc : ∀ j, mC (g j))
    (E : ∀ j, Set (M j)) (hE : ∀ j, IsCompact (E j))
    {c b ρ : ℝ} (hc1 : c < 1) (hb : 0 < b) (hρ : 0 < ρ)
    (p : ∀ j, M j) (hp : ∀ j, p j ∈ E j)
    (href : Tendsto (fun j => letI := (g j).toMetricSpace;
      aoR c b (p j)) atTop (𝓝 0)) :
    ∃ q : ∀ j, M j,
      (∀ j, letI := (g j).toMetricSpace
        q j ∈ E j ∧ dist (p j) (q j) ≤ ρ ∧
        aoR c b (q j) ≤ aoR c b (p j) ∧
        ∀ z ∈ E j, dist (p j) z ≤ ρ →
          aoR c b (q j) ≤ 2 * aoR c b z) ∧
      Tendsto (fun j => letI := (g j).toMetricSpace;
        aoR c b (q j)) atTop (𝓝 0) := by
  classical
  let (j : ℕ) : MetricSpace (M j) := (g j).toMetricSpace
  have ao3 (j : ℕ) : ∃ q : M j, q ∈ E j ∧
      dist (p j) q ≤ ρ ∧ aoR c b q ≤ aoR c b (p j) ∧
      ∀ z ∈ E j, dist (p j) z ≤ ρ →
        aoR c b q ≤ 2 * aoR c b z := by
    have hcompact : IsCompact (E j ∩ Metric.closedBall (p j) ρ) :=
      (hE j).inter_right Metric.isClosed_closedBall
    obtain ⟨q, hq, cqL, aKC⟩ :=
      (g j).nMY (hc j) hc1 hb hcompact
        ⟨hp j, Metric.mem_closedBall_self hρ.le⟩
    refine ⟨q, hq.1, ?_, cqL, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_comm] using hq.2
    · intro z hz hzρ
      exact aKC z ⟨hz, by simpa only [Metric.mem_closedBall, dist_comm] using hzρ⟩
  choose q hqE aV6 cqL aKC using ao3
  exact ⟨q, fun j => ⟨hqE j, aV6 j, cqL j, aKC j⟩,
    squeeze_zero (fun j => djB c b (q j)) cqL href⟩
end PoincareMT.RiemannianMetric
end
section
open Set MeasureTheory PoincareMT
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
universe u
theorem PoincareMT.aO.sxh
    {m : ℕ} {M : Type u} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) M]
    [IsManifold (𝓡 (m + 2)) ∞ M]
    {g : RiemannianMetric (m + 2) M} (D : aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ f)
    {I : Set ℝ} (hI : IsOpen I)
    (kZ : IsProperMap (I.restrictPreimage f))
    (hreg : ∀ x, f x ∈ I → mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x ≠ 0)
    {a b α C A : ℝ} (ha : 0 < a) (hab : a < b)
    (hm : 2 ≤ m + 1) (hα : 0 < α) (hC : 0 ≤ C) (hA : 0 ≤ A) (N : ℕ)
    (abC : Icc a (3 * b / 2) ⊆ I)
    {K : M → ℝ} (hKc : ContinuousOn K (g.ahS hf))
    (hK : ∀ x ∈ f ⁻¹' Icc a (3 * b / 2), 0 ≤ K x)
    (hsec : ∀ x ∈ f ⁻¹' Icc a (3 * b / 2),
      ∀ v w : TangentSpace (𝓡 (m + 2)) x, -K x ≤ D.oH x v w)
    (aeW : ∀ t ∈ Icc a (3 * b / 2),
      g.aTd hf t ≤ α * t ^ (m + 1))
    (agQ : ∀ t ∈ Icc a (3 * b / 2), ∀ x, f x = t →
      ∀ v : TangentSpace (𝓡 (m + 2)) x,
        g.inner x (D.gradient f x) v = 0 →
        D.k8 f x v v / Real.sqrt (D.aiZ f x) ≤ (α / t) * g.inner x v v)
    (oM : ∀ x ∈ f ⁻¹' Icc a (3 * b / 2),
      1 / α ≤ g.cV x (g.gradient f x) ∧
        g.cV x (g.gradient f x) ≤ 1) :
    let U := g.ahS hf
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI (t : ℝ) := ahu hf U (g.atu hf) (m + 1) t
    letI (t : ℝ) := alx hf U (g.atu hf) (m + 1) t
    let Q := α * C + ((m + 2 : ℕ) : ℝ) ^ 2
    let P := α * C * (((m + 1 : ℕ) : ℝ) * (1 + α) * α ^ 3 + α ^ 2) +
      ((m + 1 : ℕ) : ℝ) * (α ^ 2 + α ^ 3)
    (∀ t ∈ Icc a (3 * b / 2),
      Nat.card (ConnectedComponents (akZ f U t)) ≤ N) →
    (∀ t ∈ Icc a (3 * b / 2), ∀ p : akZ f U t,
      let gL := RiemannianMetric.arI
        hf U (g.atu hf) t g
      (∫ z, max 0 ((gL.aFF p).abj.aF z)
        ∂(gL.aFF p).e6) ≤
      C * (A + ∫ z, D.bVD f K (α / t)
        (aai f U t z) ∂(gL.aFF p).e6)) →
    (∫ x in f ⁻¹' Icc a b, max 0 (D.aF x) ∂g.e6) ≤
      2 * Q * (∫ x in f ⁻¹' Icc a (3 * b / 2), K x ∂g.e6) +
      3 * α * C * ((N : ℝ) * A) * b + 2 * P * (3 * b / 2) ^ m + 4 * α * b ^ m := by
  classical
  dsimp only
  intro hcount hind
  apply D.nNI
    hf hI kZ hreg ha hab hm hα hC (mul_nonneg (Nat.cast_nonneg N) hA)
    abC hKc hK hsec aeW agQ oM
  intro t ht
  have hti : t ∈ I := abC ht
  have hcompact : IsCompact (f ⁻¹' {t}) := by
    simpa only [Icc_self] using Poincare.bRN.dxc kZ
      (show Icc t t ⊆ I by simpa only [Icc_self, singleton_subset_iff] using hti)
  exact D.swY hf t hcompact
    (fun x hx => hreg x (by rwa [hx])) hKc (α / t) hA hC N (hcount t ht) (hind t ht)
end
section
noncomputable section
open Set Filter MeasureTheory UniformSpace
open scoped Manifold ContDiff InnerProductSpace Topology
namespace PoincareMT.agK
open aO.Dirichlet
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem a5t : IsOpen aaP :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
theorem ukG {Ω : Set Plane} (hΩ : IsOpen Ω)
    {U : Plane → ℝ} (hU : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ U Ω)
    (aaj : ∀ f : aep D Ω,
      (∫ x, D.laplacian f x * U x ∂g.e6) = 0) :
    ∀ x ∈ Ω, D.laplacian U x = 0 := by
  intro x hx
  obtain ⟨V, hVs, hVc, -, hVU⟩ := dMM hΩ hU hx
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) x).mem_iff.mp
    (inter_mem (hΩ.mem_nhds hx) hVU)
  let R : Plane → ℝ := D.laplacian V
  have hRs : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ R := D.bBM hVs
  let f : aep D Ω := ⟨fun y => b y * R y,
    b.contMDiff.mul hRs, b.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans (fun y hy => (hb hy).1)⟩
  have af3 : (∫ y, D.laplacian f y * U y ∂g.e6) =
      ∫ y, D.laplacian f y * V y ∂g.e6 := by
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ tsupport (D.laplacian f)
    · rw [(hb (tsupport_mul_subset_left (D.cyq f hy))).2]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have alh := g8A (D := D)
    f.smooth hVs f.hasCompactSupport hVc
  have hzero : (∫ y, b y * (R y * R y) ∂g.e6) = 0 := by
    calc
      _ = ∫ y, f y * D.laplacian V y ∂g.e6 := by
        congr 1
        funext y
        change b y * (R y * R y) = (b y * R y) * R y
        ring
      _ = ∫ y, V y * D.laplacian f y ∂g.e6 := alh
      _ = ∫ y, D.laplacian f y * V y ∂g.e6 := by
        congr 1
        funext y
        ring
      _ = 0 := af3.symm.trans (aaj f)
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
  exact (D.aUf hVU).symm.trans hRx
end PoincareMT.agK
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology NNReal
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
local instance dVF {n : ℕ} (C : d5 n) :
    Qu C.carrier := ⟨C.connected.isPreconnected⟩
theorem yEh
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
    (Q : ℕ → Set G.f9.carrier) (hQ : ∀ i, IsCompact (Q i))
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (hQr : ∀ i, Q i ⊆ G.m4.awj 0 (r i)) :
    letI := (L.m4.w9 0).toMetricSpace
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f : ∀ i, Q i → L.f9.carrier,
      (∀ i, Continuous (f i)) ∧ ∀ i,
        TendstoUniformly (fun k (x : Q i) ↦ ((L.embedding (σ k)).inverse
          (0, ((G.embedding (σ k)).toFun (0, x.val)).2)).2) (f i) atTop := by
  let := (L.m4.w9 0).toMetricSpace
  let := (G.m4.w9 0).toMetricSpace
  let (i : ℕ) : CompactSpace (Q i) := isCompact_iff_compactSpace.mp (hQ i)
  let f (i k : ℕ) (x : Q i) := ((L.embedding k).inverse
    (0, ((G.embedding k).toFun (0, x.val)).2)).2
  apply p4S f (fun _ ↦ 4)
    L.m4.base (fun i ↦ closure (L.m4.awj 0 (4 * r i)))
  · intro i
    exact (L.m4.w9 0).aLd aHw
      L.m4.base (4 * r i)
  · intro i
    filter_upwards [mdq C F H G L aBC aET
        azO aHw hsource d7 (hr i) (by norm_num : (1 : ℝ) < 2),
      p5t C F H G L aBC aET
        azO aHw hsource (hr i)] with k hdist hmap
    constructor
    · intro x y
      change (L.m4.w9 0).edist (f i k x) (f i k y) ≤
        (4 : ENNReal) * (G.m4.w9 0).edist x.val y.val
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, ENNReal.ofReal_ofNat] using
        hdist                              x.val (hQr i x.property) y.val (hQr i y.property)
    · intro x
      obtain ⟨y, hy, _, hfy⟩ := hmap x.val (hQr i x.property)
      apply subset_closure
      simpa only [f, hfy] using hy
end PoincareMT.adL
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qf M] [Qk M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {K : oz n M} {S : afq K}
theorem eWF
    (G : ahf S) (P : agf K)
    (q : G.limit.carrier.carrier)
    {a : Qa ℝ (Fin n)} {r α β : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαβ : α ≤ β)
    (lC : Metric.closedBall a (2 * r) ⊆
      (chartAt (Qa ℝ (Fin n)) q).target) :
    ∃ D : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      LipschitzOnWith D
        (fun z : Qa ℝ (Fin n) × ℝ =>
          G.aA5 k ((chartAt (Qa ℝ (Fin n)) q).symm z.1) z.2)
        (Metric.closedBall a r ×ˢ Icc α β) ∧
      ∀ z ∈ Metric.closedBall a r ×ˢ Icc α β,
        G.aA5 k ((chartAt (Qa ℝ (Fin n)) q).symm z.1) z.2 ∈ Icc 0 C := by
  let c := (chartAt (Qa ℝ (Fin n)) q).symm
  have hcompact : Qi (c '' Metric.closedBall a (2 * r)) :=
    (isCompact_closedBall a (2 * r)).image_of_continuousOn (c.continuousOn.mono lC)
  obtain ⟨A, hA, ha⟩ := G.yCB P
    (hα.trans_le hαβ) hcompact
  obtain ⟨B, hb⟩ := G.p4R P q
    (isCompact_closedBall a (2 * r)) lC hα hαβ
  refine ⟨Real.toNNReal
    (2 * Real.sqrt (A * β ^ 2 / α ^ 2) * (Real.sqrt (3 / α) / 2 * B) +
      2 * A * β ^ 2 / α ^ 3), A * β ^ 2 / α ^ 2, by positivity, ?_⟩
  filter_upwards [ha, hb, bq5 (by norm_num : (-1 : ℝ) < 0)]
    with k hk hbk hk₀
  obtain ⟨he, hei⟩ := G.drm k q
  have hpoint : ∀ x ∈ Metric.ball a (2 * r),
      aat K.flow 0 S.reference (G.aBJ k q x)
        (S.scale (G.subsequence k) * β) ≤ A := by
    intro x hx
    rw [G.eWH k q hk₀]
    exact hk (c x) (mem_image_of_mem c (Metric.ball_subset_closedBall hx))
  have hlip := P.yAd S.reference
    (S.rescaling (G.subsequence k)) hα (G.aBJ k q) he hei hA hbk.1 hbk.2 hpoint
  have hsub : Metric.closedBall a r ⊆ Metric.ball a (2 * r) := by
    intro x hx
    change dist x a < 2 * r
    have hd : dist x a ≤ r := hx
    linarith
  have hfun : (fun z : Qa ℝ (Fin n) × ℝ =>
      aat K.flow 0 S.reference (G.aBJ k q z.1)
        (S.scale (G.subsequence k) * z.2)) =
    (fun z : Qa ℝ (Fin n) × ℝ =>
      G.aA5 k (c z.1) z.2) := by
    funext z
    rw [G.eWH k q hk₀]
    rfl
  rw [hfun] at hlip
  refine ⟨hlip.mono (Set.prod_mono hsub Subset.rfl), ?_⟩
  intro z hz
  refine ⟨(G.jZ2 P k (c z.1) (hα.trans_le hz.2.1)).le, ?_⟩
  exact P.mcC S.reference (G.bUo k (c z.1))
    (S.iO _) hα hz.2 (hk (c z.1)
      (mem_image_of_mem c (Metric.ball_subset_closedBall (hsub hz.1))))
end PoincareMT.ahf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem p4i (g : RiemannianMetric n M)
    (e : Qm (Qa ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O)
    (hOc : Qi (closure O)) (hOs : closure O ⊆ e.source)
    {u φ : Qa ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hu : LipschitzOnWith L u O) (hφ : ContDiff ℝ ∞ φ) :
    IntegrableOn (fun x => g.zR e x *
      fderiv ℝ φ x ((g.c7 e x).inverse (fderiv ℝ u x))) O := by
  let : IsFiniteMeasure (volume.restrict O) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hOc.measure_lt_top⟩
  have hA (i j : Fin n) : MemLp
      (fun x => aO.Dirichlet.as3 g e x i j)
      ∞ (volume.restrict O) := by
    have hc := (aO.Dirichlet.b4z
      (g := g) e he hei i j).continuousOn.mono hOs
    obtain ⟨C, hC⟩ := hOc.exists_bound_of_continuousOn hc
    apply memLp_top_of_bound ((hc.mono subset_closure).aestronglyMeasurable hO.measurableSet) C
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    exact hC x (subset_closure hx)
  have hχ (i : Fin n) : MemLp
      (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) ∞ (volume.restrict O) := by
    have hc := ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := EuclideanSpace.single i (1 : ℝ)))).continuous
    obtain ⟨C, hC⟩ := hOc.exists_bound_of_continuousOn hc.continuousOn
    apply memLp_top_of_bound hc.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    exact hC x (subset_closure hx)
  simpa only [aO.Dirichlet.cYh] using
    Poincare.Analysis.Elliptic.yBl hO hu hA hχ
end PoincareMT.RiemannianMetric
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT.aUH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qf M] [Qk M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {K : oz n M} {s : ℝ} (R : aUH K s)
def eWI (p : M) (τ : ℝ)
    (e : Qm (Qa ℝ (Fin n)) M)
    (i : Fin n) (x : Qa ℝ (Fin n)) : ℝ :=
  -(R.flow.metric (-τ)).zR e x *
    WithLp.ofLp (((R.flow.metric (-τ)).c7 e x).inverse
      (fderiv ℝ (fun y => aat K.flow 0 p (e y) (s * τ)) x)) i
def fpo (p : M) (τ : ℝ)
    (e : Qm (Qa ℝ (Fin n)) M)
    (x : Qa ℝ (Fin n)) : ℝ :=
  ((aat K.flow 0 p (e x) (s * τ) + (n : ℝ) / 2) / τ) *
    (R.flow.metric (-τ)).zR e x
theorem p4r (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : Qm (Qa ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) (i : Fin n) :
    R.eWI p τ e i x =
      (Real.sqrt ((1 / s) ^ n) * s) *
        (-(K.flow.metric (0 - s * τ)).zR e x *
          WithLp.ofLp (((K.flow.metric (0 - s * τ)).c7 e x).inverse
            (fderiv ℝ (fun y => aat K.flow 0 p (e y) (s * τ)) x)) i) := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  unfold eWI
  rw [R.mcX hτ, R.jZZ hτ
    (hD.mfderiv_injective hx)]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring
theorem p4s (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : Qm (Qa ℝ (Fin n)) M)
    (x : Qa ℝ (Fin n)) :
    R.fpo p τ e x =
      (Real.sqrt ((1 / s) ^ n) * s) *
        (((aat K.flow 0 p (e x) (s * τ) + (n : ℝ) / 2) / (s * τ)) *
          (K.flow.metric (0 - s * τ)).zR e x) := by
  unfold fpo
  rw [R.mcX hτ]
  field_simp [R.ai5.ne', hτ.ne']
theorem yAZ
    (P : agf K) (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : Qm (Qa ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O)
    (hOc : Qi (closure O)) (hOs : closure O ⊆ e.source) (i : Fin n) :
    MemLp (R.eWI p τ e i) 2 (volume.restrict O) := by
  have h := (P.yAz p (mul_pos R.ai5 hτ)
    e he hei hO hOc hOs i).const_mul (Real.sqrt ((1 / s) ^ n) * s)
  apply h.ae_eq
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  exact (R.p4r p hτ e he hei (hOs (subset_closure hx)) i).symm
theorem yA0
    (P : agf K) (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : Qm (Qa ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O)
    (hOc : Qi (closure O)) (hOs : closure O ⊆ e.source) :
    MemLp (R.fpo p τ e) 2 (volume.restrict O) := by
  have h := (P.yAA p (mul_pos R.ai5 hτ)
    e he hei hO hOc hOs).const_mul (Real.sqrt ((1 / s) ^ n) * s)
  exact h.ae_eq (Eventually.of_forall fun x => (R.p4s p hτ e x).symm)
theorem mcM
    (P : agf K) (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : Qm (Qa ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O)
    (hOc : Qi (closure O)) (hOs : closure O ⊆ e.source)
    {φ : Qa ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O) (hφ0 : ∀ x, 0 ≤ φ x) :
    (∫ x in O, ∑ i, R.eWI p τ e i x *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) ≤
      ∫ x in O, R.fpo p τ e x * φ x := by
  have h := P.mcM p (mul_pos R.ai5 hτ)
    e he hei hO hOc hOs hφ hφc hφO hφ0
  have hm := mul_le_mul_of_nonneg_left h
    (mul_nonneg (Real.sqrt_nonneg ((1 / s) ^ n)) R.ai5.le)
  rw [← integral_const_mul, ← integral_const_mul] at hm
  convert! hm using 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [R.p4r p hτ e he hei (hOs (subset_closure hx)) i]
    ring
  · apply integral_congr_ae
    filter_upwards with x
    rw [R.p4s p hτ]
    ring
end PoincareMT.aUH
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
namespace alj
theorem mc4 {J : Set ℝ} {F : bY n M J}
    {T R : ℝ} {p : M} (G : alj F T R p)
    {Z : Qc (𝓡 n) p} {τ : ℝ}
    (hreg : (Z, τ) ∈ G.toapa.ahS) :
    aat F T p (G.gamma Z τ) τ = G.toapa.action Z τ / (2 * Real.sqrt τ) := by
  have hs : (Z, τ) ∈ G.aJi.source := G.cuh.symm ▸ hreg
  have ht : (G.gamma Z τ, τ) ∈ G.aJi.target :=
    G.cgM (Z, τ) ▸ G.aJi.map_source hs
  let r := G.cBc (G.gamma Z τ, τ) ht
  have hr := r.cbo (G.gamma Z τ, τ) r.aCc
  rw [G.p4T] at hr
  have hinv : G.aJi.symm (G.gamma Z τ, τ) = (Z, τ) := by
    rw [← G.cgM (Z, τ)]
    exact G.aJi.left_inv hs
  simpa only [hinv] using hr.symm
end alj
namespace agf
variable [Qf M] [Qk M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M] {K : oz n M}
theorem iCs (P : agf K)
    (γ : ℝ → M) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ aBX K.flow 0 γ τ := by
  have hscalar := ((Classical.choice P.structural).structural M K).ahx (0 - τ)
    (by linarith) (γ τ)
  have hinner : 0 ≤ (K.flow.metric (0 - τ)).inner (γ τ)
      (jV γ τ) (jV γ τ) := by
    by_cases hv : jV (n := n) γ τ = 0
    · simp [hv]
    · exact ((K.flow.metric (0 - τ)).pos _ _ hv).le
  exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hscalar.le hinner)
theorem p4U
    (P : agf K)
    {R : ℝ} {p : M} (G : alj K.flow 0 R p)
    {Z : Qc (𝓡 n) p} {τ s : ℝ}
    (hreg : (Z, τ) ∈ G.toapa.ahS)
    (hs : 0 < s) (hsτ : s ≤ τ) :
    aat K.flow 0 p (G.gamma Z s) s * Real.sqrt s ≤
      aat K.flow 0 p (G.gamma Z τ) τ * Real.sqrt τ := by
  have hτ := hreg.1.choose
  have hR := hreg.1.choose_spec.choose
  have hsub : Icc s τ ⊆ Ioo 0 R := fun t ht =>
    ⟨hs.trans_le ht.1, ht.2.trans_lt hR⟩
  have hd (t : ℝ) (ht : t ∈ Icc s τ) :=
    G.d8X Z t (hsub ht).1 (hsub ht).2
  have hmono : MonotoneOn (G.toapa.action Z) (Icc s τ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s τ)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact P.iCs _ (hsub (interior_subset ht)).1.le
  have h := hmono ⟨le_rfl, hsτ⟩ ⟨hsτ, le_rfl⟩ hsτ
  rw [G.mc4 (G.fpq Z τ hreg s hs hsτ),
    G.mc4 hreg]
  have hsqr := (Real.sqrt_pos.mpr hs).ne'
  have htqr := (Real.sqrt_pos.mpr hτ).ne'
  field_simp
  nlinarith
end agf
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.aO
open Dirichlet Poincare.Analysis.Sobolev.Weak
private theorem p4O
    {n : ℕ} {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O)
    (hOc : Qi (closure O)) {f : Qa ℝ (Fin n) → ℝ}
    (hf : Qn f (closure O)) : MemLp f ∞ (volume.restrict O) := by
  obtain ⟨C, hC⟩ := hOc.exists_bound_of_continuousOn hf
  apply memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable hO.measurableSet) C
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  exact hC x (subset_closure hx)
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem yCn
    (D : aO g)
    (e : Qm (Qa ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O)
    (hOc : Qi (closure O)) (hOs : closure O ⊆ e.source)
    {u : Qa ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hu : LipschitzOnWith L u (closure O)) (τ : ℝ) :
    (∀ i : Fin n, MemLp (fun x => -(∑ j, as3 g e x i j *
      fderiv ℝ u x (EuclideanSpace.single j 1))) 2 (volume.restrict O)) ∧
    MemLp (fun x => (fderiv ℝ u x ((g.c7 e x).inverse (fderiv ℝ u x)) -
      D.aF (e x) - (u x - (n : ℝ)) / τ) *
        g.zR e x / 2) 2 (volume.restrict O) := by
  let : IsFiniteMeasure (volume.restrict O) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hOc.measure_lt_top⟩
  have hd (i : Fin n) : MemLp (fun x => fderiv ℝ u x (EuclideanSpace.single i 1))
      ∞ (volume.restrict O) :=
    b0L hO (hu.mono subset_closure) _
  have ha (i j : Fin n) : MemLp (fun x => as3 g e x i j)
      ∞ (volume.restrict O) :=
    p4O hO hOc
      ((b4z e he hei i j).continuousOn.mono hOs)
  constructor
  · intro i
    exact (memLp_finsetSum Finset.univ (fun j _ =>
      (hd j).mul' (r := ∞) (ha i j))).neg.mono_exponent le_top
  · have zQ : MemLp (fun x => g.zR e x *
        fderiv ℝ u x ((g.c7 e x).inverse (fderiv ℝ u x)))
        ∞ (volume.restrict O) := by
      have hs := memLp_finsetSum Finset.univ (fun i _ =>
        memLp_finsetSum Finset.univ (fun j _ =>
          ((ha i j).mul' (r := ∞) (hd j)).mul' (r := ∞) (hd i)))
      convert hs using 1
      funext x
      simpa only [mul_comm, mul_left_comm, mul_assoc] using
        (cYh (g := g) e x
          (fderiv ℝ u x) (fderiv ℝ u x)).symm
    have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
      ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
    have hρ : Qn (g.zR e) (closure O) := by
      intro x hx
      exact (g.aFq
        (he.contMDiffAt (e.open_source.mem_nhds (hOs hx)))
        (hD.mfderiv_injective (hOs hx))).1.continuousAt.continuousWithinAt
    have hR := D.ayr.comp_continuousOn (e.continuousOn.mono hOs)
    have abZ : MemLp (fun x => (D.aF (e x) +
        (u x - (n : ℝ)) / τ) * g.zR e x) ∞ (volume.restrict O) :=
      p4O hO hOc
        ((hR.add ((hu.continuousOn.sub continuousOn_const).div_const τ)).mul hρ)
    have h := ((zQ.sub abZ).mul_const (2⁻¹ : ℝ)).mono_exponent
      (show (2 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞) from le_top)
    convert h using 1
    funext x
    dsimp only [Pi.sub_apply]
    ring
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qf M] [Qk M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {K : oz n M}
namespace agf
theorem yBD
    (P : agf K) {R τ : ℝ} {p q : M}
    (r : aZQ K.flow 0 R p q τ) :
    aTL K.flow 0
        (fun z => aat K.flow 0 p z.1 z.2) τ q ≤
      3 * aat K.flow 0 p q τ / τ := by
  have h := P.mcF r
  have hR := ((Classical.choice P.structural).structural M K).ahx (0 - τ)
    (by linarith [r.ai5]) q
  have heq := iCf r
  have oR : aTL K.flow 0
      (fun z => aat K.flow 0 p z.1 z.2) τ q =
      aTL K.flow 0 r.representative τ q := by
    unfold aTL mvfderiv
    rw [heq.mfderiv_eq]
    rfl
  rw [oR]
  linarith
theorem mcZ
    (P : agf K) (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target) :
    let g := K.flow.metric (0 - τ)
    let f := fun x => aat K.flow 0 p (e x) τ
    ∀ᵐ x ∂volume, x ∈ e.source →
      fderiv ℝ f x ((g.c7 e x).inverse (fderiv ℝ f x)) ≤
        3 * f x / τ := by
  obtain ⟨V⟩ := P.cAZ (τ + 1) (by linarith)
  obtain ⟨D⟩ := V.dVC p
  filter_upwards [P.p4m p hτ e he hei,
    iCi D hτ (by linarith) e he hei] with x hx hr hxs
  obtain ⟨r⟩ := D.dFY (e x, τ) (hr hxs)
  rw [← hx hxs]
  exact P.yBD r
end agf
namespace aUH
theorem mcZ
    {s : ℝ} (R : aUH K s) (P : agf K)
    (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target) :
    let g := R.flow.metric (-τ)
    let f := fun x => aat K.flow 0 p (e x) (s * τ)
    ∀ᵐ x ∂volume, x ∈ e.source →
      fderiv ℝ f x ((g.c7 e x).inverse (fderiv ℝ f x)) ≤
        3 * f x / τ := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  filter_upwards [P.mcZ p
    (mul_pos R.ai5 hτ) e he hei] with x hx hxs
  rw [R.jZZ hτ (hD.mfderiv_injective hxs),
    map_smul, smul_eq_mul]
  calc
    _ ≤ s * (3 * aat K.flow 0 p (e x) (s * τ) / (s * τ)) :=
      mul_le_mul_of_nonneg_left (hx hxs) R.ai5.le
    _ = _ := by field_simp [R.ai5.ne', hτ.ne']
end aUH
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.agf
open aO.Dirichlet
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qf M] [Qk M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {K : oz n M}
theorem mcY
    (P : agf K) (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target) :
    let g := K.flow.metric (0 - τ)
    let l := fun x => aat K.flow 0 p (e x) τ
    ∀ᵐ x, x ∈ e.source →
      2 * deriv (fun s => aat K.flow 0 p (e x) s) τ +
        fderiv ℝ l x ((g.c7 e x).inverse (fderiv ℝ l x)) -
        (K.flow.connection (0 - τ)).aF (e x) + l x / τ = 0 := by
  obtain ⟨V⟩ := P.cAZ (τ + 1) (by linarith)
  obtain ⟨R⟩ := V.dVC p
  filter_upwards [iCi R hτ (by linarith) e he hei,
    P.p4m p hτ e he hei] with x hr hg hx
  obtain ⟨r⟩ := R.dFY (e x, τ) (hr hx)
  have h := P.yAl r
  rw [hg hx] at h
  exact h
end PoincareMT.agf
end
end
section
open Set
open scoped Manifold ContDiff BigOperators
universe u
namespace PoincareMT
open abq ah8
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def ceB (g : RiemannianMetric n M) (f : aZ → M) : Prop :=
  ∀ (b : M) (z : aW), f (aeJ z) ∈ (extChartAt (𝓡 n) b).source →
    let u := (extChartAt (𝓡 n) b) ∘ (f ∘ aeJ)
    let B := g.c7 (extChartAt (𝓡 n) b).symm
    aco (aaZ B) u
        (fun r => fderiv ℝ u r (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) z +
      aco (aaZ B) u
        (fun r => fderiv ℝ u r (EuclideanSpace.basisFun (Fin 2) ℝ 1))
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) z = 0
variable {N : Type u} [Qb N] [T2Space N]
  [Qd (Qa ℝ (Fin 3)) N] [Qe (𝓡 3) ∞ N]
  {g : RiemannianMetric 3 N}
theorem yxG (D : aO g)
    (hD : D.adt) (f : aZ → N)
    (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f) (hc : bEF g f)
    (ai3 : ceB g f) (z : aW)
    (hz : 0 < a3S g f z) :
    let a := a3S g f
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    ((fderiv ℝ a z (e 0)) ^ 2 + (fderiv ℝ a z (e 1)) ^ 2) / a z -
      2 * a z * (16 / (‖z‖ ^ 2 + 4) ^ 2) *
        dea D f (aeJ z) ≤
      fderiv ℝ (fun q => fderiv ℝ a q (e 0)) z (e 0) +
        fderiv ℝ (fun q => fderiv ℝ a q (e 1)) z (e 1) := by
  let φ := f ∘ aeJ
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let O := φ ⁻¹' (extChartAt (𝓡 3) (φ z)).source
  have hφ : ContMDiff (𝓡 2) (𝓡 3) ∞ φ := hf.comp bds
  have hO : IsOpen O := hφ.continuous.isOpen_preimage _ (isOpen_extChartAt_source _)
  have hzO : z ∈ O := mem_extChartAt_source _
  have hg (q : aW) (i j : Fin 2) :
      g.inner (φ q) (mfderiv (𝓡 2) (𝓡 3) φ q (e i)) (mfderiv (𝓡 2) (𝓡 3) φ q (e j)) =
        if i = j then a3S g f q else 0 := by
    have h := congrArg (fun G : Matrix (Fin 2) (Fin 2) ℝ => G i j)
      (jZx g f (hf.of_le (by simp)) hc q)
    exact h
  have ad5 := ouj D (φ z) hO hzO (e 0) (e 1)
    hφ.contMDiffOn (fun _ hq => hq) (fun q hq => ai3 (φ z) q hq)
    (fun q _ => by simpa only [ite_true] using hg q 0 0)
    (fun q _ => by simpa only [ite_true] using hg q 1 1)
    (fun q _ => by simpa using hg q 0 1) hz
  have hR := yxH D hD f (hf.of_le (by simp)) hc z hz
  dsimp only at hR
  have hR' := (div_eq_iff hz.ne').mp hR
  change D.jW (φ z) (mfderiv (𝓡 2) (𝓡 3) φ z (e 0))
    (mfderiv (𝓡 2) (𝓡 3) φ z (e 1)) (mfderiv (𝓡 2) (𝓡 3) φ z (e 0))
    (mfderiv (𝓡 2) (𝓡 3) φ z (e 1)) = _ at hR'
  rw [hR'] at ad5
  dsimp only
  convert! ad5 using 1
  ring
theorem yxm (D : aO g)
    (hD : D.adt) (f : aZ → N)
    (hf : Qj (𝓡 2) (𝓡 3) ∞ f) (hc : bEF g f)
    (ai3 : ceB g f) (z : aW)
    (hz : 0 < a3S g f z) :
    -2 * (16 / (‖z‖ ^ 2 + 4) ^ 2) * dea D f (aeJ z) ≤
      ∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ
        (fun x => Real.log (a3S g f x)) y
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) z
            (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  let a := a3S g f
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let S := (fderiv ℝ a z (e 0)) ^ 2 + (fderiv ℝ a z (e 1)) ^ 2
  let L := fderiv ℝ (fun q => fderiv ℝ a q (e 0)) z (e 0) +
    fderiv ℝ (fun q => fderiv ℝ a q (e 1)) z (e 1)
  have ha : Qp ℝ 2 a z :=
    (p2Q g f hf hc).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have heq : (∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ (fun x => Real.log (a x)) y
      (e i)) z (e i)) = L / a z - S / (a z) ^ 2 := by
    rw [Fin.sum_univ_two, q6.jh5 ha hz.ne', q6.jh5 ha hz.ne']
    dsimp only [L, S]
    ring
  change _ ≤ ∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ (fun x => Real.log (a x)) y
    (e i)) z (e i)
  rw [heq]
  have ad5 := yxG D hD f hf hc ai3 z hz
  change S / a z - 2 * a z * (16 / (‖z‖ ^ 2 + 4) ^ 2) *
    dea D f (aeJ z) ≤ L at ad5
  calc
    _ = (S / a z - 2 * a z * (16 / (‖z‖ ^ 2 + 4) ^ 2) *
        dea D f (aeJ z)) / a z - S / (a z) ^ 2 := by
      have hne : a z ≠ 0 := hz.ne'
      field_simp
      ring
    _ ≤ _ := sub_le_sub_right (div_le_div_of_nonneg_right ad5 hz.le) _
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem yOZ
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (k : ℕ) :
    ∃ d : PartialDiffeomorph (𝓡 3) (𝓡 3) G.limit.carrier.carrier
        ((S.flow (G.subsequence k)).slice (S.base (G.subsequence k)).1).carrier ∞,
      d.source = G.exhaustion.space k ∧
        ∀ (h0 : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0) (x : G.limit.carrier.carrier),
          (G.embedding k).aaF 0 h0 x =
            Sigma.mk (S.base (G.subsequence k)).1 (d x) := by
  have hzero : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  let e := bX8 G k 0 hzero
  let d : PartialDiffeomorph (𝓡 3) (𝓡 3) G.limit.carrier.carrier
      ((S.flow (G.subsequence k)).slice
        ((S.base (G.subsequence k)).1 + 0 / S.scale (G.subsequence k))).carrier ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := fun x hx =>
      (dGb G k 0 hzero hx).contMDiffWithinAt
    contMDiffOn_invFun := fun y hy =>
      (fpI G k 0 hzero hy).contMDiffWithinAt }
  have h : ∃ d' : PartialDiffeomorph (𝓡 3) (𝓡 3) G.limit.carrier.carrier
      ((S.flow (G.subsequence k)).slice
        ((S.base (G.subsequence k)).1 + 0 / S.scale (G.subsequence k))).carrier ∞,
      d'.source = G.exhaustion.space k ∧
        ∀ (h0 : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0) (x : G.limit.carrier.carrier),
          (G.embedding k).aaF 0 h0 x =
            Sigma.mk ((S.base (G.subsequence k)).1 + 0 / S.scale (G.subsequence k))
              (d' x) := by
    exact ⟨d, rfl, fun _ _ => rfl⟩
  rw [show (S.base (G.subsequence k)).1 + 0 / S.scale (G.subsequence k) =
    (S.base (G.subsequence k)).1 by simp] at h
  exact h
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem p8q
    (hC : kD.{u})
    {S : aew.{u}}
    {epsilon aQJ kappa r₀ mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    (A T aHx D : ℝ)
    (hA : 0 < A) (hT : 0 < T) (bQj : T < aHx) (hD : 4 ≤ D)
    (hprefix : ∀ t : ℝ, 0 < t → ∀ htT : t < T,
      ∀ᶠ k : ℕ in atTop,
        ∃ e : bAW S k A aHx kappa r₀,
          ∀ s (hs : s ∈ Icc (-t) 0)
            (x : ((S.flow k).slice (S.base k).1).carrier),
            x ∈ S.aj2 k A →
              (S.flow k).scalar
                ((bDy.bMU e (htT.trans bQj)).aaF
                  s hs x) ≤ D * S.scale k) :
    let delta := min (T / 4)
      (min ((aHx - T) / 4) (1 / (32 * H.awW * D)))
    0 < delta ∧ ∃ adr : T + delta < aHx,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
        ∃ e : bAW S k A aHx kappa r₀,
          (∀ s (hs : s ∈ Icc (-(T + delta)) 0)
            (x : ((S.flow k).slice (S.base k).1).carrier),
            |(S.flow k).aPX
              ((bDy.bMU e adr).aaF s hs x)| ≤
                (26 * D) * S.scale k) ∧
          (∀ s (hs : s ∈ Icc (-(T + delta)) 0)
            (x : ((S.flow k).slice (S.base k).1).carrier),
            let p := (bDy.bMU e adr).aaF s hs x
            ((S.flow k).connection p.1).agn p.2 ≤
              eta * S.scale k) := by
  classical
  let delta := min (T / 4)
    (min ((aHx - T) / 4) (1 / (32 * H.awW * D)))
  change 0 < delta ∧ ∃ adr : T + delta < aHx, _
  have aNG : 0 < D := by linarith
  have hden : 0 < 32 * H.awW * D := by
    exact mul_pos (mul_pos (by norm_num) H.bGd) aNG
  have hdelta : 0 < delta :=
    lt_min (div_pos hT (by norm_num))
      (lt_min (div_pos (sub_pos.mpr bQj) (by norm_num)) (one_div_pos.mpr hden))
  have csb : delta ≤ T / 4 := min_le_left _ _
  have afo3 : delta ≤ (aHx - T) / 4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have yPl : delta ≤ 1 / (32 * H.awW * D) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have htime : 16 * H.awW * D * delta ≤ 1 := by
    have hle := (le_div_iff₀ hden).mp yPl
    nlinarith
  have adr : T + delta < aHx := by linarith
  let eW5 := T - delta
  have bcP : 0 < eW5 := by dsimp [eW5]; linarith
  have yPm : eW5 < T := by dsimp [eW5]; linarith
  refine ⟨hdelta, adr, ?_⟩
  intro eta jh
  filter_upwards [hprefix eW5 bcP yPm,
    j0M hC S H.branch (2 * D)
      (by positivity) eta jh] with k hpre kq
  obtain ⟨e, hpre⟩ := hpre
  have hQ : 0 < S.scale k := S.aez k
  let I := Icc (-(T + delta)) (-T + delta)
  have hI : I ⊆ Ioc (-aHx) 0 := by
    intro s hs
    dsimp [I] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let eI := Cylinder.restrict e.embedding hI Subset.rfl
  have hright : -T + delta ∈ I := by
    constructor <;> linarith
  have yPn : -T + delta ∈ Icc (-eW5) 0 := by
    dsimp [eW5]
    constructor <;> linarith
  have hscalar : ∀ s (hs : s ∈ Icc (-(T + delta)) 0)
      (x : ((S.flow k).slice (S.base k).1).carrier), x ∈ S.aj2 k A →
      (S.flow k).scalar
        ((bDy.bMU e adr).aaF s hs x) ≤
          (2 * D) * S.scale k := by
    intro s hs x hx
    by_cases hleft : s ≤ -T + delta
    · let f : ℝ → ℝ := Cylinder.dF8 eI x
      have atG (z : ℝ) : ∃ d : ℝ, z ∈ I →
          HasDerivWithinAt f d I z ∧
            (4 * S.scale k ≤ f z →
              |d| ≤ H.awW / S.scale k * f z ^ 2) := by
        by_cases hz : z ∈ I
        · obtain ⟨d, hd, apU⟩ := Cylinder.mfV
            hC H eI hz (by dsimp [I] at hz; linarith [hz.2]) x hx
          exact ⟨d, fun _ => ⟨hd, apU⟩⟩
        · exact ⟨0, fun hz' => (hz hz').elim⟩
      choose d hd using atG
      have yP : f (-T + delta) ≤ D * S.scale k := by
        rw [show f (-T + delta) =
            (S.flow k).scalar (eI.aaF (-T + delta) hright x) from
          Cylinder.f04 eI x hright]
        exact hpre (-T + delta) yPn x hx
      have aI4 : 8 * (H.awW / S.scale k) * (D * S.scale k) *
          ((-T + delta) - -(T + delta)) ≤ 1 := by
        calc
          _ = 16 * H.awW * D * delta := by
            field_simp [hQ.ne']
            ring
          _ ≤ 1 := htime
      have hbound := p8i
        (f := f) (f' := d) (div_pos H.bGd hQ) (mul_pos aNG hQ)
        (mul_le_mul_of_nonneg_right hD hQ.le)
        (fun z hz => (hd z hz).1) yP (fun z hz => (hd z hz).2) aI4
      have hsI : s ∈ I := ⟨hs.1, hleft⟩
      have hpoint : eI.aaF s hsI x =
          (bDy.bMU e adr).aaF s hs x := rfl
      simpa only [f, Cylinder.f04 eI x hsI, hpoint, mul_assoc] using
        hbound s hsI
    · have yPo : s ∈ Icc (-eW5) 0 := by
        dsimp [eW5]
        exact ⟨by linarith, hs.2⟩
      exact (hpre s yPo x hx).trans
        (mul_le_mul_of_nonneg_right (by linarith) hQ.le)
  let C := (S.flow k).slice (S.base k).1
  let U := S.aj2 k A
  have hbase : (S.base k).2 ∈ U := by
    let g : RiemannianMetric 3 C.carrier := (S.flow k).metric (S.base k).1
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : C.carrier → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change g.edist (S.base k).2 (S.base k).2 <
      ENNReal.ofReal (A / Real.sqrt (S.scale k))
    have hself : g.edist (S.base k).2 (S.base k).2 = 0 :=
      Manifold.riemannianEDist_self
    rw [hself]
    exact ENNReal.ofReal_pos.mpr (div_pos hA (Real.sqrt_pos.mpr hQ))
  let r : C.carrier → C.carrier := fun x => if x ∈ U then x else (S.base k).2
  have hr (x : C.carrier) (hx : x ∈ U) : r x = x := if_pos hx
  have hrmem (x : C.carrier) : r x ∈ U := by
    by_cases hx : x ∈ U
    · simpa only [r, if_pos hx] using hx
    · simpa only [r, if_neg hx] using hbase
  have himage (s : ℝ) (hs : s ∈ Ioc (-aHx) 0) :
      (fun x => e.embedding.forward s hs (r x)) '' U =
        e.embedding.forward s hs '' U := by
    apply Set.image_congr
    intro x hx
    rw [hr x hx]
  let yPp : abI (S.flow k) C (S.base k).1 (S.scale k)
      (Ioc (-aHx) 0) U := {
    iO := e.embedding.iO
    forward := fun s hs x => e.embedding.forward s hs (r x)
    inverse := e.embedding.inverse
    aa6 := by
      intro s hs
      exact (e.embedding.aa6 s hs).congr (fun x hx => by rw [hr x hx])
    yF := by
      intro s hs
      rw [himage s hs]
      exact e.embedding.yF s hs
    tA := by
      intro s hs x hx
      change e.embedding.inverse s hs (e.embedding.forward s hs (r x)) = x
      rw [hr x hx]
      exact e.embedding.tA s hs hx
    z7 := by
      intro s hs y hy
      rw [himage s hs] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      change e.embedding.forward s hs
        (r (e.embedding.inverse s hs (e.embedding.forward s hs x))) = _
      rw [e.embedding.tA s hs hx, hr x hx]
    embedding := by
      have hmap :
          (fun p : Ioc (-aHx) 0 × U =>
            (⟨(S.base k).1 + p.1.1 / S.scale k,
              e.embedding.forward p.1.1 p.1.2 (r p.2.1)⟩ : (S.flow k).point)) =
          (fun p : Ioc (-aHx) 0 × U =>
            (⟨(S.base k).1 + p.1.1 / S.scale k,
              e.embedding.forward p.1.1 p.1.2 p.2.1⟩ : (S.flow k).point)) := by
        funext p
        rw [hr p.2.1 p.2.2]
      rw [hmap]
      exact e.embedding.embedding
    aAZ := by
      intro s hs x hx
      simpa only [hr x hx] using e.embedding.aAZ s hs x hx }
  let e' : bAW S k A aHx kappa r₀ := {
    embedding := yPp
    aL2 := by
      intro hzero x hx
      change e.embedding.aaF 0 hzero (r x) = _
      rw [hr x hx]
      exact e.aL2 hzero x hx
    asd := by
      intro s hs x hx
      change chx (S.flow k)
        (e.embedding.aaF s hs (r x)) kappa r₀
      rw [hr x hx]
      exact e.asd s hs x hx }
  have hbounds (s : ℝ) (hs : s ∈ Icc (-(T + delta)) 0) (x : C.carrier) :
      let p := (bDy.bMU e' adr).aaF s hs x
      |(S.flow k).aPX p| ≤ (26 * D) * S.scale k ∧
        ((S.flow k).connection p.1).agn p.2 ≤ eta * S.scale k := by
    let p := (bDy.bMU e' adr).aaF s hs x
    have hp : p.1 ∈ (S.flow k).interval :=
      ((S.flow k).aXf p.1).mp ⟨p.2⟩
    have hR : (S.flow k).scalar p ≤ (2 * D) * S.scale k :=
      hscalar s hs (r x) (hrmem x)
    have h := kq p.1 hp p.2 hR
    have hmax : max (2 * D) 1 = 2 * D := max_eq_left (by linarith)
    simpa only [hmax, show 13 * (2 * D) = 26 * D by ring] using h
  exact ⟨e', fun s hs x => (hbounds s hs x).1, fun s hs x => (hbounds s hs x).2⟩
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem p9S
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (k : ℕ) (t : ℝ)
    (ht : t ∈ Icc (-G.exhaustion.time k) 0) (q : G.limit.carrier.carrier)
    {x : Qa ℝ (Fin 3)} (hx : x ∈ (extChartAt (𝓡 3) q).target)
    (agz : (extChartAt (𝓡 3) q).symm x ∈ G.exhaustion.space k)
    (a b : Fin 3) :
    (b69 S (G.subsequence k) t).c7
        (bX8 G k t ht ∘ (extChartAt (𝓡 3) q).symm) x
        (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      azQ (G.embedding k) q a b (t, x) := by
  let c := extChartAt (𝓡 3) q
  let e := bX8 G k t ht
  have he : Qt (𝓡 3) (𝓡 3) ∞ e (c.symm x) :=
    dGb G k t ht agz
  have hc : Qt (𝓡 3) (𝓡 3) ∞ c.symm x :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hx)
  have hderiv := mfderiv_comp x (he.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))
  simp only [azQ, dif_pos ht]
  change (b69 S (G.subsequence k) t).inner (e (c.symm x))
      (mfderiv (𝓡 3) (𝓡 3) (e ∘ c.symm) x (EuclideanSpace.basisFun (Fin 3) ℝ a))
      (mfderiv (𝓡 3) (𝓡 3) (e ∘ c.symm) x (EuclideanSpace.basisFun (Fin 3) ℝ b)) = _
  rw [hderiv]
  rfl
theorem yRB
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) {t : ℝ} (ht : t ∈ J)
    (N : ℕ) (hNt : ∀ k : ℕ, t ∈ Icc (-G.exhaustion.time (k + N)) 0)
    (q : G.limit.carrier.carrier) {K : Set (Qa ℝ (Fin 3))}
    (hK : Qi K) (hKt : K ⊆ (extChartAt (𝓡 3) q).target) :
    TendstoUniformlyOn
      (fun k => (b69 S (G.subsequence (k + N)) t).c7
        (bX8 G (k + N) t (hNt k) ∘ (extChartAt (𝓡 3) q).symm))
      ((G.limit.flow.metric t).c7 (extChartAt (𝓡 3) q).symm) atTop K := by
  let E := Qa ℝ (Fin 3)
  let : Ql (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : Ql (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let c := extChartAt (𝓡 3) q
  let A (k : ℕ) :=
    (b69 S (G.subsequence (k + N)) t).c7
      (bX8 G (k + N) t (hNt k) ∘ c.symm)
  let B := (G.limit.flow.metric t).c7 c.symm
  have hc : Qn c.symm K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKt
  obtain ⟨j, hj⟩ := edY G (hK.image_of_continuousOn hc)
  have af3 : ({t} ×ˢ K) ⊆ {p | p ∈ aXr G.limit q ∧
      c.symm p.2 ∈ G.exhaustion.space j} := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    have hst : s = t := mem_singleton_iff.mp hs
    subst s
    exact ⟨⟨ht, hKt hx⟩, hj (mem_image_of_mem _ hx)⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  obtain ⟨L, hjL, hL⟩ := G.aWC q j 0 ({t} ×ˢ K)
    (isCompact_singleton.prod hK) af3 (epsilon / 18) (by positivity)
  filter_upwards [eventually_ge_atTop L] with k hk x hx
  have hkN : L ≤ k + N := by omega
  have agz : c.symm x ∈ G.exhaustion.space (k + N) :=
    G.exhaustion.avu (hjL.trans hkN) (hj (mem_image_of_mem _ hx))
  have hentry (a b : Fin 3) :
      |(A k x - B x) (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)| ≤ epsilon / 18 := by
    have H := (hL (k + N) hkN).2 a b (t, x) ⟨mem_singleton t, hx⟩
    rw [← dist_eq_norm, dist_iteratedFDerivWithin_zero, Real.dist_eq] at H
    rw [← p9S G (k + N) t (hNt k) q (hKt hx)
      agz a b] at H
    exact H.le
  have hnorm := atf.fFz
    (A k x - B x) (show 0 ≤ epsilon / 18 by positivity) hentry
  calc
    dist (B x) (A k x) = ‖A k x - B x‖ := by rw [dist_eq_norm, norm_sub_rev]
    _ ≤ (3 : ℝ) ^ 2 * (epsilon / 18) := hnorm
    _ < epsilon := by linarith
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.M30.Cylinder
theorem yNT
    {F : uO.{u}} {C : l5.{u}}
    {a q : ℝ} {J : mO}
    {U : TopologicalSpace.Opens C.carrier}
    (e : abI F C a q J.domain U)
    (t0 : J.domain) (p : (F.slice (a + t0.val / q)).carrier)
    {rho kappa r0 : ℝ} (jD : 0 < rho)
    (aix : rho / Real.sqrt q ≤ r0)
    (htime : Icc (-rho ^ 2) 0 ⊆
      (fun s : ℝ => t0.val + s) ⁻¹' J.domain)
    (hnon : chx F
      (⟨a + t0.val / q, p⟩ : F.point) kappa r0) :
    let h : RiemannianMetric 3 (F.slice (a + t0.val / q)).carrier :=
      M13.ado (F.metric (a + t0.val / q)) q e.iO
    h.ball p rho ⊆ e.forward t0.val t0.property '' (U : Set C.carrier) →
    (∀ s (hs : s ∈ Ioc (-rho ^ 2) 0), ∀ y ∈ h.ball p rho,
      |F.aPX (e.aaF (t0.val + s)
        (htime (Ioc_subset_Icc_self hs)) (e.inverse t0.val t0.property y))| / q ≤
          rho⁻¹ ^ 2) →
    ENNReal.ofReal (kappa * rho ^ 3) ≤
      m7 h (h.ball p rho) := by
  intro h hball kq
  let b := a + t0.val / q
  let X := (F.slice b).carrier
  let g : RiemannianMetric 3 X := F.metric b
  let r := rho / Real.sqrt q
  have hq : 0 < q := e.iO
  have yT : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hr : 0 < r := div_pos jD yT
  have hqr : q * r ^ 2 = rho ^ 2 := by
    dsimp only [r]
    rw [div_pow, Real.sq_sqrt hq.le, mul_div_cancel₀ _ hq.ne']
  have hhom : ame g h (Diffeomorph.refl (𝓡 3) X ∞) q := by
    intro x v w
    rw [Diffeomorph.coe_refl]
    change h.inner x (mfderiv (𝓡 3) (𝓡 3) (@id X) x v)
      (mfderiv (𝓡 3) (𝓡 3) (@id X) x w) = q * g.inner x v w
    rw [mfderiv_id]
    rfl
  have bxk : g.ball p r = h.ball p rho := by
    have H := M13.homothety_ball_image g h (Diffeomorph.refl (𝓡 3) X ∞)
      q hq hhom p r
    simpa only [Diffeomorph.coe_refl, image_id, id_eq, r,
      mul_div_cancel₀ _ yT.ne'] using H
  have hopen : IsOpen (g.ball p r) := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
        (TangentSpace (𝓡 3) : X → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace X := EMetricSpace.ofRiemannianMetric (𝓡 3) X
    change IsOpen {y : X | edist p y < ENNReal.ofReal r}
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  let V : TopologicalSpace.Opens X := ⟨g.ball p r, hopen⟩
  have hV : (V : Set X) ⊆ e.forward t0.val t0.property '' (U : Set C.carrier) := by
    change g.ball p r ⊆ _
    rwa [bxk]
  let er := bX7 e t0 V hV htime
  have lB (s : ℝ) (hs : s ∈ Ioc (-r ^ 2) 0) :
      q * s ∈ Ioc (-rho ^ 2) 0 := by
    constructor
    · have H := mul_lt_mul_of_pos_left hs.1 hq
      nlinarith only [H, hqr]
    · exact mul_nonpos_of_nonneg_of_nonpos hq.le hs.2
  have l9m : Ioc (-r ^ 2) 0 ⊆
      (fun s : ℝ => q * s) ⁻¹' Icc (-rho ^ 2) 0 :=
    fun s hs => Ioc_subset_Icc_self (lB s hs)
  let ep := mfX er l9m
  have aAW (s : ℝ) (hs : s ∈ Ioc (-r ^ 2) 0) (y : X) :
      ep.aaF s hs y = e.aaF (t0.val + q * s)
        (htime (Ioc_subset_Icc_self (lB s hs))) (e.inverse t0.val t0.property y) := by
    rw [mfY, p8d]
  have ahM : Ioc (b - r ^ 2) b ⊆ F.interval := by
    intro t ht
    have hs : t - b ∈ Ioc (-r ^ 2) 0 := by constructor <;> linarith [ht.1, ht.2]
    have H := (F.aXf _).mp ⟨ep.forward (t - b) hs p⟩
    have heq : b + (t - b) / 1 = t := by ring
    rwa [heq] at H
  have hzero (h0 : (0 : ℝ) ∈ Ioc (-r ^ 2) 0) (y : X) (hy : y ∈ g.ball p r) :
      ep.aaF 0 h0 y = (⟨b, y⟩ : F.point) := by
    rw [mfY]
    have H := yNh e t0 V hV htime
      (show (0 : ℝ) ∈ Icc (-rho ^ 2) 0 from ⟨neg_nonpos.mpr (sq_nonneg rho), le_rfl⟩)
      y hy
    simpa only [mul_zero] using H
  have jg : rho⁻¹ ^ 2 * q = r⁻¹ ^ 2 := by
    rw [inv_pow, inv_pow, inv_eq_one_div, inv_eq_one_div]
    apply (eq_div_iff (pow_ne_zero 2 hr.ne')).mpr
    rw [mul_assoc, hqr, one_div_mul_cancel (pow_ne_zero 2 jD.ne')]
  have aar (s : ℝ) (hs : s ∈ Ioc (-r ^ 2) 0) (y : X)
      (hy : y ∈ g.ball p r) : |F.aPX (ep.aaF s hs y)| ≤ r⁻¹ ^ 2 := by
    rw [aAW]
    have H := (div_le_iff₀ hq).mp (kq (q * s) (lB s hs) y (bxk ▸ hy))
    exact H.trans_eq jg
  have hsource := hnon r hr aix ahM ep hzero aar
  have z9 := M13.homothety_volume_image g h (Diffeomorph.refl (𝓡 3) X ∞)
    q hq hhom (g.ball p r)
  simp only [Diffeomorph.coe_refl, image_id] at z9
  rw [bxk] at z9 hsource
  have xg : Real.rpow q ((3 : ℝ) / 2) = Real.sqrt q ^ 3 := by
    rw [Real.rpow_eq_pow, Real.rpow_div_two_eq_sqrt (3 : ℝ) hq.le]
    norm_num
  have eS6 : m7 h (h.ball p rho) =
      ENNReal.ofReal (Real.sqrt q ^ 3) * m7 g (h.ball p rho) := by
    convert z9 using 1
    exact congrArg (fun z : ℝ≥0∞ => z * m7 g (h.ball p rho))
      (congrArg ENNReal.ofReal xg).symm
  rw [eS6]
  have heq : ENNReal.ofReal (kappa * rho ^ 3) = ENNReal.ofReal (Real.sqrt q ^ 3) *
      ENNReal.ofReal (kappa * r ^ 3) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg yT.le 3)]
    congr 1
    dsimp only [r]
    field_simp
  rw [heq]
  exact mul_le_mul_right hsource _
end PoincareMT.M30.Cylinder
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
universe u
namespace PoincareMT.M30
open adN
theorem yLJ
    {n : ℕ} (U : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type u} [∀ k, MetricSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j, TendstoLocallyUniformly
      (fun k (p : Piece U i × Piece U j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
    (L : ℕ → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
    (hbound : ∀ i j, ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x))))
    {i₀ : ℕ} (p : Piece U i₀)
    (hcover : ∀ R : ℝ, 0 < R → ∃ s : Finset ℕ,
      ∃ K : ∀ i, Set (Piece U i), (∀ i ∈ s, IsCompact (K i)) ∧
        ∀ᶠ k in atTop, ball (e k i₀ p) R ⊆ ⋃ i ∈ s, e k i '' K i)
    (g : ∀ k, RiemannianMetric n (M k))
    (hdist : ∀ k (x y : M k), edist x y = (g k).edist x y)
    (B : ℕ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (aHj : ∀ i, ContDiffOn ℝ ∞ (B i) (U i))
    (bfJ : ∀ i m K, IsCompact K → K ⊆ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        ((g k).c7 (aeT U hU (e k i))))
      (iteratedFDeriv ℝ m (B i)) atTop K)
    (mo : ∀ i x, x ∈ U i → ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop,
      ∀ v, a * ‖v‖ ^ 2 ≤
        (g k).c7 (aeT U hU (e k i)) x v v) :
    ∃ G : bep g (fun k => e k i₀ p) 1,
      G.f9.aio G.adP ∧
        ∀ R : ℝ, 0 < R → ∃ l : ℕ, ∀ᶠ k in atTop,
          (g (G.subsequence k)).ball (e (G.subsequence k) i₀ p) R ⊆
            G.embedding k '' G.exhaustion l := by
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  let hp := fun i j x y =>
    (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  let O := a7W hp L he c hc jG hopen hconn
  let hO := cIh U hU hp L he c hc jG hopen hconn hsmooth hbound
  let hclosed := eO9 hp L he c hc jG hopen hconn
  let := atE U hU O
  let := aQU U hU O hO
  obtain ⟨hconnected, E, hE, hEc, hEp, hEK, ctF, a1g, sigma, oO,
      f, hf, akM, a0E, alQ⟩ :=
    ivm U hU hD L he c hc jG
      hopen hconn hsmooth hbound p hcover
  let : ConnectedSpace (Quotient O.setoid) := hconnected
  have a4k : Monotone E := monotone_nat_of_le_succ fun j =>
    subset_closure.trans (ctF j)
  have bfK (i : ℕ) : TendstoLocallyUniformlyOn
      (fun k => (g k).c7 (aeT U hU (e k i)))
      (B i) atTop (U i) :=
    aF4.ckD (hU i) (bfJ i 0)
  obtain ⟨ayB, hcoeff, lV⟩ :=
    jBk U hU hp L he c hc jG
      hopen hconn hsmooth g B bfK aHj mo hbound
  let C := O.cl1 U hU hO hclosed
  let gQ := bof U hU O hO ayB lV
  have c0W := llM
    U hU O hO hE a4k a1g f (fun k => (hf k).2.1)
    L (fun k => he (sigma k)) c hc (fun k => jG (sigma k))
    (fun k => hopen (sigma k)) (fun k => hconn (sigma k))
    (fun k => hsmooth (sigma k)) akM a0E (fun k => g (sigma k)) B aHj
    (fun i m K hK hKU V hV =>
      oO.tendsto_atTop.eventually (bfJ i m K hK hKU V hV))
  have fq (R : ℝ) (hR : 0 < R) :
      ∃ l : ℕ, ∀ᶠ k in atTop, ∀ q ∈ frontier (E l),
        ENNReal.ofReal R ≤ (g (sigma k)).edist (e (sigma k) i₀ p) (f k q) := by
    obtain ⟨l, hl⟩ := alQ R hR
    exact ⟨l, hl.mono fun k hk q hq => by simpa only [hdist] using hk q hq⟩
  let G : bep g (fun k => e k i₀ p) 1 := {
    f9 := C
    adP := gQ
    base := O.include i₀ p
    subsequence := sigma
    ahP := oO
    exhaustion := E
    ae9 := hE
    bhm := hEc
    a1H := hEp
    aWt := hEK
    bkG := ctF
    aR6 := a1g
    embedding := f
    bCJ := fun k => (hf k).1
    aRj := fun k => (hf k).2.1
    ay7 := fun k => (hf k).2.2
    cRq := by
      intro q m K hK aHh
      obtain ⟨i, _, htarget, yQ⟩ := jBl U hU O q
      have hKU : K ⊆ U i := by simpa only [htarget] using aHh
      rw [yQ]
      have abE : EqOn
          (gQ.c7 (aeT U hU (O.include i))) (B i) (U i) :=
        llN U hU O hO ayB lV B hcoeff i
      apply (c0W i m K hK hKU).congr_right
      intro x hx
      exact ((baA (hU i) abE m) (hKU hx)).symm
    mfn := by
      intro R hR
      obtain ⟨l, hl⟩ := fq 1 zero_lt_one
      exact ⟨l, hl.mono fun k hk q hq =>
        (ENNReal.ofReal_le_ofReal hR.le).trans (hk q hq)⟩ }
  have aR7 (R : ℝ) (hR : 0 < R) :
      ∃ l : ℕ, ∀ᶠ k in atTop,
        (g (G.subsequence k)).ball (e (G.subsequence k) i₀ p) R ⊆
          G.embedding k '' G.exhaustion l :=
    G.yLK hR (fq R hR)
  exact ⟨G, G.yLL aR7, aR7⟩
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem p90
    (hC : kD.{u}) {S : aew.{u}}
    {epsilon aQJ kappa r₀ mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    (A : ℝ) (hA : 0 < A) {D tau : ℝ} (hD : 0 ≤ D) (kB : 0 < tau)
    (bMD : ∀ᶠ k : ℕ in atTop, ∀ x ∈ S.aj2 k (A + 1),
      ∃ e : abI (S.flow k) ((S.flow k).slice (S.base k).1)
        (S.base k).1 (S.scale k) (Icc (-tau) 0) ({x} : Set _),
        (∀ h₀, e.aaF 0 h₀ x = (⟨(S.base k).1, x⟩ : (S.flow k).point)) ∧
          ∀ s (hs : s ∈ Icc (-tau) 0),
            (S.flow k).scalar (e.aaF s hs x) ≤ D * S.scale k) :
    ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
      Nonempty (aJN S k A tau (13 * max D 1) eta) := by
  classical
  have hA' : 0 < A + 1 := by linarith
  intro eta jh
  filter_upwards [bMD, H.bXL A hA,
    j0M hC S H.branch D hD eta jh]
      with k yRS hcompact acn
  let C := (S.flow k).slice (S.base k).1
  let g : RiemannianMetric 3 C.carrier := (S.flow k).metric (S.base k).1
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : C.carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin 3))
      (Qc (𝓡 3) : C.carrier → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Qv C.carrier := EMetricSpace.ofRiemannianMetric (𝓡 3) C.carrier
  have yT : 0 < Real.sqrt (S.scale k) := Real.sqrt_pos.mpr (S.aez k)
  have hopen (R : ℝ) : IsOpen (S.aj2 k R) := by
    change IsOpen {x : C.carrier |
      edist (S.base k).2 x < ENNReal.ofReal (R / Real.sqrt (S.scale k))}
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hbase (R : ℝ) (hR : 0 < R) : (S.base k).2 ∈ S.aj2 k R := by
    change edist (S.base k).2 (S.base k).2 < ENNReal.ofReal (R / Real.sqrt (S.scale k))
    rw [edist_self]
    exact ENNReal.ofReal_pos.mpr (div_pos hR yT)
  let V : TopologicalSpace.Opens C.carrier := ⟨S.aj2 k (A + 1), hopen (A + 1)⟩
  have adr : closure (S.aj2 k A) ⊆ V := by
    have hclosed : IsClosed {x : C.carrier |
        edist (S.base k).2 x ≤ ENNReal.ofReal (A / Real.sqrt (S.scale k))} :=
      isClosed_le (continuous_const.edist continuous_id) continuous_const
    have hsub : S.aj2 k A ⊆ {x : C.carrier |
        edist (S.base k).2 x ≤ ENNReal.ofReal (A / Real.sqrt (S.scale k))} := by
      intro x hx
      change edist (S.base k).2 x < ENNReal.ofReal (A / Real.sqrt (S.scale k)) at hx
      exact hx.le
    intro x hx
    exact (closure_minimal hsub hclosed hx).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (div_pos hA' yT)).mpr
        (div_lt_div_of_pos_right (by linarith) yT))
  choose ev hzero hscalar using yRS
  let r : C.carrier → V := fun x =>
    if hx : x ∈ V then ⟨x, hx⟩ else ⟨(S.base k).2, hbase (A + 1) hA'⟩
  let p : C.carrier → C.carrier := fun x => (r x).1
  let e (x : C.carrier) : abI (S.flow k) C
      (S.base k).1 (S.scale k) (Icc (-tau) 0) {p x} := ev (r x).1 (r x).2
  have hp (x : C.carrier) (hx : x ∈ V) : p x = x := by
    simp only [p, r, dif_pos hx]
  have hzero' (h₀ : (0 : ℝ) ∈ Icc (-tau) 0) (x : C.carrier) :
      (e x).aaF 0 h₀ (p x) = (⟨(S.base k).1, p x⟩ : (S.flow k).point) :=
    hzero (r x).1 (r x).2 h₀
  have hs₀ : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨neg_nonpos.mpr kB.le, le_rfl⟩
  have l7 (x : C.carrier) (hx : x ∈ V) :
      Qt (𝓡 3) (𝓡 3) ∞ (fun z => (e z).forward 0 hs₀ (p z)) x ∧
        Function.Bijective
          (mfderiv (𝓡 3) (𝓡 3) (fun z => (e z).forward 0 hs₀ (p z)) x) := by
    apply yM8 (S.flow k) (by simp)
    filter_upwards [V.isOpen.mem_nhds hx] with z hz
    change (e z).aaF 0 hs₀ (p z) = (⟨(S.base k).1, z⟩ : (S.flow k).point)
    rw [hzero', hp z hz]
  have z5 : InjOn (fun z => (e z).forward 0 hs₀ (p z)) V := by
    intro x hx y hy hxy
    have aAW := congrArg
      (fun z => (⟨(S.base k).1 + 0 / S.scale k, z⟩ : (S.flow k).point)) hxy
    change (e x).aaF 0 hs₀ (p x) = (e y).aaF 0 hs₀ (p y) at aAW
    rw [hzero', hzero', hp x hx, hp y hy] at aAW
    exact eq_of_heq (Sigma.mk.inj_iff.mp aAW).2
  obtain ⟨E, hE⟩ := Cylinder.yM9 ordConnected_Icc isCompact_Icc
    V (hopen A) ⟨(S.base k).2, hbase A hA⟩ hcompact adr p e hs₀ l7 z5
  have iwh (s : ℝ) (hs : s ∈ Icc (-tau) 0) (x : C.carrier) :
      (S.flow k).scalar (E.aaF s hs x) ≤ D * S.scale k := by
    rw [hE]
    exact hscalar (r x).1 (r x).2 s hs
  have hbounds (s : ℝ) (hs : s ∈ Icc (-tau) 0) (x : C.carrier) :
      |(S.flow k).aPX (E.aaF s hs x)| ≤
          (13 * max D 1) * S.scale k ∧
        ((S.flow k).connection (E.aaF s hs x).1).agn
          (E.aaF s hs x).2 ≤ eta * S.scale k := by
    exact acn (E.aaF s hs x).1
      (((S.flow k).aXf _).mp ⟨(E.aaF s hs x).2⟩)
      (E.aaF s hs x).2 (iwh s hs x)
  refine ⟨{
    embedding := E
    aL2 := ?_
    apC := fun s hs x _ => (hbounds s hs x).1
    bA1 := fun s hs x _ => (hbounds s hs x).2 }⟩
  intro h₀ x hx
  rw [hE, hzero', hp x (adr (subset_closure hx))]
theorem mg1
    (hC : kD.{u}) {S : aew.{u}}
    {epsilon aQJ kappa r₀ mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    (hbound : bDu S) (A : ℝ) (hA : 0 < A) :
    ∃ tau : ℝ, 0 < tau ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
        Nonempty (aJN S k A tau B eta) := by
  obtain ⟨D, hD, tau, kB, bMD⟩ :=
    yRT hC H hbound (A + 1) (by linarith)
  refine ⟨tau, kB, 13 * max (2 * D) 1,
    mul_nonneg (by norm_num) (zero_le_one.trans (le_max_right _ _)), ?_⟩
  exact p90 hC H A hA
    (by linarith) kB bMD
theorem yRU
    (hC : kD.{u}) {S : aew.{u}}
    {epsilon aQJ kappa r₀ mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    {D : ℝ} (hD : 4 ≤ D)
    (yP : ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      ∀ x ∈ S.aj2 k A,
        (S.flow k).scalar ⟨(S.base k).1, x⟩ ≤ D * S.scale k) :
    Nonempty (eWV S kappa r₀) := by
  obtain ⟨tau, kB, bMD⟩ :=
    yRV hC H hD yP
  refine ⟨{
    aqS := H.aqS
    radius_pos := H.radius_pos
    bXL := H.bXL
    ccl := tau
    ccl_pos := kB
    apC := 13 * max (2 * D) 1
    mfe :=
      mul_nonneg (by norm_num) (zero_le_one.trans (le_max_right _ _))
    cylinders := ?_
    asd_at_zero := H.asd_at_zero }⟩
  intro A hA
  exact p90 hC H A hA
    (by linarith) kB (bMD (A + 1) (by linarith))
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
open Set PoincareMT.bY.Splitting
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M30
theorem ySt
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hdim : ∀ x : M, at3 D x = 1)
    (c2M : ∀ x : M,
      ∃ (U : Set M) (V : (y : M) → Qc (𝓡 n) y),
        IsOpen U ∧ x ∈ U ∧
        Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) U ∧
        ∀ y ∈ U, g.inner y (V y) (V y) = 1 ∧
          ∀ w : Qc (𝓡 n) y, D.e4 y (V y) w = 0) :
    IsCoveringMap (am7 D) ∧
      ∀ x : M, Nat.card (am7 D ⁻¹' {x}) = 2 := by
  have heven (x : M) : IsEvenlyCovered (am7 D) x fmQ := by
    obtain ⟨U, V, hU, hx, hV, hn⟩ := c2M x
    exact ⟨inferInstance, U, hx, hU,
      hU.preimage (fW5 D),
      lWb D V hV (fun y _ => hdim y)
        (fun y hy => (hn y hy).1) (fun y hy => (hn y hy).2), fun _ => rfl⟩
  refine ⟨fun x => (heven x).to_isEvenlyCovered_preimage, ?_⟩
  intro x
  rw [← Nat.card_congr (heven x).fiberHomeomorph.toEquiv]
  exact Set.ncard_pair (by norm_num : (1 : ℝ) ≠ -1)
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u v
namespace PoincareMT
variable {M : Type u} {N : Type v}
  [Qb M] [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [T3Space M] [Qf M] [Qk M]
  [Qb N] [Qd (Qa ℝ (Fin 3)) N]
  [Qe (𝓡 3) ∞ N] [T3Space N] [Qf N] [Qk N]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
  {e : Diffeomorph (𝓡 3) (𝓡 3) M N ∞}
private noncomputable def nJ.wc4 (K : nJ h)
    (he : ame g h e 1) (H : aI5 g h e 1)
    (D : aO g) : nJ g where
  epsilon := K.epsilon
  epsilon_pos := K.epsilon_pos
  aBZ := K.aBZ
  aan := K.aan
  axN := K.axN
  carrier := e ⁻¹' K.carrier
  rO := K.rO.preimage e.continuous
  vQ := e ⁻¹' K.vQ
  aCB := e.toHomeomorph.isCompact_preimage.mpr K.aCB
  core := e ⁻¹' K.core
  aA1 := by
    obtain ⟨x, hx⟩ := K.aA1
    exact ⟨e.symm x, by simpa using hx⟩
  ar6 := by
    rw [K.ar6]
    exact e.toHomeomorph.preimage_interior _
  puncture := K.puncture
  aqJ := K.aqJ
  aIN := K.aIN.wc5 e
  connection := D
  j9 := K.j9.boV he H D
  afa := K.afa
  aoh := fun _ hx => K.aoh hx
  baK := rfl
  al8 := by
    change e ⁻¹' K.vQ = e ⁻¹' K.carrier \ e ⁻¹' K.j9.carrier
    rw [K.al8, preimage_sdiff]
  aa4 := e ⁻¹' K.aa4
  tZ := K.tZ.boV he H D
  aA0 := K.aA0
  aEz := fun _ hx => K.aEz hx
  bq1 := rfl
  ar5 := congrArg (fun U => e ⁻¹' U) K.ar5
  a87 := by
    change e ⁻¹' K.aa4 = e ⁻¹' K.carrier ∩ frontier (e ⁻¹' K.j9.carrier)
    rw [K.a87, preimage_inter]
    erw [e.toHomeomorph.preimage_frontier]
    rfl
  aUy := by
    rw [d9.pdN]
    erw [← e.toHomeomorph.preimage_closure]
    exact preimage_mono K.aUy
  aoY := fun _ hx => K.aoY hx
  aFw := by
    erw [← e.toHomeomorph.preimage_frontier]
    rw [K.aFw]
    rfl
  bdR := by
    intro x hx
    obtain ⟨U, φ, hU, hxU, hUK, lP, hzero, hsmooth, d, hd, hderiv⟩ :=
      K.bdR (e x) hx
    let L := e.mfderivToContinuousLinearEquiv (by simp) x
    refine ⟨e ⁻¹' U, φ ∘ e, hU.preimage e.continuous, hxU, fun _ hy => hUK hy,
      fun y hy => lP (e y) hy, hzero,
      hsmooth.comp e.contMDiff.contMDiffOn (fun _ hy => hy), L.symm d, ?_, ?_⟩
    · intro hz
      apply hd
      have hi := congrArg L hz
      simpa only [L.apply_symm_apply, map_zero] using hi
    · have hi := mvfderiv_comp_apply x
        ((hsmooth.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp))
        (e.contMDiff.mdifferentiable (by simp) _) (L.symm d)
      change mvfderiv (𝓡 3) (φ ∘ e) x (L.symm d) =
        mvfderiv (𝓡 3) φ (e x) (L (L.symm d)) at hi
      rw [L.apply_symm_apply] at hi
      exact hi ▸ hderiv
  ahx := by
    intro x hx
    rw [H.c18 D K.connection]
    exact K.ahx (e x) hx
  aPT := by
    rw [H.inY, H.fS4 D K.connection]
    exact K.aPT
  aKj := by
    obtain ⟨b, hb, hbound⟩ := K.aKj
    refine ⟨b, hb, fun x hx y hy => ?_⟩
    rw [H.c18 D K.connection, H.c18 D K.connection]
    exact hbound (e x) hx (e y) hy
  aUB := by
    rw [H.gDc, H.fS4 D K.connection]
    exact K.aUB
  ajj := K.ajj ∘ e
  aOC := fun y hy => K.aOC (e y) hy
  a28 := by
    intro y hy
    change aem g D (g.ball y (K.ajj (e y))) = _
    rw [H.evf, H.fS4 D K.connection]
    exact K.a28 (e y) hy
  aZP := by
    intro y hy
    change closure (g.ball y (K.ajj (e y))) ⊆ e ⁻¹' K.carrier
    rw [H.evf]
    erw [← e.toHomeomorph.preimage_closure]
    exact preimage_mono (K.aZP (e y) hy)
  boL := by
    intro y hy
    change IsCompact (closure (g.ball y (K.ajj (e y))))
    rw [H.evf]
    erw [← e.toHomeomorph.preimage_closure]
    exact e.toHomeomorph.isCompact_preimage.mpr (K.boL (e y) hy)
  bkV := by
    obtain ⟨b, hb, hbound⟩ := K.bkV
    refine ⟨b, hb, fun y hy => ?_⟩
    change ENNReal.ofReal (b * K.ajj (e y) ^ 3) ≤
      m7 g (g.ball y (K.ajj (e y)))
    rw [H.evf, H.gDc]
    exact hbound (e y) hy
  aND := by
    obtain ⟨b, hb, hbound⟩ := K.aND
    refine ⟨b, hb, fun x hx => ?_⟩
    rw [H.lER he D K.connection, H.c18 D K.connection]
    exact hbound (e x) hx
  aUC := by
    obtain ⟨b, hb, hbound⟩ := K.aUC
    refine ⟨b, hb, fun x hx => ?_⟩
    rw [H.lES he D K.connection, H.c18 D K.connection]
    exact hbound (e x) hx
noncomputable def nJ.eas (K : nJ h)
    (he : ame g h e 1) (D : aO g) : nJ g :=
  K.wc4 he
    (Homothety.b4U g h e 1 zero_lt_one he) D
@[simp] theorem nJ.ae50 (K : nJ h)
    (he : ame g h e 1) (D : aO g) :
    (K.eas he D).epsilon = K.epsilon := rfl
@[simp] theorem nJ.ae51 (K : nJ h)
    (he : ame g h e 1) (D : aO g) :
    (K.eas he D).aan = K.aan := rfl
@[simp] theorem nJ.ae52 (K : nJ h)
    (he : ame g h e 1) (D : aO g) :
    (K.eas he D).carrier = e ⁻¹' K.carrier := rfl
@[simp] theorem nJ.ae53 (K : nJ h)
    (he : ame g h e 1) (D : aO g) :
    (K.eas he D).core = e ⁻¹' K.core := rfl
@[simp] theorem nJ.ae54 (K : nJ h)
    (he : ame g h e 1) (D : aO g) :
    (K.eas he D).vQ = e ⁻¹' K.vQ := rfl
@[simp] theorem nJ.ae55 (K : nJ h)
    (he : ame g h e 1) (D : aO g) :
    (K.eas he D).aa4 = e ⁻¹' K.aa4 := rfl
@[simp] theorem nJ.ae56 (K : nJ h)
    (he : ame g h e 1) (D : aO g) :
    (K.eas he D).aqJ = K.aqJ := rfl
@[simp] theorem nJ.ae57 (K : nJ h)
    (he : ame g h e 1) (D : aO g) :
    (K.eas he D).ajj = K.ajj ∘ e := rfl
@[simp] theorem nJ.ae58 (K : nJ h)
    (he : ame g h e 1) (D : aO g) :
    (K.eas he D).connection = D := rfl
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT
variable {M : Type u} {N : Type v}
  [Qb M] [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
  [Qb N] [Qd (Qa ℝ (Fin 3)) N]
  [Qe (𝓡 3) ∞ N]
private theorem wc3
    {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
    (e : Diffeomorph (𝓡 3) (𝓡 3) M N ∞) (he : ame g h e 1)
    (Φ : e8 → N) (z : e8)
    (hΦ : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z)
    (a b : aiK z) :
    oP g (e.symm ∘ Φ) z a b = oP h Φ z a b := by
  let f := e.symm ∘ Φ
  have hdiff : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z :=
    (e.symm.contMDiff.mdifferentiable (by simp) _).comp z hΦ
  have hcomp : e ∘ f = Φ := by
    funext y
    exact e.apply_symm_apply _
  have hd : (mfderiv (𝓡 3) (𝓡 3) e (f z)).comp
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z) =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z := by
    rw [← mfderiv_comp z (e.contMDiff.mdifferentiable (by simp) _) hdiff, hcomp]
  have hv (a : aiK z) :
      mfderiv (𝓡 3) (𝓡 3) e (f z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z a) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z a :=
    congrArg (fun A => A a) hd
  have hm := he (f z)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z a)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z b)
  rw [hv a, hv b, one_mul] at hm
  dsimp only [f, Function.comp_apply] at hm
  rw [e.apply_symm_apply] at hm
  exact hm.symm
namespace amh
variable [Qf M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  [Qf N] [Qk N]
  [T2Space N] [T3Space N] [SecondCountableTopology N] [Qh N]
  {K : oz 3 M} {L : oz 3 N}
  {t epsilon : ℝ}
def eSs (A : amh L t epsilon)
    (e : Diffeomorph (𝓡 3) (𝓡 3) M N ∞)
    (he : ∀ s : ℝ, s ≤ 0 → ame (K.flow.metric s) (L.flow.metric s) e 1) :
    amh K t epsilon := by
  let H := Homothety.b4U (K.flow.metric t) (L.flow.metric t)
    e 1 zero_lt_one (he t A.agF)
  let E := A.adU.boV (he t A.agF) H (K.flow.connection t)
  have hscalar : (K.flow.connection t).aF (e.symm A.center) =
      (L.flow.connection t).aF A.center := by
    simpa only [e.apply_symm_apply] using
      H.c18 (K.flow.connection t) (L.flow.connection t) (e.symm A.center)
  have hR : 0 < (L.flow.connection t).aF A.center := by
    simpa only [A.bPO, A.bhz] using
      A.adU.aiy
  refine {
    agF := A.agF
    center := e.symm A.center
    duration := A.duration
    cRJ := A.cRJ
    d92 := by rw [hscalar]; exact A.d92
    adU := E
    bhz := congrArg e.symm A.bhz
    aZU := A.aZU
    bPO := rfl
    aj0 := ?_ }
  apply aiP.congr (B' := fun s z a b =>
    (L.flow.connection t).aF A.center *
      oP
        (L.flow.metric (t + s / (L.flow.connection t).aF A.center))
        A.adU.cO z a b) ?_ A.aj0
  intro s hs z hz a b
  rw [hscalar]
  have htime : t + s / (L.flow.connection t).aF A.center ≤ 0 :=
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs.2 hR.le)).trans A.agF
  have hΦ : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      A.adU.cO z := by
    apply (A.adU.acz.contMDiffAt ?_).mdifferentiableAt (by simp)
    apply (isOpen_univ.prod isOpen_Ioo).mem_nhds
    exact ⟨mem_univ _, by simpa only [A.aZU] using hz⟩
  exact congrArg (fun r : ℝ => (L.flow.connection t).aF A.center * r)
    (wc3 e (he _ htime) A.adU.cO z hΦ a b)
variable (A : amh L t epsilon)
  (e : Diffeomorph (𝓡 3) (𝓡 3) M N ∞)
  (he : ∀ s : ℝ, s ≤ 0 → ame (K.flow.metric s) (L.flow.metric s) e 1)
@[simp] theorem ae5O : (A.eSs e he).center = e.symm A.center := rfl
@[simp] theorem ae5P : (A.eSs e he).duration = A.duration := rfl
@[simp] theorem ae5Q :
    (A.eSs e he).adU.carrier = e ⁻¹' A.adU.carrier := rfl
@[simp] theorem ae5R :
    (A.eSs e he).adU.cO =
      e.symm ∘ A.adU.cO := rfl
@[simp] theorem ae5S :
    (A.eSs e he).adU.dD =
      A.adU.dD ∘ e := rfl
@[simp] theorem ae5T (a b : ℝ) :
    (A.eSs e he).adU.region a b =
      e ⁻¹' A.adU.region a b := rfl
@[simp] theorem ae5U :
    (A.eSs e he).adU.lK =
      e ⁻¹' A.adU.lK := rfl
def fS3 (an1 : L.flow = K.flow.a5z e.symm) :
    amh K t epsilon := by
  apply A.eSs e
  intro s _ x a b
  have hid : e.symm ∘ e = id := by
    funext y
    exact e.symm_apply_apply y
  rw [an1, bY.eOe]
  have hi := mfderiv_comp x (e.symm.mdifferentiable (by simp) (e x))
    (e.mdifferentiable (by simp) x)
  rw [hid, mfderiv_id] at hi
  have ha := congrArg (fun T => T a) hi
  have hb := congrArg (fun T => T b) hi
  change a = mfderiv (𝓡 3) (𝓡 3) e.symm (e x) (mfderiv (𝓡 3) (𝓡 3) e x a) at ha
  change b = mfderiv (𝓡 3) (𝓡 3) e.symm (e x) (mfderiv (𝓡 3) (𝓡 3) e x b) at hb
  rw [← ha, ← hb, e.symm_apply_apply, one_mul]
variable (an1 : L.flow = K.flow.a5z e.symm)
@[simp] theorem ae5V :
    (A.fS3 e an1).center = e.symm A.center := rfl
@[simp] theorem ae5W :
    (A.fS3 e an1).duration = A.duration := rfl
@[simp] theorem ae5X :
    (A.fS3 e an1).adU.carrier = e ⁻¹' A.adU.carrier := rfl
@[simp] theorem ae5Y :
    (A.fS3 e an1).adU.cO =
      e.symm ∘ A.adU.cO := rfl
@[simp] theorem ae5Z :
    (A.fS3 e an1).adU.dD =
      A.adU.dD ∘ e := rfl
end amh
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
set_option maxSynthPendingDepth 12
open scoped BigOperators
namespace PoincareMT.d9
open aaI abq
private theorem pfd (a b c d : ℝ) :
    |a - b - c + d| ≤ |a| + |b| + |c| + |d| := by
  simpa only [Real.norm_eq_abs] using (norm_add_le (a - b - c) d).trans
    (add_le_add ((norm_sub_le (a - b) c).trans
      (add_le_add (norm_sub_le a b) le_rfl)) le_rfl)
private theorem pfe
    {E F : Type*} [Ql E] [Qq ℝ E]
    [Ql F] [Qq ℝ F]
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] F) (u v w : E) :
    ‖T u v w‖ ≤ ‖T‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
  exact ((T u v).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (T.le_opNorm₂ u v) (norm_nonneg _))
private theorem pff
    {E : Type*} [Ql E] [Qq ℝ E]
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u v w z : E) :
    ‖T u v w z‖ ≤ ‖T‖ * ‖u‖ * ‖v‖ * ‖w‖ * ‖z‖ := by
  exact ((T u v w).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (pfe T u v w) (norm_nonneg _))
theorem wg1 {J : afh 3} {δ : ℝ}
    (hi : ‖J.1.inverse‖ ≤ 2) (fO : ‖J.2.1‖ ≤ δ)
    (u v : Qa ℝ (Fin 3)) :
    ‖aKk J u v‖ ≤ 3 * δ * ‖u‖ * ‖v‖ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans fO
  calc
    _ ≤ ‖J.1.inverse‖ * ‖asL J.2.1 u v‖ := J.1.inverse.le_opNorm _
    _ ≤ 2 * ((3 / 2 : ℝ) * δ * ‖u‖ * ‖v‖) := by
      apply mul_le_mul hi _ (norm_nonneg _) (by norm_num)
      exact (jjU _ u v).trans (by gcongr)
    _ = _ := by ring
theorem wg2 {J : afh 3} {K : ℝ}
    (fO : J.2.1 = 0) (kJ : ‖J.2.2‖ ≤ K)
    (u w v z : Qa ℝ (Fin 3))
    (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    |aY3 J u w v z| ≤ 2 * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans kJ
  have hΓ (a b : Qa ℝ (Fin 3)) : aKk J a b = 0 := by
    simp [aKk, fO, asL]
  have hb (a b c d : Qa ℝ (Fin 3))
      (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
      |J.2.2 a b c d| ≤ K := by
    calc
      _ ≤ ‖J.2.2‖ * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := pff _ _ _ _ _
      _ ≤ K * 1 * 1 * 1 * 1 := by gcongr
      _ = _ := by ring
  simp only [aY3, hΓ, fO, zero_apply, map_zero,
    add_zero, sub_zero, neg_zero, abs_mul]
  have h := pfd (J.2.2 u z w v) (J.2.2 u v w z)
    (J.2.2 w z u v) (J.2.2 w v u z)
  have h₁ := hb u z w v hu hz hw hv
  have h₂ := hb u v w z hu hv hw hz
  have h₃ := hb w z u v hw hz hu hv
  have h₄ := hb w v u z hw hv hu hz
  norm_num
  linarith
theorem wg3 {J J₀ : afh 3} {δ : ℝ}
    (hδ : 0 ≤ δ) (aBe : δ ≤ 1)
    (hg : ‖J.1‖ ≤ 3) (hi : ‖J.1.inverse‖ ≤ 2)
    (fO : ‖J.2.1‖ ≤ δ) (cIQ : J₀.2.1 = 0)
    (kJ : ‖J.2.2 - J₀.2.2‖ ≤ δ)
    (u w v z : Qa ℝ (Fin 3))
    (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    |aY3 J u w v z - aY3 J₀ u w v z| ≤ 62 * δ := by
  have hΓ := wg1 hi fO
  have hΓ₀ (a b : Qa ℝ (Fin 3)) : aKk J₀ a b = 0 := by
    simp [aKk, cIQ, asL]
  have htwo (a b c d : Qa ℝ (Fin 3))
      (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
      |J.2.2 a b c d - J₀.2.2 a b c d| ≤ δ := by
    have h := pff (J.2.2 - J₀.2.2) a b c d
    simp only [sub_apply, Real.norm_eq_abs] at h
    calc
      _ ≤ ‖J.2.2 - J₀.2.2‖ * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := h
      _ ≤ δ * 1 * 1 * 1 * 1 := by gcongr
      _ = δ := by ring
  have pfi (a b c d : Qa ℝ (Fin 3))
      (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
      |J.2.1 a (aKk J b c) d| ≤ 3 * δ ^ 2 := by
    calc
      _ ≤ ‖J.2.1‖ * ‖a‖ * ‖aKk J b c‖ * ‖d‖ :=
        pfe _ _ _ _
      _ ≤ δ * 1 * (3 * δ * 1 * 1) * 1 := by
        gcongr
        exact (hΓ b c).trans (by gcongr)
      _ = _ := by ring
  have afR (a b c d : Qa ℝ (Fin 3))
      (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
      |J.1 (aKk J a (aKk J b c)) d| ≤ 27 * δ ^ 2 := by
    calc
      _ ≤ ‖J.1‖ * ‖aKk J a (aKk J b c)‖ * ‖d‖ :=
        J.1.le_opNorm₂ _ _
      _ ≤ 3 * (3 * δ * 1 * (3 * δ * 1 * 1)) * 1 := by
        gcongr
        exact (hΓ a (aKk J b c)).trans (by
          gcongr
          exact (hΓ b c).trans (by gcongr))
      _ = _ := by ring
  have hlin : |(2⁻¹ : ℝ) *
      ((J.2.2 u z w v - J₀.2.2 u z w v) -
        (J.2.2 u v w z - J₀.2.2 u v w z) -
        (J.2.2 w z u v - J₀.2.2 w z u v) +
        (J.2.2 w v u z - J₀.2.2 w v u z))| ≤ 2 * δ := by
    rw [abs_mul]
    have h₁ := htwo u z w v hu hz hw hv
    have h₂ := htwo u v w z hu hv hw hz
    have h₃ := htwo w z u v hw hz hu hv
    have h₄ := htwo w v u z hw hv hu hz
    have ht := pfd
      (J.2.2 u z w v - J₀.2.2 u z w v) (J.2.2 u v w z - J₀.2.2 u v w z)
      (J.2.2 w z u v - J₀.2.2 w z u v) (J.2.2 w v u z - J₀.2.2 w v u z)
    norm_num
    linarith
  have wg4 : |(-J.2.1 u (aKk J w z) v +
      J.2.1 w (aKk J u z) v +
      J.1 (aKk J u (aKk J w z)) v -
      J.1 (aKk J w (aKk J u z)) v)| ≤ 60 * δ ^ 2 := by
    calc
      _ ≤ |J.2.1 u (aKk J w z) v| +
          |J.2.1 w (aKk J u z) v| +
          |J.1 (aKk J u (aKk J w z)) v| +
          |J.1 (aKk J w (aKk J u z)) v| := by
        simpa only [Real.norm_eq_abs, abs_neg] using (norm_sub_le
          (-J.2.1 u (aKk J w z) v + J.2.1 w (aKk J u z) v +
            J.1 (aKk J u (aKk J w z)) v)
          (J.1 (aKk J w (aKk J u z)) v)).trans
          (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ 3 * δ ^ 2 + 3 * δ ^ 2 + 27 * δ ^ 2 + 27 * δ ^ 2 := by
        gcongr
        exact pfi u w z v hu hw hz hv
        exact pfi w u z v hw hu hz hv
        exact afR u w z v hu hw hz hv
        exact afR w u z v hw hu hz hv
      _ = _ := by ring
  have heq : aY3 J u w v z - aY3 J₀ u w v z =
      (2⁻¹ : ℝ) * ((J.2.2 u z w v - J₀.2.2 u z w v) -
        (J.2.2 u v w z - J₀.2.2 u v w z) -
        (J.2.2 w z u v - J₀.2.2 w z u v) +
        (J.2.2 w v u z - J₀.2.2 w v u z)) +
      (-J.2.1 u (aKk J w z) v + J.2.1 w (aKk J u z) v +
        J.1 (aKk J u (aKk J w z)) v -
        J.1 (aKk J w (aKk J u z)) v) := by
    simp only [aY3, hΓ₀, cIQ, zero_apply,
      map_zero, add_zero, sub_zero, neg_zero]
    ring
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add hlin wg4).trans (by nlinarith))
end PoincareMT.d9
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qk M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : d9 g)
omit [T2Space M] in
theorem pfR
    {A : Set e8} (hA : Qy A) :
    ((g.e6.restrict N.carrier).map N.dD) A =
      g.e6 (N.cO '' (A ∩ N.acG)) := by
  have hm : AEMeasurable N.dD (g.e6.restrict N.carrier) :=
    N.afX.continuousOn.aemeasurable N.rO.measurableSet
  rw [Measure.map_apply_of_aemeasurable hm hA,
    Measure.restrict_apply' N.rO.measurableSet]
  congr 1
  ext x
  constructor
  · intro hx
    exact ⟨N.dD x, ⟨hx.1, N.aa3 x hx.2⟩,
      N.aif hx.2⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨by simpa only [mem_preimage, N.aib hz.2] using hz.1,
      N.acj hz.2⟩
theorem wiA :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon)) ^ 3 •
        (cBw.restrict N.acG) ≤
      (g.e6.restrict N.carrier).map N.dD ∧
      (g.e6.restrict N.carrier).map N.dD ≤
        ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon)) ^ 3 •
          (cBw.restrict N.acG) := by
  constructor
  · apply Measure.le_iff.mpr
    intro A hA
    rw [Measure.smul_apply, Measure.restrict_apply hA,
      N.pfR hA]
    exact (N.ion
      (hA.inter N.aJf.measurableSet) inter_subset_right).1
  · apply Measure.le_iff.mpr
    intro A hA
    rw [Measure.smul_apply, Measure.restrict_apply hA,
      N.pfR hA]
    exact (N.ion
      (hA.inter N.aJf.measurableSet) inter_subset_right).2
theorem wiB
    {F : e8 → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon)) ^ 3 *
        (∫⁻ z in N.acG, F z ∂cBw) ≤
      ∫⁻ x in N.carrier, F (N.dD x) ∂g.e6 ∧
      (∫⁻ x in N.carrier, F (N.dD x) ∂g.e6) ≤
        ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon)) ^ 3 *
          ∫⁻ z in N.acG, F z ∂cBw := by
  have hm : AEMeasurable N.dD (g.e6.restrict N.carrier) :=
    N.afX.continuousOn.aemeasurable N.rO.measurableSet
  have hmap := lintegral_map' hF.aemeasurable hm
  obtain ⟨jG, j4⟩ := N.wiA
  constructor
  · have h := lintegral_mono' jG (f := F) (g := F) (fun _ => le_rfl)
    simpa only [lintegral_smul_measure, smul_eq_mul, hmap] using h
  · have h := lintegral_mono' j4 (f := F) (g := F) (fun _ => le_rfl)
    simpa only [lintegral_smul_measure, smul_eq_mul, hmap] using h
theorem pfS
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon)) ^ 3 *
        (cbJ *
          ∫⁻ t in Ioo (-N.epsilon⁻¹) N.epsilon⁻¹, F t) ≤
      ∫⁻ x in N.carrier, F (N.dD x).2 ∂g.e6 ∧
      (∫⁻ x in N.carrier, F (N.dD x).2 ∂g.e6) ≤
        ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon)) ^ 3 *
          (cbJ *
            ∫⁻ t in Ioo (-N.epsilon⁻¹) N.epsilon⁻¹, F t) := by
  simpa only [Function.comp_def, acG, wiC hF] using
    N.wiB (hF.comp measurable_snd)
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.d9
theorem wi3 {α : ℝ} (hα : 0 < α) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
        (N : d9 g),
        N.epsilon ≤ ε₀ → ∀ {γ : ℝ → M} {L : ℝ},
        N.scale / (100 * N.epsilon) < L →
        g.og γ (Icc 0 L) →
        (∀ t ∈ Icc 0 L, γ t ∈ N.carrier) →
        (∀ t ∈ Icc 0 L,
          g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) = 1) →
        (∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L,
          a ≤ b → ENNReal.ofReal (b - a) ≤
            adk g N.carrier (γ a) (γ b)) →
        (N.dD (γ 0)).2 < (N.dD (γ L)).2 →
        ∀ t ∈ Icc 0 L,
        let a : TangentSpace (𝓡 3) (γ t) := N.scale⁻¹ •
          mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
            N.cO (N.dD (γ t)) (0, 1)
        g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1 - a) < α := by
  obtain ⟨K, hK⟩ := lGe.{u}
  let C := Real.sqrt 2 * (Real.pi + 1)
  obtain ⟨β, ε₀, _, hε₀, _, ko⟩ :=
    pgs K C (half_pos hα)
  refine ⟨ε₀, hε₀, ?_⟩
  intro M _ _ _ _ _ _ _ g N hN γ L hL hγ o7 hunit ahG aAg t ht
  let f := N.c2a ∘ γ
  let acc := fun t => N.connection.k8 N.c2a (γ t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)
  have hf (t : ℝ) (ht : t ∈ Icc 0 L) : HasDerivAt f (deriv f t) t :=
    (N.pgt hγ o7 ht).differentiableAt.hasDerivAt
  have hv (t : ℝ) (ht : t ∈ Icc 0 L) : HasDerivAt (deriv f) (acc t) t :=
    wkj N.connection N hγ o7 ht
  have hacc (t : ℝ) (ht : t ∈ Icc 0 L) : |acc t| ≤ K * N.epsilon / N.scale ^ 2 :=
    hK N (o7 t ht) _ (hunit t ht)
  have hc (a : ℝ) (ha : a ∈ Icc 0 L) (b : ℝ) (hb : b ∈ Icc 0 L) (_ : a ≤ b) :
      adk g N.carrier (γ a) (γ b) ≤
        ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) * (|f b - f a| + C)) :=
    N.cma (o7 a ha) (o7 b hb)
  have h := ko N.epsilon N.epsilon_pos hN N.scale N.iO
  have abx := N.wkk hL h.1 h.2.1
    hf hv hacc (show 0 ≤ C by dsimp [C]; positivity) ahG hc aAg t ht
  rw [(N.pgt hγ o7 ht).deriv] at abx
  exact (N.wkl (o7 t ht)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) (hunit t ht) (half_pos hα).le abx
    h.2.2.le).trans_lt (half_lt_self hα)
end PoincareMT.d9
end
end
section
set_option maxSynthPendingDepth 12
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology Bundle BigOperators
namespace PoincareMT.aaI
theorem dnM {n : ℕ}
    {B B' : Qa ℝ (Fin n) → aaT n} {x : Qa ℝ (Fin n)}
    (h : B =ᶠ[𝓝 x] B') : aax B x = aax B' x := by
  simp only [aax, h.eq_of_nhds, h.fderiv_eq, (h.fderiv (𝕜 := ℝ)).fderiv_eq]
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem fhV {g : RiemannianMetric n M} (D : aO g)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M} (he : Qg (𝓡 n) (𝓡 n) ∞ e U)
    (hi : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible)
    {x : Qa ℝ (Fin n)} (hx : x ∈ U) (u v : Qa ℝ (Fin n)) :
    byo (aax (g.c7 e) x) u v =
      D.e4 (e x) (mfderiv (𝓡 n) (𝓡 n) e x u) (mfderiv (𝓡 n) (𝓡 n) e x v) := by
  have hcoeff : Qw ℝ ∞ (g.c7 e) U := fun y hy =>
    (g.aii (he.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  obtain ⟨gE, DE, V, hV, hxV, hVU, heq⟩ := RiemannianMetric.aIZ
    hU hx (g.c7 e) hcoeff (fun y _ u v => g.symm (e y) _ _)
    (fun y hy w hw => by
      apply g.pos (e y)
      intro hz
      apply hw
      apply (hi y hy).injective
      rw [map_zero]
      convert! hz using 1)
  have d7 (y : Qa ℝ (Fin n)) (hy : y ∈ V) (u v) :
      gE.inner y u v = g.inner (e y)
        (mfderiv (𝓡 n) (𝓡 n) e y u) (mfderiv (𝓡 n) (𝓡 n) e y v) :=
    congrArg (fun B => B u v) (heq y hy)
  have hB : gE.jd =ᶠ[𝓝 x] g.c7 e := by
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact heq y hy
  rw [← dnM hB, ePR DE]
  exact DE.bgB D hV (he.mono hVU) d7 hxV u v
theorem dRe {J : Set ℝ} (F : bY n M J)
    (hJ : IsOpen J) {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M} (he : Qg (𝓡 n) (𝓡 n) ∞ e U)
    (hi : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible)
    {t : ℝ} (ht : t ∈ J) {x : Qa ℝ (Fin n)} (hx : x ∈ U) :
    deriv (fun s => (F.metric s).c7 e x) t =
      a5C n (aax ((F.metric t).c7 e) x) := by
  classical
  rw [eTD (EuclideanSpace.basisFun (Fin n) ℝ)
    (deriv (fun s => (F.metric s).c7 e x) t)]
  unfold a5C
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [F.j3Y hJ hU he ht hx,
    fhV (F.connection t) hU he hi hx]
end PoincareMT.aaI
end
section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aaI
theorem c0V
    (n q : ℕ) (K : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {M : Type*} [Qb M]
        [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
        {J : Set ℝ} (F : bY n M J), IsOpen J →
        ∀ {U : Set (Qa ℝ (Fin n))}, IsOpen U →
        ∀ {e : Qa ℝ (Fin n) → M}, Qg (𝓡 n) (𝓡 n) ∞ e U →
        (∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible) →
        ∀ {t : ℝ}, t ∈ J → ∀ {x : Qa ℝ (Fin n)}, x ∈ U →
        (∀ v, a * ‖v‖ ^ 2 ≤ (F.metric t).c7 e x v v) →
        (∀ v, (F.metric t).c7 e x v v ≤ b * ‖v‖ ^ 2) →
        (∀ s ≤ q + 1, (F.connection t).aah s (e x) ≤ K s) →
        (∀ j, 1 ≤ j → j ≤ q →
          ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x‖ ≤ A ^ j) →
        ‖deriv (fun s => iteratedFDeriv ℝ (q + 1) ((F.metric s).c7 e) x) t‖ ≤
          C * (1 + ‖iteratedFDeriv ℝ (q + 1) ((F.metric t).c7 e) x‖) := by
  obtain ⟨C, hC, awc⟩ := zmm n q K hK ha hb A hA
  refine ⟨(n : ℝ) * n * (2 * C), by positivity, ?_⟩
  intro M _ _ _ J F hJ U hU e he hi t ht x hx jG j4 kq qO
  let B := fun z : ℝ × Qa ℝ (Fin n) => (F.metric z.1).c7 e z.2
  have hB : Qw ℝ ∞ B (J ×ˢ U) := F.cux hJ hU he
  let k := fun y => deriv (fun s => B (s, y)) t
  have hk : Qp ℝ ∞ k x :=
    ((qke hB hJ hU).contDiffAt (x := (t, x))
      ((hJ.prod hU).mem_nhds ⟨ht, hx⟩)).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have aoC := jNY hB hJ hU ht
    (fun y hy => (F.gFc hJ hU he ht hy).hasDerivAt)
    (q + 1) hx
  rw [aoC.deriv]
  have aqt (p r : Fin n) :
      ‖iteratedFDeriv ℝ (q + 1) (fun y => k y (EuclideanSpace.basisFun (Fin n) ℝ p)
        (EuclideanSpace.basisFun (Fin n) ℝ r)) x‖ ≤
        2 * C * (1 + ‖iteratedFDeriv ℝ (q + 1) ((F.metric t).c7 e) x‖) := by
    let u := EuclideanSpace.basisFun (Fin n) ℝ p
    let v := EuclideanSpace.basisFun (Fin n) ℝ r
    let R := fun y => (F.connection t).e4 (e y)
      (mfderiv (𝓡 n) (𝓡 n) e y u) (mfderiv (𝓡 n) (𝓡 n) e y v)
    have acP : (fun y => k y u v) =ᶠ[𝓝 x] (fun y => -2 * R y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact F.j3Y hJ hU he ht hy u v
    have abK : R =ᶠ[𝓝 x] (fun y => (-1 / 2 : ℝ) * (k y u v)) := by
      filter_upwards [acP] with y hy
      rw [hy]
      ring
    have hR : Qp ℝ ∞ R x :=
      (contDiffAt_const.mul ((hk.clm_apply contDiffAt_const).clm_apply
        contDiffAt_const)).congr_of_eventuallyEq abK
    rw [(acP.iteratedFDeriv (𝕜 := ℝ) (q + 1)).eq_of_nhds]
    change ‖iteratedFDeriv ℝ (q + 1) (fun y => (-2 : ℝ) • R y) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hR.of_le (by exact_mod_cast le_top)),
      norm_smul, Real.norm_eq_abs]
    norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hr := awc (F.connection t) hU he hi hx jG j4 kq qO p r
    calc
      _ ≤ 2 * (C * (1 + ‖iteratedFDeriv ℝ (q + 1)
          ((F.metric t).c7 e) x‖)) := mul_le_mul_of_nonneg_left hr (by norm_num)
      _ = _ := by ring
  have h := es5
    (EuclideanSpace.basisFun (Fin n) ℝ) hk (q + 1) aqt
  apply h.trans_eq
  ring
end PoincareMT.aaI
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
open Set Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable def ffN (n : ℕ) (alpha delta : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * alpha) * delta / 4
noncomputable def jzd (n : ℕ) (K t rho : ℝ) : ℝ :=
  Real.exp ((n : ℝ) * K * t) / rho
theorem uWF
    {alpha delta : ℝ} (hdelta : 0 < delta) :
    0 < ffN n alpha delta := by
  unfold ffN
  positivity
theorem lik (n : ℕ) (K alpha delta : ℝ)
    (hK : 0 < K) (hdelta : 0 < delta) :
    ∃ L G : ℝ, 0 ≤ L ∧ 0 ≤ G ∧
      ∀ (N : Type u) [Qb N]
        [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
        [T2Space N],
      ∀ (T : ℝ), 0 ≤ T → T ≤ alpha / K →
      ∀ (F : bY n N (Icc 0 T)) (p : N) (C : Set N),
        Qi C →
        (∀ t ∈ Icc 0 T,
          closure ((F.metric t).ball p (ffN n alpha delta)) ⊆ C) →
        (∀ t ∈ Icc 0 T, ∀ y ∈ C, (F.connection t).iQ y ≤ K) →
        p ∈ C ∧ ∃ η : ℝ → N → ℝ,
          Qn (Function.uncurry η) (Icc 0 T ×ˢ C) ∧
          (∀ t ∈ Icc 0 T, ∀ y ∈ C, 0 ≤ η t y) ∧
          (∀ t ∈ Icc 0 T, ∀ y ∈ C, η t y ≤ 1) ∧
          (∀ t ∈ Icc 0 T, ∀ y ∈ C \ interior C, η t y = 0) ∧
          (∀ t ∈ Icc 0 T, η t p = 1) ∧
          ffM F.metric F.connection T C η L G := by
  obtain ⟨C₁, C₂, Gp, hC₁, hC₂, hGp, aDT⟩ := uWG
  let R := ffN n alpha delta
  let B := Real.exp ((n : ℝ) * alpha) / R
  let L := (2 * (n : ℝ) * C₁ + C₂) * B ^ 2 + C₁ * (n : ℝ) * K
  let G := Gp * B ^ 2
  have hR : 0 < R := uWF hdelta
  have hB : 0 < B := div_pos (Real.exp_pos _) hR
  refine ⟨L, G, ?_, ?_, ?_⟩
  · dsimp only [L]
    positivity
  · exact mul_nonneg hGp.le (sq_nonneg B)
  intro N _ _ _ _ T hT hTK F p C hC an1 hRm
  let b : ℝ → ℝ := fun t => jzd n K t R
  let f : ℝ → N → ℝ := fun t y => bmF (F.metric t) p R y
  let η : ℝ → N → ℝ := fun t y => aXe (b t * f t y)
  have hb (t : ℝ) : 0 < b t := div_pos (Real.exp_pos _) hR
  have hcap {t : ℝ} (ht : t ∈ Icc 0 T) : 1 ≤ b t * R := by
    dsimp only [b, jzd]
    rw [div_mul_cancel₀ _ (ne_of_gt hR)]
    exact Real.one_le_exp_iff.mpr
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hK.le) ht.1)
  have hbmax {t : ℝ} (ht : t ∈ Icc 0 T) : b t ≤ B := by
    apply div_le_div_of_nonneg_right _ hR.le
    apply Real.exp_le_exp.mpr
    have htK : t * K ≤ alpha := (le_div_iff₀ hK).mp (ht.2.trans hTK)
    have hc := mul_le_mul_of_nonneg_left htK (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    nlinarith only [hc]
  have alI : ∀ t ∈ Icc 0 T, (F.metric t).ball p R ⊆ C := by
    intro t ht y hy
    exact an1 t ht (subset_closure hy)
  have hself (t : ℝ) : (F.metric t).edist p p = 0 := by
    letI : Bundle.RiemannianBundle (Qc (𝓡 n) : N → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    exact Manifold.riemannianEDist_self
  have a5s (t : ℝ) : p ∈ (F.metric t).ball p R := by
    change (F.metric t).edist p p < ENNReal.ofReal R
    rw [hself]
    exact ENNReal.ofReal_pos.mpr hR
  have hηp (t : ℝ) : η t p = 1 := by
    dsimp only [η, f]
    rw [gwD (a5s t), hself,
      ENNReal.toReal_zero, mul_zero]
    exact jze (by norm_num)
  have hη0 (t : ℝ) (y : N) : 0 ≤ η t y := (liK _).1
  have hη1 (t : ℝ) (y : N) : η t y ≤ 1 := (liK _).2
  have uWH (t : ℝ) : Qr (η t) :=
    ffR.continuous.comp
      (continuous_const.mul (liL (F.metric t) p R))
  have hηC : Qn (Function.uncurry η) (Icc 0 T ×ˢ C) := by
    have hf := liM F hK.le hR p alI hRm
    have csB : Qr (fun z : ℝ × N => b z.1) := by
      dsimp only [b, jzd]
      fun_prop
    exact ffR.continuous.comp_continuousOn
      ((csB.continuousOn.mul hf).mono (fun z hz => ⟨hz.1, mem_univ z.2⟩))
  have mo {t : ℝ} (ht : t ∈ Icc 0 T) {y : N} (hy : 0 < η t y) :
      y ∈ (F.metric t).ball p R := by
    by_contra hnot
    have hd := ibX hR.le (le_of_not_gt hnot)
    have hz : η t y = 0 := by
      dsimp only [η, f]
      rw [hd]
      exact liN (hcap ht)
    exact (ne_of_gt hy) hz
  have fq : ∀ t ∈ Icc 0 T, ∀ y ∈ C \ interior C, η t y = 0 := by
    intro t ht y hy
    apply le_antisymm _ (hη0 t y)
    by_contra hnot
    have hpos : 0 < η t y := lt_of_not_ge hnot
    apply hy.2
    exact mem_interior.mpr ⟨{z | 0 < η t z},
      (fun z hz => alI t ht (mo ht hz)),
      isOpen_lt continuous_const (uWH t), hpos⟩
  have aya {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
      (hst : s ≤ t) (y : N) : η t y ≤ η s y := by
    apply liO
    have hh := liP F hK.le hR p alI hRm hs ht y
    rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)] at hh
    have he : b s * Real.exp ((n : ℝ) * K * (t - s)) = b t := by
      dsimp only [b, jzd]
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      congr 2
      ring
    calc
      b s * f s y ≤ b s * (Real.exp ((n : ℝ) * K * (t - s)) * f t y) :=
        mul_le_mul_of_nonneg_left hh (hb s).le
      _ = b t * f t y := by rw [← mul_assoc, he]
  refine ⟨alI 0 ⟨le_rfl, hT⟩ (a5s 0), η, hηC,
    (fun t _ y _ => hη0 t y), (fun t _ y _ => hη1 t y), fq,
    (fun t _ => hηp t), ?_⟩
  intro t ht y hy hpos ε hε
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  have b9Z : Qi (closure ((F.metric t).ball p R)) :=
    hC.of_isClosed_subset isClosed_closure (an1 t ht')
  obtain ⟨V, v, hV, hyV, hv, biB, dyV, kHs, uWI⟩ :=
    uWJ (F.connection t) p y
      hR hK.le (hb t) (hcap ht') b9Z
      (fun z hz => hRm t ht' z (alI t ht' hz))
      hC₁ hC₂.le hGp.le aDT hpos hε
  refine ⟨fun _ z => v z, 0, V, hV, hyV, hv, biB, dyV, ?_, ?_, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [biB]
    exact aya ⟨hs.1, hs.2.trans ht.2⟩ ht' hs.2 y
  · exact hasDerivWithinAt_const t (Icc 0 t) (v y)
  · have hb2 : b t ^ 2 ≤ B ^ 2 := (sq_le_sq₀ (hb t).le hB.le).2 (hbmax ht')
    exact kHs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb2 hGp.le) hpos.le)
  · have hb2 : b t ^ 2 ≤ B ^ 2 := (sq_le_sq₀ (hb t).le hB.le).2 (hbmax ht')
    have hcoeff : 0 ≤ 2 * (n : ℝ) * C₁ + C₂ := by positivity
    simpa only [zero_sub, L] using uWI.trans
      (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hb2 hcoeff) le_rfl) le_rfl)
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology unitInterval
universe u
namespace PoincareMT
theorem lkd
    {F : kW.{u}} {T : ℝ} {W : aFb F}
    (P : aMw F T W)
    (a b : Set.Icc (0 : ℝ) T) (hab : a.1 < b.1)
    (hJ : Disjoint F.lG (Set.Ioc a.1 b.1))
    (s t : Set.Icc (0 : ℝ) T) (hst : s.1 < t.1)
    (hK : Disjoint F.lG (Set.Ioc s.1 t.1))
    (hs : s.1 ∈ Set.Icc a.1 b.1) (ht : t.1 ∈ Set.Icc a.1 b.1)
    (x : (P.component s).carrier.carrier) :
    (P.component t).inclusion (P.bhi s t hst hK x) =
      (F.am3 a.1 b.1 hab
        (fun _u hu => P.afN ⟨a.2.1.trans hu.1, hu.2.trans b.2.2⟩) hJ).transport
        ⟨s.1, hs⟩ ⟨t.1, ht⟩ ((P.component s).inclusion x) := by
  rw [P.jAd]
  exact F.clT s.1 t.1 a.1 b.1 hst _ hK hab _ hJ
    s.1 t.1 ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hs ht _
theorem u2H
    {F : kW.{u}} {T : ℝ} {W : aFb F}
    (P : aMw F T W)
    (a b c : Set.Icc (0 : ℝ) T) (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (b5V : Disjoint F.lG (Set.Ioc a.1 b.1))
    (d7L : Disjoint F.lG (Set.Ioc b.1 c.1))
    (cHw : Disjoint F.lG (Set.Ioc a.1 c.1))
    (x : (P.component a).carrier.carrier) :
    P.bhi b c hbc d7L (P.bhi a b hab b5V x) =
      P.bhi a c (hab.trans hbc) cHw x := by
  apply (P.component c).tA.injective
  rw [lkd P a c (hab.trans hbc) cHw
    b c hbc d7L ⟨hab.le, hbc.le⟩ ⟨(hab.trans hbc).le, le_rfl⟩]
  rw [lkd P a c (hab.trans hbc) cHw
    a b hab b5V ⟨le_rfl, (hab.trans hbc).le⟩ ⟨hab.le, hbc.le⟩]
  rw [P.jAd]
  simp only [az4.transport, Diffeomorph.symm_apply_apply]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology unitInterval
universe u
namespace PoincareMT
variable {M N : Type u}
  [Qb M] [Qd lQ M] [Qe (𝓡 3) ∞ M]
  [Qb N] [Qd lQ N] [Qe (𝓡 3) ∞ N]
theorem u2I
    {a b : yW (M := M)} (h : a.extension = b.extension) : a = b := by
  cases a with | mk f ext hf hreg hcont ht =>
    cases b with | mk g ext' hg a2v hcont' ht' =>
      dsimp only at h
      cases h
      have hfg : f = g := funext (fun z => (hf z).symm.trans (hg z))
      cases hfg
      rfl
theorem u2J {f : C(M, N)}
    (L K : bto f) : L.map = K.map := by
  ext gamma
  apply u2I
  exact funext (fun z => (L.dQ0 gamma z).trans
    (K.dQ0 gamma z).symm)
theorem u2K {q : aGf} {x : M}
    (C : dQX q x)
    {alpha beta : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)}
    {F : C(abk, yW (M := M))}
    (ha : bLY q x alpha F) (hb : bLY q x beta F) :
    alpha = beta := by
  obtain ⟨Gamma, ahj, fNf, hF⟩ := ha
  obtain ⟨Delta, aOs, icL, hG⟩ := hb
  have h := (C.icK Gamma Delta ahj aOs).mp (hF.symm.trans hG)
  rw [fNf, icL] at h
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
theorem oM6
    (S : aPQ.{u}) (B : aGH.{u})
    {x : M} {y : N} {f : C(M, N)} (hsmooth : Qj (𝓡 3) (𝓡 3) ∞ f)
    (CM : dQX S.quotient x)
    (CN : dQX S.quotient y)
    {alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)}
    {beta gamma : HomotopyGroup.Pi 2 (yW (M := N)) (aky y)}
    (aam : bIH B x y f alpha beta)
    (kN : bIH B x y f alpha gamma) : beta = gamma := by
  obtain ⟨L, p, lp, heq⟩ := aam
  obtain ⟨K, q, lq, heq'⟩ := kN
  obtain ⟨Gamma, ahj, alR⟩ := CM.gw5 alpha
  have hrep : bLY S.quotient x alpha (boF Gamma) :=
    ⟨Gamma, ahj, alR, ContinuousMap.Homotopic.refl _⟩
  have lkf := jAb S B f hsmooth L x y CN alpha
    lp.loop _ hrep
  have jAe := jAb S B f hsmooth K x y CN alpha
    lq.loop _ hrep
  rw [heq] at lkf
  rw [heq'] at jAe
  rw [u2J L K] at lkf
  exact u2K CN lkf jAe
theorem u2L
    (S : aPQ.{u}) (B : aGH.{u})
    (x : M) (y : N) (f : C(M, N)) (hsmooth : Qj (𝓡 3) (𝓡 3) ∞ f)
    (p : Path (f x) y)
    (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)) :
    ∃ beta, bIH B x y f alpha beta := by
  obtain ⟨L⟩ := S.postcomposition f hsmooth
  exact ⟨_, L, p, gw7 p, rfl⟩
theorem oM4
    (S : aPQ.{u}) (B : aGH.{u})
    {x : M} {y : N} (e : Diffeomorph (𝓡 3) (𝓡 3) M N ∞)
    (CM : dQX S.quotient x)
    {alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)}
    {beta : HomotopyGroup.Pi 2 (yW (M := N)) (aky y)}
    (h : bIH B x y (e.toHomeomorph : C(M, N)) alpha beta) :
    bIH B y x (e.symm.toHomeomorph : C(N, M)) beta alpha := by
  obtain ⟨L, p, lp, heq⟩ := h
  let q : Path (e.symm y) x :=
    (p.map e.symm.continuous).symm.cast rfl (e.symm_apply_apply x).symm
  obtain ⟨gamma, kN⟩ := u2L S B y x
    (e.symm.toHomeomorph : C(N, M)) e.symm.contMDiff q beta
  have hcomp := jAc B ⟨L, p, lp, heq⟩ kN
  have hid : (e.symm.toHomeomorph : C(N, M)).comp
      (e.toHomeomorph : C(M, N)) = ContinuousMap.id M := by
    ext z
    exact e.symm_apply_apply z
  rw [hid] at hcomp
  have heq' := oM6 S B contMDiff_id CM CM hcomp
    (lkc B x alpha)
  exact heq' ▸ kN
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Generalized.asS
theorem u5j
    (jo : kD.{u}) (n : ℕ)
    (j5 : aaM.{u} n)
    (acC : avd.{u} n) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 2 ∧
      ∀ (X : Type u) [Qb X] (time : X → ℝ)
        (I : mO) (G : wN n X time I)
        (T : ℝ) (x : (G.slices T).Point) (r : ℝ) (K : mO)
        (C : Type u) [Qb C]
        [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
        [T2Space C] [SecondCountableTopology C]
        (_B : byh G T x r K C),
        Qi (closure ((G.slices T).abN.ball x r)) →
        ∀ (E : acB G T x.val) (epsilon : ℝ),
          0 < epsilon → epsilon ≤ oB →
          ∀ (H : alT G T (epsilon * r ^ 2) x.val E)
            (_S : esO G)
            (A : bFL G T (epsilon * r ^ 2) x.val E H)
            (W : Set (G.Horizontal x.val)),
            Qy W → W ⊆ H.carrier →
            (∀ Z, Z ∈ W →
              Real.sqrt (G.e9.q8.inner x.val Z Z) ≤
                1 / (8 * Real.sqrt epsilon)) →
            m7 (G.slices T).abN
              ((G.slices T).abN.ball x r) ≤
              ENNReal.ofReal (epsilon ^ n * r ^ n) →
            bvK A W ≤
              2 * Real.rpow epsilon ((n : ℝ) / 2) := by
  obtain ⟨eg, heg, u5F, apj⟩ :=
    u5G jo n j5 acC
  obtain ⟨en, hen, _, bvc⟩ := oOs (n * n) 0
  refine ⟨min eg en, lt_min heg hen, (min_le_left _ _).trans u5F, ?_⟩
  intro X _ time I G T x r K C _ _ _ _ _ B hcompact E epsilon hepsilon bIr
    H S A W hW hWH cQ hball
  have hr := B.radius_pos
  obtain ⟨hscalar, hfinite, z9⟩ := apj X time I G T x r K C B hcompact
    E epsilon hepsilon (bIr.trans (min_le_left _ _)) H W hWH cQ
  have bFM : ∀ Z ∈ W, ∀ s ∈ Ioo 0 (epsilon * r ^ 2),
      -((n : ℝ) ^ 2 * (r⁻¹) ^ 2) ≤
        afA G.wC (E.gamma Z (Real.sqrt s)) := by
    simpa only [neg_mul] using hscalar
  have afT := u5E S A hW hWH bFM hfinite.ne
  have u5H := z9.trans (mul_le_mul' le_rfl hball)
  have oOt := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
    u5H
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hepsilon.le n) (pow_nonneg hr.le n))]
    at oOt
  have hexp : Real.exp ((4 / 3 : ℝ) * (n : ℝ) ^ 2 * epsilon) ≤ 2 := by
    have h := (bvc epsilon hepsilon (bIr.trans (min_le_right _ _))).1
    simp only [Nat.cast_mul] at h
    apply (Real.exp_le_exp.mpr ?_).trans (h.trans (by norm_num))
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) hepsilon.le]
  have kq : (n : ℝ) ^ 2 * (r⁻¹) ^ 2 * (epsilon * r ^ 2) / 3 =
      (n : ℝ) ^ 2 * epsilon / 3 := by
    field_simp
  have u5I : Real.rpow (r ^ 2) (-(n : ℝ) / 2) * r ^ n = 1 := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r n,
      ← Real.rpow_add hr]
    convert Real.rpow_zero r using 1
    congr 1
    ring
  have u5J : Real.rpow epsilon (-(n : ℝ) / 2) * epsilon ^ n =
      Real.rpow epsilon ((n : ℝ) / 2) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_natCast epsilon n, ← Real.rpow_add hepsilon]
    congr 1
    ring
  have aoK : Real.rpow (epsilon * r ^ 2) (-(n : ℝ) / 2) *
      (epsilon ^ n * r ^ n) = Real.rpow epsilon ((n : ℝ) / 2) := by
    rw [show Real.rpow (epsilon * r ^ 2) (-(n : ℝ) / 2) =
      Real.rpow epsilon (-(n : ℝ) / 2) * Real.rpow (r ^ 2) (-(n : ℝ) / 2) from
        Real.mul_rpow hepsilon.le (sq_nonneg r)]
    calc
      _ = (Real.rpow epsilon (-(n : ℝ) / 2) * epsilon ^ n) *
          (Real.rpow (r ^ 2) (-(n : ℝ) / 2) * r ^ n) := by ring
      _ = _ := by rw [u5I, mul_one, u5J]
  have u5K : Real.exp ((n : ℝ) ^ 2 * epsilon / 3) *
      Real.exp ((n : ℝ) * epsilon) ^ n =
      Real.exp ((4 / 3 : ℝ) * (n : ℝ) ^ 2 * epsilon) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  calc
    bvK A W ≤
        (Real.rpow (epsilon * r ^ 2) (-(n : ℝ) / 2) *
          Real.exp ((n : ℝ) ^ 2 * (r⁻¹) ^ 2 * (epsilon * r ^ 2) / 3)) *
          (Real.exp ((n : ℝ) * epsilon) ^ n * (epsilon ^ n * r ^ n)) :=
      afT.trans (mul_le_mul_of_nonneg_left oOt
        (mul_nonneg (Real.rpow_nonneg H.ai5.le _) (Real.exp_pos _).le))
    _ = Real.exp ((4 / 3 : ℝ) * (n : ℝ) ^ 2 * epsilon) *
        Real.rpow epsilon ((n : ℝ) / 2) := by
      rw [kq]
      calc
        _ = (Real.exp ((n : ℝ) ^ 2 * epsilon / 3) *
            Real.exp ((n : ℝ) * epsilon) ^ n) *
            (Real.rpow (epsilon * r ^ 2) (-(n : ℝ) / 2) *
              (epsilon ^ n * r ^ n)) := by ring
        _ = _ := by rw [u5K, aoK]
    _ ≤ 2 * Real.rpow epsilon ((n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hepsilon.le _)
end PoincareMT.Generalized.asS
end
section
noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.bY
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type u} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
private lemma lHh (w : Qa ℝ (Fin n)) (R : ℝ) :
    IsOpen {s : ℝ | s • w ∈ Metric.ball 0 R} :=
  Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
private lemma lHi {w : Qa ℝ (Fin n)} {R : ℝ}
    (hw : w ∈ Metric.ball 0 R) :
    Icc (0 : ℝ) 1 ⊆ {s : ℝ | s • w ∈ Metric.ball 0 R} := by
  intro s hs
  rw [mem_ofPred_eq, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg w) hs.2).trans_lt
    (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
private lemma woI
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    {w : Qa ℝ (Fin n)} (hw : w ∈ Metric.ball 0 R) (hw0 : w ≠ 0)
    (ow : (F.metric t).og (fun s : ℝ => e (s • w))
      {s : ℝ | s • w ∈ Metric.ball 0 R})
    (oM : ∀ s ∈ Icc (0 : ℝ) 1,
      (F.metric t).cV (e (s • w))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => e (u • w)) s 1) = ‖w‖) :
    Qs (fun s => ∫ u in (0 : ℝ)..1,
      (F.metric s).cV (e (u • w))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun a : ℝ => e (a • w)) u 1))
      (-(∫ u in (0 : ℝ)..1, (F.connection t).e4 (e (u • w))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun a : ℝ => e (a • w)) u 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun a : ℝ => e (a • w)) u 1) / ‖w‖)) t := by
  have h := F.lHc zero_le_one (lHh w R)
    (lHi hw)
    (fun s hs => (Conjugate.Realization.aVh
      ow hs).contMDiffWithinAt) ht (by
      intro s hs hzero
      have h := oM s hs
      rw [hzero, RiemannianMetric.cV, map_zero, Real.sqrt_zero] at h
      exact hw0 (norm_eq_zero.mp h.symm))
  apply h.congr_deriv
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  dsimp only
  rw [oM s hs]
  exact neg_div _ _
theorem pii
    {m : ℕ} {N : Type u} [Qb N] [T3Space N]
    [Qd (Qa ℝ (Fin (m + 1))) N]
    [Qe (𝓡 (m + 1)) ∞ N]
    (g : RiemannianMetric (m + 1) N) (D : aO g)
    (hm : 0 < m) (hc : mC g)
    (m5 : ∀ y : N, ∀ z : Qc (𝓡 (m + 1)) y, 0 ≤ D.e4 y z z)
    (p x : N) {r : ℝ} (hx : x ∈ g.ball p r) (hpx : p ≠ x)
    (hfinite : g.edist p x ≠ ⊤) :
    ∃ (R : ℝ) (e : Qa ℝ (Fin (m + 1)) → N)
      (w v : Qa ℝ (Fin (m + 1)))
      (B : Qm (Qa ℝ (Fin (m + 1))) N),
      (∀ z ∈ Metric.ball 0 R, g.og (fun s : ℝ => e (s • z))
        {s : ℝ | s • z ∈ Metric.ball 0 R}) ∧
      (∀ z ∈ Metric.ball 0 R, ∀ s ∈ Icc (0 : ℝ) 1,
        g.cV (e (s • z))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun u : ℝ => e (u • z)) s 1) = ‖z‖) ∧
      w ∈ Metric.ball 0 R ∧ w ≠ 0 ∧ e w = p ∧
      v ∈ B.source ∧ B.source ⊆ Metric.ball 0 R ∧ EqOn e B B.source ∧ e v = x ∧
      (∀ y ∈ B.target, B.symm y ≠ 0) ∧
      Qg (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (fun y => ‖B.symm y‖) B.target ∧
      ‖w‖ + ‖v‖ = (g.edist p x).toReal ∧
      (∀ z ∈ ({w, v} : Set (Qa ℝ (Fin (m + 1)))),
        g.edist (e 0) (e z) = ENNReal.ofReal ‖z‖ ∧
        ∀ s ∈ Icc (0 : ℝ) 1, e (s • z) ∈ g.ball p r) ∧
      g.inner x (D.gradient (fun y => ‖B.symm y‖) x)
        (D.gradient (fun y => ‖B.symm y‖) x) = 1 ∧
      D.laplacian (fun y => ‖B.symm y‖) x ≤ 2 * (m : ℝ) / (g.edist p x).toReal := by
  have akF : 0 < (g.edist p x).toReal := by
    let : Bundle.RiemannianBundle (Qc (𝓡 (m + 1)) : N → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : Qv N := EMetricSpace.ofRiemannianMetric (𝓡 (m + 1)) N
    exact ENNReal.toReal_pos (edist_pos.mpr hpx).ne' hfinite
  let R := (g.edist p x).toReal + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
    g.wos hc hfinite
  obtain ⟨L, e, hL, he, he0, hed, hrad⟩ :=
    g.fGW hc (γ (1 / 4)) hR
  have ow := fun z hz => (hrad z hz).1
  have oM := fun z hz s hs => ((hrad z hz).2 s hs).1
  obtain ⟨v, hv, hnorm, hxv, hsplit, hmatch⟩ := g.oab
    hε hγ hγ0 hγ1 hmin (by dsimp [R]; linarith) L e hL he0 hed ow
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; positivity)
  have epb := he.contMDiffAt (Metric.isOpen_ball.mem_nhds
    (show (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ Metric.ball 0 R by simpa using hR))
  have d7 := g.bZM (γ (1 / 4)) epb he0 hed hL
  have oC := RiemannianMetric.gqi
    (epb.mdifferentiableAt (by simp)) he0 hed
  let w := (-1 / 3 : ℝ) • v
  have hw : w ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖w‖ = (1 / 3 : ℝ) * ‖v‖ := by dsimp [w]; rw [norm_smul]; norm_num
      _ ≤ ‖v‖ := by nlinarith [norm_nonneg v]
      _ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hw0 : w ≠ 0 := smul_ne_zero (by norm_num) hv0
  have wL : e w = p := by
    have h := (hmatch (-1 / 3) (by norm_num)).self_of_nhds
    norm_num only [show (3 / 4 : ℝ) * (-1 / 3) + 1 / 4 = 0 by ring] at h
    simpa only [w, neg_div] using h.trans hγ0
  have fGX : g.edist (e ((-1 / 3 : ℝ) • v)) (e v) =
      ENNReal.ofReal ((4 / 3 : ℝ) * ‖v‖) := by
    rw [show e ((-1 / 3 : ℝ) • v) = p from wL, hxv, hnorm,
      show (4 / 3 : ℝ) * ((3 / 4) * (g.edist p x).toReal) = (g.edist p x).toReal by ring,
      ENNReal.ofReal_toReal hfinite]
  have j6 := g.oac
    D he oC ow oM hv hv0 fGX
  have gqj : g.edist (γ (1 / 4)) (e v) = ENNReal.ofReal ‖v‖ := by
    have h := hmin (1 / 4) (by norm_num) 1 (by norm_num)
    rw [hγ1] at h
    rw [hxv, h, hnorm, show |(1 / 4 : ℝ) - 1| = 3 / 4 by norm_num,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 4),
      ENNReal.ofReal_toReal hfinite]
  have woJ : g.edist p (γ (1 / 4)) ≠ ⊤ := by
    rw [← hγ0, hmin 0 (by norm_num) (1 / 4) (by norm_num)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite
  have hi := g.kT9 D he he0 oC
    ow oM hv hv0 gqj j6
  obtain ⟨B, hvB, hBU, heB, hB, hBi, hzero, bHU⟩ :=
    RiemannianMetric.jnp Metric.isOpen_ball he hv hv0 j6
  have afr := g.djP D he d7 ow
  have oR : g.inner x (D.gradient (fun y => ‖B.symm y‖) x)
      (D.gradient (fun y => ‖B.symm y‖) x) = 1 := by
    rw [← hxv]
    exact g.jgk D B heB hB hBi hvB hv0 (afr v hv)
  let θ := ‖v‖⁻¹ • v
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hθ : ‖θ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have woK (s : ℝ) (hs : 0 ≤ s) : ‖s • θ‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg hs, hθ, mul_one]
  have hRv : ‖v‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hsub : ∀ s ∈ Icc 0 ‖v‖, s • θ ∈ Metric.ball 0 R := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right, woK s hs.1]
    exact hs.2.trans_lt hRv
  have hi' : ∀ s ∈ Icc 0 ‖v‖,
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (s • θ)).IsInvertible := by
    intro s hs
    have hst : s / ‖v‖ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hn.le, (div_le_one hn).mpr hs.2⟩
    rw [show s • θ = (s / ‖v‖) • v by simp only [θ, smul_smul, div_eq_mul_inv]]
    exact hi (s / ‖v‖) hst
  obtain ⟨b, hnb, dyT, hbi⟩ := RiemannianMetric.oae
    Metric.isOpen_ball he θ hn.le hsub hi'
  have htθ : ‖v‖ • θ = v := by
    dsimp only [θ]
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have kUb : ∀ᶠ y in 𝓝 (‖v‖ • θ), ∀ z,
      g.inner (e y) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e y y)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e y z) = inner ℝ y z := by
    rw [htθ]
    filter_upwards [Metric.isOpen_ball.mem_nhds hv] with y hy
    exact afr y hy
  have ab7 := g.oaf D hm Metric.isOpen_ball
    (by simpa using hn.trans hRv) he ow d7 θ hθ (hn.trans hnb)
    ⟨hn, hnb⟩ (k := 0) le_rfl dyT (fun s hs => (hbi s hs).injective)
    (fun s _ z => by simpa using m5 (e (s • θ)) z) B heB hB hBi
    (by simpa only [htθ] using hvB) kUb
  rw [htθ, hxv] at ab7
  have pim : ‖w‖ = (g.edist p (γ (1 / 4))).toReal := by
    dsimp only [w]
    rw [norm_smul]
    norm_num only [Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have g73 : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ g.ball p r := by
    intro s hs
    change g.edist p (γ s) < ENNReal.ofReal r
    rw [← hγ0, hmin 0 (by norm_num) s hs, zero_sub, abs_neg, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (zero_le : (0 : ℝ≥0∞) ≤ g.edist p x)
      (by simpa only [ENNReal.ofReal_le_one] using hs.2)).trans_lt hx
  refine ⟨R, e, w, v, B, ow, oM, hw, hw0, wL, hvB, hBU, heB, hxv,
    hzero, bHU, by rw [pim]; exact hsplit, ?_, oR, ?_⟩
  · intro z hz
    rcases hz with hz | hz
    · subst z
      refine ⟨?_, ?_⟩
      · rw [he0, wL, pim]
        have hcomm : g.edist p (γ (1 / 4)) = g.edist (γ (1 / 4)) p := by
          let : Bundle.RiemannianBundle (Qc (𝓡 (m + 1)) : N → Type _) :=
            ⟨g.toRiemannianMetric⟩
          exact Manifold.riemannianEDist_comm
        rw [hcomm]
        have pio := woJ
        rw [hcomm] at pio
        exact (ENNReal.ofReal_toReal pio).symm
      · intro s hs
        have h := (hmatch (-s / 3) ⟨by linarith [hs.2], by linarith [hs.1]⟩).self_of_nhds
        dsimp only at h
        rw [show s • w = (-s / 3) • v by dsimp [w]; rw [smul_smul]; congr 1; ring, h]
        exact g73 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · have hz' : z = v := mem_singleton_iff.mp hz
      subst z
      refine ⟨by rw [he0]; exact gqj, ?_⟩
      intro s hs
      have h := (hmatch s ⟨by linarith [hs.1], hs.2⟩).self_of_nhds
      dsimp only at h
      rw [h]
      exact g73 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · have kF : (g.edist p x).toReal / 2 ≤ ‖v‖ := by rw [hnorm]; linarith
    simpa using ab7.trans
      (RiemannianMetric.oad (k := 0) (Nat.cast_nonneg m) akF kF)
theorem pip
    {m : ℕ} {N : Type u} [Qb N] [T3Space N] [Qh N]
    [Qd (Qa ℝ (Fin (m + 1))) N]
    [Qe (𝓡 (m + 1)) ∞ N]
    {J : Set ℝ} (F : bY (m + 1) N J)
    {t r Λ scale : ℝ} (ht : t ∈ interior J) (hm : 0 < m)
    (hcomplete : mC (F.metric t))
    (m5 : ∀ y : N, ∀ v : Qc (𝓡 (m + 1)) y,
      0 ≤ (F.connection t).e4 y v v)
    (hΛ : 0 ≤ Λ) (jg : 0 < scale) (p x : N)
    (hx : x ∈ (F.metric t).ball p r) (hpx : p ≠ x)
    (j4 : ∀ y ∈ (F.metric t).ball p r,
      ∀ v : Qc (𝓡 (m + 1)) y,
      (F.connection t).e4 y v v ≤ Λ * (F.metric t).inner y v v) :
    ∃ (U : Set N) (rho : ℝ → N → ℝ), IsOpen U ∧ x ∈ U ∧
      Qg (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (rho t) U ∧
      rho t x = ((F.metric t).edist p x).toReal ∧
      (∀ s : ℝ, ∀ y ∈ U, ((F.metric s).edist p y).toReal ≤ rho s y) ∧
      (F.metric t).inner x ((F.connection t).gradient (rho t) x)
        ((F.connection t).gradient (rho t) x) = 1 ∧
      (F.connection t).laplacian (rho t) x ≤
        2 * (m : ℝ) / ((F.metric t).edist p x).toReal ∧
      DifferentiableAt ℝ (fun s => rho s x) t ∧
      -(4 * ((m + 1 : ℕ) : ℝ) * scale + 8 * Λ / scale) ≤
        deriv (fun s => rho s x) t := by
  obtain ⟨R, e, w, v, B, ow, oM, hw, hw0, hwp, hvB, hBU, heB, hvx,
    hzero, bHU, hsum, aDQ, oR, ab7⟩ :=
    pii (F.metric t) (F.connection t) hm hcomplete m5
      p x hx hpx ((F.metric t).edist_ne_top p x)
  have hxB : x ∈ B.target := by rw [← hvx, heB hvB]; exact B.map_source hvB
  have eSI : B.symm x = v := by rw [← hvx, heB hvB, B.left_inv hvB]
  have hv0 : v ≠ 0 := by simpa only [eSI] using hzero x hxB
  have hv : v ∈ Metric.ball 0 R := hBU hvB
  let len : ℝ → Qa ℝ (Fin (m + 1)) → ℝ := fun s z =>
    ∫ u in (0 : ℝ)..1, (F.metric s).cV (e (u • z))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun a : ℝ => e (a • z)) u 1)
  let rho : ℝ → N → ℝ := fun s y => len s w + len s (B.symm y)
  have hlen (z : Qa ℝ (Fin (m + 1))) (hz : z ∈ Metric.ball 0 R) :
      len t z = ‖z‖ := by
    calc
      len t z = ∫ _u in (0 : ℝ)..1, ‖z‖ := by
        apply intervalIntegral.integral_congr
        intro u hu
        exact oM z hz u (by simpa only [uIcc_of_le zero_le_one] using hu)
      _ = ‖z‖ := by simp
  have fTx : EqOn (rho t) (fun y => ‖w‖ + ‖B.symm y‖) B.target := by
    intro y hy
    dsimp only [rho]
    rw [hlen w hw, hlen (B.symm y) (hBU (B.map_target hy))]
  have ioJ : rho t =ᶠ[𝓝 x] (fun y => ‖w‖ + ‖B.symm y‖) :=
    fTx.eventuallyEq_of_mem (B.open_target.mem_nhds hxB)
  have htime (z : Qa ℝ (Fin (m + 1))) (hz : z ∈ Metric.ball 0 R)
      (hz0 : z ≠ 0) :
      Qs (fun s => len s z)
        (-(∫ u in (0 : ℝ)..1, (F.connection t).e4 (e (u • z))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun a : ℝ => e (a • z)) u 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun a : ℝ => e (a • z)) u 1) / ‖z‖)) t :=
    woI F ht hz hz0 (ow z hz) (oM z hz)
  have ioK (z : Qa ℝ (Fin (m + 1)))
      (hz : z ∈ Metric.ball 0 R) (hz0 : z ≠ 0) (cSD : z ∈ ({w, v} : Set _)) :
      -(2 * ((m + 1 : ℕ) : ℝ) * scale + 4 * Λ / scale) ≤
        deriv (fun s => len s z) t := by
    rw [(htime z hz hz0).deriv]
    apply neg_le_neg
    apply (F.connection t).pib
      (lHh z R) (lHi hz) (ow z hz)
      zero_le_one (norm_pos_iff.mpr hz0) (oM z hz)
      (by simpa only [zero_smul, one_smul, one_mul] using (aDQ z cSD).1) hΛ jg
    intro u hu
    have h := j4 (e (u • z)) ((aDQ z cSD).2 u hu)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun a : ℝ => e (a • z)) u 1)
    have hsq : (F.metric t).inner (e (u • z))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun a : ℝ => e (a • z)) u 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun a : ℝ => e (a • z)) u 1) = ‖z‖ ^ 2 := by
      have hh := congrArg (fun c : ℝ => c ^ 2) (oM z hz u hu)
      dsimp only [RiemannianMetric.cV] at hh
      rw [Real.sq_sqrt] at hh
      · exact hh
      · by_cases hzv : mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun a : ℝ => e (a • z)) u 1 = 0
        · simp [hzv]
        · exact ((F.metric t).pos _ _ hzv).le
    rwa [hsq] at h
  have hrad : Qt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞
      (fun y => ‖B.symm y‖) x := bHU.contMDiffAt (B.open_target.mem_nhds hxB)
  refine ⟨B.target, rho, B.open_target, hxB,
    (contMDiffOn_const.add bHU).congr fTx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fTx hxB]
    dsimp only
    rw [eSI]
    exact hsum
  · intro s y hy
    have hdist (z : Qa ℝ (Fin (m + 1))) (hz : z ∈ Metric.ball 0 R) :
        ((F.metric s).edist (e 0) (e z)).toReal ≤ len s z := by
      have h := (F.metric s).toReal_edist_le_integral_speed zero_le_one
        (lHh z R) (lHi hz)
        (fun u hu => (Conjugate.Realization.aVh (ow z hz) hu).contMDiffWithinAt)
      simpa only [zero_smul, one_smul] using h
    have fO := hdist w hw
    have kJ := hdist (B.symm y) (hBU (B.map_target hy))
    rw [hwp] at fO
    rw [heB (B.map_target hy), B.right_inv hy] at kJ
    have hcomm : (F.metric s).edist (e 0) p = (F.metric s).edist p (e 0) := by
      let : Bundle.RiemannianBundle (Qc (𝓡 (m + 1)) : N → Type _) :=
        ⟨(F.metric s).toRiemannianMetric⟩
      exact Manifold.riemannianEDist_comm
    rw [hcomm] at fO
    exact ((F.metric s).toReal_edist_triangle p (e 0) y).trans (add_le_add fO kJ)
  · have acP : (F.connection t).gradient (rho t) x =
        (F.connection t).gradient (fun y => ‖w‖ + ‖B.symm y‖) x := by
      unfold aO.gradient
      rw [Poincare.aMc ioJ]
    rw [acP, (F.connection t).d2Q (hrad.mdifferentiableAt (by simp))]
    exact oR
  · rw [(F.connection t).aUf ioJ,
      (F.connection t).eob hrad]
    exact ab7
  · dsimp only [rho]
    rw [eSI]
    exact (htime w hw hw0).differentiableAt.add (htime v hv hv0).differentiableAt
  · dsimp only [rho]
    rw [eSI, deriv_fun_add (htime w hw hw0).differentiableAt
      (htime v hv hv0).differentiableAt]
    have lHg := ioK w hw hw0 (by simp)
    have d5F := ioK v hv hv0 (by simp)
    have ckE : -(4 * ((m + 1 : ℕ) : ℝ) * scale + 8 * Λ / scale) =
        -(2 * ((m + 1 : ℕ) : ℝ) * scale + 4 * Λ / scale) +
        -(2 * ((m + 1 : ℕ) : ℝ) * scale + 4 * Λ / scale) := by ring
    rw [ckE]
    exact add_le_add lHg d5F
end PoincareMT.bY
end
end
section
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Bundle Topology BigOperators SchwartzMap ENNReal
namespace PoincareMT.ik8
open aw8 byw aUD cgR
  doU bI6 c1I
  fRl lAu
  bFo fJD
  eRw bIl c1L
  fjf dCZ caw
  bOV
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [Qf M] [Qk M]
  {g0 : RiemannianMetric n M} (d : Data g0)
  (L : aXl d.charts)
local notation "E" => EuclideanSpace ℝ (Fin n)
def fjs (a : L.patches) : Set E :=
  (L.chart a).target ∩ (L.chart a).symm ⁻¹'
    interior {x | (aTC d L a).eta x = 1}
theorem vZ9 (a : L.patches) : IsOpen (fjs d L a) :=
  (L.chart a).isOpen_inter_preimage_symm isOpen_interior
theorem v0a (a : L.patches) :
    eRF d L a ⊆ fjs d L a := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(L.chart a).map_source (L.bvT a hx), ?_⟩
  change (L.chart a).symm (L.chart a x) ∈
    interior {x | (aTC d L a).eta x = 1}
  rw [(L.chart a).left_inv (L.bvT a hx)]
  exact mem_interior_iff_mem_nhds.mpr ((aTC d L a).dSH x hx)
theorem v0b :
    ∃ r : ℝ, 0 < r ∧ ∀ a : L.patches,
      cthickening r (eRF d L a) ⊆ fjs d L a := by
  classical
  choose r hr hsub using fun a : L.patches =>
    (jIo d L a).exists_cthickening_subset_open
      (vZ9 d L a) (v0a d L a)
  obtain ⟨s, hs, hsr⟩ := ikR Finset.univ r (fun a _ => hr a)
  exact ⟨s, hs, fun a => (cthickening_mono (hsr a (Finset.mem_univ a)) _).trans (hsub a)⟩
def c1R (a : L.patches) (φ : 𝓢(E, ℝ)) : M → ℝ :=
  fun x => (aTC d L a).eta x * φ (L.chart a x)
theorem lBb (a : L.patches) (φ : 𝓢(E, ℝ)) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (c1R d L a φ) :=
  a6P.ils a.val.1.val
    (aTC d L a).gBF (aTC d L a).b6n
    (φ.smooth (⊤ : ℕ∞)).contDiffOn
theorem v0d (a : L.patches) (φ : 𝓢(E, ℝ))
    (hφ : tsupport φ ⊆ fjs d L a) {x : M} (hx : x ∈ (L.chart a).source) :
    c1R d L a φ x = φ (L.chart a x) := by
  by_cases hz : φ (L.chart a x) = 0
  · simp only [c1R, hz, mul_zero]
  · have lP := hφ (subset_tsupport φ hz)
    have jh := interior_subset lP.2
    rw [(L.chart a).left_inv hx] at jh
    change (aTC d L a).eta x = (1 : ℝ) at jh
    simp only [c1R, jh, one_mul]
theorem v0e (a : L.patches) (φ : 𝓢(E, ℝ))
    (hcompact : HasCompactSupport φ) (hφ : tsupport φ ⊆ fjs d L a) :
    tsupport (c1R d L a φ) ⊆ (L.chart a).symm '' tsupport φ := by
  apply closure_minimal
  · intro x hx
    have er1 : (aTC d L a).eta x ≠ 0 :=
      (mul_ne_zero_iff.mp hx).1
    have hxU := (aTC d L a).b6n (subset_tsupport _ er1)
    exact ⟨L.chart a x, subset_tsupport φ (mul_ne_zero_iff.mp hx).2,
      (L.chart a).left_inv hxU⟩
  · exact (hcompact.image_of_continuousOn
      ((L.chart a).symm.continuousOn.mono (fun x hx => (hφ hx).1))).isClosed
theorem v0f (a : L.patches) (φ : 𝓢(E, ℝ))
    (hcompact : HasCompactSupport φ) (hφ : tsupport φ ⊆ fjs d L a)
    (w : List (Fin d.ai1)) (x : M) :
    aiC (eRD d L a) w (c1R d L a φ) x =
      aiC d.fields w (c1R d L a φ) x := by
  by_cases hx : x ∈ tsupport (c1R d L a φ)
  · obtain ⟨y, hy, rfl⟩ := v0e d L a φ hcompact hφ hx
    have hone : (aTC d L a).eta =ᶠ[𝓝 ((L.chart a).symm y)] 1 :=
      mem_interior_iff_mem_nhds.mp (hφ hy).2
    apply (o6z
      (eRD d L a) d.fields w (c1R d L a φ) ?_).eq_of_nhds
    intro i
    filter_upwards [hone] with z hz
    change (aTC d L a).eta z • d.fields i z = d.fields i z
    rw [hz, Pi.one_apply, one_smul]
  · rw [gBJ (eRD d L a) w
      (isClosed_tsupport _) (fun y hy => image_eq_zero_of_notMem_tsupport hy) hx,
      gBJ d.fields w
        (isClosed_tsupport _) (fun y hy => image_eq_zero_of_notMem_tsupport hy) hx]
def o7L (a : L.patches) : ℝ≥0∞ :=
  (d.charts.fRr a.val.1.val
    (isClosed_tsupport (aTC d L a).eta).isCompact
    (aTC d L a).b6n).choose
theorem lBc (a : L.patches) : o7L d L a ≠ ⊤ :=
  (d.charts.fRr a.val.1.val
    (isClosed_tsupport (aTC d L a).eta).isCompact
    (aTC d L a).b6n).choose_spec.1
theorem jI3 (a : L.patches) :
    d.charts.measure.restrict (tsupport (aTC d L a).eta) ≤
      o7L d L a •
        db4 (L.chart a) (tsupport (aTC d L a).eta) :=
  (d.charts.fRr a.val.1.val
    (isClosed_tsupport (aTC d L a).eta).isCompact
    (aTC d L a).b6n).choose_spec.2
def fRX (a : L.patches) : ahl n →L[ℝ] Lp ℝ 2 d.charts.measure :=
  ilZ (L.chart a) (isClosed_tsupport (aTC d L a).eta).measurableSet
    (aTC d L a).b6n (lBc d L a)
    (jI3 d L a)
theorem v0g (a : L.patches) (φ : 𝓢(E, ℝ))
    (hφ : tsupport φ ⊆ fjs d L a) (w : List (Fin n)) :
    fRX d L a ((a3b w φ).toLp 2 volume) =ᵐ[d.charts.measure]
      aiC (aTC d L a).field w (c1R d L a φ) := by
  apply (jIk (L.chart a)
    (isClosed_tsupport (aTC d L a).eta).measurableSet
    (aTC d L a).b6n (lBc d L a)
    (jI3 d L a) ((a3b w φ).memLp 2 volume)).trans
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ tsupport (aTC d L a).eta
  · rw [indicator_of_mem hx]
    symm
    apply (o6A a.val.1.val
      (aTC d L a).field ((aTC d L a).b6n hx)
      (fun i => (aTC d L a).cSb
        ((aTC d L a).cSc x hx) i) w φ ?_).eq_of_nhds
    filter_upwards [(L.chart a).open_source.mem_nhds
      ((aTC d L a).b6n hx)] with y hy
    exact v0d d L a φ hφ hy
  · rw [indicator_of_notMem hx]
    exact (gBJ (aTC d L a).field w
      (isClosed_tsupport (aTC d L a).eta)
      (fun y hy => by
        simp only [c1R, image_eq_zero_of_notMem_tsupport hy, zero_mul]) hx).symm
def gB8 (a : L.patches) (k : ℕ) :
    (aTB (Fin n) k → ahl n) →L[ℝ]
      (aTB (Fin n) k → Lp ℝ 2 d.charts.measure) :=
  ContinuousLinearMap.pi (fun w => (fRX d L a).comp
    (ContinuousLinearMap.proj w))
def fRY (a : L.patches) (k : ℕ) :
    (aTB (Fin n) k → ahl n) →L[ℝ]
      (aTB (Fin d.ai1) k → Lp ℝ 2 d.charts.measure) :=
  ContinuousLinearMap.pi (fun w =>
    (bPM d.charts.measure (dC2 d L a (List.ofFn w.2))
      (fun t ht => (fje d L a (List.ofFn w.2) t ht).trans
        (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt))).comp
      (gB8 d L a k))
theorem v0h (a : L.patches) (k : ℕ) (φ : 𝓢(E, ℝ))
    (hcompact : HasCompactSupport φ) (hφ : tsupport φ ⊆ fjs d L a)
    (w : List (Fin d.ai1)) (hw : w.length ≤ k) :
    fRY d L a k (dSI k φ) (aui w hw) =ᵐ[d.charts.measure]
      aiC d.fields w (c1R d L a φ) := by
  change bPM d.charts.measure (dC2 d L a (List.ofFn (aui w hw).2)) _
    (gB8 d L a k (dSI k φ)) =ᵐ[_] _
  simp only [cgT]
  have nQ : ∀ v (hv : v.length ≤ k),
      gB8 d L a k (dSI k φ) (aui v hv) =ᵐ[d.charts.measure]
        aiC (aTC d L a).field v (c1R d L a φ) := by
    intro v hv
    simpa only [gB8, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      dSI, cgT] using v0g d L a φ hφ v
  apply (fi4 (aTC d L a).field d.charts.measure
    (dC2 d L a w) _ (gB8 d L a k (dSI k φ))
    (c1R d L a φ) nQ).trans
  apply Eventually.of_forall
  intro x
  rw [o6y d L a w (lBb d L a φ),
    v0f d L a φ hcompact hφ]
theorem v0i (a : L.patches) (q : Lp ℝ 2 d.charts.measure) :
    fRX d L a (L.aVO a q) =
      bI6.bs1 d.charts.measure
        (L.weight a) (L.b1L a) q := by
  classical
  let K : Set M := tsupport (aTC d L a).eta
  have hK : Qy K := (isClosed_tsupport _).measurableSet
  have hKs : K ⊆ (L.chart a).source := (aTC d L a).b6n
  have hac : (d.charts.measure.restrict K).map (cuu (L.chart a)) ≪ volume :=
    Measure.absolutelyContinuous_of_le_smul
      (jI4 (L.chart a) hK hKs (jI3 d L a))
  have hp := ae_eq_comp' (dSP (L.chart a)).aemeasurable
    (L.jIp a q) hac
  have hlocal : (fun x => (L.aVO a q) (L.chart a x)) =ᵐ[d.charts.measure.restrict K]
      fun x => L.weight a x * q x := by
    filter_upwards [hp, ae_restrict_mem hK] with x hx hxK
    have hxU := hKs hxK
    simp only [Function.comp_apply, fRZ (L.chart a) hxU] at hx
    rw [L.lBd a q,
      cI1 a.val.1.val _ ((L.chart a).map_source hxU)] at hx
    change (L.aVO a q) (L.chart a x) =
      L.weight a ((L.chart a).symm (L.chart a x)) * q ((L.chart a).symm (L.chart a x)) at hx
    rw [(L.chart a).left_inv hxU] at hx
    exact hx
  have hext : fRX d L a (L.aVO a q) =ᵐ[d.charts.measure]
      K.indicator (fun x => (L.aVO a q) (L.chart a x)) :=
    v0j (L.chart a) hK hKs (lBc d L a)
      (jI3 d L a) (L.aVO a q)
  have hrec := hext.trans ((ae_eq_restrict_iff_indicator_ae_eq hK).mp hlocal)
  apply Lp.ext
  filter_upwards [hrec, bI6.d9M d.charts.measure
    (L.weight a) (L.b1L a) q] with x hx hq
  rw [hq]
  by_cases hxK : x ∈ K
  · simpa only [indicator_of_mem hxK] using hx
  · have hxw : x ∉ tsupport (L.weight a) :=
      fun h => hxK ((aTC d L a).cSe h)
    simpa only [indicator_of_notMem hxK, image_eq_zero_of_notMem_tsupport hxw, zero_mul] using hx
theorem v0k (q : Lp ℝ 2 d.charts.measure) :
    (∑ a : L.patches, fRX d L a (L.aVO a q)) = q := by
  simp_rw [v0i]
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun a : L.patches => bI6.bs1 d.charts.measure
        (L.weight a) (L.b1L a) q),
    ae_all_iff.mpr (fun a : L.patches =>
      bI6.d9M d.charts.measure
        (L.weight a) (L.b1L a) q)] with x hsum bFe
  rw [hsum]
  simp only [bFe]
  rw [← Finset.sum_mul, L.weight_sum, one_mul]
theorem v0l (a : L.patches) (k : ℕ)
    (Q : aTB (Fin n) k → ahl n) :
    fRY d L a k Q (aui [] (by simp)) =
      fRX d L a (Q (aui [] (by simp))) := by
  simp only [fRY, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    cgT, dC2, fRA, bPM,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, add_zero,
    ContinuousLinearMap.proj_apply, gB8]
  apply Lp.ext
  filter_upwards [bI6.d9M (n := n) d.charts.measure
    (fun _ : M => (1 : ℝ)) contMDiff_const
    (fRX d L a (Q (aui [] (by simp))))] with x hx
  simpa only [one_mul] using hx
include L in
theorem v0m (k : ℕ)
    (z : amv.State d.awV) :
    ∃ f : ℕ → d.agP → M → ℝ,
      (∀ j ab, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j ab)) ∧
      ∃ P : ℕ → bPL d k, ∃ Q : bPL d k,
        Tendsto P atTop (𝓝 Q) ∧
        (∀ j ab w (hw : w.length ≤ k),
          P j ab (aui w hw) =ᵐ[d.charts.measure] aiC d.fields w (f j ab)) ∧
        ∀ ab, Q ab (aui [] (by simp)) =
          d.aTD ab (d.baR k z : d.Value) := by
  classical
  obtain ⟨r, hr, lP⟩ := v0b d L
  choose q hq0 hq using fun (a : L.patches) (ab : d.agP) =>
    jIq d k L a ab z
  have v0o (a : L.patches) (ab : d.agP) :
      ∀ᵐ x ∂volume, x ∉ eRF d L a → q a ab [] x = 0 := by
    rw [hq0]
    exact lAB d L a ab k z
  choose S hsupport hS using fun (a : L.patches) (ab : d.agP) =>
    ilq (q a ab) k
      (jIo d L a) (v0o a ab)
      (fun w hw i φ => by
        simpa only [bLz, SchwartzMap.lineDerivOp_apply_eq_fderiv]
          using hq a ab w hw i φ) hr
  let f : ℕ → d.agP → M → ℝ :=
    fun j ab x => ∑ a : L.patches, c1R d L a (S a ab j) x
  let P : ℕ → bPL d k := fun j ab =>
    ∑ a : L.patches, fRY d L a k (dSI k (S a ab j))
  let Q : bPL d k := fun ab =>
    ∑ a : L.patches, fRY d L a k (fun w => q a ab (List.ofFn w.2))
  have hf (j : ℕ) (ab : d.agP) : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j ab) :=
    contMDiff_finsetSum (fun a _ => lBb d L a (S a ab j))
  refine ⟨f, hf, P, Q, ?_, ?_, ?_⟩
  · apply tendsto_pi_nhds.mpr
    intro ab
    apply tendsto_finset_sum
    intro a _
    apply ((fRY d L a k).continuous.tendsto _).comp
    apply tendsto_pi_nhds.mpr
    intro w
    exact hS a ab (List.ofFn w.2)
      (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt)
  · intro j ab w hw
    have hterm (a : L.patches) := v0h d L a k (S a ab j)
      (hsupport a ab j).1 ((hsupport a ab j).2.trans (lP a)) w hw
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun a : L.patches => fRY d L a k
          (dSI k (S a ab j)) (aui w hw)),
      ae_all_iff.mpr hterm] with x hsum bFe
    simp only [P, Finset.sum_apply]
    rw [hsum]
    simp only [bFe]
    exact (dCZ.fi3 Finset.univ d.fields w
      (fun a => c1R d L a (S a ab j))
      (fun a _ => lBb d L a (S a ab j)) x).symm
  · intro ab
    simp only [Q, Finset.sum_apply]
    simp only [v0l, cgT, hq0]
    exact v0k d L _
def cSi (f : d.agP → M → ℝ)
    (hf : ∀ ab, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f ab)) : alv (n := n) (M := M) :=
  fi0 g0 d.fields (fun x => WithLp.toLp 2 (fun ab => f ab x)) hf
def eRT (f : d.agP → M → ℝ)
    (hf : ∀ ab, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f ab)) : alv (n := n) (M := M) :=
  (1 / 2 : ℝ) • (cSi d f hf + d.dce (cSi d f hf))
theorem o7M (f : d.agP → M → ℝ)
    (hf : ∀ ab, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f ab))
    (x : M) (v w : Qc (𝓡 n) x) :
    eRT d f hf x v w = eRT d f hf x w v := by
  change (1 / 2 : ℝ) * (cSi d f hf x v w +
      d.dce (cSi d f hf) x v w) =
    (1 / 2 : ℝ) * (cSi d f hf x w v +
      d.dce (cSi d f hf) x w v)
  rw [d.gB9, d.gB9, add_comm]
def fR1 (a b : d.agP) (x : M) : ℝ :=
  (1 / 2 : ℝ) * (cus g0 d.fields x a b +
    cus g0 d.fields x (a.2, a.1) b)
theorem jI5 (a b : d.agP) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fR1 d a b) :=
  contMDiff_const.mul ((fRG d.fields g0 a b).add
    (fRG d.fields g0 (a.2, a.1) b))
theorem o7N (f : d.agP → M → ℝ)
    (hf : ∀ ab, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f ab)) (a : d.agP) (x : M) :
    aps d.fields (cSi d f hf) a x =
      ∑ b : d.agP, cus g0 d.fields x a b * f b x := by
  change probes d.fields (cSi d f hf) x a = _
  rw [cSi, jI6, lBe]
  exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)
theorem v0p (f : d.agP → M → ℝ)
    (hf : ∀ ab, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f ab)) (a : d.agP) (x : M) :
    aps d.fields (eRT d f hf) a x =
      ∑ b : d.agP, fR1 d a b x * f b x := by
  change (1 / 2 : ℝ) * (aps d.fields (cSi d f hf) a x +
    d.dce (cSi d f hf) x (d.fields a.1 x) (d.fields a.2 x)) = _
  rw [d.gB9]
  change (1 / 2 : ℝ) * (aps d.fields (cSi d f hf) a x +
    aps d.fields (cSi d f hf) (a.2, a.1) x) = _
  rw [o7N, o7N,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [fR1]
  ring
def gCa (i j : Fin d.ai1) (_ : M) : ℝ := if i = j then 1 else 0
theorem lBf (i j : Fin d.ai1) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (gCa d i j) := contMDiff_const
theorem v0q (i : Fin d.ai1) (x : M) :
    d.fields i x = ∑ j, gCa d i j x • d.fields j x := by
  simp [gCa]
def fR2 (a b : d.agP) (w : List (Fin d.ai1)) :
    List (baP (n := n) (M := M) (iota := Fin d.ai1)) :=
  d9D d.fields (gCa d) (lBf d)
    (fR1 d a b) (jI5 d a b) w
theorem lBg (a b : d.agP) (w : List (Fin d.ai1)) :
    ∀ t ∈ fR2 d a b w, t.word.length ≤ w.length :=
  ik9 d.fields (gCa d) (lBf d)
    (fR1 d a b) (jI5 d a b) w
theorem v0r (f : d.agP → M → ℝ)
    (hf : ∀ ab, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f ab))
    (a : d.agP) (w : List (Fin d.ai1)) (x : M) :
    (∑ b : d.agP, aUE d.fields (fR2 d a b w) (f b) x) =
      aiC d.fields w (aps d.fields (eRT d f hf) a) x := by
  have hterm (b : d.agP) := jH2 d.fields
    (gCa d) (lBf d) d.fields
    (v0q d) (fR1 d a b)
    (jI5 d a b) w (hf b) x
  simp only [fR2, hterm]
  rw [← fi3 Finset.univ d.fields w
    (fun b y => fR1 d a b y * f b y)
    (fun b _ => (jI5 d a b).mul (hf b)) x]
  exact congrArg (fun g : M → ℝ => aiC d.fields w g x)
    (funext (fun y => (v0p d f hf a y).symm))
def il0 (k : ℕ) : bPL d k →L[ℝ] bPL d k :=
  ContinuousLinearMap.pi (fun a => ContinuousLinearMap.pi (fun w =>
    ∑ b : d.agP,
      (bPM d.charts.measure (fR2 d a b (List.ofFn w.2))
        (fun t ht => (lBg d a b (List.ofFn w.2) t ht).trans
          (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt))).comp
        (ContinuousLinearMap.proj b)))
theorem v0s (k : ℕ) (P : bPL d k)
    (f : d.agP → M → ℝ)
    (hf : ∀ ab, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f ab))
    (hP : ∀ b w (hw : w.length ≤ k),
      P b (aui w hw) =ᵐ[d.charts.measure] aiC d.fields w (f b))
    (a : d.agP) (w : List (Fin d.ai1)) (hw : w.length ≤ k) :
    il0 d k P a (aui w hw) =ᵐ[d.charts.measure]
      aiC d.fields w (aps d.fields (eRT d f hf) a) := by
  let H (b : d.agP) : Lp ℝ 2 d.charts.measure :=
    bPM d.charts.measure (fR2 d a b w)
      (fun t ht => (lBg d a b w t ht).trans hw) (P b)
  have hH (b : d.agP) : H b =ᵐ[d.charts.measure]
      aUE d.fields (fR2 d a b w) (f b) :=
    fi4 d.fields d.charts.measure (fR2 d a b w)
      (fun t ht => (lBg d a b w t ht).trans hw) (P b) (f b) (hP b)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ H, ae_all_iff.mpr hH]
    with x hsum bFe
  simp only [il0, ContinuousLinearMap.pi_apply, cgT,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  change (∑ b : d.agP, H b) x = _
  rw [hsum]
  simp only [bFe]
  exact v0r d f hf a w x
def dSQ (k : ℕ) : bPL d k →L[ℝ]
    Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure :=
  ∑ b : d.agP, (d6x d.charts.measure b).comp
    ((ContinuousLinearMap.proj (aui ([] : List (Fin d.ai1)) (by simp)) :
        (aTB (Fin d.ai1) k → Lp ℝ 2 d.charts.measure) →L[ℝ]
          Lp ℝ 2 d.charts.measure).comp (ContinuousLinearMap.proj b))
theorem v0t (k : ℕ) (Q : bPL d k) (v : d.Value)
    (hQ : ∀ b, Q b (aui [] (by simp)) = d.aTD b v) :
    dSQ d k Q = (v : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure) := by
  simp only [dSQ, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, hQ]
  exact k8O (ι := d.agP) d.charts.measure
    (v : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure)
theorem v0u (k : ℕ) (P : bPL d k) (f : d.agP → M → ℝ)
    (hP : ∀ b, P b (aui [] (by simp)) =ᵐ[d.charts.measure] f b) :
    dSQ d k P =ᵐ[d.charts.measure] fun x => WithLp.toLp 2 (fun b => f b x) := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun b : d.agP => d6x d.charts.measure b (P b (aui [] (by simp)))),
    ae_all_iff.mpr (fun b : d.agP => lBh d.charts.measure b
      (P b (aui [] (by simp)))), ae_all_iff.mpr hP] with x hsum bVI jU
  simp only [dSQ, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  change (∑ b : d.agP, d6x d.charts.measure b (P b (aui [] (by simp)))) x = _
  rw [hsum]
  simp only [bVI, jU]
  exact lBi (WithLp.toLp 2 (fun b => f b x))
def jI7 (k : ℕ) : bPL d k →L[ℝ] d.cI3 :=
  (d.dSR.codRestrict d.bC4 d.il1).comp
    ((bIf d).comp (dSQ d k))
theorem v0v (k : ℕ) (Q : bPL d k)
    (v : d.cI3)
    (hQ : ∀ b, Q b (aui [] (by simp)) = d.aTD b (v : d.Value)) :
    jI7 d k Q = v := by
  have r8 : bIf d (dSQ d k Q) = (v : d.Value) := by
    rw [v0t d k Q (v : d.Value) hQ]
    exact o7O d (v : d.Value)
  apply Subtype.ext
  change d.dSR (bIf d (dSQ d k Q)) = (v : d.Value)
  rw [r8]
  exact d.lBj v.property
theorem v0w (k : ℕ) (P : bPL d k)
    (f : d.agP → M → ℝ)
    (hf : ∀ ab, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f ab))
    (hP : ∀ b, P b (aui [] (by simp)) =ᵐ[d.charts.measure] f b) :
    jI7 d k P =
      d.aZS (eRT d f hf) (o7M d f hf) := by
  have r8 : bIf d (dSQ d k P) =
      a9c d.fields d.charts.measure (cSi d f hf) := by
    apply v0x d (dSQ d k P)
      (a9c d.fields d.charts.measure (cSi d f hf))
    apply Lp.ext
    filter_upwards [il2 g0 d.fields d.bXm d.charts.measure (dSQ d k P),
      v0u d k P f hP,
      dSS d.fields d.charts.measure (cSi d f hf)] with x hp z8 ht
    change euW g0 d.fields d.bXm d.charts.measure (dSQ d k P) x =
      bjl d.fields d.charts.measure (cSi d f hf) x
    rw [hp, z8, ht]
    exact (jI6 g0 d.fields (fun y => WithLp.toLp 2 (fun b => f b y)) hf x).symm
  apply Subtype.ext
  change d.dSR (bIf d (dSQ d k P)) =
    a9c d.fields d.charts.measure (eRT d f hf)
  rw [r8, d.o7P, d.lBk]
  simp only [eRT, map_smul, map_add]
include L in
theorem fRp (r : ℕ)
    (z : amv.State d.awV) :
    ∃ h : ℕ → alv (n := n) (M := M),
      ∃ hs : ∀ j (x : M) (v w : Qc (𝓡 n) x), h j x v w = h j x w v,
        Tendsto (fun j => d.aqv (2 * r) (h j) (hs j)) atTop (𝓝 z) := by
  obtain ⟨f, hf, P, Q, hPQ, hP, hQ⟩ := v0m d L (2 * r) z
  let h (j : ℕ) := eRT d (f j) (hf j)
  have hs (j : ℕ) (x : M) (v w : Qc (𝓡 n) x) : h j x v w = h j x w v :=
    o7M d (f j) (hf j) x v w
  let q := b6m d r (il0 d (2 * r) Q)
  have aae : Tendsto (fun j => d.aqv (2 * r) (h j) (hs j))
      atTop (𝓝 q) := by
    have hlim := ((b6m d r).continuous.tendsto _).comp
      (((il0 d (2 * r)).continuous.tendsto _).comp hPQ)
    have hid (j : ℕ) : b6m d r (il0 d (2 * r) (P j)) =
        d.aqv (2 * r) (h j) (hs j) :=
      jI8 d r _ (h j) (hs j)
        (v0s d (2 * r) (P j) (f j) (hf j) (hP j))
    simpa only [Function.comp_def, hid] using hlim
  have hvalue : Tendsto (fun j => d.aZS (h j) (hs j))
      atTop (𝓝 (d.baR (2 * r) z)) := by
    have hlim := ((jI7 d (2 * r)).continuous.tendsto _).comp hPQ
    have hid (j : ℕ) : jI7 d (2 * r) (P j) =
        d.aZS (h j) (hs j) :=
      v0w d (2 * r) (P j) (f j) (hf j)
        (fun b => hP j b [] (by simp))
    simpa only [Function.comp_def, hid, v0v d (2 * r) Q _ hQ]
      using hlim
  have aWj : Tendsto (fun j => d.aZS (h j) (hs j))
      atTop (𝓝 (d.baR (2 * r) q)) := by
    simpa only [Function.comp_def, d.lAx] using
      ((d.baR (2 * r)).continuous.tendsto _).comp aae
  have heq : q = z := (d.o7Q (2 * r)) (tendsto_nhds_unique aWj hvalue)
  exact ⟨h, hs, heq ▸ aae⟩
theorem vUx (k : ℕ)
    (h : alv (n := n) (M := M))
    (hs : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v) :
    d9E d L k k le_rfl (d.aqv k h hs) =
      dSE d k h := by
  funext b w
  apply Lp.ext
  have hw : (List.ofFn w.2).length ≤ k := by
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt
  exact (lAz d L b k (List.ofFn w.2) hw h hs).trans
    (ContinuousMap.coeFn_toLp (p := (2 : ENNReal)) (𝕜 := ℝ) d.charts.measure
      (⟨aiC d.fields (List.ofFn w.2) (aps d.fields h b),
        (cbt d.fields (List.ofFn w.2)
          (bC3 d.fields h b)).continuous⟩ : C(M, ℝ))).symm
end PoincareMT.ik8
end
end
section
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.jJp
open aw8 anS doU
  bI6 c1I fjo
  fjn dCZ
variable {n : ℕ} {M iota : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [Fintype iota]
  (F : iota → akQ (n := n) (M := M))
  (A : eRL (n := n) (M := M)) (g0 : RiemannianMetric n M)
def gCj (a i : iota) (_ : M) : ℝ := by
  classical
  exact if a = i then 1 else 0
theorem lBQ (a i : iota) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (gCj (M := M) a i) := contMDiff_const
theorem v3N (a : iota) (x : M) :
    F a x = ∑ i, gCj a i x • F i x := by
  classical
  simp [gCj]
def fjA (a : A.centers) (ab : iota × iota) (ij : Fin n × Fin n)
    (word : List iota) : List (baP (n := n) (M := M) (iota := iota)) :=
  d9D F gCj lBQ
    (doX (A.aA4 a) g0 (A.partition a) (F ab.1) (F ab.2) ij.1 ij.2)
    (jIJ (A.aA4 a) g0 (A.partition a).contMDiff
      (F ab.1) (F ab.2) ij.1 ij.2) word
theorem lBR (a : A.centers) (ab : iota × iota)
    (ij : Fin n × Fin n) (word : List iota) :
    ∀ t ∈ fjA F A g0 a ab ij word, t.word.length ≤ word.length :=
  ik9 F gCj lBQ
    (doX (A.aA4 a) g0 (A.partition a) (F ab.1) (F ab.2) ij.1 ij.2)
    (jIJ (A.aA4 a) g0 (A.partition a).contMDiff
      (F ab.1) (F ab.2) ij.1 ij.2) word
theorem v3O (a : A.centers) (ab : iota × iota)
    (ij : Fin n × Fin n) (word : List iota) {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    aUE F (fjA F A g0 a ab ij word) f x =
      aiC F word (fun y =>
        doX (A.aA4 a) g0 (A.partition a) (F ab.1) (F ab.2) ij.1 ij.2 y *
          f y) x :=
  jH2 F gCj lBQ F
    (v3N F)
    (doX (A.aA4 a) g0 (A.partition a) (F ab.1) (F ab.2) ij.1 ij.2)
    (jIJ (A.aA4 a) g0 (A.partition a).contMDiff
      (F ab.1) (F ab.2) ij.1 ij.2) word hf x
def imb (f : A.centers → (Fin n × Fin n) → M → ℝ)
    (ab : iota × iota) (x : M) : ℝ :=
  ∑ a : A.centers, ∑ ij : Fin n × Fin n,
    doX (A.aA4 a) g0 (A.partition a) (F ab.1) (F ab.2) ij.1 ij.2 x *
      f a ij x
theorem v3P (f : A.centers → (Fin n × Fin n) → M → ℝ)
    (hf : ∀ a ij, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f a ij))
    (ab : iota × iota) (word : List iota) (x : M) :
    aiC F word (imb F A g0 f ab) x =
      ∑ a : A.centers, ∑ ij : Fin n × Fin n,
        aUE F (fjA F A g0 a ab ij word) (f a ij) x := by
  let q (a : A.centers) (ij : Fin n × Fin n) (y : M) :=
    doX (A.aA4 a) g0 (A.partition a) (F ab.1) (F ab.2) ij.1 ij.2 y *
      f a ij y
  have hq (a : A.centers) (ij : Fin n × Fin n) : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (q a ij) :=
    (jIJ (A.aA4 a) g0 (A.partition a).contMDiff
      (F ab.1) (F ab.2) ij.1 ij.2).mul (hf a ij)
  have hsum (a : A.centers) : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => ∑ ij : Fin n × Fin n, q a ij y) :=
    ContMDiff.sum (t := Finset.univ) (fun ij _ => hq a ij)
  change aiC F word (fun y => ∑ a : A.centers, ∑ ij, q a ij y) x = _
  rw [fi3 Finset.univ F word _ (fun a _ => hsum a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [fi3 Finset.univ F word _ (fun ij _ => hq a ij)]
  apply Finset.sum_congr rfl
  intro ij _
  exact (v3O F A g0 a ab ij word (hf a ij) x).symm
section v3Q
variable [Qf M] [Qk M] (μ : Measure M) [IsFiniteMeasure μ]
abbrev cbx (k : ℕ) :=
  A.centers → (Fin n × Fin n) → aTB iota k → Lp ℝ 2 μ
def imf {k : ℕ} (ab : iota × iota) (word : List iota)
    (hw : word.length ≤ k) :
    cbx (iota := iota) A μ k →L[ℝ] Lp ℝ 2 μ := by
  classical
  let entry (a : A.centers) (ij : Fin n × Fin n) :
      cbx (iota := iota) A μ k →L[ℝ] (aTB iota k → Lp ℝ 2 μ) :=
    (ContinuousLinearMap.proj ij).comp
      (ContinuousLinearMap.proj a : cbx (iota := iota) A μ k →L[ℝ]
        ((Fin n × Fin n) → aTB iota k → Lp ℝ 2 μ))
  exact ∑ a : A.centers, ∑ ij : Fin n × Fin n,
    (bPM μ (fjA F A g0 a ab ij word)
      (fun t ht => (lBR F A g0 a ab ij word t ht).trans hw)).comp
        (entry a ij)
theorem v3R {k : ℕ} (ab : iota × iota) (word : List iota)
    (hw : word.length ≤ k) (Q : cbx (iota := iota) A μ k)
    (f : A.centers → (Fin n × Fin n) → M → ℝ)
    (hQ : ∀ a ij w (hw : w.length ≤ k),
      Q a ij (aui w hw) =ᵐ[μ] aiC F w (f a ij)) :
    imf F A g0 μ ab word hw Q =ᵐ[μ] fun x =>
      ∑ a : A.centers, ∑ ij : Fin n × Fin n,
        aUE F (fjA F A g0 a ab ij word) (f a ij) x := by
  classical
  let q (a : A.centers) (ij : Fin n × Fin n) : Lp ℝ 2 μ :=
    bPM μ (fjA F A g0 a ab ij word)
      (fun t ht => (lBR F A g0 a ab ij word t ht).trans hw) (Q a ij)
  have hq (a : A.centers) (ij : Fin n × Fin n) :
      q a ij =ᵐ[μ] aUE F (fjA F A g0 a ab ij word)
        (f a ij) :=
    fi4 F μ (fjA F A g0 a ab ij word)
      (fun t ht => (lBR F A g0 a ab ij word t ht).trans hw)
      (Q a ij) (f a ij) (hQ a ij)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun a : A.centers => ∑ ij, q a ij),
    ae_all_iff.mpr (fun a : A.centers => Lp.coeFn_fun_finsetSum Finset.univ (q a)),
    ae_all_iff.mpr (fun a : A.centers => ae_all_iff.mpr (hq a))] with x o9 hinner bFe
  simp only [imf, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  change (∑ a : A.centers, ∑ ij : Fin n × Fin n, q a ij) x = _
  rw [o9]
  simp only [hinner, bFe]
theorem o88 {k : ℕ}
    (ab : iota × iota) (word : List iota) (hw : word.length ≤ k)
    (Q : cbx (iota := iota) A μ k)
    (f : A.centers → (Fin n × Fin n) → M → ℝ)
    (hf : ∀ a ij, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f a ij))
    (hQ : ∀ a ij w (hw : w.length ≤ k),
      Q a ij (aui w hw) =ᵐ[μ] aiC F w (f a ij)) :
    imf F A g0 μ ab word hw Q =ᵐ[μ]
      aiC F word (imb F A g0 f ab) := by
  filter_upwards [v3R F A g0 μ ab word hw Q f hQ] with x hx
  exact hx.trans (v3P F A g0 f hf ab word x).symm
def dSV (k : ℕ) :
    cbx (iota := iota) A μ k →L[ℝ] a1P (iota := iota) μ k :=
  ContinuousLinearMap.pi (fun ab => ContinuousLinearMap.pi (fun w =>
    imf F A g0 μ ab (List.ofFn w.2)
      (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt)))
theorem o89 {k : ℕ} (Q : cbx (iota := iota) A μ k)
    (ab : iota × iota) (word : List iota) (hw : word.length ≤ k) :
    dSV F A g0 μ k Q ab (aui word hw) =
      imf F A g0 μ ab word hw Q := by
  simp only [dSV, ContinuousLinearMap.pi_apply, cgT]
theorem v21 {k : ℕ}
    (Q : cbx (iota := iota) A μ k)
    (f : A.centers → (Fin n × Fin n) → M → ℝ)
    (hf : ∀ a ij, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f a ij))
    (hQ : ∀ a ij w (hw : w.length ≤ k),
      Q a ij (aui w hw) =ᵐ[μ] aiC F w (f a ij))
    (ab : iota × iota) (word : List iota) (hw : word.length ≤ k) :
    dSV F A g0 μ k Q ab (aui word hw) =ᵐ[μ]
      aiC F word (imb F A g0 f ab) := by
  rw [o89]
  exact o88 F A g0 μ ab word hw Q f hf hQ
section v3S
open c88
open scoped Matrix.Norms.Elementwise
variable [SecondCountableTopology M] {base : M} {K : Set M}
  (C : cbu (n := n) base K)
def imh (i j : Fin n) :
    C(M, Matrix (Fin n) (Fin n) ℝ) →L[ℝ] C(M, ℝ) :=
  ((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ))).compLeftContinuous
      ℝ M
@[simp] theorem ae4m (i j : Fin n)
    (B : C(M, Matrix (Fin n) (Fin n) ℝ)) (x : M) :
    imh (M := M) i j B x = B x i j := rfl
def imi {k : ℕ} (word : List iota) (hw : word.length ≤ k)
    (c d i j : Fin n) : a1P (iota := iota) μ (k + 2) →L[ℝ] Lp ℝ 2 μ :=
  fRV F C g0 μ
    (word.map Sum.inr ++ [Sum.inl c, Sum.inl d])
    (by simpa only [List.length_append, List.length_map, List.length_cons, List.length_nil]
      using Nat.add_le_add_right hw 2) i j
def gCk {k : ℕ} (word : List iota) (hw : word.length ≤ k)
    (i j : Fin n) : C(M, Matrix (Fin n) (Fin n) ℝ) →L[ℝ]
      a1P (iota := iota) μ (k + 2) →L[ℝ] Lp ℝ 2 μ :=
  ∑ c : Fin n, ∑ d : Fin n,
    ((ContinuousLinearMap.compL ℝ (a1P (iota := iota) μ (k + 2))
      (Lp ℝ 2 μ) (Lp ℝ 2 μ)).flip
        (imi F g0 μ C word hw c d i j)).comp
          ((fSa μ (ContinuousLinearMap.mul ℝ ℝ)).comp
            (imh c d))
theorem v3T {k : ℕ} (word : List iota) (hw : word.length ≤ k)
    (i j : Fin n) (B : C(M, Matrix (Fin n) (Fin n) ℝ))
    (Q : a1P (iota := iota) μ (k + 2)) :
    gCk F g0 μ C word hw i j B Q =
      ∑ c : Fin n, ∑ d : Fin n,
        fSa μ (ContinuousLinearMap.mul ℝ ℝ)
          (imh c d B) (imi F g0 μ C word hw c d i j Q) := by
  simp only [gCk, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]
theorem v3U
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    {k : ℕ} (word : List iota) (hw : word.length ≤ k) (i j : Fin n)
    (B : C(M, Matrix (Fin n) (Fin n) ℝ))
    (Q : a1P (iota := iota) μ (k + 2)) (g : RiemannianMetric n M)
    (hQ : ∀ ab w (hw : w.length ≤ k + 2),
      Q ab (aui w hw) =ᵐ[μ] aiC F w (a1O F g g0 ab)) :
    gCk F g0 μ C word hw i j B Q =ᵐ[μ] fun x =>
      ∑ c : Fin n, ∑ d : Fin n, B x c d *
        aiC (aYa F C)
          (word.map Sum.inr ++ [Sum.inl c, Sum.inl d])
          (fun y => C.matrix g y i j - C.matrix g0 y i j) x := by
  let q (c d : Fin n) : Lp ℝ 2 μ :=
    fSa μ (ContinuousLinearMap.mul ℝ ℝ)
      (imh c d B) (imi F g0 μ C word hw c d i j Q)
  have hq (c d : Fin n) : q c d =ᵐ[μ] fun x => B x c d *
      aiC (aYa F C)
        (word.map Sum.inr ++ [Sum.inl c, Sum.inl d])
        (fun y => C.matrix g y i j - C.matrix g0 y i j) x := by
    filter_upwards [o9a μ (ContinuousLinearMap.mul ℝ ℝ)
      (imh c d B) (imi F g0 μ C word hw c d i j Q),
      o7C F C g0 μ hF
        (word.map Sum.inr ++ [Sum.inl c, Sum.inl d])
        (by simpa only [List.length_append, List.length_map, List.length_cons, List.length_nil]
          using Nat.add_le_add_right hw 2) i j Q g g0 hQ] with x hmul hderiv
    change q c d x = B x c d * (imi F g0 μ C word hw c d i j Q) x at hmul
    exact hmul.trans (congrArg (fun z : ℝ => B x c d * z) hderiv)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun c : Fin n => ∑ d, q c d),
    ae_all_iff.mpr (fun c : Fin n => Lp.coeFn_fun_finsetSum Finset.univ (q c)),
    ae_all_iff.mpr (fun c : Fin n => ae_all_iff.mpr (hq c))] with x o9 hinner bFe
  rw [v3T]
  change (∑ c : Fin n, ∑ d : Fin n, q c d) x = _
  rw [o9]
  simp only [hinner, bFe]
def jJx {I : Type*} [Fintype I] {Z : Type*} {W : Type*}
    [Ql Z] [Qq ℝ Z]
    [Ql W] [Qq ℝ W] :
    (I → Z →L[ℝ] W) →L[ℝ] (Z →L[ℝ] I → W) :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.pi
      map_add' := by intros; ext z i; rfl
      map_smul' := by intros; ext z i; rfl }
    1 (fun f => by
      change ‖ContinuousLinearMap.pi f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact ContinuousLinearMap.norm_pi_le_of_le
        (fun i => norm_le_pi_norm f i) (norm_nonneg f))
@[simp] theorem ae4n {I : Type*} [Fintype I] {Z : Type*} {W : Type*}
    [Ql Z] [Qq ℝ Z]
    [Ql W] [Qq ℝ W]
    (f : I → Z →L[ℝ] W) (z : Z) (i : I) :
    jJx (I := I) (Z := Z) (W := W) f z i = f i z := rfl
def gCl (k : ℕ) :
    (A.centers → C(M, Matrix (Fin n) (Fin n) ℝ)) →L[ℝ]
      a1P (iota := iota) μ (k + 2) →L[ℝ] cbx (iota := iota) A μ k := by
  let entry (a : A.centers) (ij : Fin n × Fin n) :
      (A.centers → C(M, Matrix (Fin n) (Fin n) ℝ)) →L[ℝ]
        a1P (iota := iota) μ (k + 2) →L[ℝ] (aTB iota k → Lp ℝ 2 μ) :=
    jJx.comp (ContinuousLinearMap.pi (fun w =>
      (gCk F g0 μ (A.aA4 a) (List.ofFn w.2)
        (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt) ij.1 ij.2).comp
          (ContinuousLinearMap.proj a)))
  let patch (a : A.centers) :
      (A.centers → C(M, Matrix (Fin n) (Fin n) ℝ)) →L[ℝ]
        a1P (iota := iota) μ (k + 2) →L[ℝ]
          ((Fin n × Fin n) → aTB iota k → Lp ℝ 2 μ) :=
    jJx.comp (ContinuousLinearMap.pi (entry a))
  exact jJx.comp (ContinuousLinearMap.pi patch)
theorem v3V (k : ℕ)
    (B : A.centers → C(M, Matrix (Fin n) (Fin n) ℝ))
    (Q : a1P (iota := iota) μ (k + 2))
    (a : A.centers) (ij : Fin n × Fin n) (w : aTB iota k) :
    gCl F A g0 μ k B Q a ij w =
      gCk F g0 μ (A.aA4 a) (List.ofFn w.2)
        (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt) ij.1 ij.2 (B a) Q := rfl
def imk (k : ℕ) :
    (A.centers → C(M, Matrix (Fin n) (Fin n) ℝ)) →L[ℝ]
      a1P (iota := iota) μ (k + 2) →L[ℝ] a1P (iota := iota) μ k :=
  ((ContinuousLinearMap.compL ℝ (a1P (iota := iota) μ (k + 2))
    (cbx (iota := iota) A μ k) (a1P (iota := iota) μ k))
      (dSV F A g0 μ k)).comp (gCl F A g0 μ k)
theorem v3W (k : ℕ)
    (B : A.centers → C(M, Matrix (Fin n) (Fin n) ℝ))
    (Q : a1P (iota := iota) μ (k + 2)) :
    imk F A g0 μ k B Q =
      dSV F A g0 μ k (gCl F A g0 μ k B Q) := rfl
@[simp] theorem ae4o (k : ℕ) :
    imk F A g0 μ k 0 = 0 := map_zero _
end v3S
section v3X
open c88 lAU
open scoped Matrix.Norms.Elementwise
variable [SecondCountableTopology M]
  (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
    (∑ a, g0.inner x (F a x) v • F a x) = v)
include hF in
theorem v3Y (m : ℕ) :
    ∃ delta : ℝ, 0 < delta ∧
      ∃ B : aMF (M := M) (iota := iota) m →
          A.centers → C(M, Matrix (Fin n) (Fin n) ℝ),
      ContDiff ℝ ∞ B ∧ B 0 = 0 ∧
      ∀ Q : aMF (M := M) (iota := iota) m, ‖Q‖ < delta →
        ∀ g : RiemannianMetric n M,
        (∀ ab w (hw : w.length ≤ m) x,
          Q ab (aui w hw) x = aiC F w (a1O F g g0 ab) x) →
        ∀ a x, B Q a x = ((A.aA4 a).matrix g x)⁻¹ -
          ((A.aA4 a).matrix g0 x)⁻¹ := by
  classical
  choose delta hdelta B hB hB0 aUp using fun a : A.centers =>
    v3Z F (A.aA4 a) g0 hF m
  obtain ⟨r, hr, hrd⟩ := ikR Finset.univ delta
    (fun a _ => hdelta a)
  refine ⟨r, hr, fun Q a => B a Q, contDiff_pi.mpr hB, ?_, ?_⟩
  · funext a
    exact hB0 a
  · intro Q c1l g hQ a x
    exact aUp a Q (c1l.trans_le (hrd a (Finset.mem_univ a))) g hQ x
include hF in
theorem v31 (k m : ℕ) (hkm : k + 2 ≤ 2 * m) :
    ∃ delta : ℝ, 0 < delta ∧
      ∃ dQ : (aMF (M := M) (iota := iota) m ×
          a1P (iota := iota) μ (k + 1)) →
          cbx (iota := iota) A μ k,
      ContDiff ℝ ∞ dQ ∧
      ∀ Q : aMF (M := M) (iota := iota) m, ‖Q‖ < delta →
        ∀ H : a1P (iota := iota) μ (k + 1), ∀ g : RiemannianMetric n M,
        (∀ ab w (hw : w.length ≤ m) x,
          Q ab (aui w hw) x = aiC F w (a1O F g g0 ab) x) →
        (∀ ab w (hw : w.length ≤ k + 1),
          H ab (aui w hw) =ᵐ[μ] aiC F w (a1O F g g0 ab)) →
        ∀ a ij w (hw : w.length ≤ k),
          dQ (Q, H) a ij (aui w hw) =ᵐ[μ] fun x =>
            (fjp Sum.inl ij.1 ij.2 (w.map Sum.inr)).eval
              (aJK (aYa F (A.aA4 a))
                (boT (A.aA4 a) g0 g) x) := by
  classical
  have z4 (a : A.centers) (ij : Fin n × Fin n) (w : aTB iota k) :=
    v32 μ F (A.aA4 a) g0 hF
      (fjp Sum.inl ij.1 ij.2 ((List.ofFn w.2).map Sum.inr)) m (k + 1)
      (by
        have hd := vYB
          (iota := Fin n ⊕ iota) Sum.inl ij.1 ij.2 ((List.ofFn w.2).map Sum.inr)
        simp only [List.length_map, List.length_ofFn] at hd
        have hw := w.1.isLt
        omega)
      (by
        have hd := vYD
          (iota := Fin n ⊕ iota) Sum.inl ij.1 ij.2 ((List.ofFn w.2).map Sum.inr)
        simp only [List.length_map, List.length_ofFn] at hd
        have hw := w.1.isLt
        omega)
  choose delta hdelta dQ aaV v33 using z4
  obtain ⟨r, hr, hrd⟩ := ikR
    (Finset.univ : Finset (A.centers × (Fin n × Fin n) × aTB iota k))
    (fun z => delta z.1 z.2.1 z.2.2) (fun z _ => hdelta z.1 z.2.1 z.2.2)
  refine ⟨r, hr, fun z a ij w => dQ a ij w z,
    contDiff_pi.mpr (fun a => contDiff_pi.mpr (fun ij => contDiff_pi.mpr (aaV a ij))), ?_⟩
  intro Q c1l H g hQ hH a ij w hw
  have heq := v33 a ij (aui w hw) Q
    (c1l.trans_le (hrd (a, ij, aui w hw) (Finset.mem_univ _))) H g hQ hH
  simpa only [cgT] using heq
include hF in
theorem v34 {k : ℕ}
    (B : A.centers → C(M, Matrix (Fin n) (Fin n) ℝ))
    (H : a1P (iota := iota) μ (k + 2))
    (R : cbx (iota := iota) A μ k) (g : RiemannianMetric n M)
    (hB : ∀ a x, B a x = ((A.aA4 a).matrix g x)⁻¹ -
      ((A.aA4 a).matrix g0 x)⁻¹)
    (hH : ∀ ab w (hw : w.length ≤ k + 2),
      H ab (aui w hw) =ᵐ[μ] aiC F w (a1O F g g0 ab))
    (hR : ∀ a ij w (hw : w.length ≤ k),
      R a ij (aui w hw) =ᵐ[μ] fun x =>
        (fjp Sum.inl ij.1 ij.2 (w.map Sum.inr)).eval
          (aJK (aYa F (A.aA4 a))
            (boT (A.aA4 a) g0 g) x))
    (a : A.centers) (ij : Fin n × Fin n) (word : List iota) (hw : word.length ≤ k) :
    (gCl F A g0 μ k B H + R) a ij (aui word hw) =ᵐ[μ]
      aiC F word (fun x => (A.aA4 a).residual g0 g x ij.1 ij.2) := by
  simp only [Pi.add_apply, v3V, cgT]
  filter_upwards [Lp.coeFn_add
      (gCk F g0 μ (A.aA4 a) word hw ij.1 ij.2 (B a) H)
      (R a ij (aui word hw)),
    v3U F g0 μ (A.aA4 a) hF word hw ij.1 ij.2 (B a) H g hH,
    hR a ij word hw] with x hadd htop htrace
  rw [hadd, Pi.add_apply, htop, htrace,
    vYU F (A.aA4 a) g0 g]
  congr 1
  simpa only [boT, hB, Matrix.sub_apply] using
    (vYO (aYa F (A.aA4 a))
      (boT (A.aA4 a) g0 g)
      (gBZ (A.aA4 a) g0 g)
      (gB0 (A.aA4 a) g0 g)
      Sum.inl ij.1 ij.2 (word.map Sum.inr) x).symm
end v3X
end v3Q
end PoincareMT.jJp
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT
namespace RiemannianMetric
theorem zd9
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    [IsManifold (𝓡 (n + 1)) ∞ M] {g : RiemannianMetric (n + 1) M}
    {D : aO g} {f : M → ℝ} (hc : mC g)
    (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hu : aJ6 D f) (hz : aIC D f)
    {κ : ℝ} (hκ : a9p g D κ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    let h := arI hf (⊤ : Opens M)
      (fun x _ => awM hu x) 0 g
    a9p h h.abj (κ / 2) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM hu x
  let := ahu hf (⊤ : Opens M) hreg n 0
  let := alx hf (⊤ : Opens M) hreg n 0
  let h := arI hf (⊤ : Opens M) hreg 0 g
  obtain ⟨_, hconn, _, Φ, e, _, _, _, _, hm, _, hnorm, _⟩ :=
    dNc hc hf hu hz
  let : ConnectedSpace (aty f) := hconn
  let : SecondCountableTopology (aty f) := h.secondCountableTopology
  refine ⟨div_pos hκ.1 (by norm_num), fun y r hr kq => ?_⟩
  rw [auP]
  apply kNM h g e hm y r κ hr
  rw [← auP]
  apply hκ.2 (e (y, 0)) r hr
  intro x hx
  rw [← hnorm x]
  apply kq (e.symm x).1
  change h.edist y (e.symm x).1 < ENNReal.ofReal r
  change g.edist (e (y, 0)) x < ENNReal.ofReal r at hx
  have r8 := nXU g h e hm (e (y, 0)) x
  simpa only [e.symm_apply_apply] using r8.trans_lt hx
end RiemannianMetric
namespace bY
open RiemannianMetric
theorem zea
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    [IsManifold (𝓡 (n + 1)) ∞ M] {J : Set ℝ}
    (F : bY (n + 1) M J)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hu : ∀ t ∈ J, aJ6 (F.connection t) f)
    (hz : ∀ t ∈ J, aIC (F.connection t) f)
    (hc : ∀ t ∈ J, mC (F.metric t))
    {κ : ℝ} (hκ : ∀ t ∈ J, a9p (F.metric t) (F.connection t) κ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM (hu t₀ ht₀) x) n 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM (hu t₀ ht₀) x) n 0
    let H := F.dSr hf ht₀ hu hz
    ∀ t ∈ J, a9p (H.metric t) (H.connection t) (κ / 2) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM (hu t₀ ht₀) x
  let := ahu hf (⊤ : Opens M) hreg n 0
  let := alx hf (⊤ : Opens M) hreg n 0
  dsimp only
  intro t ht
  exact zd9 (hc t ht) hf (hu t ht) (hz t ht) (hκ t ht)
end bY
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.akq
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qk M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
theorem mmJ
    (S : akq 3 M)
    {γ : ℝ → M} (hγ : Qx γ (S.connection.gradient S.potential)) (t : ℝ) :
    Qs (S.potential ∘ γ)
      (S.metric.inner (γ t) (S.connection.gradient S.potential (γ t))
        (S.connection.gradient S.potential (γ t))) t := by
  have h := RiemannianMetric.kNK S.a65 hγ t
  rw [S.connection.aha]
  exact h
theorem qin
    (S : akq 3 M)
    {γ : ℝ → M} (hγ : Qx γ (S.connection.gradient S.potential)) :
    Monotone (S.potential ∘ γ) := by
  apply monotone_of_hasDerivAt_nonneg (S.mmJ hγ)
  intro t
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨S.metric.toRiemannianMetric⟩
  change 0 ≤ inner ℝ (S.connection.gradient S.potential (γ t))
    (S.connection.gradient S.potential (γ t))
  exact real_inner_self_nonneg
theorem zfb
    (S : akq 3 M) {a : ℝ}
    (ha : ∀ x : M, a ≤ S.potential x → 1 ≤
      S.metric.inner x (S.connection.gradient S.potential x)
        (S.connection.gradient S.potential x))
    {γ : ℝ → M} (hγ : Qx γ (S.connection.gradient S.potential))
    (hstart : a ≤ S.potential (γ 0)) (t : ℝ) (ht : 0 ≤ t) :
    S.potential (γ 0) + t ≤ S.potential (γ t) := by
  have hd : Differentiable ℝ (S.potential ∘ γ) :=
    fun s => (S.mmJ hγ s).differentiableAt
  have hbound := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
    hd.continuous.continuousOn hd.differentiableOn
    (C := (1 : ℝ)) (fun s hs => by
      rw [(S.mmJ hγ s).deriv]
      exact ha _ (hstart.trans (S.qin hγ (interior_subset hs))))
    0 (by simp) t ht ht
  dsimp only [Function.comp_def] at hbound
  linarith
theorem zfc
    (S : akq 3 M) {a : ℝ}
    (ha : ∀ x : M, a ≤ S.potential x → 1 ≤
      S.metric.inner x (S.connection.gradient S.potential x)
        (S.connection.gradient S.potential x))
    {γ : ℝ → M} (hγ : Qx γ (S.connection.gradient S.potential))
    (hstart : a ≤ S.potential (γ 0)) (p : M) :
    Tendsto (fun k : ℕ => (S.metric.edist p (γ k)).toReal) atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  let K := {x : M | S.metric.edist p x ≤ ENNReal.ofReal R}
  have hK : Qi K := S.metric.aEl S.complete p R
  obtain ⟨B, hB⟩ := hK.bddAbove_image S.b2G.continuous.continuousOn
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (B - S.potential (γ 0))] with k hk
  by_contra hnot
  have hmem : γ (k : ℝ) ∈ K := by
    change S.metric.edist p (γ (k : ℝ)) ≤ ENNReal.ofReal R
    rw [← ENNReal.ofReal_toReal (S.metric.edist_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (lt_of_not_ge hnot).le
  have j4 := hB (mem_image_of_mem _ hmem)
  have jG := S.zfb ha hγ hstart
    (k : ℝ) (Nat.cast_nonneg k)
  linarith
theorem zfd
    (S : akq 3 M)
    (hD : S.connection.adt)
    (m5 : ∀ x : M, ∀ v : Qc (𝓡 3) x, v ≠ 0 →
      0 < S.connection.e4 x v v)
    {a : ℝ} (ha : ∀ x : M, a ≤ S.potential x → 1 ≤
      S.metric.inner x (S.connection.gradient S.potential x)
        (S.connection.gradient S.potential x))
    {γ : ℝ → M} (hγ : Qx γ (S.connection.gradient S.potential))
    (hstart : a ≤ S.potential (γ 0)) :
    StrictMonoOn (fun t => S.connection.aF (γ t)) (Ici 0) := by
  have hd := S.mmF hD hγ
  apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    ((continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn)
  intro t ht
  rw [(hd t).deriv]
  apply mul_pos (by norm_num)
  apply m5
  intro hzero
  have hg := ha _ (hstart.trans (S.qin hγ
    (show 0 ≤ t from interior_subset ht)))
  simp [hzero] at hg
  norm_num at hg
theorem zfe
    (S : akq 3 M)
    (hD : S.connection.adt)
    (m5 : ∀ x : M, ∀ v : Qc (𝓡 3) x, v ≠ 0 →
      0 < S.connection.e4 x v v)
    (p : M) {c : ℝ}
    (abE : ∀ q : ℕ → M,
      Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop →
      ∃ r : ℕ → ℕ, StrictMono r ∧
        Tendsto (fun k => S.connection.aF (q (r k))) atTop (𝓝 c)) :
    ∃ a : ℝ, ∀ x : M, a ≤ S.potential x → S.connection.aF x < c := by
  obtain ⟨a, ha⟩ := S.j3K hD 1
  obtain ⟨C, hC, aze⟩ := S.j3A
  obtain ⟨Φ, h0, hΦ, -, -⟩ :=
    S.connection.mmi S.complete
      S.a65 hC aze
  refine ⟨a, fun x hx => ?_⟩
  have hstart : a ≤ S.potential (Φ 0 x) := by rwa [h0 x]
  have alQ := S.zfc
    (fun y hy => (ha y hy).le) (hΦ x) hstart p
  obtain ⟨r, hr, hlim⟩ := abE (fun k => Φ (k : ℝ) x) alQ
  have hmono := S.qid hD (hΦ x)
    (fun y v => (S.connection.aH9
      hD y (S.cUe y) v).1)
  have hle : S.connection.aF (Φ 1 x) ≤ c := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [hr.tendsto_atTop.eventually_ge_atTop 1] with k hk
    exact hmono (by exact_mod_cast hk)
  have hstrict := S.zfd hD m5
    (fun y hy => (ha y hy).le) (hΦ x) hstart
    (show (0 : ℝ) ∈ Ici 0 by norm_num) (show (1 : ℝ) ∈ Ici 0 by norm_num)
    (show (0 : ℝ) < 1 by norm_num)
  dsimp only at hstrict
  rw [h0 x] at hstrict
  exact hstrict.trans_le hle
end PoincareMT.akq
end
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.akq
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qk M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
omit [Qf M] [Qk M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M] in
private theorem dUb {g h : RiemannianMetric 3 M}
    (D : aO g) (D' : aO h) (heq : g = h)
    (x : M) (v w : Qc (𝓡 3) x) : D.e4 x v w = D'.e4 x v w := by
  subst h
  simp only [aO.e4, D.bHY D']
theorem cbB
    (S : akq 3 M) (hC : kD.{u})
    (x : M) : 0 < S.connection.aF x := by
  obtain ⟨G⟩ := gMT S
  have hD := hC.acO 3 M S.metric S.connection
  have aap (y : M) (a b : Qc (𝓡 3) y) :
      (G.flow.connection (-1)).e4 y a b = S.connection.e4 y a b :=
    dUb _ _ G.drH y a b
  have aag (y : M) :
      bY.Splitting.at3 (G.flow.connection (-1)) y =
        bY.Splitting.at3 S.connection y := by
    have hker : bY.Splitting.bcv (G.flow.connection (-1)) y =
        bY.Splitting.bcv S.connection y := by
      ext v
      simp only [bY.Splitting.a9b, aap]
    exact congrArg (fun K : Submodule ℝ (Qc (𝓡 3) y) =>
      Module.finrank ℝ K) hker
  obtain ⟨p, hp⟩ := S.a6N
  have j4 := S.connection.gC2 hD p
    (S.cUe p) hp
  let F := Poincare.Geometry.bY.ad8.asr G.flow
    (show Icc (-2 : ℝ) (-1) ⊆ Iio 0 from fun _ hs => lt_of_le_of_lt hs.2 (by norm_num))
    ordConnected_Icc ⟨-2, by simp, -1, by simp, by norm_num⟩
  have hdim := bY.Splitting.eus hC
    (by norm_num : (-2 : ℝ) < -1) F
    (fun t ht => G.qii (lt_of_le_of_lt ht.2 (by norm_num)))
    (show (-1 : ℝ) ∈ Ioc (-2) (-1) by norm_num) x p
  change bY.Splitting.at3 (G.flow.connection (-1)) x =
    bY.Splitting.at3 (G.flow.connection (-1)) p at hdim
  rw [aag, aag] at hdim
  have m5 (v : Qc (𝓡 3) x) :=
    S.connection.aH9 hD x
      (S.cUe x) v
  have hnonneg : 0 ≤ S.connection.aF x :=
    Finset.sum_nonneg (fun i _ => (m5 (S.metric.orthonormalBasis x i)).1)
  by_contra hpos
  have hzero : S.connection.aF x = 0 :=
    le_antisymm (le_of_not_gt hpos) hnonneg
  have zeJ (v : Qc (𝓡 3) x) : S.connection.e4 x v v = 0 := by
    have hb := (m5 v).2
    rw [hzero, zero_mul] at hb
    exact le_antisymm hb (m5 v).1
  have aNB : bY.Splitting.bcv S.connection x = ⊤ := by
    apply top_unique
    intro v _
    apply (bY.Splitting.a9b _ _ _).mpr
    exact bY.Splitting.dSn
      S.connection hD x (fun w => (m5 w).1) (zeJ v)
  have aftr : bY.Splitting.at3 S.connection x = 3 := by
    unfold bY.Splitting.at3
    rw [aNB]
    simp [TangentSpace]
  omega
theorem zd8
    (S : akq 3 M) (hC : kD.{u}) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : M, c ≤ S.connection.aF x :=
  S.zek (hC.acO 3 M S.metric S.connection)
    (S.cbB hC)
end PoincareMT.akq
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY.Splitting
variable {M : Type u} [Qb M] [T2Space M] [Qh M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
structure eSl (D : aO g) where
  covering : IsCoveringMap (am7 D)
  fSN : ∀ x : M,
    Nat.card (am7 D ⁻¹' {x}) = 2
  a0O : auR D ≃ₜ auR D
  eai : Function.Involutive a0O
  a0O_projection : ∀ p,
    am7 D (a0O p) = am7 D p
  a0O_free : ∀ p, a0O p ≠ p
omit [T2Space M] [Qh M] in
@[simp] theorem eSl.aftD
    {D : aO g} (C : eSl D)
    (p : auR D) :
    am7 D (C.a0O p) = am7 D p :=
  C.a0O_projection p
end PoincareMT.bY.Splitting
end
end
section
noncomputable section
open Set TopologicalSpace CategoryTheory Opposite PoincareMT PoincareMT.akh
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY.Splitting
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem ziJ
    {M : Type} [Qb M] [T2Space M] [CompactSpace M]
    [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
    (g : RiemannianMetric 2 M)
    (hsec : ∀ (x : M) (u v : Qc (𝓡 2) x),
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 →
        g.abj.oH x u v = 1) (p : M) :
    ∃ f : ajl 2 → M, Qj (𝓡 2) (𝓡 2) ∞ f ∧
      ∀ x (v w : Qc (𝓡 2) x),
        (ady 2).inner x v w = g.inner (f x)
          (mfderiv (𝓡 2) (𝓡 2) f x v) (mfderiv (𝓡 2) (𝓡 2) f x w) := by
  let : Nonempty M := ⟨p⟩
  let : SimplyConnectedSpace (ajl 2) :=
    Poincare.Topology.eG2 (by norm_num)
  let : LocallyPathConnectedSpace (ajl 2) :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 2)) _
  let q : ajl 2 := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩
  obtain ⟨F, hp, hFq, hF, hFi, hFm⟩ := kIq g hsec p q
  have hq : q ∈ F.target := hFq ▸ F.map_source hp
  let U : Opens (TopCat.of (ajl 2)) := ⟨F.target, F.open_target⟩
  let s : (cep (ady 2) g).obj (op U) :=
    ⟨fun x => F.symm x, kIr (ady 2) g U F.symm hFi
      (kIp g (ady 2) F hF hFi hFm)⟩
  obtain ⟨t, _⟩ := Poincare.Topology.kIs
    (g7F (ady 2) g)
    (nPR g hsec q) q
    ((cep (ady 2) g).germ U q hq s)
  obtain ⟨ht, htm⟩ := d24 (ady 2) g t.property
  exact ⟨bZN ⊤ t.val, contMDiffOn_univ.mp ht, fun x => htm x (by trivial)⟩
theorem qiY
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
    [T2Space M] [T3Space M] [Qh M] [CompactSpace M]
    (g : RiemannianMetric 2 M)
    (hsec : ∀ (x : M) (u v : Qc (𝓡 2) x),
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 →
        g.abj.oH x u v = 1) :
    ∃ q : ajl 2 → M,
      Qj (𝓡 2) (𝓡 2) ∞ q ∧ Function.Surjective q ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ q ∧
      ∀ x (u v : Qc (𝓡 2) x),
        g.inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x u)
          (mfderiv (𝓡 2) (𝓡 2) q x v) = (ady 2).inner x u v := by
  classical
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (Qa ℝ (Fin 2)) M
  let : Small.{0} M := Poincare.Topology.SecondCountable.small M
  let : Qd (Qa ℝ (Fin 2)) (Shrink.{0} M) :=
    Poincare.Manifold.emu _ M
  let : Qe (𝓡 2) ∞ (Shrink.{0} M) :=
    Poincare.Manifold.gkr (𝓡 2) M
  let : T2Space (Shrink.{0} M) :=
    (Poincare.Topology.SecondCountable.bBI M).t2Space
  let : CompactSpace (Shrink.{0} M) :=
    (Poincare.Topology.SecondCountable.bBI M).compactSpace
  let e := (Poincare.Manifold.buK (𝓡 2) M).symm
  let h := g.atF e e.isLocalDiffeomorph
  have hm (x : Shrink.{0} M) (u v : Qc (𝓡 2) x) :
      h.inner x u v = g.inner (e x)
        (mfderiv (𝓡 2) (𝓡 2) e x u) (mfderiv (𝓡 2) (𝓡 2) e x v) := rfl
  have hs : ∀ (x : Shrink.{0} M) (u v : Qc (𝓡 2) x),
      h.inner x u u * h.inner x v v - (h.inner x u v) ^ 2 ≠ 0 →
        h.abj.oH x u v = 1 := by
    intro x u v huv
    have kq := h.abj.bdj
      g.abj isOpen_univ e.contMDiff.contMDiffOn
      (fun y _ a b => hm y a b) (mem_univ x)
    have heq : h.abj.oH x u v =
        g.abj.oH (e x)
          (mfderiv (𝓡 2) (𝓡 2) e x u) (mfderiv (𝓡 2) (𝓡 2) e x v) := by
      unfold aO.oH
      rw [kq]
      rfl
    rw [heq]
    exact hsec (e x) _ _ huv
  let p : M := Classical.choice inferInstance
  obtain ⟨f, hf, hfm⟩ := ziJ h hs (e.symm p)
  let q : ajl 2 → M := e ∘ f
  have hq : Qj (𝓡 2) (𝓡 2) ∞ q := e.contMDiff.comp hf
  have hqm (x : ajl 2) (u v : Qc (𝓡 2) x) :
      g.inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x u)
        (mfderiv (𝓡 2) (𝓡 2) q x v) = (ady 2).inner x u v := by
    change g.inner (e (f x)) (mfderiv (𝓡 2) (𝓡 2) (e ∘ f) x u)
      (mfderiv (𝓡 2) (𝓡 2) (e ∘ f) x v) = _
    rw [mfderiv_comp x (e.contMDiffAt.mdifferentiableAt (by simp))
      (hf.contMDiffAt.mdifferentiableAt (by simp))]
    exact (hfm x u v).symm
  have hlocal : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ q :=
    Poincare.cd8 hq fun x =>
      (ady 2).aXJ g x (hqm x)
  have hrange : IsClopen (Set.range q) :=
    ⟨(isCompact_range hq.continuous).isClosed, hlocal.isLocalHomeomorph.isOpenMap.isOpen_range⟩
  let : Nonempty (ajl 2) :=
    ⟨⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩⟩
  exact ⟨q, hq, Set.range_eq_univ.mp (hrange.eq_univ (Set.range_nonempty q)), hlocal, hqm⟩
end PoincareMT.bY.Splitting
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bY.Splitting
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} (D : aO g)
  (hc : IsCoveringMap (am7 D))
@[reducible] def azN :
    Qd (Qa ℝ (Fin n)) (auR D) :=
  Poincare.Manifold.cj1.chartedSpace hc.isLocalHomeomorph
theorem aEW :
    letI := azN D hc
    IsManifold (𝓡 n) ∞ (auR D) :=
  Poincare.Manifold.cj1.isManifold hc.isLocalHomeomorph (𝓡 n) ∞
theorem bAQ :
    letI := azN D hc
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (am7 D) :=
  Poincare.Manifold.cj1.isLocalDiffeomorph hc.isLocalHomeomorph (𝓡 n) ∞
def b6W :
    letI := azN D hc
    letI := aEW D hc
    RiemannianMetric n (auR D) := by
  letI := azN D hc
  letI := aEW D hc
  exact g.atF (am7 D)
    (bAQ D hc)
theorem mmZ :
    letI := azN D hc
    ContMDiff (𝓡 n) (𝓡 n) ∞ (bGC D) := by
  let := azN D hc
  apply Poincare.Manifold.cj1.nLK
    hc.isLocalHomeomorph (𝓡 n) ∞ (iF3 D)
  exact (bAQ D hc).contMDiff
end PoincareMT.bY.Splitting
end
end
section
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.bY
variable {M : Type*} [Qb M] [Qf M] [Qk M]
  [T3Space M] [CompactSpace M] [Qu M] [Nonempty M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {J : Set ℝ}
theorem mnj (F : bY 2 M J)
    (hpos : ∀ s ∈ interior J, ∀ x, 0 < (F.connection s).aF x)
    {t : ℝ} (ht : t ∈ interior J) :
    Qs (fun s => a9f.bJM (F.connection s))
      ((∫ x, ((F.connection t).aF x -
          a9f.bMV (F.connection t)) ^ 2 ∂(F.metric t).e6) -
        ∫ x, (F.metric t).inner x
          ((F.connection t).gradient (F.connection t).aF x)
          ((F.connection t).gradient (F.connection t).aF x) /
          (F.connection t).aF x ∂(F.metric t).e6) t := by
  have hr := a9f.gM6 (F.connection t) (hpos t ht)
  have h := (F.zkI hpos ht).sub
    ((F.qjV ht).mul
      ((F.zkJ ht).log hr.ne'))
  have heq : (fun s => a9f.bJM (F.connection s)) =ᶠ[nhds t]
      (fun s => (∫ x, (F.connection s).aF x *
        Real.log ((F.connection s).aF x) ∂(F.metric s).e6) -
        (∫ x, (F.connection s).aF x ∂(F.metric s).e6) *
          Real.log (a9f.bMV (F.connection s))) := by
    filter_upwards [isOpen_interior.mem_nhds ht] with s hs
    exact a9f.zkK (F.connection s) (hpos s hs)
  convert h.congr_of_eventuallyEq heq using 1 <;> try rfl
  rw [a9f.zkL]
  simp only [zero_mul, zero_add, pow_two, mul_div_cancel_right₀ _ hr.ne']
  ring
theorem zkM (F : bY 2 M J)
    (hpos : ∀ s ∈ interior J, ∀ x, 0 < (F.connection s).aF x)
    {t : ℝ} (ht : t ∈ interior J) :
    deriv (fun s => a9f.bJM (F.connection s)) t ≤ 0 := by
  rw [(F.mnj hpos ht).deriv]
  exact sub_nonpos.mpr ((F.connection t).zkA (hpos t ht)
    (a9f.j4e (F.connection t)))
theorem zkw (F : bY 2 M J)
    (hJ : Convex ℝ J)
    (hpos : ∀ s ∈ interior J, ∀ x, 0 < (F.connection s).aF x) :
    AntitoneOn (fun s => a9f.bJM (F.connection s)) (interior J) := by
  apply antitoneOn_of_deriv_nonpos hJ.interior
  · intro t ht
    exact (F.mnj hpos ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (F.mnj hpos
      (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    exact F.zkM hpos (interior_subset ht)
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.oz
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qf M] [Qk M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
noncomputable def aZ9 (K : oz 2 M)
    (p : M) (τ : ℝ) : ℝ :=
  sInf (range (fun q => aat K.flow 0 p q τ))
theorem zj0 (K : oz 2 M)
    (p : M) (τ : ℝ) : BddBelow (range (fun q => aat K.flow 0 p q τ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact K.mnd p q τ
theorem zj1 (K : oz 2 M)
    (p : M) (τ : ℝ) : 0 ≤ K.aZ9 p τ := by
  apply Real.sInf_nonneg
  rintro _ ⟨q, rfl⟩
  exact K.mnd p q τ
theorem ees (K : oz 2 M)
    (p q : M) (τ : ℝ) :
    K.aZ9 p τ ≤ aat K.flow 0 p q τ :=
  csInf_le (K.zj0 p τ) (mem_range_self q)
theorem za5 (K : oz 2 M)
    (p : M) : Tendsto (K.aZ9 p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (K.zj2 p)
  · exact fun τ => K.zj1 p τ
  · exact fun τ => K.ees p p τ
end PoincareMT.oz
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.aO
variable {M : Type*} [Qb M] [T3Space M] [Qu M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem zle (D : aO g)
    (hc : mC g) {f : M → ℝ} {lambda : ℝ}
    (hf : Qj (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qc (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    {p q : M} (aqb : D.gradient f p = 0)
    (hR : D.aF p ≠ 2 * lambda) (hpq : f p = f q) : p = q := by
  let : Bundle.RiemannianBundle (Qc (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin 2))
      (Qc (𝓡 2) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Qv M := EMetricSpace.ofRiemannianMetric (𝓡 2) M
  by_contra hne
  let L := (g.edist p q).toReal
  have hL : 0 < L := ENNReal.toReal_pos (by
    change edist p q ≠ 0
    exact mt edist_eq_zero.mp hne) (g.edist_ne_top p q)
  obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
    g.bzJ hc p q
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have h0 := hI (show (0 : ℝ) ∈ Icc 0 1 by simp)
  obtain ⟨C, hC⟩ := hγ.bxo (by linarith)
  have hv := (hγ.aQV h0 p (by
    simpa only [hγ0] using mem_extChartAt_source p)).1
  have hC0 : g.cV p (deriv (fun t => extChartAt (𝓡 2) p (γ t)) 0) = C := by
    simpa only [RiemannianMetric.bHH, RiemannianMetric.cV] using
      (hγ.bVJ h0 hγ0 hv).symm.trans (hC 0 h0)
  have hCL : (C : ℝ) = L := by
    have h := hγ.bxn hε hγ0 hv hmin
    rw [hC0] at h
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ (C : ℝ) from C.2)] using
      congrArg ENNReal.toReal h
  have oM (t : ℝ) (ht : t ∈ Ioo (-ε) (1 + ε)) :
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) = L := by
    rw [← hCL]
    exact hC t ht
  obtain ⟨t, ht, aqn⟩ := exists_deriv_eq_zero (by norm_num : (0 : ℝ) < 1)
    (hf.continuous.comp_continuousOn (hγ.contMDiffOn.continuousOn.mono hI))
    (by simpa only [Function.comp_apply, hγ0, hγ1] using hpq)
  apply D.zlf hf adR hε hL hγ oM
    (by rw [hγ0, hγ1]; exact (ENNReal.ofReal_toReal (g.edist_ne_top p q)).symm)
    (by rw [hγ0]; exact aqb) (by simpa only [hγ0] using hR) ht aqn
theorem zlg (D : aO g)
    (hc : mC g) {f : M → ℝ} {lambda : ℝ} (aaY : 0 < lambda)
    (hf : Qj (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qc (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (hnot : ¬ aC7 g D)
    {p q : M} (aqb : D.gradient f p = 0) (hpq : f p = f q) : p = q := by
  apply D.zle hc hf adR aqb _ hpq
  intro hR
  exact hnot (D.mnl aaY hf adR aqb hR)
end PoincareMT.aO
end
section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.iF9
theorem zlh
    {X : Type*} [Qf X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} {a b c : ℝ} (hab : a < b)
    (abC : ∀ s t : ℝ, a < s → t < b → s ≤ t →
      μ.real (f ⁻¹' Icc s t) = c * (t - s)) :
    μ.real (f ⁻¹' Ioo a b) = c * (b - a) := by
  obtain ⟨u, v, hu, hv, hua, hvb, huv, j4i, j4j⟩ :=
    exists_seq_strictAnti_strictMono_tendsto hab
  have hmono : Monotone (fun n => f ⁻¹' Icc (u n) (v n)) := by
    intro n m hnm x hx
    exact ⟨(hu.antitone hnm).trans hx.1, hx.2.trans (hv.monotone hnm)⟩
  have hUnion : (⋃ n, f ⁻¹' Icc (u n) (v n)) = f ⁻¹' Ioo a b := by
    ext x
    simp only [mem_iUnion, mem_preimage, mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨n, hnx, hxn⟩
      exact ⟨(hua n).1.trans_le hnx, hxn.trans_lt (hvb n).2⟩
    · rintro ⟨hax, hxb⟩
      obtain ⟨n, hn⟩ := ((j4i.eventually (gt_mem_nhds hax)).and
        (j4j.eventually (lt_mem_nhds hxb))).exists
      exact ⟨n, hn.1.le, hn.2.le⟩
  have hleft := (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp
    (tendsto_measure_iUnion_atTop (μ := μ) hmono)
  rw [hUnion] at hleft
  have hright := (j4j.sub j4i).const_mul c
  apply tendsto_nhds_unique hleft
  exact hright.congr' (Eventually.of_forall fun n =>
    (abC (u n) (v n) (hua n).1 (hvb n).2 (huv n n).le).symm)
end PoincareMT.iF9
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [Qf M] [Qk M]
  [T3Space M] [CompactSpace M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem zli (g : RiemannianMetric 2 M)
    {f : M → ℝ} {a b c : ℝ}
    (abC : ∀ s t : ℝ, a < s → t < b → s ≤ t →
      ∀ H : ℝ → ℝ, Qr H →
        (∫ x in f ⁻¹' Icc s t, H (f x) ∂g.e6) =
          c * ∫ u in Icc s t, H u)
    {t : ℝ} (hat : a < t) (htb : t ≤ b) :
    g.e6.real (f ⁻¹' Ioo a t) = c * (t - a) := by
  apply iF9.zlh hat
  intro s u has hut hsu
  have h := abC s u has (hut.trans_le htb) hsu (fun _ => 1) continuous_const
  simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hsu)] using h
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff BigOperators Topology
namespace PoincareMT.Proofs.je
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
theorem dE2
    {epsilon lambda c z : ℝ} (_hepsilon : 0 < epsilon)
    (aaY : lambda ∈ Ioo (0 : ℝ) 1)
    (hc : |c| < (1 - lambda) * epsilon⁻¹)
    (hz : z ∈ Icc (-epsilon⁻¹) epsilon⁻¹) :
    lambda * z + c ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
  have fe4 : |z| ≤ epsilon⁻¹ := abs_le.mpr hz
  have hlt : |lambda * z + c| < epsilon⁻¹ := by
    calc
      _ ≤ |lambda * z| + |c| := abs_add_le _ _
      _ = lambda * |z| + |c| := by rw [abs_mul, abs_of_pos aaY.1]
      _ ≤ lambda * epsilon⁻¹ + |c| :=
        add_le_add (mul_le_mul_of_nonneg_left fe4 aaY.1.le) le_rfl
      _ < lambda * epsilon⁻¹ + (1 - lambda) * epsilon⁻¹ :=
        add_lt_add_of_le_of_lt le_rfl hc
      _ = epsilon⁻¹ := by ring
  exact abs_lt.mp hlt
theorem jTO
    {epsilon lambda c : ℝ} (hepsilon : 0 < epsilon)
    (aaY : lambda ∈ Ioo (0 : ℝ) 1)
    (hc : |c| < (1 - lambda) * epsilon⁻¹)
    (B : e8 → V →L[ℝ] V →L[ℝ] ℝ)
    (hB : akJ epsilon (fun z v w => B z v w)) :
    akJ epsilon
      (awJ lambda c (fun z v w => B z v w)) := by
  intro q a b
  have hA : ContDiff ℝ ∞ (aCj lambda c) :=
    contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const)
  have hmaps : MapsTo (aCj lambda c)
      ((chartAt E₂ q).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹)
      ((chartAt E₂ q).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) := by
    intro p hp
    exact ⟨hp.1, dE2 hepsilon aaY hc
      ⟨hp.2.1.le, hp.2.2.le⟩⟩
  have hcomp := (hB q a b).comp hA.contDiffOn hmaps
  have hprod : Qw ℝ ∞ (fun p : V =>
      aNf lambda a * aNf lambda b *
        vh (fun z v w => B z v w) (chartAt E₂ q)
          (aCj lambda c p) a b)
      ((chartAt E₂ q).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) :=
    contDiffOn_const.mul hcomp
  exact hprod.congr fun p _ =>
    ew6 lambda c B q p a b
theorem lXX
    {epsilon : ℝ} (hepsilon : 0 < epsilon) {I : Set ℝ}
    (hI : ∀ u ∈ I, u ≤ 0)
    (B : ℝ → e8 → V →L[ℝ] V →L[ℝ] ℝ)
    (hB : aiP epsilon I (fun u z v w => B u z v w)) :
    ∃ lambda : ℝ, lambda ∈ Ioo (0 : ℝ) 1 ∧
      ∀ c : ℝ, |c| < (1 - lambda) * epsilon⁻¹ →
        aiP epsilon I
          (fun u => awJ lambda c (fun z v w => B u z v w)) := by
  obtain ⟨hsmooth, b, hb, hbound⟩ := hB
  let theta := (epsilon ^ 2 - b) / (2 * (|b| + 1))
  have lX : 0 < theta := div_pos (sub_pos.mpr hb) (by positivity)
  have fXw : theta * (|b| + 1) = (epsilon ^ 2 - b) / 2 := by
    dsimp only [theta]
    field_simp
  have abK : theta * b ≤ (epsilon ^ 2 - b) / 2 := by
    calc
      _ ≤ theta * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) lX.le
      _ ≤ theta * (|b| + 1) := mul_le_mul_of_nonneg_left (by linarith) lX.le
      _ = _ := fXw
  have hbase : (1 + theta) * b < epsilon ^ 2 := by nlinarith
  let E (lambda : ℝ) :=
    (1 + theta) * b + (1 + theta⁻¹) * (lambda ^ 2 - 1) ^ 2
  have hE : Qr E := by
    exact continuous_const.add (continuous_const.mul
      (((continuous_id.pow 2).sub continuous_const).pow 2))
  have iJ : ∀ᶠ lambda : ℝ in 𝓝 1, E lambda < epsilon ^ 2 :=
    hE.continuousAt.eventually_lt continuousAt_const (by
      simpa only [E, one_pow, sub_self, zero_pow (by decide : 2 ≠ 0),
        mul_zero, add_zero] using hbase)
  have hleft : ∀ᶠ lambda : ℝ in 𝓝[<] 1,
      lambda ∈ Ioo (0 : ℝ) 1 ∧ E lambda < epsilon ^ 2 := by
    have mo : ∀ᶠ lambda : ℝ in 𝓝 1, 0 < lambda := Ioi_mem_nhds zero_lt_one
    filter_upwards [self_mem_nhdsWithin,
      mo.filter_mono nhdsWithin_le_nhds,
      iJ.filter_mono nhdsWithin_le_nhds] with lambda h1 h0 h
    exact ⟨⟨h0, h1⟩, h⟩
  obtain ⟨lambda, aaY, cQ⟩ := hleft.exists
  refine ⟨lambda, aaY, ?_⟩
  intro c hc
  refine ⟨fun u hu => jTO
    hepsilon aaY hc (B u) (hsmooth u hu), E lambda, cQ, ?_⟩
  intro u hu z hz
  have himage := dE2 hepsilon aaY hc
    ⟨hz.1.le, hz.2.le⟩
  apply (pId
    ⟨aaY.1.le, aaY.2.le⟩ (hI u hu) lX c (B u) (hsmooth u hu)
    (Nat.floor epsilon⁻¹) z himage).trans
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hbound u hu (ayO lambda c z) himage)
      (show 0 ≤ 1 + theta by positivity)) le_rfl
theorem xxz
    {epsilon lambda c : ℝ} (hepsilon : 0 < epsilon)
    (aaY : lambda ∈ Ioo (0 : ℝ) 1)
    (hc : |c| < (1 - lambda) * epsilon⁻¹) :
    Qi (ayO lambda c ''
      (univ ×ˢ Icc (-epsilon⁻¹) epsilon⁻¹)) ∧
    ayO lambda c '' (univ ×ˢ Icc (-epsilon⁻¹) epsilon⁻¹) ⊆
      univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
  refine ⟨(isCompact_univ.prod isCompact_Icc).image
    (eUV lambda c).continuous, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨mem_univ _, dE2 hepsilon aaY hc hz.2⟩
end PoincareMT.Proofs.je
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
open bY.Splitting
theorem xoQ
    {M : Type u} [Qb M] [T2Space M] [Qh M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (hC : kD.{u}) {a b : ℝ} (hab : a < b)
    (F : bY 3 M (Icc a b))
    (yZ : ∀ t ∈ Icc a b, ∀ x, (F.connection t).aaO x)
    (p : M) (hscalar : (F.connection b).aF p ≠ 0)
    (x : M) (v w : Qc (𝓡 3) x)
    (hv : (F.metric b).inner x v v = 1)
    (hw : (F.metric b).inner x w w = 1)
    (hvw : (F.metric b).inner x v w = 0)
    (hzero : (F.connection b).jW x v w v w = 0) :
    ∀ y, at3 (F.connection b) y = 1 := by
  have hsec : ∀ t ∈ Icc a b, (F.connection t).ahW :=
    fun t ht y => (F.connection t).aLF
      y (yZ t ht y)
  obtain ⟨z, hz, hzr⟩ :=
    xpp hC hab F hsec x v w hv hw hvw hzero
  have aBm : (F.connection b).iQ p ≠ 0 := by
    intro hflat
    have hbound := (F.connection b).glG p
    rw [hflat, mul_zero] at hbound
    exact hscalar (abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _)))
  exact xoS hab F yZ
    ⟨x, z, hz, hzr⟩ ⟨p, aBm⟩ hC
end PoincareMT.je
end
section
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open bY.Splitting
theorem xpQ
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (hC : kD.{u}) (hrank : ∀ y, at3 D y = 1)
    {ι : Type*} (U : ι → Opens M) (tau : ι → ℝ) (kB : ∀ i, 0 < tau i)
    (F : ∀ i, bY n (U i) (Icc (-tau i) 0))
    (d7 : ∀ i (y : U i) (v w : Qc (𝓡 n) y),
      ((F i).metric 0).inner y v w = g.inner y.val v w)
    (hsec : ∀ i t, t ∈ Icc (-tau i) 0 → ((F i).connection t).ahW)
    (hcover : ∀ y : M, ∃ i, y ∈ U i) (p : auR D) :
    ∃ (O : Set M) (V : (y : M) → Qc (𝓡 n) y),
      IsOpen O ∧ p.val.proj ∈ O ∧
      Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) O ∧ V p.val.proj = p.val.snd ∧
      ∀ y ∈ O, g.inner y (V y) (V y) = 1 ∧
        (∀ w, D.e4 y (V y) w = 0) ∧ ∀ w, D.connection V y w = 0 := by
  obtain ⟨O, V, hO, hp, hV, hVp, aag⟩ := jS6
    D (hC.acO n M g D)
    (Eventually.of_forall fun y => (hrank y).trans (hrank p.val.proj).symm)
    p.val.snd p.property.2 p.property.1
  refine ⟨O, V, hO, hp, hV, hVp, fun y hy => ⟨(aag y hy).1, (aag y hy).2, ?_⟩⟩
  intro w
  obtain ⟨i, hi⟩ := hcover y
  exact pFm D hC (U i)
    (show -tau i < 0 by linarith [kB i]) (F i) (d7 i) (hsec i) V ⟨y, hi⟩
    (hV.contMDiffAt (hO.mem_nhds hy))
    (mem_of_superset (hO.mem_nhds hy) fun z hz => (aag z hz).2)
    (mem_of_superset (hO.mem_nhds hy) fun z hz => (aag z hz).1) (hrank y) w
end PoincareMT.je
end
section
noncomputable section
open Set Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.alE.bnc.Cylinders
variable {F : kW.{u}} (W : al9 F)
  (L : ∀ t, t ∈ F.lG → t ∈ W.interval →
    a6O 3 (F.slice t).carrier)
  {C : l5.{u}} {origin scale : ℝ} {J : Set ℝ} {U : Set C.carrier}
  (e : rJ F C origin scale J U)
  (htime : ∀ s ∈ J, origin + s / scale ∈ W.interval)
  (anG : ∀ s hs, e.forward s hs '' U ⊆ aUP F (origin + s / scale))
include anG
theorem pVG (s : ℝ) (hs : s ∈ J) :
    ∃ b : eye W, ∃ _hb : origin + s / scale ∈ (ba2 W L b).interval,
      ∃ y : U → (ba2 W L b).carrier.carrier, IsEmbedding y ∧
      ∀ t ht (htb : origin + t / scale ∈ (ba2 W L b).interval) (x : U),
        cb9 W e htime t ht x.val = (ba2 W L b).forward _ htb (y x) := by
  obtain ⟨b, hb, hsurj, dd3⟩ := ybe e L htime s hs
  let B := ba2 W L b
  let y : U → B.carrier.carrier := fun x =>
    B.inverse _ hb (cb9 W e htime s hs x.val)
  have hy (x : U) : B.forward _ hb (y x) = cb9 W e htime s hs x.val :=
    B.z7 _ hb (Set.range_eq_univ.mpr hsurj ▸ mem_univ _)
  refine ⟨b, hb, y, ?_, ?_⟩
  · apply (B.az5 _ hb).isEmbedding.of_comp_iff.mp
    have heq : (B.forward _ hb) ∘ y = fun x : U => cb9 W e htime s hs x.val :=
      funext hy
    rw [heq]
    exact ybf W e htime anG s hs
  · intro t ht htb x
    apply (az5 W _).injective
    rw [fZL W e htime anG t ht x.val x.property]
    exact (dd3 t ht htb x.val x.property (y x) (by
      rw [hy x, fZL W e htime anG s hs x.val x.property])).symm
theorem ya7 (s : ℝ) (hs : s ∈ J) (x : C.carrier) (hx : x ∈ U) :
    ∃ b : (generalized W L).alS, ∃ y : ((generalized W L).box b).carrier.carrier,
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ht, |t - s| < δ →
        ∃ hb : origin + t / scale ∈ ((generalized W L).box b).interval,
          cb9 W e htime t ht x = ((generalized W L).box b).forward _ hb y := by
  obtain ⟨b, hb, y, _, dd3⟩ := pVG W L e htime anG s hs
  obtain ⟨V, hV, hBV⟩ := (ba2 W L b).bi9
  have hopen : IsOpen ((fun t : ℝ => origin + t / scale) ⁻¹' V) :=
    hV.preimage (by fun_prop)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen s ((hBV ▸ hb).2)
  refine ⟨b, y ⟨x, hx⟩, δ, hδ, ?_⟩
  intro t ht hts
  have htb : origin + t / scale ∈ (ba2 W L b).interval := by
    rw [hBV]
    exact ⟨htime t ht, hball (by simpa only [Metric.mem_ball, Real.dist_eq] using hts)⟩
  exact ⟨htb, dd3 t ht htb ⟨x, hx⟩⟩
end PoincareMT.alE.bnc.Cylinders
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.arM
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
theorem ybF (Q : arM H)
    {epsilon q : ℝ} (hε : epsilon < 1 / 2) (hq : 0 < q)
    (candidates : Set (aIR Q.extension epsilon))
    (oW : ∀ N ∈ candidates, Q.arD N.center = q) :
    ∃ selected : Finset (aIR Q.extension epsilon),
      (∀ N ∈ selected, N ∈ candidates) ∧
      (selected : Set (aIR Q.extension epsilon)).Pairwise
        (fun N P => Disjoint N.carrier P.carrier) ∧
      ∀ N ∈ candidates, ∃ P ∈ selected, (N.carrier ∩ P.carrier).Nonempty := by
  classical
  let admissible : Set (Set (aIR Q.extension epsilon)) :=
    {S | S ⊆ candidates ∧ S.Pairwise fun N P => Disjoint N.carrier P.carrier}
  obtain ⟨S, hmax⟩ := zorn_subset admissible (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · rintro N ⟨s, hs, hN⟩
      exact (hc hs).1 hN
    · rintro N ⟨s, hs, hN⟩ P ⟨t, ht, hP⟩ hNP
      rcases hchain.total hs ht with hst | hts
      · exact (hc ht).2 (hst hN) hP hNP
      · exact (hc hs).2 hN (hts hP) hNP)
  have hS : S ⊆ candidates ∧ S.Pairwise fun N P => Disjoint N.carrier P.carrier := hmax.prop
  have : Finite S := Q.ybG hε hq
    (fun N : S => N.val) (fun N => oW N (hS.1 N.property))
    (fun N P hNP => hS.2 N.property P.property (fun h => hNP (Subtype.ext h)))
  let hfinite : S.Finite := Set.toFinite S
  refine ⟨hfinite.toFinset, ?_, ?_, ?_⟩
  · intro N hN
    exact hS.1 (hfinite.mem_toFinset.mp hN)
  · simpa only [Set.Finite.coe_toFinset] using hS.2
  · intro N hN
    by_contra hnone
    have hdis (P) (hP : P ∈ S) : Disjoint N.carrier P.carrier := by
      apply disjoint_iff_inter_eq_empty.mpr
      exact Set.not_nonempty_iff_eq_empty.mp (fun h =>
        hnone ⟨P, hfinite.mem_toFinset.mpr hP, h⟩)
    have hadm : insert N S ∈ admissible := by
      refine ⟨insert_subset hN hS.1, ?_⟩
      rw [pairwise_insert]
      exact ⟨hS.2, fun P hP _ => ⟨hdis P hP, (hdis P hP).symm⟩⟩
    have hNS : N ∈ S := hmax.mem_of_prop_insert hadm
    have hself := N.abQ N.aay
    exact disjoint_left.mp (hdis N hNS) hself hself
end PoincareMT.arM
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} [Countable ι] {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {K : agd}
  {g₀ : k5} (I : ι → aPV K g)
  (R : ∀ i, aCQ g₀ (I i)) (U : Opens S.carrier) (hU : Nonempty U)
  (hd : Pairwise (fun i j => Disjoint ((I i).aAn : Set S.carrier)
    ((I j).aAn : Set S.carrier)))
  (hc : ∀ i, Disjoint (U : Set S.carrier) (I i).b9.lK)
def bQi (i : ι) : cm6 g₀ (vY I R U hU hd hc)
    (bUi I R U hU hd hc) (I i).b9.scale := by
  let e := cTN I R U hU hd hc i
  let D := {x | g₀.metric.edist 0 x ≤ ENNReal.ofReal (g₀.s9.radius + 4)}
  let C := closure ((R i).at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4))
  have hD : D = Metric.closedBall 0 (R i).cKk :=
    adY.iuL g₀
      (by linarith [g₀.s9.radius_pos])
  have hD₅ : D ⊆ g₀.metric.ball 0 (g₀.s9.radius + 5) := by
    rw [hD]
    exact (R i).cvo
  have hC : (R i).at6 '' D = C := (R i).jRY
  have hC₅ : C ⊆ (R i).at6 '' g₀.metric.ball 0 (g₀.s9.radius + 5) := by
    rw [← hC]
    exact image_mono hD₅
  have hinv : MapsTo e.symm (e '' C) C := by
    rintro y ⟨x, hx, rfl⟩
    rwa [e.left_inv (mem_univ x)]
  let H : D ≃ₜ e '' C :=
    ((Homeomorph.setCongr hD).trans (R i).l8D).trans
      ((dra I R U hU hd hc i).isEmbedding.homeomorphImage C)
  refine
    { radius := g₀.s9.radius + 4
      chf := rfl
      tip := e (R i).tip
      map := e ∘ (R i).at6
      inverse := (R i).ddi ∘ e.symm
      domain := D
      domain_eq := rfl
      carrier := e '' C
      image := by rw [image_comp, hC]
      cBG := (R i).jYf.image
        (dra I R U hU hd hc i).continuous
      homeomorph := H
      eaP := fun _ => rfl
      cuI := congrArg e (R i).ius
      tA := ?_
      z7 := ?_
      agA := ?_
      yF := ?_
      eaQ := ?_
      bTI := ygp I R U hU hd hc i }
  · intro x hx
    change (R i).ddi (e.symm (e ((R i).at6 x))) = x
    rw [e.left_inv (mem_univ _)]
    exact (R i).dqo (hD₅ hx)
  · rintro y ⟨x, hx, rfl⟩
    change e ((R i).at6 ((R i).ddi (e.symm (e x)))) = e x
    rw [e.left_inv (mem_univ x), (R i).lTL (hC₅ hx)]
  · exact (eWd I R U hU hd hc i).contMDiff.comp_contMDiffOn
      ((R i).c2I.mono hD₅)
  · apply (R i).cHO.comp
      ((l8N I R U hU hd hc i).mono ?_)
      (fun y hy => hC₅ (hinv hy))
    rintro y ⟨x, _, rfl⟩
    exact e.map_source (mem_univ x)
  · exact (ygn I R U hU hd hc i).trans (image_mono subset_closure)
@[simp] theorem aflP (i : ι) :
    (bQi I R U hU hd hc i).tip = blo I R U hU hd hc i (R i).tip := rfl
@[simp] theorem aflQ (i : ι) (x : cZ) :
    (bQi I R U hU hd hc i).map x =
      blo I R U hU hd hc i ((R i).at6 x) := rfl
@[simp] theorem aflR (i : ι) :
    (bQi I R U hU hd hc i).carrier =
      blo I R U hU hd hc i ''
        closure ((R i).at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)) := rfl
theorem pX0 : Pairwise (fun i j =>
    Disjoint (bQi I R U hU hd hc i).carrier (bQi I R U hU hd hc j).carrier) := by
  intro i j hij
  exact (jX2 I R U hU hd hc hij).mono
    (image_subset_range _ _) (image_subset_range _ _)
end PoincareMT.alE.Terminal.Gluing
end
end
section
noncomputable section
open Set TopologicalSpace Topology
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aCQ
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qk M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {g : RiemannianMetric 3 M} {K : agd}
  {g₀ : k5} {I : aPV K g}
  (R : aCQ g₀ I)
theorem yfS :
    Qr (fun y : {y : R.output.carrier // y ≠ R.tip} =>
      (I.b9.coordinate (R.edn.symm y)).val) := by
  let A : Set {y : R.output.carrier // y ≠ R.tip} :=
    {y | y.val ∈ closure (R.collapse '' (I.aAn : Set M))}
  let B : Set {y : R.output.carrier // y ≠ R.tip} :=
    {y | y.val ∈ closure (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4))}
  have hA : IsClosed A := isClosed_closure.preimage continuous_subtype_val
  have hB : IsClosed B := isClosed_closure.preimage continuous_subtype_val
  have hneg : Qn (fun y : {y : R.output.carrier // y ≠ R.tip} =>
      (I.b9.coordinate (R.edn.symm y)).val) A := by
    have hi : Qn (fun y : {y : R.output.carrier // y ≠ R.tip} =>
        R.bm5 y.val) A := fun y hy =>
      ((R.l8A hy).comp
        continuous_subtype_val.continuousAt).continuousWithinAt
    exact hi.congr (fun y hy => R.pXQ y hy)
  have hpos : Qn (fun y : {y : R.output.carrier // y ≠ R.tip} =>
      (I.b9.coordinate (R.edn.symm y)).val) B := by
    rw [continuousOn_iff_continuous_domRestrict]
    let lift : B → {x : closure (R.at6 '' g₀.metric.ball 0
        (g₀.s9.radius + 4)) // x.val ≠ R.tip} :=
      fun y => ⟨⟨y.val.val, y.property⟩, y.val.property⟩
    have hlift : Qr lift := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_subtype_val
    have hp := continuous_subtype_val.comp (I.b9.coordinate.continuous.comp
      (R.yft.comp (R.drb.continuous.comp hlift)))
    apply hp.congr
    intro y
    exact (congrArg (fun z => (I.b9.coordinate z).val)
      (R.yfT y.val y.property)).symm
  have hcover : A ∪ B = univ := by
    ext y
    apply iff_true_intro
    by_cases hy : y ∈ B
    · exact Or.inr hy
    · apply Or.inl
      apply subset_closure
      exact R.dqp ▸ hy
  rw [← continuousOn_univ, ← hcover]
  exact hneg.union_of_isClosed hpos hA hB
def drc : {y : R.output.carrier // y ≠ R.tip} ≃ₜ I.b9.carrier where
  toEquiv := R.edn.symm.trans I.b9.coordinate.toEquiv
  continuous_toFun := R.yfS.subtype_mk _
  continuous_invFun := (R.yfy.comp I.b9.coordinate.symm.continuous).subtype_mk _
theorem yfU
    (y : {y : R.output.carrier // y ≠ R.tip})
    (hy : y.val ∈ closure (R.collapse '' (I.aAn : Set M))) :
    (R.drc y).val = R.bm5 y.val :=
  R.pXQ y hy
@[simp] theorem pXN (x : M) (hx : x ∈ I.aAn) :
    (R.drc ⟨R.collapse x, R.iAP hx⟩).val = x := by
  rw [R.yfU _
    (subset_closure (mem_image_of_mem _ hx))]
  exact R.b6U (I.cvn hx)
theorem yfE :
    IsOpenEmbedding (fun y : {y : R.output.carrier // y ≠ R.tip} =>
      (R.drc y).val) :=
  I.b9.rO.isOpenEmbedding_subtypeVal.comp R.drc.isOpenEmbedding
end PoincareMT.aCQ
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.bpd
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
  (C : l5.{u}) {B : ℝ≥0∞}
  (R : bY 3 C.carrier {t : ℝ | T ≤ t ∧ ENNReal.ofReal t < B})
def jYl (hB : ENNReal.ofReal T < B) (hfinite : B ≠ ⊤) :
    bY 3 C.carrier (Ico T B.toReal) := by
  have hTB := (ENNReal.ofReal_lt_iff_lt_toReal I.a6V.le hfinite).mp hB
  refine Poincare.Geometry.bY.ad8.asr R
    (fun t ht => ⟨ht.1, ?_⟩) ordConnected_Ico ?_
  · exact (ENNReal.ofReal_lt_iff_lt_toReal (I.a6V.le.trans ht.1) hfinite).mpr ht.2
  · exact ⟨T, ⟨le_rfl, hTB⟩, (T + B.toReal) / 2,
      ⟨by linarith, by linarith⟩, by linarith⟩
theorem yhJ {p q : a11.bln.{u}}
    (hpq : p = q) {J : Set ℝ} (A : bY 3 p.1.carrier J) (t : ℝ)
    (x : p.1.carrier) :
    ((a11.flow hpq A).connection t).iQ
      (a11.identify p q hpq x) = (A.connection t).iQ x := by
  subst q
  rfl
variable (E : amG F.n5 F.aj5 F.parameters
    (ajG.slice F T C R) (ajG.metric F T C R) T)
  [Nonempty C.carrier] (hC : Qi (univ : Set C.carrier))
  (hRP : chd C) (hB : ENNReal.ofReal T < B)
  (aBT : B ≠ ⊤ → ∀ L s : ℝ, s < B.toReal →
    ∃ t ∈ Ioo (max T s) B.toReal, ∃ x : C.carrier,
      L < (R.connection t).iQ x)
  (hE : ∀ a b hab hJ hfree, ∀ s t : ℝ, ∀ hs : s ∈ Icc a b, ∀ ht : t ∈ Icc a b,
    ∀ hs' : s ∈ Ico E.kQ T, ∀ ht' : t ∈ Ico E.kQ T, ∀ x,
      (ajG.bAT F T C R I.azJ hab hJ hfree).transport
        ⟨s, hs⟩ ⟨t, ht⟩ (E.abr ⟨s, hs'⟩ x) = E.abr ⟨t, ht'⟩ x)
def yhK (hfinite : B ≠ ⊤) :
    aRq (flow I C R E hC hRP hB aBT hE) B.toReal where
  start := T
  ea6 := ⟨I.a6V.le, hB⟩
  start_lt := (ENNReal.ofReal_lt_iff_lt_toReal I.a6V.le hfinite).mp hB
  lKu := Or.inr (mem_insert T F.lG)
  afN := fun t ht => ⟨I.a6V.le.trans ht.1,
    (ENNReal.ofReal_lt_iff_lt_toReal (I.a6V.le.trans ht.1) hfinite).mpr ht.2⟩
  dD8 := disjoint_left.mpr (fun t ht hti => l8Z I t hti.1 ht)
  flow := a11.flow (ajG.cnY F T C R (le_refl T)).symm
    (jYl I C R hB hfinite)
  identify t := a11.diffeomorph
    (ajG.cnY F T C R (le_refl T)).symm
    (ajG.cnY F T C R t.property.1).symm (Diffeomorph.refl (𝓡 3) C.carrier ∞)
  bqI := by
    intro x
    obtain ⟨y, rfl⟩ := (ajG.dFD F T C R T le_rfl).surjective x
    exact a11.cJw
      (ajG.cnY F T C R (le_refl T)).symm
      (ajG.cnY F T C R (le_refl T)).symm
      (Diffeomorph.refl (𝓡 3) C.carrier ∞) y
  amg := by
    intro t
    exact a11.eTl
      (ajG.cnY F T C R (le_refl T)).symm
      (ajG.cnY F T C R t.property.1).symm
      (jYl I C R hB hfinite) t.1
      (Diffeomorph.refl (𝓡 3) C.carrier ∞)
      (by intro x v w; simp [jYl, Poincare.Geometry.bY.ad8.asr])
  ea3 := by
    intro a b hab hJ hfree s t hs ht hs' ht' x
    have ha : T ≤ a := (ajG.foy F T hfree).resolve_left
      (fun hb => (not_lt_of_ge hs'.1) (hs.2.trans_lt hb))
    obtain ⟨y, rfl⟩ := (ajG.dFD F T C R T le_rfl).surjective x
    exact (congrArg ((flow I C R E hC hRP hB aBT hE).am3 a b hab hJ hfree
      |>.transport ⟨s, hs⟩ ⟨t, ht⟩)
      (a11.cJw
        (ajG.cnY F T C R (le_refl T)).symm
        (ajG.cnY F T C R hs'.1).symm
        (Diffeomorph.refl (𝓡 3) C.carrier ∞) y)).trans
      ((ajG.l7h F T C R I.azJ
        hab hJ hfree ha ⟨s, hs⟩ ⟨t, ht⟩ y).trans
        (a11.cJw
          (ajG.cnY F T C R (le_refl T)).symm
          (ajG.cnY F T C R ht'.1).symm
          (Diffeomorph.refl (𝓡 3) C.carrier ∞) y).symm)
  ip2 := by
    intro L s hs
    obtain ⟨t, ht, x, hx⟩ := aBT hfinite L s hs
    refine ⟨t, ht, ajG.dFD F T C R T le_rfl x, ?_⟩
    exact lt_of_lt_of_eq hx (yhJ
      (ajG.cnY F T C R (le_refl T)).symm
      (jYl I C R hB hfinite) t x).symm
theorem fUi (hfinite : B ≠ ⊤) :
    ∃ next : aRq (flow I C R E hC hRP hB aBT hE) B.toReal,
      next.start = T := ⟨yhK I C R E hC hRP hB aBT hE hfinite, rfl⟩
end PoincareMT.alE.bpd
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.kW
theorem pmC (F : kW.{u}) {T : ℝ}
    (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier] :
    ∃ a : ℝ, a ∈ F.vO ∧ (a = 0 ∨ a ∈ F.lG) ∧ a < T ∧
      Ico a T ⊆ F.vO ∧ Disjoint F.lG (Ioo a T) ∧
      Nonempty (F.slice a).carrier := by
  classical
  have aIi : 0 < T := (F.event T hT).ayz.trans_lt
    (F.event T hT).ag9
  let W := F.fkU T aIi (F.aiI hT) inferInstance
  have hfinite : (F.lG ∩ Ico 0 T).Finite :=
    W.eTg.subset (inter_subset_inter_right _ Ico_subset_Icc_self)
  let s := insert 0 hfinite.toFinset
  have h0s : (0 : ℝ) ∈ s := Finset.mem_insert_self _ _
  let a := s.max' ⟨0, h0s⟩
  have ha : a ∈ s := Finset.max'_mem _ _
  have ha0 : 0 ≤ a := Finset.le_max' _ _ h0s
  have atG : a = 0 ∨ a ∈ F.lG ∩ Ico 0 T := by
    simpa only [s, Finset.mem_insert, Set.Finite.mem_toFinset] using ha
  have halt : a < T := atG.elim (fun h => h ▸ aIi) (fun h => h.2.2)
  have cJu : a ∈ F.vO :=
    atG.elim (fun h => h ▸ F.zero_mem) (fun h => F.aiI h.1)
  refine ⟨a, cJu, atG.imp_right (fun h => h.1), halt,
    (fun t ht => F.aJc.out cJu (F.aiI hT)
      ⟨ht.1, ht.2.le⟩),
    ?_, W.cm9 a ⟨ha0, halt.le⟩⟩
  apply Set.disjoint_left.mpr
  intro t hts ht
  have hmem : t ∈ s := Finset.mem_insert_of_mem
    (hfinite.mem_toFinset.mpr ⟨hts, ha0.trans ht.1.le, ht.2⟩)
  exact (Finset.le_max' _ _ hmem).not_gt ht.1
theorem wA1 (F : kW.{u})
    (H13 : avd.{u} 3) {T : ℝ}
    (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier] :
    (F.event T hT).aBF ≠ univ := by
  intro kL
  let E := F.event T hT
  let f := E.lJC kL
  have wA2 : E.kQ ∈ F.vO :=
    F.aJc.out F.zero_mem (F.aiI hT)
      ⟨E.ayz, E.ag9.le⟩
  have hlim : a6T (F.slice E.kQ) E.terminal E.aiO.metric
      E.ani f univ T := by
    change a6T (F.slice E.kQ) E.terminal E.aiO.metric
      E.ani E.aaA.map univ T
    rw [← kL]
    exact E.cm7
  obtain ⟨d, hd, L, _, hbound⟩ := a6T.wA3
    (F.slice E.kQ) E.terminal E.aiO.metric E.aiO.connection
    E.ani f T (F.aLV E.kQ wA2) hlim
  obtain ⟨a, ha, hstart, haT, hI, hfree, hne⟩ := F.pmC hT
  let : Nonempty (F.slice a).carrier := hne
  let s := max E.kQ (T - d / 2)
  have hs : s < T := max_lt E.ag9 (by linarith)
  obtain ⟨t, ht, x, hx⟩ := F.cSO a T ha hstart haT hI hfree
    (Or.inl hT) L s hs
  have hst : s < t := (le_max_right a s).trans_lt ht.1
  have bJj : t ∈ Ico E.kQ T :=
    ⟨((le_max_left E.kQ (T - d / 2)).trans hst.le), ht.2⟩
  have ad6 : t ∈ Ioo (T - d) T := by
    refine ⟨?_, ht.2⟩
    have := (le_max_right E.kQ (T - d / 2)).trans_lt hst
    linarith
  let e := E.abr ⟨t, bJj⟩
  have d7 : ame (E.aiO.metric t) (F.metric t) e 1 := by
    intro y v w
    simpa only [one_mul] using E.bhk ⟨t, bJj⟩ y v w
  have H := H13.bkE _ _ (E.aiO.metric t) (F.metric t) e 1
    (by norm_num) d7
  have hnorm := H.bEU (E.aiO.connection t) (F.connection t) (e.symm x)
  rw [e.apply_symm_apply, div_one] at hnorm
  exact hx.not_ge (hnorm.trans_le (hbound t ad6 (e.symm x)))
theorem wA4 (F : kW.{u})
    (H13 : avd.{u} 3) {T : ℝ}
    (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier] :
    (F.event T hT).acu ≠ univ := by
  intro kL
  apply F.wA1 H13 hT
  apply Set.eq_univ_of_univ_subset
  rw [← kL]
  exact (F.event T hT).bjp
end PoincareMT.kW
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT
variable {M N : Type u}
  [Qb M] [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [T3Space M] [Qf M] [Qk M]
  [Qb N] [Qd (Qa ℝ (Fin 3)) N]
  [Qe (𝓡 3) ∞ N] [T3Space N] [Qf N] [Qk N]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
  {e : Diffeomorph (𝓡 3) (𝓡 3) M N ∞}
noncomputable def nJ.boV (K : nJ h)
    (he : ame g h e 1) (H : aI5 g h e 1)
    (D : aO g) : nJ g where
  epsilon := K.epsilon
  epsilon_pos := K.epsilon_pos
  aBZ := K.aBZ
  aan := K.aan
  axN := K.axN
  carrier := e ⁻¹' K.carrier
  rO := K.rO.preimage e.continuous
  vQ := e ⁻¹' K.vQ
  aCB := e.toHomeomorph.isCompact_preimage.mpr K.aCB
  core := e ⁻¹' K.core
  aA1 := by
    obtain ⟨x, hx⟩ := K.aA1
    exact ⟨e.symm x, by simpa using hx⟩
  ar6 := by
    rw [K.ar6]
    exact e.toHomeomorph.preimage_interior _
  puncture := K.puncture
  aqJ := K.aqJ
  aIN := K.aIN.boV e
  connection := D
  j9 := K.j9.boV he H D
  afa := K.afa
  aoh := fun _ hx => K.aoh hx
  baK := rfl
  al8 := by
    change e ⁻¹' K.vQ = e ⁻¹' K.carrier \ e ⁻¹' K.j9.carrier
    rw [K.al8, preimage_sdiff]
  aa4 := e ⁻¹' K.aa4
  tZ := K.tZ.boV he H D
  aA0 := K.aA0
  aEz := fun _ hx => K.aEz hx
  bq1 := rfl
  ar5 := congrArg (fun U => e ⁻¹' U) K.ar5
  a87 := by
    change e ⁻¹' K.aa4 = e ⁻¹' K.carrier ∩ frontier (e ⁻¹' K.j9.carrier)
    rw [K.a87, preimage_inter]
    erw [e.toHomeomorph.preimage_frontier]
    rfl
  aUy := by
    rw [d9.pdN]
    erw [← e.toHomeomorph.preimage_closure]
    exact preimage_mono K.aUy
  aoY := fun _ hx => K.aoY hx
  aFw := by
    erw [← e.toHomeomorph.preimage_frontier]
    rw [K.aFw]
    rfl
  bdR := by
    intro x hx
    obtain ⟨U, φ, hU, hxU, hUK, lP, hzero, hsmooth, d, hd, hderiv⟩ :=
      K.bdR (e x) hx
    let L := e.mfderivToContinuousLinearEquiv (by simp) x
    refine ⟨e ⁻¹' U, φ ∘ e, hU.preimage e.continuous, hxU, fun _ hy => hUK hy,
      fun y hy => lP (e y) hy, hzero,
      hsmooth.comp e.contMDiff.contMDiffOn (fun _ hy => hy), L.symm d, ?_, ?_⟩
    · intro hz
      apply hd
      have hi := congrArg L hz
      simpa only [L.apply_symm_apply, map_zero] using hi
    · have hi := mvfderiv_comp_apply x
        ((hsmooth.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp))
        (e.contMDiff.mdifferentiable (by simp) _) (L.symm d)
      change mvfderiv (𝓡 3) (φ ∘ e) x (L.symm d) =
        mvfderiv (𝓡 3) φ (e x) (L (L.symm d)) at hi
      rw [L.apply_symm_apply] at hi
      exact hi ▸ hderiv
  ahx := by
    intro x hx
    rw [H.c18 D K.connection]
    exact K.ahx (e x) hx
  aPT := by
    rw [H.inY, H.fS4 D K.connection]
    exact K.aPT
  aKj := by
    obtain ⟨b, hb, hbound⟩ := K.aKj
    refine ⟨b, hb, fun x hx y hy => ?_⟩
    rw [H.c18 D K.connection, H.c18 D K.connection]
    exact hbound (e x) hx (e y) hy
  aUB := by
    rw [H.gDc, H.fS4 D K.connection]
    exact K.aUB
  ajj := K.ajj ∘ e
  aOC := fun y hy => K.aOC (e y) hy
  a28 := by
    intro y hy
    change aem g D (g.ball y (K.ajj (e y))) = _
    rw [H.evf, H.fS4 D K.connection]
    exact K.a28 (e y) hy
  aZP := by
    intro y hy
    change closure (g.ball y (K.ajj (e y))) ⊆ e ⁻¹' K.carrier
    rw [H.evf]
    erw [← e.toHomeomorph.preimage_closure]
    exact preimage_mono (K.aZP (e y) hy)
  boL := by
    intro y hy
    change IsCompact (closure (g.ball y (K.ajj (e y))))
    rw [H.evf]
    erw [← e.toHomeomorph.preimage_closure]
    exact e.toHomeomorph.isCompact_preimage.mpr (K.boL (e y) hy)
  bkV := by
    obtain ⟨b, hb, hbound⟩ := K.bkV
    refine ⟨b, hb, fun y hy => ?_⟩
    change ENNReal.ofReal (b * K.ajj (e y) ^ 3) ≤
      m7 g (g.ball y (K.ajj (e y)))
    rw [H.evf, H.gDc]
    exact hbound (e y) hy
  aND := by
    obtain ⟨b, hb, hbound⟩ := K.aND
    refine ⟨b, hb, fun x hx => ?_⟩
    rw [H.lER he D K.connection, H.c18 D K.connection]
    exact hbound (e x) hx
  aUC := by
    obtain ⟨b, hb, hbound⟩ := K.aUC
    refine ⟨b, hb, fun x hx => ?_⟩
    rw [H.lES he D K.connection, H.c18 D K.connection]
    exact hbound (e x) hx
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.Proofs.wI
structure a4C {K : agd} (p : afC K)
    (nO cutoff : ℝ) (F : kW.{u}) (O : adG F) : Prop where
  b62 : bMw p O
  old : apF p F O
  admissible : ayj F
  amQ : ai7 F
  a6U : aIo F (abg O)
  scales : aJk p F O nO cutoff
  canonical : apl F (abg O) nO
  overlap : ∀ t ∈ abg O ∩ aOG p,
    F.parameters.delta t ≤ cutoff
def l9f {K : agd}
    (p : afC K) (nO cutoff rho A eta theta : ℝ) : Prop :=
  ∀ (F : kW.{u}) (O : adG F)
    (inputs : a4C p nO cutoff F O),
    ∀ (D : bcN F O) (H : ccb D),
      wO p.i ≤ D.time → rho ≤ D.radius →
      cCv p O inputs.old A eta theta →
      ∃ C : blj H.e9.geometry.toacL
        D.time (wO (p.i - 1))
        ((H.e9.geometry.ag2 D.time).identification H.center).val,
        C.barrier = aPZ p
def pZd {K : agd}
    (p : afC K) (nO cutoff rho : ℝ) : Prop :=
  ∀ (F : kW.{u}) (O : adG F),
    a4C p nO cutoff F O →
    ∀ (D : bcN F O) (H : ccb D),
      wO p.i ≤ D.time → rho ≤ D.radius →
      ∀ C : blj H.e9.geometry.toacL
        D.time (wO (p.i - 1))
        ((H.e9.geometry.ag2 D.time).identification H.center).val,
        C.barrier = aPZ p →
        Nonempty (dUS H.e9.geometry.toacL
          D.time (wO (p.i - 1))
          ((H.e9.geometry.ag2 D.time).identification H.center).val C)
def jYB {K : agd} (p : afC K)
    {auO l0 V : ℝ} (U : bvJ.{u} 3 auO l0 V)
    (nO rho : ℝ) {F : kW.{u}} {O : adG F}
    (D : bcN F O) : Prop :=
  (nO⁻¹ ^ 2 ≤ (F.connection D.time).aF D.center ∧
    ENNReal.ofReal (dFK p U * D.radius ^ 3) ≤
      m7 (F.metric D.time) ((F.metric D.time).ball D.center D.radius)) ∨
    ((F.connection D.time).aF D.center < nO⁻¹ ^ 2 ∧
      D.radius < rho ∧
      ENNReal.ofReal (dFK p U * D.radius ^ 3) ≤
        m7 (F.metric D.time)
          ((F.metric D.time).ball D.center D.radius)) ∨
    ∃ H : ccb D, Nonempty (eyo H auO l0 V)
theorem ykp (P : aBn.{u})
    (S : afB.{u})
    (produce : ∀ (p : afC S.constants), S.avL p →
      ∃ auO l0 V : ℝ, ∃ U : bvJ.{u} 3 auO l0 V,
        ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
          ∃ rho : ℝ, 0 < rho ∧ rho ≤ nO ∧
          ∃ delta : ℝ, 0 < delta ∧ delta ≤ p.Delta (Fin.last p.i) ∧
            ∀ (F : kW.{u}) (O : adG F),
              a4C p nO delta F O →
              ∀ D : bcN F O, wO p.i ≤ D.time →
                jYB p U nO rho D) :
    Nonempty (aKm.{u} S) := by
  classical
  refine ⟨⟨fun p hp => ?_⟩⟩
  obtain ⟨auO, l0, V, U, hU⟩ := produce p hp
  let rho : ℝ → ℝ := fun nO =>
    if hr : 0 < nO ∧ nO ≤ p.r (Fin.last p.i) then
      Classical.choose (hU nO hr.1 hr.2) else 1
  have pZe (nO : ℝ) (hr : 0 < nO)
      (hle : nO ≤ p.r (Fin.last p.i)) :
      0 < rho nO ∧ rho nO ≤ nO ∧
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          a4C p nO delta F O →
          ∀ D : bcN F O, wO p.i ≤ D.time →
            jYB p U nO (rho nO) D := by
    have ijp : 0 < nO ∧ nO ≤ p.r (Fin.last p.i) := ⟨hr, hle⟩
    simpa only [rho, dif_pos ijp] using
      Classical.choose_spec (hU nO hr hle)
  let cutoff : ℝ → ℝ := fun nO =>
    if hr : 0 < nO ∧ nO ≤ p.r (Fin.last p.i) then
      Classical.choose (pZe nO hr.1 hr.2).2.2 else 1
  have gKi (nO : ℝ) (hr : 0 < nO)
      (hle : nO ≤ p.r (Fin.last p.i)) :
      0 < cutoff nO ∧ cutoff nO ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          a4C p nO (cutoff nO) F O →
          ∀ D : bcN F O, wO p.i ≤ D.time →
            jYB p U nO (rho nO) D := by
    have ijp : 0 < nO ∧ nO ≤ p.r (Fin.last p.i) := ⟨hr, hle⟩
    simpa only [cutoff, dif_pos ijp] using
      Classical.choose_spec (pZe nO hr hle).2.2
  refine ⟨{
    bv7 := dFK p U
    cutoff := cutoff
    aqS := l9u p U
    lJ8 := pZf p U
    dcJ := fun r hr hle =>
      ⟨(gKi r hr hle).1, (gKi r hr hle).2.1⟩
    asd := ?_
  }⟩
  intro nO hr hle F O cBM old hadm b0E a5O aSb hcan adq
    t ht htF x mo r aao bxh e hbase kq
  let D : bcN F O :=
    ⟨t, ht, htF, x, mo, r, aao, bxh, e, hbase, kq⟩
  by_cases hnew : wO p.i ≤ t
  swap
  · exact ixv old (pZf p U)
      t ⟨ht, ht.1, lt_of_not_ge hnew⟩ htF x mo r aao bxh e hbase kq
  rcases (gKi nO hr hle).2.2 F O
    ⟨cBM, old, hadm, b0E, a5O, aSb, hcan, adq⟩ D hnew with
      h | h | ⟨H, source⟩
  · exact h.2
  · exact h.2.2
  · obtain ⟨Q⟩ := source
    exact Q.volume P p U
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.Proofs.wI.l9z.compact PoincareMT.Proofs.wI.l9z.topology
open Set Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M04
end PoincareMT.M04
open PoincareMT.aaH
namespace PoincareMT.Proofs.wI
open PoincareMT.M04
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
theorem yk2
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {T c : ℝ} (hT : 0 < T) (hc : 0 ≤ c) (F : bY 3 M (Icc 0 T))
    {S : Set M} (hSopen : IsOpen S) (aNE : IsClosed S)
    (oC : ∀ y ∈ S, ∀ a b : Qc (𝓡 3) y,
      c * aj1 (F.metric 0) y a b ≤ (F.connection 0).jW y a b a b) :
    ∀ t ∈ Icc 0 T, ∀ y ∈ S, ∀ a b : Qc (𝓡 3) y,
      c * aj1 (F.metric t) y a b ≤ (F.connection t).jW y a b a b := by
  obtain ⟨P⟩ := iuY F
  let C := P.point ⁻¹' S
  let : CompactSpace C :=
    isCompact_iff_compactSpace.mp (aNE.preimage P.ivF).isCompact
  let X : C → M := fun z => P.point z.1
  let U : (z : C) → Qc (𝓡 3) (X z) := fun z => P.left z.1
  let V : (z : C) → Qc (𝓡 3) (X z) := fun z => P.right z.1
  let R : ℝ → C → ℝ := fun t z =>
    (F.connection t).jW (X z) (U z) (V z) (U z) (V z)
  let G : ℝ → C → ℝ := fun t z => aj1 (F.metric t) (X z) (U z) (V z)
  let q : ℝ → C → ℝ := fun t z => R t z / G t z
  have hG (t : ℝ) (z : C) : 0 < G t z :=
    cAr (F.metric t) (X z) (U z) (V z) (P.independent z.1)
  have hmap : Qr (fun p : ℝ × C => (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hq : Qn (Function.uncurry q) (Icc 0 T ×ˢ (univ : Set C)) :=
    P.gHh.comp hmap.continuousOn (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hcomplete (t m : ℝ) (h : ∀ z : C, m ≤ q t z) :
      ∀ y ∈ S, ∀ a b : Qc (𝓡 3) y,
        m * aj1 (F.metric t) y a b ≤ (F.connection t).jW y a b a b :=
    P.ivG S t m (fun z hz =>
      (le_div_iff₀ (hG t ⟨z, hz⟩)).mp (h ⟨z, hz⟩))
  have hqi (z : C) : c ≤ q 0 z :=
    (le_div_iff₀ (hG 0 z)).mpr (oC (X z) z.2 (U z) (V z))
  have hX : Qr X := P.ivF.comp continuous_subtype_val
  have hqc : Qr (fun p : (Icc (0 : ℝ) T) × C => q p.1 p.2) :=
    hq.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.2, mem_univ _⟩)
  have hscalar : Qr (fun p : (Icc (0 : ℝ) T) × C =>
      (F.connection p.1).aF (X p.2)) :=
    F.bAa.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk (hX.comp continuous_snd))
      (fun p => ⟨p.1.2, mem_univ _⟩)
  obtain ⟨A0, hA0⟩ := isCompact_univ.bddAbove_image
    (hscalar.sub (continuous_const.mul hqc)).continuousOn
  let A := max 0 A0
  have hA : 0 ≤ A := le_max_left _ _
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) (z : C) :
      (F.connection t).aF (X z) - 2 * q t z ≤ A :=
    (hA0 ⟨(⟨t, ht⟩, z), mem_univ _, rfl⟩).trans (le_max_right _ _)
  let L : ℝ → C → ℝ := fun t z =>
    (F.connection t).agS (F.connection t).wX
      (X z) ![U z, V z, U z, V z]
  let Q : ℝ → C → ℝ := fun t z =>
    (F.connection t).aMV (X z) (U z) (V z) (U z) (V z)
  let H : ℝ → C → ℝ := fun t z =>
    -2 * (F.connection t).e4 (X z) (U z) (U z) * (F.metric t).inner (X z) (V z) (V z) -
      2 * (F.metric t).inner (X z) (U z) (U z) * (F.connection t).e4 (X z) (V z) (V z) +
      4 * (F.connection t).e4 (X z) (U z) (V z) * (F.metric t).inner (X z) (U z) (V z)
  let velocity : ℝ → C → ℝ := fun t z =>
    (L t z + Q t z) / G t z - R t z * H t z / (G t z) ^ 2
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) (z : C) :
      HasDerivWithinAt (fun s => q s z) (velocity t z) (Icc 0 T) t :=
    ib9 F t ht (X z) (U z) (V z) (hG t z)
  have ai4 (t : ℝ) (ht : t ∈ Ioc 0 T) (z : C)
      (oD : ∀ y : C, q t z ≤ q t y) (hbelow : q t z - c ≤ 0) :
      A * (q t z - c) ≤ velocity t z := by
    let m := q t z
    have jG := hcomplete t m oD
    have aag : (F.connection t).jW (X z) (U z) (V z) (U z) (V z) =
        m * aj1 (F.metric t) (X z) (U z) (V z) :=
      (div_mul_cancel₀ (R t z) (hG t z).ne').symm
    have ab7 : 0 ≤ L t z :=
      ykR (F.connection t)
        m hSopen jG (X z) z.2 (U z) (V z) aag
    have hshift : ∀ a b : Qc (𝓡 3) (X z),
        0 ≤ (F.connection t).jW (X z) a b a b +
          (-m) * aj1 (F.metric t) (X z) a b := by
      intro a b
      have h := jG (X z) z.2 a b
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
    by_cases hm : 0 ≤ m
    · have hscalar := lVY (F.connection t) (X z) m
        (jG (X z) z.2)
      have bFM : 0 ≤ (F.connection t).aF (X z) - 2 * m := by linarith
      exact (mul_nonpos_of_nonneg_of_nonpos hA hbelow).trans
        ((mul_nonneg hm bFM).trans aQ9)
    · have hb := hbound t ⟨ht.1.le, ht.2⟩ z
      have hmul := mul_le_mul_of_nonpos_left hb (le_of_not_ge hm)
      have hcA := mul_nonneg hA hc
      change A * (m - c) ≤ velocity t z
      nlinarith only [hmul, hcA, aQ9]
  have hpres := fMP (K := -A) hT
    (fun t z => q t z - c) velocity (hq.sub continuousOn_const)
    (fun t ht z => (hd t ht z).sub_const c)
    (fun t ht z hmin hbelow => by
      have hm : ∀ y : C, q t z ≤ q t y := by
        intro y
        have h := hmin y
        linarith
      simpa only [neg_neg] using ai4 t ht z hm hbelow)
    (fun z => sub_nonneg.mpr (hqi z))
  intro t ht
  exact hcomplete t c (fun z => sub_nonneg.mp (hpres t ht z))
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 12
open scoped ContDiff Topology
namespace PoincareMT.adY
open PoincareMT.aaI
theorem xfY (J0 : afh 3)
    (hJ0 : J0.1.IsInvertible) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧
      ∀ J : afh 3, ‖J - J0‖ < r →
        (∀ i j k l : Fin 3,
          |aY3 J (EuclideanSpace.basisFun (Fin 3) ℝ i)
              (EuclideanSpace.basisFun (Fin 3) ℝ j)
              (EuclideanSpace.basisFun (Fin 3) ℝ k)
              (EuclideanSpace.basisFun (Fin 3) ℝ l) -
            aY3 J0 (EuclideanSpace.basisFun (Fin 3) ℝ i)
              (EuclideanSpace.basisFun (Fin 3) ℝ j)
              (EuclideanSpace.basisFun (Fin 3) ℝ k)
              (EuclideanSpace.basisFun (Fin 3) ℝ l)| ≤ K * ‖J - J0‖) ∧
        (∀ i j : Fin 3,
          ‖aKk J (EuclideanSpace.basisFun (Fin 3) ℝ i)
              (EuclideanSpace.basisFun (Fin 3) ℝ j) -
            aKk J0 (EuclideanSpace.basisFun (Fin 3) ℝ i)
              (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ≤ K * ‖J - J0‖) := by
  classical
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let dQ : afh 3 →
      ((Fin 4 → Fin 3) → ℝ) × ((Fin 2 → Fin 3) → Qa ℝ (Fin 3)) :=
    fun J => (fun a => aY3 J (e (a 0)) (e (a 1)) (e (a 2)) (e (a 3)),
      fun a => aKk J (e (a 0)) (e (a 1)))
  have aaV : Qp ℝ ∞ dQ J0 :=
    (contDiffAt_pi.mpr fun a => d8l hJ0 _ _ _ _).prodMk
      (contDiffAt_pi.mpr fun a =>
        fUK hJ0 contDiffAt_const contDiffAt_const)
  obtain ⟨L, U, hU, zO⟩ :=
    (aaV.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r, hr, max (L : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro J hJ
  have hnorm : ‖dQ J - dQ J0‖ ≤ (L : ℝ) * ‖J - J0‖ := by
    simpa only [dist_eq_norm] using zO.dist_le_mul J
      (hball (show J ∈ Metric.ball J0 r by simpa only [Metric.mem_ball, dist_eq_norm] using hJ))
      J0 (hball (Metric.mem_ball_self hr))
  have hbound : ‖dQ J - dQ J0‖ ≤ max (L : ℝ) 1 * ‖J - J0‖ :=
    hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  constructor
  · intro i j k l
    have h := (norm_le_pi_norm (dQ J - dQ J0).1 ![i, j, k, l]).trans
      ((norm_fst_le (dQ J - dQ J0)).trans hbound)
    simpa [dQ, e] using h
  · intro i j
    have h := (norm_le_pi_norm (dQ J - dQ J0).2 ![i, j]).trans
      ((norm_snd_le (dQ J - dQ J0)).trans hbound)
    simpa [dQ, e] using h
end PoincareMT.adY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
variable {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qd (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qe (𝓡 3) ∞ (M k)] [∀ k, Qf (M k)]
  [∀ k, Qk (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
  [∀ k, SecondCountableTopology (M k)]
  {F : ℕ → uO.{u}} {T : ℕ → ℝ}
  (H : ∀ k, zX (F k) (T k) (M k))
  (Q : ∀ k, arM (H k))
  (x : ∀ k, ((Q k).extension.extended.slice (T k)).carrier)
  (hpos : ∀ k, 0 < ((Q k).extension.extended.connection (T k)).aF (x k))
  (hdiv : Tendsto (fun k =>
    ((Q k).extension.extended.connection (T k)).aF (x k)) atTop atTop)
theorem xVK
    (jo : kD.{u}) {K B : ℝ} {accuracy : ℕ → ℝ}
    (hK : 0 < K) (hB : 0 < B)
    (aix : ∀ k, (H k).r₀⁻¹ ^ 2 < K)
    (hconstant : ∀ k, (H k).awW = B)
    (horn : ∀ k, apt (Q k).extension (accuracy k))
    (hx : ∀ k, x k ∈ (horn k).carrier)
    (fq : ∀ k, ∀ y ∈ (horn k).aa4,
      ((Q k).extension.extended.connection (T k)).aF y ≤ K) :
    ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      ∀ y ∈ closure ((a10 H Q x hpos hdiv).aj2 k A),
        ∃ N : zS (Q k).extension.extended (T k) (accuracy k),
          N.center = y := by
  let S := a10 H Q x hpos hdiv
  intro A hA
  filter_upwards [gIW H Q x hpos hdiv jo
    hK hB aix hconstant horn hx fq (A + 1) (by linarith)] with k hk y hy
  let g := (S.flow k).metric (S.base k).1
  let : Bundle.RiemannianBundle
      (Qc (𝓡 3) : ((S.flow k).slice (S.base k).1).carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin 3))
      (Qc (𝓡 3) : ((S.flow k).slice (S.base k).1).carrier → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Qv ((S.flow k).slice (S.base k).1).carrier :=
    EMetricSpace.ofRiemannianMetric (𝓡 3) _
  have yT : 0 < Real.sqrt (S.scale k) := Real.sqrt_pos.mpr (S.aez k)
  have hr : 0 < (A + 1) / Real.sqrt (S.scale k) := div_pos (by linarith) yT
  have hclosure : closure (S.aj2 k A) ⊆
      {z | g.edist (S.base k).2 z ≤ ENNReal.ofReal (A / Real.sqrt (S.scale k))} := by
    apply closure_minimal
    · intro z hz
      exact (show g.edist (S.base k).2 z < ENNReal.ofReal (A / Real.sqrt (S.scale k))
        from hz).le
    · exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  have abo : y ∈ S.aj2 k (A + 1) :=
    (hclosure hy).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr
      ((div_lt_div_iff_of_pos_right yT).mpr (by linarith)))
  exact (horn k).cKc y (hk abo)
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped PoincareMT.dFs
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.M32
open PoincareMT.aaI
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
theorem lLA {n : ℕ}
    (g : RiemannianMetric n (E n)) (x : E n)
    (B : E n →ₗ[ℝ] E n →ₗ[ℝ] ℝ) :
    (∑ k, B (g.orthonormalBasis x k) (g.orthonormalBasis x k)) =
      ∑ i, ∑ j, g.aJA x i j *
        B (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  let C := B.toContinuousBilinearMap
  let T : E n →L[ℝ] E n := (g.jd x).inverse.comp C
  have htrace : LinearMap.trace ℝ (E n) T.toLinearMap =
      ∑ k, B (g.orthonormalBasis x k) (g.orthonormalBasis x k) := by
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : E n → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have ht := LinearMap.trace_eq_sum_inner
      (show TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x from T.toLinearMap)
      (g.orthonormalBasis x)
    refine ht.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    change g.inner x (g.orthonormalBasis x i)
      ((g.inner x).inverse (C (g.orthonormalBasis x i))) = _
    rw [g.symm, (g.akx x).self_apply_inverse]
    rfl
  rw [← htrace, LinearMap.trace_eq_matrix_trace ℝ
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  apply Finset.sum_congr rfl
  intro i _
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have ays : EuclideanSpace.proj i (T (e i)) =
      B (e i) ((g.inner x).inverse (EuclideanSpace.proj i)) := by
    calc
      _ = g.inner x ((g.inner x).inverse (EuclideanSpace.proj i)) (T (e i)) := by
        rw [(g.akx x).self_apply_inverse]
        rfl
      _ = g.inner x (T (e i)) ((g.inner x).inverse (EuclideanSpace.proj i)) := g.symm x _ _
      _ = _ := by
        change g.inner x ((g.inner x).inverse (C (e i)))
          ((g.inner x).inverse (EuclideanSpace.proj i)) = _
        rw [(g.akx x).self_apply_inverse]
        rfl
  have hexp := congrArg (B (e i))
    (e.toBasis.sum_repr ((g.inner x).inverse (EuclideanSpace.proj i)))
  simpa only [e, map_sum, map_smul, smul_eq_mul, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    RiemannianMetric.aJA, PiLp.proj_apply,
    ContinuousLinearMap.coe_coe] using ays.trans hexp.symm
noncomputable def fnS {n : ℕ} (J : afh n) : ℝ :=
  ∑ i, ∑ j, EuclideanSpace.proj j (J.1.inverse (EuclideanSpace.proj i)) *
    byo J (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ j)
theorem xTx {n : ℕ} {J : afh n}
    (hJ : J.1.IsInvertible) : Qp ℝ ∞ (@fnS n) J := by
  have hI : Qp ℝ ∞ (fun K : afh n => K.1.inverse) J :=
    hJ.contDiffAt_map_inverse.comp J contDiffAt_fst
  unfold fnS
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp J
    (hI.clm_apply contDiffAt_const)).mul (etz hJ _ _)
theorem xSH {n : ℕ}
    {g : RiemannianMetric n (E n)} (D : aO g) (x : E n) :
    fnS (aax g.jd x) =
      D.aF x := by
  rw [fnS]
  simp_rw [ePR D]
  exact (lLA g x (M13.a9V D x)).symm
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local instance : Ql (E₃ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qq ℝ (E₃ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : Ql (E₃ →L[ℝ] E₃ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qq ℝ (E₃ →L[ℝ] E₃ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private theorem xWx
    {J : Set ℝ} {L : akC.{u} J} {F : uO.{u}}
    {I : mO} {origin scale : ℝ} {U : Set L.rS.carrier}
    (e : abI F L.rS origin scale I.domain U)
    (hU : IsOpen U) (q : L.rS.carrier) (a b : Fin 3)
    {s : ℝ} (hs : s ∈ I.domain) {y : E₃}
    (hy : y ∈ (extChartAt (𝓡 3) q).target ∧ (extChartAt (𝓡 3) q).symm y ∈ U) :
    Qp ℝ ∞ (fun z => azQ e q a b (s, z)) y := by
  let W := (extChartAt (𝓡 3) q).target ∩ (extChartAt (𝓡 3) q).symm ⁻¹' U
  have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) hU
  have sO : Qw ℝ ∞
      (fun z => azQ e q a b (s, z)) W :=
    (pPz e hU q a b).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz => ⟨hs, hz⟩)
  exact sO.contDiffAt (hW.mem_nhds hy)
set_option backward.isDefEq.respectTransparency false in
private theorem xWy
    {J : Set ℝ} (L : akC.{u} J) (q : L.rS.carrier)
    (a b : Fin 3) {s : ℝ} (hs : s ∈ J) {y : E₃}
    (hy : y ∈ (extChartAt (𝓡 3) q).target) :
    Qp ℝ ∞ (fun z => d5.ahT L.carrier q
      (fun t x v w => (L.flow.metric t).inner x v w) a b (s, z)) y := by
  have hcoeff := l3a
    L.flow.smooth (isOpen_extChartAt_target q)
    (contMDiffOn_extChartAt_symm (n := ∞) q)
    (contDiff_id : ContDiff ℝ ∞ (fun t : ℝ => t)) (fun _ ht => ht)
  have hscalar := (hcoeff.clm_apply
    (contDiffOn_const (c := EuclideanSpace.basisFun (Fin 3) ℝ a))).clm_apply
      (contDiffOn_const (c := EuclideanSpace.basisFun (Fin 3) ℝ b))
  have sO := hscalar.comp (s := (extChartAt (𝓡 3) q).target)
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨hs, hz⟩)
  exact sO.contDiffAt ((isOpen_extChartAt_target q).mem_nhds hy)
private theorem xWz (d : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    (∑ i : Fin 3, ∑ j : Fin 3, d i j •
      (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)).smulRight
        (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ j)))
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      d a b := by
  simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_left]
set_option backward.isDefEq.respectTransparency false in
theorem xWA
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (q : G.limit.rS.carrier) (j m : ℕ)
    (K : Set (ℝ × E₃)) (hK : IsCompact K)
    (hdom : K ⊆ {z | z ∈ aXr G.limit q ∧
      (extChartAt (𝓡 3) q).symm z.2 ∈ G.exhaustion.space j})
    (eta : ℝ) (jh : 0 < eta) :
    let B : ℕ → ℝ → E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ := fun k s y =>
      ∑ a : Fin 3, ∑ b : Fin 3,
        (azQ (G.embedding k) q a b (s, y) -
          d5.ahT G.limit.carrier q
            (fun t x v w => (G.limit.flow.metric t).inner x v w) a b (s, y)) •
          (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ a)).smulRight
            (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ b))
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N,
      K ⊆ Icc (-G.exhaustion.time k) 0 ×ˢ (extChartAt (𝓡 3) q).target ∧
      ∀ z ∈ K, ContDiffAt ℝ ∞ (B k z.1) z.2 ∧
        ∀ r ≤ m, ‖iteratedFDeriv ℝ r (B k z.1) z.2‖ < eta := by
  classical
  dsimp only
  choose N hjN hN using fun r : Fin (m + 1) =>
    pPy G q j r K hK hdom (eta / 10) (by positivity)
  let N₀ : ℕ := ∑ r : Fin (m + 1), N r
  have hNN (r : Fin (m + 1)) : N r ≤ N₀ :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  refine ⟨N₀, (hjN 0).trans (hNN 0), fun k hk => ?_⟩
  refine ⟨(hN 0 k ((hNN 0).trans hk)).1, fun z hz => ?_⟩
  have bWP := (hN 0 k ((hNN 0).trans hk)).1 hz
  have irE := (hdom hz).1
  let Itime : mO := {
    domain := Icc (-G.exhaustion.time k) 0
    ordConnected := ordConnected_Icc
    nontrivial := ⟨-G.exhaustion.time k,
      ⟨le_rfl, neg_nonpos.mpr (G.exhaustion.af7 k).le⟩,
      0, ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩,
      (neg_lt_zero.mpr (G.exhaustion.af7 k)).ne⟩ }
  have hs (a b : Fin 3) : ContDiffAt ℝ ∞
      (fun y => azQ (G.embedding k) q a b (z.1, y)) z.2 :=
    xWx (I := Itime) (G.embedding k)
      (G.exhaustion.ak0 k) q a b bWP.1
      ⟨bWP.2, G.exhaustion.avu
        (((hjN 0).trans (hNN 0)).trans hk) (hdom hz).2⟩
  have hl (a b : Fin 3) : ContDiffAt ℝ ∞
      (fun y => d5.ahT G.limit.carrier q
        (fun t x v w => (G.limit.flow.metric t).inner x v w) a b (z.1, y)) z.2 :=
    xWy G.limit q a b irE.1 irE.2
  let d := fun y a b => azQ (G.embedding k) q a b (z.1, y) -
    d5.ahT G.limit.carrier q
      (fun t x v w => (G.limit.flow.metric t).inner x v w) a b (z.1, y)
  let B : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ := fun y =>
    ∑ a : Fin 3, ∑ b : Fin 3, d y a b •
      (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ a)).smulRight
        (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ b))
  have hB : ContDiffAt ℝ ∞ B z.2 :=
    ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      ((hs a b).sub (hl a b)).smul contDiffAt_const
  refine ⟨hB, fun r hr => ?_⟩
  let l : Fin (m + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  have hentry (a b : Fin 3) :
      ‖iteratedFDeriv ℝ r (fun y => B y
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) z.2‖ ≤
        eta / 10 := by
    have heq : (fun y => B y (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) = fun y => d y a b := by
      funext y
      exact xWz (d y) a b
    rw [heq]
    change ‖iteratedFDeriv ℝ r
      ((fun y => azQ (G.embedding k) q a b (z.1, y)) -
        (fun y => d5.ahT G.limit.carrier q
          (fun t x v w => (G.limit.flow.metric t).inner x v w) a b (z.1, y))) z.2‖ ≤ eta / 10
    rw [iteratedFDeriv_sub_apply ((hs a b).of_le (by exact_mod_cast le_top))
      ((hl a b).of_le (by exact_mod_cast le_top))]
    exact ((hN l k ((hNN l).trans hk)).2 a b z hz).le
  calc
    _ ≤ (3 : ℝ) * 3 * (eta / 10) :=
      aaI.es5
        (EuclideanSpace.basisFun (Fin 3) ℝ) hB r hentry
    _ < eta := by linarith
end PoincareMT.M32
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {S : aew.{u}} {J : Set ℝ}
theorem xSB
    (G : ab9 S J) (q : G.limit.carrier.carrier)
    {K : Set (Qa ℝ (Fin 3))} (hK : Qi K)
    (hKc : K ⊆ (extChartAt (𝓡 3) q).target) (a b : Fin 3) :
    TendstoUniformlyOn
      (fun k y => azQ (G.embedding k) q a b (0, y))
      (fun y => d5.ahT G.limit.carrier q
        (fun t x v w => (G.limit.flow.metric t).inner x v w) a b (0, y))
      atTop K := by
  have hc := (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc
  obtain ⟨j, hj⟩ := dFt G (hK.image_of_continuousOn hc)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hdom : ({0} ×ˢ K : Set (ℝ × Qa ℝ (Fin 3))) ⊆
      {p | p ∈ aXr G.limit q ∧
        (extChartAt (𝓡 3) q).symm p.2 ∈ G.exhaustion.space j} := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    have ht0 : t = 0 := ht
    subst t
    exact ⟨⟨G.limit.zero_mem, hKc hy⟩, hj (mem_image_of_mem _ hy)⟩
  obtain ⟨N, _, hN⟩ := G.aWC q j 0 ({0} ×ˢ K)
    (isCompact_singleton.prod hK) hdom ε hε
  filter_upwards [eventually_ge_atTop N] with k hk y hy
  have h := (hN k hk).2 a b (0, y) ⟨rfl, hy⟩
  rw [← dist_eq_norm, dist_iteratedFDerivWithin_zero] at h
  exact (dist_comm _ _).trans_lt h
private noncomputable def pPs (G : ab9 S J)
    (q : G.limit.carrier.carrier) (k : ℕ) (y : Qa ℝ (Fin 3)) :
    Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ := by
  let c := extChartAt (𝓡 3) q
  let : Ql (Qc (𝓡 3) (c.symm y)) := by
    unfold TangentSpace; infer_instance
  let : Qq ℝ (Qc (𝓡 3) (c.symm y)) := by
    unfold TangentSpace; infer_instance
  let A : Qa ℝ (Fin 3) →L[ℝ] Qc (𝓡 3) (c.symm y) :=
    mfderiv (𝓡 3) (𝓡 3) c.symm y
  exact ContinuousLinearMap.bilinearComp
    (E := Qc (𝓡 3) (c.symm y)) (F := Qc (𝓡 3) (c.symm y)) (G := ℝ)
    (E' := Qa ℝ (Fin 3)) (F' := Qa ℝ (Fin 3))
    (gIX G k (c.symm y)) A A
private theorem xSC (G : ab9 S J)
    (q : G.limit.carrier.carrier) (k : ℕ) (y : Qa ℝ (Fin 3))
    (a b : Fin 3) :
    pPs G q k y (EuclideanSpace.basisFun (Fin 3) ℝ a)
      (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      azQ (G.embedding k) q a b (0, y) := by
  have hzero : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  simp only [azQ, hzero, dif_pos]
  rfl
private theorem xSD
    (G : ab9 S J) (q : G.limit.carrier.carrier)
    {K : Set (Qa ℝ (Fin 3))} (hK : Qi K)
    (hKc : K ⊆ (extChartAt (𝓡 3) q).target) :
    TendstoUniformlyOn (pPs G q)
      ((G.limit.flow.metric 0).c7 (extChartAt (𝓡 3) q).symm)
      atTop K := by
  apply Poincare.Analysis.Calculus.jVM
  intro a b
  simp only [xSC]
  exact xSB G q hK hKc a b
private theorem xSE
    (G : ab9 S J) (q : G.limit.carrier.carrier)
    {K : Set (Qa ℝ (Fin 3))} (hK : Qi K)
    (hKc : K ⊆ (extChartAt (𝓡 3) q).target) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x : G.limit.carrier.carrier,
      x ∈ (extChartAt (𝓡 3) q).source → extChartAt (𝓡 3) q x ∈ K →
      ∀ v w : Qc (𝓡 3) x,
        (G.limit.flow.metric 0).inner x v v ≤ 1 →
        (G.limit.flow.metric 0).inner x w w ≤ 1 →
        |gIX G k x v w - (G.limit.flow.metric 0).inner x v w| < ε := by
  let c := extChartAt (𝓡 3) q
  let g := G.limit.flow.metric 0
  have hpos : ∀ y ∈ K, ∀ v : Qa ℝ (Fin 3), v ≠ 0 →
      0 < g.c7 c.symm y v v := by
    intro y hy v hv
    apply g.pos
    intro hzero
    have hi := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (hKc hy)
    have h := congrArg (fun A => A v) hi
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
      ContinuousLinearMap.comp_apply] at h
    change mfderiv (𝓡 3) (𝓡 3) c (c.symm y)
      (mfderiv (𝓡 3) (𝓡 3) c.symm y v) = v at h
    erw [hzero, map_zero] at h
    exact hv h.symm
  have hbound := nYm hK
    ((g.apf q).continuousOn.mono hKc) hpos
    (xSD G q hK hKc) hε
  filter_upwards [hbound] with k hk x hx hxK v w hv hw
  let A := mfderiv (𝓡 3) (𝓡 3) c x
  have hi (z : Qc (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) c.symm (c x) (A z) = z := by
    have h := congrArg (fun B => B z)
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx)
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
      ContinuousLinearMap.comp_apply] at h
    exact h
  have hval (z z' : Qc (𝓡 3) x) :
      g.c7 c.symm (c x) (A z) (A z') = g.inner x z z' := by
    change g.inner (c.symm (c x)) _ _ = _
    erw [hi z, hi z', c.left_inv hx]
  have h := hk (c x) hxK (A v) (A w) ((hval v v).symm ▸ hv)
    ((hval w w).symm ▸ hw)
  rw [hval v w] at h
  change |gIX G k (c.symm (c x))
    (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) (A v))
    (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) (A w)) - g.inner x v w| < ε at h
  erw [hi v, hi w, c.left_inv hx] at h
  exact h
theorem xSF
    (G : ab9 S J)
    {K : Set G.limit.carrier.carrier} (hK : Qi K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v w : Qc (𝓡 3) x,
      (G.limit.flow.metric 0).inner x v v ≤ 1 →
      (G.limit.flow.metric 0).inner x w w ≤ 1 →
      |gIX G k x v w - (G.limit.flow.metric 0).inner x v w| < ε := by
  apply hK.induction_on
      (p := fun A => ∀ᶠ k in atTop, ∀ x ∈ A, ∀ v w : Qc (𝓡 3) x,
        (G.limit.flow.metric 0).inner x v v ≤ 1 →
        (G.limit.flow.metric 0).inner x w w ≤ 1 →
        |gIX G k x v w - (G.limit.flow.metric 0).inner x v w| < ε)
  · exact Eventually.of_forall (by simp)
  · intro A B hAB hB
    exact hB.mono fun k hk x hx => hk x (hAB hx)
  · intro A B hA hB
    filter_upwards [hA, hB] with k hkA hkB x hx
    exact hx.elim (hkA x) (hkB x)
  · intro q _
    let c := extChartAt (𝓡 3) q
    obtain ⟨r, hr, hrc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds (mem_extChartAt_target q))
    let V := c.source ∩ c ⁻¹' Metric.ball (c q) r
    have hV : V ∈ 𝓝 q := inter_mem (extChartAt_source_mem_nhds q)
      ((continuousAt_extChartAt q).preimage_mem_nhds (Metric.ball_mem_nhds (c q) hr))
    refine ⟨V, mem_nhdsWithin_of_mem_nhds hV, ?_⟩
    filter_upwards [xSE G q
      (isCompact_closedBall (c q) r) hrc hε] with k hk x hx
    exact hk x hx.1 (Metric.ball_subset_closedBall hx.2)
theorem pPt
    (G : ab9 S J)
    {K : Set G.limit.carrier.carrier} (hK : Qi K) {C : ℝ} (hC : 1 < C) :
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v : Qc (𝓡 3) x,
      (exF G k).cV (aYe G k x)
        (mfderiv (𝓡 3) (𝓡 3) (aYe G k) x v) ≤
        C * (G.limit.flow.metric 0).cV x v ∧
      (G.limit.flow.metric 0).cV x v ≤
        C * (exF G k).cV (aYe G k x)
          (mfderiv (𝓡 3) (𝓡 3) (aYe G k) x v) := by
  have hε : 0 < (C - 1) / C := div_pos (sub_pos.mpr hC) (zero_lt_one.trans hC)
  filter_upwards [xSF G hK hε] with k hk x hx v
  apply (G.limit.flow.metric 0).jMc
    (exF G k) (aYe G k) hC
  intro w hw
  have hwu : (G.limit.flow.metric 0).inner x w w ≤ 1 := Real.sqrt_le_one.mp hw
  rw [← xSG]
  exact (hk x hx w w hwu hwu).le
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {S : aew.{u}} {J : Set ℝ}
private theorem xSJ
    (G : ab9 S J) (k : ℕ) (t : ℝ)
    (ht : t ∈ Icc (-G.exhaustion.time k) 0)
    (q : G.limit.carrier.carrier) (y : Qa ℝ (Fin 3))
    (hy : y ∈ (extChartAt (𝓡 3) q).target)
    (oD : (extChartAt (𝓡 3) q).symm y ∈ G.exhaustion.space k)
    (a b : Fin 3) :
    (ac3 ((S.flow (G.subsequence k)).metric
      ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k)))
      (S.scale (G.subsequence k)) (S.aez (G.subsequence k))).c7
        ((G.embedding k).forward t ht ∘ (extChartAt (𝓡 3) q).symm) y
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      azQ (G.embedding k) q a b (t, y) := by
  have hf := ((G.embedding k).aa6 t ht).contMDiffAt
    ((G.exhaustion.ak0 k).mem_nhds oD)
  have hc := (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hy)
  have hd := mfderiv_comp y (hf.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))
  simp only [azQ, ht, dif_pos]
  change (ac3 _ _ (S.aez (G.subsequence k))).inner _
    (mfderiv (𝓡 3) (𝓡 3)
      ((G.embedding k).forward t ht ∘ (extChartAt (𝓡 3) q).symm) y _)
    (mfderiv (𝓡 3) (𝓡 3)
      ((G.embedding k).forward t ht ∘ (extChartAt (𝓡 3) q).symm) y _) = _
  rw [hd, a0l]
  rfl
theorem l3b
    (G : ab9 S J) {t : ℝ} (ht : t ∈ J)
    (q : G.limit.carrier.carrier) {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hKc : K ⊆ (extChartAt (𝓡 3) q).target)
    (sigma : ℕ → ℕ) (oO : Tendsto sigma atTop atTop)
    (htime : ∀ i, t ∈ Icc (-G.exhaustion.time (sigma i)) 0)
    (r : ℕ) (a b : Fin 3) :
    let gk := fun i => ac3
      ((S.flow (G.subsequence (sigma i))).metric
        ((S.base (G.subsequence (sigma i))).1 + t / S.scale (G.subsequence (sigma i))))
      (S.scale (G.subsequence (sigma i))) (S.aez (G.subsequence (sigma i)))
    let phi := fun i => (G.embedding (sigma i)).forward t (htime i) ∘
      (extChartAt (𝓡 3) q).symm
    TendstoUniformlyOn
      (fun i y => iteratedFDeriv ℝ r (fun z => (gk i).c7 (phi i) z
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) y)
      (fun y => iteratedFDeriv ℝ r
        (fun z => (G.limit.flow.metric t).c7 (extChartAt (𝓡 3) q).symm z
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) y)
      atTop K := by
  dsimp only
  have hc := (continuousOn_extChartAt_symm q).mono hKc
  obtain ⟨j, hj⟩ := dFt G (hK.image_of_continuousOn hc)
  have hdom : ({t} ×ˢ K : Set (ℝ × EuclideanSpace ℝ (Fin 3))) ⊆
      {z | z ∈ aXr G.limit q ∧
        (extChartAt (𝓡 3) q).symm z.2 ∈ G.exhaustion.space j} := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    have hst : s = t := hs
    subst s
    exact ⟨⟨ht, hKc hy⟩, hj (mem_image_of_mem _ hy)⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  obtain ⟨N, hjN, hN⟩ := pPy G q j r ({t} ×ˢ K)
    (isCompact_singleton.prod hK) hdom epsilon hepsilon
  filter_upwards [oO.eventually (eventually_ge_atTop N)] with i hi y hy
  have oD : (extChartAt (𝓡 3) q).symm y ∈ G.exhaustion.space (sigma i) :=
    G.exhaustion.avu (hjN.trans hi) (hj (mem_image_of_mem _ hy))
  have hopen : IsOpen ((extChartAt (𝓡 3) q).target ∩
      (extChartAt (𝓡 3) q).symm ⁻¹' G.exhaustion.space (sigma i)) :=
    (continuousOn_extChartAt_symm q).isOpen_inter_preimage
      (isOpen_extChartAt_target q) (G.exhaustion.ak0 (sigma i))
  have heq : (fun z => (ac3
      ((S.flow (G.subsequence (sigma i))).metric
        ((S.base (G.subsequence (sigma i))).1 + t / S.scale (G.subsequence (sigma i))))
      (S.scale (G.subsequence (sigma i)))
      (S.aez (G.subsequence (sigma i)))).c7
        ((G.embedding (sigma i)).forward t (htime i) ∘ (extChartAt (𝓡 3) q).symm) z
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b))
      =ᶠ[𝓝 y] fun z => azQ (G.embedding (sigma i)) q a b (t, z) := by
    filter_upwards [hopen.mem_nhds ⟨hKc hy, oD⟩] with z hz
    exact xSJ G (sigma i) t (htime i) q z hz.1 hz.2 a b
  rw [(heq.iteratedFDeriv ℝ r).eq_of_nhds]
  have h := (hN (sigma i) hi).2 a b (t, y) ⟨rfl, hy⟩
  rw [dist_comm, dist_eq_norm]
  exact h
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.M32
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
def exJ (q : aZ) (a : ℝ) : Set aZ :=
  (chartAt (Qa ℝ (Fin 2)) q).symm '' Metric.ball 0 a
def c22 : ℝ :=
  (volume (Metric.ball (0 : Qa ℝ (Fin 2)) 1)).toReal
theorem jVV : 0 < c22 := by
  exact ENNReal.toReal_pos
    (Metric.measure_ball_pos volume _ (by norm_num : (0 : ℝ) < 1)).ne'
    measure_ball_lt_top.ne
theorem pQl (q : aZ) (a : ℝ) : IsOpen (exJ q a) := by
  apply (chartAt (Qa ℝ (Fin 2)) q).symm.isOpen_image_of_subset_source
    Metric.isOpen_ball
  simpa only [OpenPartialHomeomorph.symm_source, bVK] using
    (subset_univ (Metric.ball (0 : Qa ℝ (Fin 2)) a))
theorem pQm (q : aZ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ENNReal.ofReal (c22 * a ^ 2 / 2) ≤
      fks (exJ q a) := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let e := c.symm.restrOpen (Metric.ball 0 1) Metric.isOpen_ball
  let g := RiemannianMetric.aFI 2
  let h := ady 2
  have he : Qg (𝓡 2) (𝓡 2) 1 e e.source :=
    ((cer q).of_le (by simp)).contMDiffOn
  have hei : Qg (𝓡 2) (𝓡 2) 1 e.symm e.target :=
    ((contMDiffOn_chart (I := 𝓡 2) (x := q) (n := (∞ : ℕ∞ω))).of_le (by simp)).mono
      (fun _ hx => hx.1)
  have hD : e.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨he.mdifferentiableOn one_ne_zero, hei.mdifferentiableOn one_ne_zero⟩
  have hnorm : ∀ x ∈ e.source, ∀ v : Qc (𝓡 2) x,
      g.cV x v ≤ 2 * h.cV (e x) (mfderiv (𝓡 2) (𝓡 2) e x v) := by
    intro x hx v
    have hxnorm : ‖x‖ ≤ 1 := by
      simpa only [dist_zero_right] using (show dist x 0 < 1 from hx.2).le
    have hl := (glA q hxnorm v).1
    change (16 / (1 ^ 2 + 4) ^ 2) * ‖v‖ ^ 2 ≤
      h.inner (e x) (mfderiv (𝓡 2) (𝓡 2) e x v)
        (mfderiv (𝓡 2) (𝓡 2) e x v) at hl
    have hsq : ‖v‖ ^ 2 ≤ 4 * h.inner (e x)
        (mfderiv (𝓡 2) (𝓡 2) e x v) (mfderiv (𝓡 2) (𝓡 2) e x v) := by
      norm_num at hl
      nlinarith [sq_nonneg ‖v‖]
    have hs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hs
    have hs4 : Real.sqrt (4 : ℝ) = 2 := by
      convert Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num) using 1
      norm_num
    rw [hs4] at hs
    exact (RiemannianMetric.dMG x
      (v : Qa ℝ (Fin 2))).trans_le hs
  have yQ := g.cGW h e hD (V := e.source) Subset.rfl hnorm
  have dx4 : ∀ z ∈ e.target, ∀ v : Qc (𝓡 2) z,
      g.cV (e.symm z) (mfderiv (𝓡 2) (𝓡 2) e.symm z v) ≤
        2 * h.cV z v := by
    simpa only [e.image_source_eq_target] using yQ
  have hsub : Metric.ball (0 : Qa ℝ (Fin 2)) a ⊆ e.source := by
    intro x hx
    exact ⟨by simp [c, bVK], Metric.ball_subset_ball ha1 hx⟩
  have hvol := g.joa h e hei
    (by norm_num : (0 : ℝ) < 2) dx4 Metric.isOpen_ball.measurableSet hsub
  have jg : volume (Metric.ball (0 : Qa ℝ (Fin 2)) a) =
      ENNReal.ofReal (c22 * a ^ 2) := by
    have hmul := Measure.addHaar_ball_mul_of_pos
      (volume : Measure (Qa ℝ (Fin 2))) 0 ha (1 : ℝ)
    norm_num only [mul_one, finrank_euclideanSpace, Fintype.card_fin] at hmul
    rw [hmul, ENNReal.ofReal_mul jVV.le,
      ENNReal.ofReal_pow ha.le, c22,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    exact mul_comm _ _
  have hv : ENNReal.ofReal (c22 * a ^ 2) ≤
      4 * h.e6 (exJ q a) := by
    simpa only [g, RiemannianMetric.d3F, jg,
      ENNReal.ofReal_ofNat, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num, e,
      OpenPartialHomeomorph.coe_restrOpen, c, exJ] using hvol
  have oq : fks (exJ q a) =
      2 * h.e6 (exJ q a) := by
    unfold fks
    rw [djz, Measure.smul_apply, smul_eq_mul,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]
    norm_num only [ENNReal.ofReal_ofNat]
    rfl
  rw [oq, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num only [ENNReal.ofReal_ofNat]
  apply (ENNReal.div_le_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mpr
  convert hv using 1
  ring
end PoincareMT.M32
end
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.bF2
theorem x3K {a : ℝ} (ha : 1 ≤ a)
    {r : ℕ} (i : Fin r → Fin 3) : chZ a i ≤ a ^ r := by
  calc
    chZ a i ≤ ∏ _ : Fin r, a := by
      apply Finset.prod_le_prod
      · intro k _
        simp only [c3a]
        split <;> linarith
      · intro k _
        simp only [c3a]
        split <;> linarith
    _ = a ^ r := by simp
theorem x3L {a u : ℝ} (ha : 1 ≤ a) (hu : u < 1)
    (q : aZ) (p : n6) {r : ℕ}
    (A : (Fin r → Fin 3) → ℝ) :
    akP u (chartAt (Qa ℝ (Fin 2)) q) p
        (fun i => chZ a i * A i) ≤
      (a ^ r) ^ 2 *
        akP u (chartAt (Qa ℝ (Fin 2)) q) p A := by
  rw [aho.ddU hu.ne,
    aho.ddU hu.ne, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hw := pS8 (show 0 ≤ a by linarith) i
  have hwp := x3K ha i
  have hsq : (chZ a i * A i) ^ 2 ≤ (a ^ r) ^ 2 * (A i) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right
      (show (chZ a i) ^ 2 ≤ (a ^ r) ^ 2 by nlinarith) (sq_nonneg (A i))
    nlinarith
  have aiL : 0 ≤ ∏ k, aho.cvh u p (i k) :=
    Finset.prod_nonneg (fun k _ => (aho.jWH hu p (i k)).le)
  have hh := mul_le_mul_of_nonneg_left hsq aiL
  nlinarith only [hh]
theorem x3M (a s : ℝ) {u : ℝ} (hu : u ≠ 1)
    (q : aZ) (p : n6) {r : ℕ}
    (A : (Fin r → Fin 3) → ℝ) :
    akP u (chartAt (Qa ℝ (Fin 2)) q)
        (coordinates a s p) A =
      akP u (chartAt (Qa ℝ (Fin 2)) q) p A := by
  rw [aho.ddU hu,
    aho.ddU hu]
  rfl
theorem x3N {c a : ℝ} (hca : c * a ^ 2 = 1) (k : ℕ) :
    c ^ 2 * (a ^ (2 + k)) ^ 2 = (a ^ 2) ^ k := by
  calc
    c ^ 2 * (a ^ (2 + k)) ^ 2 = (c * a ^ 2) ^ 2 * (a ^ 2) ^ k := by
      simp only [pow_add, mul_pow, ← pow_mul]
      rw [Nat.mul_comm k 2]
      ring
    _ = (a ^ 2) ^ k := by rw [hca]; simp
theorem x3O {c a b : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hca : c * a ^ 2 = 1) (k : ℕ)
    (cGi : b ≤ 1 - (k : ℝ) * (1 - c)) :
    c ^ 2 * (a ^ (2 + k)) ^ 2 ≤ b⁻¹ := by
  rw [x3N hca]
  have afkN := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ c by linarith) k
  have nW : b ≤ c ^ k := by nlinarith
  have heq : c ^ k * (a ^ 2) ^ k = 1 := by rw [← mul_pow, hca, one_pow]
  have hn : 0 ≤ (a ^ 2) ^ k := pow_nonneg (sq_nonneg a) k
  rw [← one_div]
  apply (le_div_iff₀ hb).2
  nlinarith [mul_le_mul_of_nonneg_right nW hn]
theorem x3P {ε c a : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hcε : 1 - c ≤ ε / 2)
    (hca : c * a ^ 2 = 1) {k : ℕ} (hk : k ≤ ⌊(2 * ε)⁻¹⌋₊) :
    c ^ 2 * (a ^ (2 + k)) ^ 2 ≤ 4 / 3 := by
  have hk' : (k : ℝ) ≤ (2 * ε)⁻¹ :=
    (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
  have hke : (k : ℝ) * ε ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_right hk' hε.le
    have heq : (2 * ε)⁻¹ * ε = (1 / 2 : ℝ) := by field_simp
    rwa [heq] at hh
  have hkc := mul_le_mul_of_nonneg_left hcε (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have cGi : (3 / 4 : ℝ) ≤ 1 - (k : ℝ) * (1 - c) := by nlinarith
  simpa using x3O hc
    (by norm_num : (0 : ℝ) < 3 / 4) hca k cGi
theorem x3Q {ε c a : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hcε : 1 - c ≤ ε / 2)
    (ha : 1 ≤ a) (hca : c * a ^ 2 = 1) (s : ℝ)
    (B : abl)
    (hB : ∀ (z : e8) (c d : ℝ) (v w : aiK z),
      B z (c • v) (d • w) = c * d * B z v w)
    (order : ℕ) (horder : order ≤ ⌊(2 * ε)⁻¹⌋₊) (z : e8) :
    ah1 0 (fob c a s B) order z ≤
      (4 / 3) * ah1 0 B order (space a s z) := by
  unfold ah1
  dsimp only [space]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [l5u c a s (by linarith : a ≠ 0) B hB]
  rw [aho.l5v (by norm_num : (0 : ℝ) ≠ 1)]
  let q := chartAt (Qa ℝ (Fin 2)) z.1
  let p : n6 := (q z.1, z.2)
  let A := abt 0 q B k (coordinates a s p)
  have hexp := x3L ha (by norm_num : (0 : ℝ) < 1) z.1 p A
  have aUe := x3P hε hc hcε hca
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans horder)
  have hn : 0 ≤ akP 0 q p A := by
    rw [aho.ddU (by norm_num : (0 : ℝ) ≠ 1)]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg
      (Finset.prod_nonneg (fun j _ =>
        (aho.jWH (by norm_num : (0 : ℝ) < 1) p (i j)).le))
      (sq_nonneg _))
  change _ ≤ (4 / 3) * akP 0 q (coordinates a s p) A
  rw [x3M a s (by norm_num : (0 : ℝ) ≠ 1)]
  exact (mul_le_mul_of_nonneg_left hexp (sq_nonneg c)).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right aUe hn)
theorem x3R {ε δ c a : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hcε : 1 - c ≤ ε / 2)
    (ha : 1 ≤ a) (hca : c * a ^ 2 = 1) (s : ℝ)
    (B : abl) (hB : akJ ε B)
    (bJa : ∀ (z : e8) (c d : ℝ) (v w : aiK z),
      B z (c • v) (d • w) = c * d * B z v w)
    (hsub : MapsTo (fun t : ℝ => a * t + s)
      (Ioo (-δ⁻¹) δ⁻¹) (Ioo (-ε⁻¹) ε⁻¹))
    (order : ℕ) (horder : order ≤ ⌊(2 * ε)⁻¹⌋₊)
    (z : e8) (hz : z.2 ∈ Ioo (-δ⁻¹) δ⁻¹)
    {θ : ℝ} (hθ : 0 < θ) :
    θ * ah1 0 (fun z v w => c * pullback a s B z v w)
        order z ≤
      θ * (1 + θ) * (2 * (c - 1) ^ 2) +
        (1 + θ) * (4 / 3) * ah1 0 B order (space a s z) := by
  have hs := jWI c a s hB bJa hsub
  have hm : akJ δ
      (fun z v w => c * pullback a s (ada 0) z v w) := by
    rw [l5w hca]
    intro q i j
    exact (a22 _ q i j).contDiffOn
  have heq : bmS.cJc 0
      (fun z v w => c * pullback a s B z v w)
      (fun z v w => c * pullback a s (ada 0) z v w) =
        fob c a s B := by
    funext z v w
    dsimp only [bmS.cJc, fob]
    ring
  have hh := bmS.fjZ
    (by norm_num : (0 : ℝ) < 1) _ _ hs hm order z hz hθ
  rw [heq, pS9 hca (by norm_num : (0 : ℝ) ≠ 1)] at hh
  simp only [sub_zero, mul_one, div_one] at hh
  apply hh.trans
  apply add_le_add_right
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (x3Q hε hc hcε ha hca s B bJa order horder z)
    (show 0 ≤ 1 + θ by linarith)
theorem x3S {ε c a : ℝ} (hε : 0 < ε)
    (hc : 0 < c) (hcone : c ≤ 1) (hcε : 1 - c ≤ ε / 2)
    (ha : 1 ≤ a) (hca : c * a ^ 2 = 1) (s : ℝ)
    (B : abl) (hB : acF ε 0 B)
    (bJa : ∀ (z : e8) (c d : ℝ) (v w : aiK z),
      B z (c • v) (d • w) = c * d * B z v w)
    (hsub : MapsTo (fun t : ℝ => a * t + s)
      (Ioo (-(2 * ε)⁻¹) (2 * ε)⁻¹) (Ioo (-ε⁻¹) ε⁻¹)) :
    acF (2 * ε) 0 (fun z v w => c * pullback a s B z v w) := by
  refine ⟨jWI c a s hB.1 bJa hsub,
    (7 / 2) * ε ^ 2, by nlinarith [sq_pos_of_pos hε], ?_⟩
  intro z hz
  have horder : ⌊(2 * ε)⁻¹⌋₊ ≤ ⌊ε⁻¹⌋₊ :=
    Nat.floor_mono ((inv_le_inv₀ (by positivity) hε).2 (by linarith))
  have hold : ah1 0 B ⌊(2 * ε)⁻¹⌋₊ (space a s z) ≤ ε ^ 2 :=
    (aEd.dDj (by norm_num) B _ horder).trans
      ((hB.2.choose_spec.2 _ (hsub hz)).trans hB.2.choose_spec.1.le)
  have aqO := x3R hε hc hcε ha hca s
    B hB.1 bJa hsub ⌊(2 * ε)⁻¹⌋₊ le_rfl z hz (by norm_num : (0 : ℝ) < 2)
  have cQ : (c - 1) ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith
  nlinarith
theorem v7R {ε c a : ℝ}
    (hε : 0 < ε) (au7 : ε ≤ 1 / 200) (hc : 0 < c)
    (hcε : |c - 1| ≤ ε / 2) (ha : 0 < a) (hca : c * a ^ 2 = 1) (s : ℝ)
    (B : abl) (hB : acF ε 0 B)
    (bJa : ∀ (z : e8) (c d : ℝ) (v w : aiK z),
      B z (c • v) (d • w) = c * d * B z v w)
    (hsub : MapsTo (fun t : ℝ => a * t + s)
      (Ioo (-(2 * ε)⁻¹) (2 * ε)⁻¹) (Ioo (-ε⁻¹) ε⁻¹)) :
    acF (2 * ε) 0 (fun z v w => c * pullback a s B z v w) := by
  obtain ⟨nW, tW⟩ := abs_le.mp hcε
  rcases le_total 1 c with hcone | hcone
  · have bTa : a ≤ 1 := by nlinarith [sq_nonneg (a - 1)]
    refine ⟨jWI c a s hB.1 bJa hsub,
      (7 / 2) * ε ^ 2, by nlinarith [sq_pos_of_pos hε], ?_⟩
    intro z hz
    have horder : ⌊(2 * ε)⁻¹⌋₊ ≤ ⌊ε⁻¹⌋₊ :=
      Nat.floor_mono ((inv_le_inv₀ (by positivity) hε).2 (by linarith))
    have hold : ah1 0 B ⌊(2 * ε)⁻¹⌋₊ (space a s z) ≤ ε ^ 2 :=
      (aEd.dDj (by norm_num) B _ horder).trans
        ((hB.2.choose_spec.2 _ (hsub hz)).trans hB.2.choose_spec.1.le)
    have aqO := x3T ha bTa hca s B hB.1 bJa
      hsub ⌊(2 * ε)⁻¹⌋₊ z hz (by norm_num : (0 : ℝ) < 2)
    have cQ : (c - 1) ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith
    have aNQ : c ≤ 11 / 10 := by linarith
    have hscalar : c ^ 2 ≤ (121 / 100 : ℝ) := by nlinarith
    have aUe := (mul_le_mul_of_nonneg_left hold (sq_nonneg c)).trans
      (mul_le_mul_of_nonneg_right hscalar (sq_nonneg ε))
    nlinarith
  · have bTa : 1 ≤ a := by nlinarith [sq_nonneg (a - 1)]
    exact x3S hε hc hcone (by linarith) bTa hca
      s B hB bJa hsub
end PoincareMT.bF2
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 10
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
noncomputable section
namespace PoincareMT.d9
variable {X : Type u} {Y : Type v}
  [Qb X] [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
  [Qb Y] [Qd (Qa ℝ (Fin 3)) Y] [Qe (𝓡 3) ∞ Y]
  {g : RiemannianMetric 3 X} {h : RiemannianMetric 3 Y}
  (N : d9 h) (D : aO g)
  {e : X → Y} {k : Y → X}
  (he : Topology.IsOpenEmbedding e) (hes : Qj (𝓡 3) (𝓡 3) ∞ e)
  (hks : Qg (𝓡 3) (𝓡 3) ∞ k N.carrier)
  (hleft : Function.LeftInverse k e) (hright : LeftInvOn e k N.carrier)
  (d7 : ∀ x (v w : Qc (𝓡 3) x),
    h.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) = g.inner x v w)
def l50 : (e ⁻¹' N.carrier) ≃ₜ N.carrier :=
  he.isEmbedding.homeomorphOfSubsetRange (fun y hy => ⟨k y, hright hy⟩)
omit [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X] in
theorem l51 (y : N.carrier) :
    ((N.l50 he hright).symm y : X) = k y := by
  apply he.injective
  rw [hright y.property]
  exact congrArg Subtype.val ((N.l50 he hright).apply_symm_apply y)
include hks in
omit [Qe (𝓡 3) ∞ X] in
theorem pT0 :
    Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k ∘ N.cO)
      (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :=
  hks.comp N.acz (fun _ hz => N.acj hz)
include hes hks hright d7 in
theorem x6G (z : e8)
    (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v w : aiK z) :
    oP g (k ∘ N.cO) z v w =
      oP h N.cO z v w := by
  let f := k ∘ N.cO
  have hz' : z ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := ⟨mem_univ _, hz⟩
  have hf := ((N.pT0 hks).contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz')).mdifferentiableAt (by simp)
  have hlocal : e ∘ f =ᶠ[𝓝 z] N.cO := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds hz'] with y hy
    exact hright (N.acj hy)
  have hd := (mfderiv_comp z ((hes _).mdifferentiableAt (by simp)) hf).symm.trans hlocal.mfderiv_eq
  unfold oP
  rw [← d7]
  have hv (a : aiK z) :
      mfderiv (𝓡 3) (𝓡 3) e (f z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z a) =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z a :=
    congrArg (fun A => A a) hd
  rw [hv v, hv w]
  exact congrArg (fun y : Y => h.inner y
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z w)) hlocal.self_of_nhds
def foj : d9 g := by
  let eU := N.l50 he hright
  have hcenter : N.center ∈ N.carrier := N.abQ N.aay
  have hscalar : D.aF (k N.center) = N.connection.aF N.center := by
    have hh := D.av9 N.connection isOpen_univ
      hes.contMDiffOn (fun x _ v w => (d7 x v w).symm) (mem_univ (k N.center))
    rw [hright hcenter] at hh
    exact hh
  exact {
    epsilon := N.epsilon
    epsilon_pos := N.epsilon_pos
    aiJ := N.aiJ
    scale := N.scale
    iO := N.iO
    center := k N.center
    connection := D
    aiy := hscalar.symm ▸ N.aiy
    aye := by rw [hscalar]; exact N.aye
    carrier := e ⁻¹' N.carrier
    rO := N.rO.preimage he.continuous
    coordinate := N.coordinate.trans eU.symm
    cO := k ∘ N.cO
    cO_eq := by
      intro z
      change (eU.symm (N.coordinate z) : X) = k (N.cO (z.1, z.2))
      rw [N.l51 he hright, N.cO_eq]
    acz := N.pT0 hks
    dD := N.dD ∘ e
    aa3 := fun x hx => N.aa3 (e x) hx
    dD_left := by
      intro z
      change N.dD (e (eU.symm (N.coordinate z))) = _
      rw [N.l51 he hright, hright (N.coordinate z).property]
      exact N.dD_left z
    dD_right := by
      intro x hx
      apply Subtype.ext
      change (eU.symm (N.coordinate _ ) : X) = x
      dsimp only [Function.comp_apply]
      rw [N.dD_right (e x) hx,
        N.l51 he hright]
      exact hleft x
    afX := N.afX.comp hes.contMDiffOn (fun _ hx => hx)
    lK := e ⁻¹' N.lK
    amF := by
      ext x
      change e x ∈ N.lK ↔ x ∈ (k ∘ N.cO) '' (univ ×ˢ {0})
      rw [N.amF]
      constructor
      · rintro ⟨z, hz, hzx⟩
        exact ⟨z, hz, by change k (N.cO z) = x; rw [hzx, hleft x]⟩
      · rintro ⟨z, hz, rfl⟩
        refine ⟨z, hz, ?_⟩
        exact (hright (N.abQ (N.amF ▸ mem_image_of_mem _ hz))).symm
    aay := by
      change e (k N.center) ∈ N.lK
      rw [hright hcenter]
      exact N.aay
    abQ := fun _ hx => N.abQ hx
    aj0 := ⟨N.aj0.close.congr (fun z hz v w =>
      congrArg (fun a : ℝ => N.scale⁻¹ ^ 2 * a) (N.x6G hes hks hright d7 z hz v w))⟩ }
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
def bGe (g0 : k5) (k : ℕ) : Set cZ :=
  bjs g0.s9 (fV7 k + 1)
theorem dUg (g0 : k5) (k : ℕ) :
    IsOpen (bGe g0 k) :=
  bMA _ (by linarith [fV8 k])
noncomputable def fV4 (g0 : k5) (k : ℕ) :
    cZ → gGb g0 k :=
  dc5 g0.s9 (fV8 k) false
theorem is6 (g0 : k5) (k : ℕ) :
    Qg (𝓡 3) (𝓡 3) ∞ (fV4 g0 k) (bGe g0 k) :=
  jQy _ _ _
theorem jQv (g0 : k5) (k : ℕ)
    {x : cZ} (hx : x ∈ bGe g0 k) :
    (mfderiv (𝓡 3) (𝓡 3) (fV4 g0 k) x).IsInvertible :=
  jQx _ _ _ hx
namespace brj
variable {g0 : k5} (A : brj g0)
noncomputable def coefficients (k : ℕ) (t : ℝ) (x : cZ) :
    cZ →L[ℝ] cZ →L[ℝ] ℝ :=
  ((A.flow k).metric t).c7 (fV4 g0 k) x
theorem is4 (k : ℕ) :
    Qw ℝ ∞ (fun p : ℝ × cZ => A.coefficients k p.1 p.2)
      (Icc 0 A.time ×ˢ bGe g0 k) :=
  (A.flow k).smooth.eTW
    (dUg g0 k) (is6 g0 k)
theorem cl0 (k m : ℕ) :
    Qw ℝ ∞
      (fun p : ℝ × cZ => iteratedFDeriv ℝ m (A.coefficients k p.1) p.2)
      (Icc 0 A.time ×ˢ bGe g0 k) :=
  (A.is4 k).c2C
    (dUg g0 k) m
theorem is9 (k m : ℕ) {x : cZ}
    (hx : x ∈ bGe g0 k) :
    Qn (fun t => iteratedFDeriv ℝ m (A.coefficients k t) x) (Icc 0 A.time) := by
  have hi : Qw ℝ ∞ (fun t : ℝ => (t, x)) (Icc 0 A.time) :=
    contDiffOn_id.prodMk contDiffOn_const
  have hmaps : MapsTo (fun t : ℝ => (t, x)) (Icc 0 A.time)
      (Icc 0 A.time ×ˢ bGe g0 k) := fun _ ht => ⟨ht, hx⟩
  exact ((A.cl0 k m).comp hi hmaps).continuousOn
theorem itd (k m : ℕ) {x : cZ}
    (hx : x ∈ bGe g0 k) {t : ℝ} (ht : t ∈ Ioo 0 A.time) :
    DifferentiableAt ℝ (fun s => iteratedFDeriv ℝ m (A.coefficients k s) x) t := by
  have aox := (A.cl0 k m).mono
    (prod_mono Ioo_subset_Icc_self (Subset.refl _))
  exact ((aox.contDiffAt
    ((isOpen_Ioo.prod (dUg g0 k)).mem_nhds ⟨ht, hx⟩)).comp t
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
set_option backward.isDefEq.respectTransparency false in
theorem itg (k : ℕ) {x : cZ}
    (hx : x ∈ bGe g0 k) :
    A.coefficients k 0 x = g0.metric.jd x := by
  unfold coefficients
  rw [A.aPW]
  ext u v
  exact (lQq g0.s9
    (fV8 k) false hx u v).symm
theorem fV1 (k m : ℕ) {x : cZ}
    (hx : x ∈ bGe g0 k) :
    iteratedFDeriv ℝ m (A.coefficients k 0) x =
      iteratedFDeriv ℝ m g0.metric.jd x := by
  have heq : A.coefficients k 0 =ᶠ[𝓝 x] g0.metric.jd := by
    filter_upwards [(dUg g0 k).mem_nhds hx] with y hy
    exact A.itg k hy
  exact (heq.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds
end brj
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aaI
theorem jPw {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x u v : Qa ℝ (Fin n)) :
    a5C n (aax g.jd x) u v =
      -2 * D.e4 x u v := by
  classical
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let B := ∑ i, D.a3N x
      (g.orthonormalBasis x i) (g.orthonormalBasis x i)
  have hB (a c : Qa ℝ (Fin n)) : B a c = D.e4 x a c := by
    simp only [B, LinearMap.sum_apply,
      aO.bEt, aO.e4]
  have hexpand : B u v = ∑ i, ∑ j, inner ℝ (b i) u * inner ℝ (b j) v * B (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, OrthonormalBasis.repr_apply_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [a5C, ePR D, ← hB,
    sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [hexpand, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [b]
  ring
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open scoped BigOperators ContDiff
noncomputable section
namespace PoincareMT.nD.aDt
abbrev V (n : ℕ) := Qa ℝ (Fin n)
abbrev FH (n : ℕ) := V n →L[ℝ] V n →L[ℝ] ℝ
abbrev FA (n : ℕ) := V n →L[ℝ] V n →L[ℝ] V n
abbrev FS (n : ℕ) := V n →L[ℝ] V n →L[ℝ] V n →L[ℝ] V n
abbrev Gamma (n : ℕ) := Fin n → Fin n → Fin n → ℝ
abbrev Raw (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ
abbrev bdU (n : ℕ) := Fin n → Raw n
abbrev Inverse (n : ℕ) := (V n →L[ℝ] ℝ) →L[ℝ] V n
def raw {n : ℕ} (T : FS n) (l j k m : Fin n) : ℝ :=
  EuclideanSpace.proj l (T (EuclideanSpace.single j 1)
    (EuclideanSpace.single k 1) (EuclideanSpace.single m 1))
def ag {n : ℕ} (T : FA n) (i j l : Fin n) : ℝ :=
  EuclideanSpace.proj l (T (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))
def b2i {n : ℕ} (gamma : Gamma n) (d : Fin n) : Raw n →ₗ[ℝ] Raw n where
  toFun T l j k m := ∑ p : Fin n,
    (gamma d p l * T p j k m - gamma d j p * T l p k m -
      gamma d k p * T l j p m - gamma d m p * T l j k p)
  map_add' T U := by
    ext l j k m
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  map_smul' r T := by
    ext l j k m
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
def flQ {n : ℕ} (gamma : Gamma n) : bdU n →ₗ[ℝ] Raw n where
  toFun T l j k m := ∑ i : Fin n,
    (b2i gamma i (T i) l j k m + ∑ p : Fin n, gamma i p i * T p l j k m)
  map_add' T U := by
    ext l j k m
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r T := by
    ext l j k m
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul,
      mul_add, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    ring
def cbW {n dS : ℕ} (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS)) :
    Raw n →ₗ[ℝ] (Fin dS → ℝ) where
  toFun T alpha := ∑ l, ∑ j, ∑ k, ∑ m,
    qS ((EuclideanSpace.proj j).smulRight ((EuclideanSpace.proj k).smulRight
      ((EuclideanSpace.proj m).smulRight (EuclideanSpace.single l 1)))) alpha * T l j k m
  map_add' T U := by
    ext alpha
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r T := by
    ext alpha
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro m _
    ring
def gFC {n : ℕ} (I0 I1 : Inverse n) (kp : bdU n) : FH n →ₗ[ℝ] bdU n where
  toFun H i l j k m := ∑ d : Fin n,
    -EuclideanSpace.proj i (I0 (H (I1 (EuclideanSpace.proj d)))) * kp d l j k m
  map_add' H H' := by
    ext i l j k m
    simp only [add_apply, map_add, Pi.add_apply,
      neg_add, add_mul, Finset.sum_add_distrib]
  map_smul' r H := by
    ext i l j k m
    simp only [smul_apply, map_smul, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
def cO3 {n : ℕ} (I0 : Inverse n) (R1 : Raw n) : FA n →ₗ[ℝ] bdU n where
  toFun A i l j k m := ∑ d : Fin n,
    EuclideanSpace.proj i (I0 (EuclideanSpace.proj d)) * b2i (ag A) d R1 l j k m
  map_add' A A' := by
    ext i l j k m
    simp only [b2i, ag, LinearMap.coe_mk, AddHom.coe_mk,
      add_apply, map_add, Pi.add_apply,
      add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
    ring
  map_smul' r A := by
    ext i l j k m
    simp only [b2i, ag, LinearMap.coe_mk, AddHom.coe_mk,
      smul_apply, map_smul, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro b _
    ring
def gFD {n : ℕ} (I0 : Inverse n) (gamma : Gamma n) : FS n →ₗ[ℝ] bdU n where
  toFun S i l j k m := ∑ d : Fin n,
    EuclideanSpace.proj i (I0 (EuclideanSpace.proj d)) * b2i gamma d (raw S) l j k m
  map_add' S S' := by
    ext i l j k m
    simp only [b2i, raw, LinearMap.coe_mk, AddHom.coe_mk,
      add_apply, map_add, Pi.add_apply,
      mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub]
    ring
  map_smul' r S := by
    ext i l j k m
    simp only [b2i, raw, LinearMap.coe_mk, AddHom.coe_mk,
      smul_apply, map_smul, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro b _
    ring
def irL {n dS : ℕ} (I0 : Inverse n)
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS)) :
    (Fin dS × Fin n → ℝ) →ₗ[ℝ] bdU n where
  toFun d i l j k m := ∑ b : Fin n, EuclideanSpace.proj i (I0 (EuclideanSpace.proj b)) *
    ∑ beta : Fin dS, raw (qS.symm (EuclideanSpace.single beta 1)) l j k m * d (beta, b)
  map_add' d d' := by
    ext i l j k m
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r d := by
    ext i l j k m
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro beta _
    ring
def irM {n : ℕ} (vp : bdU n) : FA n →ₗ[ℝ] Raw n where
  toFun A := flQ (ag A) vp
  map_add' A A' := by
    ext l j k m
    simp only [flQ, b2i, ag, LinearMap.coe_mk, AddHom.coe_mk,
      add_apply, map_add, Pi.add_apply,
      add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  map_smul' r A := by
    ext l j k m
    simp only [flQ, b2i, ag, LinearMap.coe_mk, AddHom.coe_mk,
      smul_apply, map_smul, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_add]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    · apply Finset.sum_congr rfl
      intro b _
      ring
    · apply Finset.sum_congr rfl
      intro b _
      ring
def ewl {n : ℕ} (I0 I1 : Inverse n) (gamma : Gamma n)
    (R1 : Raw n) (kp : bdU n) (H : FH n) (A : FA n) (S : FS n) : bdU n :=
  fun i l j k m => ∑ d : Fin n,
    (EuclideanSpace.proj i (I0 (EuclideanSpace.proj d)) *
        b2i gamma d (raw S) l j k m +
      -EuclideanSpace.proj i (I0 (H (I1 (EuclideanSpace.proj d)))) * kp d l j k m +
      EuclideanSpace.proj i (I0 (EuclideanSpace.proj d)) *
        b2i (ag A) d R1 l j k m)
theorem ptb {n : ℕ} (I0 I1 : Inverse n) (gamma : Gamma n)
    (R1 : Raw n) (kp : bdU n) (H : FH n) (A : FA n) (S : FS n) :
    ewl I0 I1 gamma R1 kp H A S =
      gFC I0 I1 kp H + cO3 I0 R1 A + gFD I0 gamma S := by
  funext i l j k m
  simp only [ewl, gFC, cO3, gFD,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_add_distrib]
  ring
end PoincareMT.nD.aDt
end
end
section
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.rH
open PoincareMT.aaI
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
theorem lLA {n : ℕ}
    (g : RiemannianMetric n (E n)) (x : E n)
    (B : E n →ₗ[ℝ] E n →ₗ[ℝ] ℝ) :
    (∑ k, B (g.orthonormalBasis x k) (g.orthonormalBasis x k)) =
      ∑ i, ∑ j, g.aJA x i j *
        B (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  let C := B.toContinuousBilinearMap
  let T : E n →L[ℝ] E n := (g.jd x).inverse.comp C
  have htrace : LinearMap.trace ℝ (E n) T.toLinearMap =
      ∑ k, B (g.orthonormalBasis x k) (g.orthonormalBasis x k) := by
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : E n → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have ht := LinearMap.trace_eq_sum_inner
      (show TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x from T.toLinearMap)
      (g.orthonormalBasis x)
    refine ht.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    change g.inner x (g.orthonormalBasis x i)
      ((g.inner x).inverse (C (g.orthonormalBasis x i))) = _
    rw [g.symm, (g.akx x).self_apply_inverse]
    rfl
  rw [← htrace, LinearMap.trace_eq_matrix_trace ℝ
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  apply Finset.sum_congr rfl
  intro i _
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have ays : EuclideanSpace.proj i (T (e i)) =
      B (e i) ((g.inner x).inverse (EuclideanSpace.proj i)) := by
    calc
      _ = g.inner x ((g.inner x).inverse (EuclideanSpace.proj i)) (T (e i)) := by
        rw [(g.akx x).self_apply_inverse]
        rfl
      _ = g.inner x (T (e i)) ((g.inner x).inverse (EuclideanSpace.proj i)) := g.symm x _ _
      _ = _ := by
        change g.inner x ((g.inner x).inverse (C (e i)))
          ((g.inner x).inverse (EuclideanSpace.proj i)) = _
        rw [(g.akx x).self_apply_inverse]
        rfl
  have hexp := congrArg (B (e i))
    (e.toBasis.sum_repr ((g.inner x).inverse (EuclideanSpace.proj i)))
  simpa only [e, map_sum, map_smul, smul_eq_mul, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    RiemannianMetric.aJA, PiLp.proj_apply,
    ContinuousLinearMap.coe_coe] using ays.trans hexp.symm
noncomputable def aFc {n : ℕ} (J : afh n) : ℝ :=
  ∑ i, ∑ j, EuclideanSpace.proj j (J.1.inverse (EuclideanSpace.proj i)) *
    byo J (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ j)
theorem ctD {n : ℕ} {J : afh n}
    (hJ : J.1.IsInvertible) : Qp ℝ ∞ (@aFc n) J := by
  have hI : Qp ℝ ∞ (fun K : afh n => K.1.inverse) J :=
    hJ.contDiffAt_map_inverse.comp J contDiffAt_fst
  unfold aFc
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp J
    (hI.clm_apply contDiffAt_const)).mul (etz hJ _ _)
theorem wHu {n : ℕ} {J : afh n}
    (hJ : J.1.IsInvertible) (v : E n →L[ℝ] ℝ) :
    ContinuousAt (fun K : afh n => K.1.inverse v) J := by
  have hI : Qp ℝ ∞ (fun K : afh n => K.1.inverse) J :=
    hJ.contDiffAt_map_inverse.comp J contDiffAt_fst
  exact hI.continuousAt.clm_apply continuousAt_const
theorem ev9 {n : ℕ}
    {g : RiemannianMetric n (E n)} (D : aO g) (x : E n) :
    aFc (aax g.jd x) = D.aF x := by
  rw [aFc]
  simp_rw [ePR D]
  exact (lLA g x (M13.a9V D x)).symm
theorem lLx {n : ℕ}
    {g : RiemannianMetric n (E n)} (D : aO g) :
    ContDiff ℝ ∞ D.aF := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hB := g.afL x
  have hB' := hB.fderiv_right (m := ∞) (by simp)
  have hB'' := hB'.fderiv_right (m := ∞) (by simp)
  have hJ : Qp ℝ ∞ (aax g.jd) x :=
    hB.prodMk (hB'.prodMk hB'')
  have h := (ctD (g.akx x)).comp x hJ
  simpa only [Function.comp_def, ev9 D] using h
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem wHb :
    ∃ r : ℝ, 0 < r ∧ ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧
      ∀ {M : Type*} [Qb M] [Qd E M]
        [Qe (𝓡 3) ∞ M] [T2Space M]
        (g : RiemannianMetric 3 M) (D : aO g),
      Qi (univ : Set M) →
      (∀ x v w, aO.afl g x v w →
        D.oH x v w = 1) →
      ∀ p : M, ∃ e : E → M,
        e 0 = p ∧ Qg (𝓡 3) (𝓡 3) ∞ e (Metric.ball 0 (2 * r)) ∧
        (∀ x ∈ Metric.ball 0 (2 * r), (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible) ∧
        (∀ v w, g.c7 e 0 v w = inner ℝ v w) ∧
        (∀ x ∈ Metric.closedBall (0 : E) r, ∀ v,
          (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ g.c7 e x v v ∧
            g.c7 e x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2) ∧
        ∀ j, ∀ x ∈ Metric.closedBall (0 : E) r,
          ‖iteratedFDeriv ℝ j (g.c7 e) x‖ ≤ B j := by
  obtain ⟨r, hr, hr1, cQ⟩ :=
    RiemannianMetric.fa7
      (by norm_num : (0 : ℝ) < 1) 9
  obtain ⟨B, hB, nQ⟩ := abq.sZd
    3 hr (by linarith : r < 2 * r) (fun _ => (9 : ℝ)) (fun _ => by norm_num)
  refine ⟨r, hr, B, hB, ?_⟩
  intro M _ _ _ _ g D hcompact hsec p
  have hball : Qi (closure (g.ball p 1)) :=
    hcompact.of_isClosed_subset isClosed_closure (subset_univ _)
  obtain ⟨L, e, hL, he, he0, hed, ow⟩ :=
    g.dMs p
      (by norm_num : (0 : ℝ) < 1) hball
  have hnorm : ∀ v w, g.c7 e 0 v w = inner ℝ v w :=
    g.hhm
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))))
      he0 hed hL
  have hbound := g.goi D hr1 cQ he hnorm ow
    (fun x _ => lLr D hsec x)
  have he' : Qg (𝓡 3) (𝓡 3) ∞ e (Metric.ball 0 (2 * r)) :=
    he.mono (Metric.ball_subset_ball hr1.le)
  have hinv (x : E) (hx : x ∈ Metric.ball 0 (2 * r)) :
      (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible :=
    (hbound x (Metric.ball_subset_closedBall hx)).1
  have afr (x : E) (hx : x ∈ Metric.ball 0 (2 * r)) (w : E) :
      g.c7 e x x w = inner ℝ x w :=
    abq.eon g he
      (fun v hv => (ow v hv).1) (fun v hv t ht => ((ow v hv).2 t ht).1)
      x (Metric.ball_subset_ball hr1.le hx) w
  refine ⟨e, he0, he', hinv, hnorm, ?_, ?_⟩
  · intro x hx v
    exact ((hbound x (Metric.closedBall_subset_closedBall (by linarith) hx)).2 v).2
  · exact nQ g D e he' hinv hnorm afr
      (fun m x _ => wHa D hsec m (e x))
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
theorem tpO
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ y : M, ∀ u v : TangentSpace (𝓡 n) y,
      -K ≤ D.oH y u v)
    (S : Set M) (hS : IsClosed S) (hSne : S.Nonempty) (x : M) (hx : x ∉ S) :
    letI := g.toMetricSpace
    ∃ (U : Set M) (rho : M → ℝ), IsOpen U ∧ x ∈ U ∧
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho U ∧
      rho x = Metric.infDist x S ∧
      (∀ y ∈ U, Metric.infDist y S ≤ rho y) ∧
      g.inner x (D.gradient rho x) (D.gradient rho x) = 1 ∧
      ∀ w : TangentSpace (𝓡 n) x,
        D.k8 rho x w w ≤
          (4 / (3 * Metric.infDist x S) + K * Metric.infDist x S / 4) *
            g.inner x w w := by
  let := g.toMetricSpace
  let : ProperSpace M := g.a0j hcomplete
  obtain ⟨p, hp, gnV⟩ := hS.exists_infDist_eq_dist hSne x
  have hpx : p ≠ x := by
    rintro rfl
    exact hx hp
  have hdist : (g.edist p x).toReal = Metric.infDist x S := by
    rw [gnV]
    change dist p x = dist x p
    exact dist_comm _ _
  obtain ⟨U, rho, hU, hxU, hsmooth, hvalue, j4, awQ, dxe⟩ :=
    g.g71 D hcomplete hK hsec p x hpx
  refine ⟨U, rho, hU, hxU, hsmooth, hvalue.trans hdist, ?_, awQ, ?_⟩
  · intro y hy
    calc
      Metric.infDist y S ≤ dist y p := Metric.infDist_le_dist_of_mem hp
      _ = (g.edist p y).toReal := dist_comm _ _
      _ ≤ rho y := j4 y hy
  · intro w
    simpa only [hdist] using dxe w
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qh M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tpY
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ y : M, ∀ u v : Qc (𝓡 n) y,
      -K ≤ D.oH y u v)
    (p : M) {r R a b : ℝ} (hr : 0 < r) {γ : ℝ → M}
    (hγ : g.og γ (Icc a b))
    (oM : ∀ t ∈ Icc a b,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1)
    (aYz : ∀ t ∈ Icc a b,
      r ≤ (g.edist p (γ t)).toReal ∧ (g.edist p (γ t)).toReal ≤ R) :
    ConcaveOn ℝ (Icc a b)
      (fun t => (g.edist p (γ t)).toReal - (2 / (3 * r) + K * R / 8) * t ^ 2) := by
  have d25 : Qn γ (Icc a b) :=
    fun t ht => (hγ.contMDiffAt ht).continuousAt.continuousWithinAt
  have hcont : Qn (fun t => (g.edist p (γ t)).toReal) (Icc a b) :=
    (g.aSv p).comp_continuousOn d25
  apply Poincare.Analysis.g7S hcont
  intro t ht ε hε
  have aTf : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨hlo, hhi⟩ := aYz t aTf
  have hpx : p ≠ γ t := by
    intro hp
    rw [← hp] at hlo
    simp only [edist, Manifold.riemannianEDist_self, ENNReal.toReal_zero] at hlo
    linarith
  obtain ⟨U, rho, hU, htU, jD, ayF, arJ, _, hbound⟩ :=
    g.g71 D hcomplete hK hsec p (γ t) hpx
  have hγt := Conjugate.Realization.aVh hγ aTf
  have tur := jD.contMDiffAt (hU.mem_nhds htU)
  refine ⟨rho ∘ γ,
    (contMDiffAt_iff_contDiffAt.mp (tur.comp t hγt)).of_le (by norm_cast),
    ayF, ?_, ?_⟩
  · filter_upwards [hγt.continuousAt.preimage_mem_nhds (hU.mem_nhds htU)] with s hs
    exact arJ (γ s) hs
  · rw [(D.dMC hU jD hγ aTf htU).deriv]
    have hunit : g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1 := Real.sqrt_eq_one.mp (oM t aTf)
    have h := hbound (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
    rw [hunit, mul_one] at h
    have hinv : 4 / (3 * (g.edist p (γ t)).toReal) ≤ 4 / (3 * r) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hlo (by norm_num))
    have kq : K * (g.edist p (γ t)).toReal / 4 ≤ K * R / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hK) (by norm_num)
    have heq : 2 * (2 / (3 * r) + K * R / 8) = 4 / (3 * r) + K * R / 4 := by
      ring
    rw [heq]
    linarith
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle
namespace Poincare.aCt
theorem tq8
    {E : Type*} {S : Set E} {θ : E} [SMul ℝ E] {c r : ℝ}
    (j8 : ∀ t : ℝ, 0 < t → (t • θ ∈ S ↔ t < c)) (F : ℝ → ℝ) :
    (∫ t in Ioo (0 : ℝ) r, ((fun t : ℝ => t • θ) ⁻¹' S).indicator F t) =
      ∫ t in Ioo (0 : ℝ) (min c r), F t := by
  classical
  calc
    _ = ∫ t in Ioo (0 : ℝ) r, (Iio c).indicator F t := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      simp only [indicator, mem_preimage, j8 t ht.1, mem_Iio]
    _ = ∫ t in Iio c ∩ Ioo (0 : ℝ) r, F t := by
      rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    _ = _ := by
      have hset : Iio c ∩ Ioo (0 : ℝ) r = Ioo 0 (min c r) := by
        ext t
        simp only [mem_inter_iff, mem_Iio, mem_Ioo, lt_min_iff]
        tauto
      rw [hset]
end Poincare.aCt
namespace PoincareMT.RiemannianMetric
open Poincare.aCt Poincare.Analysis.oah
variable {m : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin (m + 1))) M]
  [Qe (𝓡 (m + 1)) ∞ M]
theorem tq9
    (g : RiemannianMetric (m + 1) M) (D : aO g) (hm : 0 < m)
    {p : M} {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    {L : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
    {e : EuclideanSpace ℝ (Fin (m + 1)) → M}
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 (m + 1)) p).symm
      (extChartAt (𝓡 (m + 1)) p p) (L v) (L w) = inner ℝ v w)
    (he : ContMDiffOn (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e (Metric.ball 0 R))
    (he0 : e 0 = p)
    (hed : HasFDerivAt (fun v => extChartAt (𝓡 (m + 1)) p (e v)) L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v)) {t | t • v ∈ Metric.ball 0 R} ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        g.cV (e (t • v))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun s : ℝ => e (s • v)) t 1) = ‖v‖ ∧
        g.edist p (e (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t)
    (m5 : ∀ x ∈ g.ball p R, ∀ v : TangentSpace (𝓡 (m + 1)) x, 0 ≤ D.e4 x v v)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hpos : ∀ t ∈ Icc (0 : ℝ) r, 0 ≤ f t) :
    let S := aC2 (fun v => g.edist p (e v)) R
    let H := fun t : ℝ => (S \ aVz S R).indicator
      (g.zR e) (t • (θ : EuclideanSpace ℝ (Fin (m + 1))));
    -(∫ t in Ioo (0 : ℝ) r, (t ^ m * H t) * deriv f t) ≤
      ∫ t in Ioo (0 : ℝ) r, (m : ℝ) / t * f t * (t ^ m * H t) := by
  classical
  let S := aC2 (fun v => g.edist p (e v)) R
  let T := aVz S R
  let H := fun t : ℝ => g.zR e
    (t • (θ : EuclideanSpace ℝ (Fin (m + 1))))
  have hR : 0 < R := hr.trans hrR
  have hθ : ‖(θ : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp θ.property
  have hball (t : ℝ) (ht : t ∈ Icc (0 : ℝ) r) :
      t • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ Metric.ball 0 R := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1, hθ, mul_one]
    exact ht.2.trans_lt hrR
  have h0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ S := by
    refine ⟨by simpa using hR, ?_⟩
    change g.edist p (e 0) = ENNReal.ofReal ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖
    simp only [he0, edist, Manifold.riemannianEDist_self, norm_zero, ENNReal.ofReal_zero]
  have ab8 : ∀ v ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a • v ∈ S := by
    intro v hv a ha0 ha1
    exact hIk g he hv
      (fun t ht => ((ow v hv.1).2 t ht).1)
      (fun t ht => ((ow v hv.1).2 t ht).2) a ha0 ha1
  obtain ⟨c, hc0, hcR, j8⟩ := tra h0
    (fun _ hv => hv.1) ab8 hθ
  let d := min c r
  have hd0 : 0 ≤ d := le_min hc0 hr.le
  have hdr : d ≤ r := min_le_right _ _
  have arT (F : ℝ → ℝ) :
      (∫ t in Ioo (0 : ℝ) r, if t • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ S \ T
        then F t else 0) = ∫ t in Ioo (0 : ℝ) d, F t :=
    by simpa only [indicator, mem_preimage] using tq8 j8 F
  have hleft : (fun t : ℝ => (t ^ m * (S \ T).indicator
      (g.zR e) (t • (θ : EuclideanSpace ℝ (Fin (m + 1))))) * deriv f t) =
      fun t => if t • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ S \ T
        then (t ^ m * H t) * deriv f t else 0 := by
    funext t
    by_cases ht : t • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ S \ T <;>
      simp [indicator, ht, H]
  have hright : (fun t : ℝ => (m : ℝ) / t * f t * (t ^ m * (S \ T).indicator
      (g.zR e) (t • (θ : EuclideanSpace ℝ (Fin (m + 1)))))) =
      fun t => if t • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ S \ T
        then (m : ℝ) / t * f t * (t ^ m * H t) else 0 := by
    funext t
    by_cases ht : t • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ S \ T <;>
      simp [indicator, ht, H]
  dsimp only
  rw [hleft, hright, arT, arT]
  rcases hd0.eq_or_lt with hd | hd
  · simp only [← hd, Ioo_self, Measure.restrict_empty, integral_zero_measure, neg_zero, le_refl]
  have biK : ContinuousOn H (Icc (0 : ℝ) d) := by
    intro t ht
    exact ((g.hIw
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (hball t ⟨ht.1, ht.2.trans hdr⟩)))).comp
      (f := fun s : ℝ => s • (θ : EuclideanSpace ℝ (Fin (m + 1))))
      (show ContinuousAt (fun s : ℝ => s • (θ : EuclideanSpace ℝ (Fin (m + 1)))) t
        from continuousAt_id.smul continuousAt_const)).continuousWithinAt
  have gqk (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) d) : DifferentiableAt ℝ H t := by
    have htS := (j8 t ht.1).mpr (ht.2.trans_le (min_le_left _ _))
    have hi := g.trb D he he0 hed
      (fun v hv => (ow v hv).1) (fun v hv t ht => ((ow v hv).2 t ht).1) _ htS
    have hρ := (g.aFq
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (hball t ⟨ht.1.le, ht.2.le.trans hdr⟩)))
      hi.injective).1
    exact (hρ.comp t (show ContDiffAt ℝ ∞
      (fun s : ℝ => s • (θ : EuclideanSpace ℝ (Fin (m + 1)))) t by fun_prop)).differentiableAt
      (by simp)
  have hanti : AntitoneOn H (Ioo (0 : ℝ) d) := by
    have h := g.trd D (by omega) hR (κ := 0)
      (by norm_num) hL he he0 hed ow (by simpa using m5) θ
    intro t ht s hs hts
    have htS := (j8 t ht.1).mpr (ht.2.trans_le (min_le_left _ _))
    have hsS := (j8 s hs.1).mpr (hs.2.trans_le (min_le_left _ _))
    change t • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ S \ T at htS
    change s • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ S \ T at hsS
    have h' := h ⟨ht.1, ht.2.trans_le hdr |>.trans hrR⟩
      ⟨hs.1, hs.2.trans_le hdr |>.trans hrR⟩ hts
    change s ^ m * (S \ T).indicator (g.zR e) (s • (θ : EuclideanSpace ℝ (Fin (m + 1)))) /
        aI6 0 s ^ m ≤ t ^ m * (S \ T).indicator (g.zR e)
          (t • (θ : EuclideanSpace ℝ (Fin (m + 1)))) / aI6 0 t ^ m at h'
    simpa only [H, fb9, indicator_of_mem htS,
      indicator_of_mem hsS, mul_div_cancel_left₀ _ (pow_ne_zero _ ht.1.ne'),
      mul_div_cancel_left₀ _ (pow_ne_zero _ hs.1.ne')] using h'
  exact (tre hd hm hf
    (fun t ht => hpos t ⟨ht.1, ht.2.trans hdr⟩) biK gqk
    (fun _ _ => Real.sqrt_nonneg _) hanti).2.2
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qh M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem glQ
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    (p : M) {γ : ℝ → M} {a b : ℝ}
    (hγ : g.og γ (Icc a b))
    (oM : ∀ t ∈ Icc a b,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1)
    (hmin : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    ConcaveOn ℝ (Icc a b) (fun t => (g.edist p (γ t)).toReal ^ 2 - t ^ 2) := by
  have d25 : Qn γ (Icc a b) := fun t ht =>
    (Conjugate.Realization.aVh hγ ht).continuousAt.continuousWithinAt
  have hcont : Qn (fun t => (g.edist p (γ t)).toReal ^ 2) (Icc a b) :=
    ((g.aSv p).comp_continuousOn d25).pow 2
  suffices h : ConcaveOn ℝ (Icc a b)
      (fun t => (g.edist p (γ t)).toReal ^ 2 - 1 * t ^ 2) by
    simpa only [one_mul] using h
  apply Poincare.Analysis.g7S hcont
  intro t ht ε hε
  have aTf : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  by_cases hpx : p = γ t
  · refine ⟨fun s => (s - t) ^ 2, by fun_prop, ?_, ?_, ?_⟩
    · rw [hpx, hmin t aTf t aTf]
      simp
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [hpx, hmin t aTf s ⟨hs.1.le, hs.2.le⟩,
        ENNReal.toReal_ofReal (abs_nonneg _), sq_abs]
      nlinarith
    · have fO : deriv (fun s : ℝ => (s - t) ^ 2) =
          (fun s => 2 * (s - t)) := by
        funext s
        convert! (((hasDerivAt_id s).sub_const t).pow 2).deriv using 1
        simp
      have kJ := (((hasDerivAt_id t).sub_const t).const_mul 2).deriv
      change deriv (fun s => 2 * (s - t)) t = 2 * 1 at kJ
      rw [fO, kJ]
      linarith
  · obtain ⟨u, hu, ayF, arJ, hbound⟩ :=
      g.nQm D hcomplete hsec p hγ aTf hpx hε
    have hs : g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1 :=
      Real.sqrt_eq_one.mp (oM t aTf)
    exact ⟨u, hu, ayF, arJ, by simpa only [hs] using hbound⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qh M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
omit [T3Space M] [Qh M] [Qe (𝓡 n) ∞ M] in
theorem glq {γ : ℝ → M} {f : ℝ → ℝ} {t c : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ (f t)) (hf : Qs f c t) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (γ ∘ f) t 1 =
      c • mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (f t) 1 := by
  have hd := mfderiv_comp t hγ hf.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at hd
  have hv := congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin n) => L 1) hd
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (γ ∘ f) t 1 =
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (f t) (fderiv ℝ f t 1) at hv
  rw [fderiv_eq_smul_deriv, one_smul, hf.deriv] at hv
  rw [hv]
  simpa only [smul_eq_mul, mul_one] using
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (f t)).map_smul c (1 : ℝ)
theorem kH4
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) {γ σ : ℝ → M}
    (hγ : g.og γ (Icc 0 1)) (hneq : γ 0 ≠ γ 1)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (γ 1))
    (hσ : Qt 𝓘(ℝ, ℝ) (𝓡 n) ∞ σ 0) (hσ0 : σ 0 = γ 1) :
    ∃ u : ℝ → ℝ, u 0 = (g.edist (γ 0) (σ 0)).toReal ^ 2 ∧
      (∀ᶠ s in 𝓝 0, (g.edist (γ 0) (σ s)).toReal ^ 2 ≤ u s) ∧
      Qs u (2 * g.inner (γ 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1)) 0 := by
  obtain ⟨R, e, v, B, he, hnorm, ads, hv, hv0, hx, aB7, hmatch,
      hvB, heB, hBi, arJ⟩ :=
    g.n91 D hcomplete hγ hneq hmin
  let d := (g.edist (γ 0) (γ 1)).toReal
  let u := B.symm ∘ σ
  have hxB : B v = σ 0 := (heB hvB).symm.trans (hx.trans hσ0.symm)
  have htB : σ 0 ∈ B.target := hxB ▸ B.map_source hvB
  have hu0 : u 0 = v := by dsimp [u]; rw [← hxB, B.left_inv hvB]
  have hu : Qp ℝ ∞ u 0 := contMDiffAt_iff_contDiffAt.mp
    ((hBi.contMDiffAt (B.open_target.mem_nhds htB)).comp 0 hσ)
  have hr : Qp ℝ ∞ (fun s => ‖u s‖) 0 :=
    (contDiffAt_norm ℝ (hu0 ▸ hv0)).comp 0 hu
  have r8 : (e ∘ u) =ᶠ[𝓝 0] σ := by
    filter_upwards [hσ.continuousAt.preimage_mem_nhds (B.open_target.mem_nhds htB)] with s hs
    change e (B.symm (σ s)) = σ s
    rw [heB (B.map_target hs), B.right_inv hs]
  have hev := (he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp)
  have abx : mfderiv (𝓡 n) (𝓡 n) e v (deriv u 0) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1 := by
    have hd := mfderiv_comp 0 (hu0 ▸ hev) (hu.differentiableAt (by simp)).mdifferentiableAt
    rw [r8.mfderiv_eq, mfderiv_eq_fderiv] at hd
    have hd1 := congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin n) => L 1) hd
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1 =
      mfderiv (𝓡 n) (𝓡 n) e (u 0) (fderiv ℝ u 0 1) at hd1
    rw [fderiv_eq_smul_deriv, one_smul, hu0] at hd1
    exact hd1.symm
  have kT3 : mfderiv (𝓡 n) (𝓡 n) e v v =
      (1 / 2 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1 := by
    have w8 : Qs (fun r : ℝ => r • v) v 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
    have hd := mfderiv_comp 1 (by simpa only [one_smul] using hev)
      w8.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at hd
    have hd1 := congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin n) => L 1) hd
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r : ℝ => e (r • v)) 1 1 =
      mfderiv (𝓡 n) (𝓡 n) e (1 • v) (fderiv ℝ (fun r : ℝ => r • v) 1 1) at hd1
    rw [fderiv_eq_smul_deriv, one_smul, w8.deriv, one_smul] at hd1
    have hγd := (Conjugate.Realization.aVh hγ
      (by simp : (1 : ℝ) ∈ Icc 0 1)).mdifferentiableAt (by simp)
    have aWW : Qs (fun r : ℝ => r / 2 + 1 / 2) (1 / 2) 1 := by
      convert! ((hasDerivAt_id (1 : ℝ)).div_const 2).add_const (1 / 2) using 1
    have hcomp := glq (by norm_num; exact hγd) aWW
    have hmaps : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r : ℝ => e (r • v)) 1 =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r : ℝ => γ (r / 2 + 1 / 2)) 1 :=
      hmatch.mfderiv_eq
    have hm := congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin n) => L 1) hmaps
    have hg1 := congrArg (fun t : ℝ =>
      (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1))
      (show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num)
    exact hd1.symm.trans (hm.trans (hcomp.trans
      (congrArg (fun z : Qa ℝ (Fin n) => (1 / 2 : ℝ) • z) hg1)))
  have hpair := g.djP D he hnorm ads v hv (deriv u 0)
  rw [abx, kT3, map_smul, smul_apply, smul_eq_mul] at hpair
  rw [hx] at hpair
  let f : ℝ → ℝ := fun s => (d / 2 + ‖u s‖) ^ 2
  refine ⟨f, ?_, ?_, ?_⟩
  · dsimp [f]
    rw [hu0, aB7, hσ0]
    change (d / 2 + d / 2) ^ 2 = d ^ 2
    ring
  · filter_upwards [hσ.continuousAt.preimage_mem_nhds (B.open_target.mem_nhds htB)] with s hs
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (arJ (σ s) hs) 2
  · have hr' := (hr.differentiableAt (by simp)).hasDerivAt
    have hsq := (hu.differentiableAt (by simp)).hasDerivAt.norm_sq
    have heq := (hr'.pow 2).unique hsq
    simp only [hu0] at heq
    norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at heq
    have hf := (hr'.const_add (d / 2)).pow 2
    norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at hf
    convert! hf using 1
    change 2 * g.inner (γ 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1) =
        2 * (d / 2 + ‖u 0‖) * deriv (fun s => ‖u s‖) 0
    rw [hu0]
    rw [show d / 2 = ‖v‖ from aB7.symm]
    nlinarith [heq, hpair]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf M] [Qk M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem tqI
    (g : RiemannianMetric n M) (p : M) {R r : ℝ}
    (hr : 0 ≤ r) (hrR : r < R)
    (hcompact : Qi (closure (g.ball p R))) :
    g.e6 (g.ball p r) < ⊤ := by
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  calc
    g.e6 (g.ball p r) ≤
        g.e6 {q | g.edist p q ≤ ENNReal.ofReal r} := by
      apply measure_mono
      intro q hq
      change g.edist p q < ENNReal.ofReal r at hq
      exact le_of_lt hq
    _ < ⊤ := g.cy3
      (g.n9u p hR hrR hcompact)
theorem gkQ
    [SecondCountableTopology M]
    (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n) {R κ : ℝ}
    (hR : 0 < R) (hκ : 0 ≤ κ)
    (hcompact : Qi (closure (g.ball p R)))
    (D : aO g)
    (m5 : ∀ x ∈ g.ball p R, ∀ v : Qc (𝓡 n) x,
      -(((n : ℝ) - 1) * κ) * g.inner x v v ≤
        D.e4 x v v) :
    AntitoneOn
      (fun r : ℝ =>
        g.e6 (g.ball p r) /
          ENNReal.ofReal (akE n κ r))
      (Ioo 0 R) ∧
      Tendsto
        (fun r : ℝ =>
          g.e6 (g.ball p r) /
            ENNReal.ofReal (akE n κ r))
        (𝓝[>] 0) (𝓝 1) := by
  refine ⟨?_, g.tuW p hn hκ⟩
  obtain ⟨L, e, hL, he, he0, hed, ow, j8, hinj, z9⟩ :=
    Poincare.aCt.oag g p hn hR hcompact
  let S := Poincare.aCt.aC2 (fun v => g.edist p (e v)) R
  let T := Poincare.aCt.aVz S R
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Qv M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hS : Qy S := by
    apply Poincare.aCt.hL6
    change ContinuousOn (fun v => EDist.edist p (e v)) (Metric.ball 0 R)
    exact continuous_edist.continuousOn.comp
      (continuous_const.continuousOn.prodMk he.continuousOn)
      (fun _ _ => Set.mem_univ _)
  have hT : Qy T := by
    exact Poincare.aCt.hL7 (R := R) hS
  have hST : Qy (S \ T) := hS.diff hT
  have hρ := g.oby (s := S \ T)
    Metric.isOpen_ball he hST (fun _ hx => hx.1.1)
  let F : Metric.sphere (0 : Qa ℝ (Fin n)) 1 → ℝ → ℝ≥0∞ :=
    fun θ t => ENNReal.ofReal (t ^ (n - 1)) *
      (S \ T).indicator (fun x => ENNReal.ofReal (g.zR e x))
        (t • (θ : Qa ℝ (Fin n)))
  have hF : Measurable (fun q : Metric.sphere (0 : Qa ℝ (Fin n)) 1 × ℝ =>
      F q.1 q.2) :=
    (ENNReal.continuous_ofReal.comp (continuous_snd.pow (n - 1))).measurable.mul
      (hρ.comp (continuous_snd.smul
        (continuous_subtype_val.comp continuous_fst)).measurable)
  have mD : ∀ θ, ∀ t ∈ Ioo (0 : ℝ) R, ∀ s ∈ Ioo (0 : ℝ) R,
      t ≤ s → F θ s * ENNReal.ofReal (aI6 κ t ^ (n - 1)) ≤
        F θ t * ENNReal.ofReal (aI6 κ s ^ (n - 1)) := by
    intro θ t ht s hs hts
    exact g.obz D hn hR hκ hL he he0 hed ow m5 θ ht hs hts
  have hm := tuv volume.toSphere hn hκ hF mD
  intro r hr s hs hrs
  dsimp only
  rw [z9 r hr.1 hr.2.le, z9 s hs.1 hs.2.le]
  exact hm hr hs hrs
theorem gqh
    [SecondCountableTopology M]
    (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n) {R κ r s : ℝ}
    (hR : 0 < R) (hκ : 0 ≤ κ)
    (hcompact : Qi (closure (g.ball p R)))
    (D : aO g)
    (m5 : ∀ x ∈ g.ball p R, ∀ v : Qc (𝓡 n) x,
      -(((n : ℝ) - 1) * κ) * g.inner x v v ≤ D.e4 x v v)
    (hr : 0 < r) (hrs : r ≤ s) (hsR : s < R) :
    (ENNReal.ofReal (akE n κ r) / ENNReal.ofReal (akE n κ s)) *
      g.e6 (g.ball p s) ≤ g.e6 (g.ball p r) := by
  have hm := (g.gkQ p hn hR hκ hcompact D m5).1
    ⟨hr, hrs.trans_lt hsR⟩ ⟨hr.trans_le hrs, hsR⟩ hrs
  have hr0 : ENNReal.ofReal (akE n κ r) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (bl1 hn hκ hr)).ne'
  have hmul := mul_le_mul' hm (le_refl (ENNReal.ofReal (akE n κ r)))
  rw [ENNReal.div_mul_cancel hr0 ENNReal.ofReal_ne_top] at hmul
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem fFi
    (n m : ℕ) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (C : ℕ → ℝ) (hC : ∀ l, 0 ≤ C l) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {M : Type*} [Qb M]
        [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
        (g : RiemannianMetric n M) (D : aO g)
        (e : Qa ℝ (Fin n) → M),
      Qg (𝓡 n) (𝓡 n) ∞ e (ball 0 R) →
      (∀ x ∈ ball 0 R, (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible) →
      (∀ v w, g.c7 e 0 v w = inner ℝ v w) →
      (∀ x ∈ ball 0 R, ∀ w, g.c7 e x x w = inner ℝ x w) →
      (∀ l ≤ m, ∀ x ∈ ball 0 R, D.aah l (e x) ≤ C l) →
      ∀ x ∈ closedBall (0 : Qa ℝ (Fin n)) ρ,
        ‖iteratedFDeriv ℝ m (g.c7 e) x‖ ≤ B := by
  let r := (ρ + R) / 2
  let s := (r + R) / 2
  have hρr : ρ < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hr : 0 < r := hρ.trans hρr
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  obtain ⟨B, hB, hbound⟩ := sZx n m r C hC
  refine ⟨B, hB, ?_⟩
  intro M _ _ _ g D e he hi h0 afr kq
  have hcoeff : Qw ℝ ∞ (g.c7 e) (ball 0 R) :=
    fun x hx => (g.aii
      (he.contMDiffAt (isOpen_ball.mem_nhds hx))).contDiffWithinAt
  obtain ⟨gE, DE, heq, hG⟩ := fa2 hr hrs hsR
    (g.c7 e) hcoeff (fun x _ v w => g.symm (e x) _ _)
    (fun x hx v hv => by
      apply g.pos (e x)
      intro hz
      apply hv
      apply (hi x hx).injective
      rw [map_zero]
      convert! hz using 1) afr
  have d7 (x : Qa ℝ (Fin n)) (hx : x ∈ ball 0 r) (v w) :
      gE.inner x v w = g.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x w) :=
    congrArg (fun A => A v w) (heq x (ball_subset_closedBall hx))
  have he' := he.mono (ball_subset_ball hrR.le)
  have hi' := fun x hx => hi x (ball_subset_ball hrR.le hx)
  have bl8 (l : ℕ) (hl : l ≤ m) (x : Qa ℝ (Fin n))
      (hx : x ∈ ball 0 r) : DE.aah l x ≤ C l := by
    rw [DE.ckG D isOpen_ball he' hi' d7 l hx]
    exact kq l hl x (ball_subset_ball hrR.le hx)
  have hzero (v w : Qa ℝ (Fin n)) : gE.inner 0 v w = inner ℝ v w := by
    have h := congrArg (fun A => A v w) (heq 0 (mem_closedBall_self hr.le))
    exact h.trans (h0 v w)
  have ow (x : Qa ℝ (Fin n)) (t : ℝ) :
      aaZ gE.jd (t • x) x x = 0 :=
    fE8
      (contDiff_iff_contDiffAt.mpr gE.afL)
      gE.akx gE.symm hG x t
  intro x hx
  have hxr : x ∈ ball (0 : Qa ℝ (Fin n)) r :=
    lt_of_le_of_lt hx hρr
  have acP : gE.jd =ᶠ[𝓝 x] g.c7 e := by
    filter_upwards [isOpen_ball.mem_nhds hxr] with y hy
    exact heq y (ball_subset_closedBall hy)
  rw [← (acP.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds]
  exact hbound gE DE hzero ow bl8 x hxr
end PoincareMT.abq
end
end
section
noncomputable section
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology NNReal
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem tqf
    {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qh M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ y : M, ∀ v w : Qc (𝓡 n) y,
      -K ≤ D.oH y v w)
    (p x : M) (hpx : p ≠ x)
    {ι : Type*} [Finite ι] (f : ι → M → ℝ) (B : ι → ℝ)
    {W : Set M} (hW : IsOpen W) (hxW : x ∈ W)
    (hf : ∀ i, Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i) W)
    (hsupport : ∀ y ∈ W, ∃ (V : Set M) (q : M → ℝ),
      IsOpen V ∧ y ∈ V ∧ Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ q V ∧
      q y = (g.edist p y).toReal ∧
      (∀ z ∈ V, (g.edist p z).toReal ≤ q z) ∧
      g.inner y (D.gradient q y) (D.gradient q y) = 1 ∧
      ∀ i, |g.inner y (D.gradient q y) (D.gradient (f i) y)| ≤ B i)
    {η : ℝ} (hη : 0 < η) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ p ∉ U ∧ U ⊆ W ∧
      ∀ ε : ℝ, 0 < ε → ∃ rho : M → ℝ,
        Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho U ∧
        (∀ y ∈ U, |rho y - (g.edist p y).toReal| ≤ ε) ∧
        (∀ y ∈ U, g.cV y (D.gradient rho y) ≤ 1 + η) ∧
        (∀ y ∈ U, ∀ v : Qc (𝓡 n) y,
          D.k8 rho y v v ≤
            (4 / (3 * (g.edist p x).toReal) + K * (g.edist p x).toReal / 4 + η) *
              g.inner y v v) ∧
        ∀ i y, y ∈ U →
          |g.inner y (D.gradient rho y) (D.gradient (f i) y)| ≤ B i + η := by
  let d0 := (g.edist p x).toReal
  have hd0 : 0 < d0 := by
    have hpos : 0 < g.edist p x := by
      let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      let : Qo (Qa ℝ (Fin n))
          (Qc (𝓡 n) : M → Type _) :=
        ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
      let : Qv M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
      exact edist_pos.mpr hpx
    exact ENNReal.toReal_pos hpos.ne' (g.edist_ne_top p x)
  let H0 := 4 / (3 * d0) + K * d0 / 4
  have hH0 : 0 ≤ H0 := by dsimp [H0]; positivity
  obtain ⟨t, ht, eKu, hG9, hH4⟩ :=
    kTQ hH0 hη
  let A := 1 + t
  let H := H0 + t
  let C := H * A + A * t
  let L : ℝ≥0 := ⟨Real.sqrt A, Real.sqrt_nonneg A⟩
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hA0 : 0 ≤ A := by linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : 0 < 1 - t := by linarith
  obtain ⟨e, R0, hR0, bmh, he0, he, hei, hcoeff⟩ :=
    g.jjE x ht
  have hzero : (0 : Qa ℝ (Fin n)) ∈ e.source :=
    bmh (Metric.mem_ball_self hR0)
  let w : ι → Qa ℝ (Fin n) → Qa ℝ (Fin n) :=
    fun i => mpullback (𝓡 n) (𝓡 n) e (D.gradient (f i))
  have b4L (i : ι) : ContinuousAt (w i) 0 := by
    apply (D.nSG e he hei hzero ?_).continuousAt
    rw [he0]
    exact (hf i).contMDiffAt (hW.mem_nhds hxW)
  have hH9 : ∀ᶠ z in 𝓝 (0 : Qa ℝ (Fin n)),
      ∀ i, ‖w i z - w i 0‖ < η / (4 * A) := by
    apply Filter.eventually_all.mpr
    intro i
    apply ((b4L i).sub continuousAt_const).norm.eventually_lt continuousAt_const
    simpa only [w, Pi.sub_apply, sub_self, norm_zero] using
      (div_pos hη (by positivity : 0 < 4 * A))
  have heW : ∀ᶠ z in 𝓝 (0 : Qa ℝ (Fin n)), e z ∈ W := by
    apply (he.contMDiffAt (e.open_source.mem_nhds hzero)).continuousAt.preimage_mem_nhds
    rw [he0]
    exact hW.mem_nhds hxW
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hpush (i : ι) (z : Qa ℝ (Fin n)) (hz : z ∈ e.source) :
      mfderiv (𝓡 n) (𝓡 n) e z (w i z) = D.gradient (f i) (e z) :=
    (show (mfderiv (𝓡 n) (𝓡 n) e z).IsInvertible from
      ⟨hD.mfderiv hz, rfl⟩).self_apply_inverse _
  let d : Qa ℝ (Fin n) → ℝ := fun z => (g.edist p (e z)).toReal
  have a6j : ContinuousAt d 0 :=
    (g.aSv p).continuousAt.comp
      (he.contMDiffAt (e.open_source.mem_nhds hzero)).continuousAt
  have cy7 : d 0 = d0 := by dsimp [d]; rw [he0]
  have akF : 0 < d 0 := cy7.symm ▸ hd0
  have biK : ContinuousAt (fun z => 4 / (3 * d z) + K * d z / 4) 0 :=
    (continuousAt_const.div (continuousAt_const.mul a6j)
      (mul_ne_zero (by norm_num) akF.ne')).add
      ((continuousAt_const.mul a6j).div_const 4)
  have hev : ∀ᶠ z in 𝓝 (0 : Qa ℝ (Fin n)),
      z ∈ Metric.ball 0 R0 ∧ 0 < d z ∧ (4 / (3 * d z) + K * d z / 4 ≤ H) ∧
        e z ∈ W ∧ ∀ i, ‖w i z - w i 0‖ < η / (4 * A) := by
    filter_upwards [Metric.ball_mem_nhds (0 : Qa ℝ (Fin n)) hR0,
      continuousAt_const.eventually_lt a6j akF,
      biK.eventually_lt continuousAt_const (show _ < H by
        rw [cy7]
        dsimp [H, H0]
        linarith), heW, hH9] with z hz hdz hHz hzW hzw
    exact ⟨hz, hdz, hHz.le, hzW, hzw⟩
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hsource : Metric.ball (0 : Qa ℝ (Fin n)) R ⊆ e.source :=
    fun z hz => bmh (hball hz).1
  have hne (z : Qa ℝ (Fin n)) (hz : z ∈ Metric.ball 0 R) : e z ≠ p := by
    intro heq
    have h := (hball hz).2.1
    dsimp [d] at h
    rw [heq] at h
    simp only [edist, Manifold.riemannianEDist_self, ENNReal.toReal_zero,
      lt_self_iff_false] at h
  have d7 (z : Qa ℝ (Fin n)) (hz : z ∈ Metric.ball 0 R)
      (v : Qa ℝ (Fin n)) :
      (1 - t) * ‖v‖ ^ 2 ≤ g.c7 e z v v ∧
        g.c7 e z v v ≤ A * ‖v‖ ^ 2 :=
    (hcoeff z (hball hz).1).2.2 v
  have hconn (z : Qa ℝ (Fin n)) (hz : z ∈ Metric.ball 0 R) :
      ‖abq.aaZ (g.c7 e) z‖ ≤ t :=
    (hcoeff z (hball hz).1).2.1.le
  have zO : LipschitzOnWith L d (Metric.ball 0 R) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z hz w hw
    apply (g.cYB p (e z) (e w)).trans
    exact g.toReal_edist_le_of_pullback_upper Metric.isOpen_ball (convex_ball 0 R)
      (he.mono hsource) hA0 (fun y hy v => (d7 y hy v).2) hz hw
  have aUd : ConcaveOn ℝ (Metric.ball 0 R) (fun z => d z - C * ‖z‖ ^ 2 / 2) := by
    apply Poincare.Analysis.kTR (convex_ball 0 R)
    · exact (g.aSv p).comp_continuousOn (he.continuousOn.mono hsource)
    · intro z hz
      obtain ⟨V, rho, hV, hzV, jD, ayF, arJ, oR, agQ⟩ :=
        g.g71 D hcomplete hK hsec p (e z) (hne z hz).symm
      have cy8 := jD.contMDiffAt (hV.mem_nhds hzV)
      have hez := he.contMDiffAt (e.open_source.mem_nhds (hsource hz))
      refine ⟨rho ∘ e,
        (contMDiffAt_iff_contDiffAt.mp (cy8.comp z hez)).of_le (by norm_cast),
        ayF, ?_, ?_⟩
      · filter_upwards [hez.continuousAt.preimage_mem_nhds (hV.mem_nhds hzV)] with y hy
        exact arJ (e y) hy
      · intro v
        apply D.kTS e he hei (hsource hz)
          cy8 oR hH hA ht.le (fun w => (d7 z hz w).2) (hconn z hz)
        intro w
        apply (agQ w).trans
        apply mul_le_mul_of_nonneg_right (hball hz).2.2.1
        by_cases hw : w = 0
        · simp [hw]
        · exact (g.pos _ w hw).le
  let U := e.target ∩ e.symm ⁻¹' Metric.ball 0 (R / 2)
  have hU : IsOpen U := hei.continuousOn.isOpen_inter_preimage e.open_target Metric.isOpen_ball
  have hxU : x ∈ U := by
    refine ⟨he0 ▸ e.map_source hzero, ?_⟩
    change e.symm x ∈ Metric.ball 0 (R / 2)
    rw [← he0, e.left_inv hzero]
    exact Metric.mem_ball_self (half_pos hR)
  have abo (y : M) (hy : y ∈ U) : e.symm y ∈ Metric.ball 0 R :=
    Metric.ball_subset_ball (half_le_self hR.le) hy.2
  have hpU : p ∉ U := by
    intro hp
    exact hne (e.symm p) (abo p hp) (e.right_inv hp.1)
  have hUW : U ⊆ W := by
    intro y hy
    have hh := (hball (abo y hy)).2.2.2.1
    simpa only [e.right_inv hy.1] using hh
  refine ⟨U, hU, hxU, hpU, hUW, ?_⟩
  intro ε hε
  have be4 : ∀ i z, z ∈ Metric.ball (0 : Qa ℝ (Fin n)) (R / 2) →
      ∀ y ∈ Metric.ball 0 R, ‖w i z - w i y‖ ≤ η / (2 * A) := by
    intro i z hz y hy
    have hz' := (hball (Metric.ball_subset_ball (half_le_self hR.le) hz)).2.2.2.2 i
    have hy' := (hball hy).2.2.2.2 i
    have htri := norm_sub_le_norm_sub_add_norm_sub (w i z) (w i 0) (w i y)
    rw [norm_sub_rev (w i 0)] at htri
    have heq : η / (4 * A) + η / (4 * A) = η / (2 * A) := by
      field_simp
      ring
    linarith
  have tqs : ∀ i y, y ∈ Metric.ball (0 : Qa ℝ (Fin n)) R →
      ∃ q : Qa ℝ (Fin n) → ℝ,
        DifferentiableAt ℝ q y ∧ q y = d y ∧ (∀ᶠ z in 𝓝 y, d z ≤ q z) ∧
        ‖fderiv ℝ q y‖ ≤ A ∧ |fderiv ℝ q y (w i y)| ≤ B i := by
    intro i y hy
    obtain ⟨V, q, hV, hyV, hq, ayF, arJ, hunit, hpair⟩ :=
      hsupport (e y) (hball hy).2.2.2.1
    have cXU := hq.contMDiffAt (hV.mem_nhds hyV)
    have oR : g.cV (e y) (D.gradient q (e y)) ≤ (1 : ℝ) := by
      change Real.sqrt _ ≤ 1
      rw [hunit, Real.sqrt_one]
    have hbound : |mvfderiv (𝓡 n) q (e y)
        (mfderiv (𝓡 n) (𝓡 n) e y (w i y))| ≤ B i := by
      rw [hpush i y (hsource hy), ← D.aha q]
      exact hpair i
    obtain ⟨hqE, tqt, tqu, tqv, tqw⟩ :=
      D.tqx e
        (he.contMDiffAt (e.open_source.mem_nhds (hsource hy))) cXU ayF
        (Filter.eventually_of_mem (hV.mem_nhds hyV) arJ)
        (by norm_num : (0 : ℝ) ≤ 1) hA oR
        (fun v => (d7 y hy v).2) hbound
    exact ⟨q ∘ e, hqE, tqt, tqu, by simpa only [one_mul] using tqv, tqw⟩
  obtain ⟨u, hu, hLu, zL, kJ, hdir⟩ :=
    Poincare.tqy
      (half_lt_self hR) zO aUd w B hA0 be4 tqs hε
  let rho := u ∘ e.symm
  have jD : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho U := by
    intro y hy
    exact ((contMDiffAt_iff_contDiffAt.mpr hu.contDiffAt).comp y
      (hei.contMDiffAt (e.open_target.mem_nhds hy.1))).contMDiffWithinAt
  have hbounds (y : M) (hy : y ∈ U) :
      g.cV y (D.gradient rho y) ≤ 1 + η ∧
      ∀ v : Qc (𝓡 n) y,
        D.k8 rho y v v ≤ (H0 + η) * g.inner y v v := by
    let z := e.symm y
    have hz : z ∈ e.source := e.map_target hy.1
    have heq : (rho ∘ e) =ᶠ[𝓝 z] u := by
      filter_upwards [e.open_source.mem_nhds hz] with w hw
      exact congrArg u (e.left_inv hw)
    have fO : ‖fderiv ℝ (rho ∘ e) z‖ ≤ (L : ℝ) := by
      rw [heq.fderiv_eq]
      exact norm_fderiv_le_of_lipschitz ℝ hLu
    have bVN : ∀ v : Qa ℝ (Fin n),
        fderiv ℝ (fderiv ℝ (rho ∘ e)) z v v ≤ C * ‖v‖ ^ 2 := by
      rw [heq.fderiv.fderiv_eq]
      exact kJ z hy.2
    have cy8 : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho (e z) := by
      rw [show e z = y from e.right_inv hy.1]
      exact jD.contMDiffAt (hU.mem_nhds hy)
    have dOc := D.kTT e he hei hz cy8
      hb hC L.coe_nonneg ht.le (fun v => (d7 z (abo y hy) v).1)
      fO bVN (hconn z (abo y hy))
    let P : M → Prop := fun q =>
      g.cV q (D.gradient rho q) ≤ 1 + η ∧
      ∀ v : Qc (𝓡 n) q,
        D.k8 rho q v v ≤ (H0 + η) * g.inner q v v
    have hP : P (e z) := by
      refine ⟨dOc.1.trans hG9, ?_⟩
      intro v
      apply (dOc.2 v).trans
      apply mul_le_mul_of_nonneg_right hH4
      by_cases hv : v = 0
      · simp [hv]
      · exact (g.pos _ v hv).le
    exact (congrArg P (e.right_inv hy.1)).mp hP
  have tqz (i : ι) (y : M) (hy : y ∈ U) :
      |g.inner y (D.gradient rho y) (D.gradient (f i) y)| ≤ B i + η := by
    let z := e.symm y
    have hz : z ∈ e.source := e.map_target hy.1
    have fb7 : (rho ∘ e) =ᶠ[𝓝 z] u := by
      filter_upwards [e.open_source.mem_nhds hz] with a ha
      exact congrArg u (e.left_inv ha)
    have cy8 := jD.contMDiffAt (hU.mem_nhds hy)
    have tqA : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho (e z) := by
      simpa only [z, e.right_inv hy.1] using cy8
    have heq := congrArg (fun T => T (w i z))
      (mfderiv_comp z (tqA.mdifferentiableAt (by simp))
        ((he.contMDiffAt (e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)))
    rw [mfderiv_eq_fderiv] at heq
    change fderiv ℝ (rho ∘ e) z (w i z) =
      mvfderiv (𝓡 n) rho (e z) (mfderiv (𝓡 n) (𝓡 n) e z (w i z)) at heq
    rw [fb7.fderiv_eq, hpush i z hz, ← D.aha rho] at heq
    have aq1 := hdir i z hy.2
    have agt : 0 < A := by linarith
    have cQ : A * (η / (2 * A)) ≤ η := by
      have hIh : A * (η / (2 * A)) = η / 2 := by field_simp
      rw [hIh]
      linarith
    have jnl := aq1.trans (add_le_add le_rfl cQ)
    rw [heq] at jnl
    let P : M → Prop := fun y =>
      |g.inner y (D.gradient rho y) (D.gradient (f i) y)| ≤ B i + η
    exact (congrArg P (e.right_inv hy.1)).mp jnl
  refine ⟨rho, jD, ?_, fun y hy => (hbounds y hy).1,
    fun y hy => (hbounds y hy).2, tqz⟩
  intro y hy
  have heq : e (e.symm y) = y := e.right_inv hy.1
  have eo9 := zL (e.symm y) (abo y hy)
  change |u (e.symm y) - (g.edist p y).toReal| ≤ ε
  simpa only [Real.dist_eq, d, heq] using eo9
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem n9P
    {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qh M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ y : M, ∀ v w : Qc (𝓡 n) y,
      -K ≤ D.oH y v w)
    (p x : M) (hpx : p ≠ x) {η : ℝ} (hη : 0 < η) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ p ∉ U ∧
      ∀ ε : ℝ, 0 < ε → ∃ rho : M → ℝ,
        Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho U ∧
        (∀ y ∈ U, |rho y - (g.edist p y).toReal| ≤ ε) ∧
        (∀ y ∈ U, g.cV y (D.gradient rho y) ≤ 1 + η) ∧
        ∀ y ∈ U, ∀ v : Qc (𝓡 n) y,
          D.k8 rho y v v ≤
            (4 / (3 * (g.edist p x).toReal) + K * (g.edist p x).toReal / 4 + η) *
              g.inner y v v := by
  let d0 := (g.edist p x).toReal
  have hd0 : 0 < d0 := by
    have hpos : 0 < g.edist p x := by
      let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      let : Qo (Qa ℝ (Fin n))
          (Qc (𝓡 n) : M → Type _) :=
        ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
      let : Qv M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
      exact edist_pos.mpr hpx
    exact ENNReal.toReal_pos hpos.ne' (g.edist_ne_top p x)
  let H0 := 4 / (3 * d0) + K * d0 / 4
  have hH0 : 0 ≤ H0 := by dsimp [H0]; positivity
  obtain ⟨t, ht, eKu, hG9, hH4⟩ :=
    kTQ hH0 hη
  let A := 1 + t
  let H := H0 + t
  let C := H * A + A * t
  let L : ℝ≥0 := ⟨Real.sqrt A, Real.sqrt_nonneg A⟩
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hA0 : 0 ≤ A := by linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : 0 < 1 - t := by linarith
  obtain ⟨e, R0, hR0, bmh, he0, he, hei, hcoeff⟩ :=
    g.jjE x ht
  have hzero : (0 : Qa ℝ (Fin n)) ∈ e.source :=
    bmh (Metric.mem_ball_self hR0)
  let d : Qa ℝ (Fin n) → ℝ := fun z => (g.edist p (e z)).toReal
  have a6j : ContinuousAt d 0 :=
    (g.aSv p).continuousAt.comp
      (he.contMDiffAt (e.open_source.mem_nhds hzero)).continuousAt
  have cy7 : d 0 = d0 := by dsimp [d]; rw [he0]
  have akF : 0 < d 0 := cy7.symm ▸ hd0
  have biK : ContinuousAt (fun z => 4 / (3 * d z) + K * d z / 4) 0 :=
    (continuousAt_const.div (continuousAt_const.mul a6j)
      (mul_ne_zero (by norm_num) akF.ne')).add
      ((continuousAt_const.mul a6j).div_const 4)
  have hev : ∀ᶠ z in 𝓝 (0 : Qa ℝ (Fin n)),
      z ∈ Metric.ball 0 R0 ∧ 0 < d z ∧ 4 / (3 * d z) + K * d z / 4 ≤ H := by
    filter_upwards [Metric.ball_mem_nhds (0 : Qa ℝ (Fin n)) hR0,
      continuousAt_const.eventually_lt a6j akF,
      biK.eventually_lt continuousAt_const (show _ < H by
        rw [cy7]
        dsimp [H, H0]
        linarith)] with z hz hdz hHz
    exact ⟨hz, hdz, hHz.le⟩
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hsource : Metric.ball (0 : Qa ℝ (Fin n)) R ⊆ e.source :=
    fun z hz => bmh (hball hz).1
  have hne (z : Qa ℝ (Fin n)) (hz : z ∈ Metric.ball 0 R) : e z ≠ p := by
    intro heq
    have h := (hball hz).2.1
    dsimp [d] at h
    rw [heq] at h
    simp only [edist, Manifold.riemannianEDist_self, ENNReal.toReal_zero,
      lt_self_iff_false] at h
  have d7 (z : Qa ℝ (Fin n)) (hz : z ∈ Metric.ball 0 R)
      (v : Qa ℝ (Fin n)) :
      (1 - t) * ‖v‖ ^ 2 ≤ g.c7 e z v v ∧
        g.c7 e z v v ≤ A * ‖v‖ ^ 2 :=
    (hcoeff z (hball hz).1).2.2 v
  have hconn (z : Qa ℝ (Fin n)) (hz : z ∈ Metric.ball 0 R) :
      ‖abq.aaZ (g.c7 e) z‖ ≤ t :=
    (hcoeff z (hball hz).1).2.1.le
  have zO : LipschitzOnWith L d (Metric.ball 0 R) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z hz w hw
    apply (g.cYB p (e z) (e w)).trans
    exact g.toReal_edist_le_of_pullback_upper Metric.isOpen_ball (convex_ball 0 R)
      (he.mono hsource) hA0 (fun y hy v => (d7 y hy v).2) hz hw
  have aUd : ConcaveOn ℝ (Metric.ball 0 R) (fun z => d z - C * ‖z‖ ^ 2 / 2) := by
    apply Poincare.Analysis.kTR (convex_ball 0 R)
    · exact (g.aSv p).comp_continuousOn (he.continuousOn.mono hsource)
    · intro z hz
      obtain ⟨V, rho, hV, hzV, jD, ayF, arJ, oR, agQ⟩ :=
        g.g71 D hcomplete hK hsec p (e z) (hne z hz).symm
      have cy8 := jD.contMDiffAt (hV.mem_nhds hzV)
      have hez := he.contMDiffAt (e.open_source.mem_nhds (hsource hz))
      refine ⟨rho ∘ e,
        (contMDiffAt_iff_contDiffAt.mp (cy8.comp z hez)).of_le (by norm_cast),
        ayF, ?_, ?_⟩
      · filter_upwards [hez.continuousAt.preimage_mem_nhds (hV.mem_nhds hzV)] with y hy
        exact arJ (e y) hy
      · intro v
        apply D.kTS e he hei (hsource hz)
          cy8 oR hH hA ht.le (fun w => (d7 z hz w).2) (hconn z hz)
        intro w
        apply (agQ w).trans
        apply mul_le_mul_of_nonneg_right (hball hz).2.2
        by_cases hw : w = 0
        · simp [hw]
        · exact (g.pos _ w hw).le
  let U := e.target ∩ e.symm ⁻¹' Metric.ball 0 (R / 2)
  have hU : IsOpen U := hei.continuousOn.isOpen_inter_preimage e.open_target Metric.isOpen_ball
  have hxU : x ∈ U := by
    refine ⟨he0 ▸ e.map_source hzero, ?_⟩
    change e.symm x ∈ Metric.ball 0 (R / 2)
    rw [← he0, e.left_inv hzero]
    exact Metric.mem_ball_self (half_pos hR)
  have abo (y : M) (hy : y ∈ U) : e.symm y ∈ Metric.ball 0 R :=
    Metric.ball_subset_ball (half_le_self hR.le) hy.2
  have hpU : p ∉ U := by
    intro hp
    exact hne (e.symm p) (abo p hp) (e.right_inv hp.1)
  refine ⟨U, hU, hxU, hpU, ?_⟩
  intro ε hε
  obtain ⟨u, hu, hLu, zL, kJ⟩ :=
    Poincare.n9M
      (half_lt_self hR) zO aUd hε
  let rho := u ∘ e.symm
  have jD : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho U := by
    intro y hy
    exact ((contMDiffAt_iff_contDiffAt.mpr hu.contDiffAt).comp y
      (hei.contMDiffAt (e.open_target.mem_nhds hy.1))).contMDiffWithinAt
  have hbounds (y : M) (hy : y ∈ U) :
      g.cV y (D.gradient rho y) ≤ 1 + η ∧
      ∀ v : Qc (𝓡 n) y,
        D.k8 rho y v v ≤ (H0 + η) * g.inner y v v := by
    let z := e.symm y
    have hz : z ∈ e.source := e.map_target hy.1
    have heq : (rho ∘ e) =ᶠ[𝓝 z] u := by
      filter_upwards [e.open_source.mem_nhds hz] with w hw
      exact congrArg u (e.left_inv hw)
    have fO : ‖fderiv ℝ (rho ∘ e) z‖ ≤ (L : ℝ) := by
      rw [heq.fderiv_eq]
      exact norm_fderiv_le_of_lipschitz ℝ hLu
    have bVN : ∀ v : Qa ℝ (Fin n),
        fderiv ℝ (fderiv ℝ (rho ∘ e)) z v v ≤ C * ‖v‖ ^ 2 := by
      rw [heq.fderiv.fderiv_eq]
      exact kJ z hy.2
    have cy8 : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho (e z) := by
      rw [show e z = y from e.right_inv hy.1]
      exact jD.contMDiffAt (hU.mem_nhds hy)
    have dOc := D.kTT e he hei hz cy8
      hb hC L.coe_nonneg ht.le (fun v => (d7 z (abo y hy) v).1)
      fO bVN (hconn z (abo y hy))
    let P : M → Prop := fun q =>
      g.cV q (D.gradient rho q) ≤ 1 + η ∧
      ∀ v : Qc (𝓡 n) q,
        D.k8 rho q v v ≤ (H0 + η) * g.inner q v v
    have hP : P (e z) := by
      refine ⟨dOc.1.trans hG9, ?_⟩
      intro v
      apply (dOc.2 v).trans
      apply mul_le_mul_of_nonneg_right hH4
      by_cases hv : v = 0
      · simp [hv]
      · exact (g.pos _ v hv).le
    exact (congrArg P (e.right_inv hy.1)).mp hP
  refine ⟨rho, jD, ?_, fun y hy => (hbounds y hy).1, fun y hy => (hbounds y hy).2⟩
  intro y hy
  have heq : e (e.symm y) = y := e.right_inv hy.1
  have eo9 := zL (e.symm y) (abo y hy)
  change |u (e.symm y) - (g.edist p y).toReal| ≤ ε
  simpa only [Real.dist_eq, d, heq] using eo9
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qf M] [Qk M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
theorem n8H (D : aO g)
    (S : Poincare.Manifold.auB n Ω)
    (t : ℝ) (ht : 0 < t) (x : M) :
    (∫ y in Ω, aEs D S t ht x y ∂g.e6) ≤ 1 := by
  obtain ⟨φ, hφ, hD6⟩ := tmf D S.isOpen S.isCompact_closure
  let K : M → ℝ := aEs D S t ht x
  have hK : Qr K := kTe D S t ht x
  have b4k : ∀ y : M, 0 ≤ K y := dN6 D S t ht x
  have hlim : Tendsto (fun j : ℕ => ∫ y in Ω, K y * φ j y ∂g.e6)
      atTop (𝓝 (∫ y in Ω, K y ∂g.e6)) := by
    apply tendsto_integral_of_dominated_convergence K
    · intro j
      exact (hK.mul (φ j).smooth.continuous).aestronglyMeasurable
    · exact jmY D S t ht x
    · intro j
      exact Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (b4k y) (hφ j y).1)]
        exact mul_le_of_le_one_right (b4k y) (hφ j y).2
    · filter_upwards [ae_restrict_mem S.isOpen.measurableSet] with y hy
      simpa only [mul_one] using tendsto_const_nhds.mul (hD6 y hy)
  apply le_of_tendsto hlim
  exact Eventually.of_forall fun j => by
    rw [show (∫ y in Ω, K y * φ j y ∂g.e6) =
        Boundary.av1 D S 0 t ht
          (toDomainL2 D Ω (φ j : aeI D Ω)) x from
      fbS D S t ht x (φ j)]
    exact Boundary.n8Q D S (φ j) 1 zero_le_one
      (fun y => (hφ j y).2) t ht x
end PoincareMT.aO.Dirichlet
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
theorem tli
    {m : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qd (Qa ℝ (Fin (m + 1))) M]
    [Qe (𝓡 (m + 1)) ∞ M] [Qu M]
    {g : RiemannianMetric (m + 1) M} (D : aO g)
    (hm : 0 < m) (hcomplete : mC g) {κ : ℝ} (hκ : 0 ≤ κ)
    (m5 : ∀ x (v : Qc (𝓡 (m + 1)) x),
      -(m : ℝ) * κ * g.inner x v v ≤ D.e4 x v v) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ (O : M) (R : ℝ), 0 < R → ∀ Ω : Set M, IsOpen Ω →
        {z | (g.edist O z).toReal ≤ 2 * R} ⊆ Ω → ∀ u : ℝ × M → ℝ,
        Qg (𝓘(ℝ, ℝ).prod (𝓡 (m + 1))) 𝓘(ℝ, ℝ) ∞ u (Ioi 0 ×ˢ Ω) →
        (∀ t, 0 < t → ∀ x ∈ Ω, 0 < u (t, x)) →
        (∀ t, 0 < t → ∀ x ∈ Ω, Qs (fun s => u (s, x))
          (D.laplacian (fun y => u (t, y)) x) t) →
        ∀ t, 0 < t → ∀ x, (g.edist O x).toReal ≤ R →
          g.inner x (D.gradient (fun y => Real.log (u (t, y))) x)
            (D.gradient (fun y => Real.log (u (t, y))) x) -
            2 * deriv (fun s => Real.log (u (s, x))) t ≤
              4 * ((m + 1 : ℕ) : ℝ) / t +
                4 * ((m + 1 : ℕ) : ℝ) * (e R + (m : ℝ) * κ) := by
  obtain ⟨χ, A, B, C, hA, hB, hC, hχ, hanti, c7u, hone, hzero, hdA, hdB, hdC⟩ :=
    Poincare.Analysis.kSS
  let e := fun R : ℝ => B / R ^ 2 +
    C * (2 * (m : ℝ) / R + (m : ℝ) * Real.sqrt κ) / R +
      (((m + 1 : ℕ) : ℝ) + 2) * (A / R ^ 2)
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, div_eq_mul_inv, inv_pow, mul_zero, zero_add, add_zero, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] using
      ((tendsto_const_nhds.mul (hi.pow 2)).add
        ((tendsto_const_nhds.mul ((tendsto_const_nhds.mul hi).add
          tendsto_const_nhds)).mul hi)).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.mul (hi.pow 2)))
  refine ⟨e, he, ?_⟩
  intro O R hR Ω hΩ an4 u hu hpos alz t ht x hx
  let : Qh M := ⟨⟨O⟩⟩
  have hsupport := g.kNF D hm hcomplete
    (Real.sqrt_nonneg κ) (by simpa only [Real.sq_sqrt hκ] using m5)
  have hself : g.edist O O = 0 := by
    let : Bundle.RiemannianBundle (Qc (𝓡 (m + 1)) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
  have hs := g.n8l D O hχ hanti hone
    hA.le hB.le hC.le (Nat.cast_nonneg m) (Real.sqrt_nonneg κ) hR hdA hdB hdC
    (fun y hy => hsupport O y (by
      intro heq; subst y; rw [hself, ENNReal.toReal_zero] at hy; linarith))
  have dN1 : tsupport (fun y => χ ((g.edist O y).toReal / R)) ⊆
      {z | (g.edist O z).toReal ≤ 2 * R} := by
    apply closure_minimal ?_ (isClosed_le (g.aSv O) continuous_const)
    intro y hy
    change χ ((g.edist O y).toReal / R) ≠ 0 at hy
    by_contra h
    apply hy
    apply hzero
    exact (le_div_iff₀ hR).mpr (le_of_lt (lt_of_not_ge h))
  have hxΩ : x ∈ Ω := an4 (show (g.edist O x).toReal ≤ 2 * R by linarith)
  have h := D.n8u (by omega)
    (mul_nonneg (Nat.cast_nonneg m) hκ) (by positivity) (by positivity)
    (by simpa only [neg_mul] using m5) hΩ hu hpos alz
    (hχ.continuous.comp ((g.aSv O).div_const R))
    (g.n8k hcomplete O hR hzero)
    (dN1.trans an4) (fun y => c7u _) (fun y _ => hs y) t ht x hxΩ
  simp only [Function.comp_apply, hone _ ((div_le_one hR).mpr hx), mul_one] at h
  apply (mul_le_mul_iff_right₀ ht).mp
  have heq : t * (4 * ((m + 1 : ℕ) : ℝ) / t +
      4 * ((m + 1 : ℕ) : ℝ) * (e R + (m : ℝ) * κ)) =
      4 * ((m + 1 : ℕ) : ℝ) * (1 + (e R + (m : ℝ) * κ) * t) := by
    field_simp
  rw [heq]
  exact h
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.asJ
variable {E X : Type*} [Ql E] [Qq ℝ E]
  [FiniteDimensional ℝ E] {f : E → X} {S : Set E}
open Classical in
abbrev Index (D : asJ f S) :=
  D.graph.lJ.pZ.ConnectedComponent
instance (D : asJ f S) : Finite D.Index := D.dsM
def pieces (D : asJ f S) (i : D.Index) : Set E :=
  (D.polygon i).boundary ℝ
theorem aDw (D : asJ f S) (i : D.Index) :
    D.pieces i ⊆ aac f S := by
  intro x hx
  exact D.space.subset (D.cover.symm.subset (mem_iUnion.mpr ⟨i, hx⟩))
theorem e2O (D : asJ f S) (i : D.Index) :
    D.pieces i ⊆ S := fun _ hx ↦ (D.aDw i hx).1
theorem cES (D : asJ f S) (i : D.Index)
    (x : E) (hx : x ∈ S) :
    f x ∈ f '' D.pieces i ↔ x ∈ D.pieces i ∪ D.pieces (D.mate i) := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    by_cases hxy : y = x
    · exact Or.inl (hxy ▸ hy)
    · have hyG : y ∈ D.graph.space := D.space.symm.subset (D.aDw i hy)
      have heq := D.unique ⟨y, hyG⟩ x hx hxy hyx
      exact Or.inr (heq.symm ▸ (D.bU3 i ⟨y, hyG⟩).mp hy)
  · rintro (hxi | hxm)
    · exact ⟨x, hxi, rfl⟩
    · exact (D.gU1 i).subset ⟨x, hxm, rfl⟩
theorem f9f (D : asJ f S) (i : D.Index) :
    Qi (D.pieces i) := (D.topology i).1
theorem cwY (D : asJ f S) (i : D.Index) :
    IsConnected (D.pieces i) := (D.topology i).2.1
end PoincareMT.aY.dO.Annuli.asJ
end
