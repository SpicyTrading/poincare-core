/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Piecewise
import PoincareCore.Part167
import PoincareCore.Part168
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => MeasurableSpace
local notation:max "Qg" => BorelSpace
local notation:max "Qh" => ConnectedSpace
local notation:max "Qi" => ContMDiff
local notation:max "Qj" => IsCompact
local notation:max "Qk" => ContMDiffOn
local notation:max "Ql" => ContinuousOn
local notation:max "Qm" => ContDiff
local notation:max "Qn" => ContDiffAt
local notation:max "Qo" => ContMDiffAt
local notation:max "Qp" => HasDerivWithinAt
local notation:max "Qq" => NormedAddCommGroup
local notation:max "Qr" => IsLocalDiffeomorphAt
local notation:max "Qs" => OpenPartialHomeomorph
local notation:max "Qt" => AddCircle
local notation:max "Qu" => Continuous
local notation:max "Qv" => HasDerivAt
local notation:max "Qw" => NormedSpace
local notation:max "Qx" => Diffeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency true
open scoped Topology unitInterval
noncomputable section
universe u
namespace PoincareMT
def sjZ (X : Type u) [Qb X] (n : ℕ) :
    cRg X n where
  whisker := GenLoop.cdU
  oMI := GenLoop.aeOr
def dLI (X : Type u) [Qb X] (n : ℕ) :
    bfF X n where
  whisker := sjZ X n
  map_refl a := Quotient.inductionOn a fun a =>
    Quotient.sound (GenLoop.aeOs a)
  map_trans p q a := Quotient.inductionOn a fun a =>
    Quotient.sound (GenLoop.aeOt p q a)
  esy p a := Quotient.inductionOn a fun a =>
    Quotient.sound (GenLoop.aeOu p a)
  map_one p _ := Quotient.sound (GenLoop.aeOv p)
  map_mul p _ a b := by
    let i : Fin n := Classical.choice inferInstance
    refine Quotient.inductionOn₂ a b ?_
    intro a b
    exact (congrArg (cRg.map (sjZ X n) p)
      (HomotopyGroup.mul_spec (i := i) (p := a) (q := b))).trans
        ((Quotient.sound (GenLoop.aeOw i p b a)).trans
          (HomotopyGroup.mul_spec (i := i)
            (p := GenLoop.cdU p a) (q := GenLoop.cdU p b)).symm)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Topology
open scoped Topology unitInterval
noncomputable section
namespace PoincareMT.Proofs.M59
structure b38 (N S : Type*) [Qb S] where
  map : C((N → I), S)
  pole : S
  surjective : Function.Surjective map
  cf7 : ∀ v ∈ Cube.boundary N, map v = pole
  dQZ : ∀ v w, map v = map w ↔
    v = w ∨ (v ∈ Cube.boundary N ∧ w ∈ Cube.boundary N)
namespace b38
variable {N S X : Type*} [Finite N] [Nonempty N]
  [Qb S] [T2Space S] [Qb X]
  (q : b38 N S) {x : X}
omit [Finite N] [Nonempty N] in
theorem isQuotientMap : IsQuotientMap q.map :=
  IsQuotientMap.of_surjective_continuous q.surjective q.map.continuous
omit [Finite N] [Nonempty N] [T2Space S] in
theorem factorsThrough (g : GenLoop N X x) : Function.FactorsThrough g.val q.map := by
  intro v w h
  rcases (q.dQZ v w).mp h with rfl | ⟨hv, hw⟩
  · rfl
  · exact (GenLoop.boundary g v hv).trans (GenLoop.boundary g w hw).symm
def descend (g : GenLoop N X x) : C(S, X) :=
  q.isQuotientMap.lift g.val (q.factorsThrough g)
omit [Finite N] [Nonempty N] in
theorem dwE (g : GenLoop N X x) (v : N → I) :
    q.descend g (q.map v) = g v :=
  ContinuousMap.congr_fun (q.isQuotientMap.lift_comp g.val (q.factorsThrough g)) v
def pullback (f : C(S, X)) : GenLoop N X (f q.pole) :=
  ⟨f.comp q.map, fun v hv => congrArg f (q.cf7 v hv)⟩
omit [Nonempty N] in
theorem aeOQ (f : C(S, X)) (p : Path (f q.pole) x) :
    ∃ g : GenLoop N X x, f.Homotopic (q.descend g) := by
  let g := GenLoop.cdU p (q.pullback f)
  refine ⟨g, (GenLoop.d19 p (q.pullback f)).sjT
    q.map q.surjective q.dQZ f (q.descend g) (fun _ => rfl) ?_⟩
  intro v
  exact (q.dwE g v).symm
omit [Finite N] [Nonempty N] in
theorem aePk : Qu (q.descend : GenLoop N X x → C(S, X)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let Q := Prod.map (id : GenLoop N X x → GenLoop N X x) q.map
  have kZ : IsProperMap Q := isProperMap_id.prodMap q.map.continuous.isProperMap
  have hQ : IsQuotientMap Q := kZ.isClosedMap.isQuotientMap kZ.continuous
    (Function.Surjective.prodMap Function.surjective_id q.surjective)
  apply hQ.continuous_iff.mpr
  have heq : (fun v : GenLoop N X x × (N → I) =>
      q.descend v.1 (q.map v.2)) = fun v => v.1 v.2 := by
    funext v
    exact q.dwE v.1 v.2
  change Continuous (fun v : GenLoop N X x × (N → I) => q.descend v.1 (q.map v.2))
  rw [heq]
  exact continuous_eval
def eGB : C(GenLoop N X x, C(S, X)) := ⟨q.descend, q.aePk⟩
omit [Finite N] [Nonempty N] in
theorem eGC : q.descend (GenLoop.const : GenLoop N X x) =
    ContinuousMap.const S x := by
  ext z
  obtain ⟨v, rfl⟩ := q.surjective z
  exact q.dwE GenLoop.const v
end b38
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
universe u
namespace PoincareMT.Proofs.M59
open M02.Topology
variable {J : Type u} [PartialOrder J] [Fintype J]
theorem d2f (s : Finset J)
    (z : (aJm J).space) :
    z ∈ bpO s ↔ ∃ i ∈ s, 0 < z.val i := by
  exact Finset.sum_pos_iff_of_nonneg
    (fun i _ => ((bQB J z.val).mp z.property).1 i)
theorem ske {s t : Finset J} (h : s ⊆ t) :
    bpO s ⊆ bpO t := by
  intro z hz
  obtain ⟨i, hi, hpos⟩ := (d2f s z).mp hz
  exact (d2f t z).mpr ⟨i, h hi, hpos⟩
open scoped Classical in
theorem aeQq (s t : Finset J) :
    bpO (s ∪ t) =
      bpO s ∪ bpO t := by
  ext z
  simp only [d2f, Finset.mem_union, Set.mem_union,
    or_and_right, exists_or]
theorem aeQr :
    bpO (Finset.univ : Finset J) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  change 0 < ∑ i : J, z.val i
  rw [((bQB J z.val).mp z.property).2.1]
  exact zero_lt_one
open scoped Classical in
theorem aePI (s : Finset J) (v : J) :
    bpO (s.erase v) ∪
        bpO (s.filter (v ≤ ·)) = bpO s := by
  rw [← aeQq]
  congr 1
  ext j
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter]
  constructor
  · rintro (⟨_, hj⟩ | ⟨hj, _⟩) <;> exact hj
  · intro hj
    by_cases h : j = v
    · exact Or.inr ⟨hj, h.ge⟩
    · exact Or.inl ⟨h, hj⟩
open scoped Classical in
theorem aePJ (s : Finset J) (v : J)
    (aFM : ∀ j ∈ s, j ≤ v → j = v) :
    bpO (s.erase v) ∩
        bpO (s.filter (v ≤ ·)) =
      bpO (s.filter (v < ·)) := by
  ext z
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨i, hi, hzi⟩ := (d2f _ z).mp ha
    obtain ⟨j, hj, hzj⟩ := (d2f _ z).mp hb
    obtain ⟨his, hiv⟩ := Finset.mem_filter.mp hj
    by_cases hvj : v = j
    · subst j
      have hc := ((bQB J z.val).mp z.property).2.2 i v
        (ne_of_gt hzi) (ne_of_gt hzj)
      have hne := (Finset.mem_erase.mp hi).1
      have hsi := (Finset.mem_erase.mp hi).2
      rcases hc with hiv | hvi
      · exact (hne (aFM i hsi hiv)).elim
      · exact (d2f _ z).mpr
          ⟨i, Finset.mem_filter.mpr ⟨hsi, lt_of_le_of_ne hvi hne.symm⟩, hzi⟩
    · exact (d2f _ z).mpr
        ⟨j, Finset.mem_filter.mpr ⟨his, lt_of_le_of_ne hiv hvj⟩, hzj⟩
  · intro hz
    obtain ⟨j, hj, hzj⟩ := (d2f _ z).mp hz
    obtain ⟨hsj, hvj⟩ := Finset.mem_filter.mp hj
    exact ⟨(d2f _ z).mpr
      ⟨j, Finset.mem_erase.mpr ⟨ne_of_gt hvj, hsj⟩, hzj⟩,
      (d2f _ z).mpr
      ⟨j, Finset.mem_filter.mpr ⟨hsj, hvj.le⟩, hzj⟩⟩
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
variable {E X : Type u} [Qb E] [Qb X]
  (p : C(E, X)) (A : SSet.{u}) (χ : A ⟶ TopCat.toSSet.obj (TopCat.of X))
  (d : C(E, E)) (hd : p.comp d = p)
def kEm : co8 p A χ ⟶ co8 p A χ where
  app n := ↾fun z => ⟨(z.val.1,
    (TopCat.toSSet.map (TopCat.ofHom d)).app n z.val.2), by
    have hmap : TopCat.toSSet.map (TopCat.ofHom d) ≫
        TopCat.toSSet.map (TopCat.ofHom p) = TopCat.toSSet.map (TopCat.ofHom p) := by
      rw [← Functor.map_comp]
      exact congrArg TopCat.toSSet.map (congrArg TopCat.ofHom hd)
    exact (congrArg (fun f => f.app n z.val.2) hmap).trans z.property⟩
  naturality {n m} f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (TopCat.toSSet.map (TopCat.ofHom d)).app m
          ((TopCat.toSSet.obj (TopCat.of E)).map f z.val.2) =
        (TopCat.toSSet.obj (TopCat.of E)).map f
          ((TopCat.toSSet.map (TopCat.ofHom d)).app n z.val.2)
      exact NatTrans.naturality_apply (TopCat.toSSet.map (TopCat.ofHom d)) f z.val.2
theorem aeNY :
    kEm p A χ d hd ≫ dH7 p A χ =
      dH7 p A χ ≫ TopCat.toSSet.map (TopCat.ofHom d) := by
  rfl
theorem aeQo (hfree : ∀ x, d x ≠ x) (n : ℕ)
    (z : (co8 p A χ) _⦋n⦌) :
    (kEm p A χ d hd).app _ z ≠ z := by
  intro h
  have hs := congrArg (fun z => (TopCat.of E).toSSetObjEquiv _ z.val.2
    (stdSimplex.vertex 0)) h
  exact hfree _ hs
theorem aeN1
    [∀ n, Finite ((co8 p A χ).nonDegenerate n)]
    (hfree : ∀ x, d x ≠ x) (N : ℕ) :
    ChainComplex.fBI
      (SSet.normalizedChainComplexMap (kEm p A χ d hd)
        akY.{u}) N = 0 :=
  aeP1 _ N
    (fun n _ s => aeQo p A χ d hd hfree n s.val)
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
  (p : C(E, X))
theorem aeQB
    (hp : IsCoveringMap p) {n : ℕ}
    (s t : (TopCat.toSSet.obj (TopCat.of E)) _⦋n + 1⦌) (i : Fin (n + 2))
    (r8 : (TopCat.toSSet.map (TopCat.ofHom p)).app _ s =
      (TopCat.toSSet.map (TopCat.ofHom p)).app _ t)
    (n8 : (TopCat.toSSet.obj (TopCat.of E)).δ i s =
      (TopCat.toSSet.obj (TopCat.of E)).δ i t) : s = t := by
  apply ((TopCat.of E).toSSetObjEquiv _).injective
  apply ContinuousMap.coe_injective
  have hpoint := congrArg
    (fun z => (TopCat.of E).toSSetObjEquiv _ z (stdSimplex.vertex 0)) n8
  apply hp.eq_of_comp_eq ((TopCat.of E).toSSetObjEquiv _ s).continuous
    ((TopCat.of E).toSSetObjEquiv _ t).continuous _ _ hpoint
  exact congrArg (fun z => ((TopCat.of X).toSSetObjEquiv _ z).toFun) r8
variable (A : SSet.{u}) (χ : A ⟶ TopCat.toSSet.obj (TopCat.of X))
theorem aeQC (hp : IsCoveringMap p)
    {n : ℕ} (z : (co8 p A χ) _⦋n⦌)
    (hbase : z.val.1 ∈ A.degenerate n) :
    z ∈ (co8 p A χ).degenerate n := by
  cases n with
  | zero => simp only [SSet.degenerate_zero, Set.mem_empty_iff_false] at hbase
  | succ n =>
      let D := co8 p A χ
      rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hbase ⊢
      obtain ⟨i, s, hs⟩ := hbase
      let w := D.δ i.castSucc z
      have aYT : (D.σ i w).val.1 = z.val.1 := by
        change A.σ i (A.δ i.castSucc z.val.1) = z.val.1
        rw [← hs, A.δ_comp_σ_self_apply]
      refine ⟨i, w, ?_⟩
      apply Subtype.ext
      apply Prod.ext aYT
      apply aeQB p hp _ _ i.castSucc
      · exact (D.σ i w).property.trans
          ((congrArg (fun s => χ.app _ s) aYT).trans z.property.symm)
      · change (TopCat.toSSet.obj (TopCat.of E)).δ i.castSucc
          ((TopCat.toSSet.obj (TopCat.of E)).σ i w.val.2) =
            (TopCat.toSSet.obj (TopCat.of E)).δ i.castSucc z.val.2
        rw [SSet.δ_comp_σ_self_apply]
        rfl
theorem aeQc (hp : IsCoveringMap p) (d : ℕ)
    [A.HasDimensionLT d] : (co8 p A χ).HasDimensionLT d where
  degenerate_eq_top n hn := by
    apply Set.eq_univ_of_forall
    intro z
    apply aeQC p A χ hp z
    rw [A.degenerate_eq_univ_of_hasDimensionLT d n hn]
    exact Set.mem_univ _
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
variable {J : Type u} [PartialOrder J]
def buI (s : Finset J) : (nerve J).Subcomplex where
  obj _ := {z | ∀ i, z.obj i ∈ s}
  map f _ hz i := hz (f.unop i)
theorem skr {s t : Finset J} (h : s ⊆ t) :
    buI s ≤ buI t :=
  fun _ _ hz i => h (hz i)
open scoped Classical in
theorem aeQz (s t : Finset J) :
    buI (s ∩ t) = buI s ⊓ buI t := by
  ext n z
  change (∀ i, z.obj i ∈ s ∩ t) ↔ (∀ i, z.obj i ∈ s) ∧ ∀ i, z.obj i ∈ t
  simp only [Finset.mem_inter, forall_and]
open scoped Classical in
theorem aeQA (s : Finset J) (v : J)
    (aFM : ∀ j ∈ s, j ≤ v → j = v) :
    buI (s.erase v) ⊔ buI (s.filter (v ≤ ·)) =
      buI s := by
  classical
  apply le_antisymm
  · exact sup_le (skr (Finset.erase_subset v s))
      (skr (Finset.filter_subset _ _))
  · intro n z hz
    change (∀ i, z.obj i ∈ s.erase v) ∨ ∀ i, z.obj i ∈ s.filter (v ≤ ·)
    by_cases h : ∀ i, z.obj i ≠ v
    · exact Or.inl (fun i => Finset.mem_erase.mpr ⟨h i, hz i⟩)
    · push Not at h
      obtain ⟨j, hj⟩ := h
      refine Or.inr (fun i => Finset.mem_filter.mpr ⟨hz i, ?_⟩)
      rcases le_total j i with hji | hij
      · simpa only [hj] using z.monotone hji
      · have heq := aFM (z.obj i) (hz i) (by simpa only [hj] using z.monotone hij)
        exact heq.ge
open scoped Classical in
theorem aePP (s : Finset J) (v : J) :
    buI (s.erase v) ⊓ buI (s.filter (v ≤ ·)) =
      buI (s.filter (v < ·)) := by
  rw [← aeQz]
  congr 1
  ext j
  simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hne, hs⟩, _, hle⟩
    exact ⟨hs, lt_of_le_of_ne hle hne.symm⟩
  · rintro ⟨hs, hlt⟩
    exact ⟨⟨ne_of_gt hlt, hs⟩, hs, hlt.le⟩
variable {E X : Type u} [Qb E] [Qb X]
  (p : C(E, X)) (χ : nerve J ⟶ TopCat.toSSet.obj (TopCat.of X))
def eGD (s : Finset J) : (co8 p (nerve J) χ).Subcomplex :=
  (buI s).preimage (nI8 p (nerve J) χ)
open scoped Classical in
theorem aePO (s : Finset J) (v : J)
    (aFM : ∀ j ∈ s, j ≤ v → j = v) :
    eGD p χ (s.erase v) ⊔
        eGD p χ (s.filter (v ≤ ·)) = eGD p χ s := by
  have h := congrArg (fun A : (nerve J).Subcomplex =>
    A.preimage (nI8 p (nerve J) χ)) (aeQA s v aFM)
  exact h
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory
open scoped Simplicial MonoidalCategory
universe u
namespace PoincareMT.Proofs.M59
variable {E X F : Type u} [Qb E] [Qb X]
  [Qb F] [DiscreteTopology F]
  (p : C(E, X)) (A : SSet.{u}) (χ : A ⟶ TopCat.toSSet.obj (TopCat.of X))
  (e : E ≃ₜ X × F) (he : ∀ z, p z = (e z).1)
def nJi (n : SimplexCategoryᵒᵖ)
    (z : (co8 p A χ).obj n) : F :=
  (e ((TopCat.of E).toSSetObjEquiv n z.val.2 (stdSimplex.vertex 0))).2
def jcP (n : SimplexCategoryᵒᵖ) (a : A.obj n) (b : F) :
    (TopCat.toSSet.obj (TopCat.of E)).obj n :=
  ((TopCat.of E).toSSetObjEquiv n).symm
    ((⟨e.symm, e.symm.continuous⟩ : C(X × F, E)).comp
      (((TopCat.of X).toSSetObjEquiv n (χ.app n a)).prodMk (ContinuousMap.const _ b)))
include he in
omit [DiscreteTopology F] in
theorem aeP9 (n : SimplexCategoryᵒᵖ) (a : A.obj n) (b : F) :
    (TopCat.toSSet.map (TopCat.ofHom p)).app n (jcP A χ e n a b) =
      χ.app n a := by
  apply ((TopCat.of X).toSSetObjEquiv n).injective
  ext t
  change p (e.symm (((TopCat.of X).toSSetObjEquiv n (χ.app n a) t), b)) = _
  rw [he, e.apply_symm_apply]
def nJj : co8 p A χ ≅
    (SimplicialObject.const (Type u)).obj F ⊗ A where
  hom := {
    app n := ↾fun z => (show F × A.obj n from
      (nJi p A χ e n z, z.val.1))
    naturality {n m} f := by
      apply ConcreteCategory.hom_ext
      intro z
      apply Prod.ext
      · change (e ((TopCat.of E).toSSetObjEquiv n z.val.2
          (stdSimplex.map f.unop (stdSimplex.vertex 0)))).2 =
          (e ((TopCat.of E).toSSetObjEquiv n z.val.2 (stdSimplex.vertex 0))).2
        exact kEu F
          ⟨fun t => (e ((TopCat.of E).toSSetObjEquiv n z.val.2 t)).2,
            continuous_snd.comp (e.continuous.comp
              ((TopCat.of E).toSSetObjEquiv n z.val.2).continuous)⟩ _ _
      · rfl }
  inv := {
    app n := ↾fun (z : F × A.obj n) => ⟨(z.2, jcP A χ e n z.2 z.1),
      aeP9 p A χ e he n z.2 z.1⟩
    naturality {n m} f := by
      apply ConcreteCategory.hom_ext
      intro z
      apply Subtype.ext
      change (A.map f z.2, jcP A χ e m (A.map f z.2) z.1) =
        (A.map f z.2, (TopCat.toSSet.obj (TopCat.of E)).map f
          (jcP A χ e n z.2 z.1))
      apply Prod.ext
      · rfl
      apply ((TopCat.of E).toSSetObjEquiv m).injective
      ext t
      have h := congrArg (fun a => (TopCat.of X).toSSetObjEquiv m a t)
        (NatTrans.naturality_apply χ f z.2)
      exact congrArg (fun x => e.symm (x, z.1)) h }
  hom_inv_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    change (z.val.1, jcP A χ e n z.val.1
      (nJi p A χ e n z)) = z.val
    apply Prod.ext
    · rfl
    apply ((TopCat.of E).toSSetObjEquiv n).injective
    ext t
    apply e.injective
    change e (e.symm (_, nJi p A χ e n z)) =
      e ((TopCat.of E).toSSetObjEquiv n z.val.2 t)
    rw [e.apply_symm_apply]
    apply Prod.ext
    · have h := congrArg (fun a => (TopCat.of X).toSSetObjEquiv n a t) z.property
      exact h.symm.trans (he _)
    · exact kEu F
        ⟨fun t => (e ((TopCat.of E).toSSetObjEquiv n z.val.2 t)).2,
          continuous_snd.comp (e.continuous.comp
            ((TopCat.of E).toSSetObjEquiv n z.val.2).continuous)⟩ _ _
  inv_hom_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    apply Prod.ext
    · change (e (e.symm (_, z.1))).2 = z.1
      rw [e.apply_symm_apply]
    · rfl
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology unitInterval
universe u
namespace PoincareMT
variable {M : Type u} [MetricSpace M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem sjI (n : Nat)
    (F : C((Fin n → I) × q9, M)) (p : M)
    {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ G : C((Fin n → I), yW (M := M)),
      (∀ v z, dist (G v z) (F (v, z)) < epsilon) ∧
      ∀ v, (∀ z, F (v, z) = p) → G v = aky p := by
  classical
  let : LocallyCompactSpace (fBF n) :=
    (fBF n).isOpen.locallyCompactSpace
  let f := F.comp (nIR n)
  have hS : Qj (range (fBG n)) :=
    isCompact_range (fBG n).continuous
  obtain ⟨g, _, zL, hfix, hsmooth⟩ := Proofs.M59.aeNK
    𝓘(ℝ, (Fin n → ℝ) × aW) (𝓡 3) f f.continuous hS p he
  let T := Proofs.M59.jcH (fBF n) g p
  let a : (Fin n → I) → (Fin n → ℝ) := fun v i => (v i : ℝ)
  have ha : Qu a := continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i)
  have hT (v : Fin n → I) (z : q9) :
      Qo 𝓘(ℝ, (Fin n → ℝ) × aW) (𝓡 3) 1 T (a v, z.val) :=
    (Proofs.M59.aeNL (fBF n) g p
      (fBG n (v, z))
      (hsmooth _ (mem_range_self (v, z)))).of_le (by simp)
  let G0 : (Fin n → I) → yW (M := M) :=
    fun v => g4z T (a v) (hT v)
  have hG0 : Qu G0 := aeNC T a ha hT
  have ae5 (v : Fin n → I) (z : q9) :
      G0 v z = g (fBG n (v, z)) :=
    (nIT T (a v) (hT v) z).trans
      (Proofs.M59.sjU (fBF n) g p
        (fBG n (v, z)))
  have hf (v : Fin n → I) (z : q9) :
      f (fBG n (v, z)) = F (v, z) := by
    change F (nIR n (fBG n (v, z))) = F (v, z)
    rw [aeNo]
  let G : (Fin n → I) → yW (M := M) := fun v =>
    if ∀ z, F (v, z) = p then aky p else G0 v
  have sjV (v : Fin n → I) (z : q9) : G v z = G0 v z := by
    dsimp only [G]
    split_ifs with h
    · exact ((ae5 v z).trans (hfix _ ((hf v z).trans (h z)))).symm
    · rfl
  refine ⟨⟨G, sjH hG0 sjV⟩, ?_, ?_⟩
  · intro v z
    change dist (G v z) (F (v, z)) < epsilon
    rw [sjV, ae5, ← hf]
    exact zL _
  · intro v hv
    exact if_pos hv
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Topology unitInterval
noncomputable section
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
def e7W (q : aGf) (x : M)
    (Gamma : beX (M := M)) (ahj : bvG q x Gamma) :
    GenLoop (Fin 2) (yW (M := M)) (aky x) :=
  ⟨Gamma.bCG.daX, fun z hz =>
    (Gamma.bCG.d7K z hz).trans (congrArg aky ahj.1)⟩
theorem gjC (q : aGf) (x : M)
    (Gamma : beX (M := M)) (ahj : bvG q x Gamma)
    (z : Fin 2 → I) : e7W q x Gamma ahj z = boF Gamma (q.map z) := by
  change Gamma.bCG.daX z = Gamma.family (q.map z)
  rw [← ahj.2]
  exact Gamma.bCG.esE z
theorem g4w (q : aGf) (x : M)
    (Gamma : beX (M := M)) (ahj : bvG q x Gamma) :
    (⟨x, Quotient.mk' (e7W q x Gamma ahj)⟩ :
      Σ y : M, HomotopyGroup.Pi 2 (yW (M := M)) (aky y)) =
        bCF Gamma := by
  obtain ⟨hbase, _⟩ := ahj
  subst x
  exact congrArg (Sigma.mk Gamma.basepoint) Gamma.bCG.class_eq.symm
theorem sjK (q : aGf) (x : M)
    (Gamma Delta : beX (M := M))
    (ahj : bvG q x Gamma) (aOs : bvG q x Delta)
    (alR : bCF Gamma = bCF Delta) :
    ∃ H : (boF Gamma).Homotopy (boF Delta),
      ∀ t : I, H (t, q.pole) = aky x := by
  let a := e7W q x Gamma ahj
  let b := e7W q x Delta aOs
  have heq : (⟨x, Quotient.mk' a⟩ :
      Σ y : M, HomotopyGroup.Pi 2 (yW (M := M)) (aky y)) =
        ⟨x, Quotient.mk' b⟩ :=
    (g4w q x Gamma ahj).trans
      (alR.trans (g4w q x Delta aOs).symm)
  have hab : (Quotient.mk' a : HomotopyGroup.Pi 2 _ (aky x)) = Quotient.mk' b :=
    eq_of_heq (Sigma.mk.inj heq).2
  obtain ⟨K⟩ : GenLoop.Homotopic a b := Quotient.exact hab
  let T := GenLoop.aYv.ofRel K
  let H := T.nIQ q.map q.surjective q.dQZ
    (boF Gamma) (boF Delta)
    (gjC q x Gamma ahj) (gjC q x Delta aOs)
  refine ⟨H, ?_⟩
  intro t
  have hzero : (fun _ : Fin 2 => (0 : I)) ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
  calc
    H (t, q.pole) = H (t, q.map (fun _ => 0)) :=
      congrArg (fun c => H (t, c)) (q.cf7 _ hzero).symm
    _ = T.toHomotopy (t, fun _ => 0) := T.aeNn q.map q.surjective q.dQZ
      (boF Gamma) (boF Delta)
      (gjC q x Gamma ahj)
      (gjC q x Delta aOs) t _
    _ = aky x := T.bHs t ⟨_, hzero⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Topology unitInterval
noncomputable section
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem sjB (n : Nat) [Nonempty (Fin n)] (x : M)
    (g : GenLoop (Fin n) (yW (M := M)) (aky x))
    (z : Fin n → I) : a9Q (g z) := by
  let zero : Fin n → I := fun _ => 0
  have hzero : zero ∈ Cube.boundary (Fin n) :=
    ⟨Classical.choice inferInstance, Or.inl rfl⟩
  let : PathConnectedSpace I :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  let p := (PathConnectedSpace.somePath z zero).map g.val.continuous
  apply joW p
  rw [g.property zero hzero]
  exact ⟨fun _ => x, continuous_const, fun _ => rfl⟩
theorem sjC (q : aGf) (x : M)
    (F : C(abk, yW (M := M)))
    (hbase : F q.pole = aky x) : ∀ c, a9Q (F c) := by
  let g : GenLoop (Fin 2) (yW (M := M)) (aky x) :=
    ⟨F.comp q.map, fun z hz => (congrArg F (q.cf7 z hz)).trans hbase⟩
  intro c
  obtain ⟨z, rfl⟩ := q.surjective c
  exact sjB 2 x g z
theorem aeMx (q : aGf) (x : M)
    (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)) :
    ∃ Gamma : beX (M := M),
      bvG q x Gamma ∧ bCF Gamma = ⟨x, alpha⟩ := by
  refine Quotient.inductionOn alpha ?_
  intro g
  let F := q.descend g
  have hbase : F q.pole = aky x := q.sjD g
  have aag : ∀ c, a9Q (F c) := by
    intro c
    obtain ⟨z, rfl⟩ := q.surjective c
    change a9Q (q.descend g (q.map z))
    rw [q.dwE]
    exact sjB 2 x g z
  let Gamma := kD8 q x F hbase aag
  refine ⟨Gamma, sjE q x F hbase aag, ?_⟩
  have bav :
      (⟨Gamma.bCG.daX, Gamma.bCG.d7K⟩ :
        GenLoop (Fin 2) (yW (M := M)) (aky x)) =
      fNk kD9 (kEa x) g := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    exact congrArg dje (q.dwE g z)
  have alR : Gamma.cYb = Quotient.mk' g := by
    exact Gamma.bCG.class_eq.trans
      ((congrArg Quotient.mk' bav).trans
        (Quotient.sound (aeMy 2 x g).symm))
  exact congrArg (Sigma.mk x) alR
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology unitInterval
universe u v
namespace PoincareMT
variable {M : Type u} [MetricSpace M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem aeNd
    (hcompact : Qj (univ : Set M)) :
    ∃ epsilon > 0,
      ∀ {X : Type v} [Qb X] (F G : C(X, yW (M := M))),
        (∀ x z, dist (G x z) (F x z) < epsilon) →
        ∃ H : F.Homotopy G, ∀ t x p,
          F x = aky p → G x = aky p → H (t, x) = aky p := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  obtain ⟨U, hU, hdiag, hhom⟩ := aeNj.{u, v} hcompact
  obtain ⟨epsilon, he, iJ⟩ := isCompact_diagonal.exists_thickening_subset_open hU hdiag
  refine ⟨epsilon, he, ?_⟩
  intro X _ F G hFG
  apply hhom F G
  intro x z
  apply iJ
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(F x z, F x z), rfl, ?_⟩
  simpa only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)] using hFG x z
end PoincareMT
end
section
noncomputable section
open Set
open scoped Manifold ContDiff
namespace Poincare.apI
variable {X : Type*} [MetricSpace X]
def aNs (c : ℝ) (p y : X) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ z : X,
    dist y z < s ∧ c * dist y z < dist p z - dist p y
def aoR (c b : ℝ) (p : X) : ℝ :=
  sSup (insert 0 ((fun y : X => dist p y) ''
    {y | 0 < dist p y ∧ dist p y ≤ b ∧ ¬ aNs c p y}))
private theorem nNz (c b : ℝ) (p : X) :
    BddAbove (insert 0 ((fun y : X => dist p y) ''
      {y | 0 < dist p y ∧ dist p y ≤ b ∧ ¬ aNs c p y})) := by
  refine ⟨max 0 b, ?_⟩
  rintro r (rfl | ⟨y, hy, rfl⟩)
  · exact le_max_left _ _
  · exact hy.2.1.trans (le_max_right _ _)
theorem djB (c b : ℝ) (p : X) :
    0 ≤ aoR c b p :=
  le_csSup (nNz c b p) (mem_insert _ _)
theorem kGD {c b : ℝ} (hb : 0 ≤ b) (p : X) :
    aoR c b p ≤ b := by
  apply csSup_le (insert_nonempty _ _)
  rintro r (rfl | ⟨y, hy, rfl⟩)
  · exact hb
  · exact hy.2.1
theorem nNA {c b : ℝ} {p y : X}
    (hpos : 0 < dist p y) (hcap : dist p y ≤ b)
    (hbad : ¬ aNs c p y) :
    dist p y ≤ aoR c b p :=
  le_csSup (nNz c b p)
    (mem_insert_of_mem _ ⟨y, ⟨hpos, hcap, hbad⟩, rfl⟩)
theorem kGF {c b : ℝ} {p y : X}
    (hinner : aoR c b p < dist p y) (o9 : dist p y ≤ b) :
    aNs c p y := by
  by_contra hbad
  exact (not_le_of_gt hinner) (nNA
    ((djB c b p).trans_lt hinner) o9 hbad)
theorem nM1 {c b r : ℝ} {p : X}
    (hr : 0 ≤ r) (cQ : r < aoR c b p) :
    ∃ y : X, r < dist p y ∧ dist p y ≤ aoR c b p ∧
      dist p y ≤ b ∧ ¬ aNs c p y := by
  obtain ⟨d, hd, hrd⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) cQ
  rcases hd with rfl | ⟨y, hy, rfl⟩
  · exact False.elim ((not_lt_of_ge hr) hrd)
  · exact ⟨y, hrd, nNA hy.1 hy.2.1 hy.2.2, hy.2.1, hy.2.2⟩
theorem nNh {c b r : ℝ} {p : X}
    (hr : 0 ≤ r)
    (aLC : ∀ y : X, r < dist p y → dist p y ≤ b →
      aNs c p y) :
    aoR c b p ≤ r := by
  apply csSup_le (insert_nonempty _ _)
  rintro d (rfl | ⟨y, hy, rfl⟩)
  · exact hr
  · by_contra! hlt
    exact hy.2.2 (aLC y hlt hy.2.1)
end Poincare.apI
namespace PoincareMT.RiemannianMetric
open Poincare.apI
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M] [PreconnectedSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem st3
    (g : RiemannianMetric n M) (hc : mC g) {c b : ℝ}
    (hc1 : c < 1) {K : Set M} (hK : IsCompact K) :
    letI := g.toMetricSpace
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ K,
      0 < aoR c b p → r ≤ aoR c b p := by
  let := g.toMetricSpace
  obtain ⟨r, hr, hbound⟩ :=
    g.st4 hc
      (by norm_num : (0 : ℝ) < 1) hK
  refine ⟨r, hr, ?_⟩
  intro p hp hapos
  obtain ⟨y, hypos, bgC, _, bZA⟩ :=
    nM1 (le_refl (0 : ℝ)) hapos
  have bxh : r ≤ dist p y := by
    by_contra! hlt
    apply bZA
    exact g.st5 hc
      (by norm_num : (0 : ℝ) ≤ 1) hc1 p y hypos (hlt.trans_le (hbound p hp))
  exact bxh.trans bgC
theorem nMY
    (g : RiemannianMetric n M) (hc : mC g)
    {c b : ℝ} (hc1 : c < 1) (hb : 0 < b)
    {K : Set M} (hK : IsCompact K) {p₀ : M} (hp₀ : p₀ ∈ K) :
    letI := g.toMetricSpace
    ∃ p ∈ K, aoR c b p ≤ aoR c b p₀ ∧
      ∀ q ∈ K, aoR c b p ≤ 2 * aoR c b q := by
  classical
  let := g.toMetricSpace
  by_cases hzero : ∃ p ∈ K, aoR c b p = 0
  · obtain ⟨p, hp, hzero⟩ := hzero
    refine ⟨p, hp, ?_, ?_⟩
    · rw [hzero]
      exact djB c b p₀
    · intro q _
      rw [hzero]
      positivity [djB c b q]
  obtain ⟨r, hr, o8⟩ := g.st3 hc hc1 hK
  let V := aoR c b '' K
  have hV : V.Nonempty := ⟨_, p₀, hp₀, rfl⟩
  have emJ : Bornology.IsBounded V := by
    apply (Metric.isBounded_Icc (0 : ℝ) b).subset
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨djB c b p, kGD hb.le p⟩
  have hinf : r ≤ sInf V := by
    apply le_csInf hV
    rintro _ ⟨p, hp, rfl⟩
    apply o8 p hp
    exact lt_of_le_of_ne (djB c b p)
      (fun h => hzero ⟨p, hp, h.symm⟩)
  have aeWw : 0 < sInf V := hr.trans_le hinf
  obtain ⟨v, ⟨p, hp, rfl⟩, nNB⟩ := exists_lt_of_csInf_lt hV
    (by linarith : sInf V < 2 * sInf V)
  have hbound (q : M) (hq : q ∈ K) : aoR c b p ≤ 2 * aoR c b q := by
    have h := csInf_le emJ.bddBelow (show aoR c b q ∈ V from ⟨q, hq, rfl⟩)
    linarith
  by_cases hpp₀ : aoR c b p ≤ aoR c b p₀
  · exact ⟨p, hp, hpp₀, hbound⟩
  · exact ⟨p₀, hp₀, le_rfl, fun q hq => (le_of_not_ge hpp₀).trans (hbound q hq)⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Function TopologicalSpace
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology Bundle
set_option maxHeartbeats 800000 in
private theorem PoincareMT.RiemannianMetric.svG
    {n m k : ℕ} (hdim : n = m+k) {M : Type*} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M) (D : PoincareMT.aO g) (hc : PoincareMT.mC g)
    (f h : Fin k → M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h i))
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
    let A := 9 * Real.exp (128*C*r)
    let F := fun y i => f i y
    let hF : ContMDiff (𝓡 n) 𝓘(ℝ, Fin k → ℝ) ∞ F :=
      contMDiff_pi_space.mpr hf
    ∃ hreg : ∀ x ∈ U, Surjective (mfderiv (𝓡 n) 𝓘(ℝ, Fin k → ℝ) F x),
      ∀ c : Fin k → ℝ,
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = m+k) :=
          ⟨by rw [finrank_euclideanSpace_fin, hdim]⟩
        letI := ajb (m := m) hF U hreg c
        letI := akU (m := m) hF U hreg c
        let gL := PoincareMT.RiemannianMetric.Induced.aOU g
          (abe F U c) (aF1 (m := m) hF U hreg c)
          (bRL (m := m) hF U hreg c)
        let incl := abe F U c
        ∀ x y : afj F U c,
          (∀ z, g.edist (incl x) z ≤ ENNReal.ofReal (40*r) → z ∈ U) →
          ENNReal.ofReal (A^k) * g.edist (incl x) (incl y) < ENNReal.ofReal r →
          PoincareMT.RiemannianMetric.edist gL x y ≤ ENNReal.ofReal (A^k) * g.edist (incl x) (incl y) ∧ Joined x y := by
  classical
  induction k generalizing n m with
  | zero =>
    have bsr : m = n := by omega
    subst bsr
    let F := fun y (i : Fin 0) => f i y
    let hF : ContMDiff (𝓡 m) 𝓘(ℝ, Fin 0 → ℝ) ∞ F := contMDiff_pi_space.mpr hf
    have hreg : ∀ x ∈ U, Surjective (mfderiv (𝓡 m) 𝓘(ℝ, Fin 0 → ℝ) F x) := by
      intro x hx b
      refine ⟨0, ?_⟩
      exact funext (fun i => Fin.elim0 i)
    refine ⟨hreg, ?_⟩
    intro c
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m+0) :=
      ⟨by simp⟩
    let := ajb (m := m) hF U hreg c
    let := akU (m := m) hF U hreg c
    let gL := g.aoz (m := m) (k := 0) hF U hreg c
    let incl := abe F U c
    dsimp only
    intro x y hball hxy
    have o8 : g.edist (incl x) (incl y) < ENNReal.ofReal r := by
      simpa only [pow_zero, ENNReal.ofReal_one, one_mul] using hxy
    have gk9 : ∀ z, g.edist (incl x) z ≤ ENNReal.ofReal (3*r) → z ∈ U :=
      fun z hz => hball z (hz.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 m) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hx : incl x ∈ g.ball (incl x) r := by
      change g.edist (incl x) (incl x) < ENNReal.ofReal r
      rw [show g.edist (incl x) (incl x) = 0 from Manifold.riemannianEDist_self]
      exact ENNReal.ofReal_pos.mpr hr
    have he := g.svH hc hF U hreg c
      (incl x) hr gk9 x y hx o8
    constructor
    · simpa only [pow_zero, ENNReal.ofReal_one, one_mul,
        PoincareMT.RiemannianMetric.aoz] using he.le
    · let : Bundle.RiemannianBundle (TangentSpace (𝓡 m) : afj F U c → Type _) :=
        ⟨gL.toRiemannianMetric⟩
      have hfinite : gL.edist x y < ⊤ := he.trans_lt (o8.trans ENNReal.ofReal_lt_top)
      obtain ⟨γ,hγ0,hγ1,hγ,_⟩ := Manifold.exists_lt_of_riemannianEDist_lt hfinite
      exact ⟨Path.ofLine hγ.continuousOn hγ0 hγ1⟩
  | succ k ih =>
    have bsr : n = (m+1)+k := by omega
    subst bsr
    have aEn : δ ≤ 1 / (256*((k:ℝ)+1)^2) := cQ.trans
      (one_div_le_one_div_of_le (by positivity) (by
        have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
        push_cast
        nlinarith))
    obtain ⟨hprefix,kL,hstep⟩ := g.svI
      D hc f h hf hh U hδ aEn hC hunit atY mD aJw hH hr
    obtain ⟨svo,aeH⟩ := ih (m := m+1) rfl g D hc
      (fun i : Fin k => f i.castSucc) (fun i : Fin k => h i.castSucc)
      (fun i => hf i.castSucc) (fun i => hh i.castSucc) aEn
      (fun x hx i => hunit x hx i.castSucc)
      (fun x hx i => atY x hx i.castSucc)
      (fun x hx i j hij => mD x hx _ _ (fun h => hij (Fin.castSucc_inj.mp h)))
      (fun x hx i j hij => aJw x hx _ _ (fun h => hij (Fin.castSucc_inj.mp h)))
      (fun x hx i w => hH x hx i.castSucc w)
    refine ⟨kL, ?_⟩
    intro c
    let P := fun y (i : Fin k) => f i.castSucc y
    let hP : ContMDiff (𝓡 ((m+1)+k)) 𝓘(ℝ, Fin k → ℝ) ∞ P :=
      contMDiff_pi_space.mpr (fun i => hf i.castSucc)
    let cP := fun i : Fin k => c i.castSucc
    let F := fun y i => f i y
    let hF : ContMDiff (𝓡 ((m+1)+k)) 𝓘(ℝ, Fin (k+1) → ℝ) ∞ F :=
      contMDiff_pi_space.mpr hf
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m+1)+k))) = (m+1)+k) :=
      ⟨finrank_euclideanSpace_fin⟩
    let := ajb (m := m+1) hP U hprefix cP
    let := akU (m := m+1) hP U hprefix cP
    let gP := g.aoz hP U hprefix cP
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m+1)+k))) = m+(k+1)) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    let := ajb (m := m) hF U kL c
    let := akU (m := m) hF U kL c
    let proj : afj F U c → afj P U cP :=
      fun x => ⟨x.1, funext (fun i => congrFun x.2 i.castSucc)⟩
    let A := 9 * Real.exp (128*C*r)
    have hA : 1 ≤ A := by
      have hh := Real.one_le_exp (show 0≤128*C*r by positivity)
      dsimp only [A]
      linarith
    have hAp : 0 ≤ A^k := pow_nonneg (by linarith) k
    dsimp only
    intro x y hball hxy
    have svJ : A^k ≤ A^(k+1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right hAp hA
    have o8 : ENNReal.ofReal (A^k) *
        g.edist (abe F U c x) (abe F U c y) < ENNReal.ofReal r :=
      (mul_le_mul' (ENNReal.ofReal_le_ofReal svJ) le_rfl).trans_lt hxy
    have b4o := aeH cP (proj x) (proj y) hball o8
    have lZ : gP.edist (proj x) (proj y) < ENNReal.ofReal r :=
      b4o.1.trans_lt o8
    have hnext := hstep c x y hball lZ
    refine ⟨hnext.1.trans ?_, hnext.2⟩
    have hmul := mul_le_mul' (show ENNReal.ofReal A ≤ ENNReal.ofReal A from le_rfl) b4o.1
    have hm : ENNReal.ofReal A * gP.edist (proj x) (proj y) ≤
        ENNReal.ofReal A * (ENNReal.ofReal (A^k) *
          g.edist (abe F U c x) (abe F U c y)) := hmul
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith : 0≤A), ← pow_succ'] at hm
    exact hm
theorem PoincareMT.RiemannianMetric.kHc
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + k))) M]
    [IsManifold (𝓡 (m + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m + k) M) (D : PoincareMT.aO g) (hc : PoincareMT.mC g)
    (f h : Fin k → M → ℝ)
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
      D.k8 (h i) x w w ≤ C * g.inner x w w) {r : ℝ} (hr : 0 < r) :
    let A := 9 * Real.exp (128*C*r)
    let F := fun y i => f i y
    let hF : ContMDiff (𝓡 (m+k)) 𝓘(ℝ, Fin k → ℝ) ∞ F :=
      contMDiff_pi_space.mpr hf
    ∃ hreg : ∀ x ∈ U, Surjective (mfderiv (𝓡 (m+k)) 𝓘(ℝ, Fin k → ℝ) F x),
      ∀ c : Fin k → ℝ,
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
          ⟨finrank_euclideanSpace_fin⟩
        letI := ajb (m := m) hF U hreg c
        letI := akU (m := m) hF U hreg c
        let gL := g.aoz hF U hreg c
        let incl := abe F U c
        ∀ x y : afj F U c,
          (∀ z, g.edist (incl x) z ≤ ENNReal.ofReal (40*r) → z ∈ U) →
          ENNReal.ofReal (A^k) * g.edist (incl x) (incl y) < ENNReal.ofReal r →
          gL.edist x y ≤ ENNReal.ofReal (A^k) * g.edist (incl x) (incl y) ∧ Joined x y := by
  simpa only [PoincareMT.RiemannianMetric.aoz] using
    g.svG (m := m) rfl D hc f h hf hh U hδ cQ hC
      hunit atY mD aJw hH hr
end
end
section
open Set MeasureTheory PoincareMT
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle Topology BigOperators
theorem PoincareMT.RiemannianMetric.syh
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m+k))) M] [IsManifold (𝓡 (m+k)) ∞ M]
    (g : RiemannianMetric (m+k) M) (D : aO g) (hc : mC g)
    (f h : Fin k → M → ℝ) (u : M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (h i))
    (hu : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ u)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x∈U, Function.Surjective
      (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) (fun y i => f i y) x))
    (c : Fin k → ℝ) (p : afj (fun y i => f i y) U c)
    {Δ δ r : ℝ} (hΔ : 0<Δ) (cqQ : Δ≤1/(16*((k:ℝ)+1)))
    (hδ : 0≤δ) (aqC : δ≤((Δ/(8*((k:ℝ)+1)))/256)^2) (hr : 0<r)
    (adr : ∀ y, g.edist (abe (fun y i => f i y) U c p) y≤
      ENNReal.ofReal (4*r) → y∈U)
    (hpair : ∀ i y, y∈U →
      g.cV y (D.gradient (f i) y)≤1 ∧
      g.cV y (D.gradient (h i) y)≤1 ∧
      g.inner y (D.gradient (f i) y) (D.gradient (h i) y)≤ -1+2*δ) :
    let ε := Δ/(8*((k:ℝ)+1))
    let σ := ε^2/2048
    let τ := 1/(1+σ^2/8)
    let s := τ*r/1024
    let incl := abe (fun y i => f i y) U c
    let p₀ := incl p
    (∀ y, u y∈Ioo (τ*(9*r/8)) (τ*(15*r/8)) →
      r<(g.edist p₀ y).toReal ∧ (g.edist p₀ y).toReal<2*r) →
    (∀ y, (g.edist p₀ y).toReal∈Icc (113*r/96) (19*r/16) →
      |u y-τ*(g.edist p₀ y).toReal|≤τ*(r/65536)) →
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k)))=m+k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := m) (contMDiff_pi_space.mpr hf) U hreg c
    letI := akU (m := m) (contMDiff_pi_space.mpr hf) U hreg c
    let L := afj (fun y i => f i y) U c
    let gL := g.aoz (contMDiff_pi_space.mpr hf) U hreg c
    let F := fun y => (1-Δ/4)*u y + ((Δ/4)/((k:ℝ)+1))*∑ i, h i y
    let center := fun t : Icc (7/12:ℝ) (3/5) =>
      (1-Δ/4)*(2*τ*((t:ℝ)*r)) + ((Δ/4)/((k:ℝ)+1))*∑ i, h i p₀
    let S := fun (t : Icc (7/12:ℝ) (3/5)) (b : ℝ) =>
      {x : L | u (incl x)∈Ioo (2*τ*((t:ℝ)*r)-s/4) (2*τ*((t:ℝ)*r)+s/4) ∧
        F (incl x)-center t+s/16∈Icc (3*s/64) b}
    ∀ (K : L → ℝ), Continuous K → (∀ x, 0≤K x) →
    ∀ C : ℝ, 0≤C →
    (∀ t∈Poincare.apI.gli,
      (∫ x in S t (5*s/64), max 0 (gL.abj.aF x)
        ∂gL.e6) ≤
        C*(r^(m-2)+∫ x in S t (15*s/128), K x ∂gL.e6)) →
    (∫ x in {x : L | (g.edist p₀ (incl x)).toReal∈Icc (113*r/96) (19*r/16)},
      max 0 (gL.abj.aF x) ∂gL.e6) ≤
      (Poincare.apI.gli.card:ℝ)*C*
        (r^(m-2)+∫ x in {x : L | (g.edist p₀ (incl x)).toReal∈Icc (r/2) (3*r)},
          K x ∂gL.e6) := by
  classical
  dsimp only
  let ε := Δ/(8*((k:ℝ)+1))
  let σ := ε^2/2048
  let τ := 1/(1+σ^2/8)
  let s := τ*r/1024
  let incl := abe (fun y i => f i y) U c
  let p₀ := incl p
  intro sW akM
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k)))=m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) (contMDiff_pi_space.mpr hf) U hreg c
  let := akU (m := m) (contMDiff_pi_space.mpr hf) U hreg c
  let L := afj (fun y i => f i y) U c
  let gL := g.aoz (contMDiff_pi_space.mpr hf) U hreg c
  let F := fun y => (1-Δ/4)*u y + ((Δ/4)/((k:ℝ)+1))*∑ i, h i y
  let center := fun t : Icc (7/12:ℝ) (3/5) =>
    (1-Δ/4)*(2*τ*((t:ℝ)*r)) + ((Δ/4)/((k:ℝ)+1))*∑ i, h i p₀
  let S := fun (t : Icc (7/12:ℝ) (3/5)) (b : ℝ) =>
    {x : L | u (incl x)∈Ioo (2*τ*((t:ℝ)*r)-s/4) (2*τ*((t:ℝ)*r)+s/4) ∧
      F (incl x)-center t+s/16∈Icc (3*s/64) b}
  intro K hKc hK C hC hbounds
  let : ConnectedSpace M := { toNonempty := ⟨p₀⟩ }
  let := g.toMetricSpace
  let : MetricSpace L :=
    (b8O (fun y i => f i y) U c).comapMetricSpace incl
  let d := fun x : L => (g.edist p₀ (incl x)).toReal
  have hd : Continuous d := by
    change Continuous (fun x : L => dist p x)
    fun_prop
  have hτ : 0<τ := by dsimp [τ]; positivity
  have hi : Continuous incl := (b8O (fun y i => f i y) U c).continuous
  have hF : Continuous F := by
    dsimp [F]
    exact (continuous_const.mul hu.continuous).add
      (continuous_const.mul (continuous_finsetSum _ (fun i _ => (hh i).continuous)))
  have hSm (t : Icc (7/12:ℝ) (3/5)) (b : ℝ) : MeasurableSet (S t b) := by
    exact ((isOpen_Ioo.preimage (hu.continuous.comp hi)).measurableSet).inter
      (isClosed_Icc.preimage
        (((hF.comp hi).sub continuous_const).add continuous_const)).measurableSet
  have hrad (t : Icc (7/12:ℝ) (3/5)) (b : ℝ) (x : L) (hx : x∈S t b) :
      r<d x ∧ d x<2*r := by
    apply sW (incl x)
    apply Poincare.apI.nN9 (t := (t:ℝ)*r) hr hτ
    · constructor <;> nlinarith [mul_le_mul_of_nonneg_right t.property.1 hr.le,
        mul_le_mul_of_nonneg_right t.property.2 hr.le]
    · exact ⟨hx.1.1.le,hx.1.2.le⟩
  have hcompact : IsCompact {x : L | d x≤3*r} := by
    have hh := g.e8D hc
      (contMDiff_pi_space.mpr hf).continuous U c p₀ (3*r)
      (fun y hy => adr y (hy.trans (ENNReal.ofReal_le_ofReal (by linarith))))
    convert hh using 1
    ext x
    change (g.edist p₀ (incl x)).toReal≤3*r ↔
      g.edist p₀ (incl x)≤ENNReal.ofReal (3*r)
    constructor
    · intro hx
      rw [← ENNReal.ofReal_toReal (g.edist_ne_top p₀ (incl x))]
      exact ENNReal.ofReal_le_ofReal hx
    · exact ENNReal.toReal_le_of_le_ofReal (by positivity)
  let R := fun x : L => max 0 (gL.abj.aF x)
  have hRi : IntegrableOn R {x : L | d x≤3*r} gL.e6 :=
    (continuous_const.max gL.abj.ayr).continuousOn.integrableOn_compact hcompact
  apply Poincare.apI.nNt
    (isClosed_Icc.preimage hd).measurableSet
    Poincare.apI.gli
    (fun t => S t (5*s/64)) (fun t => S t (15*s/128))
    (fun t _ => hSm t _) (fun _ => le_max_left _ _) hK
  · exact hRi.mono_set (fun x hx => hx.2.trans (by linarith))
  · intro t _
    exact hRi.mono_set (fun x hx => (hrad t _ x hx).2.le.trans (by linarith))
  · exact (hKc.continuousOn.integrableOn_compact hcompact).mono_set (fun _ hx => hx.2)
  · intro x hx
    obtain ⟨t, ht, _, aa9, hvalue⟩ :=
      D.syi hc f h u hf hh p₀ (incl x)
        hΔ cqQ hδ aqC hr hx
        (fun i y hy => hpair i y (adr y (hy.trans (by
          rw [← ENNReal.ofReal_toReal (g.edist_ne_top p₀ (incl x))]
          exact ENNReal.ofReal_le_ofReal (by linarith [hx.2])))))
        (fun i => (congrFun x.property i).trans (congrFun p.property i).symm)
        (akM (incl x) hx)
    exact mem_iUnion₂.mpr ⟨t, ht, aa9, hvalue⟩
  · intro t _ x hx
    obtain ⟨hl, hu⟩ := hrad t _ x hx
    exact ⟨by linarith, by linarith⟩
  · exact hC
  · exact hbounds
end
section
set_option maxHeartbeats 800000
open Set MeasureTheory
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {m : ℕ} {M : Type*} [Qb M]
  [Qf M] [Qg M] [T3Space M]
  [Qd (Qa ℝ (Fin (m + 2))) M]
  [Qe (𝓡 (m + 2)) ∞ M]
  {g : RiemannianMetric (m + 2) M}
theorem suB
    (D : aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ f)
    {I : Set ℝ} (hI : IsOpen I)
    (kZ : IsProperMap (I.restrictPreimage f))
    (hreg : ∀ x, f x ∈ I → mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x ≠ 0)
    {a b α C κ : ℝ} (ha : 0 < a) (hab : a < b)
    (hm : 2 ≤ m + 1) (hα : 0 < α) (hC : 0 ≤ C) (abC : Icc a b ⊆ I)
    {K : M → ℝ} (hKc : ContinuousOn K (g.ahS hf))
    (hK : ∀ x ∈ f ⁻¹' Icc a b, 0 ≤ K x)
    (hsec : ∀ x ∈ f ⁻¹' Icc a b, ∀ v w : TangentSpace (𝓡 (m + 2)) x,
      -K x ≤ D.oH x v w)
    (aeW : ∀ t ∈ Icc a b, g.aTd hf t ≤ α * t ^ (m + 1))
    (agQ : ∀ t ∈ Icc a b, ∀ x, f x = t → ∀ v : TangentSpace (𝓡 (m + 2)) x,
      g.inner x (D.gradient f x) v = 0 →
      D.k8 f x v v / Real.sqrt (D.aiZ f x) ≤ (α / t) * g.inner x v v)
    (oM : ∀ x ∈ f ⁻¹' Icc a b,
      1 / α ≤ g.cV x (g.gradient f x) ∧
        g.cV x (g.gradient f x) ≤ 1) :
    let U := g.ahS hf
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI (t : ℝ) := ahu hf U (g.atu hf) (m + 1) t
    letI (t : ℝ) := alx hf U (g.atu hf) (m + 1) t
    let DL := fun t => (RiemannianMetric.arI
      hf U (g.atu hf) t g).abj
    (∀ t ∈ Icc a b,
      (∫ z, max 0 ((DL t).aF z)
        ∂g.awL hf U (g.atu hf) t) ≤
      C * (κ + ∫ z, D.bVD f K (α / t) (aai f U t z)
        ∂g.awL hf U (g.atu hf) t)) →
    (∫ x in f ⁻¹' Icc a b, max 0 (D.aF x) ∂g.e6) ≤
      2 * (α * C + ((m + 2 : ℕ) : ℝ) ^ 2) *
        (∫ x in f ⁻¹' Icc a b, K x ∂g.e6) +
      2 * α * C * (κ * (b - a) +
        (((m + 1 : ℕ) : ℝ) * (1 + α) * α ^ 3 + α ^ 2) * b ^ m) +
      2 * ((m + 1 : ℕ) : ℝ) * (α ^ 2 + α ^ 3) * b ^ m -
        2 * deriv (g.aTd hf) b := by
  let U := g.ahS hf
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  let (t : ℝ) := ahu hf U (g.atu hf) (m + 1) t
  let (t : ℝ) := alx hf U (g.atu hf) (m + 1) t
  let DL := fun t => (RiemannianMetric.arI
    hf U (g.atu hf) t g).abj
  dsimp only
  intro hind
  let μ := fun t => g.awL hf U (g.atu hf) t
  let A := g.aTd hf
  let S := fun x => D.aF x -
    2 * D.e4 x (D.aGW f x) (D.aGW f x) + D.cFX f x
  let W := fun t => ∫ z, max 0 ((DL t).aF z) /
    g.cV (aai f U t z) (g.gradient f (aai f U t z)) ∂μ t
  let J := fun t => ∫ z, K (aai f U t z) ∂μ t
  let N := fun t => ∫ z, max 0 (-D.a3M f (aai f U t z)) ∂μ t
  let E := fun t => ∫ z,
    D.bVD f K (α / t) (aai f U t z) ∂μ t
  have hc := Poincare.bRN.dxc kZ abC
  have hU : f ⁻¹' Icc a b ⊆ U := fun x hx =>
    (g.cx4 hf x).mpr (hreg x (abC hx))
  have hUq : (U : Set M) ⊆ {x | 0 < D.aiZ f x} :=
    fun _ hx => Real.sqrt_pos.mp hx
  have hSc : ContinuousOn S U :=
    (D.ayr.continuousOn.sub
      ((D.g6I hf).mono hUq |>.const_mul 2)).add
      ((D.jeQ hf).mono hUq)
  have kG2 : ContinuousOn
      (fun x => max 0 (S x) / g.cV x (g.gradient f x)) U :=
    ((continuousOn_const (c := (0 : ℝ))).sup hSc).div
      (g.cqP hf).continuousOn (fun _ hx => ne_of_gt hx)
  have hscalar (t : ℝ) (z : akZ f U t) :
      (DL t).aF z = S (aai f U t z) :=
    D.jer g hf U (g.atu hf) t (DL t) z
  have hWc : ContinuousOn W (Icc a b) := by
    apply (g.g6J hf U
      (g.atu hf) hc hU kG2).congr
    intro t _
    apply integral_congr_ae
    filter_upwards [] with z
    rw [hscalar]
  have hJc : ContinuousOn J (Icc a b) :=
    g.g6J hf U
      (g.atu hf) hc hU hKc
  have hNc : ContinuousOn N (Icc a b) :=
    g.g6J hf U
      (g.atu hf) hc hU
      ((continuousOn_const (c := (0 : ℝ))).sup
        (D.emL hf).neg)
  have hAc : ContinuousOn A (Icc a b) :=
    (D.fCQ hf hI kZ hreg).1.continuousOn.mono abC
  have hβc : ContinuousOn (fun t : ℝ => α / t) (Icc a b) :=
    continuousOn_const.div continuousOn_id (fun t ht => (ha.trans_le ht.1).ne')
  have hEc : ContinuousOn E (Icc a b) := by
    apply (hJc.add ((hNc.add ((hβc.const_mul (m + 1 : ℕ)).mul hAc)).mul hβc)).congr
    intro t ht
    exact D.kG3 hf hI kZ hreg (abC ht) hKc (α / t)
  have hWi := hWc.integrableOn_compact isCompact_Icc (μ := volume)
  have hEi := ((continuousOn_const (c := κ)).add hEc).integrableOn_compact
    isCompact_Icc (μ := volume)
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) : W t ≤ α * C * (κ + E t) := by
    have hw := D.suC
      hf hI kZ hreg (abC ht) hα
      (fun x hx => (oM x (by change f x ∈ Icc a b; rwa [hx])).1)
    have hi := mul_le_mul_of_nonneg_left (hind t ht) hα.le
    dsimp only at hw
    change W t ≤ _ at hw
    change α * _ ≤ α * (C * (κ + E t)) at hi
    exact hw.trans (by simpa only [mul_assoc] using hi)
  have aqO := setIntegral_mono_on hWi (hEi.const_mul (α * C)) measurableSet_Icc hpoint
  rw [integral_const_mul] at aqO
  have g6K := D.suD
    hf hI kZ hreg ha hab.le hm hα abC hKc hK aeW agQ oM
  change (∫ t in Icc a b, 1 + E t) ≤ _ at g6K
  have nNJ := hEc.integrableOn_compact isCompact_Icc (μ := volume)
  have hi₁ : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc a b) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hiκ : IntegrableOn (fun _ : ℝ => κ) (Icc a b) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hshift : (∫ t in Icc a b, κ + E t) =
      (κ - 1) * (b - a) + ∫ t in Icc a b, 1 + E t := by
    rw [integral_add hiκ nNJ, integral_add hi₁ nNJ]
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_apply_univ]
    rw [← Measure.real, Real.volume_real_Icc_of_le hab.le]
    ring
  have zL : (∫ t in Icc a b, κ + E t) ≤
      (∫ x in f ⁻¹' Icc a b, K x ∂g.e6) +
        (κ * (b - a) + (((m + 1 : ℕ) : ℝ) * (1 + α) * α ^ 3 + α ^ 2) * b ^ m) := by
    simp only [Nat.add_sub_cancel] at g6K
    rw [hshift]
    nlinarith only [g6K]
  have ao2 : (∫ t in Icc a b, W t) ≤ α * C *
      ((∫ x in f ⁻¹' Icc a b, K x ∂g.e6) +
        (κ * (b - a) + (((m + 1 : ℕ) : ℝ) * (1 + α) * α ^ 3 + α ^ 2) * b ^ m)) :=
    aqO.trans (mul_le_mul_of_nonneg_left zL (mul_nonneg hα.le hC))
  have ao4 (t : ℝ) (ht : t ∈ Icc a b) : (α / t) * A t ≤ α ^ 2 * b ^ m := by
    have htpos : 0 < t := ha.trans_le ht.1
    have aq1 := Poincare.apI.nMx htpos
      (by omega : 1 ≤ m + 1) hα.le (aeW t ht)
    simp only [Nat.add_sub_cancel] at aq1
    rw [mul_comm] at aq1
    exact aq1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ htpos.le ht.2 m) (sq_nonneg α))
  have hleft := mul_le_mul_of_nonneg_left (ao4 a ⟨le_rfl, hab.le⟩)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg (m + 1)))
  have hright := mul_le_mul_of_nonneg_left (ao4 b ⟨hab.le, le_rfl⟩)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (Nat.cast_nonneg (m + 1))) hα.le)
  have fq := D.suF
    hf hI kZ hreg hab abC hα (div_nonneg hα.le ha.le)
    (div_nonneg hα.le (ha.trans hab).le) (hKc.mono hU) hK hsec
    (agQ a ⟨le_rfl, hab.le⟩) (agQ b ⟨hab.le, le_rfl⟩)
    (fun x hx => oM x (by change f x ∈ Icc a b; rw [hx]; exact ⟨hab.le, le_rfl⟩))
  dsimp only at fq
  change (∫ x in f ⁻¹' Icc a b, max 0 (D.aF x) ∂g.e6) ≤
    2 * (∫ t in Icc a b, W t) +
    2 * ((m + 2 : ℕ) : ℝ) ^ 2 * (∫ x in f ⁻¹' Icc a b, K x ∂g.e6) +
    2 * ((m + 1 : ℕ) : ℝ) * (α / a) * A a +
    2 * ((m + 1 : ℕ) : ℝ) * α * (α / b) * A b - 2 * deriv A b at fq
  change (∫ x in f ⁻¹' Icc a b, max 0 (D.aF x) ∂g.e6) ≤
    2 * (α * C + ((m + 2 : ℕ) : ℝ) ^ 2) *
      (∫ x in f ⁻¹' Icc a b, K x ∂g.e6) +
    2 * α * C * (κ * (b - a) +
        (((m + 1 : ℕ) : ℝ) * (1 + α) * α ^ 3 + α ^ 2) * b ^ m) +
      2 * ((m + 1 : ℕ) : ℝ) * (α ^ 2 + α ^ 3) * b ^ m - 2 * deriv A b
  nlinarith only [fq, ao2, hleft, hright]
end PoincareMT.aO
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT
theorem oEy
    (G : RiemannianMetric 2 d6) {K : Set d6}
    (hK : Qj K) {a b : ℝ} (hab : a < b) {q : ℝ → d6}
    (hc : Ql q (Icc a b)) (ow : G.og q (Ioo a b))
    (hmap : MapsTo q (Ioo a b) K) :
    ∃ eta : ℝ → d6,
      Qm ℝ ∞ eta ∧ EqOn eta q (Icc a b) ∧ G.og eta (Icc a b) ∧
      Qp q (deriv eta a) (Ioi a) a ∧
      Qp q (deriv eta b) (Iio b) b := by
  have hca : ContinuousWithinAt q (Ici a) a := by
    have h := hc a (left_mem_Icc.mpr hab.le)
    rwa [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE hab] at h
  obtain ⟨epsilon, hepsilon, l, hlq, uM5⟩ :=
    jwZ G hK hab ow hmap hca
  obtain ⟨delta, hdelta, r, hrq, _, oHw⟩ :=
    oHv G hK hab ow hmap
  have hrb : ContinuousAt r b :=
    (oHw.contMDiffAt (show b ∈ Ioo a (b + delta) from ⟨hab, by linarith⟩)).continuousAt
  have hqb : ContinuousWithinAt q (Iic b) b := by
    have h := hc b (right_mem_Icc.mpr hab.le)
    rwa [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE hab] at h
  have iJ : r =ᶠ[𝓝[<] b] q := by
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht using hrq ht
  have uM6 : r b = q b :=
    tendsto_nhds_unique ((hrb.tendsto.mono_left nhdsWithin_le_nhds).congr' iJ)
      (hqb.mono Iio_subset_Iic_self)
  let m := (a + b) / 2
  have ham : a < m := by dsimp only [m]; linarith
  have hmb : m < b := by dsimp only [m]; linarith
  let zeta : ℝ → d6 := fun t => if t ≤ m then l t else r t
  have hleft : EqOn zeta l (Ioo (a - epsilon) b) := by
    intro t ht
    by_cases htm : t ≤ m
    · exact if_pos htm
    · have hat : a < t := ham.trans (lt_of_not_ge htm)
      exact (if_neg htm).trans ((hrq ⟨hat, ht.2⟩).trans (hlq ⟨hat.le, ht.2⟩).symm)
  have hright : EqOn zeta r (Ioo a (b + delta)) := by
    intro t ht
    by_cases htm : t ≤ m
    · have htb : t < b := htm.trans_lt hmb
      exact (if_pos htm).trans ((hlq ⟨ht.1.le, htb⟩).trans (hrq ⟨ht.1, htb⟩).symm)
    · exact if_neg htm
  have oHx : G.og zeta (Ioo (a - epsilon) (b + delta)) := by
    intro t ht
    by_cases htb : t < b
    · obtain ⟨p, u, v, hlocal⟩ := uM5 t ⟨ht.1, htb⟩
      refine ⟨p, u, v, ?_⟩
      filter_upwards [hlocal, isOpen_Ioo.mem_nhds (show t ∈ Ioo (a - epsilon) b from
        ⟨ht.1, htb⟩)] with s hs hsl
      exact ⟨(hleft hsl).trans hs.1, hs.2⟩
    · have hat : a < t := hab.trans_le (le_of_not_gt htb)
      obtain ⟨p, u, v, hlocal⟩ := oHw t ⟨hat, ht.2⟩
      refine ⟨p, u, v, ?_⟩
      filter_upwards [hlocal, isOpen_Ioo.mem_nhds (show t ∈ Ioo a (b + delta) from
        ⟨hat, ht.2⟩)] with s hs hsr
      exact ⟨(hright hsr).trans hs.1, hs.2⟩
  have hzq : EqOn zeta q (Icc a b) := by
    intro t ht
    by_cases htm : t ≤ m
    · exact (if_pos htm).trans (hlq ⟨ht.1, htm.trans_lt hmb⟩)
    · rcases ht.2.eq_or_lt with rfl | htb
      · exact (if_neg htm).trans uM6
      · exact (if_neg htm).trans (hrq ⟨ham.trans (lt_of_not_ge htm), htb⟩)
  have uM7 : ContDiffOn ℝ ∞ zeta (Ioo (a - epsilon) (b + delta)) := by
    intro t ht
    exact (contMDiffAt_iff_contDiffAt.mp
      (Conjugate.Realization.aVh oHx ht)).contDiffWithinAt
  have hsub : Icc a b ⊆ Ioo (a - epsilon) (b + delta) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨eta, jh, heq⟩ :=
    lbo isClosed_Icc isOpen_Ioo hsub uM7
  have hclosed : EqOn eta q (Icc a b) :=
    fun t ht => (heq t ht).self_of_nhds.trans (hzq ht)
  refine ⟨eta, jh, hclosed, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨p, u, v, hlocal⟩ := oHx t (hsub ht)
    refine ⟨p, u, v, ?_⟩
    filter_upwards [hlocal, heq t ht] with s hs hse
    exact ⟨hse.trans hs.1, hs.2⟩
  · apply ((jh.differentiable (by simp)) a).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [Ioo_mem_nhdsGT hab] with t ht using
        (hclosed (Ioo_subset_Icc_self ht)).symm
    · exact (hclosed (left_mem_Icc.mpr hab.le)).symm
  · apply ((jh.differentiable (by simp)) b).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [Ioo_mem_nhdsLT hab] with t ht using
        (hclosed (Ioo_subset_Icc_self ht)).symm
    · exact (hclosed (right_mem_Icc.mpr hab.le)).symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
theorem uIy
    {R kappa : ℝ} (hR : 0 < R) (aaS : 0 < kappa)
    (das : kappa * R < Real.pi)
    {J J' J'' k : ℝ → ℝ}
    (hJ : ∀ t ∈ Icc (0 : ℝ) R, Qv J (J' t) t)
    (hJ' : Ql J' (Icc (0 : ℝ) R))
    (hJ'' : ∀ t ∈ Ioo (0 : ℝ) R, Qv J' (J'' t) t)
    (hzero : J 0 = 0)
    (hpos : ∀ t ∈ Ioc (0 : ℝ) R, 0 < J t)
    (hjac : ∀ t ∈ Ioo (0 : ℝ) R, J'' t + k t * J t = 0)
    (hk : ∀ t ∈ Ioo (0 : ℝ) R, k t ≤ kappa ^ 2)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) R) :
    kappa * Real.cos (kappa * t) / Real.sin (kappa * t) ≤ J' t / J t := by
  have hW := oFN
    hR aaS.le das.le hJ hJ' hJ'' hzero
    (fun s hs => (hpos s ⟨hs.1, hs.2.le⟩).le) hjac hk t ⟨ht.1.le, ht.2⟩
  have hsin : 0 < Real.sin (kappa * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos aaS ht.1)
      ((mul_le_mul_of_nonneg_left ht.2 aaS.le).trans_lt das)
  apply (div_le_div_iff₀ hsin (hpos t ht)).mpr
  nlinarith
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uIz
    (N : ajz) (K : ℝ) (hK : N.aW9 K)
    {e : d6 → d6} {U : Set d6}
    (hU : IsOpen U) (h0 : (0 : d6) ∈ U)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e U)
    (ow : ∀ v ∈ U,
      N.metric.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (d7 : ∀ u v : d6,
      N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 u)
        (mfderiv (𝓡 2) (𝓡 2) e 0 v) = inner ℝ u v)
    (theta : d6) (lX : ‖theta‖ = 1)
    {b t : ℝ} (hb : 0 < b)
    (ffn : Real.sqrt (max K 1) * b < Real.pi)
    (hsub : ∀ s ∈ Icc 0 b, s • theta ∈ U)
    (hmap : ∀ s ∈ Ioo 0 b, e (s • theta) ∈ ap4)
    (ht : t ∈ Ioc 0 b) :
    let y : ℝ → ℝ := fun s => s * N.metric.zR e (s • theta)
    Real.sqrt (max K 1) * Real.cos (Real.sqrt (max K 1) * t) /
      Real.sin (Real.sqrt (max K 1) * t) ≤ deriv y t / y t := by
  have hmax : 0 ≤ max K 1 := le_trans zero_le_one (le_max_right K 1)
  have aaS : 0 < Real.sqrt (max K 1) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right K 1))
  have b0O : K ≤ Real.sqrt (max K 1) ^ 2 := by
    rw [Real.sq_sqrt hmax]
    exact le_max_left K 1
  have hi := jxw N K
    (Real.sqrt (max K 1)) hK aaS b0O hU h0 he ow d7
    theta lX hb ffn hsub hmap
  let y : ℝ → ℝ := fun s => s * N.metric.zR e (s • theta)
  have hy (s : ℝ) (hs : s ∈ Icc 0 b) : ContDiffAt ℝ ∞ y s := by
    simpa only [Nat.cast_one, div_one, Real.rpow_one] using
      N.metric.obA theta 1
        (he.contMDiffAt (hU.mem_nhds (hsub s hs))) (hi s hs)
  have hy' (s : ℝ) (hs : s ∈ Icc 0 b) : ContDiffAt ℝ ∞ (deriv y) s :=
    (hy s hs).derivWithin (by simp)
  apply uIy hb aaS ffn
    (J := y) (J' := deriv y) (J'' := deriv (deriv y))
    (k := fun s => N.connection.aF (e (s • theta)) / 2)
    (fun s hs => ((hy s hs).differentiableAt (by simp)).hasDerivAt)
    (fun s hs => (hy' s hs).continuousAt.continuousWithinAt)
    (fun s hs => ((hy' s ⟨hs.1.le, hs.2.le⟩).differentiableAt (by simp)).hasDerivAt)
    (by simp only [y, zero_mul])
    (fun s hs => mul_pos hs.1 (N.metric.aFq
      (he.contMDiffAt (hU.mem_nhds (hsub s ⟨hs.1.le, hs.2⟩)))
        (hi s ⟨hs.1.le, hs.2⟩)).2)
    (fun s hs => uIA N hU h0 he ow d7 theta
      lX hb hsub hs (hi s ⟨hs.1.le, hs.2.le⟩))
    (fun s hs => (hK (e (s • theta)) (hmap s hs)).trans b0O) ht
theorem uIB
    (N : ajz) (K : ℝ) (hK : N.aW9 K)
    {e : d6 → d6} {U : Set d6}
    (hU : IsOpen U) (h0 : (0 : d6) ∈ U)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e U)
    (ow : ∀ v ∈ U,
      N.metric.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (d7 : ∀ u v : d6,
      N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 u)
        (mfderiv (𝓡 2) (𝓡 2) e 0 v) = inner ℝ u v)
    (afr : ∀ v ∈ U, ∀ w : d6,
      N.metric.c7 e v v w = inner ℝ v w)
    (basis : OrthonormalBasis (Fin 2) ℝ d6)
    {b r : ℝ} (hb : 0 < b) (ffn : Real.sqrt (max K 1) * b < Real.pi)
    (hsub : ∀ s ∈ Icc 0 b, s • basis 0 ∈ U)
    (hmap : ∀ s ∈ Ioo 0 b, e (s • basis 0) ∈ ap4)
    (hr : r ∈ Ioc 0 b) (w : d6) :
    let kappa := Real.sqrt (max K 1)
    let B := N.metric.c7 e
    let Y : d6 → d6 :=
      fun x => (Real.sin (kappa * ‖x‖) / (kappa * ‖x‖)) • x
    Real.cos (kappa * r) * B (r • basis 0) w w ≤
      B (r • basis 0) (fderiv ℝ Y (r • basis 0) w +
        ajp B (r • basis 0) w (Y (r • basis 0))) w := by
  have hmax : 0 ≤ max K 1 := le_trans zero_le_one (le_max_right K 1)
  have aaS : 0 < Real.sqrt (max K 1) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right K 1))
  have b0O : K ≤ Real.sqrt (max K 1) ^ 2 := by
    rw [Real.sq_sqrt hmax]
    exact le_max_left K 1
  have hi := jxw N K
    (Real.sqrt (max K 1)) hK aaS b0O hU h0 he ow d7
    (basis 0) (basis.norm_eq_one 0) hb ffn hsub hmap
  have hr' : r ∈ Icc 0 b := ⟨hr.1.le, hr.2⟩
  have hgs : ∀ᶠ s in 𝓝 r, ∀ v : d6,
      N.metric.c7 e (s • basis 0) (s • basis 0) v =
        inner ℝ (s • basis 0) v := by
    have hc : ContinuousAt (fun s : ℝ => s • basis 0) r := by fun_prop
    filter_upwards [hc.preimage_mem_nhds (hU.mem_nhds (hsub r hr'))] with s hs v
    exact afr _ hs v
  apply uIC N basis hr.1 aaS
    ((mul_le_mul_of_nonneg_left hr.2 aaS.le).trans_lt ffn)
    (he.contMDiffAt (hU.mem_nhds (hsub r hr'))) (hi r hr') hgs
  exact uIz N K hK
    hU h0 he ow d7 (basis 0) (basis.norm_eq_one 0) hb ffn hsub hmap hr
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold.nL4
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 1)) M] [Qe (𝓡 1) ∞ M]
theorem spJ
    {T : ℝ} [Qd (Qa ℝ (Fin 1)) (Qt T)]
    [Qe (𝓡 1) ∞ (Qt T)]
    (hq : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞
      (fun t : ℝ => (t : Qt T)))
    {γ : ℝ → M} (hγ : Qi 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ)
    (hderiv : ∀ t, Function.Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t))
    (hsurj : Function.Surjective γ) (hper : Function.Periodic γ T)
    (abD : ∀ a b : ℝ, γ a = γ b ↔ a - b ∈ AddSubgroup.zmultiples T) :
    Nonempty (Qx (𝓡 1) (𝓡 1) (Qt T) M ∞) := by
  let F : Qt T → M := hper.lift
  have hFq (t : ℝ) : F (t : Qt T) = γ t := hper.lift_coe t
  have bbI : Qi (𝓡 1) (𝓡 1) ∞ F := by
    intro y
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hlinv := (hq t).localInverse_left_inv (hq t).localInverse_mem_target
    have hcomp : Qo (𝓡 1) (𝓡 1) ∞
        (fun y => γ ((hq t).localInverse y)) (t : Qt T) := by
      apply ContMDiffAt.comp _ _ (hq t).localInverse_contMDiffAt
      rw [hlinv]
      exact hγ t
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [(hq t).localInverse_eventuallyEq_right] with y hy
    change (((hq t).localInverse y : ℝ) : AddCircle T) = y at hy
    rw [← hFq, hy]
  have bnS : Function.Bijective F := by
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact QuotientAddGroup.eq_iff_sub_mem.mpr ((abD a b).mp hxy)
    · intro y
      obtain ⟨t, ht⟩ := hsurj y
      exact ⟨(t : Qt T), (hFq t).trans ht⟩
  have bxg : ∀ y, Function.Bijective (mfderiv (𝓡 1) (𝓡 1) F y) := by
    intro y
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hchain := mfderiv_comp t
      ((bbI (t : AddCircle T)).mdifferentiableAt (by simp))
      ((hq t).mdifferentiableAt (by simp))
    have bzH : F ∘ (fun t : ℝ => (t : Qt T)) = γ := funext hFq
    rw [bzH] at hchain
    have spK : Function.Bijective
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => (t : Qt T)) t) :=
      ((hq t).mfderivToContinuousLinearEquiv (by simp)).bijective
    apply (Function.Bijective.of_comp_iff _ spK).mp
    change Function.Bijective
      ((mfderiv (𝓡 1) (𝓡 1) F (t : Qt T)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => (t : Qt T)) t))
    rw [← hchain]
    exact hderiv t
  exact ⟨(Poincare.cd8
    bbI bxg).diffeomorphOfBijective bnS⟩
theorem spL
    [T3Space M] [CompactSpace M] [ConnectedSpace M]
    (g : PoincareMT.RiemannianMetric 1 M) :
    ∃ T : ℝ, 0 < T ∧
      ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (AddCircle T), letI := C
        IsManifold (𝓡 1) ∞ (AddCircle T) ∧
        IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞
          (fun t : ℝ => (t : AddCircle T)) ∧
        Nonempty (Diffeomorph (𝓡 1) (𝓡 1) (AddCircle T) M ∞) := by
  classical
  have hc : PoincareMT.mC g := by
    unfold PoincareMT.mC
    infer_instance
  let p : M := Classical.arbitrary M
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 1))
  obtain ⟨γ, hγ, hγ0, hγd⟩ := g.nL5 hc p v
  obtain ⟨T, hT, hper, abD, _⟩ :=
    g.spF hc hγ hγ0 hv hγd
  let A : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans
      (LinearEquiv.funUnique (Fin 1) ℝ ℝ).toContinuousLinearEquiv).symm
  obtain ⟨C, hM, hq, _⟩ := AddCircle.nLN A hT
  let := C
  let := hM
  refine ⟨T, hT, C, hM, hq, ?_⟩
  exact spJ hq
    (PoincareMT.RiemannianMetric.jd7 hγ)
    (g.spC hγ hγ0 hv hγd)
    (g.jd6 hc hγ hγ0 hv hγd) hper abD
end Poincare.Geometry.Manifold.nL4
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem yD7
    {n : ℕ} {C : d5.{0} n} {a b c d : ℝ}
    {F : ℕ → anZ n a b C} {H : ℕ → anZ n c d C}
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    (qG : G.f9.carrier) (qL : L.f9.carrier) (k : ℕ)
    (aoQ : a < 0 ∧ 0 < b) (bZW : c < 0 ∧ 0 < d)
    (t : ℝ) (hGt : t ∈ Ioo a b) (hLt : t ∈ Ioo c d)
    (d7 : (F (G.subsequence k)).w9 t = (H (L.subsequence k)).w9 t)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hsmooth : ContDiffOn ℝ ∞ (G.bwu L qG qL k) U)
    (hrel : ∀ y ∈ U,
      let x := (extChartAt (𝓡 n) qG).symm y
      let z := ((L.embedding k).inverse (0, ((G.embedding k).toFun (0, x)).2)).2
      x ∈ G.exhaustion k ∧ z ∈ L.exhaustion k ∧
        z ∈ (extChartAt (𝓡 n) qL).source ∧
        ((L.embedding k).toFun (0, z)).2 = ((G.embedding k).toFun (0, x)).2) :
    ∀ y ∈ U, ∀ v w,
      L.bX5 qL k t (G.bwu L qG qL k y)
        (fderiv ℝ (G.bwu L qG qL k) y v)
        (fderiv ℝ (G.bwu L qG qL k) y w) =
      G.bX5 qG k t y v w := by
  intro y hy v w
  let f := fun x ↦ ((L.embedding k).inverse (0, ((G.embedding k).toFun (0, x)).2)).2
  let cg := extChartAt (𝓡 n) qG
  let cl := extChartAt (𝓡 n) qL
  let p := fun z ↦ ((G.embedding k).toFun (t, cg.symm z)).2
  let q := fun z ↦ ((L.embedding k).toFun (t, cl.symm z)).2
  have lC : cl.symm (G.bwu L qG qL k y) = f (cg.symm y) :=
    cl.left_inv (hrel y hy).2.2.1
  have hq : MDifferentiableAt (𝓡 n) (𝓡 n) q
      (G.bwu L qG qL k y) := by
    have hc := (contMDiffOn_extChartAt_symm (n := ∞) qL).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) qL).mem_nhds
        (cl.map_source (hrel y hy).2.2.1))
    have he := (L.embedding k).aVQ (L.ae9 k) hLt
      (hrel y hy).2.1
    change ContMDiffAt (𝓡 n) (𝓡 n) ∞
      (fun x ↦ ((L.embedding k).toFun (t, x)).2) (f (cg.symm y)) at he
    rw [← lC] at he
    exact (he.comp _ hc).mdifferentiableAt (by simp)
  have heq : q ∘ G.bwu L qG qL k =ᶠ[𝓝 y] p := by
    filter_upwards [hU.mem_nhds hy] with z hz
    change ((L.embedding k).toFun (t, cl.symm (cl (f (cg.symm z))))).2 = _
    rw [cl.left_inv (hrel z hz).2.2.1]
    exact ((L.embedding k).f0N hLt bZW (hrel z hz).2.1).trans
      ((hrel z hz).2.2.2.trans
        ((G.embedding k).f0N aoQ hGt (hrel z hz).1))
  have hid := ((H (L.subsequence k)).w9 t).c7r
    hq ((hsmooth.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) heq v w
  change ((H (L.subsequence k)).w9 t).c7 q
      (G.bwu L qG qL k y)
      (fderiv ℝ (G.bwu L qG qL k) y v)
      (fderiv ℝ (G.bwu L qG qL k) y w) =
    ((F (G.subsequence k)).w9 t).c7 p y v w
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
theorem mdq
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
      ∀ x ∈ G.m4.awj 0 r, ∀ y ∈ G.m4.awj 0 r,
        (L.m4.w9 0).edist (f x) (f y) ≤
          ENNReal.ofReal (D ^ 2) * (G.m4.w9 0).edist x y := by
  have h3r : 0 < 3 * r := mul_pos (by norm_num) hr
  filter_upwards [eyI C F H G L aBC aET
      azO aHw hsource h3r,
    yEk C F H G L aBC aET
      azO aHw hsource d7 h3r hD] with k hk hnorm
  dsimp only at hk hnorm ⊢
  intro x hx y hy
  exact (G.m4.w9 0).eSj
    (L.m4.w9 0) _ G.m4.base hr (sq_pos_of_pos (zero_lt_one.trans hD))
    (fun z hz ↦ (hk.2.1 z hz).of_le (by simp))
    (fun z hz v ↦ (hnorm z hz v).1) hx hy
end PoincareMT.adL
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT.agf
open aO.Dirichlet Poincare.Analysis.Sobolev.Weak
private theorem p3Y
    {n : ℕ} {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O)
    (hOc : Qj (closure O)) {f : Qa ℝ (Fin n) → ℝ}
    (hf : Ql f (closure O)) : MemLp f ∞ (volume.restrict O) := by
  obtain ⟨C, hC⟩ := hOc.exists_bound_of_continuousOn hf
  apply memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable hO.measurableSet) C
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  exact hC x (subset_closure hx)
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {K : oz n M}
theorem yAz
    (P : agf K) (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    (hOc : IsCompact (closure O)) (hOs : closure O ⊆ e.source) (i : Fin n) :
    let g := K.flow.metric (0 - τ)
    let l := fun x ↦ aat K.flow 0 p (e x) τ
    MemLp (fun x ↦ -g.zR e x *
      WithLp.ofLp ((g.c7 e x).inverse (fderiv ℝ l x)) i)
        2 (volume.restrict O) := by
  let g := K.flow.metric (0 - τ)
  let l := fun x ↦ aat K.flow 0 p (e x) τ
  let : IsFiniteMeasure (volume.restrict O) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hOc.measure_lt_top⟩
  obtain ⟨C, hC⟩ := P.p3Z p hτ e he hOc hOs
  have hd (j : Fin n) : MemLp (fun x ↦ fderiv ℝ l x (EuclideanSpace.single j 1))
      2 (volume.restrict O) :=
    (b0L hO (hC.mono subset_closure) _).mono_exponent le_top
  have ha (j : Fin n) : MemLp (fun x ↦ as3 g e x i j)
      ∞ (volume.restrict O) :=
    p3Y hO hOc
      ((b4z e he hei i j).continuousOn.mono hOs)
  have hsum : MemLp (fun x ↦ ∑ j, as3 g e x i j *
      fderiv ℝ l x (EuclideanSpace.single j 1)) 2 (volume.restrict O) :=
    memLp_finsetSum _ (fun j _ ↦ (hd j).mul' (ha j))
  have aqc (x) : -g.zR e x *
      WithLp.ofLp ((g.c7 e x).inverse (fderiv ℝ l x)) i =
      -(∑ j, as3 g e x i j * fderiv ℝ l x (EuclideanSpace.single j 1)) := by
    have h := cYh (g := g) e x
      (fderiv ℝ l x) (EuclideanSpace.proj i)
    have h' : (∑ j, as3 g e x i j * fderiv ℝ l x (EuclideanSpace.single j 1)) =
        g.zR e x *
          WithLp.ofLp ((g.c7 e x).inverse (fderiv ℝ l x)) i := by
      simpa [PiLp.proj_apply, PiLp.single_apply, Finset.sum_mul] using h
    rw [h', neg_mul]
  exact hsum.neg.ae_eq (Eventually.of_forall fun x ↦ (aqc x).symm)
theorem yAA
    (P : agf K) (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : Qs (Qa ℝ (Fin n)) M)
    (he : Qk (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qk (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O)
    (hOc : Qj (closure O)) (hOs : closure O ⊆ e.source) :
    MemLp (fun x ↦ ((aat K.flow 0 p (e x) τ + (n : ℝ) / 2) / τ) *
      (K.flow.metric (0 - τ)).zR e x) 2 (volume.restrict O) := by
  let g := K.flow.metric (0 - τ)
  let : IsFiniteMeasure (volume.restrict O) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hOc.measure_lt_top⟩
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ : Ql (g.zR e) (closure O) := by
    intro x hx
    exact (g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds (hOs hx)))
      (hD.mfderiv_injective (hOs hx))).1.continuousAt.continuousWithinAt
  have hl := (P.cvt p τ hτ).comp_continuousOn (e.continuousOn.mono hOs)
  exact (p3Y hO hOc
    (((hl.add continuousOn_const).div_const τ).mul hρ)).mono_exponent le_top
end PoincareMT.agf
end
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
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {K : oz n M} {S : afq K}
theorem p4R
    (G : ahf S) (P : agf K)
    (q : G.limit.carrier.carrier)
    {A : Set (Qa ℝ (Fin n))} (hA : Qj A)
    (lC : A ⊆ (chartAt (Qa ℝ (Fin n)) q).target)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ B : ℝ≥0, ∀ᶠ k : ℕ in atTop,
      A ⊆ (G.aBJ k q).source ∧
      ∀ τ ∈ Icc α β, ∀ x ∈ A, ∀ v : Qa ℝ (Fin n),
        ((S.rescaling (G.subsequence k)).flow.metric (-τ)).cV
          (G.aBJ k q x)
          (mfderiv (𝓡 n) (𝓡 n) (G.aBJ k q) x v) ≤ B * ‖v‖ := by
  let c := (chartAt (Qa ℝ (Fin n)) q).symm
  have hβ : 0 < β := hα.trans_le hαβ
  have hc : ∀ x ∈ A, Qo (𝓡 n) (𝓡 n) ∞ c x := fun x hx =>
    contMDiffOn_chart_symm.contMDiffAt (c.open_source.mem_nhds (lC hx))
  obtain ⟨B, hB, hb⟩ := G.limit.flow.smooth.yCt
    isOpen_Iio hA hc (isCompact_singleton (x := -β))
      (by simpa only [singleton_subset_iff, mem_Iio] using neg_neg_of_pos hβ)
  refine ⟨Real.toNNReal (2 * B), ?_⟩
  have hK : Qj (c '' A) := hA.image_of_continuousOn (c.continuousOn.mono lC)
  filter_upwards [G.eWG q hA lC,
    G.dF3 hK (neg_neg_of_pos hβ)
      (by norm_num : (1 : ℝ) < 2),
    bq5 (by norm_num : (-1 : ℝ) < 0),
    bq5 (neg_neg_of_pos hβ)] with k hk d7 hk₀ hkβ
  refine ⟨hk, ?_⟩
  intro τ hτ x hx v
  have nT : ((S.rescaling (G.subsequence k)).flow.metric (-β)).cV
      (G.aBJ k q x)
      (mfderiv (𝓡 n) (𝓡 n) (G.aBJ k q) x v) ≤ 2 * B * ‖v‖ := by
    rw [G.yCz k q hk₀ hkβ (hk hx)]
    exact (d7 (c x) (mem_image_of_mem c hx) (mfderiv (𝓡 n) (𝓡 n) c x v)).1.trans
      (by
        simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left
          (hb (-β) (mem_singleton _) x hx v) (by norm_num : (0 : ℝ) ≤ 2)))
  have hmono (y : M) (w : Qc (𝓡 n) y) :
      ((S.rescaling (G.subsequence k)).flow.metric (-τ)).cV y w ≤
        ((S.rescaling (G.subsequence k)).flow.metric (-β)).cV y w := by
    apply Real.sqrt_le_sqrt
    rw [(S.rescaling _).dVx (-τ) (by linarith [hτ.1]),
      (S.rescaling _).dVx (-β) (by linarith)]
    exact mul_le_mul_of_nonneg_left
      (((Classical.choice P.structural).structural M K).gKR
        (S.scale (G.subsequence k) * (-β)) (S.scale (G.subsequence k) * (-τ))
        (mul_le_mul_of_nonneg_left (neg_le_neg hτ.2) (S.iO _).le)
        (mul_nonpos_of_nonneg_of_nonpos (S.iO _).le (by linarith [hτ.1])) y w)
      (div_nonneg (by norm_num) (S.iO _).le)
  rw [Real.coe_toNNReal _ (by positivity)]
  exact (hmono _ _).trans nT
end PoincareMT.ahf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {K : oz n M} {S : afq K}
theorem p4c (G : ahf S)
    (k : ℕ) (q : G.limit.carrier.carrier)
    (hk : a9r k ∈ 𝓝 (-1 : ℝ))
    {t : ℝ} (ht : a9r k ∈ 𝓝 t)
    {x : Qa ℝ (Fin n)} (hx : x ∈ (G.aBJ k q).source) :
    ((S.rescaling (G.subsequence k)).flow.metric t).c7
      (G.aBJ k q) x = G.eWJ k q t x := by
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
  have hc : Qo (𝓡 n) (𝓡 n) ∞ c x :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_source.mem_nhds hx'.1)
  have hψ : Qo (𝓡 n) (𝓡 n) ∞ ψ (c x) :=
    (G.embedding k).dF2 (G.ae9 k) ht hx'.2
  ext v w
  change ((S.rescaling (G.subsequence k)).flow.metric t).inner
    (G.aBJ k q x)
    (mfderiv (𝓡 n) (𝓡 n) (G.aBJ k q) x v)
    (mfderiv (𝓡 n) (𝓡 n) (G.aBJ k q) x w) = _
  rw [heq.eq_of_nhds, heq.mfderiv_eq,
    mfderiv_comp x (hψ.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))]
  rfl
theorem p4t
    (G : ahf S) (q : G.limit.carrier.carrier)
    {A : Set (Qa ℝ (Fin n))} (hA : Qj A)
    (lC : A ⊆ (chartAt (Qa ℝ (Fin n)) q).target)
    {τ : ℝ} (hτ : 0 < τ) :
    TendstoUniformlyOn
      (fun k x => ((S.rescaling (G.subsequence k)).flow.metric (-τ)).c7
        (G.aBJ k q) x)
      (fun x => (G.limit.flow.metric (-τ)).c7
        (chartAt (Qa ℝ (Fin n)) q).symm x) atTop A := by
  have fNo : A ⊆ (extChartAt (𝓡 n) q).target := by
    simpa only [extChartAt_target, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, preimage_id, range_id, inter_univ] using lC
  apply (G.p4u q (neg_neg_of_pos hτ) hA fNo).congr
  filter_upwards [G.eWG q hA lC,
    bq5 (by norm_num : (-1 : ℝ) < 0),
    bq5 (neg_neg_of_pos hτ)] with k hk hbase ht x hx
  exact (G.p4c k q hbase ht (hk hx)).symm
theorem jZW
    (G : ahf S)
    (q : G.limit.carrier.carrier)
    {A : Set (Qa ℝ (Fin n))} (hA : Qj A)
    (lC : A ⊆ (chartAt (Qa ℝ (Fin n)) q).target)
    {τ : ℝ} (hτ : 0 < τ) :
    TendstoUniformlyOn
      (fun k x => ((S.rescaling (G.subsequence k)).flow.metric (-τ)).zR
        (G.aBJ k q) x)
      (fun x => (G.limit.flow.metric (-τ)).zR
        (chartAt (Qa ℝ (Fin n)) q).symm x) atTop A := by
  have hcont : Ql (fun x => (G.limit.flow.metric (-τ)).c7
      (chartAt (Qa ℝ (Fin n)) q).symm x) A := by
    intro x hx
    exact ((G.limit.flow.metric (-τ)).aii
      (contMDiffOn_chart_symm.contMDiffAt
        ((chartAt (Qa ℝ (Fin n)) q).open_target.mem_nhds (lC hx)))).continuousAt.continuousWithinAt
  simpa only [dF0.p4h] using
    dF0.yA6 hA hcont
      (G.p4t q hA lC hτ)
theorem iCm
    (G : ahf S)
    (q : G.limit.carrier.carrier)
    {A : Set (Qa ℝ (Fin n))} (hA : Qj A)
    (lC : A ⊆ (chartAt (Qa ℝ (Fin n)) q).target)
    {τ : ℝ} (hτ : 0 < τ) :
    TendstoUniformlyOn
      (fun k x => aO.Dirichlet.as3
        ((S.rescaling (G.subsequence k)).flow.metric (-τ)) (G.aBJ k q) x)
      (fun x => aO.Dirichlet.as3
        (G.limit.flow.metric (-τ)) (chartAt (Qa ℝ (Fin n)) q).symm x)
      atTop A := by
  let e := (chartAt (Qa ℝ (Fin n)) q).symm
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨(contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp),
      (contMDiffOn_chart (n := ∞)).mdifferentiableOn (by simp)⟩
  have hcont : Ql (fun x => (G.limit.flow.metric (-τ)).c7 e x) A := by
    intro x hx
    exact ((G.limit.flow.metric (-τ)).aii
      (contMDiffOn_chart_symm.contMDiffAt
        (e.open_source.mem_nhds (lC hx)))).continuousAt.continuousWithinAt
  simpa only [dF0.p4d] using
    dF0.p4e hA hcont
      (fun x hx => (G.limit.flow.metric (-τ)).aVi
        (hD.mfderiv_injective (lC hx)))
      (G.p4t q hA lC hτ)
theorem yAX
    (G : ahf S)
    (q : G.limit.carrier.carrier)
    {A : Set (Qa ℝ (Fin n))} (hA : Qj A)
    (lC : A ⊆ (chartAt (Qa ℝ (Fin n)) q).target)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ x ∈ A, ∀ w : Fin n → ℝ,
      c * ∑ i, (w i) ^ 2 ≤ ∑ i, ∑ j,
        aO.Dirichlet.as3
          ((S.rescaling (G.subsequence k)).flow.metric (-τ)) (G.aBJ k q) x i j *
            w j * w i := by
  apply dF0.yBh hA
    (A := fun x => aO.Dirichlet.as3
      (G.limit.flow.metric (-τ)) (chartAt (Qa ℝ (Fin n)) q).symm x)
  · apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro l
    exact (aO.Dirichlet.b4z
      (chartAt (Qa ℝ (Fin n)) q).symm contMDiffOn_chart_symm contMDiffOn_chart i l).continuousOn.mono lC
  · intro x hx v hv
    have hp := aO.Dirichlet.eIg
      (g := G.limit.flow.metric (-τ)) (chartAt (Qa ℝ (Fin n)) q).symm
      contMDiffOn_chart_symm contMDiffOn_chart (lC hx) v hv
    convert! hp using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    ring
  · exact G.iCm q hA lC hτ
theorem jZX
    (G : ahf S)
    (q : G.limit.carrier.carrier)
    {A : Set (Qa ℝ (Fin n))} (hA : Qj A)
    (lC : A ⊆ (chartAt (Qa ℝ (Fin n)) q).target)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ x ∈ A,
      |((S.rescaling (G.subsequence k)).flow.metric (-τ)).zR
        (G.aBJ k q) x| ≤ C ∧
      ∀ i l, |aO.Dirichlet.as3
        ((S.rescaling (G.subsequence k)).flow.metric (-τ)) (G.aBJ k q) x i l| ≤ C := by
  let e := (chartAt (Qa ℝ (Fin n)) q).symm
  let g := G.limit.flow.metric (-τ)
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨(contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp),
      (contMDiffOn_chart (n := ∞)).mdifferentiableOn (by simp)⟩
  have hρ : Ql (g.zR e) A := by
    intro x hx
    exact (g.aFq
      (contMDiffOn_chart_symm.contMDiffAt (e.open_source.mem_nhds (lC hx)))
      (hD.mfderiv_injective (lC hx))).1.continuousAt.continuousWithinAt
  have hB : Ql (aO.Dirichlet.as3 g e) A := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro l
    exact (aO.Dirichlet.b4z e
      contMDiffOn_chart_symm contMDiffOn_chart i l).continuousOn.mono lC
  obtain ⟨Cρ, hCρ, hbρ⟩ := dF0.mcS
    hA hρ (G.jZW q hA lC hτ)
  obtain ⟨CB, hCB, hbB⟩ := dF0.mcS
    hA hB (G.iCm q hA lC hτ)
  refine ⟨Cρ + CB, add_nonneg hCρ hCB, ?_⟩
  filter_upwards [hbρ, hbB] with k hkρ hkB x hx
  refine ⟨?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using
      (hkρ x hx).trans (le_add_of_nonneg_right hCB)
  intro i l
  have hentry := (norm_le_pi_norm
    (aO.Dirichlet.as3
      ((S.rescaling (G.subsequence k)).flow.metric (-τ)) (G.aBJ k q) x i) l).trans
      ((norm_le_pi_norm _ i).trans (hkB x hx))
  simpa only [Real.norm_eq_abs] using hentry.trans (le_add_of_nonneg_left hCρ)
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem aO.jZ0
    {g : RiemannianMetric n M} (D : aO g)
    (e : Qs (Qa ℝ (Fin n)) M)
    (he : Qk (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qk (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {f : M → ℝ} {x : Qa ℝ (Fin n)} (hx : x ∈ e.source)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (e x)) :
    (g.cV (e x) (D.gradient f (e x))) ^ 2 =
      fderiv ℝ (f ∘ e) x ((g.c7 e x).inverse (fderiv ℝ (f ∘ e) x)) := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  obtain ⟨w, hw⟩ := hD.mfderiv_surjective hx (D.gradient f (e x))
  have hchain (v : Qa ℝ (Fin n)) :
      fderiv ℝ (f ∘ e) x v =
        mvfderiv (𝓡 n) f (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) := by
    have hh := congrArg (fun A => A v) (mvfderiv_comp x hf (hD.mdifferentiableAt hx))
    simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace,
      ContinuousLinearMap.comp_apply] at hh
    convert! hh using 1
  have hF : g.c7 e x w = fderiv ℝ (f ∘ e) x := by
    ext v
    change g.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x w)
      (mfderiv (𝓡 n) (𝓡 n) e x v) = _
    rw [hw, D.aha, hchain]
  have hinv : (g.c7 e x).inverse (fderiv ℝ (f ∘ e) x) = w :=
    (g.aVi (hD.mfderiv_injective hx)).inverse_apply_eq.mpr hF.symm
  rw [hinv, hchain, hw, ← D.aha]
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact (real_inner_self_eq_norm_sq (D.gradient f (e x))).symm
variable [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
theorem agf.p4m
    {K : oz n M} (P : agf K)
    (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target) :
    let g := K.flow.metric (0 - τ)
    let l := fun x => aat K.flow 0 p (e x) τ
    ∀ᵐ x ∂volume, x ∈ e.source →
      aTL K.flow 0
        (fun z => aat K.flow 0 p z.1 z.2) τ (e x) =
      fderiv ℝ l x ((g.c7 e x).inverse (fderiv ℝ l x)) := by
  obtain ⟨V⟩ := P.cAZ (τ + 1) (by linarith)
  obtain ⟨D⟩ := V.dVC p
  filter_upwards [agf.iCi
    D hτ (by linarith) e he hei] with x hx hxs
  obtain ⟨r⟩ := D.dFY (e x, τ) (hx hxs)
  rw [mcE]
  exact (K.flow.connection (0 - τ)).jZ0 e he hei hxs
    ((agf.iCg r).mdifferentiableAt
      (by simp))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT.agf
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qf M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz n M}
theorem yCQ
    (P : agf K) (p x : M) {τ : ℝ} (hτ : 0 < τ) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ z ∈ U,
      |Real.sqrt (aat K.flow 0 p y τ) - Real.sqrt (aat K.flow 0 p z τ)| ≤
        (2 * Real.sqrt (3 / τ)) * ((K.flow.metric (0 - τ)).edist y z).toReal := by
  let g := K.flow.metric (0 - τ)
  obtain ⟨e, R, hR, hsource, he0, he, hei, hcoeff⟩ :=
    g.jjE x (by norm_num : (0 : ℝ) < 1 / 2)
  have hnorm (y : Qa ℝ (Fin n)) (hy : y ∈ Metric.ball 0 R)
      (v : Qa ℝ (Fin n)) :
      ‖v‖ ≤ 2 * g.cV (e y) (mfderiv (𝓡 n) (𝓡 n) e y v) ∧
      g.cV (e y) (mfderiv (𝓡 n) (𝓡 n) e y v) ≤ 2 * ‖v‖ := by
    have hq := (hcoeff y hy).2.2 v
    have hnon : 0 ≤ g.c7 e y v v := by
      nlinarith [sq_nonneg ‖v‖]
    have hs := Real.sq_sqrt hnon
    change ‖v‖ ≤ 2 * Real.sqrt (g.c7 e y v v) ∧
      Real.sqrt (g.c7 e y v v) ≤ 2 * ‖v‖
    constructor <;> nlinarith [Real.sqrt_nonneg (g.c7 e y v v), norm_nonneg v]
  have hzero : (0 : Qa ℝ (Fin n)) ∈ e.source :=
    hsource (Metric.mem_ball_self hR)
  obtain ⟨V, hV, h0V, hVs, hdist⟩ := g.fb5
    e he hei hzero (ContinuousLinearEquiv.refl ℝ (Qa ℝ (Fin n)))
    (by norm_num : (1 : ℝ≥0) < 2)
    (by
      filter_upwards [Metric.ball_mem_nhds (0 : Qa ℝ (Fin n)) hR] with y hy
      exact hnorm y hy)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hV.inter Metric.isOpen_ball) 0
    ⟨h0V, Metric.mem_ball_self hR⟩
  have cQ : Metric.closedBall (0 : Qa ℝ (Fin n)) (r / 2) ⊆ Metric.ball 0 r := by
    intro y hy
    change dist y 0 < r
    have hd : dist y 0 ≤ r / 2 := hy
    linarith
  have eyE : Metric.closedBall (0 : Qa ℝ (Fin n)) (r / 2) ⊆ e.source :=
    fun y hy => hVs (hball (cQ hy)).1
  have hlip := P.p3O p hτ e he hei eyE
    (B := 2) (fun y hy v => (hnorm y (hball (cQ hy)).2 v).2)
  refine ⟨e '' Metric.ball 0 (r / 2),
    e.isOpen_image_of_subset_source Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans eyE), ?_, ?_⟩
  · exact ⟨0, Metric.mem_ball_self (by positivity), he0⟩
  · rintro y ⟨v, hv, rfl⟩ z ⟨w, hw, rfl⟩
    have jU := hlip.dist_le_mul v hv w hw
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at jU
    have hed := (hdist v (hball (cQ (Metric.ball_subset_closedBall hv))).1
      w (hball (cQ (Metric.ball_subset_closedBall hw))).1).2
    have hd : dist v w ≤ 2 * (g.edist (e v) (e w)).toReal := by
      have h := (ENNReal.toReal_le_toReal (by simp)
        (ENNReal.mul_ne_top (by norm_num) (g.edist_ne_top (e v) (e w)))).mpr hed
      simp only [ContinuousLinearEquiv.refl_apply, ENNReal.toReal_mul,
        ENNReal.coe_toReal, edist_dist, ENNReal.toReal_ofReal
          (dist_nonneg : 0 ≤ dist v w), NNReal.coe_ofNat] at h
      exact h
    norm_num only [NNReal.coe_ofNat] at jU
    change _ ≤ (2 * Real.sqrt (3 / τ)) * (g.edist (e v) (e w)).toReal
    exact jU.trans (by nlinarith [Real.sqrt_nonneg (3 / τ)])
end PoincareMT.agf
end
section
noncomputable section
open Set
open Poincare.Geometry.Riemannian.akh
open scoped Topology Manifold ContDiff
namespace PoincareMT.cvx
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
omit [Qe (𝓡 3) ∞ M] in
private theorem yIZ
    {F : Qa ℝ (Fin 3) → M} {p : Qa ℝ (Fin 3)}
    (hF : Qr (𝓡 3) (𝓡 3) ∞ F p) :
    ∃ B : Qs (Qa ℝ (Fin 3)) M,
      p ∈ B.source ∧ Qk (𝓡 3) (𝓡 3) ∞ B B.source ∧
      Qk (𝓡 3) (𝓡 3) ∞ B.symm B.target ∧ (B : _ → _) = F := by
  obtain ⟨φ, hp, hφ⟩ := hF
  let ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) (Qa ℝ (Fin 3)) M ∞ := {
    φ with
    toFun := F
    map_source' := fun x hx => hφ hx ▸ φ.map_source hx
    left_inv' := fun x hx => by rw [hφ hx]; exact φ.left_inv hx
    right_inv' := fun y hy => (hφ (φ.map_target hy)).trans (φ.right_inv hy)
    contMDiffOn_toFun := φ.contMDiffOn_toFun.congr hφ }
  exact ⟨ψ.toOpenPartialHomeomorph, hp, ψ.contMDiffOn_toFun, ψ.contMDiffOn_invFun, rfl⟩
theorem yI0
    {f : e8 → M} {ε : ℝ}
    (hf : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-ε⁻¹) ε⁻¹) :
    Qr 𝓘(ℝ, n6) (𝓡 3) ∞
      (bym f q) (0, s) := by
  let c : PartialDiffeomorph (𝓡 2) (𝓡 2) aZ (Qa ℝ (Fin 2)) ∞ := {
    toPartialEquiv := (chartAt (Qa ℝ (Fin 2)) q).toPartialEquiv
    open_source := (chartAt (EuclideanSpace ℝ (Fin 2)) q).open_source
    open_target := (chartAt (EuclideanSpace ℝ (Fin 2)) q).open_target
    contMDiffOn_toFun := contMDiffOn_chart
    contMDiffOn_invFun := contMDiffOn_chart_symm }
  have hc : Qr (𝓡 2) (𝓡 2) ∞
      (chartAt (Qa ℝ (Fin 2)) q).symm 0 := by
    apply c.symm.isLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞
    change (0 : EuclideanSpace ℝ (Fin 2)) ∈
      (chartAt (Qa ℝ (Fin 2)) q).target
    rw [bVK]
    trivial
  have hid : Qr 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) s :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s
  have hp := hc.prodMap hid
  have hp' : Qr 𝓘(ℝ, n6)
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (chartAt (Qa ℝ (Fin 2)) q).symm id) (0, s) := by
    simpa +instances only [modelWithCornersSelf_prod, chartedSpaceSelf_prod] using hp
  have hnext : Qr ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (Prod.map (chartAt (Qa ℝ (Fin 2)) q).symm id (0, s)) := by
    simp only [Prod.map_apply, id_eq, a9O]
    exact hf ⟨(q, s), ⟨mem_univ _, hs⟩⟩
  exact hp'.comp (𝓡 3) M hnext
theorem yI1
    {f : e8 → M} {ε : ℝ}
    (hf : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-ε⁻¹) ε⁻¹)
    (e : n6 ≃L[ℝ] Qa ℝ (Fin 3)) :
    ∃ B : Qs (Qa ℝ (Fin 3)) M,
      e (0, s) ∈ B.source ∧ Qk (𝓡 3) (𝓡 3) ∞ B B.source ∧
      Qk (𝓡 3) (𝓡 3) ∞ B.symm B.target ∧
      (B : _ → _) = bym f q ∘ e.symm := by
  apply yIZ
  apply (e.symm.toDiffeomorph.isLocalDiffeomorph (e (0, s))).comp (𝓡 3) M
  change IsLocalDiffeomorphAt 𝓘(ℝ, n6) (𝓡 3) ∞
    (bym f q) (e.symm (e (0, s)))
  rw [e.symm_apply_apply]
  exact yI0 hf q hs
end PoincareMT.cvx
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT.cvx
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem lGh
    (g : RiemannianMetric 3 M) {f : e8 → M} {ε r : ℝ}
    (hε : 0 < ε) (a1J : ε ≤ 1) (hr : 0 < r)
    (hf : Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (lZ : acF ε 0
      (fun z v w => r⁻¹ ^ 2 * oP g f z v w))
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-ε⁻¹) ε⁻¹)
    {E : Type*} [Qq E] [Qw ℝ E]
    [FiniteDimensional ℝ E] (e : n6 ≃L[ℝ] E) :
    ‖fderiv ℝ (g.aiY
      (bym f q ∘ e.symm)) (e (0, s))‖ ≤
      216 * ε * r ^ 2 * ‖e.symm.toContinuousLinearMap‖ ^ 3 := by
  let T : E →L[ℝ] n6 := e.symm.toContinuousLinearMap
  let p := e (0, s)
  let B := g.aiY (bym f q ∘ T)
  let A := fun y => (bmK g f (r⁻¹ ^ 2) q (T y)).bilinearComp T T
  have hp : T p = (0, s) := e.symm_apply_apply _
  have hB : DifferentiableAt ℝ B p := by
    apply (g.b4O ?_).differentiableAt (by simp)
    apply (dBM hf q (y := T p) ?_).comp p T.contMDiff.contMDiffAt
    simpa only [hp] using hs
  have heq : (fun y => r⁻¹ ^ 2 • B y) =ᶠ[𝓝 p] A := by
    have iJ : ∀ᶠ y in 𝓝 p, (T y).2 ∈ Ioo (-ε⁻¹) ε⁻¹ :=
      (continuous_snd.comp T.continuous).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by simpa only [Function.comp_apply, hp] using hs))
    filter_upwards [iJ] with y hy
    dsimp only [B, A]
    rw [g.jLE T
      ((dBM hf q hy).mdifferentiableAt (by simp))]
    ext v w
    rfl
  have hA : ‖fderiv ℝ A p‖ ≤ 216 * ε * ‖T‖ ^ 3 := by
    have hdiff : DifferentiableAt ℝ (bmK g f (r⁻¹ ^ 2) q) (T p) := by
      rw [hp]
      exact (fgR g hf (r⁻¹ ^ 2) q
        (y := (0, s)) hs).differentiableAt (by simp)
    have h := pgx T hdiff
    rw [hp] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (lGf g hε a1J hf lZ q hs) (by positivity))
  have hd : r⁻¹ ^ 2 • fderiv ℝ B p = fderiv ℝ A p := by
    rw [← fderiv_const_smul hB]
    exact heq.fderiv_eq
  have hnorm : r⁻¹ ^ 2 * ‖fderiv ℝ B p‖ ≤ 216 * ε * ‖T‖ ^ 3 := by
    have h := congrArg norm hd
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
    exact h.le.trans hA
  change ‖fderiv ℝ B p‖ ≤ _
  calc
    _ = r ^ 2 * (r⁻¹ ^ 2 * ‖fderiv ℝ B p‖) := by field_simp [hr.ne']
    _ ≤ r ^ 2 * (216 * ε * ‖T‖ ^ 3) := mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
    _ = _ := by ring
end PoincareMT.cvx
end
end
section
noncomputable section
open Set Metric
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace PoincareMT.cvx
variable {M : Type*} [Qb M] [T2Space M] [T3Space M]
  [Qf M] [Qg M] [Qh M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
omit [Qh M] in
theorem toReal_edist_center_le
    (g : RiemannianMetric 3 M) (Φ : e8 → M)
    {ε r : ℝ} (hε : 0 < ε) (a1J : ε ≤ 1) (hr : 0 < r)
    (hΦ : Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (lZ : acF ε 0
      (fun z v w => r⁻¹ ^ 2 * oP g Φ z v w))
    (q₀ : aZ) {z : e8}
    (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹) :
    (g.edist (Φ z) (Φ (q₀, 0))).toReal ≤
      (2 * |z.2| + 4 * (Real.pi + 1)) * r := by
  have hzero : (0 : ℝ) ∈ Ioo (-ε⁻¹) ε⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr hε), inv_pos.mpr hε⟩
  have hd := (g.bqQ _ (Φ z) (Φ (q₀, 0))).trans
    (md4 g Φ hε (by positivity)
      hΦ lZ hz hzero)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  simp only [zero_sub, abs_neg] at hreal
  have hs : Real.sqrt ((1 + ε) / r⁻¹ ^ 2) ≤ 2 * r := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [div_eq_mul_inv, inv_pow, inv_inv]
    nlinarith [sq_nonneg r]
  have hs2 : Real.sqrt 2 ≤ 2 := by
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  calc
    _ ≤ Real.sqrt ((1 + ε) / r⁻¹ ^ 2) *
        (|z.2| + Real.sqrt 2 * (Real.pi + 1)) := hreal
    _ ≤ (2 * r) * (|z.2| + 2 * (Real.pi + 1)) :=
      mul_le_mul hs (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hs2 (by positivity))) (by positivity) (by positivity)
    _ = _ := by ring
end PoincareMT.cvx
end
end
section
open MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem yxt
    (D : aO g) (hD : D.adt)
    (f : aZ → M) (hf : Qi (𝓡 2) (𝓡 n) ∞ f)
    (hc : bEF g f) (ρ : ℝ)
    (hρ : ∀ p, ρ ≤ D.aF (f p))
    (kq : 4 * Real.pi ≤ ∫ p, dea D f p
      ∂auC.e6) :
    4 * Real.pi + (ρ / 2) * aGY g f ≤
      ∫ z : aW, bKW D f z := by
  let q := bpe g f
  have hq : Integrable q auC.e6 :=
    yxu g f hf hc
  have hs : Integrable (fun p => (D.aF (f p) / 2) * q p)
      auC.e6 :=
    (((k2J D hD).comp hf).continuous.div_const 2 |>.mul
      (fpf g f hf hc).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hk := p2P D hD f hf hc
  have hb := integral_mono (hq.const_mul (ρ / 2)) hs (fun p =>
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hρ p) (by norm_num))
      (mbT g f p))
  rw [integral_const_mul] at hb
  have hid : f0x D f =
      (fun p => (D.aF (f p) / 2) * q p + dea D f p) := by
    funext p
    dsimp [dea, q]
    ring
  rw [yxv D hD f hf hc, hid,
    integral_add hs hk, yxw g f hf hc]
  change 4 * Real.pi + (ρ / 2) * (∫ p, q p ∂auC.e6) ≤ _
  linarith
theorem yxr
    (D : aO g) (hD : D.adt)
    (S : aO auC) (f : aZ → M)
    (hf : eHZ g f)
    (hreg : ∀ p, 0 < bpe g f p →
      M04.aOX auC (bpe g f) p /
        bpe g f p + 2 * bpe g f p -
        2 * bpe g f p * dea D f p ≤
          S.laplacian (bpe g f) p)
    (ρ : ℝ) (hρ : ∀ p, ρ ≤ D.aF (f p)) :
    4 * Real.pi + (ρ / 2) * aGY g f ≤
      ∫ z : aW, bKW D f z := by
  apply yxt D hD f hf.smooth
    hf.dmb ρ hρ
  exact yxx S
    (fpf g f hf.smooth hf.dmb)
    (mbT g f)
    (yxy g f hf.dmb hf.nS9)
    (p2P D hD f hf.smooth hf.dmb) hreg
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem yxH (D : aO g)
    (hD : D.adt) (f : aZ → M)
    (hf : ContMDiff (𝓡 2) (𝓡 3) 1 f) (hc : bEF g f)
    (z : aW) (hz : 0 < a3S g f z) :
    let v := fun i : Fin 2 => mfderiv (𝓡 2) (𝓡 3) (f ∘ aeJ) z
      (EuclideanSpace.basisFun (Fin 2) ℝ i)
    D.jW (f (aeJ z)) (v 0) (v 1) (v 0) (v 1) /
        a3S g f z =
      dea D f (aeJ z) *
        (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
  dsimp only
  let v := fun i : Fin 2 => mfderiv (𝓡 2) (𝓡 3) (f ∘ aeJ) z
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hg (i j : Fin 2) : g.inner (f (aeJ z)) (v i) (v j) =
      if i = j then a3S g f z else 0 := by
    have h := congrArg (fun G : Matrix (Fin 2) (Fin 2) ℝ => G i j)
      (jZx g f hf hc z)
    simpa only [xZ, Matrix.diagonal_apply, Function.comp_apply, v] using h
  have h00 : g.inner (f (aeJ z)) (v 0) (v 0) =
      a3S g f z := by simpa only [ite_true] using hg 0 0
  have h11 : g.inner (f (aeJ z)) (v 1) (v 1) =
      a3S g f z := by simpa only [ite_true] using hg 1 1
  have h01 : g.inner (f (aeJ z)) (v 0) (v 1) = 0 := by
    simpa using hg 0 1
  have htrace := omc D hD _ _ _ hz h00 h11 h01
  have ht := p2R D hD f hf hc z
  rw [p2S D hD f hf hc,
    Fin.sum_univ_two] at ht
  change D.e4 _ (v 0) (v 0) + D.e4 _ (v 1) (v 1) = _ at ht
  rw [f0w g f hf hc] at htrace
  change D.jW _ (v 0) (v 1) (v 0) (v 1) /
    a3S g f z = _
  rw [f0w g f hf hc]
  unfold dea
  dsimp only [Function.comp_apply] at ht ⊢
  nlinarith
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem yMU {F : uO.{u}}
    (hF : da2 F) {t : ℝ} (ht : t ∈ F.interval)
    (x : (F.slice t).carrier)
    (hX : 0 < (F.connection t).agn x) :
    2 * (F.connection t).agn x *
        (Real.log ((F.connection t).agn x) - 3) ≤ F.scalar ⟨t, x⟩ := by
  rcases hF with aLl | aKe
  · have h := aLl.2 t ht
    have hlog : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith [h.2.1])
    have hbound := h.2.2.2 x hX
    have hprod := mul_nonneg (show 0 ≤ 2 * (F.connection t).agn x by
      positivity) hlog
    nlinarith
  · exact (aKe.2 t ht x).2 hX
theorem p73 (S : aew.{u})
    (ajQ : ∀ k, da2 (S.flow k))
    (B : ℝ) (hB : 0 ≤ B) (eta : ℝ) (jh : 0 < eta) :
    ∀ᶠ k : ℕ in atTop, ∀ t, t ∈ (S.flow k).interval →
      ∀ x : ((S.flow k).slice t).carrier,
        (S.flow k).scalar ⟨t, x⟩ ≤ B * S.scale k →
        ((S.flow k).connection t).agn x ≤ eta * S.scale k := by
  filter_upwards [S.bts.eventually_ge_atTop
    (Real.exp (B / eta + 4) / eta)] with k hk
  intro t ht x hR
  apply yMV (S.aez k) hB jh
    ((div_le_iff₀ jh).mp hk |>.trans_eq (mul_comm _ _)) hR
  exact yMU (ajQ k) ht x
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.M30
set_option linter.unusedFintypeInType false in
theorem yMh
    {alpha : Type*} {l : Filter alpha} [l.NeBot]
    {aa1 : alpha → RiemannianMetric 3 (Qa ℝ (Fin 3))}
    {g : RiemannianMetric 3 (Qa ℝ (Fin 3))}
    (aiq : ∀ i, aO (aa1 i)) (D : aO g)
    (x : Qa ℝ (Fin 3))
    {iota : Type*} [Fintype iota]
    (b : Module.Basis iota ℝ (Qa ℝ (Fin 3)))
    (qO : ∀ r : ℕ, r ≤ 2 → ∀ a c : iota,
      Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (aa1 i).inner y (b a) (b c)) x) l
        (𝓝 (iteratedFDeriv ℝ r
          (fun y => g.inner y (b a) (b c)) x)))
    (aDz : Tendsto (fun i => (aiq i).agn x)
      l (𝓝 0)) :
    D.aaO x := by
  classical
  obtain ⟨hzero, hone, htwo⟩ :=
    RiemannianMetric.em9 x b qO
  have hinner (u v : Qa ℝ (Fin 3)) :
      Tendsto (fun i => (aa1 i).inner x u v) l (𝓝 (g.inner x u v)) := by
    have hu := (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      (hzero.prodMk_nhds (tendsto_const_nhds (x := u)))
    convert! (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      (hu.prodMk_nhds (tendsto_const_nhds (x := v))) using 1
  have hsource (i : alpha) (u v : Qa ℝ (Fin 3)) :
      -(aiq i).agn x ≤ (aiq i).oH x u v := by
    have hnonneg : 0 ≤ (aiq i).agn x := le_max_right _ _
    apply (aiq i).kG1 x
      (neg_nonpos.mpr hnonneg) _ u v
    intro a c ha hc hac
    exact adY.iuy
      (aiq i) x ⟨ha, hc, hac⟩
  have adH (u v : Qa ℝ (Fin 3))
      (huv : aO.afl g x u v) :
      0 ≤ D.jW x u v u v := by
    have acN : Tendsto (fun i =>
        (aa1 i).inner x u u * (aa1 i).inner x v v -
          ((aa1 i).inner x u v) ^ 2) l (𝓝 1) := by
      simpa only [huv.1, huv.2.1, huv.2.2, one_mul, zero_pow (by decide : 2 ≠ 0),
        sub_zero] using ((hinner u u).mul (hinner v v)).sub ((hinner u v).pow 2)
    have hR := aO.fDi
      aiq D x u v u v hzero hone htwo
    have hsec : Tendsto (fun i => (aiq i).oH x u v) l
        (𝓝 (D.jW x u v u v)) := by
      simpa only [aO.oH, Pi.div_def, div_one] using
        hR.div acN (by norm_num : (1 : ℝ) ≠ 0)
    have hsum : Tendsto (fun i => (aiq i).agn x +
        (aiq i).oH x u v) l (𝓝 (D.jW x u v u v)) := by
      simpa only [zero_add] using aDz.add hsec
    exact ge_of_tendsto hsum (Eventually.of_forall fun i => by
      linarith only [hsource i u v])
  let : Bundle.RiemannianBundle
      (Qc (𝓡 3) : Qa ℝ (Fin 3) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨b3, _, _, hunit, hpair, _⟩ :=
    D.jf2 D.dPh x
  let W := fun u v : Qc (𝓡 3) x =>
    (WithLp.toLp 2 (crossProduct (b3.repr u) (b3.repr v)) :
      Qa ℝ (Fin 3))
  let L := Poincare.Geometry.avP.Operator.bBQ
    (fun i j k m => D.jW x (b3 i) (b3 j) (b3 k) (b3 m))
  change ∀ z : EuclideanSpace ℝ (Fin 3), ‖z‖ = 1 →
    ∃ u v, aO.afl g x u v ∧ W u v = z at hunit
  change ∀ u v w z, D.jW x u v w z =
    inner ℝ (W u v) (L (W w z)) at hpair
  have yMR (z : Qa ℝ (Fin 3)) (hz : ‖z‖ = 1) :
      0 ≤ inner ℝ z (L z) := by
    obtain ⟨u, v, huv, hW⟩ := hunit z hz
    have hp := adH u v huv
    rw [hpair, hW] at hp
    exact hp
  have hL (z : Qa ℝ (Fin 3)) : 0 ≤ inner ℝ z (L z) := by
    by_cases hz : z = 0
    · simp [hz]
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hp := yMR (‖z‖⁻¹ • z) (norm_smul_inv_norm hz)
    rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hp
    exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hnorm)).mp
      ((mul_nonneg_iff_of_pos_left (inv_pos.mpr hnorm)).mp hp)
  intro A _hA
  let e := g.orthonormalBasis x
  let Z : Qa ℝ (Fin 3) := ∑ i, ∑ j, A i j • W (e i) (e j)
  have afR : D.bVG x A = inner ℝ Z (L Z) := by
    change (∑ i, ∑ j, ∑ k, ∑ m,
      A i j * A k m * D.jW x (e i) (e j) (e k) (e m)) = _
    simp_rw [Z, map_sum, map_smul, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hpair]
    ring
  rw [afR]
  exact hL Z
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30.Cylinder
variable {F : uO.{u}} {C : l5.{u}}
  {a q : ℝ} {J : mO} {U : TopologicalSpace.Opens C.carrier}
  (e : abI F C a q J.domain U)
theorem p77 (s : J.domain) :
    IsOpen (e.forward s.1 s.2 '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x, hx, rfl⟩
  have hi := Proofs.M12.ma8 e s ⟨x, hx⟩
  let : FiniteDimensional ℝ (Qc (𝓡 3) x) := by
    unfold TangentSpace
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.finiteDimensional_of_finite
  let : FiniteDimensional ℝ (Qc (𝓡 3) (e.forward s.1 s.2 x)) := by
    unfold TangentSpace
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.finiteDimensional_of_finite
  have hbij : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (e.forward s.1 s.2) x) :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  rw [← Poincare.bVy
    ((e.aa6 s.1 s.2 x hx).contMDiffAt (U.isOpen.mem_nhds hx)) hbij]
  exact image_mem_map (U.isOpen.mem_nhds hx)
def baT (s : J.domain) :
    Qs C.carrier (F.slice (a + s.1 / q)).carrier where
  toFun := e.forward s.1 s.2
  invFun := e.inverse s.1 s.2
  source := U
  target := e.forward s.1 s.2 '' U
  map_source' x hx := mem_image_of_mem _ hx
  map_target' y hy := by
    rcases hy with ⟨x, hx, rfl⟩
    rw [e.tA s.1 s.2 hx]
    exact hx
  left_inv' := e.tA s.1 s.2
  right_inv' := e.z7 s.1 s.2
  open_source := U.isOpen
  open_target := p77 e s
  continuousOn_toFun := (e.aa6 s.1 s.2).continuousOn
  continuousOn_invFun := (e.yF s.1 s.2).continuousOn
end PoincareMT.M30.Cylinder
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30.Cylinder
variable {F : uO.{u}} {C : l5.{u}}
  {origin scale : ℝ} {J : mO}
  {U : TopologicalSpace.Opens C.carrier}
theorem mfZ
    (e : abI F C origin scale J.domain U)
    (G : bY 3 U J.domain)
    (hG : ∀ s (hs : s ∈ J.domain) (x : U) (v w : Qc (𝓡 3) x),
      (G.metric s).inner x v w =
        e.abL s hs x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w))
    (s : ℝ) (hs : s ∈ J.domain) (x : U) :
    (G.connection s).agn x =
      (F.connection (e.aaF s hs x.val).1).agn
        (e.aaF s hs x.val).2 / scale := by
  let f : U → (F.slice (origin + s / scale)).carrier := fun y => e.forward s hs y.val
  let h := M13.ado (F.metric (origin + s / scale)) scale e.iO
  let D := M13.aol (F.connection (origin + s / scale)) scale e.iO
  have hf : Qi (𝓡 3) (𝓡 3) ∞ f := by
    intro y
    exact ((e.aa6 s hs y.val y.property).contMDiffAt
      (U.isOpen.mem_nhds y.property)).comp y (contMDiff_subtype_val y)
  have d7 : ∀ y ∈ (univ : Set U), ∀ v w : Qc (𝓡 3) y,
      (G.metric s).inner y v w = h.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w) := by
    intro y _ v w
    have yI := (e.aa6 s hs y.val y.property).contMDiffAt
      (U.isOpen.mem_nhds y.property)
    have hder := mfderiv_comp y (yI.mdifferentiableAt (by simp))
      (contMDiff_subtype_val (n := ∞) y |>.mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) (𝓡 3) f y = _ at hder
    rw [hG s hs y v w]
    change _ = scale * (F.metric (origin + s / scale)).inner (f y)
      (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w)
    rw [hder]
    rfl
  have hlocal := adY.ddj
    (G.connection s) D isOpen_univ hf.contMDiffOn d7 (mem_univ x)
  have jg := adY.jSc
    (F.connection (origin + s / scale)) e.iO D (f x)
  change (G.connection s).agn x =
    (F.connection (origin + s / scale)).agn (f x) / scale
  simpa only [div_eq_mul_inv, mul_comm] using hlocal.trans jg
end PoincareMT.M30.Cylinder
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
private theorem yNi (F : uO.{u})
    {s t : ℝ} (ht : t = s)
    (f : (F.slice s).carrier → (F.slice t).carrier) (x : (F.slice s).carrier)
    (hf : ∀ᶠ y in 𝓝 x, (⟨t, f y⟩ : F.point) = (⟨s, y⟩ : F.point))
    (v w : Qc (𝓡 3) x) :
    (F.metric t).inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x w) = (F.metric s).inner x v w := by
  subst t
  have heq : f =ᶠ[𝓝 x] id := by
    filter_upwards [hf] with y hy
    exact eq_of_heq (Sigma.mk.inj_iff.mp hy).2
  rw [heq.mfderiv_eq, mfderiv_id]
  change (F.metric s).inner (f x) v w = (F.metric s).inner x v w
  exact congrArg (fun y => (F.metric s).inner y v w) heq.eq_of_nhds
theorem Cylinder.p7I
    {F : uO.{u}} {origin scale : ℝ} {I : Set ℝ}
    {U : Set (F.slice origin).carrier} (hU : IsOpen U)
    (e : abI F (F.slice origin) origin scale I U)
    (h₀ : (0 : ℝ) ∈ I)
    (hzero : ∀ x ∈ U, e.aaF 0 h₀ x = (⟨origin, x⟩ : F.point))
    (x : (F.slice origin).carrier) (hx : x ∈ U)
    (v w : Qc (𝓡 3) x) :
    e.abL 0 h₀ x v w = scale * (F.metric origin).inner x v w := by
  unfold abI.abL
  congr 1
  apply yNi F (by simp) (e.forward 0 h₀) x ?_ v w
  filter_upwards [hU.mem_nhds hx] with y hy
  exact hzero y hy
theorem c3A (S : aew.{u})
    (k : ℕ) (R : ℝ) :
    RiemannianMetric.ball
      (M13.ado ((S.flow k).metric (S.base k).1)
        (S.scale k) (S.aez k))
      (S.base k).2 R = S.aj2 k R := by
  have h := M13.homothety_ball_image ((S.flow k).metric (S.base k).1)
    (M13.ado ((S.flow k).metric (S.base k).1)
      (S.scale k) (S.aez k))
    (Diffeomorph.refl (𝓡 3) ((S.flow k).slice (S.base k).1).carrier ∞)
    (S.scale k) (S.aez k)
    (M13.aNS ((S.flow k).metric (S.base k).1)
      (S.scale k) (S.aez k))
    (S.base k).2 (R / Real.sqrt (S.scale k))
  have yT : Real.sqrt (S.scale k) ≠ 0 :=
    (Real.sqrt_pos.mpr (S.aez k)).ne'
  simpa only [aew.aj2, Diffeomorph.coe_refl, id_eq,
    image_id, mul_div_cancel₀ _ yT]
    using h.symm
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open Poincare.Riemannian.ayY
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M30
private theorem p8M
    {M : Type u} [MetricSpace M] {gamma sigma : ℝ → M} {a b s t r K : ℝ}
    (kN : ces gamma (Icc 0 a))
    (oO : ces sigma (Icc 0 b))
    (hbase : gamma 0 = sigma 0) (hs : s ∈ Ioc 0 a) (ht : t ∈ Ioc 0 b)
    (hrs : r ≤ s) (hrt : r ≤ t) (iJ : dist (gamma s) (sigma t) ≤ K) :
    ∃ ell : ℝ, 0 < ell ∧ ell ≤ a ∧ ell ≤ b ∧ r ≤ ell ∧
      dist (gamma ell) (sigma ell) ≤ 2 * K := by
  have hsI : s ∈ Icc 0 a := ⟨hs.1.le, hs.2⟩
  have htI : t ∈ Icc 0 b := ⟨ht.1.le, ht.2⟩
  have hgs : dist (gamma s) (gamma 0) = s := by
    rw [kN hsI ⟨le_rfl, hs.1.le.trans hs.2⟩, sub_zero, abs_of_pos hs.1]
  have hst : dist (sigma t) (gamma 0) = t := by
    rw [hbase, oO htI ⟨le_rfl, ht.1.le.trans ht.2⟩,
      sub_zero, abs_of_pos ht.1]
  rcases le_total s t with hle | hle
  · refine ⟨s, hs.1, hs.2, hle.trans ht.2, hrs, ?_⟩
    have o8 := dist_triangle (sigma t) (gamma s) (gamma 0)
    rw [hst, hgs, dist_comm (sigma t) (gamma s)] at o8
    have hmatch := dist_triangle (gamma s) (sigma t) (sigma s)
    rw [oO htI ⟨hs.1.le, hle.trans ht.2⟩,
      abs_of_nonneg (sub_nonneg.mpr hle)] at hmatch
    linarith
  · refine ⟨t, ht.1, hle.trans hs.2, ht.2, hrt, ?_⟩
    have o8 := dist_triangle (gamma s) (sigma t) (gamma 0)
    rw [hgs, hst] at o8
    have hmatch := dist_triangle (gamma t) (gamma s) (sigma t)
    rw [kN ⟨ht.1.le, hle.trans hs.2⟩ hsI,
      abs_of_nonpos (sub_nonpos.mpr hle)] at hmatch
    linarith
private theorem mgv {epsilon z : ℝ} (hepsilon : 0 < epsilon)
    (mJ : |z| = epsilon⁻¹ / 2) :
    ∃ sign : ℝ, |sign| = 1 ∧ z = sign / (2 * epsilon) := by
  rcases eq_or_eq_neg_of_abs_eq mJ with h | h
  · refine ⟨1, by norm_num, ?_⟩
    rw [h]
    field_simp [ne_of_gt hepsilon]
  · refine ⟨-1, by norm_num, ?_⟩
    rw [h]
    field_simp [ne_of_gt hepsilon]
section d78
variable {M : Type u} [MetricSpace M] [Qh M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
private theorem mgw
    (g : RiemannianMetric 3 M) (N : d9 g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    (hepsilon : N.epsilon ≤ 1 / 4) {x y : M} (hx : x ∈ N.carrier)
    (mJ : |(N.dD x).2| = N.epsilon⁻¹ / 2)
    (hy : y ∈ N.lK) :
    N.scale / (2 * a7X * N.epsilon) ≤ dist x y := by
  obtain ⟨sign, hsign, aEv⟩ := mgv N.epsilon_pos mJ
  have ahb := N.lFJ hx hsign aEv hy
  have hroot : (1 / 2 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith)
    nlinarith [Real.sqrt_nonneg (1 - N.epsilon)]
  rw [hdist]
  calc
    N.scale / (2 * a7X * N.epsilon) =
        (N.scale * (1 / 2)) / (a7X * N.epsilon) := by ring
    _ ≤ N.scale * Real.sqrt (1 - N.epsilon) /
        (a7X * N.epsilon) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hroot N.iO.le)
        (mul_pos dnA N.epsilon_pos).le
    _ ≤ _ := ahb
omit [Qh M] in
private theorem yOK
    (g : RiemannianMetric 3 M) (N : d9 g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    {x y : M} (hx : x ∈ N.carrier) (hy : y ∈ N.carrier)
    (mJ : (N.dD x).2 = (N.dD y).2) :
    dist x y ≤ (2 * Real.pi) * N.scale := by
  have h := N.eQk
    (N.dD x).1 (N.dD y).1
    (N.aa3 x hx).2
  have cIF : N.cO
      ((N.dD x).1, (N.dD x).2) = x :=
    N.aif hx
  have ltm : N.cO
      ((N.dD y).1, (N.dD x).2) = y := by
    rw [mJ]
    exact N.aif hy
  rw [cIF, ltm] at h
  have hs : Real.sqrt (1 + N.epsilon) * Real.sqrt 2 ≤ 2 := by
    have hsq : (Real.sqrt (1 + N.epsilon) * Real.sqrt 2) ^ 2 =
        (1 + N.epsilon) * 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [N.epsilon_pos]),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [N.aiJ, mul_nonneg (Real.sqrt_nonneg (1 + N.epsilon))
      (Real.sqrt_nonneg 2)]
  have j4 : N.scale * Real.sqrt (1 + N.epsilon) * Real.sqrt 2 * Real.pi ≤
      (2 * Real.pi) * N.scale := by
    have hm := mul_le_mul_of_nonneg_left hs N.iO.le
    nlinarith [mul_le_mul_of_nonneg_right hm Real.pi_pos.le]
  rw [hdist]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) N.iO.le)
    (h.trans (ENNReal.ofReal_le_ofReal j4))
omit [Qh M] [Qf M] [Qg M] in
private theorem p8N
    (g : RiemannianMetric 3 M) (N : d9 g) {x y : M} {ell : ℝ}
    (ahb : N.scale / (2 * a7X * N.epsilon) ≤ ell)
    (ahd : dist x y ≤ (4 * Real.pi) * N.scale) :
    dist x y ≤ (8 * Real.pi * a7X * N.epsilon) * ell := by
  have jg := (div_le_iff₀ (show 0 <
    2 * a7X * N.epsilon from
    mul_pos (mul_pos (by norm_num) dnA) N.epsilon_pos)).mp ahb
  calc
    dist x y ≤ (4 * Real.pi) * N.scale := ahd
    _ ≤ (4 * Real.pi) * (ell * (2 * a7X * N.epsilon)) :=
      mul_le_mul_of_nonneg_left jg (by positivity)
    _ = _ := by ring
theorem yOL
    (g : RiemannianMetric 3 M) (N : d9 g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    (hepsilon : N.epsilon ≤ 1 / 4)
    (cQ : N.epsilon ≤
      1 / (4 * a7X * (2 * Real.pi + 2)))
    {A : Set M} (hA : IsOpen A)
    (cW : frontier A = N.lK)
    (kF : N.region (-N.epsilon⁻¹) 0 ⊆ A ∨
      N.region 0 N.epsilon⁻¹ ⊆ A)
    {gamma sigma : ℝ → M} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (kN : ces gamma (Icc 0 a))
    (oO : ces sigma (Icc 0 b))
    (axj : gamma 0 = N.center)
    (bb1 : sigma 0 = N.center)
    (mgx : gamma a ∉ A) (yOM : sigma b ∉ A)
    (fYC : gamma a ∉ N.cO ''
      (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2)))
    (fYD : sigma b ∉ N.cO ''
      (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2))) :
    ∃ ell : ℝ, 0 < ell ∧ ell ≤ a ∧ ell ≤ b ∧
      N.scale / (2 * a7X * N.epsilon) ≤ ell ∧
      dist (gamma ell) (sigma ell) ≤ (4 * Real.pi) * N.scale ∧
      dist (gamma ell) (sigma ell) ≤
        (8 * Real.pi * a7X * N.epsilon) * ell := by
  have hcenter := (N.aDr N.center).mp N.aay
  have p8O : gamma 0 ∈ N.carrier := by simpa only [axj] using hcenter.1
  have p8P : sigma 0 ∈ N.carrier := by simpa only [bb1] using hcenter.1
  have p8Q : |(N.dD (gamma 0)).2| ≤ 1 := by
    rw [axj, hcenter.2]
    norm_num
  have p8R : |(N.dD (sigma 0)).2| ≤ 1 := by
    rw [bb1, hcenter.2]
    norm_num
  obtain ⟨s, hs, hgs, f08, _⟩ := N.gDt
    ha.le hepsilon kN.continuousOn p8O p8Q fYC
  obtain ⟨t, ht, hst, edW, _⟩ := N.gDt
    hb.le hepsilon oO.continuousOn p8P p8R fYD
  have f09 := hgs ⟨hs.1.le, le_rfl⟩
  have f1a := hst ⟨ht.1.le, le_rfl⟩
  obtain ⟨afo1, yON, yOO⟩ := mgv N.epsilon_pos f08
  obtain ⟨afo2, yOP, yOQ⟩ := mgv N.epsilon_pos edW
  have p8S := N.jLp hdist cQ hA cW
    kN mgx p8O p8Q ⟨hs.1.le, hs.2⟩ f09 yON yOO
  have p8T := N.jLp hdist cQ hA cW
    oO yOM p8P p8R ⟨ht.1.le, ht.2⟩ f1a yOP yOQ
  have aap : (N.dD (gamma s)).2 =
      (N.dD (sigma t)).2 := by
    rcases kF with hneg | hpos
    · have yOR : 0 ≤ (N.dD (gamma s)).2 := by
        by_contra h
        exact p8S (hneg ⟨f09, (N.aa3 _ f09).2.1,
          lt_of_not_ge h⟩)
      have mgy : 0 ≤ (N.dD (sigma t)).2 := by
        by_contra h
        exact p8T (hneg ⟨f1a, (N.aa3 _ f1a).2.1,
          lt_of_not_ge h⟩)
      rw [abs_of_nonneg yOR] at f08
      rw [abs_of_nonneg mgy] at edW
      exact f08.trans edW.symm
    · have yOS : (N.dD (gamma s)).2 ≤ 0 := by
        by_contra h
        exact p8S (hpos ⟨f09, lt_of_not_ge h,
          (N.aa3 _ f09).2.2⟩)
      have yOT : (N.dD (sigma t)).2 ≤ 0 := by
        by_contra h
        exact p8T (hpos ⟨f1a, lt_of_not_ge h,
          (N.aa3 _ f1a).2.2⟩)
      rw [abs_of_nonpos yOS] at f08
      rw [abs_of_nonpos yOT] at edW
      linarith
  have mgz : N.scale / (2 * a7X * N.epsilon) ≤ s := by
    have h := mgw g N hdist hepsilon f09 f08
      N.aay
    rw [← axj, kN ⟨hs.1.le, hs.2⟩ ⟨le_rfl, ha.le⟩,
      sub_zero, abs_of_pos hs.1] at h
    exact h
  have mgA : N.scale / (2 * a7X * N.epsilon) ≤ t := by
    have h := mgw g N hdist hepsilon f1a edW
      N.aay
    rw [← bb1, oO ⟨ht.1.le, ht.2⟩ ⟨le_rfl, hb.le⟩,
      sub_zero, abs_of_pos ht.1] at h
    exact h
  obtain ⟨ell, hell, edV, dGa, ahb, ahd⟩ := p8M
    kN oO (axj.trans bb1.symm) hs ht mgz mgA
    (yOK g N hdist f09 f1a aap)
  have fe9 : dist (gamma ell) (sigma ell) ≤ (4 * Real.pi) * N.scale := by
    nlinarith [ahd]
  exact ⟨ell, hell, edV, dGa, ahb, fe9,
    p8N g N ahb fe9⟩
omit [Qh M] [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qg M] in
private theorem yOU
    {gamma : ℝ → M} {a : ℝ} (ha : 0 < a)
    (kN : Ql gamma (Icc 0 a))
    {W : Set M} (hW : IsOpen W) (hstart : gamma 0 ∈ W) (hout : gamma a ∉ W) :
    ∃ s ∈ Ioc 0 a, gamma s ∈ frontier W := by
  have bbG : ∃ s ∈ Icc 0 a, gamma s ∈ frontier W := by
    by_contra h
    push Not at h
    have hdisj : Disjoint (gamma '' Icc 0 a) (frontier W) := by
      apply disjoint_left.mpr
      rintro y ⟨s, hs, rfl⟩ hy
      exact h s hs hy
    have hsub := Poincare.Topology.beV
      (isPreconnected_Icc.image gamma kN) hdisj
      ⟨gamma 0, ⟨0, ⟨le_rfl, ha.le⟩, rfl⟩, hW.interior_eq.symm ▸ hstart⟩
    exact hout (interior_subset (hsub ⟨a, ⟨ha.le, le_rfl⟩, rfl⟩))
  obtain ⟨s, hs, cW⟩ := bbG
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, hs.2⟩, cW⟩
  intro hzero
  subst s
  exact cW.2 (hW.interior_eq.symm ▸ hstart)
private theorem p8U
    (g : RiemannianMetric 3 M) (N : d9 g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    (hepsilon : N.epsilon ≤ 1 / 4)
    {W : Set M} (hW : IsOpen W) (cW : frontier W = N.lK)
    {y : M} (hy : y ∈ W) (gLI : y ∉ N.carrier)
    {gamma : ℝ → M} {a : ℝ} (ha : 0 < a)
    (kN : ces gamma (Icc 0 a)) (axj : gamma 0 = y)
    (hout : gamma a ∉ W) :
    ∃ s ∈ Ioc 0 a, gamma s ∈ N.lK ∧
      N.scale / (2 * a7X * N.epsilon) ≤ s := by
  obtain ⟨s, hs, yOV⟩ := yOU ha kN.continuousOn hW
    (by simpa only [axj] using hy) hout
  have iDm : gamma s ∈ N.lK := cW ▸ yOV
  let beta : ℝ → M := fun v => gamma (s - v)
  have aam : Ql beta (Icc 0 s) :=
    kN.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
      (fun v hv => ⟨by linarith [hv.2], by linarith [hv.1, hs.2]⟩)
  have edt : beta 0 = gamma s := by simp [beta]
  have eLS : beta s = y := by simp [beta, axj]
  have agO := (N.aDr (gamma s)).mp iDm
  have hstart : beta 0 ∈ N.carrier := by simpa only [edt] using agO.1
  have mJ : |(N.dD (beta 0)).2| ≤ 1 := by
    rw [edt, agO.2]
    norm_num
  have hi : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have k4P : beta s ∉ N.cO ''
      (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2)) := by
    intro h
    have hmem := ((N.bPx (by linarith) (by linarith)).mp h).1
    exact gLI (eLS ▸ hmem)
  obtain ⟨v, hv, o7, yOW, _⟩ := N.gDt
    hs.1.le hepsilon aam hstart mJ k4P
  have ahb := mgw g N hdist hepsilon
    (o7 ⟨hv.1.le, le_rfl⟩) yOW iDm
  have ads : dist (beta v) (gamma s) = v := by
    dsimp only [beta]
    rw [kN ⟨by linarith [hv.2], by linarith [hv.1, hs.2]⟩
      ⟨hs.1.le, hs.2⟩, show s - v - s = -v by ring,
      abs_neg, abs_of_pos hv.1]
  rw [ads] at ahb
  exact ⟨s, hs, iDm, ahb.trans hv.2⟩
theorem yOX
    (g : RiemannianMetric 3 M) (N : d9 g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    (hepsilon : N.epsilon ≤ 1 / 4)
    {W : Set M} (hW : IsOpen W)
    (cW : frontier W = N.lK)
    {y : M} (hy : y ∈ W) (gLI : y ∉ N.carrier)
    {gamma sigma : ℝ → M} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (kN : ces gamma (Icc 0 a))
    (oO : ces sigma (Icc 0 b))
    (axj : gamma 0 = y) (bb1 : sigma 0 = y)
    (fYC : gamma a ∉ W) (fYD : sigma b ∉ W) :
    ∃ ell : ℝ, 0 < ell ∧ ell ≤ a ∧ ell ≤ b ∧
      N.scale / (2 * a7X * N.epsilon) ≤ ell ∧
      dist (gamma ell) (sigma ell) ≤ (4 * Real.pi) * N.scale ∧
      dist (gamma ell) (sigma ell) ≤
        (8 * Real.pi * a7X * N.epsilon) * ell := by
  obtain ⟨s, hs, iDm, mgz⟩ := p8U g N hdist hepsilon
    hW cW hy gLI ha kN axj fYC
  obtain ⟨t, ht, yOY, mgA⟩ := p8U g N hdist hepsilon
    hW cW hy gLI hb oO bb1 fYD
  have iJ : dist (gamma s) (sigma t) ≤ (2 * Real.pi) * N.scale := by
    rw [hdist]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) N.iO.le)
      (N.bR1 iDm yOY)
  obtain ⟨ell, hell, edV, dGa, ahb, ahd⟩ := p8M
    kN oO (axj.trans bb1.symm) hs ht mgz mgA iJ
  have fe9 : dist (gamma ell) (sigma ell) ≤ (4 * Real.pi) * N.scale := by
    nlinarith [ahd]
  exact ⟨ell, hell, edV, dGa, ahb, fe9,
    p8N g N ahb fe9⟩
end d78
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
local notation:max D ".laplacian_nonneg_of_isLocalMin" =>
  PoincareMT.aO.eIN D
set_option autoImplicit false
open Set Filter
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M30
theorem yQu
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ M] [CompactSpace M]
    (hC : kD.{u})
    {J : Set ℝ} (F : bY n M J)
    {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ J) (p : M) :
    ∃ x : M, (F.connection a).aF x ≤
      (F.connection b).aF p := by
  by_cases heq : a = b
  · subst b
    exact ⟨p, le_rfl⟩
  have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
  have hreg := hC.azp n M J F
  have hsmooth (t : ℝ) (ht : t ∈ J) :
      Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F.connection t).aF := by
    have hc : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun _ : M => t) := contMDiff_const
    have hi : Qi (𝓡 n) (𝓡 n) ∞ (fun x : M => x) := contMDiff_id
    exact ContMDiffOn.comp_contMDiff (I := 𝓡 n)
      (I' := 𝓘(ℝ, ℝ).prod (𝓡 n)) (I'' := 𝓘(ℝ, ℝ))
      (f := fun x : M => (t, x))
      (g := fun q : ℝ × M => (F.connection q.1).aF q.2)
      hreg (hc.prodMk hi) (fun x => ⟨ht, mem_univ x⟩)
  have haJ : a ∈ J := hJ ⟨le_rfl, hab⟩
  obtain ⟨x₀, _hx₀, hmin⟩ := isCompact_univ.exists_isMinOn
    (show (univ : Set M).Nonempty from ⟨p, mem_univ p⟩)
    (hsmooth a haJ).continuous.continuousOn
  let m := (F.connection a).aF x₀
  let f : ℝ → M → ℝ := fun s x => (F.connection (a + s)).aF x - m
  let v : ℝ → M → ℝ := fun s x =>
    (F.connection (a + s)).laplacian (F.connection (a + s)).aF x +
      2 * (F.connection (a + s)).z6 x
  have hmap : MapsTo (fun s : ℝ => a + s) (Icc 0 (b - a)) J := by
    intro s hs
    apply hJ
    constructor <;> linarith [hs.1, hs.2]
  have lB : Qu (fun q : ℝ × M => (a + q.1, q.2)) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  have hf : Ql (Function.uncurry f) (Icc 0 (b - a) ×ˢ (univ : Set M)) :=
    (hreg.continuousOn.comp lB.continuousOn
      (fun q hq => ⟨hmap hq.1, mem_univ q.2⟩)).sub continuousOn_const
  have hderiv : ∀ s ∈ Icc 0 (b - a), ∀ x : M,
      Qp (fun r => f r x) (v s x) (Icc 0 (b - a)) s := by
    intro s hs x
    have hc : Qp (fun r : ℝ => a + r) 1 (Icc 0 (b - a)) s :=
      ((hasDerivAt_id s).const_add a).hasDerivWithinAt
    simpa only [Function.comp_def, mul_one] using
      ((hC.ay4 n M J F (a + s) (hmap hs) x).comp s hc hmap).sub_const m
  have aev : ∀ s ∈ Ioc 0 (b - a), ∀ x : M,
      (∀ y : M, f s x ≤ f s y) → f s x ≤ 0 → -0 * f s x ≤ v s x := by
    intro s hs x mgS _hneg
    have hlocal : IsLocalMin (F.connection (a + s)).aF x := by
      apply Filter.Eventually.of_forall
      intro y
      exact (sub_le_sub_iff_right m).mp (mgS y)
    have ab7 := (F.connection (a + s)).laplacian_nonneg_of_isLocalMin
      (hsmooth (a + s) (hmap ⟨hs.1.le, hs.2⟩)).contMDiffAt hlocal
    have asQ : 0 ≤ (F.connection (a + s)).z6 x := by
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp only [v]
    linarith
  have oC (x : M) : 0 ≤ f 0 x := by
    change 0 ≤ (F.connection (a + 0)).aF x - m
    rw [add_zero]
    exact sub_nonneg.mpr (hmin (mem_univ x))
  have hfinal := M04.fMP (K := 0) hpos f v
    hf hderiv aev oC (b - a) ⟨hpos.le, le_rfl⟩ p
  refine ⟨x₀, ?_⟩
  have lZ4 : a + (b - a) = b := by ring
  change 0 ≤ (F.connection (a + (b - a))).aF p -
    (F.connection a).aF x₀ at hfinal
  rw [lZ4] at hfinal
  exact sub_nonneg.mp hfinal
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem yQv
    (hC : kD.{u})
    {T : ℝ} (L : akC.{u} (Ioc (-T) 0))
    [CompactSpace L.carrier.carrier] :
    ∀ t ∈ Ioc (-T) 0, ∃ x : L.carrier.carrier,
      (L.flow.connection t).aF x ≤ 1 := by
  intro t ht
  obtain ⟨x, hx⟩ := yQu hC L.flow ht.2
    (fun s hs => ⟨ht.1.trans_le hs.1, hs.2⟩) L.base
  exact ⟨x, L.bC9 ▸ hx⟩
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.M30.bep
variable {n : ℕ} {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
  [∀ k, Qe (𝓡 n) ∞ (M k)]
  {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k} {A : ℝ}
  (G : bep g p A)
private theorem mft {γ : ℝ → G.f9.carrier}
    (hγ : letI := G.f9.topologicalSpace
      letI := G.f9.chartedSpace
      letI := G.f9.isManifold
      ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 γ (Icc (0 : ℝ) 1)) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ᶠ k in atTop,
      (g (G.subsequence k)).pathELength (G.embedding k ∘ γ) 0 1 ≤
        ENNReal.ofReal (Real.sqrt 2) * G.adP.pathELength γ 0 1 := by
  let : TopologicalSpace G.f9.carrier := G.f9.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : IsManifold (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  let K := γ '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  obtain ⟨j, hj⟩ := G.aoZ hK
  filter_upwards [G.p7D hK, eventually_ge_atTop j]
    with k hk hjk
  rw [M13.aUb,
    M13.aUb,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
  apply ENNReal.ofReal_le_ofReal
  have hγt : γ t ∈ K := mem_image_of_mem γ ⟨ht.1.le, ht.2.le⟩
  have hmap := (G.aRj k
    ⟨γ t, G.auQ hjk (hj hγt)⟩).contMDiffAt
  have hdiff : MDifferentiableAt 𝓘(ℝ) (𝓡 n) γ t :=
    (hγ.mdifferentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le⟩).mdifferentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  change Real.sqrt _ ≤ Real.sqrt 2 * Real.sqrt _
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  rw [mfderiv_comp t (hmap.mdifferentiableAt (by simp)) hdiff]
  exact hk (γ t) hγt (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)
theorem yL4 {r : ℝ} {x : G.f9.carrier}
    (hx : letI := G.f9.topologicalSpace
      letI := G.f9.chartedSpace
      letI := G.f9.isManifold
      x ∈ G.adP.ball G.base r) :
    ∀ᶠ k in atTop,
      G.embedding k x ∈ (g (G.subsequence k)).ball (p (G.subsequence k)) (2 * r) := by
  let : TopologicalSpace G.f9.carrier := G.f9.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : IsManifold (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  obtain ⟨γ, h0, h1, hγ, uj⟩ := M13.eJL G.adP hx
  obtain ⟨j, hj⟩ := G.aoZ
    (isCompact_Icc.image_of_continuousOn hγ.continuousOn)
  filter_upwards [G.mft hγ, eventually_ge_atTop j] with k hk hjk
  have hf : ContMDiffOn (𝓡 n) (𝓡 n) 1 (G.embedding k) (G.exhaustion k) := by
    intro y hy
    exact ((G.aRj k ⟨y, hy⟩).contMDiffAt.of_le (by simp)).contMDiffWithinAt
  have hη : ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 (G.embedding k ∘ γ) (Icc (0 : ℝ) 1) :=
    hf.comp hγ (fun t ht => G.auQ hjk (hj (mem_image_of_mem γ ht)))
  have hη0 : (G.embedding k ∘ γ) 0 = p (G.subsequence k) := by
    simpa only [Function.comp_apply, h0] using G.ay7 k
  have hη1 : (G.embedding k ∘ γ) 1 = G.embedding k x := by
    simp only [Function.comp_apply, h1]
  have hdist := M13.dNB (g (G.subsequence k)) hη hη0 hη1 zero_le_one
  have yT : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have mfu : Real.sqrt 2 ≤ 2 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  change _ < ENNReal.ofReal (2 * r)
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt 2) * G.adP.pathELength γ 0 1 := hdist.trans hk
    _ < ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal r :=
      (ENNReal.mul_lt_mul_right (ne_of_gt (ENNReal.ofReal_pos.mpr yT))
        ENNReal.ofReal_ne_top) uj
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal r :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal mfu) le_rfl
    _ = ENNReal.ofReal (2 * r) := (ENNReal.ofReal_mul (by norm_num)).symm
theorem yL3 {r : ℝ} {l : ℕ}
    (hcover : ∀ᶠ k in atTop,
      (g (G.subsequence k)).ball (p (G.subsequence k)) (2 * r) ⊆
        G.embedding k '' G.exhaustion l) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    G.adP.ball G.base r ⊆ G.exhaustion l := by
  let : TopologicalSpace G.f9.carrier := G.f9.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : IsManifold (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  intro x hx
  obtain ⟨i, hi⟩ := G.aoZ (K := {x}) isCompact_singleton
  have fpD : x ∈ G.exhaustion i := hi (mem_singleton x)
  obtain ⟨k, bqR, ddt, hlk, hik⟩ :=
    (hcover.and ((G.yL4 hx).and
      ((eventually_ge_atTop l).and (eventually_ge_atTop i)))).exists
  obtain ⟨y, hy, heq⟩ := bqR ddt
  have hyx : y = x := congrArg Subtype.val ((G.bCJ k).injective
    (a₁ := ⟨y, G.auQ hlk hy⟩)
    (a₂ := ⟨x, G.auQ hik fpD⟩) heq)
  simpa only [hyx] using hy
end PoincareMT.M30.bep
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.M30
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [Qe (𝓡 n) ∞ M] in
private theorem yLC (U : TopologicalSpace.Opens M)
    (hne : Nonempty U) :
    Qk (𝓡 n) (𝓡 n) ∞
      (U.openPartialHomeomorphSubtypeCoe hne).symm (U : Set M) := by
  let e := U.openPartialHomeomorphSubtypeCoe hne
  intro y hy
  have heq : (Subtype.val ∘ e.symm) =ᶠ[𝓝 y] (id : M → M) := by
    filter_upwards [U.isOpen.mem_nhds hy] with z hz
    exact e.right_inv (by simpa only [e,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] using hz)
  apply ContMDiffAt.contMDiffWithinAt
  apply (ContMDiffAt.subtypeVal_comp_iff U e.symm y).mp
  exact contMDiffAt_id.congr_of_eventuallyEq heq
variable (g : RiemannianMetric n M) (U : TopologicalSpace.Opens M)
  (h : RiemannianMetric n U)
  (hinner : ∀ (x : U) (v w : Qc (𝓡 n) x),
    h.inner x v w = g.inner (x : M)
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w))
include hinner
private theorem yLD {η : ℝ → U} {a b : ℝ}
    (hη : Qk 𝓘(ℝ) (𝓡 n) 1 η (Icc a b)) :
    h.pathELength η a b = g.pathELength (Subtype.val ∘ η) a b := by
  rw [M13.aUb,
    M13.aUb]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  have hηt : MDifferentiableAt 𝓘(ℝ) (𝓡 n) η t :=
    ((hη.mdifferentiableOn one_ne_zero) t ⟨ht.1.le, ht.2.le⟩).mdifferentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  rw [mfderiv_comp t
    ((contMDiff_subtype_val (I := 𝓡 n) (U := U) (n := 1)).mdifferentiable
      one_ne_zero (η t)) hηt]
  change ENNReal.ofReal (Real.sqrt (h.inner (η t) _ _)) =
    ENNReal.ofReal (Real.sqrt (g.inner (η t : M) _ _))
  rw [hinner]
  rfl
private theorem yLE {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qk 𝓘(ℝ) (𝓡 n) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) (U : Set M)) :
    ∃ η : ℝ → U, Qk 𝓘(ℝ) (𝓡 n) 1 η (Icc a b) ∧
      EqOn (Subtype.val ∘ η) γ (Icc a b) ∧
      h.pathELength η a b = g.pathELength γ a b := by
  let hne : Nonempty U := ⟨⟨γ a, hγU ⟨le_rfl, hab⟩⟩⟩
  let e := U.openPartialHomeomorphSubtypeCoe hne
  let η := e.symm ∘ γ
  have hη : Qk 𝓘(ℝ) (𝓡 n) 1 η (Icc a b) :=
    ((yLC U hne).of_le (by simp)).comp hγ hγU
  have heq : EqOn (Subtype.val ∘ η) γ (Icc a b) := by
    intro t ht
    exact e.right_inv (by simpa only [e,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] using hγU ht)
  refine ⟨η, hη, heq, ?_⟩
  rw [yLD g U h hinner hη]
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.pathELength_congr heq
theorem yLF (p q : U) {r : ℝ}
    (hball : g.ball (p : M) r ⊆ (U : Set M))
    (hq : (q : M) ∈ g.ball (p : M) r) :
    h.edist p q = g.edist (p : M) (q : M) := by
  refine le_antisymm ?_
    (h.cN9 g contMDiff_subtype_val hinner p q)
  apply le_of_forall_gt
  intro l hl
  obtain ⟨γ, h0, h1, hγ, hlen⟩ :=
    M13.eJL g (lt_min hl hq)
  have abP : MapsTo γ (Icc (0 : ℝ) 1) (g.ball (p : M) r) := by
    simpa only [h0] using
      g.eKs hγ (hlen.trans_le (min_le_right _ _))
  obtain ⟨η, hη, heq, uj⟩ :=
    yLE g U h hinner zero_le_one hγ (fun _ ht => hball (abP ht))
  have hη0 : η 0 = p := Subtype.ext ((heq (by norm_num)).trans h0)
  have hη1 : η 1 = q := Subtype.ext ((heq (by norm_num)).trans h1)
  calc
    h.edist p q ≤ h.pathELength η 0 1 := M13.dNB h hη hη0 hη1 zero_le_one
    _ = g.pathELength γ 0 1 := uj
    _ < l := hlen.trans_le (min_le_left _ _)
theorem j0I (p : U) {r : ℝ}
    (hball : g.ball (p : M) r ⊆ (U : Set M)) :
    h.ball p r = (Subtype.val : U → M) ⁻¹' g.ball (p : M) r := by
  ext q
  change h.edist p q < ENNReal.ofReal r ↔ g.edist (p : M) (q : M) < ENNReal.ofReal r
  constructor
  · exact fun hq =>
      (h.cN9 g contMDiff_subtype_val hinner p q).trans_lt hq
  · intro hq
    rwa [yLF g U h hinner p q hball hq]
theorem yLG (p : U) {r : ℝ}
    (hball : g.ball (p : M) r ⊆ (U : Set M)) :
    (Subtype.val : U → M) '' h.ball p r = g.ball (p : M) r := by
  rw [j0I g U h hinner p hball]
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq
  · intro hx
    exact ⟨⟨x, hball hx⟩, hx, rfl⟩
theorem yLH (p : U) {r : ℝ}
    (hball : g.ball (p : M) r ⊆ (U : Set M)) :
    closure (h.ball p r) = (Subtype.val : U → M) ⁻¹' closure (g.ball (p : M) r) := by
  rw [j0I g U h hinner p hball]
  exact (U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage
    continuous_subtype_val _).symm
theorem p7G (p : U) {r : ℝ}
    (hcompact : Qj (closure (g.ball (p : M) r)))
    (hclosure : closure (g.ball (p : M) r) ⊆ (U : Set M)) :
    Qj (closure (h.ball p r)) := by
  rw [yLH g U h hinner p (subset_closure.trans hclosure)]
  apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hcompact
  intro x hx
  exact ⟨⟨x, hclosure hx⟩, rfl⟩
variable [T3Space M] [SecondCountableTopology M] [Qf M] [Qg M]
theorem yLI {B : Set U} (hB : MeasurableSet B) :
    m7 h B = m7 g ((Subtype.val : U → M) '' B) := by
  rw [auP, auP]
  exact (h.kVj g contMDiff_subtype_val hinner
    isOpen_univ (Set.injOn_of_injective Subtype.val_injective) hB (subset_univ B)).symm
theorem p7H (p : U) {r : ℝ}
    (hball : g.ball (p : M) r ⊆ (U : Set M)) :
    m7 h (h.ball p r) = m7 g (g.ball (p : M) r) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : U → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qc (𝓡 n) : U → Type _) :=
    ⟨⟨h.inner, h.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace U := EMetricSpace.ofRiemannianMetric (𝓡 n) U
  have hB : MeasurableSet (h.ball p r) :=
    (isOpen_lt (continuous_const.edist continuous_id) continuous_const).measurableSet
  rw [yLI g U h hinner hB,
    yLG g U h hinner p hball]
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bY
variable {N : Type*} [Qb N] [Qf N] [Qg N]
  [T3Space N] [Qd (Qa ℝ (Fin 2)) N] [Qe (𝓡 2) ∞ N]
  (F : bY 2 N (Iic 0))
  (aeV : ∀ t ≤ 0, aC7 (F.metric t) (F.connection t))
include aeV
theorem wbA (p : N) (t : ℝ) (ht : t ≤ 0) :
    (F.metric t).e6 =
      ENNReal.ofReal (1 - (F.connection 0).aF p * t) •
        (F.metric 0).e6 := by
  obtain ⟨r, hr, he⟩ := (bXu _).mp
    (aeV 0 le_rfl)
  have hs : 0 < 1 - (F.connection 0).aF p * t := by
    rw [he p]
    nlinarith
  have d7 : F.metric t = ac3 (F.metric 0)
      (1 - (F.connection 0).aF p * t) hs := by
    have hi : (F.metric t).inner = (ac3 (F.metric 0)
        (1 - (F.connection 0).aF p * t) hs).inner := by
      funext x
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      change (F.metric t).inner x v w =
        (1 - (F.connection 0).aF p * t) * (F.metric 0).inner x v w
      rw [F.pcP aeV t ht, he x, he p]
    generalize F.metric t = g at hi ⊢
    generalize ac3 (F.metric 0)
      (1 - (F.connection 0).aF p * t) hs = h at hi ⊢
    cases g
    cases h
    cases hi
    rfl
  rw [d7, a9f.lD4]
omit [Qf N] [Qg N] [T3Space N] in
theorem wbB (t : ℝ) (ht : t < 0) (p : N) :
    (F.connection t).aF p ≤ (-t)⁻¹ := by
  obtain ⟨r, hr, he⟩ := (bXu _).mp
    (aeV 0 le_rfl)
  have hi := F.pcQ aeV t ht.le p
  rw [he p] at hi
  have heq := congrArg Inv.inv hi
  simp only [inv_inv] at heq
  rw [heq]
  have hrinv := inv_pos.mpr hr
  apply (inv_le_inv₀ (by linarith : 0 < r⁻¹ - t) (neg_pos.mpr ht)).mpr
  linarith
end PoincareMT.bY
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
theorem oz.dDh
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
    (K : oz 3 M) (amp : ¬ Qj (Set.univ : Set M)) :
    ¬ aWx K := by
  intro aeV
  exact amp (isCompact_univ_iff.mpr
    (bfX.jKu (K.flow.connection 0)
      (K.complete 0 le_rfl) (aeV 0 le_rfl)))
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY.Splitting
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
theorem lDz
    (F : bY 2 M (Iic 0))
    (aeV : ∀ s ≤ 0,
      aC7 (F.metric s) (F.connection s))
    {t : ℝ} (ht : t ≤ 0) (p : M) {u : ℝ} (hu : u ≤ 0)
    (x : M) (v w : Qc (𝓡 2) x) :
    (F.metric (t + u / (F.connection t).aF p)).inner x v w =
      (1 - u) * (F.metric t).inner x v w := by
  let Q := (F.connection t).aF p
  obtain ⟨R, hR, hscalar⟩ :=
    (bXu _).mp (aeV t ht)
  have hQ : 0 < Q := by simpa only [Q, hscalar] using hR
  have htime : MapsTo (fun s : ℝ => t + s / Q) (Iic 0) (Iic 0) := by
    intro s hs
    exact add_nonpos ht (div_nonpos_of_nonpos_of_nonneg hs hQ.le)
  let G := F.cmV Q hQ t htime F.interval F.nontrivial
  have wat (s : ℝ) (hs : s ≤ 0) :
      aC7 (G.metric s) (G.connection s) := by
    obtain ⟨r, hr, lDH⟩ :=
      (bXu _).mp
        (aeV (t + s / Q) (htime hs))
    apply (bXu _).mpr
    refine ⟨Q⁻¹ * r, mul_pos (inv_pos.mpr hQ) hr, ?_⟩
    intro y
    change (asA _ _ Q hQ).aF y = _
    rw [bnW, lDH]
  have aoQ (y : M) : (G.connection 0).aF y = 1 := by
    change (asA _ _ Q hQ).aF y = 1
    rw [bnW]
    have ht0 : t + 0 / Q = t := by simp
    rw [ht0, hscalar]
    rw [show Q = R from hscalar p]
    exact inv_mul_cancel₀ hR.ne'
  have he := wau G wat aoQ u hu x v w
  change Q * (F.metric (t + u / Q)).inner x v w =
    (1 - u) * (Q * (F.metric (t + 0 / Q)).inner x v w) at he
  simp only [zero_div, add_zero] at he
  apply (mul_left_cancel₀ hQ.ne')
  calc
    Q * (F.metric (t + u / Q)).inner x v w =
        (1 - u) * (Q * (F.metric t).inner x v w) := he
    _ = Q * ((1 - u) * (F.metric t).inner x v w) := by ring
end PoincareMT.bY.Splitting
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
noncomputable def c2a (N : d9 g) : M → ℝ :=
  fun x => (N.dD x).2
noncomputable def cBy :
    Qa ℝ (Fin (2 + 1)) ≃L[ℝ] Qa ℝ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finCongr (by norm_num))).toContinuousLinearEquiv
noncomputable def jLF :
    Qa ℝ (Fin 3) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ).comp
    ((RiemannianMetric.alu 2).symm.toContinuousLinearMap.comp
      (cBy.symm.toContinuousLinearMap))
noncomputable def b1V (N : d9 g) (q : aZ) :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M := by
  letI := RiemannianMetric.aAN (n := 2) (M := aZ)
  let e := aLm
  let c := (chartAt (EuclideanSpace ℝ (Fin 2)) q).symm
  exact ((cBy.symm.toHomeomorph.toOpenPartialHomeomorph.trans
      (RiemannianMetric.ceN e c)).trans N.aMz)
@[simp] theorem pgy
    (N : d9 g) (q : aZ) (x : EuclideanSpace ℝ (Fin 3)) :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    N.b1V q x =
      N.cO ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm
        ((RiemannianMetric.alu 2).symm
          (cBy.symm x)).1,
        ((RiemannianMetric.alu 2).symm
          (cBy.symm x)).2) := by
  letI := RiemannianMetric.aAN (n := 2) (M := aZ)
  rfl
theorem wkB
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    cBy (RiemannianMetric.alu 2
      ((0 : EuclideanSpace ℝ (Fin 2)), s)) ∈
      (N.b1V q).source := by
  letI := RiemannianMetric.aAN (n := 2) (M := aZ)
  simp [b1V, OpenPartialHomeomorph.trans_source,
    RiemannianMetric.sWD,
    Poincare.Geometry.Riemannian.akh.bVK,
    acG, aLm, hs]
  change ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm 0, s) ∈
    N.aMz.source
  rw [Poincare.Geometry.Riemannian.akh.a9O]
  exact ⟨mem_univ _, hs⟩
theorem wkC
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    N.b1V q (cBy (RiemannianMetric.alu 2
      ((0 : EuclideanSpace ℝ (Fin 2)), s))) = N.cO (q, s) := by
  letI := RiemannianMetric.aAN (n := 2) (M := aZ)
  rw [pgy]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  rw [Poincare.Geometry.Riemannian.akh.a9O]
theorem pgz
    (N : d9 g) (q : aZ) :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (N.b1V q)
      (N.b1V q).source := by
  letI := RiemannianMetric.aAN (n := 2) (M := aZ)
  let e := aLm
  let c := (chartAt (EuclideanSpace ℝ (Fin 2)) q).symm
  let a := cBy.symm.toHomeomorph.toOpenPartialHomeomorph
  have ha : ContMDiffOn (𝓡 3) (𝓡 (2 + 1)) ∞ (a : _ → _) a.source := by
    exact cBy.symm.contDiff.contMDiff.contMDiffOn
  have hc : ContMDiffOn (𝓡 2) (𝓡 2) ∞ c c.source :=
    contMDiffOn_chart_symm
  have hp := RiemannianMetric.nXR e c hc
  have hn := N.fSE
  have hap := hp.comp' ha
  simpa [b1V, a, e, c, OpenPartialHomeomorph.trans_source,
    aMz, acG, Function.comp_def] using
    hn.comp' hap
theorem pgA
    (N : d9 g) (q : aZ) :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (N.b1V q).symm
      (N.b1V q).target := by
  letI := RiemannianMetric.aAN (n := 2) (M := aZ)
  let e := aLm
  let c := (chartAt (EuclideanSpace ℝ (Fin 2)) q).symm
  let a := cBy.symm.toHomeomorph.toOpenPartialHomeomorph
  have ha : ContMDiffOn (𝓡 (2 + 1)) (𝓡 3) ∞ (a.symm : _ → _) a.target := by
    exact cBy.contDiff.contMDiff.contMDiffOn
  have hc : ContMDiffOn (𝓡 2) (𝓡 2) ∞ c.symm c.target :=
    contMDiffOn_chart
  have hp := RiemannianMetric.nXS e c hc
  have hn := N.iom
  have hpn := hp.comp' hn
  simpa [b1V, a, e, c,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.trans_target, aMz,
    acG, Function.comp_def] using ha.comp' hpn
theorem wkD
    (N : d9 g) (q : aZ)
    {p : Qa ℝ (Fin 3)} (hp : p ∈ (N.b1V q).source) :
    c2a N (N.b1V q p) =
      jLF ((p : Qa ℝ (Fin 3))) := by
  letI := RiemannianMetric.aAN (n := 2) (M := aZ)
  rw [c2a, pgy]
  have hsource :
      ((cBy.symm.toHomeomorph.toOpenPartialHomeomorph.trans
        (RiemannianMetric.ceN aLm
          (chartAt (Qa ℝ (Fin 2)) q).symm)) p) ∈
        N.aMz.source := by
    simpa only [b1V, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_symm, Set.mem_preimage] using hp.2
  have jU := N.aib hsource
  change N.dD
      (N.cO ((chartAt (Qa ℝ (Fin 2)) q).symm
        ((RiemannianMetric.alu 2).symm
          (cBy.symm p)).1,
        ((RiemannianMetric.alu 2).symm
          (cBy.symm p)).2)) =
      ((chartAt (Qa ℝ (Fin 2)) q).symm
        ((RiemannianMetric.alu 2).symm
          (cBy.symm p)).1,
        ((RiemannianMetric.alu 2).symm
          (cBy.symm p)).2) at jU
  change (N.dD
      (N.cO ((chartAt (Qa ℝ (Fin 2)) q).symm
        ((RiemannianMetric.alu 2).symm
          (cBy.symm p)).1,
        ((RiemannianMetric.alu 2).symm
          (cBy.symm p)).2))).2 = _
  rw [jU]
  rfl
theorem wkE
    (N : d9 g) (D : aO g) (q : aZ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ (N.b1V q).source)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    D.k8 (c2a N) (N.b1V q p)
        (mfderiv (𝓡 3) (𝓡 3) (N.b1V q) p v)
        (mfderiv (𝓡 3) (𝓡 3) (N.b1V q) p w) =
      -jLF
        (abq.aaZ
          (g.c7 (N.b1V q)) p v w) := by
  letI := RiemannianMetric.aAN (n := 2) (M := aZ)
  apply pgB D (N.b1V q)
    (N.pgz q) (N.pgA q) hp
  · have hx : N.b1V q p ∈ N.carrier := by
      have hmap := (N.b1V q).map_source hp
      change N.b1V q p ∈
        N.aMz.target ∩ _ at hmap
      exact hmap.1
    have hi := N.afX.contMDiffAt
      (N.rO.mem_nhds hx)
    have hsnd : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : aZ × ℝ => z.2)
        (N.dD (N.b1V q p)) :=
      contMDiffAt_snd
    exact hsnd.comp _ hi
  · filter_upwards [(N.b1V q).open_source.mem_nhds hp] with x hx
    exact N.wkD q hx
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
def afE : Module.Basis (Fin 3) ℝ (Qa ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex ((finRotate 3).symm)
@[simp] theorem fkl (i : Fin 3) :
    (RiemannianMetric.alu 2).symm (afE i) =
      oK i := by
  fin_cases i <;> apply Prod.ext
  all_goals first
  | (ext j; fin_cases j <;> simp [afE,
      RiemannianMetric.alu, oK,
      Poincare.EuclideanSpace.eGU,
      Poincare.EuclideanSpace.aYw, EuclideanSpace.basisFun_apply])
  | simp [afE, RiemannianMetric.alu,
      oK, Poincare.EuclideanSpace.eGU,
      EuclideanSpace.basisFun_apply]
def aYb (x : Qa ℝ (Fin 3)) :
    Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ :=
  (bFQ ((RiemannianMetric.alu 2).symm x)).bilinearComp
    (RiemannianMetric.alu 2).symm.toContinuousLinearMap
    (RiemannianMetric.alu 2).symm.toContinuousLinearMap
theorem eSB (q : aZ) (s : ℝ)
    (x : Qa ℝ (Fin 3)) (i j : Fin 3) :
    aYb x
        (afE i) (afE j) =
      ab6 0 (chartAt (Qa ℝ (Fin 2)) q)
        ((0, s) + (RiemannianMetric.alu 2).symm x) i j := by
  simp only [aYb, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearEquiv.coe_coe, fkl,
    ctI, bS4,
    sub_zero, mul_one, Prod.fst_add, zero_add]
namespace d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
def bv2 (N : d9 g) (q : aZ)
    (s : ℝ) (x : Qa ℝ (Fin 3)) :
    Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ :=
  (N.bmK q
    ((0, s) + (RiemannianMetric.alu 2).symm x)).bilinearComp
      (RiemannianMetric.alu 2).symm.toContinuousLinearMap
      (RiemannianMetric.alu 2).symm.toContinuousLinearMap
omit [Qf M] [Qg M] [T2Space M] [T3Space M] in
theorem jLj
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (i j : Fin 3) :
    (fun x => vh N.azh
      (chartAt (Qa ℝ (Fin 2)) q)
      ((0, s) + (RiemannianMetric.alu 2).symm x) i j) =ᶠ[𝓝 0]
    (fun x => N.bv2 q s x
      (afE i) (afE j)) := by
  have hcenter : Tendsto
      (fun x => (0, s) + (RiemannianMetric.alu 2).symm x)
      (𝓝 0) (𝓝 (0, s)) := by
    simpa only [Pi.add_def, map_zero, add_zero] using
      (((continuous_const (y := (0, s))).add
        (RiemannianMetric.alu 2).symm.continuous).tendsto
        (0 : Qa ℝ (Fin 3)))
  have h := (N.fgQ q
    (y := (0, s)) hs i j).comp_tendsto hcenter
  simpa only [Function.comp_def, map_zero, add_zero, bv2,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
    fkl] using h
theorem wiq :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [Qb M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
      [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g) (q : aZ) {s : ℝ},
      s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → ∀ r : ℕ, r ≤ 2 → ∀ i j : Fin 3,
      ‖iteratedFDeriv ℝ r (fun x =>
        N.bv2 q s x
            (afE i) (afE j) -
          aYb x
            (afE i) (afE j)) 0‖ ≤
        C * N.epsilon := by
  obtain ⟨C, hC, hbound⟩ := wir.{u}
  let T := (RiemannianMetric.alu 2).symm
  let A := max 1 ‖T.toContinuousLinearMap‖
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨C * A ^ 2, mul_pos hC (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hA)), ?_⟩
  intro M _ _ _ _ _ _ _ g N q s hs r hr i j
  have hε := N.epsilon_pos
  let E := fun p => vh N.azh
    (chartAt (Qa ℝ (Fin 2)) q) p i j -
      ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p i j
  have heq : (fun x => E ((0, s) + T x)) =ᶠ[𝓝 0]
      (fun x => N.bv2 q s x
          (afE i) (afE j) -
        aYb x
          (afE i) (afE j)) := by
    filter_upwards [N.jLj q hs i j]
      with x hx
    dsimp only [E, T]
    rw [hx, eSB q s]
  rw [← (heq.iteratedFDeriv ℝ r).self_of_nhds]
  have h := Poincare.Analysis.Calculus.fgZ
    T (fun p => E ((0, s) + p)) r 0
  simp only [map_zero, iteratedFDeriv_comp_add_left, add_zero] at h
  have hpow : ‖T.toContinuousLinearMap‖ ^ r ≤ A ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) r).trans
      (pow_le_pow_right₀ hA hr)
  exact h.trans ((mul_le_mul (hbound N q hs r hr i j) hpow
    (pow_nonneg (norm_nonneg _) _) (by positivity)).trans_eq (by ring))
end d9
end PoincareMT
end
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
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem qkk
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (q : ℕ) (x : Qa ℝ (Fin n)) (i j : Fin n) :
    ‖iteratedFDeriv ℝ q (fun y => g.aJA y i j) x‖ ≤
      ‖iteratedFDeriv ℝ q (fun y => (g.jd y).inverse) x‖ := by
  have hi : (g.jd x).IsInvertible := g.akx x
  have hI := hi.contDiffAt_map_inverse.comp x
    (g.afL x)
  have hp (k : Fin n) : ‖EuclideanSpace.proj (𝕜 := ℝ) k‖ = 1 := by
    have heq : EuclideanSpace.proj (𝕜 := ℝ) k =
        innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ k) := by
      ext v
      simp only [PiLp.proj_apply, innerSL_apply_apply, EuclideanSpace.basisFun_inner]
    rw [heq, innerSL_apply_norm, (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one]
  have hq : (q : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have h₁ := (EuclideanSpace.proj (𝕜 := ℝ) j).norm_iteratedFDeriv_comp_left
    (hI.clm_apply (contDiffAt_const (c := EuclideanSpace.proj (𝕜 := ℝ) i))) hq
  have h₂ := norm_iteratedFDeriv_clm_apply_const (c := EuclideanSpace.proj (𝕜 := ℝ) i) hI hq
  rw [hp j, one_mul] at h₁
  rw [hp i, one_mul] at h₂
  exact h₁.trans h₂
theorem zmB
    (n q : ℕ) (c : ℝ) (hc : 0 ≤ c) (K : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j)
    {a : ℝ} (ha : 0 < a) (b A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g)
        (x : Qa ℝ (Fin n)),
        ‖g.jd x‖ ≤ b →
        (∀ v, a * ‖v‖ ^ 2 ≤ g.jd x v v) →
        (∀ v, g.cV x v ≤ c * ‖v‖) →
        (∀ s ≤ q + 1, D.aah s x ≤ K s) →
        (∀ j, 1 ≤ j → j ≤ q → ‖iteratedFDeriv ℝ j g.jd x‖ ≤ A ^ j) →
        ∀ p r : Fin n, ‖iteratedFDeriv ℝ (q + 1)
          (fun y => D.e4 y (EuclideanSpace.basisFun (Fin n) ℝ p)
            (EuclideanSpace.basisFun (Fin n) ℝ r)) x‖ ≤
          C * (1 + ‖iteratedFDeriv ℝ (q + 1) g.jd x‖) := by
  classical
  obtain ⟨I, hI, hinv⟩ := qkl
    (E := Qa ℝ (Fin n)) q ha b A hA
  obtain ⟨I', hI', hinv'⟩ := zmC
    (E := Qa ℝ (Fin n)) q ha b A hA
  obtain ⟨R, hR, hrm⟩ := mnt
    n q 0 c hc K hK ha b A hA
  obtain ⟨R', hR', zmD⟩ := zmw
    n q 0 c hc K hK ha b A hA
  let L := ContinuousLinearMap.mul ℝ ℝ
  let S : ℝ := ∑ i ∈ Finset.range (q + 2), ((q + 1).choose i : ℝ)
  let C : ℝ := ‖L‖ * (I * R' + I' * R + I * R) * S
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨(n : ℝ) * (n * C), by positivity, ?_⟩
  intro g D x hnorm hell hm kq qO p r
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let T : ℝ := 1 + ‖iteratedFDeriv ℝ (q + 1) g.jd x‖
  have hT : 1 ≤ T := le_add_of_nonneg_right (norm_nonneg _)
  have lSz := hinv g.jd x (g.afL x)
    hnorm hell qO
  have zmE := hinv' g.jd x (g.afL x)
    hnorm hell qO
  have zmF := hrm g D e x hnorm hell hm (fun s hs => kq s (by omega)) qO
  have zmG := zmD g D e x hnorm hell hm (fun s hs => kq s (by omega)) qO
  let f (i j : Fin n) (y : Qa ℝ (Fin n)) :=
    g.aJA y i j * bTU D 0
      (fun k => e (![p, i, r, j] k)) y
  have hf (i j : Fin n) : Qn ℝ ∞ (f i j) x :=
    (g.kOK i j).contDiffAt.mul
      (j4o D 0 _).contDiffAt
  have hbound (i j : Fin n) : ‖iteratedFDeriv ℝ (q + 1) (f i j) x‖ ≤ C * T := by
    apply zmr L
      (g.kOK i j).contDiffAt
      (j4o D 0 _).contDiffAt q hI hR hI' hR' hT
    · intro s hs
      exact (qkk g s x i j).trans (lSz s hs)
    · intro s hs
      exact zmF s hs _
    · exact (qkk g (q + 1) x i j).trans zmE
    · exact zmG _
  have heq : (fun y => D.e4 y (e p) (e r)) = fun y => ∑ i, ∑ j, f i j y := by
    funext y
    rw [D.kPa]
    rfl
  rw [heq]
  have hsum (i : Fin n) := cyM
    (fun j => (hf i j).of_le (by exact_mod_cast le_top)) (hbound i)
  have hsmooth (i : Fin n) : Qn ℝ (q + 1) (fun y => ∑ j, f i j y) x :=
    ContDiffAt.sum (fun j _ => (hf i j).of_le (by exact_mod_cast le_top))
  have hsum₂ := cyM hsmooth hsum
  apply hsum₂.trans_eq
  simp only [Fintype.card_fin]
  ring
end PoincareMT.aaI
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
noncomputable def c0A (l : ℕ) (Θ : ℝ) : ℝ :=
  Θ * (max 1 Θ) ^ l
private noncomputable def a6G (n m : ℕ) (N : ℕ → ℝ) : ℝ :=
  2 * (n : ℝ) * (cHU m : ℝ) * N m *
    (∑ i ∈ Finset.range (m + 1), N i * N (m - i)) +
    2 * (m + 4 : ℕ) * (n : ℝ) ^ (m + 6) * N 0 * (N m) ^ 2
theorem oKD (l : ℕ) {Θ : ℝ} (hΘ : 0 ≤ Θ) :
    0 ≤ c0A l Θ := by
  unfold c0A
  positivity
private theorem oKE {ρ Θ : ℝ} {l d : ℕ}
    (hρ : 0 ≤ ρ) (hρΘ : ρ ^ 2 ≤ Θ) (hd : d ≤ l) :
    ρ ^ 2 * ρ ^ d ≤ c0A l Θ := by
  have hΘ : 0 ≤ Θ := (sq_nonneg ρ).trans hρΘ
  have hB : 1 ≤ max 1 Θ := le_max_left _ _
  have hΘB : Θ ≤ max 1 Θ := le_max_right _ _
  have hρB : ρ ≤ max 1 Θ := by nlinarith
  have hp : ρ ^ d ≤ (max 1 Θ) ^ l :=
    (pow_le_pow_left₀ hρ hρB d).trans (pow_le_pow_right₀ hB hd)
  exact mul_le_mul hρΘ hp (pow_nonneg hρ d) hΘ
private theorem uVu (n m l : ℕ) {ρ Θ : ℝ} (N : ℕ → ℝ)
    (hρ : 0 ≤ ρ) (hρΘ : ρ ^ 2 ≤ Θ) (hN : ∀ j, 0 ≤ N j) :
    ρ ^ 2 * (ρ ^ (m - l)) ^ 2 * a6G n m N ≤
      c0A l Θ * a6G n m (fun j => ρ ^ (j - l) * N j) := by
  let S := fun j => ρ ^ (j - l) * N j
  let Λ := c0A l Θ
  have hS (j : ℕ) : 0 ≤ S j := mul_nonneg (pow_nonneg hρ _) (hN j)
  have hterm (i : ℕ) (hi : i ≤ m) :
      ρ ^ 2 * (ρ ^ (m - l)) ^ 2 * (N m * (N i * N (m - i))) ≤
        Λ * (S m * (S i * S (m - i))) := by
    let d := m - l - ((i - l) + (m - i - l))
    have hexp : (i - l) + (m - i - l) + d = m - l := by
      dsimp [d]
      omega
    have hdl : d ≤ l := by dsimp [d]; omega
    have hp : (ρ ^ (m - l)) ^ 2 =
        ρ ^ d * ρ ^ (m - l) * ρ ^ (i - l) * ρ ^ (m - i - l) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    have he : ρ ^ 2 * (ρ ^ (m - l)) ^ 2 * (N m * (N i * N (m - i))) =
        (ρ ^ 2 * ρ ^ d) * (S m * (S i * S (m - i))) := by
      rw [hp]
      dsimp [S]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (oKE hρ hρΘ hdl)
      (mul_nonneg (hS m) (mul_nonneg (hS i) (hS (m - i))))
  have hsum : ρ ^ 2 * (ρ ^ (m - l)) ^ 2 *
      (N m * ∑ i ∈ Finset.range (m + 1), N i * N (m - i)) ≤
      Λ * (S m * ∑ i ∈ Finset.range (m + 1), S i * S (m - i)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact hterm i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hbase : ρ ^ 2 ≤ Λ := by
    simpa only [pow_zero, mul_one] using
      (oKE hρ hρΘ (Nat.zero_le l))
  have d7 : ρ ^ 2 * (ρ ^ (m - l)) ^ 2 * (N 0 * (N m) ^ 2) ≤
      Λ * (S 0 * (S m) ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hbase
      (mul_nonneg (hS 0) (sq_nonneg (S m)))
    dsimp [S] at h ⊢
    simp only [Nat.zero_sub, pow_zero, one_mul, mul_pow] at h ⊢
    nlinarith only [h]
  have h1 := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 2 * (n : ℝ) * (cHU m : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left d7
    (show 0 ≤ 2 * (m + 4 : ℕ) * (n : ℝ) ^ (m + 6) by positivity)
  unfold a6G
  change _ ≤ Λ * _
  dsimp only [S] at h1 h2
  nlinarith only [h1, h2]
private theorem uVv (n m : ℕ) {N : ℕ → ℝ} {H : ℝ}
    (hN : ∀ j, 0 ≤ N j) (hH : 0 ≤ H) (hbound : ∀ j ≤ m, N j ≤ H) :
    a6G n m N ≤ clR n m * H ^ 3 := by
  have hsum : (∑ i ∈ Finset.range (m + 1), N i * N (m - i)) ≤
      (m + 1 : ℕ) * H ^ 2 := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (m + 1), H ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        simpa only [pow_two] using
          mul_le_mul (hbound i hi') (hbound (m - i) (Nat.sub_le m i)) (hN _) hH
      _ = _ := by simp [nsmul_eq_mul]
  have hs0 : 0 ≤ ∑ i ∈ Finset.range (m + 1), N i * N (m - i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hN _) (hN _)
  have fO := mul_le_mul (hbound m le_rfl) hsum hs0 hH
  have hsq : (N m) ^ 2 ≤ H ^ 2 := (sq_le_sq₀ (hN m) hH).2 (hbound m le_rfl)
  have kJ := mul_le_mul (hbound 0 (Nat.zero_le m)) hsq (sq_nonneg (N m)) hH
  have h1 := mul_le_mul_of_nonneg_left fO
    (show 0 ≤ 2 * (n : ℝ) * (cHU m : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left kJ
    (show 0 ≤ 2 * (m + 4 : ℕ) * (n : ℝ) ^ (m + 6) by positivity)
  unfold a6G clR
  nlinarith only [h1, h2]
private theorem uVw (n m : ℕ) {N : ℕ → ℝ} {H : ℝ}
    (hN : ∀ j, 0 ≤ N j) (hH : 0 ≤ H) (hbound : ∀ j ≤ m, N j ≤ H) :
    a6G n (m + 1) N ≤ clR n (m + 1) *
      (H * (N (m + 1)) ^ 2 + H ^ 2 * N (m + 1)) := by
  have hsum : (∑ i ∈ Finset.range (m + 2), N i * N (m + 1 - i)) ≤
      (m + 2 : ℕ) * (H * N (m + 1) + H ^ 2) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (m + 2), (H * N (m + 1) + H ^ 2) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ m + 1 := by have := Finset.mem_range.mp hi; omega
        by_cases hi0 : i = 0
        · subst i
          simpa only [Nat.sub_zero] using
            (mul_le_mul_of_nonneg_right (hbound 0 (Nat.zero_le m)) (hN _)).trans
              (le_add_of_nonneg_right (sq_nonneg H))
        by_cases uVx : i = m + 1
        · subst i
          simp only [Nat.sub_self]
          have h := mul_le_mul_of_nonneg_left (hbound 0 (Nat.zero_le m)) (hN (m + 1))
          rw [mul_comm (N (m + 1)) H] at h
          exact h.trans (le_add_of_nonneg_right (sq_nonneg H))
        have hi'' : i ≤ m := by omega
        have hj : m + 1 - i ≤ m := by omega
        have h : N i * N (m + 1 - i) ≤ H ^ 2 := by
          simpa only [pow_two] using mul_le_mul (hbound i hi'') (hbound _ hj) (hN _) hH
        exact h.trans (le_add_of_nonneg_left (mul_nonneg hH (hN _)))
      _ = _ := by simp [nsmul_eq_mul, mul_add]
  have fO := mul_le_mul_of_nonneg_left hsum (hN (m + 1))
  have kJ := mul_le_mul_of_nonneg_right (hbound 0 (Nat.zero_le m))
    (sq_nonneg (N (m + 1)))
  have hP : 0 ≤ 2 * (n : ℝ) * (cHU (m + 1) : ℝ) := by positivity
  have hC : 0 ≤ 2 * (m + 1 + 4 : ℕ) * (n : ℝ) ^ (m + 1 + 6) := by positivity
  have h1 := mul_le_mul_of_nonneg_left fO hP
  have h2 := mul_le_mul_of_nonneg_left kJ hC
  have h3 := mul_nonneg hC (mul_nonneg (sq_nonneg H) (hN (m + 1)))
  unfold a6G clR
  nlinarith only [h1, h2, h3]
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def bIE (l : ℕ) (ρ : ℝ) (D : aO g)
    (j : ℕ) (x : M) : ℝ :=
  (ρ ^ (j - l)) ^ 2 * (D.aah j x) ^ 2
private theorem jza (D : aO g) (j : ℕ) :
    Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => (D.aah j y) ^ 2) := by
  apply contMDiff_tensorNorm_sq
  induction j with
  | zero => exact isSmoothCovariantTensor_riemannEvaluation D
  | succ j ih => exact aBA D ih
private theorem beZ (D : aO g) (c : ℝ)
    {f : M → ℝ} (hf : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    D.laplacian (fun y => c * f y) x = c * D.laplacian f x := by
  have hz : D.laplacian (fun _ : M => (0 : ℝ)) x = 0 := by
    simp [aO.laplacian, aO.k8,
      aO.axg, mvfderiv_const]
  have h := oKF D c (f := fun _ => 0) contMDiff_const hf x
  simpa only [add_zero, hz, mul_zero, caQ,
    mvfderiv_const, zero_apply, zero_mul, Finset.sum_const_zero] using h
private theorem oKG
    {T : ℝ} (F : bY n M (Icc 0 T)) {j l : ℕ} (hlj : l ≤ j)
    {ρ Θ : ℝ} (hρ : 0 ≤ ρ) (hρΘ : ρ ^ 2 ≤ Θ)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : M) :
    ρ ^ 2 * (derivWithin (fun s => bIE l ρ (F.connection s) j x)
      (Icc 0 T) t - (F.connection t).laplacian (bIE l ρ (F.connection t) j) x) ≤
      -2 * bIE l ρ (F.connection t) (j + 1) x +
        c0A l Θ * a6G n j
          (fun i => ρ ^ (i - l) * (F.connection t).aah i x) := by
  have h := uVr F j ht x
  have hdim : Module.finrank ℝ (Qc (𝓡 n) x) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  rw [hdim] at h
  have h' : derivWithin (fun s => ((F.connection s).aah j x) ^ 2)
      (Icc 0 T) t - (F.connection t).laplacian
        (fun y => ((F.connection t).aah j y) ^ 2) x ≤
      -2 * ((F.connection t).aah (j + 1) x) ^ 2 +
        a6G n j (fun i => (F.connection t).aah i x) := by
    unfold a6G
    linarith only [h]
  have hmul := mul_le_mul_of_nonneg_left h'
    (show 0 ≤ ρ ^ 2 * (ρ ^ (j - l)) ^ 2 by positivity)
  have hr := uVu n j l
    (fun i => (F.connection t).aah i x) hρ hρΘ
    (fun _ => Real.sqrt_nonneg _)
  have hs : j + 1 - l = (j - l) + 1 := by omega
  unfold bIE
  rw [derivWithin_const_mul_field,
    beZ (F.connection t) _ (jza (F.connection t) j),
    hs, pow_succ ρ (j - l)]
  nlinarith only [hmul, hr]
theorem uVy
    {T : ℝ} (F : bY n M (Icc 0 T)) {m l : ℕ} (hlm : l ≤ m)
    {ρ Θ H : ℝ} (hρ : 0 ≤ ρ) (hρΘ : ρ ^ 2 ≤ Θ) (hH : 0 ≤ H)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : M)
    (hbound : ∀ j ≤ m, ρ ^ (j - l) * (F.connection t).aah j x ≤ H) :
    let W := fun j s y => bIE l ρ (F.connection s) j y
    let Λ := c0A l Θ
    (ρ ^ 2 * (derivWithin (fun s => W m s x) (Icc 0 T) t -
      (F.connection t).laplacian (W m t) x) ≤
      -2 * W (m + 1) t x + Λ * clR n m * H ^ 3) ∧
    (ρ ^ 2 * (derivWithin (fun s => W (m + 1) s x) (Icc 0 T) t -
      (F.connection t).laplacian (W (m + 1) t) x) ≤
      -2 * W (m + 2) t x +
        (Λ * clR n (m + 1) * H + 1) * W (m + 1) t x +
        (Λ * clR n (m + 1) * H ^ 2) ^ 2 / 4) := by
  let N := fun j => ρ ^ (j - l) * (F.connection t).aah j x
  let Λ := c0A l Θ
  have hN (j : ℕ) : 0 ≤ N j := mul_nonneg (pow_nonneg hρ _) (Real.sqrt_nonneg _)
  have hΛ : 0 ≤ Λ := oKD l ((sq_nonneg ρ).trans hρΘ)
  have aeH := mul_le_mul_of_nonneg_left (uVv n m hN hH hbound) hΛ
  have htop := mul_le_mul_of_nonneg_left (uVw n m hN hH hbound) hΛ
  have uVz : Λ * a6G n (m + 1) N ≤
      (Λ * clR n (m + 1) * H + 1) * (N (m + 1)) ^ 2 +
        (Λ * clR n (m + 1) * H ^ 2) ^ 2 / 4 := by
    nlinarith only [htop,
      sq_nonneg (N (m + 1) - Λ * clR n (m + 1) * H ^ 2 / 2)]
  have h1 := oKG F hlm hρ hρΘ ht x
  have h2 := oKG F (Nat.le_succ_of_le hlm) hρ hρΘ ht x
  have hE (j : ℕ) : bIE l ρ (F.connection t) j x = (N j) ^ 2 := by
    simp only [bIE, N, mul_pow]
  constructor
  · dsimp only
    nlinarith only [h1, aeH]
  · dsimp only
    rw [hE (m + 1)]
    nlinarith only [h2, uVz]
private theorem uVA (a b : ℝ) {f h : M → ℝ}
    (hf : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hh : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) (x : M) :
    caQ g (fun y => a * f y) (fun y => b * h y) x =
      a * b * caQ g f h x := by
  unfold caQ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mvfderiv_fun_mul mdifferentiableAt_const ((hf x).mdifferentiableAt (by simp)),
    mvfderiv_fun_mul mdifferentiableAt_const ((hh x).mdifferentiableAt (by simp)),
    mvfderiv_const, mvfderiv_const]
  simp only [smul_zero, add_zero, smul_apply, smul_eq_mul]
  ring
private theorem uVB (D : aO g) {m l : ℕ}
    (hlm : l ≤ m) (ρ : ℝ) (x : M) :
    -2 * ρ ^ 2 * caQ g (bIE l ρ D m)
      (bIE l ρ D (m + 1)) x ≤
      (bIE l ρ D (m + 1) x) ^ 2 +
        16 * bIE l ρ D m x * bIE l ρ D (m + 2) x := by
  have h := uVC D m x
  have hmul := mul_le_mul_of_nonneg_left h
    (show 0 ≤ ρ ^ 2 * (ρ ^ (m - l)) ^ 2 * (ρ ^ (m + 1 - l)) ^ 2 by positivity)
  change -2 * ρ ^ 2 * caQ g
    (fun y => (ρ ^ (m - l)) ^ 2 * (D.aah m y) ^ 2)
    (fun y => (ρ ^ (m + 1 - l)) ^ 2 * (D.aah (m + 1) y) ^ 2) x ≤ _
  rw [uVA _ _ (jza D m) (jza D (m + 1)) x]
  have hs1 : m + 1 - l = m - l + 1 := by omega
  have hs2 : m + 2 - l = m - l + 2 := by omega
  simp only [bIE, hs1, hs2, pow_add, pow_one] at hmul ⊢
  nlinarith only [hmul]
private theorem uVD {B u v w β γ C₀ X : ℝ}
    (hB : 0 ≤ B) (hu : 0 ≤ u) (huB : u ≤ B) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hX : X ≤ (8 * B + 1 + u) * (-2 * w + β * v + γ) +
      v * (-2 * v + C₀) + v ^ 2 + 16 * u * w) :
    X ≤ -((8 * B + 1 + u) * v) ^ 2 / (2 * (9 * B + 1) ^ 2) +
      (C₀ + β * (9 * B + 1)) ^ 2 / 2 + γ * (9 * B + 1) := by
  have hA0 : 0 ≤ 8 * B + 1 + u := by linarith
  have hAD : 8 * B + 1 + u ≤ 9 * B + 1 := by linarith
  have hD : 0 < 9 * B + 1 := by linarith
  have hwc : (-2 * (8 * B + 1) + 14 * u) * w ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hw
  have hbv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAD hβ) hv
  have hga := mul_le_mul_of_nonneg_left hAD hγ
  have afR : X ≤ -v ^ 2 + (C₀ + β * (9 * B + 1)) * v + γ * (9 * B + 1) := by
    nlinarith only [hX, hwc, hbv, hga]
  have kF : X ≤ -v ^ 2 / 2 +
      (C₀ + β * (9 * B + 1)) ^ 2 / 2 + γ * (9 * B + 1) := by
    nlinarith only [afR, sq_nonneg (v - (C₀ + β * (9 * B + 1)))]
  have hsq : ((8 * B + 1 + u) * v) ^ 2 ≤ (9 * B + 1) ^ 2 * v ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hA0 hD.le).2 hAD) (sq_nonneg v)
  have hdiv : ((8 * B + 1 + u) * v) ^ 2 / (2 * (9 * B + 1) ^ 2) ≤ v ^ 2 / 2 := by
    apply (div_le_iff₀ (show 0 < 2 * (9 * B + 1) ^ 2 by positivity)).2
    nlinarith only [hsq]
  have hneg : -v ^ 2 / 2 ≤ -((8 * B + 1 + u) * v) ^ 2 / (2 * (9 * B + 1) ^ 2) := by
    simpa only [neg_div] using neg_le_neg hdiv
  exact kF.trans (add_le_add (add_le_add hneg le_rfl) le_rfl)
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem uVn
    {T : ℝ} (F : bY n M (Icc 0 T)) {m l : ℕ} (hlm : l ≤ m)
    {ρ Θ H : ℝ} (hρ : 0 ≤ ρ) (hρΘ : ρ ^ 2 ≤ Θ) (hH : 0 ≤ H)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : M)
    (hbound : ∀ j ≤ m, ρ ^ (j - l) * (F.connection t).aah j x ≤ H) :
    let W := fun j s y => bIE l ρ (F.connection s) j y
    let Q := fun s y => (8 * H ^ 2 + 1 + W m s y) * W (m + 1) s y
    let D := 9 * H ^ 2 + 1
    let Λ := c0A l Θ
    let C₀ := Λ * clR n m * H ^ 3
    let β := Λ * clR n (m + 1) * H + 1
    let γ := (Λ * clR n (m + 1) * H ^ 2) ^ 2 / 4
    ρ ^ 2 * (derivWithin (fun s => Q s x) (Icc 0 T) t -
      (F.connection t).laplacian (Q t) x) ≤
      -(Q t x) ^ 2 / (2 * D ^ 2) + (C₀ + β * D) ^ 2 / 2 + γ * D := by
  let W := fun j s y => bIE l ρ (F.connection s) j y
  let A := 8 * H ^ 2 + 1
  let Q := fun s y => (A + W m s y) * W (m + 1) s y
  let Λ := c0A l Θ
  let C₀ := Λ * clR n m * H ^ 3
  let β := Λ * clR n (m + 1) * H + 1
  let γ := (Λ * clR n (m + 1) * H ^ 2) ^ 2 / 4
  have hΛ : 0 ≤ Λ := oKD l ((sq_nonneg ρ).trans hρΘ)
  have oD (j : ℕ) : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (W j t) :=
    contMDiff_const.mul (jza (F.connection t) j)
  have htime (j : ℕ) : DifferentiableWithinAt ℝ (fun s => W j s x) (Icc 0 T) t := by
    have sO : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun s : ℝ => (s, x)) := contMDiff_id.prodMk contMDiff_const
    have hE : ContDiffOn ℝ ∞
        (fun s => ((F.connection s).aah j x) ^ 2) (Icc 0 T) :=
      (contMDiffOn_flow_curvatureDerivativeEnergy F j).comp
        sO.contMDiffOn (fun s hs => ⟨hs, mem_univ x⟩) |>.contDiffOn
    exact (hE.differentiableOn (by simp) t ⟨ht.1.le, ht.2⟩).const_mul ((ρ ^ (j - l)) ^ 2)
  have hdt : derivWithin (fun s => Q s x) (Icc 0 T) t =
      derivWithin (fun s => W m s x) (Icc 0 T) t * W (m + 1) t x +
        (A + W m t x) * derivWithin (fun s => W (m + 1) s x) (Icc 0 T) t := by
    change derivWithin (fun s => (A + W m s x) * W (m + 1) s x) (Icc 0 T) t = _
    rw [derivWithin_fun_mul ((htime m).const_add A) (htime (m + 1)),
      derivWithin_const_add_fun]
  have ab7 : (F.connection t).laplacian (Q t) x =
      (A + W m t x) * (F.connection t).laplacian (W (m + 1) t) x +
        W (m + 1) t x * (F.connection t).laplacian (W m t) x +
          2 * caQ (F.metric t) (W m t) (W (m + 1) t) x :=
    oKF (F.connection t) A (oD m) (oD (m + 1)) x
  have hprod : ρ ^ 2 * (derivWithin (fun s => Q s x) (Icc 0 T) t -
      (F.connection t).laplacian (Q t) x) =
      (A + W m t x) * (ρ ^ 2 * (derivWithin (fun s => W (m + 1) s x) (Icc 0 T) t -
        (F.connection t).laplacian (W (m + 1) t) x)) +
      W (m + 1) t x * (ρ ^ 2 * (derivWithin (fun s => W m s x) (Icc 0 T) t -
        (F.connection t).laplacian (W m t) x)) -
      2 * ρ ^ 2 * caQ (F.metric t) (W m t) (W (m + 1) t) x := by
    rw [hdt, ab7]
    ring
  have hW (j : ℕ) : 0 ≤ W j t x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hWm : W m t x ≤ H ^ 2 := by
    change (ρ ^ (m - l)) ^ 2 * ((F.connection t).aah m x) ^ 2 ≤ H ^ 2
    rw [← mul_pow]
    exact (sq_le_sq₀
      (mul_nonneg (pow_nonneg hρ _) (Real.sqrt_nonneg _)) hH).2 (hbound m le_rfl)
  have hA : 0 ≤ A + W m t x := by
    dsimp only [A]
    have := hW m
    positivity
  have hβ : 0 ≤ β := by
    have hc := uVs n (m + 1)
    dsimp only [β]
    positivity
  have hγ : 0 ≤ γ := by dsimp only [γ]; positivity
  obtain ⟨aeH, hnext⟩ := uVy F hlm hρ hρΘ hH ht x hbound
  have feP := mul_le_mul_of_nonneg_left hnext hA
  have ffO := mul_le_mul_of_nonneg_left aeH (hW (m + 1))
  have mD := uVB (F.connection t) hlm ρ x
  have hineq : ρ ^ 2 * (derivWithin (fun s => Q s x) (Icc 0 T) t -
      (F.connection t).laplacian (Q t) x) ≤
      (A + W m t x) * (-2 * W (m + 2) t x + β * W (m + 1) t x + γ) +
        W (m + 1) t x * (-2 * W (m + 1) t x + C₀) +
        (W (m + 1) t x) ^ 2 + 16 * W m t x * W (m + 2) t x := by
    rw [hprod]
    dsimp only [W, C₀, β, γ] at feP ffO ⊢
    nlinarith only [feP, ffO, mD]
  exact uVD (sq_nonneg H) (hW m) hWm (hW (m + 1))
    (hW (m + 2)) hβ hγ hineq
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    {q : aGf}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
theorem oNc
    (X : boD D W P K C H B A q ag7 ari)
    (oT : b5R.{u} q) (s : Set.Icc (0 : ℝ) T) : 0 ≤ X.width s := by
  rw [X.jzP]
  exact (oT.esq (X.slice s).metric (P.component s).compact
    (P.component s).connected (P.component s).basepoint
    (X.slice s).aRI (X.slice s).alpha).nonnegative
theorem u3e
    (X : boD D W P K C H B A q ag7 ari)
    (oT : b5R.{u} q)
    (ae3 : ∀ s : Set.Icc (0 : ℝ) T,
      s.1 ∈ (↑P.lG : Set ℝ) →
      ∀ eta : ℝ, 0 < eta → ∃ delta : ℝ, 0 < delta ∧
        ∀ t : Set.Icc (0 : ℝ) T, s.1 - delta < t.1 → t.1 < s.1 →
          X.width s ≤ (1 + eta) ^ 2 * X.width t) : cAt X where
  gwX := oNc X oT
  icH := u2t X
  u0P := u2l X
  oMm := fun s hs => u3a X.width s
    (oNc X oT s) (ae3 s hs)
  u0Q := fun s _hs => u2k X s
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology unitInterval
universe u
namespace PoincareMT
noncomputable def gw7
    {M : Type u} [Qb M] [Qd lQ M]
    [Qe (𝓡 3) ∞ M] {x y : M} (p : Path x y) :
    fNb p where
  loop := p.map LoopSpace.jig
  pointwise := fun _ _ => rfl
theorem u2z
    (B : aGH.{u})
    {M N : Type u} [Qb M] [Qb N]
    (e : M ≃ₜ N) (x : M) (y : N) (p : Path (e x) y)
    (h : Subsingleton (HomotopyGroup.Pi 2 M x)) :
    Subsingleton (HomotopyGroup.Pi 2 N y) := by
  have hf := (Poincare.Topology.fgc 1 e x).2
  have hp := (jz2 (B.transport 2) p).2
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := hp a
  obtain ⟨b', rfl⟩ := hp b
  obtain ⟨a'', rfl⟩ := hf a'
  obtain ⟨b'', rfl⟩ := hf b'
  rw [h.elim a'' b'']
theorem u2A
    (S : aPQ.{u})
    (B : aGH.{u})
    {M N : Type u}
    [Qb M] [Qd lQ M]
    [Qe (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    [Qb N] [Qd lQ N]
    [Qe (𝓡 3) ∞ N]
    [T2Space N] [SecondCountableTopology N]
    (dQY : Qj (Set.univ : Set M))
    (esD : IsConnected (Set.univ : Set M))
    (dBq : Qj (Set.univ : Set N))
    (d7J : IsConnected (Set.univ : Set N))
    (x : M) (y : N)
    (e : Qx (𝓡 3) (𝓡 3) M N ∞)
    (p : Path (e x) y) (lp : fNb p)
    (dBr : Subsingleton (HomotopyGroup.Pi 2 M x))
    (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x))
    (aal : (S.core dQY esD x dBr).boE alpha ≠ 1) :
    ∃ dnh : Subsingleton (HomotopyGroup.Pi 2 N y),
      ∃ beta : HomotopyGroup.Pi 2 (yW (M := N)) (aky y),
        (S.core dBq d7J y dnh).boE beta ≠ 1 ∧
        bIH B x y (e.toHomeomorph : C(M, N)) alpha beta := by
  let f : C(M, N) := e.toHomeomorph
  obtain ⟨L⟩ := S.postcomposition f e.contMDiff
  let dnh := u2z B e.toHomeomorph x y p dBr
  let beta := bfF.map (B.transport 2) lp.loop
    (aBg (n := 2) L.map (L.caT (rfl : f x = f x)) alpha)
  refine ⟨dnh, beta, ?_, L, p, lp, rfl⟩
  apply u1U S B dQY esD dBq d7J
    x y dBr dnh f e.contMDiff L p lp alpha beta aal
  · exact Poincare.Topology.fgc 2
      e.toHomeomorph x
  · rfl
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Generalized.asS
theorem u5M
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
        (B : byh G T x r K C),
        Qj (closure ((G.slices T).abN.ball x r)) →
        ∀ (E : acB G T x.val) (epsilon : ℝ),
          0 < epsilon → epsilon ≤ oB →
          ∀ (a : ℝ), 0 < a → ∀ Z : G.Horizontal x.val,
          (Z, a) ∈ E.domain → ∀ S : ℝ, 0 ≤ S → S ≤ a →
          S ≤ Real.sqrt epsilon * r →
          Real.sqrt (G.e9.q8.inner x.val Z Z) ≤
            1 / (8 * Real.sqrt epsilon) →
          ∃ L : ℝ → (G.oZ.interval K).Point × C,
            Qk 𝓘(ℝ) (gI n) ∞ L (Set.Icc 0 S) ∧
            ∀ s ∈ Set.Icc 0 S,
              B.embedding.tol9 (L s) = E.gamma Z s ∧
              (G.slices T).abN.edist x (B.aSP (L s).2) ≤
                ENNReal.ofReal (5 * r / 12) ∧
              B.aSP (L s).2 ∈ (G.slices T).abN.ball x (r / 2) := by
  obtain ⟨oB, aQs, dQ9, abP⟩ :=
    u6R jo n j5 acC
  refine ⟨oB, aQs, dQ9, ?_⟩
  intro X _ time I G T x r K C _ _ _ _ _ B hcompact E epsilon hepsilon bIr
    a ha Z hZa S hS hSa hSr hZ
  obtain ⟨D⟩ := ((j5.a1E X time I G.e9 G.slices G.oZ
    G.jN).2 G.wC).idw
  let R := E.adZ Z a hZa ha
  let E₁ := E.c0O Z a hZa ha
  obtain ⟨hzero, aev⟩ := E.eO0 Z a hZa ha
  have aeF (z : G.Point) (h : R.curve 0 = z) :
      G.e9.q8.inner (R.curve 0)
          (R.zP 0) (R.zP 0) =
        G.e9.q8.inner z (h ▸ R.zP 0)
          (h ▸ R.zP 0) := by
    cases h
    rfl
  have hpair := aeF x.val hzero
  rw [aev] at hpair
  have aT8 : G.e9.q8.inner x.val ((2 : ℝ) • Z) ((2 : ℝ) • Z) =
      4 * G.e9.q8.inner x.val Z Z := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have z5 : Real.sqrt (G.e9.q8.inner (R.curve 0)
      (R.zP 0) (R.zP 0)) ≤
      1 / (4 * Real.sqrt epsilon) := by
    rw [hpair, aT8, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show Real.sqrt 4 = (2 : ℝ) by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
    calc
      _ ≤ 2 * (1 / (8 * Real.sqrt epsilon)) :=
        mul_le_mul_of_nonneg_left hZ (by norm_num)
      _ = 1 / (4 * Real.sqrt epsilon) := by
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hepsilon)]
        norm_num
  have cRm : S ≤ Real.sqrt (a ^ 2) := by rwa [Real.sqrt_sq ha.le]
  have hsub : Icc 0 S ⊆ nU 0 (a ^ 2) := by
    intro s hs
    exact ⟨by simpa only [Real.sqrt_zero] using hs.1, hs.2.trans cRm⟩
  have aCz (s : ℝ) (hs : s ∈ Ioo 0 S) :
      aCy G R E₁ s (R.zP s) = 0 :=
    E.da5 Z a hZa ha s (hsub ⟨hs.1.le, hs.2.le⟩) (R.zP s)
  obtain ⟨L, hLs, hL⟩ := abP X time I G T x r K C B hcompact D (a ^ 2) (E.gamma Z a)
    (E.path Z a hZa ha) R E₁ epsilon hepsilon bIr S hS cRm hSr z5 aCz
  refine ⟨L, hLs, ?_⟩
  intro s hs
  refine ⟨(hL s hs).1.trans ?_, (hL s hs).2⟩
  calc
    R.curve s = (E.path Z a hZa ha).curve (s ^ 2) := R.agrees s (hsub hs)
    _ = E.gamma Z (Real.sqrt (s ^ 2)) :=
      E.cH8 Z a hZa ha (s ^ 2)
        ⟨sq_nonneg s, pow_le_pow_left₀ hs.1 (hs.2.trans hSa) 2⟩
    _ = E.gamma Z s := by rw [Real.sqrt_sq hs.1]
end PoincareMT.Generalized.asS
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
theorem wrm
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [Qh M]
    (g : RiemannianMetric n M) (hc : mC g) (p : M)
    (mK : ∀ a b : ℝ, 0 < a → 0 < b → ∀ α β : ℝ → M,
      α 0 = p → β 0 = p →
      (∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a,
        g.edist (α s) (α t) = ENNReal.ofReal |s - t|) →
      (∀ s ∈ Icc (0 : ℝ) b, ∀ t ∈ Icc (0 : ℝ) b,
        g.edist (β s) (β t) = ENNReal.ofReal |s - t|) →
      ∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) b,
        s ^ 2 + t ^ 2 - 2 * s * t *
          ((a ^ 2 + b ^ 2 - (g.edist (α a) (β b)).toReal ^ 2) / (2 * a * b)) ≤
            (g.edist (α s) (β t)).toReal ^ 2)
    (m : ℕ) (x : Fin (m + 1) → ℕ → M) (scale : ℕ → ℝ)
    (jg : ∀ i, 0 < scale i) (eSN : Tendsto scale atTop (𝓝 0))
    (radius : Fin (m + 1) → ℝ) (aao : ∀ j, 0 < radius j)
    (hrad : ∀ j, Tendsto (fun i => scale i * (g.edist p (x j i)).toReal)
      atTop (𝓝 (radius j)))
    (D : Fin m → ℝ)
    (hD : ∀ j, Tendsto (fun i => scale i * (g.edist (x j.succ i) (x 0 i)).toReal)
      atTop (𝓝 (D j))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ ray : ℝ → M, ray 0 = p ∧
      (∀ s, 0 ≤ s → ∀ t, 0 ≤ t →
        g.edist (ray s) (ray t) = ENNReal.ofReal |s - t|) ∧
      Tendsto (fun i => scale (σ i) * (g.edist (x 0 (σ i))
        (ray ((g.edist p (x 0 (σ i))).toReal))).toReal) atTop (𝓝 0) ∧
      ∀ j : Fin m, ∀ c : ℝ, 0 < c →
        Tendsto (fun i => (scale (σ i) * (g.edist (x j.succ (σ i))
          (ray (c * (g.edist p (x 0 (σ i))).toReal))).toReal) ^ 2)
          atTop (𝓝 (c ^ 2 * radius 0 ^ 2 + radius j.succ ^ 2 -
            c * (radius 0 ^ 2 + radius j.succ ^ 2 - D j ^ 2))) := by
  have hinv : Tendsto (fun i => (scale i)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨eSN, Eventually.of_forall jg⟩)
  have alQ (j : Fin (m + 1)) :
      Tendsto (fun i => (g.edist p (x j i)).toReal) atTop atTop := by
    have hh := (hrad j).pos_mul_atTop (aao j) hinv
    apply hh.congr
    intro i
    field_simp [(jg i).ne']
  have io4 : ∀ a : ℝ, 0 < a → ∀ α β : ℝ → M,
      α 0 = p → β 0 = p →
      (∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a,
        g.edist (α s) (α t) = ENNReal.ofReal |s - t|) →
      (∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a,
        g.edist (β s) (β t) = ENNReal.ofReal |s - t|) →
      ∀ s ∈ Icc (0 : ℝ) a,
        (s / a) ^ 2 * (g.edist (α a) (β a)).toReal ^ 2 ≤
          (g.edist (α s) (β s)).toReal ^ 2 := by
    intro a ha α β hα0 hβ0 hα hβ s hs
    have hh := mK a a ha ha α β hα0 hβ0 hα hβ s hs s hs
    convert hh using 1
    field_simp [ha.ne']
    ring
  obtain ⟨rays, aUI, dTz, σ, hσ, h3B⟩ :=
    g.wrd hc p io4
      (m + 1) x alQ
  have zL (j : Fin (m + 1)) :
      Tendsto (fun i => scale (σ i) * (g.edist (x j (σ i))
        (rays j ((g.edist p (x j (σ i))).toReal))).toReal) atTop (𝓝 0) := by
    have hh := (h3B j).mul ((hrad j).comp hσ.tendsto_atTop)
    simp only [zero_mul] at hh
    apply hh.congr'
    filter_upwards [((alQ j).comp hσ.tendsto_atTop).eventually_gt_atTop 0] with i hi
    dsimp only [Function.comp_apply] at hi ⊢
    field_simp [hi.ne']
  refine ⟨σ, hσ, rays 0, aUI 0, dTz 0, zL 0, ?_⟩
  let := g.toMetricSpace
  have pji (j : Fin (m + 1)) : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t →
      dist (rays j s) (rays j t) = |s - t| := by
    intro s hs t ht
    change (g.edist (rays j s) (rays j t)).toReal = _
    rw [dTz j s hs t ht, ENNReal.toReal_ofReal (abs_nonneg _)]
  intro j c hc'
  apply Poincare.air.alU.wrb
    (rays j.succ) (rays 0) ((aUI j.succ).trans (aUI 0).symm)
    (pji j.succ) (pji 0) _
    (fun i => scale (σ i)) (fun i => (g.edist p (x j.succ (σ i))).toReal)
    (fun i => (g.edist p (x 0 (σ i))).toReal) (fun i => jg (σ i))
    (eSN.comp hσ.tendsto_atTop) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) (fun i => x j.succ (σ i)) (fun i => x 0 (σ i))
    (aao j.succ) (aao 0) ((hrad j.succ).comp hσ.tendsto_atTop)
    ((hrad 0).comp hσ.tendsto_atTop) (zL j.succ) (zL 0)
    ((hD j).comp hσ.tendsto_atTop) c hc'
  intro a b ha hb s hs t ht
  exact mK a b ha hb (rays j.succ) (rays 0) (aUI j.succ) (aUI 0)
    (fun u hu v hv => dTz j.succ u hu.1 v hv.1)
    (fun u hu v hv => dTz 0 u hu.1 v hv.1) s hs t ht
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bY
open RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qe (𝓡 (n + 1)) ∞ M] {J : Set ℝ}
  (F : bY (n + 1) M J)
  {f : M → ℝ} (hf : Qi (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  {t₀ : ℝ} (ht₀ : t₀ ∈ J)
  (hu : ∀ t ∈ J, RiemannianMetric.aJ6 (F.connection t) f)
  (hz : ∀ t ∈ J, RiemannianMetric.aIC (F.connection t) f)
def dSr :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => RiemannianMetric.awM (hu t₀ ht₀) x) n 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => RiemannianMetric.awM (hu t₀ ht₀) x) n 0
    bY n (aty f) J := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) =>
    RiemannianMetric.awM (hu t₀ ht₀) x
  letI := ahu hf (⊤ : Opens M) hreg n 0
  letI := alx hf (⊤ : Opens M) hreg n 0
  let g := fun t => RiemannianMetric.arI hf (⊤ : Opens M) hreg 0 (F.metric t)
  refine
    { metric := g
      connection := fun t => (g t).abj
      interval := F.interval
      nontrivial := F.nontrivial
      smooth := F.smooth.arI hf (⊤ : Opens M) hreg 0
      equation := ?_ }
  intro t ht y u v
  have m5 := (RiemannianMetric.eI1 hf (hu t ht) (hz t ht) y).2.2.1 u v
  rw [m5]
  exact F.wxO hf (⊤ : Opens M) hreg 0 t ht y u v
theorem ij8 [T3Space M] [ConnectedSpace M]
    (hc : ∀ t ∈ J, mC (F.metric t))
    (hop : ∀ t ∈ J, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hbound : ∀ t ∈ J, ∀ x, (F.connection t).iQ x ≤ K) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM (hu t₀ ht₀) x) n 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM (hu t₀ ht₀) x) n 0
    let H := F.dSr hf ht₀ hu hz
    Nonempty (aty f) ∧ ConnectedSpace (aty f) ∧
      (∀ t ∈ J, mC (H.metric t)) ∧
      (∀ t ∈ J, ∀ y, (H.connection t).aaO y) ∧
      (∀ t ∈ J, ∀ y, (H.connection t).iQ y ≤ K) ∧
      (∀ t ∈ J, ∀ p, 0 < (F.connection t).aF p →
        ∃ y, 0 < (H.connection t).aF y) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM (hu t₀ ht₀) x
  let := ahu hf (⊤ : Opens M) hreg n 0
  let := alx hf (⊤ : Opens M) hreg n 0
  have hs (t : ℝ) (ht : t ∈ J) :=
    dNc (hc t ht) hf (hu t ht) (hz t ht)
  refine ⟨(hs t₀ ht₀).1, (hs t₀ ht₀).2.1, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact (hs t ht).2.2.1
  · intro t ht y
    exact (eI1 hf (hu t ht) (hz t ht) y).2.2.2.2.2
      (hop t ht _)
  · intro t ht y
    exact (eI1 hf (hu t ht) (hz t ht) y).2.2.2.2.1 ▸
      hbound t ht (aFs f y)
  · intro t ht p hp
    obtain ⟨_, _, _, Φ, e, _, _, _, _, _, hscalar, _⟩ := hs t ht
    exact ⟨(e.symm p).1, (hscalar p).symm ▸ hp⟩
end PoincareMT.bY
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000
open scoped Manifold ContDiff Bundle BigOperators
noncomputable section
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u}
  [Qb M] [T2Space M] [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [CompactSpace M]
structure o8H (g₀ : RiemannianMetric n M) where
  T : ℝ
  hT : 0 < T
  metric : ℝ → RiemannianMetric n M
  initial : metric 0 = g₀
  smooth : RiemannianMetric.ahF metric (Set.Ico 0 T)
  equation : ∀ (t : ℝ), t ∈ Set.Ico 0 T → ∀ (x : M)
    (u v : Qc (𝓡 n) x),
    Qp (fun s => (metric s).inner x u v)
      (cuq.db6 g₀ (metric t) x u v)
      (Set.Ico 0 T) t
namespace c88
open MeasureTheory aw8 dCZ
open anS gBX
def o8T (background : boS (n := n))
    (p : db9 n) : Matrix (Fin n) (Fin n) ℝ :=
  bPN p.1⁻¹ background.second + do1 background p
theorem vYS (background : boS (n := n))
    (dp : db9 n) (DQ : cBk n)
    (hp : (background.value + dp.1).PosDef)
    (hQm : ∀ a b i j, (background.second + DQ) a b i j =
      (background.second + DQ) a b j i)
    (hQd : ∀ a b i j, (background.second + DQ) a b i j =
      (background.second + DQ) b a i j) :
    ilJ background dp DQ =
      bPN ((background.value + dp.1)⁻¹ - background.value⁻¹) DQ +
        o8T background (cgV background + dp) := by
  rw [v3c, v3d _ _ _ hp hQm hQd]
  simp only [o8T, lBM,
    o8U, cgV, Prod.fst_add]
  abel
variable [Qf M] [Qg M] (μ : Measure M) [IsFiniteMeasure μ]
section v3e
open scoped Matrix.Norms.Elementwise
end v3e
section v3f
open Set Filter Metric
open scoped _root_.Topology Matrix.Norms.Elementwise
theorem v1a
    (z : aSg (n := n) × aSg (n := n))
    (hB : z.1.1.det ≠ 0) (hg : z.2.1.det ≠ 0) :
    Qn ℝ ∞
      (fun q : aSg (n := n) × aSg (n := n) =>
        d9R (bXq q.1) q.2) z := by
  let J : Bool → aSg (n := n) × aSg (n := n) → boS (n := n) :=
    fun b q => bXq (if b then q.1 else q.2)
  have hvalue (b : Bool) : Qn ℝ ∞
      (fun q => fun i j => (J b q).value i j) z := by
    cases b
    · change ContDiffAt ℝ ∞
        (fun q : aSg (n := n) × aSg (n := n) => fun i j => q.2.1 i j) z
      fun_prop
    · change ContDiffAt ℝ ∞
        (fun q : aSg (n := n) × aSg (n := n) => fun i j => q.1.1 i j) z
      fun_prop
  have fO (b : Bool) (a i j : Fin n) : Qn ℝ ∞
      (fun q => (J b q).first a i j) z := by
    cases b
    · change ContDiffAt ℝ ∞
        (fun q : aSg (n := n) × aSg (n := n) => q.2.2.1 a i j) z
      fun_prop
    · change ContDiffAt ℝ ∞
        (fun q : aSg (n := n) × aSg (n := n) => q.1.2.1 a i j) z
      fun_prop
  have kJ (b : Bool) (a c i j : Fin n) : Qn ℝ ∞
      (fun q => (J b q).second a c i j) z := by
    cases b
    · change ContDiffAt ℝ ∞
        (fun q : aSg (n := n) × aSg (n := n) => q.2.2.2 a c i j) z
      fun_prop
    · change ContDiffAt ℝ ∞
        (fun q : aSg (n := n) × aSg (n := n) => q.1.2.2 a c i j) z
      fun_prop
  have hdet (b : Bool) : (J b z).value.det ≠ 0 := by
    cases b
    · exact hg
    · exact hB
  have yQ (b : Bool) : Qn ℝ ∞
      (fun q => c1J (fun i j => (J b q).value i j)) z :=
    (fRs _ (hdet b)).comp
      (f := fun q => fun i j => (J b q).value i j) (g := c1J)
      z (hvalue b)
  have hv (b : Bool) (i j : Fin n) : Qn ℝ ∞
      (fun q => (J b q).value i j) z :=
    contDiffAt_pi.mp (contDiffAt_pi.mp (hvalue b) i) j
  have hi (b : Bool) (i j : Fin n) : Qn ℝ ∞
      (fun q => (J b q).value⁻¹ i j) z :=
    contDiffAt_pi.mp (contDiffAt_pi.mp (yQ b) i) j
  have aeS (b : Bool) (k i j : Fin n) : Qn ℝ ∞
      (fun q => bI8 (J b q) k i j) z := by
    unfold bI8
    apply contDiffAt_const.mul
    exact ContDiffAt.sum (fun l _ => (hi b k l).mul
      (((fO b i l j).add (fO b j l i)).sub (fO b l i j)))
  have jJt (b : Bool) (a k l : Fin n) : Qn ℝ ∞
      (fun q => doY (J b q) a k l) z := by
    unfold doY
    apply ContDiffAt.neg
    exact ContDiffAt.sum (fun u _ => ContDiffAt.sum (fun v _ =>
      ((hi b k u).mul (fO b a u v)).mul (hi b v l)))
  have jJu (b : Bool) (a k i j : Fin n) : Qn ℝ ∞
      (fun q => cBl (J b q) a k i j) z := by
    unfold cBl
    apply contDiffAt_const.mul
    exact ContDiffAt.sum (fun l _ =>
      ((jJt b a k l).mul
        (((fO b i l j).add (fO b j l i)).sub (fO b l i j))).add
      ((hi b k l).mul
        (((kJ b a i l j).add (kJ b a j l i)).sub (kJ b a l i j))))
  have acn (i j k l : Fin n) : Qn ℝ ∞
      (fun q => euS (J false q) i j k l) z := by
    unfold euS
    exact ((jJu false i l j k).sub (jJu false j l i k)).add
      (ContDiffAt.sum (fun m _ =>
        ((aeS false m j k).mul (aeS false l i m)).sub
          ((aeS false m i k).mul (aeS false l j m))))
  have asQ (i j : Fin n) : Qn ℝ ∞
      (fun q => doZ (J false q) i j) z :=
    ContDiffAt.sum (fun k _ => acn k i j k)
  have aaL (k : Fin n) : Qn ℝ ∞
      (fun q => cSg (J true q) (J false q) k) z := by
    unfold cSg
    exact ContDiffAt.sum (fun a _ => ContDiffAt.sum (fun b _ =>
      (hi false a b).mul ((aeS false k a b).sub (aeS true k a b))))
  have o8V (a k : Fin n) : Qn ℝ ∞
      (fun q => dcc (J true q) (J false q) a k) z := by
    unfold dcc
    exact ContDiffAt.sum (fun u _ => ContDiffAt.sum (fun v _ =>
      ((jJt false a u v).mul
        ((aeS false k u v).sub (aeS true k u v))).add
      ((hi false u v).mul
        ((jJu false a k u v).sub (jJu true a k u v)))))
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  change ContDiffAt ℝ ∞ (fun q => -2 * doZ (J false q) i j +
    ∑ k, (cSg (J true q) (J false q) k * (J false q).first k i j +
      (J false q).value k j * dcc (J true q) (J false q) i k +
        (J false q).value i k * dcc (J true q) (J false q) j k)) z
  exact (contDiffAt_const.mul (asQ i j)).add (ContDiffAt.sum (fun k _ =>
    (((aaL k).mul (fO false k i j)).add ((hv false k j).mul (o8V i k))).add
      ((hv false i k).mul (o8V j k))))
theorem do3
    {V W : Type u} [Qq V] [Qw ℝ V]
    [FiniteDimensional ℝ V] [Qq W] [Qw ℝ W]
    {S U : Set V} (hS : Qj S) (hU : IsOpen U) (hSU : S ⊆ U)
    (f : V → W) (hf : ∀ x ∈ U, Qn ℝ ∞ f x) :
    ∃ bfU : C(V, W), Qm ℝ ∞ bfU ∧
      ∃ O : Set V, IsOpen O ∧ S ⊆ O ∧ EqOn bfU f O := by
  have hd : Disjoint Uᶜ S := disjoint_left.mpr (fun x hx hxS => hx (hSU hxS))
  obtain ⟨eta, hzero, hone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, V)
      hU.isClosed_compl hS.isClosed hd (n := (⊤ : ℕ∞))
  have jh : Qm ℝ ∞ (eta : V → ℝ) := eta.contMDiff.contDiff
  have hsmooth : Qm ℝ ∞ (fun x => eta x • f x) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact jh.contDiffAt.smul (hf x hx)
    · apply (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq
      filter_upwards [hzero.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp only [hy, zero_smul]
  obtain ⟨O, hO, hSO, d5E⟩ := mem_nhdsSet_iff_exists.mp hone
  refine ⟨⟨fun x => eta x • f x, hsmooth.continuous⟩, hsmooth, O, hO, hSO, ?_⟩
  intro x hx
  change eta x • f x = f x
  rw [d5E hx, one_smul]
theorem o8W
    {V W : Type u} [Qq V] [Qw ℝ V]
    [FiniteDimensional ℝ V] [Qq W] [Qw ℝ W]
    {K : Type*} [Qb K] [CompactSpace K]
    {U : Set V} (hU : IsOpen U) (f : V → W)
    (hf : ∀ x ∈ U, Qn ℝ ∞ f x)
    (u : C(K, V)) (hu : ∀ x, u x ∈ U) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∃ dQ : C(K, V) → C(K, W),
      Qm ℝ ∞ dQ ∧
      ∀ v : C(K, V), ‖v - u‖ < epsilon → ∀ x, dQ v x = f (v x) := by
  have hS : Qj (range u) := isCompact_range u.continuous
  obtain ⟨bfU, euX, O, hO, hSO, hEq⟩ :=
    do3 hS hU
      (by rintro _ ⟨x, rfl⟩; exact hu x) f hf
  obtain ⟨epsilon, hepsilon, hthick⟩ := hS.exists_thickening_subset_open hO hSO
  refine ⟨epsilon, hepsilon, fun v => bfU.comp v,
    dO1.gCb K bfU euX, ?_⟩
  intro v hv x
  apply hEq
  apply hthick
  apply mem_thickening_iff.mpr
  refine ⟨u x, mem_range_self x, ?_⟩
  simpa only [dist_eq_norm, ContinuousMap.sub_apply] using
    ((v - u).norm_coe_le_norm x).trans_lt hv
end v3f
section v3g
open Set Filter Metric amv gry
open scoped _root_.Topology Matrix.Norms.Elementwise
variable {iota : Type*} [Countable iota] {T : ℝ}
def c89 (hT : 0 ≤ T) (lambda : iota → NNReal) :
    aiB iota T →L[ℝ] bLr iota T :=
  ((aea lambda).compLeftContinuous ℝ (Icc (0 : ℝ) T)).comp
      (jIa hT lambda) +
    ((imd lambda).compLeftContinuous ℝ (Icc (0 : ℝ) T)).comp
      (o8X hT lambda)
@[simp] theorem ae4l (hT : 0 ≤ T) (lambda : iota → NNReal)
    (F : aiB iota T) :
    c89 hT lambda F = bSt hT lambda F := rfl
def v3h : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
    cBk n →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (LinearMap.mk₂ ℝ (bPN (n := n))
    (by intro A B Q; ext i j
        simp only [bPN, Matrix.add_apply, add_mul, Finset.sum_add_distrib])
    (by intro c A Q; ext i j
        simp only [bPN, Matrix.smul_apply, smul_eq_mul,
          Finset.mul_sum, mul_assoc])
    lBM
    (by intro c A Q; ext i j
        simp only [bPN, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _; ring)).mkContinuous₂
    ((n : ℝ) ^ 2) v3i
end v3g
end c88
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Manifold
open scoped ContDiff Bundle
noncomputable section
namespace PoincareMT.o5Y
open cuq
variable {n : ℕ} {M : Type*}
  [Qb M] [T2Space M] [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [CompactSpace M]
def vVc {g0 : RiemannianMetric n M} {T₀ : ℝ} (hT₀ : 0 < T₀)
    (g : ℝ → RiemannianMetric n M)
    (hg : RiemannianMetric.ahF g (Ico 0 T₀))
    (hg0 : g 0 = g0)
    (aXY : ∀ t ∈ Ico 0 T₀, ∀ (x : M) (u v : Qc (𝓡 n) x),
      Qp (fun s => (g s).inner x u v)
        (db6 g0 (g t) x u v) (Ico 0 T₀) t) :
    gBu g0 := Classical.choice <| by
  obtain ⟨T, hT, hbound, dQ, bi2, aaV, hgen⟩ :=
    o4I.vRW
      (fun t => connection (g t)) (connection g0) hT₀
      (vVd g0 hg)
  have g50 : T ≤ T₀ := by linarith
  have hsubset : Ico 0 T ⊆ Ico 0 T₀ :=
    fun _ ht => ⟨ht.1, lt_of_lt_of_le ht.2 g50⟩
  have vVe : RiemannianMetric.ahF g (Ico 0 T) :=
    hg.mono (prod_mono hsubset subset_rfl)
  have arT : ∀ t ∈ Ico 0 T, ∀ (x : M) (u v : Qc (𝓡 n) x),
      Qp (fun s => (g s).inner x u v)
        (db6 g0 (g t) x u v) (Ico 0 T) t :=
    fun t ht x u v => (aXY t (hsubset ht) x u v).mono hsubset
  exact ⟨gBu.vVf hT g dQ vVe aaV hg0 bi2
    arT hgen⟩
theorem ij9 {g0 : RiemannianMetric n M} {T₀ : ℝ}
    (hT₀ : 0 < T₀) (g : ℝ → RiemannianMetric n M)
    (hg : RiemannianMetric.ahF g (Ico 0 T₀))
    (hg0 : g 0 = g0)
    (aXY : ∀ t ∈ Ico 0 T₀, ∀ (x : M) (u v : Qc (𝓡 n) x),
      Qp (fun s => (g s).inner x u v)
        (db6 g0 (g t) x u v) (Ico 0 T₀) t) :
    ∃ T : ℝ, 0 < T ∧ ∃ g : ℝ → RiemannianMetric n M,
      g 0 = g0 ∧ RiemannianMetric.ahF g (Ico 0 T) ∧
      ∀ t ∈ Ico 0 T, ∀ (D : aO (g t))
        (x : M) (u v : Qc (𝓡 n) x),
        Qp (fun s => (g s).inner x u v)
          (-2 * D.e4 x u v) (Ico 0 T) t :=
  jHN.ij9
    (vVc hT₀ g hg hg0 aXY).vVg
end PoincareMT.o5Y
end
end
section
set_option maxHeartbeats 1800000
noncomputable section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lAh
open dSz anS cuq
universe u
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  (g background : RiemannianMetric n M)
  (dQ : Qx (𝓡 n) (𝓡 n) M M ∞)
local notation "E" => EuclideanSpace ℝ (Fin n)
def bAL : RiemannianMetric n M :=
  aOU g dQ (fi8 g dQ)
@[simp] theorem gBw (x : M)
    (v w : Qc (𝓡 n) x) :
    (bAL g dQ).inner x v w =
      g.inner (dQ x) (mfderiv (𝓡 n) (𝓡 n) dQ x v)
        (mfderiv (𝓡 n) (𝓡 n) dQ x w) :=
  eRu g dQ (fi8 g dQ) x v w
theorem vVs
    (D : aO g) (B : aO background)
    (P : aO (bAL g dQ))
    (Q : aO (bAL background dQ))
    (x : M) (u v : Qc (𝓡 n) x) :
    mfderiv (𝓡 n) (𝓡 n) dQ x
        (CovariantDerivative.difference P.connection Q.connection x u v) =
      CovariantDerivative.difference D.connection B.connection (dQ x)
        (mfderiv (𝓡 n) (𝓡 n) dQ x u) (mfderiv (𝓡 n) (𝓡 n) dQ x v) := by
  let Y : (y : M) → Qc (𝓡 n) y :=
    FiberBundle.extend E (mfderiv (𝓡 n) (𝓡 n) dQ x u)
  have hY : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) (T% Y) (dQ x) :=
    FiberBundle.mdifferentiableAt_extend (𝓡 n) E _
  have hYx : Y (dQ x) = mfderiv (𝓡 n) (𝓡 n) dQ x u :=
    FiberBundle.extend_apply_self E _
  have hpY : aXk dQ Y x = u := by
    apply (dQ.mfderivToContinuousLinearEquiv (by simp) x).injective
    change mfderiv (𝓡 n) (𝓡 n) dQ x (aXk dQ Y x) =
      mfderiv (𝓡 n) (𝓡 n) dQ x u
    exact (dbZ dQ Y x).trans hYx
  calc
    _ = mfderiv (𝓡 n) (𝓡 n) dQ x
        (P.connection (aXk dQ Y) x v - Q.connection (aXk dQ Y) x v) := by
      rw [← hpY, jH5 P Q (jHO dQ hY)]
    _ = D.connection Y (dQ x) (mfderiv (𝓡 n) (𝓡 n) dQ x v) -
        B.connection Y (dQ x) (mfderiv (𝓡 n) (𝓡 n) dQ x v) := by
      rw [map_sub,
        ikY g dQ (fi8 g dQ) D P Y hY v,
        ikY background dQ (fi8 background dQ)
          B Q Y hY v]
    _ = _ := by
      rw [← jH5 D B hY, hYx]
theorem vVt
    (D : aO g) (B : aO background)
    (P : aO (bAL g dQ))
    (Q : aO (bAL background dQ)) (x : M) :
    mfderiv (𝓡 n) (𝓡 n) dQ x (btI P Q x) =
      btI D B (dQ x) := by
  let A := dQ.mfderivToContinuousLinearEquiv (by simp) x
  let b := boQ x x (mem_chart_source E x)
  let b' := b.map A.toLinearEquiv
  let F (i : Fin n) : (y : M) → Qc (𝓡 n) y := FiberBundle.extend E (b i)
  let G (i : Fin n) : (y : M) → Qc (𝓡 n) y := FiberBundle.extend E (b' i)
  have hF (i : Fin n) : F i x = b i := FiberBundle.extend_apply_self E _
  have hG (i : Fin n) : G i (dQ x) = b' i := FiberBundle.extend_apply_self E _
  have hFG (i : Fin n) : mfderiv (𝓡 n) (𝓡 n) dQ x (F i x) = G i (dQ x) := by
    rw [hF, hG]
    change mfderiv (𝓡 n) (𝓡 n) dQ x (b i) = A (b i)
    exact (congrArg (fun L => L (b i))
      (Diffeomorph.mfderivToContinuousLinearEquiv_coe dQ (by simp) (x := x))).symm
  have acN : (aq6 (bAL g dQ) F x).value =
      (aq6 g G (dQ x)).value := by
    ext i j
    change (bAL g dQ).inner x (F i x) (F j x) =
      g.inner (dQ x) (G i (dQ x)) (G j (dQ x))
    rw [gBw, hFG, hFG]
  rw [jH6 P Q F x b hF,
    jH6 D B G (dQ x) b' hG]
  simp only [map_sum, map_smul, acN]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  rw [vVs g background dQ D B P Q x, hFG, hFG]
theorem vVu
    (D : aO g) (B : aO background)
    (P : aO (bAL g dQ))
    (Q : aO (bAL background dQ)) :
    btI P Q = aXk dQ (btI D B) := by
  funext x
  apply (dQ.mfderivToContinuousLinearEquiv (by simp) x).injective
  change mfderiv (𝓡 n) (𝓡 n) dQ x (btI P Q x) =
    mfderiv (𝓡 n) (𝓡 n) dQ x (aXk dQ (btI D B) x)
  rw [dbZ]
  exact vVt g background dQ D B P Q x
theorem vVv (D : aO g)
    (P : aO (bAL g dQ))
    (W : (y : M) → Qc (𝓡 n) y)
    (hW : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% W))
    (x : M) (u v : Qc (𝓡 n) x) :
    cun P (aXk dQ W) x u v =
      cun D W (dQ x)
        (mfderiv (𝓡 n) (𝓡 n) dQ x u) (mfderiv (𝓡 n) (𝓡 n) dQ x v) := by
  rw [ilh, ilh,
    gBw, gBw,
    ikY g dQ (fi8 g dQ) D P W
      (hW.mdifferentiable (by simp) (dQ x)) u,
    ikY g dQ (fi8 g dQ) D P W
      (hW.mdifferentiable (by simp) (dQ x)) v]
theorem vVw
    (D : aO g) (B : aO background)
    (P : aO (bAL g dQ))
    (Q : aO (bAL background dQ))
    (x : M) (u v : Qc (𝓡 n) x) :
    baQ P Q x u v =
      baQ D B (dQ x)
        (mfderiv (𝓡 n) (𝓡 n) dQ x u) (mfderiv (𝓡 n) (𝓡 n) dQ x v) := by
  rw [fRu, fRu,
    vVu g background dQ D B P Q,
    vVv g dQ D P (btI D B)
      (vVx D B),
    lkv g dQ (fi8 g dQ) D P]
end PoincareMT.lAh
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000
noncomputable section
open scoped ContDiff
namespace PoincareMT.c1I
open fjn
universe u v w
variable {iota : Type u} {n : ℕ}
def cSh (m : ℕ) (low : Atom iota n → ℝ) : Expr iota n → ℝ
  | .constant c => c
  | .atom a => if a.weight ≤ m then low a else 0
  | .add p q => cSh m low p + cSh m low q
  | .mul p q => cSh m low p * cSh m low q
  | .neg p => -cSh m low p
variable {E : Type v} [Qq E] [Qw ℝ E]
def cmP (m : ℕ) (low : Atom iota n → ℝ)
    (high : Atom iota n → E →L[ℝ] ℝ) : Expr iota n → E →L[ℝ] ℝ
  | .constant _ => 0
  | .atom a => if a.weight ≤ m then 0 else high a
  | .add p q => cmP m low high p + cmP m low high q
  | .mul p q => cSh m low p • cmP m low high q +
      cSh m low q • cmP m low high p
  | .neg p => -cmP m low high p
theorem o7v (m : ℕ) (low : Atom iota n → ℝ)
    (high : Atom iota n → E →L[ℝ] ℝ) (p : Expr iota n) :
    p.degree ≤ m → cmP m low high p = 0 := by
  induction p with
  | constant c => intro _; rfl
  | atom a =>
    intro ha
    exact if_pos ha
  | add p q hp hq =>
    intro h
    change max p.degree q.degree ≤ m at h
    simp only [cmP, hp (le_trans (le_max_left _ _) h),
      hq (le_trans (le_max_right _ _) h), add_zero]
  | mul p q hp hq =>
    intro h
    change p.degree + q.degree ≤ m at h
    have hp0 := hp (show p.degree ≤ m by omega)
    have hq0 := hq (show q.degree ≤ m by omega)
    simp only [cmP, hp0, hq0, smul_zero, add_zero]
  | neg p hp =>
    intro h
    simp only [cmP, hp h, neg_zero]
theorem vZq (m : ℕ) (low : Atom iota n → ℝ)
    (high : Atom iota n → E →L[ℝ] ℝ) (p q : Expr iota n)
    (h : p.degree + q.degree ≤ 2 * m) (z : E) :
    cmP m low high p z * cmP m low high q z = 0 := by
  by_cases hp : p.degree ≤ m
  · rw [o7v m low high p hp, ContinuousLinearMap.zero_apply, zero_mul]
  · have hq : q.degree ≤ m := by omega
    rw [o7v m low high q hq, ContinuousLinearMap.zero_apply, mul_zero]
theorem vZr (m : ℕ) (low : Atom iota n → ℝ)
    (high : Atom iota n → E →L[ℝ] ℝ) (z : E) (p : Expr iota n) :
    p.degree ≤ 2 * m →
      p.eval (fun a => if a.weight ≤ m then low a else high a z) =
        cSh m low p + cmP m low high p z := by
  induction p with
  | constant c =>
    intro _
    simp only [Expr.eval, cSh, cmP, ContinuousLinearMap.zero_apply,
      add_zero]
  | atom a =>
    intro _
    by_cases ha : a.weight ≤ m <;>
      simp only [Expr.eval, cSh, cmP, ha, if_true, if_false,
        ContinuousLinearMap.zero_apply, add_zero, zero_add]
  | add p q hp hq =>
    intro h
    change max p.degree q.degree ≤ 2 * m at h
    rw [Expr.eval, hp (le_trans (le_max_left _ _) h),
      hq (le_trans (le_max_right _ _) h)]
    simp only [cSh, cmP, ContinuousLinearMap.add_apply]
    ring
  | mul p q hp hq =>
    intro h
    change p.degree + q.degree ≤ 2 * m at h
    have hp' := hp (show p.degree ≤ 2 * m by omega)
    have hq' := hq (show q.degree ≤ 2 * m by omega)
    have hzero := vZq m low high p q h z
    rw [Expr.eval, hp', hq']
    simp only [cSh, cmP, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    nlinarith only [hzero]
  | neg p hp =>
    intro h
    rw [Expr.eval, hp h]
    simp only [cSh, cmP, ContinuousLinearMap.neg_apply]
    ring
theorem lA6 {P : Type w} [Qq P] [Qw ℝ P]
    (m : ℕ) (low : Atom iota n → P → ℝ)
    (nW : ∀ a, a.weight ≤ m → Qm ℝ ∞ (low a)) (p : Expr iota n) :
    Qm ℝ ∞ (fun x => cSh m (fun a => low a x) p) := by
  induction p with
  | constant c => exact contDiff_const
  | atom a =>
    by_cases ha : a.weight ≤ m
    · simpa only [cSh, if_pos ha] using nW a ha
    · simpa only [cSh, if_neg ha] using
        (contDiff_const : Qm ℝ ∞ (fun _ : P => (0 : ℝ)))
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq
  | neg p hp => exact hp.neg
theorem vZs {P : Type w} [Qq P] [Qw ℝ P]
    (m : ℕ) (low : Atom iota n → P → ℝ)
    (nW : ∀ a, a.weight ≤ m → Qm ℝ ∞ (low a))
    (high : Atom iota n → E →L[ℝ] ℝ) (p : Expr iota n) :
    Qm ℝ ∞ (fun x => cmP m (fun a => low a x) high p) := by
  induction p with
  | constant c => exact contDiff_const
  | atom a =>
    by_cases ha : a.weight ≤ m
    · simpa only [cmP, if_pos ha] using
        (contDiff_const : Qm ℝ ∞ (fun _ : P => (0 : E →L[ℝ] ℝ)))
    · simpa only [cmP, if_neg ha] using
        (contDiff_const : Qm ℝ ∞ (fun _ : P => high a))
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq =>
    exact ((lA6 m low nW p).smul hq).add
      ((lA6 m low nW q).smul hp)
  | neg p hp => exact hp.neg
abbrev cI6 (p : Expr iota n) (m : ℕ) :=
  {a : p.atoms // a.val.weight ≤ m}
abbrev dcd (p : Expr iota n) (m : ℕ) :=
  {a : p.atoms // ¬a.val.weight ≤ m}
def eRO (p : Expr iota n) (m : ℕ) (a : Atom iota n) :
    (cI6 p m → ℝ) →L[ℝ] ℝ := by
  classical
  exact if ha : a ∈ p.atoms then
    if hw : a.weight ≤ m then ContinuousLinearMap.proj ⟨⟨a, ha⟩, hw⟩ else 0
    else 0
def ilU (p : Expr iota n) (m : ℕ) (a : Atom iota n) :
    (dcd p m → ℝ) →L[ℝ] ℝ := by
  classical
  exact if ha : a ∈ p.atoms then
    if hw : a.weight ≤ m then 0 else ContinuousLinearMap.proj ⟨⟨a, ha⟩, hw⟩
    else 0
def gB4 (p : Expr iota n) (m : ℕ) (low : cI6 p m → ℝ) : ℝ :=
  cSh m (fun a => eRO p m a low) p
def gB5 (p : Expr iota n) (m : ℕ) (low : cI6 p m → ℝ) :
    (dcd p m → ℝ) →L[ℝ] ℝ :=
  cmP m (fun a => eRO p m a low) (ilU p m) p
theorem o7w (p : Expr iota n) (m : ℕ) :
    Qm ℝ ∞ (gB4 p m) :=
  lA6 m (fun a x => eRO p m a x)
    (fun a _ => (eRO p m a).contDiff) p
theorem o7x (p : Expr iota n) (m : ℕ) :
    Qm ℝ ∞ (gB5 p m) :=
  vZs m (fun a x => eRO p m a x)
    (fun a _ => (eRO p m a).contDiff) (ilU p m) p
theorem vZt (p : Expr iota n) (m : ℕ) (hp : p.degree ≤ 2 * m)
    (values : Atom iota n → ℝ) :
    p.eval values = gB4 p m (fun a => values a.val.val) +
      gB5 p m (fun a => values a.val.val) (fun a => values a.val.val) := by
  classical
  let low : cI6 p m → ℝ := fun a => values a.val.val
  let high : dcd p m → ℝ := fun a => values a.val.val
  change p.eval values = gB4 p m low + gB5 p m low high
  calc
    p.eval values = p.eval (fun a => if a.weight ≤ m then eRO p m a low
        else ilU p m a high) := by
      apply p.vZu
      intro a ha
      by_cases hw : a.weight ≤ m <;>
        simp [eRO, ilU, ha, hw, low, high]
    _ = _ := vZr m
      (fun a => eRO p m a low) (ilU p m) high p hp
section vZv
set_option backward.isDefEq.respectTransparency false
open aw8 doU bI6
open dCZ MeasureTheory Set Filter
open scoped Manifold Bundle BigOperators
variable {M : Type v} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Fintype iota] {aXm : Type*}
section vZw
variable (F : iota → akQ (n := n) (M := M))
  (coefficient : aXm → iota → M → ℝ)
  (aB6 : ∀ a i, Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (coefficient a i))
def d9D (c : M → ℝ) (hc : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ c) :
    List aXm → List (baP (n := n) (M := M) (iota := iota))
  | [] => [⟨c, hc, []⟩]
  | a :: word => fRt F coefficient aB6 a
      (d9D c hc word)
theorem ik9 (c : M → ℝ)
    (hc : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ c) (word : List aXm) :
    ∀ t ∈ d9D F coefficient aB6 c hc word,
      t.word.length ≤ word.length := by
  induction word with
  | nil =>
    intro t ht
    have ht' : t = ⟨c, hc, []⟩ := List.mem_singleton.mp ht
    subst t
    exact le_rfl
  | cons a word ih => exact o7d F coefficient aB6 a _ ih
theorem jH2
    (V : aXm → akQ (n := n) (M := M))
    (hV : ∀ a x, V a x = ∑ i, coefficient a i x • F i x)
    (c : M → ℝ) (hc : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ c)
    (word : List aXm) {f : M → ℝ} (hf : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    aUE F (d9D F coefficient aB6 c hc word) f x =
      aiC V word (fun y => c y * f y) x := by
  induction word generalizing x with
  | nil => simp [d9D, aUE]
  | cons a word ih =>
    rw [d9D, o7e F coefficient aB6 V hV _ _ hf]
    exact congrArg (fun h : M → ℝ => ae1 (V a) h x) (funext ih)
end vZw
variable [T2Space M] [CompactSpace M]
  (F : iota → akQ (n := n) (M := M))
  {base : M} {K : Set M} (C : cbu (n := n) base K) (g0 : RiemannianMetric n M)
def a1O (g h : RiemannianMetric n M) (ab : iota × iota) (x : M) : ℝ :=
  g.inner x (F ab.1 x) (F ab.2 x) - h.inner x (F ab.1 x) (F ab.2 x)
theorem o7y (g h : RiemannianMetric n M) (ab : iota × iota) :
    Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (a1O F g h ab) :=
  (cmL (cIX g) (F ab.1) (F ab.2)).sub
    (cmL (cIX h) (F ab.1) (F ab.2))
def eRP (i j : Fin n) (ab : iota × iota) (word : List (Fin n ⊕ iota)) :
    List (baP (n := n) (M := M) (iota := iota)) :=
  d9D F (gB1 F C g0) (lA0 F C g0)
    (C.eRJ g0 F i j ab.1 ab.2)
    (C.jIE g0 F i j ab.1 ab.2) word
theorem ilV (i j : Fin n) (ab : iota × iota)
    (word : List (Fin n ⊕ iota)) :
    ∀ t ∈ eRP F C g0 i j ab word, t.word.length ≤ word.length :=
  ik9 F (gB1 F C g0)
    (lA0 F C g0) (C.eRJ g0 F i j ab.1 ab.2)
    (C.jIE g0 F i j ab.1 ab.2) word
theorem vZx
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    (i j : Fin n) (ab : iota × iota) (word : List (Fin n ⊕ iota))
    {f : M → ℝ} (hf : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    aUE F (eRP F C g0 i j ab word) f x =
      aiC (aYa F C) word
        (fun y => C.eRJ g0 F i j ab.1 ab.2 y * f y) x :=
  jH2 F (gB1 F C g0)
    (lA0 F C g0) (aYa F C)
    (vYW F C g0 hF) (C.eRJ g0 F i j ab.1 ab.2)
    (C.jIE g0 F i j ab.1 ab.2) word hf x
theorem o7z
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    (g h : RiemannianMetric n M) (word : List (Fin n ⊕ iota))
    (i j : Fin n) (x : M) :
    aiC (aYa F C) word
        (fun y => C.matrix g y i j - C.matrix h y i j) x =
      ∑ ab : iota × iota, aUE F (eRP F C g0 i j ab word)
        (a1O F g h ab) x := by
  have heq : (fun y => C.matrix g y i j - C.matrix h y i j) =
      fun y => ∑ ab : iota × iota, C.eRJ g0 F i j ab.1 ab.2 y *
        a1O F g h ab y := by
    funext y
    simpa only [Fintype.sum_prod_type, a1O] using
      C.vYq g0 g h F hF y i j
  have hs (ab : iota × iota) : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => C.eRJ g0 F i j ab.1 ab.2 y * a1O F g h ab y) :=
    (C.jIE g0 F i j ab.1 ab.2).mul
      (o7y F g h ab)
  rw [heq, fi3 Finset.univ (aYa F C) word _ (fun ab _ => hs ab)]
  apply Finset.sum_congr rfl
  intro ab _
  exact (vZx F C g0 hF i j ab word
    (o7y F g h ab) x).symm
abbrev aMF (k : ℕ) :=
  (iota × iota) → aTB iota k → C(M, ℝ)
def fRT {k : ℕ} (word : List (Fin n ⊕ iota))
    (hw : word.length ≤ k) (i j : Fin n) :
    aMF (M := M) (iota := iota) k →L[ℝ] C(M, ℝ) :=
  ∑ ab : iota × iota,
    (fjh (eRP F C g0 i j ab word)
      (fun t ht => (ilV F C g0 i j ab word t ht).trans hw)).comp
        (ContinuousLinearMap.proj ab)
theorem vZy
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    {k : ℕ} (word : List (Fin n ⊕ iota)) (hw : word.length ≤ k) (i j : Fin n)
    (Q : aMF (M := M) (iota := iota) k)
    (g h : RiemannianMetric n M)
    (hQ : ∀ ab w (c1Q : w.length ≤ k) x,
      Q ab (aui w c1Q) x = aiC F w (a1O F g h ab) x)
    (x : M) :
    fRT F C g0 word hw i j Q x =
      aiC (aYa F C) word
        (fun y => C.matrix g y i j - C.matrix h y i j) x := by
  letI : Qf M := borel M
  letI : Qg M := ⟨rfl⟩
  rw [o7z F C g0 hF g h word i j x]
  simp only [fRT, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousMap.sum_apply]
  apply Finset.sum_congr rfl
  intro ab _
  exact vY1 F (eRP F C g0 i j ab word)
    (fun t ht => (ilV F C g0 i j ab word t ht).trans hw)
    (Q ab) (a1O F g h ab) (hQ ab) x
def euU (word : List (Fin n ⊕ iota)) (i j : Fin n) : C(M, ℝ) :=
  ⟨aiC (aYa F C) word (fun y => C.matrix g0 y i j),
    (cbt (aYa F C) word
      (C.fjm g0 i j)).continuous⟩
def eRQ {k : ℕ} (word : List (Fin n ⊕ iota))
    (hw : word.length ≤ k) (i j : Fin n)
    (Q : aMF (M := M) (iota := iota) k) : C(M, ℝ) :=
  euU F C g0 word i j +
    fRT F C g0 word hw i j Q
theorem jIR {k : ℕ} (word : List (Fin n ⊕ iota))
    (hw : word.length ≤ k) (i j : Fin n) :
    Qm ℝ ∞ (eRQ F C g0 word hw i j) :=
  contDiff_const.add (fRT F C g0 word hw i j).contDiff
theorem ilW
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    {k : ℕ} (word : List (Fin n ⊕ iota)) (hw : word.length ≤ k) (i j : Fin n)
    (Q : aMF (M := M) (iota := iota) k) (g : RiemannianMetric n M)
    (hQ : ∀ ab w (c1Q : w.length ≤ k) x,
      Q ab (aui w c1Q) x = aiC F w (a1O F g g0 ab) x)
    (x : M) :
    eRQ F C g0 word hw i j Q x =
      aiC (aYa F C) word (fun y => C.matrix g y i j) x := by
  simp only [eRQ, ContinuousMap.add_apply]
  rw [vZy F C g0 hF word hw i j Q g g0 hQ]
  rw [congrFun (C.o65 g g0 (aYa F C) word i j) x]
  change aiC (aYa F C) word (fun y => C.matrix g0 y i j) x +
    (aiC (aYa F C) word (fun y => C.matrix g y i j) x -
      aiC (aYa F C) word (fun y => C.matrix g0 y i j) x) = _
  ring
variable {A : Type*} [Fintype A]
open scoped Matrix.Norms.Elementwise
private def vZz : ((Fin n × Fin n) → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi (fun j =>
    ContinuousLinearMap.proj (i, j)))
def gB6 {k : ℕ} :
    aMF (M := M) (iota := iota) k →L[ℝ]
      C(M, Matrix (Fin n) (Fin n) ℝ) :=
  ((vZz (n := n)).compLeftContinuous ℝ M).comp
    (dca.comp (ContinuousLinearMap.pi (fun ij : Fin n × Fin n =>
      fRT F C g0 [] (Nat.zero_le k) ij.1 ij.2)))
theorem vZA {k : ℕ}
    (Q : aMF (M := M) (iota := iota) k) (x : M) (i j : Fin n) :
    gB6 F C g0 Q x i j =
      fRT F C g0 [] (Nat.zero_le k) i j Q x := by
  letI : Qf M := borel M
  letI : Qg M := ⟨rfl⟩
  change dca (fun ij : Fin n × Fin n =>
      fRT F C g0 [] (Nat.zero_le k) ij.1 ij.2 Q) x (i, j) = _
  exact jIK _ x (i, j)
def eRR : C(M, Matrix (Fin n) (Fin n) ℝ) :=
  ⟨C.matrix g0, (C.gBU g0).continuous⟩
def b6q {k : ℕ}
    (Q : aMF (M := M) (iota := iota) k) :
    C(M, Matrix (Fin n) (Fin n) ℝ) :=
  eRR C g0 + gB6 F C g0 Q
theorem o7A {k : ℕ} :
    Qm ℝ ∞ (b6q (k := k) F C g0) := by
  exact (contDiff_const : Qm ℝ ∞ (fun _ :
    aMF (M := M) (iota := iota) k => eRR C g0)).add
      (gB6 (k := k) F C g0).contDiff
theorem vZB {k : ℕ}
    (Q : aMF (M := M) (iota := iota) k) :
    b6q F C g0 Q - eRR C g0 =
      gB6 F C g0 Q := by
  simp only [b6q, add_sub_cancel_left]
theorem vZC {k : ℕ}
    (Q : aMF (M := M) (iota := iota) k) (x : M) (i j : Fin n) :
    b6q F C g0 Q x i j =
      eRQ F C g0 [] (Nat.zero_le k) i j Q x := by
  change C.matrix g0 x i j + gB6 F C g0 Q x i j = _
  rw [vZA]
  rfl
theorem jIS
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    {k : ℕ} (Q : aMF (M := M) (iota := iota) k)
    (g : RiemannianMetric n M)
    (hQ : ∀ ab w (hw : w.length ≤ k) x,
      Q ab (aui w hw) x = aiC F w (a1O F g g0 ab) x)
    (x : M) : b6q F C g0 Q x = C.matrix g x := by
  ext i j
  rw [vZC]
  exact ilW F C g0 hF [] (Nat.zero_le k) i j Q g hQ x
private def fRU (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ))
def vZD (i j : Fin n) : C(M, ℝ) :=
  ⟨fun x => (C.matrix g0 x)⁻¹ i j,
    (lz6 (C.matrix g0) (C.gBU g0)
      (fun x => ((C.matrix g0 x).isUnit_iff_isUnit_det.mp
        (C.fjl g0 x).isUnit).ne_zero) i j).continuous⟩
def jIT
    (Inv : C(M, Matrix (Fin n) (Fin n) ℝ) → C(M, Matrix (Fin n) (Fin n) ℝ))
    {k : ℕ} (i j : Fin n) (Q : aMF (M := M) (iota := iota) k) : C(M, ℝ) :=
  (fRU i j).compLeftContinuous ℝ M (Inv (b6q F C g0 Q))
theorem lA7
    (Inv : C(M, Matrix (Fin n) (Fin n) ℝ) → C(M, Matrix (Fin n) (Fin n) ℝ))
    (hInv : Qm ℝ ∞ Inv) {k : ℕ} (i j : Fin n) :
    Qm ℝ ∞ (jIT (k := k) F C g0 Inv i j) :=
  ((fRU i j).compLeftContinuous ℝ M).contDiff.comp
    (hInv.comp (o7A F C g0))
def o7B (p : Expr (Fin n ⊕ iota) n) (m : ℕ)
    (Inv : C(M, Matrix (Fin n) (Fin n) ℝ) → C(M, Matrix (Fin n) (Fin n) ℝ)) :
    cI6 p m → aMF (M := M) (iota := iota) m → C(M, ℝ)
  | ⟨⟨.metric false word i j, _⟩, hw⟩, Q => eRQ F C g0 word hw i j Q
  | ⟨⟨.metric true word i j, _⟩, _⟩, _ => euU F C g0 word i j
  | ⟨⟨.inverse false i j, _⟩, _⟩, Q => jIT F C g0 Inv i j Q
  | ⟨⟨.inverse true i j, _⟩, _⟩, _ => vZD C g0 i j
theorem vZE (p : Expr (Fin n ⊕ iota) n) (m : ℕ)
    (Inv : C(M, Matrix (Fin n) (Fin n) ℝ) → C(M, Matrix (Fin n) (Fin n) ℝ))
    (hInv : Qm ℝ ∞ Inv) (a : cI6 p m) :
    Qm ℝ ∞ (o7B F C g0 p m Inv a) := by
  rcases a with ⟨⟨a, ha⟩, hw⟩
  cases a with
  | metric b word i j =>
    cases b with
    | false => exact jIR F C g0 word hw i j
    | true => exact contDiff_const
  | inverse b i j =>
    cases b with
    | false => exact lA7 F C g0 Inv hInv i j
    | true => exact contDiff_const
def jIU (p : Expr (Fin n ⊕ iota) n) (m : ℕ)
    (Inv : C(M, Matrix (Fin n) (Fin n) ℝ) → C(M, Matrix (Fin n) (Fin n) ℝ))
    (Q : aMF (M := M) (iota := iota) m) : C(M, cI6 p m → ℝ) :=
  dca (fun a => o7B F C g0 p m Inv a Q)
theorem vZF (p : Expr (Fin n ⊕ iota) n) (m : ℕ)
    (Inv : C(M, Matrix (Fin n) (Fin n) ℝ) → C(M, Matrix (Fin n) (Fin n) ℝ))
    (hInv : Qm ℝ ∞ Inv) :
    Qm ℝ ∞ (jIU F C g0 p m Inv) := by
  apply (dca (M := M) (A := cI6 p m)).contDiff.comp
  exact contDiff_pi.mpr (vZE F C g0 p m Inv hInv)
theorem vZG
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    (p : Expr (Fin n ⊕ iota) n) (m : ℕ)
    (Inv : C(M, Matrix (Fin n) (Fin n) ℝ) → C(M, Matrix (Fin n) (Fin n) ℝ))
    (Q : aMF (M := M) (iota := iota) m) (g : RiemannianMetric n M)
    (hQ : ∀ ab w (hw : w.length ≤ m) x,
      Q ab (aui w hw) x = aiC F w (a1O F g g0 ab) x)
    (hInv : ∀ x, Inv (b6q F C g0 Q) x =
      (b6q F C g0 Q x)⁻¹) (x : M) (a : cI6 p m) :
    jIU F C g0 p m Inv Q x a =
      aJK (aYa F C) (fjo.boT C g0 g)
        x a.val.val := by
  letI : Qf M := borel M
  letI : Qg M := ⟨rfl⟩
  rw [jIU, jIK]
  rcases a with ⟨⟨a, ha⟩, hw⟩
  cases a with
  | metric b word i j =>
    cases b with
    | false => exact ilW F C g0 hF word hw i j Q g hQ x
    | true => rfl
  | inverse b i j =>
    cases b with
    | false =>
      change Inv (b6q F C g0 Q) x i j = (C.matrix g x)⁻¹ i j
      rw [hInv, jIS F C g0 hF Q g hQ x]
    | true => rfl
variable [Qf M] [Qg M] (μ : Measure M) [IsFiniteMeasure μ]
abbrev a1P (k : ℕ) := (iota × iota) → aTB iota k → Lp ℝ 2 μ
def fRV {k : ℕ} (word : List (Fin n ⊕ iota))
    (hw : word.length ≤ k) (i j : Fin n) :
    a1P (iota := iota) μ k →L[ℝ] Lp ℝ 2 μ :=
  ∑ ab : iota × iota,
    (bPM μ (eRP F C g0 i j ab word)
      (fun t ht => (ilV F C g0 i j ab word t ht).trans hw)).comp
        (ContinuousLinearMap.proj ab)
theorem o7C
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    {k : ℕ} (word : List (Fin n ⊕ iota)) (hw : word.length ≤ k) (i j : Fin n)
    (Q : a1P (iota := iota) μ k) (g h : RiemannianMetric n M)
    (hQ : ∀ ab w (c1Q : w.length ≤ k),
      Q ab (aui w c1Q) =ᵐ[μ] aiC F w (a1O F g h ab)) :
    fRV F C g0 μ word hw i j Q =ᵐ[μ]
      aiC (aYa F C) word
        (fun y => C.matrix g y i j - C.matrix h y i j) := by
  let q (ab : iota × iota) : Lp ℝ 2 μ :=
    bPM μ (eRP F C g0 i j ab word)
      (fun t ht => (ilV F C g0 i j ab word t ht).trans hw) (Q ab)
  have hq (ab : iota × iota) : q ab =ᵐ[μ]
      aUE F (eRP F C g0 i j ab word) (a1O F g h ab) :=
    fi4 F μ (eRP F C g0 i j ab word)
      (fun t ht => (ilV F C g0 i j ab word t ht).trans hw)
      (Q ab) (a1O F g h ab) (hQ ab)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ q, ae_all_iff.mpr hq] with x hsum bFe
  simp only [fRV, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  change (∑ ab : iota × iota, q ab) x = _
  rw [hsum, o7z F C g0 hF g h word i j x]
  exact Finset.sum_congr rfl (fun ab _ => bFe ab)
def jIV {k : ℕ} (word : List (Fin n ⊕ iota)) (hw : word.length ≤ k)
    (i j : Fin n) (Q : a1P (iota := iota) μ k) : Lp ℝ 2 μ :=
  ContinuousMap.toLp 2 μ ℝ (euU F C g0 word i j) +
    fRV F C g0 μ word hw i j Q
theorem o7D {k : ℕ} (word : List (Fin n ⊕ iota))
    (hw : word.length ≤ k) (i j : Fin n) :
    Qm ℝ ∞ (jIV F C g0 μ word hw i j) :=
  contDiff_const.add (fRV F C g0 μ word hw i j).contDiff
theorem o7E
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    {k : ℕ} (word : List (Fin n ⊕ iota)) (hw : word.length ≤ k) (i j : Fin n)
    (Q : a1P (iota := iota) μ k) (g : RiemannianMetric n M)
    (hQ : ∀ ab w (c1Q : w.length ≤ k),
      Q ab (aui w c1Q) =ᵐ[μ] aiC F w (a1O F g g0 ab)) :
    jIV F C g0 μ word hw i j Q =ᵐ[μ]
      aiC (aYa F C) word (fun y => C.matrix g y i j) := by
  filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ENNReal)) (μ := μ) (𝕜 := ℝ)
    (euU F C g0 word i j),
    o7C F C g0 μ hF word hw i j Q g g0 hQ,
    Lp.coeFn_add
      (ContinuousMap.toLp 2 μ ℝ (euU F C g0 word i j))
      (fRV F C g0 μ word hw i j Q)] with x hb hd hadd
  change (ContinuousMap.toLp 2 μ ℝ (euU F C g0 word i j) +
    fRV F C g0 μ word hw i j Q) x = _
  rw [hadd, Pi.add_apply, hb, hd]
  rw [congrFun (C.o65 g g0 (aYa F C) word i j) x]
  change aiC (aYa F C) word (fun y => C.matrix g0 y i j) x +
    (aiC (aYa F C) word (fun y => C.matrix g y i j) x -
      aiC (aYa F C) word (fun y => C.matrix g0 y i j) x) = _
  ring
def o7F (p : Expr (Fin n ⊕ iota) n) (m k : ℕ)
    (hp : p.aA3 false ≤ k) :
    dcd p m → a1P (iota := iota) μ k → Lp ℝ 2 μ
  | ⟨⟨.metric false word i j, ha⟩, _⟩, Q =>
      jIV F C g0 μ word
        ((p.dC7 false word i j ha).trans hp) i j Q
  | ⟨⟨.metric true word i j, _⟩, _⟩, _ =>
      ContinuousMap.toLp 2 μ ℝ (euU F C g0 word i j)
  | ⟨⟨.inverse _ _ _, _⟩, hw⟩, _ => False.elim (hw (Nat.zero_le m))
theorem vZH (p : Expr (Fin n ⊕ iota) n) (m k : ℕ)
    (hp : p.aA3 false ≤ k) (a : dcd p m) :
    Qm ℝ ∞ (o7F F C g0 μ p m k hp a) := by
  rcases a with ⟨⟨a, ha⟩, hw⟩
  cases a with
  | metric b word i j =>
    cases b with
    | false =>
      exact o7D F C g0 μ word
        ((p.dC7 false word i j ha).trans hp) i j
    | true => exact contDiff_const
  | inverse b i j => exact False.elim (hw (Nat.zero_le m))
def jIW (p : Expr (Fin n ⊕ iota) n) (m k : ℕ)
    (hp : p.aA3 false ≤ k) (Q : a1P (iota := iota) μ k) :
    Lp (dcd p m → ℝ) 2 μ :=
  fRS μ (fun a => o7F F C g0 μ p m k hp a Q)
theorem vZI (p : Expr (Fin n ⊕ iota) n) (m k : ℕ)
    (hp : p.aA3 false ≤ k) :
    Qm ℝ ∞ (jIW F C g0 μ p m k hp) := by
  apply (fRS (A := dcd p m) μ).contDiff.comp
  exact contDiff_pi.mpr (vZH F C g0 μ p m k hp)
theorem vZJ
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    (p : Expr (Fin n ⊕ iota) n) (m k : ℕ) (hp : p.aA3 false ≤ k)
    (Q : a1P (iota := iota) μ k) (g : RiemannianMetric n M)
    (hQ : ∀ ab w (hw : w.length ≤ k),
      Q ab (aui w hw) =ᵐ[μ] aiC F w (a1O F g g0 ab)) :
    jIW F C g0 μ p m k hp Q =ᵐ[μ] fun x a =>
      aJK (aYa F C) (fjo.boT C g0 g)
        x a.val.val := by
  apply o7h
  intro a
  rcases a with ⟨⟨a, ha⟩, hw⟩
  cases a with
  | metric b word i j =>
    cases b with
    | false =>
      exact o7E F C g0 μ hF word
        ((p.dC7 false word i j ha).trans hp) i j Q g hQ
    | true =>
      change ContinuousMap.toLp 2 μ ℝ (euU F C g0 word i j) =ᵐ[μ]
        (euU F C g0 word i j)
      exact ContinuousMap.coeFn_toLp (p := (2 : ENNReal)) (μ := μ) (𝕜 := ℝ)
        (euU F C g0 word i j)
  | inverse b i j => exact False.elim (hw (Nat.zero_le m))
end vZv
end PoincareMT.c1I
end
end
section
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Metric
open scoped Topology Manifold ContDiff SchwartzMap LineDeriv BigOperators
noncomputable section
universe u
namespace PoincareMT.lAu
open aUD byw aw8
  c1L jIs
  bIl bOV fJD
  cgR
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem vXi (c : a6P (n := n) (M := M))
    (p : c.centers) {k l : ℕ} (hkl : k ≤ l) :
    c.d9N p k ⊆ c.d9N p l := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  have hden : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkl 1
  exact (one_div_le_one_div_of_le (by positivity) hden).trans_lt hx.2
theorem vXj (c : a6P (n := n) (M := M))
    (L : aXl c) (p : c.centers) (k : ℕ)
    {K U : Set M} (hK : Qj K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hUp : U ⊆ c.d9N p k) :
    ∃ L' : aXl c, ∃ b : L'.patches,
      b.val.1 = p ∧ tsupport (L'.weight b) ⊆ U ∧ ∀ x ∈ K, L'.weight b x = 1 := by
  classical
  let j : c.centers × ℕ := (p, k + L.patches.sup Prod.snd + 1)
  have ilw : j ∉ L.patches := by
    intro hj
    have h := Finset.le_sup (f := Prod.snd) hj
    change k + L.patches.sup Prod.snd + 1 ≤ L.patches.sup Prod.snd at h
    omega
  let s : Finset (c.centers × ℕ) := insert j L.patches
  let V : s → Set M := fun i =>
    if i.val = j then U else c.d9N i.val.1 i.val.2 \ K
  have hVopen (i : s) : IsOpen (V i) := by
    dsimp only [V]
    split_ifs
    · exact hU
    · exact (c.jIt i.val.1 i.val.2).sdiff hK.isClosed
  have hcover : univ ⊆ ⋃ i : s, V i := by
    intro x _
    by_cases hx : x ∈ K
    · refine mem_iUnion.mpr ⟨⟨j, Finset.mem_insert_self _ _⟩, ?_⟩
      simpa only [V, if_pos rfl] using hKU hx
    · obtain ⟨a, ha⟩ := L.partition.exists_pos_of_mem (mem_univ x)
      have hxa : x ∈ c.d9N a.val.1 a.val.2 :=
        L.support_subset a (subset_tsupport (L.partition a) ha.ne')
      have haj : a.val ≠ j := fun heq => ilw (heq ▸ a.property)
      refine mem_iUnion.mpr ⟨⟨a.val, Finset.mem_insert_of_mem a.property⟩, ?_⟩
      simpa only [V, if_neg haj, Set.mem_sdiff] using And.intro hxa hx
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n)
    isClosed_univ V hVopen hcover
  have vXk (i : s) : V i ⊆ c.d9N i.val.1 i.val.2 := by
    by_cases hi : i.val = j
    · simp only [V, if_pos hi]
      rw [hi]
      exact hUp.trans (vXi c p (by dsimp only [j]; omega))
    · simp only [V, if_neg hi]
      exact diff_subset
  let L' : aXl c :=
    ⟨s, ψ, fun i => (hψ i).trans (vXk i)⟩
  let b : L'.patches := ⟨j, Finset.mem_insert_self _ _⟩
  refine ⟨L', b, rfl, ?_, ?_⟩
  · simpa only [L', b, aXl.weight, ContinuousMap.coe_mk,
      V, if_pos rfl] using hψ b
  · intro x hx
    have hzero (i : L'.patches) (hi : i ≠ b) : L'.weight i x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hij : i.val ≠ j := fun heq => hi (Subtype.ext heq)
      have hiK := hψ i hmem
      simpa only [V, if_neg hij, mem_diff, not_true_eq_false, and_false, hx] using hiK
    have hsum : (∑ i : L'.patches, L'.weight i x) = L'.weight b x := by
      apply Finset.sum_eq_single b
      · intro i _ hi
        exact hzero i hi
      · intro hb
        exact False.elim (hb (Finset.mem_univ b))
    exact hsum.symm.trans (L'.weight_sum x)
variable [Qf M] [Qg M]
  {g : RiemannianMetric n M} (d : byw.Data g)
  (L : aXl d.charts) (a : L.patches)
theorem vXl :
    ∃ L' : aXl d.charts, ∃ b : L'.patches,
      b.val.1 = a.val.1 ∧
        ∀ x ∈ tsupport (L.aHt a), L'.aHt b x = 1 := by
  obtain ⟨L', b, hcenter, _, hone⟩ := vXj d.charts L
    a.val.1 a.val.2 (L.bI7 a)
    (d.charts.jIt a.val.1 a.val.2)
    (L.support_subset a) (Subset.refl _)
  refine ⟨L', b, hcenter, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := fjg a.val.1.val
    (L.bI7 a) (L.bvT a)
    (L.eRG a) hx
  have jIu := L.bvT a hy
  have bdS : b.val.1.val = a.val.1.val := congrArg Subtype.val hcenter
  rw [L'.lAE, bdS, cI1 _ _
    ((chartAt E a.val.1.val).mapsTo jIu),
    (chartAt E a.val.1.val).left_inv jIu]
  exact hone y hy
theorem vXm
    (L' : aXl d.charts) (b : L'.patches)
    (hcenter : b.val.1 = a.val.1) (θ : 𝓢(E, ℝ))
    (hθ : tsupport θ ⊆ tsupport (L.aHt a))
    (hone : ∀ x ∈ tsupport θ, L'.aHt b x = 1)
    (f : Lp ℝ 2 d.charts.measure) :
    cBj d L a θ f = axn θ (L'.aVO b f) := by
  have lC : L'.chart b = L.chart a := by
    simp only [aXl.chart, hcenter]
  have hp := lAF d L a θ hθ (Lp.memLp f)
  have vXn : (Lp.memLp f).toLp f = f := by
    apply Lp.ext
    exact (Lp.memLp f).coeFn_toLp
  rw [vXn] at hp
  apply Lp.ext
  filter_upwards [hp, bqu θ (L'.aVO b f),
    L'.jIp b f] with x hleft hright hloc
  rw [hleft, hright, hloc, lC]
  by_cases hx : x ∈ tsupport θ
  · rw [hone x hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
theorem o6G (L' : aXl d.charts) (b : L'.patches)
    (hcenter : b.val.1 = a.val.1) (θ : 𝓢(E, ℝ))
    (hθ : tsupport θ ⊆ tsupport (L.aHt a))
    (hone : ∀ x ∈ tsupport θ, L'.aHt b x = 1)
    (ab : d.agP) (z : d.Form) :
    cBj d L a θ (d.aTD ab (d.inclusion z)) =
      axn θ (d.bOF L' b ab z) :=
  vXm d L a L' b hcenter θ hθ hone _
private theorem vXo
    (L' : aXl d.charts) (b : L'.patches)
    (hcenter : b.val.1 = a.val.1) (θ : 𝓢(E, ℝ))
    (hθ : tsupport θ ⊆ tsupport (L.aHt a))
    (hone : ∀ x ∈ tsupport θ, L'.aHt b x = 1)
    (ab : d.agP) (h : alv (n := n) (M := M))
    {x : E} (hx : θ x ≠ 0) :
    fderiv ℝ (d.byx L' b ab h) x =
      fderiv ℝ (aps d.fields h ab ∘ (L.chart a).symm) x := by
  have lC : L'.chart b = L.chart a := by
    simp only [aXl.chart, hcenter]
  have heq : (d.byx L' b ab h : E → ℝ) =ᶠ[𝓝 x]
      aps d.fields h ab ∘ (L.chart a).symm := by
    filter_upwards [θ.continuous.isOpen_support.mem_nhds hx] with y hy
    have hyθ : y ∈ tsupport θ := subset_tsupport θ hy
    have hyt : y ∈ (L'.chart b).target := by
      rw [lC]
      exact L.db3 a (L.fjj a (hθ hyθ))
    have ilx := hone y hyθ
    rw [L'.lAE, cI1 _ _ hyt] at ilx
    change L'.weight b ((L'.chart b).symm y) = 1 at ilx
    rw [d.lAy, cI1 _ _ hyt]
    change L'.weight b ((L'.chart b).symm y) *
      aps d.fields h ab ((L'.chart b).symm y) =
      aps d.fields h ab ((L.chart a).symm y)
    rw [ilx, one_mul, lC]
  exact heq.fderiv_eq
theorem o6H
    (L' : aXl d.charts) (b : L'.patches)
    (hcenter : b.val.1 = a.val.1) (θ : 𝓢(E, ℝ))
    (hθ : tsupport θ ⊆ tsupport (L.aHt a))
    (hone : ∀ x ∈ tsupport θ, L'.aHt b x = 1)
    (r : Fin d.ai1) (ab : d.agP) (z : d.Form) :
    cBj d L a θ (d.dC3 r ab z) =
      ∑ j : Fin n, axn
        (cI2 d L a θ hθ
          (fun x => af5 a.val.1.val (d.fields r) x j)
          (dSG a.val.1.val (d.fields r) j))
        (d.bOG L' b ab j z) := by
  let A : Fin n → 𝓢(E, ℝ) := fun j => cI2 d L a θ hθ
    (fun x => af5 a.val.1.val (d.fields r) x j)
    (dSG a.val.1.val (d.fields r) j)
  have heq :
      (fun z : d.Form => cBj d L a θ (d.dC3 r ab z)) =
      (fun z : d.Form => ∑ j : Fin n,
        axn (A j) (d.bOG L' b ab j z)) := by
    apply (fRE d.fields d.charts.measure).equalizer
      ((cBj d L a θ).continuous.comp (d.dC3 r ab).continuous)
    · apply continuous_finset_sum
      intro j _
      exact (axn (A j)).continuous.comp
        (d.bOG L' b ab j).continuous
    funext h
    change cBj d L a θ (d.dC3 r ab
      (bkY d.fields d.charts.measure h)) =
        ∑ j : Fin n, axn (A j) (d.bOG L' b ab j
          (bkY d.fields d.charts.measure h))
    have hterm (j : Fin n) :
        axn (A j) (d.bOG L' b ab j
          (bkY d.fields d.charts.measure h)) =ᵐ[volume]
          fun x => A j x * fderiv ℝ (d.byx L' b ab h) x
            (EuclideanSpace.single j 1) := by
      rw [d.o6I]
      filter_upwards [bqu (A j)
        ((∂_{EuclideanSpace.single j (1 : ℝ)} (d.byx L' b ab h)).toLp 2 volume),
        (∂_{EuclideanSpace.single j (1 : ℝ)} (d.byx L' b ab h)).coeFn_toLp 2 volume]
        with x hmul hderiv
      rw [hmul, hderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    apply Lp.ext
    filter_upwards [lAG d L a θ hθ r ab h,
      Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin n =>
        axn (A j) (d.bOG L' b ab j
          (bkY d.fields d.charts.measure h))),
      ae_all_iff.mpr hterm] with x hleft hsum bFe
    rw [hleft, hsum]
    simp_rw [bFe]
    by_cases hx : θ x = 0
    · simp only [A, gBK, hx, zero_mul, Finset.sum_const_zero]
    · have hderiv := vXo d L a
        L' b hcenter θ hθ hone ab h hx
      have hxt : x ∈ (chartAt E a.val.1.val).target :=
        ily d L a (hθ (subset_tsupport θ hx))
      have dSJ := jIv a.val.1.val (d.fields r)
        (bC3 d.fields h ab) hxt
      change ae1 (d.fields r) (aps d.fields h ab)
          ((L.chart a).symm x) = _ at dSJ
      rw [dSJ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [A, gBK, hderiv, PiLp.basisFun_apply,
        aXl.chart, a6P.chart, EuclideanSpace.single]
      ring
  exact congrFun heq z
def fRF (ab cd : d.agP) : 𝓢(E, ℝ) :=
  cI2 d L a (L.aHt a) (Subset.refl _)
    (a3c d.fields d.charts
      (fun y => cus g d.fields y ab cd) ∘ (L.chart a).symm)
    (euL a.val.1.val
      (ilz d.fields d.charts
        (fRG d.fields g ab cd)))
def fRH (ab cd : d.agP) (r : Fin d.ai1) : 𝓢(E, ℝ) :=
  cI2 d L a (L.aHt a) (Subset.refl _)
    (fun x => -2 * ae1 (d.fields r)
      (fun y => cus g d.fields y ab cd) ((L.chart a).symm x))
    (contDiffOn_const.mul (euL a.val.1.val
      (bPK (fRG d.fields g ab cd)
        (d.fields r))))
theorem lAH (ab cd : d.agP) :
    tsupport (fRF d L a ab cd) ⊆ tsupport (L.aHt a) :=
  gBL d L a _ _ _ _
theorem ilA (ab cd : d.agP)
    (r : Fin d.ai1) :
    tsupport (fRH d L a ab cd r) ⊆ tsupport (L.aHt a) :=
  gBL d L a _ _ _ _
theorem vXp (ab : d.agP) (z : d.Form) :
    L.aVO a (d.bvV ab z) =
      (∑ cd : d.agP, cBj d L a (fRF d L a ab cd)
        (d.aTD cd (d.inclusion z))) +
      ∑ cd : d.agP, ∑ r : Fin d.ai1,
        cBj d L a (fRH d L a ab cd r)
          (d.dC3 r cd z) := by
  let V (cd : d.agP) (w : d.Form) :=
    cBj d L a (fRF d L a ab cd)
      (d.aTD cd (d.inclusion w))
  let D (cd : d.agP) (r : Fin d.ai1) (w : d.Form) :=
    cBj d L a (fRH d L a ab cd r)
      (d.dC3 r cd w)
  have heq : (fun w : d.Form => L.aVO a (d.bvV ab w)) =
      fun w => (∑ cd, V cd w) + ∑ cd, ∑ r, D cd r w := by
    apply (fRE d.fields d.charts.measure).equalizer
      ((L.aVO a).continuous.comp (d.bvV ab).continuous)
    · apply Continuous.add
      · apply continuous_finset_sum
        intro cd _
        exact (cBj d L a _).continuous.comp
          ((d.aTD cd).continuous.comp d.inclusion.continuous)
      · apply continuous_finset_sum
        intro cd _
        apply continuous_finset_sum
        intro r _
        exact (cBj d L a _).continuous.comp (d.dC3 r cd).continuous
    funext h
    let w := bkY d.fields d.charts.measure h
    let p : M → ℝ := fun x => d9O d.fields d.charts g x
      (probes d.fields h x) (cSd d.fields h x) ab
    have hp : MemLp p 2 d.charts.measure :=
      (Lp.memLp (d.bvV ab w)).ae_eq (d.gBM ab h)
    have bHP : d.bvV ab w = hp.toLp p := by
      apply Lp.ext
      exact (d.gBM ab h).trans hp.coeFn_toLp.symm
    have hloc := L.lAI a hp
    rw [← bHP] at hloc
    have hV (cd : d.agP) : V cd w =ᵐ[volume] fun x =>
        fRF d L a ab cd x * aps d.fields h cd ((L.chart a).symm x) :=
      lAJ d L a _ (lAH d L a ab cd) cd h
    have hD (cd : d.agP) (r : Fin d.ai1) : D cd r w =ᵐ[volume] fun x =>
        fRH d L a ab cd r x *
          ae1 (d.fields r) (aps d.fields h cd) ((L.chart a).symm x) :=
      lAG d L a _
        (ilA d L a ab cd r) r cd h
    change L.aVO a (d.bvV ab w) =
      (∑ cd, V cd w) + ∑ cd, ∑ r, D cd r w
    apply Lp.ext
    filter_upwards [hloc, ae_all_iff.mpr hV,
      ae_all_iff.mpr (fun cd => ae_all_iff.mpr (hD cd)),
      Lp.coeFn_add (∑ cd, V cd w) (∑ cd, ∑ r, D cd r w),
      Lp.coeFn_fun_finsetSum Finset.univ (fun cd => V cd w),
      Lp.coeFn_fun_finsetSum Finset.univ (fun cd => ∑ r, D cd r w),
      ae_all_iff.mpr (fun cd => Lp.coeFn_fun_finsetSum Finset.univ (fun r => D cd r w))]
      with x hleft hvalue aYO hadd vXq dPq lAK
    rw [hleft, hadd, Pi.add_apply, vXq, dPq]
    simp_rw [lAK, hvalue, aYO]
    dsimp only [p, fRF, fRH,
      gBK, Function.comp_apply, d9O]
    have doP (cd : d.agP) :
        (probes d.fields h ((L.chart a).symm x)).ofLp cd =
          aps d.fields h cd ((L.chart a).symm x) := rfl
    have vXr (r : Fin d.ai1) (cd : d.agP) :
        (cSd d.fields h ((L.chart a).symm x)).ofLp (r, cd) =
          ae1 (d.fields r) (aps d.fields h cd)
            ((L.chart a).symm x) := rfl
    simp only [doP, vXr, mul_sub, mul_add, Finset.mul_sum,
      mul_assoc, mul_neg, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  exact congrFun heq z
theorem vXs
    (L' : aXl d.charts) (b : L'.patches)
    (hcenter : b.val.1 = a.val.1)
    (hone : ∀ x ∈ tsupport (L.aHt a), L'.aHt b x = 1)
    (ab : d.agP) (z : d.Form) :
    bvV d L a ab z =
      ((∑ cd : d.agP, axn (fRF d L a ab cd)
          (d.bOF L' b cd z)) +
        ∑ cd : d.agP, ∑ r : Fin d.ai1, ∑ j : Fin n,
          axn (cI2 d L a
            (fRH d L a ab cd r)
            (ilA d L a ab cd r)
            (fun x => af5 a.val.1.val (d.fields r) x j)
            (dSG a.val.1.val (d.fields r) j))
            (d.bOG L' b cd j z)) +
      axn (d9P d L a) (d.bOF L' b ab z) +
      ∑ r : Fin d.ai1, ∑ j : Fin n,
        axn (cI2 d L a (dSK d L a r)
          (gBN d L a r)
          (fun x => af5 a.val.1.val (d.fields r) x j)
          (dSG a.val.1.val (d.fields r) j))
          (d.bOG L' b ab j z) := by
  simp only [jIs.bvV,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply]
  rw [vXp]
  simp_rw [o6G d L a L' b hcenter _
    (lAH d L a ab _) (fun x hx => hone x
      (lAH d L a ab _ hx)),
    o6H d L a L' b hcenter _
      (ilA d L a ab _ _)
      (fun x hx => hone x (ilA d L a ab _ _ hx))]
  rw [o6G d L a L' b hcenter _ (jIw d L a)
    (fun x hx => hone x (jIw d L a hx))]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  exact o6H d L a L' b hcenter _
    (gBN d L a r)
    (fun x hx => hone x (gBN d L a r hx)) r ab z
abbrev jIx :=
  d.agP ⊕ (d.agP × Fin d.ai1 × Fin n) ⊕
    Unit ⊕ (Fin d.ai1 × Fin n) ⊕ (Fin n × Fin n)
def jIy (A : Fin n → Fin n → 𝓢(E, ℝ)) (ab : d.agP) :
    jIx d → bjk n
  | .inl cd => .term (fRF d L a ab cd) []
  | .inr (.inl (cd, r, j)) => .term
      (cI2 d L a (fRH d L a ab cd r)
        (ilA d L a ab cd r)
        (fun x => af5 a.val.1.val (d.fields r) x j)
        (dSG a.val.1.val (d.fields r) j)) [j]
  | .inr (.inr (.inl _)) => .term (d9P d L a) []
  | .inr (.inr (.inr (.inl (r, j)))) => .term
      (cI2 d L a (dSK d L a r)
        (gBN d L a r)
        (fun x => af5 a.val.1.val (d.fields r) x j)
        (dSG a.val.1.val (d.fields r) j)) [j]
  | .inr (.inr (.inr (.inr (i, j)))) =>
      .term (-(∂_{EuclideanSpace.single j (1 : ℝ)} (A i j))) [i]
theorem vXt (A : Fin n → Fin n → 𝓢(E, ℝ)) (ab : d.agP)
    (c : jIx d) : (jIy d L a A ab c).c1O 1 := by
  rcases c with cd | (cd | (c | (r | ij))) <;>
    simp only [jIy, bjk.c1O, List.length_nil,
      List.length_cons] <;> omega
def o6J (ab : d.agP)
    (Q : d.agP → List (Fin n) → ahl n)
    (q : List (Fin n) → ahl n) : jIx d → List (Fin n) → ahl n
  | .inl cd => Q cd
  | .inr (.inl (cd, _, _)) => Q cd
  | .inr (.inr (.inl _)) => Q ab
  | .inr (.inr (.inr (.inl _))) => Q ab
  | .inr (.inr (.inr (.inr _))) => q
def ilB (A : Fin n → Fin n → 𝓢(E, ℝ)) (ab : d.agP)
    (B : List (Fin n) → ahl n)
    (Q : d.agP → List (Fin n) → ahl n)
    (q : List (Fin n) → ahl n) : List (Fin n) → ahl n :=
  lAL B (o6J d ab Q q) (jIy d L a A ab)
theorem vXu
    (A : Fin n → Fin n → 𝓢(E, ℝ)) (ab : d.agP)
    (B : List (Fin n) → ahl n)
    (Q : d.agP → List (Fin n) → ahl n)
    (q : List (Fin n) → ahl n) {s : ℕ}
    (hB : btJ B s)
    (hQ : ∀ cd, btJ (Q cd) (s + 1))
    (hq : btJ q (s + 1)) :
    btJ (ilB d L a A ab B Q q) s := by
  apply vXv _ _ _ hB _
    (vXt d L a A ab)
  intro c
  rcases c with cd | (cd | (c | (r | ij)))
  · exact hQ cd
  · exact hQ cd.1
  · exact hQ ab
  · exact hQ ab
  · exact hq
theorem vXw
    (L' : aXl d.charts) (b : L'.patches)
    (hcenter : b.val.1 = a.val.1)
    (hone : ∀ x ∈ tsupport (L.aHt a), L'.aHt b x = 1)
    (A : Fin n → Fin n → 𝓢(E, ℝ)) (ab : d.agP)
    (v : d.Value) (z : d.Form)
    (B : List (Fin n) → ahl n)
    (Q : d.agP → List (Fin n) → ahl n)
    (q : List (Fin n) → ahl n)
    (hB : B [] = L.aVO a (d.aTD ab v))
    (hQ0 : ∀ cd, Q cd [] = d.bOF L' b cd z)
    (hQ1 : ∀ cd j, Q cd [j] = d.bOG L' b cd j z)
    (hq1 : ∀ i, q [i] = d.bOG L a ab i z) :
    ilB d L a A ab B Q q [] =
      fRI.gBO d L a A ab v z := by
  have hneg (θ : 𝓢(E, ℝ)) (f : ahl n) :
      axn (-θ) f = -(axn θ f) := by
    apply Lp.ext
    filter_upwards [bqu (-θ) f, bqu θ f,
      Lp.coeFn_neg (axn θ f)] with x hn hp hm
    rw [hn, hm, Pi.neg_apply, hp]
    simp only [SchwartzMap.neg_apply, neg_mul]
  rw [ilB, vXx,
    fRI.gBO,
    vXs d L a L' b hcenter hone]
  simp only [jIx, Fintype.sum_sum_type, Fintype.sum_prod_type,
    jIy, o6J, bjk.eval, Fintype.sum_unique,
    hB, hQ0, hQ1, hq1, hneg, Finset.sum_neg_distrib]
  abel
theorem o6K (ab : d.agP) (z : d.Form) (i : Fin n) :
    a2R (d.bOF L a ab z)
      (d.bOG L a ab i z) (EuclideanSpace.single i (1 : ℝ)) := by
  intro φ
  have h := o6L d L a ab z i φ
  simp only [PiLp.basisFun_apply] at h
  linarith
theorem lAM
    (ab : d.agP) (z : d.Form) (q : List (Fin n) → ahl n) {s : ℕ}
    (hq : btJ q (s + 1))
    (hzero : q [] = d.bOF L a ab z) (i : Fin n) :
    q [i] = d.bOG L a ab i z := by
  have h := hq [] (by simp) i
  rw [hzero] at h
  exact h.unique (o6K d L a ab z i)
theorem vXy (ab : d.agP) (z : d.Form) :
    ∀ᵐ x ∂volume, x ∉ tsupport (L.aHt a) → d.bOF L a ab z x = 0 := by
  filter_upwards [L.jIp a (d.aTD ab (d.inclusion z))]
    with x hx hnot
  change L.aVO a (d.aTD ab (d.inclusion z)) x = 0
  rw [hx, image_eq_zero_of_notMem_tsupport hnot, zero_mul]
theorem vXz
    (L' : aXl d.charts) (b : L'.patches)
    (hcenter : b.val.1 = a.val.1)
    (hone : ∀ x ∈ tsupport (L.aHt a), L'.aHt b x = 1)
    (A : Fin n → Fin n → 𝓢(E, ℝ)) (ab : d.agP)
    (v : d.Value) (z : d.Form)
    (B : List (Fin n) → ahl n)
    (Q : d.agP → List (Fin n) → ahl n)
    (q : List (Fin n) → ahl n) {s : ℕ}
    (hB : B [] = L.aVO a (d.aTD ab v))
    (hQ0 : ∀ cd, Q cd [] = d.bOF L' b cd z)
    (hQ : ∀ cd, btJ (Q cd) (s + 1))
    (hq0 : q [] = d.bOF L a ab z)
    (hq : btJ q (s + 1)) :
    ilB d L a A ab B Q q [] =
      fRI.gBO d L a A ab v z :=
  vXw d L a L' b hcenter hone A ab v z B Q q hB hQ0
    (fun cd => lAM d L' b cd z (Q cd)
      (hQ cd) (hQ0 cd))
    (lAM d L a ab z q hq hq0)
theorem vXA
    (ab : d.agP) (z : d.Form) (v : d.Value)
    (hgen : d.euM (d.inclusion z) v) (s : ℕ)
    (nW : ∀ (L' : aXl d.charts) (b : L'.patches)
      (cd : d.agP), ∃ q : List (Fin n) → ahl n,
        q [] = d.bOF L' b cd z ∧ btJ q (s + 1))
    (himage : ∃ B : List (Fin n) → ahl n,
      B [] = L.aVO a (d.aTD ab v) ∧ btJ B s) :
    ∃ q : List (Fin n) → ahl n,
      q [] = d.bOF L a ab z ∧ btJ q (s + 2) := by
  classical
  obtain ⟨L', b, hcenter, hone⟩ := vXl d L a
  choose Q hQ0 hQ using nW L' b
  obtain ⟨q, hq0, hq⟩ := nW L a ab
  obtain ⟨B, hB0, hB⟩ := himage
  obtain ⟨r, hr, h2U, ell, aZT, A, hA, hell⟩ :=
    fRI.vXB d L a
  obtain ⟨C, hC, hAC⟩ :=
    fJC.vXC A
  obtain ⟨z', hz', _, heq⟩ :=
    fRI.vXD d L a
      hr h2U A hA hgen
  have hzz : z' = z := d.inclusion_injective hz'
  subst z'
  let G := ilB d L a A ab B Q q
  have hG : btJ G s :=
    vXu d L a A ab B Q q hB hQ hq
  have hG0 : G [] = fRI.gBO d L a A ab v z :=
    vXz d L a L' b hcenter hone A ab v z
      B Q q hB0 hQ0 hQ hq0 hq
  have hq1 (i : Fin n) : q [i] = d.bOG L a ab i z :=
    lAM d L a ab z q hq hq0 i
  have hD (i : Fin n) : a2R (q []) (q [i])
      (EuclideanSpace.single i (1 : ℝ)) := hq [] (by simp) i
  have hsupport : ∀ᵐ x ∂volume, x ∉ tsupport (L.aHt a) → q [] x = 0 := by
    rw [hq0]
    exact vXy d L a ab z
  have wD : cthickening (3 * (r / 2)) (tsupport (L.aHt a)) ⊆
      cthickening (r + r) (tsupport (L.aHt a)) :=
    cthickening_mono (by linarith) _
  have hdiv : gBP A (fun i => q [i]) (G [])
      (cthickening (3 * (r / 2)) (tsupport (L.aHt a))) := by
    intro φ hφ hφK
    simp_rw [hq1, hG0]
    exact heq ab φ hφ (hφK.trans wD)
  obtain ⟨q', ilC, _, hq', _⟩ := vXE
    (q []) (fun i => q [i]) hD (jIz d L a) hsupport A
    (by positivity : 0 < r / 2) aZT hC
    (fun x hx => hell x (wD hx)) hAC G hdiv s hG
  exact ⟨q', ilC.trans hq0, hq'⟩
theorem lAN (k l : ℕ) (x : amv.State d.awV) :
    d.baR (k + l) x =
      d.baR k (amv.aIe d.ale l x) := by
  change d.bfT.repr.symm (amv.aIe d.ale
    (k + l) x) = d.bfT.repr.symm (amv.aIe
      d.ale k (amv.aIe d.ale l x))
  rw [amv.ilb]
  rfl
theorem o6M (k : ℕ) (x : amv.State d.awV) :
    ∃ z : d.Form, d.inclusion z = (d.baR (k + 1) x : d.Value) := by
  let B : HilbertBasis d.awV ℝ d.d9Q := by
    apply c1P.gBQ
      (V := ↥d.bXn) (H := ↥d.bC4) d.bXo
    · exact d.eRH
    · exact d.fjk
    · exact d.o6N
  let z : d.d9Q :=
    B.repr.symm (amv.aIe d.ale k x)
  have h : d.baR (k + 1) x = d.bXo z := by
    calc
      d.baR (k + 1) x =
          d.baR 1 (amv.aIe d.ale k x) := by
        simpa only [Nat.add_comm k 1] using lAN d 1 k x
      _ = d.bXo z := by
        apply c1P.vXF
          (V := ↥d.bXn) (H := ↥d.bC4) d.bXo
        all_goals first
          | exact d.eRH
          | exact d.fjk
          | exact d.o6N
          | exact d.gBR
  exact ⟨(z : d.Form), (congrArg (fun v : d.cI3 => (v : d.Value)) h).symm⟩
theorem vXG (k : ℕ)
    (x : amv.State d.awV) :
    d.euM (d.baR (k + 2) x : d.Value)
      ((d.baR k x : d.Value) - (d.baR (k + 2) x : d.Value)) := by
  have h : d.baR (k + 2) x =
      d.fRJ (d.baR k x) := by
    rw [Nat.add_comm k 2, lAN]
    apply c1P.vXH
      (V := ↥d.bXn) (H := ↥d.bC4) d.bXo
    all_goals first
      | exact d.eRH
      | exact d.fjk
      | exact d.gBR
  have hs : d.ilD (d.baR (k + 2) x)
      (d.baR k x - d.baR (k + 2) x) := by
    change d.fRJ (d.baR (k + 2) x +
      (d.baR k x - d.baR (k + 2) x)) = _
    rw [show d.baR (k + 2) x +
      (d.baR k x - d.baR (k + 2) x) =
        d.baR k x by abel]
    exact h.symm
  exact (d.o6O (d.baR (k + 2) x)
    (d.baR k x - d.baR (k + 2) x)).mp hs
theorem jIq (k : ℕ) :
    ∀ (L : aXl d.charts) (a : L.patches) (ab : d.agP)
      (x : amv.State d.awV),
      ∃ q : List (Fin n) → ahl n,
        q [] = L.aVO a
          (d.aTD ab (d.baR k x : d.Value)) ∧
          btJ q k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    intro L a ab x
    refine ⟨fun _ => L.aVO a
      (d.aTD ab (d.baR 0 x : d.Value)), rfl, ?_⟩
    intro w hw
    omega
  | one =>
    intro L a ab x
    obtain ⟨z, hz⟩ := o6M d 0 x
    let q : List (Fin n) → ahl n
      | [] => d.bOF L a ab z
      | i :: _ => d.bOG L a ab i z
    refine ⟨q, ?_, ?_⟩
    · change L.aVO a (d.aTD ab (d.inclusion z)) = _
      rw [hz]
    · intro w hw i
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst w
      exact o6K d L a ab z i
  | more k ih ih1 =>
    intro L a ab x
    obtain ⟨z, hz⟩ := o6M d (k + 1) x
    have hstep : d.baR (k + 1)
        (amv.aIe d.ale 1 x) =
        d.baR (k + 2) x :=
      (lAN d (k + 1) 1 x).symm
    have nW (L' : aXl d.charts) (b : L'.patches)
        (cd : d.agP) : ∃ q : List (Fin n) → ahl n,
          q [] = d.bOF L' b cd z ∧ btJ q (k + 1) := by
      obtain ⟨q, hq0, hq⟩ := ih1 L' b cd (amv.aIe d.ale 1 x)
      refine ⟨q, ?_, hq⟩
      change q [] = L'.aVO b (d.aTD cd (d.inclusion z))
      rw [hz]
      simpa only [hstep] using hq0
    let v : d.Value := (d.baR k x : d.Value) -
      (d.baR (k + 2) x : d.Value)
    have hgen : d.euM (d.inclusion z) v := by
      rw [hz]
      exact vXG d k x
    obtain ⟨R, hR0, hR⟩ := ih L a ab x
    obtain ⟨q, hq0, hq⟩ := nW L a ab
    have himage : ∃ B : List (Fin n) → ahl n,
        B [] = L.aVO a (d.aTD ab v) ∧ btJ B k := by
      refine ⟨fun w => R w - q w, ?_, hR.sub (hq.mono (by omega))⟩
      change R [] - q [] = _
      rw [hR0, hq0]
      change L.aVO a (d.aTD ab (d.baR k x : d.Value)) -
        L.aVO a (d.aTD ab (d.inclusion z)) = _
      rw [hz]
      simp only [v, map_sub]
    obtain ⟨q', ilC, hq'⟩ := vXA d L a ab z v hgen k nW himage
    refine ⟨q', ?_, hq'⟩
    change q' [] = L.aVO a
      (d.aTD ab (d.baR (k + 2) x : d.Value))
    rw [← hz]
    exact ilC
def fRC (ab : d.agP) (k : ℕ) :
    amv.State d.awV →L[ℝ] ahl n :=
  (L.aVO a).comp ((d.aTD ab).comp
    (d.bC4.subtypeL.comp (d.baR k)))
theorem o6P (ab : d.agP) (k : ℕ)
    (w : List (Fin n)) (hw : w.length ≤ k) :
    ∃ D : amv.State d.awV →L[ℝ] ahl n,
      ∀ x (φ : 𝓢(E, ℝ)), inner ℝ (D x) (φ.toLp 2 volume) =
        (-1 : ℝ) ^ w.length * inner ℝ (fRC d L a ab k x)
          ((bFo.a3b w.reverse φ).toLp 2 volume) := by
  apply bFo.vWR
    (fRC d L a ab k) w
  intro x
  obtain ⟨q, hq0, hq⟩ := jIq d k L a ab x
  refine ⟨q w, ?_⟩
  intro φ
  have hzero : q [] = fRC d L a ab k x := by
    change q [] = L.aVO a
      (d.aTD ab (d.baR k x : d.Value))
    exact hq0
  simpa only [hzero] using bFo.o6x q k hq w hw φ
def d9L (ab : d.agP) (k : ℕ)
    (w : List (Fin n)) (hw : w.length ≤ k) :
    amv.State d.awV →L[ℝ] ahl n :=
  (o6P d L a ab k w hw).choose
theorem vXI (ab : d.agP) (k : ℕ)
    (w : List (Fin n)) (hw : w.length ≤ k)
    (x : amv.State d.awV) (φ : 𝓢(E, ℝ)) :
    inner ℝ (d9L d L a ab k w hw x) (φ.toLp 2 volume) =
      (-1 : ℝ) ^ w.length * inner ℝ (fRC d L a ab k x)
        ((bFo.a3b w.reverse φ).toLp 2 volume) :=
  (o6P d L a ab k w hw).choose_spec x φ
theorem jIi (ab : d.agP) (k : ℕ)
    (w : List (Fin n)) (hw : w.length ≤ k)
    (x : amv.State d.awV) (q : List (Fin n) → ahl n)
    (hq0 : q [] = fRC d L a ab k x) (hq : btJ q k) :
    d9L d L a ab k w hw x = q w := by
  apply (SchwartzMap.denseRange_toLpCLM (F := ℝ)
    (μ := (volume : Measure E)) (by norm_num : (2 : ENNReal) ≠ ⊤)).eq_of_inner_left ℝ
  intro φ
  simp only [SchwartzMap.toLpCLM_apply]
  rw [vXI,
    bFo.o6x q k hq w hw φ, hq0]
end PoincareMT.lAu
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
open Set Topology Filter
universe u
namespace PoincareMT.bY
variable {N : Type u} [Qb N]
  [Qd (Qa ℝ (Fin 3)) N] [Qe (𝓡 3) ∞ N]
  [T2Space N] [SecondCountableTopology N]
theorem uRq [CompactSpace N]
    {T : ℝ} (hT : 0 < T) (F : bY 3 N (Set.Icc 0 T))
    (oC : (F.connection 0).ahW) :
    ∀ t ∈ Set.Icc 0 T, (F.connection t).ahW := by
  exact aaH.uYY hT F oC
theorem uRs [CompactSpace N]
    {T : ℝ} (hT : 0 < T) (F : bY 3 N (Set.Icc 0 T))
    (oC : (F.connection 0).bKS) :
    ∀ t ∈ Set.Icc 0 T, (F.connection t).bKS := by
  exact aaH.uY0 hT F oC
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem oI6 [Qh N]
    {T : ℝ} (hT : 0 < T) (F : bY 3 N (Set.Icc 0 T))
    (hsec : ∀ t ∈ Set.Icc 0 T, (F.connection t).ahW)
    (p : N) (hzero : (F.connection T).aF p = 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : N, (F.connection t).iQ x = 0 := by
  let f : ℝ → N → ℝ := fun t x ↦ (F.connection t).aF x
  let v : ℝ → N → ℝ := fun t x ↦
    (F.connection t).laplacian (F.connection t).aF x +
      2 * (F.connection t).z6 x
  have hc : Ql (Function.uncurry f) (Icc 0 T ×ˢ univ) :=
    F.bAa.continuousOn
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) (x : N) :
      Qp (fun s ↦ f s x) (v t x) (Icc 0 T) t :=
    F.dQG t ht x
  have hsmooth (t : ℝ) (ht : t ∈ Icc 0 T) :
      Qi (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f t) := F.atH t ht
  have hnonneg (t : ℝ) (ht : t ∈ Icc 0 T) (x : N) : 0 ≤ f t x :=
    aaH.ffU (F.connection t) x (hsec t ht x)
  have aoC (t : ℝ) (x : N) : (F.connection t).laplacian (f t) x ≤ v t x := by
    have hnorm : 0 ≤ (F.connection t).z6 x := by
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    dsimp [f, v]
    linarith
  have aeP (s : ℝ) (hs : s ∈ Ico 0 T) (x : N) : f s x = 0 := by
    apply le_antisymm ?_ (hnonneg s ⟨hs.1, hs.2.le⟩ x)
    by_contra hnot
    have mo : 0 < f s x := lt_of_not_ge hnot
    have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc hs.1 le_rfl
    have yP := aaH.ljt hs.2 F hsub f v
      (hc.mono (prod_mono hsub Subset.rfl))
      (fun t ht y ↦ (hd t (hsub ht) y).mono hsub)
      (fun t ht ↦ hsmooth t (hsub ht))
      (fun t ht y ↦ hnonneg t (hsub ht) y)
      (fun t _ y ↦ aoC t y) x mo p
    change 0 < (F.connection T).aF p at yP
    rw [hzero] at yP
    exact (lt_irrefl 0) yP
  intro t ht x
  have uY1 : EqOn (fun s ↦ f s x) (fun _ ↦ (0 : ℝ)) (Ico 0 T) :=
    fun s hs ↦ aeP s hs x
  have hY4 : Ql (fun s ↦ f s x) (Icc 0 T) :=
    (F.gws x).continuousOn
  have uY2 : EqOn (fun s ↦ f s x) (fun _ ↦ (0 : ℝ)) (Icc 0 T) :=
    uY1.of_subset_closure hY4 continuousOn_const Ico_subset_Icc_self
      (by rw [closure_Ico hT.ne])
  exact aaH.uYR
    (F.connection t) x (hsec t ht x) (uY2 ht)
end PoincareMT.bY
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle BigOperators
namespace PoincareMT
universe u
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qf M] [Qg M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qh M]
structure dro where
  metric : RiemannianMetric n M
  connection : aO metric
  complete : mC metric
  potential : M → ℝ
  tau : ℝ
  ai5 : 0 < tau
  dVB : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ potential
  jgK : ∀ x (u v : Qc (𝓡 n) x),
    connection.k8 potential x u v = (1 / (2 * tau)) * metric.inner x u v
  gradient_eq : ∀ x,
    potential x = tau * metric.inner x (connection.gradient potential x)
      (connection.gradient potential x)
  flat : ∀ x, connection.iQ x = 0
namespace dro
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem qhV (S : dro (n := n) (M := M))
    (x : M) (v : Qc (𝓡 n) x) :
    S.metric.cV x v ^ 2 = S.metric.inner x v v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨S.metric.toRiemannianMetric⟩
  change Real.sqrt (S.metric.inner x v v) ^ 2 = _
  exact Real.sq_sqrt (by
    by_cases hv : v = 0
    · simp [hv]
    · exact (S.metric.pos x v hv).le)
private theorem qhW
    (S : dro (n := n) (M := M)) (p : M)
    (v : Qa ℝ (Fin n)) (t : ℝ) :
    S.metric.inner (S.metric.a5c S.complete p v t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (S.metric.a5c S.complete p v) t 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (S.metric.a5c S.complete p v) t 1) =
      S.metric.inner p v v := by
  let γ := S.metric.a5c S.complete p v
  have ow : S.metric.og γ univ :=
    (S.metric.b4y S.complete p v).1
  have oM : ∀ t, S.metric.cV (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) =
      S.metric.cV p v := by
    intro t
    have hconst := isOpen_univ.is_const_of_deriv_eq_zero
      (convex_univ : Convex ℝ (univ : Set ℝ)).isPreconnected
      (fun s _ => (ow.b8X (mem_univ s)).differentiableAt
        |>.differentiableWithinAt)
      (fun s _ => (ow.b8X (mem_univ s)).deriv)
      (mem_univ t) (mem_univ 0)
    rw [hconst]
    have hv := S.metric.jgQ S.complete p v
    change S.metric.cV (γ 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) = S.metric.cV p v
    rw [show γ = S.metric.a5c S.complete p v from rfl, hv]
    rw [(S.metric.b4y S.complete p v).2.1]
  rw [← qhV S, ← qhV S, oM]
private theorem zdM
    (S : dro (n := n) (M := M)) (p : M)
    (v : Qa ℝ (Fin n)) :
    deriv (S.potential ∘ S.metric.a5c S.complete p v) 0 =
      S.metric.inner p (S.connection.gradient S.potential p) v := by
  let γ := S.metric.a5c S.complete p v
  have zdN : Qi 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ :=
    PoincareMT.RiemannianMetric.gnR
      (S.metric.b4y S.complete p v).1
  have hγ : Qo 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ 0 := zdN 0
  have hcomp := congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n) (I'' := 𝓘(ℝ, ℝ)) 0
      ((S.dVB (γ 0)).mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)))
  rw [mfderiv_eq_fderiv] at hcomp
  change deriv (S.potential ∘ γ) 0 =
    mvfderiv (𝓡 n) S.potential (γ 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) at hcomp
  have abx := S.metric.jgQ S.complete p v
  have hp := (S.metric.b4y S.complete p v).2.1
  dsimp only [γ] at hcomp
  have dkS : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1 = v := by
    simpa only [γ] using abx
  rw [dkS, hp] at hcomp
  simpa only [← S.connection.aha] using hcomp
theorem mmy
    (S : dro (n := n) (M := M)) (p : M)
    (v : Qa ℝ (Fin n)) (t : ℝ) :
    S.potential (S.metric.a5c S.complete p v t) =
      S.potential p + t * S.metric.inner p
        (S.connection.gradient S.potential p) v +
        (t ^ 2 / 2) * (1 / (2 * S.tau)) * S.metric.inner p v v := by
  let γ := S.metric.a5c S.complete p v
  let φ := S.potential ∘ γ
  let a := (1 / (2 * S.tau)) * S.metric.inner p v v
  have ow : S.metric.og γ univ :=
    (S.metric.b4y S.complete p v).1
  have kJ (s : ℝ) : Qv (deriv φ) a s := by
    have h := S.connection.dMC
      isOpen_univ S.dVB.contMDiffOn ow (mem_univ s) (mem_univ _)
    rw [S.jgK] at h
    convert h using 1
    dsimp [a]
    rw [show γ = S.metric.a5c S.complete p v from rfl]
    rw [S.qhW p v s]
  have hq (s : ℝ) : deriv φ s = deriv φ 0 + a * s := by
    have hz (u : ℝ) : Qv (fun z : ℝ => deriv φ z - a * z) 0 u := by
      convert! (kJ u).sub ((hasDerivAt_id u).const_mul a) using 1
      simp
    have hconst := isOpen_univ.is_const_of_deriv_eq_zero
      (convex_univ : Convex ℝ (univ : Set ℝ)).isPreconnected
      (fun u _ => (hz u).differentiableAt.differentiableWithinAt)
      (fun u _ => (hz u).deriv) (mem_univ s) (mem_univ 0)
    have := congrArg (fun z : ℝ => z + a * s) hconst
    linarith
  have c8G : Qm ℝ ∞ φ :=
    contMDiff_iff_contDiff.mp
      (S.dVB.comp
        (PoincareMT.RiemannianMetric.gnR ow))
  have qhX : Differentiable ℝ φ := c8G.differentiable (by simp)
  have fO (s : ℝ) : Qv φ (deriv φ s) s := by
    exact (qhX s).hasDerivAt
  have am5 (s : ℝ) : Qv
      (fun u : ℝ => φ 0 + deriv φ 0 * u + a * u ^ 2 / 2)
      (deriv φ 0 + a * s) s := by
    convert! (((hasDerivAt_const s (φ 0)).add
      ((hasDerivAt_id s).const_mul (deriv φ 0))).add
      (((hasDerivAt_id s).pow 2).const_mul a |>.div_const 2)) using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have heq : φ t = φ 0 + deriv φ 0 * t + a * t ^ 2 / 2 := by
    exact isOpen_univ.eqOn_of_deriv_eq
      (convex_univ : Convex ℝ (univ : Set ℝ)).isPreconnected
      qhX.differentiableOn
      (fun u _ => (am5 u).differentiableAt.differentiableWithinAt)
      (fun u _ => (hq u).trans ((am5 u).deriv.symm))
      (mem_univ 0) (by simp) (mem_univ t)
  have hφ0 : φ 0 = S.potential p := by
    simp [φ, γ, (S.metric.b4y S.complete p v).2.1]
  rw [hφ0, S.zdM p v] at heq
  simpa [φ, a, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using heq
theorem zdO
    (S : dro (n := n) (M := M)) :
    ∃ p : M, S.potential p = 0 ∧ S.connection.gradient S.potential p = 0 := by
  classical
  let q : M := Classical.choice inferInstance
  by_cases hq : S.connection.gradient S.potential q = 0
  · refine ⟨q, ?_, hq⟩
    rw [S.gradient_eq, hq]
    simp
  let v : Qa ℝ (Fin n) := -(2 * S.tau) • S.connection.gradient S.potential q
  let p := S.metric.a5c S.complete q v 1
  have oA := S.mmy q v 1
  have zdP := S.gradient_eq q
  have hinner : S.metric.inner q (S.connection.gradient S.potential q)
      (S.connection.gradient S.potential q) = S.potential q / S.tau := by
    apply (eq_div_iff (ne_of_gt S.ai5)).2
    rw [zdP]
    ring
  have hzero : S.potential p = 0 := by
    change S.potential (S.metric.a5c S.complete q v 1) = 0
    rw [oA]
    simp only [v]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hinner]
    field_simp [ne_of_gt S.ai5]
    ring
  have oR : S.connection.gradient S.potential p = 0 := by
    rw [S.gradient_eq] at hzero
    have ckR : S.metric.inner p (S.connection.gradient S.potential p)
        (S.connection.gradient S.potential p) = 0 := by
      nlinarith [hzero, S.ai5]
    by_contra hne
    exact (ne_of_gt (S.metric.pos p _ hne)) ckR
  exact ⟨p, hzero, oR⟩
theorem qhY
    (S : dro (n := n) (M := M)) (p : M)
    (hp : S.potential p = 0) (f2f : S.connection.gradient S.potential p = 0)
    (v : Qa ℝ (Fin n)) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (S.metric.a5c S.complete p v) 1 1 =
      (2 * S.tau) • S.connection.gradient S.potential
        (S.metric.a5c S.complete p v 1) := by
  let γ := S.metric.a5c S.complete p v
  let q := γ 1
  let u := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1
  let G := S.connection.gradient S.potential q
  let a := S.metric.inner p v v
  have am5 : (S.potential ∘ γ) =
      fun t : ℝ => (t ^ 2 / 2) * (1 / (2 * S.tau)) * a := by
    funext t
    simpa [γ, hp, f2f, a] using S.mmy p v t
  have hd : Qv (S.potential ∘ γ) (a / (2 * S.tau)) 1 := by
    rw [am5]
    convert! ((((hasDerivAt_id (1 : ℝ)).pow 2).div_const 2).mul_const
      (1 / (2 * S.tau))).mul_const a using 1 <;> norm_num <;> ring
  have hγ := (S.metric.b4y S.complete p v).1
  have hc := congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n) (I'' := 𝓘(ℝ, ℝ)) 1
      ((S.dVB q).mdifferentiableAt (by simp))
      ((hγ.contMDiffAt (mem_univ 1)).mdifferentiableAt (by simp)))
  rw [mfderiv_eq_fderiv] at hc
  change deriv (S.potential ∘ γ) 1 = mvfderiv (𝓡 n) S.potential q u at hc
  rw [hd.deriv, ← S.connection.aha] at hc
  have hpair : (2 * S.tau) * S.metric.inner q G u = a := by
    have h := (div_eq_iff (mul_ne_zero (by norm_num) S.ai5.ne')).mp hc
    dsimp only [G]
    nlinarith [h]
  have oM : S.metric.inner q u u = a :=
    S.qhW p v 1
  have aQh : 4 * S.tau * S.potential q = a := by
    have h := congrFun am5 1
    change S.potential q = _ at h
    norm_num at h
    rw [h]
    field_simp [ne_of_gt S.ai5]
    ring
  have oR : S.potential q = S.tau * S.metric.inner q G G := S.gradient_eq q
  rw [oR] at aQh
  have hnorm : S.metric.inner q (u - (2 * S.tau) • G)
      (u - (2 * S.tau) • G) = 0 := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [S.metric.symm q u G, oM]
    nlinarith [hpair, aQh]
  have hz : u - (2 * S.tau) • G = 0 := by
    by_contra hne
    exact (ne_of_gt (S.metric.pos q _ hne)) hnorm
  exact sub_eq_zero.mp hz
private theorem qhZ
    (S : dro (n := n) (M := M)) (p : M)
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    let γ := S.metric.a5c S.complete p v
    HasDerivAt (fun s => extChartAt (𝓡 n) (γ t) (γ s))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) t := by
  dsimp only
  let γ := S.metric.a5c S.complete p v
  have hγ := ((S.metric.b4y S.complete p v).1.contMDiffAt
    (mem_univ t)).mdifferentiableAt (by simp)
  have hc := (contMDiffAt_extChartAt (I := 𝓡 n) (n := ∞) (x := γ t)).mdifferentiableAt
    (by simp)
  have hd := (hc.comp t hγ).differentiableAt.hasDerivAt
  have hchain := congrArg (fun A => A (1 : ℝ)) (mfderiv_comp t hc hγ)
  rw [mfderiv_eq_fderiv] at hchain
  simp only [mfderiv_extChartAt_self] at hchain
  exact hd.congr_deriv hchain
theorem zdQ
    (S : dro (n := n) (M := M)) (p : M)
    (hp : S.potential p = 0) (f2f : S.connection.gradient S.potential p = 0) :
    Function.Injective (S.metric.a91 S.complete p) := by
  intro v w hvw
  let γ := S.metric.a5c S.complete p v
  let η := S.metric.a5c S.complete p w
  have hγ := (S.metric.b4y S.complete p v).1
  have hη := (S.metric.b4y S.complete p w).1
  have hpos : γ 1 = η 1 := hvw
  have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1 =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η 1 1 := by
    rw [S.qhY p hp f2f v,
      S.qhY p hp f2f w]
    rw [show S.metric.a5c S.complete p v 1 =
      S.metric.a5c S.complete p w 1 from hpos]
  have zdR : Qv (fun t => extChartAt (𝓡 n) (γ 1) (γ t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1) 1 := by
    exact S.qhZ p v 1
  have zdS : Qv (fun t => extChartAt (𝓡 n) (γ 1) (η t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η 1 1) 1 := by
    rw [hpos]
    exact S.qhZ p w 1
  have acP := hγ.b4f hη
    (convex_univ : Convex ℝ (univ : Set ℝ)).isPreconnected
    (t₀ := 1) (mem_univ 1) (γ 1) (mem_extChartAt_source (γ 1)) hpos
    (zdR.deriv.trans (hv.trans zdS.deriv.symm))
  have hder := ((acP 0 (mem_univ 0)).fun_comp (extChartAt (𝓡 n) p)).deriv_eq
  exact ((S.metric.b4y S.complete p v).2.2.deriv.symm.trans
    hder).trans (S.metric.b4y S.complete p w).2.2.deriv
theorem zdT
    (S : dro (n := n) (M := M)) (p : M) :
    Function.Surjective (S.metric.a91 S.complete p) := by
  intro q
  obtain ⟨ε, hε, γ, hγ, hp, hq, _⟩ :=
    S.metric.bzJ S.complete p q
  have hzero : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have lC := (hγ.aQV hzero p
    (by rw [hp]; exact mem_extChartAt_source p)).1
  refine ⟨deriv (fun t => extChartAt (𝓡 n) p (γ t)) 0, ?_⟩
  rw [S.metric.hK7 S.complete p _
    (fun t ht => hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩) hp lC]
  exact hq
theorem zdU
    (S : dro (n := n) (M := M))
    (e : Qx (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (hinner : ∀ (x : Qa ℝ (Fin n))
      (u v : Qc (𝓡 n) x),
      (RiemannianMetric.aFI n).inner x u v =
        S.metric.inner (e x)
          (mfderiv (𝓡 n) (𝓡 n) e x u)
          (mfderiv (𝓡 n) (𝓡 n) e x v))
    (aoS : ∀ x : Qa ℝ (Fin n),
      S.potential (e x) = ‖x‖ ^ 2 / (4 * S.tau)) :
    ∫ y, S.tau ^ (-(n : ℝ) / 2) * Real.exp (-S.potential y)
        ∂S.metric.e6 = (4 * Real.pi) ^ ((n : ℝ) / 2) := by
  let gE := RiemannianMetric.aFI n
  have hed : ∀ x y, S.metric.edist (e x) (e y) = gE.edist x y := by
    intro x y
    exact (RiemannianMetric.cN0 gE S.metric e hinner x y).symm
  let F : M → ℝ := fun y => S.tau ^ (-(n : ℝ) / 2) * Real.exp (-S.potential y)
  have aeF := RiemannianMetric.gkz
    gE S.metric (e : Qa ℝ (Fin n) ≃ M) hed F
  have hsource : (∫ x, F (e x) ∂gE.e6) = ∫ x, F (e x) := by
    rw [RiemannianMetric.d3F]
  calc
    (∫ y, F y ∂S.metric.e6) =
        ∫ x, F (e x) ∂gE.e6 := aeF.symm
    _ = ∫ x, F (e x) := hsource
    _ = (4 * Real.pi) ^ ((n : ℝ) / 2) := by
      simp_rw [F, aoS]
      rw [integral_const_mul]
      have kB : 0 < S.tau := S.ai5
      have hexp : (fun a : Qa ℝ (Fin n) =>
          Real.exp (-(‖a‖ ^ 2 / (4 * S.tau)))) =
          (fun a => Real.exp (-(1 / (4 * S.tau)) * ‖a‖ ^ 2)) := by
        funext a
        congr 1
        field_simp
      rw [hexp, GaussianFourier.integral_rexp_neg_mul_sq_norm
        (V := EuclideanSpace ℝ (Fin n))
        (by positivity : (0 : ℝ) < 1 / (4 * S.tau))]
      rw [show (-(n : ℝ) / 2) = -((n : ℝ) / 2) by ring]
      rw [Real.rpow_neg (by positivity)]
      field_simp [ne_of_gt kB]
      simp only [finrank_euclideanSpace, Fintype.card_fin]
      have hbase : Real.pi * 4 * S.tau = S.tau * (Real.pi * 4) := by ring
      rw [hbase, Real.mul_rpow (by positivity) (by positivity)]
theorem yDj
    (S : dro (n := n) (M := M)) :
    ∃ e : Qx (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞,
      (∀ (x : Qa ℝ (Fin n)) (u v : Qc (𝓡 n) x),
        (RiemannianMetric.aFI n).inner x u v =
          S.metric.inner (e x)
            (mfderiv (𝓡 n) (𝓡 n) e x u)
            (mfderiv (𝓡 n) (𝓡 n) e x v)) ∧
      (∀ x : Qa ℝ (Fin n),
        S.potential (e x) = ‖x‖ ^ 2 / (4 * S.tau)) ∧
      (∫ y, S.tau ^ (-(n : ℝ) / 2) * Real.exp (-S.potential y)
          ∂S.metric.e6) = (4 * Real.pi) ^ ((n : ℝ) / 2) := by
  classical
  obtain ⟨p, hp, f2f⟩ := S.zdO
  obtain ⟨L, _, hL, _⟩ :=
    S.metric.fGW
      S.complete p (show (0 : ℝ) < 1 by norm_num)
  let e := fun v => S.metric.a91 S.complete p (L v)
  obtain ⟨he, d7⟩ :=
    S.metric.zdV
      S.connection S.complete S.flat p L hL
  have hinj : Function.Injective e :=
    (S.zdQ p hp f2f).comp L.injective
  have hsurj : Function.Surjective e := (S.zdT p).comp L.surjective
  have hinner : ∀ (x : Qa ℝ (Fin n)) (u v : Qc (𝓡 n) x),
      S.metric.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x u)
        (mfderiv (𝓡 n) (𝓡 n) e x v) =
        (RiemannianMetric.aFI n).inner x u v := by
    intro x u v
    exact congrArg (fun B => B u v) (d7 x)
  have yQ : Qi (𝓡 n) (𝓡 n) ∞ (Function.invFun e) := by
    have h := (RiemannianMetric.aFI n).fE3
      S.metric he hinj hinner
    rwa [hsurj.range_eq, contMDiffOn_univ] at h
  let d : Qx (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞ :=
    { toFun := e
      invFun := Function.invFun e
      left_inv := Function.leftInverse_invFun hinj
      right_inv := Function.rightInverse_invFun hsurj
      contMDiff_toFun := he
      contMDiff_invFun := yQ }
  have qh0 : ∀ (x : Qa ℝ (Fin n)) (u v : Qc (𝓡 n) x),
      (RiemannianMetric.aFI n).inner x u v =
        S.metric.inner (d x) (mfderiv (𝓡 n) (𝓡 n) d x u)
          (mfderiv (𝓡 n) (𝓡 n) d x v) := fun x u v => (hinner x u v).symm
  have qh1 : ∀ x : Qa ℝ (Fin n),
      S.potential (d x) = ‖x‖ ^ 2 / (4 * S.tau) := by
    intro x
    have hframe : S.metric.inner p (L x) (L x) = ‖x‖ ^ 2 := by
      have h := hL x x
      rw [S.metric.bHH, real_inner_self_eq_norm_sq] at h
      exact h
    have h := S.mmy p (L x) 1
    change S.potential (S.metric.a5c S.complete p (L x) 1) = _
    rw [h, hp, f2f, hframe]
    simp only [map_zero, zero_apply, mul_zero, add_zero, zero_add, one_pow]
    ring
  exact ⟨d, qh0, qh1, S.zdU d qh0 qh1⟩
end dro
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qf M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
theorem gMT (S : akq n M) :
    Nonempty (apL S) := by
  have hf := S.a65
  obtain ⟨C, hC, aze⟩ := S.j3A
  obtain ⟨Φ, h0, hΦ, hadd, hs⟩ :=
    S.connection.mmi S.complete hf hC aze
  exact ⟨S.zcV hf Φ h0 hadd hs hΦ⟩
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.apL
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M] [CompactSpace M]
  {S : akq 3 M}
theorem zjr
    (hC : kD.{u}) (G : apL S)
    (m5 : ∀ x : M, ∀ v : Qc (𝓡 3) x, v ≠ 0 → 0 < S.connection.e4 x v v)
    {t : ℝ} (ht : t < 0) (y : M) :
    (G.flow.connection t).z6 y = (G.flow.connection t).aF y ^ 2 / 3 := by
  let D := G.flow.connection t
  have hD := hC.acO 3 M (G.flow.metric t) D
  have hRS (z : M) : 0 < S.connection.aF z :=
    S.connection.qjA
      (hC.acO 3 M S.metric S.connection) z (m5 z)
  have hR (z : M) : 0 < D.aF z := G.qjD hRS ht z
  have qjE (z : M) (v : Qc (𝓡 3) z) (hv : v ≠ 0) : 0 < D.e4 z v v := by
    obtain ⟨E⟩ := G.ccu t ht
    exact E.zjs (abs_pos.mpr ht.ne) S.connection D m5 z v hv
  obtain ⟨x, hmax, htime⟩ := G.zjt hC hRS ht
  have hlocal : IsLocalMax (fun z => D.z6 z / D.aF z ^ 2) x :=
    Filter.Eventually.of_forall (hmax t ht)
  have hineq := G.flow.zjb hC
    (show t ∈ interior (Set.Iio 0) by simpa only [interior_Iio, Set.mem_Iio] using ht) hR hlocal
  rw [htime] at hineq
  let b := (G.flow.metric t).orthonormalBasis x
  let Q := ∑ i, ∑ j, D.e4 x (b i) (b j) *
    (∑ a, ∑ c, D.jW x (b i) (b a) (b j) (b c) * D.e4 x (b a) (b c))
  have a2z : 0 ≤ D.aF x * Q - D.z6 x ^ 2 := by
    change 0 ≤ 4 * (Q - D.z6 x ^ 2 / D.aF x) /
      D.aF x ^ 2 at hineq
    have hnum := (le_div_iff₀ (sq_pos_of_pos (hR x))).mp hineq
    rw [zero_mul] at hnum
    have hQ := (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 4)).mp hnum
    have hmul := (div_le_iff₀ (hR x)).mp (sub_nonneg.mp hQ)
    nlinarith only [hmul]
  have hx := D.zjd hD x (qjE x) a2z
  have hqy := hmax t ht y
  change D.z6 y / D.aF y ^ 2 ≤
    D.z6 x / D.aF x ^ 2 at hqy
  rw [hx] at hqy
  have hqx : (D.aF x ^ 2 / 3) / D.aF x ^ 2 = (1 / 3 : ℝ) := by
    field_simp [(hR x).ne']
  rw [hqx] at hqy
  apply le_antisymm
  · have hu := (div_le_iff₀ (sq_pos_of_pos (hR y))).mp hqy
    linarith only [hu]
  · exact D.zje hD y (qjE y)
theorem zju
    (hC : kD.{u}) (G : apL S)
    (m5 : ∀ x : M, ∀ v : Qc (𝓡 3) x, v ≠ 0 → 0 < S.connection.e4 x v v)
    {t : ℝ} (ht : t < 0) (x : M) (u v : Qc (𝓡 3) x) :
    (G.flow.connection t).e4 x u v = ((G.flow.connection t).aF x / 3) *
      (G.flow.metric t).inner x u v :=
  (G.flow.connection t).zjf x
    (G.zjr hC m5 ht x) u v
theorem zjv
    (hC : kD.{u}) (G : apL S)
    (m5 : ∀ x : M, ∀ v : Qc (𝓡 3) x, v ≠ 0 → 0 < S.connection.e4 x v v) :
    Nonempty (cig G) := by
  refine ⟨⟨inferInstance, fun t ht => ?_⟩⟩
  apply (G.flow.connection t).p3p
    (hC.acO 3 M (G.flow.metric t) (G.flow.connection t))
    (G.zju hC m5 ht)
  apply G.qjD _ ht
  intro x
  exact S.connection.qjA
    (hC.acO 3 M S.metric S.connection) x (m5 x)
theorem qjy
    (hC : kD.{u}) (G : apL S) :
    Nonempty (cig G) :=
  G.zjv hC (G.zjw hC)
end PoincareMT.apL
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology InnerProductSpace BigOperators
noncomputable section
namespace PoincareMT.akq
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
private theorem zeb
    (S : akq 3 M) (x : M) :
    S.connection.aF x + S.connection.laplacian S.potential x = 3 / 2 := by
  let : Bundle.RiemannianBundle
      (Qc (𝓡 3) : M → Type _) := ⟨S.metric.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qc (𝓡 3) x) = 3 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 3)), finrank_euclideanSpace]
    simp
  unfold aO.aF aO.laplacian
  rw [← Finset.sum_add_distrib]
  simp_rw [S.bMT]
  have hnorm (i) : S.metric.inner x (S.metric.orthonormalBasis x i)
      (S.metric.orthonormalBasis x i) = 1 :=
    (S.metric.orthonormalBasis x).inner_eq_ite i i |>.trans (if_pos rfl)
  simp only [hnorm, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, hdim, nsmul_eq_mul, Nat.cast_ofNat]
  norm_num
theorem zec
    (S : akq 3 M) (x : M)
    (hQ : 0 < S.connection.aiZ S.potential x) :
    S.connection.a3M S.potential x =
      (1 - S.connection.aF x +
        S.connection.e4 x (S.connection.aGW S.potential x)
          (S.connection.aGW S.potential x)) /
        Real.sqrt (S.connection.aiZ S.potential x) := by
  have aJx := S.connection.jej S.a65 x hQ
  change S.connection.a3M S.potential x =
    (S.connection.laplacian S.potential x - S.connection.k8 S.potential x
      (S.connection.aGW S.potential x)
      (S.connection.aGW S.potential x)) /
        Real.sqrt (S.connection.aiZ S.potential x) at aJx
  have hN : S.metric.inner x
      (S.connection.aGW S.potential x)
      (S.connection.aGW S.potential x) = 1 := by
    unfold aO.aGW
    simp only [map_smul, smul_apply, smul_eq_mul]
    change (Real.sqrt (S.connection.aiZ S.potential x))⁻¹ *
      ((Real.sqrt (S.connection.aiZ S.potential x))⁻¹ *
        S.connection.aiZ S.potential x) = 1
    calc
      _ = S.connection.aiZ S.potential x /
          (Real.sqrt (S.connection.aiZ S.potential x)) ^ 2 := by ring
      _ = 1 := by rw [Real.sq_sqrt hQ.le, div_self hQ.ne']
  have adR := S.bMT x
    (S.connection.aGW S.potential x)
    (S.connection.aGW S.potential x)
  rw [hN, mul_one] at adR
  rw [aJx]
  congr 1
  linarith [zeb S x]
theorem zed
    (S : akq 3 M) (x : M)
    (hQ : 0 < S.connection.aiZ S.potential x) :
    S.connection.cFX S.potential x ≤
      (1 - S.connection.aF x +
        S.connection.e4 x (S.connection.aGW S.potential x)
          (S.connection.aGW S.potential x)) ^ 2 /
        S.connection.aiZ S.potential x := by
  have hle : S.connection.cFX S.potential x ≤
      (S.connection.a3M S.potential x) ^ 2 := by
    unfold aO.cFX
    exact sub_le_self _ (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _)
  rw [S.zec x hQ, div_pow,
    Real.sq_sqrt hQ.le] at hle
  exact hle
theorem zef
    (S : akq 3 M)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) S.potential x ≠ 0)
    (c : ℝ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu S.a65 U hreg 2 c
    letI := alx S.a65 U hreg 2 c
    ∀ (D' : aO
      (RiemannianMetric.arI S.a65 U hreg c S.metric))
      (z : akZ S.potential U c),
      let x := aai S.potential U c z
      let N := S.connection.aGW S.potential x
      D'.aF z ≤ S.connection.aF x -
        2 * S.connection.e4 x N N +
        (1 - S.connection.aF x + S.connection.e4 x N N) ^ 2 /
          S.connection.aiZ S.potential x := by
  intro D' z
  dsimp only
  rw [S.connection.jer S.metric
    S.a65 U hreg c D' z]
  have hQ : 0 < S.connection.aiZ S.potential
      (aai S.potential U c z) := by
    exact Real.sqrt_pos.mp
      ((S.metric.b8S S.potential
        (aai S.potential U c z)).mpr (hreg _ z.1.2))
  exact add_le_add_right (S.zed _ hQ) _
theorem zeg
    (S : akq 3 M)
    (hD : S.connection.adt)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) S.potential x ≠ 0)
    (c : ℝ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu S.a65 U hreg 2 c
    letI := alx S.a65 U hreg 2 c
    ∀ (D' : aO
      (RiemannianMetric.arI S.a65 U hreg c S.metric))
      (z : akZ S.potential U c),
      let x := aai S.potential U c z
      let N := S.connection.aGW S.potential x
      S.connection.aF x < 1 →
      1 - S.connection.aF x + S.connection.e4 x N N <
        S.connection.aiZ S.potential x →
      D'.aF z < 1 := by
  intro D' z
  dsimp only
  intro hR hnum
  let x := aai S.potential U c z
  let N := S.connection.aGW S.potential x
  have hle := S.zef U hreg c D' z
  have hQ : 0 < S.connection.aiZ S.potential x := by
    exact Real.sqrt_pos.mp
      ((S.metric.b8S S.potential x).mpr (hreg x z.1.2))
  have hb : 0 ≤ S.connection.e4 x N N :=
    (S.connection.aH9 hD x
      (S.cUe x) N).1
  have ha : 0 < 1 - S.connection.aF x +
      S.connection.e4 x N N := by linarith
  have hfrac :
      (1 - S.connection.aF x + S.connection.e4 x N N) ^ 2 /
          S.connection.aiZ S.potential x <
        1 - S.connection.aF x + S.connection.e4 x N N := by
    apply (div_lt_iff₀ hQ).2
    nlinarith [mul_pos ha (sub_pos.mpr hnum)]
  dsimp only at hle
  dsimp only [x, N] at hb hfrac
  linarith
theorem zeh
    (S : akq 3 M)
    (hD : S.connection.adt)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) S.potential x ≠ 0)
    (c : ℝ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu S.a65 U hreg 2 c
    letI := alx S.a65 U hreg 2 c
    ∀ (D' : aO
      (RiemannianMetric.arI S.a65 U hreg c S.metric))
      (z : akZ S.potential U c),
      S.connection.aF (aai S.potential U c z) < 1 →
      1 < S.connection.aiZ S.potential (aai S.potential U c z) →
      D'.aF z < 1 := by
  intro D' z hR hQ
  apply S.zeg hD U hreg c D' z hR
  let x := aai S.potential U c z
  have hQ0 : 0 < S.connection.aiZ S.potential x := lt_trans zero_lt_one hQ
  have hN : S.metric.inner x
      (S.connection.aGW S.potential x)
      (S.connection.aGW S.potential x) = 1 := by
    unfold aO.aGW
    simp only [map_smul, smul_apply, smul_eq_mul]
    change (Real.sqrt (S.connection.aiZ S.potential x))⁻¹ *
      ((Real.sqrt (S.connection.aiZ S.potential x))⁻¹ *
        S.connection.aiZ S.potential x) = 1
    calc
      _ = S.connection.aiZ S.potential x /
          (Real.sqrt (S.connection.aiZ S.potential x)) ^ 2 := by ring
      _ = 1 := by rw [Real.sq_sqrt hQ0.le, div_self hQ0.ne']
  have hb := (S.connection.aH9 hD x
    (S.cUe x) (S.connection.aGW S.potential x)).2
  rw [hN, mul_one] at hb
  dsimp only [x] at hb
  linarith
end PoincareMT.akq
end
end
section
noncomputable section
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [T3Space M] [Qh M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {D : aO g} {f : M → ℝ}
theorem zfq
    (hc : mC g) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hu : aJ6 D f) (hz : aIC D f)
    (hR : ∀ x, D.aF x = 1) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM hu x) 2 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM hu x) 2 0
    let h := arI hf (⊤ : Opens M)
      (fun x _ => awM hu x) 0 g
    Nonempty (aty f) ∧ ConnectedSpace (aty f) ∧
      CompactSpace (aty f) ∧ mC h ∧
      ∀ y, h.abj.aF y = 1 := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM hu x
  let := ahu hf (⊤ : Opens M) hreg 2 0
  let := alx hf (⊤ : Opens M) hreg 2 0
  let h := arI hf (⊤ : Opens M) hreg 0 g
  obtain ⟨hne, hconn, hcomplete, _⟩ := g97 hc hf hu hz
  let : ConnectedSpace (aty f) := hconn
  have hscalar (y : aty f) : h.abj.aF y = 1 :=
    (eI1 hf hu hz y).2.2.2.1.trans (hR _)
  have hcompact : CompactSpace (aty f) :=
    h.jnv h.abj hcomplete
      (by norm_num : (0 : ℝ) < 1 / 2) (fun y v => by
        rw [h.abj.dcv, hscalar])
  exact ⟨hne, hconn, hcompact, hcomplete, hscalar⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.akq
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
def bjD (S : akq 3 M) (q : M) : ℝ :=
  S.metric.cV q (S.connection.gradient S.potential q)
def bYa (S : akq 3 M) (q x : M) : ℝ :=
  (S.potential x - S.potential q) / S.bjD q
theorem qiD (S : akq 3 M) (q : M) :
    0 ≤ S.bjD q := Real.sqrt_nonneg _
theorem mmN (S : akq 3 M) (q : M) :
    S.bjD q ^ 2 = S.metric.inner q
      (S.connection.gradient S.potential q) (S.connection.gradient S.potential q) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨S.metric.toRiemannianMetric⟩
  change ‖S.connection.gradient S.potential q‖ ^ 2 =
    inner ℝ (S.connection.gradient S.potential q) (S.connection.gradient S.potential q)
  exact (real_inner_self_eq_norm_sq _).symm
@[simp] theorem zfS (S : akq 3 M) (q : M) :
    S.bYa q q = 0 := by simp [bYa]
theorem j3R (S : akq 3 M) (q : M) :
    Qi (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S.bYa q) := by
  change ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
    (fun x => (S.potential x - S.potential q) / S.bjD q)
  exact (S.a65.sub contMDiff_const).div_const (S.bjD q)
theorem qiE (S : akq 3 M) (q x : M) :
    S.connection.gradient (S.bYa q) x =
      (S.bjD q)⁻¹ • S.connection.gradient S.potential x := by
  apply (S.metric.akx x).injective
  ext v
  rw [S.connection.aha]
  have heq : S.bYa q = fun y =>
      (S.bjD q)⁻¹ * (S.potential y - S.potential q) := by
    funext y
    simp only [bYa, div_eq_mul_inv, mul_comm]
  rw [heq, bsq,
    mvfderiv_fun_sub ((S.a65 x).mdifferentiableAt (by simp))
      mdifferentiableAt_const]
  simp only [mvfderiv_const, sub_zero, map_smul, smul_apply, smul_eq_mul,
    S.connection.aha]
theorem zfw (S : akq 3 M)
    {q : M} (hq : 0 < S.bjD q) :
    S.metric.inner q (S.connection.gradient (S.bYa q) q)
      (S.connection.gradient (S.bYa q) q) = 1 := by
  simp only [S.qiE, map_smul, smul_apply,
    smul_eq_mul, ← S.mmN]
  field_simp [hq.ne']
theorem zfV (S : akq 3 M) (q x : M)
    (u v : Qc (𝓡 3) x) :
    S.connection.k8 (S.bYa q) x u v =
      (S.bjD q)⁻¹ * S.connection.k8 S.potential x u v := by
  have heq : S.bYa q = fun y =>
      (S.bjD q)⁻¹ * (-S.potential q + S.potential y) := by
    funext y
    simp only [bYa, div_eq_mul_inv]
    ring
  rw [heq, S.connection.ceg,
    S.connection.e82 (S.a65 x)]
theorem zfW (S : akq 3 M)
    (p : M) (q : ℕ → M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop) :
    Tendsto (fun k => S.potential (q k)) atTop atTop := by
  obtain ⟨C, hC, hbound⟩ := S.qh3 p
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [alQ.eventually_ge_atTop (8 * C + 8 * |B - S.potential p| + 1)]
    with k hk
  have hd : 0 ≤ (S.metric.edist p (q k)).toReal := ENNReal.toReal_nonneg
  have hCd : 0 ≤ (S.metric.edist p (q k)).toReal *
      ((S.metric.edist p (q k)).toReal - 8 * C) :=
    mul_nonneg hd (by linarith [abs_nonneg (B - S.potential p)])
  have hdd : 0 ≤ (S.metric.edist p (q k)).toReal *
      ((S.metric.edist p (q k)).toReal - 1) :=
    mul_nonneg hd (by linarith [abs_nonneg (B - S.potential p)])
  have ha := le_abs_self (B - S.potential p)
  have hb := hbound (q k)
  nlinarith
theorem zfT
    (S : akq 3 M) (hD : S.connection.adt)
    (p : M) (q : ℕ → M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop) :
    Tendsto (fun k => S.bjD (q k)) atTop atTop := by
  have hf := S.zfW p q alQ
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨a, ha⟩ := S.j3K hD ((max B 0) ^ 2)
  filter_upwards [hf.eventually_ge_atTop a] with k hk
  have h := ha (q k) hk
  rw [← S.mmN] at h
  have hn := S.qiD (q k)
  have hm : 0 ≤ max B 0 := le_max_right _ _
  have hB : B ≤ max B 0 := le_max_left _ _
  nlinarith
end PoincareMT.akq
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.akq
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
theorem zes
    (S : akq 3 M) {a : ℝ}
    (ha : ∀ x : M, a < S.potential x → 1 ≤
      S.metric.inner x (S.connection.gradient S.potential x)
        (S.connection.gradient S.potential x))
    {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (S.connection.cih S.potential))
    (hstart : a < S.potential (γ 0)) (p : M) :
    Tendsto (fun k : ℕ => (S.metric.edist p (γ k)).toReal) atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  let K := {x : M | S.metric.edist p x ≤ ENNReal.ofReal R}
  have hK : Qj K := S.metric.aEl S.complete p R
  obtain ⟨B, hB⟩ := hK.bddAbove_image S.b2G.continuous.continuousOn
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (B - S.potential (γ 0))] with k hk
  by_contra hnot
  have hmem : γ (k : ℝ) ∈ K := by
    change S.metric.edist p (γ (k : ℝ)) ≤ ENNReal.ofReal R
    rw [← ENNReal.ofReal_toReal (S.metric.edist_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (lt_of_not_ge hnot).le
  have j4 := hB (mem_image_of_mem _ hmem)
  have heq := S.connection.j3Z
    S.a65 hγ ha hstart
    (show a < S.potential (γ 0) + (k : ℝ) from
      hstart.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg k)))
  linarith
theorem mmG
    (S : akq 3 M) {a : ℝ}
    (ha : ∀ x : M, a < S.potential x → 1 ≤
      S.metric.inner x (S.connection.gradient S.potential x)
        (S.connection.gradient S.potential x))
    {Φ : ℝ → M → M} (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x)
      (S.connection.cih S.potential))
    {x : M} (hx : a < S.potential x) (k : ℕ) :
    S.potential (Φ (k : ℝ) x) = S.potential x + (k : ℝ) := by
  have hstart : a < S.potential (Φ 0 x) := by rwa [h0]
  have heq := S.connection.j3Z
    S.a65 (hΦ x) ha hstart
    (show a < S.potential (Φ 0 x) + (k : ℝ) from
      hstart.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg k)))
  simpa only [h0] using heq
theorem zev
    (S : akq 3 M) {a : ℝ}
    (ha : ∀ x : M, a < S.potential x → 1 ≤
      S.metric.inner x (S.connection.gradient S.potential x)
        (S.connection.gradient S.potential x))
    {Φ : ℝ → M → M} (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x)
      (S.connection.cih S.potential))
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    {x : M} (hx : a < S.potential x) (i j : ℕ) :
    Φ (S.potential (Φ (j : ℝ) x) - S.potential (Φ (i : ℝ) x)) (Φ (i : ℝ) x) =
      Φ (j : ℝ) x := by
  rw [S.mmG ha h0 hΦ hx j,
    S.mmG ha h0 hΦ hx i, ← hadd]
  congr 1
  ring
end PoincareMT.akq
end
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bY.Splitting
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem qjj (D : aO g)
    {f : M → ℝ} {V : (y : M) → Qc (𝓡 n) y} {x : M}
    (hf : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (hV : Qo (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) x) :
    Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => 2 * g.inner y (D.gradient f y) (V y)) x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact contMDiffAt_const.mul ((D.aH7 hf).inner_bundle hV)
theorem zia (D : aO g)
    {f : M → ℝ} {V : (y : M) → Qc (𝓡 n) y} {x : M}
    (hf : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (hV : Qo (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) x)
    (aum : ∀ v, D.connection V x v = 0)
    (adR : ∀ v, D.k8 f x v (V x) = (1 / 2 : ℝ) * g.inner x v (V x))
    (v : Qc (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => 2 * g.inner y (D.gradient f y) (V y)) x v =
      g.inner x (V x) v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := D.a7t.mvfderiv_inner_eq
    (FiberBundle.extend (Qa ℝ (Fin n)) v)
    ((D.aH7 hf).mdifferentiableAt (by simp))
    (hV.mdifferentiableAt (by simp))
  change mvfderiv (𝓡 n) (fun y => g.inner y (D.gradient f y) (V y)) x
      (FiberBundle.extend (Qa ℝ (Fin n)) v x) =
    g.inner x (D.connection (D.gradient f) x
      (FiberBundle.extend (Qa ℝ (Fin n)) v x)) (V x) +
    g.inner x (D.gradient f x) (D.connection V x
      (FiberBundle.extend (Qa ℝ (Fin n)) v x)) at h
  simp only [FiberBundle.extend_apply_self, aum, map_zero, add_zero] at h
  rw [← D.aHf hf, adR] at h
  rw [bsq]
  change 2 * mvfderiv (𝓡 n) (fun y => g.inner y (D.gradient f y) (V y)) x v = _
  rw [h, g.symm x v (V x)]
  ring
theorem qjk (D : aO g)
    {f : M → ℝ} {V : (y : M) → Qc (𝓡 n) y} {x : M}
    (hf : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (hV : Qo (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) x)
    (aum : ∀ v, D.connection V x v = 0)
    (adR : ∀ v, D.k8 f x v (V x) = (1 / 2 : ℝ) * g.inner x v (V x)) :
    D.gradient (fun y => 2 * g.inner y (D.gradient f y) (V y)) x = V x := by
  apply (g.akx x).injective
  ext v
  rw [D.aha]
  exact zia D hf hV aum adR v
theorem zib (D : aO g)
    {f : M → ℝ} {V : (y : M) → Qc (𝓡 n) y} {U : Set M}
    (hU : IsOpen U) (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hV : Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) U)
    (aum : ∀ x ∈ U, ∀ v, D.connection V x v = 0)
    (adR : ∀ x ∈ U, ∀ v,
      D.k8 f x v (V x) = (1 / 2 : ℝ) * g.inner x v (V x))
    {x : M} (hx : x ∈ U) (v w : Qc (𝓡 n) x) :
    D.k8 (fun y => 2 * g.inner y (D.gradient f y) (V y)) x v w = 0 := by
  have hc := qjj D
    (hf.contMDiffAt (hU.mem_nhds hx)) (hV.contMDiffAt (hU.mem_nhds hx))
  have heq : D.gradient (fun y => 2 * g.inner y (D.gradient f y) (V y)) =ᶠ[𝓝 x] V := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact qjk D (hf.contMDiffAt (hU.mem_nhds hy))
      (hV.contMDiffAt (hU.mem_nhds hy)) (aum y hy) (adR y hy)
  have hd := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((D.aH7 hc).mdifferentiableAt (by simp))
    ((hV.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (by simp) heq
  rw [D.aHf hc, congrArg (fun L => L v) hd,
    aum x hx v, map_zero, zero_apply]
end PoincareMT.bY.Splitting
end
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators
open Poincare.Geometry.avP.Operator
universe u
namespace PoincareMT.aO
open bY.Splitting
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem zhn
    (D : aO g) (hD : D.adt) (x : M)
    (yZ : D.aaO x)
    (hdim : 2 ≤ at3 D x) : D.iQ x = 0 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qc (𝓡 3) x) := by
    unfold TangentSpace
    infer_instance
  obtain ⟨k, hk⟩ := Poincare.bY.Splitting.lya hdim
  let e : Fin 2 → Qc (𝓡 3) x := fun i => k i
  have he : Orthonormal ℝ e := (bcv D x).subtypeₗᵢ.orthonormal_comp_iff.mpr hk
  have hframe : Orthonormal ℝ
      (({1, 2} : Set (Fin 3)).domRestrict ![0, e 0, e 1]) := by
    apply orthonormal_iff_ite.mpr
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i = 1 ∨ i = 2 := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hi
    have hj' : j = 1 ∨ j = 2 := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hj
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · change inner ℝ (e 0) (e 0) = 1
      simpa only [ite_true] using (orthonormal_iff_ite.mp he 0 0)
    · change inner ℝ (e 0) (e 1) = 0
      simpa only [if_neg (by decide : (0 : Fin 2) ≠ 1)] using
        (orthonormal_iff_ite.mp he 0 1)
    · change inner ℝ (e 1) (e 0) = 0
      simpa only [if_neg (by decide : (1 : Fin 2) ≠ 0)] using
        (orthonormal_iff_ite.mp he 1 0)
    · change inner ℝ (e 1) (e 1) = 1
      simpa only [ite_true] using (orthonormal_iff_ite.mp he 1 1)
  obtain ⟨b, hb⟩ := hframe.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ (TangentSpace (𝓡 3) x) = Fintype.card (Fin 3) from
      finrank_euclideanSpace_fin)
  have hb1 : b 1 = e 0 := by simpa using hb 1 (by simp)
  have hb2 : b 2 = e 1 := by simpa using hb 2 (by simp)
  have hsec := D.aLF x yZ
  have hn1 : D.e4 x (b 1) (b 1) = 0 := by
    rw [hb1]
    exact (a9b D x (e 0)).mp (k 0).property (e 0)
  have hn2 : D.e4 x (b 2) (b 2) = 0 := by
    rw [hb2]
    exact (a9b D x (e 1)).mp (k 1).property (e 1)
  have gM1 := fiK D hD x hsec hn1
  have zho := fiK D hD x hsec hn2
  have zhp : D.jW x (b 0) (b 1) (b 0) (b 1) = 0 := by
    rw [D.awa, gM1, neg_zero]
  have hscalar : D.aF x = 0 := by
    rw [D.fW2 hD x b,
      gll]
    simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply,
      bxm, aFG, aFH]
    change 2 * (D.jW x (b 1) (b 2) (b 1) (b 2) +
      D.jW x (b 2) (b 0) (b 2) (b 0) +
      D.jW x (b 0) (b 1) (b 0) (b 1)) = 0
    rw [gM1, zho, zhp]
    norm_num
  apply le_antisymm _ (Real.sqrt_nonneg _)
  exact (D.cq0 hD x yZ).trans_eq hscalar
theorem gC2
    (D : aO g) (hD : D.adt) (x : M)
    (yZ : D.aaO x)
    (aBm : D.iQ x ≠ 0) : at3 D x ≤ 1 := by
  by_contra h
  exact aBm (D.zhn hD x yZ
    (by omega))
end PoincareMT.aO
namespace PoincareMT.bY
theorem qi5
    {M : Type u} [Qb M] [T2Space M] [Qh M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (hC : kD.{u}) (F : bY 3 M (Iic 0))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (aBm : ∃ p, (F.connection 0).iQ p ≠ 0)
    (x : M) (v w : Qc (𝓡 3) x)
    (hv : (F.metric 0).inner x v v = 1)
    (hw : (F.metric 0).inner x w w = 1)
    (hvw : (F.metric 0).inner x v w = 0)
    (hzero : (F.connection 0).jW x v w v w = 0) :
    ∀ y : M, Splitting.at3 (F.connection 0) y = 1 := by
  obtain ⟨p, hp⟩ := aBm
  have j4 := (F.connection 0).gC2
    (hC.acO 3 M (F.metric 0) (F.connection 0)) p (yZ 0 le_rfl p) hp
  let G := Poincare.Geometry.bY.ad8.asr F
    (show Icc (-1 : ℝ) 0 ⊆ Iic (0 : ℝ) from fun _ hs => hs.2) ordConnected_Icc
    ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
  have hsec : ∀ s ∈ Icc (-1 : ℝ) 0, (G.connection s).ahW := by
    intro s hs q a b
    exact (F.connection s).aLF
      q (yZ s hs.2 q) a b
  intro y
  have oD := Splitting.eus hC (by norm_num : (-1 : ℝ) < 0)
    G hsec (by norm_num : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0) y p
  change Splitting.at3 (F.connection 0) y =
    Splitting.at3 (F.connection 0) p at oD
  have hpos : 0 < Splitting.at3 (F.connection 0) y := by
    obtain ⟨z, hz, hzn⟩ := F.pcn
      hC yZ x v w hv hw hvw hzero 0 le_rfl y
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨z, (Splitting.a9b _ _ _).mpr hzn⟩, ?_⟩
    intro heq
    exact hz (congrArg Subtype.val heq)
  omega
end PoincareMT.bY
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {M : Type*} [Qb M] [Qf M] [Qg M]
  [T3Space M] [PreconnectedSpace M] [CompactSpace M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
omit [Qf M] [Qg M] [T3Space M] [PreconnectedSpace M] [CompactSpace M] in
theorem qjY (D : aO g)
    (hR : ∀ x, 0 < D.aF x) :
    Qi (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => Real.log (D.aF x)) :=
  fun x => (Real.contDiffAt_log.mpr (hR x).ne').comp_contMDiffAt (D.atH x)
theorem zkW (D : aO g)
    (hR : ∀ x, 0 < D.aF x) :
    (∫ x, Real.log (D.aF x) * D.laplacian D.aF x
      ∂g.e6) =
      -(∫ x, g.inner x (D.gradient D.aF x) (D.gradient D.aF x) /
        D.aF x ∂g.e6) := by
  rw [D.dkE (D.qjY hR)
    D.atH (HasCompactSupport.of_compactSpace _)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  have hg := D.cx0 ((D.atH x).mdifferentiableAt (by simp))
    (Real.differentiableAt_log (hR x).ne')
  change D.gradient (fun x => Real.log (D.aF x)) x =
    deriv Real.log (D.aF x) • D.gradient D.aF x at hg
  rw [hg, Real.deriv_log]
  simp only [map_smul, smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
end PoincareMT.aO
end
section
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT
namespace bY
open Splitting.MaximumPrinciple
variable {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
theorem zkd {J : Set ℝ} (F : bY 2 M J) :
    dCJ F.connection univ (interior J)
      (fun x t => (F.connection t).aF x) := by
  intro x _ t ht ψ W hW hx hψ hψeq ij1
  let R := (F.connection t).aF
  let d := (F.connection t).laplacian R x + (R x) ^ 2
  refine ⟨fun s => (F.connection s).aF x, d,
    F.gDa ht x, rfl,
    Eventually.of_forall (fun _ => le_rfl), ?_⟩
  have hR := (F.connection t).atH
  have hmax : IsLocalMax (fun y => ψ y - R y) x := by
    filter_upwards [ij1] with y hy
    change ψ y - (F.connection t).aF y ≤
      ψ x - (F.connection t).aF x
    rw [hψeq]
    linarith
  have h := aO.Dirichlet.kNG (F.connection t) hW
    (hψ.sub hR.contMDiffOn) hx hmax
  rw [aO.Dirichlet.fES (F.connection t) hW hψ hR.contMDiffOn hx] at h
  dsimp only [d, R]
  nlinarith [sq_nonneg ((F.connection t).aF x)]
theorem zke [Qh M]
    {a b : ℝ} (hab : a < b) (F : bY 2 M (Icc a b))
    (yZ : ∀ t ∈ Icc a b, ∀ x, (F.connection t).aaO x)
    (aBm : ∃ x, (F.connection a).iQ x ≠ 0) (q : M) :
    0 < (F.connection b).aF q := by
  have hnonneg (t : ℝ) (ht : t ∈ Icc a b) (x : M) :
      0 ≤ (F.connection t).aF x :=
    (F.connection t).ezb x
      (yZ t ht x)
  obtain ⟨p, hp⟩ := aBm
  have hpos : 0 < (F.connection a).aF p :=
    (F.connection a).mnc p
      (yZ a ⟨le_rfl, hab.le⟩ p) hp
  have hc : Ql (fun z : M × ℝ => (F.connection z.2).aF z.1)
      (univ ×ˢ Icc a b) :=
    F.zkf hab
  have axW := F.zkd
  rw [interior_Icc] at axW
  exact vMw isOpen_univ isConnected_univ F.connection hab
    F.smooth hc axW (fun x _ t ht => hnonneg t ht x)
    (mem_univ p) (mem_univ q) hpos
end bY
namespace oz
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
theorem mng (K : oz 2 M)
    (t : ℝ) (ht : t ≤ 0) (x : M) : 0 < (K.flow.connection t).aF x := by
  have hab : t - 1 < t := by linarith
  have hsub : Icc (t - 1) t ⊆ Iic 0 := fun _ hs => hs.2.trans ht
  let F := Poincare.Geometry.bY.ad8.asr K.flow hsub
    ordConnected_Icc ⟨t - 1, ⟨le_rfl, hab.le⟩, t, ⟨hab.le, le_rfl⟩, hab.ne⟩
  exact F.zke hab
    (fun s hs => K.au2 s (hsub hs))
    (K.a6N (t - 1) (by linarith)) x
end oz
end PoincareMT
end
section
open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
namespace bY
theorem zjY
    (F : bY 2 M (Iic 0)) {tau : ℝ} (kB : 0 < tau)
    {γ : ℝ → M} (hγ : Qi 𝓘(ℝ, ℝ) (𝓡 2) 1 γ) :
    Ql (aBX F 0 γ) (Icc 0 tau) := by
  have hunit : Qi 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 0
      (fun s : ℝ => (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    intro s
    simp only [contMDiffAt_totalSpace, trivializationAt_model_space_apply]
    exact ⟨contMDiffAt_id, contMDiffAt_const⟩
  have hv := (hγ.contMDiff_tangentMap (m := 0) (by simp)).comp hunit
  have u7 : Qi 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) 0
      (fun s : ℝ => (0 - s, γ s)) :=
    (contMDiff_const.sub contMDiff_id).prodMk (hγ.of_le (by simp))
  have hg := (F.smooth.of_le (show (0 : WithTop ℕ∞) ≤ ∞ by simp)).comp
    u7.contMDiffOn (fun s (hs : s ∈ Icc 0 tau) =>
      show (0 - s, γ s) ∈ Iic (0 : ℝ) ×ˢ (univ : Set M) from
        ⟨by simpa using neg_nonpos.mpr hs.1, mem_univ _⟩)
  have heval := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
    hv.contMDiffOn hv.contMDiffOn
  have zQ : Ql (fun s => (F.metric (0 - s)).inner (γ s)
      (jV γ s) (jV γ s)) (Icc 0 tau) := by
    intro s hs
    have h := heval s hs
    exact (contMDiffWithinAt_totalSpace.mp h).2.continuousWithinAt
  have hab : -tau < 0 := by linarith
  let G := Poincare.Geometry.bY.ad8.asr F
    (show Icc (-tau) 0 ⊆ Iic 0 from fun _ hs => hs.2) ordConnected_Icc
    ⟨-tau, ⟨le_rfl, hab.le⟩, 0, ⟨hab.le, le_rfl⟩, hab.ne⟩
  have hscalar : Ql (fun s => (F.connection (0 - s)).aF (γ s))
      (Icc 0 tau) := by
    change ContinuousOn ((fun p : ℝ × M => (G.connection p.1).aF p.2) ∘
      fun s : ℝ => (0 - s, γ s)) (Icc 0 tau)
    exact (G.j3t hab).continuousOn.comp
      (f := fun s : ℝ => (0 - s, γ s)) u7.continuous.continuousOn
      (fun s hs => ⟨by constructor <;> linarith [hs.1, hs.2], mem_univ _⟩)
  exact Real.continuous_sqrt.continuousOn.mul (hscalar.add zQ)
theorem zjZ
    (F : bY 2 M (Iic 0)) {tau : ℝ} (kB : 0 < tau)
    {γ : ℝ → M} (hγ : Qi 𝓘(ℝ, ℝ) (𝓡 2) 1 γ) :
    IntervalIntegrable (aBX F 0 γ) volume 0 tau :=
  (F.zjY kB hγ).intervalIntegrable_of_Icc
    kB.le
end bY
namespace oz
variable [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
theorem mlV (K : oz 2 M)
    (p q : M) {tau : ℝ} (kB : 0 < tau) :
    ∃ path : adA K.flow 0 0 tau, path.curve 0 = p ∧ path.curve tau = q := by
  let : Bundle.RiemannianBundle (Qc (𝓡 2) : M → Type _) :=
    ⟨(K.flow.metric 0).toRiemannianMetric⟩
  have hfinite : Manifold.riemannianEDist (𝓡 2) p q < ⊤ :=
    lt_top_iff_ne_top.mpr ((K.flow.metric 0).edist_ne_top p q)
  obtain ⟨γ, hγp, hγq, hγ, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hfinite kB
  refine ⟨{
    curve := γ
    nonnegative := le_rfl
    ordered := kB
    bhj := by simp
    agF := fun s hs => by simpa using neg_nonpos.mpr hs.1
    continuous := hγ.continuous.continuousOn
    regular := hγ.contMDiffOn
    a1G := K.flow.zjZ kB hγ
  }, hγp, hγq⟩
end oz
end PoincareMT
end
section
open Set MeasureTheory TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {M : Type*} [Qb M] [Qf M] [Qg M]
  [T3Space M] [Qd (Qa ℝ (Fin 2)) M]
  [Qe (𝓡 2) ∞ M] {g : RiemannianMetric 2 M}
theorem zlj (D : aO g)
    {f : M → ℝ} (hf : Qi (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    {a b c : ℝ} (hcompact : Qj (f ⁻¹' Icc a b))
    (hreg : ∀ x, f x ∈ Icc a b → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x ≠ 0)
    {q : ℝ → ℝ} (hQ : ∀ x, f x ∈ Icc a b → D.aiZ f x = q (f x))
    (aeW : ∀ t ∈ Icc a b, g.aTd hf t / Real.sqrt (q t) = c)
    {H : ℝ → ℝ} (hH : Qu H) :
    (∫ x in f ⁻¹' Icc a b, H (f x) ∂g.e6) =
      c * ∫ t in Icc a b, H t := by
  let U := g.ahS hf
  have hKU : f ⁻¹' Icc a b ⊆ U := fun x hx =>
    (g.cx4 hf x).mpr (hreg x hx)
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin 2)) M
  obtain ⟨χ, awy, b8R, bZE, _⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hcompact U.isOpen hKU
  let s : M → ℝ := fun x => g.cV x (g.gradient f x)
  have hNh : Qu s := g.cqP hf
  have hsne (x : M) (hx : x ∈ U) : s x ≠ 0 :=
    ((g.b8S f x).mpr (g.atu hf x hx)).ne'
  let P : M → ℝ := fun x => χ x * (H (f x) / s x)
  have hPs : tsupport P ⊆ U := tsupport_mul_subset_left.trans bZE
  have hPc : HasCompactSupport P := (show HasCompactSupport (χ : M → ℝ) from b8R).mul_right
  have hP : Qu P :=
    (χ.continuous.continuousOn.mul
      ((hH.comp hf.continuous).continuousOn.div hNh.continuousOn hsne)).continuous_of_tsupport_subset
        U.isOpen hPs
  have hPA (x : M) (hx : x ∈ f ⁻¹' Icc a b) : P x * s x = H (f x) := by
    dsimp only [P]
    rw [awy hx, Pi.one_apply, one_mul, div_mul_cancel₀ _ (hsne x (hKU hx))]
  calc
    (∫ x in f ⁻¹' Icc a b, H (f x) ∂g.e6) =
        ∫ x in f ⁻¹' Icc a b, P x * s x ∂g.e6 := by
      apply setIntegral_congr_fun (isClosed_Icc.preimage hf.continuous).measurableSet
      intro x hx
      exact (hPA x hx).symm
    _ = ∫ t in Icc a b, ∫ z, P (aai f U t z)
        ∂g.awL hf U (g.atu hf) t :=
      g.kG5 hf U (g.atu hf) hP hPc hPs a b
    _ = ∫ t in Icc a b, c * H t := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      have heq : (fun z : akZ f U t => P (aai f U t z)) =
          fun _ => H t / Real.sqrt (q t) := by
        funext z
        have hzt : f (aai f U t z) = t := z.2
        have hz : aai f U t z ∈ f ⁻¹' Icc a b := by
          change f (aai f U t z) ∈ Icc a b
          rwa [hzt]
        dsimp only [P]
        rw [awy hz, Pi.one_apply, one_mul, hzt]
        change H t / Real.sqrt (D.aiZ f _) = _
        rw [hQ _ hz, hzt]
      dsimp only
      rw [heq, integral_const]
      change g.aTd hf t * (H t / Real.sqrt (q t)) = c * H t
      rw [show g.aTd hf t * (H t / Real.sqrt (q t)) =
        (g.aTd hf t / Real.sqrt (q t)) * H t by ring, aeW t ht]
    _ = c * ∫ t in Icc a b, H t := integral_const_mul _ _
end PoincareMT.aO
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
open aOe ah8 cen
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
private theorem zlA (v : Qa ℝ (Fin 2)) (hv : v ≠ 0) :
    ∃ u : Qa ℝ (Fin 2), u ≠ 0 ∧ inner ℝ v u = 0 := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  have hdim := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 1) hv
  obtain ⟨u, hu⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)
    (M := (Submodule.span ℝ {v})ᗮ)).mp (by rw [hdim]; norm_num)
  refine ⟨u, ?_, ?_⟩
  · intro h
    apply hu
    exact Subtype.ext h
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.property
theorem zlB (D : aO g)
    {γ : ℝ → M} {ε C c : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (ow : g.og γ (Ioo (-ε) (1 + ε)))
    (oM : ∀ t ∈ Ioo (-ε) (1 + ε),
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) = C)
    (hmin : g.edist (γ 0) (γ 1) = ENNReal.ofReal C)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ (Ioo (-ε) (1 + ε)))
    (azn : ∀ t ∈ Icc (0 : ℝ) 1,
      deriv (deriv φ) t = -(D.aF (γ t) * C ^ 2 / 2) * φ t)
    (hzero : φ 0 = 0) (bV4 : deriv φ 0 ≠ 0) (hc : c ∈ Ioo (0 : ℝ) 1) :
    φ c ≠ 0 := by
  let a := -ε / 2
  let b := 1 + ε / 2
  have ha : a < 0 := by dsimp [a]; linarith
  have hb : 1 < b := by dsimp [b]; linarith
  have hab : a < b := by linarith
  have hsub : Icc a b ⊆ Ioo (-ε) (1 + ε) := by
    intro t ht
    dsimp [a, b] at ht
    constructor <;> linarith [ht.1, ht.2]
  have h01 : Icc (0 : ℝ) 1 ⊆ Ioo a b := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have avn := h01.trans Ioo_subset_Icc_self
  have hγ : Qk 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Ioo (-ε) (1 + ε)) :=
    fun t ht => (Conjugate.Realization.aVh ow ht).contMDiffWithinAt
  have hγt (t : ℝ) (ht : t ∈ Icc a b) :=
    hγ.contMDiffAt (isOpen_Ioo.mem_nhds (hsub ht))
  obtain ⟨P, hi, hP, hp⟩ := d2Y g hab
    isOpen_Ioo hγ hsub
  let v := (P a).inverse (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ a 1)
  have ha' : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hPv : P a v = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ a 1 :=
    (hi a ha').self_apply_inverse _
  have hv : v ≠ 0 := by
    intro hz
    have hT : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ a 1 = 0 := by simpa [hz] using hPv.symm
    have hs := oM a (hsub ha')
    rw [hT] at hs
    simp [RiemannianMetric.cV] at hs
    linarith
  obtain ⟨u, hu, huv⟩ := zlA v hv
  have zlC (t : ℝ) (ht : t ∈ Icc a b) :
      P t v = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1 :=
    g.jnJ hab isOpen_Ioo ow hγ hsub hi hP v hPv ht
  have horth (t : ℝ) (ht : t ∈ Icc a b) :
      g.inner (γ t) (P t u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) = 0 := by
    rw [← zlC t ht, hp t ht, real_inner_comm]
    exact huv
  let J := fun t => P t (φ t • u)
  have hφ' : ContDiffOn ℝ ∞ φ (Ioo a b) :=
    hφ.mono (Ioo_subset_Icc_self.trans hsub)
  have hJs (t : ℝ) (ht : t ∈ Ioo a b) :
      Qn ℝ ∞ (af5 γ (γ t) J) t := by
    exact d2Z (fun w => (hP t (Ioo_subset_Icc_self ht) w).1)
      ((hφ'.contDiffAt (isOpen_Ioo.mem_nhds ht)).smul contDiffAt_const)
  have hjac (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      afs g γ (afs g γ J 1) 1 t =
        -D.curvature (γ t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) := by
    apply D.zlD (h01 ht) hi
      (fun s hs => hγt s (Ioo_subset_Icc_self hs)) hP hφ' u (horth t (avn ht))
    have hnorm : g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) = C ^ 2 := by
      have hs := congrArg (fun r : ℝ => r ^ 2) (oM t (hsub (avn ht)))
      rw [RiemannianMetric.cV, Real.sq_sqrt] at hs
      · exact hs
      · by_cases hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1 = 0
        · simp [hz]
        · exact (g.pos _ _ hz).le
    rw [hnorm, azn t ht]
    ring
  have hJ0 : J 0 = 0 := by simp [J, hzero]
  have zlE : afs g γ J 1 0 ≠ 0 := by
    change afs g γ (fun t => P t (φ t • u)) 1 0 ≠ 0
    rw [hMX (W := fun t => φ t • u)
      (h01 (by simp)) hi (hγt 0 (avn (by simp)))
      (hP 0 (avn (by simp)))
      ((hφ'.contDiffAt (isOpen_Ioo.mem_nhds (h01 (by simp)))).smul contDiffAt_const)]
    have hd : deriv (fun t => φ t • u) 0 = deriv φ 0 • u := by
      exact ((hφ'.contDiffAt (isOpen_Ioo.mem_nhds (h01 (by simp)))).differentiableAt
        (by simp)).hasDerivAt.smul_const u |>.deriv
    rw [hd]
    exact fun h => (smul_ne_zero bV4 hu) ((hi 0 (avn (by simp))).injective (by simpa using h))
  have hsm : Icc (a / 2) ((1 + b) / 2) ⊆ Ioo a b := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hnonzero := Conjugate.kUh g D
    (a := a / 2) (b := (1 + b) / 2) (by linarith) (by linarith) hc isOpen_Ioo
    (hγ.mono (Ioo_subset_Icc_self.trans hsub))
    (fun t ht => ow t (hsub (Ioo_subset_Icc_self ht))) hsm hJs hjac hJ0 zlE hC
    (fun t ht => oM t (hsub (avn ht))) hmin
  intro hz
  apply hnonzero
  simp [J, hz]
end PoincareMT.aO
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY.Splitting
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M] [Qh M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem lyf
    (hC : ai0.{u}) (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (x : M) : AntitoneOn (fun t => bcv (F.connection t) x) (Icc a b) := by
  apply vLR hC F x
    (o2Y hC hab F hsec x)
  intro t ht v hv w
  exact vLL hC F hsec
    (fun s hs => eus hC hab F hsec hs) ht x v (hv v) w
theorem vLS
    (hC : ai0.{u}) (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (V : (x : M) → Qc (𝓡 n) x)
    (hV : Qi (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    (yP : ∀ x, (F.connection b).connection V x = 0) :
    ∀ t ∈ Icc a b, ∀ x, (F.connection t).connection V x = 0 := by
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hn (x : M) : V x ∈ bcv (F.connection b) x := by
    rw [a9b]
    exact lx7 (F.connection b)
      (hC.acO n M (F.metric b) (F.connection b)) V hV yP x
  have aag (t : ℝ) (ht : t ∈ Ioc a b) (x : M) :
      (F.connection t).e4 x (V x) (V x) = 0 := by
    have hv := lyf hC hab F hsec x ⟨ht.1.le, ht.2⟩ hb ht.2 (hn x)
    exact (a9b _ x (V x)).mp hv (V x)
  intro t ht x
  rw [o2R hC hab F hsec V hV aag t ht x]
  exact yP x
omit [T2Space M] in
theorem lyg
    [T3Space M]
    (hC : ai0.{u}) (_hn : 1 ≤ n)
    (hab : a < b) (F : bY n M (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (kq : ∀ t ∈ Icc a b, ∀ x : M,
      (F.connection t).aaO x)
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x : M,
      (F.connection t).iQ x ≤ K)
    (f : M → ℝ) (hf : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hunit : RiemannianMetric.aJ6 (F.connection b) f)
    (hzero : RiemannianMetric.aIC (F.connection b) f) :
    ∀ t ∈ Icc a b,
      (F.connection t).gradient f = (F.connection b).gradient f ∧
        RiemannianMetric.aJ6 (F.connection t) f ∧
          RiemannianMetric.aIC (F.connection t) f := by
  have hsec (t : ℝ) (ht : t ∈ Icc a b) :
      (F.connection t).ahW :=
    fun x u v => (F.connection t).aLF
      x (kq t ht x) u v
  have hX := (F.connection b).bp1 hf
  have yP (x : M) :
      (F.connection b).connection ((F.connection b).gradient f) x = 0 := by
    ext u
    exact RiemannianMetric.fEU hf hzero x u
  have hpar := vLS hC hab F hsec
    ((F.connection b).gradient f) hX yP
  let aaL := eRb.vLx hC F f
    ((F.connection b).gradient f) (fun _ => rfl) hf hzero hX
    (fun t ht x u => by rw [hpar t ⟨ht.1, ht.2.le⟩ x]; rfl)
  exact vLz hab F hcomplete kq hbound
    f hf hunit hzero aaL
end PoincareMT.bY.Splitting
end
section
set_option backward.isDefEq.respectTransparency true
universe u
namespace PoincareMT
theorem x8R
    (P02 : bLV.{u}) (G53 : esr.{u})
    {g₀ : k5} (D : ayb.{u} g₀)
    (L : bIG D.flow) (P : dBn D.flow L)
    (K : aO9 D) (C : aRf D K)
    (T : ℝ) (hT : T ∈ D.flow.vO) (x : (D.flow.slice T).carrier) :
    Nonempty (aUv D P.witness
      (P.aNP.cAs T hT x) K C) := by
  let A := P.aNP.cAs T hT x
  let input (S : Set.Icc (0 : ℝ) T) (hS : S.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice S.1).carrier) :=
    @x8S P02 G53 g₀ D L P T A S hS hpost
  refine ⟨{
    aEw := input
    jAh := fun _ _ _ => HEq.rfl
    lkg := fun _ _ _ => HEq.rfl
    x71 := fun S hS hpost => (P.l6p S.1 hS hpost).symm
    x72 := fun S hS hpost => (A.l6o S hS hpost).1.symm
    x73 := fun _ _ _ => rfl
    x74 := fun _ _ _ => HEq.rfl
    x75 := fun _ _ _ => HEq.rfl
    x76 := ?_
    oNn := ?_ }⟩
  · intro S hS hpost
    let := hpost
    intro hdelta hh
    let O := Classical.choice (C.transport S.1 hS (input S hS hpost) hdelta hh)
    exact ⟨O.val.comparison.da0, HEq.rfl,
      pUK (A.component S) _ _⟩
  · intro a b hab hdisjoint
    exact pUK (A.component b) _ _
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.Proofs.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem xwV
    {lambda u : ℝ} (aaY : lambda ∈ Icc (0 : ℝ) 1) (hu : u ≤ 0)
    (q : aZ) (z : ℝ) {r : ℕ} (T : (Fin r → Fin 3) → ℝ) :
    akP u (chartAt E₂ q) (chartAt E₂ q q, z)
        (fun a => (∏ i, aNf lambda (a i)) * T a) ≤
      akP u (chartAt E₂ q) (chartAt E₂ q q, z) T := by
  have aiL (i : Fin 3) : 0 ≤ aNf lambda i ∧ aNf lambda i ≤ 1 := by
    unfold aNf
    split_ifs
    · exact aaY
    · exact ⟨zero_le_one, le_rfl⟩
  have acN (i : Fin 3) : 0 ≤ (![ (2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] i : ℝ) := by
    fin_cases i
    · exact inv_nonneg.mpr (mul_nonneg (by norm_num) (by linarith))
    · exact inv_nonneg.mpr (mul_nonneg (by norm_num) (by linarith))
    · exact zero_le_one
  unfold akP
  simp only [ebr (hu.trans_lt zero_lt_one).ne,
    flK]
  apply Finset.sum_le_sum
  intro a _
  have juy : 0 ≤ ∏ i, aNf lambda (a i) :=
    Finset.prod_nonneg fun i _ => (aiL (a i)).1
  have gt9 : (∏ i, aNf lambda (a i)) ≤ 1 :=
    Finset.prod_le_one (fun i _ => (aiL (a i)).1) (fun i _ => (aiL (a i)).2)
  have hsq : (∏ i, aNf lambda (a i)) ^ 2 ≤ 1 := by nlinarith
  apply mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => acN (a i))
  simpa only [mul_pow, one_mul] using mul_le_mul_of_nonneg_right hsq (sq_nonneg (T a))
theorem xwW
    {u : ℝ} (hu : u ≠ 1) (q : aZ) (z v : ℝ) (r : ℕ) :
    akP u (chartAt E₂ q) (chartAt E₂ q q, z)
      (c2Q v (r := r)) = v ^ 2 := by
  classical
  unfold akP
  simp only [ebr hu, flK]
  rw [Finset.sum_eq_single (fun _ : Fin r => (2 : Fin 3))]
  · simp [c2Q]
  · intro a _ hne
    have hnot : ¬ ∀ i, a i = 2 := fun h => hne (funext h)
    simp [c2Q, hnot]
  · simp
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem pHQ
    {M : Type u} [Qb M] [Qd E₃ M]
    [Qe (𝓡 3) ∞ M] [T3Space M]
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    {g0 : RiemannianMetric 3 M} (N : d9 g0)
    {R : ℝ} (hR : R < N.epsilon⁻¹)
    (m : ℕ) (hm : m ≤ Nat.floor N.epsilon⁻¹) {rho : ℝ} (jD : 0 < rho) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |s - t| < delta → ∀ (q : aZ) (z : ℝ),
        z ∈ Icc (-R) R → ∀ j ≤ m, ∀ i l : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh (oP (F.metric s) N.cO)
                (chartAt E₂ q) y i l -
              vh (oP (F.metric t) N.cO)
                (chartAt E₂ q) y i l) (0, z)‖ < rho := by
  classical
  let : T25Space M := T3Space.t25Space
  let : T2Space M := T25Space.t2Space
  let D : Set e8 := univ ×ˢ Icc (-R) R
  let K := N.cO '' D
  have hD : Qj D := isCompact_univ.prod isCompact_Icc
  have mJ {z : ℝ} (hz : z ∈ Icc (-R) R) : z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨(neg_lt_neg hR).trans_le hz.1, hz.2.trans_lt hR⟩
  have hK : Qj K := hD.image_of_continuousOn
    (N.acz.continuousOn.mono (fun _ hz => ⟨mem_univ _, mJ hz.2⟩))
  let P (s t : ℝ) (q : aZ) (z : ℝ) : Prop :=
    ∀ j ≤ m, ∀ i l : Fin 3,
      ‖iteratedFDeriv ℝ j (fun y =>
        vh (oP (F.metric s) N.cO)
            (chartAt E₂ q) y i l -
          vh (oP (F.metric t) N.cO)
            (chartAt E₂ q) y i l) (0, z)‖ < rho
  have hlocal (p : M) : ∃ U : Set M, U ∈ 𝓝 p ∧ ∃ d : ℝ, 0 < d ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |s - t| < d →
        ∀ (q : aZ) (z : ℝ), z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
          N.cO (q, z) ∈ U → P s t q z := by
    let c := extChartAt (𝓡 3) p
    obtain ⟨H, hH, hpH, hHt⟩ := exists_compact_subset
      (isOpen_extChartAt_target (I := 𝓡 3) p) (mem_extChartAt_target (I := 𝓡 3) p)
    let U := c.source ∩ c ⁻¹' H
    have hU : U ∈ 𝓝 p := inter_mem (extChartAt_source_mem_nhds (I := 𝓡 3) p)
      ((continuousAt_extChartAt (I := 𝓡 3) p).preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp hpH))
    obtain ⟨d, hd, hmod⟩ := xwr hab F N m hm p hH hHt jD
    exact ⟨U, hU, d, hd, fun s hs t ht hst q z hz hx =>
      hmod s hs t ht hst q z hz hx.1 hx.2⟩
  choose U hU d hd hmod using hlocal
  obtain ⟨S, _, hcover⟩ := hK.elim_nhds_subcover U (fun p _ => hU p)
  let E : Finset ℝ := insert 1 (S.image d)
  have hE : E.Nonempty := Finset.insert_nonempty _ _
  let delta := E.inf' hE id
  have hdelta : 0 < delta := (Finset.lt_inf'_iff hE).mpr (by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact zero_lt_one
    · obtain ⟨p, _hp, rfl⟩ := Finset.mem_image.mp he
      exact hd p)
  refine ⟨delta, hdelta, ?_⟩
  intro s hs t ht hst q z hz
  obtain ⟨p, hp, hzp⟩ : ∃ p ∈ S, N.cO (q, z) ∈ U p := by
    simpa only [mem_iUnion, exists_prop] using hcover
      (show N.cO (q, z) ∈ K from ⟨(q, z), ⟨mem_univ _, hz⟩, rfl⟩)
  have hle : delta ≤ d p := Finset.inf'_le id
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem d hp))
  exact hmod p s hs t ht (hst.trans_le hle) q z (mJ hz) hzp
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology
namespace PoincareMT.Proofs.je
theorem xwY (t t0 Q Q0 : ℝ)
    {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 0) :
    |t + u / Q - (t0 + u / Q0)| ≤ |t - t0| + |Q⁻¹ - Q0⁻¹| := by
  have aro : t + u / Q - (t0 + u / Q0) =
      (t - t0) + u * (Q⁻¹ - Q0⁻¹) := by
    simp only [div_eq_mul_inv]
    ring
  have eJz : |u| ≤ 1 := abs_le.mpr ⟨hu.1, hu.2.trans zero_le_one⟩
  rw [aro]
  calc
    _ ≤ |t - t0| + |u * (Q⁻¹ - Q0⁻¹)| := abs_add_le _ _
    _ = |t - t0| + |u| * |Q⁻¹ - Q0⁻¹| := by rw [abs_mul]
    _ ≤ |t - t0| + 1 * |Q⁻¹ - Q0⁻¹| :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right eJz (abs_nonneg _))
    _ = _ := by rw [one_mul]
theorem pH5
    {X : Type*} [Qb X] {T R : X → ℝ} {p0 : X}
    (hT : ContinuousAt T p0) (hR : ContinuousAt R p0) (hR0 : 0 < R p0)
    {a b eta : ℝ} (acR : a < T p0 - (R p0)⁻¹) (htop : T p0 < b)
    (jh : 0 < eta) :
    ∀ᶠ p in 𝓝 p0, 0 < R p ∧ ∀ u ∈ Icc (-1 : ℝ) 0,
      T p + u / R p ∈ Ioo a b ∧
        |T p + u / R p - (T p0 + u / R p0)| < eta := by
  have hinv : ContinuousAt (fun p => (R p)⁻¹) p0 := hR.inv₀ hR0.ne'
  have yJ : ContinuousAt
      (fun p => |T p - T p0| + |(R p)⁻¹ - (R p0)⁻¹|) p0 :=
    (hT.sub continuousAt_const).abs.add (hinv.sub continuousAt_const).abs
  have cQ : ∀ᶠ p in 𝓝 p0,
      |T p - T p0| + |(R p)⁻¹ - (R p0)⁻¹| < eta :=
    yJ.eventually (Iio_mem_nhds (by simpa only [sub_self, abs_zero, zero_add] using jh))
  filter_upwards [hR.eventually (Ioi_mem_nhds hR0),
    (hT.sub hinv).eventually (Ioi_mem_nhds acR),
    hT.eventually (Iio_mem_nhds htop), cQ] with p hp hleft hright lZ
  refine ⟨hp, ?_⟩
  intro u hu
  have mo : 0 ≤ (R p)⁻¹ := (inv_pos.mpr hp).le
  have jG : T p - (R p)⁻¹ ≤ T p + u / R p := by
    have h := mul_le_mul_of_nonneg_right hu.1 mo
    rw [div_eq_mul_inv]
    linarith
  have j4 : T p + u / R p ≤ T p := by
    have h := mul_nonpos_of_nonpos_of_nonneg hu.2 mo
    rw [div_eq_mul_inv]
    linarith
  exact ⟨⟨hleft.trans_le jG, j4.trans_lt hright⟩,
    (xwY (T p) (T p0) (R p) (R p0) hu).trans_lt lZ⟩
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
theorem pOe
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [Qf M] [Qg M] [T2Space M] [T3Space M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    {A : Set M} (hA : IsOpen A) (cW : frontier A = N.lK)
    {gamma : ℝ → M} {a s : ℝ} (hs : s ∈ Icc 0 a)
    (afe : Ql gamma (Icc 0 a))
    (hstart : gamma 0 = N.center)
    (hmin : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 a,
      g.edist (gamma u) (gamma v) = ENNReal.ofReal |u - v|)
    (uj : 25 * N.scale ≤ s) (hin : gamma s ∈ A) (hout : gamma a ∉ A) :
    False := by
  have hsub : Icc s a ⊆ Icc 0 a := fun _ ht => ⟨hs.1.trans ht.1, ht.2⟩
  have hconnected : IsPreconnected (gamma '' Icc s a) :=
    isPreconnected_Icc.image gamma (afe.mono hsub)
  have hexists : ∃ v ∈ Icc s a, gamma v ∈ frontier A := by
    by_contra hnone
    have hdis : Disjoint (gamma '' Icc s a) (frontier A) := by
      rw [Set.disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ etM
      exact hnone ⟨v, hv, etM⟩
    have lU := Poincare.Topology.beV
      hconnected hdis ⟨gamma s, ⟨s, ⟨le_rfl, hs.2⟩, rfl⟩,
        by simpa only [hA.interior_eq] using hin⟩
    exact hout (interior_subset (lU ⟨a, ⟨hs.2, le_rfl⟩, rfl⟩))
  obtain ⟨v, hv, etM⟩ := hexists
  have pOf : gamma v ∈ N.lK := cW ▸ etM
  have hcenter := (N.aDr N.center).mp N.aay
  have l2e := (N.aDr (gamma v)).mp pOf
  have tO := pN7 N
    (N.abQ N.aay)
    (N.abQ pOf) (hcenter.2.trans l2e.2.symm)
  have pOg : 0 ≤ v := hs.1.trans hv.1
  have azo := hmin 0 ⟨le_rfl, hs.1.trans hs.2⟩ v (hsub hv)
  rw [hstart, zero_sub, abs_neg, abs_of_nonneg pOg] at azo
  rw [azo, ENNReal.toReal_ofReal pOg] at tO
  have jg := N.iO
  linarith [hv.1]
end PoincareMT.je
end
section
open Set Filter TopologicalSpace VectorField
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open bY.Splitting Poincare.Geometry.Manifold.ahV
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem pFm
    (D : aO g) (hC : kD.{u})
    (U : Opens M) {a : ℝ} (ha : a < 0) (F : bY n U (Icc a 0))
    (d7 : ∀ (y : U) (v w : Qc (𝓡 n) y),
      (F.metric 0).inner y v w = g.inner y.val v w)
    (hsec : ∀ t ∈ Icc a 0, (F.connection t).ahW)
    (V : (y : M) → Qc (𝓡 n) y) (x : U)
    (hV : Qo (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) x.val)
    (aag : ∀ᶠ y in 𝓝 x.val, ∀ w, D.e4 y (V y) w = 0)
    (hunit : ∀ᶠ y in 𝓝 x.val, g.inner y (V y) (V y) = 1)
    (hrank : at3 D x.val = 1) (v : Qc (𝓡 n) x.val) :
    D.connection V x.val v = 0 := by
  let W := mpullback (𝓡 n) (𝓡 n) (Subtype.val : U → M) V
  have yA := lV9 D U (F.connection 0) d7
  have hi : (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x).IsInvertible := by
    rw [a6g]
    exact ⟨ContinuousLinearEquiv.refl ℝ (Qa ℝ (Fin n)), rfl⟩
  have hW : Qo (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% W) x :=
    hV.mpullback_vectorField_preimage (contMDiff_subtype_val (n := ∞)).contMDiffAt
      hi (by simp)
  have hn : ∀ᶠ y : U in 𝓝 x, ∀ w, (F.connection 0).e4 y (W y) w = 0 := by
    filter_upwards [continuous_subtype_val.continuousAt aag] with y hy
    intro w
    rw [show W y = V y.val from jS4 U V y,
      (yA y).2.2.1]
    exact hy w
  have hu : ∀ᶠ y : U in 𝓝 x, (F.metric 0).inner y (W y) (W y) = 1 := by
    filter_upwards [continuous_subtype_val.continuousAt hunit] with y hy
    rw [show W y = V y.val from jS4 U V y, d7]
    exact hy
  have hz := inz hC ha F hsec W hW hn hu
    ((yA x).2.2.2.2.trans hrank) v
  have he := pFk D U (F.connection 0) d7 V x
    (hV.mdifferentiableAt (by simp)) v
  exact he.symm.trans hz
theorem xoM
    (D : aO g) (hC : kD.{u})
    (hrank : ∀ y, at3 D y = 1)
    {ι : Type*} (U : ι → Opens M) (tau : ι → ℝ) (kB : ∀ i, 0 < tau i)
    (F : ∀ i, bY n (U i) (Icc (-tau i) 0))
    (d7 : ∀ i (y : U i) (v w : Qc (𝓡 n) y),
      ((F i).metric 0).inner y v w = g.inner y.val v w)
    (hsec : ∀ i t, t ∈ Icc (-tau i) 0 → ((F i).connection t).ahW)
    (hcover : ∀ y : M, ∃ i, y ∈ U i) (x : M) :
    ∃ (O : Set M) (V : (y : M) → Qc (𝓡 n) y),
      IsOpen O ∧ x ∈ O ∧
      Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) O ∧
      ∀ y ∈ O, g.inner y (V y) (V y) = 1 ∧
        (∀ w, D.e4 y (V y) w = 0) ∧ ∀ w, D.connection V y w = 0 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qc (𝓡 n) x) := by
    unfold TangentSpace
    infer_instance
  obtain ⟨z, hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < at3 D x by rw [hrank]; norm_num)
  have hz' : (z : Qc (𝓡 n) x) ≠ 0 := fun he => hz (Subtype.ext he)
  let q := g.inner x z z
  have hq : 0 < q := g.pos x z hz'
  let v : Qc (𝓡 n) x := (Real.sqrt q)⁻¹ • (z : Qc (𝓡 n) x)
  have hv : ∀ w, D.e4 x v w = 0 :=
    (a9b _ _ _).mp ((bcv D x).smul_mem _ z.property)
  have hu : g.inner x v v = 1 := by
    simp only [v, map_smul, smul_apply, smul_eq_mul]
    change (Real.sqrt q)⁻¹ * ((Real.sqrt q)⁻¹ * q) = 1
    field_simp [(Real.sqrt_pos.mpr hq).ne']
    exact (Real.sq_sqrt hq.le).symm
  obtain ⟨O, V, hO, hx, hV, _, aag⟩ := jS6
    D (hC.acO n M g D)
    (Eventually.of_forall fun y => (hrank y).trans (hrank x).symm) v hv hu
  refine ⟨O, V, hO, hx, hV, fun y hy => ⟨(aag y hy).1, (aag y hy).2, ?_⟩⟩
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
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
theorem xpn
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (hC : kD.{u}) {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (x : M) (v w : Qc (𝓡 n) x)
    (hzero : (F.connection b).jW x v w v w = 0) :
    (F.connection b).agS (F.connection b).wX x ![v, w, v, w] +
      (F.connection b).aMV x v w v w ≤ 0 := by
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hmin : IsMinOn (fun t => (F.connection t).jW x v w v w)
      (Icc a b) b := by
    intro t ht
    change (F.connection b).jW x v w v w ≤ _
    rw [hzero]
    exact hsec t ht x v w
  have hcone : a - b ∈ posTangentConeAt (Icc a b) b :=
    sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc a b).segment_subset hb ha)
  have h := hmin.localize.hasFDerivWithinAt_nonneg
    (hC.bSP n M (Icc a b) F b hb x v w v w).hasFDerivWithinAt hcone
  change 0 ≤ (a - b) * (_ + _) at h
  nlinarith
theorem xpo
    {n : ℕ} {M : Type u} [Qb M] [T2Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (hC : kD.{u}) {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (x : M) (v w : Qc (𝓡 n) x)
    (hzero : (F.connection b).jW x v w v w = 0) :
    (F.connection b).aMV x v w v w ≤ 0 := by
  have he := xpn hC hab F hsec x v w hzero
  have hl := (F.connection b).lWl
    (hC.acO n M (F.metric b) (F.connection b))
    (hsec b (right_mem_Icc.mpr hab.le)) x v w hzero
  linarith
theorem xpp
    {M : Type u} [Qb M] [T2Space M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (hC : kD.{u}) {a b : ℝ} (hab : a < b)
    (F : bY 3 M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (x : M) (v w : Qc (𝓡 3) x)
    (hv : (F.metric b).inner x v v = 1)
    (hw : (F.metric b).inner x w w = 1)
    (hvw : (F.metric b).inner x v w = 0)
    (hzero : (F.connection b).jW x v w v w = 0) :
    ∃ z : Qc (𝓡 3) x, z ≠ 0 ∧ ∀ u, (F.connection b).e4 x z u = 0 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨(F.metric b).toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qc (𝓡 3) x) := by
    unfold TangentSpace
    infer_instance
  have hvw' : inner ℝ v w = 0 := hvw
  have hwv : inner ℝ w v = 0 := by rw [real_inner_comm, hvw']
  have hframe : Orthonormal ℝ (({1, 2} : Set (Fin 3)).domRestrict ![0, v, w]) := by
    apply orthonormal_iff_ite.mpr
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i = 1 ∨ i = 2 := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hi
    have hj' : j = 1 ∨ j = 2 := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hj
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · change inner ℝ v v = 1
      exact hv
    · simpa using hvw'
    · simpa using hwv
    · change inner ℝ w w = 1
      exact hw
  obtain ⟨e, he⟩ := hframe.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ (TangentSpace (𝓡 3) x) = Fintype.card (Fin 3) from
      finrank_euclideanSpace_fin)
  have he1 : e 1 = v := by simpa using he 1 (by simp)
  have he2 : e 2 = w := by simpa using he 2 (by simp)
  apply (F.connection b).lWm
    (hC.acO 3 M (F.metric b) (F.connection b)) x
    (hsec b (right_mem_Icc.mpr hab.le) x) e
  · simpa only [he1, he2] using hzero
  · simpa only [he1, he2] using
      xpo hC hab F hsec x v w hzero
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.alE.bnc
variable {F : kW.{u}} (W : al9 F)
def l7c : Set (c3g W) :=
  Classical.choose (jXi W)
theorem yau : (l7c W).Countable :=
  (Classical.choose_spec (jXi W)).1
def cTI (e : ↥(F.lG ∩ W.interval)) : dVg W e.property.1 e.property.2 :=
  Classical.choice (yav W e.property.1 e.property.2)
abbrev eye := ULift.{u} (l7c W) ⊕ ULift.{u} ↥(F.lG ∩ W.interval)
instance : Countable (eye W) := by
  have : Countable (l7c W) := (yau W).to_subtype
  have : Countable ↥(F.lG ∩ W.interval) := W.eTg.countable.to_subtype
  infer_instance
variable (L : ∀ t, t ∈ F.lG → t ∈ W.interval →
  a6O 3 (F.slice t).carrier)
def ba2 : eye W → c0H (slice W) (metric W) W.interval
  | Sum.inl a => a.down.val.box
  | Sum.inr e =>
      letI := W.cm9 e.down.val e.down.property.2
      (cTI W e.down).box (L e.down.val e.down.property.1 e.down.property.2)
theorem l7b (i : eye W) : jXj (ba2 W L i) := by
  cases i with
  | inl a => exact a.down.val.aNd
  | inr e =>
    let := W.cm9 e.down.val e.down.property.2
    exact (cTI W e.down).yaw _
theorem yax (i j : eye W) (hne : i ≠ j) :
    Disjoint F.lG ((ba2 W L i).interval ∩ (ba2 W L j).interval) := by
  apply disjoint_left.mpr
  intro t ht htI
  cases i with
  | inl a => exact a.down.val.regular htI.1 ht
  | inr e =>
    cases j with
    | inl a => exact a.down.val.regular htI.2 ht
    | inr f =>
      let := W.cm9 e.down.val e.down.property.2
      let := W.cm9 f.down.val f.down.property.2
      have he := (cTI W e.down).jXh
        (L _ e.down.property.1 e.down.property.2) htI.1 ht
      have hf := (cTI W f.down).jXh
        (L _ f.down.property.1 f.down.property.2) htI.2 ht
      apply hne
      exact congrArg Sum.inr (ULift.ext _ _ (Subtype.ext (he.symm.trans hf)))
theorem iAj (i j : eye W)
    (t : ℝ) (hti : t ∈ (ba2 W L i).interval) (htj : t ∈ (ba2 W L j).interval)
    (x : (ba2 W L i).carrier.carrier) (y : (ba2 W L j).carrier.carrier)
    (hxy : (ba2 W L i).forward t hti x = (ba2 W L j).forward t htj y)
    (s : ℝ) (hsi : s ∈ (ba2 W L i).interval) (hsj : s ∈ (ba2 W L j).interval) :
    (ba2 W L i).forward s hsi x = (ba2 W L j).forward s hsj y := by
  classical
  by_cases hij : i = j
  · subst j
    have he : x = y := ((ba2 W L i).az5 t hti).injective hxy
    exact congrArg ((ba2 W L i).forward s hsi) he
  · exact yay _ _
      (l7b W L i) (l7b W L j)
      (yax W L i j hij) t hti htj x y hxy s hsi hsj
theorem jXk (t : ℝ) (x : (slice W t).carrier) :
    ∃ i, ∃ ht : t ∈ (ba2 W L i).interval,
      ∃ y, (ba2 W L i).forward t ht y = x := by
  classical
  have htW : t ∈ W.interval := x.property.1
  by_cases htS : t ∈ F.lG
  · let e : ↥(F.lG ∩ W.interval) := ⟨t, htS, htW⟩
    let := W.cm9 t htW
    obtain ⟨y, hy⟩ := (cTI W e).pVv (L t htS htW) x
    exact ⟨Sum.inr ⟨e⟩, (cTI W e).agF, y, hy⟩
  · obtain ⟨a, ha, ht, y, hy⟩ :=
      (Classical.choose_spec (jXi W)).2 t htW htS x
    exact ⟨Sum.inl ⟨⟨a, ha⟩⟩, ht, y, hy⟩
def generalized : uO.{u} where
  slice := slice W
  interval := W.interval
  aJd := W.aJd
  cAw := W.cAw
  aXf := aXf W
  metric := metric W
  connection := connection W
  esJ := fZH.topology (ba2 W L)
  dni := fZH.t2Space (ba2 W L)
    (iAj W L) (jXk W L)
  gxd := fZH.abd (ba2 W L)
    (iAj W L) (jXk W L)
  cf8 := fZH.cf8 (ba2 W L)
  dBs := fZH.dBs (ba2 W L)
    (iAj W L) (jXk W L)
  alS := eye W
  box := ba2 W L
  ctu := fZH.gJJ (ba2 W L)
    (iAj W L)
  bIK := jXk W L
  aAZ := iAj W L
end PoincareMT.alE.bnc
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
  [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
theorem pWd (Q : arM H)
    (cap : nJ (Q.extension.extended.metric T))
    (q : ℝ) (hcap : cap.aan ≤ 2 * H.constant)
    (tW : ∃ x ∈ cap.carrier, 2 * H.constant * q ≤ Q.arD x) :
    ∀ y ∈ cap.carrier, q < Q.arD y := by
  obtain ⟨x, hx, cfY⟩ := tW
  have heq (z) : cap.connection.aF z = Q.arD z := by
    rw [Q.bcI]
    exact cap.connection.aMm _ z
  intro y hy
  by_contra h
  have iAu : Q.arD y ≤ q := le_of_not_gt h
  have hratio := cap.cSp hy hx
  rw [heq x, heq y] at hratio
  have hpos : 0 < Q.arD y := by
    rw [← heq y]
    exact cap.ahx y hy
  have j4 := (mul_le_mul_of_nonneg_right hcap hpos.le).trans
    (mul_le_mul_of_nonneg_left iAu
      (by positivity [H.an2] : 0 ≤ 2 * H.constant))
  exact (not_lt_of_ge cfY) (hratio.trans_le j4)
theorem yb1 (Q : arM H)
    (cap : nJ (Q.extension.extended.metric T))
    (X : Set (Q.extension.extended.slice T).carrier) (q : ℝ)
    (hclosed : IsClosed X)
    (cW : ∀ x ∈ frontier X, Q.arD x = q)
    (nZ : (cap.carrier ∩ X).Nonempty)
    (tW : ∀ x ∈ cap.carrier, q < Q.arD x) :
    cap.carrier ⊆ interior X := by
  have hdisjoint : Disjoint cap.carrier (frontier X) := by
    refine disjoint_left.mpr fun x hx hxf => ?_
    exact (tW x hx).ne' (cW x hxf)
  apply Poincare.Topology.beV
    cap.aNT.isPreconnected hdisjoint
  obtain ⟨x, hx, hxX⟩ := nZ
  refine ⟨x, hx, ?_⟩
  by_contra hxi
  apply disjoint_left.mp hdisjoint hx
  exact ⟨by rwa [hclosed.closure_eq], hxi⟩
theorem yb2 (Q : arM H)
    (cap : nJ (Q.extension.extended.metric T))
    (X : Set (Q.extension.extended.slice T).carrier) (q : ℝ)
    (hclosed : IsClosed X)
    (cW : ∀ x ∈ frontier X, Q.arD x = q)
    (nZ : (cap.carrier ∩ X).Nonempty)
    (hcap : cap.aan ≤ 2 * H.constant)
    (tW : ∃ x ∈ cap.carrier, 2 * H.constant * q ≤ Q.arD x) :
    cap.carrier ⊆ interior X :=
  Q.yb1 cap X q hclosed cW nZ
    (Q.pWd cap q hcap tW)
theorem yb3 (Q : arM H)
    (cap : nJ (Q.extension.extended.metric T))
    (hcap : cap.aan ≤ 2 * H.constant) : 99 < H.constant := by
  linarith [cap.x3C]
theorem yb4 (Q : arM H)
    (hconstant : H.constant ≤ 99) :
    ¬ ∃ cap : nJ (Q.extension.extended.metric T),
      cap.aan ≤ 2 * H.constant := by
  rintro ⟨cap, hcap⟩
  exact (Q.yb3 cap hcap).not_ge hconstant
theorem pWe
    (Q : arM H) (hconstant : H.constant ≤ 99)
    (K : aRs Q.extension) (e : av6 K)
    {x : (Q.extension.extended.slice T).carrier} (hx : x ∈ K.component)
    (hscalar : H.r₀⁻¹ ^ 2 < Q.arD x) :
    ∃ N : aIR Q.extension (anJ * H.epsilon), N.center = x := by
  rcases Q.jXv K e hx hscalar with
    ach | ⟨cap, _, hcap, _, _⟩
  · exact ach
  · exact (Q.yb4 hconstant ⟨cap, hcap⟩).elim
end PoincareMT.arM
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} [Countable ι] {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {K : agd}
  {g₀ : k5} (I : ι → aPV K g)
  (R : ∀ i, aCQ g₀ (I i)) (U : Opens S.carrier) (hU : Nonempty U)
  (hd : Pairwise (fun i j => Disjoint ((I i).aAn : Set S.carrier)
    ((I j).aAn : Set S.carrier)))
  (hc : ∀ i, Disjoint (U : Set S.carrier) (I i).b9.lK)
def cTN (i : ι) :
    Qs (R i).output.carrier (vY I R U hU hd hc).carrier := by
  letI : Nonempty (R i).output.carrier := ⟨(R i).tip⟩
  exact (dra I R U hU hd hc i).toOpenPartialHomeomorph _
@[simp] theorem aflN (i : ι) (x : (R i).output.carrier) :
    cTN I R U hU hd hc i x = blo I R U hU hd hc i x := rfl
@[simp] theorem aflO (i : ι) :
    (cTN I R U hU hd hc i).source = univ := rfl
@[simp] theorem ygq (i : ι) :
    (cTN I R U hU hd hc i).target =
      range (blo I R U hU hd hc i) := by
  simp [cTN]
theorem l8N (i : ι) :
    Qk (𝓡 3) (𝓡 3) ∞ (cTN I R U hU hd hc i).symm
      (cTN I R U hU hd hc i).target := by
  intro y hy
  rw [ygq] at hy
  obtain ⟨x, rfl⟩ := hy
  let h := eWd I R U hU hd hc i x
  apply (h.localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h.localInverse.open_source.mem_nhds h.localInverse_mem_source] with z hz
  have heq := h.localInverse_right_inv hz
  have hs : h.localInverse z ∈ (cTN I R U hU hd hc i).source := mem_univ _
  have hinv := (cTN I R U hU hd hc i).left_inv hs
  change (cTN I R U hU hd hc i).symm
    (blo I R U hU hd hc i (h.localInverse z)) = h.localInverse z at hinv
  rwa [heq] at hinv
theorem pX2 (i : ι) :
    (cTN I R U hU hd hc i).MDifferentiable (𝓡 3) (𝓡 3) := by
  refine ⟨?_, (l8N I R U hU hd hc i).mdifferentiableOn (by simp)⟩
  exact (eWd I R U hU hd hc i).contMDiff.mdifferentiable
    (by simp) |>.mdifferentiableOn
theorem ygo (i : ι)
    {y : (vY I R U hU hd hc).carrier}
    (hy : y ∈ (cTN I R U hU hd hc i).target)
    (v w : Qc (𝓡 3) y) :
    (R i).metric.inner ((cTN I R U hU hd hc i).symm y)
      (mfderiv (𝓡 3) (𝓡 3) (cTN I R U hU hd hc i).symm y v)
      (mfderiv (𝓡 3) (𝓡 3) (cTN I R U hU hd hc i).symm y w) =
        (bUi I R U hU hd hc).inner y v w := by
  let e := cTN I R U hU hd hc i
  have hv := congrArg (fun A => A v)
    ((pX2 I R U hU hd hc i).comp_symm_deriv hy)
  have hw := congrArg (fun A => A w)
    ((pX2 I R U hU hd hc i).comp_symm_deriv hy)
  change mfderiv (𝓡 3) (𝓡 3) e (e.symm y)
    (mfderiv (𝓡 3) (𝓡 3) e.symm y v) = v at hv
  change mfderiv (𝓡 3) (𝓡 3) e (e.symm y)
    (mfderiv (𝓡 3) (𝓡 3) e.symm y w) = w at hw
  have hm := gJX I R U hU hd hc i (e.symm y)
    (mfderiv (𝓡 3) (𝓡 3) e.symm y v) (mfderiv (𝓡 3) (𝓡 3) e.symm y w)
  change (bUi I R U hU hd hc).inner (e (e.symm y))
    (mfderiv (𝓡 3) (𝓡 3) e (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y v))
    (mfderiv (𝓡 3) (𝓡 3) e (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y w)) = _ at hm
  erw [e.right_inv hy, hv, hw] at hm
  exact hm.symm
end PoincareMT.alE.Terminal.Gluing
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.aCQ
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {g : RiemannianMetric 3 M} {K : agd}
  {g₀ : k5} {I : aPV K g}
  (R : aCQ g₀ I)
omit [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] in
theorem jYf :
    Qj (closure (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4))) := by
  rw [← R.jRY]
  apply (adY.byJ g₀
    (by linarith [g₀.s9.radius_pos])).image_of_continuousOn
  apply R.c2I.continuousOn.mono
  intro x hx
  exact lt_of_le_of_lt hx (ENNReal.ofReal_lt_ofReal_iff
    (by linarith [g₀.s9.radius_pos]) |>.mpr (by linarith))
end PoincareMT.aCQ
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
def iAU : Set M := N.cO '' (univ ×ˢ Icc (-1 : ℝ) 1)
theorem jYg : 1 < N.epsilon⁻¹ :=
  (one_lt_inv₀ N.epsilon_pos).mpr (N.aiJ.trans (by norm_num))
theorem ygw : Qj N.iAU := by
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply N.acz.continuousOn.mono
  rintro z ⟨_, ha, hb⟩
  exact ⟨mem_univ _, by linarith [N.jYg], by linarith [N.jYg]⟩
theorem ygx : N.iAU ⊆ N.carrier := by
  rintro x ⟨z, hz, rfl⟩
  exact adY.b6y N z
    ⟨mem_univ _, by linarith [N.jYg, hz.2.1],
      by linarith [N.jYg, hz.2.2]⟩
theorem ygv : N.region (-1) 1 ⊆ N.iAU := by
  intro x hx
  exact ⟨N.dD x, ⟨mem_univ _, hx.2.1.le, hx.2.2.le⟩,
    adY.bk7 N hx.1⟩
theorem ygt : N.lK ⊆ N.region (-1) 1 := by
  intro x hx
  obtain ⟨hxN, hzero⟩ := (adY.b2a N).mp hx
  exact ⟨hxN, by rw [hzero]; norm_num, by rw [hzero]; norm_num⟩
end PoincareMT.d9
namespace PoincareMT.aCQ
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {g : RiemannianMetric 3 M} {K : agd}
  {g₀ : k5} {I : aPV K g}
  (R : aCQ g₀ I)
omit [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] in
theorem ygu :
    Qj (R.collapse '' I.b9.iAU) :=
  I.b9.ygw.image_of_continuousOn
    (R.jRW.mono I.b9.ygx)
end PoincareMT.aCQ
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} [Countable ι] {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {K : agd}
  {g₀ : k5} (I : ι → aPV K g)
  (R : ∀ i, aCQ g₀ (I i)) (U : Opens S.carrier) (hU : Nonempty U)
  (hd : Pairwise (fun i j => Disjoint ((I i).aAn : Set S.carrier)
    ((I j).aAn : Set S.carrier)))
  (hc : ∀ i, Disjoint (U : Set S.carrier) (I i).b9.lK)
theorem yfd (D : aO g) (T : ℝ)
    (hp : aUJ D T) (ht : ∀ i, (I i).time = T) :
    aUJ (bUi I R U hU hd hc).abj T := by
  let DQ := (bUi I R U hU hd hc).abj
  have hbounds (q : (vY I R U hU hd hc).carrier) :
      -6 / (1 + 4 * T) ≤ DQ.aF q ∧
      (0 < DQ.agn q →
        2 * DQ.agn q *
          (Real.log (DQ.agn q) + Real.log (1 + T) - 3) ≤
            DQ.aF q) := by
    rcases jXZ I R U hU hd hc q with ⟨x, rfl⟩ | ⟨i, x, rfl⟩
    · let DU := S.eV7 U g
      have hs : DQ.aF (b2w I R U hU hd hc x) =
          D.aF x.val :=
        (DU.av9 DQ isOpen_univ
          (l8u I R U hU hd hc).contMDiff.contMDiffOn
          (fun y _ a b => (l8v I R U hU hd hc y a b).symm) (mem_univ x)).symm.trans
            (S.l68 U g D x)
      have hn : DQ.agn (b2w I R U hU hd hc x) =
          D.agn x.val :=
        (adY.ddj DU DQ isOpen_univ
          (l8u I R U hU hd hc).contMDiff.contMDiffOn
          (fun y _ a b => (l8v I R U hU hd hc y a b).symm) (mem_univ x)).symm.trans
            (S.l69 U g D x)
      rw [hs, hn]
      exact ⟨hp.2.1 x.val (mem_univ _), hp.2.2 x.val (mem_univ _)⟩
    · have hs := (R i).connection.av9 DQ isOpen_univ
        (eWd I R U hU hd hc i).contMDiff.contMDiffOn
        (fun y _ a b => (gJX I R U hU hd hc i y a b).symm) (mem_univ x)
      have hn := adY.ddj (R i).connection DQ
        isOpen_univ (eWd I R U hU hd hc i).contMDiff.contMDiffOn
        (fun y _ a b => (gJX I R U hU hd hc i y a b).symm) (mem_univ x)
      have hp' : aUJ (R i).connection T := ht i ▸ (R i).amQ
      rw [← hs, ← hn]
      exact ⟨hp'.2.1 x (mem_univ _), hp'.2.2 x (mem_univ _)⟩
  exact ⟨hp.1, fun q _ => (hbounds q).1, fun q _ => (hbounds q).2⟩
end PoincareMT.alE.Terminal.Gluing
end
end
section
noncomputable section
open Set TopologicalSpace Topology Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} [Countable ι] {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {K : agd}
  {g₀ : k5} (I : ι → aPV K g)
  (R : ∀ i, aCQ g₀ (I i)) (U : Opens S.carrier) (hU : Nonempty U)
  (hd : Pairwise (fun i j => Disjoint ((I i).aAn : Set S.carrier)
    ((I j).aAn : Set S.carrier)))
  (hc : ∀ i, Disjoint (U : Set S.carrier) (I i).b9.lK)
def eWf : Option ι → Opens S.carrier
  | none => U
  | some i => (I i).bMM
def fZ5 : ∀ j, eWf I U j → (vY I R U hU hd hc).carrier
  | none => b2w I R U hU hd hc
  | some i => blo I R U hU hd hc i ∘
      (R i).aRt (I i).bMM subset_rfl
theorem yfX (j : Option ι) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fZ5 I R U hU hd hc j) := by
  cases j with
  | none => exact l8u I R U hU hd hc
  | some i =>
    intro x
    exact ((R i).yfm (I i).bMM subset_rfl x).comp
      (𝓡 3) (vY I R U hU hd hc).carrier
      (eWd I R U hU hd hc i _)
theorem yfY (j : Option ι) :
    IsOpenEmbedding (fZ5 I R U hU hd hc j) := by
  cases j with
  | none => exact iAN I R U hU hd hc
  | some i =>
    exact (dra I R U hU hd hc i).comp
      ((R i).yfl (I i).bMM subset_rfl)
variable (ach : Pairwise (fun i j => Disjoint (I i).b9.carrier (I j).b9.carrier))
  (hUn : ∀ i, (U : Set S.carrier) ∩ (I i).b9.carrier = (I i).aAn)
include hUn in
theorem pXT (i : ι) (x : U) (y : (I i).bMM) :
    b2w I R U hU hd hc x =
      blo I R U hU hd hc i ((R i).collapse y.val) ↔ x.val = y.val := by
  constructor
  · intro hxy
    have hx := (jX1 I R U hU hd hc i x).mp
      ⟨(R i).collapse y.val, hxy.symm⟩
    have he := (dra I R U hU hd hc i).injective
      ((eWe I R U hU hd hc i x hx).symm.trans hxy)
    have := congrArg (R i).bm5 he
    simpa only [(R i).b6U ((I i).cvn hx),
      (R i).b6U y.property] using this
  · intro hxy
    have hx : x.val ∈ (I i).aAn := by
      change x.val ∈ ((I i).aAn : Set S.carrier)
      rw [← hUn i]
      exact ⟨x.property, hxy ▸ y.property.1⟩
    rw [← hxy]
    exact eWe I R U hU hd hc i x hx
include ach hUn in
theorem pXU (i j : Option ι)
    (x : eWf I U i) (y : eWf I U j) :
    fZ5 I R U hU hd hc i x = fZ5 I R U hU hd hc j y ↔
      x.val = y.val := by
  cases i with
  | none =>
    cases j with
    | none =>
      exact (iAN I R U hU hd hc).injective.eq_iff.trans
        Subtype.ext_iff
    | some j => exact pXT I R U hU hd hc hUn j x y
  | some i =>
    cases j with
    | none =>
      exact eq_comm.trans ((pXT I R U hU hd hc hUn i y x).trans eq_comm)
    | some j =>
      by_cases hij : i = j
      · subst j
        exact (yfY I R U hU hd hc (some i)).injective.eq_iff.trans
          Subtype.ext_iff
      · constructor
        · intro hxy
          exact False.elim (Set.disjoint_left.mp (jX2 I R U hU hd hc hij)
            ⟨(R i).collapse x.val, rfl⟩ ⟨(R j).collapse y.val, hxy.symm⟩)
        · intro hxy
          exact False.elim (Set.disjoint_left.mp (ach hij) x.property.1
            (hxy ▸ y.property.1))
omit [Countable ι] in
def c3i : Opens S.carrier :=
  ⟨⋃ j, (eWf I U j : Set S.carrier),
    isOpen_iUnion fun j => (eWf I U j).isOpen⟩
omit [Countable ι] in
theorem jYc (j : Option ι) :
    (eWf I U j : Set S.carrier) ⊆ c3i I U :=
  fun _ hx => mem_iUnion.mpr ⟨j, hx⟩
def aRt (x : S.carrier) : (vY I R U hU hd hc).carrier := by
  classical
  exact if hx : x ∈ c3i I U then
    fZ5 I R U hU hd hc (Classical.choose (mem_iUnion.mp hx))
      ⟨x, Classical.choose_spec (mem_iUnion.mp hx)⟩
  else b2w I R U hU hd hc (Classical.choice hU)
include ach hUn in
theorem iAS (j : Option ι) (x : eWf I U j) :
    aRt I R U hU hd hc x.val = fZ5 I R U hU hd hc j x := by
  unfold aRt
  split_ifs with hx
  · exact (pXU I R U hU hd hc ach hUn _ j _ x).mpr rfl
  · exact False.elim (hx (jYc I U j x.property))
include ach hUn in
theorem jYd (x : U) :
    aRt I R U hU hd hc x.val = b2w I R U hU hd hc x :=
  iAS I R U hU hd hc ach hUn none x
include ach hUn in
theorem fZ6 (i : ι) (x : S.carrier) (hx : x ∈ (I i).bMM) :
    aRt I R U hU hd hc x = blo I R U hU hd hc i ((R i).collapse x) :=
  iAS I R U hU hd hc ach hUn (some i) ⟨x, hx⟩
include ach hUn in
theorem l8I : Set.InjOn (aRt I R U hU hd hc)
    (c3i I U) := by
  intro x hx y hy hxy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  rw [iAS I R U hU hd hc ach hUn i ⟨x, hi⟩,
    iAS I R U hU hd hc ach hUn j ⟨y, hj⟩] at hxy
  exact (pXU I R U hU hd hc ach hUn i j _ _).mp hxy
include ach hUn in
theorem jYe (x : S.carrier) (hx : x ∈ c3i I U) :
    Qr (𝓡 3) (𝓡 3) ∞ (aRt I R U hU hd hc) x := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  have heq : aRt I R U hU hd hc ∘
      (Subtype.val : eWf I U j → S.carrier) =
        fZ5 I R U hU hd hc j :=
    funext (iAS I R U hU hd hc ach hUn j)
  exact (Poincare.auM (𝓡 3)
    (eWf I U j) ⟨x, hj⟩).of_comp (by
      rw [heq]
      exact yfX I R U hU hd hc j ⟨x, hj⟩)
include ach hUn in
theorem iAT : Qk (𝓡 3) (𝓡 3) ∞
    (aRt I R U hU hd hc) (c3i I U) :=
  fun x hx => (jYe I R U hU hd hc ach hUn x hx).contMDiffAt.contMDiffWithinAt
def gJ4 : (vY I R U hU hd hc).carrier → S.carrier :=
  letI : Nonempty S.carrier := hU.map Subtype.val
  Function.invFunOn (aRt I R U hU hd hc) (c3i I U)
include ach hUn in
theorem yfZ (x : S.carrier) (hx : x ∈ c3i I U) :
    gJ4 I R U hU hd hc (aRt I R U hU hd hc x) = x := by
  let : Nonempty S.carrier := hU.map Subtype.val
  exact (l8I I R U hU hd hc ach hUn).leftInvOn_invFunOn hx
theorem yf0 (y : (vY I R U hU hd hc).carrier)
    (hy : y ∈ aRt I R U hU hd hc '' (c3i I U : Set S.carrier)) :
    gJ4 I R U hU hd hc y ∈ c3i I U := by
  let : Nonempty S.carrier := hU.map Subtype.val
  exact Function.invFunOn_mem hy
theorem pXV (y : (vY I R U hU hd hc).carrier)
    (hy : y ∈ aRt I R U hU hd hc '' (c3i I U : Set S.carrier)) :
    aRt I R U hU hd hc (gJ4 I R U hU hd hc y) = y := by
  let : Nonempty S.carrier := hU.map Subtype.val
  exact Function.invFunOn_eq hy
include ach hUn in
theorem yf1 (x : S.carrier) (hx : x ∈ c3i I U) :
    Qo (𝓡 3) (𝓡 3) ∞ (gJ4 I R U hU hd hc)
      (aRt I R U hU hd hc x) := by
  let hf := jYe I R U hU hd hc ach hUn x hx
  have hmem : ∀ᶠ y in 𝓝 (aRt I R U hU hd hc x),
      hf.localInverse y ∈ c3i I U :=
    hf.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
      ((c3i I U).isOpen.mem_nhds
        (by rwa [hf.localInverse_left_inv hf.localInverse_mem_target]))
  apply hf.localInverse_contMDiffAt.congr_of_eventuallyEq
  filter_upwards [hmem, hf.localInverse_eventuallyEq_right] with y hy hey
  have eyl : y ∈ aRt I R U hU hd hc '' (c3i I U : Set S.carrier) :=
    ⟨hf.localInverse y, hy, hey⟩
  exact l8I I R U hU hd hc ach hUn
    (yf0 I R U hU hd hc y eyl) hy
    ((pXV I R U hU hd hc y eyl).trans hey.symm)
include ach hUn in
theorem yf2 : Qk (𝓡 3) (𝓡 3) ∞
    (gJ4 I R U hU hd hc)
    (aRt I R U hU hd hc '' (c3i I U : Set S.carrier)) := by
  rintro y ⟨x, hx, rfl⟩
  exact (yf1 I R U hU hd hc ach hUn x hx).contMDiffWithinAt
end PoincareMT.alE.Terminal.Gluing
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aCQ
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {g : RiemannianMetric 3 M} {K : agd}
  {g₀ : k5} {I : aPV K g}
  (R : aCQ g₀ I)
def foG (_R : aCQ g₀ I)
    (q : aZ × Ico (0 : ℝ) 1) : axX I.b9.epsilon :=
  (q.1, ⟨I.b9.epsilon⁻¹ * q.2.val, by
    have he := inv_pos.mpr I.b9.epsilon_pos
    constructor
    · exact (neg_lt_zero.mpr he).trans_le (mul_nonneg he.le q.2.property.1)
    · simpa only [mul_one] using mul_lt_mul_of_pos_left q.2.property.2 he⟩)
def foH (_R : aCQ g₀ I)
    (z : axX I.b9.epsilon) (hz : 0 ≤ z.2.val) :
    aZ × Ico (0 : ℝ) 1 :=
  (z.1, ⟨I.b9.epsilon * z.2.val, mul_nonneg I.b9.epsilon_pos.le hz, by
    simpa only [mul_inv_cancel₀ I.b9.epsilon_pos.ne'] using
      mul_lt_mul_of_pos_left z.2.property.2 I.b9.epsilon_pos⟩)
omit [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] in
theorem yft : Qu R.foG := by
  apply Continuous.prodMk continuous_fst
  exact (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
omit [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] in
@[simp] theorem yfu (q : aZ × Ico (0 : ℝ) 1) :
    R.foH (R.foG q)
      (mul_nonneg (inv_nonneg.mpr I.b9.epsilon_pos.le) q.2.property.1) = q := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  change I.b9.epsilon * (I.b9.epsilon⁻¹ * q.2.val) = q.2.val
  rw [← mul_assoc, mul_inv_cancel₀ I.b9.epsilon_pos.ne', one_mul]
omit [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] in
@[simp] theorem yfv
    (z : axX I.b9.epsilon) (hz : 0 ≤ z.2.val) :
    R.foG (R.foH z hz) = z := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  change I.b9.epsilon⁻¹ * (I.b9.epsilon * z.2.val) = z.2.val
  rw [← mul_assoc, inv_mul_cancel₀ I.b9.epsilon_pos.ne', one_mul]
def cTM (z : axX I.b9.epsilon) : R.output.carrier :=
  if hz : z.2.val < 0 then R.collapse (I.b9.coordinate z)
  else (R.drb.symm (R.foH z (le_of_not_gt hz))).val.val
theorem gJ1 (z : axX I.b9.epsilon) (hz : z.2.val < 0) :
    R.cTM z = R.collapse (I.b9.coordinate z) := dif_pos hz
theorem fZ4 (z : axX I.b9.epsilon) (hz : 0 ≤ z.2.val) :
    R.cTM z = (R.drb.symm (R.foH z hz)).val.val :=
  dif_neg (not_lt.mpr hz)
theorem yfw (z : axX I.b9.epsilon) (hz : z.2.val = 0) :
    R.cTM z = R.collapse (I.b9.coordinate z) := by
  rw [R.fZ4 z hz.ge]
  have jU : R.foH z hz.ge = (z.1, ⟨0, by constructor <;> norm_num⟩) := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    change I.b9.epsilon * z.2.val = 0
    rw [hz, mul_zero]
  rw [jU, R.yfx, I.b9.cO_eq]
  rw [hz]
theorem l8C (z : axX I.b9.epsilon) (hz : z.2.val ≤ 0) :
    R.cTM z = R.collapse (I.b9.coordinate z) := by
  rcases hz.eq_or_lt with hz | hz
  · exact R.yfw z hz
  · exact R.gJ1 z hz
theorem pXJ (z : axX I.b9.epsilon) : R.cTM z ≠ R.tip := by
  by_cases hz : z.2.val < 0
  · rw [R.gJ1 z hz]
    apply R.iAP
    change (I.b9.coordinate z).val ∈ I.b9.region (-I.b9.epsilon⁻¹) 0
    exact ⟨(I.b9.coordinate z).property, by
      rw [I.b9.dD_left]
      exact ⟨z.2.property.1, hz⟩⟩
  · rw [R.fZ4 z (le_of_not_gt hz)]
    exact (R.drb.symm _).property
theorem yfy : Qu R.cTM := by
  let A : Set (axX I.b9.epsilon) := {z | z.2.val ≤ 0}
  let B : Set (axX I.b9.epsilon) := {z | 0 ≤ z.2.val}
  have hA : IsClosed A := isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  have hB : IsClosed B := isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  have hneg : Ql R.cTM A := by
    apply (R.jRW.comp_continuous
      (continuous_subtype_val.comp I.b9.coordinate.continuous)
      (fun z => (I.b9.coordinate z).property)).continuousOn.congr
    exact fun z hz => R.l8C z hz
  have hpos : Ql R.cTM B := by
    rw [continuousOn_iff_continuous_domRestrict]
    have aae : Qu (fun z : B => R.foH z.val z.property) := by
      apply Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
      apply Continuous.subtype_mk
      exact continuous_const.mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    apply ((continuous_subtype_val.comp continuous_subtype_val).comp
      (R.drb.symm.continuous.comp aae)).congr
    intro z
    exact (R.fZ4 z.val z.property).symm
  rw [← continuousOn_univ]
  have hcover : A ∪ B = univ := by
    ext z
    exact iff_true_intro (le_total z.2.val 0)
  rw [← hcover]
  exact hneg.union_of_isClosed hpos hA hB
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
  (E : amG F.n5 F.aj5 F.parameters
    (ajG.slice F T C R) (ajG.metric F T C R) T)
  [Nonempty C.carrier] (hC : Qj (univ : Set C.carrier))
  (hRP : chd C) (hB : ENNReal.ofReal T < B)
  (aBT : B ≠ ⊤ → ∀ L s : ℝ, s < B.toReal →
    ∃ t ∈ Ioo (max T s) B.toReal, ∃ x : C.carrier,
      L < (R.connection t).iQ x)
  (hE : ∀ a b hab hJ hfree, ∀ s t : ℝ, ∀ hs : s ∈ Icc a b, ∀ ht : t ∈ Icc a b,
    ∀ hs' : s ∈ Ico E.kQ T, ∀ ht' : t ∈ Ico E.kQ T, ∀ x,
      (ajG.bAT F T C R I.azJ hab hJ hfree).transport
        ⟨s, hs⟩ ⟨t, ht⟩ (E.abr ⟨s, hs'⟩ x) = E.abr ⟨t, ht'⟩ x)
def extension : aC8 F where
  extended := flow I C R E hC hRP hB aBT hE
  bhC := bhC I hB
  alW := rfl
  aZ0 := rfl
  a1T := rfl
  identify := fun t ht => ajG.bel F T C R t (I.azJ ▸ ht).2
  amg := fun t ht x v w =>
    ajG.jXs F T C R t (I.azJ ▸ ht).2 x v w
  bXF := by
    intro t ht
    change t ∈ insert T F.lG ↔ t ∈ F.lG
    simp only [mem_insert_iff, (I.azJ ▸ ht).2.ne, false_or]
  eaU := by
    intro a b hab hJ hfree hJ' aGM s t x
    exact ajG.fZN F T C R I.azJ hab hJ' aGM
      (I.azJ ▸ hJ ⟨hab.le, le_rfl⟩).2 hJ hfree s t x
  dcH := by
    intro U hU _hne _hne' hU'
    change (event I C R E U hU').kQ = (F.event U hU).kQ
    rw [foN I C R E U hU hU']
    rfl
  evS := by
    intro U hU hU' _hne _hne'
    change _ = (event I C R E U hU').at5
    rw [foN I C R E U hU hU']
    exact ajG.pXn F T C R U hU
      (I.azJ ▸ F.aiI hU).2
  eaV := by
    intro U hU hU' _hne _hne'
    have hUT : U < T := (I.azJ ▸ F.aiI hU).2
    change ∀ (t : Ico (F.event U hU).kQ U) (ht : t.1 ∈ F.vO)
      (ht' : t.1 ∈ Ico (event I C R E U hU').kQ U),
      (fun x => ((event I C R E U hU').abr ⟨t.1, ht'⟩).symm
        (ajG.bel F T C R t.1 (I.azJ ▸ ht).2
          ((F.event U hU).abr t x))) '' (F.event U hU).acu =
        (event I C R E U hU').acu
    rw [foN I C R E U hU hU']
    intro t ht ht'
    refine (Set.image_congr (fun x _ => ?_)).trans
      (ajG.jXS F T C R U hU hUT)
    exact ajG.jXU F T C R U hU hUT t x
  eaW := by
    intro U hU hU' _hne _hne'
    have hUT : U < T := (I.azJ ▸ F.aiI hU).2
    change ∀ (t : Ico (F.event U hU).kQ U) (ht : t.1 ∈ F.vO)
      (ht' : t.1 ∈ Ico (event I C R E U hU').kQ U),
      ∀ x ∈ (F.event U hU).acu,
      ajG.bel F T C R U hUT ((F.event U hU).abT.map x) =
        (event I C R E U hU').abT.map
          (((event I C R E U hU').abr ⟨t.1, ht'⟩).symm
            (ajG.bel F T C R t.1 (I.azJ ▸ ht).2
              ((F.event U hU).abr t x)))
    rw [foN I C R E U hU hU']
    intro t ht ht' x _hx
    exact (ajG.pXo F T C R U hU hUT x).symm.trans
      (congrArg (ajG.cnZ F T C R U hU hUT).abT.map
        (ajG.jXU F T C R U hU hUT t x).symm)
  eTh := by
    intro U hU _he _he' _hU'
    obtain ⟨x⟩ := I.b2v U (F.aiI hU)
    exact isEmptyElim x
theorem l8j :
    fUc (extension I C R E hC hRP hB aBT hE) := by
  constructor
  · intro U hU _hne _hne' hU'
    change eTn (F.event U hU) (event I C R E U hU')
    rw [foN I C R E U hU hU']
    exact ajG.pXp F T C R U hU
      (I.azJ ▸ F.aiI hU).2
  · intro U hU _he _he' _hU'
    obtain ⟨x⟩ := I.b2v U (F.aiI hU)
    exact isEmptyElim x
end PoincareMT.alE.bpd
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M51
variable {A : l5.{u}}
theorem wCP
    (g : RiemannianMetric 3 A.carrier) (q : A.carrier) (a b : Fin 3)
    {p : Qa ℝ (Fin 3)} (hp : p ∈ (extChartAt (𝓡 3) q).target) :
    Qn ℝ ∞ (bmZ g q a b) p := by
  have hc := (g.apf q).contDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hp)
  exact (hc.clm_apply contDiffAt_const).clm_apply contDiffAt_const
theorem wCQ
    (g : ℝ → RiemannianMetric 3 A.carrier) (g₀ : RiemannianMetric 3 A.carrier)
    {T : ℝ} (hlim : a6T A A g g₀ id univ T)
    (q : A.carrier) {K : Set (Qa ℝ (Fin 3))} (hK : Qj K)
    (htarget : K ⊆ (extChartAt (𝓡 3) q).target)
    {α : Type*} {l : Filter α} {t : α → ℝ} (ht : Tendsto t l (𝓝[<] T))
    {z : α → Qa ℝ (Fin 3)}
    {p : Qa ℝ (Fin 3)} (hp : p ∈ K) (hz : Tendsto z l (𝓝[K] p))
    (k : ℕ) (a b : Fin 3) :
    Tendsto (fun i => iteratedFDeriv ℝ k (bmZ (g (t i)) q a b) (z i)) l
      (𝓝 (iteratedFDeriv ℝ k (bmZ g₀ q a b) p)) := by
  let J := fun s y => iteratedFDeriv ℝ k (bmZ (g s) q a b) y
  let J₀ := iteratedFDeriv ℝ k (bmZ g₀ q a b)
  have hcoeff : bd6 g₀
      (fun z => id ((extChartAt (𝓡 3) q).symm z)) a b =
      bmZ g₀ q a b := rfl
  have yJ : Tendsto (fun i => J (t i) (z i) - J₀ (z i)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro eta jh
    obtain ⟨d, hd, hbound⟩ := hlim q (mem_univ q) K hK htarget
      (subset_univ _) k a b eta jh
    have htime : Ioo (T - d) T ∈ 𝓝[<] T :=
      (nhdsLT_basis T).mem_of_mem (by linarith)
    filter_upwards [ht htime, hz self_mem_nhdsWithin] with i hi hzi
    simpa only [dist_zero_right, J, J₀, hcoeff] using hbound (t i) hi.1 hi.2 (z i) hzi
  have fUj : Tendsto (fun i => J₀ (z i)) l (𝓝 (J₀ p)) :=
    ((wCP g₀ q a b (htarget hp)).continuousAt_iteratedFDeriv
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).continuousWithinAt.tendsto.comp hz
  have hsum := yJ.add fUj
  simpa only [sub_add_cancel, zero_add] using hsum
end PoincareMT.M51
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
theorem iz3.ysg
    {F : kW.{u}} {J : Set ℝ} {r C : ℝ}
    (h : iz3 F J r C) :
    l6F F J r C := by
  intro a b hab hJ hS x t ht hR
  let B := F.am3 a b hab hJ hS
  let tB : Set.Icc a b := ⟨t, ht.2.1.le, ht.2.2.le⟩
  have hscalar := B.jY5 tB (F.connection t) x
  have anG : r⁻¹ ^ 2 ≤ (F.connection t).aF (B.identify tB x) := by
    rw [hscalar]
    exact hR
  have hbound := (h t ht.1 (hJ tB.2) (B.identify tB x) anG).2
  rw [B.ysO tB (F.connection t) x,
    B.jZa tB (F.connection t) x, hscalar] at hbound
  refine ⟨(B.flow.connection t).laplacian (B.flow.connection t).aF x +
    2 * (B.flow.connection t).z6 x, ?_, hbound⟩
  exact (B.flow.dQG t tB.2 x).hasDerivAt
    (Icc_mem_nhds ht.2.1 ht.2.2)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u v w
namespace PoincareMT
namespace M48
theorem l38 {X : Type u} {Y : Type v} {Z : Type w}
    (e : X ≃ Y) (U : Set Y) (a : X → Z) (b : Y → Z)
    (hab : ∀ x, a x = b (e x)) :
    Set.range (fun x : e ⁻¹' U => a x.1) = Set.range (fun y : U => b y.1) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨e x, x.property⟩, (hab x).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨⟨e.symm y, by simp [y.property]⟩, ?_⟩
    simpa using hab (e.symm y)
end M48
namespace aI5
variable {M : Type u} {N : Type v}
  [Qb M] [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [T3Space M] [Qf M] [Qg M]
  [Qb N] [Qd (Qa ℝ (Fin 3)) N]
  [Qe (𝓡 3) ∞ N] [T3Space N] [Qf N] [Qg N]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
  {e : Qx (𝓡 3) (𝓡 3) M N ∞}
  (H : aI5 g h e 1)
include H
theorem c18 (D : aO g) (D' : aO h) (x : M) :
    D.aF x = D'.aF (e x) := by
  simpa only [div_one] using (H.scalar_eq D D' x).symm
theorem maZ (D : aO g) (D' : aO h)
    (U : Set N) (a : ℝ → ℝ) :
    Set.range (fun x : e ⁻¹' U => a (D.aF x.1)) =
      Set.range (fun y : U => a (D'.aF y.1)) :=
  M48.l38 e.toEquiv U (fun x => a (D.aF x))
    (fun y => a (D'.aF y)) (fun x => congrArg a (H.c18 D D' x))
theorem fS4 (D : aO g) (D' : aO h) (U : Set N) :
    aem g D (e ⁻¹' U) = aem h D' U := by
  unfold aem
  exact congrArg sSup (H.maZ D D' U id)
theorem evf (x : M) (r : ℝ) : g.ball x r = e ⁻¹' h.ball (e x) r := by
  have hi : e '' g.ball x r = h.ball (e x) r := by simpa using H.ceW x r
  rw [← hi]
  exact (Set.preimage_image_eq _ (show Function.Injective e from e.injective)).symm
theorem gDc (U : Set N) :
    m7 g (e ⁻¹' U) = m7 h U := by
  have hr : Real.rpow 1 (((3 : ℕ) : ℝ) / 2) = 1 := Real.one_rpow _
  simpa only [hr, ENNReal.ofReal_one, one_mul,
    Set.image_preimage_eq _ (show Function.Surjective e from e.surjective)] using
    (H.b4V (e ⁻¹' U)).symm
theorem p1C (U : Set N) (x y : M) :
    adk g (e ⁻¹' U) x y = adk h U (e x) (e y) := by
  unfold adk
  congr 1
  ext L
  constructor
  · rintro ⟨γ, hγ, h0, h1, hU, rfl⟩
    refine ⟨e ∘ γ, (e.contMDiff.of_le (by simp)).comp_contMDiffOn hγ,
      by simp [h0], by simp [h1], ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact hU ⟨s, hs, rfl⟩
    · simpa using (H.fFG 0 1 (by norm_num) γ hγ).symm
  · rintro ⟨γ, hγ, h0, h1, hU, rfl⟩
    have hγ' := (e.symm.contMDiff.of_le (by simp)).comp_contMDiffOn hγ
    refine ⟨e.symm ∘ γ, hγ', by simp [h0], by simp [h1], ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      simpa using hU ⟨s, hs, rfl⟩
    · simpa [Function.comp_def] using H.fFG 0 1 (by norm_num) (e.symm ∘ γ) hγ'
theorem inY (U : Set N) :
    aog g (e ⁻¹' U) = aog h U := by
  unfold aog
  congr 1
  ext L
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨(⟨e x, x.property⟩, ⟨e y, y.property⟩),
      (H.p1C U x y).symm⟩
  · rintro ⟨⟨x, y⟩, rfl⟩
    refine ⟨(⟨e.symm x, by simp [x.property]⟩,
      ⟨e.symm y, by simp [y.property]⟩), ?_⟩
    simpa using H.p1C U (e.symm x) (e.symm y)
theorem lER (he : ame g h e 1)
    (D : aO g) (D' : aO h) (x : M) :
    aje g D x = aje h D' (e x) := by
  let L := e.mfderivToContinuousLinearEquiv (by simp) x
  have hL (v : Qc (𝓡 3) x) : L v = mfderiv (𝓡 3) (𝓡 3) e x v := rfl
  have hscalar : D'.aF ∘ e = D.aF := by
    funext y
    exact (H.c18 D D' y).symm
  have hd (v : Qc (𝓡 3) x) :
      mvfderiv (𝓡 3) D'.aF (e x) (L v) =
        mvfderiv (𝓡 3) D.aF x v := by
    rw [hL, ← mvfderiv_comp_apply x
      ((M48.jK1 D').mdifferentiable (by simp) _)
      (e.contMDiff.mdifferentiable (by simp) _), hscalar]
  unfold aje
  congr 1
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨⟨L v, ?_⟩, congrArg abs (hd v)⟩
    rw [hL, he, one_mul]
    exact v.property
  · rintro ⟨v, rfl⟩
    have hv : g.inner x (L.symm v.1) (L.symm v.1) = 1 := by
      have hi := he x (L.symm v.1) (L.symm v.1)
      change h.inner (e x) (L (L.symm v.1)) (L (L.symm v.1)) = _ at hi
      simpa only [L.apply_symm_apply, one_mul, v.property] using hi.symm
    refine ⟨⟨L.symm v.1, hv⟩, ?_⟩
    simpa only [L.apply_symm_apply] using congrArg abs (hd (L.symm v.1)).symm
theorem lES (he : ame g h e 1)
    (D : aO g) (D' : aO h) (x : M) :
    D.laplacian D.aF x + 2 * D.z6 x =
      D'.laplacian D'.aF (e x) + 2 * D'.z6 (e x) := by
  have hs : D'.aF ∘ e = D.aF := by
    funext y
    exact (H.c18 D D' y).symm
  rw [H.jZa he D D', H.p1w he D D'
    D'.aF (M48.jK1 D'), hs]
end aI5
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.Proofs.wI
structure bcN (F : kW.{u}) (O : adG F) where
  time : ℝ
  agF : time ∈ abg O
  vO : time ∈ F.vO
  center : (F.slice time).carrier
  gKh : ¬ auT F time center
  radius : ℝ
  radius_pos : 0 < radius
  euZ : radius ≤ F.parameters.epsilon
  cylinder : rJ F (F.slice time) time 1
    (Icc (-radius ^ 2) 0) ((F.metric time).ball center radius)
  based : ∀ h y, y ∈ (F.metric time).ball center radius →
    HEq (cylinder.forward 0 h y) y
  curvature : ∀ s hs y, y ∈ (F.metric time).ball center radius →
    (F.connection (time + s / 1)).iQ
      (cylinder.forward s hs y) ≤ radius⁻¹ ^ 2
def bcN.window {F : kW.{u}} {O : adG F}
    (D : bcN F O) : al9 F :=
  F.fkU D.time
    (D.cylinder.pYo D.radius_pos) D.vO ⟨D.center⟩
structure ccb {F : kW.{u}} {O : adG F}
    (D : bcN F O) where
  e9 : cnN D.window
  agF : D.time ∈ e9.history.generalized.interval
  center : (e9.history.generalized.slice D.time).carrier
  bfG : e9.history.history.forward D.time agF center = D.center
  cylinder : abI e9.history.generalized
    (e9.history.generalized.slice D.time) D.time 1
    (Icc (-(D.radius / 2) ^ 2) 0)
    ((e9.history.generalized.metric D.time).ball center (D.radius / 2))
  afN : Icc (D.time - (D.radius / 2) ^ 2) D.time ⊆
    e9.history.generalized.interval
  based : ∀ h y,
    y ∈ (e9.history.generalized.metric D.time).ball center (D.radius / 2) →
    cylinder.aaF 0 h y = (⟨D.time, y⟩ : e9.history.generalized.point)
  curvature : ∀ s hs y,
    y ∈ (e9.history.generalized.metric D.time).ball center (D.radius / 2) →
    e9.history.generalized.aPX (cylinder.aaF s hs y) ≤
      (D.radius / 2)⁻¹ ^ 2
  dBv : Qj (closure
    ((e9.geometry.toacL.slices D.time).abN.ball
      ((e9.geometry.ag2 D.time).identification center)
      (D.radius / 2)))
structure blj {X : Type u} [Qb X]
    {time : X → ℝ} {I : mO}
    (G : wN 3 X time I)
    (T start : ℝ) (x : G.Point) where
  barrier : ℝ
  gKc : 3 * Real.sqrt (T - start) < barrier
  cage : Set G.Point
  fny : Qj cage
  fYd : ∀ tau : ℝ, 0 < tau → tau ≤ T - start → ∀ y : G.Point,
    ∀ path : zH G T 0 tau x y,
      ag5 G path < barrier → MapsTo path.curve (Icc 0 tau) cage
structure dUS {X : Type u} [Qb X]
    {time : X → ℝ} {I : mO}
    (G : wN 3 X time I)
    (T start : ℝ) (x : G.Point) (bnb : blj G T start x) where
  region : Set G.Point
  l0k : ∀ y, y ∈ region ↔
    G.e9.rW y ∈ Ico start T ∧
    ∃ path : zH G T 0 (T - G.e9.rW y) x y,
      ag5 G path < bnb.barrier
  agF : ∀ y ∈ region, G.e9.rW y ∈ Ico start T
  bi9 : ∃ U : Set G.Point, IsOpen U ∧
    region = U ∩ G.e9.rW ⁻¹' Ico start T
  minimizing : ∀ y ∈ region,
    ∃ path : zH G T 0 (T - G.e9.rW y) x y,
      ajV path
  pYW : ∀ t ∈ Ico start T, ∃ y ∈ region,
    G.e9.rW y = t ∧
    aMx G T 0 (T - t) x y ≤ 3 * Real.sqrt (T - t) ∧
    ∀ z ∈ region, G.e9.rW z = t →
      aMx G T 0 (T - t) x y ≤ aMx G T 0 (T - t) x z
  ykb : ∀ a b : ℝ, Icc a b ⊆ Ico start T →
    Qj {y : G.Point | y ∈ region ∧ G.e9.rW y ∈ Icc a b ∧
      ∀ z ∈ region, G.e9.rW z = G.e9.rW y →
        aMx G T 0 (T - G.e9.rW y) x y ≤
          aMx G T 0 (T - G.e9.rW y) x z}
def pZg {F : kW.{u}} {O : adG F}
    {D : bcN F O} (H : ccb D) : Prop :=
  ∀ tau : ℝ, 0 < tau →
    ∀ ht : D.time - tau ∈ H.e9.history.generalized.interval,
    ∀ y : (H.e9.history.generalized.slice (D.time - tau)).carrier,
    Nonempty (zH H.e9.geometry.toacL D.time 0 tau
      ((H.e9.geometry.ag2 D.time).identification H.center).val
      ((H.e9.geometry.ag2 (D.time - tau)).identification y).val) →
    ¬ auT F (D.time - tau)
      (H.e9.history.history.forward (D.time - tau) ht y)
def cCv {K : agd} (p : afC K)
    {F : kW.{u}} (O : adG F)
    (old : apF p F O) (A eta theta : ℝ) : Prop :=
  ∀ (t : ℝ) (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier],
    t ∈ abg O → wO (p.i - 1) ≤ t →
    ∀ j : Fin (F.event t hT).w6,
      bJn F (O.aUS old.alW)
        t hT j A eta theta
end PoincareMT.Proofs.wI
end
