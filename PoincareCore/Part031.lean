/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright 2026 The DifferentialGeometry contributors -/
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Preorder.Finite
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import PoincareCore.Part026
import PoincareCore.Part027
import PoincareCore.Part028
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => HasCompactSupport
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => ContDiff
local notation:max "Qg" => ContDiffOn
local notation:max "Qh" => IsCompact
local notation:max "Qi" => TendstoUniformlyOn
local notation:max "Qj" => ChartedSpace
local notation:max "Qk" => ContinuousOn
local notation:max "Ql" => ContMDiffOn
local notation:max "Qm" => NormedSpace
local notation:max "Qn" => IsManifold
local notation:max "Qo" => Continuous
local notation:max "Qp" => AddCircle
local notation:max "Qq" => CompleteSpace
local notation:max "Qr" => HasDerivWithinAt
local notation:max "Qs" => ContMDiff
local notation:max "Qt" => MeasurableSpace
local notation:max "Qu" => HasDerivAt
local notation:max "Qv" => OpenPartialHomeomorph
local notation:max "Qw" => MetricSpace
local notation:max "Qx" => IsContinuousRiemannianBundle
local notation:max "Qy" => DifferentiableAt
local notation:max "Qz" => BorelSpace
local notation:max "Ja" => IsLocalDiffeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set
open scoped unitInterval
namespace VanKampen
variable {X : Type*} [Qc X] (U V : Set X)
def inclusion : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
theorem dvo (hU : IsOpen U) (hV : IsOpen V) : ∀ i, IsOpen (cover U V i) := by
  intro i
  cases i
  · exact hU
  · exact hV
omit [Qc X] in
theorem dvp (hcover : U ∪ V = univ) : univ ⊆ ⋃ i, cover U V i := by
  intro x _
  have hx : x ∈ U ∪ V := hcover.symm ▸ mem_univ x
  rcases hx with hx | hx
  · exact mem_iUnion.mpr ⟨false, hx⟩
  · exact mem_iUnion.mpr ⟨true, hx⟩
variable (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hUV : IsSimplyConnected (U ∩ V)) (b : U) (hb : b.1 ∈ V)
noncomputable def jdD : FundamentalGroup X b.1 →* FundamentalGroup U b :=
  ((d2m U V hUV b hb).global (dvo U V hU hV)
    (dvp U V hcover)).toMonoidHom b.1
noncomputable def nK5 : FundamentalGroup U b :=
  dLS U V hUV b hb b (Joined.refl b)
set_option backward.isDefEq.respectTransparency false in
theorem snb :
    (jdD U V hU hV hcover hUV b hb).comp
        (FundamentalGroup.map (inclusion U) b) =
      (MulAut.conj (G := FundamentalGroup U b)
        (nK5 U V hUV b hb)⁻¹).toMonoidHom := by
  ext q
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
    let L := d2m U V hUV b hb
    change MulOpposite.unop (L.extend (dvo U V hU hV) (dvp U V hcover)
      (p.map (inclusion U).continuous).toContinuousMap) = _
    rw [L.fyw (dvo U V hU hV) (dvp U V hcover) _ false
      (fun t => (p t).2)]
    change MulOpposite.unop (gkp U V hUV b hb
      (p.map (inclusion U).continuous).toContinuousMap) = _
    rw [gkq U V hUV b hb _ (fun t => (p t).2)]
    have hp : (p.map (inclusion U).continuous).toContinuousMap.bRn U
        (fun t => (p t).2) = p.toContinuousMap := by ext t; rfl
    rw [hp, Path.Homotopic.Quotient.nb9,
      Path.Homotopic.Quotient.dKn b _ _ (Joined.refl b) (Joined.refl b)]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    rfl
end VanKampen
end
section
open CategoryTheory
open scoped BigOperators
universe u
namespace Poincare.Topology
noncomputable section
variable {X : Type u} [Qc X]
private def dwQ {m n : Nat} (f : Fin (m + 1) → Fin (n + 1)) :
    C(anC m, anC n) :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩
private theorem nKt {l m n : Nat}
    (f : Fin (m + 1) → Fin (n + 1)) (g : Fin (l + 1) → Fin (m + 1)) :
    (dwQ f).comp (dwQ g) = dwQ (f ∘ g) := by
  apply ContinuousMap.ext
  intro z
  exact stdSimplex.map_comp_apply g f z
private theorem front_eq (p q : Nat) : cFT p q =
    dwQ (Fin.castLE (Nat.le_add_left (q + 1) p)) := rfl
private theorem back_eq (p q : Nat) : dwR p q =
    dwQ (fun i =>
      Fin.cast (congrArg Nat.succ (Nat.add_comm q p)) (Fin.natAdd q i)) := rfl
private theorem gkj (n : Nat) (i : Fin (n + 2)) : bN2 n i =
    dwQ i.succAbove := rfl
private def vertex {n : Nat} (a : Fin (n + 1)) :
    C(anC 0, anC n) := dwQ ![a]
private def edge {n : Nat} (a b : Fin (n + 1)) :
    C(anC 1, anC n) := dwQ ![a, b]
private def triangle {n : Nat} (a b c : Fin (n + 1)) :
    C(anC 2, anC n) := dwQ ![a, b, c]
private def tetrahedron {n : Nat} (a b c d : Fin (n + 1)) :
    C(anC 3, anC n) := dwQ ![a, b, c, d]
private theorem sl9 {n : Nat} (f : Fin 1 → Fin (n + 1)) :
    dwQ f = vertex (f 0) := by
  congr 1
  funext i
  fin_cases i
  rfl
private theorem aeTA {n : Nat} (f : Fin 2 → Fin (n + 1)) :
    dwQ f = edge (f 0) (f 1) := by
  congr 1
  funext i
  fin_cases i <;> rfl
private theorem sma {n : Nat} (f : Fin 3 → Fin (n + 1)) :
    dwQ f = triangle (f 0) (f 1) (f 2) := by
  congr 1
  funext i
  fin_cases i <;> rfl
private theorem aeTB {n : Nat} (f : Fin 4 → Fin (n + 1)) :
    dwQ f = tetrahedron (f 0) (f 1) (f 2) (f 3) := by
  congr 1
  funext i
  fin_cases i <;> rfl
private theorem e8k {n : Nat} (s : C(anC (n + 1), X)) :
    (zY X).d (n + 1) n (ako s (ULift.up 1)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        ako (s.comp (bN2 n i)) (ULift.up 1) := by
  let ev : (akY.{u} ⟶ (zY X).X n) →+
      (zY X).X n :=
    { toFun := fun f => f.hom (ULift.up 1)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  simpa only [map_sum, map_zsmul, ev] using!
    congrArg ev (dLM s)
private theorem hom_smul {A B : ModuleCat.{u} Int} (f : A ⟶ B) (a : Int) (z : A) :
    f (a • z) = a • f z := map_zsmul f.hom.toAddMonoidHom a z
private def coeval (q : Nat) (phi : (aWQ X).X q) :
    (zY X).X q →+ Int :=
  (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toAddEquiv.toAddMonoidHom.comp
    (show (zY X).X q ⟶ akY from phi).hom.toAddMonoidHom
private theorem e8l (p q : Nat) (s : C(anC (p + q), X))
    (phi : (aWQ X).X q) :
    aMR p q (ako s (ULift.up 1)) phi =
      coeval q phi (ako (s.comp (cFT p q))
        (ULift.up 1)) •
          ako (s.comp (dwR p q)) (ULift.up 1) := by
  simpa only [coeval, AddMonoidHom.comp_apply] using! gkk p q s phi
private theorem nKu (q : Nat) (phi : (aWQ X).X q)
    (c : (zY X).X (q + 1)) :
    coeval (q + 1) ((aWQ X).d q (q + 1) phi) c =
      coeval q phi ((zY X).d (q + 1) q c) := rfl
private theorem aeTC (s : C(anC 3, X))
    (phi : (aWQ X).X 2) :
    (zY X).d 1 0
      (aMR 1 2 (ako s (ULift.up 1)) phi) =
    aMR 0 2 ((zY X).d 3 2
      (ako s (ULift.up 1))) phi -
    aMR 0 3 (ako s (ULift.up 1))
      ((aWQ X).d 2 3 phi) := by
  rw [e8l, e8k, e8l]
  simp only [hom_smul, map_sum, LinearMap.sum_apply, nKu]
  rw [e8k (s.comp (dwR 1 2)),
    e8k (s.comp (cFT 0 3))]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    pow_zero, pow_succ, mul_neg, mul_one, add_zero, neg_neg,
    one_smul, neg_one_zsmul, map_add, map_neg,
    cqD 0 2, e8l 0 2]
  simp only [front_eq, back_eq, gkj, ContinuousMap.comp_assoc, nKt]
  simp only [sl9, sma]
  let v (a : Fin 4) := ako (s.comp (vertex a)) (ULift.up 1)
  let t (a b c : Fin 4) := ako (s.comp (triangle a b c)) (ULift.up 1)
  change coeval 2 phi (t 0 1 2) • (v 3 + -v 2) =
    (coeval 2 phi (t 1 2 3) • v 3 + (-(coeval 2 phi (t 0 2 3) • v 3) +
      (coeval 2 phi (t 0 1 3) • v 3 + -(coeval 2 phi (t 0 1 2) • v 2)))) -
    (coeval 2 phi (t 1 2 3) + (-coeval 2 phi (t 0 2 3) +
      (coeval 2 phi (t 0 1 3) + -coeval 2 phi (t 0 1 2)))) • v 3
  simp only [zsmul_add, zsmul_neg, add_zsmul, neg_zsmul]
  abel
private theorem aeTD (s : C(anC 4, X))
    (phi : (aWQ X).X 2) :
    (zY X).d 2 1
      (aMR 2 2 (ako s (ULift.up 1)) phi) =
    aMR 1 2 ((zY X).d 4 3
      (ako s (ULift.up 1))) phi -
    aMR 1 3 (ako s (ULift.up 1))
      ((aWQ X).d 2 3 phi) := by
  rw [e8l, e8k, e8l]
  simp only [hom_smul, map_sum, LinearMap.sum_apply, nKu]
  rw [e8k (s.comp (dwR 2 2)),
    e8k (s.comp (cFT 1 3))]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    pow_zero, pow_succ, mul_neg, mul_one, add_zero, neg_neg,
    one_smul, neg_one_zsmul, map_add, map_neg,
    cqD 1 2, e8l 1 2]
  simp only [front_eq, back_eq, gkj, ContinuousMap.comp_assoc, nKt]
  simp only [aeTA, sma]
  let e (a b : Fin 5) := ako (s.comp (edge a b)) (ULift.up 1)
  let t (a b c : Fin 5) := ako (s.comp (triangle a b c)) (ULift.up 1)
  change coeval 2 phi (t 0 1 2) • (e 3 4 + (-e 2 4 + e 2 3)) =
    (coeval 2 phi (t 1 2 3) • e 3 4 + (-(coeval 2 phi (t 0 2 3) • e 3 4) +
      (coeval 2 phi (t 0 1 3) • e 3 4 + (-(coeval 2 phi (t 0 1 2) • e 2 4) +
        coeval 2 phi (t 0 1 2) • e 2 3)))) -
    (coeval 2 phi (t 1 2 3) + (-coeval 2 phi (t 0 2 3) +
      (coeval 2 phi (t 0 1 3) + -coeval 2 phi (t 0 1 2)))) • e 3 4
  simp only [zsmul_add, zsmul_neg, add_zsmul, neg_zsmul]
  abel
private theorem aeTE (s : C(anC 4, X))
    (phi : (aWQ X).X 3) :
    (zY X).d 1 0
      (aMR 1 3 (ako s (ULift.up 1)) phi) =
    aMR 0 4 (ako s (ULift.up 1))
      ((aWQ X).d 3 4 phi) -
    aMR 0 3 ((zY X).d 4 3
      (ako s (ULift.up 1))) phi := by
  rw [e8l, e8l, e8k]
  simp only [hom_smul, map_sum, LinearMap.sum_apply, nKu]
  rw [e8k (s.comp (dwR 1 3)),
    e8k (s.comp (cFT 0 4))]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    pow_zero, pow_succ, mul_neg, mul_one, add_zero, neg_neg,
    one_smul, neg_one_zsmul, map_add, map_neg,
    cqD 0 3, e8l 0 3]
  simp only [front_eq, back_eq, gkj, ContinuousMap.comp_assoc, nKt]
  simp only [sl9, aeTB]
  let v (a : Fin 5) := ako (s.comp (vertex a)) (ULift.up 1)
  let t (a b c d : Fin 5) :=
    ako (s.comp (tetrahedron a b c d)) (ULift.up 1)
  change coeval 3 phi (t 0 1 2 3) • (v 4 + -v 3) =
    (coeval 3 phi (t 1 2 3 4) + (-coeval 3 phi (t 0 2 3 4) +
      (coeval 3 phi (t 0 1 3 4) + (-coeval 3 phi (t 0 1 2 4) +
        coeval 3 phi (t 0 1 2 3))))) • v 4 -
    (coeval 3 phi (t 1 2 3 4) • v 4 + (-(coeval 3 phi (t 0 2 3 4) • v 4) +
      (coeval 3 phi (t 0 1 3 4) • v 4 + (-(coeval 3 phi (t 0 1 2 4) • v 4) +
        coeval 3 phi (t 0 1 2 3) • v 3))))
  simp only [zsmul_add, zsmul_neg, add_zsmul, neg_zsmul]
  abel
private def e8m (p q : Nat) (phi : (aWQ X).X q) :
    (zY X).X (p + q) →+ (zY X).X p where
  toFun c := aMR p q c phi
  map_zero' := by simp only [map_zero, LinearMap.zero_apply]
  map_add' c d := congrArg
    (fun f : (aWQ X).X q →ₗ[Int] (zY X).X p => f phi)
      ((aMR p q).map_add c d)
private theorem nKv {A : Type u} [AddCommGroup A] (n : Nat)
    (F G : (zY X).X n →+ A)
    (h : ∀ s : C(anC n, X),
      F (ako s (ULift.up 1)) =
        G (ako s (ULift.up 1)))
    (c : (zY X).X n) : F c = G c := by
  classical
  rw [cFP n c]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  let a := aCU X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change F (ako s a) = G (ako s a)
  rw [ha, hom_smul, map_zsmul, map_zsmul, h]
theorem nKh (c : (zY X).X 3)
    (phi : (aWQ X).X 2) :
    (zY X).d 1 0 (aMR 1 2 c phi) =
      aMR 0 2 ((zY X).d 3 2 c) phi -
        aMR 0 3 c ((aWQ X).d 2 3 phi) := by
  let d := ((zY X).d 3 2).hom.toAddMonoidHom
  exact nKv 3 (((zY X).d 1 0).hom.toAddMonoidHom.comp
    (e8m 1 2 phi))
    (((e8m 0 2 phi).comp d) - e8m 0 3 ((aWQ X).d 2 3 phi))
    (fun s => aeTC s phi) c
theorem aeTx (c : (zY X).X 4)
    (phi : (aWQ X).X 2) :
    (zY X).d 2 1 (aMR 2 2 c phi) =
      aMR 1 2 ((zY X).d 4 3 c) phi -
        aMR 1 3 c ((aWQ X).d 2 3 phi) := by
  let d := ((zY X).d 4 3).hom.toAddMonoidHom
  exact nKv 4 (((zY X).d 2 1).hom.toAddMonoidHom.comp
    (e8m 2 2 phi))
    (((e8m 1 2 phi).comp d) - e8m 1 3 ((aWQ X).d 2 3 phi))
    (fun s => aeTD s phi) c
theorem aeTz (c : (zY X).X 4)
    (phi : (aWQ X).X 3) :
    (zY X).d 1 0 (aMR 1 3 c phi) =
      aMR 0 4 c ((aWQ X).d 3 4 phi) -
        aMR 0 3 ((zY X).d 4 3 c) phi := by
  let d := ((zY X).d 4 3).hom.toAddMonoidHom
  exact nKv 4 (((zY X).d 1 0).hom.toAddMonoidHom.comp
    (e8m 1 3 phi))
    (e8m 0 4 ((aWQ X).d 3 4 phi) - (e8m 0 3 phi).comp d)
    (fun s => aeTE s phi) c
end
end Poincare.Topology
end
section
open CategoryTheory Limits
open scoped BigOperators
universe u
namespace Poincare.Topology
noncomputable section
variable {X : Type u} [Qc X]
theorem aeT2 (A : Set X) (p q : Nat)
    (c : (zY X).X (p + q))
    (hc : c ∈ LinearMap.range ((ahU A).f (p + q)).hom)
    (phi : (aWQ X).X q) :
    aMR p q c phi ∈ LinearMap.range ((ahU A).f p).hom := by
  classical
  have hsupport := (cd0 A (p + q) c).mp hc
  rw [cFP (p + q) c]
  simp only [map_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro s hs
  let a := aCU X (p + q) c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  have hg : ako s a =
      a.down • ako s (ULift.up 1) := by
    conv_lhs => rw [ha, map_zsmul]
  change aMR p q (ako s a) phi ∈ _
  rw [hg, cqD]
  apply AddSubgroup.zsmul_mem (LinearMap.range
    ((ahU A).f p).hom).toAddSubgroup
  rw [gkk]
  apply AddSubgroup.zsmul_mem (LinearMap.range
    ((ahU A).f p).hom).toAddSubgroup
  apply g5q
  rintro _ ⟨z, rfl⟩
  exact hsupport s hs ⟨dwR p q z, rfl⟩
end
end Poincare.Topology
end
section
noncomputable section
open CategoryTheory Limits
universe u v
namespace Poincare.Topology
private theorem slM
    (K : ChainComplex (ModuleCat.{u} Int) Nat) (n : Nat) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔
      ∃ b : K.X (n + 1), K.d (n + 1) n b = K.iCycles n z := by
  let T := ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ (n + 1) n)
  have hT : T.Exact := T.exact_of_g_is_cokernel
    (K.homologyIsCokernel (n + 1) n (by simp))
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff T).mp hT z hz
    refine ⟨b, ?_⟩
    have he := congrArg (K.iCycles n) hb
    simpa only [T, ← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using he
  · rintro ⟨b, hb⟩
    have hb' : K.toCycles (n + 1) n b = z := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      simpa only [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using hb
    rw [← hb']
    exact congrArg (fun q => q b) (K.toCycles_comp_homologyπ (n + 1) n)
private theorem aeST
    {X : Type u} [Qc X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat)
    (c : (zY X).X n)
    (hc : (zY X).d n (n - 1) c = 0)
    (cQ : c ∈ awu U n)
    (b : (zY X).X (n + 1))
    (hb : (zY X).d (n + 1) n b = c) :
    ∃ b' : (zY X).X (n + 1),
      b' ∈ awu U (n + 1) ∧
      (zY X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := nJT U hU hcover (n + 1) b
  let K := zY X
  let S := jc4 X k
  let H := kEO X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (awu U (n + 1)).add_mem hk
      (aeSL U k n (n + 1) c cQ), ?_⟩
  have hbS : K.d (n + 1) n (S.f (n + 1) b) = S.f n c := by
    have he := congrArg (fun q => q b) (S.comm (n + 1) n)
    change K.d (n + 1) n (S.f (n + 1) b) = S.f n (K.d (n + 1) n b) at he
    rw [hb] at he
    exact he
  rw [map_add, hbS]
  have he := congrArg (fun q => q c) (H.comm n)
  rw [HomologicalComplex.id_f] at he
  cases n with
  | zero =>
      rw [dNext_eq_zero H.hom 0 (by simp),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel 1 0 from rfl)] at he
      change c = 0 + K.d 1 0 (H.hom 0 1 c) + S.f 0 c at he
      rw [zero_add] at he
      exact (add_comm _ _).trans he.symm
  | succ m =>
      rw [dNext_eq H.hom (show (ComplexShape.down Nat).Rel (m + 1) m from rfl),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel (m + 2) (m + 1) from rfl)] at he
      change c = H.hom m (m + 1) (K.d (m + 1) m c) +
        K.d (m + 2) (m + 1) (H.hom (m + 1) (m + 2) c) + S.f (m + 1) c at he
      have hc' : K.d (m + 1) m c = 0 := by simpa using hc
      rw [hc', map_zero, zero_add] at he
      exact (add_comm _ _).trans he.symm
variable {X : Type u} [Qc X] {I : Type v}
theorem aeSU
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (a8l U) n) := by
  let K := zY X
  let L := bYM U
  let f := a8l U
  have hi (z : L.cycles n) :
      K.iCycles n (HomologicalComplex.cyclesMap f n z) =
        f.f n (L.iCycles n z) := by
    exact congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i f n)
  have hπ (z : L.cycles n) :
      K.homologyπ n (HomologicalComplex.cyclesMap f n z) =
        HomologicalComplex.homologyMap f n (L.homologyπ n z) := by
    exact (congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := f) (i := n))).symm
  have hinj : Function.Injective (HomologicalComplex.homologyMap f n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).mp inferInstance y
    have hz0 : K.homologyπ n (HomologicalComplex.cyclesMap f n z) = 0 := by
      rw [hπ, hz, hy]
    obtain ⟨b, hb⟩ := (slM K n _).mp hz0
    rw [hi] at hb
    let c := L.iCycles n z
    have hc : K.d n (n - 1) (f.f n c) = 0 := by
      have he := congrArg (fun q => q c) (f.comm n (n - 1))
      change K.d n (n - 1) (f.f n c) = f.f (n - 1) (L.d n (n - 1) c) at he
      have hcz : L.d n (n - 1) c = 0 :=
        congrArg (fun q => q z) (L.iCycles_d n (n - 1))
      rw [hcz, map_zero] at he
      exact he
    obtain ⟨b', aeSV, hb'⟩ := aeST U hU hcover n
      (f.f n c) hc c.property b hb
    have cy5 : L.homologyπ n z = 0 := by
      apply (slM L n z).mpr
      refine ⟨⟨b', aeSV⟩, ?_⟩
      apply Subtype.ext
      exact hb'
    exact hz.symm.trans cy5
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f n) := by
    intro y
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance y
    obtain ⟨k, hk⟩ := nJT U hU hcover n (K.iCycles n z)
    let S := jc4 X k
    let z' := HomologicalComplex.cyclesMap S n z
    have hi' : K.iCycles n z' = S.f n (K.iCycles n z) :=
      congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i S n)
    let c : L.X n := ⟨K.iCycles n z', by rw [hi']; exact hk⟩
    have hc : (L.sc n).g c = 0 := by
      apply Subtype.ext
      exact congrArg (fun q => q z') (K.iCycles_d n ((ComplexShape.down Nat).next n))
    let w : L.cycles n := (L.sc n).cyclesMk c hc
    have hw : L.iCycles n w = c := (L.sc n).i_cyclesMk c hc
    have mMB : HomologicalComplex.cyclesMap f n w = z' := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      rw [hi, hw]
      rfl
    refine ⟨L.homologyπ n w, ?_⟩
    rw [← hπ, mMB]
    have hS : HomologicalComplex.homologyMap S n = 𝟙 _ := by
      simpa only [HomologicalComplex.homologyMap_id] using
        (kEO X k).homologyMap_eq n |>.symm
    have he := congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := S) (i := n))
    rw [hS] at he
    exact he.symm.trans hz
  let : Mono (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.mono_iff_injective _).mpr hinj
  let : Epi (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _
theorem nJ1
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (a8l U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact aeSU U hU hcover n
end Poincare.Topology
end
end
section
open Set Filter
open scoped ContDiff Topology
namespace Poincare
private theorem ad5P (δ : ℝ) (hδ : 0 < δ) (x y : ℝ)
    (hx : bH8 δ hδ x y + 2 * δ < x) :
    (1 - deriv (bsJ δ hδ) (x - y)) / 2 = 0 := by
  have nW := nAJ δ hδ x y
  have o8 : y + δ < x := by
    rcases le_total x y with h | h
    · rw [min_eq_left h] at nW
      linarith
    · rw [min_eq_right h] at nW
      linarith
  have hd : Qu (fun t => bH8 δ hδ t y) 0 x := by
    apply (hasDerivAt_const x y).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt continuousAt_id o8] with t ht
    dsimp only [id_eq] at ht
    rw [sac δ hδ (by
      rw [abs_of_nonneg (by linarith : 0 ≤ t - y)]
      linarith), min_eq_right (by linarith)]
  exact (ad5F δ hδ x y).unique hd
private theorem ad5Q (δ : ℝ) (hδ : 0 < δ) (x y : ℝ)
    (hy : bH8 δ hδ x y + 2 * δ < y) :
    (1 + deriv (bsJ δ hδ) (x - y)) / 2 = 0 := by
  have nW := nAJ δ hδ x y
  have o8 : x + δ < y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h] at nW
      linarith
    · rw [min_eq_right h] at nW
      linarith
  have hd : Qu (bH8 δ hδ x) 0 y := by
    apply (hasDerivAt_const y x).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt continuousAt_id o8] with t ht
    dsimp only [id_eq] at ht
    rw [ad5A, sac δ hδ (by
      rw [abs_of_nonneg (by linarith : 0 ≤ t - x)]
      linarith), min_eq_right (by linarith)]
  exact (ad5G δ hδ x y).unique hd
theorem n9V
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (f : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (hi : bH7 δ hδ n f + 2 * n * δ < f i) :
    bSn δ hδ n f i = 0 := by
  induction n with
  | zero =>
    simp only [bH7, Nat.cast_zero, mul_zero, zero_mul, add_zero,
      Fin.fin_one_eq_zero i, lt_self_iff_false] at hi
  | succ n ih =>
    refine Fin.cases (fun hi => ?_) (fun i hi => ?_) i hi
    · apply ad5P
      have hn : 0 ≤ (n : ℝ) * δ := by positivity
      change bH8 δ hδ (f 0) (bH7 δ hδ n (Fin.tail f)) +
        2 * (n + 1 : ℕ) * δ < f 0 at hi
      push_cast at hi
      linarith
    · change ((1 + deriv (bsJ δ hδ)
          (f 0 - bH7 δ hδ n (Fin.tail f))) / 2) *
        bSn δ hδ n (Fin.tail f) i = 0
      by_cases ht : bH7 δ hδ (n + 1) f + 2 * δ <
          bH7 δ hδ n (Fin.tail f)
      · rw [ad5Q δ hδ _ _ ht, zero_mul]
      · rw [ih (Fin.tail f) i (by
          push_cast at hi
          dsimp only [Fin.tail]
          linarith), mul_zero]
end Poincare
end
section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
variable {E E' F : Type*}
  [Qe E] [Qm ℝ E]
  [Qe E'] [Qm ℝ E']
  [Qe F] [Qm ℝ F]
theorem hhY
    (e : E' ≃L[ℝ] E) (f : E → F) (m : ℕ) (x : E') :
    iteratedFDeriv ℝ m (f ∘ e) x =
      (iteratedFDeriv ℝ m f (e x)).compContinuousLinearMap
        (fun _ => e.toContinuousLinearMap) := by
  simpa only [preimage_univ, iteratedFDerivWithin_univ] using
    e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (e x)) m
theorem fgZ
    (e : E' ≃L[ℝ] E) (f : E → F) (m : ℕ) (x : E') :
    ‖iteratedFDeriv ℝ m (f ∘ e) x‖ ≤
      ‖iteratedFDeriv ℝ m f (e x)‖ * ‖e.toContinuousLinearMap‖ ^ m := by
  rw [hhY]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ m f (e x)).norm_compContinuousLinearMap_le
      (fun _ : Fin m => e.toContinuousLinearMap)
theorem aeLi
    (e : E' ≃L[ℝ] E) {f : ℕ → E → F} {f₀ : E → F} {K : Set E'} (m : ℕ)
    (nQ : Qi (fun k => iteratedFDeriv ℝ m (f k))
      (iteratedFDeriv ℝ m f₀) atTop (e '' K)) :
    Qi (fun k => iteratedFDeriv ℝ m (f k ∘ e))
      (iteratedFDeriv ℝ m (f₀ ∘ e)) atTop K := by
  have hcomp := (nQ.comp e).mono (subset_preimage_image (⇑e) K)
  have h := (ContinuousMultilinearMap.compContinuousLinearMapL
    (F := F) (fun _ : Fin m => e.toContinuousLinearMap)).uniformContinuous.comp_tendstoUniformlyOn hcomp
  change Qi (fun k x => iteratedFDeriv ℝ m (f k ∘ e) x)
    (fun x => iteratedFDeriv ℝ m (f₀ ∘ e) x) atTop K
  simp_rw [hhY]
  exact h
theorem eSi
    (e : E' ≃L[ℝ] E) {U : Set E} {f : ℕ → E → F} {f₀ : E → F}
    (nQ : ∀ m K, Qh K → K ⊆ U → Qi
      (fun k => iteratedFDeriv ℝ m (f k)) (iteratedFDeriv ℝ m f₀) atTop K) :
    ∀ m K, Qh K → K ⊆ e ⁻¹' U → Qi
      (fun k => iteratedFDeriv ℝ m (f k ∘ e))
      (iteratedFDeriv ℝ m (f₀ ∘ e)) atTop K := by
  intro m K hK hKU
  exact aeLi e m
    (nQ m (e '' K) (hK.image e.continuous) (image_subset_iff.mpr hKU))
theorem si8
    (e : E' ≃L[ℝ] E) {U : Set E} {f : ℕ → E → F} {f₀ : E → F} :
    (∀ m K, Qh K → K ⊆ e ⁻¹' U → Qi
      (fun k => iteratedFDeriv ℝ m (f k ∘ e))
      (iteratedFDeriv ℝ m (f₀ ∘ e)) atTop K) ↔
    (∀ m K, Qh K → K ⊆ U → Qi
      (fun k => iteratedFDeriv ℝ m (f k)) (iteratedFDeriv ℝ m f₀) atTop K) := by
  refine ⟨fun h => ?_, eSi e⟩
  have wL := eSi e.symm h
  simpa [Function.comp_def] using wL
theorem fTm
    (e : E' ≃L[ℝ] E) {U : Set E} {f : ℕ → E → F}
    (hlocal : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (f k) W) :
    ∀ x ∈ e ⁻¹' U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (f k ∘ e) W := by
  intro x hx
  obtain ⟨W, hW, hxW, hks⟩ := hlocal (e x) hx
  exact ⟨e ⁻¹' W, hW.preimage e.continuous, hxW,
    hks.mono fun k hk => hk.comp_continuousLinearMap e.toContinuousLinearMap⟩
theorem si9
    (e : E' ≃L[ℝ] E) {U : Set E} {f : ℕ → E → F} :
    (∀ x ∈ e ⁻¹' U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (f k ∘ e) W) ↔
    (∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (f k) W) := by
  refine ⟨fun h => ?_, fTm e⟩
  have wL := fTm e.symm h
  simpa [Function.comp_def] using wL
theorem aeLj
    (e : E ≃L[ℝ] E') {U : Set F} {f : ℕ → F → E} {f₀ : F → E}
    (nQ : ∀ m K, Qh K → K ⊆ U → Qi
      (fun k => iteratedFDeriv ℝ m (f k)) (iteratedFDeriv ℝ m f₀) atTop K) :
    ∀ m K, Qh K → K ⊆ U → Qi
      (fun k => iteratedFDeriv ℝ m (e ∘ f k))
      (iteratedFDeriv ℝ m (e ∘ f₀)) atTop K := by
  intro m K hK hKU
  let L := (e.continuousMultilinearMapCongrRight (fun _ : Fin m => F)).toContinuousLinearMap
  have h := L.uniformContinuous.comp_tendstoUniformlyOn (nQ m K hK hKU)
  change Qi (fun k x => iteratedFDeriv ℝ m (e ∘ f k) x)
    (fun x => iteratedFDeriv ℝ m (e ∘ f₀) x) atTop K
  simp_rw [ContinuousLinearEquiv.iteratedFDeriv_comp_left]
  exact h
theorem fkf
    [FiniteDimensional ℝ E]
    {G H : Type*} [Qe G] [Qm ℝ G]
    [Qe H] [Qm ℝ H] [FiniteDimensional ℝ H]
    {U : Set E} (hU : IsOpen U) (B : F →L[ℝ] G →L[ℝ] H)
    {f : ℕ → E → F} {f₀ : E → F} {g : ℕ → E → G} {g₀ : E → G}
    (hf₀ : Qg ℝ ∞ f₀ U) (hg₀ : Qg ℝ ∞ g₀ U)
    (bmT : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (f k) W)
    (bMm : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (g k) W)
    (aO6 : ∀ m K, Qh K → K ⊆ U → Qi
      (fun k => iteratedFDeriv ℝ m (f k)) (iteratedFDeriv ℝ m f₀) atTop K)
    (bq4 : ∀ m K, Qh K → K ⊆ U → Qi
      (fun k => iteratedFDeriv ℝ m (g k)) (iteratedFDeriv ℝ m g₀) atTop K) :
    (∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (fun y => B (f k y) (g k y)) W) ∧
      ∀ m K, Qh K → K ⊆ U → Qi
        (fun k => iteratedFDeriv ℝ m (fun y => B (f k y) (g k y)))
        (iteratedFDeriv ℝ m (fun y => B (f₀ y) (g₀ y))) atTop K := by
  let e := (toEuclidean (E := E)).symm
  obtain ⟨hlocal, nQ⟩ := nIB
    (hU.preimage e.continuous) B
    (hf₀.comp_continuousLinearMap e.toContinuousLinearMap)
    (hg₀.comp_continuousLinearMap e.toContinuousLinearMap)
    (fTm e bmT)
    (fTm e bMm)
    (eSi e aO6)
    (eSi e bq4)
  refine ⟨?_, (si8 e).mp nQ⟩
  have wL := (si9
    (f := fun k y => B (f k y) (g k y)) e).mp
    (fun x hx => let ⟨W, hW, hxW, _, hks⟩ := hlocal x hx; ⟨W, hW, hxW, hks⟩)
  intro x hx
  obtain ⟨W, hW, hxW, hks⟩ := wL x hx
  exact ⟨U ∩ W, hU.inter hW, ⟨hx, hxW⟩, inter_subset_left,
    hks.mono fun k hk => hk.mono inter_subset_right⟩
theorem jN0
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {f : ℕ → E → F} {g : ℕ → E → E} {f₀ : E → F} {g₀ : E → E}
    (hf₀ : Qg ℝ ∞ f₀ U) (hg₀ : Qg ℝ ∞ g₀ V)
    (hgU : MapsTo g₀ V U)
    (bmT : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (f k) W)
    (bMm : ∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (g k) W)
    (aO6 : ∀ m K, Qh K → K ⊆ U → Qi
      (fun k => iteratedFDeriv ℝ m (f k)) (iteratedFDeriv ℝ m f₀) atTop K)
    (bq4 : ∀ m K, Qh K → K ⊆ V → Qi
      (fun k => iteratedFDeriv ℝ m (g k)) (iteratedFDeriv ℝ m g₀) atTop K) :
    (∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (f k ∘ g k) W) ∧
      ∀ m K, Qh K → K ⊆ V → Qi
        (fun k => iteratedFDeriv ℝ m (f k ∘ g k))
        (iteratedFDeriv ℝ m (f₀ ∘ g₀)) atTop K := by
  let e := (toEuclidean (E := E)).symm
  have aeLk := aeLj e.symm
    (eSi e bq4)
  have aeLl : ∀ x ∈ e ⁻¹' V, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (e.symm ∘ (g k ∘ e)) W := by
    intro x hx
    obtain ⟨W, hW, hxW, hks⟩ :=
      fTm e bMm x hx
    exact ⟨W, hW, hxW, hks.mono fun k hk => e.symm.contDiff.comp_contDiffOn hk⟩
  have hgU' : MapsTo (e.symm ∘ (g₀ ∘ e)) (e ⁻¹' V) (e ⁻¹' U) := by
    intro x hx
    simpa only [mem_preimage, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
      using hgU hx
  obtain ⟨hlocal, nQ⟩ := sja
    (hU.preimage e.continuous) (hV.preimage e.continuous)
    (hf₀.comp_continuousLinearMap e.toContinuousLinearMap)
    (e.symm.contDiff.comp_contDiffOn (hg₀.comp_continuousLinearMap e.toContinuousLinearMap)) hgU'
    (fTm e bmT) aeLl
    (eSi e aO6) aeLk
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at hlocal nQ
  refine ⟨?_, (si8 e).mp nQ⟩
  have wL := (si9
    (f := fun k => f k ∘ g k) e).mp
    (fun x hx => let ⟨W, hW, hxW, _, hks⟩ := hlocal x hx; ⟨W, hW, hxW, hks⟩)
  intro x hx
  obtain ⟨W, hW, hxW, hks⟩ := wL x hx
  exact ⟨V ∩ W, hV.inter hW, ⟨hx, hxW⟩, inter_subset_left,
    hks.mono fun k hk => hk.mono inter_subset_right⟩
theorem wG0
    [FiniteDimensional ℝ E]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {B : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ} {B₀ : E → E →L[ℝ] E →L[ℝ] ℝ}
    {a : ℕ → E → E} {a₀ : E → E}
    (hB₀ : Qg ℝ ∞ B₀ U) (ha₀ : Qg ℝ ∞ a₀ V)
    (haU : MapsTo a₀ V U)
    (bfK : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (B k) W)
    (cC4 : ∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (a k) W)
    (bfW : ∀ m K, Qh K → K ⊆ U → Qi
      (fun k => iteratedFDeriv ℝ m (B k)) (iteratedFDeriv ℝ m B₀) atTop K)
    (bDe : ∀ m K, Qh K → K ⊆ V → Qi
      (fun k => iteratedFDeriv ℝ m (a k)) (iteratedFDeriv ℝ m a₀) atTop K) :
    (∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ ∀ᶠ k in atTop,
      Qg ℝ ∞ (fun y => (B k (a k y)).bilinearComp
        (fderiv ℝ (a k) y) (fderiv ℝ (a k) y)) W) ∧
      ∀ m K, Qh K → K ⊆ V → Qi
        (fun k => iteratedFDeriv ℝ m (fun y => (B k (a k y)).bilinearComp
          (fderiv ℝ (a k) y) (fderiv ℝ (a k) y)))
        (iteratedFDeriv ℝ m (fun y => (B₀ (a₀ y)).bilinearComp
          (fderiv ℝ a₀ y) (fderiv ℝ a₀ y))) atTop K := by
  let T := E →L[ℝ] E →L[ℝ] ℝ
  let : Qe T := inferInstance
  let : Qm ℝ T := inferInstance
  let : Qe (E →L[ℝ] E) := inferInstance
  let : Qm ℝ (E →L[ℝ] E) := inferInstance
  let flip : T →L[ℝ] T :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let op : T →L[ℝ] (E →L[ℝ] E) →L[ℝ] T :=
    (ContinuousLinearMap.compL ℝ (E →L[ℝ] E) T T flip).comp
      (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ))
  have hop (b : T) (A : E →L[ℝ] E) : op b A = (b.comp A).flip := rfl
  obtain ⟨c3u, dUs⟩ := jN0 hU hV hB₀ ha₀ haU
    bfK cC4 bfW bDe
  have hC₀ : Qg ℝ ∞ (B₀ ∘ a₀) V := hB₀.comp ha₀ haU
  have hd₀ : Qg ℝ ∞ (fderiv ℝ a₀) V :=
    ha₀.fderiv_of_isOpen hV (by simp)
  have czL : ∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (fderiv ℝ (a k)) W := by
    intro x hx
    obtain ⟨W, hW, hxW, hks⟩ := cC4 x hx
    exact ⟨W, hW, hxW, hks.mono fun k hk => hk.fderiv_of_isOpen hW (by simp)⟩
  have cTa : ∀ m K, Qh K → K ⊆ V → Qi
      (fun k => iteratedFDeriv ℝ m (fderiv ℝ (a k)))
      (iteratedFDeriv ℝ m (fderiv ℝ a₀)) atTop K :=
    fun m K hK hKV => dj5 m (bDe (m + 1) K hK hKV)
  obtain ⟨eWO, dEz⟩ := fkf hV op hC₀ hd₀
    (fun x hx => let ⟨W, hW, hxW, _, hks⟩ := c3u x hx; ⟨W, hW, hxW, hks⟩)
    czL dUs cTa
  have cIQ : Qg ℝ ∞ (fun y => op (B₀ (a₀ y)) (fderiv ℝ a₀ y)) V :=
    op.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hC₀ hd₀
  have kJ := fkf hV op cIQ hd₀
    (fun x hx => let ⟨W, hW, hxW, _, hks⟩ := eWO x hx; ⟨W, hW, hxW, hks⟩)
    czL dEz cTa
  simpa only [hop, Function.comp_apply, ContinuousLinearMap.bilinearComp] using kJ
end Poincare.Analysis.Calculus
end
section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
variable {E F G : Type*}
  [Qe E] [Qm ℝ E]
  [Qe F] [Qm ℝ F]
  [Qe G] [Qm ℝ G]
theorem aeLr
    (L : F →L[ℝ] G) {U : Set E} {f : ℕ → E → F}
    (hlocal : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (f k) W) :
    ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (L ∘ f k) W := by
  intro x hx
  obtain ⟨W, hW, hxW, hks⟩ := hlocal x hx
  exact ⟨W, hW, hxW, hks.mono fun _ hk => hk.continuousLinearMap_comp L⟩
theorem eSh
    (L : F →L[ℝ] G) {U : Set E} (hU : IsOpen U)
    {f : ℕ → E → F} {f₀ : E → F} (hf₀ : Qg ℝ ∞ f₀ U)
    (hlocal : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (f k) W)
    (nQ : ∀ m K, Qh K → K ⊆ U → Qi
      (fun k => iteratedFDeriv ℝ m (f k)) (iteratedFDeriv ℝ m f₀) atTop K) :
    (∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (L ∘ f k) W) ∧
      ∀ m K, Qh K → K ⊆ U → Qi
        (fun k => iteratedFDeriv ℝ m (L ∘ f k))
        (iteratedFDeriv ℝ m (L ∘ f₀)) atTop K := by
  refine ⟨aeLr L hlocal, ?_⟩
  intro m K hK hKU
  have h := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin m => E) F G L).uniformContinuous.comp_tendstoUniformlyOn
      (nQ m K hK hKU)
  apply (h.congr ?_).congr_right ?_
  · filter_upwards [b6v hK hKU hlocal] with k hk x hx
    exact (L.iteratedFDeriv_comp_left (hk x hx) (by exact_mod_cast le_top)).symm
  · intro x hx
    exact (L.iteratedFDeriv_comp_left (hf₀.contDiffAt (hU.mem_nhds (hKU hx)))
      (by exact_mod_cast le_top)).symm
end Poincare.Analysis.Calculus
end
section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
variable {E F G : Type*}
  [Qe E] [Qm ℝ E]
  [Qe F] [Qm ℝ F]
  [Qe G] [Qm ℝ G]
theorem dyJ
    (L : G →L[ℝ] E) {f : E → F} {x : G}
    (hf : ContDiffAt ℝ ∞ f (L x)) (m : ℕ) :
    iteratedFDeriv ℝ m (f ∘ L) x =
      (iteratedFDeriv ℝ m f (L x)).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (m : ℕ∞ω))
    (by exact_mod_cast le_top) (by simp)
  obtain ⟨v, hv, hvo, hxv⟩ := mem_nhds_iff.mp hs
  have hpre := hvo.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right (hfs.mono hv)
    hvo.uniqueDiffOn hpre.uniqueDiffOn hxv (le_refl (m : ℕ∞ω))
  simpa only [iteratedFDerivWithin_of_isOpen _ hpre hxv,
    iteratedFDerivWithin_of_isOpen _ hvo hxv] using h
theorem zm5
    {d : ℕ} (L : Qa ℝ (Fin d) →L[ℝ] E)
    {U : Set E} (hU : IsOpen U) {Ω : Set (Qa ℝ (Fin d))}
    (hmap : MapsTo L Ω U) {f : ℕ → E → F}
    (hf : ∀ k, Qg ℝ ∞ (f k) U)
    (hbound : ∀ K, Qh K → K ⊆ U → ∀ m : ℕ, ∃ B : ℝ,
      ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f k) x‖ ≤ B) :
    ax4 Ω (fun k => f k ∘ L) := by
  intro K hK hKΩ m
  obtain ⟨B, hB⟩ := hbound (L '' K) (hK.image L.continuous)
    (image_subset_iff.mpr (fun x hx => hmap (hKΩ hx))) m
  refine ⟨B * ∏ _ : Fin m, ‖L‖, ?_⟩
  filter_upwards [hB] with k hk x hx
  rw [dyJ L
    ((hf k).contDiffAt (hU.mem_nhds (hmap (hKΩ hx)))) m]
  exact ((iteratedFDeriv ℝ m (f k) (L x)).norm_compContinuousLinearMap_le
    (fun _ : Fin m => L)).trans
      (mul_le_mul_of_nonneg_right (hk (L x) (mem_image_of_mem L hx))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _))
theorem j3U
    (L : G →L[ℝ] E) {U : Set E} (hU : IsOpen U)
    {f : ℕ → E → F} {f₀ : E → F} (hf₀ : Qg ℝ ∞ f₀ U)
    (hlocal : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (f k) W)
    (nQ : ∀ m K, Qh K → K ⊆ U → Qi
      (fun k => iteratedFDeriv ℝ m (f k)) (iteratedFDeriv ℝ m f₀) atTop K) :
    (∀ x ∈ L ⁻¹' U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (f k ∘ L) W) ∧
      ∀ m K, Qh K → K ⊆ L ⁻¹' U → Qi
        (fun k => iteratedFDeriv ℝ m (f k ∘ L))
        (iteratedFDeriv ℝ m (f₀ ∘ L)) atTop K := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨W, hW, hxW, hks⟩ := hlocal (L x) hx
    exact ⟨L ⁻¹' W, hW.preimage L.continuous, hxW,
      hks.mono fun _ hk => hk.comp_continuousLinearMap L⟩
  · intro m K hK hKU
    have hI := hK.image L.continuous
    have hIU : L '' K ⊆ U := image_subset_iff.mpr hKU
    have hcomp := ((nQ m (L '' K) hI hIU).comp L).mono (subset_preimage_image L K)
    have h := (ContinuousMultilinearMap.compContinuousLinearMapL
      (F := F) (fun _ : Fin m => L)).uniformContinuous.comp_tendstoUniformlyOn hcomp
    apply (h.congr ?_).congr_right ?_
    · filter_upwards [b6v hI hIU hlocal] with k hk x hx
      exact (dyJ L
        (hk (L x) (mem_image_of_mem L hx)) m).symm
    · intro x hx
      exact (dyJ L
        (hf₀.contDiffAt (hU.mem_nhds (hKU hx))) m).symm
end Poincare.Analysis.Calculus
end
section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
private theorem aeLc
    {E F G H : Type*} [Qe E] [Qm ℝ E]
    [Qe F] [Qm ℝ F]
    [Qe G] [Qm ℝ G]
    [Qe H] [Qm ℝ H]
    (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => B (f y) (g y)) x‖ ≤
      ‖B‖ * ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
        ‖iteratedFDeriv ℝ l f x‖ * ‖iteratedFDeriv ℝ (m - l) g x‖ := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (m : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (m : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨v, hv, hvo, hxv⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear
    (hfs.mono (fun _ hy => (hv hy).1)) (hgt.mono (fun _ hy => (hv hy).2))
    hvo.uniqueDiffOn hxv (le_refl (m : ℕ∞ω))
  simpa only [iteratedFDerivWithin_of_isOpen _ hvo hxv] using h
theorem si6
    {E F G H : Type*} [Qe E] [Qm ℝ E]
    [Qe F] [Qm ℝ F]
    [Qe G] [Qm ℝ G]
    [Qe H] [Qm ℝ H]
    {U : Set E} (hU : IsOpen U) (B : F →L[ℝ] G →L[ℝ] H)
    {f : ℕ → E → F} {g : ℕ → E → G}
    (bmT : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (f k) W)
    (bMm : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (g k) W)
    (aO6 : ∀ m K, Qh K → K ⊆ U → Qi
      (fun k => iteratedFDeriv ℝ m (f k)) (fun _ => 0) atTop K)
    (aUM : ∀ K, Qh K → K ⊆ U → ∀ m, ∃ C : ℝ,
      ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (g k) x‖ ≤ C) :
    (∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (fun y => B (f k y) (g k y)) W) ∧
      ∀ m K, Qh K → K ⊆ U → Qi
        (fun k => iteratedFDeriv ℝ m (fun y => B (f k y) (g k y)))
        (fun _ => 0) atTop K := by
  classical
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨V, hV, hxV, hf⟩ := bmT x hx
    obtain ⟨W, hW, hxW, hg⟩ := bMm x hx
    refine ⟨U ∩ V ∩ W, (hU.inter hV).inter hW, ⟨⟨hx, hxV⟩, hxW⟩,
      fun _ hy => hy.1.1, ?_⟩
    filter_upwards [hf, hg] with k hkf hkg
    exact B.isBoundedBilinearMap.contDiff.comp₂_contDiffOn
      (hkf.mono fun _ hy => hy.1.2) (hkg.mono fun _ hy => hy.2)
  · intro m K hK hKU
    choose A hA using fun j : Fin (m + 1) => aUM K hK hKU j
    let D : ℝ := ∑ j : Fin (m + 1), max (A j) 0
    have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => le_max_right _ _
    have hgb : ∀ᶠ k in atTop, ∀ j, j ≤ m → ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (g k) x‖ ≤ D := by
      filter_upwards [eventually_all.mpr hA] with k hk j hj x hx
      let i : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
      exact (hk i x hx).trans ((le_max_left _ _).trans
        (Finset.single_le_sum (fun q _ => le_max_right (A q) 0) (Finset.mem_univ i)))
    let C : ℝ := ‖B‖ * (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ)) * D
    have hC : 0 ≤ C := by dsimp [C]; positivity
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    let δ : ℝ := ε / (C + 1)
    have hC1 : 0 < C + 1 := by linarith
    have hδ : 0 < δ := div_pos hε hC1
    have ebJ : ∀ᶠ k in atTop, ∀ j : Fin (m + 1), ∀ x ∈ K,
        ‖iteratedFDeriv ℝ (j : ℕ) (f k) x‖ < δ := by
      apply eventually_all.mpr
      intro j
      simpa only [dist_zero_left] using
        Metric.tendstoUniformlyOn_iff.mp (aO6 j K hK hKU) δ hδ
    filter_upwards [ebJ, hgb,
      b6v hK hKU bmT,
      b6v hK hKU bMm]
      with k hkf hkg hkfs hkgs x hx
    simp only [dist_zero_left]
    calc
      ‖iteratedFDeriv ℝ m (fun y => B (f k y) (g k y)) x‖ ≤
          ‖B‖ * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
            ‖iteratedFDeriv ℝ j (f k) x‖ *
            ‖iteratedFDeriv ℝ (m - j) (g k) x‖ :=
        aeLc B (hkfs x hx) (hkgs x hx) m
      _ ≤ ‖B‖ * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * δ * D := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left
            (hkf ⟨j, Finset.mem_range.mp hj⟩ x hx).le (by positivity))
          (hkg (m - j) (Nat.sub_le _ _) x hx) (norm_nonneg _) (by positivity)
      _ = C * δ := by
        dsimp [C]
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        ring
      _ < (C + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one C) hδ
      _ = ε := by dsimp [δ]; field_simp
end Poincare.Analysis.Calculus
end
section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
theorem aeLf
    {E F : Type*} [Qe E] [Qm ℝ E]
    [FiniteDimensional ℝ E] [Qe F] [Qm ℝ F]
    {U V : Set E} (hV : IsOpen V)
    {f : ℕ → E → F}
    {g : ℕ → E → E}
    (bmT : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (f k) W)
    (bMm : ∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (g k) W)
    (aO6 : ∀ m K, Qh K → K ⊆ U → Qi
      (fun k => iteratedFDeriv ℝ m (f k))
      (iteratedFDeriv ℝ m (fun _ => (0 : F))) atTop K)
    (aUM : ∀ K, Qh K → K ⊆ V → ∀ m, ∃ B : ℝ,
      ∀ᶠ i in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (g i) x‖ ≤ B)
    (htarget : ∀ K, Qh K → K ⊆ V → ∃ T,
      Qh T ∧ T ⊆ U ∧ ∀ᶠ k in atTop, MapsTo (g k) K T) :
    (∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (f k ∘ g k) W) ∧
      ∀ m K, Qh K → K ⊆ V → Qi
        (fun k => iteratedFDeriv ℝ m (f k ∘ g k))
        (iteratedFDeriv ℝ m (fun _ => (0 : F))) atTop K := by
  have hlocal : ∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (f k ∘ g k) W := by
    intro x hx
    obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_between isCompact_singleton hV
      (singleton_subset_iff.mpr hx)
    obtain ⟨T, hT, hTU, hmap⟩ := htarget K hK hKV
    refine ⟨interior K, isOpen_interior, hxK (mem_singleton x), interior_subset.trans hKV, ?_⟩
    filter_upwards [hmap, b6v hT hTU bmT,
      b6v hK hKV bMm] with k a29 hkf hkg y hy
    exact ((hkf _ (a29 (interior_subset hy))).comp y
      (hkg y (interior_subset hy))).contDiffWithinAt
  refine ⟨hlocal, ?_⟩
  intro m K hK hKV
  obtain ⟨T, hT, hTU, hmap⟩ := htarget K hK hKV
  choose A hA using fun j : Fin (m + 1) => aUM K hK hKV j
  let D : ℝ := ∑ j : Fin (m + 1), max (A j) 0
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => le_max_right _ _
  have hgb : ∀ᶠ i in atTop, ∀ j, j ≤ m → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (g i) x‖ ≤ D := by
    filter_upwards [eventually_all.mpr hA] with i hi j hj x hx
    let a : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (hi a x hx).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun b _ => le_max_right (A b) 0) (Finset.mem_univ a)))
  let C : ℝ := m.factorial * (max D 1) ^ m
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ : ℝ := ε / (C + 1)
  have hC1 : 0 < C + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hC1
  have ebJ : ∀ᶠ i in atTop, ∀ j : Fin (m + 1), ∀ x ∈ T,
      ‖iteratedFDeriv ℝ (j : ℕ) (f i) x‖ < δ := by
    apply eventually_all.mpr
    intro j
    simpa using Metric.tendstoUniformlyOn_iff.mp (aO6 j T hT hTU) δ hδ
  filter_upwards [hmap, hgb, ebJ, b6v hT hTU bmT,
    b6v hK hKV bMm] with i si7 hig hif hisf hisg x hx
  have hnorm : ‖iteratedFDeriv ℝ m (f i ∘ g i) x‖ ≤ C * δ := by
    calc
      _ ≤ m.factorial * δ * (max D 1) ^ m :=
        cyN (hisg x hx) (hisf _ (si7 hx)) m
          (fun j hj => (hif ⟨j, Nat.lt_succ_of_le hj⟩ _ (si7 hx)).le)
          (fun j hj hjm => (hig j hjm x hx).trans ((le_max_left _ _).trans
            (le_self_pow₀ (le_max_right D 1) (Nat.ne_of_gt hj))))
      _ = C * δ := by dsimp [C]; ring
  have cQ : ‖iteratedFDeriv ℝ m (f i ∘ g i) x‖ < ε := calc
    _ ≤ C * δ := hnorm
    _ < (C + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one C) hδ
    _ = ε := by dsimp [δ]; field_simp
  simpa using cQ
end Poincare.Analysis.Calculus
end
section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
theorem wjD
    {E F : Type*} [Qe E] [Qm ℝ E]
    [Qe F] [Qm ℝ F]
    {U : Set E} (hU : IsOpen U) {f : ℕ → E → F} {f₀ : E → F}
    (hf₀ : Qg ℝ ∞ f₀ U)
    (hlocal : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ i in atTop, Qg ℝ ∞ (f i) W)
    (nQ : ∀ m K, Qh K → K ⊆ U → Qi
      (fun i => iteratedFDeriv ℝ m (f i)) (iteratedFDeriv ℝ m f₀) atTop K) :
    (∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ i in atTop, Qg ℝ ∞ (fun y => f i y - f₀ y) W) ∧
    ∀ m K, Qh K → K ⊆ U → Qi
      (fun i => iteratedFDeriv ℝ m (fun y => f i y - f₀ y)) (fun _ => 0) atTop K := by
  constructor
  · intro x hx
    obtain ⟨W, hW, hxW, hi⟩ := hlocal x hx
    refine ⟨U ∩ W, hU.inter hW, ⟨hx, hxW⟩, ?_⟩
    exact hi.mono fun i h => (h.mono inter_subset_right).sub (hf₀.mono inter_subset_left)
  · intro m K hK hKU
    have hc : Qi (fun _ : ℕ => iteratedFDeriv ℝ m f₀)
        (iteratedFDeriv ℝ m f₀) atTop K := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      exact Eventually.of_forall fun _ _ _ => by simpa using hε
    have h := (nQ m K hK hKU).sub hc
    apply (h.congr ?_).congr_right ?_
    · filter_upwards [b6v hK hKU hlocal] with i hi x hx
      exact (iteratedFDeriv_sub_apply
        ((hi x hx).of_le (by exact_mod_cast le_top))
        ((hf₀.contDiffAt (hU.mem_nhds (hKU hx))).of_le
          (by exact_mod_cast le_top))).symm
    · intro x hx
      simp
end Poincare.Analysis.Calculus
end
section
set_option autoImplicit true
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff BigOperators InnerProductSpace
namespace Poincare.Analysis.Elliptic
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
open Poincare.Analysis.Sobolev.Weak (bEH i9Y)
open Poincare.Analysis.Sobolev.aOi
theorem kBI (A : Matrix (Fin n) (Fin n) ℝ) (v : E) :
    ⟪v, bEH A v⟫_ℝ = ∑ i, ∑ j, A i j * v i * v j := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, i9Y,
    dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem ad5W (A : Matrix (Fin n) (Fin n) ℝ) (v : E) (r : ℝ) :
    ⟪r • v, bEH A (r • v)⟫_ℝ = r ^ 2 * ⟪v, bEH A v⟫_ℝ := by
  simp only [kBI, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem ad5X
    {A : E → Matrix (Fin n) (Fin n) ℝ} {K : Set E} (hK : Qh K)
    (hA : ∀ i j, Qk (fun x => A x i j) K)
    (hpos : ∀ x ∈ K, (A x).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ ⟪v, bEH (A x) v⟫_ℝ := by
  have hcompact := hK.prod (isCompact_sphere (0 : E) 1)
  have zQ : Qk (fun z : E × E => ⟪z.2, bEH (A z.1) z.2⟫_ℝ)
      (K ×ˢ Metric.sphere 0 1) := by
    simp only [kBI]
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact (((hA i j).comp continuousOn_fst (fun z hz => hz.1)).mul
      ((PiLp.continuous_apply 2 _ i).comp continuous_snd).continuousOn).mul
      ((PiLp.continuous_apply 2 _ j).comp continuous_snd).continuousOn
  obtain ⟨c, hc, hbound⟩ := hcompact.exists_forall_le' zQ (fun z hz => by
    have hv : z.2.ofLp ≠ 0 := by
      intro hv
      have hz0 : z.2 = 0 := by ext i; exact congr_fun hv i
      have hn : ‖z.2‖ = 1 := by simpa [Metric.mem_sphere] using hz.2
      simp [hz0] at hn
    have hp := (hpos z.1 hz.1).dotProduct_mulVec_pos hv
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, i9Y,
      dotProduct_comm] using hp)
  refine ⟨c, hc, fun x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv, bEH]
  have hnorm : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := norm_smul_inv_norm hv
  have h := hbound (x, (‖v‖⁻¹ : ℝ) • v)
    ⟨hx, by simpa [Metric.mem_sphere] using hnorm⟩
  calc
    c * ‖v‖ ^ 2 ≤
        ⟪(‖v‖⁻¹ : ℝ) • v, bEH (A x) ((‖v‖⁻¹ : ℝ) • v)⟫_ℝ * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖)
    _ = ⟪v, bEH (A x) v⟫_ℝ := by
      rw [ad5W]
      field_simp [norm_ne_zero_iff.mpr hv]
theorem g3c {O : Set E} (hO : IsOpen O) {η f : E → ℝ}
    (hη : Qf ℝ ∞ η) (hf : Qg ℝ ∞ f O)
    (hsupp : tsupport η ⊆ O) : Qf ℝ ∞ (fun x => η x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport η
  · exact hη.contDiffAt.mul (hf.contDiffAt (hO.mem_nhds (hsupp hx)))
  · apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ : E => (0 : ℝ))
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [hy]
theorem ad5Y (A B : Matrix (Fin n) (Fin n) ℝ) (v : E) :
    ⟪v, bEH (A + B) v⟫_ℝ = ⟪v, bEH A v⟫_ℝ + ⟪v, bEH B v⟫_ℝ := by
  simp [kBI, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
theorem ad5Z (A : Matrix (Fin n) (Fin n) ℝ) (v : E) (r : ℝ) :
    ⟪v, bEH (r • A) v⟫_ℝ = r * ⟪v, bEH A v⟫_ℝ := by
  simp [kBI, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
theorem sai (v : E) :
    ⟪v, bEH (1 : Matrix (Fin n) (Fin n) ℝ) v⟫_ℝ = ‖v‖ ^ 2 := by
  simp [bEH]
theorem gm9 [NeZero n]
    {O K : Set E} (hO : IsOpen O) (hK : Qh K) (hKO : K ⊆ O)
    (A : E → Matrix (Fin n) (Fin n) ℝ) (c : E → ℝ)
    (hA : ∀ i j, Qg ℝ ∞ (fun x => A x i j) O)
    (hpos : ∀ x ∈ O, (A x).PosDef) (hc : Qg ℝ ∞ c O) :
    ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ Qh (closure V) ∧ closure V ⊆ O ∧
      ∃ B : apg n univ, EqOn B.a A V ∧ EqOn B.c c V := by
  classical
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_cthickening_subset_open hO hKO
  let V := Metric.thickening δ K
  have hcl : closure V ⊆ Metric.cthickening δ K :=
    Metric.closure_thickening_subset_cthickening δ K
  have cze : Qh (closure V) := hK.cthickening.of_isClosed_subset
    isClosed_closure hcl
  obtain ⟨η, hη, jIB, a1o, bbM, dNa⟩ :=
    apg.bzR cze hO (hcl.trans hδO)
  obtain ⟨lam, aq3, ad50⟩ := ad5X jIB
    (fun i j => (hA i j).continuousOn.mono dNa) (fun x hx => hpos x (dNa hx))
  let a : E → Matrix (Fin n) (Fin n) ℝ := fun x =>
    η x • A x + (1 - η x) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have iky : ∀ x i j, a x i j = a x j i := by
    intro x i j
    by_cases hx : x ∈ tsupport η
    · have hs : A x i j = A x j i := by
        simpa using ((hpos x (dNa hx)).isHermitian.apply j i)
      simp only [a, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hs]
      congr 2
      simp [Matrix.one_apply, eq_comm]
    · simp [a, image_eq_zero_of_notMem_tsupport hx, Matrix.one_apply, eq_comm]
  have drG : ∀ i j, Qf ℝ ∞ (fun x => a x i j) := by
    intro i j
    exact (g3c hO hη (hA i j) dNa).add
      ((contDiff_const.sub hη).mul contDiff_const)
  have atg : ∀ x : E, ∀ v : E,
      min lam 1 * ‖v‖ ^ 2 ≤ ⟪v, bEH (a x) v⟫_ℝ := by
    intro x v
    have hη0 : 0 ≤ η x := (a1o (mem_range_self x)).1
    have hη1 : η x ≤ 1 := (a1o (mem_range_self x)).2
    by_cases hx : x ∈ tsupport η
    · have hb := mul_le_mul_of_nonneg_left (ad50 x hx v) hη0
      have ad51 := mul_le_mul_of_nonneg_right (min_le_left lam 1) (sq_nonneg ‖v‖)
      have kUB := mul_le_mul_of_nonneg_right (min_le_right lam 1) (sq_nonneg ‖v‖)
      have hleft := mul_le_mul_of_nonneg_left ad51 hη0
      have hright := mul_le_mul_of_nonneg_left kUB (sub_nonneg.mpr hη1)
      simp only [a, ad5Y, ad5Z, sai]
      nlinarith
    · simp only [a, image_eq_zero_of_notMem_tsupport hx, zero_smul, sub_zero,
        one_smul, zero_add, sai]
      exact (mul_le_mul_of_nonneg_right (min_le_right lam 1) (sq_nonneg ‖v‖)).trans_eq
        (one_mul _)
  let B : apg n univ :=
    { a := a
      c := fun x => η x * c x
      symm := iky
      bxB := drG
      d3A := g3c hO hη hc dNa
      lam := min lam 1
      jht := min lam 1
      cOD := lt_min aq3 zero_lt_one
      kLh := le_rfl
      coercive := fun x _ v => atg x v }
  refine ⟨V, Metric.isOpen_thickening, Metric.self_subset_thickening hδ K,
    cze, hcl.trans hδO, B, ?_, ?_⟩
  · intro x hx
    change a x = A x
    simp [a, bbM x (subset_closure hx)]
  · intro x hx
    change η x * c x = c x
    simp [bbM x (subset_closure hx)]
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
  RealInnerProductSpace
namespace Poincare.Analysis.Sobolev
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
lemma ses
    {Ω : Set E} {w : E → ℝ}
    (bik : MemLp w 2 ((volume : Measure E).restrict Ω))
    {φ : E → ℝ} (aBv : Qf ℝ (⊤ : ℕ∞) φ)
    (aBu : Qd φ) (k : Fin d) :
    Integrable (fun x => w x * (fderiv ℝ φ x) (EuclideanSpace.single k 1))
      ((volume : Measure E).restrict Ω) := by
  have kCR : Qo
      (fun x : E => (fderiv ℝ φ x) (EuclideanSpace.single k 1)) :=
    (aBv.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
      continuous_const
  have aeqs :
      Qd (fun x : E => (fderiv ℝ φ x) (EuclideanSpace.single k 1)) :=
    aBu.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single k 1)
  have aeqt :
      MemLp (fun x : E => (fderiv ℝ φ x) (EuclideanSpace.single k 1)) 2
        ((volume : Measure E).restrict Ω) :=
    (kCR.memLp_of_hasCompactSupport aeqs).restrict _
  exact MemLp.integrable_mul bik aeqt
def giZ
    {Ω Ω'' : Set E} {w : E → ℝ}
    (bik : MemLp w 2 ((volume : Measure E).restrict Ω))
    (k : Fin d) :
    cdT (d := d) Ω'' →ₗ[ℝ] ℝ where
  toFun φ :=
    -∫ x in Ω, w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1)
      ∂(volume : Measure E)
  map_add' φ ψ := by
    change
      -∫ x in Ω, w x *
        (fderiv ℝ ((φ + ψ : cdT (d := d) Ω'').1) x)
          (EuclideanSpace.single k 1) ∂(volume : Measure E) =
      (-∫ x in Ω, w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1)
          ∂(volume : Measure E)) +
      (-∫ x in Ω, w x * (fderiv ℝ ψ.1 x) (EuclideanSpace.single k 1)
          ∂(volume : Measure E))
    have c6B : Differentiable ℝ φ.1 := φ.2.1.differentiable (by simp)
    have nB2 : Differentiable ℝ ψ.1 := ψ.2.1.differentiable (by simp)
    have aequ : ∀ x : E,
        (fderiv ℝ ((φ + ψ : cdT (d := d) Ω'').1) x)
            (EuclideanSpace.single k 1) =
          (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1) +
            (fderiv ℝ ψ.1 x) (EuclideanSpace.single k 1) := by
      intro x
      have hcoe : ((φ + ψ : cdT (d := d) Ω'').1 : E → ℝ) =
          φ.1 + ψ.1 := rfl
      rw [hcoe]
      rw [show (φ.1 + ψ.1 : E → ℝ) = fun y => φ.1 y + ψ.1 y from rfl]
      rw [fderiv_fun_add (c6B.differentiableAt) (nB2.differentiableAt)]
      simp
    have aeqw : ∀ x : E,
        w x * (fderiv ℝ ((φ + ψ : cdT (d := d) Ω'').1) x)
              (EuclideanSpace.single k 1) =
          w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1) +
            w x * (fderiv ℝ ψ.1 x) (EuclideanSpace.single k 1) := by
      intro x; rw [aequ x]; ring
    have hφ_int := ses (d := d) bik φ.2.1 φ.2.2.1 k
    have giU := ses (d := d) bik ψ.2.1 ψ.2.2.1 k
    have h_int_eq :
        ∫ x in Ω, w x *
            (fderiv ℝ ((φ + ψ : cdT (d := d) Ω'').1) x)
              (EuclideanSpace.single k 1) ∂(volume : Measure E) =
          (∫ x in Ω, w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1)
              ∂(volume : Measure E)) +
            ∫ x in Ω, w x * (fderiv ℝ ψ.1 x) (EuclideanSpace.single k 1)
              ∂(volume : Measure E) := by
      rw [show (fun x => w x *
          (fderiv ℝ ((φ + ψ : cdT (d := d) Ω'').1) x)
            (EuclideanSpace.single k 1)) =
        (fun x =>
            w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1) +
              w x * (fderiv ℝ ψ.1 x) (EuclideanSpace.single k 1)) from by
          ext x; exact aeqw x]
      exact integral_add hφ_int giU
    rw [h_int_eq]; ring
  map_smul' c φ := by
    change
      -∫ x in Ω, w x *
        (fderiv ℝ ((c • φ : cdT (d := d) Ω'').1) x)
          (EuclideanSpace.single k 1) ∂(volume : Measure E) =
      c • (-∫ x in Ω, w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1)
            ∂(volume : Measure E))
    have c6B : Differentiable ℝ φ.1 := φ.2.1.differentiable (by simp)
    have aeqx : ∀ x : E,
        (fderiv ℝ ((c • φ : cdT (d := d) Ω'').1) x)
            (EuclideanSpace.single k 1) =
          c * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1) := by
      intro x
      have hcoe : ((c • φ : cdT (d := d) Ω'').1
          : E → ℝ) = c • φ.1 := rfl
      rw [hcoe]
      have heq2 : (c • φ.1 : E → ℝ) = fun y => c * φ.1 y := by ext y; rfl
      rw [heq2]
      rw [fderiv_const_mul (c6B.differentiableAt) c]
      simp
    have fBe : ∀ x : E,
        w x * (fderiv ℝ ((c • φ : cdT (d := d) Ω'').1) x)
              (EuclideanSpace.single k 1) =
          c * (w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1)) := by
      intro x; rw [aeqx x]; ring
    have h_int_eq :
        ∫ x in Ω, w x * (fderiv ℝ ((c • φ : cdT
            (d := d) Ω'').1) x)
              (EuclideanSpace.single k 1) ∂(volume : Measure E) =
          c * ∫ x in Ω, w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1)
            ∂(volume : Measure E) := by
      rw [show (fun x => w x *
          (fderiv ℝ ((c • φ : cdT (d := d) Ω'').1) x)
            (EuclideanSpace.single k 1)) =
        (fun x => c * (w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1)))
          from by ext x; exact fBe x]
      exact integral_const_mul _ _
    rw [h_int_eq]
    rw [smul_eq_mul]; ring
omit [NeZero d] in
@[simp] lemma seu
    {Ω Ω'' : Set E} {w : E → ℝ}
    (bik : MemLp w 2 ((volume : Measure E).restrict Ω))
    (k : Fin d) (φ : cdT (d := d) Ω'') :
    giZ (d := d) (Ω := Ω) (Ω'' := Ω'') bik k φ =
      -∫ x in Ω, w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1)
        ∂(volume : Measure E) := rfl
omit [NeZero d] in
lemma aeqy
    {φ : E → ℝ} (_hφ_supp : Qd φ)
    (k : Fin d) {h₀ : ℝ} (_hh₀ : 0 ≤ h₀) {h : ℝ} (g30 : |h| ≤ h₀) :
    ∀ x : E, x ∉ Metric.cthickening h₀ (tsupport φ) →
      oI k h φ x = 0 := by
  intro x hx
  have hxnot : x ∉ tsupport φ := fun h => hx (Metric.self_subset_cthickening _ h)
  have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hxnot
  have hxhe : x + h • EuclideanSpace.single k 1 ∉ tsupport φ := by
    intro hin
    apply hx
    have hnorm :
        dist x (x + h • EuclideanSpace.single k 1) = |h| := by
      rw [dist_eq_norm]
      have heq : x - (x + h • EuclideanSpace.single k 1) =
          -(h • EuclideanSpace.single k 1) := by abel
      rw [heq, norm_neg, norm_smul]
      rw [show ‖(EuclideanSpace.single k (1 : ℝ) : E)‖ = 1 by simp]
      rw [Real.norm_eq_abs, mul_one]
    have sdY : dist x (x + h • EuclideanSpace.single k 1) ≤ h₀ := by
      rw [hnorm]; exact g30
    exact Metric.mem_cthickening_of_dist_le x
      (x + h • EuclideanSpace.single k 1) h₀ (tsupport φ) hin sdY
  have aeqA : φ (x + h • EuclideanSpace.single k 1) = 0 :=
    image_eq_zero_of_notMem_tsupport hxhe
  by_cases hh : h = 0
  · rw [hh]; simp [oI]
  · rw [a3Y (d := d) k hh φ x]
    rw [hφx, aeqA]
    simp
omit [NeZero d] in
lemma aeqB
    {Ω : Set E} {w : E → ℝ}
    (bik : MemLp w 2 ((volume : Measure E).restrict Ω))
    {φ : E → ℝ} (aBv : Qf ℝ (⊤ : ℕ∞) φ)
    (aBu : Qd φ) (k : Fin d)
    {hₙ : ℕ → ℝ} (fBf : ∀ n, hₙ n ≠ 0)
    (kCU : Tendsto hₙ atTop (𝓝 0)) :
    Tendsto (fun n =>
        ∫ x in Ω, w x * oI k (-(hₙ n)) φ x ∂(volume : Measure E))
      atTop
      (𝓝 (∫ x in Ω, w x * (fderiv ℝ φ x) (EuclideanSpace.single k 1)
        ∂(volume : Measure E))) := by
  have g31 : ContDiff ℝ 1 φ := aBv.of_le (by norm_cast)
  have h_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ h : ℝ, ∀ x : E, |oI k h φ x| ≤ L := by
    obtain ⟨L, e7G, zO⟩ :=
      sew (d := d) g31 aBu
    refine ⟨L, e7G, fun h x => ?_⟩
    by_cases hh : h = 0
    · rw [hh, dkv]; simpa using e7G
    · rw [a3Y (d := d) k hh φ x]
      have nE1 :
          ‖φ (x + h • EuclideanSpace.single k 1) - φ x‖ ≤
            L * ‖x + h • EuclideanSpace.single k 1 - x‖ := zO _ _
      have jbp : x + h • EuclideanSpace.single k 1 - x =
          h • EuclideanSpace.single k 1 := by
        rw [add_sub_cancel_left]
      rw [jbp] at nE1
      have dLj :
          ‖(EuclideanSpace.single k (1 : ℝ) : E)‖ = 1 := by simp
      have aeqC :
          ‖h • EuclideanSpace.single k (1 : ℝ)‖ = |h| := by
        rw [norm_smul, dLj, mul_one, Real.norm_eq_abs]
      rw [aeqC] at nE1
      rw [abs_div]
      have aeqD : 0 < |h| := abs_pos.mpr hh
      rw [div_le_iff₀ aeqD]
      have aeqE :
          |φ (x + h • EuclideanSpace.single k 1) - φ x| =
            ‖φ (x + h • EuclideanSpace.single k 1) - φ x‖ :=
        (Real.norm_eq_abs _).symm
      rw [aeqE]
      exact nE1
  obtain ⟨L, _hL_nn, zO⟩ := h_lip
  set h₀ : ℝ := 1 with aeqF
  have aeqG : (0 : ℝ) ≤ h₀ := by simp [aeqF]
  have hN : ∀ᶠ n in atTop, |hₙ n| ≤ h₀ := by
    have hAbs : Tendsto (fun n => |hₙ n|) atTop (𝓝 0) := by
      have := kCU.abs; simpa using this
    have h_ev :
        ∀ᶠ n in atTop, dist (|hₙ n|) 0 < 1 :=
      hAbs.eventually (Metric.ball_mem_nhds 0 (by norm_num))
    filter_upwards [h_ev] with n hn
    have h_dist : dist (|hₙ n|) 0 = |hₙ n| := by
      rw [Real.dist_eq, sub_zero, abs_abs]
    rw [h_dist] at hn
    exact hn.le
  set eGl : Set E := Metric.cthickening h₀ (tsupport φ) with afIc
  have hK_compact : Qh (tsupport φ) := aBu
  have sex : Qh eGl := hK_compact.cthickening
  have aeqH : MeasurableSet eGl :=
    sex.measurableSet
  set bound : E → ℝ := fun x => eGl.indicator (fun y => L * |w y|) x
  have aeqI : AEStronglyMeasurable w ((volume : Measure E).restrict Ω) :=
    bik.aestronglyMeasurable
  have aeqJ :
      MemLp (fun x : E => eGl.indicator (fun _ => (1 : ℝ)) x) 2
        ((volume : Measure E).restrict Ω) := by
    have h_finite : ((volume : Measure E).restrict Ω) eGl ≠ ∞ := by
      have h₁ : ((volume : Measure E).restrict Ω) eGl ≤
          (volume : Measure E) eGl := Measure.restrict_le_self _
      exact ne_top_of_le_ne_top sex.measure_lt_top.ne h₁
    refine memLp_indicator_const _ aeqH (1 : ℝ) (Or.inr h_finite)
  have aeqK : (fun x => |w x|) = fun x => ‖w x‖ := by
    funext x; rw [Real.norm_eq_abs]
  have aeqL : MemLp (fun x => |w x|) 2
      ((volume : Measure E).restrict Ω) := by
    rw [aeqK]
    exact bik.norm
  have aeqM :
      MemLp (fun x => L * |w x|) 2 ((volume : Measure E).restrict Ω) :=
    aeqL.const_mul L
  have aeqN :
      bound = (fun x => (L * |w x|) *
        eGl.indicator (fun _ => (1 : ℝ)) x) := by
    funext x
    simp only [bound]
    by_cases hx : x ∈ eGl
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have aeqO : Integrable bound ((volume : Measure E).restrict Ω) := by
    rw [aeqN]
    exact MemLp.integrable_mul aeqM aeqJ
  have aeqP :
      ∀ᶠ n in atTop, ∀ᵐ x ∂((volume : Measure E).restrict Ω),
        ‖w x * oI k (-(hₙ n)) φ x‖ ≤ bound x := by
    filter_upwards [hN] with n hn
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ eGl
    · simp only [bound, Set.indicator_of_mem hx]
      rw [Real.norm_eq_abs, abs_mul]
      have aeqQ : |oI k (-(hₙ n)) φ x| ≤ L := zO _ x
      have aeqR : 0 ≤ |w x| := abs_nonneg _
      have h_LL : |w x| * |oI k (-(hₙ n)) φ x| ≤ |w x| * L :=
        mul_le_mul_of_nonneg_left aeqQ aeqR
      linarith
    · have aeqS : |-(hₙ n)| ≤ h₀ := by rw [abs_neg]; exact hn
      have aeqT : oI k (-(hₙ n)) φ x = 0 :=
        aeqy (d := d) aBu k aeqG
          aeqS x hx
      rw [aeqT, mul_zero, norm_zero]
      simp [bound, Set.indicator_of_notMem hx]
  have aeqU :
      ∀ᵐ x ∂((volume : Measure E).restrict Ω),
        Tendsto (fun n => w x * oI k (-(hₙ n)) φ x) atTop
          (𝓝 (w x * (fderiv ℝ φ x) (EuclideanSpace.single k 1))) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have aeqV : Tendsto (fun n => -(hₙ n)) atTop (𝓝 0) := by
      have := kCU.neg; simpa using this
    have aeqW : ∀ n, -(hₙ n) ≠ 0 := fun n hn =>
      fBf n (neg_eq_zero.mp hn)
    have aeqX :
        Tendsto (fun h : ℝ => oI k h φ x) (𝓝[≠] 0)
          (𝓝 ((fderiv ℝ φ x) (EuclideanSpace.single k 1))) :=
      sey (d := d) g31 k x
    have aeqY :
        Tendsto (fun n => -(hₙ n)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨aeqV, ?_⟩
      exact Filter.Eventually.of_forall fun n => aeqW n
    have aeqZ :
        Tendsto (fun n => oI k (-(hₙ n)) φ x) atTop
          (𝓝 ((fderiv ℝ φ x) (EuclideanSpace.single k 1))) :=
      aeqX.comp aeqY
    exact aeqZ.const_mul (w x)
  have aeq0 : ∀ n, AEStronglyMeasurable
      (fun x => w x * oI k (-(hₙ n)) φ x)
      ((volume : Measure E).restrict Ω) := by
    intro n
    have aeq1 : AEStronglyMeasurable (oI k (-(hₙ n)) φ)
        (volume : Measure E) :=
      elw (d := d) k _
        aBv.continuous.aestronglyMeasurable
    have aeq2 : AEStronglyMeasurable (oI k (-(hₙ n)) φ)
        ((volume : Measure E).restrict Ω) := aeq1.restrict
    exact aeqI.mul aeq2
  exact tendsto_integral_filter_of_dominated_convergence
    bound (Filter.Eventually.of_forall aeq0)
    aeqP aeqO aeqU
omit [NeZero d] in
lemma aeq3
    {μ : Measure E} {f g : E → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ENNReal.ofReal |∫ x, f x * g x ∂μ| ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have aeq4 :
      ENNReal.ofReal |∫ x, f x * g x ∂μ| ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂μ := by
    rw [← Real.norm_eq_abs]
    have hint : ‖∫ x, f x * g x ∂μ‖ₑ ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂μ :=
      enorm_integral_le_lintegral_enorm _
    have nE2 : ENNReal.ofReal ‖∫ x, f x * g x ∂μ‖ = ‖∫ x, f x * g x ∂μ‖ₑ :=
      ofReal_norm _
    rw [nE2]; exact hint
  have nDl :
      ∫⁻ x, ‖f x * g x‖ₑ ∂μ = eLpNorm (fun x => g x * f x) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    refine lintegral_congr (fun x => ?_)
    simp [enorm_mul, mul_comm]
  have : ENNReal.HolderTriple (2 : ℝ≥0∞) (2 : ℝ≥0∞) 1 := by
    constructor
    rw [show (1 : ℝ≥0∞)⁻¹ = 1 from inv_one]
    rw [ENNReal.inv_two_add_inv_two]
  have aeq5 :
      eLpNorm (fun x => g x * f x) 1 μ ≤ eLpNorm g 2 μ * eLpNorm f 2 μ := by
    have h_mul_eq :
        (fun x => g x * f x) = (g : E → ℝ) • (f : E → ℝ) := by
      funext x; simp [smul_eq_mul]
    rw [h_mul_eq]
    have : ENNReal.HolderTriple (2 : ℝ≥0∞) (2 : ℝ≥0∞) 1 := inferInstance
    exact eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable
  calc
    ENNReal.ofReal |∫ x, f x * g x ∂μ|
        ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂μ := aeq4
    _ = eLpNorm (fun x => g x * f x) 1 μ := nDl
    _ ≤ eLpNorm g 2 μ * eLpNorm f 2 μ := aeq5
    _ = eLpNorm f 2 μ * eLpNorm g 2 μ := mul_comm _ _
omit [NeZero d] in
lemma aeq6
    {μ : Measure E} {f g : E → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤
      (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have aeq7 := aeq3 (μ := μ) hf hg
  have aeq8 : eLpNorm f 2 μ ≠ ∞ := hf.eLpNorm_lt_top.ne
  have aeq9 : eLpNorm g 2 μ ≠ ∞ := hg.eLpNorm_lt_top.ne
  have h_finite : eLpNorm f 2 μ * eLpNorm g 2 μ ≠ ∞ :=
    ENNReal.mul_ne_top aeq8 aeq9
  have nE3 := ENNReal.toReal_mono h_finite aeq7
  have hnn : 0 ≤ |∫ x, f x * g x ∂μ| := abs_nonneg _
  rw [ENNReal.toReal_ofReal hnn] at nE3
  rw [ENNReal.toReal_mul] at nE3
  exact nE3
omit [NeZero d] in
lemma aera
    {Ω : Set E} (asU : IsOpen Ω)
    {Ω'' : Set E} (cqr : IsOpen Ω'')
    (cqs : Qh (closure Ω''))
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    (dws : Metric.cthickening h₀ (closure Ω'') ⊆ Ω)
    {w : E → ℝ}
    (bik : MemLp w 2 ((volume : Measure E).restrict Ω))
    (k : Fin d) {M : ℝ} (aRD : 0 ≤ M)
    (h_bdd : ∀ h : ℝ, 0 < |h| → |h| ≤ h₀ →
      eLpNorm (oI k h w) 2 ((volume : Measure E).restrict Ω'')
        ≤ ENNReal.ofReal M)
    (φ : cdT (d := d) Ω'') :
    |giZ (d := d) (Ω := Ω) (Ω'' := Ω'') bik k φ| ≤
      M * (eLpNorm φ.1 2 ((volume : Measure E).restrict Ω'')).toReal := by
  let _ := asU
  let _ := cqr
  let _ := cqs
  rw [seu]
  rw [abs_neg]
  set hₙ : ℕ → ℝ := fun n => h₀ / (n + 1)
  have kCV : ∀ n, 0 < hₙ n := fun n => by
    apply div_pos hh₀
    have : (0 : ℝ) < n + 1 := by exact_mod_cast Nat.zero_lt_succ n
    exact this
  have fBf : ∀ n, hₙ n ≠ 0 := fun n => (kCV n).ne'
  have nE4 : ∀ n, |hₙ n| ≤ h₀ := fun n => by
    rw [abs_of_pos (kCV n)]
    have h1 : (1 : ℝ) ≤ n + 1 := by
      have h0 : (0 : ℝ) ≤ n := by exact_mod_cast Nat.zero_le (n := n)
      linarith
    rw [div_le_iff₀ (by exact_mod_cast Nat.zero_lt_succ n : (0 : ℝ) < n + 1)]
    have : h₀ ≤ h₀ * (n + 1) := by nlinarith [hh₀.le]
    linarith
  have aerb : ∀ n, 0 < |hₙ n| := fun n => by
    rw [abs_of_pos (kCV n)]; exact kCV n
  have kCU : Tendsto hₙ atTop (𝓝 0) := by
    have hh0 : Tendsto (fun n : ℕ => (1 : ℝ) / (↑n + 1)) atTop (𝓝 (0 : ℝ)) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact this
    have h_eq : ∀ n, hₙ n = h₀ * (1 / ((n : ℝ) + 1)) := fun n => by
      simp only [hₙ]; ring
    rw [show hₙ = fun n : ℕ => h₀ * (1 / ((↑n : ℝ) + 1)) from funext h_eq]
    have hmul := hh0.const_mul h₀
    simpa using hmul
  have elR : MemLp φ.1 2 ((volume : Measure E).restrict Ω'') :=
    cFI (d := d) (Ω'' := Ω'') φ.2.1 φ.2.2.1
  have aerc : MemLp φ.1 2 (volume : Measure E) :=
    φ.2.1.continuous.memLp_of_hasCompactSupport φ.2.2.1
  have h_conv : Tendsto (fun n =>
      ∫ x in Ω, w x * oI k (-(hₙ n)) φ.1 x ∂(volume : Measure E)) atTop
      (𝓝 (∫ x in Ω, w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1)
        ∂(volume : Measure E))) :=
    aeqB (d := d) bik φ.2.1 φ.2.2.1 k fBf kCU
  have sez : ∀ n,
      eLpNorm (oI k (hₙ n) w) 2 ((volume : Measure E).restrict Ω'')
        ≤ ENNReal.ofReal M := fun n =>
    h_bdd (hₙ n) (aerb n) (nE4 n)
  set bgx : E → ℝ := fun x => Ω.indicator w x with afIe
  have jbq : ∀ x ∈ Ω, bgx x = w x := by
    intro x hx
    simp only [bgx, Set.indicator_of_mem hx]
  have aerd : ∀ x ∉ Ω, bgx x = 0 := by
    intro x hx
    simp only [bgx, Set.indicator_of_notMem hx]
  have seA : MemLp bgx 2 (volume : Measure E) := by
    have cXE : AEStronglyMeasurable bgx (volume : Measure E) := by
      have aere : AEStronglyMeasurable w ((volume : Measure E).restrict Ω) :=
        bik.aestronglyMeasurable
      exact (aestronglyMeasurable_indicator_iff asU.measurableSet).mpr aere
    refine ⟨cXE, ?_⟩
    have nEM :
        eLpNorm bgx 2 (volume : Measure E) =
          eLpNorm w 2 ((volume : Measure E).restrict Ω) := by
      rw [show bgx = fun x => Ω.indicator w x from rfl]
      rw [show eLpNorm w 2 ((volume : Measure E).restrict Ω) =
          eLpNorm (Ω.indicator w) 2 (volume : Measure E) from
        (eLpNorm_indicator_eq_eLpNorm_restrict asU.measurableSet).symm]
    rw [nEM]
    exact bik.eLpNorm_lt_top
  have aerf : ∀ n : ℕ, ∀ x ∈ tsupport φ.1,
      oI k (hₙ n) bgx x = oI k (hₙ n) w x := by
    intro n x hx
    have fBg : x ∈ Ω'' := φ.2.2.2 hx
    have seB : x ∈ closure Ω'' := subset_closure fBg
    have nE5 : x ∈ Ω := by
      have h1 : x ∈ Metric.cthickening h₀ (closure Ω'') :=
        Metric.self_subset_cthickening _ seB
      exact dws h1
    have nE6 : x + (hₙ n) • EuclideanSpace.single k 1 ∈ Ω := by
      have h_dist : dist x (x + (hₙ n) • EuclideanSpace.single k 1) = |hₙ n| := by
        rw [dist_eq_norm]
        have heq : x - (x + (hₙ n) • EuclideanSpace.single k 1) =
            -((hₙ n) • EuclideanSpace.single k 1) := by abel
        rw [heq, norm_neg, norm_smul]
        rw [show ‖(EuclideanSpace.single k (1 : ℝ) : E)‖ = 1 by simp]
        rw [Real.norm_eq_abs, mul_one]
      have nE7 : x + (hₙ n) • EuclideanSpace.single k 1 ∈
          Metric.cthickening h₀ (closure Ω'') := by
        refine Metric.mem_cthickening_of_dist_le _ x h₀ (closure Ω'') seB ?_
        rw [dist_comm]; rw [h_dist]; exact nE4 n
      exact dws nE7
    have nE8 : oI k (hₙ n) bgx x =
        (bgx (x + (hₙ n) • EuclideanSpace.single k 1) - bgx x) / (hₙ n) := by
      rw [a3Y (d := d) k (fBf n) bgx x]
    have nE9 : oI k (hₙ n) w x =
        (w (x + (hₙ n) • EuclideanSpace.single k 1) - w x) / (hₙ n) := by
      rw [a3Y (d := d) k (fBf n) w x]
    rw [nE8, nE9]
    rw [jbq _ nE5, jbq _ nE6]
  have aerg : ∀ n,
      ∫ x, bgx x * oI k (-(hₙ n)) φ.1 x ∂(volume : Measure E) =
        ∫ x in Ω, w x * oI k (-(hₙ n)) φ.1 x ∂(volume : Measure E) := by
    intro n
    have aerh : ∀ x ∉ Ω, bgx x * oI k (-(hₙ n)) φ.1 x = 0 := by
      intro x hx
      rw [aerd x hx, zero_mul]
    have h_split : ∫ x, bgx x * oI k (-(hₙ n)) φ.1 x
          ∂(volume : Measure E) =
        ∫ x in Ω, bgx x * oI k (-(hₙ n)) φ.1 x
          ∂(volume : Measure E) := by
      symm
      rw [show (∫ x in Ω, bgx x * oI k (-(hₙ n)) φ.1 x
            ∂(volume : Measure E)) =
          ∫ x, Ω.indicator (fun y => bgx y * oI k (-(hₙ n)) φ.1 y) x
            ∂(volume : Measure E) from
        (integral_indicator asU.measurableSet).symm]
      refine integral_congr_ae ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        exact (aerh x hx).symm
    rw [h_split]
    refine integral_congr_ae ?_
    have h_ae : ∀ᵐ x ∂((volume : Measure E).restrict Ω),
        bgx x * oI k (-(hₙ n)) φ.1 x = w x * oI k (-(hₙ n)) φ.1 x := by
      rw [ae_restrict_iff' asU.measurableSet]
      refine Filter.Eventually.of_forall ?_
      intro x hx
      rw [jbq x hx]
    exact h_ae
  have nFa : ∀ n,
      ∫ x, oI k (hₙ n) bgx x * φ.1 x ∂(volume : Measure E) =
        -∫ x, bgx x * oI k (-(hₙ n)) φ.1 x ∂(volume : Measure E) := by
    intro n
    exact nBM
      (d := d) k (fBf n) seA aerc
  have aeri : ∀ n,
      ∫ x, oI k (hₙ n) bgx x * φ.1 x ∂(volume : Measure E) =
        ∫ x in Ω'', oI k (hₙ n) bgx x * φ.1 x
          ∂(volume : Measure E) := by
    intro n
    symm
    rw [show (∫ x in Ω'', oI k (hₙ n) bgx x * φ.1 x
          ∂(volume : Measure E)) =
        ∫ x, Ω''.indicator (fun y => oI k (hₙ n) bgx y * φ.1 y) x
          ∂(volume : Measure E) from
      (integral_indicator cqr.measurableSet).symm]
    refine integral_congr_ae ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    by_cases hx : x ∈ Ω''
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hxnot : x ∉ tsupport φ.1 := fun hxt => hx (φ.2.2.2 hxt)
      have hφx : φ.1 x = 0 := image_eq_zero_of_notMem_tsupport hxnot
      change (0 : ℝ) = oI k (hₙ n) bgx x * φ.1 x
      rw [hφx, mul_zero]
  have aerj : ∀ n,
      ∫ x in Ω'', oI k (hₙ n) bgx x * φ.1 x ∂(volume : Measure E) =
        ∫ x in Ω'', oI k (hₙ n) w x * φ.1 x
          ∂(volume : Measure E) := by
    intro n
    refine integral_congr_ae ?_
    have h_ae : ∀ᵐ x ∂((volume : Measure E).restrict Ω''),
        oI k (hₙ n) bgx x * φ.1 x = oI k (hₙ n) w x * φ.1 x := by
      rw [ae_restrict_iff' cqr.measurableSet]
      refine Filter.Eventually.of_forall ?_
      intro x _hx
      by_cases hxt : x ∈ tsupport φ.1
      · rw [aerf n x hxt]
      · have hφx : φ.1 x = 0 := image_eq_zero_of_notMem_tsupport hxt
        rw [hφx, mul_zero, mul_zero]
    exact h_ae
  have aerk : ∀ n, AEStronglyMeasurable (oI k (hₙ n) bgx)
      (volume : Measure E) :=
    fun n => elw (d := d) k _ seA.aestronglyMeasurable
  have aerl : ∀ n, AEStronglyMeasurable (oI k (hₙ n) bgx)
      ((volume : Measure E).restrict Ω'') :=
    fun n => (aerk n).restrict
  have aerm : ∀ n : ℕ, ∀ x ∈ Ω'',
      oI k (hₙ n) bgx x = oI k (hₙ n) w x := by
    intro n x fBg
    have eF9 : x ∈ closure Ω'' := subset_closure fBg
    have nE5 : x ∈ Ω :=
      dws (Metric.self_subset_cthickening _ eF9)
    have nE6 : x + (hₙ n) • EuclideanSpace.single k 1 ∈ Ω := by
      have h_dist : dist x (x + (hₙ n) • EuclideanSpace.single k 1) = |hₙ n| := by
        rw [dist_eq_norm]
        have heq : x - (x + (hₙ n) • EuclideanSpace.single k 1) =
            -((hₙ n) • EuclideanSpace.single k 1) := by abel
        rw [heq, norm_neg, norm_smul]
        rw [show ‖(EuclideanSpace.single k (1 : ℝ) : E)‖ = 1 by simp]
        rw [Real.norm_eq_abs, mul_one]
      have nE7 : x + (hₙ n) • EuclideanSpace.single k 1 ∈
          Metric.cthickening h₀ (closure Ω'') := by
        refine Metric.mem_cthickening_of_dist_le _ x h₀ (closure Ω'') eF9 ?_
        rw [dist_comm]; rw [h_dist]; exact nE4 n
      exact dws nE7
    have nE8 : oI k (hₙ n) bgx x =
        (bgx (x + (hₙ n) • EuclideanSpace.single k 1) - bgx x) / (hₙ n) := by
      rw [a3Y (d := d) k (fBf n) bgx x]
    have nE9 : oI k (hₙ n) w x =
        (w (x + (hₙ n) • EuclideanSpace.single k 1) - w x) / (hₙ n) := by
      rw [a3Y (d := d) k (fBf n) w x]
    rw [nE8, nE9]
    rw [jbq _ nE5, jbq _ nE6]
  have aern : ∀ n, oI k (hₙ n) bgx =ᵐ[
        (volume : Measure E).restrict Ω''] oI k (hₙ n) w := by
    intro n
    rw [Filter.EventuallyEq, ae_restrict_iff' cqr.measurableSet]
    refine Filter.Eventually.of_forall ?_
    intro x hx
    exact aerm n x hx
  have aero : ∀ n, AEStronglyMeasurable (oI k (hₙ n) w)
      ((volume : Measure E).restrict Ω'') := fun n =>
    (aerl n).congr (aern n)
  have aerp : ∀ n, MemLp (oI k (hₙ n) w) 2
      ((volume : Measure E).restrict Ω'') := fun n =>
    ⟨aero n, lt_of_le_of_lt (sez n) ENNReal.ofReal_lt_top⟩
  have aerq : ∀ n,
      |∫ x in Ω'', oI k (hₙ n) w x * φ.1 x ∂(volume : Measure E)| ≤
        M * (eLpNorm φ.1 2 ((volume : Measure E).restrict Ω'')).toReal := by
    intro n
    have h_cs := aeq6
      (μ := (volume : Measure E).restrict Ω'') (aerp n) elR
    have aerr :
        (eLpNorm (oI k (hₙ n) w) 2 ((volume : Measure E).restrict Ω'')).toReal
          ≤ M := by
      have hMto : (ENNReal.ofReal M).toReal = M := ENNReal.toReal_ofReal aRD
      calc (eLpNorm (oI k (hₙ n) w) 2 ((volume : Measure E).restrict Ω'')).toReal
          ≤ (ENNReal.ofReal M).toReal := by
            refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
            exact sez n
        _ = M := hMto
    have aert : 0 ≤ (eLpNorm φ.1 2 ((volume : Measure E).restrict Ω'')).toReal :=
      ENNReal.toReal_nonneg
    have hMul :
        (eLpNorm (oI k (hₙ n) w) 2 ((volume : Measure E).restrict Ω'')).toReal *
            (eLpNorm φ.1 2 ((volume : Measure E).restrict Ω'')).toReal ≤
          M * (eLpNorm φ.1 2 ((volume : Measure E).restrict Ω'')).toReal :=
      mul_le_mul_of_nonneg_right aerr aert
    have h_int_eq :
        ∫ x in Ω'', oI k (hₙ n) w x * φ.1 x ∂(volume : Measure E) =
          ∫ x, oI k (hₙ n) w x * φ.1 x ∂((volume : Measure E).restrict Ω'') :=
      rfl
    rw [h_int_eq]
    linarith
  have aeru : ∀ n,
      |∫ x, bgx x * oI k (-(hₙ n)) φ.1 x ∂(volume : Measure E)| ≤
        M * (eLpNorm φ.1 2 ((volume : Measure E).restrict Ω'')).toReal := by
    intro n
    have aerv := nFa n
    have dLl : ∫ x, oI k (hₙ n) bgx x * φ.1 x ∂(volume : Measure E) =
        ∫ x in Ω'', oI k (hₙ n) w x * φ.1 x ∂(volume : Measure E) := by
      rw [aeri n, aerj n]
    have aerw : |∫ x, oI k (hₙ n) bgx x * φ.1 x ∂(volume : Measure E)| =
        |∫ x in Ω'', oI k (hₙ n) w x * φ.1 x ∂(volume : Measure E)| := by
      rw [dLl]
    have aerx :
        |∫ x, oI k (hₙ n) bgx x * φ.1 x ∂(volume : Measure E)| ≤
          M * (eLpNorm φ.1 2 ((volume : Measure E).restrict Ω'')).toReal := by
      rw [aerw]; exact aerq n
    have aery : |∫ x, bgx x * oI k (-(hₙ n)) φ.1 x ∂(volume : Measure E)| =
        |∫ x, oI k (hₙ n) bgx x * φ.1 x ∂(volume : Measure E)| := by
      rw [aerv, abs_neg]
    rw [aery]
    exact aerx
  have aerz : ∀ n,
      |∫ x in Ω, w x * oI k (-(hₙ n)) φ.1 x ∂(volume : Measure E)| ≤
        M * (eLpNorm φ.1 2 ((volume : Measure E).restrict Ω'')).toReal := by
    intro n
    rw [← aerg n]
    exact aeru n
  have aerA :
      Tendsto (fun n =>
          |∫ x in Ω, w x * oI k (-(hₙ n)) φ.1 x ∂(volume : Measure E)|)
        atTop
        (𝓝 |∫ x in Ω, w x * (fderiv ℝ φ.1 x) (EuclideanSpace.single k 1)
          ∂(volume : Measure E)|) := by
    have := h_conv.abs
    simpa using this
  exact le_of_tendsto_of_tendsto'
    aerA tendsto_const_nhds (fun n => aerz n)
omit [NeZero d] in
lemma seC
    {Ω : Set E} (asU : IsOpen Ω)
    {Ω'' : Set E} (cqr : IsOpen Ω'')
    (cqs : Qh (closure Ω''))
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    (dws : Metric.cthickening h₀ (closure Ω'') ⊆ Ω)
    {w : E → ℝ}
    (bik : MemLp w 2 ((volume : Measure E).restrict Ω))
    (k : Fin d) {M : ℝ} (aRD : 0 ≤ M)
    (h_bdd : ∀ h : ℝ, 0 < |h| → |h| ≤ h₀ →
      eLpNorm (oI k h w) 2 ((volume : Measure E).restrict Ω'')
        ≤ ENNReal.ofReal M)
    (φ : cdT (d := d) Ω'') :
    |giZ (d := d) (Ω := Ω) (Ω'' := Ω'') bik k φ| ≤
      M * ‖cFJ (d := d) Ω'' φ‖ := by
  have h := aera (d := d) asU cqr
    cqs hh₀ dws bik k aRD h_bdd φ
  have e7x :
      ‖cFJ (d := d) Ω'' φ‖ =
        (eLpNorm φ.1 2 ((volume : Measure E).restrict Ω'')).toReal := by
    rw [show (cFJ (d := d) Ω'' φ :
        Lp ℝ 2 ((volume : Measure E).restrict Ω'')) =
      (cFI (d := d) (Ω'' := Ω'') φ.2.1 φ.2.2.1).toLp
        φ.1 from rfl]
    exact Lp.norm_toLp _ _
  rw [e7x]
  exact h
def gi0
    {Ω Ω'' : Set E}
    {w : E → ℝ}
    (bik : MemLp w 2 ((volume : Measure E).restrict Ω))
    (k : Fin d) :
    Lp ℝ 2 ((volume : Measure E).restrict Ω'') →L[ℝ] ℝ :=
  (giZ (d := d) (Ω := Ω) (Ω'' := Ω'') bik k).extendOfNorm
    (cFJ (d := d) Ω'')
omit [NeZero d] in
lemma aerB
    {Ω : Set E} (asU : IsOpen Ω)
    {Ω'' : Set E} (cqr : IsOpen Ω'')
    (cqs : Qh (closure Ω''))
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    (dws : Metric.cthickening h₀ (closure Ω'') ⊆ Ω)
    {w : E → ℝ}
    (bik : MemLp w 2 ((volume : Measure E).restrict Ω))
    (k : Fin d) {M : ℝ} (aRD : 0 ≤ M)
    (h_bdd : ∀ h : ℝ, 0 < |h| → |h| ≤ h₀ →
      eLpNorm (oI k h w) 2 ((volume : Measure E).restrict Ω'')
        ≤ ENNReal.ofReal M) :
    ‖gi0 (d := d) (Ω := Ω) (Ω'' := Ω'') bik k‖ ≤ M := by
  unfold gi0
  refine LinearMap.opNorm_extendOfNorm_le
    (sdT (d := d) cqr cqs)
    aRD ?_
  intro φ
  exact seC (d := d) asU cqr
    cqs hh₀ dws bik k aRD h_bdd φ
omit [NeZero d] in
lemma aerC
    {Ω : Set E} (asU : IsOpen Ω)
    {Ω'' : Set E} (cqr : IsOpen Ω'')
    (cqs : Qh (closure Ω''))
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    (dws : Metric.cthickening h₀ (closure Ω'') ⊆ Ω)
    {w : E → ℝ}
    (bik : MemLp w 2 ((volume : Measure E).restrict Ω))
    (k : Fin d) {M : ℝ} (aRD : 0 ≤ M)
    (h_bdd : ∀ h : ℝ, 0 < |h| → |h| ≤ h₀ →
      eLpNorm (oI k h w) 2 ((volume : Measure E).restrict Ω'')
        ≤ ENNReal.ofReal M)
    (φ : cdT (d := d) Ω'') :
    gi0 (d := d) (Ω := Ω) (Ω'' := Ω'') bik k
        (cFJ (d := d) Ω'' φ) =
      giZ (d := d) (Ω := Ω) (Ω'' := Ω'') bik k φ := by
  unfold gi0
  refine LinearMap.extendOfNorm_eq
    (sdT (d := d) cqr cqs)
    ⟨M, ?_⟩ φ
  intro ψ
  exact seC (d := d) asU cqr
    cqs hh₀ dws bik k aRD h_bdd ψ
def jbr
    {Ω Ω'' : Set E}
    {w : E → ℝ}
    (bik : MemLp w 2 ((volume : Measure E).restrict Ω))
    (k : Fin d) :
    Lp ℝ 2 ((volume : Measure E).restrict Ω'') :=
  (InnerProductSpace.toDual ℝ
      (Lp ℝ 2 ((volume : Measure E).restrict Ω''))).symm
    (gi0 (d := d) (Ω := Ω) (Ω'' := Ω'') bik k)
omit [NeZero d] in
lemma aerD
    {Ω Ω'' : Set E}
    {w : E → ℝ}
    (bik : MemLp w 2 ((volume : Measure E).restrict Ω))
    (k : Fin d) :
    ‖jbr (d := d) (Ω := Ω) (Ω'' := Ω'') bik k‖ =
      ‖gi0 (d := d) (Ω := Ω) (Ω'' := Ω'') bik k‖ := by
  unfold jbr
  exact (InnerProductSpace.toDual ℝ
    (Lp ℝ 2 ((volume : Measure E).restrict Ω''))).symm.norm_map _
omit [NeZero d] in
lemma aerE
    {Ω Ω'' : Set E}
    {w : E → ℝ}
    (bik : MemLp w 2 ((volume : Measure E).restrict Ω))
    (k : Fin d)
    (f : Lp ℝ 2 ((volume : Measure E).restrict Ω'')) :
    gi0 (d := d) (Ω := Ω) (Ω'' := Ω'') bik k f =
      ⟪jbr (d := d) (Ω := Ω) (Ω'' := Ω'') bik k, f⟫_ℝ := by
  unfold jbr
  rw [InnerProductSpace.toDual_symm_apply]
end Poincare.Analysis.Sobolev
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators
namespace Poincare.Analysis.Sobolev.beM
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
theorem ad7d
    {v : E → ℝ} (hv : Qf ℝ (⊤ : ℕ∞) v) (k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    Qf ℝ (⊤ : ℕ∞)
      (Poincare.Analysis.Sobolev.oI k h v) := by
  have giJ :
      Qf ℝ (⊤ : ℕ∞) (fun y : E => y + h • EuclideanSpace.single k 1) :=
    contDiff_id.add contDiff_const
  have h_comp :
      Qf ℝ (⊤ : ℕ∞) (fun y : E => v (y + h • EuclideanSpace.single k 1)) :=
    hv.comp giJ
  have h_sub :
      Qf ℝ (⊤ : ℕ∞)
        (fun y : E => v (y + h • EuclideanSpace.single k 1) - v y) :=
    h_comp.sub hv
  have h_div :
      Qf ℝ (⊤ : ℕ∞)
        (fun y : E => (v (y + h • EuclideanSpace.single k 1) - v y) / h) := by
    have heq :
        (fun y : E => (v (y + h • EuclideanSpace.single k 1) - v y) / h) =
          fun y : E =>
            h⁻¹ • (v (y + h • EuclideanSpace.single k 1) - v y) := by
      funext y
      rw [div_eq_inv_mul, smul_eq_mul]
    rw [heq]
    exact h_sub.const_smul h⁻¹
  have jav :
      (Poincare.Analysis.Sobolev.oI k h v) =
        fun y : E => (v (y + h • EuclideanSpace.single k 1) - v y) / h := by
    funext y
    exact Poincare.Analysis.Sobolev.a3Y
      (d := d) k hh v y
  rw [jav]
  exact h_div
omit [NeZero d] in
theorem ad9Q
    {v : E → ℝ} (hv : Qd v) (k : Fin d) (h : ℝ) :
    Qd
      (Poincare.Analysis.Sobolev.translate k h v) := by
  let φ : E ≃ₜ E := Homeomorph.addRight (h • EuclideanSpace.single k 1)
  have heq :
      Poincare.Analysis.Sobolev.translate k h v = v ∘ φ := by
    funext x
    rfl
  rw [heq]
  exact hv.comp_homeomorph φ
omit [NeZero d] in
theorem ad9R
    {v : E → ℝ} (hv : Qd v) (k : Fin d) (h : ℝ) :
    Qd
      (Poincare.Analysis.Sobolev.oI k h v) := by
  by_cases hh : h = 0
  · subst hh
    rw [Poincare.Analysis.Sobolev.dkv]
    exact HasCompactSupport.zero
  · have heq :
        Poincare.Analysis.Sobolev.oI k h v =
          (h⁻¹ : ℝ) •
            (Poincare.Analysis.Sobolev.translate k h v - v) := by
      funext x
      rw [Poincare.Analysis.Sobolev.a3Y
        (d := d) k hh v x]
      change (v (x + h • EuclideanSpace.single k 1) - v x) / h =
        h⁻¹ • (v (x + h • EuclideanSpace.single k 1) - v x)
      rw [div_eq_inv_mul, smul_eq_mul]
    rw [heq]
    have giJ :
        Qd
          (Poincare.Analysis.Sobolev.translate k h v) :=
      ad9Q (d := d) hv k h
    have h_diff :
        Qd
          (Poincare.Analysis.Sobolev.translate k h v - v) :=
      giJ.sub hv
    exact h_diff.smul_left
noncomputable def bpM
    (k : Fin d) (h : ℝ) (η u : E → ℝ) : E → ℝ :=
  Poincare.Analysis.Sobolev.oI k (-h)
    (fun y : E => η y ^ 2 *
      Poincare.Analysis.Sobolev.oI k h u y)
omit [NeZero d] in
theorem ad8B
    {η u : E → ℝ} (aLB : Qd η)
    (k : Fin d) (h : ℝ) :
    Qd (bpM k h η u) := by
  unfold bpM
  have ad9S : Qd (fun y : E => η y ^ 2) := by
    have heq : (fun y : E => η y ^ 2) = (fun y : E => η y * η y) := by
      funext y
      ring
    rw [heq]
    exact aLB.mul_right
  have nBw :
      Qd
        (fun y : E => η y ^ 2 *
          Poincare.Analysis.Sobolev.oI k h u y) :=
    ad9S.mul_right
  exact ad9R
    (d := d) nBw k (-h)
omit [NeZero d] in
private lemma sa6
    (η u : E → ℝ) (k : Fin d) (h : ℝ) :
    Function.support
        (fun y : E => η y ^ 2 *
          Poincare.Analysis.Sobolev.oI k h u y) ⊆
      Function.support η := by
  intro y hy
  have ad9T : η y ^ 2 ≠ 0 := by
    intro hsq
    apply hy
    change η y ^ 2 *
        Poincare.Analysis.Sobolev.oI k h u y = 0
    rw [hsq, zero_mul]
  intro hyη
  apply ad9T
  rw [hyη]
  simp
omit [NeZero d] in
theorem giC
    (η u : E → ℝ) (k : Fin d) (h : ℝ) :
    tsupport (bpM k h η u) ⊆
      Metric.cthickening |h| (tsupport η) := by
  unfold bpM
  set g : E → ℝ := fun y : E => η y ^ 2 *
    Poincare.Analysis.Sobolev.oI k h u y with hg_def
  have ad9U : IsClosed (Metric.cthickening |h| (tsupport η)) :=
    isClosed_cthickening
  have ad9V : tsupport η ⊆ Metric.cthickening |h| (tsupport η) :=
    self_subset_cthickening _
  have ad9W :
      ∀ y₀ ∈ tsupport η,
        y₀ - (-h) • EuclideanSpace.single k 1 ∈
          Metric.cthickening |h| (tsupport η) := by
    intro y₀ hy₀
    refine Metric.mem_cthickening_of_dist_le _ y₀ |h| (tsupport η) hy₀ ?_
    have dLj :
        ‖(EuclideanSpace.single k (1 : ℝ) : E)‖ = 1 := by simp
    have gis :
        dist (y₀ - (-h) • EuclideanSpace.single k 1) y₀ =
          ‖(-h) • EuclideanSpace.single k (1 : ℝ)‖ := by
      rw [dist_eq_norm]
      have :
          (y₀ - (-h) • EuclideanSpace.single k 1) - y₀ =
            -((-h) • EuclideanSpace.single k 1) := by
        rw [sub_right_comm, sub_self, zero_sub]
      rw [this, norm_neg]
    rw [gis]
    rw [norm_smul, dLj, mul_one, Real.norm_eq_abs, abs_neg]
  have jaw :
      Function.support
          (Poincare.Analysis.Sobolev.oI k (-h) g) ⊆
        Metric.cthickening |h| (tsupport η) := by
    intro x hx
    have hx_ne : Poincare.Analysis.Sobolev.oI k (-h) g x ≠ 0 :=
      hx
    by_cases hh : h = 0
    · subst hh
      exfalso
      apply hx_ne
      have ehu : (-(0 : ℝ)) = 0 := neg_zero
      rw [ehu]
      change Poincare.Analysis.Sobolev.oI k 0 g x = 0
      rw [Poincare.Analysis.Sobolev.dkv]
      rfl
    · have hnh : (-h) ≠ 0 := neg_ne_zero.mpr hh
      rw [Poincare.Analysis.Sobolev.a3Y
        (d := d) k hnh g x] at hx_ne
      have ad9X : g (x + (-h) • EuclideanSpace.single k 1) - g x ≠ 0 := by
        intro hnum
        apply hx_ne
        rw [hnum, zero_div]
      have h_or :
          g (x + (-h) • EuclideanSpace.single k 1) ≠ 0 ∨ g x ≠ 0 := by
        by_contra hboth
        rw [not_or] at hboth
        obtain ⟨hb1, hb2⟩ := hboth
        have hb1' : g (x + (-h) • EuclideanSpace.single k 1) = 0 :=
          not_not.mp hb1
        have hb2' : g x = 0 := not_not.mp hb2
        apply ad9X
        rw [hb1', hb2', sub_zero]
      cases h_or with
      | inl h1 =>
        have nBx :
            x + (-h) • EuclideanSpace.single k 1 ∈ Function.support g :=
          h1
        have nBz :
            x + (-h) • EuclideanSpace.single k 1 ∈ Function.support η :=
          sa6 (d := d) η u k h nBx
        have nBA :
            x + (-h) • EuclideanSpace.single k 1 ∈ tsupport η :=
          subset_closure nBz
        have ad9Z :
            x =
              (x + (-h) • EuclideanSpace.single k 1) -
                (-h) • EuclideanSpace.single k 1 := by
          rw [add_sub_cancel_right]
        rw [ad9Z]
        exact ad9W _ nBA
      | inr h2 =>
        have nBx : x ∈ Function.support g := h2
        have nBz : x ∈ Function.support η :=
          sa6 (d := d) η u k h nBx
        have nBA : x ∈ tsupport η := subset_closure nBz
        exact ad9V nBA
  exact (closure_minimal jaw ad9U)
end Poincare.Analysis.Sobolev.beM
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.gnx
open scoped ENNReal NNReal Convolution Pointwise BigOperators
namespace Poincare.Analysis.Sobolev.dM7
variable {d : ℕ} [NeZero d]
local notation "EuclN" => EuclideanSpace ℝ (Fin d)
noncomputable def bsE
    (k : Fin d) (h : ℝ) (η u : EuclN → ℝ) : EuclN → ℝ :=
  oI k (-h) (fun x => (η x)^2 * oI k h u x)
omit [NeZero d] in
theorem aeaG
    (k : Fin d) (h : ℝ) (η u : EuclN → ℝ) (x : EuclN) (hh : h ≠ 0) :
    bsE k h η u x =
      ((η (x + (-h) • EuclideanSpace.single k 1))^2 *
          oI k h u (x + (-h) • EuclideanSpace.single k 1) -
        (η x)^2 * oI k h u x) / (-h) := by
  unfold bsE
  rw [a3Y (d := d) k (neg_ne_zero.mpr hh)]
omit [NeZero d] in
@[simp] lemma afGG
    (k : Fin d) (η u : EuclN → ℝ) :
    bsE k 0 η u = 0 := by
  funext x
  unfold bsE
  simp [oI]
omit [NeZero d] in
theorem aeaH
    (k : Fin d) (h : ℝ) {η : EuclN → ℝ}
    (u : EuclN → ℝ) :
    Function.support (bsE k h η u) ⊆
      tsupport η ∪
        {x | x + (-h) • EuclideanSpace.single k 1 ∈ tsupport η} := by
  intro x hx
  rw [Function.mem_support] at hx
  by_cases hh : h = 0
  · exfalso
    apply hx
    subst hh
    unfold bsE
    simp [oI]
  · have h_apply := aeaG (d := d) k h η u x hh
    rw [h_apply] at hx
    have sbf : (η (x + (-h) • EuclideanSpace.single k 1))^2 *
        oI k h u (x + (-h) • EuclideanSpace.single k 1) -
        (η x)^2 * oI k h u x ≠ 0 := by
      intro h_zero
      apply hx
      rw [h_zero, zero_div]
    by_cases hηx : η x = 0
    · right
      have aeaI : (η x)^2 * oI k h u x = 0 := by
        rw [show (η x)^2 = 0 from by rw [hηx]; ring, zero_mul]
      rw [aeaI, sub_zero] at sbf
      have aeaJ : η (x + (-h) • EuclideanSpace.single k 1) ≠ 0 := by
        intro h_zero
        apply sbf
        rw [show (η (x + (-h) • EuclideanSpace.single k 1))^2 = 0 from by
          rw [h_zero]; ring, zero_mul]
      exact subset_tsupport η aeaJ
    · left
      exact subset_tsupport η hηx
omit [NeZero d] in
theorem nW8
    (k : Fin d) (h : ℝ) {η : EuclN → ℝ}
    (u : EuclN → ℝ) :
    tsupport (bsE k h η u) ⊆
      tsupport η ∪
        {x | x + (-h) • EuclideanSpace.single k 1 ∈ tsupport η} := by
  have aeaK : Qo
      (fun x : EuclN => x + (-h) • EuclideanSpace.single k 1) :=
    continuous_id.add continuous_const
  have aeaL : IsClosed
      {x : EuclN | x + (-h) • EuclideanSpace.single k 1 ∈ tsupport η} :=
    (isClosed_tsupport η).preimage aeaK
  have aeaM : IsClosed
      (tsupport η ∪
        {x : EuclN | x + (-h) • EuclideanSpace.single k 1 ∈ tsupport η}) :=
    (isClosed_tsupport η).union aeaL
  refine closure_minimal ?_ aeaM
  exact aeaH (d := d) k h u
omit [NeZero d] in
theorem ji3
    (k : Fin d) (h : ℝ) {η : EuclN → ℝ} (kBZ : Qd η)
    (u : EuclN → ℝ) :
    Qd (bsE k h η u) := by
  set v : EuclN := (-h) • EuclideanSpace.single k 1 with eFu
  set eGe : EuclN ≃ₜ EuclN := Homeomorph.addRight v with afGH
  have h_set_eq :
      {x : EuclN | x + v ∈ tsupport η} = eGe ⁻¹' (tsupport η) := by
    ext x
    simp [eGe]
  have aeaN :
      eGe ⁻¹' (tsupport η) = eGe.symm '' (tsupport η) := by
    ext x
    constructor
    · intro hx
      refine ⟨eGe x, hx, ?_⟩
      exact eGe.symm_apply_apply x
    · intro hx
      obtain ⟨y, hy, hyx⟩ := hx
      have hxy : eGe x = y := by
        rw [← hyx, eGe.apply_symm_apply]
      rw [Set.mem_preimage, hxy]
      exact hy
  have aeaO : Qh (eGe ⁻¹' (tsupport η)) := by
    rw [aeaN]
    exact kBZ.image eGe.symm.continuous
  have aeaP : Qh (tsupport η ∪
      {x : EuclN | x + v ∈ tsupport η}) := by
    rw [h_set_eq]
    exact kBZ.union aeaO
  have h_sub : tsupport (bsE k h η u) ⊆
      tsupport η ∪ {x : EuclN | x + v ∈ tsupport η} :=
    nW8 (d := d) k h u
  exact aeaP.of_isClosed_subset (isClosed_tsupport _) h_sub
omit [NeZero d] in
private lemma sbg
    (k : Fin d) (h : ℝ) {u : EuclN → ℝ}
    (c6C : LocallyIntegrable u (volume : Measure EuclN)) :
    LocallyIntegrable (oI k h u) (volume : Measure EuclN) := by
  by_cases hh : h = 0
  · subst hh
    rw [dkv]
    exact locallyIntegrable_const _
  · have aeaQ : oI k h u =
        fun x => h⁻¹ * (translate k h u x) + (-h⁻¹) * u x := by
      funext x
      rw [a3Y (d := d) k hh u x]
      change (u (x + h • EuclideanSpace.single k 1) - u x) / h =
        h⁻¹ * u (x + h • EuclideanSpace.single k 1) + (-h⁻¹) * u x
      field_simp; ring
    rw [aeaQ]
    have aeaR : LocallyIntegrable (translate k h u)
        (volume : Measure EuclN) := by
      have hMP : MeasurePreserving
          (fun x : EuclN => x + h • EuclideanSpace.single k 1)
          volume volume :=
        measurePreserving_add_right volume _
      let τ : EuclN ≃ₜ EuclN :=
        Homeomorph.addRight (h • EuclideanSpace.single k 1)
      have nBD : MeasurableEmbedding τ := τ.measurableEmbedding
      have nBE : MeasurePreserving τ volume volume := by
        rw [show (τ : EuclN → EuclN) =
          fun x => x + h • EuclideanSpace.single k 1 from rfl]
        exact hMP
      intro x
      obtain ⟨V, nBF, hf_int⟩ := c6C (τ x)
      refine ⟨τ ⁻¹' V, ?_, ?_⟩
      · exact τ.continuous.continuousAt.preimage_mem_nhds nBF
      · have h_eq : translate k h u = u ∘ (τ : EuclN → EuclN) := rfl
        rw [h_eq]
        exact (nBE.integrableOn_comp_preimage nBD (f := u) (s := V)).mpr hf_int
    have h1 : LocallyIntegrable (fun x : EuclN => h⁻¹ * translate k h u x)
        (volume : Measure EuclN) := by
      have cXD : (fun x : EuclN => h⁻¹ * translate k h u x) =
          h⁻¹ • translate k h u := by
        funext x; rw [Pi.smul_apply, smul_eq_mul]
      rw [cXD]
      exact aeaR.smul h⁻¹
    have h2 : LocallyIntegrable (fun x : EuclN => (-h⁻¹) * u x)
        (volume : Measure EuclN) := by
      have cXD : (fun x : EuclN => (-h⁻¹) * u x) = (-h⁻¹) • u := by
        funext x; rw [Pi.smul_apply, smul_eq_mul]
      rw [cXD]
      exact c6C.smul (-h⁻¹)
    exact h1.add h2
omit [NeZero d] in
private lemma nBL
    {η f : EuclN → ℝ} (hη : Qo η)
    (kBW : LocallyIntegrable f (volume : Measure EuclN)) :
    LocallyIntegrable (fun x => η x * f x) (volume : Measure EuclN) := by
  rw [← locallyIntegrableOn_univ] at kBW ⊢
  have hcl : IsLocallyClosed (Set.univ : Set EuclN) :=
    isClosed_univ.isLocallyClosed
  exact LocallyIntegrableOn.continuousOn_mul kBW hη.continuousOn hcl
omit [NeZero d] in
private lemma sbh
    {f : EuclN → ℝ}
    (hf : LocallyIntegrable f ((volume : Measure EuclN).restrict Set.univ)) :
    LocallyIntegrable f (volume : Measure EuclN) := by
  rwa [Measure.restrict_univ] at hf
omit [NeZero d] in
private lemma sbi
    {f : EuclN → ℝ} (hf : LocallyIntegrable f (volume : Measure EuclN)) :
    LocallyIntegrable f ((volume : Measure EuclN).restrict Set.univ) := by
  rwa [Measure.restrict_univ]
omit [NeZero d] in
theorem kNx
    (k j : Fin d) (h : ℝ) {η u g_j : EuclN → ℝ}
    (hη : Qf ℝ (⊤ : ℕ∞) η)
    (c6C :
      LocallyIntegrable u ((volume : Measure EuclN).restrict Set.univ))
    (eGd :
      LocallyIntegrable g_j ((volume : Measure EuclN).restrict Set.univ))
    (hwp : Poincare.Analysis.Sobolev.Weak.aaK (d := d) j g_j u Set.univ) :
    Poincare.Analysis.Sobolev.Weak.aaK (d := d) j
      (oI k (-h)
        (fun y =>
          (η y)^2 * oI k h g_j y +
          2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
            oI k h u y))
      (bsE k h η u) Set.univ := by
  have bKA : Qo η := hη.continuous
  have b36 : Qo (fun y : EuclN => (η y)^2) := bKA.pow 2
  have jax : Differentiable ℝ η := hη.differentiable (by simp)
  have aeaS : Qo
      (fun y : EuclN => (fderiv ℝ η y) (EuclideanSpace.single j 1)) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have aeaT : Qo
      (fun y : EuclN => 2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1)) :=
    (continuous_const.mul bKA).mul aeaS
  have aeaU : LocallyIntegrable u (volume : Measure EuclN) :=
    sbh (d := d) c6C
  have aeaV : LocallyIntegrable g_j (volume : Measure EuclN) :=
    sbh (d := d) eGd
  have kBY : LocallyIntegrable (oI k h u)
      (volume : Measure EuclN) :=
    sbg (d := d) k h aeaU
  have nBK : LocallyIntegrable (oI k h g_j)
      (volume : Measure EuclN) :=
    sbg (d := d) k h aeaV
  have aeaW : LocallyIntegrable
      (fun y => (η y)^2 * oI k h u y) (volume : Measure EuclN) :=
    nBL (d := d) b36 kBY
  have aeaX : LocallyIntegrable
      (fun y => (η y)^2 * oI k h u y)
      ((volume : Measure EuclN).restrict Set.univ) :=
    sbi (d := d) aeaW
  have aeaY : LocallyIntegrable
      (fun y => (η y)^2 * oI k h g_j y) (volume : Measure EuclN) :=
    nBL (d := d) b36 nBK
  have aeaZ : LocallyIntegrable
      (fun y => 2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
          oI k h u y)
      (volume : Measure EuclN) :=
    nBL (d := d) aeaT kBY
  have aea0 : LocallyIntegrable
      (fun y => (η y)^2 * oI k h g_j y +
        2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
          oI k h u y)
      (volume : Measure EuclN) :=
    aeaY.add aeaZ
  have aea1 : LocallyIntegrable
      (fun y => (η y)^2 * oI k h g_j y +
        2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
          oI k h u y)
      ((volume : Measure EuclN).restrict Set.univ) :=
    sbi (d := d) aea0
  have sbj :
      Poincare.Analysis.Sobolev.Weak.aaK (d := d) j
        (fun y => (η y)^2 * oI k h g_j y +
          ((fderiv ℝ (fun z => (η z)^2) y) (EuclideanSpace.single j 1)) *
            oI k h u y)
        (fun y => (η y)^2 * oI k h u y) Set.univ :=
    sbe (d := d) k j h hη
      c6C eGd hwp
  have h_eq :
      (fun y : EuclN =>
        (η y)^2 * oI k h g_j y +
          ((fderiv ℝ (fun z => (η z)^2) y) (EuclideanSpace.single j 1)) *
            oI k h u y) =
      (fun y : EuclN =>
        (η y)^2 * oI k h g_j y +
          2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
            oI k h u y) := by
    funext y
    rw [fderiv_fun_pow 2 (jax y)]
    rw [smul_apply]
    have h1 : (η y) ^ ((2 : ℕ) - 1) = η y := by norm_num
    rw [h1]
    have h_two : ((2 : ℕ) • η y) = 2 * η y := by
      rw [two_smul]; ring
    rw [h_two, smul_eq_mul]
  rw [h_eq] at sbj
  unfold bsE
  exact jiG (d := d) k j (-h)
    aeaX aea1 sbj
end Poincare.Analysis.Sobolev.dM7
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
namespace dM4
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private lemma ja0 {u : E → ℝ} (hu : Qf ℝ (⊤ : ℕ∞) u) :
    Qo (fun y : E => ‖fderiv ℝ u y‖) :=
  continuous_norm.comp (hu.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0))
omit [NeZero d] in
theorem nDz
    {p : ℝ} {x₀ : E} {R : ℝ} (hR : 0 < R)
    {u : E → ℝ} (hu : Qf ℝ (⊤ : ℕ∞) u) :
    MemLp (fun y : E => ‖fderiv ℝ u y‖) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x₀ R)) := by
  have hcont : Qo (fun y : E => ‖fderiv ℝ u y‖) := ja0 hu
  have hfin : (volume.restrict (Metric.ball x₀ R)) (Set.univ) < ⊤ := by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall x₀ R) hcont.continuousOn
  have ely : 0 ≤ M := by
    have h1 : x₀ ∈ Metric.closedBall x₀ R := Metric.mem_closedBall_self hR.le
    exact le_trans (norm_nonneg _) (hM x₀ h1)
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
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_one, mul_one]
    have := hM y hy'
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    exact this
private theorem aei8
    {p : ℝ} (hp : (d : ℝ) < p) {x₀ : E} {R : ℝ} (hR : 0 < R)
    {u : E → ℝ} (hu : Qf ℝ (⊤ : ℕ∞) u)
    {x : E} (hx : x ∈ Metric.ball x₀ R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ‖u x - ⨍ y in Metric.ball x₀ R, u y ∂volume‖ ≤
        C *
          (eLpNorm (fun y => ‖fderiv ℝ u y‖) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x₀ R))).toReal := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have dLo : (1 : ℝ) ≤ d :=
    by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  have hp_pos : 0 < p := lt_trans hd_pos hp
  have hp_one : 1 < p := by linarith
  have cNB : 0 < p - 1 := by linarith
  set q : ℝ := p / (p - 1) with eGi
  have hq_pos : 0 < q := div_pos hp_pos cNB
  have scJ : 1 ≤ q := by
    rw [eGi, le_div_iff₀ cNB]; linarith
  have nDA : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp_one
  have hrep := scG (d := d) hR hu hx
  set C₁ : ℝ := (2 : ℝ) ^ d / ((d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal) with nDB
  have hvol_pos : (0 : ℝ) < (volume (Metric.ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hC₁_pos : 0 < C₁ := by
    rw [nDB]; positivity
  have hf_nonneg : ∀ y : E, 0 ≤ ‖fderiv ℝ u y‖ := fun y => norm_nonneg _
  have hK_nonneg : ∀ y : E, 0 ≤ ‖x - y‖ ^ (1 - (d : ℝ)) := fun y =>
    Real.rpow_nonneg (norm_nonneg _) _
  have d1N : MemLp (fun y : E => ‖fderiv ℝ u y‖) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x₀ R)) :=
    nDz (d := d) hR hu
  have nDC : MemLp (fun y : E => ‖x - y‖ ^ (1 - (d : ℝ))) (ENNReal.ofReal q)
      (volume.restrict (Metric.ball x₀ R)) :=
    scI (d := d) hp hR x
  set μ : Measure E := volume.restrict (Metric.ball x₀ R) with d1T
  have nDD : AEMeasurable (fun y : E => ENNReal.ofReal (‖fderiv ℝ u y‖)) μ :=
    d1N.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have nDE : AEMeasurable (fun y : E => ENNReal.ofReal (‖x - y‖ ^ (1 - (d : ℝ)))) μ :=
    nDC.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have d3z := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := μ) nDA nDD nDE
  have nDF :
      (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ))) ∂μ) ≤
        (∫⁻ y, (ENNReal.ofReal ‖fderiv ℝ u y‖) ^ p ∂μ) ^ (1 / p) *
        (∫⁻ y, (ENNReal.ofReal (‖x - y‖ ^ (1 - (d : ℝ)))) ^ q ∂μ) ^ (1 / q) := by
    have dLl :
        (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ))) ∂μ) =
        ∫⁻ a,
          ((fun y => ENNReal.ofReal ‖fderiv ℝ u y‖) *
            (fun y => ENNReal.ofReal (‖x - y‖ ^ (1 - (d : ℝ))))) a ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards with y
      rw [Pi.mul_apply, ENNReal.ofReal_mul (hf_nonneg y)]
    rw [dLl]
    exact d3z
  have nDG : ∀ y : E, (ENNReal.ofReal (‖fderiv ℝ u y‖)) ^ p =
      ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p) := by
    intro y
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  have nDH : ∀ y : E, (ENNReal.ofReal (‖x - y‖ ^ (1 - (d : ℝ)))) ^ q =
      ENNReal.ofReal (‖x - y‖ ^ ((1 - (d : ℝ)) * q)) := by
    intro y
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le]
    congr 1
    rw [← Real.rpow_mul (norm_nonneg _)]
  have nDI :
      (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ))) ∂μ) ≤
        (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p) ∂μ) ^ (1 / p) *
          (∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ ((1 - (d : ℝ)) * q)) ∂μ) ^ (1 / q) := by
    refine nDF.trans_eq ?_
    rw [show (∫⁻ a, (ENNReal.ofReal (‖fderiv ℝ u a‖)) ^ p ∂μ) =
        ∫⁻ y, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p) ∂μ from
      lintegral_congr_ae (Eventually.of_forall nDG)]
    rw [show (∫⁻ a, (ENNReal.ofReal (‖x - a‖ ^ (1 - (d : ℝ)))) ^ q ∂μ) =
        ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ ((1 - (d : ℝ)) * q)) ∂μ from
      lintegral_congr_ae (Eventually.of_forall nDH)]
  have ja1 : IntegrableOn (fun y => ‖fderiv ℝ u y‖ ^ p) (Metric.ball x₀ R) volume := by
    have h1 := d1N.integrable_norm_rpow
      (by rw [Ne, ENNReal.ofReal_eq_zero]; exact not_le.mpr hp_pos) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp_pos.le] at h1
    refine h1.congr (ae_of_all _ fun y => ?_)
    change ‖‖fderiv ℝ u y‖‖ ^ p = ‖fderiv ℝ u y‖ ^ p
    rw [show ‖‖fderiv ℝ u y‖‖ = ‖fderiv ℝ u y‖ from
      Real.norm_of_nonneg (norm_nonneg _)]
  have nDJ :
      ∫⁻ y, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p) ∂μ =
      ENNReal.ofReal (∫ y in Metric.ball x₀ R, ‖fderiv ℝ u y‖ ^ p ∂volume) := by
    rw [d1T]
    rw [← ofReal_integral_eq_lintegral_ofReal ja1
      (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg _) _)]
  set α : ℝ := (1 - (d : ℝ)) * q with cXK
  have g3P : -(d : ℝ) < α := by
    have cFG : -(d : ℝ) * (p - 1) < (1 - (d : ℝ)) * p := by nlinarith [hp]
    have dLm : -(d : ℝ) = -(d : ℝ) * (p - 1) / (p - 1) :=
      (mul_div_cancel_right₀ _ cNB.ne').symm
    rw [dLm]
    rw [show α = (1 - (d : ℝ)) * p / (p - 1) from by simp [cXK, eGi]; ring]
    exact (div_lt_div_iff_of_pos_right cNB).mpr cFG
  have nDK : IntegrableOn (fun y : E => ‖x - y‖ ^ α)
      (Metric.ball x₀ R) volume := by
    have hsub : Metric.ball x₀ R ⊆ Metric.ball x (R + dist x x₀) := by
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      calc dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
        _ < R + dist x₀ x := by linarith
        _ = R + dist x x₀ := by rw [dist_comm]
    have e7B : 0 < R + dist x x₀ := by have := dist_nonneg (x := x) (y := x₀); linarith
    have elL :
        IntegrableOn (fun y : E => ‖y‖ ^ α) (Metric.ball (0 : E) (R + dist x x₀)) volume :=
      g3O (d := d) g3P e7B
    have hmp := measurePreserving_add_right (volume : Measure E) x
    have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
    have hpre : ((· + x) ⁻¹' Metric.ball x (R + dist x x₀)) =
        Metric.ball (0 : E) (R + dist x x₀) := by
      ext z; simp [Metric.mem_ball]
    have h_eq : ∀ w : E, ‖x - (w + x)‖ ^ α = ‖w‖ ^ α := by
      intro w
      congr 1
      rw [show x - (w + x) = -w from by abel]
      rw [norm_neg]
    have elM :
        IntegrableOn (fun w : E => ‖x - (w + x)‖ ^ α) (Metric.ball (0 : E) (R + dist x x₀))
          volume := by
      refine elL.congr (ae_of_all _ ?_)
      intro w
      exact (h_eq w).symm
    have e7C : IntegrableOn (fun y : E => ‖x - y‖ ^ α)
        (Metric.ball x (R + dist x x₀)) volume := by
      have := (hmp.integrableOn_comp_preimage (β := E) (e := (· + x))
        (f := fun y : E => ‖x - y‖ ^ α) (s := Metric.ball x (R + dist x x₀)) hemb).mp
      apply this
      have ddZ : (fun y => ‖x - y‖ ^ α) ∘ (· + x) =
          fun w : E => ‖x - (w + x)‖ ^ α := by funext; rfl
      rw [ddZ, hpre]
      exact elM
    exact e7C.mono_set hsub
  have nDL :
      ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ α) ∂μ =
      ENNReal.ofReal (∫ y in Metric.ball x₀ R, ‖x - y‖ ^ α ∂volume) := by
    rw [d1T]
    rw [← ofReal_integral_eq_lintegral_ofReal nDK
      (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg _) _)]
  have nDM : IntegrableOn (fun y : E => ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)))
      (Metric.ball x₀ R) volume := by
    have nDN := ja0 hu
    obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn
      (isCompact_closedBall x₀ R) nDN.continuousOn
    have ely : 0 ≤ M :=
      le_trans (norm_nonneg _) (hM x₀ (Metric.mem_closedBall_self hR.le))
    have nDO : IntegrableOn (fun y : E => ‖x - y‖ ^ (1 - (d : ℝ)))
        (Metric.ball x₀ R) volume := by
      have nDP : -(d : ℝ) < 1 - (d : ℝ) := by linarith
      have hsub : Metric.ball x₀ R ⊆ Metric.ball x (R + dist x x₀) := by
        intro y hy
        rw [Metric.mem_ball] at hy ⊢
        calc dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
          _ < R + dist x₀ x := by linarith
          _ = R + dist x x₀ := by rw [dist_comm]
      have e7B : 0 < R + dist x x₀ := by
        have := dist_nonneg (x := x) (y := x₀); linarith
      have elL :
          IntegrableOn (fun y : E => ‖y‖ ^ (1 - (d : ℝ)))
            (Metric.ball (0 : E) (R + dist x x₀)) volume :=
        g3O (d := d) nDP e7B
      have hmp := measurePreserving_add_right (volume : Measure E) x
      have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
      have hpre : ((· + x) ⁻¹' Metric.ball x (R + dist x x₀)) =
          Metric.ball (0 : E) (R + dist x x₀) := by
        ext z; simp [Metric.mem_ball]
      have h_eq : ∀ w : E, ‖x - (w + x)‖ ^ (1 - (d : ℝ)) = ‖w‖ ^ (1 - (d : ℝ)) := by
        intro w
        congr 1
        rw [show x - (w + x) = -w from by abel]
        rw [norm_neg]
      have elM :
          IntegrableOn (fun w : E => ‖x - (w + x)‖ ^ (1 - (d : ℝ)))
            (Metric.ball (0 : E) (R + dist x x₀)) volume := by
        refine elL.congr (ae_of_all _ ?_)
        intro w
        exact (h_eq w).symm
      have e7C : IntegrableOn (fun y : E => ‖x - y‖ ^ (1 - (d : ℝ)))
          (Metric.ball x (R + dist x x₀)) volume := by
        have := (hmp.integrableOn_comp_preimage (β := E) (e := (· + x))
          (f := fun y : E => ‖x - y‖ ^ (1 - (d : ℝ)))
          (s := Metric.ball x (R + dist x x₀)) hemb).mp
        apply this
        have ddZ : (fun y => ‖x - y‖ ^ (1 - (d : ℝ))) ∘ (· + x) =
            fun w : E => ‖x - (w + x)‖ ^ (1 - (d : ℝ)) := by funext; rfl
        rw [ddZ, hpre]
        exact elM
      exact e7C.mono_set hsub
    refine Integrable.mono (nDO.const_mul M) ?_ ?_
    · refine AEStronglyMeasurable.restrict ?_
      have h1 : AEStronglyMeasurable (fun y : E => ‖fderiv ℝ u y‖) volume :=
        (ja0 hu).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun y : E => ‖x - y‖ ^ (1 - (d : ℝ))) volume :=
        nDk (1 - (d : ℝ)) x
      exact h1.mul h2
    · refine ae_restrict_iff' measurableSet_ball |>.mpr ?_
      filter_upwards with y hy
      have hy' : y ∈ Metric.closedBall x₀ R := Metric.ball_subset_closedBall hy
      have jaX : ‖fderiv ℝ u y‖ ≤ M := by
        have elK := hM y hy'
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at elK
        exact elK
      have fBa : 0 ≤ ‖x - y‖ ^ (1 - (d : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
      have nDQ : 0 ≤ ‖fderiv ℝ u y‖ := norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg nDQ fBa)]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ely fBa)]
      exact mul_le_mul_of_nonneg_right jaX fBa
  have nDR :
      ∫⁻ y, ENNReal.ofReal (‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ))) ∂μ =
      ENNReal.ofReal
        (∫ y in Metric.ball x₀ R, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume) := by
    rw [d1T]
    rw [← ofReal_integral_eq_lintegral_ofReal nDM (ae_of_all _ fun y =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
  set elP : ℝ := ∫ y in Metric.ball x₀ R, ‖fderiv ℝ u y‖ ^ p ∂volume with nDS
  set d1W : ℝ := ∫ y in Metric.ball x₀ R, ‖x - y‖ ^ α ∂volume with aei9
  have fBb : 0 ≤ elP := setIntegral_nonneg measurableSet_ball
    (fun y _ => Real.rpow_nonneg (norm_nonneg _) _)
  have kCz : 0 ≤ d1W := setIntegral_nonneg measurableSet_ball
    (fun y _ => Real.rpow_nonneg (norm_nonneg _) _)
  have nDT :
      ∫ y in Metric.ball x₀ R, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume ≤
      elP ^ (1 / p) * d1W ^ (1 / q) := by
    have hineq := nDI
    rw [nDR, nDJ, nDL] at hineq
    rw [ENNReal.ofReal_rpow_of_nonneg fBb (by positivity : 0 ≤ (1 / p : ℝ))] at hineq
    rw [ENNReal.ofReal_rpow_of_nonneg kCz (by positivity : 0 ≤ (1 / q : ℝ))] at hineq
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg fBb _)] at hineq
    rwa [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hineq
  refine ⟨C₁ * d1W ^ (1 / q), by positivity, ?_⟩
  calc ‖u x - ⨍ y in Metric.ball x₀ R, u y ∂volume‖
      ≤ C₁ * ∫ y in Metric.ball x₀ R, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := hrep
    _ ≤ C₁ * (elP ^ (1 / p) * d1W ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left nDT hC₁_pos.le
    _ = (C₁ * d1W ^ (1 / q)) * elP ^ (1 / p) := by ring
    _ = (C₁ * d1W ^ (1 / q)) *
          (eLpNorm (fun y => ‖fderiv ℝ u y‖) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x₀ R))).toReal := by
        congr 1
        rw [nDS]
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
          (by rw [Ne, ENNReal.ofReal_eq_zero]; exact not_le.mpr hp_pos)
          ENNReal.ofReal_ne_top]
        rw [ENNReal.toReal_ofReal hp_pos.le]
        have h_eq :
            ∫⁻ y in Metric.ball x₀ R, ‖‖fderiv ℝ u y‖‖ₑ ^ p ∂volume =
            ENNReal.ofReal (∫ y in Metric.ball x₀ R, ‖fderiv ℝ u y‖ ^ p ∂volume) := by
          have nDU :
              ∫⁻ y in Metric.ball x₀ R, ‖‖fderiv ℝ u y‖‖ₑ ^ p ∂volume =
              ∫⁻ y in Metric.ball x₀ R, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p) ∂volume := by
            refine lintegral_congr_ae ?_
            filter_upwards with y
            rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
            rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
          rw [nDU]
          exact (ofReal_integral_eq_lintegral_ofReal ja1
            (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg _) _)).symm
        rw [h_eq]
        rw [show (ENNReal.ofReal (∫ y in Metric.ball x₀ R, ‖fderiv ℝ u y‖ ^ p) ^ (1 / p)).toReal =
            ((ENNReal.ofReal (∫ y in Metric.ball x₀ R, ‖fderiv ℝ u y‖ ^ p)).toReal) ^ (1 / p) from
            (ENNReal.toReal_rpow _ _).symm]
        rw [ENNReal.toReal_ofReal fBb]
def bEq (d : ℕ) (p : ℝ) : ℝ :=
  let q : ℝ := p / (p - 1)
  let α : ℝ := (1 - (d : ℝ)) * q
  let dα : ℝ := (d : ℝ) + α
  let C₁ : ℝ := (2 : ℝ) ^ d /
    ((d : ℝ) * (volume (Metric.ball (0 : Qa ℝ (Fin d)) 1)).toReal)
  C₁ * ((d : ℝ) * (volume (Metric.ball (0 : Qa ℝ (Fin d)) 1)).toReal *
    (2 : ℝ) ^ dα / dα) ^ (1 / q)
theorem scj {d : ℕ} [NeZero d] {p : ℝ} (hp : (d : ℝ) < p) :
    0 ≤ bEq d p := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have dLo : (1 : ℝ) ≤ d :=
    by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  have hp_pos : 0 < p := lt_trans hd_pos hp
  have hp_one : 1 < p := lt_of_le_of_lt dLo hp
  have cNB : 0 < p - 1 := by linarith
  have hq_pos : 0 < p / (p - 1) := div_pos hp_pos cNB
  have cXK : (1 - (d : ℝ)) * (p / (p - 1)) =
      (1 - (d : ℝ)) * (p / (p - 1)) := rfl
  have nDV : (0 : ℝ) < (d : ℝ) + (1 - (d : ℝ)) * (p / (p - 1)) := by
    have cFG : -(d : ℝ) * (p - 1) < (1 - (d : ℝ)) * p := by nlinarith [hp]
    have dLm : -(d : ℝ) = -(d : ℝ) * (p - 1) / (p - 1) :=
      (mul_div_cancel_right₀ _ cNB.ne').symm
    have heq : (1 - (d : ℝ)) * (p / (p - 1)) = (1 - (d : ℝ)) * p / (p - 1) := by ring
    rw [heq]
    have : -(d : ℝ) < (1 - (d : ℝ)) * p / (p - 1) := by
      rw [dLm]
      exact (div_lt_div_iff_of_pos_right cNB).mpr cFG
    linarith
  have hvol_pos : (0 : ℝ) < (volume (Metric.ball (0 : Qa ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  unfold bEq
  positivity
theorem jaP
    {p : ℝ} (hp : (d : ℝ) < p) {z : E} {r : ℝ} (hr : 0 < r)
    {u : E → ℝ} (hu : Qf ℝ (⊤ : ℕ∞) u)
    {x : E} (hx : x ∈ Metric.ball z r) :
    ‖u x - ⨍ y in Metric.ball z r, u y ∂volume‖ ≤
      bEq d p * r ^ (1 - (d : ℝ) / p) *
        (eLpNorm (fun y => ‖fderiv ℝ u y‖) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball z r))).toReal := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have dLo : (1 : ℝ) ≤ d :=
    by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  have hp_pos : 0 < p := lt_trans hd_pos hp
  have hp_one : 1 < p := lt_of_le_of_lt dLo hp
  have cNB : 0 < p - 1 := by linarith
  set q : ℝ := p / (p - 1) with eGi
  have hq_pos : 0 < q := div_pos hp_pos cNB
  have scJ : 1 ≤ q := by
    rw [eGi, le_div_iff₀ cNB]; linarith
  have nDA : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp_one
  have hrep := scG (d := d) hr hu hx
  set α : ℝ := (1 - (d : ℝ)) * q with cXK
  have g3P : -(d : ℝ) < α := by
    have cFG : -(d : ℝ) * (p - 1) < (1 - (d : ℝ)) * p := by nlinarith [hp]
    have dLm : -(d : ℝ) = -(d : ℝ) * (p - 1) / (p - 1) :=
      (mul_div_cancel_right₀ _ cNB.ne').symm
    rw [dLm]
    rw [show α = (1 - (d : ℝ)) * p / (p - 1) from by simp [cXK, eGi]; ring]
    exact (div_lt_div_iff_of_pos_right cNB).mpr cFG
  have nDV : (0 : ℝ) < (d : ℝ) + α := by linarith
  have aeja :
      ∫ y in Metric.ball z r, ‖x - y‖ ^ α ∂volume ≤
        (d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal *
          (2 * r) ^ ((d : ℝ) + α) / ((d : ℝ) + α) := by
    have h1 := aehA (d := d) g3P (z := z) (x := x)
      (R := r) hr
    have hxz : dist x z < r := by rw [Metric.mem_ball] at hx; exact hx
    have aejb : r + dist x z ≤ 2 * r := by linarith
    have afHG : 0 ≤ 2 * r := by linarith
    have aejc : 0 ≤ r + dist x z := by have := dist_nonneg (x := x) (y := z); linarith
    have aejd : (r + dist x z) ^ ((d : ℝ) + α) ≤ (2 * r) ^ ((d : ℝ) + α) := by
      apply Real.rpow_le_rpow aejc aejb nDV.le
    calc ∫ y in Metric.ball z r, ‖x - y‖ ^ α ∂volume
        ≤ (d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal *
            (r + dist x z) ^ ((d : ℝ) + α) / ((d : ℝ) + α) := h1
      _ ≤ (d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal *
            (2 * r) ^ ((d : ℝ) + α) / ((d : ℝ) + α) := by
          apply div_le_div_of_nonneg_right _ nDV.le
          apply mul_le_mul_of_nonneg_left aejd
          have afHH : 0 ≤ (volume (Metric.ball (0 : E) 1)).toReal := by positivity
          have g3B : 0 ≤ (d : ℝ) := hd_pos.le
          positivity
  obtain ⟨C, cxH, hbound⟩ := aei8 (d := d) hp hr hu hx
  set C₁ : ℝ := (2 : ℝ) ^ d / ((d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal) with nDB
  have hvol_pos : (0 : ℝ) < (volume (Metric.ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hC₁_pos : 0 < C₁ := by rw [nDB]; positivity
  set elP : ℝ := ∫ y in Metric.ball z r, ‖fderiv ℝ u y‖ ^ p ∂volume with nDS
  set d1W : ℝ := ∫ y in Metric.ball z r, ‖x - y‖ ^ α ∂volume with aei9
  have fBb : 0 ≤ elP := setIntegral_nonneg measurableSet_ball
    (fun y _ => Real.rpow_nonneg (norm_nonneg _) _)
  have kCz : 0 ≤ d1W := setIntegral_nonneg measurableSet_ball
    (fun y _ => Real.rpow_nonneg (norm_nonneg _) _)
  have d1N : MemLp (fun y : E => ‖fderiv ℝ u y‖) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball z r)) :=
    nDz (d := d) hr hu
  have nDC : MemLp (fun y : E => ‖x - y‖ ^ (1 - (d : ℝ))) (ENNReal.ofReal q)
      (volume.restrict (Metric.ball z r)) :=
    scI (d := d) hp hr x
  set μ : Measure E := volume.restrict (Metric.ball z r) with d1T
  have nDD : AEMeasurable (fun y : E => ENNReal.ofReal (‖fderiv ℝ u y‖)) μ :=
    d1N.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have nDE : AEMeasurable (fun y : E => ENNReal.ofReal (‖x - y‖ ^ (1 - (d : ℝ)))) μ :=
    nDC.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have d3z := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := μ) nDA nDD nDE
  have hf_nonneg : ∀ y : E, 0 ≤ ‖fderiv ℝ u y‖ := fun y => norm_nonneg _
  have nDF :
      (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ))) ∂μ) ≤
        (∫⁻ y, (ENNReal.ofReal ‖fderiv ℝ u y‖) ^ p ∂μ) ^ (1 / p) *
        (∫⁻ y, (ENNReal.ofReal (‖x - y‖ ^ (1 - (d : ℝ)))) ^ q ∂μ) ^ (1 / q) := by
    have dLl :
        (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ))) ∂μ) =
        ∫⁻ a,
          ((fun y => ENNReal.ofReal ‖fderiv ℝ u y‖) *
            (fun y => ENNReal.ofReal (‖x - y‖ ^ (1 - (d : ℝ))))) a ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards with y
      rw [Pi.mul_apply, ENNReal.ofReal_mul (hf_nonneg y)]
    rw [dLl]
    exact d3z
  have nDG : ∀ y : E, (ENNReal.ofReal (‖fderiv ℝ u y‖)) ^ p =
      ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p) := by
    intro y; rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  have nDH : ∀ y : E, (ENNReal.ofReal (‖x - y‖ ^ (1 - (d : ℝ)))) ^ q =
      ENNReal.ofReal (‖x - y‖ ^ ((1 - (d : ℝ)) * q)) := by
    intro y
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le]
    congr 1
    rw [← Real.rpow_mul (norm_nonneg _)]
  have nDI :
      (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ))) ∂μ) ≤
        (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p) ∂μ) ^ (1 / p) *
          (∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ ((1 - (d : ℝ)) * q)) ∂μ) ^ (1 / q) := by
    refine nDF.trans_eq ?_
    rw [show (∫⁻ a, (ENNReal.ofReal (‖fderiv ℝ u a‖)) ^ p ∂μ) =
        ∫⁻ y, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p) ∂μ from
      lintegral_congr_ae (Eventually.of_forall nDG)]
    rw [show (∫⁻ a, (ENNReal.ofReal (‖x - a‖ ^ (1 - (d : ℝ)))) ^ q ∂μ) =
        ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ ((1 - (d : ℝ)) * q)) ∂μ from
      lintegral_congr_ae (Eventually.of_forall nDH)]
  have ja1 : IntegrableOn (fun y => ‖fderiv ℝ u y‖ ^ p) (Metric.ball z r) volume := by
    have h1 := d1N.integrable_norm_rpow
      (by rw [Ne, ENNReal.ofReal_eq_zero]; exact not_le.mpr hp_pos) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp_pos.le] at h1
    refine h1.congr (ae_of_all _ fun y => ?_)
    change ‖‖fderiv ℝ u y‖‖ ^ p = ‖fderiv ℝ u y‖ ^ p
    rw [show ‖‖fderiv ℝ u y‖‖ = ‖fderiv ℝ u y‖ from
      Real.norm_of_nonneg (norm_nonneg _)]
  have nDJ :
      ∫⁻ y, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p) ∂μ =
      ENNReal.ofReal (∫ y in Metric.ball z r, ‖fderiv ℝ u y‖ ^ p ∂volume) := by
    rw [d1T]
    rw [← ofReal_integral_eq_lintegral_ofReal ja1
      (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg _) _)]
  have nDK : IntegrableOn (fun y : E => ‖x - y‖ ^ α)
      (Metric.ball z r) volume := by
    have hsub : Metric.ball z r ⊆ Metric.ball x (r + dist x z) := by
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      calc dist y x ≤ dist y z + dist z x := dist_triangle y z x
        _ < r + dist z x := by linarith
        _ = r + dist x z := by rw [dist_comm]
    have e7B : 0 < r + dist x z := by have := dist_nonneg (x := x) (y := z); linarith
    have elL :
        IntegrableOn (fun y : E => ‖y‖ ^ α) (Metric.ball (0 : E) (r + dist x z)) volume :=
      g3O (d := d) g3P e7B
    have hmp := measurePreserving_add_right (volume : Measure E) x
    have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
    have hpre : ((· + x) ⁻¹' Metric.ball x (r + dist x z)) =
        Metric.ball (0 : E) (r + dist x z) := by
      ext z; simp [Metric.mem_ball]
    have h_eq : ∀ w : E, ‖x - (w + x)‖ ^ α = ‖w‖ ^ α := by
      intro w
      congr 1
      rw [show x - (w + x) = -w from by abel, norm_neg]
    have elM :
        IntegrableOn (fun w : E => ‖x - (w + x)‖ ^ α) (Metric.ball (0 : E) (r + dist x z))
          volume := by
      refine elL.congr (ae_of_all _ ?_)
      intro w; exact (h_eq w).symm
    have e7C : IntegrableOn (fun y : E => ‖x - y‖ ^ α)
        (Metric.ball x (r + dist x z)) volume := by
      have := (hmp.integrableOn_comp_preimage (β := E) (e := (· + x))
        (f := fun y : E => ‖x - y‖ ^ α) (s := Metric.ball x (r + dist x z)) hemb).mp
      apply this
      have ddZ : (fun y => ‖x - y‖ ^ α) ∘ (· + x) =
          fun w : E => ‖x - (w + x)‖ ^ α := by funext; rfl
      rw [ddZ, hpre]
      exact elM
    exact e7C.mono_set hsub
  have nDL :
      ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ α) ∂μ =
      ENNReal.ofReal (∫ y in Metric.ball z r, ‖x - y‖ ^ α ∂volume) := by
    rw [d1T]
    rw [← ofReal_integral_eq_lintegral_ofReal nDK
      (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg _) _)]
  have nDM : IntegrableOn (fun y : E => ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)))
      (Metric.ball z r) volume := by
    have nDN := ja0 hu
    obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn
      (isCompact_closedBall z r) nDN.continuousOn
    have ely : 0 ≤ M :=
      le_trans (norm_nonneg _) (hM z (Metric.mem_closedBall_self hr.le))
    have nDO : IntegrableOn (fun y : E => ‖x - y‖ ^ (1 - (d : ℝ)))
        (Metric.ball z r) volume := by
      have nDP : -(d : ℝ) < 1 - (d : ℝ) := by linarith
      have hsub : Metric.ball z r ⊆ Metric.ball x (r + dist x z) := by
        intro y hy
        rw [Metric.mem_ball] at hy ⊢
        calc dist y x ≤ dist y z + dist z x := dist_triangle y z x
          _ < r + dist z x := by linarith
          _ = r + dist x z := by rw [dist_comm]
      have e7B : 0 < r + dist x z := by
        have := dist_nonneg (x := x) (y := z); linarith
      have elL :
          IntegrableOn (fun y : E => ‖y‖ ^ (1 - (d : ℝ)))
            (Metric.ball (0 : E) (r + dist x z)) volume :=
        g3O (d := d) nDP e7B
      have hmp := measurePreserving_add_right (volume : Measure E) x
      have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
      have hpre : ((· + x) ⁻¹' Metric.ball x (r + dist x z)) =
          Metric.ball (0 : E) (r + dist x z) := by
        ext z; simp [Metric.mem_ball]
      have h_eq : ∀ w : E, ‖x - (w + x)‖ ^ (1 - (d : ℝ)) = ‖w‖ ^ (1 - (d : ℝ)) := by
        intro w
        congr 1
        rw [show x - (w + x) = -w from by abel, norm_neg]
      have elM :
          IntegrableOn (fun w : E => ‖x - (w + x)‖ ^ (1 - (d : ℝ)))
            (Metric.ball (0 : E) (r + dist x z)) volume := by
        refine elL.congr (ae_of_all _ ?_)
        intro w; exact (h_eq w).symm
      have e7C : IntegrableOn (fun y : E => ‖x - y‖ ^ (1 - (d : ℝ)))
          (Metric.ball x (r + dist x z)) volume := by
        have := (hmp.integrableOn_comp_preimage (β := E) (e := (· + x))
          (f := fun y : E => ‖x - y‖ ^ (1 - (d : ℝ)))
          (s := Metric.ball x (r + dist x z)) hemb).mp
        apply this
        have ddZ : (fun y => ‖x - y‖ ^ (1 - (d : ℝ))) ∘ (· + x) =
            fun w : E => ‖x - (w + x)‖ ^ (1 - (d : ℝ)) := by funext; rfl
        rw [ddZ, hpre]
        exact elM
      exact e7C.mono_set hsub
    refine Integrable.mono (nDO.const_mul M) ?_ ?_
    · refine AEStronglyMeasurable.restrict ?_
      have h1 : AEStronglyMeasurable (fun y : E => ‖fderiv ℝ u y‖) volume :=
        (ja0 hu).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun y : E => ‖x - y‖ ^ (1 - (d : ℝ))) volume :=
        nDk (1 - (d : ℝ)) x
      exact h1.mul h2
    · refine ae_restrict_iff' measurableSet_ball |>.mpr ?_
      filter_upwards with y hy
      have hy' : y ∈ Metric.closedBall z r := Metric.ball_subset_closedBall hy
      have jaX : ‖fderiv ℝ u y‖ ≤ M := by
        have elK := hM y hy'
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at elK
        exact elK
      have fBa : 0 ≤ ‖x - y‖ ^ (1 - (d : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
      have nDQ : 0 ≤ ‖fderiv ℝ u y‖ := norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg nDQ fBa)]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ely fBa)]
      exact mul_le_mul_of_nonneg_right jaX fBa
  have nDR :
      ∫⁻ y, ENNReal.ofReal (‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ))) ∂μ =
      ENNReal.ofReal
        (∫ y in Metric.ball z r, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume) := by
    rw [d1T]
    rw [← ofReal_integral_eq_lintegral_ofReal nDM (ae_of_all _ fun y =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
  have nDT :
      ∫ y in Metric.ball z r, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume ≤
      elP ^ (1 / p) * d1W ^ (1 / q) := by
    have hineq := nDI
    rw [nDR, nDJ, nDL] at hineq
    rw [ENNReal.ofReal_rpow_of_nonneg fBb (by positivity : 0 ≤ (1 / p : ℝ))] at hineq
    rw [ENNReal.ofReal_rpow_of_nonneg kCz (by positivity : 0 ≤ (1 / q : ℝ))] at hineq
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg fBb _)] at hineq
    rwa [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hineq
  set g3S : ℝ := (d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal *
        (2 * r) ^ ((d : ℝ) + α) / ((d : ℝ) + α) with scS
  have afHI : 0 ≤ g3S := by
    have hr_nn : 0 ≤ 2 * r := by linarith
    rw [scS]; positivity
  have aeje : d1W ≤ g3S := aeja
  have aejf : d1W ^ (1 / q) ≤ g3S ^ (1 / q) := by
    apply Real.rpow_le_rpow kCz aeje (by positivity : (0 : ℝ) ≤ 1 / q)
  have aejg : ((d : ℝ) + α) / q = 1 - (d : ℝ) / p := by
    rw [cXK, eGi]
    field_simp
    ring
  have aejh : (2 * r : ℝ) ^ ((d : ℝ) + α) =
      (2 : ℝ) ^ ((d : ℝ) + α) * r ^ ((d : ℝ) + α) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
  set cHj : ℝ := (d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal *
      (2 : ℝ) ^ ((d : ℝ) + α) / ((d : ℝ) + α) with scT
  have aeji : 0 ≤ cHj := by
    rw [scT]; positivity
  have aejj : g3S = cHj * r ^ ((d : ℝ) + α) := by
    rw [scS, scT]
    rw [aejh]
    ring
  have scU : g3S ^ (1 / q) = cHj ^ (1 / q) * r ^ (((d : ℝ) + α) / q) := by
    rw [aejj]
    rw [Real.mul_rpow aeji (Real.rpow_nonneg hr.le _)]
    congr 1
    rw [← Real.rpow_mul hr.le]
    congr 1
    field_simp
  rw [aejg] at scU
  have aejk : bEq d p = C₁ * cHj ^ (1 / q) := by
    unfold bEq cHj C₁ q α
    rfl
  calc ‖u x - ⨍ y in Metric.ball z r, u y ∂volume‖
      ≤ C₁ * ∫ y in Metric.ball z r, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume :=
        hrep
    _ ≤ C₁ * (elP ^ (1 / p) * d1W ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left nDT hC₁_pos.le
    _ ≤ C₁ * (elP ^ (1 / p) * g3S ^ (1 / q)) := by
        apply mul_le_mul_of_nonneg_left
        · apply mul_le_mul_of_nonneg_left aejf
          exact Real.rpow_nonneg fBb _
        · exact hC₁_pos.le
    _ = (C₁ * cHj ^ (1 / q)) * r ^ (1 - (d : ℝ) / p) * elP ^ (1 / p) := by
        rw [scU]; ring
    _ = bEq d p * r ^ (1 - (d : ℝ) / p) * elP ^ (1 / p) := by
        rw [aejk]
    _ = bEq d p * r ^ (1 - (d : ℝ) / p) *
          (eLpNorm (fun y => ‖fderiv ℝ u y‖) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball z r))).toReal := by
        congr 1
        rw [nDS]
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
          (by rw [Ne, ENNReal.ofReal_eq_zero]; exact not_le.mpr hp_pos)
          ENNReal.ofReal_ne_top]
        rw [ENNReal.toReal_ofReal hp_pos.le]
        have h_eq :
            ∫⁻ y in Metric.ball z r, ‖‖fderiv ℝ u y‖‖ₑ ^ p ∂volume =
            ENNReal.ofReal (∫ y in Metric.ball z r, ‖fderiv ℝ u y‖ ^ p ∂volume) := by
          have nDU :
              ∫⁻ y in Metric.ball z r, ‖‖fderiv ℝ u y‖‖ₑ ^ p ∂volume =
              ∫⁻ y in Metric.ball z r, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p) ∂volume := by
            refine lintegral_congr_ae ?_
            filter_upwards with y
            rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
            rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
          rw [nDU]
          exact (ofReal_integral_eq_lintegral_ofReal ja1
            (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg _) _)).symm
        rw [h_eq]
        rw [show (ENNReal.ofReal (∫ y in Metric.ball z r, ‖fderiv ℝ u y‖ ^ p) ^ (1 / p)).toReal =
            ((ENNReal.ofReal (∫ y in Metric.ball z r, ‖fderiv ℝ u y‖ ^ p)).toReal) ^ (1 / p) from
            (ENNReal.toReal_rpow _ _).symm]
        rw [ENNReal.toReal_ofReal fBb]
omit [NeZero d] in
lemma aef2
    {p : ℝ} {x₀ z : E} {R r : ℝ} (hR : 0 < R)
    {u : E → ℝ} (hu : Qf ℝ (⊤ : ℕ∞) u)
    (hsub : Metric.ball z r ⊆ Metric.ball x₀ R) :
    (eLpNorm (fun y => ‖fderiv ℝ u y‖) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball z r))).toReal ≤
    (eLpNorm (fun y => ‖fderiv ℝ u y‖) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x₀ R))).toReal := by
  have scV :
      (volume.restrict (Metric.ball z r) : Measure E) ≤
        (volume.restrict (Metric.ball x₀ R) : Measure E) :=
    Measure.restrict_mono_set _ hsub
  have g3T :
      eLpNorm (fun y => ‖fderiv ℝ u y‖) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball z r)) ≤
        eLpNorm (fun y => ‖fderiv ℝ u y‖) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x₀ R)) :=
    eLpNorm_mono_measure _ scV
  have nDW :
      eLpNorm (fun y => ‖fderiv ℝ u y‖) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x₀ R)) ≠ ⊤ :=
    (nDz (d := d) hR hu).eLpNorm_ne_top
  exact ENNReal.toReal_mono nDW g3T
omit [NeZero d] in
private theorem aejl
    {p : ℝ} (_hp_pos : 0 < p) {x₀ : E} {R : ℝ} (_hR : 0 < R)
    {u : E → ℝ} (hu : Qf ℝ (⊤ : ℕ∞) u) :
    MemLp u (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R)) := by
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall x₀ R) hu.continuous.continuousOn
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ R)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top
  refine MemLp.of_le_mul (g := fun _ : E => (1 : ℝ)) (c := M) ?_ ?_ ?_
  · exact memLp_const (1 : ℝ)
  · exact hu.continuous.aestronglyMeasurable.restrict
  · refine ae_restrict_iff' measurableSet_ball |>.mpr ?_
    filter_upwards with y hy
    have hy' : y ∈ Metric.closedBall x₀ R := Metric.ball_subset_closedBall hy
    have elK := hM y hy'
    rw [norm_one, mul_one]
    exact elK
omit [NeZero d] in
private lemma aejm
    {p : ℝ} (hp_one : 1 < p) {x₀ : E} {R : ℝ} (hR : 0 < R)
    {u : E → ℝ} (hu : Qf ℝ (⊤ : ℕ∞) u) :
    ∫ y in Metric.ball x₀ R, ‖u y‖ ∂volume ≤
      (eLpNorm u (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R))).toReal *
        ((volume (Metric.ball x₀ R)).toReal) ^ (1 - 1 / p) := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp_one
  have elQ : MemLp u (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x₀ R)) := aejl hp_pos hR hu
  set μ : Measure E := volume.restrict (Metric.ball x₀ R) with d1T
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [d1T, Measure.restrict_apply_univ]
    exact measure_ball_lt_top
  have aejn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp_one.le
  have scW := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (f := u)
    aejn elQ.aestronglyMeasurable
  have hp_top : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have aejo : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal = 1 - 1 / p := by
    rw [hp_top]
    simp
  rw [aejo] at scW
  have aejp : (0 : ℝ) ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one hp_pos]; exact hp_one.le
  have h_lt_top : eLpNorm u (ENNReal.ofReal p) μ *
      (μ Set.univ) ^ (1 - 1 / p) ≠ ⊤ := by
    have h_finite : (μ Set.univ) ≠ ⊤ := measure_ne_top _ _
    have nDW : eLpNorm u (ENNReal.ofReal p) μ ≠ ⊤ := elQ.eLpNorm_ne_top
    exact ENNReal.mul_ne_top nDW
      (ENNReal.rpow_ne_top_of_nonneg aejp h_finite)
  have kCA := ENNReal.toReal_mono h_lt_top scW
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at kCA
  have hu_int : Integrable u μ := by
    rw [d1T]
    have aejq : IntegrableOn u (Metric.closedBall x₀ R) volume :=
      hu.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x₀ R)
    exact aejq.mono_set ball_subset_closedBall
  have aejr :
      (eLpNorm u 1 μ).toReal = ∫ y in Metric.ball x₀ R, ‖u y‖ ∂volume := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    have g3U :
        ∫⁻ y, ‖u y‖ₑ ∂μ = ENNReal.ofReal (∫ y in Metric.ball x₀ R, ‖u y‖ ∂volume) := by
      have h_eq :
          ∫⁻ y, ‖u y‖ₑ ∂μ = ∫⁻ y, ENNReal.ofReal ‖u y‖ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards with y
        rw [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs]
      rw [h_eq, d1T]
      exact (ofReal_integral_eq_lintegral_ofReal hu_int.norm
        (ae_of_all _ fun _ => norm_nonneg _)).symm
    rw [g3U]
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  rw [aejr] at kCA
  rw [d1T, Measure.restrict_apply_univ] at kCA
  exact kCA
omit [NeZero d] in
lemma aegg
    {p : ℝ} (hp_one : 1 < p) {x₀ : E} {R : ℝ} (hR : 0 < R)
    {u : E → ℝ} (hu : Qf ℝ (⊤ : ℕ∞) u) :
    ‖⨍ y in Metric.ball x₀ R, u y ∂volume‖ ≤
      (eLpNorm u (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R))).toReal *
        ((volume (Metric.ball x₀ R)).toReal) ^ (-(1 / p)) := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp_one
  have hvol_pos : 0 < (volume (Metric.ball x₀ R)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hR).ne' measure_ball_lt_top.ne
  have aejs :
      ⨍ y in Metric.ball x₀ R, u y ∂volume =
        ((volume (Metric.ball x₀ R)).toReal)⁻¹ • ∫ y in Metric.ball x₀ R, u y ∂volume := by
    rw [setAverage_eq, measureReal_def]
  rw [aejs, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (ENNReal.toReal_nonneg)]
  have ja2 :
      ‖∫ y in Metric.ball x₀ R, u y ∂volume‖ ≤
        ∫ y in Metric.ball x₀ R, ‖u y‖ ∂volume := by
    exact norm_integral_le_integral_norm _
  have aejt := aejm (x₀ := x₀) hp_one hR hu
  have fA3 :
      ‖∫ y in Metric.ball x₀ R, u y ∂volume‖ ≤
        (eLpNorm u (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R))).toReal *
          ((volume (Metric.ball x₀ R)).toReal) ^ (1 - 1 / p) :=
    le_trans ja2 aejt
  have aeju : 0 ≤ ((volume (Metric.ball x₀ R)).toReal)⁻¹ :=
    inv_nonneg.mpr ENNReal.toReal_nonneg
  have afHJ : 0 ≤ (eLpNorm u (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x₀ R))).toReal := ENNReal.toReal_nonneg
  have nBl :
      ((volume (Metric.ball x₀ R)).toReal)⁻¹ * ‖∫ y in Metric.ball x₀ R, u y ∂volume‖ ≤
        ((volume (Metric.ball x₀ R)).toReal)⁻¹ *
          ((eLpNorm u (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R))).toReal *
            ((volume (Metric.ball x₀ R)).toReal) ^ (1 - 1 / p)) :=
    mul_le_mul_of_nonneg_left fA3 aeju
  have aejv :
      ((volume (Metric.ball x₀ R)).toReal)⁻¹ *
        ((volume (Metric.ball x₀ R)).toReal) ^ (1 - 1 / p) =
      ((volume (Metric.ball x₀ R)).toReal) ^ (-(1 / p)) := by
    rw [show ((volume (Metric.ball x₀ R)).toReal)⁻¹ =
      ((volume (Metric.ball x₀ R)).toReal) ^ (-1 : ℝ) from
      (Real.rpow_neg_one _).symm]
    rw [← Real.rpow_add hvol_pos]
    congr 1
    ring
  calc ((volume (Metric.ball x₀ R)).toReal)⁻¹ *
        ‖∫ y in Metric.ball x₀ R, u y ∂volume‖
      ≤ ((volume (Metric.ball x₀ R)).toReal)⁻¹ *
          ((eLpNorm u (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R))).toReal *
            ((volume (Metric.ball x₀ R)).toReal) ^ (1 - 1 / p)) := nBl
    _ = (eLpNorm u (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x₀ R))).toReal *
          (((volume (Metric.ball x₀ R)).toReal)⁻¹ *
            ((volume (Metric.ball x₀ R)).toReal) ^ (1 - 1 / p)) := by ring
    _ = (eLpNorm u (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x₀ R))).toReal *
          ((volume (Metric.ball x₀ R)).toReal) ^ (-(1 / p)) := by
        rw [aejv]
end dM4
end Sobolev
end Analysis
end Poincare
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Poincare
namespace Analysis
namespace Sobolev
namespace Euclidean
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
lemma nEu
    {η : E → ℝ}
    (hη : Qf ℝ (⊤ : ℕ∞) η)
    (i : Fin d) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y : E => (fderiv ℝ η y) (EuclideanSpace.single i 1)) x‖ ≤
      ‖iteratedFDeriv ℝ (j + 1) η x‖ := by
  have aemR : Qf ℝ ((j + 1 : ℕ) : ℕ∞) η := by
    refine hη.of_le ?_
    exact_mod_cast (le_top : ((j + 1 : ℕ) : ℕ∞) ≤ ⊤)
  have hf : Qf ℝ ((j : ℕ) : ℕ∞) (fderiv ℝ η) := by
    refine aemR.fderiv_right (m := ((j : ℕ) : ℕ∞)) ?_
    push_cast; exact le_refl _
  have h1 : ‖iteratedFDeriv ℝ j (fun y : E => (fderiv ℝ η y) (EuclideanSpace.single i 1)) x‖
      ≤ ‖(EuclideanSpace.single i (1 : ℝ))‖ *
          ‖iteratedFDeriv ℝ j (fderiv ℝ η) x‖ := by
    refine norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (f := fderiv ℝ η)
      (c := EuclideanSpace.single i (1 : ℝ)) (n := j)
      (x := x) hf.contDiffAt ?_
    exact le_refl _
  have h2 : ‖iteratedFDeriv ℝ j (fderiv ℝ η) x‖ = ‖iteratedFDeriv ℝ (j + 1) η x‖ :=
    norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := η) (n := j) (x := x)
  calc
    ‖iteratedFDeriv ℝ j (fun y : E => (fderiv ℝ η y) (EuclideanSpace.single i 1)) x‖
        ≤ ‖(EuclideanSpace.single i (1 : ℝ))‖ *
            ‖iteratedFDeriv ℝ j (fderiv ℝ η) x‖ := h1
    _ = 1 * ‖iteratedFDeriv ℝ (j + 1) η x‖ := by
          rw [h2]
          congr 1
          simp
    _ = ‖iteratedFDeriv ℝ (j + 1) η x‖ := one_mul _
lemma nEv
    {η : E → ℝ} (hη : Qf ℝ (⊤ : ℕ∞) η) (i : Fin d) :
    Qf ℝ (⊤ : ℕ∞)
      (fun x : E => (fderiv ℝ η x) (EuclideanSpace.single i 1)) := by
  have h : Qf ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η := by
    simpa using hη
  have hfd : Qf ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ η) := by
    refine h.fderiv_right (m := (⊤ : ℕ∞)) ?_
    simp
  have eoj : Qf ℝ (⊤ : ℕ∞) (fderiv ℝ η) := by
    simpa using hfd
  exact eoj.clm_apply contDiff_const
theorem awB.sdt
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {η u : E → ℝ}
    (hη : Qf ℝ (⊤ : ℕ∞) η)
    {C : ℝ}
    (cFH : ∀ x ∈ Ω, ‖η x‖ ≤ C)
    (elS : ∀ x ∈ Ω, ‖fderiv ℝ η x‖ ≤ C)
    (hu : Poincare.Analysis.Sobolev.Weak.awB (d := d) p u Ω) :
    Poincare.Analysis.Sobolev.Weak.awB (d := d) p (fun x => η x * u x) Ω := by
  classical
  refine ⟨?_, ?_⟩
  · refine MemLp.of_le_mul (g := u) (c := C) hu.1 ?_ ?_
    · exact hη.continuous.aestronglyMeasurable.mul hu.1.aestronglyMeasurable
    · refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
      exact Filter.Eventually.of_forall fun x hx => by
        calc
          ‖η x * u x‖ = ‖η x‖ * ‖u x‖ := norm_mul _ _
          _ ≤ C * ‖u x‖ := by
                gcongr
                exact cFH x hx
  · intro i
    obtain ⟨g, hg_memLp, cXG⟩ := hu.2 i
    refine ⟨fun x => η x * g x + (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x, ?_, ?_⟩
    · have h1 : MemLp (fun x => η x * g x) p (volume.restrict Ω) := by
        refine MemLp.of_le_mul (g := g) (c := C) hg_memLp ?_ ?_
        · exact hη.continuous.aestronglyMeasurable.mul hg_memLp.aestronglyMeasurable
        · refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
          exact Filter.Eventually.of_forall fun x hx => by
            calc
              ‖η x * g x‖ = ‖η x‖ * ‖g x‖ := norm_mul _ _
              _ ≤ C * ‖g x‖ := by
                    gcongr
                    exact cFH x hx
      have b8C :
          Qo (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1)) :=
        (hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
          continuous_const
      have h2 : MemLp (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x)
          p (volume.restrict Ω) := by
        refine MemLp.of_le_mul (g := u) (c := C) hu.1 ?_ ?_
        · exact b8C.aestronglyMeasurable.mul hu.1.aestronglyMeasurable
        · refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
          exact Filter.Eventually.of_forall fun x hx => by
            calc
              ‖(fderiv ℝ η x) (EuclideanSpace.single i 1) * u x‖
                  = ‖(fderiv ℝ η x) (EuclideanSpace.single i 1)‖ * ‖u x‖ := norm_mul _ _
              _ ≤ ‖fderiv ℝ η x‖ * ‖u x‖ := by
                    gcongr
                    exact ContinuousLinearMap.le_opNorm _ _ |>.trans (by
                      rw [show ‖(EuclideanSpace.single i (1 : ℝ))‖ = 1 by simp,
                          mul_one])
              _ ≤ C * ‖u x‖ := by
                    gcongr
                    exact elS x hx
      exact MemLp.ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl) (h1.add h2)
    · have a8w : LocallyIntegrable u (volume.restrict Ω) :=
        hu.1.locallyIntegrable hp
      have di7 : LocallyIntegrable g (volume.restrict Ω) :=
        hg_memLp.locallyIntegrable hp
      exact Poincare.Analysis.Sobolev.Weak.aaK.bVZ hΩ cXG hη a8w di7
theorem aemS
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {η u : E → ℝ}
    (hη : Qf ℝ (⊤ : ℕ∞) η)
    {C : ℝ}
    (cFH : ∀ x ∈ Ω, ‖η x‖ ≤ C)
    (elS : ∀ x ∈ Ω, ‖fderiv ℝ η x‖ ≤ C)
    (hu : Poincare.Analysis.Sobolev.Weak.awB (d := d) p u Ω) (i : Fin d) :
    afg (d := d) p i (fun x => η x * u x) Ω
      =ᵐ[volume.restrict Ω]
      (fun x => η x * afg (d := d) p i u Ω x +
        (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) := by
  classical
  have hηu : Poincare.Analysis.Sobolev.Weak.awB (d := d) p (fun x => η x * u x) Ω :=
    awB.sdt (d := d) hp hΩ hη cFH elS hu
  have hLHS : Poincare.Analysis.Sobolev.Weak.aaK (d := d) i
      (afg p i (fun x => η x * u x) Ω) (fun x => η x * u x) Ω :=
    aMo hηu i
  have a8w : LocallyIntegrable u (volume.restrict Ω) :=
    hu.1.locallyIntegrable hp
  have aemT : LocallyIntegrable (afg p i u Ω) (volume.restrict Ω) :=
    (aXW hu i).locallyIntegrable hp
  have aemU : Poincare.Analysis.Sobolev.Weak.aaK (d := d) i
      (afg p i u Ω) u Ω :=
    aMo hu i
  have hRHS : Poincare.Analysis.Sobolev.Weak.aaK (d := d) i
      (fun x => η x * afg p i u Ω x +
        (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x)
      (fun x => η x * u x) Ω :=
    Poincare.Analysis.Sobolev.Weak.aaK.bVZ hΩ aemU hη a8w aemT
  have aemV : LocallyIntegrable
      (afg p i (fun x => η x * u x) Ω) (volume.restrict Ω) :=
    (aXW hηu i).locallyIntegrable hp
  have aemW :
      MemLp (fun x => η x * afg p i u Ω x) p (volume.restrict Ω) := by
    refine MemLp.of_le_mul (g := afg p i u Ω) (c := C)
      (aXW hu i) ?_ ?_
    · exact hη.continuous.aestronglyMeasurable.mul
        (aXW hu i).aestronglyMeasurable
    · refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
      exact Filter.Eventually.of_forall fun x hx => by
        calc
          ‖η x * afg p i u Ω x‖
              = ‖η x‖ * ‖afg p i u Ω x‖ := norm_mul _ _
          _ ≤ C * ‖afg p i u Ω x‖ := by
                gcongr
                exact cFH x hx
  have b8C :
      Qo (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1)) :=
    (hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
      continuous_const
  have aemX :
      MemLp (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x)
        p (volume.restrict Ω) := by
    refine MemLp.of_le_mul (g := u) (c := C) hu.1 ?_ ?_
    · exact b8C.aestronglyMeasurable.mul hu.1.aestronglyMeasurable
    · refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
      exact Filter.Eventually.of_forall fun x hx => by
        calc
          ‖(fderiv ℝ η x) (EuclideanSpace.single i 1) * u x‖
              = ‖(fderiv ℝ η x) (EuclideanSpace.single i 1)‖ * ‖u x‖ := norm_mul _ _
          _ ≤ ‖fderiv ℝ η x‖ * ‖u x‖ := by
                gcongr
                exact ContinuousLinearMap.le_opNorm _ _ |>.trans (by
                  rw [show ‖(EuclideanSpace.single i (1 : ℝ))‖ = 1 by simp, mul_one])
          _ ≤ C * ‖u x‖ := by
                gcongr
                exact elS x hx
  have aemY : LocallyIntegrable
      (fun x => η x * afg p i u Ω x +
        (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) (volume.restrict Ω) :=
    (aemW.add aemX).locallyIntegrable hp
  exact Poincare.Analysis.Sobolev.Weak.aaK.ae_eq hΩ hLHS hRHS aemV aemY
theorem ac4.nCD
    (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} (hΩ : IsOpen Ω)
    {η : E → ℝ}
    (hη : Qf ℝ (⊤ : ℕ∞) η)
    {C : ℝ}
    (cFH : ∀ j ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j η x‖ ≤ C)
    {u : E → ℝ} (hu : ac4 (d := d) k p u Ω) :
    ac4 (d := d) k p (fun x => η x * u x) Ω := by
  induction k generalizing η u with
  | zero =>
      rw [elE] at hu ⊢
      have h0 : ∀ x ∈ Ω, ‖η x‖ ≤ C := by
        intro x hx
        have h := cFH 0 (le_refl 0) x hx
        rwa [norm_iteratedFDeriv_zero] at h
      refine MemLp.of_le_mul (g := u) (c := C) hu ?_ ?_
      · exact hη.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable
      · refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
        exact Filter.Eventually.of_forall fun x hx => by
          calc
            ‖η x * u x‖ = ‖η x‖ * ‖u x‖ := norm_mul _ _
            _ ≤ C * ‖u x‖ := by
                  gcongr
                  exact h0 x hx
  | succ k ih =>
      rw [dwp] at hu ⊢
      have h0 : ∀ x ∈ Ω, ‖η x‖ ≤ C := by
        intro x hx
        have h := cFH 0 (Nat.zero_le _) x hx
        rwa [norm_iteratedFDeriv_zero] at h
      have h1 : ∀ x ∈ Ω, ‖fderiv ℝ η x‖ ≤ C := by
        intro x hx
        have h := cFH 1 (Nat.succ_le_succ (Nat.zero_le _)) x hx
        rwa [norm_iteratedFDeriv_one] at h
      refine ⟨awB.sdt (d := d) hp hΩ hη h0 h1 hu.1, ?_⟩
      intro i
      have hae : afg p i (fun x => η x * u x) Ω
          =ᵐ[volume.restrict Ω]
          (fun x => η x * afg p i u Ω x +
            (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) :=
        aemS (d := d) hp hΩ hη h0 h1 hu.1 i
      have aemZ : ac4 (d := d) k p
          (fun x => η x * afg p i u Ω x +
            (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) Ω := by
        have hT1 : ac4 (d := d) k p
            (fun x => η x * afg p i u Ω x) Ω := by
          have aq1 : ∀ j ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j η x‖ ≤ C :=
            fun j hj x hx => cFH j (hj.trans (Nat.le_succ _)) x hx
          exact ih (η := η) hη aq1 (hu.2 i)
        have hT2 : ac4 (d := d) k p
            (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) Ω := by
          have nEt : Qf ℝ (⊤ : ℕ∞)
              (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1)) :=
            nEv (d := d) hη i
          have jbf : ∀ j ≤ k, ∀ x ∈ Ω,
              ‖iteratedFDeriv ℝ j
                (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1)) x‖ ≤ C := by
            intro j hj x hx
            calc
              ‖iteratedFDeriv ℝ j
                  (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1)) x‖
                  ≤ ‖iteratedFDeriv ℝ (j + 1) η x‖ :=
                    nEu (d := d) hη i j x
              _ ≤ C := cFH (j + 1) (Nat.succ_le_succ hj) x hx
          have aem0 : ac4 (d := d) (k + 1) p u Ω := by
            rw [dwp]; exact hu
          have aem1 : ac4 (d := d) k p u Ω := aem0.le_succ
          exact ih (η := fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1))
            nEt jbf aem1
        exact ac4.add (d := d) hp hΩ hT1 hT2
      exact (bu0 (d := d) hp hΩ hae).mpr aemZ
end Euclidean
end Sobolev
end Analysis
end Poincare
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Poincare.Analysis.Sobolev.Euclidean
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem i90
    {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : E → ℝ} {g : Fin d → E → ℝ} {k : ℕ}
    (hu : MemLp u p (volume.restrict Ω))
    (hg : ∀ i, ac4 k p (g i) Ω)
    (aaj : ∀ i, Weak.aaK i (g i) u Ω) :
    ac4 (k + 1) p u Ω := by
  have hu1 : Weak.awB p u Ω :=
    ⟨hu, fun i => ⟨g i, (hg i).memLp, aaj i⟩⟩
  refine ⟨hu1, fun i => ?_⟩
  have hae : afg p i u Ω =ᵐ[volume.restrict Ω] g i :=
    Weak.aaK.ae_eq hΩ
      (aMo hu1 i) (aaj i)
      ((aXW hu1 i).locallyIntegrable hp)
      ((hg i).memLp.locallyIntegrable hp)
  exact (bu0 hp hΩ hae).mpr (hg i)
end Poincare.Analysis.Sobolev.Euclidean
end
end
section
set_option autoImplicit true
noncomputable section
open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal
namespace Poincare.ODE.aOT
variable {E : Type*} [Qe E] [Qm ℝ E] [Qq E]
namespace bZm
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
omit [Qq E] in
lemma oSm
    (hΦ : bZm f t₀ x₀ r tmin tmax Φ)
    {x₁ : E} {r' : ℝ≥0}
    (hsub : closedBall x₁ (r' : ℝ) ⊆ closedBall x₀ (r : ℝ)) :
    bZm f t₀ x₁ r' tmin tmax Φ where
  kDr := hΦ.kDr
  nGq := hΦ.nGq
  eGY := fun x hx => hΦ.eGY x (hsub hx)
  hasDerivWithinAt := fun x hx t ht => hΦ.hasDerivWithinAt x (hsub hx) t ht
  continuousOn := hΦ.continuousOn.mono (fun p hp => ⟨hsub hp.1, hp.2⟩)
  kDs := by
    obtain ⟨L, hL⟩ := hΦ.kDs
    exact ⟨L, fun t ht => (hL t ht).mono hsub⟩
omit [Qq E] in
lemma nHJ
    (hΦ : bZm f t₀ x₀ r tmin tmax Φ)
    {x₁ : E} {r' : ℝ≥0}
    (hd : dist x₁ x₀ + (r' : ℝ) ≤ (r : ℝ)) :
    bZm f t₀ x₁ r' tmin tmax Φ := by
  apply hΦ.oSm
  intro y hy
  rw [mem_closedBall] at hy ⊢
  have := dist_triangle y x₁ x₀
  linarith
end bZm
section aeF3
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
theorem jcj
    (hΦ : bZm f t₀ x₀ r tmin tmax Φ)
    (bl0 : Qg ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    {ρ r' : ℝ≥0} (hr' : 0 < r')
    (djc : (ρ : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (aEJ : ∀ x ∈ closedBall x₀ (ρ : ℝ), ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M)
    {x : E} (hx : x ∈ closedBall x₀ (ρ : ℝ))
    {t : ℝ} (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) :
    HasFDerivAt Φ
      (((cFM (f := f) (α := fun s => Φ ⟨x, s⟩) (t₀ := t₀)
            hT hM hMT
            (((((hΦ.nHJ
                (x₁ := x) (r' := r') (by
                  rw [mem_closedBall] at hx
                  linarith))).fBl bl0 x
              (Metric.mem_closedBall_self (by exact_mod_cast (le_of_lt hr'))))).mono hsub)
            (fun τ hτ => aEJ x hx τ hτ) (Ioo_subset_Icc_self ht))).coprod
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (f t (Φ ⟨x, t⟩))))
      (x, t) := by
  have hΦ' := hΦ.nHJ (x₁ := x) (r' := r') (by
    rw [mem_closedBall] at hx
    have hx_le : dist x x₀ ≤ (ρ : ℝ) := hx
    linarith)
  exact aeF4 hΦ' bl0 hT hM hMT hsub
    (fun τ hτ => aEJ x hx τ hτ) hr' ht
end aeF3
section aeF5
variable {f : ℝ → E → E} {t₀ : ℝ}
omit [Qq E] in
theorem aeF6
    {α₁ α₂ : ℝ → E} {T M ε : ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (fBs : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α₂ τ)‖ ≤ M)
    (dja : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α₁ τ)‖ ≤ M)
    (dLB : ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (α₁ τ) - fderiv ℝ (f τ) (α₂ τ)‖ ≤ ε)
    {δ : E} {y₁ y₂ : ℝ → E}
    (h₁ : bZn f α₁ δ t₀ y₁ (Icc (t₀ - T) (t₀ + T)))
    (h₂ : bZn f α₂ δ t₀ y₂ (Icc (t₀ - T) (t₀ + T))) :
    ∀ t ∈ Icc (t₀ - T) (t₀ + T),
      ‖y₁ t - y₂ t‖ ≤ ε * ‖δ‖ * exp (M * T) * T * exp (M * T) := by
  intro t ht
  set A₁ : ℝ → E →L[ℝ] E := fun τ => fderiv ℝ (f τ) (α₁ τ)
  set A₂ : ℝ → E →L[ℝ] E := fun τ => fderiv ℝ (f τ) (α₂ τ)
  have aeF7 : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖y₁ τ‖ ≤ ‖δ‖ * exp (M * T) :=
    bZn.nHK (le_of_lt hT) hM h₁ dja
  set w : ℝ → E := fun τ => y₁ τ - y₂ τ
  have shZ : ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖A₁ τ (y₁ τ) - A₂ τ (y₂ τ)‖ ≤ M * ‖w τ‖ + ε * (‖δ‖ * exp (M * T)) := by
    intro τ hτ
    have hsplit : A₁ τ (y₁ τ) - A₂ τ (y₂ τ)
        = A₂ τ (y₁ τ - y₂ τ) + (A₁ τ - A₂ τ) (y₁ τ) := by
      rw [sub_apply, ContinuousLinearMap.map_sub]
      abel
    rw [hsplit]
    have afJ0 := norm_add_le (A₂ τ (y₁ τ - y₂ τ)) ((A₁ τ - A₂ τ) (y₁ τ))
    have h_A₂ : ‖A₂ τ (y₁ τ - y₂ τ)‖ ≤ M * ‖w τ‖ := by
      calc ‖A₂ τ (y₁ τ - y₂ τ)‖ ≤ ‖A₂ τ‖ * ‖y₁ τ - y₂ τ‖ := (A₂ τ).le_opNorm _
        _ ≤ M * ‖y₁ τ - y₂ τ‖ := by have := fBs τ hτ; gcongr
        _ = M * ‖w τ‖ := rfl
    have h_diff : ‖(A₁ τ - A₂ τ) (y₁ τ)‖ ≤ ε * (‖δ‖ * exp (M * T)) := by
      calc ‖(A₁ τ - A₂ τ) (y₁ τ)‖ ≤ ‖A₁ τ - A₂ τ‖ * ‖y₁ τ‖ := (A₁ τ - A₂ τ).le_opNorm _
        _ ≤ ε * (‖δ‖ * exp (M * T)) := by
            have h1 := dLB τ hτ
            have h2 := aeF7 τ hτ
            exact mul_le_mul h1 h2 (norm_nonneg _) hε
    linarith
  have sh0 : 0 ≤ ε * (‖δ‖ * exp (M * T)) :=
    mul_nonneg hε (mul_nonneg (norm_nonneg _) (le_of_lt (exp_pos _)))
  have dO0 : ∀ {s : ℝ}, 0 ≤ s → s ≤ T → s * exp (M * s) ≤ T * exp (M * T) := by
    intro s hs₀ hsT
    have aeF8 : exp (M * s) ≤ exp (M * T) := by
      apply exp_le_exp.mpr; nlinarith
    calc s * exp (M * s) ≤ T * exp (M * s) := by
          apply mul_le_mul_of_nonneg_right hsT (le_of_lt (exp_pos _))
      _ ≤ T * exp (M * T) := by
          apply mul_le_mul_of_nonneg_left aeF8 (le_of_lt hT)
  have sh1 : ∀ {s : ℝ}, 0 ≤ s → s ≤ T →
      gronwallBound 0 M (ε * (‖δ‖ * exp (M * T))) s
        ≤ ε * ‖δ‖ * exp (M * T) * T * exp (M * T) := by
    intro s hs₀ hsT
    rcases lt_or_eq_of_le hM with hM_pos | g34
    · have hgb := nHL hM_pos sh0 hs₀
      have dEF := dO0 hs₀ hsT
      have aeF9 : 0 ≤ ε * (‖δ‖ * exp (M * T)) := sh0
      have hbd : ε * (‖δ‖ * exp (M * T)) * s * exp (M * s)
          = ε * (‖δ‖ * exp (M * T)) * (s * exp (M * s)) := by ring
      have hbd2 : ε * (‖δ‖ * exp (M * T)) * (s * exp (M * s))
          ≤ ε * (‖δ‖ * exp (M * T)) * (T * exp (M * T)) :=
        mul_le_mul_of_nonneg_left dEF aeF9
      have hfinal : ε * (‖δ‖ * exp (M * T)) * (T * exp (M * T))
          = ε * ‖δ‖ * exp (M * T) * T * exp (M * T) := by ring
      linarith
    · have hM_eq : M = 0 := g34.symm
      subst hM_eq
      have hgb : gronwallBound 0 0 (ε * (‖δ‖ * exp (0 * T))) s
          = ε * (‖δ‖ * exp (0 * T)) * s := by
        rw [gronwallBound_K0]; simp
      rw [hgb]
      have k8h : exp (0 * T) = 1 := by rw [zero_mul, exp_zero]
      rw [k8h, mul_one]
      have hgoal : ε * ‖δ‖ * exp (0 * T) * T * exp (0 * T) = ε * ‖δ‖ * T := by
        rw [k8h]; ring
      have h1 : ε * ‖δ‖ * s ≤ ε * ‖δ‖ * T :=
        mul_le_mul_of_nonneg_left hsT (mul_nonneg hε (norm_nonneg _))
      linarith
  rcases le_or_gt t₀ t with eCm | bLf
  · have djd : Icc t₀ (t₀ + T) ⊆ Icc (t₀ - T) (t₀ + T) := Icc_subset_Icc_left (by linarith)
    have aeGa : Qk w (Icc t₀ (t₀ + T)) :=
      (h₁.continuousOn.sub h₂.continuousOn).mono djd
    have hw_d : ∀ τ ∈ Ico t₀ (t₀ + T),
        Qr w (A₁ τ (y₁ τ) - A₂ τ (y₂ τ)) (Ici τ) τ := by
      intro τ hτ
      have dLD : τ ∈ Icc (t₀ - T) (t₀ + T) := djd ⟨hτ.1, le_of_lt hτ.2⟩
      have g4o : τ ∈ Ico (t₀ - T) (t₀ + T) := ⟨dLD.1, hτ.2⟩
      have hd₁ : Qr y₁ (A₁ τ (y₁ τ)) (Ici τ) τ :=
        gja (h₁.2 τ dLD) g4o
      have hd₂ : Qr y₂ (A₂ τ (y₂ τ)) (Ici τ) τ :=
        gja (h₂.2 τ dLD) g4o
      exact hd₁.sub hd₂
    have aeGc : ∀ τ ∈ Ico t₀ (t₀ + T),
        ‖A₁ τ (y₁ τ) - A₂ τ (y₂ τ)‖ ≤ M * ‖w τ‖ + ε * (‖δ‖ * exp (M * T)) :=
      fun τ hτ => shZ τ (djd ⟨hτ.1, le_of_lt hτ.2⟩)
    have nHI : ‖w t₀‖ ≤ 0 := by
      simp [w, h₁.1, h₂.1]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := w) (f' := fun τ => A₁ τ (y₁ τ) - A₂ τ (y₂ τ))
      (δ := 0) (K := M) (ε := ε * (‖δ‖ * exp (M * T)))
      aeGa hw_d nHI aeGc
    have ht_R : t ∈ Icc t₀ (t₀ + T) := ⟨eCm, ht.2⟩
    have kDM := hgr t ht_R
    have nHM : 0 ≤ t - t₀ := by linarith
    have nHN : t - t₀ ≤ T := by linarith [ht.2]
    exact le_trans kDM (sh1 nHM nHN)
  · have jck : Icc (t₀ - T) t₀ ⊆ Icc (t₀ - T) (t₀ + T) := Icc_subset_Icc_right (by linarith)
    set φ : ℝ → ℝ := fun s => 2 * t₀ - s
    set z : ℝ → E := w ∘ φ
    have hφ_cont : Qo φ := by
      change Continuous (fun s : ℝ => 2 * t₀ - s); fun_prop
    have aeGe : ∀ s ∈ Icc t₀ (t₀ + T), φ s ∈ Icc (t₀ - T) t₀ := by
      intro s hs
      refine ⟨?_, ?_⟩
      · change t₀ - T ≤ 2 * t₀ - s; linarith [hs.2]
      · change 2 * t₀ - s ≤ t₀; linarith [hs.1]
    have nHO : Qk z (Icc t₀ (t₀ + T)) := by
      apply ((h₁.continuousOn.sub h₂.continuousOn).mono jck).comp hφ_cont.continuousOn
      intro s hs; exact aeGe s hs
    have aeGf : ∀ τ ∈ Ioc (t₀ - T) t₀,
        Qr w (A₁ τ (y₁ τ) - A₂ τ (y₂ τ)) (Iic τ) τ := by
      intro τ hτ
      have dLD : τ ∈ Icc (t₀ - T) (t₀ + T) := jck ⟨le_of_lt hτ.1, hτ.2⟩
      have kDN : τ ∈ Ioc (t₀ - T) (t₀ + T) := ⟨hτ.1, by linarith [hτ.2]⟩
      have hd₁ : Qr y₁ (A₁ τ (y₁ τ)) (Iic τ) τ :=
        jcl (h₁.2 τ dLD) kDN
      have hd₂ : Qr y₂ (A₂ τ (y₂ τ)) (Iic τ) τ :=
        jcl (h₂.2 τ dLD) kDN
      exact hd₁.sub hd₂
    have nHP : ∀ τ ∈ Ico t₀ (t₀ + T),
        Qr z (-(A₁ (φ τ) (y₁ (φ τ)) - A₂ (φ τ) (y₂ (φ τ)))) (Ici τ) τ := by
      intro τ hτ
      have bmt : φ τ ∈ Ioc (t₀ - T) t₀ := by
        refine ⟨?_, ?_⟩
        · change t₀ - T < 2 * t₀ - τ; linarith [hτ.2]
        · change 2 * t₀ - τ ≤ t₀; linarith [hτ.1]
      have aeGg := aeGf (φ τ) bmt
      have hφ_d : Qr φ (-1 : ℝ) (Ici τ) τ := by
        have h1 : Qu φ (-1 : ℝ) τ := by
          have h2 : Qu (fun s : ℝ => 2 * t₀ - s) (-1 : ℝ) τ := by
            exact (((hasDerivAt_const τ (2 * t₀)).sub (hasDerivAt_id τ)).congr_deriv
              (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
          exact h2
        exact h1.hasDerivWithinAt
      have hmaps : MapsTo φ (Ici τ) (Iic (φ τ)) := by
        intro s hs
        have hs_le : τ ≤ s := hs
        change 2 * t₀ - s ≤ 2 * t₀ - τ
        linarith
      have hcomp := HasDerivWithinAt.scomp (g₁ := w) (h := φ) τ aeGg hφ_d hmaps
      convert hcomp using 1
      module
    have aeGi : ∀ τ ∈ Ico t₀ (t₀ + T),
        ‖-(A₁ (φ τ) (y₁ (φ τ)) - A₂ (φ τ) (y₂ (φ τ)))‖
          ≤ M * ‖z τ‖ + ε * (‖δ‖ * exp (M * T)) := by
      intro τ hτ
      have bmt : φ τ ∈ Icc (t₀ - T) (t₀ + T) := by
        refine ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      rw [norm_neg]
      have h := shZ (φ τ) bmt
      change ‖A₁ (φ τ) (y₁ (φ τ)) - A₂ (φ τ) (y₂ (φ τ))‖ ≤ M * ‖z τ‖ + ε * (‖δ‖ * exp (M * T))
      have aeGj : w (φ τ) = z τ := rfl
      rw [aeGj] at h
      exact h
    have aeGk : ‖z t₀‖ ≤ 0 := by
      change ‖w (2 * t₀ - t₀)‖ ≤ 0
      have h0 : 2 * t₀ - t₀ = t₀ := by ring
      simp [w, h0, h₁.1, h₂.1]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := z) (f' := fun τ => -(A₁ (φ τ) (y₁ (φ τ)) - A₂ (φ τ) (y₂ (φ τ))))
      (δ := 0) (K := M) (ε := ε * (‖δ‖ * exp (M * T)))
      nHO nHP aeGk aeGi
    set τ' := 2 * t₀ - t
    have nHQ : τ' ∈ Icc t₀ (t₀ + T) := ⟨by linarith [bLf.le], by linarith [ht.1]⟩
    have g4p := hgr τ' nHQ
    have aeGl : z τ' = y₁ t - y₂ t := by
      change w (2 * t₀ - τ') = y₁ t - y₂ t
      have h0 : 2 * t₀ - τ' = t := by change 2 * t₀ - (2 * t₀ - t) = t; ring
      rw [h0]
    rw [aeGl] at g4p
    have nHM : 0 ≤ τ' - t₀ := by linarith [bLf.le]
    have nHN : τ' - t₀ ≤ T := by change 2 * t₀ - t - t₀ ≤ T; linarith [ht.1]
    exact le_trans g4p (sh1 nHM nHN)
end aeF5
section aeGm
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
lemma aeGn
    {α₁ α₂ : ℝ → E} {T M ε : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1) (hε : 0 ≤ ε)
    (jcm : Qk (fun τ => fderiv ℝ (f τ) (α₁ τ)) (Icc (t₀ - T) (t₀ + T)))
    (jcn : Qk (fun τ => fderiv ℝ (f τ) (α₂ τ)) (Icc (t₀ - T) (t₀ + T)))
    (dja : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α₁ τ)‖ ≤ M)
    (fBs : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α₂ τ)‖ ≤ M)
    (dLB : ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (α₁ τ) - fderiv ℝ (f τ) (α₂ τ)‖ ≤ ε)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    ‖cFM (f := f) (α := α₁) (t₀ := t₀) hT hM hMT jcm dja ht
      - cFM (f := f) (α := α₂) (t₀ := t₀) hT hM hMT jcn fBs ht‖
      ≤ ε * exp (M * T) * T * exp (M * T) := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (mul_nonneg hε (le_of_lt (exp_pos _))) (le_of_lt hT))
      (le_of_lt (exp_pos _)))
  intro δ
  set L₁ := cFM (f := f) (α := α₁) (t₀ := t₀) hT hM hMT jcm dja ht
  set L₂ := cFM (f := f) (α := α₂) (t₀ := t₀) hT hM hMT jcn fBs ht
  set y₁ : ℝ → E := cNI (f := f) (α := α₁) hT hM hMT jcm dja δ
  set y₂ : ℝ → E := cNI (f := f) (α := α₂) hT hM hMT jcn fBs δ
  have nHR : L₁ δ = y₁ t :=
    jco hT hM hMT jcm dja ht δ
  have nHS : L₂ δ = y₂ t :=
    jco hT hM hMT jcn fBs ht δ
  have h_sub : (L₁ - L₂) δ = y₁ t - y₂ t := by
    rw [sub_apply, nHR, nHS]
  rw [h_sub]
  have h₁ := e7P hT hM hMT jcm dja δ
  have h₂ := e7P hT hM hMT jcn fBs δ
  have acM := aeF6 hT hM hε
    fBs dja dLB h₁ h₂ t ht
  have hgoal :
      ε * ‖δ‖ * exp (M * T) * T * exp (M * T)
        = ε * exp (M * T) * T * exp (M * T) * ‖δ‖ := by ring
  linarith [acM, hgoal]
lemma aeGo
    {α : ℝ → E} {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (arH : Qk (fun τ => fderiv ℝ (f τ) (α τ)) (Icc (t₀ - T) (t₀ + T)))
    (aEJ : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α τ)‖ ≤ M)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (t₀ - T) (t₀ + T)) (ht₂ : t₂ ∈ Icc (t₀ - T) (t₀ + T)) :
    ‖cFM (f := f) (α := α) (t₀ := t₀) hT hM hMT arH aEJ ht₁
      - cFM (f := f) (α := α) (t₀ := t₀) hT hM hMT arH aEJ ht₂‖
      ≤ M * exp (M * T) * |t₁ - t₂| := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hM (le_of_lt (exp_pos _))) (abs_nonneg _))
  intro δ
  set L₁ := cFM (f := f) (α := α) (t₀ := t₀) hT hM hMT arH aEJ ht₁
  set L₂ := cFM (f := f) (α := α) (t₀ := t₀) hT hM hMT arH aEJ ht₂
  set y : ℝ → E := cNI (f := f) (α := α) hT hM hMT arH aEJ δ
  have nHR : L₁ δ = y t₁ :=
    jco hT hM hMT arH aEJ ht₁ δ
  have nHS : L₂ δ = y t₂ :=
    jco hT hM hMT arH aEJ ht₂ δ
  have h_sub : (L₁ - L₂) δ = y t₁ - y t₂ := by
    rw [sub_apply, nHR, nHS]
  rw [h_sub]
  have aeGp := e7P hT hM hMT arH aEJ δ
  have aeGq := fun τ (hτ : τ ∈ Icc (t₀ - T) (t₀ + T)) =>
    nHT hT hM hMT arH aEJ δ hτ
  have aeGr : ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖(fderiv ℝ (f τ) (α τ)) (y τ)‖ ≤ M * exp (M * T) * ‖δ‖ := by
    intro τ hτ
    calc ‖(fderiv ℝ (f τ) (α τ)) (y τ)‖
        ≤ ‖fderiv ℝ (f τ) (α τ)‖ * ‖y τ‖ := (fderiv ℝ (f τ) (α τ)).le_opNorm _
      _ ≤ M * (exp (M * T) * ‖δ‖) := by
          apply mul_le_mul (aEJ τ hτ) (aeGq τ hτ) (norm_nonneg _) hM
      _ = M * exp (M * T) * ‖δ‖ := by ring
  set tlo : ℝ := min t₁ t₂
  set thi : ℝ := max t₁ t₂
  have aeGs : tlo ≤ thi := min_le_max
  have aeGt : tlo ∈ Icc (t₀ - T) (t₀ + T) :=
    ⟨le_min ht₁.1 ht₂.1, (min_le_left _ _).trans ht₁.2⟩
  have aeGu : thi ∈ Icc (t₀ - T) (t₀ + T) :=
    ⟨ht₁.1.trans (le_max_left _ _), max_le ht₁.2 ht₂.2⟩
  have gjs : Icc tlo thi ⊆ Icc (t₀ - T) (t₀ + T) := fun τ hτ =>
    ⟨aeGt.1.trans hτ.1, hτ.2.trans aeGu.2⟩
  have aeGv : ∀ τ ∈ Icc tlo thi,
      Qr y ((fderiv ℝ (f τ) (α τ)) (y τ)) (Icc tlo thi) τ := fun τ hτ =>
    (aeGp.2 τ (gjs hτ)).mono gjs
  have aeGw : ∀ τ ∈ Ico tlo thi,
      ‖(fderiv ℝ (f τ) (α τ)) (y τ)‖ ≤ M * exp (M * T) * ‖δ‖ := fun τ hτ =>
    aeGr τ (gjs ⟨hτ.1, le_of_lt hτ.2⟩)
  have sh2 := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := y) (f' := fun τ => (fderiv ℝ (f τ) (α τ)) (y τ))
    (C := M * exp (M * T) * ‖δ‖) (a := tlo) (b := thi)
    aeGv aeGw thi (right_mem_Icc.mpr aeGs)
  have cXI : thi - tlo = |t₁ - t₂| := by
    rcases le_or_gt t₁ t₂ with h | h
    · have bya : tlo = t₁ := min_eq_left h
      have bPg : thi = t₂ := max_eq_right h
      rw [bya, bPg]
      rw [abs_sub_comm, abs_of_nonneg]; linarith
    · have bya : tlo = t₂ := min_eq_right (le_of_lt h)
      have bPg : thi = t₁ := max_eq_left (le_of_lt h)
      rw [bya, bPg, abs_of_nonneg]; linarith
  have aeGx : ‖y t₁ - y t₂‖ ≤ ‖y thi - y tlo‖ := by
    rcases le_or_gt t₁ t₂ with h | h
    · have bya : tlo = t₁ := min_eq_left h
      have bPg : thi = t₂ := max_eq_right h
      rw [bya, bPg]
      rw [show y t₁ - y t₂ = -(y t₂ - y t₁) by abel, norm_neg]
    · have bya : tlo = t₂ := min_eq_right (le_of_lt h)
      have bPg : thi = t₁ := max_eq_left (le_of_lt h)
      rw [bya, bPg]
  rw [cXI] at sh2
  have hgoal : M * exp (M * T) * ‖δ‖ * |t₁ - t₂|
      = M * exp (M * T) * |t₁ - t₂| * ‖δ‖ := by ring
  linarith [sh2, aeGx, hgoal]
end aeGm
section nF3
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
omit [Qq E] in
lemma aeGy
    (hΦ : bZm f t₀ x₀ r tmin tmax Φ)
    (bl0 : Qg ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T : ℝ}
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    {ρ : ℝ} (jcp : ρ ≤ (r : ℝ)) :
    Qk (fun p : E × ℝ => fderiv ℝ (f p.2) (Φ ⟨p.1, p.2⟩))
      (closedBall x₀ ρ ×ˢ Icc (t₀ - T) (t₀ + T)) := by
  have hpartial : Qk (fun p : ℝ × E => fderiv ℝ (f p.1) p.2)
      (Set.univ : Set (ℝ × E)) := by
    have h := kDt (f := f)
      (s := (Set.univ : Set ℝ)) (u := (Set.univ : Set E))
      (by rwa [Set.univ_prod_univ]) isOpen_univ isOpen_univ
    rwa [Set.univ_prod_univ] at h
  set K : Set (E × ℝ) := closedBall x₀ ρ ×ˢ Icc (t₀ - T) (t₀ + T)
  have dLv : K ⊆ closedBall x₀ r ×ˢ Icc tmin tmax := by
    intro p hp
    refine ⟨closedBall_subset_closedBall jcp hp.1, hsub hp.2⟩
  have jbU : Qk Φ K := hΦ.continuousOn.mono dLv
  have hmap : Qk (fun p : E × ℝ => ((p.2, Φ ⟨p.1, p.2⟩) : ℝ × E)) K := by
    apply ContinuousOn.prodMk
    · exact continuousOn_snd
    · exact jbU
  have hmt : MapsTo (fun p : E × ℝ => ((p.2, Φ ⟨p.1, p.2⟩) : ℝ × E)) K
      (Set.univ : Set (ℝ × E)) := fun _ _ => mem_univ _
  exact hpartial.comp hmap hmt
end nF3
section aeGz
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
omit [Qq E] in
lemma aeGA
    (hΦ : bZm f t₀ x₀ r tmin tmax Φ)
    (bl0 : Qg ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T : ℝ}
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    {ρ : ℝ} (jcp : ρ ≤ (r : ℝ)) :
    Qk (fun q : E × ℝ => f q.2 (Φ ⟨q.1, q.2⟩))
      (closedBall x₀ ρ ×ˢ Icc (t₀ - T) (t₀ + T)) := by
  set K : Set (E × ℝ) := closedBall x₀ ρ ×ˢ Icc (t₀ - T) (t₀ + T)
  have dLv : K ⊆ closedBall x₀ r ×ˢ Icc tmin tmax := fun p hp =>
    ⟨closedBall_subset_closedBall jcp hp.1, hsub hp.2⟩
  have jbU : Qk Φ K := hΦ.continuousOn.mono dLv
  have hmap : Qk (fun q : E × ℝ => ((q.2, Φ ⟨q.1, q.2⟩) : ℝ × E)) K :=
    ContinuousOn.prodMk continuousOn_snd jbU
  have hf_cont : Qo (uncurry f) :=
    continuousOn_univ.mp bl0.continuousOn
  have hmt : MapsTo (fun q : E × ℝ => ((q.2, Φ ⟨q.1, q.2⟩) : ℝ × E)) K
      (Set.univ : Set (ℝ × E)) := fun _ _ => mem_univ _
  exact hf_cont.continuousOn.comp hmap hmt
omit [Qq E] in
lemma aeGB
    (hΦ : bZm f t₀ x₀ r tmin tmax Φ)
    (bl0 : Qg ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T T' : ℝ} (afJ3 : T' < T)
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    {ρ ρ' : ℝ} (jcp : ρ ≤ (r : ℝ)) (afJ4 : ρ' < ρ)
    {x : E} (hx : dist x x₀ < ρ')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ xq : E, dist xq x < δ →
      ∀ τ ∈ Icc (t₀ - T') (t₀ + T'),
        ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩) - fderiv ℝ (f τ) (Φ ⟨xq, τ⟩)‖ < ε := by
  set Kc : Set (E × ℝ) := closedBall x₀ ρ ×ˢ Icc (t₀ - T) (t₀ + T) with afJ5
  set F : E × ℝ → (E →L[ℝ] E) := fun q => fderiv ℝ (f q.2) (Φ ⟨q.1, q.2⟩)
  have aeGC : Qk F Kc :=
    aeGy hΦ bl0 hsub jcp
  set L : Set (E × ℝ) := {x} ×ˢ Icc (t₀ - T') (t₀ + T')
  have aeGD : Qh L :=
    (isCompact_singleton (x := x)).prod isCompact_Icc
  set Uo : Set (E × ℝ) := ball x₀ ρ ×ˢ Ioo (t₀ - T) (t₀ + T)
  have aeGE : IsOpen Uo := isOpen_ball.prod isOpen_Ioo
  have sh3 : Uo ⊆ Kc := fun p hp =>
    ⟨(mem_ball.mp hp.1).le |> mem_closedBall.mpr, Ioo_subset_Icc_self hp.2⟩
  have aeGF : L ⊆ Uo := by
    intro p hp
    rcases hp with ⟨e7Q, fBt⟩
    rw [mem_singleton_iff] at e7Q
    refine ⟨?_, ?_⟩
    · rw [e7Q, mem_ball]
      exact lt_of_lt_of_le hx (by linarith)
    · exact ⟨lt_of_lt_of_le (by linarith) fBt.1,
        lt_of_le_of_lt fBt.2 (by linarith)⟩
  have aeGG : ∀ p ∈ L, ContinuousAt F p := by
    intro p hp
    have sh4 : p ∈ Uo := aeGF hp
    have aeGH : p ∈ Kc := sh3 sh4
    have aeGI : Uo ∈ nhds p := IsOpen.mem_nhds aeGE sh4
    have aeGJ : Kc ∈ nhds p := Filter.mem_of_superset aeGI sh3
    exact (aeGC p aeGH).continuousAt aeGJ
  have nHU : { y : (E →L[ℝ] E) × (E →L[ℝ] E) | dist y.1 y.2 < ε / 2 } ∈
      uniformity (E →L[ℝ] E) := Metric.dist_mem_uniformity (by positivity)
  have aeGK := aeGD.uniformContinuousAt_of_continuousAt F aeGG nHU
  rcases Metric.mem_uniformity_dist.mp aeGK with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun xq hxq τ hτ => ?_⟩
  set p₁ : E × ℝ := (x, τ)
  set p₂ : E × ℝ := (xq, τ)
  have aeGL : p₁ ∈ L := ⟨mem_singleton x, hτ⟩
  have h_dist : dist p₁ p₂ < δ := by
    rw [Prod.dist_eq]
    have h1 : dist τ τ = 0 := dist_self _
    rw [h1]
    have h2 : max (dist x xq) 0 = dist x xq := by
      apply max_eq_left dist_nonneg
    rw [h2, dist_comm]
    exact hxq
  have sh5 : (F p₁, F p₂) ∈ { y : (E →L[ℝ] E) × (E →L[ℝ] E) | dist y.1 y.2 < ε / 2 } :=
    hδ h_dist aeGL
  change dist (F p₁) (F p₂) < ε / 2 at sh5
  rw [dist_eq_norm] at sh5
  change ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩) - fderiv ℝ (f τ) (Φ ⟨xq, τ⟩)‖ < ε
  linarith
private lemma aeGM {F G H : Type*}
    [Qe F] [Qm ℝ F]
    [Qe G] [Qm ℝ G]
    [Qe H] [Qm ℝ H]
    (L₁ : F →L[ℝ] H) (L₂ : G →L[ℝ] H) :
    ‖L₁.coprod L₂‖ ≤ ‖L₁‖ + ‖L₂‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro p
  rw [ContinuousLinearMap.coprod_apply]
  calc ‖L₁ p.1 + L₂ p.2‖ ≤ ‖L₁ p.1‖ + ‖L₂ p.2‖ := norm_add_le _ _
    _ ≤ ‖L₁‖ * ‖p.1‖ + ‖L₂‖ * ‖p.2‖ := by
        gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖L₁‖ * ‖p‖ + ‖L₂‖ * ‖p‖ := by
        have h1 : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
        have h2 : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
        gcongr
    _ = (‖L₁‖ + ‖L₂‖) * ‖p‖ := by ring
theorem aeGN
    (hΦ : bZm f t₀ x₀ r tmin tmax Φ)
    (bl0 : Qg ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {bsh aH6 T M : ℝ} (hT : 0 < T) (d14 : T < aH6) (el9 : aH6 < bsh)
    (hM : 0 ≤ M) (cqy : M * aH6 < 1)
    (hsub : Icc (t₀ - bsh) (t₀ + bsh) ⊆ Icc tmin tmax)
    {cxN bEr ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (c6N : (ρ : ℝ) < (bEr : ℝ)) (djb : (bEr : ℝ) < (cxN : ℝ))
    (djc : (bEr : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (d15 : (cxN : ℝ) ≤ (r : ℝ))
    (aEJ : ∀ x ∈ closedBall x₀ (cxN : ℝ), ∀ τ ∈ Icc (t₀ - bsh) (t₀ + bsh),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M) :
    Qk (fderiv ℝ Φ)
      ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  have cNJ : 0 < aH6 := lt_trans hT d14
  have afJ6 : 0 < bsh := lt_trans cNJ el9
  have aeGO : 0 < (bEr : ℝ) := lt_of_le_of_lt (ρ.coe_nonneg) c6N
  have afJ7 : 0 < (cxN : ℝ) := lt_trans aeGO djb
  have nHV : (bEr : ℝ) ≤ (r : ℝ) := le_trans (le_of_lt djb) d15
  have fBu : Icc (t₀ - aH6) (t₀ + aH6) ⊆ Icc (t₀ - bsh) (t₀ + bsh) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have ema : Icc (t₀ - aH6) (t₀ + aH6) ⊆ Icc tmin tmax := fBu.trans hsub
  have dwB : ∀ x ∈ closedBall x₀ (bEr : ℝ), ∀ τ ∈ Icc (t₀ - aH6) (t₀ + aH6),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M := fun x hx τ hτ =>
    aEJ x (closedBall_subset_closedBall (le_of_lt djb) hx) τ (fBu hτ)
  set ETT : ℝ := exp (M * aH6) * aH6 * exp (M * aH6) with afJ8
  have afJ9 : 0 ≤ ETT :=
    mul_nonneg (mul_nonneg (le_of_lt (exp_pos _)) (le_of_lt cNJ)) (le_of_lt (exp_pos _))
  set ETM : ℝ := M * exp (M * aH6) with afKa
  have aeGP : 0 ≤ ETM := mul_nonneg hM (le_of_lt (exp_pos _))
  have aeGQ := aeGA hΦ bl0 ema nHV
  intro p hp
  rcases hp with ⟨e7Q, fBt⟩
  rw [mem_ball] at e7Q
  obtain ⟨x, t⟩ := p
  have aeGR : x ∈ closedBall x₀ (ρ : ℝ) := mem_closedBall.mpr (le_of_lt e7Q)
  have dLF : x ∈ closedBall x₀ (bEr : ℝ) :=
    closedBall_subset_closedBall (le_of_lt c6N) aeGR
  have fBv : t ∈ Ioo (t₀ - aH6) (t₀ + aH6) :=
    ⟨by linarith [fBt.1], by linarith [fBt.2]⟩
  have gjt : Qk (fun τ => fderiv ℝ (f τ) (Φ ⟨x, τ⟩))
      (Icc (t₀ - aH6) (t₀ + aH6)) :=
    (hΦ.fBl bl0 x
      (closedBall_subset_closedBall nHV dLF)).mono ema
  set dwC : E →L[ℝ] E :=
    cFM (f := f) (α := fun s => Φ ⟨x, s⟩) (t₀ := t₀)
      cNJ hM cqy gjt (dwB x dLF) (Ioo_subset_Icc_self fBv)
  set fBw : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (f t (Φ ⟨x, t⟩))
  have aeGS :=
    jcj hΦ bl0 cNJ hM cqy ema hr' djc dwB
      dLF fBv
  have aeGT : fderiv ℝ Φ (x, t) = dwC.coprod fBw := aeGS.fderiv
  rw [Metric.continuousWithinAt_iff]
  intro c hc
  set d17 : ℝ := c / (4 * (ETT + 1)) with aeGU
  have nHW : 0 < d17 := by positivity
  set e7R : ℝ := c / (4 * (ETM + 1)) with aeGV
  have sh6 : 0 < e7R := by positivity
  rcases aeGB hΦ bl0 el9 hsub
    d15 djb
    (show dist x x₀ < (bEr : ℝ) from lt_trans e7Q c6N) nHW
    with ⟨nHX, aeGW, aeGX⟩
  have aeGY : (x, t) ∈ closedBall x₀ (bEr : ℝ) ×ˢ Icc (t₀ - aH6) (t₀ + aH6) :=
    ⟨dLF, Ioo_subset_Icc_self fBv⟩
  rcases Metric.continuousOn_iff.mp aeGQ (x, t) aeGY (c / 2) (by positivity)
    with ⟨nHY, aeGZ, aeG0⟩
  have aeG1 : 0 < ((ρ : ℝ) - dist x x₀) / 2 := by linarith
  set δ_p : ℝ := min (min nHX nHY) (min e7R (((ρ : ℝ) - dist x x₀) / 2)) with afKb
  have aeG2 : 0 < δ_p :=
    lt_min (lt_min aeGW aeGZ) (lt_min sh6 aeG1)
  refine ⟨δ_p, aeG2, ?_⟩
  intro q hq b8Q
  obtain ⟨xq, tq⟩ := q
  rcases hq with ⟨sh7, sh8⟩
  rw [mem_ball] at sh7
  have aeG3 : xq ∈ closedBall x₀ (ρ : ℝ) := mem_closedBall.mpr (le_of_lt sh7)
  have gjv : xq ∈ closedBall x₀ (bEr : ℝ) :=
    closedBall_subset_closedBall (le_of_lt c6N) aeG3
  have kDO : tq ∈ Ioo (t₀ - aH6) (t₀ + aH6) :=
    ⟨by linarith [sh8.1], by linarith [sh8.2]⟩
  have aeG4 : (xq, tq) ∈ closedBall x₀ (bEr : ℝ) ×ˢ Icc (t₀ - aH6) (t₀ + aH6) :=
    ⟨gjv, Ioo_subset_Icc_self kDO⟩
  have kDP : Qk (fun τ => fderiv ℝ (f τ) (Φ ⟨xq, τ⟩))
      (Icc (t₀ - aH6) (t₀ + aH6)) :=
    (hΦ.fBl bl0 xq
      (closedBall_subset_closedBall nHV gjv)).mono ema
  set dLG : E →L[ℝ] E :=
    cFM (f := f) (α := fun s => Φ ⟨xq, s⟩) (t₀ := t₀)
      cNJ hM cqy kDP (dwB xq gjv) (Ioo_subset_Icc_self kDO)
  set fBx : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (f tq (Φ ⟨xq, tq⟩))
  have aeG5 :=
    jcj hΦ bl0 cNJ hM cqy ema hr' djc dwB
      gjv kDO
  have aeG6 : fderiv ℝ Φ (xq, tq) = dLG.coprod fBx := aeG5.fderiv
  rw [dist_eq_norm, aeG6, aeGT]
  have aeG7 :
      dLG.coprod fBx - dwC.coprod fBw = (dLG - dwC).coprod (fBx - fBw) := by
    apply ContinuousLinearMap.ext
    rintro ⟨a, b⟩
    simp [sub_apply, ContinuousLinearMap.coprod_apply]
    abel
  rw [aeG7]
  have aeG8 :
      ‖(dLG - dwC).coprod (fBx - fBw)‖
        ≤ ‖dLG - dwC‖ + ‖fBx - fBw‖ :=
    aeGM _ _
  set e7S : E →L[ℝ] E :=
    cFM (f := f) (α := fun s => Φ ⟨xq, s⟩) (t₀ := t₀)
      cNJ hM cqy kDP (dwB xq gjv)
      (Ioo_subset_Icc_self fBv)
  have aeG9 : dist xq x < nHX := by
    have aeHa : dist ((x, t) : E × ℝ) (xq, tq) < δ_p := by rw [dist_comm]; exact b8Q
    have hd_x : dist x xq ≤ dist ((x, t) : E × ℝ) (xq, tq) := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    have afKc : δ_p ≤ nHX := le_trans (min_le_left _ _) (min_le_left _ _)
    rw [dist_comm]; linarith
  have afKd : ‖dwC - e7S‖ ≤ d17 * ETT := by
    have aeHb : ∀ τ ∈ Icc (t₀ - aH6) (t₀ + aH6),
        ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩) - fderiv ℝ (f τ) (Φ ⟨xq, τ⟩)‖ ≤ d17 :=
      fun τ hτ => le_of_lt (aeGX xq aeG9 τ hτ)
    have h := aeGn cNJ hM cqy
      (le_of_lt nHW) gjt kDP (dwB x dLF)
      (dwB xq gjv) aeHb (Ioo_subset_Icc_self fBv)
    change ‖dwC - e7S‖ ≤ d17 * (exp (M * aH6) * aH6 * exp (M * aH6))
    have : d17 * (exp (M * aH6) * aH6 * exp (M * aH6))
        = d17 * exp (M * aH6) * aH6 * exp (M * aH6) := by ring
    linarith
  have afKe : ‖e7S - dLG‖ ≤ ETM * |t - tq| := by
    exact aeGo cNJ hM cqy kDP
      (dwB xq gjv) (Ioo_subset_Icc_self fBv)
      (Ioo_subset_Icc_self kDO)
  have afKf : ‖dLG - dwC‖ ≤ d17 * ETT + ETM * |t - tq| := by
    have h1 : ‖dLG - dwC‖ ≤ ‖dwC - e7S‖ + ‖e7S - dLG‖ := by
      have heq : dLG - dwC = -(dwC - e7S) + -(e7S - dLG) := by abel
      rw [heq]
      have := norm_add_le (-(dwC - e7S)) (-(e7S - dLG))
      rw [norm_neg, norm_neg] at this
      exact this
    linarith
  have aeHc : |t - tq| < e7R := by
    have aeHa : dist ((x, t) : E × ℝ) (xq, tq) < δ_p := by rw [dist_comm]; exact b8Q
    have hd_t : dist t tq ≤ dist ((x, t) : E × ℝ) (xq, tq) := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    have aeHd : δ_p ≤ e7R := le_trans (min_le_right _ _) (min_le_left _ _)
    have h : dist t tq < e7R := by linarith
    rwa [Real.dist_eq] at h
  have aeHe : ETM * |t - tq| < c / 4 := by
    have h1 : ETM * |t - tq| ≤ ETM * e7R :=
      mul_le_mul_of_nonneg_left (le_of_lt aeHc) aeGP
    have afKh : 0 < ETM + 1 := by linarith
    have afKi : ETM * e7R ≤ (ETM + 1) * e7R :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt sh6)
    have key : (ETM + 1) * e7R = c / 4 := by rw [aeGV]; field_simp
    linarith
  have aeHf : d17 * ETT < c / 4 := by
    have afKj : 0 < ETT + 1 := by linarith
    have afKk : d17 * ETT ≤ d17 * (ETT + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt nHW)
    have key : d17 * (ETT + 1) = c / 4 := by rw [aeGU]; field_simp
    linarith
  have afKl : ‖fBx - fBw‖ ≤ c / 2 := by
    have hdiff : fBx - fBw = (ContinuousLinearMap.id ℝ ℝ).smulRight
        (f tq (Φ ⟨xq, tq⟩) - f t (Φ ⟨x, t⟩)) := by
      apply ContinuousLinearMap.ext
      intro s
      change s • f tq (Φ ⟨xq, tq⟩) - s • f t (Φ ⟨x, t⟩)
        = (ContinuousLinearMap.id ℝ ℝ).smulRight
            (f tq (Φ ⟨xq, tq⟩) - f t (Φ ⟨x, t⟩)) s
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_sub]
    rw [hdiff]
    have lRh : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight
          (f tq (Φ ⟨xq, tq⟩) - f t (Φ ⟨x, t⟩))‖
        = ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖f tq (Φ ⟨xq, tq⟩) - f t (Φ ⟨x, t⟩)‖ :=
      ContinuousLinearMap.norm_smulRight_apply _ _
    rw [lRh]
    have aeHg : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h_le : ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖f tq (Φ ⟨xq, tq⟩) - f t (Φ ⟨x, t⟩)‖
        ≤ ‖f tq (Φ ⟨xq, tq⟩) - f t (Φ ⟨x, t⟩)‖ := by
      have h2 : ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖f tq (Φ ⟨xq, tq⟩) - f t (Φ ⟨x, t⟩)‖
          ≤ 1 * ‖f tq (Φ ⟨xq, tq⟩) - f t (Φ ⟨x, t⟩)‖ :=
        mul_le_mul_of_nonneg_right aeHg (norm_nonneg _)
      rw [one_mul] at h2; exact h2
    have aeHh : dist ((xq, tq) : E × ℝ) (x, t) < nHY := by
      have aeHd : δ_p ≤ nHY := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    have h_tp := aeG0 (xq, tq) aeG4 aeHh
    rw [dist_eq_norm] at h_tp; linarith
  have hgoal : ‖dLG - dwC‖ + ‖fBx - fBw‖ < c := by
    have hsum : d17 * ETT + ETM * |t - tq| < c / 2 := by
      have : c / 4 + c / 4 = c / 2 := by ring
      linarith [aeHf, aeHe]
    linarith
  linarith [aeG8, hgoal]
theorem sh9
    (hΦ : bZm f t₀ x₀ r tmin tmax Φ)
    (bl0 : Qg ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {bsh aH6 T M : ℝ} (hT : 0 < T) (d14 : T < aH6) (el9 : aH6 < bsh)
    (hM : 0 ≤ M) (cqy : M * aH6 < 1)
    (hsub : Icc (t₀ - bsh) (t₀ + bsh) ⊆ Icc tmin tmax)
    {cxN bEr ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (c6N : (ρ : ℝ) < (bEr : ℝ)) (djb : (bEr : ℝ) < (cxN : ℝ))
    (djc : (bEr : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (d15 : (cxN : ℝ) ≤ (r : ℝ))
    (aEJ : ∀ x ∈ closedBall x₀ (cxN : ℝ), ∀ τ ∈ Icc (t₀ - bsh) (t₀ + bsh),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M) :
    Qg ℝ 1 Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  have cNJ : 0 < aH6 := lt_trans hT d14
  have fBu : Icc (t₀ - aH6) (t₀ + aH6) ⊆ Icc (t₀ - bsh) (t₀ + bsh) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have ema : Icc (t₀ - aH6) (t₀ + aH6) ⊆ Icc tmin tmax := fBu.trans hsub
  have dwB : ∀ x ∈ closedBall x₀ (bEr : ℝ), ∀ τ ∈ Icc (t₀ - aH6) (t₀ + aH6),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M := fun x hx τ hτ =>
    aEJ x (closedBall_subset_closedBall (le_of_lt djb) hx) τ (fBu hτ)
  set U : Set (E × ℝ) := (ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)
  have blW : IsOpen U := isOpen_ball.prod isOpen_Ioo
  rw [show (1 : WithTop ℕ∞) = (0 + 1 : WithTop ℕ∞) by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen blW]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases hp with ⟨e7Q, fBt⟩
    rw [mem_ball] at e7Q
    obtain ⟨x, t⟩ := p
    have dLF : x ∈ closedBall x₀ (bEr : ℝ) :=
      mem_closedBall.mpr (le_of_lt (lt_trans e7Q c6N))
    have fBv : t ∈ Ioo (t₀ - aH6) (t₀ + aH6) :=
      ⟨by linarith [fBt.1], by linarith [fBt.2]⟩
    have h := jcj hΦ bl0 cNJ hM cqy ema hr' djc
      dwB dLF fBv
    exact h.differentiableAt.differentiableWithinAt
  · intro h; exact absurd h (by decide)
  · rw [contDiffOn_zero]
    exact aeGN hΦ bl0 hT d14 el9 hM
      cqy hsub hr' c6N djb djc d15 aEJ
end aeGz
end Poincare.ODE.aOT
end
end
section
noncomputable section
set_option maxSynthPendingDepth 3
open MeasureTheory Set
open scoped ContDiff Topology
namespace Poincare.acI.Interior
variable {V F : Type*}
  [Qe V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Qt V] [Qz V] [Nontrivial V]
  [Qe F] [Qm ℝ F] [Qq F]
omit [Qt V] [Qz V] [Nontrivial V] [Qq F] in
def c8e (f : V × ℝ → F) (p : V × ℝ) : F :=
  azY f p - Kernel.cGD (ajI (ajI f) p)
omit [Qt V] [Qz V] [Nontrivial V] [Qq F] in
theorem goG {f : V × ℝ → F} (hf : Qf ℝ ∞ f) :
    Qf ℝ ∞ (c8e f) :=
  (eKd hf).sub ((Kernel.cGD (V := V) (F := F)).contDiff.comp
    (a5i (a5i hf)))
omit [Qt V] [Qz V] [Nontrivial V] [Qq F] in
theorem goH {f : V × ℝ → F} (hf : Qd f) :
    Qd (c8e f) :=
  (i86 hf).sub
    ((bEQ (bEQ hf)).comp_left
      (g := Kernel.cGD) (map_zero _))
theorem n09 {f : V × ℝ → F}
    (hf : Qf ℝ ∞ f) (hc : Qd f)
    (hzero : ∀ x, f (x, 0) = 0) {t : ℝ} (ht : 0 < t) (x : V) :
    Kernel.bu9 t
      (a1r (c8e f) (goG hf).continuous
        (goH hc)) x = f (x, t) := by
  let u := a1r f hf.continuous hc
  let dt := a1r (azY f) (eKd hf).continuous
    (i86 hc)
  let dx := a1r (ajI f) (a5i hf).continuous
    (bEQ hc)
  let dxx := a1r (ajI (ajI f))
    (a5i (a5i hf)).continuous
    (bEQ (bEQ hc))
  let source := a1r (c8e f) (goG hf).continuous
    (goH hc)
  have hsource : (fun s => dt s - Kernel.c6w (dxx s)) = source := by
    funext s
    ext y
    rfl
  have adUR : Qo source :=
    goF (goG hf) (goH hc)
  have hint : IntervalIntegrable (fun s => Kernel.aGC (t - s) (source s) x)
      volume 0 t := by
    apply Continuous.intervalIntegrable
    apply continuous_iff_continuousAt.mpr
    intro s
    exact Kernel.hkZ
      (continuous_const.sub continuous_id).continuousAt adUR.continuousAt x
  have h := Kernel.adUS ht u dt dx dxx
    (fun s _ => r6u hf hc s)
    (fun s _ y => dkG (hf.differentiable (by simp)) y s)
    (fun s _ y => dkG
      ((a5i hf).differentiable (by simp)) y s)
    (goF hf hc) (by ext y; exact hzero y) x
    (by simpa only [congrFun hsource] using hint)
  simpa only [hsource, u, source, n08] using h
end Poincare.acI.Interior
end
end
section
open MeasureTheory Set
open scoped NNReal
namespace Poincare.acI.Interior.Kernel
variable {V F : Type*}
  [Qe V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Qt V] [Qz V] [Nontrivial V]
  [Qe F] [Qm ℝ F]
theorem adWC
    {α : ℝ≥0} (hα : α ≤ 1) {K Q t : ℝ} (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (ht : 0 < t) {f : V → F}
    (hf : ∀ y, ‖f y‖ ≤ K * ‖y‖ ^ (α : ℝ) + Q) (v w : V) :
    ‖∫ y, aYF t v w y • f y‖ ≤
      ‖v‖ * ‖w‖ * K * d1w α t * dLe (V := V) α +
        ‖v‖ * ‖w‖ * Q * t⁻¹ * bEP V := by
  have h₁ := (r6U (V := V) hα ht).const_mul (‖v‖ * ‖w‖ * K)
  have h₂ := (i9b ht v w).norm.mul_const Q
  calc
    _ ≤ ∫ y, (‖v‖ * ‖w‖ * K) * dwa α t y + ‖aYF t v w y‖ * Q := by
      apply norm_integral_le_of_norm_le (h₁.add h₂)
      apply Filter.Eventually.of_forall
      intro y
      calc
        _ = ‖aYF t v w y‖ * ‖f y‖ := norm_smul _ _
        _ ≤ ‖aYF t v w y‖ * (K * ‖y‖ ^ (α : ℝ) + Q) := by gcongr; exact hf y
        _ = K * (‖aYF t v w y‖ * ‖y‖ ^ (α : ℝ)) + ‖aYF t v w y‖ * Q := by ring
        _ ≤ K * (‖v‖ * ‖w‖ * dwa α t y) + ‖aYF t v w y‖ * Q := by
          exact add_le_add (mul_le_mul_of_nonneg_left
            (r6S α ht v w y) hK) le_rfl
        _ = _ := by simp only [Pi.add_apply]; ring
    _ = (‖v‖ * ‖w‖ * K) * (∫ y : V, dwa α t y) +
        (∫ y, ‖aYF t v w y‖) * Q := by
      rw [integral_add h₁ h₂, integral_const_mul, integral_mul_const]
    _ ≤ ‖v‖ * ‖w‖ * K * d1w α t * dLe (V := V) α +
        ‖v‖ * ‖w‖ * Q * t⁻¹ * bEP V := by
      rw [r6V α ht, r6W α ht]
      have := mul_le_mul_of_nonneg_right (r6R ht v w) hQ
      nlinarith
theorem adVe
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {K Q δ t : ℝ}
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hδ : 0 < δ) (ht : 0 < t)
    {f : ℝ → V → F}
    (hf : ∀ s ∈ Ioo (0 : ℝ) t, ∀ y, ‖f s y‖ ≤ K * ‖y‖ ^ (α : ℝ) + Q)
    (aIB : ∀ s ∈ Ioo (0 : ℝ) t, t - δ < s → ∀ y,
      ‖f s y‖ ≤ K * ‖y‖ ^ (α : ℝ)) (v w : V) :
    ‖∫ s in 0..t, ∫ y, aYF (t - s) v w y • f s y‖ ≤
      (‖v‖ * ‖w‖ * K * dLe (V := V) α) *
        ((2 / (α : ℝ)) * t ^ ((α : ℝ) / 2)) +
      (‖v‖ * ‖w‖ * Q * δ⁻¹ * bEP V) * t := by
  let A := ‖v‖ * ‖w‖ * K * dLe (V := V) α
  let D := ‖v‖ * ‖w‖ * Q * δ⁻¹ * bEP V
  have hD : 0 ≤ D := mul_nonneg (by positivity) (fbe (V := V))
  have hb : ∀ s ∈ Ioo (0 : ℝ) t,
      ‖∫ y, aYF (t - s) v w y • f s y‖ ≤ A * d1w α (t - s) + D := by
    intro s hs
    by_cases hg : t - δ < s
    · have h := adVU hα1
        (sub_pos.mpr hs.2) (aIB s hs hg) v w
      dsimp [A]
      nlinarith
    · have h := adWC hα1 hK hQ
        (sub_pos.mpr hs.2) (hf s hs) v w
      have o8 : δ ≤ t - s := by linarith
      have hle : ‖v‖ * ‖w‖ * Q * (t - s)⁻¹ * bEP V ≤ D := by
        dsimp [D]
        gcongr
        exact fbe (V := V)
      dsimp [A]
      nlinarith
  have arJ := (adWm hα0 (t := t)).const_mul A
  calc
    _ ≤ ∫ s in 0..t, A * d1w α (t - s) + D := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.le ?_
        (arJ.add intervalIntegrable_const)
      have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
        simp [ae_iff, measure_singleton]
      filter_upwards [hne] with s hst hs
      exact hb s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    _ = _ := by
      rw [intervalIntegral.integral_add arJ intervalIntegrable_const,
        intervalIntegral.integral_const_mul, adWn hα0,
        intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, A, D]
      ring
end Poincare.acI.Interior.Kernel
end
section
set_option maxSynthPendingDepth 3
open Filter Set
open scoped ContDiff Topology RealInnerProductSpace BigOperators
namespace Poincare.acI.Interior
variable {E F : Type*} [Qe E] [Qm ℝ E]
  [Qe F] [Qm ℝ F]
theorem jmF
    {f g : E × ℝ → F} {x : E} {t : ℝ} (h : f =ᶠ[𝓝 (x, t)] g) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => f (z, t)) y) x =
      fderiv ℝ (fun y => fderiv ℝ (fun z => g (z, t)) y) x := by
  have hs : (fun y => f (y, t)) =ᶠ[𝓝 x] (fun y => g (y, t)) :=
    h.comp_tendsto (continuousAt_id.prodMk continuousAt_const)
  exact (hs.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem adUu
    (a : Qa ℝ ι → Qa ℝ ι →L[ℝ] Qa ℝ ι)
    (B : ℝ) (f : Qa ℝ ι × ℝ → ℝ)
    (hf : Qg ℝ ∞ f (Metric.ball 0 2 ×ˢ Ioo 0 2))
    (cf9 : ∀ x ∈ Metric.ball 0 2, ∀ t ∈ Ioc (0 : ℝ) 1,
      Qu (fun s => f (x, s))
        (∑ i : ι, ∑ j : ι,
          inner ℝ (EuclideanSpace.basisFun ι ℝ i)
            (a x (EuclideanSpace.basisFun ι ℝ j)) *
          fderiv ℝ (fun y => fderiv ℝ (fun z => f (z, t)) y) x
            (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)) t)
    (hB : ∀ x ∈ Metric.ball 0 2, ∀ t ∈ Ioc (0 : ℝ) 1, |f (x, t)| ≤ B) :
    ∃ g : Qa ℝ ι × ℝ → ℝ, Qf ℝ ∞ g ∧ Qd g ∧
      (∀ p ∈ Metric.closedBall (0 : Qa ℝ ι) (3 / 2) ×ˢ Icc (1 / 4 : ℝ) 1,
        g =ᶠ[𝓝 p] f) ∧
      (∀ x ∈ Metric.closedBall (0 : Qa ℝ ι) (3 / 2),
        ∀ t ∈ Icc (1 / 4 : ℝ) 1,
          |g (x, t)| ≤ B ∧
          azY g (x, t) = Kernel.a0t (a8R (a x))
            (ajI (ajI g) (x, t))) ∧
      fderiv ℝ (fun y => fderiv ℝ (fun z => g (z, 1)) y) 0 =
        fderiv ℝ (fun y => fderiv ℝ (fun z => f (z, 1)) y) 0 := by
  let K := Metric.closedBall (0 : Qa ℝ ι) (3 / 2) ×ˢ Icc (1 / 4 : ℝ) 1
  have hK : Qh K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hU : IsOpen (Metric.ball (0 : Qa ℝ ι) 2 ×ˢ Ioo (0 : ℝ) 2) :=
    Metric.isOpen_ball.prod isOpen_Ioo
  have oD {x : Qa ℝ ι} (hx : x ∈ Metric.closedBall 0 (3 / 2)) :
      x ∈ Metric.ball 0 2 := by
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp hx).trans_lt (by norm_num)
  have htime {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) 1) : t ∈ Ioc (0 : ℝ) 1 := by
    constructor
    · linarith [ht.1]
    · exact ht.2
  have hKU : K ⊆ Metric.ball 0 2 ×ˢ Ioo (0 : ℝ) 2 := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨oD hx, (htime ht).1, ht.2.trans_lt (by norm_num)⟩
  obtain ⟨g, hg, hgc, hgf⟩ := cYK hK hU hKU hf
  refine ⟨g, hg, hgc, hgf, ?_, ?_⟩
  · intro x hx t ht
    have heq := hgf (x, t) ⟨hx, ht⟩
    refine ⟨?_, ?_⟩
    · rw [heq.eq_of_nhds]
      exact hB x (oD hx) t (htime ht)
    · have fMp : (fun s => g (x, s)) =ᶠ[𝓝 t] (fun s => f (x, s)) :=
        heq.comp_tendsto (continuousAt_const.prodMk continuousAt_id)
      have hd := (cf9 x (oD hx) t (htime ht)).congr_of_eventuallyEq fMp
      have hdg := c8d (hg.differentiable (by simp)) x t
      have hh := jmF heq
      rw [cY3 hg] at hh
      rw [jmC, hh]
      simpa only [smul_eq_mul] using hdg.unique hd
  · apply jmF
    apply hgf (0, 1)
    constructor
    · exact Metric.mem_closedBall_self (by norm_num)
    · norm_num
end Poincare.acI.Interior
end
section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
noncomputable section
universe u
namespace PoincareMT.aUD
variable {n : ℕ} {M : Type u} [Qc M]
  [Qj (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
def dLg (p q : M) (φ : M → ℝ) : E → ℝ :=
  (b8x p q).source.indicator
    (fun z => φ ((chartAt E p).symm z) * eFV p q z)
theorem i9z (p q : M) (φ : M → ℝ) {z : E}
    (hz : z ∈ di1 p q) :
    dLg p q φ z = φ ((chartAt E p).symm z) * eFV p q z :=
  indicator_of_mem hz _
theorem nzN (p q : M) (φ : M → ℝ) {z : E}
    (hz : z ∉ di1 p q) : dLg p q φ z = 0 :=
  indicator_of_notMem hz _
theorem nzO (p q : M) {φ : M → ℝ} (hφ : ∀ x, 0 ≤ φ x) (z : E) :
    0 ≤ dLg p q φ z := by
  by_cases hz : z ∈ di1 p q
  · rw [i9z p q φ hz]
    exact mul_nonneg (hφ _) (ad0J p q z)
  · rw [nzN p q φ hz]
theorem ad0M (p q : M) {φ : M → ℝ}
    (hsupport : tsupport φ ⊆ (chartAt E q).source) {z : E}
    (hz : z ∈ (chartAt E p).target) (hφ : 0 < φ ((chartAt E p).symm z)) :
    0 < dLg p q φ z := by
  have hxq : (chartAt E p).symm z ∈ (chartAt E q).source :=
    hsupport (subset_tsupport φ hφ.ne')
  have hzU : z ∈ di1 p q := ⟨hz, hxq⟩
  rw [i9z p q φ hzU]
  exact mul_pos hφ (ad0K p q hzU)
theorem r8G (p q : M) {φ : M → ℝ}
    (hφ : Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hsupport : tsupport φ ⊆ (chartAt E q).source) :
    Qg ℝ ∞ (dLg p q φ) (chartAt E p).target := by
  intro z hz
  let e : Qv M E := chartAt E p
  by_cases hzU : z ∈ di1 p q
  · have hpull : Qg ℝ ∞ (φ ∘ e.symm) (b8x p q).source :=
      (aw8.euL p hφ).mono inter_subset_left
    have ad7 := hpull.mul (ad0L p q)
    have heq : dLg p q φ =ᶠ[𝓝 z]
        (fun y => φ (e.symm y) * eFV p q y) := by
      filter_upwards [(b8x p q).open_source.mem_nhds hzU] with y hy
      exact i9z p q φ hy
    exact ((ad7.contDiffAt ((b8x p q).open_source.mem_nhds hzU)).congr_of_eventuallyEq
      heq).contDiffWithinAt
  · have hxq : e.symm z ∉ (chartAt E q).source := fun hxq => hzU ⟨hz, hxq⟩
    have fFd : e.symm z ∉ tsupport φ := fun hx => hxq (hsupport hx)
    have hzero : (fun y => φ (e.symm y)) =ᶠ[𝓝 z] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp fFd).comp_tendsto
        (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hz)).tendsto
    have heq : dLg p q φ =ᶠ[𝓝 z] 0 := by
      filter_upwards [hzero] with y hy
      by_cases hyU : y ∈ di1 p q
      · rw [i9z p q φ hyU]
        change φ (e.symm y) = 0 at hy
        rw [hy, zero_mul, Pi.zero_apply]
      · exact nzN p q φ hyU
    exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq heq).contDiffWithinAt
namespace a6P
variable (d : a6P (n := n) (M := M))
def bBG (p : M) (z : E) : ℝ :=
  ∑ i : d.centers, dLg p i.val (d.weight i) z
theorem ad0N (p : M) (z : E) : 0 ≤ d.bBG p z :=
  Finset.sum_nonneg (fun i _ => nzO p i.val (d.weight_nonneg i) z)
theorem i9m (p : M) {z : E} (hz : z ∈ (chartAt E p).target) :
    0 < d.bBG p z := by
  classical
  obtain ⟨i, hi⟩ := d.nzJ ((chartAt E p).symm z)
  exact (ad0M p i.val (d.cR6 i) hz hi).trans_le
    (Finset.single_le_sum
      (fun j _ => nzO p j.val (d.weight_nonneg j) z) (Finset.mem_univ i))
theorem i9l (p : M) :
    Qg ℝ ∞ (d.bBG p) (chartAt E p).target :=
  ContDiffOn.sum (fun i _ => r8G p i.val
    (d.b1L i) (d.cR6 i))
end a6P
end PoincareMT.aUD
end
end
section
namespace PoincareMT
open Set
universe u
variable {E : Type u} [Qe E] [Qm ℝ E]
  [Qq E]
noncomputable def dC0 (x₀ : E) (f : ℝ → E) (t : ℝ) : E :=
  x₀ + ∫ s in (0 : ℝ)..t, f s
@[simp] theorem afFE (x₀ : E) (f : ℝ → E) :
    dC0 x₀ f 0 = x₀ := by
  simp [dC0]
theorem ilg
    {x₀ : E} {f : ℝ → E} {T t : ℝ}
    (hf : Qk f (Icc (0 : ℝ) T))
    (ht : t ∈ Icc (0 : ℝ) T) :
    Qr (dC0 x₀ f) (f t) (Icc (0 : ℝ) T) t := by
  have hft : Qk f (Icc (0 : ℝ) t) :=
    hf.mono (Icc_subset_Icc le_rfl ht.2)
  letI : Fact (t ∈ Icc (0 : ℝ) T) := ⟨ht⟩
  have hderiv : Qr (fun u => ∫ s in (0 : ℝ)..u, f s)
      (f t) (Icc (0 : ℝ) T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (hft.intervalIntegrable_of_Icc ht.1)
      (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hf t ht)
  exact hderiv.const_add x₀
theorem v2B
    {x₀ : E} {f : ℝ → E} {T : ℝ}
    (hf : Qk f (Icc (0 : ℝ) T)) :
    Qk (dC0 x₀ f) (Icc (0 : ℝ) T) := by
  intro t ht
  exact (ilg hf ht).continuousWithinAt
end PoincareMT
end
section
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
noncomputable section
universe u v
namespace PoincareMT.aw8
variable {n : ℕ} {M : Type u} [Qc M]
  [Qj (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
  [Qt M] [Qz M]
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
def ae1 (V : akQ (n := n) (M := M)) (f : M → ℝ) (x : M) : ℝ :=
  mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x (V x)
theorem adY6
    (p : M) (V : akQ (n := n) (M := M)) {μ : Measure M}
    {A : Set ModelE} (hA : IsOpen A) (hAt : A ⊆ (chartAt ModelE p).target)
    {c : ℝ} (hc : 0 < c)
    (hdom : ENNReal.ofReal c • (volume.restrict A).map (chartAt ModelE p).symm ≤ μ)
    (f : ℕ → M → ℝ) (hf : ∀ j, Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j))
    (hfLp : ∀ j, MemLp (f j) 2 μ)
    (bRA : ∀ j, MemLp (ae1 V (f j)) 2 μ)
    (w : Lp ℝ 2 μ)
    (b5s : Tendsto (fun j => (hfLp j).toLp (f j)) atTop (𝓝 0))
    (i9s : Tendsto (fun j => (bRA j).toLp (ae1 V (f j)))
      atTop (𝓝 w)) :
    bg2.dCV (chartAt ModelE p) hA.measurableSet hAt hc hdom w = 0 := by
  let e : Qv M ModelE := chartAt ModelE p
  let L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (volume.restrict A) :=
    bg2.dCV e hA.measurableSet hAt hc hdom
  let g : ℕ → ModelE → ℝ := fun j => f j ∘ e.symm
  let a : Fin n → ModelE → ℝ := fun i z => af5 p V z i
  let v : Fin n → ModelE := (PiLp.basisFun 2 ℝ (Fin n))
  let Ag : ℕ → ModelE → ℝ := fun j z => ∑ i, a i z * fderiv ℝ (g j) z (v i)
  have hg (j : ℕ) : Qg ℝ ∞ (g j) A :=
    (euL p (hf j)).mono hAt
  have ha (i : Fin n) : Qg ℝ ∞ (a i) A :=
    (dSG p V i).mono hAt
  have hvalue (j : ℕ) : L ((hfLp j).toLp (f j)) =ᵐ[volume.restrict A] g j :=
    bg2.gBe e hA.measurableSet hAt hc hdom (hfLp j)
  have aYO (j : ℕ) : L ((bRA j).toLp (ae1 V (f j)))
      =ᵐ[volume.restrict A] Ag j := by
    apply (bg2.gBe e hA.measurableSet hAt hc hdom
      (bRA j)).trans
    filter_upwards [ae_restrict_mem hA.measurableSet] with z hz
    exact jIv p V (hf j) (hAt hz)
  have hgLp (j : ℕ) : MemLp (g j) 2 (volume.restrict A) :=
    MemLp.ae_eq (hvalue j) (Lp.memLp (L ((hfLp j).toLp (f j))))
  have kA0 (j : ℕ) : MemLp (Ag j) 2 (volume.restrict A) :=
    MemLp.ae_eq (aYO j)
      (Lp.memLp (L ((bRA j).toLp (ae1 V (f j)))))
  have adY7 (j : ℕ) : L ((hfLp j).toLp (f j)) = (hgLp j).toLp (g j) := by
    apply Lp.ext
    exact (hvalue j).trans (hgLp j).coeFn_toLp.symm
  have adY8 (j : ℕ) : L ((bRA j).toLp (ae1 V (f j))) =
      (kA0 j).toLp (Ag j) := by
    apply Lp.ext
    exact (aYO j).trans (kA0 j).coeFn_toLp.symm
  have d6i : Tendsto (fun j => (hgLp j).toLp (g j)) atTop (𝓝 0) := by
    have h := ((L.continuous.tendsto 0).comp b5s).congr'
      (Eventually.of_forall adY7)
    simpa only [map_zero] using h
  have adY9 : Tendsto (fun j => (kA0 j).toLp (Ag j)) atTop (𝓝 (L w)) :=
    ((L.continuous.tendsto w).comp i9s).congr' (Eventually.of_forall adY8)
  exact bIl.adXB hA a ha v
    g hg hgLp kA0 (L w) d6i adY9
variable {iota : Type v} [Finite iota]
theorem adZa
    (p : iota → M) (φ : iota → C(M, ℝ))
    (V : akQ (n := n) (M := M))
    (f : ℕ → M → ℝ) (hf : ∀ j, Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j))
    (hfLp : ∀ j, MemLp (f j) 2
      (Measure.sum (fun i => aUD.bEp (chartAt ModelE (p i)) (φ i))))
    (bRA : ∀ j, MemLp (ae1 V (f j)) 2
      (Measure.sum (fun i => aUD.bEp (chartAt ModelE (p i)) (φ i))))
    (w : Lp ℝ 2
      (Measure.sum (fun i => aUD.bEp (chartAt ModelE (p i)) (φ i))))
    (b5s : Tendsto (fun j => (hfLp j).toLp (f j)) atTop (𝓝 0))
    (i9s : Tendsto (fun j => (bRA j).toLp (ae1 V (f j)))
      atTop (𝓝 w)) : w = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  apply aUD.adZb
    (fun i => chartAt ModelE (p i)) φ (Lp.stronglyMeasurable w).measurable
  intro i k
  let e : Qv M ModelE := chartAt ModelE (p i)
  let A : Set ModelE := aUD.eFT e (φ i) k
  have hA : IsOpen A := aUD.nzr e (φ i) k
  have hAt : A ⊆ e.target := aUD.r7X e (φ i) k
  have hc : 0 < 1 / (k + 1 : ℝ) := div_pos zero_lt_one (Nat.cast_add_one_pos k)
  have hdom : ENNReal.ofReal (1 / (k + 1 : ℝ)) • (volume.restrict A).map e.symm ≤
      Measure.sum (fun i => aUD.bEp (chartAt ModelE (p i)) (φ i)) :=
    (aUD.r7Y e (φ i) k).trans
      (Measure.le_sum (fun i =>
        aUD.bEp (chartAt ModelE (p i)) (φ i)) i)
  have hzero := adY6 (p i) V hA hAt hc hdom
    f hf hfLp bRA w b5s i9s
  have hcoe := bg2.r7Z e hA.measurableSet hAt hc hdom w
  rw [hzero] at hcoe
  exact hcoe.symm.trans (Lp.coeFn_zero ℝ 2 (volume.restrict A))
end PoincareMT.aw8
end
end
section
set_option autoImplicit true
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ}
theorem r9C
    {v : l9 n → ℝ} (hv : Qf ℝ ∞ v)
    (hvc : Qd v) (i j : Fin n) :
    (∫ z, ait v z * akD i j v z) =
      -(∫ z, wW i (ait v) z * wW j v z) := by
  have h := kBr
    (f := wW j v) (g := ait v)
    (aVa hv j) (elr j hvc)
    (dwj hv) (kBs hvc)
    (ajA i)
  simpa [akD, wW, ait, mul_comm] using h
theorem ad3h
    {v : l9 n → ℝ} (hv : Qf ℝ ∞ v)
    (hvc : Qd v) (i j : Fin n) :
    (∫ z, ait v z * akD i j v z) +
      (∫ z, ait v z * akD j i v z) = 0 := by
  have hij := r9C hv hvc i j
  have hji := r9C hv hvc j i
  have hprod := kBr
    (f := wW i v) (g := wW j v)
    (aVa hv i) (elr i hvc)
    (aVa hv j) (elr j hvc)
    (0, 1)
  have hleft : (fun z => fderiv ℝ (wW i v) z (0, 1)) =
      (fun z => wW i (ait v) z) := by
    funext z
    change fderiv ℝ (fun y => fderiv ℝ v y (ajA i)) z (0, 1) =
      fderiv ℝ (fun y => fderiv ℝ v y (0, 1)) z (ajA i)
    exact gik v hv (0, 1) (ajA i) z
  have hright : (fun z => fderiv ℝ (wW j v) z (0, 1)) =
      (fun z => wW j (ait v) z) := by
    funext z
    change fderiv ℝ (fun y => fderiv ℝ v y (ajA j)) z (0, 1) =
      fderiv ℝ (fun y => fderiv ℝ v y (0, 1)) z (ajA j)
    exact gik v hv (0, 1) (ajA j) z
  have cOF :
      (∫ z, wW i (ait v) z * wW j v z) =
        -(∫ z, wW i v z * wW j (ait v) z) := by
    calc
      (∫ z, wW i (ait v) z * wW j v z) =
          ∫ z, fderiv ℝ (wW i v) z (0, 1) * wW j v z := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [congrFun hleft z]
      _ = -(∫ z, wW i v z * fderiv ℝ (wW j v) z (0, 1)) := hprod
      _ = -(∫ z, wW i v z * wW j (ait v) z) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [] with z
        rw [congrFun hright z]
  have afGd :
      (∫ z, wW i (ait v) z * wW j v z) =
        -(∫ z, wW j (ait v) z * wW i v z) := by
    simpa [mul_comm] using cOF
  rw [hij, hji]
  linarith
theorem ad3E
    {A : Fin n → Fin n → ℝ} {v : l9 n → ℝ}
    (hvt : Integrable (fun z => (ait v z) ^ 2) volume)
    (aCM : Integrable (fun z => (a43 A v z) ^ 2) volume)
    (mD : Integrable (fun z => ait v z * a43 A v z) volume)
    (i9O : (∫ z, ait v z * a43 A v z) = 0) :
    (∫ z, (ait v z) ^ 2) + (∫ z, (a43 A v z) ^ 2) =
      ∫ z, (ait v z - a43 A v z) ^ 2 := by
  have hsum : Integrable (fun z => (ait v z) ^ 2 +
      (a43 A v z) ^ 2) := hvt.add aCM
  have hpoint : (fun z => (ait v z - a43 A v z) ^ 2) =
      (fun z => (ait v z) ^ 2 + (a43 A v z) ^ 2 -
        2 * (ait v z * a43 A v z)) := by
    funext z
    ring
  rw [hpoint]
  have hadd := integral_add hvt aCM
  have hdecomp := integral_sub hsum (mD.const_mul 2)
  rw [hdecomp, hadd, integral_const_mul, i9O]
  ring
theorem ad3F
    {A : Fin n → Fin n → ℝ} {κ : ℝ} {v : l9 n → ℝ}
    (hvt : Integrable (fun z => (ait v z) ^ 2) volume)
    (aCM : Integrable (fun z => (a43 A v z) ^ 2) volume)
    (mD : Integrable (fun z => ait v z * a43 A v z) volume)
    (i9O : (∫ z, ait v z * a43 A v z) = 0)
    (hbound : κ ^ 2 * (∫ z, ∑ i, ∑ j, (akD i j v z) ^ 2) ≤
      ∫ z, (a43 A v z) ^ 2) :
    (∫ z, (ait v z) ^ 2) + κ ^ 2 *
        (∫ z, ∑ i, ∑ j, (akD i j v z) ^ 2) ≤
      ∫ z, (ait v z - a43 A v z) ^ 2 := by
  have hid := ad3E hvt aCM mD i9O
  calc
    (∫ z, (ait v z) ^ 2) + κ ^ 2 *
        (∫ z, ∑ i, ∑ j, (akD i j v z) ^ 2) ≤
      (∫ z, (ait v z) ^ 2) + ∫ z, (a43 A v z) ^ 2 :=
        add_le_add (le_refl _) hbound
    _ = ∫ z, (ait v z - a43 A v z) ^ 2 := hid
theorem ad3o
    {A : Fin n → Fin n → ℝ} {κ : ℝ} {v : l9 n → ℝ}
    (hv : Qf ℝ ∞ v) (hvc : Qd v)
    (i9O : (∫ z, ait v z * a43 A v z) = 0)
    (hbound : κ ^ 2 * (∫ z, ∑ i, ∑ j, (akD i j v z) ^ 2) ≤
      ∫ z, (a43 A v z) ^ 2) :
    (∫ z, (ait v z) ^ 2) + κ ^ 2 *
        (∫ z, ∑ i, ∑ j, (akD i j v z) ^ 2) ≤
      ∫ z, (ait v z - a43 A v z) ^ 2 := by
  exact ad3F
    (nAb hv hvc)
    (nz5 hv hvc)
    (ad3G hv hvc)
    i9O hbound
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ}
private theorem nAe {f : Fin n → l9 n → ℝ}
    (hf : ∀ j, Qf ℝ ∞ (f j)) (i : Fin n) (z : l9 n) :
    wW i (fun y => ∑ j, f j y) z = ∑ j, wW i (f j) z := by
  simp only [wW, fderiv_fun_sum
    (fun j _ => (hf j).differentiable (by simp) z), ContinuousLinearMap.sum_apply]
private theorem e7l {f g : l9 n → ℝ}
    (hf : Qf ℝ ∞ f) (hg : Qf ℝ ∞ g) (i : Fin n) (z : l9 n) :
    wW i (fun y => f y * g y) z =
      wW i f z * g z + f z * wW i g z := by
  dsimp only [wW]
  rw [fderiv_fun_mul (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring
private theorem r9F {f g : l9 n → ℝ}
    (hf : Qf ℝ ∞ f) (hg : Qf ℝ ∞ g) (i : Fin n) (z : l9 n) :
    wW i (fun y => f y - g y) z = wW i f z - wW i g z := by
  dsimp only [wW]
  rw [fderiv_fun_sub (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  rfl
private theorem i9I {f g : l9 n → ℝ}
    (hf : Qf ℝ ∞ f) (hg : Qf ℝ ∞ g) (i : Fin n) (z : l9 n) :
    wW i (fun y => f y + g y) z = wW i f z + wW i g z := by
  dsimp only [wW]
  rw [fderiv_fun_add (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  rfl
private theorem ad3P {q φ : l9 n → ℝ}
    (hq : Qf ℝ ∞ q) (hφ : Qf ℝ ∞ φ)
    (i j : Fin n) (y : l9 n) :
    wW j (wW i (fun w => q w * φ w)) y =
      wW j (wW i q) y * φ y +
      wW i q y * wW j φ y +
      wW j q y * wW i φ y +
      q y * wW j (wW i φ) y := by
  have he : wW i (fun w => q w * φ w) =
      fun w => wW i q w * φ w + q w * wW i φ w := by
    funext w
    exact e7l hq hφ i w
  rw [he, i9I ((aVa hq i).mul hφ)
    (hq.mul (aVa hφ i)),
    e7l (aVa hq i) hφ,
    e7l hq (aVa hφ i)]
  ring
private theorem gJh {η : l9 n → ℝ}
    (hη : Qf ℝ ∞ η) (z y v : l9 n) :
    fderiv ℝ (a44 η z) y v = -fderiv ℝ η (z - y) v := by
  have hd := (hη.differentiable (by simp) (z - y)).hasFDerivAt.comp y
    ((hasFDerivAt_const z y).sub (hasFDerivAt_id y))
  change HasFDerivAt (a44 η z) _ y at hd
  rw [hd.fderiv]
  simp
private theorem ad3Q {η : l9 n → ℝ}
    (hη : Qf ℝ ∞ η) (i j : Fin n) (z y : l9 n) :
    wW j (wW i (a44 η z)) y =
      wW j (wW i η) (z - y) := by
  have he : wW i (a44 η z) =
      fun w => -a44 (wW i η) z w := by
    funext w
    exact gJh hη z w (ajA i)
  rw [he]
  change fderiv ℝ (-(a44 (wW i η) z)) y (ajA j) = _
  rw [fderiv_neg]
  simp only [ContinuousLinearMap.neg_apply,
    gJh (aVa hη i), neg_neg, wW]
private theorem nAf {η f : l9 n → ℝ}
    (hη : Qf ℝ ∞ η) (hηc : Qd η) (hf : Qo f)
    (i : Fin n) (z : l9 n) :
    wW i (asz η f) z =
      asz (wW i η) f z :=
  kBp hf.locallyIntegrable hη hηc z (ajA i)
private theorem ad3R {η f : l9 n → ℝ}
    (hη : Qf ℝ ∞ η) (hηc : Qd η) (hf : Qo f)
    (z : l9 n) :
    ait (asz η f) z = asz (ait η) f z :=
  kBp hf.locallyIntegrable hη hηc z (0, 1)
private theorem ad3S {η f : l9 n → ℝ}
    (hη : Qo η) (hηc : Qd η) (hf : Qo f)
    (z : l9 n) : Integrable (fun y => η (z - y) * f y) :=
  ((hη.comp (continuous_const.sub continuous_id)).mul hf).integrable_of_hasCompactSupport
    ((hηc.comp_homeomorph (Homeomorph.subLeft z)).mul_right)
theorem cg6.ad3T
    {C : Coefficients n} {u η : l9 n → ℝ} {U : Set (l9 n)}
    (aCM : ∀ i j, Qf ℝ ∞ (C.principal i j))
    (bFa : ∀ i, Qf ℝ ∞ (C.drift i))
    (d1H : Qf ℝ ∞ C.zeroth) (hu : Qo u)
    (hw : cg6 C u U) (hη : Qf ℝ ∞ η)
    (hηc : Qd η) {z : l9 n}
    (hz : tsupport (a44 η z) ⊆ U) :
    ait (asz η u) z -
        ∑ i, wW i
          (fun y => ∑ j, C.principal i j y *
            wW j (asz η u) y) z =
      asz η
          (fun y => ((∑ i, wW i
            (fun w => C.drift i w + ∑ j, wW j (C.principal j i) w) y) -
            C.zeroth y) * u y) z +
        ∑ i, wW i
          (fun y =>
            -∑ j, (C.principal i j y * wW j (asz η u) y -
              asz (wW j η)
                (fun w => C.principal i j w * u w) y +
              asz η
                (fun w => wW j (C.principal i j) w * u w) y) -
            asz η
              (fun w => (C.drift i w + ∑ j, wW j (C.principal j i) w) * u w) y) z := by
  let d : Fin n → l9 n → ℝ := fun i y =>
    C.drift i y + ∑ j, wW j (C.principal j i) y
  have hd (i : Fin n) : Qf ℝ ∞ (d i) :=
    (bFa i).add (ContDiff.sum (fun j _ => aVa (aCM j i) j))
  let w := asz η u
  have kBu : Qf ℝ ∞ w := g3t hu.locallyIntegrable hη hηc
  have hconv {k g : l9 n → ℝ} (hk : Qf ℝ ∞ k)
      (hkc : Qd k) (hg : Qo g) :
      Qf ℝ ∞ (asz k g) :=
    g3t hg.locallyIntegrable hk hkc
  let H : l9 n → ℝ := fun y => (∑ i, wW i (d i) y) - C.zeroth y
  have hH : Qf ℝ ∞ H :=
    (ContDiff.sum (fun i _ => aVa (hd i) i)).sub d1H
  let R : l9 n → ℝ := fun y =>
    η (z - y) * (H y * u y) + ∑ i,
      ((∑ j, (wW i (wW j η) (z - y) * (C.principal i j y * u y) -
        wW i η (z - y) * (wW j (C.principal i j) y * u y))) -
        wW i η (z - y) * (d i y * u y))
  have hI {k g : l9 n → ℝ} (hk : Qf ℝ ∞ k)
      (hkc : Qd k) (hg : Qo g) :
      Integrable (fun y => k (z - y) * g y) :=
    ad3S hk.continuous hkc hg z
  have hI₂ (i j : Fin n) := hI
    (aVa (aVa hη j) i)
    ((hηc.fderiv_apply ℝ (ajA j)).fderiv_apply ℝ (ajA i))
    ((aCM i j).continuous.mul hu)
  have hI₁ (i j : Fin n) := hI (aVa hη i)
    (hηc.fderiv_apply ℝ (ajA i))
    ((aVa (aCM i j) j).continuous.mul hu)
  have hId (i : Fin n) := hI (aVa hη i)
    (hηc.fderiv_apply ℝ (ajA i)) ((hd i).continuous.mul hu)
  have hIH := hI hη hηc (hH.continuous.mul hu)
  have hIR : Integrable R := hIH.add (integrable_finsetSum _ (fun i _ =>
    (integrable_finsetSum _ (fun j _ => (hI₂ i j).sub (hI₁ i j))).sub (hId i)))
  have hIt := hI (dwj hη) (kBs hηc) hu
  have hzero := hw.2 (a44 η z)
    (hη.comp (contDiff_const.sub contDiff_id))
    (hηc.comp_homeomorph (Homeomorph.subLeft z)) hz
  have hpoint (y : l9 n) :
      ait η (z - y) * u y - R y = u y * C.adjoint (a44 η z) y := by
    have hφ : Qf ℝ ∞ (a44 η z) :=
      hη.comp (contDiff_const.sub contDiff_id)
    have hdd (i : Fin n) : wW i (d i) y =
        wW i (C.drift i) y +
          ∑ j, wW i (wW j (C.principal j i)) y := by
      rw [show d i = fun x => C.drift i x + ∑ j, wW j (C.principal j i) x by rfl,
        i9I (bFa i) (ContDiff.sum (fun j _ => aVa (aCM j i) j)),
        nAe (fun j => aVa (aCM j i) j)]
    have adx (i : Fin n) : wW i (a44 η z) y =
        -wW i η (z-y) := gJh hη z y (ajA i)
    have ad3U : ait (a44 η z) y = -ait η (z-y) :=
      gJh hη z y (0, 1)
    have hpa (i j : Fin n) := ad3P (aCM i j) hφ i j y
    have hpb (i : Fin n) := e7l (bFa i) hφ i y
    simp only [Coefficients.adjoint]
    simp_rw [hpa, hpb]
    simp only [adx, ad3U, ad3Q hη, a44, neg_neg]
    dsimp only [R, H]
    simp only [hdd, d, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_add, mul_sub, add_mul, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_neg]
    have hs₁ : (∑ i, ∑ j, η (z-y) *
        (wW i (wW j (C.principal j i)) y * u y)) =
        ∑ i, ∑ j, η (z-y) *
          (wW j (wW i (C.principal i j)) y * u y) :=
      Finset.sum_comm
    have hs₂ : (∑ i, ∑ j, wW i η (z-y) *
        (wW j (C.principal j i) y * u y)) =
        ∑ i, ∑ j, wW j η (z-y) *
          (wW i (C.principal i j) y * u y) := Finset.sum_comm
    have hs₃ : (∑ i, ∑ j, u y *
        (C.principal i j y * wW j (wW i η) (z-y))) =
        ∑ i, ∑ j, wW i (wW j η) (z-y) *
          (C.principal i j y * u y) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [r9t η hη j i]
      ring
    rw [hs₁, hs₂, hs₃]
    simp only [Finset.sum_neg_distrib, mul_comm, mul_left_comm, mul_assoc]
    ring
  have htime : ait w z = ∫ y, R y := by
    have he := integral_congr_ae (μ := volume) (Eventually.of_forall hpoint)
    rw [integral_sub hIt hIR, hzero] at he
    rw [ad3R hη hηc hu]
    change (∫ y, ait η (z - y) * u y) = _
    linarith
  have hR : (∫ y, R y) = asz η (fun y => H y * u y) z +
      ∑ i, ((∑ j, (asz (wW i (wW j η))
          (fun y => C.principal i j y * u y) z -
        asz (wW i η)
          (fun y => wW j (C.principal i j) y * u y) z)) -
        asz (wW i η) (fun y => d i y * u y) z) := by
    dsimp only [R]
    erw [integral_add hIH (integrable_finsetSum Finset.univ (fun i _ =>
        (integrable_finsetSum Finset.univ (fun j _ => (hI₂ i j).sub (hI₁ i j))).sub (hId i))),
      integral_finsetSum Finset.univ (fun i _ =>
        (integrable_finsetSum Finset.univ (fun j _ => (hI₂ i j).sub (hI₁ i j))).sub (hId i))]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    erw [integral_sub (integrable_finsetSum Finset.univ (fun j _ => (hI₂ i j).sub (hI₁ i j))) (hId i),
      integral_finsetSum Finset.univ (fun j _ => (hI₂ i j).sub (hI₁ i j))]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    exact integral_sub (hI₂ i j) (hI₁ i j)
  rw [hR] at htime
  let Q : Fin n → Fin n → l9 n → ℝ := fun i j y =>
    C.principal i j y * wW j w y -
      asz (wW j η) (fun x => C.principal i j x * u x) y +
      asz η (fun x => wW j (C.principal i j) x * u x) y
  have hQ (i j : Fin n) : Qf ℝ ∞ (Q i j) :=
    (((aCM i j).mul (aVa kBu j)).sub
      (hconv (aVa hη j) (elr j hηc)
        ((aCM i j).continuous.mul hu))).add
      (hconv hη hηc ((aVa (aCM i j) j).continuous.mul hu))
  have hQd (i j : Fin n) : wW i (Q i j) z =
      wW i (fun y => C.principal i j y * wW j w y) z -
        asz (wW i (wW j η))
          (fun y => C.principal i j y * u y) z +
        asz (wW i η)
          (fun y => wW j (C.principal i j) y * u y) z := by
    dsimp only [Q]
    erw [i9I
      (((aCM i j).mul (aVa kBu j)).sub
        (hconv (aVa hη j) (elr j hηc)
          ((aCM i j).continuous.mul hu)))
      (hconv hη hηc ((aVa (aCM i j) j).continuous.mul hu)),
      r9F ((aCM i j).mul (aVa kBu j))
        (hconv (aVa hη j) (elr j hηc)
          ((aCM i j).continuous.mul hu)),
      nAf (aVa hη j) (elr j hηc)
        ((aCM i j).continuous.mul hu),
      nAf hη hηc ((aVa (aCM i j) j).continuous.mul hu)]
    rfl
  have hF (i : Fin n) : wW i
      (fun y => -(∑ j, Q i j y) - asz η (fun x => d i x * u x) y) z =
      -(∑ j, wW i (Q i j) z) -
        asz (wW i η) (fun y => d i y * u y) z := by
    erw [r9F (ContDiff.sum (s := Finset.univ) (fun j _ => hQ i j)).neg
      (hconv hη hηc ((hd i).continuous.mul hu))]
    have hn : wW i (fun y => -(∑ j, Q i j y)) z =
        -wW i (fun y => ∑ j, Q i j y) z := by
      change fderiv ℝ (-(fun y => ∑ j, Q i j y)) z (ajA i) = _
      rw [fderiv_neg]
      rfl
    rw [hn, nAe (fun j => hQ i j), nAf hη hηc ((hd i).continuous.mul hu)]
    rfl
  change ait w z -
      (∑ i, wW i (fun y => ∑ j, C.principal i j y * wW j w y) z) =
    asz η (fun y => H y * u y) z +
      ∑ i, wW i
        (fun y => -(∑ j, Q i j y) - asz η (fun x => d i x * u x) y) z
  simp_rw [hF, hQd, nAe (fun j => (aCM _ j).mul (aVa kBu j))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at htime ⊢
  linarith
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Canonical
def aOS {n : ℕ} (U : Set (l9 n)) : ℕ → (l9 n → ℝ) → Prop
  | 0, u => MemLp u 2 (volume.restrict U)
  | k + 1, u => MemLp u 2 (volume.restrict U) ∧
      ∃ g : Fin n → l9 n → ℝ,
        (∀ i, aOS U k (g i)) ∧
        ∀ i (φ : l9 n → ℝ), Qf ℝ ∞ φ → Qd φ →
          tsupport φ ⊆ U →
          (∫ y in U, φ y * g i y) = -(∫ y in U, wW i φ y * u y)
theorem aOS.memLp
    {n k : ℕ} {U : Set (l9 n)} {u : l9 n → ℝ}
    (hu : aOS U k u) : MemLp u 2 (volume.restrict U) := by
  cases k with
  | zero => exact hu
  | succ k => exact hu.1
theorem aOS.locallyIntegrableOn
    {n k : ℕ} {U : Set (l9 n)} {u : l9 n → ℝ}
    (hu : aOS U k u) : LocallyIntegrableOn u U volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hu.memLp.locallyIntegrable (by norm_num))
private theorem kBx
    {n : ℕ} {U : Set (l9 n)} {u φ : l9 n → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) (hφ : Qf ℝ ∞ φ)
    (hφc : Qd φ) (hφU : tsupport φ ⊆ U) :
    Integrable (fun y => φ y * u y) (volume.restrict U) := by
  have hul := locallyIntegrableOn_of_locallyIntegrable_restrict
    (hu.locallyIntegrable (by norm_num))
  have hi : Integrable (fun y => φ y * u y) := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_left φ u).trans (subset_tsupport φ))).mp
    exact (hul.integrableOn_compact_subset hφU hφc).continuousOn_mul
      hφ.continuous.continuousOn hφc
  exact hi.integrableOn
theorem aOS.restrict
    {n k : ℕ} {U V : Set (l9 n)} {u : l9 n → ℝ}
    (hu : aOS U k u) (hVU : V ⊆ U) : aOS V k u := by
  induction k generalizing u with
  | zero => exact hu.mono_measure (Measure.restrict_mono hVU le_rfl)
  | succ k ih =>
    obtain ⟨hum, g, hg, aaj⟩ := hu
    refine ⟨hum.mono_measure (Measure.restrict_mono hVU le_rfl), g, fun i => ih (hg i), ?_⟩
    intro i φ hφ hφc hφV
    have hpair {ψ : l9 n → ℝ} (hψ : tsupport ψ ⊆ V)
        (a : l9 n → ℝ) : (∫ y in V, ψ y * a y) = ∫ y in U, ψ y * a y := by
      calc
        _ = ∫ y, ψ y * a y := setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hψ h)), zero_mul])
        _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun y hy => by
            rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hVU (hψ h))), zero_mul])).symm
    rw [hpair hφV, hpair (ψ := wW i φ)
      ((tsupport_fderiv_apply_subset ℝ (ajA i)).trans hφV)]
    exact aaj i φ hφ hφc (hφV.trans hVU)
theorem aOS.lower
    {n k : ℕ} {U : Set (l9 n)} {u : l9 n → ℝ}
    (hu : aOS U (k + 1) u) : aOS U k u := by
  induction k generalizing u with
  | zero => exact hu.1
  | succ k ih =>
    obtain ⟨hum, g, hg, aaj⟩ := hu
    exact ⟨hum, g, fun i => ih (hg i), aaj⟩
theorem aOS.of_le
    {n j k : ℕ} {U : Set (l9 n)} {u : l9 n → ℝ}
    (hu : aOS U k u) (hjk : j ≤ k) : aOS U j u := by
  induction k generalizing j u with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst j
    exact hu
  | succ k ih =>
    by_cases he : j = k + 1
    · simpa only [he] using hu
    · exact ih hu.lower (by omega)
theorem aOS.zero
    {n : ℕ} (U : Set (l9 n)) (k : ℕ) :
    aOS U k (fun _ => 0) := by
  induction k with
  | zero => exact MemLp.zero
  | succ k ih =>
    refine ⟨MemLp.zero, fun _ _ => 0, fun _ => ih, ?_⟩
    intro i φ hφ hφc hφU
    simp
theorem aOS.add
    {n k : ℕ} {U : Set (l9 n)} {u w : l9 n → ℝ}
    (hu : aOS U k u) (hw : aOS U k w) :
    aOS U k (fun y => u y + w y) := by
  induction k generalizing u w with
  | zero => exact MemLp.add hu hw
  | succ k ih =>
    obtain ⟨hum, g, hg, hgw⟩ := hu
    obtain ⟨hwm, d, hd, hdw⟩ := hw
    refine ⟨hum.add hwm, fun i y => g i y + d i y, fun i => ih (hg i) (hd i), ?_⟩
    intro i φ hφ hφc hφU
    have hDφ : Qf ℝ ∞ (wW i φ) :=
      (hφ.fderiv_right (by simp)).clm_apply contDiff_const
    have fAP : Qd (wW i φ) := hφc.fderiv_apply ℝ _
    have i9U : tsupport (wW i φ) ⊆ U :=
      (tsupport_fderiv_apply_subset ℝ (ajA i)).trans hφU
    simp only [mul_add]
    rw [integral_add (kBx (hg i).memLp hφ hφc hφU)
        (kBx (hd i).memLp hφ hφc hφU),
      integral_add (kBx hum hDφ fAP i9U)
        (kBx hwm hDφ fAP i9U),
      hgw i φ hφ hφc hφU, hdw i φ hφ hφc hφU]
    ring
theorem aOS.neg
    {n k : ℕ} {U : Set (l9 n)} {u : l9 n → ℝ}
    (hu : aOS U k u) : aOS U k (fun y => -u y) := by
  induction k generalizing u with
  | zero => exact MemLp.neg hu
  | succ k ih =>
    obtain ⟨hum, g, hg, aaj⟩ := hu
    refine ⟨hum.neg, fun i y => -g i y, fun i => ih (hg i), ?_⟩
    intro i φ hφ hφc hφU
    simp only [mul_neg, integral_neg, neg_neg]
    linarith only [aaj i φ hφ hφc hφU]
theorem aOS.sub
    {n k : ℕ} {U : Set (l9 n)} {u w : l9 n → ℝ}
    (hu : aOS U k u) (hw : aOS U k w) :
    aOS U k (fun y => u y - w y) := by
  simpa only [sub_eq_add_neg] using hu.add hw.neg
theorem aOS.sum
    {n k : ℕ} {U : Set (l9 n)} {ι : Type*} (s : Finset ι)
    {f : ι → l9 n → ℝ} (hf : ∀ i ∈ s, aOS U k (f i)) :
    aOS U k (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aOS.zero U k
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
theorem aOS.bVZ
    {n k : ℕ} {U : Set (l9 n)} {u q : l9 n → ℝ}
    (hu : aOS U k u) (hU : IsOpen U)
    (hq : Qf ℝ ∞ q) (hqc : Qd q) :
    aOS U k (fun y => q y * u y) := by
  induction k generalizing u q with
  | zero =>
    exact hu.mul' (hq.continuous.memLp_top_of_hasCompactSupport hqc (volume.restrict U))
  | succ k ih =>
    have j1e := hu.lower
    obtain ⟨hum, g, hg, aaj⟩ := hu
    have hDq (i : Fin n) : Qf ℝ ∞ (wW i q) :=
      (hq.fderiv_right (by simp)).clm_apply contDiff_const
    have nAl (i : Fin n) : Qd (wW i q) := hqc.fderiv_apply ℝ _
    refine ⟨hum.mul' (hq.continuous.memLp_top_of_hasCompactSupport hqc (volume.restrict U)),
      fun i y => wW i q y * u y + q y * g i y,
      fun i => (ih j1e (hDq i) (nAl i)).add (ih (hg i) hq hqc), ?_⟩
    intro i φ hφ hφc hφU
    exact (r9N hU hq (ajA i)
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hum.locallyIntegrable (by norm_num)))
      (hg i).locallyIntegrableOn (aaj i)).2.2 φ hφ hφc hφU
end Poincare.Analysis.acI.aq7.Interior
end
end
section
set_option autoImplicit true
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ} {U V K : Set (l9 n)}
local instance : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
private theorem r9U {η u : l9 n → ℝ}
    {z : l9 n} (hs : tsupport (a44 η z) ⊆ K) :
    asz η (K.indicator u) z = asz η u z := by
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy]
  · have he : η (z - y) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := a44 η z) (fun h => hy (hs h))
    simp [he]
private theorem r9V {η κ : l9 n → ℝ}
    (hs : tsupport κ ⊆ tsupport η) (z : l9 n) :
    tsupport (a44 κ z) ⊆ tsupport (a44 η z) := by
  change tsupport (κ ∘ Homeomorph.subLeft z) ⊆ tsupport (η ∘ Homeomorph.subLeft z)
  rw [tsupport_comp_eq_preimage, tsupport_comp_eq_preimage]
  exact preimage_mono hs
private theorem ad4H {η : l9 n → ℝ}
    {z : l9 n} (hU : IsOpen U) (hηc : Qd η)
    (hs : tsupport (a44 η z) ⊆ U) :
    ∃ (V K : Set (l9 n)), IsOpen V ∧ z ∈ V ∧ Qh K ∧ K ⊆ U ∧
      ∀ w ∈ V, tsupport (a44 η w) ⊆ K := by
  have hc : Qh (tsupport (a44 η z)) :=
    hηc.comp_homeomorph (Homeomorph.subLeft z)
  obtain ⟨δ, hδ, hδU⟩ := hc.exists_cthickening_subset_open hU hs
  refine ⟨ball z δ, cthickening δ (tsupport (a44 η z)),
    isOpen_ball, mem_ball_self hδ, hc.cthickening, hδU, ?_⟩
  intro w hw y hy
  have hymem : z - w + y ∈ tsupport (a44 η z) := by
    change z - w + y ∈ tsupport (η ∘ Homeomorph.subLeft z)
    change y ∈ tsupport (η ∘ Homeomorph.subLeft w) at hy
    rw [tsupport_comp_eq_preimage] at hy ⊢
    simpa only [mem_preimage, Homeomorph.subLeft_apply,
      show z - (z - w + y) = w - y by abel] using hy
  apply mem_cthickening_of_dist_le y (z - w + y) δ _ hymem
  have he : y - (z - w + y) = w - z := by abel
  simpa only [dist_eq_norm, he] using (mem_ball.mp hw).le
theorem nAq
    {n : ℕ} {U : Set (l9 n)} {η u : l9 n → ℝ}
    {z v : l9 n} (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U volume)
    (hη : Qf ℝ ∞ η) (hηc : Qd η)
    (hs : tsupport (a44 η z) ⊆ U) :
    fderiv ℝ (asz η u) z v =
      asz (fun y => fderiv ℝ η y v) u z := by
  obtain ⟨V, K, hV, hzV, hK, hKU, hsupport⟩ :=
    ad4H hU hηc hs
  have hi : Integrable (K.indicator u) :=
    (hu.integrableOn_compact_subset hKU hK).integrable_indicator hK.measurableSet
  have he : asz η u =ᶠ[𝓝 z] asz η (K.indicator u) := by
    filter_upwards [hV.mem_nhds hzV] with w hw
    exact (r9U (hsupport w hw)).symm
  rw [he.fderiv_eq, kBp hi.locallyIntegrable hη hηc]
  exact r9U
    ((r9V (tsupport_fderiv_apply_subset ℝ v) z).trans (hsupport z hzV))
theorem i9T
    {n : ℕ} {U : Set (l9 n)} {u g η : l9 n → ℝ}
    {z v : l9 n} (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U volume)
    (hg : LocallyIntegrableOn g U volume)
    (hw : ∀ φ : l9 n → ℝ, Qf ℝ ∞ φ → Qd φ →
      tsupport φ ⊆ U →
      (∫ y in U, φ y * g y) = -(∫ y in U, fderiv ℝ φ y v * u y))
    (hη : Qf ℝ ∞ η) (hηc : Qd η)
    (hs : tsupport (a44 η z) ⊆ U) :
    fderiv ℝ (asz η u) z v = asz η g z := by
  have ht : Qf ℝ ∞ (a44 η z) :=
    hη.comp (contDiff_const.sub contDiff_id)
  have htc : Qd (a44 η z) :=
    hηc.comp_homeomorph (Homeomorph.subLeft z)
  have af3 := hw (a44 η z) ht htc hs
  have ad4I (y : l9 n) :
      fderiv ℝ (a44 η z) y v = -fderiv ℝ η (z - y) v := by
    have hd := (hη.differentiable (by simp) (z - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const z y).sub (hasFDerivAt_id y))
    change HasFDerivAt (a44 η z) _ y at hd
    rw [hd.fderiv]
    simp
  have hleft : (∫ y in U, a44 η z y * g y) =
      asz η g z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hz : a44 η z y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))
    simp only [hz, zero_mul]
  have hright : (∫ y in U, fderiv ℝ η (z - y) v * u y) =
      asz (fun y => fderiv ℝ η y v) u z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hds := (r9V (tsupport_fderiv_apply_subset ℝ v) z).trans hs
    have hz : a44 (fun y => fderiv ℝ η y v) z y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy (hds h))
    exact mul_eq_zero_of_left hz _
  simp only [ad4I, neg_mul, integral_neg, neg_neg] at af3
  rw [hleft, hright] at af3
  rw [nAq hU hu hη hηc hs]
  exact af3.symm
end Poincare.Analysis.acI.aq7.Interior
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace Poincare.Analysis.Sobolev.aPG
open Weak
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem kC4 {φ : E → ℝ} (hφ : Qf ℝ ∞ φ)
    (i j : Fin d) (x : E) :
    fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) := by
  have hd := (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _),
    fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simpa using (hφ.contDiffAt.isSymmSndFDerivAt (by
    simp
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).eq
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
private theorem cqt {O : Set E} (hO : IsOpen O)
    (hOc : Qh (closure O)) {a v : E → ℝ} (ha : Qo a)
    (hv : MemLp v 2 (volume.restrict O)) :
    MemLp (fun x => a x * v x) 2 (volume.restrict O) := by
  obtain ⟨C, hC⟩ := hOc.exists_bound_of_continuousOn ha.continuousOn
  apply hv.of_le_mul (c := C) (ha.aestronglyMeasurable.mul hv.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  simp only [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (norm_nonneg _)
theorem nFE
    {O : Set E} (hO : IsOpen O) (hOc : Qh (closure O))
    (a : E → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, Qf ℝ ∞ (fun x => a x i j))
    {p : Fin d → E → ℝ} {q : Fin d → Fin d → E → ℝ}
    {f r : E → ℝ} (k : Fin d)
    (hp : ∀ j, MemLp (p j) 2 (volume.restrict O))
    (hq : ∀ i j, MemLp (q i j) 2 (volume.restrict O))
    (hw : ∀ i j, aaK i (q i j) (p j) O)
    (_hf : MemLp f 2 (volume.restrict O))
    (hr : MemLp r 2 (volume.restrict O))
    (hfr : aaK k r f O)
    (heq : ∀ φ : E → ℝ, Qf ℝ ∞ φ → Qd φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i, ∑ j, a x i j * p j x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, f x * φ x) :
    let F : E → ℝ := fun x => r x + ∑ i, ∑ j,
      (fderiv ℝ (fun y => fderiv ℝ (fun z => a z i j) y
        (EuclideanSpace.single k 1)) x (EuclideanSpace.single i 1) * p j x +
      fderiv ℝ (fun y => a y i j) x (EuclideanSpace.single k 1) * q i j x)
    MemLp F 2 (volume.restrict O) ∧
      ∀ φ : E → ℝ, Qf ℝ ∞ φ → Qd φ → tsupport φ ⊆ O →
        (∫ x in O, ∑ i, ∑ j, a x i j * q k j x *
          fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, F x * φ x := by
  classical
  let da (i j : Fin d) (x : E) :=
    fderiv ℝ (fun y => a y i j) x (EuclideanSpace.single k 1)
  have hda (i j : Fin d) : Qf ℝ ∞ (da i j) :=
    ((ha i j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let G (i j : Fin d) (x : E) :=
    fderiv ℝ (da i j) x (EuclideanSpace.single i 1) * p j x + da i j x * q i j x
  have hG (i j : Fin d) : MemLp (G i j) 2 (volume.restrict O) :=
    (cqt hO hOc
      (((hda i j).continuous_fderiv (by simp)).clm_apply continuous_const) (hp j)).add
      (cqt hO hOc (hda i j).continuous (hq i j))
  have jsX : MemLp (fun x => ∑ i, ∑ j, G i j x) 2 (volume.restrict O) :=
    memLp_finsetSum _ (fun i _ => memLp_finsetSum _ (fun j _ => hG i j))
  refine ⟨hr.add jsX, ?_⟩
  intro φ hφ hc hs
  let D (i : Fin d) (x : E) := fderiv ℝ φ x (EuclideanSpace.single i 1)
  have hD (i : Fin d) : Qf ℝ ∞ (D i) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hDc (i : Fin d) : Qd (D i) := hc.fderiv_apply ℝ _
  have hDs (i : Fin d) : tsupport (D i) ⊆ O := (tsupport_fderiv_apply_subset ℝ _).trans hs
  have bgL : MemLp φ 2 (volume.restrict O) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict O
  have cOC (i : Fin d) : MemLp (D i) 2 (volume.restrict O) :=
    ((hD i).continuous.memLp_of_hasCompactSupport (hDc i)).restrict O
  have sfr (i j : Fin d) : MemLp
      (fun x => fderiv ℝ (D i) x (EuclideanSpace.single j 1)) 2 (volume.restrict O) :=
    ((((hD i).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hDc i).fderiv_apply ℝ _)).restrict O
  have hap (i j : Fin d) : MemLp (fun x => a x i j * p j x) 2 (volume.restrict O) :=
    cqt hO hOc (ha i j).continuous (hp j)
  have haq (i j : Fin d) : MemLp (fun x => a x i j * q k j x) 2 (volume.restrict O) :=
    cqt hO hOc (ha i j).continuous (hq k j)
  have hdap (i j : Fin d) : MemLp (fun x => da i j x * p j x) 2 (volume.restrict O) :=
    cqt hO hOc (hda i j).continuous (hp j)
  have hterm (i j : Fin d) :
      (∫ x in O, a x i j * p j x * fderiv ℝ (D k) x (EuclideanSpace.single i 1)) =
        -(∫ x in O, a x i j * q k j x * D i x) + ∫ x in O, G i j x * φ x := by
    have h1 := (hw k j).bVZ hO (ha i j)
      ((hp j).locallyIntegrable (by norm_num)) ((hq k j).locallyIntegrable (by norm_num))
      (D i) (hD i) (hDc i) (hDs i)
    have h2 := (hw i j).bVZ hO (hda i j)
      ((hp j).locallyIntegrable (by norm_num)) ((hq i j).locallyIntegrable (by norm_num))
      φ hφ hc hs
    have hcomm : (∫ x in O, a x i j * p j x *
        fderiv ℝ (D k) x (EuclideanSpace.single i 1)) =
        ∫ x in O, a x i j * p j x * fderiv ℝ (D i) x (EuclideanSpace.single k 1) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => congrArg (a x i j * p j x * ·)
        (kC4 hφ k i x)
    have hsplit : (∫ x in O, (a x i j * q k j x + da i j x * p j x) * D i x) =
        (∫ x in O, a x i j * q k j x * D i x) +
        ∫ x in O, da i j x * p j x * D i x := by
      simp_rw [add_mul]
      exact integral_add ((haq i j).integrable_mul (cOC i))
        ((hdap i j).integrable_mul (cOC i))
    have aewd : (∫ x in O, (da i j x * q i j x +
        fderiv ℝ (da i j) x (EuclideanSpace.single i 1) * p j x) * φ x) =
        ∫ x in O, G i j x * φ x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by dsimp only [G]; ring
    change (∫ x in O, a x i j * p j x *
      fderiv ℝ (D i) x (EuclideanSpace.single k 1)) =
      -(∫ x in O, (a x i j * q k j x + da i j x * p j x) * D i x) at h1
    change (∫ x in O, da i j x * p j x * D i x) =
      -(∫ x in O, (da i j x * q i j x +
        fderiv ℝ (da i j) x (EuclideanSpace.single i 1) * p j x) * φ x) at h2
    rw [hsplit] at h1
    rw [aewd] at h2
    linarith
  have hmain := heq (D k) (hD k) (hDc k) (hDs k)
  have fNz : (∫ x in O, ∑ i, ∑ j, a x i j * p j x *
      fderiv ℝ (D k) x (EuclideanSpace.single i 1)) =
      ∑ i, ∑ j, ∫ x in O, a x i j * p j x *
        fderiv ℝ (D k) x (EuclideanSpace.single i 1) := by
    have hsum := integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ
      (fun j _ => (hap i j).integrable_mul (sfr k i)))
    simp only [Pi.mul_apply] at hsum
    rw [hsum]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _
      (fun j _ => (hap i j).integrable_mul (sfr k i))
  have hnew : (∫ x in O, ∑ i, ∑ j, a x i j * q k j x * D i x) =
      ∑ i, ∑ j, ∫ x in O, a x i j * q k j x * D i x := by
    have hsum := integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ
      (fun j _ => (haq i j).integrable_mul (cOC i)))
    simp only [Pi.mul_apply] at hsum
    rw [hsum]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _
      (fun j _ => (haq i j).integrable_mul (cOC i))
  have hsource : (∫ x in O, (r x + ∑ i, ∑ j, G i j x) * φ x) =
      (∫ x in O, r x * φ x) + ∑ i, ∑ j, ∫ x in O, G i j x * φ x := by
    simp_rw [add_mul]
    have hadd := integral_add (hr.integrable_mul bgL) (jsX.integrable_mul bgL)
    simp only [Pi.mul_apply] at hadd
    rw [hadd]
    simp_rw [Finset.sum_mul]
    have hsum := integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ
      (fun j _ => (hG i j).integrable_mul bgL))
    simp only [Pi.mul_apply] at hsum
    rw [hsum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _
      (fun j _ => (hG i j).integrable_mul bgL)
  rw [fNz] at hmain
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hmain
  have hright := hfr φ hφ hc hs
  change (∫ x in O, f x * D k x) = -(∫ x in O, r x * φ x) at hright
  change (∫ x in O, ∑ i, ∑ j, a x i j * q k j x * D i x) =
    ∫ x in O, (r x + ∑ i, ∑ j, G i j x) * φ x
  rw [hnew, hsource]
  linarith
theorem ern {O : Set E} {u pi pj q : E → ℝ}
    (i j : Fin d) (hi : aaK i pi u O)
    (hj : aaK j pj u O) (hq : aaK j q pi O) :
    aaK i q pj O := by
  intro φ hφ hc hs
  let Di : E → ℝ := fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)
  let Dj : E → ℝ := fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)
  have hDi : Qf ℝ ∞ Di :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hDj : Qf ℝ ∞ Dj :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h1 := hj Di hDi (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs)
  have h2 := hi Dj hDj (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs)
  have heq : (∫ x in O, u x * fderiv ℝ Di x (EuclideanSpace.single j 1)) =
      ∫ x in O, u x * fderiv ℝ Dj x (EuclideanSpace.single i 1) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => congrArg (u x * ·) (kC4 hφ i j x)
  have h3 := hq φ hφ hc hs
  change (∫ x in O, pj x * Di x) = -(∫ x in O, q x * φ x)
  linarith
open Poincare.Analysis.Sobolev.Euclidean
theorem aewe
    {O : Set E} (hO : IsOpen O) (hOc : Qh (closure O))
    (a : E → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, Qf ℝ ∞ (fun x => a x i j))
    {u f : E → ℝ} (hu : ac4 2 2 u O) (hf : awB 2 f O)
    (heq : ∀ φ : E → ℝ, Qf ℝ ∞ φ → Qd φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i, ∑ j, a x i j * afg 2 j u O x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, f x * φ x)
    (k : Fin d) :
    ∃ F : E → ℝ, MemLp F 2 (volume.restrict O) ∧
      ∀ φ : E → ℝ, Qf ℝ ∞ φ → Qd φ → tsupport φ ⊆ O →
        (∫ x in O, ∑ i, ∑ j, a x i j *
          afg 2 j (afg 2 k u O) O x *
          fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, F x * φ x := by
  let p (j : Fin d) := afg 2 j u O
  let q (i j : Fin d) := afg 2 j (p i) O
  have hp (j : Fin d) : awB 2 (p j) O := (hu.bO8 j).aDZ
  have hq (i j : Fin d) : MemLp (q i j) 2 (volume.restrict O) :=
    aXW (hp i) j
  have hw (i j : Fin d) : aaK i (q i j) (p j) O :=
    ern i j
      (aMo hu.aDZ i)
      (aMo hu.aDZ j)
      (aMo (hp i) j)
  exact ⟨_, nFE hO hOc a ha k
    (fun j => (hp j).1) hq hw hf.1 (aXW hf k)
    (aMo hf k) heq⟩
end Poincare.Analysis.Sobolev.aPG
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal
namespace Poincare.Analysis.Sobolev
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem aete
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {u : ℕ → E → ℝ}
    (eGm : ∀ n, Qf ℝ (⊤ : ℕ∞) (u n))
    {S : ℝ}
    (gi3 : ∀ n,
      eLpNorm (fun x => ‖fderiv ℝ (u n) x‖) p volume ≤ ENNReal.ofReal S) :
    ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ h : E,
      ‖h‖ < δ →
      eLpNorm (fun x => u n (x - h) - u n x) p volume ≤ ENNReal.ofReal ε := by
  intro ε hε
  let C : ℝ := max S 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hSC : S ≤ C := (le_max_left S 0).trans (by dsimp [C]; linarith)
  refine ⟨ε / C, div_pos hε hC, fun n h hh => ?_⟩
  have aXZ :=
    ji4 hp_one hp_top (eGm n) h
  have hsym :
      eLpNorm (fun x => u n (x - h) - u n x) p volume =
        eLpNorm (fun x => u n x - u n (x - h)) p volume :=
    eLpNorm_sub_comm (fun x => u n (x - h)) (u n) p volume
  rw [hsym]
  calc
    _ ≤ ENNReal.ofReal ‖h‖ *
        eLpNorm (fun x => ‖fderiv ℝ (u n) x‖) p volume := aXZ
    _ ≤ ENNReal.ofReal ‖h‖ * ENNReal.ofReal C :=
      mul_le_mul' le_rfl ((gi3 n).trans (ENNReal.ofReal_le_ofReal hSC))
    _ = ENNReal.ofReal (‖h‖ * C) := (ENNReal.ofReal_mul (norm_nonneg h)).symm
    _ ≤ ENNReal.ofReal ε :=
      ENNReal.ofReal_le_ofReal ((lt_div_iff₀ hC).mp hh).le
theorem aetf
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {K : Set E} (hK : Qh K)
    {u : ℕ → E → ℝ}
    (eGm : ∀ n, Qf ℝ (⊤ : ℕ∞) (u n))
    (gi4 : ∀ n, tsupport (u n) ⊆ K)
    {R S : ℝ}
    (jbt : ∀ n, eLpNorm (u n) p volume ≤ ENNReal.ofReal R)
    (gi3 : ∀ n,
      eLpNorm (fun x => ‖fderiv ℝ (u n) x‖) p volume ≤ ENNReal.ofReal S) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ (v : E → ℝ),
      MemLp v p volume ∧
      Tendsto (fun k => eLpNorm (fun x => u (φ k) x - v x) p volume)
        atTop (𝓝 0) := by
  have hu_mem : ∀ n, MemLp (u n) p volume := fun n =>
    (eGm n).continuous.memLp_of_hasCompactSupport
      (hK.of_isClosed_subset (isClosed_tsupport _) (gi4 n))
  apply aetg hp_one hp_top hK hu_mem
    (fun n x hx => image_eq_zero_of_notMem_tsupport fun h => hx (gi4 n h))
    jbt
  exact aete hp_one hp_top eGm gi3
theorem aeth
    {K : Set E} (hK : Qh K)
    {u : ℕ → E → ℝ}
    (eGm : ∀ n, Qf ℝ (⊤ : ℕ∞) (u n))
    (gi4 : ∀ n, tsupport (u n) ⊆ K)
    {R S : ℝ}
    (jbt : ∀ n, ∫ x, u n x ^ 2 ≤ R)
    (gi3 : ∀ n, ∫ x, ‖fderiv ℝ (u n) x‖ ^ 2 ≤ S) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ (v : E → ℝ),
      MemLp v 2 volume ∧
      Tendsto (fun k => eLpNorm (fun x => u (φ k) x - v x) 2 volume)
        atTop (𝓝 0) := by
  have cxI : ∀ n, Qd (u n) := fun n =>
    hK.of_isClosed_subset (isClosed_tsupport _) (gi4 n)
  have hu_mem : ∀ n, MemLp (u n) 2 volume := fun n =>
    (eGm n).continuous.memLp_of_hasCompactSupport (cxI n)
  have hd_mem : ∀ n, MemLp (fun x => ‖fderiv ℝ (u n) x‖) 2 volume := fun n =>
    ((eGm n).continuous_fderiv (by simp)).norm.memLp_of_hasCompactSupport
      ((cxI n).fderiv ℝ).norm
  exact aetf (by norm_num) (by norm_num)
    hK eGm gi4
    (fun n => i9Z (hu_mem n) (jbt n))
    (fun n => i9Z (hd_mem n) (gi3 n))
theorem tno
    {K : Set E} (hK : Qh K)
    {u : ℕ → E → ℝ}
    (eGm : ∀ n, Qf ℝ (⊤ : ℕ∞) (u n))
    (gi4 : ∀ n, tsupport (u n) ⊆ K)
    (hu_mem : ∀ n, MemLp (u n) 2 volume)
    {R S : ℝ}
    (jbt : ∀ n, ∫ x, u n x ^ 2 ≤ R)
    (gi3 : ∀ n, ∫ x, ‖fderiv ℝ (u n) x‖ ^ 2 ≤ S) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      CauchySeq (fun k => (hu_mem (φ k)).toLp (u (φ k))) := by
  obtain ⟨φ, hφ, v, hv, hconv⟩ :=
    aeth hK eGm gi4
      jbt gi3
  refine ⟨φ, hφ, ?_⟩
  apply Filter.Tendsto.cauchySeq (x := hv.toLp v)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have c68 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
  simpa only [Function.comp_def, ENNReal.toReal_zero, ← MemLp.toLp_sub,
    Lp.norm_toLp, Pi.sub_def] using c68
end Poincare.Analysis.Sobolev
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal NNReal Convolution
namespace Poincare.Analysis.Spectral.Counting
open Poincare.Analysis.Sobolev
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
end Poincare.Analysis.Spectral.Counting
end
end
section
namespace Poincare.Alexandrov
theorem bsn.nPx
    {X : Type*} [Qw X] (hX : bsn X) {p y z q : X}
    (ht : 0 < dist y z) (hs : 0 < dist z q)
    (aAb : dist y q = dist y z + dist z q) :
    Real.cosh (dist p y) * Real.sinh (dist z q) +
      Real.cosh (dist p q) * Real.sinh (dist y z) ≤
        Real.cosh (dist p z) * Real.sinh (dist y q) := by
  by_cases hpz : p = z
  · subst p
    rw [dist_self, Real.cosh_zero, one_mul, aAb, Real.sinh_add, dist_comm z y]
    ring_nf
    exact le_rfl
  have ha : 0 < dist z p := dist_pos.mpr (Ne.symm hpz)
  have htz : 0 < dist z y := by simpa only [dist_comm z y] using ht
  have nPz : dist y q = dist z y + dist z q := by
    simpa only [dist_comm z y] using aAb
  have hangle := hX.sAV hpz htz hs nPz
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (g7l (dist z p) (dist z y) (dist p y))
    (show Real.pi - aLG (dist z p) (dist z q) (dist p q) ≤ Real.pi by
      linarith only [g7l (dist z p) (dist z q) (dist p q)]) hangle
  rw [Real.cos_pi_sub,
    g7m ha htz dist_nonneg
      (by simpa only [dist_comm p z, dist_comm y z] using abs_dist_sub_le p y z)
      (by simpa only [dist_comm p z] using dist_triangle p z y),
    g7m ha hs dist_nonneg
      (by simpa only [dist_comm p z, dist_comm q z] using abs_dist_sub_le p q z)
      (by simpa only [dist_comm p z] using dist_triangle p z q)] at hcos
  have hden : 0 < Real.sinh (dist z p) * Real.sinh (dist z y) * Real.sinh (dist z q) :=
    mul_pos (mul_pos (Real.sinh_pos_iff.mpr ha) (Real.sinh_pos_iff.mpr htz))
      (Real.sinh_pos_iff.mpr hs)
  have hmul := mul_le_mul_of_nonneg_right hcos hden.le
  have hap : Real.sinh (dist z p) ≠ 0 := (Real.sinh_pos_iff.mpr ha).ne'
  have hty : Real.sinh (dist z y) ≠ 0 := (Real.sinh_pos_iff.mpr htz).ne'
  have hsq : Real.sinh (dist z q) ≠ 0 := (Real.sinh_pos_iff.mpr hs).ne'
  field_simp [hap, hty, hsq] at hmul
  rw [nPz, Real.sinh_add, dist_comm p z]
  rw [dist_comm y z]
  nlinarith only [hmul]
end Poincare.Alexandrov
end
section
noncomputable section
open Set
namespace Poincare.Alexandrov
variable {X : Type*} [Qw X] {α : ℝ} {N : ℕ}
theorem bdk.card_le
    (h : bdk X α N) (p : X) (s : Finset X)
    (hp : p ∉ s)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      α < aLG (dist p x) (dist p y) (dist x y)) : s.card ≤ N := by
  classical
  let e := (Fintype.equivFin s).symm
  have hcard := h (Fintype.card s) p (fun i => (e i : X))
    (fun i heq => hp (heq ▸ (e i).property)) (fun i j hij =>
      hs _ (e i).property _ (e j).property (fun heq =>
        hij (e.injective (Subtype.ext heq))))
  simpa only [Fintype.card_coe] using hcard
theorem bdk.sAn
    (h : bdk X α N) (p : X) :
    ∃ s : Finset X, s.card ≤ N ∧ p ∉ s ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        α < aLG (dist p x) (dist p y) (dist x y)) ∧
      ∀ y : X, y ≠ p → y ∈ s ∨
        ∃ q ∈ s, aLG (dist p y) (dist p q) (dist y q) ≤ α := by
  classical
  let S : Set (Finset X) := {s | p ∉ s ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
    α < aLG (dist p x) (dist p y) (dist x y)}
  have hfinite : (Finset.card '' S).Finite := by
    apply (Finset.range (N + 1)).finite_toSet.subset
    rintro _ ⟨s, hs, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h.card_le p s hs.1 hs.2))
  have hempty : (∅ : Finset X) ∈ S := by simp [S]
  obtain ⟨s, hs, hmax⟩ := hfinite.exists_maximalFor' Finset.card S ⟨∅, hempty⟩
  refine ⟨s, h.card_le p s hs.1 hs.2, hs.1, hs.2, ?_⟩
  intro y hyp
  by_cases hys : y ∈ s
  · exact Or.inl hys
  right
  by_contra hnone
  have hsep (q : X) (hq : q ∈ s) :
      α < aLG (dist p y) (dist p q) (dist y q) := by
    exact lt_of_not_ge (fun hle => hnone ⟨q, hq, hle⟩)
  have bVI : insert y s ∈ S := by
    refine ⟨?_, ?_⟩
    · simpa only [Finset.mem_insert, not_or] using And.intro hyp.symm hs.1
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · exact hsep b hb'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · simpa only [jfy, dist_comm] using hsep a ha'
        · exact hs.2 a ha' b hb' hab
  have hle := hmax bVI (Finset.card_le_card (Finset.subset_insert y s))
  rw [Finset.card_insert_of_notMem hys] at hle
  omega
theorem bdk.sAf
    (h : bdk X α N) (hα : 0 ≤ α) (p : X) :
    ∃ s : Finset X, s.card ≤ N ∧ p ∉ s ∧
      ∀ y : X, y ≠ p →
        ∃ q ∈ s, aLG (dist p y) (dist p q) (dist y q) ≤ α := by
  obtain ⟨s, hcard, hp, _, hcover⟩ := h.sAn p
  refine ⟨s, hcard, hp, ?_⟩
  intro y hyp
  rcases hcover y hyp with hy | hy
  · refine ⟨y, hy, ?_⟩
    simpa only [dist_self, kH3 (dist_pos.mpr hyp.symm)] using hα
  · exact hy
end Poincare.Alexandrov
end
end
section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric Complex
open scoped ContDiff Topology
namespace PoincareMT
private theorem utS {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}) := by
  let K := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
  let U := ball (0 : aW) r ∩ {z | 0 < z 1}
  have hK : Convex ℝ K := (convex_closedBall _ _).inter
    ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hU : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
  have hUK : U ⊆ K := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z 1 from hz.2).le⟩
  apply uniqueDiffOn_convex hK
  let z := (r / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hz : z ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      change ‖(r / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ < r
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr), PiLp.norm_single,
        Real.norm_eq_abs, abs_one, mul_one]
      exact half_lt_self hr
    · change 0 < z 1
      simpa only [z, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul,
        mul_one] using half_pos hr
  exact ⟨z, mem_interior_iff_mem_nhds.mpr (mem_of_superset (hU.mem_nhds hz) hUK)⟩
theorem utw {N : ℕ} {R : ℝ} (hR : 0 < R)
    (u : aW → Qa ℝ (Fin N))
    (hc : Qk u (closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}))
    (hsmooth : Qg ℝ 1 u (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (G : aW → Qa ℝ (Fin N) →L[ℝ] Qa ℝ (Fin N) →L[ℝ] ℝ)
    (hG : Qk G (closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}))
    (hsymm : ∀ z ∈ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1},
      ∀ v w, G z v w = G z w v)
    (hpos : ∀ z ∈ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1},
      ∀ v : Qa ℝ (Fin N), v ≠ 0 → 0 < G z v v)
    (aD2 : ∀ z ∈ ball (0 : aW) R ∩ {z | 0 < z 1},
      G z (fderiv ℝ u z (EuclideanSpace.single 0 1))
          (fderiv ℝ u z (EuclideanSpace.single 0 1)) =
        G z (fderiv ℝ u z (EuclideanSpace.single 1 1))
          (fderiv ℝ u z (EuclideanSpace.single 1 1)) ∧
      G z (fderiv ℝ u z (EuclideanSpace.single 0 1))
        (fderiv ℝ u z (EuclideanSpace.single 1 1)) = 0)
    (j : Fin N)
    (a95 : Qg ℝ 1 (b0M j ∘ u)
      (closedBall (0 : aW) R ∩ {z | 0 ≤ z 1})) :
    Qg ℝ 1 u (closedBall (0 : aW) (R / 4) ∩ {z | 0 ≤ z 1}) := by
  let Y := b0M j ∘ u
  let K := closedBall (0 : aW) R ∩ {z : aW | 0 ≤ z 1}
  let U := ball (0 : aW) R ∩ {z : aW | 0 < z 1}
  have hUK : U ⊆ K := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z 1 from hz.2).le⟩
  have hU : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
  have hDY : Qk (fderivWithin ℝ Y K) K :=
    a95.continuousOn_fderivWithin (utS hR) le_rfl
  let T := fun z a => (fderivWithin ℝ Y K z (EuclideanSpace.single 0 1) a : ℂ) -
    I * (fderivWithin ℝ Y K z (EuclideanSpace.single 1 1) a : ℂ)
  have hT : Qk T K := by
    apply continuousOn_pi.mpr
    intro a
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp_continuousOn
      (hDY.clm_apply (continuousOn_const (c := EuclideanSpace.single 0 1)))
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp_continuousOn
      (hDY.clm_apply (continuousOn_const (c := EuclideanSpace.single 1 1)))
    exact (continuous_ofReal.comp_continuousOn h0).sub
      (continuousOn_const.mul (continuous_ofReal.comp_continuousOn h1))
  have hTeq (z : aW) (hz : z ∈ U) (a : Fin N) (haj : a ≠ j) :
      T z a = (fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ 0) a : ℂ) -
        I * (fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ 1) a : ℂ) := by
    have hn : K ∈ 𝓝 z := mem_of_superset (hU.mem_nhds hz) hUK
    have hd := lad j
      ((hsmooth.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    simp only [T, Y, fderivWithin_of_mem_nhds hn, hd,
      ContinuousLinearMap.comp_apply, guP, if_neg haj,
      EuclideanSpace.basisFun_apply]
  obtain ⟨D, hD, b90⟩ := h8h.k46 hR u hsmooth G
    hG hsymm hpos
    (by simpa only [EuclideanSpace.basisFun_apply] using fun z hz => (aD2 z hz).1)
    (by simpa only [EuclideanSpace.basisFun_apply] using fun z hz => (aD2 z hz).2)
    j T hT hTeq
  exact h8h.k4z hR u hc hsmooth D hD b90
end PoincareMT
end
end
section
noncomputable section
open Set
open scoped Topology ENNReal NNReal
namespace PoincareMT
theorem uQR
    {X : Type*} [Qw X] {K : Set X} {γ τ : ℝ → X} {L a b : ℝ}
    (hL : 0 ≤ L) (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) (hab : a ≤ b)
    (hc : Qk γ (Icc 0 L)) (hunit : HasUnitSpeedOn γ (Icc 0 L))
    (abP : MapsTo γ (Icc 0 L) K) (hτc : Qk τ (Icc a b))
    (hτa : τ a = γ a) (hτb : τ b = γ b) (dQr : MapsTo τ (Icc a b) K) :
    ∃ σ : ℝ → X, Qk σ (Icc 0 L) ∧ σ 0 = γ 0 ∧ σ L = γ L ∧
      MapsTo σ (Icc 0 L) K ∧
      eVariationOn σ (Icc 0 L) =
        ENNReal.ofReal a + eVariationOn τ (Icc a b) + ENNReal.ofReal (L - b) := by
  classical
  let σ : ℝ → X := (Icc a b).piecewise τ γ
  have hleft : EqOn σ γ (Icc 0 a) := by
    intro t ht
    by_cases h : t ∈ Icc a b
    · have hta : t = a := le_antisymm ht.2 h.1
      simp [σ, hta, hab, hτa]
    · simp [σ, h]
  have agG : EqOn σ τ (Icc a b) := by
    intro t ht
    simp [σ, ht]
  have hright : EqOn σ γ (Icc b L) := by
    intro t ht
    by_cases h : t ∈ Icc a b
    · have htb : t = b := le_antisymm h.2 ht.1
      simp [σ, htb, hab, hτb]
    · simp [σ, h]
  have hσc : Qk σ (Icc 0 L) := by
    apply ContinuousOn.piecewise _ _ (hc.mono inter_subset_left)
    · intro t ht
      have ht' := ht.2
      rw [frontier_Icc hab, mem_insert_iff, mem_singleton_iff] at ht'
      rcases ht' with rfl | rfl
      · exact hτa
      · exact hτb
    · simpa only [isClosed_Icc.closure_eq] using hτc.mono
        (inter_subset_right : Icc 0 L ∩ Icc a b ⊆ Icc a b)
  refine ⟨σ, hσc, hleft ⟨le_rfl, ha.1⟩, hright ⟨hb.2, le_rfl⟩, ?_, ?_⟩
  · intro t ht
    by_cases h : t ∈ Icc a b
    · simpa [σ, h] using dQr h
    · simpa [σ, h] using abP ht
  · have hva : eVariationOn σ (Icc 0 a) = ENNReal.ofReal a := by
      rw [eVariationOn.eq_of_eqOn hleft]
      have h := hunit (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl, hL⟩) ha
      have hi : Icc 0 L ∩ Icc 0 a = Icc 0 a :=
        inter_eq_right.mpr (Icc_subset_Icc le_rfl ha.2)
      simpa only [hi, NNReal.coe_one, one_mul, sub_zero] using h
    have hvb : eVariationOn σ (Icc b L) = ENNReal.ofReal (L - b) := by
      rw [eVariationOn.eq_of_eqOn hright]
      have h := hunit hb (show L ∈ Icc 0 L from ⟨hL, le_rfl⟩)
      have hi : Icc 0 L ∩ Icc b L = Icc b L :=
        inter_eq_right.mpr (Icc_subset_Icc hb.1 le_rfl)
      simpa only [hi, NNReal.coe_one, one_mul] using h
    have fO := eVariationOn.Icc_add_Icc σ (s := univ) ha.1 hab (mem_univ a)
    have kJ := eVariationOn.Icc_add_Icc σ (s := univ) hb.1 hb.2 (mem_univ b)
    simp only [univ_inter, hva, eVariationOn.eq_of_eqOn agG] at fO
    simpa only [univ_inter, ← fO, hvb] using kJ.symm
theorem uQS
    {X : Type*} [Qw X] {K : Set X} {γ : ℝ → X} {L : ℝ}
    (hL : 0 ≤ L) (hc : Qk γ (Icc 0 L))
    (hunit : HasUnitSpeedOn γ (Icc 0 L)) (abP : MapsTo γ (Icc 0 L) K)
    (hmin : ∀ τ : ℝ → X, Qk τ (Icc 0 1) →
      τ 0 = γ 0 → τ 1 = γ L → MapsTo τ (Icc 0 1) K →
      ENNReal.ofReal L ≤ eVariationOn τ (Icc 0 1))
    {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) (hab : a ≤ b)
    {τ : ℝ → X} (hτc : Qk τ (Icc a b))
    (hτa : τ a = γ a) (hτb : τ b = γ b) (dQr : MapsTo τ (Icc a b) K) :
    ENNReal.ofReal (b - a) ≤ eVariationOn τ (Icc a b) := by
  obtain ⟨σ, hσc, hσ0, hσL, lc4, uQT⟩ :=
    uQR hL ha hb hab hc hunit abP hτc hτa hτb dQr
  have jg : MapsTo (fun t : ℝ => L * t) (Icc 0 1) (Icc 0 L) := by
    intro t ht
    exact ⟨mul_nonneg hL ht.1, by simpa using mul_le_mul_of_nonneg_left ht.2 hL⟩
  have hmin' := hmin (fun t => σ (L * t))
    (hσc.comp (continuous_const.mul continuous_id).continuousOn jg)
    (by simpa only [mul_zero] using hσ0) (by simpa only [mul_one] using hσL)
    (lc4.comp jg)
  rw [oEx σ hL, uQT] at hmin'
  have hsplit : ENNReal.ofReal L = ENNReal.ofReal a +
      ENNReal.ofReal (b - a) + ENNReal.ofReal (L - b) := by
    rw [← ENNReal.ofReal_add ha.1 (sub_nonneg.mpr hab),
      ← ENNReal.ofReal_add (by linarith [hb.1]) (sub_nonneg.mpr hb.2)]
    congr 1
    ring
  rw [hsplit, ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top,
    ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top] at hmin'
  exact hmin'
theorem uJF
    {X : Type*} [Qw X] {K : Set X} {γ : ℝ → X} {L : ℝ}
    (hL : 0 ≤ L) (hc : Qk γ (Icc 0 L))
    (hunit : HasUnitSpeedOn γ (Icc 0 L)) (abP : MapsTo γ (Icc 0 L) K)
    (hmin : ∀ τ : ℝ → X, Qk τ (Icc 0 1) →
      τ 0 = γ 0 → τ 1 = γ L → MapsTo τ (Icc 0 1) K →
      ENNReal.ofReal L ≤ eVariationOn τ (Icc 0 1))
    {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) (hab : a ≤ b)
    {τ : ℝ → X} (hτc : Qk τ (Icc 0 1))
    (hτa : τ 0 = γ a) (hτb : τ 1 = γ b) (dQr : MapsTo τ (Icc 0 1) K) :
    ENNReal.ofReal (b - a) ≤ eVariationOn τ (Icc 0 1) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hd : 0 < b - a := sub_pos.mpr hab'
  let f : ℝ → ℝ := fun t => (t - a) / (b - a)
  have hfc : Qo f := (continuous_id.sub continuous_const).div_const _
  have hfm : MonotoneOn f (Icc a b) := by
    intro s _ t _ hst
    exact div_le_div_of_nonneg_right (sub_le_sub_right hst a) hd.le
  have hf0 : f a = 0 := by simp [f]
  have hf1 : f b = 1 := by simp [f, hd.ne']
  have aNM : f '' Icc a b = Icc 0 1 := by
    simpa only [hf0, hf1] using hfc.continuousOn.image_Icc_of_monotoneOn hab hfm
  have aEP : MapsTo f (Icc a b) (Icc 0 1) := by
    rw [← aNM]
    exact mapsTo_image _ _
  have h := uQS hL hc hunit abP hmin ha hb hab
    (hτc.comp hfc.continuousOn aEP) (by simpa only [Function.comp_apply, hf0] using hτa)
    (by simpa only [Function.comp_apply, hf1] using hτb) (dQr.comp aEP)
  change ENNReal.ofReal (b - a) ≤ eVariationOn (τ ∘ f) (Icc a b) at h
  rwa [eVariationOn.comp_eq_of_monotoneOn τ f hfm, aNM] at h
end PoincareMT
end
end
section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace PoincareMT.M64.aES
open Poincare.Analysis.Sobolev
open Weak Euclidean bgM
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {n : ℕ}
local notation "Target" => EuclideanSpace ℝ (Fin n)
local instance : Qe (Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qm ℝ (Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance : Qe (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qm ℝ (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
def cz6 (B : Target → Target →L[ℝ] Target →L[ℝ] ℝ)
    (u : Plane → Target) (V : Fin 2 → Plane → Target) : Plane → ℝ :=
  fun z => ∑ i, B (u z) (V i z) (V i z)
def dAy (B : Target → Target →L[ℝ] Target →L[ℝ] ℝ)
    (u : Plane → Target) (V : Fin 2 → Plane → Target)
    (W : Fin 2 → Fin 2 → Plane → Target) (a : Fin 2) : Plane → ℝ :=
  fun z => ∑ i, (fderiv ℝ B (u z) (V a z) (V i z) (V i z) +
    B (u z) (W a i z) (V i z) + B (u z) (V i z) (W a i z))
private theorem uzJ
    {B : Target → Target →L[ℝ] Target →L[ℝ] ℝ}
    {u v : Plane → Target} {z : Plane}
    (hB : Qy ℝ B (u z))
    (hu : Qy ℝ u z) (hv : Qy ℝ v z) (a : Plane) :
    fderiv ℝ (fun p => B (u p) (v p) (v p)) z a =
      fderiv ℝ B (u z) (fderiv ℝ u z a) (v z) (v z) +
        B (u z) (fderiv ℝ v z a) (v z) + B (u z) (v z) (fderiv ℝ v z a) := by
  have h := ((hB.hasFDerivAt.comp z hu.hasFDerivAt).clm_apply
    hv.hasFDerivAt).clm_apply hv.hasFDerivAt
  simp only [Function.comp_def] at h
  rw [h.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  ring
theorem uzK
    {B : Target → Target →L[ℝ] Target →L[ℝ] ℝ}
    {u : Plane → Target} {V : Fin 2 → Plane → Target}
    {W : Fin 2 → Fin 2 → Plane → Target} {z : Plane} (a : Fin 2)
    (hB : Qy ℝ B (u z)) (hu : Qy ℝ u z)
    (hV : ∀ i, Qy ℝ (V i) z)
    (hdu : fderiv ℝ u z (EuclideanSpace.single a 1) = V a z)
    (hdV : ∀ i, fderiv ℝ (V i) z (EuclideanSpace.single a 1) = W a i z) :
    fderiv ℝ (cz6 B u V) z (EuclideanSpace.single a 1) =
      dAy B u V W a z := by
  have hd (i : Fin 2) : Qy ℝ
      (fun p => B (u p) (V i p) (V i p)) z :=
    (((hB.comp z hu).clm_apply (hV i)).clm_apply (hV i))
  change fderiv ℝ (fun p : Plane => ∑ i : Fin 2, B (u p) (V i p) (V i p)) z
    (EuclideanSpace.single a 1) = _
  rw [fderiv_fun_sum (fun i _ => hd i)]
  simp only [sum_apply, dAy]
  apply Finset.sum_congr rfl
  intro i _
  rw [uzJ hB hu (hV i), hdu, hdV i]
private theorem uzL
    {B : Target → Target →L[ℝ] Target →L[ℝ] ℝ}
    {u : Plane → Target} {V : Fin 2 → Plane → Target}
    {W : Fin 2 → Fin 2 → Plane → Target} {mu : Measure Plane}
    [IsFiniteMeasure mu]
    (hB : MemLp (fun z => B (u z)) ⊤ mu)
    (hDB : MemLp (fun z => fderiv ℝ B (u z)) ⊤ mu)
    (hV : ∀ i, MemLp (V i) ⊤ mu) (hW : ∀ a i, MemLp (W a i) 2 mu) :
    MemLp (cz6 B u V) 2 mu ∧
      ∀ a, MemLp (dAy B u V W a) 2 mu := by
  have hBV (i : Fin 2) : MemLp (fun z => B (u z) (V i z)) ⊤ mu :=
    (ContinuousLinearMap.apply ℝ (Target →L[ℝ] ℝ) («E» := Target)).memLp_of_bilin
      (p := ⊤) (q := ⊤) ⊤ (hV i) hB
  have hterm (i : Fin 2) : MemLp (fun z => B (u z) (V i z) (V i z)) 2 mu :=
    ((ContinuousLinearMap.apply ℝ ℝ («E» := Target)).memLp_of_bilin
      (p := ⊤) (q := ⊤) ⊤ (hV i) (hBV i)).mono_exponent le_top
  refine ⟨memLp_finsetSum _ (fun i _ => hterm i), ?_⟩
  intro a
  apply memLp_finsetSum
  intro i _
  have uzM : MemLp (fun z => fderiv ℝ B (u z) (V a z)) ⊤ mu :=
    (ContinuousLinearMap.apply ℝ (Target →L[ℝ] Target →L[ℝ] ℝ)
      («E» := Target)).memLp_of_bilin (p := ⊤) (q := ⊤) ⊤ (hV a) hDB
  have uzN : MemLp (fun z => fderiv ℝ B (u z) (V a z) (V i z)) ⊤ mu :=
    (ContinuousLinearMap.apply ℝ (Target →L[ℝ] ℝ) («E» := Target)).memLp_of_bilin
      (p := ⊤) (q := ⊤) ⊤ (hV i) uzM
  have h0 : MemLp (fun z => fderiv ℝ B (u z) (V a z) (V i z) (V i z)) 2 mu :=
    ((ContinuousLinearMap.apply ℝ ℝ («E» := Target)).memLp_of_bilin
      (p := ⊤) (q := ⊤) ⊤ (hV i) uzN).mono_exponent le_top
  have hBW : MemLp (fun z => B (u z) (W a i z)) 2 mu :=
    (ContinuousLinearMap.apply ℝ (Target →L[ℝ] ℝ) («E» := Target)).memLp_of_bilin
      (p := 2) (q := ⊤) 2 (hW a i) hB
  have h1 : MemLp (fun z => B (u z) (W a i z) (V i z)) 2 mu :=
    (ContinuousLinearMap.apply ℝ ℝ («E» := Target)).memLp_of_bilin
      (p := ⊤) (q := 2) 2 (hV i) hBW
  have h2 : MemLp (fun z => B (u z) (V i z) (W a i z)) 2 mu :=
    (ContinuousLinearMap.apply ℝ ℝ («E» := Target)).memLp_of_bilin
      (p := 2) (q := ⊤) 2 (hW a i) (hBV i)
  exact (h0.add h1).add h2
theorem oCw
    {U : Set Plane} {T : Set Target} (hU : IsOpen U)
    (hfinite : volume U < ⊤) (hT : IsOpen T)
    {B : Target → Target →L[ℝ] Target →L[ℝ] ℝ}
    {u : Plane → Target} {V : Fin 2 → Plane → Target}
    {W : Fin 2 → Fin 2 → Plane → Target}
    (hB : Qg ℝ 1 B T) (hu : Qg ℝ 1 u U)
    (hV : ∀ i, Qg ℝ 1 (V i) U) (huT : MapsTo u U T)
    (hdu : ∀ a z, z ∈ U → fderiv ℝ u z (EuclideanSpace.single a 1) = V a z)
    (hdV : ∀ a i z, z ∈ U →
      fderiv ℝ (V i) z (EuclideanSpace.single a 1) = W a i z)
    {C0 C1 A : ℝ} (hBb : ∀ z ∈ U, ‖B (u z)‖ ≤ C0)
    (d6I : ∀ z ∈ U, ‖fderiv ℝ B (u z)‖ ≤ C1)
    (hVb : ∀ i z, z ∈ U → ‖V i z‖ ≤ A)
    (hW : ∀ a i, MemLp (W a i) 2 (volume.restrict U)) :
    ac4 1 2 (cz6 B u V) U ∧
      ∀ a, MemLp (dAy B u V W a) 2 (volume.restrict U) ∧
        aaK a (dAy B u V W a)
          (cz6 B u V) U := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hfinite.ne
  have hBc : Qk (fun z => B (u z)) U := hB.continuousOn.comp hu.continuousOn huT
  have gu9 : Qk (fun z => fderiv ℝ B (u z)) U :=
    (hB.continuousOn_fderiv_of_isOpen hT le_rfl).comp hu.continuousOn huT
  have hBM : MemLp (fun z => B (u z)) ⊤ (volume.restrict U) :=
    memLp_top_of_bound (hBc.aestronglyMeasurable hU.measurableSet) C0 (by
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      exact hBb z hz)
  have lbe : MemLp (fun z => fderiv ℝ B (u z)) ⊤ (volume.restrict U) :=
    memLp_top_of_bound (gu9.aestronglyMeasurable hU.measurableSet) C1 (by
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      exact d6I z hz)
  have hVM (i : Fin 2) : MemLp (V i) ⊤ (volume.restrict U) :=
    memLp_top_of_bound ((hV i).continuousOn.aestronglyMeasurable hU.measurableSet) A (by
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      exact hVb i z hz)
  obtain ⟨hFM, hDM⟩ := uzL hBM lbe hVM hW
  have hFs : Qg ℝ 1 (cz6 B u V) U :=
    ContDiffOn.sum (fun i _ => ((hB.comp hu huT).clm_apply (hV i)).clm_apply (hV i))
  have hD (a : Fin 2) (z : Plane) (hz : z ∈ U) :
      fderiv ℝ (cz6 B u V) z (EuclideanSpace.single a 1) =
        dAy B u V W a z :=
    uzK a
      ((hB.contDiffAt (hT.mem_nhds (huT hz))).differentiableAt one_ne_zero)
      ((hu.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
      (fun i => ((hV i).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
      (hdu a z hz) (fun i => hdV a i z hz)
  have hw (a : Fin 2) : aaK a
      (dAy B u V W a) (cz6 B u V) U := by
    intro phi hp hc hs
    have h := enI hU hFs hp hc hs (EuclideanSpace.single a 1)
    have heq : (∫ z in U, phi z *
        fderiv ℝ (cz6 B u V) z (EuclideanSpace.single a 1)) =
        ∫ z in U, dAy B u V W a z * phi z := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      rw [hD a z hz, mul_comm]
    simp only [smul_eq_mul] at h
    rw [heq] at h
    simp only [mul_comm (fderiv ℝ phi _ _)] at h
    linarith
  refine ⟨ac4.cOY.mpr ⟨hFM, ?_⟩, fun a => ⟨hDM a, hw a⟩⟩
  intro a
  exact ⟨dAy B u V W a, hDM a, hw a⟩
end PoincareMT.M64.aES
end
end
section
open Set MeasureTheory Metric Filter
open scoped Topology
namespace PoincareMT.amO
variable {E : Type*} [Qe E] [Qm ℂ E]
theorem om9 {h : ℂ → E} {δ R B : ℝ}
    (hδ : 0 < δ) (hB : 0 ≤ B) (hh : AEStronglyMeasurable h volume)
    (hs : Function.support h ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ w, ‖h w‖ ≤ B) (z : ℂ) :
    ‖av2 h z - c9C δ h z‖ ≤ 4 * δ * B := by
  have h0 := ep6 hh hs hb z
  have h1 := tUR hδ hh hs hb z
  have hk := tUP hδ z
  have hi : Integrable
      (fun w : ℂ => ((z - w)⁻¹ - bxY δ (z - w)) • h w) := by
    convert! h0.sub h1 using 1
    funext w
    exact sub_smul _ _ _
  have hint : ‖∫ w : ℂ,
      ((z - w)⁻¹ - bxY δ (z - w)) • h w‖ ≤ (4 * Real.pi * δ) * B := by
    calc
      _ ≤ ∫ w : ℂ, ‖((z - w)⁻¹ - bxY δ (z - w)) • h w‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ w : ℂ, ‖(z - w)⁻¹ - bxY δ (z - w)‖ * B := by
        apply integral_mono_ae hi.norm (hk.1.norm.mul_const B)
        filter_upwards with w
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hb w) (norm_nonneg _)
      _ = (∫ w : ℂ, ‖(z - w)⁻¹ - bxY δ (z - w)‖) * B :=
        integral_mul_const B _
      _ ≤ _ := mul_le_mul_of_nonneg_right hk.2 hB
  have heq : av2 h z - c9C δ h z =
      (Real.pi : ℂ)⁻¹ • ∫ w : ℂ,
        ((z - w)⁻¹ - bxY δ (z - w)) • h w := by
    rw [av2, c9C, ← smul_sub, ← integral_sub h0 h1]
    simp only [sub_smul]
  rw [heq, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  calc
    _ ≤ Real.pi⁻¹ * ((4 * Real.pi * δ) * B) :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.pi_pos.le)
    _ = _ := by field_simp
theorem jr5 [Qq E] {h : ℂ → E} {R B : ℝ}
    (hB : 0 ≤ B) (hh : AEStronglyMeasurable h volume)
    (hs : Function.support h ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ w, ‖h w‖ ≤ B) : Qo (av2 h) := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  have k29 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n => 4 * δ n * B) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := (4 : ℝ))).mul k29).mul_const B
  have hu : TendstoUniformly (fun n => c9C (δ n) h)
      (av2 h) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with n hn z
    rw [dist_eq_norm]
    exact (om9 (hδ n) hB hh hs hb z).trans_lt hn
  apply hu.continuous
  exact (Eventually.of_forall fun n =>
    tUS (hδ n) hh hs hb).frequently
end PoincareMT.amO
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Metric Complex
open scoped Topology ContDiff intervalIntegral
namespace PoincareMT.amO
variable {E : Type*} [Qe E] [Qm ℂ E]
theorem h4Y {ψ : ℂ → E} (hs : Qd ψ) :
    Qd (ahO ψ) :=
  (hs.fderiv ℝ).comp_left (ContinuousLinearMap.map_zero bfo)
theorem onb [Qq E] {ψ : ℂ → E}
    (hψ : Qf ℝ 1 ψ) (hs : Qd ψ) :
    Integrable (fun w : ℂ => w⁻¹ • ahO ψ w) ∧
      (∫ w : ℂ, w⁻¹ • ahO ψ w) = -(Real.pi : ℂ) • ψ 0 := by
  refine ⟨fdJ.integrable_smul_right_of_hasCompactSupport
    (eL5 hψ) (h4Y hs), ?_⟩
  obtain ⟨R, hR, hsupport⟩ := hs.isCompact.isBounded.subset_ball_lt 0 (0 : ℂ)
  have hz (w : ℂ) (hw : w ∉ ball (0 : ℂ) R) : ahO ψ w = 0 := by
    change bfo (fderiv ℝ ψ w) = 0
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hw (hsupport h)), map_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := ball (0 : ℂ) R) (fun w hw => by rw [hz w hw, smul_zero])]
  rw [(tVq hψ hR).2]
  have agL (θ : ℝ) : ψ (circleMap 0 R θ) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hlt := mem_ball_zero_iff.mp (hsupport h)
    have hn : ‖circleMap 0 R θ‖ = R := by simp [abs_of_pos hR]
    rw [hn] at hlt
    exact hlt.false
  simp only [agL, intervalIntegral.integral_zero, zero_sub, smul_neg]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp only [RCLike.ofReal_eq_complex_ofReal, ofReal_mul, ofReal_ofNat, smul_smul]
  module
theorem onc [Qq E] {h : ℂ → E}
    (hh : Qf ℝ 1 h) (hs : Qd h) (z : ℂ) :
    av2 (ahO h) z = h z := by
  let ψ := fun w : ℂ => h (z - w)
  have hψ : Qf ℝ 1 ψ := hh.comp (contDiff_const.sub contDiff_id)
  have hsψ : Qd ψ := hs.comp_homeomorph (Homeomorph.subLeft z)
  have hd (w : ℂ) : ahO ψ w = -ahO h (z - w) := by
    have hD := (hh.differentiable one_ne_zero (z - w)).hasFDerivAt.comp w
      ((hasFDerivAt_id (𝕜 := ℝ) w).const_sub z)
    change HasFDerivAt ψ _ w at hD
    simp only [ahO, hD.fderiv, bfo, smul_apply, add_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.id_apply, map_neg, smul_neg]
    module
  have gsX := (onb hψ hsψ).2
  simp only [hd, smul_neg, integral_neg, ψ, sub_zero, neg_smul] at gsX
  have hJ : (∫ w : ℂ, w⁻¹ • ahO h (z - w)) = (Real.pi : ℂ) • h z :=
    neg_injective gsX
  have apo : (∫ w : ℂ, w⁻¹ • ahO h (z - w)) =
      ∫ w : ℂ, (z - w)⁻¹ • ahO h w := by
    simpa only [sub_sub_cancel] using integral_sub_left_eq_self
      (fun w : ℂ => (z - w)⁻¹ • ahO h w) volume z
  rw [av2, ← apo, hJ, smul_smul,
    inv_mul_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero), one_smul]
theorem om2 [Qq E] {h : ℂ → E}
    (hh : Qf ℝ 1 h) (hs : Qd h) (z : ℂ) :
    ahO (av2 h) z = h z := by
  have hi (v : ℂ) : Integrable (fun w : ℂ => (z - w)⁻¹ • fderiv ℝ h w v) :=
    ona
      ((hh.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hs.fderiv_apply ℝ v) z
  have hint : (∫ w : ℂ, (z - w)⁻¹ • ahO h w) =
      (2 : ℂ)⁻¹ • ((∫ w : ℂ, (z - w)⁻¹ • fderiv ℝ h w 1) +
        I • (∫ w : ℂ, (z - w)⁻¹ • fderiv ℝ h w I)) := by
    calc
      _ = ∫ w : ℂ, (2 : ℂ)⁻¹ • ((z - w)⁻¹ • fderiv ℝ h w 1 +
          I • ((z - w)⁻¹ • fderiv ℝ h w I)) := by
        apply integral_congr_ae
        apply ae_of_all
        intro w
        simp only [ahO, bfo, smul_apply, add_apply,
          ContinuousLinearMap.apply_apply, smul_add, smul_smul]
        module
      _ = _ := by
        have hI : Integrable (fun w : ℂ => I • ((z - w)⁻¹ • fderiv ℝ h w I)) :=
          (hi I).smul I
        rw [integral_smul, integral_add (hi 1) hI, integral_smul]
  calc
    _ = av2 (ahO h) z := by
      simp only [ahO, bfo, smul_apply, add_apply,
        ContinuousLinearMap.apply_apply, om8 hh hs]
      change (2 : ℂ)⁻¹ • (av2 (fun w => fderiv ℝ h w 1) z +
        I • av2 (fun w => fderiv ℝ h w I) z) = av2 (ahO h) z
      rw [av2, av2, av2, hint]
      simp only [smul_add, smul_smul]
      module
    _ = h z := onc hh hs z
end PoincareMT.amO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped Topology Convolution ContDiff
namespace PoincareMT.amO
variable {E : Type*} [Qe E] [Qm ℝ E] [Qq E]
theorem tUI {h : ℂ → E} {R B : ℝ}
    (hB : 0 ≤ B) (hh : AEStronglyMeasurable h volume)
    (hs : Function.support h ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖h z‖ ≤ B) :
    ∃ f : ℕ → ℂ → E,
      (∀ n, Qf ℝ ∞ (f n)) ∧
      (∀ n, Function.support (f n) ⊆ closedBall (0 : ℂ) (R + 1)) ∧
      (∀ n z, ‖f n z‖ ≤ B) ∧
      ∀ᵐ z ∂volume, Tendsto (fun n => f n z) atTop (𝓝 (h z)) := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  have cX6 (n : ℕ) : δ n ≤ 1 := by
    dsimp only [δ]
    exact div_le_one_of_le₀ (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
      (by positivity)
  let φ (n : ℕ) : ContDiffBump (0 : ℂ) :=
    { rIn := δ n / 3
      rOut := δ n
      rIn_pos := div_pos (hδ n) (by norm_num)
      rIn_lt_rOut := by linarith [hδ n] }
  let f (n : ℕ) : ℂ → E :=
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  have hi : LocallyIntegrable h volume :=
    (gsU hh hs hb).locallyIntegrable
  have hf (n : ℕ) : Qf ℝ ∞ (f n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).contDiff_normed hi
  have hfs (n : ℕ) : Function.support (f n) ⊆ closedBall (0 : ℂ) (R + 1) := by
    intro z hz
    obtain ⟨a, ha, b, hb', hab⟩ :=
      support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hz
    have haδ : ‖a‖ ≤ δ n := by
      rw [(φ n).support_normed_eq] at ha
      exact (mem_ball_zero_iff.mp ha).le
    have hbR : ‖b‖ ≤ R := mem_closedBall_zero_iff.mp (hs hb')
    apply mem_closedBall_zero_iff.mpr
    rw [← hab]
    exact (norm_add_le a b).trans (by linarith [cX6 n])
  have hfb (n : ℕ) (z : ℂ) : ‖f n z‖ ≤ B := by
    have hd := dist_convolution_le (μ := (volume : Measure ℂ))
      (g := h) (x₀ := z) (z₀ := (0 : E)) hB
      ((φ n).support_normed_eq.subset) (φ n).nonneg_normed (φ n).integral_normed hh
      (fun w _ => by simpa only [dist_zero_right] using hb w)
    simpa only [dist_zero_right] using hd
  refine ⟨f, hf, hfs, hfb, ?_⟩
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := φ) (K := 3) ?_ ?_ hi
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · exact Eventually.of_forall fun n => by dsimp only [φ]; linarith
end PoincareMT.amO
end
section
open scoped Manifold ContDiff Bundle
open Set
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qj (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
noncomputable def c9x {g : RiemannianMetric n M}
    (D : aO g) (f : aW → M) (z : aW) : ℝ :=
  let e : Fin 2 → Qb (𝓡 n) (f z) := fun i =>
    mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let G := xZ g f z
  if G.det = 0 then 0
  else Matrix.trace (G⁻¹ * Matrix.of (fun i j => D.e4 (f z) (e i) (e j))) *
    abV g f z
end PoincareMT
end
section
open Set MeasureTheory
open scoped Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT
def h5l {n : ℕ} {M : Type u} [Qc M]
    [Qj (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) : Prop :=
  ∀ (b : M) (u : aW → Qa ℝ (Fin n))
    (V : Fin 2 → aW → Qa ℝ (Fin n)) (center : aW) (radius : ℝ),
    0 < radius →
    MapsTo u (Metric.closedBall center radius) (extChartAt (𝓡 n) b).target →
    Qk u (Metric.closedBall center radius) →
    MemLp u 2 (volume.restrict (Metric.ball center radius)) →
    (∀ i, MemLp (V i) 2 (volume.restrict (Metric.ball center radius))) →
    (∀ (i : Fin 2) (a : Fin n) (φ : aW → ℝ),
      Qf ℝ ∞ φ → Qd φ → tsupport φ ⊆ Metric.ball center radius →
      IntegrableOn (fun z => u z a * fderiv ℝ φ z (EuclideanSpace.single i 1))
        (Metric.ball center radius) ∧
      IntegrableOn (fun z => V i z a * φ z) (Metric.ball center radius) ∧
      (∫ z in Metric.ball center radius,
        u z a * fderiv ℝ φ z (EuclideanSpace.single i 1)) =
        -(∫ z in Metric.ball center radius, V i z a * φ z)) →
    (let G := g.c7 (chartAt (Qa ℝ (Fin n)) b).symm
     ∀ φ : aW → Qa ℝ (Fin n),
      Qf ℝ ∞ φ → Qd φ → tsupport φ ⊆ Metric.ball center radius →
      let density := fun z =>
        (∑ i : Fin 2, fderiv ℝ G (u z) (φ z) (V i z) (V i z)) +
          2 * ∑ i : Fin 2, G (u z) (V i z)
            (fderiv ℝ φ z (EuclideanSpace.single i 1))
      IntegrableOn density (Metric.ball center radius) ∧
        (∫ z in Metric.ball center radius, density z) = 0) →
    ContDiffAt ℝ ∞ u center
end PoincareMT
end
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qj (Qa ℝ (Fin 3)) M] [Qn (𝓡 3) ∞ M] {N : ℕ}
theorem eqk (g : RiemannianMetric 3 M)
    (e : M → Qa ℝ (Fin N)) (he : Qs (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (compact : Qh (univ : Set M)) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ p (v : Qa ℝ (Fin N)),
      c * ‖v‖ ^ 2 ≤ aTv g e p v v ∧
        aTv g e p v v ≤ C * ‖v‖ ^ 2 := by
  let H := aTv g e
  have hH : Qo H := (jsP g e he hinj).continuous
  let S := (univ : Set M) ×ˢ Metric.sphere (0 : Qa ℝ (Fin N)) 1
  have hS : Qh S := compact.prod (isCompact_sphere 0 1)
  have hf : Qk (fun z : M × Qa ℝ (Fin N) => H z.1 z.2 z.2) S :=
    (((hH.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd).continuousOn
  have hpos (z : M × Qa ℝ (Fin N)) (hz : z ∈ S) : 0 < H z.1 z.2 z.2 := by
    apply on7 g e z.1
    have hn := mem_sphere_zero_iff_norm.mp hz.2
    intro heq
    rw [heq, norm_zero] at hn
    norm_num at hn
  obtain ⟨c, hc, dzW⟩ := hS.exists_forall_le' hf hpos
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hf
  refine ⟨c, max 1 B, hc, le_max_left _ _, ?_⟩
  intro p v
  by_cases hv : v = 0
  · simp [hv]
  let w : Qa ℝ (Fin N) := (‖v‖⁻¹ : ℝ) • v
  have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  have hrep : ‖v‖ • w = v := by
    simp only [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have hwS : (p, w) ∈ S := ⟨mem_univ _, mem_sphere_zero_iff_norm.mpr hw⟩
  have hdiag : H p v v = ‖v‖ ^ 2 * H p w w := by
    calc
      _ = H p (‖v‖ • w) (‖v‖ • w) := by rw [hrep]
      _ = _ := by simp only [map_smul, smul_apply, smul_eq_mul]; ring
  constructor
  · change c * ‖v‖ ^ 2 ≤ H p v v
    rw [hdiag, mul_comm c]
    exact mul_le_mul_of_nonneg_left (dzW (p, w) hwS) (sq_nonneg _)
  · change H p v v ≤ max 1 B * ‖v‖ ^ 2
    rw [hdiag, mul_comm (max 1 B)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (le_abs_self (H p w w)).trans ((hB (p, w) hwS).trans (le_max_right _ _))
end PoincareMT
end
section
open Set Metric
open scoped Topology ContDiff Manifold BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qj (Qa ℝ (Fin 3)) M] [Qn (𝓡 3) ∞ M] {N : ℕ}
theorem tXk (e : M → Qa ℝ (Fin N))
    (he : Qs (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qh (univ : Set M)) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ q0 : M,
      ∃ (p : M) (L : Qa ℝ (Fin N) →L[ℝ] Qa ℝ (Fin 3))
        (P : Qa ℝ (Fin 3) → M) (ρ : ℝ),
        0 < ρ ∧ P 0 = p ∧ ‖L‖ ≤ B ∧
        Ql (𝓡 3) (𝓡 3) 1 P (ball 0 (2 * ρ)) ∧
        (∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ,
          ‖fderiv ℝ (e ∘ P) y‖ ≤ B) ∧
        ∀ q : M, dist (e q) (e q0) < δ →
          ‖L (e q - e p)‖ < ρ / 4 ∧ P (L (e q - e p)) = q := by
  classical
  choose L P ρ d K hρ hd hK hP0 hP bfd w7 using
    fun p => tX5 e he hinj hemb p
  have hS : Qh (range e) := by
    simpa only [image_univ] using compact.image he.continuous
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover
    (fun p => ball (e p) (d p / 2)) (fun _ => isOpen_ball) (by
      rintro z ⟨p, rfl⟩
      exact mem_iUnion.mpr ⟨p, by simpa using div_pos (hd p) (by norm_num : (0 : ℝ) < 2)⟩)
  have hcover : range e ⊆ ⋃ p : ↥t, ball (e p) (d p / 2) := by
    intro z hz
    obtain ⟨p, hp, hz⟩ := mem_iUnion₂.mp (ht hz)
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hz⟩
  obtain ⟨δ, hδ, ahJ⟩ := lebesgue_number_lemma_of_metric hS
    (fun p : ↥t => isOpen_ball (x := e p) (ε := d p / 2)) hcover
  let B := 1 + ∑ p ∈ t, (‖L p‖ + K p)
  have hterm (p : M) : 0 ≤ ‖L p‖ + K p := add_nonneg (norm_nonneg _) (hK p).le
  have hB : 0 < B := by
    dsimp only [B]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun p _ => hterm p)
  have hbounds (p : M) (hp : p ∈ t) : ‖L p‖ ≤ B ∧ K p ≤ B := by
    have hsum := Finset.single_le_sum (fun q _ => hterm q) hp
    dsimp only [B]
    constructor <;> linarith [norm_nonneg (L p), hK p]
  refine ⟨δ, B, hδ, hB, fun q0 => ?_⟩
  obtain ⟨p, hball⟩ := ahJ (e q0) (mem_range_self q0)
  refine ⟨p, L p, P p, ρ p, hρ p, hP0 p, (hbounds p p.2).1, hP p, ?_, ?_⟩
  · intro y hy
    exact (bfd p y hy).trans (hbounds p p.2).2
  · intro q hq
    apply w7 p q
    exact (hball hq).trans (by linarith [hd p])
end PoincareMT
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qj (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
theorem onB
    (g h : RiemannianMetric n M) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x (v : Qb (𝓡 n) x), h.inner x v v ≤ C * g.inner x v v)
    (f : aW → M) (z : aW) :
    abV h f z ≤ C * abV g f z := by
  let e : Fin 2 → Qb (𝓡 n) (f z) :=
    fun i => mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hdet : (xZ h f z).det ≤ C ^ 2 * (xZ g f z).det := by
    have hh := ContinuousLinearMap.tWe
      (g.inner (f z)) (h.inner (f z)) (g.symm (f z)) (h.symm (f z)) (g.pos (f z))
      (h.toRiemannianMetric.toCore (f z)).re_inner_nonneg hC (hbound (f z)) (e 0) (e 1)
    change (Matrix.det fun i j => h.inner (f z) (e i) (e j)) ≤
      C ^ 2 * (Matrix.det fun i j => g.inner (f z) (e i) (e j))
    erw [Matrix.det_fin_two, Matrix.det_fin_two]
    simpa only [h.symm (f z) (e 1) (e 0), g.symm (f z) (e 1) (e 0), pow_two] using hh
  have hmax : max 0 (xZ h f z).det ≤ C ^ 2 * max 0 (xZ g f z).det :=
    max_le (mul_nonneg (sq_nonneg _) (le_max_left _ _))
      (hdet.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)))
  calc
    _ ≤ Real.sqrt (C ^ 2 * max 0 (xZ g f z).det) := Real.sqrt_le_sqrt hmax
    _ = C * abV g f z := by
      rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
      rfl
theorem tWf
    (g h : RiemannianMetric n M) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x (v : Qb (𝓡 n) x), h.inner x v v ≤ C * g.inner x v v)
    (f : aW → M) (domain : Set aW)
    (hg : IntegrableOn (abV g f) domain volume)
    (hh : IntegrableOn (abV h f) domain volume) :
    (∫ z in domain, abV h f z) ≤ C * ∫ z in domain, abV g f z := by
  rw [← integral_const_mul]
  exact integral_mono hh (hg.const_mul C)
    (onB g h hC hbound f)
end PoincareMT
end
section
open AddCircle MeasureTheory Filter
open scoped Topology
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
theorem tMp (f g : C(Qp L, ℂ))
    (h : ∀ x : ℝ, Qu (fun y : ℝ => f (y : Qp L)) (g (x : Qp L)) x) :
    ‖bxS f g h‖ ≤ ‖f‖ + ‖g‖ := by
  have hb (a : C(Qp L, ℂ)) :
      (∫ x : Qp L, ‖a x‖ ^ 2 ∂haarAddCircle) ≤ ‖a‖ ^ 2 := by
    have hi : Integrable (fun x => ‖a x‖ ^ 2) haarAddCircle :=
      (a.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ ∫ _x : Qp L, ‖a‖ ^ 2 ∂haarAddCircle :=
        integral_mono hi (integrable_const _) (fun x =>
          pow_le_pow_left₀ (norm_nonneg _) (a.norm_coe_le_norm x) 2)
      _ = _ := by simp
  have he := gsc f g h
  have hs : ‖bxS f g h‖ ^ 2 ≤ (‖f‖ + ‖g‖) ^ 2 := by
    nlinarith [hb f, hb g, mul_nonneg (norm_nonneg f) (norm_nonneg g)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hs
theorem tMq {P : Type*} [Qc P]
    (f g : P → C(Qp L, ℂ)) (hf : Qo f) (hg : Qo g)
    (h : ∀ p (x : ℝ), Qu (fun y : ℝ => f p (y : Qp L))
      (g p (x : Qp L)) x) :
    Qo (fun p => bxS (f p) (g p) (h p)) := by
  apply continuous_iff_continuousAt.mpr
  intro p₀
  have hb (p : P) :
      ‖bxS (f p) (g p) (h p) -
        bxS (f p₀) (g p₀) (h p₀)‖ ≤
      ‖f p - f p₀‖ + ‖g p - g p₀‖ := by
    have hd : ∀ x : ℝ, Qu (fun y : ℝ => (f p - f p₀) (y : Qp L))
        ((g p - g p₀) (x : Qp L)) x := fun x => (h p x).fun_sub (h p₀ x)
    have heq : bxS (f p) (g p) (h p) -
        bxS (f p₀) (g p₀) (h p₀) =
        bxS (f p - f p₀) (g p - g p₀) hd := by
      apply c9e (L := L)
      rw [map_sub, dO2, dO2,
        dO2]
    rw [heq]
    exact tMp _ _ hd
  change Tendsto _ (𝓝 p₀) (𝓝 _)
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]
  apply squeeze_zero (fun _ => norm_nonneg _) hb
  have hc : Continuous (fun p => ‖f p - f p₀‖ + ‖g p - g p₀‖) := by fun_prop
  simpa only [sub_self, norm_zero, add_zero] using hc.tendsto p₀
end PoincareMT.u9
end
section
open AddCircle Set
open scoped ENNReal
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
noncomputable def dl0 : Submodule ℂ (lp (fun _ : ℤ => ℂ) 2) where
  carrier := {u | ∃ g : C(Qp L, ℂ), ∀ x : ℝ, Qu
    (fun y : ℝ => aAw (L := L) 0 0 (by omega) u (y : AddCircle L))
    (g (x : Qp L)) x}
  zero_mem' := by
    refine ⟨0, fun x => ?_⟩
    simpa only [map_zero, ContinuousMap.zero_apply] using hasDerivAt_const x (0 : ℂ)
  add_mem' := by
    rintro u v ⟨g, hg⟩ ⟨h, hh⟩
    refine ⟨g + h, fun x => ?_⟩
    simpa only [map_add, ContinuousMap.add_apply] using (hg x).fun_add (hh x)
  smul_mem' := by
    rintro c u ⟨g, hg⟩
    refine ⟨c • g, fun x => ?_⟩
    simpa only [map_smul, ContinuousMap.smul_apply] using (hg x).fun_const_smul c
theorem oit (n : ℤ) (c : ℂ) :
    aAw (L := L) 0 0 (by omega) (lp.single 2 n c) =
      (c / (Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ)) • fourier n ∧
    ∀ x : ℝ, Qu
      (fun y : ℝ => aAw (L := L) 0 0 (by omega) (lp.single 2 n c) (y : AddCircle L))
      ((Complex.I * ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ)) *
        (c / (Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ)) *
          fourier n (x : Qp L)) x := by
  classical
  have hs := dlU (L := L)
    ⟨aXX L 0 0, (dzk (by omega : 0 ≤ 0)).2⟩
    (lp.single 2 n c)
  have hterm (m : ℤ) :
      (aXX L 0 0 m * (lp.single 2 n c : lp (fun _ : ℤ => ℂ) 2) m) •
        (fourier m : C(Qp L, ℂ)) =
      if m = n then
        (c / (Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ)) • fourier n else 0 := by
    by_cases hm : m = n
    · subst m
      simp only [lp.single_apply_self, aXX, pow_zero, zero_add, pow_one]
      congr 1
      ring
    · simp only [lp.single_apply_ne (E := fun _ : ℤ => ℂ) 2 n c hm,
        mul_zero, zero_smul, if_neg hm]
  change HasSum (fun m : ℤ =>
    (aXX L 0 0 m * (lp.single 2 n c : lp (fun _ : ℤ => ℂ) 2) m) • fourier m)
      (aAw (L := L) 0 0 (by omega) (lp.single 2 n c)) at hs
  simp_rw [hterm] at hs
  have heq := hs.unique (hasSum_ite_eq n
    ((c / (Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ)) • fourier n))
  refine ⟨heq, fun x => ?_⟩
  rw [heq]
  have hd := (hasDerivAt_fourier L n x).fun_const_smul
    (c / (Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ))
  apply hd.congr_deriv
  simp only [smul_eq_mul]
  push_cast
  ring
theorem gsb :
    Dense (dl0 (L := L) : Set (lp (fun _ : ℤ => ℂ) 2)) := by
  have af9 (n : ℤ) (c : ℂ) : lp.single 2 n c ∈ dl0 (L := L) := by
    refine ⟨((Complex.I * ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ)) *
      (c / (Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ))) • fourier n, ?_⟩
    exact (oit n c).2
  intro u
  apply isClosed_closure.mem_of_tendsto (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) u)
  apply Filter.Eventually.of_forall
  intro s
  exact subset_closure ((dl0 (L := L)).sum_mem (fun n _ => af9 n (u n)))
end PoincareMT.u9
end
section
open AddCircle MeasureTheory
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
theorem tIl
    (u : lp (fun _ : ℤ => ℂ) 2) (g : C(Qp L, ℂ))
    (hg : ∀ x : ℝ, Qu
      (fun y : ℝ => aAw (L := L) 1 1 (by omega) u (y : AddCircle L))
      (g (x : Qp L)) x) :
    grR (czt (L := L) 1 (by omega) u) =
      ContinuousMap.toLp 2 haarAddCircle ℂ g := by
  let f := aAw (L := L) 1 1 (by omega) u
  have heq : bxS f g hg =
      czt (L := L) 1 (by omega) u := by
    apply c9e (L := L)
    exact (dO2 f g hg).trans
      (jp9 (L := L) 1 (by omega) u).2.symm
  rw [← heq]
  exact ((k0t (L := L)).2 f g hg).1
end PoincareMT.u9
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff
namespace AddCircle
private abbrev E1 := Qa Real (Fin 1)
private abbrev S1 := Metric.sphere (0 : Qa Real (Fin 2)) 1
def b8J {T : Real} (hT : 0 < T) : Qp T ≃ₜ S1 :=
  (homeomorphCircle hT.ne').trans PoincareMT.dLX.toHomeomorph
@[simp]
theorem nLL {T : Real} (hT : 0 < T) (t : Real) :
    b8J hT (t : Qp T) = PoincareMT.asV (t / T) := by
  change PoincareMT.dLX (homeomorphCircle hT.ne' (t : Qp T)) = _
  rw [homeomorphCircle_apply, toCircle_apply_mk]
  unfold PoincareMT.asV
  congr 2
  ring
theorem soZ
    {T : Real} (hT : 0 < T) [Qj E1 (Qp T)]
    (hq : Ja 𝓘(Real, Real) (𝓡 1) ∞
      (fun t : Real => (t : Qp T))) :
    Ja (𝓡 1) (𝓡 1) ∞ (b8J hT) := by
  let A : Diffeomorph 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞ := {
    toEquiv := Equiv.mulRight₀ T⁻¹ (inv_ne_zero hT.ne')
    contMDiff_toFun := (contDiff_id.mul contDiff_const).contMDiff
    contMDiff_invFun := (contDiff_id.mul contDiff_const).contMDiff }
  intro q
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
  apply (hq t).of_comp
  have h := (A.isLocalDiffeomorph t).comp (𝓡 1) S1
    (PoincareMT.g53 (A t))
  have heq : (b8J hT) ∘ (fun s : Real => (s : Qp T)) =
      PoincareMT.asV ∘ A := by
    funext s
    simp only [comp_apply, nLL]
    rfl
  rw [heq]
  exact h
def nLM
    {T : Real} (hT : 0 < T) [Qj E1 (Qp T)]
    (hq : Ja 𝓘(Real, Real) (𝓡 1) ∞
      (fun t : Real => (t : Qp T))) :
    Diffeomorph (𝓡 1) (𝓡 1) (Qp T) S1 ∞ :=
  (soZ hT hq).diffeomorphOfBijective
    (b8J hT).bijective
@[simp]
theorem aeWh
    {T : Real} (hT : 0 < T) [Qj E1 (Qp T)]
    (hq : Ja 𝓘(Real, Real) (𝓡 1) ∞
      (fun t : Real => (t : Qp T))) (t : Real) :
    nLM hT hq (t : Qp T) = PoincareMT.asV (t / T) :=
  nLL hT t
end AddCircle
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold.aEk
abbrev afj {M F : Type*} [Qc M] (f : M → F) (U : Opens M) (c : F) :=
  ((fun x : U => f (x : M)) ⁻¹' {c} : Set U)
def abe {M F : Type*} [Qc M] (f : M → F) (U : Opens M) (c : F)
    (z : afj f U c) : M := ((z : U) : M)
theorem sqt {M F : Type*} [Qc M]
    (f : M → F) (U : Opens M) (c : F) :
    range (abe f U c) = (U : Set M) ∩ f ⁻¹' {c} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z : U).2, z.2⟩
  · rintro ⟨hx, hf⟩
    exact ⟨⟨⟨x, hx⟩, hf⟩, rfl⟩
theorem b8O {M F : Type*} [Qc M]
    (f : M → F) (U : Opens M) (c : F) :
    Topology.IsEmbedding (abe f U c) :=
  Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
variable {m k : ℕ} {E : Type*} [Qe E] [Qm ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = m + k)]
  {M : Type*} [Qc M] [Qj E M] [Qn 𝓘(ℝ, E) ∞ M]
  {f : M → Fin k → ℝ}
  (hf : Qs 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ f) (U : Opens M)
  (hreg : ∀ x ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x))
  (c : Fin k → ℝ)
omit [FiniteDimensional ℝ E] [Qn 𝓘(ℝ, E) ∞ M] in
include hf hreg in
theorem fCs (x : U) :
    Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) (fun y : U => f (y : M)) x) := by
  rw [ahV.djr U f ((hf (x : M)).mdifferentiableAt (by simp))]
  exact hreg x x.2
@[reducible] def ajb :
    Qj (Qa ℝ (Fin m)) (afj f U c) :=
  d2s (m := m) (hf.comp contMDiff_subtype_val) c
    (fun x _ => fCs hf U hreg x)
theorem akU :
    let := ajb (m := m) hf U hreg c
    Qn (𝓡 m) ∞ (afj f U c) :=
  nMp (m := m) (hf.comp contMDiff_subtype_val) c
    (fun x _ => fCs hf U hreg x)
theorem aF1 :
    let := ajb (m := m) hf U hreg c
    Qs (𝓡 m) 𝓘(ℝ, E) ∞ (abe f U c) := by
  let := ajb (m := m) hf U hreg c
  exact contMDiff_subtype_val.comp
    (g6f (m := m) (hf.comp contMDiff_subtype_val) c
      (fun x _ => fCs hf U hreg x))
theorem nMr (z : afj f U c) :
    let := ajb (m := m) hf U hreg c
    mfderiv (𝓡 m) 𝓘(ℝ, E) (abe f U c) z =
      mfderiv (𝓡 m) 𝓘(ℝ, E) ((↑) : afj f U c → U) z := by
  let := ajb (m := m) hf U hreg c
  have hv0 : Qs (𝓡 m) 𝓘(ℝ, E) ∞ ((↑) : afj f U c → U) :=
    g6f (m := m) (hf.comp contMDiff_subtype_val) c
      (fun x _ => fCs hf U hreg x)
  have hv := (hv0 z).mdifferentiableAt (by simp)
  have h := mfderiv_comp z
    (ahV.gks U (z : U)).mdifferentiableAt hv
  change mfderiv (𝓡 m) 𝓘(ℝ, E) ((fun y : U => (y : M)) ∘
    ((↑) : afj f U c → U)) z = _
  rw [h, ahV.a6g]
  ext v
  rfl
theorem bRL (z : afj f U c) :
    let := ajb (m := m) hf U hreg c
    Injective (mfderiv (𝓡 m) 𝓘(ℝ, E) (abe f U c) z) := by
  let := ajb (m := m) hf U hreg c
  change Injective (mfderiv (𝓡 m) 𝓘(ℝ, E) (abe f U c) z)
  rw [nMr hf U hreg c z]
  exact nMo (m := m) (hf.comp contMDiff_subtype_val) c
    (fun x _ => fCs hf U hreg x) z
theorem kGg (z : afj f U c) :
    let := ajb (m := m) hf U hreg c
    (mfderiv (𝓡 m) 𝓘(ℝ, E) (abe f U c) z :
      Qa ℝ (Fin m) →L[ℝ] E).range =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f (abe f U c z) :
        E →L[ℝ] (Fin k → ℝ)).ker := by
  let := ajb (m := m) hf U hreg c
  have hr := sqk (m := m) (hf.comp contMDiff_subtype_val) c
    (fun x _ => fCs hf U hreg x) z
  have hk := congrArg (fun A : E →L[ℝ] (Fin k → ℝ) => A.ker)
    (ahV.djr U f ((hf ((z : U) : M)).mdifferentiableAt (by simp)))
  exact (congrArg (fun A : Qa ℝ (Fin m) →L[ℝ] E => A.range)
    (nMr hf U hreg c z)).trans (hr.trans hk)
end Poincare.Geometry.Manifold.aEk
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold.ahV
variable {M : Type*} [Qc M]
  {f h : M → ℝ} {U V : Opens M} {c d : ℝ}
def eGV
    (he : ∀ x, (x ∈ U ∧ f x = c) ↔ (x ∈ V ∧ h x = d)) :
    akZ f U c ≃ akZ h V d where
  toFun x := ⟨⟨x.1.1, (he x.1.1).mp ⟨x.1.2, x.2⟩ |>.1⟩,
    (he x.1.1).mp ⟨x.1.2, x.2⟩ |>.2⟩
  invFun x := ⟨⟨x.1.1, (he x.1.1).mpr ⟨x.1.2, x.2⟩ |>.1⟩,
    (he x.1.1).mpr ⟨x.1.2, x.2⟩ |>.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp] theorem aeWf
    (he : ∀ x, (x ∈ U ∧ f x = c) ↔ (x ∈ V ∧ h x = d))
    (x : akZ f U c) :
    aai h V d (eGV he x) = aai f U c x := rfl
variable {E : Type*} [Qe E] [Qm ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [Qc H]
  {I : ModelWithCorners ℝ E H} [Qj H M] [Qn I ∞ M]
  [I.Boundaryless]
  (hf : Qs I 𝓘(ℝ, ℝ) ∞ f) (hh : Qs I 𝓘(ℝ, ℝ) ∞ h)
  (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)]
  (a47 : ∀ x ∈ U, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
  (a1f : ∀ x ∈ V, mfderiv I 𝓘(ℝ, ℝ) h x ≠ 0)
def g5U
    (he : ∀ x, (x ∈ U ∧ f x = c) ↔ (x ∈ V ∧ h x = d)) :
    letI := ahu hf U a47 n c
    letI := ahu hh V a1f n d
    akZ f U c ≃ₘ⟮𝓡 n, 𝓡 n⟯ akZ h V d := by
  letI := ahu hf U a47 n c
  letI := ahu hh V a1f n d
  refine { eGV he with contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · intro x
    apply (cxU hh n d V a1f
      (eGV he) x).mpr
    exact aTb hf U a47 n c x
  · intro x
    apply (cxU hf n c U a47
      (eGV he).symm x).mpr
    exact aTb hh V a1f n d x
end Poincare.Geometry.Manifold.ahV
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Geometry.Manifold.ahV
variable {n : ℕ} {M : Type*} [Qc M]
  [Qj (Qa ℝ (Fin (n + 1))) M]
  [Qn (𝓡 (n + 1)) ∞ M] {f : M → ℝ}
private def soc (Φ : ℝ → M → M)
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hscalar : ∀ t x, f (Φ t x) = f x + t) :
    (akZ f (⊤ : Opens M) 0 × ℝ) ≃ M where
  toFun z := Φ z.2 (aai f (⊤ : Opens M) 0 z.1)
  invFun x := (⟨⟨Φ (-f x) x, mem_univ _⟩, by simp [hscalar]⟩, f x)
  left_inv z := by
    have hz : f (aai f (⊤ : Opens M) 0 z.1) = 0 := z.1.2
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      change Φ (-f (Φ z.2 (aai f (⊤ : Opens M) 0 z.1)))
          (Φ z.2 (aai f (⊤ : Opens M) 0 z.1)) =
        aai f (⊤ : Opens M) 0 z.1
      rw [hscalar, hz, zero_add, ← hadd, neg_add_cancel, h0]
    · change f (Φ z.2 (aai f (⊤ : Opens M) 0 z.1)) = z.2
      rw [hscalar, hz, zero_add]
  right_inv x := by
    change Φ (f x) (Φ (-f x) x) = x
    rw [← hadd, add_neg_cancel, h0]
def sod
    (hf : Qs (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
    (Φ : ℝ → M → M)
    (hs : Qs (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞
      (fun z : ℝ × M => Φ z.1 z.2))
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hscalar : ∀ t x, f (Φ t x) = f x + t) :
    letI : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M) (fun x _ => hreg x) n 0
    letI := alx hf (⊤ : Opens M) (fun x _ => hreg x) n 0
    (akZ f (⊤ : Opens M) 0 × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ M := by
  letI : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let l7 := fun x (_ : x ∈ (⊤ : Opens M)) => hreg x
  letI := ahu hf (⊤ : Opens M) l7 n 0
  letI := alx hf (⊤ : Opens M) l7 n 0
  let e := soc Φ h0 hadd hscalar
  have he : Qs ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ e :=
    hs.comp (contMDiff_snd.prodMk
      ((aTb hf (⊤ : Opens M) l7 n 0).comp contMDiff_fst))
  have hr : Qs (𝓡 (n + 1)) (𝓡 n) ∞ (fun x => (e.symm x).1) := by
    intro x
    apply (cxU hf n 0 (⊤ : Opens M) l7
      (fun x => (e.symm x).1) x).mpr
    exact (hs.comp (hf.neg.prodMk contMDiff_id)) x
  exact ⟨e, he, hr.prodMk hf⟩
end Poincare.Geometry.Manifold.ahV
end
end
section
set_option autoImplicit true
open Set Function TopologicalSpace Poincare.EuclideanSpace
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Poincare.Geometry.Manifold.ahV
variable {n : ℕ} {E : Type*} [Qe E] [Qm ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [Qc H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [Qc M]
  [Qj H M] [Qn I ∞ M] [I.Boundaryless]
  [Fact (Module.finrank ℝ E = n + 1)]
  {f : M → ℝ} (U : Opens M) (c : ℝ)
  (e : Qv (Qa ℝ (Fin (n + 1))) M)
  (heU : e.target ⊆ U) (hef : ∀ y ∈ e.source, f (e y) = y 0)
  (z₀ : akZ f U c)
open scoped Classical in
def bZs : Qv (Qa ℝ (Fin n)) (akZ f U c) where
  toFun y := if hy : aJs c y ∈ e.source then
    ⟨⟨e (aJs c y), heU (e.map_source hy)⟩, by
      change f (e (aJs c y)) = c
      rw [hef _ hy, kFp]⟩ else z₀
  invFun z := aYw (e.symm (aai f U c z))
  source := aJs c ⁻¹' e.source
  target := aai f U c ⁻¹' e.target
  map_source' y hy := by
    change aJs c y ∈ e.source at hy
    simp only [mem_preimage, dif_pos hy, aai]
    exact e.map_source hy
  map_target' z hz := by
    have hs := e.map_target hz
    have hzero : e.symm (aai f U c z) 0 = c := by
      rw [← hef _ hs, e.right_inv hz]
      exact z.2
    change aJs c (aYw (e.symm (aai f U c z))) ∈ e.source
    rw [show aJs c (aYw (e.symm (aai f U c z))) =
        e.symm (aai f U c z) from by
      simpa only [hzero] using kFq (e.symm (aai f U c z))]
    exact hs
  left_inv' y hy := by
    change aJs c y ∈ e.source at hy
    simp only [dif_pos hy, aai]
    rw [e.left_inv hy, kFr]
  right_inv' z hz := by
    have hs := e.map_target hz
    have hzero : e.symm (aai f U c z) 0 = c := by
      rw [← hef _ hs, e.right_inv hz]
      exact z.2
    have hcons : aJs c (aYw (e.symm (aai f U c z))) =
        e.symm (aai f U c z) := by
      simpa only [hzero] using kFq (e.symm (aai f U c z))
    simp only [hcons, dif_pos hs]
    apply Subtype.ext
    apply Subtype.ext
    exact e.right_inv hz
  open_source := e.open_source.preimage (jdN c).continuous
  open_target := e.open_target.preimage
    (continuous_subtype_val.comp continuous_subtype_val)
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Qo (fun y : (aJs c ⁻¹' e.source : Set _) =>
        e (aJs c (y : Qa ℝ (Fin n)))) :=
      e.continuousOn.comp_continuous
        ((jdN c).continuous.comp continuous_subtype_val)
        (fun y => y.2)
    have hl : Qo (fun y : (aJs c ⁻¹' e.source : Set _) =>
        (⟨⟨e (aJs c (y : Qa ℝ (Fin n))),
          heU (e.map_source y.2)⟩, by
            change f (e (aJs c (y : Qa ℝ (Fin n)))) = c
            rw [hef _ y.2, kFp]⟩ : akZ f U c)) :=
      (hc.subtype_mk _).subtype_mk _
    convert hl using 1
    funext y
    exact dif_pos y.2
  continuousOn_invFun :=
    (nLv n).comp_continuousOn
      (e.symm.continuousOn.comp
        (continuous_subtype_val.comp continuous_subtype_val).continuousOn (fun _ hz => hz))
@[simp] theorem sof :
    (bZs U c e heU hef z₀).source = aJs c ⁻¹' e.source := rfl
@[simp] theorem sog :
    (bZs U c e heU hef z₀).target = aai f U c ⁻¹' e.target := rfl
theorem jdO {y : Qa ℝ (Fin n)}
    (hy : aJs c y ∈ e.source) :
    aai f U c (bZs U c e heU hef z₀ y) = e (aJs c y) := by
  simp only [bZs, OpenPartialHomeomorph.coe_mk, dif_pos hy,
    aai]
@[simp] theorem aeWg (z : akZ f U c) :
    (bZs U c e heU hef z₀).symm z =
      aYw (e.symm (aai f U c z)) := rfl
variable (hf : Qs I 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x ∈ U, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
theorem nLw (he : Ql (𝓡 (n + 1)) I ∞ e e.source) :
    letI := ahu hf U hreg n c
    Ql (𝓡 n) (𝓡 n) ∞ (bZs U c e heU hef z₀)
      (bZs U c e heU hef z₀).source := by
  let := ahu hf U hreg n c
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  apply (cxU hf n c U hreg _ y).mpr
  have hcomp := ((he _ hy).contMDiffAt (e.open_source.mem_nhds hy)).comp y
    (jdN c).contDiffAt.contMDiffAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [((bZs U c e heU hef z₀).open_source.mem_nhds hy)] with z hz
  exact jdO U c e heU hef z₀ hz
theorem soh
    (he : Ql I (𝓡 (n + 1)) ∞ e.symm e.target) :
    letI := ahu hf U hreg n c
    Ql (𝓡 n) (𝓡 n) ∞ (bZs U c e heU hef z₀).symm
      (bZs U c e heU hef z₀).target := by
  let := ahu hf U hreg n c
  intro z hz
  have hcomp := ((he _ hz).contMDiffAt (e.open_target.mem_nhds hz)).comp z
    (aTb hf U hreg n c z)
  exact ((kFs n).contDiffAt.contMDiffAt.comp z hcomp).contMDiffWithinAt
end Poincare.Geometry.Manifold.ahV
end
end
section
open Set Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold
theorem spj
    {n : ℕ} {E : Type*} [Qe E] [Qm ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [Qc M]
    [Qj E M] [Qn 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    (hn : Module.finrank ℝ E = n + 1) {C : Set M} (hC : Qh C) :
    ∃ (K : Set M) (CS : Qj (EuclideanHalfSpace (n + 1)) K),
      Qh K ∧ C ⊆ interior K ∧
      @IsManifold ℝ _ (Qa ℝ (Fin (n + 1))) _ _
        (EuclideanHalfSpace (n + 1)) _ (𝓡∂ (n + 1)) ∞ K _ CS ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞
        (Subtype.val : K → M) := by
  obtain ⟨f, hf, _, _, _, _, ao2⟩ :=
    fCm (I := 𝓘(ℝ, E)) hC isOpen_univ (subset_univ C)
  obtain ⟨c, hc, hreg⟩ := sps hf
    (I := Ioo (0 : ℝ) 1) isOpen_Ioo ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨hK, hCK, _, _⟩ := ao2 c hc
  obtain ⟨K, CS, _, _, heq, _, cj2, hemb⟩ :=
    nLT hn hf c hreg
  exact ⟨K, CS, heq.symm ▸ hK, heq.symm ▸ hCK, cj2, hemb⟩
end Poincare.Manifold
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
theorem idy (n : ℕ) :
    aO1 n =
      (Measure.addHaarScalarFactor (volume : Measure (Qa ℝ (Fin n)))
        (Measure.hausdorffMeasure (n : ℝ)) : ℝ≥0∞) := by
  rw [aO1,
    Measure.measure_isAddHaarMeasure_eq_smul_of_isOpen volume
      (Measure.hausdorffMeasure (n : ℝ)) Metric.isOpen_ball]
  change _ * _ / _ = _
  exact ENNReal.mul_div_cancel_right
    (Metric.measure_ball_pos (Measure.hausdorffMeasure (n : ℝ))
      (0 : EuclideanSpace ℝ (Fin n)) (by norm_num : (0 : ℝ) < 1)).ne'
    measure_ball_lt_top.ne
theorem auP {n : ℕ} {M : Type*}
    [Qc M] [Qt M] [Qz M] [T3Space M]
    [Qj (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) : m7 g = g.e6 := by
  simp only [m7, RiemannianMetric.e6,
    Measure.euclideanHausdorffMeasure, idy]
  rfl
theorem edN (n : ℕ) : 0 < aO1 n := by
  exact ENNReal.div_pos (Metric.measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 1)).ne'
    measure_ball_lt_top.ne
theorem f0K (n : ℕ) : aO1 n ≠ ⊤ := by
  exact ENNReal.div_ne_top measure_ball_lt_top.ne
    (Metric.measure_ball_pos (Measure.hausdorffMeasure (n : ℝ))
      (0 : EuclideanSpace ℝ (Fin n)) (by norm_num : (0 : ℝ) < 1)).ne'
theorem gK6 {n : ℕ} (C : d5 n) (g : C.metric)
    (E : Set C.carrier) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hvol :
      letI := C.topologicalSpace
      letI := C.measurableSpace
      letI := C.borelSpace
      letI := C.chartedSpace
      letI := C.isManifold
      letI := C.t3Space
      ENNReal.ofReal (κ * r ^ n) ≤ m7 g E) :
    ENNReal.ofReal ((κ / (aO1 n).toReal) * r ^ n) ≤
      C.cg9 g E := by
  have hc := edN n
  have hct := f0K n
  have hcr : 0 < (aO1 n).toReal := ENNReal.toReal_pos hc.ne' hct
  change ENNReal.ofReal (κ * r ^ n) ≤
    aO1 n * C.cg9 g E at hvol
  have jg : aO1 n *
      ENNReal.ofReal ((κ / (aO1 n).toReal) * r ^ n) =
      ENNReal.ofReal (κ * r ^ n) := by
    nth_rw 1 [← ENNReal.ofReal_toReal hct]
    rw [← ENNReal.ofReal_mul hcr.le]
    congr 1
    field_simp
  apply (ENNReal.mul_le_mul_iff_right hc.ne' hct).mp
  rwa [jg]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.d5
attribute [local instance] topologicalSpace chartedSpace abd
structure c3t {n : ℕ} (C : d5 n) (a b : ℝ) where
  center : C.carrier
  coordinate : Qa ℝ (Fin n)
  radius : ℝ
  radius_pos : 0 < radius
  lower : ℝ
  upper : ℝ
  lower_lt_upper : lower < upper
  afN : Icc lower upper ⊆ Ioo a b
  eWK : Metric.closedBall coordinate (2 * radius) ⊆
    (chartAt (Qa ℝ (Fin n)) center).target
namespace c3t
variable {n : ℕ} {C : d5 n} {a b : ℝ}
def bhL (d : c3t C a b) : Set (Qa ℝ (Fin n) × ℝ) :=
  Metric.closedBall d.coordinate d.radius ×ˢ Icc d.lower d.upper
def domain (d : c3t C a b) : Set (C.carrier × ℝ) :=
  ((chartAt (Qa ℝ (Fin n)) d.center).symm ''
    Metric.ball d.coordinate d.radius) ×ˢ Ioo d.lower d.upper
theorem jZ3 (d : c3t C a b) :
    Metric.ball d.coordinate d.radius ⊆
      (chartAt (Qa ℝ (Fin n)) d.center).target := by
  intro x hx
  apply d.eWK
  change dist x d.coordinate ≤ 2 * d.radius
  have hd : dist x d.coordinate < d.radius := hx
  linarith [d.radius_pos]
theorem aHN (d : c3t C a b) : IsOpen d.domain :=
  ((chartAt (Qa ℝ (Fin n)) d.center).symm.isOpen_image_of_subset_source
    Metric.isOpen_ball d.jZ3).prod isOpen_Ioo
noncomputable def param (d : c3t C a b)
    (z : Qa ℝ (Fin n) × ℝ) : C.carrier × ℝ :=
  ((chartAt (Qa ℝ (Fin n)) d.center).symm z.1, z.2)
theorem dpf (d : c3t C a b) {z : C.carrier × ℝ}
    (hz : z ∈ d.domain) :
    ((chartAt (Qa ℝ (Fin n)) d.center) z.1, z.2) ∈ d.bhL := by
  obtain ⟨x, hx, heq⟩ := hz.1
  refine ⟨?_, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  rw [← heq, (chartAt (EuclideanSpace ℝ (Fin n)) d.center).right_inv
    (d.jZ3 hx)]
  exact Metric.ball_subset_closedBall hx
noncomputable def toCoordinates (d : c3t C a b) : d.domain → d.bhL :=
  fun z => ⟨((chartAt (Qa ℝ (Fin n)) d.center) z.val.1, z.val.2),
    d.dpf z.property⟩
theorem p4Q (d : c3t C a b) (z : d.domain) :
    d.param (d.toCoordinates z).val = z.val := by
  apply Prod.ext
  · obtain ⟨x, hx, heq⟩ := z.property.1
    exact (chartAt (Qa ℝ (Fin n)) d.center).left_inv
      (heq ▸ (chartAt (Qa ℝ (Fin n)) d.center).map_target
        (d.jZ3 hx))
  · rfl
theorem yCu (d : c3t C a b) : Qo d.toCoordinates := by
  apply Continuous.subtype_mk
  refine Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)
  apply (chartAt (Qa ℝ (Fin n)) d.center).continuousOn.comp_continuous
    (continuous_fst.comp continuous_subtype_val)
  intro z
  obtain ⟨x, hx, heq⟩ := z.property.1
  change z.val.1 ∈ (chartAt (Qa ℝ (Fin n)) d.center).source
  exact heq ▸ (chartAt (Qa ℝ (Fin n)) d.center).map_target (d.jZ3 hx)
end c3t
theorem yCv {n : ℕ} (C : d5 n)
    {a b : ℝ} {x : C.carrier × ℝ} (hx : x.2 ∈ Ioo a b) :
    ∃ d : c3t C a b, x ∈ d.domain := by
  let q := x.1
  let z := (chartAt (Qa ℝ (Fin n)) q) q
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (chartAt (Qa ℝ (Fin n)) q).open_target z (mem_chart_target _ q)
  let d : c3t C a b :=
    { center := q
      coordinate := z
      radius := r / 4
      radius_pos := by positivity
      lower := (a + x.2) / 2
      upper := (x.2 + b) / 2
      lower_lt_upper := by linarith [hx.1, hx.2]
      afN := by
        intro t ht
        constructor <;> linarith [ht.1, ht.2, hx.1, hx.2]
      eWK := by
        intro y hy
        apply hball
        change dist y z < r
        have hd : dist y z ≤ 2 * (r / 4) := hy
        linarith }
  refine ⟨d, ?_, ?_⟩
  · refine ⟨z, Metric.mem_ball_self (by dsimp [d]; positivity), ?_⟩
    exact (chartAt (Qa ℝ (Fin n)) q).left_inv (mem_chart_source _ q)
  · change (a + x.2) / 2 < x.2 ∧ x.2 < (x.2 + b) / 2
    constructor <;> linarith [hx.1, hx.2]
end PoincareMT.d5
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qj (Qa ℝ (Fin n)) M]
  [Qn (𝓡 n) ∞ M] [Qt M] [Qz M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
def aBl (F : bY n M (Set.Iic 0)) (κ : ℝ) : Prop :=
  ∀ r₀ : ℝ, 0 < r₀ →
    ∀ (t : ℝ), t ≤ 0 → ∀ p : M, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (∀ s ∈ Set.Ioc (t - r ^ 2) t, ∀ q ∈ (F.metric t).ball p r,
        |(F.connection s).iQ q| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤
        m7 (F.metric t) ((F.metric t).ball p r)
structure oz (n : ℕ) (M : Type u)
    [Qc M] [Qj (Qa ℝ (Fin n)) M]
    [Qn (𝓡 n) ∞ M] [Qt M] [Qz M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M] where
  flow : bY n M (Set.Iic 0)
  kappa : ℝ
  aqS : 0 < kappa
  complete : ∀ t : ℝ, t ≤ 0 → mC (flow.metric t)
  au2 :
    ∀ t : ℝ, t ≤ 0 → ∀ x : M,
      aO.aaO (flow.connection t) x
  a72 : ∀ t : ℝ, t ≤ 0 → ∃ K : ℝ, 0 ≤ K ∧
    ∀ x : M, |(flow.connection t).iQ x| ≤ K
  a6N : ∀ t : ℝ, t ≤ 0 → ∃ x : M,
    (flow.connection t).iQ x ≠ 0
  asd : aBl flow kappa
structure aUH (K : oz n M) (tau : ℝ) where
  ai5 : 0 < tau
  flow : bY n M (Set.Iio 0)
  dVx : ∀ t : ℝ, t < 0 → ∀ x : M, ∀ v w : Qb (𝓡 n) x,
    (flow.metric t).inner x v w =
      (1 / tau) * (K.flow.metric (tau * t)).inner x v w
  e4_scale : ∀ t : ℝ, t < 0 → ∀ x : M,
    ∀ v w : Qb (𝓡 n) x,
      (flow.connection t).e4 x v w =
        (K.flow.connection (tau * t)).e4 x v w
  dDt : ∀ t : ℝ, t < 0 → ∀ x : M,
    (flow.connection t).aF x =
      tau * (K.flow.connection (tau * t)).aF x
  jZA : ∀ t : ℝ, t < 0 → ∀ x : M,
    (flow.connection t).iQ x =
      tau * (K.flow.connection (tau * t)).iQ x
end PoincareMT
end
section
open Set
open Poincare.aPh
noncomputable section
namespace PoincareMT.bfX
local instance : Qe cvs := Matrix.normedAddCommGroup
local instance : Qm ℝ cvs := Matrix.normedSpace
theorem yy5
    {E : Type*} [Qe E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = 3)
    {a b c : ℝ} (hab : a ≤ b) (hc : 1 ≤ c)
    {A : ℝ → E →ₗ[ℝ] E}
    (hcont : ∀ v : E, Qk (fun t => A t v) (Icc a b))
    (hsymm : ∀ t ∈ Icc a b, (A t).IsSymmetric)
    (hderiv : ∀ t ∈ Ioo a b, ∀ v : E,
      Qu (fun s => A s v) (bwo (A t) v) t)
    (oC : (A a).toContinuousLinearMap ∈ cn3 c) :
    ∀ t ∈ Icc a b, (A t).toContinuousLinearMap ∈ cn3 c := by
  let hAa := hsymm a ⟨le_rfl, hab⟩
  let e := hAa.eigenvectorBasis hn
  let B : ℝ → cvs := fun t => LinearMap.toMatrix e.toBasis e.toBasis (A t)
  let d : ℝ → Fin 3 → ℝ := fun t i => B t i i
  have hBc : Qk B (Icc a b) := p3g e hcont
  have hBd : ∀ t ∈ Ioo a b, Qu B (deb (B t)) t := by
    intro t ht
    simpa only [B, toMatrix_endomorphismReaction] using
      p3h e (hderiv t ht)
  have hBa : B a = Matrix.diagonal (hAa.eigenvalues hn) := by
    simpa [B, e] using hAa.toMatrix_eigenvectorBasis hn
  have hoff := p3i hBc hBd (by
    intro i j hij
    simp [hBa, hij])
  have fH2 : ∀ t ∈ Icc a b, B t = Matrix.diagonal (d t) := by
    intro t ht
    ext i j
    by_cases hij : i = j
    · subst j
      simp [d]
    · simp [hij, hoff t ht i j hij]
  have hdc (i : Fin 3) : Qk (fun t => d t i) (Icc a b) :=
    continuousOn_pi.mp (continuousOn_pi.mp hBc i) i
  have hdd : ∀ t ∈ Ioo a b, ∀ i,
      Qu (fun s => d s i)
        (![2 * (d t 0 ^ 2 + d t 1 * d t 2),
          2 * (d t 1 ^ 2 + d t 0 * d t 2),
          2 * (d t 2 ^ 2 + d t 0 * d t 1)] i) t := by
    intro t ht i
    have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hBd t ht) i) i
    rw [fH2 t (Ioo_subset_Icc_self ht), p3j] at h
    simpa only [Matrix.diagonal_apply_eq] using h
  have hda (i : Fin 3) : d a i = hAa.eigenvalues hn i := by
    simp [d, hBa]
  have horder : d a 1 ≤ d a 0 ∧ d a 2 ≤ d a 1 := by
    simp only [hda]
    exact ⟨hAa.eigenvalues_antitone hn (by decide), hAa.eigenvalues_antitone hn (by decide)⟩
  have bxu : ∀ t ∈ Icc a b, ∀ i, A t (e i) = d t i • e i := by
    intro t ht i
    apply e.toBasis.repr.injective
    ext j
    have h := congrFun (congrFun (fH2 t ht) j) i
    by_cases hij : i = j
    · subst j
      simpa [B, LinearMap.toMatrix_apply] using h
    · simpa [B, LinearMap.toMatrix_apply, hij, Ne.symm hij] using h
  have hstart := (mca hn hAa
    (show 0 ≤ c by linarith)).mp oC
  have aSc := yy4 hab hc (hdc 0) (hdc 1) (hdc 2)
    (fun t ht => hdd t ht 0) (fun t ht => hdd t ht 1) (fun t ht => hdd t ht 2)
    horder (by simpa [hda] using hstart.1) (by simpa [hda] using hstart.2)
  intro t ht
  have hp := aSc t ht
  have hord : Antitone (d t) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | exact hp.2.2.1 | exact hp.2.1 |
        exact hp.2.1.trans hp.2.2.1 | norm_num [Fin.le_def] at hij
  exact (mcb (hsymm t ht) e (bxu t ht) hord
    (show 0 ≤ c by linarith)).mpr ⟨hp.1, hp.2.2.2⟩
end PoincareMT.bfX
end
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qj (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
theorem yxA [Nonempty M] {g : RiemannianMetric n M}
    (D : aO g) (hcompact : Qh (Set.univ : Set M))
    (hscalar : Qo D.aF) :
    IsLeast (Set.range D.aF) (jgD D) := by
  have hrange : Qh (Set.range D.aF) := by
    simpa only [Set.image_univ] using hcompact.image hscalar
  exact hrange.isLeast_sInf (Set.range_nonempty _)
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
theorem yxB {J : Set ℝ} (F : bY n M J)
    (hcompact : Qh (Set.univ : Set M)) (f : aZ → M)
    (hscalar : Ql ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × M => (F.connection p.1).aF p.2) (J ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ J) :
    IsLeast (Set.range (F.connection t).aF)
      (jgD (F.connection t)) := by
  let : Nonempty M := ⟨f aF6⟩
  apply yxA (F.connection t) hcompact
  have sO : Qo (fun x : M => (t, x)) :=
    continuous_const.prodMk continuous_id
  have afe : Qk
      (fun p : ℝ × M => (F.connection p.1).aF p.2) (J ×ˢ Set.univ) :=
    ContMDiffOn.continuousOn (I := (𝓘(ℝ, ℝ)).prod (𝓡 n)) (I' := 𝓘(ℝ, ℝ)) hscalar
  exact afe.comp_continuous sO (fun _ => ⟨ht, Set.mem_univ _⟩)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M30
theorem yLp
    {n : ℕ} (U : Opens (Qa ℝ (Fin n)))
    {J : Set ℝ} (t₀ : ℝ) (ht₀ : t₀ ∈ J)
    (B : ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qg ℝ ∞ B (J ×ˢ (U : Set (Qa ℝ (Fin n)))))
    (hsymm : ∀ t ∈ J, ∀ x ∈ U, ∀ v w, B (t, x) v w = B (t, x) w v)
    (jG : ∀ t ∈ J, ∀ x ∈ U, ∃ c : ℝ, 0 < c ∧
      ∀ v, c * ‖v‖ ^ 2 ≤ B (t, x) v v) :
    ∃ g : ℝ → RiemannianMetric n U, RiemannianMetric.ahF g J ∧
      ∀ t ∈ J, ∀ (x : U) (v w : Qb (𝓡 n) x),
        (g t).inner x v w = B (t, x) v w := by
  classical
  have hex (t : J) : ∃ g : RiemannianMetric n U,
      ∀ (x : U) (v w : Qb (𝓡 n) x), g.inner x v w = B (t, x) v w := by
    apply RiemannianMetric.kOj U
      (fun _ x => B (t, x)) (fun x => B (t, x))
      (hB.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x hx => ⟨t.property, hx⟩))
    · exact fun _ x hx => hsymm t t.property x hx
    · exact fun _ _ _ _ => tendsto_const_nhds
    · intro x hx
      obtain ⟨c, hc, hbound⟩ := jG t t.property x hx
      exact ⟨c, hc, Eventually.of_forall fun _ => hbound⟩
  choose cRp bFE using hex
  let g : ℝ → RiemannianMetric n U := fun t =>
    if ht : t ∈ J then cRp ⟨t, ht⟩ else cRp ⟨t₀, ht₀⟩
  have hcoeff (t : ℝ) (ht : t ∈ J) (x : U) (v w : Qb (𝓡 n) x) :
      (g t).inner x v w = B (t, x) v w := by
    simpa only [g, dif_pos ht] using bFE ⟨t, ht⟩ x v w
  refine ⟨g, ?_, hcoeff⟩
  apply RiemannianMetric.evC
    (fun x y => by simp [Opens.chartAt_eq]) g (fun p => B (p.1, p.2)) ?_ hcoeff
  have hmap : Qs (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, ℝ × Qa ℝ (Fin n)) ∞
      (fun p : ℝ × U => (p.1, (p.2 : Qa ℝ (Fin n)))) :=
    contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd)
  exact hB.contMDiffOn.comp hmap.contMDiffOn (fun p hp => ⟨hp.1, p.2.property⟩)
end PoincareMT.M30
end
section
open Bundle Manifold Set Filter Topology
open scoped Manifold ContDiff Bundle ENNReal NNReal
namespace PoincareMT.M30
universe u
theorem yRJ
    {n : ℕ} {P : Type u} [Qc P]
    [Qj (Qa ℝ (Fin n)) P]
    [Qn (𝓡 n) ∞ P] [T3Space P]
    (g : RiemannianMetric n P)
    {f : P → ℝ} {dQ : ℝ → P → P} {K : Set P}
    (hf : Qs (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f)
    (kZ : IsProperMap f) (hK : Qh K)
    (aaV : ∀ t : ℝ, MDifferentiable (𝓡 n) (𝓡 n) (dQ t))
    (d7 : ∀ (t : ℝ) (x : P) (v w : Qb (𝓡 n) x),
      g.inner (dQ t x) (mfderiv (𝓡 n) (𝓡 n) (dQ t) x v)
        (mfderiv (𝓡 n) (𝓡 n) (dQ t) x w) = g.inner x v w)
    (ju : ∀ (t : ℝ) (x : P), f (dQ t x) = f x + t)
    (hcover : ∀ x : P, ∃ t : ℝ, dQ t x ∈ K) : mC g := by
  obtain ⟨B, hB, hbound⟩ := g.n9D hf hK
  have ahv (x : P) (v : Qb (𝓡 n) x) :
      |mvfderiv (𝓡 n) f x v| ≤ B * g.cV x v := by
    obtain ⟨t, ht⟩ := hcover x
    have heq : f ∘ dQ t = fun y => f y + t := funext (ju t)
    have hderiv : mvfderiv (𝓡 n) f (dQ t x)
        (mfderiv (𝓡 n) (𝓡 n) (dQ t) x v) = mvfderiv (𝓡 n) f x v := by
      rw [← mvfderiv_comp_apply x (hf.mdifferentiable (by simp) (dQ t x))
        (aaV t x) v, heq]
      rw [mvfderiv_fun_add (hf.mdifferentiable (by simp) x) mdifferentiableAt_const,
        mvfderiv_const]
      simp
    have hnorm : g.cV (dQ t x) (mfderiv (𝓡 n) (𝓡 n) (dQ t) x v) =
        g.cV x v := by
      unfold RiemannianMetric.cV
      rw [d7 t x v v]
    simpa only [hderiv, hnorm] using
      hbound (dQ t x) ht (mfderiv (𝓡 n) (𝓡 n) (dQ t) x v)
  let C : ℝ≥0 := ⟨B + 1, by linarith⟩
  have hC : 0 < C := by change 0 < B + 1; linarith
  have oR (x : P) (v : Qb (𝓡 n) x) :
      |mvfderiv (𝓡 n) f x v| ≤ C * g.cV x v :=
    (ahv x v).trans (mul_le_mul_of_nonneg_right
      (show B ≤ (C : ℝ) by change B ≤ B + 1; linarith) (Real.sqrt_nonneg _))
  let : RiemannianBundle (Qb (𝓡 n) : P → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qx (Qa ℝ (Fin n))
      (Qb (𝓡 n) : P → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace P := EMetricSpace.ofRiemannianMetric (𝓡 n) P
  have zO : LipschitzWith C f := by
    intro x y
    change EDist.edist (f x) (f y) ≤ (C : ℝ≥0∞) * g.edist x y
    exact g.dxK (hf.of_le (by simp)) hC oR x y
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (zO.uniformContinuous.comp_cauchySeq hu)
  have hyc : MapClusterPt y (map u atTop) f := by
    simpa only [MapClusterPt, map_map, Function.comp_def] using hy.mapClusterPt
  obtain ⟨x, _, hx⟩ := kZ.clusterPt_of_mapClusterPt hyc
  exact ⟨x, le_nhds_of_cauchy_adhp hu hx⟩
end PoincareMT.M30
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT
structure aew where
  flow : ℕ → uO.{u}
  base : ∀ k, (flow k).point
  aez : ∀ k, 0 < (flow k).scalar (base k)
  bts : Filter.Tendsto (fun k ↦ (flow k).scalar (base k))
    Filter.atTop Filter.atTop
noncomputable def aew.scale (S : aew)
    (k : ℕ) : ℝ := (S.flow k).scalar (S.base k)
def aew.aj2 (S : aew)
    (k : ℕ) (A : ℝ) : Set ((S.flow k).slice (S.base k).1).carrier :=
  ((S.flow k).metric (S.base k).1).ball (S.base k).2 (A / Real.sqrt (S.scale k))
def bDu (S : aew) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in Filter.atTop,
    ∀ x ∈ S.aj2 k A,
      (S.flow k).scalar ⟨(S.base k).1, x⟩ ≤ D * S.scale k
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qj (Qa ℝ (Fin 3)) M]
  [Qn (𝓡 3) ∞ M] [Qt M] [Qz M]
  [T2Space M] [T3Space M]
structure nJ (g : RiemannianMetric 3 M) where
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  aBZ : epsilon ≤ 1 / 200
  aan : ℝ
  axN : 0 < aan
  carrier : Set M
  rO : IsOpen carrier
  vQ : Set M
  aCB : Qh vQ
  core : Set M
  aA1 : core.Nonempty
  ar6 : core = interior vQ
  puncture : akp
  aqJ : bkU
  aIN : aRl aqJ puncture carrier
  connection : aO g
  j9 : d9 g
  afa : j9.epsilon = epsilon
  aoh : j9.carrier ⊆ carrier
  baK : j9.connection = connection
  al8 : vQ = carrier \ j9.carrier
  aa4 : Set M
  tZ : d9 g
  aA0 : tZ.epsilon = epsilon
  aEz : tZ.carrier ⊆ carrier
  bq1 : tZ.connection = connection
  ar5 : aa4 = tZ.lK
  a87 : aa4 = carrier ∩ frontier j9.carrier
  aUy : aa4 ⊆
    closure (j9.region (-epsilon⁻¹) (-epsilon⁻¹ / 2))
  aoY : aa4 ⊆ carrier
  aFw : frontier vQ = aa4
  bdR : ∀ x ∈ aa4, ∃ U : Set M, ∃ f : M → ℝ,
    IsOpen U ∧ x ∈ U ∧ U ⊆ carrier ∧
      (∀ y ∈ U, y ∈ vQ ↔ f y ≤ 0) ∧ f x = 0 ∧
      Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U ∧
      ∃ d : Qb (𝓡 3) x, d ≠ 0 ∧
        mvfderiv (𝓡 3) (fun y ↦ f y) x d ≠ 0
  ahx : ∀ x ∈ carrier, 0 < connection.aF x
  aPT : aog g carrier <
    ENNReal.ofReal (aan * aem g connection
      carrier ^ (-1 / 2 : ℝ))
  aKj : ∃ bound : ℝ, bound < aan ∧
    ∀ x ∈ carrier, ∀ y ∈ carrier,
      connection.aF y ≤ bound * connection.aF x
  aUB : m7 g carrier <
    ENNReal.ofReal aan *
      ENNReal.ofReal (aem g connection carrier ^ (-3 / 2 : ℝ))
  ajj : M → ℝ
  aOC : ∀ y ∈ core, 0 < ajj y
  a28 : ∀ y ∈ core,
    aem g connection (g.ball y (ajj y)) =
      (ajj y)⁻¹ ^ 2
  aZP : ∀ y ∈ core, closure (g.ball y (ajj y)) ⊆ carrier
  boL : ∀ y ∈ core,
    Qh (closure (g.ball y (ajj y)))
  bkV : ∃ bound : ℝ, aan⁻¹ < bound ∧
    ∀ y ∈ core, ENNReal.ofReal (bound * ajj y ^ 3) ≤
      m7 g (g.ball y (ajj y))
  aND : ∃ bound : ℝ, bound < aan ∧ ∀ x ∈ carrier,
    aje g connection x ≤ bound *
      (connection.aF x) ^ (3 / 2 : ℝ)
  aUC : ∃ bound : ℝ, bound < aan ∧ ∀ x ∈ carrier,
    |connection.laplacian connection.aF x +
        2 * connection.z6 x| ≤ bound *
      (connection.aF x) ^ 2
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT
variable {M : Type*} [Qc M]
  [Qj (Qa ℝ (Fin 3)) M] [Qn (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem RiemannianMetric.bqQ (g : RiemannianMetric 3 M)
    (U : Set M) (x y : M) : g.edist x y ≤ adk g U x y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply le_sInf
  rintro l ⟨γ, hγ, h0, h1, _, rfl⟩
  exact Manifold.riemannianEDist_le_pathELength hγ h0 h1 zero_le_one
end PoincareMT
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {M N : Type*} [Qc M] [Qc N]
  [Qj (Qa ℝ (Fin 3)) M] [Qn (𝓡 3) ∞ M]
  [Qj (Qa ℝ (Fin 3)) N] [Qn (𝓡 3) ∞ N]
theorem gCI
    (g : RiemannianMetric 3 M) {U : Set M} {x y : M}
    {γ : ℝ → M} {C : ℝ≥0∞}
    (hγ : Ql 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Set.Icc (0 : ℝ) 1))
    (hγ0 : γ 0 = x) (hγ1 : γ 1 = y)
    (hγU : γ '' Set.Icc (0 : ℝ) 1 ⊆ U)
    (hL : g.pathELength γ 0 1 ≤ C) :
    adk g U x y ≤ C := by
  unfold adk
  refine (sInf_le ?_).trans hL
  exact ⟨γ, hγ, hγ0, hγ1, hγU, rfl⟩
theorem pa7
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Ql (𝓡 3) (𝓡 3) 1 f U)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z ∈ U, ∀ v : Qb (𝓡 3) z,
      h.cV (f z) (mfderiv (𝓡 3) (𝓡 3) f z v) ≤
        C * g.cV z v)
    {γ : ℝ → M} (hγ : Ql 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1))
    (hγU : MapsTo γ (Icc (0 : ℝ) 1) U) :
    h.pathELength (f ∘ γ) 0 1 ≤ ENNReal.ofReal C * g.pathELength γ 0 1 := by
  rw [aUb, aUb,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1))]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  have hγt := hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)
  have hft := hf.contMDiffAt (hU.mem_nhds (hγU (Ioo_subset_Icc_self ht)))
  rw [mfderiv_comp_apply t (hft.mdifferentiableAt one_ne_zero)
    (hγt.mdifferentiableAt one_ne_zero)]
  exact (ENNReal.ofReal_le_ofReal (hbound _ (hγU (Ioo_subset_Icc_self ht)) _)).trans_eq
    (ENNReal.ofReal_mul hC)
theorem imN
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    {f : M → N} {U : Set M} {V : Set N} (hU : IsOpen U)
    (hf : Ql (𝓡 3) (𝓡 3) 1 f U) (hUV : MapsTo f U V)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ z ∈ U, ∀ v : Qb (𝓡 3) z,
      h.cV (f z) (mfderiv (𝓡 3) (𝓡 3) f z v) ≤
        C * g.cV z v)
    (x y : M) :
    adk h V (f x) (f y) ≤ ENNReal.ofReal C * adk g U x y := by
  rw [← ENNReal.div_le_iff' (ne_of_gt (ENNReal.ofReal_pos.mpr hC))
    ENNReal.ofReal_ne_top]
  apply le_sInf
  rintro L ⟨γ, hγ, hγ0, hγ1, hγU, rfl⟩
  rw [ENNReal.div_le_iff' (ne_of_gt (ENNReal.ofReal_pos.mpr hC))
    ENNReal.ofReal_ne_top]
  have uj := g.pa7 h hU hf hC.le hbound hγ
    (image_subset_iff.mp hγU)
  refine (sInf_le ?_).trans uj
  refine ⟨f ∘ γ, hf.comp hγ (image_subset_iff.mp hγU), ?_, ?_, ?_, rfl⟩
  · exact congrArg f hγ0
  · exact congrArg f hγ1
  · exact image_subset_iff.mpr (hUV.comp (image_subset_iff.mp hγU))
end PoincareMT.RiemannianMetric
end
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qj (Qa ℝ (Fin 3)) M]
  [Qn (𝓡 3) ∞ M] [Qt M] [Qz M]
  [T2Space M] [T3Space M]
namespace d9
variable {g : RiemannianMetric 3 M} (N : d9 g)
private lemma wgD (x : M) (hx : x ∈ N.carrier) :
    (N.dD x).2 ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
  (N.aa3 x hx).2
theorem wgE {a b c d : ℝ} (hbc : b ≤ c) :
    Disjoint (N.region a b) (N.region c d) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hxc : (N.dD x).2 < c :=
    lt_of_lt_of_le hx.2.2 hbc
  exact (not_lt_of_ge hxc.le) hy.2.1
theorem bW9 (a b : ℝ) : N.region a b ⊆ N.carrier := by
  intro x hx
  exact hx.1
theorem ca3 (a b : ℝ) (ha : b ≤ 0 ∨ 0 ≤ a) :
    Disjoint N.lK (N.region a b) := by
  rw [Set.disjoint_left]
  intro x hxS hxR
  have hx0 : (N.dD x).2 = 0 := by
    rw [N.amF] at hxS
    rcases hxS with ⟨z, hz, hzx⟩
    have hz0 : z.2 = 0 := hz.2
    have lFs : z = (z.1, 0) := by
      ext <;> simp [hz0]
    have bcz := hzx
    rw [lFs] at bcz
    let zd : axX N.epsilon :=
      (z.1, ⟨z.2, by
        constructor
        · simpa [hz0] using (neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos))
        · simpa [hz0] using (inv_pos.mpr N.epsilon_pos)⟩)
    have jU : (N.coordinate zd : M) = x := by
      rw [N.cO_eq]
      change N.cO (z.1, (zd.2 : ℝ)) = x
      simpa [zd, hz0] using bcz
    have hi := congrArg N.dD jU
    rw [N.dD_left] at hi
    have hi' := congrArg Prod.snd hi
    calc
      (N.dD x).2 = (zd.2 : ℝ) := hi'.symm
      _ = 0 := by simp [zd, hz0]
  rcases ha with hab | haa
  · change x ∈ N.carrier ∧ a < (N.dD x).2 ∧
      (N.dD x).2 < b at hxR
    rw [hx0] at hxR
    exact (not_lt_of_ge hab) hxR.2.2
  · change x ∈ N.carrier ∧ a < (N.dD x).2 ∧
      (N.dD x).2 < b at hxR
    rw [hx0] at hxR
    exact (not_lt_of_ge haa) hxR.2.1
theorem lFt : N.lK ⊆ N.carrier :=
  N.abQ
theorem c01 :
    N.carrier ⊆ N.region (-N.epsilon⁻¹) 0 ∪ N.lK ∪
      N.region 0 N.epsilon⁻¹ := by
  intro x hx
  let a : ℝ := (N.dD x).2
  have ha : a ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    exact wgD N x hx
  rcases lt_trichotomy a 0 with hneg | hzero | hpos
  · exact Or.inl (Or.inl ⟨hx, ha.1, hneg⟩)
  · exact Or.inl (Or.inr (by
    rw [N.amF]
    let z := N.dD x
    have hzero' : z.2 = 0 := by simpa [z] using hzero
    refine ⟨(z.1, 0), ⟨Set.mem_univ _, by simp⟩, ?_⟩
    have hi := congrArg Subtype.val (N.dD_right x hx)
    rw [N.cO_eq] at hi
    simpa [z, hzero'] using hi)
    )
  · exact Or.inr ⟨hx, hpos, ha.2⟩
theorem aDr (x : M) :
    x ∈ N.lK ↔ x ∈ N.carrier ∧ (N.dD x).2 = 0 := by
  constructor
  · intro hx
    have hxc := N.abQ hx
    refine ⟨hxc, ?_⟩
    by_contra hzero
    rcases lt_or_gt_of_ne hzero with hneg | hpos
    · exact (Set.disjoint_left.mp
        (N.ca3 (-N.epsilon⁻¹) 0 (Or.inl le_rfl))) hx
        ⟨hxc, (N.aa3 x hxc).2.1, hneg⟩
    · exact (Set.disjoint_left.mp
        (N.ca3 0 N.epsilon⁻¹ (Or.inr le_rfl))) hx
        ⟨hxc, hpos, (N.aa3 x hxc).2.2⟩
  · rintro ⟨hxc, hzero⟩
    rw [N.amF]
    refine ⟨N.dD x, ⟨Set.mem_univ _, hzero⟩, ?_⟩
    have h := congrArg Subtype.val (N.dD_right x hxc)
    rw [N.cO_eq] at h
    exact h
theorem a5F (a b : ℝ) : IsOpen (N.region a b) := by
  exact N.afX.continuousOn.snd.isOpen_inter_preimage
    N.rO isOpen_Ioo
theorem aOz {a b : ℝ}
    (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹) :
    Qh (N.cO '' (Set.univ ×ˢ Set.Icc a b)) := by
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply N.acz.continuousOn.mono
  rintro z ⟨_, hz⟩
  exact ⟨Set.mem_univ _, ha.trans_le hz.1, hz.2.trans_lt hb⟩
theorem ctY : Qh N.lK := by
  rw [N.amF, ← Set.Icc_self (0 : ℝ)]
  exact N.aOz
    (neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos)) (inv_pos.mpr N.epsilon_pos)
theorem cl2 : IsClosed N.lK :=
  N.ctY.isClosed
end d9
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.b1A
variable (B : abl)
  (hB : ∀ (z : e8) (a b : ℝ) (v w : aiK z),
    B z (a • v) (b • w) = a * b * B z v w)
include hB
theorem ioa (u : ℝ)
    (c : Qv aZ (Qa ℝ (Fin 2))) :
    ∀ k : ℕ, abt u c (pullback B) k =
      tensor (abt u c B k)
  | 0 => by
    funext p a
    simp only [abt, tensor]
    rw [fkk B hB, lFq u c p (a 0) (a 1)]
    simp only [weight, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one,
      Fin.succ_zero_eq_one]
    ring
  | k + 1 => by
    change awk u c
      (abt u c (pullback B) k) =
      tensor (awk u c (abt u c B k))
    rw [ioa u c k]
    funext p a
    exact wgx u c (abt u c B k) p a
theorem in7 (u : ℝ) (order : ℕ) (z : e8) :
    ah1 u (pullback B) order z =
      ah1 u B order (space z) := by
  unfold ah1
  dsimp only [space]
  apply Finset.sum_congr rfl
  intro k _
  rw [ioa B hB]
  exact wgz u (chartAt (Qa ℝ (Fin 2)) z.1)
    (abt u (chartAt (Qa ℝ (Fin 2)) z.1) B k)
    (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
theorem fTb {epsilon : ℝ} (h : akJ epsilon B) :
    akJ epsilon (pullback B) := by
  intro q a b
  have hc : Qg ℝ ∞
      (fun p : n6 => vh B
        (chartAt (Qa ℝ (Fin 2)) q) (coordinates p) a b)
      ((chartAt (Qa ℝ (Fin 2)) q).target ×ˢ
        Set.Ioo (-epsilon⁻¹) epsilon⁻¹) := by
    apply (h q a b).comp coordinates.contDiff.contDiffOn
    intro p hp
    refine ⟨hp.1, ?_⟩
    change -epsilon⁻¹ < -p.2 ∧ -p.2 < epsilon⁻¹
    rcases hp.2 with ⟨hl, hr⟩
    constructor <;> linarith
  have heq :
      (fun p : n6 => vh (pullback B)
        (chartAt (Qa ℝ (Fin 2)) q) p a b) =
      fun p => (sign a * sign b) * vh B
        (chartAt (Qa ℝ (Fin 2)) q) (coordinates p) a b :=
    funext fun p => fkk B hB _ p a b
  rw [heq]
  exact contDiffOn_const.mul hc
theorem wgC {epsilon u : ℝ} (h : acF epsilon u B) :
    acF epsilon u (pullback B) := by
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := h
  refine ⟨fTb B hB hsmooth, bound, hbound, ?_⟩
  intro z hz
  rw [in7 B hB]
  apply nQ
  change -epsilon⁻¹ < -z.2 ∧ -z.2 < epsilon⁻¹
  rcases hz with ⟨hl, hr⟩
  constructor <;> linarith
end PoincareMT.b1A
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure auw (n : ℕ) (T' T : ℝ) where
  carrier : ℕ → d5 n
  flow : ∀ k, anZ n T' T (carrier k)
noncomputable def aL1 {n : ℕ} {T' T : ℝ}
    {L C : d5 n} (F : anZ n T' T L) (G : anZ n T' T C)
    {domain : Set (ℝ × L.carrier)}
    (e : aNa F G domain)
    (t : ℝ) (x : L.carrier) (v w : L.tangent x) : ℝ :=
  letI : Qc L.carrier := L.topologicalSpace
  letI : Qj (Qa ℝ (Fin n)) L.carrier := L.chartedSpace
  letI : Qn (𝓡 n) ∞ L.carrier := L.isManifold
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qj (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qn (𝓡 n) ∞ C.carrier := C.isManifold
  let ψ : L.carrier → C.carrier := fun y ↦ (e.toFun (t, y)).2
  (G.flow.metric t).inner (ψ x)
    (mfderiv (𝓡 n) (𝓡 n) ψ x v)
    (mfderiv (𝓡 n) (𝓡 n) ψ x w)
structure adL {n : ℕ} {T' T : ℝ}
    (S : auw n T' T) where
  f9 : d5 n
  m4 : anZ n T' T f9
  subsequence : ℕ → ℕ
  ahP : StrictMono subsequence
  exhaustion : ℕ → Set f9.carrier
  ae9 : ∀ j,
    letI : Qc f9.carrier := f9.topologicalSpace
    IsOpen (exhaustion j)
  bhm : ∀ j,
    letI : Qc f9.carrier := f9.topologicalSpace
    IsConnected (exhaustion j)
  aWt : ∀ j,
    letI : Qc f9.carrier := f9.topologicalSpace
    Qh (closure (exhaustion j))
  aM9 : ∀ j, exhaustion j ⊆ exhaustion (j + 1)
  aR6 : ⋃ j, exhaustion j = Set.univ
  embedding : ∀ j,
    aNa
      m4 (S.flow (subsequence j))
      (Set.Ioo T' T ×ˢ exhaustion j)
  a1H : ∀ j, m4.base ∈ exhaustion j
  ay7 : ∀ j,
    (embedding j).toFun (0, m4.base) =
      (0, (S.flow (subsequence j)).base)
  b12 :
    letI : Qc f9.carrier := f9.topologicalSpace
    ∀ j K I, Qh K → K ⊆ exhaustion j → Qh I →
      I ⊆ Set.Ioo T' T → ∀ ε > 0, ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N,
          ∀ t ∈ I, ∀ x ∈ K, ∀ v w : f9.tangent x,
            f9.bJH (m4.w9 t) x v ≤ 1 →
            f9.bJH (m4.w9 t) x w ≤ 1 →
            |aL1 m4 (S.flow (subsequence k)) (embedding k) t x v w -
              f9.aGK (m4.w9 t) x v w| < ε
  aWC :
    letI : Qc f9.carrier := f9.topologicalSpace
    letI : Qj (Qa ℝ (Fin n)) f9.carrier :=
      f9.chartedSpace
    letI : Qn (𝓡 n) ∞ f9.carrier := f9.isManifold
    ∀ q : f9.carrier, ∀ j r : ℕ,
      ∀ K : Set (ℝ × Qa ℝ (Fin n)), Qh K →
      K ⊆ {p | p.1 ∈ Set.Ioo T' T ∧
        p.2 ∈ (extChartAt (𝓡 n) q).target ∧
        (extChartAt (𝓡 n) q).symm p.2 ∈ exhaustion j} →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N,
        ∀ a b : Fin n, ∀ p ∈ K,
          ‖bUm r
              (d5.ahT f9 q
                (aL1 m4 (S.flow (subsequence k)) (embedding k))
                a b) K p -
            bUm r
              (d5.ahT f9 q
                (fun t x v w ↦ f9.aGK (m4.w9 t) x v w)
                a b) K p‖ < ε
structure axa (n : ℕ) (T' T : ℝ) where
  aTF : T' < 0 ∧ 0 < T
  sequence : auw n T' T
  dTu : ∀ k, (sequence.flow k).mdb
  dpo :
    ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in Filter.atTop,
      let C := sequence.carrier k
      let F := sequence.flow k
      letI : Qc C.carrier := C.topologicalSpace
      Qh (closure (F.azx A))
  evx :
    ∀ A : ℝ, 0 < A → ∀ I : Set ℝ, Qh I → I.OrdConnected →
      0 ∈ I → I ⊆ Set.Ioo T' T → ∃ K : ℝ, 0 ≤ K ∧
        ∀ᶠ k : ℕ in Filter.atTop, ∃ e : qj7
            (sequence.flow k) (sequence.flow k) A I,
          (∀ x ∈ (sequence.flow k).azx A, (e.toFun (0, x)).2 = x) ∧
          zlI (sequence.flow k) (sequence.flow k) A I e K
  cmZ :
    ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        let C := sequence.carrier k
        let F := sequence.flow k
        letI : Qc C.carrier := C.topologicalSpace
        letI : Qj (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
        letI : Qn (𝓡 n) ∞ C.carrier := C.isManifold
        ∀ t₀ ∈ Set.Ioo T' T, ∀ t ∈ Set.Ioo T' T,
          ∀ x ∈ F.awj t₀ A,
            (F.flow.connection t).iQ x ≤ K
  cSE : ∃ r₀ κ : ℝ, 0 < r₀ ∧ 0 < κ ∧
    ∀ᶠ k : ℕ in Filter.atTop,
      ENNReal.ofReal (κ * r₀ ^ n) ≤ (sequence.flow k).c2e r₀
namespace axa
theorem j4k
    {n : ℕ} {T' T : ℝ}
    (H : axa n T' T)
    (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        let C := H.sequence.carrier k
        let F := H.sequence.flow k
        letI : Qc C.carrier := C.topologicalSpace
        letI : Qj (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
        letI : Qn (𝓡 n) ∞ C.carrier := C.isManifold
        ∀ t ∈ Set.Ioo T' T, ∀ x ∈ F.azx A,
          (F.flow.connection t).iQ x ≤ K := by
  obtain ⟨K, hK, hbound⟩ := H.cmZ A hA
  refine ⟨K, hK, ?_⟩
  filter_upwards [hbound] with k hk
  dsimp
  intro t ht x hx
  simpa [anZ.azx, anZ.awj] using
    hk 0 ⟨H.aTF.1, H.aTF.2⟩ t ht x hx
end axa
structure b17
    {n : ℕ} {T' T : ℝ} (H : axa n T' T) where
  apv : adL H.sequence
  drp : ∀ t ∈ Set.Ioo T' T,
    d5.aio apv.f9
      (apv.m4.w9 t)
end PoincareMT
end
section
open Set Filter Metric
open scoped Topology NNReal
namespace PoincareMT.adN
theorem wuO
    {X : ℕ → Type*} [∀ i, Qw (X i)] [∀ i, Nonempty (X i)]
    [∀ i, LocallyCompactSpace (X i)] [∀ i, SigmaCompactSpace (X i)]
    {M : ℕ → Type*} [∀ k, Qw (M k)]
    (e : ∀ k i, X i → M k) (L : ℕ → ℝ≥0)
    (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hb : ∀ i j (x : X i) (y : X j), ∃ B : ℝ,
      ∀ k, dist (e k i x) (e k j y) ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ D : ∀ i j, C(X i × X j, ℝ),
      (∀ i j, TendstoLocallyUniformly
        (fun k (p : X i × X j) => dist (e (σ k) i p.1) (e (σ k) j p.2))
        (D i j) atTop) ∧
      ∃ τ : ∀ i j, Qv (X i) (X j),
        (∀ i j (x : X i) (y : X j),
          x ∈ (τ i j).source ∧ τ i j x = y ↔ D i j (x, y) = 0) ∧
        (∀ i, (τ i i).source = univ) ∧
        (∀ i x, τ i i x = x) ∧
        (∀ i j l x, x ∈ (τ i j).source → τ i j x ∈ (τ j l).source →
          x ∈ (τ i l).source ∧ τ j l (τ i j x) = τ i l x) ∧
        (∀ i j, IsClosed {p : X i × X j |
          p.1 ∈ (τ i j).source ∧ τ i j p.1 = p.2}) ∧
        ∀ i j x, x ∈ (τ i j).source →
          Tendsto (fun k => Function.invFun (e (σ k) j) (e (σ k) i x))
            atTop (𝓝 (τ i j x)) := by
  obtain ⟨σ, hσ, D, hD⟩ := fNU e L he hb
  have hpoint (i j : ℕ) (x : X i) (y : X j) :
      Tendsto (fun k => dist (e (σ k) i x) (e (σ k) j y)) atTop
        (𝓝 (D i j (x, y))) :=
    (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  let τ := qks hpoint L (fun k => he (σ k)) c hc
    (fun k => jG (σ k)) (fun k => hopen (σ k)) (fun k => hconn (σ k))
  refine ⟨σ, hσ, D, hD, τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j x y
    exact (esU hpoint c hc (fun k => jG (σ k))).symm
  · intro i
    exact qkt hpoint i
  · intro i x
    exact mnx hpoint c hc (fun k => jG (σ k)) i x
  · intro i j l x hx hy
    exact mny hpoint c hc (fun k => jG (σ k)) hx hy
  · intro i j
    have hset : {p : X i × X j | p.1 ∈ (τ i j).source ∧ τ i j p.1 = p.2} =
        {p | D i j p = 0} := by
      ext p
      exact (esU hpoint c hc (fun k => jG (σ k))).symm
    rw [hset]
    exact qku (D i j)
  · intro i j x hx
    exact qkv hpoint L (fun k => he (σ k)) c hc
      (fun k => jG (σ k)) (fun k => hopen (σ k)) (fun k => hconn (σ k)) hx
end PoincareMT.adN
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Bundle PoincareMT
open scoped Manifold ContDiff
noncomputable section
namespace Poincare.Gluing
variable {n : ℕ}
variable {A : Type*} (U : A → Set (Qa ℝ (Fin n)))
    (hU : ∀ i, IsOpen (U i)) [∀ i, Nonempty (Piece U i)]
theorem qkq
    (O : avO (fun i => Piece U i)) (hs : buN U hU O)
    (g : ∀ i, ℝ → a7w U hU i) {J : Set ℝ}
    (hg : ∀ i,
      letI : Qj (Qa ℝ (Fin n)) (Piece U i) :=
        (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI : Qn (𝓡 n) ∞ (Piece U i) :=
        (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
      RiemannianMetric.ahF (g i) J)
    (lV : ∀ t, bK7 U hU O (fun i => g i t)) :
    letI := atE U hU O
    letI := aQU U hU O hs
    RiemannianMetric.ahF
      (fun t => bof U hU O hs (fun i => g i t) (lV t)) J := by
  let : ∀ i, Qj (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, Qn (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let := atE U hU O
  let := aQU U hU O hs
  refine gHz g _ hg O.include
    (cxX U hU O hs) ?_ ?_
  · intro y
    have hy : y ∈ ⋃ i, Set.range (O.include i) := by rw [O.jTp]; trivial
    simpa only [mem_iUnion, mem_range] using hy
  · intro t _ i
    exact faR U hU O hs (fun i => g i t) (lV t) i
end Poincare.Gluing
end
end
section
open Set Filter Metric
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
theorem gD2
    {n : ℕ} {X Y : Type*} [Qc X] [Qc Y]
    [Qj (Qa ℝ (Fin n)) X]
    [Qj (Qa ℝ (Fin n)) Y]
    [Qn (𝓡 n) ∞ X] [Qn (𝓡 n) ∞ Y] [Nonempty X]
    {f : X → Y} (hf : Ja (𝓡 n) (𝓡 n) ∞ f)
    (hinj : Function.Injective f) :
    Ql (𝓡 n) (𝓡 n) ∞ (Function.invFun f) (range f) := by
  rintro _ ⟨x, rfl⟩
  apply ContMDiffAt.contMDiffWithinAt
  exact Poincare.cxZ (hf.contMDiff x)
    (hf.mfderivToContinuousLinearEquiv (by simp) x).bijective
    (Eventually.of_forall (Function.leftInverse_invFun hinj))
variable {ι : Type*} {n : ℕ} {X : ι → Type*} [∀ i, Qw (X i)]
    [∀ i, LocallyCompactSpace (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Qj (Qa ℝ (Fin n)) (X i)]
    [∀ i, Qn (𝓡 n) ∞ (X i)]
    {M : ℕ → Type*} [∀ k, Qw (M k)]
    [∀ k, Qj (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qn (𝓡 n) ∞ (M k)]
    {e : ∀ k i, X i → M k} {D : ∀ i j, X i × X j → ℝ}
    (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
      (𝓝 (D i j (x, y))))
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : ∀ k i, Ja (𝓡 n) (𝓡 n) ∞ (e k i))
include hD he hc jG hopen hconn hsmooth in
theorem znx {i j : ι} {x : X i}
    (hx : x ∈ overlap D i j) :
    ∃ U : Set (X i), IsOpen U ∧ x ∈ U ∧ U ⊆ overlap D i j ∧
      ∀ᶠ k in atTop, Ql (𝓡 n) (𝓡 n) ∞
        (fun y => Function.invFun (e k j) (e k i y)) U := by
  obtain ⟨U, hU, hxU, K, _, hrep⟩ :=
    ivw hD L he c hc jG hopen hconn hx
  refine ⟨U ∩ overlap D i j,
    hU.inter (iGb hD L he c hc jG hopen hconn i j),
    ⟨hxU, hx⟩, inter_subset_right, ?_⟩
  filter_upwards [hrep] with k hk
  exact (gD2 (hsmooth k j) (hopen k j).injective).comp
    (hsmooth k i).contMDiff.contMDiffOn
    (fun y hy => image_subset_range _ _ (hk y hy.1).1)
end PoincareMT.adN
end
section
open Set Filter Metric
open scoped Topology NNReal
namespace PoincareMT.adN
theorem llR
    {Y : Type*} [Qw Y] [LocallyCompactSpace Y]
    {M : ℕ → Type*} [∀ k, Qw (M k)]
    {e f : ∀ k, Y → M k} {L : ℝ≥0}
    (hL : ∀ k, LipschitzWith L (e k))
    {c : ℝ} (hc : 0 < c)
    (jG : ∀ k x y, c * dist x y ≤ dist (e k x) (e k y))
    (he : ∀ k, Topology.IsOpenEmbedding (e k))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    {C : Set Y} (hC : Qh C)
    (akM : Qi
      (fun k y => dist (f k y) (e k y)) (fun _ => 0) atTop C) :
    ∀ᶠ k in atTop, ∀ y ∈ C, f k y ∈ range (e k) := by
  have haux : ∀ᶠ k in atTop, ∀ y ∈ C, y ∈ C → f k y ∈ range (e k) := by
    refine hC.induction_on (p := fun S => ∀ᶠ k in atTop,
      ∀ y ∈ S, y ∈ C → f k y ∈ range (e k)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall (by simp)
    · intro S T hST hT
      exact hT.mono fun _ hk y hy => hk y (hST hy)
    · intro S T hS hT
      filter_upwards [hS, hT] with k hkS hkT y hy hyC
      exact hy.elim (fun h => hkS y h hyC) (fun h => hkT y h hyC)
    · intro x hx
      obtain ⟨r, hr, hball⟩ := exists_isCompact_closedBall x
      let δ := (c * r / 2) / ((L : ℝ) + 1)
      have hδ : 0 < δ := by dsimp [δ]; positivity
      refine ⟨ball x δ, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ)), ?_⟩
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp akM (c * r / 2) (by positivity)]
        with k hk y hy hyC
      have iJ : dist (f k y) (e k y) < c * r / 2 := by
        simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] using hk y hyC
      have cQ : ((L : ℝ) + 1) * dist y x < c * r / 2 := by
        have h := (lt_div_iff₀ (by positivity : 0 < (L : ℝ) + 1)).mp hy
        simpa only [mul_comm] using h
      have hdist : dist (f k y) (e k x) < c * r := by
        have htri := dist_triangle (f k y) (e k y) (e k x)
        have j4 := (hL k).dist_le_mul y x
        nlinarith [dist_nonneg (x := y) (y := x)]
      exact image_subset_range _ _
        (j4r (he k) hr hball
          (fun z => jG k z x) (hconn k _ _) hc hdist)
  exact haux.mono fun _ hk y hy => hk y hy hy
end PoincareMT.adN
end
section
open Set Filter Poincare.Analysis.Calculus
open scoped ContDiff Topology
namespace PoincareMT.adN
theorem zn9
    {n : ℕ} {U V : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (hV : IsOpen V)
    {τ σ : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hτ : Qg ℝ ∞ τ U) (hσ : Qg ℝ ∞ σ V)
    (hτV : MapsTo τ U V) (yQ : EqOn (σ ∘ τ) id U)
    {f a : ℕ → Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (bmT : ∀ x ∈ V, ∃ W : Set (Qa ℝ (Fin n)),
      IsOpen W ∧ x ∈ W ∧ ∀ᶠ k in atTop, Qg ℝ ∞ (f k) W)
    (aO6 : ∀ m K, Qh K → K ⊆ V →
      Qi (fun k => iteratedFDeriv ℝ m (f k))
        (iteratedFDeriv ℝ m σ) atTop K)
    (drG : ∀ᶠ k in atTop, Qf ℝ ∞ (a k))
    (bDe : ∀ m K, Qh K →
      Qi (fun k => iteratedFDeriv ℝ m (a k))
        (iteratedFDeriv ℝ m id) atTop K) :
    (∀ x ∈ U, ∃ W : Set (Qa ℝ (Fin n)),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ᶠ k in atTop, Qg ℝ ∞ (f k ∘ (a k ∘ τ)) W) ∧
    ∀ m K, Qh K → K ⊆ U →
      Qi (fun k => iteratedFDeriv ℝ m (f k ∘ (a k ∘ τ)))
        (iteratedFDeriv ℝ m id) atTop K := by
  have qkI : ∀ x ∈ U, ∃ W : Set (Qa ℝ (Fin n)),
      IsOpen W ∧ x ∈ W ∧ ∀ᶠ k in atTop, Qg ℝ ∞ (a k ∘ τ) W := by
    intro x hx
    exact ⟨U, hU, hx, drG.mono fun _ hk => hk.comp_contDiffOn hτ⟩
  have qkJ : ∀ m K, Qh K → K ⊆ U →
      Qi (fun k => iteratedFDeriv ℝ m (a k ∘ τ))
        (iteratedFDeriv ℝ m τ) atTop K := by
    intro m K hK hKU
    simpa only [Function.id_comp] using
      mnu isOpen_univ hU
        contDiff_id.contDiffOn hτ (mapsTo_univ τ U)
        (fun x _ => ⟨univ, isOpen_univ, mem_univ x,
          drG.mono fun _ hk => hk.contDiffOn⟩)
        (fun x hx => ⟨U, hU, hx, Eventually.of_forall fun _ => hτ⟩)
        (fun m K hK _ => bDe m K hK)
        (fun _ _ _ _ => Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
          Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε)
        m hK hKU
  have zoB : ∀ K, Qh K → K ⊆ U →
      Qi (fun k => a k ∘ τ) τ atTop K := by
    intro K hK hKU
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → Qa ℝ (Fin n))).comp_tendstoUniformlyOn
          (qkJ 0 K hK hKU)
  refine ⟨qkK hV hU hτ.continuousOn hτV
    zoB bmT qkI, ?_⟩
  intro m K hK hKU
  exact (mnu hV hU hσ hτ hτV
    bmT qkI aO6 qkJ m hK hKU).congr_right
      ((baA hU yQ m).mono hKU)
end PoincareMT.adN
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.d5
universe u
@[instance_reducible] noncomputable def aTE {n : ℕ} (C : d5 n) (g : C.metric) :
    Qw C.carrier :=
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qj (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qn (𝓡 n) ∞ C.carrier := C.isManifold
  letI : T3Space C.carrier := C.t3Space
  letI : PreconnectedSpace C.carrier := ⟨C.connected.isPreconnected⟩
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : C.carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qx (Qa ℝ (Fin n))
      (Qb (𝓡 n) : C.carrier → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  letI : EMetricSpace C.carrier := EMetricSpace.ofRiemannianMetric (𝓡 n) C.carrier
  EMetricSpace.toMetricSpace (fun x y => g.edist_ne_top x y)
@[simp] theorem eWZ {n : ℕ} (C : d5 n) (g : C.metric)
    (x y : C.carrier) :
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qj (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qn (𝓡 n) ∞ C.carrier := C.isManifold
    letI : T3Space C.carrier := C.t3Space
    letI : PreconnectedSpace C.carrier := ⟨C.connected.isPreconnected⟩
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : C.carrier → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : Qx (Qa ℝ (Fin n))
        (Qb (𝓡 n) : C.carrier → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    letI : EMetricSpace C.carrier := EMetricSpace.ofRiemannianMetric (𝓡 n) C.carrier
    @dist C.carrier (aTE C g).toPseudoMetricSpace.toDist x y =
      (g.edist x y).toReal := by rfl
theorem dDV {n : ℕ} (C : d5 n) (g : C.metric)
    (x : C.carrier) (r : ℝ) :
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qj (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qn (𝓡 n) ∞ C.carrier := C.isManifold
    letI : T3Space C.carrier := C.t3Space
    letI : PreconnectedSpace C.carrier := ⟨C.connected.isPreconnected⟩
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : C.carrier → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : Qx (Qa ℝ (Fin n))
        (Qb (𝓡 n) : C.carrier → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    letI : EMetricSpace C.carrier := EMetricSpace.ofRiemannianMetric (𝓡 n) C.carrier
    @Metric.ball C.carrier (aTE C g).toPseudoMetricSpace x r =
      C.bXB g x r := by
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qj (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qn (𝓡 n) ∞ C.carrier := C.isManifold
  letI : T3Space C.carrier := C.t3Space
  letI : PreconnectedSpace C.carrier := ⟨C.connected.isPreconnected⟩
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : C.carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qx (Qa ℝ (Fin n))
      (Qb (𝓡 n) : C.carrier → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  letI : EMetricSpace C.carrier := EMetricSpace.ofRiemannianMetric (𝓡 n) C.carrier
  letI : Qw C.carrier := aTE C g
  ext y
  change dist y x < r ↔ EDist.edist x y < ENNReal.ofReal r
  rw [dist_comm, eWZ,
    show EDist.edist x y = g.edist x y from rfl,
    ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top x y)]
end PoincareMT.d5
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT
variable {n : ℕ} {M : Type*}
noncomputable def ae6P (n : ℕ) (f : M × ℝ → ℝ)
    (t : ℝ) (x : M) : ℝ :=
  Real.rpow (-t) (-(n : ℝ) / 2) * Real.exp (-f (x, t))
namespace bY
variable [Qc M] [Qj (Qa ℝ (Fin n)) M]
  [Qn (𝓡 n) ∞ M] {J : Set ℝ}
noncomputable def eSG (F : bY n M J)
    (f : M × ℝ → ℝ) (t : ℝ) (x : M) : ℝ :=
  deriv (fun s ↦ f (x, s)) t + (F.connection t).laplacian (fun y ↦ f (y, t)) x -
    (F.metric t).inner x ((F.connection t).gradient (fun y ↦ f (y, t)) x)
      ((F.connection t).gradient (fun y ↦ f (y, t)) x) +
    (F.connection t).aF x - n / (2 * -t)
end bY
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
open Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qj (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option backward.isDefEq.respectTransparency false in
theorem gwu (D : aO g)
    {U : Set M} (hU : IsOpen U) {X Y Z W : (x : M) → Qb (𝓡 n) x}
    (hX : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) U)
    (hY : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) U)
    (hZ : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z) U)
    (hW : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% W) U) {x : M} (hx : x ∈ U) :
    g.inner x (D.abO X Y Z x) (W x) =
      -g.inner x (D.abO X Y W x) (Z x) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let V : Fin 2 → (y : M) → Qb (𝓡 n) y := ![X, Y]
  let S : Fin 2 → (y : M) → Qb (𝓡 n) y := ![Z, W]
  have hV (i : Fin 2) :
      Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (V i)) U := by
    fin_cases i
    · exact hX
    · exact hY
  have hS (j : Fin 2) :
      Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (S j)) U := by
    fin_cases j
    · exact hZ
    · exact hW
  let A (i j : Fin 2) := fun y ↦ D.connection (S j) y (V i y)
  have hA (i j : Fin 2) :
      Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (A i j)) U := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply cAo g (A i j)
    intro v
    let t := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) y
    have hy' : y ∈ U ∩ t.baseSet := ⟨hy, FiberBundle.mem_baseSet_trivializationAt' y⟩
    have hs := b5J D (hU.inter t.open_baseSet)
      ((hV i).mono Set.inter_subset_left) ((hS j).mono Set.inter_subset_left)
      ((avC v).mono Set.inter_subset_right)
    exact hs.contMDiffAt ((hU.inter t.open_baseSet).mem_nhds hy')
  have hSD (j : Fin 2) :=
    (((hS j) x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hAD (i j : Fin 2) :=
    (((hA i j) x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  let F := fun y ↦ g.inner y (Z y) (W y)
  let VF (i : Fin 2) := fun y ↦ mvfderiv (𝓡 n) F y (V i y)
  let L (i : Fin 2) := fun y ↦ g.inner y (A i 0 y) (W y)
  let K (i : Fin 2) := fun y ↦ g.inner y (Z y) (A i 1 y)
  have hL (i : Fin 2) : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (L i) U :=
    (hA i 0).inner_bundle hW
  have hK (i : Fin 2) : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (K i) U :=
    hZ.inner_bundle (hA i 1)
  have hF : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ F U := hZ.inner_bundle hW
  have hE (i : Fin 2) : VF i =ᶠ[𝓝 x] (fun y ↦ L i y + K i y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact bFF D (V i)
      ((hZ y hy).contMDiffAt (hU.mem_nhds hy) |>.mdifferentiableAt (by simp))
      ((hW y hy).contMDiffAt (hU.mem_nhds hy) |>.mdifferentiableAt (by simp))
  have hDE (i j : Fin 2) : mvfderiv (𝓡 n) (VF i) x (V j x) =
      g.inner x (D.connection (A i 0) x (V j x)) (W x) +
      g.inner x (A i 0 x) (A j 1 x) +
      (g.inner x (A j 0 x) (A i 1 x) +
        g.inner x (Z x) (D.connection (A i 1) x (V j x))) := by
    have heq : mvfderiv (𝓡 n) (VF i) x =
        mvfderiv (𝓡 n) (fun y ↦ L i y + K i y) x := (hE i).mfderiv_eq
    rw [heq]
    erw [mvfderiv_add
      (((hL i) x hx).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp))
      (((hK i) x hx).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp)), add_apply]
    exact congrArg₂ (fun a b : ℝ ↦ a + b)
      (bFF D (V j) (hAD i 0) (hSD 1))
      (bFF D (V j) (hSD 0) (hAD i 1))
  have hcomm := ibD hU hF hX hY hx
  have hb := bFF D (VectorField.mlieBracket (𝓡 n) X Y)
    (hSD 0) (hSD 1)
  change mvfderiv (𝓡 n) F x (VectorField.mlieBracket (𝓡 n) X Y x) =
    mvfderiv (𝓡 n) (VF 1) x (V 0 x) - mvfderiv (𝓡 n) (VF 0) x (V 1 x) at hcomm
  rw [hDE 1 0, hDE 0 1] at hcomm
  erw [hb] at hcomm
  have hsym (v : Qb (𝓡 n) x) : g.inner x (Z x) v = g.inner x v (Z x) :=
    g.symm x _ _
  simp only [hsym, A, V, S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at hcomm
  simp only [aO.abO, map_sub, sub_apply]
  linarith only [hcomm]
theorem ayW (D : aO g) (x : M)
    (u v w z : Qb (𝓡 n) x) :
    D.jW x u v w z = -D.jW x u v z w := by
  let t := trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n) : M → Type _) x
  simpa only [aO.jW, aO.curvature,
    FiberBundle.extend_apply_self] using
    gwu D t.open_baseSet
      (avC u) (avC v)
      (avC z) (avC w)
      (FiberBundle.mem_baseSet_trivializationAt' x)
theorem cqY (D : aO g) (x : M)
    (u v w z : Qb (𝓡 n) x) :
    D.jW x u v w z + D.jW x v w u z +
      D.jW x w u v z = 0 := by
  have h := congrArg (fun a ↦ g.inner x a z) (kVg D x u v w)
  simp only [map_add, add_apply, map_zero, zero_apply] at h
  change D.jW x u v z w + D.jW x v w z u +
    D.jW x w u z v = 0 at h
  rw [ayW D x u v z w,
    ayW D x v w z u, ayW D x w u z v] at h
  linarith only [h]
theorem cf3 (D : aO g) (x : M)
    (u v w z : Qb (𝓡 n) x) :
    D.jW x u v w z = D.jW x w z u v := by
  have h1 := cqY D x u v w z
  have h2 := cqY D x u v z w
  have h3 := cqY D x w z u v
  have h4 := cqY D x v w z u
  rw [ayW D x u v z w] at h2
  rw [ayW D x z u w v,
    ayW D x u w z v,
    awa D x w u v z, neg_neg] at h3
  rw [ayW D x v w z u,
    ayW D x w z v u,
    ayW D x z v w u,
    awa D x v z u w, neg_neg] at h4
  linarith only [h1, h2, h3, h4]
theorem ricci_symm (D : aO g) (x : M) (u v : Qb (𝓡 n) x) :
    D.e4 x u v = D.e4 x v u := by
  unfold aO.e4
  apply Finset.sum_congr rfl
  intro i _
  exact cf3 D x u _ v _
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qj (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def aHm (D : aO g) {k : ℕ}
    (T : r6 n M k)
    (X : Fin (k + 1) → (y : M) → Qb (𝓡 n) y) (x : M) : ℝ :=
  mvfderiv (𝓡 n) (fun y ↦ T y (fun i ↦ X i.succ y)) x (X 0 x) -
    ∑ i, T x (Function.update (fun j ↦ X j.succ x) i
      (D.connection (X i.succ) x (X 0 x)))
theorem uUA (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    {U : Set M} (hU : IsOpen U)
    {X : Fin (k + 1) → (y : M) → Qb (𝓡 n) y}
    (hX : ∀ i, Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (X i)) U) :
    Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (aHm D T X) U := by
  classical
  let A (i : Fin k) := fun y ↦ D.connection (X i.succ) y (X 0 y)
  have hA (i : Fin k) :
      Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (A i)) U := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply cAo g (A i)
    intro v
    let t := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) y
    have hy' : y ∈ U ∩ t.baseSet := ⟨hy, FiberBundle.mem_baseSet_trivializationAt' y⟩
    have hs := b5J D (hU.inter t.open_baseSet)
      ((hX 0).mono Set.inter_subset_left) ((hX i.succ).mono Set.inter_subset_left)
      ((avC v).mono Set.inter_subset_right)
    exact hs.contMDiffAt ((hU.inter t.open_baseSet).mem_nhds hy')
  have hF := hT.2 U hU (fun i ↦ X i.succ) (fun i ↦ hX i.succ)
  have uUB := ffJ hU hF (hX 0)
  have hC (i : Fin k) : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y ↦ T y (Function.update (fun j ↦ X j.succ y) i (A i y))) U := by
    let V := Function.update (fun j : Fin k ↦ X j.succ) i (A i)
    have hV (j : Fin k) :
        Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (V j)) U := by
      by_cases hji : j = i
      · subst j
        simpa only [V, Function.update_self] using hA i
      · simpa only [V, Function.update_of_ne hji] using hX j.succ
    apply (hT.2 U hU V hV).congr
    intro y hy
    congr 1
    funext j
    by_cases hji : j = i <;> simp [V, hji]
  simpa only [aHm, A, Pi.sub_apply] using!
    uUB.sub (contMDiffOn_finsetSum (fun i _ ↦ hC i))
theorem kVH (D : aO g) {k : ℕ}
    {T : r6 n M k} (_hT : vX T)
    {U : Set M} (hU : IsOpen U)
    {X Y : Fin (k + 1) → (y : M) → Qb (𝓡 n) y}
    (hX : ∀ i, Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (X i)) U)
    (hY : ∀ i, Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (Y i)) U)
    (hXY : ∀ i y, y ∈ U → X i y = Y i y) {x : M} (hx : x ∈ U) :
    aHm D T X x = aHm D T Y x := by
  have hF : (fun y ↦ T y (fun i ↦ X i.succ y)) =ᶠ[𝓝 x]
      (fun y ↦ T y (fun i ↦ Y i.succ y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    congr 1
    funext i
    exact hXY i.succ y hy
  have hD : mvfderiv (𝓡 n) (fun y ↦ T y (fun i ↦ X i.succ y)) x =
      mvfderiv (𝓡 n) (fun y ↦ T y (fun i ↦ Y i.succ y)) x := hF.mfderiv_eq
  have hDX (i : Fin k) : D.connection (X i.succ) x = D.connection (Y i.succ) x :=
    (D.connection.isCovariantDerivativeOn (s := U)).congr_of_eqOn
      (((hX i.succ) x hx).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp))
      (((hY i.succ) x hx).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp))
      (hU.mem_nhds hx) (hXY i.succ)
  have htail : (fun i : Fin k ↦ X i.succ x) = (fun i ↦ Y i.succ x) :=
    funext fun i ↦ hXY i.succ x hx
  simp only [aHm, hD, hXY 0 x hx, htail, hDX]
set_option backward.isDefEq.respectTransparency false in
theorem oJ6 (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    {U : Set M} (hU : IsOpen U)
    {X : Fin (k + 1) → (y : M) → Qb (𝓡 n) y}
    {A B : (y : M) → Qb (𝓡 n) y}
    (hX : ∀ i, Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (X i)) U)
    (hA : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% A) U)
    (hB : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% B) U) (i : Fin (k + 1)) {x : M} (hx : x ∈ U) :
    aHm D T (Function.update X i (A + B)) x =
      aHm D T (Function.update X i A) x +
        aHm D T (Function.update X i B) x := by
  classical
  have hAdd (y : M) (v : Fin k → Qb (𝓡 n) y) (j : Fin k)
      (a b : Qb (𝓡 n) y) : T y (Function.update v j (a + b)) =
        T y (Function.update v j a) + T y (Function.update v j b) := by
    obtain ⟨P, hP⟩ := hT.1 y
    simp only [hP, P.map_update_add]
  cases i using Fin.cases with
  | zero =>
    simp only [aHm,
      Function.update_of_ne (Fin.succ_ne_zero _), Function.update_self,
      Pi.add_apply, map_add, hAdd, Finset.sum_add_distrib]
    ring
  | succ j =>
    let v := fun l : Fin k ↦ X l.succ x
    let F := fun (W : (y : M) → Qb (𝓡 n) y) y ↦
      T y (Function.update (fun l : Fin k ↦ X l.succ y) j (W y))
    let C := fun (W : (y : M) → Qb (𝓡 n) y) (l : Fin k) ↦
      T x (Function.update (Function.update v j (W x)) l
        (D.connection (Function.update X j.succ W l.succ) x (X 0 x)))
    have daN (W : (y : M) → Qb (𝓡 n) y) (y : M) :
        (fun l : Fin k ↦ Function.update X j.succ W l.succ y) =
          Function.update (fun l : Fin k ↦ X l.succ y) j (W y) := by
      funext l
      by_cases hl : l = j <;> simp [Function.update, Fin.succ_inj, hl]
    have hFs {W : (y : M) → Qb (𝓡 n) y}
        (hW : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% W) U) : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F W) U := by
      let V := Function.update (fun l : Fin k ↦ X l.succ) j W
      have hV (l : Fin k) :
          Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
            ∞ (T% (V l)) U := by
        by_cases hl : l = j
        · subst l
          simpa only [V, Function.update_self] using hW
        · simpa only [V, Function.update_of_ne hl] using hX l.succ
      apply (hT.2 U hU V hV).congr
      intro y hy
      dsimp only [F]
      congr 1
      funext l
      by_cases hl : l = j <;> simp [V, hl]
    have hFA := ((hFs hA) x hx).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp)
    have hFB := ((hFs hB) x hx).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp)
    have hFE : F (A + B) = F A + F B := by
      funext y
      exact hAdd y _ j (A y) (B y)
    have hDE : mvfderiv (𝓡 n) (F (A + B)) x =
        mvfderiv (𝓡 n) (F A) x + mvfderiv (𝓡 n) (F B) x := by
      rw [hFE]
      exact mvfderiv_add hFA hFB
    have hAD := (hA x hx).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp)
    have hBD := (hB x hx).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp)
    have hCE (l : Fin k) : C (A + B) l = C A l + C B l := by
      by_cases hl : l = j
      · subst l
        simp only [C, Function.update_self, Function.update_idem,
          D.connection.isCovariantDerivativeOnUniv.add hAD hBD, add_apply, hAdd]
      · have hls : l.succ ≠ j.succ := fun h ↦ hl (Fin.succ_injective _ h)
        simp only [C, Function.update_of_ne hls, Function.update_comm (Ne.symm hl),
          Pi.add_apply, hAdd]
    simp only [aHm, daN,
      Function.update_of_ne (Fin.succ_ne_zero j).symm]
    change mvfderiv (𝓡 n) (F (A + B)) x (X 0 x) - ∑ l, C (A + B) l =
      (mvfderiv (𝓡 n) (F A) x (X 0 x) - ∑ l, C A l) +
        (mvfderiv (𝓡 n) (F B) x (X 0 x) - ∑ l, C B l)
    rw [hDE]
    simp only [add_apply, hCE, Finset.sum_add_distrib]
    ring
set_option backward.isDefEq.respectTransparency false in
theorem lh5 (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    {U : Set M} (hU : IsOpen U)
    {X : Fin (k + 1) → (y : M) → Qb (𝓡 n) y}
    {A : (y : M) → Qb (𝓡 n) y} {f : M → ℝ}
    (hX : ∀ i, Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (X i)) U)
    (hA : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% A) U)
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U) (i : Fin (k + 1))
    {x : M} (hx : x ∈ U) :
    aHm D T (Function.update X i (f • A)) x =
      f x * aHm D T (Function.update X i A) x := by
  classical
  have hAdd (y : M) (v : Fin k → Qb (𝓡 n) y) (j : Fin k)
      (a b : Qb (𝓡 n) y) : T y (Function.update v j (a + b)) =
        T y (Function.update v j a) + T y (Function.update v j b) := by
    obtain ⟨P, hP⟩ := hT.1 y
    simp only [hP, P.map_update_add]
  have jy2 (y : M) (v : Fin k → Qb (𝓡 n) y) (j : Fin k)
      (c : ℝ) (a : Qb (𝓡 n) y) : T y (Function.update v j (c • a)) =
        c * T y (Function.update v j a) := by
    obtain ⟨P, hP⟩ := hT.1 y
    simp only [hP, P.map_update_smul, smul_eq_mul]
  cases i using Fin.cases with
  | zero =>
    simp only [aHm,
      Function.update_of_ne (Fin.succ_ne_zero _), Function.update_self,
      Pi.smul_apply', map_smul, jy2, smul_eq_mul, ← Finset.mul_sum]
    ring
  | succ j =>
    let v := fun l : Fin k ↦ X l.succ x
    let F := fun (W : (y : M) → Qb (𝓡 n) y) y ↦
      T y (Function.update (fun l : Fin k ↦ X l.succ y) j (W y))
    let C := fun (W : (y : M) → Qb (𝓡 n) y) (l : Fin k) ↦
      T x (Function.update (Function.update v j (W x)) l
        (D.connection (Function.update X j.succ W l.succ) x (X 0 x)))
    have daN (W : (y : M) → Qb (𝓡 n) y) (y : M) :
        (fun l : Fin k ↦ Function.update X j.succ W l.succ y) =
          Function.update (fun l : Fin k ↦ X l.succ y) j (W y) := by
      funext l
      by_cases hl : l = j <;> simp [Function.update, Fin.succ_inj, hl]
    have hFs : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F A) U := by
      let V := Function.update (fun l : Fin k ↦ X l.succ) j A
      have hV (l : Fin k) :
          Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
            ∞ (T% (V l)) U := by
        by_cases hl : l = j
        · subst l
          simpa only [V, Function.update_self] using hA
        · simpa only [V, Function.update_of_ne hl] using hX l.succ
      apply (hT.2 U hU V hV).congr
      intro y hy
      dsimp only [F]
      congr 1
      funext l
      by_cases hl : l = j <;> simp [V, hl]
    have hFA := (hFs x hx).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp)
    have hfD := (hf x hx).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp)
    have hFE : F (f • A) = f * F A := by
      funext y
      exact jy2 y _ j (f y) (A y)
    have hDE : mvfderiv (𝓡 n) (F (f • A)) x =
        f x • mvfderiv (𝓡 n) (F A) x + F A x • mvfderiv (𝓡 n) f x := by
      rw [hFE]
      exact mvfderiv_mul hfD hFA
    have hAD := (hA x hx).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp)
    let d := mvfderiv (𝓡 n) f x (X 0 x)
    have hCE (l : Fin k) : C (f • A) l =
        f x * C A l + if l = j then d * F A x else 0 := by
      by_cases hl : l = j
      · subst l
        simp only [C, Function.update_self, Function.update_idem,
          D.connection.isCovariantDerivativeOnUniv.leibniz hAD hfD,
          add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          hAdd, jy2, d, F, v]
        simp only [ite_true]
      · have hls : l.succ ≠ j.succ := fun h ↦ hl (Fin.succ_injective _ h)
        simp only [C, Function.update_of_ne hls, Function.update_comm (Ne.symm hl),
          Pi.smul_apply', jy2, if_neg hl, add_zero]
    have hsum : ∑ l, C (f • A) l = f x * (∑ l, C A l) + d * F A x := by
      simp [hCE, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [aHm, daN,
      Function.update_of_ne (Fin.succ_ne_zero j).symm]
    change mvfderiv (𝓡 n) (F (f • A)) x (X 0 x) - ∑ l, C (f • A) l =
      f x * (mvfderiv (𝓡 n) (F A) x (X 0 x) - ∑ l, C A l)
    rw [hDE, hsum]
    simp only [add_apply, smul_apply, smul_eq_mul, d]
    ring
end PoincareMT.aaH
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qc M]
  [Qj (Qa ℝ (Fin n)) M]
  [Qn (𝓡 n) ∞ M]
noncomputable def dCn (g : RiemannianMetric n M)
    (T : r6 n M 2) (hT : vX T) (q : M) :
    Qb (𝓡 n) q →L[ℝ] Qb (𝓡 n) q →L[ℝ] ℝ := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qb (𝓡 n) q) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) q
  exact fpL (hT.1 q).choose
noncomputable def cKw (g : RiemannianMetric n M) (p q : M) :
    Qb (𝓡 n) p →L[ℝ] Qb (𝓡 n) p →L[ℝ] ℝ := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact (g.inner q).bilinearComp (aO4 p q) (aO4 p q)
theorem gLX (g : RiemannianMetric n M) (p q : M)
    (v w : Qb (𝓡 n) p) :
    cKw g p q v w = g.inner q (aO4 p q v) (aO4 p q w) := rfl
theorem iDP (g : RiemannianMetric n M) (p : M) :
    cKw g p p = g.inner p := by
  ext v w
  simp only [gLX, fII, ContinuousLinearMap.id_apply]
theorem iDQ (g : RiemannianMetric n M) (p : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    Ql (𝓡 n) (𝓘(ℝ, Qb (𝓡 n) p →L[ℝ]
      Qb (𝓡 n) p →L[ℝ] ℝ)) ∞ (cKw g p)
      (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).baseSet := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) p
  apply gLV.mpr
  intro v w
  have h := g.contMDiff.contMDiffOn.clm_bundle_apply₂
    (eLR p v) (eLR p w)
  intro q hq
  exact (Bundle.contMDiffWithinAt_totalSpace.mp (h q hq)).2
theorem j1l {g : RiemannianMetric n M}
    (D : aO g) (p : M) (X v w : Qb (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q ↦ cKw g p q v w) p X =
      g.inner p (bsW D p X v) w +
        g.inner p v (bsW D p X w) :=
  mhg D p X v w
end PoincareMT.aaE.Variation.Geometry
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
noncomputable def cys (p : aZ)
    (v w : Qb (𝓡 2) p) : ℝ :=
  inner ℝ
    (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) p v)
    (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) p w)
variable {n : ℕ} {M : Type u} [Qc M]
  [Qj (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
def bEF (g : RiemannianMetric n M)
    (f : aZ → M) : Prop :=
  ∀ p : aZ, ∃ scale : ℝ, 0 ≤ scale ∧
    ∀ v w : Qb (𝓡 2) p,
      g.inner (f p) (mfderiv (𝓡 2) (𝓡 n) f p v)
        (mfderiv (𝓡 2) (𝓡 n) f p w) = scale * cys p v w
def gmw (g : RiemannianMetric n M)
    (f : aZ → M) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon →
    ∀ variation : ℝ × aZ → M,
      Ql ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ variation
        (Set.Ioo (-epsilon) epsilon ×ˢ (Set.univ : Set aZ)) →
      (∀ p : aZ, variation (0, p) = f p) →
      Qu
        (fun s : ℝ => aOV g (fun p => variation (s, p))) 0 0
def dka (f : aZ → M) : Set aZ :=
  {p | mfderiv (𝓡 2) (𝓡 n) f p = 0}
structure eHZ (g : RiemannianMetric n M)
    (f : aZ → M) : Prop where
  smooth : Qs (𝓡 2) (𝓡 n) ∞ f
  nonconstant : ∃ p q : aZ, f p ≠ f q
  dmb : bEF g f
  u1m : gmw g f
  nS9 : (dka (n := n) f).Finite
  sJi : ∀ p : aZ,
    p ∉ dka (n := n) f →
      Function.Injective (mfderiv (𝓡 2) (𝓡 n) f p)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT
structure abI (F : uO.{u})
    (C : l5.{u}) (origin scale : ℝ)
    (I : Set ℝ) (U : Set C.carrier) where
  iO : 0 < scale
  forward : ∀ s : ℝ, s ∈ I → C.carrier → (F.slice (origin + s / scale)).carrier
  inverse : ∀ s : ℝ, s ∈ I →
    (F.slice (origin + s / scale)).carrier → C.carrier
  aa6 : ∀ s hs, Ql (𝓡 3) (𝓡 3) ∞ (forward s hs) U
  yF : ∀ s hs,
    Ql (𝓡 3) (𝓡 3) ∞ (inverse s hs) (forward s hs '' U)
  tA : ∀ s hs, Set.LeftInvOn (inverse s hs) (forward s hs) U
  z7 : ∀ s hs,
    Set.LeftInvOn (forward s hs) (inverse s hs) (forward s hs '' U)
  embedding : Topology.IsEmbedding (fun p : I × U ↦
    (⟨origin + p.1.1 / scale, forward p.1.1 p.1.2 p.2.1⟩ : F.point))
  aAZ : ∀ (s : ℝ), s ∈ I → ∀ x, x ∈ U →
    ∃ b, ∃ y : (F.box b).carrier.carrier, ∃ δ : ℝ, 0 < δ ∧
      ∀ s' hs', |s' - s| < δ → ∃ hb : origin + s' / scale ∈ (F.box b).interval,
        forward s' hs' x = (F.box b).forward (origin + s' / scale) hb y
noncomputable def abI.aaF {F : uO}
    {C : l5} {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI F C origin scale I U)
    (s : ℝ) (hs : s ∈ I) (x : C.carrier) : F.point :=
  ⟨origin + s / scale, e.forward s hs x⟩
noncomputable def abI.abL
    {F : uO} {C : l5}
    {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI F C origin scale I U)
    (s : ℝ) (hs : s ∈ I) (x : C.carrier)
    (v w : Qb (𝓡 3) x) : ℝ :=
  scale * (F.metric (origin + s / scale)).inner (e.forward s hs x)
    (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
    (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x w)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO}
structure aFv (F : ald n X time I)
    (D : ayA K) (C : Type v) [Qc C]
    [Qj (Qa ℝ (Fin n)) C] [Qn (𝓡 n) ∞ C] where
  adn : K.domain ⊆ I.domain
  tol9 : D.Point × C → F.Point
  embedding : Topology.IsEmbedding tol9
  asE : ∀ p, F.rW (tol9 p) = p.1.val
  smooth : Qs (gI n) (gI n) ∞ tol9
  b09 : ∀ p,
    Function.Injective (mfderiv (gI n) (gI n) tol9 p)
variable {F : ald n X time I} {D : ayA K}
  {C : Type v} [Qc C]
  [Qj (Qa ℝ (Fin n)) C] [Qn (𝓡 n) ∞ C]
def auf.toaFv
    (e : auf F D C) : aFv F D C where
  adn := e.adn
  tol9 := e.tol9
  embedding := e.embedding
  asE := e.asE
  smooth := e.smooth
  b09 := e.b09
structure aX3 (e : aFv F D C) where
  metric : ℝ → RiemannianMetric n C
  smooth : RiemannianMetric.ahF metric K.domain
  abS : ∀ t : D.Point, ∀ x : C,
    Qb (𝓡 n) x ≃L[ℝ] F.Horizontal (e.tol9 (t, x))
  abS_eq : ∀ t x v, (abS t x v).val =
    mfderiv (𝓡 n) (gI n) (fun y : C ↦ e.tol9 (t, y)) x v
  ahN : ∀ t : D.Point, ∀ x v w, (metric t.val).inner x v w =
    F.q8.inner (e.tol9 (t, x))
      (abS t x v) (abS t x w)
def aPa.toaX3
    {e : auf F D C} (G : aPa e) :
    aX3 e.toaFv where
  metric := G.metric
  smooth := G.smooth
  abS := G.abS
  abS_eq := G.abS_eq
  ahN := G.ahN
noncomputable def clX (e : aFv F D C)
    (t : D.Point) (x : C) :
    Qb (gI n) (e.tol9 (t, x)) :=
  mfderiv (gI n) (gI n) e.tol9 (t, x)
    (D.apD t, 0)
noncomputable def aRh {e : aFv F D C}
    (G : aX3 e) (t : D.Point) (x : C) :
    Qb (𝓡 n) x :=
  (G.abS t x).symm
    (-F.aou (e.tol9 (t, x)) (clX e t x))
def aFR (e : aFv F D C)
    (S : ∀ s : ℝ, aFQ F s) (t : D.Point) : C → (S t.val).Point :=
  fun x ↦ ⟨e.tol9 (t, x), e.asE (t, x)⟩
end PoincareMT
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (ika)
end PoincareMT.Proofs.M03
end
